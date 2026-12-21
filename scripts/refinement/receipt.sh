#!/usr/bin/env bash
# The receipts of a pin, made on a build box as CI makes them (.github/workflows/refinement.yml:
# "Build, test and audit the Certify library" runs this script), for the lane to attach:
#
#   unit-tests.log     scripts/refinement/test_lean_cap_check.py and test_elab_scan.py, the checks'
#                      own tests, first;
#   sources.sha256     the sha256 of every .lean file of the workspace (its packages' among them),
#                      taken before anything builds; the sealed copy must have the same;
#   build.log          a fresh, verbose build of Certify certify certifyTest, the pinned modules
#                      (pinned_modules below) and the axiom pass's imports under -KleanMemory=CAP:
#                      the root package's outputs (.lake/build/lib/lean, ir, bin) are removed first,
#                      so every root module it needs compiles again and its command is in the log,
#                      and so is everything in the lib and ir of every package lake-manifest.json
#                      names (lean-cap-check.py dep_builds: its objects, static and shared
#                      libraries, Lean artifacts and Lake's own files), and every build runs with
#                      --no-cache (no artifact from Lake's cache or Reservoir), so every package
#                      module and object the build needs is compiled here, captured;
#   *.strace.gz        each lake build, as the build user, under root's strace -f -u with
#                      lean-cap-check.py's trace set
#                      (TRACE_SET): every exec (execve, execveat) with its exact argv, every open
#                      that can write with the kernel's path of its descriptor (-y), the write family
#                      with its full buffers (-s 268435456), the reads (raw, RAW_SET: the descriptor
#                      and the count read, no buffer) and seeks that move a descriptor's offset,
#                      rename, link, mkdir, clone and the calls the check refuses, written through
#                      lean-cap-check.py --redact as the check user (environment values but those
#                      the check reads become *redacted*; read-only opens are dropped);
#   generic-tests.log  a fresh, verbose build of SolidCore's generic kernel checks that nothing
#                      imports (lakefile.lean: SolidCore's Generic.*Tests roots, FieldTests among
#                      them) under the same cap: their outputs are removed first, so each compiles;
#   prereq-build.log   the verbose build of the axiom pass's imports (the modules the nine
#                      SolidCore/Refinement/Axioms files import), under the same cap: build.log
#                      compiled them, so it replays them;
#   cap-check.txt      scripts/refinement/lean-cap-check.py on build.log, generic-tests.log and
#                      prereq-build.log with their captures: every root-package module in each,
#                      compiled or replayed, has -M CAP on its command line and in its recorded
#                      trace; every compile the log shows ran with that argv in the capture; every
#                      Lean process (the toolchain's lean, or any executable byte-identical to it or
#                      named lean) ran a mode the check reads (no --stdin, --server, --run, ...),
#                      every captured root compile has -M CAP and nothing after it that lifts it,
#                      and each module's olean is, byte for byte, what a captured capped compile of
#                      the toolchain's lean wrote and put in place in this receipt, with no other
#                      process writing a root artifact or in OUT; build.log has at least one
#                      compile, generic-tests.log a compile of each generic check (--compiled), and
#                      prereq-build.log none when its modules were built already; each package
#                      object a root binary links is, byte for byte, what a captured clang the root
#                      lake ran with -o it wrote and put in place; each package static library it
#                      links (an extern_lib, or a package's Lean library) is what a captured
#                      llvm-ar of the toolchain the root lake ran wrote and renamed into place, and
#                      each of its members is, byte for byte, what such a clang wrote to a package
#                      object, or what the as the system's cc ran wrote to an extern object of the
#                      same package (its writes, not the file as it is later), the cc the root
#                      lake ran with -o it (no -B, -wrapper, -fplugin, @file, loader or
#                      compiler-path variables). Those compilers compile the package's C, from the
#                      package's own sources, which is trusted as the pinned packages' elaboration
#                      code is. Each package's Lean artifact (lib/lean, ir) is, byte for byte, what
#                      the toolchain's lean the root lake ran wrote, compiling that package's module
#                      from its own source (outside its .lake) with every output in its build and a
#                      --setup that loads only the toolchain's libraries and the packages' shared
#                      libraries; each package shared library (lib/X.so), what the toolchain's
#                      ld.lld, under a clang the root lake ran with -o it, put in place; every other
#                      file of a package's lib or ir, the root lake's;
#   limits.txt         the limits every traced build runs under, printed by a process started as
#                      they are: an environment of ROOT_ENV's names only (env -i), RLIMIT_DATA of
#                      DATA MB (prlimit) and no_new_privs (setpriv), set outside time and strace, so
#                      every process of the build, Lean under any name or loader among them, has them;
#   trace.argv         the strace invocation of every traced build, each argument followed by a NUL
#                      (its -o, the redaction, and the command follow it);
#   vm-peak.txt        the largest VmData any process of the build user reached in each traced build
#                      (scripts/refinement/vm-peak.py samples /proc every 0.2 s; *.vm.tsv per process),
#                      against DATA: what the kernel's limit leaves as headroom;
#   build.snapshot.json  every entry of .lake/build/lib/lean, ir and bin (type, size, links, inode,
#                      sha256), every package object and library a root binary links and every
#                      package's Lean artifact (dep:PATH),
#                      once the last check passed, after the last traced build: certifyTest
#                      and the axiom pass run only after it, each followed by --verify-snapshot;
#   certifyTest.log    the certifyTest that build made, run by its sealed path (no Lake: nothing
#                      builds and no lakefile is elaborated) on the replay plan's search path, the
#                      sources' (src-path) and the sealed toolchain as its sysroot, as the test user,
#                      in CI's delegated cgroup (a systemd scope with Delegate=yes, MemoryMax=12G and
#                      no swap, owned by the test user); the plan and src-path are root's files,
#                      made before it runs;
#   axiom-audit.log    scripts/refinement/axiom-audit.sh with AXIOM_MEMORY=CAP, as the audit user, on
#                      the replay plan's search path and src-path's,
#                      and its per-file logs and closures (axiom-*.log, axiom-closure-*.txt), the
#                      audit user's, which root copies once no process of the audit user remains;
#   scripts.sha256     the sha256 of every file of scripts/refinement, taken before anything builds;
#                      the sealed copy's checker must have the same before it runs;
#   sealed.tree.gz     every entry of the sealed copy the consumers read (below), recorded by the
#                      sealed checker running as the check user, which writes it to its standard
#                      output, into a file root makes new in CHECKER_DIR (root's);
#   kernel-control.log a control theorem of False that a run_cmd adds to the environment without
#                      the kernel (Environment.addDeclCore with no check): the sealed lean compiles
#                      it with exit 0 and #print axioms names no axiom, so the cap check, the scan
#                      and the axiom pass would accept it, and the sealed leanchecker must reject it;
#   leanchecker.log    the sealed toolchain's leanchecker replaying, through the kernel, every
#                      declaration of every root module the sealed build has (.lake/build/lib/lean),
#                      as the check user: each must pass. It runs by its path (no lake, no PATH
#                      lookup), from /, in an environment of PATH, LEAN_SYSROOT, LEAN_PATH,
#                      LEAN_NUM_THREADS and LANG only, on the search path replay-lean-path that
#                      lean-cap-check.py --replay-plan checks, as the check user: the sealed root's
#                      lib/lean, each package's and the toolchain's, no entry with a link or a ':',
#                      no module in two entries (so no package file stands in for a root module), no
#                      module name with a component that is no identifier (so none reads as an
#                      option), and every .olean, .server and .private in them the snapshot's file,
#                      root's and writable by no one else. The kernel control runs through the same
#                      replay, on a plan of its own directory, and must fail; the replay passes only
#                      if each module of the plan is in exactly one passing leanchecker's arguments.
#                      The packages' modules (Mathlib's ecosystem and the pinned packages) are not
#                      replayed: each is bound to its captured compile and trusted as its
#                      elaboration code is;
#   replay-lean-path   that search path (CHECKER_DIR/plan, root's: root splits what --replay-plan
#                      prints to its standard output into it);
#   src-path           the sources' search path of the sealed workspace, which certifyTest and the
#                      axiom pass use: lean-cap-check.py --src-path, as the check user, derives it
#                      from the compiles in build.log, generic-tests.log and prereq-build.log
#                      without Lake (no lakefile.olean or other file the build made runs): each
#                      compile's source directory, mapped into the sealed workspace, no link or ':'
#                      in it, each compiled module's root component in one entry only and no entry
#                      with a root of the toolchain's sources; root's file in CHECKER_DIR;
#   elab-scan.txt      scripts/refinement/elab-scan.py: the elaboration-time code (#eval, run_cmd,
#                      initialize, elaborators, unsafe, extern and IO) of every source the three
#                      builds compiled and the axiom pass's closures read, outside the toolchain and
#                      Mathlib's ecosystem, counted per file and kind against the reviewed list
#                      scripts/refinement/elab-allow.tsv; any count the list lacks or has otherwise
#                      fails. The cap check proves who wrote each olean (the capped compile of its
#                      module), not that its bytes are the compilation of its source: a compile runs
#                      its module's and its imports' elaboration code inside the capped lean, which
#                      could write anything to the compile's outputs. That code is trusted: the
#                      toolchain's, Mathlib's ecosystem's and the pinned packages', and the files the
#                      list names, each with the reason it is safe;
#   olean-pins.txt     the olean pins of the build (scripts/refinement/olean-pins.py emit, as the
#                      check user, on the sealed copy): every module file (.olean, .olean.private,
#                      .olean.server, .ir, .ir.sig) of the root's library and of each package's,
#                      the path packages' (vendor/evmyul, vendor/evm-interaction) among them, with
#                      its SHA-256, in plan.py pins's format; olean-pins.py check then requires
#                      WS to be at WORKSPACE with exactly those files. The build ran at WORKSPACE
#                      (env.txt's workspace), and a build elsewhere gives other bytes. Both refuse
#                      (--require) a build or pins without a pinned module's .olean;
#   env.txt, *.time, SHA256SUMS   the revision, toolchain, workspace, each build's /usr/bin/time -v
#                      and the digests of every receipt.
#
# Who runs what. Four users the receipt makes and removes (useradd --system; none may exist before,
# and none may have a process once made): rcptb runs the builds, rcptk every check, rcptt
# certifyTest (it writes nothing the checks or the replay read), rcpta the axiom pass, each through setpriv (its own group only, no_new_privs) with an environment
# of the names the step sets only. Root makes WORK (mktemp -d under the sticky /tmp) and in it TC
# and CHECKS, its own extracts (tar -x --no-same-owner --no-same-permissions) of the caller's
# toolchain (lean --print-prefix, resolved) and scripts/refinement, writable by no one else: every
# check runs from CHECKS and every build and consumer from TC or its sealed copy, so the caller's
# toolchain and checkout are read once, at the start. The build user extracts the caller's checkout
# (all of it but .git and OUT, every entry readable by all) into WS, its own, at the fixed path
# WORKSPACE (/tmp/solidity-lean-ws, which must not exist yet), where the builds run,
# so the check user can read all of WS; root's strace drops each
# build to the build user (-u) and writes its capture through the check user's redaction into EV,
# the check user's. Every log, time and record is a file root opens in LOGS, root's, so no process
# of the build's, the caller's or a consumer's can write the evidence the checks read or the receipt
# keeps, and no process of the caller's can trace or signal theirs (kernel.yama. ptrace_scope 1 or
# more, other UIDs). What the checks print that a consumer or the replay reads (the tree, the replay
# plans, src-path) root writes into CHECKER_DIR, root's, as new files. No process of a user may
# outlive its step; on exit, every process of the four users is killed, the receipts are copied to OUT, and WORK, WS, SEALED, CHECKER_DIR
# (unless RECEIPT_KEEP=1) and the users are removed.
#
# The consumers read a sealed copy, never WS. Root makes SEALED and extracts into SEALED/ws, with
# its own tar -x, the stream the check user's tar -c writes of WS (new inodes: no descriptor a
# build process kept reaches them), and into SEALED/toolchain its own of TC, makes every entry
# root's and writable by no one else (chmod -R a+rX,go-w,u-w) and opens SEALED (755). GNU tar
# extracts no member with .. or an absolute path and no link out of the directory. Root runs no file
# of WS or the toolchain, and opens no path another user may change but in its own directories. The
# check user's sealed checks: the scripts and sources against scripts.sha256 and sources.sha256;
# the tree (--tree, into root's CHECKER_DIR/sealed.tree.gz: every entry's path, type, mode, owner,
# size and sha256 or link target; every entry root's and writable by no one else, every link inside
# SEALED, every directory above SEALED root's and unwritable or sticky); SEALED/ws/.lake/build
# against the snapshot (--verify-sealed); and each binary and shared library (the root's and each
# package's) linked again with the sealed toolchain's clang from the sealed objects and response
# file (--relink), under bwrap with nothing but the sealed copy and the host's C libraries (the
# loader and libc that the toolchain's clang and ld.lld run on) visible, every input the linker
# reads (-Wl,--trace) a file of the sealed copy, which must give the snapshot's bytes. certifyTest
# and the axiom pass run in SEALED/ws with SEALED/toolchain/bin first on PATH; no directory on the way to anything they read is writable by any user but
# root, and --verify-tree and --verify-snapshot after each confirm nothing changed.
# Usage: scripts/refinement/receipt.sh OUT [CAP]
#   OUT  a directory that does not exist yet; CAP  the memory cap in MB (default 6000).
#   RECEIPT_DATA_MB  the RLIMIT_DATA of every traced build's processes in MB (default 131072): a
#   backstop on each process's private writable address space, not a cap on its resident memory
#   and not a second -M. Lean reserves 1 GB of stack for each thread it starts, beyond
#   LEAN_NUM_THREADS's workers, and the reservation counts as data: under LEAN_NUM_THREADS=6 a
#   compile reached 30.7 GB of VmData with 2 GB resident and, under 32768, failed to start a
#   thread. The evidence for the memory cap is -M CAP on every compile's argv and in its trace
#   (cap-check.txt); vm-peak.txt records each build's measured peak VmData against the backstop.
#   RECEIPT_REV names the revision when the checkout has no .git (a git archive).
#   RECEIPT_SLICE  an active systemd slice with a unit file (NAME.slice) for certifyTest's scope, which otherwise
#   goes to systemd-run's default slice, outside the caller's: a caller that caps the whole
#   receipt with a slice (its MemoryMax, CPUQuota and a deadline that stops it) names that slice,
#   so certifyTest's scope sits under the same limits as the rest of the run.
# Needs elan on PATH with leanprover/lean4:v4.35.0, /usr/bin/time, strace, gzip, sudo, setpriv,
# useradd, userdel, pgrep, pkill, systemd-run, cgroup v2 and kernel.yama.ptrace_scope 1 or more,
# and bwrap (/usr/bin/bwrap) that an unprivileged user with no_new_privs may run (unprivileged user
# namespaces). The toolchain must be the one
# scripts/refinement/toolchain-v4.35.0.sha256 pins (lean-cap-check.py --verify-toolchain: every
# file, link and executable bit), checked before anything builds and, as the check user, on the
# sealed copy. Every lake build runs with -R: without it Lake 4.35 reuses a cached configuration and
# drops -KleanMemory's cap, and with --no-cache: no package is fetched built, so the first receipt
# on a box compiles Mathlib's ecosystem, captured. The cap is part of each root module's build trace
# (lakefile.lean), so a module built earlier under another cap is rebuilt under CAP here. The steps
# run in the order above; the script stops at the first failing one, and the receipts so far stay.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
# The build workspace's fixed path (WS below).
workspace=/tmp/solidity-lean-ws
# The modules a consumer of the pins elaborates from the pinned build alone, built beside Certify
# and required in the pins: Slice.Post defines what the erc20_any statement names (Slice.Valid,
# transferCall, balKey, transferLog, ...), which the claim step re-elaborates from pinned modules.
# Contracts.UniswapV2.ERC20.Source is not among them: each run binds its own.
pinned_modules=(Contracts.UniswapV2.ERC20.Slice.Post)
[[ ! -e $workspace && ! -L $workspace ]] || { echo "error: $workspace exists (an earlier receipt's?)" >&2; exit 2; }
out=${1:?usage: receipt.sh OUT [CAP]}
cap=${2:-6000}
[[ $cap =~ ^[0-9]+$ ]] || { echo "error: CAP $cap is not a number of MB" >&2; exit 2; }
data_mb=${RECEIPT_DATA_MB:-131072}
[[ $data_mb =~ ^[0-9]+$ ]] || { echo "error: RECEIPT_DATA_MB $data_mb is not a number of MB" >&2; exit 2; }
slice=() slice_cg=
if [[ -n ${RECEIPT_SLICE:-} ]]; then
  [[ $RECEIPT_SLICE =~ ^[A-Za-z0-9_-]+\.slice$ ]] || { echo "error: RECEIPT_SLICE $RECEIPT_SLICE is not a slice name" >&2; exit 2; }
  # A slice the caller defined (systemd makes any other slice name on demand, with no limits) and
  # runs in, so it is active; certifyTest's cgroup must be inside its cgroup.
  [[ $(systemctl show -p FragmentPath --value "$RECEIPT_SLICE") == /* ]] \
    || { echo "error: RECEIPT_SLICE $RECEIPT_SLICE has no unit file" >&2; exit 2; }
  slice=("--slice=$RECEIPT_SLICE")
  slice_cg=$(systemctl show -p ControlGroup --value "$RECEIPT_SLICE")
  [[ $(systemctl show -p ActiveState --value "$RECEIPT_SLICE") == active && $slice_cg == /*.slice ]] \
    || { echo "error: RECEIPT_SLICE $RECEIPT_SLICE has no cgroup (not active)" >&2; exit 2; }
fi
[[ ! -e $out ]] || { echo "error: $out exists" >&2; exit 2; }
# No process of the caller's but this script's ancestors may trace (or write the memory of) another.
[[ $(cat /proc/sys/kernel/yama/ptrace_scope 2>/dev/null || echo 0) -ge 1 ]] \
  || { echo "error: kernel.yama.ptrace_scope is not 1 or more" >&2; exit 2; }
mkdir -p "$out"
out=$(cd "$out" && pwd)
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# libuv (in Lean's runtime) would otherwise do file operations through io_uring, which strace does
# not see; the check refuses io_uring_setup.
export UV_USE_IO_URING=0
caller_tc=$(realpath "$(lean --print-prefix)")

# The receipt's users: none may exist yet, and none may have a process once made. On exit, every
# process of theirs is killed, the receipts go to OUT, and the receipt's directories (unless
# RECEIPT_KEEP=1) and the users are removed.
users=(rcptb rcptk rcpta rcptt)
made=() work= ws= sealed= checker_dir= checker_tmp=
copy_out() {
  [[ -n $work ]] || return 0
  [[ ! -d $work/ev ]] || cp -r "$work/ev/." "$out/"
  [[ ! -d $work/axiom ]] || cp -r "$work/axiom/." "$out/"
  [[ ! -d $work/logs ]] || cp -r "$work/logs/." "$out/"
  [[ -z $checker_dir || ! -f $checker_dir/sealed.tree.gz ]] || cp "$checker_dir/sealed.tree.gz" "$out/"
  [[ -z $checker_dir || ! -f $checker_dir/plan/lean-path ]] || cp "$checker_dir/plan/lean-path" "$out/replay-lean-path"
  [[ -z $checker_dir || ! -f $checker_dir/src-path ]] || cp "$checker_dir/src-path" "$out/src-path"
  (cd "$out" && sha256sum -- * | grep -v ' SHA256SUMS$' > SHA256SUMS)
}
cleanup() {
  local status=$? u i
  set +e
  for i in 1 2 3 4 5 6 7 8 9 10; do
    for u in "${made[@]}"; do sudo pkill -KILL -u "$u"; done
    for u in "${made[@]}"; do pgrep -u "$u" > /dev/null && { sleep 0.5; continue 2; }; done
    break
  done
  copy_out
  [[ -n ${RECEIPT_KEEP:-} ]] || sudo rm -rf -- ${work:+"$work"} ${ws:+"$ws"} ${sealed:+"$sealed"} ${checker_dir:+"$checker_dir"}
  for u in "${made[@]}"; do sudo userdel "$u" || echo "error: userdel $u failed" >&2; done
  exit "$status"
}
trap cleanup EXIT
for u in "${users[@]}"; do
  ! getent passwd "$u" > /dev/null || { echo "error: a user $u exists (an earlier receipt's?)" >&2; exit 2; }
done
for u in "${users[@]}"; do
  sudo useradd --system --user-group --no-create-home --home-dir /nonexistent --shell /usr/sbin/nologin "$u"
  made+=("$u")
done
for u in "${users[@]}"; do
  ! pgrep -u "$u" > /dev/null || { echo "error: user $u has a process" >&2; exit 2; }
done
ub=$(id -u rcptb) gb=$(id -g rcptb) uk=$(id -u rcptk) gk=$(id -g rcptk) ua=$(id -u rcpta) ga=$(id -g rcpta)
ut=$(id -u rcptt) gt=$(id -g rcptt)

# WORK, root's: TC, CHECKS, LOGS and AXIOM root's; WS and the build user's HOME the build user's;
# EV and the check user's HOME the check user's; the audit user's HOME (and its OUT) and the test
# user's HOME their own.
work=$(sudo mktemp -d /tmp/receipt-work.XXXXXX)
sudo chmod 755 "$work"
sudo mkdir -m 755 "$work/tc" "$work/checks" "$work/logs" "$work/axiom"
# WS is at a fixed path, WORKSPACE, not under WORK: the compiler writes the path of a module's
# build into some of its oleans, so the olean pins this receipt prints (olean-pins.txt) hold for a
# build at WORKSPACE only, and every build that must reproduce them runs there. Root makes it new
# (mkdir fails on any entry of that name, a link among them) before giving it to the build user.
sudo mkdir -m 755 "$workspace"
ws=$workspace
sudo chown "$ub:$gb" "$ws"
sudo install -d -o "$ub" -g "$gb" -m 700 "$work/home-b" "$work/home-b/tmp"
sudo install -d -o "$uk" -g "$gk" -m 755 "$work/ev"
sudo install -d -o "$uk" -g "$gk" -m 700 "$work/home-k" "$work/home-k/tmp"
sudo install -d -o "$ua" -g "$ga" -m 700 "$work/home-a" "$work/home-a/tmp" "$work/home-a/out"
sudo install -d -o "$ut" -g "$gt" -m 700 "$work/home-t" "$work/home-t/tmp"
tc=$work/tc ev=$work/ev logs=$work/logs
hb=$work/home-b hk=$work/home-k ha=$work/home-a ht=$work/home-t
rd=$work/checks/scripts/refinement
chk=$rd/lean-cap-check.py

# B, K, A DIR CMD...: CMD as the build, check or audit user (its own group only, no_new_privs), in
# DIR, with an environment of PATH, HOME, TMPDIR and LANG only. Run by root (sudo).
B=(setpriv "--reuid=$ub" "--regid=$gb" --clear-groups --no-new-privs env -i PATH=/usr/bin:/bin "HOME=$hb" "TMPDIR=$hb/tmp" LANG=C.UTF-8 env -C)
K=(setpriv "--reuid=$uk" "--regid=$gk" --clear-groups --no-new-privs env -i PATH=/usr/bin:/bin "HOME=$hk" "TMPDIR=$hk/tmp" LANG=C.UTF-8 env -C)
A=(setpriv "--reuid=$ua" "--regid=$ga" --clear-groups --no-new-privs env -i PATH=/usr/bin:/bin "HOME=$ha" "TMPDIR=$ha/tmp" LANG=C.UTF-8 env -C)

# logged LOG CMD...: root runs CMD with its output appended to LOGS/LOG, which root opens, and
# prints what CMD printed; CMD's status. rootout FILE CMD...: root runs CMD with its standard
# output into FILE, which root opens (truncated). rootfile FILE CMD...: root runs CMD with its
# standard output into FILE, a new file (noclobber) root makes read-only, in a directory of root's,
# and its standard error appended to LOGS/cap-check.txt and printed; CMD's status.
logged() {
  sudo sh -c 'f=$1; shift; t=$(mktemp "$f.XXXXXX"); "$@" > "$t" 2>&1; s=$?; cat "$t" >> "$f"; cat "$t"; rm -f "$t"; exit $s' \
    sh "$logs/$1" "${@:2}"
}
rootout() {
  sudo sh -c 'f=$1; shift; exec "$@" > "$f"' sh "$1" "${@:2}"
}
rootfile() {
  sudo sh -c 'set -C; umask 222; f=$1 l=$2; shift 2; t=$(mktemp); "$@" > "$f" 2>> "$t"; s=$?; cat "$t" >> "$l"; cat "$t" >&2; rm -f "$t"; exit $s' \
    sh "$1" "$logs/cap-check.txt" "${@:2}"
}
# plan NAME CMD...: CMD (a --replay-plan to standard output) into CHECKER_DIR/NAME.txt, which root
# splits into CHECKER_DIR/NAME/lean-path (the search path) and NAME/modules, root's and read-only.
plan() {
  rootfile "$checker_dir/$1.txt" "${@:2}"
  sudo mkdir -m 755 "$checker_dir/$1"
  sudo sh -c 'set -C; umask 222; head -n 1 "$1.txt" | tr -d "\\n" > "$1/lean-path"; tail -n +2 "$1.txt" > "$1/modules"' sh "$checker_dir/$1"
  [[ -s $checker_dir/$1/lean-path && -s $checker_dir/$1/modules ]] || { echo "error: no replay plan $1" >&2; exit 1; }
}

# The toolchain, root's extract of the caller's (lean --print-prefix, resolved), and the checks,
# root's extract of the caller's scripts/refinement: every check of the receipt runs from CHECKS.
tar -C "$caller_tc" -cf - . | sudo tar -C "$tc" --no-same-owner --no-same-permissions -xf -
tar -C . --exclude=__pycache__ -cf - scripts/refinement | sudo tar -C "$work/checks" --no-same-owner --no-same-permissions -xf -
sudo chmod -R a+rX,go-w,u-w "$tc" "$work/checks"
rootout "$logs/scripts.sha256" sh -c 'cd "$1" && find scripts/refinement -type f -print0 | sort -z | xargs -0 sha256sum' sh "$work/checks"
echo "$(wc -l < "$logs/scripts.sha256") check files recorded (scripts.sha256)"
pin=$rd/toolchain-v4.35.0.sha256
# The toolchain is the one the receipt pins (every file's bytes, every link and executable bit).
logged cap-check.txt "${K[@]}" / python3 -I "$chk" --verify-toolchain "$pin" "$tc"
trace_set=$(sudo "${K[@]}" / python3 -I -c 'import importlib.util, sys
s = importlib.util.spec_from_file_location("lcc", sys.argv[1]); m = sys.modules["lcc"] = importlib.util.module_from_spec(s)
s.loader.exec_module(m); print(",".join(m.TRACE_SET))' "$chk")
raw_set=$(sudo "${K[@]}" / python3 -I -c 'import importlib.util, sys
s = importlib.util.spec_from_file_location("lcc", sys.argv[1]); m = sys.modules["lcc"] = importlib.util.module_from_spec(s)
s.loader.exec_module(m); print(",".join(m.RAW_SET))' "$chk")
# The trace invocation, the same for every traced build and recorded in trace.argv (NUL after each
# argument). It has no --seccomp-bpf, so strace stops the build at every system call, not only the
# traced ones: with that filter, captures on Linux 7.0 had events of new threads, before strace saw
# their clone, whose arguments the check cannot read, and such an event fails the receipt.
trace_cmd=(strace -u rcptb -f -q -e signal=none -xx -y -v -s 268435456 -e "trace=$trace_set" -e "raw=$raw_set")
rootout "$logs/trace.argv" printf '%s\0' "${trace_cmd[@]}"

# WS, where the builds run: the build user's extract (new inodes) of the caller's checkout (all of
# it but .git and OUT), whose checks must be the recorded ones. The stream gives every entry read
# (and search, for directories and executables) to all: the check user's tar -c of WS for the seal
# reads every file, and a package's git leaves some its owner's only (0600 .promisor packs). A
# file a build makes its owner's only fails the seal; nothing is read past it.
excl=(--exclude=./.git)
case $out/ in "$PWD"/*) excl+=("--exclude=./${out#"$PWD"/}") ;; esac
tar -C . "${excl[@]}" --mode=a+rX -cf - . | sudo "${B[@]}" "$ws" tar -xf -
sudo "${K[@]}" "$ws" sha256sum --quiet --strict -c "$logs/scripts.sha256"

# bounded CMD...: CMD in WS with an environment of ROOT_ENV's names only (the check refuses a root
# lake with any other), RLIMIT_DATA of DATA MB for it and everything it starts and no_new_privs, so
# no process regains what these took away. RLIMIT_DATA is an address-space backstop, not an RSS cap
# or a second -M: it counts every private writable mapping, the 1 GB stack Lean reserves for each of
# its threads among them (a Lean elaborating nothing has 7 GB of VmData and 0.45 GB resident), so
# DATA is the builds' measured peak VmData (vm-peak.txt) with headroom. The evidence for the cap is
# the check's: -M CAP on each compile's argv and in its recorded trace. Run by root, before strace
# drops to the build user.
bounded=(env -i -C "$ws" "PATH=$tc/bin:/usr/bin:/bin" "HOME=$hb" "LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
  "UV_USE_IO_URING=$UV_USE_IO_URING" "LANG=C.UTF-8" prlimit --data=$((data_mb * 1048576)) setpriv --no-new-privs)

# traced NAME LOG CMD...: root's strace -f, with the check's trace set, runs CMD bounded as the
# build user (-u), under /usr/bin/time -v (into LOGS/LOG.time), its output into LOGS/LOG.log, and
# the check user redacts the capture into EV/NAME.strace.gz as it is written (strace waits for the
# redaction to finish before it exits), with vm-peak.py sampling the build user's processes into
# EV/LOG.vm.tsv; on failure, the log's tail. No process of the build user's may outlive it.
traced() {
  local name=$1 log=$2 status=0 sampler redact; shift 2
  sudo "${K[@]}" / python3 -I "$rd/vm-peak.py" "$ev/$log.vm.tsv" 0.2 "$ub" < /dev/null & sampler=$!
  redact=$(printf '%q ' setpriv "--reuid=$uk" "--regid=$gk" --clear-groups --no-new-privs env -i PATH=/usr/bin:/bin \
    LANG=C.UTF-8 python3 -I "$chk" --redact - "$ev/$name.strace.gz")
  sudo sh -c 'f=$1; shift; exec "$@" > "$f" 2>&1' sh "$logs/$log.log" \
    "${bounded[@]}" /usr/bin/time -v -o "$logs/$log.time" \
    "${trace_cmd[@]}" -o "|$redact" "$@" || status=$?
  sudo kill -TERM "$sampler"; wait "$sampler" || true
  { awk -F'\t' -v build="$log" -v data="$data_mb" 'NR > 1 && $3 > m { m = $3; c = $2 }
      END { printf "%s: largest VmData %d MB (%s), RLIMIT_DATA %d MB\n", build, m / 1024, c, data }' \
      "$ev/$log.vm.tsv" || echo "$log: no VmData sample"; } | sudo tee -a "$logs/vm-peak.txt" > /dev/null
  [[ $status == 0 ]] || { tail -40 "$logs/$log.log" >&2; exit 1; }
  ! pgrep -u "$ub" > /dev/null || { echo "error: a process of the build user outlived $log" >&2; exit 1; }
  # The checks in WS are still the recorded ones.
  sudo "${K[@]}" "$ws" sha256sum --quiet --strict -c "$logs/scripts.sha256" \
    || { echo "error: $log changed scripts/refinement" >&2; exit 1; }
}

# consumer_env HOME TMPDIR: the environment of a consumer of the sealed copy: the sealed toolchain
# first on PATH, its user's HOME and TMPDIR, the Lean settings above, and git told to trust the
# root-owned checkout and take no locks, so nothing it runs writes into the sealed copy.
consumer_env() {
  echo "PATH=$sealed/toolchain/bin:/usr/local/bin:/usr/bin:/bin" "HOME=$1" "TMPDIR=$2" \
    "LEAN_NUM_THREADS=$LEAN_NUM_THREADS" "UV_USE_IO_URING=$UV_USE_IO_URING" "LANG=C.UTF-8" \
    GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory "GIT_CONFIG_VALUE_0=*" GIT_OPTIONAL_LOCKS=0
}

# verify: the sealed copy is still the tree the check user recorded, and WS's build the snapshot.
verify() {
  logged cap-check.txt "${K[@]}" / python3 -I "$chk" --verify-tree "$checker_dir/sealed.tree.gz" "$sealed"
  logged cap-check.txt "${K[@]}" "$ws" python3 -I "$chk" --verify-snapshot "$snap"
}

rev=$(git rev-parse --verify -q HEAD 2>/dev/null) || rev=${RECEIPT_REV:-unknown}
{
  echo "rev: $rev"
  echo "cap: $cap MB, RLIMIT_DATA: $data_mb MB, LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
  echo "lean-toolchain: $(cat lean-toolchain)"
  echo "lean: $("$tc/bin/lean" --version)"
  echo "lake: $("$tc/bin/lake" --version)"
  echo "host: $(uname -srm), $(nproc) cpus, $(free -g | awk '/^Mem:/ {print $2}') GB"
  echo "strace: $(strace -V | head -1)"
  echo "users: rcptb $ub:$gb (builds), rcptk $uk:$gk (checks), rcpta $ua:$ga (axiom pass), rcptt $ut:$gt (certifyTest); work: $work"
  echo "workspace: $ws"
} | rootout "$logs/env.txt" cat
cat "$logs/env.txt"

echo "running the checks' tests (log: $out/unit-tests.log)"
{ python3 -I scripts/refinement/test_lean_cap_check.py && python3 -I scripts/refinement/test_elab_scan.py \
  && python3 -I scripts/refinement/test_olean_pins.py; } \
  > "$out/unit-tests.log" 2>&1 || { tail -40 "$out/unit-tests.log" >&2; exit 1; }
tail -3 "$out/unit-tests.log"
rootout "$logs/limits.txt" "${bounded[@]}" setpriv "--reuid=$ub" "--regid=$gb" --clear-groups \
  bash -c 'env; grep -E "^Max data size" /proc/self/limits; grep NoNewPrivs /proc/self/status; id'
cat "$logs/limits.txt"

# The modules the nine SolidCore/Refinement/Axioms files import, which the axiom pass reads.
mapfile -t imports < <(for part in Main C4 MulX W4 CounterGeneric Contracts Token VerifyCounter Lanes; do
  sed -n 's/^import \([A-Za-z0-9_.]*\).*/\1/p' "$ws/SolidCore/Refinement/Axioms/$part.lean"
done | sort -u)

# The sources, before anything builds or runs elaboration code.
rootout "$logs/sources.sha256" "${K[@]}" "$ws" \
  sh -c "find . -path ./.lake/build -prune -o -name '*.lean' -type f -print0 | sort -z | xargs -0 sha256sum"
echo "$(wc -l < "$logs/sources.sha256") sources recorded (sources.sha256)"

# Fresh: every root-package output, so each root module the receipts use compiles here, captured.
# The axiom pass's imports build in the same run, beside Certify's long chain, rather than after it.
sudo "${B[@]}" "$ws" rm -rf .lake/build/lib .lake/build/ir .lake/build/bin
# And every package object, static library and extern object, so each one a root binary links
# (and each member of a library) is made in the capture.
sudo "${B[@]}" "$ws" python3 -I -c 'import importlib.util, os, sys
s = importlib.util.spec_from_file_location("lcc", sys.argv[1]); m = sys.modules["lcc"] = importlib.util.module_from_spec(s)
s.loader.exec_module(m)
n = {"object": 0, "library": 0, "extobj": 0, "departifact": 0, "depshared": 0, "deplake": 0}
for d in m.dep_builds("."):
    for top, dirs, names in os.walk(d):
        if top == d:
            dirs[:] = [x for x in dirs if x not in ("deps", "packages")]
        for name in names:
            p = os.path.join(top, name)
            if os.path.islink(p):
                continue
            kind = "object" if m.dep_object(p, (d,)) == ("object", p) else (m.dep_extern(p, (d,)) or m.dep_artifact(p, (d,)) or (None,))[0]
            if kind is not None:
                os.unlink(p)
                n[kind] += 1
print("%d package objects, %d static libraries, %d extern objects, %d Lean artifacts, %d shared libraries and %d other files of Lake'"'"'s removed"
      % (n["object"], n["library"], n["extobj"], n["departifact"], n["depshared"], n["deplake"]))' "$chk"
echo "building Certify certify certifyTest, ${pinned_modules[*]} and the axiom pass's ${#imports[@]} imports (log: $logs/build.log)"
traced build build "$tc/bin/lake" -R -v build --no-cache -KleanMemory="$cap" \
  Certify certify certifyTest "${pinned_modules[@]}" "${imports[@]}"

logged cap-check.txt "${K[@]}" "$ws" python3 -I "$chk" --lean "$tc/bin/lean" --out "$ev" \
  --execve "$ev/build.strace.gz" "$logs/build.log" "$cap"

# SolidCore's generic kernel checks (CI builds them as roots of SolidCore), each compiled afresh.
generic=()
for t in CanonCmpTests CleanHighTests CommTests FieldTests ModTests; do
  generic+=("SolidCore.Refinement.Generic.$t")
  sudo "${B[@]}" "$ws" sh -c 'rm -f ".lake/build/lib/lean/SolidCore/Refinement/Generic/$1".* ".lake/build/ir/SolidCore/Refinement/Generic/$1".*' sh "$t"
done
echo "building the generic kernel checks ${generic[*]} (log: $logs/generic-tests.log)"
traced generic generic-tests "$tc/bin/lake" -R -v build --no-cache -KleanMemory="$cap" \
  "${generic[@]}"
compiled=()
for m in "${generic[@]}"; do compiled+=(--compiled "$m"); done
logged cap-check.txt "${K[@]}" "$ws" python3 -I "$chk" "${compiled[@]}" --lean "$tc/bin/lean" --out "$ev" \
  --execve "$ev/generic.strace.gz" --execve "$ev/build.strace.gz" "$logs/generic-tests.log" "$cap"

# The axiom pass reads the built modules its files import; the fresh build made them, so this build
# only replays them, and the check credits each to its compile in the first capture.
echo "building the axiom pass's ${#imports[@]} imports (log: $logs/prereq-build.log)"
traced prereq prereq-build "$tc/bin/lake" -R -v build --no-cache -KleanMemory="$cap" \
  "${imports[@]}"

logged cap-check.txt "${K[@]}" "$ws" python3 -I "$chk" --may-be-empty --lean "$tc/bin/lean" --out "$ev" \
  --snapshot "$ev/build.snapshot.json" --execve "$ev/prereq.strace.gz" --execve "$ev/build.strace.gz" \
  --execve "$ev/generic.strace.gz" "$logs/prereq-build.log" "$cap"

# The sealed copy the consumers read: root's, writable by no one else, and what the check credited.
# Root's tar -x, with --no-same-owner --no-same-permissions, extracts the stream the check user's
# tar -c writes of WS (new inodes: no descriptor a process of the builds kept reaches them), and the
# one root writes of TC; the checks of the copy run as the check user.
sealed=$(sudo mktemp -d /tmp/receipt-sealed.XXXXXX)
sudo mkdir "$sealed/ws" "$sealed/toolchain"
sudo bash -c 'set -o pipefail; "${@:2}" | tar -C "$1" --no-same-owner --no-same-permissions -xf -' \
  bash "$sealed/ws" "${K[@]}" "$ws" tar -cf - .
sudo bash -c 'set -o pipefail; tar -C "$1" -cf - . | tar -C "$2" --no-same-owner --no-same-permissions -xf -' \
  bash "$tc" "$sealed/toolchain"
sudo chmod -R a+rX,go-w,u-w "$sealed/ws" "$sealed/toolchain"
sudo chmod 755 "$sealed"
# CHECKER_DIR, root's: the snapshot the checks read, sealed as it is now (root writes what the check
# user's cat prints: root opens no path another user may change), what the checks print that a
# consumer or the replay reads, and WORK, the check user's (the relink's TMPDIR).
checker_dir=$(sudo mktemp -d /tmp/receipt-check.XXXXXX)
sudo chmod 755 "$checker_dir"
snap=$checker_dir/build.snapshot.json
sudo sh -c 'umask 222; f=$1; shift; exec "$@" > "$f"' sh "$snap" "${K[@]}" / cat "$ev/build.snapshot.json"
cmp "$snap" "$ev/build.snapshot.json"
sudo install -d -o "$uk" -g "$gk" -m 755 "$checker_dir/work"
checker_tmp=$checker_dir/work
echo "sealed copy: $sealed; checks as rcptk in $checker_tmp" | sudo tee -a "$logs/cap-check.txt"
logged cap-check.txt "${K[@]}" / sh -c 'echo "sealed checks run as uid $(id -u) gid $(id -g) groups $(id -G), $(grep NoNewPrivs /proc/self/status)"'
# The sealed checks are the ones recorded before anything built.
logged cap-check.txt "${K[@]}" "$sealed/ws" sha256sum --quiet --strict -c "$logs/scripts.sha256"
echo "the sealed checks match scripts.sha256" | sudo tee -a "$logs/cap-check.txt"
rootfile "$checker_dir/sealed.tree.gz" "${K[@]}" / python3 -I "$chk" --tree "$sealed" -
logged cap-check.txt "${K[@]}" / python3 -I "$chk" --verify-toolchain "$pin" "$sealed/toolchain"
logged cap-check.txt "${K[@]}" / python3 -I "$chk" --verify-sealed "$snap" "$sealed/ws/.lake/build"
# The olean pins of the build (olean-pins.txt): every module file of the sealed root's library and
# each package's, path packages' among them, in plan.py pins's format; the build at WS must have
# exactly those files, the pinned modules' among them.
required=()
for m in "${pinned_modules[@]}"; do required+=(--require "$m"); done
rootout "$logs/olean-pins.txt" "${K[@]}" / python3 -I "$rd/olean-pins.py" emit "$sealed/ws" "${required[@]}"
logged cap-check.txt "${K[@]}" / python3 -I "$rd/olean-pins.py" check "$logs/olean-pins.txt" "$ws" --workspace "$workspace" \
  "${required[@]}"
logged cap-check.txt "${K[@]}" / env "TMPDIR=$checker_tmp" python3 -I "$chk" --relink "$snap" "$sealed/ws" \
  "$ws" "$tc" "$sealed/toolchain"
logged cap-check.txt "${K[@]}" "$sealed/ws" sha256sum --quiet --strict -c "$logs/sources.sha256"
echo "the sealed sources match sources.sha256" | sudo tee -a "$logs/cap-check.txt"
verify
read -ra kenv < <(consumer_env "$hk" "$hk/tmp")
read -ra aenv < <(consumer_env "$ha" "$ha/tmp")
read -ra tenv < <(consumer_env "$ht" "$ht/tmp")

# The plan: the sealed root's and packages' libraries, each olean part the snapshot's, then the
# toolchain's, no module in two of them; the modules are every root module. And the sources' search
# path, from the builds' compiles (no Lake). Both are root's files, made before any consumer runs.
plan plan "${K[@]}" / python3 -I "$chk" --replay-plan "$pin" "$sealed/toolchain" - --ws "$sealed/ws" --snapshot "$snap"
rootfile "$checker_dir/src-path" "${K[@]}" / python3 -I "$chk" --src-path "$ws" "$sealed/ws" "$sealed/toolchain" \
  "$logs/build.log" "$logs/generic-tests.log" "$logs/prereq-build.log"
lean_path=$(cat "$checker_dir/plan/lean-path") src_path=$(cat "$checker_dir/src-path")
IFS=: read -ra src_dirs <<< "$src_path"
(( ${#src_dirs[@]} > 0 )) || { echo "error: an empty src-path" >&2; exit 1; }
for d in "${src_dirs[@]}"; do
  case $d/ in
    "$sealed"/ws/*) [[ -d $d && ! -L $d ]] || { echo "error: src-path entry $d is no directory" >&2; exit 1; } ;;
    *) echo "error: src-path entry $d is outside the sealed workspace" >&2; exit 1 ;;
  esac
done
# certifyTest's libraries: the sealed toolchain's, then each plan entry's lib (its lib/lean's parent).
ld_path=$sealed/toolchain/lib/lean:$sealed/toolchain/lib
IFS=: read -ra lean_dirs <<< "$lean_path"
for d in "${lean_dirs[@]}"; do
  case $d in "$sealed"/toolchain/*) ;; */lean) ld_path+=:${d%/lean} ;; esac
done

# certifyTest by its sealed path, as the test user, who can write nothing the checks, the replay or
# the axiom pass read (the plan and src-path are root's), with no Lake.
echo "running certifyTest in the delegated cgroup (log: $logs/certifyTest.log)"
sudo sh -c 'f=$1; shift; exec "$@" > "$f" 2>&1' sh "$logs/certifyTest.log" \
  systemd-run --scope --quiet "${slice[@]}" -p Delegate=yes -p MemoryMax=12G -p MemorySwapMax=0 \
  env "U=$ut" "G=$gt" "W=$sealed/ws" "S=$slice_cg" bash -c '
    d=/sys/fs/cgroup$(sed -n "s/^0:://p" /proc/self/cgroup)
    echo "certifyTest cgroup: ${d#/sys/fs/cgroup}"
    [ -z "$S" ] || case ${d#/sys/fs/cgroup}/ in "$S"/*) ;; *) echo "error: certifyTest is not under $S" >&2; exit 1 ;; esac
    chown "$U:$G" "$d" "$d/cgroup.procs" "$d/cgroup.subtree_control" "$d/cgroup.threads"
    cd "$W" && exec setpriv --reuid="$U" --regid="$G" --clear-groups --no-new-privs "$@"' bash \
  env -i "${tenv[@]}" "LEAN_PATH=$lean_path" "LEAN_SRC_PATH=$src_path" "LEAN_SYSROOT=$sealed/toolchain" \
  "LD_LIBRARY_PATH=$ld_path" "$sealed/ws/.lake/build/bin/certifyTest" || { tail -40 "$logs/certifyTest.log" >&2; exit 1; }
tail -3 "$logs/certifyTest.log"
! pgrep -u "$ut" > /dev/null || { echo "error: a process of the test user outlived certifyTest" >&2; exit 1; }
# What certifyTest read is what the last check credited.
verify

# The axiom pass runs, as the audit user, the sealed toolchain's lean by its path (never Lake's or
# PATH's) on the plan's search path, the one leanchecker replays; the sources' search path, which
# only the closures use, is src-path's, each entry a directory of the sealed workspace. Its logs and
# closures are the audit user's, which no other user may write; once no process of the audit
# user's remains, root copies the regular files among them (each the audit user's, with one link)
# into AXIOM.
echo "running the axiom pass (log: $logs/axiom-audit.log)"
status=0
sudo sh -c 'f=$1; shift; exec "$@" > "$f" 2>&1' sh "$logs/axiom-audit.log" \
  "${A[@]}" "$sealed/ws" env -i "${aenv[@]}" "AXIOM_MEMORY=$cap" "AXIOM_OUT=$ha/out" \
  "AXIOM_TOOLCHAIN=$sealed/toolchain" "AXIOM_LEAN_PATH=$lean_path" \
  "AXIOM_SRC_PATH=$src_path" scripts/refinement/axiom-audit.sh || status=$?
echo "axiom pass: exit $status" | sudo tee -a "$logs/axiom-audit.log" > /dev/null
! pgrep -u "$ua" > /dev/null || { echo "error: a process of the audit user outlived the axiom pass" >&2; exit 1; }
sudo find "$ha/out" -maxdepth 1 -type f -user "$ua" -links 1 \( -name 'axiom-*.log' -o -name 'axiom-closure-*.txt' \) \
  -exec cp -t "$work/axiom/" {} +
tail -5 "$logs/axiom-audit.log"
[[ $status == 0 ]] || { echo "error: the axiom pass failed (exit $status)" >&2; exit 1; }
# What the axiom pass read is what the last check credited.
verify

# replay PLAN JOBS LOG: the sealed toolchain's leanchecker (by its path, not PATH's) on each module
# PLAN names (--replay-plan's, root's files), JOBS at a time, eight to a process, as the check
# user, with PLAN's search path and the sealed toolchain as its sysroot only: no Lake, no workspace
# configuration and no caller environment decide which files it reads. Its output goes to LOGS/LOG,
# root's. A module argument that is empty or starts with '-' (which leanchecker would read as an
# option) stops it. Prints "ok: MODULES" for each process that passed.
replay() {
  logged "$3" "${K[@]}" / env -i "PATH=$sealed/toolchain/bin:/usr/bin:/bin" "LEAN_SYSROOT=$sealed/toolchain" \
    "LEAN_PATH=$(cat "$1/lean-path")" "LEAN_NUM_THREADS=$LEAN_NUM_THREADS" LANG=C.UTF-8 \
    /usr/bin/xargs -d '\n' -a "$1/modules" -n 8 -P "$2" \
    sh -c 'for a; do case $a in ""|-*) echo "refused: module argument [$a]"; exit 1 ;; esac; done; "$0" "$@" && echo "ok: $*"' \
    "$sealed/toolchain/bin/leanchecker"
}

# The kernel replays every root module the sealed build has. The cap check binds each olean to a
# capped compile and the axiom pass reads what the environment says; neither is the kernel: a
# run_cmd may add a declaration without the kernel checking it (the control below, which compiles
# and whose #print axioms names none), so leanchecker checks every declaration of each module again.
echo "kernel control: a theorem of False added without the kernel (log: $logs/kernel-control.log)"
kc=$hk/tmp/kc
sudo "${K[@]}" / mkdir -m 755 "$kc"
sudo "${K[@]}" "$kc" sh -c 'cat > KernelControl.lean' <<'EOF'
import Lean
open Lean Elab Command
run_cmd liftCoreM do
  let ty := mkConst (Name.mkSimple "False")
  let val := mkConst (Name.mkStr (Name.mkSimple "True") "intro")
  let decl := Declaration.thmDecl { name := Name.mkSimple "bad", levelParams := [], type := ty, value := val }
  match (← getEnv).addDeclCore 0 0 decl none false with
  | Except.ok env => setEnv env
  | Except.error _ => throwError "addDeclCore failed"
theorem bad' : False := bad
EOF
printf '%s\n' 'import KernelControl' "#print axioms bad'" | sudo "${K[@]}" "$kc" sh -c 'cat > KernelControlAxioms.lean'
kc_lean_path=$kc:$sealed/toolchain/lib/lean
echo "== lean KernelControl.lean (must succeed)" | sudo tee -a "$logs/kernel-control.log" > /dev/null
logged kernel-control.log "${K[@]}" "$kc" env -i "${kenv[@]}" "LEAN_PATH=$kc_lean_path" \
  "$sealed/toolchain/bin/lean" -o KernelControl.olean KernelControl.lean > /dev/null
echo "exit 0" | sudo tee -a "$logs/kernel-control.log" > /dev/null
echo "== lean KernelControlAxioms.lean (must name no axiom)" | sudo tee -a "$logs/kernel-control.log" > /dev/null
logged kernel-control.log "${K[@]}" "$kc" env -i "${kenv[@]}" "LEAN_PATH=$kc_lean_path" \
  "$sealed/toolchain/bin/lean" KernelControlAxioms.lean > /dev/null
grep -q "'bad'' does not depend on any axioms" "$logs/kernel-control.log" \
  || { echo "error: the control's #print axioms named an axiom" >&2; exit 1; }
echo "== leanchecker KernelControl, replayed as the root modules are (must fail)" | sudo tee -a "$logs/kernel-control.log" > /dev/null
plan plan-kc "${K[@]}" / python3 -I "$chk" --replay-plan "$pin" "$sealed/toolchain" - --root "$kc"
sudo sh -c 'cat "$1" >> "$2"' sh "$checker_dir/plan-kc.txt" "$logs/kernel-control.log"
kc_status=0
replay "$checker_dir/plan-kc" 1 kernel-control.log > /dev/null || kc_status=$?
echo "exit $kc_status" | sudo tee -a "$logs/kernel-control.log" > /dev/null
[[ $kc_status != 0 ]] && grep -q 'found a problem in KernelControl' "$logs/kernel-control.log" \
  || { echo "error: leanchecker accepted the kernel control" >&2; exit 1; }
tail -4 "$logs/kernel-control.log"

mapfile -t roots < "$checker_dir/plan/modules"
kc_jobs=$(( $(nproc) / 2 ))
mem_jobs=$(( $(free -g | awk '/^Mem:/ {print $2}') / 8 ))
(( mem_jobs < kc_jobs )) && kc_jobs=$mem_jobs
(( kc_jobs >= 1 )) || kc_jobs=1
echo "replaying ${#roots[@]} root modules through the kernel, $kc_jobs at a time (log: $logs/leanchecker.log)"
kc_status=0
replay "$checker_dir/plan" "$kc_jobs" leanchecker.log > /dev/null || kc_status=$?
# Every module the plan names is in exactly one "ok:" line of root's log.
replayed=$(sed -n 's/^ok: //p' "$logs/leanchecker.log" | tr ' ' '\n' | grep . | sort) || true
kc_ok=$(grep -c . <<< "$replayed") || true
same=no
[[ -n $replayed && $replayed == "$(sort "$checker_dir/plan/modules")" ]] && same=yes
echo "leanchecker: $kc_ok of ${#roots[@]} root modules replayed, the plan's each once: $same, exit $kc_status" \
  | sudo tee -a "$logs/leanchecker.log"
[[ $kc_status == 0 && $same == yes ]] || { grep -v '^ok: ' "$logs/leanchecker.log" | tail -40 >&2; exit 1; }
# What leanchecker read is what the last check credited.
verify

echo "scanning elaboration-time code (log: $logs/elab-scan.txt)"
logged elab-scan.txt "${K[@]}" / python3 -I "$rd/elab-scan.py" --root "$ws" --toolchain "$tc" \
  --toolchain "$sealed/toolchain" --log "$logs/build.log" --log "$logs/generic-tests.log" \
  --log "$logs/prereq-build.log" "$rd/elab-allow.tsv" "$sealed/ws" "$work/axiom"/axiom-closure-*.txt
exit "$status"
