#!/usr/bin/env python3
"""Samples every process of UID (default the caller's) each INTERVAL seconds until killed, and
writes per process (pid, comm) the largest VmData and VmRSS seen and the last VmHWM and VmPeak, in
kB, as TSV to OUT (rewritten each 10 s and on SIGTERM). Usage: vm-peak.py OUT [INTERVAL [UID]]."""
import os, sys, time, signal
out, interval = sys.argv[1], float(sys.argv[2]) if len(sys.argv) > 2 else 0.2
uid = int(sys.argv[3]) if len(sys.argv) > 3 else os.getuid()
seen = {}
def dump(*_):
    tmp = out + ".tmp"
    with open(tmp, "w") as f:
        f.write("pid\tcomm\tmax_VmData_kB\tmax_VmRSS_kB\tVmHWM_kB\tVmPeak_kB\tsamples\n")
        for (pid, comm), v in sorted(seen.items(), key=lambda kv: -kv[1][0]):
            f.write(f"{pid}\t{comm}\t{v[0]}\t{v[1]}\t{v[2]}\t{v[3]}\t{v[4]}\n")
    os.replace(tmp, out)
    if _:
        sys.exit(0)
signal.signal(signal.SIGTERM, dump)
last = time.time()
while True:
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            with open(f"/proc/{d}/status") as f:
                st = dict(l.split(":", 1) for l in f if ":" in l)
        except OSError:
            continue
        if int(st.get("Uid", "-1").split()[0]) != uid or "VmData" not in st:
            continue
        k = lambda n: int(st.get(n, "0 kB").split()[0])
        key = (int(d), st["Name"].strip())
        v = seen.get(key, [0, 0, 0, 0, 0])
        seen[key] = [max(v[0], k("VmData")), max(v[1], k("VmRSS")), k("VmHWM"), k("VmPeak"), v[4] + 1]
    if time.time() - last > 10:
        dump(); last = time.time()
    time.sleep(interval)
