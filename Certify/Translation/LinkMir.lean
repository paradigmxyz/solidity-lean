import Certify.Translation.LinkEvm
import SolarTV.MIR.Program

/-!
# Linking word reads across internal calls

Filling a module commutes with each machine step. This includes instructions
saved in a suspended caller, not just blocks entered from the module table.
-/

namespace Certify.Translation.Link.Mir
open SolarTV SolarTV.Machine SolarTV.MIR.Lowered EvmRules

def instr (v : Values) : Inst → Inst
  | .effect (some d) (.immutable id 32 .word) [] => .word d (.const (v id))
  | i => i

def fillBlock (v : Values) (b : Block) : Block :=
  { b with insts := b.insts.map (instr v) }

def fillFn (v : Values) (f : Function) : Function :=
  { f with blocks := f.blocks.map (fillBlock v) }

def fill (v : Values) (m : Module) : Module :=
  { m with functions := m.functions.map (fillFn v) }

def resume (v : Values) (r : Return) : Return :=
  { r with rest := r.rest.map (instr v) }

def position (v : Values) : Pos → Pos
  | .enter f prev b => .enter f prev b
  | .resume f b is t => .resume f b (is.map (instr v)) t

def frame (v : Values) (x : Frame) : Frame :=
  (x.1.map (resume v), position v x.2.1, x.2.2)

def mapStep (v : Values) := Option.map (Sum.map (id : Halt × State → _) (frame v))

variable {v : Values} {o : Oracle}

theorem exec_fill (h : Agrees o v) (call : Call) (is : List Inst) (env : Env) (s : State) :
    execInsts o call (is.map (instr v)) env s = execInsts o call is env s := by
  induction is generalizing env s with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons]
    conv => lhs; arg 3; arg 1; unfold instr
    split
    · rename_i d key
      simp only [execInsts, List.map_nil, Effect.apply, ImmutableRead.apply, immutableWord,
        show ¬ (32 : Nat) < 32 by decide, ↓reduceIte, h key, Operand.eval, ih]
    · cases i <;> try simp only [execInsts, ih]
      case alloc _ a _ => cases a <;> simp only [execInsts, ih]

theorem split_fill (v : Values) (is : List Inst) :
    splitCall (is.map (instr v)) =
      ((splitCall is).1.map (instr v), (splitCall is).2.map fun (d, c, a, e, p, tail) =>
        (d, c, a, e, p, tail.map (instr v))) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons]
    generalize h : instr v i = j
    unfold instr at h
    split at h
    · subst j
      simp only [splitCall, ih]
      cases splitCall is
      rfl
    · subst j
      have kept : instr v i = i := by
        unfold instr
        split
        · rename_i miss; exact (miss _ _ rfl).elim
        · rfl
      cases i <;> simp only [splitCall, ih, List.map_cons, kept] <;> cases splitCall is <;> rfl

theorem segment_fill (h : Agrees o v) (call : Call) (m : Module) (stack : List Return)
    (fn b : Nat) (is : List Inst) (term : Terminator) (env : Env) (s : State) :
    segment o call (fill v m) (stack.map (resume v)) fn b (is.map (instr v)) term env s =
      mapStep v (segment o call m stack fn b is term env s) := by
  rw [segment, split_fill, segment]
  rcases splitCall is with ⟨front, _ | ⟨d, callee, args, extras, publish, tail⟩⟩
  · simp only [Option.map_none, exec_fill h]
    cases execInsts o call front env s with
    | none => rfl
    | some pair =>
      rcases pair with ⟨locals, state⟩
      cases term <;> try rfl
      case tailCall idx params =>
        simp only [fill, List.getElem?_map]
        cases m.functions[idx]? with
        | none => rfl
        | some g =>
          simp only [Option.map_some, fillFn]
          cases bindParams g.params (params.map (Operand.eval locals)) (fun _ => 0) <;> rfl
      case leave vs =>
        cases stack with
        | nil => rfl
        | cons r rs =>
          simp only [List.map_cons, resume]
          cases bindResults r.env r.dst r.extras (vs.map (Operand.eval locals)) <;> rfl
  · simp only [Option.map_some, exec_fill h]
    cases execInsts o call front env s with
    | none => rfl
    | some pair =>
      rcases pair with ⟨locals, state⟩
      simp only [fill, List.getElem?_map]
      cases m.functions[callee]? with
      | none => rfl
      | some g =>
        simp only [Option.map_some, fillFn]
        cases bindParams g.params (args.map (Operand.eval locals)) (fun _ => 0) <;> rfl

theorem moduleBlock_fill (h : Agrees o v) (call : Call) (m : Module) (x : Frame) :
    moduleBlock o call (fill v m) (frame v x) = mapStep v (moduleBlock o call m x) := by
  rcases x with ⟨stack, pos, env, s⟩
  cases pos with
  | resume => exact segment_fill h ..
  | enter fn prev b =>
    simp only [frame, position, moduleBlock, fill, List.getElem?_map]
    cases m.functions[fn]? with
    | none => rfl
    | some f =>
      simp only [Option.map_some, fillFn, List.getElem?_map]
      cases f.blocks[b]? with
      | none => rfl
      | some blk =>
        simp only [Option.map_some, fillBlock]
        cases bindPhis env prev blk.phis env with
        | none => rfl
        | some locals => exact segment_fill h ..

theorem iterate_fill (h : Agrees o v) (call : Call) (m : Module) (n : Nat) (x : Frame) :
    iterate (moduleBlock o call (fill v m)) n (frame v x) =
      iterate (moduleBlock o call m) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate, iterate, moduleBlock_fill h]
    rcases moduleBlock o call m x with _ | (r | y)
    · rfl
    · rfl
    · exact ih y

theorem run_fill (h : Agrees o v) (call : Call) (m : Module) (n : Nat) :
    Module.run o (fill v m) call n = Module.run o m call n := by
  have start : (fill v m).startState (State.initial call) = m.startState (State.initial call) := by
    simp only [Module.startState, fill, List.getElem?_map]
    cases m.functions[m.entry]? <;> rfl
  rw [Module.run, Module.run, start]
  exact iterate_fill h call m n ([], .enter m.entry 0 0, fun _ => 0, m.startState (State.initial call))

end Certify.Translation.Link.Mir
