module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosemary U. Adejoh, Andreas Jakoby, Sneha
   Mohanty, Christian Schindelhauer, "The 2D Ray Tracing Problem using ABCD Lenses and Mirrors
   is Turing Complete", arXiv:2606.24218, https://arxiv.org/abs/2606.24218. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2606_24218.Defs
public import PaperLib.Computability.Halting.MinskyMachine
public import PaperLib.Computability.Halting.MinskyUndecidability

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Computability.RE

/-!
# Universal Simulation of Two-Register Minsky Machines by Alternating Quadruple RTMs

Constructive proof under standard Lean axioms (following Bennett 1973 and Morita 2017) that any
finite-state deterministic two-register Minsky machine `M : Minsky.Machine (Fin q)` starting at
`s₀ : Fin q` is simulated by an alternating quadruple-form Reversible Turing Machine
`simMinskyRTM M s₀ : QuadRTM (MinskyRTMState q)` over `RTMSymbol = {zero, one, blank}` with a
dedicated non-reentrant initial state `q0` (`simMinskyRTM_start_no_in`). Combining with
`Minsky.Machine.exists_undecidable_halts` yields `exists_undecidable_quadRTM` and
`exists_undecidable_quadRTM_start_no_in`.
-/

namespace Papers.arxiv_2606_24218

public section

/-! ## Section 1: Tape Layout and Operations -/

private def bitSym (b : Bool) : RTMSymbol := if b then .one else .zero
private def histSyms (hist : List Bool) : List RTMSymbol := hist.map bitSym
private def regSyms (r₁ r₂ : ℕ) : List RTMSymbol :=
  List.replicate r₁ .one ++ [.zero] ++ List.replicate r₂ .one ++ [.zero]
private def minskyTape (hist : List Bool) (r₁ r₂ : ℕ) : Turing.Tape RTMSymbol :=
  ⟨.blank, Turing.ListBlank.mk (histSyms hist), Turing.ListBlank.mk (regSyms r₁ r₂)⟩

/-- Initial RTM tape encoding two Minsky register values `(r₁, r₂)` with empty history:
head on `β`, blank left half, and `1^r₁ 0 1^r₂ 0` on the right. -/
def encodeMinskyRegs (r₁ r₂ : ℕ) : Turing.Tape RTMSymbol := minskyTape [] r₁ r₂

private def listPush (xs : List RTMSymbol) (L : Turing.ListBlank RTMSymbol) :
    Turing.ListBlank RTMSymbol := xs.foldr (fun s l => l.cons s) L

private lemma listPush_nil (L : Turing.ListBlank RTMSymbol) : listPush [] L = L := rfl
private lemma listPush_cons (x : RTMSymbol) (xs : List RTMSymbol) (L : Turing.ListBlank RTMSymbol) :
    listPush (x :: xs) L = (listPush xs L).cons x := rfl
private lemma listPush_append (xs ys : List RTMSymbol) (L : Turing.ListBlank RTMSymbol) :
    listPush (xs ++ ys) L = listPush xs (listPush ys L) := by
  induction xs with | nil => rfl | cons x xs ih => simp [listPush_cons, ih]
private lemma listPush_empty_eq_mk (xs : List RTMSymbol) :
    listPush xs (∅ : Turing.ListBlank RTMSymbol) = Turing.ListBlank.mk xs := by
  induction xs with | nil => rfl | cons x xs ih => rw [listPush_cons, ih, Turing.ListBlank.cons_mk]
private lemma listBlank_mk_nil : Turing.ListBlank.mk ([] : List RTMSymbol) = ∅ := rfl
private lemma listBlank_cons_blank_empty :
    (∅ : Turing.ListBlank RTMSymbol).cons .blank = (∅ : Turing.ListBlank RTMSymbol) := by
  ext i; cases i <;> rfl
private lemma listBlank_head_empty : (∅ : Turing.ListBlank RTMSymbol).head = .blank := rfl
private lemma listBlank_tail_empty :
    (∅ : Turing.ListBlank RTMSymbol).tail = (∅ : Turing.ListBlank RTMSymbol) := rfl

private lemma histSyms_is01 (hist : List Bool) : ∀ x ∈ histSyms hist, x = .zero ∨ x = .one := by
  intro x hx; simp only [histSyms, List.mem_map] at hx
  rcases hx with ⟨b, _, rfl⟩; cases b <;> simp [bitSym]

private lemma regSyms_is01 (r₁ r₂ : ℕ) : ∀ x ∈ regSyms r₁ r₂, x = .zero ∨ x = .one := by
  intro x hx; simp only [regSyms, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) <;> simp

/-! ## Section 2: Generic `QuadRTM` Stepping, Reachability, and Loop Combinators -/

private lemma rtmSrc_c {Q : Type*} {p q : Q} {x z : RTMSymbol} :
    (RTMTrans.comp p x z q).src = p := rfl
private lemma rtmSrc_m {Q : Type*} {p q : Q} {d : RTMDir} : (RTMTrans.move p d q).src = p := rfl
private lemma rtmDst_c {Q : Type*} {p q : Q} {x z : RTMSymbol} :
    (RTMTrans.comp p x z q).dst = q := rfl
private lemma rtmDst_m {Q : Type*} {p q : Q} {d : RTMDir} : (RTMTrans.move p d q).dst = q := rfl

section GenericRTM
variable {Q : Type*} [DecidableEq Q]

private lemma quadRTM_step_of_mem_rule (M : QuadRTM Q) {r : RTMTrans Q} (hr : r ∈ M.rules)
    {c c' : RTMConfig Q} (happ : r.applyConfig c = some c') : M.step c = some c' := by
  rw [QuadRTM.step_eq_findSome, List.findSome?_eq_some_iff]
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hr
  refine ⟨l₁, r, l₂, hsplit, happ, fun r' hr' => ?_⟩
  have hr'_mem : r' ∈ M.rules := by rw [hsplit]; simp [hr']
  have hne : r' ≠ r := fun heq => by
    subst heq; have hnd := M.nodup; rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 _ hr' _ (List.mem_cons_self ..) rfl
  rcases c with ⟨p, T⟩
  by_cases hsrc : r'.src = r.src
  · obtain ⟨p₀, x₁, z₁, q₁, x₂, z₂, q₂, rfl, rfl, hx⟩ := M.forwardDet r' hr'_mem r hr hne hsrc
    simp only [RTMTrans.applyConfig_comp] at happ ⊢
    split_ifs at happ with h; simp [h.1, h.2, hx.symm]
  · cases r <;> cases r' <;> simp only [rtmSrc_c, rtmSrc_m, RTMTrans.applyConfig_comp,
      RTMTrans.applyConfig_move] at hsrc happ ⊢ <;> split_ifs at happ ⊢ <;> simp_all
private lemma quadRTM_step_of_mem_comp (M : QuadRTM Q) {p q : Q} {x z : RTMSymbol}
    (hr : RTMTrans.comp p x z q ∈ M.rules) {T : Turing.Tape RTMSymbol} (hhead : T.head = x) :
    M.step (p, T) = some (q, T.write z) := quadRTM_step_of_mem_rule M hr (by simp [hhead])
private lemma quadRTM_step_of_mem_move (M : QuadRTM Q) {p q : Q} {d : RTMDir}
    (hr : RTMTrans.move p d q ∈ M.rules) (T : Turing.Tape RTMSymbol) :
    M.step (p, T) = some (q, d.applyTape T) := quadRTM_step_of_mem_rule M hr (by simp)
private lemma quadRTM_step_qf (M : QuadRTM Q) (T : Turing.Tape RTMSymbol) :
    M.step (M.qf, T) = none := by
  rw [QuadRTM.step_eq_findSome, List.findSome?_eq_none_iff]
  intro r hr; have hne := M.halt_no_out r hr
  cases r <;> (simp only [rtmSrc_c, rtmSrc_m] at hne; simp [Ne.symm hne])
private lemma quadRTM_evalSteps_one (M : QuadRTM Q) (c : RTMConfig Q) :
    M.evalSteps 1 c = M.step c := by
  rw [QuadRTM.evalSteps_succ, QuadRTM.evalSteps_zero, Option.bind_some]

private lemma quadRTM_evalSteps_add (M : QuadRTM Q) (m n : ℕ) (c : RTMConfig Q) :
    M.evalSteps (m + n) c = (M.evalSteps m c).bind (M.evalSteps n) := by
  induction n with
  | zero => simp only [Nat.add_zero, QuadRTM.evalSteps_zero]; cases M.evalSteps m c <;> rfl
  | succ k ih =>
    rw [← Nat.add_assoc, QuadRTM.evalSteps_succ, ih]
    cases M.evalSteps m c with
    | none => rfl | some _ => simp only [Option.bind_some, QuadRTM.evalSteps_succ]

private lemma quadRTM_evalSteps_none_of_qf (M : QuadRTM Q) {T : Turing.Tape RTMSymbol}
    {k : ℕ} (hk : 0 < k) : M.evalSteps k (M.qf, T) = none := by
  cases k with
  | zero => omega
  | succ m =>
    rw [show m + 1 = 1 + m by omega, quadRTM_evalSteps_add, quadRTM_evalSteps_one, quadRTM_step_qf]
    rfl

private def Reaches (M : QuadRTM Q) (c₁ c₂ : RTMConfig Q) : Prop := ∃ k, M.evalSteps k c₁ = some c₂
private def ReachesPos (M : QuadRTM Q) (c₁ c₂ : RTMConfig Q) : Prop :=
  ∃ k > 0, M.evalSteps k c₁ = some c₂
private lemma Reaches.refl (M : QuadRTM Q) (c : RTMConfig Q) : Reaches M c c :=
  ⟨0, QuadRTM.evalSteps_zero M c⟩
private lemma ReachesPos.toReaches {M : QuadRTM Q} {c₁ c₂ : RTMConfig Q}
    (h : ReachesPos M c₁ c₂) : Reaches M c₁ c₂ := let ⟨k, _, hk⟩ := h; ⟨k, hk⟩
private lemma ReachesPos.trans {M : QuadRTM Q} {c₁ c₂ c₃ : RTMConfig Q}
    (h₁ : ReachesPos M c₁ c₂) (h₂ : ReachesPos M c₂ c₃) : ReachesPos M c₁ c₃ :=
  let ⟨m, hm, h1⟩ := h₁; let ⟨n, hn, h2⟩ := h₂
  ⟨m + n, by omega, by rw [quadRTM_evalSteps_add, h1, Option.bind_some, h2]⟩
private lemma ReachesPos.transReaches {M : QuadRTM Q} {c₁ c₂ c₃ : RTMConfig Q}
    (h₁ : ReachesPos M c₁ c₂) (h₂ : Reaches M c₂ c₃) : ReachesPos M c₁ c₃ :=
  let ⟨m, hm, h1⟩ := h₁; let ⟨n, h2⟩ := h₂
  ⟨m + n, by omega, by rw [quadRTM_evalSteps_add, h1, Option.bind_some, h2]⟩
private lemma Reaches.transPos {M : QuadRTM Q} {c₁ c₂ c₃ : RTMConfig Q}
    (h₁ : Reaches M c₁ c₂) (h₂ : ReachesPos M c₂ c₃) : ReachesPos M c₁ c₃ :=
  let ⟨m, h1⟩ := h₁; let ⟨n, hn, h2⟩ := h₂
  ⟨m + n, by omega, by rw [quadRTM_evalSteps_add, h1, Option.bind_some, h2]⟩
private lemma ReachesPos.comp {M : QuadRTM Q} {p q : Q} {x z : RTMSymbol}
    (hr : RTMTrans.comp p x z q ∈ M.rules) {L R : Turing.ListBlank RTMSymbol} :
    ReachesPos M (p, ⟨x, L, R⟩) (q, ⟨z, L, R⟩) :=
  ⟨1, Nat.zero_lt_one, by rw [quadRTM_evalSteps_one, quadRTM_step_of_mem_comp M hr rfl]; rfl⟩
private lemma ReachesPos.moveRight {M : QuadRTM Q} {p q : Q}
    (hr : RTMTrans.move p .right q ∈ M.rules) (h : RTMSymbol) (L R : Turing.ListBlank RTMSymbol) :
    ReachesPos M (p, ⟨h, L, R⟩) (q, ⟨R.head, L.cons h, R.tail⟩) :=
  ⟨1, Nat.zero_lt_one, by
    rw [quadRTM_evalSteps_one, quadRTM_step_of_mem_move M hr, RTMDir.applyTape_right]; rfl⟩
private lemma ReachesPos.moveLeft {M : QuadRTM Q} {p q : Q}
    (hr : RTMTrans.move p .left q ∈ M.rules) (h : RTMSymbol) (L R : Turing.ListBlank RTMSymbol) :
    ReachesPos M (p, ⟨h, L, R⟩) (q, ⟨L.head, L.tail, R.cons h⟩) :=
  ⟨1, Nat.zero_lt_one, by
    rw [quadRTM_evalSteps_one, quadRTM_step_of_mem_move M hr, RTMDir.applyTape_left]; rfl⟩
private lemma ReachesPos.stepS {M : QuadRTM Q} {p m q : Q} {x z : RTMSymbol}
    (hc : RTMTrans.comp p x z m ∈ M.rules) (hm : RTMTrans.move m .stay q ∈ M.rules)
    {L R : Turing.ListBlank RTMSymbol} : ReachesPos M (p, ⟨x, L, R⟩) (q, ⟨z, L, R⟩) :=
  (ReachesPos.comp hc).trans ⟨1, Nat.zero_lt_one, by
    rw [quadRTM_evalSteps_one, quadRTM_step_of_mem_move M hm, RTMDir.applyTape_stay]⟩
private lemma ReachesPos.stepR {M : QuadRTM Q} {p m q : Q} {x z : RTMSymbol}
    (hc : RTMTrans.comp p x z m ∈ M.rules) (hm : RTMTrans.move m .right q ∈ M.rules)
    {L R : Turing.ListBlank RTMSymbol} :
    ReachesPos M (p, ⟨x, L, R⟩) (q, ⟨R.head, L.cons z, R.tail⟩) :=
  (ReachesPos.comp hc).trans (ReachesPos.moveRight hm z L R)
private lemma ReachesPos.stepL {M : QuadRTM Q} {p m q : Q} {x z : RTMSymbol}
    (hc : RTMTrans.comp p x z m ∈ M.rules) (hm : RTMTrans.move m .left q ∈ M.rules)
    {L R : Turing.ListBlank RTMSymbol} :
    ReachesPos M (p, ⟨x, L, R⟩) (q, ⟨L.head, L.tail, R.cons z⟩) :=
  (ReachesPos.comp hc).trans (ReachesPos.moveLeft hm z L R)

private lemma ReachesPos.walkRightPred {M : QuadRTM Q} {m c : Q} {P : RTMSymbol → Prop}
    (hm : RTMTrans.move m .right c ∈ M.rules) (hP : ∀ x, P x → RTMTrans.comp c x x m ∈ M.rules)
    (xs : List RTMSymbol) (hxs : ∀ x ∈ xs, P x) (h : RTMSymbol) (L R : Turing.ListBlank RTMSymbol) :
    ReachesPos M (m, ⟨h, L, listPush xs R⟩)
      (c, ⟨R.head, listPush (xs.reverse ++ [h]) L, R.tail⟩) := by
  induction xs generalizing h L with
  | nil => simpa [listPush_nil, listPush_cons] using ReachesPos.moveRight hm h L R
  | cons x ys ih =>
    have s1 : ReachesPos M (m, ⟨h, L, listPush (x :: ys) R⟩) (c, ⟨x, L.cons h, listPush ys R⟩) := by
      simpa [listPush_cons] using ReachesPos.moveRight hm h L ((listPush ys R).cons x)
    have s2 := ReachesPos.comp (hP x (hxs x (List.mem_cons_self ..)))
      (L := L.cons h) (R := listPush ys R)
    simpa [List.reverse_cons, List.append_assoc, listPush_append, listPush_cons, listPush_nil]
      using (s1.trans s2).trans (ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) x (L.cons h))

private lemma ReachesPos.walkLeftPred {M : QuadRTM Q} {m c : Q} {P : RTMSymbol → Prop}
    (hm : RTMTrans.move m .left c ∈ M.rules) (hP : ∀ x, P x → RTMTrans.comp c x x m ∈ M.rules)
    (xs : List RTMSymbol) (hxs : ∀ x ∈ xs, P x) (h : RTMSymbol) (L R : Turing.ListBlank RTMSymbol) :
    ReachesPos M (m, ⟨h, listPush xs L, R⟩)
      (c, ⟨L.head, L.tail, listPush (xs.reverse ++ [h]) R⟩) := by
  induction xs generalizing h R with
  | nil => simpa [listPush_nil, listPush_cons] using ReachesPos.moveLeft hm h L R
  | cons x ys ih =>
    have s1 : ReachesPos M (m, ⟨h, listPush (x :: ys) L, R⟩) (c, ⟨x, listPush ys L, R.cons h⟩) := by
      simpa [listPush_cons] using ReachesPos.moveLeft hm h ((listPush ys L).cons x) R
    have s2 := ReachesPos.comp (hP x (hxs x (List.mem_cons_self ..)))
      (L := listPush ys L) (R := R.cons h)
    simpa [List.reverse_cons, List.append_assoc, listPush_append, listPush_cons, listPush_nil]
      using (s1.trans s2).trans (ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) x (R.cons h))

private lemma ReachesPos.walkRight01 {M : QuadRTM Q} {m c : Q}
    (hm : RTMTrans.move m .right c ∈ M.rules)
    (h0 : RTMTrans.comp c .zero .zero m ∈ M.rules) (h1 : RTMTrans.comp c .one .one m ∈ M.rules)
    (xs : List RTMSymbol) (hxs : ∀ x ∈ xs, x = .zero ∨ x = .one)
    (h : RTMSymbol) (L R : Turing.ListBlank RTMSymbol) :
    ReachesPos M (m, ⟨h, L, listPush xs R⟩)
      (c, ⟨R.head, listPush (xs.reverse ++ [h]) L, R.tail⟩) :=
  ReachesPos.walkRightPred hm (fun _ hx => hx.elim (· ▸ h0) (· ▸ h1)) xs hxs h L R

private lemma ReachesPos.walkLeft01 {M : QuadRTM Q} {m c : Q}
    (hm : RTMTrans.move m .left c ∈ M.rules)
    (h0 : RTMTrans.comp c .zero .zero m ∈ M.rules) (h1 : RTMTrans.comp c .one .one m ∈ M.rules)
    (xs : List RTMSymbol) (hxs : ∀ x ∈ xs, x = .zero ∨ x = .one)
    (h : RTMSymbol) (L R : Turing.ListBlank RTMSymbol) :
    ReachesPos M (m, ⟨h, listPush xs L, R⟩)
      (c, ⟨L.head, L.tail, listPush (xs.reverse ++ [h]) R⟩) :=
  ReachesPos.walkLeftPred hm (fun _ hx => hx.elim (· ▸ h0) (· ▸ h1)) xs hxs h L R

private lemma ReachesPos.walkRightOnes {M : QuadRTM Q} {m c : Q}
    (hm : RTMTrans.move m .right c ∈ M.rules) (h1 : RTMTrans.comp c .one .one m ∈ M.rules)
    (k : ℕ) (h : RTMSymbol) (L R : Turing.ListBlank RTMSymbol) :
    ReachesPos M (m, ⟨h, L, listPush (List.replicate k .one) R⟩)
      (c, ⟨R.head, listPush (List.replicate k .one ++ [h]) L, R.tail⟩) := by
  simpa [List.reverse_replicate] using ReachesPos.walkRightPred (P := (· = .one)) hm
    (fun _ hx => hx.symm ▸ h1) (List.replicate k .one) (fun _ hx => (List.mem_replicate.mp hx).2)
    h L R

private lemma ReachesPos.walkLeftOnes {M : QuadRTM Q} {m c : Q}
    (hm : RTMTrans.move m .left c ∈ M.rules) (h1 : RTMTrans.comp c .one .one m ∈ M.rules)
    (k : ℕ) (h : RTMSymbol) (L R : Turing.ListBlank RTMSymbol) :
    ReachesPos M (m, ⟨h, listPush (List.replicate k .one) L, R⟩)
      (c, ⟨L.head, L.tail, listPush (List.replicate k .one ++ [h]) R⟩) := by
  simpa [List.reverse_replicate] using ReachesPos.walkLeftPred (P := (· = .one)) hm
    (fun _ hx => hx.symm ▸ h1) (List.replicate k .one) (fun _ hx => (List.mem_replicate.mp hx).2)
    h L R

end GenericRTM

/-! ## Section 3: Phase-1 Local Templates (Kernel-Verified by `decide`) -/

private inductive P1Local : Type
  | enter | c (i : Fin 13) | m (i : Fin 14) | exit (br : Fin 3)
  deriving DecidableEq
private inductive P1Kind : Type | halt | incR | decR | incL | decL deriving DecidableEq
private def p1LocalIsComp : P1Local → Bool | .enter | .c _ | .exit _ => true | .m _ => false
private def p1KindOf {S : Type*} : Option (Minsky.Instruction S) → P1Kind
  | none => .halt | some (.incRight _) => .incR | some (.decRight _ _) => .decR
  | some (.incLeft _) => .incL | some (.decLeft _ _) => .decL
private def symEq : RTMSymbol → RTMSymbol → Bool
  | .zero, .zero | .one, .one | .blank, .blank => true | _, _ => false
private lemma symEq_iff (a b : RTMSymbol) : symEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [symEq]
private def dirEq : RTMDir → RTMDir → Bool
  | .left, .left | .stay, .stay | .right, .right => true | _, _ => false
private lemma dirEq_iff (a b : RTMDir) : dirEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [dirEq]
private def p1TransEq : RTMTrans P1Local → RTMTrans P1Local → Bool
  | .comp p₁ x₁ z₁ q₁, .comp p₂ x₂ z₂ q₂ => (p₁ == p₂) && symEq x₁ x₂ && symEq z₁ z₂ && (q₁ == q₂)
  | .move p₁ d₁ q₁, .move p₂ d₂ q₂ => (p₁ == p₂) && dirEq d₁ d₂ && (q₁ == q₂)
  | _, _ => false
private lemma p1TransEq_iff (a b : RTMTrans P1Local) : p1TransEq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [p1TransEq, symEq_iff, dirEq_iff, Bool.and_eq_true, beq_iff_eq, and_assoc]

private def p1Template : P1Kind → List (RTMTrans P1Local)
  | .halt => [.comp .enter .blank .blank (.m 0), .move (.m 0) .stay (.exit 0)]
  | .incR =>
    [ .comp .enter .blank .blank (.m 0), .move (.m 0) .right (.c 0),
      .comp (.c 0) .zero .zero (.m 0), .comp (.c 0) .one .one (.m 0),
      .comp (.c 0) .blank .blank (.m 1), .move (.m 1) .left (.c 1), .comp (.c 1) .zero .one (.m 2),
      .move (.m 2) .right (.c 2), .comp (.c 2) .blank .zero (.m 3), .move (.m 3) .right (.c 3),
      .comp (.c 3) .blank .blank (.m 4), .move (.m 4) .left (.c 4),
      .comp (.c 4) .zero .zero (.m 4), .comp (.c 4) .one .one (.m 4),
      .comp (.c 4) .blank .blank (.m 5), .move (.m 5) .stay (.exit 0) ]
  | .decR =>
    [ .comp .enter .blank .blank (.m 0), .move (.m 0) .right (.c 0),
      .comp (.c 0) .zero .zero (.m 0), .comp (.c 0) .one .one (.m 0),
      .comp (.c 0) .blank .blank (.m 1), .move (.m 1) .left (.c 1),
      .comp (.c 1) .zero .zero (.m 2), .move (.m 2) .left (.c 2), .comp (.c 2) .zero .zero (.m 3),
      .move (.m 3) .left (.c 3), .comp (.c 3) .one .one (.m 3), .comp (.c 3) .blank .blank (.m 4),
      .move (.m 4) .stay (.exit 0), .comp (.c 2) .one .zero (.m 5), .move (.m 5) .right (.c 5),
      .comp (.c 5) .zero .blank (.m 6), .move (.m 6) .left (.c 6), .comp (.c 6) .zero .zero (.m 6),
      .comp (.c 6) .one .one (.m 6), .comp (.c 6) .blank .blank (.m 7),
      .move (.m 7) .stay (.exit 1) ]
  | .incL =>
    [ .comp .enter .blank .blank (.m 0), .move (.m 0) .right (.c 0),
      .comp (.c 0) .one .one (.m 0), .comp (.c 0) .zero .one (.m 1), .move (.m 1) .right (.c 1),
      .comp (.c 1) .zero .zero (.m 2), .move (.m 2) .right (.c 2),
      .comp (.c 2) .blank .zero (.m 3), .move (.m 3) .right (.c 3),
      .comp (.c 3) .blank .blank (.m 4), .move (.m 4) .left (.c 4),
      .comp (.c 4) .zero .zero (.m 4), .comp (.c 4) .one .one (.m 4),
      .comp (.c 4) .blank .blank (.m 5), .move (.m 5) .stay (.exit 0),
      .comp (.c 1) .one .zero (.m 6), .move (.m 6) .right (.c 6), .comp (.c 6) .one .one (.m 6),
      .comp (.c 6) .zero .one (.m 7), .move (.m 7) .right (.c 7), .comp (.c 7) .blank .zero (.m 8),
      .move (.m 8) .right (.c 8), .comp (.c 8) .blank .blank (.m 9), .move (.m 9) .left (.c 9),
      .comp (.c 9) .zero .zero (.m 9), .comp (.c 9) .one .one (.m 9),
      .comp (.c 9) .blank .blank (.m 10), .move (.m 10) .stay (.exit 1) ]
  | .decL =>
    [ .comp .enter .blank .blank (.m 0), .move (.m 0) .right (.c 0),
      .comp (.c 0) .one .one (.m 0), .comp (.c 0) .zero .zero (.m 1), .move (.m 1) .left (.c 1),
      .comp (.c 1) .blank .blank (.m 2), .move (.m 2) .stay (.exit 0),
      .comp (.c 1) .one .zero (.m 3), .move (.m 3) .right (.c 3), .comp (.c 3) .zero .zero (.m 4),
      .move (.m 4) .right (.c 4), .comp (.c 4) .zero .blank (.m 5), .move (.m 5) .left (.c 5),
      .comp (.c 5) .zero .zero (.m 5), .comp (.c 5) .one .one (.m 5),
      .comp (.c 5) .blank .blank (.m 6), .move (.m 6) .stay (.exit 1),
      .comp (.c 4) .one .one (.m 7), .move (.m 7) .left (.c 7), .comp (.c 7) .zero .blank (.m 8),
      .move (.m 8) .right (.c 8), .comp (.c 8) .one .one (.m 8), .comp (.c 8) .zero .blank (.m 9),
      .move (.m 9) .left (.c 9), .comp (.c 9) .one .zero (.m 10), .move (.m 10) .left (.c 10),
      .comp (.c 10) .one .one (.m 10), .comp (.c 10) .blank .one (.m 11),
      .move (.m 11) .left (.c 11), .comp (.c 11) .zero .zero (.m 12), .move (.m 12) .left (.c 12),
      .comp (.c 12) .one .one (.m 12), .comp (.c 12) .blank .blank (.m 13),
      .move (.m 13) .stay (.exit 2) ]

private def p1NodupBool : List (RTMTrans P1Local) → Bool
  | [] => true | r :: rs => rs.all (fun r' => !p1TransEq r r') && p1NodupBool rs

private lemma nodup_of_p1NodupBool {l : List (RTMTrans P1Local)} (h : p1NodupBool l = true) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    simp only [p1NodupBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2⟩
    have h1 := h.1 r hm; rw [(p1TransEq_iff r r).mpr rfl] at h1; cases h1

private def p1FwdPairOk (r₁ r₂ : RTMTrans P1Local) : Bool :=
  if p1TransEq r₁ r₂ || (r₁.src != r₂.src) then true
  else match r₁, r₂ with | .comp _ x₁ _ _, .comp _ x₂ _ _ => !symEq x₁ x₂ | _, _ => false
private def p1BwdPairOk (r₁ r₂ : RTMTrans P1Local) : Bool :=
  if p1TransEq r₁ r₂ || (r₁.dst != r₂.dst) then true
  else match r₁, r₂ with | .comp _ _ z₁ _, .comp _ _ z₂ _ => !symEq z₁ z₂ | _, _ => false
private def p1AltOk : RTMTrans P1Local → Bool
  | .comp p _ _ q => p1LocalIsComp p && !p1LocalIsComp q
  | .move p _ q => !p1LocalIsComp p && p1LocalIsComp q

private lemma p1Template_nodup (k : P1Kind) : (p1Template k).Nodup :=
  nodup_of_p1NodupBool (by cases k <;> decide)
private lemma p1Template_alt (k : P1Kind) : ∀ r ∈ p1Template k, p1AltOk r = true :=
  List.all_eq_true.mp (by cases k <;> decide)
private lemma p1Template_fwd (k : P1Kind) :
    ∀ r₁ ∈ p1Template k, ∀ r₂ ∈ p1Template k, p1FwdPairOk r₁ r₂ = true :=
  have h : (p1Template k).all (fun r₁ => (p1Template k).all (p1FwdPairOk r₁)) = true := by
    cases k <;> decide
  fun r₁ h1 => List.all_eq_true.mp (List.all_eq_true.mp h r₁ h1)
private lemma p1Template_bwd (k : P1Kind) :
    ∀ r₁ ∈ p1Template k, ∀ r₂ ∈ p1Template k, p1BwdPairOk r₁ r₂ = true :=
  have h : (p1Template k).all (fun r₁ => (p1Template k).all (p1BwdPairOk r₁)) = true := by
    cases k <;> decide
  fun r₁ h1 => List.all_eq_true.mp (List.all_eq_true.mp h r₁ h1)
private lemma p1Template_src_ne_exit (k : P1Kind) (r) (hr : r ∈ p1Template k) (br : Fin 3) :
    r.src ≠ .exit br := fun heq => by
  have h : (p1Template k).all (fun r => match r.src with | .exit _ => false | _ => true) = true :=
    by cases k <;> decide
  have hm := List.all_eq_true.mp h r hr; rw [heq] at hm; cases hm
private lemma p1Template_dst_ne_enter (k : P1Kind) (r) (hr : r ∈ p1Template k) :
    r.dst ≠ .enter := fun heq => by
  have h : (p1Template k).all (fun r => match r.dst with | .enter => false | _ => true) = true :=
    by cases k <;> decide
  have hm := List.all_eq_true.mp h r hr; rw [heq] at hm; cases hm

/-! ## Section 4: State Space and Construction of `simMinskyRTM` -/

/-- Bit width `w(q) = ⌊log₂(3q + 1)⌋ + 1 ≥ 1` of the binary merge trie, leaving leaf `3q` free
for the dedicated non-reentrant initial state `init true`. -/
@[expose] def minskyBitWidth (q : ℕ) : ℕ := Nat.log 2 (3 * q + 1) + 1

private lemma lt_two_pow_minskyBitWidth (q : ℕ) : 3 * q + 1 < 2 ^ minskyBitWidth q :=
  Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (3 * q + 1)
private def tagCode {q : ℕ} (s : Fin q) (br : Fin 3) : Fin (2 ^ minskyBitWidth q) :=
  ⟨3 * s.val + br.val, by have := s.isLt; have := br.isLt; have :=
    lt_two_pow_minskyBitWidth q; omega⟩
private def initCode (q : ℕ) : Fin (2 ^ minskyBitWidth q) :=
  ⟨3 * q, by have := lt_two_pow_minskyBitWidth q; omega⟩
private lemma tagCode_injective {q : ℕ} {s₁ s₂ : Fin q} {br₁ br₂ : Fin 3}
    (h : tagCode s₁ br₁ = tagCode s₂ br₂) : s₁ = s₂ ∧ br₁ = br₂ := by
  have hv := congrArg Fin.val h; simp only [tagCode] at hv; have := br₁.isLt; have := br₂.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
private lemma tagCode_ne_initCode {q : ℕ} (s : Fin q) (br : Fin 3) :
    tagCode s br ≠ initCode q := by
  intro h; have hv := congrArg Fin.val h; have := s.isLt; have := br.isLt
  simp only [tagCode, initCode] at hv; omega

/-- Finite state space of the alternating quadruple RTM simulating a `q`-state Minsky machine,
with dedicated non-reentrant initial state `init true` and halting state `qf`. -/
inductive MinskyRTMState (q : ℕ) : Type
  | init (isComp : Bool)
  | enter (s : Fin q)
  | qf
  | p1C (s : Fin q) (i : Fin 13)
  | p1M (s : Fin q) (i : Fin 14)
  | p2L (phase : Fin 4) (s : Fin q) (br : Fin 3)
  | trieC (tgt : Option (Fin q)) (k : Fin (minskyBitWidth q + 1))
      (p : Fin (2 ^ (minskyBitWidth q - k.val)))
  | trieM (tgt : Option (Fin q)) (k : Fin (minskyBitWidth q))
      (p : Fin (2 ^ (minskyBitWidth q - (k.val + 1))))
  | p2R (phase : Fin 3) (tgt : Option (Fin q))
  deriving DecidableEq

/-- `Fintype` instance on `MinskyRTMState q`. -/
instance instFintypeMinskyRTMState (q : ℕ) : Fintype (MinskyRTMState q) :=
  Fintype.ofEquiv
    ((((Bool ⊕ (Fin q ⊕ Unit)) ⊕ (Fin q × Fin 13 ⊕ Fin q × Fin 14)) ⊕ (Fin 4 × Fin q × Fin 3)) ⊕
     (((Option (Fin q) × (k : Fin (minskyBitWidth q + 1)) ×
          Fin (2 ^ (minskyBitWidth q - k.val))) ⊕
        (Option (Fin q) × (k : Fin (minskyBitWidth q)) ×
          Fin (2 ^ (minskyBitWidth q - (k.val + 1))))) ⊕ (Fin 3 × Option (Fin q))))
    { toFun := fun
        | .inl (.inl (.inl (.inl b))) => .init b | .inl (.inl (.inl (.inr (.inl s)))) => .enter s
        | .inl (.inl (.inl (.inr (.inr ())))) => .qf | .inl (.inl (.inr (.inl (s, i)))) => .p1C s i
        | .inl (.inl (.inr (.inr (s, i)))) => .p1M s i | .inl (.inr (ph, s, br)) => .p2L ph s br
        | .inr (.inl (.inl (tgt, ⟨k, p⟩))) => .trieC tgt k p
        | .inr (.inl (.inr (tgt, ⟨k, p⟩))) => .trieM tgt k p | .inr (.inr (ph, tgt)) => .p2R ph tgt
      invFun := fun
        | .init b => .inl (.inl (.inl (.inl b))) | .enter s => .inl (.inl (.inl (.inr (.inl s))))
        | .qf => .inl (.inl (.inl (.inr (.inr ())))) | .p1C s i => .inl (.inl (.inr (.inl (s, i))))
        | .p1M s i => .inl (.inl (.inr (.inr (s, i)))) | .p2L ph s br => .inl (.inr (ph, s, br))
        | .trieC tgt k p => .inr (.inl (.inl (tgt, ⟨k, p⟩)))
        | .trieM tgt k p => .inr (.inl (.inr (tgt, ⟨k, p⟩))) | .p2R ph tgt => .inr (.inr (ph, tgt))
      left_inv := fun x => by
        rcases x with (((b | (s | ⟨⟩)) | (⟨s, i⟩ | ⟨s, i⟩)) | ⟨ph, s, br⟩) |
          ((⟨t, ⟨k, p⟩⟩ | ⟨t, ⟨k, p⟩⟩) | ⟨ph, t⟩) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def minskyIsCompState {q : ℕ} : MinskyRTMState q → Bool
  | .init b => b | .enter _ | .qf | .p1C _ _ | .trieC _ _ _ => true
  | .p1M _ _ | .trieM _ _ _ => false
  | .p2L ph _ _ => ph.val % 2 == 0 | .p2R ph _ => ph.val == 1

private def embedP1 {q : ℕ} (s : Fin q) : P1Local → MinskyRTMState q
  | .enter => .enter s | .c i => .p1C s i | .m i => .p1M s i | .exit br => .p2L 0 s br
private lemma embedP1_fst_eq {q : ℕ} {s₁ s₂ : Fin q} {a b : P1Local}
    (h : embedP1 s₁ a = embedP1 s₂ b) : s₁ = s₂ := by cases a <;> cases b <;> cases h <;> rfl
private lemma embedP1_injective {q : ℕ} (s : Fin q) : Function.Injective (embedP1 s) := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl
private lemma embedP1_isComp {q : ℕ} (s : Fin q) (x : P1Local) :
    minskyIsCompState (embedP1 s x) = p1LocalIsComp x := by cases x <;> rfl

private def mapTrans {α β : Type*} (f : α → β) : RTMTrans α → RTMTrans β
  | .comp p x z q => .comp (f p) x z (f q) | .move p d q => .move (f p) d (f q)
private lemma mapTrans_src {α β : Type*} (f : α → β) (r : RTMTrans α) :
    (mapTrans f r).src = f r.src := by cases r <;> rfl
private lemma mapTrans_dst {α β : Type*} (f : α → β) (r : RTMTrans α) :
    (mapTrans f r).dst = f r.dst := by cases r <;> rfl
private lemma mapTrans_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (mapTrans f) := by
  intro r₁ r₂ h; cases r₁ <;> cases r₂ <;> simp only [mapTrans, RTMTrans.comp.injEq,
    RTMTrans.move.injEq, reduceCtorEq] at h
  · rw [hf h.1, h.2.1, h.2.2.1, hf h.2.2.2]
  · rw [hf h.1, h.2.1, hf h.2.2]

private def tgtOf {q : ℕ} (M : Minsky.Machine (Fin q)) (s : Fin q) (br : Fin 3) : Option (Fin q) :=
  match M.trans s with
  | none => none | some (.incRight s') => some s' | some (.incLeft s') => some s'
  | some (.decRight sN sZ) => if br.val = 0 then some sZ else some sN
  | some (.decLeft sN sZ) => if br.val = 0 then some sZ else some sN
private def targetState {q : ℕ} : Option (Fin q) → MinskyRTMState q
  | some s => .enter s | none => .qf
private lemma targetState_injective {q : ℕ} : Function.Injective (targetState (q := q)) := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl
private def allTargets (q : ℕ) : List (Option (Fin q)) := none :: (List.finRange q).map some
private lemma mem_allTargets {q : ℕ} (tgt : Option (Fin q)) : tgt ∈ allTargets q := by
  cases tgt with
  | none => exact List.mem_cons_self ..
  | some s => exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
private lemma allTargets_nodup (q : ℕ) : (allTargets q).Nodup :=
  List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange q).map (fun _ _ h => Option.some.inj h)⟩

private def p1Rules {q : ℕ} (M : Minsky.Machine (Fin q)) : List (RTMTrans (MinskyRTMState q)) :=
  (List.finRange q).flatMap fun s => (p1Template (p1KindOf (M.trans s))).map (mapTrans (embedP1 s))
private def p2WalkLRulesFor {q : ℕ} (M : Minsky.Machine (Fin q)) (s : Fin q) (br : Fin 3) :
    List (RTMTrans (MinskyRTMState q)) :=
  [ .comp (.p2L 0 s br) .blank .blank (.p2L 1 s br), .move (.p2L 1 s br) .left (.p2L 2 s br),
    .comp (.p2L 2 s br) .zero .zero (.p2L 1 s br), .comp (.p2L 2 s br) .one .one (.p2L 1 s br),
    .comp (.p2L 2 s br) .blank .blank (.p2L 3 s br),
    .move (.p2L 3 s br) .stay (.trieC (tgtOf M s br) ⟨0, Nat.zero_lt_succ _⟩ (tagCode s br)) ]
private def initAndP2LRules {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    List (RTMTrans (MinskyRTMState q)) :=
  .comp (.init true) .blank .blank (.init false) ::
  .move (.init false) .left (.trieC (some s₀) ⟨0, Nat.zero_lt_succ _⟩ (initCode q)) ::
  (List.finRange q).flatMap fun s => (List.finRange 3).flatMap (p2WalkLRulesFor M s)

private lemma div_two_lt_pow_sub {w k v : ℕ} (hk : k < w) (hv : v < 2 ^ (w - k)) :
    v / 2 < 2 ^ (w - (k + 1)) := by
  have hpow : 2 ^ (w - k) = 2 ^ (w - (k + 1)) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  omega
private def trieStepComp {q : ℕ} (tgt : Option (Fin q)) (k : Fin (minskyBitWidth q))
    (p : Fin (2 ^ (minskyBitWidth q - k.val))) : RTMTrans (MinskyRTMState q) :=
  .comp (.trieC tgt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ p) .blank (bitSym (p.val % 2 == 1))
    (.trieM tgt k ⟨p.val / 2, div_two_lt_pow_sub k.isLt p.isLt⟩)
private def trieStepMove {q : ℕ} (tgt : Option (Fin q)) (k : Fin (minskyBitWidth q))
    (p' : Fin (2 ^ (minskyBitWidth q - (k.val + 1)))) : RTMTrans (MinskyRTMState q) :=
  .move (.trieM tgt k p') .left (.trieC tgt ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ p')
private def p2TrieCompRules (q : ℕ) : List (RTMTrans (MinskyRTMState q)) :=
  (allTargets q).flatMap fun tgt => (List.finRange (minskyBitWidth q)).flatMap fun k =>
    (List.finRange (2 ^ (minskyBitWidth q - k.val))).map (trieStepComp tgt k)
private def p2TrieMoveRules (q : ℕ) : List (RTMTrans (MinskyRTMState q)) :=
  (allTargets q).flatMap fun tgt => (List.finRange (minskyBitWidth q)).flatMap fun k =>
    (List.finRange (2 ^ (minskyBitWidth q - (k.val + 1)))).map (trieStepMove tgt k)
private def p2WalkRRulesFor {q : ℕ} (tgt : Option (Fin q)) : List (RTMTrans (MinskyRTMState q)) :=
  [ .comp (.trieC tgt ⟨minskyBitWidth q, Nat.lt_succ_self _⟩ ⟨0, by simp⟩)
      .blank .blank (.p2R 0 tgt),
    .move (.p2R 0 tgt) .right (.p2R 1 tgt), .comp (.p2R 1 tgt) .zero .zero (.p2R 0 tgt),
    .comp (.p2R 1 tgt) .one .one (.p2R 0 tgt), .comp (.p2R 1 tgt) .blank .blank (.p2R 2 tgt),
    .move (.p2R 2 tgt) .stay (targetState tgt) ]
private def p2WalkRRules (q : ℕ) : List (RTMTrans (MinskyRTMState q)) :=
  (allTargets q).flatMap p2WalkRRulesFor
private def simRuleBlock {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    Fin 5 → List (RTMTrans (MinskyRTMState q))
  | ⟨0, _⟩ => p1Rules M | ⟨1, _⟩ => initAndP2LRules M s₀ | ⟨2, _⟩ => p2TrieCompRules q
  | ⟨3, _⟩ => p2TrieMoveRules q | ⟨4, _⟩ => p2WalkRRules q
private def simRules {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    List (RTMTrans (MinskyRTMState q)) := (List.finRange 5).flatMap (simRuleBlock M s₀)

/-! ### Bucket Disjointness, `Nodup`, `alternating`, `forwardDet`, `backwardDet` -/

private def srcBucket {q : ℕ} : MinskyRTMState q → Fin 6
  | .enter _ | .p1C _ _ | .p1M _ _ => 0 | .init _ | .p2L _ _ _ => 1
  | .trieC _ k _ => if k.val < minskyBitWidth q then 2 else 4
  | .trieM _ _ _ => 3 | .p2R _ _ => 4 | .qf => 5
private def dstBucket {q : ℕ} : MinskyRTMState q → Fin 6
  | .p1C _ _ | .p1M _ _ => 0 | .p2L ph _ _ => if ph.val = 0 then 0 else 1 | .init false => 1
  | .trieC _ k _ => if k.val = 0 then 1 else 3 | .trieM _ _ _ => 2
  | .p2R _ _ | .enter _ | .qf => 4 | .init true => 5

private lemma srcBucket_block {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) (i : Fin 5) {r}
    (hr : r ∈ simRuleBlock M s₀ i) : srcBucket r.src = ⟨i.val, by omega⟩ := by
  fin_cases i
  · simp only [simRuleBlock, p1Rules, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨s, _, r₀, hr₀, rfl⟩ := hr; rw [mapTrans_src]
    cases h : r₀.src with
    | enter | c _ | m _ => rfl | exit br => exact (p1Template_src_ne_exit _ r₀ hr₀ br h).elim
  · simp only [simRuleBlock, initAndP2LRules, List.mem_cons, List.mem_flatMap, p2WalkLRulesFor,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | ⟨_, _, _, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> rfl
  · simp only [simRuleBlock, p2TrieCompRules, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨_, _, k, _, _, _, rfl⟩ := hr; simp [trieStepComp, rtmSrc_c, srcBucket, k.isLt]
  · simp only [simRuleBlock, p2TrieMoveRules, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; rfl
  · simp only [simRuleBlock, p2WalkRRules, List.mem_flatMap, p2WalkRRulesFor, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> simp [rtmSrc_c, rtmSrc_m,
      srcBucket]

private lemma dstBucket_block {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) (i : Fin 5) {r}
    (hr : r ∈ simRuleBlock M s₀ i) : dstBucket r.dst = ⟨i.val, by omega⟩ := by
  fin_cases i
  · simp only [simRuleBlock, p1Rules, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨s, _, r₀, hr₀, rfl⟩ := hr; rw [mapTrans_dst]
    cases h : r₀.dst with
    | enter => exact (p1Template_dst_ne_enter _ r₀ hr₀ h).elim | c _ | m _ | exit _ => rfl
  · simp only [simRuleBlock, initAndP2LRules, List.mem_cons, List.mem_flatMap, p2WalkLRulesFor,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | ⟨_, _, _, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> rfl
  · simp only [simRuleBlock, p2TrieCompRules, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; rfl
  · simp only [simRuleBlock, p2TrieMoveRules, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; simp [trieStepMove, rtmDst_m, dstBucket]
  · simp only [simRuleBlock, p2WalkRRules, List.mem_flatMap, p2WalkRRulesFor, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨tgt, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> first | rfl | cases tgt <;> rfl

private lemma nodup_flatMap_disj {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ a₂ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) : (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨hf, hl.imp fun hne b h1 h2 => hne (hdisj _ _ b h1 h2)⟩

private lemma simRuleBlock_nodup {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) (i : Fin 5) :
    (simRuleBlock M s₀ i).Nodup := by
  fin_cases i
  · exact nodup_flatMap_disj (List.nodup_finRange q)
      (fun s _ => (p1Template_nodup _).map (mapTrans_injective (embedP1_injective s)))
      (fun s₁ s₂ r h1 h2 => by
        simp only [List.mem_map] at h1 h2; obtain ⟨r₁, _, rfl⟩ := h1; obtain ⟨r₂, _, heq⟩ := h2
        exact embedP1_fst_eq (by simpa [mapTrans_src] using (congrArg RTMTrans.src heq).symm))
  · simp only [simRuleBlock, initAndP2LRules, List.nodup_cons, List.mem_cons, List.mem_flatMap,
      p2WalkLRulesFor, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | ⟨_, _, _, _, h | h | h | h | h | h⟩) <;> cases h
    · rintro ⟨_, _, _, _, h | h | h | h | h | h⟩ <;> cases h
    · exact nodup_flatMap_disj (List.nodup_finRange q)
        (fun s _ => nodup_flatMap_disj (List.nodup_finRange 3)
          (fun _ _ => by simp [p2WalkLRulesFor])
          (fun b₁ b₂ r h1 h2 => by
            simp only [p2WalkLRulesFor, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              rcases h2 with h | h | h | h | h | h <;> cases h <;> rfl))
        (fun s₁ s₂ r h1 h2 => by
          simp only [List.mem_flatMap, p2WalkLRulesFor, List.mem_cons, List.not_mem_nil,
            or_false] at h1 h2
          rcases h1 with ⟨_, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
            rcases h2 with ⟨_, _, h | h | h | h | h | h⟩ <;> cases h <;> rfl)
  · exact nodup_flatMap_disj (allTargets_nodup q)
      (fun tgt _ => nodup_flatMap_disj (List.nodup_finRange _)
        (fun k _ => (List.nodup_finRange _).map fun _ _ h => by
          have hs := congrArg RTMTrans.src h
          simp only [trieStepComp, rtmSrc_c, MinskyRTMState.trieC.injEq] at hs
          exact eq_of_heq hs.2.2)
        (fun _ _ _ h1 h2 => by
          simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
          have hs := congrArg RTMTrans.src h
          simp only [trieStepComp, rtmSrc_c, MinskyRTMState.trieC.injEq] at hs
          exact Fin.ext (Fin.mk.inj hs.2.1).symm))
      (fun _ _ _ h1 h2 => by
        simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h⟩ := h2
        have hs := congrArg RTMTrans.src h
        simp only [trieStepComp, rtmSrc_c, MinskyRTMState.trieC.injEq] at hs; exact hs.1.symm)
  · exact nodup_flatMap_disj (allTargets_nodup q)
      (fun tgt _ => nodup_flatMap_disj (List.nodup_finRange _)
        (fun k _ => (List.nodup_finRange _).map fun _ _ h => by
          have hs := congrArg RTMTrans.src h
          simp only [trieStepMove, rtmSrc_m, MinskyRTMState.trieM.injEq] at hs
          exact eq_of_heq hs.2.2)
        (fun _ _ _ h1 h2 => by
          simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
          have hs := congrArg RTMTrans.src h
          simp only [trieStepMove, rtmSrc_m, MinskyRTMState.trieM.injEq] at hs; exact hs.2.1.symm))
      (fun _ _ _ h1 h2 => by
        simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h⟩ := h2
        have hs := congrArg RTMTrans.src h
        simp only [trieStepMove, rtmSrc_m, MinskyRTMState.trieM.injEq] at hs; exact hs.1.symm)
  · exact nodup_flatMap_disj (allTargets_nodup q) (fun _ _ => by simp [p2WalkRRulesFor])
      (fun _ _ _ h1 h2 => by
        simp only [p2WalkRRulesFor, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h2 with h | h | h | h | h | h <;> cases h <;> rfl)

private lemma simRules_nodup {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    (simRules M s₀).Nodup :=
  nodup_flatMap_disj (List.nodup_finRange 5) (fun i _ => simRuleBlock_nodup M s₀ i)
    (fun i j r h1 h2 => Fin.ext (by
      have := congrArg Fin.val ((srcBucket_block M s₀ i h1).symm.trans (srcBucket_block M s₀ j h2))
      simpa using this))

private def rtmAltBool {Q : Type*} (isC : Q → Bool) : RTMTrans Q → Bool
  | .comp p _ _ dst => isC p && !isC dst | .move p _ dst => !isC p && isC dst

private lemma simRules_alternating {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    {r : RTMTrans (MinskyRTMState q)} (hr : r ∈ simRules M s₀) :
    rtmAltBool minskyIsCompState r = true := by
  simp only [simRules, List.mem_flatMap] at hr; obtain ⟨i, _, hi⟩ := hr
  fin_cases i
  · simp only [simRuleBlock, p1Rules, List.mem_flatMap, List.mem_map] at hi
    obtain ⟨s, _, r₀, hr₀, rfl⟩ := hi
    cases r₀ <;> simpa [rtmAltBool, p1AltOk, mapTrans, embedP1_isComp] using p1Template_alt _ _ hr₀
  · simp only [simRuleBlock, initAndP2LRules, List.mem_cons, List.mem_flatMap, p2WalkLRulesFor,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | ⟨_, _, _, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> rfl
  · simp only [simRuleBlock, p2TrieCompRules, List.mem_flatMap, List.mem_map] at hi
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hi; rfl
  · simp only [simRuleBlock, p2TrieMoveRules, List.mem_flatMap, List.mem_map] at hi
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hi; rfl
  · simp only [simRuleBlock, p2WalkRRules, List.mem_flatMap, p2WalkRRulesFor, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with ⟨tgt, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> first | rfl | cases tgt <;> rfl

private lemma simRules_forwardDet {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    ∀ r₁ ∈ simRules M s₀, ∀ r₂ ∈ simRules M s₀, r₁ ≠ r₂ → r₁.src = r₂.src →
      ∃ p x₁ z₁ q₁ x₂ z₂ q₂, r₁ = .comp p x₁ z₁ q₁ ∧ r₂ = .comp p x₂ z₂ q₂ ∧ x₁ ≠ x₂ := by
  intro r₁ hr₁ r₂ hr₂ hne hsrc
  simp only [simRules, List.mem_flatMap] at hr₁ hr₂
  obtain ⟨i, _, h1⟩ := hr₁; obtain ⟨j, _, h2⟩ := hr₂
  have hij : i = j := Fin.ext (by
    have := congrArg Fin.val ((srcBucket_block M s₀ i h1).symm.trans
      ((congrArg srcBucket hsrc).trans (srcBucket_block M s₀ j h2)))
    simpa using this)
  subst hij; fin_cases i
  · simp only [simRuleBlock, p1Rules, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨s₁, _, a₁, ha₁, rfl⟩ := h1; obtain ⟨s₂, _, a₂, ha₂, rfl⟩ := h2
    rw [mapTrans_src, mapTrans_src] at hsrc; have hs := embedP1_fst_eq hsrc; subst hs
    have ha_src := embedP1_injective s₁ hsrc; have ha_ne : a₁ ≠ a₂ := fun heq => hne (by rw [heq])
    have hok := p1Template_fwd _ a₁ ha₁ a₂ ha₂
    have hcond : (p1TransEq a₁ a₂ || (a₁.src != a₂.src)) = false := by
      have h1f : p1TransEq a₁ a₂ = false :=
        Bool.eq_false_iff.mpr fun ht => ha_ne ((p1TransEq_iff a₁ a₂).mp ht)
      simp [h1f, ha_src]
    simp only [p1FwdPairOk, hcond, Bool.false_eq_true, ↓reduceIte] at hok
    cases a₁ with
    | comp p x₁ z₁ q₁ =>
      cases a₂ with
      | comp p₂ x₂ z₂ q₂ =>
        simp only [rtmSrc_c] at ha_src; subst ha_src; simp only [Bool.not_eq_true'] at hok
        exact ⟨embedP1 s₁ p, x₁, z₁, embedP1 s₁ q₁, x₂, z₂, embedP1 s₁ q₂, rfl, rfl,
          fun heq => by rw [(symEq_iff x₁ x₂).mpr heq] at hok; cases hok⟩
      | move _ _ _ => cases hok
    | move _ _ _ => cases hok
  · simp only [simRuleBlock, initAndP2LRules, List.mem_cons, List.mem_flatMap, p2WalkLRulesFor,
      List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | ⟨s₁, _, b₁, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      rcases h2 with rfl | rfl | ⟨s₂, _, b₂, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      simp only [rtmSrc_c, rtmSrc_m] at hsrc <;> cases hsrc
    all_goals first | exact absurd rfl hne | exact ⟨_, _, _, _, _, _, _, rfl, rfl, by decide⟩
  · exfalso; simp only [simRuleBlock, p2TrieCompRules, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨t₁, _, k₁, _, p₁, _, rfl⟩ := h1; obtain ⟨t₂, _, k₂, _, p₂, _, rfl⟩ := h2
    simp only [trieStepComp, rtmSrc_c, MinskyRTMState.trieC.injEq] at hsrc
    rcases hsrc with ⟨rfl, hk, hp⟩
    have hk' : k₁ = k₂ := Fin.ext (Fin.mk.inj hk); subst hk'
    have hp' : p₁ = p₂ := eq_of_heq hp; subst hp'; exact hne rfl
  · exfalso; simp only [simRuleBlock, p2TrieMoveRules, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨t₁, _, k₁, _, p₁, _, rfl⟩ := h1; obtain ⟨t₂, _, k₂, _, p₂, _, rfl⟩ := h2
    simp only [trieStepMove, rtmSrc_m, MinskyRTMState.trieM.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl, hp⟩; have hp' : p₁ = p₂ := eq_of_heq hp; subst hp'; exact hne rfl
  · simp only [simRuleBlock, p2WalkRRules, List.mem_flatMap, p2WalkRRulesFor, List.mem_cons,
      List.not_mem_nil, or_false] at h1 h2
    rcases h1 with ⟨t₁, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      rcases h2 with ⟨t₂, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      simp only [rtmSrc_c, rtmSrc_m] at hsrc <;> cases hsrc
    all_goals first | exact absurd rfl hne | exact ⟨_, _, _, _, _, _, _, rfl, rfl, by decide⟩

private lemma simRules_backwardDet {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    ∀ r₁ ∈ simRules M s₀, ∀ r₂ ∈ simRules M s₀, r₁ ≠ r₂ → r₁.dst = r₂.dst →
      ∃ p₁ x₁ z₁ dst p₂ x₂ z₂, r₁ = .comp p₁ x₁ z₁ dst ∧ r₂ = .comp p₂ x₂ z₂ dst ∧ z₁ ≠ z₂ := by
  intro r₁ hr₁ r₂ hr₂ hne hdst
  simp only [simRules, List.mem_flatMap] at hr₁ hr₂
  obtain ⟨i, _, h1⟩ := hr₁; obtain ⟨j, _, h2⟩ := hr₂
  have hij : i = j := Fin.ext (by
    have := congrArg Fin.val ((dstBucket_block M s₀ i h1).symm.trans
      ((congrArg dstBucket hdst).trans (dstBucket_block M s₀ j h2)))
    simpa using this)
  subst hij; fin_cases i
  · simp only [simRuleBlock, p1Rules, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨s₁, _, a₁, ha₁, rfl⟩ := h1; obtain ⟨s₂, _, a₂, ha₂, rfl⟩ := h2
    rw [mapTrans_dst, mapTrans_dst] at hdst; have hs := embedP1_fst_eq hdst; subst hs
    have ha_dst := embedP1_injective s₁ hdst; have ha_ne : a₁ ≠ a₂ := fun heq => hne (by rw [heq])
    have hok := p1Template_bwd _ a₁ ha₁ a₂ ha₂
    have hcond : (p1TransEq a₁ a₂ || (a₁.dst != a₂.dst)) = false := by
      have h1f : p1TransEq a₁ a₂ = false :=
        Bool.eq_false_iff.mpr fun ht => ha_ne ((p1TransEq_iff a₁ a₂).mp ht)
      simp [h1f, ha_dst]
    simp only [p1BwdPairOk, hcond, Bool.false_eq_true, ↓reduceIte] at hok
    cases a₁ with
    | comp p₁ x₁ z₁ q₁ =>
      cases a₂ with
      | comp p₂ x₂ z₂ q₂ =>
        simp only [rtmDst_c] at ha_dst; subst ha_dst; simp only [Bool.not_eq_true'] at hok
        exact ⟨embedP1 s₁ p₁, x₁, z₁, embedP1 s₁ q₁, embedP1 s₁ p₂, x₂, z₂, rfl, rfl,
          fun heq => by rw [(symEq_iff z₁ z₂).mpr heq] at hok; cases hok⟩
      | move _ _ _ => cases hok
    | move _ _ _ => cases hok
  · simp only [simRuleBlock, initAndP2LRules, List.mem_cons, List.mem_flatMap, p2WalkLRulesFor,
      List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | ⟨s₁, _, b₁, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      rcases h2 with rfl | rfl | ⟨s₂, _, b₂, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      simp only [rtmDst_c, rtmDst_m] at hdst <;>
      first
      | exact absurd rfl hne
      | (cases hdst; first | done | exact absurd rfl hne | exact ⟨_, _, _, _, _, _, _, rfl, rfl,
        by decide⟩)
      | (exfalso; simp only [MinskyRTMState.trieC.injEq] at hdst
         first
         | exact tagCode_ne_initCode s₂ b₂ (eq_of_heq hdst.2.2).symm
         | exact tagCode_ne_initCode s₁ b₁ (eq_of_heq hdst.2.2)
         | (obtain ⟨rfl, rfl⟩ := tagCode_injective (eq_of_heq hdst.2.2); exact hne rfl))
  · simp only [simRuleBlock, p2TrieCompRules, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨t₁, _, k₁, _, p₁, _, rfl⟩ := h1; obtain ⟨t₂, _, k₂, _, p₂, _, rfl⟩ := h2
    simp only [trieStepComp, rtmDst_c, MinskyRTMState.trieM.injEq] at hdst
    rcases hdst with ⟨rfl, rfl, hp⟩
    have hdiv : p₁.val / 2 = p₂.val / 2 := congrArg Fin.val (eq_of_heq hp)
    have hpne : p₁.val ≠ p₂.val := fun hv => hne (by rw [Fin.ext hv])
    have hmod : p₁.val % 2 ≠ p₂.val % 2 := by omega
    refine ⟨.trieC t₁ ⟨k₁.val, Nat.lt_succ_of_lt k₁.isLt⟩ p₁, .blank, bitSym (p₁.val % 2 == 1),
      .trieM t₁ k₁ ⟨p₁.val / 2, div_two_lt_pow_sub k₁.isLt p₁.isLt⟩,
      .trieC t₁ ⟨k₁.val, Nat.lt_succ_of_lt k₁.isLt⟩ p₂, .blank, bitSym (p₂.val % 2 == 1),
      rfl, ?_, ?_⟩
    · simp only [trieStepComp]; congr 2; exact Fin.ext hdiv.symm
    · cases hb1 : (p₁.val % 2 == 1) <;> cases hb2 : (p₂.val % 2 == 1) <;>
        simp only [beq_iff_eq, beq_eq_false_iff_ne] at hb1 hb2 <;> simp [bitSym] <;> omega
  · exfalso; simp only [simRuleBlock, p2TrieMoveRules, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨t₁, _, k₁, _, p₁, _, rfl⟩ := h1; obtain ⟨t₂, _, k₂, _, p₂, _, rfl⟩ := h2
    simp only [trieStepMove, rtmDst_m, MinskyRTMState.trieC.injEq] at hdst
    rcases hdst with ⟨rfl, hk, hp⟩
    have hk' : k₁ = k₂ := Fin.ext (Nat.succ.inj (Fin.mk.inj hk)); subst hk'
    have hp' : p₁ = p₂ := eq_of_heq hp; subst hp'; exact hne rfl
  · simp only [simRuleBlock, p2WalkRRules, List.mem_flatMap, p2WalkRRulesFor, List.mem_cons,
      List.not_mem_nil, or_false] at h1 h2
    rcases h1 with ⟨t₁, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      rcases h2 with ⟨t₂, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      simp only [rtmDst_c, rtmDst_m] at hdst <;>
      first
      | (cases hdst; first | done | exact absurd rfl hne | exact ⟨_, _, _, _, _, _, _, rfl, rfl,
        by decide⟩)
      | (exfalso; cases t₁ <;> cases hdst) | (exfalso; cases t₂ <;> cases hdst)
      | (exfalso; have ht := targetState_injective hdst; subst ht; exact hne rfl)

private lemma simRules_halt_no_out {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    ∀ r ∈ simRules M s₀, r.src ≠ MinskyRTMState.qf := by
  intro r hr heq; simp only [simRules, List.mem_flatMap] at hr; obtain ⟨i, _, hi⟩ := hr
  have hb := srcBucket_block M s₀ i hi; rw [heq] at hb; have h5 : 5 = i.val :=
    congrArg Fin.val hb; omega

/-- Constructive alternating quadruple-form Reversible Turing Machine simulating a finite-state
two-register Minsky machine `M : Minsky.Machine (Fin q)` starting at state `s₀ : Fin q`, with a
dedicated non-reentrant initial state `MinskyRTMState.init true`. -/
def simMinskyRTM {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    QuadRTM (MinskyRTMState q) where
  q0 := .init true
  qf := .qf
  isCompState := minskyIsCompState
  rules := simRules M s₀
  nodup := simRules_nodup M s₀
  alternating := fun r hr => by
    have h := simRules_alternating M s₀ hr
    cases r <;> simpa [rtmAltBool, Bool.and_eq_true, Bool.not_eq_true'] using h
  forwardDet := simRules_forwardDet M s₀
  backwardDet := simRules_backwardDet M s₀
  halt_no_out := simRules_halt_no_out M s₀
  start_ne_halt := by simp

/-- The initial state `q0` of `simMinskyRTM M s₀` has in-degree `0` (non-reentrant start state). -/
theorem simMinskyRTM_start_no_in {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) :
    ∀ r ∈ (simMinskyRTM M s₀).rules, r.dst ≠ (simMinskyRTM M s₀).q0 := by
  intro r hr heq; change r ∈ simRules M s₀ at hr
  simp only [simRules, List.mem_flatMap] at hr; obtain ⟨i, _, hi⟩ := hr
  have hb := dstBucket_block M s₀ i hi; change r.dst = MinskyRTMState.init true at heq
  rw [heq] at hb; have h5 : 5 = i.val := congrArg Fin.val hb; omega

/-! ## Section 5: Phase-1, Phase-2, and Initialization Execution Lemmas -/

private lemma mem_simRuleBlock {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) (i : Fin 5) {r}
    (hr : r ∈ simRuleBlock M s₀ i) : r ∈ (simMinskyRTM M s₀).rules :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hr⟩
private lemma mem_p1_comp {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s : Fin q)
    {p dst : P1Local} {x z : RTMSymbol}
    (h : RTMTrans.comp p x z dst ∈ p1Template (p1KindOf (M.trans s))) :
    RTMTrans.comp (embedP1 s p) x z (embedP1 s dst) ∈ (simMinskyRTM M s₀).rules :=
  mem_simRuleBlock M s₀ 0 (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
    List.mem_map.mpr ⟨.comp p x z dst, h, rfl⟩⟩)
private lemma mem_p1_move {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s : Fin q)
    {p dst : P1Local} {d : RTMDir}
    (h : RTMTrans.move p d dst ∈ p1Template (p1KindOf (M.trans s))) :
    RTMTrans.move (embedP1 s p) d (embedP1 s dst) ∈ (simMinskyRTM M s₀).rules :=
  mem_simRuleBlock M s₀ 0 (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
    List.mem_map.mpr ⟨.move p d dst, h, rfl⟩⟩)
private lemma mem_p2L {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s : Fin q) (br : Fin 3)
    (r : RTMTrans (MinskyRTMState q))
    (hr : r ∈ p2WalkLRulesFor M s br := by simp [p2WalkLRulesFor]) :
    r ∈ (simMinskyRTM M s₀).rules :=
  mem_simRuleBlock M s₀ 1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
      List.mem_flatMap.mpr ⟨br, List.mem_finRange br, hr⟩⟩)))
private lemma mem_trieC {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    (tgt : Option (Fin q)) (k : Fin (minskyBitWidth q))
    (p : Fin (2 ^ (minskyBitWidth q - k.val))) :
    RTMTrans.comp (.trieC tgt ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ p) .blank
      (bitSym (p.val % 2 == 1))
      (.trieM tgt k ⟨p.val / 2, div_two_lt_pow_sub k.isLt p.isLt⟩) ∈
      (simMinskyRTM M s₀).rules :=
  mem_simRuleBlock M s₀ 2 (List.mem_flatMap.mpr ⟨tgt, mem_allTargets tgt,
    List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩⟩⟩)
private lemma mem_trieM {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    (tgt : Option (Fin q)) (k : Fin (minskyBitWidth q))
    (p' : Fin (2 ^ (minskyBitWidth q - (k.val + 1)))) :
    RTMTrans.move (.trieM tgt k p') .left (.trieC tgt ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ p') ∈
      (simMinskyRTM M s₀).rules :=
  mem_simRuleBlock M s₀ 3 (List.mem_flatMap.mpr ⟨tgt, mem_allTargets tgt,
    List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨p', List.mem_finRange p',
      rfl⟩⟩⟩)
private lemma mem_p2R {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    (tgt : Option (Fin q)) (r : RTMTrans (MinskyRTMState q))
    (hr : r ∈ p2WalkRRulesFor tgt := by simp [p2WalkRRulesFor]) :
    r ∈ (simMinskyRTM M s₀).rules :=
  mem_simRuleBlock M s₀ 4 (List.mem_flatMap.mpr ⟨tgt, mem_allTargets tgt, hr⟩)

private lemma trieC_eq {q : ℕ} (tgt : Option (Fin q)) {k₁ k₂ : Fin (minskyBitWidth q + 1)}
    {p₁ : Fin (2 ^ (minskyBitWidth q - k₁.val))} {p₂ : Fin (2 ^ (minskyBitWidth q - k₂.val))}
    (hk : k₁.val = k₂.val) (hp : p₁.val = p₂.val) :
    MinskyRTMState.trieC tgt k₁ p₁ = MinskyRTMState.trieC tgt k₂ p₂ := by
  have hkf : k₁ = k₂ := Fin.ext hk; subst hkf
  exact congrArg (MinskyRTMState.trieC tgt k₁) (Fin.ext hp)

private def codeBits : ℕ → ℕ → List Bool
  | 0, _ => [] | d + 1, v => (v % 2 == 1) :: codeBits d (v / 2)

private lemma trie_exec {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    (tgt : Option (Fin q)) (d : ℕ) :
    ∀ (k : Fin (minskyBitWidth q + 1)), minskyBitWidth q - k.val = d →
      ∀ (p : Fin (2 ^ (minskyBitWidth q - k.val))) (R : Turing.ListBlank RTMSymbol),
      Reaches (simMinskyRTM M s₀) (.trieC tgt k p, ⟨.blank, ∅, R⟩)
        (.trieC tgt ⟨minskyBitWidth q, Nat.lt_succ_self _⟩ ⟨0, by simp⟩,
          ⟨.blank, ∅, listPush (histSyms (codeBits d p.val).reverse) R⟩) := by
  induction d with
  | zero =>
    intro k hk p R
    have hk_eq : k.val = minskyBitWidth q := by have := k.isLt; omega
    have hp0 : p.val = 0 := by
      have hp : p.val < 2 ^ 0 := hk ▸ p.isLt; simp only [pow_zero] at hp; omega
    rw [trieC_eq tgt (k₂ := ⟨minskyBitWidth q, Nat.lt_succ_self _⟩) (p₂ := ⟨0, by simp⟩) hk_eq hp0]
    simpa [codeBits, histSyms, listPush_nil] using Reaches.refl (simMinskyRTM M s₀) _
  | succ d ih =>
    intro k hk p R
    have hklt : k.val < minskyBitWidth q := by omega
    let kf : Fin (minskyBitWidth q) := ⟨k.val, hklt⟩
    have hstep : ReachesPos (simMinskyRTM M s₀) (.trieC tgt k p, ⟨.blank, ∅, R⟩)
        (.trieC tgt ⟨k.val + 1, Nat.succ_lt_succ hklt⟩
          ⟨p.val / 2, div_two_lt_pow_sub hklt p.isLt⟩,
          ⟨.blank, ∅, R.cons (bitSym (p.val % 2 == 1))⟩) := by
      simpa [listBlank_head_empty, listBlank_tail_empty] using
        ReachesPos.stepL (mem_trieC M s₀ tgt kf p)
          (mem_trieM M s₀ tgt kf ⟨p.val / 2, div_two_lt_pow_sub hklt p.isLt⟩) (L := ∅) (R := R)
    have hrest := ih ⟨k.val + 1, Nat.succ_lt_succ hklt⟩ (by dsimp; omega)
      ⟨p.val / 2, div_two_lt_pow_sub hklt p.isLt⟩ (R.cons (bitSym (p.val % 2 == 1)))
    simpa [codeBits, List.reverse_cons, histSyms, List.map_append, listPush_append,
      listPush_cons, listPush_nil] using (hstep.transReaches hrest).toReaches

private lemma trie_and_walkRight_exec {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    (tgt : Option (Fin q)) (p₀ : Fin (2 ^ minskyBitWidth q)) (hist : List Bool) (r₁ r₂ : ℕ) :
    ReachesPos (simMinskyRTM M s₀)
      (.trieC tgt ⟨0, Nat.zero_lt_succ _⟩ p₀,
        ⟨.blank, ∅, listPush ((histSyms hist).reverse ++ [.blank])
          (Turing.ListBlank.mk (regSyms r₁ r₂))⟩)
      (targetState tgt, minskyTape (hist ++ codeBits (minskyBitWidth q) p₀.val) r₁ r₂) := by
  let Rreg := Turing.ListBlank.mk (regSyms r₁ r₂)
  let w := minskyBitWidth q; let hist' := hist ++ codeBits w p₀.val
  have hlist : listPush (histSyms (codeBits w p₀.val).reverse)
        (listPush ((histSyms hist).reverse ++ [.blank]) Rreg) =
      listPush (histSyms hist'.reverse) (Rreg.cons .blank) := by
    simp only [hist', List.reverse_append, histSyms, List.map_append, List.map_reverse,
      listPush_append, listPush_cons, listPush_nil]
  have s1 := trie_exec M s₀ tgt w ⟨0, Nat.zero_lt_succ _⟩ (by simp [w]) p₀
    (listPush ((histSyms hist).reverse ++ [.blank]) Rreg)
  rw [hlist] at s1; refine s1.transPos ?_
  refine (ReachesPos.comp (mem_p2R M s₀ tgt (.comp (.trieC tgt ⟨minskyBitWidth q,
    Nat.lt_succ_self _⟩
    ⟨0, by simp⟩) .blank .blank (.p2R 0 tgt)))).trans ?_
  refine (ReachesPos.walkRight01 (mem_p2R M s₀ tgt (.move (.p2R 0 tgt) .right (.p2R 1 tgt)))
    (mem_p2R M s₀ tgt (.comp (.p2R 1 tgt) .zero .zero (.p2R 0 tgt)))
    (mem_p2R M s₀ tgt (.comp (.p2R 1 tgt) .one .one (.p2R 0 tgt)))
    (histSyms hist'.reverse) (histSyms_is01 hist'.reverse) .blank ∅ (Rreg.cons .blank)).trans ?_
  have hleft : listPush ((histSyms hist'.reverse).reverse ++ [.blank]) ∅ =
      Turing.ListBlank.mk (histSyms hist') := by
    rw [listPush_append, listPush_cons, listPush_nil, listBlank_cons_blank_empty,
      listPush_empty_eq_mk]; simp [histSyms, ← List.map_reverse]
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, hleft]
  exact ReachesPos.stepS (mem_p2R M s₀ tgt (.comp (.p2R 1 tgt) .blank .blank (.p2R 2 tgt)))
    (mem_p2R M s₀ tgt (.move (.p2R 2 tgt) .stay (targetState tgt)))

private lemma init_exec {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) (r₁ r₂ : ℕ) :
    ReachesPos (simMinskyRTM M s₀) (.init true, encodeMinskyRegs r₁ r₂)
      (.enter s₀, minskyTape (codeBits (minskyBitWidth q) (3 * q)) r₁ r₂) := by
  have h1 : ReachesPos (simMinskyRTM M s₀) (.init true, encodeMinskyRegs r₁ r₂)
      (.trieC (some s₀) ⟨0, Nat.zero_lt_succ _⟩ (initCode q),
        ⟨.blank, ∅, (Turing.ListBlank.mk (regSyms r₁ r₂)).cons .blank⟩) := by
    simpa [encodeMinskyRegs, minskyTape, histSyms, listBlank_mk_nil, listBlank_head_empty,
      listBlank_tail_empty] using
      ReachesPos.stepL (mem_simRuleBlock M s₀ 1 (List.mem_cons_self ..))
        (mem_simRuleBlock M s₀ 1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (L := ∅) (R := Turing.ListBlank.mk (regSyms r₁ r₂))
  simpa [histSyms, listPush_cons, listPush_nil, targetState, initCode] using
    h1.trans (trie_and_walkRight_exec M s₀ (some s₀) (initCode q) [] r₁ r₂)

private lemma phase2_exec {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s : Fin q) (br : Fin 3)
    (hist : List Bool) (r₁ r₂ : ℕ) :
    ∃ hist' : List Bool, ReachesPos (simMinskyRTM M s₀)
      (.p2L 0 s br, minskyTape hist r₁ r₂)
      (targetState (tgtOf M s br), minskyTape hist' r₁ r₂) := by
  refine ⟨hist ++ codeBits (minskyBitWidth q) (tagCode s br).val, ?_⟩
  rw [minskyTape, ← listPush_empty_eq_mk]
  refine (ReachesPos.comp
    (mem_p2L M s₀ s br (.comp (.p2L 0 s br) .blank .blank (.p2L 1 s br)))).trans ?_
  refine (ReachesPos.walkLeft01 (mem_p2L M s₀ s br (.move (.p2L 1 s br) .left (.p2L 2 s br)))
    (mem_p2L M s₀ s br (.comp (.p2L 2 s br) .zero .zero (.p2L 1 s br)))
    (mem_p2L M s₀ s br (.comp (.p2L 2 s br) .one .one (.p2L 1 s br)))
    (histSyms hist) (histSyms_is01 hist) .blank ∅ (Turing.ListBlank.mk (regSyms r₁ r₂))).trans ?_
  simp only [listBlank_head_empty, listBlank_tail_empty]
  refine (ReachesPos.stepS (mem_p2L M s₀ s br (.comp (.p2L 2 s br) .blank .blank (.p2L 3 s br)))
    (mem_p2L M s₀ s br (.move (.p2L 3 s br) .stay
      (.trieC (tgtOf M s br) ⟨0, Nat.zero_lt_succ _⟩ (tagCode s br))))).trans ?_
  exact trie_and_walkRight_exec M s₀ (tgtOf M s br) (tagCode s br) hist r₁ r₂

/-! ### Shared Phase-1 Macro Helpers and Per-Instruction Execution -/

section Phase1Helpers
variable {q : ℕ} {M : Minsky.Machine (Fin q)} {s₀ s : Fin q}

private lemma p1StepS {k : P1Kind} (hk : p1KindOf (M.trans s) = k) (p m dst : P1Local)
    (x z : RTMSymbol) {L R : Turing.ListBlank RTMSymbol}
    (hc : RTMTrans.comp p x z m ∈ p1Template k := by simp [p1Template])
    (hm : RTMTrans.move m .stay dst ∈ p1Template k := by simp [p1Template]) :
    ReachesPos (simMinskyRTM M s₀) (embedP1 s p, ⟨x, L, R⟩) (embedP1 s dst, ⟨z, L, R⟩) :=
  ReachesPos.stepS (mem_p1_comp M s₀ s (hk ▸ hc)) (mem_p1_move M s₀ s (hk ▸ hm))
private lemma p1StepR {k : P1Kind} (hk : p1KindOf (M.trans s) = k) (p m dst : P1Local)
    (x z : RTMSymbol) {L R : Turing.ListBlank RTMSymbol}
    (hc : RTMTrans.comp p x z m ∈ p1Template k := by simp [p1Template])
    (hm : RTMTrans.move m .right dst ∈ p1Template k := by simp [p1Template]) :
    ReachesPos (simMinskyRTM M s₀) (embedP1 s p, ⟨x, L, R⟩)
      (embedP1 s dst, ⟨R.head, L.cons z, R.tail⟩) :=
  ReachesPos.stepR (mem_p1_comp M s₀ s (hk ▸ hc)) (mem_p1_move M s₀ s (hk ▸ hm))
private lemma p1StepL {k : P1Kind} (hk : p1KindOf (M.trans s) = k) (p m dst : P1Local)
    (x z : RTMSymbol) {L R : Turing.ListBlank RTMSymbol}
    (hc : RTMTrans.comp p x z m ∈ p1Template k := by simp [p1Template])
    (hm : RTMTrans.move m .left dst ∈ p1Template k := by simp [p1Template]) :
    ReachesPos (simMinskyRTM M s₀) (embedP1 s p, ⟨x, L, R⟩)
      (embedP1 s dst, ⟨L.head, L.tail, R.cons z⟩) :=
  ReachesPos.stepL (mem_p1_comp M s₀ s (hk ▸ hc)) (mem_p1_move M s₀ s (hk ▸ hm))
private lemma p1WalkR1 {k : P1Kind} (hk : p1KindOf (M.trans s) = k) (p m c : P1Local)
    (x z : RTMSymbol) (n : ℕ) (L R : Turing.ListBlank RTMSymbol)
    (hc : RTMTrans.comp p x z m ∈ p1Template k := by simp [p1Template])
    (hm : RTMTrans.move m .right c ∈ p1Template k := by simp [p1Template])
    (h1 : RTMTrans.comp c .one .one m ∈ p1Template k := by simp [p1Template]) :
    ReachesPos (simMinskyRTM M s₀) (embedP1 s p, ⟨x, L, listPush (List.replicate n .one) R⟩)
      (embedP1 s c, ⟨R.head, listPush (List.replicate n .one ++ [z]) L, R.tail⟩) :=
  (ReachesPos.comp (mem_p1_comp M s₀ s (hk ▸ hc))).trans
    (ReachesPos.walkRightOnes (mem_p1_move M s₀ s (hk ▸ hm)) (mem_p1_comp M s₀ s (hk ▸ h1)) n z L R)
private lemma p1WalkL1 {k : P1Kind} (hk : p1KindOf (M.trans s) = k) (p m c : P1Local)
    (x z : RTMSymbol) (n : ℕ) (L R : Turing.ListBlank RTMSymbol)
    (hc : RTMTrans.comp p x z m ∈ p1Template k := by simp [p1Template])
    (hm : RTMTrans.move m .left c ∈ p1Template k := by simp [p1Template])
    (h1 : RTMTrans.comp c .one .one m ∈ p1Template k := by simp [p1Template]) :
    ReachesPos (simMinskyRTM M s₀) (embedP1 s p, ⟨x, listPush (List.replicate n .one) L, R⟩)
      (embedP1 s c, ⟨L.head, L.tail, listPush (List.replicate n .one ++ [z]) R⟩) :=
  (ReachesPos.comp (mem_p1_comp M s₀ s (hk ▸ hc))).trans
    (ReachesPos.walkLeftOnes (mem_p1_move M s₀ s (hk ▸ hm)) (mem_p1_comp M s₀ s (hk ▸ h1)) n z L R)
private lemma p1WalkRightReg {k : P1Kind} (hk : p1KindOf (M.trans s) = k) (hist : List Bool)
    (r₁ r₂ : ℕ)
    (h1 : RTMTrans.comp .enter .blank .blank (.m 0) ∈ p1Template k := by simp [p1Template])
    (h2 : RTMTrans.move (.m 0) .right (.c 0) ∈ p1Template k := by simp [p1Template])
    (h3 : RTMTrans.comp (.c 0) .zero .zero (.m 0) ∈ p1Template k := by simp [p1Template])
    (h4 : RTMTrans.comp (.c 0) .one .one (.m 0) ∈ p1Template k := by simp [p1Template]) :
    ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist r₁ r₂)
      (.p1C s 0, ⟨.blank, listPush ((regSyms r₁ r₂).reverse ++ [.blank])
        (Turing.ListBlank.mk (histSyms hist)), ∅⟩) := by
  rw [minskyTape, ← listPush_empty_eq_mk (regSyms r₁ r₂)]
  refine (ReachesPos.comp (mem_p1_comp M s₀ s (hk ▸ h1))).trans ?_
  simpa [embedP1, listBlank_head_empty, listBlank_tail_empty] using
    ReachesPos.walkRight01 (mem_p1_move M s₀ s (hk ▸ h2)) (mem_p1_comp M s₀ s (hk ▸ h3))
      (mem_p1_comp M s₀ s (hk ▸ h4)) (regSyms r₁ r₂) (regSyms_is01 r₁ r₂) .blank
      (Turing.ListBlank.mk (histSyms hist)) ∅
private lemma p1WalkBack01 {k : P1Kind} (hk : p1KindOf (M.trans s) = k) (c₁ m₁ c₂ m₂ : P1Local)
    (br : Fin 3) (x : RTMSymbol) (hist : List Bool) (a b : ℕ)
    (h1 : RTMTrans.comp c₁ x .blank m₁ ∈ p1Template k := by simp [p1Template])
    (h2 : RTMTrans.move m₁ .left c₂ ∈ p1Template k := by simp [p1Template])
    (h3 : RTMTrans.comp c₂ .zero .zero m₁ ∈ p1Template k := by simp [p1Template])
    (h4 : RTMTrans.comp c₂ .one .one m₁ ∈ p1Template k := by simp [p1Template])
    (h5 : RTMTrans.comp c₂ .blank .blank m₂ ∈ p1Template k := by simp [p1Template])
    (h6 : RTMTrans.move m₂ .stay (.exit br) ∈ p1Template k := by simp [p1Template]) :
    ReachesPos (simMinskyRTM M s₀) (embedP1 s c₁, ⟨x, listPush (regSyms a b).reverse
      ((Turing.ListBlank.mk (histSyms hist)).cons .blank), ∅⟩)
      (.p2L 0 s br, minskyTape hist a b) := by
  have hr : listPush (regSyms a b ++ [.blank]) ∅ = Turing.ListBlank.mk (regSyms a b) := by
    rw [listPush_append, listPush_cons, listPush_nil, listBlank_cons_blank_empty,
      listPush_empty_eq_mk]
  refine (ReachesPos.comp (mem_p1_comp M s₀ s (hk ▸ h1))).trans ?_
  refine (ReachesPos.walkLeft01 (mem_p1_move M s₀ s (hk ▸ h2)) (mem_p1_comp M s₀ s (hk ▸ h3))
    (mem_p1_comp M s₀ s (hk ▸ h4)) (regSyms a b).reverse (by simpa using regSyms_is01 a b)
    .blank ((Turing.ListBlank.mk (histSyms hist)).cons .blank) ∅).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, List.reverse_reverse, hr]
  exact p1StepS hk c₂ m₂ (.exit br) .blank .blank h5 h6
private lemma p1WalkBackOnes {k : P1Kind} (hk : p1KindOf (M.trans s) = k) (c₁ m₁ c₂ m₂ : P1Local)
    (br : Fin 3) (hist : List Bool) (r₁ r₂ : ℕ)
    (h1 : RTMTrans.comp c₁ .zero .zero m₁ ∈ p1Template k := by simp [p1Template])
    (h2 : RTMTrans.move m₁ .left c₂ ∈ p1Template k := by simp [p1Template])
    (h3 : RTMTrans.comp c₂ .one .one m₁ ∈ p1Template k := by simp [p1Template])
    (h4 : RTMTrans.comp c₂ .blank .blank m₂ ∈ p1Template k := by simp [p1Template])
    (h5 : RTMTrans.move m₂ .stay (.exit br) ∈ p1Template k := by simp [p1Template]) :
    ReachesPos (simMinskyRTM M s₀) (embedP1 s c₁, ⟨.zero, listPush (List.replicate r₁ .one)
      ((Turing.ListBlank.mk (histSyms hist)).cons .blank),
      listPush (List.replicate r₂ .one ++ [.zero]) ∅⟩) (.p2L 0 s br, minskyTape hist r₁ r₂) := by
  have hr : listPush (List.replicate r₁ .one ++ [.zero])
        (listPush (List.replicate r₂ .one ++ [.zero]) ∅) = Turing.ListBlank.mk (regSyms r₁ r₂) := by
    rw [← listPush_empty_eq_mk]; simp [regSyms, listPush_append, listPush_cons, listPush_nil]
  refine (p1WalkL1 hk c₁ m₁ c₂ .zero .zero r₁
    ((Turing.ListBlank.mk (histSyms hist)).cons .blank)
    (listPush (List.replicate r₂ .one ++ [.zero]) ∅) h1 h2 h3).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, hr]
  exact p1StepS hk c₂ m₂ (.exit br) .blank .blank h4 h5

end Phase1Helpers

private lemma phase1_halt {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s : Fin q)
    (htr : M.trans s = none) (hist : List Bool) (r₁ r₂ : ℕ) :
    ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist r₁ r₂)
      (.p2L 0 s 0, minskyTape hist r₁ r₂) :=
  p1StepS (s₀ := s₀) (show p1KindOf (M.trans s) = .halt by simp [htr, p1KindOf])
    .enter (.m 0) (.exit 0) .blank .blank

private lemma phase1_incRight {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s s' : Fin q)
    (htr : M.trans s = some (.incRight s')) (hist : List Bool) (r₁ r₂ : ℕ) :
    ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist r₁ r₂)
      (.p2L 0 s 0, minskyTape hist r₁ (r₂ + 1)) := by
  let Lh := Turing.ListBlank.mk (histSyms hist)
  let pref : List RTMSymbol := List.replicate r₁ .one ++ [.zero] ++ List.replicate r₂ .one
  have hk : p1KindOf (M.trans s) = .incR := by simp [htr, p1KindOf]
  refine (p1WalkRightReg (s₀ := s₀) hk hist r₁ r₂).trans ?_
  rw [show (regSyms r₁ r₂).reverse ++ [.blank] = .zero :: (pref.reverse ++ [.blank]) by
    simp [regSyms, pref], listPush_cons]
  refine (p1StepL (s₀ := s₀) hk (.c 0) (.m 1) (.c 1) .blank .blank).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, listBlank_cons_blank_empty]
  refine (p1StepR (s₀ := s₀) hk (.c 1) (.m 2) (.c 2) .zero .one).trans ?_
  simp only [listBlank_head_empty, listBlank_tail_empty]
  refine (p1StepR (s₀ := s₀) hk (.c 2) (.m 3) (.c 3) .blank .zero).trans ?_
  simp only [listBlank_head_empty, listBlank_tail_empty]
  have hl : ((listPush (pref.reverse ++ [.blank]) Lh).cons .one).cons .zero =
      listPush (regSyms r₁ (r₂ + 1)).reverse (Lh.cons .blank) := by
    have hr : .zero :: .one :: (pref.reverse ++ [.blank]) =
        (regSyms r₁ (r₂ + 1)).reverse ++ [.blank] := by
      simp [regSyms, pref, List.replicate_succ', List.reverse_append, List.append_assoc]
    rw [← listPush_cons, ← listPush_cons, hr, listPush_append, listPush_cons, listPush_nil]
  rw [hl]; exact p1WalkBack01 (s₀ := s₀) hk (.c 3) (.m 4) (.c 4) (.m 5) 0 .blank hist r₁ (r₂ + 1)

private lemma phase1_decRight_zero {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s sN sZ : Fin q)
    (htr : M.trans s = some (.decRight sN sZ)) (hist : List Bool) (r₁ : ℕ) :
    ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist r₁ 0)
      (.p2L 0 s 0, minskyTape hist r₁ 0) := by
  have hk : p1KindOf (M.trans s) = .decR := by simp [htr, p1KindOf]
  refine (p1WalkRightReg (s₀ := s₀) hk hist r₁ 0).trans ?_
  rw [show (regSyms r₁ 0).reverse ++ [.blank] =
      .zero :: .zero :: (List.replicate r₁ .one ++ [.blank]) by
    simp [regSyms, List.reverse_replicate], listPush_cons, listPush_cons]
  refine (p1StepL (s₀ := s₀) hk (.c 0) (.m 1) (.c 1) .blank .blank).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, listBlank_cons_blank_empty]
  refine (p1StepL (s₀ := s₀) hk (.c 1) (.m 2) (.c 2) .zero .zero).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, listPush_append,
    listPush_cons, listPush_nil]
  exact p1WalkBackOnes (s₀ := s₀) hk (.c 2) (.m 3) (.c 3) (.m 4) 0 hist r₁ 0

private lemma phase1_decRight_succ {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s sN sZ : Fin q)
    (htr : M.trans s = some (.decRight sN sZ)) (hist : List Bool) (r₁ r₂ : ℕ) :
    ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist r₁ (r₂ + 1))
      (.p2L 0 s 1, minskyTape hist r₁ r₂) := by
  let Lh := Turing.ListBlank.mk (histSyms hist)
  let pref : List RTMSymbol := List.replicate r₁ .one ++ [.zero] ++ List.replicate r₂ .one
  have hk : p1KindOf (M.trans s) = .decR := by simp [htr, p1KindOf]
  refine (p1WalkRightReg (s₀ := s₀) hk hist r₁ (r₂ + 1)).trans ?_
  rw [show (regSyms r₁ (r₂ + 1)).reverse ++ [.blank] =
      .zero :: .one :: (pref.reverse ++ [.blank]) by
    simp [regSyms, pref, List.replicate_succ', List.reverse_append, List.append_assoc],
    listPush_cons, listPush_cons]
  refine (p1StepL (s₀ := s₀) hk (.c 0) (.m 1) (.c 1) .blank .blank).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, listBlank_cons_blank_empty]
  refine (p1StepL (s₀ := s₀) hk (.c 1) (.m 2) (.c 2) .zero .zero).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  refine (p1StepR (s₀ := s₀) hk (.c 2) (.m 5) (.c 5) .one .zero).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  have hl : (listPush (pref.reverse ++ [.blank]) Lh).cons .zero =
      listPush (regSyms r₁ r₂).reverse (Lh.cons .blank) := by
    have hr : .zero :: (pref.reverse ++ [.blank]) = (regSyms r₁ r₂).reverse ++ [.blank] := by
      simp [regSyms, pref]
    rw [← listPush_cons, hr, listPush_append, listPush_cons, listPush_nil]
  rw [hl]; exact p1WalkBack01 (s₀ := s₀) hk (.c 5) (.m 6) (.c 6) (.m 7) 1 .zero hist r₁ r₂

private lemma phase1_incLeft {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s s' : Fin q)
    (htr : M.trans s = some (.incLeft s')) (hist : List Bool) (r₁ r₂ : ℕ) :
    ∃ br : Fin 3, tgtOf M s br = some s' ∧
      ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist r₁ r₂)
        (.p2L 0 s br, minskyTape hist (r₁ + 1) r₂) := by
  let Lh := Turing.ListBlank.mk (histSyms hist)
  let Rtail := listPush (List.replicate r₂ .one ++ [.zero]) ∅
  have hk : p1KindOf (M.trans s) = .incL := by simp [htr, p1KindOf]
  have hright : Turing.ListBlank.mk (regSyms r₁ r₂) =
      listPush (List.replicate r₁ .one) (Rtail.cons .zero) := by
    rw [← listPush_empty_eq_mk]; simp [regSyms, Rtail, listPush_append, listPush_cons, listPush_nil]
  have hLsucc : (listPush (List.replicate r₁ .one ++ [.blank]) Lh).cons .one =
      listPush (List.replicate (r₁ + 1) .one ++ [.blank]) Lh := by
    rw [← listPush_cons, List.replicate_succ, List.cons_append]
  have s0 : ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist r₁ r₂)
      (.p1C s 0, ⟨.zero, listPush (List.replicate r₁ .one ++ [.blank]) Lh, Rtail⟩) := by
    rw [minskyTape, hright]
    simpa [embedP1] using p1WalkR1 (s₀ := s₀) hk .enter (.m 0) (.c 0) .blank .blank r₁ Lh
      (Rtail.cons .zero)
  cases r₂ with
  | zero =>
    refine ⟨0, by simp [tgtOf, htr], s0.trans ?_⟩
    simp only [Rtail, List.replicate_zero, List.nil_append, listPush_cons, listPush_nil]
    refine (p1StepR (s₀ := s₀) hk (.c 0) (.m 1) (.c 1) .zero .one).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, hLsucc]
    refine (p1StepR (s₀ := s₀) hk (.c 1) (.m 2) (.c 2) .zero .zero).trans ?_
    simp only [listBlank_head_empty, listBlank_tail_empty]
    refine (p1StepR (s₀ := s₀) hk (.c 2) (.m 3) (.c 3) .blank .zero).trans ?_
    simp only [listBlank_head_empty, listBlank_tail_empty]
    have hl : ((listPush (List.replicate (r₁ + 1) .one ++ [.blank]) Lh).cons .zero).cons .zero =
        listPush (regSyms (r₁ + 1) 0).reverse (Lh.cons .blank) := by
      have hr : .zero :: .zero :: (List.replicate (r₁ + 1) .one ++ [.blank]) =
          (regSyms (r₁ + 1) 0).reverse ++ [.blank] := by simp [regSyms, List.reverse_replicate]
      rw [← listPush_cons, ← listPush_cons, hr, listPush_append, listPush_cons, listPush_nil]
    rw [hl]; exact p1WalkBack01 (s₀ := s₀) hk (.c 3) (.m 4) (.c 4) (.m 5) 0 .blank hist (r₁ + 1) 0
  | succ r₂ =>
    refine ⟨1, by simp [tgtOf, htr], s0.trans ?_⟩
    have hRt : Rtail =
        (listPush (List.replicate r₂ .one) ((∅ : Turing.ListBlank RTMSymbol).cons .zero)).cons
          .one := by
      simp [Rtail, List.replicate_succ, listPush_append, listPush_cons, listPush_nil]
    rw [hRt]; refine (p1StepR (s₀ := s₀) hk (.c 0) (.m 1) (.c 1) .zero .one).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, hLsucc]
    refine (p1WalkR1 (s₀ := s₀) hk (.c 1) (.m 6) (.c 6) .one .zero r₂
      (listPush (List.replicate (r₁ + 1) .one ++ [.blank]) Lh)
      ((∅ : Turing.ListBlank RTMSymbol).cons .zero)).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    refine (p1StepR (s₀ := s₀) hk (.c 6) (.m 7) (.c 7) .zero .one).trans ?_
    simp only [listBlank_head_empty, listBlank_tail_empty]
    refine (p1StepR (s₀ := s₀) hk (.c 7) (.m 8) (.c 8) .blank .zero).trans ?_
    simp only [listBlank_head_empty, listBlank_tail_empty]
    have hl : ((listPush (List.replicate r₂ .one ++ [.zero])
          (listPush (List.replicate (r₁ + 1) .one ++ [.blank]) Lh)).cons .one).cons .zero =
        listPush (regSyms (r₁ + 1) (r₂ + 1)).reverse (Lh.cons .blank) := by
      rw [← listPush_append, ← listPush_cons, ← listPush_cons]
      have hr : .zero :: .one :: ((List.replicate r₂ .one ++ [.zero]) ++
            (List.replicate (r₁ + 1) .one ++ [.blank])) =
          (regSyms (r₁ + 1) (r₂ + 1)).reverse ++ [.blank] := by
        have h1 : ∀ n (l : List RTMSymbol), RTMSymbol.one :: (List.replicate n .one ++ l) =
            List.replicate n .one ++ .one :: l := fun n l => by
          rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]
          rfl
        simp only [regSyms, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.reverse_replicate, List.nil_append, List.append_assoc, List.cons_append,
          List.replicate_succ, h1]
      rw [hr, listPush_append, listPush_cons, listPush_nil]
    rw [hl]
    exact p1WalkBack01 (s₀ := s₀) hk (.c 8) (.m 9) (.c 9) (.m 10) 1 .blank hist (r₁ + 1) (r₂ + 1)

private lemma phase1_decLeft_zero {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s sN sZ : Fin q)
    (htr : M.trans s = some (.decLeft sN sZ)) (hist : List Bool) (r₂ : ℕ) :
    ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist 0 r₂)
      (.p2L 0 s 0, minskyTape hist 0 r₂) := by
  let Rtail := listPush (List.replicate r₂ .one ++ [.zero]) ∅
  have hk : p1KindOf (M.trans s) = .decL := by simp [htr, p1KindOf]
  have hright : Turing.ListBlank.mk (regSyms 0 r₂) = Rtail.cons .zero := by
    rw [← listPush_empty_eq_mk]; simp [regSyms, Rtail, listPush_append, listPush_cons, listPush_nil]
  rw [minskyTape, hright]
  refine (p1StepR (s₀ := s₀) hk .enter (.m 0) (.c 0) .blank .blank).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  refine (p1StepL (s₀ := s₀) hk (.c 0) (.m 1) (.c 1) .zero .zero).trans ?_
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  exact p1StepS (s₀ := s₀) hk (.c 1) (.m 2) (.exit 0) .blank .blank

private lemma phase1_decLeft_succ {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s sN sZ : Fin q)
    (htr : M.trans s = some (.decLeft sN sZ)) (hist : List Bool) (r₁ r₂ : ℕ) :
    ∃ br : Fin 3, tgtOf M s br = some sN ∧
      ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist (r₁ + 1) r₂)
        (.p2L 0 s br, minskyTape hist r₁ r₂) := by
  let Lh := Turing.ListBlank.mk (histSyms hist)
  let Rtail := listPush (List.replicate r₂ .one ++ [.zero]) ∅
  let Lk := listPush (List.replicate r₁ .one ++ [.blank]) Lh
  have hk : p1KindOf (M.trans s) = .decL := by simp [htr, p1KindOf]
  have hright : Turing.ListBlank.mk (regSyms (r₁ + 1) r₂) =
      listPush (List.replicate (r₁ + 1) .one) (Rtail.cons .zero) := by
    rw [← listPush_empty_eq_mk]; simp [regSyms, Rtail, listPush_append, listPush_cons, listPush_nil]
  have hLk : listPush (List.replicate (r₁ + 1) .one ++ [.blank]) Lh = Lk.cons .one := by
    simp [Lk, List.replicate_succ, listPush_cons]
  have spref : ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist (r₁ + 1) r₂)
      (.p1C s 3, ⟨.zero, Lk.cons .zero, Rtail⟩) := by
    rw [minskyTape, hright]
    refine (p1WalkR1 (s₀ := s₀) hk .enter (.m 0) (.c 0) .blank .blank (r₁ + 1) Lh
      (Rtail.cons .zero)).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, hLk]
    refine (p1StepL (s₀ := s₀) hk (.c 0) (.m 1) (.c 1) .zero .zero).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    simpa [embedP1] using p1StepR (s₀ := s₀) hk (.c 1) (.m 3) (.c 3) .one .zero
      (L := Lk) (R := Rtail.cons .zero)
  cases r₂ with
  | zero =>
    refine ⟨1, by simp [tgtOf, htr], spref.trans ?_⟩
    simp only [Rtail, List.replicate_zero, List.nil_append, listPush_cons, listPush_nil]
    refine (p1StepR (s₀ := s₀) hk (.c 3) (.m 4) (.c 4) .zero .zero).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    have hLrev : (Lk.cons .zero).cons .zero =
        listPush (regSyms r₁ 0).reverse (Lh.cons .blank) := by
      simp only [Lk, ← listPush_cons]
      have hr : .zero :: .zero :: (List.replicate r₁ .one ++ [.blank]) =
          (regSyms r₁ 0).reverse ++ [.blank] := by simp [regSyms, List.reverse_replicate]
      rw [hr, listPush_append, listPush_cons, listPush_nil]
    rw [hLrev]; exact p1WalkBack01 (s₀ := s₀) hk (.c 4) (.m 5) (.c 5) (.m 6) 1 .zero hist r₁ 0
  | succ r₂ =>
    refine ⟨2, by simp [tgtOf, htr], spref.trans ?_⟩
    let Rrest := listPush (List.replicate r₂ .one) ((∅ : Turing.ListBlank RTMSymbol).cons .zero)
    have hRt : Rtail = Rrest.cons .one := by
      simp [Rtail, Rrest, List.replicate_succ, listPush_append, listPush_cons, listPush_nil]
    rw [hRt]; refine (p1StepR (s₀ := s₀) hk (.c 3) (.m 4) (.c 4) .zero .zero).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    refine (p1StepL (s₀ := s₀) hk (.c 4) (.m 7) (.c 7) .one .one).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    have hRc : Rrest.cons .one = listPush (List.replicate (r₂ + 1) .one)
        ((∅ : Turing.ListBlank RTMSymbol).cons .zero) := by
      simp [Rrest, List.replicate_succ, listPush_cons]
    rw [hRc]
    refine (p1WalkR1 (s₀ := s₀) hk (.c 7) (.m 8) (.c 8) .zero .blank (r₂ + 1)
      (Lk.cons .zero) ((∅ : Turing.ListBlank RTMSymbol).cons .zero)).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    have hL2 : listPush (List.replicate (r₂ + 1) .one ++ [.blank]) (Lk.cons .zero) =
        (listPush (List.replicate r₂ .one) ((Lk.cons .zero).cons .blank)).cons .one := by
      simp [List.replicate_succ, listPush_append, listPush_cons, listPush_nil]
    rw [hL2]; refine (p1StepL (s₀ := s₀) hk (.c 8) (.m 9) (.c 9) .zero .blank).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, listBlank_cons_blank_empty]
    refine (p1WalkL1 (s₀ := s₀) hk (.c 9) (.m 10) (.c 10) .one .zero r₂
      ((Lk.cons .zero).cons .blank) ∅).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    refine (p1StepL (s₀ := s₀) hk (.c 10) (.m 11) (.c 11) .blank .one).trans ?_
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    have hLk' : Lk = listPush (List.replicate r₁ .one) (Lh.cons .blank) := by
      simp [Lk, listPush_append, listPush_cons, listPush_nil]
    have hrr : (listPush (List.replicate r₂ .one ++ [.zero]) ∅).cons .one =
        listPush (List.replicate (r₂ + 1) .one ++ [.zero]) ∅ := by
      simp [List.replicate_succ, listPush_cons]
    rw [hLk', hrr]
    exact p1WalkBackOnes (s₀ := s₀) hk (.c 11) (.m 12) (.c 12) (.m 13) 2 hist r₁ (r₂ + 1)

/-! ## Section 6: Single-Step and Halting Simulation Theorems -/

private lemma p1_then_p2 {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s : Fin q) (br : Fin 3)
    {hist : List Bool} {r₁ r₂ r₁' r₂' : ℕ} {st : MinskyRTMState q}
    (h1 : ReachesPos (simMinskyRTM M s₀) (.enter s, minskyTape hist r₁ r₂)
      (.p2L 0 s br, minskyTape hist r₁' r₂'))
    (htgt : targetState (tgtOf M s br) = st) :
    ∃ hist' : List Bool, ReachesPos (simMinskyRTM M s₀)
      (.enter s, minskyTape hist r₁ r₂) (st, minskyTape hist' r₁' r₂') := by
  obtain ⟨hist', h2⟩ := phase2_exec M s₀ s br hist r₁' r₂'
  rw [htgt] at h2; exact ⟨hist', h1.trans h2⟩

private lemma simMinskyRTM_step_halt {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ s : Fin q)
    (htr : M.trans s = none) (hist : List Bool) (r₁ r₂ : ℕ) :
    ∃ hist' : List Bool, ReachesPos (simMinskyRTM M s₀)
      (.enter s, minskyTape hist r₁ r₂) (.qf, minskyTape hist' r₁ r₂) :=
  p1_then_p2 M s₀ s 0 (phase1_halt M s₀ s htr hist r₁ r₂) (by simp [tgtOf, htr, targetState])

private lemma simMinskyRTM_step_active {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    {c c' : Minsky.Config (Fin q)} (hstep : M.step c = some c') (hist : List Bool) :
    ∃ hist' : List Bool, ReachesPos (simMinskyRTM M s₀)
      (.enter c.state, minskyTape hist c.reg₁ c.reg₂)
      (.enter c'.state, minskyTape hist' c'.reg₁ c'.reg₂) := by
  rcases c with ⟨s, r₁, r₂⟩; rw [Minsky.Machine.step_def] at hstep
  cases htr : M.trans s with
  | none => rw [htr] at hstep; cases hstep
  | some instr =>
    rw [htr] at hstep
    cases instr with
    | incRight s' =>
      cases hstep
      exact p1_then_p2 M s₀ s 0 (phase1_incRight M s₀ s s' htr hist r₁ r₂)
        (by simp [tgtOf, htr, targetState])
    | decRight sN sZ =>
      cases r₂ with
      | zero =>
        cases hstep
        exact p1_then_p2 M s₀ s 0 (phase1_decRight_zero M s₀ s sN sZ htr hist r₁)
          (by simp [tgtOf, htr, targetState])
      | succ r₂ =>
        cases hstep
        exact p1_then_p2 M s₀ s 1 (phase1_decRight_succ M s₀ s sN sZ htr hist r₁ r₂)
          (by simp [tgtOf, htr, targetState])
    | incLeft s' =>
      cases hstep; obtain ⟨br, htgt, h1⟩ := phase1_incLeft M s₀ s s' htr hist r₁ r₂
      exact p1_then_p2 M s₀ s br h1 (by simp [htgt, targetState])
    | decLeft sN sZ =>
      cases r₁ with
      | zero =>
        cases hstep
        exact p1_then_p2 M s₀ s 0 (phase1_decLeft_zero M s₀ s sN sZ htr hist r₂)
          (by simp [tgtOf, htr, targetState])
      | succ r₁ =>
        cases hstep; obtain ⟨br, htgt, h1⟩ := phase1_decLeft_succ M s₀ s sN sZ htr hist r₁ r₂
        exact p1_then_p2 M s₀ s br h1 (by simp [htgt, targetState])

private lemma simMinskyRTM_halts_of_minsky {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    {n : ℕ} {c c' : Minsky.Config (Fin q)} (heval : M.evalSteps n c = some c')
    (hhalt : M.trans c'.state = none) (hist : List Bool) :
    ∃ T₁, ReachesPos (simMinskyRTM M s₀)
      (.enter c.state, minskyTape hist c.reg₁ c.reg₂) (.qf, T₁) := by
  induction n generalizing c hist with
  | zero =>
    simp only [Minsky.Machine.evalSteps_zero, Option.some.injEq] at heval; subst heval
    obtain ⟨hist', h⟩ := simMinskyRTM_step_halt M s₀ c.state hhalt hist c.reg₁ c.reg₂
    exact ⟨minskyTape hist' c.reg₁ c.reg₂, h⟩
  | succ n ih =>
    rw [Minsky.Machine.evalSteps_succ, Option.bind_eq_some_iff] at heval
    obtain ⟨c₁, hstep, hrest⟩ := heval
    obtain ⟨hist₁, h1⟩ := simMinskyRTM_step_active M s₀ hstep hist
    obtain ⟨T₁, h2⟩ := ih hrest hist₁; exact ⟨T₁, h1.trans h2⟩

private lemma evalSteps_strip_prefix {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    {k n : ℕ} {c₁ c₂ : RTMConfig Q} {T₁ : Turing.Tape RTMSymbol}
    (hk : M.evalSteps k c₁ = some c₂) (hn : M.evalSteps n c₁ = some (M.qf, T₁)) :
    k ≤ n ∧ M.evalSteps (n - k) c₂ = some (M.qf, T₁) := by
  have hkn : k ≤ n := by
    by_contra hlt; push Not at hlt
    have hnone : M.evalSteps k c₁ = none := by
      rw [show k = n + (k - n) by omega, quadRTM_evalSteps_add, hn, Option.bind_some]
      exact quadRTM_evalSteps_none_of_qf M (by omega)
    rw [hnone] at hk; cases hk
  rw [show n = k + (n - k) by omega, quadRTM_evalSteps_add, hk, Option.bind_some] at hn
  exact ⟨hkn, hn⟩

private lemma minsky_halts_of_simMinskyRTM {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q)
    (n : ℕ) : ∀ (c : Minsky.Config (Fin q)) (hist : List Bool) (T₁ : Turing.Tape RTMSymbol),
      (simMinskyRTM M s₀).evalSteps n (.enter c.state, minskyTape hist c.reg₁ c.reg₂) =
        some (.qf, T₁) → M.Halts c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hist T₁ hn; rw [Minsky.Machine.halts_iff]
    cases hstep : M.step c with
    | none => exact ⟨c, Minsky.Machine.Reachable.refl c,
        (Minsky.Machine.isHalted_iff M c).mpr ((Minsky.Machine.step_eq_none_iff M c).mp hstep)⟩
    | some c' =>
      obtain ⟨hist', k, hkpos, hk⟩ := simMinskyRTM_step_active M s₀ hstep hist
      obtain ⟨hkn, hrem⟩ := evalSteps_strip_prefix (simMinskyRTM M s₀) hk hn
      obtain ⟨cf, hreach, hhalt⟩ :=
        (Minsky.Machine.halts_iff M c').mp (ih (n - k) (by omega) c' hist' T₁ hrem)
      exact ⟨cf, (Minsky.Machine.Reachable.step hstep).trans hreach, hhalt⟩

/-- Exact halting equivalence between a finite-state two-register Minsky machine `M` starting at
`⟨s₀, r₁, r₂⟩` and the alternating quadruple-form Reversible Turing Machine `simMinskyRTM M s₀`
starting at its non-reentrant initial state `q0` on `encodeMinskyRegs r₁ r₂`. -/
theorem simMinskyRTM_halts_iff {q : ℕ} (M : Minsky.Machine (Fin q)) (s₀ : Fin q) (r₁ r₂ : ℕ) :
    (simMinskyRTM M s₀).Halts (encodeMinskyRegs r₁ r₂) ↔ M.Halts ⟨s₀, r₁, r₂⟩ := by
  simp only [QuadRTM.halts_iff, QuadRTM.haltsWith_iff]
  obtain ⟨k₀, _, hk₀⟩ := init_exec M s₀ r₁ r₂
  refine ⟨fun ⟨T₁, n, hn⟩ => minsky_halts_of_simMinskyRTM M s₀ (n - k₀) ⟨s₀, r₁, r₂⟩ _ T₁
    (evalSteps_strip_prefix (simMinskyRTM M s₀) hk₀ hn).2, fun h => ?_⟩
  obtain ⟨c', hreach, hhalt⟩ := (Minsky.Machine.halts_iff M ⟨s₀, r₁, r₂⟩).mp h
  obtain ⟨n, hn⟩ := (Minsky.Machine.reachable_iff_exists_evalSteps M _ _).mp hreach
  obtain ⟨T₁, hrun⟩ := simMinskyRTM_halts_of_minsky M s₀ hn
    ((Minsky.Machine.isHalted_iff M c').mp hhalt) (codeBits (minskyBitWidth q) (3 * q))
  obtain ⟨k, _, hk⟩ := (init_exec M s₀ r₁ r₂).trans hrun; exact ⟨T₁, k, hk⟩

/-! ## Section 7: Undecidability of Alternating Quadruple RTM Halting -/

private lemma computablePred_fin_dispatch {q : ℕ} {α : Type*} [Primcodable α]
    (P : Fin q → α → Prop) (hP : ∀ s : Fin q, ComputablePred (P s)) :
    ComputablePred (fun p : Fin q × α => P p.1 p.2) := by
  classical
  have hdec : ∀ s : Fin q, ∃ f : α → Bool, Computable f ∧ ∀ a, f a = true ↔ P s a := fun s =>
    let ⟨inst, hf⟩ := hP s; ⟨fun a => @decide (P s a) (inst a), hf, fun _ => decide_eq_true_iff⟩
  choose f hf_comp hf_iff using hdec
  have hlist : ∀ l : List (Fin q),
      ∃ g : Fin q × α → Bool, Computable g ∧ ∀ p, g p = true ↔ ∃ s ∈ l, p.1 = s ∧ P s p.2 := by
    intro l; induction l with
    | nil => exact ⟨fun _ => false, Computable.const false, fun p => by simp⟩
    | cons s ls ih =>
      obtain ⟨g, hg_comp, hg_iff⟩ := ih
      let h_s : Fin q × α → Bool := fun p => decide (p.1 = s) && f s p.2
      have hh_s : Computable h_s := Primrec.and.to_comp.comp
        (Primrec.eq.comp Primrec.fst (Primrec.const s)).decide.to_comp
        ((hf_comp s).comp Computable.snd)
      refine ⟨fun p => h_s p || g p, Primrec.or.to_comp.comp hh_s hg_comp, fun p => ?_⟩
      simp only [h_s, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hf_iff, hg_iff]
      exact ⟨fun h => h.elim (fun ⟨he, hp⟩ => ⟨p.1, he ▸ List.mem_cons_self .., rfl, he ▸ hp⟩)
        (fun ⟨t, ht, he, hp⟩ => ⟨t, List.mem_cons_of_mem s ht, he, hp⟩),
        fun ⟨t, ht, he, hp⟩ => (List.mem_cons.mp ht).elim
          (fun hts => Or.inl ⟨he.trans hts, hts ▸ hp⟩) (fun htl => Or.inr ⟨t, htl, he, hp⟩)⟩
  obtain ⟨g, hg_comp, hg_iff⟩ := hlist (List.finRange q)
  refine ⟨inferInstance, hg_comp.of_eq fun p => Bool.eq_iff_iff.mpr ?_⟩
  simp only [decide_eq_true_eq, hg_iff]
  exact ⟨fun ⟨_, _, hs, hp⟩ => hs ▸ hp, fun hp => ⟨p.1, List.mem_finRange p.1, rfl, hp⟩⟩

/-- Undecidability of halting for alternating quadruple-form Reversible Turing Machines with a
non-reentrant start state `q0` (in-degree `0`) on register-encoded initial tapes. -/
theorem exists_undecidable_quadRTM_start_no_in :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : QuadRTM Q),
      (∀ r ∈ M.rules, r.dst ≠ M.q0) ∧
        ¬ ComputablePred (fun p : ℕ × ℕ => M.Halts (encodeMinskyRegs p.1 p.2)) := by
  classical
  obtain ⟨q, _, M, hundec⟩ := Minsky.Machine.exists_undecidable_halts
  have hex : ∃ s₀ : Fin q, ¬ ComputablePred (fun p : ℕ × ℕ => M.Halts ⟨s₀, p.1, p.2⟩) := by
    by_contra hall; push Not at hall
    obtain ⟨_, hfP⟩ := computablePred_fin_dispatch (fun s (p : ℕ × ℕ) => M.Halts ⟨s, p.1, p.2⟩) hall
    exact hundec ⟨inferInstance, (hfP.comp
      (Primrec.of_equiv (e := Minsky.Config.equivProd (Fin q))).to_comp).of_eq fun c =>
        Bool.eq_iff_iff.mpr (by simp)⟩
  obtain ⟨s₀, hs₀⟩ := hex
  refine ⟨MinskyRTMState q, inferInstance, inferInstance, simMinskyRTM M s₀,
    simMinskyRTM_start_no_in M s₀, fun ⟨_, hfC⟩ => hs₀ ⟨inferInstance, hfC.of_eq fun p =>
      Bool.eq_iff_iff.mpr
        (by simpa only [decide_eq_true_eq] using simMinskyRTM_halts_iff M s₀ p.1 p.2)⟩⟩

/-- Undecidability of the halting problem for alternating quadruple-form Reversible Turing
Machines on register-encoded initial tapes `encodeMinskyRegs r₁ r₂`. -/
theorem exists_undecidable_quadRTM :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : QuadRTM Q),
      ¬ ComputablePred (fun p : ℕ × ℕ => M.Halts (encodeMinskyRegs p.1 p.2)) :=
  let ⟨Q, hF, hD, M, _, hU⟩ := exists_undecidable_quadRTM_start_no_in
  ⟨Q, hF, hD, M, hU⟩

end

end Papers.arxiv_2606_24218
