module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Kelly, Victoria S. Ordonez, Michael
   R. Geller, Yohannes Abate, "Quantum algorithm for Valiant-Vazirani reduction",
   arXiv:2606.18428, https://arxiv.org/abs/2606.18428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18428.HashCNF
import Mathlib.Tactic.Linarith

/-!
# Modular Reversible Circuit Construction for the Filtered Oracle (Section 3.2)

Formalization of Section 3.2 ("Modular circuit construction", `main.tex:410-462`) and Eq. `oracle`
(`main.tex:328`) of Kelly, Ordonez, Geller, and Abate, *Quantum algorithm for Valiant-Vazirani
reduction* (`arXiv:2606.18428`).

## Main definitions

* `Papers.arxiv_2606_18428.threeAndCodes`, `Papers.arxiv_2606_18428.threeAndCleanCodes`:
  the 3AND gate from CCNOT (Toffoli) gates (Figure 4, `main.tex:413-421`).
* `Papers.arxiv_2606_18428.clauseSignatureCodes`, `Papers.arxiv_2606_18428.clauseCodes`:
  the 8 clause-signature circuits using Pauli-`X` and 3AND gates after copying inputs to
  ancillas (Figure 3, `main.tex:374-380, 430-442`).
* `Papers.arxiv_2606_18428.conjunctionLadderCodes`: the mirrored CCNOT ladder computing
  `M`-bit conjunction while restoring all `M - 2` ladder ancillas to `|0⟩` (Figure 5,
  `main.tex:443-461`).
* `Papers.arxiv_2606_18428.threeCNFOracleCodes`,
  `Papers.arxiv_2606_18428.filteredOracleCodes`: complete reversible oracles for an arbitrary
  3-CNF formula and for the Valiant-Vazirani filtered Boolean function `φ(x) = f(x) ∧ [h(x) = 0]`.

## Main results

* `Papers.arxiv_2606_18428.classicalRun_uncompute_sandwich`: general Bennett uncomputation
  theorem for mirrored reversible circuits `W ++ M ++ W.reverse`.
* `Papers.arxiv_2606_18428.implementsOracle_threeCNFOracleCodes`,
  `Papers.arxiv_2606_18428.threeCNFOracle_resources`: exact unitary oracle correctness with
  `≤ 6 M` ancillas and `≤ 6 M` CCNOT gates (`O(M)`, `main.tex:447`).
* `Papers.arxiv_2606_18428.implementsOracle_filteredOracleCodes`,
  `Papers.arxiv_2606_18428.filteredOracle_resources_cubic`: exact filtered oracle
  `U |x⟩|0⟩^{⊗ r}|y⟩ = |x⟩|0⟩^{⊗ r}|y ⊕ φ(x)⟩` with `O(n^3)` ancillas and `O(n^3)` CCNOT gates
  (`main.tex:326-335, 447-451, 465`).
-/

public section

namespace Papers.arxiv_2606_18428

open Cslib
open Cslib.Quantum
open Cslib.Quantum.GateCode

/-! ### Classical Reversal and Bennett Uncomputation -/

/-- Reversing a classical gate-code list implements `GateCode.classicalUnrun`. -/
theorem classicalRun_reverse_eq_classicalUnrun {m : ℕ} (gs : List GateCode) (x : Fin m → Bool) :
    classicalRun gs.reverse x = classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, classicalRun_append, ih, classicalUnrun_cons]
    rfl

/-- Reversing a well-formed classical gate-code list preserves `GateCode.IsClassical`. -/
theorem isClassical_reverse {m : ℕ} {gs : List GateCode} (h : IsClassical m gs) :
    IsClassical m gs.reverse :=
  fun g hg => h g (List.mem_reverse.mp hg)

private theorem list_all_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem classicalStep_update_of_disjoint {m : ℕ} {g : GateCode} {out : ℕ}
    (hout : out < m) (ht : target g ≠ out) (hc : out ∉ controls g)
    (x : Fin m → Bool) (v : Bool) :
    classicalStep g (Function.update x ⟨out, hout⟩ v) =
      Function.update (classicalStep g x) ⟨out, hout⟩ v := by
  apply funext_readBit
  intro c
  have hall : (controls g).all (readBit (Function.update x ⟨out, hout⟩ v)) =
      (controls g).all (readBit x) := by
    refine list_all_congr fun q hq => ?_
    have hne : q ≠ out := fun heq => hc (heq ▸ hq)
    by_cases hqm : q < m
    · rw [readBit_of_lt (Function.update x ⟨out, hout⟩ v) hqm, readBit_of_lt x hqm,
        Function.update_of_ne (Fin.ne_of_val_ne hne)]
    · rw [readBit_of_le _ (Nat.le_of_not_lt hqm), readBit_of_le _ (Nat.le_of_not_lt hqm)]
  by_cases hco : c = out
  · subst hco
    rw [readBit_classicalStep, readBit_of_lt (Function.update x ⟨c, hout⟩ v) hout,
      readBit_of_lt (Function.update (classicalStep g x) ⟨c, hout⟩ v) hout,
      Function.update_self, Function.update_self]
    simp [ht.symm]
  · by_cases hcm : c < m
    · rw [readBit_classicalStep,
        readBit_of_lt (Function.update x ⟨out, hout⟩ v) hcm,
        readBit_of_lt (Function.update (classicalStep g x) ⟨out, hout⟩ v) hcm,
        Function.update_of_ne (Fin.ne_of_val_ne hco),
        Function.update_of_ne (Fin.ne_of_val_ne hco),
        ← readBit_of_lt x hcm, ← readBit_of_lt (classicalStep g x) hcm,
        readBit_classicalStep, hall]
    · rw [readBit_of_le _ (Nat.le_of_not_lt hcm), readBit_of_le _ (Nat.le_of_not_lt hcm)]

private theorem classicalRun_update_of_disjoint {m : ℕ} {gs : List GateCode} {out : ℕ}
    (hout : out < m) (hdisj : ∀ g ∈ gs, target g ≠ out ∧ out ∉ controls g)
    (x : Fin m → Bool) (v : Bool) :
    classicalRun gs (Function.update x ⟨out, hout⟩ v) =
      Function.update (classicalRun gs x) ⟨out, hout⟩ v := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalRun_cons,
      classicalStep_update_of_disjoint hout (hdisj g (List.mem_cons_self ..)).1
        (hdisj g (List.mem_cons_self ..)).2,
      ih (fun g' hg' => hdisj g' (List.mem_cons_of_mem _ hg'))]

/-- **Bennett uncomputation sandwich**: if classical circuit `W` never touches wire `out`, and
middle circuit `M` only updates wire `out` by XORing `b` on `classicalRun W x`, then the
mirrored circuit `W ++ M ++ W.reverse` leaves all other wires unchanged and XORs `b` into
wire `out`. -/
theorem classicalRun_uncompute_sandwich {m : ℕ} {W M : List GateCode} {out : ℕ}
    (hout : out < m) (hW : IsClassical m W)
    (hdisj : ∀ g ∈ W, target g ≠ out ∧ out ∉ controls g)
    (x : Fin m → Bool) (b : Bool)
    (hM : classicalRun M (classicalRun W x) =
      Function.update (classicalRun W x) ⟨out, hout⟩ (readBit (classicalRun W x) out ^^ b)) :
    classicalRun (W ++ M ++ W.reverse) x =
      Function.update x ⟨out, hout⟩ (readBit x out ^^ b) := by
  have hout_eq : readBit (classicalRun W x) out = readBit x out :=
    readBit_classicalRun_of_forall_ne (fun g hg => (hdisj g hg).1) x
  have hrev_disj : ∀ g ∈ W.reverse, target g ≠ out ∧ out ∉ controls g :=
    fun g hg => hdisj g (List.mem_reverse.mp hg)
  rw [classicalRun_append, classicalRun_append, hM, hout_eq,
    classicalRun_update_of_disjoint hout hrev_disj,
    classicalRun_reverse_eq_classicalUnrun, classicalUnrun_classicalRun hW]

private theorem isClassical_not {m t : ℕ} (ht : t < m) : IsClassical m [(false, t, [])] := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨rfl, by simp [WellFormed, ht]⟩

private theorem isClassical_cnot {m t c : ℕ} (ht : t < m) (hc : c < m) (hne : t ≠ c) :
    IsClassical m [(false, t, [c])] := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨rfl, by simp [WellFormed, ht, hc, hne]⟩

private theorem isClassical_ccnot {m t c₁ c₂ : ℕ}
    (ht : t < m) (hc₁ : c₁ < m) (hc₂ : c₂ < m)
    (h1 : t ≠ c₁) (h2 : t ≠ c₂) (h3 : c₁ ≠ c₂) :
    IsClassical m [(false, t, [c₁, c₂])] := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨rfl, by simp [WellFormed, ht, hc₁, hc₂, h1, h2, h3]⟩

private theorem classicalRun_single_ccnot {m t c₁ c₂ : ℕ} (ht : t < m)
    (x : Fin m → Bool) :
    classicalRun [(false, t, [c₁, c₂])] x =
      Function.update x ⟨t, ht⟩ (readBit x t ^^ (readBit x c₁ && readBit x c₂)) := by
  apply funext_readBit
  intro q
  rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
  by_cases hqt : q = t
  · subst hqt
    simp [ht, readBit_of_lt (Function.update x ⟨q, ht⟩ _) ht]
  · by_cases hqm : q < m
    · rw [readBit_of_lt (Function.update x ⟨t, ht⟩ _) hqm,
        Function.update_of_ne (Fin.ne_of_val_ne hqt), ← readBit_of_lt x hqm]
      simp [hqt]
    · rw [readBit_of_le _ (Nat.le_of_not_lt hqm), readBit_of_le _ (Nat.le_of_not_lt hqm)]
      simp [hqt]

/-! ### 3AND Gate and the 8 Clause Signatures (Figures 3 and 4, `main.tex:374-380, 413-442`) -/

/-- Forward 3AND gate on wires `(q1, q2, q3)` with intermediate ancilla `q4` and target `q5`
using 2 CCNOT (Toffoli) gates (Figure 4, `main.tex:413-421`). -/
def threeAndCodes (q1 q2 q3 q4 q5 : ℕ) : List GateCode :=
  [(false, q4, [q1, q2]), (false, q5, [q3, q4])]

/-- Clean 3AND gate restoring `q4` to `|0⟩` immediately using 3 CCNOT gates (Figure 4). -/
def threeAndCleanCodes (q1 q2 q3 q4 q5 : ℕ) : List GateCode :=
  [(false, q4, [q1, q2]), (false, q5, [q3, q4]), (false, q4, [q1, q2])]

@[simp]
theorem ccnotCount_threeAndCodes (q1 q2 q3 q4 q5 : ℕ) :
    ccnotCount (threeAndCodes q1 q2 q3 q4 q5) = 2 := by
  simp [threeAndCodes]

@[simp]
theorem ccnotCount_threeAndCleanCodes (q1 q2 q3 q4 q5 : ℕ) :
    ccnotCount (threeAndCleanCodes q1 q2 q3 q4 q5) = 3 := by
  simp [threeAndCleanCodes]

/-- Correctness of the forward 3AND gate: starting from `q4 = false`, `q5` is XORed with
`q1 ∧ q2 ∧ q3`. -/
theorem readBit_classicalRun_threeAndCodes {m q1 q2 q3 q4 q5 : ℕ}
    (hq4 : q4 < m) (hq5 : q5 < m) (h34 : q3 ≠ q4) (h45 : q4 ≠ q5)
    (x : Fin m → Bool) (hx4 : readBit x q4 = false) :
    readBit (classicalRun (threeAndCodes q1 q2 q3 q4 q5) x) q5 =
      (readBit x q5 ^^ (readBit x q1 && readBit x q2 && readBit x q3)) := by
  simp only [threeAndCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hq4, hq5, and_true,
    hx4, h45.symm, h34, decide_true, decide_false, Bool.false_and,
    Bool.xor_false, Bool.false_xor, Bool.true_and]
  cases readBit x q1 <;> cases readBit x q2 <;> cases readBit x q3 <;> cases readBit x q5 <;> rfl

/-- Correctness of the clean 3AND gate: XORs `q1 ∧ q2 ∧ q3` into `q5` while restoring `q4`
and all other wires. -/
theorem classicalRun_threeAndCleanCodes {m q1 q2 q3 q4 q5 : ℕ}
    (hq1 : q1 < m) (hq2 : q2 < m) (hq4 : q4 < m) (hq5 : q5 < m)
    (h12 : q1 ≠ q2) (h14 : q1 ≠ q4) (h24 : q2 ≠ q4) (h34 : q3 ≠ q4)
    (h15 : q1 ≠ q5) (h25 : q2 ≠ q5) (h45 : q4 ≠ q5)
    (x : Fin m → Bool) (hx4 : readBit x q4 = false) :
    classicalRun (threeAndCleanCodes q1 q2 q3 q4 q5) x =
      Function.update x ⟨q5, hq5⟩
        (readBit x q5 ^^ (readBit x q1 && readBit x q2 && readBit x q3)) := by
  have hW : IsClassical m [(false, q4, [q1, q2])] :=
    isClassical_ccnot hq4 hq1 hq2 h14.symm h24.symm h12
  have hdisj : ∀ g ∈ [(false, q4, [q1, q2])], target g ≠ q5 ∧ q5 ∉ controls g := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    simp [h45, h15.symm, h25.symm]
  have hmid :
      classicalRun [(false, q5, [q3, q4])] (classicalRun [(false, q4, [q1, q2])] x) =
        Function.update (classicalRun [(false, q4, [q1, q2])] x) ⟨q5, hq5⟩
          (readBit (classicalRun [(false, q4, [q1, q2])] x) q5 ^^
            (readBit x q1 && readBit x q2 && readBit x q3)) := by
    rw [classicalRun_single_ccnot hq5]
    congr 2
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
      controls_mk, List.all_cons, List.all_nil, Bool.and_true, hq4, and_true, hx4, h34,
      decide_true, decide_false, Bool.false_and, Bool.xor_false, Bool.false_xor, Bool.true_and]
    cases readBit x q1 <;> cases readBit x q2 <;> cases readBit x q3 <;> rfl
  simpa [threeAndCleanCodes] using
    classicalRun_uncompute_sandwich hq5 hW hdisj x (readBit x q1 && readBit x q2 && readBit x q3)
      hmid

/-- Optional Pauli-`X` (NOT) gate applied when literal polarity `p = true` (`main.tex:377`). -/
def notIfTrue (p : Bool) (q : ℕ) : List GateCode :=
  if p then [(false, q, [])] else []

/-- Circuit implementing one of the 8 clause signatures `(p1, p2, p3) ∈ Bool³` on copied
input wires `(c1, c2, c3)` with 3AND ancillas `(q4, q5)` (Figure 3, `main.tex:374-380, 430-442`).
By De Morgan's law, `l₁ ∨ l₂ ∨ l₃ = ¬(¬l₁ ∧ ¬l₂ ∧ ¬l₃)`. -/
def clauseSignatureCodes (p1 p2 p3 : Bool) (c1 c2 c3 q4 q5 : ℕ) : List GateCode :=
  notIfTrue p1 c1 ++ notIfTrue p2 c2 ++ notIfTrue p3 c3 ++
    threeAndCodes c1 c2 c3 q4 q5 ++ [(false, q5, [])]

/-- Every one of the 8 clause-signature circuits uses exactly 2 CCNOT gates. -/
theorem ccnotCount_clauseSignatureCodes (p1 p2 p3 : Bool) (c1 c2 c3 q4 q5 : ℕ) :
    ccnotCount (clauseSignatureCodes p1 p2 p3 c1 c2 c3 q4 q5) = 2 := by
  cases p1 <;> cases p2 <;> cases p3 <;>
    simp [clauseSignatureCodes, notIfTrue, threeAndCodes]

/-- Every one of the 8 clause-signature circuits has at most 6 elementary gates. -/
theorem length_clauseSignatureCodes_le (p1 p2 p3 : Bool) (c1 c2 c3 q4 q5 : ℕ) :
    (clauseSignatureCodes p1 p2 p3 c1 c2 c3 q4 q5).length ≤ 6 := by
  cases p1 <;> cases p2 <;> cases p3 <;>
    simp [clauseSignatureCodes, notIfTrue, threeAndCodes]

private theorem readBit_classicalRun_notIfTrue {m : ℕ} (p : Bool) (q r : ℕ) (hq : q < m)
    (x : Fin m → Bool) :
    readBit (classicalRun (notIfTrue p q) x) r =
      (readBit x r ^^ (decide (r = q) && p)) := by
  cases p <;> simp [notIfTrue, readBit_classicalStep, hq]

/-- **All 8 clause signatures (Figure 3)**: for every `(p1, p2, p3) ∈ Bool³`, running
`clauseSignatureCodes` on wires `(c1, c2, c3, q4, q5)` with `q4 = q5 = false` computes
`(c1 == p1) || (c2 == p2) || (c3 == p3)` on wire `q5`. -/
theorem readBit_classicalRun_clauseSignatureCodes {m : ℕ} (p1 p2 p3 : Bool)
    (c1 c2 c3 q4 q5 : ℕ)
    (hc1 : c1 < m) (hc2 : c2 < m) (hc3 : c3 < m) (hq4 : q4 < m) (hq5 : q5 < m)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ q4) (h15 : c1 ≠ q5)
    (h23 : c2 ≠ c3) (h24 : c2 ≠ q4) (h25 : c2 ≠ q5)
    (h34 : c3 ≠ q4) (h35 : c3 ≠ q5) (h45 : q4 ≠ q5)
    (x : Fin m → Bool) (hx4 : readBit x q4 = false) (hx5 : readBit x q5 = false) :
    readBit (classicalRun (clauseSignatureCodes p1 p2 p3 c1 c2 c3 q4 q5) x) q5 =
      ((readBit x c1 == p1) || (readBit x c2 == p2) || (readBit x c3 == p3)) := by
  set x1 := classicalRun (notIfTrue p1 c1 ++ notIfTrue p2 c2 ++ notIfTrue p3 c3) x with hx1
  have hxc1 : readBit x1 c1 = (readBit x c1 ^^ p1) := by
    simp [hx1, classicalRun_append, readBit_classicalRun_notIfTrue, hc1, hc2, hc3, h12, h13]
  have hxc2 : readBit x1 c2 = (readBit x c2 ^^ p2) := by
    simp [hx1, classicalRun_append, readBit_classicalRun_notIfTrue, hc1, hc2, hc3, h12.symm, h23]
  have hxc3 : readBit x1 c3 = (readBit x c3 ^^ p3) := by
    simp [hx1, classicalRun_append, readBit_classicalRun_notIfTrue, hc1, hc2, hc3,
      h13.symm, h23.symm]
  have hxq4 : readBit x1 q4 = false := by
    simp [hx1, classicalRun_append, readBit_classicalRun_notIfTrue, hc1, hc2, hc3,
      h14.symm, h24.symm, h34.symm, hx4]
  have hxq5 : readBit x1 q5 = false := by
    simp [hx1, classicalRun_append, readBit_classicalRun_notIfTrue, hc1, hc2, hc3,
      h15.symm, h25.symm, h35.symm, hx5]
  rw [clauseSignatureCodes, classicalRun_append, classicalRun_append, ← hx1]
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
    List.all_nil, hq5, and_true, decide_true, Bool.true_and, Bool.xor_true]
  rw [readBit_classicalRun_threeAndCodes hq4 hq5 h34 h45 x1 hxq4,
    hxc1, hxc2, hxc3, hxq5]
  cases readBit x c1 <;> cases readBit x c2 <;> cases readBit x c3 <;>
    cases p1 <;> cases p2 <;> cases p3 <;> rfl

/-- Full clause gadget for a 3-literal clause `c` using 5 ancillas `base .. base + 4`
(`main.tex:434-442`): (i) copies the 3 input variables to `base, base + 1, base + 2` via CNOTs,
(ii) applies `clauseSignatureCodes` to compute `c.eval x` on wire `base + 4`. -/
def clauseCodes {N : ℕ} (c : ThreeClause N) (base : ℕ) : List GateCode :=
  [(false, base, [c.lit₁.1.1]), (false, base + 1, [c.lit₂.1.1]),
    (false, base + 2, [c.lit₃.1.1])] ++
    clauseSignatureCodes c.lit₁.2 c.lit₂.2 c.lit₃.2
      base (base + 1) (base + 2) (base + 3) (base + 4)

@[simp]
theorem ccnotCount_clauseCodes {N : ℕ} (c : ThreeClause N) (base : ℕ) :
    ccnotCount (clauseCodes c base) = 2 := by
  simp [clauseCodes, ccnotCount_clauseSignatureCodes]

theorem length_clauseCodes_le {N : ℕ} (c : ThreeClause N) (base : ℕ) :
    (clauseCodes c base).length ≤ 9 := by
  have h := length_clauseSignatureCodes_le c.lit₁.2 c.lit₂.2 c.lit₃.2
    base (base + 1) (base + 2) (base + 3) (base + 4)
  simp only [clauseCodes, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem isClassical_notIfTrue {m : ℕ} (p : Bool) (q : ℕ) (hq : q < m) :
    IsClassical m (notIfTrue p q) := by
  cases p with
  | false => intro _ hg; simp [notIfTrue] at hg
  | true => exact isClassical_not hq

private theorem isClassical_clauseCodes {N m : ℕ} (c : ThreeClause N) (base : ℕ)
    (hN : N ≤ base) (hm : base + 5 ≤ m) :
    IsClassical m (clauseCodes c base) := by
  have h1 : c.lit₁.1.1 < m := by have := c.lit₁.1.2; omega
  have h2 : c.lit₂.1.1 < m := by have := c.lit₂.1.2; omega
  have h3 : c.lit₃.1.1 < m := by have := c.lit₃.1.2; omega
  have hne1 : base ≠ c.lit₁.1.1 := by have := c.lit₁.1.2; omega
  have hne2 : base + 1 ≠ c.lit₂.1.1 := by have := c.lit₂.1.2; omega
  have hne3 : base + 2 ≠ c.lit₃.1.1 := by have := c.lit₃.1.2; omega
  rw [clauseCodes, IsClassical.append]
  refine ⟨?_, ?_⟩
  · rw [IsClassical.cons, IsClassical.cons]
    refine ⟨⟨rfl, by simp [WellFormed, hne1, h1]; omega⟩,
      ⟨rfl, by simp [WellFormed, hne2, h2]; omega⟩,
      isClassical_cnot (by omega) h3 hne3⟩
  · simp only [clauseSignatureCodes, IsClassical.append]
    refine ⟨⟨⟨⟨isClassical_notIfTrue _ _ (by omega),
      isClassical_notIfTrue _ _ (by omega)⟩,
      isClassical_notIfTrue _ _ (by omega)⟩, ?_⟩,
      isClassical_not (by omega)⟩
    rw [threeAndCodes, IsClassical.cons]
    exact ⟨⟨rfl, by simp [WellFormed]; omega⟩,
      isClassical_ccnot (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

private theorem clauseCodes_wire_bounds {N : ℕ} (c : ThreeClause N) (base : ℕ) (g : GateCode)
    (hg : g ∈ clauseCodes c base) :
    (base ≤ target g ∧ target g < base + 5) ∧
      (∀ q ∈ controls g, q < N ∨ (base ≤ q ∧ q < base + 5)) := by
  simp only [clauseCodes, clauseSignatureCodes, threeAndCodes, notIfTrue, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl | rfl) | (((h1 | h2) | h3) | (rfl | rfl)) | rfl
  · exact ⟨by simp, fun q hq => by
      simp only [controls_mk, List.mem_singleton] at hq; subst hq; exact Or.inl c.lit₁.1.2⟩
  · exact ⟨by simp, fun q hq => by
      simp only [controls_mk, List.mem_singleton] at hq; subst hq; exact Or.inl c.lit₂.1.2⟩
  · exact ⟨by simp, fun q hq => by
      simp only [controls_mk, List.mem_singleton] at hq; subst hq; exact Or.inl c.lit₃.1.2⟩
  · split_ifs at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
    subst h1; exact ⟨by simp, by simp⟩
  · split_ifs at h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at h2
    subst h2; exact ⟨by simp, by simp⟩
  · split_ifs at h3 <;> simp only [List.mem_singleton, List.not_mem_nil] at h3
    subst h3; exact ⟨by simp, by simp⟩
  · exact ⟨by simp, fun q hq => by
      simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> omega⟩
  · exact ⟨by simp, fun q hq => by
      simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> omega⟩
  · exact ⟨by simp, by simp⟩

private theorem readBit_classicalRun_clauseCodes_out {N m : ℕ} (c : ThreeClause N) (base : ℕ)
    (hN : N ≤ base) (hm : base + 5 ≤ m) (x : Fin m → Bool)
    (hzero : ∀ j < 5, readBit x (base + j) = false) :
    readBit (classicalRun (clauseCodes c base) x) (base + 4) =
      c.eval (fun i : Fin N => readBit x i.1) := by
  have hlt2 : c.lit₂.1.1 < base := lt_of_lt_of_le c.lit₂.1.2 hN
  have hlt3 : c.lit₃.1.1 < base := lt_of_lt_of_le c.lit₃.1.2 hN
  have hz0 : readBit x base = false := by simpa using hzero 0 (by omega)
  have hz1 : readBit x (base + 1) = false := hzero 1 (by omega)
  have hz2 : readBit x (base + 2) = false := hzero 2 (by omega)
  set copies : List GateCode :=
    [(false, base, [c.lit₁.1.1]), (false, base + 1, [c.lit₂.1.1]),
      (false, base + 2, [c.lit₃.1.1])]
  set x1 := classicalRun copies x with hx1
  have h0 : readBit x1 base = readBit x c.lit₁.1.1 := by
    simp [hx1, copies, readBit_classicalStep, hz0, show base < m by omega]
  have h1 : readBit x1 (base + 1) = readBit x c.lit₂.1.1 := by
    simp [hx1, copies, readBit_classicalStep, hz1, show base + 1 < m by omega, hlt2.ne]
  have h2 : readBit x1 (base + 2) = readBit x c.lit₃.1.1 := by
    have hne2 : c.lit₃.1.1 ≠ base + 1 := by omega
    simp [hx1, copies, readBit_classicalStep, hz2, show base + 2 < m by omega, hlt3.ne, hne2]
  have h3 : readBit x1 (base + 3) = false := by
    rw [hx1, readBit_classicalRun_of_forall_ne _ x, hzero 3 (by omega)]
    intro g hg
    simp only [copies, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp
  have h4 : readBit x1 (base + 4) = false := by
    rw [hx1, readBit_classicalRun_of_forall_ne _ x, hzero 4 (by omega)]
    intro g hg
    simp only [copies, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp
  rw [clauseCodes, classicalRun_append, ← hx1,
    readBit_classicalRun_clauseSignatureCodes c.lit₁.2 c.lit₂.2 c.lit₃.2
      base (base + 1) (base + 2) (base + 3) (base + 4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) x1 h3 h4,
    h0, h1, h2, ThreeClause.eval_eq]

/-- Forward circuit computing all `M` clauses of a 3-CNF formula `Φ` on disjoint 5-ancilla blocks
starting at wire `base` (`main.tex:443`). -/
def allClausesCodes {N : ℕ} : ThreeCNF N → ℕ → List GateCode
  | [], _ => []
  | c :: rest, base => clauseCodes c base ++ allClausesCodes rest (base + 5)

/-- `allClausesCodes Φ base` uses exactly `2 * Φ.length` CCNOT gates. -/
theorem ccnotCount_allClausesCodes {N : ℕ} (Φ : ThreeCNF N) (base : ℕ) :
    ccnotCount (allClausesCodes Φ base) = 2 * Φ.length := by
  induction Φ generalizing base with
  | nil => simp [allClausesCodes]
  | cons c rest ih =>
    simp only [allClausesCodes, ccnotCount_append, ccnotCount_clauseCodes, ih, List.length_cons]
    omega

/-- `allClausesCodes Φ base` uses at most `9 * Φ.length` elementary gates. -/
theorem length_allClausesCodes_le {N : ℕ} (Φ : ThreeCNF N) (base : ℕ) :
    (allClausesCodes Φ base).length ≤ 9 * Φ.length := by
  induction Φ generalizing base with
  | nil => simp [allClausesCodes]
  | cons c rest ih =>
    simp only [allClausesCodes, List.length_append, List.length_cons]
    have h1 := length_clauseCodes_le c base
    have h2 := ih (base + 5)
    omega

private theorem isClassical_allClausesCodes {N m : ℕ} (Φ : ThreeCNF N) (base : ℕ)
    (hN : N ≤ base) (hm : base + 5 * Φ.length ≤ m) :
    IsClassical m (allClausesCodes Φ base) := by
  induction Φ generalizing base with
  | nil => intro _ hg; simp [allClausesCodes] at hg
  | cons c rest ih =>
    simp only [allClausesCodes, List.length_cons] at hm ⊢
    exact IsClassical.append.mpr ⟨isClassical_clauseCodes c base hN (by omega),
      ih (base + 5) (by omega) (by omega)⟩

private theorem allClausesCodes_wire_bounds {N : ℕ} (Φ : ThreeCNF N) (base : ℕ) (g : GateCode)
    (hg : g ∈ allClausesCodes Φ base) :
    (base ≤ target g ∧ target g < base + 5 * Φ.length) ∧
      (∀ q ∈ controls g, q < N ∨ (base ≤ q ∧ q < base + 5 * Φ.length)) := by
  induction Φ generalizing base with
  | nil => simp [allClausesCodes] at hg
  | cons c rest ih =>
    simp only [allClausesCodes, List.mem_append, List.length_cons] at hg ⊢
    rcases hg with hc | hr
    · obtain ⟨⟨ht1, ht2⟩, hctrl⟩ := clauseCodes_wire_bounds c base g hc
      refine ⟨⟨ht1, by omega⟩, fun q hq => ?_⟩
      rcases hctrl q hq with hlt | ⟨h1, h2⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨h1, by omega⟩
    · obtain ⟨⟨ht1, ht2⟩, hctrl⟩ := ih (base + 5) hr
      refine ⟨⟨by omega, by omega⟩, fun q hq => ?_⟩
      rcases hctrl q hq with hlt | ⟨h1, h2⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨by omega, by omega⟩

/-- The clause-output wire indices `base + 4, base + 9, ..., base + 5(M - 1) + 4`
(qubit 5 of each clause block, `main.tex:443`). -/
def clauseOutWires (base M : ℕ) : List ℕ :=
  (List.range M).map fun j => base + 5 * j + 4

private theorem readBit_classicalRun_allClausesCodes {N m : ℕ} (Φ : ThreeCNF N) (base : ℕ)
    (hN : N ≤ base) (hm : base + 5 * Φ.length ≤ m) (x : Fin m → Bool)
    (hzero : ∀ j < 5 * Φ.length, readBit x (base + j) = false) :
    (clauseOutWires base Φ.length).all (readBit (classicalRun (allClausesCodes Φ base) x)) =
      ThreeCNF.eval Φ (fun i : Fin N => readBit x i.1) := by
  induction Φ generalizing base x with
  | nil =>
    simp [clauseOutWires, allClausesCodes]
  | cons c rest ih =>
    set x1 := classicalRun (clauseCodes c base) x with hx1
    have hrest_pres_out :
        readBit (classicalRun (allClausesCodes rest (base + 5)) x1) (base + 4) =
          readBit x1 (base + 4) := by
      refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) x1
      have hb := (allClausesCodes_wire_bounds rest (base + 5) g hg).1
      omega
    have hdata_eq : (fun i : Fin N => readBit x1 i.1) = (fun i : Fin N => readBit x i.1) := by
      funext i
      rw [hx1]
      refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) x
      have hb := (clauseCodes_wire_bounds c base g hg).1
      have hi := i.2
      omega
    have hzero_rest : ∀ j < 5 * rest.length, readBit x1 (base + 5 + j) = false := by
      intro j hj
      rw [hx1, readBit_classicalRun_of_forall_ne (fun g hg => ?_) x]
      · have := hzero (5 + j) (by simp only [List.length_cons]; omega)
        simpa [Nat.add_assoc] using this
      · have hb := (clauseCodes_wire_bounds c base g hg).1
        omega
    have hwires : clauseOutWires base (c :: rest).length =
        (base + 4) :: clauseOutWires (base + 5) rest.length := by
      simp only [clauseOutWires, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      dsimp
      omega
    rw [hwires, List.all_cons, allClausesCodes, classicalRun_append, ← hx1, hrest_pres_out,
      hx1, readBit_classicalRun_clauseCodes_out c base hN (by simp at hm; omega) x
        (fun j hj => hzero j (by simp; omega)),
      ← hx1, ih (base + 5) (by omega) (by simp at hm; omega) x1 hzero_rest, hdata_eq,
      ThreeCNF.eval_cons]

/-! ### Mirrored CCNOT Conjunction Ladder (Figure 5, `main.tex:443-461`) -/

/-- Forward half of the `M`-bit CCNOT conjunction ladder (Figure 5), returning
`(forwardGates, finalLeftWire, finalRightWire)`. -/
def conjunctionChainForward : ℕ → ℕ → List ℕ → ℕ → List GateCode × ℕ × ℕ
  | a, b, [], _ => ([], a, b)
  | a, b, c :: rest, anc =>
    let res := conjunctionChainForward anc c rest (anc + 1)
    ((false, anc, [a, b]) :: res.1, res.2.1, res.2.2)

/-- Complete mirrored `M`-bit conjunction circuit on output wires `outs`, using
`outs.length - 2` intermediate ancillas starting at `ancBase` and XORing the conjunction into
`outWire` while restoring every ladder ancilla to `|0⟩` (Figure 5, `main.tex:443-461`). -/
def conjunctionLadderCodes (outs : List ℕ) (ancBase outWire : ℕ) : List GateCode :=
  match outs with
  | [] => [(false, outWire, [])]
  | [o₀] => [(false, outWire, [o₀])]
  | o₀ :: o₁ :: rest =>
    let res := conjunctionChainForward o₀ o₁ rest ancBase
    res.1 ++ [(false, outWire, [res.2.1, res.2.2])] ++ res.1.reverse

private theorem conjunctionChainForward_counts (a b : ℕ) (rest : List ℕ) (anc : ℕ) :
    (conjunctionChainForward a b rest anc).1.length = rest.length ∧
      ccnotCount (conjunctionChainForward a b rest anc).1 = rest.length := by
  induction rest generalizing a b anc with
  | nil => simp [conjunctionChainForward]
  | cons c rest ih =>
    simp only [conjunctionChainForward, List.length_cons, ccnotCount_cons]
    have h := ih anc c (anc + 1)
    simp [h.1, h.2]
    omega

/-- Exact CCNOT count for the `M`-bit conjunction ladder: `0` for `M ≤ 1`, and `2 * M - 3`
for `M ≥ 2` (in particular, `≤ 2 * M`, `main.tex:458`). -/
theorem ccnotCount_conjunctionLadderCodes_le (outs : List ℕ) (ancBase outWire : ℕ) :
    ccnotCount (conjunctionLadderCodes outs ancBase outWire) ≤ 2 * outs.length := by
  cases outs with
  | nil => simp [conjunctionLadderCodes]
  | cons o₀ tail =>
    cases tail with
    | nil => simp [conjunctionLadderCodes]
    | cons o₁ rest =>
      simp only [conjunctionLadderCodes, ccnotCount_append, ccnotCount_reverse,
        ccnotCount_cons, ccnotCount_nil, List.length_cons]
      have hc := (conjunctionChainForward_counts o₀ o₁ rest ancBase).2
      simp [hc]
      omega

/-- Total gate count for the `M`-bit conjunction ladder is at most `2 * M + 1`. -/
theorem length_conjunctionLadderCodes_le (outs : List ℕ) (ancBase outWire : ℕ) :
    (conjunctionLadderCodes outs ancBase outWire).length ≤ 2 * outs.length + 1 := by
  cases outs with
  | nil => simp [conjunctionLadderCodes]
  | cons o₀ tail =>
    cases tail with
    | nil => simp [conjunctionLadderCodes]
    | cons o₁ rest =>
      simp only [conjunctionLadderCodes, List.length_append, List.length_reverse,
        List.length_cons, List.length_nil]
      have hl := (conjunctionChainForward_counts o₀ o₁ rest ancBase).1
      omega

private theorem conjunctionChainForward_props {m : ℕ} (a b : ℕ) (rest : List ℕ) (anc : ℕ)
    (ha : a < anc) (hb : b < anc) (hab : a ≠ b)
    (hrest : ∀ o ∈ rest, o < anc) (hm : anc + rest.length ≤ m) :
    let res := conjunctionChainForward a b rest anc
    IsClassical m res.1 ∧
      res.2.1 < anc + rest.length ∧ res.2.2 < anc + rest.length ∧ res.2.1 ≠ res.2.2 ∧
      (∀ g ∈ res.1, (anc ≤ target g ∧ target g < anc + rest.length) ∧
        ∀ q ∈ controls g, q < anc + rest.length) ∧
      (∀ x : Fin m → Bool, (∀ j < rest.length, readBit x (anc + j) = false) →
        (readBit (classicalRun res.1 x) res.2.1 && readBit (classicalRun res.1 x) res.2.2) =
          (readBit x a && readBit x b && rest.all (readBit x))) := by
  induction rest generalizing a b anc with
  | nil =>
    refine ⟨fun _ hg => by simp [conjunctionChainForward] at hg,
      by simp [conjunctionChainForward]; omega,
      by simp [conjunctionChainForward]; omega,
      by simpa [conjunctionChainForward] using hab,
      fun _ hg => by simp [conjunctionChainForward] at hg,
      fun x _ => by simp [conjunctionChainForward]⟩
  | cons c rest ih =>
    have hc : c < anc := hrest c (List.mem_cons_self ..)
    have hrest' : ∀ o ∈ rest, o < anc + 1 := fun o ho =>
      Nat.lt_succ_of_lt (hrest o (List.mem_cons_of_mem _ ho))
    have hrec := ih anc c (anc + 1) (by omega) (by omega) (by omega) hrest'
      (by simp only [List.length_cons] at hm; omega)
    dsimp only at hrec
    rcases hrec with ⟨hcl, hf1, hf2, hne, hbounds, heval⟩
    have hstep_cl : IsClassical m [(false, anc, [a, b])] :=
      isClassical_ccnot (by simp at hm; omega) (by simp at hm; omega) (by simp at hm; omega)
        (by omega) (by omega) hab
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [conjunctionChainForward]
      exact IsClassical.cons.mpr ⟨(IsClassical.cons.mp hstep_cl).1, hcl⟩
    · simp only [conjunctionChainForward, List.length_cons]; omega
    · simp only [conjunctionChainForward, List.length_cons]; omega
    · simpa [conjunctionChainForward] using hne
    · intro g hg
      simp only [conjunctionChainForward, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨⟨le_rfl, by simp⟩, fun q hq => by
          simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> (simp only [List.length_cons]; omega)⟩
      · obtain ⟨⟨ht1, ht2⟩, hq⟩ := hbounds g hg
        exact ⟨⟨by omega, by simp; omega⟩, fun q hqc => by have := hq q hqc; simp; omega⟩
    · intro x hzero
      simp only [conjunctionChainForward, classicalRun_cons]
      set x1 := classicalStep (false, anc, [a, b]) x with hx1
      have hzero' : ∀ j < rest.length, readBit x1 (anc + 1 + j) = false := by
        intro j hj
        rw [hx1, readBit_classicalStep]
        have hne_anc : anc + 1 + j ≠ anc := by omega
        have hz := hzero (1 + j) (by simp; omega)
        simpa [hne_anc, Nat.add_assoc] using hz
      rw [heval x1 hzero']
      have hx1_anc : readBit x1 anc = (readBit x a && readBit x b) := by
        have hz0 : readBit x anc = false := by simpa using hzero 0 (by simp)
        simp [hx1, readBit_classicalStep, hz0, show anc < m by simp at hm; omega]
      have hx1_c : readBit x1 c = readBit x c := by
        simp [hx1, readBit_classicalStep, hc.ne]
      have hx1_rest : rest.all (readBit x1) = rest.all (readBit x) := by
        refine list_all_congr fun o ho => ?_
        have ho_lt : o < anc := hrest o (List.mem_cons_of_mem _ ho)
        simp [hx1, readBit_classicalStep, ho_lt.ne]
      rw [hx1_anc, hx1_c, hx1_rest, List.all_cons, Bool.and_assoc]

/-- Exact correctness of the mirrored `M`-bit conjunction ladder (Figure 5): leaves all input
wires and all `M - 2` ladder ancillas unchanged (restored to `|0⟩`) and XORs
`outs.all (readBit x)` into `outWire`. -/
theorem classicalRun_conjunctionLadderCodes {m : ℕ} (outs : List ℕ) (ancBase outWire : ℕ)
    (hnd : outs.Nodup) (houts : ∀ o ∈ outs, o < ancBase)
    (hanc : ancBase + (outs.length - 2) ≤ outWire) (hout : outWire < m)
    (x : Fin m → Bool) (hzero : ∀ j < outs.length - 2, readBit x (ancBase + j) = false) :
    IsClassical m (conjunctionLadderCodes outs ancBase outWire) ∧
      classicalRun (conjunctionLadderCodes outs ancBase outWire) x =
        Function.update x ⟨outWire, hout⟩ (readBit x outWire ^^ outs.all (readBit x)) := by
  cases outs with
  | nil =>
    refine ⟨isClassical_not hout, ?_⟩
    apply funext_readBit
    intro q
    simp only [conjunctionLadderCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk, List.all_nil, hout, and_true, Bool.and_true]
    by_cases hqo : q = outWire
    · subst hqo; simp [readBit_of_lt (Function.update x ⟨q, hout⟩ _) hout]
    · by_cases hqm : q < m
      · rw [readBit_of_lt (Function.update x ⟨outWire, hout⟩ _) hqm,
          Function.update_of_ne (Fin.ne_of_val_ne hqo), ← readBit_of_lt x hqm]
        simp [hqo]
      · rw [readBit_of_le _ (Nat.le_of_not_lt hqm), readBit_of_le _ (Nat.le_of_not_lt hqm)]
        simp [hqo]
  | cons o₀ tail =>
    cases tail with
    | nil =>
      have ho₀ : o₀ < ancBase := houts o₀ (List.mem_cons_self ..)
      refine ⟨isClassical_cnot hout (by omega) (by omega), ?_⟩
      apply funext_readBit
      intro q
      simp only [conjunctionLadderCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
        target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hout, and_true]
      by_cases hqo : q = outWire
      · subst hqo; simp [readBit_of_lt (Function.update x ⟨q, hout⟩ _) hout]
      · by_cases hqm : q < m
        · rw [readBit_of_lt (Function.update x ⟨outWire, hout⟩ _) hqm,
            Function.update_of_ne (Fin.ne_of_val_ne hqo), ← readBit_of_lt x hqm]
          simp [hqo]
        · rw [readBit_of_le _ (Nat.le_of_not_lt hqm), readBit_of_le _ (Nat.le_of_not_lt hqm)]
          simp [hqo]
    | cons o₁ rest =>
      have ho₀ : o₀ < ancBase := houts o₀ (List.mem_cons_self ..)
      have ho₁ : o₁ < ancBase := houts o₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hne01 : o₀ ≠ o₁ := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
      have hrest : ∀ o ∈ rest, o < ancBase := fun o ho =>
        houts o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho))
      have hlen_sub : (o₀ :: o₁ :: rest).length - 2 = rest.length := by simp
      rw [hlen_sub] at hanc hzero
      have hprops := conjunctionChainForward_props (m := m) o₀ o₁ rest ancBase
        ho₀ ho₁ hne01 hrest (by omega)
      dsimp only at hprops
      rcases hprops with ⟨hfwd_cl, hf1, hf2, hne_f, hbounds, heval⟩
      set res := conjunctionChainForward o₀ o₁ rest ancBase with hres
      have hmid_cl : IsClassical m [(false, outWire, [res.2.1, res.2.2])] :=
        isClassical_ccnot hout (by omega) (by omega) (by omega) (by omega) hne_f
      have hdisj : ∀ g ∈ res.1, target g ≠ outWire ∧ outWire ∉ controls g := by
        intro g hg
        obtain ⟨⟨_, ht2⟩, hq⟩ := hbounds g hg
        exact ⟨by omega, fun hmem => by have := hq outWire hmem; omega⟩
      have hmid :
          classicalRun [(false, outWire, [res.2.1, res.2.2])] (classicalRun res.1 x) =
            Function.update (classicalRun res.1 x) ⟨outWire, hout⟩
              (readBit (classicalRun res.1 x) outWire ^^
                (o₀ :: o₁ :: rest).all (readBit x)) := by
        rw [classicalRun_single_ccnot hout, heval x hzero]
        simp [List.all_cons, Bool.and_assoc]
      refine ⟨?_, ?_⟩
      · rw [conjunctionLadderCodes]
        exact IsClassical.append.mpr
          ⟨IsClassical.append.mpr ⟨hfwd_cl, hmid_cl⟩, isClassical_reverse hfwd_cl⟩
      · simpa only [conjunctionLadderCodes, ← hres] using
          classicalRun_uncompute_sandwich hout hfwd_cl hdisj x
            ((o₀ :: o₁ :: rest).all (readBit x)) hmid

/-! ### Complete Modular 3-CNF Oracle (`main.tex:423-447`) -/

/-- Number of ancilla qubits required by the modular 3-CNF oracle for `M` clauses:
`5 * M` clause ancillas plus `M - 2` conjunction-ladder ancillas (`≤ 6 * M`, `main.tex:447`). -/
def threeCNFOracleAncillas (M : ℕ) : ℕ :=
  5 * M + (M - 2)

/-- The modular 3-CNF oracle uses at most `6 * M` ancilla qubits (`O(M)`, `main.tex:447`). -/
theorem threeCNFOracleAncillas_le (M : ℕ) : threeCNFOracleAncillas M ≤ 6 * M := by
  unfold threeCNFOracleAncillas
  omega

/-- Complete modular reversible circuit implementing a 3-CNF formula `Φ` on `N` data qubits,
`threeCNFOracleAncillas Φ.length` clean ancilla qubits, and 1 output qubit (`main.tex:423-447`). -/
def threeCNFOracleCodes {N : ℕ} (Φ : ThreeCNF N) : List GateCode :=
  let M := Φ.length
  let W := allClausesCodes Φ N
  let L := conjunctionLadderCodes (clauseOutWires N M) (N + 5 * M) (N + threeCNFOracleAncillas M)
  W ++ L ++ W.reverse

/-- **Exact modular 3-CNF oracle correctness**: `threeCNFOracleCodes Φ` satisfies Eq. `oracle`
(`main.tex:328`), computing `U |x⟩|0⟩^{⊗ r}|y⟩ = |x⟩|0⟩^{⊗ r}|y ⊕ Φ(x)⟩` on
`Cslib.Quantum.Qubits (N + r + 1)` while restoring every ancilla qubit to `|0⟩`. -/
theorem implementsOracle_threeCNFOracleCodes {N : ℕ} (Φ : ThreeCNF N) :
    ImplementsOracle N (threeCNFOracleAncillas Φ.length) (ThreeCNF.eval Φ)
      (threeCNFOracleCodes Φ) := by
  set M := Φ.length with hM
  set r := threeCNFOracleAncillas M with hr
  set out := N + r with hout_def
  set W := allClausesCodes Φ N with hW_def
  set L := conjunctionLadderCodes (clauseOutWires N M) (N + 5 * M) out with hL_def
  have hout_lt : out < N + r + 1 := by omega
  have hW_cl : IsClassical (N + r + 1) W :=
    isClassical_allClausesCodes Φ N le_rfl (by unfold r threeCNFOracleAncillas; omega)
  have hW_disj : ∀ g ∈ W, target g ≠ out ∧ out ∉ controls g := by
    intro g hg
    obtain ⟨⟨_, ht2⟩, hq⟩ := allClausesCodes_wire_bounds Φ N g hg
    have hlt : N + 5 * M ≤ out := by unfold out r threeCNFOracleAncillas; omega
    refine ⟨by omega, fun hmem => ?_⟩
    rcases hq out hmem with h1 | ⟨_, h2⟩ <;> omega
  have hnd_outs : (clauseOutWires N M).Nodup := by
    unfold clauseOutWires
    exact List.Nodup.map (fun a b hab => by omega) List.nodup_range
  have houts_lt : ∀ o ∈ clauseOutWires N M, o < N + 5 * M := by
    intro o ho
    rcases List.mem_map.mp ho with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    omega
  have houts_len : (clauseOutWires N M).length = M := by
    simp [clauseOutWires]
  have hanc_le : N + 5 * M + ((clauseOutWires N M).length - 2) ≤ out := by
    rw [houts_len]
    unfold out r threeCNFOracleAncillas
    omega
  have hL_cl : IsClassical (N + r + 1) L :=
    (classicalRun_conjunctionLadderCodes (clauseOutWires N M) (N + 5 * M) out hnd_outs
      houts_lt hanc_le hout_lt (packOracleState N r 0 0 false) (fun j hj => by
        rw [readBit_packOracleState_anc N r 0 0 false (by omega)
          (by rw [houts_len] at hj; unfold r threeCNFOracleAncillas; omega)]
        rfl)).1
  refine implementsOracle_of_classicalRun ?_ (fun x y => ?_)
  · rw [threeCNFOracleCodes]
    exact IsClassical.append.mpr
      ⟨IsClassical.append.mpr ⟨hW_cl, hL_cl⟩, isClassical_reverse hW_cl⟩
  · set st := packOracleState N r x 0 y with hst
    have hzero_W : ∀ j < 5 * M, readBit st (N + j) = false := by
      intro j hj
      rw [hst, readBit_packOracleState_anc N r x 0 y (by omega)
        (by unfold r threeCNFOracleAncillas; omega)]
      rfl
    have hzero_L : ∀ j < (clauseOutWires N M).length - 2,
        readBit (classicalRun W st) (N + 5 * M + j) = false := by
      intro j hj
      rw [readBit_classicalRun_of_forall_ne (fun g hg => ?_) st, hst,
        readBit_packOracleState_anc N r x 0 y (by omega)
          (by rw [houts_len] at hj; unfold r threeCNFOracleAncillas; omega)]
      · rfl
      · have hb := (allClausesCodes_wire_bounds Φ N g hg).1
        omega
    have hL_run := (classicalRun_conjunctionLadderCodes (clauseOutWires N M) (N + 5 * M) out
      hnd_outs houts_lt hanc_le hout_lt (classicalRun W st) hzero_L).2
    have heval_W : (clauseOutWires N M).all (readBit (classicalRun W st)) =
        ThreeCNF.eval Φ x := by
      have h := readBit_classicalRun_allClausesCodes Φ N le_rfl
        (by unfold r threeCNFOracleAncillas; omega) st hzero_W
      have hdata : (fun i : Fin N => readBit st i.1) = x :=
        funext fun i => readBit_packOracleState_data N r x 0 y i.2
      rwa [hdata] at h
    rw [heval_W] at hL_run
    have hsand := classicalRun_uncompute_sandwich hout_lt hW_cl hW_disj st (ThreeCNF.eval Φ x)
      hL_run
    rw [threeCNFOracleCodes]
    change classicalRun (W ++ L ++ W.reverse) st = packOracleState N r x 0 (y ^^ ThreeCNF.eval Φ x)
    rw [hsand, eq_packOracleState_iff]
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · have hne : (⟨i.1, by omega⟩ : Fin (N + r + 1)) ≠ ⟨out, hout_lt⟩ :=
        Fin.ne_of_val_ne (by dsimp [out]; omega)
      rw [readBit_of_lt (Function.update st ⟨out, hout_lt⟩ _) (by omega),
        Function.update_of_ne hne, ← readBit_of_lt st (by omega), hst,
        readBit_packOracleState_data N r x 0 y i.2]
    · have hne : (⟨N + j.1, by omega⟩ : Fin (N + r + 1)) ≠ ⟨out, hout_lt⟩ :=
        Fin.ne_of_val_ne (by dsimp [out]; omega)
      rw [readBit_of_lt (Function.update st ⟨out, hout_lt⟩ _) (by omega),
        Function.update_of_ne hne, ← readBit_of_lt st (by omega), hst]
      have := readBit_packOracleState_anc N r x 0 y (i := N + j.1) (by omega) (by omega)
      simp [this]
    · change readBit (Function.update st ⟨out, hout_lt⟩ _) out = (y ^^ ThreeCNF.eval Φ x)
      rw [readBit_of_lt (Function.update st ⟨out, hout_lt⟩ _) hout_lt, Function.update_self, hst]
      exact congrArg (· ^^ ThreeCNF.eval Φ x) (readBit_packOracleState_out N r x 0 y)

/-- Resource bounds for `threeCNFOracleCodes Φ`: `≤ 6 M` ancillas, `≤ 6 M` CCNOT gates, and
`≤ 20 M + 1` total elementary gates (`O(M)`, `main.tex:447`). -/
theorem threeCNFOracle_resources {N : ℕ} (Φ : ThreeCNF N) :
    threeCNFOracleAncillas Φ.length ≤ 6 * Φ.length ∧
      ccnotCount (threeCNFOracleCodes Φ) ≤ 6 * Φ.length ∧
      (threeCNFOracleCodes Φ).length ≤ 20 * Φ.length + 1 := by
  have hlen : (clauseOutWires N Φ.length).length = Φ.length := by
    simp [clauseOutWires]
  refine ⟨threeCNFOracleAncillas_le Φ.length, ?_, ?_⟩
  · simp only [threeCNFOracleCodes, ccnotCount_append, ccnotCount_reverse,
      ccnotCount_allClausesCodes]
    have hL := ccnotCount_conjunctionLadderCodes_le (clauseOutWires N Φ.length)
      (N + 5 * Φ.length) (N + threeCNFOracleAncillas Φ.length)
    rw [hlen] at hL
    omega
  · simp only [threeCNFOracleCodes, List.length_append, List.length_reverse]
    have hW := length_allClausesCodes_le Φ N
    have hL := length_conjunctionLadderCodes_le (clauseOutWires N Φ.length)
      (N + 5 * Φ.length) (N + threeCNFOracleAncillas Φ.length)
    rw [hlen] at hL
    omega

/-! ### Complete `n`-Qubit Filtered Oracle (`main.tex:326-335, 447-451, 465`) -/

/-- Pure CNOT circuit computing the canonical prefix-XOR chain `xorChainAux` onto clean ancillas
`off .. off + tail.length - 1` (0 CCNOT gates). -/
def xorChainCNOTs {n : ℕ} : ℕ → List (Fin n) → ℕ → List GateCode
  | _, [], _ => []
  | prev, j :: tail, off =>
    [(false, off, [prev]), (false, off, [j.1])] ++ xorChainCNOTs off tail (off + 1)

/-- Pure CNOT circuit computing `rowCanonicalAux` for a single hash row `(js, bi)` onto clean
ancillas starting at `off`. -/
def rowAuxCNOTs {n : ℕ} (js : List (Fin n)) (off : ℕ) : List GateCode :=
  match js with
  | [] => []
  | [_] => []
  | j₁ :: j₂ :: rest => xorChainCNOTs j₁.1 (j₂ :: rest) off

/-- Pure CNOT circuit computing `rowsCanonicalAux` for all hash rows onto clean ancillas
starting at `off`. -/
def rowsAuxCNOTs {n : ℕ} : List (BitString n × Bool) → ℕ → List GateCode
  | [], _ => []
  | (row, bi) :: rest, off =>
    rowAuxCNOTs (rowSupport row) off ++
      rowsAuxCNOTs rest (off + chainAuxCount (rowSupport row) bi)

/-- Pure CNOT circuit computing `canonicalAux seed x` onto ancillas
`auxBase .. auxBase + hashAuxCount seed - 1`. -/
def auxComputeCodes {k n : ℕ} (seed : HashSeed k n) (auxBase : ℕ) : List GateCode :=
  rowsAuxCNOTs (hashRowsList seed) auxBase

private theorem xorChainCNOTs_counts {n : ℕ} (prev : ℕ) (tail : List (Fin n)) (off : ℕ) :
    ccnotCount (xorChainCNOTs prev tail off) = 0 ∧
      (xorChainCNOTs prev tail off).length = 2 * tail.length := by
  induction tail generalizing prev off with
  | nil => simp [xorChainCNOTs]
  | cons j tail ih =>
    simp only [xorChainCNOTs, ccnotCount_append, List.length_append, List.length_cons,
      List.length_nil]
    have h := ih off (off + 1)
    have h0 : ccnotCount [(false, off, [prev]), (false, off, [j.1])] = 0 := by simp
    omega

private theorem rowsAuxCNOTs_counts {n : ℕ} (rows : List (BitString n × Bool)) (off : ℕ) :
    ccnotCount (rowsAuxCNOTs rows off) = 0 ∧
      (rowsAuxCNOTs rows off).length ≤ 2 * rowsAuxCount rows := by
  induction rows generalizing off with
  | nil => simp [rowsAuxCNOTs]
  | cons p rest ih =>
    rcases p with ⟨row, bi⟩
    simp only [rowsAuxCNOTs, rowsAuxCount_cons, ccnotCount_append, List.length_append]
    cases hsup : rowSupport row with
    | nil =>
      have hrest := ih (off + chainAuxCount ([] : List (Fin n)) bi)
      simp only [rowAuxCNOTs, ccnotCount_nil, List.length_nil]
      omega
    | cons j₁ tail =>
      cases tail with
      | nil =>
        have hrest := ih (off + chainAuxCount [j₁] bi)
        simp only [rowAuxCNOTs, ccnotCount_nil, List.length_nil]
        omega
      | cons j₂ tail' =>
        have hrest := ih (off + chainAuxCount (j₁ :: j₂ :: tail') bi)
        simp only [rowAuxCNOTs, chainAuxCount_cons_cons] at hrest ⊢
        have hch := xorChainCNOTs_counts j₁.1 (j₂ :: tail') off
        simp only [List.length_cons] at hch
        omega

private theorem xorChainCNOTs_props {n m : ℕ} (prev : ℕ) (tail : List (Fin n)) (off : ℕ)
    (hprev : prev < off) (hn : n ≤ off) (hm : off + tail.length ≤ m) :
    IsClassical m (xorChainCNOTs prev tail off) ∧
      (∀ g ∈ xorChainCNOTs prev tail off,
        (off ≤ target g ∧ target g < off + tail.length) ∧
        ∀ q ∈ controls g, q < off + tail.length) ∧
      (∀ (x : Fin m → Bool), (∀ r < tail.length, readBit x (off + r) = false) →
        ∀ (r : ℕ) (hr : r < tail.length),
          readBit (classicalRun (xorChainCNOTs prev tail off) x) (off + r) =
            (xorChainAux (readBit x prev) tail
              (fun i : Fin n => readBit x i.1))[r]'(by simp [hr])) := by
  induction tail generalizing prev off with
  | nil =>
    exact ⟨fun _ hg => by simp [xorChainCNOTs] at hg,
      fun _ hg => by simp [xorChainCNOTs] at hg,
      fun _ _ _ hr => (Nat.not_lt_zero _ hr).elim⟩
  | cons j tail ih =>
    simp only [List.length_cons] at hm
    have hj : j.1 < off := lt_of_lt_of_le j.2 hn
    have hrec := ih off (off + 1) (by omega) (by omega) (by omega)
    rcases hrec with ⟨hcl, hbounds, heval⟩
    have hstep_cl : IsClassical m [(false, off, [prev]), (false, off, [j.1])] := by
      rw [IsClassical.cons]
      exact ⟨⟨rfl, by simp [WellFormed]; omega⟩,
        isClassical_cnot (by omega) (by omega) (by omega)⟩
    refine ⟨?_, ?_, ?_⟩
    · exact IsClassical.append.mpr ⟨hstep_cl, hcl⟩
    · intro g hg
      simp only [xorChainCNOTs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | rfl) | hg
      · exact ⟨⟨le_rfl, by simp⟩, fun q hq => by
          simp only [controls_mk, List.mem_singleton] at hq
          subst hq; simp only [List.length_cons]; omega⟩
      · exact ⟨⟨le_rfl, by simp⟩, fun q hq => by
          simp only [controls_mk, List.mem_singleton] at hq
          subst hq; simp only [List.length_cons]; omega⟩
      · obtain ⟨⟨ht1, ht2⟩, hq⟩ := hbounds g hg
        exact ⟨⟨by omega, by simp; omega⟩, fun q hqc => by have := hq q hqc; simp; omega⟩
    · intro x hzero r hr
      rw [xorChainCNOTs, classicalRun_append]
      set x1 := classicalRun [(false, off, [prev]), (false, off, [j.1])] x with hx1
      have hx1_off : readBit x1 off = (readBit x prev ^^ readBit x j.1) := by
        have hz0 : readBit x off = false := by simpa using hzero 0 (by simp)
        simp [hx1, readBit_classicalStep, hz0, show off < m by omega, hj.ne]
      have hx1_lt : ∀ q < off, readBit x1 q = readBit x q := by
        intro q hq
        rw [hx1, readBit_classicalRun_of_forall_ne _ x]
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> (simp; omega)
      have hzero' : ∀ r' < tail.length, readBit x1 (off + 1 + r') = false := by
        intro r' hr'
        rw [hx1, readBit_classicalRun_of_forall_ne _ x]
        · have := hzero (1 + r') (by simp; omega)
          simpa [Nat.add_assoc] using this
        · intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> (simp; omega)
      cases r with
      | zero =>
        rw [readBit_classicalRun_of_forall_ne (fun g hg => by
          have := (hbounds g hg).1; omega) x1]
        simpa [xorChainAux_cons] using hx1_off
      | succ r' =>
        have hr' : r' < tail.length := Nat.lt_of_succ_lt_succ hr
        have hstep := heval x1 hzero' r' hr'
        have hdata : (fun i : Fin n => readBit x1 i.1) = (fun i : Fin n => readBit x i.1) :=
          funext fun i => hx1_lt i.1 (lt_of_lt_of_le i.2 hn)
        rw [show off + (r' + 1) = off + 1 + r' by omega, hstep, hx1_off, hdata]
        simp [xorChainAux_cons]

private theorem rowAuxCNOTs_props {n m : ℕ} (js : List (Fin n)) (bi : Bool) (off : ℕ)
    (hn : n ≤ off) (hm : off + chainAuxCount js bi ≤ m) :
    IsClassical m (rowAuxCNOTs js off) ∧
      (∀ g ∈ rowAuxCNOTs js off,
        (off ≤ target g ∧ target g < off + chainAuxCount js bi) ∧
        ∀ q ∈ controls g, q < off + chainAuxCount js bi) ∧
      (∀ (x : Fin m → Bool), (∀ r < chainAuxCount js bi, readBit x (off + r) = false) →
        ∀ (r : ℕ) (hr : r < chainAuxCount js bi),
          readBit (classicalRun (rowAuxCNOTs js off) x) (off + r) =
            (rowCanonicalAux js bi (fun i : Fin n => readBit x i.1))[r]'(by simp [hr])) := by
  cases js with
  | nil =>
    cases bi
    · refine ⟨fun _ hg => by simp [rowAuxCNOTs] at hg,
        fun _ hg => by simp [rowAuxCNOTs] at hg,
        fun _ _ _ hr => by simp at hr⟩
    · refine ⟨fun _ hg => by simp [rowAuxCNOTs] at hg,
        fun _ hg => by simp [rowAuxCNOTs] at hg, fun x hz r hr => ?_⟩
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0
      simpa [rowAuxCNOTs, rowCanonicalAux_nil_true] using hz 0 hr
  | cons j₁ tail =>
    cases tail with
    | nil =>
      refine ⟨fun _ hg => by simp [rowAuxCNOTs] at hg,
        fun _ hg => by simp [rowAuxCNOTs] at hg,
        fun _ _ _ hr => by simp at hr⟩
    | cons j₂ tail' =>
      simp only [chainAuxCount_cons_cons] at hm ⊢
      have hch := xorChainCNOTs_props (m := m) j₁.1 (j₂ :: tail') off
        (lt_of_lt_of_le j₁.2 hn) hn hm
      rcases hch with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun x hz r hr => ?_⟩
      simpa [rowAuxCNOTs, rowCanonicalAux_cons_cons] using h3 x hz r hr

private theorem rowsAuxCNOTs_props {n m : ℕ} (rows : List (BitString n × Bool)) (off : ℕ)
    (hn : n ≤ off) (hm : off + rowsAuxCount rows ≤ m) :
    IsClassical m (rowsAuxCNOTs rows off) ∧
      (∀ g ∈ rowsAuxCNOTs rows off,
        (off ≤ target g ∧ target g < off + rowsAuxCount rows) ∧
        ∀ q ∈ controls g, q < off + rowsAuxCount rows) ∧
      (∀ (x : Fin m → Bool), (∀ r < rowsAuxCount rows, readBit x (off + r) = false) →
        ∀ (r : ℕ) (hr : r < rowsAuxCount rows),
          readBit (classicalRun (rowsAuxCNOTs rows off) x) (off + r) =
            (rowsCanonicalAux rows (fun i : Fin n => readBit x i.1))[r]'(by simp [hr])) := by
  induction rows generalizing off with
  | nil =>
    exact ⟨fun _ hg => by simp [rowsAuxCNOTs] at hg,
      fun _ hg => by simp [rowsAuxCNOTs] at hg,
      fun _ _ _ hr => by simp at hr⟩
  | cons p rest ih =>
    rcases p with ⟨row, bi⟩
    set c := chainAuxCount (rowSupport row) bi with hc_def
    have hrec := ih (off + c) (by omega) (by simp only [rowsAuxCount_cons, ← hc_def] at hm; omega)
    rcases hrec with ⟨hcl_r, hbd_r, hev_r⟩
    have hrow := rowAuxCNOTs_props (m := m) (rowSupport row) bi off hn
      (by simp only [rowsAuxCount_cons] at hm; omega)
    rcases hrow with ⟨hcl_1, hbd_1, hev_1⟩
    refine ⟨IsClassical.append.mpr ⟨hcl_1, hcl_r⟩, ?_, ?_⟩
    · intro g hg
      simp only [rowsAuxCNOTs, List.mem_append] at hg
      rcases hg with h1 | h2
      · obtain ⟨⟨ht1, ht2⟩, hq⟩ := hbd_1 g h1
        exact ⟨⟨ht1, by simp only [rowsAuxCount_cons]; omega⟩,
          fun q hqc => by have := hq q hqc; simp only [rowsAuxCount_cons]; omega⟩
      · obtain ⟨⟨ht1, ht2⟩, hq⟩ := hbd_r g h2
        exact ⟨⟨by omega, by simp only [rowsAuxCount_cons, ← hc_def]; omega⟩,
          fun q hqc => by have := hq q hqc; simp only [rowsAuxCount_cons, ← hc_def]; omega⟩
    · intro x hzero r hr
      rw [rowsAuxCNOTs, classicalRun_append]
      set x1 := classicalRun (rowAuxCNOTs (rowSupport row) off) x with hx1
      have hdata : (fun i : Fin n => readBit x1 i.1) = (fun i : Fin n => readBit x i.1) := by
        funext i
        rw [hx1, readBit_classicalRun_of_forall_ne _ x]
        intro g hg
        have := (hbd_1 g hg).1
        have hi := i.2
        omega
      by_cases hrc : r < c
      · rw [readBit_classicalRun_of_forall_ne (fun g hg => by
          have := (hbd_r g hg).1; omega) x1,
          hx1, hev_1 x (fun j hj => hzero j (by simp only [rowsAuxCount_cons]; omega)) r hrc]
        simp only [rowsCanonicalAux_cons]
        rw [List.getElem_append_left (by simp [c, hrc])]
      · have hge : c ≤ r := Nat.le_of_not_lt hrc
        have hr' : r - c < rowsAuxCount rest := by
          simp only [rowsAuxCount_cons, ← hc_def] at hr; omega
        have hzero_r : ∀ j < rowsAuxCount rest, readBit x1 (off + c + j) = false := by
          intro j hj
          rw [hx1, readBit_classicalRun_of_forall_ne (fun g hg => by
            have := (hbd_1 g hg).1; omega) x]
          have := hzero (c + j) (by simp only [rowsAuxCount_cons, ← hc_def]; omega)
          simpa [Nat.add_assoc] using this
        have hstep := hev_r x1 hzero_r (r - c) hr'
        rw [show off + r = off + c + (r - c) by omega, hstep, hdata]
        simp only [rowsCanonicalAux_cons]
        rw [List.getElem_append_right (by simp [c, hge])]
        simp [rowCanonicalAux_length, hc_def]

/-- Total ancilla qubits required by the `n`-qubit filtered oracle for `(φ, seed)`
(`main.tex:328, 447-451`). -/
def filteredOracleAncillas {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n) : ℕ :=
  hashAuxCount seed + threeCNFOracleAncillas (filteredThreeCNF φ seed).length

/-- Complete modular reversible circuit implementing the filtered Boolean oracle
`U |x⟩|0⟩^{⊗ r}|y⟩ = |x⟩|0⟩^{⊗ r}|y ⊕ φ(x)⟩` on `n` data qubits (Eq. `oracle`,
`main.tex:328, 447-451`): computes `canonicalAux seed x` via CNOTs, applies the modular 3-CNF
oracle for `filteredThreeCNF φ seed`, and uncomputes the auxiliary bits. -/
def filteredOracleCodes {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n) : List GateCode :=
  let Waux := auxComputeCodes seed n
  let Uphi := threeCNFOracleCodes (filteredThreeCNF φ seed)
  Waux ++ Uphi ++ Waux.reverse

/-- **Exact filtered oracle correctness (Eq. `oracle`, `main.tex:328`)**: for every 3-CNF `φ`
and affine hash `seed`, `filteredOracleCodes φ seed` acts as the unitary
`U |x⟩|0⟩^{⊗ r}|y⟩ = |x⟩|0⟩^{⊗ r}|y ⊕ (f(x) ∧ [h(x) = 0^k])⟩` on
`Cslib.Quantum.Qubits (n + r + 1)`. -/
theorem implementsOracle_filteredOracleCodes {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n) :
    ImplementsOracle n (filteredOracleAncillas φ seed)
      (filteredEval (ThreeCNF.eval φ) seed) (filteredOracleCodes φ seed) := by
  set na := hashAuxCount seed with hna
  have hna_rows : na = rowsAuxCount (hashRowsList seed) := hashAuxCount_eq_rowsAuxCount seed
  set rΦ := threeCNFOracleAncillas (filteredThreeCNF φ seed).length with hrΦ
  set r := filteredOracleAncillas φ seed with hr
  have hr_eq : r = na + rΦ := rfl
  have hdim : (n + na) + rΦ + 1 = n + r + 1 := by omega
  set Waux := auxComputeCodes seed n with hWaux
  have hWaux_eq : Waux = rowsAuxCNOTs (hashRowsList seed) n := rfl
  set Uphi := threeCNFOracleCodes (filteredThreeCNF φ seed) with hUphi
  have haux_props := rowsAuxCNOTs_props (m := n + r + 1) (hashRowsList seed) n le_rfl (by omega)
  rw [← hWaux_eq] at haux_props
  rcases haux_props with ⟨hWaux_cl, hWaux_bd, hWaux_ev⟩
  have hU_impl := implementsOracle_threeCNFOracleCodes (filteredThreeCNF φ seed)
  have hU_cl : IsClassical (n + r + 1) Uphi := hdim ▸ hU_impl.isClassical
  have hWaux_disj : ∀ g ∈ Waux, target g ≠ n + r ∧ n + r ∉ controls g := by
    intro g hg
    obtain ⟨⟨_, ht2⟩, hq⟩ := hWaux_bd g hg
    exact ⟨by omega, fun hmem => by have := hq (n + r) hmem; omega⟩
  refine implementsOracle_of_classicalRun ?_ (fun x y => ?_)
  · rw [filteredOracleCodes]
    exact IsClassical.append.mpr
      ⟨IsClassical.append.mpr ⟨hWaux_cl, hU_cl⟩, isClassical_reverse hWaux_cl⟩
  · set st := packOracleState n r x 0 y with hst
    have hzero_aux : ∀ j < na, readBit st (n + j) = false := by
      intro j hj
      rw [hst, readBit_packOracleState_anc n r x 0 y (by omega) (by omega)]
      rfl
    have hst1_eq :
        classicalRun Waux st =
          (packOracleState (n + na) rΦ (Fin.append x (canonicalAux seed x)) 0 y) ∘
            Fin.cast hdim.symm := by
      apply funext_readBit
      intro c
      by_cases h1 : c < n
      · rw [readBit_classicalRun_of_forall_ne (fun g hg => by
          have := (hWaux_bd g hg).1; omega) st, hst, readBit_packOracleState_data n r x 0 y h1,
          readBit_of_lt (_ ∘ Fin.cast hdim.symm) (by omega), Function.comp_apply,
          show (Fin.cast hdim.symm ⟨c, by omega⟩ : Fin ((n + na) + rΦ + 1)) =
            ⟨c, by omega⟩ from rfl,
          ← readBit_of_lt (packOracleState (n + na) rΦ _ 0 y) (by omega),
          readBit_packOracleState_data (n + na) rΦ _ 0 y (by omega)]
        exact (Fin.append_left x (canonicalAux seed x) ⟨c, h1⟩).symm
      · by_cases h2 : c < n + na
        · have hstep := hWaux_ev st (fun j hj => hzero_aux j (by omega)) (c - n) (by omega)
          have hdata : (fun i : Fin n => readBit st i.1) = x :=
            funext fun i => readBit_packOracleState_data n r x 0 y i.2
          rw [show c = n + (c - n) by omega, hstep, hdata,
            readBit_of_lt (_ ∘ Fin.cast hdim.symm) (by omega), Function.comp_apply,
            show (Fin.cast hdim.symm ⟨n + (c - n), by omega⟩ : Fin ((n + na) + rΦ + 1)) =
              ⟨n + (c - n), by omega⟩ from rfl,
            ← readBit_of_lt (packOracleState (n + na) rΦ _ 0 y) (by omega),
            readBit_packOracleState_data (n + na) rΦ _ 0 y (by omega)]
          have hfin : (⟨n + (c - n), by omega⟩ : Fin (n + na)) =
              Fin.natAdd n ⟨c - n, by omega⟩ := rfl
          rw [hfin, Fin.append_right, canonicalAux_apply]
        · by_cases h3 : c < n + r
          · rw [readBit_classicalRun_of_forall_ne (fun g hg => by
              have := (hWaux_bd g hg).1; omega) st, hst,
              readBit_packOracleState_anc n r x 0 y (by omega) h3,
              readBit_of_lt (_ ∘ Fin.cast hdim.symm) (by omega), Function.comp_apply,
              show (Fin.cast hdim.symm ⟨c, by omega⟩ : Fin ((n + na) + rΦ + 1)) =
                ⟨c, by omega⟩ from rfl,
              ← readBit_of_lt (packOracleState (n + na) rΦ _ 0 y) (by omega),
              readBit_packOracleState_anc (n + na) rΦ _ 0 y (by omega) (by omega)]
            rfl
          · by_cases h4 : c = n + r
            · subst h4
              rw [readBit_classicalRun_of_forall_ne (fun g hg => by
                have := (hWaux_bd g hg).1; omega) st, hst, readBit_packOracleState_out,
                readBit_of_lt (_ ∘ Fin.cast hdim.symm) (by omega), Function.comp_apply,
                show (Fin.cast hdim.symm ⟨n + r, by omega⟩ : Fin ((n + na) + rΦ + 1)) =
                  ⟨(n + na) + rΦ, by omega⟩ from by ext; simp [hr_eq]; omega,
                ← readBit_of_lt (packOracleState (n + na) rΦ _ 0 y) (by omega),
                readBit_packOracleState_out]
            · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
    have hU_run :
        classicalRun Uphi (classicalRun Waux st) =
          Function.update (classicalRun Waux st) ⟨n + r, by omega⟩
            (readBit (classicalRun Waux st) (n + r) ^^ filteredEval (ThreeCNF.eval φ) seed x) := by
      have hrun_inner :
          classicalRun Uphi (packOracleState (n + na) rΦ (Fin.append x (canonicalAux seed x)) 0 y) =
            packOracleState (n + na) rΦ (Fin.append x (canonicalAux seed x)) 0
              (y ^^ filteredEval (ThreeCNF.eval φ) seed x) := by
        simpa [eval_filteredThreeCNF_canonicalAux] using
          hU_impl.classicalRun_eq (Fin.append x (canonicalAux seed x)) y
      have hcast_run : ∀ (gs : List GateCode) (z : Fin ((n + na) + rΦ + 1) → Bool),
          classicalRun gs (z ∘ Fin.cast hdim.symm) = (classicalRun gs z) ∘ Fin.cast hdim.symm := by
        intro gs
        induction gs with
        | nil => intro z; rfl
        | cons g gs ih =>
          intro z
          rw [classicalRun_cons, classicalRun_cons, ← ih]
          congr 1
          apply funext_readBit
          intro q
          rw [readBit_classicalStep]
          have hread_cast : ∀ (w : Fin ((n + na) + rΦ + 1) → Bool) (p : ℕ),
              readBit (w ∘ Fin.cast hdim.symm) p = readBit w p := by
            intro w p
            by_cases hp : p < n + r + 1
            · rw [readBit_of_lt (w ∘ Fin.cast hdim.symm) hp, readBit_of_lt w (by omega)]
              rfl
            · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
          have hall : (controls g).all (readBit (z ∘ Fin.cast hdim.symm)) =
              (controls g).all (readBit z) := list_all_congr fun p _ => hread_cast z p
          rw [hread_cast z q, hread_cast (classicalStep g z) q, hall, readBit_classicalStep]
          simp only [hdim]
      rw [hst1_eq, hcast_run, hrun_inner]
      apply funext_readBit
      intro q
      by_cases hqo : q = n + r
      · subst hqo
        rw [readBit_of_lt (Function.update _ _ _) (by omega), Function.update_self,
          readBit_of_lt (_ ∘ Fin.cast hdim.symm) (by omega), Function.comp_apply,
          show (Fin.cast hdim.symm ⟨n + r, by omega⟩ : Fin ((n + na) + rΦ + 1)) =
            ⟨(n + na) + rΦ, by omega⟩ from by ext; simp [hr_eq]; omega,
          ← readBit_of_lt (packOracleState (n + na) rΦ _ 0 _) (by omega),
          readBit_packOracleState_out,
          readBit_of_lt (_ ∘ Fin.cast hdim.symm) (by omega), Function.comp_apply,
          show (Fin.cast hdim.symm ⟨n + r, by omega⟩ : Fin ((n + na) + rΦ + 1)) =
            ⟨(n + na) + rΦ, by omega⟩ from by ext; simp [hr_eq]; omega,
          ← readBit_of_lt (packOracleState (n + na) rΦ _ 0 y) (by omega),
          readBit_packOracleState_out]
      · by_cases hqm : q < n + r + 1
        · rw [readBit_of_lt (Function.update _ _ _) hqm,
            Function.update_of_ne (Fin.ne_of_val_ne hqo),
            readBit_of_lt (_ ∘ Fin.cast hdim.symm) hqm,
            Function.comp_apply, Function.comp_apply]
          exact packOracleState_apply_lt (n + na) rΦ _ 0 _ _ _ (by simp [Fin.cast]; omega)
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
    have hsand := classicalRun_uncompute_sandwich (by omega : n + r < n + r + 1) hWaux_cl
      hWaux_disj st (filteredEval (ThreeCNF.eval φ) seed x) hU_run
    rw [filteredOracleCodes]
    change classicalRun (Waux ++ Uphi ++ Waux.reverse) st =
      packOracleState n r x 0 (y ^^ filteredEval (ThreeCNF.eval φ) seed x)
    rw [hsand, eq_packOracleState_iff]
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · have hne : (⟨i.1, by omega⟩ : Fin (n + r + 1)) ≠ ⟨n + r, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [readBit_of_lt (Function.update st ⟨n + r, by omega⟩ _) (by omega),
        Function.update_of_ne hne, ← readBit_of_lt st (by omega), hst,
        readBit_packOracleState_data n r x 0 y i.2]
    · have hne : (⟨n + j.1, by omega⟩ : Fin (n + r + 1)) ≠ ⟨n + r, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [readBit_of_lt (Function.update st ⟨n + r, by omega⟩ _) (by omega),
        Function.update_of_ne hne, ← readBit_of_lt st (by omega), hst]
      have := readBit_packOracleState_anc n r x 0 y (i := n + j.1) (by omega) (by omega)
      simp [this]
    · rw [readBit_of_lt (Function.update st ⟨n + r, by omega⟩ _) (by omega),
        Function.update_self, hst, readBit_packOracleState_out]

/-- Exact `O(M)` CCNOT count for `filteredOracleCodes`: the auxiliary CNOT prefix/suffix uses
zero CCNOT gates, so `ccnotCount (filteredOracleCodes φ seed) ≤ 6 * (m + m')` (`main.tex:447`). -/
theorem ccnotCount_filteredOracleCodes_le {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n) :
    ccnotCount (filteredOracleCodes φ seed) ≤ 6 * (filteredThreeCNF φ seed).length := by
  simp only [filteredOracleCodes, ccnotCount_append, ccnotCount_reverse, auxComputeCodes,
    (rowsAuxCNOTs_counts _ _).1, zero_add, add_zero]
  exact (threeCNFOracle_resources (filteredThreeCNF φ seed)).2.1

/-- **Polynomial `O(n^3)` overhead of the filtered oracle (`main.tex:326, 447-451, 465`)**:
for any deduplicated 3-CNF `φ` on `n` variables (`φ.length ≤ 8 * n ^ 3`) and `k ≤ n + 3`,
the filtered oracle uses `O(n^3)` ancilla qubits, `O(n^3)` CCNOT gates, and `O(n^3)` total gates. -/
theorem filteredOracle_resources_cubic {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n)
    (hm : φ.length ≤ 8 * n ^ 3) (hk : k ≤ n + 3) :
    filteredOracleAncillas φ seed ≤ 48 * n ^ 3 + 25 * n ^ 2 + 91 * n + 39 ∧
      ccnotCount (filteredOracleCodes φ seed) ≤ 48 * n ^ 3 + 24 * n ^ 2 + 84 * n + 36 ∧
      (filteredOracleCodes φ seed).length ≤ 160 * n ^ 3 + 84 * n ^ 2 + 296 * n + 133 := by
  have hhash_len : (hashThreeCNF seed).length ≤ (4 * n + 2) * (n + 3) :=
    hashThreeCNF_length_le_quad seed hk
  have hM : (filteredThreeCNF φ seed).length ≤ 8 * n ^ 3 + (4 * n + 2) * (n + 3) := by
    rw [filteredThreeCNF_length]
    omega
  have haux : hashAuxCount seed ≤ (n + 3) * n + (n + 3) := by
    have h1 := hashAuxCount_le seed
    have hmul : k * n ≤ (n + 3) * n := Nat.mul_le_mul_right n hk
    omega
  have hres := threeCNFOracle_resources (filteredThreeCNF φ seed)
  have haux_gates : (auxComputeCodes seed n).length ≤ 2 * hashAuxCount seed := by
    rw [hashAuxCount_eq_rowsAuxCount]
    exact (rowsAuxCNOTs_counts (hashRowsList seed) n).2
  refine ⟨?_, ?_, ?_⟩
  · unfold filteredOracleAncillas
    nlinarith [hres.1]
  · have hc := ccnotCount_filteredOracleCodes_le φ seed
    nlinarith
  · simp only [filteredOracleCodes, List.length_append, List.length_reverse]
    nlinarith [hres.2.2]

end Papers.arxiv_2606_18428

end
