module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krit Grover, "A λ-Resonance Theorem for
   Constrained QAOA: Spectral Structure and Recurrence Bounds", arXiv:2607.09927,
   https://arxiv.org/abs/2607.09927, DOI: https://doi.org/10.1088/2058-9565/aebe5b. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constrained QAOA Setting, One-Hot Penalty, and Mixer Matrix Elements

Formalizes Section 2 of Krit Grover, *A λ-Resonance Theorem for Constrained QAOA: Spectral
Structure and Recurrence Bounds* (`arXiv:2607.09927`), including bitstrings, violation counts and
the feasible set (Definition 1, `def:violation`), the pairwise one-hot penalty (`eq:onehot`),
penalized scalarization (Definition 2, `def:penalty`), the transverse-field mixer defined genuinely
as the matrix exponential `exp (-I * β • ∑ j, X_j)` and its closed-form matrix elements (Lemma 1,
`lem:mixer`), the depth-`p` QAOA state (`eq:qaoa`), and the feasible measurement fraction
(Definition 3, `def:F`) built on `Cslib.Quantum.measureProb`.

## Main definitions

* `Papers.arxiv_2607_09927.Bitstring` — `n`-qubit bitstrings `Fin n → Bool`.
* `Papers.arxiv_2607_09927.vMax` — maximum violation count `max_x v(x)`.
* `Papers.arxiv_2607_09927.feasibleSet` — feasible bitstrings `{x | v x = 0}` (Definition 1).
* `Papers.arxiv_2607_09927.oneHotViolation` — pairwise one-hot penalty (`eq:onehot`).
* `Papers.arxiv_2607_09927.penalizedCost` — penalized cost `C_λ(x) = C(x) + λ v(x)` (Def. 2).
* `Papers.arxiv_2607_09927.pauliXOp` — single-qubit Pauli-`X` operator on qubit `j`.
* `Papers.arxiv_2607_09927.mixer` — transverse-field mixer `exp (-I * β • ∑ j, X_j)`.
* `Papers.arxiv_2607_09927.phaseSeparator` — diagonal phase operator `exp (-I * γ • diag f)`.
* `Papers.arxiv_2607_09927.qaoaState` — depth-`p` QAOA state `|ψ(λ)⟩` (`eq:qaoa`).
* `Papers.arxiv_2607_09927.torusQaoaState` — layer-wise penalty-phased QAOA state `|ψ̃(θ)⟩`.
* `Papers.arxiv_2607_09927.feasibleFraction` — feasible measurement probability `F(λ)` (Def. 3).

## Main results

* `Papers.arxiv_2607_09927.vMax_oneHotViolation` — exact `v_max = ∑ j, (|G_j|.choose 2)`.
* `Papers.arxiv_2607_09927.mixer_apply` — closed-form mixer matrix elements (Lemma 1).
* `Papers.arxiv_2607_09927.norm_qaoaState` — unit-norm preservation of the QAOA state.
* `Papers.arxiv_2607_09927.feasibleFraction_mem_Icc` — `F(λ) ∈ [0, 1]`.
-/

public section

namespace Papers.arxiv_2607_09927

open Complex Matrix

/-! ### Section 2.1–2.2: Bitstrings, violation counts, and penalized cost -/

/-- An `n`-qubit computational-basis bitstring `x ∈ {0, 1}^n`. -/
abbrev Bitstring (n : ℕ) : Type := Fin n → Bool

/-- Maximum violation value `v_max = max_{x ∈ {0,1}^n} v(x)` (Definition 1, `def:violation`). -/
def vMax {n : ℕ} (v : Bitstring n → ℕ) : ℕ :=
  Finset.univ.sup v

theorem le_vMax {n : ℕ} (v : Bitstring n → ℕ) (x : Bitstring n) : v x ≤ vMax v :=
  Finset.le_sup (f := v) (Finset.mem_univ x)

theorem exists_eq_vMax {n : ℕ} (v : Bitstring n → ℕ) : ∃ x : Bitstring n, v x = vMax v := by
  have hne : (Finset.univ : Finset (Bitstring n)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne v
  exact ⟨x, hx.symm⟩

/-- Feasible set `ℱ = {x ∈ {0, 1}^n | v(x) = 0}` (Definition 1, `def:violation`). -/
def feasibleSet {n : ℕ} (v : Bitstring n → ℕ) : Finset (Bitstring n) :=
  Finset.univ.filter fun x ↦ v x = 0

theorem mem_feasibleSet {n : ℕ} {v : Bitstring n → ℕ} {x : Bitstring n} :
    x ∈ feasibleSet v ↔ v x = 0 := by
  simp [feasibleSet]

/-- Penalized scalarization `C_λ(x) = C(x) + λ * v(x)` (Definition 2, `def:penalty`, `eq:cost`). -/
def penalizedCost {n : ℕ} (C : Bitstring n → ℝ) (v : Bitstring n → ℕ) (lam : ℝ)
    (x : Bitstring n) : ℝ :=
  C x + lam * (v x : ℝ)

/-- Evaluation formula for `penalizedCost`. -/
theorem penalizedCost_apply {n : ℕ} (C : Bitstring n → ℝ) (v : Bitstring n → ℕ) (lam : ℝ)
    (x : Bitstring n) :
    penalizedCost C v lam x = C x + lam * (v x : ℝ) := by rfl

/-- Pairwise one-hot violation count for bit groups `G_1, ..., G_r ⊆ Fin n` (`eq:onehot`):
`v(x) = ∑ j, ∑_{a < b, a ∈ G j, b ∈ G j} x_a x_b`. -/
def oneHotViolation {n r : ℕ} (G : Fin r → Finset (Fin n)) (x : Bitstring n) : ℕ :=
  ∑ j : Fin r,
    ∑ a ∈ G j, ∑ b ∈ (G j).filter (fun b ↦ a < b), if x a && x b then 1 else 0

private lemma sum_pairs_eq_choose_two {n : ℕ} (S : Finset (Fin n)) :
    ∑ a ∈ S, ((S.filter (fun b ↦ a < b)).card) = S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    have hch : (s.card + 1).choose 2 = s.card.choose 2 + s.card := by
      rw [Nat.choose_succ_succ]
      simp [Nat.choose_one_right, add_comm]
    rw [Finset.card_insert_of_notMem hu, hch, Finset.sum_insert hu]
    have hsplit : ∑ a ∈ s, ((insert u s).filter (fun b ↦ a < b)).card =
        (∑ a ∈ s, (s.filter (fun b ↦ a < b)).card) + (s.filter (fun a ↦ a < u)).card := by
      have hterm : ∀ a ∈ s,
          ((insert u s).filter (fun b ↦ a < b)).card =
            (s.filter (fun b ↦ a < b)).card + (if a < u then 1 else 0) := by
        intro a _
        rw [Finset.filter_insert]
        split_ifs with hlt
        · rw [Finset.card_insert_of_notMem]
          intro hmem
          exact hu (Finset.mem_of_mem_filter u hmem)
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [hsplit, ih]
    have hu_filt : ((insert u s).filter (fun b ↦ u < b)).card =
        (s.filter (fun b ↦ u < b)).card := by
      rw [Finset.filter_insert]
      simp
    rw [hu_filt]
    have hpart : (s.filter (fun b ↦ u < b)).card + (s.filter (fun a ↦ a < u)).card = s.card := by
      have hdisj : Disjoint (s.filter (fun b ↦ u < b)) (s.filter (fun a ↦ a < u)) := by
        rw [Finset.disjoint_filter]
        intro a _ h1 h2
        exact lt_asymm h1 h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha
        have hne : a ≠ u := fun hEq ↦ hu (hEq ▸ ha)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨ha, h⟩
        · exact Or.inl ⟨ha, h⟩
    omega

/-- The pairwise one-hot violation count equals `∑ j, (|{a ∈ G_j | x_a = 1}|).choose 2`. -/
theorem oneHotViolation_eq_sum_choose {n r : ℕ} (G : Fin r → Finset (Fin n)) (x : Bitstring n) :
    oneHotViolation G x = ∑ j : Fin r, ((G j).filter (fun a ↦ x a = true)).card.choose 2 := by
  unfold oneHotViolation
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_pairs_eq_choose_two ((G j).filter (fun a ↦ x a = true))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hxa : x a = true
  · simp only [hxa, ↓reduceIte, Bool.true_and, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext b
    simp only [Finset.mem_filter]
    tauto
  · simp [hxa]

/-- Exact maximum violation count for pairwise one-hot penalties (`eq:onehot`):
`v_max = ∑ j, (|G_j|).choose 2`. -/
theorem vMax_oneHotViolation {n r : ℕ} (G : Fin r → Finset (Fin n)) :
    vMax (oneHotViolation G) = ∑ j : Fin r, (G j).card.choose 2 := by
  apply le_antisymm
  · unfold vMax
    refine Finset.sup_le fun x _ ↦ ?_
    rw [oneHotViolation_eq_sum_choose]
    refine Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose 2 ?_
    exact Finset.card_filter_le (G j) _
  · calc ∑ j : Fin r, (G j).card.choose 2
        = oneHotViolation G (fun _ ↦ true) := by
          rw [oneHotViolation_eq_sum_choose]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
      _ ≤ vMax (oneHotViolation G) := le_vMax (oneHotViolation G) (fun _ ↦ true)

/-- The all-zeros bitstring is always feasible for any one-hot penalty. -/
theorem feasibleSet_oneHotViolation_nonempty {n r : ℕ} (G : Fin r → Finset (Fin n)) :
    (feasibleSet (oneHotViolation G)).Nonempty := by
  refine ⟨fun _ ↦ false, mem_feasibleSet.mpr ?_⟩
  simp [oneHotViolation_eq_sum_choose]

/-- For pairwise disjoint groups `G_1, ..., G_r ⊆ Fin n`, a bitstring is one-hot feasible iff every
group contains at most one active bit, yielding `|ℱ| = 2 ^ (n - ∑ j, |G_j|) * ∏ j, (|G_j| + 1)`
(Section 4.1, `main.tex:908`). -/
theorem card_feasibleSet_oneHotViolation {n r : ℕ} (G : Fin r → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (G i) (G j)) :
    (feasibleSet (oneHotViolation G)).card =
      2 ^ (n - ∑ j : Fin r, (G j).card) * ∏ j : Fin r, ((G j).card + 1) := by
  -- Characterize feasible bitstrings as having at most 1 true bit in each group
  have hmem : ∀ x : Bitstring n,
      x ∈ feasibleSet (oneHotViolation G) ↔
        ∀ j : Fin r, ((G j).filter (fun a ↦ x a = true)).card ≤ 1 := by
    intro x
    rw [mem_feasibleSet, oneHotViolation_eq_sum_choose, Finset.sum_eq_zero_iff]
    constructor
    · intro h j
      have hj := h j (Finset.mem_univ j)
      by_contra hgt
      push Not at hgt
      have hpos : 0 < ((G j).filter (fun a ↦ x a = true)).card.choose 2 :=
        Nat.choose_pos hgt
      omega
    · intro h j _
      have hj := h j
      interval_cases ((G j).filter (fun a ↦ x a = true)).card <;> decide
  let U : Finset (Fin n) := Finset.univ.biUnion G
  let R : Finset (Fin n) := Uᶜ
  have hU_card : U.card = ∑ j : Fin r, (G j).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij
  have hR_card : R.card = n - ∑ j : Fin r, (G j).card := by
    rw [Finset.card_compl, Fintype.card_fin, hU_card]
  -- Bijection with `(R → Bool) × ∀ j, Option (G j)`
  have hmem_bi : ∀ a : Fin n, a ∉ R → ∃ j ∈ (Finset.univ : Finset (Fin r)), a ∈ G j := by
    intro a ha
    have haU : a ∈ U := by simpa [R] using ha
    exact Finset.mem_biUnion.mp haU
  let matchOpt (fG : ∀ j : Fin r, Option { a : Fin n // a ∈ G j }) (a : Fin n) (j : Fin r) :
      Bool :=
    match fG j with
    | some ⟨b, _⟩ => decide (a = b)
    | none => false
  let toBit (fR : R → Bool) (fG : ∀ j : Fin r, Option { a : Fin n // a ∈ G j }) (a : Fin n) :
      Bool :=
    if ha : a ∈ R then fR ⟨a, ha⟩
    else matchOpt fG a (hmem_bi a ha).choose
  have htoBit_of_mem : ∀ (fR : R → Bool) (fG : ∀ j : Fin r, Option { a : Fin n // a ∈ G j })
      (j : Fin r) (a : Fin n), a ∈ G j →
      toBit fR fG a = match fG j with | some ⟨b, _⟩ => decide (a = b) | none => false := by
    intro fR fG j a haj
    have haU : a ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, haj⟩
    have haR : a ∉ R := by simp [R, haU]
    have hj_eq : (hmem_bi a haR).choose = j := by
      have hspec := (hmem_bi a haR).choose_spec.2
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hspec haj
    simp only [toBit, haR, ↓reduceDIte]
    exact congrArg (matchOpt fG a) hj_eq
  let e : { x : Bitstring n // x ∈ feasibleSet (oneHotViolation G) } ≃
      (R → Bool) × (∀ j : Fin r, Option { a : Fin n // a ∈ G j }) :=
    { toFun := fun ⟨x, _⟩ ↦
        (fun a ↦ x a.1, fun j ↦
          let S := (G j).filter (fun a ↦ x a = true)
          if hS : S.Nonempty then
            some ⟨hS.choose, (Finset.mem_filter.mp hS.choose_spec).1⟩
          else none)
      invFun := fun ⟨fR, fG⟩ ↦
        ⟨toBit fR fG, by
          rw [hmem]
          intro j
          have hsub : ((G j).filter fun a ↦ toBit fR fG a = true) ⊆
              match fG j with
              | some ⟨b, _⟩ => {b}
              | none => ∅ := by
            intro a ha
            rw [Finset.mem_filter] at ha
            have hcond := ha.2
            rw [htoBit_of_mem fR fG j a ha.1] at hcond
            cases hf : fG j with
            | none => simp [hf] at hcond
            | some b =>
              simp only [hf, decide_eq_true_eq] at hcond
              simp [hcond]
          calc _ ≤ (match fG j with | some ⟨b, _⟩ => ({b} : Finset (Fin n)) | none => ∅).card :=
                Finset.card_le_card hsub
            _ ≤ 1 := by cases fG j <;> simp⟩
      left_inv := by
        rintro ⟨x, hx⟩
        ext a
        dsimp only
        by_cases haR : a ∈ R
        · simp [toBit, haR]
        · set j := (hmem_bi a haR).choose
          have haj : a ∈ G j := (hmem_bi a haR).choose_spec.2
          have hstep := htoBit_of_mem (fun b : R ↦ x b.1)
            (fun i : Fin r ↦
              let S := (G i).filter (fun b ↦ x b = true)
              if hS : S.Nonempty then
                some ⟨hS.choose, (Finset.mem_filter.mp hS.choose_spec).1⟩
              else none) j a haj
          refine hstep.trans ?_
          set S := (G j).filter (fun b ↦ x b = true)
          have hcard1 : S.card ≤ 1 := (hmem x).mp hx j
          by_cases hS : ({b ∈ G j | x b = true} : Finset (Fin n)).Nonempty
          · simp only [hS, ↓reduceDIte]
            have hcs : hS.choose ∈ ({b ∈ G j | x b = true} : Finset (Fin n)) := hS.choose_spec
            have hcs_true : x hS.choose = true := (Finset.mem_filter.mp hcs).2
            by_cases hxa : x a = true
            · have haS : a ∈ ({b ∈ G j | x b = true} : Finset (Fin n)) :=
                Finset.mem_filter.mpr ⟨haj, hxa⟩
              have heq : a = hS.choose := Finset.card_le_one.mp hcard1 a haS hS.choose hcs
              simp [heq, hcs_true]
            · have hne : a ≠ hS.choose := fun hEq ↦ hxa (hEq ▸ hcs_true)
              have hfa : x a = false := Bool.eq_false_iff.mpr hxa
              simp [hne, hfa]
          · simp only [hS, ↓reduceDIte]
            by_contra hne
            have hxa : x a = true := by cases h : x a <;> simp_all
            exact hS ⟨a, Finset.mem_filter.mpr ⟨haj, hxa⟩⟩
      right_inv := by
        rintro ⟨fR, fG⟩
        refine Prod.ext (funext fun ⟨a, ha⟩ ↦ by simp [toBit, ha]) (funext fun j ↦ ?_)
        dsimp only
        set S := (G j).filter fun a ↦ toBit fR fG a = true
        have hS_eq : S = match fG j with | some ⟨b, _⟩ => {b} | none => ∅ := by
          ext a
          simp only [S, Finset.mem_filter]
          cases hf : fG j with
          | none =>
            simp only [Finset.notMem_empty, iff_false, not_and]
            intro haj
            rw [htoBit_of_mem fR fG j a haj, hf]
            simp
          | some b =>
            simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨haj, hcond⟩
              rw [htoBit_of_mem fR fG j a haj, hf] at hcond
              exact decide_eq_true_eq.mp hcond
            · rintro rfl
              refine ⟨b.2, ?_⟩
              rw [htoBit_of_mem fR fG j b.1 b.2, hf]
              simp
        cases hf : fG j with
        | none =>
          have hSn : ¬S.Nonempty := by rw [hS_eq, hf]; simp
          simp only [S, hSn, ↓reduceDIte]
        | some b =>
          have hS_b : S = {b.1} := by simpa [hf] using hS_eq
          have hSn : S.Nonempty := by rw [hS_b]; exact ⟨b.1, Finset.mem_singleton_self _⟩
          simp only [S, hSn, ↓reduceDIte]
          congr 1
          apply Subtype.ext
          have hmem_s : hSn.choose ∈ ({b.1} : Finset (Fin n)) := hS_b ▸ hSn.choose_spec
          exact Finset.mem_singleton.mp hmem_s }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
    Fintype.card_option, Finset.prod_const, Finset.card_univ, hR_card] at hcard
  exact hcard

/-! ### Section 2.3: Pauli-X mixer, phase separator, QAOA state, and Lemma 1 -/

/-- Single-qubit Pauli-`X` operator acting on qubit `j` of an `n`-qubit register. -/
def pauliXOp (n : ℕ) (j : Fin n) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  Matrix.of fun y x ↦ if y = Function.update x j (!x j) then 1 else 0

theorem pauliXOp_apply (n : ℕ) (j : Fin n) (y x : Bitstring n) :
    pauliXOp n j y x = if y = Function.update x j (!x j) then 1 else 0 := by rfl

private lemma update_not_invol {n : ℕ} (x : Bitstring n) (j : Fin n) :
    Function.update (Function.update x j (!x j)) j (!(Function.update x j (!x j) j)) = x := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]

private lemma eq_update_not_iff {n : ℕ} (y x : Bitstring n) (j : Fin n) :
    y = Function.update x j (!x j) ↔ x = Function.update y j (!y j) := by
  constructor <;> rintro rfl <;> exact (update_not_invol _ j).symm

theorem pauliXOp_mul_apply (n : ℕ) (j : Fin n) (A : Matrix (Bitstring n) (Bitstring n) ℂ)
    (y x : Bitstring n) :
    (pauliXOp n j * A) y x = A (Function.update y j (!y j)) x := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : Bitstring n,
      pauliXOp n j y z * A z x = if z = Function.update y j (!y j) then A z x else 0 := by
    intro z
    rw [pauliXOp_apply]
    simp only [eq_update_not_iff y z j]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

theorem pauliXOp_mul_self (n : ℕ) (j : Fin n) : pauliXOp n j * pauliXOp n j = 1 := by
  ext y x
  rw [pauliXOp_mul_apply, pauliXOp_apply, Matrix.one_apply]
  simp only [eq_update_not_iff _ x j, update_not_invol, eq_comm]

theorem pauliXOp_isHermitian (n : ℕ) (j : Fin n) : (pauliXOp n j).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliXOp_apply, eq_update_not_iff y x j]
  split_ifs <;> simp

theorem pauliXOp_commute (n : ℕ) (j k : Fin n) : Commute (pauliXOp n j) (pauliXOp n k) := by
  ext y x
  rw [pauliXOp_mul_apply, pauliXOp_mul_apply, pauliXOp_apply, pauliXOp_apply]
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hswap : Function.update (Function.update y j (!y j)) k
        (!(Function.update y j (!y j) k)) =
      Function.update (Function.update y k (!y k)) j
        (!(Function.update y k (!y k) j)) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [Function.update_of_ne hjk]
      · by_cases hik : i = k
        · subst hik; simp [Function.update_of_ne (Ne.symm hjk)]
        · simp [Function.update_of_ne hij, Function.update_of_ne hik]
    simp only [eq_update_not_iff _ x k, eq_update_not_iff _ x j, hswap]

/-- Transverse-field mixer generator `∑_{j=1}^n X_j`. -/
def mixerGenerator (n : ℕ) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  ∑ j : Fin n, pauliXOp n j

/-- Transverse-field mixer unitary `M(β) = exp (-I * β • ∑_j X_j)` (`main.tex:221`). -/
noncomputable def mixer (n : ℕ) (β : ℝ) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  NormedSpace.exp ((-I * (β : ℂ)) • mixerGenerator n)

/-- Diagonal phase separator `exp (-I * γ • diag f)` (`main.tex:161, 256`). -/
noncomputable def phaseSeparator {n : ℕ} (γ : ℝ) (f : Bitstring n → ℝ) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  NormedSpace.exp ((-I * (γ : ℂ)) • Matrix.diagonal (fun x ↦ (f x : ℂ)))

theorem phaseSeparator_eq_diagonal {n : ℕ} (γ : ℝ) (f : Bitstring n → ℝ) :
    phaseSeparator γ f = Matrix.diagonal (fun x ↦ Complex.exp (-I * (γ : ℂ) * (f x : ℂ))) := by
  unfold phaseSeparator
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext x
  simp [Complex.exp_eq_exp_ℂ, smul_eq_mul]

private lemma exp_smul_idempotent {m : Type*} [Fintype m] [DecidableEq m]
    (a : ℂ) (P : Matrix m m ℂ) (hP : P * P = P) :
    NormedSpace.exp (a • P) = 1 + (Complex.exp a - 1) • P := by
  open scoped Matrix.Norms.Operator in
  have hpow : ∀ k : ℕ, (a • P) ^ (k + 1) = (a ^ (k + 1)) • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, ← pow_succ]
  have hsumm : Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (a • P) ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (a • P)
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  rw [hsumm.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  congr 1
  have hterm : (fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹) • (a • P) ^ (k + 1)) =
      fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ * a ^ (k + 1)) • P := by
    ext k
    rw [hpow k, smul_smul]
  rw [hterm]
  have hcsumm : Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * a ^ k)) := by
    simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_summable a
  have hcsumm_shift : Summable (fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ * a ^ (k + 1))) :=
    (summable_nat_add_iff 1).mpr hcsumm
  have htsum_smul : (∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹ * a ^ (k + 1)) • P) =
      (∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹ * a ^ (k + 1))) • P :=
    hcsumm_shift.hasSum.smul_const P |>.tsum_eq
  rw [htsum_smul]
  congr 1
  have hexp : Complex.exp a = 1 + ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹ * a ^ (k + 1)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    simp_rw [smul_eq_mul]
    rw [hcsumm.tsum_eq_zero_add]
    simp
  linear_combination -hexp

private lemma exp_smul_involution {m : Type*} [Fintype m] [DecidableEq m]
    (β : ℝ) (X : Matrix m m ℂ) (hX : X * X = 1) :
    NormedSpace.exp ((-I * (β : ℂ)) • X) =
      Complex.cos β • (1 : Matrix m m ℂ) + (-I * Complex.sin β) • X := by
  let P₁ : Matrix m m ℂ := (1 / 2 : ℂ) • (1 + X)
  let P₂ : Matrix m m ℂ := (1 / 2 : ℂ) • (1 - X)
  have hP₁ : P₁ * P₁ = P₁ := by
    simp only [P₁, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, one_mul, mul_one, hX]
    ext y x; simp; ring
  have hP₂ : P₂ * P₂ = P₂ := by
    simp only [P₂, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, one_mul, mul_one, hX]
    ext y x; simp; ring
  have hP₁₂ : P₁ * P₂ = 0 := by
    simp only [P₁, P₂, Matrix.smul_mul, Matrix.mul_smul, mul_sub, add_mul, one_mul, mul_one, hX]
    ext y x; simp; ring
  have hP₂₁ : P₂ * P₁ = 0 := by
    simp only [P₁, P₂, Matrix.smul_mul, Matrix.mul_smul, mul_add, sub_mul, one_mul, mul_one, hX]
    ext y x; simp; ring
  have hdecomp : (-I * (β : ℂ)) • X = (-I * (β : ℂ)) • P₁ + (I * (β : ℂ)) • P₂ := by
    ext y x; simp [P₁, P₂]; ring
  have hcomm : Commute ((-I * (β : ℂ)) • P₁) ((I * (β : ℂ)) • P₂) := by
    change ((-I * (β : ℂ)) • P₁) * ((I * (β : ℂ)) • P₂) =
      ((I * (β : ℂ)) • P₂) * ((-I * (β : ℂ)) • P₁)
    rw [Matrix.smul_mul, Matrix.mul_smul, hP₁₂, Matrix.smul_mul, Matrix.mul_smul, hP₂₁]
    simp
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm,
    exp_smul_idempotent (-I * (β : ℂ)) P₁ hP₁, exp_smul_idempotent (I * (β : ℂ)) P₂ hP₂]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hP₁₂, smul_zero,
    add_zero]
  ext y x
  simp only [P₁, P₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.cos, Complex.sin]
  have hneg : -(β : ℂ) * I = -I * (β : ℂ) := by ring
  have hpos : (β : ℂ) * I = I * (β : ℂ) := by ring
  rw [hneg, hpos]
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [h2I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma commute_single_mixer (n : ℕ) (β : ℝ) (j k : Fin n) :
    Commute (Complex.cos β • (1 : Matrix (Bitstring n) (Bitstring n) ℂ) +
        (-I * Complex.sin β) • pauliXOp n j)
      (Complex.cos β • (1 : Matrix (Bitstring n) (Bitstring n) ℂ) +
        (-I * Complex.sin β) • pauliXOp n k) := by
  have hc := pauliXOp_commute n j k
  change (Complex.cos β • (1 : Matrix _ _ ℂ) + (-I * Complex.sin β) • pauliXOp n j) *
      (Complex.cos β • (1 : Matrix _ _ ℂ) + (-I * Complex.sin β) • pauliXOp n k) =
    (Complex.cos β • (1 : Matrix _ _ ℂ) + (-I * Complex.sin β) • pauliXOp n k) *
      (Complex.cos β • (1 : Matrix _ _ ℂ) + (-I * Complex.sin β) • pauliXOp n j)
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, smul_smul]
  rw [mul_comm (Complex.cos β) (-I * Complex.sin β)]
  abel

private lemma mixer_eq_noncommProd (n : ℕ) (β : ℝ) :
    mixer n β =
      Finset.univ.noncommProd
        (fun j : Fin n ↦
          Complex.cos β • (1 : Matrix (Bitstring n) (Bitstring n) ℂ) +
            (-I * Complex.sin β) • pauliXOp n j)
        (fun j _ k _ _ ↦ commute_single_mixer n β j k) := by
  unfold mixer mixerGenerator
  rw [Finset.smul_sum]
  have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Commute fun j : Fin n ↦ (-I * (β : ℂ)) • pauliXOp n j) := by
    intro j _ k _ _
    exact (pauliXOp_commute n j k).smul_left _ |>.smul_right _
  rw [Matrix.exp_sum_of_commute Finset.univ _ hpair]
  refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
  exact exp_smul_involution β (pauliXOp n j) (pauliXOp_mul_self n j)

/-- **Lemma 1 (`lem:mixer`)**: Closed-form matrix elements of the `n`-qubit transverse-field mixer:
`⟨y|M(β)|x⟩ = (cos β)^(n - d(x, y)) * (-I * sin β)^d(x, y)`, where `d(x, y) = hammingDist x y`. -/
theorem mixer_apply (n : ℕ) (β : ℝ) (y x : Bitstring n) :
    mixer n β y x =
      (Complex.cos β) ^ (n - hammingDist x y) * (-I * Complex.sin β) ^ (hammingDist x y) := by
  let single : Fin n → Matrix (Bitstring n) (Bitstring n) ℂ := fun j ↦
    Complex.cos β • (1 : Matrix (Bitstring n) (Bitstring n) ℂ) +
      (-I * Complex.sin β) • pauliXOp n j
  have hpair : ∀ s : Finset (Fin n),
      (s : Set (Fin n)).Pairwise (Function.onFun Commute single) :=
    fun _ j _ k _ _ ↦ commute_single_mixer n β j k
  have hind : ∀ (s : Finset (Fin n)) (y x : Bitstring n),
      s.noncommProd single (hpair s) y x =
        if ∀ j ∉ s, y j = x j then
          (Complex.cos β) ^ (s.filter fun j ↦ y j = x j).card *
            (-I * Complex.sin β) ^ (s.filter fun j ↦ y j ≠ x j).card
        else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y x
      rw [Finset.noncommProd_empty, Matrix.one_apply]
      simp only [Finset.notMem_empty, not_false_eq_true, forall_const, Finset.filter_empty,
        Finset.card_empty, pow_zero, mul_one]
      have heq : (y = x) ↔ (∀ j : Fin n, y j = x j) := funext_iff
      by_cases h : y = x
      · simp [h]
      · have hn : ¬∀ j : Fin n, y j = x j := fun h' ↦ h (heq.mpr h')
        simp [h, hn]
    | @insert j s hj ih =>
      intro y x
      rw [Finset.noncommProd_insert_of_notMem s j single (hpair (insert j s)) hj]
      change ((Complex.cos β • (1 : Matrix (Bitstring n) (Bitstring n) ℂ) +
          (-I * Complex.sin β) • pauliXOp n j) *
          s.noncommProd single (hpair s)) y x = _
      rw [add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
        Matrix.smul_mul, Matrix.smul_apply, pauliXOp_mul_apply, smul_eq_mul, smul_eq_mul,
        ih y x, ih (Function.update y j (!y j)) x]
      by_cases hout : ∀ i ∉ insert j s, y i = x i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hout h]
        have hout_upd : ∀ i ∉ s, i ≠ j → Function.update y j (!y j) i = x i := by
          intro i his hij
          rw [Function.update_of_ne hij]
          exact hout i (by simp [his, hij])
        have hfilt_eq : (s.filter fun i ↦ Function.update y j (!y j) i = x i) =
            (s.filter fun i ↦ y i = x i) := by
          ext i
          simp only [Finset.mem_filter]
          refine and_congr_right fun his ↦ ?_
          have hij : i ≠ j := fun hEq ↦ hj (hEq ▸ his)
          rw [Function.update_of_ne hij]
        have hfilt_ne : (s.filter fun i ↦ Function.update y j (!y j) i ≠ x i) =
            (s.filter fun i ↦ y i ≠ x i) := by
          ext i
          simp only [Finset.mem_filter]
          refine and_congr_right fun his ↦ ?_
          have hij : i ≠ j := fun hEq ↦ hj (hEq ▸ his)
          rw [Function.update_of_ne hij]
        by_cases hjx : y j = x j
        · have hy_s : ∀ i ∉ s, y i = x i := by
            intro i his
            by_cases hij : i = j
            · exact hij ▸ hjx
            · exact hout i (by simp [his, hij])
          have hupd_ns : ¬∀ i ∉ s, Function.update y j (!y j) i = x i := by
            intro h
            have h1 := h j hj
            simp only [Function.update_self, hjx] at h1
            cases hx : x j <;> simp [hx] at h1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_s h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hupd_ns]
          simp only [mul_zero, add_zero, Finset.filter_insert, ne_eq, hjx, not_true_eq_false,
            ↓reduceIte]
          rw [Finset.card_insert_of_notMem (fun hm ↦ hj (Finset.mem_of_mem_filter j hm)),
            pow_succ]
          ring
        · have hy_ns : ¬∀ i ∉ s, y i = x i := fun h ↦ hjx (h j hj)
          have hupd_j : Function.update y j (!y j) j = x j := by
            simp only [Function.update_self]
            cases hyj : y j <;> cases hxj : x j <;> simp_all
          have hupd_s : ∀ i ∉ s, Function.update y j (!y j) i = x i := by
            intro i his
            by_cases hij : i = j
            · exact hij ▸ hupd_j
            · exact hout_upd i his hij
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_ns,
            ite_eq_left_iff.mpr fun h ↦ absurd hupd_s h]
          simp only [mul_zero, zero_add, hfilt_eq, hfilt_ne, Finset.filter_insert, ne_eq, hjx,
            not_false_eq_true, ↓reduceIte]
          rw [Finset.card_insert_of_notMem (fun hm ↦ hj (Finset.mem_of_mem_filter j hm)),
            pow_succ]
          ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hout]
        push Not at hout
        obtain ⟨i, hi_not, hi_ne⟩ := hout
        have hi_ns : i ∉ s := fun his ↦ hi_not (Finset.mem_insert_of_mem his)
        have hij : i ≠ j := fun hEq ↦ hi_not (hEq ▸ Finset.mem_insert_self j s)
        have h1 : ¬∀ k ∉ s, y k = x k := fun h ↦ hi_ne (h i hi_ns)
        have h2 : ¬∀ k ∉ s, Function.update y j (!y j) k = x k := by
          intro h
          have := h i hi_ns
          rw [Function.update_of_ne hij] at this
          exact hi_ne this
        simp [h1, h2]
  rw [mixer_eq_noncommProd, hind Finset.univ y x]
  simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, ↓reduceIte]
  have hd : (Finset.univ.filter fun j : Fin n ↦ y j ≠ x j).card = hammingDist x y := by
    rw [hammingDist_comm]
    rfl
  have hcompl : (Finset.univ.filter fun j : Fin n ↦ y j = x j).card +
      (Finset.univ.filter fun j : Fin n ↦ y j ≠ x j).card = n := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ y j = x j)
        (Finset.univ.filter fun j : Fin n ↦ y j ≠ x j) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun j : Fin n ↦ y j = x j) ∪
        (Finset.univ.filter fun j : Fin n ↦ y j ≠ x j) = Finset.univ := by
      ext j; simp [em]
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ y j = x j).card = n - hammingDist x y := by
    omega
  rw [hd, hsub]

/-! ### Unitarity, initial state, QAOA state, and feasible fraction -/

theorem mixer_conjTranspose_mul_self (n : ℕ) (β : ℝ) : (mixer n β)ᴴ * mixer n β = 1 := by
  unfold mixer
  rw [← Matrix.exp_conjTranspose]
  have hgen : (mixerGenerator n)ᴴ = mixerGenerator n := by
    unfold mixerGenerator
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ pauliXOp_isHermitian n j
  have hconj : ((-I * (β : ℂ)) • mixerGenerator n)ᴴ = (I * (β : ℂ)) • mixerGenerator n := by
    rw [Matrix.conjTranspose_smul, hgen]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hconj]
  have hcomm : Commute ((I * (β : ℂ)) • mixerGenerator n) ((-I * (β : ℂ)) • mixerGenerator n) :=
    (Commute.refl _).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm]
  have hzero : (I * (β : ℂ)) • mixerGenerator n + (-I * (β : ℂ)) • mixerGenerator n = 0 := by
    rw [← add_smul]; simp
  rw [hzero, NormedSpace.exp_zero]

theorem phaseSeparator_conjTranspose_mul_self {n : ℕ} (γ : ℝ) (f : Bitstring n → ℝ) :
    (phaseSeparator γ f)ᴴ * phaseSeparator γ f = 1 := by
  rw [phaseSeparator_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext x
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have harg : (starRingEnd ℂ) (-I * (γ : ℂ) * (f x : ℂ)) + -I * (γ : ℂ) * (f x : ℂ) = 0 := by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [harg, Complex.exp_zero]

/-- Action of a matrix `U` on a state vector `ψ : EuclideanSpace ℂ (Bitstring n)`. -/
def applyMatrix {n : ℕ} (U : Matrix (Bitstring n) (Bitstring n) ℂ)
    (ψ : EuclideanSpace ℂ (Bitstring n)) : EuclideanSpace ℂ (Bitstring n) :=
  WithLp.toLp 2 (U.mulVec ψ.ofLp)

theorem applyMatrix_ofLp {n : ℕ} (U : Matrix (Bitstring n) (Bitstring n) ℂ)
    (ψ : EuclideanSpace ℂ (Bitstring n)) (y : Bitstring n) :
    (applyMatrix U ψ).ofLp y = ∑ x : Bitstring n, U y x * ψ.ofLp x := by
  simp [applyMatrix, Matrix.mulVec, dotProduct]

theorem norm_applyMatrix_of_unitary {n : ℕ} {U : Matrix (Bitstring n) (Bitstring n) ℂ}
    (hU : Uᴴ * U = 1) (ψ : EuclideanSpace ℂ (Bitstring n)) :
    ‖applyMatrix U ψ‖ = ‖ψ‖ := by
  have hsq : ‖applyMatrix U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hC : ((∑ y : Bitstring n, ‖(applyMatrix U ψ).ofLp y‖ ^ 2 : ℝ) : ℂ) =
        ((∑ x : Bitstring n, ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ (v : Bitstring n → ℂ),
          ((∑ y : Bitstring n, ‖v y‖ ^ 2 : ℝ) : ℂ) = ∑ y : Bitstring n, star (v y) * v y := by
        intro v
        push_cast
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Complex.star_def, Complex.conj_mul']
      rw [hterm, hterm]
      calc ∑ y : Bitstring n, star ((applyMatrix U ψ).ofLp y) * (applyMatrix U ψ).ofLp y
          = ∑ y : Bitstring n,
              (∑ x₁ : Bitstring n, star (U y x₁) * star (ψ.ofLp x₁)) *
              (∑ x₂ : Bitstring n, U y x₂ * ψ.ofLp x₂) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [applyMatrix_ofLp, star_sum]
            congr 1
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [star_mul', mul_comm]
        _ = ∑ x₁ : Bitstring n, ∑ x₂ : Bitstring n,
              star (ψ.ofLp x₁) * ((Uᴴ * U) x₁ x₂) * ψ.ofLp x₂ := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp [Matrix.conjTranspose_apply]
            ring
        _ = ∑ x : Bitstring n, star (ψ.ofLp x) * ψ.ofLp x := by
            rw [hU]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            simp [Matrix.one_apply]
    exact Complex.ofReal_injective hC
  have h1 : 0 ≤ ‖applyMatrix U ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith

/-- Uniform superposition initial state `|+⟩^{⊗ n}` with amplitude `1 / √(2^n)` on all bits. -/
noncomputable def plusState (n : ℕ) : EuclideanSpace ℂ (Bitstring n) :=
  WithLp.toLp 2 (fun _ : Bitstring n ↦ ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ))

theorem plusState_ofLp (n : ℕ) (x : Bitstring n) :
    (plusState n).ofLp x = ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℂ) := by rfl

theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (Fintype.card (Bitstring n) : ℝ) = (2 ^ n : ℝ) := by
      simp
    simp only [plusState_ofLp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
    field_simp
  have h0 : 0 ≤ ‖plusState n‖ := norm_nonneg _
  nlinarith

/-- Generalized layer-wise penalty-phased QAOA state `|ψ̃(θ)⟩`:
`∏_{k=1}^p [M(β_k) exp(-I · diag(γ_k C + θ_k v))] |+⟩^{⊗ n}` (read right-to-left). -/
noncomputable def torusQaoaState {n : ℕ} :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → (Bitstring n → ℝ) → (Bitstring n → ℕ) →
    (Fin p → ℝ) → EuclideanSpace ℂ (Bitstring n)
  | 0, _, _, _, _, _ => plusState n
  | p + 1, β, γ, C, v, θ =>
    let prev := torusQaoaState p (fun k ↦ β k.castSucc) (fun k ↦ γ k.castSucc) C v
      (fun k ↦ θ k.castSucc)
    let costLayer : Bitstring n → ℝ := fun x ↦ γ (Fin.last p) * C x + θ (Fin.last p) * (v x : ℝ)
    applyMatrix (mixer n (β (Fin.last p))) (applyMatrix (phaseSeparator 1 costLayer) prev)

/-- Depth-`0` generalized torus QAOA state equals `|+⟩^{⊗ n}`. -/
theorem torusQaoaState_zero {n : ℕ} (β γ : Fin 0 → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin 0 → ℝ) :
    torusQaoaState 0 β γ C v θ = plusState n := by rfl

/-- Layer recursion for the generalized torus QAOA state `|ψ̃(θ)⟩`. -/
theorem torusQaoaState_succ {n p : ℕ} (β γ : Fin (p + 1) → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin (p + 1) → ℝ) :
    torusQaoaState (p + 1) β γ C v θ =
      applyMatrix (mixer n (β (Fin.last p)))
        (applyMatrix
          (phaseSeparator 1 fun x ↦ γ (Fin.last p) * C x + θ (Fin.last p) * (v x : ℝ))
          (torusQaoaState p (fun k ↦ β k.castSucc) (fun k ↦ γ k.castSucc) C v
            (fun k ↦ θ k.castSucc))) := by rfl

/-- Depth-`p` QAOA state `|ψ(λ)⟩` for penalized cost `C_λ = C + λ v` (`eq:qaoa`). -/
noncomputable def qaoaState {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) : EuclideanSpace ℂ (Bitstring n) :=
  torusQaoaState p β γ C v (fun k ↦ γ k * lam)

/-- `|ψ(λ)⟩` is the slice of `|ψ̃(θ)⟩` at `θ_k = γ_k λ`. -/
theorem qaoaState_eq_torusQaoaState {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    qaoaState β γ C v lam = torusQaoaState p β γ C v (fun k ↦ γ k * lam) := by rfl

theorem qaoaState_zero {n : ℕ} (β γ : Fin 0 → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    qaoaState β γ C v lam = plusState n := by rfl

theorem qaoaState_succ {n p : ℕ} (β γ : Fin (p + 1) → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    qaoaState β γ C v lam =
      applyMatrix (mixer n (β (Fin.last p)))
        (applyMatrix (phaseSeparator (γ (Fin.last p)) (penalizedCost C v lam))
          (qaoaState (fun k ↦ β k.castSucc) (fun k ↦ γ k.castSucc) C v lam)) := by
  unfold qaoaState
  rw [torusQaoaState.eq_2]
  dsimp only
  congr 2
  rw [phaseSeparator_eq_diagonal, phaseSeparator_eq_diagonal]
  congr 1
  ext x
  simp only [penalizedCost, Complex.ofReal_one, mul_one, Complex.ofReal_add, Complex.ofReal_mul]
  congr 1
  ring

theorem norm_torusQaoaState {n : ℕ} : ∀ (p : ℕ) (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin p → ℝ),
    ‖torusQaoaState p β γ C v θ‖ = 1
  | 0, _, _, _, _, _ => norm_plusState n
  | p + 1, β, γ, C, v, θ => by
    unfold torusQaoaState
    rw [norm_applyMatrix_of_unitary (mixer_conjTranspose_mul_self n _),
      norm_applyMatrix_of_unitary (phaseSeparator_conjTranspose_mul_self 1 _)]
    exact norm_torusQaoaState p _ _ C v _

theorem norm_qaoaState {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    ‖qaoaState β γ C v lam‖ = 1 :=
  norm_torusQaoaState p β γ C v _

/-- Subset projector `Π_S = ∑_{x ∈ S} |x⟩⟨x|` (`main.tex:165`). -/
def subsetProjector {n : ℕ} (S : Finset (Bitstring n)) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  Matrix.diagonal fun x ↦ if x ∈ S then 1 else 0

/-- Subset measurement probability equals the projector quadratic form
`⟨ψ|Π_S|ψ⟩ = ∑_{x ∈ S} |⟨x|ψ⟩|² = Cslib.Quantum.measureProb ψ S` (`main.tex:166`). -/
theorem inner_subsetProjector_eq_measureProb {n : ℕ} (ψ : EuclideanSpace ℂ (Bitstring n))
    (S : Finset (Bitstring n)) :
    inner ℂ ψ (applyMatrix (subsetProjector S) ψ) = (Cslib.Quantum.measureProb ψ S : ℂ) := by
  rw [PiLp.inner_apply]
  unfold Cslib.Quantum.measureProb
  push_cast
  have hterm : ∀ x : Bitstring n,
      inner ℂ (ψ.ofLp x) ((applyMatrix (subsetProjector S) ψ).ofLp x) =
        if x ∈ S then ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro x
    rw [applyMatrix_ofLp]
    simp only [subsetProjector, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    split_ifs with hx
    · simp only [one_mul, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
    · simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Complex.ofReal_pow]

/-- **Definition 3 (`def:F`, `eq:F`)**: The feasible fraction `F(λ)` is the probability that a
computational-basis measurement of `|ψ(λ)⟩` returns a feasible bitstring `x ∈ ℱ`. -/
noncomputable def feasibleFraction {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) : ℝ :=
  Cslib.Quantum.measureProb (qaoaState β γ C v lam) (feasibleSet v)

/-- `feasibleFraction` as `Cslib.Quantum.measureProb` of `|ψ(λ)⟩` on `feasibleSet v`. -/
theorem feasibleFraction_eq_measureProb {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    feasibleFraction β γ C v lam =
      Cslib.Quantum.measureProb (qaoaState β γ C v lam) (feasibleSet v) := by rfl

theorem feasibleFraction_eq_sum {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    feasibleFraction β γ C v lam =
      ∑ x ∈ feasibleSet v, ‖(qaoaState β γ C v lam).ofLp x‖ ^ 2 := by rfl

theorem feasibleFraction_eq_inner_projector {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    (feasibleFraction β γ C v lam : ℂ) =
      inner ℂ (qaoaState β γ C v lam)
        (applyMatrix (subsetProjector (feasibleSet v)) (qaoaState β γ C v lam)) :=
  (inner_subsetProjector_eq_measureProb _ _).symm

theorem feasibleFraction_nonneg {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    0 ≤ feasibleFraction β γ C v lam :=
  Cslib.Quantum.measureProb_nonneg _ _

theorem feasibleFraction_le_one {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    feasibleFraction β γ C v lam ≤ 1 := by
  calc feasibleFraction β γ C v lam
      ≤ Cslib.Quantum.measureProb (qaoaState β γ C v lam) Finset.univ :=
        Cslib.Quantum.measureProb_le_measureProb_univ _ _
    _ = ‖qaoaState β γ C v lam‖ ^ 2 := Cslib.Quantum.measureProb_univ _
    _ = 1 := by rw [norm_qaoaState]; norm_num

theorem feasibleFraction_mem_Icc {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    feasibleFraction β γ C v lam ∈ Set.Icc 0 1 :=
  ⟨feasibleFraction_nonneg β γ C v lam, feasibleFraction_le_one β γ C v lam⟩

end Papers.arxiv_2607_09927
