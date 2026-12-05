module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Counts and Empirical $n$-Types

Self-contained definitions and basic API for empirical symbol counts `empiricalCount`, empirical
$n$-types `empiricalType : PMF α`, joint empirical $n$-types `empiricalJointType : PMF (α × β)`,
and the polynomial type-counting bound `card_range_empiricalType_le` on the canonical `PMF`
carrier for Girish–Motter–Telatar (`arXiv:2608.17949v1`, Section 2.2).
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_17949

/-! ### 1. Empirical counts and empirical $n$-types -/

section EmpiricalTypes

/-- Number of coordinates `i : Fin n` where `x i = a`. -/
@[expose] def empiricalCount {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = a).card

/-- Definitional unfolding of `empiricalCount`. -/
lemma empiricalCount_def {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (a : α) :
    empiricalCount x a = (Finset.univ.filter fun i ↦ x i = a).card := by rfl

/-- Every empirical count on a length-`n` tuple is at most `n`. -/
@[simp] theorem empiricalCount_le {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α)
    (a : α) : empiricalCount x a ≤ n :=
  (Finset.card_le_univ _).trans_eq (Finset.card_fin n)

/-- Empirical counts across a finite alphabet `α` sum to the sequence length `n`. -/
lemma sum_empiricalCount {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (x : Fin n → α) :
    ∑ a : α, empiricalCount x a = n := by
  simp_rw [empiricalCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Grouping a coordinate sum `∑ i, g (x i)` by empirical counts over `α`. -/
theorem sum_comp_eq_sum_empiricalCount {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (g : α → ℝ) :
    ∑ i : Fin n, g (x i) = ∑ a : α, (empiricalCount x a : ℝ) * g a := by
  have h1 : ∀ i : Fin n, g (x i) = ∑ a : α, if x i = a then g a else 0 := fun i ↦ by
    rw [← Finset.sum_filter,
      show (Finset.univ.filter fun a : α ↦ x i = a) = {x i} by ext a; simp [eq_comm],
      Finset.sum_singleton]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [empiricalCount_def, Finset.sum_ite]

/-- Positivity of `empiricalCount x a` is equivalent to `a` appearing in `x`. -/
theorem empiricalCount_pos_iff {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (a : α) :
    0 < empiricalCount x a ↔ ∃ i : Fin n, x i = a := by
  rw [empiricalCount_def, Finset.card_pos]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩

/-- Empirical probability distribution (`n`-type) $Q_{\boldsymbol{x}} \in \mathrm{PMF}\,\alpha$
of a nonempty tuple `x : Fin n → α` (`[NeZero n]`). -/
@[expose] def empiricalType {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) : PMF α :=
  PMF.ofFintype (fun a ↦ (empiricalCount x a : ℝ≥0∞) / (n : ℝ≥0∞)) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_empiricalCount,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)])

/-- Definitional unfolding of `empiricalType`. -/
lemma empiricalType_def {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) :
    empiricalType x = PMF.ofFintype (fun a ↦ (empiricalCount x a : ℝ≥0∞) / (n : ℝ≥0∞)) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_empiricalCount,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
          (ENNReal.natCast_ne_top n)]) := by rfl

/-- Pointwise evaluation of `empiricalType x` at `a`. -/
@[simp, grind =] theorem empiricalType_apply {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) (a : α) :
    empiricalType x a = (empiricalCount x a : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [empiricalType_def, PMF.ofFintype_apply]

/-- Real-valued pointwise evaluation `(empiricalType x a).toReal = empiricalCount x a / n`. -/
theorem toReal_empiricalType_apply {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) (a : α) :
    (empiricalType x a).toReal = (empiricalCount x a : ℝ) / (n : ℝ) := by
  rw [empiricalType_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Two tuples of length `n` have the same empirical type iff all their symbol counts agree. -/
theorem empiricalType_eq_iff {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    (x y : Fin n → α) :
    empiricalType x = empiricalType y ↔ ∀ a : α, empiricalCount x a = empiricalCount y a := by
  refine ⟨fun h a ↦ ?_, fun h ↦ PMF.ext fun a ↦ by simp [empiricalType_apply, h a]⟩
  have htr : (empiricalType x a).toReal = (empiricalType y a).toReal := by rw [h]
  rw [toReal_empiricalType_apply, toReal_empiricalType_apply] at htr
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact Nat.cast_injective ((div_left_inj₀ hn).mp htr)

/-- Rewriting a coordinate sum `∑ i, g (x i)` as `n` times the expectation under `empiricalType x`.
-/
theorem sum_comp_eq_mul_sum_empiricalType {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) (g : α → ℝ) :
    ∑ i : Fin n, g (x i) = (n : ℝ) * ∑ a : α, (empiricalType x a).toReal * g a := by
  rw [sum_comp_eq_sum_empiricalCount, Finset.mul_sum]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [toReal_empiricalType_apply, ← mul_assoc, mul_div_cancel₀ _ hn]

/-- Joint empirical probability distribution $Q_{\boldsymbol{x}\boldsymbol{y}} \in
\mathrm{PMF}(\alpha \times \beta)$ of two length-`n` sequences. -/
@[expose] def empiricalJointType {n : ℕ} [NeZero n] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) : PMF (α × β) :=
  empiricalType (fun i ↦ (x i, y i))

/-- Definitional unfolding of `empiricalJointType`. -/
lemma empiricalJointType_def {n : ℕ} [NeZero n] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) :
    empiricalJointType x y = empiricalType (fun i ↦ (x i, y i)) := by rfl

/-- Pointwise evaluation of `empiricalJointType x y` at `(a, b)`. -/
@[simp, grind =] theorem empiricalJointType_apply {n : ℕ} [NeZero n] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) (p : α × β) :
    empiricalJointType x y p =
      (empiricalCount (fun i ↦ (x i, y i)) p : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [empiricalJointType_def, empiricalType_apply]

/-- Real-valued pointwise evaluation of `empiricalJointType x y`. -/
theorem toReal_empiricalJointType_apply {n : ℕ} [NeZero n] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β)
    (p : α × β) :
    (empiricalJointType x y p).toReal =
      (empiricalCount (fun i ↦ (x i, y i)) p : ℝ) / (n : ℝ) :=
  toReal_empiricalType_apply (fun i ↦ (x i, y i)) p

/-- First marginal of `empiricalJointType x y` equals `empiricalType x`. -/
@[simp, grind =] theorem map_fst_empiricalJointType {n : ℕ} [NeZero n] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) :
    (empiricalJointType x y).map Prod.fst = empiricalType x := by
  ext a
  rw [PMF.map_fst_apply_fintype, empiricalType_apply]
  simp_rw [empiricalJointType_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  congr 2
  simp_rw [empiricalCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxa : x i = a <;> simp [hxa]

/-- Second marginal of `empiricalJointType x y` equals `empiricalType y`. -/
@[simp, grind =] theorem map_snd_empiricalJointType {n : ℕ} [NeZero n] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) :
    (empiricalJointType x y).map Prod.snd = empiricalType y := by
  ext b
  rw [PMF.map_snd_apply_fintype, empiricalType_apply]
  simp_rw [empiricalJointType_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  congr 2
  simp_rw [empiricalCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hyb : y i = b <;> simp [hyb]

end EmpiricalTypes

/-! ### 2. Polynomial bound on the number of $n$-types -/

section TypeCounting

/-- **Polynomial type-counting bound**: the number of distinct empirical $n$-types on a finite
alphabet `α` is at most `(n + 1) ^ Fintype.card α`. -/
theorem card_range_empiricalType_le {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α] :
    (@Finset.image (Fin n → α) (PMF α) (Classical.decEq _) (empiricalType (n := n) (α := α))
      Finset.univ).card ≤ (n + 1) ^ Fintype.card α := by
  classical
  let S : Finset (PMF α) := Finset.univ.image (empiricalType (n := n) (α := α))
  let countVec : (Fin n → α) → (α → Fin (n + 1)) := fun x a ↦
    ⟨empiricalCount x a, Nat.lt_succ_of_le (empiricalCount_le x a)⟩
  let g : PMF α → (α → Fin (n + 1)) := fun P ↦
    if h : P ∈ S then countVec (Classical.choose (Finset.mem_image.mp h))
    else fun _ ↦ ⟨0, Nat.succ_pos n⟩
  have hinj : Set.InjOn g (S : Set (PMF α)) := by
    intro P₁ hP₁ P₂ hP₂ heq
    have h1 : P₁ ∈ S := Finset.mem_coe.mp hP₁
    have h2 : P₂ ∈ S := Finset.mem_coe.mp hP₂
    simp only [g, dite_eq_left h1, dite_eq_left h2] at heq
    set x₁ := Classical.choose (Finset.mem_image.mp h1)
    set x₂ := Classical.choose (Finset.mem_image.mp h2)
    have hx₁ : empiricalType x₁ = P₁ := (Classical.choose_spec (Finset.mem_image.mp h1)).2
    have hx₂ : empiricalType x₂ = P₂ := (Classical.choose_spec (Finset.mem_image.mp h2)).2
    have hcnt : ∀ a : α, empiricalCount x₁ a = empiricalCount x₂ a := fun a ↦
      congrArg Fin.val (congrFun heq a)
    exact hx₁.symm.trans (((empiricalType_eq_iff x₁ x₂).mpr hcnt).trans hx₂)
  calc S.card
      ≤ (Finset.univ : Finset (α → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = (n + 1) ^ Fintype.card α := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

end TypeCounting

end Papers.arxiv_2608_17949

end
