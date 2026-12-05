module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.ModelsAndAlgorithms

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smoothness and Łojasiewicz Properties of Binary Classification, Bandits, and 2-Layer Nets

Formalizes Propositions 1–4 (`prop:exponential`, `prop:logistic`, `prop:bandits`, `prop:nn`) of
`arXiv:2605.30648v1` (`Sections/Problem.tex:46-101`, `Appendix/Examples.tex:1-185`):

1. **Exponential loss** (`expLoss_isNonnegC2`, `expLoss_isNUS`, `expLoss_optVal_eq_zero`,
   `expLoss_isUniformLojasiewicz`).
2. **Logistic regression** (`logisticSigmoidAvg`, `logisticLoss_isNonnegC2`,
   `logisticLoss_hessianOpNorm_le_sigmoidAvg`, `logisticLoss_isNUS`,
   `logisticSigmoidAvg_le_exp_mul`, `logisticLoss_optVal_eq_zero`,
   `logisticLoss_sigmoidAvg_le_grad_lpNorm`, `logisticLoss_isGNUS`,
   `logisticLoss_grad_lower_small`, `logisticLoss_grad_lower_large`).
3. **Multi-armed bandits** (`banditWeight`, `banditLoss_isNonnegC2`, `banditLoss_optVal_eq_zero`,
   `banditLoss_gradient`, `banditWeight_lpNorm_one_le`, `banditLoss_isNUS_top_one`,
   `banditLoss_isNUS_one_top`, `banditLoss_isNUS_l2`, `banditLoss_isNonUniformLojasiewicz`).
4. **Two-layer neural networks** (`twoLayerLoss_isNonnegC2`, `twoLayerLoss_isNUS`,
   `twoLayerLoss_optVal_eq_zero`, `twoLayerLoss_isUniformLojasiewicz`).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### Rank-one operator norms, calculus helpers, and margin approximation -/

section Helpers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Rank-one continuous linear operator `z ↦ ⟪v, z⟫ • u` representing `u vᵀ`
(`Appendix/Examples.tex:10,34`). -/
noncomputable def rankOneCLM (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  (innerSL ℝ v).smulRight u

theorem rankOneCLM_def (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    rankOneCLM u v = (innerSL ℝ v).smulRight u := by rfl

@[simp]
theorem rankOneCLM_apply (u : EuclideanSpace ℝ κ) (v z : EuclideanSpace ℝ ι) :
    rankOneCLM u v z = ⟪v, z⟫ • u := by rfl

/-- Exact `(p → q)` operator norm `‖u vᵀ‖_{p → q} = ‖u‖_q ‖v‖_q` for Hölder conjugates `(p, q)`. -/
theorem clmLpOpNorm_rankOne_eq {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    clmLpOpNorm p q (rankOneCLM u v) = lpNorm q u * lpNorm q v := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  apply le_antisymm
  · rw [clmLpOpNorm_le_iff hp1 hq1]
    intro z hz
    rw [rankOneCLM_apply, lpNorm_smul hq1, real_inner_comm z v]
    exact (mul_le_mul_of_nonneg_right (abs_inner_le_lpNorm_mul_lpNorm hpq z v)
      (lpNorm_nonneg hq1 u)).trans ((mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (lpNorm_nonneg hq1 v) hz) (lpNorm_nonneg hq1 u)).trans_eq
          (mul_comm _ _))
  · obtain ⟨z, hz, hzv⟩ := exists_unit_lpNorm_inner_eq hpq v
    have hbound := (clmLpOpNorm_le_iff hp1 hq1).mp (le_refl (clmLpOpNorm p q (rankOneCLM u v))) z hz
    rwa [rankOneCLM_apply, lpNorm_smul hq1, real_inner_comm z v, hzv,
      abs_of_nonneg (lpNorm_nonneg hq1 v), mul_comm] at hbound

theorem clmLpOpNorm_rankOne_self {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (u : EuclideanSpace ℝ ι) : clmLpOpNorm p q (rankOneCLM u u) = (lpNorm q u) ^ 2 := by
  rw [clmLpOpNorm_rankOne_eq hpq, sq]

private theorem clmLpOpNorm_sum_le {α : Type*} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (s : Finset α) (T : α → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    clmLpOpNorm p q (∑ i ∈ s, T i) ≤ ∑ i ∈ s, clmLpOpNorm p q (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (clmLpOpNorm_le_iff hp hq).mpr fun _ _ ↦ by simp [lpNorm_zero q hq]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (clmLpOpNorm_add_le hp hq _ _).trans (add_le_add le_rfl ih)

private theorem clmLpOpNorm_le_top_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    clmLpOpNorm p q T ≤ clmLpOpNorm ∞ 1 T := by
  rw [clmLpOpNorm_le_iff hp hq]
  intro x hx
  have hx_top : lpNorm ∞ x ≤ 1 :=
    (lpNorm_top_le_iff zero_le_one).mpr fun i ↦ (abs_coord_le_lpNorm hp x i).trans hx
  exact (lpNorm_le_lpNorm_one hq (T x)).trans
    ((clmLpOpNorm_le_iff le_top le_rfl).mp le_rfl x hx_top)

private theorem lpNorm_abs_eq {q : ℝ≥0∞} (hq : 1 ≤ q) (v : EuclideanSpace ℝ ι) :
    lpNorm q (WithLp.toLp 2 fun i ↦ |v.ofLp i|) = lpNorm q v := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp [lpNorm_top]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    simp [lpNorm_eq_sum hq_pos]

private theorem hasFDerivAt_fun_sum {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset α} {f : α → E → F}
    {f' : α → E →L[ℝ] F} {x : E} (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x :=
  (HasFDerivAt.sum hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (Finset.sum_apply y s f).symm)

private theorem hasGradientAt_iff_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔ HasFDerivAt f (innerSL ℝ g) x := by
  have heq : InnerProductSpace.toDual ℝ E g = innerSL ℝ g := by ext v; rfl
  rw [hasGradientAt_iff_hasFDerivAt, heq]

private theorem hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E} (c : ℝ)
    (hf : HasGradientAt f g x) : HasGradientAt (fun θ ↦ c * f θ) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at hf ⊢
  exact (show c • innerSL ℝ g = innerSL ℝ (c • g) by ext v; simp) ▸ hf.const_mul c

private theorem hasGradientAt_sum {α E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Finset α} {f : α → E → ℝ} {g : α → E}
    {x : E} (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun θ ↦ ∑ i ∈ s, f i θ) (∑ i ∈ s, g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  exact (show ∑ i ∈ s, innerSL ℝ (g i) = innerSL ℝ (∑ i ∈ s, g i) by ext v; simp) ▸
    hasFDerivAt_fun_sum fun i hi ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i hi)

private theorem hasGradientAt_inner_const_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a x : E) : HasGradientAt (fun θ ↦ ⟪a, θ⟫) a x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (innerSL ℝ a).hasFDerivAt

private theorem hasGradientAt_comp_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : ℝ → ℝ} {φ' : ℝ} {g : E → ℝ} {g' x : E}
    (hg : HasGradientAt g g' x) (hφ : HasDerivAt φ φ' (g x)) :
    HasGradientAt (fun y ↦ φ (g y)) (φ' • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at hg ⊢
  exact (hφ.comp_hasFDerivAt x hg).congr_fderiv (by ext v; simp)

private theorem hasFDerivAt_scalar_mul_inner_smul {φ : ℝ → ℝ} {d : ℝ} (c : ℝ)
    (a θ : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (hφ : HasDerivAt φ d (c * ⟪a, θ⟫)) :
    HasFDerivAt (fun θ' : EuclideanSpace ℝ ι ↦ φ (c * ⟪a, θ'⟫) • v)
      ((d * c) • rankOneCLM v a) θ :=
  ((hφ.comp_hasFDerivAt θ ((innerSL ℝ a).hasFDerivAt.const_mul c)).smul_const v).congr_fderiv
    (by ext z; simp [rankOneCLM_apply, mul_smul])

private theorem sq_eq_one_of_pm_one {t : ℝ} (ht : t = 1 ∨ t = -1) : t ^ 2 = 1 := by
  rcases ht with rfl | rfl <;> norm_num

private theorem abs_eq_one_of_pm_one {t : ℝ} (ht : t = 1 ∨ t = -1) : |t| = 1 := by
  rcases ht with rfl | rfl <;> norm_num

private theorem exists_unit_lpNorm_margin_gt {n : ℕ} [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : EuclideanSpace ℝ ι, lpNorm p u ≤ 1 ∧
      ∀ i : Fin n, binaryMargin p x y - ε < y i * ⟪x i, u⟫ := by
  let S := (fun u : EuclideanSpace ℝ ι ↦
    (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) '' {u | lpNorm p u ≤ 1}
  have hne : S.Nonempty := ⟨_, ⟨0, by simp [lpNorm_zero p hp], rfl⟩⟩
  have hlt : binaryMargin p x y - ε < sSup S := by
    dsimp only [S]; rw [← binaryMargin_def p x y]; linarith
  obtain ⟨_, ⟨u, hu, rfl⟩, hu_gt⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨u, hu, fun i ↦ hu_gt.trans_le (Finset.inf'_le _ (mem_univ i))⟩

private theorem mul_le_of_forall_sub_pos_mul_le {γ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → (γ - ε) * A ≤ B) : γ * A ≤ B := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · simpa using hB
  · by_contra! hlt
    have h1 := h _ (div_pos (sub_pos.mpr hlt) (by positivity : 0 < 2 * A))
    have h2 : (γ - (γ * A - B) / (2 * A)) * A = (γ * A + B) / 2 := by
      field_simp [hA_pos.ne']; ring
    linarith

private theorem optVal_eq_zero_of_nonnegC2 {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ θ : EuclideanSpace ℝ ι, f θ ≤ ε) : optVal f = 0 := by
  apply le_antisymm _ hf.optVal_nonneg
  by_contra! hpos
  obtain ⟨θ, hθ⟩ := h (optVal f / 2) (half_pos hpos)
  linarith [hf.optVal_le θ]

end Helpers

/-! ### Proposition 1: Binary classification with exponential loss (`prop:exponential`) -/

section ExponentialLoss

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- `expLoss` is `C²` and non-negative everywhere (`assn:non-negative`, `prop:exponential`). -/
theorem expLoss_isNonnegC2 (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    IsNonnegC2 (expLoss x y) := by
  rw [isNonnegC2_iff]
  refine ⟨?_, fun θ ↦ ?_⟩
  · have hfun : expLoss x y = fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-(y i * ⟪x i, θ⟫)) := by
      ext θ; exact expLoss_def x y θ
    rw [hfun]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦
      (contDiff_const.mul (innerSL ℝ (x i)).contDiff).neg.exp)
  · rw [expLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

private theorem gradient_expLoss (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    gradient (expLoss x y) θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (-Real.exp (-(y i * ⟪x i, θ⟫)) * y i) • x i := by
  refine HasGradientAt.gradient ?_
  have hfun : expLoss x y = fun θ' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-(y i * ⟪x i, θ'⟫)) := by
    ext θ'; exact expLoss_def x y θ'
  rw [hfun]
  refine hasGradientAt_const_mul (n : ℝ)⁻¹ (hasGradientAt_sum fun i _ ↦ ?_)
  have hlin : HasGradientAt (fun θ' ↦ -(y i * ⟪x i, θ'⟫)) ((-y i) • x i) θ := by
    simpa [neg_smul] using hasGradientAt_const_mul (-y i) (hasGradientAt_inner_const_left (x i) θ)
  simpa [Function.comp_def, smul_smul, mul_neg] using
    hasGradientAt_comp_hasDerivAt hlin (Real.hasDerivAt_exp (-(y i * ⟪x i, θ⟫)))

private theorem hessianCLM_expLoss (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (θ : EuclideanSpace ℝ ι) :
    hessianCLM (expLoss x y) θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Real.exp (-(y i * ⟪x i, θ⟫)) • rankOneCLM (x i) (x i) := by
  rw [hessianCLM_def]
  have hgrad : gradient (expLoss x y) = fun θ' ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, Real.exp (-y i * ⟪x i, θ'⟫) • ((-y i) • x i) := by
    ext θ' k; simp [gradient_expLoss, smul_smul, neg_mul]
  rw [hgrad]
  refine HasFDerivAt.fderiv ((hasFDerivAt_fun_sum fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹)
  refine (hasFDerivAt_scalar_mul_inner_smul (-y i) (x i) θ ((-y i) • x i)
    (Real.hasDerivAt_exp (-y i * ⟪x i, θ⟫))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [smul_apply, rankOneCLM_apply, smul_smul, neg_mul]
  congr 1; linear_combination Real.exp (-(y i * ⟪x i, θ⟫)) * ⟪x i, z⟫ * sq_eq_one_of_pm_one (hy i)

/-- Exponential loss satisfies `(0, max_i ‖x_i‖_q²)`-NUS (`assn:nus`, `prop:exponential`). -/
theorem expLoss_isNUS [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) :
    IsNUS p q 0 ((univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2)
      (expLoss x y) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  set H₁ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
  have hH₁ : 0 ≤ H₁ :=
    (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
  rw [isNUS_iff]
  refine ⟨hpq, le_rfl, hH₁, fun θ ↦ ?_⟩
  rw [hessianOpNorm_def, hessianCLM_expLoss x y hy θ, zero_add, clmLpOpNorm_smul hp1 hq1,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine (mul_le_mul_of_nonneg_left (clmLpOpNorm_sum_le hp1 hq1 _ _) (by positivity)).trans ?_
  have hsum : ∑ i : Fin n, clmLpOpNorm p q
      (Real.exp (-(y i * ⟪x i, θ⟫)) • rankOneCLM (x i) (x i)) ≤
      ∑ i : Fin n, Real.exp (-(y i * ⟪x i, θ⟫)) * H₁ := Finset.sum_le_sum fun i hi ↦ by
    rw [clmLpOpNorm_smul hp1 hq1, abs_of_pos (Real.exp_pos _), clmLpOpNorm_rankOne_self hpq]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ (lpNorm q (x j)) ^ 2) hi)
      (Real.exp_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by rw [← Finset.sum_mul, expLoss_def]; ring)

/-- For linearly separable data (`0 < binaryMargin p x y`), `optVal (expLoss x y) = 0`. -/
theorem expLoss_optVal_eq_zero [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hsep : 0 < binaryMargin p x y) :
    optVal (expLoss x y) = 0 := by
  refine optVal_eq_zero_of_nonnegC2 (expLoss_isNonnegC2 x y) fun ε hε ↦ ?_
  let c := binaryMargin p x y / 2; have hc : 0 < c := half_pos hsep
  obtain ⟨u, _, hu⟩ := exists_unit_lpNorm_margin_gt hp x y hc
  let δ := min ε 1; have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  let R := -Real.log δ / c
  have hR : 0 ≤ R :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ_pos.le (min_le_right _ _))) hc.le
  refine ⟨R • u, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [expLoss_def]
  have hsum : ∑ i : Fin n, Real.exp (-(y i * ⟪x i, R • u⟫)) ≤ ∑ _i : Fin n, δ :=
    Finset.sum_le_sum fun i _ ↦ by
      have hmargin : c ≤ y i * ⟪x i, u⟫ := by dsimp [c] at hu ⊢; linarith [hu i]
      have hRc : R * c ≤ y i * ⟪x i, R • u⟫ := by
        rw [real_inner_smul_right]; exact (mul_le_mul_of_nonneg_left hmargin hR).trans_eq (by ring)
      have hRC_eq : R * c = -Real.log δ := div_mul_cancel₀ (-Real.log δ) hc.ne'
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hδ_pos)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-(y i * ⟪x i, R • u⟫))
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, δ := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = δ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    _ ≤ ε := min_le_left ε 1

/-- Separable `expLoss` satisfies uniform Łojasiewicz with `τ = 1`, `μ = binaryMargin p x y`. -/
theorem expLoss_isUniformLojasiewicz [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hsep : 0 < binaryMargin p x y) :
    IsUniformLojasiewicz q 1 (binaryMargin p x y) (expLoss x y) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  rw [isUniformLojasiewicz_iff]
  refine ⟨⟨zero_lt_one, le_rfl⟩, hsep, fun θ ↦ ?_⟩
  rw [expLoss_optVal_eq_zero hp1 x y hsep, sub_zero, Real.rpow_one]
  refine mul_le_of_forall_sub_pos_mul_le ((expLoss_isNonnegC2 x y).nonneg θ)
    (lpNorm_nonneg hq1 _) fun ε hε ↦ ?_
  obtain ⟨u, hu_norm, hu_margin⟩ := exists_unit_lpNorm_margin_gt hp1 x y hε
  have hdual : ⟪-u, gradient (expLoss x y) θ⟫ ≤ lpNorm q (gradient (expLoss x y) θ) :=
    (inner_le_lpNorm_mul_lpNorm hpq (-u) _).trans
      (mul_le_of_le_one_left (lpNorm_nonneg hq1 _) (by rwa [lpNorm_neg p hp1]))
  refine le_trans ?_ hdual
  rw [gradient_expLoss, inner_smul_right, inner_sum, expLoss_def, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [inner_smul_right, inner_neg_left, real_inner_comm (x i) u]
  linarith [mul_le_mul_of_nonneg_right (hu_margin i).le (Real.exp_nonneg (-(y i * ⟪x i, θ⟫)))]

end ExponentialLoss

/-! ### Proposition 2: Binary logistic regression (`prop:logistic`) -/

section LogisticLoss

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Empirical average sigmoid weight `(1/n) ∑_{i=1}^n (1 + exp(y_i ⟪x_i, θ⟫))⁻¹`
(`Appendix/Examples.tex:35,47`). -/
noncomputable def logisticSigmoidAvg (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹

theorem logisticSigmoidAvg_def (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    logisticSigmoidAvg x y θ = (n : ℝ)⁻¹ * ∑ i : Fin n, (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹ := by
  rfl

theorem logisticSigmoidAvg_nonneg (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    0 ≤ logisticSigmoidAvg x y θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private theorem exp_neg_div_one_add_exp_neg (z : ℝ) :
    Real.exp (-z) / (1 + Real.exp (-z)) = (1 + Real.exp z)⁻¹ := by
  have h1 : 1 + Real.exp (-z) = Real.exp (-z) * (1 + Real.exp z) := by
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
  rw [h1, div_mul_eq_div_div, div_self (Real.exp_ne_zero _), one_div]

private theorem hasDerivAt_log_one_add_exp_neg (z : ℝ) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp (-t))) (-(1 + Real.exp z)⁻¹) z := by
  have hinner : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
    simpa using ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg).const_add 1
  exact (hinner.log (by positivity)).congr_deriv
    (by rw [neg_div, exp_neg_div_one_add_exp_neg])

private theorem hasDerivAt_neg_inv_one_add_exp (z : ℝ) :
    HasDerivAt (fun t ↦ -(1 + Real.exp t)⁻¹)
      ((1 + Real.exp (-z))⁻¹ * (1 + Real.exp z)⁻¹) z := by
  have hinner : HasDerivAt (fun t ↦ 1 + Real.exp t) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add 1
  refine ((hinner.inv (by positivity)).neg).congr_deriv ?_
  have hz : Real.exp z / (1 + Real.exp z) = (1 + Real.exp (-z))⁻¹ := by
    simpa using exp_neg_div_one_add_exp_neg (-z)
  have hpos1 : 1 + Real.exp z ≠ 0 := by positivity
  rw [← hz]; field_simp [hpos1]

/-- `logisticLoss` is `C²` and non-negative everywhere (`assn:non-negative`, `prop:logistic`). -/
theorem logisticLoss_isNonnegC2 (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    IsNonnegC2 (logisticLoss x y) := by
  rw [isNonnegC2_iff]
  refine ⟨?_, fun θ ↦ ?_⟩
  · have hfun : logisticLoss x y =
        fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-(y i * ⟪x i, θ⟫))) := by
      ext θ; exact logisticLoss_def x y θ
    rw [hfun]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.log
      (contDiff_const.add (contDiff_const.mul (innerSL ℝ (x i)).contDiff).neg.exp)
      fun _ ↦ by positivity)
  · rw [logisticLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦
      Real.log_nonneg (by linarith [Real.exp_pos (-(y i * ⟪x i, θ⟫))]))

/-- Upper bound `logisticSigmoidAvg x y θ ≤ logisticLoss x y θ` (`Appendix/Examples.tex:36`). -/
theorem logisticSigmoidAvg_le_logisticLoss (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    logisticSigmoidAvg x y θ ≤ logisticLoss x y θ := by
  rw [logisticSigmoidAvg_def, logisticLoss_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  set u := Real.exp (-(y i * ⟪x i, θ⟫))
  have hu : 0 < 1 + u := by positivity
  have h := Real.add_one_le_exp (-Real.log (1 + u))
  rw [Real.exp_neg, Real.exp_log hu] at h
  have hdiv : u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp [hu.ne']; ring
  rw [← exp_neg_div_one_add_exp_neg, hdiv]; linarith

private theorem gradient_logisticLoss (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    gradient (logisticLoss x y) θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (-(1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹ * y i) • x i := by
  refine HasGradientAt.gradient ?_
  have hfun : logisticLoss x y =
      fun θ' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-(y i * ⟪x i, θ'⟫))) := by
    ext θ'; exact logisticLoss_def x y θ'
  rw [hfun]
  refine hasGradientAt_const_mul (n : ℝ)⁻¹ (hasGradientAt_sum fun i _ ↦ ?_)
  have hlin := hasGradientAt_const_mul (y i) (hasGradientAt_inner_const_left (x i) θ)
  simpa [Function.comp_def, smul_smul] using
    hasGradientAt_comp_hasDerivAt hlin (hasDerivAt_log_one_add_exp_neg (y i * ⟪x i, θ⟫))

private theorem hessianCLM_logisticLoss (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (θ : EuclideanSpace ℝ ι) :
    hessianCLM (logisticLoss x y) θ = (n : ℝ)⁻¹ • ∑ i : Fin n,
      ((1 + Real.exp (-(y i * ⟪x i, θ⟫)))⁻¹ * (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹) •
        rankOneCLM (x i) (x i) := by
  rw [hessianCLM_def]
  have hgrad : gradient (logisticLoss x y) = fun θ' ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, (-(1 + Real.exp (y i * ⟪x i, θ'⟫))⁻¹) • (y i • x i) := by
    ext θ' k; simp [gradient_logisticLoss, smul_smul]
  rw [hgrad]
  refine HasFDerivAt.fderiv ((hasFDerivAt_fun_sum fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹)
  refine (hasFDerivAt_scalar_mul_inner_smul (y i) (x i) θ (y i • x i)
    (hasDerivAt_neg_inv_one_add_exp (y i * ⟪x i, θ⟫))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [smul_apply, rankOneCLM_apply, smul_smul]
  congr 1
  have hy2 := sq_eq_one_of_pm_one (hy i)
  linear_combination
    (1 + Real.exp (-(y i * ⟪x i, θ⟫)))⁻¹ * (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹ * ⟪x i, z⟫ * hy2

/-- Refined Hessian bound `‖∇² f(θ)‖_{p → q} ≤ H₁ · logisticSigmoidAvg x y θ`
(`Appendix/Examples.tex:35`). -/
theorem logisticLoss_hessianOpNorm_le_sigmoidAvg [NeZero n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (θ : EuclideanSpace ℝ ι) :
    hessianOpNorm p q (logisticLoss x y) θ ≤
      ((univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2) *
        logisticSigmoidAvg x y θ := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  set H₁ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
  rw [hessianOpNorm_def, hessianCLM_logisticLoss x y hy θ, clmLpOpNorm_smul hp1 hq1,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine (mul_le_mul_of_nonneg_left (clmLpOpNorm_sum_le hp1 hq1 _ _) (by positivity)).trans ?_
  have hsum : ∑ i : Fin n, clmLpOpNorm p q
      (((1 + Real.exp (-(y i * ⟪x i, θ⟫)))⁻¹ * (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹) •
        rankOneCLM (x i) (x i)) ≤
      ∑ i : Fin n, (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹ * H₁ := Finset.sum_le_sum fun i hi ↦ by
    rw [clmLpOpNorm_smul hp1 hq1, abs_of_pos (by positivity), clmLpOpNorm_rankOne_self hpq]
    have hinv1 : (1 + Real.exp (-(y i * ⟪x i, θ⟫)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(y i * ⟪x i, θ⟫))])
    have hxi : (lpNorm q (x i)) ^ 2 ≤ H₁ := Finset.le_sup' (fun j ↦ (lpNorm q (x j)) ^ 2) hi
    exact (mul_le_mul (mul_le_of_le_one_left (by positivity) hinv1) hxi (sq_nonneg _)
      (by positivity))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by rw [← Finset.sum_mul, logisticSigmoidAvg_def]; ring)

/-- Logistic regression satisfies `(0, max_i ‖x_i‖_q²)`-NUS (`assn:nus`, `prop:logistic`). -/
theorem logisticLoss_isNUS [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) :
    IsNUS p q 0 ((univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2)
      (logisticLoss x y) := by
  set H₁ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
  have hH₁ : 0 ≤ H₁ :=
    (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
  rw [isNUS_iff]
  refine ⟨hpq, le_rfl, hH₁, fun θ ↦ ?_⟩
  rw [zero_add]
  exact (logisticLoss_hessianOpNorm_le_sigmoidAvg hpq x y hy θ).trans
    (mul_le_mul_of_nonneg_left (logisticSigmoidAvg_le_logisticLoss x y θ) hH₁)

/-- Multiplicative Lipschitz stability of `logisticSigmoidAvg` under `ℓ_p` perturbations. -/
theorem logisticSigmoidAvg_le_exp_mul [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (θ θ' : EuclideanSpace ℝ ι) :
    logisticSigmoidAvg x y θ' ≤
      Real.exp (Real.sqrt ((univ : Finset (Fin n)).sup' univ_nonempty fun i ↦
        (lpNorm q (x i)) ^ 2) * lpNorm p (θ' - θ)) * logisticSigmoidAvg x y θ := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  set H₁ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
  set R := Real.sqrt H₁ * lpNorm p (θ' - θ)
  have hsum : ∑ i : Fin n, (1 + Real.exp (y i * ⟪x i, θ'⟫))⁻¹ ≤
      Real.exp R * ∑ i : Fin n, (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    set z := y i * ⟪x i, θ⟫
    set z' := y i * ⟪x i, θ'⟫
    have hdiff : z - z' ≤ R := by
      have hsub : z - z' = -y i * ⟪θ' - θ, x i⟫ := by
        dsimp [z, z']; rw [real_inner_comm (x i) (θ' - θ), inner_sub_right]; ring
      calc z - z' ≤ |z - z'| := le_abs_self _
        _ = |⟪θ' - θ, x i⟫| := by
            rw [hsub, abs_mul, abs_neg, abs_eq_one_of_pm_one (hy i), one_mul]
        _ ≤ lpNorm p (θ' - θ) * lpNorm q (x i) := abs_inner_le_lpNorm_mul_lpNorm hpq _ _
        _ ≤ lpNorm p (θ' - θ) * Real.sqrt H₁ := mul_le_mul_of_nonneg_left
            (by rw [← Real.sqrt_sq (lpNorm_nonneg hq1 (x i))]
                exact Real.sqrt_le_sqrt (Finset.le_sup' (fun j ↦ (lpNorm q (x j)) ^ 2) hi))
            (lpNorm_nonneg hp1 _)
        _ = R := mul_comm _ _
    have hexp1 : 1 ≤ Real.exp R :=
      Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg _) (lpNorm_nonneg hp1 _))
    have hexp2 : Real.exp z ≤ Real.exp R * Real.exp z' := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [logisticSigmoidAvg_def, logisticSigmoidAvg_def, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- For linearly separable data (`0 < binaryMargin p x y`), `optVal (logisticLoss x y) = 0`. -/
theorem logisticLoss_optVal_eq_zero [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hsep : 0 < binaryMargin p x y) :
    optVal (logisticLoss x y) = 0 := by
  have hle : ∀ θ : EuclideanSpace ℝ ι, logisticLoss x y θ ≤ expLoss x y θ := fun θ ↦ by
    rw [logisticLoss_def, expLoss_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith [Real.add_one_le_exp (Real.exp (-(y i * ⟪x i, θ⟫)))]
  apply le_antisymm _ (logisticLoss_isNonnegC2 x y).optVal_nonneg
  rw [← expLoss_optVal_eq_zero hp x y hsep, optVal_def (expLoss x y)]
  refine le_ciInf fun θ ↦ ((logisticLoss_isNonnegC2 x y).optVal_le θ).trans (hle θ)

/-- Core gradient lower bound `γ_p · logisticSigmoidAvg x y θ ≤ ‖∇ f(θ)‖_q`. -/
theorem logisticLoss_sigmoidAvg_le_grad_lpNorm [NeZero n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    binaryMargin p x y * logisticSigmoidAvg x y θ ≤ lpNorm q (gradient (logisticLoss x y) θ) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  refine mul_le_of_forall_sub_pos_mul_le (logisticSigmoidAvg_nonneg x y θ)
    (lpNorm_nonneg hq1 _) fun ε hε ↦ ?_
  obtain ⟨u, hu_norm, hu_margin⟩ := exists_unit_lpNorm_margin_gt hp1 x y hε
  have hdual : ⟪-u, gradient (logisticLoss x y) θ⟫ ≤ lpNorm q (gradient (logisticLoss x y) θ) :=
    (inner_le_lpNorm_mul_lpNorm hpq (-u) _).trans
      (mul_le_of_le_one_left (lpNorm_nonneg hq1 _) (by rwa [lpNorm_neg p hp1]))
  refine le_trans ?_ hdual
  rw [gradient_logisticLoss, inner_smul_right, inner_sum, logisticSigmoidAvg_def,
    mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [inner_smul_right, inner_neg_left, real_inner_comm (x i) u]
  linarith [mul_le_mul_of_nonneg_right (hu_margin i).le
    (by positivity : 0 ≤ (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹)]

/-- Separable logistic regression satisfies `(0, H₁ / γ_p)`-GNUS (`assn:gnus`). -/
theorem logisticLoss_isGNUS [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (hsep : 0 < binaryMargin p x y) :
    IsGNUS p q 0
      (((univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2) /
        binaryMargin p x y) (logisticLoss x y) := by
  set H₁ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
  have hH₁ : 0 ≤ H₁ :=
    (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
  rw [isGNUS_iff]
  refine ⟨hpq, le_rfl, div_nonneg hH₁ hsep.le, fun θ ↦ ?_⟩
  rw [zero_add]
  calc hessianOpNorm p q (logisticLoss x y) θ
      ≤ H₁ * logisticSigmoidAvg x y θ := logisticLoss_hessianOpNorm_le_sigmoidAvg hpq x y hy θ
    _ = (H₁ / binaryMargin p x y) * (binaryMargin p x y * logisticSigmoidAvg x y θ) := by
        field_simp [hsep.ne']
    _ ≤ (H₁ / binaryMargin p x y) * lpNorm q (gradient (logisticLoss x y) θ) :=
        mul_le_mul_of_nonneg_left (logisticLoss_sigmoidAvg_le_grad_lpNorm hpq x y θ)
          (div_nonneg hH₁ hsep.le)

/-- `prop:logistic`, Part 1 (`f(θ) ≤ ln 2 / n`, `Appendix/Examples.tex:49-63`). -/
theorem logisticLoss_grad_lower_small [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hsep : 0 < binaryMargin p x y)
    {θ : EuclideanSpace ℝ ι} (hsmall : logisticLoss x y θ ≤ Real.log 2 / n) :
    (binaryMargin p x y / 2) * (logisticLoss x y θ - optVal (logisticLoss x y)) ≤
      lpNorm q (gradient (logisticLoss x y) θ) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  rw [logisticLoss_optVal_eq_zero hp1 x y hsep, sub_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_le : ∑ i : Fin n, Real.log (1 + Real.exp (-(y i * ⟪x i, θ⟫))) ≤ Real.log 2 := by
    rwa [logisticLoss_def, inv_mul_le_iff₀ hn_pos, mul_div_cancel₀ _ hn_pos.ne'] at hsmall
  have hloss_le : logisticLoss x y θ ≤ 2 * logisticSigmoidAvg x y θ := by
    rw [logisticLoss_def, logisticSigmoidAvg_def, mul_left_comm (2 : ℝ) (n : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set u : ℝ := Real.exp (-(y i * ⟪x i, θ⟫))
    have hu1 : (0 : ℝ) < 1 + u := by positivity
    have hlog_i : Real.log (1 + u) ≤ Real.log 2 :=
      (Finset.single_le_sum (f := fun j ↦ Real.log (1 + Real.exp (-(y j * ⟪x j, θ⟫))))
        (fun j _ ↦ Real.log_nonneg (by linarith [Real.exp_pos (-(y j * ⟪x j, θ⟫))]))
        (mem_univ i)).trans hsum_le
    have hexp := Real.exp_le_exp.mpr hlog_i
    rw [Real.exp_log hu1, Real.exp_log two_pos] at hexp
    have hlog_u : Real.log (1 + u) ≤ u :=
      (Real.log_le_iff_le_exp hu1).mpr (by linarith [Real.add_one_le_exp u])
    rw [← exp_neg_div_one_add_exp_neg, mul_div_assoc', le_div_iff₀ hu1]
    have hu0 : (0 : ℝ) ≤ u := Real.exp_nonneg _
    nlinarith
  exact ((mul_le_mul_of_nonneg_left hloss_le (half_pos hsep).le).trans_eq (by ring)).trans
    (logisticLoss_sigmoidAvg_le_grad_lpNorm hpq x y θ)

/-- `prop:logistic`, Part 2 (`f(θ) > ln 2 / n`, `Appendix/Examples.tex:64-73`). -/
theorem logisticLoss_grad_lower_large [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (hsep : 0 < binaryMargin p x y)
    {θ : EuclideanSpace ℝ ι} (hlarge : Real.log 2 / n < logisticLoss x y θ) :
    binaryMargin p x y / (3 * (n : ℝ)) ≤ lpNorm q (gradient (logisticLoss x y) θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let u : Fin n → ℝ := fun i ↦ Real.exp (-(y i * ⟪x i, θ⟫))
  let S : ℝ := ∑ j : Fin n, u j
  have hlog2_lt_S : Real.log 2 < S := by
    have hsum_gt : Real.log 2 < ∑ i : Fin n, Real.log (1 + u i) := by
      rwa [logisticLoss_def, lt_inv_mul_iff₀ hn_pos, mul_div_cancel₀ _ hn_pos.ne'] at hlarge
    exact hsum_gt.trans_le (Finset.sum_le_sum fun i _ ↦
      (Real.log_le_iff_le_exp (by dsimp [u]; positivity)).mpr
        (by linarith [Real.add_one_le_exp (u i)]))
  have htwo_log2 : 1 ≤ 2 * Real.log 2 := by
    have hhalf := Real.add_one_le_exp (-1 / 2 : ℝ)
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp1 : Real.exp 1 ≤ Real.exp (Real.log 2 + Real.log 2) := by
      rw [(by norm_num : (1 : ℝ) = 1 / 2 + 1 / 2), Real.exp_add, Real.exp_add,
        Real.exp_log two_pos]
      nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
    linarith [Real.exp_le_exp.mp hexp1]
  have hS_pos : 0 < 1 + S := by linarith [Real.log_pos one_lt_two, hlog2_lt_S]
  have hthird_le : (3 : ℝ)⁻¹ ≤ ∑ i : Fin n, (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹ := by
    calc (3 : ℝ)⁻¹ ≤ S / (1 + S) := by
          rw [inv_eq_one_div, div_le_div_iff₀ three_pos hS_pos]; linarith
      _ = ∑ i : Fin n, u i / (1 + S) := by rw [← Finset.sum_div univ u (1 + S)]
      _ ≤ ∑ i : Fin n, (1 + Real.exp (y i * ⟪x i, θ⟫))⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          rw [← exp_neg_div_one_add_exp_neg]
          have hui_le_S : u i ≤ S :=
            Finset.single_le_sum (f := u) (fun j _ ↦ Real.exp_nonneg _) (mem_univ i)
          exact div_le_div_of_nonneg_left (Real.exp_nonneg _)
            ((Real.exp_pos (-(y i * ⟪x i, θ⟫))).trans (by linarith)) (by linarith)
  have havg : (3 * (n : ℝ))⁻¹ ≤ logisticSigmoidAvg x y θ := by
    rw [logisticSigmoidAvg_def, mul_inv, mul_comm (3 : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left hthird_le (by positivity)
  exact (div_eq_mul_inv (binaryMargin p x y) (3 * (n : ℝ)) ▸
    mul_le_mul_of_nonneg_left havg hsep.le).trans
      (logisticLoss_sigmoidAvg_le_grad_lpNorm hpq x y θ)

end LogisticLoss

/-! ### Proposition 3: Multi-armed bandit softmax policy gradient (`prop:bandits`) -/

section Bandits

variable {K : ℕ}

/-- Softmax policy-gradient weight vector `w_j = π_θ(j) (r_j - ⟪π_θ, r⟫)` (`G_θ r` in
`Appendix/Examples.tex:90`). -/
noncomputable def banditWeight (r : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  let π := (univ : Finset (Fin K)).softmax θ.ofLp
  WithLp.toLp 2 fun j ↦ π j * (r j - ∑ b : Fin K, π b * r b)

theorem banditWeight_def (r : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    banditWeight r θ =
      let π := (univ : Finset (Fin K)).softmax θ.ofLp
      WithLp.toLp 2 fun j ↦ π j * (r j - ∑ b : Fin K, π b * r b) := by rfl

@[simp]
theorem banditWeight_ofLp (r : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    (banditWeight r θ).ofLp j =
      (univ : Finset (Fin K)).softmax θ.ofLp j *
        (r j - ∑ b : Fin K, (univ : Finset (Fin K)).softmax θ.ofLp b * r b) := by rfl

/-- `banditLoss` is `C²` and non-negative everywhere (`assn:non-negative`, `prop:bandits`). -/
theorem banditLoss_isNonnegC2 [NeZero K] (r : Fin K → ℝ) :
    IsNonnegC2 (banditLoss r) := by
  rw [isNonnegC2_iff]
  refine ⟨?_, fun θ ↦ ?_⟩
  · let coord : Fin K → EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
      fun a ↦ innerSL ℝ (EuclideanSpace.single a (1 : ℝ))
    have hcoord : ∀ (a : Fin K) (θ : EuclideanSpace ℝ (Fin K)), coord a θ = θ.ofLp a :=
      fun a θ ↦ by simp [coord, PiLp.inner_apply]
    have hfun : banditLoss r = fun θ : EuclideanSpace ℝ (Fin K) ↦
        (univ : Finset (Fin K)).sup' univ_nonempty r -
          ∑ a : Fin K, (Real.exp (coord a θ) / ∑ b : Fin K, Real.exp (coord b θ)) * r a := by
      ext θ; simp [banditLoss_def, Finset.softmax_apply, hcoord]
    rw [hfun]
    refine contDiff_const.sub (ContDiff.sum fun a _ ↦ ?_)
    refine (ContDiff.div (coord a).contDiff.exp
      (ContDiff.sum fun b _ ↦ (coord b).contDiff.exp) fun θ ↦ ?_).mul contDiff_const
    simpa [hcoord] using (Finset.sum_exp_pos univ_nonempty θ.ofLp).ne'
  · rw [banditLoss_def, sub_nonneg]
    have hsum : ∑ a : Fin K, (univ : Finset (Fin K)).softmax θ.ofLp a * r a ≤
        ∑ a : Fin K, (univ : Finset (Fin K)).softmax θ.ofLp a *
          (univ : Finset (Fin K)).sup' univ_nonempty r :=
      Finset.sum_le_sum fun a ha ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' r ha) (Finset.softmax_nonneg _ _ a)
    exact hsum.trans_eq (by rw [← Finset.sum_mul, Finset.sum_softmax univ_nonempty, one_mul])

/-- The optimal value of `banditLoss r` is `0` (`prop:bandits`). -/
theorem banditLoss_optVal_eq_zero [NeZero K] (r : Fin K → ℝ) :
    optVal (banditLoss r) = 0 := by
  refine optVal_eq_zero_of_nonnegC2 (banditLoss_isNonnegC2 r) fun ε hε ↦ ?_
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_sup' univ_nonempty r
  let M := ∑ a : Fin K, (r aStar - r a)
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun a ha ↦ sub_nonneg.mpr (haStar ▸ Finset.le_sup' r ha)
  let δ := min (ε / (M + 1)) 1
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith)) zero_lt_one
  let R := -Real.log δ
  let θR : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun a ↦ if a = aStar then R else 0
  refine ⟨θR, ?_⟩
  have hgap : banditLoss r θR =
      ∑ a : Fin K, (univ : Finset (Fin K)).softmax θR.ofLp a * (r aStar - r a) := by
    rw [banditLoss_def, haStar]
    have h1 : r aStar = ∑ a : Fin K, (univ : Finset (Fin K)).softmax θR.ofLp a * r aStar := by
      rw [← Finset.sum_mul, Finset.sum_softmax univ_nonempty, one_mul]
    conv_lhs => enter [1]; rw [h1]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hZ : Real.exp R ≤ ∑ b : Fin K, Real.exp (θR.ofLp b) := by
    simpa [θR] using Finset.single_le_sum (fun b _ ↦ Real.exp_nonneg (θR.ofLp b)) (mem_univ aStar)
  have hsum : ∑ a : Fin K, (univ : Finset (Fin K)).softmax θR.ofLp a * (r aStar - r a) ≤
      ∑ a : Fin K, Real.exp (-R) * (r aStar - r a) := Finset.sum_le_sum fun a ha ↦ by
    by_cases heq : a = aStar
    · subst heq; simp
    · refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (haStar ▸ Finset.le_sup' r ha))
      have ha0 : θR.ofLp a = 0 := by simp [θR, heq]
      rw [Finset.softmax_apply, ha0, Real.exp_zero, Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (Real.exp_pos R) hZ
  rw [hgap]
  calc ∑ a : Fin K, (univ : Finset (Fin K)).softmax θR.ofLp a * (r aStar - r a)
      ≤ Real.exp (-R) * M := by rw [← Finset.mul_sum] at hsum; exact hsum
    _ = δ * M := by simp [R, Real.exp_log hδ_pos]
    _ ≤ (ε / (M + 1)) * (M + 1) :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hM_nonneg).trans
          (mul_le_mul_of_nonneg_left (by linarith) (div_pos hε (by linarith)).le)
    _ = ε := div_mul_cancel₀ ε (by linarith)

private theorem hasFDerivAt_softmax_apply [NeZero K] (θ : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    let π := (univ : Finset (Fin K)).softmax θ.ofLp
    let coord : Fin K → EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
      fun a ↦ innerSL ℝ (EuclideanSpace.single a (1 : ℝ))
    HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin K) ↦ (univ : Finset (Fin K)).softmax θ'.ofLp j)
      (π j • (coord j - innerSL ℝ (WithLp.toLp 2 π))) θ := by
  intro π coord
  have hcoord : ∀ (a : Fin K) (x : EuclideanSpace ℝ (Fin K)), coord a x = x.ofLp a :=
    fun a x ↦ by simp [coord, PiLp.inner_apply]
  have hnum : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin K) ↦ Real.exp (θ'.ofLp j))
      (Real.exp (θ.ofLp j) • coord j) θ := by
    simpa [Function.comp_def, hcoord] using
      (Real.hasDerivAt_exp (coord j θ)).comp_hasFDerivAt θ (coord j).hasFDerivAt
  have hden : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin K) ↦ ∑ b : Fin K, Real.exp (θ'.ofLp b))
      (∑ b : Fin K, Real.exp (θ.ofLp b) • coord b) θ :=
    hasFDerivAt_fun_sum fun b _ ↦ by
      simpa [Function.comp_def, hcoord] using
        (Real.hasDerivAt_exp (coord b θ)).comp_hasFDerivAt θ (coord b).hasFDerivAt
  have hZ_pos : 0 < ∑ b : Fin K, Real.exp (θ.ofLp b) := Finset.sum_exp_pos univ_nonempty θ.ofLp
  have hinv := (hasDerivAt_inv hZ_pos.ne').comp_hasFDerivAt θ hden
  have hdiv := hnum.mul hinv
  have hfun : ((fun θ' : EuclideanSpace ℝ (Fin K) ↦ Real.exp (θ'.ofLp j)) *
      (Inv.inv ∘ fun θ' : EuclideanSpace ℝ (Fin K) ↦ ∑ b : Fin K, Real.exp (θ'.ofLp b))) =
      fun θ' ↦ (univ : Finset (Fin K)).softmax θ'.ofLp j := by
    ext θ'; simp [Finset.softmax_apply, div_eq_mul_inv]
  rw [hfun] at hdiv
  refine hdiv.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, sum_apply, Function.comp_apply,
    hcoord, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    π, Finset.softmax_apply]
  have hZ_ne : ∑ b : Fin K, Real.exp (θ.ofLp b) ≠ 0 := hZ_pos.ne'
  have hS : ∑ x : Fin K, v.ofLp x * (Real.exp (θ.ofLp x) / ∑ b : Fin K, Real.exp (θ.ofLp b)) =
      (∑ b : Fin K, Real.exp (θ.ofLp b))⁻¹ * ∑ x : Fin K, Real.exp (θ.ofLp x) * v.ofLp x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring
  rw [hS]; field_simp [hZ_ne]; rw [Finset.sum_mul]; ring

private theorem hasFDerivAt_expectedReward [NeZero K] (r : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin K) ↦
        ∑ a : Fin K, (univ : Finset (Fin K)).softmax θ'.ofLp a * r a)
      (innerSL ℝ (banditWeight r θ)) θ := by
  have hsum := hasFDerivAt_fun_sum (s := (univ : Finset (Fin K))) fun a _ ↦
    (hasFDerivAt_softmax_apply θ a).mul_const (r a)
  refine hsum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sum_apply, smul_apply, sub_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, PiLp.single_apply, banditWeight_ofLp, smul_eq_mul]
  have hcoord : ∀ a : Fin K, ∑ x : Fin K, v.ofLp x * (if x = a then (1 : ℝ) else 0) = v.ofLp a :=
    fun a ↦ by simp
  simp_rw [hcoord]
  set π := (univ : Finset (Fin K)).softmax θ.ofLp
  have hS : (∑ a : Fin K, r a * (π a * (v.ofLp a - ∑ b : Fin K, v.ofLp b * π b))) =
      ∑ a : Fin K, (v.ofLp a * (π a * r a) - (π a * r a) * ∑ b : Fin K, v.ofLp b * π b) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hR : (∑ b : Fin K, v.ofLp b * (π b * (r b - ∑ a : Fin K, π a * r a))) =
      ∑ b : Fin K, (v.ofLp b * (π b * r b) - (v.ofLp b * π b) * ∑ a : Fin K, π a * r a) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hR, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Exact gradient formula `∇ (banditLoss r)(θ) = -banditWeight r θ`
(`eq:pg-grad-inter-1`, `Appendix/Examples.tex:81`). -/
theorem banditLoss_gradient [NeZero K] (r : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    gradient (banditLoss r) θ = -banditWeight r θ := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_)
  have hfun : banditLoss r = fun θ' : EuclideanSpace ℝ (Fin K) ↦
      (univ : Finset (Fin K)).sup' univ_nonempty r -
        ∑ a : Fin K, (univ : Finset (Fin K)).softmax θ'.ofLp a * r a := by
    ext θ'; exact banditLoss_def r θ'
  rw [hfun]
  exact ((hasFDerivAt_const _ θ).sub (hasFDerivAt_expectedReward r θ)).congr_fderiv
    (by ext v; simp)

private noncomputable def diagCLM (w : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ w.ofLp j * v.ofLp j
      map_add' := fun u v ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }

@[simp]
private theorem diagCLM_ofLp (w v : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    (diagCLM w v).ofLp j = w.ofLp j * v.ofLp j := by rfl

private theorem hessianCLM_banditLoss [NeZero K] (r : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    let πVec : EuclideanSpace ℝ (Fin K) :=
      WithLp.toLp 2 ((univ : Finset (Fin K)).softmax θ.ofLp)
    let w := banditWeight r θ
    hessianCLM (banditLoss r) θ =
      -diagCLM w + rankOneCLM w πVec + rankOneCLM πVec w := by
  intro πVec w
  rw [hessianCLM_def]
  have hgrad : gradient (banditLoss r) = fun θ' ↦ -banditWeight r θ' := by
    ext θ' j; simp [banditLoss_gradient]
  rw [hgrad]
  refine HasFDerivAt.fderiv ?_
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro j
  rw [hasFDerivWithinAt_univ]
  have hneg := ((hasFDerivAt_softmax_apply θ j).mul
    ((hasFDerivAt_const (r j) θ).sub (hasFDerivAt_expectedReward r θ))).neg
  have hfun : (fun x : EuclideanSpace ℝ (Fin K) ↦ (-banditWeight r x).ofLp j) =
      -((fun x ↦ (univ : Finset (Fin K)).softmax x.ofLp j) *
        ((fun _ ↦ r j) - fun x ↦ ∑ a : Fin K, (univ : Finset (Fin K)).softmax x.ofLp a * r a)) := by
    ext x; rfl
  rw [hfun]
  refine hneg.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [neg_apply, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.single_apply, diagCLM_ofLp, rankOneCLM_apply, PiLp.add_apply, PiLp.neg_apply,
    PiLp.smul_apply, banditWeight_ofLp, smul_eq_mul, πVec, w]
  have hcoord : ∑ x : Fin K, v.ofLp x * (if x = j then (1 : ℝ) else 0) = v.ofLp j := by simp
  rw [hcoord]
  set π := (univ : Finset (Fin K)).softmax θ.ofLp
  set Rbar := ∑ b : Fin K, π b * r b
  change -(π j * (0 - ∑ x : Fin K, v.ofLp x * (π x * (r x - Rbar))) +
      (r j - Rbar) * (π j * (v.ofLp j - ∑ x : Fin K, v.ofLp x * π x))) =
    -(π j * (r j - Rbar) * v.ofLp j) +
      (∑ x : Fin K, v.ofLp x * π x) * (π j * (r j - Rbar)) +
      (∑ x : Fin K, v.ofLp x * (π x * (r x - Rbar))) * π j
  ring

/-- `ℓ_1` bound `‖w‖_1 ≤ 2 f(θ)` on `banditWeight r θ` (`Appendix/Examples.tex:125-129`). -/
theorem banditWeight_lpNorm_one_le [NeZero K] (r : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    lpNorm 1 (banditWeight r θ) ≤ 2 * banditLoss r θ := by
  set π := (univ : Finset (Fin K)).softmax θ.ofLp
  set rStar := (univ : Finset (Fin K)).sup' univ_nonempty r
  have hf_nonneg : 0 ≤ banditLoss r θ := (banditLoss_isNonnegC2 r).nonneg θ
  rw [lpNorm_one]
  have hle : ∑ a : Fin K, |(banditWeight r θ).ofLp a| ≤
      ∑ a : Fin K, π a * ((rStar - r a) + banditLoss r θ) := Finset.sum_le_sum fun a ha ↦ by
    rw [banditWeight_ofLp, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ a)]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.softmax_nonneg _ _ a)
    have hsplit : r a - ∑ b : Fin K, π b * r b = (r a - rStar) + banditLoss r θ := by
      rw [banditLoss_def]; ring
    have hra : r a ≤ rStar := Finset.le_sup' r ha
    calc |r a - ∑ b : Fin K, π b * r b| ≤ |r a - rStar| + |banditLoss r θ| :=
          hsplit ▸ abs_add_le _ _
      _ = (rStar - r a) + banditLoss r θ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hra), abs_of_nonneg hf_nonneg]
  have hπ_sum : ∑ a : Fin K, π a = 1 := Finset.sum_softmax univ_nonempty θ.ofLp
  refine hle.trans_eq ?_
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hπ_sum, one_mul, banditLoss_def]
  ring

private theorem hessianOpNorm_banditLoss_top_one_le [NeZero K] (r : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    hessianOpNorm ∞ 1 (banditLoss r) θ ≤ 3 * lpNorm 1 (banditWeight r θ) := by
  set πVec : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 ((univ : Finset (Fin K)).softmax θ.ofLp)
  set w := banditWeight r θ
  have hπ_one : lpNorm 1 πVec = 1 := by
    rw [lpNorm_one]
    exact (Finset.sum_congr rfl fun a _ ↦
      abs_of_nonneg (Finset.softmax_nonneg _ _ a)).trans (Finset.sum_softmax univ_nonempty θ.ofLp)
  have hdiag : clmLpOpNorm ∞ 1 (diagCLM w) ≤ lpNorm 1 w := by
    rw [clmLpOpNorm_le_iff le_top le_rfl]
    intro v hv
    rw [lpNorm_one, lpNorm_one]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [diagCLM_ofLp, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((abs_coord_le_lpNorm le_top v j).trans hv)
  have hconj : (∞ : ℝ≥0∞).HolderConjugate 1 := inferInstance
  have hneg : clmLpOpNorm ∞ 1 (-diagCLM w) = clmLpOpNorm ∞ 1 (diagCLM w) := by
    simpa using clmLpOpNorm_smul le_top le_rfl (-1 : ℝ) (diagCLM w)
  rw [hessianOpNorm_def, hessianCLM_banditLoss r θ]
  have htri := (clmLpOpNorm_add_le le_top le_rfl (-diagCLM w + rankOneCLM w πVec)
    (rankOneCLM πVec w)).trans
      (add_le_add (clmLpOpNorm_add_le le_top le_rfl _ _) le_rfl)
  rw [hneg, clmLpOpNorm_rankOne_eq hconj, clmLpOpNorm_rankOne_eq hconj, hπ_one] at htri
  linarith

/-- `prop:bandits`, `(p, q) = (∞, 1)` (`Appendix/Examples.tex:116-134`). -/
theorem banditLoss_isNUS_top_one [NeZero K] (r : Fin K → ℝ) :
    IsNUS ∞ 1 0 6 (banditLoss r) := by
  rw [isNUS_iff]
  refine ⟨inferInstance, le_rfl, by norm_num, fun θ ↦ ?_⟩
  linarith [hessianOpNorm_banditLoss_top_one_le r θ, banditWeight_lpNorm_one_le r θ]

/-- `prop:bandits`, `(p, q) = (1, ∞)` (`Appendix/Examples.tex:136-139`). -/
theorem banditLoss_isNUS_one_top [NeZero K] (r : Fin K → ℝ) :
    IsNUS 1 ∞ 0 6 (banditLoss r) := by
  rw [isNUS_iff]
  refine ⟨inferInstance, le_rfl, by norm_num, fun θ ↦ ?_⟩
  have h12 : hessianOpNorm 1 ∞ (banditLoss r) θ ≤ hessianOpNorm ∞ 1 (banditLoss r) θ := by
    rw [hessianOpNorm_def, hessianOpNorm_def]; exact clmLpOpNorm_le_top_one le_rfl le_top _
  linarith [h12, hessianOpNorm_banditLoss_top_one_le r θ, banditWeight_lpNorm_one_le r θ]

/-- `prop:bandits`, `(p, q) = (2, 2)` (`Appendix/Examples.tex:101-114`). -/
theorem banditLoss_isNUS_l2 [NeZero K] (r : Fin K → ℝ) :
    IsNUS 2 2 0 24 (banditLoss r) := by
  rw [isNUS_iff]
  refine ⟨inferInstance, le_rfl, by norm_num, fun θ ↦ ?_⟩
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hle : hessianOpNorm 2 2 (banditLoss r) θ ≤ hessianOpNorm ∞ 1 (banditLoss r) θ := by
    rw [hessianOpNorm_def, hessianOpNorm_def]; exact clmLpOpNorm_le_top_one h2 h2 _
  linarith [hle, hessianOpNorm_banditLoss_top_one_le r θ, banditWeight_lpNorm_one_le r θ,
    (banditLoss_isNonnegC2 r).nonneg θ]

/-- `prop:bandits`, non-uniform Łojasiewicz property (`Appendix/Examples.tex:141-144`). -/
theorem banditLoss_isNonUniformLojasiewicz [NeZero K] (r : Fin K → ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {aStar : Fin K} (haStar : r aStar = (univ : Finset (Fin K)).sup' univ_nonempty r) :
    IsNonUniformLojasiewicz q 1
      (fun θ ↦ (univ : Finset (Fin K)).softmax θ.ofLp aStar) (banditLoss r) := by
  rw [isNonUniformLojasiewicz_iff]
  refine ⟨⟨zero_lt_one, le_rfl⟩, fun θ ↦ Finset.softmax_pos univ_nonempty θ.ofLp aStar, fun θ ↦ ?_⟩
  rw [banditLoss_optVal_eq_zero r, sub_zero, Real.rpow_one, banditLoss_gradient r θ,
    lpNorm_neg q hq]
  have hcoord : (univ : Finset (Fin K)).softmax θ.ofLp aStar * banditLoss r θ =
      |(banditWeight r θ).ofLp aStar| := by
    rw [banditWeight_ofLp, haStar, ← banditLoss_def, abs_of_nonneg]
    exact mul_nonneg (Finset.softmax_nonneg _ _ aStar) ((banditLoss_isNonnegC2 r).nonneg θ)
  exact hcoord ▸ abs_coord_le_lpNorm hq (banditWeight r θ) aStar

end Bandits

/-! ### Proposition 4: Two-layer neural networks (`prop:nn`) -/

section TwoLayerNN

variable {n m : ℕ} {ι : Type*} [Fintype ι]

private noncomputable def blockEmbedCLM (j : Fin m) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin m × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun p : Fin m × ι ↦ if p.1 = j then v.ofLp p.2 else 0
      map_add' := fun u v ↦ by ext p; dsimp; split_ifs <;> simp
      map_smul' := fun c u ↦ by ext p; dsimp; split_ifs <;> simp }

@[simp]
private theorem blockEmbedCLM_ofLp (j : Fin m) (v : EuclideanSpace ℝ ι) (p : Fin m × ι) :
    (blockEmbedCLM j v).ofLp p = if p.1 = j then v.ofLp p.2 else 0 := by rfl

private theorem inner_blockEmbedCLM_left (j : Fin m) (v : EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ (Fin m × ι)) : ⟪blockEmbedCLM j v, u⟫ = ⟪v, blockRow u j⟫ := by
  simp only [PiLp.inner_apply, blockEmbedCLM_ofLp, blockRow_ofLp]
  rw [Fintype.sum_prod_type]
  calc ∑ j' : Fin m, ∑ k : ι, u.ofLp (j', k) * (if j' = j then v.ofLp k else 0)
      = ∑ j' : Fin m, if j' = j then ∑ k : ι, u.ofLp (j', k) * v.ofLp k else 0 := by
        refine Finset.sum_congr rfl fun j' _ ↦ ?_; split_ifs <;> simp
    _ = ∑ k : ι, u.ofLp (j, k) * v.ofLp k := by simp

private theorem inner_blockRow_eq (j : Fin m) (u : EuclideanSpace ℝ (Fin m × ι))
    (z : EuclideanSpace ℝ ι) : ⟪blockRow u j, z⟫ = ⟪blockEmbedCLM j z, u⟫ := by
  rw [real_inner_comm z (blockRow u j), inner_blockEmbedCLM_left]

private theorem lpNorm_blockNorm_eq {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : EuclideanSpace ℝ (Fin m × ι)) :
    lpNorm p (WithLp.toLp 2 fun j : Fin m ↦ lpNorm p (blockRow u j)) = lpNorm p u := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · apply le_antisymm
    · rw [lpNorm_top_le_iff (lpNorm_nonneg le_top u)]; intro j
      rw [WithLp.ofLp_toLp, abs_of_nonneg (lpNorm_nonneg le_top _),
        lpNorm_top_le_iff (lpNorm_nonneg le_top u)]
      intro k; rw [blockRow_ofLp]; exact abs_coord_le_lpNorm le_top u (j, k)
    · rw [lpNorm_top_le_iff (lpNorm_nonneg le_top _)]; rintro ⟨j, k⟩
      calc |u.ofLp (j, k)| = |(blockRow u j).ofLp k| := congrArg abs (blockRow_ofLp u j k).symm
        _ ≤ lpNorm ∞ (blockRow u j) := abs_coord_le_lpNorm le_top (blockRow u j) k
        _ = |(WithLp.toLp 2 fun j' : Fin m ↦ lpNorm ∞ (blockRow u j')).ofLp j| := by
            rw [WithLp.ofLp_toLp, abs_of_nonneg (lpNorm_nonneg le_top _)]
        _ ≤ lpNorm ∞ (WithLp.toLp 2 fun j' : Fin m ↦ lpNorm ∞ (blockRow u j')) :=
            abs_coord_le_lpNorm le_top _ j
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    rw [lpNorm_eq_sum hp_pos, lpNorm_eq_sum hp_pos]; congr 1
    have hrow : ∀ j : Fin m,
        |lpNorm p (blockRow u j)| ^ p.toReal = ∑ k : ι, |u.ofLp (j, k)| ^ p.toReal := fun j ↦ by
      rw [abs_of_nonneg (lpNorm_nonneg hp _), lpNorm_eq_sum hp_pos,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [blockRow_ofLp]
    exact (Finset.sum_congr rfl fun j _ ↦ hrow j).trans
      (Fintype.sum_prod_type fun x : Fin m × ι ↦ |u.ofLp x| ^ p.toReal).symm

private theorem lpNorm_blockEmbedCLM {q : ℝ≥0∞} (hq : 1 ≤ q) (j : Fin m)
    (v : EuclideanSpace ℝ ι) : lpNorm q (blockEmbedCLM j v) = lpNorm q v := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · apply le_antisymm
    · rw [lpNorm_top_le_iff (lpNorm_nonneg le_top v)]
      rintro ⟨j', k⟩; simp only [blockEmbedCLM_ofLp]
      split_ifs; · exact abs_coord_le_lpNorm le_top v k
      · simpa using lpNorm_nonneg le_top v
    · rw [lpNorm_top_le_iff (lpNorm_nonneg le_top _)]
      intro k; simpa using abs_coord_le_lpNorm le_top (blockEmbedCLM j v) (j, k)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    rw [lpNorm_eq_sum hq_pos, lpNorm_eq_sum hq_pos]; congr 1
    rw [Fintype.sum_prod_type]
    calc ∑ j' : Fin m, ∑ k : ι, |(blockEmbedCLM j v).ofLp (j', k)| ^ q.toReal
        = ∑ j' : Fin m, if j' = j then ∑ k : ι, |v.ofLp k| ^ q.toReal else 0 := by
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          split_ifs with hj <;> simp [hj, Real.zero_rpow hq_pos.ne']
      _ = ∑ k : ι, |v.ofLp k| ^ q.toReal := by simp

/-- `twoLayerLoss` is `C²` and non-negative everywhere (`assn:non-negative`, `prop:nn`). -/
theorem twoLayerLoss_isNonnegC2 (a : Fin m → ℝ) (σ g : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hσ : ContDiff ℝ 2 σ) (hg : ContDiff ℝ 2 g) (hg_nonneg : ∀ s : ℝ, 0 ≤ g s) :
    IsNonnegC2 (twoLayerLoss a σ g x y) := by
  rw [isNonnegC2_iff]
  refine ⟨?_, fun θ ↦ ?_⟩
  · have hloss : twoLayerLoss a σ g x y = fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        g (y i * ∑ j : Fin m, a j * σ ⟪blockEmbedCLM j (x i), θ⟫) := by
      ext θ; simp [twoLayerLoss_def, twoLayerNet_def, inner_blockRow_eq]
    rw [hloss]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦ hg.comp (contDiff_const.mul
      (ContDiff.sum fun j _ ↦ contDiff_const.mul
        (hσ.comp (innerSL ℝ (blockEmbedCLM j (x i))).contDiff))))
  · rw [twoLayerLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ hg_nonneg _)

private noncomputable def twoLayerNetGrad (a : Fin m → ℝ) (σ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin m × ι)) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (Fin m × ι) :=
  ∑ j : Fin m, (a j * deriv σ ⟪blockRow θ j, z⟫) • blockEmbedCLM j z

private theorem hasGradientAt_twoLayerNet (a : Fin m → ℝ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (θ : EuclideanSpace ℝ (Fin m × ι)) (z : EuclideanSpace ℝ ι) :
    HasGradientAt (fun θ' ↦ twoLayerNet a σ θ' z) (twoLayerNetGrad a σ θ z) θ := by
  have hfun : (fun θ' ↦ twoLayerNet a σ θ' z) =
      fun θ' ↦ ∑ j : Fin m, a j * σ ⟪blockEmbedCLM j z, θ'⟫ := by
    ext θ'; simp [twoLayerNet_def, inner_blockRow_eq]
  rw [hfun, twoLayerNetGrad]
  refine hasGradientAt_sum fun j _ ↦ ?_
  have hcomp := hasGradientAt_const_mul (a j)
    (hasGradientAt_comp_hasDerivAt
      (hasGradientAt_inner_const_left (blockEmbedCLM j z) θ) (hσ _).hasDerivAt)
  simpa [Function.comp_def, smul_smul, inner_blockRow_eq] using hcomp

private theorem gradient_twoLayerLoss (a : Fin m → ℝ) {σ g : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hg : Differentiable ℝ g)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin m × ι)) :
    gradient (twoLayerLoss a σ g x y) θ = (n : ℝ)⁻¹ • ∑ i : Fin n,
      (deriv g (y i * twoLayerNet a σ θ (x i)) * y i) • twoLayerNetGrad a σ θ (x i) := by
  refine HasGradientAt.gradient ?_
  have hfun : twoLayerLoss a σ g x y =
      fun θ' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (y i * twoLayerNet a σ θ' (x i)) := by
    ext θ'; exact twoLayerLoss_def a σ g x y θ'
  rw [hfun]
  refine hasGradientAt_const_mul (n : ℝ)⁻¹ (hasGradientAt_sum fun i _ ↦ ?_)
  have hscaled := hasGradientAt_const_mul (y i) (hasGradientAt_twoLayerNet a hσ θ (x i))
  simpa [Function.comp_def, smul_smul] using
    hasGradientAt_comp_hasDerivAt hscaled (hg (y i * twoLayerNet a σ θ (x i))).hasDerivAt

private theorem lpNorm_twoLayerNetGrad_le {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (a : Fin m → ℝ) {σ : ℝ → ℝ} {α₂ : ℝ} (hσ'_upper : ∀ t : ℝ, |deriv σ t| ≤ α₂)
    (θ : EuclideanSpace ℝ (Fin m × ι)) (z : EuclideanSpace ℝ ι) :
    lpNorm q (twoLayerNetGrad a σ θ z) ≤
      α₂ * lpNorm q (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)) * lpNorm q z := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hα₂ : 0 ≤ α₂ := (abs_nonneg _).trans (hσ'_upper 0)
  set aVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 a
  refine lpNorm_le_of_forall_inner_le hpq fun u hu ↦ ?_
  rw [twoLayerNetGrad, inner_sum]
  let bVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ lpNorm p (blockRow u j)
  have hb_norm : lpNorm p bVec ≤ 1 := by rwa [lpNorm_blockNorm_eq hp1 u]
  have hsum : ∑ j : Fin m, ⟪u, (a j * deriv σ ⟪blockRow θ j, z⟫) • blockEmbedCLM j z⟫ ≤
      α₂ * lpNorm q z * ∑ j : Fin m, |a j| * bVec.ofLp j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [inner_smul_right, real_inner_comm (blockEmbedCLM j z) u, inner_blockEmbedCLM_left]
    have h1 : a j * deriv σ ⟪blockRow θ j, z⟫ * ⟪z, blockRow u j⟫ ≤
        |a j| * α₂ * (lpNorm p (blockRow u j) * lpNorm q z) :=
      calc a j * deriv σ ⟪blockRow θ j, z⟫ * ⟪z, blockRow u j⟫
          ≤ |a j| * |deriv σ ⟪blockRow θ j, z⟫| * |⟪blockRow u j, z⟫| := by
            simpa [abs_mul, real_inner_comm z] using
              le_abs_self (a j * deriv σ ⟪blockRow θ j, z⟫ * ⟪z, blockRow u j⟫)
        _ ≤ |a j| * α₂ * (lpNorm p (blockRow u j) * lpNorm q z) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hσ'_upper _) (abs_nonneg _))
              (abs_inner_le_lpNorm_mul_lpNorm hpq (blockRow u j) z) (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) hα₂)
    exact h1.trans_eq (by dsimp [bVec]; ring)
  let absA : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ |a j|
  have hholder : ∑ j : Fin m, |a j| * bVec.ofLp j ≤ lpNorm q aVec := by
    have hinner : ∑ j : Fin m, |a j| * bVec.ofLp j = ⟪bVec, absA⟫ := by
      simp [PiLp.inner_apply, absA]
    rw [hinner, ← lpNorm_abs_eq hq1 aVec]
    exact (inner_le_lpNorm_mul_lpNorm hpq bVec absA).trans
      (mul_le_of_le_one_left (lpNorm_nonneg hq1 absA) hb_norm)
  exact hsum.trans
    ((mul_le_mul_of_nonneg_left hholder (mul_nonneg hα₂ (lpNorm_nonneg hq1 z))).trans_eq (by ring))

/-- `prop:nn`, non-uniform smoothness (`Appendix/Examples.tex:151-170`). -/
theorem twoLayerLoss_isNUS [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (a : Fin m → ℝ) (σ g : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    {M α₂ c₂ c₂' : ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (hσ : ContDiff ℝ 2 σ) (hg : ContDiff ℝ 2 g) (hc₂ : 0 ≤ c₂) (hc₂' : 0 ≤ c₂')
    (hσ'' : ∀ t : ℝ, |deriv (deriv σ) t| ≤ M) (hσ'_upper : ∀ t : ℝ, |deriv σ t| ≤ α₂)
    (hg_nonneg : ∀ s : ℝ, 0 ≤ g s) (hg'_upper : ∀ s : ℝ, |deriv g s| ≤ c₂ * g s)
    (hg'' : ∀ s : ℝ, |deriv (deriv g) s| ≤ c₂' * g s) :
    let aVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 a
    IsNUS p q 0 ((c₂ * M * lpNorm 1 aVec + c₂' * α₂ ^ 2 * (lpNorm q aVec) ^ 2) *
      (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2)
      (twoLayerLoss a σ g x y) := by
  intro aVec
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hM : 0 ≤ M := (abs_nonneg _).trans (hσ'' 0)
  have hα₂ : 0 ≤ α₂ := (abs_nonneg _).trans (hσ'_upper 0)
  have hσ_diff : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hσ'_diff : Differentiable ℝ (deriv σ) := hσ.differentiable_deriv_two
  have hg'_diff : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  set Xmax := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
  have hXmax : 0 ≤ Xmax :=
    (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
  have ha1 : 0 ≤ lpNorm 1 aVec := lpNorm_nonneg le_rfl aVec
  rw [isNUS_iff]
  refine ⟨hpq, le_rfl, by positivity, fun θ ↦ ?_⟩
  rw [zero_add, hessianOpNorm_def, hessianCLM_def]
  have hgrad : gradient (twoLayerLoss a σ g x y) = fun θ' ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
      (deriv g (y i * twoLayerNet a σ θ' (x i)) * y i) • twoLayerNetGrad a σ θ' (x i) := by
    ext θ' p'; simp [gradient_twoLayerLoss a hσ_diff hg_diff x y θ']
  rw [hgrad]
  let ΦHess : Fin n → EuclideanSpace ℝ (Fin m × ι) →L[ℝ] EuclideanSpace ℝ (Fin m × ι) := fun i ↦
    ∑ j : Fin m, (a j * deriv (deriv σ) ⟪blockRow θ j, x i⟫) •
      rankOneCLM (blockEmbedCLM j (x i)) (blockEmbedCLM j (x i))
  let Hi : Fin n → EuclideanSpace ℝ (Fin m × ι) →L[ℝ] EuclideanSpace ℝ (Fin m × ι) := fun i ↦
    let si := y i * twoLayerNet a σ θ (x i)
    let Ψi := twoLayerNetGrad a σ θ (x i)
    (deriv g si * y i) • ΦHess i + deriv (deriv g) si • rankOneCLM Ψi Ψi
  have hΦ : ∀ i : Fin n, HasFDerivAt (fun θ' ↦ twoLayerNetGrad a σ θ' (x i)) (ΦHess i) θ :=
    fun i ↦ by
      have hrew : (fun θ' ↦ twoLayerNetGrad a σ θ' (x i)) = fun θ' ↦
          ∑ j : Fin m, deriv σ (1 * ⟪blockEmbedCLM j (x i), θ'⟫) •
            (a j • blockEmbedCLM j (x i)) := by
        ext θ' p'; simp [twoLayerNetGrad, inner_blockRow_eq, smul_smul, mul_comm]
      rw [hrew]
      refine hasFDerivAt_fun_sum fun j _ ↦ ?_
      have hd := (hσ'_diff (1 * ⟪blockEmbedCLM j (x i), θ⟫)).hasDerivAt
      refine (hasFDerivAt_scalar_mul_inner_smul 1 (blockEmbedCLM j (x i)) θ
        (a j • blockEmbedCLM j (x i)) hd).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [smul_apply, rankOneCLM_apply, inner_blockRow_eq, one_mul, smul_smul]
      congr 1; ring
  have hfderiv : HasFDerivAt (fun θ' ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
      (deriv g (y i * twoLayerNet a σ θ' (x i)) * y i) • twoLayerNetGrad a σ θ' (x i))
      ((n : ℝ)⁻¹ • ∑ i : Fin n, Hi i) θ := by
    refine (hasFDerivAt_fun_sum fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
    have hsi : HasFDerivAt (fun θ' ↦ y i * twoLayerNet a σ θ' (x i))
        (innerSL ℝ (y i • twoLayerNetGrad a σ θ (x i))) θ :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_const_mul (y i) (hasGradientAt_twoLayerNet a hσ_diff θ (x i)))
    have hφ := ((hg'_diff _).hasDerivAt.comp_hasFDerivAt θ hsi).mul_const (y i)
    refine (hφ.smul (hΦ i)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u ↦ ?_
    dsimp [Hi]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, rankOneCLM_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_smul]
    congr 1; congr 1
    have hy2 := sq_eq_one_of_pm_one (hy i)
    linear_combination deriv (deriv g) (y i * twoLayerNet a σ θ (x i)) *
      ⟪twoLayerNetGrad a σ θ (x i), u⟫ * hy2
  rw [hfderiv.fderiv, clmLpOpNorm_smul hp1 hq1, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine (mul_le_mul_of_nonneg_left (clmLpOpNorm_sum_le hp1 hq1 _ _) (by positivity)).trans ?_
  have hsum : ∑ i : Fin n, clmLpOpNorm p q (Hi i) ≤ ∑ i : Fin n,
      ((c₂ * M * lpNorm 1 aVec + c₂' * α₂ ^ 2 * (lpNorm q aVec) ^ 2) * Xmax) *
        g (y i * twoLayerNet a σ θ (x i)) := Finset.sum_le_sum fun i hi ↦ by
    set si := y i * twoLayerNet a σ θ (x i); set Ψi := twoLayerNetGrad a σ θ (x i)
    have hxi_sq : (lpNorm q (x i)) ^ 2 ≤ Xmax := Finset.le_sup' (fun k ↦ (lpNorm q (x k)) ^ 2) hi
    have hΦ_le : clmLpOpNorm p q (ΦHess i) ≤ M * lpNorm 1 aVec * Xmax := by
      refine (clmLpOpNorm_sum_le hp1 hq1 _ _).trans ?_
      have hs : ∑ j : Fin m, clmLpOpNorm p q ((a j * deriv (deriv σ) ⟪blockRow θ j, x i⟫) •
          rankOneCLM (blockEmbedCLM j (x i)) (blockEmbedCLM j (x i))) ≤
          ∑ j : Fin m, |a j| * M * Xmax := Finset.sum_le_sum fun j _ ↦ by
        rw [clmLpOpNorm_smul hp1 hq1, abs_mul, clmLpOpNorm_rankOne_self hpq,
          lpNorm_blockEmbedCLM hq1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hσ'' _) (abs_nonneg _)) hxi_sq
          (sq_nonneg _) (mul_nonneg (abs_nonneg _) hM)
      refine hs.trans_eq ?_
      rw [lpNorm_one, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [aVec]; ring
    have h1 : clmLpOpNorm p q ((deriv g si * y i) • ΦHess i) ≤
        (c₂ * M * lpNorm 1 aVec * Xmax) * g si := by
      rw [clmLpOpNorm_smul hp1 hq1, abs_mul, abs_eq_one_of_pm_one (hy i), mul_one]
      exact (mul_le_mul (hg'_upper si) hΦ_le (clmLpOpNorm_nonneg hp1 hq1 _)
        (mul_nonneg hc₂ (hg_nonneg si))).trans_eq (by ring)
    have h2 : clmLpOpNorm p q (deriv (deriv g) si • rankOneCLM Ψi Ψi) ≤
        (c₂' * α₂ ^ 2 * (lpNorm q aVec) ^ 2 * Xmax) * g si := by
      rw [clmLpOpNorm_smul hp1 hq1, clmLpOpNorm_rankOne_self hpq]
      have hΨ : (lpNorm q Ψi) ^ 2 ≤ α₂ ^ 2 * (lpNorm q aVec) ^ 2 * Xmax :=
        (pow_le_pow_left₀ (lpNorm_nonneg hq1 Ψi)
          (lpNorm_twoLayerNetGrad_le hpq a hσ'_upper θ (x i)) 2).trans
          (by rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hxi_sq (by positivity))
      exact (mul_le_mul (hg'' si) hΨ (sq_nonneg _)
        (mul_nonneg hc₂' (hg_nonneg si))).trans_eq (by ring)
    exact (clmLpOpNorm_add_le hp1 hq1 _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by rw [← Finset.mul_sum, twoLayerLoss_def]; ring)

private theorem exists_sign_deriv_sigma_ge {σ : ℝ → ℝ} {α₁ : ℝ} (hσ : ContDiff ℝ 1 σ)
    (hα₁ : 0 < α₁) (hσ'_lower : ∀ t : ℝ, α₁ ≤ |deriv σ t|) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∀ t : ℝ, α₁ ≤ sgn * deriv σ t := by
  by_cases hall : ∀ t : ℝ, α₁ ≤ deriv σ t
  · exact ⟨1, Or.inl rfl, fun t ↦ by simpa using hall t⟩
  · refine ⟨-1, Or.inr rfl, fun t ↦ ?_⟩
    push Not at hall; obtain ⟨t₁, ht₁⟩ := hall
    have ht₁_neg : deriv σ t₁ ≤ -α₁ := by
      have h := hσ'_lower t₁
      rcases le_or_gt 0 (deriv σ t₁) with h0 | h0
      · rw [abs_of_nonneg h0] at h; linarith
      · rw [abs_of_neg h0] at h; linarith
    by_contra! hgt
    have ht_pos : α₁ ≤ deriv σ t := by
      have h := hσ'_lower t
      rcases le_or_gt 0 (deriv σ t) with h0 | h0
      · rwa [abs_of_nonneg h0] at h
      · rw [abs_of_neg h0] at h; linarith
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_uIcc (hσ.continuous_deriv le_rfl).continuousOn
      (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩) : (0 : ℝ) ∈ uIcc (deriv σ t₁) (deriv σ t))
    have habs := hσ'_lower t₀; rw [ht₀, abs_zero] at habs; linarith

private theorem mul_sub_sigma_zero_ge {σ : ℝ → ℝ} {α₁ sgn : ℝ} (hσ : Differentiable ℝ σ)
    (hderiv : ∀ t : ℝ, α₁ ≤ sgn * deriv σ t) (β w : ℝ) (hw : 0 ≤ w) :
    |β| * α₁ * w ≤ β * (σ (sgn * (signReal β * w)) - σ 0) := by
  let φ : ℝ → ℝ := fun z ↦ σ (sgn * z) - σ 0 - α₁ * z
  have hφ_deriv : ∀ z : ℝ, HasDerivAt φ (deriv σ (sgn * z) * sgn - α₁) z := fun z ↦ by
    have h1 := ((hσ (sgn * z)).hasDerivAt.comp z ((hasDerivAt_id z).const_mul sgn)).sub_const (σ 0)
    exact ((h1.sub ((hasDerivAt_id z).const_mul α₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hφ_mono : Monotone φ := monotone_of_deriv_nonneg (fun z ↦ (hφ_deriv z).differentiableAt)
    fun z ↦ by rw [(hφ_deriv z).deriv]; linarith [hderiv (sgn * z)]
  have hφ0 : φ 0 = 0 := by simp [φ]
  rcases lt_trichotomy 0 β with hpos | rfl | hneg
  · rw [signReal_of_pos hpos, one_mul, abs_of_pos hpos]
    have hle := hφ_mono hw; rw [hφ0] at hle; dsimp [φ] at hle; nlinarith
  · simp
  · rw [signReal_of_neg hneg, neg_one_mul, abs_of_neg hneg]
    have hle := hφ_mono (neg_nonpos.mpr hw); rw [hφ0] at hle; dsimp [φ] at hle; nlinarith

private theorem g_le_g_zero_mul_exp_neg {g : ℝ → ℝ} {c₁ : ℝ} (hg : Differentiable ℝ g)
    (hg'_nonpos : ∀ s : ℝ, deriv g s ≤ 0) (hg'_lower : ∀ s : ℝ, c₁ * g s ≤ |deriv g s|)
    {s : ℝ} (hs : 0 ≤ s) :
    g s ≤ g 0 * Real.exp (-(c₁ * s)) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (c₁ * t) * g t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (Real.exp (c₁ * t) * (c₁ * g t + deriv g t)) t :=
    fun t ↦ by
      have hexp := (Real.hasDerivAt_exp (c₁ * t)).comp t ((hasDerivAt_id t).const_mul c₁)
      exact ((hexp.mul (hg t).hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [Function.comp_apply]; ring)
  have hanti : Antitone ψ := antitone_of_deriv_nonpos (fun t ↦ (hψ_deriv t).differentiableAt)
    fun t ↦ by
      rw [(hψ_deriv t).deriv]
      have h1 := hg'_lower t; rw [abs_of_nonpos (hg'_nonpos t)] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hle : Real.exp (c₁ * s) * g s ≤ g 0 := by simpa [ψ] using hanti hs
  calc g s = Real.exp (-(c₁ * s)) * (Real.exp (c₁ * s) * g s) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ g 0 * Real.exp (-(c₁ * s)) :=
        (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

/-- `prop:nn`, optimal value `optVal (twoLayerLoss a σ g x y) = 0` for separable data and
`aVec ≠ 0`. -/
theorem twoLayerLoss_optVal_eq_zero [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : Fin m → ℝ) (σ g : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    {α₁ c₁ : ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (hσ : ContDiff ℝ 2 σ) (hg : ContDiff ℝ 2 g)
    (hα₁ : 0 < α₁) (hσ'_lower : ∀ t : ℝ, α₁ ≤ |deriv σ t|)
    (hc₁ : 0 < c₁) (hg_nonneg : ∀ s : ℝ, 0 ≤ g s) (hg'_nonpos : ∀ s : ℝ, deriv g s ≤ 0)
    (hg'_lower : ∀ s : ℝ, c₁ * g s ≤ |deriv g s|)
    (ha : (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)) ≠ 0) (hsep : 0 < binaryMargin p x y) :
    optVal (twoLayerLoss a σ g x y) = 0 := by
  refine optVal_eq_zero_of_nonnegC2 (twoLayerLoss_isNonnegC2 a σ g x y hσ hg hg_nonneg)
    fun ε hε ↦ ?_
  obtain ⟨sgn, _, hderiv⟩ := exists_sign_deriv_sigma_ge (hσ.of_le one_le_two) hα₁ hσ'_lower
  let c := binaryMargin p x y / 2; have hc : 0 < c := half_pos hsep
  obtain ⟨u, _, hu⟩ := exists_unit_lpNorm_margin_gt hp x y hc
  set aVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 a
  have ha1_pos : 0 < lpNorm 1 aVec :=
    lt_of_le_of_ne (lpNorm_nonneg le_rfl aVec) (Ne.symm <| (lpNorm_eq_zero_iff le_rfl).not.mpr ha)
  let Kslope := lpNorm 1 aVec * α₁ * c; have hKslope : 0 < Kslope := by positivity
  let B := |∑ j : Fin m, a j * σ 0|
  let δ := min (ε / (g 0 + 1)) 1
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith [hg_nonneg 0])) zero_lt_one
  let S := -Real.log δ / c₁
  have hS : 0 ≤ S := div_nonneg
    (neg_nonneg.mpr (Real.log_nonpos hδ_pos.le (min_le_right _ _))) hc₁.le
  let R := (S + B) / Kslope; have hR : 0 ≤ R := div_nonneg (by positivity) hKslope.le
  let θR : EuclideanSpace ℝ (Fin m × ι) :=
    WithLp.toLp 2 fun q : Fin m × ι ↦ (R * sgn * signReal (a q.1)) * u.ofLp q.2
  refine ⟨θR, ?_⟩
  have hσ_diff : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hterm : ∀ i : Fin n, g (y i * twoLayerNet a σ θR (x i)) ≤ ε := fun i ↦ by
    have hmargin : c ≤ y i * ⟪x i, u⟫ := by dsimp [c] at hu ⊢; linarith [hu i]
    have hS_le : S ≤ y i * twoLayerNet a σ θR (x i) := by
      have hsplit : y i * twoLayerNet a σ θR (x i) =
          ∑ j : Fin m, (y i * a j) * (σ ⟪blockRow θR j, x i⟫ - σ 0) +
            y i * ∑ j : Fin m, a j * σ 0 := by
        rw [twoLayerNet_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsum_ge : Kslope * R ≤ ∑ j : Fin m, (y i * a j) * (σ ⟪blockRow θR j, x i⟫ - σ 0) := by
        have hK : Kslope * R = ∑ j : Fin m, |a j| * α₁ * (R * c) := by
          dsimp [Kslope]; rw [lpNorm_one, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [aVec]; ring
        rw [hK]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsign_y : signReal (y i * a j) = y i * signReal (a j) := by
          rcases hy i with h1 | h1
          · simp [h1]
          · rw [h1, neg_one_mul, neg_one_mul]
            rcases lt_trichotomy 0 (a j) with hp' | h0 | hn'
            · simp [signReal_of_pos hp', signReal_of_neg (neg_lt_zero.mpr hp')]
            · simp [← h0]
            · simp [signReal_of_neg hn', signReal_of_pos (neg_pos.mpr hn')]
        have harg : ⟪blockRow θR j, x i⟫ =
            sgn * (signReal (y i * a j) * (R * (y i * ⟪x i, u⟫))) := by
          have hrow : blockRow θR j = (R * sgn * signReal (a j)) • u := by ext k; simp [θR]
          rw [hrow, inner_smul_left, real_inner_comm (x i) u, RCLike.conj_to_real, hsign_y]
          have hy2 := sq_eq_one_of_pm_one (hy i)
          linear_combination -(R * sgn * signReal (a j) * ⟪x i, u⟫) * hy2
        rw [harg]
        have hw : 0 ≤ R * (y i * ⟪x i, u⟫) := mul_nonneg hR (hc.le.trans hmargin)
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmargin hR)
          (mul_nonneg (abs_nonneg _) hα₁.le)).trans ?_
        simpa [abs_mul, abs_eq_one_of_pm_one (hy i), mul_assoc] using
          mul_sub_sigma_zero_ge hσ_diff hderiv (y i * a j) _ hw
      have habs_bias : |y i * ∑ j : Fin m, a j * σ 0| = B := by
        rw [abs_mul, abs_eq_one_of_pm_one (hy i), one_mul]
      have hKR : Kslope * R = S + B := mul_div_cancel₀ (S + B) hKslope.ne'
      linarith [neg_abs_le (y i * ∑ j : Fin m, a j * σ 0)]
    calc g (y i * twoLayerNet a σ θR (x i))
        ≤ g 0 * Real.exp (-(c₁ * (y i * twoLayerNet a σ θR (x i)))) :=
          g_le_g_zero_mul_exp_neg hg_diff hg'_nonpos hg'_lower (hS.trans hS_le)
      _ ≤ g 0 * Real.exp (-(c₁ * S)) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hS_le hc₁.le))) (hg_nonneg 0)
      _ = g 0 * δ := by
          have hcS : -(c₁ * S) = Real.log δ := by dsimp [S]; field_simp [hc₁.ne']
          rw [hcS, Real.exp_log hδ_pos]
      _ ≤ (g 0 + 1) * (ε / (g 0 + 1)) :=
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (hg_nonneg 0)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by linarith [hg_nonneg 0])).le)
      _ = ε := mul_div_cancel₀ ε (by linarith [hg_nonneg 0])
  rw [twoLayerLoss_def]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, g (y i * twoLayerNet a σ θR (x i))
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

/-- `prop:nn`, uniform Łojasiewicz condition (`Appendix/Examples.tex:172-185`). -/
theorem twoLayerLoss_isUniformLojasiewicz [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (a : Fin m → ℝ) (σ g : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    {α₁ c₁ : ℝ} (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (hσ : ContDiff ℝ 2 σ) (hg : ContDiff ℝ 2 g)
    (hα₁ : 0 < α₁) (hσ'_lower : ∀ t : ℝ, α₁ ≤ |deriv σ t|)
    (hc₁ : 0 < c₁) (hg_nonneg : ∀ s : ℝ, 0 ≤ g s) (hg'_nonpos : ∀ s : ℝ, deriv g s ≤ 0)
    (hg'_lower : ∀ s : ℝ, c₁ * g s ≤ |deriv g s|)
    (ha : (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)) ≠ 0) (hsep : 0 < binaryMargin p x y) :
    let aVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 a
    IsUniformLojasiewicz q 1
      (c₁ * α₁ * binaryMargin p x y * ‖aVec‖ ^ 2 / lpNorm p aVec)
      (twoLayerLoss a σ g x y) := by
  intro aVec
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have ha_norm_pos : 0 < ‖aVec‖ := norm_pos_iff.mpr ha
  have ha_lp_pos : 0 < lpNorm p aVec :=
    lt_of_le_of_ne (lpNorm_nonneg hp1 aVec) (Ne.symm <| (lpNorm_eq_zero_iff hp1).not.mpr ha)
  obtain ⟨sgn, hsgn, hderiv⟩ := exists_sign_deriv_sigma_ge (hσ.of_le one_le_two) hα₁ hσ'_lower
  have hσ_diff : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  rw [isUniformLojasiewicz_iff]
  refine ⟨⟨zero_lt_one, le_rfl⟩, by positivity, fun θ ↦ ?_⟩
  rw [twoLayerLoss_optVal_eq_zero hp1 a σ g x y hy hσ hg hα₁ hσ'_lower hc₁ hg_nonneg
    hg'_nonpos hg'_lower ha hsep, sub_zero, Real.rpow_one]
  let C := c₁ * α₁ * ‖aVec‖ ^ 2 / lpNorm p aVec * twoLayerLoss a σ g x y θ
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (by positivity) ((twoLayerLoss_isNonnegC2 a σ g x y hσ hg hg_nonneg).nonneg θ)
  have hrew : (c₁ * α₁ * binaryMargin p x y * ‖aVec‖ ^ 2 / lpNorm p aVec) *
      twoLayerLoss a σ g x y θ = binaryMargin p x y * C := by dsimp [C]; ring
  rw [hrew]
  refine mul_le_of_forall_sub_pos_mul_le hC_nonneg (lpNorm_nonneg hq1 _) fun ε hε ↦ ?_
  by_cases hγ : binaryMargin p x y - ε ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hγ hC_nonneg).trans (lpNorm_nonneg hq1 _)
  push Not at hγ
  obtain ⟨u, hu_norm, hu_margin⟩ := exists_unit_lpNorm_margin_gt hp1 x y hε
  let v : EuclideanSpace ℝ (Fin m × ι) :=
    WithLp.toLp 2 fun r : Fin m × ι ↦ (sgn * a r.1) * u.ofLp r.2
  have hv_norm : lpNorm p v ≤ lpNorm p aVec := by
    rw [← lpNorm_blockNorm_eq hp1 v]
    have hrow : (fun j : Fin m ↦ lpNorm p (blockRow v j)) = fun j ↦ lpNorm p u * |a j| := by
      ext j
      have hj : blockRow v j = (sgn * a j) • u := by ext k; simp [v]
      rw [hj, lpNorm_smul hp1, abs_mul, abs_eq_one_of_pm_one hsgn, one_mul, mul_comm]
    have hvec : (WithLp.toLp 2 fun j : Fin m ↦ lpNorm p u * |a j|) =
        (lpNorm p u) • (WithLp.toLp 2 fun j : Fin m ↦ |a j|) := by ext j; simp
    rw [hrow, hvec, lpNorm_smul hp1, abs_of_nonneg (lpNorm_nonneg hp1 u), lpNorm_abs_eq hp1 aVec]
    exact mul_le_of_le_one_left ha_lp_pos.le hu_norm
  let d : EuclideanSpace ℝ (Fin m × ι) := -((lpNorm p aVec)⁻¹ • v)
  have hd_norm : lpNorm p d ≤ 1 := by
    rw [lpNorm_neg p hp1, lpNorm_smul hp1, abs_of_pos (inv_pos.mpr ha_lp_pos),
      inv_mul_le_iff₀ ha_lp_pos, mul_one]; exact hv_norm
  have hdual : ⟪d, gradient (twoLayerLoss a σ g x y) θ⟫ ≤
      lpNorm q (gradient (twoLayerLoss a σ g x y) θ) :=
    (inner_le_lpNorm_mul_lpNorm hpq d _).trans (mul_le_of_le_one_left (lpNorm_nonneg hq1 _) hd_norm)
  refine le_trans ?_ hdual
  have hsum_a_sq : ∑ j : Fin m, (a j) ^ 2 = ‖aVec‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [aVec, Real.norm_eq_abs]
  have hsum_le : ∑ i : Fin n, (c₁ * g (y i * twoLayerNet a σ θ (x i))) *
      (α₁ * (binaryMargin p x y - ε) * ∑ j : Fin m, (a j) ^ 2) ≤
      ∑ i : Fin n, (-deriv g (y i * twoLayerNet a σ θ (x i))) *
        (y i * ⟪v, twoLayerNetGrad a σ θ (x i)⟫) := Finset.sum_le_sum fun i _ ↦ by
    have hg1 := hg'_lower (y i * twoLayerNet a σ θ (x i))
    rw [abs_of_nonpos (hg'_nonpos _)] at hg1
    have hnet_ge : α₁ * (binaryMargin p x y - ε) * ∑ j : Fin m, (a j) ^ 2 ≤
        y i * ⟪v, twoLayerNetGrad a σ θ (x i)⟫ := by
      rw [twoLayerNetGrad, inner_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [inner_smul_right, real_inner_comm (blockEmbedCLM j (x i)) v, inner_blockEmbedCLM_left]
      have hrow_j : blockRow v j = (sgn * a j) • u := by ext k; simp [v]
      rw [hrow_j, inner_smul_right]
      have hrew_j : y i * (a j * deriv σ ⟪blockRow θ j, x i⟫ * (sgn * a j * ⟪x i, u⟫)) =
          (sgn * deriv σ ⟪blockRow θ j, x i⟫) * (y i * ⟪x i, u⟫) * (a j) ^ 2 := by ring
      rw [hrew_j]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hderiv _) (hu_margin i).le hγ.le (hα₁.le.trans (hderiv _))) (sq_nonneg _)
    exact mul_le_mul hg1 hnet_ge
      (mul_nonneg (mul_nonneg hα₁.le hγ.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (neg_nonneg.mpr (hg'_nonpos _))
  have hd_inner : ⟪d, gradient (twoLayerLoss a σ g x y) θ⟫ =
      (lpNorm p aVec)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (-deriv g (y i * twoLayerNet a σ θ (x i))) *
          (y i * ⟪v, twoLayerNetGrad a σ θ (x i)⟫)) := by
    rw [gradient_twoLayerLoss a hσ_diff hg_diff x y θ]
    simp only [d, inner_neg_left, inner_smul_left, inner_smul_right, inner_sum,
      RCLike.conj_to_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hd_inner]
  calc (binaryMargin p x y - ε) * C
      = (lpNorm p aVec)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (c₁ * g (y i * twoLayerNet a σ θ (x i))) *
            (α₁ * (binaryMargin p x y - ε) * ∑ j : Fin m, (a j) ^ 2)) := by
        dsimp [C]; rw [← hsum_a_sq, twoLayerLoss_def, ← Finset.sum_mul, ← Finset.mul_sum]
        field_simp [ha_lp_pos.ne']
    _ ≤ (lpNorm p aVec)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (-deriv g (y i * twoLayerNet a σ θ (x i))) *
            (y i * ⟪v, twoLayerNetGrad a σ θ (x i)⟫)) := by gcongr
end TwoLayerNN

end Papers.arxiv_2605_30648
