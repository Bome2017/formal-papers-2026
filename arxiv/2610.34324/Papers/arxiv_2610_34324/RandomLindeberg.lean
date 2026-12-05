module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2610_34324.RandomDefs
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.SpecialFunctions.Log.SumExp
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Lindeberg
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# Lindeberg Invariance and McDiarmid Concentration for Low-Rank Max-Cut Maxima

This module formalizes Step 2 of the random-graph Max-Cut rank lower bound on `G(n, 1/2)`,
transferring the expected low-rank elliptope maximum `MaxCut.lowRankMax` from the zero-diagonal
Gaussian Wigner ensemble to `MaxCut.wignerSignMatrix` and proving McDiarmid concentration under
`MaxCut.gnpMeasure`:

1. Finite `δ`-nets `MaxCut.sphereNet` and `MaxCut.rowNet`, `MaxCut.netLowRankMax`,
   `MaxCut.log_card_rowNet_le`, and `MaxCut.lowRankMax_sub_netLowRankMax_rowNet_le`.
2. Smooth log-sum-exp maximum `MaxCut.smoothNetMax`, smoothing bound
   `MaxCut.smoothNetMax_sub_netLowRankMax_bounds`, softmax 4th-derivative bound
   `MaxCut.abs_iteratedDeriv_four_smoothNetMax_update_le`, single-coordinate Taylor bound
   `MaxCut.abs_integral_gaussianReal_sub_integral_boolSign_le`, and Lindeberg replacement
   `MaxCut.abs_integral_smoothNetMax_gaussian_sub_sign_le`.
3. `O(1)` expected operator norm (`≤ 292`) via triangular splitting for `wignerSignMatrix`
   (`MaxCut.integral_opNorm_wignerSignMatrix_le`) and zero-diagonal Gaussian Wigner matrices
   (`MaxCut.integral_opNorm_wignerMatrixOf_gaussian_le`).
4. Step 2 theorems `MaxCut.abs_integral_lowRankMax_wignerSignMatrix_sub_gaussian_le` (`δ = n⁻³`,
   `β = (n r log n)^(1/4)`) and `MaxCut.measureReal_lowRankMax_wignerSignMatrix_sub_integral_ge_le`.

## Main declarations

* `MaxCut.netLowRankMax`, `MaxCut.sphereNet`, `MaxCut.rowNet`, `MaxCut.log_card_rowNet_le`,
  `MaxCut.lowRankMax_sub_netLowRankMax_rowNet_le`
* `MaxCut.wignerMatrixOf`, `MaxCut.sum_wignerMatrixOf_mul_eq`, `MaxCut.smoothNetMax`,
  `MaxCut.smoothNetMax_sub_netLowRankMax_bounds`,
  `MaxCut.abs_iteratedDeriv_four_smoothNetMax_update_le`,
  `MaxCut.abs_integral_gaussianReal_sub_integral_boolSign_le`,
  `MaxCut.abs_integral_smoothNetMax_gaussian_sub_sign_le`
* `MaxCut.integrable_opNorm_wignerSignMatrix`, `MaxCut.integral_opNorm_wignerSignMatrix_le`,
  `MaxCut.integrable_opNorm_wignerMatrixOf_gaussian`,
  `MaxCut.integral_opNorm_wignerMatrixOf_gaussian_le`
* `MaxCut.abs_integral_lowRankMax_wignerSignMatrix_sub_gaussian_le`,
  `MaxCut.measureReal_lowRankMax_wignerSignMatrix_sub_integral_ge_le`

## Source correspondence

Corresponds to `kneser.tex`, Section `\label{sec:open}`, Steps 1–2:
* `\label{sec:open}` (`δ = n⁻³` net): `MaxCut.rowNet`, `MaxCut.netLowRankMax`,
  `MaxCut.log_card_rowNet_le`, `MaxCut.lowRankMax_sub_netLowRankMax_rowNet_le`.
* `\label{sec:open}` (`Replacing Gaussian entries by symmetric signs`): `MaxCut.smoothNetMax`,
  `MaxCut.smoothNetMax_sub_netLowRankMax_bounds`,
  `MaxCut.abs_iteratedDeriv_four_smoothNetMax_update_le`,
  `MaxCut.abs_integral_gaussianReal_sub_integral_boolSign_le`,
  `MaxCut.abs_integral_smoothNetMax_gaussian_sub_sign_le`,
  `MaxCut.abs_integral_lowRankMax_wignerSignMatrix_sub_gaussian_le`,
  `MaxCut.measureReal_lowRankMax_wignerSignMatrix_sub_integral_ge_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal RealInnerProductSpace

/-! ### 1. Finite Unit-Row Nets & Net Approximation -/

section UnitRowNet

/-- Maximum of `∑ i, ∑ j, W i j * (U * Uᵀ) i j` over a finite set `𝒩` of `n × r` matrices
(returning `0` when `𝒩` is empty). -/
def netLowRankMax {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)) : ℝ :=
  if h : 𝒩.Nonempty then 𝒩.sup' h fun U ↦ ∑ i : Fin n, ∑ j : Fin n, W i j * (U * Uᵀ) i j else 0

/-- Definitional equation for `MaxCut.netLowRankMax`. -/
theorem netLowRankMax_def {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)) :
    netLowRankMax W 𝒩 =
      if h : 𝒩.Nonempty then
        𝒩.sup' h fun U ↦ ∑ i : Fin n, ∑ j : Fin n, W i j * (U * Uᵀ) i j
      else 0 := rfl

@[simp, grind =]
theorem netLowRankMax_empty {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    netLowRankMax W (∅ : Finset (Matrix (Fin n) (Fin r) ℝ)) = 0 := by simp [netLowRankMax_def]

theorem le_netLowRankMax {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} {U : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ 𝒩) :
    ∑ i : Fin n, ∑ j : Fin n, W i j * (U * Uᵀ) i j ≤ netLowRankMax W 𝒩 := by
  simp only [netLowRankMax_def, show 𝒩.Nonempty from ⟨U, hU⟩, ↓reduceDIte]
  exact Finset.le_sup' (fun V : Matrix (Fin n) (Fin r) ℝ ↦
    ∑ i : Fin n, ∑ j : Fin n, W i j * (V * Vᵀ) i j) hU

theorem netLowRankMax_le {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : 𝒩.Nonempty) {c : ℝ}
    (hc : ∀ U ∈ 𝒩, ∑ i : Fin n, ∑ j : Fin n, W i j * (U * Uᵀ) i j ≤ c) :
    netLowRankMax W 𝒩 ≤ c := by
  simp only [netLowRankMax_def, h𝒩, ↓reduceDIte]; exact Finset.sup'_le h𝒩 _ hc

theorem exists_mem_eq_netLowRankMax {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : 𝒩.Nonempty) :
    ∃ U ∈ 𝒩, ∑ i : Fin n, ∑ j : Fin n, W i j * (U * Uᵀ) i j = netLowRankMax W 𝒩 := by
  simp only [netLowRankMax_def, h𝒩, ↓reduceDIte]
  obtain ⟨U, hU, hmax⟩ := Finset.exists_mem_eq_sup' h𝒩
    (fun U ↦ ∑ i : Fin n, ∑ j : Fin n, W i j * (U * Uᵀ) i j)
  exact ⟨U, hU, hmax.symm⟩

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun a ↦ s.sup' hs (fun b ↦ f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert b t hbt ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf b (Finset.mem_insert_self _ _)
    · have hfun : (fun a ↦ (insert b t).sup' hs fun c ↦ f c a) =
          fun a ↦ max (f b a) (t.sup' ht fun c ↦ f c a) := by ext a; simp [Finset.sup'_insert ht]
      rw [hfun]
      exact (hf b (Finset.mem_insert_self _ _)).max
        (ih ht fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

theorem continuous_netLowRankMax {n r : ℕ} (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)) :
    Continuous fun W : Matrix (Fin n) (Fin n) ℝ ↦ netLowRankMax W 𝒩 := by
  by_cases h𝒩 : 𝒩.Nonempty
  · simp only [netLowRankMax_def, h𝒩, ↓reduceDIte]
    exact continuous_finset_sup' 𝒩 h𝒩 _ fun U _ ↦ continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const
  · simp only [netLowRankMax_def, h𝒩, ↓reduceDIte]; exact continuous_const

@[fun_prop]
theorem measurable_netLowRankMax {n r : ℕ} (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)) :
    Measurable fun W : Matrix (Fin n) (Fin n) ℝ ↦ netLowRankMax W 𝒩 :=
  (continuous_netLowRankMax 𝒩).measurable

/-- For any nonempty finite subset `𝒩` of `Matrix.unitRowMatrices n r`,
`0 ≤ lowRankMax W r - netLowRankMax W 𝒩`. -/
theorem zero_le_lowRankMax_sub_netLowRankMax {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : ∀ U ∈ 𝒩, U ∈ Matrix.unitRowMatrices n r)
    (hne : 𝒩.Nonempty) : 0 ≤ lowRankMax W r - netLowRankMax W 𝒩 := by
  refine sub_nonneg.mpr (netLowRankMax_le W hne fun U hU ↦ ?_)
  obtain ⟨hX, hrk⟩ := mem_elliptope_and_rank_le_iff_exists_unitRowMatrices.mpr ⟨U, h𝒩 U hU, rfl⟩
  exact trace_mul_le_lowRankMax W hX hrk

/-- Finite `δ`-net on the Euclidean unit sphere in `EuclideanSpace ℝ (Fin r)` (empty if `δ = 0`). -/
def sphereNet (r : ℕ) (δ : ℝ≥0) : Finset (EuclideanSpace ℝ (Fin r)) :=
  if hδ : δ = 0 then ∅
  else (TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin r)) hδ).choose

/-- Definitional equation for `MaxCut.sphereNet`. -/
theorem sphereNet_def (r : ℕ) (δ : ℝ≥0) :
    sphereNet r δ = if hδ : δ = 0 then ∅
      else (TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin r)) hδ).choose := rfl

theorem sphereNet_subset_sphere (r : ℕ) (δ : ℝ≥0) :
    (sphereNet r δ : Set (EuclideanSpace ℝ (Fin r))) ⊆ Metric.sphere 0 1 := by
  rw [sphereNet_def]; split_ifs with hδ
  · simp
  · exact (TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin r)) hδ).choose_spec.1

theorem isCover_sphereNet (r : ℕ) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    Metric.IsCover δ (Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) (sphereNet r δ) := by
  simp only [sphereNet_def, hδ, ↓reduceDIte]
  exact (TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin r)) hδ).choose_spec.2.1

theorem card_sphereNet_le (r : ℕ) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    ((sphereNet r δ).card : ℝ) ≤ (1 + 2 / (δ : ℝ)) ^ r := by
  simp only [sphereNet_def, hδ, ↓reduceDIte]
  simpa [finrank_euclideanSpace_fin] using (TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ (Fin r)) hδ).choose_spec.2.2

theorem sphereNet_nonempty {r : ℕ} (hr : 1 ≤ r) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    (sphereNet r δ).Nonempty := by
  have he : (PiLp.single 2 ⟨0, hr⟩ 1 : EuclideanSpace ℝ (Fin r)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by simp [PiLp.norm_single]
  obtain ⟨u, hu, _⟩ := (isCover_sphereNet r hδ).exists_norm_sub_le he; exact ⟨u, hu⟩

/-- Finite `δ`-net of `n × r` unit-row matrices formed by choosing rows from `sphereNet r δ`. -/
def rowNet (n r : ℕ) (δ : ℝ≥0) : Finset (Matrix (Fin n) (Fin r) ℝ) :=
  (Finset.univ : Finset (Fin n → sphereNet r δ)).image fun f ↦ Matrix.of fun i s ↦ (f i).1 s

/-- Definitional equation for `MaxCut.rowNet`. -/
theorem rowNet_def (n r : ℕ) (δ : ℝ≥0) :
    rowNet n r δ =
      (Finset.univ : Finset (Fin n → sphereNet r δ)).image fun f ↦ Matrix.of fun i s ↦ (f i).1 s :=
  rfl

theorem rowNet_subset_unitRowMatrices (n r : ℕ) (δ : ℝ≥0) :
    ∀ U ∈ rowNet n r δ, U ∈ Matrix.unitRowMatrices n r := by
  intro U hU; rw [rowNet_def, Finset.mem_image] at hU; obtain ⟨f, _, rfl⟩ := hU
  rw [Matrix.mem_unitRowMatrices_iff]; intro i
  have hmem := sphereNet_subset_sphere r δ (f i).2
  rw [Metric.mem_sphere, dist_zero_right] at hmem
  simpa [hmem] using (EuclideanSpace.real_norm_sq_eq (f i).1).symm

theorem rowNet_nonempty (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    (rowNet n r δ).Nonempty := by
  obtain ⟨u, hu⟩ := sphereNet_nonempty hr hδ
  rw [rowNet_def]; exact Finset.Nonempty.image ⟨fun _ ↦ ⟨u, hu⟩, Finset.mem_univ _⟩ _

/-- Logarithmic cardinality bound `log |(rowNet n r δ)| ≤ n * r * log (3 / δ)` for `0 < δ ≤ 1`. -/
theorem log_card_rowNet_le (n r : ℕ) {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log ((rowNet n r δ).card : ℝ) ≤ (n : ℝ) * (r : ℝ) * Real.log (3 / (δ : ℝ)) := by
  have hδpos : (0 : ℝ) < δ := hδ0
  have hδle : (δ : ℝ) ≤ 1 := hδ1
  have h3ge : (3 : ℝ) ≤ 3 / (δ : ℝ) := by rw [le_div_iff₀ hδpos]; linarith
  have hlog_pos : 0 ≤ Real.log (3 / (δ : ℝ)) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos (rowNet n r δ).card with hcard | hcard
  · rw [hcard, Nat.cast_zero, Real.log_zero]; positivity
  · have hpos_card : (0 : ℝ) < ((rowNet n r δ).card : ℝ) := Nat.cast_pos.mpr hcard
    have hbase : 1 + 2 / (δ : ℝ) ≤ 3 / (δ : ℝ) := by
      rw [one_add_div hδpos.ne', div_le_div_iff_of_pos_right hδpos]; linarith
    have h1 : ((rowNet n r δ).card : ℝ) ≤ ((sphereNet r δ).card : ℝ) ^ n := by
      rw [rowNet_def]; exact_mod_cast (Finset.card_image_le.trans_eq (by simp [Fintype.card_fin]))
    have hcard_le : ((rowNet n r δ).card : ℝ) ≤ (3 / (δ : ℝ)) ^ (n * r) := by
      refine h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _)
        (card_sphereNet_le r hδ0.ne') n).trans ?_)
      rw [← pow_mul, mul_comm r n]; exact pow_le_pow_left₀ (by positivity) hbase (n * r)
    calc Real.log ((rowNet n r δ).card : ℝ)
        ≤ Real.log ((3 / (δ : ℝ)) ^ (n * r)) := Real.log_le_log hpos_card hcard_le
      _ = (n : ℝ) * (r : ℝ) * Real.log (3 / (δ : ℝ)) := by rw [Real.log_pow]; push_cast; ring

private lemma abs_sum_col_mul_le {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A B : Matrix (Fin n) (Fin r) ℝ) {cA cB : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hA : ∑ i : Fin n, ∑ s : Fin r, (A i s) ^ 2 ≤ cA ^ 2)
    (hB : ∑ i : Fin n, ∑ s : Fin r, (B i s) ^ 2 ≤ cB ^ 2) :
    |∑ s : Fin r, ∑ i : Fin n, ∑ j : Fin n, W i j * (A i s * B j s)| ≤
      cA * cB * ‖W.toEuclideanLin.toContinuousLinearMap‖ := by
  let T := W.toEuclideanLin.toContinuousLinearMap
  let a : Fin r → EuclideanSpace ℝ (Fin n) := fun s ↦ WithLp.toLp 2 (fun i ↦ A i s)
  let b : Fin r → EuclideanSpace ℝ (Fin n) := fun s ↦ WithLp.toLp 2 (fun j ↦ B j s)
  have hterm : ∀ s : Fin r, ∑ i, ∑ j, W i j * (A i s * B j s) = ⟪a s, T (b s)⟫ := fun s ↦ by
    have hT : ∀ i : Fin n, (T (b s)) i = ∑ j : Fin n, W i j * B j s := fun i ↦ by
      simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, b]
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hT i, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have ha_sq : ∑ s : Fin r, ‖a s‖ ^ 2 ≤ cA ^ 2 :=
    (show ∑ s, ‖a s‖ ^ 2 = ∑ i, ∑ s, (A i s) ^ 2 by
      simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm]) ▸ hA
  have hb_sq : ∑ s : Fin r, ‖b s‖ ^ 2 ≤ cB ^ 2 :=
    (show ∑ s, ‖b s‖ ^ 2 = ∑ i, ∑ s, (B i s) ^ 2 by
      simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm]) ▸ hB
  have hsum_le : ∑ s : Fin r, ‖a s‖ * ‖b s‖ ≤ cA * cB := by
    have hcs : (∑ s : Fin r, ‖a s‖ * ‖b s‖) ^ 2 ≤ (cA * cB) ^ 2 :=
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ ‖a s‖) (fun s ↦ ‖b s‖)).trans <|
        (mul_le_mul ha_sq hb_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)).trans_eq (by ring)
    have hnn : 0 ≤ ∑ s : Fin r, ‖a s‖ * ‖b s‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (mul_nonneg hcA hcB)]; exact Real.sqrt_le_sqrt hcs
  calc |∑ s, ∑ i, ∑ j, W i j * (A i s * B j s)| = |∑ s, ⟪a s, T (b s)⟫| := by simp_rw [hterm]
    _ ≤ ∑ s, |⟪a s, T (b s)⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, ‖T‖ * (‖a s‖ * ‖b s‖) := Finset.sum_le_sum fun s _ ↦
        (abs_real_inner_le_norm _ _).trans (by grw [T.le_opNorm (b s)]; exact le_of_eq (by ring))
    _ = ‖T‖ * ∑ s, ‖a s‖ * ‖b s‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ cA * cB * ‖T‖ := by
        rw [mul_comm (cA * cB) ‖T‖]; exact mul_le_mul_of_nonneg_left hsum_le (norm_nonneg T)

/-- Perturbing each unit row of `U` within Euclidean distance `d` changes `⟨W, U * Uᵀ⟩` by at
most `2 * n * d * ‖W‖_op`. -/
theorem abs_sum_mul_sub_of_row_sq_le {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {U V : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ Matrix.unitRowMatrices n r)
    (hV : V ∈ Matrix.unitRowMatrices n r) {d : ℝ} (hd : 0 ≤ d)
    (hUV : ∀ i : Fin n, ∑ s : Fin r, (U i s - V i s) ^ 2 ≤ d ^ 2) :
    |(∑ i : Fin n, ∑ j : Fin n, W i j * (U * Uᵀ) i j) -
        ∑ i : Fin n, ∑ j : Fin n, W i j * (V * Vᵀ) i j| ≤
      2 * (n : ℝ) * d * ‖W.toEuclideanLin.toContinuousLinearMap‖ := by
  let Δ : Matrix (Fin n) (Fin r) ℝ := U - V
  have hinner_split : ∀ i j : Fin n, W i j * (U * Uᵀ) i j - W i j * (V * Vᵀ) i j =
      ∑ s : Fin r, (W i j * (Δ i s * U j s) + W i j * (V i s * Δ j s)) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [Δ, Matrix.sub_apply]; ring
  have hsplit : (∑ i, ∑ j, W i j * (U * Uᵀ) i j) - ∑ i, ∑ j, W i j * (V * Vᵀ) i j =
      (∑ s, ∑ i, ∑ j, W i j * (Δ i s * U j s)) + ∑ s, ∑ i, ∑ j, W i j * (V i s * Δ j s) := by
    simp_rw [← Finset.sum_sub_distrib, hinner_split]
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
  have hΔ : ∑ i : Fin n, ∑ s : Fin r, (Δ i s) ^ 2 ≤ (Real.sqrt n * d) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hUV i).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hrow_sq : ∀ {M : Matrix (Fin n) (Fin r) ℝ}, M ∈ Matrix.unitRowMatrices n r →
      ∑ i : Fin n, ∑ s : Fin r, (M i s) ^ 2 ≤ (Real.sqrt n) ^ 2 := fun {M} hM ↦ le_of_eq <| by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (Finset.sum_congr rfl fun i _ ↦ Matrix.mem_unitRowMatrices_iff.mp hM i).trans
      (by simp [Finset.sum_const])
  have hb1 := abs_sum_col_mul_le W Δ U (by positivity) (Real.sqrt_nonneg n) hΔ (hrow_sq hU)
  have hb2 := abs_sum_col_mul_le W V Δ (Real.sqrt_nonneg n) (by positivity) (hrow_sq hV) hΔ
  have hnorm1 : Real.sqrt n * d * Real.sqrt n = (n : ℝ) * d := by
    rw [mul_assoc, mul_comm d, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hnorm2 : Real.sqrt n * (Real.sqrt n * d) = (n : ℝ) * d := by
    rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hsplit]; refine (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
  rw [hnorm1, hnorm2]; ring

/-- Deterministic net-approximation bound for `rowNet n r δ`:
`0 ≤ lowRankMax W r - netLowRankMax W (rowNet n r δ) ≤ 2 * n * δ * ‖W‖_op`. -/
theorem lowRankMax_sub_netLowRankMax_rowNet_le {n r : ℕ} {δ : ℝ≥0} (hδ : δ ≠ 0)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ lowRankMax W r - netLowRankMax W (rowNet n r δ) ∧
      lowRankMax W r - netLowRankMax W (rowNet n r δ) ≤
        2 * (n : ℝ) * (δ : ℝ) * ‖W.toEuclideanLin.toContinuousLinearMap‖ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hnet0 : netLowRankMax W (rowNet n 0 δ) = 0 := by
      by_cases hne : (rowNet n 0 δ).Nonempty
      · obtain ⟨U, _, hU⟩ := exists_mem_eq_netLowRankMax W hne; rw [← hU]; simp [Matrix.mul_apply]
      · simp [netLowRankMax_def, hne]
    rw [lowRankMax_zero, hnet0, sub_zero]; exact ⟨le_rfl, by positivity⟩
  · refine ⟨zero_le_lowRankMax_sub_netLowRankMax W (rowNet_subset_unitRowMatrices n r δ)
        (rowNet_nonempty n hr hδ), ?_⟩
    obtain ⟨U, hU, hmax⟩ := exists_unitRowMatrices_eq_lowRankMax hr W
    have hrow : ∀ i : Fin n, ∃ v : sphereNet r δ,
        ∑ s : Fin r, (U i s - v.1 s) ^ 2 ≤ (δ : ℝ) ^ 2 := fun i ↦ by
      let ui : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun s ↦ U i s)
      have hui : ui ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖ui‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]; exact Matrix.mem_unitRowMatrices_iff.mp hU i
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ui])
      obtain ⟨v, hv, hdist⟩ := (isCover_sphereNet r hδ).exists_norm_sub_le hui
      have hsq_le : ‖ui - v‖ ^ 2 ≤ (δ : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      exact ⟨⟨v, hv⟩, by simpa [EuclideanSpace.real_norm_sq_eq, ui] using hsq_le⟩
    let f : Fin n → sphereNet r δ := fun i ↦ (hrow i).choose
    let V : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i s ↦ (f i).1 s
    have hV_mem : V ∈ rowNet n r δ := by
      rw [rowNet_def, Finset.mem_image]; exact ⟨f, Finset.mem_univ f, rfl⟩
    have hdiff := (le_abs_self _).trans (abs_sum_mul_sub_of_row_sq_le W hU
      (rowNet_subset_unitRowMatrices n r δ V hV_mem) δ.coe_nonneg fun i ↦ (hrow i).choose_spec)
    linarith [hmax, le_netLowRankMax W hV_mem]

end UnitRowNet

/-! ### 2. Smooth Maximum, Softmax Derivatives, & Lindeberg Replacement -/

section SmoothMaxAndLindeberg

/-- Symmetric zero-diagonal Wigner matrix associated to upper-triangular entries
`ξ : PairIdx n → ℝ`, scaled by `1 / √n`. -/
def wignerMatrixOf (n : ℕ) (ξ : PairIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i = j then 0 else ξ (ordPair h) / Real.sqrt n

/-- Definitional equation for `MaxCut.wignerMatrixOf`. -/
theorem wignerMatrixOf_def (n : ℕ) (ξ : PairIdx n → ℝ) :
    wignerMatrixOf n ξ =
      Matrix.of fun i j ↦ if h : i = j then 0 else ξ (ordPair h) / Real.sqrt n := rfl

@[simp, grind =]
theorem wignerMatrixOf_apply_self (n : ℕ) (ξ : PairIdx n → ℝ) (i : Fin n) :
    wignerMatrixOf n ξ i i = 0 := by simp [wignerMatrixOf_def]

@[simp, grind =]
theorem wignerMatrixOf_apply_ne {n : ℕ} (ξ : PairIdx n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    wignerMatrixOf n ξ i j = ξ (ordPair hij) / Real.sqrt n := by simp [wignerMatrixOf_def, hij]

theorem wignerMatrixOf_isSymm (n : ℕ) (ξ : PairIdx n → ℝ) : (wignerMatrixOf n ξ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]; by_cases hij : i = j
  · subst hij; simp
  · rw [wignerMatrixOf_apply_ne ξ hij, wignerMatrixOf_apply_ne ξ (Ne.symm hij), ordPair_symm]

theorem wignerMatrixOf_boolSign (n : ℕ) (ω : GnpSample n) :
    wignerMatrixOf n (fun p ↦ boolSign (ω p)) = wignerSignMatrix n ω := by
  ext i j; by_cases hij : i = j <;> simp [hij]

theorem continuous_wignerMatrixOf (n : ℕ) :
    Continuous fun ξ : PairIdx n → ℝ ↦ wignerMatrixOf n ξ := by
  refine continuous_matrix fun i j ↦ ?_; by_cases hij : i = j
  · subst hij; simp only [wignerMatrixOf_apply_self]; exact continuous_const
  · simp_rw [wignerMatrixOf_apply_ne _ hij]; exact (continuous_apply (ordPair hij)).div_const _

@[fun_prop]
theorem measurable_wignerMatrixOf (n : ℕ) :
    Measurable fun ξ : PairIdx n → ℝ ↦ wignerMatrixOf n ξ :=
  (continuous_wignerMatrixOf n).measurable

/-- For any real symmetric matrix `X`, `⟨wignerMatrixOf n ξ, X⟩ =
(2 / √n) ∑_{p : PairIdx n} ξ p * X p.1.1 p.1.2`. -/
theorem sum_wignerMatrixOf_mul_eq {n : ℕ} (ξ : PairIdx n → ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) :
    ∑ i : Fin n, ∑ j : Fin n, wignerMatrixOf n ξ i j * X i j =
      (2 / Real.sqrt n) * ∑ p : PairIdx n, ξ p * X p.1.1 p.1.2 := by
  have hterm : ∀ i j : Fin n, wignerMatrixOf n ξ i j * X i j =
      (if h : i < j then (ξ ⟨(i, j), h⟩ / Real.sqrt n) * X i j else 0) +
      (if h : j < i then (ξ ⟨(j, i), h⟩ / Real.sqrt n) * X j i else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij, hij.not_gt]
    · simp
    · simp [hji.ne', hji, hji.not_gt, hX.apply i j]
  have hpair : ∀ F : PairIdx n → ℝ, ∑ i, ∑ j, (if h : i < j then F ⟨(i, j), h⟩ else 0) =
      ∑ p : PairIdx n, F p := fun F ↦ by
    rw [← Fintype.sum_prod_type']
    let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun q ↦ q.1 < q.2)
    have hfilt : ∑ q : Fin n × Fin n, (if h : q.1 < q.2 then F ⟨q, h⟩ else 0) =
        ∑ q ∈ S, if h : q.1 < q.2 then F ⟨q, h⟩ else 0 :=
      (Finset.sum_subset (Finset.subset_univ S) fun q _ hq ↦ by
        simp [show ¬ q.1 < q.2 by simpa [S] using hq]).symm
    rw [hfilt]; symm
    exact Finset.sum_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ by simp [p.2])
  simp_rw [hterm, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n,
        if h : j < i then (ξ ⟨(j, i), h⟩ / Real.sqrt n) * X j i else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if h : i < j then (ξ ⟨(i, j), h⟩ / Real.sqrt n) * X i j else 0 := Finset.sum_comm
  rw [hswap, hpair (fun p ↦ (ξ p / Real.sqrt n) * X p.1.1 p.1.2)]
  have hmul : ∑ p : PairIdx n, (ξ p / Real.sqrt n) * X p.1.1 p.1.2 =
      (1 / Real.sqrt n) * ∑ p : PairIdx n, ξ p * X p.1.1 p.1.2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hmul]; ring

theorem sum_wignerMatrixOf_mul_transpose_eq {n r : ℕ} (ξ : PairIdx n → ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, wignerMatrixOf n ξ i j * (U * Uᵀ) i j =
      (2 / Real.sqrt n) * ∑ p : PairIdx n, ξ p * (U * Uᵀ) p.1.1 p.1.2 :=
  sum_wignerMatrixOf_mul_eq ξ (by simp [Matrix.IsSymm])

/-- Log-sum-exp smooth approximation to `netLowRankMax (wignerMatrixOf n ξ) 𝒩 / n`. -/
def smoothNetMax (n r : ℕ) (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)) (β : ℝ)
    (ξ : PairIdx n → ℝ) : ℝ :=
  (n * β)⁻¹ * Real.log (∑ U ∈ 𝒩, Real.exp (β * (2 / Real.sqrt n) *
    ∑ p : PairIdx n, ξ p * (U * Uᵀ) p.1.1 p.1.2))

/-- Definitional equation for `MaxCut.smoothNetMax`. -/
theorem smoothNetMax_def (n r : ℕ) (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)) (β : ℝ)
    (ξ : PairIdx n → ℝ) :
    smoothNetMax n r 𝒩 β ξ = (n * β)⁻¹ * Real.log (∑ U ∈ 𝒩, Real.exp (β * (2 / Real.sqrt n) *
      ∑ p : PairIdx n, ξ p * (U * Uᵀ) p.1.1 p.1.2)) := rfl

theorem continuous_smoothNetMax (n r : ℕ) (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)) (β : ℝ) :
    Continuous (smoothNetMax n r 𝒩 β) := by
  by_cases h𝒩 : 𝒩.Nonempty
  · refine continuous_const.mul (Continuous.log (continuous_finsetSum 𝒩 fun U _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ
        fun p _ ↦ (continuous_apply p).mul continuous_const)))
      fun ξ ↦ (Finset.sum_pos (fun U _ ↦ Real.exp_pos _) h𝒩).ne')
  · have h0 : smoothNetMax n r 𝒩 β = 0 := by
      ext ξ; rw [smoothNetMax_def, Finset.not_nonempty_iff_eq_empty.mp h𝒩]; simp
    rw [h0]; exact continuous_const

@[fun_prop]
theorem measurable_smoothNetMax (n r : ℕ) (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)) (β : ℝ) :
    Measurable (smoothNetMax n r 𝒩 β) := (continuous_smoothNetMax n r 𝒩 β).measurable

/-- Smoothing error bound: `0 ≤ smoothNetMax ... - netLowRankMax ... / n ≤ log |𝒩| / (n * β)`. -/
theorem smoothNetMax_sub_netLowRankMax_bounds {n r : ℕ} (hn : 1 ≤ n)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : 𝒩.Nonempty) {β : ℝ} (hβ : 0 < β)
    (ξ : PairIdx n → ℝ) :
    0 ≤ smoothNetMax n r 𝒩 β ξ - netLowRankMax (wignerMatrixOf n ξ) 𝒩 / n ∧
      smoothNetMax n r 𝒩 β ξ - netLowRankMax (wignerMatrixOf n ξ) 𝒩 / n ≤
        Real.log (𝒩.card : ℝ) / (n * β) := by
  have hnβ : 0 < (n : ℝ) * β := mul_pos (Nat.cast_pos.mpr hn) hβ
  let h : Matrix (Fin n) (Fin r) ℝ → ℝ :=
    fun U ↦ (2 / Real.sqrt n) * ∑ p : PairIdx n, ξ p * (U * Uᵀ) p.1.1 p.1.2
  have h_eq : ∀ U, h U = ∑ i, ∑ j, wignerMatrixOf n ξ i j * (U * Uᵀ) i j :=
    fun U ↦ (sum_wignerMatrixOf_mul_transpose_eq ξ U).symm
  let M : ℝ := 𝒩.sup' h𝒩 fun U ↦ β * h U
  have hM_eq : M = β * netLowRankMax (wignerMatrixOf n ξ) 𝒩 := by
    simp only [netLowRankMax_def, h𝒩, ↓reduceDIte]; simp_rw [← h_eq]
    refine le_antisymm
      (Finset.sup'_le h𝒩 _ fun U hU ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' h hU) hβ.le) ?_
    rw [← le_div_iff₀' hβ]
    exact Finset.sup'_le h𝒩 _ fun U hU ↦
      (le_div_iff₀' hβ).mpr (Finset.le_sup' (fun V ↦ β * h V) hU)
  have h1 : 1 ≤ ∑ U ∈ 𝒩, Real.exp (β * h U - M) :=
    Finset.one_le_sum_exp_sub_sup' 𝒩 h𝒩 (fun U ↦ β * h U)
  have hsm : smoothNetMax n r 𝒩 β ξ - netLowRankMax (wignerMatrixOf n ξ) 𝒩 / n =
      Real.log (∑ U ∈ 𝒩, Real.exp (β * h U - M)) / (n * β) := by
    rw [smoothNetMax_def]
    have hexp : (∑ U ∈ 𝒩, Real.exp (β * (2 / Real.sqrt n) *
          ∑ p : PairIdx n, ξ p * (U * Uᵀ) p.1.1 p.1.2)) = ∑ U ∈ 𝒩, Real.exp (β * h U) :=
      Finset.sum_congr rfl fun U _ ↦ by simp [h, mul_assoc]
    rw [hexp, Finset.log_sum_exp_eq_add_log_sum_exp_sub 𝒩 h𝒩 (fun U ↦ β * h U) M, hM_eq]
    field_simp; ring
  rw [hsm]
  exact ⟨div_nonneg (Real.log_nonneg h1) hnβ.le, div_le_div_of_nonneg_right
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1)
      (Finset.sum_exp_sub_sup'_le_card 𝒩 h𝒩 (fun U ↦ β * h U))) hnβ.le⟩

theorem abs_smoothNetMax_le {n r : ℕ} (hn : 1 ≤ n)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : 𝒩.Nonempty)
    (hU : ∀ U ∈ 𝒩, U ∈ Matrix.unitRowMatrices n r) {β : ℝ} (hβ : 0 < β) (ξ : PairIdx n → ℝ) :
    |smoothNetMax n r 𝒩 β ξ| ≤ Real.log (𝒩.card : ℝ) / ((n : ℝ) * β) +
      (2 / ((n : ℝ) * Real.sqrt n)) * ∑ p : PairIdx n, |ξ p| := by
  have hsm := smoothNetMax_sub_netLowRankMax_bounds hn h𝒩 hβ ξ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnet_abs : |netLowRankMax (wignerMatrixOf n ξ) 𝒩| ≤
      (2 / Real.sqrt n) * ∑ p : PairIdx n, |ξ p| := by
    obtain ⟨U, hUmem, hUeq⟩ := exists_mem_eq_netLowRankMax (wignerMatrixOf n ξ) h𝒩
    rw [← hUeq, sum_wignerMatrixOf_mul_transpose_eq ξ U, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 / Real.sqrt n)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p _ ↦ ?_)) (by positivity)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Matrix.abs_apply_le_one_of_mem_elliptope
      (Matrix.mul_transpose_self_mem_elliptope (hU U hUmem)) p.1.1 p.1.2)
  have hdiv : |netLowRankMax (wignerMatrixOf n ξ) 𝒩 / n| ≤
      (2 / ((n : ℝ) * Real.sqrt n)) * ∑ p : PairIdx n, |ξ p| := by
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]; exact hnet_abs.trans_eq (by field_simp)
  have hdiff : |smoothNetMax n r 𝒩 β ξ - netLowRankMax (wignerMatrixOf n ξ) 𝒩 / n| ≤
      Real.log (𝒩.card : ℝ) / ((n : ℝ) * β) := abs_le.mpr ⟨by linarith [hsm.1], hsm.2⟩
  calc |smoothNetMax n r 𝒩 β ξ|
      = |(smoothNetMax n r 𝒩 β ξ - netLowRankMax (wignerMatrixOf n ξ) 𝒩 / n) +
          netLowRankMax (wignerMatrixOf n ξ) 𝒩 / n| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hdiff hdiv)

private lemma abs_iteratedDeriv_four_logSumExp_affine_le {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (a b : ι → ℝ) {c M : ℝ} (hc : 0 ≤ c)
    (ha : ∀ u ∈ s, |a u| ≤ M) (t : ℝ) :
    |iteratedDeriv 4 (fun x : ℝ ↦ c * Real.log (∑ u ∈ s, Real.exp (b u + a u * x))) t| ≤
      c * (48 * M ^ 4) := by
  have hM : 0 ≤ M := by obtain ⟨u, hu⟩ := hs; exact (abs_nonneg _).trans (ha u hu)
  let Z : ℝ → ℝ := fun x ↦ ∑ u ∈ s, Real.exp (b u + a u * x)
  let w : ι → ℝ → ℝ := fun u x ↦ Real.exp (b u + a u * x) / Z x
  let m₁ : ℝ → ℝ := fun x ↦ ∑ u ∈ s, w u x * a u
  let μ₂ : ℝ → ℝ := fun x ↦ ∑ u ∈ s, w u x * (a u - m₁ x) ^ 2
  let μ₃ : ℝ → ℝ := fun x ↦ ∑ u ∈ s, w u x * (a u - m₁ x) ^ 3
  let μ₄ : ℝ → ℝ := fun x ↦ ∑ u ∈ s, w u x * (a u - m₁ x) ^ 4
  have hZ_pos : ∀ x, 0 < Z x := fun x ↦ Finset.sum_pos (fun u _ ↦ Real.exp_pos _) hs
  have hw_nn : ∀ u x, 0 ≤ w u x := fun u x ↦ div_nonneg (Real.exp_nonneg _) (hZ_pos x).le
  have hw_sum : ∀ x, ∑ u ∈ s, w u x = 1 := fun x ↦ by
    simp only [w, ← Finset.sum_div]; exact div_self (hZ_pos x).ne'
  have hw_cent : ∀ x, ∑ u ∈ s, w u x * (a u - m₁ x) = 0 := fun x ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum x, one_mul]; simp [m₁]
  have hexp_d : ∀ u x, HasDerivAt (fun y ↦ Real.exp (b u + a u * y))
      (Real.exp (b u + a u * x) * a u) x := fun u x ↦ by
    simpa using ((hasDerivAt_const x (b u)).fun_add ((hasDerivAt_id x).const_mul (a u))).exp
  have hZ_d : ∀ x, HasDerivAt Z (Z x * m₁ x) x := fun x ↦ by
    convert HasDerivAt.fun_sum fun u (_ : u ∈ s) ↦ hexp_d u x using 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [w]; field_simp [(hZ_pos x).ne']
  have hw_d : ∀ u x, HasDerivAt (w u) (w u x * (a u - m₁ x)) x := fun u x ↦ by
    convert (hexp_d u x).div (hZ_d x) (hZ_pos x).ne' using 1
    simp only [w]; field_simp [(hZ_pos x).ne']
  have hm₁_d : ∀ x, HasDerivAt m₁ (μ₂ x) x := fun x ↦ by
    convert HasDerivAt.fun_sum fun u (_ : u ∈ s) ↦ (hw_d u x).mul_const (a u) using 1
    have hd : ∑ u ∈ s, (w u x * (a u - m₁ x) * a u - w u x * (a u - m₁ x) ^ 2) =
        m₁ x * ∑ u ∈ s, w u x * (a u - m₁ x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [Finset.sum_sub_distrib, hw_cent x, mul_zero] at hd; exact (sub_eq_zero.mp hd).symm
  have hμ₂_d : ∀ x, HasDerivAt μ₂ (μ₃ x) x := fun x ↦ by
    convert HasDerivAt.fun_sum fun u (_ : u ∈ s) ↦
      (hw_d u x).mul (((hasDerivAt_const x (a u)).fun_sub (hm₁_d x)).pow 2) using 1
    simp only [μ₃, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    have he : ∑ u ∈ s, (w u x * (a u - m₁ x) * (a u - m₁ x) ^ 2 +
        w u x * (2 * (a u - m₁ x) ^ 1 * (0 - μ₂ x))) =
        (∑ u ∈ s, w u x * (a u - m₁ x) ^ 3) - 2 * μ₂ x * ∑ u ∈ s, w u x * (a u - m₁ x) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [he, hw_cent x, mul_zero, sub_zero]
  have hμ₃_d : ∀ x, HasDerivAt μ₃ (μ₄ x - 3 * μ₂ x ^ 2) x := fun x ↦ by
    convert HasDerivAt.fun_sum fun u (_ : u ∈ s) ↦
      (hw_d u x).mul (((hasDerivAt_const x (a u)).fun_sub (hm₁_d x)).pow 3) using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    have h1 : ∀ u : ι, w u x * (a u - m₁ x) * (a u - m₁ x) ^ 3 +
        w u x * (3 * (a u - m₁ x) ^ 2 * (0 - μ₂ x)) =
        w u x * (a u - m₁ x) ^ 4 - 3 * μ₂ x * (w u x * (a u - m₁ x) ^ 2) := fun u ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change μ₄ x - 3 * μ₂ x ^ 2 = μ₄ x - 3 * μ₂ x * μ₂ x; ring
  have hd4 : iteratedDeriv 4 (fun x ↦ c * Real.log (Z x)) =
      fun x ↦ c * (μ₄ x - 3 * μ₂ x ^ 2) := by
    have hd1 : iteratedDeriv 1 (fun x ↦ c * Real.log (Z x)) = fun x ↦ c * m₁ x := by
      ext x; rw [iteratedDeriv_one]
      have hd := ((hZ_d x).log (hZ_pos x).ne').const_mul c
      have he : c * ((Z x * m₁ x) / Z x) = c * m₁ x := by field_simp [(hZ_pos x).ne']
      rw [he] at hd; exact hd.deriv
    have hd2 : iteratedDeriv 2 (fun x ↦ c * Real.log (Z x)) = fun x ↦ c * μ₂ x := by
      ext x; rw [iteratedDeriv_succ, hd1]; exact ((hm₁_d x).const_mul c).deriv
    have hd3 : iteratedDeriv 3 (fun x ↦ c * Real.log (Z x)) = fun x ↦ c * μ₃ x := by
      ext x; rw [iteratedDeriv_succ, hd2]; exact ((hμ₂_d x).const_mul c).deriv
    ext x; rw [iteratedDeriv_succ, hd3]; exact ((hμ₃_d x).const_mul c).deriv
  have hm₁_bd : |m₁ t| ≤ M := (Finset.abs_sum_le_sum_abs _ _).trans <| by
    calc ∑ u ∈ s, |w u t * a u| = ∑ u ∈ s, w u t * |a u| :=
          Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nn u t)]
      _ ≤ ∑ u ∈ s, w u t * M :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (ha u hu) (hw_nn u t)
      _ = M := by rw [← Finset.sum_mul, hw_sum t, one_mul]
  have hμ_bd : ∀ k : ℕ, (∑ u ∈ s, w u t * |a u - m₁ t| ^ k) ≤ (2 * M) ^ k := fun k ↦ by
    calc ∑ u ∈ s, w u t * |a u - m₁ t| ^ k ≤ ∑ u ∈ s, w u t * (2 * M) ^ k :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (by linarith [ha u hu, hm₁_bd])) k) (hw_nn u t)
      _ = (2 * M) ^ k := by rw [← Finset.sum_mul, hw_sum t, one_mul]
  have hμ₂_bd : μ₂ t ≤ (2 * M) ^ 2 := by simpa only [μ₂, sq_abs] using hμ_bd 2
  have hμ₄_bd : μ₄ t ≤ (2 * M) ^ 4 := by
    have heq : μ₄ t = ∑ u ∈ s, w u t * |a u - m₁ t| ^ 4 := Finset.sum_congr rfl fun u _ ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    exact heq ▸ hμ_bd 4
  have hμ₂_nn : 0 ≤ μ₂ t := Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw_nn u t) (sq_nonneg _)
  have hμ₄_nn : 0 ≤ μ₄ t := Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw_nn u t) (by positivity)
  have hcombo : |μ₄ t - 3 * μ₂ t ^ 2| ≤ 48 * M ^ 4 := by
    have hsq : 3 * μ₂ t ^ 2 ≤ 3 * ((2 * M) ^ 2) ^ 2 := by gcongr
    have h48 : 3 * ((2 * M) ^ 2) ^ 2 = 48 * M ^ 4 := by ring
    have h16 : (2 * M) ^ 4 = 16 * M ^ 4 := by ring
    exact abs_le.mpr ⟨by linarith [sq_nonneg (μ₂ t), pow_nonneg hM 4],
      by linarith [sq_nonneg (μ₂ t), pow_nonneg hM 4]⟩
  rw [congrFun hd4 t, abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hcombo hc

private lemma smoothNetMax_update_eq (n r : ℕ) (𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ))
    (β : ℝ) (ξ : PairIdx n → ℝ) (p : PairIdx n) :
    (fun t : ℝ ↦ smoothNetMax n r 𝒩 β (Function.update ξ p t)) =
      fun t : ℝ ↦ ((n : ℝ) * β)⁻¹ *
        Real.log (∑ U ∈ 𝒩, Real.exp
          ((β * (2 / Real.sqrt n) * ∑ q ∈ Finset.univ.erase p, ξ q * (U * Uᵀ) q.1.1 q.1.2) +
            (β * (2 / Real.sqrt n) * (U * Uᵀ) p.1.1 p.1.2) * t)) := by
  ext t; rw [smoothNetMax_def]; congr 2
  refine Finset.sum_congr rfl fun U _ ↦ congrArg Real.exp ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
  have hrest : ∑ q ∈ Finset.univ.erase p, Function.update ξ p t q * (U * Uᵀ) q.1.1 q.1.2 =
      ∑ q ∈ Finset.univ.erase p, ξ q * (U * Uᵀ) q.1.1 q.1.2 :=
    Finset.sum_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hrest]; ring

theorem contDiff_smoothNetMax_update (n r : ℕ) {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)}
    (h𝒩 : 𝒩.Nonempty) (β : ℝ) (ξ : PairIdx n → ℝ) (p : PairIdx n) :
    ContDiff ℝ 4 (fun t : ℝ ↦ smoothNetMax n r 𝒩 β (Function.update ξ p t)) := by
  rw [smoothNetMax_update_eq]
  refine contDiff_const.mul ((ContDiff.sum fun U _ ↦
    (contDiff_const.add (contDiff_const.mul contDiff_id)).exp).log fun t ↦ ?_)
  exact (Finset.sum_pos (fun U _ ↦ Real.exp_pos _) h𝒩).ne'

/-- Fourth-derivative bound for `smoothNetMax` along a single edge coordinate `p : PairIdx n`. -/
theorem abs_iteratedDeriv_four_smoothNetMax_update_le {n r : ℕ} (hn : 1 ≤ n)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : 𝒩.Nonempty)
    (hU : ∀ U ∈ 𝒩, U ∈ Matrix.unitRowMatrices n r) {β : ℝ} (hβ : 0 < β)
    (ξ : PairIdx n → ℝ) (p : PairIdx n) (t : ℝ) :
    |iteratedDeriv 4 (fun s : ℝ ↦ smoothNetMax n r 𝒩 β (Function.update ξ p s)) t| ≤
      768 * β ^ 3 / (n : ℝ) ^ 3 := by
  rw [smoothNetMax_update_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : Matrix (Fin n) (Fin r) ℝ → ℝ :=
    fun U ↦ β * (2 / Real.sqrt n) * (U * Uᵀ) p.1.1 p.1.2
  have ha : ∀ U ∈ 𝒩, |a U| ≤ 2 * β / Real.sqrt n := fun U hUm ↦ by
    have h1 := Matrix.abs_apply_le_one_of_mem_elliptope
      (Matrix.mul_transpose_self_mem_elliptope (hU U hUm)) p.1.1 p.1.2
    simp only [a, abs_mul, abs_of_pos hβ, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.sqrt n)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hbd := abs_iteratedDeriv_four_logSumExp_affine_le 𝒩 h𝒩 a
    (fun U ↦ β * (2 / Real.sqrt n) * ∑ q ∈ Finset.univ.erase p, ξ q * (U * Uᵀ) q.1.1 q.1.2)
    (by positivity : 0 ≤ ((n : ℝ) * β)⁻¹) ha t
  refine hbd.trans_eq ?_
  have hsq : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn_pos.le]
  rw [div_pow, mul_pow, hsq]; field_simp; ring

private lemma isProbabilityMeasure_map_boolSign :
    IsProbabilityMeasure (bernoulliHalf.map boolSign) :=
  ⟨by rw [Measure.map_apply measurable_boolSign .univ, Set.preimage_univ, measure_univ]⟩

private lemma moment_match_gaussian_boolSign : ∀ k ≤ 3,
    ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 = ∫ t : ℝ, t ^ k ∂(bernoulliHalf.map boolSign) := by
  intro k hk
  rw [integral_map measurable_boolSign.aemeasurable (by fun_prop),
    integral_boolSign_pow_bernoulliHalf]
  interval_cases k
  · simp
  · simp [integral_id_gaussianReal]
  · simp [TauCeti.Probability.integral_sq_gaussianReal]
  · rw [show (if Even 3 then (1 : ℝ) else 0) = 0 by simp [show Odd 3 by decide]]
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1

private lemma integrable_abs_pow_four_map_boolSign :
    Integrable (fun t : ℝ ↦ |t| ^ (3 + 1)) (bernoulliHalf.map boolSign) := by
  rw [integrable_map_measure (by fun_prop) measurable_boolSign.aemeasurable]
  exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun b ↦ by simp [abs_boolSign])

private lemma integrable_abs_pow_four_gaussianReal :
    Integrable (fun t : ℝ ↦ |t| ^ (3 + 1)) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal' (μ := 0) (v := 1) 4
    (by simp)).integrable_norm_rpow (by norm_num) (by simp)

private lemma integral_abs_pow_four_gaussianReal_eq :
    ∫ t : ℝ, |t| ^ (3 + 1) ∂gaussianReal 0 1 = 3 := by
  have hpow : ∀ t : ℝ, |t| ^ (3 + 1) = (t - 0) ^ 4 := fun t ↦ by
    rw [sub_zero, show (3 + 1 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  simp_rw [hpow]; simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private lemma integral_abs_pow_four_map_boolSign_eq :
    ∫ t : ℝ, |t| ^ (3 + 1) ∂(bernoulliHalf.map boolSign) = 1 := by
  rw [integral_map measurable_boolSign.aemeasurable (by fun_prop)]
  have h1 : (fun b : Bool ↦ |boolSign b| ^ (3 + 1)) = fun _ ↦ (1 : ℝ) := by
    ext b; simp [abs_boolSign]
  rw [h1]; simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Single-coordinate degree-3 Taylor moment-matching error between `gaussianReal 0 1` and
`boolSign` under `bernoulliHalf`. -/
theorem abs_integral_gaussianReal_sub_integral_boolSign_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ 4 g) {M : ℝ} (hM : ∀ t, |iteratedDeriv 4 g t| ≤ M) :
    |∫ t, g t ∂gaussianReal 0 1 - ∫ b, g (boolSign b) ∂bernoulliHalf| ≤ M / 6 := by
  have hprob := isProbabilityMeasure_map_boolSign
  have hmap_g : ∫ b, g (boolSign b) ∂bernoulliHalf = ∫ t, g t ∂(bernoulliHalf.map boolSign) :=
    (integral_map measurable_boolSign.aemeasurable hg.continuous.aestronglyMeasurable).symm
  have hlin := TauCeti.Probability.abs_integral_sub_integral_le (μ := gaussianReal 0 1)
    (ν := bernoulliHalf.map boolSign) (r := 3) hg hM integrable_abs_pow_four_gaussianReal
    integrable_abs_pow_four_map_boolSign moment_match_gaussian_boolSign
  rw [integral_abs_pow_four_gaussianReal_eq, integral_abs_pow_four_map_boolSign_eq] at hlin
  rw [hmap_g]; refine hlin.trans_eq ?_; norm_num [Nat.factorial]; ring

private lemma integrable_smoothNetMax_pi {n r : ℕ} (hn : 1 ≤ n)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : 𝒩.Nonempty)
    (hU : ∀ U ∈ 𝒩, U ∈ Matrix.unitRowMatrices n r) {β : ℝ} (hβ : 0 < β)
    (ρ : PairIdx n → Measure ℝ) [∀ p, IsProbabilityMeasure (ρ p)]
    (habs : ∀ p, Integrable (fun t : ℝ ↦ |t|) (ρ p)) :
    Integrable (smoothNetMax n r 𝒩 β) (Measure.pi ρ) := by
  have hint_sum : Integrable (fun ξ : PairIdx n → ℝ ↦
      Real.log (𝒩.card : ℝ) / ((n : ℝ) * β) +
        (2 / ((n : ℝ) * Real.sqrt n)) * ∑ p : PairIdx n, |ξ p|) (Measure.pi ρ) :=
    (integrable_const _).add ((integrable_finsetSum Finset.univ fun p _ ↦
      (measurePreserving_eval ρ p).integrable_comp_of_integrable (habs p)).const_mul _)
  exact hint_sum.mono' (measurable_smoothNetMax n r 𝒩 β).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ (Real.norm_eq_abs _).trans_le (abs_smoothNetMax_le hn h𝒩 hU hβ ξ))

private lemma integrable_abs_map_boolSign :
    Integrable (fun t : ℝ ↦ |t|) (bernoulliHalf.map boolSign) := by
  rw [integrable_map_measure (by fun_prop) measurable_boolSign.aemeasurable]
  exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun b ↦ by simp [abs_boolSign])

private lemma integrable_smoothNetMax_hybrid {n r m : ℕ} (e : Fin m ≃ PairIdx n) (hn : 1 ≤ n)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : 𝒩.Nonempty)
    (hU : ∀ U ∈ 𝒩, U ∈ Matrix.unitRowMatrices n r) {β : ℝ} (hβ : 0 < β) (s : Fin m → Bool) :
    Integrable (fun z : Fin m → ℝ ↦
        smoothNetMax n r 𝒩 β (MeasurableEquiv.piCongrLeft (fun _ : PairIdx n ↦ ℝ) e z))
      (Measure.pi fun i ↦ if s i then bernoulliHalf.map boolSign else gaussianReal 0 1) := by
  let ν := bernoulliHalf.map boolSign
  have hprob_ν := isProbabilityMeasure_map_boolSign
  let ρ : PairIdx n → Measure ℝ := fun p ↦ if s (e.symm p) then ν else gaussianReal 0 1
  have hprob_ρ : ∀ p, IsProbabilityMeasure (ρ p) := fun p ↦ by
    dsimp [ρ]; split_ifs <;> infer_instance
  have habs_ρ : ∀ p, Integrable (fun t : ℝ ↦ |t|) (ρ p) := fun p ↦ by
    dsimp [ρ]; split_ifs
    · exact integrable_abs_map_boolSign
    · exact TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hpi : (Measure.pi fun i ↦ ρ (e i)) =
      Measure.pi fun i ↦ if s i then ν else gaussianReal 0 1 := by congr 1; ext i; simp [ρ]
  have hint := (measurePreserving_piCongrLeft ρ e).integrable_comp_of_integrable
    (integrable_smoothNetMax_pi hn h𝒩 hU hβ ρ habs_ρ)
  rwa [hpi] at hint

private lemma measurePreserving_boolSign_pi (n : ℕ) :
    MeasurePreserving (fun (ω : GnpSample n) (p : PairIdx n) ↦ boolSign (ω p))
      (gnpMeasure n) (Measure.pi fun _ : PairIdx n ↦ bernoulliHalf.map boolSign) := by
  rw [gnpMeasure_eq_pi_bernoulliHalf]
  exact measurePreserving_pi _ _ fun _ ↦ ⟨measurable_boolSign, rfl⟩

/-- Coordinatewise Lindeberg replacement for `smoothNetMax` between i.i.d. `N(0, 1)` entries and
i.i.d. `boolSign` entries under `gnpMeasure n`. -/
theorem abs_integral_smoothNetMax_gaussian_sub_sign_le {n r : ℕ} (hn : 1 ≤ n)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (h𝒩 : 𝒩.Nonempty)
    (hU : ∀ U ∈ 𝒩, U ∈ Matrix.unitRowMatrices n r) {β : ℝ} (hβ : 0 < β) :
    |∫ g : PairIdx n → ℝ, smoothNetMax n r 𝒩 β g ∂(Measure.pi fun _ ↦ gaussianReal 0 1) -
        ∫ ω : GnpSample n, smoothNetMax n r 𝒩 β (fun p ↦ boolSign (ω p)) ∂gnpMeasure n| ≤
      64 * β ^ 3 / (n : ℝ) := by
  classical
  have hprob_ν := isProbabilityMeasure_map_boolSign
  let e : Fin (Fintype.card (PairIdx n)) ≃ PairIdx n := (Fintype.equivFin (PairIdx n)).symm
  let φ := MeasurableEquiv.piCongrLeft (fun _ : PairIdx n ↦ ℝ) e
  let f : (Fin (Fintype.card (PairIdx n)) → ℝ) → ℝ := fun z ↦ smoothNetMax n r 𝒩 β (φ z)
  have hφ_upd : ∀ (z : Fin (Fintype.card (PairIdx n)) → ℝ) i t,
      φ (Function.update z i t) = Function.update (φ z) (e i) t := fun z i t ↦ by
    ext p
    simp only [φ, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply]
    obtain ⟨j, rfl⟩ := e.surjective p; by_cases hij : j = i
    · subst hij; simp
    · simp [Function.update_of_ne hij, Function.update_of_ne (fun h ↦ hij (e.injective h))]
  have hsm : ∀ z i, ContDiff ℝ (3 + 1) fun t ↦ f (Function.update z i t) := fun z i ↦ by
    dsimp only [f]; simp_rw [hφ_upd]; exact contDiff_smoothNetMax_update n r h𝒩 β (φ z) (e i)
  have hM : ∀ z i t, |iteratedDeriv (3 + 1) (fun s ↦ f (Function.update z i s)) t| ≤
      768 * β ^ 3 / (n : ℝ) ^ 3 := fun z i t ↦ by
    dsimp only [f]; simp_rw [hφ_upd]
    exact abs_iteratedDeriv_four_smoothNetMax_update_le hn h𝒩 hU hβ (φ z) (e i) t
  have hlin := TauCeti.Probability.abs_integral_pi_sub_integral_pi_le (r := 3)
    (fun _ ↦ gaussianReal 0 1) (fun _ ↦ bernoulliHalf.map boolSign)
    (fun _ ↦ integrable_abs_pow_four_gaussianReal) (fun _ ↦ integrable_abs_pow_four_map_boolSign)
    (fun _ ↦ moment_match_gaussian_boolSign)
    (fun s ↦ integrable_smoothNetMax_hybrid e hn h𝒩 hU hβ s) hsm hM
  have hG_eq : ∫ g : PairIdx n → ℝ, smoothNetMax n r 𝒩 β g
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = ∫ z, f z ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ((measurePreserving_piCongrLeft (fun _ : PairIdx n ↦ gaussianReal 0 1) e).integral_comp'
      (smoothNetMax n r 𝒩 β)).symm
  have hR_eq : ∫ ω : GnpSample n, smoothNetMax n r 𝒩 β (fun p ↦ boolSign (ω p)) ∂gnpMeasure n =
      ∫ z, f z ∂(Measure.pi fun _ ↦ bernoulliHalf.map boolSign) := by
    have h1 : ∫ ω, smoothNetMax n r 𝒩 β (fun p ↦ boolSign (ω p)) ∂gnpMeasure n =
        ∫ ξ, smoothNetMax n r 𝒩 β ξ ∂(Measure.pi fun _ ↦ bernoulliHalf.map boolSign) := by
      rw [← (measurePreserving_boolSign_pi n).map_eq, integral_map
        (measurePreserving_boolSign_pi n).measurable.aemeasurable
        (measurable_smoothNetMax n r 𝒩 β).aestronglyMeasurable]
    exact h1.trans ((measurePreserving_piCongrLeft (fun _ : PairIdx n ↦ bernoulliHalf.map boolSign)
      e).integral_comp' (smoothNetMax n r 𝒩 β)).symm
  have hm_le : (Fintype.card (PairIdx n) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hnat : 2 * (n * (n - 1) / 2) ≤ n ^ 2 := by
      simpa [sq] using
        (Nat.mul_div_le (n * (n - 1)) 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    rw [card_pairIdx n]
    have hreal : 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  rw [hG_eq, hR_eq]; refine hlin.trans ?_
  simp only [integral_abs_pow_four_gaussianReal_eq, integral_abs_pow_four_map_boolSign_eq,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hterm_eq : (768 * β ^ 3 / (n : ℝ) ^ 3) / (((3 + 1).factorial : ℕ) : ℝ) * (3 + 1) =
      128 * β ^ 3 / (n : ℝ) ^ 3 := by norm_num [Nat.factorial]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hterm_eq]
  calc (Fintype.card (PairIdx n) : ℝ) * (128 * β ^ 3 / (n : ℝ) ^ 3)
      ≤ ((n : ℝ) ^ 2 / 2) * (128 * β ^ 3 / (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = 64 * β ^ 3 / (n : ℝ) := by field_simp; ring

end SmoothMaxAndLindeberg

/-! ### 3. Expected Operator Norm of Sub-Gaussian Wigner Matrices -/

section OperatorNorm

private def upperWigner (n : ℕ) (ξ : PairIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i < j then ξ ⟨(i, j), h⟩ / Real.sqrt n else 0

private lemma wignerMatrixOf_eq_upper_add_transpose (n : ℕ) (ξ : PairIdx n → ℝ) :
    wignerMatrixOf n ξ = upperWigner n ξ + (upperWigner n ξ)ᵀ := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [upperWigner, hij, hij.ne, hij.not_gt]
  · simp [upperWigner]
  · simp [upperWigner, hji, hji.ne', hji.not_gt]

private lemma continuous_upperWigner (n : ℕ) :
    Continuous fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ := by
  refine continuous_matrix fun i j ↦ ?_; by_cases h : i < j
  · simp only [upperWigner, Matrix.of_apply, h, ↓reduceDIte]
    exact (continuous_apply (⟨(i, j), h⟩ : PairIdx n)).div_const _
  · simp only [upperWigner, Matrix.of_apply, h, ↓reduceDIte]; exact continuous_const

private lemma continuous_toEuclideanCLM_real (n : ℕ) :
    Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.toEuclideanLin.toContinuousLinearMap :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap).toLinearMap.continuous_of_finiteDimensional

private lemma iIndepFun_upperWigner {n : ℕ} (μ : PairIdx n → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] :
    iIndepFun (fun (p : Fin n × Fin n) (ξ : PairIdx n → ℝ) ↦ upperWigner n ξ p.1 p.2)
      (Measure.pi μ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  by_cases hzero : ∃ p ∈ S, ¬ p.1 < p.2 ∧ (0 : ℝ) ∉ sets p
  · obtain ⟨p₀, hp₀, hp₀_lt, hp₀_zero⟩ := hzero
    have hpre0 : (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p₀.1 p₀.2) ⁻¹' sets p₀ = ∅ := by
      ext ξ; simp [upperWigner, hp₀_lt, hp₀_zero]
    have hinter : (⋂ p ∈ S, (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p) = ∅ :=
      Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hp₀).trans hpre0.subset)
    rw [hinter, measure_empty]; exact (Finset.prod_eq_zero hp₀ (by rw [hpre0, measure_empty])).symm
  · push Not at hzero
    let S₁ : Finset (Fin n × Fin n) := S.filter fun p ↦ p.1 < p.2
    have huniv : ∀ p ∈ S, p.2 ≤ p.1 →
        (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p = Set.univ := fun p hp hle ↦ by
      ext ξ; simp [upperWigner, not_lt.mpr hle, hzero p hp hle]
    have hinter_eq : (⋂ p ∈ S, (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p) =
        ⋂ p ∈ S₁, (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p := by
      ext ξ; simp only [Set.mem_iInter, S₁, Finset.mem_filter]
      refine ⟨fun h p hp ↦ h p hp.1, fun h p hp ↦ ?_⟩
      rcases lt_or_ge p.1 p.2 with hlt | hle
      · exact h p ⟨hp, hlt⟩
      · rw [huniv p hp hle]; trivial
    have hprod_eq : (∏ p ∈ S, Measure.pi μ
        ((fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p)) =
        ∏ p ∈ S₁, Measure.pi μ ((fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun p ↦ p.1 < p.2)]
      have hone : (∏ p ∈ S.filter (fun p ↦ ¬ p.1 < p.2), Measure.pi μ
          ((fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p)) = 1 :=
        Finset.prod_eq_one fun p hp ↦ by
          rw [huniv p (Finset.mem_filter.mp hp).1 (not_lt.mp (Finset.mem_filter.mp hp).2),
            measure_univ]
      rw [hone, mul_one]
    let T : Finset (PairIdx n) := Finset.univ.filter fun q ↦ q.1 ∈ S₁
    let g : PairIdx n → (PairIdx n → ℝ) → ℝ := fun q ξ ↦ ξ q / Real.sqrt n
    have hindep_g : iIndepFun g (Measure.pi μ) := (iIndepFun_pi (μ := μ) fun _ ↦
      aemeasurable_id).comp (fun _ x ↦ x / Real.sqrt n) (fun _ ↦ by fun_prop)
    have hbij_inter : (⋂ p ∈ S₁, (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p) =
        ⋂ q ∈ T, g q ⁻¹' sets q.1 := by
      ext ξ
      simp only [Set.mem_iInter, T, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage]
      constructor
      · intro h q hq; simpa [g, upperWigner, q.2] using h q.1 hq
      · intro h p hp; simpa [g, upperWigner, (Finset.mem_filter.mp hp).2] using
          h ⟨p, (Finset.mem_filter.mp hp).2⟩ hp
    have hbij_prod : (∏ p ∈ S₁, Measure.pi μ
        ((fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ p.1 p.2) ⁻¹' sets p)) =
        ∏ q ∈ T, Measure.pi μ (g q ⁻¹' sets q.1) := by
      symm
      refine Finset.prod_bij (fun q _ ↦ q.1) (fun _ hq ↦ (Finset.mem_filter.mp hq).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
        (fun q _ ↦ by simp [g, upperWigner, q.2])
    rw [hinter_eq, hprod_eq, hbij_inter, hbij_prod]
    exact hindep_g.measure_inter_preimage_eq_mul T fun q hq ↦
      hsets q.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).1

private lemma hasSubgaussianMGF_id_map_boolSign :
    HasSubgaussianMGF id 1 (bernoulliHalf.map boolSign) := by
  have h1 : HasSubgaussianMGF boolSign ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2) bernoulliHalf :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
      measurable_boolSign.aemeasurable (ae_of_all _ fun b ↦ abs_le.mp (by simp [abs_boolSign]))
      integral_boolSign_bernoulliHalf
  have hc : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by ext; norm_num
  rw [hc] at h1; exact (HasSubgaussianMGF.id_map_iff measurable_boolSign.aemeasurable).mpr h1

private lemma hasSubgaussianMGF_id_gaussianReal : HasSubgaussianMGF id 1 (gaussianReal 0 1) where
  integrable_exp_mul := integrable_exp_mul_gaussianReal
  mgf_le t := by rw [mgf_id_gaussianReal]; simp

private lemma lintegral_ofReal_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f)
    {htail : ∀ k : ℕ, P.real {ω | 16 + (k : ℝ) < f ω} ≤ 2 * (64 / 65 : ℝ) ^ k} :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal 146 := by
  have hpt : ∀ ω : Ω, ENNReal.ofReal (f ω) ≤ ENNReal.ofReal 16 +
      ∑' k : ℕ, {ω' : Ω | 16 + (k : ℝ) < f ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω; by_cases h16 : f ω ≤ 16
    · exact (ENNReal.ofReal_le_ofReal h16).trans le_self_add
    · push Not at h16; let m : ℕ := Nat.ceil (f ω - 16)
      have hm_ind : ∀ k ∈ Finset.range m,
          {ω' : Ω | 16 + (k : ℝ) < f ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := fun k hk ↦ by
        simp [Set.indicator_of_mem (show ω ∈ {ω' | 16 + (k : ℝ) < f ω'} by
          rw [Set.mem_ofPred_eq]; linarith [Nat.lt_ceil.mp (Finset.mem_range.mp hk)])]
      have hsum_le : (m : ℝ≥0∞) ≤
          ∑' k : ℕ, {ω' : Ω | 16 + (k : ℝ) < f ω'}.indicator (fun _ ↦ 1) ω := by
        calc (m : ℝ≥0∞) = ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞) := by simp
          _ = ∑ k ∈ Finset.range m,
                {ω' : Ω | 16 + (k : ℝ) < f ω'}.indicator (fun _ ↦ 1) ω :=
              (Finset.sum_congr rfl hm_ind).symm
          _ ≤ _ := sum_le_tsum _
      have hadd : ENNReal.ofReal (16 + (m : ℝ)) = ENNReal.ofReal 16 + (m : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
      exact ((ENNReal.ofReal_le_ofReal (by linarith [Nat.le_ceil (f ω - 16)])).trans
        hadd.le).trans (add_le_add le_rfl hsum_le)
  have hmeas_ind : ∀ k : ℕ, Measurable
      ({ω' : Ω | 16 + (k : ℝ) < f ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) := fun k ↦
    measurable_const.indicator (measurableSet_lt measurable_const hf_meas)
  calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal 16 +
          ∑' k : ℕ, {ω' : Ω | 16 + (k : ℝ) < f ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal 16 + ∑' k : ℕ, P {ω' : Ω | 16 + (k : ℝ) < f ω'} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun k ↦ (hmeas_ind k).aemeasurable]
        exact congrArg (ENNReal.ofReal 16 + ·) <| tsum_congr fun k ↦ by
          rw [lintegral_indicator (measurableSet_lt measurable_const hf_meas),
            setLIntegral_const, one_mul]
    _ ≤ ENNReal.ofReal 16 + ∑' k : ℕ, ENNReal.ofReal (2 * (64 / 65 : ℝ) ^ k) := by
        gcongr with k; have hreal := ENNReal.ofReal_le_ofReal (htail k)
        rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hreal
    _ = ENNReal.ofReal 146 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2),
          tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        congr 1; norm_num

open scoped Matrix.Norms.L2Operator in
private lemma integrable_and_integral_opNorm_wignerMatrixOf_le {n : ℕ}
    (μ : PairIdx n → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
    (hμ : ∀ p, HasSubgaussianMGF id 1 (μ p)) :
    Integrable (fun ξ : PairIdx n → ℝ ↦
        ‖(wignerMatrixOf n ξ).toEuclideanLin.toContinuousLinearMap‖) (Measure.pi μ) ∧
      ∫ ξ : PairIdx n → ℝ,
          ‖(wignerMatrixOf n ξ).toEuclideanLin.toContinuousLinearMap‖ ∂(Measure.pi μ) ≤ 292 := by
  have hcont_U : Continuous fun ξ : PairIdx n → ℝ ↦
      ‖(upperWigner n ξ).toEuclideanLin.toContinuousLinearMap‖ :=
    continuous_norm.comp ((continuous_toEuclideanCLM_real n).comp (continuous_upperWigner n))
  have hcont_W : Continuous fun ξ : PairIdx n → ℝ ↦
      ‖(wignerMatrixOf n ξ).toEuclideanLin.toContinuousLinearMap‖ :=
    continuous_norm.comp ((continuous_toEuclideanCLM_real n).comp (continuous_wignerMatrixOf n))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun ξ : PairIdx 0 → ℝ ↦
        ‖(wignerMatrixOf 0 ξ).toEuclideanLin.toContinuousLinearMap‖) = 0 := by ext ξ; simp
    rw [hzero]; exact ⟨integrable_zero _ _ _, by simp⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let K : ℝ≥0 := ⟨(Real.sqrt n)⁻¹, by positivity⟩
  have hU_subG : ∀ i j : Fin n,
      HasSubgaussianMGF (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ i j) (K ^ 2) (Measure.pi μ) := by
    intro i j; by_cases hij : i < j
    · have hmap : HasSubgaussianMGF id 1 ((Measure.pi μ).map fun ξ : PairIdx n → ℝ ↦
          ξ ⟨(i, j), hij⟩) := by rw [(measurePreserving_eval μ ⟨(i, j), hij⟩).map_eq]; exact hμ _
      have hcoord : HasSubgaussianMGF (id ∘ fun ξ : PairIdx n → ℝ ↦ ξ ⟨(i, j), hij⟩) 1
          (Measure.pi μ) := HasSubgaussianMGF.of_map (measurable_pi_apply _).aemeasurable hmap
      have hc : (⟨(Real.sqrt n)⁻¹ ^ 2, sq_nonneg _⟩ * (1 : ℝ≥0)) = K ^ 2 := by
        apply NNReal.eq; change (Real.sqrt n)⁻¹ ^ 2 * 1 = (K : ℝ) ^ 2; rw [mul_one]; rfl
      have heq : (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ i j) =
          fun ξ ↦ (Real.sqrt n)⁻¹ * (id ∘ fun ξ ↦ ξ ⟨(i, j), hij⟩) ξ := by
        ext ξ; simp [upperWigner, hij, div_eq_inv_mul]
      rw [heq, ← hc]; exact hcoord.const_mul (Real.sqrt n)⁻¹
    · have hfun : (fun ξ : PairIdx n → ℝ ↦ upperWigner n ξ i j) = 0 := by
        ext ξ; simp [upperWigner, hij]
      rw [hfun]
      exact ⟨by simp, fun t ↦ by
        simp only [mgf_zero_fun, probReal_univ, NNReal.coe_pow, Real.one_le_exp_iff]
        positivity⟩
  let fU : (PairIdx n → ℝ) → ℝ := fun ξ ↦ ‖upperWigner n ξ‖
  have hmeas_U : Measurable fU := hcont_U.measurable
  have htail : ∀ k : ℕ, (Measure.pi μ).real {ξ : PairIdx n → ℝ | 16 + (k : ℝ) < fU ξ} ≤
      2 * (64 / 65 : ℝ) ^ k := fun k ↦ by
    let t : ℝ := (k : ℝ) * Real.sqrt n / 8
    have hscale : 8 * (K : ℝ) * (Real.sqrt (Fintype.card (Fin n)) +
        Real.sqrt (Fintype.card (Fin n)) + t) = 16 + (k : ℝ) := by
      simp only [Fintype.card_fin]
      change 8 * (Real.sqrt n)⁻¹ * (Real.sqrt n + Real.sqrt n + (k : ℝ) * Real.sqrt n / 8) = _
      have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp; ring
    have hmat := (iIndepFun_upperWigner μ).measureReal_matrix_l2_opNorm_gt_le hU_subG
      (by positivity : 0 ≤ t)
    rw [hscale] at hmat; refine hmat.trans ?_
    have hk_nat : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using Nat.le_mul_self k)
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 * n := by
      calc (k : ℝ) ≤ (k : ℝ) ^ 2 * 1 := by linarith
        _ ≤ (k : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (sq_nonneg _)
    have hexp_le : Real.exp (-(t ^ 2)) ≤ Real.exp (-(k : ℝ) / 64) := by
      apply Real.exp_le_exp.mpr
      have ht2 : t ^ 2 = (k : ℝ) ^ 2 * n / 64 := by
        dsimp [t]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [ht2]; linarith
    have hbase : Real.exp (-1 / 64 : ℝ) ≤ 64 / 65 := by
      rw [show (-1 / 64 : ℝ) = -(1 / 64) by ring, Real.exp_neg]
      have h65 : (65 / 64 : ℝ) ≤ Real.exp (1 / 64 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 64 : ℝ)]
      exact (inv_anti₀ (by norm_num) h65).trans_eq (by norm_num)
    calc 2 * Real.exp (-(t ^ 2)) ≤ 2 * Real.exp (-(k : ℝ) / 64) :=
          mul_le_mul_of_nonneg_left hexp_le zero_le_two
      _ = 2 * (Real.exp (-1 / 64 : ℝ)) ^ k := by rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ 2 * (64 / 65 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) hbase k) zero_le_two
  have hlint_U := lintegral_ofReal_le_of_tail hmeas_U (htail := htail)
  have hint_U : Integrable fU (Measure.pi μ) := ⟨hmeas_U.aestronglyMeasurable, by
    rw [hasFiniteIntegral_def]
    have heq : ∫⁻ ξ, ‖fU ξ‖ₑ ∂(Measure.pi μ) = ∫⁻ ξ, ENNReal.ofReal (fU ξ) ∂(Measure.pi μ) :=
      lintegral_congr fun ξ ↦ Real.eNorm_of_nonneg (norm_nonneg (upperWigner n ξ))
    exact heq ▸ hlint_U.trans_lt ENNReal.ofReal_lt_top⟩
  have hint_eq_U : ∫ ξ, fU ξ ∂(Measure.pi μ) ≤ 146 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
      hmeas_U.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_U).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hW_le : ∀ ξ : PairIdx n → ℝ,
      ‖(wignerMatrixOf n ξ).toEuclideanLin.toContinuousLinearMap‖ ≤ 2 * fU ξ := fun ξ ↦ by
    change ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (wignerMatrixOf n ξ)‖ ≤ _
    rw [← Matrix.l2_opNorm_def, wignerMatrixOf_eq_upper_add_transpose]
    have htr : ‖(upperWigner n ξ)ᵀ‖ = ‖upperWigner n ξ‖ := by
      simpa using Matrix.l2_opNorm_conjTranspose (upperWigner n ξ)
    exact (norm_add_le _ _).trans_eq (by rw [htr]; dsimp [fU]; ring)
  have hint_W : Integrable (fun ξ : PairIdx n → ℝ ↦
      ‖(wignerMatrixOf n ξ).toEuclideanLin.toContinuousLinearMap‖) (Measure.pi μ) :=
    (hint_U.const_mul 2).mono' hcont_W.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hW_le ξ))
  refine ⟨hint_W, (integral_mono hint_W (hint_U.const_mul 2) hW_le).trans <| by
    rw [integral_const_mul]; linarith⟩

/-- Integrability of `ω ↦ ‖(wignerSignMatrix n ω).toEuclideanLin.toContinuousLinearMap‖` under
`gnpMeasure n`. -/
theorem integrable_opNorm_wignerSignMatrix (n : ℕ) :
    Integrable (fun ω : GnpSample n ↦
      ‖(wignerSignMatrix n ω).toEuclideanLin.toContinuousLinearMap‖) (gnpMeasure n) := by
  have hprob := isProbabilityMeasure_map_boolSign
  have hint := (integrable_and_integral_opNorm_wignerMatrixOf_le
    (fun _ : PairIdx n ↦ bernoulliHalf.map boolSign)
    (fun _ ↦ hasSubgaussianMGF_id_map_boolSign)).1
  simpa only [Function.comp_def, wignerMatrixOf_boolSign] using
    (measurePreserving_boolSign_pi n).integrable_comp_of_integrable hint

/-- Uniform `O(1)` bound on the expected Euclidean operator norm of `wignerSignMatrix n ω`. -/
theorem integral_opNorm_wignerSignMatrix_le (n : ℕ) :
    ∫ ω : GnpSample n,
      ‖(wignerSignMatrix n ω).toEuclideanLin.toContinuousLinearMap‖ ∂gnpMeasure n ≤ 292 := by
  have hprob := isProbabilityMeasure_map_boolSign
  have hle := (integrable_and_integral_opNorm_wignerMatrixOf_le
    (fun _ : PairIdx n ↦ bernoulliHalf.map boolSign)
    (fun _ ↦ hasSubgaussianMGF_id_map_boolSign)).2
  have hcont : Continuous fun ξ : PairIdx n → ℝ ↦
      ‖(wignerMatrixOf n ξ).toEuclideanLin.toContinuousLinearMap‖ :=
    continuous_norm.comp ((continuous_toEuclideanCLM_real n).comp (continuous_wignerMatrixOf n))
  have heq : ∫ ω : GnpSample n,
        ‖(wignerSignMatrix n ω).toEuclideanLin.toContinuousLinearMap‖ ∂gnpMeasure n =
      ∫ ξ : PairIdx n → ℝ, ‖(wignerMatrixOf n ξ).toEuclideanLin.toContinuousLinearMap‖
        ∂(Measure.pi fun _ : PairIdx n ↦ bernoulliHalf.map boolSign) := by
    rw [← (measurePreserving_boolSign_pi n).map_eq, integral_map
      (measurePreserving_boolSign_pi n).measurable.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only; rw [wignerMatrixOf_boolSign]
  exact heq ▸ hle

/-- Integrability of `g ↦ ‖(wignerMatrixOf n g).toEuclideanLin.toContinuousLinearMap‖` under the
i.i.d. standard Gaussian product measure. -/
theorem integrable_opNorm_wignerMatrixOf_gaussian (n : ℕ) :
    Integrable (fun g : PairIdx n → ℝ ↦
      ‖(wignerMatrixOf n g).toEuclideanLin.toContinuousLinearMap‖)
      (Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1) :=
  (integrable_and_integral_opNorm_wignerMatrixOf_le
    (fun _ : PairIdx n ↦ gaussianReal 0 1) (fun _ ↦ hasSubgaussianMGF_id_gaussianReal)).1

/-- Uniform `O(1)` bound on the expected Euclidean operator norm of the zero-diagonal Gaussian
Wigner matrix `wignerMatrixOf n g`. -/
theorem integral_opNorm_wignerMatrixOf_gaussian_le (n : ℕ) :
    ∫ g : PairIdx n → ℝ, ‖(wignerMatrixOf n g).toEuclideanLin.toContinuousLinearMap‖
      ∂(Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1) ≤ 292 :=
  (integrable_and_integral_opNorm_wignerMatrixOf_le
    (fun _ : PairIdx n ↦ gaussianReal 0 1) (fun _ ↦ hasSubgaussianMGF_id_gaussianReal)).2

end OperatorNorm

/-! ### 4. Main Step 2 Theorems: Lindeberg Invariance & McDiarmid Concentration -/

section MainStep2

private lemma hasBoundedDifferences_lowRankMax_wignerSignMatrix (n r : ℕ) :
    HasBoundedDifferences (fun ω : GnpSample n ↦ lowRankMax (wignerSignMatrix n ω) r)
      (fun _ : PairIdx n ↦ 4 / Real.sqrt n) := by
  rw [hasBoundedDifferences_iff]
  intro p ω₁ ω₂ hagree
  exact lowRankMax_wignerSignMatrix_sub_le hagree

theorem integrable_lowRankMax_wignerSignMatrix (n r : ℕ) :
    Integrable (fun ω : GnpSample n ↦ lowRankMax (wignerSignMatrix n ω) r) (gnpMeasure n) := by
  rw [gnpMeasure_eq_pi_bernoulliHalf]
  exact (hasBoundedDifferences_lowRankMax_wignerSignMatrix n r).integrable _
    (measurable_lowRankMax_wignerSignMatrix n r)

private lemma lowRankMax_zero_eq (n r : ℕ) :
    lowRankMax (0 : Matrix (Fin n) (Fin n) ℝ) r = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact lowRankMax_zero 0
  · obtain ⟨U, _, hU⟩ := exists_unitRowMatrices_eq_lowRankMax hr (0 : Matrix (Fin n) (Fin n) ℝ)
    simpa using hU.symm

theorem integrable_lowRankMax_wignerMatrixOf_gaussian (n r : ℕ) :
    Integrable (fun g : PairIdx n → ℝ ↦ lowRankMax (wignerMatrixOf n g) r)
      (Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1) := by
  have hmeas : Measurable (fun g : PairIdx n → ℝ ↦ lowRankMax (wignerMatrixOf n g) r) :=
    (measurable_lowRankMax n r).comp (measurable_wignerMatrixOf n)
  have hbound : ∀ g : PairIdx n → ℝ, ‖lowRankMax (wignerMatrixOf n g) r‖ ≤
      ∑ i : Fin n, ∑ j : Fin n, |wignerMatrixOf n g i j| := fun g ↦ by
    rw [Real.norm_eq_abs, ← sub_zero (lowRankMax (wignerMatrixOf n g) r), ← lowRankMax_zero_eq n r]
    simpa using abs_lowRankMax_sub_le (wignerMatrixOf n g) 0
  have hint_sum : Integrable (fun g : PairIdx n → ℝ ↦
      ∑ i : Fin n, ∑ j : Fin n, |wignerMatrixOf n g i j|)
      (Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1) := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [wignerMatrixOf_apply_self, abs_zero]; exact integrable_zero _ _ _
    · simp_rw [wignerMatrixOf_apply_ne _ hij, abs_div, abs_of_nonneg (Real.sqrt_nonneg n)]
      have hmp := measurePreserving_eval (fun _ : PairIdx n ↦ gaussianReal 0 1) (ordPair hij)
      exact (hmp.integrable_comp_of_integrable
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).div_const _
  exact hint_sum.mono' hmeas.aestronglyMeasurable (ae_of_all _ hbound)

private lemma integrable_netLowRankMax_of_unitRowMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n r : ℕ} {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW_meas : Measurable W) (hW_int : ∀ i j, Integrable (fun ω ↦ |W ω i j|) P)
    {𝒩 : Finset (Matrix (Fin n) (Fin r) ℝ)} (hU : ∀ U ∈ 𝒩, U ∈ Matrix.unitRowMatrices n r) :
    Integrable (fun ω ↦ netLowRankMax (W ω) 𝒩) P := by
  have hmeas : Measurable (fun ω ↦ netLowRankMax (W ω) 𝒩) :=
    (measurable_netLowRankMax 𝒩).comp hW_meas
  have hbound : ∀ ω, ‖netLowRankMax (W ω) 𝒩‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |W ω i j| := by
    intro ω; rw [Real.norm_eq_abs]; by_cases h𝒩 : 𝒩.Nonempty
    · obtain ⟨U, hUmem, hUeq⟩ := exists_mem_eq_netLowRankMax (W ω) h𝒩; rw [← hUeq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Matrix.abs_apply_le_one_of_mem_elliptope
        (Matrix.mul_transpose_self_mem_elliptope (hU U hUmem)) i j)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h𝒩, netLowRankMax_empty, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hW_int i j).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ hbound)

private lemma abs_integral_lowRankMax_sub_smoothNetMax_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n r : ℕ} (hn : 1 ≤ n) {δ : ℝ≥0} (hδ : δ ≠ 0)
    (h𝒩 : (rowNet n r δ).Nonempty) {β : ℝ} (hβ : 0 < β) {ξ : Ω → PairIdx n → ℝ}
    (h_lrm : Integrable (fun ω ↦ lowRankMax (wignerMatrixOf n (ξ ω)) r) P)
    (h_net : Integrable (fun ω ↦ netLowRankMax (wignerMatrixOf n (ξ ω)) (rowNet n r δ)) P)
    (h_sm : Integrable (fun ω ↦ smoothNetMax n r (rowNet n r δ) β (ξ ω)) P)
    (h_op : Integrable (fun ω ↦
      ‖(wignerMatrixOf n (ξ ω)).toEuclideanLin.toContinuousLinearMap‖) P)
    (h_op_bd : ∫ ω, ‖(wignerMatrixOf n (ξ ω)).toEuclideanLin.toContinuousLinearMap‖ ∂P ≤ 292) :
    |(∫ ω, lowRankMax (wignerMatrixOf n (ξ ω)) r ∂P) / n -
        ∫ ω, smoothNetMax n r (rowNet n r δ) β (ξ ω) ∂P| ≤
      2 * (δ : ℝ) * 292 + Real.log ((rowNet n r δ).card : ℝ) / ((n : ℝ) * β) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : |(∫ ω, lowRankMax (wignerMatrixOf n (ξ ω)) r ∂P -
        ∫ ω, netLowRankMax (wignerMatrixOf n (ξ ω)) (rowNet n r δ) ∂P) / n| ≤
      2 * (δ : ℝ) * 292 := by
    have hpt := integral_mono (h_lrm.sub h_net) (h_op.const_mul (2 * (n : ℝ) * (δ : ℝ)))
      fun ω ↦ (lowRankMax_sub_netLowRankMax_rowNet_le hδ (wignerMatrixOf n (ξ ω))).2
    have hnn : 0 ≤ ∫ ω, lowRankMax (wignerMatrixOf n (ξ ω)) r -
        netLowRankMax (wignerMatrixOf n (ξ ω)) (rowNet n r δ) ∂P :=
      integral_nonneg fun ω ↦ (lowRankMax_sub_netLowRankMax_rowNet_le hδ (wignerMatrixOf n (ξ ω))).1
    dsimp only [Pi.sub_apply] at hpt
    rw [integral_sub h_lrm h_net] at hpt hnn; rw [integral_const_mul] at hpt
    rw [abs_div, abs_of_pos hn_pos, abs_of_nonneg hnn, div_le_iff₀ hn_pos]
    exact hpt.trans <| (mul_le_mul_of_nonneg_left h_op_bd (by positivity)).trans_eq (by ring)
  have h2 : |(∫ ω, netLowRankMax (wignerMatrixOf n (ξ ω)) (rowNet n r δ) ∂P) / n -
        ∫ ω, smoothNetMax n r (rowNet n r δ) β (ξ ω) ∂P| ≤
      Real.log ((rowNet n r δ).card : ℝ) / ((n : ℝ) * β) := by
    have hpt := integral_mono (h_sm.sub (h_net.div_const n)) (integrable_const _)
      fun ω ↦ (smoothNetMax_sub_netLowRankMax_bounds hn h𝒩 hβ (ξ ω)).2
    have hnn : 0 ≤ ∫ ω, smoothNetMax n r (rowNet n r δ) β (ξ ω) -
        netLowRankMax (wignerMatrixOf n (ξ ω)) (rowNet n r δ) / n ∂P :=
      integral_nonneg fun ω ↦ (smoothNetMax_sub_netLowRankMax_bounds hn h𝒩 hβ (ξ ω)).1
    dsimp only [Pi.sub_apply] at hpt
    rw [integral_sub h_sm (h_net.div_const n), integral_div] at hpt hnn
    rw [integral_const, probReal_univ, one_smul] at hpt; rwa [abs_sub_comm, abs_of_nonneg hnn]
  have hid : (∫ ω, lowRankMax (wignerMatrixOf n (ξ ω)) r ∂P) / n -
        ∫ ω, smoothNetMax n r (rowNet n r δ) β (ξ ω) ∂P =
      ((∫ ω, lowRankMax (wignerMatrixOf n (ξ ω)) r ∂P -
          ∫ ω, netLowRankMax (wignerMatrixOf n (ξ ω)) (rowNet n r δ) ∂P) / n) +
        ((∫ ω, netLowRankMax (wignerMatrixOf n (ξ ω)) (rowNet n r δ) ∂P) / n -
          ∫ ω, smoothNetMax n r (rowNet n r δ) β (ξ ω) ∂P) := by ring
  rw [hid]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma lindeberg_param_bounds {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    let δ : ℝ≥0 := ⟨((n : ℝ) ^ 3)⁻¹, by positivity⟩
    let β : ℝ := ((n : ℝ) * ((r : ℝ) * Real.log n)) ^ ((1 : ℝ) / 4)
    0 < δ ∧ δ ≤ 1 ∧ 0 < β ∧
      Real.log ((rowNet n r δ).card : ℝ) / ((n : ℝ) * β) ≤
        5 * ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      64 * β ^ 3 / (n : ℝ) =
        64 * ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      2 * (δ : ℝ) * 292 ≤
        1168 * ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
  intro δ β
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 1 / 2 ≤ Real.log n := (by linarith [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2).trans
    (Real.log_le_log zero_lt_two hn2)
  let A : ℝ := (r : ℝ) * Real.log n
  have hA_half : 1 / 2 ≤ A := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    simpa [A] using mul_le_mul hr1 hlogn (by norm_num) (by positivity)
  have hA_pos : 0 < A := by linarith
  have hδ0 : 0 < δ := by change (0 : ℝ) < ((n : ℝ) ^ 3)⁻¹; positivity
  have hδ1 : δ ≤ 1 := by change ((n : ℝ) ^ 3)⁻¹ ≤ 1; exact inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (mul_pos hn_pos hA_pos) _
  have hA34 : A ^ ((3 : ℝ) / 4) * A ^ ((1 : ℝ) / 4) = A := by rw [← Real.rpow_add hA_pos]; norm_num
  have hn34 : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hlog_card : Real.log ((rowNet n r δ).card : ℝ) ≤ 5 * (n : ℝ) * A := by
    have h3 : 3 / (δ : ℝ) ≤ (n : ℝ) ^ 5 := by
      have hdiv : 3 / (δ : ℝ) = 3 * (n : ℝ) ^ 3 := by
        change 3 / ((n : ℝ) ^ 3)⁻¹ = _; rw [div_inv_eq_mul]
      have hn4 : (3 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [hdiv]
      exact (mul_le_mul_of_nonneg_right hn4 (by positivity)).trans_eq (by ring)
    have hlog3 : Real.log (3 / (δ : ℝ)) ≤ 5 * Real.log n :=
      (Real.log_le_log (by positivity) h3).trans_eq (by rw [Real.log_pow]; norm_num)
    calc Real.log ((rowNet n r δ).card : ℝ) ≤ (n : ℝ) * (r : ℝ) * Real.log (3 / (δ : ℝ)) :=
          log_card_rowNet_le n r hδ0 hδ1
      _ ≤ (n : ℝ) * (r : ℝ) * (5 * Real.log n) := mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = 5 * (n : ℝ) * A := by simp only [A]; ring
  have hsm_err : Real.log ((rowNet n r δ).card : ℝ) / ((n : ℝ) * β) ≤
      5 * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hβ_split : β = (n : ℝ) ^ ((1 : ℝ) / 4) * A ^ ((1 : ℝ) / 4) :=
      Real.mul_rpow hn_pos.le hA_pos.le
    have hAp : A ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
    have hnp : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hdivA : A / A ^ ((1 : ℝ) / 4) = A ^ ((3 : ℝ) / 4) := by
      nth_rw 1 [← hA34]; exact mul_div_cancel_right₀ _ hAp
    calc Real.log ((rowNet n r δ).card : ℝ) / ((n : ℝ) * β)
        ≤ (5 * (n : ℝ) * A) / ((n : ℝ) * β) := div_le_div_of_nonneg_right hlog_card (by positivity)
      _ = 5 * (A / A ^ ((1 : ℝ) / 4)) / (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [hβ_split]; field_simp
      _ = 5 * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [hdivA]
  have hlind_err : 64 * β ^ 3 / (n : ℝ) = 64 * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hβ3 : β ^ 3 = (n : ℝ) ^ ((3 : ℝ) / 4) * A ^ ((3 : ℝ) / 4) := by
      dsimp [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hn_pos.le hA_pos.le)]
      norm_num; exact Real.mul_rpow hn_pos.le hA_pos.le
    have hnp : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hndiv : (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      have h : (n : ℝ) ^ ((3 : ℝ) / 4) / ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) =
          ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
        have h34 : (n : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'; field_simp
      rwa [hn34] at h
    calc 64 * β ^ 3 / (n : ℝ)
        = 64 * A ^ ((3 : ℝ) / 4) * ((n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ)) := by rw [hβ3]; ring
      _ = 64 * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [hndiv]; ring
  have hnet_err : 2 * (δ : ℝ) * 292 ≤ 1168 * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hA34_ge : 1 / 2 ≤ A ^ ((3 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by norm_num) hA_half (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have h2 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (by norm_num : (3 : ℝ) / 4 ≤ 1)
      linarith [Real.rpow_one (1 / 2 : ℝ)]
    have hn3_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ 3 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      rw [Real.rpow_one] at h1; exact h1.trans (le_self_pow₀ hn1 (by norm_num))
    have hinv : ((n : ℝ) ^ 3)⁻¹ ≤ ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hn3_ge
    change 2 * ((n : ℝ) ^ 3)⁻¹ * 292 ≤ _
    calc 2 * ((n : ℝ) ^ 3)⁻¹ * 292 = 584 * ((n : ℝ) ^ 3)⁻¹ := by ring
      _ ≤ 584 * ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ ≤ 584 * (2 * A ^ ((3 : ℝ) / 4)) * ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by gcongr; linarith
      _ = 1168 * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
  exact ⟨hδ0, hδ1, hβ_pos, hsm_err, hlind_err, hnet_err⟩

/-- **Step 2 Lindeberg invariance theorem**: for `2 ≤ n` and `1 ≤ r`, the normalized expected
low-rank maximum `(𝔼 M_r(W)) / n` on `G(n, 1/2)` and on the zero-diagonal Gaussian Wigner
ensemble differ by at most `C * (r * log n)^(3/4) / n^(1/4)`. -/
theorem abs_integral_lowRankMax_wignerSignMatrix_sub_gaussian_le :
    ∃ C > 0, ∀ n r : ℕ, 2 ≤ n → 1 ≤ r →
      |((∫ ω, lowRankMax (wignerSignMatrix n ω) r ∂gnpMeasure n) -
          ∫ g : PairIdx n → ℝ,
            lowRankMax
              (Matrix.of fun i j ↦ if h : i = j then 0 else g (ordPair h) / Real.sqrt n) r
            ∂(Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1)) / n| ≤
        C * ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
  refine ⟨2410, by norm_num, fun n r hn hr ↦ ?_⟩
  let μG : Measure (PairIdx n → ℝ) := Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1
  have hn1 : 1 ≤ n := by omega
  have hsq_ge : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
  let δ : ℝ≥0 := ⟨((n : ℝ) ^ 3)⁻¹, by positivity⟩
  let β : ℝ := ((n : ℝ) * ((r : ℝ) * Real.log n)) ^ ((1 : ℝ) / 4)
  obtain ⟨hδ0, _, hβ_pos, hsm_err, hlind_err, hnet_err⟩ := lindeberg_param_bounds hn hr
  have hδne : δ ≠ 0 := hδ0.ne'
  let 𝒩 := rowNet n r δ
  have h𝒩_ne : 𝒩.Nonempty := rowNet_nonempty n hr hδne
  have h𝒩_unit : ∀ U ∈ 𝒩, U ∈ Matrix.unitRowMatrices n r := rowNet_subset_unitRowMatrices n r δ
  have hs_lrm : Integrable (fun ω ↦ lowRankMax (wignerMatrixOf n (fun p ↦ boolSign (ω p))) r)
      (gnpMeasure n) := by
    simpa only [wignerMatrixOf_boolSign] using integrable_lowRankMax_wignerSignMatrix n r
  have hs_net : Integrable (fun ω ↦ netLowRankMax (wignerMatrixOf n (fun p ↦ boolSign (ω p))) 𝒩)
      (gnpMeasure n) := by
    simpa only [wignerMatrixOf_boolSign] using integrable_netLowRankMax_of_unitRowMatrices
      (measurable_wignerSignMatrix n) (fun i j ↦ Integrable.of_bound (by fun_prop) 1
        (ae_of_all _ fun ω ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · rw [Real.norm_eq_abs, abs_abs, wignerSignMatrix_apply_ne _ hij, abs_div, abs_boolSign,
              abs_of_nonneg (Real.sqrt_nonneg n)]
            exact div_le_one_of_le₀ hsq_ge (Real.sqrt_nonneg n)))
      h𝒩_unit
  have hs_sm : Integrable (fun ω ↦ smoothNetMax n r 𝒩 β (fun p ↦ boolSign (ω p)))
      (gnpMeasure n) :=
    have hprob := isProbabilityMeasure_map_boolSign
    (measurePreserving_boolSign_pi n).integrable_comp_of_integrable
      (integrable_smoothNetMax_pi hn1 h𝒩_ne h𝒩_unit hβ_pos _ fun _ ↦ integrable_abs_map_boolSign)
  have hs_op : Integrable (fun ω ↦ ‖(wignerMatrixOf n
      (fun p ↦ boolSign (ω p))).toEuclideanLin.toContinuousLinearMap‖) (gnpMeasure n) := by
    simpa only [wignerMatrixOf_boolSign] using integrable_opNorm_wignerSignMatrix n
  have hs_op_bd : ∫ ω, ‖(wignerMatrixOf n
      (fun p ↦ boolSign (ω p))).toEuclideanLin.toContinuousLinearMap‖ ∂gnpMeasure n ≤ 292 := by
    simpa only [wignerMatrixOf_boolSign] using integral_opNorm_wignerSignMatrix_le n
  have hg_net : Integrable (fun g ↦ netLowRankMax (wignerMatrixOf n g) 𝒩) μG :=
    integrable_netLowRankMax_of_unitRowMatrices (measurable_wignerMatrixOf n) (fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp only [wignerMatrixOf_apply_self, abs_zero]; exact integrable_zero _ _ _
      · simp_rw [wignerMatrixOf_apply_ne _ hij, abs_div, abs_of_nonneg (Real.sqrt_nonneg n)]
        have hmp := measurePreserving_eval (fun _ : PairIdx n ↦ gaussianReal 0 1) (ordPair hij)
        exact (hmp.integrable_comp_of_integrable
          (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).div_const _) h𝒩_unit
  have h1 := abs_integral_lowRankMax_sub_smoothNetMax_le hn1 hδne h𝒩_ne hβ_pos
    hs_lrm hs_net hs_sm hs_op hs_op_bd
  have h2 := abs_integral_lowRankMax_sub_smoothNetMax_le hn1 hδne h𝒩_ne hβ_pos
    (integrable_lowRankMax_wignerMatrixOf_gaussian n r) hg_net
    (integrable_smoothNetMax_pi hn1 h𝒩_ne h𝒩_unit hβ_pos _
      fun _ ↦ TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    (integrable_opNorm_wignerMatrixOf_gaussian n) (integral_opNorm_wignerMatrixOf_gaussian_le n)
  have h3 := abs_integral_smoothNetMax_gaussian_sub_sign_le hn1 h𝒩_ne h𝒩_unit hβ_pos
  have hdiff : ((∫ ω, lowRankMax (wignerSignMatrix n ω) r ∂gnpMeasure n) -
        ∫ g : PairIdx n → ℝ,
          lowRankMax (Matrix.of fun i j ↦ if h : i = j then 0 else g (ordPair h) / Real.sqrt n) r
          ∂μG) / n =
      ((∫ ω, lowRankMax (wignerMatrixOf n (fun p ↦ boolSign (ω p))) r ∂gnpMeasure n) / n -
        ∫ ω, smoothNetMax n r 𝒩 β (fun p ↦ boolSign (ω p)) ∂gnpMeasure n) -
      (∫ g, smoothNetMax n r 𝒩 β g ∂μG -
        ∫ ω, smoothNetMax n r 𝒩 β (fun p ↦ boolSign (ω p)) ∂gnpMeasure n) -
      ((∫ g, lowRankMax (wignerMatrixOf n g) r ∂μG) / n - ∫ g, smoothNetMax n r 𝒩 β g ∂μG) := by
    simp_rw [wignerMatrixOf_boolSign]
    change ((∫ ω, lowRankMax (wignerSignMatrix n ω) r ∂gnpMeasure n) -
        ∫ g, lowRankMax (wignerMatrixOf n g) r ∂μG) / n = _; ring
  rw [hdiff]; let A := (r : ℝ) * Real.log n
  have h5 := fun a b c : ℝ ↦ (abs_sub (a - b) c).trans (add_le_add (abs_sub a b) le_rfl)
  refine (h5 _ _ _).trans ((add_le_add (add_le_add h1 h3) h2).trans ?_)
  rw [hlind_err]
  have hsum : 2 * (δ : ℝ) * 292 + Real.log (𝒩.card : ℝ) / ((n : ℝ) * β) ≤
      (1168 + 5) * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [show (1168 + 5) * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) =
        1168 * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) +
          5 * A ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) by ring]
    exact add_le_add hnet_err hsm_err
  exact (add_le_add (add_le_add hsum le_rfl) hsum).trans_eq (by simp only [A]; ring)

/-- **McDiarmid concentration for `lowRankMax (wignerSignMatrix n ω) r`**: for `1 ≤ n` and `t ≥ 0`,
`(gnpMeasure n).real {ω | n * t ≤ M_r(W) - 𝔼 M_r(W)} ≤ exp (-n * t ^ 2 / 4)`. -/
theorem measureReal_lowRankMax_wignerSignMatrix_sub_integral_ge_le
    {n r : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (gnpMeasure n).real {ω | n * t ≤ lowRankMax (wignerSignMatrix n ω) r -
      ∫ ω', lowRankMax (wignerSignMatrix n ω') r ∂gnpMeasure n} ≤ Real.exp (-n * t ^ 2 / 4) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hconst : ∀ ω : GnpSample 1, lowRankMax (wignerSignMatrix 1 ω) r =
        lowRankMax (wignerSignMatrix 1 (fun _ ↦ false)) r := fun ω ↦ by
      congr 1; ext i j; fin_cases i; fin_cases j; simp
    have hdiff0 : ∀ ω : GnpSample 1, lowRankMax (wignerSignMatrix 1 ω) r -
        ∫ ω', lowRankMax (wignerSignMatrix 1 ω') r ∂gnpMeasure 1 = 0 := fun ω ↦ by
      simp_rw [hconst]; simp
    by_cases ht0 : t = 0
    · subst ht0; simp only [Nat.cast_one, mul_zero]
      exact (measureReal_le_one (μ := gnpMeasure 1)).trans_eq (by simp)
    · have hempty : {ω : GnpSample 1 | (1 : ℕ) * t ≤ lowRankMax (wignerSignMatrix 1 ω) r -
          ∫ ω', lowRankMax (wignerSignMatrix 1 ω') r ∂gnpMeasure 1} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          Nat.cast_one, one_mul, hdiff0 ω]; exact lt_of_le_of_ne ht (Ne.symm ht0)
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · have hn2 : 2 ≤ n := by omega
    have hbd := hasBoundedDifferences_lowRankMax_wignerSignMatrix n r
    have htail := hbd.measureReal_sub_integral_ge_le (fun _ ↦ bernoulliHalf)
      (measurable_lowRankMax_wignerSignMatrix n r) (ε := (n : ℝ) * t) (by positivity)
    rw [← gnpMeasure_eq_pi_bernoulliHalf] at htail
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_pos : 0 < ∑ _ : PairIdx n, (4 / Real.sqrt n) ^ 2 := by
      have hcard_pos : 0 < Fintype.card (PairIdx n) := by
        have hmul : 2 ≤ n * (n - 1) := by simpa using Nat.mul_le_mul hn2 (by omega : 1 ≤ n - 1)
        rw [card_pairIdx]; exact Nat.div_pos hmul (by norm_num)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_pos (Nat.cast_pos.mpr hcard_pos) (by positivity)
    have hsum_le : ∑ _ : PairIdx n, (4 / Real.sqrt n) ^ 2 ≤ 8 * (n : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pairIdx]
      have hnat : 2 * (n * (n - 1) / 2) ≤ n ^ 2 := by
        simpa [sq] using
          (Nat.mul_div_le (n * (n - 1)) 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have hcard_le : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have hreal : 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
        linarith
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      calc ((n * (n - 1) / 2 : ℕ) : ℝ) * (4 ^ 2 / (n : ℝ))
          ≤ ((n : ℝ) ^ 2 / 2) * (4 ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 8 * (n : ℝ) := by field_simp; ring
    have hdiv : 2 * ((n : ℝ) * t) ^ 2 / (8 * (n : ℝ)) ≤
        2 * ((n : ℝ) * t) ^ 2 / ∑ _ : PairIdx n, (4 / Real.sqrt n) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
    have hneg : -2 * ((n : ℝ) * t) ^ 2 / ∑ _ : PairIdx n, (4 / Real.sqrt n) ^ 2 =
        -(2 * ((n : ℝ) * t) ^ 2 / ∑ _ : PairIdx n, (4 / Real.sqrt n) ^ 2) := by ring
    have hid : -(2 * ((n : ℝ) * t) ^ 2 / (8 * (n : ℝ))) = -(n : ℝ) * t ^ 2 / 4 := by
      field_simp; ring
    linarith

end MainStep2

end

end MaxCut
