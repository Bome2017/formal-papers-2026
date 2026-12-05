module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Citro, Davide Palitta, "Residual
   Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of
   BoostConv", arXiv:2603.20749 (v2), https://arxiv.org/abs/2603.20749. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20749.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Convergence Analysis of Stabilized BoostConv

This module formalizes Section 3.2 (`Convergence properties`) of `arXiv:2603.20749v2` under
standard Lean axioms:

- `lipschitz_residual_sub_fderiv`, `exists_ball_bilipschitz_of_regular`: first-order Taylor
  remainder and local bi-Lipschitz equivalence on a closed neighborhood of a regular root `xStar`
  under `Assumption` (`IsBoostConvRegular`).
- `deltaXHat`, `lemma5_6_indexed`, `lemma5_6`: columnwise error bound for
  `ΔX_hat = ΔX R⁻¹` relative to `J_*⁻¹ Q` in terms of `(colNormalize R).frobeniusCondNumber`
  (`lemma5.6`).
- `diag_one_sub_frobeniusCondNumber_vs_colNormalize`,
  `tendsto_diag_one_sub_frobeniusCondNumber_atTop`: column-scaling example `diag(1, s)` showing
  `(colNormalize R).frobeniusCondNumber = 2` while `R.frobeniusCondNumber → ∞` as `s → 0⁺`
  (`main.tex:742`).
- `lemma_kappa`, `lemma_kappa_of_le`: uniform Frobenius condition bound
  `(colNormalize R).frobeniusCondNumber ≤ barKappa τ N` for the column-normalized triangular
  factor `colNormalize R` under the orthogonalization angle condition (`lemma_kappa`,
  `main.tex:745--752`).
- `lemma5_7_identity`, `lemma5_7_frob_bound`, `lemma5_7_opNorm_bound`,
  `lemma5_7_opNorm_bound_barKappa`: multi-secant inverse Jacobian approximation identity,
  Frobenius error bound, and spectral-norm perturbation bounds for general preconditioning
  matrices `B` (`lemma5.7`, `main.tex:754--784`).
- `theorem_conv`, `preconditioned_condition_comparison`, `opNorm_fderiv_le_of_bilipschitz`,
  `contraction_remark_delta_mul_lt_one`, `isUnit_of_contraction_remark`: local linear
  convergence theorem for stabilized `BoostConv` without assuming invertibility of `B` upfront
  (`Theorem_conv`, `main.tex:787--801`), an auxiliary norm comparison between `‖I - J_*⁻¹ B⁻¹‖`
  and `‖B - J_*⁻¹‖` alongside singular `B` satisfying `‖B - J_*⁻¹‖ ≤ δ`, and the `v2` remark
  (`main.tex:832`) showing `‖I - B J_*‖ ≤ δ ρ < 1` and nonsingularity of `B`.
-/

public section

namespace Papers.arxiv_2603_20749

open Matrix
open scoped ComplexOrder InnerProductSpace Topology

/-! ### Consequences of local regularity (`Assumption`, `main.tex:616--630`) -/

section RegularityConsequences

/-- First-order Taylor remainder bound implied by local regularity (`Assumption`, `main.tex:625`):
for `y, z ∈ E`, `‖F y - F z - J_* (y - z)‖ ≤ L * ‖y - z‖ * max ‖y - xStar‖ ‖z - xStar‖`. -/
theorem lipschitz_residual_sub_fderiv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hreg : IsBoostConvRegular F E xStar L)
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ E) (hz : z ∈ E) :
    ‖F y - F z - (fderiv ℝ F xStar) (y - z)‖ ≤
      L * ‖y - z‖ * max ‖y - xStar‖ ‖z - xStar‖ := by
  rcases (isBoostConvRegular_def F E xStar L).mp hreg with
    ⟨_, hE_conv, _, _, hdiff, _, hL, hlip⟩
  have hs_sub : segment ℝ y z ⊆ E := hE_conv.segment_subset hy hz
  have hs_conv : Convex ℝ (segment ℝ y z) := convex_segment y z
  have hy_s : y ∈ segment ℝ y z := left_mem_segment ℝ y z
  have hz_s : z ∈ segment ℝ y z := right_mem_segment ℝ y z
  let M : ℝ := max ‖y - xStar‖ ‖z - xStar‖
  have hbound : ∀ w ∈ segment ℝ y z, ‖fderiv ℝ F w - fderiv ℝ F xStar‖ ≤ L * M := by
    intro w hw
    have hwE : w ∈ E := hs_sub hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hw_sub : ((1 - t) • y + t • z) - xStar =
        (1 - t) • (y - xStar) + t • (z - xStar) := by
      module
    have hw_norm : ‖((1 - t) • y + t • z) - xStar‖ ≤ M := by
      rw [hw_sub]
      calc ‖(1 - t) • (y - xStar) + t • (z - xStar)‖
          ≤ ‖(1 - t) • (y - xStar)‖ + ‖t • (z - xStar)‖ := norm_add_le _ _
        _ = (1 - t) * ‖y - xStar‖ + t * ‖z - xStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * M + t * M := by
            have hyM : ‖y - xStar‖ ≤ M := le_max_left _ _
            have hzM : ‖z - xStar‖ ≤ M := le_max_right _ _
            nlinarith
        _ = M := by ring
    calc ‖fderiv ℝ F ((1 - t) • y + t • z) - fderiv ℝ F xStar‖
        ≤ L * ‖((1 - t) • y + t • z) - xStar‖ := hlip _ hwE
      _ ≤ L * M := mul_le_mul_of_nonneg_left hw_norm hL
  have hmean := hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w hw ↦ (hdiff w (hs_sub hw)).hasFDerivAt.hasFDerivWithinAt)
    hbound hz_s hy_s
  calc ‖F y - F z - (fderiv ℝ F xStar) (y - z)‖
      ≤ L * M * ‖y - z‖ := hmean
    _ = L * ‖y - z‖ * max ‖y - xStar‖ ‖z - xStar‖ := by ring

/-- Local bi-Lipschitz equivalence on a closed ball around `xStar` implied by local regularity
(`Assumption`, `main.tex:627--629`). -/
theorem exists_ball_bilipschitz_of_regular {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hreg : IsBoostConvRegular F E xStar L) :
    ∃ κ > 0, ∃ ρ > 0, Metric.closedBall xStar κ ⊆ E ∧
      ∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
        (1 / ρ) * ‖y - z‖ ≤ ‖F y - F z‖ ∧ ‖F y - F z‖ ≤ ρ * ‖y - z‖ := by
  rcases (isBoostConvRegular_def F E xStar L).mp hreg with
    ⟨hE_open, hE_conv, hxStar, hFxStar, hdiff, hJ_unit, hL, hlip⟩
  have hreg' : IsBoostConvRegular F E xStar L :=
    (isBoostConvRegular_def F E xStar L).mpr
      ⟨hE_open, hE_conv, hxStar, hFxStar, hdiff, hJ_unit, hL, hlip⟩
  rcases Metric.isOpen_iff.mp hE_open xStar hxStar with ⟨r, hr_pos, hr_sub⟩
  let J := fderiv ℝ F xStar
  let JinvCLM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)
  let cInv : ℝ := ‖JinvCLM‖ + 1
  let cFwd : ℝ := ‖J‖ + 1
  have hcInv_pos : 0 < cInv := by positivity
  have hcFwd_pos : 0 < cFwd := by positivity
  let κ : ℝ := min (r / 2) (1 / (2 * cInv * (L + 1)))
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ_sub : Metric.closedBall xStar κ ⊆ E := by
    intro y hy
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hκ_lt : κ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact lt_of_le_of_lt hy hκ_lt
  have hLκ : L * κ ≤ 1 / (2 * cInv) := by
    have hκ_le : κ ≤ 1 / (2 * cInv * (L + 1)) := min_le_right _ _
    calc L * κ
        ≤ (L + 1) * (1 / (2 * cInv * (L + 1))) := by
          gcongr
          linarith
      _ = 1 / (2 * cInv) := by
          have hL1 : L + 1 ≠ 0 := by linarith
          have hc : cInv ≠ 0 := hcInv_pos.ne'
          field_simp [hL1, hc]
  let ρ : ℝ := max (2 * cInv) (cFwd + 1 / (2 * cInv))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨κ, hκ_pos, ρ, hρ_pos, hκ_sub, fun y hy z hz ↦ ?_⟩
  have hy_norm : ‖y - xStar‖ ≤ κ := by simpa [dist_eq_norm] using hy
  have hz_norm : ‖z - xStar‖ ≤ κ := by simpa [dist_eq_norm] using hz
  have hrem : ‖F y - F z - J (y - z)‖ ≤ (1 / (2 * cInv)) * ‖y - z‖ := by
    calc ‖F y - F z - J (y - z)‖
        ≤ L * ‖y - z‖ * max ‖y - xStar‖ ‖z - xStar‖ :=
          lipschitz_residual_sub_fderiv hreg' (hκ_sub hy) (hκ_sub hz)
      _ ≤ L * ‖y - z‖ * κ := by
          gcongr
          exact max_le hy_norm hz_norm
      _ = (L * κ) * ‖y - z‖ := by ring
      _ ≤ (1 / (2 * cInv)) * ‖y - z‖ :=
          mul_le_mul_of_nonneg_right hLκ (norm_nonneg _)
  have hJ_lower : (1 / cInv) * ‖y - z‖ ≤ ‖J (y - z)‖ := by
    have hid : JinvCLM (J (y - z)) = y - z := by
      change (JinvCLM * J) (y - z) = y - z
      rw [jacInvMatrix_comp_fderiv hJ_unit]
      rfl
    have hnorm_le : ‖y - z‖ ≤ cInv * ‖J (y - z)‖ := by
      calc ‖y - z‖ = ‖JinvCLM (J (y - z))‖ := by rw [hid]
        _ ≤ ‖JinvCLM‖ * ‖J (y - z)‖ := JinvCLM.le_opNorm _
        _ ≤ cInv * ‖J (y - z)‖ := by
            gcongr
            linarith
    rw [one_div, inv_mul_le_iff₀ hcInv_pos]
    exact hnorm_le
  have hJ_upper : ‖J (y - z)‖ ≤ cFwd * ‖y - z‖ := by
    calc ‖J (y - z)‖ ≤ ‖J‖ * ‖y - z‖ := J.le_opNorm _
      _ ≤ cFwd * ‖y - z‖ := by
          gcongr
          linarith
  refine ⟨?_, ?_⟩
  · have htri : ‖J (y - z)‖ ≤ ‖F y - F z‖ + ‖F y - F z - J (y - z)‖ := by
      have hdecomp : J (y - z) = (F y - F z) - (F y - F z - J (y - z)) := by abel
      nth_rw 1 [hdecomp]
      exact norm_sub_le _ _
    have h1 : (1 / ρ) * ‖y - z‖ ≤ (1 / (2 * cInv)) * ‖y - z‖ := by
      have hle : 2 * cInv ≤ ρ := le_max_left _ _
      gcongr
    have h2 : (1 / cInv) * ‖y - z‖ - (1 / (2 * cInv)) * ‖y - z‖ =
        (1 / (2 * cInv)) * ‖y - z‖ := by
      have hc : cInv ≠ 0 := hcInv_pos.ne'
      field_simp [hc]
      ring
    linarith
  · have htri : ‖F y - F z‖ ≤ ‖J (y - z)‖ + ‖F y - F z - J (y - z)‖ := by
      have hdecomp : F y - F z = J (y - z) + (F y - F z - J (y - z)) := by abel
      nth_rw 1 [hdecomp]
      exact norm_add_le _ _
    have h1 : (cFwd + 1 / (2 * cInv)) * ‖y - z‖ ≤ ρ * ‖y - z‖ := by
      have hle : cFwd + 1 / (2 * cInv) ≤ ρ := le_max_right _ _
      gcongr
    linarith

end RegularityConsequences

/-! ### Columnwise error bound (`lemma5.6`, `main.tex:700--740`) -/

section Lemma34

/-- Transformed iterate-difference matrix `ΔX_hat = ΔX R⁻¹`. -/
@[expose] noncomputable def deltaXHat {n d : ℕ} (ΔX : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  ΔX * R⁻¹

/-- Definitional unfolding of `deltaXHat`. -/
theorem deltaXHat_def {n d : ℕ} (ΔX : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    deltaXHat ΔX R = ΔX * R⁻¹ := rfl

@[simp, grind =]
theorem deltaXHat_apply {n d : ℕ} (ΔX : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (j : Fin d) :
    deltaXHat ΔX R i j = (ΔX * R⁻¹) i j := rfl

private lemma toLp_col_eq_toEuclideanLin_single {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (j : Fin d) :
    WithLp.toLp 2 (M.col j) = M.toEuclideanLin (EuclideanSpace.single j 1) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toLpLin_apply]

private lemma mul_toEuclideanLin {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toLpLin_apply, Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_of_isUnitaryCols {n d : ℕ}
    {Q : Matrix (Fin n) (Fin d) ℝ} (hQ : Q.IsUnitaryCols) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  have hQT : Qᵀ * Q = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin Q
    (1 : Matrix (Fin n) (Fin n) ℝ) v
  have hid : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (Q.toEuclideanLin v) =
      Q.toEuclideanLin v := by
    simp [Matrix.toEuclideanLin]
  have hprod : Qᴴ * (1 : Matrix (Fin n) (Fin n) ℝ) * Q = 1 := by
    rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hQT]
  have hid1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin]
  rw [hid, hprod, hid1] at hinner
  rw [sq, sq, ← real_inner_self_eq_norm_mul_norm, ← real_inner_self_eq_norm_mul_norm, hinner]

private lemma isUpperTriangular_inv_of_isUpperTriangular_of_isUnit {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hRtri : R.IsUpperTriangular) (hR : IsUnit R) :
    R⁻¹.IsUpperTriangular := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hmul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
  have hdiag : ∀ i : Fin d, R i i ≠ 0 := by
    have hdet_eq : R.det = ∏ i : Fin d, R i i := Matrix.det_of_isUpperTriangular hRtri
    have hprod_ne : ∏ i : Fin d, R i i ≠ 0 := by
      rw [← hdet_eq]
      exact hdet.ne_zero
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
  intro i j hij
  have hstrong : ∀ m : ℕ, ∀ (i' j' : Fin d), d - i'.1 = m → j' < i' → R⁻¹ i' j' = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i' j' hm hj'i'
      have h0 : (R * R⁻¹) i' j' = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_gt hj'i')]
      rw [Matrix.mul_apply] at h0
      have hsum_single : ∑ k : Fin d, R i' k * R⁻¹ k j' = R i' i' * R⁻¹ i' j' := by
        refine Finset.sum_eq_single i' ?_ ?_
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hRtri hlt, zero_mul]
          · have hj'k : j' < k := lt_trans hj'i' hgt
            have hmk : d - k.1 < m := by
              rw [← hm]
              omega
            rw [ih (d - k.1) hmk k j' rfl hj'k, mul_zero]
        · intro hi'
          exact False.elim (hi' (Finset.mem_univ i'))
      rw [hsum_single] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hdiag i')
  exact hstrong (d - i.1) i j rfl hij

/-- Columnwise approximation bound for `ΔX_hat = ΔX R⁻¹` at an active index set `idx`
(`lemma5.6`, `main.tex:700--740`). -/
theorem lemma5_6_indexed {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {L κ ρ : ℝ}
    (hreg : IsBoostConvRegular F E xStar L)
    (hball : Metric.closedBall xStar κ ⊆ E) (hρ : 0 < ρ)
    (hlower : ∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
      (1 / ρ) * ‖y - z‖ ≤ ‖F y - F z‖)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : Fin d → ℕ}
    {Q : Matrix (Fin n) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsUnitaryCols) (hRtri : R.IsUpperTriangular) (hR : IsUnit R)
    (hqr : deltaFIndexed F x idx = Q * R)
    (hx : ∀ p : Fin d,
      x (idx p) ∈ Metric.closedBall xStar κ ∧ x (idx p - 1) ∈ Metric.closedBall xStar κ)
    (j : Fin d) :
    let q_j : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Q.col j)
    let ℓ : Fin d → ℝ := fun p ↦ max ‖x (idx p) - xStar‖ ‖x (idx p - 1) - xStar‖
    ‖WithLp.toLp 2 ((deltaXHat (deltaXIndexed x idx) R).col j) -
        (jacInvMatrix F xStar).toEuclideanLin q_j‖ ≤
      (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
        (colNormalize R).frobeniusCondNumber *
          ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1), ℓ p := by
  intro q_j ℓ
  rcases (isBoostConvRegular_def F E xStar L).mp hreg with
    ⟨_, _, _, _, _, hJ_unit, hL, _⟩
  set ΔX := deltaXIndexed x idx
  set ΔF := deltaFIndexed F x idx
  set J := fderiv ℝ F xStar
  set Jinv := jacInvMatrix F xStar
  set JinvCLM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Jinv
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hQ_eq : Q = ΔF * R⁻¹ := by
    calc Q = Q * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv R hdetR, Matrix.mul_one]
      _ = (Q * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ΔF * R⁻¹ := by rw [hqr]
  let errCol : Fin d → EuclideanSpace ℝ (Fin n) := fun p ↦
    (x (idx p) - x (idx p - 1)) - JinvCLM (F (x (idx p)) - F (x (idx p - 1)))
  have herrCol_eq : ∀ p : Fin d,
      errCol p = -JinvCLM (F (x (idx p)) - F (x (idx p - 1)) - J (x (idx p) - x (idx p - 1))) := by
    intro p
    have hid : JinvCLM (J (x (idx p) - x (idx p - 1))) = x (idx p) - x (idx p - 1) := by
      change (JinvCLM * J) (x (idx p) - x (idx p - 1)) = x (idx p) - x (idx p - 1)
      rw [jacInvMatrix_comp_fderiv hJ_unit]
      rfl
    calc errCol p
        = JinvCLM (J (x (idx p) - x (idx p - 1))) -
            JinvCLM (F (x (idx p)) - F (x (idx p - 1))) := by
            dsimp [errCol]
            rw [hid]
      _ = -JinvCLM (F (x (idx p)) - F (x (idx p - 1)) - J (x (idx p) - x (idx p - 1))) := by
            rw [← map_sub, ← map_neg]
            congr 1
            abel
  have hdecomp :
      WithLp.toLp 2 ((deltaXHat ΔX R).col j) - Jinv.toEuclideanLin q_j =
        ∑ p : Fin d, R⁻¹ p j • errCol p := by
    have hq_eq : q_j = ΔF.toEuclideanLin (R⁻¹.toEuclideanLin (EuclideanSpace.single j 1)) := by
      dsimp [q_j]
      rw [hQ_eq, toLp_col_eq_toEuclideanLin_single, mul_toEuclideanLin]
    have hdx_eq : WithLp.toLp 2 ((deltaXHat ΔX R).col j) =
        ΔX.toEuclideanLin (R⁻¹.toEuclideanLin (EuclideanSpace.single j 1)) := by
      rw [deltaXHat_def, toLp_col_eq_toEuclideanLin_single, mul_toEuclideanLin]
    have hRinv_col : R⁻¹.toEuclideanLin (EuclideanSpace.single j 1) =
        ∑ p : Fin d, (R⁻¹ p j : ℝ) • EuclideanSpace.single p 1 := by
      rw [← toLp_col_eq_toEuclideanLin_single]
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hdx_eq, hq_eq, hRinv_col]
    simp only [map_sum, map_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← smul_sub]
    congr 1
    have hΔX_p : ΔX.toEuclideanLin (EuclideanSpace.single p 1) = x (idx p) - x (idx p - 1) := by
      dsimp [ΔX]
      rw [deltaXIndexed_def, ofCols_toEuclideanLin_single]
    have hΔF_p : ΔF.toEuclideanLin (EuclideanSpace.single p 1) =
        F (x (idx p)) - F (x (idx p - 1)) := by
      dsimp [ΔF]
      rw [deltaFIndexed_def, ofCols_toEuclideanLin_single]
    rw [hΔX_p, hΔF_p]
    rfl
  have hRinv_tri : R⁻¹.IsUpperTriangular :=
    isUpperTriangular_inv_of_isUpperTriangular_of_isUnit hRtri hR
  have hsum_filter :
      (∑ p : Fin d, R⁻¹ p j • errCol p) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1), R⁻¹ p j • errCol p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin d ↦ p.1 ≤ j.1)]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ ¬p.1 ≤ j.1),
        R⁻¹ p j • errCol p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hgt : j < p := Fin.lt_def.mpr (not_le.mp (Finset.mem_filter.mp hp).2)
      rw [hRinv_tri hgt, zero_smul]
    rw [hzero, add_zero]
  have hcol_all : ∀ k : Fin d, ‖WithLp.toLp 2 (R.col k)‖ ≠ 0 :=
    norm_col_ne_zero_of_isUnit hR
  have hRbar_norm_ge_one : 1 ≤ (colNormalize R).frobNorm := by
    rw [frobNorm_colNormalize R hcol_all, Fintype.card_fin]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt j.pos)
  have hterm_bound : ∀ p : Fin d,
      ‖R⁻¹ p j • errCol p‖ ≤
        (‖JinvCLM‖ * L * ρ) * (colNormalize R).frobeniusCondNumber * ℓ p := by
    intro p
    rcases hx p with ⟨hxp, hxp1⟩
    have hdx_le_df : ‖x (idx p) - x (idx p - 1)‖ ≤ ρ * ‖F (x (idx p)) - F (x (idx p - 1))‖ := by
      have hlow := hlower (x (idx p)) hxp (x (idx p - 1)) hxp1
      rw [one_div, inv_mul_le_iff₀ hρ] at hlow
      exact hlow
    have hdf_eq_col : F (x (idx p)) - F (x (idx p - 1)) =
        Q.toEuclideanLin (WithLp.toLp 2 (R.col p)) := by
      have h1 : F (x (idx p)) - F (x (idx p - 1)) =
          ΔF.toEuclideanLin (EuclideanSpace.single p 1) := by
        dsimp [ΔF]
        rw [deltaFIndexed_def, ofCols_toEuclideanLin_single]
      have hqr' : ΔF = Q * R := hqr
      rw [h1, hqr', mul_toEuclideanLin, toLp_col_eq_toEuclideanLin_single]
    have hdf_norm : ‖F (x (idx p)) - F (x (idx p - 1))‖ = ‖WithLp.toLp 2 (R.col p)‖ := by
      rw [hdf_eq_col, norm_toEuclideanLin_of_isUnitaryCols hQ]
    have hcol_ne : ‖WithLp.toLp 2 (R.col p)‖ ≠ 0 := hcol_all p
    have hℓ_nonneg : 0 ≤ ℓ p := le_trans (norm_nonneg _) (le_max_left _ _)
    have herr_le :
        ‖errCol p‖ ≤ ‖JinvCLM‖ * (L * (ρ * ‖WithLp.toLp 2 (R.col p)‖) * ℓ p) := by
      rw [herrCol_eq p, norm_neg]
      calc ‖JinvCLM (F (x (idx p)) - F (x (idx p - 1)) - J (x (idx p) - x (idx p - 1)))‖
          ≤ ‖JinvCLM‖ * ‖F (x (idx p)) - F (x (idx p - 1)) - J (x (idx p) - x (idx p - 1))‖ :=
            JinvCLM.le_opNorm _
        _ ≤ ‖JinvCLM‖ * (L * ‖x (idx p) - x (idx p - 1)‖ * ℓ p) := by
            gcongr
            exact lipschitz_residual_sub_fderiv hreg (hball hxp) (hball hxp1)
        _ ≤ ‖JinvCLM‖ * (L * (ρ * ‖WithLp.toLp 2 (R.col p)‖) * ℓ p) := by
            gcongr
            simpa [hdf_norm] using hdx_le_df
    have hRinv_abs :
        |R⁻¹ p j| = |(colNormalize R)⁻¹ p j| / ‖WithLp.toLp 2 (R.col p)‖ := by
      rw [inv_apply_eq_colNormalize_inv_div hR p j, abs_div, abs_of_nonneg (norm_nonneg _)]
    have hRbar_inv_le : |(colNormalize R)⁻¹ p j| ≤ (colNormalize R).frobeniusCondNumber := by
      calc |(colNormalize R)⁻¹ p j|
          ≤ (colNormalize R)⁻¹.frobNorm := abs_apply_le_frobNorm (colNormalize R)⁻¹ p j
        _ = 1 * (colNormalize R)⁻¹.frobNorm := (one_mul _).symm
        _ ≤ (colNormalize R).frobNorm * (colNormalize R)⁻¹.frobNorm :=
            mul_le_mul_of_nonneg_right hRbar_norm_ge_one (PaperLib.Matrix.frobNorm_nonneg _)
        _ = (colNormalize R).frobeniusCondNumber :=
            (frobeniusCondNumber_eq_frobNorm_mul_inv _).symm
    rw [norm_smul, Real.norm_eq_abs]
    calc |R⁻¹ p j| * ‖errCol p‖
        ≤ (|(colNormalize R)⁻¹ p j| / ‖WithLp.toLp 2 (R.col p)‖) *
            (‖JinvCLM‖ * (L * (ρ * ‖WithLp.toLp 2 (R.col p)‖) * ℓ p)) := by
          rw [hRinv_abs]
          exact mul_le_mul_of_nonneg_left herr_le (by positivity)
      _ = (‖JinvCLM‖ * L * ρ) * |(colNormalize R)⁻¹ p j| * ℓ p := by
          field_simp [hcol_ne]
      _ ≤ (‖JinvCLM‖ * L * ρ) * (colNormalize R).frobeniusCondNumber * ℓ p := by
          gcongr
  rw [hdecomp, hsum_filter]
  calc ‖∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1), R⁻¹ p j • errCol p‖
      ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1), ‖R⁻¹ p j • errCol p‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1),
          (‖JinvCLM‖ * L * ρ) * (colNormalize R).frobeniusCondNumber * ℓ p :=
        Finset.sum_le_sum fun p _ ↦ hterm_bound p
    _ = (‖JinvCLM‖ * L * ρ) * (colNormalize R).frobeniusCondNumber *
          ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1), ℓ p := by
        rw [← Finset.mul_sum]

/-- Consecutive-window specialization of `lemma5_6_indexed` (`lemma5.6`, `main.tex:700--740`) with
`idx p = k - d + p + 1`. -/
theorem lemma5_6 {n d : ℕ} (k : ℕ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {L κ ρ : ℝ}
    (hreg : IsBoostConvRegular F E xStar L)
    (hball : Metric.closedBall xStar κ ⊆ E) (hρ : 0 < ρ)
    (hlower : ∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
      (1 / ρ) * ‖y - z‖ ≤ ‖F y - F z‖)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin n) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsUnitaryCols) (hRtri : R.IsUpperTriangular) (hR : IsUnit R)
    (hqr : deltaFIndexed F x (fun p : Fin d ↦ k - d + p.1 + 1) = Q * R)
    (hx : ∀ p : Fin d,
      x (k - d + p.1 + 1) ∈ Metric.closedBall xStar κ ∧
        x (k - d + p.1) ∈ Metric.closedBall xStar κ)
    (j : Fin d) :
    let idx : Fin d → ℕ := fun p : Fin d ↦ k - d + p.1 + 1
    let q_j : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Q.col j)
    let ℓ : Fin d → ℝ := fun p ↦ max ‖x (k - d + p.1 + 1) - xStar‖ ‖x (k - d + p.1) - xStar‖
    ‖WithLp.toLp 2 ((deltaXHat (deltaXIndexed x idx) R).col j) -
        (jacInvMatrix F xStar).toEuclideanLin q_j‖ ≤
      (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
        (colNormalize R).frobeniusCondNumber *
          ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1), ℓ p := by
  have hx' : ∀ p : Fin d,
      x (k - d + p.1 + 1) ∈ Metric.closedBall xStar κ ∧
        x ((k - d + p.1 + 1) - 1) ∈ Metric.closedBall xStar κ := by
    intro p
    simpa [Nat.add_sub_cancel] using hx p
  simpa [Nat.add_sub_cancel] using
    lemma5_6_indexed hreg hball hρ hlower hQ hRtri hR hqr hx' j

end Lemma34

/-! ### Column-scaling sensitivity example (`main.tex:742`) -/

section ColumnScalingExample

/-- Column-scaling example (`main.tex:742`): for `0 < s`, `R = diag(1, s)` is upper triangular
with positive diagonal, passes the strict orthogonalization angle test `τ ‖R e_j‖ < R_{j,j}` for
every `τ ∈ (0, 1)`, and satisfies `(colNormalize R).frobeniusCondNumber = 2`, whereas
`R.frobeniusCondNumber = √((1 + s ^ 2) * (1 + s⁻¹ ^ 2))`. -/
theorem diag_one_sub_frobeniusCondNumber_vs_colNormalize {s : ℝ} (hs : 0 < s) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), s]
    R.IsUpperTriangular ∧ (∀ j : Fin 2, 0 < R j j) ∧
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ j : Fin 2, τ * ‖WithLp.toLp 2 (R.col j)‖ < R j j) ∧
      (colNormalize R).frobeniusCondNumber = 2 ∧
      R.frobeniusCondNumber = Real.sqrt ((1 + s ^ 2) * (1 + s⁻¹ ^ 2)) := by
  intro R
  have hRtri : R.IsUpperTriangular := fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij.ne'
  have hRdiag : ∀ j : Fin 2, 0 < R j j := fun j ↦ by
    fin_cases j <;> simp [R, hs]
  have hcol_norm : ∀ j : Fin 2, ‖WithLp.toLp 2 (R.col j)‖ = R j j := by
    intro j
    refine (sq_eq_sq₀ (norm_nonneg _) (hRdiag j).le).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases j <;> simp [R, Matrix.col_apply]
  have hcol_ne : ∀ j : Fin 2, ‖WithLp.toLp 2 (R.col j)‖ ≠ 0 :=
    fun j ↦ (hcol_norm j).symm ▸ (hRdiag j).ne'
  have hcolNorm_one : colNormalize R = 1 := by
    ext i j
    rw [colNormalize_apply R hcol_ne, hcol_norm j]
    fin_cases i <;> fin_cases j <;> simp [R, hs.ne']
  have hRinv : R⁻¹ = Matrix.diagonal ![(1 : ℝ), s⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show R = Matrix.diagonal ![(1 : ℝ), s] from rfl, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hs.ne']
  have hfrob_R : R.frobNorm = Real.sqrt (1 + s ^ 2) := by
    dsimp only [Matrix.frobNorm]
    rw [PaperLib.Matrix.frobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [R]
  have hfrob_Rinv : R⁻¹.frobNorm = Real.sqrt (1 + s⁻¹ ^ 2) := by
    dsimp only [Matrix.frobNorm]
    rw [hRinv, PaperLib.Matrix.frobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  refine ⟨hRtri, hRdiag, ?_, ?_, ?_⟩
  · intro τ hτ j
    rw [hcol_norm j]
    exact (mul_lt_mul_of_pos_right hτ.2 (hRdiag j)).trans_eq (one_mul _)
  · rw [hcolNorm_one, frobeniusCondNumber_eq_frobNorm_mul_inv, inv_one, ← sq,
      PaperLib.Matrix.frobNorm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  · rw [frobeniusCondNumber_eq_frobNorm_mul_inv, hfrob_R, hfrob_Rinv,
    ← Real.sqrt_mul (by positivity)]

/-- As `s → 0⁺`, `(Matrix.diagonal ![(1 : ℝ), s]).frobeniusCondNumber → +∞` (`main.tex:742`). -/
theorem tendsto_diag_one_sub_frobeniusCondNumber_atTop :
    Filter.Tendsto (fun s : ℝ ↦ (Matrix.diagonal ![(1 : ℝ), s]).frobeniusCondNumber)
      (𝓝[>] 0) Filter.atTop := by
  refine Filter.tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  rw [(diag_one_sub_frobeniusCondNumber_vs_colNormalize hs_pos).2.2.2.2]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg s⁻¹)]

end ColumnScalingExample

/-! ### Uniform Condition Bound (`lemma_kappa`, `main.tex:745--752`) -/

section LemmaKappa

private lemma isUnit_of_upperTri_diag_pos {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hRtri : R.IsUpperTriangular) (hRdiag_pos : ∀ j : Fin d, 0 < R j j) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hRtri]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hRdiag_pos j).ne')

/-- Uniform condition bound on the column-normalized triangular factor `colNormalize R` under the
orthogonalization angle threshold `τ ‖R e_j‖ ≤ R_{j,j}` (`lemma_kappa`, `main.tex:745--752`). -/
theorem lemma_kappa {d N : ℕ} {τ : ℝ} (hτ_pos : 0 < τ) (hd_pos : 0 < d) (hdN : d ≤ N)
    {R : Matrix (Fin d) (Fin d) ℝ} (hRtri : R.IsUpperTriangular)
    (hRdiag_pos : ∀ j : Fin d, 0 < R j j)
    (hangle : ∀ j : Fin d, τ * ‖WithLp.toLp 2 (R.col j)‖ ≤ R j j) :
    (colNormalize R).frobeniusCondNumber ≤ barKappa τ N := by
  let Rbar : Matrix (Fin d) (Fin d) ℝ := colNormalize R
  let M : Matrix (Fin d) (Fin d) ℝ := Rbar⁻¹
  have hR_unit : IsUnit R := isUnit_of_upperTri_diag_pos hRtri hRdiag_pos
  have hR_col_ne : ∀ j : Fin d, ‖WithLp.toLp 2 (R.col j)‖ ≠ 0 :=
    norm_col_ne_zero_of_isUnit hR_unit
  have hRbar_tri : Rbar.IsUpperTriangular := isUpperTriangular_colNormalize hRtri
  have hRbar_unit : IsUnit Rbar := isUnit_colNormalize hRtri hRdiag_pos
  have hRbar_det : IsUnit Rbar.det := (Matrix.isUnit_iff_isUnit_det Rbar).mp hRbar_unit
  have hM_tri : M.IsUpperTriangular :=
    isUpperTriangular_inv_of_isUpperTriangular_of_isUnit hRbar_tri hRbar_unit
  have hmul : Rbar * M = 1 := Matrix.mul_nonsing_inv Rbar hRbar_det
  have hτ_le_diag : ∀ j : Fin d, τ ≤ Rbar j j := by
    intro j
    have hcol_pos : 0 < ‖WithLp.toLp 2 (R.col j)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (hR_col_ne j).symm
    dsimp [Rbar]
    rw [colNormalize_apply R hR_col_ne, le_div_iff₀ hcol_pos]
    exact hangle j
  have hgeom : ∀ m : ℕ, ∑ s ∈ Finset.range m, τ⁻¹ * (1 + τ⁻¹) ^ s = (1 + τ⁻¹) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      ring
  have hM_bound : ∀ m : ℕ, ∀ p j : Fin d, p.1 ≤ j.1 → j.1 - p.1 = m →
      |M p j| ≤ τ⁻¹ * (1 + τ⁻¹) ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro p j hpj hm
      have hrow : (Rbar * M) p j = (1 : Matrix (Fin d) (Fin d) ℝ) p j := by
        rw [hmul]
      have hRpp_pos : 0 < Rbar p p := lt_of_lt_of_le hτ_pos (hτ_le_diag p)
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hp_eq : p = j := Fin.ext (by omega)
        subst hp_eq
        have hsum_single : ∑ l : Fin d, Rbar p l * M l p = Rbar p p * M p p := by
          refine Finset.sum_eq_single p ?_ ?_
          · intro l _ hlp
            rcases lt_or_gt_of_ne hlp with hlt | hgt
            · rw [hRbar_tri hlt, zero_mul]
            · rw [hM_tri hgt, mul_zero]
          · intro hp
            exact False.elim (hp (Finset.mem_univ p))
        rw [Matrix.mul_apply, hsum_single, Matrix.one_apply_eq] at hrow
        have hMpp : M p p = (Rbar p p)⁻¹ := eq_inv_of_mul_eq_one_right hrow
        rw [hMpp, abs_inv, abs_of_pos hRpp_pos, pow_zero, mul_one]
        exact inv_anti₀ hτ_pos (hτ_le_diag p)
      · have hp_lt_j : p < j := Fin.lt_def.mpr (by omega)
        have hp_ne_j : p ≠ j := ne_of_lt hp_lt_j
        rw [Matrix.mul_apply, Matrix.one_apply_ne hp_ne_j] at hrow
        let S : Finset (Fin d) :=
          (Finset.univ.erase p).filter (fun l : Fin d ↦ p.1 < l.1 ∧ l.1 ≤ j.1)
        have hrest_zero :
            ∑ l ∈ (Finset.univ.erase p).filter (fun l : Fin d ↦ ¬ (p.1 < l.1 ∧ l.1 ≤ j.1)),
              Rbar p l * M l j = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          rw [Finset.mem_filter] at hl
          have hlp : l ≠ p := (Finset.mem_erase.mp hl.1).1
          by_cases hlt : l.1 < p.1
          · rw [hRbar_tri (Fin.lt_def.mpr hlt), zero_mul]
          · have hpl : p.1 < l.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hlp (Fin.ext h.symm))
            have hjl : j < l := Fin.lt_def.mpr (not_le.mp fun hle ↦ hl.2 ⟨hpl, hle⟩)
            rw [hM_tri hjl, mul_zero]
        have hsum_split :
            ∑ l : Fin d, Rbar p l * M l j = Rbar p p * M p j + ∑ l ∈ S, Rbar p l * M l j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase p)
              (fun l : Fin d ↦ p.1 < l.1 ∧ l.1 ≤ j.1),
            hrest_zero, add_zero]
        rw [hsum_split] at hrow
        have hneg : Rbar p p * M p j = - ∑ l ∈ S, Rbar p l * M l j :=
          eq_neg_of_add_eq_zero_left hrow
        have habs_eq : Rbar p p * |M p j| = |∑ l ∈ S, Rbar p l * M l j| := by
          rw [← abs_of_pos hRpp_pos, ← abs_mul, hneg, abs_neg]
        have habs_le : Rbar p p * |M p j| ≤ (1 + τ⁻¹) ^ m := by
          rw [habs_eq]
          calc |∑ l ∈ S, Rbar p l * M l j|
              ≤ ∑ l ∈ S, |Rbar p l * M l j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ l ∈ S, |Rbar p l| * |M l j| := by simp only [abs_mul]
            _ ≤ ∑ l ∈ S, 1 * (τ⁻¹ * (1 + τ⁻¹) ^ (j.1 - l.1)) := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                have hlS := (Finset.mem_filter.mp hl).2
                have hlt_m : j.1 - l.1 < m := by omega
                exact mul_le_mul (abs_apply_colNormalize_le_one R p l)
                  (ih (j.1 - l.1) hlt_m l j hlS.2 rfl) (abs_nonneg _) zero_le_one
            _ = ∑ s ∈ S.image (fun l : Fin d ↦ j.1 - l.1), τ⁻¹ * (1 + τ⁻¹) ^ s := by
                simp only [one_mul]
                rw [Finset.sum_image]
                intro l₁ hl₁ l₂ hl₂ heq
                dsimp only at heq
                have h1 := (Finset.mem_filter.mp hl₁).2.2
                have h2 := (Finset.mem_filter.mp hl₂).2.2
                exact Fin.ext (by omega)
            _ ≤ ∑ s ∈ Finset.range m, τ⁻¹ * (1 + τ⁻¹) ^ s := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                · intro s hs
                  rcases Finset.mem_image.mp hs with ⟨l, hl, rfl⟩
                  have hlS := (Finset.mem_filter.mp hl).2
                  rw [Finset.mem_range]
                  omega
                · intro s _ _
                  positivity
            _ = (1 + τ⁻¹) ^ m - 1 := hgeom m
            _ ≤ (1 + τ⁻¹) ^ m := sub_le_self _ zero_le_one
        have hτ_mul : τ * |M p j| ≤ (1 + τ⁻¹) ^ m :=
          le_trans (mul_le_mul_of_nonneg_right (hτ_le_diag p) (abs_nonneg _)) habs_le
        calc |M p j| = τ⁻¹ * (τ * |M p j|) := by field_simp [hτ_pos.ne']
          _ ≤ τ⁻¹ * (1 + τ⁻¹) ^ m := mul_le_mul_of_nonneg_left hτ_mul (by positivity)
  have hM_all : ∀ p j : Fin d, |M p j| ≤ τ⁻¹ * (1 + τ⁻¹) ^ (N - 1) := by
    intro p j
    by_cases hpj : p.1 ≤ j.1
    · have hdiff : j.1 - p.1 ≤ N - 1 := by omega
      have hbase : (1 : ℝ) ≤ 1 + τ⁻¹ := by linarith [inv_pos.mpr hτ_pos]
      calc |M p j| ≤ τ⁻¹ * (1 + τ⁻¹) ^ (j.1 - p.1) := hM_bound (j.1 - p.1) p j hpj rfl
        _ ≤ τ⁻¹ * (1 + τ⁻¹) ^ (N - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hdiff) (by positivity)
    · have hgt : j < p := Fin.lt_def.mpr (not_le.mp hpj)
      rw [hM_tri hgt, abs_zero]
      positivity
  let B_inv : ℝ := τ⁻¹ * (1 + τ⁻¹) ^ (N - 1)
  have hB_inv_nonneg : 0 ≤ B_inv := by positivity
  have hM_frob_le : M.frobNorm ≤ (N : ℝ) * B_inv := by
    have hd_le : M.frobNorm ≤ (d : ℝ) * B_inv := by
      refine (sq_le_sq₀ (PaperLib.Matrix.frobNorm_nonneg M) (by positivity)).mp ?_
      rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq]
      calc ∑ p : Fin d, ∑ j : Fin d, M p j ^ 2
          = ∑ p : Fin d, ∑ j : Fin d, |M p j| ^ 2 := by simp only [sq_abs]
        _ ≤ ∑ _p : Fin d, ∑ _j : Fin d, B_inv ^ 2 := by
            refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            exact pow_le_pow_left₀ (abs_nonneg _) (hM_all p j) 2
        _ = ((d : ℝ) * B_inv) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    exact le_trans hd_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdN) hB_inv_nonneg)
  have hRbar_frob : Rbar.frobNorm ≤ Real.sqrt (N : ℝ) := by
    dsimp [Rbar]
    rw [frobNorm_colNormalize R hR_col_ne, Fintype.card_fin]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hdN)
  rw [frobeniusCondNumber_eq_frobNorm_mul_inv]
  calc Rbar.frobNorm * M.frobNorm
      ≤ Real.sqrt (N : ℝ) * ((N : ℝ) * B_inv) :=
        mul_le_mul hRbar_frob hM_frob_le (PaperLib.Matrix.frobNorm_nonneg M) (Real.sqrt_nonneg _)
    _ = (N : ℝ) * Real.sqrt (N : ℝ) * τ⁻¹ * (1 + τ⁻¹) ^ (N - 1) := by
        dsimp [B_inv]
        ring
    _ = barKappa τ N := (barKappa_eq_mul_sqrt τ N).symm

/-- Dimension-unrestricted variant of `lemma_kappa` covering also the empty active window
`d = 0` (`lemma_kappa`, `main.tex:745--752`). -/
theorem lemma_kappa_of_le {d N : ℕ} {τ : ℝ} (hτ_pos : 0 < τ) (hdN : d ≤ N)
    {R : Matrix (Fin d) (Fin d) ℝ} (hRtri : R.IsUpperTriangular)
    (hRdiag_pos : ∀ j : Fin d, 0 < R j j)
    (hangle : ∀ j : Fin d, τ * ‖WithLp.toLp 2 (R.col j)‖ ≤ R j j) :
    (colNormalize R).frobeniusCondNumber ≤ barKappa τ N := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : (colNormalize R).frobNorm = 0 := by
      dsimp only [Matrix.frobNorm]
      rw [PaperLib.Matrix.frobNorm_def]
      simp
    rw [frobeniusCondNumber_eq_frobNorm_mul_inv, h0, zero_mul]
    exact barKappa_nonneg hτ_pos.le N
  · exact lemma_kappa hτ_pos hd_pos hdN hRtri hRdiag_pos hangle

end LemmaKappa

/-! ### Multi-secant inverse-Jacobian perturbation bounds (`lemma5.7`, `main.tex:754--784`) -/

section Lemma35

/-- Multi-secant inverse-Jacobian decomposition identity (`lemma5.7`, `main.tex:758--760`). -/
theorem lemma5_7_identity {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (ΔX : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin n) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) :
    let ΔF := Q * R
    let Jinv := jacInvMatrix F xStar
    B + (ΔX - B * ΔF) * ΔF.pinv - Jinv =
      (B - Jinv) * (1 - Q * Qᵀ) + (deltaXHat ΔX R - Jinv * Q) * Qᵀ := by
  intro ΔF Jinv
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hpinv : ΔF.pinv = R⁻¹ * Qᵀ := pinv_mul_of_isUnitaryCols_of_isUnit hQ hR
  have hterm : (ΔX - B * ΔF) * ΔF.pinv = deltaXHat ΔX R * Qᵀ - B * Q * Qᵀ := by
    rw [hpinv, deltaXHat_def]
    calc (ΔX - B * (Q * R)) * (R⁻¹ * Qᵀ)
        = ΔX * (R⁻¹ * Qᵀ) - (B * (Q * R)) * (R⁻¹ * Qᵀ) := Matrix.sub_mul _ _ _
      _ = ΔX * R⁻¹ * Qᵀ - B * Q * (R * R⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = ΔX * R⁻¹ * Qᵀ - B * Q * Qᵀ := by rw [Matrix.mul_nonsing_inv R hdetR, Matrix.mul_one]
  rw [hterm]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  module

/-- Frobenius-norm bound on `(ΔX_hat - J_*⁻¹ Q) Qᵀ` (`lemma5.7`, `main.tex:763`). -/
theorem lemma5_7_frob_bound {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {L κ ρ ε : ℝ}
    (hreg : IsBoostConvRegular F E xStar L)
    (hball : Metric.closedBall xStar κ ⊆ E) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hlower : ∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
      (1 / ρ) * ‖y - z‖ ≤ ‖F y - F z‖)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : Fin d → ℕ}
    {Q : Matrix (Fin n) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsUnitaryCols) (hRtri : R.IsUpperTriangular) (hR : IsUnit R)
    (hqr : deltaFIndexed F x idx = Q * R)
    (hx : ∀ p : Fin d,
      x (idx p) ∈ Metric.closedBall xStar κ ∧ x (idx p - 1) ∈ Metric.closedBall xStar κ)
    (hℓ : ∀ p : Fin d, max ‖x (idx p) - xStar‖ ‖x (idx p - 1) - xStar‖ ≤ ε) :
    Matrix.frobNorm ((deltaXHat (deltaXIndexed x idx) R - jacInvMatrix F xStar * Q) * Qᵀ) ≤
      (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
        (colNormalize R).frobeniusCondNumber * ε * alphaConst d := by
  have hL : 0 ≤ L := ((isBoostConvRegular_def F E xStar L).mp hreg).2.2.2.2.2.2.1
  set ΔX := deltaXIndexed x idx
  set Jinv := jacInvMatrix F xStar
  set JinvCLM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Jinv
  set C := ‖JinvCLM‖ * L * ρ
  have hC_nonneg : 0 ≤ C := by positivity
  have hrhs_nonneg : 0 ≤ C * (colNormalize R).frobeniusCondNumber * ε * alphaConst d :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_nonneg (Matrix.frobeniusCondNumber_nonneg _)) hε)
      (alphaConst_nonneg d)
  rw [frobNorm_mul_transpose_of_isUnitaryCols _ hQ]
  refine (sq_le_sq₀ (PaperLib.Matrix.frobNorm_nonneg _) hrhs_nonneg).mp ?_
  rw [frobNorm_sq_eq_sum_col_norm_sq]
  have hcol_bound : ∀ j : Fin d,
      ‖WithLp.toLp 2 ((deltaXHat ΔX R - Jinv * Q).col j)‖ ^ 2 ≤
        (C * (colNormalize R).frobeniusCondNumber * ε) ^ 2 * ((j.1 : ℝ) + 1) ^ 2 := by
    intro j
    have hcol_eq : WithLp.toLp 2 ((deltaXHat ΔX R - Jinv * Q).col j) =
        WithLp.toLp 2 ((deltaXHat ΔX R).col j) -
          Jinv.toEuclideanLin (WithLp.toLp 2 (Q.col j)) := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.col_apply, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]
    have hsum_le :
        (∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1),
          max ‖x (idx p) - xStar‖ ‖x (idx p - 1) - xStar‖) ≤
            ((j.1 : ℝ) + 1) * ε := by
      have hcard : (Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1)).card = j.1 + 1 := by
        have hbi : Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1) =
            (Finset.range (j.1 + 1)).attachFin (fun m hm ↦
              lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.succ_le_of_lt j.2)) := by
          ext p
          simp
        rw [hbi, Finset.card_attachFin, Finset.card_range]
      calc (∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1),
              max ‖x (idx p) - xStar‖ ‖x (idx p - 1) - xStar‖)
          ≤ ∑ _ ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1), ε :=
            Finset.sum_le_sum fun p _ ↦ hℓ p
        _ = ((Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1)).card : ℝ) * ε := by
            simp [nsmul_eq_mul]
        _ = ((j.1 : ℝ) + 1) * ε := by
            rw [hcard]
            push_cast
            ring
    have hnorm_le :
        ‖WithLp.toLp 2 ((deltaXHat ΔX R - Jinv * Q).col j)‖ ≤
          (C * (colNormalize R).frobeniusCondNumber * ε) * ((j.1 : ℝ) + 1) := by
      rw [hcol_eq]
      calc ‖WithLp.toLp 2 ((deltaXHat ΔX R).col j) -
              Jinv.toEuclideanLin (WithLp.toLp 2 (Q.col j))‖
          ≤ C * (colNormalize R).frobeniusCondNumber *
              ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 ≤ j.1),
                max ‖x (idx p) - xStar‖ ‖x (idx p - 1) - xStar‖ :=
            lemma5_6_indexed hreg hball hρ hlower hQ hRtri hR hqr hx j
        _ ≤ C * (colNormalize R).frobeniusCondNumber * (((j.1 : ℝ) + 1) * ε) :=
            mul_le_mul_of_nonneg_left hsum_le
              (mul_nonneg hC_nonneg (Matrix.frobeniusCondNumber_nonneg _))
        _ = (C * (colNormalize R).frobeniusCondNumber * ε) * ((j.1 : ℝ) + 1) := by ring
    calc ‖WithLp.toLp 2 ((deltaXHat ΔX R - Jinv * Q).col j)‖ ^ 2
        ≤ ((C * (colNormalize R).frobeniusCondNumber * ε) * ((j.1 : ℝ) + 1)) ^ 2 := by
          gcongr
      _ = (C * (colNormalize R).frobeniusCondNumber * ε) ^ 2 * ((j.1 : ℝ) + 1) ^ 2 := by ring
  calc ∑ j : Fin d, ‖WithLp.toLp 2 ((deltaXHat ΔX R - Jinv * Q).col j)‖ ^ 2
      ≤ ∑ j : Fin d,
          (C * (colNormalize R).frobeniusCondNumber * ε) ^ 2 * ((j.1 : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hcol_bound j
    _ = (C * (colNormalize R).frobeniusCondNumber * ε) ^ 2 *
          ∑ j : Fin d, ((j.1 : ℝ) + 1) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (C * (colNormalize R).frobeniusCondNumber * ε) ^ 2 * alphaConst d ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) d,
          sum_range_sq_cast, alphaConst_sq]
    _ = (C * (colNormalize R).frobeniusCondNumber * ε * alphaConst d) ^ 2 := by ring

/-- Spectral-norm perturbation bound for the multi-secant approximate inverse Jacobian
(`main.tex:754--784`). -/
theorem lemma5_7_opNorm_bound {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {L κ ρ ε : ℝ}
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hreg : IsBoostConvRegular F E xStar L)
    (hball : Metric.closedBall xStar κ ⊆ E) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hlower : ∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
      (1 / ρ) * ‖y - z‖ ≤ ‖F y - F z‖)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : Fin d → ℕ}
    {Q : Matrix (Fin n) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsUnitaryCols) (hRtri : R.IsUpperTriangular) (hR : IsUnit R)
    (hqr : deltaFIndexed F x idx = Q * R)
    (hx : ∀ p : Fin d,
      x (idx p) ∈ Metric.closedBall xStar κ ∧ x (idx p - 1) ∈ Metric.closedBall xStar κ)
    (hℓ : ∀ p : Fin d, max ‖x (idx p) - xStar‖ ‖x (idx p - 1) - xStar‖ ≤ ε) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (B + (deltaXIndexed x idx - B * deltaFIndexed F x idx) *
          (deltaFIndexed F x idx).pinv - jacInvMatrix F xStar)‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ +
        (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
          (colNormalize R).frobeniusCondNumber * ε * alphaConst d := by
  set ΔX := deltaXIndexed x idx
  set ΔF := deltaFIndexed F x idx
  set Jinv := jacInvMatrix F xStar
  have hid : B + (ΔX - B * ΔF) * ΔF.pinv - Jinv =
      (B - Jinv) * (1 - Q * Qᵀ) + (deltaXHat ΔX R - Jinv * Q) * Qᵀ := by
    change B + (ΔX - B * deltaFIndexed F x idx) * (deltaFIndexed F x idx).pinv - Jinv = _
    rw [show deltaFIndexed F x idx = Q * R from hqr]
    exact lemma5_7_identity F xStar B ΔX hQ hR
  rw [hid, map_add, map_mul]
  calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - Jinv) *
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - Q * Qᵀ) +
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((deltaXHat ΔX R - Jinv * Q) * Qᵀ)‖
      ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - Jinv) *
            Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - Q * Qᵀ)‖ +
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((deltaXHat ΔX R - Jinv * Q) * Qᵀ)‖ :=
        norm_add_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - Jinv)‖ *
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - Q * Qᵀ)‖ +
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((deltaXHat ΔX R - Jinv * Q) * Qᵀ)‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - Jinv)‖ * 1 +
          Matrix.frobNorm ((deltaXHat ΔX R - Jinv * Q) * Qᵀ) := by
        gcongr
        · exact opNorm_one_sub_mul_transpose_le_one hQ
        · exact opNorm_toEuclideanCLM_le_frobNorm _
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - Jinv)‖ +
          (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Jinv‖ * L * ρ) *
            (colNormalize R).frobeniusCondNumber * ε * alphaConst d := by
        rw [mul_one]
        gcongr
        exact lemma5_7_frob_bound hreg hball hρ hε hlower hQ hRtri hR hqr hx hℓ

/-- Spectral-norm perturbation bound for the multi-secant approximate inverse Jacobian using the
uniform condition bound `barKappa τ N` (`main.tex:782`). -/
theorem lemma5_7_opNorm_bound_barKappa {n d N : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {L κ ρ ε τ : ℝ}
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hreg : IsBoostConvRegular F E xStar L)
    (hball : Metric.closedBall xStar κ ⊆ E) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hτ_pos : 0 < τ) (hdN : d ≤ N)
    (hlower : ∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
      (1 / ρ) * ‖y - z‖ ≤ ‖F y - F z‖)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : Fin d → ℕ}
    {Q : Matrix (Fin n) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsUnitaryCols) (hRtri : R.IsUpperTriangular)
    (hRdiag_pos : ∀ j : Fin d, 0 < R j j)
    (hangle : ∀ j : Fin d, τ * ‖WithLp.toLp 2 (R.col j)‖ ≤ R j j)
    (hqr : deltaFIndexed F x idx = Q * R)
    (hx : ∀ p : Fin d,
      x (idx p) ∈ Metric.closedBall xStar κ ∧ x (idx p - 1) ∈ Metric.closedBall xStar κ)
    (hℓ : ∀ p : Fin d, max ‖x (idx p) - xStar‖ ‖x (idx p - 1) - xStar‖ ≤ ε) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (B + (deltaXIndexed x idx - B * deltaFIndexed F x idx) *
          (deltaFIndexed F x idx).pinv - jacInvMatrix F xStar)‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ +
        (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
          barKappa τ N * ε * alphaConst N := by
  have hL : 0 ≤ L := ((isBoostConvRegular_def F E xStar L).mp hreg).2.2.2.2.2.2.1
  have hR : IsUnit R := isUnit_of_upperTri_diag_pos hRtri hRdiag_pos
  have h57 := lemma5_7_opNorm_bound B hreg hball hρ hε hlower hQ hRtri hR hqr hx hℓ
  have hkappa : (colNormalize R).frobeniusCondNumber ≤ barKappa τ N :=
    lemma_kappa_of_le hτ_pos hdN hRtri hRdiag_pos hangle
  have halpha : alphaConst d ≤ alphaConst N := alphaConst_mono hdN
  have hC_nonneg :
      0 ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ := by
    positivity
  have hprod :
      (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
          (colNormalize R).frobeniusCondNumber * ε * alphaConst d ≤
        (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
          barKappa τ N * ε * alphaConst N := by
    have h1 :
        (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
            (colNormalize R).frobeniusCondNumber ≤
          (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
            barKappa τ N :=
      mul_le_mul_of_nonneg_left hkappa hC_nonneg
    have h2 :
        (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
            (colNormalize R).frobeniusCondNumber * ε ≤
          (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
            barKappa τ N * ε :=
      mul_le_mul_of_nonneg_right h1 hε
    have h3 :
        0 ≤ (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
          barKappa τ N * ε :=
      mul_nonneg (mul_nonneg hC_nonneg (barKappa_nonneg hτ_pos.le N)) hε
    exact mul_le_mul h2 halpha (alphaConst_nonneg _) h3
  linarith

end Lemma35

/-! ### Local Linear Convergence (`Theorem_conv`, `main.tex:787--801`) and Remarks -/

section ConvergenceTheorem

/-- Local linear convergence of stabilized `BoostConv` with a general preconditioner `B`
(`Theorem_conv`, `main.tex:787--801`). -/
theorem theorem_conv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {L κ ρ ε δ τ : ℝ} {N : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {d : ℕ → ℕ} {idx : ∀ m, Fin (d m) → ℕ}
    {Q : ∀ m, Matrix (Fin n) (Fin (d m)) ℝ}
    {R : ∀ m, Matrix (Fin (d m)) (Fin (d m)) ℝ}
    (hreg : IsBoostConvRegular F E xStar L)
    (hball : Metric.closedBall xStar κ ⊆ E) (hρ : 0 < ρ)
    (hbilip : ∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
      (1 / ρ) * ‖y - z‖ ≤ ‖F y - F z‖ ∧ ‖F y - F z‖ ≤ ρ * ‖y - z‖)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hstab : IsStabilizedIterates F B N τ x d idx Q R)
    (hε_pos : 0 < ε) (hεκ : ε ≤ κ) (hx0 : ‖x 0 - xStar‖ ≤ ε)
    (hB : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ ≤ δ)
    (hcontr :
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ε +
        (δ + (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
          barKappa τ N * ε * alphaConst N) * ρ < 1) :
    let a : ℝ :=
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ε +
        (δ + (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
          barKappa τ N * ε * alphaConst N) * ρ
    a ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ q ∈ Set.Ico a 1, ∀ m : ℕ,
        x (m + 1) ∈ Metric.closedBall xStar ε ∧ Metric.closedBall xStar ε ⊆ E ∧
          ‖x (m + 1) - xStar‖ ≤ q * ‖x m - xStar‖ ∧
          ‖x (m + 1) - xStar‖ ≤ q ^ (m + 1) * ‖x 0 - xStar‖ := by
  intro a
  rcases (isBoostConvRegular_def F E xStar L).mp hreg with
    ⟨_, _, hxStar, hFxStar, _, hJ_unit, hL, _⟩
  let J := fderiv ℝ F xStar
  let Jinv := jacInvMatrix F xStar
  let JinvCLM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Jinv
  let C : ℝ := ‖JinvCLM‖ * L * ρ
  have hδ_nonneg : 0 ≤ δ := le_trans (norm_nonneg _) hB
  have hC_nonneg : 0 ≤ C := by positivity
  have hbar_nonneg : 0 ≤ barKappa τ N := barKappa_nonneg hτ.1.le N
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact add_nonneg (by positivity)
      (mul_nonneg (add_nonneg hδ_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hC_nonneg hbar_nonneg) hε_pos.le)
          (alphaConst_nonneg N))) hρ.le)
  refine ⟨⟨ha_nonneg, hcontr⟩, ?_⟩
  intro q ⟨haq, hq1⟩
  have hq_nonneg : 0 ≤ q := le_trans ha_nonneg haq
  have ha_eq : a = ‖JinvCLM‖ * L * ε + (δ + C * barKappa τ N * ε * alphaConst N) * ρ := rfl
  have hball_eps : Metric.closedBall xStar ε ⊆ E :=
    (Metric.closedBall_subset_closedBall hεκ).trans hball
  have hxStar_ball : xStar ∈ Metric.closedBall xStar κ := by
    rw [Metric.mem_closedBall, dist_self]
    exact le_trans hε_pos.le hεκ
  have hstep : ∀ m : ℕ, (∀ i ≤ m, ‖x i - xStar‖ ≤ ε) →
      x (m + 1) ∈ Metric.closedBall xStar ε ∧ ‖x (m + 1) - xStar‖ ≤ q * ‖x m - xStar‖ := by
    intro m hm_ball
    have hxm_eps : ‖x m - xStar‖ ≤ ε := hm_ball m (le_refl m)
    have hxm_ball : x m ∈ Metric.closedBall xStar κ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_trans hxm_eps hεκ
    let ΔX_m := deltaXIndexed x (idx m)
    let ΔF_m := deltaFIndexed F x (idx m)
    let H_m := B + (ΔX_m - B * ΔF_m) * ΔF_m.pinv
    have hnext_sub :
        x (m + 1) - xStar =
          JinvCLM (J (x m - xStar) - (F (x m) - F xStar)) -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)) (F (x m) - F xStar) := by
      have hid : JinvCLM (J (x m - xStar)) = x m - xStar := by
        change (JinvCLM * J) (x m - xStar) = x m - xStar
        rw [jacInvMatrix_comp_fderiv hJ_unit]
        rfl
      have hlin :
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)) (F (x m)) =
            B.toEuclideanLin (F (x m)) +
              (ΔX_m - B * ΔF_m).toEuclideanLin (ΔF_m.pinv.toEuclideanLin (F (x m))) -
                JinvCLM (F (x m)) := by
        rw [Matrix.toEuclideanCLM_apply]
        apply WithLp.ofLp_injective 2
        ext i
        simp [H_m, JinvCLM, toLpLin_apply, Matrix.mulVec_mulVec]
      calc x (m + 1) - xStar
          = JinvCLM (J (x m - xStar)) -
              (B.toEuclideanLin (F (x m)) +
                (ΔX_m - B * ΔF_m).toEuclideanLin (ΔF_m.pinv.toEuclideanLin (F (x m)))) := by
              rw [hstab.step_eq m, hid]
              abel
        _ = JinvCLM (J (x m - xStar) - (F (x m) - F xStar)) -
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)) (F (x m) - F xStar) := by
              rw [hFxStar, sub_zero, hlin, map_sub JinvCLM]
              abel
    have hH_opNorm :
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)‖ ≤
          δ + C * barKappa τ N * ε * alphaConst N := by
      cases m with
      | zero =>
        have hΔX0 : ΔX_m = 0 := by
          ext i p
          exact Fin.elim0 (hstab.dim_zero ▸ p)
        have hΔF0 : ΔF_m = 0 := by
          ext i p
          exact Fin.elim0 (hstab.dim_zero ▸ p)
        have hH0 : H_m = B := by
          dsimp [H_m]
          rw [hΔX0, hΔF0]
          simp
        rw [hH0]
        have hnonneg : 0 ≤ C * barKappa τ N * ε * alphaConst N :=
          mul_nonneg (mul_nonneg (mul_nonneg hC_nonneg hbar_nonneg) hε_pos.le)
            (alphaConst_nonneg N)
        linarith
      | succ k =>
        have hx_idx : ∀ p : Fin (d (k + 1)),
            x (idx (k + 1) p) ∈ Metric.closedBall xStar κ ∧
              x (idx (k + 1) p - 1) ∈ Metric.closedBall xStar κ := by
          intro p
          rcases hstab.idx_bounds (k + 1) p with ⟨_, hp_le⟩
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_eq_norm]
            exact le_trans (hm_ball (idx (k + 1) p) hp_le) hεκ
          · rw [Metric.mem_closedBall, dist_eq_norm]
            exact le_trans
              (hm_ball (idx (k + 1) p - 1) (le_trans (Nat.sub_le _ _) hp_le)) hεκ
        have hℓ_idx : ∀ p : Fin (d (k + 1)),
            max ‖x (idx (k + 1) p) - xStar‖ ‖x (idx (k + 1) p - 1) - xStar‖ ≤ ε := by
          intro p
          rcases hstab.idx_bounds (k + 1) p with ⟨_, hp_le⟩
          exact max_le (hm_ball (idx (k + 1) p) hp_le)
            (hm_ball (idx (k + 1) p - 1) (le_trans (Nat.sub_le _ _) hp_le))
        have h57 := lemma5_7_opNorm_bound_barKappa B hreg hball hρ hε_pos.le hτ.1
          (hstab.dim_le (k + 1)) (fun y hy z hz ↦ (hbilip y hy z hz).1)
          (hstab.unitary_Q (k + 1)) (hstab.upperTri_R (k + 1)) (hstab.diag_pos_R (k + 1))
          (hstab.angle_R (k + 1)) (hstab.qr_eq (k + 1)) hx_idx hℓ_idx
        dsimp [H_m, ΔX_m, ΔF_m, Jinv, C] at h57 ⊢
        linarith
    have hterm1 :
        ‖JinvCLM (J (x m - xStar) - (F (x m) - F xStar))‖ ≤
          (‖JinvCLM‖ * L * ε) * ‖x m - xStar‖ := by
      have hlip_m :
          ‖F (x m) - F xStar - J (x m - xStar)‖ ≤ L * ‖x m - xStar‖ * ‖x m - xStar‖ := by
        have h := lipschitz_residual_sub_fderiv hreg (hball hxm_ball) hxStar
        simpa [J] using h
      calc ‖JinvCLM (J (x m - xStar) - (F (x m) - F xStar))‖
          ≤ ‖JinvCLM‖ * ‖J (x m - xStar) - (F (x m) - F xStar)‖ := JinvCLM.le_opNorm _
        _ = ‖JinvCLM‖ * ‖F (x m) - F xStar - J (x m - xStar)‖ := by rw [norm_sub_rev]
        _ ≤ ‖JinvCLM‖ * (L * ‖x m - xStar‖ * ‖x m - xStar‖) := by gcongr
        _ ≤ ‖JinvCLM‖ * (L * ε * ‖x m - xStar‖) := by gcongr
        _ = (‖JinvCLM‖ * L * ε) * ‖x m - xStar‖ := by ring
    have hterm2 :
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)) (F (x m) - F xStar)‖ ≤
          (δ + C * barKappa τ N * ε * alphaConst N) * (ρ * ‖x m - xStar‖) := by
      have hF_upper : ‖F (x m) - F xStar‖ ≤ ρ * ‖x m - xStar‖ :=
        (hbilip (x m) hxm_ball xStar hxStar_ball).2
      calc ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)) (F (x m) - F xStar)‖
          ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)‖ * ‖F (x m) - F xStar‖ :=
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)).le_opNorm _
        _ ≤ (δ + C * barKappa τ N * ε * alphaConst N) * (ρ * ‖x m - xStar‖) :=
            mul_le_mul hH_opNorm hF_upper (norm_nonneg _)
              (add_nonneg hδ_nonneg
                (mul_nonneg (mul_nonneg (mul_nonneg hC_nonneg hbar_nonneg) hε_pos.le)
                  (alphaConst_nonneg N)))
    have hnorm_next : ‖x (m + 1) - xStar‖ ≤ q * ‖x m - xStar‖ := by
      rw [hnext_sub]
      calc ‖JinvCLM (J (x m - xStar) - (F (x m) - F xStar)) -
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)) (F (x m) - F xStar)‖
          ≤ ‖JinvCLM (J (x m - xStar) - (F (x m) - F xStar))‖ +
              ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H_m - Jinv)) (F (x m) - F xStar)‖ :=
            norm_sub_le _ _
        _ ≤ (‖JinvCLM‖ * L * ε) * ‖x m - xStar‖ +
              (δ + C * barKappa τ N * ε * alphaConst N) * (ρ * ‖x m - xStar‖) :=
            add_le_add hterm1 hterm2
        _ = a * ‖x m - xStar‖ := by
            rw [ha_eq]
            ring
        _ ≤ q * ‖x m - xStar‖ := mul_le_mul_of_nonneg_right haq (norm_nonneg _)
    have hnext_ball : x (m + 1) ∈ Metric.closedBall xStar ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖x (m + 1) - xStar‖
          ≤ q * ‖x m - xStar‖ := hnorm_next
        _ ≤ 1 * ε := mul_le_mul hq1.le hxm_eps (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    exact ⟨hnext_ball, hnorm_next⟩
  have hind : ∀ m : ℕ,
      x (m + 1) ∈ Metric.closedBall xStar ε ∧ Metric.closedBall xStar ε ⊆ E ∧
        ‖x (m + 1) - xStar‖ ≤ q * ‖x m - xStar‖ ∧
        ‖x (m + 1) - xStar‖ ≤ q ^ (m + 1) * ‖x 0 - xStar‖ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hm_le : ∀ i ≤ m, ‖x i - xStar‖ ≤ ε := by
        intro i hi
        cases i with
        | zero => exact hx0
        | succ k =>
          have hkm : k < m := Nat.succ_le_iff.mp hi
          rcases ih k hkm with ⟨_, _, _, hqk⟩
          calc ‖x (k + 1) - xStar‖
              ≤ q ^ (k + 1) * ‖x 0 - xStar‖ := hqk
            _ ≤ 1 * ε := mul_le_mul (pow_le_one₀ hq_nonneg hq1.le) hx0 (norm_nonneg _) zero_le_one
            _ = ε := one_mul ε
      rcases hstep m hm_le with ⟨hball_next, hq_next⟩
      refine ⟨hball_next, hball_eps, hq_next, ?_⟩
      cases m with
      | zero => simpa [pow_one] using hq_next
      | succ k =>
        rcases ih k (Nat.lt_succ_self k) with ⟨_, _, _, hqk⟩
        calc ‖x (k + 2) - xStar‖
            ≤ q * ‖x (k + 1) - xStar‖ := hq_next
          _ ≤ q * (q ^ (k + 1) * ‖x 0 - xStar‖) :=
              mul_le_mul_of_nonneg_left hqk hq_nonneg
          _ = q ^ (k + 2) * ‖x 0 - xStar‖ := by
              rw [pow_succ']
              ring
  exact hind

/-- Auxiliary operator-norm comparison between `‖I - J_*⁻¹ B⁻¹‖` and `‖B - J_*⁻¹‖`: when
`IsUnit B`, the two norms bound each other multiplicatively via `‖B⁻¹‖` and `‖B‖`. Taken alone,
`‖B - J_*⁻¹‖ ≤ δ` requires no invertibility of `B` and is satisfied by singular matrices (such as
`B = 0` for `0 < n`), in contrast with the `v2` remark (`main.tex:832`) proving
`‖I - B J_*‖ ≤ δ * ρ < 1` (`isUnit_of_contraction_remark`) and the discussion of preconditioned
systems (`main.tex:495, 836`). -/
theorem preconditioned_condition_comparison {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (∀ (B : Matrix (Fin n) (Fin n) ℝ), IsUnit B →
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - jacInvMatrix F xStar * B⁻¹)‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ *
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B⁻¹‖ ∧
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - jacInvMatrix F xStar * B⁻¹)‖ *
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B‖) ∧
    (0 < n → ∃ (B : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ),
      ¬ IsUnit B ∧ 0 ≤ δ ∧
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ ≤ δ) := by
  refine ⟨?_, ?_⟩
  · intro B hB
    have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
    have hid1 : 1 - jacInvMatrix F xStar * B⁻¹ = (B - jacInvMatrix F xStar) * B⁻¹ := by
      rw [Matrix.sub_mul, Matrix.mul_nonsing_inv B hdetB]
    have hid2 : B - jacInvMatrix F xStar = (1 - jacInvMatrix F xStar * B⁻¹) * B := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdetB,
        Matrix.mul_one]
    refine ⟨?_, ?_⟩
    · rw [hid1, map_mul]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    · rw [hid2, map_mul]
      exact ContinuousLinearMap.opNorm_comp_le _ _
  · intro hn
    refine ⟨0, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖,
      ?_, norm_nonneg _, ?_⟩
    · intro hunit
      have hdet0 : IsUnit (0 : Matrix (Fin n) (Fin n) ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hunit
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      rw [Matrix.det_zero] at hdet0
      exact not_isUnit_zero hdet0
    · simp

/-- Under local regularity (`Assumption`) and the local upper Lipschitz bound
`‖F y - F z‖ ≤ ρ ‖y - z‖` on `closedBall xStar κ` (`κ > 0`, `ρ ≥ 0`), the Jacobian satisfies
`‖fderiv ℝ F xStar‖ ≤ ρ` (`main.tex:832`). -/
theorem opNorm_fderiv_le_of_bilipschitz {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {L κ ρ : ℝ}
    (hreg : IsBoostConvRegular F E xStar L) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (hupper : ∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
      ‖F y - F z‖ ≤ ρ * ‖y - z‖) :
    ‖fderiv ℝ F xStar‖ ≤ ρ := by
  rcases (isBoostConvRegular_def F E xStar L).mp hreg with
    ⟨_, _, hxStar, _, hdiff, _, _, _⟩
  have hF_hasDeriv : HasFDerivAt F (fderiv ℝ F xStar) xStar :=
    (hdiff xStar hxStar).hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv
    simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xStar
    have hF_hasDeriv' : HasFDerivAt F (fderiv ℝ F xStar) (xStar + (0 : ℝ) • v) := by
      simpa [zero_smul, add_zero] using hF_hasDeriv
    have hcomp := hF_hasDeriv'.comp_hasDerivAt 0 hline
    have htend_slope :
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (xStar + t • v) - F xStar))
          (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 ((fderiv ℝ F xStar) v)) := by
      simpa [slope_def_module, zero_add] using hcomp.tendsto_slope_zero
    have htend_norm :
        Filter.Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (F (xStar + t • v) - F xStar)‖)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 ‖(fderiv ℝ F xStar) v‖) := by
      refine (htend_slope.norm).mono_left ?_
      exact nhdsWithin_mono 0 fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)
    have hevent : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖t⁻¹ • (F (xStar + t • v) - F xStar)‖ ≤ ρ * ‖v‖ := by
      have hmem : Set.Ioo (0 : ℝ) (κ / ‖v‖) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (div_pos hκ hv_pos)
      filter_upwards [hmem] with t ht
      have ht_pos : 0 < t := ht.1
      have hball_pt : xStar + t • v ∈ Metric.closedBall xStar κ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        exact le_trans (mul_le_mul_of_nonneg_right ht.2.le hv_pos.le)
          (by rw [div_mul_cancel₀ _ hv_pos.ne'])
      have hball_xStar : xStar ∈ Metric.closedBall xStar κ := by
        rw [Metric.mem_closedBall, dist_self]
        exact hκ.le
      have hlip_t := hupper (xStar + t • v) hball_pt xStar hball_xStar
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip_t
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos]
      calc t⁻¹ * ‖F (xStar + t • v) - F xStar‖
          ≤ t⁻¹ * (ρ * (t * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hlip_t (inv_nonneg.mpr ht_pos.le)
        _ = ρ * ‖v‖ := by field_simp [ht_pos.ne']
    exact le_of_tendsto htend_norm hevent

/-- The contraction hypothesis of `theorem_conv` implies `δ * ρ < 1` (`main.tex:794, 832`). -/
theorem contraction_remark_delta_mul_lt_one {n N : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {L ρ ε δ τ : ℝ}
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hcontr :
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ε +
        (δ + (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
          barKappa τ N * ε * alphaConst N) * ρ < 1) :
    δ * ρ < 1 := by
  have h1 : 0 ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ε :=
    by positivity
  have h2 :
      0 ≤ (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
        barKappa τ N * ε * alphaConst N * ρ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (barKappa_nonneg hτ N)) hε)
      (alphaConst_nonneg N)) hρ
  linarith

/-- The `v2` Remark following `Theorem_conv` (`main.tex:832`): from `‖J_*‖ ≤ ρ`,
`‖B - J_*⁻¹‖ ≤ δ`, and `δ * ρ < 1`, it follows that `‖I - B J_*‖ ≤ δ * ρ < 1` and hence `B` is
nonsingular (`IsUnit B`). -/
theorem isUnit_of_contraction_remark {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ} {ρ δ : ℝ}
    (hJ_unit : IsUnit (fderiv ℝ F xStar))
    (hJ_norm : ‖fderiv ℝ F xStar‖ ≤ ρ)
    (hB : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ ≤ δ)
    (hρ : 0 ≤ ρ) (hδρ : δ * ρ < 1) :
    ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B * fderiv ℝ F xStar‖ ≤ δ * ρ ∧
      IsUnit B := by
  set J := fderiv ℝ F xStar
  set JinvCLM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacInvMatrix F xStar)
  set BCLM := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B
  have hid : (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - BCLM * J =
      -(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar) * J) := by
    rw [map_sub, sub_mul, neg_sub, jacInvMatrix_comp_fderiv hJ_unit]
  have hnorm_le :
      ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - BCLM * J‖ ≤ δ * ρ := by
    rw [hid, norm_neg]
    calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar) * J‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ * ‖J‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖J‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ :=
          mul_comm _ _
      _ ≤ ρ * δ := mul_le_mul hJ_norm hB (norm_nonneg _) hρ
      _ = δ * ρ := mul_comm _ _
  refine ⟨hnorm_le, ?_⟩
  have hBJ_inj : Function.Injective (BCLM * J) := by
    intro v₁ v₂ hv
    have hdiff : (BCLM * J) (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    have hnorm0 : ‖v₁ - v₂‖ = 0 := by
      have hle : ‖v₁ - v₂‖ ≤ (δ * ρ) * ‖v₁ - v₂‖ := by
        calc ‖v₁ - v₂‖
            = ‖((1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
                BCLM * J) (v₁ - v₂)‖ := by
              simp [hdiff]
          _ ≤ ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - BCLM * J‖ *
                ‖v₁ - v₂‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (δ * ρ) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      have h1_pos : 0 < 1 - δ * ρ := sub_pos.mpr hδρ
      have hprod_le : (1 - δ * ρ) * ‖v₁ - v₂‖ ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hprod_le h1_pos) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hB_inj : Function.Injective B.mulVec := by
    intro w₁ w₂ hw
    have hw_clm : BCLM (WithLp.toLp 2 w₁) = BCLM (WithLp.toLp 2 w₂) := by
      rw [Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp, hw]
    have hJinv_eq :
        (BCLM * J) (JinvCLM (WithLp.toLp 2 w₁)) = (BCLM * J) (JinvCLM (WithLp.toLp 2 w₂)) := by
      change BCLM ((J * JinvCLM) (WithLp.toLp 2 w₁)) = BCLM ((J * JinvCLM) (WithLp.toLp 2 w₂))
      rw [fderiv_comp_jacInvMatrix hJ_unit]
      simpa using hw_clm
    have hv_eq := hBJ_inj hJinv_eq
    have hw_lp : WithLp.toLp 2 w₁ = WithLp.toLp 2 w₂ := by
      calc WithLp.toLp 2 w₁ = (J * JinvCLM) (WithLp.toLp 2 w₁) := by
            rw [fderiv_comp_jacInvMatrix hJ_unit]
            rfl
        _ = J (JinvCLM (WithLp.toLp 2 w₁)) := rfl
        _ = J (JinvCLM (WithLp.toLp 2 w₂)) := congrArg J hv_eq
        _ = (J * JinvCLM) (WithLp.toLp 2 w₂) := rfl
        _ = WithLp.toLp 2 w₂ := by
            rw [fderiv_comp_jacInvMatrix hJ_unit]
            rfl
    exact congrArg (WithLp.ofLp (p := 2)) hw_lp
  exact Matrix.mulVec_injective_iff_isUnit.mp hB_inj

end ConvergenceTheorem

end Papers.arxiv_2603_20749
