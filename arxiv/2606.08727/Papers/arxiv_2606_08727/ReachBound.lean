module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08727.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Spherical Cap Reach Bound, Riesz Coefficient Bound, and Orthogonal Subspace Lower Bound

Formalizes the Hilbert-space geometry lemmas from Sections 3 and 6 of Elbrächter and Petersen
(arXiv:2606.08727):

1. `exists_abs_inner_le_of_almostOrthogonal` (`lem:main_technical`): any unit vector `x` has small
   inner product `≤ 4 * T ^ (-1/2)` with at least one member of any `T`-element unit family whose
   distinct pairs have inner product `≤ T ^ (-θ)` (`θ > 1`, `4 ^ (1 / (θ - 1)) ≤ T`).
2. `card_filter_abs_inner_gt_lt` (`cor:ReachBound`): fewer than `T` vectors among `n` pairwise
   `T ^ (-θ)`-almost orthogonal unit vectors can satisfy `4 * T ^ (-1/2) < |⟪z j, x⟫|`.
3. `exists_abs_inner_ge_sqrt_div_of_riesz` (`lem:MbGoodEnough_Riesz`): any unit vector in an
   `M`-term span of a `c`-Riesz dictionary has inner product at least `√(c / M)` with some
   dictionary element.
4. `exists_infDist_ge_of_orthogonal` (`lem:aux1`): an orthogonal `k`-tuple of norm-`δ` vectors
   cannot all lie closer than `δ * (1 - √(d / k))` to a subspace of dimension at most `d < k`.

## Main declarations

- `Papers.arxiv_2606_08727.exists_abs_inner_le_of_almostOrthogonal`
- `Papers.arxiv_2606_08727.card_filter_abs_inner_gt_lt`
- `Papers.arxiv_2606_08727.exists_abs_inner_ge_sqrt_div_of_riesz`
- `Papers.arxiv_2606_08727.exists_infDist_ge_of_orthogonal`

## Source correspondence

- `arxiv_version.tex`:
  - `\label{lem:main_technical}`: `exists_abs_inner_le_of_almostOrthogonal`.
  - `\label{cor:ReachBound}`: `card_filter_abs_inner_gt_lt`.
  - `\label{lem:MbGoodEnough_Riesz}`: `exists_abs_inner_ge_sqrt_div_of_riesz`.
  - `\label{lem:aux1}`: `exists_infDist_ge_of_orthogonal`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2606_08727

section ReachBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Technical almost-orthogonality lemma** (`lem:main_technical`): if `θ > 1`,
`4 ^ (1 / (θ - 1)) ≤ T`, `‖x‖ = 1`, and `z : Fin T → H` consists of unit vectors with
`|⟪z i, z j⟫| ≤ T ^ (-θ)` for `i ≠ j`, then at least one `j : Fin T` satisfies
`|⟪x, z j⟫| ≤ 4 * (T : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem exists_abs_inner_le_of_almostOrthogonal {θ : ℝ} (hθ : 1 < θ) {T : ℕ}
    (hT : (4 : ℝ) ^ (1 / (θ - 1)) ≤ (T : ℝ)) {x : H} (hx : ‖x‖ = 1) {z : Fin T → H}
    (hz_norm : ∀ j : Fin T, ‖z j‖ = 1)
    (hz_orth : ∀ i j : Fin T, i ≠ j → |⟪z i, z j⟫| ≤ (T : ℝ) ^ (-θ)) :
    ∃ j : Fin T, |⟪x, z j⟫| ≤ 4 * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ
  have h4_gt1 : (1 : ℝ) < (4 : ℝ) ^ (1 / (θ - 1)) :=
    Real.one_lt_rpow (by norm_num) (div_pos one_pos hθ1)
  have hT_gt1 : (1 : ℝ) < (T : ℝ) := h4_gt1.trans_le hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans hT_gt1
  have hT_nat_pos : 0 < T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    subst hT0
    linarith
  have : Nonempty (Fin T) := ⟨⟨0, hT_nat_pos⟩⟩
  have hT_rpow_ge4 : (4 : ℝ) ≤ (T : ℝ) ^ (θ - 1) := by
    calc
      (4 : ℝ) = ((4 : ℝ) ^ (1 / (θ - 1))) ^ (θ - 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ1.ne', Real.rpow_one]
      _ ≤ (T : ℝ) ^ (θ - 1) := Real.rpow_le_rpow (by positivity) hT hθ1.le
  have hT_inv_le : (T : ℝ) ^ (1 - θ) ≤ 1 / 4 := by
    have h1 : (T : ℝ) ^ (1 - θ) = ((T : ℝ) ^ (θ - 1))⁻¹ := by
      rw [← neg_sub θ 1, Real.rpow_neg hT_pos.le]
    rw [h1]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hT_rpow_ge4
    linarith
  let F : Submodule ℝ H := Submodule.span ℝ (Set.range z)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range z)
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : F.HasOrthogonalProjection := .ofCompleteSpace _
  let y : H := F.starProjection x
  have hy_norm : ‖y‖ ≤ 1 := by
    simpa [hx] using F.norm_starProjection_apply_le x
  have hy_mem : y ∈ F := F.starProjection_apply_mem x
  have hy_inner : ∀ j : Fin T, ⟪y, z j⟫ = ⟪x, z j⟫ := fun j ↦ by
    have hzj : z j ∈ F := Submodule.subset_span (Set.mem_range_self j)
    have hsub : ⟪x - y, z j⟫ = 0 := F.starProjection_inner_eq_zero x (z j) hzj
    rw [inner_sub_left, sub_eq_zero] at hsub
    exact hsub.symm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy_mem
  have hy_eq : y = ∑ j : Fin T, c j • z j := hc.symm
  let S2 : ℝ := ∑ j : Fin T, (c j) ^ 2
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (c j)
  have hL1_sq : (∑ j : Fin T, |c j|) ^ 2 ≤ (T : ℝ) * S2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T))) (f := fun j ↦ |c j|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
    exact h
  have hcross_le : ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, |c i * c j| ≤ (T : ℝ) * S2 := by
    calc
      ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, |c i * c j|
          = ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, |c i| * |c j| := by
            simp_rw [abs_mul]
      _ ≤ ∑ i : Fin T, ∑ j : Fin T, |c i| * |c j| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
              fun j _ _ ↦ by positivity
      _ = (∑ i : Fin T, |c i|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ ≤ (T : ℝ) * S2 := hL1_sq
  have hy_sq_lower : (1 - (T : ℝ) ^ (1 - θ)) * S2 ≤ ‖y‖ ^ 2 := by
    have hexp : ‖y‖ ^ 2 =
        S2 + ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, (c i * c j) * ⟪z i, z j⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hy_eq]
      rw [sum_inner]
      have h1 : ∀ i : Fin T,
          ⟪c i • z i, ∑ j : Fin T, c j • z j⟫ =
            (c i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (c i * c j) * ⟪z i, z j⟫ := by
        intro i
        rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
            real_inner_self_eq_norm_sq, hz_norm i, one_pow, mul_one, sq]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
          ring
      simp_rw [h1, Finset.sum_add_distrib]
      rfl
    have hdiag_abs :
        |∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, (c i * c j) * ⟪z i, z j⟫| ≤
          (T : ℝ) ^ (1 - θ) * S2 := by
      calc
        |∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, (c i * c j) * ⟪z i, z j⟫|
            ≤ ∑ i : Fin T, |∑ j ∈ Finset.univ.erase i, (c i * c j) * ⟪z i, z j⟫| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, |(c i * c j) * ⟪z i, z j⟫| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, |c i * c j| * (T : ℝ) ^ (-θ) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (hz_orth i j (Finset.ne_of_mem_erase hj).symm) (abs_nonneg _)
        _ = (T : ℝ) ^ (-θ) * ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, |c i * c j| := by
              simp_rw [← Finset.sum_mul]
              rw [mul_comm]
        _ ≤ (T : ℝ) ^ (-θ) * ((T : ℝ) * S2) :=
              mul_le_mul_of_nonneg_left hcross_le (Real.rpow_nonneg hT_pos.le _)
        _ = ((T : ℝ) ^ (-θ) * (T : ℝ) ^ (1 : ℝ)) * S2 := by
              rw [Real.rpow_one]; ring
        _ = (T : ℝ) ^ (1 - θ) * S2 := by
              rw [← Real.rpow_add hT_pos]
              ring_nf
    have hneg := neg_le_of_abs_le hdiag_abs
    linarith
  have hS2_le : S2 ≤ 2 := by
    have h34 : (1 / 2 : ℝ) * S2 ≤ (1 - (T : ℝ) ^ (1 - θ)) * S2 := by
      exact mul_le_mul_of_nonneg_right (by linarith) hS2_nonneg
    have hyn : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    linarith
  obtain ⟨j₀, -, hj₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin T)) (fun j ↦ |c j|) Finset.univ_nonempty
  have hcj0_sq : (T : ℝ) * (c j₀) ^ 2 ≤ S2 := by
    calc
      (T : ℝ) * (c j₀) ^ 2 = ∑ _j : Fin T, |c j₀| ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin T, |c j| ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 2
      _ = S2 := by simp [S2]
  have hcj0_le : |c j₀| ≤ Real.sqrt S2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : |c j₀| ^ 2 ≤ S2 / (T : ℝ) := by
      rw [sq_abs, le_div_iff₀ hT_pos, mul_comm]
      exact hcj0_sq
    have h2 : |c j₀| ≤ Real.sqrt (S2 / (T : ℝ)) := Real.le_sqrt_of_sq_le h1
    rw [Real.sqrt_div hS2_nonneg, div_eq_mul_inv, Real.sqrt_eq_rpow (T : ℝ),
      ← Real.rpow_neg hT_pos.le] at h2
    exact h2
  have hL1_le : ∑ j : Fin T, |c j| ≤ (T : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt S2 := by
    have h := Real.le_sqrt_of_sq_le hL1_sq
    rwa [Real.sqrt_mul hT_pos.le, Real.sqrt_eq_rpow] at h
  have htail_le :
      |∑ j ∈ Finset.univ.erase j₀, c j * ⟪z j, z j₀⟫| ≤
        (T : ℝ) ^ (-θ) * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt S2) := by
    calc
      |∑ j ∈ Finset.univ.erase j₀, c j * ⟪z j, z j₀⟫|
          ≤ ∑ j ∈ Finset.univ.erase j₀, |c j * ⟪z j, z j₀⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase j₀, |c j| * (T : ℝ) ^ (-θ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (hz_orth j j₀ (Finset.ne_of_mem_erase hj)) (abs_nonneg _)
      _ = (T : ℝ) ^ (-θ) * ∑ j ∈ Finset.univ.erase j₀, |c j| := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ (T : ℝ) ^ (-θ) * ∑ j : Fin T, |c j| := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hT_pos.le _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j₀ Finset.univ)
              fun _ _ _ ↦ abs_nonneg _
      _ ≤ (T : ℝ) ^ (-θ) * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt S2) :=
            mul_le_mul_of_nonneg_left hL1_le (Real.rpow_nonneg hT_pos.le _)
  have hpow_tail :
      (T : ℝ) ^ (-θ) * (T : ℝ) ^ (1 / 2 : ℝ) =
        (T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ (1 - θ) := by
    rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
    ring_nf
  have hinner_j0 :
      |⟪x, z j₀⟫| ≤ Real.sqrt S2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + (T : ℝ) ^ (1 - θ)) := by
    rw [← hy_inner j₀, hy_eq, sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hdiag : ⟪c j₀ • z j₀, z j₀⟫ = c j₀ := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        hz_norm j₀, one_pow, mul_one]
    have hrest :
        ∑ j ∈ Finset.univ.erase j₀, ⟪c j • z j, z j₀⟫ =
          ∑ j ∈ Finset.univ.erase j₀, c j * ⟪z j, z j₀⟫ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
    rw [hdiag, hrest]
    calc
      |c j₀ + ∑ j ∈ Finset.univ.erase j₀, c j * ⟪z j, z j₀⟫|
          ≤ |c j₀| + |∑ j ∈ Finset.univ.erase j₀, c j * ⟪z j, z j₀⟫| := abs_add_le _ _
      _ ≤ Real.sqrt S2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
            (T : ℝ) ^ (-θ) * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt S2) := add_le_add hcj0_le htail_le
      _ = Real.sqrt S2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + (T : ℝ) ^ (1 - θ)) := by
            have hswap : (T : ℝ) ^ (-θ) * ((T : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt S2) =
                Real.sqrt S2 * ((T : ℝ) ^ (-θ) * (T : ℝ) ^ (1 / 2 : ℝ)) := by ring
            rw [hswap, hpow_tail]
            ring
  have hsqrt_le : Real.sqrt S2 ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  refine ⟨j₀, hinner_j0.trans ?_⟩
  have h1T : 1 + (T : ℝ) ^ (1 - θ) ≤ 2 := by linarith
  have hrpow_nonneg : 0 ≤ (T : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT_pos.le _
  have hmul1 : Real.sqrt S2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hsqrt_le hrpow_nonneg
  calc
    Real.sqrt S2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + (T : ℝ) ^ (1 - θ))
        ≤ (2 * (T : ℝ) ^ (-(1 / 2 : ℝ))) * 2 :=
          mul_le_mul hmul1 h1T (by positivity) (by positivity)
    _ = 4 * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Spherical-cap reach bound** (`cor:ReachBound`): if `θ > 1`, `4 ^ (1 / (θ - 1)) ≤ T`,
`‖x‖ = 1`, and `z : Fin n → H` consists of unit vectors with `|⟪z i, z j⟫| ≤ T ^ (-θ)` for
`i ≠ j`, then strictly fewer than `T` indices `j : Fin n` satisfy
`4 * (T : ℝ) ^ (-(1 / 2 : ℝ)) < |⟪z j, x⟫|`. -/
theorem card_filter_abs_inner_gt_lt {θ : ℝ} (hθ : 1 < θ) {n T : ℕ}
    (hT : (4 : ℝ) ^ (1 / (θ - 1)) ≤ (T : ℝ)) {x : H} (hx : ‖x‖ = 1) {z : Fin n → H}
    (hz_norm : ∀ j : Fin n, ‖z j‖ = 1)
    (hz_orth : ∀ i j : Fin n, i ≠ j → |⟪z i, z j⟫| ≤ (T : ℝ) ^ (-θ)) :
    (Finset.univ.filter fun j : Fin n ↦ 4 * (T : ℝ) ^ (-(1 / 2 : ℝ)) < |⟪z j, x⟫|).card < T := by
  by_contra! hge
  let S : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ 4 * (T : ℝ) ^ (-(1 / 2 : ℝ)) < |⟪z j, x⟫|
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hge
  let e : S' ≃ Fin T := S'.equivFinOfCardEq hS'card
  let z' : Fin T → H := fun i ↦ z (e.symm i).1
  have hz'_norm : ∀ i : Fin T, ‖z' i‖ = 1 := fun i ↦ hz_norm _
  have hz'_orth : ∀ i j : Fin T, i ≠ j → |⟪z' i, z' j⟫| ≤ (T : ℝ) ^ (-θ) := by
    intro i j hij
    apply hz_orth
    intro heq
    apply hij
    apply e.symm.injective
    exact Subtype.ext heq
  obtain ⟨i₀, hi₀⟩ := exists_abs_inner_le_of_almostOrthogonal hθ hT hx hz'_norm hz'_orth
  have hmem : (e.symm i₀).1 ∈ S := hS'S (e.symm i₀).2
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [real_inner_comm] at hmem
  exact absurd hi₀ (not_le.mpr hmem)

end ReachBound

section RieszCoefficientBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Riesz dictionary correlation bound** (`lem:MbGoodEnough_Riesz`): if `D` is a `c`-Riesz
dictionary on `T`, `I ⊆ T` has `|I| ≤ M`, and a unit vector `x` lies in the span of `D '' I`,
then there exists `j ∈ I` (hence `j ∈ T`) with `Real.sqrt (c / M) ≤ |⟪x, D j⟫|`. -/
theorem exists_abs_inner_ge_sqrt_div_of_riesz {T : Set ℕ} {D : ℕ → H} {c : ℝ}
    (hD : IsRieszDictionary T D c) {M : ℕ} {I : Finset ℕ} (hIT : ∀ i ∈ I, i ∈ T)
    (hIM : I.card ≤ M) {x : H} (hx_span : x ∈ Submodule.span ℝ (D '' (I : Set ℕ)))
    (hx_norm : ‖x‖ = 1) :
    ∃ j ∈ I, Real.sqrt (c / (M : ℝ)) ≤ |⟪x, D j⟫| := by
  have hx_range : x ∈ Submodule.span ℝ (Set.range fun i : ↥I ↦ D i.1) := by
    have himg : D '' (I : Set ℕ) = Set.range fun i : ↥I ↦ D i.1 := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists, exists_prop]
    rwa [← himg]
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx_range
  let lam : ℕ → ℝ := fun i ↦ if hi : i ∈ I then f ⟨i, hi⟩ else 0
  have hx_sum : x = ∑ i ∈ I, lam i • D i := by
    rw [← hf, Finset.univ_eq_attach, ← Finset.sum_attach I fun i ↦ lam i • D i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lam, i.2]
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
    rw [hI_empty, Finset.sum_empty] at hx_sum
    have h0 : ‖x‖ = 0 := by rw [hx_sum, norm_zero]
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le hI_ne.card_pos hIM
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hc_pos : 0 < c := hD.1
  have hRiesz := (isRieszDictionary_iff_finset.mp hD).2.2 I lam hIT
  rw [← hx_sum, hx_norm, one_pow] at hRiesz
  have hL2_le : ∑ i ∈ I, (lam i) ^ 2 ≤ 1 / c := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact hRiesz
  have hL1_sq : (∑ i ∈ I, |lam i|) ^ 2 ≤ (M : ℝ) / c := by
    calc
      (∑ i ∈ I, |lam i|) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, |lam i| ^ 2 :=
            sq_sum_le_card_mul_sum_sq
      _ = (I.card : ℝ) * ∑ i ∈ I, (lam i) ^ 2 := by simp [sq_abs]
      _ ≤ (M : ℝ) * (1 / c) :=
            mul_le_mul (Nat.cast_le.mpr hIM) hL2_le
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hM_real_pos.le
      _ = (M : ℝ) / c := by ring
  have hL1_le : ∑ i ∈ I, |lam i| ≤ Real.sqrt ((M : ℝ) / c) := Real.le_sqrt_of_sq_le hL1_sq
  obtain ⟨j, hjI, hj_max⟩ := Finset.exists_max_image I (fun i ↦ |⟪x, D i⟫|) hI_ne
  refine ⟨j, hjI, ?_⟩
  have h1 : (1 : ℝ) ≤ |⟪x, D j⟫| * Real.sqrt ((M : ℝ) / c) := by
    calc
      (1 : ℝ) = |⟪x, x⟫| := by
            rw [real_inner_self_eq_norm_sq, hx_norm, one_pow, abs_one]
      _ = |∑ i ∈ I, lam i * ⟪x, D i⟫| := by
            conv_lhs => arg 1; arg 2; rw [hx_sum]
            rw [sum_inner]
            simp_rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm _ x]
      _ ≤ ∑ i ∈ I, |lam i * ⟪x, D i⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, |lam i| * |⟪x, D j⟫| := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hj_max i hi) (abs_nonneg _)
      _ = |⟪x, D j⟫| * ∑ i ∈ I, |lam i| := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ |⟪x, D j⟫| * Real.sqrt ((M : ℝ) / c) :=
            mul_le_mul_of_nonneg_left hL1_le (abs_nonneg _)
  have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) / c) := Real.sqrt_pos.mpr (div_pos hM_real_pos hc_pos)
  have hdiv_le : (Real.sqrt ((M : ℝ) / c))⁻¹ ≤ |⟪x, D j⟫| := by
    rw [inv_le_iff_one_le_mul₀' hsqrt_pos]
    linarith
  have hsqrt_inv : Real.sqrt (c / (M : ℝ)) = (Real.sqrt ((M : ℝ) / c))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rwa [hsqrt_inv]

end RieszCoefficientBound

section OrthogonalSubspaceBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Orthogonal family vs. low-dimensional subspace bound** (`lem:aux1`): if `(f j)_{j : Fin k}`
is an orthogonal family of vectors of norm `δ` and `S` is a finite-dimensional subspace with
`finrank ℝ S ≤ d < k`, then at least one `f j` has distance at least `δ * (1 - √(d / k))`
from `S`. -/
theorem exists_infDist_ge_of_orthogonal {δ : ℝ} {d k : ℕ} (hdk : d < k)
    {f : Fin k → H} (hf_orth : ∀ i j : Fin k, i ≠ j → ⟪f i, f j⟫ = 0)
    (hf_norm : ∀ j : Fin k, ‖f j‖ = δ) (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (hS_dim : Module.finrank ℝ S ≤ d) :
    ∃ j : Fin k, δ * (1 - Real.sqrt ((d : ℝ) / (k : ℝ))) ≤ Metric.infDist (f j) (S : Set H) := by
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le d) hdk
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  have hδ_nonneg : 0 ≤ δ := by
    rw [← hf_norm ⟨0, hk_pos⟩]
    exact norm_nonneg _
  rcases eq_or_lt_of_le hδ_nonneg with rfl | hδ_pos
  · refine ⟨⟨0, hk_pos⟩, ?_⟩
    simpa using Metric.infDist_nonneg
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have : S.HasOrthogonalProjection := .ofCompleteSpace _
  let b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  let u : Fin k → H := fun j ↦ δ⁻¹ • f j
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hδ_pos), hf_norm i, inv_mul_cancel₀ hδ_pos.ne', one_pow]
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        hf_orth i j hij, mul_zero, mul_zero]
  have hbessel : ∀ i : Fin (Module.finrank ℝ S),
      ∑ j : Fin k, ⟪(b i : H), f j⟫ ^ 2 ≤ δ ^ 2 := fun i ↦ by
    have h1 := hu_orth.sum_inner_products_le (s := Finset.univ) (b i : H)
    have hbi_norm : ‖(b i : H)‖ = 1 := b.orthonormal.1 i
    rw [hbi_norm, one_pow] at h1
    have hterm : ∀ j : Fin k, ‖⟪u j, (b i : H)⟫‖ ^ 2 = (δ⁻¹) ^ 2 * ⟪(b i : H), f j⟫ ^ 2 :=
      fun j ↦ by
        rw [Real.norm_eq_abs, sq_abs, inner_smul_left, starRingEnd_apply, star_trivial,
          mul_pow, real_inner_comm]
    simp_rw [hterm, ← Finset.mul_sum] at h1
    have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hmul := mul_le_mul_of_nonneg_left h1 hδsq_pos.le
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ_pos.ne', one_pow, one_mul, mul_one] at hmul
  let p : Fin k → H := fun j ↦ S.starProjection (f j)
  have hp_sq : ∀ j : Fin k, ‖p j‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ S), ⟪(b i : H), f j⟫ ^ 2 :=
    fun j ↦ by
      have hnorm : ‖p j‖ = ‖S.orthogonalProjectionOnto (f j)‖ := rfl
      rw [hnorm, ← b.sum_sq_inner_right (S.orthogonalProjectionOnto (f j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (b i : H) = ((b i : S) : H) from rfl,
        S.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (f j)]
  have hsum_p_le : ∑ j : Fin k, ‖p j‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    calc
      ∑ j : Fin k, ‖p j‖ ^ 2
          = ∑ j : Fin k, ∑ i : Fin (Module.finrank ℝ S), ⟪(b i : H), f j⟫ ^ 2 := by
            simp_rw [hp_sq]
      _ = ∑ i : Fin (Module.finrank ℝ S), ∑ j : Fin k, ⟪(b i : H), f j⟫ ^ 2 :=
            Finset.sum_comm
      _ ≤ ∑ _i : Fin (Module.finrank ℝ S), δ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hbessel i
      _ = (Module.finrank ℝ S : ℝ) * δ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_dim) (sq_nonneg δ)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
    (fun j ↦ ‖p j‖ ^ 2) Finset.univ_nonempty
  have hpj0_sq : (k : ℝ) * ‖p j₀‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    calc
      (k : ℝ) * ‖p j₀‖ ^ 2 = ∑ _j : Fin k, ‖p j₀‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin k, ‖p j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
      _ ≤ (d : ℝ) * δ ^ 2 := hsum_p_le
  have hpj0_le : ‖p j₀‖ ≤ δ * Real.sqrt ((d : ℝ) / (k : ℝ)) := by
    have h1 : ‖p j₀‖ ^ 2 ≤ δ ^ 2 * ((d : ℝ) / (k : ℝ)) := by
      rw [← mul_div_assoc, mul_comm (δ ^ 2), le_div_iff₀ hk_real_pos, mul_comm]
      exact hpj0_sq
    have h2 := Real.le_sqrt_of_sq_le h1
    rwa [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le] at h2
  refine ⟨j₀, ?_⟩
  rw [← S.dist_starProjection_eq_infDist (f j₀), dist_eq_norm]
  have htri : ‖f j₀‖ - ‖p j₀‖ ≤ ‖f j₀ - p j₀‖ := by
    have h := norm_le_norm_sub_add (f j₀) (p j₀)
    linarith
  have hbound : δ * (1 - Real.sqrt ((d : ℝ) / (k : ℝ))) ≤ δ - ‖p j₀‖ := by linarith
  exact hbound.trans (by linarith [hf_norm j₀])

end OrthogonalSubspaceBound

end Papers.arxiv_2606_08727
