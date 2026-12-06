module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. L. O'Neil, F. M. Tangerman, J. J. P.
   Veerman, "Complete Expanding Interval Maps are Mixing", arXiv:2610.36292v1,
   https://arxiv.org/abs/2610.36292v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36292.CEIM

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Rényi–Adler Distortion Bounds and Ruelle–Perron–Frobenius Operator

This module establishes the uniform Rényi–Adler distortion estimates across all levels `n` of a
fundamental partition (`eq:distortion1` and `eq:distortion2`), constructs the `n`-th level and
first-level Ruelle–Perron–Frobenius transfer operators together with their cocycle and iterate
identities, proves uniform Lipschitz equicontinuity of transfer iterates of `1`, and proves the
1D Jacobian change-of-variables duality formula on measurable subsets of `[0, 1]`, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2610_36292.FundamentalPartition.distortionConst`: uniform Rényi–Adler distortion
  constant `D > 1` across all levels.
* `Papers.arxiv_2610_36292.FundamentalPartition.abs_deriv_deriv_div_le`: bounded nonlinearity of
  iterates `(extendIcc T)^[n]` on `n`-th level open fundamental intervals.
* `Papers.arxiv_2610_36292.FundamentalPartition.inv_distortionConst_le_abs_deriv_mul_length`,
  `Papers.arxiv_2610_36292.FundamentalPartition.abs_deriv_mul_length_le_distortionConst`:
  two-sided Jacobian-times-length bounds on `n`-th level fundamental intervals.
* `Papers.arxiv_2610_36292.FundamentalPartition.nthInvJac`,
  `Papers.arxiv_2610_36292.FundamentalPartition.branchJacobian`: inverse-Jacobian branch weights
  along `n`-th level inverse branches.
* `Papers.arxiv_2610_36292.FundamentalPartition.nthTransferOp`,
  `Papers.arxiv_2610_36292.FundamentalPartition.transferOp`: Ruelle–Perron–Frobenius transfer
  operators.
* `Papers.arxiv_2610_36292.FundamentalPartition.setIntegral_nthTransferOp`,
  `Papers.arxiv_2610_36292.FundamentalPartition.setIntegral_iterate_transferOp`:
  change-of-variables duality identity `∫_E L^n f = ∫_{T^{-n}(E)} f`.

## Source correspondence

* `eq:distortion1` and `eq:distortion2` (`Mixing.tex`, lines 79–91): `distortionConst`,
  `abs_deriv_deriv_div_le`, `inv_distortionConst_le_abs_deriv_mul_length`,
  `abs_deriv_mul_length_le_distortionConst`, `abs_log_deriv_div_le`.
* Ruelle–Perron–Frobenius operator (`Mixing.tex`, lines 191–196): `nthInvJac`, `branchJacobian`,
  `nthTransferOp`, `transferOp`, `iterate_transferOp_eq_nthTransferOp`,
  `setIntegral_nthTransferOp`, `setIntegral_iterate_transferOp`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_36292

namespace FundamentalPartition

variable {T : unitInterval → unitInterval} {ι : Type*} (P : FundamentalPartition T ι)

/-! ### Rényi–Adler distortion bounds (`eq:distortion1` and `eq:distortion2`) -/

/-- Auxiliary diagonal log-derivative bound `M / (C' * (1 - Δ⁻¹))` for `P`. -/
@[nolint defsWithUnderscore]
noncomputable def diagDistortionConst : ℝ :=
  P.nonlinBound / (P.expConst * (1 - P.expRate⁻¹))

/-- Positivity of `P.diagDistortionConst`. -/
theorem diagDistortionConst_pos : 0 < P.diagDistortionConst := by
  have h1 : 0 < 1 - P.expRate⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ P.one_lt_expRate)
  exact div_pos P.nonlinBound_pos (mul_pos P.expConst_pos h1)

/-- Uniform Rényi–Adler distortion constant `D > 1` governing bounded nonlinearity of iterates,
Jacobian-times-length bounds, and log-Jacobian Lipschitz continuity across all levels `n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def distortionConst : ℝ :=
  max (Real.exp P.diagDistortionConst)
    (P.diagDistortionConst * Real.exp P.diagDistortionConst) + 1

/-- Strict inequality `1 < P.distortionConst`. -/
theorem one_lt_distortionConst : 1 < P.distortionConst := by
  unfold distortionConst
  linarith [Real.exp_pos P.diagDistortionConst,
    le_max_left (Real.exp P.diagDistortionConst)
      (P.diagDistortionConst * Real.exp P.diagDistortionConst)]

/-- Positivity `0 < P.distortionConst`. -/
theorem distortionConst_pos : 0 < P.distortionConst :=
  zero_lt_one.trans P.one_lt_distortionConst

private theorem exp_diagDistortionConst_le :
    Real.exp P.diagDistortionConst ≤ P.distortionConst := by
  unfold distortionConst
  linarith [le_max_left (Real.exp P.diagDistortionConst)
    (P.diagDistortionConst * Real.exp P.diagDistortionConst)]

private theorem diagDistortionConst_mul_exp_le :
    P.diagDistortionConst * Real.exp P.diagDistortionConst ≤ P.distortionConst := by
  unfold distortionConst
  linarith [le_max_right (Real.exp P.diagDistortionConst)
    (P.diagDistortionConst * Real.exp P.diagDistortionConst)]

private theorem diagDistortionConst_le :
    P.diagDistortionConst ≤ P.distortionConst :=
  (le_mul_of_one_le_right P.diagDistortionConst_pos.le
    (Real.one_le_exp P.diagDistortionConst_pos.le)).trans P.diagDistortionConst_mul_exp_le

/-- On `P.nthOpenInterval n w`, `derivWithin (P.nthBranchMap n w) (P.nthInterval n w)` agrees with
`deriv ((extendIcc T)^[n])`. -/
theorem derivWithin_nthBranchMap_eq_deriv_iterate (n : ℕ) (w : Fin n → ι) {x : ℝ}
    (hx : x ∈ P.nthOpenInterval n w) :
    derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x =
      deriv ((extendIcc T)^[n]) x := by
  have hnhds : P.nthOpenInterval n w ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hnhds_cl : P.nthInterval n w ∈ 𝓝 x :=
    Filter.mem_of_superset hnhds Ioo_subset_Icc_self
  rw [derivWithin_of_mem_nhds hnhds_cl]
  exact Filter.EventuallyEq.deriv_eq
    ((P.eqOn_iterate_extendIcc_nthBranchMap n w).eventuallyEq_of_mem hnhds).symm

/-- On `P.nthInterval n w`, `|derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x|` is bounded
below by `expConst * expRate ^ n > 0`. -/
theorem expConst_mul_pow_le_abs_derivWithin_nthBranchMap (n : ℕ) (w : Fin n → ι) {x : ℝ}
    (hx : x ∈ P.nthInterval n w) :
    P.expConst * P.expRate ^ n ≤
      |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x| := by
  have hopen : ∀ z ∈ Set.Ioo (P.nthLeft n w) (P.nthRight n w),
      P.expConst * P.expRate ^ n ≤
        |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) z| := by
    intro z hz
    rw [P.derivWithin_nthBranchMap_eq_deriv_iterate n w hz]
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := P.nthOpenInterval_subset_unitInterval n w hz
    exact P.expConst_mul_pow_le_abs_deriv n w ⟨z, hz01⟩
      ((P.mem_nthOpenInterval_iff_and n w ⟨z, hz01⟩).mp hz).1
  have hclos : closure (Set.Ioo (P.nthLeft n w) (P.nthRight n w)) = P.nthInterval n w :=
    closure_Ioo (P.nthLeft_lt_nthRight n w).ne
  have hcont : ContinuousOn
      (fun z ↦ |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) z|) (P.nthInterval n w) :=
    continuous_abs.comp_continuousOn (P.continuousOn_derivWithin_nthBranchMap n w)
  have : (𝓝[Set.Ioo (P.nthLeft n w) (P.nthRight n w)] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hclos.symm ▸ hx)
  exact ge_of_tendsto ((hcont x hx).mono Ioo_subset_Icc_self)
    (eventually_nhdsWithin_of_forall hopen)

/-- Nonvanishing of `derivWithin (P.nthBranchMap n w) (P.nthInterval n w)` on
`P.nthInterval n w`. -/
theorem derivWithin_nthBranchMap_ne_zero (n : ℕ) (w : Fin n → ι) {x : ℝ}
    (hx : x ∈ P.nthInterval n w) :
    derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x ≠ 0 :=
  abs_pos.mp ((mul_pos P.expConst_pos (pow_pos P.expRate_pos n)).trans_le
    (P.expConst_mul_pow_le_abs_derivWithin_nthBranchMap n w hx))

private theorem exists_interior_derivWithin_mul_length_eq_one (n : ℕ) (w : Fin n → ι) :
    ∃ c ∈ P.nthOpenInterval n w,
      |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) c| *
        (P.nthRight n w - P.nthLeft n w) = 1 := by
  have hlt : P.nthLeft n w < P.nthRight n w := P.nthLeft_lt_nthRight n w
  have hlen_pos : 0 < P.nthRight n w - P.nthLeft n w := sub_pos.mpr hlt
  have h_end_diff :
      |P.nthBranchMap n w (P.nthRight n w) - P.nthBranchMap n w (P.nthLeft n w)| = 1 := by
    rcases le_total (P.nthInvBranch n w 0 : ℝ) (P.nthInvBranch n w 1 : ℝ) with hle | hle
    · rw [P.nthLeft_def, min_eq_left hle, P.nthRight_def, max_eq_right hle,
        P.nthBranchMap_nthInvBranch, P.nthBranchMap_nthInvBranch]
      norm_num
    · rw [P.nthLeft_def, min_eq_right hle, P.nthRight_def, max_eq_left hle,
        P.nthBranchMap_nthInvBranch, P.nthBranchMap_nthInvBranch]
      norm_num
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (P.nthBranchMap n w) hlt
    (P.contDiffOn_nthBranchMap n w).continuousOn
    ((P.differentiableOn_nthBranchMap n w).mono Ioo_subset_Icc_self)
  refine ⟨c, hc, ?_⟩
  have hnhds : P.nthInterval n w ∈ 𝓝 c :=
    Filter.mem_of_superset (Ioo_mem_nhds hc.1 hc.2) Ioo_subset_Icc_self
  rw [derivWithin_of_mem_nhds hnhds, hslope, abs_div, abs_of_pos hlen_pos,
    div_mul_cancel₀ _ hlen_pos.ne', h_end_diff]

/-- Exponential contraction of the lengths of `n`-th level fundamental intervals:
`nthRight n w - nthLeft n w ≤ (expConst * expRate ^ n)⁻¹`. -/
theorem nthInterval_length_le (n : ℕ) (w : Fin n → ι) :
    P.nthRight n w - P.nthLeft n w ≤ (P.expConst * P.expRate ^ n)⁻¹ := by
  obtain ⟨c, hc, hc_prod⟩ := P.exists_interior_derivWithin_mul_length_eq_one n w
  have hc_bound := P.expConst_mul_pow_le_abs_derivWithin_nthBranchMap n w (Ioo_subset_Icc_self hc)
  have hpos : 0 < P.expConst * P.expRate ^ n :=
    mul_pos P.expConst_pos (pow_pos P.expRate_pos n)
  have hlen_pos : 0 < P.nthRight n w - P.nthLeft n w := sub_pos.mpr (P.nthLeft_lt_nthRight n w)
  rw [le_inv_comm₀ hlen_pos hpos, inv_eq_one_div, le_div_iff₀ hlen_pos]
  exact (mul_le_mul_of_nonneg_right hc_bound hlen_pos.le).trans_eq hc_prod

/-- Exponential contraction of `n`-th level fundamental intervals for `0 < n` with the raw
expansion prefactor `P.expanding.choose`. -/
theorem nthInterval_length_le_of_pos {n : ℕ} (hn : 0 < n) (w : Fin n → ι) :
    P.nthRight n w - P.nthLeft n w ≤ (P.expanding.choose * P.expRate ^ n)⁻¹ := by
  obtain ⟨c, hc, hc_prod⟩ := P.exists_interior_derivWithin_mul_length_eq_one n w
  have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := P.nthOpenInterval_subset_unitInterval n w hc
  have h_orb := (P.mem_nthOpenInterval_iff hn w ⟨c, hc01⟩).mp hc
  have hc_bound : P.expanding.choose * P.expRate ^ n ≤
      |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) c| := by
    rw [P.derivWithin_nthBranchMap_eq_deriv_iterate n w hc]
    exact P.expanding_choose_mul_pow_le_abs_deriv hn w ⟨c, hc01⟩ h_orb
  have hpos : 0 < P.expanding.choose * P.expRate ^ n :=
    mul_pos P.expanding.choose_spec.1 (pow_pos P.expRate_pos n)
  have hlen_pos : 0 < P.nthRight n w - P.nthLeft n w := sub_pos.mpr (P.nthLeft_lt_nthRight n w)
  rw [le_inv_comm₀ hlen_pos hpos, inv_eq_one_div, le_div_iff₀ hlen_pos]
  exact (mul_le_mul_of_nonneg_right hc_bound hlen_pos.le).trans_eq hc_prod

/-- Uniform contraction of `P.nthInvBranch n w`:
`|nthInvBranch n w y - nthInvBranch n w y'| ≤ (expConst * expRate ^ n)⁻¹ * |y - y'|`. -/
theorem abs_nthInvBranch_sub_le (n : ℕ) (w : Fin n → ι) (y y' : unitInterval) :
    |(P.nthInvBranch n w y : ℝ) - (P.nthInvBranch n w y' : ℝ)| ≤
      (P.expConst * P.expRate ^ n)⁻¹ * |(y : ℝ) - (y' : ℝ)| := by
  set x := (P.nthInvBranch n w y : ℝ)
  set x' := (P.nthInvBranch n w y' : ℝ)
  have hx : x ∈ P.nthInterval n w := P.nthInvBranch_mem_nthInterval n w y
  have hx' : x' ∈ P.nthInterval n w := P.nthInvBranch_mem_nthInterval n w y'
  have hpos : 0 < P.expConst * P.expRate ^ n :=
    mul_pos P.expConst_pos (pow_pos P.expRate_pos n)
  rcases eq_or_ne x x' with hxx' | hxx'
  · rw [hxx', sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (abs_nonneg _)
  · wlog hlt : x < x' generalizing y y' x x'
    · have hlt' : x' < x := lt_of_le_of_ne (not_lt.mp hlt) hxx'.symm
      simpa [abs_sub_comm] using this y' y hx' hx hxx'.symm hlt'
    have hsub : Set.Icc x x' ⊆ P.nthInterval n w := Icc_subset_Icc hx.1 hx'.2
    have hsub_open : Set.Ioo x x' ⊆ P.nthOpenInterval n w := Ioo_subset_Ioo hx.1 hx'.2
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (P.nthBranchMap n w) hlt
      ((P.contDiffOn_nthBranchMap n w).continuousOn.mono hsub)
      ((P.differentiableOn_nthBranchMap n w).mono (hsub_open.trans Ioo_subset_Icc_self))
    have hc_open : c ∈ P.nthOpenInterval n w := hsub_open hc
    have hnhds : P.nthInterval n w ∈ 𝓝 c :=
      Filter.mem_of_superset (Ioo_mem_nhds hc_open.1 hc_open.2) Ioo_subset_Icc_self
    have hc_bound : P.expConst * P.expRate ^ n ≤ |deriv (P.nthBranchMap n w) c| := by
      rw [← derivWithin_of_mem_nhds hnhds]
      exact P.expConst_mul_pow_le_abs_derivWithin_nthBranchMap n w (Ioo_subset_Icc_self hc_open)
    have hslope : |deriv (P.nthBranchMap n w) c| * |x' - x| = |(y' : ℝ) - (y : ℝ)| := by
      rw [hderiv, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hlt.ne')),
        show P.nthBranchMap n w x' = (y' : ℝ) from P.nthBranchMap_nthInvBranch n w y',
        show P.nthBranchMap n w x = (y : ℝ) from P.nthBranchMap_nthInvBranch n w y]
    rw [abs_sub_comm x x', le_inv_mul_iff₀ hpos]
    calc
      P.expConst * P.expRate ^ n * |x' - x| ≤ |deriv (P.nthBranchMap n w) c| * |x' - x| :=
        mul_le_mul_of_nonneg_right hc_bound (abs_nonneg _)
      _ = |(y' : ℝ) - (y : ℝ)| := hslope
      _ = |(y : ℝ) - (y' : ℝ)| := abs_sub_comm _ _

private theorem iterate_succ_nonlinearity_eq (n : ℕ) (w : Fin (n + 1) → ι) {z u : ℝ}
    (hz : z ∈ P.nthOpenInterval (n + 1) w) (hu : u ∈ P.nthOpenInterval (n + 1) w) :
    deriv (deriv ((extendIcc T)^[n + 1])) z /
        (deriv ((extendIcc T)^[n + 1]) z * deriv ((extendIcc T)^[n + 1]) u) =
      (deriv (deriv ((extendIcc T)^[n])) (extendIcc T z) /
          (deriv ((extendIcc T)^[n]) (extendIcc T z) *
            deriv ((extendIcc T)^[n]) (extendIcc T u))) *
        (deriv (extendIcc T) z / deriv (extendIcc T) u) +
      (deriv (deriv (extendIcc T)) z /
          (deriv (extendIcc T) z * deriv (extendIcc T) u)) /
        deriv ((extendIcc T)^[n]) (extendIcc T u) := by
  have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := P.nthOpenInterval_subset_unitInterval (n + 1) w hz
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := P.nthOpenInterval_subset_unitInterval (n + 1) w hu
  obtain ⟨hz_orb, hz_end⟩ := (P.mem_nthOpenInterval_iff_and (n + 1) w ⟨z, hz01⟩).mp hz
  obtain ⟨hu_orb, hu_end⟩ := (P.mem_nthOpenInterval_iff_and (n + 1) w ⟨u, hu01⟩).mp hu
  have hz0 : z ∈ Set.Ioo (P.leftEnd (w 0)) (P.rightEnd (w 0)) := by simpa using hz_orb 0
  have hu0 : u ∈ Set.Ioo (P.leftEnd (w 0)) (P.rightEnd (w 0)) := by simpa using hu_orb 0
  have hTz_open : extendIcc T z ∈ P.nthOpenInterval n (Fin.tail w) := by
    rw [extendIcc_of_mem T hz01]
    refine (P.mem_nthOpenInterval_iff_and n (Fin.tail w) (T ⟨z, hz01⟩)).mpr ⟨?_, ?_⟩
    · intro j; simpa [Function.iterate_succ_apply, Fin.tail] using hz_orb j.succ
    · simpa [Function.iterate_succ_apply] using hz_end
  have hTu_open : extendIcc T u ∈ P.nthOpenInterval n (Fin.tail w) := by
    rw [extendIcc_of_mem T hu01]
    refine (P.mem_nthOpenInterval_iff_and n (Fin.tail w) (T ⟨u, hu01⟩)).mpr ⟨?_, ?_⟩
    · intro j; simpa [Function.iterate_succ_apply, Fin.tail] using hu_orb j.succ
    · simpa [Function.iterate_succ_apply] using hu_end
  set f := P.branchMap (w 0)
  set g := P.nthBranchMap n (Fin.tail w)
  have hf_eq : extendIcc T =ᶠ[𝓝 z] f :=
    (P.eqOn_extendIcc_branchMap (w 0)).eventuallyEq_of_mem (Ioo_mem_nhds hz0.1 hz0.2)
  have hf_eq_u : extendIcc T =ᶠ[𝓝 u] f :=
    (P.eqOn_extendIcc_branchMap (w 0)).eventuallyEq_of_mem (Ioo_mem_nhds hu0.1 hu0.2)
  have hg_eq_Tz : (extendIcc T)^[n] =ᶠ[𝓝 (extendIcc T z)] g :=
    (P.eqOn_iterate_extendIcc_nthBranchMap n (Fin.tail w)).eventuallyEq_of_mem
      (Ioo_mem_nhds hTz_open.1 hTz_open.2)
  have hg_eq_Tu : (extendIcc T)^[n] =ᶠ[𝓝 (extendIcc T u)] g :=
    (P.eqOn_iterate_extendIcc_nthBranchMap n (Fin.tail w)).eventuallyEq_of_mem
      (Ioo_mem_nhds hTu_open.1 hTu_open.2)
  have hcomp_eq_z : (extendIcc T)^[n + 1] =ᶠ[𝓝 z] g ∘ f :=
    (P.eqOn_iterate_extendIcc_nthBranchMap (n + 1) w).eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2)
  have hcomp_eq_u : (extendIcc T)^[n + 1] =ᶠ[𝓝 u] g ∘ f :=
    (P.eqOn_iterate_extendIcc_nthBranchMap (n + 1) w).eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2)
  have hf_c2 : ContDiffAt ℝ 2 f z :=
    (P.contDiffOn_branchMap (w 0)).contDiffAt
      (Filter.mem_of_superset (Ioo_mem_nhds hz0.1 hz0.2) Ioo_subset_Icc_self)
  have hf_c2_u : ContDiffAt ℝ 2 f u :=
    (P.contDiffOn_branchMap (w 0)).contDiffAt
      (Filter.mem_of_superset (Ioo_mem_nhds hu0.1 hu0.2) Ioo_subset_Icc_self)
  have hfz_eq : f z = extendIcc T z := (P.eqOn_extendIcc_branchMap (w 0) hz0).symm
  have hfu_eq : f u = extendIcc T u := (P.eqOn_extendIcc_branchMap (w 0) hu0).symm
  have hg_c2 : ContDiffAt ℝ 2 g (f z) := by
    rw [hfz_eq]
    exact (P.contDiffOn_nthBranchMap n (Fin.tail w)).contDiffAt
      (Filter.mem_of_superset (Ioo_mem_nhds hTz_open.1 hTz_open.2) Ioo_subset_Icc_self)
  have hg_c2_u : ContDiffAt ℝ 2 g (f u) := by
    rw [hfu_eq]
    exact (P.contDiffOn_nthBranchMap n (Fin.tail w)).contDiffAt
      (Filter.mem_of_superset (Ioo_mem_nhds hTu_open.1 hTu_open.2) Ioo_subset_Icc_self)
  have hd1_z : deriv ((extendIcc T)^[n + 1]) z = deriv g (f z) * deriv f z := by
    rw [hcomp_eq_z.deriv_eq]
    exact deriv_comp z (hg_c2.differentiableAt two_ne_zero) (hf_c2.differentiableAt two_ne_zero)
  have hd1_u : deriv ((extendIcc T)^[n + 1]) u = deriv g (f u) * deriv f u := by
    rw [hcomp_eq_u.deriv_eq]
    exact deriv_comp u (hg_c2_u.differentiableAt two_ne_zero) (hf_c2_u.differentiableAt two_ne_zero)
  have hd1_nhds : deriv ((extendIcc T)^[n + 1]) =ᶠ[𝓝 z] fun x ↦ deriv g (f x) * deriv f x := by
    refine hcomp_eq_z.deriv.trans ?_
    have hf_open : Set.Ioo (P.leftEnd (w 0)) (P.rightEnd (w 0)) ∈ 𝓝 z :=
      Ioo_mem_nhds hz0.1 hz0.2
    have hg_open_pre : f ⁻¹' (P.nthOpenInterval n (Fin.tail w)) ∈ 𝓝 z :=
      hf_c2.continuousAt.preimage_mem_nhds (hfz_eq ▸ Ioo_mem_nhds hTz_open.1 hTz_open.2)
    filter_upwards [hf_open, hg_open_pre] with x hx_f hx_g
    have hfx_c2 : ContDiffAt ℝ 2 f x :=
      (P.contDiffOn_branchMap (w 0)).contDiffAt
        (Filter.mem_of_superset (Ioo_mem_nhds hx_f.1 hx_f.2) Ioo_subset_Icc_self)
    have hgx_c2 : ContDiffAt ℝ 2 g (f x) :=
      (P.contDiffOn_nthBranchMap n (Fin.tail w)).contDiffAt
        (Filter.mem_of_superset (Ioo_mem_nhds hx_g.1 hx_g.2) Ioo_subset_Icc_self)
    exact deriv_comp x (hgx_c2.differentiableAt two_ne_zero) (hfx_c2.differentiableAt two_ne_zero)
  have hdf' : DifferentiableAt ℝ (deriv f) z :=
    (hf_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg' : DifferentiableAt ℝ (deriv g) (f z) :=
    (hg_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd2_z : deriv (deriv ((extendIcc T)^[n + 1])) z =
      (deriv (deriv g) (f z) * deriv f z) * deriv f z + deriv g (f z) * deriv (deriv f) z := by
    rw [hd1_nhds.deriv_eq]
    have hcomp_dg : HasDerivAt (fun x ↦ deriv g (f x)) (deriv (deriv g) (f z) * deriv f z) z :=
      hdg'.hasDerivAt.comp z (hf_c2.differentiableAt two_ne_zero).hasDerivAt
    exact (hcomp_dg.mul hdf'.hasDerivAt).deriv
  have hdf_z : deriv f z = deriv (extendIcc T) z := hf_eq.symm.deriv_eq
  have hdf_u : deriv f u = deriv (extendIcc T) u := hf_eq_u.symm.deriv_eq
  have hddf_z : deriv (deriv f) z = deriv (deriv (extendIcc T)) z := hf_eq.symm.deriv.deriv_eq
  have hdg_z : deriv g (f z) = deriv ((extendIcc T)^[n]) (extendIcc T z) := by
    rw [hfz_eq]; exact hg_eq_Tz.symm.deriv_eq
  have hdg_u : deriv g (f u) = deriv ((extendIcc T)^[n]) (extendIcc T u) := by
    rw [hfu_eq]; exact hg_eq_Tu.symm.deriv_eq
  have hddg_z : deriv (deriv g) (f z) = deriv (deriv ((extendIcc T)^[n])) (extendIcc T z) := by
    rw [hfz_eq]; exact hg_eq_Tz.symm.deriv.deriv_eq
  have hdf_z_ne : deriv (extendIcc T) z ≠ 0 := by
    rw [← P.derivWithin_branchMap_eq_deriv_extendIcc (w 0) hz0]
    exact P.derivWithin_branchMap_ne_zero (w 0) (Ioo_subset_Icc_self hz0)
  have hdf_u_ne : deriv (extendIcc T) u ≠ 0 := by
    rw [← P.derivWithin_branchMap_eq_deriv_extendIcc (w 0) hu0]
    exact P.derivWithin_branchMap_ne_zero (w 0) (Ioo_subset_Icc_self hu0)
  have hdg_z_ne : deriv ((extendIcc T)^[n]) (extendIcc T z) ≠ 0 := by
    rw [← P.derivWithin_nthBranchMap_eq_deriv_iterate n (Fin.tail w) hTz_open]
    exact P.derivWithin_nthBranchMap_ne_zero n (Fin.tail w) (Ioo_subset_Icc_self hTz_open)
  have hdg_u_ne : deriv ((extendIcc T)^[n]) (extendIcc T u) ≠ 0 := by
    rw [← P.derivWithin_nthBranchMap_eq_deriv_iterate n (Fin.tail w) hTu_open]
    exact P.derivWithin_nthBranchMap_ne_zero n (Fin.tail w) (Ioo_subset_Icc_self hTu_open)
  rw [hd2_z, hd1_z, hd1_u, hdf_z, hdf_u, hddf_z, hdg_z, hdg_u, hddg_z]
  field_simp

private theorem abs_deriv_deriv_div_sq_le_geom (n : ℕ) (w : Fin n → ι) {z : ℝ}
    (hz : z ∈ P.nthOpenInterval n w) :
    |deriv (deriv ((extendIcc T)^[n])) z / (deriv ((extendIcc T)^[n]) z) ^ 2| ≤
      (P.nonlinBound / P.expConst) * ∑ k ∈ Finset.range n, (P.expRate⁻¹) ^ k := by
  induction n generalizing z with
  | zero =>
    have hid : (extendIcc T)^[0] = id := rfl
    simp [hid]
  | succ m ih =>
    have h_id := P.iterate_succ_nonlinearity_eq m w hz hz
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := P.nthOpenInterval_subset_unitInterval (m + 1) w hz
    obtain ⟨hz_orb, hz_end⟩ := (P.mem_nthOpenInterval_iff_and (m + 1) w ⟨z, hz01⟩).mp hz
    have hz0 : z ∈ Set.Ioo (P.leftEnd (w 0)) (P.rightEnd (w 0)) := by simpa using hz_orb 0
    have hTz_open : extendIcc T z ∈ P.nthOpenInterval m (Fin.tail w) := by
      rw [extendIcc_of_mem T hz01]
      refine (P.mem_nthOpenInterval_iff_and m (Fin.tail w) (T ⟨z, hz01⟩)).mpr ⟨?_, ?_⟩
      · intro j; simpa [Function.iterate_succ_apply, Fin.tail] using hz_orb j.succ
      · simpa [Function.iterate_succ_apply] using hz_end
    have hdf_z_ne : deriv (extendIcc T) z ≠ 0 := by
      rw [← P.derivWithin_branchMap_eq_deriv_extendIcc (w 0) hz0]
      exact P.derivWithin_branchMap_ne_zero (w 0) (Ioo_subset_Icc_self hz0)
    rw [← sq, ← sq, div_self hdf_z_ne, mul_one] at h_id
    rw [h_id]
    have h_ih := ih (Fin.tail w) hTz_open
    have h_nonlin : |deriv (deriv (extendIcc T)) z / (deriv (extendIcc T) z) ^ 2| ≤
        P.nonlinBound := by
      rw [sq]
      exact P.abs_deriv_deriv_div_le_nonlinBound (w 0) hz0 hz0
    have h_exp : P.expConst * P.expRate ^ m ≤
        |deriv ((extendIcc T)^[m]) (extendIcc T z)| := by
      rw [← P.derivWithin_nthBranchMap_eq_deriv_iterate m (Fin.tail w) hTz_open]
      exact P.expConst_mul_pow_le_abs_derivWithin_nthBranchMap m (Fin.tail w)
        (Ioo_subset_Icc_self hTz_open)
    have h_pos_exp : 0 < P.expConst * P.expRate ^ m :=
      mul_pos P.expConst_pos (pow_pos P.expRate_pos m)
    have h_term2 :
        |(deriv (deriv (extendIcc T)) z / (deriv (extendIcc T) z * deriv (extendIcc T) z)) /
            deriv ((extendIcc T)^[m]) (extendIcc T z)| ≤
          (P.nonlinBound / P.expConst) * (P.expRate⁻¹) ^ m := by
      rw [← sq, abs_div]
      calc
        |deriv (deriv (extendIcc T)) z / (deriv (extendIcc T) z) ^ 2| /
            |deriv ((extendIcc T)^[m]) (extendIcc T z)| ≤
          P.nonlinBound / (P.expConst * P.expRate ^ m) :=
            div_le_div₀ P.nonlinBound_pos.le h_nonlin h_pos_exp h_exp
        _ = (P.nonlinBound / P.expConst) * (P.expRate⁻¹) ^ m := by
            rw [inv_pow, div_mul_eq_div_div, div_eq_mul_inv (P.nonlinBound / P.expConst)]
    rw [Finset.sum_range_succ, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h_ih h_term2)

private theorem abs_deriv_deriv_div_sq_le (n : ℕ) (w : Fin n → ι) {z : ℝ}
    (hz : z ∈ P.nthOpenInterval n w) :
    |deriv (deriv ((extendIcc T)^[n])) z / (deriv ((extendIcc T)^[n]) z) ^ 2| ≤
      P.diagDistortionConst := by
  have hinv_pos : 0 < P.expRate⁻¹ := inv_pos.mpr P.expRate_pos
  have hinv_lt : P.expRate⁻¹ < 1 := inv_lt_one_of_one_lt₀ P.one_lt_expRate
  have hsum_le : ∑ k ∈ Finset.range n, (P.expRate⁻¹) ^ k ≤ (1 - P.expRate⁻¹)⁻¹ := by
    have hpos_sub : 0 < 1 - P.expRate⁻¹ := sub_pos.mpr hinv_lt
    refine (mul_le_mul_iff_left₀ hpos_sub).mp ?_
    rw [inv_mul_cancel₀ hpos_sub.ne', geom_sum_mul_neg]
    linarith [pow_nonneg hinv_pos.le n]
  calc
    |deriv (deriv ((extendIcc T)^[n])) z / (deriv ((extendIcc T)^[n]) z) ^ 2| ≤
        (P.nonlinBound / P.expConst) * ∑ k ∈ Finset.range n, (P.expRate⁻¹) ^ k :=
      P.abs_deriv_deriv_div_sq_le_geom n w hz
    _ ≤ (P.nonlinBound / P.expConst) * (1 - P.expRate⁻¹)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum_le (div_nonneg P.nonlinBound_pos.le P.expConst_pos.le)
    _ = P.diagDistortionConst := by
      unfold diagDistortionConst
      rw [div_mul_eq_div_div, div_eq_mul_inv (P.nonlinBound / P.expConst)]

private theorem abs_log_derivWithin_nthInvBranch_sub_le_diag (n : ℕ) (w : Fin n → ι)
    (y y' : unitInterval) :
    abs (Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y)| -
      Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y')|) ≤
      P.diagDistortionConst * |(y : ℝ) - (y' : ℝ)| := by
  set F : ℝ → ℝ := fun x ↦
    Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x|
  have hF_cont : ContinuousOn F (P.nthInterval n w) := by
    have habs : ContinuousOn
        (fun x ↦ |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x|) (P.nthInterval n w) :=
      continuous_abs.comp_continuousOn (P.continuousOn_derivWithin_nthBranchMap n w)
    exact ContinuousOn.log habs fun x hx ↦
      abs_ne_zero.mpr (P.derivWithin_nthBranchMap_ne_zero n w hx)
  let ψ : ℝ → ℝ := fun t ↦ (P.nthInvBranch n w (Set.projIcc (0 : ℝ) 1 zero_le_one t) : ℝ)
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp ((P.continuous_nthInvBranch n w).comp continuous_projIcc)
  have hG_cont : ContinuousOn (F ∘ ψ) (Set.Icc (0 : ℝ) 1) :=
    hF_cont.comp hψ_cont.continuousOn fun _ _ ↦ P.nthInvBranch_mem_nthInterval n w _
  have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (F ∘ ψ)
        (deriv (deriv ((extendIcc T)^[n])) (ψ t) / (deriv ((extendIcc T)^[n]) (ψ t)) ^ 2) t := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    set yt : unitInterval := ⟨t, ht_Icc⟩
    set xt : ℝ := ψ t
    have hyt_eq : Set.projIcc (0 : ℝ) 1 zero_le_one t = yt :=
      Set.projIcc_of_mem zero_le_one ht_Icc
    have hxt_open : xt ∈ P.nthOpenInterval n w := by
      rw [← P.image_nthInvBranch_Ioo n w]
      exact ⟨yt, ht, by simp [xt, ψ, hyt_eq]⟩
    have hg_c2 : ContDiffAt ℝ 2 (P.nthBranchMap n w) xt :=
      (P.contDiffOn_nthBranchMap n w).contDiffAt
        (Filter.mem_of_superset (Ioo_mem_nhds hxt_open.1 hxt_open.2) Ioo_subset_Icc_self)
    have hnhds_xt : P.nthInterval n w ∈ 𝓝 xt :=
      Filter.mem_of_superset (Ioo_mem_nhds hxt_open.1 hxt_open.2) Ioo_subset_Icc_self
    have hg_deriv_eq : deriv (P.nthBranchMap n w) xt = deriv ((extendIcc T)^[n]) xt := by
      rw [← derivWithin_of_mem_nhds hnhds_xt]
      exact P.derivWithin_nthBranchMap_eq_deriv_iterate n w hxt_open
    have hg_ne : deriv (P.nthBranchMap n w) xt ≠ 0 := by
      rw [← derivWithin_of_mem_nhds hnhds_xt]
      exact P.derivWithin_nthBranchMap_ne_zero n w (Ioo_subset_Icc_self hxt_open)
    have hψ_deriv : HasDerivAt ψ (deriv (P.nthBranchMap n w) xt)⁻¹ t := by
      refine HasDerivAt.of_local_left_inverse hψ_cont.continuousAt
        (hg_c2.differentiableAt two_ne_zero).hasDerivAt hg_ne ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      simp [ψ, P.nthBranchMap_nthInvBranch, Set.projIcc_of_mem zero_le_one hs_Icc]
    have hF_ev : F =ᶠ[𝓝 xt] fun x ↦ Real.log (deriv (P.nthBranchMap n w) x) := by
      filter_upwards [Ioo_mem_nhds hxt_open.1 hxt_open.2] with x hx
      have hnhds : P.nthInterval n w ∈ 𝓝 x :=
        Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
      simp [F, derivWithin_of_mem_nhds hnhds, Real.log_abs]
    have hdg_diff : DifferentiableAt ℝ (deriv (P.nthBranchMap n w)) xt :=
      (hg_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hF_deriv : HasDerivAt F
        (deriv (deriv (P.nthBranchMap n w)) xt / deriv (P.nthBranchMap n w) xt) xt :=
      (hdg_diff.hasDerivAt.log hg_ne).congr_of_eventuallyEq hF_ev
    have hddg_eq : deriv (deriv (P.nthBranchMap n w)) xt =
        deriv (deriv ((extendIcc T)^[n])) xt :=
      ((P.eqOn_iterate_extendIcc_nthBranchMap n w).eventuallyEq_of_mem
        (Ioo_mem_nhds hxt_open.1 hxt_open.2)).symm.deriv.deriv_eq
    refine (hF_deriv.comp t hψ_deriv).congr_deriv ?_
    rw [hddg_eq, hg_deriv_eq, sq, div_mul_eq_div_mul_one_div, one_div]
  rcases eq_or_ne (y : ℝ) (y' : ℝ) with hyy' | hyy'
  · have hyeq : y = y' := Subtype.ext hyy'
    subst hyeq; simp
  · wlog hlt : (y : ℝ) < (y' : ℝ) generalizing y y'
    · have hlt' : (y' : ℝ) < (y : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) hyy'.symm
      simpa [abs_sub_comm] using this y' y hyy'.symm hlt'
    have hsub : Set.Icc (y : ℝ) (y' : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := Icc_subset_Icc y.2.1 y'.2.2
    have hsub_open : Set.Ioo (y : ℝ) (y' : ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo y.2.1 y'.2.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (F ∘ ψ)
      (fun t ↦ deriv (deriv ((extendIcc T)^[n])) (ψ t) / (deriv ((extendIcc T)^[n]) (ψ t)) ^ 2)
      hlt (hG_cont.mono hsub) (fun t ht ↦ hG_deriv t (hsub_open ht))
    have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 := hsub_open hc
    have hψc_open : ψ c ∈ P.nthOpenInterval n w := by
      have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc_Ioo
      rw [← P.image_nthInvBranch_Ioo n w]
      exact ⟨⟨c, hc_Icc⟩, hc_Ioo, by simp [ψ, Set.projIcc_of_mem zero_le_one hc_Icc]⟩
    have hc_bound := P.abs_deriv_deriv_div_sq_le n w hψc_open
    have hψy : (F ∘ ψ) y = F (P.nthInvBranch n w y) := by
      simp [ψ, Set.projIcc_val]
    have hψy' : (F ∘ ψ) y' = F (P.nthInvBranch n w y') := by
      simp [ψ, Set.projIcc_val]
    have hpos_diff : 0 < (y' : ℝ) - (y : ℝ) := sub_pos.mpr hlt
    have h_eq_abs : |F (P.nthInvBranch n w y') - F (P.nthInvBranch n w y)| =
        |deriv (deriv ((extendIcc T)^[n])) (ψ c) / (deriv ((extendIcc T)^[n]) (ψ c)) ^ 2| *
          |(y' : ℝ) - (y : ℝ)| := by
      rw [← hψy, ← hψy', hslope, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr hpos_diff.ne')]
    rw [abs_sub_comm (F (P.nthInvBranch n w y)), h_eq_abs, abs_sub_comm (y : ℝ)]
    exact mul_le_mul_of_nonneg_right hc_bound (abs_nonneg _)

/-- Log-Jacobian Lipschitz bound along inverse branches with `P.distortionConst`. -/
theorem abs_log_deriv_div_le (n : ℕ) (w : Fin n → ι) (y y' : unitInterval) :
    abs (Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y)| -
      Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y')|) ≤
      P.distortionConst * |(y : ℝ) - (y' : ℝ)| :=
  (P.abs_log_derivWithin_nthInvBranch_sub_le_diag n w y y').trans
    (mul_le_mul_of_nonneg_right P.diagDistortionConst_le (abs_nonneg _))

private theorem abs_derivWithin_div_le_exp_diag (n : ℕ) (w : Fin n → ι) {z u : ℝ}
    (hz : z ∈ P.nthInterval n w) (hu : u ∈ P.nthInterval n w) :
    |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) z| /
      |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) u| ≤
      Real.exp P.diagDistortionConst := by
  let yz : unitInterval := ⟨P.nthBranchMap n w z, (P.bijOn_nthBranchMap n w).mapsTo hz⟩
  let yu : unitInterval := ⟨P.nthBranchMap n w u, (P.bijOn_nthBranchMap n w).mapsTo hu⟩
  have hlog := P.abs_log_derivWithin_nthInvBranch_sub_le_diag n w yz yu
  rw [P.nthInvBranch_nthBranchMap n w hz, P.nthInvBranch_nthBranchMap n w hu] at hlog
  have hy_diff : |(yz : ℝ) - (yu : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [yz.2.1, yu.2.2], by linarith [yz.2.2, yu.2.1]⟩
  have hdz_pos : 0 < |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) z| :=
    abs_pos.mpr (P.derivWithin_nthBranchMap_ne_zero n w hz)
  have hdu_pos : 0 < |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) u| :=
    abs_pos.mpr (P.derivWithin_nthBranchMap_ne_zero n w hu)
  have hlog_le : Real.log (|derivWithin (P.nthBranchMap n w) (P.nthInterval n w) z| /
      |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) u|) ≤ P.diagDistortionConst := by
    rw [Real.log_div hdz_pos.ne' hdu_pos.ne']
    exact (le_abs_self _).trans (hlog.trans
      ((mul_le_mul_of_nonneg_left hy_diff P.diagDistortionConst_pos.le).trans_eq (mul_one _)))
  rw [← Real.exp_log (div_pos hdz_pos hdu_pos)]
  exact Real.exp_le_exp.mpr hlog_le

/-- General bounded nonlinearity of iterates across `z, u` in the same `n`-th level open
fundamental interval. -/
theorem abs_deriv_deriv_div_le (n : ℕ) (w : Fin n → ι) {z u : ℝ}
    (hz : z ∈ P.nthOpenInterval n w) (hu : u ∈ P.nthOpenInterval n w) :
    |deriv (deriv ((extendIcc T)^[n])) z /
      (deriv ((extendIcc T)^[n]) z * deriv ((extendIcc T)^[n]) u)| ≤
      P.distortionConst := by
  have hz_ne : deriv ((extendIcc T)^[n]) z ≠ 0 := by
    rw [← P.derivWithin_nthBranchMap_eq_deriv_iterate n w hz]
    exact P.derivWithin_nthBranchMap_ne_zero n w (Ioo_subset_Icc_self hz)
  have h_rewrite :
      deriv (deriv ((extendIcc T)^[n])) z /
          (deriv ((extendIcc T)^[n]) z * deriv ((extendIcc T)^[n]) u) =
        (deriv (deriv ((extendIcc T)^[n])) z / (deriv ((extendIcc T)^[n]) z) ^ 2) *
          (deriv ((extendIcc T)^[n]) z / deriv ((extendIcc T)^[n]) u) := by
    rw [sq]; field_simp
  rw [h_rewrite, abs_mul, abs_div (deriv ((extendIcc T)^[n]) z)]
  have h1 := P.abs_deriv_deriv_div_sq_le n w hz
  have h2 : |deriv ((extendIcc T)^[n]) z| / |deriv ((extendIcc T)^[n]) u| ≤
      Real.exp P.diagDistortionConst := by
    rw [← P.derivWithin_nthBranchMap_eq_deriv_iterate n w hz,
      ← P.derivWithin_nthBranchMap_eq_deriv_iterate n w hu]
    exact P.abs_derivWithin_div_le_exp_diag n w (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hu)
  exact (mul_le_mul h1 h2 (div_nonneg (abs_nonneg _) (abs_nonneg _))
    P.diagDistortionConst_pos.le).trans P.diagDistortionConst_mul_exp_le

/-- Lower Rényi distortion bound on `P.nthInterval n w`. -/
theorem inv_distortionConst_le_abs_derivWithin_mul_length (n : ℕ) (w : Fin n → ι) {x : ℝ}
    (hx : x ∈ P.nthInterval n w) :
    P.distortionConst⁻¹ ≤
      |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x| *
        (P.nthRight n w - P.nthLeft n w) := by
  obtain ⟨c, hc, hc_prod⟩ := P.exists_interior_derivWithin_mul_length_eq_one n w
  have hlen_pos : 0 < P.nthRight n w - P.nthLeft n w := sub_pos.mpr (P.nthLeft_lt_nthRight n w)
  have hdx_pos : 0 < |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x| :=
    abs_pos.mpr (P.derivWithin_nthBranchMap_ne_zero n w hx)
  have hdc_le : |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) c| ≤
      P.distortionConst * |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x| :=
    (div_le_iff₀ hdx_pos).mp ((P.abs_derivWithin_div_le_exp_diag n w (Ioo_subset_Icc_self hc)
      hx).trans P.exp_diagDistortionConst_le)
  rw [inv_le_iff_one_le_mul₀' P.distortionConst_pos, ← hc_prod, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdc_le hlen_pos.le

/-- Upper Rényi distortion bound on `P.nthInterval n w`. -/
theorem abs_derivWithin_mul_length_le_distortionConst (n : ℕ) (w : Fin n → ι) {x : ℝ}
    (hx : x ∈ P.nthInterval n w) :
    |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x| *
      (P.nthRight n w - P.nthLeft n w) ≤ P.distortionConst := by
  obtain ⟨c, hc, hc_prod⟩ := P.exists_interior_derivWithin_mul_length_eq_one n w
  have hlen_pos : 0 < P.nthRight n w - P.nthLeft n w := sub_pos.mpr (P.nthLeft_lt_nthRight n w)
  have hdc_pos : 0 < |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) c| :=
    abs_pos.mpr (P.derivWithin_nthBranchMap_ne_zero n w (Ioo_subset_Icc_self hc))
  have hdx_le : |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x| ≤
      P.distortionConst * |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) c| :=
    (div_le_iff₀ hdc_pos).mp ((P.abs_derivWithin_div_le_exp_diag n w hx
      (Ioo_subset_Icc_self hc)).trans P.exp_diagDistortionConst_le)
  calc
    |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x| *
        (P.nthRight n w - P.nthLeft n w) ≤
      (P.distortionConst * |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) c|) *
        (P.nthRight n w - P.nthLeft n w) := mul_le_mul_of_nonneg_right hdx_le hlen_pos.le
    _ = P.distortionConst * (|derivWithin (P.nthBranchMap n w) (P.nthInterval n w) c| *
          (P.nthRight n w - P.nthLeft n w)) := mul_assoc _ _ _
    _ = P.distortionConst := by rw [hc_prod, mul_one]

/-- Lower Rényi distortion bound on open `n`-th level fundamental intervals. -/
theorem inv_distortionConst_le_abs_deriv_mul_length (n : ℕ) (w : Fin n → ι) {x : ℝ}
    (hx : x ∈ P.nthOpenInterval n w) :
    P.distortionConst⁻¹ ≤ |deriv ((extendIcc T)^[n]) x| * (P.nthRight n w - P.nthLeft n w) := by
  rw [← P.derivWithin_nthBranchMap_eq_deriv_iterate n w hx]
  exact P.inv_distortionConst_le_abs_derivWithin_mul_length n w (Ioo_subset_Icc_self hx)

/-- Upper Rényi distortion bound on open `n`-th level fundamental intervals. -/
theorem abs_deriv_mul_length_le_distortionConst (n : ℕ) (w : Fin n → ι) {x : ℝ}
    (hx : x ∈ P.nthOpenInterval n w) :
    |deriv ((extendIcc T)^[n]) x| * (P.nthRight n w - P.nthLeft n w) ≤ P.distortionConst := by
  rw [← P.derivWithin_nthBranchMap_eq_deriv_iterate n w hx]
  exact P.abs_derivWithin_mul_length_le_distortionConst n w (Ioo_subset_Icc_self hx)

/-! ### Ruelle–Perron–Frobenius transfer operator and change of variables -/

/-- Inverse-Jacobian weight along the `n`-th level inverse branch `w` at `y ∈ unitInterval`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthInvJac (n : ℕ) (w : Fin n → ι) (y : unitInterval) : ℝ :=
  |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y)|⁻¹

/-- Positivity of `P.nthInvJac n w y`. -/
theorem nthInvJac_pos (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    0 < P.nthInvJac n w y :=
  inv_pos.mpr (abs_pos.mpr
    (P.derivWithin_nthBranchMap_ne_zero n w (P.nthInvBranch_mem_nthInterval n w y)))

/-- Nonnegativity of `P.nthInvJac n w y`. -/
theorem nthInvJac_nonneg (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    0 ≤ P.nthInvJac n w y :=
  (P.nthInvJac_pos n w y).le

/-- Continuity of `P.nthInvJac n w` on `unitInterval`. -/
@[fun_prop]
theorem continuous_nthInvJac (n : ℕ) (w : Fin n → ι) : Continuous (P.nthInvJac n w) := by
  refine Continuous.inv₀ ?_ fun y ↦
    abs_ne_zero.mpr (P.derivWithin_nthBranchMap_ne_zero n w (P.nthInvBranch_mem_nthInterval n w y))
  exact continuous_abs.comp <|
    (P.continuousOn_derivWithin_nthBranchMap n w).comp_continuous
      (continuous_subtype_val.comp (P.continuous_nthInvBranch n w))
      fun y ↦ P.nthInvBranch_mem_nthInterval n w y

/-- Lower distortion bound on `P.nthInvJac n w y`:
`distortionConst⁻¹ * (nthRight n w - nthLeft n w) ≤ nthInvJac n w y`. -/
theorem inv_distortionConst_mul_length_le_nthInvJac (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    P.distortionConst⁻¹ * (P.nthRight n w - P.nthLeft n w) ≤ P.nthInvJac n w y := by
  have hx := P.nthInvBranch_mem_nthInterval n w y
  have hup := P.abs_derivWithin_mul_length_le_distortionConst n w hx
  have hd_pos : 0 < |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y)| :=
    abs_pos.mpr (P.derivWithin_nthBranchMap_ne_zero n w hx)
  refine (mul_le_mul_iff_right₀ hd_pos).mp ?_
  rw [nthInvJac, mul_inv_cancel₀ hd_pos.ne']
  have h1 := mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr P.distortionConst_pos.le)
  rw [inv_mul_cancel₀ P.distortionConst_pos.ne'] at h1
  linarith

/-- Upper distortion bound on `P.nthInvJac n w y`:
`nthInvJac n w y ≤ distortionConst * (nthRight n w - nthLeft n w)`. -/
theorem nthInvJac_le_distortionConst_mul_length (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    P.nthInvJac n w y ≤ P.distortionConst * (P.nthRight n w - P.nthLeft n w) := by
  have hx := P.nthInvBranch_mem_nthInterval n w y
  have hlo := P.inv_distortionConst_le_abs_derivWithin_mul_length n w hx
  have hd_pos : 0 < |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y)| :=
    abs_pos.mpr (P.derivWithin_nthBranchMap_ne_zero n w hx)
  rw [nthInvJac, inv_le_iff_one_le_mul₀' hd_pos]
  have := mul_le_mul_of_nonneg_left hlo P.distortionConst_pos.le
  rw [mul_inv_cancel₀ P.distortionConst_pos.ne'] at this
  linarith

/-- Multiplicative cocycle identity for inverse-Jacobian weights:
`nthInvJac (n + 1) w y = |derivWithin (branchMap (w 0)) [a, b] (nthInvBranch (n + 1) w y)|⁻¹ *
  nthInvJac n (Fin.tail w) y`. -/
theorem nthInvJac_succ (n : ℕ) (w : Fin (n + 1) → ι) (y : unitInterval) :
    P.nthInvJac (n + 1) w y =
      |derivWithin (P.branchMap (w 0)) (Set.Icc (P.leftEnd (w 0)) (P.rightEnd (w 0)))
          (P.nthInvBranch (n + 1) w y)|⁻¹ *
        P.nthInvJac n (Fin.tail w) y := by
  have h_open : ∀ z : unitInterval, (z : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
      P.nthInvJac (n + 1) w z =
        |derivWithin (P.branchMap (w 0)) (Set.Icc (P.leftEnd (w 0)) (P.rightEnd (w 0)))
            (P.nthInvBranch (n + 1) w z)|⁻¹ *
          P.nthInvJac n (Fin.tail w) z := by
    intro z hz
    set x := (P.nthInvBranch (n + 1) w z : ℝ)
    set u := P.nthInvBranch n (Fin.tail w) z
    have hx_open : x ∈ P.nthOpenInterval (n + 1) w := by
      rw [← P.image_nthInvBranch_Ioo (n + 1) w]; exact ⟨z, hz, rfl⟩
    have hu_open : (u : ℝ) ∈ P.nthOpenInterval n (Fin.tail w) := by
      rw [← P.image_nthInvBranch_Ioo n (Fin.tail w)]; exact ⟨z, hz, rfl⟩
    have hu_Ioo : (u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(P.zero_le_nthLeft n (Fin.tail w)).trans_lt hu_open.1,
        hu_open.2.trans_le (P.nthRight_le_one n (Fin.tail w))⟩
    have hx_first : x ∈ Set.Ioo (P.leftEnd (w 0)) (P.rightEnd (w 0)) :=
      P.invBranch_mem_Ioo_of_mem_Ioo (w 0) hu_Ioo
    have hfx_eq : P.branchMap (w 0) x = (u : ℝ) := P.branchMap_invBranch (w 0) u
    have h1 : derivWithin (P.nthBranchMap (n + 1) w) (P.nthInterval (n + 1) w) x =
        deriv (P.nthBranchMap (n + 1) w) x :=
      derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hx_open.1 hx_open.2) Ioo_subset_Icc_self)
    have h2 : derivWithin (P.branchMap (w 0)) (Set.Icc (P.leftEnd (w 0)) (P.rightEnd (w 0))) x =
        deriv (P.branchMap (w 0)) x :=
      derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hx_first.1 hx_first.2) Ioo_subset_Icc_self)
    have h3 : derivWithin (P.nthBranchMap n (Fin.tail w)) (P.nthInterval n (Fin.tail w)) u =
        deriv (P.nthBranchMap n (Fin.tail w)) u :=
      derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hu_open.1 hu_open.2) Ioo_subset_Icc_self)
    have hf_diff : DifferentiableAt ℝ (P.branchMap (w 0)) x :=
      ((P.contDiffOn_branchMap (w 0)).contDiffAt
        (Filter.mem_of_superset (Ioo_mem_nhds hx_first.1 hx_first.2)
          Ioo_subset_Icc_self)).differentiableAt two_ne_zero
    have hg_diff : DifferentiableAt ℝ (P.nthBranchMap n (Fin.tail w)) (P.branchMap (w 0) x) := by
      rw [hfx_eq]
      exact ((P.contDiffOn_nthBranchMap n (Fin.tail w)).contDiffAt
        (Filter.mem_of_superset (Ioo_mem_nhds hu_open.1 hu_open.2)
          Ioo_subset_Icc_self)).differentiableAt two_ne_zero
    have hchain : deriv (P.nthBranchMap (n + 1) w) x =
        deriv (P.nthBranchMap n (Fin.tail w)) (u : ℝ) * deriv (P.branchMap (w 0)) x := by
      change deriv (P.nthBranchMap n (Fin.tail w) ∘ P.branchMap (w 0)) x = _
      rw [deriv_comp x hg_diff hf_diff, hfx_eq]
    simp only [nthInvJac]
    rw [show (P.nthInvBranch (n + 1) w z : ℝ) = x from rfl,
      show P.nthInvBranch n (Fin.tail w) z = u from rfl,
      h1, h2, h3, hchain, abs_mul, mul_inv, mul_comm]
  have hcont_lhs : Continuous (P.nthInvJac (n + 1) w) := P.continuous_nthInvJac (n + 1) w
  have hcont_rhs : Continuous (fun z : unitInterval ↦
      |derivWithin (P.branchMap (w 0)) (Set.Icc (P.leftEnd (w 0)) (P.rightEnd (w 0)))
          (P.nthInvBranch (n + 1) w z)|⁻¹ * P.nthInvJac n (Fin.tail w) z) := by
    refine Continuous.mul ?_ (P.continuous_nthInvJac n (Fin.tail w))
    refine Continuous.inv₀ ?_ fun z ↦ abs_ne_zero.mpr <|
      P.derivWithin_branchMap_ne_zero (w 0) ((P.nthInterval_succ_mapsTo n w).1
        (P.nthInvBranch_mem_nthInterval (n + 1) w z))
    exact continuous_abs.comp <|
      (P.continuousOn_derivWithin_branchMap (w 0)).comp_continuous
        (continuous_subtype_val.comp (P.continuous_nthInvBranch (n + 1) w))
        fun z ↦ (P.nthInterval_succ_mapsTo n w).1 (P.nthInvBranch_mem_nthInterval (n + 1) w z)
  let pt : ℕ → unitInterval := fun k ↦
    ⟨(1 - ((k : ℝ) + 2)⁻¹) * (y : ℝ) + ((k : ℝ) + 2)⁻¹ * (1 / 2), by
      have hk_pos : 0 < (k : ℝ) + 2 := by positivity
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hk_nonneg : 0 ≤ ((k : ℝ) + 2)⁻¹ := inv_nonneg.mpr hk_pos.le
      exact ⟨by nlinarith [y.2.1], by nlinarith [y.2.2]⟩⟩
  have hpt_Ioo : ∀ k, (pt k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro k
    have hk_pos : 0 < (k : ℝ) + 2 := by positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk_inv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr hk_pos
    have hk_inv_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    change 0 < (1 - ((k : ℝ) + 2)⁻¹) * (y : ℝ) + ((k : ℝ) + 2)⁻¹ * (1 / 2) ∧
      (1 - ((k : ℝ) + 2)⁻¹) * (y : ℝ) + ((k : ℝ) + 2)⁻¹ * (1 / 2) < 1
    exact ⟨by nlinarith [y.2.1], by nlinarith [y.2.2]⟩
  have hpt_lim : Tendsto pt atTop (𝓝 y) := by
    rw [tendsto_subtype_rng]
    have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto
        (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * (y : ℝ) + ((k : ℝ) + 2)⁻¹ * (1 / 2))
        atTop (𝓝 ((1 - 0) * (y : ℝ) + 0 * (1 / 2))) :=
      ((tendsto_const_nhds.sub hinv0).mul tendsto_const_nhds).add (hinv0.mul tendsto_const_nhds)
    rw [show (1 - (0 : ℝ)) * (y : ℝ) + 0 * (1 / 2) = (y : ℝ) by ring] at hlim
    exact hlim
  exact tendsto_nhds_unique (hcont_lhs.continuousAt.tendsto.comp hpt_lim)
    ((hcont_rhs.continuousAt.tendsto.comp hpt_lim).congr fun k ↦ (h_open (pt k) (hpt_Ioo k)).symm)

/-- Summability of `P.nthInvJac n · y` when `ι` is countable. -/
theorem summable_nthInvJac [Countable ι] (n : ℕ) (y : unitInterval) :
    Summable (fun w : Fin n → ι ↦ P.nthInvJac n w y) :=
  Summable.of_nonneg_of_le (fun w ↦ P.nthInvJac_nonneg n w y)
    (fun w ↦ P.nthInvJac_le_distortionConst_mul_length n w y)
    ((P.summable_nthInterval_length n).mul_left P.distortionConst)

/-- Two-sided Rényi bound `distortionConst⁻¹ ≤ ∑' w, nthInvJac n w y ≤ distortionConst`. -/
theorem tsum_nthInvJac_bounds [Countable ι] (n : ℕ) (y : unitInterval) :
    P.distortionConst⁻¹ ≤ (∑' w : Fin n → ι, P.nthInvJac n w y) ∧
      (∑' w : Fin n → ι, P.nthInvJac n w y) ≤ P.distortionConst := by
  constructor
  · calc
      P.distortionConst⁻¹ =
          ∑' w : Fin n → ι, P.distortionConst⁻¹ * (P.nthRight n w - P.nthLeft n w) := by
        rw [tsum_mul_left, P.tsum_nthInterval_length n, mul_one]
      _ ≤ ∑' w : Fin n → ι, P.nthInvJac n w y :=
        ((P.summable_nthInterval_length n).mul_left P.distortionConst⁻¹).tsum_le_tsum
          (fun w ↦ P.inv_distortionConst_mul_length_le_nthInvJac n w y)
          (P.summable_nthInvJac n y)
  · calc
      (∑' w : Fin n → ι, P.nthInvJac n w y) ≤
          ∑' w : Fin n → ι, P.distortionConst * (P.nthRight n w - P.nthLeft n w) :=
        (P.summable_nthInvJac n y).tsum_le_tsum
          (fun w ↦ P.nthInvJac_le_distortionConst_mul_length n w y)
          ((P.summable_nthInterval_length n).mul_left P.distortionConst)
      _ = P.distortionConst := by
        rw [tsum_mul_left, P.tsum_nthInterval_length n, mul_one]

/-- Summability of the `n`-th level RPF series for any bounded function `f : unitInterval → ℝ`. -/
theorem summable_nthTransferOp [Countable ι] (n : ℕ) {f : unitInterval → ℝ} {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) (y : unitInterval) :
    Summable (fun w : Fin n → ι ↦ f (P.nthInvBranch n w y) * P.nthInvJac n w y) := by
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf 0)
  refine Summable.of_norm_bounded
    (((P.summable_nthInterval_length n).mul_left P.distortionConst).mul_left B) fun w ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nthInvJac_nonneg n w y)]
  exact mul_le_mul (hf _) (P.nthInvJac_le_distortionConst_mul_length n w y)
    (P.nthInvJac_nonneg n w y) hB

/-- `n`-th level Ruelle–Perron–Frobenius transfer operator associated to `P`:
`nthTransferOp n f y = ∑' w : Fin n → ι, f (nthInvBranch n w y) * nthInvJac n w y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nthTransferOp (n : ℕ) (f : unitInterval → ℝ) (y : unitInterval) : ℝ :=
  ∑' w : Fin n → ι, f (P.nthInvBranch n w y) * P.nthInvJac n w y

/-- First-level Ruelle–Perron–Frobenius transfer operator associated to `P`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def transferOp (f : unitInterval → ℝ) (y : unitInterval) : ℝ :=
  ∑' i : ι,
    f (P.invBranch i y) *
      |derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i)) (P.invBranch i y)|⁻¹

/-- Definitional unfolding of `P.transferOp`. -/
theorem transferOp_apply (f : unitInterval → ℝ) (y : unitInterval) :
    P.transferOp f y =
      ∑' i : ι,
        f (P.invBranch i y) *
          |derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i))
            (P.invBranch i y)|⁻¹ :=
  rfl

/-- At level `0`, `P.nthTransferOp 0 f = f`. -/
@[simp, grind =]
theorem nthTransferOp_zero (f : unitInterval → ℝ) :
    P.nthTransferOp 0 f = f := by
  ext y
  have h1 : P.nthInvJac 0 Fin.elim0 y = 1 := by
    have hI : P.nthInterval 0 Fin.elim0 = Set.Icc (0 : ℝ) 1 :=
      P.nthInterval_zero Fin.elim0
    have hbr : P.nthBranchMap 0 Fin.elim0 = fun x : ℝ ↦ x := rfl
    have h_ud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) (y : ℝ) :=
      uniqueDiffOn_Icc zero_lt_one (y : ℝ) y.2
    rw [nthInvJac, hI, hbr, P.nthInvBranch_zero, derivWithin_id' _ _ h_ud]
    norm_num
  rw [nthTransferOp, tsum_fintype]
  simp [Finset.univ_unique, show (default : Fin 0 → ι) = Fin.elim0 from Subsingleton.elim _ _, h1]

/-- Step composition identity `P.nthTransferOp n (P.transferOp f) = P.nthTransferOp (n + 1) f` for
bounded functions `f`. -/
theorem nthTransferOp_transferOp [Countable ι] (n : ℕ) {f : unitInterval → ℝ}
    {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    P.nthTransferOp n (P.transferOp f) = P.nthTransferOp (n + 1) f := by
  ext y
  rw [nthTransferOp, nthTransferOp]
  let e : (ι × (Fin n → ι)) ≃ (Fin (n + 1) → ι) := Fin.consEquiv fun _ ↦ ι
  let term : ι × (Fin n → ι) → ℝ := fun p ↦
    (f (P.invBranch p.1 (P.nthInvBranch n p.2 y)) *
      |derivWithin (P.branchMap p.1) (Set.Icc (P.leftEnd p.1) (P.rightEnd p.1))
        (P.invBranch p.1 (P.nthInvBranch n p.2 y))|⁻¹) *
      P.nthInvJac n p.2 y
  have hterm_eq : ∀ p : ι × (Fin n → ι),
      term p = f (P.nthInvBranch (n + 1) (e p) y) * P.nthInvJac (n + 1) (e p) y := by
    rintro ⟨i, v⟩
    have hcons0 : e (i, v) 0 = i := by simp [e]
    have hconstail : Fin.tail (e (i, v)) = v := by simp [e]
    have hinv : P.nthInvBranch (n + 1) (e (i, v)) y = P.invBranch i (P.nthInvBranch n v y) := by
      simp [nthInvBranch_succ, hcons0, hconstail]
    have hjac := P.nthInvJac_succ n (e (i, v)) y
    rw [hcons0, hconstail, hinv] at hjac
    simp only [term, hinv, hjac]
    ring
  have hsum_e : Summable term := by
    rw [funext hterm_eq]
    exact e.summable_iff.mpr (P.summable_nthTransferOp (n + 1) hf y)
  calc
    (∑' v : Fin n → ι, P.transferOp f (P.nthInvBranch n v y) * P.nthInvJac n v y) =
        ∑' v : Fin n → ι, ∑' i : ι, term (i, v) := by
      refine tsum_congr fun v ↦ ?_
      rw [transferOp_apply, ← tsum_mul_right]
    _ = ∑' p : ι × (Fin n → ι), term p := by
      rw [hsum_e.tsum_prod' (fun i ↦ hsum_e.prod_factor i), hsum_e.tsum_comm]
    _ = ∑' p : ι × (Fin n → ι),
          f (P.nthInvBranch (n + 1) (e p) y) * P.nthInvJac (n + 1) (e p) y :=
      tsum_congr hterm_eq
    _ = ∑' w : Fin (n + 1) → ι, f (P.nthInvBranch (n + 1) w y) * P.nthInvJac (n + 1) w y :=
      e.tsum_eq fun w ↦ f (P.nthInvBranch (n + 1) w y) * P.nthInvJac (n + 1) w y

/-- Uniform bound `|P.nthTransferOp n f y| ≤ B * P.distortionConst` whenever `|f| ≤ B`. -/
theorem abs_nthTransferOp_le [Countable ι] (n : ℕ) {f : unitInterval → ℝ} {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) (y : unitInterval) :
    |P.nthTransferOp n f y| ≤ B * P.distortionConst := by
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hf 0)
  rw [nthTransferOp, ← Real.norm_eq_abs]
  calc
    ‖∑' w : Fin n → ι, f (P.nthInvBranch n w y) * P.nthInvJac n w y‖ ≤
        ∑' w : Fin n → ι, ‖f (P.nthInvBranch n w y) * P.nthInvJac n w y‖ :=
      norm_tsum_le_tsum_norm (P.summable_nthTransferOp n hf y).norm
    _ ≤ ∑' w : Fin n → ι, B * P.nthInvJac n w y := by
      refine (P.summable_nthTransferOp n hf y).norm.tsum_le_tsum (fun w ↦ ?_)
        ((P.summable_nthInvJac n y).mul_left B)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nthInvJac_nonneg n w y)]
      exact mul_le_mul_of_nonneg_right (hf _) (P.nthInvJac_nonneg n w y)
    _ = B * ∑' w : Fin n → ι, P.nthInvJac n w y := tsum_mul_left
    _ ≤ B * P.distortionConst :=
      mul_le_mul_of_nonneg_left (P.tsum_nthInvJac_bounds n y).2 hB0

/-- Semigroup / iterate identity for bounded functions:
`(P.transferOp)^[n] f = P.nthTransferOp n f`. -/
theorem iterate_transferOp_eq_nthTransferOp [Countable ι] (n : ℕ) {f : unitInterval → ℝ}
    {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    (P.transferOp)^[n] f = P.nthTransferOp n f := by
  induction n generalizing f B with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hLf_eq : P.transferOp f = P.nthTransferOp 1 f := by
      have := P.nthTransferOp_transferOp 0 hf
      rwa [P.nthTransferOp_zero] at this
    have hLf_bdd : ∀ x, |P.transferOp f x| ≤ B * P.distortionConst := fun x ↦ by
      rw [hLf_eq]
      exact P.abs_nthTransferOp_le 1 hf x
    rw [ih hLf_bdd]
    exact P.nthTransferOp_transferOp n hf

/-- Continuity of `P.nthTransferOp n f` on `unitInterval` whenever `f` is continuous and `ι` is
countable. -/
theorem continuous_nthTransferOp [Countable ι] (n : ℕ) {f : unitInterval → ℝ}
    (hf : Continuous f) :
    Continuous (P.nthTransferOp n f) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hB' : ∀ x : unitInterval, |f x| ≤ B := fun x ↦ by simpa [Real.norm_eq_abs] using hB x trivial
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hB' 0)
  exact continuous_tsum
    (fun w ↦ (hf.comp (P.continuous_nthInvBranch n w)).mul (P.continuous_nthInvJac n w))
    (((P.summable_nthInterval_length n).mul_left P.distortionConst).mul_left B)
    fun w y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nthInvJac_nonneg n w y)]
      exact mul_le_mul (hB' _) (P.nthInvJac_le_distortionConst_mul_length n w y)
        (P.nthInvJac_nonneg n w y) hB0

/-- Uniform Lipschitz bound on `P.nthInvJac n w`:
`|nthInvJac n w y - nthInvJac n w y'| ≤
  distortionConst * distortionConst * (nthRight n w - nthLeft n w) * |y - y'|`. -/
theorem abs_nthInvJac_sub_le (n : ℕ) (w : Fin n → ι) (y y' : unitInterval) :
    |P.nthInvJac n w y - P.nthInvJac n w y'| ≤
      P.distortionConst * P.distortionConst *
        (P.nthRight n w - P.nthLeft n w) * |(y : ℝ) - (y' : ℝ)| := by
  have hpos_y : 0 < P.nthInvJac n w y := P.nthInvJac_pos n w y
  have hpos_y' : 0 < P.nthInvJac n w y' := P.nthInvJac_pos n w y'
  have hlog : |Real.log (P.nthInvJac n w y) - Real.log (P.nthInvJac n w y')| ≤
      P.distortionConst * |(y : ℝ) - (y' : ℝ)| := by
    simp only [nthInvJac, Real.log_inv]
    have := P.abs_log_deriv_div_le n w y y'
    rwa [show -Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w)
            (P.nthInvBranch n w y)| -
          -Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w)
            (P.nthInvBranch n w y')| =
        -(Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y)| -
          Real.log |derivWithin (P.nthBranchMap n w) (P.nthInterval n w)
            (P.nthInvBranch n w y')|) by ring, abs_neg]
  have hmvt : ∀ u v : ℝ, 0 < u → 0 < v → u ≤ v →
      v - u ≤ v * (Real.log v - Real.log u) := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun t ↦ t⁻¹) hlt
        (Real.continuousOn_log.mono fun t ht ↦ (hu.trans_le ht.1).ne')
        (fun t ht ↦ Real.hasDerivAt_log (hu.trans ht.1).ne')
      have hc_pos : 0 < c := hu.trans hc.1
      have h1 : (Real.log v - Real.log u) * c = v - u := by
        have h2 : c⁻¹ * (v - u) = Real.log v - Real.log u := by
          rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
        calc
          (Real.log v - Real.log u) * c = c * (c⁻¹ * (v - u)) := by rw [← h2, mul_comm]
          _ = (c * c⁻¹) * (v - u) := (mul_assoc _ _ _).symm
          _ = v - u := by rw [mul_inv_cancel₀ hc_pos.ne', one_mul]
      calc
        v - u = c * (Real.log v - Real.log u) := by linarith
        _ ≤ v * (Real.log v - Real.log u) :=
          mul_le_mul_of_nonneg_right hc.2.le
            (sub_nonneg.mpr (Real.log_le_log hu hlt.le))
  have hdiff_le : |P.nthInvJac n w y - P.nthInvJac n w y'| ≤
      (P.distortionConst * (P.nthRight n w - P.nthLeft n w)) *
        |Real.log (P.nthInvJac n w y) - Real.log (P.nthInvJac n w y')| := by
    rcases le_total (P.nthInvJac n w y) (P.nthInvJac n w y') with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
        abs_sub_comm (Real.log (P.nthInvJac n w y)),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos_y hle))]
      exact (hmvt _ _ hpos_y hpos_y' hle).trans
        (mul_le_mul_of_nonneg_right (P.nthInvJac_le_distortionConst_mul_length n w y')
          (sub_nonneg.mpr (Real.log_le_log hpos_y hle)))
    · rw [abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos_y' hle))]
      exact (hmvt _ _ hpos_y' hpos_y hle).trans
        (mul_le_mul_of_nonneg_right (P.nthInvJac_le_distortionConst_mul_length n w y)
          (sub_nonneg.mpr (Real.log_le_log hpos_y' hle)))
  calc
    |P.nthInvJac n w y - P.nthInvJac n w y'| ≤
        (P.distortionConst * (P.nthRight n w - P.nthLeft n w)) *
          (P.distortionConst * |(y : ℝ) - (y' : ℝ)|) :=
      hdiff_le.trans (mul_le_mul_of_nonneg_left hlog
        (mul_nonneg P.distortionConst_pos.le (sub_nonneg.mpr (P.nthLeft_le_nthRight n w))))
    _ = P.distortionConst * P.distortionConst *
          (P.nthRight n w - P.nthLeft n w) * |(y : ℝ) - (y' : ℝ)| := by ring

/-- Uniform Lipschitz bound on `P.nthTransferOp n 1` across all `n : ℕ`:
`|nthTransferOp n 1 y - nthTransferOp n 1 y'| ≤ distortionConst ^ 2 * |y - y'|`. -/
theorem abs_nthTransferOp_one_sub_le [Countable ι] (n : ℕ) (y y' : unitInterval) :
    |P.nthTransferOp n (fun _ ↦ 1) y - P.nthTransferOp n (fun _ ↦ 1) y'| ≤
      P.distortionConst ^ 2 * |(y : ℝ) - (y' : ℝ)| := by
  have h1 : ∀ z, P.nthTransferOp n (fun _ ↦ 1) z = ∑' w : Fin n → ι, P.nthInvJac n w z := by
    intro z; simp [nthTransferOp]
  rw [h1 y, h1 y', ← (P.summable_nthInvJac n y).tsum_sub (P.summable_nthInvJac n y'),
    ← Real.norm_eq_abs]
  have hsum_diff : Summable (fun w : Fin n → ι ↦ P.nthInvJac n w y - P.nthInvJac n w y') :=
    (P.summable_nthInvJac n y).sub (P.summable_nthInvJac n y')
  calc
    ‖∑' w : Fin n → ι, (P.nthInvJac n w y - P.nthInvJac n w y')‖ ≤
        ∑' w : Fin n → ι, ‖P.nthInvJac n w y - P.nthInvJac n w y'‖ :=
      norm_tsum_le_tsum_norm hsum_diff.norm
    _ ≤ ∑' w : Fin n → ι,
          P.distortionConst * P.distortionConst *
            (P.nthRight n w - P.nthLeft n w) * |(y : ℝ) - (y' : ℝ)| := by
      refine hsum_diff.norm.tsum_le_tsum
        (fun w ↦ by simpa [Real.norm_eq_abs] using P.abs_nthInvJac_sub_le n w y y') ?_
      exact (((P.summable_nthInterval_length n).mul_left
        (P.distortionConst * P.distortionConst)).mul_right |(y : ℝ) - (y' : ℝ)|)
    _ = P.distortionConst ^ 2 * |(y : ℝ) - (y' : ℝ)| := by
      simp_rw [mul_assoc (P.distortionConst * P.distortionConst)]
      rw [tsum_mul_left, tsum_mul_right, P.tsum_nthInterval_length n, one_mul, sq]

/-- Change-of-variables / duality identity for `P.nthTransferOp n`: for every bounded measurable
function `f : unitInterval → ℝ` and every measurable set `E ⊆ unitInterval`,
`∫ y in E, P.nthTransferOp n f y = ∫ x in (T^[n]) ⁻¹' E, f x`. -/
theorem setIntegral_nthTransferOp [Countable ι] (n : ℕ) {f : unitInterval → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ x, |f x| ≤ B)
    {E : Set unitInterval} (hE : MeasurableSet E) :
    ∫ y in E, P.nthTransferOp n f y = ∫ x in T^[n] ⁻¹' E, f x := by
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bdd 0)
  let term : (Fin n → ι) → unitInterval → ℝ :=
    fun w y ↦ f (P.nthInvBranch n w y) * P.nthInvJac n w y
  have hterm_meas : ∀ w, Measurable (term w) := fun w ↦
    (hf_meas.comp (P.continuous_nthInvBranch n w).measurable).mul
      (P.continuous_nthInvJac n w).measurable
  have hterm_bound : ∀ w y, ‖term w y‖ ≤ B * P.distortionConst * (P.nthRight n w - P.nthLeft n w) :=
    fun w y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nthInvJac_nonneg n w y), mul_assoc]
      exact mul_le_mul (hf_bdd _) (P.nthInvJac_le_distortionConst_mul_length n w y)
        (P.nthInvJac_nonneg n w y) hB0
  have hterm_int : ∀ w, Integrable (term w) (volume.restrict E) := fun w ↦
    Integrable.of_bound (hterm_meas w).aestronglyMeasurable
      (B * P.distortionConst * (P.nthRight n w - P.nthLeft n w))
      (Filter.Eventually.of_forall (hterm_bound w))
  have hterm_sum : Summable (fun w ↦ ∫ y in E, ‖term w y‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun w ↦ ?_)
      (((P.summable_nthInterval_length n).mul_left (B * P.distortionConst)))
    calc
      (∫ y in E, ‖term w y‖) ≤
          ∫ _ in E, (B * P.distortionConst * (P.nthRight n w - P.nthLeft n w)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall (hterm_bound w))
      _ = volume.real E * (B * P.distortionConst * (P.nthRight n w - P.nthLeft n w)) :=
        setIntegral_const _
      _ ≤ 1 * (B * P.distortionConst * (P.nthRight n w - P.nthLeft n w)) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (mul_nonneg hB0 P.distortionConst_pos.le)
            (sub_nonneg.mpr (P.nthLeft_le_nthRight n w)))
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          ((measure_mono (Set.subset_univ E)).trans_eq (by simp))
      _ = B * P.distortionConst * (P.nthRight n w - P.nthLeft n w) := one_mul _
  have h_interchange :
      ∫ y in E, P.nthTransferOp n f y = ∑' w : Fin n → ι, ∫ y in E, term w y :=
    (integral_tsum_of_summable_integral_norm hterm_int hterm_sum).symm
  let E_open : Set unitInterval := E ∩ {y : unitInterval | (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1}
  have hE_open_meas : MeasurableSet E_open :=
    hE.inter (measurableSet_Ioo.preimage measurable_subtype_coe)
  have hE_diff_null : volume (E \ E_open) = 0 := by
    have hsub : E \ E_open ⊆ {(0 : unitInterval), 1} := by
      intro y ⟨hyE, hynot⟩
      have hy_not_Ioo : (y : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hynot ⟨hyE, h⟩
      rcases eq_or_lt_of_le y.2.1 with h0 | h0
      · left; exact Subtype.ext h0.symm
      · rcases eq_or_lt_of_le y.2.2 with h1 | h1
        · right; exact Subtype.ext h1
        · exact False.elim (hy_not_Ioo ⟨h0, h1⟩)
    exact (((Set.countable_singleton (1 : unitInterval)).insert 0).mono hsub).measure_zero volume
  let O_sub : (Fin n → ι) → Set unitInterval :=
    fun w ↦ (Subtype.val : unitInterval → ℝ) ⁻¹' P.nthOpenInterval n w
  have hO_meas : ∀ w, MeasurableSet (O_sub w) :=
    fun w ↦ measurableSet_Ioo.preimage measurable_subtype_coe
  let fR : ℝ → ℝ := fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have h_branch : ∀ w : Fin n → ι,
      ∫ y in E, term w y = ∫ x in O_sub w ∩ T^[n] ⁻¹' E, f x := by
    intro w
    have hE_eq : ∫ y in E, term w y = ∫ y in E_open, term w y := by
      have h_ae : (E_open : Set unitInterval) =ᵐ[volume] E := by
        refine ae_eq_set.mpr ⟨?_, hE_diff_null⟩
        have hemp : E_open \ E = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx ↦ hx.2 hx.1.1
        rw [hemp, measure_empty]
      exact (setIntegral_congr_set h_ae).symm
    have h_pre_eq : O_sub w ∩ T^[n] ⁻¹' E_open = O_sub w ∩ T^[n] ⁻¹' E := by
      ext x
      simp only [O_sub, E_open, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxw, hxE, _⟩; exact ⟨hxw, hxE⟩
      · rintro ⟨hxw, hxE⟩
        exact ⟨hxw, hxE, ((P.mem_nthOpenInterval_iff_and n w x).mp hxw).2⟩
    rw [hE_eq, ← h_pre_eq]
    let S : Set ℝ := (Subtype.val : unitInterval → ℝ) '' (O_sub w ∩ T^[n] ⁻¹' E_open)
    have hS_meas : MeasurableSet S :=
      unitInterval.measurableEmbedding_coe.measurableSet_image'
        ((hO_meas w).inter (hE_open_meas.preimage (P.measurable.iterate n)))
    have hS_sub : S ⊆ P.nthOpenInterval n w := by
      rintro _ ⟨x, ⟨hxw, _⟩, rfl⟩; exact hxw
    have himg_S : P.nthBranchMap n w '' S = (Subtype.val : unitInterval → ℝ) '' E_open := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, ⟨hxw, hxE, hx01⟩, rfl⟩, rfl⟩
        refine ⟨T^[n] x, ⟨hxE, hx01⟩, ?_⟩
        rw [← iterate_extendIcc_coe, P.eqOn_iterate_extendIcc_nthBranchMap n w hxw]
      · rintro ⟨u, ⟨huE, hu01⟩, rfl⟩
        refine ⟨(P.nthInvBranch n w u : ℝ), ⟨P.nthInvBranch n w u, ⟨?_, ?_⟩, rfl⟩,
          P.nthBranchMap_nthInvBranch n w u⟩
        · change (P.nthInvBranch n w u : ℝ) ∈ P.nthOpenInterval n w
          rw [← P.image_nthInvBranch_Ioo n w]
          exact ⟨u, hu01, rfl⟩
        · simp only [mem_preimage, E_open, mem_inter_iff, Set.mem_ofPred_eq]
          rw [(P.iterate_apply_nthInvBranch_of_mem_Ioo n w hu01).2]
          exact ⟨huE, hu01⟩
    let gR : ℝ → ℝ := fun y ↦ term w (Set.projIcc (0 : ℝ) 1 zero_le_one y)
    have hlhs_R : ∫ y in E_open, term w y = ∫ y in P.nthBranchMap n w '' S, gR y := by
      rw [himg_S]
      have hmp := unitInterval.measurePreserving_coe.setIntegral_image_emb
        unitInterval.measurableEmbedding_coe gR E_open
      have hsub_I : (Subtype.val : unitInterval → ℝ) '' E_open ⊆ Set.Icc (0 : ℝ) 1 := by
        rintro _ ⟨u, _, rfl⟩; exact u.2
      rw [Measure.restrict_restrict_of_subset hsub_I] at hmp
      rw [hmp]
      refine setIntegral_congr_fun hE_open_meas fun u _ ↦ ?_
      simp [gR, Set.projIcc_val]
    have h_hasDeriv : ∀ x ∈ S,
        HasDerivWithinAt (P.nthBranchMap n w)
          (derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x) S x := by
      intro x hxS
      have hx_open : x ∈ P.nthOpenInterval n w := hS_sub hxS
      have hnhds : P.nthInterval n w ∈ 𝓝 x :=
        Filter.mem_of_superset (Ioo_mem_nhds hx_open.1 hx_open.2) Ioo_subset_Icc_self
      rw [derivWithin_of_mem_nhds hnhds]
      exact (((P.contDiffOn_nthBranchMap n w).contDiffAt hnhds).differentiableAt
        two_ne_zero).hasDerivAt.hasDerivWithinAt
    have h_inj : Set.InjOn (P.nthBranchMap n w) S :=
      (P.bijOn_nthBranchMap n w).injOn.mono (hS_sub.trans Ioo_subset_Icc_self)
    rw [hlhs_R, integral_image_eq_integral_abs_deriv_smul hS_meas h_hasDeriv h_inj gR]
    have hrhs_R : ∫ x in O_sub w ∩ T^[n] ⁻¹' E_open, f x = ∫ x in S, fR x := by
      have hmp := unitInterval.measurePreserving_coe.setIntegral_image_emb
        unitInterval.measurableEmbedding_coe fR (O_sub w ∩ T^[n] ⁻¹' E_open)
      have hsub_I : S ⊆ Set.Icc (0 : ℝ) 1 :=
        hS_sub.trans (P.nthOpenInterval_subset_unitInterval n w)
      rw [Measure.restrict_restrict_of_subset hsub_I] at hmp
      rw [hmp]
      refine setIntegral_congr_fun
        ((hO_meas w).inter (hE_open_meas.preimage (P.measurable.iterate n))) fun u _ ↦ ?_
      simp [fR, Set.projIcc_val]
    rw [hrhs_R]
    refine setIntegral_congr_fun hS_meas fun x hxS ↦ ?_
    have hx_cl : x ∈ P.nthInterval n w := Ioo_subset_Icc_self (hS_sub hxS)
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := P.nthInterval_subset_unitInterval n w hx_cl
    have hgx01 : P.nthBranchMap n w x ∈ Set.Icc (0 : ℝ) 1 :=
      (P.bijOn_nthBranchMap n w).mapsTo hx_cl
    have hproj_x : Set.projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hx01⟩ :=
      Set.projIcc_of_mem zero_le_one hx01
    have hproj_gx : Set.projIcc (0 : ℝ) 1 zero_le_one (P.nthBranchMap n w x) =
        ⟨P.nthBranchMap n w x, hgx01⟩ :=
      Set.projIcc_of_mem zero_le_one hgx01
    have hinv_x : P.nthInvBranch n w ⟨P.nthBranchMap n w x, hgx01⟩ = ⟨x, hx01⟩ :=
      Subtype.ext (P.nthInvBranch_nthBranchMap n w hx_cl)
    have hd_ne : |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) x| ≠ 0 :=
      abs_ne_zero.mpr (P.derivWithin_nthBranchMap_ne_zero n w hx_cl)
    simp only [gR, fR, hproj_x, hproj_gx, term, smul_eq_mul, hinv_x, nthInvJac]
    rw [mul_comm (f ⟨x, hx01⟩), ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
  rw [h_interchange]
  simp_rw [h_branch]
  have hf_int_all : Integrable f volume :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  have h_disj : Pairwise fun w₁ w₂ : Fin n → ι ↦
      Disjoint (O_sub w₁ ∩ T^[n] ⁻¹' E) (O_sub w₂ ∩ T^[n] ⁻¹' E) := by
    intro w₁ w₂ hw
    exact ((P.pairwise_disjoint_nthOpenInterval n hw).preimage Subtype.val).mono
      inter_subset_left inter_subset_left
  have h_meas_inter : ∀ w : Fin n → ι, MeasurableSet (O_sub w ∩ T^[n] ⁻¹' E) :=
    fun w ↦ (hO_meas w).inter (hE.preimage (P.measurable.iterate n))
  rw [← integral_iUnion h_meas_inter h_disj hf_int_all.integrableOn]
  refine setIntegral_congr_set ?_
  set U_all : Set unitInterval := ⋃ w : Fin n → ι, O_sub w
  have hUc_null : volume U_allᶜ = 0 := by
    have h_img : (Subtype.val : unitInterval → ℝ) '' U_allᶜ ⊆
        Set.Icc (0 : ℝ) 1 \ ⋃ w : Fin n → ι, P.nthOpenInterval n w := by
      rintro z ⟨x, hx, rfl⟩
      exact ⟨x.2, fun hmem ↦ hx (by
        rcases Set.mem_iUnion.mp hmem with ⟨w, hxw⟩
        exact Set.mem_iUnion.mpr ⟨w, hxw⟩)⟩
    have h_cnt_img := (P.countable_sdiff_iUnion_nthOpenInterval n).mono h_img
    have : Countable ((Subtype.val : unitInterval → ℝ) '' U_allᶜ) := h_cnt_img.to_subtype
    have : Countable ↥U_allᶜ :=
      Function.Injective.countable (f := fun z : ↥U_allᶜ ↦
        (⟨(z.1 : ℝ), ⟨z.1, z.2, rfl⟩⟩ : (Subtype.val : unitInterval → ℝ) '' U_allᶜ))
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    exact (Set.to_countable U_allᶜ).measure_zero volume
  have h_iUnion_eq : (⋃ w : Fin n → ι, O_sub w ∩ T^[n] ⁻¹' E) = U_all ∩ T^[n] ⁻¹' E := by
    ext x; simp [U_all]
  rw [h_iUnion_eq, ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hemp2 : (U_all ∩ T^[n] ⁻¹' E) \ T^[n] ⁻¹' E = ∅ := by ext x; simp
    rw [hemp2, measure_empty]
  · have hsub_diff : (T^[n] ⁻¹' E) \ (U_all ∩ T^[n] ⁻¹' E) ⊆ U_allᶜ := by
      intro x ⟨hxE, hxnot⟩ hU
      exact hxnot ⟨hU, hxE⟩
    exact measure_mono_null hsub_diff hUc_null

/-- Global integral preservation of `P.nthTransferOp n`:
`∫ y, P.nthTransferOp n f y = ∫ x, f x`. -/
theorem integral_nthTransferOp [Countable ι] (n : ℕ) {f : unitInterval → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ x, |f x| ≤ B) :
    ∫ y, P.nthTransferOp n f y = ∫ x, f x := by
  simpa using P.setIntegral_nthTransferOp n hf_meas hf_bdd MeasurableSet.univ

/-- Global integral of `P.nthTransferOp n 1` equals `1`. -/
theorem integral_nthTransferOp_one [Countable ι] (n : ℕ) :
    ∫ y, P.nthTransferOp n (fun _ ↦ 1) y = 1 := by
  rw [P.integral_nthTransferOp n measurable_const (B := 1) (fun _ ↦ by simp)]
  simp

/-- Change-of-variables / duality identity for iterates `(P.transferOp)^[n]`. -/
theorem setIntegral_iterate_transferOp [Countable ι] (n : ℕ) {f : unitInterval → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ x, |f x| ≤ B)
    {E : Set unitInterval} (hE : MeasurableSet E) :
    ∫ y in E, (P.transferOp)^[n] f y = ∫ x in T^[n] ⁻¹' E, f x := by
  rw [P.iterate_transferOp_eq_nthTransferOp n hf_bdd]
  exact P.setIntegral_nthTransferOp n hf_meas hf_bdd hE


/-- Definitional unfolding of `P.nthInvJac`. -/
theorem nthInvJac_apply (n : ℕ) (w : Fin n → ι) (y : unitInterval) :
    P.nthInvJac n w y =
      |derivWithin (P.nthBranchMap n w) (P.nthInterval n w) (P.nthInvBranch n w y)|⁻¹ :=
  rfl

/-- Synonym `branchJacobian` for `nthInvJac` (inverse-Jacobian branch weight). -/
@[nolint defsWithUnderscore]
noncomputable abbrev branchJacobian (n : ℕ) (w : Fin n → ι) (y : unitInterval) : ℝ :=
  P.nthInvJac n w y

/-- Definitional unfolding of `P.nthTransferOp`. -/
theorem nthTransferOp_apply (n : ℕ) (f : unitInterval → ℝ) (y : unitInterval) :
    P.nthTransferOp n f y = ∑' w : Fin n → ι, f (P.nthInvBranch n w y) * P.nthInvJac n w y :=
  rfl

/-- Identification of `P.transferOp` with the level-`1` operator `P.nthTransferOp 1`. -/
theorem transferOp_eq_nthTransferOp_one (f : unitInterval → ℝ) :
    P.transferOp f = P.nthTransferOp 1 f := by
  ext y
  rw [transferOp_apply, nthTransferOp_apply]
  let e : ι ≃ (Fin 1 → ι) := (Equiv.funUnique (Fin 1) ι).symm
  rw [← e.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  obtain ⟨hl, hr⟩ := P.nthLeft_one_and_nthRight_one (e i)
  have he0 : e i 0 = i := by simp [e]
  rw [he0] at hl hr
  have hI : Set.Icc (P.leftEnd i) (P.rightEnd i) = P.nthInterval 1 (e i) := by
    rw [P.nthInterval_def, hl, hr]
  have hbr : P.branchMap i = P.nthBranchMap 1 (e i) := by
    ext x; rw [P.nthBranchMap_succ, P.nthBranchMap_zero, he0]
  have hinv : P.invBranch i y = P.nthInvBranch 1 (e i) y := by
    rw [P.nthInvBranch_succ, P.nthInvBranch_zero, he0]
  rw [nthInvJac_apply, hI, hbr, hinv]

end FundamentalPartition

end Papers.arxiv_2610_36292
