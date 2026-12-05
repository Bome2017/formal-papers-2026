module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2607_19067.Dilation
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.TestFunction.Dilation

/-!
# Bounded Dilation Multipliers and Indefinite Krein Metric No-Go

This module establishes the universal bounded-sandwich obstruction for the Bender--Brody--Müller
shift-difference operator `Δ = I - Ŝ` and the self-adjoint dilation closure `D̄` on `L²(ℝ₊)` for
`arXiv:2607.19067v1`. For every bounded Borel symbol `h : ℝ → ℂ`, the metric deformation
`η_h = Δ† h(D̄) Δ` extends to a bounded operator on `L²(ℝ₊)` satisfying `‖η_h‖ ≤ ‖Δ‖² ‖h‖_∞`, yet
annihilates normalized broad slowly varying states `ψ_n(x) = n^{-1/2} χ(x / n)` asymptotically as
`n → ∞`, preventing any bounded inverse or unit-sphere lower bound. Taking `h = \mathrm{sgn}`
yields a bounded self-adjoint operator `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ` that is
indefinite on `𝓓₀ = C_c^∞(0, ∞)`, injective on `L²(ℝ₊)`, and has `0` in its continuous spectrum.

## Main declarations

* `Papers.«arxiv-2607.19067».dilationFunctionalCalculus`,
  `Papers.«arxiv-2607.19067».coeFn_mellinUnitary_dilationFunctionalCalculus`,
  `Papers.«arxiv-2607.19067».norm_dilationFunctionalCalculus_le`: bounded functional calculus
  `h(D̄)` and Mellin multiplier formula `h(2τ)`.
* `Papers.«arxiv-2607.19067».etaSandwich`, `Papers.«arxiv-2607.19067».etaSandwichFun`,
  `Papers.«arxiv-2607.19067».norm_etaSandwich_le`: metric sandwich `η_h = Δ† h(D̄) Δ` and bound
  `‖η_h‖ ≤ ‖Δ‖² ‖h‖_∞`.
* `Papers.«arxiv-2607.19067».unitBump12`, `Papers.«arxiv-2607.19067».broadState`,
  `Papers.«arxiv-2607.19067».norm_broadState`,
  `Papers.«arxiv-2607.19067».tendsto_norm_shiftDiff_broadState`,
  `Papers.«arxiv-2607.19067».tendsto_norm_etaSandwich_broadState`: normalized smooth bump in
  `(1, 2)` and dilated broad states `ψ_n(x) = n^{-1/2} χ(x / n)` with `‖Δ ψ_n‖, ‖η_h ψ_n‖ → 0`.
* `Papers.«arxiv-2607.19067».not_bddBelow_unitSphere_etaSandwich`,
  `Papers.«arxiv-2607.19067».not_exists_leftInverse_etaSandwich`,
  `Papers.«arxiv-2607.19067».not_isUnit_etaSandwich`,
  `Papers.«arxiv-2607.19067».zero_mem_spectrum_etaSandwich`,
  `Papers.«arxiv-2607.19067».not_isUnit_etaSandwichFun`: non-coercivity and non-invertibility of
  every bounded measurable multiplier sandwich `η_h`.
* `Papers.«arxiv-2607.19067».sgnBorelSymbol`, `Papers.«arxiv-2607.19067».sgnDilation`,
  `Papers.«arxiv-2607.19067».etaSgn`, `Papers.«arxiv-2607.19067».isSelfAdjoint_etaSgn`,
  `Papers.«arxiv-2607.19067».sgnDilation_comp_self`,
  `Papers.«arxiv-2607.19067».indefinite_etaSgn_testDomain`,
  `Papers.«arxiv-2607.19067».ker_etaSgn`,
  `Papers.«arxiv-2607.19067».zero_mem_continuousSpectrum_etaSgn`: self-adjointness, involution,
  indefiniteness on `𝓓₀`, trivial kernel, and `0 ∈ σ_{\mathrm{cont}}(η_{\mathrm{sgn}})`.

## Source correspondence

* Bounded dilation functional calculus and metric sandwich (`main.tex` `eq:bounded-sandwich`,
  L135--140, L158--164; `supp.tex` `eq:S-sandwich`, L172--184): `dilationFunctionalCalculus`,
  `coeFn_mellinUnitary_dilationFunctionalCalculus`, `norm_dilationFunctionalCalculus_le`,
  `etaSandwich`, `etaSandwichFun`, `norm_etaSandwich_apply_le`, `norm_etaSandwich_le`,
  `norm_etaSandwichFun_le`.
* Broad slowly varying test states and Theorem S3 (`main.tex` L148--167, `eq:wide-state`,
  `eq:no-repair`; `supp.tex` `thm:S-sandwich`, L185--199): `unitBump12`,
  `tsupport_unitBump12_subset`, `norm_unitBump12`, `broadState`, `norm_broadState`,
  `tendsto_norm_shiftDiff_broadState`, `tendsto_norm_etaSandwich_broadState`,
  `not_bddBelow_unitSphere_etaSandwich`, `not_coercive_norm_etaSandwich`,
  `not_exists_leftInverse_etaSandwich`, `not_isUnit_etaSandwich`, `zero_mem_spectrum_etaSandwich`,
  `not_bddBelow_unitSphere_etaSandwichFun`, `not_exists_leftInverse_etaSandwichFun`,
  `not_isUnit_etaSandwichFun`, `zero_mem_spectrum_etaSandwichFun`.
* Indefinite Krein metric and Corollary S4 (`main.tex` L169--174; `supp.tex` `cor:S-indefinite`,
  L201--212): `sgnBorelSymbol`, `sgnDilation`, `etaSgn`, `isSelfAdjoint_sgnDilation`,
  `isSelfAdjoint_etaSgn`, `sgnDilation_comp_self`, `exists_testDomain_re_inner_etaSgn_pos`,
  `exists_testDomain_re_inner_etaSgn_neg`, `indefinite_etaSgn_testDomain`, `indefinite_etaSgn`,
  `ker_etaSgn`, `zero_notMem_pointSpectrum_etaSgn`, `zero_mem_continuousSpectrum_etaSgn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace Distributions ENNReal NNReal Topology ContDiff

/-! ### 1. Bounded functional calculus `h(D̄)` and metric sandwich `η_h = Δ† h(D̄) Δ` -/

/-- Bounded Borel functional calculus `h(D̄)` of the self-adjoint dilation closure `D̄` on
`L²(ℝ₊)`, defined by integrating `h` against the spectral projection-valued measure of `D̄`. -/
def dilationFunctionalCalculus (h : TauCeti.BoundedBorelFunction ℝ) :
    HalfLineL2 →L[ℂ] HalfLineL2 :=
  (dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure).integral h

theorem dilationFunctionalCalculus_def (h : TauCeti.BoundedBorelFunction ℝ) :
    dilationFunctionalCalculus h =
      (dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure).integral h := (rfl)

@[simp] theorem dilationFunctionalCalculus_apply (h : TauCeti.BoundedBorelFunction ℝ)
    (ψ : HalfLineL2) :
    dilationFunctionalCalculus h ψ =
      (dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure).integral h ψ := (rfl)

/-- Unitary Mellin intertwining for `h(D̄)` with spectral integration against `mulRealLpPVM` for
`τ ↦ 2τ` on `L²(ℝ)`. -/
theorem mellinUnitary_dilationFunctionalCalculus (h : TauCeti.BoundedBorelFunction ℝ)
    (ψ : HalfLineL2) :
    mellinUnitary (dilationFunctionalCalculus h ψ) =
      (MeasureTheory.mulRealLpPVM (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ)
        (measurable_const.mul measurable_id)).integral h (mellinUnitary ψ) := by
  rw [dilationFunctionalCalculus_apply, realSpectralPVM_dilationClosure,
    TauCeti.ProjValMeasure.integral_unitaryConj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, mellinUnitary.apply_symm_apply]

/-- In Mellin spectral coordinates on `L²(ℝ)`, the bounded functional calculus `h(D̄)` acts as
pointwise multiplication by `τ ↦ h(2τ)`. -/
theorem coeFn_mellinUnitary_dilationFunctionalCalculus (h : TauCeti.BoundedBorelFunction ℝ)
    (ψ : HalfLineL2) :
    (mellinUnitary (dilationFunctionalCalculus h ψ) : ℝ → ℂ) =ᵐ[volume]
      fun τ : ℝ ↦ h (2 * τ) * (mellinUnitary ψ : ℝ → ℂ) τ := by
  rw [mellinUnitary_dilationFunctionalCalculus]
  exact MeasureTheory.coeFn_mulRealLpPVM_integral (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ)
    (measurable_const.mul measurable_id) h (mellinUnitary ψ)

/-- Operator-norm bound `‖h(D̄)‖ ≤ ‖h‖_∞` for the bounded Borel functional calculus of `D̄`. -/
theorem norm_dilationFunctionalCalculus_le (h : TauCeti.BoundedBorelFunction ℝ) :
    ‖dilationFunctionalCalculus h‖ ≤ ‖h‖ := by
  rw [dilationFunctionalCalculus_def]
  exact TauCeti.ProjValMeasure.norm_integral_le _ (norm_nonneg h)
    (TauCeti.BoundedBorelFunction.norm_coe_le_norm h)

/-- The bounded functional calculus of `D̄` maps self-adjoint Borel symbols to self-adjoint
bounded operators on `L²(ℝ₊)`. -/
theorem isSelfAdjoint_dilationFunctionalCalculus {h : TauCeti.BoundedBorelFunction ℝ}
    (hh : IsSelfAdjoint h) : IsSelfAdjoint (dilationFunctionalCalculus h) := by
  rw [dilationFunctionalCalculus_def]
  exact hh.map (dilationClosure.realSpectralPVM isSelfAdjoint_dilationClosure).integral

/-- Bounded metric sandwich `η_h = Δ† h(D̄) Δ` on `L²(ℝ₊)` associated with a bounded Borel symbol
`h : ℝ → ℂ` of the dilation generator. -/
def etaSandwich (h : TauCeti.BoundedBorelFunction ℝ) : HalfLineL2 →L[ℂ] HalfLineL2 :=
  shiftDiff.adjoint.comp ((dilationFunctionalCalculus h).comp shiftDiff)

theorem etaSandwich_def (h : TauCeti.BoundedBorelFunction ℝ) :
    etaSandwich h = shiftDiff.adjoint.comp ((dilationFunctionalCalculus h).comp shiftDiff) :=
  (rfl)

@[simp] theorem etaSandwich_apply (h : TauCeti.BoundedBorelFunction ℝ) (ψ : HalfLineL2) :
    etaSandwich h ψ = shiftDiff.adjoint (dilationFunctionalCalculus h (shiftDiff ψ)) := (rfl)

/-- Evaluating `etaSandwich` at `1` recovers the natural metric `η₀ = Δ† Δ`. -/
theorem etaSandwich_one : etaSandwich 1 = bbmMetricOp := by
  rw [etaSandwich_def, bbmMetricOp_def, dilationFunctionalCalculus_def, map_one]; rfl

/-- If `h` is a self-adjoint bounded Borel symbol, then `η_h = Δ† h(D̄) Δ` is self-adjoint on
`L²(ℝ₊)`. -/
theorem isSelfAdjoint_etaSandwich {h : TauCeti.BoundedBorelFunction ℝ} (hh : IsSelfAdjoint h) :
    IsSelfAdjoint (etaSandwich h) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', etaSandwich_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    (ContinuousLinearMap.isSelfAdjoint_iff').1 (isSelfAdjoint_dilationFunctionalCalculus hh)]
  rfl

/-- Pointwise operator-norm estimate `‖η_h ψ‖ ≤ ‖Δ†‖ ‖h(D̄)‖ ‖Δ ψ‖` on `L²(ℝ₊)`. -/
theorem norm_etaSandwich_apply_le (h : TauCeti.BoundedBorelFunction ℝ) (ψ : HalfLineL2) :
    ‖etaSandwich h ψ‖ ≤
      ‖shiftDiff.adjoint‖ * ‖dilationFunctionalCalculus h‖ * ‖shiftDiff ψ‖ := by
  rw [etaSandwich_apply]
  calc
    ‖shiftDiff.adjoint (dilationFunctionalCalculus h (shiftDiff ψ))‖
      ≤ ‖shiftDiff.adjoint‖ * ‖dilationFunctionalCalculus h (shiftDiff ψ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖shiftDiff.adjoint‖ * (‖dilationFunctionalCalculus h‖ * ‖shiftDiff ψ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖shiftDiff.adjoint‖ * ‖dilationFunctionalCalculus h‖ * ‖shiftDiff ψ‖ := by ring

/-- Operator-norm bound `‖η_h‖ ≤ ‖Δ‖² ‖h‖_∞` on `L²(ℝ₊)`. -/
theorem norm_etaSandwich_le (h : TauCeti.BoundedBorelFunction ℝ) :
    ‖etaSandwich h‖ ≤ ‖shiftDiff‖ ^ 2 * ‖h‖ := by
  rw [etaSandwich_def]
  calc
    ‖shiftDiff.adjoint.comp ((dilationFunctionalCalculus h).comp shiftDiff)‖
      ≤ ‖shiftDiff.adjoint‖ * ‖(dilationFunctionalCalculus h).comp shiftDiff‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖shiftDiff.adjoint‖ * (‖dilationFunctionalCalculus h‖ * ‖shiftDiff‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖shiftDiff‖ * (‖dilationFunctionalCalculus h‖ * ‖shiftDiff‖) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, norm_star]
    _ = ‖shiftDiff‖ ^ 2 * ‖dilationFunctionalCalculus h‖ := by ring
    _ ≤ ‖shiftDiff‖ ^ 2 * ‖h‖ :=
        mul_le_mul_of_nonneg_left (norm_dilationFunctionalCalculus_le h) (sq_nonneg _)

/-- Bounded metric sandwich `η_h = Δ† h(D̄) Δ` directly for a measurable bounded function
`h : ℝ → ℂ`. -/
def etaSandwichFun (h : ℝ → ℂ) (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖h t‖ ≤ M) : HalfLineL2 →L[ℂ] HalfLineL2 :=
  etaSandwich (TauCeti.BoundedBorelFunction.ofFunction h hh_meas hh_bdd)

theorem etaSandwichFun_def (h : ℝ → ℂ) (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖h t‖ ≤ M) :
    etaSandwichFun h hh_meas hh_bdd =
      etaSandwich (TauCeti.BoundedBorelFunction.ofFunction h hh_meas hh_bdd) := (rfl)

@[simp] theorem etaSandwichFun_apply (h : ℝ → ℂ) (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖h t‖ ≤ M) (ψ : HalfLineL2) :
    etaSandwichFun h hh_meas hh_bdd ψ =
      etaSandwich (TauCeti.BoundedBorelFunction.ofFunction h hh_meas hh_bdd) ψ := (rfl)

/-- Operator-norm bound `‖η_h‖ ≤ ‖Δ‖² M` for any measurable `h : ℝ → ℂ` uniformly bounded by
`M ≥ 0`. -/
theorem norm_etaSandwichFun_le (h : ℝ → ℂ) (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M)
    (hh_le : ∀ t : ℝ, ‖h t‖ ≤ M) :
    ‖etaSandwichFun h hh_meas ⟨M, hM, hh_le⟩‖ ≤ ‖shiftDiff‖ ^ 2 * M := by
  rw [etaSandwichFun_def]
  refine (norm_etaSandwich_le _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [TauCeti.BoundedBorelFunction.norm_le hM]
  intro t; rw [TauCeti.BoundedBorelFunction.ofFunction_apply]; exact hh_le t

/-! ### 2. Broad slowly varying states `ψ_n(x) = n^{-1/2} χ(x / n)` and bounded-sandwich no-go -/

private def rawBump12Base : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem tsupport_rawBump12Base_subset :
    tsupport (rawBump12Base : ℝ → ℝ) ⊆ Set.Ioo (1 : ℝ) 2 := by
  rw [rawBump12Base.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  change -(1 / 4 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 1 / 4 at hx
  exact ⟨by linarith, by linarith⟩

private def rawBump12Test : TestDomain where
  toFun x := (rawBump12Base x : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp rawBump12Base.contDiff
  hasCompactSupport' := rawBump12Base.hasCompactSupport.comp_left Complex.ofReal_zero
  tsupport_subset' := by
    rw [coe_posHalfLineOpens]
    exact (closure_minimal (fun x hx ↦ subset_tsupport (rawBump12Base : ℝ → ℝ)
      (Complex.ofReal_eq_zero.not.mp (Function.mem_support.mp hx)))
      (isClosed_tsupport (rawBump12Base : ℝ → ℝ))).trans
      (tsupport_rawBump12Base_subset.trans fun x hx ↦ Set.mem_Ioi.2 (lt_trans zero_lt_one hx.1))

private theorem norm_rawBump12Test_ne_zero : ‖testDomainToL2 rawBump12Test‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  intro hzero
  have hfn := testDomainToL2_injective (hzero.trans (map_zero testDomainToL2).symm)
  have hval : rawBump12Test (3 / 2 : ℝ) = 0 := by rw [hfn]; rfl
  have hone : rawBump12Base (3 / 2 : ℝ) = 1 :=
    rawBump12Base.one_of_mem_closedBall (Metric.mem_closedBall_self rawBump12Base.rIn_pos.le)
  change (rawBump12Base (3 / 2 : ℝ) : ℂ) = 0 at hval
  rw [hone, Complex.ofReal_one] at hval
  exact one_ne_zero hval

/-- Normalized smooth bump function `χ ∈ C_c^∞(0, ∞)` supported inside `(1, 2)` with unit
`L²(ℝ₊)` norm. -/
def unitBump12 : TestDomain :=
  ((‖testDomainToL2 rawBump12Test‖⁻¹ : ℝ) : ℂ) • rawBump12Test

private theorem unitBump12_def :
    unitBump12 = ((‖testDomainToL2 rawBump12Test‖⁻¹ : ℝ) : ℂ) • rawBump12Test := (rfl)

/-- The topological support of `unitBump12` is contained in the open interval `(1, 2)`. -/
theorem tsupport_unitBump12_subset : tsupport (unitBump12 : ℝ → ℂ) ⊆ Set.Ioo (1 : ℝ) 2 := by
  refine (closure_minimal (fun x hx ↦ subset_tsupport (rawBump12Base : ℝ → ℝ) ?_)
    (isClosed_tsupport (rawBump12Base : ℝ → ℝ))).trans tsupport_rawBump12Base_subset
  intro h0
  apply Function.mem_support.mp hx
  change ((‖testDomainToL2 rawBump12Test‖⁻¹ : ℝ) : ℂ) * (rawBump12Base x : ℂ) = 0
  simp [h0]

/-- `unitBump12` has unit norm in `L²(ℝ₊)`. -/
@[simp] theorem norm_unitBump12 : ‖testDomainToL2 unitBump12‖ = 1 := by
  rw [unitBump12_def, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ norm_rawBump12Test_ne_zero]

private theorem unitBump12_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo (1 : ℝ) 2) :
    unitBump12 x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (tsupport_unitBump12_subset hmem)

private theorem mapsTo_nat_smul_posHalfLineOpens {n : ℕ} (hn : 0 < n) :
    MapsTo (fun x : ℝ ↦ (n : ℝ) • x) posHalfLineOpens posHalfLineOpens := by
  intro x hx
  simp only [coe_posHalfLineOpens, Set.mem_Ioi, smul_eq_mul] at hx ⊢
  exact mul_pos (Nat.cast_pos.mpr hn) hx

/-- Broad slowly varying test state `ψ_n(x) = n^{-1/2} χ(x / n)` in `C_c^∞(0, ∞)` for `n > 0`. -/
def broadState (n : ℕ) (hn : 0 < n) : TestDomain :=
  (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
    TauCeti.dilateTestFunction (Nat.cast_pos.mpr hn).ne' (mapsTo_nat_smul_posHalfLineOpens hn)
      unitBump12

@[simp] theorem broadState_apply (n : ℕ) (hn : 0 < n) (x : ℝ) :
    broadState n hn x = ((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • unitBump12 (x / (n : ℝ)) := by
  change (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    TauCeti.dilateTestFunction (Nat.cast_pos.mpr hn).ne'
      (mapsTo_nat_smul_posHalfLineOpens hn) unitBump12 x = _
  rw [TauCeti.dilateTestFunction_apply]
  simp only [smul_eq_mul, Complex.real_smul, inv_mul_eq_div]

theorem coe_broadState_def (n : ℕ) (hn : 0 < n) :
    (broadState n hn : ℝ → ℂ) =
      fun x : ℝ ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) • unitBump12 (x / (n : ℝ)) := by
  ext x; exact broadState_apply n hn x

private theorem integral_Ioi_norm_sq_testDomain (ψ : TestDomain) :
    ∫ x in Set.Ioi (0 : ℝ), ‖ψ x‖ ^ 2 = ∫ x : ℝ, ‖ψ x‖ ^ 2 := by
  rw [← integral_indicator measurableSet_Ioi]
  congr 1; ext x
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · exact Set.indicator_of_mem hx _
  · have hx' : x ∈ (posHalfLineOpens : Set ℝ)ᶜ := by rw [coe_posHalfLineOpens]; exact hx
    have h0 : ψ x = 0 := ψ.zero_on_compl hx'
    simp [Set.indicator_of_notMem hx, h0]

private theorem rpow_neg_half_sq {r : ℝ} (hr : 0 < r) : (r ^ (-(1 / 2 : ℝ))) ^ 2 = r⁻¹ := by
  rw [sq, ← Real.rpow_add hr, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]

/-- Every dilated broad test state `ψ_n` (`n > 0`) has unit norm in `L²(ℝ₊)`. -/
@[simp] theorem norm_broadState {n : ℕ} (hn : 0 < n) :
    ‖testDomainToL2 (broadState n hn)‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ‖testDomainToL2 (broadState n hn)‖ ^ 2 = 1 := by
    rw [norm_testDomainToL2_sq, integral_Ioi_norm_sq_testDomain]
    have hfun : (fun x : ℝ ↦ ‖broadState n hn x‖ ^ 2) =
        fun x : ℝ ↦ (n : ℝ)⁻¹ * ‖unitBump12 (x / (n : ℝ))‖ ^ 2 := by
      ext x
      rw [broadState_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        mul_pow, rpow_neg_half_sq hn_pos]
    rw [hfun, integral_const_mul, Measure.integral_comp_div (fun u : ℝ ↦ ‖unitBump12 u‖ ^ 2) n,
      abs_of_pos hn_pos, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul,
      ← integral_Ioi_norm_sq_testDomain, ← norm_testDomainToL2_sq, norm_unitBump12, one_pow]
  nlinarith [norm_nonneg (testDomainToL2 (broadState n hn))]

private theorem exists_lipschitzWith_unitBump12 :
    ∃ L : ℝ≥0, LipschitzWith L (unitBump12 : ℝ → ℂ) := by
  have hderiv_cont : Continuous (deriv (unitBump12 : ℝ → ℂ)) :=
    (contDiff_infty_iff_deriv.mp unitBump12.contDiff).2.continuous
  have hderiv_cs : HasCompactSupport (deriv (unitBump12 : ℝ → ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact unitBump12.hasCompactSupport
      fun x hx ↦ ?_
    by_contra hnot
    exact hx ((notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq.trans (deriv_const x (0 : ℂ)))
  obtain ⟨C, hC⟩ := hderiv_cont.bounded_above_of_compact_support hderiv_cs
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨L, ?_⟩
  rw [← lipschitzOnWith_univ]
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ ↦ (contDiff_infty_iff_deriv.mp unitBump12.contDiff).1.differentiableAt)
    (fun x _ ↦ ?_) convex_univ
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC x).trans (le_max_left C 0)

private theorem norm_shiftDiff_broadState_sq_eq {n : ℕ} (hn : 0 < n) :
    ‖shiftDiff (testDomainToL2 (broadState n hn))‖ ^ 2 =
      ∫ u : ℝ, ‖unitBump12 u - unitBump12 (u - (n : ℝ)⁻¹)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← testDomainToL2_testShiftDiff, norm_testDomainToL2_sq, integral_Ioi_norm_sq_testDomain]
  have hpt : (fun x : ℝ ↦ ‖testShiftDiff (broadState n hn) x‖ ^ 2) =
      fun x : ℝ ↦ (n : ℝ)⁻¹ * ‖unitBump12 (x / (n : ℝ)) -
        unitBump12 (x / (n : ℝ) - (n : ℝ)⁻¹)‖ ^ 2 := by
    ext x
    rw [testShiftDiff_apply, shiftDiffFun_apply, ← testRightShift_apply, testRightShift_eq_sub,
      broadState_apply, broadState_apply, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), mul_pow, rpow_neg_half_sq hn_pos,
      sub_div, one_div]
  rw [hpt, integral_const_mul,
    Measure.integral_comp_div (fun u : ℝ ↦ ‖unitBump12 u - unitBump12 (u - (n : ℝ)⁻¹)‖ ^ 2) n,
    abs_of_pos hn_pos, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Translation continuity on broad states: `‖Δ ψ_{n+1}‖_{L²(ℝ₊)} → 0` as `n → ∞`. -/
theorem tendsto_norm_shiftDiff_broadState :
    Tendsto (fun n : ℕ ↦ ‖shiftDiff (testDomainToL2 (broadState (n + 1) (Nat.succ_pos n)))‖)
      atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_unitBump12
  have hsq_le (n : ℕ) :
      ‖shiftDiff (testDomainToL2 (broadState (n + 1) (Nat.succ_pos n)))‖ ^ 2 ≤
        3 * ((L : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
    set r : ℝ := (n : ℝ) + 1
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hcast : ((n + 1 : ℕ) : ℝ) = r := by push_cast; rfl
    rw [norm_shiftDiff_broadState_sq_eq (Nat.succ_pos n), hcast]
    let g : ℝ → ℝ := fun u ↦ ‖unitBump12 u - unitBump12 (u - r⁻¹)‖ ^ 2
    have hg_cont : Continuous g :=
      ((unitBump12.continuous.sub (unitBump12.continuous.comp
        (continuous_id.sub continuous_const))).norm).pow 2
    have hg_supp : ∀ u ∉ Set.Icc (0 : ℝ) 3, g u = 0 := by
      intro u hu
      have hr_inv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
      have hu1 : u ∉ Set.Ioo (1 : ℝ) 2 := fun hmem ↦
        hu ⟨le_trans zero_le_one hmem.1.le, le_trans hmem.2.le (by norm_num)⟩
      have hu2 : u - r⁻¹ ∉ Set.Ioo (1 : ℝ) 2 := fun hmem ↦
        hu ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      dsimp [g]
      rw [unitBump12_eq_zero_of_notMem_Ioo hu1, unitBump12_eq_zero_of_notMem_Ioo hu2, sub_self,
        norm_zero, zero_pow two_ne_zero]
    have hg_ind : g = (Set.Icc (0 : ℝ) 3).indicator g := by
      ext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 3
      · exact (Set.indicator_of_mem hu g).symm
      · rw [Set.indicator_of_notMem hu, hg_supp u hu]
    have hg_bound (u : ℝ) : g u ≤ ((L : ℝ) / r) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [← dist_eq_norm]
      refine (hL.dist_le_mul u (u - r⁻¹)).trans_eq ?_
      rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (inv_pos.mpr hr_pos), div_eq_mul_inv]
    change ∫ u : ℝ, g u ≤ 3 * ((L : ℝ) / r) ^ 2
    rw [hg_ind, integral_indicator measurableSet_Icc]
    calc
      ∫ u in Set.Icc (0 : ℝ) 3, g u
        ≤ ∫ _ in Set.Icc (0 : ℝ) 3, ((L : ℝ) / r) ^ 2 :=
          setIntegral_mono_on hg_cont.integrableOn_Icc (integrableOn_const (by simp))
            measurableSet_Icc fun u _ ↦ hg_bound u
      _ = 3 * ((L : ℝ) / r) ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc]; norm_num
  have hlim_rhs : Tendsto (fun n : ℕ ↦ Real.sqrt (3 * ((L : ℝ) / ((n : ℝ) + 1)) ^ 2))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (L : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 : Real.sqrt (3 * (0 : ℝ) ^ 2) = 0 := by norm_num
    rw [← h0]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hdiv.pow 2))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_rhs
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (hsq_le n)

/-- Universal decay of bounded dilation sandwiches on broad states: `‖η_h ψ_{n+1}‖ → 0` as
`n → ∞` for every bounded Borel symbol `h`. -/
theorem tendsto_norm_etaSandwich_broadState (h : TauCeti.BoundedBorelFunction ℝ) :
    Tendsto (fun n : ℕ ↦ ‖etaSandwich h (testDomainToL2 (broadState (n + 1) (Nat.succ_pos n)))‖)
      atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun n : ℕ ↦ ‖shiftDiff.adjoint‖ * ‖dilationFunctionalCalculus h‖ *
        ‖shiftDiff (testDomainToL2 (broadState (n + 1) (Nat.succ_pos n)))‖)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_norm_shiftDiff_broadState
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_etaSandwich_apply_le h _) hlim

/-- No bounded Borel multiplier sandwich `η_h = Δ† h(D̄) Δ` is bounded below by a positive
constant on the unit sphere of `L²(ℝ₊)`. -/
theorem not_bddBelow_unitSphere_etaSandwich (h : TauCeti.BoundedBorelFunction ℝ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ψ : HalfLineL2, ‖ψ‖ = 1 → c ≤ ‖etaSandwich h ψ‖ := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_norm_etaSandwich_broadState h)).2 c hc).exists
  exact not_le_of_gt hn (hbound _ (norm_broadState (Nat.succ_pos n)))

/-- Homogeneous form of non-coercivity: there is no `c > 0` satisfying `c ‖ψ‖ ≤ ‖η_h ψ‖` for all
`ψ ∈ L²(ℝ₊)`. -/
theorem not_coercive_norm_etaSandwich (h : TauCeti.BoundedBorelFunction ℝ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ψ : HalfLineL2, c * ‖ψ‖ ≤ ‖etaSandwich h ψ‖ := by
  rintro ⟨c, hc, hbound⟩
  exact not_bddBelow_unitSphere_etaSandwich h ⟨c, hc, fun ψ hψ ↦ by simpa [hψ] using hbound ψ⟩

/-- No bounded Borel multiplier sandwich `η_h = Δ† h(D̄) Δ` admits a bounded left inverse on
`L²(ℝ₊)`. -/
theorem not_exists_leftInverse_etaSandwich (h : TauCeti.BoundedBorelFunction ℝ) :
    ¬ ∃ R : HalfLineL2 →L[ℂ] HalfLineL2,
      R.comp (etaSandwich h) = ContinuousLinearMap.id ℂ HalfLineL2 := by
  rintro ⟨R, hR⟩
  have hle (n : ℕ) : 1 ≤
      ‖R‖ * ‖etaSandwich h (testDomainToL2 (broadState (n + 1) (Nat.succ_pos n)))‖ := by
    set ψ := testDomainToL2 (broadState (n + 1) (Nat.succ_pos n))
    calc
      1 = ‖ψ‖ := (norm_broadState (Nat.succ_pos n)).symm
      _ = ‖R (etaSandwich h ψ)‖ := by
        rw [← ContinuousLinearMap.comp_apply, hR, ContinuousLinearMap.id_apply]
      _ ≤ ‖R‖ * ‖etaSandwich h ψ‖ := ContinuousLinearMap.le_opNorm R _
  have hlim : Tendsto
      (fun n : ℕ ↦ ‖R‖ * ‖etaSandwich h (testDomainToL2 (broadState (n + 1) (Nat.succ_pos n)))‖)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_norm_etaSandwich_broadState h)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle]

/-- Bounded-sandwich no-go: for every bounded Borel symbol `h`, `η_h = Δ† h(D̄) Δ` has no bounded
two-sided inverse on `L²(ℝ₊)`. -/
theorem not_isUnit_etaSandwich (h : TauCeti.BoundedBorelFunction ℝ) :
    ¬ IsUnit (etaSandwich h) := by
  rintro ⟨u, hu⟩
  refine not_exists_leftInverse_etaSandwich h ⟨↑u⁻¹, ?_⟩
  rw [← hu]; exact u.inv_mul

/-- Zero belongs to the spectrum of `η_h = Δ† h(D̄) Δ` for every bounded Borel symbol `h`. -/
theorem zero_mem_spectrum_etaSandwich (h : TauCeti.BoundedBorelFunction ℝ) :
    (0 : ℂ) ∈ _root_.spectrum ℂ (etaSandwich h) := by
  rw [_root_.spectrum.mem_iff, map_zero, zero_sub]
  rintro ⟨u, hu⟩
  exact not_isUnit_etaSandwich h ⟨-u, by simp [hu]⟩

/-- For every bounded measurable function `h : ℝ → ℂ`, `η_h = Δ† h(D̄) Δ` fails to be bounded
below by a positive constant on the unit sphere of `L²(ℝ₊)`. -/
theorem not_bddBelow_unitSphere_etaSandwichFun (h : ℝ → ℂ) (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖h t‖ ≤ M) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ψ : HalfLineL2, ‖ψ‖ = 1 → c ≤ ‖etaSandwichFun h hh_meas hh_bdd ψ‖ := by
  simpa only [etaSandwichFun_def] using
    not_bddBelow_unitSphere_etaSandwich (TauCeti.BoundedBorelFunction.ofFunction h hh_meas hh_bdd)

/-- For every bounded measurable function `h : ℝ → ℂ`, `η_h = Δ† h(D̄) Δ` has no bounded left
inverse on `L²(ℝ₊)`. -/
theorem not_exists_leftInverse_etaSandwichFun (h : ℝ → ℂ) (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖h t‖ ≤ M) :
    ¬ ∃ R : HalfLineL2 →L[ℂ] HalfLineL2,
      R.comp (etaSandwichFun h hh_meas hh_bdd) = ContinuousLinearMap.id ℂ HalfLineL2 := by
  rw [etaSandwichFun_def]; exact not_exists_leftInverse_etaSandwich _

/-- Bounded-sandwich no-go for arbitrary bounded measurable functions `h : ℝ → ℂ`: the bounded
operator `η_h = Δ† h(D̄) Δ` has no bounded inverse on `L²(ℝ₊)`. -/
theorem not_isUnit_etaSandwichFun (h : ℝ → ℂ) (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖h t‖ ≤ M) :
    ¬ IsUnit (etaSandwichFun h hh_meas hh_bdd) := by
  rw [etaSandwichFun_def]; exact not_isUnit_etaSandwich _

/-- Zero lies in the spectrum of `η_h = Δ† h(D̄) Δ` for every bounded measurable `h : ℝ → ℂ`. -/
theorem zero_mem_spectrum_etaSandwichFun (h : ℝ → ℂ) (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖h t‖ ≤ M) :
    (0 : ℂ) ∈ _root_.spectrum ℂ (etaSandwichFun h hh_meas hh_bdd) := by
  rw [etaSandwichFun_def]; exact zero_mem_spectrum_etaSandwich _

/-! ### 3. Indefinite Krein metric `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ` -/

private theorem measurable_realSign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r; rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · simp [Real.sign_of_neg hlt, hlt]
    · simp
    · simp [Real.sign_of_pos hgt, not_lt_of_gt hgt, hgt]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private theorem measurable_complexSign : Measurable (fun t : ℝ ↦ ((Real.sign t : ℝ) : ℂ)) :=
  Complex.measurable_ofReal.comp measurable_realSign

private theorem norm_complexSign_le_one (t : ℝ) : ‖((Real.sign t : ℝ) : ℂ)‖ ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> simp [h]

/-- Bounded Borel symbol wrapping `t ↦ \mathrm{sgn}(t)` as a complex-valued function on `ℝ`. -/
def sgnBorelSymbol : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction (fun t : ℝ ↦ ((Real.sign t : ℝ) : ℂ))
    measurable_complexSign ⟨1, zero_le_one, norm_complexSign_le_one⟩

@[simp] theorem sgnBorelSymbol_apply (t : ℝ) : sgnBorelSymbol t = ((Real.sign t : ℝ) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ t

theorem coe_sgnBorelSymbol_def :
    (sgnBorelSymbol : ℝ → ℂ) = fun t : ℝ ↦ ((Real.sign t : ℝ) : ℂ) := by
  ext t; exact sgnBorelSymbol_apply t

/-- `sgnBorelSymbol` is real-valued, hence self-adjoint in `BoundedBorelFunction ℝ`. -/
theorem isSelfAdjoint_sgnBorelSymbol : IsSelfAdjoint sgnBorelSymbol := by
  rw [IsSelfAdjoint]; ext t; simp

/-- Uniform norm bound `‖sgnBorelSymbol‖ ≤ 1`. -/
theorem norm_sgnBorelSymbol_le_one : ‖sgnBorelSymbol‖ ≤ 1 := by
  rw [TauCeti.BoundedBorelFunction.norm_le zero_le_one]
  intro t; rw [sgnBorelSymbol_apply]; exact norm_complexSign_le_one t

/-- Spectral sign operator `\mathrm{sgn}(D̄)` of the self-adjoint dilation closure on `L²(ℝ₊)`. -/
def sgnDilation : HalfLineL2 →L[ℂ] HalfLineL2 :=
  dilationFunctionalCalculus sgnBorelSymbol

theorem sgnDilation_def : sgnDilation = dilationFunctionalCalculus sgnBorelSymbol := (rfl)

/-- Candidate indefinite Krein metric operator `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ` on
`L²(ℝ₊)`. -/
def etaSgn : HalfLineL2 →L[ℂ] HalfLineL2 :=
  etaSandwich sgnBorelSymbol

theorem etaSgn_def : etaSgn = etaSandwich sgnBorelSymbol := (rfl)

@[simp] theorem etaSgn_apply (ψ : HalfLineL2) :
    etaSgn ψ = shiftDiff.adjoint (sgnDilation (shiftDiff ψ)) := (rfl)

/-- The spectral sign operator `\mathrm{sgn}(D̄)` is self-adjoint on `L²(ℝ₊)`. -/
theorem isSelfAdjoint_sgnDilation : IsSelfAdjoint sgnDilation :=
  sgnDilation_def ▸ isSelfAdjoint_dilationFunctionalCalculus isSelfAdjoint_sgnBorelSymbol

/-- The indefinite metric sandwich `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ` is self-adjoint on
`L²(ℝ₊)`. -/
theorem isSelfAdjoint_etaSgn : IsSelfAdjoint etaSgn :=
  etaSgn_def ▸ isSelfAdjoint_etaSandwich isSelfAdjoint_sgnBorelSymbol

/-- Operator-norm bound `‖\mathrm{sgn}(D̄)‖ ≤ 1` on `L²(ℝ₊)`. -/
theorem norm_sgnDilation_le_one : ‖sgnDilation‖ ≤ 1 :=
  (sgnDilation_def ▸ norm_dilationFunctionalCalculus_le sgnBorelSymbol).trans
    norm_sgnBorelSymbol_le_one

/-- Because `D̄` has purely continuous spectrum (`{0}` has Lebesgue measure zero in Mellin
coordinates), `\mathrm{sgn}(D̄)` is an involution on `L²(ℝ₊)`: `\mathrm{sgn}(D̄)² = I`. -/
theorem sgnDilation_comp_self :
    sgnDilation.comp sgnDilation = ContinuousLinearMap.id ℂ HalfLineL2 := by
  apply ContinuousLinearMap.ext; intro ψ
  apply mellinUnitary.injective
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Lp.ext_iff]
  have h1 := coeFn_mellinUnitary_dilationFunctionalCalculus sgnBorelSymbol (sgnDilation ψ)
  have h2 := coeFn_mellinUnitary_dilationFunctionalCalculus sgnBorelSymbol ψ
  have hne0 : ∀ᵐ τ : ℝ ∂(volume : Measure ℝ), τ ≠ 0 := by
    rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton]
  rw [sgnDilation_def] at h1 ⊢
  filter_upwards [h1, h2, hne0] with τ hτ1 hτ2 hτ0
  rw [hτ1, hτ2, sgnBorelSymbol_apply, ← mul_assoc]
  rcases Real.sign_apply_eq_of_ne_zero (2 * τ) (mul_ne_zero two_ne_zero hτ0) with hs | hs <;>
    simp [hs]

@[simp] theorem sgnDilation_sgnDilation (ψ : HalfLineL2) : sgnDilation (sgnDilation ψ) = ψ :=
  congrFun (congrArg DFunLike.coe sgnDilation_comp_self) ψ

private theorem exists_testDomain_re_inner_etaSgn_near (u : HalfLineL2) (hu_norm : ‖u‖ = 1) :
    ∃ ψ : TestDomain,
      |RCLike.re ⟪testDomainToL2 ψ, etaSgn (testDomainToL2 ψ)⟫_ℂ -
        RCLike.re ⟪u, sgnDilation u⟫_ℂ| < 7 / 9 := by
  obtain ⟨v, hv_mem, hv_dist⟩ :=
    Metric.mem_closure_iff.1 (dense_deltaTestSubmodule u) (1 / 3) (by norm_num)
  obtain ⟨ψ, rfl⟩ := mem_deltaTestSubmodule_iff.1 hv_mem
  rw [dist_comm, dist_eq_norm] at hv_dist
  refine ⟨ψ, ?_⟩
  set w := shiftDiff (testDomainToL2 ψ)
  have hform : ⟪testDomainToL2 ψ, etaSgn (testDomainToL2 ψ)⟫_ℂ = ⟪w, sgnDilation w⟫_ℂ := by
    rw [etaSgn_apply, ContinuousLinearMap.adjoint_inner_right]
  have hsplit : ⟪w, sgnDilation w⟫_ℂ - ⟪u, sgnDilation u⟫_ℂ =
      ⟪w - u, sgnDilation w⟫_ℂ + ⟪u, sgnDilation (w - u)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have hw_le : ‖w‖ ≤ 1 + ‖w - u‖ := by simpa [hu_norm, add_comm] using norm_le_insert' w u
  have hSw : ‖sgnDilation w‖ ≤ 1 + ‖w - u‖ :=
    (ContinuousLinearMap.le_opNorm sgnDilation w).trans
      ((mul_le_of_le_one_left (norm_nonneg w) norm_sgnDilation_le_one).trans hw_le)
  have hSwu : ‖sgnDilation (w - u)‖ ≤ ‖w - u‖ :=
    (ContinuousLinearMap.le_opNorm sgnDilation (w - u)).trans
      (mul_le_of_le_one_left (norm_nonneg _) norm_sgnDilation_le_one)
  have herr : ‖⟪w, sgnDilation w⟫_ℂ - ⟪u, sgnDilation u⟫_ℂ‖ ≤
      ‖w - u‖ * (1 + ‖w - u‖) + 1 * ‖w - u‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hSw (norm_nonneg _))
    · rw [← hu_norm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hSwu (norm_nonneg _))
  have hre : |RCLike.re ⟪w, sgnDilation w⟫_ℂ - RCLike.re ⟪u, sgnDilation u⟫_ℂ| ≤
      ‖⟪w, sgnDilation w⟫_ℂ - ⟪u, sgnDilation u⟫_ℂ‖ := by
    simpa [← map_sub] using Complex.abs_re_le_norm (⟪w, sgnDilation w⟫_ℂ - ⟪u, sgnDilation u⟫_ℂ)
  rw [hform]
  nlinarith [hre, herr, hv_dist, norm_nonneg (w - u)]

private theorem exists_mellin_sgnDilation_eigenvector (a b : ℝ) (hab : b - a = 1) (c : ℂ)
    (hc : ∀ τ ∈ Set.Ioo a b, sgnBorelSymbol (2 * τ) = c) :
    ∃ u : HalfLineL2, ‖u‖ = 1 ∧ sgnDilation u = c • u := by
  have hmeas : (volume : Measure ℝ) (Set.Ioo a b) = 1 := by rw [Real.volume_Ioo, hab]; simp
  have hlt : (volume : Measure ℝ) (Set.Ioo a b) ≠ ⊤ := by simp [hmeas]
  let f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Ioo hlt (1 : ℂ)
  let u : HalfLineL2 := mellinUnitary.symm f
  refine ⟨u, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, norm_indicatorConstLp (by norm_num) (by norm_num),
      Measure.real_def, hmeas]; norm_num
  · apply mellinUnitary.injective
    rw [map_smul, mellinUnitary.apply_symm_apply, sgnDilation_def, Lp.ext_iff]
    have hm := coeFn_mellinUnitary_dilationFunctionalCalculus sgnBorelSymbol u
    have hf : (f : ℝ → ℂ) =ᵐ[volume] (Set.Ioo a b).indicator (fun _ ↦ (1 : ℂ)) :=
      indicatorConstLp_coeFn
    rw [mellinUnitary.apply_symm_apply] at hm
    filter_upwards [hm, Lp.coeFn_smul c f, hf] with τ hτ1 hsmul hτ2
    rw [hτ1, hsmul, Pi.smul_apply, smul_eq_mul, hτ2]
    by_cases hmem : τ ∈ Set.Ioo a b
    · simp [Set.indicator_of_mem hmem, hc τ hmem]
    · simp [Set.indicator_of_notMem hmem]

/-- There exists a test function `ψ ∈ C_c^∞(0, ∞)` on which the quadratic form of
`η_{\mathrm{sgn}}` is strictly positive. -/
theorem exists_testDomain_re_inner_etaSgn_pos :
    ∃ ψ : TestDomain, 0 < RCLike.re ⟪testDomainToL2 ψ, etaSgn (testDomainToL2 ψ)⟫_ℂ := by
  obtain ⟨u, hu_norm, hSu⟩ := exists_mellin_sgnDilation_eigenvector 0 1 (by norm_num) 1
    fun τ hτ ↦ by simp [Real.sign_of_pos (by linarith [hτ.1] : 0 < 2 * τ)]
  obtain ⟨ψ, hψ⟩ := exists_testDomain_re_inner_etaSgn_near u hu_norm
  have hu_re : RCLike.re ⟪u, sgnDilation u⟫_ℂ = 1 := by
    rw [hSu, one_smul, inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  rw [hu_re] at hψ
  exact ⟨ψ, by linarith [(abs_lt.1 hψ).1]⟩

/-- There exists a test function `ψ ∈ C_c^∞(0, ∞)` on which the quadratic form of
`η_{\mathrm{sgn}}` is strictly negative. -/
theorem exists_testDomain_re_inner_etaSgn_neg :
    ∃ ψ : TestDomain, RCLike.re ⟪testDomainToL2 ψ, etaSgn (testDomainToL2 ψ)⟫_ℂ < 0 := by
  obtain ⟨u, hu_norm, hSu⟩ := exists_mellin_sgnDilation_eigenvector (-1) 0 (by norm_num) (-1)
    fun τ hτ ↦ by simp [Real.sign_of_neg (by linarith [hτ.2] : 2 * τ < 0)]
  obtain ⟨ψ, hψ⟩ := exists_testDomain_re_inner_etaSgn_near u hu_norm
  have hu_re : RCLike.re ⟪u, sgnDilation u⟫_ℂ = -1 := by
    rw [hSu, neg_one_smul, inner_neg_right, inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  rw [hu_re] at hψ
  exact ⟨ψ, by linarith [(abs_lt.1 hψ).2]⟩

/-- The quadratic form of `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ` is indefinite on the smooth
test core `𝓓₀ = C_c^∞(0, ∞)`. -/
theorem indefinite_etaSgn_testDomain :
    (∃ ψ : TestDomain, 0 < RCLike.re ⟪testDomainToL2 ψ, etaSgn (testDomainToL2 ψ)⟫_ℂ) ∧
      (∃ ψ : TestDomain, RCLike.re ⟪testDomainToL2 ψ, etaSgn (testDomainToL2 ψ)⟫_ℂ < 0) :=
  ⟨exists_testDomain_re_inner_etaSgn_pos, exists_testDomain_re_inner_etaSgn_neg⟩

/-- The quadratic form of `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ` is indefinite on `L²(ℝ₊)`. -/
theorem indefinite_etaSgn :
    (∃ ψ : HalfLineL2, 0 < RCLike.re ⟪ψ, etaSgn ψ⟫_ℂ) ∧
      (∃ ψ : HalfLineL2, RCLike.re ⟪ψ, etaSgn ψ⟫_ℂ < 0) := by
  obtain ⟨⟨ψ₁, h₁⟩, ⟨ψ₂, h₂⟩⟩ := indefinite_etaSgn_testDomain
  exact ⟨⟨testDomainToL2 ψ₁, h₁⟩, ⟨testDomainToL2 ψ₂, h₂⟩⟩

/-- The indefinite sandwich `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ` has trivial kernel in
`L²(ℝ₊)`. -/
theorem ker_etaSgn : LinearMap.ker etaSgn.toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ψ hψ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, etaSgn_apply] at hψ
  have h1 : sgnDilation (shiftDiff ψ) = 0 := by
    have hmem : sgnDilation (shiftDiff ψ) ∈ LinearMap.ker shiftDiff.adjoint.toLinearMap := hψ
    rwa [ker_shiftDiff_adjoint, Submodule.mem_bot] at hmem
  have h2 : shiftDiff ψ = 0 := by simpa using congrArg sgnDilation h1
  exact shiftDiff_injective (h2.trans (map_zero shiftDiff).symm)

/-- Zero is not an eigenvalue of `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ`. -/
theorem zero_notMem_pointSpectrum_etaSgn :
    (0 : ℂ) ∉ ContinuousLinearMap.pointSpectrum ℂ etaSgn := by
  rw [ContinuousLinearMap.mem_pointSpectrum_iff, zero_smul, sub_zero]
  exact not_not.mpr ker_etaSgn

/-- Zero lies in the spectrum of `η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ`. -/
theorem zero_mem_spectrum_etaSgn : (0 : ℂ) ∈ _root_.spectrum ℂ etaSgn :=
  etaSgn_def ▸ zero_mem_spectrum_etaSandwich sgnBorelSymbol

/-- Zero lies in the continuous spectrum of the self-adjoint indefinite operator
`η_{\mathrm{sgn}} = Δ† \mathrm{sgn}(D̄) Δ`. -/
theorem zero_mem_continuousSpectrum_etaSgn :
    (0 : ℂ) ∈ ContinuousLinearMap.continuousSpectrum ℂ etaSgn := by
  rw [ContinuousLinearMap.continuousSpectrum_eq_spectrum_diff_pointSpectrum_of_isSelfAdjoint
    isSelfAdjoint_etaSgn]
  exact ⟨zero_mem_spectrum_etaSgn, zero_notMem_pointSpectrum_etaSgn⟩

end Papers.arxiv_2607_19067
