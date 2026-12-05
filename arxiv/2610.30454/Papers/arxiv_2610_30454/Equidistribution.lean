module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suki Shergill and JF Williams,
   "Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows",
   arXiv:2610.30454 (v1), https://arxiv.org/abs/2610.30454v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30454.EnergyEquidistribution
public import PaperLib.NumericalAnalysis.FiniteDifference.EquidistributedMesh.OneDim
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse

/-!
# Symmetric Energy, Energy--Dissipation Linkage, and Continuous Monitor Equidistribution

This module formalizes Sections 3.1--3.2 of Shergill and
Williams, *Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows*
(`arXiv:2610.30454v1`): the practical symmetric energy $E_{\mathrm{sym}}$ and its Fréchet Taylor
defect bounds, the energy--dissipation linkage along $C^2$ trajectories, continuous monitor
equidistribution bridged to
`NumericalAnalysis.equidistPhysMap`, and the benchmark exponential and hyperbolic-tangent energy
histories.

## Main declarations

* `Papers.arxiv_2610_30454.symEnergy_sub_eq_half_sub`,
  `Papers.arxiv_2610_30454.symEnergy_affine_sub`,
  `Papers.arxiv_2610_30454.abs_symEnergy_sub_half_fderiv_le_of_contDiffOn`,
  `Papers.arxiv_2610_30454.abs_symEnergy_sub_taylor2_le`: practical symmetric energy and its
  $C^2$ and $C^3$
  Fréchet Taylor defect bounds on normed spaces (`\eqref{eq:practical-sym-energy}`,
  `\eqref{eq:Esym-defect-general}`).
* `Papers.arxiv_2610_30454.backward_step_taylor_le`,
  `Papers.arxiv_2610_30454.exists_symEnergy_dissipation_linkage`,
  `Papers.arxiv_2610_30454.abs_symEnergy_sub_half_derivWithin_le_of_univ`,
  `Papers.arxiv_2610_30454.abs_abs_symEnergy_sub_le`,
  `Papers.arxiv_2610_30454.abs_sub_symEnergy_dissipative_le`,
  `Papers.arxiv_2610_30454.abs_symEnergy_sub_le_of_rate_bound`: backward-step Taylor expansion and
  energy--dissipation linkage along $C^2$ trajectories.
* `Papers.arxiv_2610_30454.monitorTotal`, `Papers.arxiv_2610_30454.IsEquidistributing`,
  `Papers.arxiv_2610_30454.equidistMeshMap`,
  `Papers.arxiv_2610_30454.contDiffOn_one_equidistMeshMap`,
  `Papers.arxiv_2610_30454.contDiffOn_two_equidistMeshMap`,
  `Papers.arxiv_2610_30454.eqOn_equidistMeshMap_of_isEquidistributing`: continuous monitor
  equidistribution,
  smoothness, and uniqueness (`\label{fig:Monitors}`, Definition 3.1).
* `Papers.arxiv_2610_30454.expEnergyHistory`,
  `Papers.arxiv_2610_30454.equidistMeshMap_abs_deriv_expEnergyHistory`,
  `Papers.arxiv_2610_30454.tanhEnergyHistory`,
  `Papers.arxiv_2610_30454.monitorTotal_abs_deriv_tanhEnergyHistory`:
  benchmark energy histories and exact closed-form equidistribution formulas.

## Source correspondence

* `\eqref{eq:practical-sym-energy}`, `\eqref{eq:Esym-defect-general}`:
  `symEnergy_sub_eq_half_sub`, `abs_symEnergy_sub_half_fderiv_le_of_contDiffOn`,
  `abs_symEnergy_sub_taylor2_le`.
* `\label{prop:Esym-linkage}`, `\eqref{eq:Esym-linkage}`:
  `exists_symEnergy_dissipation_linkage`, `abs_symEnergy_sub_half_derivWithin_le_of_univ`,
  `abs_abs_symEnergy_sub_le`, `abs_symEnergy_sub_le_of_rate_bound`.
* `\label{fig:Monitors}`: `monitorTotal`, `IsEquidistributing`, `equidistMeshMap`,
  `expEnergyHistory`, `tanhEnergyHistory`, `equidistMeshMap_abs_deriv_expEnergyHistory`.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib
open scoped Topology ContDiff

namespace Papers.arxiv_2610_30454

/-! ### 1. Practical Symmetric Energy and Fréchet Taylor Defects -/

private lemma two_zsmul_sub_eq_add_sub {X : Type*} [AddCommGroup X] (uCurr uPrev : X) :
    (2 : ℤ) • uCurr - uPrev = uCurr + (uCurr - uPrev) := by
  rw [two_zsmul, add_sub_assoc]

/-- Difference rewrite `symEnergy E uCurr uPrev - E uCurr = (1 / 2) * (E (uCurr + δ) - E uCurr)`
with `δ = uCurr - uPrev`. -/
theorem symEnergy_sub_eq_half_sub {X : Type*} [AddCommGroup X]
    (E : X → ℝ) (uCurr uPrev : X) :
    symEnergy E uCurr uPrev - E uCurr = (1 / 2) * (E (uCurr + (uCurr - uPrev)) - E uCurr) := by
  rw [symEnergy_eq_add_sub]; ring

/-- Affine exactness: if `E x = L x + c` for an `ℝ`-linear map `L`, then
`symEnergy E uCurr uPrev - E uCurr = (1 / 2) * L (uCurr - uPrev)`. -/
theorem symEnergy_affine_sub {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) (c : ℝ) (uCurr uPrev : X) :
    symEnergy (fun x ↦ L x + c) uCurr uPrev - (L uCurr + c) = (1 / 2) * L (uCurr - uPrev) := by
  rw [symEnergy_sub_eq_half_sub, map_add, map_sub]; ring

section FrechetDefects

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma lineSegment_mem_of_convex {U : Set X} (hconv : Convex ℝ U)
    {uCurr uPrev : X} (hu0 : uCurr ∈ U) (hu1 : (2 : ℤ) • uCurr - uPrev ∈ U)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    uCurr + s • (uCurr - uPrev) ∈ U := by
  have heq : uCurr + s • (uCurr - uPrev) = (1 - s) • uCurr + s • ((2 : ℤ) • uCurr - uPrev) := by
    rw [two_zsmul_sub_eq_add_sub, smul_add, sub_smul, one_smul]; abel
  exact heq ▸ hconv hu0 hu1 (sub_nonneg.mpr hs.2) hs.1 (by ring)

private lemma hasDerivAt_line (uCurr δ : X) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ uCurr + τ • δ) δ s := by
  simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const δ).const_add uCurr

private lemma hasDerivAt_line_fderiv {E : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hE : ContDiffOn ℝ 1 E U) {uCurr δ : X} {s : ℝ} (hmem : uCurr + s • δ ∈ U) :
    HasDerivAt (fun τ : ℝ ↦ E (uCurr + τ • δ)) (fderiv ℝ E (uCurr + s • δ) δ) s := by
  have hf := (hE.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hmem)
  exact hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line uCurr δ s)

private lemma hasDerivAt_line_fderiv2 {E : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hE : ContDiffOn ℝ 2 E U) {uCurr δ : X} {s : ℝ} (hmem : uCurr + s • δ ∈ U) :
    HasDerivAt (fun τ : ℝ ↦ fderiv ℝ E (uCurr + τ • δ) δ)
      (fderiv ℝ (fderiv ℝ E) (uCurr + s • δ) δ δ) s := by
  have hf : DifferentiableAt ℝ (fderiv ℝ E) (uCurr + s • δ) :=
    ((hE.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hmem)
  exact (ContinuousLinearMap.apply ℝ ℝ δ).hasFDerivAt.comp_hasDerivAt s
    (hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line uCurr δ s))

private lemma hasDerivAt_line_fderiv3 {E : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hE : ContDiffOn ℝ 3 E U) {uCurr δ : X} {s : ℝ} (hmem : uCurr + s • δ ∈ U) :
    HasDerivAt (fun τ : ℝ ↦ fderiv ℝ (fderiv ℝ E) (uCurr + τ • δ) δ δ)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (uCurr + s • δ) δ δ δ) s := by
  have hf2 : ContDiffOn ℝ 2 (fderiv ℝ E) U :=
    hE.fderiv_of_isOpen hU (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hf : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ E)) (uCurr + s • δ) :=
    ((hf2.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hmem)
  let ev := (ContinuousLinearMap.apply ℝ ℝ δ).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) δ)
  exact ev.hasFDerivAt.comp_hasDerivAt s
    (hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line uCurr δ s))

private lemma line_iteratedDeriv_one_two {E : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hE : ContDiffOn ℝ 2 E U) {uCurr δ : X}
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, uCurr + s • δ ∈ U) :
    (∀ s ∈ Icc (0 : ℝ) 1,
        iteratedDerivWithin 1 (fun τ ↦ E (uCurr + τ • δ)) (Icc 0 1) s =
          fderiv ℝ E (uCurr + s • δ) δ) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        iteratedDerivWithin 2 (fun τ ↦ E (uCurr + τ • δ)) (Icc 0 1) s =
          fderiv ℝ (fderiv ℝ E) (uCurr + s • δ) δ δ := by
  have hd1 : ∀ s ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 (fun τ ↦ E (uCurr + τ • δ)) (Icc 0 1) s =
        fderiv ℝ E (uCurr + s • δ) δ := fun s hs ↦ by
    rw [iteratedDerivWithin_one]
    exact (hasDerivAt_line_fderiv hU (hE.of_le (by norm_num))
      (hmem s hs)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  refine ⟨hd1, fun s hs ↦ ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
  exact ((hasDerivAt_line_fderiv2 hU hE (hmem s hs)).hasDerivWithinAt.congr hd1
    (hd1 s hs)).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

/-- **Second-order Fréchet defect of the symmetric energy**: if `E : X → ℝ` is `C²` on an open
convex set `U` containing `uCurr` and `(2 : ℤ) • uCurr - uPrev`, with `‖D²E(x)‖ ≤ M₂` on `U`,
then `|(symEnergy E uCurr uPrev - E uCurr) - (1 / 2) * DE(uCurr)[δ]| ≤ (1 / 4) * M₂ * ‖δ‖²`
where `δ = uCurr - uPrev`. -/
theorem abs_symEnergy_sub_half_fderiv_le_of_contDiffOn {E : X → ℝ} {U : Set X}
    {uCurr uPrev : X} {M₂ : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hu0 : uCurr ∈ U) (hu1 : (2 : ℤ) • uCurr - uPrev ∈ U)
    (hE : ContDiffOn ℝ 2 E U) (hM₂ : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ M₂) :
    |(symEnergy E uCurr uPrev - E uCurr) - (1 / 2) * fderiv ℝ E uCurr (uCurr - uPrev)| ≤
      (1 / 4) * M₂ * ‖uCurr - uPrev‖ ^ 2 := by
  set δ : X := uCurr - uPrev
  let φ : ℝ → ℝ := fun s ↦ E (uCurr + s • δ)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, uCurr + s • δ ∈ U := fun _ hs ↦
    lineSegment_mem_of_convex hconv hu0 hu1 hs
  have hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 1) := hE.comp (by fun_prop) hmem
  obtain ⟨hφ_d1, hφ_d2⟩ := line_iteratedDeriv_one_two hU hE hmem
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange (f := φ) (x₀ := 0) (x := 1) (n := 1)
    zero_ne_one (by simpa [uIcc_of_le zero_le_one] using hφ_cd.of_le (by norm_num))
    (by
      rw [uIcc_of_le zero_le_one, uIoo_of_lt zero_lt_one]
      exact (hφ_cd.differentiableOn_iteratedDerivWithin (by norm_num)
        (uniqueDiffOn_Icc zero_lt_one)).mono Ioo_subset_Icc_self)
  rw [uIcc_of_le zero_le_one] at hrem
  rw [uIoo_of_lt zero_lt_one] at hξ
  have heval : taylorWithinEval φ 1 (Icc 0 1) 0 1 = E uCurr + fderiv ℝ E uCurr δ := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, hφ_d1 0 (left_mem_Icc.mpr zero_le_one)]
    simp [φ]
  have hφ1 : φ 1 = E (uCurr + (uCurr - uPrev)) := by simp [φ, δ]
  have hsub : (symEnergy E uCurr uPrev - E uCurr) - (1 / 2) * fderiv ℝ E uCurr δ =
      (1 / 4) * iteratedDerivWithin 2 φ (Icc 0 1) ξ := by
    rw [symEnergy_sub_eq_half_sub]
    have hfac : (Nat.factorial (1 + 1) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hφ1, heval, hfac] at hrem; linarith
  have hb : |iteratedDerivWithin 2 φ (Icc 0 1) ξ| ≤ M₂ * ‖δ‖ ^ 2 := by
    rw [← Real.norm_eq_abs, hφ_d2 ξ (Ioo_subset_Icc_self hξ)]
    calc
      ‖fderiv ℝ (fderiv ℝ E) (uCurr + ξ • δ) δ δ‖
          ≤ ‖fderiv ℝ (fderiv ℝ E) (uCurr + ξ • δ) δ‖ * ‖δ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ E) (uCurr + ξ • δ)‖ * ‖δ‖) * ‖δ‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖δ‖) * ‖δ‖ := by gcongr; exact hM₂ _ (hmem ξ (Ioo_subset_Icc_self hξ))
      _ = M₂ * ‖δ‖ ^ 2 := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
  linarith

/-- **Third-order Fréchet defect of the symmetric energy**: if `E : X → ℝ` is `C³` on an open
convex set `U` containing `uCurr` and `(2 : ℤ) • uCurr - uPrev`, with `‖D³E(x)‖ ≤ M₃` on `U`,
then
`|(symEnergy E uCurr uPrev - E uCurr) - (1 / 2) * DE(uCurr)[δ] - (1 / 4) * D²E(uCurr)[δ, δ]|`
`≤ (1 / 12) * M₃ * ‖δ‖³` where `δ = uCurr - uPrev`. -/
theorem abs_symEnergy_sub_taylor2_le {E : X → ℝ} {U : Set X} {uCurr uPrev : X} {M₃ : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hu0 : uCurr ∈ U) (hu1 : (2 : ℤ) • uCurr - uPrev ∈ U)
    (hE : ContDiffOn ℝ 3 E U) (hM₃ : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ E)) x‖ ≤ M₃) :
    |(symEnergy E uCurr uPrev - E uCurr) - (1 / 2) * fderiv ℝ E uCurr (uCurr - uPrev) -
        (1 / 4) * fderiv ℝ (fderiv ℝ E) uCurr (uCurr - uPrev) (uCurr - uPrev)| ≤
      (1 / 12) * M₃ * ‖uCurr - uPrev‖ ^ 3 := by
  set δ : X := uCurr - uPrev
  let φ : ℝ → ℝ := fun s ↦ E (uCurr + s • δ)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, uCurr + s • δ ∈ U := fun _ hs ↦
    lineSegment_mem_of_convex hconv hu0 hu1 hs
  have hφ_cd : ContDiffOn ℝ 3 φ (Icc 0 1) := hE.comp (by fun_prop) hmem
  obtain ⟨hφ_d1, hφ_d2⟩ := line_iteratedDeriv_one_two hU (hE.of_le (by norm_num)) hmem
  have hφ_d3 : ∀ s ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 3 φ (Icc 0 1) s =
        fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (uCurr + s • δ) δ δ δ := fun s hs ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
    exact ((hasDerivAt_line_fderiv3 hU hE (hmem s hs)).hasDerivWithinAt.congr hφ_d2
      (hφ_d2 s hs)).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange (f := φ) (x₀ := 0) (x := 1) (n := 2)
    zero_ne_one (by simpa [uIcc_of_le zero_le_one] using hφ_cd.of_le (by norm_num))
    (by
      rw [uIcc_of_le zero_le_one, uIoo_of_lt zero_lt_one]
      exact (hφ_cd.differentiableOn_iteratedDerivWithin (by norm_num)
        (uniqueDiffOn_Icc zero_lt_one)).mono Ioo_subset_Icc_self)
  rw [uIcc_of_le zero_le_one] at hrem
  rw [uIoo_of_lt zero_lt_one] at hξ
  have heval : taylorWithinEval φ 2 (Icc 0 1) 0 1 =
      E uCurr + fderiv ℝ E uCurr δ + (1 / 2) * fderiv ℝ (fderiv ℝ E) uCurr δ δ := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      hφ_d1 0 (left_mem_Icc.mpr zero_le_one), hφ_d2 0 (left_mem_Icc.mpr zero_le_one)]
    simp only [φ, zero_smul, add_zero, sub_zero, one_pow, smul_eq_mul, Nat.factorial]; ring
  have hφ1 : φ 1 = E (uCurr + (uCurr - uPrev)) := by simp [φ, δ]
  have hsub : (symEnergy E uCurr uPrev - E uCurr) - (1 / 2) * fderiv ℝ E uCurr δ -
      (1 / 4) * fderiv ℝ (fderiv ℝ E) uCurr δ δ =
      (1 / 12) * iteratedDerivWithin 3 φ (Icc 0 1) ξ := by
    rw [symEnergy_sub_eq_half_sub]
    have hfac : (Nat.factorial (2 + 1) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hφ1, heval, hfac] at hrem; linarith
  have hb : |iteratedDerivWithin 3 φ (Icc 0 1) ξ| ≤ M₃ * ‖δ‖ ^ 3 := by
    rw [← Real.norm_eq_abs, hφ_d3 ξ (Ioo_subset_Icc_self hξ)]
    calc
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (uCurr + ξ • δ) δ δ δ‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (uCurr + ξ • δ) δ δ‖ * ‖δ‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (uCurr + ξ • δ) δ‖ * ‖δ‖) * ‖δ‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (uCurr + ξ • δ)‖ * ‖δ‖) * ‖δ‖) * ‖δ‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((M₃ * ‖δ‖) * ‖δ‖) * ‖δ‖ := by gcongr; exact hM₃ _ (hmem ξ (Ioo_subset_Icc_self hξ))
      _ = M₃ * ‖δ‖ ^ 3 := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 12)]
  linarith

end FrechetDefects

/-! ### 2. Energy--Dissipation Linkage Along Smooth Trajectories -/

section EnergyDissipationLinkage

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Segment Lipschitz bound from a uniform bound on `derivWithin` over `[a, b]`. -/
theorem norm_sub_le_of_derivWithin_le {f : ℝ → X} {a b C x y : ℝ}
    (hf : DifferentiableOn ℝ f (Icc a b))
    (hC : ∀ s ∈ Icc a b, ‖derivWithin f (Icc a b) s‖ ≤ C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    ‖f y - f x‖ ≤ C * (y - x) := by
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs ↦ (hf s (hsub hs)).hasDerivWithinAt.mono hsub)
    (fun s hs ↦ hC s (hsub (Ico_subset_Icc_self hs))) y (right_mem_Icc.mpr hxy)

/-- Backward-step first-order and second-order Taylor bounds on `u : [0, T] → X`. -/
theorem backward_step_taylor_le {u : ℝ → X} {T V₁ V₂ tPrev tCurr : ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ 2 u (Icc 0 T))
    (hV₁ : ∀ s ∈ Icc 0 T, ‖derivWithin u (Icc 0 T) s‖ ≤ V₁)
    (hV₂ : ∀ s ∈ Icc 0 T, ‖derivWithin (derivWithin u (Icc 0 T)) (Icc 0 T) s‖ ≤ V₂)
    (htPrev : tPrev ∈ Icc 0 T) (htCurr : tCurr ∈ Icc 0 T) (hle : tPrev ≤ tCurr) :
    ‖u tCurr - u tPrev‖ ≤ V₁ * (tCurr - tPrev) ∧
      ‖(u tCurr - u tPrev) - (tCurr - tPrev) • derivWithin u (Icc 0 T) tCurr‖ ≤
        (1 / 2) * V₂ * (tCurr - tPrev) ^ 2 := by
  have hudiff : DifferentiableOn ℝ u (Icc 0 T) := hu.differentiableOn (by norm_num)
  refine ⟨norm_sub_le_of_derivWithin_le hudiff hV₁ htPrev htCurr hle, ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  set h : ℝ := tCurr - tPrev
  have hh_pos : 0 < h := sub_pos.mpr hlt
  have hmap : MapsTo (fun s : ℝ ↦ tCurr - s) (Icc 0 h) (Icc 0 T) := fun s hs ↦
    ⟨by linarith [hs.2, htPrev.1], by linarith [hs.1, htCurr.2]⟩
  have hu'diff : DifferentiableOn ℝ (derivWithin u (Icc 0 T)) (Icc 0 T) :=
    (hu.derivWithin (uniqueDiffOn_Icc hT)
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero
  have hlin : ∀ s, HasDerivWithinAt (fun τ : ℝ ↦ tCurr - τ) (-1) (Icc 0 h) s :=
    fun s ↦ ((hasDerivAt_id s).const_sub tCurr).hasDerivWithinAt
  have hψ_d : ∀ s ∈ Icc 0 h,
      HasDerivWithinAt (fun τ ↦ u (tCurr - τ))
        (-derivWithin u (Icc 0 T) (tCurr - s)) (Icc 0 h) s := fun s hs ↦
    ((hudiff (tCurr - s) (hmap hs)).hasFDerivWithinAt.comp_hasDerivWithinAt
      s (hlin s) hmap).congr_deriv (by rw [map_neg, ← fderivWithin_derivWithin])
  have hψ_d2 : ∀ s ∈ Icc 0 h,
      HasDerivWithinAt (fun τ ↦ -derivWithin u (Icc 0 T) (tCurr - τ))
        (derivWithin (derivWithin u (Icc 0 T)) (Icc 0 T) (tCurr - s)) (Icc 0 h) s := fun s hs ↦
    ((hu'diff (tCurr - s) (hmap hs)).hasFDerivWithinAt.comp_hasDerivWithinAt
      s (hlin s) hmap).neg.congr_deriv (by rw [map_neg, neg_neg, ← fderivWithin_derivWithin])
  let Φ : ℝ → X := fun s ↦ (u (tCurr - s) - (h - s) • derivWithin u (Icc 0 T) (tCurr - s)) -
    (u tCurr - h • derivWithin u (Icc 0 T) tCurr)
  have hΦ_d : ∀ s ∈ Icc 0 h, HasDerivWithinAt Φ
      ((h - s) • derivWithin (derivWithin u (Icc 0 T)) (Icc 0 T) (tCurr - s)) (Icc 0 h) s :=
    fun s hs ↦ by
      have hsum := ((hψ_d s hs).add (((hasDerivAt_id s).const_sub h).hasDerivWithinAt.smul
        (hψ_d2 s hs))).sub_const (u tCurr - h • derivWithin u (Icc 0 T) tCurr)
      have hΦ_eq : ∀ τ, Φ τ = (u (tCurr - τ) + (h - τ) • -derivWithin u (Icc 0 T) (tCurr - τ)) -
          (u tCurr - h • derivWithin u (Icc 0 T) tCurr) := fun _ ↦ by
        simp [Φ, smul_neg, sub_eq_add_neg]
      refine (hsum.congr (fun τ _ ↦ hΦ_eq τ) (hΦ_eq s)).congr_deriv ?_
      rw [neg_one_smul, neg_neg]; abel
  let B : ℝ → ℝ := fun s ↦ (1 / 2) * V₂ * (h ^ 2 - (h - s) ^ 2)
  have hB_d : ∀ s : ℝ, HasDerivAt B (V₂ * (h - s)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ (h - τ) ^ 2) (2 * (h - s) ^ 1 * (-1)) s :=
      ((hasDerivAt_id s).const_sub h).pow 2
    exact (((hasDerivAt_const s (h ^ 2)).sub hd1).const_mul ((1 / 2) * V₂)).congr_deriv (by ring)
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hΦ_d s hs).continuousWithinAt)
    (fun s hs ↦ (hΦ_d s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (by simp [Φ, B]) hB_d
    (fun s hs ↦ by
      have hhs : 0 ≤ h - s := sub_nonneg.mpr hs.2.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hhs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hV₂ (tCurr - s) (hmap (Ico_subset_Icc_self hs))) hhs)
    (right_mem_Icc.mpr hh_pos.le)
  have hΦh : Φ h = -((u tCurr - u tPrev) - h • derivWithin u (Icc 0 T) tCurr) := by
    simp only [Φ, h, sub_self, zero_smul, sub_zero, sub_sub_cancel]; abel
  rwa [hΦh, norm_neg, show B h = (1 / 2) * V₂ * h ^ 2 by simp [B]] at hfence

private lemma symEnergy_linkage_of_local_bounds {E : X → ℝ} {u : ℝ → X} {V : Set X}
    {T M₁ M₂ V₁ V₂ tPrev tCurr : ℝ} (hT : 0 < T) (hu : ContDiffOn ℝ 2 u (Icc 0 T))
    (hV : IsOpen V) (hconv : Convex ℝ V) (hu0 : u tCurr ∈ V)
    (hu1 : (2 : ℤ) • u tCurr - u tPrev ∈ V) (hEV : ContDiffOn ℝ 2 E V)
    (hM₁_curr : ‖fderiv ℝ E (u tCurr)‖ ≤ M₁) (hM₂ : ∀ x ∈ V, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ M₂)
    (hV₁ : ∀ s ∈ Icc 0 T, ‖derivWithin u (Icc 0 T) s‖ ≤ V₁)
    (hV₂ : ∀ s ∈ Icc 0 T, ‖derivWithin (derivWithin u (Icc 0 T)) (Icc 0 T) s‖ ≤ V₂)
    (htPrev : tPrev ∈ Icc 0 T) (htCurr : tCurr ∈ Icc 0 T) (hle : tPrev ≤ tCurr) :
    |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
        (1 / 2) * (tCurr - tPrev) * derivWithin (E ∘ u) (Icc 0 T) tCurr| ≤
      ((1 / 4) * M₁ * V₂ + (1 / 4) * M₂ * V₁ ^ 2) * (tCurr - tPrev) ^ 2 := by
  set dt : ℝ := tCurr - tPrev
  have hM₁_nn : 0 ≤ M₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hM₁_curr
  have hM₂_nn : 0 ≤ M₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ _ hu0)
  obtain ⟨hδ_norm, hδ_rem⟩ := backward_step_taylor_le hT hu hV₁ hV₂ htPrev htCurr hle
  have hdef := abs_symEnergy_sub_half_fderiv_le_of_contDiffOn hV hconv hu0 hu1 hEV hM₂
  have hEdiff : DifferentiableAt ℝ E (u tCurr) :=
    ((hEV.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hu0)
  have hchain : derivWithin (E ∘ u) (Icc 0 T) tCurr =
      fderiv ℝ E (u tCurr) (derivWithin u (Icc 0 T) tCurr) :=
    (hEdiff.hasFDerivAt.comp_hasDerivWithinAt tCurr
      ((hu.differentiableOn (by norm_num)) tCurr htCurr).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hT tCurr htCurr)
  set L : X →L[ℝ] ℝ := fderiv ℝ E (u tCurr)
  have hlin_diff : |(1 / 2) * L (u tCurr - u tPrev) -
      (1 / 2) * dt * derivWithin (E ∘ u) (Icc 0 T) tCurr| ≤ (1 / 4) * M₁ * V₂ * dt ^ 2 := by
    rw [hchain]
    have hmap : (1 / 2) * L (u tCurr - u tPrev) - (1 / 2) * dt * L (derivWithin u (Icc 0 T) tCurr) =
        (1 / 2) * L ((u tCurr - u tPrev) - dt • derivWithin u (Icc 0 T) tCurr) := by
      rw [L.map_sub (u tCurr - u tPrev) (dt • derivWithin u (Icc 0 T) tCurr), L.map_smul,
        smul_eq_mul]; ring
    rw [hmap, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
    calc
      (1 / 2) * ‖L ((u tCurr - u tPrev) - dt • derivWithin u (Icc 0 T) tCurr)‖
          ≤ (1 / 2) * (‖L‖ * ‖(u tCurr - u tPrev) - dt • derivWithin u (Icc 0 T) tCurr‖) := by
            gcongr; exact L.le_opNorm _
      _ ≤ (1 / 2) * (M₁ * ((1 / 2) * V₂ * dt ^ 2)) := by gcongr
      _ = (1 / 4) * M₁ * V₂ * dt ^ 2 := by ring
  have hdef' : |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
      (1 / 2) * L (u tCurr - u tPrev)| ≤ (1 / 4) * M₂ * V₁ ^ 2 * dt ^ 2 := by
    have hsq : ‖u tCurr - u tPrev‖ ^ 2 ≤ (V₁ * dt) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hδ_norm 2
    exact hdef.trans (by nlinarith)
  calc
    |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
        (1 / 2) * dt * derivWithin (E ∘ u) (Icc 0 T) tCurr|
        ≤ |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) - (1 / 2) * L (u tCurr - u tPrev)| +
          |(1 / 2) * L (u tCurr - u tPrev) -
            (1 / 2) * dt * derivWithin (E ∘ u) (Icc 0 T) tCurr| := by
          simpa only [sub_add_sub_cancel] using abs_add_le
            ((symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) - (1 / 2) * L (u tCurr - u tPrev))
            ((1 / 2) * L (u tCurr - u tPrev) - (1 / 2) * dt * derivWithin (E ∘ u) (Icc 0 T) tCurr)
    _ ≤ (1 / 4) * M₂ * V₁ ^ 2 * dt ^ 2 + (1 / 4) * M₁ * V₂ * dt ^ 2 := add_le_add hdef' hlin_diff
    _ = ((1 / 4) * M₁ * V₂ + (1 / 4) * M₂ * V₁ ^ 2) * dt ^ 2 := by ring

/-- **Global energy--dissipation linkage with explicit constant**: when `E` is globally `C²` on `X`
with `‖D²E(x)‖ ≤ M₂`, and `u : ℝ → X` is `C²` on `[0, T]` with `‖DE(u(s))‖ ≤ M₁`, `‖u'(s)‖ ≤ V₁`,
and `‖u''(s)‖ ≤ V₂` on `[0, T]`, every pair `0 ≤ tPrev ≤ tCurr ≤ T` satisfies
`|(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) - (1 / 2) * dt * (E ∘ u)'(tCurr)|`
`≤ ((1 / 4) * M₁ * V₂ + (1 / 4) * M₂ * V₁ ^ 2) * dt ^ 2` where `dt = tCurr - tPrev`. -/
theorem abs_symEnergy_sub_half_derivWithin_le_of_univ {E : X → ℝ} {u : ℝ → X}
    {T M₁ M₂ V₁ V₂ tPrev tCurr : ℝ} (hT : 0 < T) (hu : ContDiffOn ℝ 2 u (Icc 0 T))
    (hE : ContDiff ℝ 2 E) (hM₁ : ∀ s ∈ Icc 0 T, ‖fderiv ℝ E (u s)‖ ≤ M₁)
    (hM₂ : ∀ x : X, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ M₂)
    (hV₁ : ∀ s ∈ Icc 0 T, ‖derivWithin u (Icc 0 T) s‖ ≤ V₁)
    (hV₂ : ∀ s ∈ Icc 0 T, ‖derivWithin (derivWithin u (Icc 0 T)) (Icc 0 T) s‖ ≤ V₂)
    (htPrev : tPrev ∈ Icc 0 T) (htCurr : tCurr ∈ Icc 0 T) (hle : tPrev ≤ tCurr) :
    |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
        (1 / 2) * (tCurr - tPrev) * derivWithin (E ∘ u) (Icc 0 T) tCurr| ≤
      ((1 / 4) * M₁ * V₂ + (1 / 4) * M₂ * V₁ ^ 2) * (tCurr - tPrev) ^ 2 :=
  symEnergy_linkage_of_local_bounds hT hu isOpen_univ convex_univ (mem_univ _) (mem_univ _)
    hE.contDiffOn (hM₁ tCurr htCurr) (fun x _ ↦ hM₂ x) hV₁ hV₂ htPrev htCurr hle

/-- **Energy--dissipation linkage**: for a `C²` trajectory
`u : [0, T] → X` (`0 < T`) and an energy `E : X → ℝ` that is `C²` with bounded second Fréchet
derivative on an open neighborhood `U` of `u([0, T])`, there exist a step threshold `h₀ > 0` and a
constant `C₀ ≥ 0` such that whenever `0 ≤ tPrev ≤ tCurr ≤ T` and `tCurr - tPrev ≤ h₀`,
`|(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) - (1 / 2) * dt * (E ∘ u)'(tCurr)| ≤ C₀ * dt ^ 2`
where `dt = tCurr - tPrev`. -/
theorem exists_symEnergy_dissipation_linkage {E : X → ℝ} {u : ℝ → X} {U : Set X} {T M₂ : ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ 2 u (Icc 0 T)) (hU : IsOpen U) (huU : u '' Icc 0 T ⊆ U)
    (hE : ContDiffOn ℝ 2 E U) (hM₂ : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ M₂) :
    ∃ h₀ > 0, ∃ C₀ ≥ 0, ∀ ⦃tPrev tCurr : ℝ⦄, tPrev ∈ Icc 0 T → tCurr ∈ Icc 0 T →
      tPrev ≤ tCurr → tCurr - tPrev ≤ h₀ →
      |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
          (1 / 2) * (tCurr - tPrev) * derivWithin (E ∘ u) (Icc 0 T) tCurr| ≤
        C₀ * (tCurr - tPrev) ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ :=
    (ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ (u 0) (huU ⟨0, left_mem_Icc.mpr hT.le, rfl⟩))
  obtain ⟨r, hr_pos, hrU⟩ :=
    (isCompact_Icc.image_of_continuousOn hu.continuousOn).exists_thickening_subset_open hU huU
  have hne : (Icc (0 : ℝ) T).Nonempty := nonempty_Icc.mpr hT.le
  obtain ⟨s₁, _, hV₁_max⟩ := isCompact_Icc.exists_isMaxOn hne
    (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT) (by norm_num)).norm
  obtain ⟨s₂, _, hV₂_max⟩ := isCompact_Icc.exists_isMaxOn hne
    ((hu.derivWithin (uniqueDiffOn_Icc hT)
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn_derivWithin
      (uniqueDiffOn_Icc hT) le_rfl).norm
  obtain ⟨s₃, _, hM₁_max⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_norm.comp_continuousOn ((hE.continuousOn_fderiv_of_isOpen hU
      (by norm_num)).comp hu.continuousOn (mapsTo_iff_image_subset.mpr huU)))
  set V₁ : ℝ := ‖derivWithin u (Icc 0 T) s₁‖ + 1
  set V₂ : ℝ := ‖derivWithin (derivWithin u (Icc 0 T)) (Icc 0 T) s₂‖
  set M₁ : ℝ := ‖fderiv ℝ E (u s₃)‖
  have hV₁_pos : 0 < V₁ := by positivity
  have hV₁ : ∀ s ∈ Icc 0 T, ‖derivWithin u (Icc 0 T) s‖ ≤ V₁ := fun s hs ↦
    (hV₁_max hs).trans (by linarith)
  refine ⟨r / (2 * V₁), div_pos hr_pos (by positivity),
    (1 / 4) * M₁ * V₂ + (1 / 4) * M₂ * V₁ ^ 2, by positivity,
    fun tPrev tCurr htPrev htCurr hle hstep ↦ ?_⟩
  have hball_sub : Metric.ball (u tCurr) r ⊆ U := fun y hy ↦
    hrU (Metric.mem_thickening_iff.mpr ⟨u tCurr, ⟨tCurr, htCurr, rfl⟩, hy⟩)
  have hδ_lt_r : ‖u tCurr - u tPrev‖ < r := by
    calc
      ‖u tCurr - u tPrev‖ ≤ V₁ * (tCurr - tPrev) :=
        norm_sub_le_of_derivWithin_le (hu.differentiableOn (by norm_num)) hV₁ htPrev htCurr hle
      _ ≤ V₁ * (r / (2 * V₁)) := by gcongr
      _ = r / 2 := by field_simp [hV₁_pos.ne']
      _ < r := half_lt_self hr_pos
  have hu1_ball : (2 : ℤ) • u tCurr - u tPrev ∈ Metric.ball (u tCurr) r := by
    rw [Metric.mem_ball, dist_eq_norm, two_zsmul_sub_eq_add_sub, add_sub_cancel_left]
    exact hδ_lt_r
  exact symEnergy_linkage_of_local_bounds hT hu Metric.isOpen_ball (convex_ball (u tCurr) r)
    (Metric.mem_ball_self hr_pos) hu1_ball (hE.mono hball_sub) (hM₁_max htCurr)
    (fun x hx ↦ hM₂ x (hball_sub hx)) hV₁ (fun _ hs ↦ hV₂_max hs) htPrev htCurr hle

omit [NormedSpace ℝ X] in
/-- **Absolute-value energy--dissipation linkage**: from the signed linkage bound on
`symEnergy E (u tCurr) (u tPrev) - E (u tCurr)` and `tPrev ≤ tCurr`, one obtains
`| |symEnergy E (u tCurr) (u tPrev) - E (u tCurr)| - (1 / 2) * dt * |(E ∘ u)'(tCurr)| |`
`≤ C₀ * dt ^ 2` where `dt = tCurr - tPrev`. -/
theorem abs_abs_symEnergy_sub_le {E : X → ℝ} {u : ℝ → X} {T C₀ tPrev tCurr : ℝ}
    (hle : tPrev ≤ tCurr)
    (hlink : |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
        (1 / 2) * (tCurr - tPrev) * derivWithin (E ∘ u) (Icc 0 T) tCurr| ≤
      C₀ * (tCurr - tPrev) ^ 2) :
    |(|symEnergy E (u tCurr) (u tPrev) - E (u tCurr)| -
        (1 / 2) * (tCurr - tPrev) * |derivWithin (E ∘ u) (Icc 0 T) tCurr|)| ≤
      C₀ * (tCurr - tPrev) ^ 2 := by
  have habs_term : |(1 / 2) * (tCurr - tPrev) * derivWithin (E ∘ u) (Icc 0 T) tCurr| =
      (1 / 2) * (tCurr - tPrev) * |derivWithin (E ∘ u) (Icc 0 T) tCurr| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (1 / 2) * (tCurr - tPrev))]
  exact habs_term ▸ (abs_abs_sub_abs_le _ _).trans hlink

omit [NormedSpace ℝ X] in
/-- **Dissipative sign linkage**: along a dissipative step where `(E ∘ u)'(tCurr) ≤ 0` and
`tPrev ≤ tCurr`, the signed discrepancy `E (u tCurr) - symEnergy E (u tCurr) (u tPrev)` equals
`(1 / 2) * (tCurr - tPrev) * |(E ∘ u)'(tCurr)|` up to `C₀ * (tCurr - tPrev)²`. -/
theorem abs_sub_symEnergy_dissipative_le {E : X → ℝ} {u : ℝ → X} {T C₀ tPrev tCurr : ℝ}
    (hke : derivWithin (E ∘ u) (Icc 0 T) tCurr ≤ 0)
    (hlink : |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
        (1 / 2) * (tCurr - tPrev) * derivWithin (E ∘ u) (Icc 0 T) tCurr| ≤
      C₀ * (tCurr - tPrev) ^ 2) :
    |((E (u tCurr) - symEnergy E (u tCurr) (u tPrev)) -
        (1 / 2) * (tCurr - tPrev) * |derivWithin (E ∘ u) (Icc 0 T) tCurr|)| ≤
      C₀ * (tCurr - tPrev) ^ 2 := by
  rw [abs_of_nonpos hke]
  simpa only [show (E (u tCurr) - symEnergy E (u tCurr) (u tPrev)) -
      (1 / 2) * (tCurr - tPrev) * -derivWithin (E ∘ u) (Icc 0 T) tCurr =
      -((symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
        (1 / 2) * (tCurr - tPrev) * derivWithin (E ∘ u) (Icc 0 T) tCurr) by ring, abs_neg]
    using hlink

omit [NormedSpace ℝ X] in
/-- **Local tolerance bound**: if `(tCurr - tPrev) * |(E ∘ u)'(tCurr)| ≤ τ₁` and `tPrev ≤ tCurr`,
then `|symEnergy E (u tCurr) (u tPrev) - E (u tCurr)| ≤ (1 / 2) * τ₁ + C₀ * (tCurr - tPrev)²`. -/
theorem abs_symEnergy_sub_le_of_rate_bound {E : X → ℝ} {u : ℝ → X} {T C₀ τ₁ tPrev tCurr : ℝ}
    (hle : tPrev ≤ tCurr)
    (hrate : (tCurr - tPrev) * |derivWithin (E ∘ u) (Icc 0 T) tCurr| ≤ τ₁)
    (hlink : |(symEnergy E (u tCurr) (u tPrev) - E (u tCurr)) -
        (1 / 2) * (tCurr - tPrev) * derivWithin (E ∘ u) (Icc 0 T) tCurr| ≤
      C₀ * (tCurr - tPrev) ^ 2) :
    |symEnergy E (u tCurr) (u tPrev) - E (u tCurr)| ≤
      (1 / 2) * τ₁ + C₀ * (tCurr - tPrev) ^ 2 := by
  linarith [(abs_le.mp (abs_abs_symEnergy_sub_le hle hlink)).2]

end EnergyDissipationLinkage

/-! ### 3. Continuous Monitor Equidistribution and Benchmark Energy Histories -/

section MonitorEquidistribution

/-- Total monitor integral `σ = ∫ s in 0..T, g s`. -/
noncomputable def monitorTotal (g : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ s in 0..T, g s

theorem monitorTotal_def (g : ℝ → ℝ) (T : ℝ) :
    monitorTotal g T = ∫ s in 0..T, g s :=
  rfl

@[simp, grind =]
theorem monitorTotal_zero (g : ℝ → ℝ) : monitorTotal g 0 = 0 :=
  intervalIntegral.integral_same

/-- `monitorTotal g T` is strictly positive whenever `0 < T`, `g` is continuous on `[0, T]`, and
`g > 0` on `(0, T)`. -/
theorem monitorTotal_pos {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T))
    (hpos : ∀ s ∈ Ioo 0 T, 0 < g s) : 0 < monitorTotal g T :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable_of_Icc hT.le) hpos hT

/-- A mesh map `t : ℝ → ℝ` equidistributes a monitor function `g` on `[0, T]` (`\cite{deboor1987}`)
if `t 0 = 0`, `t 1 = T`, `t` is strictly increasing on `[0, 1]`, and
`g (t ξ) * derivWithin t (Icc 0 1) ξ = monitorTotal g T` for every `ξ ∈ [0, 1]`. -/
def IsEquidistributing (g : ℝ → ℝ) (T : ℝ) (t : ℝ → ℝ) : Prop :=
  t 0 = 0 ∧ t 1 = T ∧ StrictMonoOn t (Icc 0 1) ∧
    ∀ ξ ∈ Icc (0 : ℝ) 1, g (t ξ) * derivWithin t (Icc 0 1) ξ = monitorTotal g T

theorem isEquidistributing_def (g : ℝ → ℝ) (T : ℝ) (t : ℝ → ℝ) :
    IsEquidistributing g T t =
      (t 0 = 0 ∧ t 1 = T ∧ StrictMonoOn t (Icc 0 1) ∧
        ∀ ξ ∈ Icc (0 : ℝ) 1, g (t ξ) * derivWithin t (Icc 0 1) ξ = monitorTotal g T) :=
  rfl

@[simp, grind =]
theorem isEquidistributing_iff {g : ℝ → ℝ} {T : ℝ} {t : ℝ → ℝ} :
    IsEquidistributing g T t ↔
      t 0 = 0 ∧ t 1 = T ∧ StrictMonoOn t (Icc 0 1) ∧
        ∀ ξ ∈ Icc (0 : ℝ) 1, g (t ξ) * derivWithin t (Icc 0 1) ξ = monitorTotal g T :=
  Iff.rfl

/-- Canonical equidistributing mesh map `t : [0, 1] → [0, T]` associated with a positive monitor
function `g`, defined via `NumericalAnalysis.equidistPhysMap (fun s ↦ (g s)⁻¹) 0 T`. -/
noncomputable def equidistMeshMap (g : ℝ → ℝ) (T : ℝ) : ℝ → ℝ :=
  NumericalAnalysis.equidistPhysMap (fun s ↦ (g s)⁻¹) 0 T

theorem equidistMeshMap_def (g : ℝ → ℝ) (T : ℝ) :
    equidistMeshMap g T = NumericalAnalysis.equidistPhysMap (fun s ↦ (g s)⁻¹) 0 T :=
  rfl

private lemma equidistTotal_inv_eq_monitorTotal (g : ℝ → ℝ) (T : ℝ) :
    NumericalAnalysis.equidistTotal (fun s ↦ (g s)⁻¹) 0 T = monitorTotal g T := by
  simp [NumericalAnalysis.equidistTotal_def, NumericalAnalysis.equidistCumul_def, monitorTotal_def]

private lemma intervalIntegrable_inv_inv {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) :
    IntervalIntegrable (fun s ↦ ((g s)⁻¹)⁻¹) volume 0 T := by
  simpa only [inv_inv] using hg.intervalIntegrable_of_Icc hT

section EquidistMeshMapProps

variable {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T))
  (hpos : ∀ s ∈ Icc 0 T, 0 < g s)
include hT hg hpos

/-- Left endpoint identity `equidistMeshMap g T 0 = 0`. -/
@[simp]
theorem equidistMeshMap_zero : equidistMeshMap g T 0 = 0 :=
  NumericalAnalysis.equidistPhysMap_zero hT
    (fun s hs ↦ inv_pos.mpr (hpos s (Ioo_subset_Icc_self hs))) (intervalIntegrable_inv_inv hT.le hg)

/-- Right endpoint identity `equidistMeshMap g T 1 = T`. -/
@[simp]
theorem equidistMeshMap_one : equidistMeshMap g T 1 = T :=
  NumericalAnalysis.equidistPhysMap_one hT
    (fun s hs ↦ inv_pos.mpr (hpos s (Ioo_subset_Icc_self hs))) (intervalIntegrable_inv_inv hT.le hg)

/-- `equidistMeshMap g T` maps `[0, 1]` into `[0, T]`. -/
theorem equidistMeshMap_mem_Icc {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    equidistMeshMap g T ξ ∈ Icc 0 T :=
  NumericalAnalysis.equidistPhysMap_mem_Icc hT
    (fun s hs ↦ inv_pos.mpr (hpos s (Ioo_subset_Icc_self hs)))
    (intervalIntegrable_inv_inv hT.le hg) hξ

/-- `equidistMeshMap g T` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_equidistMeshMap : StrictMonoOn (equidistMeshMap g T) (Icc 0 1) :=
  NumericalAnalysis.strictMonoOn_equidistPhysMap hT
    (fun s hs ↦ inv_pos.mpr (hpos s (Ioo_subset_Icc_self hs))) (intervalIntegrable_inv_inv hT.le hg)

/-- `equidistMeshMap g T` maps `[0, 1]` bijectively onto `[0, T]`. -/
theorem bijOn_equidistMeshMap_Icc : BijOn (equidistMeshMap g T) (Icc 0 1) (Icc 0 T) :=
  NumericalAnalysis.bijOn_equidistPhysMap_Icc hT
    (fun s hs ↦ inv_pos.mpr (hpos s (Ioo_subset_Icc_self hs))) (intervalIntegrable_inv_inv hT.le hg)

/-- Cumulative integral identity `∫ s in 0..(equidistMeshMap g T ξ), g s = ξ * monitorTotal g T`
for every `ξ ∈ [0, 1]`. -/
theorem integral_equidistMeshMap_eq {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    ∫ s in 0..(equidistMeshMap g T ξ), g s = ξ * monitorTotal g T := by
  have hcoord := NumericalAnalysis.equidistCoord_equidistPhysMap hT (g := fun s ↦ (g s)⁻¹)
    (fun s hs ↦ inv_pos.mpr (hpos s (Ioo_subset_Icc_self hs)))
    (intervalIntegrable_inv_inv hT.le hg) hξ
  rw [← equidistMeshMap_def, NumericalAnalysis.equidistCoord_def,
    equidistTotal_inv_eq_monitorTotal, NumericalAnalysis.equidistCumul_def] at hcoord
  simp only [inv_inv] at hcoord
  exact (div_eq_iff (monitorTotal_pos hT hg fun s hs ↦ hpos s (Ioo_subset_Icc_self hs)).ne').mp
    hcoord

/-- `equidistMeshMap g T` has within-derivative `monitorTotal g T / g (equidistMeshMap g T ξ)` at
every `ξ ∈ [0, 1]`. -/
theorem hasDerivWithinAt_equidistMeshMap {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (equidistMeshMap g T)
      (monitorTotal g T / g (equidistMeshMap g T ξ)) (Icc 0 1) ξ := by
  have htot : 0 < monitorTotal g T :=
    monitorTotal_pos hT hg fun s hs ↦ hpos s (Ioo_subset_Icc_self hs)
  obtain ⟨ψ, _, _, hψ_left, hψ_right⟩ := TauCeti.exists_contDiff_inverse_intervalIntegral hT.le
    (hg.div_const (monitorTotal g T)) (fun s hs ↦ div_pos (hpos s hs) htot)
  have hint_one : ∫ r in (0 : ℝ)..T, g r / monitorTotal g T = 1 := by
    rw [intervalIntegral.integral_div, ← monitorTotal_def, div_self htot.ne']
  have hψ_eq : ∀ η ∈ Icc (0 : ℝ) 1, equidistMeshMap g T η = ψ η := fun η hη ↦ by
    have hleft := hψ_left (equidistMeshMap g T η) (equidistMeshMap_mem_Icc hT hg hpos hη)
    rwa [intervalIntegral.integral_div, integral_equidistMeshMap_eq hT hg hpos hη,
      mul_div_cancel_right₀ _ htot.ne', eq_comm] at hleft
  have hd := ((hψ_right ξ (hint_one.symm ▸ hξ)).2.2.hasDerivWithinAt).congr hψ_eq (hψ_eq ξ hξ)
  rwa [← hψ_eq ξ hξ, inv_div] at hd

/-- Explicit `derivWithin` formula for `equidistMeshMap g T` on `[0, 1]`. -/
theorem derivWithin_equidistMeshMap {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    derivWithin (equidistMeshMap g T) (Icc 0 1) ξ =
      monitorTotal g T / g (equidistMeshMap g T ξ) :=
  (hasDerivWithinAt_equidistMeshMap hT hg hpos hξ).derivWithin
    (uniqueDiffOn_Icc zero_lt_one ξ hξ)

/-- `equidistMeshMap g T` is `C¹` on `[0, 1]`. -/
theorem contDiffOn_one_equidistMeshMap : ContDiffOn ℝ 1 (equidistMeshMap g T) (Icc 0 1) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨fun ξ hξ ↦ (hasDerivWithinAt_equidistMeshMap hT hg hpos hξ).differentiableWithinAt, ?_⟩
  have hcont_map : ContinuousOn (equidistMeshMap g T) (Icc 0 1) :=
    NumericalAnalysis.continuousOn_equidistPhysMap hT
      (fun s hs ↦ inv_pos.mpr (hpos s (Ioo_subset_Icc_self hs)))
      (intervalIntegrable_inv_inv hT.le hg)
  exact (continuousOn_const.div
    (hg.comp hcont_map fun _ hξ ↦ equidistMeshMap_mem_Icc hT hg hpos hξ)
    fun _ hξ ↦ (hpos _ (equidistMeshMap_mem_Icc hT hg hpos hξ)).ne').congr
    fun _ hξ ↦ derivWithin_equidistMeshMap hT hg hpos hξ

/-- `equidistMeshMap g T` satisfies `IsEquidistributing g T`. -/
theorem isEquidistributing_equidistMeshMap : IsEquidistributing g T (equidistMeshMap g T) :=
  ⟨equidistMeshMap_zero hT hg hpos, equidistMeshMap_one hT hg hpos,
    strictMonoOn_equidistMeshMap hT hg hpos, fun _ hξ ↦ by
      rw [derivWithin_equidistMeshMap hT hg hpos hξ]
      exact mul_div_cancel₀ _ (hpos _ (equidistMeshMap_mem_Icc hT hg hpos hξ)).ne'⟩

/-- **Uniqueness of the equidistributing mesh map**: any differentiable map `t` on `[0, 1]` that
equidistributes `g` on `[0, T]` agrees with `equidistMeshMap g T` everywhere on `[0, 1]`. -/
theorem eqOn_equidistMeshMap_of_isEquidistributing {t : ℝ → ℝ}
    (ht_diff : DifferentiableOn ℝ t (Icc 0 1)) (heq : IsEquidistributing g T t) :
    EqOn t (equidistMeshMap g T) (Icc 0 1) := by
  rcases heq with ⟨ht0, ht1, ht_mono, ht_ode⟩
  have ht_oo : ∀ ξ ∈ Ioo (0 : ℝ) 1, t ξ ∈ Ioo 0 T := fun ξ hξ ↦
    ⟨ht0 ▸ ht_mono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hξ) hξ.1,
      ht1 ▸ ht_mono (Ioo_subset_Icc_self hξ) (right_mem_Icc.mpr zero_le_one) hξ.2⟩
  have ht_ode_oo : ∀ ξ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt t (monitorTotal g T * (g (t ξ))⁻¹) ξ := fun ξ hξ ↦ by
    have hmem : ξ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hξ
    have hd := (ht_diff ξ hmem).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hξ.1 hξ.2)
    have hgne : g (t ξ) ≠ 0 := (hpos _ (Ioo_subset_Icc_self (ht_oo ξ hξ))).ne'
    have hval : derivWithin t (Icc 0 1) ξ = monitorTotal g T * (g (t ξ))⁻¹ := by
      rw [← ht_ode ξ hmem]; field_simp [hgne]
    rwa [hval] at hd
  exact (NumericalAnalysis.eq_equidistPhysMap_of_hasDerivAt_ode hT
    (hg.inv₀ fun s hs ↦ (hpos s hs).ne') (fun s hs ↦ inv_pos.mpr (hpos s hs))
    ht_diff.continuousOn ht0 ht1 ht_oo ht_ode_oo).2

end EquidistMeshMapProps

/-- **Second-order smoothness of `equidistMeshMap`**: if `g` is `C¹` and strictly positive on
`[0, T]` (`0 < T`), then `equidistMeshMap g T` is `C²` on `[0, 1]`. -/
theorem contDiffOn_two_equidistMeshMap {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : ContDiffOn ℝ 1 g (Icc 0 T)) (hpos : ∀ s ∈ Icc 0 T, 0 < g s) :
    ContDiffOn ℝ 2 (equidistMeshMap g T) (Icc 0 1) := by
  have hc1 := contDiffOn_one_equidistMeshMap hT hg.continuousOn hpos
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨hc1.differentiableOn one_ne_zero, fun h ↦ absurd h (by decide), ?_⟩
  exact (contDiffOn_const.div
    (hg.comp hc1 fun _ hξ ↦ equidistMeshMap_mem_Icc hT hg.continuousOn hpos hξ)
    fun _ hξ ↦ (hpos _ (equidistMeshMap_mem_Icc hT hg.continuousOn hpos hξ)).ne').congr
    fun _ hξ ↦ derivWithin_equidistMeshMap hT hg.continuousOn hpos hξ

/-- Benchmark exponential energy history `E₁(t) = exp(-t)` from `\label{fig:Monitors}`. -/
noncomputable def expEnergyHistory (t : ℝ) : ℝ :=
  Real.exp (-t)

theorem expEnergyHistory_def (t : ℝ) : expEnergyHistory t = Real.exp (-t) :=
  rfl

/-- `expEnergyHistory` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_expEnergyHistory : ContDiff ℝ ⊤ expEnergyHistory := by
  rw [funext expEnergyHistory_def]; fun_prop

/-- Exact derivative `deriv expEnergyHistory t = -exp(-t)`. -/
@[simp]
theorem deriv_expEnergyHistory (t : ℝ) : deriv expEnergyHistory t = -Real.exp (-t) := by
  rw [funext expEnergyHistory_def]
  exact (((Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_id t).neg).congr_deriv (by simp)).deriv

/-- `|deriv expEnergyHistory t| = exp(-t) > 0` everywhere on `ℝ`. -/
theorem abs_deriv_expEnergyHistory (t : ℝ) : |deriv expEnergyHistory t| = Real.exp (-t) := by
  rw [deriv_expEnergyHistory, abs_neg, abs_of_pos (Real.exp_pos _)]

/-- Total dissipation monitor of `expEnergyHistory` on `[0, T]` is `1 - exp(-T)`. -/
theorem monitorTotal_abs_deriv_expEnergyHistory (T : ℝ) :
    monitorTotal (fun s ↦ |deriv expEnergyHistory s|) T = 1 - Real.exp (-T) := by
  simp_rw [monitorTotal_def, abs_deriv_expEnergyHistory]
  have hd : ∀ s ∈ uIcc 0 T,
      HasDerivAt (fun r : ℝ ↦ -Real.exp (-r)) (Real.exp (-s)) s := fun s _ ↦
    (((Real.hasDerivAt_exp (-s)).scomp s (hasDerivAt_id s).neg).neg).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T)]
  simp [sub_eq_add_neg, add_comm]

/-- Closed-form equidistributing mesh map for `E₁(t) = exp(-t)` on `[0, T]` (`0 < T`):
`equidistMeshMap (fun s ↦ |deriv expEnergyHistory s|) T ξ = -log (1 - ξ * (1 - exp(-T)))`. -/
theorem equidistMeshMap_abs_deriv_expEnergyHistory {T ξ : ℝ} (hT : 0 < T)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    equidistMeshMap (fun s ↦ |deriv expEnergyHistory s|) T ξ =
      -Real.log (1 - ξ * (1 - Real.exp (-T))) := by
  let g : ℝ → ℝ := fun s ↦ |deriv expEnergyHistory s|
  have hg_cont : ContinuousOn g (Icc 0 T) := by simp_rw [g, abs_deriv_expEnergyHistory]; fun_prop
  have hg_pos : ∀ s ∈ Icc 0 T, 0 < g s := fun s _ ↦ by
    dsimp only [g]; rw [abs_deriv_expEnergyHistory]; exact Real.exp_pos _
  set σ : ℝ := 1 - Real.exp (-T)
  have hσ_pos : 0 < σ := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)]
  have harg_pos : ∀ η ∈ Icc (0 : ℝ) 1, 0 < 1 - η * σ := fun η hη ↦ by
    nlinarith [hη.1, hη.2, hσ_pos, Real.exp_pos (-T)]
  let τ : ℝ → ℝ := fun η ↦ -Real.log (1 - η * σ)
  have hτ_deriv : ∀ η ∈ Icc (0 : ℝ) 1, HasDerivWithinAt τ (σ / (1 - η * σ)) (Icc 0 1) η :=
    fun η hη ↦ by
      have hd_in : HasDerivAt (fun r : ℝ ↦ 1 - r * σ) (-σ) η := by
        simpa using ((hasDerivAt_id η).mul_const σ).const_sub 1
      exact ((hd_in.log (harg_pos η hη).ne').neg.congr_deriv (by ring)).hasDerivWithinAt
  have hτ_eq : IsEquidistributing g T τ := by
    refine ⟨by simp [τ], ?_, fun η₁ _ η₂ hη₂ hlt ↦ neg_lt_neg_iff.mpr
      (Real.log_lt_log (harg_pos η₂ hη₂) (by nlinarith)), fun η hη ↦ ?_⟩
    · dsimp only [τ, σ]
      rw [show 1 - 1 * (1 - Real.exp (-T)) = Real.exp (-T) by ring, Real.log_exp, neg_neg]
    · rw [(hτ_deriv η hη).derivWithin (uniqueDiffOn_Icc zero_lt_one η hη),
        monitorTotal_abs_deriv_expEnergyHistory]
      dsimp only [g, τ]
      rw [abs_deriv_expEnergyHistory, neg_neg, Real.exp_log (harg_pos η hη)]
      exact mul_div_cancel₀ σ (harg_pos η hη).ne'
  exact (eqOn_equidistMeshMap_of_isEquidistributing hT hg_cont hg_pos
    (fun η hη ↦ (hτ_deriv η hη).differentiableWithinAt) hτ_eq hξ).symm

/-- Benchmark hyperbolic-tangent energy history `E₂(t) = tanh(10 - t)` from
`\label{fig:Monitors}`. -/
noncomputable def tanhEnergyHistory (t : ℝ) : ℝ :=
  Real.tanh (10 - t)

theorem tanhEnergyHistory_def (t : ℝ) : tanhEnergyHistory t = Real.tanh (10 - t) :=
  rfl

private lemma hasDerivAt_tanhEnergyHistory (t : ℝ) :
    HasDerivAt tanhEnergyHistory (-((Real.cosh (10 - t)) ^ 2)⁻¹) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 10 - s) (-1) t := (hasDerivAt_id t).const_sub 10
  have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (10 - s)) (-Real.cosh (10 - t)) t :=
    ((Real.hasDerivAt_sinh (10 - t)).scomp t hsub).congr_deriv (by simp)
  have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (10 - s)) (-Real.sinh (10 - t)) t :=
    ((Real.hasDerivAt_cosh (10 - t)).scomp t hsub).congr_deriv (by simp)
  have hc_ne : Real.cosh (10 - t) ≠ 0 := (Real.cosh_pos (10 - t)).ne'
  have hdiv := hsinh.div hcosh hc_ne
  have hfun : ((fun s : ℝ ↦ Real.sinh (10 - s)) / fun s : ℝ ↦ Real.cosh (10 - s)) =
      tanhEnergyHistory := by
    ext s; change Real.sinh (10 - s) / Real.cosh (10 - s) = tanhEnergyHistory s
    rw [tanhEnergyHistory_def, Real.tanh_eq_sinh_div_cosh]
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  have hid := Real.cosh_sq_sub_sinh_sq (10 - t)
  field_simp [hc_ne]; linarith

/-- `tanhEnergyHistory` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_tanhEnergyHistory : ContDiff ℝ ⊤ tanhEnergyHistory := by
  have hfun : tanhEnergyHistory = fun s : ℝ ↦ Real.sinh (10 - s) / Real.cosh (10 - s) := by
    ext s; rw [tanhEnergyHistory_def, Real.tanh_eq_sinh_div_cosh]
  rw [hfun]
  exact (Real.contDiff_sinh.comp (contDiff_const.sub contDiff_id)).div
    (Real.contDiff_cosh.comp (contDiff_const.sub contDiff_id))
    fun s ↦ (Real.cosh_pos (10 - s)).ne'

/-- Exact derivative `deriv tanhEnergyHistory t = -((cosh (10 - t)) ^ 2)⁻¹ < 0`. -/
theorem deriv_tanhEnergyHistory (t : ℝ) :
    deriv tanhEnergyHistory t = -((Real.cosh (10 - t)) ^ 2)⁻¹ :=
  (hasDerivAt_tanhEnergyHistory t).deriv

/-- `|deriv tanhEnergyHistory t|` is strictly positive everywhere on `ℝ`. -/
theorem abs_deriv_tanhEnergyHistory_pos (t : ℝ) : 0 < |deriv tanhEnergyHistory t| := by
  have hpos : 0 < ((Real.cosh (10 - t)) ^ 2)⁻¹ := inv_pos.mpr (pow_pos (Real.cosh_pos _) 2)
  rwa [deriv_tanhEnergyHistory, abs_neg, abs_of_pos hpos]

/-- Total dissipation monitor of `tanhEnergyHistory` on `[0, T]` is `tanh 10 - tanh (10 - T)`. -/
theorem monitorTotal_abs_deriv_tanhEnergyHistory (T : ℝ) :
    monitorTotal (fun s ↦ |deriv tanhEnergyHistory s|) T =
      Real.tanh 10 - Real.tanh (10 - T) := by
  rw [monitorTotal_def]
  have heq : ∀ s, |deriv tanhEnergyHistory s| = ((Real.cosh (10 - s)) ^ 2)⁻¹ := fun s ↦ by
    rw [deriv_tanhEnergyHistory, abs_neg,
      abs_of_pos (inv_pos.mpr (pow_pos (Real.cosh_pos _) 2))]
  simp_rw [heq]
  have hd : ∀ s ∈ uIcc 0 T,
      HasDerivAt (fun r ↦ -tanhEnergyHistory r) (((Real.cosh (10 - s)) ^ 2)⁻¹) s := fun s _ ↦
    (hasDerivAt_tanhEnergyHistory s).neg.congr_deriv (neg_neg _)
  have hint : IntervalIntegrable (fun s ↦ ((Real.cosh (10 - s)) ^ 2)⁻¹) volume 0 T :=
    (Continuous.inv₀ ((Real.continuous_cosh.comp (continuous_const.sub continuous_id)).pow 2)
      fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [tanhEnergyHistory_def, sub_eq_add_neg, add_comm]

end MonitorEquidistribution

end Papers.arxiv_2610_30454
