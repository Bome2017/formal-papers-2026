module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Defs
public import PaperLib.Probability.PointProcess.ContinuumGibbs.Basic
public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.MeasureTheory.Function.Coarea.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Morrey's Hydrodynamic Limit: Foundational Carriers, Assumptions, and Open Conjectures

Core definitions, scaling laws, microscopic dynamics, constrained phase-space measures, structural
assumptions, and open conjectures from *Morrey's Derivation of Hydrodynamics from Statistical
Mechanics: A Modern Exposition* (`arXiv:2608.10612`, Sections 1, 3, 4, 5, 6).

## Main declarations

* `Papers.«arxiv-2608.10612».HasMorreyScaling`,
  `Papers.«arxiv-2608.10612».HasMorreyPairPotential`: scaling law `(1.1)` and potential
  Assumption 1 (`\label{Phi}`, `(1.2)`), with non-vacuity witnesses (`r ^ (-s)` and sign-changing
  `r ^ (-6) - 2 * r ^ (-4)`) and bridge to `ProbabilityTheory.IsSymmetricPairPotential`.
* `Papers.«arxiv-2608.10612».interactionEnergy`, `Papers.«arxiv-2608.10612».totalMomentum`,
  `Papers.«arxiv-2608.10612».totalEnergy`, `Papers.«arxiv-2608.10612».IsNewtonFlowSolution`:
  Newtonian $N$-particle phase dynamics `(1.3)` on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2608.10612».koopmanPullback`, `Papers.«arxiv-2608.10612».liouvilleOp`,
  `Papers.«arxiv-2608.10612».gibbsDensity`, `Papers.«arxiv-2608.10612».IsLocalEquilibrium`:
  Koopman duality `(1.7)`–`(1.8)`, Gibbs density `(1.9)`, and local equilibrium `(1.10)`–`(1.12)`.
* `Papers.«arxiv-2608.10612».cellMass`, `Papers.«arxiv-2608.10612».cellMomentum`,
  `Papers.«arxiv-2608.10612».cellEnergy`, `Papers.«arxiv-2608.10612».IsCellDecomposition`,
  `Papers.«arxiv-2608.10612».constraintManifold`,
  `Papers.«arxiv-2608.10612».pieceManifold`,
  `Papers.«arxiv-2608.10612».constrainedPieceMeasure`,
  `Papers.«arxiv-2608.10612».constrainedPhaseMeasure`: cell observables, cell decomposition
  Assumption 2, constraint manifold, and coarea phase-space measure.
* `Papers.«arxiv-2608.10612».fourierMassDiscrete`,
  `Papers.«arxiv-2608.10612».fourierMomentumDiscrete`,
  `Papers.«arxiv-2608.10612».fourierEnergyDiscrete`,
  `Papers.«arxiv-2608.10612».FourierEnergyCompactnessConjecture`: discrete Fourier transforms
  and Open Conjecture 1.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - `(1.1)` (lines 91–93): `HasMorreyScaling`, `rescaledPotential`.
  - `\label{Phi}` / `(1.2)` (lines 96–107): `HasMorreyPairPotential`, inverse-power & LJ witnesses.
  - `(1.3)` (lines 113–135): `interactionEnergy`, `totalMomentum`, `totalEnergy`,
    `IsNewtonFlowSolution`.
  - `(1.7)`–`(1.9)` (lines 189–249): `koopmanPullback`, `liouvilleOp`, `gibbsDensity`.
  - `\label{def:localequi}` / `(1.10)`–`(1.12)` (lines 287–351): `IsLocalEquilibrium`.
  - `(3.0)`–`(3.6)` (lines 769–892): `cellMass`–`constrainedPhaseMeasure`,
    `fourierMassDiscrete`–`fourierEnergyDiscrete`.
  - `\label{conj1}` (lines 1018–1020): `FourierEnergyCompactnessConjecture`.

## Formalization notes

* Equation `(1.3)` Hamiltonian (line 133) omits the mass factor `m_N` on the potential term, while
  the proof of Theorem A.2 (line 3135) omits `K`; `totalEnergy` uses `(m / 2) ∑ ‖uᵢ‖² + m H_N`
  matching the equations of motion `(1.3)` and `(2.7)`/`(3.0)`.
* Equation `(3.0)` `D_N^5` (line 774) omits `k ≠ i` in the inner sum.
* Section 3.1 (lines 836–840) states `5 ν_N` smooth constraints (`6N - 5ν_N` dimension), whereas
  the mass constraints `(3.1a)` are locally constant cell counts partitioning `M_N` into
  `4 ν_N`-codimensional labeled manifolds `M_{J_N}` (`6N - 4ν_N` dimension, as in `(5.11)`).

See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`) for details.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Spatial Carriers, Scaling Law, and Pair-Potential Assumption -/

/-- Three-dimensional Euclidean configuration/velocity space `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Spatial configuration of `N` particles in `(ℝ³)^N`. -/
abbrev Config3 (N : ℕ) : Type := Fin N → Space3

/-- Phase-space point `(x, u) ∈ (ℝ³)^N × (ℝ³)^N` for `N` particles. -/
abbrev Phase3 (N : ℕ) : Type := Config3 N × Config3 N

/-- Morrey scaling law: particle mass `m_N = D * ε_N ^ 3`, `ε_N → 0⁺`, and bounded total
mass `N * m_N ≤ M` as `N → ∞`. -/
def HasMorreyScaling (D : ℝ) (ε mN : ℕ → ℝ) : Prop :=
  0 < D ∧ (∀ N, 0 < ε N) ∧ Tendsto ε atTop (𝓝[>] 0) ∧
    (∀ N, mN N = D * (ε N) ^ 3) ∧ ∃ M > 0, ∀ N : ℕ, (N : ℝ) * mN N ≤ M

@[simp, grind =]
theorem hasMorreyScaling_iff (D : ℝ) (ε mN : ℕ → ℝ) :
    HasMorreyScaling D ε mN ↔
      0 < D ∧ (∀ N, 0 < ε N) ∧ Tendsto ε atTop (𝓝[>] 0) ∧
        (∀ N, mN N = D * (ε N) ^ 3) ∧ ∃ M > 0, ∀ N : ℕ, (N : ℝ) * mN N ≤ M := Iff.rfl

/-- Microscopic rescaled pair potential `Φ_N(r) = (K / m_N) * Φ(r / ε)` satisfying
`m_N * Φ_N(r) = K * Φ(r / ε)`. -/
def rescaledPotential (K mN ε : ℝ) (Φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (K / mN) * Φ (r / ε)

theorem rescaledPotential_def (K mN ε : ℝ) (Φ : ℝ → ℝ) (r : ℝ) :
    rescaledPotential K mN ε Φ r = (K / mN) * Φ (r / ε) := rfl

theorem mul_rescaledPotential_eq {K mN ε : ℝ} (hm : mN ≠ 0) (Φ : ℝ → ℝ) (r : ℝ) :
    mN * rescaledPotential K mN ε Φ r = K * Φ (r / ε) := by
  rw [rescaledPotential_def]; field_simp [hm]

/-- Short-range pair-potential hypothesis: for some `s > 3` and `δ > 0`, `Φ` is `C¹` on `(0, ∞)`
with `r^s Φ(r) → +∞` as `r → 0⁺`, `r^s Φ(r) → 0` and `r^{s+1} Φ'(r) → 0` as `r → +∞`, and
`limsup_{r → 0⁺} |r Φ'(r)| / Φ(r) = δ`. -/
def HasMorreyPairPotential (Φ Φ' : ℝ → ℝ) (s δ : ℝ) : Prop :=
  3 < s ∧ 0 < δ ∧
    (∀ r > 0, HasDerivAt Φ (Φ' r) r) ∧
    ContinuousOn Φ' (Ioi 0) ∧
    Tendsto (fun r ↦ r ^ s * Φ r) (𝓝[>] 0) atTop ∧
    Tendsto (fun r ↦ r ^ s * Φ r) atTop (𝓝 0) ∧
    Tendsto (fun r ↦ r ^ (s + 1) * Φ' r) atTop (𝓝 0) ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun r ↦ |r * Φ' r| / Φ r) ∧
    Filter.limsup (fun r ↦ |r * Φ' r| / Φ r) (𝓝[>] 0) = δ

@[simp, grind =]
theorem hasMorreyPairPotential_iff (Φ Φ' : ℝ → ℝ) (s δ : ℝ) :
    HasMorreyPairPotential Φ Φ' s δ ↔
      3 < s ∧ 0 < δ ∧
        (∀ r > 0, HasDerivAt Φ (Φ' r) r) ∧
        ContinuousOn Φ' (Ioi 0) ∧
        Tendsto (fun r ↦ r ^ s * Φ r) (𝓝[>] 0) atTop ∧
        Tendsto (fun r ↦ r ^ s * Φ r) atTop (𝓝 0) ∧
        Tendsto (fun r ↦ r ^ (s + 1) * Φ' r) atTop (𝓝 0) ∧
        IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun r ↦ |r * Φ' r| / Φ r) ∧
        Filter.limsup (fun r ↦ |r * Φ' r| / Φ r) (𝓝[>] 0) = δ := Iff.rfl

/-- Bridge from Morrey's radial pair potential `Φ` at scale `ε` to the canonical continuum Gibbs
carrier `ProbabilityTheory.IsSymmetricPairPotential`. -/
def pairPotentialENNReal (Φ : ℝ → ℝ) (ε : ℝ) (x y : Space3) : ℝ≥0∞ :=
  ENNReal.ofReal (Φ (‖x - y‖ / ε))

theorem pairPotentialENNReal_def (Φ : ℝ → ℝ) (ε : ℝ) (x y : Space3) :
    pairPotentialENNReal Φ ε x y = ENNReal.ofReal (Φ (‖x - y‖ / ε)) := rfl

theorem isSymmetricPairPotential_pairPotentialENNReal (Φ : ℝ → ℝ) (ε : ℝ) :
    IsSymmetricPairPotential (pairPotentialENNReal Φ ε) :=
  isSymmetricPairPotential_iff.mpr fun x y ↦ by
    simp only [pairPotentialENNReal_def, norm_sub_rev]

/-! ### 2. Non-Vacuity Witnesses for Assumption 1 -/

private lemma tendsto_rpow_neg_atTop_nhdsWithin {α : ℝ} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ r ^ (-α)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun y : ℝ ↦ y ^ α) atTop atTop := tendsto_rpow_atTop hα
  refine (h2.comp h1).congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le]

/-- Canonical inverse-power witness (`Φ(r) = r ^ (-σ)` for `σ > 3`) satisfying
`HasMorreyPairPotential` with exponent `s = (3 + σ) / 2` and `δ = σ`. -/
theorem hasMorreyPairPotential_rpow_neg {σ : ℝ} (hσ : 3 < σ) :
    HasMorreyPairPotential (fun r ↦ r ^ (-σ)) (fun r ↦ -σ * r ^ (-σ - 1))
      ((3 + σ) / 2) σ := by
  have hσ0 : 0 < σ := by linarith
  have hs3 : 3 < (3 + σ) / 2 := by linarith
  have hdiff_exp : 0 < σ - (3 + σ) / 2 := by linarith
  have hratio_eq : ∀ r : ℝ, 0 < r → |r * (-σ * r ^ (-σ - 1))| / r ^ (-σ) = σ := by
    intro r hr
    have hrr : r * (-σ * r ^ (-σ - 1)) = -σ * r ^ (-σ) := by
      calc r * (-σ * r ^ (-σ - 1))
          = -σ * (r ^ (1 : ℝ) * r ^ (-σ - 1)) := by rw [Real.rpow_one]; ring
        _ = -σ * r ^ (-σ) := by rw [← Real.rpow_add hr]; congr 2; ring
    rw [hrr, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _), abs_neg, abs_of_pos hσ0]
    field_simp [(Real.rpow_pos_of_pos hr (-σ)).ne']
  have hev_ratio : (fun r : ℝ ↦ |r * (-σ * r ^ (-σ - 1))| / r ^ (-σ)) =ᶠ[𝓝[>] 0] fun _ ↦ σ :=
    eventually_nhdsWithin_of_forall fun r hr ↦ hratio_eq r hr
  have hlim_ratio : Tendsto (fun r : ℝ ↦ |r * (-σ * r ^ (-σ - 1))| / r ^ (-σ))
      (𝓝[>] 0) (𝓝 σ) :=
    tendsto_const_nhds.congr' hev_ratio.symm
  refine ⟨hs3, hσ0, fun r hr ↦ ?_, ?_, ?_, ?_, ?_, ?_, hlim_ratio.limsup_eq⟩
  · simpa using Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hr.ne')
  · exact continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦ Or.inl hr.ne')
  · have hev : (fun r : ℝ ↦ r ^ ((3 + σ) / 2) * r ^ (-σ)) =ᶠ[𝓝[>] 0]
        fun r ↦ r ^ (-(σ - (3 + σ) / 2)) :=
      eventually_nhdsWithin_of_forall fun r hr ↦ by
        dsimp only; rw [← Real.rpow_add hr]; congr 1; ring
    exact (tendsto_rpow_neg_atTop_nhdsWithin hdiff_exp).congr' hev.symm
  · have hev : (fun r : ℝ ↦ r ^ ((3 + σ) / 2) * r ^ (-σ)) =ᶠ[atTop]
        fun r ↦ r ^ (-(σ - (3 + σ) / 2)) :=
      (eventually_gt_atTop 0).mono fun r hr ↦ by
        dsimp only; rw [← Real.rpow_add hr]; congr 1; ring
    exact (tendsto_rpow_neg_atTop hdiff_exp).congr' hev.symm
  · have hev : (fun r : ℝ ↦ r ^ ((3 + σ) / 2 + 1) * (-σ * r ^ (-σ - 1))) =ᶠ[atTop]
        fun r ↦ -σ * r ^ (-(σ - (3 + σ) / 2)) :=
      (eventually_gt_atTop 0).mono fun r hr ↦ by
        dsimp only
        rw [← mul_assoc, mul_comm (r ^ ((3 + σ) / 2 + 1)) (-σ), mul_assoc,
          ← Real.rpow_add hr]
        congr 2; ring
    have hlim : Tendsto (fun r : ℝ ↦ -σ * r ^ (-(σ - (3 + σ) / 2))) atTop (𝓝 (-σ * 0)) :=
      tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hdiff_exp)
    simpa only [mul_zero] using hlim.congr' hev.symm
  · exact ⟨σ, eventually_map.mpr (hev_ratio.mono fun _ h ↦ h.le)⟩

/-- Sign-changing Lennard-Jones-type witness `Φ(r) = r ^ (-6) - 2 * r ^ (-4)` satisfying
`HasMorreyPairPotential` with `s = 7/2`, `δ = 6`, and strictly negative minimum `Φ(1) = -1`. -/
theorem hasMorreyPairPotential_lennardJones_witness :
    HasMorreyPairPotential (fun r ↦ r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ))
      (fun r ↦ -6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ)) (7 / 2) 6 ∧
      (fun r : ℝ ↦ r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ)) 1 = -1 := by
  have h72 : (3 : ℝ) < 7 / 2 := by norm_num
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hratio_eq : ∀ r : ℝ, 0 < r →
      |r * (-6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ))| / (r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ)) =
        |6 - 8 * r ^ (2 : ℝ)| / (1 - 2 * r ^ (2 : ℝ)) := by
    intro r hr
    have hr6 : r ^ (-6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr (-6 : ℝ)).ne'
    have hr4 : r ^ (-4 : ℝ) = r ^ (-6 : ℝ) * r ^ (2 : ℝ) := by
      rw [← Real.rpow_add hr]; congr 1; norm_num
    have hr7 : r * r ^ (-7 : ℝ) = r ^ (-6 : ℝ) := by
      calc r * r ^ (-7 : ℝ) = r ^ (1 : ℝ) * r ^ (-7 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (-6 : ℝ) := by rw [← Real.rpow_add hr]; congr 1; norm_num
    have hr5 : r * r ^ (-5 : ℝ) = r ^ (-6 : ℝ) * r ^ (2 : ℝ) := by
      calc r * r ^ (-5 : ℝ) = r ^ (1 : ℝ) * r ^ (-5 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (-6 : ℝ) * r ^ (2 : ℝ) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; norm_num
    have hnum : r * (-6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ)) =
        -(r ^ (-6 : ℝ) * (6 - 8 * r ^ (2 : ℝ))) := by
      calc r * (-6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ))
          = -6 * (r * r ^ (-7 : ℝ)) + 8 * (r * r ^ (-5 : ℝ)) := by ring
        _ = -(r ^ (-6 : ℝ) * (6 - 8 * r ^ (2 : ℝ))) := by rw [hr7, hr5]; ring
    have hden : r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ) = r ^ (-6 : ℝ) * (1 - 2 * r ^ (2 : ℝ)) := by
      rw [hr4]; ring
    rw [hnum, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr (-6 : ℝ)), hden]
    field_simp [hr6]
  have hcont_at0 : ContinuousWithinAt
      (fun r : ℝ ↦ |6 - 8 * r ^ (2 : ℝ)| / (1 - 2 * r ^ (2 : ℝ))) (Ioi 0) 0 := by
    have hnum_c : Continuous fun r : ℝ ↦ |6 - 8 * r ^ (2 : ℝ)| :=
      (continuous_const.sub (continuous_const.mul (continuous_id.rpow_const
        fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2)))).abs
    have hden_c : Continuous fun r : ℝ ↦ 1 - 2 * r ^ (2 : ℝ) :=
      continuous_const.sub (continuous_const.mul (continuous_id.rpow_const
        fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2)))
    exact (hnum_c.continuousWithinAt.div hden_c.continuousWithinAt (by norm_num))
  have hlim_ratio : Tendsto
      (fun r : ℝ ↦ |r * (-6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ))| /
        (r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ))) (𝓝[>] 0) (𝓝 6) := by
    have hlim2 : Tendsto (fun r : ℝ ↦ |6 - 8 * r ^ (2 : ℝ)| / (1 - 2 * r ^ (2 : ℝ)))
        (𝓝[>] 0) (𝓝 6) := by
      simpa using hcont_at0.tendsto
    exact hlim2.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hratio_eq r hr).symm)
  have hPhi : HasMorreyPairPotential (fun r ↦ r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ))
      (fun r ↦ -6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ)) (7 / 2) 6 := by
    refine ⟨h72, h6, fun r hr ↦ ?_, ?_, ?_, ?_, ?_, ?_, hlim_ratio.limsup_eq⟩
    · have d1 := Real.hasDerivAt_rpow_const (p := (-6 : ℝ)) (Or.inl hr.ne')
      have d2 := (Real.hasDerivAt_rpow_const (p := (-4 : ℝ)) (Or.inl hr.ne')).const_mul (2 : ℝ)
      convert d1.sub d2 using 1
      norm_num; ring
    · refine (continuousOn_const.mul (continuousOn_id.rpow_const
          (p := (-7 : ℝ)) fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')).add
          (continuousOn_const.mul (continuousOn_id.rpow_const
            (p := (-5 : ℝ)) fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne'))
    · have hev : (fun r : ℝ ↦ r ^ (7 / 2 : ℝ) * (r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ))) =ᶠ[𝓝[>] 0]
          fun r ↦ r ^ (-(5 / 2 : ℝ)) * (1 - 2 * r ^ (2 : ℝ)) :=
        eventually_nhdsWithin_of_forall fun r hr ↦ by
          dsimp only
          have h1 : r ^ (7 / 2 : ℝ) * r ^ (-6 : ℝ) = r ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr]; congr 1; norm_num
          have h2 : r ^ (7 / 2 : ℝ) * r ^ (-4 : ℝ) = r ^ (-(5 / 2 : ℝ)) * r ^ (2 : ℝ) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; norm_num
          calc r ^ (7 / 2 : ℝ) * (r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ))
              = r ^ (7 / 2 : ℝ) * r ^ (-6 : ℝ) - 2 * (r ^ (7 / 2 : ℝ) * r ^ (-4 : ℝ)) := by ring
            _ = r ^ (-(5 / 2 : ℝ)) * (1 - 2 * r ^ (2 : ℝ)) := by rw [h1, h2]; ring
      have h1c : Continuous fun r : ℝ ↦ 1 - 2 * r ^ (2 : ℝ) :=
        continuous_const.sub (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2)))
      have hc : Tendsto (fun r : ℝ ↦ 1 - 2 * r ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
        simpa using (h1c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      exact ((tendsto_rpow_neg_atTop_nhdsWithin (by norm_num : (0 : ℝ) < 5 / 2)).atTop_mul_pos
        (show (0 : ℝ) < 1 by norm_num) hc).congr' hev.symm
    · have hev : (fun r : ℝ ↦ r ^ (7 / 2 : ℝ) * (r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ))) =ᶠ[atTop]
          fun r ↦ r ^ (-(5 / 2 : ℝ)) - 2 * r ^ (-(1 / 2 : ℝ)) :=
        (eventually_gt_atTop 0).mono fun r hr ↦ by
          dsimp only
          have h1 : r ^ (7 / 2 : ℝ) * r ^ (-6 : ℝ) = r ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr]; congr 1; norm_num
          have h2 : r ^ (7 / 2 : ℝ) * r ^ (-4 : ℝ) = r ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr]; congr 1; norm_num
          calc r ^ (7 / 2 : ℝ) * (r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ))
              = r ^ (7 / 2 : ℝ) * r ^ (-6 : ℝ) - 2 * (r ^ (7 / 2 : ℝ) * r ^ (-4 : ℝ)) := by ring
            _ = r ^ (-(5 / 2 : ℝ)) - 2 * r ^ (-(1 / 2 : ℝ)) := by rw [h1, h2]
      have h0 : Tendsto (fun r : ℝ ↦ r ^ (-(5 / 2 : ℝ)) - 2 * r ^ (-(1 / 2 : ℝ))) atTop
          (𝓝 (0 - 2 * 0)) :=
        (tendsto_rpow_neg_atTop (by norm_num)).sub
          (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num)))
      simpa only [mul_zero, sub_zero] using h0.congr' hev.symm
    · have hev : (fun r : ℝ ↦ r ^ ((7 / 2 : ℝ) + 1) * (-6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ)))
          =ᶠ[atTop] fun r ↦ -6 * r ^ (-(5 / 2 : ℝ)) + 8 * r ^ (-(1 / 2 : ℝ)) :=
        (eventually_gt_atTop 0).mono fun r hr ↦ by
          dsimp only
          have h1 : r ^ ((7 / 2 : ℝ) + 1) * r ^ (-7 : ℝ) = r ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr]; congr 1; norm_num
          have h2 : r ^ ((7 / 2 : ℝ) + 1) * r ^ (-5 : ℝ) = r ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr]; congr 1; norm_num
          calc r ^ ((7 / 2 : ℝ) + 1) * (-6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ))
              = -6 * (r ^ ((7 / 2 : ℝ) + 1) * r ^ (-7 : ℝ)) +
                  8 * (r ^ ((7 / 2 : ℝ) + 1) * r ^ (-5 : ℝ)) := by ring
            _ = -6 * r ^ (-(5 / 2 : ℝ)) + 8 * r ^ (-(1 / 2 : ℝ)) := by rw [h1, h2]
      have h0 : Tendsto (fun r : ℝ ↦ -6 * r ^ (-(5 / 2 : ℝ)) + 8 * r ^ (-(1 / 2 : ℝ))) atTop
          (𝓝 (-6 * 0 + 8 * 0)) :=
        (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num))).add
          (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num)))
      simpa only [mul_zero, add_zero] using h0.congr' hev.symm
    · refine ⟨7, eventually_map.mpr ?_⟩
      exact (hlim_ratio.eventually (gt_mem_nhds (by norm_num : (6 : ℝ) < 7))).mono fun _ h ↦ h.le
  exact ⟨hPhi, by norm_num⟩

/-! ### 3. Microscopic N-Particle Hamiltonian, Flow, Koopman/Liouville, and Gibbs -/

/-- Pair interaction Hamiltonian `H_N(x) = (K / 2) ∑_{i ≠ j} Φ(‖xᵢ - xⱼ‖ / ε)`. -/
def interactionEnergy {N : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (x : Config3 N) : ℝ :=
  (K / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Φ (‖x i - x j‖ / ε)

theorem interactionEnergy_def {N : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (x : Config3 N) :
    interactionEnergy K ε Φ x =
      (K / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Φ (‖x i - x j‖ / ε) := rfl

/-- Total microscopic momentum `m ∑ᵢ uᵢ`. -/
def totalMomentum {N : ℕ} (m : ℝ) (u : Config3 N) : Space3 :=
  m • ∑ i : Fin N, u i

theorem totalMomentum_def {N : ℕ} (m : ℝ) (u : Config3 N) :
    totalMomentum m u = m • ∑ i : Fin N, u i := rfl

/-- Total conserved Hamiltonian energy `(m / 2) ∑ᵢ ‖uᵢ‖² + m H_N(x)`. -/
def totalEnergy {N : ℕ} (m K ε : ℝ) (Φ : ℝ → ℝ) (x u : Config3 N) : ℝ :=
  (m / 2) * ∑ i : Fin N, ‖u i‖ ^ 2 + m * interactionEnergy K ε Φ x

theorem totalEnergy_def {N : ℕ} (m K ε : ℝ) (Φ : ℝ → ℝ) (x u : Config3 N) :
    totalEnergy m K ε Φ x u =
      (m / 2) * ∑ i : Fin N, ‖u i‖ ^ 2 + m * interactionEnergy K ε Φ x := rfl

/-- Pairwise force on particle `i`, `-∇_{xᵢ} H_N(x)`. -/
def pairForce {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (x : Config3 N) (i : Fin N) : Space3 :=
  -(K / ε) • ∑ j ∈ Finset.univ.erase i,
    (Φ' (‖x i - x j‖ / ε) / ‖x i - x j‖) • (x i - x j)

theorem pairForce_def {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (x : Config3 N) (i : Fin N) :
    pairForce K ε Φ' x i =
      -(K / ε) • ∑ j ∈ Finset.univ.erase i,
        (Φ' (‖x i - x j‖ / ε) / ‖x i - x j‖) • (x i - x j) := rfl

/-- Newton's equations of motion on a time domain `I`: `xᵢ'(t) = uᵢ(t)` and
`uᵢ'(t) = pairForce K ε Φ' (x t) i`, with pairwise distinct particle positions on `I`. -/
def IsNewtonFlowSolution {N : ℕ} (I : Set ℝ) (K ε : ℝ) (Φ' : ℝ → ℝ)
    (x u : ℝ → Config3 N) : Prop :=
  (∀ t ∈ I, ∀ i j : Fin N, i ≠ j → x t i ≠ x t j) ∧
    (∀ t ∈ I, ∀ i, HasDerivAt (fun τ ↦ x τ i) (u t i) t) ∧
    (∀ t ∈ I, ∀ i, HasDerivAt (fun τ ↦ u τ i) (pairForce K ε Φ' (x t) i) t)

@[simp, grind =]
theorem isNewtonFlowSolution_iff {N : ℕ} (I : Set ℝ) (K ε : ℝ) (Φ' : ℝ → ℝ)
    (x u : ℝ → Config3 N) :
    IsNewtonFlowSolution I K ε Φ' x u ↔
      (∀ t ∈ I, ∀ i j : Fin N, i ≠ j → x t i ≠ x t j) ∧
        (∀ t ∈ I, ∀ i, HasDerivAt (fun τ ↦ x τ i) (u t i) t) ∧
        (∀ t ∈ I, ∀ i, HasDerivAt (fun τ ↦ u τ i) (pairForce K ε Φ' (x t) i) t) := Iff.rfl

/-- Koopman pullback operator `(T_τ^* g)(p) = g(T_τ p)`. -/
def koopmanPullback {α : Type*} (T : ℝ → α → α) (τ : ℝ) (g : α → ℝ) (p : α) : ℝ :=
  g (T τ p)

@[simp, grind =]
theorem koopmanPullback_apply {α : Type*} (T : ℝ → α → α) (τ : ℝ) (g : α → ℝ) (p : α) :
    koopmanPullback T τ g p = g (T τ p) := rfl

/-- Liouville operator `(ℒ g)(x, u) = ∑ⱼ (⟨uⱼ, ∇_{xⱼ} g⟩ + ⟨pairForce j, ∇_{uⱼ} g⟩)`. -/
def liouvilleOp {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (g : Phase3 N → ℝ) (p : Phase3 N) : ℝ :=
  ∑ j : Fin N,
    fderiv ℝ (fun q : Config3 N ↦ g (q, p.2)) p.1 (Pi.single j (p.2 j)) +
  ∑ j : Fin N,
    fderiv ℝ (fun v : Config3 N ↦ g (p.1, v)) p.2 (Pi.single j (pairForce K ε Φ' p.1 j))

theorem liouvilleOp_def {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (g : Phase3 N → ℝ) (p : Phase3 N) :
    liouvilleOp K ε Φ' g p =
      ∑ j : Fin N, fderiv ℝ (fun q : Config3 N ↦ g (q, p.2)) p.1 (Pi.single j (p.2 j)) +
      ∑ j : Fin N,
        fderiv ℝ (fun v : Config3 N ↦ g (p.1, v)) p.2 (Pi.single j (pairForce K ε Φ' p.1 j)) := rfl

/-- Limiting Gibbs `l`-particle density in Eulerian coordinates `(xᵢ, uᵢ)`. -/
def gibbsDensity (K ε : ℝ) (Φ : ℝ → ℝ) {l : ℕ} (g_l : Config3 l → ℝ) (ρ A : ℝ)
    (ubar : Space3) (x u : Config3 l) : ℝ :=
  ρ ^ l * (A / Real.pi) ^ ((3 * l : ℝ) / 2) *
    Real.exp (-A * ∑ i : Fin l, ‖u i - ubar‖ ^ 2) *
    Real.exp (-A * K * ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i, Φ (‖x i - x j‖ / ε)) *
    g_l x

theorem gibbsDensity_def (K ε : ℝ) (Φ : ℝ → ℝ) {l : ℕ} (g_l : Config3 l → ℝ) (ρ A : ℝ)
    (ubar : Space3) (x u : Config3 l) :
    gibbsDensity K ε Φ g_l ρ A ubar x u =
      ρ ^ l * (A / Real.pi) ^ ((3 * l : ℝ) / 2) *
        Real.exp (-A * ∑ i : Fin l, ‖u i - ubar‖ ^ 2) *
        Real.exp (-A * K * ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i, Φ (‖x i - x j‖ / ε)) *
        g_l x := rfl

/-- Local equilibrium distribution predicate on a family of phase-space probability measures `μ_ε`
under dynamics `T_ε`, generator `L_ε`, spatial shift `D_ε`, limiting equilibrium family `ν_eq`,
macroscopic fields `(ρ, u, e)`, local particle number `N_ball`, and local kinetic energy `ι_ball`.
-/
def IsLocalEquilibrium {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) (T : ℝ → ℝ → Ω → Ω) (L : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (Dshift : ℝ → Space3 → Ω → Ω) (ν_eq : ℝ → Space3 → ℝ → Measure Ω)
    (cylTest : (Ω → ℝ) → Prop) (N_ball ι_ball : Space3 → Ω → ℝ≥0∞)
    (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3) (e : ℝ → Space3 → ℝ) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, IsProbabilityMeasure (μ ε)) ∧
  (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t > 0, ∀ g : Ω → ℝ, cylTest g →
    ∀ τ ∈ Icc (0 : ℝ) (ε⁻¹ * t),
      Integrable (fun ω ↦ g (T ε τ ω)) (μ ε) ∧
      Integrable (fun ω ↦ (L ε g) (T ε τ ω)) (μ ε) ∧
      HasDerivAt (fun s ↦ ∫ ω, g (T ε s ω) ∂μ ε) (-(∫ ω, (L ε g) (T ε τ ω) ∂μ ε)) τ) ∧
  ContinuousOn (fun p : ℝ × Space3 ↦ (ρ p.1 p.2, u p.1 p.2, e p.1 p.2))
    (Ici (0 : ℝ) ×ˢ univ) ∧
  (∀ t ≥ 0, ∀ x : Space3, ∀ g : Ω → ℝ, cylTest g →
    (∀ ε ∈ Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ g (Dshift ε (ε⁻¹ • x) (T ε (ε⁻¹ * t) ω))) (μ ε)) ∧
    Integrable g (ν_eq (ρ t x) (u t x) (e t x)) ∧
    Tendsto (fun ε ↦ ∫ ω, g (Dshift ε (ε⁻¹ • x) (T ε (ε⁻¹ * t) ω)) ∂μ ε)
      (𝓝[>] 0) (𝓝 (∫ ω, g ω ∂ν_eq (ρ t x) (u t x) (e t x)))) ∧
  (∀ t > 0, ∃ C : ℝ≥0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : Fin 3 → ℤ,
    ∀ τ ∈ Icc (0 : ℝ) (ε⁻¹ * t),
      ∫⁻ ω, (N_ball (WithLp.toLp 2 (fun i ↦ (z i : ℝ))) (T ε τ ω) ^ 2 +
        ι_ball (WithLp.toLp 2 (fun i ↦ (z i : ℝ))) (T ε τ ω) ^ 2) ∂μ ε ≤ C)

@[simp, grind =]
theorem isLocalEquilibrium_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) (T : ℝ → ℝ → Ω → Ω) (L : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (Dshift : ℝ → Space3 → Ω → Ω) (ν_eq : ℝ → Space3 → ℝ → Measure Ω)
    (cylTest : (Ω → ℝ) → Prop) (N_ball ι_ball : Space3 → Ω → ℝ≥0∞)
    (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3) (e : ℝ → Space3 → ℝ) :
    IsLocalEquilibrium μ T L Dshift ν_eq cylTest N_ball ι_ball ρ u e ↔
      (∀ ε ∈ Ioc (0 : ℝ) 1, IsProbabilityMeasure (μ ε)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t > 0, ∀ g : Ω → ℝ, cylTest g →
        ∀ τ ∈ Icc (0 : ℝ) (ε⁻¹ * t),
          Integrable (fun ω ↦ g (T ε τ ω)) (μ ε) ∧
          Integrable (fun ω ↦ (L ε g) (T ε τ ω)) (μ ε) ∧
          HasDerivAt (fun s ↦ ∫ ω, g (T ε s ω) ∂μ ε)
            (-(∫ ω, (L ε g) (T ε τ ω) ∂μ ε)) τ) ∧
      ContinuousOn (fun p : ℝ × Space3 ↦ (ρ p.1 p.2, u p.1 p.2, e p.1 p.2))
        (Ici (0 : ℝ) ×ˢ univ) ∧
      (∀ t ≥ 0, ∀ x : Space3, ∀ g : Ω → ℝ, cylTest g →
        (∀ ε ∈ Ioc (0 : ℝ) 1,
          Integrable (fun ω ↦ g (Dshift ε (ε⁻¹ • x) (T ε (ε⁻¹ * t) ω))) (μ ε)) ∧
        Integrable g (ν_eq (ρ t x) (u t x) (e t x)) ∧
        Tendsto (fun ε ↦ ∫ ω, g (Dshift ε (ε⁻¹ • x) (T ε (ε⁻¹ * t) ω)) ∂μ ε)
          (𝓝[>] 0) (𝓝 (∫ ω, g ω ∂ν_eq (ρ t x) (u t x) (e t x)))) ∧
      (∀ t > 0, ∃ C : ℝ≥0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : Fin 3 → ℤ,
        ∀ τ ∈ Icc (0 : ℝ) (ε⁻¹ * t),
          ∫⁻ ω, (N_ball (WithLp.toLp 2 (fun i ↦ (z i : ℝ))) (T ε τ ω) ^ 2 +
            ι_ball (WithLp.toLp 2 (fun i ↦ (z i : ℝ))) (T ε τ ω) ^ 2) ∂μ ε ≤ C) :=
  Iff.rfl

/-! ### 4. Cell Observables, Constraint Manifold, Discrete Fourier Transforms, and Conjecture 1 -/

/-- Discrete cell mass `m_N #{i : xᵢ ∈ R}`. -/
def cellMass {N : ℕ} (mN : ℝ) (R : Set Space3) (p : Phase3 N) : ℝ := by
  classical
  exact mN * ((Finset.univ.filter fun i : Fin N ↦ p.1 i ∈ R).card : ℝ)

theorem cellMass_def {N : ℕ} (mN : ℝ) (R : Set Space3) (p : Phase3 N) :
    cellMass mN R p =
      by classical exact mN * ((Finset.univ.filter fun i : Fin N ↦ p.1 i ∈ R).card : ℝ) := rfl

/-- Discrete cell momentum `m_N ∑_{xᵢ ∈ R} uᵢ^α`. -/
def cellMomentum {N : ℕ} (mN : ℝ) (R : Set Space3) (α : Fin 3) (p : Phase3 N) : ℝ := by
  classical
  exact mN * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ p.1 i ∈ R), p.2 i α

theorem cellMomentum_def {N : ℕ} (mN : ℝ) (R : Set Space3) (α : Fin 3) (p : Phase3 N) :
    cellMomentum mN R α p =
      by classical exact mN * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ p.1 i ∈ R), p.2 i α :=
  rfl

/-- Discrete cell energy `(m_N / 2) ∑_{xᵢ ∈ R} (‖uᵢ‖² + K ∑_{k ≠ i} Φ(‖xᵢ - x_k‖ / ε))`. -/
def cellEnergy {N : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (p : Phase3 N) : ℝ := by
  classical
  exact (mN / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ p.1 i ∈ R),
    (‖p.2 i‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase i, Φ (‖p.1 i - p.1 k‖ / ε))

theorem cellEnergy_def {N : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (p : Phase3 N) :
    cellEnergy mN K ε Φ R p =
      by classical
        exact (mN / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ p.1 i ∈ R),
          (‖p.2 i‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase i, Φ (‖p.1 i - p.1 k‖ / ε)) := rfl

/-- Constraint map assembling the `5 ν` cell constraints (mass, 3 momenta, energy) per cell. -/
def cellConstraintMap (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (p : Phase3 N) (q : Fin ν) : Fin 5 → ℝ
  | 0 => cellMass mN (R q) p
  | 1 => cellMomentum mN (R q) 0 p
  | 2 => cellMomentum mN (R q) 1 p
  | 3 => cellMomentum mN (R q) 2 p
  | 4 => cellEnergy mN K ε Φ (R q) p

@[simp, grind =]
theorem cellConstraintMap_zero {N ν : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (p : Phase3 N) (q : Fin ν) :
    cellConstraintMap N ν mN K ε Φ R p q 0 = cellMass mN (R q) p := rfl

@[simp, grind =]
theorem cellConstraintMap_one {N ν : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (p : Phase3 N) (q : Fin ν) :
    cellConstraintMap N ν mN K ε Φ R p q 1 = cellMomentum mN (R q) 0 p := rfl

@[simp, grind =]
theorem cellConstraintMap_two {N ν : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (p : Phase3 N) (q : Fin ν) :
    cellConstraintMap N ν mN K ε Φ R p q 2 = cellMomentum mN (R q) 1 p := rfl

@[simp, grind =]
theorem cellConstraintMap_three {N ν : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (p : Phase3 N) (q : Fin ν) :
    cellConstraintMap N ν mN K ε Φ R p q 3 = cellMomentum mN (R q) 2 p := rfl

@[simp, grind =]
theorem cellConstraintMap_four {N ν : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (p : Phase3 N) (q : Fin ν) :
    cellConstraintMap N ν mN K ε Φ R p q 4 = cellEnergy mN K ε Φ (R q) p := rfl

/-- Target cell-averaged macroscopic vector `(∫_R ρ, ∫_R u^α ρ, ∫_R e ρ)` per cell. -/
def cellMacroTarget (ν : ℕ) (R : Fin ν → Set Space3)
    (ρ : Space3 → ℝ) (ubar : Space3 → Space3) (e : Space3 → ℝ) (q : Fin ν) : Fin 5 → ℝ
  | 0 => ∫ x in R q, ρ x
  | 1 => ∫ x in R q, ubar x 0 * ρ x
  | 2 => ∫ x in R q, ubar x 1 * ρ x
  | 3 => ∫ x in R q, ubar x 2 * ρ x
  | 4 => ∫ x in R q, e x * ρ x

@[simp, grind =]
theorem cellMacroTarget_zero {ν : ℕ} (R : Fin ν → Set Space3) (ρ : Space3 → ℝ)
    (ubar : Space3 → Space3) (e : Space3 → ℝ) (q : Fin ν) :
    cellMacroTarget ν R ρ ubar e q 0 = ∫ x in R q, ρ x := rfl

@[simp, grind =]
theorem cellMacroTarget_one {ν : ℕ} (R : Fin ν → Set Space3) (ρ : Space3 → ℝ)
    (ubar : Space3 → Space3) (e : Space3 → ℝ) (q : Fin ν) :
    cellMacroTarget ν R ρ ubar e q 1 = ∫ x in R q, ubar x 0 * ρ x := rfl

@[simp, grind =]
theorem cellMacroTarget_two {ν : ℕ} (R : Fin ν → Set Space3) (ρ : Space3 → ℝ)
    (ubar : Space3 → Space3) (e : Space3 → ℝ) (q : Fin ν) :
    cellMacroTarget ν R ρ ubar e q 2 = ∫ x in R q, ubar x 1 * ρ x := rfl

@[simp, grind =]
theorem cellMacroTarget_three {ν : ℕ} (R : Fin ν → Set Space3) (ρ : Space3 → ℝ)
    (ubar : Space3 → Space3) (e : Space3 → ℝ) (q : Fin ν) :
    cellMacroTarget ν R ρ ubar e q 3 = ∫ x in R q, ubar x 2 * ρ x := rfl

@[simp, grind =]
theorem cellMacroTarget_four {ν : ℕ} (R : Fin ν → Set Space3) (ρ : Space3 → ℝ)
    (ubar : Space3 → Space3) (e : Space3 → ℝ) (q : Fin ν) :
    cellMacroTarget ν R ρ ubar e q 4 = ∫ x in R q, e x * ρ x := rfl

/-- Constraint manifold `M_N` defined as the preimage of the macroscopic cell targets under
`cellConstraintMap`. -/
def constraintManifold (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (ρ : Space3 → ℝ) (ubar : Space3 → Space3) (e : Space3 → ℝ) : Set (Phase3 N) :=
  cellConstraintMap N ν mN K ε Φ R ⁻¹' {cellMacroTarget ν R ρ ubar e}

@[simp, grind =]
theorem mem_constraintManifold_iff {N ν : ℕ} {mN K ε : ℝ} {Φ : ℝ → ℝ} {R : Fin ν → Set Space3}
    {ρ : Space3 → ℝ} {ubar : Space3 → Space3} {e : Space3 → ℝ} {p : Phase3 N} :
    p ∈ constraintManifold N ν mN K ε Φ R ρ ubar e ↔
      cellConstraintMap N ν mN K ε Φ R p = cellMacroTarget ν R ρ ubar e := Iff.rfl

/-- Contracting cell decomposition: eventually pairwise disjoint, measurable, bounded, positive
volume cells `R_{N,p}` with `ν_N → ∞`, covering every ball eventually, with `diam(R_{N,p}) → 0`
and `ε_N^3 / vol(R_{N,p}) → 0`, such that proper constrained microstates recover the macroscopic
fields along any cell sequence closing to `x₀`. -/
def IsCellDecomposition (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (K : ℝ) (Φ : ℝ → ℝ)
    (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3) (e : ℝ → Space3 → ℝ) : Prop :=
  (∀ᶠ N in atTop, PairwiseDisjoint (univ : Set (Fin (ν N))) (R N) ∧
    ∀ p : Fin (ν N), MeasurableSet (R N p) ∧ Bornology.IsBounded (R N p) ∧
      0 < volume.real (R N p)) ∧
  Tendsto ν atTop atTop ∧
  (∀ rad : ℝ, ∀ᶠ N in atTop, Metric.ball (0 : Space3) rad ⊆ ⋃ p : Fin (ν N), R N p) ∧
  Tendsto (fun N ↦ ⨆ p : Fin (ν N), Metric.diam (R N p)) atTop (𝓝 0) ∧
  Tendsto (fun N ↦ ⨆ p : Fin (ν N), (ε N) ^ 3 / volume.real (R N p)) atTop (𝓝 0) ∧
  (∀ (x₀ : Space3) (t : ℝ) (r : ℕ → Set Space3) (P : ∀ N, Phase3 N),
    0 < ρ t x₀ →
    (∀ᶠ N in atTop, ∃ p : Fin (ν N), r N = R N p ∧ x₀ ∈ closure (r N)) →
    (∀ᶠ N in atTop,
      P N ∈ constraintManifold N (ν N) (mN N) K (ε N) Φ (R N) (ρ t) (u t) (e t)) →
    Tendsto (fun N : ℕ ↦
      (((@Finset.filter (Fin N) (fun i : Fin N ↦
        (P N).1 i ∉ ⋃ p : Fin (ν N), R N p)
        (Classical.decPred _) Finset.univ).card : ℝ) / (N : ℝ)))
      atTop (𝓝 0) →
    Tendsto (fun N ↦ cellMass (mN N) (r N) (P N) / volume.real (r N))
      atTop (𝓝 (ρ t x₀)) ∧
    (∀ α : Fin 3,
      Tendsto (fun N ↦ cellMomentum (mN N) (r N) α (P N) /
        cellMass (mN N) (r N) (P N)) atTop (𝓝 (u t x₀ α))) ∧
    Tendsto (fun N ↦ cellEnergy (mN N) K (ε N) Φ (r N) (P N) /
      cellMass (mN N) (r N) (P N)) atTop (𝓝 (e t x₀)))

theorem isCellDecomposition_iff (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (mN ε : ℕ → ℝ) (K : ℝ) (Φ : ℝ → ℝ)
    (ρ : ℝ → Space3 → ℝ) (u : ℝ → Space3 → Space3) (e : ℝ → Space3 → ℝ) :
    IsCellDecomposition ν R mN ε K Φ ρ u e ↔
      (∀ᶠ N in atTop, PairwiseDisjoint (univ : Set (Fin (ν N))) (R N) ∧
        ∀ p : Fin (ν N), MeasurableSet (R N p) ∧ Bornology.IsBounded (R N p) ∧
          0 < volume.real (R N p)) ∧
      Tendsto ν atTop atTop ∧
      (∀ rad : ℝ, ∀ᶠ N in atTop, Metric.ball (0 : Space3) rad ⊆ ⋃ p : Fin (ν N), R N p) ∧
      Tendsto (fun N ↦ ⨆ p : Fin (ν N), Metric.diam (R N p)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ⨆ p : Fin (ν N), (ε N) ^ 3 / volume.real (R N p)) atTop (𝓝 0) ∧
      (∀ (x₀ : Space3) (t : ℝ) (r : ℕ → Set Space3) (P : ∀ N, Phase3 N),
        0 < ρ t x₀ →
        (∀ᶠ N in atTop, ∃ p : Fin (ν N), r N = R N p ∧ x₀ ∈ closure (r N)) →
        (∀ᶠ N in atTop,
          P N ∈ constraintManifold N (ν N) (mN N) K (ε N) Φ (R N) (ρ t) (u t) (e t)) →
        Tendsto (fun N : ℕ ↦
          (((@Finset.filter (Fin N) (fun i : Fin N ↦
            (P N).1 i ∉ ⋃ p : Fin (ν N), R N p)
            (Classical.decPred _) Finset.univ).card : ℝ) / (N : ℝ)))
          atTop (𝓝 0) →
        Tendsto (fun N ↦ cellMass (mN N) (r N) (P N) / volume.real (r N))
          atTop (𝓝 (ρ t x₀)) ∧
        (∀ α : Fin 3,
          Tendsto (fun N ↦ cellMomentum (mN N) (r N) α (P N) /
            cellMass (mN N) (r N) (P N)) atTop (𝓝 (u t x₀ α))) ∧
        Tendsto (fun N ↦ cellEnergy (mN N) K (ε N) Φ (r N) (P N) /
          cellMass (mN N) (r N) (P N)) atTop (𝓝 (e t x₀))) :=
  Iff.rfl

/-- Canonical Euclidean inner-product phase space `ℝ^{2 × N × 3}` isomorphic to `Phase3 N`. -/
abbrev PhaseEuc (N : ℕ) : Type := EuclideanSpace ℝ (Fin 2 × Fin N × Fin 3)

/-- Equivalence map from `PhaseEuc N` to `Phase3 N`. -/
def phaseEucToPhase3 (N : ℕ) (e : PhaseEuc N) : Phase3 N :=
  (fun i ↦ WithLp.toLp 2 (fun α ↦ e (0, i, α)),
   fun i ↦ WithLp.toLp 2 (fun α ↦ e (1, i, α)))

/-- Equivalence map from `Phase3 N` to `PhaseEuc N`. -/
def phase3ToPhaseEuc (N : ℕ) (p : Phase3 N) : PhaseEuc N :=
  WithLp.toLp 2 fun
    | (0, i, α) => p.1 i α
    | (1, i, α) => p.2 i α

@[simp]
theorem phaseEucToPhase3_fst_apply (N : ℕ) (e : PhaseEuc N) (i : Fin N) (α : Fin 3) :
    (phaseEucToPhase3 N e).1 i α = e (0, i, α) := rfl

@[simp]
theorem phaseEucToPhase3_snd_apply (N : ℕ) (e : PhaseEuc N) (i : Fin N) (α : Fin 3) :
    (phaseEucToPhase3 N e).2 i α = e (1, i, α) := rfl

@[simp]
theorem phase3ToPhaseEuc_zero (N : ℕ) (p : Phase3 N) (i : Fin N) (α : Fin 3) :
    phase3ToPhaseEuc N p (0, i, α) = p.1 i α := rfl

@[simp]
theorem phase3ToPhaseEuc_one (N : ℕ) (p : Phase3 N) (i : Fin N) (α : Fin 3) :
    phase3ToPhaseEuc N p (1, i, α) = p.2 i α := rfl

@[simp]
theorem phaseEucToPhase3_phase3ToPhaseEuc (N : ℕ) (p : Phase3 N) :
    phaseEucToPhase3 N (phase3ToPhaseEuc N p) = p := by
  ext i α <;> rfl

@[simp]
theorem phase3ToPhaseEuc_phaseEucToPhase3 (N : ℕ) (e : PhaseEuc N) :
    phase3ToPhaseEuc N (phaseEucToPhase3 N e) = e := by
  ext ⟨b, i, α⟩
  fin_cases b <;> rfl

/-- Labeled cell piece `M_{J_N}` on `Phase3 N` fixing particle-to-cell membership `xᵢ ∈ R (J i)`
alongside the cell constraints. -/
def pieceManifold (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (ρ : Space3 → ℝ) (ubar : Space3 → Space3) (e : Space3 → ℝ) :
    Set (Phase3 N) :=
  {p | (∀ i : Fin N, p.1 i ∈ R (J i)) ∧
    p ∈ constraintManifold N ν mN K ε Φ R ρ ubar e}

@[simp, grind =]
theorem mem_pieceManifold_iff {N ν : ℕ} {mN K ε : ℝ} {Φ : ℝ → ℝ} {R : Fin ν → Set Space3}
    {J : Fin N → Fin ν} {ρ : Space3 → ℝ} {ubar : Space3 → Space3} {e : Space3 → ℝ}
    {p : Phase3 N} :
    p ∈ pieceManifold N ν mN K ε Φ R J ρ ubar e ↔
      (∀ i : Fin N, p.1 i ∈ R (J i)) ∧
        p ∈ constraintManifold N ν mN K ε Φ R ρ ubar e := Iff.rfl

/-- Smooth labeled momentum-and-energy constraint map `(Fin ν → Fin 4 → ℝ)` for a fixed
particle-to-cell assignment `J : Fin N → Fin ν`, free of spatial boundary indicator jumps. -/
def pieceVelEnergyMap (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (J : Fin N → Fin ν)
    (p : Phase3 N) (q : Fin ν) : Fin 4 → ℝ := by
  classical
  exact fun
    | 0 => mN * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ J i = q), p.2 i 0
    | 1 => mN * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ J i = q), p.2 i 1
    | 2 => mN * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ J i = q), p.2 i 2
    | 3 => (mN / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ J i = q),
        (‖p.2 i‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase i, Φ (‖p.1 i - p.1 k‖ / ε))

theorem pieceVelEnergyMap_def (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (J : Fin N → Fin ν)
    (p : Phase3 N) (q : Fin ν) :
    pieceVelEnergyMap N ν mN K ε Φ J p q = by
      classical
      exact fun
        | 0 => mN * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ J i = q), p.2 i 0
        | 1 => mN * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ J i = q), p.2 i 1
        | 2 => mN * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ J i = q), p.2 i 2
        | 3 => (mN / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ J i = q),
            (‖p.2 i‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase i, Φ (‖p.1 i - p.1 k‖ / ε)) := rfl

/-- Euclidean smooth labeled constraint map `PhaseEuc N → EuclideanSpace ℝ (Fin ν × Fin 4)` for
fixed particle-to-cell assignment `J : Fin N → Fin ν`. -/
def pieceVelEnergyEucMap (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (J : Fin N → Fin ν)
    (e : PhaseEuc N) : EuclideanSpace ℝ (Fin ν × Fin 4) :=
  WithLp.toLp 2 fun ⟨q, k⟩ ↦ pieceVelEnergyMap N ν mN K ε Φ J (phaseEucToPhase3 N e) q k

@[simp]
theorem pieceVelEnergyEucMap_apply (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (J : Fin N → Fin ν)
    (e : PhaseEuc N) (q : Fin ν) (k : Fin 4) :
    pieceVelEnergyEucMap N ν mN K ε Φ J e (q, k) =
      pieceVelEnergyMap N ν mN K ε Φ J (phaseEucToPhase3 N e) q k := rfl

/-- Coarea phase-space measure on a single labeled cell piece `M_{J_N}` in `PhaseEuc N`, weighted by
the inverse coarea Jacobian `‖det(D F_J (D F_J)^*)‖^{-1/2}` over `6N - 4ν`-dimensional
Euclidean Hausdorff measure `μHE[6 * N - 4 * ν]`. -/
def constrainedPieceMeasure (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (ρ : Space3 → ℝ) (ubar : Space3 → Space3) (e : Space3 → ℝ) :
    Measure (PhaseEuc N) :=
  let F := pieceVelEnergyEucMap N ν mN K ε Φ J
  let M := phaseEucToPhase3 N ⁻¹' pieceManifold N ν mN K ε Φ R J ρ ubar e
  (μHE[6 * N - 4 * ν]).restrict M |>.withDensity
    fun p ↦ ENNReal.ofReal ((fderiv ℝ F p).adjoint.normDet)⁻¹

theorem constrainedPieceMeasure_def (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (J : Fin N → Fin ν) (ρ : Space3 → ℝ) (ubar : Space3 → Space3) (e : Space3 → ℝ) :
    constrainedPieceMeasure N ν mN K ε Φ R J ρ ubar e =
      let F := pieceVelEnergyEucMap N ν mN K ε Φ J
      let M := phaseEucToPhase3 N ⁻¹' pieceManifold N ν mN K ε Φ R J ρ ubar e
      (μHE[6 * N - 4 * ν]).restrict M |>.withDensity
        fun p ↦ ENNReal.ofReal ((fderiv ℝ F p).adjoint.normDet)⁻¹ := rfl

/-- Full constrained coarea phase-space measure `μ_{M_N}` summed over all particle-to-cell
assignments `J : Fin N → Fin ν`. -/
def constrainedPhaseMeasure (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (ρ : Space3 → ℝ) (ubar : Space3 → Space3) (e : Space3 → ℝ) : Measure (PhaseEuc N) := by
  classical
  exact ∑ J : Fin N → Fin ν, constrainedPieceMeasure N ν mN K ε Φ R J ρ ubar e

theorem constrainedPhaseMeasure_def (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (ρ : Space3 → ℝ) (ubar : Space3 → Space3) (e : Space3 → ℝ) :
    constrainedPhaseMeasure N ν mN K ε Φ R ρ ubar e = by
      classical
      exact ∑ J : Fin N → Fin ν, constrainedPieceMeasure N ν mN K ε Φ R J ρ ubar e := rfl

/-- Euclidean constraint map `PhaseEuc N → EuclideanSpace ℝ (Fin ν × Fin 5)` for the full
`5 ν`-component cell constraints (including discrete cell mass). -/
def cellConstraintEucMap (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (e : PhaseEuc N) : EuclideanSpace ℝ (Fin ν × Fin 5) :=
  WithLp.toLp 2 fun ⟨q, k⟩ ↦ cellConstraintMap N ν mN K ε Φ R (phaseEucToPhase3 N e) q k

@[simp]
theorem cellConstraintEucMap_apply (N ν : ℕ) (mN K ε : ℝ) (Φ : ℝ → ℝ) (R : Fin ν → Set Space3)
    (e : PhaseEuc N) (q : Fin ν) (k : Fin 5) :
    cellConstraintEucMap N ν mN K ε Φ R e (q, k) =
      cellConstraintMap N ν mN K ε Φ R (phaseEucToPhase3 N e) q k := rfl

/-- Discrete spatial Fourier transform of mass `m_N ∑ⱼ exp(i ⟨xⱼ, y⟩)`. -/
def fourierMassDiscrete {N : ℕ} (mN : ℝ) (x : Config3 N) (y : Space3) : ℂ :=
  (mN : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))

theorem fourierMassDiscrete_def {N : ℕ} (mN : ℝ) (x : Config3 N) (y : Space3) :
    fourierMassDiscrete mN x y =
      (mN : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) := rfl

/-- Discrete spatial Fourier transform of momentum `m_N ∑ⱼ uⱼ^α exp(i ⟨xⱼ, y⟩)`. -/
def fourierMomentumDiscrete {N : ℕ} (mN : ℝ) (x u : Config3 N) (α : Fin 3) (y : Space3) : ℂ :=
  (mN : ℂ) * ∑ j : Fin N, (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ))

theorem fourierMomentumDiscrete_def {N : ℕ} (mN : ℝ) (x u : Config3 N) (α : Fin 3)
    (y : Space3) :
    fourierMomentumDiscrete mN x u α y =
      (mN : ℂ) * ∑ j : Fin N, (u j α : ℂ) * Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) :=
  rfl

/-- Discrete spatial Fourier transform of energy `(m_N / 2) ∑ⱼ e^{i ⟨xⱼ, y⟩} (‖uⱼ‖² +
K ∑_{k ≠ j} Φ(‖x_k - xⱼ‖ / ε))`. -/
def fourierEnergyDiscrete {N : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (x u : Config3 N) (y : Space3) : ℂ :=
  ((mN / 2 : ℝ) : ℂ) * ∑ j : Fin N,
    Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
      ((‖u j‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase j, Φ (‖x k - x j‖ / ε) : ℝ) : ℂ)

theorem fourierEnergyDiscrete_def {N : ℕ} (mN K ε : ℝ) (Φ : ℝ → ℝ) (x u : Config3 N)
    (y : Space3) :
    fourierEnergyDiscrete mN K ε Φ x u y =
      ((mN / 2 : ℝ) : ℂ) * ∑ j : Fin N,
        Complex.exp (Complex.I * ((⟪x j, y⟫_ℝ : ℝ) : ℂ)) *
          ((‖u j‖ ^ 2 + K * ∑ k ∈ Finset.univ.erase j, Φ (‖x k - x j‖ / ε) : ℝ) : ℂ) := rfl

/-- Compactness conjecture for the discrete energy Fourier transform: along a subsequence it
converges uniformly on every bounded set in `(t, y)` to a locally Lipschitz limit `ψ^5`. -/
def FourierEnergyCompactnessConjecture (mN : ℕ → ℝ) (K : ℝ) (ε : ℕ → ℝ) (Φ : ℝ → ℝ)
    (x u : ∀ N : ℕ, ℝ → Config3 N) : Prop :=
  ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (ψ5 : ℝ → Space3 → ℂ),
    (∀ Kset : Set (ℝ × Space3), IsBounded Kset →
      TendstoUniformlyOn (fun k (p : ℝ × Space3) ↦
        fourierEnergyDiscrete (mN (φ k)) K (ε (φ k)) Φ (x (φ k) p.1) (u (φ k) p.1) p.2)
        (fun p ↦ ψ5 p.1 p.2) atTop Kset) ∧
    (∀ Kset : Set (ℝ × Space3), IsBounded Kset →
      ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × Space3 ↦ ψ5 p.1 p.2) Kset)

@[simp, grind =]
theorem fourierEnergyCompactnessConjecture_iff (mN : ℕ → ℝ) (K : ℝ) (ε : ℕ → ℝ) (Φ : ℝ → ℝ)
    (x u : ∀ N : ℕ, ℝ → Config3 N) :
    FourierEnergyCompactnessConjecture mN K ε Φ x u ↔
      ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (ψ5 : ℝ → Space3 → ℂ),
        (∀ Kset : Set (ℝ × Space3), IsBounded Kset →
          TendstoUniformlyOn (fun k (p : ℝ × Space3) ↦
            fourierEnergyDiscrete (mN (φ k)) K (ε (φ k)) Φ (x (φ k) p.1) (u (φ k) p.1) p.2)
            (fun p ↦ ψ5 p.1 p.2) atTop Kset) ∧
        (∀ Kset : Set (ℝ × Space3), IsBounded Kset →
          ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × Space3 ↦ ψ5 p.1 p.2) Kset) := Iff.rfl

end Papers.arxiv_2608_10612
