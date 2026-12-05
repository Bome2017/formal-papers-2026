module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.CentralPath
public import PaperLib.Optimization.InteriorPoint.StandardFormQP

import Mathlib.Analysis.Normed.Lp.WithLp

/-!
# Infeasible Primal-Dual Interior-Point Algorithm, Neighborhoods, and Reductions

Formalization of the infeasible primal-dual interior-point setup in Section 3.2 of Stefano Cipolla,
Oliver Stein, and Alain Zemkoho, *A single loop method for quadratic minmax optimization*
(`arXiv:2608.17830`, `MinMax.tex:1485-1582`):

- **Residuals & Neighborhoods**: `residualB`, `residualC`,
  wide one-sided neighborhood `InNInfNbhd` (`\label{eq:6.2}`, `\label{eq:6.3}` via
  `inNInfNbhd_init`), and coupled neighborhood `InCoupledNbhd`.
- **Algorithm 1 (`alg:ipm`)**: Newton system `IsIPMNewtonStep`, block Jacobian
  reductions `packIPM_newtonStep_eq_neg_inverse_ipmH` and `existsUnique_isIPMNewtonStep`,
  Armijo condition `IsArmijoStep`, maximal stepsizes `maxAlphaNInf` and
  `maxAlphaCoupled`, and single-step relations `IsAlg1StepNInf` and `IsAlg1StepCoupled`.
- **Reductions & Residual Convergence**: Lemma 3.6 (`reductions_in_IPM`) and Remark 3.7
  (`tendsto_residuals_zero_of_inNInfNbhd`).

## Formalization Notes

None (note: the edge case `σ_k = σ_max` in Algorithm 1 where `Δzᵀ Δs > 0` forces `α_k = 0` is
documented and counterexemplified alongside Theorems 3.8 and 3.12 in `PolynomialConvergence.lean`
and `LocalConvergence.lean`).
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

/-! ### 1. Residuals, Neighborhoods, Algorithm 1, and Reductions (Lemma 3.6 & Remark 3.7) -/

section AlgorithmAndReductions

/-- Armijo decrease condition `μ(α) ≤ (1 - (1 - σ_max) α) μ` from `(3.16)`. -/
def IsArmijoStep {n m : ℕ} (sigmaMax : ℝ) (z s dz ds : Fin n ⊕ Fin m → ℝ) (α : ℝ) : Prop :=
  dualityMeasure (z + α • dz) (s + α • ds) ≤ (1 - (1 - sigmaMax) * α) * dualityMeasure z s

@[simp] theorem isArmijoStep_iff {n m : ℕ} {sigmaMax : ℝ}
    {z s dz ds : Fin n ⊕ Fin m → ℝ} {α : ℝ} :
    IsArmijoStep sigmaMax z s dz ds α ↔
      dualityMeasure (z + α • dz) (s + α • ds) ≤ (1 - (1 - sigmaMax) * α) * dualityMeasure z s :=
  Iff.rfl

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Primal residual `r_b(z) = A z - b` from `(3.11a)`. -/
def residualB (z : Fin n ⊕ Fin m → ℝ) : Fin p ⊕ Fin q → ℝ := P.jointA *ᵥ z - P.jointB
theorem residualB_def (z : Fin n ⊕ Fin m → ℝ) : P.residualB z = P.jointA *ᵥ z - P.jointB := rfl

/-- Dual/stationarity residual `r_c(z, λ, s) = \hat{Q} z + \hat{A}ᵀ λ + \hat{c} - s`
from `(3.11b)`. -/
def residualC (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ) :
    Fin n ⊕ Fin m → ℝ := P.hatQ *ᵥ z + P.hatAT *ᵥ lam + P.hatC - s
theorem residualC_def (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) :
    P.residualC z lam s = P.hatQ *ᵥ z + P.hatAT *ᵥ lam + P.hatC - s := rfl

/-- One-sided wide neighborhood `𝒩_{-∞}(γ̲, β)` from `(3.12)`. -/
def InNInfNbhd (gammaUnder beta rB0Norm rC0Norm mu0 : ℝ)
    (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ) : Prop :=
  let mu := dualityMeasure z s
  (∀ i, 0 < z i) ∧ (∀ i, 0 < s i) ∧
    Optimization.InteriorPoint.vecNorm (Sum.elim (P.residualB z) (P.residualC z lam s)) ≤
      (Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta * mu ∧
    ∀ i, gammaUnder * mu ≤ z i * s i

theorem inNInfNbhd_iff {gammaUnder beta rB0Norm rC0Norm mu0 : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ} :
    P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 z lam s ↔
      (∀ i, 0 < z i) ∧ (∀ i, 0 < s i) ∧
      Optimization.InteriorPoint.vecNorm (Sum.elim (P.residualB z) (P.residualC z lam s)) ≤
        (Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta * dualityMeasure z s ∧
      ∀ i, gammaUnder * dualityMeasure z s ≤ z i * s i := Iff.rfl

theorem InNInfNbhd.residualB_le {gammaUnder beta rB0Norm rC0Norm mu0 : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (h : P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 z lam s) :
    Optimization.InteriorPoint.vecNorm (P.residualB z) ≤
      (Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta * dualityMeasure z s :=
  le_trans (vecNorm_left_le_sumElim _ _) h.2.2.1

theorem InNInfNbhd.residualC_le {gammaUnder beta rB0Norm rC0Norm mu0 : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (h : P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 z lam s) :
    Optimization.InteriorPoint.vecNorm (P.residualC z lam s) ≤
      (Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta * dualityMeasure z s :=
  le_trans (vecNorm_right_le_sumElim _ _) h.2.2.1

/-- Initial point membership in `𝒩_{-∞}(γ̲, β)` when `β ≥ 1` and `z⁰_i s⁰_i ≥ γ̲ μ₀`. -/
theorem inNInfNbhd_init {gammaUnder beta : ℝ} {z0 : Fin n ⊕ Fin m → ℝ}
    {lam0 : Fin p ⊕ Fin q → ℝ} {s0 : Fin n ⊕ Fin m → ℝ}
    (hz0 : ∀ i, 0 < z0 i) (hs0 : ∀ i, 0 < s0 i) (hbeta : 1 ≤ beta)
    (hcomp : ∀ i, gammaUnder * dualityMeasure z0 s0 ≤ z0 i * s0 i) :
    P.InNInfNbhd gammaUnder beta (Optimization.InteriorPoint.vecNorm (P.residualB z0))
      (Optimization.InteriorPoint.vecNorm (P.residualC z0 lam0 s0))
      (dualityMeasure z0 s0) z0 lam0 s0 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hmu0 : 0 < dualityMeasure z0 s0 := dualityMeasure_pos hz0 hs0
  have hnorm :
      Optimization.InteriorPoint.vecNorm (Sum.elim (P.residualB z0) (P.residualC z0 lam0 s0)) =
        Real.sqrt (Optimization.InteriorPoint.vecNorm (P.residualB z0) ^ 2 +
          Optimization.InteriorPoint.vecNorm (P.residualC z0 lam0 s0) ^ 2) := by
    rw [← vecNorm_sumElim_sq, Real.sqrt_sq (Optimization.InteriorPoint.vecNorm_nonneg _)]
  refine ⟨hz0, hs0, ?_, hcomp⟩
  rw [hnorm]
  have hne : dualityMeasure z0 s0 ≠ 0 := hmu0.ne'
  calc
    Real.sqrt (Optimization.InteriorPoint.vecNorm (P.residualB z0) ^ 2 +
        Optimization.InteriorPoint.vecNorm (P.residualC z0 lam0 s0) ^ 2)
        = (Real.sqrt (Optimization.InteriorPoint.vecNorm (P.residualB z0) ^ 2 +
            Optimization.InteriorPoint.vecNorm (P.residualC z0 lam0 s0) ^ 2) /
            dualityMeasure z0 s0) * 1 * dualityMeasure z0 s0 := by field_simp
    _ ≤ (Real.sqrt (Optimization.InteriorPoint.vecNorm (P.residualB z0) ^ 2 +
            Optimization.InteriorPoint.vecNorm (P.residualC z0 lam0 s0) ^ 2) /
            dualityMeasure z0 s0) * beta * dualityMeasure z0 s0 := by gcongr

/-- Coupled infeasible central-path neighborhood `𝒩(γ̄, γ̲, γ_p, γ_d)` from
`eqn:neighborhood`. -/
def InCoupledNbhd (gammaOver gammaUnder gammaP gammaD : ℝ)
    (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ) : Prop :=
  let mu := dualityMeasure z s
  (∀ i, 0 < z i) ∧ (∀ i, 0 < s i) ∧
    (∀ i, gammaUnder * mu ≤ z i * s i ∧ z i * s i ≤ gammaOver * mu) ∧
    gammaP * Optimization.InteriorPoint.vecNorm (P.residualB z) ≤ z ⬝ᵥ s ∧
    gammaD * Optimization.InteriorPoint.vecNorm (P.residualC z lam s) ≤ z ⬝ᵥ s

theorem inCoupledNbhd_iff {gammaOver gammaUnder gammaP gammaD : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ} :
    P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s ↔
      (∀ i, 0 < z i) ∧ (∀ i, 0 < s i) ∧
      (∀ i, gammaUnder * dualityMeasure z s ≤ z i * s i ∧
        z i * s i ≤ gammaOver * dualityMeasure z s) ∧
      gammaP * Optimization.InteriorPoint.vecNorm (P.residualB z) ≤ z ⬝ᵥ s ∧
      gammaD * Optimization.InteriorPoint.vecNorm (P.residualC z lam s) ≤ z ⬝ᵥ s := Iff.rfl

/-- Primal-dual IPM Newton system `(3.14)` (`eq:6.4`) for step `(Δz, Δλ, Δs)` at `(z, λ, s)`
with centering parameter `σ`. -/
def IsIPMNewtonStep (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) (sigma : ℝ) (dz : Fin n ⊕ Fin m → ℝ)
    (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ) : Prop :=
  P.hatQ *ᵥ dz + P.hatAT *ᵥ dlam - ds = -P.residualC z lam s ∧
    P.jointA *ᵥ dz = -P.residualB z ∧
    (fun i ↦ s i * dz i + z i * ds i) =
      Optimization.InteriorPoint.compResidual z s sigma (dualityMeasure z s)

theorem isIPMNewtonStep_iff {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ} :
    P.IsIPMNewtonStep z lam s sigma dz dlam ds ↔
      P.hatQ *ᵥ dz + P.hatAT *ᵥ dlam - ds = -P.residualC z lam s ∧
        P.jointA *ᵥ dz = -P.residualB z ∧
        ∀ i, s i * dz i + z i * ds i = sigma * dualityMeasure z s - z i * s i := by
  simp only [IsIPMNewtonStep, funext_iff, Optimization.InteriorPoint.compResidual_apply]

/-- Equivalence between `IsIPMNewtonStep` and the block linear system `D\hat{F}(z, s) Δv = rhs`. -/
theorem isIPMNewtonStep_iff_dHatF_mulVec {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ} :
    P.IsIPMNewtonStep z lam s sigma dz dlam ds ↔
      P.dHatF z s *ᵥ Sum.elim dz (Sum.elim dlam ds) =
        Sum.elim (-P.residualC z lam s)
          (Sum.elim (-P.residualB z)
            (Optimization.InteriorPoint.compResidual z s sigma (dualityMeasure z s))) := by
  rw [IsIPMNewtonStep, P.dHatF_mulVec_elim]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3], fun h ↦ ⟨funext fun k ↦ congrFun h (Sum.inl k),
    funext fun j ↦ congrFun h (Sum.inr (Sum.inl j)),
    funext fun k ↦ congrFun h (Sum.inr (Sum.inr k))⟩⟩

/-- Equivalence between `IsIPMNewtonStep` and `D\hat{F}(v) Δv = -H(v, σ μ)`. -/
theorem isIPMNewtonStep_iff_dHatFLin_eq_neg_ipmH {z : Fin n ⊕ Fin m → ℝ}
    {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ} :
    P.IsIPMNewtonStep z lam s sigma dz dlam ds ↔
      P.dHatFLin z s (packIPM dz dlam ds) =
        -P.ipmH (packIPM z lam s) (sigma * dualityMeasure z s) := by
  rw [P.isIPMNewtonStep_iff_dHatF_mulVec, dHatFLin_apply]
  have hL : WithLp.ofLp (packIPM dz dlam ds : IPMVec n m p q) =
      Sum.elim dz (Sum.elim dlam ds) := rfl
  have hR : -P.ipmH (packIPM z lam s) (sigma * dualityMeasure z s) =
      WithLp.toLp 2 (Sum.elim (-P.residualC z lam s) (Sum.elim (-P.residualB z)
        (Optimization.InteriorPoint.compResidual z s sigma (dualityMeasure z s)))) := by
    ext (k | j | k)
    · change -ipmZ (P.ipmH (packIPM z lam s) (sigma * dualityMeasure z s)) k =
        -P.residualC z lam s k
      rw [ipmZ_ipmH, ipmZ_packIPM, ipmLam_packIPM, ipmS_packIPM, residualC_def]
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    · change -ipmLam (P.ipmH (packIPM z lam s) (sigma * dualityMeasure z s)) j =
        -P.residualB z j
      simp only [ipmLam_ipmH, ipmZ_packIPM, residualB_def]
    · change -ipmS (P.ipmH (packIPM z lam s) (sigma * dualityMeasure z s)) k =
        Optimization.InteriorPoint.compResidual z s sigma (dualityMeasure z s) k
      simp only [ipmS_ipmH, ipmZ_packIPM, ipmS_packIPM, Pi.sub_apply, Pi.mul_apply,
        Pi.smul_apply, smul_eq_mul, mul_one, Optimization.InteriorPoint.compResidual_apply]
      ring
  rw [hL, hR]
  exact ⟨fun h ↦ by rw [h], fun h ↦ WithLp.toLp_injective 2 h⟩

/-- Explicit formula `Δv = -D\hat{F}(v)⁻¹ H(v, σ μ)` when `D\hat{F}(z, s)` is invertible. -/
theorem packIPM_newtonStep_eq_neg_inverse_ipmH {z : Fin n ⊕ Fin m → ℝ}
    {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hUnit : IsUnit (P.dHatF z s)) (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) :
    packIPM dz dlam ds =
      -(P.dHatFLin z s).inverse (P.ipmH (packIPM z lam s) (sigma * dualityMeasure z s)) := by
  have hInv := (P.isInvertible_dHatFLin_iff_isUnit_dHatF z s).mpr hUnit
  calc
    packIPM dz dlam ds = (P.dHatFLin z s).inverse (P.dHatFLin z s (packIPM dz dlam ds)) :=
        (hInv.inverse_apply_self _).symm
    _ = -(P.dHatFLin z s).inverse (P.ipmH (packIPM z lam s) (sigma * dualityMeasure z s)) := by
        rw [P.isIPMNewtonStep_iff_dHatFLin_eq_neg_ipmH.mp hstep, map_neg]

/-- Existence and uniqueness of the primal-dual IPM Newton step when `D\hat{F}(z, s)` is
invertible. -/
theorem existsUnique_isIPMNewtonStep {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} (hUnit : IsUnit (P.dHatF z s)) (sigma : ℝ) :
    ∃! d : (Fin n ⊕ Fin m → ℝ) × (Fin p ⊕ Fin q → ℝ) × (Fin n ⊕ Fin m → ℝ),
      P.IsIPMNewtonStep z lam s sigma d.1 d.2.1 d.2.2 := by
  let hInv := (P.isInvertible_dHatFLin_iff_isUnit_dHatF z s).mpr hUnit
  let dv : IPMVec n m p q :=
    -(P.dHatFLin z s).inverse (P.ipmH (packIPM z lam s) (sigma * dualityMeasure z s))
  refine ⟨(ipmZ dv, ipmLam dv, ipmS dv), ?_, ?_⟩
  · dsimp only
    rw [P.isIPMNewtonStep_iff_dHatFLin_eq_neg_ipmH, packIPM_eta]
    simp only [dv, map_neg, hInv.self_apply_inverse]
  · rintro ⟨dz', dlam', ds'⟩ h'
    have hpack := P.packIPM_newtonStep_eq_neg_inverse_ipmH hUnit h'
    change packIPM dz' dlam' ds' = dv at hpack
    rw [← hpack]; rfl

/-- Admissible stepsize `α ∈ [0, 1]` satisfying `𝒩_{-∞}(γ̲, β)` and the Armijo condition. -/
def IsAdmissibleAlphaNInf (gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax : ℝ)
    (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ)
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ)
    (α : ℝ) : Prop :=
  α ∈ Set.Icc 0 1 ∧
    P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 (z + α • dz) (lam + α • dlam) (s + α • ds) ∧
    IsArmijoStep sigmaMax z s dz ds α

/-- Maximal admissible stepsize in `𝒩_{-∞}(γ̲, β)` for Algorithm 1. -/
noncomputable def maxAlphaNInf (gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax : ℝ)
    (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ)
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ) : ℝ :=
  sSup {α | P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax
    z lam s dz dlam ds α}

/-- One iteration step of Algorithm 1 in the wide neighborhood `𝒩_{-∞}(γ̲, β)`. -/
def IsAlg1StepNInf (gammaUnder beta rB0Norm rC0Norm mu0 sigmaMin sigmaMax : ℝ)
    (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ)
    (zNext : Fin n ⊕ Fin m → ℝ) (lamNext : Fin p ⊕ Fin q → ℝ) (sNext : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∃ sigma ∈ Set.Icc sigmaMin sigmaMax, ∃ dz dlam ds,
    P.IsIPMNewtonStep z lam s sigma dz dlam ds ∧
      let α := P.maxAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds
      P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds α ∧
      zNext = z + α • dz ∧ lamNext = lam + α • dlam ∧ sNext = s + α • ds

/-- Admissible stepsize `α ∈ [0, 1]` satisfying `𝒩(γ̄, γ̲, γ_p, γ_d)` and Armijo decrease. -/
def IsAdmissibleAlphaCoupled (gammaOver gammaUnder gammaP gammaD sigmaMax : ℝ)
    (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ)
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ)
    (α : ℝ) : Prop :=
  α ∈ Set.Icc 0 1 ∧
    P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD
      (z + α • dz) (lam + α • dlam) (s + α • ds) ∧
    IsArmijoStep sigmaMax z s dz ds α

/-- Maximal admissible stepsize in `𝒩(γ̄, γ̲, γ_p, γ_d)` for Algorithm 1. -/
noncomputable def maxAlphaCoupled (gammaOver gammaUnder gammaP gammaD sigmaMax : ℝ)
    (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ)
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ) : ℝ :=
  sSup {α | P.IsAdmissibleAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax
    z lam s dz dlam ds α}

/-- One iteration step of Algorithm 1 in the coupled neighborhood `𝒩(γ̄, γ̲, γ_p, γ_d)`. -/
def IsAlg1StepCoupled (gammaOver gammaUnder gammaP gammaD sigmaMin sigmaMax : ℝ)
    (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ)
    (zNext : Fin n ⊕ Fin m → ℝ) (lamNext : Fin p ⊕ Fin q → ℝ) (sNext : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∃ sigma ∈ Set.Icc sigmaMin sigmaMax, ∃ dz dlam ds,
    P.IsIPMNewtonStep z lam s sigma dz dlam ds ∧
      let α := P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds
      P.IsAdmissibleAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds α ∧
      zNext = z + α • dz ∧ lamNext = lam + α • dlam ∧ sNext = s + α • ds

theorem isAdmissibleAlphaNInf_zero {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ)
    (hz : P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 z lam s) :
    P.IsAdmissibleAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds 0 :=
  ⟨⟨le_rfl, zero_le_one⟩, by simpa using hz, by simp⟩

theorem isAdmissibleAlphaCoupled_zero {gammaOver gammaUnder gammaP gammaD sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ)
    (hz : P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s) :
    P.IsAdmissibleAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds 0 :=
  ⟨⟨le_rfl, zero_le_one⟩, by simpa using hz, by simp⟩

theorem maxAlphaNInf_mem_Icc {gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ)
    (hz : P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 z lam s) :
    P.maxAlphaNInf gammaUnder beta rB0Norm rC0Norm mu0 sigmaMax z lam s dz dlam ds ∈
      Set.Icc 0 1 := by
  have h0 := P.isAdmissibleAlphaNInf_zero (sigmaMax := sigmaMax) dz dlam ds hz
  exact ⟨le_csSup ⟨1, fun _ h ↦ h.1.2⟩ h0, csSup_le ⟨0, h0⟩ fun _ h ↦ h.1.2⟩

theorem maxAlphaCoupled_mem_Icc {gammaOver gammaUnder gammaP gammaD sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ)
    (hz : P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s) :
    P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds ∈
      Set.Icc 0 1 := by
  have h0 := P.isAdmissibleAlphaCoupled_zero (sigmaMax := sigmaMax) dz dlam ds hz
  exact ⟨le_csSup ⟨1, fun _ h ↦ h.1.2⟩ h0, csSup_le ⟨0, h0⟩ fun _ h ↦ h.1.2⟩

/-- Residual reduction `A z(α) - b = (1 - α) r_b` (Lemma 3.6, part 1). -/
theorem residualB_step {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) (α : ℝ) :
    P.residualB (z + α • dz) = (1 - α) • P.residualB z := by
  ext j
  have hj := congrFun hstep.2.1 j
  simp only [residualB_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hj ⊢
  linear_combination α * hj

/-- Residual reduction `\hat{Q} z(α) + \hat{A}ᵀ λ(α) + \hat{c} - s(α) = (1 - α) r_c`
(Lemma 3.6, part 2). -/
theorem residualC_step {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) (α : ℝ) :
    P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds) = (1 - α) • P.residualC z lam s := by
  ext k
  have hk := congrFun hstep.1 k
  simp only [residualC_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hk ⊢
  linear_combination α * hk

/-- Complementarity linearization `s_i Δz_i + z_i Δs_i = σ (zᵀ s) / (n + m) - z_i s_i`
(Lemma 3.6, part 4). -/
theorem compl_linear_step {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) (i : Fin n ⊕ Fin m) :
    s i * dz i + z i * ds i = sigma * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ)) - z i * s i := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  simpa only [Optimization.InteriorPoint.compResidual_apply, dualityMeasure_eq_div] using
    congrFun hstep.2.2 i

/-- Complementarity product update `(z + α Δz)ᵀ (s + α Δs) = (zᵀ s)(1 + α(σ - 1)) +
α² Δzᵀ Δs` (Lemma 3.6, part 3). -/
theorem dotProduct_step {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) (α : ℝ) :
    (z + α • dz) ⬝ᵥ (s + α • ds) = (z ⬝ᵥ s) * (1 + α * (sigma - 1)) + α ^ 2 * (dz ⬝ᵥ ds) := by
  have hcross : s ⬝ᵥ dz + z ⬝ᵥ ds = (sigma - 1) * (z ⬝ᵥ s) := by
    have hsum : ∑ i, (s i * dz i + z i * ds i) =
        ∑ i, (sigma * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ)) - z i * s i) :=
      Finset.sum_congr rfl fun i _ ↦ P.compl_linear_step hstep i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hnm : ((n + m : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n + m := lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n) (Nat.le_add_right n m)
      exact Nat.cast_ne_zero.mpr this.ne'
    change s ⬝ᵥ dz + z ⬝ᵥ ds = _ at hsum
    rw [hsum]
    change ((n + m : ℕ) : ℝ) * (sigma * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ))) - z ⬝ᵥ s =
      (sigma - 1) * (z ⬝ᵥ s)
    field_simp
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_comm dz s]
  simp only [smul_eq_mul]
  linear_combination α * hcross

/-- Duality measure update `μ(α) = (1 + α(σ - 1)) μ + α² (Δzᵀ Δs) / (n + m)`. -/
theorem dualityMeasure_step {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) (α : ℝ) :
    dualityMeasure (z + α • dz) (s + α • ds) =
      (1 + α * (sigma - 1)) * dualityMeasure z s +
        α ^ 2 * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ)) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  rw [dualityMeasure_eq_div, dualityMeasure_eq_div, P.dotProduct_step hstep α]; ring

/-- Componentwise complementarity product update along the Newton direction. -/
theorem compl_prod_step {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) (α : ℝ) (i : Fin n ⊕ Fin m) :
    (z + α • dz) i * (s + α • ds) i =
      (1 - α) * (z i * s i) + α * sigma * dualityMeasure z s + α ^ 2 * (dz i * ds i) := by
  have hi := (P.isIPMNewtonStep_iff.mp hstep).2.2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination α * hi

/-- **Lemma 3.6 (`lemma:reductions_in_IPM`)**: combined residual, complementarity product, and
linearized complementarity identities along any primal-dual IPM Newton step. -/
theorem reductions_in_IPM {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ}
    {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) (α : ℝ) :
    P.residualB (z + α • dz) = (1 - α) • P.residualB z ∧
      P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds) = (1 - α) • P.residualC z lam s ∧
      (z + α • dz) ⬝ᵥ (s + α • ds) =
        (z ⬝ᵥ s) * (1 + α * (sigma - 1)) + α ^ 2 * (dz ⬝ᵥ ds) ∧
      ∀ i, s i * dz i + z i * ds i = sigma * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ)) - z i * s i :=
  ⟨P.residualB_step hstep α, P.residualC_step hstep α, P.dotProduct_step hstep α,
    P.compl_linear_step hstep⟩

/-- **Remark 3.7 (`rem:ipm-convergence-complexity`)**: along any sequence of iterates inside
`𝒩_{-∞}(γ̲, β)` whose duality measure converges to `0`, both primal and dual residuals converge
to `0` (`r_b^k → 0` and `r_c^k → 0`). -/
theorem tendsto_residuals_zero_of_inNInfNbhd {gammaUnder beta rB0Norm rC0Norm mu0 : ℝ}
    {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {sSeq : ℕ → Fin n ⊕ Fin m → ℝ}
    (hNbhd : ∀ k, P.InNInfNbhd gammaUnder beta rB0Norm rC0Norm mu0 (zSeq k) (lamSeq k) (sSeq k))
    (hMu : Filter.Tendsto (fun k ↦ dualityMeasure (zSeq k) (sSeq k)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ Optimization.InteriorPoint.vecNorm (P.residualB (zSeq k)))
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k ↦ Optimization.InteriorPoint.vecNorm
          (P.residualC (zSeq k) (lamSeq k) (sSeq k)))
        Filter.atTop (𝓝 0) := by
  let C := (Real.sqrt (rB0Norm ^ 2 + rC0Norm ^ 2) / mu0) * beta
  have hCmu : Filter.Tendsto (fun k ↦ C * dualityMeasure (zSeq k) (sSeq k)) Filter.atTop (𝓝 0) :=
    by simpa only [mul_zero] using hMu.const_mul C
  refine ⟨squeeze_zero (fun k ↦ Optimization.InteriorPoint.vecNorm_nonneg _)
      (fun k ↦ (hNbhd k).residualB_le) hCmu,
    squeeze_zero (fun k ↦ Optimization.InteriorPoint.vecNorm_nonneg _)
      (fun k ↦ (hNbhd k).residualC_le) hCmu⟩

end AlgorithmAndReductions

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
