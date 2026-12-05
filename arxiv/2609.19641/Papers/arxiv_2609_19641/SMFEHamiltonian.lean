module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.SMFEBudget
public import PaperLib.Analysis.ODE.Caratheodory

import PaperLib.Optimization.Control.BoxControl
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Principal Adjoint System `h_3` and A Priori `O(T)` / `O(T^2)` Bounds

Formalization of the coupled linear principal adjoint backward/forward ODE system `h_3`
(`smfePhi`, `smfePsi`) and its uniform `O(T)` and `O(T^2)` a priori bounds (`barPhi`, `barPsi`)
from Section `Main Theoretical Results` (`eq:smfe_fbode` and the fixed-point map `h_3`) of
*Epidemic Control using Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`) in
standard Lean axioms.

## Main declarations

- `IsAdjointInput`, `clampedPhiDrift`, `clampedPsiDrift`,
  `isCaratheodoryLipschitzOn_clampedPhiDrift`, `isCaratheodoryLipschitzOn_clampedPsiDrift`:
  measurability and uniform `L¹`-Carathéodory–Lipschitz structure of the clamped principal adjoint
  drifts.
- `phiStep`, `psiStep`, `adjointContractionFactor`, `IsShortAdjointHorizon`,
  `exists_isShortAdjointHorizon`, `dist_phiStep_le`, `dist_psiStep_le`, `dist_psiStep_phiStep_le`,
  `norm_phiStep_le`, `norm_psiStep_le`: single-sweep adjoint solvers, explicit short-horizon
  contraction `O(T^3) ≤ 1/2`, and Grönwall bounds.
- `existsUnique_smfePsiMap`, `smfePsiMap`, `smfePhiMap`, `smfePhi`, `smfePsi`,
  `smfePhi_eq_sub_intervalIntegral_of_admissible`, `smfePsi_eq_add_intervalIntegral_of_admissible`,
  `ae_hasDerivAt_smfePhi_of_admissible`, `ae_hasDerivAt_smfePsi_of_admissible`,
  `eqOn_smfePhi_smfePsi_of_integral`, `barPsi`, `barPhi`, `norm_smfePsi_le`, `norm_smfePhi_le`:
  existence, uniqueness, integral/ODE characterizations, and `O(T)` / `O(T^2)` bounds for `h_3`.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results` (`eq:smfe_fbode` adjoint equations and fixed-point map
    `h_3`): all declarations in this module.

## Formalization Notes

None for the coupled principal adjoint system `h_3`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_19641

section AdjointSystem

private lemma aesm_coord {p : ℝ → StateDist} {s : Set ℝ}
    (hp : AEStronglyMeasurable p (volume.restrict s)) (e : HealthState) :
    AEStronglyMeasurable (fun t => p t e) (volume.restrict s) :=
  (EuclideanSpace.proj e).continuous.comp_aestronglyMeasurable hp

private lemma abs_coord_le_norm (x : StateDist) (e : HealthState) : |x e| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x e

private lemma stateDistMk_eq_sum (xS xI xR : ℝ) :
    stateDistMk xS xI xR =
      xS • stateDistMk 1 0 0 + xI • stateDistMk 0 1 0 + xR • stateDistMk 0 0 1 := by
  ext e; cases e <;> simp [stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]

private lemma norm_stateDist_le_sum_abs (x : StateDist) :
    ‖x‖ ≤ |x .S| + |x .I| + |x .R| := by
  rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), EuclideanSpace.real_norm_sq_eq, sum_healthState]
  nlinarith [abs_nonneg (x .S), abs_nonneg (x .I), abs_nonneg (x .R),
    sq_abs (x .S), sq_abs (x .I), sq_abs (x .R)]

private lemma aesm_stateDistMk {fS fI fR : ℝ → ℝ} {μ : Measure ℝ}
    (hS : AEStronglyMeasurable fS μ) (hI : AEStronglyMeasurable fI μ)
    (hR : AEStronglyMeasurable fR μ) :
    AEStronglyMeasurable (fun t => stateDistMk (fS t) (fI t) (fR t)) μ := by
  have heq : (fun t => stateDistMk (fS t) (fI t) (fR t)) = fun t =>
      fS t • stateDistMk 1 0 0 + fI t • stateDistMk 0 1 0 + fR t • stateDistMk 0 0 1 := by
    ext t e; exact congrArg (fun v : StateDist => v e) (stateDistMk_eq_sum (fS t) (fI t) (fR t))
  rw [heq]; exact ((hS.smul_const _).add (hI.smul_const _)).add (hR.smul_const _)

/-- Measurability condition on `(θ, p, u)` over `[0, T]` guaranteeing that the principal adjoint
vector fields are `L¹`-Carathéodory–Lipschitz. -/
def IsAdjointInput (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist) : Prop :=
  AEStronglyMeasurable θ.lS (volume.restrict (Icc 0 prm.T)) ∧
    AEStronglyMeasurable θ.lI (volume.restrict (Icc 0 prm.T)) ∧
    AEStronglyMeasurable θ.lR (volume.restrict (Icc 0 prm.T)) ∧
    AEStronglyMeasurable θ.v (volume.restrict (Icc 0 prm.T)) ∧
    AEStronglyMeasurable p (volume.restrict (Icc 0 prm.T)) ∧
    AEStronglyMeasurable u (volume.restrict (Icc 0 prm.T))

/-- Definitional expansion of `IsAdjointInput`. -/
theorem isAdjointInput_def (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist) :
    IsAdjointInput prm θ p u =
      (AEStronglyMeasurable θ.lS (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable θ.lI (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable θ.lR (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable θ.v (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable p (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable u (volume.restrict (Icc 0 prm.T))) := rfl

/-- Equivalence characterization of `IsAdjointInput`. -/
@[simp, grind =]
theorem isAdjointInput_iff (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist) :
    IsAdjointInput prm θ p u ↔
      AEStronglyMeasurable θ.lS (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable θ.lI (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable θ.lR (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable θ.v (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable p (volume.restrict (Icc 0 prm.T)) ∧
        AEStronglyMeasurable u (volume.restrict (Icc 0 prm.T)) := Iff.rfl

/-- Every admissible policy `θ` and continuous curves `(p, u)` on `[0, T]` satisfy
`IsAdjointInput`. -/
theorem IsAdjointInput.of_admissible_continuousOn {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ)
    (hp : ContinuousOn p (Icc 0 prm.T)) (hu : ContinuousOn u (Icc 0 prm.T)) :
    IsAdjointInput prm θ p u := by
  rw [isAdmissiblePolicy_def] at hθ
  exact ⟨hθ.1.aestronglyMeasurable, hθ.2.1.aestronglyMeasurable,
    hθ.2.2.1.aestronglyMeasurable, hθ.2.2.2.1.aestronglyMeasurable,
    hp.aestronglyMeasurable measurableSet_Icc, hu.aestronglyMeasurable measurableSet_Icc⟩

/-- Clamped backward adjoint drift for `φ`. -/
noncomputable def clampedPhiDrift (prm : ModelParams) (θ : PrincipalPolicy)
    (p u psi : ℝ → StateDist) (chi t : ℝ) (phi : StateDist) : StateDist :=
  phiAdjointDrift prm (ODE.clampCube zero_le_one (p t))
    (ODE.clampCube (barU_pos prm).le (u t)) phi (psi t) chi
    (clamp01 (θ.lS t)) (clamp01 (θ.lI t)) (clamp01 (θ.lR t))
    (clampBox prm.V prm.hV.le (θ.v t))

/-- Definitional expansion of `clampedPhiDrift`. -/
theorem clampedPhiDrift_def (prm : ModelParams) (θ : PrincipalPolicy)
    (p u psi : ℝ → StateDist) (chi t : ℝ) (phi : StateDist) :
    clampedPhiDrift prm θ p u psi chi t phi = phiAdjointDrift prm (ODE.clampCube zero_le_one (p t))
      (ODE.clampCube (barU_pos prm).le (u t)) phi (psi t) chi (clamp01 (θ.lS t))
      (clamp01 (θ.lI t)) (clamp01 (θ.lR t)) (clampBox prm.V prm.hV.le (θ.v t)) := rfl

/-- Evaluation rule for `clampedPhiDrift`. -/
@[simp, grind =] theorem clampedPhiDrift_apply (prm : ModelParams) (θ : PrincipalPolicy)
    (p u psi : ℝ → StateDist) (chi t : ℝ) (phi : StateDist) :
    clampedPhiDrift prm θ p u psi chi t phi = phiAdjointDrift prm (ODE.clampCube zero_le_one (p t))
      (ODE.clampCube (barU_pos prm).le (u t)) phi (psi t) chi (clamp01 (θ.lS t))
      (clamp01 (θ.lI t)) (clamp01 (θ.lR t)) (clampBox prm.V prm.hV.le (θ.v t)) := rfl

/-- Clamped forward adjoint drift for `ψ`. -/
noncomputable def clampedPsiDrift (prm : ModelParams) (θ : PrincipalPolicy)
    (p u phi : ℝ → StateDist) (t : ℝ) (psi : StateDist) : StateDist :=
  psiAdjointDrift prm (ODE.clampCube zero_le_one (p t))
    (ODE.clampCube (barU_pos prm).le (u t)) (phi t) psi
    (clamp01 (θ.lS t)) (clamp01 (θ.lI t)) (clampBox prm.V prm.hV.le (θ.v t))

/-- Definitional expansion of `clampedPsiDrift`. -/
theorem clampedPsiDrift_def (prm : ModelParams) (θ : PrincipalPolicy)
    (p u phi : ℝ → StateDist) (t : ℝ) (psi : StateDist) :
    clampedPsiDrift prm θ p u phi t psi = psiAdjointDrift prm (ODE.clampCube zero_le_one (p t))
      (ODE.clampCube (barU_pos prm).le (u t)) (phi t) psi (clamp01 (θ.lS t))
      (clamp01 (θ.lI t)) (clampBox prm.V prm.hV.le (θ.v t)) := rfl

/-- Evaluation rule for `clampedPsiDrift`. -/
@[simp, grind =] theorem clampedPsiDrift_apply (prm : ModelParams) (θ : PrincipalPolicy)
    (p u phi : ℝ → StateDist) (t : ℝ) (psi : StateDist) :
    clampedPsiDrift prm θ p u phi t psi = psiAdjointDrift prm (ODE.clampCube zero_le_one (p t))
      (ODE.clampCube (barU_pos prm).le (u t)) (phi t) psi (clamp01 (θ.lS t))
      (clamp01 (θ.lI t)) (clampBox prm.V prm.hV.le (θ.v t)) := rfl

/-- On `[0, T]`, `clampedPhiDrift` agrees with `phiAdjointDrift` for admissible `(θ, p, u)`. -/
theorem clampedPhiDrift_eq_phiAdjointDrift {prm : ModelParams} {θ : PrincipalPolicy}
    {p u psi : ℝ → StateDist} {chi t : ℝ} {phi : StateDist} (ht : t ∈ Icc 0 prm.T)
    (hθ : IsAdmissiblePolicy prm θ) (hp : p t ∈ simplexSet)
    (hu : ∀ e : HealthState, u t e ∈ Icc 0 (barU prm)) :
    clampedPhiDrift prm θ p u psi chi t phi =
      phiAdjointDrift prm (p t) (u t) phi (psi t) chi (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t) := by
  rw [isAdmissiblePolicy_def] at hθ; have htb := hθ.2.2.2.2 t ht
  have hp_box := ODE.massSimplex_subset_boxCube HealthState 1 (simplexSet_def ▸ hp)
  rw [clampedPhiDrift_apply, ODE.clampCube_eq_self zero_le_one hp_box,
    ODE.clampCube_eq_self (barU_pos prm).le (fun e => hu e), clamp01_eq_self htb.1,
    clamp01_eq_self htb.2.1, clamp01_eq_self htb.2.2.1, clampBox_eq_self prm.hV.le htb.2.2.2]

/-- On `[0, T]`, `clampedPsiDrift` agrees with `psiAdjointDrift` for admissible `(θ, p, u)`. -/
theorem clampedPsiDrift_eq_psiAdjointDrift {prm : ModelParams} {θ : PrincipalPolicy}
    {p u phi : ℝ → StateDist} {t : ℝ} {psi : StateDist} (ht : t ∈ Icc 0 prm.T)
    (hθ : IsAdmissiblePolicy prm θ) (hp : p t ∈ simplexSet)
    (hu : ∀ e : HealthState, u t e ∈ Icc 0 (barU prm)) :
    clampedPsiDrift prm θ p u phi t psi =
      psiAdjointDrift prm (p t) (u t) (phi t) psi (θ.lS t) (θ.lI t) (θ.v t) := by
  rw [isAdmissiblePolicy_def] at hθ; have htb := hθ.2.2.2.2 t ht
  have hp_box := ODE.massSimplex_subset_boxCube HealthState 1 (simplexSet_def ▸ hp)
  rw [clampedPsiDrift_apply, ODE.clampCube_eq_self zero_le_one hp_box,
    ODE.clampCube_eq_self (barU_pos prm).le (fun e => hu e), clamp01_eq_self htb.1,
    clamp01_eq_self htb.2.1, clampBox_eq_self prm.hV.le htb.2.2.2]

/-- Uniform Lipschitz constant in `φ` of `clampedPhiDrift`. -/
def phiLipBound (prm : ModelParams) : ℝ :=
  4 * prm.beta + 3 * prm.beta ^ 2 * barU prm + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta

/-- Definitional expansion of `phiLipBound`. -/
theorem phiLipBound_def (prm : ModelParams) : phiLipBound prm =
    4 * prm.beta + 3 * prm.beta ^ 2 * barU prm + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta := rfl

/-- Nonnegativity of `phiLipBound`. -/
theorem phiLipBound_nonneg (prm : ModelParams) : 0 ≤ phiLipBound prm := by
  rw [phiLipBound_def]; have h1 := prm.hbeta.le; have h2 := (barU_pos prm).le
  have h3 := prm.hV.le; have h4 := prm.hgamma.le; have h5 := prm.heta; positivity

/-- Uniform Lipschitz constant in `ψ` of `clampedPsiDrift`. -/
def psiLipBound (prm : ModelParams) : ℝ :=
  2 * prm.beta + prm.beta ^ 2 * barU prm + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta

/-- Definitional expansion of `psiLipBound`. -/
theorem psiLipBound_def (prm : ModelParams) : psiLipBound prm =
    2 * prm.beta + prm.beta ^ 2 * barU prm + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta := rfl

/-- Nonnegativity of `psiLipBound`. -/
theorem psiLipBound_nonneg (prm : ModelParams) : 0 ≤ psiLipBound prm := by
  rw [psiLipBound_def]; have h1 := prm.hbeta.le; have h2 := (barU_pos prm).le
  have h3 := prm.hV.le; have h4 := prm.hgamma.le; have h5 := prm.heta; positivity

/-- Coupling constant `O(T)` of `ψ` inside `clampedPhiDrift`. -/
noncomputable def phiPsiCouplingBound (prm : ModelParams) : ℝ :=
  prm.beta * barU prm + (prm.beta ^ 2 / 2) * barU prm ^ 2

/-- Definitional expansion of `phiPsiCouplingBound`. -/
theorem phiPsiCouplingBound_def (prm : ModelParams) : phiPsiCouplingBound prm =
    prm.beta * barU prm + (prm.beta ^ 2 / 2) * barU prm ^ 2 := rfl

/-- Nonnegativity of `phiPsiCouplingBound`. -/
theorem phiPsiCouplingBound_nonneg (prm : ModelParams) : 0 ≤ phiPsiCouplingBound prm := by
  rw [phiPsiCouplingBound_def]; have h1 := prm.hbeta.le; have h2 := (barU_pos prm).le; positivity

/-- Coupling constant `O(1)` of `φ` inside `clampedPsiDrift`. -/
def psiPhiCouplingBound (prm : ModelParams) : ℝ := 2 * prm.beta ^ 2

/-- Definitional expansion of `psiPhiCouplingBound`. -/
theorem psiPhiCouplingBound_def (prm : ModelParams) :
    psiPhiCouplingBound prm = 2 * prm.beta ^ 2 := rfl

/-- Nonnegativity of `psiPhiCouplingBound`. -/
theorem psiPhiCouplingBound_nonneg (prm : ModelParams) : 0 ≤ psiPhiCouplingBound prm := by
  rw [psiPhiCouplingBound_def]; positivity

/-- Uniform `O(1)` inhomogeneous forcing bound on `clampedPhiDrift` when `|χ| ≤ barChi prm`. -/
def phiForceBound (prm : ModelParams) : ℝ :=
  2 * prm.Kp + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * barChi prm

/-- Definitional expansion of `phiForceBound`. -/
theorem phiForceBound_def (prm : ModelParams) : phiForceBound prm =
    2 * prm.Kp + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * barChi prm := rfl

/-- Positivity of `phiForceBound`. -/
theorem phiForceBound_pos (prm : ModelParams) : 0 < phiForceBound prm := by
  rw [phiForceBound_def]; have h1 := prm.hKp; have h2 := prm.hmS.le; have h3 := prm.hmI.le
  have h4 := prm.hmR.le; have h5 := prm.hmv.le; have h6 := prm.hV.le
  have h7 := (barChi_pos prm).le; positivity

private lemma abs_sub_le_two_norm (x : StateDist) (e₁ e₂ : HealthState) :
    |x e₁ - x e₂| ≤ 2 * ‖x‖ :=
  (abs_sub (x e₁) (x e₂)).trans (by linarith [abs_coord_le_norm x e₁, abs_coord_le_norm x e₂])

private lemma abs_clampCube01 (x : StateDist) (e : HealthState) :
    |ODE.clampCube zero_le_one x e| ≤ 1 := by
  have hb := ODE.clampCube_mem_boxCube zero_le_one x e
  rw [abs_of_nonneg hb.1]; exact hb.2

private lemma abs_clampCubeU_sub {U : ℝ} (hU : 0 ≤ U) (u : StateDist) (e₁ e₂ : HealthState) :
    |ODE.clampCube hU u e₁ - ODE.clampCube hU u e₂| ≤ U := by
  have h1 := ODE.clampCube_mem_boxCube hU u e₁
  have h2 := ODE.clampCube_mem_boxCube hU u e₂
  rw [abs_le]; constructor <;> linarith

private lemma abs_clamp01 (x : ℝ) : |clamp01 x| ≤ 1 := by
  have h := clamp01_mem_Icc x; rw [abs_of_nonneg h.1]; exact h.2

private lemma abs_one_sub_clamp01 (x : ℝ) : |1 - clamp01 x| ≤ 1 := by
  have h := clamp01_mem_Icc x; rw [abs_le]; constructor <;> linarith [h.1, h.2]

private lemma abs_clampBox (V : ℝ) (hV : 0 ≤ V) (x : ℝ) : |clampBox V hV x| ≤ V := by
  have h := clampBox_mem_Icc V hV x; rw [abs_of_nonneg h.1]; exact h.2

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg b)).trans (by simpa using hb)

private lemma abs_sq_le_one {a : ℝ} (ha : |a| ≤ 1) : |a ^ 2| ≤ 1 := by
  rw [abs_pow]; nlinarith [sq_abs a, abs_nonneg a]

private lemma norm_clampedPhiDrift_sub_phi_le (prm : ModelParams) (θ : PrincipalPolicy)
    (p u psi : ℝ → StateDist) (chi t : ℝ) (phi₁ phi₂ : StateDist) :
    ‖clampedPhiDrift prm θ p u psi chi t phi₁ - clampedPhiDrift prm θ p u psi chi t phi₂‖ ≤
      phiLipBound prm * ‖phi₁ - phi₂‖ := by
  let pc := ODE.clampCube zero_le_one (p t); let uc := ODE.clampCube (barU_pos prm).le (u t)
  let lS := clamp01 (θ.lS t); let lI := clamp01 (θ.lI t)
  let v := clampBox prm.V prm.hV.le (θ.v t); let d := phi₁ - phi₂
  have hpcS := abs_clampCube01 (p t) .S; have hpcI := abs_clampCube01 (p t) .I
  have huc := abs_clampCubeU_sub (barU_pos prm).le (u t) .S .I
  have hlIp : |lI * pc .I| ≤ 1 := abs_mul_le_one (abs_clamp01 _) hpcI
  have hlSI : |lS * lI| ≤ 1 := abs_mul_le_one (abs_clamp01 _) (abs_clamp01 _)
  have hlI2p : |lI ^ 2 * pc .I| ≤ 1 := abs_mul_le_one (abs_sq_le_one (abs_clamp01 _)) hpcI
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hbp := prm.hbeta.le; have hbu := (barU_pos prm).le; have hbg := prm.hgamma.le
  have haS : |minorAlphaHatS prm.beta lS lI (pc .I) (uc .S) (uc .I)| ≤
      1 + prm.beta * barU prm / 2 := by
    rw [minorAlphaHatS_def]; refine (abs_add_le _ _).trans ?_
    rw [abs_div, mul_assoc prm.beta _ _, abs_mul prm.beta, abs_mul (lI * pc .I),
      abs_of_pos prm.hbeta, abs_of_pos h2pos]
    have h2 : prm.beta * (|lI * pc .I| * |uc .S - uc .I|) / 2 ≤
        prm.beta * (1 * barU prm) / 2 := by gcongr
    linarith [abs_clamp01 (θ.lS t)]
  have hd_S : |(clampedPhiDrift prm θ p u psi chi t phi₁ -
      clampedPhiDrift prm θ p u psi chi t phi₂) .S| ≤
      (2 * prm.beta + prm.beta ^ 2 * barU prm + 2 * prm.V) * ‖d‖ := by
    let aS := minorAlphaHatS prm.beta lS lI (pc .I) (uc .S) (uc .I)
    have heq : (clampedPhiDrift prm θ p u psi chi t phi₁ -
        clampedPhiDrift prm θ p u psi chi t phi₂) .S =
        prm.beta * aS * (lI * pc .I) * (d .S - d .I) + v * (d .S - d .R) := by
      simp only [PiLp.sub_apply, clampedPhiDrift_apply, phiAdjointDrift_apply_S, d, aS, pc, uc,
        lS, lI, v]; ring
    rw [heq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul (prm.beta * aS * _), abs_mul (prm.beta * aS), abs_mul prm.beta, abs_mul v,
      abs_of_pos prm.hbeta]
    have hlip : prm.beta * |aS| * |lI * pc .I| ≤ prm.beta * (1 + prm.beta * barU prm / 2) :=
      (mul_le_mul_of_nonneg_left hlIp (mul_nonneg hbp (abs_nonneg _))).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left haS hbp)
    have h1 := mul_le_mul hlip (abs_sub_le_two_norm d .S .I) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (abs_clampBox prm.V prm.hV.le (θ.v t)) (abs_sub_le_two_norm d .S .R)
      (abs_nonneg _) prm.hV.le
    linarith
  have hd_I : |(clampedPhiDrift prm θ p u psi chi t phi₁ -
      clampedPhiDrift prm θ p u psi chi t phi₂) .I| ≤
      (2 * prm.beta + 2 * prm.beta ^ 2 * barU prm + 2 * prm.gamma) * ‖d‖ := by
    let c := (prm.beta * (lS * lI) + prm.beta ^ 2 * (lI ^ 2 * pc .I) * (uc .S - uc .I)) * pc .S
    have hc : |c| ≤ prm.beta + prm.beta ^ 2 * barU prm := by
      dsimp only [c]; rw [abs_mul]
      have hc0 : |prm.beta * (lS * lI) + prm.beta ^ 2 * (lI ^ 2 * pc .I) * (uc .S - uc .I)| ≤
          prm.beta + prm.beta ^ 2 * barU prm := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul prm.beta, abs_mul (prm.beta ^ 2 * _), abs_mul (prm.beta ^ 2),
          abs_of_pos prm.hbeta, abs_pow, abs_of_pos prm.hbeta]
        have h1 := mul_le_mul_of_nonneg_left hlSI hbp
        have h2 : prm.beta ^ 2 * |lI ^ 2 * pc .I| * |uc .S - uc .I| ≤
            prm.beta ^ 2 * 1 * barU prm := by gcongr
        linarith
      exact (mul_le_mul hc0 hpcS (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
    have heq : (clampedPhiDrift prm θ p u psi chi t phi₁ -
        clampedPhiDrift prm θ p u psi chi t phi₂) .I =
        c * (d .S - d .I) + prm.gamma * (d .I - d .R) := by
      simp only [PiLp.sub_apply, clampedPhiDrift_apply, phiAdjointDrift_apply_I, d, c, pc, uc,
        lS, lI]; ring
    rw [heq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul c, abs_mul prm.gamma, abs_of_pos prm.hgamma]
    have h1 := mul_le_mul hc (abs_sub_le_two_norm d .S .I) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (abs_sub_le_two_norm d .I .R) hbg; linarith
  have hd_R : |(clampedPhiDrift prm θ p u psi chi t phi₁ -
      clampedPhiDrift prm θ p u psi chi t phi₂) .R| ≤ (2 * prm.eta) * ‖d‖ := by
    have heq : (clampedPhiDrift prm θ p u psi chi t phi₁ -
        clampedPhiDrift prm θ p u psi chi t phi₂) .R = -prm.eta * (d .S - d .R) := by
      simp only [PiLp.sub_apply, clampedPhiDrift_apply, phiAdjointDrift_apply_R, d]; ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg prm.heta]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le_two_norm d .S .R) prm.heta).trans_eq (by ring)
  refine (norm_stateDist_le_sum_abs _).trans ?_; rw [phiLipBound_def]; linarith

private lemma norm_clampedPhiDrift_sub_psi_le (prm : ModelParams) (θ : PrincipalPolicy)
    (p u psi₁ psi₂ : ℝ → StateDist) (chi t : ℝ) (phi : StateDist) :
    ‖clampedPhiDrift prm θ p u psi₁ chi t phi - clampedPhiDrift prm θ p u psi₂ chi t phi‖ ≤
      phiPsiCouplingBound prm * ‖psi₁ t - psi₂ t‖ := by
  let pc := ODE.clampCube zero_le_one (p t); let uc := ODE.clampCube (barU_pos prm).le (u t)
  let lS := clamp01 (θ.lS t); let lI := clamp01 (θ.lI t)
  have hpcI := abs_clampCube01 (p t) .I
  have huc := abs_clampCubeU_sub (barU_pos prm).le (u t) .S .I
  have hlSI : |lS * lI| ≤ 1 := abs_mul_le_one (abs_clamp01 _) (abs_clamp01 _)
  have hlI2p : |lI ^ 2 * pc .I| ≤ 1 := abs_mul_le_one (abs_sq_le_one (abs_clamp01 _)) hpcI
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hd_S : (clampedPhiDrift prm θ p u psi₁ chi t phi -
      clampedPhiDrift prm θ p u psi₂ chi t phi) .S = 0 := by
    simp only [PiLp.sub_apply, clampedPhiDrift_apply, phiAdjointDrift_apply_S]; ring
  have hd_R : (clampedPhiDrift prm θ p u psi₁ chi t phi -
      clampedPhiDrift prm θ p u psi₂ chi t phi) .R = 0 := by
    simp only [PiLp.sub_apply, clampedPhiDrift_apply, phiAdjointDrift_apply_R]; ring
  have hd_I : |(clampedPhiDrift prm θ p u psi₁ chi t phi -
      clampedPhiDrift prm θ p u psi₂ chi t phi) .I| ≤
      phiPsiCouplingBound prm * ‖psi₁ t - psi₂ t‖ := by
    let c := prm.beta * (lS * lI) * (uc .S - uc .I) +
      (prm.beta ^ 2 / 2) * (lI ^ 2 * pc .I) * (uc .S - uc .I) ^ 2
    have heq : (clampedPhiDrift prm θ p u psi₁ chi t phi -
        clampedPhiDrift prm θ p u psi₂ chi t phi) .I = -(c * (psi₁ t - psi₂ t) .S) := by
      simp only [PiLp.sub_apply, clampedPhiDrift_apply, phiAdjointDrift_apply_I, c, pc, uc,
        lS, lI]; ring
    rw [heq, abs_neg, abs_mul, phiPsiCouplingBound_def]
    have hc : |c| ≤ prm.beta * barU prm + (prm.beta ^ 2 / 2) * barU prm ^ 2 := by
      dsimp only [c]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul (prm.beta * _), abs_mul prm.beta, abs_mul ((prm.beta ^ 2 / 2) * _),
        abs_mul (prm.beta ^ 2 / 2), abs_div, abs_pow, abs_of_pos prm.hbeta, abs_of_pos h2pos,
        abs_pow]
      have hsq : |uc .S - uc .I| ^ 2 ≤ barU prm ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huc 2
      have hbp := prm.hbeta.le
      have h2n : 0 ≤ prm.beta ^ 2 / 2 := div_nonneg (sq_nonneg _) zero_le_two
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hlSI hbp) huc (abs_nonneg _)
        (mul_nonneg hbp zero_le_one)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hlI2p h2n) hsq (sq_nonneg _)
        (mul_nonneg h2n zero_le_one); linarith
    exact mul_le_mul hc (abs_coord_le_norm (psi₁ t - psi₂ t) .S) (abs_nonneg _)
      (by rw [← phiPsiCouplingBound_def]; exact phiPsiCouplingBound_nonneg prm)
  refine (norm_stateDist_le_sum_abs _).trans ?_; rw [hd_S, hd_R, abs_zero]; linarith

private lemma norm_clampedPhiDrift_zero_le (prm : ModelParams) (θ : PrincipalPolicy)
    (p u psi : ℝ → StateDist) (chi t : ℝ) :
    ‖clampedPhiDrift prm θ p u psi chi t 0‖ ≤
      2 * prm.Kp + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * |chi| +
        phiPsiCouplingBound prm * ‖psi t‖ := by
  have hdiff := norm_clampedPhiDrift_sub_psi_le prm θ p u psi (fun _ => 0) chi t 0
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hzero : ‖clampedPhiDrift prm θ p u (fun _ => 0) chi t 0‖ ≤
      2 * prm.Kp + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * |chi| := by
    have hpcI := abs_clampCube01 (p t) .I; have h1S := abs_one_sub_clamp01 (θ.lS t)
    have h1I := abs_one_sub_clamp01 (θ.lI t); have h1R := abs_one_sub_clamp01 (θ.lR t)
    have hv := abs_clampBox prm.V prm.hV.le (θ.v t)
    have hS : |clampedPhiDrift prm θ p u (fun _ => 0) chi t 0 .S| ≤
        (prm.mS + prm.mv * prm.V) * |chi| := by
      rw [clampedPhiDrift_apply, phiAdjointDrift_apply_S]
      simp only [PiLp.zero_apply, sub_self, mul_zero, zero_add, abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_pos prm.hmS, abs_of_pos prm.hmv]
      nlinarith [prm.hmS.le, prm.hmv.le]
    have hI : |clampedPhiDrift prm θ p u (fun _ => 0) chi t 0 .I| ≤
        2 * prm.Kp + prm.mI * |chi| := by
      rw [clampedPhiDrift_apply, phiAdjointDrift_apply_I]
      simp only [PiLp.zero_apply, sub_self, mul_zero, add_zero, sub_zero]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_neg, abs_of_pos h2pos, abs_of_pos prm.hKp, abs_of_pos prm.hmI]
      have ha := mul_le_mul_of_nonneg_left hpcI (mul_nonneg zero_le_two prm.hKp.le)
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1I prm.hmI.le)
        (abs_nonneg chi)
      linarith
    have hR : |clampedPhiDrift prm θ p u (fun _ => 0) chi t 0 .R| ≤ prm.mR * |chi| := by
      rw [clampedPhiDrift_apply, phiAdjointDrift_apply_R]
      simp only [PiLp.zero_apply, sub_self, mul_zero, zero_add, abs_mul, abs_of_pos prm.hmR]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1R prm.hmR.le)
        (abs_nonneg _)).trans_eq (by ring)
    refine (norm_stateDist_le_sum_abs _).trans ?_; linarith
  have htri : ‖clampedPhiDrift prm θ p u psi chi t 0‖ ≤
      ‖clampedPhiDrift prm θ p u psi chi t 0 - clampedPhiDrift prm θ p u (fun _ => 0) chi t 0‖ +
        ‖clampedPhiDrift prm θ p u (fun _ => 0) chi t 0‖ := by
    calc ‖clampedPhiDrift prm θ p u psi chi t 0‖
      _ = ‖(clampedPhiDrift prm θ p u psi chi t 0 -
            clampedPhiDrift prm θ p u (fun _ => 0) chi t 0) +
            clampedPhiDrift prm θ p u (fun _ => 0) chi t 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  simp only [sub_zero] at hdiff; linarith

private lemma norm_clampedPsiDrift_sub_psi_le (prm : ModelParams) (θ : PrincipalPolicy)
    (p u phi : ℝ → StateDist) (t : ℝ) (psi₁ psi₂ : StateDist) :
    ‖clampedPsiDrift prm θ p u phi t psi₁ - clampedPsiDrift prm θ p u phi t psi₂‖ ≤
      psiLipBound prm * ‖psi₁ - psi₂‖ := by
  let pc := ODE.clampCube zero_le_one (p t); let uc := ODE.clampCube (barU_pos prm).le (u t)
  let lS := clamp01 (θ.lS t); let lI := clamp01 (θ.lI t)
  let v := clampBox prm.V prm.hV.le (θ.v t); let d := psi₁ - psi₂
  have hpcI := abs_clampCube01 (p t) .I
  have huc := abs_clampCubeU_sub (barU_pos prm).le (u t) .S .I
  have hv := abs_clampBox prm.V prm.hV.le (θ.v t)
  have hdS := abs_coord_le_norm d .S; have hdI := abs_coord_le_norm d .I
  have hdR := abs_coord_le_norm d .R
  have hlSIp : |lS * lI * pc .I| ≤ 1 :=
    abs_mul_le_one (abs_mul_le_one (abs_clamp01 _) (abs_clamp01 _)) hpcI
  have hlIp2 : |lI ^ 2 * pc .I ^ 2| ≤ 1 :=
    abs_mul_le_one (abs_sq_le_one (abs_clamp01 _)) (abs_sq_le_one hpcI)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  let c := prm.beta * (lS * lI * pc .I) +
    (prm.beta ^ 2 / 2) * (lI ^ 2 * pc .I ^ 2) * (uc .S - uc .I)
  have hc : |c| ≤ prm.beta + (prm.beta ^ 2 / 2) * barU prm := by
    dsimp only [c]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul prm.beta, abs_mul ((prm.beta ^ 2 / 2) * _), abs_mul (prm.beta ^ 2 / 2),
      abs_div, abs_pow, abs_of_pos prm.hbeta, abs_of_pos h2pos]
    have hbp := prm.hbeta.le; have hbu := (barU_pos prm).le
    have h1 := mul_le_mul_of_nonneg_left hlSIp hbp
    have h2 : prm.beta ^ 2 / 2 * |lI ^ 2 * pc .I ^ 2| * |uc .S - uc .I| ≤
        prm.beta ^ 2 / 2 * 1 * barU prm := by gcongr
    linarith
  have hS : |(clampedPsiDrift prm θ p u phi t psi₁ -
      clampedPsiDrift prm θ p u phi t psi₂) .S| ≤
      (prm.beta + (prm.beta ^ 2 / 2) * barU prm + prm.V + prm.eta) * ‖d‖ := by
    have heq : (clampedPsiDrift prm θ p u phi t psi₁ -
        clampedPsiDrift prm θ p u phi t psi₂) .S = -(c + v) * d .S + prm.eta * d .R := by
      simp only [PiLp.sub_apply, clampedPsiDrift_apply, psiAdjointDrift_apply_S, c, d, pc, uc,
        lS, lI, v]; ring
    rw [heq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg prm.heta]
    have hcv : |c + v| ≤ prm.beta + (prm.beta ^ 2 / 2) * barU prm + prm.V :=
      (abs_add_le c v).trans (by linarith)
    nlinarith [norm_nonneg d, prm.heta, abs_nonneg (c + v)]
  have hI : |(clampedPsiDrift prm θ p u phi t psi₁ -
      clampedPsiDrift prm θ p u phi t psi₂) .I| ≤
      (prm.beta + (prm.beta ^ 2 / 2) * barU prm + prm.gamma) * ‖d‖ := by
    have heq : (clampedPsiDrift prm θ p u phi t psi₁ -
        clampedPsiDrift prm θ p u phi t psi₂) .I = c * d .S - prm.gamma * d .I := by
      simp only [PiLp.sub_apply, clampedPsiDrift_apply, psiAdjointDrift_apply_I, c, d, pc, uc,
        lS, lI]; ring
    rw [heq]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos prm.hgamma]
    nlinarith [norm_nonneg d, prm.hgamma.le, abs_nonneg c]
  have hR : |(clampedPsiDrift prm θ p u phi t psi₁ -
      clampedPsiDrift prm θ p u phi t psi₂) .R| ≤ (prm.V + prm.gamma + prm.eta) * ‖d‖ := by
    have heq : (clampedPsiDrift prm θ p u phi t psi₁ -
        clampedPsiDrift prm θ p u phi t psi₂) .R =
        v * d .S + prm.gamma * d .I - prm.eta * d .R := by
      simp only [PiLp.sub_apply, clampedPsiDrift_apply, psiAdjointDrift_apply_R, d, v]; ring
    rw [heq]
    have h12 : |v * d .S + prm.gamma * d .I| ≤ (prm.V + prm.gamma) * ‖d‖ := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos prm.hgamma]
      have h1 := mul_le_mul hv hdS (abs_nonneg _) prm.hV.le
      have h2 := mul_le_mul_of_nonneg_left hdI prm.hgamma.le; linarith
    have h3 : |prm.eta * d .R| ≤ prm.eta * ‖d‖ := by
      rw [abs_mul, abs_of_nonneg prm.heta]; exact mul_le_mul_of_nonneg_left hdR prm.heta
    linarith [abs_sub (v * d .S + prm.gamma * d .I) (prm.eta * d .R)]
  refine (norm_stateDist_le_sum_abs _).trans ?_; rw [psiLipBound_def]; linarith

private lemma norm_clampedPsiDrift_sub_phi_le (prm : ModelParams) (θ : PrincipalPolicy)
    (p u phi₁ phi₂ : ℝ → StateDist) (t : ℝ) (psi : StateDist) :
    ‖clampedPsiDrift prm θ p u phi₁ t psi - clampedPsiDrift prm θ p u phi₂ t psi‖ ≤
      psiPhiCouplingBound prm * ‖phi₁ t - phi₂ t‖ := by
  let pc := ODE.clampCube zero_le_one (p t); let lI := clamp01 (θ.lI t)
  have hphi := abs_sub_le_two_norm (phi₁ t - phi₂ t) .S .I
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hprod : |lI ^ 2 * pc .I ^ 2 * pc .S| ≤ 1 :=
    abs_mul_le_one (abs_mul_le_one (abs_sq_le_one (abs_clamp01 _))
      (abs_sq_le_one (abs_clampCube01 _ .I))) (abs_clampCube01 _ .S)
  have hc : |(prm.beta ^ 2 / 2) * (lI ^ 2 * pc .I ^ 2 * pc .S) *
      ((phi₁ t - phi₂ t) .S - (phi₁ t - phi₂ t) .I)| ≤ prm.beta ^ 2 * ‖phi₁ t - phi₂ t‖ := by
    rw [abs_mul]
    have hcoeff : |(prm.beta ^ 2 / 2) * (lI ^ 2 * pc .I ^ 2 * pc .S)| ≤ prm.beta ^ 2 / 2 := by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos h2pos, sq_abs]
      exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (by rw [mul_one])
    nlinarith [abs_nonneg ((phi₁ t - phi₂ t) .S - (phi₁ t - phi₂ t) .I)]
  have hS : |(clampedPsiDrift prm θ p u phi₁ t psi -
      clampedPsiDrift prm θ p u phi₂ t psi) .S| ≤ prm.beta ^ 2 * ‖phi₁ t - phi₂ t‖ := by
    have heq : (clampedPsiDrift prm θ p u phi₁ t psi - clampedPsiDrift prm θ p u phi₂ t psi) .S =
        (prm.beta ^ 2 / 2) * (lI ^ 2 * pc .I ^ 2 * pc .S) *
          ((phi₁ t - phi₂ t) .S - (phi₁ t - phi₂ t) .I) := by
      simp only [PiLp.sub_apply, clampedPsiDrift_apply, psiAdjointDrift_apply_S, pc, lI]; ring
    rw [heq]; exact hc
  have hI : |(clampedPsiDrift prm θ p u phi₁ t psi -
      clampedPsiDrift prm θ p u phi₂ t psi) .I| ≤ prm.beta ^ 2 * ‖phi₁ t - phi₂ t‖ := by
    have heq : (clampedPsiDrift prm θ p u phi₁ t psi - clampedPsiDrift prm θ p u phi₂ t psi) .I =
        -((prm.beta ^ 2 / 2) * (lI ^ 2 * pc .I ^ 2 * pc .S) *
          ((phi₁ t - phi₂ t) .S - (phi₁ t - phi₂ t) .I)) := by
      simp only [PiLp.sub_apply, clampedPsiDrift_apply, psiAdjointDrift_apply_I, pc, lI]; ring
    rw [heq, abs_neg]; exact hc
  have hR : (clampedPsiDrift prm θ p u phi₁ t psi -
      clampedPsiDrift prm θ p u phi₂ t psi) .R = 0 := by
    simp only [PiLp.sub_apply, clampedPsiDrift_apply, psiAdjointDrift_apply_R]; ring
  refine (norm_stateDist_le_sum_abs _).trans ?_
  rw [hR, abs_zero, psiPhiCouplingBound_def]; linarith

private lemma norm_clampedPsiDrift_zero_le (prm : ModelParams) (θ : PrincipalPolicy)
    (p u phi : ℝ → StateDist) (t : ℝ) :
    ‖clampedPsiDrift prm θ p u phi t 0‖ ≤ psiPhiCouplingBound prm * ‖phi t‖ := by
  have h0 : clampedPsiDrift prm θ p u (fun _ => 0) t 0 = 0 := by
    ext e; cases e <;> simp [clampedPsiDrift_apply]
  simpa only [h0, sub_zero, Pi.zero_apply] using
    norm_clampedPsiDrift_sub_phi_le prm θ p u phi (fun _ => 0) t 0

private lemma aesm_clamped_pieces {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) :
    AEStronglyMeasurable (fun t => clamp01 (θ.lS t)) (volume.restrict (Icc 0 prm.T)) ∧
      AEStronglyMeasurable (fun t => clamp01 (θ.lI t)) (volume.restrict (Icc 0 prm.T)) ∧
      AEStronglyMeasurable (fun t => clamp01 (θ.lR t)) (volume.restrict (Icc 0 prm.T)) ∧
      AEStronglyMeasurable (fun t => clampBox prm.V prm.hV.le (θ.v t))
        (volume.restrict (Icc 0 prm.T)) ∧
      AEStronglyMeasurable (fun t => ODE.clampCube zero_le_one (p t) .S)
        (volume.restrict (Icc 0 prm.T)) ∧
      AEStronglyMeasurable (fun t => ODE.clampCube zero_le_one (p t) .I)
        (volume.restrict (Icc 0 prm.T)) ∧
      AEStronglyMeasurable (fun t => ODE.clampCube (barU_pos prm).le (u t) .S)
        (volume.restrict (Icc 0 prm.T)) ∧
      AEStronglyMeasurable (fun t => ODE.clampCube (barU_pos prm).le (u t) .I)
        (volume.restrict (Icc 0 prm.T)) := by
  rw [isAdjointInput_iff] at hIn
  have hpc := (ODE.continuous_clampCube (ι := HealthState) zero_le_one).comp_aestronglyMeasurable
    hIn.2.2.2.2.1
  have huc := (ODE.continuous_clampCube (ι := HealthState)
    (barU_pos prm).le).comp_aestronglyMeasurable hIn.2.2.2.2.2
  exact ⟨continuous_clamp01.comp_aestronglyMeasurable hIn.1,
    continuous_clamp01.comp_aestronglyMeasurable hIn.2.1,
    continuous_clamp01.comp_aestronglyMeasurable hIn.2.2.1,
    (continuous_clampBox prm.V prm.hV.le).comp_aestronglyMeasurable hIn.2.2.2.1,
    aesm_coord hpc .S, aesm_coord hpc .I, aesm_coord huc .S, aesm_coord huc .I⟩

private lemma aesm_clampedPhiDrift {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u)
    (psi : C(Icc 0 prm.T, StateDist)) (chi : ℝ) (phi : StateDist) :
    AEStronglyMeasurable
      (fun t => clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi t phi)
      (volume.restrict (Icc 0 prm.T)) := by
  obtain ⟨hlS, hlI, hlR, hv, hpS, hpI, huS, huI⟩ := aesm_clamped_pieces hIn
  have hpsi : AEStronglyMeasurable (IccExtend prm.hT.le psi) (volume.restrict (Icc 0 prm.T)) :=
    (psi.continuous.Icc_extend' (h := prm.hT.le)).aestronglyMeasurable
  have hpsiS := aesm_coord hpsi .S
  have hC : ∀ c : ℝ, AEStronglyMeasurable (fun _ : ℝ => c) (volume.restrict (Icc 0 prm.T)) :=
    fun _ => measurable_const.aestronglyMeasurable
  have haS : AEStronglyMeasurable (fun t => minorAlphaHatS prm.beta (clamp01 (θ.lS t))
      (clamp01 (θ.lI t)) (ODE.clampCube zero_le_one (p t) .I)
      (ODE.clampCube (barU_pos prm).le (u t) .S)
      (ODE.clampCube (barU_pos prm).le (u t) .I)) (volume.restrict (Icc 0 prm.T)) := by
    have hfun : (fun t => minorAlphaHatS prm.beta (clamp01 (θ.lS t)) (clamp01 (θ.lI t))
        (ODE.clampCube zero_le_one (p t) .I) (ODE.clampCube (barU_pos prm).le (u t) .S)
        (ODE.clampCube (barU_pos prm).le (u t) .I)) = fun t =>
        clamp01 (θ.lS t) + prm.beta * (clamp01 (θ.lI t) * ODE.clampCube zero_le_one (p t) .I) *
          (ODE.clampCube (barU_pos prm).le (u t) .S -
            ODE.clampCube (barU_pos prm).le (u t) .I) * (2⁻¹ : ℝ) := by
      ext t; rw [minorAlphaHatS_def, div_eq_mul_inv]
    rw [hfun]
    exact hlS.add ((((hlI.mul hpI).const_mul prm.beta).mul (huS.sub huI)).mul_const (2⁻¹ : ℝ))
  have heq : (fun t => clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi t phi) =
      fun t => stateDistMk
        (clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi t phi .S)
        (clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi t phi .I)
        (clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi t phi .R) := by
    ext t e; cases e <;> rfl
  rw [heq]; refine aesm_stateDistMk ?_ ?_ ?_
  · simp only [clampedPhiDrift_apply, phiAdjointDrift_apply_S]
    exact (((((haS.const_mul prm.beta).mul hlI).mul hpI).mul_const _).add
      (hv.mul_const _)).add (((((hC 1).sub hlS).const_mul prm.mS).add
      (hv.const_mul prm.mv)).mul_const chi)
  · simp only [clampedPhiDrift_apply, phiAdjointDrift_apply_I]
    exact (((((hpI.const_mul (-2 * prm.Kp)).add
      (((((hlS.const_mul prm.beta).mul hlI).add
        ((((hlI.pow 2).const_mul (prm.beta ^ 2)).mul hpI).mul (huS.sub huI))).mul hpS).mul_const
        _)).add_const _).sub
      (((((hlS.const_mul prm.beta).mul hlI).mul (huS.sub huI)).add
        ((((hlI.pow 2).const_mul (prm.beta ^ 2 / 2)).mul hpI).mul ((huS.sub huI).pow 2))).mul
        hpsiS)).add ((((hC 1).sub hlI).const_mul prm.mI).mul_const chi))
  · simp only [clampedPhiDrift_apply, phiAdjointDrift_apply_R]
    exact (((hC 1).sub hlR).const_mul prm.mR).mul_const chi |>.const_add _

private lemma aesm_clampedPsiDrift {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u)
    (phi : C(Icc 0 prm.T, StateDist)) (psi : StateDist) :
    AEStronglyMeasurable
      (fun t => clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) t psi)
      (volume.restrict (Icc 0 prm.T)) := by
  obtain ⟨hlS, hlI, -, hv, hpS, hpI, huS, huI⟩ := aesm_clamped_pieces hIn
  have hphi : AEStronglyMeasurable (IccExtend prm.hT.le phi) (volume.restrict (Icc 0 prm.T)) :=
    (phi.continuous.Icc_extend' (h := prm.hT.le)).aestronglyMeasurable
  have hC : ∀ c : ℝ, AEStronglyMeasurable (fun _ : ℝ => c) (volume.restrict (Icc 0 prm.T)) :=
    fun _ => measurable_const.aestronglyMeasurable
  have h1 := ((((hlI.pow 2).const_mul (prm.beta ^ 2 / 2)).mul (hpI.pow 2)).mul hpS).mul
    ((aesm_coord hphi .S).sub (aesm_coord hphi .I))
  have h2 := ((((hlS.const_mul prm.beta).mul hlI).mul hpI).add
    ((((hlI.pow 2).const_mul (prm.beta ^ 2 / 2)).mul (hpI.pow 2)).mul (huS.sub huI))).mul_const
    (psi .S)
  have heq : (fun t => clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) t psi) =
      fun t => stateDistMk
        (clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) t psi .S)
        (clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) t psi .I)
        (clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) t psi .R) := by
    ext t e; cases e <;> rfl
  rw [heq]; refine aesm_stateDistMk ?_ ?_ ?_
  · simp only [clampedPsiDrift_apply, psiAdjointDrift_apply_S]
    exact ((h1.sub h2).add_const _).sub (hv.mul_const _)
  · simp only [clampedPsiDrift_apply, psiAdjointDrift_apply_I]
    convert (h1.neg.add h2).sub (hC (prm.gamma * psi .I)) using 1
    ext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]; ring
  · simp only [clampedPsiDrift_apply, psiAdjointDrift_apply_R]
    exact ((hv.mul_const _).add_const _).sub (hC _)

/-- `clampedPhiDrift` is `L¹`-Carathéodory–Lipschitz on `[0, T]` with constant weight
`phiLipBound prm` for any `ψ ∈ C([0, T], StateDist)`. -/
theorem isCaratheodoryLipschitzOn_clampedPhiDrift {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u)
    (psi : C(Icc 0 prm.T, StateDist)) (chi : ℝ) :
    ODE.IsCaratheodoryLipschitzOn
      (clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi) 0 prm.T
      (fun _ => phiLipBound prm) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    psi.continuous.Icc_extend'.continuousOn
  have hInt0 : IntegrableOn
      (fun t => clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi t 0) (Icc 0 prm.T) := by
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top (aesm_clampedPhiDrift hIn psi chi 0)
      (2 * prm.Kp + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * |chi| +
        phiPsiCouplingBound prm * max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine (norm_clampedPhiDrift_zero_le prm θ p u (IccExtend prm.hT.le psi) chi t).trans ?_
    gcongr
    · exact phiPsiCouplingBound_nonneg prm
    · exact (hM t ht).trans (le_max_left M 0)
  exact ⟨prm.hT.le, continuousOn_const.integrableOn_Icc,
    Eventually.of_forall fun _ => phiLipBound_nonneg prm,
    fun x => aesm_clampedPhiDrift hIn psi chi x, hInt0,
    Eventually.of_forall fun t x y => norm_clampedPhiDrift_sub_phi_le prm θ p u _ chi t x y⟩

/-- `clampedPsiDrift` is `L¹`-Carathéodory–Lipschitz on `[0, T]` with constant weight
`psiLipBound prm` for any `φ ∈ C([0, T], StateDist)`. -/
theorem isCaratheodoryLipschitzOn_clampedPsiDrift {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u)
    (phi : C(Icc 0 prm.T, StateDist)) :
    ODE.IsCaratheodoryLipschitzOn
      (clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi)) 0 prm.T
      (fun _ => psiLipBound prm) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    phi.continuous.Icc_extend'.continuousOn
  have hInt0 : IntegrableOn
      (fun t => clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) t 0) (Icc 0 prm.T) := by
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top (aesm_clampedPsiDrift hIn phi 0)
      (psiPhiCouplingBound prm * max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine (norm_clampedPsiDrift_zero_le prm θ p u (IccExtend prm.hT.le phi) t).trans ?_
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0))
      (psiPhiCouplingBound_nonneg prm)
  exact ⟨prm.hT.le, continuousOn_const.integrableOn_Icc,
    Eventually.of_forall fun _ => psiLipBound_nonneg prm,
    fun x => aesm_clampedPsiDrift hIn phi x, hInt0,
    Eventually.of_forall fun t x y => norm_clampedPsiDrift_sub_psi_le prm θ p u _ t x y⟩

/-- Backward `φ`-step solver mapping `ψ ∈ C([0, T], StateDist)` to the unique continuous backward
solution of `φ' = clampedPhiDrift ...`, `φ(T) = 0`. -/
noncomputable def phiStep (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) (psi : C(Icc 0 prm.T, StateDist)) : C(Icc 0 prm.T, StateDist) := by
  classical
  exact if h : IsAdjointInput prm θ p u then
    ⟨fun t : Icc 0 prm.T => ((isCaratheodoryLipschitzOn_clampedPhiDrift h psi chi).backwardSol 0) t,
      ((isCaratheodoryLipschitzOn_clampedPhiDrift h psi chi).continuousOn_backwardSol
        0).domRestrict⟩
  else 0

/-- Definitional equation for `phiStep`. -/
theorem phiStep_def (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) (psi : C(Icc 0 prm.T, StateDist)) : phiStep prm θ p u chi psi = by
      classical
      exact if h : IsAdjointInput prm θ p u then ⟨fun t : Icc 0 prm.T =>
        ((isCaratheodoryLipschitzOn_clampedPhiDrift h psi chi).backwardSol 0) t,
        ((isCaratheodoryLipschitzOn_clampedPhiDrift h psi chi).continuousOn_backwardSol
          0).domRestrict⟩ else 0 := rfl

/-- Forward `ψ`-step solver mapping `φ ∈ C([0, T], StateDist)` to the unique continuous forward
solution of `ψ' = clampedPsiDrift ...`, `ψ(0) = 0`. -/
noncomputable def psiStep (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (phi : C(Icc 0 prm.T, StateDist)) : C(Icc 0 prm.T, StateDist) := by
  classical
  exact if h : IsAdjointInput prm θ p u then
    ⟨fun t : Icc 0 prm.T => ((isCaratheodoryLipschitzOn_clampedPsiDrift h phi).forwardSol 0) t,
      ((isCaratheodoryLipschitzOn_clampedPsiDrift h phi).continuousOn_forwardSol 0).domRestrict⟩
  else 0

/-- Definitional equation for `psiStep`. -/
theorem psiStep_def (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (phi : C(Icc 0 prm.T, StateDist)) : psiStep prm θ p u phi = by
      classical
      exact if h : IsAdjointInput prm θ p u then ⟨fun t : Icc 0 prm.T =>
        ((isCaratheodoryLipschitzOn_clampedPsiDrift h phi).forwardSol 0) t,
        ((isCaratheodoryLipschitzOn_clampedPsiDrift h phi).continuousOn_forwardSol
          0).domRestrict⟩ else 0 := rfl

/-- Explicit `O(T^3)` contraction factor of the two-step adjoint sweep `psiStep ∘ phiStep`. -/
noncomputable def adjointContractionFactor (prm : ModelParams) : ℝ :=
  prm.T ^ 2 * phiPsiCouplingBound prm * psiPhiCouplingBound prm *
    Real.exp (prm.T * (phiLipBound prm + psiLipBound prm))

/-- Definitional expansion of `adjointContractionFactor`. -/
theorem adjointContractionFactor_def (prm : ModelParams) : adjointContractionFactor prm =
    prm.T ^ 2 * phiPsiCouplingBound prm * psiPhiCouplingBound prm *
      Real.exp (prm.T * (phiLipBound prm + psiLipBound prm)) := rfl

/-- Nonnegativity of `adjointContractionFactor`. -/
theorem adjointContractionFactor_nonneg (prm : ModelParams) : 0 ≤ adjointContractionFactor prm := by
  rw [adjointContractionFactor_def]; have h1 := prm.hT.le
  have h2 := phiPsiCouplingBound_nonneg prm; have h3 := psiPhiCouplingBound_nonneg prm; positivity

/-- Computable short-horizon condition ensuring `psiStep ∘ phiStep` contracts with factor `≤ 1 / 2`.
-/
def IsShortAdjointHorizon (prm : ModelParams) : Prop := adjointContractionFactor prm ≤ 1 / 2

/-- Definitional expansion of `IsShortAdjointHorizon`. -/
theorem isShortAdjointHorizon_def (prm : ModelParams) :
    IsShortAdjointHorizon prm = (adjointContractionFactor prm ≤ 1 / 2) := rfl

/-- Equivalence characterization of `IsShortAdjointHorizon`. -/
@[simp, grind =] theorem isShortAdjointHorizon_iff (prm : ModelParams) :
    IsShortAdjointHorizon prm ↔ adjointContractionFactor prm ≤ 1 / 2 := Iff.rfl

private lemma phiStep_eqOn {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (chi : ℝ) (psi : C(Icc 0 prm.T, StateDist))
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    IccExtend prm.hT.le (phiStep prm θ p u chi psi) t =
      ((isCaratheodoryLipschitzOn_clampedPhiDrift hIn psi chi).backwardSol 0) t := by
  classical
  rw [IccExtend_of_mem prm.hT.le _ ht, phiStep_def, dite_eq_left hIn]; rfl

private lemma psiStep_eqOn {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (phi : C(Icc 0 prm.T, StateDist))
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    IccExtend prm.hT.le (psiStep prm θ p u phi) t =
      ((isCaratheodoryLipschitzOn_clampedPsiDrift hIn phi).forwardSol 0) t := by
  classical
  rw [IccExtend_of_mem prm.hT.le _ ht, psiStep_def, dite_eq_left hIn]; rfl

/-- Terminal boundary condition `phiStep ... T = 0`. -/
theorem phiStep_terminal {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (chi : ℝ) (psi : C(Icc 0 prm.T, StateDist)) :
    phiStep prm θ p u chi psi ⟨prm.T, right_mem_Icc.mpr prm.hT.le⟩ = 0 := by
  classical
  have h := (isCaratheodoryLipschitzOn_clampedPhiDrift hIn psi chi).backwardSol_terminal 0
  rw [phiStep_def, dite_eq_left hIn]; exact h

/-- Initial boundary condition `psiStep ... 0 = 0`. -/
theorem psiStep_initial {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (phi : C(Icc 0 prm.T, StateDist)) :
    psiStep prm θ p u phi ⟨0, left_mem_Icc.mpr prm.hT.le⟩ = 0 := by
  classical
  have h := (isCaratheodoryLipschitzOn_clampedPsiDrift hIn phi).forwardSol_initial 0
  rw [psiStep_def, dite_eq_left hIn]; exact h

/-- Backward integral equation satisfied by `phiStep`. -/
theorem phiStep_eq_sub_intervalIntegral {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (chi : ℝ)
    (psi : C(Icc 0 prm.T, StateDist)) {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    IccExtend prm.hT.le (phiStep prm θ p u chi psi) t = 0 - ∫ s in t..prm.T,
      clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi s
        (IccExtend prm.hT.le (phiStep prm θ p u chi psi) s) := by
  rw [phiStep_eqOn hIn chi psi ht,
    (isCaratheodoryLipschitzOn_clampedPhiDrift hIn psi chi).backwardSol_eq_sub_intervalIntegral
      0 t ht]
  congr 1; refine intervalIntegral.integral_congr fun s hs => ?_
  have hsb : s ∈ Icc 0 prm.T := by rw [uIcc_of_le ht.2] at hs; exact ⟨ht.1.trans hs.1, hs.2⟩
  rw [phiStep_eqOn hIn chi psi hsb]

/-- Forward integral equation satisfied by `psiStep`. -/
theorem psiStep_eq_add_intervalIntegral {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u)
    (phi : C(Icc 0 prm.T, StateDist)) {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    IccExtend prm.hT.le (psiStep prm θ p u phi) t = 0 + ∫ s in (0 : ℝ)..t,
      clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) s
        (IccExtend prm.hT.le (psiStep prm θ p u phi) s) := by
  rw [psiStep_eqOn hIn phi ht,
    (isCaratheodoryLipschitzOn_clampedPsiDrift hIn phi).forwardSol_eq_add_intervalIntegral 0 t ht]
  congr 1; refine intervalIntegral.integral_congr fun s hs => ?_
  have hsb : s ∈ Icc 0 prm.T := by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
  rw [psiStep_eqOn hIn phi hsb]

private lemma norm_phiStep_sub_le_of_eq {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (chi : ℝ)
    (psi : C(Icc 0 prm.T, StateDist)) {f₂ : ℝ → StateDist → StateDist} {q₂ : ℝ → StateDist}
    (hq₂ : ContinuousOn q₂ (Icc 0 prm.T))
    (hf₂_int : IntegrableOn (fun s => f₂ s (q₂ s)) (Icc 0 prm.T))
    (hq₂T : q₂ prm.T = 0) (hq₂_eq : ∀ s ∈ Icc 0 prm.T, q₂ s = 0 - ∫ τ in s..prm.T, f₂ τ (q₂ τ))
    {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ s ∈ Icc 0 prm.T,
      ‖clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi s (q₂ s) - f₂ s (q₂ s)‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    ‖phiStep prm θ p u chi psi ⟨t, ht⟩ - q₂ t‖ ≤
      prm.T * C * Real.exp (prm.T * phiLipBound prm) := by
  let q₁ := IccExtend prm.hT.le (phiStep prm θ p u chi psi)
  have hf₁ := isCaratheodoryLipschitzOn_clampedPhiDrift hIn psi chi
  have hq₁ : ContinuousOn q₁ (Icc 0 prm.T) :=
    ((phiStep prm θ p u chi psi).continuous.Icc_extend' (h := prm.hT.le)).continuousOn
  have hT1 : q₁ prm.T = 0 := by
    dsimp only [q₁]; rw [IccExtend_of_mem prm.hT.le _ (right_mem_Icc.mpr prm.hT.le)]
    exact phiStep_terminal hIn chi psi
  have hbnd := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf₁ hq₁ hq₂ hf₂_int
    (fun s hs => by rw [hT1]; exact phiStep_eq_sub_intervalIntegral hIn chi psi hs)
    (fun s hs => by rw [hq₂T]; exact hq₂_eq s hs) t ht
  rw [hT1, hq₂T, sub_self, norm_zero, zero_add] at hbnd
  have hsub : IntegrableOn (fun s => ‖clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi s
      (q₂ s) - f₂ s (q₂ s)‖) (Icc 0 prm.T) := ((hf₁.integrableOn_comp hq₂).sub hf₂_int).norm
  have hint : (∫ s in t..prm.T, ‖clampedPhiDrift prm θ p u (IccExtend prm.hT.le psi) chi s
      (q₂ s) - f₂ s (q₂ s)‖) ≤ prm.T * C := by
    have hm := intervalIntegral.integral_mono_on ht.2
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hsub.mono_set (Icc_subset_Icc_left ht.1))) intervalIntegrable_const
      fun s hs => hpt s ⟨ht.1.trans hs.1, hs.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (sub_le_self prm.T ht.1) hC)
  have hexp : Real.exp (∫ _ in t..prm.T, phiLipBound prm) ≤
      Real.exp (prm.T * phiLipBound prm) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (sub_le_self prm.T ht.1) (phiLipBound_nonneg prm)
  have heq : phiStep prm θ p u chi psi ⟨t, ht⟩ = q₁ t := by
    dsimp only [q₁]; rw [IccExtend_of_mem prm.hT.le _ ht]
  rw [heq]; exact hbnd.trans (mul_le_mul hint hexp (Real.exp_pos _).le (mul_nonneg prm.hT.le hC))

private lemma norm_psiStep_sub_le_of_eq {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (phi : C(Icc 0 prm.T, StateDist))
    {f₂ : ℝ → StateDist → StateDist} {q₂ : ℝ → StateDist} (hq₂ : ContinuousOn q₂ (Icc 0 prm.T))
    (hf₂_int : IntegrableOn (fun s => f₂ s (q₂ s)) (Icc 0 prm.T))
    (hq₂0 : q₂ 0 = 0) (hq₂_eq : ∀ s ∈ Icc 0 prm.T, q₂ s = 0 + ∫ τ in (0 : ℝ)..s, f₂ τ (q₂ τ))
    {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ s ∈ Icc 0 prm.T,
      ‖clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) s (q₂ s) - f₂ s (q₂ s)‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    ‖psiStep prm θ p u phi ⟨t, ht⟩ - q₂ t‖ ≤ prm.T * C * Real.exp (prm.T * psiLipBound prm) := by
  let q₁ := IccExtend prm.hT.le (psiStep prm θ p u phi)
  have hf₁ := isCaratheodoryLipschitzOn_clampedPsiDrift hIn phi
  have hq₁ : ContinuousOn q₁ (Icc 0 prm.T) :=
    ((psiStep prm θ p u phi).continuous.Icc_extend' (h := prm.hT.le)).continuousOn
  have h01 : q₁ 0 = 0 := by
    dsimp only [q₁]; rw [IccExtend_of_mem prm.hT.le _ (left_mem_Icc.mpr prm.hT.le)]
    exact psiStep_initial hIn phi
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁ hq₁ hq₂ hf₂_int
    (fun s hs => by rw [h01]; exact psiStep_eq_add_intervalIntegral hIn phi hs)
    (fun s hs => by rw [hq₂0]; exact hq₂_eq s hs) t ht
  rw [h01, hq₂0, sub_self, norm_zero, zero_add] at hbnd
  have hsub : IntegrableOn (fun s => ‖clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) s
      (q₂ s) - f₂ s (q₂ s)‖) (Icc 0 prm.T) := ((hf₁.integrableOn_comp hq₂).sub hf₂_int).norm
  have hint : (∫ s in (0 : ℝ)..t, ‖clampedPsiDrift prm θ p u (IccExtend prm.hT.le phi) s
      (q₂ s) - f₂ s (q₂ s)‖) ≤ prm.T * C := by
    have hm := intervalIntegral.integral_mono_on ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hsub.mono_set (Icc_subset_Icc_right ht.2))) intervalIntegrable_const
      fun s hs => hpt s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right ht.2 hC)
  have hexp : Real.exp (∫ _ in (0 : ℝ)..t, psiLipBound prm) ≤
      Real.exp (prm.T * psiLipBound prm) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right ht.2 (psiLipBound_nonneg prm)
  have heq : psiStep prm θ p u phi ⟨t, ht⟩ = q₁ t := by
    dsimp only [q₁]; rw [IccExtend_of_mem prm.hT.le _ ht]
  rw [heq]; exact hbnd.trans (mul_le_mul hint hexp (Real.exp_pos _).le (mul_nonneg prm.hT.le hC))

/-- Quantitative Grönwall contraction bound for `phiStep` in `ψ`. -/
theorem dist_phiStep_le {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (chi : ℝ) (psi₁ psi₂ : C(Icc 0 prm.T, StateDist)) :
    dist (phiStep prm θ p u chi psi₁) (phiStep prm θ p u chi psi₂) ≤
      prm.T * phiPsiCouplingBound prm * Real.exp (prm.T * phiLipBound prm) * dist psi₁ psi₂ := by
  have hpc := phiPsiCouplingBound_nonneg prm
  rw [ContinuousMap.dist_le (by have := prm.hT.le; positivity)]; rintro ⟨t, ht⟩
  let q₂ := IccExtend prm.hT.le (phiStep prm θ p u chi psi₂)
  have hq₂ : ContinuousOn q₂ (Icc 0 prm.T) :=
    ((phiStep prm θ p u chi psi₂).continuous.Icc_extend' (h := prm.hT.le)).continuousOn
  have hT2 : q₂ prm.T = 0 := by
    dsimp only [q₂]; rw [IccExtend_of_mem prm.hT.le _ (right_mem_Icc.mpr prm.hT.le)]
    exact phiStep_terminal hIn chi psi₂
  have hb := norm_phiStep_sub_le_of_eq hIn chi psi₁ hq₂
    ((isCaratheodoryLipschitzOn_clampedPhiDrift hIn psi₂ chi).integrableOn_comp hq₂) hT2
    (fun s hs => phiStep_eq_sub_intervalIntegral hIn chi psi₂ hs) (mul_nonneg hpc dist_nonneg)
    (fun s hs => by
      refine (norm_clampedPhiDrift_sub_psi_le prm θ p u _ _ chi s (q₂ s)).trans ?_
      rw [IccExtend_of_mem prm.hT.le _ hs, IccExtend_of_mem prm.hT.le _ hs, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f := psi₁) (g := psi₂) ⟨s, hs⟩) hpc) ht
  have heq : dist (phiStep prm θ p u chi psi₁ ⟨t, ht⟩) (phiStep prm θ p u chi psi₂ ⟨t, ht⟩) =
      ‖phiStep prm θ p u chi psi₁ ⟨t, ht⟩ - q₂ t‖ := by
    dsimp only [q₂]; rw [dist_eq_norm, IccExtend_of_mem prm.hT.le _ ht]
  rw [heq]; exact hb.trans_eq (by ring)

/-- Quantitative Grönwall contraction bound for `psiStep` in `φ`. -/
theorem dist_psiStep_le {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (phi₁ phi₂ : C(Icc 0 prm.T, StateDist)) :
    dist (psiStep prm θ p u phi₁) (psiStep prm θ p u phi₂) ≤
      prm.T * psiPhiCouplingBound prm * Real.exp (prm.T * psiLipBound prm) * dist phi₁ phi₂ := by
  have hpc := psiPhiCouplingBound_nonneg prm
  rw [ContinuousMap.dist_le (by have := prm.hT.le; positivity)]; rintro ⟨t, ht⟩
  let q₂ := IccExtend prm.hT.le (psiStep prm θ p u phi₂)
  have hq₂ : ContinuousOn q₂ (Icc 0 prm.T) :=
    ((psiStep prm θ p u phi₂).continuous.Icc_extend' (h := prm.hT.le)).continuousOn
  have h02 : q₂ 0 = 0 := by
    dsimp only [q₂]; rw [IccExtend_of_mem prm.hT.le _ (left_mem_Icc.mpr prm.hT.le)]
    exact psiStep_initial hIn phi₂
  have hb := norm_psiStep_sub_le_of_eq hIn phi₁ hq₂
    ((isCaratheodoryLipschitzOn_clampedPsiDrift hIn phi₂).integrableOn_comp hq₂) h02
    (fun s hs => psiStep_eq_add_intervalIntegral hIn phi₂ hs) (mul_nonneg hpc dist_nonneg)
    (fun s hs => by
      refine (norm_clampedPsiDrift_sub_phi_le prm θ p u _ _ s (q₂ s)).trans ?_
      rw [IccExtend_of_mem prm.hT.le _ hs, IccExtend_of_mem prm.hT.le _ hs, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f := phi₁) (g := phi₂) ⟨s, hs⟩) hpc) ht
  have heq : dist (psiStep prm θ p u phi₁ ⟨t, ht⟩) (psiStep prm θ p u phi₂ ⟨t, ht⟩) =
      ‖psiStep prm θ p u phi₁ ⟨t, ht⟩ - q₂ t‖ := by
    dsimp only [q₂]; rw [dist_eq_norm, IccExtend_of_mem prm.hT.le _ ht]
  rw [heq]; exact hb.trans_eq (by ring)

/-- Composite contraction estimate for `psiStep ∘ phiStep`. -/
theorem dist_psiStep_phiStep_le {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (chi : ℝ) (psi₁ psi₂ : C(Icc 0 prm.T, StateDist)) :
    dist (psiStep prm θ p u (phiStep prm θ p u chi psi₁))
        (psiStep prm θ p u (phiStep prm θ p u chi psi₂)) ≤
      adjointContractionFactor prm * dist psi₁ psi₂ := by
  have h1 := dist_phiStep_le hIn chi psi₁ psi₂
  have h2 := dist_psiStep_le hIn (phiStep prm θ p u chi psi₁) (phiStep prm θ p u chi psi₂)
  have hc : 0 ≤ prm.T * psiPhiCouplingBound prm * Real.exp (prm.T * psiLipBound prm) := by
    have hT := prm.hT.le; have hpc := psiPhiCouplingBound_nonneg prm; positivity
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 hc).trans_eq ?_)
  rw [adjointContractionFactor_def, show prm.T * (phiLipBound prm + psiLipBound prm) =
    prm.T * phiLipBound prm + prm.T * psiLipBound prm by ring, Real.exp_add]; ring

/-- A priori `O(T)` sup-norm estimate on `phiStep`. -/
theorem norm_phiStep_le {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) {chi : ℝ} (hchi : |chi| ≤ barChi prm)
    (psi : C(Icc 0 prm.T, StateDist)) (t : Icc 0 prm.T) :
    ‖phiStep prm θ p u chi psi t‖ ≤ prm.T * (phiForceBound prm + phiPsiCouplingBound prm * ‖psi‖) *
        Real.exp (prm.T * phiLipBound prm) := by
  have hC0 : 0 ≤ phiForceBound prm + phiPsiCouplingBound prm * ‖psi‖ :=
    add_nonneg (phiForceBound_pos prm).le
      (mul_nonneg (phiPsiCouplingBound_nonneg prm) (norm_nonneg _))
  simpa only [sub_zero] using norm_phiStep_sub_le_of_eq hIn chi psi (f₂ := fun _ _ => 0)
    (q₂ := fun _ => 0) continuousOn_const integrableOn_zero rfl (fun _ _ => by simp) hC0
    (fun s hs => by
      rw [sub_zero]; refine (norm_clampedPhiDrift_zero_le prm θ p u _ chi s).trans ?_
      rw [IccExtend_of_mem prm.hT.le _ hs, phiForceBound_def]
      have hmS := prm.hmS.le; have hmI := prm.hmI.le; have hmR := prm.hmR.le
      have hmv := prm.hmv.le; have hV := prm.hV.le
      have h1 := mul_le_mul_of_nonneg_left hchi
        (by positivity : 0 ≤ prm.mS + prm.mI + prm.mR + prm.mv * prm.V)
      have h2 := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm psi ⟨s, hs⟩)
        (phiPsiCouplingBound_nonneg prm)
      linarith) t.2

/-- A priori `O(T)` sup-norm estimate on `psiStep`. -/
theorem norm_psiStep_le {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (phi : C(Icc 0 prm.T, StateDist)) (t : Icc 0 prm.T) :
    ‖psiStep prm θ p u phi t‖ ≤
      prm.T * psiPhiCouplingBound prm * ‖phi‖ * Real.exp (prm.T * psiLipBound prm) := by
  have hC0 : 0 ≤ psiPhiCouplingBound prm * ‖phi‖ :=
    mul_nonneg (psiPhiCouplingBound_nonneg prm) (norm_nonneg _)
  have hb := norm_psiStep_sub_le_of_eq hIn phi (f₂ := fun _ _ => 0) (q₂ := fun _ => 0)
    continuousOn_const integrableOn_zero rfl (fun _ _ => by simp) hC0 (fun s hs => by
      rw [sub_zero]; refine (norm_clampedPsiDrift_zero_le prm θ p u _ s).trans ?_
      rw [IccExtend_of_mem prm.hT.le _ hs]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm phi ⟨s, hs⟩)
        (psiPhiCouplingBound_nonneg prm)) t.2
  simpa only [sub_zero, mul_assoc] using hb.trans_eq (by ring)

/-- Unconditional existence of a strictly positive horizon threshold ensuring
`IsShortAdjointHorizon`. -/
theorem exists_isShortAdjointHorizon (prm : ModelParams) :
    ∃ T₀ > 0, ∀ {T : ℝ} (hT : 0 < T), T < T₀ →
      IsShortAdjointHorizon { prm with T := T, hT := hT } := by
  let U1 := prm.cI * 1; let Kpsi := prm.beta * U1 + (prm.beta ^ 2 / 2) * U1 ^ 2
  let L1 := 4 * prm.beta + 3 * prm.beta ^ 2 * U1 + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta
  let L2 := 2 * prm.beta + prm.beta ^ 2 * U1 + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta
  let C : ℝ := Kpsi * (2 * prm.beta ^ 2) * Real.exp (L1 + L2) + 1
  have hC : 0 < C := by
    have h1 := prm.hbeta.le; have h2 := prm.hcI.le; have h3 := prm.hV.le
    have h4 := prm.hgamma.le; have h5 := prm.heta; positivity
  refine ⟨min 1 (1 / (2 * C)), lt_min zero_lt_one (one_div_pos.mpr (by positivity)), ?_⟩
  intro T hT hT_lt
  have hT1 : T ≤ 1 := (lt_min_iff.mp hT_lt).1.le
  have hTC : T * C ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp (lt_min_iff.mp hT_lt).2; linarith
  let prm' : ModelParams := { prm with T := T, hT := hT }
  have hU : barU prm' ≤ U1 := mul_le_mul_of_nonneg_left hT1 prm.hcI.le
  have hK : phiPsiCouplingBound prm' ≤ Kpsi := by
    rw [phiPsiCouplingBound_def]; have hU0 := (barU_pos prm').le; have h1 := prm.hbeta.le
    have hsq : barU prm' ^ 2 ≤ U1 ^ 2 := pow_le_pow_left₀ hU0 hU 2; dsimp only [prm', Kpsi]
    nlinarith [mul_le_mul_of_nonneg_left hU h1,
      mul_le_mul_of_nonneg_left hsq (div_nonneg (sq_nonneg prm.beta) zero_le_two)]
  have hL : phiLipBound prm' + psiLipBound prm' ≤ L1 + L2 := by
    rw [phiLipBound_def, psiLipBound_def]; have h1 := sq_nonneg prm.beta; nlinarith
  have hexp : Real.exp (T * (phiLipBound prm' + psiLipBound prm')) ≤ Real.exp (L1 + L2) := by
    rw [Real.exp_le_exp]; exact (mul_le_mul_of_nonneg_right hT1
      (add_nonneg (phiLipBound_nonneg prm') (psiLipBound_nonneg prm'))).trans
      (by rw [one_mul]; exact hL)
  have hT2 : T ^ 2 ≤ T := by nlinarith
  have hK0 : 0 ≤ Kpsi := by
    have h1 := prm.hbeta.le; have h2 := prm.hcI.le; dsimp only [Kpsi, U1]; positivity
  rw [isShortAdjointHorizon_iff, adjointContractionFactor_def]
  calc T ^ 2 * phiPsiCouplingBound prm' * (2 * prm.beta ^ 2) *
        Real.exp (T * (phiLipBound prm' + psiLipBound prm'))
    _ ≤ T * Kpsi * (2 * prm.beta ^ 2) * Real.exp (L1 + L2) := by
        have h1 := mul_le_mul hT2 hK (phiPsiCouplingBound_nonneg prm') hT.le
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (sq_nonneg prm.beta))
        exact mul_le_mul h2 hexp (Real.exp_pos _).le (by positivity)
    _ ≤ T * C := by dsimp only [C]; nlinarith [hT.le]
    _ ≤ 1 / 2 := hTC

/-- Existence and uniqueness of the coupled adjoint fixed-point `ψ`-map. -/
theorem existsUnique_smfePsiMap {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm)
    (chi : ℝ) : ∃! psi : C(Icc 0 prm.T, StateDist),
      psi ∈ (univ : Set (C(Icc 0 prm.T, StateDist))) ∧
        psiStep prm θ p u (phiStep prm θ p u chi psi) = psi := by
  rw [isShortAdjointHorizon_iff] at hShort
  exact Dynamics.existsUnique_fixedPoint_fbsm isClosed_univ univ_nonempty (mapsTo_univ _ _)
    (fun ψ₁ _ ψ₂ _ => dist_psiStep_phiStep_le hIn chi ψ₁ ψ₂)
    (adjointContractionFactor_nonneg prm) (by linarith)

/-- Unique continuous fixed-point `ψ`-map on `Icc 0 T` solving `h_3` (`ψ` component). -/
noncomputable def smfePsiMap (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) : C(Icc 0 prm.T, StateDist) := by
  classical
  exact if h : IsAdjointInput prm θ p u ∧ IsShortAdjointHorizon prm then
    Classical.choose (existsUnique_smfePsiMap h.1 h.2 chi) else 0

/-- Unique continuous `φ`-map on `Icc 0 T` solving `h_3` (`φ` component). -/
noncomputable def smfePhiMap (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) : C(Icc 0 prm.T, StateDist) := phiStep prm θ p u chi (smfePsiMap prm θ p u chi)

/-- Global `ℝ → StateDist` extension of `smfePhiMap` (`φ` component of `h_3`). -/
noncomputable def smfePhi (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) : ℝ → StateDist := IccExtend prm.hT.le (smfePhiMap prm θ p u chi)

/-- Global `ℝ → StateDist` extension of `smfePsiMap` (`ψ` component of `h_3`). -/
noncomputable def smfePsi (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) : ℝ → StateDist := IccExtend prm.hT.le (smfePsiMap prm θ p u chi)

/-- Definitional expansion of `smfePhi`. -/
theorem smfePhi_def (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist) (chi : ℝ) :
    smfePhi prm θ p u chi = IccExtend prm.hT.le (smfePhiMap prm θ p u chi) := rfl

/-- Definitional expansion of `smfePsi`. -/
theorem smfePsi_def (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist) (chi : ℝ) :
    smfePsi prm θ p u chi = IccExtend prm.hT.le (smfePsiMap prm θ p u chi) := rfl

/-- Definitional equation `smfePhiMap = phiStep ... (smfePsiMap ...)`. -/
theorem smfePhiMap_eq_phiStep (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) : smfePhiMap prm θ p u chi = phiStep prm θ p u chi (smfePsiMap prm θ p u chi) := rfl

/-- Fixed-point characterization `smfePsiMap = psiStep ... (smfePhiMap ...)`. -/
theorem smfePsiMap_eq_psiStep {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm) (chi : ℝ) :
    smfePsiMap prm θ p u chi = psiStep prm θ p u (smfePhiMap prm θ p u chi) := by
  classical
  rw [smfePhiMap_eq_phiStep, smfePsiMap, dite_eq_left ⟨hIn, hShort⟩]
  exact ((Classical.choose_spec (existsUnique_smfePsiMap hIn hShort chi)).1.2).symm

/-- Terminal boundary condition `smfePhi ... T = 0`. -/
theorem smfePhi_terminal {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (chi : ℝ) : smfePhi prm θ p u chi prm.T = 0 := by
  rw [smfePhi_def, IccExtend_of_mem prm.hT.le _ (right_mem_Icc.mpr prm.hT.le),
    smfePhiMap_eq_phiStep]; exact phiStep_terminal hIn chi _

/-- Initial boundary condition `smfePsi ... 0 = 0`. -/
theorem smfePsi_initial {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm) (chi : ℝ) :
    smfePsi prm θ p u chi 0 = 0 := by
  rw [smfePsi_def, IccExtend_of_mem prm.hT.le _ (left_mem_Icc.mpr prm.hT.le),
    smfePsiMap_eq_psiStep hIn hShort chi]; exact psiStep_initial hIn _

/-- Continuity of `smfePhi` on `[0, T]`. -/
theorem continuousOn_smfePhi (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) : ContinuousOn (smfePhi prm θ p u chi) (Icc 0 prm.T) :=
  ((smfePhiMap prm θ p u chi).continuous.Icc_extend' (h := prm.hT.le)).continuousOn

/-- Continuity of `smfePsi` on `[0, T]`. -/
theorem continuousOn_smfePsi (prm : ModelParams) (θ : PrincipalPolicy) (p u : ℝ → StateDist)
    (chi : ℝ) : ContinuousOn (smfePsi prm θ p u chi) (Icc 0 prm.T) :=
  ((smfePsiMap prm θ p u chi).continuous.Icc_extend' (h := prm.hT.le)).continuousOn

/-- Clamped integral equation solved by `smfePhi` on `[0, T]`. -/
theorem smfePhi_eq_sub_intervalIntegral {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (chi : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    smfePhi prm θ p u chi t = 0 - ∫ s in t..prm.T,
      clampedPhiDrift prm θ p u (smfePsi prm θ p u chi) chi s (smfePhi prm θ p u chi s) :=
  phiStep_eq_sub_intervalIntegral hIn chi (smfePsiMap prm θ p u chi) ht

/-- Clamped integral equation solved by `smfePsi` on `[0, T]`. -/
theorem smfePsi_eq_add_intervalIntegral {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm)
    (chi : ℝ) {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    smfePsi prm θ p u chi t = 0 + ∫ s in (0 : ℝ)..t,
      clampedPsiDrift prm θ p u (smfePhi prm θ p u chi) s (smfePsi prm θ p u chi s) := by
  have heq : smfePsi prm θ p u chi =
      IccExtend prm.hT.le (psiStep prm θ p u (smfePhiMap prm θ p u chi)) := by
    rw [smfePsi_def, smfePsiMap_eq_psiStep hIn hShort chi]
  rw [heq]; exact psiStep_eq_add_intervalIntegral hIn (smfePhiMap prm θ p u chi) ht

private lemma smfePhi_ac_ae {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (chi : ℝ) :
    AbsolutelyContinuousOnInterval (smfePhi prm θ p u chi) 0 prm.T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt (smfePhi prm θ p u chi)
        (clampedPhiDrift prm θ p u (smfePsi prm θ p u chi) chi t (smfePhi prm θ p u chi t)) t := by
  have hf := isCaratheodoryLipschitzOn_clampedPhiDrift hIn (smfePsiMap prm θ p u chi) chi
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    prm.hT.le (hf.integrableOn_comp (continuousOn_smfePhi prm θ p u chi))).mpr fun t ht => ?_
  rw [smfePhi_terminal hIn chi]; exact smfePhi_eq_sub_intervalIntegral hIn chi ht

private lemma smfePsi_ac_ae {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm) (chi : ℝ) :
    AbsolutelyContinuousOnInterval (smfePsi prm θ p u chi) 0 prm.T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt (smfePsi prm θ p u chi)
        (clampedPsiDrift prm θ p u (smfePhi prm θ p u chi) t (smfePsi prm θ p u chi t)) t := by
  have hf := isCaratheodoryLipschitzOn_clampedPsiDrift hIn (smfePhiMap prm θ p u chi)
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    prm.hT.le (hf.integrableOn_comp (continuousOn_smfePsi prm θ p u chi))).mpr fun t ht => ?_
  rw [smfePsi_initial hIn hShort chi]; exact smfePsi_eq_add_intervalIntegral hIn hShort chi ht

/-- Absolute continuity of `smfePhi` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_smfePhi {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (chi : ℝ) :
    AbsolutelyContinuousOnInterval (smfePhi prm θ p u chi) 0 prm.T := (smfePhi_ac_ae hIn chi).1

/-- Absolute continuity of `smfePsi` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_smfePsi {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm)
    (chi : ℝ) : AbsolutelyContinuousOnInterval (smfePsi prm θ p u chi) 0 prm.T :=
  (smfePsi_ac_ae hIn hShort chi).1

/-- Almost-everywhere `HasDerivAt` equation for `smfePhi` with clamped drift. -/
theorem ae_hasDerivAt_smfePhi {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (chi : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt (smfePhi prm θ p u chi)
      (clampedPhiDrift prm θ p u (smfePsi prm θ p u chi) chi t (smfePhi prm θ p u chi t)) t :=
  (smfePhi_ac_ae hIn chi).2

/-- Almost-everywhere `HasDerivAt` equation for `smfePsi` with clamped drift. -/
theorem ae_hasDerivAt_smfePsi {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm) (chi : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt (smfePsi prm θ p u chi)
      (clampedPsiDrift prm θ p u (smfePhi prm θ p u chi) t (smfePsi prm θ p u chi t)) t :=
  (smfePsi_ac_ae hIn hShort chi).2

/-- Unclamped backward integral equation solved by `smfePhi` for admissible `(θ, p, u)`. -/
theorem smfePhi_eq_sub_intervalIntegral_of_admissible {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (hθ : IsAdmissiblePolicy prm θ)
    (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet)
    (hu : ∀ s ∈ Icc 0 prm.T, ∀ e : HealthState, u s e ∈ Icc 0 (barU prm))
    (chi : ℝ) {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    smfePhi prm θ p u chi t = 0 - ∫ s in t..prm.T,
      phiAdjointDrift prm (p s) (u s) (smfePhi prm θ p u chi s) (smfePsi prm θ p u chi s) chi
        (θ.lS s) (θ.lI s) (θ.lR s) (θ.v s) := by
  rw [smfePhi_eq_sub_intervalIntegral hIn chi ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hsb : s ∈ Icc 0 prm.T := by rw [uIcc_of_le ht.2] at hs; exact ⟨ht.1.trans hs.1, hs.2⟩
  exact clampedPhiDrift_eq_phiAdjointDrift hsb hθ (hp s hsb) (hu s hsb)

/-- Unclamped forward integral equation solved by `smfePsi` for admissible `(θ, p, u)`. -/
theorem smfePsi_eq_add_intervalIntegral_of_admissible {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm)
    (hθ : IsAdmissiblePolicy prm θ) (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet)
    (hu : ∀ s ∈ Icc 0 prm.T, ∀ e : HealthState, u s e ∈ Icc 0 (barU prm))
    (chi : ℝ) {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    smfePsi prm θ p u chi t = 0 + ∫ s in (0 : ℝ)..t,
      psiAdjointDrift prm (p s) (u s) (smfePhi prm θ p u chi s) (smfePsi prm θ p u chi s)
        (θ.lS s) (θ.lI s) (θ.v s) := by
  rw [smfePsi_eq_add_intervalIntegral hIn hShort chi ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hsb : s ∈ Icc 0 prm.T := by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
  exact clampedPsiDrift_eq_psiAdjointDrift hsb hθ (hp s hsb) (hu s hsb)

/-- Almost-everywhere unclamped `HasDerivAt` equation for `smfePhi` under admissible `(θ, p, u)`. -/
theorem ae_hasDerivAt_smfePhi_of_admissible {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (hθ : IsAdmissiblePolicy prm θ)
    (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet)
    (hu : ∀ s ∈ Icc 0 prm.T, ∀ e : HealthState, u s e ∈ Icc 0 (barU prm)) (chi : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt (smfePhi prm θ p u chi)
      (phiAdjointDrift prm (p t) (u t) (smfePhi prm θ p u chi t) (smfePsi prm θ p u chi t) chi
        (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t)) t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_hasDerivAt_smfePhi hIn chi] with t ht hd
  rwa [← clampedPhiDrift_eq_phiAdjointDrift ht hθ (hp t ht) (hu t ht)]

/-- Almost-everywhere unclamped `HasDerivAt` equation for `smfePsi` under admissible `(θ, p, u)`. -/
theorem ae_hasDerivAt_smfePsi_of_admissible {prm : ModelParams} {θ : PrincipalPolicy}
    {p u : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm)
    (hθ : IsAdmissiblePolicy prm θ) (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet)
    (hu : ∀ s ∈ Icc 0 prm.T, ∀ e : HealthState, u s e ∈ Icc 0 (barU prm)) (chi : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T), HasDerivAt (smfePsi prm θ p u chi)
      (psiAdjointDrift prm (p t) (u t) (smfePhi prm θ p u chi t) (smfePsi prm θ p u chi t)
        (θ.lS t) (θ.lI t) (θ.v t)) t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_hasDerivAt_smfePsi hIn hShort chi] with t ht hd
  rwa [← clampedPsiDrift_eq_psiAdjointDrift ht hθ (hp t ht) (hu t ht)]

/-- Uniqueness of continuous coupled integral solutions `(φ, ψ)` on `[0, T]`. -/
theorem eqOn_smfePhi_smfePsi_of_integral {prm : ModelParams} {θ : PrincipalPolicy}
    {p u phi psi : ℝ → StateDist} (hIn : IsAdjointInput prm θ p u)
    (hShort : IsShortAdjointHorizon prm) (chi : ℝ)
    (hphi_cont : ContinuousOn phi (Icc 0 prm.T)) (hpsi_cont : ContinuousOn psi (Icc 0 prm.T))
    (hphi_eq : ∀ t ∈ Icc 0 prm.T, phi t = 0 - ∫ s in t..prm.T,
      clampedPhiDrift prm θ p u psi chi s (phi s))
    (hpsi_eq : ∀ t ∈ Icc 0 prm.T, psi t = 0 + ∫ s in (0 : ℝ)..t,
      clampedPsiDrift prm θ p u phi s (psi s)) :
    EqOn phi (smfePhi prm θ p u chi) (Icc 0 prm.T) ∧
      EqOn psi (smfePsi prm θ p u chi) (Icc 0 prm.T) := by
  let phiM : C(Icc 0 prm.T, StateDist) := ⟨(Icc 0 prm.T).domRestrict phi, hphi_cont.domRestrict⟩
  let psiM : C(Icc 0 prm.T, StateDist) := ⟨(Icc 0 prm.T).domRestrict psi, hpsi_cont.domRestrict⟩
  have hphi_sub : phiM = phiStep prm θ p u chi psiM := by
    have heq := (isCaratheodoryLipschitzOn_clampedPhiDrift hIn psiM
      chi).eqOn_backwardSol_of_eq_sub_intervalIntegral hphi_cont fun t ht => by
        rw [hphi_eq t ht]; congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hsb : s ∈ Icc 0 prm.T := by rw [uIcc_of_le ht.2] at hs; exact ⟨ht.1.trans hs.1, hs.2⟩
        simp only [clampedPhiDrift_apply, IccExtend_of_mem prm.hT.le _ hsb]; rfl
    ext ⟨t, ht⟩ e
    have h1 := congrArg (fun v : StateDist => v e) (heq ht)
    have h2 := congrArg (fun v : StateDist => v e) (phiStep_eqOn hIn chi psiM ht)
    rw [IccExtend_of_mem prm.hT.le _ ht] at h2; exact h1.trans h2.symm
  have hpsi_sub : psiM = psiStep prm θ p u phiM := by
    have heq := (isCaratheodoryLipschitzOn_clampedPsiDrift hIn
      phiM).eqOn_forwardSol_of_eq_add_intervalIntegral hpsi_cont fun t ht => by
        rw [hpsi_eq t ht]; congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hsb : s ∈ Icc 0 prm.T := by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
        simp only [clampedPsiDrift_apply, IccExtend_of_mem prm.hT.le _ hsb]; rfl
    ext ⟨t, ht⟩ e
    have h1 := congrArg (fun v : StateDist => v e) (heq ht)
    have h2 := congrArg (fun v : StateDist => v e) (psiStep_eqOn hIn phiM ht)
    rw [IccExtend_of_mem prm.hT.le _ ht] at h2; exact h1.trans h2.symm
  have hfix : psiStep prm θ p u (phiStep prm θ p u chi psiM) = psiM := by
    rw [← hphi_sub, ← hpsi_sub]
  have huniq : psiM = smfePsiMap prm θ p u chi := by
    classical
    rw [smfePsiMap, dite_eq_left ⟨hIn, hShort⟩]
    exact (existsUnique_smfePsiMap hIn hShort chi).unique ⟨mem_univ _, hfix⟩
      (Classical.choose_spec (existsUnique_smfePsiMap hIn hShort chi)).1
  have hphi_u : phiM = smfePhiMap prm θ p u chi := by rw [hphi_sub, huniq, smfePhiMap_eq_phiStep]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · change phiM ⟨t, ht⟩ = _; rw [smfePhi_def, IccExtend_of_mem prm.hT.le _ ht, hphi_u]
  · change psiM ⟨t, ht⟩ = _; rw [smfePsi_def, IccExtend_of_mem prm.hT.le _ ht, huniq]

/-- Uniform `O(T^2)` a priori bound `ψ_bar` on `‖ψ‖`. -/
noncomputable def barPsi (prm : ModelParams) : ℝ := 2 * prm.T ^ 2 * phiForceBound prm *
  psiPhiCouplingBound prm * Real.exp (prm.T * (phiLipBound prm + psiLipBound prm))

/-- Definitional expansion of `barPsi`. -/
theorem barPsi_def (prm : ModelParams) : barPsi prm = 2 * prm.T ^ 2 * phiForceBound prm *
    psiPhiCouplingBound prm * Real.exp (prm.T * (phiLipBound prm + psiLipBound prm)) := rfl

/-- Nonnegativity of `barPsi`. -/
theorem barPsi_nonneg (prm : ModelParams) : 0 ≤ barPsi prm := by
  rw [barPsi_def]; have h1 := prm.hT.le; have h2 := (phiForceBound_pos prm).le
  have h3 := psiPhiCouplingBound_nonneg prm; positivity

/-- Uniform `O(T)` a priori bound `φ_bar` on `‖φ‖`. -/
noncomputable def barPhi (prm : ModelParams) : ℝ :=
  prm.T * (phiForceBound prm + phiPsiCouplingBound prm * barPsi prm) *
    Real.exp (prm.T * phiLipBound prm)

/-- Definitional expansion of `barPhi`. -/
theorem barPhi_def (prm : ModelParams) : barPhi prm = prm.T * (phiForceBound prm +
    phiPsiCouplingBound prm * barPsi prm) * Real.exp (prm.T * phiLipBound prm) := rfl

/-- Nonnegativity of `barPhi`. -/
theorem barPhi_nonneg (prm : ModelParams) : 0 ≤ barPhi prm := by
  rw [barPhi_def]; have h1 := prm.hT.le; have h2 := (phiForceBound_pos prm).le
  have h3 := phiPsiCouplingBound_nonneg prm; have h4 := barPsi_nonneg prm; positivity

/-- `O(T^2)` sup-norm bound on `smfePsi` when `|χ| ≤ barChi prm` and `IsShortAdjointHorizon`. -/
theorem norm_smfePsi_le {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm)
    {chi : ℝ} (hchi : |chi| ≤ barChi prm) {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    ‖smfePsi prm θ p u chi t‖ ≤ barPsi prm := by
  have h1 := prm.hT.le; have h2 := psiPhiCouplingBound_nonneg prm
  have h3 := (phiForceBound_pos prm).le; have h4 := phiPsiCouplingBound_nonneg prm
  have hpsi_n : ‖smfePsiMap prm θ p u chi‖ ≤ prm.T * psiPhiCouplingBound prm *
      Real.exp (prm.T * psiLipBound prm) * ‖smfePhiMap prm θ p u chi‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro s; rw [smfePsiMap_eq_psiStep hIn hShort chi]
    exact (norm_psiStep_le hIn _ s).trans_eq (by ring)
  have hphi_n : ‖smfePhiMap prm θ p u chi‖ ≤ prm.T * (phiForceBound prm +
      phiPsiCouplingBound prm * ‖smfePsiMap prm θ p u chi‖) *
        Real.exp (prm.T * phiLipBound prm) := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro s; rw [smfePhiMap_eq_phiStep]
    exact norm_phiStep_le hIn hchi _ s
  have hmul := hpsi_n.trans (mul_le_mul_of_nonneg_left hphi_n (by positivity))
  have hexp : Real.exp (prm.T * (phiLipBound prm + psiLipBound prm)) =
      Real.exp (prm.T * phiLipBound prm) * Real.exp (prm.T * psiLipBound prm) := by
    rw [show prm.T * (phiLipBound prm + psiLipBound prm) =
      prm.T * phiLipBound prm + prm.T * psiLipBound prm by ring, Real.exp_add]
  have hcomb : ‖smfePsiMap prm θ p u chi‖ ≤ prm.T ^ 2 * phiForceBound prm *
      psiPhiCouplingBound prm * Real.exp (prm.T * (phiLipBound prm + psiLipBound prm)) +
      adjointContractionFactor prm * ‖smfePsiMap prm θ p u chi‖ := by
    rw [adjointContractionFactor_def, hexp]; linarith
  have hle := mul_le_mul_of_nonneg_right ((isShortAdjointHorizon_iff prm).mp hShort)
    (norm_nonneg (smfePsiMap prm θ p u chi))
  have hmap : ‖smfePsiMap prm θ p u chi‖ ≤ barPsi prm := by rw [barPsi_def]; linarith
  rw [smfePsi_def, IccExtend_of_mem prm.hT.le _ ht]
  exact (ContinuousMap.norm_coe_le_norm (smfePsiMap prm θ p u chi) ⟨t, ht⟩).trans hmap

/-- `O(T)` sup-norm bound on `smfePhi` when `|χ| ≤ barChi prm` and `IsShortAdjointHorizon`. -/
theorem norm_smfePhi_le {prm : ModelParams} {θ : PrincipalPolicy} {p u : ℝ → StateDist}
    (hIn : IsAdjointInput prm θ p u) (hShort : IsShortAdjointHorizon prm)
    {chi : ℝ} (hchi : |chi| ≤ barChi prm) {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    ‖smfePhi prm θ p u chi t‖ ≤ barPhi prm := by
  have hpsi_n : ‖smfePsiMap prm θ p u chi‖ ≤ barPsi prm := by
    rw [ContinuousMap.norm_le _ (barPsi_nonneg prm)]; rintro ⟨s, hs⟩
    simpa only [smfePsi_def, IccExtend_of_mem prm.hT.le _ hs] using
      norm_smfePsi_le hIn hShort hchi hs
  rw [smfePhi_def, IccExtend_of_mem prm.hT.le _ ht, smfePhiMap_eq_phiStep, barPhi_def]
  refine (norm_phiStep_le hIn hchi _ ⟨t, ht⟩).trans ?_
  have h1 := prm.hT.le; have h2 := phiPsiCouplingBound_nonneg prm; gcongr

end AdjointSystem

end Papers.arxiv_2609_19641

