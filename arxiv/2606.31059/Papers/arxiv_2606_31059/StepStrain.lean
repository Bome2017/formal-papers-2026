module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxin Lu, Jiwei Jia, Young Ju Lee,
   "Beyond binary scission: a generalized three-species cascade breakage model for wormlike
   micellar solutions", arXiv:2606.31059 (v1), https://arxiv.org/abs/2606.31059v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2606_31059.SteadyShear

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transient Step-Strain Stress Relaxation and Lodge–Meissner Relation

This module formalizes Section 3.3 (`Transient step strain and stress relaxation`) of Rongxin Lu,
Jiwei Jia, and Young Ju Lee, *Beyond binary scission: a generalized three-species cascade breakage
model for wormlike micellar solutions* (`arXiv:2606.31059v1`, lines 455–457, Fig. 6).

## Main declarations

- `stepStrainDeformation`, `affineStepStrainA`, `affineStepStrainB`, `affineStepStrainC`:
  left Cauchy–Green deformation tensor `B_CG(γ_0)` and affine neo-Hookean initial conformation
  tensors at `t = 0^+` following an instantaneous step shear strain `γ_0`.
- `relaxationModulus`, `step_strain_initial_lodge_meissner`: nonlinear step-strain relaxation
  modulus `G(t, γ_0) = σ_{rθ}(t, γ_0) / γ_0`, neo-Hookean elastic limit
  `G(0^+, γ_0) = 1 + n_B^0 + n_C^0`, and initial Lodge–Meissner identity
  `N_1(0^+) = γ_0 σ_{rθ}(0^+)`.
- `IsQuiescentRelaxationSolution`, `lodge_meissner_relation`,
  `equilibrium_relaxation_solution_nonvacuous`: Gronwall uniqueness proof establishing that the
  tensorial Lodge–Meissner identity `N_1(t) = γ_0 σ_{rθ}(t)` (and `N_1(t) / σ_{rθ}(t) = γ_0` when
  `σ_{rθ}(t) ≠ 0`) holds identically for all `t ≥ 0` during quiescent nonlinear step-strain
  relaxation, together with an explicit non-vacuity witness.

## Source correspondence

- `PR-manuscript.tex` (Section 3.3, lines 455–457)
- `damping.png`, `lodge_meissner.png`
  (`\label{fig:damping_function}`, lines 435–450)
-/

namespace Papers.arxiv_2606_31059

open Matrix Set

public section

/-- Left Cauchy–Green / Finger deformation tensor `B_CG(γ_0) = F F^T` for an instantaneous step
shear strain `γ_0` in the `(r, θ)` plane (`PR-manuscript.tex`, Section 3.3, line 456). -/
def stepStrainDeformation (γ0 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, γ0, 0;
     γ0, 1 + γ0 ^ 2, 0;
     0, 0, 1]

lemma stepStrainDeformation_def (γ0 : ℝ) :
    stepStrainDeformation γ0 = !![1, γ0, 0; γ0, 1 + γ0 ^ 2, 0; 0, 0, 1] := by
  unfold stepStrainDeformation; rfl

@[simp]
lemma stepStrainDeformation_00 (γ0 : ℝ) : stepStrainDeformation γ0 0 0 = 1 := by
  unfold stepStrainDeformation; simp

@[simp]
lemma stepStrainDeformation_01 (γ0 : ℝ) : stepStrainDeformation γ0 0 1 = γ0 := by
  unfold stepStrainDeformation; simp

@[simp]
lemma stepStrainDeformation_10 (γ0 : ℝ) : stepStrainDeformation γ0 1 0 = γ0 := by
  unfold stepStrainDeformation; simp

@[simp]
lemma stepStrainDeformation_11 (γ0 : ℝ) : stepStrainDeformation γ0 1 1 = 1 + γ0 ^ 2 := by
  unfold stepStrainDeformation; simp

@[simp]
lemma stepStrainDeformation_22 (γ0 : ℝ) : stepStrainDeformation γ0 2 2 = 1 := by
  unfold stepStrainDeformation; simp

/-- Affine neo-Hookean initial conformation tensor `A(0^+) = B_CG(γ_0)` (`PR-manuscript.tex`,
line 456). -/
def affineStepStrainA (γ0 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  stepStrainDeformation γ0

/-- Affine neo-Hookean initial conformation tensor `B(0^+) = (n_B^0 / q) B_CG(γ_0)`
(`PR-manuscript.tex`, line 456). -/
noncomputable def affineStepStrainB (P : CascadeCoefficients) (γ0 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (P.eqDensityB / (P.q : ℝ)) • stepStrainDeformation γ0

/-- Affine neo-Hookean initial conformation tensor `C(0^+) = (n_C^0 / (p q)) B_CG(γ_0)`
(`PR-manuscript.tex`, line 456). -/
noncomputable def affineStepStrainC (P : CascadeCoefficients) (γ0 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ))) • stepStrainDeformation γ0

/-- Nonlinear step-strain relaxation modulus `G(t, γ_0) = σ_{rθ}(t, γ_0) / γ_0`
(`PR-manuscript.tex`, Section 3.3, line 456, Fig. 6a). -/
noncomputable def relaxationModulus (P : CascadeCoefficients) (γ0 : ℝ)
    (A B C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  P.micellarStress A B C 0 1 / γ0

lemma relaxationModulus_def (P : CascadeCoefficients) (γ0 : ℝ)
    (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    relaxationModulus P γ0 A B C = P.micellarStress A B C 0 1 / γ0 := by
  unfold relaxationModulus; rfl

/-- **Neo-Hookean elastic limit and initial Lodge–Meissner identity at `t = 0^+`**
(`PR-manuscript.tex`, Section 3.3, line 456): immediately after an instantaneous affine step shear
strain `γ_0`, the shear stress is `σ_{rθ}(0^+) = (1 + n_B^0 + n_C^0) γ_0`, recovering the
strain-independent neo-Hookean initial relaxation modulus `G(0^+, γ_0) = 1 + n_B^0 + n_C^0` and
satisfying `N_1(0^+) = γ_0 σ_{rθ}(0^+)`. -/
theorem step_strain_initial_lodge_meissner (P : CascadeCoefficients) (γ0 : ℝ) :
    let A0 := affineStepStrainA γ0
    let B0 := affineStepStrainB P γ0
    let C0 := affineStepStrainC P γ0
    P.micellarStress A0 B0 C0 0 1 = (1 + P.eqDensityB + P.eqDensityC) * γ0 ∧
    (γ0 ≠ 0 → relaxationModulus P γ0 A0 B0 C0 = 1 + P.eqDensityB + P.eqDensityC) ∧
    firstNormalStressDiff P A0 B0 C0 = γ0 * P.micellarStress A0 B0 C0 0 1 := by
  have hq_ne : (P.q : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hq; omega : P.q ≠ 0)
  have hp_ne : (P.p : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hp; omega : P.p ≠ 0)
  dsimp only [affineStepStrainA, affineStepStrainB, affineStepStrainC]
  rw [relaxationModulus_def, firstNormalStressDiff_def]
  simp only [CascadeCoefficients.micellarStress_apply, Matrix.smul_apply, smul_eq_mul,
    stepStrainDeformation_00, stepStrainDeformation_01, stepStrainDeformation_11]
  have hstress :
      γ0 + (P.q : ℝ) * (P.eqDensityB / (P.q : ℝ) * γ0) +
        (P.p : ℝ) * (P.q : ℝ) * (P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) * γ0) =
      (1 + P.eqDensityB + P.eqDensityC) * γ0 := by
    field_simp
  refine ⟨hstress, fun hγ0 ↦ ?_, ?_⟩
  · rw [hstress, mul_div_cancel_right₀ _ hγ0]
  · field_simp; ring

/-- Quiescent nonlinear step-strain stress relaxation trajectory (`γ̇ = 0`, `∇v = 0`, `∇ = 0` for
`t ≥ 0`) governed by Eqs. (5a–c) starting from an affine neo-Hookean initial state at `t = 0`
(`PR-manuscript.tex`, Section 3.3, lines 455–457). -/
def IsQuiescentRelaxationSolution (P : CascadeCoefficients) (γ0 : ℝ)
    (nA nB nC : ℝ → ℝ) (A B C : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A 0 = affineStepStrainA γ0 ∧
  B 0 = affineStepStrainB P γ0 ∧
  C 0 = affineStepStrainC P γ0 ∧
  ContinuousOn nA (Ici 0) ∧ ContinuousOn nB (Ici 0) ∧ ContinuousOn nC (Ici 0) ∧
  (∀ i j, ContinuousOn (fun t ↦ A t i j) (Ici 0)) ∧
  (∀ i j, ContinuousOn (fun t ↦ B t i j) (Ici 0)) ∧
  (∀ i j, ContinuousOn (fun t ↦ C t i j) (Ici 0)) ∧
  ∀ t ∈ Ici (0 : ℝ),
    let c1 := P.scissionRateB 0 (nB t) (B t)
    let c4 := P.scissionRateA 0 (nA t) (A t)
    let kAB := P.c2Eq * nB t ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)
    let kBC := P.c3Eq * nC t ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
    (∀ i j, HasDerivWithinAt (fun s ↦ A s i j)
      (((1 / P.muA) • (kAB • B t - c4 • A t - A t +
        nA t • (1 : Matrix (Fin 3) (Fin 3) ℝ))) i j)
      (Ici t) t) ∧
    (∀ i j, HasDerivWithinAt (fun s ↦ B s i j)
      (((1 / P.muA) • ((-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB - (1 / P.epsB)) • B t +
        ((P.q : ℝ) * kBC) • C t + (P.α * c4) • A t +
        (nB t / ((P.q : ℝ) * P.epsB)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) i j)
      (Ici t) t) ∧
    (∀ i j, HasDerivWithinAt (fun s ↦ C s i j)
      (((1 / P.muA) • (((P.p : ℝ) * (P.q : ℝ) * c1) • B t -
        ((P.p : ℝ) * (P.q : ℝ) * kBC + (1 / P.epsC)) • C t +
        (P.β * c4) • A t +
        (nC t / ((P.p : ℝ) * (P.q : ℝ) * P.epsC)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) i j)
      (Ici t) t)

private def lodgeMeissnerInvariant (γ0 : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (M 1 1 - M 0 0) - γ0 * M 0 1

@[simp]
private lemma lodgeMeissnerInvariant_one (γ0 : ℝ) :
    lodgeMeissnerInvariant γ0 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  simp [lodgeMeissnerInvariant]

@[simp]
private lemma lodgeMeissnerInvariant_stepStrain (γ0 : ℝ) :
    lodgeMeissnerInvariant γ0 (stepStrainDeformation γ0) = 0 := by
  simp [lodgeMeissnerInvariant]
  ring

private lemma lodgeMeissnerInvariant_add (γ0 : ℝ) (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    lodgeMeissnerInvariant γ0 (M + N) =
      lodgeMeissnerInvariant γ0 M + lodgeMeissnerInvariant γ0 N := by
  simp [lodgeMeissnerInvariant]
  ring

private lemma lodgeMeissnerInvariant_sub (γ0 : ℝ) (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    lodgeMeissnerInvariant γ0 (M - N) =
      lodgeMeissnerInvariant γ0 M - lodgeMeissnerInvariant γ0 N := by
  simp [lodgeMeissnerInvariant]
  ring

private lemma lodgeMeissnerInvariant_smul (γ0 r : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    lodgeMeissnerInvariant γ0 (r • M) = r * lodgeMeissnerInvariant γ0 M := by
  simp [lodgeMeissnerInvariant]
  ring

private lemma hasDerivWithinAt_lodgeMeissnerInvariant (γ0 : ℝ)
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {M' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivWithinAt (fun s ↦ M s i j) (M' i j) (Ici t) t) :
    HasDerivWithinAt (fun s ↦ lodgeMeissnerInvariant γ0 (M s))
      (lodgeMeissnerInvariant γ0 M') (Ici t) t := by
  have h11 := hM 1 1
  have h00 := hM 0 0
  have h01 := hM 0 1
  exact (h11.fun_sub h00).fun_sub (h01.const_mul γ0)

private lemma continuousOn_lodgeMeissnerInvariant (γ0 : ℝ)
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {s : Set ℝ}
    (hM : ∀ i j, ContinuousOn (fun t ↦ M t i j) s) :
    ContinuousOn (fun t ↦ lodgeMeissnerInvariant γ0 (M t)) s := by
  exact ((hM 1 1).sub (hM 0 0)).sub (continuousOn_const.mul (hM 0 1))

/-- **Lodge–Meissner relation during nonlinear step-strain stress relaxation**
(`PR-manuscript.tex`, Section 3.3, lines 456–457, Fig. 6b): along every transient quiescent
relaxation trajectory initialized at the affine neo-Hookean step-strain state (`γ_0`), the
tensorial Lodge–Meissner identity `N_1(t) = γ_0 σ_{rθ}(t)` holds identically for all `t ≥ 0`
(so `N_1(t) / σ_{rθ}(t) = γ_0` whenever `σ_{rθ}(t) ≠ 0`). -/
theorem lodge_meissner_relation (P : CascadeCoefficients) {γ0 : ℝ}
    {nA nB nC : ℝ → ℝ} {A B C : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hsol : IsQuiescentRelaxationSolution P γ0 nA nB nC A B C)
    {t : ℝ} (ht : 0 ≤ t) :
    firstNormalStressDiff P (A t) (B t) (C t) = γ0 * P.micellarStress (A t) (B t) (C t) 0 1 ∧
    (P.micellarStress (A t) (B t) (C t) 0 1 ≠ 0 →
      firstNormalStressDiff P (A t) (B t) (C t) / P.micellarStress (A t) (B t) (C t) 0 1 = γ0) := by
  rcases hsol with ⟨hA0, hB0, hC0, _, hnB_c, hnC_c, hA_c, hB_c, hC_c, hode⟩
  have hIcc_sub : Icc (0 : ℝ) (t + 1) ⊆ Ici 0 := fun s hs ↦ hs.1
  let uA : ℝ → ℝ := fun s ↦ lodgeMeissnerInvariant γ0 (A s)
  let uB : ℝ → ℝ := fun s ↦ lodgeMeissnerInvariant γ0 (B s)
  let uC : ℝ → ℝ := fun s ↦ lodgeMeissnerInvariant γ0 (C s)
  let u : ℝ → Fin 3 → ℝ := fun s ↦ ![uA s, uB s, uC s]
  let c1 : ℝ := P.c1Eq
  let c4 : ℝ := P.c4Eq
  let kAB : ℝ → ℝ := fun s ↦ P.c2Eq * nB s ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)
  let kBC : ℝ → ℝ := fun s ↦ P.c3Eq * nC s ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)
  let u' : ℝ → Fin 3 → ℝ := fun s ↦
    ![(1 / P.muA) * (kAB s * uB s - (c4 + 1) * uA s),
      (1 / P.muA) * ((-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s +
        ((P.q : ℝ) * kBC s) * uC s + (P.α * c4) * uA s),
      (1 / P.muA) * (((P.p : ℝ) * (P.q : ℝ) * c1) * uB s -
        ((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s + (P.β * c4) * uA s)]
  have huA_c : ContinuousOn uA (Icc 0 (t + 1)) :=
    (continuousOn_lodgeMeissnerInvariant γ0 hA_c).mono hIcc_sub
  have huB_c : ContinuousOn uB (Icc 0 (t + 1)) :=
    (continuousOn_lodgeMeissnerInvariant γ0 hB_c).mono hIcc_sub
  have huC_c : ContinuousOn uC (Icc 0 (t + 1)) :=
    (continuousOn_lodgeMeissnerInvariant γ0 hC_c).mono hIcc_sub
  have hu_c : ContinuousOn u (Icc 0 (t + 1)) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i <;> assumption
  have hkAB_c : ContinuousOn kAB (Icc 0 (t + 1)) := by
    dsimp [kAB]
    exact ((continuousOn_const.mul ((hnB_c.mono hIcc_sub).pow _)).div continuousOn_const
      (fun _ _ ↦ by exact_mod_cast Nat.factorial_ne_zero (P.q - 1)))
  have hkBC_c : ContinuousOn kBC (Icc 0 (t + 1)) := by
    dsimp [kBC]
    exact ((continuousOn_const.mul ((hnC_c.mono hIcc_sub).pow _)).div continuousOn_const
      (fun _ _ ↦ by exact_mod_cast Nat.factorial_ne_zero (P.p - 1)))
  obtain ⟨MAB, hMAB⟩ := isCompact_Icc.exists_bound_of_continuousOn hkAB_c
  obtain ⟨MBC, hMBC⟩ := isCompact_Icc.exists_bound_of_continuousOn hkBC_c
  let BAB := max MAB 0
  let BBC := max MBC 0
  let K : ℝ := (1 / P.muA) *
    ((BAB + c4 + 1) +
    ((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB + (P.q : ℝ) * BBC + P.α * c4) +
    ((P.p : ℝ) * (P.q : ℝ) * c1 + (P.p : ℝ) * (P.q : ℝ) * BBC + 1 / P.epsC + P.β * c4))
  have hK_nonneg : 0 ≤ K := by
    have := P.muA_pos; have := P.epsB_pos; have := P.epsC_pos
    have := P.hc1_pos; have := P.hc4_pos; have := P.hα; have := P.hβ
    have : 0 ≤ BAB := le_max_right _ _
    have : 0 ≤ BBC := le_max_right _ _
    dsimp [K, c1, c4]; positivity
  have hu_deriv : ∀ s ∈ Ico (0 : ℝ) (t + 1), HasDerivWithinAt u (u' s) (Ici s) s := by
    intro s hs
    rcases hode s hs.1 with ⟨hdA, hdB, hdC⟩
    have hdA' := hasDerivWithinAt_lodgeMeissnerInvariant γ0 hdA
    have hdB' := hasDerivWithinAt_lodgeMeissnerInvariant γ0 hdB
    have hdC' := hasDerivWithinAt_lodgeMeissnerInvariant γ0 hdC
    simp only [CascadeCoefficients.scissionRateA_zero, CascadeCoefficients.scissionRateB_zero,
      lodgeMeissnerInvariant_add, lodgeMeissnerInvariant_sub, lodgeMeissnerInvariant_smul,
      lodgeMeissnerInvariant_one, mul_zero, add_zero] at hdA' hdB' hdC'
    have hEqA :
        (1 / P.muA) * (kAB s * uB s - c4 * uA s - uA s) =
          (1 / P.muA) * (kAB s * uB s - (c4 + 1) * uA s) := by ring
    rw [hEqA] at hdA'
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hdA'
    · exact hdB'
    · exact hdC'
  have hu0 : u 0 = 0 := by
    ext i
    fin_cases i
    · simp [u, uA, hA0, affineStepStrainA]
    · simp [u, uB, hB0, affineStepStrainB, lodgeMeissnerInvariant_smul]
    · simp [u, uC, hC0, affineStepStrainC, lodgeMeissnerInvariant_smul]
  have hbound : ∀ s ∈ Ico (0 : ℝ) (t + 1), ‖u' s‖ ≤ K * ‖u s‖ := by
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) (t + 1) := Ico_subset_Icc_self hs
    have hkAB_le : |kAB s| ≤ BAB :=
      le_trans (by simpa [Real.norm_eq_abs] using hMAB s hs_icc) (le_max_left _ _)
    have hkBC_le : |kBC s| ≤ BBC :=
      le_trans (by simpa [Real.norm_eq_abs] using hMBC s hs_icc) (le_max_left _ _)
    have huA_le : |uA s| ≤ ‖u s‖ := by
      simpa [u, Real.norm_eq_abs] using norm_le_pi_norm (u s) 0
    have huB_le : |uB s| ≤ ‖u s‖ := by
      simpa [u, Real.norm_eq_abs] using norm_le_pi_norm (u s) 1
    have huC_le : |uC s| ≤ ‖u s‖ := by
      simpa [u, Real.norm_eq_abs] using norm_le_pi_norm (u s) 2
    have hBAB_nn : 0 ≤ BAB := le_max_right _ _
    have hBBC_nn : 0 ≤ BBC := le_max_right _ _
    have hq_nn : (0 : ℝ) ≤ (P.q : ℝ) := Nat.cast_nonneg _
    have hp_nn : (0 : ℝ) ≤ (P.p : ℝ) := Nat.cast_nonneg _
    have hc1_nn : 0 ≤ c1 := le_of_lt P.hc1_pos
    have hc4_nn : 0 ≤ c4 := le_of_lt P.hc4_pos
    have hepsB_pos := P.epsB_pos
    have hepsC_pos := P.epsC_pos
    have hα_nn := le_of_lt P.hα
    have hβ_nn := le_of_lt P.hβ
    have hmuA_inv_nn : 0 ≤ 1 / P.muA := one_div_nonneg.mpr (le_of_lt P.muA_pos)
    have hu_nn : 0 ≤ ‖u s‖ := norm_nonneg _
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK_nonneg hu_nn)]
    intro i
    fin_cases i
    · change |1 / P.muA * (kAB s * uB s - (c4 + 1) * uA s)| ≤ K * ‖u s‖
      rw [abs_mul, abs_of_nonneg hmuA_inv_nn]
      have hterm : |kAB s * uB s - (c4 + 1) * uA s| ≤ (BAB + c4 + 1) * ‖u s‖ := by
        calc |kAB s * uB s - (c4 + 1) * uA s|
            ≤ |kAB s * uB s| + |(c4 + 1) * uA s| := abs_sub _ _
          _ = |kAB s| * |uB s| + (c4 + 1) * |uA s| := by
              simp [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c4 + 1)]
          _ ≤ BAB * ‖u s‖ + (c4 + 1) * ‖u s‖ := by gcongr
          _ = (BAB + c4 + 1) * ‖u s‖ := by ring
      have hrest : 0 ≤ ((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB + (P.q : ℝ) * BBC +
          P.α * c4 + ((P.p : ℝ) * (P.q : ℝ) * c1 + (P.p : ℝ) * (P.q : ℝ) * BBC +
          1 / P.epsC + P.β * c4)) * ‖u s‖ := by positivity
      calc 1 / P.muA * |kAB s * uB s - (c4 + 1) * uA s|
          ≤ 1 / P.muA * ((BAB + c4 + 1) * ‖u s‖) :=
            mul_le_mul_of_nonneg_left hterm hmuA_inv_nn
        _ ≤ K * ‖u s‖ := by
            dsimp [K]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith) hmuA_inv_nn
    · change |1 / P.muA * ((-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s +
        ((P.q : ℝ) * kBC s) * uC s + (P.α * c4) * uA s)| ≤ K * ‖u s‖
      rw [abs_mul, abs_of_nonneg hmuA_inv_nn]
      have h1 : |-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB| ≤
          (P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB := by
        calc |-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB|
            ≤ |-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s| + |1 / P.epsB| := abs_sub _ _
          _ ≤ |-(P.q : ℝ) * c1| + |(P.q : ℝ) * kAB s| + |1 / P.epsB| := by
              linarith [abs_sub (-(P.q : ℝ) * c1) ((P.q : ℝ) * kAB s)]
          _ = (P.q : ℝ) * c1 + (P.q : ℝ) * |kAB s| + 1 / P.epsB := by
              simp [abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg hc1_nn, abs_of_pos hepsB_pos]
          _ ≤ (P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB := by gcongr
      have h2 : |(P.q : ℝ) * kBC s| ≤ (P.q : ℝ) * BBC := by
        rw [abs_mul, abs_of_nonneg hq_nn]; gcongr
      have h3 : |P.α * c4| ≤ P.α * c4 := by
        rw [abs_of_nonneg (mul_nonneg hα_nn hc4_nn)]
      have hterm :
          |(-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s +
            ((P.q : ℝ) * kBC s) * uC s + (P.α * c4) * uA s| ≤
          ((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB +
            (P.q : ℝ) * BBC + P.α * c4) * ‖u s‖ := by
        calc |(-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s +
              ((P.q : ℝ) * kBC s) * uC s + (P.α * c4) * uA s|
            ≤ |(-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s +
                ((P.q : ℝ) * kBC s) * uC s| + |(P.α * c4) * uA s| := abs_add_le _ _
          _ ≤ |(-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s| +
                |((P.q : ℝ) * kBC s) * uC s| + |(P.α * c4) * uA s| := by
              linarith [abs_add_le ((-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s)
                (((P.q : ℝ) * kBC s) * uC s)]
          _ ≤ ((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB) * ‖u s‖ +
                ((P.q : ℝ) * BBC) * ‖u s‖ + (P.α * c4) * ‖u s‖ := by
              have hb1 : |(-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s| ≤
                  ((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB) * ‖u s‖ := by
                rw [abs_mul]; exact mul_le_mul h1 huB_le (abs_nonneg _) (by positivity)
              have hb2 : |((P.q : ℝ) * kBC s) * uC s| ≤ ((P.q : ℝ) * BBC) * ‖u s‖ := by
                rw [abs_mul]; exact mul_le_mul h2 huC_le (abs_nonneg _) (by positivity)
              have hb3 : |(P.α * c4) * uA s| ≤ (P.α * c4) * ‖u s‖ := by
                rw [abs_mul]; exact mul_le_mul h3 huA_le (abs_nonneg _) (by positivity)
              linarith
          _ = ((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB +
                (P.q : ℝ) * BBC + P.α * c4) * ‖u s‖ := by ring
      have hrest : 0 ≤ ((BAB + c4 + 1) + ((P.p : ℝ) * (P.q : ℝ) * c1 +
          (P.p : ℝ) * (P.q : ℝ) * BBC + 1 / P.epsC + P.β * c4)) * ‖u s‖ := by positivity
      calc 1 / P.muA * |(-(P.q : ℝ) * c1 - (P.q : ℝ) * kAB s - 1 / P.epsB) * uB s +
            ((P.q : ℝ) * kBC s) * uC s + (P.α * c4) * uA s|
          ≤ 1 / P.muA * (((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB +
              (P.q : ℝ) * BBC + P.α * c4) * ‖u s‖) :=
            mul_le_mul_of_nonneg_left hterm hmuA_inv_nn
        _ ≤ K * ‖u s‖ := by
            dsimp [K]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith) hmuA_inv_nn
    · change |1 / P.muA * (((P.p : ℝ) * (P.q : ℝ) * c1) * uB s -
        ((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s + (P.β * c4) * uA s)| ≤ K * ‖u s‖
      rw [abs_mul, abs_of_nonneg hmuA_inv_nn]
      have h1 : |(P.p : ℝ) * (P.q : ℝ) * c1| ≤ (P.p : ℝ) * (P.q : ℝ) * c1 := by
        rw [abs_of_nonneg (by positivity)]
      have h2 : |(P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC| ≤
          (P.p : ℝ) * (P.q : ℝ) * BBC + 1 / P.epsC := by
        calc |(P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC|
            ≤ |(P.p : ℝ) * (P.q : ℝ) * kBC s| + |1 / P.epsC| := abs_add_le _ _
          _ = (P.p : ℝ) * (P.q : ℝ) * |kBC s| + 1 / P.epsC := by
              simp [abs_mul, abs_of_nonneg hp_nn, abs_of_nonneg hq_nn, abs_of_pos hepsC_pos]
          _ ≤ (P.p : ℝ) * (P.q : ℝ) * BBC + 1 / P.epsC := by gcongr
      have h3 : |P.β * c4| ≤ P.β * c4 := by
        rw [abs_of_nonneg (mul_nonneg hβ_nn hc4_nn)]
      have hterm :
          |((P.p : ℝ) * (P.q : ℝ) * c1) * uB s -
            ((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s + (P.β * c4) * uA s| ≤
          ((P.p : ℝ) * (P.q : ℝ) * c1 + (P.p : ℝ) * (P.q : ℝ) * BBC +
            1 / P.epsC + P.β * c4) * ‖u s‖ := by
        calc |((P.p : ℝ) * (P.q : ℝ) * c1) * uB s -
              ((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s + (P.β * c4) * uA s|
            ≤ |((P.p : ℝ) * (P.q : ℝ) * c1) * uB s -
                ((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s| +
                |(P.β * c4) * uA s| := abs_add_le _ _
          _ ≤ |((P.p : ℝ) * (P.q : ℝ) * c1) * uB s| +
                |((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s| +
                |(P.β * c4) * uA s| := by
              linarith [abs_sub (((P.p : ℝ) * (P.q : ℝ) * c1) * uB s)
                (((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s)]
          _ ≤ ((P.p : ℝ) * (P.q : ℝ) * c1) * ‖u s‖ +
                ((P.p : ℝ) * (P.q : ℝ) * BBC + 1 / P.epsC) * ‖u s‖ +
                (P.β * c4) * ‖u s‖ := by
              have hb1 : |((P.p : ℝ) * (P.q : ℝ) * c1) * uB s| ≤
                  ((P.p : ℝ) * (P.q : ℝ) * c1) * ‖u s‖ := by
                rw [abs_mul]; exact mul_le_mul h1 huB_le (abs_nonneg _) (by positivity)
              have hb2 : |((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s| ≤
                  ((P.p : ℝ) * (P.q : ℝ) * BBC + 1 / P.epsC) * ‖u s‖ := by
                rw [abs_mul]; exact mul_le_mul h2 huC_le (abs_nonneg _) (by positivity)
              have hb3 : |(P.β * c4) * uA s| ≤ (P.β * c4) * ‖u s‖ := by
                rw [abs_mul]; exact mul_le_mul h3 huA_le (abs_nonneg _) (by positivity)
              linarith
          _ = ((P.p : ℝ) * (P.q : ℝ) * c1 + (P.p : ℝ) * (P.q : ℝ) * BBC +
                1 / P.epsC + P.β * c4) * ‖u s‖ := by ring
      calc 1 / P.muA * |((P.p : ℝ) * (P.q : ℝ) * c1) * uB s -
            ((P.p : ℝ) * (P.q : ℝ) * kBC s + 1 / P.epsC) * uC s + (P.β * c4) * uA s|
          ≤ 1 / P.muA * (((P.p : ℝ) * (P.q : ℝ) * c1 + (P.p : ℝ) * (P.q : ℝ) * BBC +
              1 / P.epsC + P.β * c4) * ‖u s‖) :=
            mul_le_mul_of_nonneg_left hterm hmuA_inv_nn
        _ ≤ K * ‖u s‖ := by
            dsimp [K]; rw [mul_assoc]
            have hK : ((P.p : ℝ) * ((P.q : ℝ) * c1) + (P.p : ℝ) * (P.q : ℝ) * BBC +
                1 / P.epsC + P.β * c4) * ‖u s‖ ≤
                ((BAB + c4 + 1) + ((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB +
                  (P.q : ℝ) * BBC + P.α * c4) +
                ((P.p : ℝ) * ((P.q : ℝ) * c1) + (P.p : ℝ) * ((P.q : ℝ) * BBC) +
                  1 / P.epsC + P.β * c4)) * ‖u s‖ := by
              refine mul_le_mul_of_nonneg_right ?_ hu_nn
              have h12 : 0 ≤ (BAB + c4 + 1) + ((P.q : ℝ) * c1 + (P.q : ℝ) * BAB + 1 / P.epsB +
                  (P.q : ℝ) * BBC + P.α * c4) := by positivity
              linarith [show (P.p : ℝ) * ((P.q : ℝ) * BBC) = (P.p : ℝ) * (P.q : ℝ) * BBC by ring]
            exact (mul_le_mul_of_nonneg_left hK hmuA_inv_nn).trans_eq (by ring)
  have hu_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hu_c hu_deriv hu0 hbound t ⟨ht, by linarith⟩
  have huA_t : uA t = 0 := by simpa [u] using congr_fun hu_zero 0
  have huB_t : uB t = 0 := by simpa [u] using congr_fun hu_zero 1
  have huC_t : uC t = 0 := by simpa [u] using congr_fun hu_zero 2
  have hrel : firstNormalStressDiff P (A t) (B t) (C t) =
      γ0 * P.micellarStress (A t) (B t) (C t) 0 1 := by
    have hsum : uA t + (P.q : ℝ) * uB t + (P.p : ℝ) * (P.q : ℝ) * uC t = 0 := by
      rw [huA_t, huB_t, huC_t]; ring
    rw [firstNormalStressDiff_def]
    simp only [CascadeCoefficients.micellarStress_apply]
    dsimp [uA, uB, uC, lodgeMeissnerInvariant] at hsum
    linarith
  exact ⟨hrel, fun hσ ↦ by rw [hrel, mul_div_cancel_right₀ _ hσ]⟩

/-- Non-vacuity witness for `IsQuiescentRelaxationSolution` at zero step strain (`γ_0 = 0`): the
stationary equilibrium trajectory solves the quiescent relaxation system for every
`P : CascadeCoefficients`. -/
theorem equilibrium_relaxation_solution_nonvacuous (P : CascadeCoefficients) :
    IsQuiescentRelaxationSolution P 0
      (fun _ ↦ 1) (fun _ ↦ P.eqDensityB) (fun _ ↦ P.eqDensityC)
      (fun _ ↦ eqTensorA) (fun _ ↦ P.eqTensorB) (fun _ ↦ P.eqTensorC) := by
  have heq := (CascadeCoefficients.quiescent_equilibrium_unique P 1 P.eqDensityB P.eqDensityC
    eqTensorA P.eqTensorB P.eqTensorC).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [CascadeCoefficients.IsQuiescentEquilibrium_def] at heq
  rcases heq with ⟨_, _, _, _, _, _, hA, hB, hC⟩
  have hq0 : P.q ≠ 0 := by have := P.hq; omega
  have hp0 : P.p ≠ 0 := by have := P.hp; omega
  have hq_ne : (P.q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hp_ne : (P.p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hepsB_ne : P.epsB ≠ 0 := ne_of_gt P.epsB_pos
  have hepsC_ne : P.epsC ≠ 0 := ne_of_gt P.hepsC_pos
  refine ⟨?_, ?_, ?_, continuousOn_const, continuousOn_const, continuousOn_const,
    fun _ _ ↦ continuousOn_const, fun _ _ ↦ continuousOn_const, fun _ _ ↦ continuousOn_const,
    fun t _ ↦ ?_⟩
  · dsimp only [affineStepStrainA]; rw [eqTensorA_def, stepStrainDeformation_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · dsimp only [affineStepStrainB]
    rw [CascadeCoefficients.eqTensorB_def, stepStrainDeformation_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · dsimp only [affineStepStrainC]
    rw [CascadeCoefficients.eqTensorC_def, stepStrainDeformation_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · dsimp only
    simp only [CascadeCoefficients.scissionRateA_zero, CascadeCoefficients.scissionRateB_zero]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hAij := congr_fun (congr_fun hA i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, one_mul] at hAij ⊢
      have hrhs :
          P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ) *
            P.eqTensorB i j - P.c4Eq * eqTensorA i j - eqTensorA i j +
            (if i = j then 1 else 0) = 0 := by linarith
      rw [hrhs, mul_zero]
      exact hasDerivWithinAt_const t (Ici t) (eqTensorA i j)
    · have hBij := congr_fun (congr_fun hB i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hBij ⊢
      have hrhs :
          (-(P.q : ℝ) * P.c1Eq -
            (P.q : ℝ) * (P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) -
            1 / P.epsB) * P.eqTensorB i j +
          (P.q : ℝ) * (P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) *
            P.eqTensorC i j +
          P.α * P.c4Eq * eqTensorA i j +
          P.eqDensityB / ((P.q : ℝ) * P.epsB) * (if i = j then 1 else 0) = 0 := by
        have hmul : P.epsB * ((-(P.q : ℝ) * P.c1Eq -
            (P.q : ℝ) * (P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) -
            1 / P.epsB) * P.eqTensorB i j +
          (P.q : ℝ) * (P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) *
            P.eqTensorC i j +
          P.α * P.c4Eq * eqTensorA i j +
          P.eqDensityB / ((P.q : ℝ) * P.epsB) * (if i = j then 1 else 0)) = 0 := by
          have hexp : P.epsB * ((-(P.q : ℝ) * P.c1Eq -
              (P.q : ℝ) * (P.c2Eq * P.eqDensityB ^ (P.q - 1) / (Nat.factorial (P.q - 1) : ℝ)) -
              1 / P.epsB) * P.eqTensorB i j +
            (P.q : ℝ) * (P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) *
              P.eqTensorC i j +
            P.α * P.c4Eq * eqTensorA i j +
            P.eqDensityB / ((P.q : ℝ) * P.epsB) * (if i = j then 1 else 0)) =
            (-(P.q : ℝ) * P.epsB * P.c1Eq * P.eqTensorB i j -
              (P.q : ℝ) * P.epsB * P.c2Eq * P.eqDensityB ^ (P.q - 1) /
                (Nat.factorial (P.q - 1) : ℝ) * P.eqTensorB i j +
              (P.q : ℝ) * P.epsB * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
                (Nat.factorial (P.p - 1) : ℝ) * P.eqTensorC i j +
              P.α * P.epsB * P.c4Eq * eqTensorA i j) -
            (P.eqTensorB i j - P.eqDensityB / (P.q : ℝ) * (if i = j then 1 else 0)) := by
            field_simp; ring
          rw [hexp]
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left hepsB_ne
      rw [hrhs, mul_zero]
      exact hasDerivWithinAt_const t (Ici t) (P.eqTensorB i j)
    · have hCij := congr_fun (congr_fun hC i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hCij ⊢
      have hrhs :
          (P.p : ℝ) * (P.q : ℝ) * P.c1Eq * P.eqTensorB i j -
          ((P.p : ℝ) * (P.q : ℝ) *
            (P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) +
            1 / P.epsC) * P.eqTensorC i j +
          P.β * P.c4Eq * eqTensorA i j +
          P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ) * P.epsC) * (if i = j then 1 else 0) = 0 := by
        have hmul : P.epsC * ((P.p : ℝ) * (P.q : ℝ) * P.c1Eq * P.eqTensorB i j -
          ((P.p : ℝ) * (P.q : ℝ) *
            (P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) +
            1 / P.epsC) * P.eqTensorC i j +
          P.β * P.c4Eq * eqTensorA i j +
          P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ) * P.epsC) * (if i = j then 1 else 0)) = 0 := by
          have hexp : P.epsC * ((P.p : ℝ) * (P.q : ℝ) * P.c1Eq * P.eqTensorB i j -
            ((P.p : ℝ) * (P.q : ℝ) *
              (P.c3Eq * P.eqDensityC ^ (P.p - 1) / (Nat.factorial (P.p - 1) : ℝ)) +
              1 / P.epsC) * P.eqTensorC i j +
            P.β * P.c4Eq * eqTensorA i j +
            P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ) * P.epsC) * (if i = j then 1 else 0)) =
            ((P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c1Eq * P.eqTensorB i j -
              (P.p : ℝ) * (P.q : ℝ) * P.epsC * P.c3Eq * P.eqDensityC ^ (P.p - 1) /
                (Nat.factorial (P.p - 1) : ℝ) * P.eqTensorC i j +
              P.β * P.epsC * P.c4Eq * eqTensorA i j) -
            (P.eqTensorC i j - P.eqDensityC / ((P.p : ℝ) * (P.q : ℝ)) *
              (if i = j then 1 else 0)) := by
            field_simp; ring
          rw [hexp]
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left hepsC_ne
      rw [hrhs, mul_zero]
      exact hasDerivWithinAt_const t (Ici t) (P.eqTensorC i j)

end

end Papers.arxiv_2606_31059
