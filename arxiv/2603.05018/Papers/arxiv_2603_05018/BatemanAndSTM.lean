module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Farnsworth, Felix Finster, Claudio F.
   Paganini, Tejinder P. Singh, "Causal Fermion Systems, Non-Commutative Geometry and
   Generalized Trace Dynamics", arXiv:2603.05018, https://arxiv.org/abs/2603.05018, DOI:
   https://doi.org/10.22323/1.509.0253. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2603_05018.ClassicalBateman
public import Papers.arxiv_2603_05018.TraceDynamicsAndBateman
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Matrix Trace Dynamics and Unified STM Action Principle

Formalizes the Frobenius-normed matrix trace-dynamics calculus and Sections 2.3.1 / 2.3.4 of
Farnsworth–Finster–Paganini–Singh (`arXiv:2603.05018`, `tracedynamics.tex:625-631, 785-805`) on
`Matrix (Fin d) (Fin d) 𝕜` (`open scoped Matrix.Norms.Frobenius`) via `TauCeti`'s Euler–Lagrange
machinery (the Section 2.3.5 matrix Bateman oscillator and self-quadratic potential errata continue
in `MatrixBatemanOscillator.lean`):

1. **Free TD matrix Lagrangian** (`tracedynamics.tex:625-631`):
   `matrixTraceLagrangianFree`, exact trace derivative / canonical momentum `p = c q̇`, and
   `IsActionStationary ↔ q̈ = 0`.
2. **STM unified variables & action** (`tracedynamics.tex:785-805`):
   algebraic reduction over Grassmann-valued matrices, documenting the overall `1 / 2`
   normalization ratio between lines 786 and 803 and deriving `q̈₁ + (α/L)² q₁ = 0` (`795`) from
   the `+i` kinetic coupling of `786` (contrasted with literal conjugation `-i`, which introduces
   antisymmetric Bateman damping `∓ 2 i (α/L) Q̇` and flips the sign to `-(α/L)² Q`).

All declarations are verified under standard Lean axioms.

## Source correspondence

* `tracedynamics.tex:625-631`: `matrixTraceLagrangianFree`,
  `hasFDerivAt_matrixTraceLagrangianFree_vel`, `matrixTraceLagrangianFree_isActionStationary_iff`
* `tracedynamics.tex:785-805`: `stmComb`, `stmVel`,
  `stm_action_reduction_eq`, `stmHarmonicL`, `stmHarmonic_isActionStationary_iff`,
  `stmLiteralDaggerL`, `stmLiteralDagger_isActionStationary_iff`

## Formalization Notes

* **Normalization & conjugation note (`tracedynamics.tex:786, 798-804`)**: `\label{fundlag}`
  (line 803) includes an extra factor of `1/2` relative to line 786, and reproducing the harmonic
  EOM `q̈ᵢ = -(α/L)² qᵢ` (line 795) requires preserving `+i (α/L)` in the primed factor as written
  in line 786 rather than literal complex conjugation `-i (α/L)` (which yields a Bateman-type
  imaginary damping term `∓ 2 i (α/L) Q̇` and flipped sign `-(α/L)² Q`,
  `stmHarmonic_isActionStationary_iff` vs. `stmLiteralDagger_isActionStationary_iff`).
* The Section 2.3.5 self-quadratic potential Case-1 erratum is formalized in
  `MatrixBatemanOscillator.lean`.
-/

public section

open scoped ContDiff Interval Matrix.Norms.Frobenius RightActions Topology
open ContinuousLinearMap Filter Set

namespace Papers.arxiv_2603_05018

section MatrixFrobeniusTraceHelpers

theorem realTrace_bound {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) :
    ‖RCLike.re A.trace‖ ≤ (d : ℝ) * ‖A‖ := by
  calc
    ‖RCLike.re A.trace‖ ≤ ‖A.trace‖ := RCLike.norm_re_le_norm A.trace
    _ = ‖∑ i : Fin d, A i i‖ := rfl
    _ ≤ ∑ i : Fin d, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖A‖ := Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_frobenius_norm A i i
    _ = (d : ℝ) * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Continuous `ℝ`-linear trace functional `A ↦ RCLike.re A.trace` on
`Matrix (Fin d) (Fin d) 𝕜`. -/
noncomputable def realTraceCLM (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun A ↦ RCLike.re A.trace
        map_add' := fun A B ↦ by simp [Matrix.trace_add]
        map_smul' := fun r A ↦ by
          simp only [Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]
          exact RCLike.smul_re r A.trace }
    cont := RCLike.reCLM.continuous.comp continuous_id.matrix_trace }

@[simp]
theorem realTraceCLM_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) 𝕜) :
    realTraceCLM 𝕜 d A = RCLike.re A.trace := by rfl

theorem realTraceMul_bound {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A X : Matrix (Fin d) (Fin d) 𝕜) :
    ‖RCLike.re (A * X).trace‖ ≤ ((d : ℝ) * ‖A‖) * ‖X‖ := by
  calc
    ‖RCLike.re (A * X).trace‖ ≤ (d : ℝ) * ‖A * X‖ := realTrace_bound (A * X)
    _ ≤ (d : ℝ) * (‖A‖ * ‖X‖) := by gcongr; exact Matrix.frobenius_norm_mul A X
    _ = ((d : ℝ) * ‖A‖) * ‖X‖ := by ring

/-- Continuous `ℝ`-linear trace pairing functional `X ↦ RCLike.re (A * X).trace`. -/
noncomputable def realTraceMulCLM (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)
    (A : Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun X ↦ RCLike.re (A * X).trace
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r X ↦ by
          simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]
          exact RCLike.smul_re r (A * X).trace }
    cont := (realTraceCLM 𝕜 d).continuous.comp (continuous_const.mul continuous_id) }

@[simp]
theorem realTraceMulCLM_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A X : Matrix (Fin d) (Fin d) 𝕜) :
    realTraceMulCLM 𝕜 d A X = RCLike.re (A * X).trace := by rfl

theorem realTraceMulCLM_add {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) 𝕜) :
    realTraceMulCLM 𝕜 d (A + B) = realTraceMulCLM 𝕜 d A + realTraceMulCLM 𝕜 d B := by
  ext X; simp [Matrix.add_mul, Matrix.trace_add]

theorem realTraceMulCLM_sub {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) 𝕜) :
    realTraceMulCLM 𝕜 d (A - B) = realTraceMulCLM 𝕜 d A - realTraceMulCLM 𝕜 d B := by
  ext X; simp [Matrix.sub_mul, Matrix.trace_sub]

theorem realTraceMulCLM_smul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (c : ℝ) (A : Matrix (Fin d) (Fin d) 𝕜) :
    realTraceMulCLM 𝕜 d ((c : 𝕜) • A) = c • realTraceMulCLM 𝕜 d A := by
  ext X
  simp only [realTraceMulCLM_apply, smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.trace_smul,
    ← RCLike.real_smul_eq_coe_mul]
  exact RCLike.smul_re c (A * X).trace

theorem realTraceMulCLM_injective {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) 𝕜} (h : realTraceMulCLM 𝕜 d A = realTraceMulCLM 𝕜 d B) :
    A = B := by
  ext i j
  rw [← sub_eq_zero]
  let E : Matrix (Fin d) (Fin d) 𝕜 := Matrix.single j i (starRingEnd 𝕜 (A i j - B i j))
  have hE := congrArg (fun L : Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] ℝ ↦ L E) h
  simp only [realTraceMulCLM_apply] at hE
  have hsub : RCLike.re ((A - B) * E).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, map_sub, hE, sub_self]
  have htr : ((A - B) * E).trace =
      (A i j - B i j) * starRingEnd 𝕜 (A i j - B i j) := by
    simp only [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    · intro l _ hli
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hli.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  rw [htr, RCLike.mul_conj] at hsub
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re, sq_eq_zero_iff, norm_eq_zero] at hsub
  exact hsub

theorem realTraceMulCLM_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} :
    realTraceMulCLM 𝕜 d A = 0 ↔ A = 0 := by
  constructor
  · intro h
    refine realTraceMulCLM_injective ?_
    ext X
    simp [h]
  · rintro rfl
    ext X
    simp

/-- Continuous `ℝ`-linear trace pairing functional on pairs of matrices. -/
noncomputable def realTracePairCLM (𝕜 : Type*) [RCLike 𝕜] (d : ℕ)
    (A B : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] ℝ :=
  (realTraceMulCLM 𝕜 d A).comp
      (ContinuousLinearMap.fst ℝ (Matrix (Fin d) (Fin d) 𝕜) (Matrix (Fin d) (Fin d) 𝕜)) +
    (realTraceMulCLM 𝕜 d B).comp
      (ContinuousLinearMap.snd ℝ (Matrix (Fin d) (Fin d) 𝕜) (Matrix (Fin d) (Fin d) 𝕜))

@[simp]
theorem realTracePairCLM_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A B X Y : Matrix (Fin d) (Fin d) 𝕜) :
    realTracePairCLM 𝕜 d A B (X, Y) = RCLike.re (A * X).trace + RCLike.re (B * Y).trace := by
  simp [realTracePairCLM]

theorem realTracePairCLM_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) 𝕜} :
    realTracePairCLM 𝕜 d A B = 0 ↔ A = 0 ∧ B = 0 := by
  constructor
  · intro h
    have hA : realTraceMulCLM 𝕜 d A = realTraceMulCLM 𝕜 d 0 := by
      apply ContinuousLinearMap.ext
      intro X
      simpa using congrArg (· (X, 0)) h
    have hB : realTraceMulCLM 𝕜 d B = realTraceMulCLM 𝕜 d 0 := by
      apply ContinuousLinearMap.ext
      intro Y
      simpa using congrArg (· (0, Y)) h
    exact ⟨realTraceMulCLM_injective hA, realTraceMulCLM_injective hB⟩
  · rintro ⟨rfl, rfl⟩
    apply ContinuousLinearMap.ext
    intro p
    simp [realTracePairCLM]

theorem hasDerivAt_smul_realTraceMulCLM {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (c : ℝ)
    {A : ℝ → Matrix (Fin d) (Fin d) 𝕜} {A' : Matrix (Fin d) (Fin d) 𝕜} {t : ℝ}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ c • realTraceMulCLM 𝕜 d (A s)) (c • realTraceMulCLM 𝕜 d A') t := by
  let L0 : Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] (Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] ℝ) :=
    ((realTraceCLM 𝕜 d).postcomp (σ := RingHom.id ℝ) (Matrix (Fin d) (Fin d) 𝕜)).comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) 𝕜))
  let L := c • L0
  have hL : ∀ M : Matrix (Fin d) (Fin d) 𝕜, L M = c • realTraceMulCLM 𝕜 d M := fun M ↦ by
    apply ContinuousLinearMap.ext
    intro X
    change c * RCLike.re (M * X).trace = c * RCLike.re (M * X).trace
    rfl
  have hA' : HasFDerivAt A (ContinuousLinearMap.toSpanSingleton ℝ A') t :=
    hasDerivAt_iff_hasFDerivAt.mp hA
  have hcomp : HasFDerivAt (fun s ↦ L (A s))
      (L ∘SL ContinuousLinearMap.toSpanSingleton ℝ A') t :=
    L.hasFDerivAt.comp t hA'
  have hcongr : L ∘SL ContinuousLinearMap.toSpanSingleton ℝ A' =
      ContinuousLinearMap.toSpanSingleton ℝ (c • realTraceMulCLM 𝕜 d A') := by
    apply ContinuousLinearMap.ext
    intro r
    apply ContinuousLinearMap.ext
    intro X
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, hL,
      smul_apply, realTraceMulCLM_apply, Matrix.smul_mul, Matrix.trace_smul,
      RCLike.smul_re, smul_eq_mul]
    ring
  rw [hasDerivAt_iff_hasFDerivAt]
  simpa only [Function.comp_def, hL] using hcomp.congr_fderiv hcongr

theorem hasDerivAt_realTraceMulCLM {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) 𝕜} {A' : Matrix (Fin d) (Fin d) 𝕜} {t : ℝ}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ realTraceMulCLM 𝕜 d (A s)) (realTraceMulCLM 𝕜 d A') t := by
  simpa using hasDerivAt_smul_realTraceMulCLM 1 hA

theorem hasDerivAt_pairMat {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜} {Q₁' Q₂' : Matrix (Fin d) (Fin d) 𝕜} {t : ℝ}
    (h1 : HasDerivAt Q₁ Q₁' t) (h2 : HasDerivAt Q₂ Q₂' t) :
    HasDerivAt (fun s ↦ (Q₁ s, Q₂ s)) (Q₁', Q₂') t := by
  rw [hasDerivAt_iff_hasFDerivAt] at h1 h2 ⊢
  refine (h1.prodMk h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro c
  rfl

theorem hasDerivAt_realTracePairCLM {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A B : ℝ → Matrix (Fin d) (Fin d) 𝕜} {A' B' : Matrix (Fin d) (Fin d) 𝕜} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ realTracePairCLM 𝕜 d (A s) (B s)) (realTracePairCLM 𝕜 d A' B') t := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let L : E →L[ℝ] (E →L[ℝ] ℝ) :=
    ((realTraceCLM 𝕜 d).postcomp (σ := RingHom.id ℝ) E).comp (ContinuousLinearMap.mul ℝ E)
  let pL : (E →L[ℝ] ℝ) →L[ℝ] (E × E →L[ℝ] ℝ) := (ContinuousLinearMap.fst ℝ E E).precomp ℝ
  let pR : (E →L[ℝ] ℝ) →L[ℝ] (E × E →L[ℝ] ℝ) := (ContinuousLinearMap.snd ℝ E E).precomp ℝ
  let LPair : E × E →L[ℝ] (E × E →L[ℝ] ℝ) :=
    pL.comp (L.comp (ContinuousLinearMap.fst ℝ E E)) +
      pR.comp (L.comp (ContinuousLinearMap.snd ℝ E E))
  have heq : ∀ M N : E, LPair (M, N) = realTracePairCLM 𝕜 d M N := fun M N ↦ by
    apply ContinuousLinearMap.ext
    intro ⟨X₁, X₂⟩
    change RCLike.re (M * X₁).trace + RCLike.re (N * X₂).trace =
      RCLike.re (M * X₁).trace + RCLike.re (N * X₂).trace
    rfl
  have hp' : HasFDerivAt (fun s ↦ (A s, B s))
      (ContinuousLinearMap.toSpanSingleton ℝ (A', B')) t :=
    hasDerivAt_iff_hasFDerivAt.mp (hasDerivAt_pairMat hA hB)
  have hcomp : HasFDerivAt (fun s ↦ LPair (A s, B s))
      (LPair ∘SL ContinuousLinearMap.toSpanSingleton ℝ (A', B')) t :=
    LPair.hasFDerivAt.comp t hp'
  have hcongr : LPair ∘SL ContinuousLinearMap.toSpanSingleton ℝ (A', B') =
      ContinuousLinearMap.toSpanSingleton ℝ (realTracePairCLM 𝕜 d A' B') := by
    apply ContinuousLinearMap.ext
    intro r
    calc (LPair ∘SL ContinuousLinearMap.toSpanSingleton ℝ (A', B')) r
        = LPair (r • (A', B')) := rfl
      _ = r • LPair (A', B') := LPair.map_smul r (A', B')
      _ = r • realTracePairCLM 𝕜 d A' B' := by rw [heq A' B']
      _ = ContinuousLinearMap.toSpanSingleton ℝ (realTracePairCLM 𝕜 d A' B') r := rfl
  rw [hasDerivAt_iff_hasFDerivAt]
  simpa only [Function.comp_def, heq] using hcomp.congr_fderiv hcongr

theorem hasDerivAt_clm_unique {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F] {f : ℝ → F} {f₀' f₁' : F} {t : ℝ}
    (h₀ : HasDerivAt f f₀' t) (h₁ : HasDerivAt f f₁' t) : f₀' = f₁' := by
  have hu := (hasDerivAt_iff_hasFDerivAt.mp h₀).unique (hasDerivAt_iff_hasFDerivAt.mp h₁)
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using congrArg (· (1 : ℝ)) hu

theorem hasDerivAt_clm_congr_eventuallyEq {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {f f₁ : ℝ → F} {f' : F}
    {t : ℝ} (h : HasDerivAt f f' t) (h₁ : f₁ =ᶠ[𝓝 t] f) : HasDerivAt f₁ f' t :=
  hasDerivAt_iff_hasFDerivAt.mpr ((hasDerivAt_iff_hasFDerivAt.mp h).congr_of_eventuallyEq h₁)

theorem hasDerivAt_clm_eventuallyEq_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {f₁ f₂ : ℝ → F} {f' : F}
    {t : ℝ} (h₁ : f₁ =ᶠ[𝓝 t] f₂) : HasDerivAt f₁ f' t ↔ HasDerivAt f₂ f' t :=
  ⟨fun h ↦ hasDerivAt_clm_congr_eventuallyEq h h₁.symm,
    fun h ↦ hasDerivAt_clm_congr_eventuallyEq h h₁⟩

theorem deriv_prod_mat {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) 𝕜} {t : ℝ}
    (h1 : DifferentiableAt ℝ Q₁ t) (h2 : DifferentiableAt ℝ Q₂ t) :
    deriv (fun s ↦ (Q₁ s, Q₂ s)) t = (deriv Q₁ t, deriv Q₂ t) :=
  (hasDerivAt_pairMat h1.hasDerivAt h2.hasDerivAt).deriv

theorem real_smul_mat_eq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (r : ℝ)
    (A : Matrix (Fin d) (Fin d) 𝕜) :
    r • A = (r : 𝕜) • A := by
  ext i j
  simp [RCLike.real_smul_eq_coe_mul]

theorem hasFDerivAt_trace_mul_left {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A x : Matrix (Fin d) (Fin d) 𝕜) :
    HasFDerivAt (fun y : Matrix (Fin d) (Fin d) 𝕜 ↦ RCLike.re (A * y).trace)
      (realTraceMulCLM 𝕜 d A) x := by
  have hm : HasFDerivAt (fun y : Matrix (Fin d) (Fin d) 𝕜 ↦ A * y)
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) 𝕜)) A) x := by
    refine ((hasFDerivAt_const (𝕜 := ℝ) A x).mul' (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro δ
    change A * δ + 0 * x = A * δ
    simp
  refine ((realTraceCLM 𝕜 d).hasFDerivAt.comp x hm).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  rfl

theorem hasFDerivAt_trace_mul_right {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (x B : Matrix (Fin d) (Fin d) 𝕜) :
    HasFDerivAt (fun y : Matrix (Fin d) (Fin d) 𝕜 ↦ RCLike.re (y * B).trace)
      (realTraceMulCLM 𝕜 d B) x := by
  have hm : HasFDerivAt (fun y : Matrix (Fin d) (Fin d) 𝕜 ↦ y * B)
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) 𝕜)).flip B) x := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) x).mul' (hasFDerivAt_const (𝕜 := ℝ) B x)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro δ
    change x * 0 + δ * B = δ * B
    simp
  refine ((realTraceCLM 𝕜 d).hasFDerivAt.comp x hm).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  change RCLike.re (y * B).trace = RCLike.re (B * y).trace
  rw [Matrix.trace_mul_comm y B]

theorem hasFDerivAt_trace_sq {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (x : Matrix (Fin d) (Fin d) 𝕜) :
    HasFDerivAt (fun y : Matrix (Fin d) (Fin d) 𝕜 ↦ RCLike.re (y * y).trace)
      ((2 : ℝ) • realTraceMulCLM 𝕜 d x) x := by
  have hm := (hasFDerivAt_id (𝕜 := ℝ) x).mul' (hasFDerivAt_id (𝕜 := ℝ) x)
  refine ((realTraceCLM 𝕜 d).hasFDerivAt.comp x hm).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  change RCLike.re (x * y + y * x).trace = (2 : ℝ) * RCLike.re (x * y).trace
  simp [Matrix.trace_add, Matrix.trace_mul_comm y x, two_mul]

theorem hasDerivAt_const_smul_mat {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {f : ℝ → Matrix (Fin d) (Fin d) 𝕜} {f' : Matrix (Fin d) (Fin d) 𝕜} {t : ℝ}
    (c : ℝ) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (c : 𝕜) • f s) ((c : 𝕜) • f') t := by
  simp_rw [← real_smul_mat_eq]
  exact hf.const_smul c

end MatrixFrobeniusTraceHelpers

section FreeTDMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Free matrix trace-dynamics Lagrangian `L_free(q, v) = (1/2) c Re Tr(v²)` modeling
`(1/2)(L_P² / L²) Tr(q̇²)` (`tracedynamics.tex:625`). -/
noncomputable def matrixTraceLagrangianFree (c : ℝ) (_ : ℝ)
    (p : Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) : ℝ :=
  (1 / 2) * c * RCLike.re (p.2 * p.2).trace

/-- Definitional formula for `matrixTraceLagrangianFree`. -/
theorem matrixTraceLagrangianFree_def (c t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜) :
    matrixTraceLagrangianFree c t (q, v) = (1 / 2) * c * RCLike.re (v * v).trace := by rfl

/-- `Function.uncurry (matrixTraceLagrangianFree c)` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_matrixTraceLagrangianFree (c : ℝ) :
    ContDiff ℝ ∞
      (Function.uncurry (matrixTraceLagrangianFree (𝕜 := 𝕜) (d := d) c)) := by
  unfold Function.uncurry matrixTraceLagrangianFree
  have hv : ContDiff ℝ ∞
      (fun z : ℝ × Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜 ↦ z.2.2) :=
    contDiff_snd.comp contDiff_snd
  exact contDiff_const.mul ((realTraceCLM 𝕜 d).contDiff.comp (hv.mul hv))

/-- Velocity Fréchet derivative of `matrixTraceLagrangianFree c` (`tracedynamics.tex:628-631`),
identifying canonical momentum `p = c q̇`. -/
theorem hasFDerivAt_matrixTraceLagrangianFree_vel (c t : ℝ)
    (q v : Matrix (Fin d) (Fin d) 𝕜) :
    HasFDerivAt (fun u : Matrix (Fin d) (Fin d) 𝕜 ↦ matrixTraceLagrangianFree c t (q, u))
      (c • realTraceMulCLM 𝕜 d v) v := by
  have h := (hasFDerivAt_trace_sq v).const_mul ((1 / 2) * c)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  change ((1 / 2) * c) * ((2 : ℝ) * RCLike.re (v * y).trace) = c * RCLike.re (v * y).trace
  ring

/-- **Free trace-dynamics Euler–Lagrange equivalence** (`tracedynamics.tex:631`): for `c ≠ 0`
and `2 ≤ n ≤ ∞`, `IsActionStationary n (matrixTraceLagrangianFree c) Q a b ↔ ∀ t ∈ uIoo a b,
deriv (deriv Q) t = 0`. -/
theorem matrixTraceLagrangianFree_isActionStationary_iff {c : ℝ} (hc : c ≠ 0)
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {Q : ℝ → Matrix (Fin d) (Fin d) 𝕜} {a b : ℝ}
    (hQ : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q t) :
    TauCeti.IsActionStationary n (matrixTraceLagrangianFree c) Q a b ↔
      ∀ t ∈ uIoo a b, deriv (deriv Q) t = 0 := by
  have hL : ∀ t ∈ [[a, b]],
      ContDiffAt ℝ 2 (Function.uncurry (matrixTraceLagrangianFree (𝕜 := 𝕜) (d := d) c))
        (t, (Q t, deriv Q t)) :=
    fun t _ ↦ ((contDiff_matrixTraceLagrangianFree (𝕜 := 𝕜) (d := d) c).of_le
      (by simp)).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hQ hL]
  refine forall₂_congr fun t ht ↦ ?_
  have htI : t ∈ [[a, b]] := uIoo_subset_uIcc_self ht
  have hQ2 : ContDiffAt ℝ 2 Q t := (hQ t htI).of_le hn
  have hdQ : DifferentiableAt ℝ (deriv Q) t :=
    (hQ2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfun : (fun s ↦ fderiv ℝ (fun u ↦ matrixTraceLagrangianFree c s (Q s, u)) (deriv Q s)) =
      fun s ↦ c • realTraceMulCLM 𝕜 d (deriv Q s) := by
    funext s
    exact (hasFDerivAt_matrixTraceLagrangianFree_vel c s (Q s) (deriv Q s)).fderiv
  have hconst : (fun y : Matrix (Fin d) (Fin d) 𝕜 ↦
      matrixTraceLagrangianFree c t (y, deriv Q t)) =
      fun _ ↦ (1 / 2) * c * RCLike.re (deriv Q t * deriv Q t).trace := by
    funext y
    exact matrixTraceLagrangianFree_def c t y (deriv Q t)
  have hpos : fderiv ℝ (fun y ↦ matrixTraceLagrangianFree c t (y, deriv Q t)) (Q t) = 0 := by
    rw [hconst]
    exact (hasFDerivAt_const (𝕜 := ℝ) _ (Q t)).fderiv
  change HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ matrixTraceLagrangianFree c s (Q s, u)) (deriv Q s))
      (fderiv ℝ (fun y ↦ matrixTraceLagrangianFree c t (y, deriv Q t)) (Q t)) t ↔ _
  rw [hfun, hpos]
  have hd : HasDerivAt (fun s ↦ c • realTraceMulCLM 𝕜 d (deriv Q s))
      (c • realTraceMulCLM 𝕜 d (deriv (deriv Q) t)) t :=
    hasDerivAt_smul_realTraceMulCLM c hdQ.hasDerivAt
  constructor
  · intro h
    have h0 := hasDerivAt_clm_unique hd h
    rw [← realTraceMulCLM_smul, realTraceMulCLM_eq_zero_iff, ← real_smul_mat_eq,
      smul_eq_zero] at h0
    exact h0.resolve_left hc
  · intro h
    rw [h] at hd
    simpa [realTraceMulCLM_eq_zero_iff.mpr rfl] using hd

end FreeTDMatrix

section STMUnifiedAction

/-- Combined bosonic + odd-Grassmann fermionic variable `q_B + c • (β • q_F)`
(`tracedynamics.tex:792-793, 801`). -/
def stmComb {A : Type*} [Ring A] {d : ℕ} (c β : A)
    (qB qF : Matrix (Fin d) (Fin d) A) : Matrix (Fin d) (Fin d) A :=
  qB + (c • qF).map (β * ·)

/-- Unified STM velocity variable `q̇ + (i α / L) q = (1 / L)(i α q + L q̇)`
(`tracedynamics.tex:798-799`). -/
def stmVel {A : Type*} [Ring A] {d : ℕ} (iα_div_L : A)
    (q dq : Matrix (Fin d) (Fin d) A) : Matrix (Fin d) (Fin d) A :=
  dq + iα_div_L • q

/-- Exact algebraic reduction between the component STM integrand (`tracedynamics.tex:786`) and
the unified STM action integrand (`tracedynamics.tex:798-804`), exposing the
`1 / 2` factor difference between lines 786 and 803 and the `stmComb` linearity identity. -/
theorem stm_action_reduction_eq {A : Type*} [Ring A] [Algebra ℂ A] {d : ℕ}
    (c α_div_L : ℂ) (β₁ β₂ : A)
    (qB qB' dqB dqB' qF qF' dqF dqF' : Matrix (Fin d) (Fin d) A) :
    let iω : A := algebraMap ℂ A (Complex.I * α_div_L)
    let Q1Dot' := stmVel iω qB' dqB' + β₁ • (c • stmVel iω qF' dqF')
    let Q2Dot := stmVel iω qB dqB + β₂ • (c • stmVel iω qF dqF)
    (2 : ℂ) • ((1 / 2 : ℂ) • (c • (Q1Dot' * Q2Dot)).trace) =
      (c • ((dqB' + iω • qB' + β₁ • (c • (dqF' + iω • qF'))) *
        (dqB + iω • qB + β₂ • (c • (dqF + iω • qF))))).trace ∧
    Q2Dot = (dqB + β₂ • (c • dqF)) + iω • (qB + β₂ • (c • qF)) := by
  intro iω Q1Dot' Q2Dot
  let cA : A := algebraMap ℂ A c
  constructor
  · rw [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul]
    simp only [Q1Dot', Q2Dot, stmVel]
  · have hiw_comm : iω * β₂ = β₂ * iω := Algebra.commutes (Complex.I * α_div_L) β₂
    have hc_comm : cA * iω = iω * cA := Algebra.commutes c iω
    ext i j
    simp only [Q2Dot, stmVel, Matrix.add_apply, Matrix.smul_apply]
    simp only [Algebra.smul_def, smul_eq_mul, mul_add]
    change dqB i j + iω * qB i j + (β₂ * (cA * dqF i j) + β₂ * (cA * (iω * qF i j))) =
      dqB i j + β₂ * (cA * dqF i j) + (iω * qB i j + iω * (β₂ * (cA * qF i j)))
    have heq : β₂ * (cA * (iω * qF i j)) = iω * (β₂ * (cA * qF i j)) := by
      rw [← mul_assoc cA iω (qF i j), hc_comm, mul_assoc iω cA, ← mul_assoc β₂ iω, ← hiw_comm,
        mul_assoc]
    rw [heq]
    abel

private noncomputable def csmulMatCLM (d : ℕ) (c : ℂ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  { toLinearMap :=
      { toFun := fun M ↦ c • M
        map_add' := fun M N ↦ smul_add c M N
        map_smul' := fun r M ↦ by simp [smul_comm r c M] }
    cont := continuous_const_smul c }

private theorem csmulMatCLM_apply (d : ℕ) (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    csmulMatCLM d c M = c • M := rfl

/-- STM complex matrix harmonic Lagrangian `Re Tr((V₁ + i freq Q₁)(V₂ + i freq Q₂))` matching the
`+i(α/L)` coupling of `tracedynamics.tex:786` (with `freq = α / L`). -/
noncomputable def stmHarmonicL {d : ℕ} (freq : ℝ) (_ : ℝ)
    (p : (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ)) : ℝ :=
  Complex.re ((p.2.1 + (Complex.I * (freq : ℂ)) • p.1.1) *
    (p.2.2 + (Complex.I * (freq : ℂ)) • p.1.2)).trace

/-- Conjugate-`i` variant `Re Tr((V₁ - i freq Q₁)(V₂ + i freq Q₂))` corresponding to literal
complex conjugation `(Q̇₁)†` of `tracedynamics.tex:798`. -/
noncomputable def stmLiteralDaggerL {d : ℕ} (freq : ℝ) (_ : ℝ)
    (p : (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ)) : ℝ :=
  Complex.re ((p.2.1 - (Complex.I * (freq : ℂ)) • p.1.1) *
    (p.2.2 + (Complex.I * (freq : ℂ)) • p.1.2)).trace

/-- **Smoothness** of `stmHarmonicL`. -/
theorem contDiff_stmHarmonicL {d : ℕ} (freq : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (stmHarmonicL (d := d) freq)) := by
  unfold Function.uncurry stmHarmonicL
  have h1 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ↦ z.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ↦ z.2.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ↦ z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hc : ContDiff ℝ ∞ (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (Complex.I * (freq : ℂ)) • M) :=
    (csmulMatCLM d (Complex.I * (freq : ℂ))).contDiff
  exact (realTraceCLM ℂ d).contDiff.comp ((h3.add (hc.comp h1)).mul (h4.add (hc.comp h2)))

/-- **Smoothness** of `stmLiteralDaggerL`. -/
theorem contDiff_stmLiteralDaggerL {d : ℕ} (freq : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (stmLiteralDaggerL (d := d) freq)) := by
  unfold Function.uncurry stmLiteralDaggerL
  have h1 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ↦ z.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ↦ z.2.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ (fun z : ℝ ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ×
      (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) ↦ z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hc : ContDiff ℝ ∞ (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (Complex.I * (freq : ℂ)) • M) :=
    (csmulMatCLM d (Complex.I * (freq : ℂ))).contDiff
  exact (realTraceCLM ℂ d).contDiff.comp ((h3.sub (hc.comp h1)).mul (h4.add (hc.comp h2)))

private theorem fderiv_stmHarmonicL_vel {d : ℕ} (freq t : ℝ)
    (q v : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) :
    fderiv ℝ (fun u ↦ stmHarmonicL freq t (q, u)) v =
      realTracePairCLM ℂ d (v.2 + (Complex.I * (freq : ℂ)) • q.2)
        (v.1 + (Complex.I * (freq : ℂ)) • q.1) := by
  let c : ℂ := Complex.I * freq
  have hf : HasFDerivAt (fun u : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
      (u.1 + c • q.1) * (u.2 + c • q.2))
      ((((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℂ)).flip (v.2 + c • q.2)).comp
          (ContinuousLinearMap.fst ℝ _ _)) +
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℂ) (v.1 + c • q.1)).comp
          (ContinuousLinearMap.snd ℝ _ _))) v := by
    have h1 : HasFDerivAt (fun u : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
        u.1 + c • q.1) (ContinuousLinearMap.fst ℝ _ _) v :=
      (hasFDerivAt_fst (𝕜 := ℝ)).add_const (c • q.1)
    have h2 : HasFDerivAt (fun u : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
        u.2 + c • q.2) (ContinuousLinearMap.snd ℝ _ _) v :=
      (hasFDerivAt_snd (𝕜 := ℝ)).add_const (c • q.2)
    refine (h1.mul' h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro δ
    change (v.1 + c • q.1) * δ.2 + δ.1 * (v.2 + c • q.2) = δ.1 * (v.2 + c • q.2) +
      (v.1 + c • q.1) * δ.2
    exact add_comm _ _
  refine ((realTraceCLM ℂ d).hasFDerivAt.comp v hf).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro δ
  change Complex.re (δ.1 * (v.2 + c • q.2) + (v.1 + c • q.1) * δ.2).trace =
    Complex.re ((v.2 + c • q.2) * δ.1).trace + Complex.re ((v.1 + c • q.1) * δ.2).trace
  rw [Matrix.trace_add, Complex.add_re, Matrix.trace_mul_comm δ.1 (v.2 + c • q.2)]

private theorem fderiv_stmHarmonicL_pos {d : ℕ} (freq t : ℝ)
    (q v : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) :
    fderiv ℝ (fun y ↦ stmHarmonicL freq t (y, v)) q =
      realTracePairCLM ℂ d ((Complex.I * (freq : ℂ)) • (v.2 + (Complex.I * (freq : ℂ)) • q.2))
        ((Complex.I * (freq : ℂ)) • (v.1 + (Complex.I * (freq : ℂ)) • q.1)) := by
  let c : ℂ := Complex.I * freq
  let smL := csmulMatCLM d c
  have hf : HasFDerivAt (fun y : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
      (v.1 + c • y.1) * (v.2 + c • y.2))
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℂ)).flip (v.2 + c • q.2)).comp
          (smL.comp (ContinuousLinearMap.fst ℝ _ _)) +
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℂ) (v.1 + c • q.1))).comp
          (smL.comp (ContinuousLinearMap.snd ℝ _ _))) q := by
    have h1 : HasFDerivAt (fun y : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
        v.1 + c • y.1) (smL.comp (ContinuousLinearMap.fst ℝ _ _)) q :=
      (smL.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ))).const_add v.1
    have h2 : HasFDerivAt (fun y : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
        v.2 + c • y.2) (smL.comp (ContinuousLinearMap.snd ℝ _ _)) q :=
      (smL.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ))).const_add v.2
    refine (h1.mul' h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro δ
    change (v.1 + c • q.1) * (c • δ.2) + (c • δ.1) * (v.2 + c • q.2) =
      (c • δ.1) * (v.2 + c • q.2) + (v.1 + c • q.1) * (c • δ.2)
    exact add_comm _ _
  refine ((realTraceCLM ℂ d).hasFDerivAt.comp q hf).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro δ
  change Complex.re ((c • δ.1) * (v.2 + c • q.2) + (v.1 + c • q.1) * (c • δ.2)).trace =
    Complex.re ((c • (v.2 + c • q.2)) * δ.1).trace +
      Complex.re ((c • (v.1 + c • q.1)) * δ.2).trace
  rw [Matrix.trace_add, Complex.add_re, Matrix.trace_mul_comm (c • δ.1) (v.2 + c • q.2),
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Harmonic STM equations of motion (`tracedynamics.tex:795`)**: for `stmHarmonicL freq`
corresponding to the `+i(α/L)` coupling in line 786, a `C^n` pair `(Q₁, Q₂)` is stationary if and
only if `Q̈₁ + (freq²) Q₁ = 0` and `Q̈₂ + (freq²) Q₂ = 0`. -/
theorem stmHarmonic_isActionStationary_iff {d : ℕ} {freq : ℝ} {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) ℂ} {a b : ℝ}
    (h1 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₁ t) (h2 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₂ t) :
    TauCeti.IsActionStationary n (stmHarmonicL freq) (fun t ↦ (Q₁ t, Q₂ t)) a b ↔
      ∀ t ∈ uIoo a b,
        deriv (deriv Q₁) t + ((freq ^ 2 : ℝ) : ℂ) • Q₁ t = 0 ∧
          deriv (deriv Q₂) t + ((freq ^ 2 : ℝ) : ℂ) • Q₂ t = 0 := by
  let c : ℂ := Complex.I * freq
  let q : ℝ → Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ := fun t ↦ (Q₁ t, Q₂ t)
  have hq : ∀ t ∈ [[a, b]], ContDiffAt ℝ n q t := fun t ht ↦ (h1 t ht).prodMk (h2 t ht)
  have hL : ∀ t ∈ [[a, b]],
      ContDiffAt ℝ 2 (Function.uncurry (stmHarmonicL (d := d) freq)) (t, (q t, deriv q t)) :=
    fun t _ ↦ ((contDiff_stmHarmonicL (d := d) freq).of_le (by simp)).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL]
  refine forall₂_congr fun t ht ↦ ?_
  have htI : t ∈ [[a, b]] := uIoo_subset_uIcc_self ht
  have h12 : ContDiffAt ℝ 2 Q₁ t := (h1 t htI).of_le hn
  have h22 : ContDiffAt ℝ 2 Q₂ t := (h2 t htI).of_le hn
  have h11 : DifferentiableAt ℝ Q₁ t := h12.differentiableAt (by norm_num)
  have h21 : DifferentiableAt ℝ Q₂ t := h22.differentiableAt (by norm_num)
  have hd11 : DifferentiableAt ℝ (deriv Q₁) t :=
    (h12.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd21 : DifferentiableAt ℝ (deriv Q₂) t :=
    (h22.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfun : (fun s ↦ fderiv ℝ (fun u ↦ stmHarmonicL freq s (q s, u)) (deriv q s)) =
      fun s ↦ realTracePairCLM ℂ d ((deriv q s).2 + c • Q₂ s) ((deriv q s).1 + c • Q₁ s) := by
    funext s
    exact fderiv_stmHarmonicL_vel freq s (q s) (deriv q s)
  have hrhs : fderiv ℝ (fun w ↦ stmHarmonicL freq t (w, deriv q t)) (q t) =
      realTracePairCLM ℂ d (c • (deriv Q₂ t + c • Q₂ t)) (c • (deriv Q₁ t + c • Q₁ t)) := by
    rw [fderiv_stmHarmonicL_pos, deriv_prod_mat h11 h21]
  change HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ stmHarmonicL freq s (q s, u)) (deriv q s))
      (fderiv ℝ (fun w ↦ stmHarmonicL freq t (w, deriv q t)) (q t)) t ↔ _
  rw [hfun, hrhs]
  have hfst_eq : (fun s ↦ (deriv q s).1) =ᶠ[𝓝 t] deriv Q₁ := by
    filter_upwards [(h12.eventually (by norm_num)).and (h22.eventually (by norm_num))] with s hs
    exact congrArg Prod.fst (deriv_prod_mat (hs.1.differentiableAt (by norm_num))
      (hs.2.differentiableAt (by norm_num)))
  have hsnd_eq : (fun s ↦ (deriv q s).2) =ᶠ[𝓝 t] deriv Q₂ := by
    filter_upwards [(h12.eventually (by norm_num)).and (h22.eventually (by norm_num))] with s hs
    exact congrArg Prod.snd (deriv_prod_mat (hs.1.differentiableAt (by norm_num))
      (hs.2.differentiableAt (by norm_num)))
  have heq : (fun s ↦ realTracePairCLM ℂ d ((deriv q s).2 + c • Q₂ s)
      ((deriv q s).1 + c • Q₁ s)) =ᶠ[𝓝 t]
      fun s ↦ realTracePairCLM ℂ d (deriv Q₂ s + c • Q₂ s) (deriv Q₁ s + c • Q₁ s) := by
    filter_upwards [hfst_eq, hsnd_eq] with s hs1 hs2
    simp [hs1, hs2]
  rw [hasDerivAt_clm_eventuallyEq_iff heq]
  let smC := csmulMatCLM d c
  have hd_pair := hasDerivAt_realTracePairCLM
    (hd21.hasDerivAt.add (smC.hasFDerivAt.comp_hasDerivAt t h21.hasDerivAt))
    (hd11.hasDerivAt.add (smC.hasFDerivAt.comp_hasDerivAt t h11.hasDerivAt))
  have hc2 : c * c = -((freq ^ 2 : ℝ) : ℂ) := by
    simp only [c]
    calc (Complex.I * (freq : ℂ)) * (Complex.I * (freq : ℂ))
        = (Complex.I ^ 2) * ((freq : ℂ) ^ 2) := by ring
      _ = -((freq ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, Complex.ofReal_pow]; ring
  have hc_cancel : ∀ (V Q : Matrix (Fin d) (Fin d) ℂ),
      c • (V + c • Q) = c • V - ((freq ^ 2 : ℝ) : ℂ) • Q := fun V Q ↦ by
    rw [smul_add, smul_smul, hc2, neg_smul, sub_eq_add_neg]
  constructor
  · intro h
    have hu := hasDerivAt_clm_unique hd_pair h
    have hdiff : realTracePairCLM ℂ d
        ((deriv (deriv Q₂) t + c • deriv Q₂ t) - c • (deriv Q₂ t + c • Q₂ t))
        ((deriv (deriv Q₁) t + c • deriv Q₁ t) - c • (deriv Q₁ t + c • Q₁ t)) = 0 := by
      apply ContinuousLinearMap.ext
      intro ⟨X₁, X₂⟩
      have hX := congrArg (· (X₁, X₂)) hu
      change RCLike.re ((deriv (deriv Q₂) t + c • deriv Q₂ t) * X₁).trace +
          RCLike.re ((deriv (deriv Q₁) t + c • deriv Q₁ t) * X₂).trace =
        RCLike.re ((c • (deriv Q₂ t + c • Q₂ t)) * X₁).trace +
          RCLike.re ((c • (deriv Q₁ t + c • Q₁ t)) * X₂).trace at hX
      rw [realTracePairCLM_apply, zero_apply,
        Matrix.sub_mul (deriv (deriv Q₂) t + c • deriv Q₂ t),
        Matrix.sub_mul (deriv (deriv Q₁) t + c • deriv Q₁ t),
        Matrix.trace_sub, Matrix.trace_sub, map_sub, map_sub]
      linarith
    rw [realTracePairCLM_eq_zero_iff] at hdiff
    rcases hdiff with ⟨h2e, h1e⟩
    rw [hc_cancel] at h2e h1e
    have h1_res : deriv (deriv Q₁) t + ((freq ^ 2 : ℝ) : ℂ) • Q₁ t = 0 := by
      rw [← h1e]
      abel
    have h2_res : deriv (deriv Q₂) t + ((freq ^ 2 : ℝ) : ℂ) • Q₂ t = 0 := by
      rw [← h2e]
      abel
    exact ⟨h1_res, h2_res⟩
  · rintro ⟨hQ1, hQ2⟩
    have hrhs_eq :
        realTracePairCLM ℂ d (deriv (deriv Q₂) t + smC (deriv Q₂ t))
          (deriv (deriv Q₁) t + smC (deriv Q₁ t)) =
        realTracePairCLM ℂ d (c • (deriv Q₂ t + c • Q₂ t)) (c • (deriv Q₁ t + c • Q₁ t)) := by
      have h2_eq : deriv (deriv Q₂) t + smC (deriv Q₂ t) = c • (deriv Q₂ t + c • Q₂ t) := by
        rw [hc_cancel, show deriv (deriv Q₂) t = -(((freq ^ 2 : ℝ) : ℂ) • Q₂ t) from
          eq_neg_of_add_eq_zero_left hQ2]
        simp only [smC, csmulMatCLM_apply]
        abel
      have h1_eq : deriv (deriv Q₁) t + smC (deriv Q₁ t) = c • (deriv Q₁ t + c • Q₁ t) := by
        rw [hc_cancel, show deriv (deriv Q₁) t = -(((freq ^ 2 : ℝ) : ℂ) • Q₁ t) from
          eq_neg_of_add_eq_zero_left hQ1]
        simp only [smC, csmulMatCLM_apply]
        abel
      rw [h2_eq, h1_eq]
    rw [← hrhs_eq]
    exact hd_pair

private theorem fderiv_stmLiteralDaggerL_vel {d : ℕ} (freq t : ℝ)
    (q v : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) :
    fderiv ℝ (fun u ↦ stmLiteralDaggerL freq t (q, u)) v =
      realTracePairCLM ℂ d (v.2 + (Complex.I * (freq : ℂ)) • q.2)
        (v.1 - (Complex.I * (freq : ℂ)) • q.1) := by
  let c : ℂ := Complex.I * freq
  have hf : HasFDerivAt (fun u : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
      (u.1 - c • q.1) * (u.2 + c • q.2))
      ((((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℂ)).flip (v.2 + c • q.2)).comp
          (ContinuousLinearMap.fst ℝ _ _)) +
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℂ) (v.1 - c • q.1)).comp
          (ContinuousLinearMap.snd ℝ _ _))) v := by
    have h1 : HasFDerivAt (fun u : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
        u.1 - c • q.1) (ContinuousLinearMap.fst ℝ _ _) v :=
      (hasFDerivAt_fst (𝕜 := ℝ)).sub_const (c • q.1)
    have h2 : HasFDerivAt (fun u : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
        u.2 + c • q.2) (ContinuousLinearMap.snd ℝ _ _) v :=
      (hasFDerivAt_snd (𝕜 := ℝ)).add_const (c • q.2)
    refine (h1.mul' h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro δ
    change (v.1 - c • q.1) * δ.2 + δ.1 * (v.2 + c • q.2) = δ.1 * (v.2 + c • q.2) +
      (v.1 - c • q.1) * δ.2
    exact add_comm _ _
  refine ((realTraceCLM ℂ d).hasFDerivAt.comp v hf).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro δ
  change Complex.re (δ.1 * (v.2 + c • q.2) + (v.1 - c • q.1) * δ.2).trace =
    Complex.re ((v.2 + c • q.2) * δ.1).trace + Complex.re ((v.1 - c • q.1) * δ.2).trace
  rw [Matrix.trace_add, Complex.add_re, Matrix.trace_mul_comm δ.1 (v.2 + c • q.2)]

private theorem fderiv_stmLiteralDaggerL_pos {d : ℕ} (freq t : ℝ)
    (q v : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) :
    fderiv ℝ (fun y ↦ stmLiteralDaggerL freq t (y, v)) q =
      realTracePairCLM ℂ d
        (-((Complex.I * (freq : ℂ)) • (v.2 + (Complex.I * (freq : ℂ)) • q.2)))
        ((Complex.I * (freq : ℂ)) • (v.1 - (Complex.I * (freq : ℂ)) • q.1)) := by
  let c : ℂ := Complex.I * freq
  let smL := csmulMatCLM d c
  have hf : HasFDerivAt (fun y : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
      (v.1 - c • y.1) * (v.2 + c • y.2))
      ((((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℂ)).flip (v.2 + c • q.2)).comp
          ((-smL).comp (ContinuousLinearMap.fst ℝ _ _))) +
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℂ) (v.1 - c • q.1)).comp
          (smL.comp (ContinuousLinearMap.snd ℝ _ _)))) q := by
    have h1 : HasFDerivAt (fun y : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
        v.1 - c • y.1) ((-smL).comp (ContinuousLinearMap.fst ℝ _ _)) q := by
      refine ((hasFDerivAt_const (𝕜 := ℝ) v.1 q).sub
        (smL.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ)))).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro δ
      change (0 : Matrix (Fin d) (Fin d) ℂ) - c • δ.1 = -(c • δ.1)
      exact zero_sub _
    have h2 : HasFDerivAt (fun y : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
        v.2 + c • y.2) (smL.comp (ContinuousLinearMap.snd ℝ _ _)) q :=
      (smL.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ))).const_add v.2
    refine (h1.mul' h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro δ
    change (v.1 - c • q.1) * (c • δ.2) + (-(c • δ.1)) * (v.2 + c • q.2) =
      (-(c • δ.1)) * (v.2 + c • q.2) + (v.1 - c • q.1) * (c • δ.2)
    exact add_comm _ _
  refine ((realTraceCLM ℂ d).hasFDerivAt.comp q hf).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro δ
  change Complex.re ((-(c • δ.1)) * (v.2 + c • q.2) + (v.1 - c • q.1) * (c • δ.2)).trace =
    Complex.re ((-(c • (v.2 + c • q.2))) * δ.1).trace +
      Complex.re ((c • (v.1 - c • q.1)) * δ.2).trace
  rw [Matrix.trace_add, Complex.add_re, Matrix.trace_mul_comm (-(c • δ.1)) (v.2 + c • q.2),
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **Literal complex-conjugate STM EOM** (`tracedynamics.tex:798` vs. `786`): flipping `+i` to
`-i` in the first factor converts the total derivative into a Bateman-type antisymmetric damping
coupling with imaginary damping `∓ 2 i freq` and flipped spring sign `-(freq²)`, yielding
`Q̈₁ - 2 i freq Q̇₁ - (freq²) Q₁ = 0` and `Q̈₂ + 2 i freq Q̇₂ - (freq²) Q₂ = 0`. -/
theorem stmLiteralDagger_isActionStationary_iff {d : ℕ} {freq : ℝ} {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {Q₁ Q₂ : ℝ → Matrix (Fin d) (Fin d) ℂ} {a b : ℝ}
    (h1 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₁ t) (h2 : ∀ t ∈ [[a, b]], ContDiffAt ℝ n Q₂ t) :
    TauCeti.IsActionStationary n (stmLiteralDaggerL freq) (fun t ↦ (Q₁ t, Q₂ t)) a b ↔
      ∀ t ∈ uIoo a b,
        deriv (deriv Q₁) t - (2 * Complex.I * (freq : ℂ)) • deriv Q₁ t -
            ((freq ^ 2 : ℝ) : ℂ) • Q₁ t = 0 ∧
          deriv (deriv Q₂) t + (2 * Complex.I * (freq : ℂ)) • deriv Q₂ t -
            ((freq ^ 2 : ℝ) : ℂ) • Q₂ t = 0 := by
  let c : ℂ := Complex.I * freq
  let q : ℝ → Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ := fun t ↦ (Q₁ t, Q₂ t)
  have hq : ∀ t ∈ [[a, b]], ContDiffAt ℝ n q t := fun t ht ↦ (h1 t ht).prodMk (h2 t ht)
  have hL : ∀ t ∈ [[a, b]],
      ContDiffAt ℝ 2 (Function.uncurry (stmLiteralDaggerL (d := d) freq)) (t, (q t, deriv q t)) :=
    fun t _ ↦ ((contDiff_stmLiteralDaggerL (d := d) freq).of_le (by simp)).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL]
  refine forall₂_congr fun t ht ↦ ?_
  have htI : t ∈ [[a, b]] := uIoo_subset_uIcc_self ht
  have h12 : ContDiffAt ℝ 2 Q₁ t := (h1 t htI).of_le hn
  have h22 : ContDiffAt ℝ 2 Q₂ t := (h2 t htI).of_le hn
  have h11 : DifferentiableAt ℝ Q₁ t := h12.differentiableAt (by norm_num)
  have h21 : DifferentiableAt ℝ Q₂ t := h22.differentiableAt (by norm_num)
  have hd11 : DifferentiableAt ℝ (deriv Q₁) t :=
    (h12.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd21 : DifferentiableAt ℝ (deriv Q₂) t :=
    (h22.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfun : (fun s ↦ fderiv ℝ (fun u ↦ stmLiteralDaggerL freq s (q s, u)) (deriv q s)) =
      fun s ↦ realTracePairCLM ℂ d ((deriv q s).2 + c • Q₂ s) ((deriv q s).1 - c • Q₁ s) := by
    funext s
    exact fderiv_stmLiteralDaggerL_vel freq s (q s) (deriv q s)
  have hrhs : fderiv ℝ (fun w ↦ stmLiteralDaggerL freq t (w, deriv q t)) (q t) =
      realTracePairCLM ℂ d (-(c • (deriv Q₂ t + c • Q₂ t))) (c • (deriv Q₁ t - c • Q₁ t)) := by
    rw [fderiv_stmLiteralDaggerL_pos, deriv_prod_mat h11 h21]
  change HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ stmLiteralDaggerL freq s (q s, u)) (deriv q s))
      (fderiv ℝ (fun w ↦ stmLiteralDaggerL freq t (w, deriv q t)) (q t)) t ↔ _
  rw [hfun, hrhs]
  have hfst_eq : (fun s ↦ (deriv q s).1) =ᶠ[𝓝 t] deriv Q₁ := by
    filter_upwards [(h12.eventually (by norm_num)).and (h22.eventually (by norm_num))] with s hs
    exact congrArg Prod.fst (deriv_prod_mat (hs.1.differentiableAt (by norm_num))
      (hs.2.differentiableAt (by norm_num)))
  have hsnd_eq : (fun s ↦ (deriv q s).2) =ᶠ[𝓝 t] deriv Q₂ := by
    filter_upwards [(h12.eventually (by norm_num)).and (h22.eventually (by norm_num))] with s hs
    exact congrArg Prod.snd (deriv_prod_mat (hs.1.differentiableAt (by norm_num))
      (hs.2.differentiableAt (by norm_num)))
  have heq : (fun s ↦ realTracePairCLM ℂ d ((deriv q s).2 + c • Q₂ s)
      ((deriv q s).1 - c • Q₁ s)) =ᶠ[𝓝 t]
      fun s ↦ realTracePairCLM ℂ d (deriv Q₂ s + c • Q₂ s) (deriv Q₁ s - c • Q₁ s) := by
    filter_upwards [hfst_eq, hsnd_eq] with s hs1 hs2
    simp [hs1, hs2]
  rw [hasDerivAt_clm_eventuallyEq_iff heq]
  let smC := csmulMatCLM d c
  have hd_pair := hasDerivAt_realTracePairCLM
    (hd21.hasDerivAt.add (smC.hasFDerivAt.comp_hasDerivAt t h21.hasDerivAt))
    (hd11.hasDerivAt.sub (smC.hasFDerivAt.comp_hasDerivAt t h11.hasDerivAt))
  have hc2 : c * c = -((freq ^ 2 : ℝ) : ℂ) := by
    simp only [c]
    calc (Complex.I * (freq : ℂ)) * (Complex.I * (freq : ℂ))
        = (Complex.I ^ 2) * ((freq : ℂ) ^ 2) := by ring
      _ = -((freq ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, Complex.ofReal_pow]; ring
  have h2_id : ∀ V Q : Matrix (Fin d) (Fin d) ℂ,
      -(c • (V + c • Q)) = -(c • V) + ((freq ^ 2 : ℝ) : ℂ) • Q := fun V Q ↦ by
    rw [smul_add, neg_add, smul_smul, hc2, neg_smul, neg_neg]
  have h1_id : ∀ V Q : Matrix (Fin d) (Fin d) ℂ,
      c • (V - c • Q) = c • V + ((freq ^ 2 : ℝ) : ℂ) • Q := fun V Q ↦ by
    rw [smul_sub, smul_smul, hc2, neg_smul, sub_neg_eq_add]
  constructor
  · intro h
    have hu := hasDerivAt_clm_unique hd_pair h
    have hdiff : realTracePairCLM ℂ d
        ((deriv (deriv Q₂) t + c • deriv Q₂ t) - (-(c • (deriv Q₂ t + c • Q₂ t))))
        ((deriv (deriv Q₁) t - c • deriv Q₁ t) - (c • (deriv Q₁ t - c • Q₁ t))) = 0 := by
      apply ContinuousLinearMap.ext
      intro ⟨X₁, X₂⟩
      have hX := congrArg (· (X₁, X₂)) hu
      change RCLike.re ((deriv (deriv Q₂) t + c • deriv Q₂ t) * X₁).trace +
          RCLike.re ((deriv (deriv Q₁) t - c • deriv Q₁ t) * X₂).trace =
        RCLike.re ((-(c • (deriv Q₂ t + c • Q₂ t))) * X₁).trace +
          RCLike.re ((c • (deriv Q₁ t - c • Q₁ t)) * X₂).trace at hX
      rw [realTracePairCLM_apply, zero_apply,
        Matrix.sub_mul (deriv (deriv Q₂) t + c • deriv Q₂ t),
        Matrix.sub_mul (deriv (deriv Q₁) t - c • deriv Q₁ t),
        Matrix.trace_sub, Matrix.trace_sub, map_sub, map_sub]
      linarith
    rw [realTracePairCLM_eq_zero_iff] at hdiff
    rcases hdiff with ⟨h2e, h1e⟩
    rw [h2_id] at h2e
    rw [h1_id] at h1e
    have h1_res : deriv (deriv Q₁) t - (2 * Complex.I * (freq : ℂ)) • deriv Q₁ t -
        ((freq ^ 2 : ℝ) : ℂ) • Q₁ t = 0 := by
      ext i j
      have hij := congrFun (congrFun h1e i) j
      simp only [c, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hij ⊢
      calc
        deriv (deriv Q₁) t i j - 2 * Complex.I * ↑freq * deriv Q₁ t i j -
            ↑(freq ^ 2) * Q₁ t i j
          = deriv (deriv Q₁) t i j - Complex.I * ↑freq * deriv Q₁ t i j -
              (Complex.I * ↑freq * deriv Q₁ t i j + ↑(freq ^ 2) * Q₁ t i j) := by ring
        _ = 0 := hij
    have h2_res : deriv (deriv Q₂) t + (2 * Complex.I * (freq : ℂ)) • deriv Q₂ t -
        ((freq ^ 2 : ℝ) : ℂ) • Q₂ t = 0 := by
      ext i j
      have hij := congrFun (congrFun h2e i) j
      simp only [c, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul] at hij ⊢
      calc
        deriv (deriv Q₂) t i j + 2 * Complex.I * ↑freq * deriv Q₂ t i j -
            ↑(freq ^ 2) * Q₂ t i j
          = deriv (deriv Q₂) t i j + Complex.I * ↑freq * deriv Q₂ t i j -
              (-(Complex.I * ↑freq * deriv Q₂ t i j) + ↑(freq ^ 2) * Q₂ t i j) := by ring
        _ = 0 := hij
    exact ⟨h1_res, h2_res⟩
  · rintro ⟨hQ1, hQ2⟩
    have hrhs_eq :
        realTracePairCLM ℂ d (deriv (deriv Q₂) t + smC (deriv Q₂ t))
          (deriv (deriv Q₁) t - smC (deriv Q₁ t)) =
        realTracePairCLM ℂ d (-(c • (deriv Q₂ t + c • Q₂ t)))
          (c • (deriv Q₁ t - c • Q₁ t)) := by
      have h2_eq : deriv (deriv Q₂) t + smC (deriv Q₂ t) = -(c • (deriv Q₂ t + c • Q₂ t)) := by
        rw [h2_id]
        ext i j
        have hij := congrFun (congrFun hQ2 i) j
        simp only [c, smC, csmulMatCLM_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
        rw [← sub_eq_zero]
        calc
          deriv (deriv Q₂) t i j + Complex.I * ↑freq * deriv Q₂ t i j -
              (-(Complex.I * ↑freq * deriv Q₂ t i j) + ↑(freq ^ 2) * Q₂ t i j)
            = deriv (deriv Q₂) t i j + 2 * Complex.I * ↑freq * deriv Q₂ t i j -
                ↑(freq ^ 2) * Q₂ t i j := by ring
          _ = 0 := hij
      have h1_eq : deriv (deriv Q₁) t - smC (deriv Q₁ t) = c • (deriv Q₁ t - c • Q₁ t) := by
        rw [h1_id]
        ext i j
        have hij := congrFun (congrFun hQ1 i) j
        simp only [c, smC, csmulMatCLM_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
        rw [← sub_eq_zero]
        calc
          deriv (deriv Q₁) t i j - Complex.I * ↑freq * deriv Q₁ t i j -
              (Complex.I * ↑freq * deriv Q₁ t i j + ↑(freq ^ 2) * Q₁ t i j)
            = deriv (deriv Q₁) t i j - 2 * Complex.I * ↑freq * deriv Q₁ t i j -
                ↑(freq ^ 2) * Q₁ t i j := by ring
          _ = 0 := hij
      rw [h2_eq, h1_eq]
    rw [← hrhs_eq]
    exact hd_pair

end STMUnifiedAction

end Papers.arxiv_2603_05018

end
