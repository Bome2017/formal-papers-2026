module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Bouquet--Hagel System and Tube Integrability

Formalization of Section 2 of Johannes Hagel, *Algebraic Detection of Tube Rupture via a Cubic
Discriminant Criterion* (`arXiv:2601.10736v1`, `paper4.tex`,
lines 135--273), covering the nonautonomous Bouquet--Hagel second-order integrable oscillator,
the master derivative identity along solutions, the exact invariance theorem, the cosine phase
reduction, and the general definition and non-degenerate witnesses of tube integrability.

## Main declarations

- **Nonautonomous second-order ODEs and tube integrability**:
  `Papers.arxiv_2601_10736.Dynamics.IsSecondOrderSol`,
  `Papers.arxiv_2601_10736.Dynamics.isSecondOrderSol_def`,
  `Papers.arxiv_2601_10736.Dynamics.isSecondOrderSol_iff`,
  `Papers.arxiv_2601_10736.Dynamics.IsGlobalSecondOrderSol`,
  `Papers.arxiv_2601_10736.Dynamics.isGlobalSecondOrderSol_def`,
  `Papers.arxiv_2601_10736.Dynamics.isGlobalSecondOrderSol_iff`,
  `Papers.arxiv_2601_10736.Dynamics.isSecondOrderSol_univ_iff_isGlobalSecondOrderSol`,
  `Papers.arxiv_2601_10736.Dynamics.invariantTube`,
  `Papers.arxiv_2601_10736.Dynamics.invariantTube_def`,
  `Papers.arxiv_2601_10736.Dynamics.mem_invariantTube_iff`,
  `Papers.arxiv_2601_10736.Dynamics.IsFirstIntegral`,
  `Papers.arxiv_2601_10736.Dynamics.isFirstIntegral_def`,
  `Papers.arxiv_2601_10736.Dynamics.isFirstIntegral_iff`,
  `Papers.arxiv_2601_10736.Dynamics.IsFirstIntegral.mem_invariantTube`,
  `Papers.arxiv_2601_10736.Dynamics.IsFirstIntegral.mem_invariantTube_global`,
  `Papers.arxiv_2601_10736.Dynamics.IsTimePeriodic`,
  `Papers.arxiv_2601_10736.Dynamics.isTimePeriodic_def`,
  `Papers.arxiv_2601_10736.Dynamics.isTimePeriodic_iff`,
  `Papers.arxiv_2601_10736.Dynamics.mem_invariantTube_add_period_iff`,
  `Papers.arxiv_2601_10736.Dynamics.not_isTimePeriodic_of_unbounded`,
  `Papers.arxiv_2601_10736.Dynamics.IsTubeIntegrable`,
  `Papers.arxiv_2601_10736.Dynamics.isTubeIntegrable_def`,
  `Papers.arxiv_2601_10736.Dynamics.isTubeIntegrable_iff`.
- **The Bouquet--Hagel system and invariance**:
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAccel`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAccel_def`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAccel_apply`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelCoupling`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelCoupling_def`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelCoupling_apply`,
  `Papers.arxiv_2601_10736.Dynamics.hasDerivAt_mul_bouquetHagelCoupling`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAuxResidual`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAuxResidual_def`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAuxResidual_apply`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAlpha1`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAlpha1_def`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAlpha1_apply`,
  `Papers.arxiv_2601_10736.Dynamics.contDiff_bouquetHagelAlpha1`,
  `Papers.arxiv_2601_10736.Dynamics.deriv_bouquetHagelAlpha1`,
  `Papers.arxiv_2601_10736.Dynamics.deriv2_bouquetHagelAlpha1_add_sq_mul`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_def`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_apply`,
  `Papers.arxiv_2601_10736.Dynamics.hasDerivAt_bouquetHagelInvariant_along_sol`,
  `Papers.arxiv_2601_10736.Dynamics.hasDerivAt_bouquetHagelInvariant_coupling`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_deriv_eq_zero_iff`,
  `Papers.arxiv_2601_10736.Dynamics.isFirstIntegral_bouquetHagelInvariant`.
- **Phase reduction, discrepancy counterexample, and intended-domain witnesses**:
  `Papers.arxiv_2601_10736.Dynamics.isSecondOrderSol_cos`,
  `Papers.arxiv_2601_10736.Dynamics.counterexample_bouquetHagel_unconstrained_alpha1`,
  `Papers.arxiv_2601_10736.Dynamics.exists_phase_cos_eq_superposition`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAuxResidual_phase_shift`,
  `Papers.arxiv_2601_10736.Dynamics.exists_phase_bouquetHagelAuxResidual_reduction`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAlpha1_phase_shift`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_phase_shift`,
  `Papers.arxiv_2601_10736.Dynamics.exists_phase_bouquetHagel_reduction`,
  `Papers.arxiv_2601_10736.Dynamics.isFirstIntegral_bouquetHagel_periodic_witness`,
  `Papers.arxiv_2601_10736.Dynamics.isTubeIntegrable_bouquetHagel_one_add_sq`,
  `Papers.arxiv_2601_10736.Dynamics.unbounded_invariantTube_bouquetHagel_one_add_sq`.
- **First-order momentum reduction (Remark 2.5)**:
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumDisc`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumDisc_def`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumDisc_apply`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumBranchPos`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumBranchPos_def`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumBranchPos_apply`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumBranchNeg`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumBranchNeg_def`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumBranchNeg_apply`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_eq_iff_momentumBranch`,
  `Papers.arxiv_2601_10736.Dynamics.firstOrder_reduction_of_bouquetHagelInvariant`.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Section 2,
lines 135--273):
- Equation (1) (lines 140--143) and condition `(S1)` (line 148):
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAccel`,
  `Papers.arxiv_2601_10736.Dynamics.isSecondOrderSol_cos`.
- Condition `(S2)` (line 149): `Papers.arxiv_2601_10736.Dynamics.bouquetHagelCoupling`.
- Condition `(S3)` (line 150) and Eqs. (2)--(3) (lines 176--183):
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAuxResidual`.
- Cosine phase reduction (discussion following Eq. (3), line 184):
  `Papers.arxiv_2601_10736.Dynamics.exists_phase_cos_eq_superposition`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAuxResidual_phase_shift`,
  `Papers.arxiv_2601_10736.Dynamics.exists_phase_bouquetHagelAuxResidual_reduction`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAlpha1_phase_shift`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_phase_shift`,
  `Papers.arxiv_2601_10736.Dynamics.exists_phase_bouquetHagel_reduction`.
- Condition `(S4)` (lines 151--154) and exact invariance:
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAlpha1`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant`,
  `Papers.arxiv_2601_10736.Dynamics.hasDerivAt_bouquetHagelInvariant_along_sol`,
  `Papers.arxiv_2601_10736.Dynamics.hasDerivAt_bouquetHagelInvariant_coupling`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_deriv_eq_zero_iff`,
  `Papers.arxiv_2601_10736.Dynamics.isFirstIntegral_bouquetHagelInvariant`.
- Section 2.1, Eqs. (4)--(6) (lines 190--200), Definition 2.2 (lines 203--220), and Eq. (7)
  (line 215): `Papers.arxiv_2601_10736.Dynamics.IsSecondOrderSol`,
  `Papers.arxiv_2601_10736.Dynamics.IsGlobalSecondOrderSol`,
  `Papers.arxiv_2601_10736.Dynamics.invariantTube`,
  `Papers.arxiv_2601_10736.Dynamics.IsFirstIntegral`,
  `Papers.arxiv_2601_10736.Dynamics.IsTimePeriodic`,
  `Papers.arxiv_2601_10736.Dynamics.IsTubeIntegrable`.
- Remark 2.3 (lines 223--230):
  `Papers.arxiv_2601_10736.Dynamics.mem_invariantTube_add_period_iff`,
  `Papers.arxiv_2601_10736.Dynamics.not_isTimePeriodic_of_unbounded`,
  `Papers.arxiv_2601_10736.Dynamics.isFirstIntegral_bouquetHagel_periodic_witness`.
- Remark 2.4 (lines 231--252):
  `Papers.arxiv_2601_10736.Dynamics.isTubeIntegrable_bouquetHagel_one_add_sq`,
  `Papers.arxiv_2601_10736.Dynamics.unbounded_invariantTube_bouquetHagel_one_add_sq`.
- Remark 2.5 (lines 260--271):
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumDisc`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumBranchPos`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelMomentumBranchNeg`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_eq_iff_momentumBranch`,
  `Papers.arxiv_2601_10736.Dynamics.firstOrder_reduction_of_bouquetHagelInvariant`.

## Source notes

1. **Omitted defining relation for $\alpha_1(t)$ in `(S1)`--`(S4)` (`arXiv:2601.10736v1`,
   Section 2, lines 147--154)**: Condition `(S4)` introduces the coefficient function $\alpha_1(t)$
   without stating the auxiliary relation $\alpha_1(t) = (C_1 \cos(\omega t) + C_2 \sin(\omega t)) /
   2$ (made explicit later in Section 3 for $\omega = 1$, $C_1 = \varepsilon$, $C_2 = 0$). Even if
   $\alpha_1$ is smooth and satisfies $\alpha_1'' + \omega^2 \alpha_1 = 0$, the cross term
   $(\alpha_2''' + 4\omega^2 \alpha_2' - 2 \alpha_1 \alpha_2^{-5/2}) z^2$ in
   `Papers.arxiv_2601_10736.Dynamics.hasDerivAt_bouquetHagelInvariant_along_sol` fails to vanish
   unless $2\alpha_1(t) = C_1 \cos(\omega t) + C_2 \sin(\omega t)$. A compiling counterexample at
   $\omega = 1$, $C_1 = C_2 = 0$, $\alpha_2(t) = 1$, $\alpha_1(t) = \cos t$, $z(t) = -1$ is given
   in `Papers.arxiv_2601_10736.Dynamics.counterexample_bouquetHagel_unconstrained_alpha1`, and the
   sharp theorem using `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAlpha1` is proved in
   `Papers.arxiv_2601_10736.Dynamics.isFirstIntegral_bouquetHagelInvariant`.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

/-! ### 1. Nonautonomous Second-Order ODEs and Tube Integrability -/

/-- A function `z : ℝ → ℝ` solves the nonautonomous second-order ODE `z'' = F(z, z', t)` on
`U ⊆ ℝ`. -/
def IsSecondOrderSol (F : ℝ × ℝ × ℝ → ℝ) (z : ℝ → ℝ) (U : Set ℝ) : Prop :=
  DifferentiableOn ℝ z U ∧ DifferentiableOn ℝ (deriv z) U ∧
    ∀ t ∈ U, deriv (deriv z) t = F (z t, deriv z t, t)

/-- Explicit defining formula for `Dynamics.IsSecondOrderSol`. -/
theorem isSecondOrderSol_def (F : ℝ × ℝ × ℝ → ℝ) (z : ℝ → ℝ) (U : Set ℝ) :
    IsSecondOrderSol F z U =
      (DifferentiableOn ℝ z U ∧ DifferentiableOn ℝ (deriv z) U ∧
        ∀ t ∈ U, deriv (deriv z) t = F (z t, deriv z t, t)) := by
  rfl

@[simp, grind =]
theorem isSecondOrderSol_iff (F : ℝ × ℝ × ℝ → ℝ) (z : ℝ → ℝ) (U : Set ℝ) :
    IsSecondOrderSol F z U ↔
      DifferentiableOn ℝ z U ∧ DifferentiableOn ℝ (deriv z) U ∧
        ∀ t ∈ U, deriv (deriv z) t = F (z t, deriv z t, t) := by
  rfl

/-- A function `z : ℝ → ℝ` solves the nonautonomous second-order ODE `z'' = F(z, z', t)` globally
on `ℝ`. -/
def IsGlobalSecondOrderSol (F : ℝ × ℝ × ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  Differentiable ℝ z ∧ Differentiable ℝ (deriv z) ∧
    ∀ t, deriv (deriv z) t = F (z t, deriv z t, t)

/-- Explicit defining formula for `Dynamics.IsGlobalSecondOrderSol`. -/
theorem isGlobalSecondOrderSol_def (F : ℝ × ℝ × ℝ → ℝ) (z : ℝ → ℝ) :
    IsGlobalSecondOrderSol F z =
      (Differentiable ℝ z ∧ Differentiable ℝ (deriv z) ∧
        ∀ t, deriv (deriv z) t = F (z t, deriv z t, t)) := by
  rfl

@[simp, grind =]
theorem isGlobalSecondOrderSol_iff (F : ℝ × ℝ × ℝ → ℝ) (z : ℝ → ℝ) :
    IsGlobalSecondOrderSol F z ↔
      Differentiable ℝ z ∧ Differentiable ℝ (deriv z) ∧
        ∀ t, deriv (deriv z) t = F (z t, deriv z t, t) := by
  rfl

/-- Solving `z'' = F(z, z', t)` on `Set.univ` is equivalent to being a global solution on `ℝ`. -/
theorem isSecondOrderSol_univ_iff_isGlobalSecondOrderSol (F : ℝ × ℝ × ℝ → ℝ) (z : ℝ → ℝ) :
    IsSecondOrderSol F z Set.univ ↔ IsGlobalSecondOrderSol F z := by
  simp [isSecondOrderSol_iff, isGlobalSecondOrderSol_iff, differentiableOn_univ]

/-- The level set `{(z, p, t) ∈ ℝ³ | I(z, p, t) = K}` in extended phase space. -/
def invariantTube (I : ℝ × ℝ × ℝ → ℝ) (K : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | I q = K}

/-- Explicit defining formula for `Dynamics.invariantTube`. -/
theorem invariantTube_def (I : ℝ × ℝ × ℝ → ℝ) (K : ℝ) :
    invariantTube I K = {q | I q = K} := by
  rfl

@[simp, grind =]
theorem mem_invariantTube_iff (I : ℝ × ℝ × ℝ → ℝ) (K : ℝ) (q : ℝ × ℝ × ℝ) :
    q ∈ invariantTube I K ↔ I q = K := by
  rfl

/-- A smooth function `I(z, p, t)` is a non-degenerate first integral for `z'' = F(z, p, t)` if
`I` depends non-trivially on the momentum variable `p` and remains constant along every solution
defined on an open connected time interval. -/
def IsFirstIntegral (F I : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ I ∧ (∃ z p₁ p₂ t, I (z, p₁, t) ≠ I (z, p₂, t)) ∧
    ∀ (U : Set ℝ), IsOpen U → IsPreconnected U → ∀ z : ℝ → ℝ,
      IsSecondOrderSol F z U → ∀ t₀ ∈ U, ∀ t₁ ∈ U,
        I (z t₁, deriv z t₁, t₁) = I (z t₀, deriv z t₀, t₀)

/-- Explicit defining formula for `Dynamics.IsFirstIntegral`. -/
theorem isFirstIntegral_def (F I : ℝ × ℝ × ℝ → ℝ) :
    IsFirstIntegral F I =
      (ContDiff ℝ ⊤ I ∧ (∃ z p₁ p₂ t, I (z, p₁, t) ≠ I (z, p₂, t)) ∧
        ∀ (U : Set ℝ), IsOpen U → IsPreconnected U → ∀ z : ℝ → ℝ,
          IsSecondOrderSol F z U → ∀ t₀ ∈ U, ∀ t₁ ∈ U,
            I (z t₁, deriv z t₁, t₁) = I (z t₀, deriv z t₀, t₀)) := by
  rfl

@[simp, grind =]
theorem isFirstIntegral_iff (F I : ℝ × ℝ × ℝ → ℝ) :
    IsFirstIntegral F I ↔
      ContDiff ℝ ⊤ I ∧ (∃ z p₁ p₂ t, I (z, p₁, t) ≠ I (z, p₂, t)) ∧
        ∀ (U : Set ℝ), IsOpen U → IsPreconnected U → ∀ z : ℝ → ℝ,
          IsSecondOrderSol F z U → ∀ t₀ ∈ U, ∀ t₁ ∈ U,
            I (z t₁, deriv z t₁, t₁) = I (z t₀, deriv z t₀, t₀) := by
  rfl

/-- Every solution on an open preconnected time domain remains in the invariant level set
determined by its state at any point `t₀ ∈ U`. -/
theorem IsFirstIntegral.mem_invariantTube {F I : ℝ × ℝ × ℝ → ℝ} (hI : IsFirstIntegral F I)
    {U : Set ℝ} (hU : IsOpen U) (hUc : IsPreconnected U) {z : ℝ → ℝ}
    (hz : IsSecondOrderSol F z U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) {t : ℝ} (ht : t ∈ U) :
    (z t, deriv z t, t) ∈ invariantTube I (I (z t₀, deriv z t₀, t₀)) := by
  rw [mem_invariantTube_iff]
  exact hI.2.2 U hU hUc z hz t₀ ht₀ t ht

/-- Global specialization of `Dynamics.IsFirstIntegral.mem_invariantTube` to solutions defined on
all of `ℝ`. -/
theorem IsFirstIntegral.mem_invariantTube_global {F I : ℝ × ℝ × ℝ → ℝ} (hI : IsFirstIntegral F I)
    {z : ℝ → ℝ} (hz : IsGlobalSecondOrderSol F z) (t₀ t : ℝ) :
    (z t, deriv z t, t) ∈ invariantTube I (I (z t₀, deriv z t₀, t₀)) :=
  hI.mem_invariantTube isOpen_univ isPreconnected_univ
    ((isSecondOrderSol_univ_iff_isGlobalSecondOrderSol F z).mpr hz)
    (Set.mem_univ t₀) (Set.mem_univ t)

/-- A function `H(z, p, t)` on extended phase space is time-periodic if there exists a positive
period `T > 0` leaving `H` invariant under `t ↦ t + T`. -/
def IsTimePeriodic (H : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∃ T > 0, ∀ z p t, H (z, p, t + T) = H (z, p, t)

/-- Explicit defining formula for `Dynamics.IsTimePeriodic`. -/
theorem isTimePeriodic_def (H : ℝ × ℝ × ℝ → ℝ) :
    IsTimePeriodic H = (∃ T > 0, ∀ z p t, H (z, p, t + T) = H (z, p, t)) := by
  rfl

@[simp, grind =]
theorem isTimePeriodic_iff (H : ℝ × ℝ × ℝ → ℝ) :
    IsTimePeriodic H ↔ ∃ T > 0, ∀ z p t, H (z, p, t + T) = H (z, p, t) := by
  rfl

/-- If `I` is `T`-periodic in time, then its level set `invariantTube I K` is closed under time
translation by `T`. -/
theorem mem_invariantTube_add_period_iff (I : ℝ × ℝ × ℝ → ℝ) (K T : ℝ)
    (hT : ∀ z p t, I (z, p, t + T) = I (z, p, t)) (z p t : ℝ) :
    (z, p, t + T) ∈ invariantTube I K ↔ (z, p, t) ∈ invariantTube I K := by
  simp [hT]

/-- A function on extended phase space that is continuous and unbounded in `t` along some fixed
`(z₀, p₀)` slice cannot be time-periodic. -/
theorem not_isTimePeriodic_of_unbounded {H : ℝ × ℝ × ℝ → ℝ} (z₀ p₀ : ℝ)
    (hcont : Continuous fun t ↦ H (z₀, p₀, t))
    (hunbdd : ∀ M : ℝ, ∃ t : ℝ, M < |H (z₀, p₀, t)|) : ¬ IsTimePeriodic H := by
  rintro ⟨T, hTpos, hT⟩
  let f : ℝ → ℝ := fun t ↦ H (z₀, p₀, t)
  have hfT : ∀ t, f (t + T) = f t := fun t ↦ hT z₀ p₀ t
  have hf_int : ∀ (k : ℤ) (s : ℝ), f (s + (k : ℝ) * T) = f s := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have harg : s + ((k + 1 : ℕ) : ℝ) * T = (s + (k : ℝ) * T) + T := by
        push_cast; ring
      have harg' : s + (((k : ℤ) + 1 : ℤ) : ℝ) * T = (s + (k : ℝ) * T) + T := by
        simpa using harg
      rw [harg', hfT]
      exact ih s
    | pred k ih =>
      intro s
      have harg : s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * T = (s - T) + ((-(k : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      rw [harg, ih (s - T)]
      have hs : s = (s - T) + T := by ring
      conv_rhs => rw [hs]
      exact (hfT (s - T)).symm
  have hcomp : IsCompact (Set.Icc 0 T) := isCompact_Icc
  have hne : (Set.Icc 0 T).Nonempty := ⟨0, ⟨le_rfl, hTpos.le⟩⟩
  obtain ⟨s₀, _, hs₀⟩ := hcomp.exists_isMaxOn hne hcont.abs.continuousOn
  obtain ⟨t, ht⟩ := hunbdd |f s₀|
  let k : ℤ := ⌊t / T⌋
  let s : ℝ := t - (k : ℝ) * T
  have hs0 : 0 ≤ s := by
    dsimp [s]
    have hk : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
    have hmul := mul_le_mul_of_nonneg_right hk hTpos.le
    rw [div_mul_cancel₀ t hTpos.ne'] at hmul
    linarith
  have hsT : s ≤ T := by
    dsimp [s]
    have hk : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have hmul := mul_lt_mul_of_pos_right hk hTpos
    rw [div_mul_cancel₀ t hTpos.ne'] at hmul
    linarith
  have hft : f t = f s := by
    have hts : t = s + (k : ℝ) * T := by dsimp [s]; ring
    rw [hts]
    exact hf_int k s
  have hle : |f t| ≤ |f s₀| := by
    rw [hft]
    exact hs₀ ⟨hs0, hsT⟩
  exact absurd ht (not_lt.mpr hle)

/-- A second-order ODE `z'' = F(z, p, t)` is tube integrable with invariant `I` if `I` is a smooth
non-degenerate first integral and neither `F` nor `I` is periodic in time. -/
def IsTubeIntegrable (F I : ℝ × ℝ × ℝ → ℝ) : Prop :=
  IsFirstIntegral F I ∧ ¬ IsTimePeriodic F ∧ ¬ IsTimePeriodic I

/-- Explicit defining formula for `Dynamics.IsTubeIntegrable`. -/
theorem isTubeIntegrable_def (F I : ℝ × ℝ × ℝ → ℝ) :
    IsTubeIntegrable F I = (IsFirstIntegral F I ∧ ¬ IsTimePeriodic F ∧ ¬ IsTimePeriodic I) := by
  rfl

@[simp, grind =]
theorem isTubeIntegrable_iff (F I : ℝ × ℝ × ℝ → ℝ) :
    IsTubeIntegrable F I ↔ IsFirstIntegral F I ∧ ¬ IsTimePeriodic F ∧ ¬ IsTimePeriodic I := by
  rfl

/-! ### 2. The Bouquet--Hagel System and Master Derivative Identity -/

/-- Right-hand side `-(ω² z + g(t) z²)` of the nonautonomous quadratic oscillator
`z'' + ω² z + g(t) z² = 0`. -/
def bouquetHagelAccel (ω : ℝ) (g : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun q ↦ -(ω ^ 2 * q.1 + g q.2.2 * q.1 ^ 2)

/-- Explicit defining formula for `Dynamics.bouquetHagelAccel`. -/
theorem bouquetHagelAccel_def (ω : ℝ) (g : ℝ → ℝ) :
    bouquetHagelAccel ω g = fun q ↦ -(ω ^ 2 * q.1 + g q.2.2 * q.1 ^ 2) := by
  rfl

@[simp, grind =]
theorem bouquetHagelAccel_apply (ω : ℝ) (g : ℝ → ℝ) (z p t : ℝ) :
    bouquetHagelAccel ω g (z, p, t) = -(ω ^ 2 * z + g t * z ^ 2) := by
  rfl

/-- Coupling coefficient `g(t) = α₂(t)^(-5/2)` in the Bouquet--Hagel system. -/
noncomputable def bouquetHagelCoupling (α₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (α₂ t) ^ (-(5 / 2 : ℝ))

/-- Explicit defining formula for `Dynamics.bouquetHagelCoupling`. -/
theorem bouquetHagelCoupling_def (α₂ : ℝ → ℝ) (t : ℝ) :
    bouquetHagelCoupling α₂ t = (α₂ t) ^ (-(5 / 2 : ℝ)) := by
  rfl

@[simp, grind =]
theorem bouquetHagelCoupling_apply (α₂ : ℝ → ℝ) (t : ℝ) :
    bouquetHagelCoupling α₂ t = (α₂ t) ^ (-(5 / 2 : ℝ)) := by
  rfl

/-- Derivative identity `(2 / 3 * α₂(s) * α₂(s)^(-5/2))' = -α₂'(t) * α₂(t)^(-5/2)` wherever
`0 < α₂(t)` and `α₂` is differentiable at `t`. -/
theorem hasDerivAt_mul_bouquetHagelCoupling {α₂ : ℝ → ℝ} {t : ℝ} (hpos : 0 < α₂ t)
    (hdiff : DifferentiableAt ℝ α₂ t) :
    HasDerivAt (fun s ↦ (2 / 3 : ℝ) * α₂ s * bouquetHagelCoupling α₂ s)
      (-deriv α₂ t * bouquetHagelCoupling α₂ t) t := by
  have hne : α₂ t ≠ 0 := hpos.ne'
  have h₁ : HasDerivAt α₂ (deriv α₂ t) t := hdiff.hasDerivAt
  have h₂ : HasDerivAt (fun s ↦ (α₂ s) ^ (-(5 / 2 : ℝ)))
      ((-(5 / 2 : ℝ) * (α₂ t) ^ (-(5 / 2 : ℝ) - 1)) * deriv α₂ t) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hne)).comp t h₁
  have hprod : HasDerivAt (fun s ↦ (2 / 3 : ℝ) * (α₂ s * (α₂ s) ^ (-(5 / 2 : ℝ))))
      ((2 / 3 : ℝ) * (deriv α₂ t * (α₂ t) ^ (-(5 / 2 : ℝ)) +
        α₂ t * ((-(5 / 2 : ℝ) * (α₂ t) ^ (-(5 / 2 : ℝ) - 1)) * deriv α₂ t))) t :=
    (h₁.mul h₂).const_mul (2 / 3 : ℝ)
  have hpow : α₂ t * (α₂ t) ^ (-(5 / 2 : ℝ) - 1) = (α₂ t) ^ (-(5 / 2 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one (α₂ t)]
    rw [← Real.rpow_add hpos]
    ring_nf
  convert hprod using 1
  · ext s
    simp only [bouquetHagelCoupling_apply, mul_assoc]
  · simp only [bouquetHagelCoupling_apply]
    calc
      -deriv α₂ t * (α₂ t) ^ (-(5 / 2 : ℝ))
          = (2 / 3 : ℝ) * (deriv α₂ t * (α₂ t) ^ (-(5 / 2 : ℝ)) +
              -(5 / 2 : ℝ) * (α₂ t * (α₂ t) ^ (-(5 / 2 : ℝ) - 1)) * deriv α₂ t) := by
            rw [hpow]; ring
      _ = (2 / 3 : ℝ) * (deriv α₂ t * (α₂ t) ^ (-(5 / 2 : ℝ)) +
            α₂ t * ((-(5 / 2 : ℝ) * (α₂ t) ^ (-(5 / 2 : ℝ) - 1)) * deriv α₂ t)) := by
            ring

/-- Residual of the third-order auxiliary equation
`α₂''' + 4 ω² α₂' - (C₁ cos(ω t) + C₂ sin(ω t)) α₂^(-5/2)`. -/
noncomputable def bouquetHagelAuxResidual (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv^[3] α₂ t + 4 * ω ^ 2 * deriv α₂ t -
    (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-(5 / 2 : ℝ))

/-- Explicit defining formula for `Dynamics.bouquetHagelAuxResidual`. -/
theorem bouquetHagelAuxResidual_def (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) (t : ℝ) :
    bouquetHagelAuxResidual ω C₁ C₂ α₂ t =
      deriv^[3] α₂ t + 4 * ω ^ 2 * deriv α₂ t -
        (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-(5 / 2 : ℝ)) := by
  rfl

@[simp, grind =]
theorem bouquetHagelAuxResidual_apply (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) (t : ℝ) :
    bouquetHagelAuxResidual ω C₁ C₂ α₂ t =
      deriv^[3] α₂ t + 4 * ω ^ 2 * deriv α₂ t -
        (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-(5 / 2 : ℝ)) := by
  rfl

/-- Canonical linear-term coefficient `α₁(t) = (C₁ cos(ω t) + C₂ sin(ω t)) / 2` completing the
Bouquet--Hagel system. -/
noncomputable def bouquetHagelAlpha1 (ω C₁ C₂ : ℝ) (t : ℝ) : ℝ :=
  (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) / 2

/-- Explicit defining formula for `Dynamics.bouquetHagelAlpha1`. -/
theorem bouquetHagelAlpha1_def (ω C₁ C₂ t : ℝ) :
    bouquetHagelAlpha1 ω C₁ C₂ t = (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) / 2 := by
  rfl

@[simp, grind =]
theorem bouquetHagelAlpha1_apply (ω C₁ C₂ t : ℝ) :
    bouquetHagelAlpha1 ω C₁ C₂ t = (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) / 2 := by
  rfl

private theorem hasDerivAt_bouquetHagelAlpha1 (ω C₁ C₂ t : ℝ) :
    HasDerivAt (bouquetHagelAlpha1 ω C₁ C₂)
      (ω * (C₂ * Real.cos (ω * t) - C₁ * Real.sin (ω * t)) / 2) t := by
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hωt
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hωt
  have hsum : HasDerivAt (fun s ↦ C₁ * Real.cos (ω * s) + C₂ * Real.sin (ω * s))
      (C₁ * (-Real.sin (ω * t) * ω) + C₂ * (Real.cos (ω * t) * ω)) t :=
    (hcos.const_mul C₁).add (hsin.const_mul C₂)
  convert hsum.div_const 2 using 1
  · ext s; simp [bouquetHagelAlpha1_apply]
  · ring

/-- Smoothness of `Dynamics.bouquetHagelAlpha1`. -/
theorem contDiff_bouquetHagelAlpha1 (ω C₁ C₂ : ℝ) :
    ContDiff ℝ ⊤ (bouquetHagelAlpha1 ω C₁ C₂) := by
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ ω * t) := contDiff_const.mul contDiff_id
  have hcos : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (ω * t)) := Real.contDiff_cos.comp hlin
  have hsin : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sin (ω * t)) := Real.contDiff_sin.comp hlin
  have hcomb : ContDiff ℝ ⊤ (fun t : ℝ ↦ (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) / 2) :=
    ((contDiff_const.mul hcos).add (contDiff_const.mul hsin)).div_const 2
  have heq : bouquetHagelAlpha1 ω C₁ C₂ =
      fun t ↦ (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) / 2 :=
    funext fun t ↦ bouquetHagelAlpha1_apply ω C₁ C₂ t
  rw [heq]
  exact hcomb

/-- First derivative of `Dynamics.bouquetHagelAlpha1`. -/
theorem deriv_bouquetHagelAlpha1 (ω C₁ C₂ t : ℝ) :
    deriv (bouquetHagelAlpha1 ω C₁ C₂) t =
      ω * (C₂ * Real.cos (ω * t) - C₁ * Real.sin (ω * t)) / 2 :=
  (hasDerivAt_bouquetHagelAlpha1 ω C₁ C₂ t).deriv

/-- `Dynamics.bouquetHagelAlpha1` solves the harmonic oscillator equation `α₁'' + ω² α₁ = 0`. -/
theorem deriv2_bouquetHagelAlpha1_add_sq_mul (ω C₁ C₂ t : ℝ) :
    deriv^[2] (bouquetHagelAlpha1 ω C₁ C₂) t + ω ^ 2 * bouquetHagelAlpha1 ω C₁ C₂ t = 0 := by
  have hd : deriv (bouquetHagelAlpha1 ω C₁ C₂) =
      fun s ↦ ω * (C₂ * Real.cos (ω * s) - C₁ * Real.sin (ω * s)) / 2 := by
    ext s
    exact deriv_bouquetHagelAlpha1 ω C₁ C₂ s
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hωt
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hωt
  have hdiff : HasDerivAt (fun s : ℝ ↦ ω * (C₂ * Real.cos (ω * s) - C₁ * Real.sin (ω * s)) / 2)
      (ω * (C₂ * (-Real.sin (ω * t) * ω) - C₁ * (Real.cos (ω * t) * ω)) / 2) t :=
    (((hcos.const_mul C₂).sub (hsin.const_mul C₁)).const_mul ω).div_const 2
  have h2 : deriv^[2] (bouquetHagelAlpha1 ω C₁ C₂) t =
      ω * (C₂ * (-Real.sin (ω * t) * ω) - C₁ * (Real.cos (ω * t) * ω)) / 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd]
    exact hdiff.deriv
  rw [h2, bouquetHagelAlpha1_apply]
  ring

/-- The Bouquet--Hagel cubic-in-`z`, quadratic-in-`p` invariant candidate
`I(z, p, t) = α₂(t) p² - α₂'(t) z p + α₁(t) p + (ω² α₂(t) + α₂''(t)/2) z² - α₁'(t) z
+ 2/3 α₂(t) g(t) z³`. -/
noncomputable def bouquetHagelInvariant (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun q ↦ α₂ q.2.2 * q.2.1 ^ 2 - deriv α₂ q.2.2 * q.1 * q.2.1 + α₁ q.2.2 * q.2.1 +
    (ω ^ 2 * α₂ q.2.2 + (1 / 2 : ℝ) * deriv^[2] α₂ q.2.2) * q.1 ^ 2 -
    deriv α₁ q.2.2 * q.1 + (2 / 3 : ℝ) * α₂ q.2.2 * g q.2.2 * q.1 ^ 3

/-- Explicit defining formula for `Dynamics.bouquetHagelInvariant`. -/
theorem bouquetHagelInvariant_def (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) :
    bouquetHagelInvariant ω α₁ α₂ g = fun q ↦
      α₂ q.2.2 * q.2.1 ^ 2 - deriv α₂ q.2.2 * q.1 * q.2.1 + α₁ q.2.2 * q.2.1 +
        (ω ^ 2 * α₂ q.2.2 + (1 / 2 : ℝ) * deriv^[2] α₂ q.2.2) * q.1 ^ 2 -
        deriv α₁ q.2.2 * q.1 + (2 / 3 : ℝ) * α₂ q.2.2 * g q.2.2 * q.1 ^ 3 := by
  rfl

@[simp, grind =]
theorem bouquetHagelInvariant_apply (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (z p t : ℝ) :
    bouquetHagelInvariant ω α₁ α₂ g (z, p, t) =
      α₂ t * p ^ 2 - deriv α₂ t * z * p + α₁ t * p +
        (ω ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv^[2] α₂ t) * z ^ 2 -
        deriv α₁ t * z + (2 / 3 : ℝ) * α₂ t * g t * z ^ 3 := by
  rfl

/-- Master derivative identity along any local solution point `t` of `z'' + ω² z + g(t) z² = 0`
for arbitrary regular coefficient functions `α₁, α₂, g`. -/
theorem hasDerivAt_bouquetHagelInvariant_along_sol (ω t : ℝ) {α₁ α₂ g z : ℝ → ℝ}
    (hα₂ : ContDiff ℝ 3 α₂) (hα₁ : ContDiff ℝ 2 α₁)
    (hα₂g : DifferentiableAt ℝ (fun s ↦ α₂ s * g s) t)
    (hz : DifferentiableAt ℝ z t) (hz' : DifferentiableAt ℝ (deriv z) t)
    (hode : deriv (deriv z) t = -(ω ^ 2 * z t + g t * (z t) ^ 2)) :
    HasDerivAt (fun s ↦ bouquetHagelInvariant ω α₁ α₂ g (z s, deriv z s, s))
      (((2 / 3 : ℝ) * deriv (fun s ↦ α₂ s * g s) t + deriv α₂ t * g t) * (z t) ^ 3 +
        (1 / 2 : ℝ) * (deriv^[3] α₂ t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t) * (z t) ^ 2 -
        (deriv^[2] α₁ t + ω ^ 2 * α₁ t) * z t) t := by
  let p : ℝ → ℝ := deriv z
  have hd_α₂ : Differentiable ℝ α₂ :=
    (contDiff_one_iff_deriv.mp (hα₂.of_le (by norm_num))).1
  have hd_dα₂ : Differentiable ℝ (deriv α₂) :=
    (contDiff_one_iff_deriv.mp ((hα₂.of_le (by norm_num)).iterate_deriv' 1 1)).1
  have hd_d2α₂ : Differentiable ℝ (deriv^[2] α₂) :=
    (contDiff_one_iff_deriv.mp ((hα₂.of_le (by norm_num)).iterate_deriv' 1 2)).1
  have hd_α₁ : Differentiable ℝ α₁ :=
    (contDiff_one_iff_deriv.mp (hα₁.of_le (by norm_num))).1
  have hd_dα₁ : Differentiable ℝ (deriv α₁) :=
    (contDiff_one_iff_deriv.mp ((hα₁.of_le (by norm_num)).iterate_deriv' 1 1)).1
  have hα₂_0 : HasDerivAt α₂ (deriv α₂ t) t := (hd_α₂ t).hasDerivAt
  have hα₂_1 : HasDerivAt (deriv α₂) (deriv^[2] α₂ t) t := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hd_dα₂ t).hasDerivAt
  have hα₂_2 : HasDerivAt (deriv^[2] α₂) (deriv^[3] α₂ t) t := by
    rw [Function.iterate_succ_apply']
    exact (hd_d2α₂ t).hasDerivAt
  have hα₁_0 : HasDerivAt α₁ (deriv α₁ t) t := (hd_α₁ t).hasDerivAt
  have hα₁_1 : HasDerivAt (deriv α₁) (deriv^[2] α₁ t) t := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hd_dα₁ t).hasDerivAt
  have hz0 : HasDerivAt z (p t) t := hz.hasDerivAt
  have hp0 : HasDerivAt p (-(ω ^ 2 * z t + g t * (z t) ^ 2)) t := by
    simpa [p, hode] using hz'.hasDerivAt
  have ht1 : HasDerivAt (fun s ↦ α₂ s * (p s) ^ 2)
      (deriv α₂ t * (p t) ^ 2 +
        α₂ t * (2 * (p t) ^ (2 - 1) * (-(ω ^ 2 * z t + g t * (z t) ^ 2)))) t :=
    hα₂_0.mul (hp0.pow 2)
  have ht2 : HasDerivAt (fun s ↦ deriv α₂ s * z s * p s)
      ((deriv^[2] α₂ t * z t + deriv α₂ t * p t) * p t +
        deriv α₂ t * z t * (-(ω ^ 2 * z t + g t * (z t) ^ 2))) t :=
    (hα₂_1.mul hz0).mul hp0
  have ht3 : HasDerivAt (fun s ↦ α₁ s * p s)
      (deriv α₁ t * p t + α₁ t * (-(ω ^ 2 * z t + g t * (z t) ^ 2))) t :=
    hα₁_0.mul hp0
  have hcoeff4 : HasDerivAt (fun s ↦ ω ^ 2 * α₂ s + (1 / 2 : ℝ) * deriv^[2] α₂ s)
      (ω ^ 2 * deriv α₂ t + (1 / 2 : ℝ) * deriv^[3] α₂ t) t :=
    (hα₂_0.const_mul (ω ^ 2)).add (hα₂_2.const_mul (1 / 2 : ℝ))
  have ht4 : HasDerivAt (fun s ↦ (ω ^ 2 * α₂ s + (1 / 2 : ℝ) * deriv^[2] α₂ s) * (z s) ^ 2)
      ((ω ^ 2 * deriv α₂ t + (1 / 2 : ℝ) * deriv^[3] α₂ t) * (z t) ^ 2 +
        (ω ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv^[2] α₂ t) * (2 * (z t) ^ (2 - 1) * p t)) t :=
    hcoeff4.mul (hz0.pow 2)
  have ht5 : HasDerivAt (fun s ↦ deriv α₁ s * z s)
      (deriv^[2] α₁ t * z t + deriv α₁ t * p t) t :=
    hα₁_1.mul hz0
  have hα₂g0 : HasDerivAt (fun s ↦ (2 / 3 : ℝ) * (α₂ s * g s))
      ((2 / 3 : ℝ) * deriv (fun s ↦ α₂ s * g s) t) t :=
    hα₂g.hasDerivAt.const_mul (2 / 3 : ℝ)
  have ht6 : HasDerivAt (fun s ↦ (2 / 3 : ℝ) * (α₂ s * g s) * (z s) ^ 3)
      ((2 / 3 : ℝ) * deriv (fun s ↦ α₂ s * g s) t * (z t) ^ 3 +
        (2 / 3 : ℝ) * (α₂ t * g t) * (3 * (z t) ^ (3 - 1) * p t)) t :=
    hα₂g0.mul (hz0.pow 3)
  have htot := (((((ht1.sub ht2).add ht3).add ht4).sub ht5).add ht6)
  convert htot using 1
  · ext s
    simp only [bouquetHagelInvariant_apply, p, Pi.add_apply, Pi.sub_apply]
    ring
  · simp only [Nat.reduceSub, pow_one]
    ring

/-- Specialization of the master derivative identity to `g = bouquetHagelCoupling α₂` and
`α₁ = bouquetHagelAlpha1 ω C₁ C₂`, reducing the time derivative along a solution to
`(1 / 2) * bouquetHagelAuxResidual ω C₁ C₂ α₂ t * z(t)²`. -/
theorem hasDerivAt_bouquetHagelInvariant_coupling (ω C₁ C₂ t : ℝ) {α₂ z : ℝ → ℝ}
    (hα₂ : ContDiff ℝ 3 α₂) (hpos : 0 < α₂ t)
    (hz : DifferentiableAt ℝ z t) (hz' : DifferentiableAt ℝ (deriv z) t)
    (hode : deriv (deriv z) t = -(ω ^ 2 * z t + bouquetHagelCoupling α₂ t * (z t) ^ 2)) :
    HasDerivAt
      (fun s ↦ bouquetHagelInvariant ω (bouquetHagelAlpha1 ω C₁ C₂) α₂
        (bouquetHagelCoupling α₂) (z s, deriv z s, s))
      ((1 / 2 : ℝ) * bouquetHagelAuxResidual ω C₁ C₂ α₂ t * (z t) ^ 2) t := by
  have hd_α₂ : DifferentiableAt ℝ α₂ t :=
    ((contDiff_one_iff_deriv.mp (hα₂.of_le (by norm_num))).1 t)
  have hmul_raw := hasDerivAt_mul_bouquetHagelCoupling hpos hd_α₂
  have hmul : HasDerivAt (fun s ↦ α₂ s * bouquetHagelCoupling α₂ s)
      (-(3 / 2 : ℝ) * deriv α₂ t * bouquetHagelCoupling α₂ t) t := by
    have hscaled := hmul_raw.const_mul (3 / 2 : ℝ)
    convert hscaled using 1
    · ext s; ring
    · ring
  have hα₁ : ContDiff ℝ 2 (bouquetHagelAlpha1 ω C₁ C₂) :=
    (contDiff_bouquetHagelAlpha1 ω C₁ C₂).of_le le_top
  have hmaster := hasDerivAt_bouquetHagelInvariant_along_sol ω t hα₂ hα₁
    hmul.differentiableAt hz hz' hode
  have hderiv_mul : deriv (fun s ↦ α₂ s * bouquetHagelCoupling α₂ s) t =
      -(3 / 2 : ℝ) * deriv α₂ t * bouquetHagelCoupling α₂ t :=
    hmul.deriv
  have hα₁_eq := deriv2_bouquetHagelAlpha1_add_sq_mul ω C₁ C₂ t
  convert hmaster using 1
  rw [hderiv_mul, hα₁_eq, bouquetHagelAuxResidual_apply, bouquetHagelAlpha1_apply,
    bouquetHagelCoupling_apply]
  ring

/-- Vanishing of the invariant drift coefficient along local solutions holds for all `z₀ : ℝ`
precisely when `α₁ t = bouquetHagelAlpha1 ω C₁ C₂ t` and `α₁''(t) + ω² α₁(t) = 0`, provided `α₂`
solves `(S3)` and `0 < α₂ t`. -/
theorem bouquetHagelInvariant_deriv_eq_zero_iff (ω C₁ C₂ t : ℝ) {α₁ α₂ : ℝ → ℝ}
    (hpos : 0 < α₂ t) (hres : bouquetHagelAuxResidual ω C₁ C₂ α₂ t = 0) :
    (∀ z₀ : ℝ,
      ((1 / 2 : ℝ) * (deriv^[3] α₂ t + 4 * ω ^ 2 * deriv α₂ t -
        2 * α₁ t * bouquetHagelCoupling α₂ t) * z₀ ^ 2 -
        (deriv^[2] α₁ t + ω ^ 2 * α₁ t) * z₀) = 0) ↔
    (α₁ t = bouquetHagelAlpha1 ω C₁ C₂ t ∧ deriv^[2] α₁ t + ω ^ 2 * α₁ t = 0) := by
  constructor
  · intro hz
    have h1 := hz 1
    have hm1 := hz (-1)
    simp only [one_pow, mul_one, neg_sq, mul_neg] at h1 hm1
    have hlin : deriv^[2] α₁ t + ω ^ 2 * α₁ t = 0 := by linarith
    have hquad : deriv^[3] α₂ t + 4 * ω ^ 2 * deriv α₂ t -
        2 * α₁ t * bouquetHagelCoupling α₂ t = 0 := by linarith
    have hpow_ne : (α₂ t) ^ (-(5 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    rw [bouquetHagelAuxResidual_apply] at hres
    rw [bouquetHagelCoupling_apply] at hquad
    have hdiff : (2 * α₁ t - (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t))) *
        (α₂ t) ^ (-(5 / 2 : ℝ)) = 0 := by linarith
    have hfac : 2 * α₁ t - (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hpow_ne
    refine ⟨?_, hlin⟩
    rw [bouquetHagelAlpha1_apply]
    linarith
  · rintro ⟨hα₁_eq, hlin⟩ z₀
    rw [bouquetHagelAuxResidual_apply] at hres
    rw [hlin, hα₁_eq, bouquetHagelAlpha1_apply, bouquetHagelCoupling_apply]
    have h3 : deriv^[3] α₂ t + 4 * ω ^ 2 * deriv α₂ t =
        (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * (α₂ t) ^ (-(5 / 2 : ℝ)) := by
      linarith
    calc
      (1 / 2 : ℝ) * (deriv^[3] α₂ t + 4 * ω ^ 2 * deriv α₂ t -
          2 * ((C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) / 2) *
            (α₂ t) ^ (-(5 / 2 : ℝ))) * z₀ ^ 2 - 0 * z₀
          = (1 / 2 : ℝ) * ((C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) *
              (α₂ t) ^ (-(5 / 2 : ℝ)) -
              2 * ((C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) / 2) *
                (α₂ t) ^ (-(5 / 2 : ℝ))) * z₀ ^ 2 - 0 * z₀ := by rw [h3]
      _ = 0 := by ring

/-- Exact Bouquet--Hagel invariance theorem: if `α₂` is smooth and strictly positive everywhere and
solves the auxiliary equation `(S3)`, then `bouquetHagelInvariant` is a smooth non-degenerate
first integral of the physical equation `(S1)` with coupling `g = α₂^(-5/2)`. -/
theorem isFirstIntegral_bouquetHagelInvariant (ω C₁ C₂ : ℝ) {α₂ : ℝ → ℝ}
    (hα₂ : ContDiff ℝ ⊤ α₂) (hpos : ∀ t, 0 < α₂ t)
    (hres : ∀ t, bouquetHagelAuxResidual ω C₁ C₂ α₂ t = 0) :
    IsFirstIntegral (bouquetHagelAccel ω (bouquetHagelCoupling α₂))
      (bouquetHagelInvariant ω (bouquetHagelAlpha1 ω C₁ C₂) α₂ (bouquetHagelCoupling α₂)) := by
  let α₁ := bouquetHagelAlpha1 ω C₁ C₂
  let g := bouquetHagelCoupling α₂
  let I := bouquetHagelInvariant ω α₁ α₂ g
  have hα₂_3 : ContDiff ℝ 3 α₂ := hα₂.of_le le_top
  have hI_smooth : ContDiff ℝ ⊤ I := by
    have hq1 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.1) := contDiff_fst
    have hq21 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
    have hq22 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := contDiff_snd.comp contDiff_snd
    have hα₁_top : ContDiff ℝ ⊤ α₁ := contDiff_bouquetHagelAlpha1 ω C₁ C₂
    have hdα₁_top : ContDiff ℝ ⊤ (deriv α₁) := hα₁_top.deriv'
    have hdα₂_top : ContDiff ℝ ⊤ (deriv α₂) := hα₂.deriv'
    have hd2α₂_top : ContDiff ℝ ⊤ (deriv^[2] α₂) := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      exact hdα₂_top.deriv'
    have hg_top : ContDiff ℝ ⊤ g := hα₂.rpow_const_of_ne (fun t ↦ (hpos t).ne')
    have h1 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ α₂ q.2.2 * q.2.1 ^ 2) :=
      (hα₂.comp hq22).mul (hq21.pow 2)
    have h2 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ deriv α₂ q.2.2 * q.1 * q.2.1) :=
      ((hdα₂_top.comp hq22).mul hq1).mul hq21
    have h3 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ α₁ q.2.2 * q.2.1) :=
      (hα₁_top.comp hq22).mul hq21
    have h4 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦
        (ω ^ 2 * α₂ q.2.2 + (1 / 2 : ℝ) * deriv^[2] α₂ q.2.2) * q.1 ^ 2) :=
      ((contDiff_const.mul (hα₂.comp hq22)).add
        (contDiff_const.mul (hd2α₂_top.comp hq22))).mul (hq1.pow 2)
    have h5 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ deriv α₁ q.2.2 * q.1) :=
      (hdα₁_top.comp hq22).mul hq1
    have h6 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ (2 / 3 : ℝ) * α₂ q.2.2 * g q.2.2 * q.1 ^ 3) :=
      (((contDiff_const.mul (hα₂.comp hq22)).mul (hg_top.comp hq22))).mul (hq1.pow 3)
    have hsum := ((((h1.sub h2).add h3).add h4).sub h5).add h6
    dsimp only [I]
    rw [bouquetHagelInvariant_def]
    exact hsum
  have hnondeg : ∃ z p₁ p₂ t, I (z, p₁, t) ≠ I (z, p₂, t) := by
    by_cases h01 : α₂ 0 + α₁ 0 = 0
    · refine ⟨0, 0, -1, 0, ?_⟩
      simp only [I, bouquetHagelInvariant_apply, ne_eq]
      intro heq
      have hpos0 : 0 < α₂ 0 := hpos 0
      linarith
    · refine ⟨0, 0, 1, 0, ?_⟩
      simp only [I, bouquetHagelInvariant_apply, ne_eq]
      intro heq
      apply h01
      linarith
  refine ⟨hI_smooth, hnondeg, ?_⟩
  intro U hU hUc z hz t₀ ht₀ t₁ ht₁
  let φ : ℝ → ℝ := fun s ↦ I (z s, deriv z s, s)
  have hφ_deriv : ∀ t ∈ U, HasDerivAt φ 0 t := by
    intro t ht
    have hzt : DifferentiableAt ℝ z t := (hz.1 t ht).differentiableAt (hU.mem_nhds ht)
    have hz't : DifferentiableAt ℝ (deriv z) t := (hz.2.1 t ht).differentiableAt (hU.mem_nhds ht)
    have hode : deriv (deriv z) t = -(ω ^ 2 * z t + bouquetHagelCoupling α₂ t * (z t) ^ 2) := by
      simpa [g, bouquetHagelAccel_apply] using hz.2.2 t ht
    have hd := hasDerivAt_bouquetHagelInvariant_coupling ω C₁ C₂ t hα₂_3 (hpos t) hzt hz't hode
    rw [hres t] at hd
    simpa [φ, I, α₁, g] using hd
  have hφ_diff : DifferentiableOn ℝ φ U :=
    fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt
  have hφ_zero : U.EqOn (deriv φ) 0 := fun t ht ↦ (hφ_deriv t ht).deriv
  exact hU.is_const_of_deriv_eq_zero hUc hφ_diff hφ_zero ht₁ ht₀

/-! ### 3. Discrepancy Counterexample, Phase Reduction, and Tube Witnesses -/

/-- Counterexample showing that if `α₁` is left unconstrained by `(S1)`--`(S4)` (even if `α₁` is
smooth and solves `α₁'' + ω² α₁ = 0`), then `bouquetHagelInvariant` need not remain constant along
a global solution when `α₂` solves `(S3)`. -/
theorem counterexample_bouquetHagel_unconstrained_alpha1 :
    let α₂ : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := bouquetHagelCoupling α₂
    let α₁ : ℝ → ℝ := Real.cos
    let z : ℝ → ℝ := fun _ ↦ -1
    ContDiff ℝ ⊤ α₂ ∧ (∀ t, 0 < α₂ t) ∧ (∀ t, bouquetHagelAuxResidual 1 0 0 α₂ t = 0) ∧
      ContDiff ℝ ⊤ α₁ ∧ (∀ t, deriv^[2] α₁ t + 1 ^ 2 * α₁ t = 0) ∧
      IsGlobalSecondOrderSol (bouquetHagelAccel 1 g) z ∧
      bouquetHagelInvariant 1 α₁ α₂ g (z 0, deriv z 0, 0) ≠
        bouquetHagelInvariant 1 α₁ α₂ g (z (Real.pi / 2), deriv z (Real.pi / 2), Real.pi / 2) := by
  dsimp only
  have hα₂ : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hpos : ∀ t : ℝ, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have hd_α₂ : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    ext t; exact deriv_const t (1 : ℝ)
  have hd2_α₂ : deriv^[2] (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd_α₂, deriv_zero]
  have hd3_α₂ : deriv^[3] (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    rw [Function.iterate_succ_apply', hd2_α₂, deriv_zero]
  have hres : ∀ t, bouquetHagelAuxResidual 1 0 0 (fun _ ↦ 1) t = 0 := by
    intro t
    simp [bouquetHagelAuxResidual_apply, hd_α₂, hd3_α₂]
  have hα₁_smooth : ContDiff ℝ ⊤ Real.cos := Real.contDiff_cos
  have hα₁_ode : ∀ t : ℝ, deriv^[2] Real.cos t + 1 ^ 2 * Real.cos t = 0 := by
    intro t
    have hd_cos : deriv Real.cos = fun s ↦ -Real.sin s := by
      ext s
      exact Real.deriv_cos
    have hd2_cos : deriv^[2] Real.cos t = -Real.cos t := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hd_cos]
      exact (Real.hasDerivAt_sin t).neg.deriv
    rw [hd2_cos]
    ring
  have hsol : IsGlobalSecondOrderSol (bouquetHagelAccel 1 (bouquetHagelCoupling (fun _ ↦ 1)))
      (fun _ : ℝ ↦ (-1 : ℝ)) := by
    refine ⟨differentiable_const (-1), ?_, ?_⟩
    · have hdz : deriv (fun _ : ℝ ↦ (-1 : ℝ)) = 0 := by
        ext t; exact deriv_const t (-1 : ℝ)
      rw [hdz]
      exact differentiable_const 0
    · intro t
      have hdz : deriv (fun _ : ℝ ↦ (-1 : ℝ)) = 0 := by
        ext s; exact deriv_const s (-1 : ℝ)
      rw [hdz]
      simp [bouquetHagelAccel_apply, bouquetHagelCoupling_apply]
  have hne : bouquetHagelInvariant 1 Real.cos (fun _ : ℝ ↦ (1 : ℝ))
      (bouquetHagelCoupling (fun _ : ℝ ↦ (1 : ℝ)))
      (-1, deriv (fun _ : ℝ ↦ (-1 : ℝ)) 0, 0) ≠
      bouquetHagelInvariant 1 Real.cos (fun _ : ℝ ↦ (1 : ℝ))
        (bouquetHagelCoupling (fun _ : ℝ ↦ (1 : ℝ)))
        (-1, deriv (fun _ : ℝ ↦ (-1 : ℝ)) (Real.pi / 2), Real.pi / 2) := by
    have hdz0 : deriv (fun _ : ℝ ↦ (-1 : ℝ)) 0 = 0 := deriv_const 0 (-1 : ℝ)
    have hdzpi : deriv (fun _ : ℝ ↦ (-1 : ℝ)) (Real.pi / 2) = 0 :=
      deriv_const (Real.pi / 2) (-1 : ℝ)
    have hdcos0 : deriv Real.cos 0 = 0 := by
      rw [Real.deriv_cos, Real.sin_zero, neg_zero]
    have hdcospi : deriv Real.cos (Real.pi / 2) = -1 := by
      rw [Real.deriv_cos, Real.sin_pi_div_two]
    rw [hdz0, hdzpi]
    simp [bouquetHagelInvariant_apply, hd_α₂, hd2_α₂, hdcos0, hdcospi, bouquetHagelCoupling_apply]
  exact ⟨hα₂, hpos, hres, hα₁_smooth, hα₁_ode, hsol, hne⟩

/-- Every trigonometric superposition `C₁ cos(ω t) + C₂ sin(ω t)` reduces to a single cosine with
amplitude `√(C₁² + C₂²)` and a constant phase shift `Φ`. -/
theorem exists_phase_cos_eq_superposition (C₁ C₂ ω : ℝ) :
    ∃ Φ : ℝ, ∀ t : ℝ,
      C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t) =
        Real.sqrt (C₁ ^ 2 + C₂ ^ 2) * Real.cos (ω * t + Φ) := by
  let r : ℝ := Real.sqrt (C₁ ^ 2 + C₂ ^ 2)
  by_cases hr0 : r = 0
  · refine ⟨0, fun t ↦ ?_⟩
    have hsq : C₁ ^ 2 + C₂ ^ 2 ≤ 0 := (Real.sqrt_eq_zero' (x := C₁ ^ 2 + C₂ ^ 2)).mp hr0
    have hC₁ : C₁ = 0 := by nlinarith [sq_nonneg C₁, sq_nonneg C₂]
    have hC₂ : C₂ = 0 := by nlinarith [sq_nonneg C₁, sq_nonneg C₂]
    simp [hC₁, hC₂]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hr_sq : r ^ 2 = C₁ ^ 2 + C₂ ^ 2 := Real.sq_sqrt (by positivity)
    have hx_le : |C₁ / r| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      rw [div_pow, div_le_one (by positivity), hr_sq]
      linarith [sq_nonneg C₂]
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx_le
    let θ : ℝ := Real.arccos (C₁ / r)
    have hcosθ : Real.cos θ = C₁ / r := Real.cos_arccos hx1 hx2
    have hsinθ : Real.sin θ = |C₂| / r := by
      rw [Real.sin_arccos]
      have hsub : 1 - (C₁ / r) ^ 2 = (C₂ / r) ^ 2 := by
        field_simp [hr_pos.ne']
        linarith [hr_sq]
      rw [hsub, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    by_cases hC₂ : C₂ ≤ 0
    · refine ⟨θ, fun t ↦ ?_⟩
      have hsin_eq : Real.sin θ = -C₂ / r := by
        rw [hsinθ, abs_of_nonpos hC₂]
      rw [Real.cos_add, hcosθ, hsin_eq]
      field_simp [hr_pos.ne']
      ring
    · refine ⟨-θ, fun t ↦ ?_⟩
      have hC₂_pos : 0 < C₂ := lt_of_not_ge hC₂
      have hsin_eq : Real.sin (-θ) = -C₂ / r := by
        rw [Real.sin_neg, hsinθ, abs_of_pos hC₂_pos]
        ring
      rw [Real.cos_add, Real.cos_neg, hcosθ, hsin_eq]
      field_simp [hr_pos.ne']
      ring

private theorem deriv_one_add_sq : deriv (fun t : ℝ ↦ 1 + t ^ 2) = fun t ↦ 2 * t := by
  ext t
  have hd : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s ^ 2) (0 + 2 * t ^ (2 - 1) * 1) t :=
    (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)
  have hd' := hd.deriv
  simp only [Nat.reduceSub, pow_one, mul_one, zero_add] at hd'
  exact hd'

private theorem deriv2_one_add_sq : deriv^[2] (fun t : ℝ ↦ 1 + t ^ 2) = fun _ ↦ 2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_one_add_sq]
  ext t
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
  have hd' := hd.deriv
  simp only [mul_one] at hd'
  exact hd'

private theorem deriv3_one_add_sq : deriv^[3] (fun t : ℝ ↦ 1 + t ^ 2) = 0 := by
  rw [Function.iterate_succ_apply', deriv2_one_add_sq]
  ext t
  exact deriv_const t (2 : ℝ)

/-- Non-degenerate intended-domain witness of tube integrability: with `ω = 0`, `C₁ = C₂ = 0`, and
`α₂(t) = 1 + t²`, the Bouquet--Hagel system is tube integrable. -/
theorem isTubeIntegrable_bouquetHagel_one_add_sq :
    IsTubeIntegrable
      (bouquetHagelAccel 0 (bouquetHagelCoupling (fun t ↦ 1 + t ^ 2)))
      (bouquetHagelInvariant 0 (bouquetHagelAlpha1 0 0 0) (fun t ↦ 1 + t ^ 2)
        (bouquetHagelCoupling (fun t ↦ 1 + t ^ 2))) := by
  let α₂ : ℝ → ℝ := fun t ↦ 1 + t ^ 2
  have hα₂_smooth : ContDiff ℝ ⊤ α₂ := contDiff_const.add (contDiff_id.pow 2)
  have hα₂_pos : ∀ t, 0 < α₂ t := fun t ↦ by dsimp [α₂]; positivity
  have hres : ∀ t, bouquetHagelAuxResidual 0 0 0 α₂ t = 0 := by
    intro t
    simp [bouquetHagelAuxResidual_apply, α₂, deriv3_one_add_sq]
  have hfirst := isFirstIntegral_bouquetHagelInvariant 0 0 0 hα₂_smooth hα₂_pos hres
  have hnotF : ¬ IsTimePeriodic (bouquetHagelAccel 0 (bouquetHagelCoupling α₂)) := by
    rintro ⟨T, hTpos, hT⟩
    have h0 := hT 1 0 0
    simp only [bouquetHagelAccel_apply, bouquetHagelCoupling_apply, α₂] at h0
    simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
      mul_one, add_zero, Real.one_rpow] at h0
    have hpow_eq : (1 + T ^ 2) ^ (-(5 / 2 : ℝ)) = 1 := by linarith
    have hbase : 1 < 1 + T ^ 2 := by nlinarith [sq_pos_of_pos hTpos]
    have hlt : (1 + T ^ 2) ^ (-(5 / 2 : ℝ)) < 1 := by
      have hgt1 : 1 < (1 + T ^ 2) ^ (5 / 2 : ℝ) :=
        Real.one_lt_rpow hbase (by norm_num)
      rw [Real.rpow_neg (by positivity)]
      exact inv_lt_one_of_one_lt₀ hgt1
    exact absurd hpow_eq hlt.ne
  have hnotI : ¬ IsTimePeriodic (bouquetHagelInvariant 0 (bouquetHagelAlpha1 0 0 0) α₂
      (bouquetHagelCoupling α₂)) := by
    apply not_isTimePeriodic_of_unbounded 0 1
    · have hcont : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := by fun_prop
      convert hcont using 1
      ext t
      simp [bouquetHagelInvariant_apply, bouquetHagelAlpha1_apply, α₂]
    · intro M
      refine ⟨max M 0 + 1, ?_⟩
      have hval : bouquetHagelInvariant 0 (bouquetHagelAlpha1 0 0 0) α₂
          (bouquetHagelCoupling α₂) (0, 1, max M 0 + 1) = 1 + (max M 0 + 1) ^ 2 := by
        simp [bouquetHagelInvariant_apply, bouquetHagelAlpha1_apply, α₂]
      rw [hval, abs_of_pos (by positivity)]
      have hm : M ≤ max M 0 := le_max_left M 0
      have hnn : 0 ≤ max M 0 := le_max_right M 0
      nlinarith
  exact ⟨hfirst, hnotF, hnotI⟩

/-- Unbounded invariant tube witness (Remark 2.4): the level set `K = 2 / 3` of the
`α₂(t) = 1 + t²`, `ω = 0`, `C₁ = C₂ = 0` Bouquet--Hagel invariant contains points with arbitrarily
large configuration coordinate `z`. -/
theorem unbounded_invariantTube_bouquetHagel_one_add_sq :
    ∀ M : ℝ, ∃ z p t : ℝ, M < z ∧
      (z, p, t) ∈ invariantTube
        (bouquetHagelInvariant 0 (bouquetHagelAlpha1 0 0 0) (fun s ↦ 1 + s ^ 2)
          (bouquetHagelCoupling (fun s ↦ 1 + s ^ 2))) (2 / 3) := by
  intro M
  let α₂ : ℝ → ℝ := fun s ↦ 1 + s ^ 2
  let z : ℝ := max M 0 + 2
  have hzM : M < z := by
    dsimp [z]
    linarith [le_max_left M 0]
  have hz2 : 2 ≤ z := by
    dsimp [z]
    linarith [le_max_right M 0]
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  let t : ℝ := 2 * z ^ 2
  have hb_pos : 0 < 1 + t ^ 2 := by positivity
  have hb_ge1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hb_ge_z2 : 4 * z ^ 2 ≤ 1 + t ^ 2 := by
    have hz2_le_z4 : z ^ 2 ≤ z ^ 4 := by
      have : 1 ≤ z ^ 2 := by nlinarith
      nlinarith
    dsimp [t]
    linarith
  have hb_ge_z3 : 4 * z ^ 3 ≤ 1 + t ^ 2 := by
    have hz3_le_z4 : z ^ 3 ≤ z ^ 4 := by nlinarith
    dsimp [t]
    linarith
  have hterm1 : z ^ 2 / (1 + t ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ hb_pos]
    linarith
  have hpow32 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (1 + t ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_le hb_ge1 (by norm_num)
  have hmul_pow : (1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) =
      ((1 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one (1 + t ^ 2)]
    rw [← Real.rpow_add hb_pos]
    have hexp : (1 : ℝ) + -(5 / 2 : ℝ) = -(3 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hb_pos.le]
  have hterm2 : (2 / 3 : ℝ) * (1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * z ^ 3 ≤ 1 / 6 := by
    have hinv : ((1 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ ≤ (4 * z ^ 3)⁻¹ :=
      inv_anti₀ (by positivity) (le_trans hb_ge_z3 hpow32)
    have hmul_le := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ (2 / 3 : ℝ) * z ^ 3)
    have hrhs : (4 * z ^ 3)⁻¹ * ((2 / 3 : ℝ) * z ^ 3) = 1 / 6 := by
      field_simp [hz0.ne']
      norm_num
    calc
      (2 / 3 : ℝ) * (1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * z ^ 3
          = ((1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ))) * ((2 / 3 : ℝ) * z ^ 3) := by ring
      _ = ((1 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ * ((2 / 3 : ℝ) * z ^ 3) := by rw [hmul_pow]
      _ ≤ (4 * z ^ 3)⁻¹ * ((2 / 3 : ℝ) * z ^ 3) := hmul_le
      _ = 1 / 6 := hrhs
  let D : ℝ := (2 / 3 : ℝ) -
    (z ^ 2 / (1 + t ^ 2) + (2 / 3 : ℝ) * (1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * z ^ 3)
  have hD_pos : 0 < D := by
    dsimp [D]
    linarith
  let b : ℝ := Real.sqrt (D / (1 + t ^ 2))
  have hb_sq : b ^ 2 = D / (1 + t ^ 2) := Real.sq_sqrt (div_nonneg hD_pos.le hb_pos.le)
  let p : ℝ := t * z / (1 + t ^ 2) + b
  refine ⟨z, p, t, hzM, ?_⟩
  rw [mem_invariantTube_iff, bouquetHagelInvariant_apply, bouquetHagelAlpha1_apply,
    bouquetHagelCoupling_apply]
  have hd1 : deriv α₂ t = 2 * t := congrFun deriv_one_add_sq t
  have hd2 : deriv^[2] α₂ t = 2 := congrFun deriv2_one_add_sq t
  have hα₁0 : (0 * Real.cos (0 * t) + 0 * Real.sin (0 * t)) / 2 = 0 := by ring
  have hα₁'_0 : deriv (bouquetHagelAlpha1 0 0 0) t = 0 := by
    rw [deriv_bouquetHagelAlpha1]
    ring
  rw [hd1, hd2, hα₁0, hα₁'_0]
  have hquad : (1 + t ^ 2) * p ^ 2 - 2 * t * z * p + (0 ^ 2 * (1 + t ^ 2) + 1 / 2 * 2) * z ^ 2 =
      (1 + t ^ 2) * b ^ 2 + z ^ 2 / (1 + t ^ 2) := by
    dsimp [p]
    field_simp [hb_pos.ne']
    ring
  calc
    (1 + t ^ 2) * p ^ 2 - 2 * t * z * p + 0 * p +
        (0 ^ 2 * (1 + t ^ 2) + (1 / 2 : ℝ) * 2) * z ^ 2 - 0 * z +
        (2 / 3 : ℝ) * (1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * z ^ 3
        = ((1 + t ^ 2) * p ^ 2 - 2 * t * z * p +
            (0 ^ 2 * (1 + t ^ 2) + (1 / 2 : ℝ) * 2) * z ^ 2) +
            (2 / 3 : ℝ) * (1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * z ^ 3 := by ring
    _ = ((1 + t ^ 2) * b ^ 2 + z ^ 2 / (1 + t ^ 2)) +
            (2 / 3 : ℝ) * (1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * z ^ 3 := by
          rw [hquad]
    _ = D + z ^ 2 / (1 + t ^ 2) +
            (2 / 3 : ℝ) * (1 + t ^ 2) * (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * z ^ 3 := by
          rw [hb_sq, mul_div_cancel₀ D hb_pos.ne']
    _ = 2 / 3 := by
          dsimp [D]
          ring

/-- Global cosine solution of the unperturbed harmonic oscillator `z'' + ω² z = 0` (`g = 0`). -/
theorem isSecondOrderSol_cos (ω : ℝ) :
    IsSecondOrderSol (bouquetHagelAccel ω (fun _ ↦ 0)) (fun t ↦ Real.cos (ω * t)) Set.univ := by
  have hlin : Differentiable ℝ (fun s : ℝ ↦ ω * s) := differentiable_id.const_mul ω
  have hd1 : deriv (fun s : ℝ ↦ Real.cos (ω * s)) = fun s ↦ -ω * Real.sin (ω * s) := by
    ext s
    have hcos := (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
    trans (-Real.sin (ω * s) * (ω * 1))
    · exact hcos.deriv
    · ring
  refine ⟨(Real.differentiable_cos.comp hlin).differentiableOn, ?_, ?_⟩
  · rw [hd1]
    exact ((Real.differentiable_sin.comp hlin).const_mul (-ω)).differentiableOn
  · intro t _
    rw [hd1]
    have hsin :=
      ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul (-ω)
    trans (-ω * (Real.cos (ω * t) * (ω * 1)))
    · exact hsin.deriv
    · rw [bouquetHagelAccel_apply]
      ring

private theorem deriv_comp_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    deriv (fun s ↦ f (s - c)) = fun s ↦ deriv f (s - c) := by
  ext s
  have hd := (hf (s - c)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const c)
  trans (deriv f (s - c) * 1)
  · exact hd.deriv
  · exact mul_one _

/-- Phase-shifted residual identity for the third-order auxiliary equation `(S3)`: translating
`α₂` by `Φ / ω` (`ω ≠ 0`) shifts the cosine argument `ω t` to `ω (t - Φ / ω) + Φ`. -/
theorem bouquetHagelAuxResidual_phase_shift {ω : ℝ} (hω : ω ≠ 0) (C Φ : ℝ)
    {α₂ : ℝ → ℝ} (hα₂ : ContDiff ℝ 3 α₂) (t : ℝ) :
    bouquetHagelAuxResidual ω C 0 (fun s ↦ α₂ (s - Φ / ω)) t =
      deriv^[3] α₂ (t - Φ / ω) + 4 * ω ^ 2 * deriv α₂ (t - Φ / ω) -
        C * Real.cos (ω * (t - Φ / ω) + Φ) * (α₂ (t - Φ / ω)) ^ (-(5 / 2 : ℝ)) := by
  have hd0 : Differentiable ℝ α₂ :=
    (contDiff_one_iff_deriv.mp (hα₂.of_le (by norm_num))).1
  have hd1 : Differentiable ℝ (deriv α₂) :=
    (contDiff_one_iff_deriv.mp ((hα₂.of_le (by norm_num)).iterate_deriv' 1 1)).1
  have hd2 : Differentiable ℝ (deriv^[2] α₂) :=
    (contDiff_one_iff_deriv.mp ((hα₂.of_le (by norm_num)).iterate_deriv' 1 2)).1
  have h1 : deriv (fun s ↦ α₂ (s - Φ / ω)) = fun s ↦ deriv α₂ (s - Φ / ω) :=
    deriv_comp_sub_const hd0 (Φ / ω)
  have h2 : deriv^[2] (fun s ↦ α₂ (s - Φ / ω)) = fun s ↦ deriv^[2] α₂ (s - Φ / ω) := by
    ext s
    change deriv (deriv (fun u ↦ α₂ (u - Φ / ω))) s = deriv (deriv α₂) (s - Φ / ω)
    rw [h1, deriv_comp_sub_const hd1 (Φ / ω)]
  have h3 : deriv^[3] (fun s ↦ α₂ (s - Φ / ω)) = fun s ↦ deriv^[3] α₂ (s - Φ / ω) := by
    ext s
    change deriv (deriv^[2] (fun u ↦ α₂ (u - Φ / ω))) s = deriv (deriv^[2] α₂) (s - Φ / ω)
    rw [h2, deriv_comp_sub_const hd2 (Φ / ω)]
  have harg : ω * t = ω * (t - Φ / ω) + Φ := by
    field_simp [hω]
    ring
  rw [bouquetHagelAuxResidual_apply, h1, h3, harg]
  ring

/-- Reduction of the general two-harmonic auxiliary equation `(S3)` to the single-cosine case
`C₂ = 0` with amplitude `C = √(C₁² + C₂²)` and time-shifted solution `s ↦ α₂ (s - Φ / ω)`. -/
theorem exists_phase_bouquetHagelAuxResidual_reduction (C₁ C₂ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ Φ : ℝ, ∀ {α₂ : ℝ → ℝ}, ContDiff ℝ 3 α₂ → ∀ t : ℝ,
      bouquetHagelAuxResidual ω (Real.sqrt (C₁ ^ 2 + C₂ ^ 2)) 0
        (fun s ↦ α₂ (s - Φ / ω)) t =
      bouquetHagelAuxResidual ω C₁ C₂ α₂ (t - Φ / ω) := by
  obtain ⟨Φ, hΦ⟩ := exists_phase_cos_eq_superposition C₁ C₂ ω
  refine ⟨Φ, fun {α₂} hα₂ t ↦ ?_⟩
  rw [bouquetHagelAuxResidual_phase_shift hω _ Φ hα₂ t, bouquetHagelAuxResidual_apply,
    hΦ (t - Φ / ω)]

/-- Phase-shift reduction for `Dynamics.bouquetHagelAlpha1`: there exists a constant phase `Φ`
reducing `bouquetHagelAlpha1 ω C₁ C₂ (t - Φ / ω)` to the single-cosine coefficient
`bouquetHagelAlpha1 ω (Real.sqrt (C₁ ^ 2 + C₂ ^ 2)) 0 t`. -/
theorem bouquetHagelAlpha1_phase_shift (C₁ C₂ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ Φ : ℝ, ∀ t : ℝ,
      bouquetHagelAlpha1 ω C₁ C₂ (t - Φ / ω) =
        bouquetHagelAlpha1 ω (Real.sqrt (C₁ ^ 2 + C₂ ^ 2)) 0 t := by
  obtain ⟨Φ, hΦ⟩ := exists_phase_cos_eq_superposition C₁ C₂ ω
  refine ⟨Φ, fun t ↦ ?_⟩
  have harg : ω * (t - Φ / ω) + Φ = ω * t := by
    field_simp [hω]
    ring
  rw [bouquetHagelAlpha1_apply, bouquetHagelAlpha1_apply, hΦ (t - Φ / ω), harg]
  ring

/-- Phase-shift equivariance of `Dynamics.bouquetHagelInvariant`: translating `α₁` and `α₂` by a
constant `c` evaluates the Bouquet--Hagel invariant at time `t - c`. -/
theorem bouquetHagelInvariant_phase_shift (ω c : ℝ) {α₁ α₂ : ℝ → ℝ}
    (hα₁ : Differentiable ℝ α₁) (hα₂ : ContDiff ℝ 2 α₂) (z p t : ℝ) :
    bouquetHagelInvariant ω (fun s ↦ α₁ (s - c)) (fun s ↦ α₂ (s - c))
        (bouquetHagelCoupling (fun s ↦ α₂ (s - c))) (z, p, t) =
      bouquetHagelInvariant ω α₁ α₂ (bouquetHagelCoupling α₂) (z, p, t - c) := by
  have hd_α₂ : Differentiable ℝ α₂ :=
    (contDiff_one_iff_deriv.mp (hα₂.of_le (by norm_num))).1
  have hd_dα₂ : Differentiable ℝ (deriv α₂) :=
    (contDiff_one_iff_deriv.mp ((hα₂.of_le (by norm_num)).iterate_deriv' 1 1)).1
  have h1 : deriv (fun s ↦ α₂ (s - c)) = fun s ↦ deriv α₂ (s - c) :=
    deriv_comp_sub_const hd_α₂ c
  have h2 : deriv^[2] (fun s ↦ α₂ (s - c)) = fun s ↦ deriv^[2] α₂ (s - c) := by
    ext s
    change deriv (deriv (fun u ↦ α₂ (u - c))) s = deriv (deriv α₂) (s - c)
    rw [h1, deriv_comp_sub_const hd_dα₂ c]
  have hα₁_d : deriv (fun s ↦ α₁ (s - c)) = fun s ↦ deriv α₁ (s - c) :=
    deriv_comp_sub_const hα₁ c
  rw [bouquetHagelInvariant_apply, bouquetHagelInvariant_apply, bouquetHagelCoupling_apply,
    bouquetHagelCoupling_apply, h1, h2, hα₁_d]

/-- Combined phase-shift reduction of both the auxiliary equation `(S3)` and the Bouquet--Hagel
invariant from `(C₁, C₂)` to the single-cosine normal form `(√(C₁² + C₂²), 0)`. -/
theorem exists_phase_bouquetHagel_reduction (C₁ C₂ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ Φ : ℝ,
      (∀ {α₂ : ℝ → ℝ}, ContDiff ℝ 3 α₂ → ∀ t : ℝ,
        bouquetHagelAuxResidual ω (Real.sqrt (C₁ ^ 2 + C₂ ^ 2)) 0
          (fun s ↦ α₂ (s - Φ / ω)) t =
        bouquetHagelAuxResidual ω C₁ C₂ α₂ (t - Φ / ω)) ∧
      (∀ (α₂ z p : ℝ → ℝ), ContDiff ℝ 2 α₂ → ∀ t : ℝ,
        bouquetHagelInvariant ω (bouquetHagelAlpha1 ω (Real.sqrt (C₁ ^ 2 + C₂ ^ 2)) 0)
          (fun s ↦ α₂ (s - Φ / ω)) (bouquetHagelCoupling (fun s ↦ α₂ (s - Φ / ω)))
          (z t, p t, t) =
        bouquetHagelInvariant ω (bouquetHagelAlpha1 ω C₁ C₂) α₂
          (bouquetHagelCoupling α₂) (z t, p t, t - Φ / ω)) := by
  obtain ⟨Φ, hΦ⟩ := exists_phase_cos_eq_superposition C₁ C₂ ω
  refine ⟨Φ, ?_, ?_⟩
  · intro α₂ hα₂ t
    rw [bouquetHagelAuxResidual_phase_shift hω _ Φ hα₂ t, bouquetHagelAuxResidual_apply,
      hΦ (t - Φ / ω)]
  · intro α₂ z p hα₂ t
    have hα₁_eq : bouquetHagelAlpha1 ω (Real.sqrt (C₁ ^ 2 + C₂ ^ 2)) 0 =
        fun s ↦ bouquetHagelAlpha1 ω C₁ C₂ (s - Φ / ω) := by
      ext s
      have harg : ω * (s - Φ / ω) + Φ = ω * s := by
        field_simp [hω]
        ring
      rw [bouquetHagelAlpha1_apply, bouquetHagelAlpha1_apply, hΦ (s - Φ / ω), harg]
      ring
    rw [hα₁_eq]
    have hd_α₁ : Differentiable ℝ (bouquetHagelAlpha1 ω C₁ C₂) :=
      (contDiff_bouquetHagelAlpha1 ω C₁ C₂).differentiable (by simp)
    exact bouquetHagelInvariant_phase_shift ω (Φ / ω) hd_α₁ hα₂ (z t) (p t) t

/-- Non-degenerate time-periodic witness (Remark 2.3): for `ω = 1`, `C₁ = C₂ = 0`, and
`α₂(t) = 2 + cos(2 t)`, the Bouquet--Hagel invariant is a smooth non-degenerate first integral
whose equations of motion and invariant are `π`-periodic in time. -/
theorem isFirstIntegral_bouquetHagel_periodic_witness :
    let α₂ : ℝ → ℝ := fun t ↦ 2 + Real.cos (2 * t)
    IsFirstIntegral (bouquetHagelAccel 1 (bouquetHagelCoupling α₂))
      (bouquetHagelInvariant 1 (bouquetHagelAlpha1 1 0 0) α₂ (bouquetHagelCoupling α₂)) ∧
      IsTimePeriodic (bouquetHagelAccel 1 (bouquetHagelCoupling α₂)) ∧
      IsTimePeriodic
        (bouquetHagelInvariant 1 (bouquetHagelAlpha1 1 0 0) α₂ (bouquetHagelCoupling α₂)) := by
  dsimp only
  let α₂ : ℝ → ℝ := fun t ↦ 2 + Real.cos (2 * t)
  have hα₂_smooth : ContDiff ℝ ⊤ α₂ :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hα₂_pos : ∀ t, 0 < α₂ t := by
    intro t
    have hcos : -1 ≤ Real.cos (2 * t) := Real.neg_one_le_cos (2 * t)
    dsimp [α₂]
    linarith
  have hd1 : deriv α₂ = fun t ↦ -2 * Real.sin (2 * t) := by
    ext t
    have hcos := (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
    have hadd := (hasDerivAt_const t (2 : ℝ)).add hcos
    trans (0 + -Real.sin (2 * t) * (2 * 1))
    · exact hadd.deriv
    · ring
  have hd2 : deriv^[2] α₂ = fun t ↦ -4 * Real.cos (2 * t) := by
    ext t
    change deriv (deriv α₂) t = -4 * Real.cos (2 * t)
    rw [hd1]
    have hsin :=
      ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul (-2 : ℝ)
    trans (-2 * (Real.cos (2 * t) * (2 * 1)))
    · exact hsin.deriv
    · ring
  have hd3 : deriv^[3] α₂ = fun t ↦ 8 * Real.sin (2 * t) := by
    ext t
    change deriv (deriv^[2] α₂) t = 8 * Real.sin (2 * t)
    rw [hd2]
    have hcos :=
      ((Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul (-4 : ℝ)
    trans (-4 * (-Real.sin (2 * t) * (2 * 1)))
    · exact hcos.deriv
    · ring
  have hres : ∀ t, bouquetHagelAuxResidual 1 0 0 α₂ t = 0 := by
    intro t
    rw [bouquetHagelAuxResidual_apply, hd1, hd3]
    ring
  have hfirst := isFirstIntegral_bouquetHagelInvariant 1 0 0 hα₂_smooth hα₂_pos hres
  have hα₂_per : ∀ t, α₂ (t + Real.pi) = α₂ t := by
    intro t
    dsimp [α₂]
    have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    rw [h2, Real.cos_add_two_pi]
  have hd1_per : ∀ t, deriv α₂ (t + Real.pi) = deriv α₂ t := by
    intro t
    rw [hd1]
    dsimp only
    have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    rw [h2, Real.sin_add_two_pi]
  have hd2_per : ∀ t, deriv^[2] α₂ (t + Real.pi) = deriv^[2] α₂ t := by
    intro t
    rw [hd2]
    dsimp only
    have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    rw [h2, Real.cos_add_two_pi]
  have hcoupling_per :
      ∀ t, bouquetHagelCoupling α₂ (t + Real.pi) = bouquetHagelCoupling α₂ t := by
    intro t
    rw [bouquetHagelCoupling_apply, bouquetHagelCoupling_apply, hα₂_per t]
  have hα₁_per :
      ∀ t, bouquetHagelAlpha1 1 0 0 (t + Real.pi) = bouquetHagelAlpha1 1 0 0 t := by
    intro t
    rw [bouquetHagelAlpha1_apply, bouquetHagelAlpha1_apply]
    ring
  have hdα₁_per : ∀ t,
      deriv (bouquetHagelAlpha1 1 0 0) (t + Real.pi) = deriv (bouquetHagelAlpha1 1 0 0) t := by
    intro t
    rw [deriv_bouquetHagelAlpha1, deriv_bouquetHagelAlpha1]
    ring
  have hperF : IsTimePeriodic (bouquetHagelAccel 1 (bouquetHagelCoupling α₂)) := by
    refine ⟨Real.pi, Real.pi_pos, fun z p t ↦ ?_⟩
    rw [bouquetHagelAccel_apply, bouquetHagelAccel_apply, hcoupling_per t]
  have hperI : IsTimePeriodic
      (bouquetHagelInvariant 1 (bouquetHagelAlpha1 1 0 0) α₂ (bouquetHagelCoupling α₂)) := by
    refine ⟨Real.pi, Real.pi_pos, fun z p t ↦ ?_⟩
    rw [bouquetHagelInvariant_apply, bouquetHagelInvariant_apply,
      hα₂_per t, hd1_per t, hd2_per t, hcoupling_per t, hα₁_per t, hdα₁_per t]
  exact ⟨hfirst, hperF, hperI⟩

/-! ### 4. First-Order Momentum Reduction (Remark 2.5) -/

/-- Quadratic discriminant in the momentum variable `p` of the general Bouquet--Hagel level
equation `bouquetHagelInvariant ω α₁ α₂ g (z, p, t) - K = 0` (`Remark 2.5`,
`paper4.tex` lines 260--271). -/
noncomputable def bouquetHagelMomentumDisc (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (K z t : ℝ) : ℝ :=
  (α₁ t - deriv α₂ t * z) ^ 2 -
    4 * α₂ t *
      ((ω ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv^[2] α₂ t) * z ^ 2 -
        deriv α₁ t * z + (2 / 3 : ℝ) * α₂ t * g t * z ^ 3 - K)

/-- Explicit defining formula for `Dynamics.bouquetHagelMomentumDisc`. -/
theorem bouquetHagelMomentumDisc_def :
    bouquetHagelMomentumDisc = fun ω α₁ α₂ g K z t ↦
      (α₁ t - deriv α₂ t * z) ^ 2 -
        4 * α₂ t *
          ((ω ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv^[2] α₂ t) * z ^ 2 -
            deriv α₁ t * z + (2 / 3 : ℝ) * α₂ t * g t * z ^ 3 - K) := by
  rfl

@[simp, grind =]
theorem bouquetHagelMomentumDisc_apply (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (K z t : ℝ) :
    bouquetHagelMomentumDisc ω α₁ α₂ g K z t =
      (α₁ t - deriv α₂ t * z) ^ 2 -
        4 * α₂ t *
          ((ω ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv^[2] α₂ t) * z ^ 2 -
            deriv α₁ t * z + (2 / 3 : ℝ) * α₂ t * g t * z ^ 3 - K) := by
  rfl

private theorem four_mul_alpha2_mul_bouquetHagelInvariant_sub (ω : ℝ) (α₁ α₂ g : ℝ → ℝ)
    (K z p t : ℝ) :
    4 * α₂ t * (bouquetHagelInvariant ω α₁ α₂ g (z, p, t) - K) =
      (2 * α₂ t * p + (α₁ t - deriv α₂ t * z)) ^ 2 -
        bouquetHagelMomentumDisc ω α₁ α₂ g K z t := by
  simp only [bouquetHagelInvariant_apply, bouquetHagelMomentumDisc_apply]
  ring

/-- Upper momentum branch `p₊(z, t)` obtained by solving `bouquetHagelInvariant = K` for `p`
(`Remark 2.5`, `paper4.tex` lines 260--271). -/
noncomputable def bouquetHagelMomentumBranchPos (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (K z t : ℝ) : ℝ :=
  (deriv α₂ t * z - α₁ t + Real.sqrt (bouquetHagelMomentumDisc ω α₁ α₂ g K z t)) / (2 * α₂ t)

/-- Explicit defining formula for `Dynamics.bouquetHagelMomentumBranchPos`. -/
theorem bouquetHagelMomentumBranchPos_def :
    bouquetHagelMomentumBranchPos = fun ω α₁ α₂ g K z t ↦
      (deriv α₂ t * z - α₁ t + Real.sqrt (bouquetHagelMomentumDisc ω α₁ α₂ g K z t)) /
        (2 * α₂ t) := by
  rfl

@[simp, grind =]
theorem bouquetHagelMomentumBranchPos_apply (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (K z t : ℝ) :
    bouquetHagelMomentumBranchPos ω α₁ α₂ g K z t =
      (deriv α₂ t * z - α₁ t + Real.sqrt (bouquetHagelMomentumDisc ω α₁ α₂ g K z t)) /
        (2 * α₂ t) := by
  rfl

/-- Lower momentum branch `p₋(z, t)` obtained by solving `bouquetHagelInvariant = K` for `p`
(`Remark 2.5`, `paper4.tex` lines 260--271). -/
noncomputable def bouquetHagelMomentumBranchNeg (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (K z t : ℝ) : ℝ :=
  (deriv α₂ t * z - α₁ t - Real.sqrt (bouquetHagelMomentumDisc ω α₁ α₂ g K z t)) / (2 * α₂ t)

/-- Explicit defining formula for `Dynamics.bouquetHagelMomentumBranchNeg`. -/
theorem bouquetHagelMomentumBranchNeg_def :
    bouquetHagelMomentumBranchNeg = fun ω α₁ α₂ g K z t ↦
      (deriv α₂ t * z - α₁ t - Real.sqrt (bouquetHagelMomentumDisc ω α₁ α₂ g K z t)) /
        (2 * α₂ t) := by
  rfl

@[simp, grind =]
theorem bouquetHagelMomentumBranchNeg_apply (ω : ℝ) (α₁ α₂ g : ℝ → ℝ) (K z t : ℝ) :
    bouquetHagelMomentumBranchNeg ω α₁ α₂ g K z t =
      (deriv α₂ t * z - α₁ t - Real.sqrt (bouquetHagelMomentumDisc ω α₁ α₂ g K z t)) /
        (2 * α₂ t) := by
  rfl

/-- Two-branched momentum equivalence for the general Bouquet--Hagel invariant (`Remark 2.5`):
when `0 < α₂ t` and `0 ≤ bouquetHagelMomentumDisc ω α₁ α₂ g K z t`, the invariant relation
`bouquetHagelInvariant ω α₁ α₂ g (z, p, t) = K` holds if and only if `p` equals one of the two
momentum branches. -/
theorem bouquetHagelInvariant_eq_iff_momentumBranch {ω : ℝ} {α₁ α₂ g : ℝ → ℝ} {K z t : ℝ}
    (hα₂ : 0 < α₂ t) (hD : 0 ≤ bouquetHagelMomentumDisc ω α₁ α₂ g K z t) (p : ℝ) :
    bouquetHagelInvariant ω α₁ α₂ g (z, p, t) = K ↔
      p = bouquetHagelMomentumBranchPos ω α₁ α₂ g K z t ∨
        p = bouquetHagelMomentumBranchNeg ω α₁ α₂ g K z t := by
  have h4α₂ : 4 * α₂ t ≠ 0 := mul_ne_zero (by norm_num) hα₂.ne'
  have h2α₂ : 2 * α₂ t ≠ 0 := mul_ne_zero two_ne_zero hα₂.ne'
  have hquad := four_mul_alpha2_mul_bouquetHagelInvariant_sub ω α₁ α₂ g K z p t
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left h4α₂, hquad, sub_eq_zero, ← Real.sq_sqrt hD,
    sq_eq_sq_iff_eq_or_eq_neg, bouquetHagelMomentumBranchPos_apply,
    bouquetHagelMomentumBranchNeg_apply]
  constructor
  · rintro (hpos | hneg)
    · left
      rw [eq_div_iff h2α₂]
      linarith
    · right
      rw [eq_div_iff h2α₂]
      linarith
  · rintro (rfl | rfl)
    · left
      field_simp [h2α₂]
      ring
    · right
      field_simp [h2α₂]
      ring

/-- **First-Order ODE Reduction (`Remark 2.5`, `paper4.tex` lines 260--271)**: whenever `0 < α₂ t`
and a trajectory `z : ℝ → ℝ` lies on the Bouquet--Hagel invariant level set
`bouquetHagelInvariant ω α₁ α₂ g (z t, deriv z t, t) = K`, the quadratic discriminant is
nonnegative and `deriv z t` satisfies one of the two nonautonomous first-order ODE branches. -/
theorem firstOrder_reduction_of_bouquetHagelInvariant {ω : ℝ} {α₁ α₂ g z : ℝ → ℝ} {K t : ℝ}
    (hα₂ : 0 < α₂ t) (hinv : bouquetHagelInvariant ω α₁ α₂ g (z t, deriv z t, t) = K) :
    0 ≤ bouquetHagelMomentumDisc ω α₁ α₂ g K (z t) t ∧
      (deriv z t = bouquetHagelMomentumBranchPos ω α₁ α₂ g K (z t) t ∨
        deriv z t = bouquetHagelMomentumBranchNeg ω α₁ α₂ g K (z t) t) := by
  have hquad := four_mul_alpha2_mul_bouquetHagelInvariant_sub ω α₁ α₂ g K (z t) (deriv z t) t
  rw [hinv, sub_self, mul_zero] at hquad
  have hD : 0 ≤ bouquetHagelMomentumDisc ω α₁ α₂ g K (z t) t := by
    have hsq : bouquetHagelMomentumDisc ω α₁ α₂ g K (z t) t =
        (2 * α₂ t * deriv z t + (α₁ t - deriv α₂ t * z t)) ^ 2 := by
      linarith [hquad]
    rw [hsq]
    exact sq_nonneg _
  exact ⟨hD, (bouquetHagelInvariant_eq_iff_momentumBranch hα₂ hD (deriv z t)).mp hinv⟩

end Papers.arxiv_2601_10736.Dynamics

end
