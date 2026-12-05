module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Bianchi Type IX Vacuum Models in Hořava Gravity: Core Systems and Symmetries

Foundational 6D and 5D Misner phase spaces, ODE vector fields, constraint manifolds, linear
Misner conjugacy, and discrete `ℤ₂ × D₃` symmetries for dominant vacuum Bianchi models in
Hořava gravity (`main.tex`). The Bianchi hierarchy and special
invariant sets reside in `Papers.arxiv_2603_13104.Hierarchy`.

## Main declarations

* **Euclidean calculus & integrating factors**: `hasDerivWithinAt_euclidean_iff`,
  `hasDerivAt_euclidean_iff`, `contDiff_euclidean_iff`,
  `continuousOn_euclidean_iff`, `euclidean_fin5_ext`,
  `euclidean_fin6_ext`, `eq_mul_exp_of_hasDerivWithinAt`,
  `eq_zero_of_hasDerivWithinAt_mul`, `pos_of_hasDerivWithinAt_mul`,
  `neg_of_hasDerivWithinAt_mul`, `ne_zero_of_hasDerivWithinAt_mul`,
  `eq_zero_of_pair_linear_hasDerivWithinAt`.
* **6D & 5D systems**: `sigmaSq6`, `omegaK6`, `shearForce6`,
  `hamiltonianConstraint6`, `traceConstraint6`, `bianchi6VF`,
  `IsODE6On`, `IsSolution6On`, `sigmaSq5`, `omegaK5`,
  `constraint5`, `shearForcePlus5`, `shearForceMinus5`,
  `bianchi5VF`, `IsODE5On`, `IsSolution5On`.
* **Conjugacy & symmetries**: `misnerToSix`, `sixToMisner`,
  `negN5`, `swap23Five`, `cycle5`, `negN6`,
  `swap23Six`, `cycle6`.

## Source correspondence

* `main.tex`: `\label{intro_dynsyslambdaR}`, `\label{Sigma2}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2603_13104

/-! ### 1. Euclidean Calculus and Integrating-Factor ODE Invariance Helpers -/

section EuclideanCalculus

/-- A curve into `EuclideanSpace ℝ (Fin d)` has derivative within `s` at `t` iff each coordinate
has the corresponding scalar derivative within `s` at `t`. -/
theorem hasDerivWithinAt_euclidean_iff {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt γ v s t ↔ ∀ i : Fin d, HasDerivWithinAt (fun τ ↦ γ τ i) (v i) s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_piLp]
  simp_rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.toSpanSingleton ℝ (v i) := by ext; simp
  rw [hclm]
/-- Coordinate-wise `HasDerivAt` equivalence for `EuclideanSpace ℝ (Fin d)`. -/
theorem hasDerivAt_euclidean_iff {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    HasDerivAt γ v t ↔ ∀ i : Fin d, HasDerivAt (fun τ ↦ γ τ i) (v i) t := by
  simp_rw [← hasDerivWithinAt_univ, hasDerivWithinAt_euclidean_iff]
/-- Coordinate-wise `ContDiff` equivalence for `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_euclidean_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → EuclideanSpace ℝ (Fin d)} :
    ContDiff ℝ n f ↔ ∀ i : Fin d, ContDiff ℝ n (fun x ↦ f x i) := contDiff_piLp 2
/-- Coordinate-wise `ContinuousOn` equivalence for `EuclideanSpace ℝ (Fin d)`. -/
theorem continuousOn_euclidean_iff {d : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin d)} {s : Set X} :
    ContinuousOn f s ↔ ∀ i : Fin d, ContinuousOn (fun x ↦ f x i) s := by
  refine ⟨fun hf i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hf,
    fun hf ↦ ?_⟩
  simpa [Function.comp_def] using
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr hf)

private theorem contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := contDiff_piLp_apply 2

/-- Coordinate-wise extensionality for `EuclideanSpace ℝ (Fin 5)`. -/
theorem euclidean_fin5_ext {x y : EuclideanSpace ℝ (Fin 5)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) :
    x = y :=
  PiLp.ext fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4

/-- Coordinate-wise extensionality for `EuclideanSpace ℝ (Fin 6)`. -/
theorem euclidean_fin6_ext {x y : EuclideanSpace ℝ (Fin 6)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5) : x = y :=
  PiLp.ext fun i ↦
    match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5

end EuclideanCalculus

section IntegratingFactor

/-- Explicit exponential formula on a convex set `s` for `u' = a * u`. -/
theorem eq_mul_exp_of_hasDerivWithinAt {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {a u : ℝ → ℝ} (ha : ContinuousOn a s)
    (hu : ∀ t ∈ s, HasDerivWithinAt u (a t * u t) s t) :
    ∀ t ∈ s, u t = u t₀ * Real.exp (∫ τ in t₀..t, a τ) := fun t ht ↦ by
  have hu' : ∀ τ ∈ s, HasDerivWithinAt u (a τ • u τ) s τ :=
    fun τ hτ ↦ (hu τ hτ).congr_deriv (smul_eq_mul (a τ) (u τ)).symm
  simpa [smul_eq_mul, mul_comm] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hs.ordConnected ha hu' ht₀ ht

/-- Zero-preservation along `u' = a * u` on a convex set `s`. -/
theorem eq_zero_of_hasDerivWithinAt_mul {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {a u : ℝ → ℝ} (ha : ContinuousOn a s)
    (hu : ∀ t ∈ s, HasDerivWithinAt u (a t * u t) s t) (h0 : u t₀ = 0) :
    ∀ t ∈ s, u t = 0 := fun t ht ↦ by
  rw [eq_mul_exp_of_hasDerivWithinAt hs ht₀ ha hu t ht, h0, zero_mul]

/-- Strict positivity preservation along `u' = a * u` on a convex set `s`. -/
theorem pos_of_hasDerivWithinAt_mul {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {a u : ℝ → ℝ} (ha : ContinuousOn a s)
    (hu : ∀ t ∈ s, HasDerivWithinAt u (a t * u t) s t) (hpos : 0 < u t₀) :
    ∀ t ∈ s, 0 < u t := fun t ht ↦ by
  rw [eq_mul_exp_of_hasDerivWithinAt hs ht₀ ha hu t ht]; exact mul_pos hpos (Real.exp_pos _)

/-- Strict negativity preservation along `u' = a * u` on a convex set `s`. -/
theorem neg_of_hasDerivWithinAt_mul {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {a u : ℝ → ℝ} (ha : ContinuousOn a s)
    (hu : ∀ t ∈ s, HasDerivWithinAt u (a t * u t) s t) (hneg : u t₀ < 0) :
    ∀ t ∈ s, u t < 0 := fun t ht ↦ by
  rw [eq_mul_exp_of_hasDerivWithinAt hs ht₀ ha hu t ht]
  exact mul_neg_of_neg_of_pos hneg (Real.exp_pos _)

/-- Nonvanishing preservation along `u' = a * u` on a convex set `s`. -/
theorem ne_zero_of_hasDerivWithinAt_mul {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {a u : ℝ → ℝ} (ha : ContinuousOn a s)
    (hu : ∀ t ∈ s, HasDerivWithinAt u (a t * u t) s t) (hne : u t₀ ≠ 0) :
    ∀ t ∈ s, u t ≠ 0 := fun t ht ↦ by
  rw [eq_mul_exp_of_hasDerivWithinAt hs ht₀ ha hu t ht]
  exact mul_ne_zero hne (Real.exp_ne_zero _)

/-- Uniqueness of the zero solution for a 2×2 homogeneous linear ODE system on a convex set. -/
theorem eq_zero_of_pair_linear_hasDerivWithinAt {I : Set ℝ} (hI : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {a₁₁ a₁₂ a₂₁ a₂₂ u₁ u₂ : ℝ → ℝ}
    (ha₁₁ : ContinuousOn a₁₁ I) (ha₁₂ : ContinuousOn a₁₂ I)
    (ha₂₁ : ContinuousOn a₂₁ I) (ha₂₂ : ContinuousOn a₂₂ I)
    (hu₁ : ∀ t ∈ I, HasDerivWithinAt u₁ (a₁₁ t * u₁ t + a₁₂ t * u₂ t) I t)
    (hu₂ : ∀ t ∈ I, HasDerivWithinAt u₂ (a₂₁ t * u₁ t + a₂₂ t * u₂ t) I t)
    (h0₁ : u₁ t₀ = 0) (h0₂ : u₂ t₀ = 0) : ∀ t ∈ I, u₁ t = 0 ∧ u₂ t = 0 := fun t ht ↦ by
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ I := by
    simpa [uIcc] using hI.ordConnected.uIcc_subset ht₀ ht
  obtain ⟨M₁₁, hM₁₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha₁₁.mono hsub)
  obtain ⟨M₁₂, hM₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha₁₂.mono hsub)
  obtain ⟨M₂₁, hM₂₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha₂₁.mono hsub)
  obtain ⟨M₂₂, hM₂₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha₂₂.mono hsub)
  let M : ℝ := max (max M₁₁ M₁₂) (max M₂₁ M₂₂)
  let f : ℝ → ℝ × ℝ := fun τ ↦ (u₁ τ, u₂ τ)
  let f' : ℝ → ℝ × ℝ := fun τ ↦ (a₁₁ τ * u₁ τ + a₁₂ τ * u₂ τ, a₂₁ τ * u₁ τ + a₂₂ τ * u₂ τ)
  have hf : ∀ τ ∈ Icc (min t₀ t) (max t₀ t),
      HasDerivWithinAt f (f' τ) (Icc (min t₀ t) (max t₀ t)) τ :=
    fun τ hτ ↦ ((hu₁ τ (hsub hτ)).mono hsub).prodMk ((hu₂ τ (hsub hτ)).mono hsub)
  have hbound : ∀ τ ∈ Icc (min t₀ t) (max t₀ t), ‖f' τ‖ ≤ (2 * M) * ‖f τ‖ := fun τ hτ ↦ by
    have hb11 : |a₁₁ τ| ≤ M := (hM₁₁ τ hτ).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hb12 : |a₁₂ τ| ≤ M := (hM₁₂ τ hτ).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hb21 : |a₂₁ τ| ≤ M := (hM₂₁ τ hτ).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hb22 : |a₂₂ τ| ≤ M := (hM₂₂ τ hτ).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hb11
    have hnu₁ : |u₁ τ| ≤ ‖f τ‖ := le_max_left _ _
    have hnu₂ : |u₂ τ| ≤ ‖f τ‖ := le_max_right _ _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖a₁₁ τ * u₁ τ + a₁₂ τ * u₂ τ‖
          ≤ |a₁₁ τ| * |u₁ τ| + |a₁₂ τ| * |u₂ τ| := by
            simpa [Real.norm_eq_abs, abs_mul] using abs_add_le (a₁₁ τ * u₁ τ) (a₁₂ τ * u₂ τ)
        _ ≤ M * ‖f τ‖ + M * ‖f τ‖ := add_le_add (mul_le_mul hb11 hnu₁ (abs_nonneg _) hM0)
            (mul_le_mul hb12 hnu₂ (abs_nonneg _) hM0)
        _ = (2 * M) * ‖f τ‖ := by ring
    · calc ‖a₂₁ τ * u₁ τ + a₂₂ τ * u₂ τ‖
          ≤ |a₂₁ τ| * |u₁ τ| + |a₂₂ τ| * |u₂ τ| := by
            simpa [Real.norm_eq_abs, abs_mul] using abs_add_le (a₂₁ τ * u₁ τ) (a₂₂ τ * u₂ τ)
        _ ≤ M * ‖f τ‖ + M * ‖f τ‖ := add_le_add (mul_le_mul hb21 hnu₁ (abs_nonneg _) hM0)
            (mul_le_mul hb22 hnu₂ (abs_nonneg _) hM0)
        _ = (2 * M) * ‖f τ‖ := by ring
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hf hbound
    ⟨min_le_left _ _, le_max_left _ _⟩ (Prod.ext h0₁ h0₂) t ⟨min_le_right _ _, le_max_right _ _⟩
  exact ⟨congrArg Prod.fst hzero, congrArg Prod.snd hzero⟩

end IntegratingFactor

/-! ### 2. 6D System `(Σ₁, Σ₂, Σ₃, N₁, N₂, N₃)` -/

section System6D

/-- Normalized shear scalar `Σ² = (Σ₁² + Σ₂² + Σ₃²) / 6` in 6D variables. -/
noncomputable def sigmaSq6 (x : EuclideanSpace ℝ (Fin 6)) : ℝ := (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 6
theorem sigmaSq6_def (x : EuclideanSpace ℝ (Fin 6)) :
    sigmaSq6 x = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 6 := rfl
/-- Spatial curvature scalar `Ω_k` in 6D variables. -/
noncomputable def omegaK6 (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 - 2 * x 3 * x 4 - 2 * x 4 * x 5 - 2 * x 5 * x 3
theorem omegaK6_def (x : EuclideanSpace ℝ (Fin 6)) :
    omegaK6 x = x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 - 2 * x 3 * x 4 - 2 * x 4 * x 5 - 2 * x 5 * x 3 := rfl
/-- Curvature shear forcing term `S_α` (`α = 0, 1, 2` corresponding to indices `1, 2, 3`). -/
def shearForce6 (α : Fin 3) (n1 n2 n3 : ℝ) : ℝ :=
  match α with
  | 0 => -4 * ((n2 - n3) ^ 2 - n1 * (2 * n1 - n2 - n3))
  | 1 => -4 * ((n3 - n1) ^ 2 - n2 * (2 * n2 - n3 - n1))
  | 2 => -4 * ((n1 - n2) ^ 2 - n3 * (2 * n3 - n1 - n2))
@[simp, grind =] theorem shearForce6_zero (n1 n2 n3 : ℝ) :
    shearForce6 0 n1 n2 n3 = -4 * ((n2 - n3) ^ 2 - n1 * (2 * n1 - n2 - n3)) := rfl
@[simp, grind =] theorem shearForce6_one (n1 n2 n3 : ℝ) :
    shearForce6 1 n1 n2 n3 = -4 * ((n3 - n1) ^ 2 - n2 * (2 * n2 - n3 - n1)) := rfl
@[simp, grind =] theorem shearForce6_two (n1 n2 n3 : ℝ) :
    shearForce6 2 n1 n2 n3 = -4 * ((n1 - n2) ^ 2 - n3 * (2 * n3 - n1 - n2)) := rfl
/-- Hamiltonian constraint `1 - Σ² - Ω_k` in 6D variables. -/
noncomputable def hamiltonianConstraint6 (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  1 - sigmaSq6 x - omegaK6 x
theorem hamiltonianConstraint6_def (x : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianConstraint6 x = 1 - sigmaSq6 x - omegaK6 x := rfl
/-- Trace-free shear constraint `Σ₁ + Σ₂ + Σ₃` in 6D variables. -/
noncomputable def traceConstraint6 (x : EuclideanSpace ℝ (Fin 6)) : ℝ := x 0 + x 1 + x 2
theorem traceConstraint6_def (x : EuclideanSpace ℝ (Fin 6)) :
    traceConstraint6 x = x 0 + x 1 + x 2 := rfl
/-- Vector field of the 6D dominant vacuum Bianchi ODEs with parameter `v`. -/
noncomputable def bianchi6VF (v : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![
    4 * v * (1 - sigmaSq6 x) * x 0 + shearForce6 0 (x 3) (x 4) (x 5),
    4 * v * (1 - sigmaSq6 x) * x 1 + shearForce6 1 (x 3) (x 4) (x 5),
    4 * v * (1 - sigmaSq6 x) * x 2 + shearForce6 2 (x 3) (x 4) (x 5),
    -2 * (2 * v * sigmaSq6 x + x 0) * x 3,
    -2 * (2 * v * sigmaSq6 x + x 1) * x 4,
    -2 * (2 * v * sigmaSq6 x + x 2) * x 5
  ]
@[simp, grind =] theorem bianchi6VF_apply (v : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    bianchi6VF v x i = ![
      4 * v * (1 - sigmaSq6 x) * x 0 + shearForce6 0 (x 3) (x 4) (x 5),
      4 * v * (1 - sigmaSq6 x) * x 1 + shearForce6 1 (x 3) (x 4) (x 5),
      4 * v * (1 - sigmaSq6 x) * x 2 + shearForce6 2 (x 3) (x 4) (x 5),
      -2 * (2 * v * sigmaSq6 x + x 0) * x 3,
      -2 * (2 * v * sigmaSq6 x + x 1) * x 4,
      -2 * (2 * v * sigmaSq6 x + x 2) * x 5
    ] i := rfl
/-- Unconstrained 6D ODE solution on `I`: `γ' = bianchi6VF v γ` within `I`. -/
def IsODE6On (v : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 6)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt γ (bianchi6VF v (γ t)) I t
theorem isODE6On_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsODE6On v γ I ↔ ∀ t ∈ I, HasDerivWithinAt γ (bianchi6VF v (γ t)) I t := Iff.rfl
/-- Constrained 6D Bianchi solution on `I`: solves the ODE and satisfies both constraints. -/
def IsSolution6On (v : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 6)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt γ (bianchi6VF v (γ t)) I t ∧
    hamiltonianConstraint6 (γ t) = 0 ∧ traceConstraint6 (γ t) = 0
theorem isSolution6On_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsSolution6On v γ I ↔ ∀ t ∈ I, HasDerivWithinAt γ (bianchi6VF v (γ t)) I t ∧
      hamiltonianConstraint6 (γ t) = 0 ∧ traceConstraint6 (γ t) = 0 := Iff.rfl
/-- Any `IsSolution6On` trajectory is an `IsODE6On` trajectory. -/
theorem IsSolution6On.isODE6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hγ : IsSolution6On v γ I) : IsODE6On v γ I := fun t ht ↦ (hγ t ht).1

/-- Smoothness (`C^∞`) of the 6D vector field `bianchi6VF v`. -/
theorem contDiff_bianchi6VF (v : ℝ) : ContDiff ℝ ⊤ (bianchi6VF v) := by
  rw [contDiff_euclidean_iff]
  let c := @contDiff_coord 6
  have hsig : ContDiff ℝ ⊤ sigmaSq6 :=
    (((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2) |>.div_const 6
  intro i
  match i with
  | 0 =>
    exact ((contDiff_const.mul (contDiff_const.sub hsig)).mul (c 0)).add
      (contDiff_const.mul ((((c 4).sub (c 5)).pow 2).sub
        ((c 3).mul (((contDiff_const.mul (c 3)).sub (c 4)).sub (c 5)))))
  | 1 =>
    exact ((contDiff_const.mul (contDiff_const.sub hsig)).mul (c 1)).add
      (contDiff_const.mul ((((c 5).sub (c 3)).pow 2).sub
        ((c 4).mul (((contDiff_const.mul (c 4)).sub (c 5)).sub (c 3)))))
  | 2 =>
    exact ((contDiff_const.mul (contDiff_const.sub hsig)).mul (c 2)).add
      (contDiff_const.mul ((((c 3).sub (c 4)).pow 2).sub
        ((c 5).mul (((contDiff_const.mul (c 5)).sub (c 3)).sub (c 4)))))
  | 3 => exact (contDiff_const.mul ((contDiff_const.mul hsig).add (c 0))).mul (c 3)
  | 4 => exact (contDiff_const.mul ((contDiff_const.mul hsig).add (c 1))).mul (c 4)
  | 5 => exact (contDiff_const.mul ((contDiff_const.mul hsig).add (c 2))).mul (c 5)

/-- Continuity of `sigmaSq6 (γ t)` along a 6D ODE trajectory. -/
theorem continuousOn_sigmaSq6_of_isODE6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    {I : Set ℝ} (hγ : IsODE6On v γ I) : ContinuousOn (fun t ↦ sigmaSq6 (γ t)) I := by
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).continuousWithinAt
  exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).div_const 6

/-- Derivative of the trace constraint `Σ₁ + Σ₂ + Σ₃` along a 6D ODE trajectory. -/
theorem hasDerivWithinAt_traceConstraint6 {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi6VF v (γ t)) I t) :
    HasDerivWithinAt (fun τ ↦ traceConstraint6 (γ τ))
      (4 * v * (1 - sigmaSq6 (γ t)) * traceConstraint6 (γ t)) I t := by
  rw [hasDerivWithinAt_euclidean_iff] at ht
  refine (((ht 0).add (ht 1)).add (ht 2)).congr_deriv ?_; simp [traceConstraint6_def]; ring

/-- Propagation of `traceConstraint6 = 0` along a 6D ODE solution on a convex interval. -/
theorem traceConstraint6_eq_zero_of_isODE6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE6On v γ I)
    (h0 : traceConstraint6 (γ t₀) = 0) : ∀ t ∈ I, traceConstraint6 (γ t) = 0 :=
  eq_zero_of_hasDerivWithinAt_mul hI ht₀
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_sigmaSq6_of_isODE6On hγ)))
    (fun t ht ↦ hasDerivWithinAt_traceConstraint6 (hγ t ht)) h0

/-- Exact derivative identity for the 6D Hamiltonian constraint `1 - Σ² - Ω_k` along any 6D ODE
trajectory. -/
theorem hasDerivWithinAt_hamiltonianConstraint6_full {v : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} {t : ℝ}
    (ht : HasDerivWithinAt γ (bianchi6VF v (γ t)) I t) :
    HasDerivWithinAt (fun τ ↦ hamiltonianConstraint6 (γ τ))
      (-8 * v * sigmaSq6 (γ t) * hamiltonianConstraint6 (γ t) +
        4 / 3 * omegaK6 (γ t) * traceConstraint6 (γ t)) I t := by
  rw [hasDerivWithinAt_euclidean_iff] at ht
  have hsig := ((((ht 0).pow 2).add ((ht 1).pow 2)).add ((ht 2).pow 2)).div_const 6
  have homk := (((((ht 3).pow 2).add ((ht 4).pow 2)).add ((ht 5).pow 2)).sub
      (((ht 3).const_mul 2).mul (ht 4))).sub (((ht 4).const_mul 2).mul (ht 5)) |>.sub
      (((ht 5).const_mul 2).mul (ht 3))
  refine (((hasDerivWithinAt_const t I 1).sub hsig).sub homk).congr_deriv ?_
  simp only [Nat.cast_ofNat, bianchi6VF_apply, Matrix.cons_val,
    shearForce6_zero, shearForce6_one, shearForce6_two,
    hamiltonianConstraint6_def, traceConstraint6_def, sigmaSq6_def, omegaK6_def]; ring

/-- Derivative of `hamiltonianConstraint6` when `traceConstraint6 (γ t) = 0`. -/
theorem hasDerivWithinAt_hamiltonianConstraint6 {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi6VF v (γ t)) I t)
    (htr : traceConstraint6 (γ t) = 0) :
    HasDerivWithinAt (fun τ ↦ hamiltonianConstraint6 (γ τ))
      (-8 * v * sigmaSq6 (γ t) * hamiltonianConstraint6 (γ t)) I t := by
  simpa [htr] using hasDerivWithinAt_hamiltonianConstraint6_full ht

/-- Along a 6D ODE solution on a convex interval `I` satisfying both constraints at `t₀ ∈ I`,
both constraints hold on all of `I`. -/
theorem isSolution6On_of_isODE6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE6On v γ I)
    (hham : hamiltonianConstraint6 (γ t₀) = 0) (htr : traceConstraint6 (γ t₀) = 0) :
    IsSolution6On v γ I := by
  have htrAll := traceConstraint6_eq_zero_of_isODE6On hI ht₀ hγ htr
  have hhamAll := eq_zero_of_hasDerivWithinAt_mul hI ht₀
    (continuousOn_const.mul (continuousOn_sigmaSq6_of_isODE6On hγ))
    (fun t ht ↦ hasDerivWithinAt_hamiltonianConstraint6 (hγ t ht) (htrAll t ht)) hham
  exact fun t ht ↦ ⟨hγ t ht, hhamAll t ht, htrAll t ht⟩

/-- Flow invariance of the 6D Hamiltonian constraint on a convex interval `I`. -/
theorem hamiltonianConstraint6_eq_zero_of_isODE6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE6On v γ I)
    (hham : hamiltonianConstraint6 (γ t₀) = 0) (htr : traceConstraint6 (γ t₀) = 0) :
    ∀ t ∈ I, hamiltonianConstraint6 (γ t) = 0 :=
  fun t ht ↦ (isSolution6On_of_isODE6On hI ht₀ hγ hham htr t ht).2.1

end System6D

/-! ### 3. 5D Misner System `(Σ₊, Σ₋, N₁, N₂, N₃)` -/

section System5D

/-- Normalized shear scalar `Σ² = Σ₊² + Σ₋²` in 5D Misner variables. -/
noncomputable def sigmaSq5 (y : EuclideanSpace ℝ (Fin 5)) : ℝ := y 0 ^ 2 + y 1 ^ 2
theorem sigmaSq5_def (y : EuclideanSpace ℝ (Fin 5)) : sigmaSq5 y = y 0 ^ 2 + y 1 ^ 2 := rfl
/-- Spatial curvature scalar `Ω_k` in 5D Misner variables. -/
noncomputable def omegaK5 (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 - 2 * y 2 * y 3 - 2 * y 3 * y 4 - 2 * y 4 * y 2
theorem omegaK5_def (y : EuclideanSpace ℝ (Fin 5)) :
    omegaK5 y = y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 - 2 * y 2 * y 3 - 2 * y 3 * y 4 - 2 * y 4 * y 2 := rfl
/-- 5D Misner Hamiltonian constraint `1 - Σ² - Ω_k`. -/
noncomputable def constraint5 (y : EuclideanSpace ℝ (Fin 5)) : ℝ := 1 - sigmaSq5 y - omegaK5 y
theorem constraint5_def (y : EuclideanSpace ℝ (Fin 5)) :
    constraint5 y = 1 - sigmaSq5 y - omegaK5 y := rfl
/-- Curvature shear forcing term `S₊` in Misner variables. -/
def shearForcePlus5 (n1 n2 n3 : ℝ) : ℝ := 2 * ((n3 - n2) ^ 2 - n1 * (2 * n1 - n2 - n3))
theorem shearForcePlus5_def (n1 n2 n3 : ℝ) :
    shearForcePlus5 n1 n2 n3 = 2 * ((n3 - n2) ^ 2 - n1 * (2 * n1 - n2 - n3)) := rfl
/-- Curvature shear forcing term `S₋` in Misner variables. -/
noncomputable def shearForceMinus5 (n1 n2 n3 : ℝ) : ℝ :=
  2 * Real.sqrt 3 * (n3 - n2) * (n1 - n2 - n3)
theorem shearForceMinus5_def (n1 n2 n3 : ℝ) :
    shearForceMinus5 n1 n2 n3 = 2 * Real.sqrt 3 * (n3 - n2) * (n1 - n2 - n3) := rfl
/-- Vector field of the 5D Misner dominant vacuum Bianchi ODEs with parameter `v`. -/
noncomputable def bianchi5VF (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    4 * v * (1 - sigmaSq5 y) * y 0 + shearForcePlus5 (y 2) (y 3) (y 4),
    4 * v * (1 - sigmaSq5 y) * y 1 + shearForceMinus5 (y 2) (y 3) (y 4),
    -2 * (2 * v * sigmaSq5 y - 2 * y 0) * y 2,
    -2 * (2 * v * sigmaSq5 y + y 0 + Real.sqrt 3 * y 1) * y 3,
    -2 * (2 * v * sigmaSq5 y + y 0 - Real.sqrt 3 * y 1) * y 4
  ]
@[simp, grind =] theorem bianchi5VF_apply (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    bianchi5VF v y i = ![
      4 * v * (1 - sigmaSq5 y) * y 0 + shearForcePlus5 (y 2) (y 3) (y 4),
      4 * v * (1 - sigmaSq5 y) * y 1 + shearForceMinus5 (y 2) (y 3) (y 4),
      -2 * (2 * v * sigmaSq5 y - 2 * y 0) * y 2,
      -2 * (2 * v * sigmaSq5 y + y 0 + Real.sqrt 3 * y 1) * y 3,
      -2 * (2 * v * sigmaSq5 y + y 0 - Real.sqrt 3 * y 1) * y 4
    ] i := rfl
/-- Unconstrained 5D Misner ODE solution on `I`. -/
def IsODE5On (v : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt γ (bianchi5VF v (γ t)) I t
theorem isODE5On_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsODE5On v γ I ↔ ∀ t ∈ I, HasDerivWithinAt γ (bianchi5VF v (γ t)) I t := Iff.rfl
/-- Constrained 5D Misner solution on `I`: solves the ODE and satisfies `constraint5 = 0`. -/
def IsSolution5On (v : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt γ (bianchi5VF v (γ t)) I t ∧ constraint5 (γ t) = 0
theorem isSolution5On_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsSolution5On v γ I ↔
      ∀ t ∈ I, HasDerivWithinAt γ (bianchi5VF v (γ t)) I t ∧ constraint5 (γ t) = 0 := Iff.rfl
/-- Any `IsSolution5On` trajectory is an `IsODE5On` trajectory. -/
theorem IsSolution5On.isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hγ : IsSolution5On v γ I) : IsODE5On v γ I := fun t ht ↦ (hγ t ht).1

/-- Smoothness (`C^∞`) of the 5D Misner vector field `bianchi5VF v`. -/
theorem contDiff_bianchi5VF (v : ℝ) : ContDiff ℝ ⊤ (bianchi5VF v) := by
  rw [contDiff_euclidean_iff]
  let c := @contDiff_coord 5
  have hsig : ContDiff ℝ ⊤ sigmaSq5 := ((c 0).pow 2).add ((c 1).pow 2)
  intro i
  match i with
  | 0 =>
    exact ((contDiff_const.mul (contDiff_const.sub hsig)).mul (c 0)).add
      (contDiff_const.mul ((((c 4).sub (c 3)).pow 2).sub
        ((c 2).mul (((contDiff_const.mul (c 2)).sub (c 3)).sub (c 4)))))
  | 1 =>
    exact ((contDiff_const.mul (contDiff_const.sub hsig)).mul (c 1)).add
      ((contDiff_const.mul ((c 4).sub (c 3))).mul (((c 2).sub (c 3)).sub (c 4)))
  | 2 =>
    exact (contDiff_const.mul ((contDiff_const.mul hsig).sub (contDiff_const.mul (c 0)))).mul
      (c 2)
  | 3 =>
    exact (contDiff_const.mul (((contDiff_const.mul hsig).add (c 0)).add
      (contDiff_const.mul (c 1)))).mul (c 3)
  | 4 =>
    exact (contDiff_const.mul (((contDiff_const.mul hsig).add (c 0)).sub
      (contDiff_const.mul (c 1)))).mul (c 4)

/-- Continuity of `sigmaSq5 (γ t)` along a 5D ODE trajectory. -/
theorem continuousOn_sigmaSq5_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hγ : IsODE5On v γ I) : ContinuousOn (fun t ↦ sigmaSq5 (γ t)) I := by
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).continuousWithinAt
  exact ((hc 0).pow 2).add ((hc 1).pow 2)

/-- Derivative of the 5D Misner constraint along an ODE trajectory:
`(constraint5 (γ t))' = -8 * v * sigmaSq5 (γ t) * constraint5 (γ t)`. -/
theorem hasDerivWithinAt_constraint5 {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t) :
    HasDerivWithinAt (fun τ ↦ constraint5 (γ τ))
      (-8 * v * sigmaSq5 (γ t) * constraint5 (γ t)) I t := by
  rw [hasDerivWithinAt_euclidean_iff] at ht
  have hsig := ((ht 0).pow 2).add ((ht 1).pow 2)
  have homk := (((((ht 2).pow 2).add ((ht 3).pow 2)).add ((ht 4).pow 2)).sub
      (((ht 2).const_mul 2).mul (ht 3))).sub (((ht 3).const_mul 2).mul (ht 4)) |>.sub
      (((ht 4).const_mul 2).mul (ht 2))
  refine (((hasDerivWithinAt_const t I 1).sub hsig).sub homk).congr_deriv ?_
  simp only [Nat.cast_ofNat, bianchi5VF_apply, Matrix.cons_val,
    shearForcePlus5_def, shearForceMinus5_def, constraint5_def, sigmaSq5_def, omegaK5_def]
  ring

/-- Flow invariance of `constraint5 = 0` on a convex interval `I`. -/
theorem constraint5_eq_zero_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (h0 : constraint5 (γ t₀) = 0) : ∀ t ∈ I, constraint5 (γ t) = 0 :=
  eq_zero_of_hasDerivWithinAt_mul hI ht₀
    (continuousOn_const.mul (continuousOn_sigmaSq5_of_isODE5On hγ))
    (fun t ht ↦ hasDerivWithinAt_constraint5 (hγ t ht)) h0

/-- A 5D ODE solution on a convex interval `I` satisfying `constraint5 = 0` at `t₀ ∈ I` is a
constrained `IsSolution5On` trajectory. -/
theorem isSolution5On_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (h0 : constraint5 (γ t₀) = 0) : IsSolution5On v γ I :=
  fun t ht ↦ ⟨hγ t ht, constraint5_eq_zero_of_isODE5On hI ht₀ hγ h0 t ht⟩

end System5D

/-! ### 4. Linear Conjugacy 5D ↔ 6D -/

section MisnerConjugacy

/-- Linear map sending 5D Misner variables `(Σ₊, Σ₋, N₁, N₂, N₃)` to 6D variables
`(-2 Σ₊, Σ₊ + √3 Σ₋, Σ₊ - √3 Σ₋, N₁, N₂, N₃)`. -/
noncomputable def misnerToSix : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun y := WithLp.toLp 2 ![
    -2 * y 0, y 0 + Real.sqrt 3 * y 1, y 0 - Real.sqrt 3 * y 1, y 2, y 3, y 4
  ]
  map_add' _ _ := by
    refine euclidean_fin6_ext ?_ ?_ ?_ rfl rfl rfl <;> (simp [Matrix.cons_val]; ring)
  map_smul' _ _ := by
    refine euclidean_fin6_ext ?_ ?_ ?_ rfl rfl rfl <;> (simp [Matrix.cons_val]; ring)
  cont := let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ match i with
      | 0 => continuous_const.mul (c 0) | 1 => (c 0).add (continuous_const.mul (c 1))
      | 2 => (c 0).sub (continuous_const.mul (c 1)) | 3 => c 2 | 4 => c 3 | 5 => c 4)
@[simp, grind =] theorem misnerToSix_apply (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 6) :
    misnerToSix y i = ![-2 * y 0, y 0 + Real.sqrt 3 * y 1, y 0 - Real.sqrt 3 * y 1,
      y 2, y 3, y 4] i := rfl

/-- Inverse linear map sending 6D variables `(Σ₁, Σ₂, Σ₃, N₁, N₂, N₃)` to 5D Misner variables
`(-Σ₁ / 2, (Σ₂ - Σ₃) / (2 √3), N₁, N₂, N₃)`. -/
noncomputable def sixToMisner : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun x := WithLp.toLp 2 ![-x 0 / 2, (x 1 - x 2) / (2 * Real.sqrt 3), x 3, x 4, x 5]
  map_add' _ _ := by refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;> (simp; ring)
  map_smul' _ _ := by refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;> (simp; ring)
  cont := let c := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ match i with
      | 0 => (c 0).neg.div_const 2 | 1 => ((c 1).sub (c 2)).div_const _
      | 2 => c 3 | 3 => c 4 | 4 => c 5)
@[simp, grind =] theorem sixToMisner_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 5) :
    sixToMisner x i = ![-x 0 / 2, (x 1 - x 2) / (2 * Real.sqrt 3), x 3, x 4, x 5] i := rfl

/-- `sixToMisner` is a left inverse to `misnerToSix`. -/
@[simp, grind =] theorem sixToMisner_misnerToSix (y : EuclideanSpace ℝ (Fin 5)) :
    sixToMisner (misnerToSix y) = y := by
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl
  · simp
  · simp; field_simp [hrt3]; ring
/-- On `traceConstraint6 x = 0`, `misnerToSix` is a right inverse to `sixToMisner`. -/
theorem misnerToSix_sixToMisner {x : EuclideanSpace ℝ (Fin 6)} (hx : traceConstraint6 x = 0) :
    misnerToSix (sixToMisner x) = x := by
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [traceConstraint6_def] at hx
  refine euclidean_fin6_ext ?_ ?_ ?_ rfl rfl rfl
  · simp; ring
  · simp; field_simp [hrt3]; linarith
  · simp; field_simp [hrt3]; linarith

@[simp, grind =] theorem traceConstraint6_misnerToSix (y : EuclideanSpace ℝ (Fin 5)) :
    traceConstraint6 (misnerToSix y) = 0 := by simp [traceConstraint6_def]; ring
@[simp, grind =] theorem sigmaSq6_misnerToSix (y : EuclideanSpace ℝ (Fin 5)) :
    sigmaSq6 (misnerToSix y) = sigmaSq5 y := by
  simp [sigmaSq6_def, sigmaSq5_def]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
@[simp, grind =] theorem omegaK6_misnerToSix (y : EuclideanSpace ℝ (Fin 5)) :
    omegaK6 (misnerToSix y) = omegaK5 y := rfl
@[simp, grind =] theorem hamiltonianConstraint6_misnerToSix (y : EuclideanSpace ℝ (Fin 5)) :
    hamiltonianConstraint6 (misnerToSix y) = constraint5 y := by
  simp [hamiltonianConstraint6_def, constraint5_def]
@[simp, grind =] theorem omegaK5_sixToMisner (x : EuclideanSpace ℝ (Fin 6)) :
    omegaK5 (sixToMisner x) = omegaK6 x := rfl
theorem sigmaSq5_sixToMisner {x : EuclideanSpace ℝ (Fin 6)} (hx : traceConstraint6 x = 0) :
    sigmaSq5 (sixToMisner x) = sigmaSq6 x := by
  conv_rhs => rw [← misnerToSix_sixToMisner hx, sigmaSq6_misnerToSix]
theorem constraint5_sixToMisner {x : EuclideanSpace ℝ (Fin 6)} (hx : traceConstraint6 x = 0) :
    constraint5 (sixToMisner x) = hamiltonianConstraint6 x := by
  rw [constraint5_def, sigmaSq5_sixToMisner hx, omegaK5_sixToMisner, hamiltonianConstraint6_def]

/-- `misnerToSix` intertwines the 5D and 6D vector fields. -/
@[simp, grind =] theorem bianchi6VF_misnerToSix (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    bianchi6VF v (misnerToSix y) = misnerToSix (bianchi5VF v y) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine euclidean_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [bianchi6VF_apply, bianchi5VF_apply, misnerToSix_apply, Matrix.cons_val,
      sigmaSq6_misnerToSix, shearForce6_zero, shearForcePlus5_def]; ring
  · simp only [bianchi6VF_apply, bianchi5VF_apply, misnerToSix_apply, Matrix.cons_val,
      sigmaSq6_misnerToSix, shearForce6_one, shearForcePlus5_def, shearForceMinus5_def]
    ring_nf; rw [hsq3]; ring
  · simp only [bianchi6VF_apply, bianchi5VF_apply, misnerToSix_apply, Matrix.cons_val,
      sigmaSq6_misnerToSix, shearForce6_two, shearForcePlus5_def, shearForceMinus5_def]
    ring_nf; rw [hsq3]; ring
  all_goals simp only [bianchi6VF_apply, bianchi5VF_apply, misnerToSix_apply, Matrix.cons_val,
    sigmaSq6_misnerToSix]; ring

/-- On `traceConstraint6 x = 0`, `sixToMisner` intertwines the 6D and 5D vector fields. -/
theorem sixToMisner_bianchi6VF (v : ℝ) {x : EuclideanSpace ℝ (Fin 6)}
    (hx : traceConstraint6 x = 0) :
    sixToMisner (bianchi6VF v x) = bianchi5VF v (sixToMisner x) := by
  conv_lhs => rw [← misnerToSix_sixToMisner hx, bianchi6VF_misnerToSix, sixToMisner_misnerToSix]

/-- A 5D curve solves the 5D ODEs iff its `misnerToSix` image solves the 6D ODEs. -/
theorem isODE6On_comp_misnerToSix_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsODE6On v (misnerToSix ∘ γ) I ↔ IsODE5On v γ I := by
  have hcomp : (sixToMisner ∘ misnerToSix ∘ γ) = γ := funext fun τ ↦ sixToMisner_misnerToSix _
  exact ⟨fun h t ht ↦ by
      simpa [hcomp] using sixToMisner.hasFDerivAt.comp_hasDerivWithinAt t (h t ht),
    fun h t ht ↦ by simpa using misnerToSix.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)⟩

/-- A 5D curve is a constrained 5D solution iff its `misnerToSix` image is a constrained 6D
solution. -/
theorem isSolution6On_comp_misnerToSix_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} :
    IsSolution6On v (misnerToSix ∘ γ) I ↔ IsSolution5On v γ I := by
  have hcomp : (sixToMisner ∘ misnerToSix ∘ γ) = γ := funext fun τ ↦ sixToMisner_misnerToSix _
  exact ⟨fun h t ht ↦ ⟨by
      simpa [hcomp] using sixToMisner.hasFDerivAt.comp_hasDerivWithinAt t (h t ht).1,
      by simpa using (h t ht).2.1⟩,
    fun h t ht ↦ ⟨by simpa using misnerToSix.hasFDerivAt.comp_hasDerivWithinAt t (h t ht).1,
      by simpa using (h t ht).2, by simp⟩⟩

/-- Any constrained 6D solution projects under `sixToMisner` to a constrained 5D solution. -/
theorem isSolution5On_comp_sixToMisner_of_isSolution6On {v : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} (hγ : IsSolution6On v γ I) :
    IsSolution5On v (sixToMisner ∘ γ) I := fun t ht ↦ by
  obtain ⟨hderiv, hham, htr⟩ := hγ t ht
  have h1 := sixToMisner.hasFDerivAt.comp_hasDerivWithinAt t hderiv
  rw [sixToMisner_bianchi6VF v htr] at h1
  exact ⟨h1, by rw [Function.comp_apply, constraint5_sixToMisner htr, hham]⟩

end MisnerConjugacy

/-! ### 5. Discrete Symmetries `ℤ₂ × D₃` -/

section Symmetries

/-- Sign-reversal involution `(Σ₊, Σ₋, N₁, N₂, N₃) ↦ (Σ₊, Σ₋, -N₁, -N₂, -N₃)`. -/
noncomputable def negN5 : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun y := WithLp.toLp 2 ![y 0, y 1, -y 2, -y 3, -y 4]
  invFun y := WithLp.toLp 2 ![y 0, y 1, -y 2, -y 3, -y 4]
  left_inv _ := euclidean_fin5_ext rfl rfl (neg_neg _) (neg_neg _) (neg_neg _)
  right_inv _ := euclidean_fin5_ext rfl rfl (neg_neg _) (neg_neg _) (neg_neg _)
  map_add' _ _ := euclidean_fin5_ext rfl rfl (neg_add _ _) (neg_add _ _) (neg_add _ _)
  map_smul' c _ := euclidean_fin5_ext rfl rfl (smul_neg c _).symm (smul_neg c _).symm
    (smul_neg c _).symm
  continuous_toFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      match i with | 0 => c 0 | 1 => c 1 | 2 => (c 2).neg | 3 => (c 3).neg | 4 => (c 4).neg)
  continuous_invFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      match i with | 0 => c 0 | 1 => c 1 | 2 => (c 2).neg | 3 => (c 3).neg | 4 => (c 4).neg)

/-- Transposition involution `(Σ₊, Σ₋, N₁, N₂, N₃) ↦ (Σ₊, -Σ₋, N₁, N₃, N₂)`. -/
noncomputable def swap23Five : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun y := WithLp.toLp 2 ![y 0, -y 1, y 2, y 4, y 3]
  invFun y := WithLp.toLp 2 ![y 0, -y 1, y 2, y 4, y 3]
  left_inv _ := euclidean_fin5_ext rfl (neg_neg _) rfl rfl rfl
  right_inv _ := euclidean_fin5_ext rfl (neg_neg _) rfl rfl rfl
  map_add' _ _ := euclidean_fin5_ext rfl (neg_add _ _) rfl rfl rfl
  map_smul' c _ := euclidean_fin5_ext rfl (smul_neg c _).symm rfl rfl rfl
  continuous_toFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      match i with | 0 => c 0 | 1 => (c 1).neg | 2 => c 2 | 3 => c 4 | 4 => c 3)
  continuous_invFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      match i with | 0 => c 0 | 1 => (c 1).neg | 2 => c 2 | 3 => c 4 | 4 => c 3)

/-- Cyclic 3-rotation corresponding to permuting indices `(1, 2, 3) ↦ (2, 3, 1)`. -/
noncomputable def cycle5 : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun y := WithLp.toLp 2 ![
    -y 0 / 2 - Real.sqrt 3 * y 1 / 2, Real.sqrt 3 * y 0 / 2 - y 1 / 2, y 3, y 4, y 2
  ]
  invFun y := WithLp.toLp 2 ![
    -y 0 / 2 + Real.sqrt 3 * y 1 / 2, -Real.sqrt 3 * y 0 / 2 - y 1 / 2, y 4, y 2, y 3
  ]
  left_inv _ := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;> (dsimp; ring_nf; rw [hsq3]; ring)
  right_inv _ := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;> (dsimp; ring_nf; rw [hsq3]; ring)
  map_add' _ _ := by refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;> (simp; ring)
  map_smul' _ _ := by refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;> (simp; ring)
  continuous_toFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ match i with
      | 0 => ((c 0).neg.div_const 2).sub ((continuous_const.mul (c 1)).div_const 2)
      | 1 => ((continuous_const.mul (c 0)).div_const 2).sub ((c 1).div_const 2)
      | 2 => c 3 | 3 => c 4 | 4 => c 2)
  continuous_invFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ match i with
      | 0 => ((c 0).neg.div_const 2).add ((continuous_const.mul (c 1)).div_const 2)
      | 1 => ((continuous_const.mul (c 0)).div_const 2).sub ((c 1).div_const 2)
      | 2 => c 4 | 3 => c 2 | 4 => c 3)

/-- 6D sign-reversal symmetry `(Σ₁, Σ₂, Σ₃, N₁, N₂, N₃) ↦ (Σ₁, Σ₂, Σ₃, -N₁, -N₂, -N₃)`. -/
noncomputable def negN6 : EuclideanSpace ℝ (Fin 6) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun x := WithLp.toLp 2 ![x 0, x 1, x 2, -x 3, -x 4, -x 5]
  invFun x := WithLp.toLp 2 ![x 0, x 1, x 2, -x 3, -x 4, -x 5]
  left_inv _ := euclidean_fin6_ext rfl rfl rfl (neg_neg _) (neg_neg _) (neg_neg _)
  right_inv _ := euclidean_fin6_ext rfl rfl rfl (neg_neg _) (neg_neg _) (neg_neg _)
  map_add' _ _ := euclidean_fin6_ext rfl rfl rfl (neg_add _ _) (neg_add _ _) (neg_add _ _)
  map_smul' c _ := euclidean_fin6_ext rfl rfl rfl (smul_neg c _).symm (smul_neg c _).symm
    (smul_neg c _).symm
  continuous_toFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ match i with
      | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => (c 3).neg | 4 => (c 4).neg | 5 => (c 5).neg)
  continuous_invFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ match i with
      | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => (c 3).neg | 4 => (c 4).neg | 5 => (c 5).neg)

/-- 6D transposition symmetry swapping indices `2 ↔ 3`. -/
noncomputable def swap23Six : EuclideanSpace ℝ (Fin 6) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun x := WithLp.toLp 2 ![x 0, x 2, x 1, x 3, x 5, x 4]
  invFun x := WithLp.toLp 2 ![x 0, x 2, x 1, x 3, x 5, x 4]
  left_inv _ := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
  right_inv _ := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
  map_add' _ _ := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
  map_smul' _ _ := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
  continuous_toFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      match i with | 0 => c 0 | 1 => c 2 | 2 => c 1 | 3 => c 3 | 4 => c 5 | 5 => c 4)
  continuous_invFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      match i with | 0 => c 0 | 1 => c 2 | 2 => c 1 | 3 => c 3 | 4 => c 5 | 5 => c 4)

/-- 6D cyclic symmetry `(Σ₁, Σ₂, Σ₃, N₁, N₂, N₃) ↦ (Σ₂, Σ₃, Σ₁, N₂, N₃, N₁)`. -/
noncomputable def cycle6 : EuclideanSpace ℝ (Fin 6) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun x := WithLp.toLp 2 ![x 1, x 2, x 0, x 4, x 5, x 3]
  invFun x := WithLp.toLp 2 ![x 2, x 0, x 1, x 5, x 3, x 4]
  left_inv _ := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
  right_inv _ := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
  map_add' _ _ := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
  map_smul' _ _ := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
  continuous_toFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      match i with | 0 => c 1 | 1 => c 2 | 2 => c 0 | 3 => c 4 | 4 => c 5 | 5 => c 3)
  continuous_invFun := let c := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ)
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      match i with | 0 => c 2 | 1 => c 0 | 2 => c 1 | 3 => c 5 | 4 => c 3 | 5 => c 4)

@[simp, grind =] theorem negN5_apply (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    negN5 y i = ![y 0, y 1, -y 2, -y 3, -y 4] i := rfl
@[simp, grind =] theorem negN5_symm_eq : negN5.symm = negN5 := rfl
@[simp, grind =] theorem negN5_negN5 (y : EuclideanSpace ℝ (Fin 5)) : negN5 (negN5 y) = y :=
  negN5.symm_apply_apply y
@[simp, grind =] theorem swap23Five_apply (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    swap23Five y i = ![y 0, -y 1, y 2, y 4, y 3] i := rfl
@[simp, grind =] theorem swap23Five_symm_eq : swap23Five.symm = swap23Five := rfl
@[simp, grind =] theorem swap23Five_swap23Five (y : EuclideanSpace ℝ (Fin 5)) :
    swap23Five (swap23Five y) = y := swap23Five.symm_apply_apply y
@[simp, grind =] theorem cycle5_apply (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    cycle5 y i = ![-y 0 / 2 - Real.sqrt 3 * y 1 / 2, Real.sqrt 3 * y 0 / 2 - y 1 / 2,
      y 3, y 4, y 2] i := rfl
@[simp, grind =] theorem cycle5_symm_apply (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    cycle5.symm y i = ![-y 0 / 2 + Real.sqrt 3 * y 1 / 2, -Real.sqrt 3 * y 0 / 2 - y 1 / 2,
      y 4, y 2, y 3] i := rfl
@[simp, grind =] theorem cycle5_cycle5_cycle5 (y : EuclideanSpace ℝ (Fin 5)) :
    cycle5 (cycle5 (cycle5 y)) = y := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcb3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;>
    (simp only [cycle5_apply, Matrix.cons_val]; ring_nf; rw [hsq3, hcb3]; ring)
@[simp, grind =] theorem negN6_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    negN6 x i = ![x 0, x 1, x 2, -x 3, -x 4, -x 5] i := rfl
@[simp, grind =] theorem negN6_symm_eq : negN6.symm = negN6 := rfl
@[simp, grind =] theorem swap23Six_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    swap23Six x i = ![x 0, x 2, x 1, x 3, x 5, x 4] i := rfl
@[simp, grind =] theorem swap23Six_symm_eq : swap23Six.symm = swap23Six := rfl
@[simp, grind =] theorem cycle6_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    cycle6 x i = ![x 1, x 2, x 0, x 4, x 5, x 3] i := rfl
@[simp, grind =] theorem cycle6_symm_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    cycle6.symm x i = ![x 2, x 0, x 1, x 5, x 3, x 4] i := rfl
@[simp, grind =] theorem cycle6_cycle6_cycle6 (x : EuclideanSpace ℝ (Fin 6)) :
    cycle6 (cycle6 (cycle6 x)) = x := euclidean_fin6_ext rfl rfl rfl rfl rfl rfl

@[simp, grind =] theorem misnerToSix_negN5 (y : EuclideanSpace ℝ (Fin 5)) :
    misnerToSix (negN5 y) = negN6 (misnerToSix y) :=
  euclidean_fin6_ext rfl rfl rfl rfl rfl rfl
@[simp, grind =] theorem misnerToSix_swap23Five (y : EuclideanSpace ℝ (Fin 5)) :
    misnerToSix (swap23Five y) = swap23Six (misnerToSix y) := by
  refine euclidean_fin6_ext rfl ?_ ?_ rfl rfl rfl
  · simp; ring
  · simp
@[simp, grind =] theorem misnerToSix_cycle5 (y : EuclideanSpace ℝ (Fin 5)) :
    misnerToSix (cycle5 y) = cycle6 (misnerToSix y) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine euclidean_fin6_ext ?_ ?_ ?_ rfl rfl rfl
  · simp only [misnerToSix_apply, cycle5_apply, cycle6_apply, Matrix.cons_val]; ring
  · simp only [misnerToSix_apply, cycle5_apply, cycle6_apply, Matrix.cons_val]
    ring_nf; rw [hsq3]; ring
  · simp only [misnerToSix_apply, cycle5_apply, cycle6_apply, Matrix.cons_val]
    ring_nf; rw [hsq3]; ring
@[simp, grind =] theorem misnerToSix_cycle5_symm (y : EuclideanSpace ℝ (Fin 5)) :
    misnerToSix (cycle5.symm y) = cycle6.symm (misnerToSix y) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine euclidean_fin6_ext ?_ ?_ ?_ rfl rfl rfl
  · simp only [misnerToSix_apply, cycle5_symm_apply, cycle6_symm_apply, Matrix.cons_val]; ring
  · simp only [misnerToSix_apply, cycle5_symm_apply, cycle6_symm_apply, Matrix.cons_val]
    ring_nf; rw [hsq3]; ring
  · simp only [misnerToSix_apply, cycle5_symm_apply, cycle6_symm_apply, Matrix.cons_val]
    ring_nf; rw [hsq3]; ring
@[simp, grind =] theorem sigmaSq5_negN5 (y : EuclideanSpace ℝ (Fin 5)) :
    sigmaSq5 (negN5 y) = sigmaSq5 y := by simp [sigmaSq5_def]
@[simp, grind =] theorem omegaK5_negN5 (y : EuclideanSpace ℝ (Fin 5)) :
    omegaK5 (negN5 y) = omegaK5 y := by simp [omegaK5_def]
@[simp, grind =] theorem constraint5_negN5 (y : EuclideanSpace ℝ (Fin 5)) :
    constraint5 (negN5 y) = constraint5 y := by simp [constraint5_def]
@[simp, grind =] theorem sigmaSq5_swap23Five (y : EuclideanSpace ℝ (Fin 5)) :
    sigmaSq5 (swap23Five y) = sigmaSq5 y := by simp [sigmaSq5_def]
@[simp, grind =] theorem omegaK5_swap23Five (y : EuclideanSpace ℝ (Fin 5)) :
    omegaK5 (swap23Five y) = omegaK5 y := by simp [omegaK5_def]; ring
@[simp, grind =] theorem constraint5_swap23Five (y : EuclideanSpace ℝ (Fin 5)) :
    constraint5 (swap23Five y) = constraint5 y := by simp [constraint5_def]
@[simp, grind =] theorem sigmaSq5_cycle5 (y : EuclideanSpace ℝ (Fin 5)) :
    sigmaSq5 (cycle5 y) = sigmaSq5 y := by
  simp [sigmaSq5_def]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
@[simp, grind =] theorem omegaK5_cycle5 (y : EuclideanSpace ℝ (Fin 5)) :
    omegaK5 (cycle5 y) = omegaK5 y := by simp [omegaK5_def]; ring
@[simp, grind =] theorem constraint5_cycle5 (y : EuclideanSpace ℝ (Fin 5)) :
    constraint5 (cycle5 y) = constraint5 y := by simp [constraint5_def]
@[simp, grind =] theorem sigmaSq5_cycle5_symm (y : EuclideanSpace ℝ (Fin 5)) :
    sigmaSq5 (cycle5.symm y) = sigmaSq5 y := by
  conv_rhs => rw [← cycle5.apply_symm_apply y, sigmaSq5_cycle5]
@[simp, grind =] theorem omegaK5_cycle5_symm (y : EuclideanSpace ℝ (Fin 5)) :
    omegaK5 (cycle5.symm y) = omegaK5 y := by
  conv_rhs => rw [← cycle5.apply_symm_apply y, omegaK5_cycle5]
@[simp, grind =] theorem constraint5_cycle5_symm (y : EuclideanSpace ℝ (Fin 5)) :
    constraint5 (cycle5.symm y) = constraint5 y := by simp [constraint5_def]
@[simp, grind =] theorem traceConstraint6_negN6 (x : EuclideanSpace ℝ (Fin 6)) :
    traceConstraint6 (negN6 x) = traceConstraint6 x := by simp [traceConstraint6_def]
@[simp, grind =] theorem sigmaSq6_negN6 (x : EuclideanSpace ℝ (Fin 6)) :
    sigmaSq6 (negN6 x) = sigmaSq6 x := by simp [sigmaSq6_def]
@[simp, grind =] theorem omegaK6_negN6 (x : EuclideanSpace ℝ (Fin 6)) :
    omegaK6 (negN6 x) = omegaK6 x := by simp [omegaK6_def]
@[simp, grind =] theorem hamiltonianConstraint6_negN6 (x : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianConstraint6 (negN6 x) = hamiltonianConstraint6 x := by
  simp [hamiltonianConstraint6_def]
@[simp, grind =] theorem traceConstraint6_swap23Six (x : EuclideanSpace ℝ (Fin 6)) :
    traceConstraint6 (swap23Six x) = traceConstraint6 x := by simp [traceConstraint6_def]; ring
@[simp, grind =] theorem sigmaSq6_swap23Six (x : EuclideanSpace ℝ (Fin 6)) :
    sigmaSq6 (swap23Six x) = sigmaSq6 x := by simp [sigmaSq6_def]; ring
@[simp, grind =] theorem omegaK6_swap23Six (x : EuclideanSpace ℝ (Fin 6)) :
    omegaK6 (swap23Six x) = omegaK6 x := by simp [omegaK6_def]; ring
@[simp, grind =] theorem hamiltonianConstraint6_swap23Six (x : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianConstraint6 (swap23Six x) = hamiltonianConstraint6 x := by
  simp [hamiltonianConstraint6_def]
@[simp, grind =] theorem traceConstraint6_cycle6 (x : EuclideanSpace ℝ (Fin 6)) :
    traceConstraint6 (cycle6 x) = traceConstraint6 x := by simp [traceConstraint6_def]; ring
@[simp, grind =] theorem sigmaSq6_cycle6 (x : EuclideanSpace ℝ (Fin 6)) :
    sigmaSq6 (cycle6 x) = sigmaSq6 x := by simp [sigmaSq6_def]; ring
@[simp, grind =] theorem omegaK6_cycle6 (x : EuclideanSpace ℝ (Fin 6)) :
    omegaK6 (cycle6 x) = omegaK6 x := by simp [omegaK6_def]; ring
@[simp, grind =] theorem hamiltonianConstraint6_cycle6 (x : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianConstraint6 (cycle6 x) = hamiltonianConstraint6 x := by
  simp [hamiltonianConstraint6_def]
@[simp, grind =] theorem traceConstraint6_cycle6_symm (x : EuclideanSpace ℝ (Fin 6)) :
    traceConstraint6 (cycle6.symm x) = traceConstraint6 x := by
  conv_rhs => rw [← cycle6.apply_symm_apply x, traceConstraint6_cycle6]
@[simp, grind =] theorem sigmaSq6_cycle6_symm (x : EuclideanSpace ℝ (Fin 6)) :
    sigmaSq6 (cycle6.symm x) = sigmaSq6 x := by
  conv_rhs => rw [← cycle6.apply_symm_apply x, sigmaSq6_cycle6]
@[simp, grind =] theorem omegaK6_cycle6_symm (x : EuclideanSpace ℝ (Fin 6)) :
    omegaK6 (cycle6.symm x) = omegaK6 x := by
  conv_rhs => rw [← cycle6.apply_symm_apply x, omegaK6_cycle6]
@[simp, grind =] theorem hamiltonianConstraint6_cycle6_symm (x : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianConstraint6 (cycle6.symm x) = hamiltonianConstraint6 x := by
  simp [hamiltonianConstraint6_def]
@[simp, grind =] theorem bianchi5VF_negN5 (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    bianchi5VF v (negN5 y) = negN5 (bianchi5VF v y) := by
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [bianchi5VF_apply, negN5_apply, Matrix.cons_val, sigmaSq5_negN5,
      shearForcePlus5_def, shearForceMinus5_def]; ring)
@[simp, grind =] theorem bianchi5VF_swap23Five (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    bianchi5VF v (swap23Five y) = swap23Five (bianchi5VF v y) := by
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_
  · simp only [bianchi5VF_apply, swap23Five_apply, Matrix.cons_val, sigmaSq5_swap23Five,
      shearForcePlus5_def]; ring
  · simp only [bianchi5VF_apply, swap23Five_apply, Matrix.cons_val, sigmaSq5_swap23Five,
      shearForceMinus5_def]; ring
  · simp only [bianchi5VF_apply, swap23Five_apply, Matrix.cons_val, sigmaSq5_swap23Five]
  · simp only [bianchi5VF_apply, swap23Five_apply, Matrix.cons_val, sigmaSq5_swap23Five]; ring
  · simp only [bianchi5VF_apply, swap23Five_apply, Matrix.cons_val, sigmaSq5_swap23Five]; ring
@[simp, grind =] theorem bianchi5VF_cycle5 (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    bianchi5VF v (cycle5 y) = cycle5 (bianchi5VF v y) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_
  · simp only [bianchi5VF_apply, cycle5_apply, Matrix.cons_val, sigmaSq5_cycle5,
      shearForcePlus5_def, shearForceMinus5_def]; ring_nf; rw [hsq3]; ring
  · simp only [bianchi5VF_apply, cycle5_apply, Matrix.cons_val, sigmaSq5_cycle5,
      shearForcePlus5_def, shearForceMinus5_def]; ring_nf
  · simp only [bianchi5VF_apply, cycle5_apply, Matrix.cons_val, sigmaSq5_cycle5]; ring
  · simp only [bianchi5VF_apply, cycle5_apply, Matrix.cons_val, sigmaSq5_cycle5]
    ring_nf; rw [hsq3]; ring
  · simp only [bianchi5VF_apply, cycle5_apply, Matrix.cons_val, sigmaSq5_cycle5]
    ring_nf; rw [hsq3]; ring
@[simp, grind =] theorem bianchi5VF_cycle5_symm (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    bianchi5VF v (cycle5.symm y) = cycle5.symm (bianchi5VF v y) := by
  apply cycle5.injective; rw [cycle5.apply_symm_apply, ← bianchi5VF_cycle5, cycle5.apply_symm_apply]
@[simp, grind =] theorem bianchi6VF_negN6 (v : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    bianchi6VF v (negN6 x) = negN6 (bianchi6VF v x) := by
  refine euclidean_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [bianchi6VF_apply, negN6_apply, Matrix.cons_val, sigmaSq6_def,
      shearForce6_zero, shearForce6_one, shearForce6_two]; ring)
@[simp, grind =] theorem bianchi6VF_swap23Six (v : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    bianchi6VF v (swap23Six x) = swap23Six (bianchi6VF v x) := by
  refine euclidean_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [bianchi6VF_apply, swap23Six_apply, Matrix.cons_val, sigmaSq6_def,
      shearForce6_zero]; ring
  · simp only [bianchi6VF_apply, swap23Six_apply, Matrix.cons_val, sigmaSq6_def,
      shearForce6_one, shearForce6_two]; ring
  · simp only [bianchi6VF_apply, swap23Six_apply, Matrix.cons_val, sigmaSq6_def,
      shearForce6_one, shearForce6_two]; ring
  · simp only [bianchi6VF_apply, swap23Six_apply, Matrix.cons_val, sigmaSq6_swap23Six]
  · simp only [bianchi6VF_apply, swap23Six_apply, Matrix.cons_val, sigmaSq6_swap23Six]
  · simp only [bianchi6VF_apply, swap23Six_apply, Matrix.cons_val, sigmaSq6_swap23Six]
@[simp, grind =] theorem bianchi6VF_cycle6 (v : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    bianchi6VF v (cycle6 x) = cycle6 (bianchi6VF v x) := by
  refine euclidean_fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [bianchi6VF_apply, cycle6_apply, Matrix.cons_val, sigmaSq6_def,
      shearForce6_zero, shearForce6_one, shearForce6_two]; ring)
@[simp, grind =] theorem bianchi6VF_cycle6_symm (v : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    bianchi6VF v (cycle6.symm x) = cycle6.symm (bianchi6VF v x) := by
  apply cycle6.injective; rw [cycle6.apply_symm_apply, ← bianchi6VF_cycle6, cycle6.apply_symm_apply]

private theorem isODEOn_comp_equiv_iff {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {vf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (he : ∀ z, vf (e z) = e (vf z)) :
    (∀ t ∈ I, HasDerivWithinAt (e ∘ γ) (vf ((e ∘ γ) t)) I t) ↔
      (∀ t ∈ I, HasDerivWithinAt γ (vf (γ t)) I t) := by
  have hcomp : (e.symm ∘ e ∘ γ) = γ := funext fun τ ↦ e.symm_apply_apply (γ τ)
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have he' : e.symm (vf (e (γ t))) = vf (γ t) := by rw [he, e.symm_apply_apply]
    simpa [hcomp, Function.comp_apply, he'] using
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
  · simpa [Function.comp_apply, he] using
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)

private theorem isSolution5On_comp_equiv_iff
    (e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hc : ∀ y, constraint5 (e y) = constraint5 y)
    (he : ∀ y, bianchi5VF v (e y) = e (bianchi5VF v y)) :
    IsSolution5On v (e ∘ γ) I ↔ IsSolution5On v γ I :=
  ⟨fun h t ht ↦ ⟨(isODEOn_comp_equiv_iff e he).mp (fun τ hτ ↦ (h τ hτ).1) t ht,
      by simpa [hc] using (h t ht).2⟩,
   fun h t ht ↦ ⟨(isODEOn_comp_equiv_iff e he).mpr (fun τ hτ ↦ (h τ hτ).1) t ht,
      by simpa [hc] using (h t ht).2⟩⟩

private theorem isSolution6On_comp_equiv_iff
    (e : EuclideanSpace ℝ (Fin 6) ≃L[ℝ] EuclideanSpace ℝ (Fin 6))
    {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hh : ∀ x, hamiltonianConstraint6 (e x) = hamiltonianConstraint6 x)
    (htr : ∀ x, traceConstraint6 (e x) = traceConstraint6 x)
    (he : ∀ x, bianchi6VF v (e x) = e (bianchi6VF v x)) :
    IsSolution6On v (e ∘ γ) I ↔ IsSolution6On v γ I :=
  ⟨fun h t ht ↦ ⟨(isODEOn_comp_equiv_iff e he).mp (fun τ hτ ↦ (h τ hτ).1) t ht,
      by simpa [hh] using (h t ht).2.1, by simpa [htr] using (h t ht).2.2⟩,
   fun h t ht ↦ ⟨(isODEOn_comp_equiv_iff e he).mpr (fun τ hτ ↦ (h τ hτ).1) t ht,
      by simpa [hh] using (h t ht).2.1, by simpa [htr] using (h t ht).2.2⟩⟩

theorem isODE5On_comp_negN5_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsODE5On v (negN5 ∘ γ) I ↔ IsODE5On v γ I := isODEOn_comp_equiv_iff negN5 (bianchi5VF_negN5 v)
theorem isSolution5On_comp_negN5_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsSolution5On v (negN5 ∘ γ) I ↔ IsSolution5On v γ I :=
  isSolution5On_comp_equiv_iff negN5 constraint5_negN5 (bianchi5VF_negN5 v)
theorem isODE5On_comp_swap23Five_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsODE5On v (swap23Five ∘ γ) I ↔ IsODE5On v γ I :=
  isODEOn_comp_equiv_iff swap23Five (bianchi5VF_swap23Five v)
theorem isSolution5On_comp_swap23Five_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsSolution5On v (swap23Five ∘ γ) I ↔ IsSolution5On v γ I :=
  isSolution5On_comp_equiv_iff swap23Five constraint5_swap23Five (bianchi5VF_swap23Five v)
theorem isODE5On_comp_cycle5_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsODE5On v (cycle5 ∘ γ) I ↔ IsODE5On v γ I :=
  isODEOn_comp_equiv_iff cycle5 (bianchi5VF_cycle5 v)
theorem isSolution5On_comp_cycle5_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsSolution5On v (cycle5 ∘ γ) I ↔ IsSolution5On v γ I :=
  isSolution5On_comp_equiv_iff cycle5 constraint5_cycle5 (bianchi5VF_cycle5 v)
theorem isODE5On_comp_cycle5_symm_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} :
    IsODE5On v (cycle5.symm ∘ γ) I ↔ IsODE5On v γ I :=
  isODEOn_comp_equiv_iff cycle5.symm (bianchi5VF_cycle5_symm v)
theorem isSolution5On_comp_cycle5_symm_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} : IsSolution5On v (cycle5.symm ∘ γ) I ↔ IsSolution5On v γ I :=
  isSolution5On_comp_equiv_iff cycle5.symm constraint5_cycle5_symm (bianchi5VF_cycle5_symm v)
theorem isODE6On_comp_negN6_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsODE6On v (negN6 ∘ γ) I ↔ IsODE6On v γ I := isODEOn_comp_equiv_iff negN6 (bianchi6VF_negN6 v)
theorem isSolution6On_comp_negN6_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsSolution6On v (negN6 ∘ γ) I ↔ IsSolution6On v γ I :=
  isSolution6On_comp_equiv_iff negN6 hamiltonianConstraint6_negN6
    traceConstraint6_negN6 (bianchi6VF_negN6 v)
theorem isODE6On_comp_swap23Six_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsODE6On v (swap23Six ∘ γ) I ↔ IsODE6On v γ I :=
  isODEOn_comp_equiv_iff swap23Six (bianchi6VF_swap23Six v)
theorem isSolution6On_comp_swap23Six_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsSolution6On v (swap23Six ∘ γ) I ↔ IsSolution6On v γ I :=
  isSolution6On_comp_equiv_iff swap23Six hamiltonianConstraint6_swap23Six
    traceConstraint6_swap23Six (bianchi6VF_swap23Six v)
theorem isODE6On_comp_cycle6_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsODE6On v (cycle6 ∘ γ) I ↔ IsODE6On v γ I :=
  isODEOn_comp_equiv_iff cycle6 (bianchi6VF_cycle6 v)
theorem isSolution6On_comp_cycle6_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsSolution6On v (cycle6 ∘ γ) I ↔ IsSolution6On v γ I :=
  isSolution6On_comp_equiv_iff cycle6 hamiltonianConstraint6_cycle6
    traceConstraint6_cycle6 (bianchi6VF_cycle6 v)
theorem isODE6On_comp_cycle6_symm_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} :
    IsODE6On v (cycle6.symm ∘ γ) I ↔ IsODE6On v γ I :=
  isODEOn_comp_equiv_iff cycle6.symm (bianchi6VF_cycle6_symm v)
theorem isSolution6On_comp_cycle6_symm_iff {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    {I : Set ℝ} : IsSolution6On v (cycle6.symm ∘ γ) I ↔ IsSolution6On v γ I :=
  isSolution6On_comp_equiv_iff cycle6.symm hamiltonianConstraint6_cycle6_symm
    traceConstraint6_cycle6_symm (bianchi6VF_cycle6_symm v)

end Symmetries

end Papers.arxiv_2603_13104
