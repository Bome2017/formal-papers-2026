module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Domoshnitsky, Oleg Kupervasser,
   Anatoly Polonsky, "Integro-differential equations in angular stabilization of drone motion by
   distributed feedback control", arXiv:2607.18251 (v1), https://arxiv.org/abs/2607.18251.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_18251/README.md.
-/

public import Papers.arxiv_2607_18251.Defs
public import Papers.arxiv_2607_18251.DroneModel
public import Papers.arxiv_2607_18251.StabilityZones
public import Papers.arxiv_2607_18251.VolterraReduction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Angular Stabilization of Drone Flight by Distributed Feedback Control

Formalization of Section 5 (`drone_stability.tex`, lines 1130–1302)
together with compiling counterexamples documenting the statement discrepancies recorded in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2607_18251.droneFeedbackTerm`: distributed integral feedback control term (5.1),
  `-n_B δ_B(t) = (β₁ / n₂₂) θ(t) + β₂ ∫₀ᵗ e^{-α₂(t-s)} α(s) ds`.
- `Papers.arxiv_2607_18251.droneFeedbackTerm_eq_integral`: integral reformulation (5.1) using
  `θ(t) = θ(0) + ∫₀ᵗ (n₂₂ α(s) - f₂(s)) ds`.
- `Papers.arxiv_2607_18251.IsClosedLoopDroneODESol`: coupled 4-dimensional ODE system (5.3) for
  `(x, x', y₁, y₂)` with external perturbations `r₁(t) = -(β₁ / n₂₂) f₂(t)` and
  `r₂(t) = f₃(t) + f₂'(t) + n₃₃ f₂(t)`.
- `Papers.arxiv_2607_18251.isReducedAngularSol_closedLoop_iff_isClosedLoopDroneODESol`: exact
  equivalence between the reduced angular flight model (2.3) under feedback law (5.1) and the 4D
  ODE system (5.3).
- `Papers.arxiv_2607_18251.bounded_of_isClosedLoopDroneODESol_of_isHurwitzStable`: Bohl–Perron
  boundedness on `[0, ∞)` of solutions to (5.3) under bounded continuous disturbances `(r₁, r₂)`.
- `Papers.arxiv_2607_18251.IsSection56Stabilizer`,
  `Papers.arxiv_2607_18251.isHurwitzStable_system54Matrix_iff_isSection56Stabilizer`, and
  `Papers.arxiv_2607_18251.exists_isSection56Stabilizer_of_pos`: explicit parameter zone (5.6)
  and universal stabilization theorem for any `γ₁ > 0` and arbitrary `γ₂ ∈ ℝ`.
- `Papers.arxiv_2607_18251.example51_drone_stabilization`: formal verification of Example 5.1
  (`M = 1.6`, `γ₁ = 5.5`, `γ₂ = -30.192`, `α₂ = 6`, `β₁ = -1/6`, `β₂ = -1199/6`).
- `Papers.arxiv_2607_18251.erratum1_system49_and_system44_counterexamples` and
  `Papers.arxiv_2607_18251.erratum2_eq413_transposed_matrix_counterexample`: compiling
  counterexamples for `README.md#formalization-notes`.

## Source correspondence

- Equations (5.1), (5.2), (5.3), (5.4), (5.5), (5.6), and Example 5.1 in
  `drone_stability.tex` (lines 1130–1302).

## Formalization Notes

- Section 4.2, Theorem 4.3 (`drone_stability.tex`, lines 825–829): claims system (4.9) cannot be
  stable for `γ₁ < 0, γ₂ > 0, α > 0` (contradicting Theorem 4.4 at line 859); even for system (4.4)
  (as in Example 4.2), stabilization is possible iff `γ₁² < γ₂`.
- Section 4.3, Lemma 4.2 (`drone_stability.tex`, lines 1035–1038, eq. 4.13): the inverse matrix
  was printed transposed (`[[-α₁, α₂], [1, -1]]` instead of `[[-α₁, 1], [α₂, -1]]`).
-/

@[expose] public section

namespace Papers.arxiv_2607_18251

open Matrix Polynomial Set

/-! ### 1. Distributed Integral Feedback Law and Reduction to System (5.3)–(5.4) -/

/-- State vector `(a, b, c, d) : Fin 4 → ℝ` for the 4-dimensional closed-loop drone system. -/
def stateVec4 (a b c d : ℝ) : Fin 4 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

@[simp] theorem stateVec4_zero (a b c d : ℝ) : stateVec4 a b c d 0 = a := rfl
@[simp] theorem stateVec4_one (a b c d : ℝ) : stateVec4 a b c d 1 = b := rfl
@[simp] theorem stateVec4_two (a b c d : ℝ) : stateVec4 a b c d 2 = c := rfl
@[simp] theorem stateVec4_three (a b c d : ℝ) : stateVec4 a b c d 3 = d := rfl

/-- Action of `system54Matrix γ₁ γ₂ α₂ β₁ β₂` on a 4-dimensional state vector `(a, b, c, d)`. -/
theorem system54Matrix_mulVec_stateVec4 (γ₁ γ₂ α₂ β₁ β₂ a b c d : ℝ) :
    system54Matrix γ₁ γ₂ α₂ β₁ β₂ *ᵥ stateVec4 a b c d =
      stateVec4 b (-γ₂ * a - γ₁ * b + c + d) (β₁ * a) (β₂ * a - α₂ * d) := by
  ext i
  fin_cases i <;>
    simp [system54Matrix_apply, system411Matrix_apply, stateVec4, mulVec, dotProduct,
      Fin.sum_univ_four] <;>
    ring

/-- The distributed feedback control term `-n_B * δ_B(t)` in equation (5.1):
`(β₁ / n₂₂) * θ(t) + β₂ * ∫₀ᵗ e^{-α₂(t - s)} α(s) ds`. -/
noncomputable def droneFeedbackTerm (n₂₂ α₂ β₁ β₂ : ℝ) (θ α : ℝ → ℝ) (t : ℝ) : ℝ :=
  (β₁ / n₂₂) * θ t + β₂ * expVolterraIntegral α₂ α t

theorem droneFeedbackTerm_def (n₂₂ α₂ β₁ β₂ : ℝ) (θ α : ℝ → ℝ) :
    droneFeedbackTerm n₂₂ α₂ β₁ β₂ θ α =
      fun t ↦ (β₁ / n₂₂) * θ t + β₂ * expVolterraIntegral α₂ α t :=
  rfl

@[simp]
theorem droneFeedbackTerm_apply (n₂₂ α₂ β₁ β₂ : ℝ) (θ α : ℝ → ℝ) (t : ℝ) :
    droneFeedbackTerm n₂₂ α₂ β₁ β₂ θ α t =
      (β₁ / n₂₂) * θ t + β₂ * expVolterraIntegral α₂ α t :=
  rfl

/-- Reformulation (5.1) of the distributed feedback term by integrating `θ'(s) = n₂₂ α(s) - f₂(s)`:
`-n_B δ_B(t) = β₁ ∫₀ᵗ α(s) ds + β₂ ∫₀ᵗ e^{-α₂(t-s)} α(s) ds + ∫₀ᵗ r₁(s) ds + y₁(0)` with
`r₁(s) = -(β₁ / n₂₂) f₂(s)` and `y₁(0) = (β₁ / n₂₂) θ(0)`. -/
theorem droneFeedbackTerm_eq_integral {n₂₂ α₂ β₁ β₂ : ℝ} (hn₂₂ : n₂₂ ≠ 0)
    {f₂ α θ θ' : ℝ → ℝ} (hf₂ : Continuous f₂) (hα : Continuous α)
    (hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t)
    (hθ_eq : ∀ t : ℝ, θ' t = n₂₂ * α t - f₂ t) (t : ℝ) :
    droneFeedbackTerm n₂₂ α₂ β₁ β₂ θ α t =
      β₁ * (∫ s in (0 : ℝ)..t, α s) + β₂ * expVolterraIntegral α₂ α t +
        (∫ s in (0 : ℝ)..t, -(β₁ / n₂₂) * f₂ s) + (β₁ / n₂₂) * θ 0 := by
  have hθ'_cont : Continuous θ' := by
    have hfn : θ' = fun s ↦ n₂₂ * α s - f₂ s := funext hθ_eq
    rw [hfn]
    exact (continuous_const.mul hα).sub hf₂
  have hftc : ∫ s in (0 : ℝ)..t, θ' s = θ t - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hθ s) (hθ'_cont.intervalIntegrable 0 t)
  have hθ_val : θ t = θ 0 + ∫ s in (0 : ℝ)..t, (n₂₂ * α s - f₂ s) := by
    have hcongr : ∫ s in (0 : ℝ)..t, θ' s = ∫ s in (0 : ℝ)..t, (n₂₂ * α s - f₂ s) :=
      intervalIntegral.integral_congr fun s _ ↦ hθ_eq s
    linarith
  have hsplit :
      ∫ s in (0 : ℝ)..t, (n₂₂ * α s - f₂ s) =
        n₂₂ * (∫ s in (0 : ℝ)..t, α s) - ∫ s in (0 : ℝ)..t, f₂ s := by
    rw [intervalIntegral.integral_sub (hα.const_mul n₂₂ |>.intervalIntegrable 0 t)
      (hf₂.intervalIntegrable 0 t), intervalIntegral.integral_const_mul]
  have hr₁ :
      ∫ s in (0 : ℝ)..t, -(β₁ / n₂₂) * f₂ s = -(β₁ / n₂₂) * ∫ s in (0 : ℝ)..t, f₂ s :=
    intervalIntegral.integral_const_mul (-(β₁ / n₂₂)) f₂
  rw [droneFeedbackTerm_apply, hθ_val, hsplit, hr₁]
  field_simp [hn₂₂]
  ring

/-- Solution predicate for the 4-dimensional closed-loop ODE system (5.3):
`y₂'(t) = β₂ x(t) - α₂ y₂(t)`, `y₁'(t) = β₁ x(t) + r₁(t)`, and
`x''(t) + γ₁ x'(t) + γ₂ x(t) = y₁(t) + y₂(t) + r₂(t)`. -/
def IsClosedLoopDroneODESol (γ₁ γ₂ α₂ β₁ β₂ : ℝ)
    (r₁ r₂ x x' x'' y₁ y₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x (x' t) t ∧ HasDerivAt x' (x'' t) t ∧
    HasDerivAt y₁ (β₁ * x t + r₁ t) t ∧
    HasDerivAt y₂ (β₂ * x t - α₂ * y₂ t) t ∧
    x'' t + γ₁ * x' t + γ₂ * x t = y₁ t + y₂ t + r₂ t

@[simp]
theorem isClosedLoopDroneODESol_iff {γ₁ γ₂ α₂ β₁ β₂ : ℝ}
    {r₁ r₂ x x' x'' y₁ y₂ : ℝ → ℝ} :
    IsClosedLoopDroneODESol γ₁ γ₂ α₂ β₁ β₂ r₁ r₂ x x' x'' y₁ y₂ ↔
      ∀ t : ℝ,
        HasDerivAt x (x' t) t ∧ HasDerivAt x' (x'' t) t ∧
        HasDerivAt y₁ (β₁ * x t + r₁ t) t ∧
        HasDerivAt y₂ (β₂ * x t - α₂ * y₂ t) t ∧
        x'' t + γ₁ * x' t + γ₂ * x t = y₁ t + y₂ t + r₂ t :=
  Iff.rfl

/-- **Equivalence of closed-loop drone system (5.2) and 4D ODE system (5.3)**: under `n₂₂ ≠ 0`,
`n_B ≠ 0`, and `-n_B δ_B(t) = (β₁ / n₂₂) θ(t) + β₂ ∫₀ᵗ e^{-α₂(t-s)} α(s) ds`, a trajectory
`(α, θ)` solves the reduced angular system (2.3) if and only if
`(x, y₁, y₂) = (α, (β₁ / n₂₂) θ, β₂ ∫₀ᵗ e^{-α₂(t-s)} α(s) ds)` solves (5.3) with `y₂(0) = 0`,
`δ_B(t) = -(y₁(t) + y₂(t)) / n_B`, `r₁(t) = -(β₁ / n₂₂) f₂(t)`, and
`r₂(t) = f₃(t) + f₂'(t) + n₃₃ f₂(t)`. -/
theorem isReducedAngularSol_closedLoop_iff_isClosedLoopDroneODESol
    {n₂₂ n₃₃ n_B γ₁ γ₂ α₂ β₁ β₂ : ℝ} (hn₂₂ : n₂₂ ≠ 0) (hn_B : n_B ≠ 0)
    {δ_B f₂ f₂' f₃ α α' α'' θ θ' : ℝ → ℝ}
    (hα_cont : Continuous α)
    (hctrl : ∀ t : ℝ, -n_B * δ_B t = droneFeedbackTerm n₂₂ α₂ β₁ β₂ θ α t) :
    IsReducedAngularSol n₂₂ n₃₃ n_B γ₁ γ₂ δ_B f₂ f₂' f₃ α α' α'' θ θ' ↔
      (∀ t : ℝ, HasDerivAt θ (θ' t) t ∧ HasDerivAt f₂ (f₂' t) t ∧ θ' t = n₂₂ * α t - f₂ t) ∧
      ∃ y₂ : ℝ → ℝ, y₂ 0 = 0 ∧
        (∀ t : ℝ, δ_B t = -(((β₁ / n₂₂) * θ t) + y₂ t) / n_B) ∧
        IsClosedLoopDroneODESol γ₁ γ₂ α₂ β₁ β₂
          (fun t ↦ -(β₁ / n₂₂) * f₂ t)
          (fun t ↦ f₃ t + f₂' t + n₃₃ * f₂ t)
          α α' α'' (fun t ↦ (β₁ / n₂₂) * θ t) y₂ := by
  constructor
  · intro hred
    refine ⟨fun t ↦ ⟨(hred t).2.2.1, (hred t).2.2.2.1, (hred t).2.2.2.2.1⟩,
      fun t ↦ β₂ * expVolterraIntegral α₂ α t, ?_, ?_, fun t ↦ ?_⟩
    · simp
    · intro t
      have hc := hctrl t
      rw [droneFeedbackTerm_apply] at hc
      rw [eq_div_iff hn_B]
      linarith
    · obtain ⟨hdα, hdα', hdθ, _, hθ', hα''⟩ := hred t
      have hy₁ : HasDerivAt (fun s ↦ (β₁ / n₂₂) * θ s)
          (β₁ * α t + -(β₁ / n₂₂) * f₂ t) t := by
        refine (hdθ.const_mul (β₁ / n₂₂)).congr_deriv ?_
        rw [hθ']
        field_simp [hn₂₂]
        ring
      have hy₂ : HasDerivAt (fun s ↦ β₂ * expVolterraIntegral α₂ α s)
          (β₂ * α t - α₂ * (β₂ * expVolterraIntegral α₂ α t)) t := by
        refine ((hasDerivAt_expVolterraIntegral α₂ hα_cont t).const_mul β₂).congr_deriv ?_
        ring
      refine ⟨hdα, hdα', hy₁, hy₂, ?_⟩
      have hsub := hα''
      rw [hctrl t, droneFeedbackTerm_apply] at hsub
      linarith
  · rintro ⟨hθf, y₂, hy₂_zero, _, hode⟩ t
    obtain ⟨hdθ, hdf₂, hθ'⟩ := hθf t
    obtain ⟨hdα, hdα', _, _, hα''⟩ := hode t
    have hy₂_eq : y₂ = expVolterraIntegral α₂ (fun s ↦ β₂ * α s) :=
      eq_expVolterraIntegral_of_hasDerivAt α₂ (hα_cont.const_mul β₂) hy₂_zero
        (fun τ ↦ (hode τ).2.2.2.1.congr_deriv (by ring))
    refine ⟨hdα, hdα', hdθ, hdf₂, hθ', ?_⟩
    rw [hctrl t, droneFeedbackTerm_apply]
    have hy₂_t : y₂ t = β₂ * expVolterraIntegral α₂ α t := by
      rw [hy₂_eq, expVolterraIntegral_const_mul]
    linarith

/-- Matrix-vector reformulation of the homogeneous system (5.4) (`r₁ = 0`, `r₂ = 0`): a quadruple
`(x, x', y₁, y₂)` solves `IsClosedLoopDroneODESol γ₁ γ₂ α₂ β₁ β₂ 0 0 x x' x'' y₁ y₂` if and only if
`u(t) = stateVec4 (x t) (x' t) (y₁ t) (y₂ t)` solves `u'(t) = system54Matrix γ₁ γ₂ α₂ β₁ β₂ *ᵥ u(t)`
and `x''(t) = (x')'(t)`. -/
theorem isClosedLoopDroneODESol_zero_iff_matrix_ode
    {γ₁ γ₂ α₂ β₁ β₂ : ℝ} {x x' x'' y₁ y₂ : ℝ → ℝ} :
    IsClosedLoopDroneODESol γ₁ γ₂ α₂ β₁ β₂ 0 0 x x' x'' y₁ y₂ ↔
      (∀ t : ℝ, HasDerivAt x' (x'' t) t) ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ stateVec4 (x s) (x' s) (y₁ s) (y₂ s))
        (system54Matrix γ₁ γ₂ α₂ β₁ β₂ *ᵥ stateVec4 (x t) (x' t) (y₁ t) (y₂ t)) t := by
  constructor
  · intro h
    refine ⟨fun t ↦ (h t).2.1, fun t ↦ ?_⟩
    obtain ⟨h0, h1, h2, h3, heq⟩ := h t
    rw [system54Matrix_mulVec_stateVec4, hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · refine h1.congr_deriv ?_
      simp only [Pi.zero_apply, add_zero] at heq
      simp [stateVec4]
      linarith
    · exact h2.congr_deriv (by simp [stateVec4])
    · exact h3.congr_deriv (by simp [stateVec4])
  · rintro ⟨hx'', hu⟩ t
    have hpi := hasDerivAt_pi.1 (hu t)
    have h0 := hpi 0
    have h1 := hpi 1
    have h2 := hpi 2
    have h3 := hpi 3
    rw [system54Matrix_mulVec_stateVec4] at h0 h1 h2 h3
    simp only [stateVec4_zero, stateVec4_one, stateVec4_two, stateVec4_three] at h0 h1 h2 h3
    refine ⟨h0, hx'' t, h2.congr_deriv (by simp), h3, ?_⟩
    have h1_eq := (hx'' t).unique h1
    simp only [Pi.zero_apply]
    linarith

/-! ### 2. Bohl–Perron BIBO Boundedness of the Perturbed System (5.3) -/

/-- **Bohl–Perron BIBO stability for system (5.3)** (`drone_stability.tex`, lines 1192–1206): if the
homogeneous closed-loop matrix `system54Matrix γ₁ γ₂ α₂ β₁ β₂` is Hurwitz stable and the external
perturbations `r₁, r₂ : ℝ → ℝ` are continuous and bounded on `ℝ`, then every solution
`(x, x', y₁, y₂)` of the inhomogeneous system (5.3) has bounded state trajectory on `[0, ∞)`. -/
theorem bounded_of_isClosedLoopDroneODESol_of_isHurwitzStable
    {γ₁ γ₂ α₂ β₁ β₂ : ℝ} (hM : (system54Matrix γ₁ γ₂ α₂ β₁ β₂).IsHurwitzStable)
    {r₁ r₂ x x' x'' y₁ y₂ : ℝ → ℝ}
    (hr₁_cont : Continuous r₁) (hr₂_cont : Continuous r₂)
    (hr₁_bdd : Bornology.IsBounded (Set.range r₁))
    (hr₂_bdd : Bornology.IsBounded (Set.range r₂))
    (hsol : IsClosedLoopDroneODESol γ₁ γ₂ α₂ β₁ β₂ r₁ r₂ x x' x'' y₁ y₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖stateVec4 (x t) (x' t) (y₁ t) (y₂ t)‖ ≤ B := by
  let u : ℝ → (Fin 4 → ℝ) := fun t ↦ stateVec4 (x t) (x' t) (y₁ t) (y₂ t)
  let g : ℝ → (Fin 4 → ℝ) := fun t ↦ stateVec4 0 (r₂ t) (r₁ t) 0
  have hg_cont : Continuous g := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_const
    · exact hr₂_cont
    · exact hr₁_cont
    · exact continuous_const
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    obtain ⟨B₁, hB₁⟩ := hr₁_bdd.exists_norm_le
    obtain ⟨B₂, hB₂⟩ := hr₂_bdd.exists_norm_le
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max (max B₁ B₂) 0, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro i
    fin_cases i <;> simp only [g, stateVec4, norm_zero, le_max_iff]
    · exact Or.inr le_rfl
    · exact Or.inl (Or.inr (hB₂ (r₂ t) ⟨t, rfl⟩))
    · exact Or.inl (Or.inl (hB₁ (r₁ t) ⟨t, rfl⟩))
    · exact Or.inr le_rfl
  have hu_ode : ∀ t : ℝ, HasDerivAt u (system54Matrix γ₁ γ₂ α₂ β₁ β₂ *ᵥ u t + g t) t := by
    intro t
    obtain ⟨h0, h1, h2, h3, heq⟩ := hsol t
    rw [system54Matrix_mulVec_stateVec4, hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h0.congr_deriv (by simp [g, stateVec4])
    · exact h1.congr_deriv (by simp [g, stateVec4]; linarith)
    · exact h2.congr_deriv (by simp [g, stateVec4])
    · exact h3.congr_deriv (by simp [g, stateVec4])
  exact bounded_of_hasDerivAt_add_of_isHurwitzStable hM hg_cont hg_bdd hu_ode

/-! ### 3. Theorem 5.1: Explicit Parameter Zone (5.6) and Universal Stabilization -/

/-- Explicit stabilizing parameter region (5.6) for the closed-loop drone system (5.4):
`α₂ > max(-γ₁, -γ₂ / γ₁)`, `α₂ ≠ 0`, `-γ₁ (γ₁ α₂ + γ₂ + α₂²) < B < α₂ γ₂`,
`0 < A < (γ₁ (γ₁ α₂ + γ₂ + α₂²) + B)(α₂ γ₂ - B) / (γ₁ + α₂)²`, `β₁ = -A / α₂`, `β₂ = B - β₁`. -/
def IsSection56Stabilizer (γ₁ γ₂ α₂ β₁ β₂ : ℝ) : Prop :=
  ∃ A B : ℝ,
    max (-γ₁) (-γ₂ / γ₁) < α₂ ∧
    α₂ ≠ 0 ∧
    -γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) < B ∧
    B < α₂ * γ₂ ∧
    0 < A ∧
    A < ((γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B) * (α₂ * γ₂ - B)) / (γ₁ + α₂) ^ 2 ∧
    β₁ = -A / α₂ ∧
    β₂ = B - β₁

theorem isSection56Stabilizer_def (γ₁ γ₂ α₂ β₁ β₂ : ℝ) :
    IsSection56Stabilizer γ₁ γ₂ α₂ β₁ β₂ =
      (∃ A B : ℝ,
        max (-γ₁) (-γ₂ / γ₁) < α₂ ∧
        α₂ ≠ 0 ∧
        -γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) < B ∧
        B < α₂ * γ₂ ∧
        0 < A ∧
        A < ((γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B) * (α₂ * γ₂ - B)) / (γ₁ + α₂) ^ 2 ∧
        β₁ = -A / α₂ ∧
        β₂ = B - β₁) :=
  rfl

@[simp]
theorem isSection56Stabilizer_iff {γ₁ γ₂ α₂ β₁ β₂ : ℝ} :
    IsSection56Stabilizer γ₁ γ₂ α₂ β₁ β₂ ↔
      ∃ A B : ℝ,
        max (-γ₁) (-γ₂ / γ₁) < α₂ ∧
        α₂ ≠ 0 ∧
        -γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) < B ∧
        B < α₂ * γ₂ ∧
        0 < A ∧
        A < ((γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B) * (α₂ * γ₂ - B)) / (γ₁ + α₂) ^ 2 ∧
        β₁ = -A / α₂ ∧
        β₂ = B - β₁ :=
  Iff.rfl

/-- **Equivalence of Hurwitz conditions (5.5) and explicit parameter zone (5.6)** (Section 5,
`drone_stability.tex`, lines 1225–1242): for any `γ₁ > 0` and arbitrary `γ₂ ∈ ℝ`,
`system54Matrix γ₁ γ₂ α₂ β₁ β₂` is Hurwitz stable if and only if `(α₂, β₁, β₂)` lies in the
explicit region `IsSection56Stabilizer γ₁ γ₂ α₂ β₁ β₂`. -/
theorem isHurwitzStable_system54Matrix_iff_isSection56Stabilizer
    {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (γ₂ α₂ β₁ β₂ : ℝ) :
    (system54Matrix γ₁ γ₂ α₂ β₁ β₂).IsHurwitzStable ↔
      IsSection56Stabilizer γ₁ γ₂ α₂ β₁ β₂ := by
  rw [isHurwitzStable_system54Matrix_iff, isSection56Stabilizer_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hα₂_gt1 : -γ₁ < α₂ := by linarith
    have hα₂_gt2 : -γ₂ / γ₁ < α₂ := by
      rw [div_lt_iff₀ hγ₁]
      linarith
    have hα₂_ne : α₂ ≠ 0 := by
      intro h0
      rw [h0] at h4
      simp at h4
    refine ⟨-α₂ * β₁, β₁ + β₂, max_lt hα₂_gt1 hα₂_gt2, hα₂_ne, ?_, ?_, h4, ?_, ?_, ?_⟩
    · have hquad :
          (γ₁ + α₂) * (γ₁ * α₂ + γ₂) - (α₂ * γ₂ - (β₁ + β₂)) =
            γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + (β₁ + β₂) := by ring
      linarith
    · linarith
    · rw [lt_div_iff₀ (sq_pos_of_pos h1)]
      have hid :
          (γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + (β₁ + β₂)) * (α₂ * γ₂ - (β₁ + β₂)) -
            (-α₂ * β₁) * (γ₁ + α₂) ^ 2 =
            (γ₁ + α₂) * (γ₁ * α₂ + γ₂) * (α₂ * γ₂ - (β₁ + β₂)) -
              ((α₂ * γ₂ - (β₁ + β₂)) ^ 2 + (γ₁ + α₂) ^ 2 * (-α₂ * β₁)) := by ring
      linarith
    · field_simp [hα₂_ne]
    · ring
  · rintro ⟨A, B, hα₂, hα₂_ne, hB_low, hB_high, hA_pos, hA_high, hβ₁, hβ₂⟩
    have hα₂_gt1 : -γ₁ < α₂ := (max_lt_iff.1 hα₂).1
    have hα₂_gt2 : -γ₂ / γ₁ < α₂ := (max_lt_iff.1 hα₂).2
    have h1 : 0 < γ₁ + α₂ := by linarith
    have h2 : 0 < γ₁ * α₂ + γ₂ := by
      rw [div_lt_iff₀ hγ₁] at hα₂_gt2
      linarith
    have hB_eq : β₁ + β₂ = B := by linarith
    have hA_eq : -α₂ * β₁ = A := by
      rw [hβ₁]
      field_simp [hα₂_ne]
    have h3 : 0 < α₂ * γ₂ - (β₁ + β₂) := by linarith
    have h4 : 0 < -α₂ * β₁ := by linarith
    have h5 : α₂ * γ₂ - (β₁ + β₂) < (γ₁ + α₂) * (γ₁ * α₂ + γ₂) := by
      have hquad :
          (γ₁ + α₂) * (γ₁ * α₂ + γ₂) - (α₂ * γ₂ - B) =
            γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B := by ring
      linarith
    have h6 :
        (α₂ * γ₂ - (β₁ + β₂)) ^ 2 + (γ₁ + α₂) ^ 2 * (-α₂ * β₁) <
          (γ₁ + α₂) * (γ₁ * α₂ + γ₂) * (α₂ * γ₂ - (β₁ + β₂)) := by
      rw [lt_div_iff₀ (sq_pos_of_pos h1)] at hA_high
      have hid :
          (γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B) * (α₂ * γ₂ - B) - A * (γ₁ + α₂) ^ 2 =
            (γ₁ + α₂) * (γ₁ * α₂ + γ₂) * (α₂ * γ₂ - B) -
              ((α₂ * γ₂ - B) ^ 2 + (γ₁ + α₂) ^ 2 * A) := by ring
      rw [hB_eq, hA_eq]
      linarith
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Key interval-nonemptiness inequality in Section 5 (`drone_stability.tex`, lines 1243–1245):
when `γ₁ > 0` and `α₂ > max(-γ₁, -γ₂ / γ₁)`, we have `-γ₁ (γ₁ α₂ + γ₂ + α₂²) < α₂ γ₂`. -/
theorem section56_B_interval_nonempty {γ₁ γ₂ α₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hα₂ : max (-γ₁) (-γ₂ / γ₁) < α₂) :
    -γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) < α₂ * γ₂ := by
  have hα₂_gt1 : -γ₁ < α₂ := (max_lt_iff.1 hα₂).1
  have hα₂_gt2 : -γ₂ / γ₁ < α₂ := (max_lt_iff.1 hα₂).2
  have h1 : 0 < γ₁ + α₂ := by linarith
  have h2 : 0 < γ₁ * α₂ + γ₂ := by
    rw [div_lt_iff₀ hγ₁] at hα₂_gt2
    linarith
  have hdiff :
      α₂ * γ₂ - (-γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2)) = (γ₁ + α₂) * (γ₁ * α₂ + γ₂) := by
    ring
  have hprod : 0 < (γ₁ + α₂) * (γ₁ * α₂ + γ₂) := mul_pos h1 h2
  linarith

/-- **Theorem 5.1 (Universal Stabilization of Drone Angular Motion, lines 1225–1252)**: for every
damping parameter `γ₁ > 0` and every stiffness parameter `γ₂ ∈ ℝ` (whether subsonic `γ₂ > 0` or
supersonic `γ₂ ≤ 0`), there exist distributed feedback control parameters `(α₂, β₁, β₂)` in the
explicit zone (5.6) such that the closed-loop system (5.4) is Hurwitz stable and globally
exponentially stable. -/
theorem exists_isSection56Stabilizer_of_pos {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (γ₂ : ℝ) :
    ∃ α₂ β₁ β₂ : ℝ,
      IsSection56Stabilizer γ₁ γ₂ α₂ β₁ β₂ ∧
      (system54Matrix γ₁ γ₂ α₂ β₁ β₂).IsHurwitzStable ∧
      IsGloballyExpStable (system54Matrix γ₁ γ₂ α₂ β₁ β₂) := by
  let α₂ : ℝ := max (max (-γ₁) (-γ₂ / γ₁)) 0 + 1
  have hα₂_gt : max (-γ₁) (-γ₂ / γ₁) < α₂ := by
    dsimp only [α₂]
    linarith [le_max_left (max (-γ₁) (-γ₂ / γ₁)) 0]
  have hα₂_pos : 0 < α₂ := by
    dsimp only [α₂]
    linarith [le_max_right (max (-γ₁) (-γ₂ / γ₁)) 0]
  have hB_gap : -γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) < α₂ * γ₂ :=
    section56_B_interval_nonempty hγ₁ hα₂_gt
  let B : ℝ := (-γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + α₂ * γ₂) / 2
  have hB_low : -γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) < B := by dsimp only [B]; linarith
  have hB_high : B < α₂ * γ₂ := by dsimp only [B]; linarith
  have h1 : 0 < γ₁ + α₂ := by linarith [(max_lt_iff.1 hα₂_gt).1]
  have hnum_pos : 0 < (γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B) * (α₂ * γ₂ - B) :=
    mul_pos (by linarith) (by linarith)
  have hA_bound_pos : 0 < ((γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B) * (α₂ * γ₂ - B)) / (γ₁ + α₂) ^ 2 :=
    div_pos hnum_pos (sq_pos_of_pos h1)
  let A : ℝ := (((γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B) * (α₂ * γ₂ - B)) / (γ₁ + α₂) ^ 2) / 2
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hA_high : A < ((γ₁ * (γ₁ * α₂ + γ₂ + α₂ ^ 2) + B) * (α₂ * γ₂ - B)) / (γ₁ + α₂) ^ 2 := by
    dsimp only [A]; linarith
  let β₁ : ℝ := -A / α₂
  let β₂ : ℝ := B - β₁
  have hsec : IsSection56Stabilizer γ₁ γ₂ α₂ β₁ β₂ :=
    ⟨A, B, hα₂_gt, hα₂_pos.ne', hB_low, hB_high, hA_pos, hA_high, rfl, rfl⟩
  have hhur : (system54Matrix γ₁ γ₂ α₂ β₁ β₂).IsHurwitzStable :=
    (isHurwitzStable_system54Matrix_iff_isSection56Stabilizer hγ₁ γ₂ α₂ β₁ β₂).2 hsec
  exact ⟨α₂, β₁, β₂, hsec, hhur, isGloballyExpStable_of_isHurwitzStable hhur⟩

/-! ### 4. Example 5.1: Supersonic Drone Stabilization Witness -/

/-- **Example 5.1 (`drone_stability.tex`, lines 1254–1288)**: for the supersonic drone parameters
`n₀ = 0.68`, `n₃₃ = 2.42`, `n₂₂ = 2.4`, `n₃₂ = -36` (`γ₁ = 5.5`, `γ₂ = -30.192`) and distributed
controller parameters `α₂ = 6`, `β₁ = -1 / 6`, `β₂ = -1199 / 6` (`B = -200`, `A = 1`), the
closed-loop system (5.4) lies in the stabilization zone (5.6), is Hurwitz stable, and is globally
exponentially stable. -/
theorem example51_drone_stabilization :
    reducedDampingCoeff (68 / 100) (242 / 100) (24 / 10) = 55 / 10 ∧
    reducedStiffnessCoeff (-36) (242 / 100) (24 / 10) = -30192 / 1000 ∧
    IsSection56Stabilizer (55 / 10) (-30192 / 1000) 6 (-1 / 6) (-1199 / 6) ∧
    (system54Matrix (55 / 10) (-30192 / 1000) 6 (-1 / 6) (-1199 / 6)).IsHurwitzStable ∧
    IsGloballyExpStable (system54Matrix (55 / 10) (-30192 / 1000) 6 (-1 / 6) (-1199 / 6)) := by
  have hγ₁ : reducedDampingCoeff (68 / 100) (242 / 100) (24 / 10) = 55 / 10 := by
    simp only [reducedDampingCoeff_apply]
    norm_num
  have hγ₂ : reducedStiffnessCoeff (-36) (242 / 100) (24 / 10) = -30192 / 1000 := by
    simp only [reducedStiffnessCoeff_apply]
    norm_num
  have hsec : IsSection56Stabilizer (55 / 10) (-30192 / 1000) 6 (-1 / 6) (-1199 / 6) := by
    refine ⟨1, -200, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
    rw [max_lt_iff]
    constructor <;> norm_num
  have hhur :
      (system54Matrix (55 / 10) (-30192 / 1000) 6 (-1 / 6) (-1199 / 6)).IsHurwitzStable :=
    (isHurwitzStable_system54Matrix_iff_isSection56Stabilizer
      (by norm_num) (-30192 / 1000) 6 (-1 / 6) (-1199 / 6)).2 hsec
  exact ⟨hγ₁, hγ₂, hsec, hhur, isGloballyExpStable_of_isHurwitzStable hhur⟩

/-! ### 5. Compiling Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

/-- **Counterexample for Section 4.2, Theorem 4.3 (`drone_stability.tex`, lines 825–829)**:
1. For system (4.9) (literally named in Theorem 4.3), `(γ₁, γ₂, α, β) = (-2, 4, 5, -15)` satisfies
   `γ₁ < 0`, `0 < γ₂`, `0 < α`, yet `system49Matrix (-2) 4 5 (-15)` is Hurwitz stable and globally
   exponentially stable.
2. Even for system (4.4) (analyzed in Example 4.2), `(γ₁, γ₂, α, β) = (-1, 2, 3 / 2, 23 / 8)`
   satisfies `γ₁ < 0`, `0 < γ₂`, `0 < α`, yet `system44Matrix (-1) 2 (3 / 2) (23 / 8)` has
   characteristic polynomial `X ^ 3 + C (1 / 2) * X ^ 2 + C (1 / 2) * X + C (1 / 8)` and is Hurwitz
   stable and globally exponentially stable (showing the sharp threshold `γ₁² < γ₂`). -/
theorem erratum1_system49_and_system44_counterexamples :
    ((-2 : ℝ) < 0 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 5 ∧
      (system49Matrix (-2) 4 5 (-15)).IsHurwitzStable ∧
      IsGloballyExpStable (system49Matrix (-2) 4 5 (-15))) ∧
    ((-1 : ℝ) < 0 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < (3 / 2 : ℝ) ∧
      (system44Matrix (-1) 2 (3 / 2) (23 / 8)).IsHurwitzStable ∧
      IsGloballyExpStable (system44Matrix (-1) 2 (3 / 2) (23 / 8))) := by
  have h49 : (system49Matrix (-2) 4 5 (-15)).IsHurwitzStable := example47_system49Matrix_stable.1
  have h44 : (system44Matrix (-1) 2 (3 / 2) (23 / 8)).IsHurwitzStable := by
    rw [isHurwitzStable_system44Matrix_iff]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨⟨by linarith, by linarith, by linarith, h49,
      isGloballyExpStable_of_isHurwitzStable h49⟩,
    ⟨by linarith, by linarith, by linarith, h44,
      isGloballyExpStable_of_isHurwitzStable h44⟩⟩

/-- **Counterexample for Section 4.3, Lemma 4.2 (`drone_stability.tex`, lines 1035–1038,
eq. 4.13)**: for `γ₁ = -2`, `γ₂ = -5`, `α₁ = 4`, `α₂ = 8`, `u₁ = 2`, `v₁ = 1 / 10`, the parameters
`(α₁, α₂)` and `(u₁, v₁)` satisfy all hypotheses of Lemma 4.1 and Lemma 4.2, yet the printed
transposed matrix `[[-α₁, α₂], [1, -1]] / (α₂ - α₁)` produces `(β₁_bad, β₂_bad) = (-194.2, 8.525)`
for which `β₁_bad + β₂_bad = -185.675 ≠ -126 = C - u₁` and
`system411Matrix (-2) (-5) 4 8 β₁_bad β₂_bad` is NOT Hurwitz stable. -/
theorem erratum2_eq413_transposed_matrix_counterexample :
    let γ₁ : ℝ := -2
    let γ₂ : ℝ := -5
    let α₁ : ℝ := 4
    let α₂ : ℝ := 8
    let C : ℝ := α₁ * α₂ * γ₁ + α₁ * γ₂ + α₂ * γ₂
    let D : ℝ := α₁ * α₂ * γ₂
    let u₁ : ℝ := 2
    let v₁ : ℝ := 1 / 10
    let β₁_bad : ℝ := (-α₁ * (C - u₁) + α₂ * (D - v₁)) / (α₂ - α₁)
    let β₂_bad : ℝ := ((C - u₁) - (D - v₁)) / (α₂ - α₁)
    β₁_bad + β₂_bad ≠ C - u₁ ∧
    ¬ (system411Matrix γ₁ γ₂ α₁ α₂ β₁_bad β₂_bad).IsHurwitzStable := by
  dsimp only
  constructor
  · norm_num
  · rw [isHurwitzStable_system411Matrix_iff]
    rintro ⟨_, _, _, _, h5, _⟩
    norm_num at h5

end Papers.arxiv_2607_18251
