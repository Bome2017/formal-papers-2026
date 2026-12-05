module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded
   Scheduler", arXiv:2606.01827 (main.tex), https://arxiv.org/abs/2606.01827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2606_01827.Basic

/-!
# USAM Update Operators and Auxiliary Convex-Smooth Bounds

Formalization of the Gradient Descent Polyak step size (`\eqref{eq:ps}`), the Stochastic Polyak
Step size (`\eqref{eq:sps}`), the normalized and unnormalized Sharpness-Aware Minimization
(`SAM` and `USAM`, `\eqref{eq:nsam}` and `\eqref{eq:usam}`) operators, the general one-step
squared-distance expansion for perturbed gradient steps, and the auxiliary inequalities of
Appendix B.2 on complete real
inner product spaces.

## Main declarations

- Classical Polyak rules: `Papers.arxiv_2606_01827.gdPolyakStepsize`,
  `Papers.arxiv_2606_01827.gdStochPolyakStepsize`,
  `Papers.arxiv_2606_01827.gdStochPolyakStepsize_eq_spsStepsize`.
- Perturbation and update operators: `Papers.arxiv_2606_01827.usamPerturb`,
  `Papers.arxiv_2606_01827.usamStep`, `Papers.arxiv_2606_01827.nsamPerturb`,
  `Papers.arxiv_2606_01827.nsamStep`, `Papers.arxiv_2606_01827.norm_nsamPerturb_sub_eq`,
  `Papers.arxiv_2606_01827.inner_grad_nsamPerturb_sub_optimal`.
- One-step squared-distance expansions: `Papers.arxiv_2606_01827.norm_sub_smul_grad_sub_sq`,
  `Papers.arxiv_2606_01827.norm_sub_smul_grad_sub_sq_le_of_convexOn`,
  `Papers.arxiv_2606_01827.norm_usamStep_sub_sq_le_of_convexOn`.
- Appendix B.2 auxiliary inequalities: `Papers.arxiv_2606_01827.usam_convex_inner_grad_ge`,
  `Papers.arxiv_2606_01827.usam_convex_mul_inner_grad_ge`,
  `Papers.arxiv_2606_01827.usam_smooth_inner_grad_le`,
  `Papers.arxiv_2606_01827.usam_smooth_mul_inner_grad_le`,
  `Papers.arxiv_2606_01827.usam_smooth_norm_grad_bounds`,
  `Papers.arxiv_2606_01827.usam_convex_smooth_bounds`,
  `Papers.arxiv_2606_01827.usam_norm_grad_le_norm_grad_perturb`,
  `Papers.arxiv_2606_01827.usam_inner_grad_le_norm_grad_perturb_sq`.

## Source correspondence

Formalizes Section 1 (`\eqref{eq:nsam}`, `\eqref{eq:usam}`, `\eqref{eq:usam-1}`,
`\eqref{eq:usam-2}`), Section 2.1 (`\eqref{eq:ps}`, `\eqref{eq:sps}`), Section 2.2 / Section 4.3
squared-distance expansion, and Appendix B.2 (`\label{lem:convex}`, `\eqref{eq:lem-convex-1}`,
`\eqref{eq:lem-convex-2}`,
`\eqref{eq:lem-smooth-1}`–`\eqref{eq:lem-smooth-3}`,
`\eqref{eq:lem-main-1}`–`\eqref{eq:lem-main-4}`) of `main.tex`
(`arXiv:2606.01827`).

## Formalization Notes

None for the declarations in this file (note that `0 ≤ ρ` is a standing assumption for the
sharpness radius throughout the paper and is made explicit wherever inequalities depend on the sign
of `ρ`).
-/

public section

open Set
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2606_01827

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Classical deterministic Polyak step size for Gradient Descent:
`(f x - fStar) / ‖∇ f x‖ ^ 2`, defined via `TauCeti.polyakStepsize`. -/
noncomputable def gdPolyakStepsize (f : E → ℝ) (fStar : ℝ) (x : E) : ℝ :=
  TauCeti.polyakStepsize 1 fStar f (∇ f x) x

/-- Definitional formula for `Papers.arxiv_2606_01827.gdPolyakStepsize`. -/
theorem gdPolyakStepsize_def (f : E → ℝ) (fStar : ℝ) (x : E) :
    gdPolyakStepsize f fStar x = (f x - fStar) / ‖∇ f x‖ ^ 2 := by
  simp [gdPolyakStepsize, TauCeti.polyakStepsize_def]

/-- Bridge identifying `gdPolyakStepsize` with `TauCeti.polyakStepsize`. -/
theorem gdPolyakStepsize_eq_tauCeti (f : E → ℝ) (fStar : ℝ) (x : E) :
    gdPolyakStepsize f fStar x = TauCeti.polyakStepsize 1 fStar f (∇ f x) x := by
  rfl

/-- At a stationary point `∇ f x = 0`, `gdPolyakStepsize` evaluates to `0`. -/
@[simp, grind =]
theorem gdPolyakStepsize_of_grad_eq_zero {f : E → ℝ} (fStar : ℝ) {x : E} (hx : ∇ f x = 0) :
    gdPolyakStepsize f fStar x = 0 := by
  simp [gdPolyakStepsize_def, hx]

/-- At an optimal value `f x = fStar`, `gdPolyakStepsize` vanishes. -/
@[simp, grind =]
theorem gdPolyakStepsize_of_eq {f : E → ℝ} {fStar : ℝ} {x : E} (hx : f x = fStar) :
    gdPolyakStepsize f fStar x = 0 := by
  simp [gdPolyakStepsize_def, hx]

/-- Stochastic Polyak Step size `SPS_max` for SGD:
`min ((f_S x - ellStar) / ‖∇ f_S x‖ ^ 2) γ_b`, built on `TauCeti.spsUncappedStepsize`. -/
noncomputable def gdStochPolyakStepsize (f_S : E → ℝ) (ellStar γ_b : ℝ) (x : E) : ℝ :=
  min (TauCeti.spsUncappedStepsize 1 ellStar f_S (∇ f_S x) x) γ_b

/-- Definitional formula for `Papers.arxiv_2606_01827.gdStochPolyakStepsize`. -/
theorem gdStochPolyakStepsize_def (f_S : E → ℝ) (ellStar γ_b : ℝ) (x : E) :
    gdStochPolyakStepsize f_S ellStar γ_b x = min ((f_S x - ellStar) / ‖∇ f_S x‖ ^ 2) γ_b := by
  simp [gdStochPolyakStepsize, TauCeti.spsUncappedStepsize_def]

/-- When `0 ≤ γ_b`, `gdStochPolyakStepsize` agrees everywhere with `TauCeti.spsStepsize`. -/
theorem gdStochPolyakStepsize_eq_spsStepsize {f_S : E → ℝ} (ellStar : ℝ) {γ_b : ℝ}
    (hγb : 0 ≤ γ_b) (x : E) :
    gdStochPolyakStepsize f_S ellStar γ_b x =
      TauCeti.spsStepsize 1 γ_b ellStar f_S (∇ f_S x) x := by
  by_cases hx : ∇ f_S x = 0
  · simp [gdStochPolyakStepsize_def, hx, hγb]
  · rw [TauCeti.spsStepsize_of_ne_zero 1 γ_b ellStar f_S x hx, gdStochPolyakStepsize]

/-- At a stationary point `∇ f_S x = 0` with `0 ≤ γ_b`, `gdStochPolyakStepsize` evaluates to
`0`. -/
@[simp, grind =]
theorem gdStochPolyakStepsize_of_grad_eq_zero {f_S : E → ℝ} (ellStar : ℝ) {γ_b : ℝ}
    (hγb : 0 ≤ γ_b) {x : E} (hx : ∇ f_S x = 0) :
    gdStochPolyakStepsize f_S ellStar γ_b x = 0 := by
  simp [gdStochPolyakStepsize_def, hx, hγb]

/-- Unnormalized SAM perturbation `e = x + ρ • ∇ f x`. -/
noncomputable def usamPerturb (f : E → ℝ) (ρ : ℝ) (x : E) : E :=
  x + ρ • ∇ f x

/-- Definitional formula for `Papers.arxiv_2606_01827.usamPerturb`. -/
theorem usamPerturb_def (f : E → ℝ) (ρ : ℝ) (x : E) :
    usamPerturb f ρ x = x + ρ • ∇ f x := by
  rfl

/-- With sharpness radius `ρ = 0`, `usamPerturb` reduces to the identity. -/
@[simp, grind =]
theorem usamPerturb_zero_rho (f : E → ℝ) (x : E) : usamPerturb f 0 x = x := by
  simp [usamPerturb_def]

/-- At a stationary point `∇ f x = 0`, `usamPerturb` leaves `x` fixed. -/
@[simp, grind =]
theorem usamPerturb_of_grad_eq_zero {f : E → ℝ} (ρ : ℝ) {x : E} (hx : ∇ f x = 0) :
    usamPerturb f ρ x = x := by
  simp [usamPerturb_def, hx]

/-- Single USAM update step `x - γ • ∇ f (x + ρ • ∇ f x)`. -/
noncomputable def usamStep (f : E → ℝ) (ρ γ : ℝ) (x : E) : E :=
  x - γ • ∇ f (usamPerturb f ρ x)

/-- Definitional formula for `Papers.arxiv_2606_01827.usamStep`. -/
theorem usamStep_def (f : E → ℝ) (ρ γ : ℝ) (x : E) :
    usamStep f ρ γ x = x - γ • ∇ f (usamPerturb f ρ x) := by
  rfl

/-- With step size `γ = 0`, `usamStep` leaves `x` fixed. -/
@[simp, grind =]
theorem usamStep_zero_gamma (f : E → ℝ) (ρ : ℝ) (x : E) : usamStep f ρ 0 x = x := by
  simp [usamStep_def]

/-- With sharpness radius `ρ = 0`, `usamStep` reduces to the gradient descent step. -/
@[simp, grind =]
theorem usamStep_zero_rho (f : E → ℝ) (γ : ℝ) (x : E) :
    usamStep f 0 γ x = x - γ • ∇ f x := by
  simp [usamStep_def]

/-- At a stationary point `∇ f x = 0`, `usamStep` leaves `x` fixed. -/
@[simp, grind =]
theorem usamStep_of_grad_eq_zero {f : E → ℝ} (ρ γ : ℝ) {x : E} (hx : ∇ f x = 0) :
    usamStep f ρ γ x = x := by
  simp [usamStep_def, hx]

/-- Normalized SAM perturbation `e = x + (ρ / ‖∇ f x‖) • ∇ f x`. -/
noncomputable def nsamPerturb (f : E → ℝ) (ρ : ℝ) (x : E) : E :=
  x + (ρ / ‖∇ f x‖) • ∇ f x

/-- Definitional formula for `Papers.arxiv_2606_01827.nsamPerturb`. -/
theorem nsamPerturb_def (f : E → ℝ) (ρ : ℝ) (x : E) :
    nsamPerturb f ρ x = x + (ρ / ‖∇ f x‖) • ∇ f x := by
  rfl

/-- With sharpness radius `ρ = 0`, `nsamPerturb` reduces to the identity. -/
@[simp, grind =]
theorem nsamPerturb_zero_rho (f : E → ℝ) (x : E) : nsamPerturb f 0 x = x := by
  simp [nsamPerturb_def]

/-- At a stationary point `∇ f x = 0`, `nsamPerturb` leaves `x` fixed. -/
@[simp, grind =]
theorem nsamPerturb_of_grad_eq_zero {f : E → ℝ} (ρ : ℝ) {x : E} (hx : ∇ f x = 0) :
    nsamPerturb f ρ x = x := by
  simp [nsamPerturb_def, hx]

/-- At any point with `∇ f x ≠ 0` and `0 ≤ ρ`, the normalized SAM perturbation has exact radius
`‖nsamPerturb f ρ x - x‖ = ρ`. -/
theorem norm_nsamPerturb_sub_eq {f : E → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E} (hx : ∇ f x ≠ 0) :
    ‖nsamPerturb f ρ x - x‖ = ρ := by
  have hgn : 0 < ‖∇ f x‖ := norm_pos_iff.mpr hx
  rw [nsamPerturb_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hρ hgn.le),
    div_mul_cancel₀ _ hgn.ne']

/-- First-order Taylor inner maximization characterization of normalized SAM: for `0 ≤ ρ`,
`nsamPerturb f ρ x - x` lies in the closed `ρ`-ball (`‖nsamPerturb f ρ x - x‖ ≤ ρ`), attains
`⟪∇ f x, nsamPerturb f ρ x - x⟫_ℝ = ρ * ‖∇ f x‖`, and maximizes `⟪∇ f x, ε⟫_ℝ` over all `ε : E`
with `‖ε‖ ≤ ρ`. -/
theorem inner_grad_nsamPerturb_sub_optimal (f : E → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ‖nsamPerturb f ρ x - x‖ ≤ ρ ∧
      ⟪∇ f x, nsamPerturb f ρ x - x⟫_ℝ = ρ * ‖∇ f x‖ ∧
      ∀ ε : E, ‖ε‖ ≤ ρ → ⟪∇ f x, ε⟫_ℝ ≤ ρ * ‖∇ f x‖ := by
  refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
  · by_cases hx : ∇ f x = 0
    · simpa [hx] using hρ
    · exact (norm_nsamPerturb_sub_eq hρ hx).le
  · by_cases hx : ∇ f x = 0
    · simp [hx]
    · have hgn : ‖∇ f x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      rw [nsamPerturb_def, add_sub_cancel_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hgn]
  · calc ⟪∇ f x, ε⟫_ℝ
        ≤ ‖∇ f x‖ * ‖ε‖ := real_inner_le_norm _ _
      _ ≤ ‖∇ f x‖ * ρ := mul_le_mul_of_nonneg_left hε (norm_nonneg _)
      _ = ρ * ‖∇ f x‖ := mul_comm _ _

/-- Single normalized SAM update step `x - γ • ∇ f (nsamPerturb f ρ x)`. -/
noncomputable def nsamStep (f : E → ℝ) (ρ γ : ℝ) (x : E) : E :=
  x - γ • ∇ f (nsamPerturb f ρ x)

/-- Definitional formula for `Papers.arxiv_2606_01827.nsamStep`. -/
theorem nsamStep_def (f : E → ℝ) (ρ γ : ℝ) (x : E) :
    nsamStep f ρ γ x = x - γ • ∇ f (nsamPerturb f ρ x) := by
  rfl

/-- With step size `γ = 0`, `nsamStep` leaves `x` fixed. -/
@[simp, grind =]
theorem nsamStep_zero_gamma (f : E → ℝ) (ρ : ℝ) (x : E) : nsamStep f ρ 0 x = x := by
  simp [nsamStep_def]

/-- With sharpness radius `ρ = 0`, `nsamStep` reduces to the gradient descent step. -/
@[simp, grind =]
theorem nsamStep_zero_rho (f : E → ℝ) (γ : ℝ) (x : E) :
    nsamStep f 0 γ x = x - γ • ∇ f x := by
  simp [nsamStep_def]

/-- At a stationary point `∇ f x = 0`, `nsamStep` leaves `x` fixed. -/
@[simp, grind =]
theorem nsamStep_of_grad_eq_zero {f : E → ℝ} (ρ γ : ℝ) {x : E} (hx : ∇ f x = 0) :
    nsamStep f ρ γ x = x := by
  simp [nsamStep_def, hx]

end Operators

section OneStepExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact squared-distance expansion for an arbitrary perturbed gradient step `x - γ • ∇ f e`
around a reference point `xStar`. -/
theorem norm_sub_smul_grad_sub_sq (f : E → ℝ) (x xStar e : E) (γ : ℝ) :
    ‖(x - γ • ∇ f e) - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 =
      -2 * γ * (⟪∇ f e, e - xStar⟫_ℝ - ⟪∇ f e, e - x⟫_ℝ) + γ ^ 2 * ‖∇ f e‖ ^ 2 := by
  have hdiff : (x - γ • ∇ f e) - xStar = (x - xStar) - γ • ∇ f e := by abel
  have hinner : ⟪x - xStar, ∇ f e⟫_ℝ = ⟪∇ f e, e - xStar⟫_ℝ - ⟪∇ f e, e - x⟫_ℝ := by
    rw [real_inner_comm, ← inner_sub_right]
    congr 1
    abel
  rw [hdiff, norm_sub_sq_real, real_inner_smul_right, hinner, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Convex one-step squared-distance upper bound for any perturbed gradient step `x - γ • ∇ f e`
with `0 ≤ γ`. -/
theorem norm_sub_smul_grad_sub_sq_le_of_convexOn {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    {γ : ℝ} (hγ : 0 ≤ γ) (x xStar e : E) :
    ‖(x - γ • ∇ f e) - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -2 * γ * (f e - f xStar - ⟪∇ f e, e - x⟫_ℝ) + γ ^ 2 * ‖∇ f e‖ ^ 2 := by
  rw [norm_sub_smul_grad_sub_sq]
  have hconv := (convexOn_iff_tangent_grad hf_diff).mp hf_conv xStar e
  have hinner : f e - f xStar ≤ ⟪∇ f e, e - xStar⟫_ℝ := by
    have hrew : e - xStar = -(xStar - e) := by abel
    rw [hrew, inner_neg_right]
    linarith
  have hmul : 2 * γ * (f e - f xStar - ⟪∇ f e, e - x⟫_ℝ) ≤
      2 * γ * (⟪∇ f e, e - xStar⟫_ℝ - ⟪∇ f e, e - x⟫_ℝ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hinner _) (mul_nonneg zero_le_two hγ)
  linarith

/-- Convex one-step squared-distance upper bound specialized to `usamStep f ρ γ x`. -/
theorem norm_usamStep_sub_sq_le_of_convexOn {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    {ρ γ : ℝ} (hγ : 0 ≤ γ) (x xStar : E) :
    ‖usamStep f ρ γ x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -2 * γ * (f (usamPerturb f ρ x) - f xStar -
        ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ) +
        γ ^ 2 * ‖∇ f (usamPerturb f ρ x)‖ ^ 2 := by
  have h := norm_sub_smul_grad_sub_sq_le_of_convexOn hf_conv hf_diff hγ x xStar
    (usamPerturb f ρ x)
  have heq : ⟪∇ f (usamPerturb f ρ x), usamPerturb f ρ x - x⟫_ℝ =
      ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ := by
    rw [usamPerturb_def, add_sub_cancel_left, real_inner_smul_right]
  rwa [← usamStep_def, heq] at h

end OneStepExpansion

section AuxiliaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Convex gradient-alignment lower bound for USAM: for convex differentiable `f` and `0 ≤ ρ`,
`‖∇ f x‖ ^ 2 ≤ ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ`. -/
theorem usam_convex_inner_grad_ge {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ‖∇ f x‖ ^ 2 ≤ ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp
  · have hmono := (convexOn_iff_mono_grad hf_diff).mp hf_conv (usamPerturb f ρ x) x
    have heq : usamPerturb f ρ x - x = ρ • ∇ f x := by
      rw [usamPerturb_def, add_sub_cancel_left]
    rw [heq, real_inner_smul_right] at hmono
    have hinner_nn : 0 ≤ ⟪∇ f (usamPerturb f ρ x) - ∇ f x, ∇ f x⟫_ℝ :=
      nonneg_of_mul_nonneg_right hmono hρ_pos
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hinner_nn
    linarith

/-- Convex perturbation value-increase upper bound for USAM: for convex differentiable `f` and
any `ρ : ℝ`, `f (usamPerturb f ρ x) - f x ≤ ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ`. -/
theorem usam_convex_mul_inner_grad_ge {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (ρ : ℝ) (x : E) :
    f (usamPerturb f ρ x) - f x ≤ ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ := by
  have htan := (convexOn_iff_tangent_grad hf_diff).mp hf_conv x (usamPerturb f ρ x)
  have heq : x - usamPerturb f ρ x = -(ρ • ∇ f x) := by
    rw [usamPerturb_def]
    abel
  rw [heq, inner_neg_right, real_inner_smul_right] at htan
  linarith

/-- Smooth gradient-alignment upper bound for USAM: for `L`-smooth `f`
(`TauCeti.HasLipschitzGrad L f (∇ f)`) and `0 ≤ ρ`,
`⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤ (1 + L * ρ) * ‖∇ f x‖ ^ 2`. -/
theorem usam_smooth_inner_grad_le {L : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f)) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤ (1 + L * ρ) * ‖∇ f x‖ ^ 2 := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp
  · have hsm := smooth_grad_inner_le hsmooth (usamPerturb f ρ x) x
    have heq : usamPerturb f ρ x - x = ρ • ∇ f x := by
      rw [usamPerturb_def, add_sub_cancel_left]
    rw [heq, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ_pos.le, mul_pow] at hsm
    have hdiv : ⟪∇ f (usamPerturb f ρ x) - ∇ f x, ∇ f x⟫_ℝ ≤ L * ρ * ‖∇ f x‖ ^ 2 := by
      have hmul : ρ * ⟪∇ f (usamPerturb f ρ x) - ∇ f x, ∇ f x⟫_ℝ ≤
          ρ * (L * ρ * ‖∇ f x‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hmul hρ_pos
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hdiv
    linarith

/-- Smooth perturbation inner-product upper bound for USAM: for `L`-smooth `f` and any `ρ : ℝ`,
`ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤ f (usamPerturb f ρ x) - f x +`
`L * ρ ^ 2 / 2 * ‖∇ f x‖ ^ 2`. -/
theorem usam_smooth_mul_inner_grad_le {L : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f)) (ρ : ℝ) (x : E) :
    ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤
      f (usamPerturb f ρ x) - f x + L * ρ ^ 2 / 2 * ‖∇ f x‖ ^ 2 := by
  have hdesc := hasLipschitzGrad_grad_descent hsmooth x (usamPerturb f ρ x)
  have heq : x - usamPerturb f ρ x = -(ρ • ∇ f x) := by
    rw [usamPerturb_def]
    abel
  rw [heq, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
  linarith

/-- Two-sided perturbed gradient-norm bounds for `L`-smooth `f` and `0 ≤ ρ`:
`(1 - L * ρ) * ‖∇ f x‖ ≤ ‖∇ f (usamPerturb f ρ x)‖ ≤ (1 + L * ρ) * ‖∇ f x‖`. -/
theorem usam_smooth_norm_grad_bounds {L : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f)) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    (1 - L * ρ) * ‖∇ f x‖ ≤ ‖∇ f (usamPerturb f ρ x)‖ ∧
      ‖∇ f (usamPerturb f ρ x)‖ ≤ (1 + L * ρ) * ‖∇ f x‖ := by
  have hlip := hsmooth.lipschitz (usamPerturb f ρ x) x
  have hnorm : ‖usamPerturb f ρ x - x‖ = ρ * ‖∇ f x‖ := by
    rw [usamPerturb_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ]
  rw [hnorm] at hlip
  have htri_up : ‖∇ f (usamPerturb f ρ x)‖ ≤
      ‖∇ f (usamPerturb f ρ x) - ∇ f x‖ + ‖∇ f x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (∇ f (usamPerturb f ρ x) - ∇ f x) (∇ f x)
  have htri_lo : ‖∇ f x‖ - ‖∇ f (usamPerturb f ρ x) - ∇ f x‖ ≤
      ‖∇ f (usamPerturb f ρ x)‖ := by
    have h := norm_add_le (∇ f x - ∇ f (usamPerturb f ρ x)) (∇ f (usamPerturb f ρ x))
    rw [sub_add_cancel, norm_sub_rev] at h
    linarith
  exact ⟨by linarith, by linarith⟩

/-- For convex differentiable `f` and `0 ≤ ρ`, the gradient norm does not decrease under
`usamPerturb f ρ x`: `‖∇ f x‖ ≤ ‖∇ f (usamPerturb f ρ x)‖`. -/
theorem usam_norm_grad_le_norm_grad_perturb {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ‖∇ f x‖ ≤ ‖∇ f (usamPerturb f ρ x)‖ := by
  by_cases hx : ‖∇ f x‖ = 0
  · rw [hx]; exact norm_nonneg _
  · have hpos : 0 < ‖∇ f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hcs : ‖∇ f x‖ ^ 2 ≤ ‖∇ f (usamPerturb f ρ x)‖ * ‖∇ f x‖ :=
      (usam_convex_inner_grad_ge hf_conv hf_diff hρ x).trans (real_inner_le_norm _ _)
    exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- For convex differentiable `f` and `0 ≤ ρ`,
`⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤ ‖∇ f (usamPerturb f ρ x)‖ ^ 2`. -/
theorem usam_inner_grad_le_norm_grad_perturb_sq {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤ ‖∇ f (usamPerturb f ρ x)‖ ^ 2 := by
  have hle := usam_norm_grad_le_norm_grad_perturb hf_conv hf_diff hρ x
  calc ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ
      ≤ ‖∇ f (usamPerturb f ρ x)‖ * ‖∇ f x‖ := real_inner_le_norm _ _
    _ ≤ ‖∇ f (usamPerturb f ρ x)‖ * ‖∇ f (usamPerturb f ρ x)‖ :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ‖∇ f (usamPerturb f ρ x)‖ ^ 2 := by ring

/-- Combined convex and `L`-smooth bounds for USAM: for convex `L`-smooth `f` and `0 ≤ ρ`:
1. `‖∇ f x‖ ^ 2 ≤ ⟪∇ f e, ∇ f x⟫_ℝ ≤ ‖∇ f e‖ ^ 2`;
2. `⟪∇ f e, ∇ f x⟫_ℝ ≤ (1 + L * ρ) * ‖∇ f x‖ ^ 2`;
3. `f e - f x ≤ ρ * ⟪∇ f e, ∇ f x⟫_ℝ ≤ f e - f x + L * ρ ^ 2 / 2 * ‖∇ f x‖ ^ 2`;
4. `(1 - L * ρ) * ‖∇ f x‖ ≤ ‖∇ f e‖ ≤ (1 + L * ρ) * ‖∇ f x‖`,
where `e = usamPerturb f ρ x`. -/
theorem usam_convex_smooth_bounds {L : ℝ} {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    (‖∇ f x‖ ^ 2 ≤ ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ∧
        ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤ ‖∇ f (usamPerturb f ρ x)‖ ^ 2) ∧
      ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤ (1 + L * ρ) * ‖∇ f x‖ ^ 2 ∧
      (f (usamPerturb f ρ x) - f x ≤ ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ∧
        ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ ≤
          f (usamPerturb f ρ x) - f x + L * ρ ^ 2 / 2 * ‖∇ f x‖ ^ 2) ∧
      ((1 - L * ρ) * ‖∇ f x‖ ≤ ‖∇ f (usamPerturb f ρ x)‖ ∧
        ‖∇ f (usamPerturb f ρ x)‖ ≤ (1 + L * ρ) * ‖∇ f x‖) := by
  have hf_diff : Differentiable ℝ f := fun z ↦ (hsmooth.hasFDerivAt z).differentiableAt
  exact ⟨⟨usam_convex_inner_grad_ge hf_conv hf_diff hρ x,
      usam_inner_grad_le_norm_grad_perturb_sq hf_conv hf_diff hρ x⟩,
    usam_smooth_inner_grad_le hsmooth hρ x,
    ⟨usam_convex_mul_inner_grad_ge hf_conv hf_diff ρ x,
      usam_smooth_mul_inner_grad_le hsmooth ρ x⟩,
    usam_smooth_norm_grad_bounds hsmooth hρ x⟩

end AuxiliaryLemmas

end Papers.arxiv_2606_01827
