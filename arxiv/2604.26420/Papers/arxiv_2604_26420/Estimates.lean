module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang and Juan Peypouquet,
   "Accelerated Backward Forward Method for Convex Optimization", arXiv:2604.26420 (2026),
   https://arxiv.org/abs/2604.26420v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_26420.FixedPoint

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Accelerated Backward Forward Method: Descent and Suboptimality Estimates

Technical descent, interpolation, and suboptimality estimates for the accelerated backward-forward
(`ABF`) method on a real inner product space `H` (complete when the proximal optimality relation
is invoked).

## Main declarations

* `Papers.arxiv_2604_26420.abfEta`, `Papers.arxiv_2604_26420.abfEta_nonneg`,
  `Papers.arxiv_2604_26420.abfPsi`, `Papers.arxiv_2604_26420.abfPsi_nonneg`,
  `Papers.arxiv_2604_26420.abfPsi_nonneg_of_strongConvexOn`,
  `Papers.arxiv_2604_26420.half_mul_norm_sq_le_abfPsi`,
  `Papers.arxiv_2604_26420.abfPsi_le_half_mul_norm_sq_of_hasLipschitzGrad`,
  `Papers.arxiv_2604_26420.div_two_mul_norm_grad_sub_sq_le_abfPsi`: primal-dual gap auxiliary
  sequences `η_k` and `ψ_k` along with their nonnegativity, strong-convexity lower bounds, and
  smoothness bounds.
* `Papers.arxiv_2604_26420.grad_step_eq_of_eq_one`,
  `Papers.arxiv_2604_26420.strongConvex_smooth_descent_le`,
  `Papers.arxiv_2604_26420.strongConvex_smooth_descent_mul_le`: Taylor–Hendrickx–Glineur
  interpolation inequality for `μ`-strongly convex `L`-smooth potentials with step size
  `0 < s ≤ 1 / L` (both cleared-denominator and divided forms, plus gradient-step collapse at
  `μ * s = 1`).
* `Papers.arxiv_2604_26420.subgradient_iterate_eq`,
  `Papers.arxiv_2604_26420.scaled_subgradient_iterate_eq`: coupled subgradient-iterate identities
  along an `ABF` trajectory.
* `Papers.arxiv_2604_26420.compositeObj_succ_sub_mul_le`,
  `Papers.arxiv_2604_26420.compositeObj_succ_sub_le`,
  `Papers.arxiv_2604_26420.compositeObj_succ_sub_add_eta_psi_le`: one-step composite decrease and
  weighted suboptimality estimates.
* `Papers.arxiv_2604_26420.inner_y_succ_sub_ge`: shared forward-iterate inner-product lower bound.

## Source correspondence

Read against `main.tex` (lines 173–276 and 391–412):

* `\label{Prop: F_estimate}` (lines 174–193): `Papers.arxiv_2604_26420.abfEta`,
  `Papers.arxiv_2604_26420.abfPsi`, `Papers.arxiv_2604_26420.abfEta_nonneg`,
  `Papers.arxiv_2604_26420.abfPsi_nonneg`,
  `Papers.arxiv_2604_26420.abfPsi_nonneg_of_strongConvexOn`,
  `Papers.arxiv_2604_26420.compositeObj_succ_sub_mul_le`,
  `Papers.arxiv_2604_26420.compositeObj_succ_sub_le`,
  `Papers.arxiv_2604_26420.compositeObj_succ_sub_add_eta_psi_le`.
* `\eqref{E: subgradient_iterate}`, `\eqref{E: iterates}` (lines 200–208):
  `Papers.arxiv_2604_26420.subgradient_iterate_eq`,
  `Papers.arxiv_2604_26420.scaled_subgradient_iterate_eq`.
* `\cite[Theorem 4]{Talor_2017_SC}` (lines 211–216):
  `Papers.arxiv_2604_26420.grad_step_eq_of_eq_one`,
  `Papers.arxiv_2604_26420.strongConvex_smooth_descent_mul_le`,
  `Papers.arxiv_2604_26420.strongConvex_smooth_descent_le`.
* `\eqref{E: key_inequality}` (lines 391–411): `Papers.arxiv_2604_26420.inner_y_succ_sub_ge`.
* `\eqref{E: gradient_f}` and initial energy estimate (lines 490, 696, 702–706):
  `Papers.arxiv_2604_26420.half_mul_norm_sq_le_abfPsi`,
  `Papers.arxiv_2604_26420.abfPsi_le_half_mul_norm_sq_of_hasLipschitzGrad`,
  `Papers.arxiv_2604_26420.div_two_mul_norm_grad_sub_sq_le_abfPsi`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set TauCeti
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_26420

/-! ### Auxiliary primal-dual gap sequences `η_k` and `ψ_k` -/

section GapAuxiliaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonsmooth primal-dual gap term
`⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x k - xStar⟫_ℝ - ((g (x k)).toReal - (g xStar).toReal)`
for `ABF`. -/
def abfEta (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ) (x z : ℕ → H) (xStar : H)
    (k : ℕ) : ℝ :=
  ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x k - xStar⟫_ℝ -
    ((g (x k)).toReal - (g xStar).toReal)

/-- Defining formula for `Optimization.abfEta`. -/
theorem abfEta_def (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ) (x z : ℕ → H) (xStar : H)
    (k : ℕ) :
    abfEta g s γ₀ lam x z xStar k =
      ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x k - xStar⟫_ℝ -
        ((g (x k)).toReal - (g xStar).toReal) :=
  rfl

/-- Evaluating `abfEta` at `xStar = x k` gives `0`. -/
@[simp, grind =] theorem abfEta_self (g : H → EReal) (s : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ)
    (x z : ℕ → H) (k : ℕ) :
    abfEta g s γ₀ lam x z (x k) k = 0 := by
  simp [abfEta_def]

/-- Nonnegativity of `abfEta` from a subdifferential inclusion at `x k` and `g xStar ≠ ⊤`. -/
theorem abfEta_nonneg_of_mem_subdifferential {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ}
    {x z : ℕ → H} {xStar : H} {k : ℕ}
    (hsub : (abfGamma s γ₀ lam k)⁻¹ • (z k - x k) ∈ subdifferential (innerₗ H) g (x k))
    (hxStar : g xStar ≠ ⊤) :
    0 ≤ abfEta g s γ₀ lam x z xStar k := by
  have hle := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hxStar
  rw [innerₗ_apply_apply, real_inner_comm, show xStar - x k = -(x k - xStar) by abel,
    inner_neg_right] at hle
  rw [abfEta_def]
  linarith

/-- Nonnegativity of `abfEta` along an `ABF` trajectory when `H` is complete, `g` is proper,
lower semicontinuous, and convex, `0 < γ₀`, `0 < s`, `∀ j, 0 ≤ lam j`, and `g xStar ≠ ⊤`. -/
theorem abfEta_nonneg [CompleteSpace H] {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z)
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hγ₀ : 0 < γ₀) (hs : 0 < s) (hlam : ∀ j, 0 ≤ lam j)
    {xStar : H} (hxStar : g xStar ≠ ⊤) (k : ℕ) :
    0 ≤ abfEta g s γ₀ lam x z xStar k :=
  abfEta_nonneg_of_mem_subdifferential (h.subgradient_mem hg hlsc hconv hγ₀ hs hlam k) hxStar

/-- Smooth Bregman gap term `ψ_k = ⟪gradF (x k), x k - xStar⟫_ℝ - (f (x k) - f xStar)` for
`ABF`. -/
def abfPsi (f : H → ℝ) (gradF : H → H) (x : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  ⟪gradF (x k), x k - xStar⟫_ℝ - (f (x k) - f xStar)

/-- Defining formula for `Optimization.abfPsi`. -/
theorem abfPsi_def (f : H → ℝ) (gradF : H → H) (x : ℕ → H) (xStar : H) (k : ℕ) :
    abfPsi f gradF x xStar k = ⟪gradF (x k), x k - xStar⟫_ℝ - (f (x k) - f xStar) :=
  rfl

/-- Evaluating `abfPsi` at `xStar = x k` gives `0`. -/
@[simp, grind =] theorem abfPsi_self (f : H → ℝ) (gradF : H → H) (x : ℕ → H) (k : ℕ) :
    abfPsi f gradF x (x k) k = 0 := by
  simp [abfPsi_def]

/-- Nonnegativity of `abfPsi` when `f` is convex on `Set.univ` with Fréchet gradient `gradF (x k)`
at `x k`. -/
theorem abfPsi_nonneg {f : H → ℝ} {gradF : H → H} (hf : ConvexOn ℝ univ f)
    (x : ℕ → H) (xStar : H) (k : ℕ)
    (hd : HasFDerivAt f (innerSL ℝ (gradF (x k))) (x k)) :
    0 ≤ abfPsi f gradF x xStar k := by
  have hle := hf.add_inner_le_of_hasFDerivAt hd xStar
  rw [show xStar - x k = -(x k - xStar) by abel, inner_neg_right] at hle
  rw [abfPsi_def]
  linarith

/-- Quadratic lower bound `μ / 2 * ‖x k - xStar‖ ^ 2 ≤ abfPsi f gradF x xStar k` when `f` is
`μ`-strongly convex on `Set.univ` with Fréchet gradient `gradF (x k)` at `x k`. -/
theorem half_mul_norm_sq_le_abfPsi {μ : ℝ} {f : H → ℝ} {gradF : H → H}
    (hf : StrongConvexOn univ μ f) (x : ℕ → H) (xStar : H) (k : ℕ)
    (hd : HasFDerivAt f (innerSL ℝ (gradF (x k))) (x k)) :
    μ / 2 * ‖x k - xStar‖ ^ 2 ≤ abfPsi f gradF x xStar k := by
  have hle := hf.add_inner_add_half_le_of_hasFDerivAt hd xStar
  rw [norm_sub_rev xStar (x k), show xStar - x k = -(x k - xStar) by abel,
    inner_neg_right] at hle
  rw [abfPsi_def]
  linarith

/-- Nonnegativity of `abfPsi` when `f` is `μ`-strongly convex on `Set.univ` (`0 ≤ μ`) with
Fréchet gradient `gradF (x k)` at `x k`. -/
theorem abfPsi_nonneg_of_strongConvexOn {μ : ℝ} {f : H → ℝ} {gradF : H → H}
    (hμ : 0 ≤ μ) (hf : StrongConvexOn univ μ f) (x : ℕ → H) (xStar : H) (k : ℕ)
    (hd : HasFDerivAt f (innerSL ℝ (gradF (x k))) (x k)) :
    0 ≤ abfPsi f gradF x xStar k := by
  have hle := half_mul_norm_sq_le_abfPsi hf x xStar k hd
  have hnn : 0 ≤ μ / 2 * ‖x k - xStar‖ ^ 2 := by positivity
  exact hnn.trans hle

/-- Quadratic upper bound `abfPsi f gradF x xStar k ≤ L / 2 * ‖x k - xStar‖ ^ 2` when `f` has
`L`-Lipschitz gradient `gradF`. -/
theorem abfPsi_le_half_mul_norm_sq_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gradF : H → H}
    (hsmooth : HasLipschitzGrad L f gradF) (x : ℕ → H) (xStar : H) (k : ℕ) :
    abfPsi f gradF x xStar k ≤ L / 2 * ‖x k - xStar‖ ^ 2 := by
  have hle := hsmooth.apply_le_add_inner_add_div_norm_sq (x k) xStar
  rw [norm_sub_rev xStar (x k), show xStar - x k = -(x k - xStar) by abel,
    inner_neg_right] at hle
  rw [abfPsi_def]
  linarith

/-- Bregman cocoercivity lower bound
`1 / (2 * L) * ‖gradF (x k) - gradF xStar‖ ^ 2 ≤ abfPsi f gradF x xStar k` when `0 < L`, `f` is
convex on `Set.univ`, and `f` has `L`-Lipschitz gradient `gradF`. -/
theorem div_two_mul_norm_grad_sub_sq_le_abfPsi {L : ℝ} {f : H → ℝ} {gradF : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f gradF)
    (x : ℕ → H) (xStar : H) (k : ℕ) :
    1 / (2 * L) * ‖gradF (x k) - gradF xStar‖ ^ 2 ≤ abfPsi f gradF x xStar k := by
  have hle := div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq (x k) xStar
  rw [norm_sub_rev (gradF xStar) (gradF (x k)),
    show xStar - x k = -(x k - xStar) by abel, inner_neg_right] at hle
  rw [abfPsi_def]
  linarith

end GapAuxiliaries

/-! ### Taylor–Hendrickx–Glineur interpolation inequality -/

section StrongConvexSmoothDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At the critical endpoint `μ * s = 1` on a nontrivial inner product space (`0 < L`,
`0 < s ≤ 1 / L`), `μ = L = s⁻¹` and the gradient step `u ↦ u - s • gradF u` is constant. -/
theorem grad_step_eq_of_eq_one [Nontrivial H] {μ L : ℝ} {f : H → ℝ} {gradF : H → H}
    (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) {s : ℝ} (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hμs : μ * s = 1) (u v : H) :
    u - s • gradF u = v - s • gradF v := by
  have hmL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
  have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL).1 hsL
  have hL_le : L ≤ s⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hs).2 (by linarith : L * s ≤ 1)
  have hμ_eq_inv : μ = s⁻¹ := eq_inv_of_mul_eq_one_left hμs
  have hμ_eq_L : μ = L := le_antisymm hmL (hμ_eq_inv ▸ hL_le)
  let φ : H → ℝ := fun w ↦ f w - μ / 2 * ‖w‖ ^ 2
  let h : H → H := fun w ↦ gradF w - μ • w
  have hφ_conv : ConvexOn ℝ univ φ := strongConvexOn_sub_half_norm_sq_convexOn hf
  have hφ_deriv : ∀ w : H, HasFDerivAt φ (innerSL ℝ (h w)) w := fun w ↦
    hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt w)
  have hφ_ub : ∀ w₁ w₂ : H, φ w₂ ≤ φ w₁ + ⟪h w₁, w₂ - w₁⟫_ℝ + 1 / 2 * ‖w₂ - w₁‖ ^ 2 := by
    intro w₁ w₂
    have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq w₁ w₂
    have hnsq : ‖w₂‖ ^ 2 = ‖w₁‖ ^ 2 + 2 * ⟪w₁, w₂ - w₁⟫_ℝ + ‖w₂ - w₁‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real w₁ (w₂ - w₁)
    have hhw : ⟪h w₁, w₂ - w₁⟫_ℝ = ⟪gradF w₁, w₂ - w₁⟫_ℝ - μ * ⟪w₁, w₂ - w₁⟫_ℝ := by
      simp only [h, inner_sub_left, real_inner_smul_left]
    have hnn : 0 ≤ 1 / 2 * ‖w₂ - w₁‖ ^ 2 := by positivity
    dsimp only [φ]
    rw [hnsq, hhw, hμ_eq_L]
    linarith
  have hb := div_two_mul_norm_grad_sub_sq_le_bregman zero_lt_one hφ_conv hφ_deriv hφ_ub u v
  have hub_uv : φ v ≤ φ u + ⟪h u, v - u⟫_ℝ := by
    have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq u v
    have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
    have hhw : ⟪h u, v - u⟫_ℝ = ⟪gradF u, v - u⟫_ℝ - μ * ⟪u, v - u⟫_ℝ := by
      simp only [h, inner_sub_left, real_inner_smul_left]
    dsimp only [φ]
    rw [hnsq, hhw, hμ_eq_L]
    linarith
  have hnorm_zero : ‖h v - h u‖ = 0 := by
    have hsq : 1 / 2 * ‖h v - h u‖ ^ 2 ≤ 0 := by linarith
    have hsq0 : ‖h v - h u‖ ^ 2 ≤ 0 := by linarith
    exact le_antisymm (by nlinarith [norm_nonneg (h v - h u)]) (norm_nonneg _)
  have hh_eq : h u = h v := (sub_eq_zero.1 (norm_eq_zero.1 hnorm_zero)).symm
  have hsmul : s • h u = s • h v := congrArg (s • ·) hh_eq
  have hstep : ∀ w : H, w - s • gradF w = -(s • h w) := fun w ↦ by
    simp only [h, smul_sub, smul_smul, mul_comm s μ, hμs, one_smul]
    abel
  rw [hstep u, hstep v, hsmul]

/-- **Taylor–Hendrickx–Glineur interpolation inequality** (divided form for `μ * s < 1`): if
`0 ≤ μ`, `0 < L`, `f` is `μ`-strongly convex on `Set.univ` with `L`-Lipschitz gradient `gradF`,
`0 < s ≤ 1 / L`, and `μ * s < 1`, then
`f u - f v ≤ ⟪gradF u, u - v⟫_ℝ - (s / 2) * ‖gradF u - gradF v‖ ^ 2 -`
`(μ / (2 * (1 - μ * s))) * ‖(u - s • gradF u) - (v - s • gradF v)‖ ^ 2`. -/
theorem strongConvex_smooth_descent_le {μ L s : ℝ} {f : H → ℝ} {gradF : H → H}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hμs : μ * s < 1) (u v : H) :
    f u - f v ≤
      ⟪gradF u, u - v⟫_ℝ - (s / 2) * ‖gradF u - gradF v‖ ^ 2 -
        (μ / (2 * (1 - μ * s))) * ‖(u - s • gradF u) - (v - s • gradF v)‖ ^ 2 := by
  have hc_pos : 0 < 1 - μ * s := sub_pos.2 hμs
  have hμ_lt : μ < s⁻¹ := by
    rw [inv_eq_one_div]
    exact (lt_div_iff₀ hs).2 hμs
  have hM_pos : 0 < s⁻¹ - μ := sub_pos.2 hμ_lt
  have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL).1 hsL
  have hL_le : L ≤ s⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hs).2 (by linarith : L * s ≤ 1)
  let φ : H → ℝ := fun w ↦ f w - μ / 2 * ‖w‖ ^ 2
  let h : H → H := fun w ↦ gradF w - μ • w
  have hφ_conv : ConvexOn ℝ univ φ := strongConvexOn_sub_half_norm_sq_convexOn hf
  have hφ_deriv : ∀ w : H, HasFDerivAt φ (innerSL ℝ (h w)) w := fun w ↦
    hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt w)
  have hφ_ub : ∀ w₁ w₂ : H,
      φ w₂ ≤ φ w₁ + ⟪h w₁, w₂ - w₁⟫_ℝ + (s⁻¹ - μ) / 2 * ‖w₂ - w₁‖ ^ 2 := by
    intro w₁ w₂
    have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq w₁ w₂
    have hnsq : ‖w₂‖ ^ 2 = ‖w₁‖ ^ 2 + 2 * ⟪w₁, w₂ - w₁⟫_ℝ + ‖w₂ - w₁‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real w₁ (w₂ - w₁)
    have hhw : ⟪h w₁, w₂ - w₁⟫_ℝ = ⟪gradF w₁, w₂ - w₁⟫_ℝ - μ * ⟪w₁, w₂ - w₁⟫_ℝ := by
      simp only [h, inner_sub_left, real_inner_smul_left]
    have hLM : L / 2 * ‖w₂ - w₁‖ ^ 2 - μ / 2 * ‖w₂ - w₁‖ ^ 2 ≤
        (s⁻¹ - μ) / 2 * ‖w₂ - w₁‖ ^ 2 := by
      have hdiff : L - μ ≤ s⁻¹ - μ := by linarith
      have hle : (L - μ) / 2 * ‖w₂ - w₁‖ ^ 2 ≤ (s⁻¹ - μ) / 2 * ‖w₂ - w₁‖ ^ 2 := by gcongr
      linarith
    dsimp only [φ]
    rw [hnsq, hhw]
    linarith
  have hb := div_two_mul_norm_grad_sub_sq_le_bregman hM_pos hφ_conv hφ_deriv hφ_ub u v
  have hvu_sub : ⟪h u, v - u⟫_ℝ = -⟪gradF u, u - v⟫_ℝ + μ * ⟪u, u - v⟫_ℝ := by
    simp only [h, inner_sub_left, real_inner_smul_left,
      show v - u = -(u - v) by abel, inner_neg_right]
    ring
  have hnorm_uv : ‖v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, u - v⟫_ℝ + ‖u - v‖ ^ 2 := by
    simpa only [sub_sub_cancel] using norm_sub_sq_real u (u - v)
  have hh_sub : h v - h u = -((gradF u - gradF v) - μ • (u - v)) := by
    simp only [h, smul_sub]
    abel
  have hh_norm : ‖h v - h u‖ ^ 2 =
      ‖gradF u - gradF v‖ ^ 2 - 2 * μ * ⟪gradF u - gradF v, u - v⟫_ℝ + μ ^ 2 * ‖u - v‖ ^ 2 := by
    rw [hh_sub, norm_neg, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ,
      real_inner_smul_right, mul_pow]
    ring
  have hstep_sub : (u - s • gradF u) - (v - s • gradF v) = (u - v) - s • (gradF u - gradF v) := by
    rw [smul_sub]
    abel
  have hstep_norm : ‖(u - s • gradF u) - (v - s • gradF v)‖ ^ 2 =
      ‖u - v‖ ^ 2 - 2 * s * ⟪gradF u - gradF v, u - v⟫_ℝ + s ^ 2 * ‖gradF u - gradF v‖ ^ 2 := by
    rw [hstep_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs.le,
      real_inner_smul_right, real_inner_comm (u - v), mul_pow]
    ring
  have halg : μ / 2 * ‖u - v‖ ^ 2 +
      1 / (2 * (s⁻¹ - μ)) * (‖gradF u - gradF v‖ ^ 2 - 2 * μ * ⟪gradF u - gradF v, u - v⟫_ℝ +
        μ ^ 2 * ‖u - v‖ ^ 2) =
      (s / 2) * ‖gradF u - gradF v‖ ^ 2 +
        (μ / (2 * (1 - μ * s))) * (‖u - v‖ ^ 2 -
          2 * s * ⟪gradF u - gradF v, u - v⟫_ℝ + s ^ 2 * ‖gradF u - gradF v‖ ^ 2) := by
    have hs_ne : s ≠ 0 := hs.ne'
    have hM_ne : s⁻¹ - μ ≠ 0 := hM_pos.ne'
    have hc_ne : 1 - μ * s ≠ 0 := hc_pos.ne'
    field_simp
    ring
  dsimp only [φ] at hb
  rw [hvu_sub, hnorm_uv, hh_norm] at hb
  rw [hstep_norm]
  linarith

/-- **Taylor–Hendrickx–Glineur interpolation inequality** (cleared-denominator form for all
`0 ≤ μ`, `0 < L`, `0 < s ≤ 1 / L`):
`(1 - μ * s) * (f u - f v) ≤ (1 - μ * s) * ⟪gradF u, u - v⟫_ℝ -`
`(1 - μ * s) * (s / 2) * ‖gradF u - gradF v‖ ^ 2 -`
`(μ / 2) * ‖(u - s • gradF u) - (v - s • gradF v)‖ ^ 2`. -/
theorem strongConvex_smooth_descent_mul_le {μ L s : ℝ} {f : H → ℝ} {gradF : H → H}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hs : 0 < s) (hsL : s ≤ 1 / L) (u v : H) :
    (1 - μ * s) * (f u - f v) ≤
      (1 - μ * s) * ⟪gradF u, u - v⟫_ℝ -
        (1 - μ * s) * (s / 2) * ‖gradF u - gradF v‖ ^ 2 -
        (μ / 2) * ‖(u - s • gradF u) - (v - s • gradF v)‖ ^ 2 := by
  by_cases hsub : Subsingleton H
  · rw [Subsingleton.elim u v]
    simp
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hmL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL).1 hsL
    have hμs_le : μ * s ≤ 1 := by nlinarith
    rcases hμs_le.eq_or_lt with hμs_eq | hμs_lt
    · have hstep := grad_step_eq_of_eq_one hL hf hsmooth hs hsL hμs_eq u v
      rw [hμs_eq, sub_self, hstep, sub_self, norm_zero]
      simp
    · have hc_pos : 0 < 1 - μ * s := sub_pos.2 hμs_lt
      have hdesc := strongConvex_smooth_descent_le hμ hL hf hsmooth hs hsL hμs_lt u v
      have hmul := mul_le_mul_of_nonneg_left hdesc hc_pos.le
      have hcoeff : (1 - μ * s) * (μ / (2 * (1 - μ * s))) = μ / 2 := by
        have hc_ne : 1 - μ * s ≠ 0 := hc_pos.ne'
        field_simp
      refine hmul.trans_eq ?_
      have hrhs : (1 - μ * s) * (⟪gradF u, u - v⟫_ℝ - (s / 2) * ‖gradF u - gradF v‖ ^ 2 -
            (μ / (2 * (1 - μ * s))) * ‖(u - s • gradF u) - (v - s • gradF v)‖ ^ 2) =
          (1 - μ * s) * ⟪gradF u, u - v⟫_ℝ -
            (1 - μ * s) * (s / 2) * ‖gradF u - gradF v‖ ^ 2 -
            ((1 - μ * s) * (μ / (2 * (1 - μ * s)))) *
              ‖(u - s • gradF u) - (v - s • gradF v)‖ ^ 2 := by
        ring
      rw [hrhs, hcoeff]

end StrongConvexSmoothDescent

/-! ### Coupled subgradient-iterate identities along an `ABF` trajectory -/

section IterateIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled subgradient identity along an `ABF` trajectory (`0 < s`, `0 ≤ lam k`):
`(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) =`
`((1 + lam k) * s)⁻¹ • (-(x (k + 1) - y (k + 1)) + lam k • (y (k + 1) - y k)) +`
`(lam k / (1 + lam k)) • ((abfGamma s γ₀ lam k)⁻¹ • (z k - x k))`. -/
theorem subgradient_iterate_eq {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z)
    (hs : 0 < s) {k : ℕ} (hlam : 0 ≤ lam k) :
    (abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) =
      ((1 + lam k) * s)⁻¹ • (-(x (k + 1) - y (k + 1)) + lam k • (y (k + 1) - y k)) +
        (lam k / (1 + lam k)) • ((abfGamma s γ₀ lam k)⁻¹ • (z k - x k)) := by
  have h1lam : 1 + lam k ≠ 0 := by linarith
  have hs_ne : s ≠ 0 := hs.ne'
  have hzx : z (k + 1) - x (k + 1) =
      (-(x (k + 1) - y (k + 1)) + lam k • (y (k + 1) - y k)) +
        (lam k * s / abfGamma s γ₀ lam k) • (z k - x k) := by
    rw [h.z_succ k]
    abel
  rw [abfGamma_succ, hzx, smul_add, smul_smul, smul_smul]
  congr 1
  have hsc : ((1 + lam k) * s)⁻¹ * (lam k * s / abfGamma s γ₀ lam k) =
      (lam k / (1 + lam k)) * (abfGamma s γ₀ lam k)⁻¹ := by
    rw [div_eq_mul_inv]
    field_simp
  rw [hsc]

/-- Scaled subgradient-difference identity along an `ABF` trajectory (`0 < s`, `0 ≤ lam k`):
`(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) +`
`lam k • ((abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) -`
`(abfGamma s γ₀ lam k)⁻¹ • (z k - x k)) =`
`s⁻¹ • (-(x (k + 1) - y (k + 1)) + lam k • (y (k + 1) - y k))`. -/
theorem scaled_subgradient_iterate_eq {gradF : H → H} {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0}
    {lam : ℕ → ℝ} {x y z : ℕ → H} (h : IsAbfSeq gradF g s γ₀ lam x y z)
    (hs : 0 < s) {k : ℕ} (hlam : 0 ≤ lam k) :
    (abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) +
        lam k • ((abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) -
          (abfGamma s γ₀ lam k)⁻¹ • (z k - x k)) =
      s⁻¹ • (-(x (k + 1) - y (k + 1)) + lam k • (y (k + 1) - y k)) := by
  have h1lam : 1 + lam k ≠ 0 := by linarith
  have hs_ne : s ≠ 0 := hs.ne'
  set u := (abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1))
  set v := (abfGamma s γ₀ lam k)⁻¹ • (z k - x k)
  have hlhs : u + lam k • (u - v) = (1 + lam k) • u - lam k • v := by module
  rw [hlhs]
  change (1 + lam k) • ((abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1))) -
      lam k • ((abfGamma s γ₀ lam k)⁻¹ • (z k - x k)) = _
  rw [subgradient_iterate_eq h hs hlam, smul_add, smul_smul, smul_smul]
  have hc1 : (1 + lam k) * ((1 + lam k) * s)⁻¹ = s⁻¹ := by field_simp
  have hc2 : (1 + lam k) * (lam k / (1 + lam k)) = lam k := by field_simp
  rw [hc1, hc2, add_sub_cancel_right]

end IterateIdentities

/-! ### Proposition `Prop: F_estimate`: one-step decrease and gap bounds -/

section ObjectiveDecreaseEstimate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma g_succ_sub_le [CompleteSpace H] {gradF : H → H} {g : H → EReal} {s : ℝ}
    {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hγ₀ : 0 < γ₀) (hs : 0 < s) (hlam : ∀ j, 0 ≤ lam j)
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    (g (x (k + 1))).toReal - (g (x k)).toReal ≤
      -(1 / s) * ⟪x (k + 1) - y (k + 1), x (k + 1) - x k⟫_ℝ +
        (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
  have hsub_succ := hseq.subgradient_mem hg hlsc hconv hγ₀ hs hlam (k + 1)
  have hsub_k := hseq.subgradient_mem hg hlsc hconv hγ₀ hs hlam k
  have hg_k := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam k
  have hle1 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_succ hg_k
  rw [innerₗ_apply_apply, real_inner_comm, show x k - x (k + 1) = -(x (k + 1) - x k) by abel,
    inner_neg_right] at hle1
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ H) hsub_k hsub_succ
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hmono_sub : 0 ≤ ⟪(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) -
      (abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x (k + 1) - x k⟫_ℝ := by
    have hm1 : ⟪x (k + 1) - x k, (abfGamma s γ₀ lam k)⁻¹ • (z k - x k)⟫_ℝ =
        ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x (k + 1) - x k⟫_ℝ := real_inner_comm _ _
    have hm2 : ⟪x (k + 1) - x k, (abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1))⟫_ℝ =
        ⟪(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)), x (k + 1) - x k⟫_ℝ :=
      real_inner_comm _ _
    rw [inner_sub_left]
    linarith
  have hmul_lam := mul_nonneg (hlam k) hmono_sub
  rw [← real_inner_smul_left] at hmul_lam
  have hid : ⟪(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)), x (k + 1) - x k⟫_ℝ +
        ⟪lam k • ((abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) -
          (abfGamma s γ₀ lam k)⁻¹ • (z k - x k)), x (k + 1) - x k⟫_ℝ =
      -(1 / s) * ⟪x (k + 1) - y (k + 1), x (k + 1) - x k⟫_ℝ +
        (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
    have h1 := congrArg (⟪·, x (k + 1) - x k⟫_ℝ) (scaled_subgradient_iterate_eq hseq hs (hlam k))
    rw [inner_add_left] at h1
    rw [h1, real_inner_smul_left, inner_add_left, inner_neg_left, real_inner_smul_left]
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp
  linarith

/-- **One-step composite objective decrease** (cleared-denominator form for all `0 ≤ μ`, `0 < L`,
`0 < s ≤ 1 / L`, `0 < γ₀`, `∀ j, 0 ≤ lam j`):
`(1 - μ * s) * (compositeObj f g (x (k + 1)) - compositeObj f g (x k)) ≤`
`-(1 / (2 * s)) * ‖y (k + 2) - y (k + 1)‖ ^ 2 - (1 - μ * s) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +`
`(1 - μ * s) * (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ`. -/
theorem compositeObj_succ_sub_mul_le [CompleteSpace H] {μ L : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀) (hlam : ∀ j, 0 ≤ lam j) (hseq : IsAbfSeq gradF g s γ₀ lam x y z)
    (k : ℕ) :
    (1 - μ * s) * (compositeObj f g (x (k + 1)) - compositeObj f g (x k)) ≤
      -(1 / (2 * s)) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
        (1 - μ * s) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
        (1 - μ * s) * (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
  by_cases hsub : Subsingleton H
  · have hx_eq : x (k + 1) = x k := Subsingleton.elim _ _
    have hy2_eq : y (k + 2) = y (k + 1) := Subsingleton.elim _ _
    have hy1_eq : y (k + 1) = y k := Subsingleton.elim _ _
    rw [hx_eq, hy2_eq, hy1_eq, sub_self, sub_self, norm_zero, inner_zero_left]
    simp
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hmL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL).1 hsL
    have hc_nonneg : 0 ≤ 1 - μ * s := by nlinarith
    have hg_le := mul_le_mul_of_nonneg_left
      (g_succ_sub_le hg hlsc hconv hγ₀ hs hlam hseq k) hc_nonneg
    have hf_le := strongConvex_smooth_descent_mul_le hμ hL hf hsmooth hs hsL (x (k + 1)) (x k)
    have hs_ne : s ≠ 0 := hs.ne'
    have hgrad1 : gradF (x (k + 1)) = -(1 / s) • (y (k + 2) - x (k + 1)) := by
      have hy2 := hseq.y_succ (k + 1)
      have hsy : s • gradF (x (k + 1)) = -(y (k + 2) - x (k + 1)) := by
        rw [hy2]
        abel
      calc
        gradF (x (k + 1)) = (1 / s) • (s • gradF (x (k + 1))) := by
          rw [smul_smul, one_div_mul_cancel hs_ne, one_smul]
        _ = -(1 / s) • (y (k + 2) - x (k + 1)) := by
          rw [hsy, smul_neg, neg_smul]
    have hgrad0 : gradF (x k) = -(1 / s) • (y (k + 1) - x k) := by
      have hy1 := hseq.y_succ k
      have hsy : s • gradF (x k) = -(y (k + 1) - x k) := by
        rw [hy1]
        abel
      calc
        gradF (x k) = (1 / s) • (s • gradF (x k)) := by
          rw [smul_smul, one_div_mul_cancel hs_ne, one_smul]
        _ = -(1 / s) • (y (k + 1) - x k) := by
          rw [hsy, smul_neg, neg_smul]
    have hstep_eq : (x (k + 1) - s • gradF (x (k + 1))) - (x k - s • gradF (x k)) =
        y (k + 2) - y (k + 1) := by
      rw [← hseq.y_succ (k + 1), ← hseq.y_succ k]
    have hgrad_diff : gradF (x (k + 1)) - gradF (x k) =
        -(1 / s) • ((y (k + 2) - y (k + 1)) - (x (k + 1) - x k)) := by
      rw [hgrad1, hgrad0]
      module
    have hgrad_norm : ‖gradF (x (k + 1)) - gradF (x k)‖ ^ 2 =
        (1 / s) ^ 2 * (‖y (k + 2) - y (k + 1)‖ ^ 2 -
          2 * ⟪y (k + 2) - y (k + 1), x (k + 1) - x k⟫_ℝ + ‖x (k + 1) - x k‖ ^ 2) := by
      rw [hgrad_diff, norm_smul, norm_neg, Real.norm_of_nonneg (one_div_nonneg.2 hs.le), mul_pow,
        norm_sub_sq_real]
    have hin_grad : ⟪gradF (x (k + 1)), x (k + 1) - x k⟫_ℝ =
        -(1 / s) * ⟪y (k + 2) - x (k + 1), x (k + 1) - x k⟫_ℝ := by
      rw [hgrad1, real_inner_smul_left]
    have hin_combine : ⟪x (k + 1) - y (k + 1), x (k + 1) - x k⟫_ℝ +
        ⟪y (k + 2) - x (k + 1), x (k + 1) - x k⟫_ℝ =
        ⟪y (k + 2) - y (k + 1), x (k + 1) - x k⟫_ℝ := by
      rw [← inner_add_left, show (x (k + 1) - y (k + 1)) + (y (k + 2) - x (k + 1)) =
        y (k + 2) - y (k + 1) by abel]
    rw [hstep_eq, hgrad_norm, hin_grad] at hf_le
    simp only [compositeObj_def]
    have hsum : (1 - μ * s) * (f (x (k + 1)) + (g (x (k + 1))).toReal -
          (f (x k) + (g (x k)).toReal)) ≤
        (1 - μ * s) * (-(1 / s) * ⟪y (k + 2) - x (k + 1), x (k + 1) - x k⟫_ℝ) -
          (1 - μ * s) * (s / 2) * ((1 / s) ^ 2 * (‖y (k + 2) - y (k + 1)‖ ^ 2 -
            2 * ⟪y (k + 2) - y (k + 1), x (k + 1) - x k⟫_ℝ + ‖x (k + 1) - x k‖ ^ 2)) -
          μ / 2 * ‖y (k + 2) - y (k + 1)‖ ^ 2 +
          (1 - μ * s) * (-(1 / s) * ⟪x (k + 1) - y (k + 1), x (k + 1) - x k⟫_ℝ +
            (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ) := by
      linarith
    refine hsum.trans_eq ?_
    have hin_eq : ⟪x (k + 1) - y (k + 1), x (k + 1) - x k⟫_ℝ =
        ⟪y (k + 2) - y (k + 1), x (k + 1) - x k⟫_ℝ -
          ⟪y (k + 2) - x (k + 1), x (k + 1) - x k⟫_ℝ := by linarith
    rw [hin_eq]
    field_simp
    ring

/-- **One-step composite objective decrease** (divided form for `μ * s < 1`):
`compositeObj f g (x (k + 1)) - compositeObj f g (x k) ≤`
`-(1 / (2 * s * (1 - μ * s))) * ‖y (k + 2) - y (k + 1)‖ ^ 2 - 1 / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +`
`lam k / s * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ`. -/
theorem compositeObj_succ_sub_le [CompleteSpace H] {μ L : ℝ} {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hμs : μ * s < 1) (hγ₀ : 0 < γ₀) (hlam : ∀ j, 0 ≤ lam j)
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z) (k : ℕ) :
    compositeObj f g (x (k + 1)) - compositeObj f g (x k) ≤
      -(1 / (2 * s * (1 - μ * s))) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
        1 / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
        lam k / s * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
  have hc_pos : 0 < 1 - μ * s := sub_pos.2 hμs
  have hc_ne : 1 - μ * s ≠ 0 := hc_pos.ne'
  have hs_ne : s ≠ 0 := hs.ne'
  have hmul := compositeObj_succ_sub_mul_le hμ hL hf hsmooth hg hlsc hconv hs hsL hγ₀ hlam hseq k
  have hrhs : -(1 / (2 * s)) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
        (1 - μ * s) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
        (1 - μ * s) * (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ =
      (1 - μ * s) * (-(1 / (2 * s * (1 - μ * s))) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
        1 / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
        lam k / s * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ) := by
    have hmul_cancel : (1 - μ * s) * (1 / (2 * s * (1 - μ * s))) = 1 / (2 * s) := by
      field_simp
    calc
      -(1 / (2 * s)) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
            (1 - μ * s) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
            (1 - μ * s) * (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ =
          -((1 - μ * s) * (1 / (2 * s * (1 - μ * s)))) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
            (1 - μ * s) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
            (1 - μ * s) * (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
        rw [hmul_cancel]
      _ = (1 - μ * s) * (-(1 / (2 * s * (1 - μ * s))) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
            1 / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
            lam k / s * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ) := by
        ring
  rw [hrhs] at hmul
  exact le_of_mul_le_mul_left hmul hc_pos

/-- **Weighted suboptimality and primal-dual gap estimate** against any reference point
`xStar : H`:
`compositeObj f g (x (k + 1)) - compositeObj f g xStar +`
`(1 + lam k) * abfEta g s γ₀ lam x z xStar (k + 1) - lam k * abfEta g s γ₀ lam x z xStar k +`
`abfPsi f gradF x xStar (k + 1) ≤ -(1 / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +`
`lam k / s * ⟪y (k + 1) - y k, x (k + 1) - xStar⟫_ℝ`. -/
theorem compositeObj_succ_sub_add_eta_psi_le [CompleteSpace H] {f : H → ℝ} {gradF : H → H}
    {g : H → EReal} {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s)
    (hγ₀ : 0 < γ₀) (hlam : ∀ j, 0 ≤ lam j) (hseq : IsAbfSeq gradF g s γ₀ lam x y z)
    (xStar : H) (k : ℕ) :
    compositeObj f g (x (k + 1)) - compositeObj f g xStar +
        (1 + lam k) * abfEta g s γ₀ lam x z xStar (k + 1) -
        lam k * abfEta g s γ₀ lam x z xStar k +
        abfPsi f gradF x xStar (k + 1) ≤
      -(1 / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
        lam k / s * ⟪y (k + 1) - y k, x (k + 1) - xStar⟫_ℝ := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hsub_k := hseq.subgradient_mem hg hlsc hconv hγ₀ hs hlam k
  have hg_succ := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam (k + 1)
  have hgk_le := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_k hg_succ
  rw [innerₗ_apply_apply, real_inner_comm] at hgk_le
  have hsplit : ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x (k + 1) - xStar⟫_ℝ =
      ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x k - xStar⟫_ℝ +
        ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x (k + 1) - x k⟫_ℝ := by
    rw [← inner_add_right, show (x k - xStar) + (x (k + 1) - x k) = x (k + 1) - xStar by abel]
  have hid : (1 + lam k) * ⟪(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)),
        x (k + 1) - xStar⟫_ℝ -
      lam k * ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x (k + 1) - xStar⟫_ℝ =
      -(1 / s) * ⟪x (k + 1) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
        lam k / s * ⟪y (k + 1) - y k, x (k + 1) - xStar⟫_ℝ := by
    have h1 := congrArg (⟪·, x (k + 1) - xStar⟫_ℝ) (scaled_subgradient_iterate_eq hseq hs (hlam k))
    rw [inner_add_left] at h1
    have h1l : ⟪(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)), x (k + 1) - xStar⟫_ℝ +
          ⟪lam k • ((abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) -
            (abfGamma s γ₀ lam k)⁻¹ • (z k - x k)), x (k + 1) - xStar⟫_ℝ =
        (1 + lam k) * ⟪(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)),
          x (k + 1) - xStar⟫_ℝ -
          lam k * ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x (k + 1) - xStar⟫_ℝ := by
      have hsc : ⟪lam k • ((abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)) -
            (abfGamma s γ₀ lam k)⁻¹ • (z k - x k)), x (k + 1) - xStar⟫_ℝ =
          lam k * (⟪(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)),
            x (k + 1) - xStar⟫_ℝ -
            ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x (k + 1) - xStar⟫_ℝ) := by
        rw [real_inner_smul_left, inner_sub_left]
      rw [hsc]
      ring
    have h1r : ⟪s⁻¹ • (-(x (k + 1) - y (k + 1)) + lam k • (y (k + 1) - y k)),
          x (k + 1) - xStar⟫_ℝ =
        -(1 / s) * ⟪x (k + 1) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
          lam k / s * ⟪y (k + 1) - y k, x (k + 1) - xStar⟫_ℝ := by
      rw [real_inner_smul_left, inner_add_left, inner_neg_left, real_inner_smul_left]
      field_simp
    linarith
  have h_eta_succ : ⟪(abfGamma s γ₀ lam (k + 1))⁻¹ • (z (k + 1) - x (k + 1)),
        x (k + 1) - xStar⟫_ℝ =
      abfEta g s γ₀ lam x z xStar (k + 1) + ((g (x (k + 1))).toReal - (g xStar).toReal) := by
    rw [abfEta_def]
    ring
  have h_eta_k : ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x k - xStar⟫_ℝ =
      abfEta g s γ₀ lam x z xStar k + ((g (x k)).toReal - (g xStar).toReal) := by
    rw [abfEta_def]
    ring
  have hg_ineq : (g (x (k + 1))).toReal - (g xStar).toReal +
        (1 + lam k) * abfEta g s γ₀ lam x z xStar (k + 1) -
        lam k * abfEta g s γ₀ lam x z xStar k ≤
      -(1 / s) * ⟪x (k + 1) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
        lam k / s * ⟪y (k + 1) - y k, x (k + 1) - xStar⟫_ℝ := by
    have hmul_lam : lam k * ⟪(abfGamma s γ₀ lam k)⁻¹ • (z k - x k), x (k + 1) - x k⟫_ℝ ≤
        lam k * ((g (x (k + 1))).toReal - (g (x k)).toReal) :=
      mul_le_mul_of_nonneg_left (by linarith) (hlam k)
    rw [hsplit, h_eta_succ, h_eta_k] at hid
    linarith
  have hgrad_succ : gradF (x (k + 1)) = -(1 / s) • (y (k + 2) - x (k + 1)) := by
    have hy2 := hseq.y_succ (k + 1)
    have hsy : s • gradF (x (k + 1)) = -(y (k + 2) - x (k + 1)) := by
      rw [hy2]
      abel
    calc
      gradF (x (k + 1)) = (1 / s) • (s • gradF (x (k + 1))) := by
        rw [smul_smul, one_div_mul_cancel hs_ne, one_smul]
      _ = -(1 / s) • (y (k + 2) - x (k + 1)) := by
        rw [hsy, smul_neg, neg_smul]
  have hf_eq : f (x (k + 1)) - f xStar + abfPsi f gradF x xStar (k + 1) =
      -(1 / s) * ⟪y (k + 2) - x (k + 1), x (k + 1) - xStar⟫_ℝ := by
    rw [abfPsi_def, hgrad_succ, real_inner_smul_left]
    ring
  have hin_combine : -(1 / s) * ⟪x (k + 1) - y (k + 1), x (k + 1) - xStar⟫_ℝ -
        (1 / s) * ⟪y (k + 2) - x (k + 1), x (k + 1) - xStar⟫_ℝ =
      -(1 / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ := by
    have hadd : ⟪x (k + 1) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
        ⟪y (k + 2) - x (k + 1), x (k + 1) - xStar⟫_ℝ =
        ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ := by
      rw [← inner_add_left, show (x (k + 1) - y (k + 1)) + (y (k + 2) - x (k + 1)) =
        y (k + 2) - y (k + 1) by abel]
    rw [← hadd]
    ring
  simp only [compositeObj_def]
  linarith

end ObjectiveDecreaseEstimate

/-! ### Shared key inner-product estimate -/

section KeyInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Shared key inner-product lower bound** along an `ABF` trajectory when `f` has `L`-Lipschitz
gradient `gradF` and `0 < s ≤ 1 / L`:
`1 / 2 * ‖x (k + 1) - xStar‖ ^ 2 - 1 / 2 * ‖x k - xStar‖ ^ 2 - s * abfPsi f gradF x xStar (k + 1) +`
`s * abfPsi f gradF x xStar k ≤ ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ`. -/
theorem inner_y_succ_sub_ge {L : ℝ} {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {s : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (hsmooth : HasLipschitzGrad L f gradF) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z) (xStar : H) (k : ℕ) :
    1 / 2 * ‖x (k + 1) - xStar‖ ^ 2 - 1 / 2 * ‖x k - xStar‖ ^ 2 -
        s * abfPsi f gradF x xStar (k + 1) + s * abfPsi f gradF x xStar k ≤
      ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ := by
  have hL_pos : 0 < L := one_div_pos.1 (hs.trans_le hsL)
  have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL_pos).1 hsL
  have hL_le : L ≤ 1 / s := (le_div_iff₀ hs).2 (by linarith : L * s ≤ 1)
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))
  have hquad : L / 2 * ‖x (k + 1) - x k‖ ^ 2 ≤ 1 / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 := by
    have hcoeff : L / 2 ≤ 1 / (2 * s) := by
      rw [show 1 / (2 * s) = (1 / s) / 2 by ring]
      exact div_le_div_of_nonneg_right hL_le zero_le_two
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hs_desc : s * (f (x (k + 1)) - f (x k)) ≤
      s * ⟪gradF (x k), x (k + 1) - x k⟫_ℝ + 1 / 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      f (x (k + 1)) - f (x k) ≤ ⟪gradF (x k), x (k + 1) - x k⟫_ℝ +
        1 / (2 * s) * ‖x (k + 1) - x k‖ ^ 2) hs.le
    have hs_ne : s ≠ 0 := hs.ne'
    refine hmul.trans_eq ?_
    field_simp
  have hy_diff : y (k + 2) - y (k + 1) =
      (x (k + 1) - x k) - s • (gradF (x (k + 1)) - gradF (x k)) := by
    rw [hseq.y_succ (k + 1), hseq.y_succ k, smul_sub]
    abel
  have hinner_exp : ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ =
      ⟪x (k + 1) - x k, x (k + 1) - xStar⟫_ℝ - s * ⟪gradF (x (k + 1)), x (k + 1) - xStar⟫_ℝ +
        s * ⟪gradF (x k), x (k + 1) - xStar⟫_ℝ := by
    rw [hy_diff, inner_sub_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
    ring
  have hnorm_id : 2 * ⟪x (k + 1) - x k, x (k + 1) - xStar⟫_ℝ =
      ‖x (k + 1) - x k‖ ^ 2 + ‖x (k + 1) - xStar‖ ^ 2 - ‖x k - xStar‖ ^ 2 := by
    have hsub := norm_sub_sq_real (x (k + 1) - xStar) (x (k + 1) - x k)
    rw [show (x (k + 1) - xStar) - (x (k + 1) - x k) = x k - xStar by abel,
      real_inner_comm] at hsub
    linarith
  have hgrad_split : ⟪gradF (x k), x (k + 1) - xStar⟫_ℝ =
      ⟪gradF (x k), x k - xStar⟫_ℝ + ⟪gradF (x k), x (k + 1) - x k⟫_ℝ := by
    rw [← inner_add_right, show (x k - xStar) + (x (k + 1) - x k) = x (k + 1) - xStar by abel]
  rw [hinner_exp, hgrad_split, abfPsi_def, abfPsi_def]
  linarith

end KeyInequality

end Papers.arxiv_2604_26420

end
