module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.Defs

/-!
# Lower Oracle Approximation (LOrA) Framework

Formalization of the baseline (unaccelerated) Lower Oracle Approximation (LOrA) inexact proximal
point framework on real Hilbert spaces, its connection to exact proximal subproblems, its concrete
realizations by the proximal gradient method (PGM) and the modern proximal bundle (MPB) method, and
its non-ergodic iterate-distance, proximal-displacement, and objective-gap guarantees, proved under
standard Lean axioms.

## Main declarations

- **LOrA step, prefix, and trajectory definitions (`Papers.arxiv_2602_17878`)**:
  `loraAvgDelta`, `loraHatU`, `IsLoraStep`, `IsLoraStep.loraHatU_mem_subdifferential`,
  `IsLoraPrefix`, `IsLoraTrajectory`, `IsLoraTrajectory.isLoraPrefix`.
- **Inexact proximal-point subproblem gap bound**:
  `existsUnique_lora_prox_minimizer`, `lora_prox_subproblem_gap_nonneg`,
  `lora_prox_subproblem_gap_le`.
- **Concrete algorithmic instances of LOrA**:
  `isLoraStep_proxGradStep`, `isLoraTrajectory_proxGradIter`,
  `isLoraTrajectory_proxGradIter_half_norm_sq`,
  `existsUnique_mpb_subproblem_minimizer`, `isLoraTrajectory_mpb`.
- **Single-step inequality, iterate distance bounds, and suboptimality guarantees**:
  `lora_one_step_gap_le`, `lora_norm_sub_le_of_prefix`, `lora_norm_sub_le`,
  `lora_min_step_norm_le_of_prefix`, `lora_min_obj_gap_le_of_prefix`,
  `lora_min_step_norm_le`, `lora_min_obj_gap_le`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`):

- Section 4.1:
  `loraHatU`, `loraAvgDelta`, `IsLoraStep`, `IsLoraPrefix`, `IsLoraTrajectory`.
- Section 4.1 and Appendix C.1:
  `IsLoraStep.loraHatU_mem_subdifferential`, `existsUnique_lora_prox_minimizer`,
  `lora_prox_subproblem_gap_nonneg`, `lora_prox_subproblem_gap_le`.
- Section 4.1 Examples 1 and 2:
  `isLoraStep_proxGradStep`, `isLoraTrajectory_proxGradIter`,
  `isLoraTrajectory_proxGradIter_half_norm_sq`,
  `existsUnique_mpb_subproblem_minimizer`, `isLoraTrajectory_mpb`.
- Section 4.1 and
  Appendix C.1:
  `lora_one_step_gap_le`, `lora_norm_sub_le_of_prefix`, `lora_norm_sub_le`,
  `lora_min_step_norm_le_of_prefix`, `lora_min_obj_gap_le_of_prefix`,
  `lora_min_step_norm_le`, `lora_min_obj_gap_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### Averaged absolute error sequence -/

section AvgDelta

/-- Arithmetic mean `(∑ i ∈ Finset.range k, δ i) / (k : ℝ)` of the first `k` absolute inexactness
tolerances `δ_0, …, δ_{k - 1}`. -/
def loraAvgDelta (δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, δ i) / (k : ℝ)

/-- Definitional unfolding of `loraAvgDelta`. -/
theorem loraAvgDelta_def (δ : ℕ → ℝ) (k : ℕ) :
    loraAvgDelta δ k = (∑ i ∈ Finset.range k, δ i) / (k : ℝ) := by
  rfl

@[simp, grind =]
theorem loraAvgDelta_zero (δ : ℕ → ℝ) : loraAvgDelta δ 0 = 0 := by
  simp [loraAvgDelta_def]

/-- For `1 ≤ k`, `(k : ℝ) * loraAvgDelta δ k` equals `∑ i ∈ Finset.range k, δ i`. -/
theorem mul_loraAvgDelta {δ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * loraAvgDelta δ k = ∑ i ∈ Finset.range k, δ i := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk)
  rw [loraAvgDelta_def, mul_div_cancel₀ _ hk_ne]

/-- Nonnegativity of `loraAvgDelta δ k` when `0 ≤ δ i` for all `i < k`. -/
theorem loraAvgDelta_nonneg {δ : ℕ → ℝ} {k : ℕ} (hδ : ∀ i < k, 0 ≤ δ i) :
    0 ≤ loraAvgDelta δ k := by
  rw [loraAvgDelta_def]
  exact div_nonneg (Finset.sum_nonneg fun i hi ↦ hδ i (Finset.mem_range.1 hi)) (Nat.cast_nonneg k)

end AvgDelta

/-! ### LOrA step, finite prefix, and infinite trajectory -/

section LoraDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scaled auxiliary displacement `(A_k⁻¹).toReal • (x_k - x_next)` in a LOrA step, evaluating to
`0` when `A_k = ⊤` and to `a⁻¹ • (x_k - x_next)` when `A_k = ENNReal.ofReal a` (`0 < a`). -/
def loraHatU (A_k : ℝ≥0∞) (x_k x_next : H) : H :=
  (A_k⁻¹).toReal • (x_k - x_next)

/-- Definitional unfolding of `loraHatU`. -/
theorem loraHatU_def (A_k : ℝ≥0∞) (x_k x_next : H) :
    loraHatU A_k x_k x_next = (A_k⁻¹).toReal • (x_k - x_next) := by
  rfl

@[simp, grind =]
theorem loraHatU_top (x_k x_next : H) : loraHatU ⊤ x_k x_next = 0 := by
  simp [loraHatU_def]

/-- For `0 < a`, `loraHatU (ENNReal.ofReal a) x_k x_next` equals `a⁻¹ • (x_k - x_next)`. -/
theorem loraHatU_ofReal {a : ℝ} (ha : 0 < a) (x_k x_next : H) :
    loraHatU (ENNReal.ofReal a) x_k x_next = a⁻¹ • (x_k - x_next) := by
  rw [loraHatU_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]

/-- Single-step relation of the Lower Oracle Approximation (LOrA) framework for objective
`Φ : H → EReal` with relative tolerance `σ_L`, proximal stepsize `lam_L`, current center `x_k`,
test point `y_next`, auxiliary point `x_next`, `lam_L⁻¹`-strongly convex lower model `Γ_k`,
regularization parameter `A_k ∈ (0, ∞]`, and absolute tolerance `δ_k ≥ 0`. -/
def IsLoraStep (Φ : H → EReal) (σ_L lam_L : ℝ) (x_k y_next x_next : H)
    (Γ_k : H → EReal) (A_k : ℝ≥0∞) (δ_k : ℝ) : Prop :=
  0 ≤ δ_k ∧ 0 < A_k ∧ Φ y_next ≠ ⊤ ∧ IsClosedProperStrongConvex lam_L⁻¹ Γ_k ∧
    (∀ z : H, Γ_k z ≤ Φ z + (((2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal)) ∧
    (Γ_k x_next ≠ ⊤ ∧ ∀ z : H,
      Γ_k x_next + (((A_k⁻¹).toReal / 2 * ‖x_next - x_k‖ ^ 2 : ℝ) : EReal) ≤
        Γ_k z + (((A_k⁻¹).toReal / 2 * ‖z - x_k‖ ^ 2 : ℝ) : EReal)) ∧
    ‖lam_L • loraHatU A_k x_k x_next‖ ^ 2 +
      2 * lam_L * ((Φ y_next).toReal + (2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2 -
        (Γ_k x_next).toReal) ≤
        σ_L * ‖y_next - x_k‖ ^ 2 + 2 * lam_L * δ_k

/-- Definitional unfolding of `IsLoraStep`. -/
theorem isLoraStep_def (Φ : H → EReal) (σ_L lam_L : ℝ) (x_k y_next x_next : H)
    (Γ_k : H → EReal) (A_k : ℝ≥0∞) (δ_k : ℝ) :
    IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k =
      (0 ≤ δ_k ∧ 0 < A_k ∧ Φ y_next ≠ ⊤ ∧ IsClosedProperStrongConvex lam_L⁻¹ Γ_k ∧
        (∀ z : H, Γ_k z ≤ Φ z + (((2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal)) ∧
        (Γ_k x_next ≠ ⊤ ∧ ∀ z : H,
          Γ_k x_next + (((A_k⁻¹).toReal / 2 * ‖x_next - x_k‖ ^ 2 : ℝ) : EReal) ≤
            Γ_k z + (((A_k⁻¹).toReal / 2 * ‖z - x_k‖ ^ 2 : ℝ) : EReal)) ∧
        ‖lam_L • loraHatU A_k x_k x_next‖ ^ 2 +
          2 * lam_L * ((Φ y_next).toReal + (2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2 -
            (Γ_k x_next).toReal) ≤
            σ_L * ‖y_next - x_k‖ ^ 2 + 2 * lam_L * δ_k) := by
  rfl

@[simp, grind =]
theorem isLoraStep_iff {Φ : H → EReal} {σ_L lam_L : ℝ} {x_k y_next x_next : H}
    {Γ_k : H → EReal} {A_k : ℝ≥0∞} {δ_k : ℝ} :
    IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k ↔
      0 ≤ δ_k ∧ 0 < A_k ∧ Φ y_next ≠ ⊤ ∧ IsClosedProperStrongConvex lam_L⁻¹ Γ_k ∧
        (∀ z : H, Γ_k z ≤ Φ z + (((2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal)) ∧
        (Γ_k x_next ≠ ⊤ ∧ ∀ z : H,
          Γ_k x_next + (((A_k⁻¹).toReal / 2 * ‖x_next - x_k‖ ^ 2 : ℝ) : EReal) ≤
            Γ_k z + (((A_k⁻¹).toReal / 2 * ‖z - x_k‖ ^ 2 : ℝ) : EReal)) ∧
        ‖lam_L • loraHatU A_k x_k x_next‖ ^ 2 +
          2 * lam_L * ((Φ y_next).toReal + (2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2 -
            (Γ_k x_next).toReal) ≤
            σ_L * ‖y_next - x_k‖ ^ 2 + 2 * lam_L * δ_k := by
  rfl

namespace IsLoraStep

variable {Φ : H → EReal} {σ_L lam_L : ℝ} {x_k y_next x_next : H}
  {Γ_k : H → EReal} {A_k : ℝ≥0∞} {δ_k : ℝ}

/-- The absolute error tolerance `δ_k` in a LOrA step is nonnegative. -/
theorem delta_nonneg (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) : 0 ≤ δ_k := h.1
/-- The auxiliary regularization parameter `A_k` in a LOrA step is strictly positive. -/
theorem A_pos (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) : 0 < A_k := h.2.1
/-- The test point `y_next` lies in the effective domain `{z | Φ z ≠ ⊤}`. -/
theorem apply_y_ne_top (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) :
    Φ y_next ≠ ⊤ := h.2.2.1
/-- The lower model `Γ_k` is closed, proper, and `lam_L⁻¹`-strongly convex. -/
theorem strongConvex_gamma (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) :
    IsClosedProperStrongConvex lam_L⁻¹ Γ_k := h.2.2.2.1
/-- Pointwise quadratic lower-model bound `Γ_k z ≤ Φ z + (2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2`. -/
theorem gamma_le (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) (z : H) :
    Γ_k z ≤ Φ z + (((2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal) := h.2.2.2.2.1 z
/-- The auxiliary minimizer `x_next` lies in `{z | Γ_k z ≠ ⊤}`. -/
theorem apply_x_ne_top (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) :
    Γ_k x_next ≠ ⊤ := h.2.2.2.2.2.1.1
/-- Global optimality of `x_next` for `z ↦ Γ_k z + (A_k⁻¹).toReal / 2 * ‖z - x_k‖ ^ 2`. -/
theorem isMin_gamma_add_quad (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) (z : H) :
    Γ_k x_next + (((A_k⁻¹).toReal / 2 * ‖x_next - x_k‖ ^ 2 : ℝ) : EReal) ≤
      Γ_k z + (((A_k⁻¹).toReal / 2 * ‖z - x_k‖ ^ 2 : ℝ) : EReal) := h.2.2.2.2.2.1.2 z
/-- Combined relative and absolute inexactness inequality of a LOrA step. -/
theorem inexact_le (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) :
    ‖lam_L • loraHatU A_k x_k x_next‖ ^ 2 +
      2 * lam_L * ((Φ y_next).toReal + (2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2 -
        (Γ_k x_next).toReal) ≤
        σ_L * ‖y_next - x_k‖ ^ 2 + 2 * lam_L * δ_k := h.2.2.2.2.2.2

/-- Because `Γ_k` is proper and bounds `Φ + (2 * lam_L)⁻¹ * ‖· - x_k‖ ^ 2` from below, `Φ` never
takes the value `⊥`. -/
theorem ne_bot (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) (z : H) : Φ z ≠ ⊥ := by
  intro hbot
  have hle := h.gamma_le z
  rw [hbot, EReal.bot_add] at hle
  exact h.strongConvex_gamma.isClosedProperConvex.ne_bot z (le_bot_iff.1 hle)

/-- Subdifferential optimality condition `loraHatU A_k x_k x_next ∈ ∂Γ_k(x_next)` for the auxiliary
minimizer `x_next` in a LOrA step. -/
theorem loraHatU_mem_subdifferential (h : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k) :
    loraHatU A_k x_k x_next ∈ TauCeti.subdifferential (innerₗ H) Γ_k x_next := by
  rw [loraHatU_def, ← isMinOn_add_quad_iff_mem_subdifferential
    h.strongConvex_gamma.isClosedProperConvex ENNReal.toReal_nonneg x_k x_next]
  exact h.isMin_gamma_add_quad

end IsLoraStep

/-- Finite `K`-step prefix of the LOrA framework (`0 ≤ σ_L < 1`, `0 < lam_L`, `x 0 ∈ dom Φ`,
`y 0 = x 0`, and `IsLoraStep` for every `k < K`), capturing outer loops that terminate once an
optimality criterion is met. -/
def IsLoraPrefix (Φ : H → EReal) (σ_L lam_L : ℝ) (x y : ℕ → H)
    (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) (δ : ℕ → ℝ) (K : ℕ) : Prop :=
  IsClosedProperConvex Φ ∧ 0 ≤ σ_L ∧ σ_L < 1 ∧ 0 < lam_L ∧ Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
    ∀ k < K, IsLoraStep Φ σ_L lam_L (x k) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ k)

/-- Definitional unfolding of `IsLoraPrefix`. -/
theorem isLoraPrefix_def (Φ : H → EReal) (σ_L lam_L : ℝ) (x y : ℕ → H)
    (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) (δ : ℕ → ℝ) (K : ℕ) :
    IsLoraPrefix Φ σ_L lam_L x y Γ A δ K =
      (IsClosedProperConvex Φ ∧ 0 ≤ σ_L ∧ σ_L < 1 ∧ 0 < lam_L ∧ Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
        ∀ k < K, IsLoraStep Φ σ_L lam_L (x k) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ k)) := by
  rfl

@[simp, grind =]
theorem isLoraPrefix_iff {Φ : H → EReal} {σ_L lam_L : ℝ} {x y : ℕ → H}
    {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {δ : ℕ → ℝ} {K : ℕ} :
    IsLoraPrefix Φ σ_L lam_L x y Γ A δ K ↔
      IsClosedProperConvex Φ ∧ 0 ≤ σ_L ∧ σ_L < 1 ∧ 0 < lam_L ∧ Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
        ∀ k < K, IsLoraStep Φ σ_L lam_L (x k) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ k) := by
  rfl

namespace IsLoraPrefix

variable {Φ : H → EReal} {σ_L lam_L : ℝ} {x y : ℕ → H}
  {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {δ : ℕ → ℝ}

/-- Closedness, properness, and convexity of `Φ` along a LOrA prefix. -/
theorem closedProperConvex {K : ℕ} (h : IsLoraPrefix Φ σ_L lam_L x y Γ A δ K) :
    IsClosedProperConvex Φ := h.1
/-- Nonnegativity `0 ≤ σ_L` of the relative error parameter. -/
theorem sigma_nonneg {K : ℕ} (h : IsLoraPrefix Φ σ_L lam_L x y Γ A δ K) : 0 ≤ σ_L := h.2.1
/-- Strict contraction bound `σ_L < 1` of the relative error parameter. -/
theorem sigma_lt_one {K : ℕ} (h : IsLoraPrefix Φ σ_L lam_L x y Γ A δ K) : σ_L < 1 := h.2.2.1
/-- Positivity `0 < lam_L` of the proximal stepsize parameter. -/
theorem lam_pos {K : ℕ} (h : IsLoraPrefix Φ σ_L lam_L x y Γ A δ K) : 0 < lam_L := h.2.2.2.1
/-- Initial point feasibility `Φ (x 0) ≠ ⊤`. -/
theorem x0_ne_top {K : ℕ} (h : IsLoraPrefix Φ σ_L lam_L x y Γ A δ K) : Φ (x 0) ≠ ⊤ := h.2.2.2.2.1
/-- Initial test-point agreement `y 0 = x 0`. -/
theorem y0_eq_x0 {K : ℕ} (h : IsLoraPrefix Φ σ_L lam_L x y Γ A δ K) : y 0 = x 0 := h.2.2.2.2.2.1
/-- The `k`-th transition (`k < K`) satisfies `IsLoraStep`. -/
theorem step {K k : ℕ} (h : IsLoraPrefix Φ σ_L lam_L x y Γ A δ K) (hk : k < K) :
    IsLoraStep Φ σ_L lam_L (x k) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ k) :=
  h.2.2.2.2.2.2 k hk

/-- Restricting a `K₂`-step LOrA prefix to `K₁ ≤ K₂` steps yields a `K₁`-step LOrA prefix. -/
theorem mono {K₁ K₂ : ℕ} (h : IsLoraPrefix Φ σ_L lam_L x y Γ A δ K₂) (hle : K₁ ≤ K₂) :
    IsLoraPrefix Φ σ_L lam_L x y Γ A δ K₁ :=
  ⟨h.closedProperConvex, h.sigma_nonneg, h.sigma_lt_one, h.lam_pos, h.x0_ne_top, h.y0_eq_x0,
    fun _ hk ↦ h.step (hk.trans_le hle)⟩

end IsLoraPrefix

/-- Infinite trajectory of the LOrA framework (`0 ≤ σ_L < 1`, `0 < lam_L`, `x 0 ∈ dom Φ`,
`y 0 = x 0`, and `IsLoraStep` for all `k : ℕ`). -/
def IsLoraTrajectory (Φ : H → EReal) (σ_L lam_L : ℝ) (x y : ℕ → H)
    (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) (δ : ℕ → ℝ) : Prop :=
  IsClosedProperConvex Φ ∧ 0 ≤ σ_L ∧ σ_L < 1 ∧ 0 < lam_L ∧ Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
    ∀ k : ℕ, IsLoraStep Φ σ_L lam_L (x k) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ k)

/-- Definitional unfolding of `IsLoraTrajectory`. -/
theorem isLoraTrajectory_def (Φ : H → EReal) (σ_L lam_L : ℝ) (x y : ℕ → H)
    (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) (δ : ℕ → ℝ) :
    IsLoraTrajectory Φ σ_L lam_L x y Γ A δ =
      (IsClosedProperConvex Φ ∧ 0 ≤ σ_L ∧ σ_L < 1 ∧ 0 < lam_L ∧ Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
        ∀ k : ℕ, IsLoraStep Φ σ_L lam_L (x k) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ k)) := by
  rfl

@[simp, grind =]
theorem isLoraTrajectory_iff {Φ : H → EReal} {σ_L lam_L : ℝ} {x y : ℕ → H}
    {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {δ : ℕ → ℝ} :
    IsLoraTrajectory Φ σ_L lam_L x y Γ A δ ↔
      IsClosedProperConvex Φ ∧ 0 ≤ σ_L ∧ σ_L < 1 ∧ 0 < lam_L ∧ Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
        ∀ k : ℕ, IsLoraStep Φ σ_L lam_L (x k) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ k) := by
  rfl

/-- Every infinite LOrA trajectory restricts to a valid `K`-step LOrA prefix for every `K : ℕ`. -/
theorem IsLoraTrajectory.isLoraPrefix {Φ : H → EReal} {σ_L lam_L : ℝ} {x y : ℕ → H}
    {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {δ : ℕ → ℝ}
    (h : IsLoraTrajectory Φ σ_L lam_L x y Γ A δ) (K : ℕ) :
    IsLoraPrefix Φ σ_L lam_L x y Γ A δ K :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun k _ ↦ h.2.2.2.2.2.2 k⟩

end LoraDefs

/-! ### Inexact proximal-point subproblem gap bound -/

section ProxSubproblemGap

section NormedHelper

variable {H : Type*} [NormedAddCommGroup H]

private lemma apply_add_quad_toReal_le {Φ : H → EReal} {c : ℝ} {x_k u v : H}
    (hbot : ∀ z, Φ z ≠ ⊥) (hv_top : Φ v ≠ ⊤)
    (hle : Φ u + ((c * ‖u - x_k‖ ^ 2 : ℝ) : EReal) ≤ Φ v + ((c * ‖v - x_k‖ ^ 2 : ℝ) : EReal)) :
    Φ u ≠ ⊤ ∧ (Φ u).toReal + c * ‖u - x_k‖ ^ 2 ≤ (Φ v).toReal + c * ‖v - x_k‖ ^ 2 := by
  have hrhs_top : Φ v + ((c * ‖v - x_k‖ ^ 2 : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top hv_top (EReal.coe_ne_top _)
  have hlhs_top : Φ u + ((c * ‖u - x_k‖ ^ 2 : ℝ) : EReal) ≠ ⊤ := ne_top_of_le_ne_top hrhs_top hle
  have hu_top : Φ u ≠ ⊤ := fun hut ↦ hlhs_top (by rw [hut, EReal.top_add_coe])
  rw [← EReal.coe_toReal hu_top (hbot u), ← EReal.coe_toReal hv_top (hbot v),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact ⟨hu_top, hle⟩

end NormedHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Complete

variable [CompleteSpace H]

/-- Existence and uniqueness of the exact proximal subproblem minimizer
`xHatStar = argmin_z (Φ z + (2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2)` on a complete real inner product space
when `Φ` is closed, proper, and convex and `0 < lam_L`. -/
theorem existsUnique_lora_prox_minimizer {Φ : H → EReal} {lam_L : ℝ}
    (hΦ : IsClosedProperConvex Φ) (hlam : 0 < lam_L) (x_k : H) :
    ∃! xHatStar : H, Φ xHatStar ≠ ⊤ ∧ ∀ z : H,
      Φ xHatStar + (((2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2 : ℝ) : EReal) ≤
        Φ z + (((2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal) := by
  simpa only [show lam_L⁻¹ / 2 = (2 * lam_L)⁻¹ by ring] using
    existsUnique_isMin_add_quad hΦ.isClosedProperStrongConvex_zero (inv_nonneg.2 hlam.le)
      (by positivity) x_k

end Complete

/-- Nonnegativity of the proximal subproblem optimality gap at `y_next` relative to a proximal
subproblem minimizer `xHatStar`. -/
theorem lora_prox_subproblem_gap_nonneg {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x_k y_next x_next : H} {Γ_k : H → EReal} {A_k : ℝ≥0∞} {δ_k : ℝ}
    (hstep : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k)
    {xHatStar : H}
    (hxHat : ∀ z : H,
      Φ xHatStar + (((2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2 : ℝ) : EReal) ≤
        Φ z + (((2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal)) :
    0 ≤ (Φ y_next).toReal + (2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2 -
      (Φ xHatStar).toReal - (2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2 := by
  have ⟨_, hle⟩ := apply_add_quad_toReal_le hstep.ne_bot hstep.apply_y_ne_top (hxHat y_next)
  linarith

/-- Inexact proximal-point subproblem bound for a LOrA step: if `xHatStar` minimizes the exact
proximal subproblem `z ↦ Φ z + (2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2`, then `y_next` satisfies the mixed
relative-absolute subproblem gap bound
`(Φ y_next).toReal + (2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2 - (Φ xHatStar).toReal -
  (2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2 ≤ σ_L / (2 * lam_L) * ‖y_next - x_k‖ ^ 2 + δ_k`. -/
theorem lora_prox_subproblem_gap_le {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x_k y_next x_next : H} {Γ_k : H → EReal} {A_k : ℝ≥0∞} {δ_k : ℝ}
    (hΦ : IsClosedProperConvex Φ) (hlam : 0 < lam_L)
    (hstep : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k A_k δ_k)
    {xHatStar : H}
    (hxHat : ∀ z : H,
      Φ xHatStar + (((2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2 : ℝ) : EReal) ≤
        Φ z + (((2 * lam_L)⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal)) :
    (Φ y_next).toReal + (2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2 -
      (Φ xHatStar).toReal - (2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2 ≤
        σ_L / (2 * lam_L) * ‖y_next - x_k‖ ^ 2 + δ_k := by
  have ⟨hxHat_top, _⟩ := apply_add_quad_toReal_le hΦ.ne_bot hstep.apply_y_ne_top (hxHat y_next)
  have hΓ_le := hstep.gamma_le xHatStar
  have hrhs_top : Φ xHatStar + (((2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2 : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top hxHat_top (EReal.coe_ne_top _)
  have hΓ_xHat_top : Γ_k xHatStar ≠ ⊤ := ne_top_of_le_ne_top hrhs_top hΓ_le
  have hΓ_real : (Γ_k xHatStar).toReal ≤
      (Φ xHatStar).toReal + (2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2 := by
    have h1 := EReal.toReal_le_toReal hΓ_le
      (hstep.strongConvex_gamma.isClosedProperConvex.ne_bot xHatStar) hrhs_top
    rwa [← EReal.coe_toReal hxHat_top (hΦ.ne_bot xHatStar), ← EReal.coe_add,
      EReal.toReal_coe] at h1
  set uHat := loraHatU A_k x_k x_next
  have hsub := hstep.strongConvex_gamma.subgradient_ineq
    hstep.loraHatU_mem_subdifferential hΓ_xHat_top
  have hsq_nonneg : 0 ≤ ‖lam_L • uHat + (xHatStar - x_next)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow,
    real_inner_smul_left] at hsq_nonneg
  have hinex := hstep.inexact_le
  rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow] at hinex
  have h2lam_pos : 0 < 2 * lam_L := by positivity
  have h2lam_ne : 2 * lam_L ≠ 0 := h2lam_pos.ne'
  have hmul_sub : 2 * lam_L * (Γ_k x_next).toReal + 2 * lam_L * ⟪uHat, xHatStar - x_next⟫ +
      ‖xHatStar - x_next‖ ^ 2 ≤
      2 * lam_L * (Φ xHatStar).toReal + ‖xHatStar - x_k‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (hsub.trans hΓ_real) h2lam_pos.le
    have hsimp1 : 2 * lam_L * (lam_L⁻¹ / 2) = 1 := by field_simp
    have hsimp2 : 2 * lam_L * (2 * lam_L)⁻¹ = 1 := by field_simp
    calc 2 * lam_L * (Γ_k x_next).toReal + 2 * lam_L * ⟪uHat, xHatStar - x_next⟫ +
          ‖xHatStar - x_next‖ ^ 2
        = 2 * lam_L * ((Γ_k x_next).toReal + ⟪uHat, xHatStar - x_next⟫ +
            lam_L⁻¹ / 2 * ‖xHatStar - x_next‖ ^ 2) := by
            linear_combination -‖xHatStar - x_next‖ ^ 2 * hsimp1
      _ ≤ 2 * lam_L * ((Φ xHatStar).toReal + (2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2) := hm
      _ = 2 * lam_L * (Φ xHatStar).toReal + ‖xHatStar - x_k‖ ^ 2 := by
            linear_combination ‖xHatStar - x_k‖ ^ 2 * hsimp2
  have hcomb : 2 * lam_L * ((Φ y_next).toReal + (2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2 -
      (Φ xHatStar).toReal - (2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2) ≤
      σ_L * ‖y_next - x_k‖ ^ 2 + 2 * lam_L * δ_k := by
    have hsimp2 : 2 * lam_L * (2 * lam_L)⁻¹ = 1 := by field_simp
    linarith [hinex, hsq_nonneg, hmul_sub,
      show 2 * lam_L * ((2 * lam_L)⁻¹ * ‖xHatStar - x_k‖ ^ 2) = ‖xHatStar - x_k‖ ^ 2 by
        linear_combination ‖xHatStar - x_k‖ ^ 2 * hsimp2]
  exact (le_div_iff₀' h2lam_pos).2 hcomb |>.trans_eq (by field_simp)

end ProxSubproblemGap

/-! ### Concrete instances: proximal gradient and modern proximal bundle methods -/

section ConcreteInstances

section NormedModelHelper

variable {H : Type*} [NormedAddCommGroup H]

private lemma model_eq_erealCompositeObj_add_quad (g : H → ℝ) (h : H → EReal)
    (hbot : ∀ z, h z ≠ ⊥) (c : ℝ) (x_k : H) :
    (fun z : H ↦ ((g z + (2 * c)⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal) + h z) =
      fun z : H ↦ TauCeti.erealCompositeObj g h z +
        (((c⁻¹ / 2) * ‖z - x_k‖ ^ 2 : ℝ) : EReal) := by
  ext z
  have hc : (2 * c)⁻¹ = c⁻¹ / 2 := by ring
  rw [TauCeti.erealCompositeObj_def, hc]
  rcases eq_or_ne (h z) ⊤ with hzt | hzt
  · rw [hzt, EReal.coe_add_top, EReal.coe_add_top, EReal.top_add_coe]
  · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring

end NormedModelHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section ProximalGradient

variable [CompleteSpace H]

/-- Single-step LOrA realization of the proximal gradient update
`x_next = proxGradStep grad_f h η x_k` with `0 < η` (in particular for `(η : ℝ) * L_f ≤ 1`,
yielding `0 ≤ σ_L ≤ 1` with `σ_L = (η : ℝ) * L_f`), `lam_L = (η : ℝ)`, `A_k = ⊤`, `δ_k = 0`, and
quadratic-linearized lower model
`Γ_k(z) = f(x_k) + ⟪grad_f x_k, z - x_k⟫ + (2 * η)⁻¹ * ‖z - x_k‖ ^ 2 + h(z)`. -/
theorem isLoraStep_proxGradStep {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f : ℝ} {η : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hh : IsClosedProperConvex h) (hη : 0 < η) (x_k : H) :
    let x_next := TauCeti.proxGradStep grad_f h η x_k
    IsLoraStep (TauCeti.erealCompositeObj f h) ((η : ℝ) * L_f) (η : ℝ) x_k x_next x_next
      (fun z ↦ ((f x_k + ⟪grad_f x_k, z - x_k⟫ +
        (2 * (η : ℝ))⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal) + h z)
      ⊤ 0 := by
  dsimp only
  set x_next := TauCeti.proxGradStep grad_f h η x_k
  set Φ := TauCeti.erealCompositeObj f h
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  let ℓ : H → ℝ := fun z ↦ f x_k + ⟪grad_f x_k, z - x_k⟫
  let Γ_k : H → EReal := fun z ↦
    ((ℓ z + (2 * (η : ℝ))⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal) + h z
  have hℓ_conv : ConvexOn ℝ univ ℓ := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
    have hcomb : (a • z₁ + b • z₂) - x_k = a • (z₁ - x_k) + b • (z₂ - x_k) := by
      calc (a • z₁ + b • z₂) - x_k = (a • z₁ + b • z₂) - (a + b) • x_k := by
            rw [hab, one_smul]
        _ = a • (z₁ - x_k) + b • (z₂ - x_k) := by module
    dsimp only [ℓ]
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul]
    have hf1 : a * f x_k + b * f x_k = f x_k := by rw [← add_mul, hab, one_mul]
    linarith⟩
  have hℓ_cont : Continuous ℓ := by fun_prop
  have hℓ_deriv : ∀ z : H, HasFDerivAt ℓ (innerSL ℝ (grad_f x_k)) z := fun z ↦ by
    have hin := ((innerSL ℝ (grad_f x_k)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const x_k)).const_add (f x_k)
    have hfun : (fun y : H ↦ f x_k + ((innerSL ℝ (grad_f x_k)) (y - x_k))) = ℓ := by
      ext y; simp [ℓ]
    exact hfun ▸ hin.congr_fderiv (by ext v; simp)
  have hΓ_eq : Γ_k = fun z ↦ TauCeti.erealCompositeObj ℓ h z +
      ((((η : ℝ)⁻¹ / 2) * ‖z - x_k‖ ^ 2 : ℝ) : EReal) :=
    model_eq_erealCompositeObj_add_quad ℓ h hh.ne_bot (η : ℝ) x_k
  have hℓh_cpc : IsClosedProperConvex (TauCeti.erealCompositeObj ℓ h) :=
    hh.erealCompositeObj hℓ_conv hℓ_cont
  have hΓ_sc : IsClosedProperStrongConvex (η : ℝ)⁻¹ Γ_k := by
    rw [hΓ_eq]
    simpa only [zero_add] using
      hℓh_cpc.isClosedProperStrongConvex_zero.add_quad (inv_nonneg.2 hη_pos.le) x_k
  have hx_next_dom : h x_next ≠ ⊤ :=
    TauCeti.apply_proxGradStep_ne_top grad_f hh.isProper hh.lowerSemicontinuous hh.convex_epigraph
      hη x_k
  have hΦ_next_top : Φ x_next ≠ ⊤ := mt TauCeti.erealCompositeObj_eq_top_iff.1 hx_next_dom
  have hΓ_next_top : Γ_k x_next ≠ ⊤ :=
    EReal.add_ne_top (EReal.coe_ne_top _) hx_next_dom
  have hΓ_le (z : H) : Γ_k z ≤ Φ z + (((2 * (η : ℝ))⁻¹ * ‖z - x_k‖ ^ 2 : ℝ) : EReal) := by
    rcases eq_or_ne (h z) ⊤ with hzt | hzt
    · rw [show Φ z = ⊤ from TauCeti.erealCompositeObj_eq_top_iff.2 hzt, EReal.top_add_coe]
      exact le_top
    · have hf_supp := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt x_k) z
      dsimp only [Γ_k, Φ, ℓ]
      rw [TauCeti.erealCompositeObj_def, ← EReal.coe_toReal hzt (hh.ne_bot z),
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hΓ_min (z : H) :
      Γ_k x_next + (((((⊤ : ℝ≥0∞)⁻¹).toReal / 2) * ‖x_next - x_k‖ ^ 2 : ℝ) : EReal) ≤
        Γ_k z + (((((⊤ : ℝ≥0∞)⁻¹).toReal / 2) * ‖z - x_k‖ ^ 2 : ℝ) : EReal) := by
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_div, zero_mul, EReal.coe_zero, add_zero]
    have hsub_h := TauCeti.gradMapping_sub_mem_subdifferential grad_f hh.isProper
      hh.lowerSemicontinuous hh.convex_epigraph hη x_k
    rw [TauCeti.gradMapping_of_pos grad_f h hη x_k] at hsub_h
    have hsub_comp : (η : ℝ)⁻¹ • (x_k - x_next) ∈
        TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj ℓ h) x_next :=
      (mem_subdifferential_erealCompositeObj_iff hh.isProper hh.convex_epigraph hℓ_conv
        hℓ_deriv x_next _).2 hsub_h
    have hmin_quad := (isMinOn_add_quad_iff_mem_subdifferential hℓh_cpc
      (inv_nonneg.2 hη_pos.le) x_k x_next).2 hsub_comp
    simpa only [hΓ_eq] using hmin_quad z
  have hinex : ‖(η : ℝ) • loraHatU ⊤ x_k x_next‖ ^ 2 +
      2 * (η : ℝ) * ((Φ x_next).toReal +
        (2 * (η : ℝ))⁻¹ * ‖x_next - x_k‖ ^ 2 - (Γ_k x_next).toReal) ≤
      ((η : ℝ) * L_f) * ‖x_next - x_k‖ ^ 2 + 2 * (η : ℝ) * 0 := by
    rw [loraHatU_top, smul_zero, norm_zero, zero_pow two_ne_zero, zero_add, mul_zero, add_zero]
    have hΦ_real : (Φ x_next).toReal = f x_next + (h x_next).toReal := by
      dsimp only [Φ]
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _) hx_next_dom,
        EReal.toReal_coe, TauCeti.compositeObj_def]
    have hΓ_real : (Γ_k x_next).toReal =
        ℓ x_next + (2 * (η : ℝ))⁻¹ * ‖x_next - x_k‖ ^ 2 + (h x_next).toReal := by
      conv_lhs =>
        dsimp only [Γ_k]
        rw [← EReal.coe_toReal hx_next_dom (hh.ne_bot _), ← EReal.coe_add, EReal.toReal_coe]
    rw [hΦ_real, hΓ_real]
    have hdesc := hf_lip.apply_le_add_inner_add_div_norm_sq x_k x_next
    dsimp only [ℓ]
    nlinarith
  exact ⟨le_rfl, ENNReal.zero_lt_top, hΦ_next_top, hΓ_sc, hΓ_le, ⟨hΓ_next_top, hΓ_min⟩, hinex⟩

/-- The proximal gradient method `x_{k + 1} = prox_{η h}(x_k - η • grad_f x_k)` with stepsize
`0 < η` satisfying `(η : ℝ) * L_f < 1` and `x₀ ∈ dom h` realizes an infinite LOrA trajectory for
`erealCompositeObj f h` with `σ_L = (η : ℝ) * L_f`, `lam_L = (η : ℝ)`, `A_k = ⊤`, `δ_k = 0`, and
quadratic-linearized lower model
`Γ_k(z) = f(x_k) + ⟪grad_f x_k, z - x_k⟫ + (2 * η)⁻¹ * ‖z - x_k‖ ^ 2 + h(z)`. -/
theorem isLoraTrajectory_proxGradIter {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f : ℝ} {η : ℝ≥0} {x₀ : H}
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hh : IsClosedProperConvex h) (hη : 0 < η) (hηL : (η : ℝ) * L_f < 1)
    (hx₀ : h x₀ ≠ ⊤) :
    let x := TauCeti.proxGradIter grad_f h η x₀
    IsLoraTrajectory (TauCeti.erealCompositeObj f h) ((η : ℝ) * L_f) (η : ℝ) x x
      (fun k z ↦ ((f (x k) + ⟪grad_f (x k), z - x k⟫ +
        (2 * (η : ℝ))⁻¹ * ‖z - x k‖ ^ 2 : ℝ) : EReal) + h z)
      (fun _ ↦ ⊤) (fun _ ↦ 0) := by
  dsimp only
  set x := TauCeti.proxGradIter grad_f h η x₀
  refine ⟨hh.erealCompositeObj hf_conv hf_lip.continuous,
    mul_nonneg (NNReal.coe_nonneg η) hf_lip.nonneg,
    hηL, NNReal.coe_pos.2 hη, ?_, rfl, fun k ↦ ?_⟩
  · rw [show x 0 = x₀ from TauCeti.proxGradIter_zero grad_f h η x₀]
    exact mt TauCeti.erealCompositeObj_eq_top_iff.1 hx₀
  · rw [show x (k + 1) = TauCeti.proxGradStep grad_f h η (x k) from
      TauCeti.proxGradIter_succ grad_f h η x₀ k]
    exact isLoraStep_proxGradStep hf_conv hf_lip hh hη (x k)

/-- Concrete non-vacuity witness on any complete real inner product space `H`: proximal gradient
descent on `f(x) = ‖x‖ ^ 2 / 2` (`h = 0`, `η = 1 / 2`) generates a valid infinite LOrA trajectory
with `σ_L = 1 / 2` and `lam_L = 1 / 2`. -/
theorem isLoraTrajectory_proxGradIter_half_norm_sq (x₀ : H) :
    let x := TauCeti.proxGradIter id 0 (1 / 2 : ℝ≥0) x₀
    IsLoraTrajectory (TauCeti.erealCompositeObj (fun z : H ↦ ‖z‖ ^ 2 / 2) 0)
      (1 / 2) (1 / 2) x x
      (fun k z ↦ ((‖x k‖ ^ 2 / 2 + ⟪x k, z - x k⟫ +
        (2 * (1 / 2 : ℝ))⁻¹ * ‖z - x k‖ ^ 2 : ℝ) : EReal) + 0)
      (fun _ ↦ ⊤) (fun _ ↦ 0) := by
  have hconv : ConvexOn ℝ univ (fun z : H ↦ ‖z‖ ^ 2 / 2) := ⟨convex_univ,
    fun z₁ _ z₂ _ a b ha hb hab ↦ by
      have htri : ‖a • z₁ + b • z₂‖ ≤ a * ‖z₁‖ + b * ‖z₂‖ :=
        (norm_add_le _ _).trans_eq <| by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hsq : ‖a • z₁ + b • z₂‖ ^ 2 ≤ (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hb_eq : b = 1 - a := by linarith
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), mul_nonneg ha hb,
        show (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 =
          a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - a * b * (‖z₁‖ - ‖z₂‖) ^ 2 by rw [hb_eq]; ring]⟩
  have hh0 : IsClosedProperConvex (0 : H → EReal) :=
    isClosedProperConvex_coe (convexOn_const 0 convex_univ) continuous_const
  have hstep := isLoraTrajectory_proxGradIter hconv TauCeti.hasLipschitzGrad_half_norm_sq hh0
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) * 1 < 1)
    (x₀ := x₀) (by simp)
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, mul_one, id_eq,
    Pi.zero_apply] using hstep

/-- Existence and uniqueness of the bundle subproblem minimizer
`argmin_u (M_j u + h u + (2 * lam)⁻¹ * ‖u - x_k‖ ^ 2)` in the modern proximal bundle method on any
complete real inner product space. -/
theorem existsUnique_mpb_subproblem_minimizer {M_j : H → ℝ} {h : H → EReal} {lam : ℝ}
    (hM_conv : ConvexOn ℝ univ M_j) (hM_cont : Continuous M_j)
    (hh : IsClosedProperConvex h) (hlam : 0 < lam) (x_k : H) :
    ∃! x_j : H, h x_j ≠ ⊤ ∧ ∀ u : H,
      ((M_j x_j + (2 * lam)⁻¹ * ‖x_j - x_k‖ ^ 2 : ℝ) : EReal) + h x_j ≤
        ((M_j u + (2 * lam)⁻¹ * ‖u - x_k‖ ^ 2 : ℝ) : EReal) + h u := by
  let Γ : H → EReal := fun u ↦ ((M_j u + (2 * lam)⁻¹ * ‖u - x_k‖ ^ 2 : ℝ) : EReal) + h u
  have hΓ_eq : Γ = fun u ↦ TauCeti.erealCompositeObj M_j h u +
      (((lam⁻¹ / 2) * ‖u - x_k‖ ^ 2 : ℝ) : EReal) :=
    model_eq_erealCompositeObj_add_quad M_j h hh.ne_bot lam x_k
  have hΓ_sc : IsClosedProperStrongConvex lam⁻¹ Γ := by
    rw [hΓ_eq]
    simpa only [zero_add] using
      (hh.erealCompositeObj hM_conv hM_cont).isClosedProperStrongConvex_zero.add_quad
        (inv_nonneg.2 hlam.le) x_k
  have htop_iff (u : H) : Γ u ≠ ⊤ ↔ h u ≠ ⊤ := by
    change TauCeti.erealCompositeObj (fun z ↦ M_j z + (2 * lam)⁻¹ * ‖z - x_k‖ ^ 2) h u ≠ ⊤ ↔ _
    rw [ne_eq, TauCeti.erealCompositeObj_eq_top_iff]
  simpa only [htop_iff] using hΓ_sc.existsUnique_isMin (inv_pos.2 hlam)

end ProximalGradient

/-- Serious steps of the modern proximal bundle (MPB) method for minimizing `f + h` with convex
continuous lower bundle models `M k ≤ f`, proximal parameter `0 < lam`, and serious-step gap
criterion `t_k ≤ δ_tol` (`0 ≤ δ_tol`) form an infinite LOrA trajectory with `σ_L = 0`,
`lam_L = lam`, `A_k = ⊤`, and `δ_k = δ_tol`. -/
theorem isLoraTrajectory_mpb {f : H → ℝ} {h : H → EReal} {M : ℕ → H → ℝ}
    {lam δ_tol : ℝ} {x₀ : H} {x y : ℕ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_cont : Continuous f) (hh : IsClosedProperConvex h)
    (hlam : 0 < lam) (hδ : 0 ≤ δ_tol) (hx₀ : h x₀ ≠ ⊤)
    (hM_conv : ∀ k, ConvexOn ℝ univ (M k)) (hM_cont : ∀ k, Continuous (M k))
    (hM_le : ∀ k u, M k u ≤ f u)
    (hx_zero : x 0 = x₀) (hy_zero : y 0 = x₀)
    (hx_min : ∀ k u,
      ((M k (x (k + 1)) + (2 * lam)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) + h (x (k + 1)) ≤
        ((M k u + (2 * lam)⁻¹ * ‖u - x k‖ ^ 2 : ℝ) : EReal) + h u)
    (hy_dom : ∀ k, h (y (k + 1)) ≠ ⊤)
    (ht_le : ∀ k,
      (TauCeti.compositeObj f h (y (k + 1)) + (2 * lam)⁻¹ * ‖y (k + 1) - x k‖ ^ 2) -
        (TauCeti.compositeObj (M k) h (x (k + 1)) + (2 * lam)⁻¹ * ‖x (k + 1) - x k‖ ^ 2) ≤
          δ_tol) :
    IsLoraTrajectory (TauCeti.erealCompositeObj f h) 0 lam x y
      (fun k u ↦ ((M k u + (2 * lam)⁻¹ * ‖u - x k‖ ^ 2 : ℝ) : EReal) + h u)
      (fun _ ↦ ⊤) (fun _ ↦ δ_tol) := by
  set Φ := TauCeti.erealCompositeObj f h
  refine ⟨hh.erealCompositeObj hf_conv hf_cont, le_rfl, zero_lt_one, hlam, ?_,
    hy_zero.trans hx_zero.symm, fun k ↦ ?_⟩
  · rw [hx_zero]
    exact mt TauCeti.erealCompositeObj_eq_top_iff.1 hx₀
  · let Γ_k : H → EReal := fun u ↦
      ((M k u + (2 * lam)⁻¹ * ‖u - x k‖ ^ 2 : ℝ) : EReal) + h u
    have hΓ_eq : Γ_k = fun u ↦ TauCeti.erealCompositeObj (M k) h u +
        (((lam⁻¹ / 2) * ‖u - x k‖ ^ 2 : ℝ) : EReal) :=
      model_eq_erealCompositeObj_add_quad (M k) h hh.ne_bot lam (x k)
    have hΓ_sc : IsClosedProperStrongConvex lam⁻¹ Γ_k := by
      rw [hΓ_eq]
      simpa only [zero_add] using
        (hh.erealCompositeObj (hM_conv k) (hM_cont k)).isClosedProperStrongConvex_zero.add_quad
          (inv_nonneg.2 hlam.le) (x k)
    have hΓ_x0_top : Γ_k x₀ ≠ ⊤ := EReal.add_ne_top (EReal.coe_ne_top _) hx₀
    have hΓ_next_top : Γ_k (x (k + 1)) ≠ ⊤ := ne_top_of_le_ne_top hΓ_x0_top (hx_min k x₀)
    have hx_next_dom : h (x (k + 1)) ≠ ⊤ := fun htop ↦ hΓ_next_top <| by
      dsimp only [Γ_k]
      rw [htop, EReal.coe_add_top]
    have hΦ_y_top : Φ (y (k + 1)) ≠ ⊤ := mt TauCeti.erealCompositeObj_eq_top_iff.1 (hy_dom k)
    have hΓ_le (u : H) : Γ_k u ≤ Φ u + (((2 * lam)⁻¹ * ‖u - x k‖ ^ 2 : ℝ) : EReal) := by
      rcases eq_or_ne (h u) ⊤ with hut | hut
      · rw [show Φ u = ⊤ from TauCeti.erealCompositeObj_eq_top_iff.2 hut, EReal.top_add_coe]
        exact le_top
      · dsimp only [Γ_k, Φ]
        rw [TauCeti.erealCompositeObj_def, ← EReal.coe_toReal hut (hh.ne_bot u),
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [hM_le k u]
    have hΓ_min (z : H) :
        Γ_k (x (k + 1)) + (((((⊤ : ℝ≥0∞)⁻¹).toReal / 2) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
          Γ_k z + (((((⊤ : ℝ≥0∞)⁻¹).toReal / 2) * ‖z - x k‖ ^ 2 : ℝ) : EReal) := by
      simpa only [ENNReal.inv_top, ENNReal.toReal_zero, zero_div, zero_mul, EReal.coe_zero,
        add_zero] using hx_min k z
    have hinex : ‖lam • loraHatU ⊤ (x k) (x (k + 1))‖ ^ 2 +
        2 * lam * ((Φ (y (k + 1))).toReal +
          (2 * lam)⁻¹ * ‖y (k + 1) - x k‖ ^ 2 - (Γ_k (x (k + 1))).toReal) ≤
        0 * ‖y (k + 1) - x k‖ ^ 2 + 2 * lam * δ_tol := by
      rw [loraHatU_top, smul_zero, norm_zero, zero_pow two_ne_zero, zero_add, zero_mul, zero_add]
      have hΦ_real : (Φ (y (k + 1))).toReal = TauCeti.compositeObj f h (y (k + 1)) := by
        dsimp only [Φ]
        rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _) (hy_dom k),
          EReal.toReal_coe]
      have hΓ_real : (Γ_k (x (k + 1))).toReal =
          TauCeti.compositeObj (M k) h (x (k + 1)) + (2 * lam)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 := by
        conv_lhs =>
          dsimp only [Γ_k]
          rw [← EReal.coe_toReal hx_next_dom (hh.ne_bot _), ← EReal.coe_add, EReal.toReal_coe]
        rw [TauCeti.compositeObj_def]
        ring
      rw [hΦ_real, hΓ_real]
      exact mul_le_mul_of_nonneg_left (by linarith [ht_le k]) (by positivity)
    exact ⟨hδ, ENNReal.zero_lt_top, hΦ_y_top, hΓ_sc, hΓ_le, ⟨hΓ_next_top, hΓ_min⟩, hinex⟩

end ConcreteInstances

/-! ### Single-step inequality, iterate distance bounds, and suboptimality guarantees -/

section RealSqrtHelper

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hprod : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by linarith

end RealSqrtHelper

section ComplexityBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single-step LOrA primal-gap and proximal-displacement inequality when `A_k = ⊤`: for any
`v ∈ dom Φ`,
`2 * lam_L * ((Φ y_next).toReal - (Φ v).toReal) + (1 - σ_L) * ‖y_next - x_k‖ ^ 2 ≤
  ‖x_k - v‖ ^ 2 - ‖x_next - v‖ ^ 2 + 2 * lam_L * δ_k`. -/
theorem lora_one_step_gap_le {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x_k y_next x_next : H} {Γ_k : H → EReal} {δ_k : ℝ}
    (hlam : 0 < lam_L) (hstep : IsLoraStep Φ σ_L lam_L x_k y_next x_next Γ_k ⊤ δ_k)
    {v : H} (hv : Φ v ≠ ⊤) :
    2 * lam_L * ((Φ y_next).toReal - (Φ v).toReal) + (1 - σ_L) * ‖y_next - x_k‖ ^ 2 ≤
      ‖x_k - v‖ ^ 2 - ‖x_next - v‖ ^ 2 + 2 * lam_L * δ_k := by
  have hsub0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) Γ_k x_next := by
    simpa only [loraHatU_top] using hstep.loraHatU_mem_subdifferential
  have hΓv_le := hstep.gamma_le v
  have hrhs_top : Φ v + (((2 * lam_L)⁻¹ * ‖v - x_k‖ ^ 2 : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top hv (EReal.coe_ne_top _)
  have hΓv_top : Γ_k v ≠ ⊤ := ne_top_of_le_ne_top hrhs_top hΓv_le
  have hΓv_real : (Γ_k v).toReal ≤ (Φ v).toReal + (2 * lam_L)⁻¹ * ‖v - x_k‖ ^ 2 := by
    have h1 := EReal.toReal_le_toReal hΓv_le
      (hstep.strongConvex_gamma.isClosedProperConvex.ne_bot v) hrhs_top
    rwa [← EReal.coe_toReal hv (hstep.ne_bot v), ← EReal.coe_add, EReal.toReal_coe] at h1
  have hsc := hstep.strongConvex_gamma.subgradient_ineq hsub0 hΓv_top
  rw [inner_zero_left, add_zero, norm_sub_rev v x_next] at hsc
  rw [norm_sub_rev v x_k] at hΓv_real
  have h2lam_pos : 0 < 2 * lam_L := by positivity
  have h2lam_ne : 2 * lam_L ≠ 0 := h2lam_pos.ne'
  have hsimp1 : 2 * lam_L * (lam_L⁻¹ / 2) = 1 := by field_simp
  have hsimp2 : 2 * lam_L * (2 * lam_L)⁻¹ = 1 := by field_simp
  have hΓ_bound : 2 * lam_L * (Γ_k x_next).toReal + ‖x_next - v‖ ^ 2 ≤
      2 * lam_L * (Φ v).toReal + ‖x_k - v‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (hsc.trans hΓv_real) h2lam_pos.le
    calc 2 * lam_L * (Γ_k x_next).toReal + ‖x_next - v‖ ^ 2
        = 2 * lam_L * ((Γ_k x_next).toReal + lam_L⁻¹ / 2 * ‖x_next - v‖ ^ 2) := by
            linear_combination -‖x_next - v‖ ^ 2 * hsimp1
      _ ≤ 2 * lam_L * ((Φ v).toReal + (2 * lam_L)⁻¹ * ‖x_k - v‖ ^ 2) := hm
      _ = 2 * lam_L * (Φ v).toReal + ‖x_k - v‖ ^ 2 := by
            linear_combination ‖x_k - v‖ ^ 2 * hsimp2
  have hinex := hstep.inexact_le
  rw [loraHatU_top, smul_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hinex
  linarith [hinex, hΓ_bound,
    show 2 * lam_L * ((2 * lam_L)⁻¹ * ‖y_next - x_k‖ ^ 2) = ‖y_next - x_k‖ ^ 2 by
      linear_combination ‖y_next - x_k‖ ^ 2 * hsimp2]

private lemma lora_sum_one_step_gap_le_of_prefix {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x y : ℕ → H} {Γ : ℕ → H → EReal} {δ : ℕ → ℝ} {K k : ℕ}
    (hpref : IsLoraPrefix Φ σ_L lam_L x y Γ (fun _ ↦ ⊤) δ K)
    {v : H} (hv : Φ v ≠ ⊤) (hk : k ≤ K) :
    (∑ j ∈ Finset.range k,
      (2 * lam_L * ((Φ (y (j + 1))).toReal - (Φ v).toReal) +
        (1 - σ_L) * ‖y (j + 1) - x j‖ ^ 2)) + ‖x k - v‖ ^ 2 ≤
      ‖x 0 - v‖ ^ 2 + 2 * lam_L * ∑ j ∈ Finset.range k, δ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    have hstep := lora_one_step_gap_le hpref.lam_pos (hpref.step hk_lt) hv
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih hk_lt.le]

/-- Finite-prefix iterate distance bound for LOrA (`A_k = ⊤` for all `k`): if `xStar` globally
minimizes `Φ`, `k ≤ K`, and `∑ i ∈ Finset.range k, δ i ≤ C_δ`, then
`‖x k - xStar‖ ≤ ‖x 0 - xStar‖ + Real.sqrt (2 * lam_L * C_δ)`. -/
theorem lora_norm_sub_le_of_prefix {Φ : H → EReal} {σ_L lam_L C_δ : ℝ}
    {x y : ℕ → H} {Γ : ℕ → H → EReal} {δ : ℕ → ℝ} {K k : ℕ}
    (hpref : IsLoraPrefix Φ σ_L lam_L x y Γ (fun _ ↦ ⊤) δ K)
    {xStar : H} (hxStar : ∀ z : H, Φ xStar ≤ Φ z)
    (hk : k ≤ K) (hC : ∑ i ∈ Finset.range k, δ i ≤ C_δ) :
    ‖x k - xStar‖ ≤ ‖x 0 - xStar‖ + Real.sqrt (2 * lam_L * C_δ) := by
  have hxStar_top : Φ xStar ≠ ⊤ := ne_top_of_le_ne_top hpref.x0_ne_top (hxStar (x 0))
  have htel := lora_sum_one_step_gap_le_of_prefix hpref hxStar_top hk
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k,
      (2 * lam_L * ((Φ (y (j + 1))).toReal - (Φ xStar).toReal) +
        (1 - σ_L) * ‖y (j + 1) - x j‖ ^ 2) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj_lt : j < K := (Finset.mem_range.1 hj).trans_le hk
    have hgap_nn : 0 ≤ (Φ (y (j + 1))).toReal - (Φ xStar).toReal :=
      sub_nonneg.2 (EReal.toReal_le_toReal (hxStar _)
        (hpref.closedProperConvex.ne_bot xStar) (hpref.step hj_lt).apply_y_ne_top)
    have h1σ : 0 ≤ 1 - σ_L := sub_nonneg.2 hpref.sigma_lt_one.le
    have hlam : 0 < lam_L := hpref.lam_pos
    positivity
  have hδ_sum_nn : 0 ≤ ∑ i ∈ Finset.range k, δ i :=
    Finset.sum_nonneg fun i hi ↦ (hpref.step ((Finset.mem_range.1 hi).trans_le hk)).delta_nonneg
  have hC_nn : 0 ≤ C_δ := hδ_sum_nn.trans hC
  have h2lam_pos : 0 < 2 * lam_L := mul_pos two_pos hpref.lam_pos
  have hsq : ‖x k - xStar‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 + 2 * lam_L * C_δ := by
    linarith [mul_le_mul_of_nonneg_left hC h2lam_pos.le]
  calc ‖x k - xStar‖
      = Real.sqrt (‖x k - xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖x 0 - xStar‖ ^ 2 + 2 * lam_L * C_δ) := Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt (‖x 0 - xStar‖ ^ 2) + Real.sqrt (2 * lam_L * C_δ) :=
        sqrt_add_le (sq_nonneg _) (mul_nonneg h2lam_pos.le hC_nn)
    _ = ‖x 0 - xStar‖ + Real.sqrt (2 * lam_L * C_δ) := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Infinite-trajectory uniform iterate distance bound for LOrA (`A_k = ⊤` for all `k`): if `xStar`
globally minimizes `Φ` and `δ` is summable, then
`‖x k - xStar‖ ≤ ‖x 0 - xStar‖ + Real.sqrt (2 * lam_L * ∑' i, δ i)` for every `k : ℕ`. -/
theorem lora_norm_sub_le {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x y : ℕ → H} {Γ : ℕ → H → EReal} {δ : ℕ → ℝ}
    (htraj : IsLoraTrajectory Φ σ_L lam_L x y Γ (fun _ ↦ ⊤) δ)
    {xStar : H} (hxStar : ∀ z : H, Φ xStar ≤ Φ z)
    (hsum : Summable δ) (k : ℕ) :
    ‖x k - xStar‖ ≤ ‖x 0 - xStar‖ + Real.sqrt (2 * lam_L * ∑' i, δ i) :=
  lora_norm_sub_le_of_prefix (htraj.isLoraPrefix k) hxStar le_rfl
    (hsum.sum_le_tsum (Finset.range k) fun i _ ↦ (htraj.2.2.2.2.2.2 i).delta_nonneg)

private lemma lora_combined_min_le_of_prefix {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x y : ℕ → H} {Γ : ℕ → H → EReal} {δ : ℕ → ℝ} {k : ℕ}
    (hpref : IsLoraPrefix Φ σ_L lam_L x y Γ (fun _ ↦ ⊤) δ k)
    {xStar : H} (hxStar : ∀ z : H, Φ xStar ≤ Φ z) (hk : 1 ≤ k) :
    let mGap := (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
      (fun i ↦ (Φ (y i)).toReal - (Φ xStar).toReal)
    let mNorm := (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk) (fun i ↦ ‖y i - x (i - 1)‖)
    0 ≤ mGap ∧ 0 ≤ mNorm ∧
      2 * lam_L * (k : ℝ) * mGap + (1 - σ_L) * (k : ℝ) * mNorm ^ 2 ≤
        ‖x 0 - xStar‖ ^ 2 + 2 * lam_L * (k : ℝ) * loraAvgDelta δ k := by
  dsimp only
  set mGap := (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
    (fun i ↦ (Φ (y i)).toReal - (Φ xStar).toReal)
  set mNorm := (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk) (fun i ↦ ‖y i - x (i - 1)‖)
  have hxStar_top : Φ xStar ≠ ⊤ := ne_top_of_le_ne_top hpref.x0_ne_top (hxStar (x 0))
  have hmGap_nn : 0 ≤ mGap := by
    refine Finset.le_inf' _ _ fun i hi ↦ ?_
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.1 hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    have hj_lt : j < k := Nat.lt_of_succ_le hik
    exact sub_nonneg.2 (EReal.toReal_le_toReal (hxStar _)
      (hpref.closedProperConvex.ne_bot xStar) (hpref.step hj_lt).apply_y_ne_top)
  have hmNorm_nn : 0 ≤ mNorm := Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _
  have h1σ : 0 ≤ 1 - σ_L := sub_nonneg.2 hpref.sigma_lt_one.le
  have h2lam : 0 ≤ 2 * lam_L := (mul_pos two_pos hpref.lam_pos).le
  have hlow : 2 * lam_L * (k : ℝ) * mGap + (1 - σ_L) * (k : ℝ) * mNorm ^ 2 ≤
      ∑ j ∈ Finset.range k,
        (2 * lam_L * ((Φ (y (j + 1))).toReal - (Φ xStar).toReal) +
          (1 - σ_L) * ‖y (j + 1) - x j‖ ^ 2) := by
    have hconst : ∑ _j ∈ Finset.range k, (2 * lam_L * mGap + (1 - σ_L) * mNorm ^ 2) =
        2 * lam_L * (k : ℝ) * mGap + (1 - σ_L) * (k : ℝ) * mNorm ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [← hconst]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_mem : j + 1 ∈ Finset.Icc 1 k :=
      Finset.mem_Icc.2 ⟨Nat.le_add_left 1 j, Nat.succ_le_of_lt (Finset.mem_range.1 hj)⟩
    have hgap_j : mGap ≤ (Φ (y (j + 1))).toReal - (Φ xStar).toReal :=
      Finset.inf'_le (fun i ↦ (Φ (y i)).toReal - (Φ xStar).toReal) hj_mem
    have hnorm_j : mNorm ≤ ‖y (j + 1) - x j‖ := by
      simpa only [Nat.add_sub_cancel] using
        Finset.inf'_le (fun i ↦ ‖y i - x (i - 1)‖) hj_mem
    have hsq_j : mNorm ^ 2 ≤ ‖y (j + 1) - x j‖ ^ 2 := pow_le_pow_left₀ hmNorm_nn hnorm_j 2
    exact add_le_add (mul_le_mul_of_nonneg_left hgap_j h2lam)
      (mul_le_mul_of_nonneg_left hsq_j h1σ)
  have htel := lora_sum_one_step_gap_le_of_prefix hpref hxStar_top le_rfl
  rw [← mul_loraAvgDelta (δ := δ) hk] at htel
  exact ⟨hmGap_nn, hmNorm_nn, by
    linarith [sq_nonneg ‖x k - xStar‖,
      show 2 * lam_L * ((k : ℝ) * loraAvgDelta δ k) = 2 * lam_L * (k : ℝ) * loraAvgDelta δ k by
        ring]⟩

/-- Finite-prefix minimum proximal-displacement bound for LOrA (`A_k = ⊤` for all `k`, `1 ≤ k`):
`min_{1 ≤ i ≤ k} ‖y_i - x_{i - 1}‖ ≤ ‖x_0 - xStar‖ / (√(1 - σ_L) * √k) +
  √(2 * lam_L * loraAvgDelta δ k / (1 - σ_L))`. -/
theorem lora_min_step_norm_le_of_prefix {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x y : ℕ → H} {Γ : ℕ → H → EReal} {δ : ℕ → ℝ} {k : ℕ}
    (hpref : IsLoraPrefix Φ σ_L lam_L x y Γ (fun _ ↦ ⊤) δ k)
    {xStar : H} (hxStar : ∀ z : H, Φ xStar ≤ Φ z) (hk : 1 ≤ k) :
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk) (fun i ↦ ‖y i - x (i - 1)‖) ≤
      ‖x 0 - xStar‖ / (Real.sqrt (1 - σ_L) * Real.sqrt (k : ℝ)) +
        Real.sqrt (2 * lam_L * loraAvgDelta δ k / (1 - σ_L)) := by
  obtain ⟨hmGap_nn, hmNorm_nn, hcomb⟩ := lora_combined_min_le_of_prefix hpref hxStar hk
  set mNorm := (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk) (fun i ↦ ‖y i - x (i - 1)‖)
  have h1σ_pos : 0 < 1 - σ_L := sub_pos.2 hpref.sigma_lt_one
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h1σ_ne : 1 - σ_L ≠ 0 := h1σ_pos.ne'
  have hlam_pos : 0 < lam_L := hpref.lam_pos
  have hgap_term_nn : 0 ≤ 2 * lam_L * (k : ℝ) *
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
        (fun i ↦ (Φ (y i)).toReal - (Φ xStar).toReal) := by positivity
  have hnorm_mul : mNorm ^ 2 * ((1 - σ_L) * (k : ℝ)) ≤
      ‖x 0 - xStar‖ ^ 2 + 2 * lam_L * (k : ℝ) * loraAvgDelta δ k := by linarith
  have hnorm_sq : mNorm ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 / ((1 - σ_L) * (k : ℝ)) +
        2 * lam_L * loraAvgDelta δ k / (1 - σ_L) :=
    (le_div_iff₀ (mul_pos h1σ_pos hk_pos)).2 hnorm_mul |>.trans_eq (by field_simp)
  have havg_nn : 0 ≤ loraAvgDelta δ k :=
    loraAvgDelta_nonneg fun i hi ↦ (hpref.step hi).delta_nonneg
  have hA_nn : 0 ≤ ‖x 0 - xStar‖ ^ 2 / ((1 - σ_L) * (k : ℝ)) := by positivity
  have hB_nn : 0 ≤ 2 * lam_L * loraAvgDelta δ k / (1 - σ_L) := by positivity
  calc mNorm
      = Real.sqrt (mNorm ^ 2) := (Real.sqrt_sq hmNorm_nn).symm
    _ ≤ Real.sqrt (‖x 0 - xStar‖ ^ 2 / ((1 - σ_L) * (k : ℝ)) +
          2 * lam_L * loraAvgDelta δ k / (1 - σ_L)) := Real.sqrt_le_sqrt hnorm_sq
    _ ≤ Real.sqrt (‖x 0 - xStar‖ ^ 2 / ((1 - σ_L) * (k : ℝ))) +
          Real.sqrt (2 * lam_L * loraAvgDelta δ k / (1 - σ_L)) := sqrt_add_le hA_nn hB_nn
    _ = ‖x 0 - xStar‖ / (Real.sqrt (1 - σ_L) * Real.sqrt (k : ℝ)) +
          Real.sqrt (2 * lam_L * loraAvgDelta δ k / (1 - σ_L)) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul h1σ_pos.le]

/-- Finite-prefix minimum objective-gap bound for LOrA (`A_k = ⊤` for all `k`, `1 ≤ k`):
`min_{1 ≤ i ≤ k} ((Φ y_i).toReal - (Φ xStar).toReal) ≤ ‖x_0 - xStar‖ ^ 2 / (2 * lam_L * k) +
  loraAvgDelta δ k`. -/
theorem lora_min_obj_gap_le_of_prefix {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x y : ℕ → H} {Γ : ℕ → H → EReal} {δ : ℕ → ℝ} {k : ℕ}
    (hpref : IsLoraPrefix Φ σ_L lam_L x y Γ (fun _ ↦ ⊤) δ k)
    {xStar : H} (hxStar : ∀ z : H, Φ xStar ≤ Φ z) (hk : 1 ≤ k) :
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
        (fun i ↦ (Φ (y i)).toReal - (Φ xStar).toReal) ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * lam_L * (k : ℝ)) + loraAvgDelta δ k := by
  obtain ⟨_, _, hcomb⟩ := lora_combined_min_le_of_prefix hpref hxStar hk
  set mGap := (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
    (fun i ↦ (Φ (y i)).toReal - (Φ xStar).toReal)
  have h1σ_pos : 0 < 1 - σ_L := sub_pos.2 hpref.sigma_lt_one
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hlam_pos : 0 < lam_L := hpref.lam_pos
  have h2lamk_pos : 0 < 2 * lam_L * (k : ℝ) := by positivity
  have h2lamk_ne : 2 * lam_L * (k : ℝ) ≠ 0 := h2lamk_pos.ne'
  have hnorm_term_nn : 0 ≤ (1 - σ_L) * (k : ℝ) *
      ((Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk) (fun i ↦ ‖y i - x (i - 1)‖)) ^ 2 := by
    positivity
  have hgap_mul : mGap * (2 * lam_L * (k : ℝ)) ≤
      ‖x 0 - xStar‖ ^ 2 + 2 * lam_L * (k : ℝ) * loraAvgDelta δ k := by linarith
  exact (le_div_iff₀ h2lamk_pos).2 hgap_mul |>.trans_eq (by field_simp)

/-- Infinite-trajectory minimum proximal-displacement bound for LOrA (`A_k = ⊤` for all `k`,
`1 ≤ k`):
`min_{1 ≤ i ≤ k} ‖y_i - x_{i - 1}‖ ≤ ‖x_0 - xStar‖ / (√(1 - σ_L) * √k) +
  √(2 * lam_L * loraAvgDelta δ k / (1 - σ_L))`. -/
theorem lora_min_step_norm_le {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x y : ℕ → H} {Γ : ℕ → H → EReal} {δ : ℕ → ℝ}
    (htraj : IsLoraTrajectory Φ σ_L lam_L x y Γ (fun _ ↦ ⊤) δ)
    {xStar : H} (hxStar : ∀ z : H, Φ xStar ≤ Φ z) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk) (fun i ↦ ‖y i - x (i - 1)‖) ≤
      ‖x 0 - xStar‖ / (Real.sqrt (1 - σ_L) * Real.sqrt (k : ℝ)) +
        Real.sqrt (2 * lam_L * loraAvgDelta δ k / (1 - σ_L)) :=
  lora_min_step_norm_le_of_prefix (htraj.isLoraPrefix k) hxStar hk

/-- Infinite-trajectory minimum objective-gap bound for LOrA (`A_k = ⊤` for all `k`, `1 ≤ k`):
`min_{1 ≤ i ≤ k} ((Φ y_i).toReal - (Φ xStar).toReal) ≤ ‖x_0 - xStar‖ ^ 2 / (2 * lam_L * k) +
  loraAvgDelta δ k`. -/
theorem lora_min_obj_gap_le {Φ : H → EReal} {σ_L lam_L : ℝ}
    {x y : ℕ → H} {Γ : ℕ → H → EReal} {δ : ℕ → ℝ}
    (htraj : IsLoraTrajectory Φ σ_L lam_L x y Γ (fun _ ↦ ⊤) δ)
    {xStar : H} (hxStar : ∀ z : H, Φ xStar ≤ Φ z) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.2 hk)
        (fun i ↦ (Φ (y i)).toReal - (Φ xStar).toReal) ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * lam_L * (k : ℝ)) + loraAvgDelta δ k :=
  lora_min_obj_gap_le_of_prefix (htraj.isLoraPrefix k) hxStar hk

end ComplexityBounds

end Papers.arxiv_2602_17878

end
