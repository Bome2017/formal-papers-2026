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

public import Papers.arxiv_2602_17878.FloraFramework

/-!
# FLOrA Estimating Sequences, Suboptimality Guarantees, and Uniform Distance Bounds

Estimating-sequence analysis, minimum linearization lemma, non-asymptotic suboptimality and
proximal-displacement bounds, and uniform momentum-center distance bounds for the Fast Lower
Oracle Approximation (FLOrA) framework on real inner product spaces, proved under standard Lean
axioms.

## Main declarations

- **Estimating sequence (`Papers.arxiv_2602_17878`)**:
  `floraStepTheta`, `floraStepTheta_def`, `floraStepTheta_apply`, `floraAggTheta`,
  `floraAggTheta_zero`, `floraAggTheta_succ`, `floraAggTheta_zero_apply`,
  `floraAggTheta_succ_apply`, `strongConvexOn_floraStepTheta`,
  `strongConvexOn_floraAggTheta_succ`, `flora_agg_quad_eq_of_prefix`, `flora_agg_quad_eq`,
  `flora_isMin_agg_quad_of_prefix`, `flora_isMin_agg_quad`,
  `flora_eq_x_of_agg_quad_le_of_prefix`, `floraStepTheta_le_toReal_of_step`,
  `floraAggTheta_succ_le_of_prefix`, `floraAggTheta_succ_le`.
- **Linearization and estimating-sequence bounds**:
  `flora_linearization_eq`, `flora_linearization_at_hatX`, `flora_min_linearization_le`,
  `flora_agg_quad_ge_of_prefix`, `flora_agg_quad_ge`, `flora_norm_x_sub_le_of_prefix`,
  `flora_norm_x_sub_le`.
- **Suboptimality and uniform distance bounds**:
  `flora_obj_gap_le_of_prefix`, `flora_obj_gap_le`, `flora_step_norm_le_of_prefix`,
  `flora_step_norm_le`, `flora_min_step_norm_le_of_prefix`, `flora_min_step_norm_le`,
  `floraRadius`, `floraRadius_def`, `flora_norm_y_sub_le_floraRadius_of_prefix`,
  `flora_norm_tildeX_sub_le_floraRadius_of_prefix`, `flora_norm_tx_sub_le_floraRadius_of_prefix`,
  `flora_norm_tildeX_sub_le_floraRadius`, `flora_norm_tx_sub_le_floraRadius`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`):

- Subsection 4.2:
  `flora_obj_gap_le_of_prefix`, `flora_obj_gap_le`, `flora_step_norm_le_of_prefix`,
  `flora_step_norm_le`, `flora_min_step_norm_le_of_prefix`, `flora_min_step_norm_le`.
- Appendix C.2:
  `floraStepTheta`, `floraAggTheta`, `strongConvexOn_floraStepTheta`,
  `strongConvexOn_floraAggTheta_succ`, `flora_agg_quad_eq_of_prefix`,
  `flora_isMin_agg_quad_of_prefix`, `floraStepTheta_le_toReal_of_step`,
  `floraAggTheta_succ_le_of_prefix`, `flora_min_linearization_le`,
  `flora_agg_quad_ge_of_prefix`, `flora_norm_x_sub_le_of_prefix`, `floraRadius`,
  `flora_norm_y_sub_le_floraRadius_of_prefix`, `flora_norm_tildeX_sub_le_floraRadius_of_prefix`,
  `flora_norm_tx_sub_le_floraRadius_of_prefix`, `flora_norm_tildeX_sub_le_floraRadius`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Estimating-sequence functions and properties -/

section EstimatingSequence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hprod : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by linarith

/-- Single-step lower quadratic model `θ_{k + 1}(u)` in the FLOrA estimating sequence. -/
def floraStepTheta (μ_F lam_F : ℝ) (tx_k z_next : H) (Γ_k : H → EReal)
    (A_k : ℝ≥0∞) (u : H) : ℝ :=
  (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖z_next - tx_k‖ ^ 2 +
    ⟪floraU lam_F A_k tx_k z_next, u - z_next⟫ + μ_F / 2 * ‖u - z_next‖ ^ 2

/-- Definitional formula for `floraStepTheta`. -/
theorem floraStepTheta_def (μ_F lam_F : ℝ) (tx_k z_next : H) (Γ_k : H → EReal)
    (A_k : ℝ≥0∞) :
    floraStepTheta μ_F lam_F tx_k z_next Γ_k A_k = fun u ↦
      (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖z_next - tx_k‖ ^ 2 +
        ⟪floraU lam_F A_k tx_k z_next, u - z_next⟫ + μ_F / 2 * ‖u - z_next‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem floraStepTheta_apply (μ_F lam_F : ℝ) (tx_k z_next : H) (Γ_k : H → EReal)
    (A_k : ℝ≥0∞) (u : H) :
    floraStepTheta μ_F lam_F tx_k z_next Γ_k A_k u =
      (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖z_next - tx_k‖ ^ 2 +
        ⟪floraU lam_F A_k tx_k z_next, u - z_next⟫ + μ_F / 2 * ‖u - z_next‖ ^ 2 := by
  rfl

/-- Aggregated estimating-sequence function `Θ_k` in FLOrA (`Θ_0 ≡ 0`,
`Θ_{k + 1}(u) = (B_k * Θ_k(u) + b_k * θ_{k + 1}(u)) / B_{k + 1} + δ0 * α_F ^ k`). -/
def floraAggTheta (μ_F lam_F δ0 α_F : ℝ) (tx z : ℕ → H) (Γ : ℕ → H → EReal)
    (A : ℕ → ℝ≥0∞) : ℕ → H → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun u ↦
    (floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u +
      floraBStep μ_F lam_F k *
        floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) u) /
      floraBCum μ_F lam_F (k + 1) + δ0 * α_F ^ k

/-- Zero-step unfolding of `floraAggTheta`. -/
theorem floraAggTheta_zero (μ_F lam_F δ0 α_F : ℝ) (tx z : ℕ → H) (Γ : ℕ → H → EReal)
    (A : ℕ → ℝ≥0∞) :
    floraAggTheta μ_F lam_F δ0 α_F tx z Γ A 0 = fun _ ↦ 0 := by rfl

/-- Successor-step unfolding of `floraAggTheta`. -/
theorem floraAggTheta_succ (μ_F lam_F δ0 α_F : ℝ) (tx z : ℕ → H) (Γ : ℕ → H → EReal)
    (A : ℕ → ℝ≥0∞) (k : ℕ) :
    floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) = fun u ↦
      (floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u +
        floraBStep μ_F lam_F k *
          floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) u) /
        floraBCum μ_F lam_F (k + 1) + δ0 * α_F ^ k := by rfl

@[simp, grind =]
theorem floraAggTheta_zero_apply (μ_F lam_F δ0 α_F : ℝ) (tx z : ℕ → H) (Γ : ℕ → H → EReal)
    (A : ℕ → ℝ≥0∞) (u : H) :
    floraAggTheta μ_F lam_F δ0 α_F tx z Γ A 0 u = 0 := by rfl

@[simp, grind =]
theorem floraAggTheta_succ_apply (μ_F lam_F δ0 α_F : ℝ) (tx z : ℕ → H) (Γ : ℕ → H → EReal)
    (A : ℕ → ℝ≥0∞) (k : ℕ) (u : H) :
    floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) u =
      (floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u +
        floraBStep μ_F lam_F k *
          floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) u) /
        floraBCum μ_F lam_F (k + 1) + δ0 * α_F ^ k := by rfl

/-- Each step model `floraStepTheta μ_F lam_F tx_k z_next Γ_k A_k` is `μ_F`-strongly convex on
`univ`. -/
theorem strongConvexOn_floraStepTheta (μ_F lam_F : ℝ) (tx_k z_next : H) (Γ_k : H → EReal)
    (A_k : ℝ≥0∞) :
    StrongConvexOn univ μ_F (floraStepTheta μ_F lam_F tx_k z_next Γ_k A_k) := by
  rw [strongConvexOn_iff_convex]
  set u_val := floraU lam_F A_k tx_k z_next
  set c₀ := (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖z_next - tx_k‖ ^ 2 -
    ⟪u_val, z_next⟫ + μ_F / 2 * ‖z_next‖ ^ 2
  have heq :
      (fun x : H ↦ floraStepTheta μ_F lam_F tx_k z_next Γ_k A_k x - μ_F / 2 * ‖x‖ ^ 2) =
        fun x ↦ c₀ + (⟪u_val, x⟫ - μ_F * ⟪x, z_next⟫) := by
    ext x
    rw [floraStepTheta_apply, inner_sub_right, norm_sub_sq_real x z_next]
    dsimp only [u_val, c₀]; ring
  rw [heq]
  refine (ConvexOn.add_const ?_ c₀).congr fun x _ ↦ add_comm _ _
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left]
  linarith

/-- Each aggregated model `floraAggTheta ... (k + 1)` is `μ_F`-strongly convex on `univ` when
`0 ≤ μ_F` and `0 < lam_F`. -/
theorem strongConvexOn_floraAggTheta_succ {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F)
    (δ0 α_F : ℝ) (tx z : ℕ → H) (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) (k : ℕ) :
    StrongConvexOn univ μ_F (floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1)) := by
  induction k with
  | zero =>
    rw [strongConvexOn_iff_convex]
    have hB1 : floraBCum μ_F lam_F 1 = floraBStep μ_F lam_F 0 := by
      rw [floraBCum_succ, floraBCum_zero, zero_add]
    have hb0 : floraBStep μ_F lam_F 0 ≠ 0 := (floraBStep_pos hμ hlam 0).ne'
    have heq :
        (fun u ↦ floraAggTheta μ_F lam_F δ0 α_F tx z Γ A 1 u - μ_F / 2 * ‖u‖ ^ 2) =
          fun u ↦ (floraStepTheta μ_F lam_F (tx 0) (z 1) (Γ 0) (A 0) u -
            μ_F / 2 * ‖u‖ ^ 2) + δ0 * α_F ^ 0 := by
      ext u
      rw [floraAggTheta_succ_apply, floraAggTheta_zero_apply, floraBCum_zero, zero_mul, zero_add,
        hB1, mul_div_cancel_left₀ _ hb0]; ring
    exact heq ▸ (strongConvexOn_iff_convex.1
      (strongConvexOn_floraStepTheta μ_F lam_F (tx 0) (z 1) (Γ 0) (A 0))).add_const _
  | succ k ih =>
    rw [strongConvexOn_iff_convex]
    have h1 := strongConvexOn_iff_convex.1 ih
    have h2 := strongConvexOn_iff_convex.1
      (strongConvexOn_floraStepTheta μ_F lam_F (tx (k + 1)) (z (k + 2)) (Γ (k + 1)) (A (k + 1)))
    have hBk : 0 ≤ floraBCum μ_F lam_F (k + 1) := floraBCum_nonneg hμ hlam (k + 1)
    have hbk : 0 ≤ floraBStep μ_F lam_F (k + 1) := (floraBStep_pos hμ hlam (k + 1)).le
    have hBk1 : 0 < floraBCum μ_F lam_F (k + 2) := floraBCum_succ_pos hμ hlam (k + 1)
    have hBk1_ne : floraBCum μ_F lam_F (k + 2) ≠ 0 := hBk1.ne'
    have hsum : floraBCum μ_F lam_F (k + 1) + floraBStep μ_F lam_F (k + 1) =
        floraBCum μ_F lam_F (k + 2) := (floraBCum_succ μ_F lam_F (k + 1)).symm
    have hcomb :
        (fun u ↦ floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 2) u - μ_F / 2 * ‖u‖ ^ 2) =
          fun u ↦
            (floraBCum μ_F lam_F (k + 1) / floraBCum μ_F lam_F (k + 2)) *
              (floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) u - μ_F / 2 * ‖u‖ ^ 2) +
            (floraBStep μ_F lam_F (k + 1) / floraBCum μ_F lam_F (k + 2)) *
              (floraStepTheta μ_F lam_F (tx (k + 1)) (z (k + 2)) (Γ (k + 1)) (A (k + 1)) u -
                μ_F / 2 * ‖u‖ ^ 2) + δ0 * α_F ^ (k + 1) := by
      ext u; rw [floraAggTheta_succ_apply]; field_simp; rw [← hsum]; ring
    exact hcomb ▸ ((h1.smul (div_nonneg hBk hBk1.le)).add
      (h2.smul (div_nonneg hbk hBk1.le))).add_const (δ0 * α_F ^ (k + 1))

/-- Exact quadratic expansion of `B_k * Θ_k(u) + ‖u - x 0‖ ^ 2 / 2` around `x k` along a finite
`K`-step FLOrA prefix (`k ≤ K`). -/
theorem flora_agg_quad_eq_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hk : k ≤ K) (u : H) :
    floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u + ‖u - x 0‖ ^ 2 / 2 =
      floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k (x k) +
        ‖x k - x 0‖ ^ 2 / 2 + floraTau μ_F lam_F k / 2 * ‖u - x k‖ ^ 2 := by
  induction k generalizing u with
  | zero => simp [floraBCum_zero, floraAggTheta_zero_apply, floraTau_zero]; ring
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    have hstep := hpref.step hk_lt
    have hμ := hpref.mu_nonneg
    have hlam := hpref.lam_pos
    have hBk1 : floraBCum μ_F lam_F (k + 1) ≠ 0 := (floraBCum_succ_pos hμ hlam k).ne'
    have hτ1_ne : floraTau μ_F lam_F (k + 1) ≠ 0 := (floraTau_pos hμ hlam (k + 1)).ne'
    set B_k := floraBCum μ_F lam_F k
    set b_k := floraBStep μ_F lam_F k
    set B_next := floraBCum μ_F lam_F (k + 1)
    set τ_k := floraTau μ_F lam_F k
    set τ_next := floraTau μ_F lam_F (k + 1)
    set u_next := floraU lam_F (A k) (tx k) (z (k + 1))
    set C₀ := (Γ k (z (k + 1))).toReal - (2 * lam_F)⁻¹ * ‖z (k + 1) - tx k‖ ^ 2
    have hsplit (v : H) :
        B_next * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) v + ‖v - x 0‖ ^ 2 / 2 =
          (B_k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k (x k) + ‖x k - x 0‖ ^ 2 / 2 +
            B_next * (δ0 * α_F ^ k) + b_k * C₀) +
          (τ_k / 2 * ‖v - x k‖ ^ 2 + b_k * ⟪u_next, v - z (k + 1)⟫ +
            (b_k * μ_F) / 2 * ‖v - z (k + 1)‖ ^ 2) := by
      have hih := ih hk_lt.le v
      rw [floraAggTheta_succ_apply, mul_add, mul_div_cancel₀ _ hBk1, floraStepTheta_apply]
      dsimp only [B_k, b_k, B_next, τ_k, u_next, C₀] at hih ⊢; linarith
    have hstat : τ_k • (x (k + 1) - x k) + b_k • u_next + (b_k * μ_F) • (x (k + 1) - z (k + 1)) =
        0 := by
      have hnext := congrArg (τ_next • ·) hstep.nextX_eq
      rw [floraNextX_def, smul_inv_smul₀ hτ1_ne] at hnext
      calc τ_k • (x (k + 1) - x k) + b_k • u_next + (b_k * μ_F) • (x (k + 1) - z (k + 1))
          = (τ_k + b_k * μ_F) • x (k + 1) -
              (τ_k • x k + (b_k * μ_F) • z (k + 1) - b_k • u_next) := by module
        _ = 0 := by rw [← floraTau_succ μ_F lam_F k, ← hnext, sub_self]
    have hnorm_id (p : H) :
        ‖u - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2 =
          ‖u - x (k + 1)‖ ^ 2 + 2 * ⟪x (k + 1) - p, u - x (k + 1)⟫ := by
      rw [show u - p = (x (k + 1) - p) + (u - x (k + 1)) by abel, norm_add_sq_real]; ring
    have hinner_diff :
        ⟪u_next, u - z (k + 1)⟫ - ⟪u_next, x (k + 1) - z (k + 1)⟫ =
          ⟪u_next, u - x (k + 1)⟫ := by
      rw [← inner_sub_right,
        show (u - z (k + 1)) - (x (k + 1) - z (k + 1)) = u - x (k + 1) by abel]
    have hlin_zero :
        τ_k * ⟪x (k + 1) - x k, u - x (k + 1)⟫ + b_k * ⟪u_next, u - x (k + 1)⟫ +
          (b_k * μ_F) * ⟪x (k + 1) - z (k + 1), u - x (k + 1)⟫ = 0 := by
      simpa only [inner_zero_left, inner_add_left, real_inner_smul_left] using
        congrArg (fun v : H ↦ ⟪v, u - x (k + 1)⟫) hstat
    have hdiff :
        (τ_k / 2 * ‖u - x k‖ ^ 2 + b_k * ⟪u_next, u - z (k + 1)⟫ +
          (b_k * μ_F) / 2 * ‖u - z (k + 1)‖ ^ 2) -
        (τ_k / 2 * ‖x (k + 1) - x k‖ ^ 2 + b_k * ⟪u_next, x (k + 1) - z (k + 1)⟫ +
          (b_k * μ_F) / 2 * ‖x (k + 1) - z (k + 1)‖ ^ 2) =
        τ_next / 2 * ‖u - x (k + 1)‖ ^ 2 := by
      calc _ = τ_k / 2 * (‖u - x k‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2) +
              b_k * (⟪u_next, u - z (k + 1)⟫ - ⟪u_next, x (k + 1) - z (k + 1)⟫) +
              (b_k * μ_F) / 2 * (‖u - z (k + 1)‖ ^ 2 - ‖x (k + 1) - z (k + 1)‖ ^ 2) := by ring
        _ = (τ_k + b_k * μ_F) / 2 * ‖u - x (k + 1)‖ ^ 2 +
              (τ_k * ⟪x (k + 1) - x k, u - x (k + 1)⟫ + b_k * ⟪u_next, u - x (k + 1)⟫ +
                (b_k * μ_F) * ⟪x (k + 1) - z (k + 1), u - x (k + 1)⟫) := by
              rw [hnorm_id (x k), hnorm_id (z (k + 1)), hinner_diff]; ring
        _ = τ_next / 2 * ‖u - x (k + 1)‖ ^ 2 := by
              rw [hlin_zero, add_zero, ← floraTau_succ μ_F lam_F k]
    linarith [hsplit u, hsplit (x (k + 1)), hdiff]

/-- Exact quadratic expansion of `B_k * Θ_k(u) + ‖u - x 0‖ ^ 2 / 2` around `x k` along an infinite
FLOrA trajectory. -/
theorem flora_agg_quad_eq {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (k : ℕ) (u : H) :
    floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u + ‖u - x 0‖ ^ 2 / 2 =
      floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k (x k) +
        ‖x k - x 0‖ ^ 2 / 2 + floraTau μ_F lam_F k / 2 * ‖u - x k‖ ^ 2 :=
  flora_agg_quad_eq_of_prefix (htraj.isFloraPrefix k) le_rfl u

/-- Global optimality of `x k` for `u ↦ B_k * Θ_k(u) + ‖u - x 0‖ ^ 2 / 2` along a finite
`K`-step FLOrA prefix (`k ≤ K`). -/
theorem flora_isMin_agg_quad_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hk : k ≤ K) (u : H) :
    floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k (x k) +
        ‖x k - x 0‖ ^ 2 / 2 ≤
      floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u +
        ‖u - x 0‖ ^ 2 / 2 := by
  have hτ : 0 ≤ floraTau μ_F lam_F k := (floraTau_pos hpref.mu_nonneg hpref.lam_pos k).le
  have hrem : 0 ≤ floraTau μ_F lam_F k / 2 * ‖u - x k‖ ^ 2 := by positivity
  linarith [flora_agg_quad_eq_of_prefix hpref hk u]

/-- Global optimality of `x k` for `u ↦ B_k * Θ_k(u) + ‖u - x 0‖ ^ 2 / 2` along an infinite
FLOrA trajectory. -/
theorem flora_isMin_agg_quad {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (k : ℕ) (u : H) :
    floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k (x k) +
        ‖x k - x 0‖ ^ 2 / 2 ≤
      floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u + ‖u - x 0‖ ^ 2 / 2 :=
  flora_isMin_agg_quad_of_prefix (htraj.isFloraPrefix k) le_rfl u

/-- Uniqueness of the minimizer `x k` of `u ↦ B_k * Θ_k(u) + ‖u - x 0‖ ^ 2 / 2` along a finite
`K`-step FLOrA prefix (`k ≤ K`). -/
theorem flora_eq_x_of_agg_quad_le_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hk : k ≤ K) {u : H}
    (hle :
      floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u + ‖u - x 0‖ ^ 2 / 2 ≤
        floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k (x k) +
          ‖x k - x 0‖ ^ 2 / 2) :
    u = x k := by
  have hτ : 1 ≤ floraTau μ_F lam_F k := floraTau_ge_one hpref.mu_nonneg hpref.lam_pos k
  have hquad := flora_agg_quad_eq_of_prefix hpref hk u
  have hnorm_le : ‖u - x k‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u - x k‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm_le (sq_nonneg _))))

/-- Single-step lower-model property `θ_{k + 1}(u) ≤ (Φ u).toReal` for `u ∈ dom Φ` along an
`IsFloraStep`. -/
theorem floraStepTheta_le_toReal_of_step {Φ : H → EReal} {μ_F σ_F lam_F : ℝ} {k : ℕ}
    {x_k y_k tx_k ty_next z_next y_next x_next : H} {Γ_k : H → EReal} {A_k : ℝ≥0∞} {δ_k : ℝ}
    (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F)
    (hstep : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k)
    {u : H} (hu : Φ u ≠ ⊤) :
    floraStepTheta μ_F lam_F tx_k z_next Γ_k A_k u ≤ (Φ u).toReal := by
  let Ψ : H → EReal := fun v ↦ Γ_k v - (((2 * lam_F)⁻¹ * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)
  have hΨ_eq : Ψ = fun v ↦ Γ_k v - ((lam_F⁻¹ / 2 * ‖v - tx_k‖ ^ 2 : ℝ) : EReal) := by
    ext v; dsimp only [Ψ]; congr 3; ring
  have hΨ_sc : IsClosedProperStrongConvex μ_F Ψ :=
    hΨ_eq ▸ IsClosedProperStrongConvex.sub_quad hμ tx_k hstep.strongConvex_gamma
  have hrhs_top : Φ u + (((2 * lam_F)⁻¹ * ‖u - tx_k‖ ^ 2 : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top hu (EReal.coe_ne_top _)
  have hΓu_top : Γ_k u ≠ ⊤ := ne_top_of_le_ne_top hrhs_top (hstep.gamma_le u)
  have hΓu_bot : Γ_k u ≠ ⊥ := hstep.strongConvex_gamma.isClosedProperConvex.ne_bot u
  have hΨu_top : Ψ u ≠ ⊤ := by
    dsimp only [Ψ]
    rw [← EReal.coe_toReal hΓu_top hΓu_bot, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hΨu_real : (Ψ u).toReal = (Γ_k u).toReal - (2 * lam_F)⁻¹ * ‖u - tx_k‖ ^ 2 := by
    conv_lhs =>
      dsimp only [Ψ]
      rw [← EReal.coe_toReal hΓu_top hΓu_bot, ← EReal.coe_sub, EReal.toReal_coe]
  have hΨz_real : (Ψ z_next).toReal =
      (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖z_next - tx_k‖ ^ 2 := by
    conv_lhs =>
      dsimp only [Ψ]
      rw [← EReal.coe_toReal hstep.apply_z_ne_top
          (hstep.strongConvex_gamma.isClosedProperConvex.ne_bot z_next),
        ← EReal.coe_sub, EReal.toReal_coe]
  have hΓ_le_Φ : (Γ_k u).toReal ≤ (Φ u).toReal + (2 * lam_F)⁻¹ * ‖u - tx_k‖ ^ 2 := by
    have hle := EReal.toReal_le_toReal (hstep.gamma_le u) hΓu_bot hrhs_top
    rwa [← EReal.coe_toReal hu (hstep.ne_bot u), ← EReal.coe_add, EReal.toReal_coe] at hle
  have hsub := hΨ_sc.subgradient_ineq (hstep.floraU_mem_subdifferential hμ hlam) hΨu_top
  rw [hΨz_real, hΨu_real] at hsub
  rw [floraStepTheta_apply]; linarith

/-- Aggregated upper bound `Θ_{k + 1}(u) ≤ (Φ u).toReal + Δ_k` for `u ∈ dom Φ` and `k < K`
along a finite `K`-step FLOrA prefix. -/
theorem floraAggTheta_succ_le_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hk : k < K)
    {u : H} (hu : Φ u ≠ ⊤) :
    floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) u ≤
      (Φ u).toReal + floraDelta μ_F lam_F δ0 α_F k := by
  have hμ := hpref.mu_nonneg
  have hlam := hpref.lam_pos
  induction k with
  | zero =>
    have hB1 : floraBCum μ_F lam_F 1 = floraBStep μ_F lam_F 0 := by
      rw [floraBCum_succ, floraBCum_zero, zero_add]
    have hb0 : floraBStep μ_F lam_F 0 ≠ 0 := (floraBStep_pos hμ hlam 0).ne'
    have hθ := floraStepTheta_le_toReal_of_step hμ hlam (hpref.step hk) hu
    rw [floraAggTheta_succ_apply, floraAggTheta_zero_apply, floraBCum_zero, zero_mul, zero_add,
      hB1, mul_div_cancel_left₀ _ hb0, pow_zero, mul_one, floraDelta_zero]
    linarith
  | succ k ih =>
    have hih := ih (Nat.lt_of_succ_lt hk)
    have hθ := floraStepTheta_le_toReal_of_step hμ hlam (hpref.step hk) hu
    have hBk1 : 0 ≤ floraBCum μ_F lam_F (k + 1) := floraBCum_nonneg hμ hlam (k + 1)
    have hbk1 : 0 ≤ floraBStep μ_F lam_F (k + 1) := (floraBStep_pos hμ hlam (k + 1)).le
    have hBk2 : 0 < floraBCum μ_F lam_F (k + 2) := floraBCum_succ_pos hμ hlam (k + 1)
    have hnum :=
      add_le_add (mul_le_mul_of_nonneg_left hih hBk1) (mul_le_mul_of_nonneg_left hθ hbk1)
    have hdiv := div_le_div_of_nonneg_right hnum hBk2.le
    have hsum : floraBCum μ_F lam_F (k + 1) + floraBStep μ_F lam_F (k + 1) =
        floraBCum μ_F lam_F (k + 2) := (floraBCum_succ μ_F lam_F (k + 1)).symm
    have hBk2_ne : floraBCum μ_F lam_F (k + 2) ≠ 0 := hBk2.ne'
    have hratio : (floraBCum μ_F lam_F (k + 1) + floraBStep μ_F lam_F (k + 1)) /
        floraBCum μ_F lam_F (k + 2) = 1 := by rw [hsum, div_self hBk2_ne]
    rw [floraAggTheta_succ_apply, floraDelta_succ]
    linear_combination hdiv + (Φ u).toReal * hratio

/-- Aggregated upper bound `Θ_{k + 1}(u) ≤ (Φ u).toReal + Δ_k` along an infinite FLOrA
trajectory. -/
theorem floraAggTheta_succ_le {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (k : ℕ)
    {u : H} (hu : Φ u ≠ ⊤) :
    floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) u ≤
      (Φ u).toReal + floraDelta μ_F lam_F δ0 α_F k :=
  floraAggTheta_succ_le_of_prefix (htraj.isFloraPrefix (k + 1)) (Nat.lt_succ_self k) hu

end EstimatingSequence

/-! ### 2. Minimum linearization lemma -/

section MinLinearization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact completion-of-squares identity for the quadratic linearization around `z_next` and
`tx_k`, centered at `hatX = z_next - lam_F • floraHatU A_k tx_k z_next`. -/
theorem flora_linearization_eq {lam_F : ℝ} (hlam : lam_F ≠ 0) (tx_k z_next : H)
    (Γ_k : H → EReal) (A_k : ℝ≥0∞) (δ_k : ℝ) (u : H) :
    (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖z_next - tx_k‖ ^ 2 +
        ⟪floraU lam_F A_k tx_k z_next, u - z_next⟫ + (2 * lam_F)⁻¹ * ‖u - tx_k‖ ^ 2 + δ_k =
      (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖lam_F • floraHatU A_k tx_k z_next‖ ^ 2 + δ_k +
        (2 * lam_F)⁻¹ * ‖u - (z_next - lam_F • floraHatU A_k tx_k z_next)‖ ^ 2 := by
  set a := lam_F • floraHatU A_k tx_k z_next
  set b := tx_k - z_next
  set hatX := z_next - a
  have hu_eq : floraU lam_F A_k tx_k z_next = lam_F⁻¹ • (a + b) := by
    rw [floraU_def, smul_add, inv_smul_smul₀ hlam]
  have hnorm_zx : ‖z_next - tx_k‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [show z_next - tx_k = -b by dsimp only [b]; abel, norm_neg]
  have huz : u - z_next = (u - hatX) - a := by dsimp only [hatX]; abel
  have hutx : u - tx_k = (u - hatX) - (a + b) := by dsimp only [hatX, b]; abel
  have hinner1 : ⟪floraU lam_F A_k tx_k z_next, u - z_next⟫ =
      (2 * lam_F)⁻¹ * (2 * ⟪a + b, u - hatX⟫ - 2 * (‖a‖ ^ 2 + ⟪a, b⟫)) := by
    rw [hu_eq, huz, real_inner_smul_left, inner_sub_right]
    simp only [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm b a]
    have hcoeff : lam_F⁻¹ = (2 * lam_F)⁻¹ * 2 := by field_simp
    rw [hcoeff]; ring
  have hnorm_utx : ‖u - tx_k‖ ^ 2 =
      ‖u - hatX‖ ^ 2 - 2 * ⟪a + b, u - hatX⟫ + (‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2) := by
    rw [hutx, norm_sub_sq_real, norm_add_sq_real, real_inner_comm (u - hatX) (a + b)]
  rw [hnorm_zx, hinner1, hnorm_utx]
  dsimp only [a, hatX]; ring

/-- Value of the quadratic linearization at its minimizer
`hatX = z_next - lam_F • floraHatU A_k tx_k z_next`. -/
theorem flora_linearization_at_hatX {lam_F : ℝ} (hlam : lam_F ≠ 0) (tx_k z_next : H)
    (Γ_k : H → EReal) (A_k : ℝ≥0∞) (δ_k : ℝ) :
    let hatX := z_next - lam_F • floraHatU A_k tx_k z_next
    (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖z_next - tx_k‖ ^ 2 +
        ⟪floraU lam_F A_k tx_k z_next, hatX - z_next⟫ + (2 * lam_F)⁻¹ * ‖hatX - tx_k‖ ^ 2 + δ_k =
      (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖lam_F • floraHatU A_k tx_k z_next‖ ^ 2 + δ_k := by
  dsimp only
  rw [flora_linearization_eq hlam tx_k z_next Γ_k A_k δ_k, sub_self, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero]

/-- Minimum linearization inequality. -/
theorem flora_min_linearization_le {Φ : H → EReal} {μ_F σ_F lam_F : ℝ} {k : ℕ}
    {x_k y_k tx_k ty_next z_next y_next x_next : H} {Γ_k : H → EReal} {A_k : ℝ≥0∞} {δ_k : ℝ}
    (hlam : 0 < lam_F)
    (hstep : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k)
    (u : H) :
    (Φ ty_next).toReal + (1 - σ_F) / (2 * lam_F) * ‖ty_next - tx_k‖ ^ 2 ≤
      (Γ_k z_next).toReal - (2 * lam_F)⁻¹ * ‖z_next - tx_k‖ ^ 2 +
        ⟪floraU lam_F A_k tx_k z_next, u - z_next⟫ + (2 * lam_F)⁻¹ * ‖u - tx_k‖ ^ 2 + δ_k := by
  have h2lam : 0 < 2 * lam_F := by positivity
  have hinex := mul_le_mul_of_nonneg_right hstep.inexact_le (inv_nonneg.2 h2lam.le)
  have h2lam_ne : 2 * lam_F ≠ 0 := h2lam.ne'
  have h1 :
      (‖lam_F • floraHatU A_k tx_k z_next‖ ^ 2 +
          2 * lam_F * ((Φ ty_next).toReal + (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 -
            (Γ_k z_next).toReal)) * (2 * lam_F)⁻¹ =
        (2 * lam_F)⁻¹ * ‖lam_F • floraHatU A_k tx_k z_next‖ ^ 2 +
          (Φ ty_next).toReal + (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 - (Γ_k z_next).toReal := by
    field_simp; ring
  have h2 :
      (σ_F * ‖ty_next - tx_k‖ ^ 2 + 2 * lam_F * δ_k) * (2 * lam_F)⁻¹ =
        σ_F * (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 + δ_k := by field_simp
  rw [h1, h2] at hinex
  have hquad_nn : 0 ≤
      (2 * lam_F)⁻¹ * ‖u - (z_next - lam_F • floraHatU A_k tx_k z_next)‖ ^ 2 := by positivity
  rw [flora_linearization_eq hlam.ne']
  have hsub : (1 - σ_F) / (2 * lam_F) * ‖ty_next - tx_k‖ ^ 2 =
      (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 - σ_F * (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 := by
    ring
  linarith

end MinLinearization

/-! ### 3. Estimating-sequence lower bound and iterate distance -/

section ThetaLowerBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Estimating-sequence lower bound (`\label{lem:Theta_ub}`(a)) along a
finite `K`-step FLOrA prefix (`k ≤ K`). -/
theorem flora_agg_quad_ge_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hk : k ≤ K) (u : H) :
    floraBCum μ_F lam_F k * (Φ (y k)).toReal +
        ∑ i ∈ Finset.range k,
          floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (i + 1) - tx i‖ ^ 2 ≤
      floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u +
        ‖u - x 0‖ ^ 2 / 2 := by
  induction k generalizing u with
  | zero =>
      simp only [floraBCum_zero, zero_mul, floraAggTheta_zero_apply, Finset.range_zero,
        Finset.sum_empty, add_zero, zero_add]
      positivity
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    have hstep := hpref.step hk_lt
    have hμ := hpref.mu_nonneg
    have hlam := hpref.lam_pos
    set B_k := floraBCum μ_F lam_F k
    set b_k := floraBStep μ_F lam_F k
    set B_next := floraBCum μ_F lam_F (k + 1)
    set τ_k := floraTau μ_F lam_F k
    set β_k := ∑ i ∈ Finset.range k,
      floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (i + 1) - tx i‖ ^ 2
    have hBk_nn : 0 ≤ B_k := floraBCum_nonneg hμ hlam k
    have hbk_pos : 0 < b_k := floraBStep_pos hμ hlam k
    have hBnext_pos : 0 < B_next := floraBCum_succ_pos hμ hlam k
    have hBnext_ne : B_next ≠ 0 := hBnext_pos.ne'
    have hih := ih hk_lt.le (x k)
    have hquad_k := flora_agg_quad_eq_of_prefix hpref hk_lt.le u
    have hθ_yk : floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) (y k) ≤
        (Φ (y k)).toReal :=
      floraStepTheta_le_toReal_of_step hμ hlam hstep (hpref.apply_y_ne_top hk_lt.le)
    have hagg_split :
        B_next * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) u + ‖u - x 0‖ ^ 2 / 2 =
          (B_k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u + ‖u - x 0‖ ^ 2 / 2) +
            b_k * floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) u +
            B_next * (δ0 * α_F ^ k) := by
      rw [floraAggTheta_succ_apply, mul_add, mul_div_cancel₀ _ hBnext_ne]
      dsimp only [B_k, b_k, B_next]; ring
    let tu : H := (b_k / B_next) • u + (B_k / B_next) • y k
    have hsum_ratio : B_k / B_next + b_k / B_next = 1 := by
      have hB : B_k + b_k = B_next := (floraBCum_succ μ_F lam_F k).symm
      field_simp; exact hB
    have hθ_conv := strongConvexOn_zero.1
      ((strongConvexOn_floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k)).mono hμ)
    have hconv_tu :
        B_next * floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) tu ≤
          b_k * floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) u +
            B_k * floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) (y k) := by
      have hc :
          floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) tu ≤
            (b_k / B_next) * floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) u +
              (B_k / B_next) * floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) (y k) := by
        simpa only [smul_eq_mul] using
          hθ_conv.2 (mem_univ u) (mem_univ (y k)) (div_nonneg hbk_pos.le hBnext_pos.le)
            (div_nonneg hBk_nn hBnext_pos.le) (by linarith)
      have hm := mul_le_mul_of_nonneg_left hc hBnext_pos.le
      calc B_next * floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) tu
          ≤ B_next * ((b_k / B_next) * _ + (B_k / B_next) * _) := hm
        _ = _ := by field_simp
    have hdiff_tu : tx k - tu = (b_k / B_next) • (x k - u) := by
      rw [hstep.tildeX_eq, floraTildeX_def]; dsimp only [tu, B_k, b_k, B_next]; module
    have hnorm_tu : ‖tu - tx k‖ ^ 2 = (b_k / B_next) ^ 2 * ‖u - x k‖ ^ 2 := by
      rw [norm_sub_rev, hdiff_tu, norm_smul,
        Real.norm_of_nonneg (div_nonneg hbk_pos.le hBnext_pos.le), mul_pow, norm_sub_rev]
    have hquad_coeff : B_next * (2 * lam_F)⁻¹ * ‖tu - tx k‖ ^ 2 = τ_k / 2 * ‖u - x k‖ ^ 2 := by
      rw [hnorm_tu]
      have hsq : b_k ^ 2 = τ_k * lam_F * B_next := floraBStep_sq hμ hlam k
      have hlam_ne : lam_F ≠ 0 := hlam.ne'
      calc B_next * (2 * lam_F)⁻¹ * ((b_k / B_next) ^ 2 * ‖u - x k‖ ^ 2)
          = (b_k ^ 2 / (2 * lam_F * B_next)) * ‖u - x k‖ ^ 2 := by field_simp
        _ = ((τ_k * lam_F * B_next) / (2 * lam_F * B_next)) * ‖u - x k‖ ^ 2 := by rw [hsq]
        _ = τ_k / 2 * ‖u - x k‖ ^ 2 := by field_simp
    have hμ_quad : 0 ≤ μ_F / 2 * ‖tu - z (k + 1)‖ ^ 2 := by positivity
    have hlin_tu :
        (Φ (ty (k + 1))).toReal + (1 - σ_F) / (2 * lam_F) * ‖ty (k + 1) - tx k‖ ^ 2 ≤
          floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) tu -
            μ_F / 2 * ‖tu - z (k + 1)‖ ^ 2 + (2 * lam_F)⁻¹ * ‖tu - tx k‖ ^ 2 + δ0 * α_F ^ k := by
      have hml := flora_min_linearization_le hlam hstep tu
      rw [floraStepTheta_apply]; linarith
    have hy_le : (Φ (y (k + 1))).toReal ≤ (Φ (ty (k + 1))).toReal :=
      EReal.toReal_le_toReal hstep.apply_y_le_ty (hstep.ne_bot _) hstep.apply_ty_ne_top
    have hstep_comb :
        B_next * (Φ (y (k + 1))).toReal +
            B_next * (1 - σ_F) / (2 * lam_F) * ‖ty (k + 1) - tx k‖ ^ 2 ≤
          B_next * floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) tu +
            B_next * (2 * lam_F)⁻¹ * ‖tu - tx k‖ ^ 2 + B_next * (δ0 * α_F ^ k) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith :
        (Φ (y (k + 1))).toReal + (1 - σ_F) / (2 * lam_F) * ‖ty (k + 1) - tx k‖ ^ 2 ≤
          floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) tu +
            (2 * lam_F)⁻¹ * ‖tu - tx k‖ ^ 2 + δ0 * α_F ^ k) hBnext_pos.le
      calc B_next * (Φ (y (k + 1))).toReal +
              B_next * (1 - σ_F) / (2 * lam_F) * ‖ty (k + 1) - tx k‖ ^ 2
          = B_next * ((Φ (y (k + 1))).toReal +
              (1 - σ_F) / (2 * lam_F) * ‖ty (k + 1) - tx k‖ ^ 2) := by ring
        _ ≤ B_next * (floraStepTheta μ_F lam_F (tx k) (z (k + 1)) (Γ k) (A k) tu +
              (2 * lam_F)⁻¹ * ‖tu - tx k‖ ^ 2 + δ0 * α_F ^ k) := hm
        _ = _ := by ring
    rw [Finset.sum_range_succ]
    change B_next * (Φ (y (k + 1))).toReal +
        (β_k + B_next * (1 - σ_F) / (2 * lam_F) * ‖ty (k + 1) - tx k‖ ^ 2) ≤
      B_next * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) u + ‖u - x 0‖ ^ 2 / 2
    dsimp only [B_k, β_k, τ_k] at hih hquad_k ⊢
    linarith [mul_le_mul_of_nonneg_left hθ_yk hBk_nn]

/-- Estimating-sequence lower bound (`\label{lem:Theta_ub}`(a)) along an infinite FLOrA
trajectory. -/
theorem flora_agg_quad_ge {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (k : ℕ) (u : H) :
    floraBCum μ_F lam_F k * (Φ (y k)).toReal +
        ∑ i ∈ Finset.range k,
          floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (i + 1) - tx i‖ ^ 2 ≤
      floraBCum μ_F lam_F k * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k u +
        ‖u - x 0‖ ^ 2 / 2 :=
  flora_agg_quad_ge_of_prefix (htraj.isFloraPrefix k) le_rfl u

private lemma flora_sum_terms_nonneg {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range k,
      floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (i + 1) - tx i‖ ^ 2 := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hB : 0 ≤ floraBCum μ_F lam_F (i + 1) :=
    floraBCum_nonneg hpref.mu_nonneg hpref.lam_pos (i + 1)
  have h1σ : 0 ≤ 1 - σ_F := sub_nonneg.2 hpref.sigma_le_one
  have hlam : 0 < lam_F := hpref.lam_pos
  positivity

private lemma mul_floraAggTheta_sub_toReal_le_of_prefix {Φ : H → EReal}
    {μ_F σ_F lam_F δ0 α_F : ℝ} {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    {K k : ℕ} (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (hk : k ≤ K) :
    floraBCum μ_F lam_F k * (floraAggTheta μ_F lam_F δ0 α_F tx z Γ A k xStar - (Φ (y k)).toReal) ≤
      δ0 * floraConstC μ_F lam_F α_F := by
  have hμ := hpref.mu_nonneg
  have hlam := hpref.lam_pos
  have hδ0 := hpref.delta0_nonneg
  have hα := hpref.alpha_nonneg
  have hC_nn : 0 ≤ floraConstC μ_F lam_F α_F := floraConstC_nonneg hμ hlam hα
  rcases k with _ | m
  · rw [floraBCum_zero, zero_mul]; exact mul_nonneg hδ0 hC_nn
  · have hm_lt : m < K := Nat.lt_of_succ_le hk
    have hxStar_top : Φ xStar ≠ ⊤ := ne_top_of_le_ne_top hpref.x0_ne_top (hxStar (x 0))
    have hΘ := floraAggTheta_succ_le_of_prefix hpref hm_lt hxStar_top
    have hΦ_le : (Φ xStar).toReal ≤ (Φ (y (m + 1))).toReal :=
      EReal.toReal_le_toReal (hxStar _) (hpref.strongConvex_phi.isClosedProperConvex.ne_bot xStar)
        (hpref.apply_y_ne_top hk)
    have hB_pos : 0 < floraBCum μ_F lam_F (m + 1) := floraBCum_succ_pos hμ hlam m
    calc floraBCum μ_F lam_F (m + 1) *
            (floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (m + 1) xStar - (Φ (y (m + 1))).toReal)
        ≤ floraBCum μ_F lam_F (m + 1) * floraDelta μ_F lam_F δ0 α_F m :=
          mul_le_mul_of_nonneg_left (by linarith) hB_pos.le
      _ = δ0 * ∑ i ∈ Finset.range (m + 1), floraBCum μ_F lam_F (i + 1) * α_F ^ i :=
          mul_floraDelta_eq_sum hμ hlam δ0 α_F m
      _ ≤ δ0 * floraConstC μ_F lam_F α_F := mul_le_mul_of_nonneg_left
          (sum_floraBCum_mul_pow_le_floraConstC hμ hlam hα hpref.alpha_lt (m + 1)) hδ0

/-- Uniform iterate distance bound (`\label{lem:Theta_ub}`(b))
along a finite `K`-step FLOrA prefix (`k ≤ K`). -/
theorem flora_norm_x_sub_le_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (hk : k ≤ K) :
    ‖x k - xStar‖ ≤ ‖x 0 - xStar‖ + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F) := by
  have hge := flora_agg_quad_ge_of_prefix hpref hk (x k)
  have heq := flora_agg_quad_eq_of_prefix hpref hk xStar
  have hsum_nn := flora_sum_terms_nonneg hpref k
  have hτ : 1 ≤ floraTau μ_F lam_F k := floraTau_ge_one hpref.mu_nonneg hpref.lam_pos k
  have hBΔ := mul_floraAggTheta_sub_toReal_le_of_prefix hpref hxStar hk
  have hC_nn : 0 ≤ floraConstC μ_F lam_F α_F :=
    floraConstC_nonneg hpref.mu_nonneg hpref.lam_pos hpref.alpha_nonneg
  have hδ0 := hpref.delta0_nonneg
  have hnorm_half : ‖x k - xStar‖ ^ 2 / 2 ≤ floraTau μ_F lam_F k / 2 * ‖xStar - x k‖ ^ 2 := by
    rw [norm_sub_rev xStar (x k)]; nlinarith [sq_nonneg ‖x k - xStar‖]
  have hsq : ‖x k - xStar‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 + 2 * δ0 * floraConstC μ_F lam_F α_F := by
    rw [norm_sub_rev xStar (x 0)] at heq; linarith
  calc ‖x k - xStar‖
      = Real.sqrt (‖x k - xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖x 0 - xStar‖ ^ 2 + 2 * δ0 * floraConstC μ_F lam_F α_F) :=
        Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt (‖x 0 - xStar‖ ^ 2) + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F) :=
        sqrt_add_le (sq_nonneg _) (by positivity)
    _ = ‖x 0 - xStar‖ + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F) := by
        rw [Real.sqrt_sq (norm_nonneg _)]

/-- Uniform iterate distance bound along an infinite FLOrA trajectory. -/
theorem flora_norm_x_sub_le {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (k : ℕ) :
    ‖x k - xStar‖ ≤ ‖x 0 - xStar‖ + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F) :=
  flora_norm_x_sub_le_of_prefix (htraj.isFloraPrefix k) hxStar le_rfl

end ThetaLowerBound

/-! ### 4. Main FLOrA sub-optimality guarantees -/

section ComplexityBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma flora_combined_gap_le_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (hk : k < K) :
    floraBCum μ_F lam_F (k + 1) * ((Φ (y (k + 1))).toReal - (Φ xStar).toReal) +
        ∑ i ∈ Finset.range (k + 1),
          floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (i + 1) - tx i‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 / 2 + δ0 * floraConstC μ_F lam_F α_F := by
  have hge := flora_agg_quad_ge_of_prefix hpref hk xStar
  have hxStar_top : Φ xStar ≠ ⊤ := ne_top_of_le_ne_top hpref.x0_ne_top (hxStar (x 0))
  have hΘ := floraAggTheta_succ_le_of_prefix hpref hk hxStar_top
  have hμ := hpref.mu_nonneg
  have hlam := hpref.lam_pos
  have hδ0 := hpref.delta0_nonneg
  have hB_pos : 0 < floraBCum μ_F lam_F (k + 1) := floraBCum_succ_pos hμ hlam k
  have hsum_le := sum_floraBCum_mul_pow_le_floraConstC hμ hlam hpref.alpha_nonneg hpref.alpha_lt
    (k + 1)
  have hBΘ :
      floraBCum μ_F lam_F (k + 1) * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) xStar ≤
        floraBCum μ_F lam_F (k + 1) * (Φ xStar).toReal + δ0 * floraConstC μ_F lam_F α_F := by
    calc floraBCum μ_F lam_F (k + 1) * floraAggTheta μ_F lam_F δ0 α_F tx z Γ A (k + 1) xStar
        ≤ floraBCum μ_F lam_F (k + 1) * ((Φ xStar).toReal + floraDelta μ_F lam_F δ0 α_F k) :=
          mul_le_mul_of_nonneg_left hΘ hB_pos.le
      _ = floraBCum μ_F lam_F (k + 1) * (Φ xStar).toReal +
            δ0 * ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * α_F ^ i := by
          rw [mul_add, mul_floraDelta_eq_sum hμ hlam δ0 α_F k]
      _ ≤ floraBCum μ_F lam_F (k + 1) * (Φ xStar).toReal + δ0 * floraConstC μ_F lam_F α_F := by
          gcongr
  rw [norm_sub_rev xStar (x 0)] at hge
  linarith

/-- Finite-prefix objective-gap guarantee
for FLOrA (`k < K`). -/
theorem flora_obj_gap_le_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (hk : k < K) :
    (Φ (y (k + 1))).toReal - (Φ xStar).toReal ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * floraBCum μ_F lam_F (k + 1)) +
        δ0 * floraConstC μ_F lam_F α_F / floraBCum μ_F lam_F (k + 1) := by
  have hcomb := flora_combined_gap_le_of_prefix hpref hxStar hk
  have hsum_nn := flora_sum_terms_nonneg hpref (k + 1)
  have hB_pos : 0 < floraBCum μ_F lam_F (k + 1) :=
    floraBCum_succ_pos hpref.mu_nonneg hpref.lam_pos k
  have hdiv := div_le_div_of_nonneg_right
    (by linarith : floraBCum μ_F lam_F (k + 1) * ((Φ (y (k + 1))).toReal - (Φ xStar).toReal) ≤
      ‖x 0 - xStar‖ ^ 2 / 2 + δ0 * floraConstC μ_F lam_F α_F) hB_pos.le
  rw [mul_div_cancel_left₀ _ hB_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_; ring

/-- Infinite-trajectory objective-gap guarantee for FLOrA. -/
theorem flora_obj_gap_le {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (k : ℕ) :
    (Φ (y (k + 1))).toReal - (Φ xStar).toReal ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * floraBCum μ_F lam_F (k + 1)) +
        δ0 * floraConstC μ_F lam_F α_F / floraBCum μ_F lam_F (k + 1) :=
  flora_obj_gap_le_of_prefix (htraj.isFloraPrefix (k + 1)) hxStar (Nat.lt_succ_self k)

private lemma flora_norm_le_of_mul_sq_le {lam_F δ0 C_F R0 denom x_norm : ℝ}
    (hlam : 0 < lam_F) (hδ0 : 0 ≤ δ0) (hC : 0 ≤ C_F) (hR0 : 0 ≤ R0) (hdenom : 0 < denom)
    (hx : 0 ≤ x_norm) (hsq : denom / (2 * lam_F) * x_norm ^ 2 ≤ R0 ^ 2 / 2 + δ0 * C_F) :
    x_norm ≤
      (Real.sqrt lam_F * R0 + Real.sqrt (2 * lam_F * δ0 * C_F)) / Real.sqrt denom := by
  have h2lam : 0 < 2 * lam_F := by positivity
  have h2lam_ne : 2 * lam_F ≠ 0 := h2lam.ne'
  have hmul : denom * x_norm ^ 2 ≤ lam_F * R0 ^ 2 + 2 * lam_F * δ0 * C_F := by
    have hm := mul_le_mul_of_nonneg_left hsq h2lam.le
    calc denom * x_norm ^ 2 = 2 * lam_F * (denom / (2 * lam_F) * x_norm ^ 2) := by field_simp
      _ ≤ 2 * lam_F * (R0 ^ 2 / 2 + δ0 * C_F) := hm
      _ = lam_F * R0 ^ 2 + 2 * lam_F * δ0 * C_F := by ring
  have hsq_div : x_norm ^ 2 ≤ (lam_F * R0 ^ 2 + 2 * lam_F * δ0 * C_F) / denom :=
    (le_div_iff₀ hdenom).2 (by linarith)
  have hnum_le : Real.sqrt (lam_F * R0 ^ 2 + 2 * lam_F * δ0 * C_F) ≤
      Real.sqrt lam_F * R0 + Real.sqrt (2 * lam_F * δ0 * C_F) := by
    calc Real.sqrt (lam_F * R0 ^ 2 + 2 * lam_F * δ0 * C_F)
        ≤ Real.sqrt (lam_F * R0 ^ 2) + Real.sqrt (2 * lam_F * δ0 * C_F) :=
          sqrt_add_le (by positivity) (by positivity)
      _ = Real.sqrt lam_F * R0 + Real.sqrt (2 * lam_F * δ0 * C_F) := by
          rw [Real.sqrt_mul hlam.le, Real.sqrt_sq hR0]
  calc x_norm = Real.sqrt (x_norm ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt ((lam_F * R0 ^ 2 + 2 * lam_F * δ0 * C_F) / denom) := Real.sqrt_le_sqrt hsq_div
    _ = Real.sqrt (lam_F * R0 ^ 2 + 2 * lam_F * δ0 * C_F) / Real.sqrt denom :=
        Real.sqrt_div (by positivity) denom
    _ ≤ (Real.sqrt lam_F * R0 + Real.sqrt (2 * lam_F * δ0 * C_F)) / Real.sqrt denom :=
        div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)

/-- Finite-prefix step-displacement guarantee for FLOrA under `σ_F < 1` (`k < K`). -/
theorem flora_step_norm_le_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hσ : σ_F < 1)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (hk : k < K) :
    ‖ty (k + 1) - tx k‖ ≤
      (Real.sqrt lam_F * ‖x 0 - xStar‖ +
          Real.sqrt (2 * lam_F * δ0 * floraConstC μ_F lam_F α_F)) /
        Real.sqrt ((1 - σ_F) * floraBCum μ_F lam_F (k + 1)) := by
  have hcomb := flora_combined_gap_le_of_prefix hpref hxStar hk
  have hμ := hpref.mu_nonneg
  have hlam := hpref.lam_pos
  have hB_pos : 0 < floraBCum μ_F lam_F (k + 1) := floraBCum_succ_pos hμ hlam k
  have hgap_nn : 0 ≤ (Φ (y (k + 1))).toReal - (Φ xStar).toReal :=
    sub_nonneg.2 (EReal.toReal_le_toReal (hxStar _)
      (hpref.strongConvex_phi.isClosedProperConvex.ne_bot xStar) (hpref.apply_y_ne_top hk))
  have hsingle :
      floraBCum μ_F lam_F (k + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (k + 1) - tx k‖ ^ 2 ≤
        ∑ i ∈ Finset.range (k + 1),
          floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (i + 1) - tx i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i ↦
        floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (i + 1) - tx i‖ ^ 2)
      (fun i _ ↦ by
        have hBi := floraBCum_nonneg hμ hlam (i + 1)
        have h1σ := sub_nonneg.2 hσ.le
        positivity)
      (Finset.mem_range.2 (Nat.lt_succ_self k))
  have hsq : ((1 - σ_F) * floraBCum μ_F lam_F (k + 1)) / (2 * lam_F) *
        ‖ty (k + 1) - tx k‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 / 2 + δ0 * floraConstC μ_F lam_F α_F := by
    have h0 := mul_nonneg hB_pos.le hgap_nn
    linarith [show ((1 - σ_F) * floraBCum μ_F lam_F (k + 1)) / (2 * lam_F) *
          ‖ty (k + 1) - tx k‖ ^ 2 =
        floraBCum μ_F lam_F (k + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (k + 1) - tx k‖ ^ 2 by ring]
  exact flora_norm_le_of_mul_sq_le hlam hpref.delta0_nonneg
    (floraConstC_nonneg hμ hlam hpref.alpha_nonneg) (norm_nonneg _)
    (mul_pos (sub_pos.2 hσ) hB_pos) (norm_nonneg _) hsq

/-- Infinite-trajectory step-displacement guarantee for FLOrA under
`σ_F < 1`. -/
theorem flora_step_norm_le {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (hσ : σ_F < 1)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (k : ℕ) :
    ‖ty (k + 1) - tx k‖ ≤
      (Real.sqrt lam_F * ‖x 0 - xStar‖ +
          Real.sqrt (2 * lam_F * δ0 * floraConstC μ_F lam_F α_F)) /
        Real.sqrt ((1 - σ_F) * floraBCum μ_F lam_F (k + 1)) :=
  flora_step_norm_le_of_prefix (htraj.isFloraPrefix (k + 1)) hσ hxStar (Nat.lt_succ_self k)

/-- Finite-prefix minimum step-displacement guarantee for FLOrA under `σ_F < 1` (`k < K`). -/
theorem flora_min_step_norm_le_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hσ : σ_F < 1)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (hk : k < K) :
    (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero k))
        (fun i ↦ ‖ty (i + 1) - tx i‖) ≤
      (Real.sqrt lam_F * ‖x 0 - xStar‖ +
          Real.sqrt (2 * lam_F * δ0 * floraConstC μ_F lam_F α_F)) /
        Real.sqrt ((1 - σ_F) * ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1)) := by
  set mNorm := (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero k))
    (fun i ↦ ‖ty (i + 1) - tx i‖)
  have hm_nn : 0 ≤ mNorm := Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _
  have hμ := hpref.mu_nonneg
  have hlam := hpref.lam_pos
  have hB_pos : 0 < floraBCum μ_F lam_F (k + 1) := floraBCum_succ_pos hμ hlam k
  have hgap_nn : 0 ≤ (Φ (y (k + 1))).toReal - (Φ xStar).toReal :=
    sub_nonneg.2 (EReal.toReal_le_toReal (hxStar _)
      (hpref.strongConvex_phi.isClosedProperConvex.ne_bot xStar) (hpref.apply_y_ne_top hk))
  have hsum_B_pos : 0 < ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) :=
    lt_of_lt_of_le (floraBCum_succ_pos hμ hlam 0) <| Finset.single_le_sum
      (f := fun i ↦ floraBCum μ_F lam_F (i + 1))
      (fun i _ ↦ floraBCum_nonneg hμ hlam (i + 1)) (Finset.mem_range.2 (Nat.succ_pos k))
  have hsum_le :
      ((1 - σ_F) * ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1)) / (2 * lam_F) *
          mNorm ^ 2 ≤
        ∑ i ∈ Finset.range (k + 1),
          floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * ‖ty (i + 1) - tx i‖ ^ 2 := by
    have hfactor :
        ((1 - σ_F) * ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1)) / (2 * lam_F) *
            mNorm ^ 2 =
          ∑ i ∈ Finset.range (k + 1),
            floraBCum μ_F lam_F (i + 1) * (1 - σ_F) / (2 * lam_F) * mNorm ^ 2 := by
      rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hBi := floraBCum_nonneg hμ hlam (i + 1)
    have h1σ := sub_nonneg.2 hσ.le
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm_nn (Finset.inf'_le (fun i ↦ ‖ty (i + 1) - tx i‖) hi) 2) (by positivity)
  have hcomb := flora_combined_gap_le_of_prefix hpref hxStar hk
  have h0 := mul_nonneg hB_pos.le hgap_nn
  exact flora_norm_le_of_mul_sq_le hlam hpref.delta0_nonneg
    (floraConstC_nonneg hμ hlam hpref.alpha_nonneg) (norm_nonneg _)
    (mul_pos (sub_pos.2 hσ) hsum_B_pos) hm_nn (by linarith)

/-- Infinite-trajectory minimum step-displacement guarantee for FLOrA
under `σ_F < 1`. -/
theorem flora_min_step_norm_le {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (hσ : σ_F < 1)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (k : ℕ) :
    (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero k))
        (fun i ↦ ‖ty (i + 1) - tx i‖) ≤
      (Real.sqrt lam_F * ‖x 0 - xStar‖ +
          Real.sqrt (2 * lam_F * δ0 * floraConstC μ_F lam_F α_F)) /
        Real.sqrt ((1 - σ_F) * ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1)) :=
  flora_min_step_norm_le_of_prefix (htraj.isFloraPrefix (k + 1)) hσ hxStar (Nat.lt_succ_self k)

end ComplexityBounds

/-! ### 5. Uniform momentum-center distance bound -/

section DistanceBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniform radius `R_F = max 1 R0 * (1 + √(2 * δ0 * C_F)) * (2 / √(1 - σ_F) + 1)` bounding
the FLOrA iterates `y_{k + 1}` and momentum centers `tx_k`. -/
def floraRadius (μ_F σ_F lam_F δ0 α_F R0 : ℝ) : ℝ :=
  max 1 R0 * (1 + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F)) *
    (2 / Real.sqrt (1 - σ_F) + 1)

/-- Definitional formula for `floraRadius`. -/
theorem floraRadius_def (μ_F σ_F lam_F δ0 α_F R0 : ℝ) :
    floraRadius μ_F σ_F lam_F δ0 α_F R0 =
      max 1 R0 * (1 + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F)) *
        (2 / Real.sqrt (1 - σ_F) + 1) := by rfl

private lemma flora_norm_y_sub_le_sum_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K)
    {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w) (hk : k < K) :
    ‖y (k + 1) - xStar‖ ≤
      (floraBCum μ_F lam_F (k + 1))⁻¹ *
          (∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖) +
        (‖x 0 - xStar‖ + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F)) := by
  set M := ‖x 0 - xStar‖ + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F)
  have hμ := hpref.mu_nonneg
  have hlam := hpref.lam_pos
  induction k with
  | zero =>
    have htx0 : tx 0 = x 0 :=
      (hpref.step hk).tildeX_eq.trans (floraTildeX_zero hlam μ_F (x 0) (y 0))
    have hB1 : floraBCum μ_F lam_F 1 ≠ 0 := (floraBCum_succ_pos hμ hlam 0).ne'
    have hterm :
        (floraBCum μ_F lam_F 1)⁻¹ *
            (∑ i ∈ Finset.range 1, floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖) =
          ‖x 0 - y 1‖ := by rw [Finset.sum_range_one, zero_add, htx0, inv_mul_cancel_left₀ hB1]
    have htri : ‖y 1 - xStar‖ ≤ ‖x 0 - y 1‖ + ‖x 0 - xStar‖ := by
      rw [norm_sub_rev (x 0) (y 1)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F) := Real.sqrt_nonneg _
    rw [hterm]; dsimp only [M]; linarith
  | succ k ih =>
    have hih := ih (Nat.lt_of_succ_lt hk)
    have hstep := hpref.step hk
    set B1 := floraBCum μ_F lam_F (k + 1)
    set b1 := floraBStep μ_F lam_F (k + 1)
    set B2 := floraBCum μ_F lam_F (k + 2)
    have hB1_nn : 0 ≤ B1 := floraBCum_nonneg hμ hlam (k + 1)
    have hb1_nn : 0 ≤ b1 := (floraBStep_pos hμ hlam (k + 1)).le
    have hB2_pos : 0 < B2 := floraBCum_succ_pos hμ hlam (k + 1)
    have hB2_ne : B2 ≠ 0 := hB2_pos.ne'
    have hB1_ne : B1 ≠ 0 := (floraBCum_succ_pos hμ hlam k).ne'
    have hratio_sum : B1 / B2 + b1 / B2 = 1 := by
      field_simp; exact (floraBCum_succ μ_F lam_F (k + 1)).symm
    have htx_diff : tx (k + 1) - xStar =
        (B1 / B2) • (y (k + 1) - xStar) + (b1 / B2) • (x (k + 1) - xStar) := by
      rw [hstep.tildeX_eq, floraTildeX_def]; dsimp only [B1, b1, B2]
      calc (B1 / B2) • y (k + 1) + (b1 / B2) • x (k + 1) - xStar
          = (B1 / B2) • y (k + 1) + (b1 / B2) • x (k + 1) - (B1 / B2 + b1 / B2) • xStar := by
              rw [hratio_sum, one_smul]
        _ = (B1 / B2) • (y (k + 1) - xStar) + (b1 / B2) • (x (k + 1) - xStar) := by module
    have htx_norm : ‖tx (k + 1) - xStar‖ ≤
        (B1 / B2) * ‖y (k + 1) - xStar‖ + (b1 / B2) * ‖x (k + 1) - xStar‖ := by
      calc ‖tx (k + 1) - xStar‖
          ≤ ‖(B1 / B2) • (y (k + 1) - xStar)‖ + ‖(b1 / B2) • (x (k + 1) - xStar)‖ := by
              rw [htx_diff]; exact norm_add_le _ _
        _ = (B1 / B2) * ‖y (k + 1) - xStar‖ + (b1 / B2) * ‖x (k + 1) - xStar‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hB1_nn hB2_pos.le),
                Real.norm_of_nonneg (div_nonneg hb1_nn hB2_pos.le)]
    have hy_tri : ‖y (k + 2) - xStar‖ ≤ ‖tx (k + 1) - y (k + 2)‖ + ‖tx (k + 1) - xStar‖ := by
      rw [norm_sub_rev (tx (k + 1)) (y (k + 2))]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hx_bound := flora_norm_x_sub_le_of_prefix hpref hxStar hk.le
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hih (div_nonneg hB1_nn hB2_pos.le))
      (mul_le_mul_of_nonneg_left hx_bound (div_nonneg hb1_nn hB2_pos.le))
    have h1 : (B1 / B2) * B1⁻¹ = B2⁻¹ := by field_simp
    have hcollapse :
        (B1 / B2) * (B1⁻¹ *
              (∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖) +
            M) + (b1 / B2) * M =
          B2⁻¹ * (∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖) +
            M := by
      linear_combination (∑ i ∈ Finset.range (k + 1),
        floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖) * h1 + M * hratio_sum
    rw [Finset.sum_range_succ, mul_add, inv_mul_cancel_left₀ hB2_ne]
    linarith

private lemma flora_radius_factor_ge {μ_F lam_F δ0 α_F R0 : ℝ}
    (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (hα : 0 ≤ α_F) :
    R0 + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F) ≤
      max 1 R0 * (1 + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F)) := by
  have hC : 0 ≤ floraConstC μ_F lam_F α_F := floraConstC_nonneg hμ hlam hα
  have hsqrt : 0 ≤ Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F) := Real.sqrt_nonneg _
  nlinarith [le_max_left (1 : ℝ) R0, le_max_right (1 : ℝ) R0]

/-- Uniform bound on `‖y (k + 1) - xStar‖` (`k < K`) by `floraRadius` along a finite `K`-step
FLOrA prefix. -/
theorem flora_norm_y_sub_le_floraRadius_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hσ : σ_F < 1)
    (hy : ∀ i < K, y (i + 1) = ty (i + 1)) {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w)
    (hk : k < K) :
    ‖y (k + 1) - xStar‖ ≤ floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ := by
  have hμ := hpref.mu_nonneg
  have hlam := hpref.lam_pos
  have h1σ : 0 < 1 - σ_F := sub_pos.2 hσ
  set M := ‖x 0 - xStar‖ + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F)
  have hC_nn : 0 ≤ floraConstC μ_F lam_F α_F := floraConstC_nonneg hμ hlam hpref.alpha_nonneg
  have hM_nn : 0 ≤ M := by positivity
  have hsum_term :
      ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖ ≤
        ((k : ℝ) + 1) * Real.sqrt (floraBCum μ_F lam_F (k + 1)) *
          (Real.sqrt lam_F * M / Real.sqrt (1 - σ_F)) := by
    have hle :
        ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖ ≤
          ∑ _i ∈ Finset.range (k + 1),
            Real.sqrt (floraBCum μ_F lam_F (k + 1)) *
              (Real.sqrt lam_F * M / Real.sqrt (1 - σ_F)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hi_lt : i < K := hi_le.trans_lt hk
      have hBi_pos : 0 < floraBCum μ_F lam_F (i + 1) := floraBCum_succ_pos hμ hlam i
      have hstep_i := flora_step_norm_le_of_prefix hpref hσ hxStar hi_lt
      have hnum_eq :
          Real.sqrt lam_F * ‖x 0 - xStar‖ +
              Real.sqrt (2 * lam_F * δ0 * floraConstC μ_F lam_F α_F) =
            Real.sqrt lam_F * M := by
        rw [show 2 * lam_F * δ0 * floraConstC μ_F lam_F α_F =
              lam_F * (2 * δ0 * floraConstC μ_F lam_F α_F) by ring, Real.sqrt_mul hlam.le]
        dsimp only [M]; ring
      rw [hnum_eq, Real.sqrt_mul h1σ.le] at hstep_i
      have hmono := Real.sqrt_le_sqrt (floraBCum_mono hμ hlam (Nat.succ_le_succ hi_le))
      calc floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖
          = floraBCum μ_F lam_F (i + 1) * ‖ty (i + 1) - tx i‖ := by rw [hy i hi_lt, norm_sub_rev]
        _ ≤ floraBCum μ_F lam_F (i + 1) *
              ((Real.sqrt lam_F * M) /
                (Real.sqrt (1 - σ_F) * Real.sqrt (floraBCum μ_F lam_F (i + 1)))) :=
              mul_le_mul_of_nonneg_left hstep_i hBi_pos.le
        _ = (floraBCum μ_F lam_F (i + 1) / Real.sqrt (floraBCum μ_F lam_F (i + 1))) *
              (Real.sqrt lam_F * M / Real.sqrt (1 - σ_F)) := by ring
        _ = Real.sqrt (floraBCum μ_F lam_F (i + 1)) *
              (Real.sqrt lam_F * M / Real.sqrt (1 - σ_F)) := by
              rw [Real.div_sqrt]
        _ ≤ Real.sqrt (floraBCum μ_F lam_F (k + 1)) *
              (Real.sqrt lam_F * M / Real.sqrt (1 - σ_F)) :=
              mul_le_mul_of_nonneg_right hmono (by positivity)
    exact hle.trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring)
  have hBk1_pos : 0 < floraBCum μ_F lam_F (k + 1) := floraBCum_succ_pos hμ hlam k
  have hsqrt_Bk1_pos : 0 < Real.sqrt (floraBCum μ_F lam_F (k + 1)) := Real.sqrt_pos.2 hBk1_pos
  have hquad_sqrt : ((k : ℝ) + 1) * Real.sqrt lam_F ≤
      2 * Real.sqrt (floraBCum μ_F lam_F (k + 1)) := by
    have hrew :
        ((((k : ℝ) + 1) * Real.sqrt lam_F) / 2) ^ 2 = lam_F * (((k : ℝ) + 1) ^ 2 / 4) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]; ring
    have hsq := Real.sqrt_le_sqrt (hrew.symm ▸ floraBCum_ge_quad hμ hlam k)
    rw [Real.sqrt_sq (by positivity)] at hsq; linarith
  have hdiv_le :
      (floraBCum μ_F lam_F (k + 1))⁻¹ *
          (∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖) ≤
        (2 / Real.sqrt (1 - σ_F)) * M := by
    have h1 := mul_le_mul_of_nonneg_left hsum_term (inv_nonneg.2 hBk1_pos.le)
    have h2 : (((k : ℝ) + 1) * Real.sqrt lam_F) / Real.sqrt (floraBCum μ_F lam_F (k + 1)) ≤ 2 :=
      (div_le_iff₀ hsqrt_Bk1_pos).2 (by linarith)
    calc (floraBCum μ_F lam_F (k + 1))⁻¹ *
            (∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * ‖tx i - y (i + 1)‖)
        ≤ (floraBCum μ_F lam_F (k + 1))⁻¹ * (((k : ℝ) + 1) *
            Real.sqrt (floraBCum μ_F lam_F (k + 1)) *
              (Real.sqrt lam_F * M / Real.sqrt (1 - σ_F))) := h1
      _ = (Real.sqrt (floraBCum μ_F lam_F (k + 1)) / floraBCum μ_F lam_F (k + 1)) *
            (((k : ℝ) + 1) * Real.sqrt lam_F) * (M / Real.sqrt (1 - σ_F)) := by ring
      _ = (((k : ℝ) + 1) * Real.sqrt lam_F) / Real.sqrt (floraBCum μ_F lam_F (k + 1)) *
            (M / Real.sqrt (1 - σ_F)) := by rw [Real.sqrt_div_self]; ring
      _ ≤ 2 * (M / Real.sqrt (1 - σ_F)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 / Real.sqrt (1 - σ_F)) * M := by ring
  have hy_sum := flora_norm_y_sub_le_sum_of_prefix hpref hxStar hk
  have hfac := mul_le_mul_of_nonneg_left
    (flora_radius_factor_ge (δ0 := δ0) (R0 := ‖x 0 - xStar‖) hμ hlam hpref.alpha_nonneg)
    (show 0 ≤ 2 / Real.sqrt (1 - σ_F) + 1 by positivity)
  rw [floraRadius_def]
  calc ‖y (k + 1) - xStar‖ ≤ (2 / Real.sqrt (1 - σ_F) + 1) * M := by
        dsimp only [M] at hy_sum ⊢; linarith
    _ ≤ _ := by linarith

/-- Uniform bound on `‖floraTildeX μ_F lam_F k (x k) (y k) - xStar‖` (`k ≤ K`) by `floraRadius`
along a finite `K`-step FLOrA prefix. -/
theorem flora_norm_tildeX_sub_le_floraRadius_of_prefix {Φ : H → EReal}
    {μ_F σ_F lam_F δ0 α_F : ℝ} {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    {K k : ℕ} (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hσ : σ_F < 1)
    (hy : ∀ i < K, y (i + 1) = ty (i + 1)) {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w)
    (hk : k ≤ K) :
    ‖floraTildeX μ_F lam_F k (x k) (y k) - xStar‖ ≤
      floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ := by
  have hμ := hpref.mu_nonneg
  have hlam := hpref.lam_pos
  have hC_nn := floraConstC_nonneg hμ hlam hpref.alpha_nonneg
  have hfac := flora_radius_factor_ge (δ0 := δ0) (R0 := ‖x 0 - xStar‖) hμ hlam hpref.alpha_nonneg
  have hR_ge : ‖x 0 - xStar‖ + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F) ≤
      floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ := by
    rw [floraRadius_def]
    have h2 : 0 ≤ 2 / Real.sqrt (1 - σ_F) := by positivity
    have h1 : 0 ≤ max 1 ‖x 0 - xStar‖ * (1 + Real.sqrt (2 * δ0 * floraConstC μ_F lam_F α_F)) := by
      positivity
    nlinarith
  have hx_R := (flora_norm_x_sub_le_of_prefix hpref hxStar hk).trans hR_ge
  rcases k with _ | m
  · simpa only [floraTildeX_zero hlam] using hx_R
  · have hy_R :=
      flora_norm_y_sub_le_floraRadius_of_prefix hpref hσ hy hxStar (Nat.lt_of_succ_le hk)
    set B1 := floraBCum μ_F lam_F (m + 1)
    set b1 := floraBStep μ_F lam_F (m + 1)
    set B2 := floraBCum μ_F lam_F (m + 2)
    have hB1_nn : 0 ≤ B1 := floraBCum_nonneg hμ hlam (m + 1)
    have hb1_nn : 0 ≤ b1 := (floraBStep_pos hμ hlam (m + 1)).le
    have hB2_pos : 0 < B2 := floraBCum_succ_pos hμ hlam (m + 1)
    have hB2_ne : B2 ≠ 0 := hB2_pos.ne'
    have hratio_sum : B1 / B2 + b1 / B2 = 1 := by
      field_simp; exact (floraBCum_succ μ_F lam_F (m + 1)).symm
    have hdiff : floraTildeX μ_F lam_F (m + 1) (x (m + 1)) (y (m + 1)) - xStar =
        (B1 / B2) • (y (m + 1) - xStar) + (b1 / B2) • (x (m + 1) - xStar) := by
      rw [floraTildeX_def]; dsimp only [B1, b1, B2]
      calc (B1 / B2) • y (m + 1) + (b1 / B2) • x (m + 1) - xStar
          = (B1 / B2) • y (m + 1) + (b1 / B2) • x (m + 1) - (B1 / B2 + b1 / B2) • xStar := by
              rw [hratio_sum, one_smul]
        _ = (B1 / B2) • (y (m + 1) - xStar) + (b1 / B2) • (x (m + 1) - xStar) := by module
    calc ‖floraTildeX μ_F lam_F (m + 1) (x (m + 1)) (y (m + 1)) - xStar‖
        ≤ ‖(B1 / B2) • (y (m + 1) - xStar)‖ + ‖(b1 / B2) • (x (m + 1) - xStar)‖ := by
            rw [hdiff]; exact norm_add_le _ _
      _ = (B1 / B2) * ‖y (m + 1) - xStar‖ + (b1 / B2) * ‖x (m + 1) - xStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hB1_nn hB2_pos.le),
              Real.norm_of_nonneg (div_nonneg hb1_nn hB2_pos.le)]
      _ ≤ (B1 / B2) * floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ +
            (b1 / B2) * floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hy_R (div_nonneg hB1_nn hB2_pos.le))
            (mul_le_mul_of_nonneg_left hx_R (div_nonneg hb1_nn hB2_pos.le))
      _ = floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ := by
          rw [← add_mul, hratio_sum, one_mul]

/-- Uniform bound on `‖tx k - xStar‖` (`k < K`) by `floraRadius` along a finite `K`-step FLOrA
prefix. -/
theorem flora_norm_tx_sub_le_floraRadius_of_prefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K k : ℕ}
    (hpref : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) (hσ : σ_F < 1)
    (hy : ∀ i < K, y (i + 1) = ty (i + 1)) {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w)
    (hk : k < K) :
    ‖tx k - xStar‖ ≤ floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ := by
  rw [(hpref.step hk).tildeX_eq]
  exact flora_norm_tildeX_sub_le_floraRadius_of_prefix hpref hσ hy hxStar hk.le

/-- Uniform bound on `‖floraTildeX μ_F lam_F k (x k) (y k) - xStar‖` along an infinite FLOrA
trajectory. -/
theorem flora_norm_tildeX_sub_le_floraRadius {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (hσ : σ_F < 1)
    (hy : ∀ i : ℕ, y (i + 1) = ty (i + 1)) {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w)
    (k : ℕ) :
    ‖floraTildeX μ_F lam_F k (x k) (y k) - xStar‖ ≤
      floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ :=
  flora_norm_tildeX_sub_le_floraRadius_of_prefix (htraj.isFloraPrefix k) hσ (fun i _ ↦ hy i)
    hxStar le_rfl

/-- Uniform bound on `‖tx k - xStar‖` along an infinite FLOrA trajectory. -/
theorem flora_norm_tx_sub_le_floraRadius {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (htraj : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (hσ : σ_F < 1)
    (hy : ∀ i : ℕ, y (i + 1) = ty (i + 1)) {xStar : H} (hxStar : ∀ w : H, Φ xStar ≤ Φ w)
    (k : ℕ) :
    ‖tx k - xStar‖ ≤ floraRadius μ_F σ_F lam_F δ0 α_F ‖x 0 - xStar‖ :=
  flora_norm_tx_sub_le_floraRadius_of_prefix (htraj.isFloraPrefix (k + 1)) hσ (fun i _ ↦ hy i)
    hxStar (Nat.lt_succ_self k)

end DistanceBound

end Papers.arxiv_2602_17878

end
