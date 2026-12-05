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

public import Papers.arxiv_2602_17878.RestartedAcg

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Restarted ACG Total Iteration Complexity

Formalization of the outer iteration bounds, recursive prefix construction at the inner stopping
bound, explicit inner-loop complexity bounds, and total ACG iteration complexity for Restarted ACG
(Algorithm `\ref{alg:restart}`) in both the merely convex (`μ_f = 0`) and strongly convex
(`μ_f > 0`) regimes, together with a nontrivial 1D LASSO complexity witness, proved under standard
Lean axioms.

## Main declarations

- **Outer iteration bounds (`Papers.arxiv_2602_17878`)**:
  `restartedAcgOuterBoundConvex`, `restartedAcgOuterBoundConvex_def`,
  `restartedAcgOuterBoundStrongConvex`, `restartedAcgOuterBoundStrongConvex_def`.
- **Recursive prefix construction and inner bound estimates**:
  `exists_restartedAcgPrefix_of_innerBound`,
  `restartedAcg_innerBound_strongConvex_le`, `restartedAcg_innerBound_convex_le`.
- **Total iteration complexity (`\label{thm:main}`(a)–(b)) and LASSO witness**:
  `restartedAcg_total_complexity_convex_of_prefix`, `restartedAcg_total_complexity_convex`,
  `restartedAcg_total_complexity_strongConvex_of_prefix`,
  `restartedAcg_total_complexity_strongConvex`,
  `exists_nontrivial_restartedAcg_complexity_witness`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`):

- Subsection 2.2 (`\label{thm:main}`(a)–(b)) and Subsection 5.1:
  `restartedAcgOuterBoundConvex`, `restartedAcgOuterBoundStrongConvex`,
  `exists_restartedAcgPrefix_of_innerBound`, `restartedAcg_innerBound_convex_le`,
  `restartedAcg_innerBound_strongConvex_le`, `restartedAcg_total_complexity_convex_of_prefix`,
  `restartedAcg_total_complexity_convex`, `restartedAcg_total_complexity_strongConvex_of_prefix`,
  `restartedAcg_total_complexity_strongConvex`.

## Formalization Notes

None (builds on the repaired inner bound `restartedAcgInnerBound` from
`Papers/arxiv_2602_17878/RestartedAcg.lean`).
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Outer iteration bounds -/

section OuterBounds

/-- Outer iteration bound `⌈R0 * √(2 / (lam * ε))⌉₊` for Restarted ACG in the merely convex
case (`μ_f = 0`, `\label{thm:main}`(a)). -/
def restartedAcgOuterBoundConvex (R0 lam ε : ℝ) : ℕ :=
  Nat.ceil (R0 * Real.sqrt (2 / (lam * ε)))

/-- Definitional formula for `restartedAcgOuterBoundConvex`. -/
theorem restartedAcgOuterBoundConvex_def (R0 lam ε : ℝ) :
    restartedAcgOuterBoundConvex R0 lam ε = Nat.ceil (R0 * Real.sqrt (2 / (lam * ε))) := by rfl

/-- Outer iteration bound for Restarted ACG in the strongly convex case (`μ_f > 0`,
`\label{thm:main}`(b)), taking the minimum of the sublinear `⌈R0 * √(2 / (lam * ε))⌉₊` bound
and the linear `1 + ⌈log(max 1 (R0 ^ 2 / (2 * lam * ε))) / (2 * log(1 + √(lam * μ_f) / 2))⌉₊`
bound. -/
def restartedAcgOuterBoundStrongConvex (R0 lam μ_f ε : ℝ) : ℕ :=
  min (Nat.ceil (R0 * Real.sqrt (2 / (lam * ε))))
    (1 + Nat.ceil (Real.log (max 1 (R0 ^ 2 / (2 * lam * ε))) /
      (2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2))))

/-- Definitional formula for `restartedAcgOuterBoundStrongConvex`. -/
theorem restartedAcgOuterBoundStrongConvex_def (R0 lam μ_f ε : ℝ) :
    restartedAcgOuterBoundStrongConvex R0 lam μ_f ε =
      min (Nat.ceil (R0 * Real.sqrt (2 / (lam * ε))))
        (1 + Nat.ceil (Real.log (max 1 (R0 ^ 2 / (2 * lam * ε))) /
          (2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2)))) := by rfl

end OuterBounds

/-! ### 2. Unconstrained-center inner stopping and prefix construction -/

section PrefixConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma acgStep_isFloraStep_of_params {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (x₀ : H) (j : ℕ) :
    IsFloraStep (TauCeti.erealCompositeObj g h) μ (1 / 2) (2 * L)⁻¹ j
      (acgX g grad_g h L μ x₀ j) (acgY g grad_g h L μ x₀ j)
      (acgTildeX g grad_g h L μ x₀ j) (acgTildeY g grad_g h L μ x₀ (j + 1))
      (acgTildeY g grad_g h L μ x₀ (j + 1)) (acgY g grad_g h L μ x₀ (j + 1))
      (acgX g grad_g h L μ x₀ (j + 1)) (acgGamma g grad_g h L μ x₀ j) ⊤ 0 := by
  rw [isFloraStep_iff]
  have hcoeff_L : (2 * (2 * L)⁻¹)⁻¹ = L := by field_simp [hL.ne']
  have hcoeff_2L : 2 * (2 * L)⁻¹ = L⁻¹ := by field_simp [hL.ne']
  have hty_dom : h (acgTildeY g grad_g h L μ x₀ (j + 1)) ≠ ⊤ :=
    acgTildeY_succ_dom hh hL hμ x₀ j
  refine ⟨acgTildeX_eq_floraTildeX g grad_g h hL μ x₀ j, by simp,
    TauCeti.erealCompositeObj_eq_top_iff.not.2 hty_dom, ?_, ?_, ⟨?_, ?_⟩, ?_,
    acgY_succ_le_acgTildeY g grad_g h L μ x₀ j,
    acgX_succ_eq_floraNextX g grad_g h hL hμ x₀ j⟩
  · simpa only [inv_inv] using acgGamma_strongConvex hh hL hμ x₀ j
  · intro v; rw [hcoeff_L]; exact acgGamma_le hg_sc hg_lip x₀ j v
  · rw [acgGamma_apply]; exact EReal.add_ne_top (EReal.coe_ne_top _) hty_dom
  · intro v
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_div, zero_mul, EReal.coe_zero, add_zero]
    exact acgTildeY_isMin_acgGamma hh hL hμ x₀ j v
  · simp only [floraHatU_top, smul_zero, norm_zero, sq, mul_zero, zero_add, add_zero]
    rw [hcoeff_L, hcoeff_2L]
    simpa only [sq] using acg_alam_ineq hh hL hμ hg_lip x₀ j

private lemma acgThetaStep_le_of_params {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (x₀ : H) (j : ℕ) {u : H} (hu : h u ≠ ⊤) :
    acgThetaStep g grad_g h L μ x₀ j u ≤ TauCeti.compositeObj g h u := by
  have hθ := floraStepTheta_le_toReal_of_step hμ (by positivity : (0 : ℝ) < (2 * L)⁻¹)
    (acgStep_isFloraStep_of_params hh hL hμ hg_sc hg_lip x₀ j)
    (TauCeti.erealCompositeObj_eq_top_iff.not.2 hu)
  rwa [← acgThetaStep_eq_floraStepTheta g grad_g h hL,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot u) hu, EReal.toReal_coe] at hθ

private lemma acgTheta_succ_le_of_params {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (x₀ : H) (j : ℕ) {u : H} (hu : h u ≠ ⊤) :
    acgTheta g grad_g h L μ x₀ (j + 1) u ≤ TauCeti.compositeObj g h u := by
  induction j with
  | zero =>
    have hθ := acgThetaStep_le_of_params hh hL hμ hg_sc hg_lip x₀ 0 hu
    rw [acgTheta_succ_apply, acgTheta_zero_apply, acgACum_zero, zero_mul, zero_add,
      acgACum_succ, acgACum_zero, zero_add, mul_div_cancel_left₀ _ (acgA_pos hL hμ 0).ne']
    exact hθ
  | succ k ih =>
    have hθ := acgThetaStep_le_of_params hh hL hμ hg_sc hg_lip x₀ (k + 1) hu
    have hA1 : 0 ≤ acgACum L μ (k + 1) := acgACum_nonneg hL hμ (k + 1)
    have ha1 : 0 ≤ acgA L μ (k + 1) := (acgA_pos hL hμ (k + 1)).le
    have hA2 : 0 < acgACum L μ (k + 2) := acgACum_succ_pos hL hμ (k + 1)
    have hsum : acgACum L μ (k + 1) + acgA L μ (k + 1) = acgACum L μ (k + 2) :=
      (acgACum_succ L μ (k + 1)).symm
    have hdiv := div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left ih hA1) (mul_le_mul_of_nonneg_left hθ ha1)) hA2.le
    have hratio : (acgACum L μ (k + 1) + acgA L μ (k + 1)) / acgACum L μ (k + 2) = 1 := by
      rw [hsum, div_self hA2.ne']
    rw [acgTheta_succ_apply]
    linear_combination hdiv + TauCeti.compositeObj g h u * hratio

omit [CompleteSpace H] in
private lemma acg_agg_quad_eq_of_params {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) (u : H) :
    acgACum L μ j * acgTheta g grad_g h L μ x₀ j u + ‖u - x₀‖ ^ 2 / 2 =
      acgACum L μ j * acgTheta g grad_g h L μ x₀ j (acgX g grad_g h L μ x₀ j) +
        ‖acgX g grad_g h L μ x₀ j - x₀‖ ^ 2 / 2 +
        acgTau L μ j / 2 * ‖u - acgX g grad_g h L μ x₀ j‖ ^ 2 := by
  induction j generalizing u with
  | zero => simp; ring
  | succ k ih =>
    set x := acgX g grad_g h L μ x₀
    set tx := acgTildeX g grad_g h L μ x₀
    set ty := acgTildeY g grad_g h L μ x₀
    set A_k := acgACum L μ k
    set a_k := acgA L μ k
    set A_n := acgACum L μ (k + 1)
    set τ_k := acgTau L μ k
    set τ_n := acgTau L μ (k + 1)
    set u_n := acgU g grad_g h L μ x₀ (k + 1)
    set C₀ := (acgGamma g grad_g h L μ x₀ k (ty (k + 1))).toReal -
      L * ‖ty (k + 1) - tx k‖ ^ 2
    have hAn : A_n ≠ 0 := (acgACum_succ_pos hL hμ k).ne'
    have hτn : τ_n ≠ 0 := (acgTau_pos hL hμ (k + 1)).ne'
    have hsplit (w : H) :
        A_n * acgTheta g grad_g h L μ x₀ (k + 1) w + ‖w - x₀‖ ^ 2 / 2 =
          (A_k * acgTheta g grad_g h L μ x₀ k (x k) + ‖x k - x₀‖ ^ 2 / 2 + a_k * C₀) +
          (τ_k / 2 * ‖w - x k‖ ^ 2 + a_k * ⟪u_n, w - ty (k + 1)⟫ +
            (μ * a_k) / 2 * ‖w - ty (k + 1)‖ ^ 2) := by
      have hih := ih w
      rw [acgTheta_succ_apply, mul_div_cancel₀ _ hAn, acgThetaStep_apply]
      dsimp only [A_k, a_k, A_n, τ_k, u_n, C₀, x, tx, ty] at hih ⊢; linarith
    have hstat : τ_k • (x (k + 1) - x k) + a_k • u_n + (μ * a_k) • (x (k + 1) - ty (k + 1)) =
        0 := by
      have hnext := congrArg (τ_n • ·) (acgX_succ_eq g grad_g h hL hμ x₀ k)
      rw [smul_inv_smul₀ hτn] at hnext
      calc τ_k • (x (k + 1) - x k) + a_k • u_n + (μ * a_k) • (x (k + 1) - ty (k + 1))
          = (τ_k + μ * a_k) • x (k + 1) - (τ_k • x k - a_k • u_n + (μ * a_k) • ty (k + 1)) :=
              by module
        _ = 0 := by rw [← acgTau_succ L μ k, ← hnext, sub_self]
    have hnorm_id (p : H) :
        ‖u - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2 =
          ‖u - x (k + 1)‖ ^ 2 + 2 * ⟪x (k + 1) - p, u - x (k + 1)⟫ := by
      rw [show u - p = (x (k + 1) - p) + (u - x (k + 1)) by abel, norm_add_sq_real]; ring
    have hlin_zero :
        τ_k * ⟪x (k + 1) - x k, u - x (k + 1)⟫ + a_k * ⟪u_n, u - x (k + 1)⟫ +
          (μ * a_k) * ⟪x (k + 1) - ty (k + 1), u - x (k + 1)⟫ = 0 := by
      simpa only [inner_zero_left, inner_add_left, real_inner_smul_left] using
        congrArg (fun z : H ↦ ⟪z, u - x (k + 1)⟫) hstat
    have hdiff :
        (τ_k / 2 * ‖u - x k‖ ^ 2 + a_k * ⟪u_n, u - ty (k + 1)⟫ +
          (μ * a_k) / 2 * ‖u - ty (k + 1)‖ ^ 2) -
        (τ_k / 2 * ‖x (k + 1) - x k‖ ^ 2 + a_k * ⟪u_n, x (k + 1) - ty (k + 1)⟫ +
          (μ * a_k) / 2 * ‖x (k + 1) - ty (k + 1)‖ ^ 2) =
        τ_n / 2 * ‖u - x (k + 1)‖ ^ 2 := by
      have hid2 : ⟪u_n, u - ty (k + 1)⟫ - ⟪u_n, x (k + 1) - ty (k + 1)⟫ =
          ⟪u_n, u - x (k + 1)⟫ := by
        rw [← inner_sub_right,
          show (u - ty (k + 1)) - (x (k + 1) - ty (k + 1)) = u - x (k + 1) by abel]
      calc _ = τ_k / 2 * (‖u - x k‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2) +
              a_k * (⟪u_n, u - ty (k + 1)⟫ - ⟪u_n, x (k + 1) - ty (k + 1)⟫) +
              (μ * a_k) / 2 * (‖u - ty (k + 1)‖ ^ 2 - ‖x (k + 1) - ty (k + 1)‖ ^ 2) := by ring
        _ = (τ_k + μ * a_k) / 2 * ‖u - x (k + 1)‖ ^ 2 +
              (τ_k * ⟪x (k + 1) - x k, u - x (k + 1)⟫ + a_k * ⟪u_n, u - x (k + 1)⟫ +
                (μ * a_k) * ⟪x (k + 1) - ty (k + 1), u - x (k + 1)⟫) := by
              rw [hnorm_id (x k), hnorm_id (ty (k + 1)), hid2]; ring
        _ = τ_n / 2 * ‖u - x (k + 1)‖ ^ 2 := by
              rw [hlin_zero, add_zero, ← acgTau_succ L μ k]
    linarith [hsplit u, hsplit (x (k + 1)), hdiff]

private lemma acg_induction_le_succ {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (x₀ : H) (m : ℕ) (u : H) :
    acgACum L μ (m + 1) * TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ (m + 1)) ≤
      acgACum L μ (m + 1) * acgTheta g grad_g h L μ x₀ (m + 1) u + ‖u - x₀‖ ^ 2 / 2 := by
  induction m generalizing u with
  | zero =>
    have hstep := acgStep_isFloraStep_of_params hh hL hμ hg_sc hg_lip x₀ 0
    have hml := flora_min_linearization_le (by positivity : (0 : ℝ) < (2 * L)⁻¹) hstep u
    have hcoeff : (2 * (2 * L)⁻¹)⁻¹ = L := by field_simp [hL.ne']
    rw [hcoeff, ← acgU_succ_eq_floraU] at hml
    have htx0 : acgTildeX g grad_g h L μ x₀ 0 = x₀ := by
      rw [acgTildeX_eq_floraTildeX g grad_g h hL μ x₀ 0,
        floraTildeX_zero (by positivity), acgX_zero]
    have hrem₁ :
        0 ≤ (1 - 1 / 2) / (2 * (2 * L)⁻¹) *
          ‖acgTildeY g grad_g h L μ x₀ 1 - x₀‖ ^ 2 := by positivity
    have hrem₂ : 0 ≤ μ / 2 * ‖u - acgTildeY g grad_g h L μ x₀ 1‖ ^ 2 := by positivity
    have hy1_le : TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ 1) ≤
        (TauCeti.erealCompositeObj g h (acgTildeY g grad_g h L μ x₀ 1)).toReal := by
      rw [← EReal.toReal_coe (TauCeti.compositeObj g h _),
        ← TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _)
          (acgY_succ_dom hh hL hμ x₀ 0)]
      exact EReal.toReal_le_toReal (acgY_succ_le_acgTildeY g grad_g h L μ x₀ 0)
        (TauCeti.erealCompositeObj_ne_bot hh.ne_bot _)
        (TauCeti.erealCompositeObj_eq_top_iff.not.2 (acgTildeY_succ_dom hh hL hμ x₀ 0))
    have hA1 : acgACum L μ 1 = (2 * L)⁻¹ := by
      rw [acgACum_succ, acgACum_zero, zero_add, acgA_eq_floraBStep hL,
        floraBStep_zero (by positivity)]
    have hΘ1 : acgTheta g grad_g h L μ x₀ 1 u = acgThetaStep g grad_g h L μ x₀ 0 u := by
      rw [acgTheta_succ_apply, acgACum_zero, zero_mul, zero_add, acgACum_succ, acgACum_zero,
        zero_add, mul_div_cancel_left₀ _ (acgA_pos hL hμ 0).ne']
    have hlin_u : TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ 1) ≤
        acgTheta g grad_g h L μ x₀ 1 u + L * ‖u - x₀‖ ^ 2 := by
      rw [hΘ1, acgThetaStep_apply]
      rw [zero_add] at hml ⊢
      rw [htx0] at hml ⊢
      linarith
    calc acgACum L μ 1 * TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ 1)
        ≤ acgACum L μ 1 * (acgTheta g grad_g h L μ x₀ 1 u + L * ‖u - x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlin_u (acgACum_nonneg hL hμ 1)
      _ = acgACum L μ 1 * acgTheta g grad_g h L μ x₀ 1 u + ‖u - x₀‖ ^ 2 / 2 := by
          rw [mul_add]
          congr 1
          rw [hA1]
          field_simp [hL.ne']
  | succ m ih =>
    set A_k := acgACum L μ (m + 1)
    set a_k := acgA L μ (m + 1)
    set A_next := acgACum L μ (m + 2)
    set τ_k := acgTau L μ (m + 1)
    set y := acgY g grad_g h L μ x₀
    set x := acgX g grad_g h L μ x₀
    set tx := acgTildeX g grad_g h L μ x₀
    set ty := acgTildeY g grad_g h L μ x₀
    set Θ := acgTheta g grad_g h L μ x₀
    set θ := acgThetaStep g grad_g h L μ x₀
    have hAk_nn : 0 ≤ A_k := acgACum_nonneg hL hμ (m + 1)
    have hak_pos : 0 < a_k := acgA_pos hL hμ (m + 1)
    have hAnext_pos : 0 < A_next := acgACum_succ_pos hL hμ (m + 1)
    have hAnext_ne : A_next ≠ 0 := hAnext_pos.ne'
    have hsum_A : A_k + a_k = A_next := (acgACum_succ L μ (m + 1)).symm
    have hyk_dom : h (y (m + 1)) ≠ ⊤ := acgY_succ_dom hh hL hμ x₀ m
    have hih := ih (x (m + 1))
    have hquad_k := acg_agg_quad_eq_of_params (g := g) (grad_g := grad_g) (h := h) hL hμ x₀
      (m + 1) u
    have hθ_yk : θ (m + 1) (y (m + 1)) ≤ TauCeti.compositeObj g h (y (m + 1)) :=
      acgThetaStep_le_of_params hh hL hμ hg_sc hg_lip x₀ (m + 1) hyk_dom
    let tu : H := (a_k / A_next) • u + (A_k / A_next) • y (m + 1)
    have hθ_conv : ConvexOn ℝ univ (θ (m + 1)) :=
      strongConvexOn_zero.1 ((strongConvexOn_acgThetaStep g grad_g h hL μ x₀ (m + 1)).mono hμ)
    have hconv_tu : A_next * θ (m + 1) tu ≤ a_k * θ (m + 1) u + A_k * θ (m + 1) (y (m + 1)) := by
      have hc : θ (m + 1) tu ≤
          (a_k / A_next) * θ (m + 1) u + (A_k / A_next) * θ (m + 1) (y (m + 1)) := by
        have hsum1 : a_k / A_next + A_k / A_next = 1 := by field_simp [hAnext_ne]; linarith
        simpa only [smul_eq_mul] using
          hθ_conv.2 (mem_univ u) (mem_univ (y (m + 1))) (div_nonneg hak_pos.le hAnext_pos.le)
            (div_nonneg hAk_nn hAnext_pos.le) hsum1
      calc A_next * θ (m + 1) tu
          ≤ A_next * ((a_k / A_next) * θ (m + 1) u + (A_k / A_next) * θ (m + 1) (y (m + 1))) :=
            mul_le_mul_of_nonneg_left hc hAnext_pos.le
        _ = a_k * θ (m + 1) u + A_k * θ (m + 1) (y (m + 1)) := by
            field_simp [hAnext_ne]
    have hdiff_tu : tx (m + 1) - tu = (a_k / A_next) • (x (m + 1) - u) := by
      dsimp only [tx, tu, A_k, a_k, A_next, x, y]
      rw [acgTildeX_def, acgMix_def]
      module
    have hnorm_tu : ‖tu - tx (m + 1)‖ ^ 2 = (a_k / A_next) ^ 2 * ‖u - x (m + 1)‖ ^ 2 := by
      rw [norm_sub_rev, hdiff_tu, norm_smul,
        Real.norm_of_nonneg (div_nonneg hak_pos.le hAnext_pos.le), mul_pow, norm_sub_rev]
    have hquad_coeff : A_next * L * ‖tu - tx (m + 1)‖ ^ 2 = τ_k / 2 * ‖u - x (m + 1)‖ ^ 2 := by
      rw [hnorm_tu]
      have hsq : 2 * L * a_k ^ 2 = A_next * τ_k := two_mul_L_mul_acgA_sq hL hμ (m + 1)
      calc A_next * L * ((a_k / A_next) ^ 2 * ‖u - x (m + 1)‖ ^ 2)
          = ((2 * L * a_k ^ 2) / (2 * A_next)) * ‖u - x (m + 1)‖ ^ 2 := by
              field_simp [hAnext_ne]
        _ = (A_next * τ_k / (2 * A_next)) * ‖u - x (m + 1)‖ ^ 2 := by rw [hsq]
        _ = τ_k / 2 * ‖u - x (m + 1)‖ ^ 2 := by field_simp [hAnext_ne]
    have hstep := acgStep_isFloraStep_of_params hh hL hμ hg_sc hg_lip x₀ (m + 1)
    have hml := flora_min_linearization_le (by positivity : (0 : ℝ) < (2 * L)⁻¹) hstep tu
    have hcoeff : (2 * (2 * L)⁻¹)⁻¹ = L := by field_simp [hL.ne']
    rw [hcoeff, ← acgU_succ_eq_floraU] at hml
    have hrem₁ :
        0 ≤ (1 - 1 / 2) / (2 * (2 * L)⁻¹) * ‖ty (m + 2) - tx (m + 1)‖ ^ 2 := by positivity
    have hrem₂ : 0 ≤ μ / 2 * ‖tu - ty (m + 2)‖ ^ 2 := by positivity
    have hy_succ_le : TauCeti.compositeObj g h (y (m + 2)) ≤
        (TauCeti.erealCompositeObj g h (ty (m + 2))).toReal := by
      rw [← EReal.toReal_coe (TauCeti.compositeObj g h _),
        ← TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _)
          (acgY_succ_dom hh hL hμ x₀ (m + 1))]
      exact EReal.toReal_le_toReal (acgY_succ_le_acgTildeY g grad_g h L μ x₀ (m + 1))
        (TauCeti.erealCompositeObj_ne_bot hh.ne_bot _)
        (TauCeti.erealCompositeObj_eq_top_iff.not.2 (acgTildeY_succ_dom hh hL hμ x₀ (m + 1)))
    have hstep_lin : TauCeti.compositeObj g h (y (m + 2)) ≤
        θ (m + 1) tu + L * ‖tu - tx (m + 1)‖ ^ 2 := by
      dsimp only [θ, y, ty, tx] at hy_succ_le hrem₁ hrem₂ ⊢
      rw [acgThetaStep_apply]
      rw [show (m + 1) + 1 = m + 2 from rfl] at hml ⊢
      linarith
    have hstep_mul : A_next * TauCeti.compositeObj g h (y (m + 2)) ≤
        A_next * θ (m + 1) tu + A_next * L * ‖tu - tx (m + 1)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hstep_lin hAnext_pos.le).trans_eq (by ring)
    have hΘ_split : A_next * Θ (m + 2) u = A_k * Θ (m + 1) u + a_k * θ (m + 1) u := by
      dsimp only [Θ, θ, A_next, A_k, a_k]
      rw [acgTheta_succ_apply, mul_div_cancel₀ _ hAnext_ne]
    have hAk_θ : A_k * θ (m + 1) (y (m + 1)) ≤ A_k * TauCeti.compositeObj g h (y (m + 1)) :=
      mul_le_mul_of_nonneg_left hθ_yk hAk_nn
    dsimp only [A_k, a_k, A_next, τ_k, y, x, Θ] at hih hquad_k hAk_θ hconv_tu hquad_coeff
    dsimp only [A_k, a_k, A_next, τ_k, y, x, Θ] at hstep_mul hΘ_split ⊢
    rw [show (m + 1) + 1 = m + 2 from rfl]
    linarith

private lemma acg_psi_sub_aggTheta_min_le_of_pos {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} {x₀ hatX : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 < μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    {j : ℕ} (hj : 1 ≤ j) (hA : 3 / μ ≤ acgACum L μ j)
    (hhatX : ∀ u : H, acgTheta g grad_g h L μ x₀ j hatX ≤ acgTheta g grad_g h L μ x₀ j u) :
    TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ j) -
        acgTheta g grad_g h L μ x₀ j hatX ≤
      μ / (μ * acgACum L μ j - 2) * ‖acgY g grad_g h L μ x₀ j - x₀‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  set A := acgACum L μ (m + 1)
  set y := acgY g grad_g h L μ x₀ (m + 1)
  set Θ := acgTheta g grad_g h L μ x₀ (m + 1)
  have hA_pos : 0 < A := acgACum_succ_pos hL hμ.le m
  have h3_le : 3 ≤ μ * A := by linarith [(div_le_iff₀ hμ).1 hA]
  have hdenom_pos : 0 < μ * A - 2 := by linarith
  have hind_div : TauCeti.compositeObj g h y ≤ Θ hatX + ‖hatX - x₀‖ ^ 2 / (2 * A) := by
    have hdiv := div_le_div_of_nonneg_right
      (acg_induction_le_succ hh hL hμ.le hg_sc hg_lip x₀ m hatX) hA_pos.le
    calc TauCeti.compositeObj g h y
        = A * TauCeti.compositeObj g h y / A := (mul_div_cancel_left₀ _ hA_pos.ne').symm
      _ ≤ (A * Θ hatX + ‖hatX - x₀‖ ^ 2 / 2) / A := hdiv
      _ = Θ hatX + ‖hatX - x₀‖ ^ 2 / (2 * A) := by field_simp [hA_pos.ne']
  have hquad_y : μ / 2 * ‖y - hatX‖ ^ 2 ≤ Θ y - Θ hatX :=
    (strongConvexOn_acgTheta_succ g grad_g h hL hμ.le x₀ m).half_mul_norm_sub_sq_le_of_isMin
      (fun u _ ↦ hhatX u) y
  have hΘ_y_le : Θ y ≤ TauCeti.compositeObj g h y :=
    acgTheta_succ_le_of_params hh hL hμ.le hg_sc hg_lip x₀ m (acgY_succ_dom hh hL hμ.le x₀ m)
  have hdiff_sq : μ * A * ‖y - hatX‖ ^ 2 ≤ ‖hatX - x₀‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : μ / 2 * ‖y - hatX‖ ^ 2 ≤ ‖hatX - x₀‖ ^ 2 / (2 * A))
      (by positivity : (0 : ℝ) ≤ 2 * A)
    calc μ * A * ‖y - hatX‖ ^ 2 = 2 * A * (μ / 2 * ‖y - hatX‖ ^ 2) := by ring
      _ ≤ 2 * A * (‖hatX - x₀‖ ^ 2 / (2 * A)) := hm
      _ = ‖hatX - x₀‖ ^ 2 := by field_simp [hA_pos.ne']
  have htri : ‖hatX - x₀‖ ≤ ‖y - hatX‖ + ‖y - x₀‖ := by
    calc ‖hatX - x₀‖ = ‖(hatX - y) + (y - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖hatX - y‖ + ‖y - x₀‖ := norm_add_le _ _
      _ = ‖y - hatX‖ + ‖y - x₀‖ := by rw [norm_sub_rev]
  have hsq_tri : ‖hatX - x₀‖ ^ 2 ≤ 2 * (‖y - hatX‖ ^ 2 + ‖y - x₀‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖y - hatX‖ - ‖y - x₀‖)]
  have hmul_tri : (μ * A - 2) * ‖hatX - x₀‖ ^ 2 ≤ 2 * (μ * A) * ‖y - x₀‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsq_tri (by positivity : (0 : ℝ) ≤ μ * A)
    nlinarith
  have hnorm_bound : ‖hatX - x₀‖ ^ 2 / (2 * A) ≤ μ / (μ * A - 2) * ‖y - x₀‖ ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hmul_tri
      (by positivity : (0 : ℝ) ≤ 2 * A * (μ * A - 2))
    calc ‖hatX - x₀‖ ^ 2 / (2 * A)
        = (μ * A - 2) * ‖hatX - x₀‖ ^ 2 / ((μ * A - 2) * (2 * A)) :=
          (mul_div_mul_left _ _ hdenom_pos.ne').symm
      _ = (μ * A - 2) * ‖hatX - x₀‖ ^ 2 / (2 * A * (μ * A - 2)) := by ring
      _ ≤ 2 * (μ * A) * ‖y - x₀‖ ^ 2 / (2 * A * (μ * A - 2)) := hdiv
      _ = (2 * A) * (μ * ‖y - x₀‖ ^ 2) / ((2 * A) * (μ * A - 2)) := by ring
      _ = μ / (μ * A - 2) * ‖y - x₀‖ ^ 2 := by
          rw [mul_div_mul_left _ _ (by positivity : 2 * A ≠ 0)]; ring
  linarith

private lemma acg_psi_sub_aggTheta_at_x_le_of_pos {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 < μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    {j : ℕ} (hj : 1 ≤ j) (hA : 3 / μ ≤ acgACum L μ j) :
    TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ j) -
        acgTheta g grad_g h L μ x₀ j (acgX g grad_g h L μ x₀ j) ≤
      μ / (μ * acgACum L μ j - 2) * ‖acgY g grad_g h L μ x₀ j - x₀‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨hatX, hmin, _⟩ := exists_isMinOn_acgTheta_succ g grad_g h hL hμ x₀ m
  linarith [acg_psi_sub_aggTheta_min_le_of_pos hh hL hμ hg_sc hg_lip hj hA hmin,
    hmin (acgX g grad_g h L μ x₀ (m + 1))]

private lemma acgS_norm_le_of_pos {g : H → ℝ} {grad_g : H → H} {h : H → EReal}
    {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 < μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    {j : ℕ} (hj : 1 ≤ j) (hA : 3 / μ ≤ acgACum L μ j) :
    ‖acgS g grad_g h L μ x₀ j‖ ≤
      3 * ‖acgY g grad_g h L μ x₀ j - x₀‖ / (2 * acgACum L μ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  set A := acgACum L μ (m + 1)
  set y := acgY g grad_g h L μ x₀ (m + 1)
  set x := acgX g grad_g h L μ x₀ (m + 1)
  set Θ := acgTheta g grad_g h L μ x₀ (m + 1)
  have hA_pos : 0 < A := acgACum_succ_pos hL hμ.le m
  have h3_le : 3 ≤ μ * A := by linarith [(div_le_iff₀ hμ).1 hA]
  have h4_le_τ : 4 ≤ acgTau L μ (m + 1) := by rw [acgTau_eq]; linarith
  have hind := acg_induction_le_succ hh hL hμ.le hg_sc hg_lip x₀ m x
  have hquad := acg_agg_quad_eq_of_params (g := g) (grad_g := grad_g) (h := h) hL hμ.le x₀
    (m + 1) y
  have hAΘ_le : A * Θ y ≤ A * TauCeti.compositeObj g h y :=
    mul_le_mul_of_nonneg_left
      (acgTheta_succ_le_of_params hh hL hμ.le hg_sc hg_lip x₀ m (acgY_succ_dom hh hL hμ.le x₀ m))
      hA_pos.le
  have hτ_sq : acgTau L μ (m + 1) * ‖y - x‖ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by linarith
  have h2_norm : 2 * ‖y - x‖ ≤ ‖y - x₀‖ := by
    have hsqrt := Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg ‖y - x‖] : (2 * ‖y - x‖) ^ 2 ≤ ‖y - x₀‖ ^ 2)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hx0_sub : ‖x₀ - x‖ ≤ 3 / 2 * ‖y - x₀‖ := by
    have htri : ‖x₀ - x‖ ≤ ‖y - x‖ + ‖y - x₀‖ := by
      calc ‖x₀ - x‖ = ‖(y - x) - (y - x₀)‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖y - x₀‖ := norm_sub_le _ _
    linarith
  rw [acgS_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)]
  calc A⁻¹ * ‖x₀ - x‖ ≤ A⁻¹ * (3 / 2 * ‖y - x₀‖) :=
        mul_le_mul_of_nonneg_left hx0_sub (inv_nonneg.2 hA_pos.le)
    _ = 3 * ‖y - x₀‖ / (2 * A) := by ring

private lemma two_mul_div_two_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  simpa only [add_comm 2 u] using Real.le_log_one_add_of_nonneg hu

private lemma div_two_add_le_log_one_add_half {s : ℝ} (hs : 0 ≤ s) :
    s / (2 + s) ≤ Real.log (1 + s / 2) := by
  have h1 : 0 < 1 + s / 2 := by positivity
  have h2 : (2 + s) ≠ 0 := by positivity
  have hle := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [Real.log_inv] at hle
  have hid : 1 - (1 + s / 2)⁻¹ = s / (2 + s) := by field_simp [h1.ne', h2]; ring
  linarith

private lemma five_mul_div_le_acgACum_of_ge_innerBound {L_f μ_f lam σ : ℝ}
    (hLf_pos : 0 < L_f) (hμ_f : 0 ≤ μ_f) (hLf_ge : 2 * μ_f ≤ L_f)
    (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    {j : ℕ} (hj : restartedAcgInnerBound L_f μ_f lam σ ≤ j) :
    5 * lam / σ ≤ acgACum (L_f - μ_f) (μ_f + lam⁻¹) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
    rw [restartedAcgInnerBound_def] at hj
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) ((Nat.le_add_right 1 _).trans hj)))
  set L := L_f - μ_f
  set μ := μ_f + lam⁻¹
  have hL : 0 < L := by dsimp only [L]; linarith
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hL) hlam_ge
  have hμ : 0 < μ := add_pos_of_nonneg_of_pos hμ_f (inv_pos.2 hlam)
  have hlamL : 1 ≤ lam * L := by
    calc (1 : ℝ) = L⁻¹ * L := (inv_mul_cancel₀ hL.ne').symm
      _ ≤ lam * L := mul_le_mul_of_nonneg_right hlam_ge hL.le
  have hM_gt_one : 1 < 10 * σ⁻¹ * lam * L := by
    have hσinv : 1 < σ⁻¹ := (one_lt_inv₀ hσ_pos).2 hσ_lt
    nlinarith
  have hm_ge : min (2 * Real.sqrt (10 * σ⁻¹ * lam * L))
      ((1 / 4 + Real.sqrt (2 * lam * L / (1 + lam * μ_f))) *
        Real.log (10 * σ⁻¹ * lam * L)) ≤ (m : ℝ) := by
    rw [restartedAcgInnerBound_def] at hj
    have hj' : 1 + ⌈min (2 * Real.sqrt (10 * σ⁻¹ * lam * L))
        ((1 / 4 + Real.sqrt (2 * lam * L / (1 + lam * μ_f))) *
          Real.log (10 * σ⁻¹ * lam * L))⌉₊ ≤ 1 + m := by
      dsimp only [L] at hj ⊢; rw [Nat.succ_eq_add_one, add_comm m 1] at hj; exact hj
    exact Nat.ceil_le.1 (Nat.le_of_add_le_add_left hj')
  have h5_le_pow_or :
      5 * lam / σ ≤
        (2 * L)⁻¹ * max (((m : ℝ) + 1) ^ 2 / 4) ((1 + Real.sqrt (μ / (2 * L)) / 2) ^ (2 * m)) := by
    rcases min_le_iff.1 hm_ge with hq | he
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      have hsq : 4 * (10 * σ⁻¹ * lam * L) ≤ (m : ℝ) ^ 2 := by
        have h1 : (2 * Real.sqrt (10 * σ⁻¹ * lam * L)) ^ 2 ≤ (m : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        linarith
      have hm1 : 40 * σ⁻¹ * lam * L ≤ ((m : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ m by positivity]
      calc 5 * lam / σ = (2 * L)⁻¹ * ((40 * σ⁻¹ * lam * L) / 4) := by
            field_simp [hL.ne', hσ_pos.ne']; ring
        _ ≤ (2 * L)⁻¹ * (((m : ℝ) + 1) ^ 2 / 4) := by gcongr
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      set u := Real.sqrt (μ / (2 * L)) / 2
      have hu_pos : 0 < u := div_pos (Real.sqrt_pos.2 (div_pos hμ (by positivity))) (by norm_num)
      have h2u_eq : (2 * u)⁻¹ = Real.sqrt (2 * lam * L / (1 + lam * μ_f)) := by
        have hsq : ((2 * u)⁻¹) ^ 2 = 2 * lam * L / (1 + lam * μ_f) := by
          dsimp only [u]
          rw [mul_div_cancel₀ _ (by norm_num), inv_pow, Real.sq_sqrt (by positivity)]
          dsimp only [μ]; field_simp [hlam.ne', hL.ne']; ring
        rw [← Real.sqrt_sq (inv_nonneg.2 (by positivity : 0 ≤ 2 * u)), hsq]
      have hcoeff_eq : (2 + u) / (4 * u) = 1 / 4 + Real.sqrt (2 * lam * L / (1 + lam * μ_f)) := by
        rw [← h2u_eq]; field_simp [hu_pos.ne']; ring
      have hlog_le : Real.log (10 * σ⁻¹ * lam * L) ≤ Real.log ((1 + u) ^ (2 * m)) := by
        have h1 : Real.log (10 * σ⁻¹ * lam * L) ≤ 2 * (m : ℝ) * (2 * u / (2 + u)) := by
          rw [← hcoeff_eq] at he
          calc Real.log (10 * σ⁻¹ * lam * L)
              ≤ (m : ℝ) * (4 * u / (2 + u)) := by
                have hm' := mul_le_mul_of_nonneg_right he (show 0 ≤ 4 * u / (2 + u) by positivity)
                calc Real.log (10 * σ⁻¹ * lam * L)
                    = ((2 + u) / (4 * u) * Real.log (10 * σ⁻¹ * lam * L)) *
                        (4 * u / (2 + u)) := by
                      field_simp [hu_pos.ne', (by positivity : 2 + u ≠ 0)]
                  _ ≤ (m : ℝ) * (4 * u / (2 + u)) := hm'
            _ = 2 * (m : ℝ) * (2 * u / (2 + u)) := by ring
        calc Real.log (10 * σ⁻¹ * lam * L)
            ≤ 2 * (m : ℝ) * (2 * u / (2 + u)) := h1
          _ ≤ 2 * (m : ℝ) * Real.log (1 + u) :=
              mul_le_mul_of_nonneg_left (two_mul_div_two_add_le_log_one_add hu_pos.le)
                (by positivity)
          _ = Real.log ((1 + u) ^ (2 * m)) := by
              rw [Real.log_pow, Nat.cast_mul]; ring_nf
      have hM_le : 10 * σ⁻¹ * lam * L ≤ (1 + u) ^ (2 * m) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog_le
      calc 5 * lam / σ = (2 * L)⁻¹ * (10 * σ⁻¹ * lam * L) := by
            field_simp [hL.ne', hσ_pos.ne']; ring
        _ ≤ (2 * L)⁻¹ * (1 + u) ^ (2 * m) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
  exact h5_le_pow_or.trans (acgACum_ge_max hL hμ.le m)

private lemma restartedAcg_innerStop_of_ge_innerBound_any_tv {f : H → ℝ} {grad_f : H → H}
    {h : H → EReal} {L_f μ_f lam σ : ℝ} {tv : H} {j : ℕ}
    (hh : IsClosedProperConvex h) (hLf_pos : 0 < L_f) (hμ_f : 0 ≤ μ_f)
    (hLf_ge : 2 * μ_f ≤ L_f) (hf_sc : StrongConvexOn univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam)
    (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hj : restartedAcgInnerBound L_f μ_f lam σ ≤ j) :
    restartedAcgInnerStop f grad_f h L_f μ_f lam σ tv j := by
  set L := L_f - μ_f
  set μ := μ_f + lam⁻¹
  have hL : 0 < L := by dsimp only [L]; linarith
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hL) hlam_ge
  have hμ : 0 < μ := add_pos_of_nonneg_of_pos hμ_f (inv_pos.2 hlam)
  have hj1 : 1 ≤ j := le_trans (by rw [restartedAcgInnerBound_def]; omega) hj
  have h5_le : 5 * lam / σ ≤ acgACum L μ j :=
    five_mul_div_le_acgACum_of_ge_innerBound hLf_pos hμ_f hLf_ge hlam_ge hσ_pos hσ_lt hj
  have h3_le : 3 / μ ≤ acgACum L μ j := by
    have hlam_le_μ : lam⁻¹ ≤ μ := by dsimp only [μ]; linarith
    have h3_lam : 3 / μ ≤ 3 * lam := by
      calc 3 / μ ≤ 3 / lam⁻¹ := div_le_div_of_nonneg_left (by norm_num) (inv_pos.2 hlam) hlam_le_μ
        _ = 3 * lam := by rw [div_inv_eq_mul]
    have h3_5 : 3 * lam ≤ 5 * lam / σ := by
      calc 3 * lam ≤ 5 * lam := by linarith
        _ ≤ 5 * lam / σ := (le_div_iff₀ hσ_pos).2 (by nlinarith)
    exact h3_lam.trans (h3_5.trans h5_le)
  set g := restartedAcgSubSmooth f lam tv
  set grad_g := restartedAcgSubGrad grad_f lam tv
  have hg_sc : StrongConvexOn univ μ g := strongConvexOn_restartedAcgSubSmooth tv hf_sc
  have hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g :=
    hasLipschitzGrad_restartedAcgSubSmooth tv hf_lip hlam.le
  have hs_bound := acgS_norm_le_of_pos (x₀ := tv) hh hL hμ hg_sc hg_lip hj1 h3_le
  have hgap_bound := acg_psi_sub_aggTheta_at_x_le_of_pos (x₀ := tv) hh hL hμ hg_sc hg_lip hj1 h3_le
  set A_j := acgACum L μ j
  set y_j := acgY g grad_g h L μ tv j
  set x_j := acgX g grad_g h L μ tv j
  set s_j := acgS g grad_g h L μ tv j
  have hA_pos : 0 < A_j := acgACum_pos_of_pos hL hμ.le hj1
  have h5_inv : 5 / σ ≤ A_j * lam⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right h5_le (inv_pos.2 hlam).le
    rwa [div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hlam.ne', mul_one] at h1
  have hA_lam_sub_pos : 0 < A_j * lam⁻¹ - 2 := by
    have : 5 < 5 / σ := (lt_div_iff₀ hσ_pos).2 (by nlinarith)
    linarith
  have hs_sq_le : ‖lam • s_j‖ ^ 2 ≤ (9 / 100) * σ ^ 2 * ‖y_j - tv‖ ^ 2 := by
    have hnorm : ‖lam • s_j‖ ≤ (3 / 10) * σ * ‖y_j - tv‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      have hlam_div_A : lam / A_j ≤ σ / 5 := by
        rw [div_le_div_iff₀ hA_pos (by norm_num)]
        have h1 := mul_le_mul_of_nonneg_right h5_le hσ_pos.le
        rw [div_mul_cancel₀ _ hσ_pos.ne'] at h1
        linarith
      calc lam * ‖s_j‖ ≤ lam * (3 * ‖y_j - tv‖ / (2 * A_j)) :=
            mul_le_mul_of_nonneg_left hs_bound hlam.le
        _ = (3 / 2) * (lam / A_j) * ‖y_j - tv‖ := by ring
        _ ≤ (3 / 2) * (σ / 5) * ‖y_j - tv‖ := by gcongr
        _ = (3 / 10) * σ * ‖y_j - tv‖ := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith [show ((3 / 10 : ℝ) * σ * ‖y_j - tv‖) ^ 2 = (9 / 100) * σ ^ 2 * ‖y_j - tv‖ ^ 2 by
      ring]
  have hgap_coeff : 2 * lam * (μ / (μ * A_j - 2)) ≤ (2 / 3) * σ := by
    have hμA_pos : 0 < μ * A_j - 2 := by
      have hlam_le_μ : lam⁻¹ ≤ μ := by dsimp only [μ]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hlam_le_μ hA_pos.le]
    have hmono_mu : μ / (μ * A_j - 2) ≤ lam⁻¹ / (A_j * lam⁻¹ - 2) := by
      rw [div_le_div_iff₀ hμA_pos hA_lam_sub_pos]
      have hlam_le_μ : lam⁻¹ ≤ μ := by dsimp only [μ]; linarith
      nlinarith
    have h3_sig : 3 / σ ≤ A_j * lam⁻¹ - 2 := by
      have h2_sig : 2 ≤ 2 / σ := (le_div_iff₀ hσ_pos).2 (by nlinarith)
      linarith [show (5 : ℝ) / σ - 2 / σ = 3 / σ by ring]
    calc 2 * lam * (μ / (μ * A_j - 2))
        ≤ 2 * lam * (lam⁻¹ / (A_j * lam⁻¹ - 2)) :=
          mul_le_mul_of_nonneg_left hmono_mu (by positivity)
      _ = 2 / (A_j * lam⁻¹ - 2) := by field_simp [hlam.ne']
      _ ≤ 2 / (3 / σ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h3_sig
      _ = (2 / 3) * σ := by field_simp [hσ_pos.ne']
  have h2_gap_le : 2 * lam * (TauCeti.compositeObj g h y_j - acgTheta g grad_g h L μ tv j x_j) ≤
      (2 / 3) * σ * ‖y_j - tv‖ ^ 2 := by
    calc 2 * lam * (TauCeti.compositeObj g h y_j - acgTheta g grad_g h L μ tv j x_j)
        ≤ 2 * lam * (μ / (μ * A_j - 2) * ‖y_j - tv‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgap_bound (by positivity)
      _ = (2 * lam * (μ / (μ * A_j - 2))) * ‖y_j - tv‖ ^ 2 := by ring
      _ ≤ (2 / 3) * σ * ‖y_j - tv‖ ^ 2 := by gcongr
  have hσ_sq : σ ^ 2 ≤ σ := by nlinarith
  rw [restartedAcgInnerStop_iff]
  refine ⟨hj1, ?_⟩
  calc ‖lam • s_j‖ ^ 2 +
        2 * lam * (TauCeti.compositeObj g h y_j - acgTheta g grad_g h L μ tv j x_j)
      ≤ (9 / 100) * σ ^ 2 * ‖y_j - tv‖ ^ 2 + (2 / 3) * σ * ‖y_j - tv‖ ^ 2 :=
        add_le_add hs_sq_le h2_gap_le
    _ ≤ ((9 / 100) * σ + (2 / 3) * σ) * ‖y_j - tv‖ ^ 2 := by
        nlinarith [sq_nonneg ‖y_j - tv‖]
    _ ≤ σ * ‖y_j - tv‖ ^ 2 := by nlinarith [sq_nonneg ‖y_j - tv‖]

/-- Concrete recursive constructor producing an outer `K`-step prefix of Algorithm
`\ref{alg:restart}` executing `j_inner k = restartedAcgInnerBound L_f μ_f lam σ` inner ACG
iterations per outer step, starting from `w 0 = w₀` under `\label{assmp:csco}`, `h w₀ ≠ ⊤`,
`(L_f - μ_f)⁻¹ ≤ lam`, and `0 < σ < 1`. -/
theorem exists_restartedAcgPrefix_of_innerBound
    {f : H → ℝ} {grad_f : H → H} {h : H → EReal} {L_f μ_f lam σ : ℝ} {w₀ : H}
    (hh : IsClosedProperConvex h) (hf_sc : StrongConvexOn univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hLf_pos : 0 < L_f) (hμ_f : 0 ≤ μ_f) (hLf_ge : 2 * μ_f ≤ L_f)
    (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    (hw₀ : h w₀ ≠ ⊤) (K : ℕ) :
    ∃ v w tv : ℕ → H, w 0 = w₀ ∧
      IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv
        (fun _ ↦ restartedAcgInnerBound L_f μ_f lam σ) K := by
  let J := restartedAcgInnerBound L_f μ_f lam σ
  let vw : ℕ → H × H := Nat.rec (w₀, w₀) fun k p ↦
    let tv_k := floraTildeX μ_f lam k p.1 p.2
    let g := restartedAcgSubSmooth f lam tv_k
    let grad_g := restartedAcgSubGrad grad_f lam tv_k
    let L := L_f - μ_f
    let μ := μ_f + lam⁻¹
    let y_j := acgY g grad_g h L μ tv_k J
    let x_j := acgX g grad_g h L μ tv_k J
    let s_j := acgS g grad_g h L μ tv_k J
    let A_j := acgACum L μ J
    (restartedAcgNextV μ_f lam k p.1 x_j s_j A_j, restartedAcgNextW f h p.2 y_j)
  let v : ℕ → H := fun k ↦ (vw k).1
  let w : ℕ → H := fun k ↦ (vw k).2
  let tv : ℕ → H := fun k ↦ floraTildeX μ_f lam k (v k) (w k)
  have hL : 0 < L_f - μ_f := by linarith
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hL) hlam_ge
  refine ⟨v, w, tv, rfl, ?_⟩
  rw [isRestartedAcgPrefix_iff]
  refine ⟨hh, hf_sc, hf_lip, hLf_pos, hμ_f, hLf_ge, hlam, hσ_pos, hσ_lt, hw₀, rfl,
    fun k _ ↦ ?_⟩
  rw [isRestartedAcgStep_iff]
  exact ⟨rfl, restartedAcg_innerStop_of_ge_innerBound_any_tv hh hLf_pos hμ_f hLf_ge hf_sc hf_lip
    hlam_ge hσ_pos hσ_lt le_rfl, rfl, rfl⟩

end PrefixConstruction

/-! ### 3. Clean upper bounds on the inner ACG iteration bound -/

section InnerBoundEstimates

/-- Explicit `ℝ`-valued upper bounds on `restartedAcgInnerBound` in the general (`μ_f ≥ 0`)
setting (`\label{prop:inner_to_outer}`, `\eqref{eq:bound}`). -/
theorem restartedAcg_innerBound_strongConvex_le {L_f μ_f lam σ : ℝ}
    (hLf_pos : 0 < L_f) (hμ_f : 0 ≤ μ_f) (hLf_ge : 2 * μ_f ≤ L_f)
    (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) :
    (restartedAcgInnerBound L_f μ_f lam σ : ℝ) ≤
        2 + 2 * Real.sqrt (10 * σ⁻¹ * lam * (L_f - μ_f)) ∧
      (restartedAcgInnerBound L_f μ_f lam σ : ℝ) ≤
        2 + (1 / 4 + Real.sqrt (2 * lam * (L_f - μ_f))) *
          Real.log (max 1 (10 * σ⁻¹ * lam * (L_f - μ_f))) := by
  set L := L_f - μ_f
  have hL : 0 < L := by dsimp only [L]; linarith
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hL) hlam_ge
  have hlamL : 1 ≤ lam * L := by
    calc (1 : ℝ) = L⁻¹ * L := (inv_mul_cancel₀ hL.ne').symm
      _ ≤ lam * L := mul_le_mul_of_nonneg_right hlam_ge hL.le
  have hσinv : 1 < σ⁻¹ := (one_lt_inv₀ hσ_pos).2 hσ_lt
  have hM_ge : 1 ≤ 10 * σ⁻¹ * lam * L := by nlinarith
  have hmax : max 1 (10 * σ⁻¹ * lam * L) = 10 * σ⁻¹ * lam * L := max_eq_right hM_ge
  have hlog_nn : 0 ≤ Real.log (10 * σ⁻¹ * lam * L) := Real.log_nonneg hM_ge
  set A := 2 * Real.sqrt (10 * σ⁻¹ * lam * L)
  set B := (1 / 4 + Real.sqrt (2 * lam * L / (1 + lam * μ_f))) * Real.log (10 * σ⁻¹ * lam * L)
  have hAB_nn : 0 ≤ min A B := le_min (by positivity) (mul_nonneg (by positivity) hlog_nn)
  have hceil_lt : (Nat.ceil (min A B) : ℝ) < min A B + 1 := Nat.ceil_lt_add_one hAB_nn
  have hbound_le : (restartedAcgInnerBound L_f μ_f lam σ : ℝ) ≤ 2 + min A B := by
    rw [restartedAcgInnerBound_def, Nat.cast_add, Nat.cast_one]
    change 1 + (Nat.ceil (min A B) : ℝ) ≤ 2 + min A B
    linarith
  have hrad_le : 2 * lam * L / (1 + lam * μ_f) ≤ 2 * lam * L :=
    div_le_self (by positivity) (by linarith [mul_nonneg hlam.le hμ_f])
  have hB_le : B ≤ (1 / 4 + Real.sqrt (2 * lam * L)) * Real.log (max 1 (10 * σ⁻¹ * lam * L)) := by
    rw [hmax]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.sqrt_le_sqrt hrad_le)) hlog_nn
  exact ⟨hbound_le.trans (by linarith [min_le_left A B]),
    hbound_le.trans (by linarith [min_le_right A B, hB_le])⟩

/-- Explicit `ℝ`-valued upper bounds on `restartedAcgInnerBound` in the merely convex (`μ_f = 0`)
setting (`\label{prop:inner_to_outer}`, `\eqref{eq:bound}`). -/
theorem restartedAcg_innerBound_convex_le {L_f lam σ : ℝ}
    (hLf_pos : 0 < L_f) (hlam_ge : L_f⁻¹ ≤ lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) :
    (restartedAcgInnerBound L_f 0 lam σ : ℝ) ≤ 2 + 2 * Real.sqrt (10 * σ⁻¹ * lam * L_f) ∧
      (restartedAcgInnerBound L_f 0 lam σ : ℝ) ≤
        2 + (1 / 4 + Real.sqrt (2 * lam * L_f)) *
          Real.log (max 1 (10 * σ⁻¹ * lam * L_f)) := by
  simpa only [sub_zero] using
    restartedAcg_innerBound_strongConvex_le hLf_pos le_rfl (by linarith)
      (by simpa only [sub_zero] using hlam_ge) hσ_pos hσ_lt

end InnerBoundEstimates

/-! ### 4. Total ACG iteration complexity (`\label{thm:main}`(a)–(b)) -/

section TotalComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isEpsCompositeSol_of_outer_quad_bound
    {f : H → ℝ} {grad_f : H → H} {h : H → EReal} {L_f μ_f lam σ ε : ℝ}
    {v w tv : ℕ → H} {j_inner : ℕ → ℕ} {K : ℕ} {xStar : H}
    (hpref : IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K)
    (hxStar : ∀ u : H, TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h u)
    (hε : 0 < ε) (hK1 : 1 ≤ K) (hK_ge : ‖w 0 - xStar‖ * Real.sqrt (2 / (lam * ε)) ≤ (K : ℝ)) :
    IsEpsCompositeSol f h (TauCeti.compositeObj f h xStar) ε (w K) := by
  have hlam : 0 < lam := (isRestartedAcgPrefix_iff.1 hpref).2.2.2.2.2.2.1
  have hfp := isFloraPrefix_of_restartedAcgPrefix hpref
  have hwk_dom : h (w K) ≠ ⊤ :=
    TauCeti.erealCompositeObj_eq_top_iff.not.1 (hfp.apply_y_ne_top le_rfl)
  have hgap := (restartedAcg_obj_gap_le_of_prefix hpref hxStar hK1 le_rfl).trans (min_le_left _ _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hsq : ‖w 0 - xStar‖ ^ 2 * (2 / (lam * ε)) ≤ (K : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hK_ge 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hquad_le : 2 * ‖w 0 - xStar‖ ^ 2 / (lam * (K : ℝ) ^ 2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ lam * ε)
    have hlhs : ‖w 0 - xStar‖ ^ 2 * (2 / (lam * ε)) * (lam * ε) = 2 * ‖w 0 - xStar‖ ^ 2 := by
      field_simp [hlam.ne', hε.ne']
    linarith
  exact isEpsCompositeSol_iff.2 ⟨hε, hwk_dom, hgap.trans hquad_le⟩

private lemma branch_quad_total_bound {L_f μ_f lam σ ε R0 : ℝ} {j_inner : ℕ → ℕ} {K : ℕ}
    (hLf_pos : 0 < L_f) (hμ_f : 0 ≤ μ_f) (hLf_ge : 2 * μ_f ≤ L_f)
    (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hε : 0 < ε) (hR0_nn : 0 ≤ R0)
    (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam) (hlam_le : lam ≤ R0 ^ 2 / ε)
    (hj_le : ∀ k < K, j_inner k ≤ restartedAcgInnerBound L_f μ_f lam σ)
    (hK_le : (K : ℝ) ≤ (Nat.ceil (R0 * Real.sqrt (2 / (lam * ε))) : ℝ)) :
    ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
      6 * (R0 * Real.sqrt (L_f / ε)) *
        (1 + Real.log (max 1 (10 * σ⁻¹ * lam * (L_f - μ_f)))) := by
  set L := L_f - μ_f
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hL_le : L ≤ L_f := by dsimp only [L]; linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (inv_pos.2 hL_pos) hlam_ge
  have hR0_sq : lam * ε ≤ R0 ^ 2 := (le_div_iff₀ hε).1 hlam_le
  have hlam_inv_le : lam⁻¹ ≤ L_f := by
    have hLf_inv : L_f⁻¹ ≤ lam := (inv_anti₀ hL_pos hL_le).trans hlam_ge
    have h1 : 1 ≤ lam * L_f := by
      calc (1 : ℝ) = L_f⁻¹ * L_f := (inv_mul_cancel₀ hLf_pos.ne').symm
        _ ≤ lam * L_f := mul_le_mul_of_nonneg_right hLf_inv hLf_pos.le
    calc lam⁻¹ = lam⁻¹ * 1 := (mul_one _).symm
      _ ≤ lam⁻¹ * (lam * L_f) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L_f := by field_simp [hlam_pos.ne']
  set x := R0 * Real.sqrt (2 / (lam * ε))
  have hx_gt_one : 1 < x := by
    have h2 : 2 ≤ R0 ^ 2 * (2 / (lam * ε)) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos hlam_pos hε)]
      linarith
    have hsq : 1 ^ 2 < x ^ 2 := by
      dsimp only [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ x) hsq
  have hK_le_2x : (K : ℝ) ≤ 2 * x := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ x)
    linarith
  have hsum_le : ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
      (K : ℝ) * (restartedAcgInnerBound L_f μ_f lam σ : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ k ∈ Finset.range K, (j_inner k : ℝ)
        ≤ ∑ _k ∈ Finset.range K, (restartedAcgInnerBound L_f μ_f lam σ : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ Nat.cast_le.2 (hj_le k (Finset.mem_range.1 hk))
      _ = (K : ℝ) * (restartedAcgInnerBound L_f μ_f lam σ : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hinner :=
    (restartedAcg_innerBound_strongConvex_le hLf_pos hμ_f hLf_ge hlam_ge hσ_pos hσ_lt).2
  set M_log := Real.log (max 1 (10 * σ⁻¹ * lam * L))
  have hlog_nn : 0 ≤ M_log := Real.log_nonneg (le_max_left _ _)
  have hmul_inner : (K : ℝ) * (restartedAcgInnerBound L_f μ_f lam σ : ℝ) ≤
      (2 * x) * (2 + (1 / 4 + Real.sqrt (2 * lam * L)) * M_log) :=
    mul_le_mul hK_le_2x hinner (Nat.cast_nonneg _) (by positivity)
  set T := R0 * Real.sqrt (L_f / ε)
  have hT_nn : 0 ≤ T := by positivity
  have hx_le : x ≤ Real.sqrt 2 * T := by
    have h2_le : 2 / (lam * ε) ≤ 2 * (L_f / ε) := by
      have hdiv : 2 * lam⁻¹ / ε ≤ 2 * L_f / ε :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_inv_le (by norm_num)) hε.le
      calc 2 / (lam * ε) = 2 * lam⁻¹ / ε := by ring
        _ ≤ 2 * L_f / ε := hdiv
        _ = 2 * (L_f / ε) := by ring
    calc x = R0 * Real.sqrt (2 / (lam * ε)) := rfl
      _ ≤ R0 * Real.sqrt (2 * (L_f / ε)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2_le) hR0_nn
      _ = R0 * (Real.sqrt 2 * Real.sqrt (L_f / ε)) := by rw [Real.sqrt_mul zero_le_two]
      _ = Real.sqrt 2 * T := by dsimp only [T]; ring
  have hx_rad : x * Real.sqrt (2 * lam * L) ≤ 2 * T := by
    have hmul : Real.sqrt (2 / (lam * ε)) * Real.sqrt (2 * lam * L) = Real.sqrt (4 * (L / ε)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hlam_pos.ne', hε.ne']; ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hL_div : Real.sqrt (4 * (L / ε)) ≤ Real.sqrt (4 * (L_f / ε)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_le hε.le)
        (by norm_num))
    calc x * Real.sqrt (2 * lam * L)
        = R0 * (Real.sqrt (2 / (lam * ε)) * Real.sqrt (2 * lam * L)) := by dsimp only [x]; ring
      _ = R0 * Real.sqrt (4 * (L / ε)) := by rw [hmul]
      _ ≤ R0 * Real.sqrt (4 * (L_f / ε)) := mul_le_mul_of_nonneg_left hL_div hR0_nn
      _ = R0 * (2 * Real.sqrt (L_f / ε)) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
      _ = 2 * T := by dsimp only [T]; ring
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_two_lt_three_halves.le
  have hx_le' : x ≤ (3 / 2) * T := hx_le.trans (mul_le_mul_of_nonneg_right hsqrt2 hT_nn)
  have h4x : 4 * x ≤ 6 * T := by linarith
  have hcoeff_log : x / 2 + 2 * (x * Real.sqrt (2 * lam * L)) ≤ 6 * T := by linarith
  calc ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ)
      ≤ (K : ℝ) * (restartedAcgInnerBound L_f μ_f lam σ : ℝ) := hsum_le
    _ ≤ (2 * x) * (2 + (1 / 4 + Real.sqrt (2 * lam * L)) * M_log) := hmul_inner
    _ = 4 * x + (x / 2 + 2 * (x * Real.sqrt (2 * lam * L))) * M_log := by ring
    _ ≤ 6 * T + (6 * T) * M_log :=
        add_le_add h4x (mul_le_mul_of_nonneg_right hcoeff_log hlog_nn)
    _ = 6 * T * (1 + M_log) := by ring

private lemma branch_exp_total_bound {L_f μ_f lam σ ε R0 : ℝ} {j_inner : ℕ → ℕ} {K : ℕ}
    (hLf_pos : 0 < L_f) (hμ_pos : 0 < μ_f) (hLf_ge : 2 * μ_f ≤ L_f)
    (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hε : 0 < ε) (_ : 0 ≤ R0)
    (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam) (hlam_le : lam ≤ μ_f⁻¹)
    (hj_le : ∀ k < K, j_inner k ≤ restartedAcgInnerBound L_f μ_f lam σ)
    (hK_le : (K : ℝ) ≤ (1 + Nat.ceil (Real.log (max 1 (R0 ^ 2 / (2 * lam * ε))) /
      (2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2))) : ℝ)) :
    ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
      4 * Real.sqrt (L_f / μ_f) *
        (1 + Real.log (max 1 (R0 ^ 2 * L_f / (2 * ε)))) *
        (1 + Real.log (max 1 (10 * σ⁻¹ * lam * (L_f - μ_f)))) := by
  set L := L_f - μ_f
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hL_le : L ≤ L_f := by dsimp only [L]; linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (inv_pos.2 hL_pos) hlam_ge
  have hLf_inv_le : L_f⁻¹ ≤ lam := (inv_anti₀ hL_pos hL_le).trans hlam_ge
  have hlam_inv_le : lam⁻¹ ≤ L_f := by
    have h1 : 1 ≤ lam * L_f := by
      calc (1 : ℝ) = L_f⁻¹ * L_f := (inv_mul_cancel₀ hLf_pos.ne').symm
        _ ≤ lam * L_f := mul_le_mul_of_nonneg_right hLf_inv_le hLf_pos.le
    calc lam⁻¹ = lam⁻¹ * 1 := (mul_one _).symm
      _ ≤ lam⁻¹ * (lam * L_f) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L_f := by field_simp [hlam_pos.ne']
  set s := Real.sqrt (lam * μ_f)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hlam_pos hμ_pos)
  have hs_le_one : s ≤ 1 := by
    have h1 : lam * μ_f ≤ 1 := by
      calc lam * μ_f ≤ μ_f⁻¹ * μ_f := mul_le_mul_of_nonneg_right hlam_le hμ_pos.le
        _ = 1 := inv_mul_cancel₀ hμ_pos.ne'
    exact Real.sqrt_le_one.2 h1
  have hlog_lb : s / (2 + s) ≤ Real.log (1 + s / 2) :=
    div_two_add_le_log_one_add_half hs_pos.le
  have hinv_log : (2 * Real.log (1 + s / 2))⁻¹ ≤ 3 / (2 * s) := by
    have h2s_pos : 0 < 2 * (s / (2 + s)) := by positivity
    have h1 : (2 * Real.log (1 + s / 2))⁻¹ ≤ (2 * (s / (2 + s)))⁻¹ :=
      inv_anti₀ h2s_pos (mul_le_mul_of_nonneg_left hlog_lb (by norm_num : (0 : ℝ) ≤ 2))
    have h2 : (2 * (s / (2 + s)))⁻¹ = (2 + s) / (2 * s) := by
      field_simp [hs_pos.ne', (by positivity : 2 + s ≠ 0)]
    have h3 : (2 + s) / (2 * s) ≤ 3 / (2 * s) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans (h2 ▸ h3)
  set M_outer := Real.log (max 1 (R0 ^ 2 / (2 * lam * ε)))
  set M₁ := Real.log (max 1 (R0 ^ 2 * L_f / (2 * ε)))
  set M_inner := Real.log (max 1 (10 * σ⁻¹ * lam * L))
  set S := Real.sqrt (L_f / μ_f)
  have hM_outer_nn : 0 ≤ M_outer := Real.log_nonneg (le_max_left _ _)
  have hM₁_nn : 0 ≤ M₁ := Real.log_nonneg (le_max_left _ _)
  have hM_inner_nn : 0 ≤ M_inner := Real.log_nonneg (le_max_left _ _)
  have hlog_s_pos : 0 < 2 * Real.log (1 + s / 2) :=
    mul_pos two_pos (Real.log_pos (by linarith))
  have harg_nn : 0 ≤ M_outer / (2 * Real.log (1 + s / 2)) :=
    div_nonneg hM_outer_nn hlog_s_pos.le
  have hK_ub : (K : ℝ) ≤ 2 + 3 / (2 * s) * M_outer := by
    have hceil := Nat.ceil_lt_add_one harg_nn
    have hm : M_outer / (2 * Real.log (1 + s / 2)) ≤ 3 / (2 * s) * M_outer := by
      rw [div_eq_mul_inv, mul_comm M_outer]
      exact mul_le_mul_of_nonneg_right hinv_log hM_outer_nn
    dsimp only [M_outer, s] at hK_le hm hceil ⊢
    linarith
  have hM_outer_le : M_outer ≤ M₁ := by
    apply Real.log_le_log (by positivity)
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    calc R0 ^ 2 / (2 * lam * ε) = R0 ^ 2 * lam⁻¹ / (2 * ε) := by ring
      _ ≤ R0 ^ 2 * L_f / (2 * ε) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlam_inv_le (sq_nonneg _)) (by positivity)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have h2_le_S : Real.sqrt 2 ≤ S := Real.sqrt_le_sqrt ((le_div_iff₀ hμ_pos).2 (by linarith))
  have h1_le_S : 1 ≤ S := (Real.one_lt_sqrt_two.le).trans h2_le_S
  have hs_inv_le : s⁻¹ ≤ S := by
    have hinv_le : S⁻¹ ≤ s := by
      have hSinv_eq : S⁻¹ = Real.sqrt (μ_f / L_f) := by
        dsimp only [S]; rw [← Real.sqrt_inv, inv_div]
      rw [hSinv_eq]
      apply Real.sqrt_le_sqrt
      calc μ_f / L_f = L_f⁻¹ * μ_f := by ring
        _ ≤ lam * μ_f := mul_le_mul_of_nonneg_right hLf_inv_le hμ_pos.le
    calc s⁻¹ ≤ (S⁻¹)⁻¹ := inv_anti₀ (by positivity) hinv_le
      _ = S := inv_inv S
  have hrad_le_S : Real.sqrt (2 * lam * L) ≤ Real.sqrt 2 * S := by
    dsimp only [S]
    rw [← Real.sqrt_mul zero_le_two]
    apply Real.sqrt_le_sqrt
    calc 2 * lam * L ≤ 2 * μ_f⁻¹ * L_f :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam_le (by norm_num)) hL_le hL_pos.le
            (by positivity)
      _ = 2 * (L_f / μ_f) := by ring
  have hrad_div_s : Real.sqrt (2 * lam * L) / s ≤ Real.sqrt 2 * S := by
    dsimp only [s, S]
    rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul zero_le_two]
    apply Real.sqrt_le_sqrt
    calc 2 * lam * L / (lam * μ_f) = 2 * L / μ_f := by
          field_simp [hlam_pos.ne', hμ_pos.ne']
      _ ≤ 2 * (L_f / μ_f) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_le hμ_pos.le)
            (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 7 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hsum_le : ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
      (K : ℝ) * (restartedAcgInnerBound L_f μ_f lam σ : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ k ∈ Finset.range K, (j_inner k : ℝ)
        ≤ ∑ _k ∈ Finset.range K, (restartedAcgInnerBound L_f μ_f lam σ : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ Nat.cast_le.2 (hj_le k (Finset.mem_range.1 hk))
      _ = (K : ℝ) * (restartedAcgInnerBound L_f μ_f lam σ : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hinner :=
    (restartedAcg_innerBound_strongConvex_le hLf_pos hμ_pos.le hLf_ge hlam_ge hσ_pos hσ_lt).2
  have hmul_inner : (K : ℝ) * (restartedAcgInnerBound L_f μ_f lam σ : ℝ) ≤
      (2 + 3 / (2 * s) * M_outer) * (2 + (1 / 4 + Real.sqrt (2 * lam * L)) * M_inner) :=
    mul_le_mul hK_ub hinner (Nat.cast_nonneg _) (by positivity)
  have hexpand :
      (2 + 3 / (2 * s) * M_outer) * (2 + (1 / 4 + Real.sqrt (2 * lam * L)) * M_inner) =
        4 + 2 * (1 / 4 + Real.sqrt (2 * lam * L)) * M_inner + 3 * s⁻¹ * M_outer +
          (3 / (8 * s) + 3 / 2 * (Real.sqrt (2 * lam * L) / s)) * M_outer * M_inner := by
    field_simp [hs_pos.ne']; ring
  have ht1 : (4 : ℝ) ≤ 4 * S := by linarith
  have ht2 : 2 * (1 / 4 + Real.sqrt (2 * lam * L)) * M_inner ≤ 4 * S * M_inner := by
    have hrad_le' : Real.sqrt (2 * lam * L) ≤ 7 / 4 * S :=
      hrad_le_S.trans (mul_le_mul_of_nonneg_right hsqrt2 hS_nn)
    exact mul_le_mul_of_nonneg_right (by linarith) hM_inner_nn
  have ht3 : 3 * s⁻¹ * M_outer ≤ 4 * S * M₁ := by
    have h1 : 3 * s⁻¹ * M_outer ≤ 3 * S * M₁ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs_inv_le (by norm_num)) hM_outer_le hM_outer_nn
        (by positivity)
    have h2 : 3 * S * M₁ ≤ 4 * S * M₁ := mul_le_mul_of_nonneg_right (by linarith) hM₁_nn
    exact h1.trans h2
  have ht4 : (3 / (8 * s) + 3 / 2 * (Real.sqrt (2 * lam * L) / s)) * M_outer * M_inner ≤
      4 * S * M₁ * M_inner := by
    have h38_le : 3 / (8 * s) ≤ 3 / 8 * S := by
      rw [show 3 / (8 * s) = 3 / 8 * s⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left hs_inv_le (by norm_num)
    have hr_le : Real.sqrt (2 * lam * L) / s ≤ 7 / 4 * S :=
      hrad_div_s.trans (mul_le_mul_of_nonneg_right hsqrt2 hS_nn)
    have hcoeff : 3 / (8 * s) + 3 / 2 * (Real.sqrt (2 * lam * L) / s) ≤ 4 * S := by linarith
    have h1 : (3 / (8 * s) + 3 / 2 * (Real.sqrt (2 * lam * L) / s)) * M_outer ≤ 4 * S * M₁ :=
      mul_le_mul hcoeff hM_outer_le hM_outer_nn (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hM_inner_nn
  calc ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ)
      ≤ (K : ℝ) * (restartedAcgInnerBound L_f μ_f lam σ : ℝ) := hsum_le
    _ ≤ (2 + 3 / (2 * s) * M_outer) * (2 + (1 / 4 + Real.sqrt (2 * lam * L)) * M_inner) :=
        hmul_inner
    _ = 4 + 2 * (1 / 4 + Real.sqrt (2 * lam * L)) * M_inner + 3 * s⁻¹ * M_outer +
          (3 / (8 * s) + 3 / 2 * (Real.sqrt (2 * lam * L) / s)) * M_outer * M_inner := hexpand
    _ ≤ 4 * S + 4 * S * M_inner + 4 * S * M₁ + 4 * S * M₁ * M_inner := by linarith
    _ = 4 * S * (1 + M₁) * (1 + M_inner) := by ring

/-- Total ACG iteration complexity of a finite prefix of Algorithm `\ref{alg:restart}` in the
merely convex case (`μ_f = 0`, `\label{thm:main}`(a)). -/
theorem restartedAcg_total_complexity_convex_of_prefix
    {f : H → ℝ} {grad_f : H → H} {h : H → EReal} {L_f lam σ ε : ℝ}
    {v w tv : ℕ → H} {j_inner : ℕ → ℕ} {K : ℕ} {xStar : H}
    (hpref : IsRestartedAcgPrefix f grad_f h L_f 0 lam σ v w tv j_inner K)
    (hj_le : ∀ k < K, j_inner k ≤ restartedAcgInnerBound L_f 0 lam σ)
    (hxStar : ∀ u : H, TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h u)
    (hlam_ge : L_f⁻¹ ≤ lam) (hlam_le : lam ≤ ‖w 0 - xStar‖ ^ 2 / ε) (hε : 0 < ε)
    (hK : K = restartedAcgOuterBoundConvex ‖w 0 - xStar‖ lam ε) :
    IsEpsCompositeSol f h (TauCeti.compositeObj f h xStar) ε (w K) ∧
      ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
        6 * (‖w 0 - xStar‖ * Real.sqrt (L_f / ε)) *
          (1 + Real.log (max 1 (10 * σ⁻¹ * ‖w 0 - xStar‖ ^ 2 * L_f / ε))) := by
  have hpref' := isRestartedAcgPrefix_iff.1 hpref
  have hLf_pos : 0 < L_f := hpref'.2.2.2.1
  have hlam_pos : 0 < lam := hpref'.2.2.2.2.2.2.1
  have hσ_pos : 0 < σ := hpref'.2.2.2.2.2.2.2.1
  have hσ_lt : σ < 1 := hpref'.2.2.2.2.2.2.2.2.1
  have hR0_sq : lam * ε ≤ ‖w 0 - xStar‖ ^ 2 := (le_div_iff₀ hε).1 hlam_le
  have hR0_pos : 0 < ‖w 0 - xStar‖ := by
    have hpos : 0 < ‖w 0 - xStar‖ ^ 2 := lt_of_lt_of_le (mul_pos hlam_pos hε) hR0_sq
    exact lt_of_le_of_ne (norm_nonneg _)
      (fun h0 ↦ by rw [← h0] at hpos; norm_num at hpos)
  have hK1 : 1 ≤ K := by
    rw [hK, restartedAcgOuterBoundConvex_def, Nat.one_le_ceil_iff]
    positivity
  have hK_ge : ‖w 0 - xStar‖ * Real.sqrt (2 / (lam * ε)) ≤ (K : ℝ) := by
    rw [hK, restartedAcgOuterBoundConvex_def]
    exact Nat.le_ceil _
  have hsol := isEpsCompositeSol_of_outer_quad_bound hpref hxStar hε hK1 hK_ge
  have hK_le : (K : ℝ) ≤ (Nat.ceil (‖w 0 - xStar‖ * Real.sqrt (2 / (lam * ε))) : ℝ) := by
    rw [hK, restartedAcgOuterBoundConvex_def]
  have hquad := branch_quad_total_bound hLf_pos le_rfl (by linarith) hσ_pos hσ_lt hε
    (norm_nonneg _) (by simpa only [sub_zero] using hlam_ge) hlam_le hj_le hK_le
  have hlog_le : Real.log (max 1 (10 * σ⁻¹ * lam * (L_f - 0))) ≤
      Real.log (max 1 (10 * σ⁻¹ * ‖w 0 - xStar‖ ^ 2 * L_f / ε)) := by
    apply Real.log_le_log (by positivity)
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    rw [sub_zero]
    calc 10 * σ⁻¹ * lam * L_f
        ≤ 10 * σ⁻¹ * (‖w 0 - xStar‖ ^ 2 / ε) * L_f :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlam_le (by positivity)) hLf_pos.le
      _ = 10 * σ⁻¹ * ‖w 0 - xStar‖ ^ 2 * L_f / ε := by ring
  have hbound := hquad.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog_le) (by positivity))
  exact ⟨hsol, hbound⟩

/-- Existential total ACG iteration complexity of Algorithm `\ref{alg:restart}` in the merely
convex case (`μ_f = 0`, `\label{thm:main}`(a)). -/
theorem restartedAcg_total_complexity_convex
    {f : H → ℝ} {grad_f : H → H} {h : H → EReal} {L_f lam σ ε : ℝ} {w₀ xStar : H}
    (hh : IsClosedProperConvex h) (hf_sc : StrongConvexOn univ 0 f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hLf_pos : 0 < L_f) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hε : 0 < ε)
    (hw₀ : h w₀ ≠ ⊤)
    (hxStar : ∀ u : H, TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h u)
    (hlam_ge : L_f⁻¹ ≤ lam) (hlam_le : lam ≤ ‖w₀ - xStar‖ ^ 2 / ε) :
    let K := restartedAcgOuterBoundConvex ‖w₀ - xStar‖ lam ε
    ∃ v w tv : ℕ → H, ∃ j_inner : ℕ → ℕ,
      w 0 = w₀ ∧
      IsRestartedAcgPrefix f grad_f h L_f 0 lam σ v w tv j_inner K ∧
      (∀ k < K, j_inner k ≤ restartedAcgInnerBound L_f 0 lam σ) ∧
      IsEpsCompositeSol f h (TauCeti.compositeObj f h xStar) ε (w K) ∧
      ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
        6 * (‖w₀ - xStar‖ * Real.sqrt (L_f / ε)) *
          (1 + Real.log (max 1 (10 * σ⁻¹ * ‖w₀ - xStar‖ ^ 2 * L_f / ε))) := by
  dsimp only
  set K := restartedAcgOuterBoundConvex ‖w₀ - xStar‖ lam ε
  obtain ⟨v, w, tv, hw0, hpref⟩ := exists_restartedAcgPrefix_of_innerBound hh hf_sc hf_lip
    hLf_pos le_rfl (by linarith) (by simpa only [sub_zero] using hlam_ge) hσ_pos hσ_lt hw₀ K
  have hK_eq : K = restartedAcgOuterBoundConvex ‖w 0 - xStar‖ lam ε := by rw [hw0]
  have hlam_le' : lam ≤ ‖w 0 - xStar‖ ^ 2 / ε := by rwa [hw0]
  obtain ⟨hsol, hbound⟩ := restartedAcg_total_complexity_convex_of_prefix hpref
    (fun _ _ ↦ le_rfl) hxStar hlam_ge hlam_le' hε hK_eq
  rw [hw0] at hbound
  exact ⟨v, w, tv, fun _ ↦ restartedAcgInnerBound L_f 0 lam σ, hw0, hpref,
    fun _ _ ↦ le_rfl, hsol, hbound⟩

/-- Total ACG iteration complexity of a finite prefix of Algorithm `\ref{alg:restart}` in the
strongly convex case (`μ_f > 0`, `\label{thm:main}`(b)). -/
theorem restartedAcg_total_complexity_strongConvex_of_prefix
    {f : H → ℝ} {grad_f : H → H} {h : H → EReal} {L_f μ_f lam σ ε : ℝ}
    {v w tv : ℕ → H} {j_inner : ℕ → ℕ} {K : ℕ} {xStar : H}
    (hpref : IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K)
    (hj_le : ∀ k < K, j_inner k ≤ restartedAcgInnerBound L_f μ_f lam σ)
    (hxStar : ∀ u : H, TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h u)
    (hμ_pos : 0 < μ_f)
    (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam)
    (hlam_le : lam ≤ min μ_f⁻¹ (‖w 0 - xStar‖ ^ 2 / ε)) (hε : 0 < ε)
    (hK : K = restartedAcgOuterBoundStrongConvex ‖w 0 - xStar‖ lam μ_f ε) :
    IsEpsCompositeSol f h (TauCeti.compositeObj f h xStar) ε (w K) ∧
      ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
        6 * min (Real.sqrt (L_f / μ_f)) (‖w 0 - xStar‖ * Real.sqrt (L_f / ε)) *
          (1 + Real.log (max 1 (‖w 0 - xStar‖ ^ 2 * L_f / (2 * ε)))) *
          (1 + Real.log (max 1 (10 * σ⁻¹ * min (L_f / μ_f)
            (‖w 0 - xStar‖ ^ 2 * L_f / ε)))) := by
  have hpref' := isRestartedAcgPrefix_iff.1 hpref
  have hLf_pos : 0 < L_f := hpref'.2.2.2.1
  have hLf_ge : 2 * μ_f ≤ L_f := hpref'.2.2.2.2.2.1
  have hlam_pos : 0 < lam := hpref'.2.2.2.2.2.2.1
  have hσ_pos : 0 < σ := hpref'.2.2.2.2.2.2.2.1
  have hσ_lt : σ < 1 := hpref'.2.2.2.2.2.2.2.2.1
  have hlam_mu : lam ≤ μ_f⁻¹ := hlam_le.trans (min_le_left _ _)
  have hlam_eps : lam ≤ ‖w 0 - xStar‖ ^ 2 / ε := hlam_le.trans (min_le_right _ _)
  have hR0_sq : lam * ε ≤ ‖w 0 - xStar‖ ^ 2 := (le_div_iff₀ hε).1 hlam_eps
  have hR0_pos : 0 < ‖w 0 - xStar‖ := by
    have hpos : 0 < ‖w 0 - xStar‖ ^ 2 := lt_of_lt_of_le (mul_pos hlam_pos hε) hR0_sq
    exact lt_of_le_of_ne (norm_nonneg _)
      (fun h0 ↦ by rw [← h0] at hpos; norm_num at hpos)
  set K1 := Nat.ceil (‖w 0 - xStar‖ * Real.sqrt (2 / (lam * ε)))
  set K2 := 1 + Nat.ceil (Real.log (max 1 (‖w 0 - xStar‖ ^ 2 / (2 * lam * ε))) /
    (2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2)))
  have hK_eq_min : K = min K1 K2 := by
    rw [hK, restartedAcgOuterBoundStrongConvex_def]
  have hK1_ge : 1 ≤ K1 := Nat.one_le_ceil_iff.2 (by positivity)
  have hK2_ge : 1 ≤ K2 := by dsimp only [K2]; omega
  have hK1 : 1 ≤ K := hK_eq_min ▸ le_min hK1_ge hK2_ge
  have hsol : IsEpsCompositeSol f h (TauCeti.compositeObj f h xStar) ε (w K) := by
    by_cases hbranch : K1 ≤ K2
    · have hK_val : K = K1 := hK_eq_min.trans (min_eq_left hbranch)
      have hK_ge : ‖w 0 - xStar‖ * Real.sqrt (2 / (lam * ε)) ≤ (K : ℝ) := by
        rw [hK_val]; exact Nat.le_ceil _
      exact isEpsCompositeSol_of_outer_quad_bound hpref hxStar hε hK1 hK_ge
    · have hK_val : K = K2 := hK_eq_min.trans (min_eq_right (le_of_not_ge hbranch))
      have hfp := isFloraPrefix_of_restartedAcgPrefix hpref
      have hwk_dom : h (w K) ≠ ⊤ :=
        TauCeti.erealCompositeObj_eq_top_iff.not.1 (hfp.apply_y_ne_top le_rfl)
      have hgap := (restartedAcg_obj_gap_le_of_prefix hpref hxStar hK1 le_rfl).trans
        (min_le_right _ _)
      set m := Nat.ceil (Real.log (max 1 (‖w 0 - xStar‖ ^ 2 / (2 * lam * ε))) /
        (2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2)))
      have hm_eq : K - 1 = m := by rw [hK_val]; dsimp only [K2]; omega
      have hs_pos : 0 < Real.sqrt (lam * μ_f) := Real.sqrt_pos.2 (mul_pos hlam_pos hμ_pos)
      have hlog_pos : 0 < 2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2) :=
        mul_pos two_pos (Real.log_pos (by linarith))
      have hm_le : Real.log (max 1 (‖w 0 - xStar‖ ^ 2 / (2 * lam * ε))) /
          (2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2)) ≤ (m : ℝ) := Nat.le_ceil _
      have hlog_pow : Real.log (max 1 (‖w 0 - xStar‖ ^ 2 / (2 * lam * ε))) ≤
          Real.log ((1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * m)) := by
        have hmul := (div_le_iff₀ hlog_pos).1 hm_le
        rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      have hpow_ge : ‖w 0 - xStar‖ ^ 2 / (2 * lam * ε) ≤
          (1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * (K - 1)) := by
        rw [hm_eq]
        exact (le_max_right _ _).trans
          ((Real.log_le_log_iff (by positivity) (by positivity)).1 hlog_pow)
      have hexp_le : ‖w 0 - xStar‖ ^ 2 / (2 * lam) *
          ((1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * (K - 1)))⁻¹ ≤ ε := by
        have hpow_pos : 0 < (1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * (K - 1)) := by positivity
        have hm := (div_le_iff₀ (by positivity : 0 < 2 * lam * ε)).1 hpow_ge
        rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
        linarith
      exact isEpsCompositeSol_iff.2 ⟨hε, hwk_dom, hgap.trans hexp_le⟩
  have hK_le1 : (K : ℝ) ≤ (K1 : ℝ) := by
    rw [hK_eq_min]; exact Nat.cast_le.2 (min_le_left _ _)
  have hK_le2 : (K : ℝ) ≤ 1 + (Nat.ceil (Real.log (max 1 (‖w 0 - xStar‖ ^ 2 / (2 * lam * ε))) /
      (2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2))) : ℝ) := by
    rw [hK_eq_min]
    have h2 : (K2 : ℝ) = 1 + (Nat.ceil (Real.log (max 1 (‖w 0 - xStar‖ ^ 2 / (2 * lam * ε))) /
        (2 * Real.log (1 + Real.sqrt (lam * μ_f) / 2))) : ℝ) := by
      dsimp only [K2]; push_cast; rfl
    exact (Nat.cast_le (α := ℝ).2 (min_le_right K1 K2)).trans_eq h2
  have hb1 := branch_quad_total_bound hLf_pos hμ_pos.le hLf_ge hσ_pos hσ_lt hε
    (norm_nonneg _) hlam_ge hlam_eps hj_le hK_le1
  have hb2 := branch_exp_total_bound (R0 := ‖w 0 - xStar‖) hLf_pos hμ_pos hLf_ge hσ_pos hσ_lt hε
    (norm_nonneg _) hlam_ge hlam_mu hj_le hK_le2
  set T₁ := Real.sqrt (L_f / μ_f)
  set T₂ := ‖w 0 - xStar‖ * Real.sqrt (L_f / ε)
  set L₁ := Real.log (max 1 (‖w 0 - xStar‖ ^ 2 * L_f / (2 * ε)))
  set L_in := Real.log (max 1 (10 * σ⁻¹ * lam * (L_f - μ_f)))
  set L₂ := Real.log (max 1 (10 * σ⁻¹ * min (L_f / μ_f) (‖w 0 - xStar‖ ^ 2 * L_f / ε)))
  have hL₁_nn : 0 ≤ L₁ := Real.log_nonneg (le_max_left _ _)
  have hL₂_nn : 0 ≤ L₂ := Real.log_nonneg (le_max_left _ _)
  have hL_in_le : L_in ≤ L₂ := by
    apply Real.log_le_log (by positivity)
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    have hL_le : L_f - μ_f ≤ L_f := by linarith
    have hL_nn : 0 ≤ L_f - μ_f := by linarith
    have h1 : lam * (L_f - μ_f) ≤ L_f / μ_f := by
      calc lam * (L_f - μ_f) ≤ μ_f⁻¹ * L_f :=
            mul_le_mul hlam_mu hL_le hL_nn (by positivity)
        _ = L_f / μ_f := by ring
    have h2 : lam * (L_f - μ_f) ≤ ‖w 0 - xStar‖ ^ 2 * L_f / ε := by
      calc lam * (L_f - μ_f) ≤ (‖w 0 - xStar‖ ^ 2 / ε) * L_f :=
            mul_le_mul hlam_eps hL_le hL_nn (by positivity)
        _ = ‖w 0 - xStar‖ ^ 2 * L_f / ε := by ring
    calc 10 * σ⁻¹ * lam * (L_f - μ_f)
        = (10 * σ⁻¹) * (lam * (L_f - μ_f)) := by ring
      _ ≤ (10 * σ⁻¹) * min (L_f / μ_f) (‖w 0 - xStar‖ ^ 2 * L_f / ε) :=
          mul_le_mul_of_nonneg_left (le_min h1 h2) (by positivity)
      _ = 10 * σ⁻¹ * min (L_f / μ_f) (‖w 0 - xStar‖ ^ 2 * L_f / ε) := by ring
  have hbound1 : ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
      6 * T₁ * (1 + L₁) * (1 + L₂) := by
    have h46 : 4 * T₁ ≤ 6 * T₁ := by
      have : 0 ≤ T₁ := by positivity
      linarith
    calc ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ)
        ≤ 4 * T₁ * (1 + L₁) * (1 + L_in) := hb2
      _ ≤ 6 * T₁ * (1 + L₁) * (1 + L_in) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h46 (by linarith))
            (by have : 0 ≤ L_in := Real.log_nonneg (le_max_left _ _); linarith)
      _ ≤ 6 * T₁ * (1 + L₁) * (1 + L₂) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbound2 : ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
      6 * T₂ * (1 + L₁) * (1 + L₂) := by
    have h6T₂ : 6 * T₂ * (1 + L_in) ≤ 6 * T₂ * (1 + L₂) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ)
        ≤ 6 * T₂ * (1 + L_in) := hb1
      _ ≤ 6 * T₂ * (1 + L₂) := h6T₂
      _ = 6 * T₂ * 1 * (1 + L₂) := by ring
      _ ≤ 6 * T₂ * (1 + L₁) * (1 + L₂) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith)
  have hbound : ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
      6 * min T₁ T₂ * (1 + L₁) * (1 + L₂) := by
    rcases le_total T₁ T₂ with hmin | hmin
    · rwa [min_eq_left hmin]
    · rwa [min_eq_right hmin]
  exact ⟨hsol, hbound⟩

/-- Existential total ACG iteration complexity of Algorithm `\ref{alg:restart}` in the strongly
convex case (`μ_f > 0`, `\label{thm:main}`(b)). -/
theorem restartedAcg_total_complexity_strongConvex
    {f : H → ℝ} {grad_f : H → H} {h : H → EReal} {L_f μ_f lam σ ε : ℝ} {w₀ xStar : H}
    (hh : IsClosedProperConvex h) (hf_sc : StrongConvexOn univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hLf_pos : 0 < L_f) (hμ_pos : 0 < μ_f) (hLf_ge : 2 * μ_f ≤ L_f)
    (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hε : 0 < ε) (hw₀ : h w₀ ≠ ⊤)
    (hxStar : ∀ u : H, TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h u)
    (hlam_ge : (L_f - μ_f)⁻¹ ≤ lam)
    (hlam_le : lam ≤ min μ_f⁻¹ (‖w₀ - xStar‖ ^ 2 / ε)) :
    let K := restartedAcgOuterBoundStrongConvex ‖w₀ - xStar‖ lam μ_f ε
    ∃ v w tv : ℕ → H, ∃ j_inner : ℕ → ℕ,
      w 0 = w₀ ∧
      IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K ∧
      (∀ k < K, j_inner k ≤ restartedAcgInnerBound L_f μ_f lam σ) ∧
      IsEpsCompositeSol f h (TauCeti.compositeObj f h xStar) ε (w K) ∧
      ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
        6 * min (Real.sqrt (L_f / μ_f)) (‖w₀ - xStar‖ * Real.sqrt (L_f / ε)) *
          (1 + Real.log (max 1 (‖w₀ - xStar‖ ^ 2 * L_f / (2 * ε)))) *
          (1 + Real.log (max 1 (10 * σ⁻¹ * min (L_f / μ_f)
            (‖w₀ - xStar‖ ^ 2 * L_f / ε)))) := by
  dsimp only
  set K := restartedAcgOuterBoundStrongConvex ‖w₀ - xStar‖ lam μ_f ε
  obtain ⟨v, w, tv, hw0, hpref⟩ := exists_restartedAcgPrefix_of_innerBound hh hf_sc hf_lip
    hLf_pos hμ_pos.le hLf_ge hlam_ge hσ_pos hσ_lt hw₀ K
  have hK_eq : K = restartedAcgOuterBoundStrongConvex ‖w 0 - xStar‖ lam μ_f ε := by rw [hw0]
  have hlam_le' : lam ≤ min μ_f⁻¹ (‖w 0 - xStar‖ ^ 2 / ε) := by rwa [hw0]
  obtain ⟨hsol, hbound⟩ := restartedAcg_total_complexity_strongConvex_of_prefix hpref
    (fun _ _ ↦ le_rfl) hxStar hμ_pos hlam_ge hlam_le' hε hK_eq
  rw [hw0] at hbound
  exact ⟨v, w, tv, fun _ ↦ restartedAcgInnerBound L_f μ_f lam σ, hw0, hpref,
    fun _ _ ↦ le_rfl, hsol, hbound⟩

end TotalComplexity

/-! ### 5. Nontrivial LASSO complexity witness -/

section ComplexityWitness

/-- Concrete nontrivial 1D LASSO witness instantiating `restartedAcg_total_complexity_strongConvex`:
for `f x = x ^ 2 - 4 * x` (`L_f = 4`, `μ_f = 1`), `h x = |x|`, `w₀ = 0`, `xStar = 3 / 2`,
`lam = 1`, `σ = 1 / 2`, and `ε = 1`, Algorithm `\ref{alg:restart}` produces an `ε`-composite
solution in `K = restartedAcgOuterBoundStrongConvex ‖w₀ - xStar‖ 1 1 1 ≥ 1` outer steps with
explicit total ACG complexity. -/
theorem exists_nontrivial_restartedAcg_complexity_witness :
    ∃ (f grad_f : ℝ → ℝ) (h : ℝ → EReal) (L_f μ_f lam σ ε w₀ xStar : ℝ)
      (v w tv : ℕ → ℝ) (j_inner : ℕ → ℕ) (K : ℕ),
      w₀ ≠ xStar ∧ 0 < μ_f ∧ 2 * μ_f ≤ L_f ∧ 0 < σ ∧ σ < 1 ∧ 0 < ε ∧
      (L_f - μ_f)⁻¹ ≤ lam ∧ lam ≤ min μ_f⁻¹ (‖w₀ - xStar‖ ^ 2 / ε) ∧
      1 ≤ K ∧ K = restartedAcgOuterBoundStrongConvex ‖w₀ - xStar‖ lam μ_f ε ∧
      w 0 = w₀ ∧
      IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K ∧
      (∀ u : ℝ, TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h u) ∧
      IsEpsCompositeSol f h (TauCeti.compositeObj f h xStar) ε (w K) ∧
      ((∑ k ∈ Finset.range K, j_inner k : ℕ) : ℝ) ≤
        6 * min (Real.sqrt (L_f / μ_f)) (‖w₀ - xStar‖ * Real.sqrt (L_f / ε)) *
          (1 + Real.log (max 1 (‖w₀ - xStar‖ ^ 2 * L_f / (2 * ε)))) *
          (1 + Real.log (max 1 (10 * σ⁻¹ * min (L_f / μ_f)
            (‖w₀ - xStar‖ ^ 2 * L_f / ε)))) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 - 4 * x
  let grad_f : ℝ → ℝ := fun x ↦ 2 * x - 4
  let h : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  have hh : IsClosedProperConvex h := by
    have heq : h = fun x : ℝ ↦ ((‖x‖ : ℝ) : EReal) := by ext x; simp [h, Real.norm_eq_abs]
    exact heq ▸ isClosedProperConvex_coe (convexOn_norm convex_univ)
      continuous_norm
  have hf_sc : StrongConvexOn univ (1 : ℝ) f := by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hb' : b = 1 - a := by linarith
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    rw [hb'] at hnonneg ⊢
    linarith [show (a * x + (1 - a) * y) ^ 2 - (a * x ^ 2 + (1 - a) * y ^ 2) =
      -(a * (1 - a) * (x - y) ^ 2) by ring]
  have hf_lip : TauCeti.HasLipschitzGrad 4 f grad_f := by
    have hf_eq : f = (fun x : ℝ ↦ ‖x‖ ^ 2) - ⇑(innerSL ℝ (4 : ℝ)) := by
      ext x; simp [f, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]; ring
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub (innerSL ℝ (4 : ℝ)).hasFDerivAt
      rw [← hf_eq] at hd
      refine hd.congr_fderiv ?_
      ext
      simp [two_smul, grad_f, RCLike.inner_apply, conj_trivial]
      ring
    · simp only [grad_f, Real.norm_eq_abs]
      rw [show (2 * x - 4 - (2 * y - 4) : ℝ) = 2 * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (x - y)]
  have hxStar : ∀ u : ℝ, TauCeti.erealCompositeObj f h (3 / 2) ≤
      TauCeti.erealCompositeObj f h u := fun u ↦ by
    change (((3 / 2 : ℝ) ^ 2 - 4 * (3 / 2) : ℝ) : EReal) + ((|(3 / 2 : ℝ)| : ℝ) : EReal) ≤
      ((u ^ 2 - 4 * u : ℝ) : EReal) + ((|u| : ℝ) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, abs_of_pos (by norm_num)]
    nlinarith [le_abs_self u, sq_nonneg (u - 3 / 2)]
  have hlam_le : (1 : ℝ) ≤ min (1 : ℝ)⁻¹ (‖(0 : ℝ) - 3 / 2‖ ^ 2 / 1) := by
    rw [Real.norm_eq_abs]; norm_num
  set K := restartedAcgOuterBoundStrongConvex ‖(0 : ℝ) - 3 / 2‖ 1 1 1
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    rw [restartedAcgOuterBoundStrongConvex_def]
    refine le_min (Nat.one_le_ceil_iff.2 ?_) (by omega)
    have hnorm_pos : 0 < ‖(0 : ℝ) - 3 / 2‖ := by rw [Real.norm_eq_abs]; norm_num
    positivity
  obtain ⟨v, w, tv, j_inner, hw0, hpref, _, hsol, hbound⟩ :=
    restartedAcg_total_complexity_strongConvex (σ := 1 / 2) hh hf_sc hf_lip (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (EReal.coe_ne_top _)
      hxStar (by norm_num) hlam_le
  exact ⟨f, grad_f, h, 4, 1, 1, 1 / 2, 1, 0, 3 / 2, v, w, tv, j_inner, K,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hlam_le, hK1, rfl, hw0, hpref, hxStar, hsol, hbound⟩

end ComplexityWitness

end Papers.arxiv_2602_17878

end
