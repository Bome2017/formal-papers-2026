module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Laurent Condat, Peter
   Richtárik, "A Unified Primal-Dual Recipe for Accelerating Three-Operator Splitting Methods",
   arXiv:2605.26985 (arXiv:2605.26985v1), https://arxiv.org/abs/2605.26985v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2605_26985.Algorithms

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convergence Analysis of APGD and APGE

Descent lemmas, Lyapunov contraction, solution uniqueness, iteration complexity, strong-convexity
transfer, and a concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witness for `APGD` and `APGE`
(Algorithm 1 of `arXiv:2605.26985v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_26985.descent_apgd_x`, `Papers.arxiv_2605_26985.descent_apgd_z`,
  `Papers.arxiv_2605_26985.descent_apge_x`, `Papers.arxiv_2605_26985.descent_apge_z`:
  primal and extrapolated-point descent inequalities (Lemmas 8–11).
- `Papers.arxiv_2605_26985.apgd_apge_convergence`: unified Lyapunov contraction
  `Φ_{k+1} ≤ θ * Φ_k` and `Φ_k ≤ θ ^ k * Φ_0` (Theorem 1).
- `Papers.arxiv_2605_26985.apgd_apge_unique`,
  `Papers.arxiv_2605_26985.apgd_apge_complexity`,
  `Papers.arxiv_2605_26985.apgd_apge_complexity_exists`: solution uniqueness and accelerated
  iteration complexity under `μ_g > 0` (Corollary 1).
- `Papers.arxiv_2605_26985.fTilt`, `Papers.arxiv_2605_26985.gradfTilt`,
  `Papers.arxiv_2605_26985.gTilt`, `Papers.arxiv_2605_26985.isAPGDSolution_tilt_iff`,
  `Papers.arxiv_2605_26985.proxReal_gTilt`,
  `Papers.arxiv_2605_26985.apgd_apge_complexity_transfer`,
  `Papers.arxiv_2605_26985.apgd_apge_complexity_transfer_mu_g_zero`,
  `Papers.arxiv_2605_26985.not_apgd_apge_complexity_transfer_without_one_add`: strong-convexity
  transfer from `f` to `g` when `f` is `μ_f`-strongly convex, plus the universal disproof of the
  literal `1 +`-free bound at `main.tex:755`.
- `Papers.arxiv_2605_26985.apgd_apge_finTwo_witness`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with anisotropic `f` and `g`.

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Section 4.1 (`\label{sec:APGD_and_APGE}`, lines 713–758):
  - Theorem 1: `apgd_apge_convergence`.
  - Corollary 1: `apgd_apge_unique`,
    `apgd_apge_complexity`, `apgd_apge_complexity_exists`.
  - Strong-convexity transfer (lines 749–758): `fTilt`, `gradfTilt`, `gTilt`,
    `fTilt_add_gTilt`, `fTilt_convexOn`, `fTilt_hasFDerivAt`, `fTilt_hasLipschitzGrad_sub`,
    `fTilt_hasLipschitzGrad`, `gTilt_isProper`, `gTilt_convex`, `gTilt_lowerSemicontinuous`,
    `gTilt_isStrongConvexEReal`, `isAPGDSolution_tilt_iff`, `proxReal_gTilt`,
    `apgd_apge_complexity_transfer`, `apgd_apge_complexity_transfer_mu_g_zero`,
    `not_apgd_apge_complexity_transfer_without_one_add`.
- Appendix B.1 (`\label{sec:proof_APGD_APGE}`, lines 1173–1388):
  - Lemma 8: `descent_apgd_x`.
  - Lemma 9: `descent_apgd_z`.
  - Lemma 10: `descent_apge_x`.
  - Lemma 11: `descent_apge_z`.

## Formalization Notes

- Section 4.1 (`main.tex:753-756`, `arXiv:2605.26985v1`) omits the additive `1 +` from Corollary 1
  (`main.tex:742`) when stating the transferred complexity `O(√(L_f / (μ_g + μ_f)) log(1 / ε))`.
  While the `μ_g = 0` specialization (`main.tex:757`) holds verbatim
  (`apgd_apge_complexity_transfer_mu_g_zero`), the `1 +`-free bound is false in general for
  `μ_g > 0` (`not_apgd_apge_complexity_transfer_without_one_add`), and
  `apgd_apge_complexity_transfer` proves the sharp repaired bound with `1 +`.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

/-! ### Descent lemmas for APGD and APGE -/

section DescentLemmas

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

private lemma proxReal_grad_descent_bound [CompleteSpace H₁] {μ_g η_x : ℝ} {g : H₁ → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    (hη_x : 0 < η_x) {xStar uStar x v : H₁}
    (huStar : -uStar ∈ TauCeti.subdifferential (innerₗ H₁) g xStar) :
    1 / (2 * η_x) * ‖proxReal g η_x (x - η_x • v) - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖x - xStar‖ ^ 2 - μ_g * ‖proxReal g η_x (x - η_x • v) - xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖proxReal g η_x (x - η_x • v) - x‖ ^ 2 -
        ⟪v - uStar, proxReal g η_x (x - η_x • v) - xStar⟫_ℝ := by
  set xNext := proxReal g η_x (x - η_x • v)
  have hsub1 : η_x⁻¹ • (x - xNext) - v ∈ TauCeti.subdifferential (innerₗ H₁) g xNext := by
    have hraw := smul_sub_proxReal_mem_subdifferential hg_prop hg_conv hg_lsc hη_x (x - η_x • v)
    have heq : η_x⁻¹ • (x - η_x • v - xNext) = η_x⁻¹ • (x - xNext) - v := by
      rw [show x - η_x • v - xNext = (x - xNext) - η_x • v by abel,
        smul_sub, smul_smul, inv_mul_cancel₀ hη_x.ne', one_smul]
    rwa [heq] at hraw
  have hmono := strong_convexity_subdifferential_mono hg_strong hsub1 huStar
  have hnorm_id : 1 / (2 * η_x) * ‖xNext - xStar‖ ^ 2 =
      1 / (2 * η_x) * ‖x - xStar‖ ^ 2 - 1 / (2 * η_x) * ‖xNext - x‖ ^ 2 -
        η_x⁻¹ * ⟪x - xNext, xNext - xStar⟫_ℝ := by
    have hsq : ‖x - xStar‖ ^ 2 =
        ‖x - xNext‖ ^ 2 + 2 * ⟪x - xNext, xNext - xStar⟫_ℝ + ‖xNext - xStar‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (x - xNext) (xNext - xStar)
    rw [norm_sub_rev x xNext] at hsq
    have hmul : (1 / (2 * η_x)) * (2 * ⟪x - xNext, xNext - xStar⟫_ℝ) =
        η_x⁻¹ * ⟪x - xNext, xNext - xStar⟫_ℝ := by field_simp [hη_x.ne']
    linarith [congrArg ((1 / (2 * η_x)) * ·) hsq]
  have hsub_in : ⟪η_x⁻¹ • (x - xNext) - v - -uStar, xNext - xStar⟫_ℝ =
      η_x⁻¹ * ⟪x - xNext, xNext - xStar⟫_ℝ - ⟪v - uStar, xNext - xStar⟫_ℝ := by
    rw [show η_x⁻¹ • (x - xNext) - v - -uStar = η_x⁻¹ • (x - xNext) - (v - uStar) by abel,
      inner_sub_left, real_inner_smul_left]
  rw [hsub_in] at hmono; linarith

private lemma bregman_z_three_point_step {L_f η_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf) (hη_z : 0 < η_z) (z zNext zStar w : H₁)
    (hz_upd : zNext = z - η_z • (zNext - w)) :
    1 / η_z * bregmanDivergence f zNext zStar =
      1 / η_z * bregmanDivergence f z zStar -
        bregmanDivergence f zNext zStar - bregmanDivergence f zStar zNext +
        ⟪gradf zNext - gradf zStar, w - zStar⟫_ℝ -
        1 / η_z * bregmanDivergence f z zNext := by
  have h3 := bregman_three_point_inner hf_smooth.hasFDerivAt zNext z zStar
  have h3_div : 1 / η_z * bregmanDivergence f zNext zStar =
      1 / η_z * bregmanDivergence f z zStar +
        1 / η_z * ⟪gradf zNext - gradf zStar, zNext - z⟫_ℝ -
        1 / η_z * bregmanDivergence f z zNext := by
    linarith [congrArg ((1 / η_z) * ·) h3]
  have hz_diff : zNext - z = -(η_z • (zNext - w)) := by
    calc zNext - z = (z - η_z • (zNext - w)) - z := by nth_rw 1 [hz_upd]
      _ = -(η_z • (zNext - w)) := by abel
  have hsym := (hf_smooth.hasFDerivAt zNext).bregmanDivergence_add_symm
    (hf_smooth.hasFDerivAt zStar)
  have hsym_eq : ⟪gradf zNext - gradf zStar, zNext - zStar⟫_ℝ =
      bregmanDivergence f zNext zStar + bregmanDivergence f zStar zNext := by
    have heq : (innerSL ℝ (gradf zNext) - innerSL ℝ (gradf zStar)) (zNext - zStar) =
        ⟪gradf zNext - gradf zStar, zNext - zStar⟫_ℝ := by
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    linarith
  have hcancel : 1 / η_z * -(η_z * ⟪gradf zNext - gradf zStar, zNext - w⟫_ℝ) =
      -⟪gradf zNext - gradf zStar, zNext - w⟫_ℝ := by field_simp [hη_z.ne']
  have hvec : -(zNext - w) = -(zNext - zStar) + (w - zStar) := by abel
  rw [hz_diff, inner_neg_right, real_inner_smul_right, hcancel, ← inner_neg_right,
    hvec, inner_add_right, inner_neg_right, hsym_eq] at h3_div
  linarith

private lemma bregman_grad_diff_inner_bound {L_f η_x η_z a_z : ℝ} {f : H₁ → ℝ}
    {gradf : H₁ → H₁} (hL : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf) (hη_x : 0 < η_x) (hη_z : 0 < η_z)
    (ha_z : 0 < a_z) (x xNext z zNext : H₁) :
    |⟪gradf zNext - gradf z, xNext - x⟫_ℝ| ≤
      (a_z / η_z) * bregmanDivergence f z zNext +
        L_f * η_x * η_z * (1 / (2 * a_z * η_x)) * ‖xNext - x‖ ^ 2 := by
  have hfy := abs_real_inner_le_half_sq (by positivity : 0 < a_z / (L_f * η_z))
    (gradf zNext - gradf z) (xNext - x)
  have hD := (smoothness_bregman hL hf_conv hf_smooth z zNext).1
  rw [norm_sub_rev (gradf zNext) (gradf z)] at hfy
  have hterm1 : (a_z / (L_f * η_z)) / 2 * ‖gradf z - gradf zNext‖ ^ 2 ≤
      (a_z / η_z) * bregmanDivergence f z zNext := by
    calc (a_z / (L_f * η_z)) / 2 * ‖gradf z - gradf zNext‖ ^ 2
        = (a_z / η_z) * (1 / (2 * L_f) * ‖gradf z - gradf zNext‖ ^ 2) := by
          field_simp [hL.ne', hη_z.ne']
      _ ≤ (a_z / η_z) * bregmanDivergence f z zNext :=
          mul_le_mul_of_nonneg_left hD (by positivity)
  have hterm2 : 1 / (2 * (a_z / (L_f * η_z))) * ‖xNext - x‖ ^ 2 =
      L_f * η_x * η_z * (1 / (2 * a_z * η_x)) * ‖xNext - x‖ ^ 2 := by
    field_simp [hL.ne', hη_x.ne', hη_z.ne', ha_z.ne']
  linarith

/-- Primal descent inequality for `APGD`. -/
theorem descent_apgd_x [CompleteSpace H₁] {μ_g η_x : ℝ} (η_z : ℝ) {gradf : H₁ → H₁}
    {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g) (hη_x : 0 < η_x) {xStar zStar : H₁}
    (hsol : IsAPGDSolution gradf g xStar zStar) (p₀ : H₁ × H₁) (k : ℕ) :
    let p := apgIter .apgd gradf g η_x η_z p₀
    1 / (2 * η_x) * ‖(p (k + 1)).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖(p k).1 - xStar‖ ^ 2 - μ_g * ‖(p (k + 1)).1 - xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(p (k + 1)).1 - (p k).1‖ ^ 2 -
        ⟪gradf (p k).2 - gradf zStar, (p k).1 - xStar⟫_ℝ -
        ⟪gradf (p k).2 - gradf zStar, (p (k + 1)).1 - (p k).1⟫_ℝ := by
  intro p
  have hxNext : (p (k + 1)).1 = proxReal g η_x ((p k).1 - η_x • gradf (p k).2) := rfl
  have hb := proxReal_grad_descent_bound hg_prop hg_conv hg_lsc hg_strong hη_x hsol.1
    (x := (p k).1) (v := gradf (p k).2)
  rw [← hxNext] at hb
  have hsplit : ⟪gradf (p k).2 - gradf zStar, (p (k + 1)).1 - xStar⟫_ℝ =
      ⟪gradf (p k).2 - gradf zStar, (p k).1 - xStar⟫_ℝ +
        ⟪gradf (p k).2 - gradf zStar, (p (k + 1)).1 - (p k).1⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel']
  linarith

/-- Extrapolated-point descent inequality for `APGD`. -/
theorem descent_apgd_z {L_f η_x η_z a_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} (hL : 0 < L_f)
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hη_x : 0 < η_x) (hη_z : 0 < η_z) (ha_z : 0 < a_z) {xStar zStar : H₁}
    (hxz : xStar = zStar) (x z : ℕ → H₁)
    (hz_upd : ∀ k : ℕ, z (k + 1) = z k - η_z • (z (k + 1) - ((2 : ℝ) • x (k + 1) - x k)))
    (k : ℕ) :
    1 / η_z * bregmanDivergence f (z (k + 1)) zStar ≤
      1 / η_z * bregmanDivergence f (z k) zStar - bregmanDivergence f (z (k + 1)) zStar +
        ⟪gradf (z (k + 1)) - gradf zStar, x (k + 1) - xStar⟫_ℝ -
        (1 - a_z) / η_z * bregmanDivergence f (z k) (z (k + 1)) -
        bregmanDivergence f zStar (z (k + 1)) +
        ⟪gradf (z k) - gradf zStar, x (k + 1) - x k⟫_ℝ +
        L_f * η_x * η_z * (1 / (2 * a_z * η_x)) * ‖x (k + 1) - x k‖ ^ 2 := by
  have h3 := bregman_z_three_point_step hf_smooth hη_z (z k) (z (k + 1)) zStar
    ((2 : ℝ) • x (k + 1) - x k) (hz_upd k)
  have hvec : (2 : ℝ) • x (k + 1) - x k - zStar =
      (x (k + 1) - x k) + (x (k + 1) - xStar) := by subst hxz; rw [two_smul]; abel
  have hgrad_split : ⟪gradf (z (k + 1)) - gradf zStar, x (k + 1) - x k⟫_ℝ =
      ⟪gradf (z (k + 1)) - gradf (z k), x (k + 1) - x k⟫_ℝ +
        ⟪gradf (z k) - gradf zStar, x (k + 1) - x k⟫_ℝ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  have hT1 := (le_abs_self _).trans
    (bregman_grad_diff_inner_bound hL hf_conv hf_smooth hη_x hη_z ha_z
      (x k) (x (k + 1)) (z k) (z (k + 1)))
  have hD_comb : -(1 / η_z * bregmanDivergence f (z k) (z (k + 1))) +
      (a_z / η_z) * bregmanDivergence f (z k) (z (k + 1)) =
      -((1 - a_z) / η_z * bregmanDivergence f (z k) (z (k + 1))) := by ring
  rw [hvec, inner_add_right, hgrad_split] at h3; linarith

/-- Primal descent inequality for `APGE`. -/
theorem descent_apge_x [CompleteSpace H₁] {μ_g η_x : ℝ} (η_z : ℝ) {gradf : H₁ → H₁}
    {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g) (hη_x : 0 < η_x) {xStar zStar : H₁}
    (hsol : IsAPGDSolution gradf g xStar zStar) (p₀ : H₁ × H₁) (k : ℕ) :
    let p := apgIter .apge gradf g η_x η_z p₀
    1 / (2 * η_x) * ‖(p (k + 1)).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖(p k).1 - xStar‖ ^ 2 - μ_g * ‖(p (k + 1)).1 - xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(p (k + 1)).1 - (p k).1‖ ^ 2 -
        ⟪gradf (p (k + 1)).2 - gradf zStar, (p (k + 1)).1 - xStar⟫_ℝ -
        ⟪gradf (p (k + 1)).2 - gradf (p k).2, (p (k + 1)).1 - xStar⟫_ℝ := by
  intro p
  have hxNext : (p (k + 1)).1 =
      proxReal g η_x ((p k).1 - η_x • ((2 : ℝ) • gradf (p (k + 1)).2 - gradf (p k).2)) := rfl
  have hb := proxReal_grad_descent_bound hg_prop hg_conv hg_lsc hg_strong hη_x hsol.1
    (x := (p k).1) (v := (2 : ℝ) • gradf (p (k + 1)).2 - gradf (p k).2)
  rw [← hxNext] at hb
  have hsplit : ⟪(2 : ℝ) • gradf (p (k + 1)).2 - gradf (p k).2 - gradf zStar,
      (p (k + 1)).1 - xStar⟫_ℝ =
      ⟪gradf (p (k + 1)).2 - gradf zStar, (p (k + 1)).1 - xStar⟫_ℝ +
        ⟪gradf (p (k + 1)).2 - gradf (p k).2, (p (k + 1)).1 - xStar⟫_ℝ := by
    rw [show (2 : ℝ) • gradf (p (k + 1)).2 - gradf (p k).2 - gradf zStar =
      (gradf (p (k + 1)).2 - gradf zStar) + (gradf (p (k + 1)).2 - gradf (p k).2) by
        rw [two_smul]; abel, inner_add_left]
  linarith

/-- Extrapolated-point descent inequality for `APGE`. -/
theorem descent_apge_z {L_f η_x η_z a_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} (hL : 0 < L_f)
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hη_x : 0 < η_x) (hη_z : 0 < η_z) (ha_z : 0 < a_z) {xStar zStar : H₁}
    (hxz : xStar = zStar) (x z : ℕ → H₁)
    (hz_upd : ∀ k : ℕ, z (k + 1) = z k - η_z • (z (k + 1) - x k)) (k : ℕ) :
    1 / η_z * bregmanDivergence f (z (k + 1)) zStar ≤
      1 / η_z * bregmanDivergence f (z k) zStar - bregmanDivergence f (z (k + 1)) zStar -
        (1 - a_z) / η_z * bregmanDivergence f (z k) (z (k + 1)) +
        ⟪gradf (z k) - gradf zStar, x k - xStar⟫_ℝ +
        ⟪gradf (z (k + 1)) - gradf (z k), x (k + 1) - xStar⟫_ℝ -
        bregmanDivergence f zStar (z (k + 1)) +
        L_f * η_x * η_z * (1 / (2 * a_z * η_x)) * ‖x (k + 1) - x k‖ ^ 2 := by
  have h3 := bregman_z_three_point_step hf_smooth hη_z (z k) (z (k + 1)) zStar (x k) (hz_upd k)
  subst hxz
  have h1 : ⟪gradf (z (k + 1)) - gradf xStar, x k - xStar⟫_ℝ =
      ⟪gradf (z k) - gradf xStar, x k - xStar⟫_ℝ +
        ⟪gradf (z (k + 1)) - gradf (z k), x k - xStar⟫_ℝ := by
    rw [← inner_add_left]; congr 1; abel
  have h2 : ⟪gradf (z (k + 1)) - gradf (z k), x k - xStar⟫_ℝ =
      ⟪gradf (z (k + 1)) - gradf (z k), x (k + 1) - xStar⟫_ℝ -
        ⟪gradf (z (k + 1)) - gradf (z k), x (k + 1) - x k⟫_ℝ := by
    rw [show x k - xStar = (x (k + 1) - xStar) - (x (k + 1) - x k) by abel, inner_sub_right]
  have hT1 := (neg_le_abs _).trans
    (bregman_grad_diff_inner_bound hL hf_conv hf_smooth hη_x hη_z ha_z
      (x k) (x (k + 1)) (z k) (z (k + 1)))
  have hD_comb : -(1 / η_z * bregmanDivergence f (z k) (z (k + 1))) +
      (a_z / η_z) * bregmanDivergence f (z k) (z (k + 1)) =
      -((1 - a_z) / η_z * bregmanDivergence f (z k) (z (k + 1))) := by ring
  linarith

end DescentLemmas

/-! ### Convergence theorem and iteration complexity -/

section ConvergenceAndComplexity

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- **Lyapunov convergence for `APGD` and `APGE`**: whenever
`L_f * η_x * η_z ≤ 1` and `μ_g ≥ 0`, `Φ_{k+1} ≤ θ * Φ_k` and `Φ_k ≤ θ ^ k * Φ_0` for all `k : ℕ`,
where `θ = max (1 / (1 + μ_g * η_x)) (2 / (2 + η_z))`. -/
theorem apgd_apge_convergence [CompleteSpace H₁] (m : APGVariant) {L_f μ_g η_x η_z : ℝ}
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} (hL : 0 < L_f)
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hμ_g : 0 ≤ μ_g)
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g) (hη_x : 0 < η_x) (hη_z : 0 < η_z)
    (hstep : L_f * η_x * η_z ≤ 1) {xStar zStar : H₁}
    (hsol : IsAPGDSolution gradf g xStar zStar) (p₀ : H₁ × H₁) :
    let p := apgIter m gradf g η_x η_z p₀
    let θ := max (1 / (1 + μ_g * η_x)) (2 / (2 + η_z))
    (∀ k : ℕ,
      lyapunovPhi m f gradf η_x η_z xStar zStar (p (k + 1)).1 (p (k + 1)).2 ≤
        θ * lyapunovPhi m f gradf η_x η_z xStar zStar (p k).1 (p k).2) ∧
    (∀ k : ℕ,
      lyapunovPhi m f gradf η_x η_z xStar zStar (p k).1 (p k).2 ≤
        θ ^ k * lyapunovPhi m f gradf η_x η_z xStar zStar (p 0).1 (p 0).2) := by
  intro p θ
  have h1step : ∀ k : ℕ,
      lyapunovPhi m f gradf η_x η_z xStar zStar (p (k + 1)).1 (p (k + 1)).2 ≤
        θ * lyapunovPhi m f gradf η_x η_z xStar zStar (p k).1 (p k).2 := by
    intro k
    have hD_star_nonneg : 0 ≤ bregmanDivergence f zStar (p (k + 1)).2 :=
      le_trans (by positivity)
        (smoothness_bregman hL hf_conv hf_smooth zStar (p (k + 1)).2).1
    have hstep_quad :
        L_f * η_x * η_z * (1 / (2 * 1 * η_x)) * ‖(p (k + 1)).1 - (p k).1‖ ^ 2 ≤
          1 / (2 * η_x) * ‖(p (k + 1)).1 - (p k).1‖ ^ 2 := by
      calc L_f * η_x * η_z * (1 / (2 * 1 * η_x)) * ‖(p (k + 1)).1 - (p k).1‖ ^ 2
          = (L_f * η_x * η_z) * (1 / (2 * η_x) * ‖(p (k + 1)).1 - (p k).1‖ ^ 2) := by ring
        _ ≤ 1 * (1 / (2 * η_x) * ‖(p (k + 1)).1 - (p k).1‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = 1 / (2 * η_x) * ‖(p (k + 1)).1 - (p k).1‖ ^ 2 := one_mul _
    have hdesc : lyapunovPhi m f gradf η_x η_z xStar zStar (p (k + 1)).1 (p (k + 1)).2 ≤
        lyapunovPhi m f gradf η_x η_z xStar zStar (p k).1 (p k).2 -
          μ_g * ‖(p (k + 1)).1 - xStar‖ ^ 2 - bregmanDivergence f (p (k + 1)).2 zStar := by
      cases m
      · have hx := descent_apgd_x η_z hg_prop hg_conv hg_lsc hg_strong hη_x hsol p₀ k
        have hz := descent_apgd_z hL hf_conv hf_smooth hη_x hη_z zero_lt_one hsol.2
          (fun j ↦ (apgIter .apgd gradf g η_x η_z p₀ j).1)
          (fun j ↦ (apgIter .apgd gradf g η_x η_z p₀ j).2)
          (fun j ↦ apgdStep_snd_eq_sub hη_z.le _) k
        simp only [sub_self, zero_div, zero_mul, sub_zero] at hz
        simp only [p, lyapunovPhi_def, APGVariant.sign_apgd, neg_one_mul]; linarith
      · have hx := descent_apge_x η_z hg_prop hg_conv hg_lsc hg_strong hη_x hsol p₀ k
        have hz := descent_apge_z hL hf_conv hf_smooth hη_x hη_z zero_lt_one hsol.2
          (fun j ↦ (apgIter .apge gradf g η_x η_z p₀ j).1)
          (fun j ↦ (apgIter .apge gradf g η_x η_z p₀ j).2)
          (fun j ↦ apgeStep_snd_eq_sub hη_z.le _) k
        simp only [sub_self, zero_div, zero_mul, sub_zero] at hz
        simp only [p, lyapunovPhi_def, APGVariant.sign_apge, one_mul]; linarith
    have hb_next := lyapunovPhi_bounds m hL hf_conv hf_smooth hη_x hη_z hstep xStar zStar
      (p (k + 1)).1 (p (k + 1)).2
    have hb_curr := lyapunovPhi_bounds m hL hf_conv hf_smooth hη_x hη_z hstep xStar zStar
      (p k).1 (p k).2
    have hD_next_nonneg : 0 ≤ bregmanDivergence f (p (k + 1)).2 zStar :=
      le_trans (by positivity)
        (smoothness_bregman hL hf_conv hf_smooth (p (k + 1)).2 zStar).1
    set c := min (μ_g * η_x) (η_z / 2)
    have hc_nn : 0 ≤ c := le_min (by positivity) (by positivity)
    have hc_phi : c * lyapunovPhi m f gradf η_x η_z xStar zStar (p (k + 1)).1 (p (k + 1)).2 ≤
        μ_g * ‖(p (k + 1)).1 - xStar‖ ^ 2 + bregmanDivergence f (p (k + 1)).2 zStar := by
      have hc1 : c / η_x ≤ μ_g := (div_le_iff₀ hη_x).mpr (min_le_left _ _)
      have hc2 : 2 * c / η_z ≤ 1 := by
        rw [div_le_one hη_z]; linarith [min_le_right (μ_g * η_x) (η_z / 2)]
      calc c * lyapunovPhi m f gradf η_x η_z xStar zStar (p (k + 1)).1 (p (k + 1)).2
          ≤ c * (1 / η_x * ‖(p (k + 1)).1 - xStar‖ ^ 2 +
            2 / η_z * bregmanDivergence f (p (k + 1)).2 zStar) :=
            mul_le_mul_of_nonneg_left hb_next.2 hc_nn
        _ = (c / η_x) * ‖(p (k + 1)).1 - xStar‖ ^ 2 +
              (2 * c / η_z) * bregmanDivergence f (p (k + 1)).2 zStar := by ring
        _ ≤ μ_g * ‖(p (k + 1)).1 - xStar‖ ^ 2 + 1 * bregmanDivergence f (p (k + 1)).2 zStar :=
            add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hc2 hD_next_nonneg)
        _ = μ_g * ‖(p (k + 1)).1 - xStar‖ ^ 2 + bregmanDivergence f (p (k + 1)).2 zStar := by ring
    have hdiv : lyapunovPhi m f gradf η_x η_z xStar zStar (p (k + 1)).1 (p (k + 1)).2 ≤
        1 / (1 + c) * lyapunovPhi m f gradf η_x η_z xStar zStar (p k).1 (p k).2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    have hinv_le : 1 / (1 + c) ≤ θ := by
      rcases le_total (μ_g * η_x) (η_z / 2) with hle | hge
      · have hc : c = μ_g * η_x := min_eq_left hle
        rw [hc]; exact le_max_left _ _
      · have hc : c = η_z / 2 := min_eq_right hge
        rw [hc, show 1 / (1 + η_z / 2) = 2 / (2 + η_z) by field_simp [hη_z.ne']]
        exact le_max_right _ _
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_le hb_curr.1)
  refine ⟨h1step, fun k ↦ ?_⟩
  have hθ_nonneg : 0 ≤ θ := le_trans (by positivity) (le_max_left _ _)
  induction k with
  | zero => simp
  | succ k ih =>
    calc lyapunovPhi m f gradf η_x η_z xStar zStar (p (k + 1)).1 (p (k + 1)).2
        ≤ θ * lyapunovPhi m f gradf η_x η_z xStar zStar (p k).1 (p k).2 := h1step k
      _ ≤ θ * (θ ^ k * lyapunovPhi m f gradf η_x η_z xStar zStar (p 0).1 (p 0).2) :=
          mul_le_mul_of_nonneg_left ih hθ_nonneg
      _ = θ ^ (k + 1) * lyapunovPhi m f gradf η_x η_z xStar zStar (p 0).1 (p 0).2 := by ring

/-- **Solution uniqueness (`\label{cor:apgd_apge_complexity}`, part 1)**: when `g` is
`μ_g`-strongly convex with `μ_g > 0`, the primal-dual optimality condition
`\label{eq:main_prob_apgd_optimality_condition}` admits at most one solution `(x★, z★)`. -/
theorem apgd_apge_unique {μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hμ_g : 0 < μ_g) (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    {x₁ z₁ x₂ z₂ : H₁} (h₁ : IsAPGDSolution gradf g x₁ z₁)
    (h₂ : IsAPGDSolution gradf g x₂ z₂) :
    x₁ = x₂ ∧ z₁ = z₂ := by
  obtain ⟨hg₁, hxz₁⟩ := h₁
  obtain ⟨hg₂, hxz₂⟩ := h₂
  subst hxz₁; subst hxz₂
  have hmono_g := strong_convexity_subdifferential_mono hg_strong hg₁ hg₂
  have hf1 := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff x₁) x₂
  have hf2 := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff x₂) x₁
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at hf1
  have hmono_f : 0 ≤ ⟪gradf x₁ - gradf x₂, x₁ - x₂⟫_ℝ := by rw [inner_sub_left]; linarith
  have hin_g : ⟪-gradf x₁ - -gradf x₂, x₁ - x₂⟫_ℝ = -⟪gradf x₁ - gradf x₂, x₁ - x₂⟫_ℝ := by
    rw [show -gradf x₁ - -gradf x₂ = -(gradf x₁ - gradf x₂) by abel, inner_neg_left]
  rw [hin_g] at hmono_g
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  have hx : x₁ = x₂ :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))
  exact ⟨hx, hx⟩

/-- **Iteration complexity of `APGD` and `APGE` (`\label{cor:apgd_apge_complexity}`, part 2)**:
with `η_x = 1 / √(L_f * μ_g)` and `η_z = √(μ_g / L_f)`, for every `ε > 0` and every `k : ℕ`,
`2 * (1 + √(L_f / μ_g)) * log (1 / ε) ≤ k` implies `Φ_k ≤ ε * Φ_0`. -/
theorem apgd_apge_complexity [CompleteSpace H₁] (m : APGVariant) {L_f μ_g : ℝ} {f : H₁ → ℝ}
    {gradf : H₁ → H₁} {g : H₁ → EReal} (hL : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hμ_g : 0 < μ_g) (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    {xStar zStar : H₁} (hsol : IsAPGDSolution gradf g xStar zStar) (p₀ : H₁ × H₁)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : 2 * (1 + Real.sqrt (L_f / μ_g)) * Real.log (1 / ε) ≤ (k : ℝ)) :
    let η_x := 1 / Real.sqrt (L_f * μ_g)
    let η_z := Real.sqrt (μ_g / L_f)
    let p := apgIter m gradf g η_x η_z p₀
    lyapunovPhi m f gradf η_x η_z xStar zStar (p k).1 (p k).2 ≤
      ε * lyapunovPhi m f gradf η_x η_z xStar zStar (p 0).1 (p 0).2 := by
  intro η_x η_z p
  have hη_x : 0 < η_x := by positivity
  have hη_z : 0 < η_z := by positivity
  have hsL : Real.sqrt L_f ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsμ : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
  have hstep_eq : L_f * η_x * η_z = 1 := by
    dsimp only [η_x, η_z]
    rw [Real.sqrt_mul hL.le μ_g, Real.sqrt_div hμ_g.le L_f]
    calc L_f * (1 / (Real.sqrt L_f * Real.sqrt μ_g)) * (Real.sqrt μ_g / Real.sqrt L_f)
        = L_f / (Real.sqrt L_f * Real.sqrt L_f) := by field_simp [hsL, hsμ]
      _ = 1 := by rw [Real.mul_self_sqrt hL.le, div_self hL.ne']
  have hconv := (apgd_apge_convergence m hL hf_conv hf_smooth hg_prop hg_conv hg_lsc hμ_g.le
    hg_strong hη_x hη_z hstep_eq.le hsol p₀).2 k
  set θ := max (1 / (1 + μ_g * η_x)) (2 / (2 + η_z))
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hθ_eq : θ = 2 / (2 + η_z) := by
    have hμ_η : μ_g * η_x = η_z := by
      dsimp only [η_x, η_z]
      rw [Real.sqrt_mul hL.le μ_g, Real.sqrt_div hμ_g.le L_f]
      calc μ_g * (1 / (Real.sqrt L_f * Real.sqrt μ_g))
          = (Real.sqrt μ_g * Real.sqrt μ_g) / (Real.sqrt L_f * Real.sqrt μ_g) := by
            rw [Real.mul_self_sqrt hμ_g.le, mul_one_div]
        _ = Real.sqrt μ_g / Real.sqrt L_f := by field_simp [hsL, hsμ]
    dsimp only [θ]; rw [hμ_η]
    apply max_eq_right
    rw [show 1 / (1 + η_z) = 2 / (2 + 2 * η_z) by field_simp [hη_z.ne']]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
  set R := Real.sqrt (L_f / μ_g)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hL hμ_g)
  have hη_z_inv : η_z⁻¹ = R := by
    dsimp only [η_z, R]; rw [Real.sqrt_div hμ_g.le L_f, Real.sqrt_div hL.le μ_g, inv_div]
  have hlog_bound : 1 / (2 * (1 + R)) ≤ -Real.log θ := by
    have hpos_y : 0 < 1 + η_z / 2 := by positivity
    have hlog_y : 1 - (1 + η_z / 2)⁻¹ ≤ Real.log (1 + η_z / 2) := by
      have hl := Real.log_le_log (inv_pos.mpr hpos_y)
        (by simpa using Real.add_one_le_exp ((1 + η_z / 2)⁻¹ - 1))
      rw [Real.log_inv, Real.log_exp] at hl; linarith
    have hlog_inv : -Real.log θ = Real.log (1 + η_z / 2) := by
      rw [← Real.log_inv, hθ_eq, inv_div]; congr 1; field_simp [hη_z.ne']
    have hid : 1 - (1 + η_z / 2)⁻¹ = 1 / (2 * R + 1) := by
      rw [← hη_z_inv]; field_simp [hη_z.ne']; ring
    have hle1 : 1 / (2 * (1 + R)) ≤ 1 / (2 * R + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hk_div : Real.log (1 / ε) ≤ (k : ℝ) * (1 / (2 * (1 + R))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have hk_log : (k : ℝ) * Real.log θ ≤ Real.log ε := by
    have hmul := mul_le_mul_of_nonneg_left hlog_bound (Nat.cast_nonneg k)
    have hlog_eps : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    linarith
  have hpow_le : θ ^ k ≤ ε := by
    have hexp := Real.exp_le_exp.mpr hk_log
    rwa [← Real.log_pow, Real.exp_log (pow_pos hθ_pos k), Real.exp_log hε] at hexp
  have hΦ0 := (lyapunovPhi_bounds m hL hf_conv hf_smooth hη_x hη_z hstep_eq.le xStar zStar
    (p 0).1 (p 0).2).1
  exact hconv.trans (mul_le_mul_of_nonneg_right hpow_le hΦ0)

/-- Existence form of the iteration complexity bound:
for `0 < ε ≤ 1`, there exists `K : ℕ` with `K ≤ 2 * (1 + √(L_f / μ_g)) * log (1 / ε) + 1`
such that `Φ_k ≤ ε * Φ_0` for all `k ≥ K`. -/
theorem apgd_apge_complexity_exists [CompleteSpace H₁] (m : APGVariant) {L_f μ_g : ℝ}
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} (hL : 0 < L_f)
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hμ_g : 0 < μ_g)
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g) {xStar zStar : H₁}
    (hsol : IsAPGDSolution gradf g xStar zStar) (p₀ : H₁ × H₁) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let η_x := 1 / Real.sqrt (L_f * μ_g)
    let η_z := Real.sqrt (μ_g / L_f)
    let p := apgIter m gradf g η_x η_z p₀
    ∃ K : ℕ,
      (K : ℝ) ≤ 2 * (1 + Real.sqrt (L_f / μ_g)) * Real.log (1 / ε) + 1 ∧
      ∀ k : ℕ, K ≤ k →
        lyapunovPhi m f gradf η_x η_z xStar zStar (p k).1 (p k).2 ≤
          ε * lyapunovPhi m f gradf η_x η_z xStar zStar (p 0).1 (p 0).2 := by
  intro η_x η_z p
  set B := 2 * (1 + Real.sqrt (L_f / μ_g)) * Real.log (1 / ε)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hε_pos).mpr hε_le))
  refine ⟨⌈B⌉₊, (Nat.ceil_lt_add_one hB_nonneg).le, fun k hk ↦ ?_⟩
  exact apgd_apge_complexity m hL hf_conv hf_smooth hg_prop hg_conv hg_lsc hμ_g hg_strong
    hsol p₀ hε_pos k ((Nat.le_ceil B).trans (Nat.cast_le.mpr hk))

end ConvergenceAndComplexity

/-! ### Strong-convexity transfer from `f` to `g` -/

section StrongConvexityTransfer

section TiltDefs

variable {H₁ : Type*} [NormedAddCommGroup H₁]

/-- Quadratically shifted smooth objective `f̃(x) = f(x) - (μ_f / 2) * ‖x‖ ^ 2`. -/
@[expose] def fTilt (f : H₁ → ℝ) (μ_f : ℝ) : H₁ → ℝ := fun x ↦ f x - μ_f / 2 * ‖x‖ ^ 2

theorem fTilt_def (f : H₁ → ℝ) (μ_f : ℝ) : fTilt f μ_f = fun x ↦ f x - μ_f / 2 * ‖x‖ ^ 2 := rfl

@[simp]
theorem fTilt_apply (f : H₁ → ℝ) (μ_f : ℝ) (x : H₁) : fTilt f μ_f x = f x - μ_f / 2 * ‖x‖ ^ 2 := rfl

/-- Gradient field `∇f̃(x) = ∇f(x) - μ_f • x` of the shifted smooth objective. -/
@[expose] def gradfTilt [Module ℝ H₁] (gradf : H₁ → H₁) (μ_f : ℝ) : H₁ → H₁ :=
  fun x ↦ gradf x - μ_f • x

theorem gradfTilt_def [Module ℝ H₁] (gradf : H₁ → H₁) (μ_f : ℝ) :
    gradfTilt gradf μ_f = fun x ↦ gradf x - μ_f • x := rfl

@[simp]
theorem gradfTilt_apply [Module ℝ H₁] (gradf : H₁ → H₁) (μ_f : ℝ) (x : H₁) :
    gradfTilt gradf μ_f x = gradf x - μ_f • x := rfl

/-- Quadratically augmented nonsmooth objective `g̃(x) = g(x) + (μ_f / 2) * ‖x‖ ^ 2`. -/
@[expose] def gTilt (g : H₁ → EReal) (μ_f : ℝ) : H₁ → EReal :=
  fun x ↦ g x + ((μ_f / 2 * ‖x‖ ^ 2 : ℝ) : EReal)

theorem gTilt_def (g : H₁ → EReal) (μ_f : ℝ) :
    gTilt g μ_f = fun x ↦ g x + ((μ_f / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

@[simp]
theorem gTilt_apply (g : H₁ → EReal) (μ_f : ℝ) (x : H₁) :
    gTilt g μ_f x = g x + ((μ_f / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

private lemma gTilt_top {g : H₁ → EReal} {μ_f : ℝ} {x : H₁} (hx : g x = ⊤) :
    gTilt g μ_f x = ⊤ := by rw [gTilt_apply, hx, EReal.top_add_coe]

private lemma ereal_add_coe_le_coe_iff {x : EReal} {a r : ℝ} :
    x + (a : EReal) ≤ (r : EReal) ↔ x ≤ ((r - a : ℝ) : EReal) := by
  cases x with
  | bot => simp
  | top =>
    simp only [EReal.top_add_coe, top_le_iff]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_top _), fun h ↦ absurd h (EReal.coe_ne_top _)⟩
  | coe y => simp only [← EReal.coe_add, EReal.coe_le_coe_iff, le_sub_iff_add_le]

/-- The composite objective `f + g` is invariant under the quadratic shift `(f̃, g̃)`. -/
theorem fTilt_add_gTilt (f : H₁ → ℝ) (g : H₁ → EReal) (μ_f : ℝ) (x : H₁) :
    (fTilt f μ_f x : EReal) + gTilt g μ_f x = (f x : EReal) + g x := by
  induction hgx : g x with
  | bot => simp [gTilt_apply, hgx]
  | top => rw [gTilt_top hgx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top]
  | coe r => simp only [fTilt_apply, gTilt_apply, hgx]; norm_cast; ring

/-- `gTilt g μ_f` is proper whenever `g` is proper. -/
theorem gTilt_isProper {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g) (μ_f : ℝ) :
    TauCeti.IsProper (gTilt g μ_f) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.mpr ⟨hg_prop.ne_bot x, EReal.coe_ne_bot _⟩, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hg_prop.exists_ne_top
  exact ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩

end TiltDefs

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- When `f` is `μ_f`-strongly convex, `fTilt f μ_f` is convex on `Set.univ`. -/
theorem fTilt_convexOn {μ_f : ℝ} {f : H₁ → ℝ} (hf_strong : StrongConvexOn univ μ_f f) :
    ConvexOn ℝ univ (fTilt f μ_f) :=
  TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf_strong

/-- `gradfTilt gradf μ_f` is the Fréchet gradient of `fTilt f μ_f`. -/
theorem fTilt_hasFDerivAt (μ_f : ℝ) {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x) (x : H₁) :
    HasFDerivAt (fTilt f μ_f) (innerSL ℝ (gradfTilt gradf μ_f x)) x :=
  TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hf_diff x)

/-- When `f` is `μ_f`-strongly convex and `L_f`-smooth with `μ_f ≤ L_f`, `fTilt f μ_f` has
`(L_f - μ_f)`-Lipschitz gradient `gradfTilt gradf μ_f`. -/
theorem fTilt_hasLipschitzGrad_sub {L_f μ_f : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hμL : μ_f ≤ L_f) (hf_strong : StrongConvexOn univ μ_f f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf) :
    TauCeti.HasLipschitzGrad (L_f - μ_f) (fTilt f μ_f) (gradfTilt gradf μ_f) := by
  have hconv := fTilt_convexOn hf_strong
  have hderiv := fTilt_hasFDerivAt μ_f hf_smooth.hasFDerivAt
  have hub : ∀ u v : H₁, fTilt f μ_f v ≤
      fTilt f μ_f u + ⟪gradfTilt gradf μ_f u, v - u⟫_ℝ + (L_f - μ_f) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hfu := hf_smooth.apply_le_add_inner_add_div_norm_sq u v
    have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
    have hhu : ⟪gradfTilt gradf μ_f u, v - u⟫_ℝ = ⟪gradf u, v - u⟫_ℝ - μ_f * ⟪u, v - u⟫_ℝ := by
      simp only [gradfTilt_apply, inner_sub_left, real_inner_smul_left]
    simp only [fTilt_apply]; rw [hnsq, hhu]; linarith
  refine ⟨sub_nonneg.mpr hμL, hderiv, fun x y ↦ ?_⟩
  rcases (sub_nonneg.mpr hμL).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, norm_le_zero_iff]
    have haff : ∀ u v : H₁,
        fTilt f μ_f v = fTilt f μ_f u + ⟪gradfTilt gradf μ_f u, v - u⟫_ℝ := fun u v ↦ by
      have h1 := hub u v; rw [← h0, zero_div, zero_mul, add_zero] at h1
      exact le_antisymm h1 (hconv.add_inner_le_of_hasFDerivAt (hderiv u) v)
    have hinner_eq : ∀ z : H₁, ⟪gradfTilt gradf μ_f x - gradfTilt gradf μ_f y, z⟫_ℝ = 0 := by
      intro z
      have hyz := haff y (y + z); rw [add_sub_cancel_left] at hyz
      have hxz := haff x (y + z)
      rw [show y + z - x = (y - x) + z by abel, inner_add_right] at hxz
      rw [inner_sub_left]; linarith [haff x y]
    exact inner_self_eq_zero.mp (hinner_eq (gradfTilt gradf μ_f x - gradfTilt gradf μ_f y))
  · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hpos hconv hderiv hub x y
    have hcs := hbh.trans (mul_le_mul_of_nonneg_left
      (real_inner_le_norm (gradfTilt gradf μ_f x - gradfTilt gradf μ_f y) (x - y)) hpos.le)
    by_cases h0 : ‖gradfTilt gradf μ_f x - gradfTilt gradf μ_f y‖ = 0
    · rw [h0]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc, mul_comm] using hcs)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- When `f` is `μ_f`-strongly convex and `L_f`-smooth with `0 ≤ μ_f`, `fTilt f μ_f` is
`L_f`-smooth with gradient `gradfTilt gradf μ_f` on any real inner product space `H₁`. -/
theorem fTilt_hasLipschitzGrad {L_f μ_f : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hμ_f : 0 ≤ μ_f) (hf_strong : StrongConvexOn univ μ_f f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf) :
    TauCeti.HasLipschitzGrad L_f (fTilt f μ_f) (gradfTilt gradf μ_f) := by
  by_cases hsub : Subsingleton H₁
  · refine ⟨hf_smooth.nonneg, fTilt_hasFDerivAt μ_f hf_smooth.hasFDerivAt, fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y]; simp
  · have : Nontrivial H₁ := not_subsingleton_iff_nontrivial.mp hsub
    exact (fTilt_hasLipschitzGrad_sub (hf_strong.le_of_hasLipschitzGrad hf_smooth)
      hf_strong hf_smooth).mono (by linarith)

/-- `gTilt g μ_f` has convex real epigraph whenever `g` has convex real epigraph and `0 ≤ μ_f`. -/
theorem gTilt_convex {g : H₁ → EReal} (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    {μ_f : ℝ} (hμ_f : 0 ≤ μ_f) :
    Convex ℝ {p : H₁ × ℝ | gTilt g μ_f p.1 ≤ p.2} := by
  have hq_conv : ConvexOn ℝ univ (fun x : H₁ ↦ μ_f / 2 * ‖x‖ ^ 2) :=
    strongConvexOn_zero.mp ((TauCeti.strongConvexOn_half_mul_norm_sq μ_f).mono hμ_f)
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, gTilt_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
  have hg_comb := hg_conv (x := (p₁.1, p₁.2 - μ_f / 2 * ‖p₁.1‖ ^ 2))
    (y := (p₂.1, p₂.2 - μ_f / 2 * ‖p₂.1‖ ^ 2))
    (ereal_add_coe_le_coe_iff.mp hp₁) (ereal_add_coe_le_coe_iff.mp hp₂) ha hb hab
  dsimp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hg_comb
  have hq_comb := hq_conv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hq_comb
  exact ereal_add_coe_le_coe_iff.mpr
    (hg_comb.trans (EReal.coe_le_coe_iff.mpr (by linarith)))

omit [InnerProductSpace ℝ H₁] in
/-- `gTilt g μ_f` is lower semicontinuous whenever `g` is proper and lower semicontinuous. -/
theorem gTilt_lowerSemicontinuous {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (μ_f : ℝ) :
    LowerSemicontinuous (gTilt g μ_f) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {x : H₁ | gTilt g μ_f x ≤ c}
  induction c with
  | top =>
    have huniv : {x : H₁ | gTilt g μ_f x ≤ ⊤} = univ := by ext x; simp
    rw [huniv]; exact isClosed_univ
  | bot =>
    have hemp : {x : H₁ | gTilt g μ_f x ≤ ⊥} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, le_bot_iff]
      exact (gTilt_isProper hg_prop μ_f).ne_bot x
    rw [hemp]; exact isClosed_empty
  | coe r =>
    have hcont : Continuous (fun x : H₁ ↦ (x, ((r - μ_f / 2 * ‖x‖ ^ 2 : ℝ) : EReal))) :=
      continuous_id.prodMk (continuous_coe_real_ereal.comp
        (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))))
    have heq : {x : H₁ | gTilt g μ_f x ≤ (r : EReal)} =
        (fun x : H₁ ↦ (x, ((r - μ_f / 2 * ‖x‖ ^ 2 : ℝ) : EReal))) ⁻¹'
          {p : H₁ × EReal | g p.1 ≤ p.2} := by
      ext x; simp only [mem_ofPred_eq, mem_preimage, gTilt_apply]
      exact ereal_add_coe_le_coe_iff
    rw [heq]; exact hg_lsc.isClosed_epigraph.preimage hcont

/-- When `g` is `μ_g`-strongly convex (`TauCeti.IsStrongConvexEReal μ_g g`), `gTilt g μ_f` is
`(μ_g + μ_f)`-strongly convex (`TauCeti.IsStrongConvexEReal (μ_g + μ_f)`). -/
theorem gTilt_isStrongConvexEReal {μ_g : ℝ} {g : H₁ → EReal}
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g) (μ_f : ℝ) :
    TauCeti.IsStrongConvexEReal (μ_g + μ_f) (gTilt g μ_f) := by
  rw [TauCeti.isStrongConvexEReal_iff]
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.mpr ⟨hg_strong.1 x, EReal.coe_ne_bot _⟩, ?_⟩
  have hdom_eq : {x : H₁ | gTilt g μ_f x ≠ ⊤} = {x : H₁ | g x ≠ ⊤} := by
    ext x; simp only [mem_ofPred_eq, ne_eq]
    exact ⟨fun h hg ↦ h (gTilt_top hg),
      fun h ↦ by simp only [gTilt_apply]; exact EReal.add_ne_top h (EReal.coe_ne_top _)⟩
  rw [hdom_eq, strongConvexOn_iff_convex]
  have hcongr : EqOn (fun x : H₁ ↦ (g x).toReal - μ_g / 2 * ‖x‖ ^ 2)
      (fun x : H₁ ↦ (gTilt g μ_f x).toReal - (μ_g + μ_f) / 2 * ‖x‖ ^ 2) {x : H₁ | g x ≠ ⊤} := by
    intro x hx
    simp only [mem_ofPred_eq, ne_eq] at hx
    simp only [gTilt_apply]
    nth_rw 2 [(EReal.coe_toReal hx (hg_strong.1 x)).symm]
    rw [← EReal.coe_add, EReal.toReal_coe]; ring
  exact (strongConvexOn_iff_convex.mp hg_strong.2).congr hcongr

private lemma mem_subdifferential_gTilt_iff {g : H₁ → EReal}
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) {μ_f : ℝ} (hμ_f : 0 ≤ μ_f)
    {x u : H₁} :
    u ∈ TauCeti.subdifferential (innerₗ H₁) (gTilt g μ_f) x ↔
      u - μ_f • x ∈ TauCeti.subdifferential (innerₗ H₁) g x := by
  constructor
  · intro hu
    have hx_bot : g x ≠ ⊥ := fun hb ↦
      TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₁) hu (by simp [gTilt_apply, hb])
    have hx_top : g x ≠ ⊤ := fun ht ↦
      TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hu (gTilt_top ht)
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hx_bot, hx_top, fun x' ↦ ?_⟩
    by_cases hx' : g x' = ⊤
    · rw [hx']; exact le_top
    · have hbot_all : ∀ z : H₁, g z ≠ ⊥ := fun z hz ↦
        TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H₁) hu z (by simp [gTilt_apply, hz])
      have hreal_ineq : ∀ t ∈ Ioo (0 : ℝ) 1,
          ⟪x' - x, u - μ_f • x⟫_ℝ ≤
            (g x').toReal - (g x).toReal + t * (μ_f / 2 * ‖x' - x‖ ^ 2) := by
        intro t ht
        set xt := (1 - t) • x + t • x'
        have hconv_t := TauCeti.le_coe_of_convex_epigraph hg_conv hx_top hx'
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        have hxt_top : g xt ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv_t
        have hsub_t := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hu
          (EReal.add_ne_top hxt_top (EReal.coe_ne_top _))
        have htilt_x : (gTilt g μ_f x).toReal = (g x).toReal + μ_f / 2 * ‖x‖ ^ 2 := by
          simp only [gTilt_apply]; nth_rw 1 [(EReal.coe_toReal hx_top hx_bot).symm]
          rw [← EReal.coe_add, EReal.toReal_coe]
        have htilt_xt : (gTilt g μ_f xt).toReal = (g xt).toReal + μ_f / 2 * ‖xt‖ ^ 2 := by
          simp only [gTilt_apply]; nth_rw 1 [(EReal.coe_toReal hxt_top (hbot_all xt)).symm]
          rw [← EReal.coe_add, EReal.toReal_coe]
        have hgxt_le : (g xt).toReal ≤ (1 - t) * (g x).toReal + t * (g x').toReal := by
          have hle := EReal.toReal_le_toReal hconv_t (hbot_all xt) (EReal.coe_ne_top _)
          rwa [EReal.toReal_coe] at hle
        have hxt_sub : xt - x = t • (x' - x) := by dsimp only [xt]; module
        have hxt_norm : ‖xt‖ ^ 2 =
            ‖x‖ ^ 2 + 2 * t * ⟪x, x' - x⟫_ℝ + t ^ 2 * ‖x' - x‖ ^ 2 := by
          have heq : xt = x + t • (x' - x) := by dsimp only [xt]; module
          rw [heq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le,
            real_inner_smul_right, mul_pow]; ring
        rw [htilt_x, htilt_xt, innerₗ_apply_apply, hxt_sub, real_inner_smul_left,
          hxt_norm] at hsub_t
        have hin_split : ⟪x' - x, u - μ_f • x⟫_ℝ = ⟪x' - x, u⟫_ℝ - μ_f * ⟪x, x' - x⟫_ℝ := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_comm x (x' - x)]
        exact le_of_mul_le_mul_left (by rw [hin_split]; nlinarith) ht.1
      have hlim_le := ge_of_tendsto
        ((by fun_prop : Continuous (fun t : ℝ ↦
          (g x').toReal - (g x).toReal + t * (μ_f / 2 * ‖x' - x‖ ^ 2))).continuousWithinAt)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hreal_ineq)
      simp only [zero_mul, add_zero] at hlim_le
      nth_rw 1 [(EReal.coe_toReal hx_top hx_bot).symm]
      nth_rw 1 [(EReal.coe_toReal hx' (hbot_all x')).symm]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]; linarith
  · intro hu
    have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₁) hu
    have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hu
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hx_bot, EReal.coe_ne_bot _⟩,
      EReal.add_ne_top hx_top (EReal.coe_ne_top _), fun x' ↦ ?_⟩
    by_cases hx' : g x' = ⊤
    · rw [gTilt_top hx']; exact le_top
    · have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hu hx'
      have hnsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, x' - x⟫_ℝ + ‖x' - x‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real x (x' - x)
      have hquad_nonneg : 0 ≤ μ_f / 2 * ‖x' - x‖ ^ 2 := by positivity
      simp only [gTilt_apply]
      nth_rw 1 [(EReal.coe_toReal hx_top hx_bot).symm]
      nth_rw 1 [(EReal.coe_toReal hx'
        (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H₁) hu x')).symm]
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        innerₗ_apply_apply]
      rw [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right,
        real_inner_comm x (x' - x)] at hsub
      rw [hnsq]; linarith

/-- Primal-dual optimality `\label{eq:main_prob_apgd_optimality_condition}` is preserved by
the strong-convexity shift `(gradfTilt, gTilt)`. -/
theorem isAPGDSolution_tilt_iff {g : H₁ → EReal}
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) {μ_f : ℝ} (hμ_f : 0 ≤ μ_f)
    (gradf : H₁ → H₁) (xStar zStar : H₁) :
    IsAPGDSolution (gradfTilt gradf μ_f) (gTilt g μ_f) xStar zStar ↔
      IsAPGDSolution gradf g xStar zStar := by
  simp only [isAPGDSolution_iff, gradfTilt_apply]
  constructor
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    have h2 := (mem_subdifferential_gTilt_iff hg_conv hμ_f).mp h1
    rwa [show -(gradf xStar - μ_f • xStar) - μ_f • xStar = -gradf xStar by abel] at h2
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    rw [mem_subdifferential_gTilt_iff hg_conv hμ_f,
      show -(gradf xStar - μ_f • xStar) - μ_f • xStar = -gradf xStar by abel]
    exact h1

/-- Exact proximal-operator identity for the quadratically shifted regularizer `gTilt g μ_f`:
`prox_{η_x g̃}(v) = prox_{(η_x / (1 + η_x * μ_f)) g}((1 / (1 + η_x * μ_f)) • v)`. -/
theorem proxReal_gTilt [CompleteSpace H₁] {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {η_x μ_f : ℝ} (hη_x : 0 < η_x) (hμ_f : 0 ≤ μ_f) (v : H₁) :
    proxReal (gTilt g μ_f) η_x v =
      proxReal g (η_x / (1 + η_x * μ_f)) ((1 / (1 + η_x * μ_f)) • v) := by
  have hden : 0 < 1 + η_x * μ_f := by positivity
  have hη' : 0 < η_x / (1 + η_x * μ_f) := div_pos hη_x hden
  have hvec : (η_x / (1 + η_x * μ_f))⁻¹ •
      ((1 / (1 + η_x * μ_f)) • v - proxReal (gTilt g μ_f) η_x v) =
      η_x⁻¹ • (v - proxReal (gTilt g μ_f) η_x v) - μ_f • proxReal (gTilt g μ_f) η_x v := by
    have hc1 : (η_x / (1 + η_x * μ_f))⁻¹ * (1 / (1 + η_x * μ_f)) = η_x⁻¹ := by
      field_simp [hη_x.ne', hden.ne']
    have hc2 : (η_x / (1 + η_x * μ_f))⁻¹ = η_x⁻¹ + μ_f := by
      field_simp [hη_x.ne', hden.ne']
    rw [smul_sub, smul_smul, hc1, hc2, add_smul, smul_sub]
    abel
  rw [eq_proxReal_iff_mem_subdifferential hg_prop hg_conv hg_lsc hη', hvec,
    ← mem_subdifferential_gTilt_iff hg_conv hμ_f]
  exact smul_sub_proxReal_mem_subdifferential (gTilt_isProper hg_prop μ_f)
    (gTilt_convex hg_conv hμ_f) (gTilt_lowerSemicontinuous hg_prop hg_lsc μ_f) hη_x v

/-- **Repaired transferred iteration complexity under strong convexity of `f`** (Section 4.1, lines
749–758): applying `APGD`/`APGE` to the shifted pair `(fTilt f μ_f, gTilt g μ_f)` with
`η_x = 1 / √(L_f * (μ_g + μ_f))` and `η_z = √((μ_g + μ_f) / L_f)` achieves `Φ̃_k ≤ ε * Φ̃_0`
whenever `2 * (1 + √(L_f / (μ_g + μ_f))) * log (1 / ε) ≤ k`. The additive `1 +` (omitted in
`main.tex:755`) is necessary for general `μ_g > 0`; see
`not_apgd_apge_complexity_transfer_without_one_add`. -/
theorem apgd_apge_complexity_transfer [CompleteSpace H₁] (m : APGVariant) {L_f μ_f μ_g : ℝ}
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} (hL : 0 < L_f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf) (hμ_f : 0 < μ_f)
    (hf_strong : StrongConvexOn univ μ_f f) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hμ_g : 0 ≤ μ_g) (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    {xStar zStar : H₁} (hsol : IsAPGDSolution gradf g xStar zStar) (p₀ : H₁ × H₁)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : 2 * (1 + Real.sqrt (L_f / (μ_g + μ_f))) * Real.log (1 / ε) ≤ (k : ℝ)) :
    let fT := fTilt f μ_f
    let gradfT := gradfTilt gradf μ_f
    let gT := gTilt g μ_f
    let η_x := 1 / Real.sqrt (L_f * (μ_g + μ_f))
    let η_z := Real.sqrt ((μ_g + μ_f) / L_f)
    let p := apgIter m gradfT gT η_x η_z p₀
    lyapunovPhi m fT gradfT η_x η_z xStar zStar (p k).1 (p k).2 ≤
      ε * lyapunovPhi m fT gradfT η_x η_z xStar zStar (p 0).1 (p 0).2 :=
  apgd_apge_complexity m hL (fTilt_convexOn hf_strong)
    (fTilt_hasLipschitzGrad hμ_f.le hf_strong hf_smooth)
    (gTilt_isProper hg_prop μ_f) (gTilt_convex hg_conv hμ_f.le)
    (gTilt_lowerSemicontinuous hg_prop hg_lsc μ_f) (by positivity)
    (gTilt_isStrongConvexEReal hg_strong μ_f)
    ((isAPGDSolution_tilt_iff hg_conv hμ_f.le gradf xStar zStar).mpr hsol) p₀ hε k hk

/-- Specialization of `apgd_apge_complexity_transfer` to `μ_g = 0` (`main.tex:757`):
for `0 < ε ≤ 1`, `4 * √(L_f / μ_f) * log (1 / ε) ≤ k` implies `Φ̃_k ≤ ε * Φ̃_0`. -/
theorem apgd_apge_complexity_transfer_mu_g_zero [CompleteSpace H₁]
    (m : APGVariant) {L_f μ_f : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal}
    (hL : 0 < L_f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf) (hμ_f : 0 < μ_f)
    (hf_strong : StrongConvexOn univ μ_f f) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {xStar zStar : H₁} (hsol : IsAPGDSolution gradf g xStar zStar) (p₀ : H₁ × H₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (k : ℕ)
    (hk : 4 * Real.sqrt (L_f / μ_f) * Real.log (1 / ε) ≤ (k : ℝ)) :
    let fT := fTilt f μ_f
    let gradfT := gradfTilt gradf μ_f
    let gT := gTilt g μ_f
    let η_x := 1 / Real.sqrt (L_f * (0 + μ_f))
    let η_z := Real.sqrt ((0 + μ_f) / L_f)
    let p := apgIter m gradfT gT η_x η_z p₀
    lyapunovPhi m fT gradfT η_x η_z xStar zStar (p k).1 (p k).2 ≤
      ε * lyapunovPhi m fT gradfT η_x η_z xStar zStar (p 0).1 (p 0).2 := by
  by_cases hnt : Nontrivial H₁
  · have h1_le_sqrt : 1 ≤ Real.sqrt (L_f / μ_f) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        ((one_le_div hμ_f).mpr (hf_strong.le_of_hasLipschitzGrad hf_smooth))
    have hlog_nonneg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr hε_le)
    have hk' : 2 * (1 + Real.sqrt (L_f / (0 + μ_f))) * Real.log (1 / ε) ≤ (k : ℝ) := by
      rw [zero_add]
      exact (mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg).trans hk
    exact apgd_apge_complexity_transfer m hL hf_smooth hμ_f hf_strong hg_prop hg_conv hg_lsc
      le_rfl (TauCeti.isStrongConvexEReal_zero_of_convex_epigraph hg_prop.ne_bot hg_conv)
      hsol p₀ hε_pos k hk'
  · have : Subsingleton H₁ := not_nontrivial_iff_subsingleton.mp hnt
    dsimp only
    have hsub : ∀ x z : H₁,
        lyapunovPhi m (fTilt f μ_f) (gradfTilt gradf μ_f)
          (1 / Real.sqrt (L_f * (0 + μ_f))) (Real.sqrt ((0 + μ_f) / L_f))
          xStar zStar x z = 0 := by
      intro x z
      have hx : x = xStar := Subsingleton.elim x xStar
      have hz : z = zStar := Subsingleton.elim z zStar
      rw [hx, hz, lyapunovPhi_def,
        bregmanDivergence_eq_inner (fTilt_hasFDerivAt μ_f hf_smooth.hasFDerivAt zStar) zStar]
      simp
    rw [hsub, hsub, mul_zero]

private lemma apg_scalar_quad_strongConvex {c : ℝ} :
    StrongConvexOn univ c (fun x : ℝ ↦ c / 2 * x ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs, div_mul_eq_mul_div] using
    TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) c

private lemma apg_proxReal_scalar_quad {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (v : ℝ) :
    proxReal (fun x : ℝ ↦ ((c / 2 * x ^ 2 : ℝ) : EReal)) η v = v / (1 + η * c) := by
  have hg_conv : ConvexOn ℝ univ (fun x : ℝ ↦ c / 2 * x ^ 2) :=
    strongConvexOn_zero.mp (apg_scalar_quad_strongConvex.mono hc)
  have hg_epi : Convex ℝ {p : ℝ × ℝ | ((c / 2 * p.1 ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hg_conv.convex_epigraph
  have hg_cont : Continuous (fun x : ℝ ↦ c / 2 * x ^ 2) := by fun_prop
  have hg_lsc : LowerSemicontinuous (fun x : ℝ ↦ ((c / 2 * x ^ 2 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  rw [eq_comm, eq_proxReal_iff_mem_subdifferential (TauCeti.isProper_coe _) hg_epi hg_lsc hη]
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro x'
  have hden : 0 < 1 + η * c := by positivity
  have hw_eq : η⁻¹ • (v - v / (1 + η * c)) = c * (v / (1 + η * c)) := by
    simp only [smul_eq_mul]; field_simp [hη.ne', hden.ne']; ring
  rw [innerₗ_apply_apply, hw_eq, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hsq : 0 ≤ c / 2 * (x' - v / (1 + η * c)) ^ 2 := by positivity
  nlinarith

/-- **Erratum counterexample for Section 4.1 transfer complexity without `1 +` (`main.tex:755`)**:
for any universal constant `C > 0`, there exist `L_f = 2`, `μ_f = 1`, `f(x) = x²/2`, strongly
convex `g(x) = μ_g x²/2` with `μ_g > 0`, `0 < ε < 1`, and
`k = 1 ≥ C * √(L_f / (μ_g + μ_f)) * log(1 / ε)` such that `APGD` (and `APGE`) on `(f̃, g̃)` fails
`Φ̃_1 ≤ ε * Φ̃_0`. -/
theorem not_apgd_apge_complexity_transfer_without_one_add :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (L_f μ_f μ_g : ℝ) (f : ℝ → ℝ) (gradf : ℝ → ℝ) (g : ℝ → EReal)
        (p₀ : ℝ × ℝ) (ε : ℝ),
        0 < L_f → TauCeti.HasLipschitzGrad L_f f gradf →
        0 < μ_f → StrongConvexOn univ μ_f f →
        TauCeti.IsProper g → Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} → LowerSemicontinuous g →
        0 < μ_g → TauCeti.IsStrongConvexEReal μ_g g →
        IsAPGDSolution gradf g 0 0 → 0 < ε → ε < 1 →
        ∀ (m : APGVariant) (k : ℕ),
          C * Real.sqrt (L_f / (μ_g + μ_f)) * Real.log (1 / ε) ≤ (k : ℝ) →
          let fT := fTilt f μ_f
          let gradfT := gradfTilt gradf μ_f
          let gT := gTilt g μ_f
          let η_x := 1 / Real.sqrt (L_f * (μ_g + μ_f))
          let η_z := Real.sqrt ((μ_g + μ_f) / L_f)
          let p := apgIter m gradfT gT η_x η_z p₀
          lyapunovPhi m fT gradfT η_x η_z 0 0 (p k).1 (p k).2 ≤
            ε * lyapunovPhi m fT gradfT η_x η_z 0 0 (p 0).1 (p 0).2 := by
  rintro ⟨C, hC, hbound⟩
  set u := max (2 / C) (24 * C ^ 2 + 1)
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hu_ge1 : 2 / C ≤ u := le_max_left _ _
  have hu_ge2 : 24 * C ^ 2 + 1 ≤ u := le_max_right _ _
  set rt : ℝ := C * u
  have hrt_ge2 : 2 ≤ rt := by
    have hmul := mul_le_mul_of_nonneg_left hu_ge1 hC.le
    have hid : C * (2 / C) = 2 := by field_simp [hC.ne']
    linarith
  have hrt_pos : 0 < rt := by linarith
  set μ_g : ℝ := 2 * rt ^ 2 - 1
  have hμ_g_pos : 0 < μ_g := by nlinarith
  have hμ_tot : μ_g + 1 = 2 * rt ^ 2 := by dsimp only [μ_g]; ring
  let f : ℝ → ℝ := fun x ↦ 1 / 2 * x ^ 2
  let gradf : ℝ → ℝ := fun x ↦ x
  let g : ℝ → EReal := fun x ↦ ((μ_g / 2 * x ^ 2 : ℝ) : EReal)
  have hf_sc : StrongConvexOn univ 1 f := apg_scalar_quad_strongConvex
  have hf_smooth : TauCeti.HasLipschitzGrad 2 f gradf := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasDerivAt f x x := by
        have hp := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
        convert hp using 1; norm_num; ring
      refine hd.hasFDerivAt.congr_fderiv ?_
      ext; simp [gradf, smul_eq_mul]
    · simp only [gradf]; linarith [norm_nonneg (x - y)]
  have hg_conv : ConvexOn ℝ univ (fun x : ℝ ↦ μ_g / 2 * x ^ 2) :=
    strongConvexOn_zero.mp (apg_scalar_quad_strongConvex.mono hμ_g_pos.le)
  have hg_epi : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := by
    simpa only [g, mem_univ, true_and, EReal.coe_le_coe_iff] using hg_conv.convex_epigraph
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp
      (by fun_prop : Continuous (fun x : ℝ ↦ μ_g / 2 * x ^ 2))).lowerSemicontinuous
  have hsol : IsAPGDSolution gradf g 0 0 := by
    refine ⟨?_, rfl⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    have h0 : 0 ≤ μ_g / 2 * x' ^ 2 := by positivity
    simpa [gradf] using h0
  let ε : ℝ := Real.exp (-u)
  have hε_pos : 0 < ε := Real.exp_pos (-u)
  have hε_lt : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
  have hsqrt_div : Real.sqrt (2 / (μ_g + 1)) = 1 / rt := by
    have hq : (2 : ℝ) / (μ_g + 1) = (1 / rt) ^ 2 := by
      rw [hμ_tot]; field_simp [hrt_pos.ne']
    rw [hq, Real.sqrt_sq (by positivity)]
  have hsqrt_mul : Real.sqrt (2 * (μ_g + 1)) = 2 * rt := by
    have hp : (2 : ℝ) * (μ_g + 1) = (2 * rt) ^ 2 := by rw [hμ_tot]; ring
    rw [hp, Real.sqrt_sq (by positivity)]
  have hk_cond : C * Real.sqrt (2 / (μ_g + 1)) * Real.log (1 / ε) ≤ ((1 : ℕ) : ℝ) := by
    rw [hsqrt_div, Real.log_div one_ne_zero hε_pos.ne', Real.log_one, zero_sub, Real.log_exp,
      neg_neg, Nat.cast_one]
    have hid : C * (1 / rt) * u = 1 := by
      dsimp only [rt]; field_simp [hC.ne', hu_pos.ne']
    exact hid.le
  have hres := hbound 2 1 μ_g f gradf g (1, 0) ε (by norm_num) hf_smooth one_pos hf_sc
    (TauCeti.isProper_coe _) hg_epi hg_lsc hμ_g_pos
    (TauCeti.isStrongConvexEReal_coe apg_scalar_quad_strongConvex) hsol hε_pos hε_lt
    .apgd 1 hk_cond
  dsimp only at hres
  have hfT_eq : fTilt f 1 = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x; simp [f, Real.norm_eq_abs, sq_abs]
  have hgradfT_eq : gradfTilt gradf 1 = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x; simp [gradf]
  have hgT_eq : gTilt g 1 = fun x : ℝ ↦ (((μ_g + 1) / 2 * x ^ 2 : ℝ) : EReal) := by
    ext x
    simp only [gTilt_def, g, ← EReal.coe_add, EReal.coe_eq_coe_iff, Real.norm_eq_abs, sq_abs]
    ring
  have hη_x_eq : 1 / Real.sqrt (2 * (μ_g + 1)) = 1 / (2 * rt) := by rw [hsqrt_mul]
  have hη_x_pos : 0 < 1 / (2 * rt) := by positivity
  have hDfT0 : ∀ z : ℝ, bregmanDivergence (fTilt f 1) z 0 = 0 := by
    intro z
    rw [bregmanDivergence_eq_inner (fTilt_hasFDerivAt 1 hf_smooth.hasFDerivAt 0) z, hfT_eq,
      hgradfT_eq]
    simp
  have hphi_eq : ∀ x z : ℝ,
      lyapunovPhi .apgd (fTilt f 1) (gradfTilt gradf 1) (1 / (2 * rt))
        (Real.sqrt ((μ_g + 1) / 2)) 0 0 x z = rt * x ^ 2 := by
    intro x z
    rw [lyapunovPhi_def, hDfT0 z, hgradfT_eq]
    simp only [sub_zero, mul_zero, add_zero, inner_zero_left, Real.norm_eq_abs, sq_abs]
    field_simp [hrt_pos.ne']
  rw [hη_x_eq, hphi_eq, hphi_eq] at hres
  simp only [apgIter_succ, apgIter_zero, apgStep_apgd, apgdStep_fst, hgradfT_eq, smul_zero,
    sub_zero, hgT_eq] at hres
  rw [apg_proxReal_scalar_quad (by positivity) hη_x_pos] at hres
  have hden_eq : 1 + 1 / (2 * rt) * (μ_g + 1) = 1 + rt := by
    rw [hμ_tot]; field_simp [hrt_pos.ne']
  rw [hden_eq, one_pow, mul_one] at hres
  have hinv_le : 1 / (1 + rt) ^ 2 ≤ ε := by
    have hmul : rt * (1 / (1 + rt) ^ 2) ≤ rt * ε := by
      simpa only [div_pow, one_pow, mul_comm ε rt] using hres
    exact le_of_mul_le_mul_left hmul hrt_pos
  have hexp_gt : (1 + rt) ^ 2 < Real.exp u := by
    have htay := Real.sum_le_exp_of_nonneg hu_pos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at htay
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac3] at htay
    have hsq_le : (1 + rt) ^ 2 ≤ 4 * C ^ 2 * u ^ 2 := by
      have h1 : 1 + rt ≤ 2 * rt := by linarith
      have h2 : (1 + rt) ^ 2 ≤ (2 * rt) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * rt) ^ 2 = 4 * C ^ 2 * u ^ 2 := by dsimp only [rt]; ring
      linarith
    have hcube : 4 * C ^ 2 * u ^ 2 < u ^ 3 / 6 := by nlinarith [sq_nonneg u]
    have hpos_terms : 0 ≤ 1 + u + u ^ 2 / 2 := by positivity
    linarith
  have heps_lt : ε < 1 / (1 + rt) ^ 2 := by
    dsimp only [ε]
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos u) (by positivity)]
    exact hexp_gt
  linarith

end StrongConvexityTransfer

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def witnessF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2

private noncomputable def witnessGradF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 4 * x 1]

private noncomputable def witnessGReal (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 / 2 - (3 * x 0 + 5 * x 1)

private noncomputable def witnessG (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (witnessGReal x : EReal)

private lemma finTwo_diag_quad_strongConvex {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 1 / 2 ≤ a₀)
    (ha₁ : 1 / 2 ≤ a₁) :
    StrongConvexOn univ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      a₀ * (x 0) ^ 2 + a₁ * (x 1) ^ 2 - (b₀ * x 0 + b₁ * x 1)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hb' : b = 1 - a := by linarith
  have h0 : (a * x 0 + b * y 0) ^ 2 = a * x 0 ^ 2 + b * y 0 ^ 2 - a * b * (x 0 - y 0) ^ 2 := by
    rw [hb']; ring
  have h1 : (a * x 1 + b * y 1) ^ 2 = a * x 1 ^ 2 + b * y 1 ^ 2 - a * b * (x 1 - y 1) ^ 2 := by
    rw [hb']; ring
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  have hlin : b₀ * (a * x 0 + b * y 0) + b₁ * (a * x 1 + b * y 1) =
      a * (b₀ * x 0 + b₁ * x 1) + b * (b₀ * y 0 + b₁ * y 1) := by ring
  nlinarith [mul_le_mul_of_nonneg_left ha₀ (mul_nonneg hab_nn (sq_nonneg (x 0 - y 0))),
    mul_le_mul_of_nonneg_left ha₁ (mul_nonneg hab_nn (sq_nonneg (x 1 - y 1)))]

private lemma witnessF_strongConvex : StrongConvexOn univ 1 witnessF := by
  have heq : witnessF = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 - (0 * x 0 + 0 * x 1) := by
    ext x; simp [witnessF]; ring
  rw [heq]; exact finTwo_diag_quad_strongConvex (by norm_num) (by norm_num)

private lemma witnessGReal_strongConvex : StrongConvexOn univ 1 witnessGReal := by
  have heq : witnessGReal = fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 - (3 * x 0 + 5 * x 1) := by
    ext x; simp [witnessGReal]; ring
  rw [heq]; exact finTwo_diag_quad_strongConvex (by norm_num) (by norm_num)

private lemma witnessF_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 4 witnessF witnessGradF := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2 / 2)
        ((x 0) • p0) x := by
      have hp := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
      have hp' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2 / 2)
          ((1 / 2 : ℝ) • ((2 • p0 x ^ (2 - 1)) • p0)) x := by
        convert hp using 1; ext z; simp [p0]; ring
      refine hp'.congr_fderiv ?_; ext v; simp [p0, smul_eq_mul]; ring
    have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 1) ^ 2)
        ((4 * x 1) • p1) x := by
      refine (((p1.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)).congr_fderiv ?_
      ext v; simp [p1, smul_eq_mul]; ring
    refine (hd0.add hd1).congr_fderiv ?_
    ext v; simp [witnessGradF, p0, p1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; ring
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow]
    simp only [witnessGradF, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs, Fin.sum_univ_two]
    change (x 0 - y 0) ^ 2 + (4 * x 1 - 4 * y 1) ^ 2 ≤
      4 ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

private lemma witnessGReal_continuous : Continuous witnessGReal := by
  unfold witnessGReal
  have hp0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hp1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  fun_prop

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: there exist anisotropic objectives
`f` and `g`, non-scalar gradient `gradf`, constants `0 < μ_g < L_f`, an explicit nonzero
primal-dual solution `(x★, z★)`, and an initial state `p₀` satisfying all hypotheses of
`apgd_apge_convergence` and `apgd_apge_complexity` simultaneously with strictly positive initial
Lyapunov energy `Φ_0 > 0` for every `m : APGVariant`. -/
theorem apgd_apge_finTwo_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (L_f μ_g : ℝ) (xStar zStar : EuclideanSpace ℝ (Fin 2))
      (p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      0 < μ_g ∧ μ_g < L_f ∧
      (¬ ∃ c : ℝ, gradf = fun x ↦ c • x) ∧
      g (WithLp.toLp 2 ![1, 0]) ≠ g (WithLp.toLp 2 ![0, 1]) ∧
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f gradf ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ p.2} ∧
      LowerSemicontinuous g ∧ TauCeti.IsStrongConvexEReal μ_g g ∧
      IsAPGDSolution gradf g xStar zStar ∧
      ∀ m : APGVariant,
        let η_x := 1 / Real.sqrt (L_f * μ_g)
        let η_z := Real.sqrt (μ_g / L_f)
        0 < lyapunovPhi m f gradf η_x η_z xStar zStar p₀.1 p₀.2 := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hg_conv_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | witnessG p.1 ≤ p.2} := by
    have hepi :=
      (strongConvexOn_zero.mp (witnessGReal_strongConvex.mono zero_le_one)).convex_epigraph
    simpa only [witnessG, mem_univ, true_and, EReal.coe_le_coe_iff] using hepi
  refine ⟨witnessF, witnessGradF, witnessG, 4, 1, xStar, xStar, (0, 0),
    zero_lt_one, by norm_num, ?_, ?_,
    strongConvexOn_zero.mp (witnessF_strongConvex.mono zero_le_one),
    witnessF_hasLipschitzGrad, TauCeti.isProper_coe witnessGReal, hg_conv_epi,
    (continuous_coe_real_ereal.comp witnessGReal_continuous).lowerSemicontinuous,
    TauCeti.isStrongConvexEReal_coe witnessGReal_strongConvex, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (congr_fun hc (WithLp.toLp 2 ![1, 0]))
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (congr_fun hc (WithLp.toLp 2 ![0, 1]))
    simp only [witnessGradF, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  · intro heq
    have hreal : witnessGReal (WithLp.toLp 2 ![1, 0]) = witnessGReal (WithLp.toLp 2 ![0, 1]) :=
      EReal.coe_eq_coe_iff.mp heq
    simp only [witnessGReal, Matrix.cons_val_zero, Matrix.cons_val_one] at hreal
    norm_num at hreal
  · refine ⟨?_, rfl⟩
    change -witnessGradF xStar ∈
      TauCeti.subdifferential (innerₗ _) (fun x ↦ (witnessGReal x : EReal)) xStar
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    simp only [witnessGReal, witnessGradF, xStar, innerₗ_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      PiLp.sub_apply, PiLp.neg_apply, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x' 0 - 1), sq_nonneg (x' 1 - 1)]
  · intro m η_x η_z
    have h41 : Real.sqrt ((4 : ℝ) * 1) = 2 := by
      rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h14 : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hη_x : η_x = 1 / 2 := by dsimp only [η_x]; rw [h41]
    have hη_z : η_z = 1 / 2 := by dsimp only [η_z]; rw [h14]
    rw [hη_x, hη_z, lyapunovPhi_def,
      bregmanDivergence_eq_inner (witnessF_hasLipschitzGrad.hasFDerivAt xStar) 0]
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - xStar‖ ^ 2 = 2 := by
      simp only [xStar, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.zero_apply,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hf0 : witnessF 0 = 0 := by simp [witnessF]
    have hfx : witnessF xStar = 5 / 2 := by
      simp only [witnessF, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hin1 : ⟪witnessGradF xStar, (0 : EuclideanSpace ℝ (Fin 2)) - xStar⟫_ℝ = -5 := by
      simp only [witnessGradF, xStar, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, PiLp.sub_apply, PiLp.zero_apply, star_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hin2 : ⟪witnessGradF 0 - witnessGradF xStar,
        (0 : EuclideanSpace ℝ (Fin 2)) - xStar⟫_ℝ = 5 := by
      simp only [witnessGradF, xStar, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, PiLp.sub_apply, PiLp.zero_apply, star_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hnorm, hf0, hfx, hin1, hin2]
    cases m <;> simp <;> norm_num

end Witnesses

end Papers.arxiv_2605_26985
