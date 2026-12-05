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

import TauCeti.Analysis.Convex.Conjugate

/-!
# One-Step Primal, Dual, and Extrapolation Descent Lemmas

One-step descent inequalities for the primal (`x`), dual (`y`), and extrapolated (`z`) updates
of `ACV-I`, `ACV-II`, `APDTR-I`, and `APDTR-II` (Appendix C, Lemmas 13–18), together with the
shared one-step `z`-update descent lemmas (Lemmas 9 and 11).

## Main declarations

- `Papers.arxiv_2605_26985.descent_z_extrap`, `Papers.arxiv_2605_26985.descent_z_plain`:
  one-step `z`-descent lemmas.
- `Papers.arxiv_2605_26985.descent_acvI_x`,
  `Papers.arxiv_2605_26985.descent_acvI_x_smooth`: Lemma 13 (`ACV-I` primal descent).
- `Papers.arxiv_2605_26985.descent_acvI_y`: Lemma 14 (`ACV-I` / `APDTR-I` dual descent).
- `Papers.arxiv_2605_26985.descent_acvII_x`,
  `Papers.arxiv_2605_26985.descent_acvII_x_smooth`: Lemma 15 (`ACV-II` primal descent).
- `Papers.arxiv_2605_26985.descent_acvII_y`: Lemma 16 (`ACV-II` / `APDTR-II` dual descent).
- `Papers.arxiv_2605_26985.descent_apdtrI_x`,
  `Papers.arxiv_2605_26985.descent_apdtrI_x_smooth`: Lemma 17 (`APDTR-I` primal descent).
- `Papers.arxiv_2605_26985.descent_apdtrII_x`,
  `Papers.arxiv_2605_26985.descent_apdtrII_x_smooth`: Lemma 18 (`APDTR-II` primal descent).

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Appendix B:
  - Lemma 9: `descent_z_extrap`.
  - Lemma 11: `descent_z_plain`.
- Appendix C:
  - Lemma 13: `descent_acvI_x`, `descent_acvI_x_smooth`.
  - Lemma 14: `descent_acvI_y`.
  - Lemma 15: `descent_acvII_x`, `descent_acvII_x_smooth`.
  - Lemma 16: `descent_acvII_y`.
  - Lemma 17: `descent_apdtrI_x`,
    `descent_apdtrI_x_smooth`.
  - Lemma 18: `descent_apdtrII_x`,
    `descent_apdtrII_x_smooth`.

## Formalization Notes

None in Appendix C or the `z`-update descent lemmas of this module.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

/-! ### Private algebraic, smoothness, and proximal helpers -/

private lemma inner_split_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u a b c : H) :
    ⟪u, b - c⟫_ℝ = ⟪u, a - c⟫_ℝ + ⟪u, b - a⟫_ℝ := by
  rw [← inner_add_right]; congr 1; abel

private lemma inner_split_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c u : H) :
    ⟪b - c, u⟫_ℝ = ⟪a - c, u⟫_ℝ + ⟪b - a, u⟫_ℝ := by
  rw [← inner_add_left]; congr 1; abel

private lemma inner_two_sub_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c u : H) :
    ⟪((2 : ℝ) • b - a) - c, u⟫_ℝ = ⟪b - c, u⟫_ℝ + ⟪b - a, u⟫_ℝ := by
  have hvec : ((2 : ℝ) • b - a) - c = (b - c) + (b - a) := by rw [two_smul]; abel
  rw [hvec, inner_add_left]

private lemma inner_adjoint_two_sub {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (y yNext yStar : H₂) (u : H₁) :
    ⟪ContinuousLinearMap.adjoint K (((2 : ℝ) • yNext - y) - yStar), u⟫_ℝ =
      ⟪ContinuousLinearMap.adjoint K (yNext - yStar), u⟫_ℝ +
        ⟪ContinuousLinearMap.adjoint K (yNext - y), u⟫_ℝ := by
  have hvec : ((2 : ℝ) • yNext - y) - yStar = (yNext - yStar) + (yNext - y) := by
    rw [two_smul]; abel
  rw [hvec, map_add, inner_add_left]

private lemma convex_epigraph_coe {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → ℝ} (hφ : ConvexOn ℝ univ φ) :
    Convex ℝ {p : H × ℝ | (φ p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  calc
    φ (a • p.1 + b • q.1) ≤ a * φ p.1 + b * φ q.1 := hφ.2 (mem_univ _) (mem_univ _) ha hb hab
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)

private lemma half_div_norm_sub_sq_three_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {η : ℝ} (hη : η ≠ 0) (a b c : H) :
    1 / (2 * η) * ‖b - c‖ ^ 2 =
      1 / (2 * η) * ‖a - c‖ ^ 2 + 1 / η * ⟪b - a, b - c⟫_ℝ - 1 / (2 * η) * ‖b - a‖ ^ 2 := by
  have hnorm : ‖a - c‖ ^ 2 = ‖b - c‖ ^ 2 - 2 * ⟪b - a, b - c⟫_ℝ + ‖b - a‖ ^ 2 := by
    rw [show a - c = (b - c) - (b - a) by abel, norm_sub_sq_real,
      real_inner_comm (b - c) (b - a)]
  rw [hnorm]
  field_simp [hη]; ring

private lemma inner_grad_sub_eq_bregman_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {gradφ : H → H}
    (hdiff : ∀ z : H, HasFDerivAt φ (innerSL ℝ (gradφ z)) z) (x y : H) :
    ⟪gradφ x - gradφ y, x - y⟫_ℝ = bregmanDivergence φ x y + bregmanDivergence φ y x := by
  rw [bregmanDivergence_eq_inner (hdiff y) x, bregmanDivergence_eq_inner (hdiff x) y,
    show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]
  ring

private lemma div_bregman_three_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {gradf : H → H}
    (hf_diff : ∀ z : H, HasFDerivAt f (innerSL ℝ (gradf z)) z) (η_z : ℝ) (z zNext zStar : H) :
    1 / η_z * bregmanDivergence f zNext zStar =
      1 / η_z * bregmanDivergence f z zStar +
        1 / η_z * ⟪gradf zNext - gradf zStar, zNext - z⟫_ℝ -
        1 / η_z * bregmanDivergence f z zNext := by
  rw [bregman_three_point_inner hf_diff zNext z zStar]; ring

private lemma grad_sub_inner_ge_strong_smooth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ L : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hφ_sc : StrongConvexOn univ μ φ)
    (hφ_smooth : TauCeti.HasLipschitzGrad L φ gradφ) (x y : H) :
    (μ / 2) * ‖x - y‖ ^ 2 + 1 / (2 * L) * ‖gradφ x - gradφ y‖ ^ 2 ≤
      ⟪gradφ x - gradφ y, x - y⟫_ℝ := by
  have hφ_conv : ConvexOn ℝ univ φ := strongConvexOn_zero.mp (hφ_sc.mono hμ)
  have h1 := strong_convexity_bregman_lower hφ_sc hφ_smooth.hasFDerivAt x y
  have h2 := (smoothness_bregman hL hφ_conv hφ_smooth y x).1
  rw [norm_sub_rev] at h2
  have hsum := inner_grad_sub_eq_bregman_add hφ_smooth.hasFDerivAt x y
  linarith

private lemma z_convex_comb_sub_vec {E : Type*} [AddCommGroup E] [Module ℝ E]
    {η : ℝ} (hη : 0 < η) (z w : E) :
    let zNext := (1 / (1 + η)) • z + (η / (1 + η)) • w
    zNext - z = -η • (zNext - w) := by
  intro zNext
  have h1 : (1 + η : ℝ) ≠ 0 := by positivity
  have hc1 : (1 + η) * (1 / (1 + η)) = 1 := by field_simp
  have hc2 : (1 + η) * (η / (1 + η)) = η := by field_simp
  have hid2 : zNext + η • zNext = z + η • w := by
    calc
      zNext + η • zNext = (1 + η) • zNext := by rw [add_smul, one_smul]
      _ = z + η • w := by
        dsimp [zNext]
        rw [smul_add, smul_smul, smul_smul, hc1, hc2, one_smul]
  calc
    zNext - z = (zNext + η • zNext) - z - η • zNext := by abel
    _ = (z + η • w) - z - η • zNext := by rw [hid2]
    _ = -η • (zNext - w) := by rw [neg_smul, smul_sub]; abel

private lemma abs_inner_grad_sub_le_bregman_add_norm_sq {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] {L_f η_x η_z a_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hη_x : 0 < η_x) (hη_z : 0 < η_z) (ha_z : 0 < a_z)
    (z zNext x xNext : H₁) :
    |⟪gradf zNext - gradf z, xNext - x⟫_ℝ| ≤
      (a_z / η_z) * bregmanDivergence f z zNext +
        L_f * η_x * η_z * (1 / (2 * a_z * η_x) * ‖xNext - x‖ ^ 2) := by
  have hC : 0 < a_z / (L_f * η_z) := by positivity
  have hfy := abs_real_inner_le_half_sq hC (gradf zNext - gradf z) (xNext - x)
  have hsm := (smoothness_bregman hL_f hf_conv hf_smooth z zNext).1
  rw [norm_sub_rev] at hsm
  have hmul := mul_le_mul_of_nonneg_left hsm (by positivity : 0 ≤ a_z / η_z)
  have heq1 : (a_z / (L_f * η_z)) / 2 * ‖gradf zNext - gradf z‖ ^ 2 =
      (a_z / η_z) * (1 / (2 * L_f) * ‖gradf zNext - gradf z‖ ^ 2) := by
    field_simp [hL_f.ne', hη_z.ne']
  have heq2 : 1 / (2 * (a_z / (L_f * η_z))) * ‖xNext - x‖ ^ 2 =
      L_f * η_x * η_z * (1 / (2 * a_z * η_x) * ‖xNext - x‖ ^ 2) := by
    field_simp [hL_f.ne', hη_x.ne', hη_z.ne', ha_z.ne']
  rw [heq1, heq2] at hfy
  linarith

private lemma abs_inner_sub_adjoint_le_norm_sq {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {η_x η_y a_y : ℝ} (hη_x : 0 < η_x) (hη_y : 0 < η_y) (ha_y : 0 < a_y)
    (y yNext : H₂) (x xNext : H₁) :
    |⟪yNext - y, K (xNext - x)⟫_ℝ| ≤
      (a_y / (2 * η_y)) * ‖yNext - y‖ ^ 2 +
        ‖K‖ ^ 2 * η_x * η_y * (1 / (2 * a_y * η_x) * ‖xNext - x‖ ^ 2) := by
  have hC : 0 < a_y / η_y := by positivity
  have hfy := abs_real_inner_le_half_sq hC (yNext - y) (K (xNext - x))
  have hK : ‖K (xNext - x)‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖xNext - x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm (xNext - x)) 2
    rwa [mul_pow] at hsq
  have hmul := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 1 / (2 * (a_y / η_y)))
  have heq1 : (a_y / η_y) / 2 * ‖yNext - y‖ ^ 2 = (a_y / (2 * η_y)) * ‖yNext - y‖ ^ 2 := by ring
  have heq2 : 1 / (2 * (a_y / η_y)) * (‖K‖ ^ 2 * ‖xNext - x‖ ^ 2) =
      ‖K‖ ^ 2 * η_x * η_y * (1 / (2 * a_y * η_x) * ‖xNext - x‖ ^ 2) := by
    field_simp [hη_x.ne', hη_y.ne', ha_y.ne']
  rw [heq1] at hfy
  linarith

/-! ### One-step `z`-update descent lemmas (Lemmas 9 and 11) -/

section ZDescent

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- One-step descent inequality for the extrapolated `z`-update
`zNext = (1 / (1 + η_z)) • z + (η_z / (1 + η_z)) • (2 • xNext - x)`. -/
theorem descent_z_extrap {L_f : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    {η_x η_z a_z : ℝ} (hη_x : 0 < η_x) (hη_z : 0 < η_z) (ha_z : 0 < a_z)
    {xStar zStar : H₁} (hxz : xStar = zStar) (x xNext z zNext : H₁)
    (hz : zNext = (1 / (1 + η_z)) • z + (η_z / (1 + η_z)) • ((2 : ℝ) • xNext - x)) :
    1 / η_z * bregmanDivergence f zNext zStar ≤
      1 / η_z * bregmanDivergence f z zStar - bregmanDivergence f zNext zStar +
        ⟪gradf zNext - gradf zStar, xNext - xStar⟫_ℝ -
        (1 - a_z) / η_z * bregmanDivergence f z zNext -
        bregmanDivergence f zStar zNext +
        ⟪gradf z - gradf zStar, xNext - x⟫_ℝ +
        L_f * η_x * η_z * (1 / (2 * a_z * η_x) * ‖xNext - x‖ ^ 2) := by
  have hvec : zNext - z = -η_z • (zNext - ((2 : ℝ) • xNext - x)) := by
    rw [hz]; exact z_convex_comb_sub_vec hη_z z ((2 : ℝ) • xNext - x)
  have hsplit_vec :
      zNext - ((2 : ℝ) • xNext - x) = (zNext - zStar) - (xNext - x) - (xNext - xStar) := by
    subst hxz; rw [two_smul]; abel
  have hinner_z : 1 / η_z * ⟪gradf zNext - gradf zStar, zNext - z⟫_ℝ =
      -⟪gradf zNext - gradf zStar, zNext - zStar⟫_ℝ +
        ⟪gradf zNext - gradf zStar, xNext - x⟫_ℝ +
        ⟪gradf zNext - gradf zStar, xNext - xStar⟫_ℝ := by
    rw [hvec, inner_smul_right, hsplit_vec, inner_sub_right, inner_sub_right]
    have hη0 : η_z ≠ 0 := hη_z.ne'
    field_simp [hη0]; ring
  have hsym := inner_grad_sub_eq_bregman_add hf_smooth.hasFDerivAt zNext zStar
  have hsplit_g := inner_split_left (gradf z) (gradf zNext) (gradf zStar) (xNext - x)
  have ht1 :=
    (abs_le.mp (abs_inner_grad_sub_le_bregman_add_norm_sq hL_f hf_conv hf_smooth hη_x hη_z
      ha_z z zNext x xNext)).2
  have h3_div := div_bregman_three_point hf_smooth.hasFDerivAt η_z z zNext zStar
  have hlin : 1 / η_z * bregmanDivergence f zNext zStar ≤
      1 / η_z * bregmanDivergence f z zStar - bregmanDivergence f zNext zStar +
        ⟪gradf zNext - gradf zStar, xNext - xStar⟫_ℝ -
        1 / η_z * bregmanDivergence f z zNext +
        (a_z / η_z) * bregmanDivergence f z zNext -
        bregmanDivergence f zStar zNext +
        ⟪gradf z - gradf zStar, xNext - x⟫_ℝ +
        L_f * η_x * η_z * (1 / (2 * a_z * η_x) * ‖xNext - x‖ ^ 2) := by
    linarith
  exact hlin.trans_eq (by ring)

/-- One-step descent inequality for the unextrapolated `z`-update
`zNext = (1 / (1 + η_z)) • z + (η_z / (1 + η_z)) • x`. -/
theorem descent_z_plain {L_f : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    {η_x η_z a_z : ℝ} (hη_x : 0 < η_x) (hη_z : 0 < η_z) (ha_z : 0 < a_z)
    {xStar zStar : H₁} (hxz : xStar = zStar) (x xNext z zNext : H₁)
    (hz : zNext = (1 / (1 + η_z)) • z + (η_z / (1 + η_z)) • x) :
    1 / η_z * bregmanDivergence f zNext zStar ≤
      1 / η_z * bregmanDivergence f z zStar - bregmanDivergence f zNext zStar -
        (1 - a_z) / η_z * bregmanDivergence f z zNext +
        ⟪gradf z - gradf zStar, x - xStar⟫_ℝ +
        ⟪gradf zNext - gradf z, xNext - xStar⟫_ℝ -
        bregmanDivergence f zStar zNext +
        L_f * η_x * η_z * (1 / (2 * a_z * η_x) * ‖xNext - x‖ ^ 2) := by
  have hvec : zNext - z = -η_z • (zNext - x) := by
    rw [hz]; exact z_convex_comb_sub_vec hη_z z x
  have hsplit_vec : zNext - x = (zNext - zStar) - (x - xStar) := by subst hxz; abel
  have hinner_z : 1 / η_z * ⟪gradf zNext - gradf zStar, zNext - z⟫_ℝ =
      -⟪gradf zNext - gradf zStar, zNext - zStar⟫_ℝ +
        ⟪gradf zNext - gradf zStar, x - xStar⟫_ℝ := by
    rw [hvec, inner_smul_right, hsplit_vec, inner_sub_right]
    have hη0 : η_z ≠ 0 := hη_z.ne'
    field_simp [hη0]; ring
  have hsym := inner_grad_sub_eq_bregman_add hf_smooth.hasFDerivAt zNext zStar
  have h1 := inner_split_left (gradf z) (gradf zNext) (gradf zStar) (x - xStar)
  have h2 := inner_split_right (gradf zNext - gradf z) x xNext xStar
  have ht1 :=
    (abs_le.mp (abs_inner_grad_sub_le_bregman_add_norm_sq hL_f hf_conv hf_smooth hη_x hη_z
      ha_z z zNext x xNext)).1
  have h3_div := div_bregman_three_point hf_smooth.hasFDerivAt η_z z zNext zStar
  have hlin : 1 / η_z * bregmanDivergence f zNext zStar ≤
      1 / η_z * bregmanDivergence f z zStar - bregmanDivergence f zNext zStar -
        1 / η_z * bregmanDivergence f z zNext +
        (a_z / η_z) * bregmanDivergence f z zNext +
        ⟪gradf z - gradf zStar, x - xStar⟫_ℝ +
        ⟪gradf zNext - gradf z, xNext - xStar⟫_ℝ -
        bregmanDivergence f zStar zNext +
        L_f * η_x * η_z * (1 / (2 * a_z * η_x) * ‖xNext - x‖ ^ 2) := by
    linarith
  exact hlin.trans_eq (by ring)

end ZDescent

/-! ### Private primal and dual proximal descent helpers -/

section PrimalDualDescent

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma prox_x_step_identity {g : H₁ → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {η_x : ℝ} (hη_x : 0 < η_x)
    {x xNext v : H₁} (hx : xNext = proxReal g η_x (x - η_x • v)) :
    ∃ p ∈ TauCeti.subdifferential (innerₗ H₁) g xNext,
      xNext - x = -η_x • (p + v) ∧
      ∀ xStar : H₁, 1 / η_x * ⟪xNext - x, xNext - xStar⟫_ℝ = -⟪p + v, xNext - xStar⟫_ℝ := by
  have hη0 : η_x ≠ 0 := hη_x.ne'
  have hmul : η_x * η_x⁻¹ = 1 := mul_inv_cancel₀ hη0
  have hvec : xNext - x = -η_x • (η_x⁻¹ • ((x - η_x • v) - xNext) + v) := by
    rw [neg_smul, smul_add, smul_smul, hmul, one_smul]; abel
  refine ⟨η_x⁻¹ • ((x - η_x • v) - xNext),
    (eq_proxReal_iff_mem_subdifferential hg_prop hg_conv hg_lsc hη_x).mp hx, hvec, fun xStar ↦ ?_⟩
  rw [hvec, inner_smul_left]
  simp only [RCLike.conj_to_real]
  field_simp [hη0]

private lemma prox_x_step_smooth_eq {g : H₁ → ℝ} {gradg : H₁ → H₁}
    (hg_conv : ConvexOn ℝ univ g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    {η_x : ℝ} (hη_x : 0 < η_x) {x xNext v : H₁}
    (hx : xNext = proxReal (fun z ↦ (g z : EReal)) η_x (x - η_x • v)) :
    xNext - x = -η_x • (gradg xNext + v) := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z ↦ (hg_diff z).continuousAt
  obtain ⟨p, hp, hvec, _⟩ := prox_x_step_identity (TauCeti.isProper_coe g)
    (convex_epigraph_coe hg_conv) (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
    hη_x hx
  have hp_eq : p = gradg xNext :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hg_conv (hg_diff xNext)).mp hp
  rwa [hp_eq] at hvec

private lemma prox_x_descent_nonsmooth {gradf : H₁ → H₁} {g : H₁ → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {μ_g : ℝ} (hg_sc : TauCeti.IsStrongConvexEReal μ_g g)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar)
    {x xNext uTilde : H₁} {yTilde : H₂}
    (hx : xNext = proxReal g η_x (x - η_x • ContinuousLinearMap.adjoint K yTilde - η_x • uTilde)) :
    1 / (2 * η_x) * ‖xNext - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖x - xStar‖ ^ 2 - μ_g * ‖xNext - xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖xNext - x‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K (yTilde - yStar), xNext - xStar⟫_ℝ -
        ⟪uTilde - gradf zStar, xNext - xStar⟫_ℝ := by
  have hx' : xNext =
      proxReal g η_x (x - η_x • (ContinuousLinearMap.adjoint K yTilde + uTilde)) := by
    rw [smul_add, ← sub_sub]; exact hx
  obtain ⟨p, hp, _, hinner⟩ := prox_x_step_identity hg_prop hg_conv hg_lsc hη_x hx'
  have hnorm := half_div_norm_sub_sq_three_point hη_x.ne' x xNext xStar
  have hsplit : p + (ContinuousLinearMap.adjoint K yTilde + uTilde) =
      (p - -(ContinuousLinearMap.adjoint K yStar + gradf zStar)) +
        ContinuousLinearMap.adjoint K (yTilde - yStar) + (uTilde - gradf zStar) := by
    rw [map_sub]; abel
  have hsc := strong_convexity_subdifferential_mono hg_sc hp hsol.1
  rw [hinner xStar, hsplit, inner_add_left, inner_add_left] at hnorm
  linarith

private lemma prox_x_descent_smooth {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {μ_g L_g : ℝ} (hμ_g : 0 ≤ μ_g) (hL_g : 0 < L_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun z ↦ (g z : EReal)) h K xStar yStar zStar)
    {x xNext uTilde : H₁} {yTilde : H₂}
    (hx : xNext =
      proxReal (fun z ↦ (g z : EReal)) η_x
        (x - η_x • ContinuousLinearMap.adjoint K yTilde - η_x • uTilde)) :
    1 / (2 * η_x) * ‖xNext - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖x - xStar‖ ^ 2 - (μ_g / 2) * ‖xNext - xStar‖ ^ 2 -
        1 / (2 * L_g) * ‖gradg xNext - gradg xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖xNext - x‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K (yTilde - yStar), xNext - xStar⟫_ℝ -
        ⟪uTilde - gradf zStar, xNext - xStar⟫_ℝ := by
  have hg_conv : ConvexOn ℝ univ g := strongConvexOn_zero.mp (hg_sc.mono hμ_g)
  have hx' : xNext =
      proxReal (fun z ↦ (g z : EReal)) η_x
        (x - η_x • (ContinuousLinearMap.adjoint K yTilde + uTilde)) := by
    rw [smul_add, ← sub_sub]; exact hx
  obtain ⟨p, hp, _, hinner⟩ := prox_x_step_identity (TauCeti.isProper_coe g)
    (convex_epigraph_coe hg_conv)
    (continuous_coe_real_ereal.comp hg_smooth.continuous).lowerSemicontinuous hη_x hx'
  have hp_eq : p = gradg xNext :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      hg_conv (hg_smooth.hasFDerivAt xNext)).mp hp
  have hpStar_eq : -(ContinuousLinearMap.adjoint K yStar + gradf zStar) = gradg xStar :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      hg_conv (hg_smooth.hasFDerivAt xStar)).mp hsol.1
  have hnorm := half_div_norm_sub_sq_three_point hη_x.ne' x xNext xStar
  have hsplit : p + (ContinuousLinearMap.adjoint K yTilde + uTilde) =
      (gradg xNext - gradg xStar) +
        ContinuousLinearMap.adjoint K (yTilde - yStar) + (uTilde - gradf zStar) := by
    rw [hp_eq, ← hpStar_eq, map_sub]; abel
  have hsc := grad_sub_inner_ge_strong_smooth hμ_g hL_g hg_sc hg_smooth xNext xStar
  rw [hinner xStar, hsplit, inner_add_left, inner_add_left] at hnorm
  linarith

private lemma prox_y_step_identity {h : H₂ → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {η_y : ℝ} (hη_y : 0 < η_y)
    {y yNext w : H₂} (hy : yNext = proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y
      (y + η_y • w)) :
    ∃ q ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) yNext,
      yNext - y = η_y • (w - q) := by
  have hConj_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  have hConj_conv := TauCeti.convex_epigraph_fenchelConjugate (B := innerₗ H₂) h
  have hConj_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h
  have hmul : η_y * η_y⁻¹ = 1 := mul_inv_cancel₀ hη_y.ne'
  refine ⟨η_y⁻¹ • ((y + η_y • w) - yNext),
    (eq_proxReal_iff_mem_subdifferential hConj_prop hConj_conv hConj_lsc hη_y).mp hy, ?_⟩
  rw [smul_sub, smul_smul, hmul, one_smul]; abel

/-! ### Smooth `g` optimality and primal-step gradient identities -/

/-- When `g` is differentiable and convex on `H₁`, the primal optimality inclusion of
`\label{eq:main_optimality_condition}` simplifies to `gradg x★ = -(K† y★ + gradf z★)`. -/
theorem grad_eq_neg_adjoint_add_of_isPrimalDualSolution {gradf : H₁ → H₁} {g : H₁ → ℝ}
    {gradg : H₁ → H₁} (hg_conv : ConvexOn ℝ univ g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x) {h : H₂ → EReal}
    {K : H₁ →L[ℝ] H₂} {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar) :
    gradg xStar = -(ContinuousLinearMap.adjoint K yStar + gradf zStar) :=
  ((TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
    hg_conv (hg_diff xStar)).mp hsol.1).symm

/-- Gradient identity `x^{k+1} - x^k = -η_x (∇g(x^{k+1}) + K† y^k + ∇f(z^k))` for `ACV-I`. -/
theorem acvIStep_fst_sub_eq {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    (hg_conv : ConvexOn ℝ univ g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    (s : H₁ × H₂ × H₁) :
    (acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1 =
      -η_x • (gradg (acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 +
        ContinuousLinearMap.adjoint K s.2.1 + gradf s.2.2) := by
  have hx := prox_x_step_smooth_eq hg_conv hg_diff hη_x
    (x := s.1) (xNext := (acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1)
    (v := ContinuousLinearMap.adjoint K s.2.1 + gradf s.2.2)
    (by rw [acvIStep_fst, smul_add, ← sub_sub])
  rwa [add_assoc]

/-- Gradient identity `x^{k+1} - x^k = -η_x (∇g(x^{k+1}) + K†(2 y^{k+1} - y^k) + ∇f(z^k))`
for `ACV-II`. -/
theorem acvIIStep_fst_sub_eq {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    (hg_conv : ConvexOn ℝ univ g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    (s : H₁ × H₂ × H₁) :
    (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1 =
      -η_x • (gradg (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 +
        ContinuousLinearMap.adjoint K
          ((2 : ℝ) • (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 - s.2.1) +
        gradf s.2.2) := by
  have hx := prox_x_step_smooth_eq hg_conv hg_diff hη_x
    (x := s.1)
    (xNext := (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1)
    (v := ContinuousLinearMap.adjoint K
      ((2 : ℝ) • (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 - s.2.1) +
      gradf s.2.2)
    (by rw [acvIIStep_fst, smul_add, ← sub_sub])
  rwa [add_assoc]

/-- Gradient identity `x^{k+1} - x^k = -η_x (∇g(x^{k+1}) + K† y^k + (2 ∇f(z^{k+1}) - ∇f(z^k)))`
for `APDTR-I`. -/
theorem apdtrIStep_fst_sub_eq {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    (hg_conv : ConvexOn ℝ univ g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    (s : H₁ × H₂ × H₁) :
    (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1 =
      -η_x • (gradg (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 +
        ContinuousLinearMap.adjoint K s.2.1 +
        ((2 : ℝ) • gradf (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2 -
          gradf s.2.2)) := by
  have hx := prox_x_step_smooth_eq hg_conv hg_diff hη_x
    (x := s.1)
    (xNext := (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1)
    (v := ContinuousLinearMap.adjoint K s.2.1 +
      ((2 : ℝ) • gradf (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2 -
        gradf s.2.2))
    (by rw [apdtrIStep_fst, smul_add, ← sub_sub])
  rwa [add_assoc]

/-- Gradient identity
`x^{k+1} - x^k = -η_x (∇g(x^{k+1}) + K†(2 y^{k+1} - y^k) + (2 ∇f(z^{k+1}) - ∇f(z^k)))`
for `APDTR-II`. -/
theorem apdtrIIStep_fst_sub_eq {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    (hg_conv : ConvexOn ℝ univ g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    (s : H₁ × H₂ × H₁) :
    (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1 =
      -η_x • (gradg (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 +
        ContinuousLinearMap.adjoint K
          ((2 : ℝ) • (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 -
            s.2.1) +
        ((2 : ℝ) • gradf (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2 -
          gradf s.2.2)) := by
  have hx := prox_x_step_smooth_eq hg_conv hg_diff hη_x
    (x := s.1)
    (xNext := (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1)
    (v := ContinuousLinearMap.adjoint K
      ((2 : ℝ) • (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 - s.2.1) +
      ((2 : ℝ) • gradf (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2 -
        gradf s.2.2))
    (by rw [apdtrIIStep_fst, smul_add, ← sub_sub])
  rwa [add_assoc]

/-! ### Descent lemmas for `ACV-I` and `ACV-II` -/

/-- **Primal descent lemma for `ACV-I`, nonsmooth `g`**:
for `μ_g`-strongly convex `g`, one step of `acvIStep` satisfies the primal descent bound. -/
theorem descent_acvI_x {gradf : H₁ → H₁} {g : H₁ → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {μ_g : ℝ} (hg_sc : TauCeti.IsStrongConvexEReal μ_g g)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar) (s : H₁ × H₂ × H₁) :
    1 / (2 * η_x) * ‖(acvIStep gradf g h K η_x η_y η_z s).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖s.1 - xStar‖ ^ 2 -
        μ_g * ‖(acvIStep gradf g h K η_x η_y η_z s).1 - xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(acvIStep gradf g h K η_x η_y η_z s).1 - s.1‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K (s.2.1 - yStar), s.1 - xStar⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint K (s.2.1 - yStar),
          (acvIStep gradf g h K η_x η_y η_z s).1 - s.1⟫_ℝ -
        ⟪gradf s.2.2 - gradf zStar, s.1 - xStar⟫_ℝ -
        ⟪gradf s.2.2 - gradf zStar, (acvIStep gradf g h K η_x η_y η_z s).1 - s.1⟫_ℝ := by
  have hbase := prox_x_descent_nonsmooth hg_prop hg_conv hg_lsc hg_sc hη_x hsol
    (acvIStep_fst gradf g h K η_x η_y η_z s)
  have hK := inner_split_right (ContinuousLinearMap.adjoint K (s.2.1 - yStar))
    s.1 (acvIStep gradf g h K η_x η_y η_z s).1 xStar
  have hf := inner_split_right (gradf s.2.2 - gradf zStar)
    s.1 (acvIStep gradf g h K η_x η_y η_z s).1 xStar
  linarith

/-- **Primal descent lemma for `ACV-I`, `L_g`-smooth `g`**:
when `g` is `μ_g`-strongly convex (`0 ≤ μ_g`) and `L_g`-smooth (`0 < L_g`), `acvIStep` gains
the `(1 / (2 * L_g)) * ‖∇g(x^{k+1}) - ∇g(x★)‖^2` gradient-difference term. -/
theorem descent_acvI_x_smooth {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {μ_g L_g : ℝ} (hμ_g : 0 ≤ μ_g) (hL_g : 0 < L_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s : H₁ × H₂ × H₁) :
    1 / (2 * η_x) *
        ‖(acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖s.1 - xStar‖ ^ 2 -
        (μ_g / 2) * ‖(acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar‖ ^ 2 -
        1 / (2 * L_g) *
          ‖gradg (acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - gradg xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K (s.2.1 - yStar), s.1 - xStar⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint K (s.2.1 - yStar),
          (acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1⟫_ℝ -
        ⟪gradf s.2.2 - gradf zStar, s.1 - xStar⟫_ℝ -
        ⟪gradf s.2.2 - gradf zStar,
          (acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1⟫_ℝ := by
  have hbase := prox_x_descent_smooth hμ_g hL_g hg_sc hg_smooth hη_x hsol
    (acvIStep_fst gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s)
  have hK := inner_split_right (ContinuousLinearMap.adjoint K (s.2.1 - yStar))
    s.1 (acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 xStar
  have hf := inner_split_right (gradf s.2.2 - gradf zStar)
    s.1 (acvIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 xStar
  linarith

/-- **Dual descent lemma for `ACV-I` and `APDTR-I`**:
for `yNext = proxReal h* η_y (y + η_y • K (2 • xNext - x))` with `μ_hConj`-strongly convex `h*`
and any `a_y > 0`, the dual iterate satisfies the one-step descent inequality. -/
theorem descent_acvI_y {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {μ_hConj : ℝ}
    (hh_sc : TauCeti.IsStrongConvexEReal μ_hConj (TauCeti.fenchelConjugate (innerₗ H₂) h))
    {K : H₁ →L[ℝ] H₂} {η_x η_y a_y : ℝ} (hη_x : 0 < η_x) (hη_y : 0 < η_y) (ha_y : 0 < a_y)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar)
    (x xNext : H₁) (y yNext : H₂)
    (hy : yNext = proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y
      (y + η_y • K ((2 : ℝ) • xNext - x))) :
    1 / (2 * η_y) * ‖yNext - yStar‖ ^ 2 ≤
      1 / (2 * η_y) * ‖y - yStar‖ ^ 2 - μ_hConj * ‖yNext - yStar‖ ^ 2 -
        (1 - a_y) / (2 * η_y) * ‖yNext - y‖ ^ 2 +
        ⟪yNext - yStar, K (xNext - xStar)⟫_ℝ +
        ⟪y - yStar, K (xNext - x)⟫_ℝ +
        ‖K‖ ^ 2 * η_x * η_y * (1 / (2 * a_y * η_x) * ‖xNext - x‖ ^ 2) := by
  obtain ⟨q, hq, hvec⟩ := prox_y_step_identity hh_prop hh_conv hh_lsc hη_y hy
  have hη0 : η_y ≠ 0 := hη_y.ne'
  have hnorm := half_div_norm_sub_sq_three_point hη0 y yNext yStar
  have hinner_y : 1 / η_y * ⟪yNext - y, yNext - yStar⟫_ℝ =
      -⟪q - K xStar, yNext - yStar⟫_ℝ +
        ⟪yNext - yStar, K (xNext - xStar)⟫_ℝ +
        ⟪yNext - yStar, K (xNext - x)⟫_ℝ := by
    have hsplit : K ((2 : ℝ) • xNext - x) - q =
        -(q - K xStar) + K (xNext - xStar) + K (xNext - x) := by
      rw [map_sub, map_smul, map_sub, map_sub, two_smul]; abel
    rw [hvec, inner_smul_left, hsplit]
    simp only [RCLike.conj_to_real]
    rw [inner_add_left, inner_add_left, inner_neg_left,
      real_inner_comm (K (xNext - xStar)) (yNext - yStar),
      real_inner_comm (K (xNext - x)) (yNext - yStar)]
    field_simp [hη0]
  have hsc := strong_convexity_subdifferential_mono hh_sc hq hsol.2.1
  have hsplit_inner := inner_split_left y yNext yStar (K (xNext - x))
  have ht1 :=
    (abs_le.mp (abs_inner_sub_adjoint_le_norm_sq K hη_x hη_y ha_y y yNext x xNext)).2
  have hlin : 1 / (2 * η_y) * ‖yNext - yStar‖ ^ 2 ≤
      1 / (2 * η_y) * ‖y - yStar‖ ^ 2 - μ_hConj * ‖yNext - yStar‖ ^ 2 -
        1 / (2 * η_y) * ‖yNext - y‖ ^ 2 +
        (a_y / (2 * η_y)) * ‖yNext - y‖ ^ 2 +
        ⟪yNext - yStar, K (xNext - xStar)⟫_ℝ +
        ⟪y - yStar, K (xNext - x)⟫_ℝ +
        ‖K‖ ^ 2 * η_x * η_y * (1 / (2 * a_y * η_x) * ‖xNext - x‖ ^ 2) := by
    linarith
  exact hlin.trans_eq (by ring)

/-- **Primal descent lemma for `ACV-II`, nonsmooth `g`**:
for `μ_g`-strongly convex `g`, one step of `acvIIStep` satisfies the primal descent bound. -/
theorem descent_acvII_x {gradf : H₁ → H₁} {g : H₁ → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {μ_g : ℝ} (hg_sc : TauCeti.IsStrongConvexEReal μ_g g)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar) (s : H₁ × H₂ × H₁) :
    1 / (2 * η_x) * ‖(acvIIStep gradf g h K η_x η_y η_z s).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖s.1 - xStar‖ ^ 2 -
        μ_g * ‖(acvIIStep gradf g h K η_x η_y η_z s).1 - xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(acvIIStep gradf g h K η_x η_y η_z s).1 - s.1‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K ((acvIIStep gradf g h K η_x η_y η_z s).2.1 - yStar),
          (acvIIStep gradf g h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint K ((acvIIStep gradf g h K η_x η_y η_z s).2.1 - s.2.1),
          (acvIIStep gradf g h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪gradf s.2.2 - gradf zStar, s.1 - xStar⟫_ℝ -
        ⟪gradf s.2.2 - gradf zStar, (acvIIStep gradf g h K η_x η_y η_z s).1 - s.1⟫_ℝ := by
  have hbase := prox_x_descent_nonsmooth hg_prop hg_conv hg_lsc hg_sc hη_x hsol
    (acvIIStep_fst gradf g h K η_x η_y η_z s)
  have hK := inner_adjoint_two_sub K s.2.1 (acvIIStep gradf g h K η_x η_y η_z s).2.1 yStar
    ((acvIIStep gradf g h K η_x η_y η_z s).1 - xStar)
  have hf := inner_split_right (gradf s.2.2 - gradf zStar)
    s.1 (acvIIStep gradf g h K η_x η_y η_z s).1 xStar
  linarith

/-- **Primal descent lemma for `ACV-II`, `L_g`-smooth `g`**:
when `g` is `μ_g`-strongly convex (`0 ≤ μ_g`) and `L_g`-smooth (`0 < L_g`), `acvIIStep` gains
the `(1 / (2 * L_g)) * ‖∇g(x^{k+1}) - ∇g(x★)‖^2` gradient-difference term. -/
theorem descent_acvII_x_smooth {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {μ_g L_g : ℝ} (hμ_g : 0 ≤ μ_g) (hL_g : 0 < L_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s : H₁ × H₂ × H₁) :
    1 / (2 * η_x) *
        ‖(acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖s.1 - xStar‖ ^ 2 -
        (μ_g / 2) * ‖(acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar‖ ^ 2 -
        1 / (2 * L_g) *
          ‖gradg (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - gradg xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K
            ((acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 - yStar),
          (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint K
            ((acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 - s.2.1),
          (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪gradf s.2.2 - gradf zStar, s.1 - xStar⟫_ℝ -
        ⟪gradf s.2.2 - gradf zStar,
          (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1⟫_ℝ := by
  have hbase := prox_x_descent_smooth hμ_g hL_g hg_sc hg_smooth hη_x hsol
    (acvIIStep_fst gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s)
  have hK := inner_adjoint_two_sub K s.2.1
    (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 yStar
    ((acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar)
  have hf := inner_split_right (gradf s.2.2 - gradf zStar)
    s.1 (acvIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 xStar
  linarith

/-- **Dual descent lemma for `ACV-II` and `APDTR-II`**:
for `yNext = proxReal h* η_y (y + η_y • K x)` with `μ_hConj`-strongly convex `h*` and any
`a_y > 0`, the dual iterate satisfies the one-step descent inequality. -/
theorem descent_acvII_y {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {μ_hConj : ℝ}
    (hh_sc : TauCeti.IsStrongConvexEReal μ_hConj (TauCeti.fenchelConjugate (innerₗ H₂) h))
    {K : H₁ →L[ℝ] H₂} {η_x η_y a_y : ℝ} (hη_x : 0 < η_x) (hη_y : 0 < η_y) (ha_y : 0 < a_y)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar)
    (x xNext : H₁) (y yNext : H₂)
    (hy : yNext = proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y (y + η_y • K x)) :
    1 / (2 * η_y) * ‖yNext - yStar‖ ^ 2 ≤
      1 / (2 * η_y) * ‖y - yStar‖ ^ 2 - μ_hConj * ‖yNext - yStar‖ ^ 2 -
        (1 - a_y) / (2 * η_y) * ‖yNext - y‖ ^ 2 +
        ⟪y - yStar, K (x - xStar)⟫_ℝ +
        ⟪yNext - y, K (xNext - xStar)⟫_ℝ +
        ‖K‖ ^ 2 * η_x * η_y * (1 / (2 * a_y * η_x) * ‖xNext - x‖ ^ 2) := by
  obtain ⟨q, hq, hvec⟩ := prox_y_step_identity hh_prop hh_conv hh_lsc hη_y hy
  have hη0 : η_y ≠ 0 := hη_y.ne'
  have hnorm := half_div_norm_sub_sq_three_point hη0 y yNext yStar
  have hinner_y : 1 / η_y * ⟪yNext - y, yNext - yStar⟫_ℝ =
      -⟪q - K xStar, yNext - yStar⟫_ℝ + ⟪yNext - yStar, K (x - xStar)⟫_ℝ := by
    have hsplit : K x - q = -(q - K xStar) + K (x - xStar) := by rw [map_sub]; abel
    rw [hvec, inner_smul_left, hsplit]
    simp only [RCLike.conj_to_real]
    rw [inner_add_left, inner_neg_left, real_inner_comm (K (x - xStar)) (yNext - yStar)]
    field_simp [hη0]
  have hsc := strong_convexity_subdifferential_mono hh_sc hq hsol.2.1
  have h1 := inner_split_left y yNext yStar (K (x - xStar))
  have h2 : ⟪yNext - y, K (x - xStar)⟫_ℝ =
      ⟪yNext - y, K (xNext - xStar)⟫_ℝ - ⟪yNext - y, K (xNext - x)⟫_ℝ := by
    rw [← inner_sub_right, ← map_sub]; congr 2; abel
  have ht1 :=
    (abs_le.mp (abs_inner_sub_adjoint_le_norm_sq K hη_x hη_y ha_y y yNext x xNext)).1
  have hlin : 1 / (2 * η_y) * ‖yNext - yStar‖ ^ 2 ≤
      1 / (2 * η_y) * ‖y - yStar‖ ^ 2 - μ_hConj * ‖yNext - yStar‖ ^ 2 -
        1 / (2 * η_y) * ‖yNext - y‖ ^ 2 +
        (a_y / (2 * η_y)) * ‖yNext - y‖ ^ 2 +
        ⟪y - yStar, K (x - xStar)⟫_ℝ +
        ⟪yNext - y, K (xNext - xStar)⟫_ℝ +
        ‖K‖ ^ 2 * η_x * η_y * (1 / (2 * a_y * η_x) * ‖xNext - x‖ ^ 2) := by
    linarith
  exact hlin.trans_eq (by ring)

/-! ### Descent lemmas for `APDTR-I` and `APDTR-II` -/

/-- **Primal descent lemma for `APDTR-I`, nonsmooth `g`**:
for `μ_g`-strongly convex `g`, one step of `apdtrIStep` satisfies the primal descent bound. -/
theorem descent_apdtrI_x {gradf : H₁ → H₁} {g : H₁ → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {μ_g : ℝ} (hg_sc : TauCeti.IsStrongConvexEReal μ_g g)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar) (s : H₁ × H₂ × H₁) :
    1 / (2 * η_x) * ‖(apdtrIStep gradf g h K η_x η_y η_z s).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖s.1 - xStar‖ ^ 2 -
        μ_g * ‖(apdtrIStep gradf g h K η_x η_y η_z s).1 - xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(apdtrIStep gradf g h K η_x η_y η_z s).1 - s.1‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K (s.2.1 - yStar), s.1 - xStar⟫_ℝ -
        ⟪gradf (apdtrIStep gradf g h K η_x η_y η_z s).2.2 - gradf zStar,
          (apdtrIStep gradf g h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint K (s.2.1 - yStar),
          (apdtrIStep gradf g h K η_x η_y η_z s).1 - s.1⟫_ℝ -
        ⟪gradf (apdtrIStep gradf g h K η_x η_y η_z s).2.2 - gradf s.2.2,
          (apdtrIStep gradf g h K η_x η_y η_z s).1 - xStar⟫_ℝ := by
  have hbase := prox_x_descent_nonsmooth hg_prop hg_conv hg_lsc hg_sc hη_x hsol
    (apdtrIStep_fst gradf g h K η_x η_y η_z s)
  have hK := inner_split_right (ContinuousLinearMap.adjoint K (s.2.1 - yStar))
    s.1 (apdtrIStep gradf g h K η_x η_y η_z s).1 xStar
  have hf := inner_two_sub_left (gradf s.2.2) (gradf (apdtrIStep gradf g h K η_x η_y η_z s).2.2)
    (gradf zStar) ((apdtrIStep gradf g h K η_x η_y η_z s).1 - xStar)
  linarith

/-- **Primal descent lemma for `APDTR-I`, `L_g`-smooth `g`**:
when `g` is `μ_g`-strongly convex (`0 ≤ μ_g`) and `L_g`-smooth (`0 < L_g`), `apdtrIStep` gains
the `(1 / (2 * L_g)) * ‖∇g(x^{k+1}) - ∇g(x★)‖^2` gradient-difference term. -/
theorem descent_apdtrI_x_smooth {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {μ_g L_g : ℝ} (hμ_g : 0 ≤ μ_g) (hL_g : 0 < L_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s : H₁ × H₂ × H₁) :
    1 / (2 * η_x) *
        ‖(apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖s.1 - xStar‖ ^ 2 -
        (μ_g / 2) * ‖(apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar‖ ^ 2 -
        1 / (2 * L_g) *
          ‖gradg (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - gradg xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K (s.2.1 - yStar), s.1 - xStar⟫_ℝ -
        ⟪gradf (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2 - gradf zStar,
          (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint K (s.2.1 - yStar),
          (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1⟫_ℝ -
        ⟪gradf (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2 - gradf s.2.2,
          (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar⟫_ℝ := by
  have hbase := prox_x_descent_smooth hμ_g hL_g hg_sc hg_smooth hη_x hsol
    (apdtrIStep_fst gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s)
  have hK := inner_split_right (ContinuousLinearMap.adjoint K (s.2.1 - yStar))
    s.1 (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 xStar
  have hf := inner_two_sub_left (gradf s.2.2)
    (gradf (apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2) (gradf zStar)
    ((apdtrIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar)
  linarith

/-- **Primal descent lemma for `APDTR-II`, nonsmooth `g`**:
for `μ_g`-strongly convex `g`, one step of `apdtrIIStep` satisfies the primal descent bound. -/
theorem descent_apdtrII_x {gradf : H₁ → H₁} {g : H₁ → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {μ_g : ℝ} (hg_sc : TauCeti.IsStrongConvexEReal μ_g g)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar) (s : H₁ × H₂ × H₁) :
    1 / (2 * η_x) * ‖(apdtrIIStep gradf g h K η_x η_y η_z s).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖s.1 - xStar‖ ^ 2 -
        μ_g * ‖(apdtrIIStep gradf g h K η_x η_y η_z s).1 - xStar‖ ^ 2 -
        1 / (2 * η_x) * ‖(apdtrIIStep gradf g h K η_x η_y η_z s).1 - s.1‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K ((apdtrIIStep gradf g h K η_x η_y η_z s).2.1 - yStar),
          (apdtrIIStep gradf g h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪gradf (apdtrIIStep gradf g h K η_x η_y η_z s).2.2 - gradf zStar,
          (apdtrIIStep gradf g h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint K ((apdtrIIStep gradf g h K η_x η_y η_z s).2.1 - s.2.1),
          (apdtrIIStep gradf g h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪gradf (apdtrIIStep gradf g h K η_x η_y η_z s).2.2 - gradf s.2.2,
          (apdtrIIStep gradf g h K η_x η_y η_z s).1 - xStar⟫_ℝ := by
  have hbase := prox_x_descent_nonsmooth hg_prop hg_conv hg_lsc hg_sc hη_x hsol
    (apdtrIIStep_fst gradf g h K η_x η_y η_z s)
  have hK := inner_adjoint_two_sub K s.2.1 (apdtrIIStep gradf g h K η_x η_y η_z s).2.1 yStar
    ((apdtrIIStep gradf g h K η_x η_y η_z s).1 - xStar)
  have hf := inner_two_sub_left (gradf s.2.2) (gradf (apdtrIIStep gradf g h K η_x η_y η_z s).2.2)
    (gradf zStar) ((apdtrIIStep gradf g h K η_x η_y η_z s).1 - xStar)
  linarith

/-- **Primal descent lemma for `APDTR-II`, `L_g`-smooth `g`**:
when `g` is `μ_g`-strongly convex (`0 ≤ μ_g`) and `L_g`-smooth (`0 < L_g`), `apdtrIIStep` gains
the `(1 / (2 * L_g)) * ‖∇g(x^{k+1}) - ∇g(x★)‖^2` gradient-difference term. -/
theorem descent_apdtrII_x_smooth {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {μ_g L_g : ℝ} (hμ_g : 0 ≤ μ_g) (hL_g : 0 < L_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    {h : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {η_x : ℝ} (hη_x : 0 < η_x) (η_y η_z : ℝ)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s : H₁ × H₂ × H₁) :
    1 / (2 * η_x) *
        ‖(apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar‖ ^ 2 ≤
      1 / (2 * η_x) * ‖s.1 - xStar‖ ^ 2 -
        (μ_g / 2) *
          ‖(apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar‖ ^ 2 -
        1 / (2 * L_g) *
          ‖gradg (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 -
            gradg xStar‖ ^ 2 -
        1 / (2 * η_x) *
          ‖(apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - s.1‖ ^ 2 -
        ⟪ContinuousLinearMap.adjoint K
            ((apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 - yStar),
          (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪gradf (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2 - gradf zStar,
          (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint K
            ((apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 - s.2.1),
          (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar⟫_ℝ -
        ⟪gradf (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2 - gradf s.2.2,
          (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar⟫_ℝ := by
  have hbase := prox_x_descent_smooth hμ_g hL_g hg_sc hg_smooth hη_x hsol
    (apdtrIIStep_fst gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s)
  have hK := inner_adjoint_two_sub K s.2.1
    (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.1 yStar
    ((apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar)
  have hf := inner_two_sub_left (gradf s.2.2)
    (gradf (apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).2.2) (gradf zStar)
    ((apdtrIIStep gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s).1 - xStar)
  linarith

end PrimalDualDescent

end Papers.arxiv_2605_26985
