module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "An elementary approach to Sun
   Kim's general theta function identities", arXiv:2609.09751, https://arxiv.org/abs/2609.09751.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09751.Defs

/-!
# General Theta Function Identities of Kim (`arXiv:2609.09751`, Sections 3 and 4)

This module formalizes Sections 3 and 4 of Dazhao Tang's
*An elementary approach to Sun Kim's general theta function identities* (`arXiv:2609.09751`,
`Gene_theta_iden_v2.tex`) over an arbitrary complete normed field $\mathbb{k}$ with
$\lVert q \rVert < 1$, together with concrete intended-domain non-vacuity and nonvanishing
witnesses on $\mathbb{R}$ and $\mathbb{C}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_09751.thetaDProd_two_add_eq`,
  `Papers.arxiv_2609_09751.thetaD_mul_thetaM_add_eq`,
  `Papers.arxiv_2609_09751.kim_identity_two`: Subsection 3.1.
* `Papers.arxiv_2609_09751.thetaA_sub_sTerm_mul`,
  `Papers.arxiv_2609_09751.thetaDProd_three_sub_eq_neg_mul`,
  `Papers.arxiv_2609_09751.thetaDProd_pair_q`,
  `Papers.arxiv_2609_09751.kim_identity_three_mul`,
  `Papers.arxiv_2609_09751.kim_identity_three`: Subsection 3.2.
* `Papers.arxiv_2609_09751.thetaAHat_mul_thetaACheck_add`,
  `Papers.arxiv_2609_09751.thetaAHat_sub_mul_thetaACheck`,
  `Papers.arxiv_2609_09751.thetaAHat_neg_add_mul_thetaACheck`,
  `Papers.arxiv_2609_09751.kim_identity_four`: Subsection 3.3.
* `Papers.arxiv_2609_09751.kim_identity_five`,
  `kim_identity_five_complex`: Section 4 Closing Remarks identity over general complete normed
  fields with square roots and over
  $\mathbb{C}$.
* `Papers.arxiv_2609_09751.kim_identity_one_denom_witness`,
  `Papers.arxiv_2609_09751.kim_identity_two_witness`,
  `Papers.arxiv_2609_09751.kim_identity_two_complex_witness`,
  `Papers.arxiv_2609_09751.kim_identity_three_witness`,
  `Papers.arxiv_2609_09751.kim_identity_four_witness`: concrete non-vacuity and nonvanishing
  witnesses on $\mathbb{R}$ and $\mathbb{C}$.

## Source correspondence

* `Gene_theta_iden_v2.tex` (`arXiv:2609.09751`):
  - Subsection 3.1: `thetaDProd_two_add_eq`, `thetaD_mul_thetaM_add_eq`, and `kim_identity_two`.
  - Subsection 3.2: `thetaA_sub_sTerm_mul`,
    `thetaDProd_three_sub_eq_neg_mul`, `thetaDProd_pair_q`, `kim_identity_three_mul`, and
    `kim_identity_three`.
  - Subsection 3.3: `thetaAHat_mul_thetaACheck_add`,
    `thetaAHat_sub_mul_thetaACheck`, `thetaAHat_neg_add_mul_thetaACheck`, and `kim_identity_four`.
  - Section 4: `kim_identity_five` and `kim_identity_five_complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09751

open TauCeti

section Identities

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_sq_lt_one_of_lt {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma qPochhammerInf_neg_sq_mul_neg_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (-q) (q ^ 2) ^ 2 =
      qPochhammerInf (-q) q ^ 2 := by
  have heo := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -q ^ 2 by ring] at heo
  rw [heo]
  ring

private lemma qPochhammerInf_neg_sq_mul_odd_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) q ^ 2 * qPochhammerInf q (q ^ 2) ^ 2 = 1 := by
  have hq2 := norm_sq_lt_one_of_lt hq
  have hE₂ : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have heo := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [show q * q = q ^ 2 by ring] at heo
  have heuler : qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 := by
    refine mul_left_cancel₀ hE₂ ?_
    calc qPochhammerInf (q ^ 2) (q ^ 2) * (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2))
        = (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) *
            qPochhammerInf (-q) q := by ring
      _ = qPochhammerInf q q * qPochhammerInf (-q) q := by rw [← heo]
      _ = qPochhammerInf (q ^ 2) (q ^ 2) := hsq.symm
      _ = qPochhammerInf (q ^ 2) (q ^ 2) * 1 := (mul_one _).symm
  calc qPochhammerInf (-q) q ^ 2 * qPochhammerInf q (q ^ 2) ^ 2
      = (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [heuler]
    _ = 1 := one_pow 2

omit [CompleteSpace 𝕜] in
private lemma thetaA_subst_inv {a b q x : 𝕜} (hx : x ≠ 0) :
    thetaA (a * x ^ 2) (b * x ^ 2) q x⁻¹ = x⁻¹ * thetaAHat a b q x := by
  have hinv : qTheta (q ^ 2) (-x⁻¹) = x⁻¹ * qTheta (q ^ 2) (-x) := by
    rw [← inv_neg, qTheta_inv_right (q ^ 2) (neg_ne_zero.mpr hx), inv_neg, neg_neg]
  rw [thetaA_def, thetaAHat_def, hinv,
    show -(a * x ^ 2 * x⁻¹) = -(a * x) by field_simp [hx],
    show -(b * x ^ 2 * x⁻¹) = -(b * x) by field_simp [hx],
    show -(a * x ^ 2 * (b * x ^ 2) * x⁻¹) = -(a * b * x ^ 3) by field_simp [hx]]
  ring

omit [CompleteSpace 𝕜] in
private lemma thetaA_subst_neg_inv {a b q x : 𝕜} (hx : x ≠ 0) :
    thetaA (a * x ^ 2) (b * x ^ 2) q (-x⁻¹) = -x⁻¹ * thetaAHat a b q (-x) := by
  have hinv : qTheta (q ^ 2) (- -x⁻¹) = -x⁻¹ * qTheta (q ^ 2) (- -x) := by
    rw [neg_neg, neg_neg, qTheta_inv_right (q ^ 2) hx]
  rw [thetaA_def, thetaAHat_def, hinv,
    show -(a * x ^ 2 * -x⁻¹) = -(a * -x) by field_simp [hx],
    show -(b * x ^ 2 * -x⁻¹) = -(b * -x) by field_simp [hx],
    show -(a * x ^ 2 * (b * x ^ 2) * -x⁻¹) = -(a * b * (-x) ^ 3) by field_simp [hx]]
  ring

private lemma thetaA_subst_q_div {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0) :
    thetaA (a * x ^ 2) (b * x ^ 2) q (q * x⁻¹) = thetaACheck a b q (q * x) := by
  have hq2 := norm_sq_lt_one_of_lt hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hqx : -(q * x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hq0 hx)
  have hrefl : qTheta (q ^ 2) (-(q * x⁻¹)) = qTheta (q ^ 2) (-(q * x)) := by
    have h := qTheta_div_self hq2 hq20 hqx
    have harg : q ^ 2 / -(q * x) = -(q * x⁻¹) := by field_simp [hq0, hx]
    rwa [harg] at h
  rw [thetaA_def, thetaACheck_def, hrefl,
    show -(a * x ^ 2 * (q * x⁻¹)) = -(a * (q * x)) by field_simp [hx],
    show -(b * x ^ 2 * (q * x⁻¹)) = -(b * (q * x)) by field_simp [hx],
    show -(a * x ^ 2 * (b * x ^ 2) * (q * x⁻¹)) = -(a * b * (q * x) ^ 3 / q ^ 2) by
      field_simp [hq0, hx]]

private lemma thetaA_subst_neg_q_div {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0) :
    thetaA (a * x ^ 2) (b * x ^ 2) q (-q * x⁻¹) = thetaACheck a b q (-q * x) := by
  have hq2 := norm_sq_lt_one_of_lt hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hqx : -(-q * x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hq0) hx)
  have hrefl : qTheta (q ^ 2) (-(-q * x⁻¹)) = qTheta (q ^ 2) (-(-q * x)) := by
    have h := qTheta_div_self hq2 hq20 hqx
    have harg : q ^ 2 / -(-q * x) = -(-q * x⁻¹) := by field_simp [hq0, hx]
    rwa [harg] at h
  rw [thetaA_def, thetaACheck_def, hrefl,
    show -(a * x ^ 2 * (-q * x⁻¹)) = -(a * (-q * x)) by field_simp [hx],
    show -(b * x ^ 2 * (-q * x⁻¹)) = -(b * (-q * x)) by field_simp [hx],
    show -(a * x ^ 2 * (b * x ^ 2) * (-q * x⁻¹)) = -(a * b * (-q * x) ^ 3 / q ^ 2) by
      field_simp [hq0, hx]]

/-! ### Subsection 3.1: Elementary proof of Theorem 1.2 -/

/-- Two-variable $\mathscr{D}$-recurrence:
$\mathscr{D}(x_1, x_2) + \mathscr{S}(x_1, x_2) \mathscr{D}(q x_1, q x_2) =
D(x_1) M(x_2) + M(x_1) D(x_2)$. -/
theorem thetaDProd_two_add_eq {a b q x₁ x₂ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    thetaDProd a b q [x₁, x₂] + sProd a b q [x₁, x₂] * thetaDProd a b q [q * x₁, q * x₂] =
      thetaD a b q x₁ * thetaM a b q x₂ + thetaM a b q x₁ * thetaD a b q x₂ := by
  have h1 : sTerm a b q x₁ * thetaA a b q (q * x₁) =
      thetaA a b q x₁ - thetaA a b q (-x₁) + sTerm a b q x₁ * thetaA a b q (-q * x₁) := by
    have h := sTerm_mul_thetaD_mul_q hq hq0 ha hb hx₁
    rw [thetaD_def] at h
    linear_combination h
  have h2 : sTerm a b q x₂ * thetaA a b q (q * x₂) =
      thetaA a b q x₂ - thetaA a b q (-x₂) + sTerm a b q x₂ * thetaA a b q (-q * x₂) := by
    have h := sTerm_mul_thetaD_mul_q hq hq0 ha hb hx₂
    rw [thetaD_def] at h
    linear_combination h
  rw [thetaDProd_two, thetaDProd_two, sProd_cons, sProd_cons, sProd_nil, mul_one,
    thetaD_def, thetaD_def, thetaM_def, thetaM_def,
    show -(q * x₁) = -q * x₁ by ring, show -(q * x₂) = -q * x₂ by ring]
  calc thetaA a b q x₁ * thetaA a b q x₂ - thetaA a b q (-x₁) * thetaA a b q (-x₂) +
          sTerm a b q x₁ * sTerm a b q x₂ *
            (thetaA a b q (q * x₁) * thetaA a b q (q * x₂) -
              thetaA a b q (-q * x₁) * thetaA a b q (-q * x₂))
      = thetaA a b q x₁ * thetaA a b q x₂ - thetaA a b q (-x₁) * thetaA a b q (-x₂) +
          (sTerm a b q x₁ * thetaA a b q (q * x₁)) *
            (sTerm a b q x₂ * thetaA a b q (q * x₂)) -
          sTerm a b q x₁ * sTerm a b q x₂ *
            thetaA a b q (-q * x₁) * thetaA a b q (-q * x₂) := by ring
    _ = thetaA a b q x₁ * thetaA a b q x₂ - thetaA a b q (-x₁) * thetaA a b q (-x₂) +
          (thetaA a b q x₁ - thetaA a b q (-x₁) + sTerm a b q x₁ * thetaA a b q (-q * x₁)) *
            (thetaA a b q x₂ - thetaA a b q (-x₂) + sTerm a b q x₂ * thetaA a b q (-q * x₂)) -
          sTerm a b q x₁ * sTerm a b q x₂ *
            thetaA a b q (-q * x₁) * thetaA a b q (-q * x₂) := by rw [h1, h2]
    _ = (thetaA a b q x₁ - thetaA a b q (-x₁)) *
            (thetaA a b q x₂ + sTerm a b q x₂ * thetaA a b q (-q * x₂)) +
          (thetaA a b q x₁ + sTerm a b q x₁ * thetaA a b q (-q * x₁)) *
            (thetaA a b q x₂ - thetaA a b q (-x₂)) := by ring

/-- Product expansion of $D(c) M(d) + M(c) D(d)$, where $r = d / c$ and
$y = a b c d$. -/
theorem thetaD_mul_thetaM_add_eq {a b c d q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    let r := d / c
    let y := a * b * c * d
    thetaD a b q c * thetaM a b q d + thetaM a b q c * thetaD a b q d =
      2 * a * b * c ^ 2 * d / q * qPochhammerInf (-q) q ^ 2 * qThetaProd q [-a, -b] *
        (qTheta (q ^ 2) (-(q * y / r)) * qTheta (q ^ 2) (-(y * r)) +
          r * qTheta (q ^ 2) (-(y / r)) * qTheta (q ^ 2) (-(q * y * r))) := by
  intro r y
  have ha_split : qTheta q (-a) = qTheta (q ^ 2) (-a) * qTheta (q ^ 2) (-(a * q)) := by
    simpa only [mul_neg, mul_comm q a] using qTheta_eq_qTheta_sq_mul hq (-a)
  have hb_split : qTheta q (-b) = qTheta (q ^ 2) (-b) * qTheta (q ^ 2) (-(b * q)) := by
    simpa only [mul_neg, mul_comm q b] using qTheta_eq_qTheta_sq_mul hq (-b)
  have hpoch := qPochhammerInf_neg_sq_mul_neg_sq hq
  rw [thetaD_eq hq ha hb hc, thetaD_eq hq ha hb hd,
    thetaM_eq hq hq0 ha hb hc, thetaM_eq hq hq0 ha hb hd, sTerm_def, sTerm_def]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  rw [ha_split, hb_split]
  have hyr1 : -(q * y / r) = -(a * b * q * c ^ 2) := by
    dsimp only [r, y]
    field_simp [hc, hd]
  have hyr2 : -(y * r) = -(a * b * d ^ 2) := by
    dsimp only [r, y]
    field_simp [hc]
  have hyr3 : -(y / r) = -(a * b * c ^ 2) := by
    dsimp only [r, y]
    field_simp [hc, hd]
  have hyr4 : -(q * y * r) = -(a * b * q * d ^ 2) := by
    dsimp only [r, y]
    field_simp [hc]
  rw [hyr1, hyr2, hyr3, hyr4, ← hpoch]
  dsimp only [r]
  field_simp [hq0, hc]
  ring

/-- Kim's second general theta function identity (`\label{Main-THM-2}`, eq. `\label{Kim-iden-2}`):
$\mathscr{D}(c, d) + \mathscr{S}(c, d) \mathscr{D}(q c, q d) =
\frac{2 a b c^2 d}{q} \theta(-a, -b, -d/c, -a b c d; q)$. -/
theorem kim_identity_two {a b c d q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    thetaDProd a b q [c, d] + sProd a b q [c, d] * thetaDProd a b q [q * c, q * d] =
      2 * a * b * c ^ 2 * d / q * qThetaProd q [-a, -b, -(d / c), -(a * b * c * d)] := by
  have hr : d / c ≠ 0 := div_ne_zero hd hc
  have hy : a * b * c * d ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  rw [thetaDProd_two_add_eq hq hq0 ha hb hc hd,
    thetaD_mul_thetaM_add_eq hq hq0 ha hb hc hd]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  calc 2 * a * b * c ^ 2 * d / q * qPochhammerInf (-q) q ^ 2 *
          (qTheta q (-a) * qTheta q (-b)) *
          (qTheta (q ^ 2) (-(q * (a * b * c * d) / (d / c))) *
              qTheta (q ^ 2) (-(a * b * c * d * (d / c))) +
            d / c * qTheta (q ^ 2) (-(a * b * c * d / (d / c))) *
              qTheta (q ^ 2) (-(q * (a * b * c * d) * (d / c))))
      = 2 * a * b * c ^ 2 * d / q * (qTheta q (-a) * qTheta q (-b)) *
          (qPochhammerInf (-q) q ^ 2 *
            (qTheta (q ^ 2) (-(q * (a * b * c * d) / (d / c))) *
                qTheta (q ^ 2) (-(a * b * c * d * (d / c))) +
              d / c * qTheta (q ^ 2) (-(a * b * c * d / (d / c))) *
                qTheta (q ^ 2) (-(q * (a * b * c * d) * (d / c))))) := by ring
    _ = 2 * a * b * c ^ 2 * d / q * (qTheta q (-a) * qTheta q (-b)) *
          (qTheta q (-(d / c)) * qTheta q (-(a * b * c * d))) := by
          rw [← qTheta_neg_mul_qTheta_neg hq hr hy]
    _ = 2 * a * b * c ^ 2 * d / q *
          (qTheta q (-a) *
            (qTheta q (-b) * (qTheta q (-(d / c)) * qTheta q (-(a * b * c * d))))) := by
          ring

/-! ### Subsection 3.2: Elementary proof of Theorem 1.3 -/

/-- Dual recurrence relations:
$A(x) - S(x) A(q x) = A(-x) - S(x) A(-q x) = -N(x)$. -/
theorem thetaA_sub_sTerm_mul {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    (thetaA a b q x - sTerm a b q x * thetaA a b q (q * x) = -thetaN a b q x) ∧
      (thetaA a b q (-x) - sTerm a b q x * thetaA a b q (-q * x) = -thetaN a b q x) := by
  refine ⟨?_, ?_⟩
  · have h := sTerm_mul_thetaD_mul_q hq hq0 ha hb hx
    rw [thetaD_def] at h
    rw [thetaN_def]
    linear_combination -h
  · rw [thetaN_def]
    ring

/-- Three-tuple $\mathscr{D}$-reduction:
$\mathscr{D}(x_1, q x_1, x_2) - \mathscr{S}(x_2) \mathscr{D}(x_1, q x_1, q x_2) =
-\mathscr{D}(x_1, q x_1) N(x_2)$. -/
theorem thetaDProd_three_sub_eq_neg_mul {a b q x₁ x₂ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₂ : x₂ ≠ 0) :
    thetaDProd a b q [x₁, q * x₁, x₂] -
        sProd a b q [x₂] * thetaDProd a b q [x₁, q * x₁, q * x₂] =
      -thetaDProd a b q [x₁, q * x₁] * thetaN a b q x₂ := by
  obtain ⟨hpos, hneg⟩ := thetaA_sub_sTerm_mul (a := a) (b := b) hq hq0 ha hb hx₂
  rw [thetaDProd_three, thetaDProd_three, thetaDProd_two, sProd_cons, sProd_nil, mul_one,
    show -(q * x₂) = -q * x₂ by ring]
  calc thetaA a b q x₁ * thetaA a b q (q * x₁) * thetaA a b q x₂ -
          thetaA a b q (-x₁) * thetaA a b q (-(q * x₁)) * thetaA a b q (-x₂) -
          sTerm a b q x₂ *
            (thetaA a b q x₁ * thetaA a b q (q * x₁) * thetaA a b q (q * x₂) -
              thetaA a b q (-x₁) * thetaA a b q (-(q * x₁)) * thetaA a b q (-q * x₂))
      = thetaA a b q x₁ * thetaA a b q (q * x₁) *
            (thetaA a b q x₂ - sTerm a b q x₂ * thetaA a b q (q * x₂)) -
          thetaA a b q (-x₁) * thetaA a b q (-(q * x₁)) *
            (thetaA a b q (-x₂) - sTerm a b q x₂ * thetaA a b q (-q * x₂)) := by ring
    _ = thetaA a b q x₁ * thetaA a b q (q * x₁) * (-thetaN a b q x₂) -
          thetaA a b q (-x₁) * thetaA a b q (-(q * x₁)) * (-thetaN a b q x₂) := by
          rw [hpos, hneg]
    _ = -(thetaA a b q x₁ * thetaA a b q (q * x₁) -
            thetaA a b q (-x₁) * thetaA a b q (-(q * x₁))) * thetaN a b q x₂ := by ring

/-- Product evaluation of $\mathscr{D}(x, q x)$:
$\mathscr{D}(x, q x) = 2 x (-q; q)_\infty^2 \theta(-a, -b, -a b x^2; q)$. -/
theorem thetaDProd_pair_q {a b q x : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    thetaDProd a b q [x, q * x] =
      2 * x * qPochhammerInf (-q) q ^ 2 * qThetaProd q [-a, -b, -(a * b * x ^ 2)] := by
  rw [thetaDProd_two, show -(q * x) = -q * x by ring]
  exact thetaA_mul_sub_neg hq ha hb hx

/-- Cleared-denominator form of Kim's third general theta function identity
(`\label{Main-THM-3}`, eq. `\label{Kim-iden-3}`), valid without theta nonvanishing assumptions. -/
theorem kim_identity_three_mul {a b c d q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (thetaDProd a b q [c, q * c, d] -
        sProd a b q [d] * thetaDProd a b q [c, q * c, q * d]) *
      qThetaProd (q ^ 2) [a, b, a * b * c ^ 2, a * b * c ^ 2 * q] =
    -(2 * a * b * c * d ^ 2 / q) *
      qThetaProd (q ^ 2) [a ^ 2, b ^ 2, a ^ 2 * b ^ 2 * c ^ 4, a * b * d ^ 2 * q] := by
  have ha_sq : qTheta (q ^ 2) a * qTheta (q ^ 2) (a * q) * qTheta q (-a) =
      qTheta (q ^ 2) (a ^ 2) := by
    have h1 := qTheta_eq_qTheta_sq_mul hq a
    rw [mul_comm q a] at h1
    rw [← h1, qTheta_sq_sq_eq_mul_neg hq a]
  have hb_sq : qTheta (q ^ 2) b * qTheta (q ^ 2) (b * q) * qTheta q (-b) =
      qTheta (q ^ 2) (b ^ 2) := by
    have h1 := qTheta_eq_qTheta_sq_mul hq b
    rw [mul_comm q b] at h1
    rw [← h1, qTheta_sq_sq_eq_mul_neg hq b]
  have habc_sq : qTheta (q ^ 2) (a * b * c ^ 2) * qTheta (q ^ 2) (a * b * c ^ 2 * q) *
      qTheta q (-(a * b * c ^ 2)) = qTheta (q ^ 2) (a ^ 2 * b ^ 2 * c ^ 4) := by
    have h1 := qTheta_eq_qTheta_sq_mul hq (a * b * c ^ 2)
    rw [mul_comm q (a * b * c ^ 2)] at h1
    rw [← h1, ← qTheta_sq_sq_eq_mul_neg hq (a * b * c ^ 2),
      show (a * b * c ^ 2) ^ 2 = a ^ 2 * b ^ 2 * c ^ 4 by ring]
  have hpoch := qPochhammerInf_neg_sq_mul_odd_sq hq
  rw [thetaDProd_three_sub_eq_neg_mul hq hq0 ha hb hd,
    thetaDProd_pair_q hq ha hb hc, thetaN_eq hq hq0 ha hb hd, sTerm_def]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  calc -(2 * c * qPochhammerInf (-q) q ^ 2 *
          (qTheta q (-a) * (qTheta q (-b) * qTheta q (-(a * b * c ^ 2))))) *
        (qPochhammerInf q (q ^ 2) ^ 2 * (a * b * d ^ 2 / q) *
          (qTheta (q ^ 2) (a * q) *
            (qTheta (q ^ 2) (b * q) * qTheta (q ^ 2) (a * b * q * d ^ 2)))) *
        (qTheta (q ^ 2) a *
          (qTheta (q ^ 2) b *
            (qTheta (q ^ 2) (a * b * c ^ 2) * qTheta (q ^ 2) (a * b * c ^ 2 * q))))
      = -(2 * a * b * c * d ^ 2 / q) *
          (qPochhammerInf (-q) q ^ 2 * qPochhammerInf q (q ^ 2) ^ 2) *
          (qTheta (q ^ 2) a * qTheta (q ^ 2) (a * q) * qTheta q (-a)) *
          (qTheta (q ^ 2) b * qTheta (q ^ 2) (b * q) * qTheta q (-b)) *
          (qTheta (q ^ 2) (a * b * c ^ 2) * qTheta (q ^ 2) (a * b * c ^ 2 * q) *
            qTheta q (-(a * b * c ^ 2))) *
          qTheta (q ^ 2) (a * b * d ^ 2 * q) := by
          rw [show a * b * q * d ^ 2 = a * b * d ^ 2 * q by ring]
          ring
    _ = -(2 * a * b * c * d ^ 2 / q) *
          (qTheta (q ^ 2) (a ^ 2) *
            (qTheta (q ^ 2) (b ^ 2) *
              (qTheta (q ^ 2) (a ^ 2 * b ^ 2 * c ^ 4) * qTheta (q ^ 2) (a * b * d ^ 2 * q)))) := by
          rw [hpoch, ha_sq, hb_sq, habc_sq]
          ring

/-- Kim's third general theta function identity (`\label{Main-THM-3}`, eq. `\label{Kim-iden-3}`):
$\mathscr{D}(c, q c, d) - \mathscr{S}(d) \mathscr{D}(c, q c, q d) =
-\frac{2 a b c d^2}{q} \frac{\theta(a^2, b^2, a^2 b^2 c^4, a b d^2 q; q^2)}
{\theta(a, b, a b c^2, a b c^2 q; q^2)}$. -/
theorem kim_identity_three {a b c d q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hdenom : qThetaProd (q ^ 2) [a, b, a * b * c ^ 2, a * b * c ^ 2 * q] ≠ 0) :
    thetaDProd a b q [c, q * c, d] -
        sProd a b q [d] * thetaDProd a b q [c, q * c, q * d] =
      -(2 * a * b * c * d ^ 2 / q) *
        (qThetaProd (q ^ 2) [a ^ 2, b ^ 2, a ^ 2 * b ^ 2 * c ^ 4, a * b * d ^ 2 * q] /
          qThetaProd (q ^ 2) [a, b, a * b * c ^ 2, a * b * c ^ 2 * q]) := by
  rw [← mul_div_assoc]
  exact eq_div_of_mul_eq hdenom (kim_identity_three_mul hq hq0 ha hb hc hd)

/-! ### Subsection 3.3: Elementary proof of Theorem 1.4 -/

/-- Parameter substitution $(a, b, x) \mapsto (a c^2, b c^2, 1/c)$ in `\label{PF-step-3-2}`:
$\hat{A}(c) \check{A}(q c) + \hat{A}(-c) \check{A}(-q c) =
2 (-q; q)_\infty^2 \theta(-a c^2, -b c^2, -a b c^2; q)$. -/
theorem thetaAHat_mul_thetaACheck_add {a b c q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    thetaAHat a b q c * thetaACheck a b q (q * c) +
        thetaAHat a b q (-c) * thetaACheck a b q (-q * c) =
      2 * qPochhammerInf (-q) q ^ 2 *
        qThetaProd q [-(a * c ^ 2), -(b * c ^ 2), -(a * b * c ^ 2)] := by
  have hsub := thetaA_mul_sub_neg hq (mul_ne_zero ha (pow_ne_zero 2 hc))
    (mul_ne_zero hb (pow_ne_zero 2 hc)) (inv_ne_zero hc)
  rw [thetaA_subst_inv hc, thetaA_subst_q_div hq hq0 hc,
    thetaA_subst_neg_inv hc, thetaA_subst_neg_q_div hq hq0 hc,
    show -(a * c ^ 2 * (b * c ^ 2) * c⁻¹ ^ 2) = -(a * b * c ^ 2) by field_simp [hc]] at hsub
  refine mul_left_cancel₀ (inv_ne_zero hc) ?_
  calc c⁻¹ * (thetaAHat a b q c * thetaACheck a b q (q * c) +
          thetaAHat a b q (-c) * thetaACheck a b q (-q * c))
      = c⁻¹ * thetaAHat a b q c * thetaACheck a b q (q * c) -
          -c⁻¹ * thetaAHat a b q (-c) * thetaACheck a b q (-q * c) := by ring
    _ = 2 * c⁻¹ * qPochhammerInf (-q) q ^ 2 *
          qThetaProd q [-(a * c ^ 2), -(b * c ^ 2), -(a * b * c ^ 2)] := hsub
    _ = c⁻¹ * (2 * qPochhammerInf (-q) q ^ 2 *
          qThetaProd q [-(a * c ^ 2), -(b * c ^ 2), -(a * b * c ^ 2)]) := by ring

/-- Positive-branch $\hat{A}$--$\check{A}$ shift relation:
$\hat{A}(d) - d \mathscr{S}(d) \check{A}(q d) =
-d \mathscr{S}(d) (q; q^2)_\infty^2 \theta(a d^2 q, b d^2 q, a b d^2 q; q^2)$. -/
theorem thetaAHat_sub_mul_thetaACheck {a b d q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    thetaAHat a b q d - d * sProd a b q [d] * thetaACheck a b q (q * d) =
      -(d * sProd a b q [d] * qPochhammerInf q (q ^ 2) ^ 2 *
        qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q]) := by
  have hsub := (thetaA_sub_sTerm_mul hq hq0 (mul_ne_zero ha (pow_ne_zero 2 hd))
    (mul_ne_zero hb (pow_ne_zero 2 hd)) (inv_ne_zero hd)).1
  have hs : sTerm (a * d ^ 2) (b * d ^ 2) q d⁻¹ = sTerm a b q d := by
    simp only [sTerm_def]
    field_simp [hd]
  rw [thetaN_eq hq hq0 (mul_ne_zero ha (pow_ne_zero 2 hd))
      (mul_ne_zero hb (pow_ne_zero 2 hd)) (inv_ne_zero hd),
    thetaA_subst_inv hd, thetaA_subst_q_div hq hq0 hd, hs,
    show a * d ^ 2 * (b * d ^ 2) * q * d⁻¹ ^ 2 = a * b * d ^ 2 * q by field_simp [hd]] at hsub
  have hd_mul := congrArg (fun t ↦ d * t) hsub
  rw [sProd_cons, sProd_nil, mul_one]
  calc thetaAHat a b q d - d * sTerm a b q d * thetaACheck a b q (q * d)
      = d * (d⁻¹ * thetaAHat a b q d - sTerm a b q d * thetaACheck a b q (q * d)) := by
          field_simp [hd]
    _ = d * -(qPochhammerInf q (q ^ 2) ^ 2 * sTerm a b q d *
          qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q]) := hd_mul
    _ = -(d * sTerm a b q d * qPochhammerInf q (q ^ 2) ^ 2 *
          qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q]) := by ring

/-- Negative-branch $\hat{A}$--$\check{A}$ shift relation:
$\hat{A}(-d) + d \mathscr{S}(d) \check{A}(-q d) =
d \mathscr{S}(d) (q; q^2)_\infty^2 \theta(a d^2 q, b d^2 q, a b d^2 q; q^2)$. -/
theorem thetaAHat_neg_add_mul_thetaACheck {a b d q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    thetaAHat a b q (-d) + d * sProd a b q [d] * thetaACheck a b q (-q * d) =
      d * sProd a b q [d] * qPochhammerInf q (q ^ 2) ^ 2 *
        qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q] := by
  have hsub := (thetaA_sub_sTerm_mul hq hq0 (mul_ne_zero ha (pow_ne_zero 2 hd))
    (mul_ne_zero hb (pow_ne_zero 2 hd)) (inv_ne_zero hd)).2
  have hs : sTerm (a * d ^ 2) (b * d ^ 2) q d⁻¹ = sTerm a b q d := by
    simp only [sTerm_def]
    field_simp [hd]
  rw [thetaN_eq hq hq0 (mul_ne_zero ha (pow_ne_zero 2 hd))
      (mul_ne_zero hb (pow_ne_zero 2 hd)) (inv_ne_zero hd),
    thetaA_subst_neg_inv hd, thetaA_subst_neg_q_div hq hq0 hd, hs,
    show a * d ^ 2 * (b * d ^ 2) * q * d⁻¹ ^ 2 = a * b * d ^ 2 * q by field_simp [hd]] at hsub
  have hd_mul := congrArg (fun t ↦ -(d * t)) hsub
  rw [sProd_cons, sProd_nil, mul_one]
  calc thetaAHat a b q (-d) + d * sTerm a b q d * thetaACheck a b q (-q * d)
      = -(d * (-d⁻¹ * thetaAHat a b q (-d) - sTerm a b q d * thetaACheck a b q (-q * d))) := by
          field_simp [hd]
          ring
    _ = -(d * -(qPochhammerInf q (q ^ 2) ^ 2 * sTerm a b q d *
          qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q])) := hd_mul
    _ = d * sTerm a b q d * qPochhammerInf q (q ^ 2) ^ 2 *
          qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q] := by ring

/-- Kim's fourth general theta function identity (`\label{Main-THM-4}`, eq. `\label{Kim-iden-4}`):
$\hat{A}(c)\check{A}(q c)\hat{A}(d) - \hat{A}(-c)\check{A}(-q c)\hat{A}(-d) -
d \mathscr{S}(d)\{\hat{A}(c)\check{A}(q c)\check{A}(q d) +
\hat{A}(-c)\check{A}(-q c)\check{A}(-q d)\} =
-\frac{2 a b d^3}{q} \theta(-a c^2, -b c^2, -a b c^2; q)
\theta(a d^2 q, b d^2 q, a b d^2 q; q^2)$. -/
theorem kim_identity_four {a b c d q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    thetaAHat a b q c * thetaACheck a b q (q * c) * thetaAHat a b q d -
        thetaAHat a b q (-c) * thetaACheck a b q (-q * c) * thetaAHat a b q (-d) -
        d * sProd a b q [d] *
          (thetaAHat a b q c * thetaACheck a b q (q * c) * thetaACheck a b q (q * d) +
            thetaAHat a b q (-c) * thetaACheck a b q (-q * c) * thetaACheck a b q (-q * d)) =
      -(2 * a * b * d ^ 3 / q) *
        qThetaProd q [-(a * c ^ 2), -(b * c ^ 2), -(a * b * c ^ 2)] *
        qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q] := by
  have h1 := thetaAHat_mul_thetaACheck_add hq hq0 ha hb hc
  have h4 := thetaAHat_sub_mul_thetaACheck hq hq0 ha hb hd
  have h5 := thetaAHat_neg_add_mul_thetaACheck hq hq0 ha hb hd
  have hpoch := qPochhammerInf_neg_sq_mul_odd_sq hq
  calc thetaAHat a b q c * thetaACheck a b q (q * c) * thetaAHat a b q d -
          thetaAHat a b q (-c) * thetaACheck a b q (-q * c) * thetaAHat a b q (-d) -
          d * sProd a b q [d] *
            (thetaAHat a b q c * thetaACheck a b q (q * c) * thetaACheck a b q (q * d) +
              thetaAHat a b q (-c) * thetaACheck a b q (-q * c) * thetaACheck a b q (-q * d))
      = thetaAHat a b q c * thetaACheck a b q (q * c) *
            (thetaAHat a b q d - d * sProd a b q [d] * thetaACheck a b q (q * d)) -
          thetaAHat a b q (-c) * thetaACheck a b q (-q * c) *
            (thetaAHat a b q (-d) + d * sProd a b q [d] * thetaACheck a b q (-q * d)) := by ring
    _ = -(thetaAHat a b q c * thetaACheck a b q (q * c) +
            thetaAHat a b q (-c) * thetaACheck a b q (-q * c)) *
          (d * sProd a b q [d] * qPochhammerInf q (q ^ 2) ^ 2 *
            qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q]) := by
          rw [h4, h5]
          ring
    _ = -(2 * a * b * d ^ 3 / q) *
          (qPochhammerInf (-q) q ^ 2 * qPochhammerInf q (q ^ 2) ^ 2) *
          qThetaProd q [-(a * c ^ 2), -(b * c ^ 2), -(a * b * c ^ 2)] *
          qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q] := by
          rw [h1, sProd_cons, sProd_nil, mul_one, sTerm_def]
          ring
    _ = -(2 * a * b * d ^ 3 / q) *
          qThetaProd q [-(a * c ^ 2), -(b * c ^ 2), -(a * b * c ^ 2)] *
          qThetaProd (q ^ 2) [a * d ^ 2 * q, b * d ^ 2 * q, a * b * d ^ 2 * q] := by
          rw [hpoch]
          ring

/-! ### Section 4: Closing Remarks identity -/

/-- Kim's Closing Remarks theta identity:
$\theta(-a c q, -a c q, -a^2 c, -a^2 c; q^2) -
a \theta(-a c, -a c, -a^2 c q, -a^2 c q; q^2) =
\theta(a, a^3 c^2, q, q; q^2)$, proved via Weierstrass's three-term identity in base $q^2$. -/
theorem kim_identity_five {a c q a₁₂ q₁₂ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (ha_sqrt : a₁₂ ^ 2 = a) (hq_sqrt : q₁₂ ^ 2 = q) :
    qThetaProd (q ^ 2) [-(a * c * q), -(a * c * q), -(a ^ 2 * c), -(a ^ 2 * c)] -
        a * qThetaProd (q ^ 2) [-(a * c), -(a * c), -(a ^ 2 * c * q), -(a ^ 2 * c * q)] =
      qThetaProd (q ^ 2) [a, a ^ 3 * c ^ 2, q, q] := by
  have ha12 : a₁₂ ≠ 0 := fun h ↦ ha (by rw [← ha_sqrt, h, zero_pow two_ne_zero])
  have hq12 : q₁₂ ≠ 0 := fun h ↦ hq0 (by rw [← hq_sqrt, h, zero_pow two_ne_zero])
  have hq2 := norm_sq_lt_one_of_lt hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  set x := a₁₂ ^ 3 * c * q₁₂
  set y := -(a₁₂⁻¹ * q₁₂)
  set u := -(a₁₂ * q₁₂)
  set v := a₁₂⁻¹ ^ 3 * c⁻¹ * q₁₂
  have hx : x ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ha12) hc) hq12
  have hy : y ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha12) hq12)
  have hu : u ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha12 hq12)
  have hv : v ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero ha12)) (inv_ne_zero hc)) hq12
  have hw := qTheta_weierstrass hq2 hx hy hu hv
  have hxy : x * y = -(a * c * q) := by
    dsimp only [x, y]
    calc a₁₂ ^ 3 * c * q₁₂ * -(a₁₂⁻¹ * q₁₂)
        = -(a₁₂ ^ 2 * c * q₁₂ ^ 2) := by field_simp [ha12]
      _ = -(a * c * q) := by rw [ha_sqrt, hq_sqrt]
  have hxdy : x / y = -(a ^ 2 * c) := by
    dsimp only [x, y]
    calc a₁₂ ^ 3 * c * q₁₂ / -(a₁₂⁻¹ * q₁₂)
        = -((a₁₂ ^ 2) ^ 2 * c) := by field_simp [ha12, hq12]
      _ = -(a ^ 2 * c) := by rw [ha_sqrt]
  have huv : qTheta (q ^ 2) (u * v) = qTheta (q ^ 2) (-(a * c * q)) := by
    have huv_eq : u * v = q ^ 2 / -(a * c * q) := by
      dsimp only [u, v]
      rw [← ha_sqrt, ← hq_sqrt]
      field_simp [ha12, hq12, hc]
    rw [huv_eq]
    exact qTheta_div_self hq2 hq20 (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hc) hq0))
  have hudv : u / v = -(a ^ 2 * c) := by
    dsimp only [u, v]
    calc -(a₁₂ * q₁₂) / (a₁₂⁻¹ ^ 3 * c⁻¹ * q₁₂)
        = -((a₁₂ ^ 2) ^ 2 * c) := by field_simp [ha12, hq12, hc]
      _ = -(a ^ 2 * c) := by rw [ha_sqrt]
  have hxv : x * v = q := by
    dsimp only [x, v]
    calc a₁₂ ^ 3 * c * q₁₂ * (a₁₂⁻¹ ^ 3 * c⁻¹ * q₁₂)
        = q₁₂ ^ 2 := by field_simp [ha12, hc]
      _ = q := hq_sqrt
  have hxdv : x / v = a ^ 3 * c ^ 2 := by
    dsimp only [x, v]
    calc a₁₂ ^ 3 * c * q₁₂ / (a₁₂⁻¹ ^ 3 * c⁻¹ * q₁₂)
        = (a₁₂ ^ 2) ^ 3 * c ^ 2 := by field_simp [ha12, hq12, hc]
      _ = a ^ 3 * c ^ 2 := by rw [ha_sqrt]
  have huy : u * y = q := by
    dsimp only [u, y]
    calc -(a₁₂ * q₁₂) * -(a₁₂⁻¹ * q₁₂)
        = q₁₂ ^ 2 := by field_simp [ha12]
      _ = q := hq_sqrt
  have hudy : u / y = a := by
    dsimp only [u, y]
    calc -(a₁₂ * q₁₂) / -(a₁₂⁻¹ * q₁₂)
        = a₁₂ ^ 2 := by field_simp [ha12, hq12]
      _ = a := ha_sqrt
  have hxu : x * u = -(a ^ 2 * c * q) := by
    dsimp only [x, u]
    calc a₁₂ ^ 3 * c * q₁₂ * -(a₁₂ * q₁₂)
        = -((a₁₂ ^ 2) ^ 2 * c * q₁₂ ^ 2) := by ring
      _ = -(a ^ 2 * c * q) := by rw [ha_sqrt, hq_sqrt]
  have hdxu : x / u = -(a * c) := by
    dsimp only [x, u]
    calc a₁₂ ^ 3 * c * q₁₂ / -(a₁₂ * q₁₂)
        = -(a₁₂ ^ 2 * c) := by field_simp [ha12, hq12]
      _ = -(a * c) := by rw [ha_sqrt]
  have hyv : qTheta (q ^ 2) (y * v) = qTheta (q ^ 2) (-(a ^ 2 * c * q)) := by
    have hyv_eq : y * v = q ^ 2 / -(a ^ 2 * c * q) := by
      dsimp only [y, v]
      rw [← ha_sqrt, ← hq_sqrt]
      field_simp [ha12, hq12, hc]
    rw [hyv_eq]
    exact qTheta_div_self hq2 hq20
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hc) hq0))
  have hydv : y / v = -(a * c) := by
    dsimp only [y, v]
    calc -(a₁₂⁻¹ * q₁₂) / (a₁₂⁻¹ ^ 3 * c⁻¹ * q₁₂)
        = -(a₁₂ ^ 2 * c) := by field_simp [ha12, hq12, hc]
      _ = -(a * c) := by rw [ha_sqrt]
  rw [hxy, hxdy, huv, hudv, hxv, hxdv, huy, hudy, hxu, hdxu, hyv, hydv] at hw
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  linear_combination hw

/-- Complex specialization of Kim's Closing Remarks theta identity using
`Complex.isSquare`. -/
theorem kim_identity_five_complex {a c q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    qThetaProd (q ^ 2) [-(a * c * q), -(a * c * q), -(a ^ 2 * c), -(a ^ 2 * c)] -
        a * qThetaProd (q ^ 2) [-(a * c), -(a * c), -(a ^ 2 * c * q), -(a ^ 2 * c * q)] =
      qThetaProd (q ^ 2) [a, a ^ 3 * c ^ 2, q, q] := by
  obtain ⟨a₁₂, ha_sqrt⟩ := Complex.isSquare a
  obtain ⟨q₁₂, hq_sqrt⟩ := Complex.isSquare q
  exact kim_identity_five hq hq0 ha hc (sq a₁₂ ▸ ha_sqrt.symm) (sq q₁₂ ▸ hq_sqrt.symm)

end Identities

/-! ### Domain-authentic non-vacuity and nonvanishing witnesses on `ℝ` and `ℂ` -/

section Witnesses

private lemma real_qTheta_ne_zero_of_neg_arg {q w : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hw : w < 0) :
    qTheta q w ≠ 0 := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0.le]
    exact hq1
  exact qTheta_ne_zero hq fun k hk ↦ by linarith [zpow_pos hq0 k]

private lemma real_qTheta_ne_zero_of_between {q w : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℤ)
    (hlo : q ^ (m + 1) < w) (hhi : w < q ^ m) : qTheta q w ≠ 0 := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0.le]
    exact hq1
  refine qTheta_ne_zero hq fun k hk ↦ ?_
  by_cases hkm : k ≤ m
  · linarith [zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hkm]
  · have hmk : m + 1 ≤ k := by omega
    linarith [zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hmk]

/-- Concrete intended-domain nonvanishing witness on $\mathbb{R}$ for the denominator and
numerator of Theorem 1.1 at
$(q, a, b, c, d) = (1/4, 1/2, 1/3, 1/5, 1/7)$. -/
theorem kim_identity_one_denom_witness :
    qThetaProd ((1 / 4 : ℝ) ^ 2)
        [1 / 2, 1 / 3, (1 / 7) / (1 / 5), (1 / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 7) ^ 2] ≠ 0 ∧
      2 * (1 / 5 : ℝ) ^ 2 *
        (qThetaProd ((1 / 4) ^ 2)
            [(1 / 2) ^ 2, (1 / 3) ^ 2, (1 / 7) ^ 3 / (1 / 5) ^ 3,
              (1 / 2) ^ 2 * (1 / 3) ^ 2 * (1 / 5) ^ 4 * (1 / 7) ^ 4 / (1 / 4) ^ 2] /
          qThetaProd ((1 / 4) ^ 2)
            [1 / 2, 1 / 3, (1 / 7) / (1 / 5),
              (1 / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 7) ^ 2]) ≠ 0 := by
  have hq0 : (0 : ℝ) < (1 / 4) ^ 2 := by norm_num
  have hq1 : ((1 / 4 : ℝ) ^ 2) < 1 := by norm_num
  have hden : qThetaProd ((1 / 4 : ℝ) ^ 2)
      [1 / 2, 1 / 3, (1 / 7) / (1 / 5), (1 / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 7) ^ 2] ≠ 0 := by
    simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 3 (by norm_num) (by norm_num)
  have hnum : qThetaProd ((1 / 4 : ℝ) ^ 2)
      [(1 / 2) ^ 2, (1 / 3) ^ 2, (1 / 7) ^ 3 / (1 / 5) ^ 3,
        (1 / 2) ^ 2 * (1 / 3) ^ 2 * (1 / 5) ^ 4 * (1 / 7) ^ 4 / (1 / 4) ^ 2] ≠ 0 := by
    simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 5 (by norm_num) (by norm_num)
  exact ⟨hden, mul_ne_zero (by norm_num) (div_ne_zero hnum hden)⟩

/-- Concrete intended-domain witness on $\mathbb{R}$ for Theorem 1.2 at $(q, a, b, c, d) = (1/4,
1/2, 1/3, 1/5, 1/7)$, establishing both the
identity and nonvanishing of its right-hand side. -/
theorem kim_identity_two_witness :
    thetaDProd (1 / 2 : ℝ) (1 / 3) (1 / 4) [1 / 5, 1 / 7] +
        sProd (1 / 2) (1 / 3) (1 / 4) [1 / 5, 1 / 7] *
          thetaDProd (1 / 2) (1 / 3) (1 / 4) [(1 / 4) * (1 / 5), (1 / 4) * (1 / 7)] =
      2 * (1 / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 7) / (1 / 4) *
        qThetaProd (1 / 4)
          [-(1 / 2), -(1 / 3), -((1 / 7) / (1 / 5)), -((1 / 2) * (1 / 3) * (1 / 5) * (1 / 7))] ∧
      2 * (1 / 2 : ℝ) * (1 / 3) * (1 / 5) ^ 2 * (1 / 7) / (1 / 4) *
        qThetaProd (1 / 4)
          [-(1 / 2), -(1 / 3), -((1 / 7) / (1 / 5)),
            -((1 / 2) * (1 / 3) * (1 / 5) * (1 / 7))] ≠ 0 := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) < 1 := by norm_num
  refine ⟨kim_identity_two hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_⟩
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  refine mul_ne_zero (by norm_num) (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)))
  · exact real_qTheta_ne_zero_of_neg_arg hq0 hq1 (by norm_num)
  · exact real_qTheta_ne_zero_of_neg_arg hq0 hq1 (by norm_num)
  · exact real_qTheta_ne_zero_of_neg_arg hq0 hq1 (by norm_num)
  · exact real_qTheta_ne_zero_of_neg_arg hq0 hq1 (by norm_num)

/-- Concrete non-real complex witness on $\mathbb{C}$ for Theorem 1.2 at $(q, a, b, c, d) =
(1/4, i/2, 1/3, 1/5, 1/7)$, establishing both the
identity and nonvanishing of its right-hand side. -/
theorem kim_identity_two_complex_witness :
    thetaDProd (Complex.I / 2) (1 / 3) (1 / 4) [1 / 5, 1 / 7] +
        sProd (Complex.I / 2) (1 / 3) (1 / 4) [1 / 5, 1 / 7] *
          thetaDProd (Complex.I / 2) (1 / 3) (1 / 4) [(1 / 4) * (1 / 5), (1 / 4) * (1 / 7)] =
      2 * (Complex.I / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 7) / (1 / 4) *
        qThetaProd (1 / 4)
          [-(Complex.I / 2), -(1 / 3), -((1 / 7) / (1 / 5)),
            -((Complex.I / 2) * (1 / 3) * (1 / 5) * (1 / 7))] ∧
      2 * (Complex.I / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 7) / (1 / 4) *
        qThetaProd (1 / 4)
          [-(Complex.I / 2), -(1 / 3), -((1 / 7) / (1 / 5)),
            -((Complex.I / 2) * (1 / 3) * (1 / 5) * (1 / 7))] ≠ 0 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hqR0 : (0 : ℝ) < 1 / 4 := by norm_num
  have ha : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  have hreal_pow (k : ℤ) : (0 : ℝ) < ((1 / 4 : ℂ) ^ k).re ∧ ((1 / 4 : ℂ) ^ k).im = 0 := by
    have hcast : ((1 / 4 : ℂ) ^ k) = (((1 / 4 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨zpow_pos hqR0 k, rfl⟩
  refine ⟨kim_identity_two hq (by norm_num) ha (by norm_num) (by norm_num) (by norm_num), ?_⟩
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  refine mul_ne_zero
    (div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) (by norm_num))
        (by norm_num)) (by norm_num))
      (by norm_num))
    (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)))
  · refine qTheta_ne_zero hq fun k hk ↦ ?_
    have him := congrArg Complex.im hk
    rw [(hreal_pow k).2] at him
    norm_num at him
  · refine qTheta_ne_zero hq fun k hk ↦ ?_
    have hre := congrArg Complex.re hk
    linarith [(hreal_pow k).1, show (-(1 / 3 : ℂ)).re = -(1 / 3) by norm_num]
  · refine qTheta_ne_zero hq fun k hk ↦ ?_
    have hre := congrArg Complex.re hk
    linarith [(hreal_pow k).1, show (-((1 / 7 : ℂ) / (1 / 5))).re = -(5 / 7) by norm_num]
  · refine qTheta_ne_zero hq fun k hk ↦ ?_
    have him := congrArg Complex.im hk
    rw [(hreal_pow k).2] at him
    norm_num at him

/-- Concrete intended-domain witness on $\mathbb{R}$ for Theorem 1.3 at $(q, a, b, c, d) = (1/4,
1/2, 1/3, 1/5, 1/7)$, establishing denominator
nonvanishing, the identity itself, and nonvanishing of its right-hand side. -/
theorem kim_identity_three_witness :
    qThetaProd ((1 / 4 : ℝ) ^ 2)
        [1 / 2, 1 / 3, (1 / 2) * (1 / 3) * (1 / 5) ^ 2,
          (1 / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 4)] ≠ 0 ∧
      thetaDProd (1 / 2 : ℝ) (1 / 3) (1 / 4) [1 / 5, (1 / 4) * (1 / 5), 1 / 7] -
          sProd (1 / 2) (1 / 3) (1 / 4) [1 / 7] *
            thetaDProd (1 / 2) (1 / 3) (1 / 4)
              [1 / 5, (1 / 4) * (1 / 5), (1 / 4) * (1 / 7)] =
        -(2 * (1 / 2) * (1 / 3) * (1 / 5) * (1 / 7) ^ 2 / (1 / 4)) *
          (qThetaProd ((1 / 4) ^ 2)
              [(1 / 2) ^ 2, (1 / 3) ^ 2, (1 / 2) ^ 2 * (1 / 3) ^ 2 * (1 / 5) ^ 4,
                (1 / 2) * (1 / 3) * (1 / 7) ^ 2 * (1 / 4)] /
            qThetaProd ((1 / 4) ^ 2)
              [1 / 2, 1 / 3, (1 / 2) * (1 / 3) * (1 / 5) ^ 2,
                (1 / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 4)]) ∧
      -(2 * (1 / 2 : ℝ) * (1 / 3) * (1 / 5) * (1 / 7) ^ 2 / (1 / 4)) *
        (qThetaProd ((1 / 4) ^ 2)
            [(1 / 2) ^ 2, (1 / 3) ^ 2, (1 / 2) ^ 2 * (1 / 3) ^ 2 * (1 / 5) ^ 4,
              (1 / 2) * (1 / 3) * (1 / 7) ^ 2 * (1 / 4)] /
          qThetaProd ((1 / 4) ^ 2)
            [1 / 2, 1 / 3, (1 / 2) * (1 / 3) * (1 / 5) ^ 2,
              (1 / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 4)]) ≠ 0 := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hq0 : (0 : ℝ) < (1 / 4) ^ 2 := by norm_num
  have hq1 : ((1 / 4 : ℝ) ^ 2) < 1 := by norm_num
  have hden : qThetaProd ((1 / 4 : ℝ) ^ 2)
      [1 / 2, 1 / 3, (1 / 2) * (1 / 3) * (1 / 5) ^ 2,
        (1 / 2) * (1 / 3) * (1 / 5) ^ 2 * (1 / 4)] ≠ 0 := by
    simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 1 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 2 (by norm_num) (by norm_num)
  have hnum : qThetaProd ((1 / 4 : ℝ) ^ 2)
      [(1 / 2) ^ 2, (1 / 3) ^ 2, (1 / 2) ^ 2 * (1 / 3) ^ 2 * (1 / 5) ^ 4,
        (1 / 2) * (1 / 3) * (1 / 7) ^ 2 * (1 / 4)] ≠ 0 := by
    simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 0 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 3 (by norm_num) (by norm_num)
    · exact real_qTheta_ne_zero_of_between hq0 hq1 2 (by norm_num) (by norm_num)
  exact ⟨hden,
    kim_identity_three hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hden,
    mul_ne_zero (by norm_num) (div_ne_zero hnum hden)⟩

/-- Concrete intended-domain witness on $\mathbb{R}$ for Theorem 1.4 at $(q, a, b, c, d) = (1/4,
1/2, 1/3, 1/5, 1/7)$, establishing both the
identity and nonvanishing of its right-hand side. -/
theorem kim_identity_four_witness :
    thetaAHat (1 / 2 : ℝ) (1 / 3) (1 / 4) (1 / 5) *
          thetaACheck (1 / 2) (1 / 3) (1 / 4) ((1 / 4) * (1 / 5)) *
          thetaAHat (1 / 2) (1 / 3) (1 / 4) (1 / 7) -
        thetaAHat (1 / 2) (1 / 3) (1 / 4) (-(1 / 5)) *
          thetaACheck (1 / 2) (1 / 3) (1 / 4) (-(1 / 4) * (1 / 5)) *
          thetaAHat (1 / 2) (1 / 3) (1 / 4) (-(1 / 7)) -
        (1 / 7) * sProd (1 / 2) (1 / 3) (1 / 4) [1 / 7] *
          (thetaAHat (1 / 2) (1 / 3) (1 / 4) (1 / 5) *
              thetaACheck (1 / 2) (1 / 3) (1 / 4) ((1 / 4) * (1 / 5)) *
              thetaACheck (1 / 2) (1 / 3) (1 / 4) ((1 / 4) * (1 / 7)) +
            thetaAHat (1 / 2) (1 / 3) (1 / 4) (-(1 / 5)) *
              thetaACheck (1 / 2) (1 / 3) (1 / 4) (-(1 / 4) * (1 / 5)) *
              thetaACheck (1 / 2) (1 / 3) (1 / 4) (-(1 / 4) * (1 / 7))) =
      -(2 * (1 / 2) * (1 / 3) * (1 / 7) ^ 3 / (1 / 4)) *
        qThetaProd (1 / 4)
          [-((1 / 2) * (1 / 5) ^ 2), -((1 / 3) * (1 / 5) ^ 2),
            -((1 / 2) * (1 / 3) * (1 / 5) ^ 2)] *
        qThetaProd ((1 / 4) ^ 2)
          [(1 / 2) * (1 / 7) ^ 2 * (1 / 4), (1 / 3) * (1 / 7) ^ 2 * (1 / 4),
            (1 / 2) * (1 / 3) * (1 / 7) ^ 2 * (1 / 4)] ∧
      -(2 * (1 / 2 : ℝ) * (1 / 3) * (1 / 7) ^ 3 / (1 / 4)) *
        qThetaProd (1 / 4)
          [-((1 / 2) * (1 / 5) ^ 2), -((1 / 3) * (1 / 5) ^ 2),
            -((1 / 2) * (1 / 3) * (1 / 5) ^ 2)] *
        qThetaProd ((1 / 4) ^ 2)
          [(1 / 2) * (1 / 7) ^ 2 * (1 / 4), (1 / 3) * (1 / 7) ^ 2 * (1 / 4),
            (1 / 2) * (1 / 3) * (1 / 7) ^ 2 * (1 / 4)] ≠ 0 := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hqR0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hqR1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hq20 : (0 : ℝ) < (1 / 4) ^ 2 := by norm_num
  have hq21 : ((1 / 4 : ℝ) ^ 2) < 1 := by norm_num
  refine ⟨kim_identity_four hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    ?_⟩
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  refine mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)))
    (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
  · exact real_qTheta_ne_zero_of_neg_arg hqR0 hqR1 (by norm_num)
  · exact real_qTheta_ne_zero_of_neg_arg hqR0 hqR1 (by norm_num)
  · exact real_qTheta_ne_zero_of_neg_arg hqR0 hqR1 (by norm_num)
  · exact real_qTheta_ne_zero_of_between hq20 hq21 2 (by norm_num) (by norm_num)
  · exact real_qTheta_ne_zero_of_between hq20 hq21 2 (by norm_num) (by norm_num)
  · exact real_qTheta_ne_zero_of_between hq20 hq21 2 (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2609_09751
