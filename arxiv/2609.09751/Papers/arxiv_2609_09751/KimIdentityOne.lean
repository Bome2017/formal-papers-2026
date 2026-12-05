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
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Elementary Proof of Kim's First General Theta Function Identity (`arXiv:2609.09751`, Section 2)

This module formalizes Section 2 of Dazhao Tang's *An elementary approach to
Sun Kim's general theta function identities* (`arXiv:2609.09751`, `Gene_theta_iden_v2.tex`),
establishing an elementary $q$-series proof of Sun Kim's first general theta function identity
(`\label{Main-THM-1}`, equation `\label{Kim-iden-1}`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_09751.eight_mul_thetaDProd_three_sub_eq_sum`,
  `Papers.arxiv_2609_09751.thetaDProd_three_sub_eq_sum`: cyclic expansion of
  $\mathscr{D}(x_1^2, x_2^2, x_3^2) - \mathscr{S}(x_1^2, x_2^2, x_3^2)
  \mathscr{D}(q x_1^2, q x_2^2, q x_3^2)$ in terms of $D$, $M$, and $N$.
* `Papers.arxiv_2609_09751.fund_lem_one_mul`, `Papers.arxiv_2609_09751.fund_lem_one`:
  Lemma 2.1 (`\label{Fund-Lem-1}`, equation `\label{Fund-iden-1}`), expressing the left-hand side
  of Kim's identity in terms of $C(r, z)$ in both cleared-denominator and quotient forms.
* `Papers.arxiv_2609_09751.thetaH_eq`,
  `thetaS`, `thetaC_eq_mul_thetaS`, `cubic_parity_identity_mul`,
  `Papers.arxiv_2609_09751.cubic_parity_identity` (`\label{Key-iden-1}` / `\label{Key-iden-2}`),
  `Papers.arxiv_2609_09751.weierstrass_sub_for_thetaC_mul`,
  `Papers.arxiv_2609_09751.weierstrass_sub_for_thetaC`: intermediate
  Jacobi triple product and Weierstrass three-term evaluations.
* `Papers.arxiv_2609_09751.fund_lem_two_mul`, `Papers.arxiv_2609_09751.fund_lem_two`:
  Lemma 2.2, evaluating $C(r, z) = 2 \theta(r^3, z^2; q^2) /
  \theta(r, z; q^2)$ in both cleared-denominator and quotient forms.
* `Papers.arxiv_2609_09751.kim_identity_one_mul`, `Papers.arxiv_2609_09751.kim_identity_one`,
  `Papers.arxiv_2609_09751.kim_identity_one_complex`: Theorem 1.1 (`\label{Main-THM-1}`,
  equation `\label{Kim-iden-1}`) over a general complete normed field $\mathbb{k}$ and over
  $\mathbb{C}$ with $x_3 = \sqrt{cd}$.

## Source correspondence

* `Gene_theta_iden_v2.tex` (`arXiv:2609.09751`), Section 2:
  - Subsection 2.1: `eight_mul_thetaDProd_three_sub_eq_sum`,
    `thetaDProd_three_sub_eq_sum`, and `fund_lem_one_mul` / `fund_lem_one`.
  - Subsection 2.2: `thetaH_eq`, `thetaC_eq_mul_thetaS`,
    `cubic_parity_identity_mul` / `cubic_parity_identity` (`\label{Key-iden-1}` /
    `\label{Key-iden-2}`), `weierstrass_sub_for_thetaC_mul` / `weierstrass_sub_for_thetaC`,
    `fund_lem_two_mul` / `fund_lem_two`, and
    `kim_identity_one_mul` / `kim_identity_one` / `kim_identity_one_complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09751

open TauCeti

/-! ### Subsection 2.1: Cyclic decomposition and Lemma 2.1 -/

section LemmaOne

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_sq_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma qPochhammerInf_sq_triple_prod {q : 𝕜} (hq : ‖q‖ < 1) (h2 : (2 : 𝕜) ≠ 0) :
    qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (-q) (q ^ 2) ^ 2 *
      qPochhammerInf q (q ^ 2) ^ 2 = 1 := by
  have heven : qPochhammerInf (-q) q =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
    rwa [show -q * q = -q ^ 2 by ring] at h
  have hprod2 : 2 * (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) ^ 2 = 2 := by
    calc 2 * (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) ^ 2
        = (2 * qPochhammerInf (-q) q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2 := by ring
      _ = qTheta q (-1) * qTheta (q ^ 2) q := by
            rw [← qTheta_neg_one_eq_qPochhammerInf hq, ← qTheta_sq_self_eq_qPochhammerInf hq]
      _ = 2 := qTheta_neg_one_mul_qTheta_sq_self hq
  have heuler : (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2)) ^ 2 = 1 :=
    mul_left_cancel₀ h2 (by rw [hprod2, mul_one])
  rw [heven] at heuler
  calc qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (-q) (q ^ 2) ^ 2 *
          qPochhammerInf q (q ^ 2) ^ 2
      = (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
          qPochhammerInf q (q ^ 2)) ^ 2 := by ring
    _ = 1 := heuler

private lemma qTheta_sq_mul_theta_triple {q w : 𝕜} (hq : ‖q‖ < 1) :
    qTheta (q ^ 2) w * (qTheta (q ^ 2) (-w) * qTheta (q ^ 2) (w * q) * qTheta (q ^ 2) (-(w * q))) =
      qTheta (q ^ 2) (w ^ 2) := by
  calc qTheta (q ^ 2) w *
          (qTheta (q ^ 2) (-w) * qTheta (q ^ 2) (w * q) * qTheta (q ^ 2) (-(w * q)))
      = (qTheta (q ^ 2) w * qTheta (q ^ 2) (q * w)) *
          (qTheta (q ^ 2) (-w) * qTheta (q ^ 2) (q * (-w))) := by
          rw [show w * q = q * w by ring, show -(q * w) = q * (-w) by ring]
          ring
    _ = qTheta q w * qTheta q (-w) := by
          rw [← qTheta_eq_qTheta_sq_mul hq w, ← qTheta_eq_qTheta_sq_mul hq (-w)]
    _ = qTheta (q ^ 2) (w ^ 2) := (qTheta_sq_sq_eq_mul_neg hq w).symm

/-- Cleared-factor cyclic expansion:
$8(\mathscr{D}(u_1, u_2, u_3) - \mathscr{S}(u_1, u_2, u_3)\mathscr{D}(qu_1, qu_2, qu_3)) =
-4 \sum_{(i,j,k) \in S} D(u_i)(N(u_j)M(u_k) + M(u_j)N(u_k))$ for $S = \{(1,2,3),(2,3,1),(3,1,2)\}$,
valid without characteristic restrictions. -/
theorem eight_mul_thetaDProd_three_sub_eq_sum {a b q u₁ u₂ u₃ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) :
    8 * (thetaDProd a b q [u₁, u₂, u₃] -
        sProd a b q [u₁, u₂, u₃] * thetaDProd a b q [q * u₁, q * u₂, q * u₃]) =
      -4 * (thetaD a b q u₁ *
          (thetaN a b q u₂ * thetaM a b q u₃ + thetaM a b q u₂ * thetaN a b q u₃) +
        thetaD a b q u₂ *
          (thetaN a b q u₃ * thetaM a b q u₁ + thetaM a b q u₃ * thetaN a b q u₁) +
        thetaD a b q u₃ *
          (thetaN a b q u₁ * thetaM a b q u₂ + thetaM a b q u₁ * thetaN a b q u₂)) := by
  have h1 := two_mul_thetaA_eq a b q u₁
  have h2 := two_mul_thetaA_eq a b q u₂
  have h3 := two_mul_thetaA_eq a b q u₃
  have hn1 := two_mul_thetaA_neg_eq a b q u₁
  have hn2 := two_mul_thetaA_neg_eq a b q u₂
  have hn3 := two_mul_thetaA_neg_eq a b q u₃
  have hq1 := two_mul_sTerm_mul_thetaA_mul_q_eq hq hq0 ha hb hu₁
  have hq2 := two_mul_sTerm_mul_thetaA_mul_q_eq hq hq0 ha hb hu₂
  have hq3 := two_mul_sTerm_mul_thetaA_mul_q_eq hq hq0 ha hb hu₃
  have hnq1 := two_mul_sTerm_mul_thetaA_neg_mul_q_eq a b q u₁
  have hnq2 := two_mul_sTerm_mul_thetaA_neg_mul_q_eq a b q u₂
  have hnq3 := two_mul_sTerm_mul_thetaA_neg_mul_q_eq a b q u₃
  rw [thetaDProd_three, thetaDProd_three, sProd_cons, sProd_cons, sProd_cons, sProd_nil, mul_one,
    show -(q * u₁) = -q * u₁ by ring, show -(q * u₂) = -q * u₂ by ring,
    show -(q * u₃) = -q * u₃ by ring]
  set M₁ := thetaM a b q u₁; set D₁ := thetaD a b q u₁; set N₁ := thetaN a b q u₁
  set M₂ := thetaM a b q u₂; set D₂ := thetaD a b q u₂; set N₂ := thetaN a b q u₂
  set M₃ := thetaM a b q u₃; set D₃ := thetaD a b q u₃; set N₃ := thetaN a b q u₃
  calc 8 * (thetaA a b q u₁ * thetaA a b q u₂ * thetaA a b q u₃ -
          thetaA a b q (-u₁) * thetaA a b q (-u₂) * thetaA a b q (-u₃) -
          sTerm a b q u₁ * (sTerm a b q u₂ * sTerm a b q u₃) *
            (thetaA a b q (q * u₁) * thetaA a b q (q * u₂) * thetaA a b q (q * u₃) -
              thetaA a b q (-q * u₁) * thetaA a b q (-q * u₂) * thetaA a b q (-q * u₃)))
      = (2 * thetaA a b q u₁) * (2 * thetaA a b q u₂) * (2 * thetaA a b q u₃) -
          (2 * thetaA a b q (-u₁)) * (2 * thetaA a b q (-u₂)) * (2 * thetaA a b q (-u₃)) -
          (2 * (sTerm a b q u₁ * thetaA a b q (q * u₁))) *
            (2 * (sTerm a b q u₂ * thetaA a b q (q * u₂))) *
            (2 * (sTerm a b q u₃ * thetaA a b q (q * u₃))) +
          (2 * (sTerm a b q u₁ * thetaA a b q (-q * u₁))) *
            (2 * (sTerm a b q u₂ * thetaA a b q (-q * u₂))) *
            (2 * (sTerm a b q u₃ * thetaA a b q (-q * u₃))) := by ring
    _ = (M₁ + D₁ - N₁) * (M₂ + D₂ - N₂) * (M₃ + D₃ - N₃) -
          (M₁ - D₁ - N₁) * (M₂ - D₂ - N₂) * (M₃ - D₃ - N₃) -
          (M₁ + D₁ + N₁) * (M₂ + D₂ + N₂) * (M₃ + D₃ + N₃) +
          (M₁ - D₁ + N₁) * (M₂ - D₂ + N₂) * (M₃ - D₃ + N₃) := by
          rw [h1, h2, h3, hn1, hn2, hn3, hq1, hq2, hq3, hnq1, hnq2, hnq3]
    _ = -4 * (D₁ * (N₂ * M₃ + M₂ * N₃) + D₂ * (N₃ * M₁ + M₃ * N₁) +
          D₃ * (N₁ * M₂ + M₁ * N₂)) := by ring

/-- Cyclic expansion at $(x_1^2, x_2^2, x_3^2)$ when $2 \ne 0$:
$\mathscr{D}(x_1^2, x_2^2, x_3^2) - \mathscr{S}(x_1^2, x_2^2, x_3^2)
\mathscr{D}(q x_1^2, q x_2^2, q x_3^2) = -\frac{1}{2} \sum_{(i,j,k) \in S}
D(x_i^2)\{N(x_j^2)M(x_k^2) + M(x_j^2)N(x_k^2)\}$. -/
theorem thetaDProd_three_sub_eq_sum {a b c d q x₃ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx₃ : x₃ ^ 2 = c * d) (h2 : (2 : 𝕜) ≠ 0) :
    thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
        sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
          thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2] =
      -(1 / 2) * (thetaD a b q (c ^ 2) *
          (thetaN a b q (d ^ 2) * thetaM a b q (x₃ ^ 2) +
            thetaM a b q (d ^ 2) * thetaN a b q (x₃ ^ 2)) +
        thetaD a b q (d ^ 2) *
          (thetaN a b q (x₃ ^ 2) * thetaM a b q (c ^ 2) +
            thetaM a b q (x₃ ^ 2) * thetaN a b q (c ^ 2)) +
        thetaD a b q (x₃ ^ 2) *
          (thetaN a b q (c ^ 2) * thetaM a b q (d ^ 2) +
            thetaM a b q (c ^ 2) * thetaN a b q (d ^ 2))) := by
  have hx₃0 : x₃ ^ 2 ≠ 0 := hx₃ ▸ mul_ne_zero hc hd
  have h8 := eight_mul_thetaDProd_three_sub_eq_sum hq hq0 ha hb (pow_ne_zero 2 hc)
    (pow_ne_zero 2 hd) hx₃0
  have h80 : (8 : 𝕜) ≠ 0 := by
    have : (8 : 𝕜) = 2 * 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  refine mul_left_cancel₀ h80 ?_
  calc 8 * (thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
          sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
            thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2])
      = -4 * _ := h8
    _ = 8 * (-(1 / 2) * _) := by field_simp [h2]; ring

private lemma thetaD_mul_thetaN_thetaM_add {a b q u₁ u₂ u₃ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    qTheta (q ^ 2) a * qTheta (q ^ 2) b *
        (thetaD a b q u₁ *
          (thetaN a b q u₂ * thetaM a b q u₃ + thetaM a b q u₂ * thetaN a b q u₃)) =
      2 * u₁ * sTerm a b q u₂ * sTerm a b q u₃ *
        qTheta (q ^ 2) (a ^ 2) * qTheta (q ^ 2) (b ^ 2) *
        qTheta (q ^ 2) (-(a * b * u₁ ^ 2)) * thetaH q (a * b * u₂ ^ 2) (a * b * u₃ ^ 2) := by
  rw [thetaD_eq hq ha hb hu₁, thetaN_eq hq hq0 ha hb hu₂, thetaM_eq hq hq0 ha hb hu₃,
    thetaN_eq hq hq0 ha hb hu₃, thetaM_eq hq hq0 ha hb hu₂, thetaH_def]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  set E_neg2 := qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2
  set E_pos := qPochhammerInf q (q ^ 2) ^ 2
  set E_neg := qPochhammerInf (-q) (q ^ 2) ^ 2
  set ta := qTheta (q ^ 2) (-a) * qTheta (q ^ 2) (a * q) * qTheta (q ^ 2) (-(a * q))
  set tb := qTheta (q ^ 2) (-b) * qTheta (q ^ 2) (b * q) * qTheta (q ^ 2) (-(b * q))
  have hprod : E_neg2 * E_neg * E_pos = 1 := by
    dsimp only [E_neg2, E_neg, E_pos]
    exact qPochhammerInf_sq_triple_prod hq h2
  have hta : qTheta (q ^ 2) a * ta = qTheta (q ^ 2) (a ^ 2) := qTheta_sq_mul_theta_triple hq
  have htb : qTheta (q ^ 2) b * tb = qTheta (q ^ 2) (b ^ 2) := qTheta_sq_mul_theta_triple hq
  have h_arg1 : a * b * q * u₂ ^ 2 = q * (a * b * u₂ ^ 2) := by ring
  have h_arg2 : -(a * b * q * u₃ ^ 2) = -(q * (a * b * u₃ ^ 2)) := by ring
  have h_arg4 : a * b * q * u₃ ^ 2 = q * (a * b * u₃ ^ 2) := by ring
  rw [h_arg1, h_arg2, h_arg4]
  have h_alg : qTheta (q ^ 2) a * qTheta (q ^ 2) b *
        (2 * u₁ * E_neg2 * (qTheta (q ^ 2) (-a) * (qTheta (q ^ 2) (-b) *
            qTheta (q ^ 2) (-(a * b * u₁ ^ 2)))) *
          (E_pos * sTerm a b q u₂ * (qTheta (q ^ 2) (a * q) * (qTheta (q ^ 2) (b * q) *
              qTheta (q ^ 2) (q * (a * b * u₂ ^ 2)))) *
            (E_neg * sTerm a b q u₃ * (qTheta (q ^ 2) (-(a * q)) * (qTheta (q ^ 2) (-(b * q)) *
              qTheta (q ^ 2) (-(q * (a * b * u₃ ^ 2)))))) +
          E_neg * sTerm a b q u₂ * (qTheta (q ^ 2) (-(a * q)) * (qTheta (q ^ 2) (-(b * q)) *
              qTheta (q ^ 2) (-(q * (a * b * u₂ ^ 2))))) *
            (E_pos * sTerm a b q u₃ * (qTheta (q ^ 2) (a * q) * (qTheta (q ^ 2) (b * q) *
              qTheta (q ^ 2) (q * (a * b * u₃ ^ 2))))))) =
      2 * u₁ * sTerm a b q u₂ * sTerm a b q u₃ *
        (E_neg2 * E_neg * E_pos) *
        (qTheta (q ^ 2) a * ta) * (qTheta (q ^ 2) b * tb) *
        qTheta (q ^ 2) (-(a * b * u₁ ^ 2)) *
        (qTheta (q ^ 2) (q * (a * b * u₂ ^ 2)) * qTheta (q ^ 2) (-(q * (a * b * u₃ ^ 2))) +
          qTheta (q ^ 2) (-(q * (a * b * u₂ ^ 2))) *
            qTheta (q ^ 2) (q * (a * b * u₃ ^ 2))) := by
    dsimp only [ta, tb]; ring
  rw [h_alg, hprod, hta, htb]
  ring

/-- Cleared-denominator form of Lemma 2.1 (`\label{Fund-Lem-1}`, equation `\label{Fund-iden-1}`):
for $x_1 = c$, $x_2 = d$, $x_3^2 = c d$, $r = d / c$, and $z = a b c^2 d^2$,
$\theta(a, b; q^2)\bigl(\mathscr{D}(x_1^2, x_2^2, x_3^2) - \mathscr{S}(x_1^2, x_2^2, x_3^2)
\mathscr{D}(q x_1^2, q x_2^2, q x_3^2)\bigr) =
-\frac{c^2 z^2}{q^2} \theta(a^2, b^2; q^2) C(r, z)$. -/
theorem fund_lem_one_mul {a b c d q x₃ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx₃ : x₃ ^ 2 = c * d) (h2 : (2 : 𝕜) ≠ 0) :
    qTheta (q ^ 2) a * qTheta (q ^ 2) b *
        (thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
          sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
            thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2]) =
      -(c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2) *
        qThetaProd (q ^ 2) [a ^ 2, b ^ 2] * thetaC q (d / c) (a * b * c ^ 2 * d ^ 2) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hx₃2 : x₃ ^ 2 ≠ 0 := hx₃ ▸ mul_ne_zero hc hd
  rw [thetaDProd_three_sub_eq_sum hq hq0 ha hb hc hd hx₃ h2]
  have ht1 := thetaD_mul_thetaN_thetaM_add hq hq0 ha hb hc2 hd2 hx₃2 h2
  have ht2 := thetaD_mul_thetaN_thetaM_add hq hq0 ha hb hd2 hx₃2 hc2 h2
  have ht3 := thetaD_mul_thetaN_thetaM_add hq hq0 ha hb hx₃2 hc2 hd2 h2
  have h1_c : 2 * c ^ 2 * sTerm a b q (d ^ 2) * sTerm a b q (x₃ ^ 2) =
      2 * (c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2 * (d / c) ^ 2) := by
    rw [sTerm_def, sTerm_def, hx₃]
    field_simp [hq0, hc]
  have h1_d : 2 * d ^ 2 * sTerm a b q (x₃ ^ 2) * sTerm a b q (c ^ 2) =
      2 * (c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2) := by
    rw [sTerm_def, sTerm_def, hx₃]
    field_simp [hq0, hd]
  have h1_x : 2 * x₃ ^ 2 * sTerm a b q (c ^ 2) * sTerm a b q (d ^ 2) =
      2 * (c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2 * (d / c)) := by
    rw [sTerm_def, sTerm_def, hx₃]
    field_simp [hq0, hc, hd]
  have ha1 : a * b * (c ^ 2) ^ 2 = a * b * c ^ 2 * d ^ 2 / (d / c) ^ 2 := by field_simp [hc, hd]
  have ha2 : a * b * (d ^ 2) ^ 2 = a * b * c ^ 2 * d ^ 2 * (d / c) ^ 2 := by field_simp [hc]
  have ha3 : a * b * (x₃ ^ 2) ^ 2 = a * b * c ^ 2 * d ^ 2 := by rw [hx₃]; ring
  rw [h1_c, ha1, ha2, ha3] at ht1
  rw [h1_d, ha1, ha2, ha3] at ht2
  rw [h1_x, ha1, ha2, ha3] at ht3
  set P := qTheta (q ^ 2) a * qTheta (q ^ 2) b
  set C := thetaC q (d / c) (a * b * c ^ 2 * d ^ 2)
  set F := c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2 *
    (qTheta (q ^ 2) (a ^ 2) * qTheta (q ^ 2) (b ^ 2))
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  calc P * (-(1 / 2) * (thetaD a b q (c ^ 2) *
            (thetaN a b q (d ^ 2) * thetaM a b q (x₃ ^ 2) +
              thetaM a b q (d ^ 2) * thetaN a b q (x₃ ^ 2)) +
          thetaD a b q (d ^ 2) *
            (thetaN a b q (x₃ ^ 2) * thetaM a b q (c ^ 2) +
              thetaM a b q (x₃ ^ 2) * thetaN a b q (c ^ 2)) +
          thetaD a b q (x₃ ^ 2) *
            (thetaN a b q (c ^ 2) * thetaM a b q (d ^ 2) +
              thetaM a b q (c ^ 2) * thetaN a b q (d ^ 2))))
      = -(1 / 2) * (P * (thetaD a b q (c ^ 2) *
            (thetaN a b q (d ^ 2) * thetaM a b q (x₃ ^ 2) +
              thetaM a b q (d ^ 2) * thetaN a b q (x₃ ^ 2))) +
          P * (thetaD a b q (d ^ 2) *
            (thetaN a b q (x₃ ^ 2) * thetaM a b q (c ^ 2) +
              thetaM a b q (x₃ ^ 2) * thetaN a b q (c ^ 2))) +
          P * (thetaD a b q (x₃ ^ 2) *
            (thetaN a b q (c ^ 2) * thetaM a b q (d ^ 2) +
              thetaM a b q (c ^ 2) * thetaN a b q (d ^ 2)))) := by ring
    _ = -(1 / 2) * (2 * F * C) := by
          rw [ht1, ht2, ht3]
          dsimp only [F, C]
          rw [thetaC_def]
          ring
    _ = -(c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2) *
          (qTheta (q ^ 2) (a ^ 2) * qTheta (q ^ 2) (b ^ 2)) *
          thetaC q (d / c) (a * b * c ^ 2 * d ^ 2) := by
          dsimp only [F, C]
          field_simp [h2]

/-- Quotient form of Lemma 2.1 (`\label{Fund-Lem-1}`, equation `\label{Fund-iden-1}`):
$\mathscr{D}(x_1^2, x_2^2, x_3^2) - \mathscr{S}(x_1^2, x_2^2, x_3^2)
\mathscr{D}(q x_1^2, q x_2^2, q x_3^2) =
-\frac{c^2 z^2}{q^2} \frac{\theta(a^2, b^2; q^2)}{\theta(a, b; q^2)} C(r, z)$. -/
theorem fund_lem_one {a b c d q x₃ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hx₃ : x₃ ^ 2 = c * d) (h2 : (2 : 𝕜) ≠ 0)
    (ha_th : qTheta (q ^ 2) a ≠ 0) (hb_th : qTheta (q ^ 2) b ≠ 0) :
    thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
        sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
          thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2] =
      -(c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2) *
        (qThetaProd (q ^ 2) [a ^ 2, b ^ 2] / qThetaProd (q ^ 2) [a, b]) *
        thetaC q (d / c) (a * b * c ^ 2 * d ^ 2) := by
  have hab_th : qTheta (q ^ 2) a * qTheta (q ^ 2) b ≠ 0 := mul_ne_zero ha_th hb_th
  have hmul := fund_lem_one_mul hq hq0 ha hb hc hd hx₃ h2
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one] at hmul ⊢
  refine mul_left_cancel₀ hab_th ?_
  calc qTheta (q ^ 2) a * qTheta (q ^ 2) b *
          (thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
            sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
              thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2])
      = -(c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2) *
          (qTheta (q ^ 2) (a ^ 2) * qTheta (q ^ 2) (b ^ 2)) *
          thetaC q (d / c) (a * b * c ^ 2 * d ^ 2) := hmul
    _ = qTheta (q ^ 2) a * qTheta (q ^ 2) b *
          (-(c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2) *
            (qTheta (q ^ 2) (a ^ 2) * qTheta (q ^ 2) (b ^ 2) /
              (qTheta (q ^ 2) a * qTheta (q ^ 2) b)) *
            thetaC q (d / c) (a * b * c ^ 2 * d ^ 2)) := by
          field_simp [hab_th]

end LemmaOne

/-! ### Subsection 2.2: Evaluation of $C(r, z)$ and Theorem 1.1 -/

section LemmaTwoAndMainTheorem

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm

/-- Evaluation of $H(X, Y)$:
$H(X, Y) = 2 (-q^2; q^2)_\infty^2 \theta(q^2 X Y, q^2 X / Y; q^4)$. -/
theorem thetaH_eq {q X Y : 𝕜} (hq : ‖q‖ < 1) (hX : X ≠ 0) (hY : Y ≠ 0) :
    thetaH q X Y =
      2 * qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
        qThetaProd (q ^ 4) [q ^ 2 * X * Y, q ^ 2 * X / Y] := by
  rw [thetaH_def, qTheta_sq_parity_add hq hX hY]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one, mul_div_assoc]
  ring

/-- The auxiliary combination $S(r, z)$ in Subsection 2.2. -/
noncomputable def thetaS (q r z : 𝕜) : 𝕜 :=
  r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) *
      qThetaProd (q ^ 4) [z ^ 2 * r ^ 2 * q ^ 2, r ^ 2 * q ^ 2] +
    qTheta (q ^ 2) (-(z * r ^ 2)) *
      qThetaProd (q ^ 4) [z ^ 2 * q ^ 2 / r ^ 2, r ^ 2 * q ^ 2] +
    r * qTheta (q ^ 2) (-z) * qThetaProd (q ^ 4) [z ^ 2 * q ^ 2, r ^ 4 * q ^ 2]

omit [CompleteSpace 𝕜] in
/-- Definition equation for `thetaS`. -/
theorem thetaS_def (q r z : 𝕜) :
    thetaS q r z =
      r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) *
          (qTheta (q ^ 4) (z ^ 2 * r ^ 2 * q ^ 2) * qTheta (q ^ 4) (r ^ 2 * q ^ 2)) +
        qTheta (q ^ 2) (-(z * r ^ 2)) *
          (qTheta (q ^ 4) (z ^ 2 * q ^ 2 / r ^ 2) * qTheta (q ^ 4) (r ^ 2 * q ^ 2)) +
        r * qTheta (q ^ 2) (-z) *
          (qTheta (q ^ 4) (z ^ 2 * q ^ 2) * qTheta (q ^ 4) (r ^ 4 * q ^ 2)) := by
  simp [thetaS, mul_assoc]

/-- Factorization $C(r, z) = 2 (-q^2; q^2)_\infty^2 S(r, z)$. -/
theorem thetaC_eq_mul_thetaS {q r z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0) :
    thetaC q r z = 2 * qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * thetaS q r z := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by decide)
  have hq40 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
  have hr4q2 : r ^ 4 * q ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 2 hq0)
  have hrefl : qTheta (q ^ 4) (q ^ 2 * (z / r ^ 2) / (z * r ^ 2)) =
      qTheta (q ^ 4) (r ^ 4 * q ^ 2) := by
    have h1 := qTheta_div_self hq4 hq40 hr4q2
    have harg : q ^ 4 / (r ^ 4 * q ^ 2) = q ^ 2 * (z / r ^ 2) / (z * r ^ 2) := by
      field_simp [hq0, hr, hz]
    rwa [harg] at h1
  rw [thetaC_def, thetaH_eq hq (mul_ne_zero hz hr2) hz,
    thetaH_eq hq hz (div_ne_zero hz hr2),
    thetaH_eq hq (div_ne_zero hz hr2) (mul_ne_zero hz hr2),
    thetaS_def]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  rw [hrefl,
    show q ^ 2 * (z * r ^ 2) * z = z ^ 2 * r ^ 2 * q ^ 2 by ring,
    show q ^ 2 * (z * r ^ 2) / z = r ^ 2 * q ^ 2 by field_simp [hz],
    show q ^ 2 * z * (z / r ^ 2) = z ^ 2 * q ^ 2 / r ^ 2 by field_simp [hr],
    show q ^ 2 * z / (z / r ^ 2) = r ^ 2 * q ^ 2 by field_simp [hr, hz],
    show q ^ 2 * (z / r ^ 2) * (z * r ^ 2) = z ^ 2 * q ^ 2 by field_simp [hr]]
  ring

/-- Cleared-denominator cubic parity identity:
$\theta(-r; q^2) \theta(r^3; q^2) =
(-q^2; q^2)_\infty^2 \bigl\{\theta(r^2 q^2; q^4) \theta(r^4; q^4) +
r \theta(r^2; q^4) \theta(r^4 q^2; q^4)\bigr\}$. -/
theorem cubic_parity_identity_mul {q r : 𝕜} (hq : ‖q‖ < 1) (hr : r ≠ 0) :
    qTheta (q ^ 2) (-r) * qTheta (q ^ 2) (r ^ 3) =
      qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
        (qTheta (q ^ 4) (r ^ 2 * q ^ 2) * qTheta (q ^ 4) (r ^ 4) +
          r * qTheta (q ^ 4) (r ^ 2) * qTheta (q ^ 4) (r ^ 4 * q ^ 2)) := by
  rw [mul_comm (r ^ 2) (q ^ 2), mul_comm (r ^ 4) (q ^ 2)]
  exact qTheta_sq_neg_mul_pow_three hq hr

/-- Quotient cubic parity identity:
$(-q^2; q^2)_\infty^2 \bigl\{\theta(r^2 q^2; q^4) \frac{\theta(r^4; q^4)}{\theta(r^2; q^4)} +
r \theta(r^4 q^2; q^4)\bigr\} = \frac{\theta(r^3; q^2)}{\theta(r; q^2)}$. -/
theorem cubic_parity_identity {q r : 𝕜} (hq : ‖q‖ < 1) (hr : r ≠ 0)
    (hr1 : qTheta (q ^ 2) r ≠ 0) (hr2 : qTheta (q ^ 2) (-r) ≠ 0) :
    qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
        (qTheta (q ^ 4) (r ^ 2 * q ^ 2) * (qTheta (q ^ 4) (r ^ 4) / qTheta (q ^ 4) (r ^ 2)) +
          r * qTheta (q ^ 4) (r ^ 4 * q ^ 2)) =
      qTheta (q ^ 2) (r ^ 3) / qTheta (q ^ 2) r :=
  qTheta_sq_pow_three_div hq hr hr1 hr2

/-- Cleared-denominator Weierstrass specialization for $S(r, z)$ (`\label{Der-iden-1}` /
`\label{Der-iden-2}`):
$\theta(r^2; q^4)\bigl(r^2 \theta(-z/r^2; q^2)\theta(z^2 r^2 q^2; q^4) +
\theta(-z r^2; q^2)\theta(z^2 q^2/r^2; q^4)\bigr) =
\theta(r^4; q^4)\theta(-z; q^2)\theta(z^2 q^2; q^4)$. -/
theorem weierstrass_sub_for_thetaC_mul {q r z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hr : r ≠ 0)
    (hz : z ≠ 0) :
    qTheta (q ^ 4) (r ^ 2) *
        (r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) * qTheta (q ^ 4) (z ^ 2 * r ^ 2 * q ^ 2) +
          qTheta (q ^ 2) (-(z * r ^ 2)) * qTheta (q ^ 4) (z ^ 2 * q ^ 2 / r ^ 2)) =
      qTheta (q ^ 4) (r ^ 4) * qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (z ^ 2 * q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by decide)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hx : z * r ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero hz hr2) hq0
  have hy : z * q / r ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero hz hq0) hr2
  have hu : z * q ≠ 0 := mul_ne_zero hz hq0
  have hv : -1 / q ≠ 0 := div_ne_zero (by norm_num) hq0
  have hw := qTheta_weierstrass hq4 hx hy hu hv
  have h1 : z * r ^ 2 * q * (z * q / r ^ 2) = z ^ 2 * q ^ 2 := by field_simp [hr]
  have h2 : z * r ^ 2 * q / (z * q / r ^ 2) = r ^ 4 := by field_simp [hz, hq0, hr]
  have h3 : z * q * (-1 / q) = -z := by field_simp [hq0]
  have h4 : z * q / (-1 / q) = -(z * q ^ 2) := by field_simp [hq0]
  have h5 : z * r ^ 2 * q * (-1 / q) = -(z * r ^ 2) := by field_simp [hq0]
  have h6 : z * r ^ 2 * q / (-1 / q) = -(z * r ^ 2 * q ^ 2) := by field_simp [hq0]
  have h7 : z * q * (z * q / r ^ 2) = z ^ 2 * q ^ 2 / r ^ 2 := by field_simp [hr]
  have h8 : z * q / (z * q / r ^ 2) = r ^ 2 := by field_simp [hz, hq0, hr]
  have h9 : z * r ^ 2 * q * (z * q) = z ^ 2 * r ^ 2 * q ^ 2 := by ring
  have h10 : z * r ^ 2 * q / (z * q) = r ^ 2 := by field_simp [hz, hq0]
  have h11 : z * q / r ^ 2 * (-1 / q) = -(z / r ^ 2) := by field_simp [hq0, hr]
  have h12 : z * q / r ^ 2 / (-1 / q) = -(z * q ^ 2 / r ^ 2) := by field_simp [hq0, hr]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at hw
  have hs1 : qTheta (q ^ 2) (-z) = qTheta (q ^ 4) (-z) * qTheta (q ^ 4) (-(z * q ^ 2)) := by
    have h := qTheta_eq_qTheta_sq_mul hq2 (-z)
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * -z = -(z * q ^ 2) by ring] at h
  have hs2 : qTheta (q ^ 2) (-(z * r ^ 2)) =
      qTheta (q ^ 4) (-(z * r ^ 2)) * qTheta (q ^ 4) (-(z * r ^ 2 * q ^ 2)) := by
    have h := qTheta_eq_qTheta_sq_mul hq2 (-(z * r ^ 2))
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show q ^ 2 * -(z * r ^ 2) = -(z * r ^ 2 * q ^ 2) by ring] at h
  have hs3 : qTheta (q ^ 2) (-(z / r ^ 2)) =
      qTheta (q ^ 4) (-(z / r ^ 2)) * qTheta (q ^ 4) (-(z * q ^ 2 / r ^ 2)) := by
    have h := qTheta_eq_qTheta_sq_mul hq2 (-(z / r ^ 2))
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show q ^ 2 * -(z / r ^ 2) = -(z * q ^ 2 / r ^ 2) by field_simp [hr]] at h
  rw [hs1, hs2, hs3]
  linear_combination -hw

/-- Quotient Weierstrass specialization for $S(r, z)$:
$r^2 \theta(-z/r^2; q^2)\theta(z^2 r^2 q^2; q^4) +
\theta(-z r^2; q^2)\theta(z^2 q^2/r^2; q^4) =
\frac{\theta(r^4; q^4)}{\theta(r^2; q^4)}\theta(-z; q^2)\theta(z^2 q^2; q^4)$. -/
theorem weierstrass_sub_for_thetaC {q r z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hr : r ≠ 0)
    (hz : z ≠ 0) (hr2_th : qTheta (q ^ 4) (r ^ 2) ≠ 0) :
    r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) * qTheta (q ^ 4) (z ^ 2 * r ^ 2 * q ^ 2) +
        qTheta (q ^ 2) (-(z * r ^ 2)) * qTheta (q ^ 4) (z ^ 2 * q ^ 2 / r ^ 2) =
      (qTheta (q ^ 4) (r ^ 4) / qTheta (q ^ 4) (r ^ 2)) *
        qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (z ^ 2 * q ^ 2) := by
  have hmul := weierstrass_sub_for_thetaC_mul hq hq0 hr hz
  refine mul_left_cancel₀ hr2_th ?_
  calc qTheta (q ^ 4) (r ^ 2) *
          (r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) * qTheta (q ^ 4) (z ^ 2 * r ^ 2 * q ^ 2) +
            qTheta (q ^ 2) (-(z * r ^ 2)) * qTheta (q ^ 4) (z ^ 2 * q ^ 2 / r ^ 2))
      = qTheta (q ^ 4) (r ^ 4) * qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (z ^ 2 * q ^ 2) := hmul
    _ = qTheta (q ^ 4) (r ^ 2) *
          ((qTheta (q ^ 4) (r ^ 4) / qTheta (q ^ 4) (r ^ 2)) *
            qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (z ^ 2 * q ^ 2)) := by
          field_simp [hr2_th]

private lemma qTheta_sq_even_zpow_mul {q w : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) (m : ℤ) :
    qTheta (q ^ 2) ((q ^ 2) ^ (2 * m) * w) =
      (q ^ 2) ^ (-(m * (2 * m - 1))) * w ^ (-2 * m) * qTheta (q ^ 2) w := by
  have h := qTheta_zpow_mul (norm_pow_lt_one hq two_ne_zero) (pow_ne_zero 2 hq0) hw (2 * m)
  have heven : (-1 : 𝕜) ^ (2 * m) = 1 := by
    rw [zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
  have hd : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    rw [show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring]
    exact Int.mul_ediv_cancel_left _ two_ne_zero
  rw [heven, hd, one_mul, show -(2 * m) = -2 * m by ring] at h
  exact h

omit [CompleteSpace 𝕜] in
private lemma neg_zpow_even {x : 𝕜} (m : ℤ) : (-x) ^ (2 * m) = x ^ (2 * m) := by
  rw [neg_eq_neg_one_mul x, mul_zpow, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow,
    one_mul]

private lemma fund_lem_two_mul_of_neg_zpow {q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0)
    (k : ℤ) :
    let r := -((q ^ 2) ^ k)
    qTheta (q ^ 2) r * qTheta (q ^ 2) z * thetaC q r z =
      2 * (qTheta (q ^ 2) (r ^ 3) * qTheta (q ^ 2) (z ^ 2)) := by
  intro r
  have hp : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hp0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hqz0 : q * z ≠ 0 := mul_ne_zero hq0 hz
  have hnqz0 : -(q * z) ≠ 0 := neg_ne_zero.mpr hqz0
  have hnz0 : -z ≠ 0 := neg_ne_zero.mpr hz
  have hr2 : r ^ 2 = (q ^ 2) ^ (2 * k) := by
    dsimp only [r]
    rw [neg_sq, ← zpow_natCast ((q ^ 2) ^ k) 2, ← zpow_mul]
    congr 1; ring
  have hr3 : r ^ 3 = (q ^ 2) ^ (3 * k) * (-1) := by
    dsimp only [r]
    rw [Odd.neg_pow (by decide), ← zpow_natCast ((q ^ 2) ^ k) 3, ← zpow_mul]
    ring_nf
  have h_zr2 : -(z * r ^ 2) = (q ^ 2) ^ (2 * k) * (-z) := by rw [hr2]; ring
  have h_zdr2 : -(z / r ^ 2) = (q ^ 2) ^ (2 * (-k)) * (-z) := by
    rw [hr2, div_eq_mul_inv, ← zpow_neg, show -(2 * k) = 2 * (-k) by ring]
    ring
  have h_qzr2 : q * (z * r ^ 2) = (q ^ 2) ^ (2 * k) * (q * z) := by rw [hr2]; ring
  have h_nqzr2 : -(q * (z * r ^ 2)) = (q ^ 2) ^ (2 * k) * (-(q * z)) := by rw [hr2]; ring
  have h_qzdr2 : q * (z / r ^ 2) = (q ^ 2) ^ (2 * (-k)) * (q * z) := by
    rw [hr2, div_eq_mul_inv, ← zpow_neg]; ring_nf
  have h_nqzdr2 : -(q * (z / r ^ 2)) = (q ^ 2) ^ (2 * (-k)) * (-(q * z)) := by
    rw [hr2, div_eq_mul_inv, ← zpow_neg]; ring_nf
  have hz_neg : (-z) ^ (-2 * k) = z ^ (-2 * k) := by
    rw [show -2 * k = 2 * (-k) by ring, neg_zpow_even (-k)]
  have hnz_neg : (-z) ^ (-2 * -k) = z ^ (2 * k) := by
    rw [show -2 * -k = 2 * k by ring, neg_zpow_even k]
  have hqz_neg : (-(q * z)) ^ (-2 * k) = (q * z) ^ (-2 * k) := by
    rw [show -2 * k = 2 * (-k) by ring, neg_zpow_even (-k)]
  have hnqz_neg : (-(q * z)) ^ (-2 * -k) = (q * z) ^ (2 * k) := by
    rw [show -2 * -k = 2 * k by ring, neg_zpow_even k]
  have hqz_pos : (q * z) ^ (-2 * -k) = (q * z) ^ (2 * k) := by
    congr 1; ring
  have hH1 : thetaH q (z * r ^ 2) z =
      (q ^ 2) ^ (-(k * (2 * k - 1))) * (q * z) ^ (-2 * k) * thetaH q z z := by
    rw [thetaH_def, thetaH_def, h_nqzr2, h_qzr2,
      qTheta_sq_even_zpow_mul hq hq0 hqz0 k, qTheta_sq_even_zpow_mul hq hq0 hnqz0 k, hqz_neg]
    ring
  have hH2 : thetaH q z (z / r ^ 2) =
      (q ^ 2) ^ (-((-k) * (2 * (-k) - 1))) * (q * z) ^ (2 * k) * thetaH q z z := by
    rw [thetaH_def, thetaH_def, h_nqzdr2, h_qzdr2,
      qTheta_sq_even_zpow_mul hq hq0 hqz0 (-k), qTheta_sq_even_zpow_mul hq hq0 hnqz0 (-k),
      hnqz_neg, hqz_pos]
    ring
  have hH3 : thetaH q (z / r ^ 2) (z * r ^ 2) = (q ^ 2) ^ (-4 * k ^ 2) * thetaH q z z := by
    rw [thetaH_def, thetaH_def, h_nqzdr2, h_nqzr2, h_qzdr2, h_qzr2,
      qTheta_sq_even_zpow_mul hq hq0 hqz0 (-k), qTheta_sq_even_zpow_mul hq hq0 hnqz0 (-k),
      qTheta_sq_even_zpow_mul hq hq0 hqz0 k, qTheta_sq_even_zpow_mul hq hq0 hnqz0 k,
      hnqz_neg, hqz_neg, hqz_pos]
    have h1 : (q * z) ^ (2 * k) * (q * z) ^ (-2 * k) = 1 := by
      rw [← zpow_add₀ hqz0, show 2 * k + -2 * k = 0 by ring, zpow_zero]
    have hexp : -((-k) * (2 * -k - 1)) + -(k * (2 * k - 1)) = -4 * k ^ 2 := by ring
    calc ((q ^ 2) ^ (-((-k) * (2 * -k - 1))) * (q * z) ^ (2 * k) * qTheta (q ^ 2) (q * z)) *
            ((q ^ 2) ^ (-(k * (2 * k - 1))) * (q * z) ^ (-2 * k) * qTheta (q ^ 2) (-(q * z))) +
          ((q ^ 2) ^ (-((-k) * (2 * -k - 1))) * (q * z) ^ (2 * k) * qTheta (q ^ 2) (-(q * z))) *
            ((q ^ 2) ^ (-(k * (2 * k - 1))) * (q * z) ^ (-2 * k) * qTheta (q ^ 2) (q * z))
        = ((q ^ 2) ^ (-((-k) * (2 * -k - 1))) * (q ^ 2) ^ (-(k * (2 * k - 1)))) *
            ((q * z) ^ (2 * k) * (q * z) ^ (-2 * k)) *
            (qTheta (q ^ 2) (q * z) * qTheta (q ^ 2) (-(q * z)) +
              qTheta (q ^ 2) (-(q * z)) * qTheta (q ^ 2) (q * z)) := by ring
      _ = (q ^ 2) ^ (-4 * k ^ 2) * thetaH q z z := by
            rw [← zpow_add₀ hp0, hexp, h1, mul_one, thetaH_def]
  have hC : thetaC q r z =
      (q ^ 2) ^ (-4 * k ^ 2 + k) * qTheta (q ^ 2) (-z) * thetaH q z z := by
    have hqz_pow_neg : (q * z) ^ (-2 * k) = (q ^ (2 * k))⁻¹ * z ^ (-2 * k) := by
      rw [mul_zpow, show -2 * k = -(2 * k) by ring, zpow_neg]
    rw [thetaC_def, hH1, hH2, hH3, h_zdr2, h_zr2, hr2, qTheta_sq_even_zpow_mul hq hq0 hnz0 (-k),
      qTheta_sq_even_zpow_mul hq hq0 hnz0 k, hnz_neg, hz_neg, hqz_pow_neg, mul_zpow]
    have hqz : (q ^ 2) ^ (2 * k) * (q ^ (2 * k))⁻¹ = (q ^ 2) ^ k := by
      rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, ← zpow_mul, ← zpow_neg,
        ← zpow_add₀ hq0]
      congr 1; ring
    have hq2k : q ^ (2 * k) = (q ^ 2) ^ k := by
      rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat]
    have h_z1 : z ^ (2 * k) * z ^ (-2 * k) = 1 := by
      rw [← zpow_add₀ hz, show 2 * k + -2 * k = 0 by ring, zpow_zero]
    have h_z2 : z ^ (-2 * k) * z ^ (2 * k) = 1 := by
      rw [← zpow_add₀ hz, show -2 * k + 2 * k = 0 by ring, zpow_zero]
    have hexp1 : -((-k) * (2 * (-k) - 1)) + -(k * (2 * k - 1)) + k = -4 * k ^ 2 + k := by ring
    have hexp2 : -(k * (2 * k - 1)) + -((-k) * (2 * (-k) - 1)) + k = -4 * k ^ 2 + k := by ring
    have hexp3 : k + -4 * k ^ 2 = -4 * k ^ 2 + k := by ring
    have ht1 : (q ^ 2) ^ (2 * k) *
          ((q ^ 2) ^ (-((-k) * (2 * (-k) - 1))) * z ^ (2 * k) * qTheta (q ^ 2) (-z)) *
          ((q ^ 2) ^ (-(k * (2 * k - 1))) * ((q ^ (2 * k))⁻¹ * z ^ (-2 * k)) * thetaH q z z) =
        (q ^ 2) ^ (-4 * k ^ 2 + k) * qTheta (q ^ 2) (-z) * thetaH q z z := by
      calc (q ^ 2) ^ (2 * k) *
              ((q ^ 2) ^ (-((-k) * (2 * (-k) - 1))) * z ^ (2 * k) * qTheta (q ^ 2) (-z)) *
              ((q ^ 2) ^ (-(k * (2 * k - 1))) * ((q ^ (2 * k))⁻¹ * z ^ (-2 * k)) * thetaH q z z)
          = ((q ^ 2) ^ (-((-k) * (2 * (-k) - 1))) * (q ^ 2) ^ (-(k * (2 * k - 1))) *
                ((q ^ 2) ^ (2 * k) * (q ^ (2 * k))⁻¹)) *
              (z ^ (2 * k) * z ^ (-2 * k)) * qTheta (q ^ 2) (-z) * thetaH q z z := by ring
        _ = (q ^ 2) ^ (-4 * k ^ 2 + k) * qTheta (q ^ 2) (-z) * thetaH q z z := by
              rw [hqz, ← zpow_add₀ hp0, ← zpow_add₀ hp0, hexp1, h_z1, mul_one]
    have ht2 : ((q ^ 2) ^ (-(k * (2 * k - 1))) * z ^ (-2 * k) * qTheta (q ^ 2) (-z)) *
          ((q ^ 2) ^ (-((-k) * (2 * (-k) - 1))) * (q ^ (2 * k) * z ^ (2 * k)) * thetaH q z z) =
        (q ^ 2) ^ (-4 * k ^ 2 + k) * qTheta (q ^ 2) (-z) * thetaH q z z := by
      calc ((q ^ 2) ^ (-(k * (2 * k - 1))) * z ^ (-2 * k) * qTheta (q ^ 2) (-z)) *
              ((q ^ 2) ^ (-((-k) * (2 * (-k) - 1))) * (q ^ (2 * k) * z ^ (2 * k)) * thetaH q z z)
          = ((q ^ 2) ^ (-(k * (2 * k - 1))) * (q ^ 2) ^ (-((-k) * (2 * (-k) - 1))) * (q ^ 2) ^ k) *
              (z ^ (-2 * k) * z ^ (2 * k)) * qTheta (q ^ 2) (-z) * thetaH q z z := by
              rw [hq2k]; ring
        _ = (q ^ 2) ^ (-4 * k ^ 2 + k) * qTheta (q ^ 2) (-z) * thetaH q z z := by
              rw [← zpow_add₀ hp0, ← zpow_add₀ hp0, hexp2, h_z2, mul_one]
    have ht3 : r * qTheta (q ^ 2) (-z) * ((q ^ 2) ^ (-4 * k ^ 2) * thetaH q z z) =
        -((q ^ 2) ^ (-4 * k ^ 2 + k) * qTheta (q ^ 2) (-z) * thetaH q z z) := by
      dsimp only [r]
      calc -((q ^ 2) ^ k) * qTheta (q ^ 2) (-z) * ((q ^ 2) ^ (-4 * k ^ 2) * thetaH q z z)
          = -(((q ^ 2) ^ k * (q ^ 2) ^ (-4 * k ^ 2)) *
              qTheta (q ^ 2) (-z) * thetaH q z z) := by ring
        _ = -((q ^ 2) ^ (-4 * k ^ 2 + k) * qTheta (q ^ 2) (-z) * thetaH q z z) := by
              rw [← zpow_add₀ hp0, hexp3]
    rw [ht1, ht2, ht3]
    ring
  have hr_th : qTheta (q ^ 2) r =
      (-1 : 𝕜) ^ k * (q ^ 2) ^ (-(k * (k - 1) / 2)) * (-1 : 𝕜) ^ (-k) * qTheta (q ^ 2) (-1) := by
    have hr1 : r = (q ^ 2) ^ k * (-1) := by dsimp only [r]; ring
    rw [hr1]
    exact qTheta_zpow_mul hp hp0 (by norm_num : (-1 : 𝕜) ≠ 0) k
  have hr3_th : qTheta (q ^ 2) (r ^ 3) =
      (-1 : 𝕜) ^ (3 * k) * (q ^ 2) ^ (-(3 * k * (3 * k - 1) / 2)) * (-1 : 𝕜) ^ (-3 * k) *
        qTheta (q ^ 2) (-1) := by
    rw [hr3]
    simpa only [neg_mul] using qTheta_zpow_mul hp hp0 (by norm_num : (-1 : 𝕜) ≠ 0) (3 * k)
  have hH_zz : qTheta (q ^ 2) z * (qTheta (q ^ 2) (-z) * thetaH q z z) =
      2 * qTheta (q ^ 2) (z ^ 2) := by
    rw [thetaH_eq hq hz hz]
    simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
    have hsq := qTheta_sq_self_eq_qPochhammerInf hp
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
    have hq2_self : qTheta (q ^ 4) (q ^ 2 * z / z) = qPochhammerInf (q ^ 2) (q ^ 4) ^ 2 := by
      have harg : q ^ 2 * z / z = q ^ 2 := by field_simp [hz]
      rw [harg, hsq]
    have heuler2 :
        2 * (qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 4) ^ 2) = 2 := by
      calc 2 * (qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 4) ^ 2)
          = (2 * qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2) *
              qPochhammerInf (q ^ 2) (q ^ 4) ^ 2 := by ring
        _ = qTheta (q ^ 2) (-1) * qTheta (q ^ 4) (q ^ 2) := by
              rw [← qTheta_neg_one_eq_qPochhammerInf hp, ← hsq]
        _ = 2 := by
              simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using
                qTheta_neg_one_mul_qTheta_sq_self hp
    have hsplit_z2 : qTheta (q ^ 2) (z ^ 2) =
        qTheta (q ^ 4) (z ^ 2) * qTheta (q ^ 4) (q ^ 2 * z * z) := by
      have h := qTheta_eq_qTheta_sq_mul hp (z ^ 2)
      rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * z ^ 2 = q ^ 2 * z * z by ring] at h
    have hsq_z2 : qTheta (q ^ 4) (z ^ 2) = qTheta (q ^ 2) z * qTheta (q ^ 2) (-z) := by
      simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using qTheta_sq_sq_eq_mul_neg hp z
    rw [hq2_self, hsplit_z2, hsq_z2]
    calc qTheta (q ^ 2) z * (qTheta (q ^ 2) (-z) *
            (2 * qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
              (qTheta (q ^ 4) (q ^ 2 * z * z) * qPochhammerInf (q ^ 2) (q ^ 4) ^ 2)))
        = 2 * (qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 4) ^ 2) *
            (qTheta (q ^ 2) z * qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (q ^ 2 * z * z)) := by ring
      _ = 2 * (qTheta (q ^ 2) z * qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (q ^ 2 * z * z)) := by
            rw [heuler2]
  have hsgn_k : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), add_neg_cancel, zpow_zero]
  have hsgn_3k : (-1 : 𝕜) ^ (3 * k) * (-1 : 𝕜) ^ (-3 * k) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), show 3 * k + -3 * k = 0 by ring, zpow_zero]
  have hexp_final : -(k * (k - 1) / 2) + (-4 * k ^ 2 + k) = -(3 * k * (3 * k - 1) / 2) := by
    obtain ⟨a, ha⟩ := (Int.even_mul_pred_self k).two_dvd
    obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (3 * k)).two_dvd
    have hd_a : k * (k - 1) / 2 = a := by omega
    have hd_b : 3 * k * (3 * k - 1) / 2 = b := by omega
    have hrel : 2 * (-a + (-4 * k ^ 2 + k)) = 2 * (-b) := by linear_combination ha - hb
    omega
  rw [hr_th, hr3_th, hC]
  calc (-1 : 𝕜) ^ k * (q ^ 2) ^ (-(k * (k - 1) / 2)) * (-1 : 𝕜) ^ (-k) * qTheta (q ^ 2) (-1) *
          qTheta (q ^ 2) z * ((q ^ 2) ^ (-4 * k ^ 2 + k) * qTheta (q ^ 2) (-z) * thetaH q z z)
      = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (-k)) *
          ((q ^ 2) ^ (-(k * (k - 1) / 2)) * (q ^ 2) ^ (-4 * k ^ 2 + k)) *
          qTheta (q ^ 2) (-1) * (qTheta (q ^ 2) z * (qTheta (q ^ 2) (-z) * thetaH q z z)) := by ring
    _ = (q ^ 2) ^ (-(3 * k * (3 * k - 1) / 2)) * qTheta (q ^ 2) (-1) *
          (2 * qTheta (q ^ 2) (z ^ 2)) := by
          rw [hsgn_k, one_mul, ← zpow_add₀ hp0, hexp_final, hH_zz]
    _ = 2 * (((-1 : 𝕜) ^ (3 * k) * (-1 : 𝕜) ^ (-3 * k)) * (q ^ 2) ^ (-(3 * k * (3 * k - 1) / 2)) *
          qTheta (q ^ 2) (-1) * qTheta (q ^ 2) (z ^ 2)) := by
          rw [hsgn_3k, one_mul]; ring
    _ = 2 * ((-1 : 𝕜) ^ (3 * k) * (q ^ 2) ^ (-(3 * k * (3 * k - 1) / 2)) * (-1 : 𝕜) ^ (-3 * k) *
          qTheta (q ^ 2) (-1) * qTheta (q ^ 2) (z ^ 2)) := by ring

/-- Cleared-denominator form of Lemma 2.2:
$\theta(r, z; q^2) C(r, z) = 2 \theta(r^3, z^2; q^2)$ for all $r, z \ne 0$. -/
theorem fund_lem_two_mul {q r z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0) :
    qTheta (q ^ 2) r * qTheta (q ^ 2) z * thetaC q r z =
      2 * qThetaProd (q ^ 2) [r ^ 3, z ^ 2] := by
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  by_cases hr_neg : qTheta (q ^ 2) (-r) = 0
  · obtain ⟨k, hk⟩ := (qTheta_eq_zero_iff (norm_pow_lt_one hq two_ne_zero)
      (neg_ne_zero.mpr hr)).mp hr_neg
    have hr_eq : r = -((q ^ 2) ^ k) := neg_eq_iff_eq_neg.mp hk
    rw [hr_eq]
    exact fund_lem_two_mul_of_neg_zpow hq hq0 hz k
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hsq_r : qTheta (q ^ 4) (r ^ 2) = qTheta (q ^ 2) r * qTheta (q ^ 2) (-r) := by
      simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using qTheta_sq_sq_eq_mul_neg hq2 r
    have hsq_z : qTheta (q ^ 2) (z ^ 2) =
        qTheta (q ^ 2) z * qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (z ^ 2 * q ^ 2) := by
      have h1 := qTheta_eq_qTheta_sq_mul hq2 (z ^ 2)
      have h2 := qTheta_sq_sq_eq_mul_neg hq2 z
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * z ^ 2 = z ^ 2 * q ^ 2 by ring] at h1
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
      rw [h1, h2]
    have hS_mul : qTheta (q ^ 4) (r ^ 2) * thetaS q r z =
        qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (z ^ 2 * q ^ 2) *
          (qTheta (q ^ 4) (r ^ 2 * q ^ 2) * qTheta (q ^ 4) (r ^ 4) +
            r * qTheta (q ^ 4) (r ^ 2) * qTheta (q ^ 4) (r ^ 4 * q ^ 2)) := by
      rw [thetaS_def]
      calc qTheta (q ^ 4) (r ^ 2) *
              (r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) *
                  (qTheta (q ^ 4) (z ^ 2 * r ^ 2 * q ^ 2) * qTheta (q ^ 4) (r ^ 2 * q ^ 2)) +
                qTheta (q ^ 2) (-(z * r ^ 2)) *
                  (qTheta (q ^ 4) (z ^ 2 * q ^ 2 / r ^ 2) * qTheta (q ^ 4) (r ^ 2 * q ^ 2)) +
                r * qTheta (q ^ 2) (-z) *
                  (qTheta (q ^ 4) (z ^ 2 * q ^ 2) * qTheta (q ^ 4) (r ^ 4 * q ^ 2)))
          = qTheta (q ^ 4) (r ^ 2 * q ^ 2) *
              (qTheta (q ^ 4) (r ^ 2) *
                (r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) * qTheta (q ^ 4) (z ^ 2 * r ^ 2 * q ^ 2) +
                  qTheta (q ^ 2) (-(z * r ^ 2)) * qTheta (q ^ 4) (z ^ 2 * q ^ 2 / r ^ 2))) +
            r * qTheta (q ^ 4) (r ^ 2) * qTheta (q ^ 4) (r ^ 4 * q ^ 2) *
              qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (z ^ 2 * q ^ 2) := by ring
        _ = _ := by
              rw [weierstrass_sub_for_thetaC_mul hq hq0 hr hz]
              ring
    refine mul_left_cancel₀ hr_neg ?_
    calc qTheta (q ^ 2) (-r) * (qTheta (q ^ 2) r * qTheta (q ^ 2) z * thetaC q r z)
        = 2 * qTheta (q ^ 2) z * (qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
            (qTheta (q ^ 4) (r ^ 2) * thetaS q r z)) := by
            rw [thetaC_eq_mul_thetaS hq hq0 hr hz, hsq_r]
            ring
      _ = 2 * (qTheta (q ^ 2) z * qTheta (q ^ 2) (-z) * qTheta (q ^ 4) (z ^ 2 * q ^ 2)) *
            (qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
              (qTheta (q ^ 4) (r ^ 2 * q ^ 2) * qTheta (q ^ 4) (r ^ 4) +
                r * qTheta (q ^ 4) (r ^ 2) * qTheta (q ^ 4) (r ^ 4 * q ^ 2))) := by
            rw [hS_mul]
            ring
      _ = qTheta (q ^ 2) (-r) * (2 * (qTheta (q ^ 2) (r ^ 3) * qTheta (q ^ 2) (z ^ 2))) := by
            rw [← hsq_z, ← cubic_parity_identity_mul hq hr]
            ring

/-- Quotient form of Lemma 2.2:
$C(r, z) = 2 \frac{\theta(r^3, z^2; q^2)}{\theta(r, z; q^2)}$. -/
theorem fund_lem_two {q r z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0)
    (hr_th : qTheta (q ^ 2) r ≠ 0) (hz_th : qTheta (q ^ 2) z ≠ 0) :
    thetaC q r z =
      2 * (qThetaProd (q ^ 2) [r ^ 3, z ^ 2] / qThetaProd (q ^ 2) [r, z]) := by
  have hrz : qTheta (q ^ 2) r * qTheta (q ^ 2) z ≠ 0 := mul_ne_zero hr_th hz_th
  have hmul := fund_lem_two_mul hq hq0 hr hz
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one] at hmul ⊢
  refine mul_left_cancel₀ hrz ?_
  calc qTheta (q ^ 2) r * qTheta (q ^ 2) z * thetaC q r z
      = 2 * (qTheta (q ^ 2) (r ^ 3) * qTheta (q ^ 2) (z ^ 2)) := hmul
    _ = qTheta (q ^ 2) r * qTheta (q ^ 2) z *
          (2 * (qTheta (q ^ 2) (r ^ 3) * qTheta (q ^ 2) (z ^ 2) /
            (qTheta (q ^ 2) r * qTheta (q ^ 2) z))) := by
          field_simp [hrz]

/-- Cleared-denominator form of Sun Kim's first general theta function identity
(`\label{Main-THM-1}`, equation `\label{Kim-iden-1}`): for $a, b, c, d, q \ne 0$ with
$\lVert q \rVert < 1$, $x_3^2 = c d$, and $2 \ne 0$ in $\mathbb{k}$,
$\theta(a, b, d/c, a b c^2 d^2; q^2)\bigl(\mathscr{D}(c^2, d^2, x_3^2) -
\mathscr{S}(c^2, d^2, x_3^2)\mathscr{D}(q c^2, q d^2, q x_3^2)\bigr) =
2 c^2 \theta(a^2, b^2, d^3/c^3, a^2 b^2 c^4 d^4 / q^2; q^2)$. -/
theorem kim_identity_one_mul {a b c d q x₃ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx₃ : x₃ ^ 2 = c * d) (h2 : (2 : 𝕜) ≠ 0) :
    qThetaProd (q ^ 2) [a, b, d / c, a * b * c ^ 2 * d ^ 2] *
        (thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
          sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
            thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2]) =
      2 * c ^ 2 *
        qThetaProd (q ^ 2)
          [a ^ 2, b ^ 2, d ^ 3 / c ^ 3, a ^ 2 * b ^ 2 * c ^ 4 * d ^ 4 / q ^ 2] := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hr : d / c ≠ 0 := div_ne_zero hd hc
  have hz : a * b * c ^ 2 * d ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hc)) (pow_ne_zero 2 hd)
  have hshift : qTheta (q ^ 2) ((a * b * c ^ 2 * d ^ 2) ^ 2) =
      -(q ^ 2 / (a * b * c ^ 2 * d ^ 2) ^ 2) *
        qTheta (q ^ 2) (a ^ 2 * b ^ 2 * c ^ 4 * d ^ 4 / q ^ 2) := by
    have hs := qTheta_mul_left hq2 hq20
      (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))
        (mul_ne_zero (pow_ne_zero 4 hc) (pow_ne_zero 4 hd))) hq20)
    have harg1 : q ^ 2 * (a ^ 2 * b ^ 2 * (c ^ 4 * d ^ 4) / q ^ 2) =
        (a * b * c ^ 2 * d ^ 2) ^ 2 := by field_simp [hq0]
    have hinv : -(a ^ 2 * b ^ 2 * (c ^ 4 * d ^ 4) / q ^ 2)⁻¹ =
        -(q ^ 2 / (a * b * c ^ 2 * d ^ 2) ^ 2) := by field_simp [ha, hb, hc, hd, hq0]
    rw [harg1, hinv] at hs
    simpa only [mul_assoc] using hs
  have h1 := fund_lem_one_mul hq hq0 ha hb hc hd hx₃ h2
  have h2_lem := fund_lem_two_mul hq hq0 hr hz
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one] at h1 h2_lem ⊢
  calc qTheta (q ^ 2) a * (qTheta (q ^ 2) b *
          (qTheta (q ^ 2) (d / c) * qTheta (q ^ 2) (a * b * c ^ 2 * d ^ 2))) *
          (thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
            sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
              thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2])
      = qTheta (q ^ 2) (d / c) * qTheta (q ^ 2) (a * b * c ^ 2 * d ^ 2) *
          (qTheta (q ^ 2) a * qTheta (q ^ 2) b *
            (thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
              sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
                thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2])) := by ring
    _ = -(c ^ 2 * (a * b * c ^ 2 * d ^ 2) ^ 2 / q ^ 2) *
          (qTheta (q ^ 2) (a ^ 2) * qTheta (q ^ 2) (b ^ 2)) *
          (qTheta (q ^ 2) (d / c) * qTheta (q ^ 2) (a * b * c ^ 2 * d ^ 2) *
            thetaC q (d / c) (a * b * c ^ 2 * d ^ 2)) := by
          rw [h1]; ring
    _ = 2 * c ^ 2 * (qTheta (q ^ 2) (a ^ 2) * (qTheta (q ^ 2) (b ^ 2) *
          (qTheta (q ^ 2) (d ^ 3 / c ^ 3) *
            qTheta (q ^ 2) (a ^ 2 * b ^ 2 * c ^ 4 * d ^ 4 / q ^ 2)))) := by
          rw [h2_lem, hshift, show (d / c) ^ 3 = d ^ 3 / c ^ 3 by ring]
          field_simp [hq0, ha, hb, hc, hd]

/-- Sun Kim's first general theta function identity (`\label{Main-THM-1}`, equation
`\label{Kim-iden-1}`) over a complete normed field $\mathbb{k}$:
$\mathscr{D}(x_1^2, x_2^2, x_3^2) - \mathscr{S}(x_1^2, x_2^2, x_3^2)
\mathscr{D}(q x_1^2, q x_2^2, q x_3^2) =
2 c^2 \frac{\theta(a^2, b^2, d^3/c^3, a^2 b^2 c^4 d^4 / q^2; q^2)}
{\theta(a, b, d/c, a b c^2 d^2; q^2)}$. -/
theorem kim_identity_one {a b c d q x₃ : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx₃ : x₃ ^ 2 = c * d) (h2 : (2 : 𝕜) ≠ 0)
    (hdenom : qThetaProd (q ^ 2) [a, b, d / c, a * b * c ^ 2 * d ^ 2] ≠ 0) :
    thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
        sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
          thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2] =
      2 * c ^ 2 *
        (qThetaProd (q ^ 2) [a ^ 2, b ^ 2, d ^ 3 / c ^ 3, a ^ 2 * b ^ 2 * c ^ 4 * d ^ 4 / q ^ 2] /
          qThetaProd (q ^ 2) [a, b, d / c, a * b * c ^ 2 * d ^ 2]) := by
  have hmul := kim_identity_one_mul hq hq0 ha hb hc hd hx₃ h2
  refine mul_left_cancel₀ hdenom ?_
  calc qThetaProd (q ^ 2) [a, b, d / c, a * b * c ^ 2 * d ^ 2] *
          (thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
            sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
              thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2])
      = 2 * c ^ 2 *
          qThetaProd (q ^ 2)
            [a ^ 2, b ^ 2, d ^ 3 / c ^ 3, a ^ 2 * b ^ 2 * c ^ 4 * d ^ 4 / q ^ 2] := hmul
    _ = qThetaProd (q ^ 2) [a, b, d / c, a * b * c ^ 2 * d ^ 2] *
          (2 * c ^ 2 *
            (qThetaProd (q ^ 2)
                [a ^ 2, b ^ 2, d ^ 3 / c ^ 3, a ^ 2 * b ^ 2 * c ^ 4 * d ^ 4 / q ^ 2] /
              qThetaProd (q ^ 2) [a, b, d / c, a * b * c ^ 2 * d ^ 2])) := by
          rw [mul_left_comm, mul_div_cancel₀ _ hdenom]

/-- Specialization of Theorem 1.1 (`\label{Main-THM-1}`, equation `\label{Kim-iden-1}`) to
$\mathbb{C}$ with $x_1 = c$, $x_2 = d$, and $x_3 = \sqrt{cd}$. -/
theorem kim_identity_one_complex {a b c d q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hdenom : qThetaProd (q ^ 2) [a, b, d / c, a * b * c ^ 2 * d ^ 2] ≠ 0) :
    let x₃ := Complex.sqrt (c * d)
    thetaDProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] -
        sProd a b q [c ^ 2, d ^ 2, x₃ ^ 2] *
          thetaDProd a b q [q * c ^ 2, q * d ^ 2, q * x₃ ^ 2] =
      2 * c ^ 2 *
        (qThetaProd (q ^ 2) [a ^ 2, b ^ 2, d ^ 3 / c ^ 3, a ^ 2 * b ^ 2 * c ^ 4 * d ^ 4 / q ^ 2] /
          qThetaProd (q ^ 2) [a, b, d / c, a * b * c ^ 2 * d ^ 2]) :=
  kim_identity_one hq hq0 ha hb hc hd (by simp [Complex.sqrt]) (by norm_num) hdenom

end LemmaTwoAndMainTheorem

end Papers.arxiv_2609_09751
