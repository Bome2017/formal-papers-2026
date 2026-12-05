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

public import PaperLib.NumberTheory.QSeries.ThetaIdentities
public import Mathlib.Analysis.Complex.Basic

/-!
# Definitions and Auxiliary Theta Identities (`arXiv:2609.09751`, Sections 1 and 2.1)

This module defines the paper-specific theta-product combinations $S(x)$, $A(x)$,
$\mathscr{D}(u_1, \dots, u_k)$, $\mathscr{S}(u_1, \dots, u_k)$, $\hat{A}(x)$, $\check{A}(x)$,
$D(x)$, $M(x)$, $N(x)$, $H(X, Y)$, and $C(r, z)$ from Dazhao Tang's *An elementary approach to
Sun Kim's general theta function identities* (`arXiv:2609.09751`, `Gene_theta_iden_v2.tex`), and
establishes the foundational auxiliary identities of Subsection 2.1 over an
arbitrary complete normed field $\mathbb{k}$ with $\lVert q \rVert < 1$.

## Main declarations

* `Papers.arxiv_2609_09751.sTerm`, `Papers.arxiv_2609_09751.thetaA`,
  `Papers.arxiv_2609_09751.thetaDProd`, `Papers.arxiv_2609_09751.sProd`: core notation
  $S(x) = a b x^2 / q$, $A(x) = \theta(-x, -ax, -bx, -abx; q^2)$, $\mathscr{D}$, and
  $\mathscr{S}$.
* `Papers.arxiv_2609_09751.thetaAHat`, `Papers.arxiv_2609_09751.thetaACheck`: modified theta
  products $\hat{A}(x)$ and $\check{A}(x)$ for the fourth identity.
* `Papers.arxiv_2609_09751.thetaD`, `Papers.arxiv_2609_09751.thetaM`,
  `Papers.arxiv_2609_09751.thetaN`, `Papers.arxiv_2609_09751.thetaH`,
  `Papers.arxiv_2609_09751.thetaC`: auxiliary combinations $D(x)$, $M(x)$, $N(x)$, $H(X, Y)$,
  and $C(r, z)$.
* `Papers.arxiv_2609_09751.thetaD_eq`, `Papers.arxiv_2609_09751.sTerm_mul_thetaD_mul_q`,
  `Papers.arxiv_2609_09751.thetaA_mul_sub_neg`, `Papers.arxiv_2609_09751.thetaA_mul_neg_sub`,
  `Papers.arxiv_2609_09751.sTerm_mul_thetaA_mul_sub_neg`,
  `Papers.arxiv_2609_09751.sTerm_mul_thetaA_mul_neg_sub`,
  `Papers.arxiv_2609_09751.thetaM_eq`, `Papers.arxiv_2609_09751.thetaN_eq`: explicit product
  formulas for $D(x)$, $M(x)$, and $N(x)$.

## Source correspondence

* `Gene_theta_iden_v2.tex` (`arXiv:2609.09751`):
  - Section 1 (`\label{Sect:EP-1}` intro definitions): `sTerm`, `thetaA`, `thetaDProd`, `sProd`,
    `thetaAHat`, `thetaACheck`.
  - Subsection 2.1: `thetaH`, `thetaC`,
    `thetaD`, `thetaM`, `thetaN`,
    `thetaD_eq`, `sTerm_mul_thetaD_mul_q`,
    `thetaA_mul_sub_neg`, `thetaA_mul_neg_sub`,
    `sTerm_mul_thetaA_mul_sub_neg`,
    `sTerm_mul_thetaA_mul_neg_sub`, `thetaM_eq`,
    `thetaN_eq`, and `thetaA_eq_half_sum`–`sTerm_mul_thetaA_neg_mul_q_eq`
    (`\label{Rel-iden-3}`–`\label{Rel-iden-6}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09751

open TauCeti

/-! ### Core definitions from Sections 1 and 2.1 -/

section Defs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The quadratic scaling factor $S(x) = \frac{a b x^2}{q}$. -/
noncomputable def sTerm (a b q x : 𝕜) : 𝕜 :=
  a * b * x ^ 2 / q

/-- Definition equation for `sTerm`. -/
theorem sTerm_def (a b q x : 𝕜) : sTerm a b q x = a * b * x ^ 2 / q :=
  rfl

@[simp, grind =]
theorem sTerm_neg (a b q x : 𝕜) : sTerm a b q (-x) = sTerm a b q x := by
  simp [sTerm_def]

/-- The four-factor theta product $A(x) = \theta(-x, -ax, -bx, -abx; q^2)$. -/
noncomputable def thetaA (a b q x : 𝕜) : 𝕜 :=
  qThetaProd (q ^ 2) [-x, -(a * x), -(b * x), -(a * b * x)]

/-- Definition equation for `thetaA`. -/
theorem thetaA_def (a b q x : 𝕜) :
    thetaA a b q x =
      qTheta (q ^ 2) (-x) * qTheta (q ^ 2) (-(a * x)) *
        qTheta (q ^ 2) (-(b * x)) * qTheta (q ^ 2) (-(a * b * x)) := by
  simp [thetaA, mul_assoc]

/-- The tuple antisymmetric product $\mathscr{D}(u_1, \dots, u_k) =
$\prod_{j=1}^k A(u_j) - \prod_{j=1}^k A(-u_j)$. -/
noncomputable def thetaDProd (a b q : 𝕜) (us : List 𝕜) : 𝕜 :=
  (us.map (thetaA a b q)).prod - (us.map (fun u ↦ thetaA a b q (-u))).prod

/-- Definition equation for `thetaDProd`. -/
theorem thetaDProd_def (a b q : 𝕜) (us : List 𝕜) :
    thetaDProd a b q us =
      (us.map (thetaA a b q)).prod - (us.map (fun u ↦ thetaA a b q (-u))).prod :=
  rfl

@[simp, grind =]
theorem thetaDProd_nil (a b q : 𝕜) : thetaDProd a b q [] = 0 := by
  simp [thetaDProd_def]

/-- Expansion of `thetaDProd` on a two-element tuple $[u_1, u_2]$. -/
theorem thetaDProd_two (a b q u₁ u₂ : 𝕜) :
    thetaDProd a b q [u₁, u₂] =
      thetaA a b q u₁ * thetaA a b q u₂ - thetaA a b q (-u₁) * thetaA a b q (-u₂) := by
  simp [thetaDProd_def]

/-- Expansion of `thetaDProd` on a three-element tuple $[u_1, u_2, u_3]$. -/
theorem thetaDProd_three (a b q u₁ u₂ u₃ : 𝕜) :
    thetaDProd a b q [u₁, u₂, u₃] =
      thetaA a b q u₁ * thetaA a b q u₂ * thetaA a b q u₃ -
        thetaA a b q (-u₁) * thetaA a b q (-u₂) * thetaA a b q (-u₃) := by
  simp [thetaDProd_def, mul_assoc]

/-- The tuple scaling product $\mathscr{S}(u_1, \dots, u_k) = \prod_{j=1}^k S(u_j)$. -/
noncomputable def sProd (a b q : 𝕜) (us : List 𝕜) : 𝕜 :=
  (us.map (sTerm a b q)).prod

/-- Definition equation for `sProd`. -/
theorem sProd_def (a b q : 𝕜) (us : List 𝕜) :
    sProd a b q us = (us.map (sTerm a b q)).prod :=
  rfl

@[simp, grind =]
theorem sProd_nil (a b q : 𝕜) : sProd a b q [] = 1 := by
  simp [sProd_def]

@[simp, grind =]
theorem sProd_cons (a b q u : 𝕜) (us : List 𝕜) :
    sProd a b q (u :: us) = sTerm a b q u * sProd a b q us := by
  simp [sProd_def]

@[simp, grind =]
theorem sProd_append (a b q : 𝕜) (us vs : List 𝕜) :
    sProd a b q (us ++ vs) = sProd a b q us * sProd a b q vs := by
  simp [sProd_def]

/-- The modified theta product $\hat{A}(x) = \theta(-x, -ax, -bx, -abx^3; q^2)$. -/
noncomputable def thetaAHat (a b q x : 𝕜) : 𝕜 :=
  qThetaProd (q ^ 2) [-x, -(a * x), -(b * x), -(a * b * x ^ 3)]

/-- Definition equation for `thetaAHat`. -/
theorem thetaAHat_def (a b q x : 𝕜) :
    thetaAHat a b q x =
      qTheta (q ^ 2) (-x) * qTheta (q ^ 2) (-(a * x)) *
        qTheta (q ^ 2) (-(b * x)) * qTheta (q ^ 2) (-(a * b * x ^ 3)) := by
  simp [thetaAHat, mul_assoc]

/-- The shifted modified theta product
$\check{A}(x) = \theta(-x, -ax, -bx, -abx^3/q^2; q^2)$. -/
noncomputable def thetaACheck (a b q x : 𝕜) : 𝕜 :=
  qThetaProd (q ^ 2) [-x, -(a * x), -(b * x), -(a * b * x ^ 3 / q ^ 2)]

/-- Definition equation for `thetaACheck`. -/
theorem thetaACheck_def (a b q x : 𝕜) :
    thetaACheck a b q x =
      qTheta (q ^ 2) (-x) * qTheta (q ^ 2) (-(a * x)) *
        qTheta (q ^ 2) (-(b * x)) * qTheta (q ^ 2) (-(a * b * x ^ 3 / q ^ 2)) := by
  simp [thetaACheck, mul_assoc]

/-- The auxiliary difference $D(x) = A(x) - A(-x)$. -/
noncomputable def thetaD (a b q x : 𝕜) : 𝕜 :=
  thetaA a b q x - thetaA a b q (-x)

/-- Definition equation for `thetaD`. -/
theorem thetaD_def (a b q x : 𝕜) :
    thetaD a b q x = thetaA a b q x - thetaA a b q (-x) :=
  rfl

@[simp, grind =]
theorem thetaDProd_singleton (a b q x : 𝕜) :
    thetaDProd a b q [x] = thetaD a b q x := by
  simp [thetaDProd_def, thetaD_def]

/-- The auxiliary combination $M(x) = A(x) + S(x) A(-qx)$. -/
noncomputable def thetaM (a b q x : 𝕜) : 𝕜 :=
  thetaA a b q x + sTerm a b q x * thetaA a b q (-q * x)

/-- Definition equation for `thetaM`. -/
theorem thetaM_def (a b q x : 𝕜) :
    thetaM a b q x = thetaA a b q x + sTerm a b q x * thetaA a b q (-q * x) :=
  rfl

/-- The auxiliary combination $N(x) = S(x) A(-qx) - A(-x)$. -/
noncomputable def thetaN (a b q x : 𝕜) : 𝕜 :=
  sTerm a b q x * thetaA a b q (-q * x) - thetaA a b q (-x)

/-- Definition equation for `thetaN`. -/
theorem thetaN_def (a b q x : 𝕜) :
    thetaN a b q x = sTerm a b q x * thetaA a b q (-q * x) - thetaA a b q (-x) :=
  rfl

/-- The symmetric two-variable theta combination
$H(X, Y) = \theta(qX; q^2)\theta(-qY; q^2) + \theta(-qX; q^2)\theta(qY; q^2)$. -/
noncomputable def thetaH (q X Y : 𝕜) : 𝕜 :=
  qTheta (q ^ 2) (q * X) * qTheta (q ^ 2) (-(q * Y)) +
    qTheta (q ^ 2) (-(q * X)) * qTheta (q ^ 2) (q * Y)

/-- Definition equation for `thetaH`. -/
theorem thetaH_def (q X Y : 𝕜) :
    thetaH q X Y =
      qTheta (q ^ 2) (q * X) * qTheta (q ^ 2) (-(q * Y)) +
        qTheta (q ^ 2) (-(q * X)) * qTheta (q ^ 2) (q * Y) :=
  rfl

/-- The cyclic three-term combination $C(r, z)$ in Subsection 2.1. -/
noncomputable def thetaC (q r z : 𝕜) : 𝕜 :=
  r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) * thetaH q (z * r ^ 2) z +
    qTheta (q ^ 2) (-(z * r ^ 2)) * thetaH q z (z / r ^ 2) +
    r * qTheta (q ^ 2) (-z) * thetaH q (z / r ^ 2) (z * r ^ 2)

/-- Definition equation for `thetaC`. -/
theorem thetaC_def (q r z : 𝕜) :
    thetaC q r z =
      r ^ 2 * qTheta (q ^ 2) (-(z / r ^ 2)) * thetaH q (z * r ^ 2) z +
        qTheta (q ^ 2) (-(z * r ^ 2)) * thetaH q z (z / r ^ 2) +
        r * qTheta (q ^ 2) (-z) * thetaH q (z / r ^ 2) (z * r ^ 2) :=
  rfl

/-- Twice-scaled reconstruction of $A(x)$ from $M(x), D(x), N(x)$. -/
theorem two_mul_thetaA_eq (a b q x : 𝕜) :
    2 * thetaA a b q x = thetaM a b q x + thetaD a b q x - thetaN a b q x := by
  rw [thetaM_def, thetaD_def, thetaN_def]
  ring

/-- Reconstruction of $A(x)$ from $M(x), D(x), N(x)$. -/
theorem thetaA_eq_half_sum {a b q x : 𝕜} (h2 : (2 : 𝕜) ≠ 0) :
    thetaA a b q x = (thetaM a b q x + thetaD a b q x - thetaN a b q x) / 2 := by
  rw [← two_mul_thetaA_eq, mul_div_cancel_left₀ _ h2]

/-- Twice-scaled reconstruction of $A(-x)$ from $M(x), D(x), N(x)$. -/
theorem two_mul_thetaA_neg_eq (a b q x : 𝕜) :
    2 * thetaA a b q (-x) = thetaM a b q x - thetaD a b q x - thetaN a b q x := by
  rw [thetaM_def, thetaD_def, thetaN_def]
  ring

/-- Reconstruction of $A(-x)$ from $M(x), D(x), N(x)$. -/
theorem thetaA_neg_eq_half_sum {a b q x : 𝕜} (h2 : (2 : 𝕜) ≠ 0) :
    thetaA a b q (-x) = (thetaM a b q x - thetaD a b q x - thetaN a b q x) / 2 := by
  rw [← two_mul_thetaA_neg_eq, mul_div_cancel_left₀ _ h2]

/-- Twice-scaled reconstruction of $S(x) A(-qx)$ from $M(x), D(x), N(x)$. -/
theorem two_mul_sTerm_mul_thetaA_neg_mul_q_eq (a b q x : 𝕜) :
    2 * (sTerm a b q x * thetaA a b q (-q * x)) =
      thetaM a b q x - thetaD a b q x + thetaN a b q x := by
  rw [thetaM_def, thetaD_def, thetaN_def]
  ring

/-- Reconstruction of $S(x) A(-qx)$ from $M(x), D(x), N(x)$. -/
theorem sTerm_mul_thetaA_neg_mul_q_eq {a b q x : 𝕜} (h2 : (2 : 𝕜) ≠ 0) :
    sTerm a b q x * thetaA a b q (-q * x) =
      (thetaM a b q x - thetaD a b q x + thetaN a b q x) / 2 := by
  rw [← two_mul_sTerm_mul_thetaA_neg_mul_q_eq, mul_div_cancel_left₀ _ h2]

end Defs

/-! ### Auxiliary identities of Subsection 2.1 -/

section AuxIdentities

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_sq_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

/-- Explicit product evaluation of $D(x)$:
$D(x) = 2x(-q^2; q^2)_\infty^2 \theta(-a, -b, -abx^2; q^2)$. -/
theorem thetaD_eq {a b q x : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    thetaD a b q x =
      2 * x * qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
        qThetaProd (q ^ 2) [-a, -b, -(a * b * x ^ 2)] := by
  have hq2 := norm_sq_lt_one hq
  rw [thetaD_def, thetaA_def, thetaA_def, neg_neg, mul_neg, neg_neg, mul_neg, neg_neg,
    mul_neg, neg_neg, qTheta_warnaar hq2 ha hb hx, qTheta_neg_one_eq_qPochhammerInf hq2]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  ring

/-- Shift relation $S(x)(A(qx) - A(-qx)) = D(x)$. -/
theorem sTerm_mul_thetaD_mul_q {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    sTerm a b q x * (thetaA a b q (q * x) - thetaA a b q (-q * x)) = thetaD a b q x := by
  have hq2 := norm_sq_lt_one hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have habx2 : -(a * b * x ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hx))
  have hshift := qTheta_mul_left hq2 hq20 habx2
  have harg : q ^ 2 * -(a * b * x ^ 2) = -(a * b * (q * x) ^ 2) := by ring
  rw [harg] at hshift
  have hDqx := thetaD_eq hq ha hb (mul_ne_zero hq0 hx)
  rw [thetaD_def] at hDqx
  have hneg : -(q * x) = -q * x := by ring
  rw [hneg] at hDqx
  rw [hDqx, thetaD_eq hq ha hb hx, sTerm_def]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  rw [hshift]
  field_simp [hq0, ha, hb, hx]

/-- Base-$q$ bilinear identity:
$A(x)A(qx) - A(-x)A(-qx) = 2x(-q; q)_\infty^2 \theta(-a, -b, -abx^2; q)$. -/
theorem thetaA_mul_sub_neg {a b q x : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    thetaA a b q x * thetaA a b q (q * x) - thetaA a b q (-x) * thetaA a b q (-q * x) =
      2 * x * qPochhammerInf (-q) q ^ 2 * qThetaProd q [-a, -b, -(a * b * x ^ 2)] := by
  have hpos : thetaA a b q x * thetaA a b q (q * x) =
      qTheta q (-x) * qTheta q (-(a * x)) * qTheta q (-(b * x)) * qTheta q (-(a * b * x)) := by
    rw [thetaA_def, thetaA_def, qTheta_eq_qTheta_sq_mul hq (-x),
      qTheta_eq_qTheta_sq_mul hq (-(a * x)), qTheta_eq_qTheta_sq_mul hq (-(b * x)),
      qTheta_eq_qTheta_sq_mul hq (-(a * b * x))]
    simp only [mul_neg, mul_left_comm]
    ring
  have hneg : thetaA a b q (-x) * thetaA a b q (-q * x) =
      qTheta q x * qTheta q (a * x) * qTheta q (b * x) * qTheta q (a * b * x) := by
    rw [thetaA_def, thetaA_def, qTheta_eq_qTheta_sq_mul hq x,
      qTheta_eq_qTheta_sq_mul hq (a * x), qTheta_eq_qTheta_sq_mul hq (b * x),
      qTheta_eq_qTheta_sq_mul hq (a * b * x)]
    simp only [neg_neg, mul_neg, neg_mul, mul_left_comm]
    ring
  rw [hpos, hneg, qTheta_warnaar hq ha hb hx, qTheta_neg_one_eq_qPochhammerInf hq]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  ring

/-- Base-$(-q)$ bilinear identity:
$A(x)A(-qx) - A(-x)A(qx) = 2x(q; -q)_\infty^2 \theta(-a, -b, -abx^2; -q)$. -/
theorem thetaA_mul_neg_sub {a b q x : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    thetaA a b q x * thetaA a b q (-q * x) - thetaA a b q (-x) * thetaA a b q (q * x) =
      2 * x * qPochhammerInf q (-q) ^ 2 * qThetaProd (-q) [-a, -b, -(a * b * x ^ 2)] := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hpos : thetaA a b q x * thetaA a b q (-q * x) =
      qTheta (-q) (-x) * qTheta (-q) (-(a * x)) *
        qTheta (-q) (-(b * x)) * qTheta (-q) (-(a * b * x)) := by
    have h1 := qTheta_eq_qTheta_sq_mul hnq (-x)
    have h2 := qTheta_eq_qTheta_sq_mul hnq (-(a * x))
    have h3 := qTheta_eq_qTheta_sq_mul hnq (-(b * x))
    have h4 := qTheta_eq_qTheta_sq_mul hnq (-(a * b * x))
    rw [neg_sq] at h1 h2 h3 h4
    rw [thetaA_def, thetaA_def, h1, h2, h3, h4]
    simp only [neg_mul, mul_neg, neg_neg, mul_left_comm]
    ring
  have hneg : thetaA a b q (-x) * thetaA a b q (q * x) =
      qTheta (-q) x * qTheta (-q) (a * x) * qTheta (-q) (b * x) * qTheta (-q) (a * b * x) := by
    have h1 := qTheta_eq_qTheta_sq_mul hnq x
    have h2 := qTheta_eq_qTheta_sq_mul hnq (a * x)
    have h3 := qTheta_eq_qTheta_sq_mul hnq (b * x)
    have h4 := qTheta_eq_qTheta_sq_mul hnq (a * b * x)
    rw [neg_sq] at h1 h2 h3 h4
    rw [thetaA_def, thetaA_def, h1, h2, h3, h4]
    simp only [neg_mul, mul_neg, neg_neg, mul_left_comm]
    ring
  have hneg1 := qTheta_neg_one_eq_qPochhammerInf hnq
  rw [neg_neg] at hneg1
  rw [hpos, hneg, qTheta_warnaar hnq ha hb hx, hneg1]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one]
  ring

/-- Factorization $S(x)(A(x)A(qx) - A(-x)A(-qx)) = D(x)M(x)$. -/
theorem sTerm_mul_thetaA_mul_sub_neg {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    sTerm a b q x * (thetaA a b q x * thetaA a b q (q * x) -
        thetaA a b q (-x) * thetaA a b q (-q * x)) =
      thetaD a b q x * thetaM a b q x := by
  calc sTerm a b q x * (thetaA a b q x * thetaA a b q (q * x) -
          thetaA a b q (-x) * thetaA a b q (-q * x))
      = sTerm a b q x * (thetaA a b q (q * x) - thetaA a b q (-q * x)) * thetaA a b q x +
          (thetaA a b q x - thetaA a b q (-x)) *
            (sTerm a b q x * thetaA a b q (-q * x)) := by ring
    _ = thetaD a b q x * thetaA a b q x +
          thetaD a b q x * (sTerm a b q x * thetaA a b q (-q * x)) := by
          rw [sTerm_mul_thetaD_mul_q hq hq0 ha hb hx, thetaD_def]
    _ = thetaD a b q x * thetaM a b q x := by
          rw [thetaM_def]
          ring

/-- Factorization $S(x)(A(x)A(-qx) - A(-x)A(qx)) = D(x)N(x)$. -/
theorem sTerm_mul_thetaA_mul_neg_sub {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    sTerm a b q x * (thetaA a b q x * thetaA a b q (-q * x) -
        thetaA a b q (-x) * thetaA a b q (q * x)) =
      thetaD a b q x * thetaN a b q x := by
  calc sTerm a b q x * (thetaA a b q x * thetaA a b q (-q * x) -
          thetaA a b q (-x) * thetaA a b q (q * x))
      = -(sTerm a b q x * (thetaA a b q (q * x) - thetaA a b q (-q * x))) * thetaA a b q (-x) +
          (thetaA a b q x - thetaA a b q (-x)) *
            (sTerm a b q x * thetaA a b q (-q * x)) := by ring
    _ = -thetaD a b q x * thetaA a b q (-x) +
          thetaD a b q x * (sTerm a b q x * thetaA a b q (-q * x)) := by
          rw [sTerm_mul_thetaD_mul_q hq hq0 ha hb hx, thetaD_def]
    _ = thetaD a b q x * thetaN a b q x := by
          rw [thetaN_def]
          ring

/-- Product evaluation of $N(x)$:
$N(x) = (q; q^2)_\infty^2 S(x) \theta(aq, bq, abqx^2; q^2)$, valid for all $a, b, q, x \ne 0$. -/
theorem thetaN_eq {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) :
    thetaN a b q x =
      qPochhammerInf q (q ^ 2) ^ 2 * sTerm a b q x *
        qThetaProd (q ^ 2) [a * q, b * q, a * b * q * x ^ 2] := by
  have hq2 := norm_sq_lt_one hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hs : a * b * x ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hx)
  have hu : q / x ≠ 0 := div_ne_zero hq0 hx
  have hv : 1 / (a * x) ≠ 0 := one_div_ne_zero (mul_ne_zero ha hx)
  have hw := qTheta_weierstrass_scaled hq2 hs hq0 one_ne_zero hu hv
  have h1 : qTheta (q ^ 2) (a * b * x ^ 2 * q * (q / x)) =
      -(a * b * x)⁻¹ * qTheta (q ^ 2) (a * b * x) := by
    have hshift := qTheta_mul_left hq2 hq20 (mul_ne_zero (mul_ne_zero ha hb) hx)
    have harg : a * b * x ^ 2 * q * (q / x) = q ^ 2 * (a * b * x) := by field_simp [hx]
    rw [harg, hshift]
  have h2 : qTheta (q ^ 2) (q / x / 1) = qTheta (q ^ 2) (q * x) := by
    have hrefl := qTheta_div_self hq2 hq20 (mul_ne_zero hq0 hx)
    have harg : q ^ 2 / (q * x) = q / x := by field_simp [hq0, hx]
    rw [harg] at hrefl
    rw [div_one]
    exact hrefl
  have h3 : qTheta (q ^ 2) (1 / (1 / (a * x))) = qTheta (q ^ 2) (a * x) := by
    rw [one_div_one_div]
  rw [h1, h2, h3,
    show a * b * x ^ 2 * q * 1 = a * b * q * x ^ 2 by ring,
    div_one,
    show a * b * x ^ 2 * (q / x) * (1 / (a * x)) = b * q by field_simp [ha, hx],
    show q / x / (1 / (a * x)) = a * q by field_simp [ha, hx],
    show a * b * x ^ 2 * q * (1 / (a * x)) = b * q * x by field_simp [ha, hx],
    show q / (1 / (a * x)) = a * q * x by field_simp [ha, hx],
    show a * b * x ^ 2 * (q / x) * 1 = a * b * q * x by field_simp [hx],
    show q / (q / x) = x by field_simp [hx, hq0],
    show a * b * x ^ 2 * 1 * (1 / (a * x)) = b * x by field_simp [ha, hx]] at hw
  have hprod_eq : qTheta (q ^ 2) q = qPochhammerInf q (q ^ 2) ^ 2 :=
    qTheta_sq_self_eq_qPochhammerInf hq
  rw [thetaN_def, thetaA_def, thetaA_def, sTerm_def]
  simp only [qThetaProd_cons, qThetaProd_nil, mul_one, neg_neg, mul_neg,
    show -(-q * x) = q * x by ring,
    show -(a * (-q * x)) = a * q * x by ring,
    show -(b * (-q * x)) = b * q * x by ring,
    show -(a * b * (-q * x)) = a * b * q * x by ring]
  have hw' := congrArg (fun t ↦ -(a * b * x ^ 2 / q * t)) hw
  have hrhs : -(a * b * x ^ 2 / q *
        (q / x / 1 *
          (-(a * b * x)⁻¹ * qTheta (q ^ 2) (a * b * x) * qTheta (q ^ 2) x *
            qTheta (q ^ 2) (b * x) * qTheta (q ^ 2) (a * x)))) =
      qTheta (q ^ 2) x * qTheta (q ^ 2) (a * x) *
        qTheta (q ^ 2) (b * x) * qTheta (q ^ 2) (a * b * x) := by
    field_simp [ha, hb, hx, hq0]
  rw [← hprod_eq]
  linear_combination hw' + hrhs

/-- Product evaluation of $M(x)$:
$M(x) = (-q; q^2)_\infty^2 S(x) \theta(-aq, -bq, -abqx^2; q^2)$, valid for all $a, b, q, x \ne 0$.
-/
theorem thetaM_eq {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) :
    thetaM a b q x =
      qPochhammerInf (-q) (q ^ 2) ^ 2 * sTerm a b q x *
        qThetaProd (q ^ 2) [-(a * q), -(b * q), -(a * b * q * x ^ 2)] := by
  have hN := thetaN_eq (a := a) (b := b) (q := -q) (x := -x)
    (by simpa only [norm_neg] using hq) (neg_ne_zero.mpr hq0) ha hb (neg_ne_zero.mpr hx)
  have hA1 : thetaA a b (-q) (-(-x)) = thetaA a b q x := by
    simp only [thetaA_def, neg_sq, neg_neg]
  have hA2 : thetaA a b (-q) (-(-q) * -x) = thetaA a b q (-q * x) := by
    simp only [thetaA_def, neg_sq,
      show -(-(-q) * -x) = -(-q * x) by ring,
      show -(a * (-(-q) * -x)) = -(a * (-q * x)) by ring,
      show -(b * (-(-q) * -x)) = -(b * (-q * x)) by ring,
      show -(a * b * (-(-q) * -x)) = -(a * b * (-q * x)) by ring]
  have hs : sTerm a b (-q) (-x) = -sTerm a b q x := by
    simp only [sTerm_def, neg_sq, div_neg]
  rw [thetaN_def, hA1, hA2, hs, neg_sq,
    show a * -q = -(a * q) by ring, show b * -q = -(b * q) by ring,
    show a * b * -q * (-x) ^ 2 = -(a * b * q * x ^ 2) by ring] at hN
  rw [thetaM_def]
  linear_combination -hN

/-- Twice-scaled reconstruction of $S(x) A(qx)$ from $M(x), D(x), N(x)$. -/
theorem two_mul_sTerm_mul_thetaA_mul_q_eq {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    2 * (sTerm a b q x * thetaA a b q (q * x)) =
      thetaM a b q x + thetaD a b q x + thetaN a b q x := by
  have h1 := sTerm_mul_thetaD_mul_q hq hq0 ha hb hx
  rw [thetaD_def] at h1
  rw [thetaM_def, thetaD_def, thetaN_def]
  linear_combination 2 * h1

/-- Reconstruction of $S(x) A(qx)$ from $M(x), D(x), N(x)$. -/
theorem sTerm_mul_thetaA_mul_q_eq {a b q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ≠ 0) (h2 : (2 : 𝕜) ≠ 0) :
    sTerm a b q x * thetaA a b q (q * x) =
      (thetaM a b q x + thetaD a b q x + thetaN a b q x) / 2 := by
  rw [← two_mul_sTerm_mul_thetaA_mul_q_eq hq hq0 ha hb hx, mul_div_cancel_left₀ _ h2]

end AuxIdentities

end Papers.arxiv_2609_09751
