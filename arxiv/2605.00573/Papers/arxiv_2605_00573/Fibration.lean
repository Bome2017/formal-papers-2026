module

/- Source paper attribution (adapted work):
   Adapted from: René Peschmann, "Exponent-one blockers and a Mordell-Weil construction of Euler
   bricks", arXiv:2605.00573 (v1), https://arxiv.org/abs/2605.00573.
   Copyright (c) 2026 René Peschmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2605_00573.Setup
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT

import Mathlib.Tactic.NormNum.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SelmerGroup
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# Elliptic Fibration Over the $(m, n)$-Plane and Benchmark Fibre $E_{88,7}$

Formalization of Section 3 of René Peschmann, *Exponent-one blockers and
a Mordell-Weil construction of Euler bricks* (`arXiv:2605.00573v1`, `paper2.tex` lines 417–594):
1. **Quartic and Cassels fibration**: $H_{m,n}$ (`EulerBrick.IsQuarticPoint`), $\gamma = V_2$
   (`EulerBrick.fibrationGamma`), $B = 4U_2^2 - 2V_2^2$ (`EulerBrick.fibrationB`), and Cassels
   model `EulerBrick.fibrationCurve` (`EulerBrick.isElliptic_fibrationCurve`).
2. **Birational correspondence**: `EulerBrick.phiX`, `EulerBrick.phiY`, `EulerBrick.phiPoint`,
   `EulerBrick.tauMap`, `EulerBrick.tauPoleSet`,
   `EulerBrick.exists_quartic_lift_iff_tauMap_pos_isSquare`, and
   `EulerBrick.isMasterHit_of_quartic_lift_iff`.
3. **Universal $\mathbb{Z}/2 \oplus \mathbb{Z}/4$ torsion**:
   `EulerBrick.card_twoTorsion_fibrationCurve`, `EulerBrick.fourTorsionPoint`,
   `EulerBrick.fibrationTorsionEmbedding`, and `EulerBrick.eight_dvd_card_torsion_fibrationCurve`.
4. **Benchmark fibre $E_{88,7}$**: minimal model `EulerBrick.benchmarkCurve`, variable change
   `EulerBrick.benchmarkVarChange`, exact torsion `EulerBrick.benchmarkTorsionEquiv`
   ($\simeq \mathbb{Z}/2 \oplus \mathbb{Z}/4$), and 2-descent bound
   `EulerBrick.three_le_finrank_fibrationCurve_88_7` ($\mathrm{rank}\, E_{88,7}(\mathbb{Q}) \ge 3$).

## Main declarations

- `EulerBrick.fibrationGamma`, `EulerBrick.fibrationB`, `EulerBrick.IsQuarticPoint`,
  `EulerBrick.isQuarticPoint_of_sq_eq_masterCondM`, `EulerBrick.fibrationCurve`,
  `EulerBrick.isElliptic_fibrationCurve`, `EulerBrick.phiX`, `EulerBrick.phiY`, `EulerBrick.tauMap`,
  `EulerBrick.phiPoint`, `EulerBrick.tauPoleSet`,
  `EulerBrick.exists_quartic_lift_iff_tauMap_pos_isSquare`,
  `EulerBrick.quartic_lift_unique_up_to_sign`, `EulerBrick.isMasterHit_of_quartic_lift_iff`.
- `EulerBrick.card_twoTorsion_fibrationCurve`, `EulerBrick.fourTorsionPoint`,
  `EulerBrick.fibrationTorsionEmbedding`, `EulerBrick.eight_dvd_card_torsion_fibrationCurve`,
  `EulerBrick.benchmarkCurve`, `EulerBrick.benchmarkVarChange`,
  `EulerBrick.benchmarkPointAddEquiv`, `EulerBrick.card_torsion_fibrationCurve_88_7`,
  `EulerBrick.benchmarkTorsionEquiv`, `EulerBrick.three_le_finrank_fibrationCurve_88_7`.

## Source correspondence

- `paper2.tex`: `\eqref{eq:quartic}`, `\eqref{eq:wei}` (lines 421–447) →
  `EulerBrick.IsQuarticPoint`, `EulerBrick.fibrationCurve`, `EulerBrick.isElliptic_fibrationCurve`;
  `\eqref{eq:fwd}`, `\eqref{eq:inv}`, `\label{lem:correspondence}` (lines 456–538) →
  `EulerBrick.phiPoint`, `EulerBrick.tauMap`, `EulerBrick.tauPoleSet`,
  `EulerBrick.exists_quartic_lift_iff_tauMap_pos_isSquare`,
  `EulerBrick.isMasterHit_of_quartic_lift_iff`; `\label{ssec:high-rank}` (lines 573, 585–594) →
  `EulerBrick.benchmarkCurve`, `EulerBrick.benchmarkPointAddEquiv`,
  `EulerBrick.benchmarkTorsionEquiv`, `EulerBrick.three_le_finrank_fibrationCurve_88_7`.

## Formalization Notes

- Proof note (`arXiv:2605.00573v1`, Section 3.1, lines 498–500): the printed auxiliary expression
  for $Y(t, s)$ with $s' = s$ does not satisfy $E_{m,n}$
  (`EulerBrick.not_equation_paperPrintedPhiY`); only $X(t, s)$ and $\tau(X)$ are used downstream,
  and Lemma 3.1 holds with $Y(t, s) = (X(t, s)^2 - 4\gamma^4) t / (2\gamma)$ (`EulerBrick.phiY`).
-/

public section

open Polynomial WeierstrassCurve

namespace EulerBrick

/-! ### 1. Quartic $H_{m,n}$ and Cassels Weierstrass Curve $E_{m,n}$ -/

/-- The fibration parameter $\gamma = V_2 = 2mn \in \mathbb{Q}$. -/
@[expose] def fibrationGamma (m n : ℕ) : ℚ := (euclidV m n : ℚ)

theorem fibrationGamma_def (m n : ℕ) : fibrationGamma m n = (euclidV m n : ℚ) := rfl

/-- Positivity of `fibrationGamma m n` for any Euclid pair $(m, n)$. -/
theorem fibrationGamma_pos {m n : ℕ} (hm : IsEuclidPair m n) : 0 < fibrationGamma m n := by
  rw [fibrationGamma_def]
  exact_mod_cast euclidV_pos hm.pos_left hm.pos_right

/-- Nonvanishing of `fibrationGamma m n` for any Euclid pair $(m, n)$. -/
theorem fibrationGamma_ne_zero {m n : ℕ} (hm : IsEuclidPair m n) : fibrationGamma m n ≠ 0 :=
  (fibrationGamma_pos hm).ne'

/-- The fibration quadratic coefficient $B = 4U_2^2 - 2\gamma^2 \in \mathbb{Q}$. -/
@[expose] def fibrationB (m n : ℕ) : ℚ :=
  4 * (euclidU m n : ℚ) ^ 2 - 2 * fibrationGamma m n ^ 2

theorem fibrationB_def (m n : ℕ) :
    fibrationB m n = 4 * (euclidU m n : ℚ) ^ 2 - 2 * fibrationGamma m n ^ 2 := rfl

/-- Rational points $(t, s) \in \mathbb{Q}^2$ on the quartic $H_{m,n} :
s^2 = \gamma^2 t^4 + B t^2 + \gamma^2$. -/
@[expose] def IsQuarticPoint (m n : ℕ) (t s : ℚ) : Prop :=
  s ^ 2 = fibrationGamma m n ^ 2 * t ^ 4 + fibrationB m n * t ^ 2 + fibrationGamma m n ^ 2

theorem isQuarticPoint_def (m n : ℕ) (t s : ℚ) :
    IsQuarticPoint m n t s =
      (s ^ 2 = fibrationGamma m n ^ 2 * t ^ 4 + fibrationB m n * t ^ 2 +
        fibrationGamma m n ^ 2) := rfl

@[simp, grind =]
theorem isQuarticPoint_iff {m n : ℕ} {t s : ℚ} :
    IsQuarticPoint m n t s ↔
      s ^ 2 = fibrationGamma m n ^ 2 * t ^ 4 + fibrationB m n * t ^ 2 +
        fibrationGamma m n ^ 2 := Iff.rfl

/-- Base rational point $(0, \gamma)$ on $H_{m,n}$. -/
theorem isQuarticPoint_base (m n : ℕ) : IsQuarticPoint m n 0 (fibrationGamma m n) := by
  rw [isQuarticPoint_iff]; ring

@[grind =]
theorem isQuarticPoint_neg_left {m n : ℕ} {t s : ℚ} :
    IsQuarticPoint m n (-t) s ↔ IsQuarticPoint m n t s := by
  simp only [isQuarticPoint_iff, Even.neg_pow (by decide : Even 4),
    Even.neg_pow (by decide : Even 2)]

@[grind =]
theorem isQuarticPoint_neg_right {m n : ℕ} {t s : ℚ} :
    IsQuarticPoint m n t (-s) ↔ IsQuarticPoint m n t s := by
  simp only [isQuarticPoint_iff, neg_sq]

/-- Any integer solution $q^2 = M(a, b, m, n)$ with $0 < b \le a$ gives a rational point
$(a/b, q/b^2)$ on the quartic $H_{m,n}$. -/
theorem isQuarticPoint_of_sq_eq_masterCondM {a b m n q : ℕ} (hb : 0 < b) (hba : b ≤ a)
    (hq : q ^ 2 = masterCondM a b m n) :
    IsQuarticPoint m n ((a : ℚ) / b) ((q : ℚ) / b ^ 2) := by
  rw [isQuarticPoint_iff, fibrationB_def, fibrationGamma_def]
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hu : (euclidU a b : ℚ) = (a : ℚ) ^ 2 - (b : ℚ) ^ 2 := by
    exact_mod_cast euclidU_coe_of_le hba
  have hv : (euclidV a b : ℚ) = 2 * (a : ℚ) * (b : ℚ) := by
    exact_mod_cast euclidV_coe a b
  have hqQ : (q : ℚ) ^ 2 = ((euclidV a b : ℚ) * (euclidU m n : ℚ)) ^ 2 +
      ((euclidU a b : ℚ) * (euclidV m n : ℚ)) ^ 2 := by
    exact_mod_cast hq.trans (masterCondM_def a b m n)
  field_simp
  rw [hqQ, hu, hv]
  ring

/-- Every Master-Hit $(a, b, m, n)$ lifts to a rational point on $H_{m,n}$ with $t = a/b$. -/
theorem IsMasterHit.exists_isQuarticPoint {a b m n : ℕ} (h : IsMasterHit a b m n) :
    ∃ s : ℚ, IsQuarticPoint m n ((a : ℚ) / b) s := by
  obtain ⟨q, hq⟩ := h.isSquare_masterCondM
  exact ⟨(q : ℚ) / b ^ 2,
    isQuarticPoint_of_sq_eq_masterCondM h.euclid_left.pos_right h.euclid_left.lt.le
      (by linear_combination -hq)⟩

/-- Cassels Weierstrass model $E_{m,n} : Y^2 = X^3 + B X^2 - 4\gamma^4 X - 4 B \gamma^4$
over $\mathbb{Q}$. -/
@[expose] def fibrationCurve (m n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, fibrationB m n, 0, -4 * fibrationGamma m n ^ 4,
    -4 * fibrationB m n * fibrationGamma m n ^ 4⟩

theorem fibrationCurve_def (m n : ℕ) :
    fibrationCurve m n = ⟨0, fibrationB m n, 0, -4 * fibrationGamma m n ^ 4,
      -4 * fibrationB m n * fibrationGamma m n ^ 4⟩ := rfl

/-- Every `fibrationCurve m n` is in characteristic $\ne 2$ normal form $a_1 = a_3 = 0$. -/
instance instIsCharNeTwoNF_fibrationCurve (m n : ℕ) :
    (fibrationCurve m n).toAffine.IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

/-- Evaluation of the cubic right-hand side of $E_{m,n}$ in factored form. -/
theorem fibrationCurve_eval_f (m n : ℕ) (x : ℚ) :
    (fibrationCurve m n).toAffine.f.eval x =
      (x + fibrationB m n) * (x - 2 * fibrationGamma m n ^ 2) *
        (x + 2 * fibrationGamma m n ^ 2) := by
  rw [Affine.eval_f, fibrationCurve_def]
  ring

/-- Factorization of the cubic polynomial of $E_{m,n}$ in $\mathbb{Q}[X]$:
$f(X) = (X + B)(X - 2\gamma^2)(X + 2\gamma^2)$. -/
theorem fibrationCurve_f_eq (m n : ℕ) :
    (fibrationCurve m n).toAffine.f =
      (X + C (fibrationB m n)) * (X - C (2 * fibrationGamma m n ^ 2)) *
        (X + C (2 * fibrationGamma m n ^ 2)) :=
  Polynomial.funext fun x ↦ by
    rw [fibrationCurve_eval_f]
    simp

private lemma euclidU_ne_gamma {m n : ℕ} (hm : IsEuclidPair m n) :
    (euclidU m n : ℚ) ≠ fibrationGamma m n := by
  intro heq
  rw [fibrationGamma_def] at heq
  have hnat : euclidU m n = euclidV m n := Nat.cast_injective heq
  have hodd := Nat.odd_iff.mp (odd_euclidU hm)
  have heven := Nat.even_iff.mp (even_euclidV m n)
  omega

/-- For any Euclid pair $(m, n)$, the three 2-torsion $X$-coordinates $-B$, $2\gamma^2$, and
$-2\gamma^2$ of $E_{m,n}$ are pairwise distinct. -/
theorem fibrationCurve_roots_pairwise_ne {m n : ℕ} (hm : IsEuclidPair m n) :
    -fibrationB m n ≠ 2 * fibrationGamma m n ^ 2 ∧
      -fibrationB m n ≠ -2 * fibrationGamma m n ^ 2 ∧
      2 * fibrationGamma m n ^ 2 ≠ -2 * fibrationGamma m n ^ 2 := by
  have hg := fibrationGamma_ne_zero hm
  have hu : (euclidU m n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (euclidU_pos hm.lt).ne'
  have hug : (euclidU m n : ℚ) ^ 2 - fibrationGamma m n ^ 2 ≠ 0 := by
    have h1 : (euclidU m n : ℚ) - fibrationGamma m n ≠ 0 := sub_ne_zero.mpr (euclidU_ne_gamma hm)
    have h2 : (euclidU m n : ℚ) + fibrationGamma m n ≠ 0 := by
      have hu0 : (0 : ℚ) < euclidU m n := Nat.cast_pos.mpr (euclidU_pos hm.lt)
      have hg0 := fibrationGamma_pos hm
      linarith
    have hmul := mul_ne_zero h2 h1
    rwa [← sq_sub_sq] at hmul
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hu; rw [fibrationB_def] at h
    exact sq_eq_zero_iff.mp (by linarith)
  · intro h; apply hug; rw [fibrationB_def] at h; linear_combination -h / 4
  · intro h; apply hg; exact sq_eq_zero_iff.mp (by linarith)

/-- Exact formula for the Weierstrass discriminant of $E_{m,n}$:
$\Delta(E_{m,n}) = 65536 U_2^4 \gamma^4 (U_2^2 - \gamma^2)^2$. -/
theorem fibrationCurve_Δ (m n : ℕ) :
    (fibrationCurve m n).Δ =
      65536 * (euclidU m n : ℚ) ^ 4 * fibrationGamma m n ^ 4 *
        ((euclidU m n : ℚ) ^ 2 - fibrationGamma m n ^ 2) ^ 2 := by
  rw [Δ_of_isCharNeTwoNF, fibrationCurve_def, fibrationB_def]
  ring

/-- For every Euclid pair $(m, n)$, $E_{m,n}$ is an elliptic curve over $\mathbb{Q}$. -/
theorem isElliptic_fibrationCurve {m n : ℕ} (hm : IsEuclidPair m n) :
    (fibrationCurve m n).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, fibrationCurve_Δ]
  have hu : (euclidU m n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (euclidU_pos hm.lt).ne'
  have hg := fibrationGamma_ne_zero hm
  have hug1 : (euclidU m n : ℚ) - fibrationGamma m n ≠ 0 := sub_ne_zero.mpr (euclidU_ne_gamma hm)
  have hug2 : (euclidU m n : ℚ) + fibrationGamma m n ≠ 0 := by
    have hu0 : (0 : ℚ) < euclidU m n := Nat.cast_pos.mpr (euclidU_pos hm.lt)
    have hg0 := fibrationGamma_pos hm
    linarith
  have hug : (euclidU m n : ℚ) ^ 2 - fibrationGamma m n ^ 2 ≠ 0 := by
    have hmul := mul_ne_zero hug2 hug1
    rwa [← sq_sub_sq] at hmul
  positivity

/-! ### 2. Birational Maps $\phi_{m,n}$, $\tau$, Pole Set $\mathcal{T}_\tau$, and Lemma 3.1 -/

/-- Forward $X$-coordinate map $\phi_X(t, s) = 2\gamma(s + \gamma) / t^2$. -/
@[expose] def phiX (m n : ℕ) (t s : ℚ) : ℚ :=
  2 * fibrationGamma m n * (s + fibrationGamma m n) / t ^ 2

theorem phiX_def (m n : ℕ) (t s : ℚ) :
    phiX m n t s = 2 * fibrationGamma m n * (s + fibrationGamma m n) / t ^ 2 := rfl

/-- Forward $Y$-coordinate map $\phi_Y(t, s) = (X(t, s)^2 - 4\gamma^4) t / (2\gamma)$. -/
@[expose] def phiY (m n : ℕ) (t s : ℚ) : ℚ :=
  (phiX m n t s ^ 2 - 4 * fibrationGamma m n ^ 4) * t / (2 * fibrationGamma m n)

theorem phiY_def (m n : ℕ) (t s : ℚ) :
    phiY m n t s =
      (phiX m n t s ^ 2 - 4 * fibrationGamma m n ^ 4) * t / (2 * fibrationGamma m n) := rfl

/-- Inverse $t^2$-map $\tau(X) = 4\gamma^2 (X + B) / (X^2 - 4\gamma^4)$. -/
@[expose] def tauMap (m n : ℕ) (x : ℚ) : ℚ :=
  4 * fibrationGamma m n ^ 2 * (x + fibrationB m n) / (x ^ 2 - 4 * fibrationGamma m n ^ 4)

theorem tauMap_def (m n : ℕ) (x : ℚ) :
    tauMap m n x =
      4 * fibrationGamma m n ^ 2 * (x + fibrationB m n) /
        (x ^ 2 - 4 * fibrationGamma m n ^ 4) := rfl

@[simp]
theorem phiX_neg_left (m n : ℕ) (t s : ℚ) : phiX m n (-t) s = phiX m n t s := by
  simp only [phiX_def, neg_sq]

@[simp]
theorem phiY_neg_left (m n : ℕ) (t s : ℚ) : phiY m n (-t) s = -phiY m n t s := by
  simp only [phiY_def, phiX_neg_left]; ring

/-- For any Euclid pair $(m, n)$ and any quartic point $(t, s) \in H_{m,n}(\mathbb{Q})$ with
$t \ne 0$, the image $X = \phi_X(t, s)$ avoids the poles $\pm 2\gamma^2$ of $\tau$. -/
theorem phiX_sq_sub_ne_zero {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    phiX m n t s ^ 2 - 4 * fibrationGamma m n ^ 4 ≠ 0 := by
  intro hzero
  set γ := fibrationGamma m n
  have hg := fibrationGamma_ne_zero hm
  have hsq : (s + γ) ^ 2 = (γ * t ^ 2) ^ 2 := by
    rw [phiX_def] at hzero
    have hmul : (2 * γ * (s + γ)) ^ 2 - 4 * γ ^ 4 * t ^ 4 = 0 := by
      have h0 : (2 * γ * (s + γ) / t ^ 2) ^ 2 - 4 * γ ^ 4 = 0 := hzero
      field_simp at h0
      linear_combination h0
    have h4g : 4 * γ ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ h4g (by linear_combination hmul)
  rw [isQuarticPoint_iff] at hqs
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hpos | hneg
  · have hs : s = γ * t ^ 2 - γ := by linear_combination hpos
    rw [hs] at hqs
    rcases mul_eq_zero.mp (by linear_combination -hqs : (fibrationB m n + 2 * γ ^ 2) * t ^ 2 = 0)
        with hB0 | ht0
    · rw [fibrationB_def] at hB0
      have hB0' : (euclidU m n : ℚ) ^ 2 = 0 := by
        dsimp only [γ] at hB0
        linarith
      exact Nat.cast_ne_zero.mpr (euclidU_pos hm.lt).ne' (sq_eq_zero_iff.mp hB0')
    · exact ht (sq_eq_zero_iff.mp ht0)
  · have hs : s = -γ * t ^ 2 - γ := by linear_combination hneg
    rw [hs] at hqs
    rcases mul_eq_zero.mp (by linear_combination -hqs : (fibrationB m n - 2 * γ ^ 2) * t ^ 2 = 0)
        with hB0 | ht0
    · rw [fibrationB_def] at hB0
      have hu2 : (euclidU m n : ℚ) ^ 2 = γ ^ 2 := by
        dsimp only [γ] at hB0
        linear_combination hB0 / 4
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hu2 with hu | hu
      · exact euclidU_ne_gamma hm hu
      · have hu0 : (0 : ℚ) < euclidU m n := Nat.cast_pos.mpr (euclidU_pos hm.lt)
        have hg0 := fibrationGamma_pos hm
        linarith
    · exact ht (sq_eq_zero_iff.mp ht0)

/-- The identity $\tau(\phi_X(t, s)) = t^2$ for every quartic point $(t, s) \in H_{m,n}(\mathbb{Q})$
with $t \ne 0$. -/
theorem tauMap_phiX {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    tauMap m n (phiX m n t s) = t ^ 2 := by
  have hden := phiX_sq_sub_ne_zero hm hqs ht
  have hg := fibrationGamma_ne_zero hm
  rw [tauMap_def, div_eq_iff hden]
  have hs : s = t ^ 2 * phiX m n t s / (2 * fibrationGamma m n) - fibrationGamma m n := by
    rw [phiX_def]; field_simp; ring
  rw [isQuarticPoint_iff, hs] at hqs
  have hclear : (t ^ 2 * phiX m n t s - 2 * fibrationGamma m n ^ 2) ^ 2 =
      4 * fibrationGamma m n ^ 2 *
        (fibrationGamma m n ^ 2 * t ^ 4 + fibrationB m n * t ^ 2 + fibrationGamma m n ^ 2) := by
    field_simp at hqs
    linear_combination hqs
  exact mul_left_cancel₀ (pow_ne_zero 2 ht) (by linear_combination -hclear)

/-- The image $(\phi_X(t, s), \phi_Y(t, s))$ satisfies the Weierstrass equation of $E_{m,n}$. -/
theorem equation_phiPoint {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    (fibrationCurve m n).toAffine.Equation (phiX m n t s) (phiY m n t s) := by
  have htau := tauMap_phiX hm hqs ht
  have hden := phiX_sq_sub_ne_zero hm hqs ht
  have hg := fibrationGamma_ne_zero hm
  rw [tauMap_def, div_eq_iff hden] at htau
  rw [Affine.equation_iff, fibrationCurve_def]
  simp only [zero_mul]
  rw [phiY_def]
  field_simp
  linear_combination (phiX m n t s ^ 2 - 4 * fibrationGamma m n ^ 4) * (-htau)

/-- Nonsingularity of $(\phi_X(t, s), \phi_Y(t, s))$ on $E_{m,n}$. -/
theorem nonsingular_phiPoint {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    (fibrationCurve m n).toAffine.Nonsingular (phiX m n t s) (phiY m n t s) := by
  have := isElliptic_fibrationCurve hm
  exact Affine.equation_iff_nonsingular.mp (equation_phiPoint hm hqs ht)

/-- Forward rational map
$\phi_{m,n} : H_{m,n}(\mathbb{Q}) \setminus \{t = 0\} \to E_{m,n}(\mathbb{Q})$
sending $(t, s)$ to $(\phi_X(t, s), \phi_Y(t, s))$. -/
@[expose] def phiPoint {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ} (hqs : IsQuarticPoint m n t s)
    (ht : t ≠ 0) : (fibrationCurve m n).toAffine.Point :=
  .some (phiX m n t s) (phiY m n t s) (nonsingular_phiPoint hm hqs ht)

theorem phiPoint_def {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ} (hqs : IsQuarticPoint m n t s)
    (ht : t ≠ 0) :
    phiPoint hm hqs ht = .some (phiX m n t s) (phiY m n t s) (nonsingular_phiPoint hm hqs ht) :=
  rfl

@[simp]
theorem phiPoint_ne_zero {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    phiPoint hm hqs ht ≠ 0 := by
  rw [phiPoint_def]; exact Affine.Point.some_ne_zero _

@[simp]
theorem xCoord_phiPoint {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    (phiPoint hm hqs ht).xCoord = phiX m n t s := by
  rw [phiPoint_def, Affine.Point.xCoord_some]

@[simp]
theorem yCoord_phiPoint {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    (phiPoint hm hqs ht).yCoord = phiY m n t s := by
  rw [phiPoint_def, Affine.Point.yCoord_some]

/-- Negating $t \mapsto -t$ on $H_{m,n}$ negates the image point on $E_{m,n}$. -/
theorem phiPoint_neg_left {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    phiPoint hm (isQuarticPoint_neg_left.mpr hqs) (neg_ne_zero.mpr ht) = -phiPoint hm hqs ht := by
  apply Affine.Point.eq_of_coords (phiPoint_ne_zero _ _ _)
    (neg_ne_zero.mpr (phiPoint_ne_zero _ _ _))
  · rw [xCoord_phiPoint, phiX_neg_left, phiPoint_def, Affine.Point.neg_some,
      Affine.Point.xCoord_some]
  · rw [yCoord_phiPoint, phiY_neg_left, phiPoint_def, Affine.Point.neg_some,
      Affine.Point.yCoord_some, Affine.negY_of_isCharNeTwoNF]

theorem nonsingular_twoTorsion_of_eval_zero {m n : ℕ} (hm : IsEuclidPair m n) {x : ℚ}
    (hx : (fibrationCurve m n).toAffine.f.eval x = 0) :
    (fibrationCurve m n).toAffine.Nonsingular x 0 := by
  have := isElliptic_fibrationCurve hm
  exact Affine.nonsingular_of_eval_f_eq_zero _ hx

/-- The 2-torsion point $(-B, 0) \in E_{m,n}(\mathbb{Q})[2]$. -/
@[expose] def twoTorsionPointNegB {m n : ℕ} (hm : IsEuclidPair m n) :
    (fibrationCurve m n).toAffine.Point :=
  .some (-fibrationB m n) 0
    (nonsingular_twoTorsion_of_eval_zero hm (by rw [fibrationCurve_eval_f]; ring))

/-- The 2-torsion pole point $(2\gamma^2, 0) \in E_{m,n}(\mathbb{Q})[2]$. -/
@[expose] def twoTorsionPointPos {m n : ℕ} (hm : IsEuclidPair m n) :
    (fibrationCurve m n).toAffine.Point :=
  .some (2 * fibrationGamma m n ^ 2) 0
    (nonsingular_twoTorsion_of_eval_zero hm (by rw [fibrationCurve_eval_f]; ring))

/-- The 2-torsion pole point $(-2\gamma^2, 0) \in E_{m,n}(\mathbb{Q})[2]$. -/
@[expose] def twoTorsionPointNeg {m n : ℕ} (hm : IsEuclidPair m n) :
    (fibrationCurve m n).toAffine.Point :=
  .some (-2 * fibrationGamma m n ^ 2) 0
    (nonsingular_twoTorsion_of_eval_zero hm (by rw [fibrationCurve_eval_f]; ring))

theorem twoTorsionPointNegB_def {m n : ℕ} (hm : IsEuclidPair m n) :
    twoTorsionPointNegB hm = .some (-fibrationB m n) 0
      (nonsingular_twoTorsion_of_eval_zero hm (by rw [fibrationCurve_eval_f]; ring)) := rfl

theorem twoTorsionPointPos_def {m n : ℕ} (hm : IsEuclidPair m n) :
    twoTorsionPointPos hm = .some (2 * fibrationGamma m n ^ 2) 0
      (nonsingular_twoTorsion_of_eval_zero hm (by rw [fibrationCurve_eval_f]; ring)) := rfl

theorem twoTorsionPointNeg_def {m n : ℕ} (hm : IsEuclidPair m n) :
    twoTorsionPointNeg hm = .some (-2 * fibrationGamma m n ^ 2) 0
      (nonsingular_twoTorsion_of_eval_zero hm (by rw [fibrationCurve_eval_f]; ring)) := rfl

@[simp] theorem twoTorsionPointNegB_ne_zero {m n : ℕ} (hm : IsEuclidPair m n) :
    twoTorsionPointNegB hm ≠ 0 := by rw [twoTorsionPointNegB_def]; exact Affine.Point.some_ne_zero _

@[simp] theorem twoTorsionPointPos_ne_zero {m n : ℕ} (hm : IsEuclidPair m n) :
    twoTorsionPointPos hm ≠ 0 := by rw [twoTorsionPointPos_def]; exact Affine.Point.some_ne_zero _

@[simp] theorem twoTorsionPointNeg_ne_zero {m n : ℕ} (hm : IsEuclidPair m n) :
    twoTorsionPointNeg hm ≠ 0 := by rw [twoTorsionPointNeg_def]; exact Affine.Point.some_ne_zero _

@[simp]
theorem two_nsmul_twoTorsionPointNegB {m n : ℕ} (hm : IsEuclidPair m n) :
    2 • twoTorsionPointNegB hm = 0 := by
  rw [twoTorsionPointNegB_def, two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by rw [Affine.negY_of_isCharNeTwoNF, neg_zero])

@[simp]
theorem two_nsmul_twoTorsionPointPos {m n : ℕ} (hm : IsEuclidPair m n) :
    2 • twoTorsionPointPos hm = 0 := by
  rw [twoTorsionPointPos_def, two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by rw [Affine.negY_of_isCharNeTwoNF, neg_zero])

@[simp]
theorem two_nsmul_twoTorsionPointNeg {m n : ℕ} (hm : IsEuclidPair m n) :
    2 • twoTorsionPointNeg hm = 0 := by
  rw [twoTorsionPointNeg_def, two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by rw [Affine.negY_of_isCharNeTwoNF, neg_zero])

/-- The two-element pole set $\mathcal{T}_\tau = \{(2\gamma^2, 0), (-2\gamma^2, 0)\}$ where
the denominator $X^2 - 4\gamma^4$ of $\tau$ vanishes. -/
@[expose] def tauPoleSet {m n : ℕ} (hm : IsEuclidPair m n) :
    Finset (fibrationCurve m n).toAffine.Point :=
  {twoTorsionPointPos hm, twoTorsionPointNeg hm}

theorem tauPoleSet_def {m n : ℕ} (hm : IsEuclidPair m n) :
    tauPoleSet hm = {twoTorsionPointPos hm, twoTorsionPointNeg hm} := rfl

@[simp, grind =]
theorem mem_tauPoleSet_iff {m n : ℕ} (hm : IsEuclidPair m n)
    {P : (fibrationCurve m n).toAffine.Point} :
    P ∈ tauPoleSet hm ↔ P = twoTorsionPointPos hm ∨ P = twoTorsionPointNeg hm := by
  rw [tauPoleSet_def, Finset.mem_insert, Finset.mem_singleton]

/-- The pole set $\mathcal{T}_\tau$ has cardinality $2$. -/
theorem tauPoleSet_card {m n : ℕ} (hm : IsEuclidPair m n) : (tauPoleSet hm).card = 2 := by
  rw [tauPoleSet_def]
  refine Finset.card_pair fun h ↦ (fibrationCurve_roots_pairwise_ne hm).2.2 ?_
  have hx := congrArg Affine.Point.xCoord h
  rwa [twoTorsionPointPos_def, twoTorsionPointNeg_def, Affine.Point.xCoord_some,
    Affine.Point.xCoord_some] at hx

/-- Every point in $\mathcal{T}_\tau$ is 2-torsion ($\mathcal{T}_\tau \subset E_{m,n}[2]$). -/
theorem two_nsmul_eq_zero_of_mem_tauPoleSet {m n : ℕ} (hm : IsEuclidPair m n)
    {P : (fibrationCurve m n).toAffine.Point} (hP : P ∈ tauPoleSet hm) :
    2 • P = 0 := by
  rw [mem_tauPoleSet_iff] at hP
  rcases hP with rfl | rfl
  · exact two_nsmul_twoTorsionPointPos hm
  · exact two_nsmul_twoTorsionPointNeg hm

/-- Every image point $\phi_{m,n}(t, s)$ avoids $\mathcal{T}_\tau$. -/
theorem phiPoint_notMem_tauPoleSet {m n : ℕ} (hm : IsEuclidPair m n) {t s : ℚ}
    (hqs : IsQuarticPoint m n t s) (ht : t ≠ 0) :
    phiPoint hm hqs ht ∉ tauPoleSet hm := by
  rw [mem_tauPoleSet_iff]
  rintro (h | h) <;> have hx := congrArg Affine.Point.xCoord h
  · rw [xCoord_phiPoint, twoTorsionPointPos_def, Affine.Point.xCoord_some] at hx
    exact phiX_sq_sub_ne_zero hm hqs ht (by rw [hx]; ring)
  · rw [xCoord_phiPoint, twoTorsionPointNeg_def, Affine.Point.xCoord_some] at hx
    exact phiX_sq_sub_ne_zero hm hqs ht (by rw [hx]; ring)

/-- An affine point on $E_{m,n}$ lies in $\mathcal{T}_\tau$ if and only if its $X$-coordinate
satisfies $X^2 = 4\gamma^4$. -/
theorem mem_tauPoleSet_iff_xCoord_sq_eq {m n : ℕ} (hm : IsEuclidPair m n)
    {P : (fibrationCurve m n).toAffine.Point} (hP : P ≠ 0) :
    P ∈ tauPoleSet hm ↔ P.xCoord ^ 2 = 4 * fibrationGamma m n ^ 4 := by
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP
  rw [mem_tauPoleSet_iff, Affine.Point.xCoord_some]
  constructor
  · rintro (h | h) <;> injection h with hx _ <;> rw [hx] <;> ring
  · intro hsq
    have hy0 : y = 0 := by
      have heq := (Affine.equation_iff_eval_f_eq_sq _ x y).mp hns.1
      rw [fibrationCurve_eval_f] at heq
      have hsub : (x - 2 * fibrationGamma m n ^ 2) * (x + 2 * fibrationGamma m n ^ 2) = 0 := by
        linear_combination hsq
      have hf0 : (x + fibrationB m n) * (x - 2 * fibrationGamma m n ^ 2) *
          (x + 2 * fibrationGamma m n ^ 2) = 0 := by
        linear_combination (x + fibrationB m n) * hsub
      rw [hf0] at heq
      exact sq_eq_zero_iff.mp heq.symm
    subst hy0
    rcases eq_or_eq_neg_of_sq_eq_sq x (2 * fibrationGamma m n ^ 2) (by linear_combination hsq)
        with rfl | rfl
    · exact Or.inl (by rw [twoTorsionPointPos_def])
    · refine Or.inr (Affine.Point.eq_of_coords (Affine.Point.some_ne_zero _)
        (twoTorsionPointNeg_ne_zero hm) ?_ ?_)
      · rw [twoTorsionPointNeg_def, Affine.Point.xCoord_some, Affine.Point.xCoord_some]; ring
      · rw [twoTorsionPointNeg_def, Affine.Point.yCoord_some, Affine.Point.yCoord_some]

/-- **Lemma 3.1 (Quartic-to-Weierstrass lifting test)**: a point
$P \in E_{m,n}(\mathbb{Q}) \setminus (\{O\} \cup \mathcal{T}_\tau)$ lifts via $\phi_{m,n}$
to a rational point $(t, s) \in H_{m,n}(\mathbb{Q})$ with $t \ne 0$ if and only if
$\tau(P) > 0$ and $\tau(P)$ is a rational square. -/
theorem exists_quartic_lift_iff_tauMap_pos_isSquare {m n : ℕ} (hm : IsEuclidPair m n)
    {P : (fibrationCurve m n).toAffine.Point} (hP0 : P ≠ 0) (hPpole : P ∉ tauPoleSet hm) :
    (∃ (t s : ℚ) (ht : t ≠ 0) (hqs : IsQuarticPoint m n t s), phiPoint hm hqs ht = P) ↔
      0 < tauMap m n P.xCoord ∧ IsSquare (tauMap m n P.xCoord) := by
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  have hden : x ^ 2 - 4 * fibrationGamma m n ^ 4 ≠ 0 := fun h0 ↦
    hPpole ((mem_tauPoleSet_iff_xCoord_sq_eq hm (Affine.Point.some_ne_zero hns)).mpr (by
      rw [Affine.Point.xCoord_some]; linear_combination h0))
  rw [Affine.Point.xCoord_some]
  constructor
  · rintro ⟨t, s, ht, hqs, hphi⟩
    have hx : phiX m n t s = x := by
      have h' := congrArg Affine.Point.xCoord hphi
      rwa [xCoord_phiPoint, Affine.Point.xCoord_some] at h'
    rw [← hx, tauMap_phiX hm hqs ht]
    exact ⟨sq_pos_of_ne_zero ht, ⟨t, sq t⟩⟩
  · rintro ⟨hpos, ⟨t₀, ht₀⟩⟩
    have ht₀_ne : t₀ ≠ 0 := by rintro rfl; rw [mul_zero] at ht₀; linarith
    have htau : tauMap m n x = t₀ ^ 2 := by linear_combination ht₀
    set γ := fibrationGamma m n
    have hg := fibrationGamma_ne_zero hm
    set s := t₀ ^ 2 * x / (2 * γ) - γ
    have htau_clear : t₀ ^ 2 * (x ^ 2 - 4 * γ ^ 4) = 4 * γ ^ 2 * (x + fibrationB m n) := by
      rw [tauMap_def, div_eq_iff hden] at htau; exact htau.symm
    have hqs : IsQuarticPoint m n t₀ s := by
      rw [isQuarticPoint_iff]; dsimp only [s, γ] at *; field_simp
      linear_combination t₀ ^ 2 * htau_clear
    have hx_phi : phiX m n t₀ s = x := by
      rw [phiX_def]; dsimp only [s, γ] at *; field_simp; ring
    have hy_sq : phiY m n t₀ s ^ 2 = y ^ 2 := by
      have heq := (Affine.equation_iff_eval_f_eq_sq _ x y).mp hns.1
      rw [fibrationCurve_eval_f] at heq
      rw [phiY_def, hx_phi]; dsimp only [γ] at *; field_simp; rw [← heq]
      linear_combination (x ^ 2 - 4 * fibrationGamma m n ^ 4) * htau_clear
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hy_sq with hy | hy
    · refine ⟨t₀, s, ht₀_ne, hqs, ?_⟩
      exact Affine.Point.eq_of_coords (phiPoint_ne_zero hm hqs ht₀_ne)
        (Affine.Point.some_ne_zero _)
        (by rw [xCoord_phiPoint, hx_phi, Affine.Point.xCoord_some])
        (by rw [yCoord_phiPoint, hy, Affine.Point.yCoord_some])
    · refine ⟨-t₀, s, neg_ne_zero.mpr ht₀_ne, isQuarticPoint_neg_left.mpr hqs, ?_⟩
      exact Affine.Point.eq_of_coords (phiPoint_ne_zero hm _ _) (Affine.Point.some_ne_zero _)
        (by rw [xCoord_phiPoint, phiX_neg_left, hx_phi, Affine.Point.xCoord_some])
        (by rw [yCoord_phiPoint, phiY_neg_left, hy, neg_neg, Affine.Point.yCoord_some])

/-- Uniqueness of the quartic lift up to sign $t \mapsto -t$: any two rational points
$(t_1, s_1), (t_2, s_2) \in H_{m,n}(\mathbb{Q})$ with $t_1, t_2 \ne 0$ mapping to the same
$X$-coordinate $P.\mathrm{xCoord}$ satisfy $t_1^2 = \tau(P)$, $t_2 = \pm t_1$, and $s_2 = s_1$. -/
theorem quartic_lift_unique_up_to_sign {m n : ℕ} (hm : IsEuclidPair m n)
    {P : (fibrationCurve m n).toAffine.Point} {t₁ s₁ t₂ s₂ : ℚ}
    (ht₁ : t₁ ≠ 0) (hqs₁ : IsQuarticPoint m n t₁ s₁) (hx₁ : phiX m n t₁ s₁ = P.xCoord)
    (ht₂ : t₂ ≠ 0) (hqs₂ : IsQuarticPoint m n t₂ s₂) (hx₂ : phiX m n t₂ s₂ = P.xCoord) :
    t₁ ^ 2 = tauMap m n P.xCoord ∧ (t₂ = t₁ ∨ t₂ = -t₁) ∧ s₂ = s₁ := by
  have hτ₁ : t₁ ^ 2 = tauMap m n P.xCoord := by rw [← hx₁, tauMap_phiX hm hqs₁ ht₁]
  have hτ₂ : t₂ ^ 2 = tauMap m n P.xCoord := by rw [← hx₂, tauMap_phiX hm hqs₂ ht₂]
  have hg := fibrationGamma_ne_zero hm
  have hs₁ : s₁ = t₁ ^ 2 * P.xCoord / (2 * fibrationGamma m n) - fibrationGamma m n := by
    rw [← hx₁, phiX_def]; field_simp; ring
  have hs₂ : s₂ = t₂ ^ 2 * P.xCoord / (2 * fibrationGamma m n) - fibrationGamma m n := by
    rw [← hx₂, phiX_def]; field_simp; ring
  exact ⟨hτ₁, eq_or_eq_neg_of_sq_eq_sq t₂ t₁ (hτ₂.trans hτ₁.symm), by rw [hs₂, hs₁, hτ₂, hτ₁]⟩

private lemma isSquare_nat_of_rat_sq {N : ℕ} {r : ℚ} (hr : r ^ 2 = (N : ℚ)) : IsSquare N := by
  have hrat : (N : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 := by
    have hdiv : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [← hdiv] at hr; field_simp at hr; linarith
  have hint : (N : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by exact_mod_cast hrat
  have hnat : N * r.den ^ 2 = r.num.natAbs ^ 2 := by
    apply Int.ofNat.inj
    simpa [Int.natAbs_sq, sq] using hint
  have hdvd : r.den ∣ r.num.natAbs := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨N, by linarith⟩
  have hgcd : r.den ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hdvd dvd_rfl
  rw [r.reduced] at hgcd
  have hden1 : r.den = 1 := Nat.dvd_one.mp hgcd
  rw [hden1, one_pow, mul_one, sq] at hnat
  exact ⟨r.num.natAbs, hnat⟩

/-- **Lemma 3.1 (Master-Hit criterion on reduced lifts)**: for a nonzero rational lift $t \in
\mathbb{Q}^\times$ of $H_{m,n}$ written in lowest terms as $|t| = a'/b'$ with
$a' = |t.\mathrm{num}|$ and $b' = t.\mathrm{den}$, both $a'$ and $b'$ are positive and coprime,
and $(a', b', m, n)$ is a Master-Hit if and only if $a' > b'$ and $a' - b'$ is odd. -/
theorem isMasterHit_of_quartic_lift_iff {m n : ℕ} (hm : IsEuclidPair m n) {t : ℚ} (ht : t ≠ 0)
    (hqs : ∃ s : ℚ, IsQuarticPoint m n t s) :
    0 < t.num.natAbs ∧ 0 < t.den ∧ t.num.natAbs.Coprime t.den ∧
      (IsMasterHit t.num.natAbs t.den m n ↔
        t.den < t.num.natAbs ∧ (t.num.natAbs - t.den) % 2 = 1) := by
  have ha0 : 0 < t.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ht)
  have hb0 : 0 < t.den := t.pos
  have hcop : t.num.natAbs.Coprime t.den := t.reduced
  refine ⟨ha0, hb0, hcop, ⟨fun hmh ↦ ⟨hmh.euclid_left.lt, hmh.euclid_left.sub_mod_two⟩, ?_⟩⟩
  rintro ⟨hlt, hodd⟩
  refine ⟨⟨hb0, hlt, hcop, hodd⟩, hm, ?_⟩
  obtain ⟨s, hs⟩ := hqs
  rw [isQuarticPoint_iff, fibrationB_def, fibrationGamma_def] at hs
  have ht_sq : t ^ 2 = ((t.num.natAbs : ℚ) / (t.den : ℚ)) ^ 2 := by
    have hdiv : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
    conv_lhs => rw [hdiv]
    rw [div_pow, div_pow]
    congr 1
    rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
  have hu : (euclidU t.num.natAbs t.den : ℚ) = (t.num.natAbs : ℚ) ^ 2 - (t.den : ℚ) ^ 2 := by
    exact_mod_cast euclidU_coe hlt
  have hv : (euclidV t.num.natAbs t.den : ℚ) = 2 * (t.num.natAbs : ℚ) * (t.den : ℚ) := by
    exact_mod_cast euclidV_coe t.num.natAbs t.den
  have hm_rat : (masterCondM t.num.natAbs t.den m n : ℚ) = (s * (t.den : ℚ) ^ 2) ^ 2 := by
    rw [masterCondM_def]; push_cast; rw [hu, hv]
    have hbQ : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0.ne'
    rw [show t ^ 4 = (t ^ 2) ^ 2 from by ring, ht_sq] at hs
    field_simp at hs
    linear_combination -hs
  exact isSquare_nat_of_rat_sq hm_rat.symm

/-! ### 3. Universal $\mathbb{Z}/2 \oplus \mathbb{Z}/4$ Torsion on Every Fibre $E_{m,n}$ -/

private theorem card_twoTorsion_fibrationCurve_of_decidable [DecidableEq ℚ] {m n : ℕ}
    (hm : IsEuclidPair m n) :
    Nat.card (nsmulAddMonoidHom (α := (fibrationCurve m n).toAffine.Point) 2).ker = 4 := by
  have := isElliptic_fibrationCurve hm
  rw [Affine.card_ker_nsmul_two (fibrationCurve m n).toAffine]
  have hroots : {x : ℚ // (fibrationCurve m n).toAffine.f.eval x = 0} ≃ Fin 3 := by
    have hne := fibrationCurve_roots_pairwise_ne hm
    let r0 : ℚ := -fibrationB m n
    let r1 : ℚ := 2 * fibrationGamma m n ^ 2
    let r2 : ℚ := -2 * fibrationGamma m n ^ 2
    have h01 := hne.1; have h02 := hne.2.1; have h12 := hne.2.2
    have hmem : ∀ x : ℚ,
        (fibrationCurve m n).toAffine.f.eval x = 0 ↔ x = r0 ∨ x = r1 ∨ x = r2 := by
      intro x; rw [fibrationCurve_eval_f]; simp only [r0, r1, r2, mul_eq_zero, sub_eq_zero]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by linarith))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl (by ring))
        · exact Or.inl (Or.inr (by ring))
        · exact Or.inr (by ring)
    classical
    refine
      { toFun := fun x ↦ if x.1 = r0 then 0 else if x.1 = r1 then 1 else 2
        invFun := fun i ↦ if i = 0 then ⟨r0, (hmem r0).mpr (Or.inl rfl)⟩
          else if i = 1 then ⟨r1, (hmem r1).mpr (Or.inr (Or.inl rfl))⟩
          else ⟨r2, (hmem r2).mpr (Or.inr (Or.inr rfl))⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases (hmem x).mp hx with rfl | rfl | rfl <;> apply Subtype.ext <;>
            dsimp only [r0, r1, r2] at * <;> split_ifs <;> simp_all
        right_inv := fun i ↦ by
          rcases i with ⟨i, hi⟩
          interval_cases i <;> dsimp only [r0, r1, r2] at * <;> split_ifs <;>
            simp_all [Fin.ext_iff] }
  rw [Nat.card_congr hroots, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every Euclid pair $(m, n)$, the rational 2-torsion $E_{m,n}(\mathbb{Q})[2]$ has
cardinality $4$. -/
theorem card_twoTorsion_fibrationCurve {m n : ℕ} (hm : IsEuclidPair m n) :
    Nat.card (nsmulAddMonoidHom (α := (fibrationCurve m n).toAffine.Point) 2).ker = 4 :=
  card_twoTorsion_fibrationCurve_of_decidable hm

/-- Nonsingularity of the explicit 4-torsion point on $E_{m,n}$. -/
theorem nonsingular_fourTorsionPoint {m n : ℕ} (hm : IsEuclidPair m n) :
    (fibrationCurve m n).toAffine.Nonsingular
      (2 * fibrationGamma m n ^ 2 + 4 * fibrationGamma m n * (euclidU m n : ℚ))
      (8 * fibrationGamma m n * (euclidU m n : ℚ) *
        (fibrationGamma m n + (euclidU m n : ℚ))) := by
  have := isElliptic_fibrationCurve hm
  apply Affine.equation_iff_nonsingular.mp
  rw [Affine.equation_iff_eval_f_eq_sq, fibrationCurve_eval_f, fibrationB_def]
  ring

/-- The explicit rational 4-torsion point
$P_4 = (2\gamma^2 + 4\gamma U_2,\, 8\gamma U_2(\gamma + U_2)) \in E_{m,n}(\mathbb{Q})$. -/
@[expose] def fourTorsionPoint {m n : ℕ} (hm : IsEuclidPair m n) :
    (fibrationCurve m n).toAffine.Point :=
  .some (2 * fibrationGamma m n ^ 2 + 4 * fibrationGamma m n * (euclidU m n : ℚ))
    (8 * fibrationGamma m n * (euclidU m n : ℚ) * (fibrationGamma m n + (euclidU m n : ℚ)))
    (nonsingular_fourTorsionPoint hm)

theorem fourTorsionPoint_def {m n : ℕ} (hm : IsEuclidPair m n) :
    fourTorsionPoint hm =
      .some (2 * fibrationGamma m n ^ 2 + 4 * fibrationGamma m n * (euclidU m n : ℚ))
        (8 * fibrationGamma m n * (euclidU m n : ℚ) * (fibrationGamma m n + (euclidU m n : ℚ)))
        (nonsingular_fourTorsionPoint hm) := rfl

@[simp]
theorem xCoord_fourTorsionPoint {m n : ℕ} (hm : IsEuclidPair m n) :
    (fourTorsionPoint hm).xCoord =
      2 * fibrationGamma m n ^ 2 + 4 * fibrationGamma m n * (euclidU m n : ℚ) := by
  rw [fourTorsionPoint_def, Affine.Point.xCoord_some]

@[simp]
theorem yCoord_fourTorsionPoint {m n : ℕ} (hm : IsEuclidPair m n) :
    (fourTorsionPoint hm).yCoord =
      8 * fibrationGamma m n * (euclidU m n : ℚ) * (fibrationGamma m n + (euclidU m n : ℚ)) := by
  rw [fourTorsionPoint_def, Affine.Point.yCoord_some]

@[simp]
theorem fourTorsionPoint_ne_zero {m n : ℕ} (hm : IsEuclidPair m n) :
    fourTorsionPoint hm ≠ 0 := by
  rw [fourTorsionPoint_def]; exact Affine.Point.some_ne_zero _

/-- Doubling `fourTorsionPoint hm` yields the 2-torsion point `(2γ^2, 0)`. -/
theorem two_nsmul_fourTorsionPoint {m n : ℕ} (hm : IsEuclidPair m n) :
    2 • fourTorsionPoint hm = twoTorsionPointPos hm := by
  set γ := fibrationGamma m n
  set U : ℚ := (euclidU m n : ℚ)
  set x₄ : ℚ := 2 * γ ^ 2 + 4 * γ * U
  set y₄ : ℚ := 8 * γ * U * (γ + U)
  have hy_pos : 0 < y₄ := by
    have hg0 := fibrationGamma_pos hm
    have hu0 : 0 < U := Nat.cast_pos.mpr (euclidU_pos hm.lt)
    positivity
  have hnegY : y₄ ≠ (fibrationCurve m n).toAffine.negY x₄ y₄ := by
    rw [Affine.negY_of_isCharNeTwoNF]; linarith
  have hsl : (fibrationCurve m n).toAffine.slope x₄ x₄ y₄ y₄ = 2 * (γ + U) := by
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hnegY, Affine.evalEval_polynomialX,
      Affine.evalEval_polynomialY, fibrationCurve_def, fibrationB_def]
    simp only [zero_mul, add_zero]
    field_simp; dsimp only [x₄, y₄]; ring
  have haddX : (fibrationCurve m n).toAffine.addX x₄ x₄ (2 * (γ + U)) = 2 * γ ^ 2 := by
    rw [Affine.addX, fibrationCurve_def, fibrationB_def]; simp only [zero_mul, add_zero]
    dsimp only [x₄]; ring
  have haddY : (fibrationCurve m n).toAffine.addY x₄ x₄ y₄ (2 * (γ + U)) = 0 := by
    rw [Affine.addY, Affine.negY_of_isCharNeTwoNF, Affine.negAddY, haddX]; dsimp only [x₄, y₄]; ring
  rw [fourTorsionPoint_def, twoTorsionPointPos_def, two_nsmul,
    Affine.Point.add_self_of_Y_ne hnegY]
  exact Affine.Point.eq_of_coords (Affine.Point.some_ne_zero _) (Affine.Point.some_ne_zero _)
    (by rw [Affine.Point.xCoord_some, Affine.Point.xCoord_some, hsl, haddX])
    (by rw [Affine.Point.yCoord_some, Affine.Point.yCoord_some, hsl, haddY])

/-- `fourTorsionPoint hm` has exact additive order $4$. -/
theorem addOrderOf_fourTorsionPoint {m n : ℕ} (hm : IsEuclidPair m n) :
    addOrderOf (fourTorsionPoint hm) = 4 := by
  have h4 : 4 • fourTorsionPoint hm = 0 := by
    calc 4 • fourTorsionPoint hm
        = (2 * 2) • fourTorsionPoint hm := rfl
      _ = 2 • (2 • fourTorsionPoint hm) := mul_smul 2 2 _
      _ = 2 • twoTorsionPointPos hm := by rw [two_nsmul_fourTorsionPoint hm]
      _ = 0 := two_nsmul_twoTorsionPointPos hm
  have hdvd : addOrderOf (fourTorsionPoint hm) ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
  have hne0 : addOrderOf (fourTorsionPoint hm) ≠ 0 := by
    intro h0; rw [h0] at hdvd; exact absurd hdvd (by decide)
  have hne1 : addOrderOf (fourTorsionPoint hm) ≠ 1 := by
    intro h1
    have h0 := addOrderOf_nsmul_eq_zero (fourTorsionPoint hm)
    rw [h1, one_smul] at h0
    exact fourTorsionPoint_ne_zero hm h0
  have hne2 : addOrderOf (fourTorsionPoint hm) ≠ 2 := fun h2 ↦
    twoTorsionPointPos_ne_zero hm (by
      rw [← two_nsmul_fourTorsionPoint hm, ← h2, addOrderOf_nsmul_eq_zero])
  have hle : addOrderOf (fourTorsionPoint hm) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : addOrderOf (fourTorsionPoint hm) <;> simp_all

private theorem isOfFinAddOrder_twoTorsionPointNegB {m n : ℕ} (hm : IsEuclidPair m n) :
    IsOfFinAddOrder (twoTorsionPointNegB hm) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, two_nsmul_twoTorsionPointNegB hm⟩

private theorem isOfFinAddOrder_fourTorsionPoint {m n : ℕ} (hm : IsEuclidPair m n) :
    IsOfFinAddOrder (fourTorsionPoint hm) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, by
    rw [show (4 : ℕ) = 2 * 2 from rfl, mul_smul, two_nsmul_fourTorsionPoint hm,
      two_nsmul_twoTorsionPointPos hm]⟩

private noncomputable def torsionEmbeddingAux {m n : ℕ} (hm : IsEuclidPair m n) :
    ZMod 2 × ZMod 4 →+ AddCommGroup.torsion (fibrationCurve m n).toAffine.Point :=
  let T₁ : AddCommGroup.torsion (fibrationCurve m n).toAffine.Point :=
    ⟨twoTorsionPointNegB hm,
      (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_twoTorsionPointNegB hm)⟩
  let P₄ : AddCommGroup.torsion (fibrationCurve m n).toAffine.Point :=
    ⟨fourTorsionPoint hm, (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_fourTorsionPoint hm)⟩
  let hT₁ : zmultiplesHom _ T₁ (2 : ℕ) = 0 := Subtype.ext (by
    change (2 : ℤ) • twoTorsionPointNegB hm = 0
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, natCast_zsmul]
    exact two_nsmul_twoTorsionPointNegB hm)
  let hP₄ : zmultiplesHom _ P₄ (4 : ℕ) = 0 := Subtype.ext (by
    change (4 : ℤ) • fourTorsionPoint hm = 0
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, natCast_zsmul, show (4 : ℕ) = 2 * 2 from rfl,
      mul_smul, two_nsmul_fourTorsionPoint hm, two_nsmul_twoTorsionPointPos hm])
  (ZMod.lift 2 ⟨zmultiplesHom _ T₁, hT₁⟩).comp (AddMonoidHom.fst _ _) +
    (ZMod.lift 4 ⟨zmultiplesHom _ P₄, hP₄⟩).comp (AddMonoidHom.snd _ _)

/-- Explicit injective group homomorphism $\mathbb{Z}/2 \oplus \mathbb{Z}/4 \hookrightarrow
E_{m,n}(\mathbb{Q})_{\mathrm{tors}}$ sending $(a, b)$ to $a\, T_1 + b\, P_4$. -/
noncomputable def fibrationTorsionEmbedding {m n : ℕ} (hm : IsEuclidPair m n) :
    ZMod 2 × ZMod 4 →+ AddCommGroup.torsion (fibrationCurve m n).toAffine.Point :=
  torsionEmbeddingAux hm

@[simp]
theorem fibrationTorsionEmbedding_apply_coe {m n : ℕ} (hm : IsEuclidPair m n) (a b : ℤ) :
    ((fibrationTorsionEmbedding hm ((a : ZMod 2), (b : ZMod 4)) :
        AddCommGroup.torsion (fibrationCurve m n).toAffine.Point) :
        (fibrationCurve m n).toAffine.Point) =
      a • twoTorsionPointNegB hm + b • fourTorsionPoint hm := by
  simp [fibrationTorsionEmbedding, torsionEmbeddingAux]

/-- The torsion embedding `fibrationTorsionEmbedding hm` is injective. -/
theorem fibrationTorsionEmbedding_injective {m n : ℕ} (hm : IsEuclidPair m n) :
    Function.Injective (fibrationTorsionEmbedding hm) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  rintro ⟨a, b⟩ hab
  rw [AddMonoidHom.mem_ker] at hab
  have hval : ((fibrationTorsionEmbedding hm (a, b) :
      AddCommGroup.torsion (fibrationCurve m n).toAffine.Point) :
      (fibrationCurve m n).toAffine.Point) = 0 := congrArg Subtype.val hab
  have ha_eq : a = ((a.val : ℤ) : ZMod 2) := by simp
  have hb_eq : b = ((b.val : ℤ) : ZMod 4) := by simp
  rw [ha_eq, hb_eq, fibrationTorsionEmbedding_apply_coe] at hval
  simp only [natCast_zsmul] at hval
  have h2val : 2 • (a.val • twoTorsionPointNegB hm + b.val • fourTorsionPoint hm) = 0 := by
    rw [hval, smul_zero]
  rw [smul_add, smul_comm 2 a.val, two_nsmul_twoTorsionPointNegB, smul_zero, zero_add,
    smul_comm 2 b.val, two_nsmul_fourTorsionPoint] at h2val
  rcases b with ⟨bv, hbv⟩
  rcases a with ⟨av, hav⟩
  interval_cases bv
  · interval_cases av
    · rfl
    · change 1 • twoTorsionPointNegB hm + 0 • fourTorsionPoint hm = 0 at hval
      rw [one_smul, zero_smul, add_zero] at hval
      exact absurd hval (twoTorsionPointNegB_ne_zero hm)
  · change 1 • twoTorsionPointPos hm = 0 at h2val
    rw [one_smul] at h2val
    exact absurd h2val (twoTorsionPointPos_ne_zero hm)
  · interval_cases av
    · change 0 • twoTorsionPointNegB hm + 2 • fourTorsionPoint hm = 0 at hval
      rw [zero_smul, zero_add, two_nsmul_fourTorsionPoint hm] at hval
      exact absurd hval (twoTorsionPointPos_ne_zero hm)
    · change 1 • twoTorsionPointNegB hm + 2 • fourTorsionPoint hm = 0 at hval
      rw [one_smul, two_nsmul_fourTorsionPoint hm] at hval
      have heq : twoTorsionPointNegB hm = -twoTorsionPointPos hm := eq_neg_of_add_eq_zero_left hval
      have hx := congrArg Affine.Point.xCoord heq
      have hxneg : (-twoTorsionPointPos hm).xCoord = (twoTorsionPointPos hm).xCoord := by
        rw [twoTorsionPointPos_def, Affine.Point.neg_some, Affine.Point.xCoord_some,
          Affine.Point.xCoord_some]
      rw [hxneg, twoTorsionPointNegB_def, twoTorsionPointPos_def,
        Affine.Point.xCoord_some, Affine.Point.xCoord_some] at hx
      exact absurd hx (fibrationCurve_roots_pairwise_ne hm).1
  · change 3 • twoTorsionPointPos hm = 0 at h2val
    rw [show 3 • twoTorsionPointPos hm = 2 • twoTorsionPointPos hm + twoTorsionPointPos hm from
      succ_nsmul _ 2, two_nsmul_twoTorsionPointPos, zero_add] at h2val
    exact absurd h2val (twoTorsionPointPos_ne_zero hm)

/-- For every Euclid pair $(m, n)$, the rational torsion subgroup
$E_{m,n}(\mathbb{Q})_{\mathrm{tors}}$ is finite. -/
theorem finite_torsion_fibrationCurve {m n : ℕ} (hm : IsEuclidPair m n) :
    Finite (AddCommGroup.torsion (fibrationCurve m n).toAffine.Point) := by
  have := isElliptic_fibrationCurve hm
  have : AddGroup.FG (fibrationCurve m n).toAffine.Point := Affine.fg_point_of_numberField
  exact TauCeti.AddCommGroup.finite_torsion_of_fg _

/-- For every Euclid pair $(m, n)$, $8 \mid \#E_{m,n}(\mathbb{Q})_{\mathrm{tors}}$. -/
theorem eight_dvd_card_torsion_fibrationCurve {m n : ℕ} (hm : IsEuclidPair m n) :
    8 ∣ Nat.card (AddCommGroup.torsion (fibrationCurve m n).toAffine.Point) := by
  have hdvd := AddSubgroup.card_dvd_of_injective (fibrationTorsionEmbedding hm)
    (fibrationTorsionEmbedding_injective hm)
  rwa [Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at hdvd

/-! ### 4. Benchmark Fibre $E_{88,7}$ -/

/-- $(88, 7)$ is a Euclid pair. -/
theorem isEuclidPair_88_7 : IsEuclidPair 88 7 := by
  rw [isEuclidPair_iff]; decide

/-- Minimal integral Weierstrass model of $E_{88,7}$ over $\mathbb{Z}$:
$y^2 + xy = x^3 - 71{,}221{,}066{,}018{,}500\,x + 230{,}819{,}306{,}124{,}825{,}756{,}432$. -/
@[expose] def benchmarkCurve : WeierstrassCurve ℤ :=
  ⟨1, 0, 0, -71221066018500, 230819306124825756432⟩

theorem benchmarkCurve_def :
    benchmarkCurve = ⟨1, 0, 0, -71221066018500, 230819306124825756432⟩ := rfl

/-- Admissible change of variables $(u, r, s, t) = (4, -77{,}938{,}816, 2, 0)$ relating
`fibrationCurve 88 7` to `benchmarkCurve`. -/
@[expose] def benchmarkVarChange : WeierstrassCurve.VariableChange ℚ :=
  ⟨⟨4, 4⁻¹, by norm_num, by norm_num⟩, -77938816, 2, 0⟩

theorem benchmarkVarChange_def :
    benchmarkVarChange = ⟨⟨4, 4⁻¹, by norm_num, by norm_num⟩, -77938816, 2, 0⟩ := rfl

/-- Exact discriminant of `benchmarkCurve`. -/
theorem Δ_benchmarkCurve :
    benchmarkCurve.Δ = 105030817080730162266328506215417676960000 := by
  norm_num [benchmarkCurve_def, Δ, b₂, b₄, b₆, b₈]

/-- `benchmarkCurve` is an elliptic curve over $\mathbb{Q}$. -/
theorem isElliptic_benchmarkCurve_rat : (benchmarkCurve.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_benchmarkCurve]
  norm_num

/-- `benchmarkVarChange` sends `fibrationCurve 88 7` to `benchmarkCurve.baseChange ℚ`. -/
theorem benchmarkVarChange_smul_fibrationCurve :
    benchmarkVarChange • fibrationCurve 88 7 = benchmarkCurve.baseChange ℚ := by
  ext <;>
    simp [benchmarkVarChange_def, fibrationCurve_def, fibrationB_def, fibrationGamma_def,
      euclidU_def, euclidV_def, benchmarkCurve_def, WeierstrassCurve.variableChange_def,
      WeierstrassCurve.baseChange] <;>
    norm_num

/-- Explicit Mordell–Weil group isomorphism
`(benchmarkCurve.baseChange ℚ).toAffine.Point ≃+ (fibrationCurve 88 7).toAffine.Point`. -/
def benchmarkPointAddEquiv :
    (benchmarkCurve.baseChange ℚ).toAffine.Point ≃+ (fibrationCurve 88 7).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
    benchmarkVarChange_smul_fibrationCurve.symm).trans
    (Affine.Point.addEquivVariableChange (fibrationCurve 88 7) benchmarkVarChange)

private lemma not_mem_span_pow_of_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    {p : ℕ} (hp : p.Prime) : (p : ℤ) ∉ (Ideal.span {(q : ℤ)}) ^ (p - 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro hdvd
  have hdvd_nat : q ^ (p - 1) ∣ p := by exact_mod_cast hdvd
  have hp1 : 1 ≤ p - 1 := Nat.le_sub_of_add_le hp.two_le
  have hqp : q ∣ p := by simpa using (pow_dvd_pow q hp1).trans hdvd_nat
  rcases (Nat.dvd_prime hp).mp hqp with h1 | rfl
  · exact hq.ne_one h1
  · have hle : q ^ (q - 1) ≤ q := Nat.le_of_dvd hq.pos hdvd_nat
    have hpow : q ^ 2 ≤ q ^ (q - 1) := Nat.pow_le_pow_right hq.pos (by omega)
    nlinarith

private lemma card_point_benchmarkCurve_zmod (p : ℕ) [Fact p.Prime]
    [(benchmarkCurve.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (benchmarkCurve.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p //
        xy.2 ^ 2 + xy.1 * xy.2 =
          xy.1 ^ 3 + (-71221066018500 : ZMod p) * xy.1 +
            (230819306124825756432 : ZMod p)} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦
        xy.2 ^ 2 + xy.1 * xy.2 =
          xy.1 ^ 3 + (-71221066018500 : ZMod p) * xy.1 +
            (230819306124825756432 : ZMod p))
      fun xy ↦ by rw [Affine.equation_iff]; simp [benchmarkCurve_def, add_assoc]),
    Nat.card_eq_fintype_card]

private lemma card_subtype_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a, DecidablePred (P a)] :
    Fintype.card {p : α × β // P p.1 p.2} = ∑ a : α, Fintype.card {b : β // P a b} := by
  classical
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, ⟨b, h⟩⟩
      invFun := fun ⟨a, ⟨b, h⟩⟩ ↦ ⟨⟨a, b⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }

private lemma zmod13_a4 : (-71221066018500 : ZMod 13) = 5 := by decide
private lemma zmod13_a6 : (230819306124825756432 : ZMod 13) = 3 := by decide
private lemma zmod13_aff_count : Fintype.card {xy : ZMod 13 × ZMod 13 //
    xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + 5 * xy.1 + 3} = 15 := by decide

private lemma zmod17_a4 : (-71221066018500 : ZMod 17) = 9 := by decide
private lemma zmod17_a6 : (230819306124825756432 : ZMod 17) = 15 := by decide
private lemma zmod17_aff_count_lo : (Finset.univ.filter (fun x : ZMod 17 ↦ x.val < 9)).sum
    (fun x ↦ Fintype.card {y : ZMod 17 // y ^ 2 + x * y = x ^ 3 + 9 * x + 15}) = 12 := by decide
private lemma zmod17_aff_count_hi : (Finset.univ.filter (fun x : ZMod 17 ↦ ¬ x.val < 9)).sum
    (fun x ↦ Fintype.card {y : ZMod 17 // y ^ 2 + x * y = x ^ 3 + 9 * x + 15}) = 11 := by decide

/-- Reduction of `benchmarkCurve` modulo $13$ has $16$ rational points (including $\infty$). -/
theorem card_point_benchmarkCurve_zmod_13 :
    Nat.card (benchmarkCurve.map (Int.castRingHom (ZMod 13))).toAffine.Point = 16 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : (benchmarkCurve.map (Int.castRingHom (ZMod 13))).IsElliptic := by
    rw [isElliptic_iff, map_Δ, Δ_benchmarkCurve]; decide
  rw [card_point_benchmarkCurve_zmod 13]
  simp only [zmod13_a4, zmod13_a6, zmod13_aff_count]

/-- Reduction of `benchmarkCurve` modulo $17$ has $24$ rational points (including $\infty$). -/
theorem card_point_benchmarkCurve_zmod_17 :
    Nat.card (benchmarkCurve.map (Int.castRingHom (ZMod 17))).toAffine.Point = 24 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : (benchmarkCurve.map (Int.castRingHom (ZMod 17))).IsElliptic := by
    rw [isElliptic_iff, map_Δ, Δ_benchmarkCurve]; decide
  rw [card_point_benchmarkCurve_zmod 17]
  simp only [zmod17_a4, zmod17_a6]
  rw [show Fintype.card {xy : ZMod 17 × ZMod 17 //
      xy.2 ^ 2 + xy.1 * xy.2 = xy.1 ^ 3 + 9 * xy.1 + 15} =
      ∑ x : ZMod 17, Fintype.card {y : ZMod 17 // y ^ 2 + x * y = x ^ 3 + 9 * x + 15} from
        card_subtype_prod_eq_sum (fun x y : ZMod 17 ↦ y ^ 2 + x * y = x ^ 3 + 9 * x + 15),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod 17))
      (fun x : ZMod 17 ↦ x.val < 9), zmod17_aff_count_lo, zmod17_aff_count_hi]

/-- The rational torsion subgroup $E_{88,7}(\mathbb{Q})_{\mathrm{tors}}$ has exact order $8$. -/
theorem card_torsion_fibrationCurve_88_7 :
    Nat.card (AddCommGroup.torsion (fibrationCurve 88 7).toAffine.Point) = 8 := by
  classical
  have h8 := eight_dvd_card_torsion_fibrationCurve isEuclidPair_88_7
  let eTors : AddCommGroup.torsion (benchmarkCurve.baseChange ℚ).toAffine.Point ≃+
      AddCommGroup.torsion (fibrationCurve 88 7).toAffine.Point :=
    { toFun := fun P ↦ ⟨benchmarkPointAddEquiv P.1, (AddCommGroup.mem_torsion _).mpr
        (benchmarkPointAddEquiv.toAddMonoidHom.isOfFinAddOrder
          ((AddCommGroup.mem_torsion _).mp P.2))⟩
      invFun := fun Q ↦ ⟨benchmarkPointAddEquiv.symm Q.1, (AddCommGroup.mem_torsion _).mpr
        (benchmarkPointAddEquiv.symm.toAddMonoidHom.isOfFinAddOrder
          ((AddCommGroup.mem_torsion _).mp Q.2))⟩
      left_inv := fun P ↦ Subtype.ext (benchmarkPointAddEquiv.symm_apply_apply P.1)
      right_inv := fun Q ↦ Subtype.ext (benchmarkPointAddEquiv.apply_symm_apply Q.1)
      map_add' := fun P₁ P₂ ↦ Subtype.ext (map_add benchmarkPointAddEquiv P₁.1 P₂.1) }
  have hcard_eq :
      Nat.card (AddCommGroup.torsion (benchmarkCurve.baseChange ℚ).toAffine.Point) =
        Nat.card (AddCommGroup.torsion (fibrationCurve 88 7).toAffine.Point) :=
    Nat.card_congr eTors.toEquiv
  let v₁₃ := IsDedekindDomain.HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)))
  let v₁₇ := IsDedekindDomain.HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 17)))
  have hv₁₃ : v₁₃.asIdeal = Ideal.span {(13 : ℤ)} := rfl
  have hv₁₇ : v₁₇.asIdeal = Ideal.span {(17 : ℤ)} := rfl
  have := benchmarkCurve.isElliptic_integralModel_baseChange (K := ℚ) v₁₃ (by
    rw [Δ_benchmarkCurve, hv₁₃, Ideal.mem_span_singleton]; norm_num)
  have := benchmarkCurve.isElliptic_integralModel_baseChange (K := ℚ) v₁₇ (by
    rw [Δ_benchmarkCurve, hv₁₇, Ideal.mem_span_singleton]; norm_num)
  have hdvd13 :
      Nat.card (AddCommGroup.torsion (benchmarkCurve.baseChange ℚ).toAffine.Point) ∣ 16 := by
    have hd := Affine.Point.card_torsion_dvd_card_reduction v₁₃ (fun p hp ↦ by
      rw [hv₁₃]; exact not_mem_span_pow_of_odd_prime (by decide) (by decide) hp)
      (W := (benchmarkCurve.baseChange ℚ).toAffine)
    rwa [WeierstrassCurve.card_point_reduction_baseChange benchmarkCurve v₁₃ 13 hv₁₃,
      card_point_benchmarkCurve_zmod_13] at hd
  have hdvd17 :
      Nat.card (AddCommGroup.torsion (benchmarkCurve.baseChange ℚ).toAffine.Point) ∣ 24 := by
    have hd := Affine.Point.card_torsion_dvd_card_reduction v₁₇ (fun p hp ↦ by
      rw [hv₁₇]; exact not_mem_span_pow_of_odd_prime (by decide) (by decide) hp)
      (W := (benchmarkCurve.baseChange ℚ).toAffine)
    rwa [WeierstrassCurve.card_point_reduction_baseChange benchmarkCurve v₁₇ 17 hv₁₇,
      card_point_benchmarkCurve_zmod_17] at hd
  have hdvd8 : Nat.card (AddCommGroup.torsion (fibrationCurve 88 7).toAffine.Point) ∣ 8 := by
    rw [← hcard_eq]; exact Nat.dvd_gcd hdvd13 hdvd17
  exact Nat.dvd_antisymm hdvd8 h8

/-- Exact isomorphism $E_{88,7}(\mathbb{Q})_{\mathrm{tors}} \simeq \mathbb{Z}/2 \oplus
\mathbb{Z}/4$. -/
noncomputable def benchmarkTorsionEquiv :
    AddCommGroup.torsion (fibrationCurve 88 7).toAffine.Point ≃+ ZMod 2 × ZMod 4 := by
  have := finite_torsion_fibrationCurve isEuclidPair_88_7
  have hbij : Function.Bijective (fibrationTorsionEmbedding isEuclidPair_88_7) :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨fibrationTorsionEmbedding_injective isEuclidPair_88_7,
        by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, card_torsion_fibrationCurve_88_7]⟩
  exact (AddEquiv.ofBijective (fibrationTorsionEmbedding isEuclidPair_88_7) hbij).symm

/-- The inverse of `benchmarkTorsionEquiv` is `fibrationTorsionEmbedding`. -/
@[simp]
theorem benchmarkTorsionEquiv_symm_apply (x : ZMod 2 × ZMod 4) :
    benchmarkTorsionEquiv.symm x =
      fibrationTorsionEmbedding isEuclidPair_88_7 x := by
  dsimp [benchmarkTorsionEquiv]; rfl

/-- Explicit Master-Hit $(26, 1, 88, 7)$ on the benchmark fibre $(88, 7)$. -/
theorem isMasterHit_26_1_88_7 : IsMasterHit 26 1 88 7 :=
  ⟨by rw [isEuclidPair_iff]; decide, isEuclidPair_88_7,
    ⟨922860, by simp only [masterCondM_def, euclidU_def, euclidV_def]; norm_num⟩⟩

/-- Explicit Master-Hit $(32, 7, 88, 7)$ on the benchmark fibre $(88, 7)$. -/
theorem isMasterHit_32_7_88_7 : IsMasterHit 32 7 88 7 :=
  ⟨by rw [isEuclidPair_iff]; decide, isEuclidPair_88_7,
    ⟨3650640, by simp only [masterCondM_def, euclidU_def, euclidV_def]; norm_num⟩⟩

/-- Explicit Master-Hit $(166, 77, 88, 7)$ on the benchmark fibre $(88, 7)$. -/
theorem isMasterHit_166_77_88_7 : IsMasterHit 166 77 88 7 :=
  ⟨by rw [isEuclidPair_iff]; decide, isEuclidPair_88_7,
    ⟨198511236, by simp only [masterCondM_def, euclidU_def, euclidV_def]; norm_num⟩⟩

private noncomputable def ratSignHom : ℚˣ →* Multiplicative (ZMod 2) where
  toFun q := Multiplicative.ofAdd (if (q : ℚ) < 0 then 1 else 0)
  map_one' := by simp
  map_mul' q r := by
    simp only [Units.val_mul, ← ofAdd_add]
    congr 1
    rcases lt_or_gt_of_ne q.ne_zero with hq | hq <;>
      rcases lt_or_gt_of_ne r.ne_zero with hr | hr
    · have hqr := mul_pos_of_neg_of_neg hq hr
      simp only [hq, hr, hqr.not_gt, ↓reduceIte]; decide
    · have hqr := mul_neg_of_neg_of_pos hq hr
      simp only [hq, hr.not_gt, hqr, ↓reduceIte, add_zero]
    · have hqr := mul_neg_of_pos_of_neg hq hr
      simp only [hq.not_gt, hr, hqr, ↓reduceIte, zero_add]
    · have hqr := mul_pos hq hr
      simp only [hq.not_gt, hr.not_gt, hqr.not_gt, ↓reduceIte, add_zero]

private noncomputable def ratValMod2Hom (p : ℕ) [Fact p.Prime] :
    ℚˣ →* Multiplicative (ZMod 2) where
  toFun q := Multiplicative.ofAdd (padicValRat p (q : ℚ) : ZMod 2)
  map_one' := by simp
  map_mul' q r := by
    simp only [Units.val_mul, padicValRat.mul q.ne_zero r.ne_zero, Int.cast_add, ← ofAdd_add]

private noncomputable def ratParityVecHom : ℚˣ →* Multiplicative (Fin 5 → ZMod 2) :=
  let h0 := ratSignHom
  let h1 := @ratValMod2Hom 2 ⟨by decide⟩
  let h2 := @ratValMod2Hom 3 ⟨by decide⟩
  let h3 := @ratValMod2Hom 7 ⟨by decide⟩
  let h4 := @ratValMod2Hom 11 ⟨by decide⟩
  { toFun := fun q ↦ Multiplicative.ofAdd
      ![(h0 q).toAdd, (h1 q).toAdd, (h2 q).toAdd, (h3 q).toAdd, (h4 q).toAdd]
    map_one' := by
      simp only [map_one, toAdd_one]
      rw [← ofAdd_zero]
      congr 1; ext i; fin_cases i <;> rfl
    map_mul' := fun q r ↦ by
      simp only [map_mul, toAdd_mul, ← ofAdd_add]
      congr 1; ext i; fin_cases i <;> rfl }

private lemma ratParityVecHom_sq (v : ℚˣ) : ratParityVecHom (v ^ 2) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hs : ratSignHom (v ^ 2) = 1 := by
    simp only [ratSignHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val]
    have hnn : ¬ ((v : ℚ) ^ 2 < 0) := not_lt.mpr (sq_nonneg _)
    simp only [hnn, ↓reduceIte]; rfl
  have hv (p : ℕ) [Fact p.Prime] : ratValMod2Hom p (v ^ 2) = 1 := by
    simp only [ratValMod2Hom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
      padicValRat.pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]; rfl
  rw [← ofAdd_zero]
  simp only [ratParityVecHom, MonoidHom.coe_mk, OneHom.coe_mk, hs, hv 2, hv 3, hv 7, hv 11,
    toAdd_one]
  congr 1; ext i; fin_cases i <;> rfl

private noncomputable def ratSqClassParityHom :
    ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range →* Multiplicative (Fin 5 → ZMod 2) :=
  QuotientGroup.lift (powMonoidHom 2 : ℚˣ →* ℚˣ).range ratParityVecHom <| by
    rintro _ ⟨v, rfl⟩
    exact ratParityVecHom_sq v

private noncomputable def evalAtRootHom (W : Affine ℚ) (r : ℚ) (hr : W.f.eval r = 0) :
    W.M →* ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range :=
  let φ : W.A →+* ℚ := AdjoinRoot.lift (RingHom.id ℚ) r (by simpa using hr)
  QuotientGroup.map (powMonoidHom 2 : W.Aˣ →* W.Aˣ).range
    (powMonoidHom 2 : ℚˣ →* ℚˣ).range (Units.map φ.toMonoidHom) <| by
    rintro _ ⟨v, rfl⟩
    rw [Subgroup.mem_comap]
    exact ⟨Units.map φ.toMonoidHom v, by rw [powMonoidHom_apply, powMonoidHom_apply, map_pow]⟩

private lemma multiplicity_parity_eq {p N k m b : ℕ} [hp : Fact p.Prime]
    (hm : m ≠ 0) (hdvd : ¬ p ∣ m) (hN : N = p ^ k * m) (hk : k % 2 = b) :
    (multiplicity p N : ZMod 2) = (b : ZMod 2) := by
  rw [hN, Nat.multiplicity_mul (pow_ne_zero k hp.1.ne_zero) hm, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hdvd, add_zero, ← ZMod.natCast_mod, hk]

private lemma ratParityVecHom_intCast (z : ℤ) (hz : (z : ℚ) ≠ 0) (v : Fin 5 → ZMod 2)
    (h0 : (if z < 0 then (1 : ZMod 2) else 0) = v 0)
    (h1 : (multiplicity 2 z.natAbs : ZMod 2) = v 1) (h2 : (multiplicity 3 z.natAbs : ZMod 2) = v 2)
    (h3 : (multiplicity 7 z.natAbs : ZMod 2) = v 3)
    (h4 : (multiplicity 11 z.natAbs : ZMod 2) = v 4) :
    ratParityVecHom (Units.mk0 (z : ℚ) hz) = Multiplicative.ofAdd v := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hval (p : ℕ) [Fact p.Prime] :
      (padicValRat p (z : ℚ) : ZMod 2) = (multiplicity p z.natAbs : ZMod 2) := by
    rw [padicValRat.of_int]; rfl
  simp only [ratParityVecHom, MonoidHom.coe_mk, OneHom.coe_mk, ratSignHom, ratValMod2Hom,
    Units.val_mk0, toAdd_ofAdd]
  congr 1; ext i; fin_cases i
  · exact (by simpa only [Int.cast_lt_zero] using h0 :
      (if (z : ℚ) < 0 then (1 : ZMod 2) else 0) = v 0)
  · exact (hval 2).trans h1
  · exact (hval 3).trans h2
  · exact (hval 7).trans h3
  · exact (hval 11).trans h4

private lemma fibrationCurve_88_7_e2_root : (fibrationCurve 88 7).toAffine.f.eval 3035648 = 0 := by
  rw [fibrationCurve_eval_f, fibrationGamma_def, euclidV_def]; norm_num

private noncomputable def evalParityHom88_7 :
    (fibrationCurve 88 7).toAffine.M →* Multiplicative (Fin 5 → ZMod 2) :=
  ratSqClassParityHom.comp (evalAtRootHom (fibrationCurve 88 7).toAffine 3035648
    fibrationCurve_88_7_e2_root)

private lemma evalParityHom88_7_mk (u : (fibrationCurve 88 7).toAffine.Aˣ) :
    evalParityHom88_7 (u : (fibrationCurve 88 7).toAffine.M) =
      ratParityVecHom (Units.map (AdjoinRoot.lift (RingHom.id ℚ) 3035648
        (by simpa using fibrationCurve_88_7_e2_root)).toMonoidHom u) := rfl

private lemma evalParityHom88_7_non2 [DecidableEq ℚ] (x y : ℚ)
    (hx_ne : (fibrationCurve 88 7).toAffine.f.eval x ≠ 0)
    (hns : (fibrationCurve 88 7).toAffine.Nonsingular x y)
    (N : ℕ) (hz : x - 3035648 = (N : ℚ)) (k2 m2 b2 k3 m3 b3 k7 m7 b7 k11 m11 b11 : ℕ)
    (h2 : m2 ≠ 0 ∧ ¬ 2 ∣ m2 ∧ N = 2 ^ k2 * m2 ∧ k2 % 2 = b2)
    (h3 : m3 ≠ 0 ∧ ¬ 3 ∣ m3 ∧ N = 3 ^ k3 * m3 ∧ k3 % 2 = b3)
    (h7 : m7 ≠ 0 ∧ ¬ 7 ∣ m7 ∧ N = 7 ^ k7 * m7 ∧ k7 % 2 = b7)
    (h11 : m11 ≠ 0 ∧ ¬ 11 ∣ m11 ∧ N = 11 ^ k11 * m11 ∧ k11 % 2 = b11) :
    evalParityHom88_7 (@Affine.μ _ _ (fibrationCurve 88 7).toAffine _ _
        (isElliptic_fibrationCurve isEuclidPair_88_7) (.ofAdd (.some x y hns))) =
      Multiplicative.ofAdd ![0, (b2 : ZMod 2), (b3 : ZMod 2), (b7 : ZMod 2), (b11 : ZMod 2)] := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hEll : (fibrationCurve 88 7).toAffine.IsElliptic :=
    isElliptic_fibrationCurve isEuclidPair_88_7
  rw [@Affine.μ_apply _ _ _ _ _ hEll, Affine.μ₀_some,
    Affine.μX_of_eval_f_ne_zero hx_ne, evalParityHom88_7_mk]
  have hval : ((Units.map (AdjoinRoot.lift (RingHom.id ℚ) 3035648
      (by simpa using fibrationCurve_88_7_e2_root)).toMonoidHom
      (Affine.isUnit_mk_sub_X_of_eval_f_ne_zero hx_ne).unit : ℚˣ) : ℚ) = ((N : ℤ) : ℚ) := by
    change AdjoinRoot.lift (RingHom.id ℚ) 3035648 (by simpa using fibrationCurve_88_7_e2_root)
      (AdjoinRoot.mk (fibrationCurve 88 7).toAffine.f (C x - X)) = ((N : ℤ) : ℚ)
    rw [AdjoinRoot.lift_mk, eval₂_id, eval_sub, eval_C, eval_X, Int.cast_natCast]; exact hz
  have hzne : ((N : ℤ) : ℚ) ≠ 0 := by rw [← hval]; exact Units.ne_zero _
  have hu : Units.map (AdjoinRoot.lift (RingHom.id ℚ) 3035648
      (by simpa using fibrationCurve_88_7_e2_root)).toMonoidHom
      (Affine.isUnit_mk_sub_X_of_eval_f_ne_zero hx_ne).unit = Units.mk0 ((N : ℤ) : ℚ) hzne :=
    Units.ext hval
  rw [hu]
  exact ratParityVecHom_intCast (N : ℤ) hzne _ (by simp)
    (multiplicity_parity_eq h2.1 h2.2.1 h2.2.2.1 h2.2.2.2)
    (multiplicity_parity_eq h3.1 h3.2.1 h3.2.2.1 h3.2.2.2)
    (multiplicity_parity_eq h7.1 h7.2.1 h7.2.2.1 h7.2.2.2)
    (multiplicity_parity_eq h11.1 h11.2.1 h11.2.2.1 h11.2.2.2)

private lemma evalParityHom88_7_T1 [DecidableEq ℚ] :
    evalParityHom88_7 (@Affine.μ _ _ (fibrationCurve 88 7).toAffine _ _
        (isElliptic_fibrationCurve isEuclidPair_88_7)
        (.ofAdd (twoTorsionPointNegB isEuclidPair_88_7))) =
      Multiplicative.ofAdd ![1, 0, 0, 0, 0] := by
  have hEll : (fibrationCurve 88 7).toAffine.IsElliptic :=
    isElliptic_fibrationCurve isEuclidPair_88_7
  have hB : (fibrationCurve 88 7).toAffine.f.eval (-fibrationB 88 7) = 0 := by
    rw [fibrationCurve_eval_f]; ring
  rw [twoTorsionPointNegB_def, @Affine.μ_apply _ _ _ _ _ hEll, Affine.μ₀_some,
    Affine.μX_of_eval_f_eq_zero hB, evalParityHom88_7_mk]
  have hmul := congrArg (eval 3035648)
    ((fibrationCurve 88 7).toAffine.fCofactor_mul_eq (-fibrationB 88 7))
  simp only [eval_mul, eval_sub, eval_X, eval_C, fibrationCurve_88_7_e2_root, hB, sub_self]
    at hmul
  have hne : (3035648 : ℚ) - -fibrationB 88 7 ≠ 0 := by
    rw [fibrationB_def, fibrationGamma_def, euclidU_def, euclidV_def]; norm_num
  have hcof : ((fibrationCurve 88 7).toAffine.fCofactor (-fibrationB 88 7)).eval 3035648 = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hne
  have hval : ((Units.map (AdjoinRoot.lift (RingHom.id ℚ) 3035648
      (by simpa using fibrationCurve_88_7_e2_root)).toMonoidHom
      (Affine.isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hB).unit : ℚˣ) : ℚ) =
      ((-236852100 : ℤ) : ℚ) := by
    change AdjoinRoot.lift (RingHom.id ℚ) 3035648 (by simpa using fibrationCurve_88_7_e2_root)
      (AdjoinRoot.mk (fibrationCurve 88 7).toAffine.f
        (C (-fibrationB 88 7) - X + (fibrationCurve 88 7).toAffine.fCofactor (-fibrationB 88 7))) =
      ((-236852100 : ℤ) : ℚ)
    rw [AdjoinRoot.lift_mk, eval₂_id, eval_add, eval_sub, eval_C, eval_X, hcof, add_zero,
      fibrationB_def, fibrationGamma_def, euclidU_def, euclidV_def]; norm_num
  have hu : Units.map (AdjoinRoot.lift (RingHom.id ℚ) 3035648
      (by simpa using fibrationCurve_88_7_e2_root)).toMonoidHom
      (Affine.isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hB).unit =
      Units.mk0 ((-236852100 : ℤ) : ℚ) (by norm_num) :=
    Units.ext hval
  rw [hu]
  have : Fact (Nat.Prime 2) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ratParityVecHom_intCast (-236852100) (by norm_num) ![1, 0, 0, 0, 0] (by simp)
    (multiplicity_parity_eq (p := 2) (k := 2) (m := 59213025) (b := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (multiplicity_parity_eq (p := 3) (k := 8) (m := 36100) (b := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by rw [show (-236852100 : ℤ).natAbs = 236852100 from rfl,
      multiplicity_eq_zero_of_not_dvd (by norm_num)]; rfl)
    (by rw [show (-236852100 : ℤ).natAbs = 236852100 from rfl,
      multiplicity_eq_zero_of_not_dvd (by norm_num)]; rfl)

private lemma benchmark_vs_linear_independent :
    let vs : Fin 5 → (Fin 5 → ZMod 2) :=
      ![![1, 0, 0, 0, 0], ![0, 0, 0, 1, 1], ![0, 1, 1, 1, 1],
        ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0]]
    Function.Injective (fun c : Fin 5 → ZMod 2 ↦ ∑ i : Fin 5, c i • vs i) := by
  intro vs c d hcd
  have hdiff : ∑ i : Fin 5, (c i - d i) • vs i = 0 := by
    have hsub := sub_eq_zero.mpr hcd; rw [← Finset.sum_sub_distrib] at hsub
    simpa [sub_smul] using hsub
  have hzero (e : Fin 5 → ZMod 2) (he : ∑ i : Fin 5, e i • vs i = 0) : e = 0 := by
    have h0 : e 0 = 0 := by simpa [vs, Fin.sum_univ_five] using congrFun he 0
    have h4 : e 1 + e 2 + e 3 = 0 := by simpa [vs, Fin.sum_univ_five] using congrFun he 4
    have h3 : e 1 + e 2 = 0 := by simpa [vs, Fin.sum_univ_five] using congrFun he 3
    have h2 : e 2 + e 3 = 0 := by simpa [vs, Fin.sum_univ_five] using congrFun he 2
    have h1 : e 2 + e 4 = 0 := by simpa [vs, Fin.sum_univ_five] using congrFun he 1
    have he3 : e 3 = 0 := by linear_combination h4 - h3
    have he2 : e 2 = 0 := by linear_combination h2 - he3
    have he1 : e 1 = 0 := by linear_combination h3 - he2
    have he4 : e 4 = 0 := by linear_combination h1 - he2
    ext i; fin_cases i <;> assumption
  exact sub_eq_zero.mp (hzero (fun i ↦ c i - d i) hdiff)

private lemma card_range_μ_of_decidable (W : Affine ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (d : DecidableEq ℚ)
    (hfg : @AddGroup.FG W.Point
      (@AddCommGroup.toAddGroup _ (@Affine.Point.instAddCommGroup ℚ _ W d))) :
    Nat.card (@Affine.μ ℚ _ W _ d _).range =
      2 ^ (@Module.finrank ℤ W.Point _
        (@AddCommGroup.toAddCommMonoid _ (@Affine.Point.instAddCommGroup ℚ _ W d)) _) *
      Nat.card (@nsmulAddMonoidHom W.Point
        (@AddCommGroup.toAddCommMonoid _ (@Affine.Point.instAddCommGroup ℚ _ W d)) 2).ker := by
  cases Subsingleton.elim d (fun a b ↦ Classical.propDecidable (a = b))
  exact @Affine.card_range_μ ℚ _ W _ _ hfg

/-- The benchmark fibre $E_{88,7}$ has Mordell–Weil rank at least $3$ over $\mathbb{Q}$. -/
theorem three_le_finrank_fibrationCurve_88_7 :
    3 ≤ Module.finrank ℤ (fibrationCurve 88 7).toAffine.Point := by
  have hEll : (fibrationCurve 88 7).toAffine.IsElliptic :=
    isElliptic_fibrationCurve isEuclidPair_88_7
  set W := (fibrationCurve 88 7).toAffine
  let Q₀ : W.Point := twoTorsionPointNegB isEuclidPair_88_7
  let Q₁ : W.Point := fourTorsionPoint isEuclidPair_88_7
  have hqs2 : IsQuarticPoint 88 7 ((26 : ℚ) / 1) ((922860 : ℚ) / 1 ^ 2) :=
    isQuarticPoint_of_sq_eq_masterCondM (by decide) (by decide)
      (by simp only [masterCondM_def, euclidU_def, euclidV_def]; norm_num)
  have hqs3 : IsQuarticPoint 88 7 ((32 : ℚ) / 7) ((3650640 : ℚ) / 7 ^ 2) :=
    isQuarticPoint_of_sq_eq_masterCondM (by decide) (by decide)
      (by simp only [masterCondM_def, euclidU_def, euclidV_def]; norm_num)
  have hqs4 : IsQuarticPoint 88 7 ((166 : ℚ) / 77) ((198511236 : ℚ) / 77 ^ 2) :=
    isQuarticPoint_of_sq_eq_masterCondM (by decide) (by decide)
      (by simp only [masterCondM_def, euclidU_def, euclidV_def]; norm_num)
  let Q₂ : W.Point := phiPoint isEuclidPair_88_7 hqs2 (by norm_num)
  let Q₃ : W.Point := phiPoint isEuclidPair_88_7 hqs3 (by norm_num)
  let Q₄ : W.Point := phiPoint isEuclidPair_88_7 hqs4 (by norm_num)
  have eval_phi (t s : ℚ) (hqs : IsQuarticPoint 88 7 t s) (ht : t ≠ 0)
      (x : ℚ) (hx : phiX 88 7 t s = x) (hx_ne : W.f.eval x ≠ 0)
      (N : ℕ) (hz : x - 3035648 = (N : ℚ)) (k2 m2 b2 k3 m3 b3 k7 m7 b7 k11 m11 b11 : ℕ)
      (h2 : m2 ≠ 0 ∧ ¬ 2 ∣ m2 ∧ N = 2 ^ k2 * m2 ∧ k2 % 2 = b2)
      (h3 : m3 ≠ 0 ∧ ¬ 3 ∣ m3 ∧ N = 3 ^ k3 * m3 ∧ k3 % 2 = b3)
      (h7 : m7 ≠ 0 ∧ ¬ 7 ∣ m7 ∧ N = 7 ^ k7 * m7 ∧ k7 % 2 = b7)
      (h11 : m11 ≠ 0 ∧ ¬ 11 ∣ m11 ∧ N = 11 ^ k11 * m11 ∧ k11 % 2 = b11) :
      evalParityHom88_7 (Affine.μ (.ofAdd (phiPoint isEuclidPair_88_7 hqs ht))) =
        Multiplicative.ofAdd
          ![0, (b2 : ZMod 2), (b3 : ZMod 2), (b7 : ZMod 2), (b11 : ZMod 2)] := by
    have hpt : phiPoint isEuclidPair_88_7 hqs ht =
        .some x (phiY 88 7 t s) (hx ▸ nonsingular_phiPoint isEuclidPair_88_7 hqs ht) := by
      rw [phiPoint_def]
      exact Affine.Point.eq_of_coords (Affine.Point.some_ne_zero _) (Affine.Point.some_ne_zero _)
        (by rw [Affine.Point.xCoord_some, Affine.Point.xCoord_some, hx])
        (by rw [Affine.Point.yCoord_some, Affine.Point.yCoord_some])
    rw [hpt]
    exact evalParityHom88_7_non2 x (phiY 88 7 t s) hx_ne _ N hz k2 m2 b2 k3 m3 b3 k7 m7 b7
      k11 m11 b11 h2 h3 h7 h11
  have hv₀ : evalParityHom88_7 (Affine.μ (.ofAdd Q₀)) = Multiplicative.ofAdd ![1, 0, 0, 0, 0] :=
    evalParityHom88_7_T1
  have hv₁ : evalParityHom88_7 (Affine.μ (.ofAdd Q₁)) = Multiplicative.ofAdd ![0, 0, 0, 1, 1] := by
    have hpt : Q₁ = .some 40956608 677040819840 (by
        rw [show (40956608 : ℚ) =
          2 * fibrationGamma 88 7 ^ 2 + 4 * fibrationGamma 88 7 * (euclidU 88 7 : ℚ) by
          rw [fibrationGamma_def, euclidV_def, euclidU_def]; norm_num]
        rw [show (677040819840 : ℚ) = 8 * fibrationGamma 88 7 * (euclidU 88 7 : ℚ) *
            (fibrationGamma 88 7 + (euclidU 88 7 : ℚ)) by
          rw [fibrationGamma_def, euclidV_def, euclidU_def]; norm_num]
        exact nonsingular_fourTorsionPoint isEuclidPair_88_7) := by
      rw [show Q₁ = fourTorsionPoint isEuclidPair_88_7 from rfl, fourTorsionPoint_def]
      exact Affine.Point.eq_of_coords (Affine.Point.some_ne_zero _) (Affine.Point.some_ne_zero _)
        (by rw [Affine.Point.xCoord_some, Affine.Point.xCoord_some, fibrationGamma_def,
          euclidV_def, euclidU_def]; norm_num)
        (by rw [Affine.Point.yCoord_some, Affine.Point.yCoord_some, fibrationGamma_def,
          euclidV_def, euclidU_def]; norm_num)
    have hf : W.f.eval 40956608 ≠ 0 := by
      rw [fibrationCurve_eval_f, fibrationB_def, fibrationGamma_def, euclidU_def, euclidV_def]
      norm_num
    rw [hpt]
    exact evalParityHom88_7_non2 40956608 677040819840 hf _ 37920960 (by norm_num)
      6 592515 0 4 468160 0 1 5417280 1 1 3447360 1
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
  have hv₂ : evalParityHom88_7 (Affine.μ (.ofAdd Q₂)) = Multiplicative.ofAdd ![0, 1, 1, 1, 1] :=
    eval_phi _ _ hqs2 (by norm_num) 3368288
      (by rw [phiX_def, fibrationGamma_def, euclidV_def]; norm_num)
      (by rw [fibrationCurve_eval_f, fibrationB_def, fibrationGamma_def, euclidU_def,
        euclidV_def]; norm_num)
      332640 (by norm_num) 5 10395 1 3 12320 1 1 47520 1 1 30240 1
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
  have hv₃ : evalParityHom88_7 (Affine.μ (.ofAdd Q₃)) = Multiplicative.ofAdd ![0, 0, 1, 0, 1] :=
    eval_phi _ _ hqs3 (by norm_num) 8929613
      (by rw [phiX_def, fibrationGamma_def, euclidV_def]; norm_num)
      (by rw [fibrationCurve_eval_f, fibrationB_def, fibrationGamma_def, euclidU_def,
        euclidV_def]; norm_num)
      5893965 (by norm_num) 0 5893965 0 7 2695 1 2 120285 0 1 535815 1
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
  have hv₄ : evalParityHom88_7 (Affine.μ (.ofAdd Q₄)) = Multiplicative.ofAdd ![0, 1, 0, 0, 0] :=
    eval_phi _ _ hqs4 (by norm_num) 18403616
      (by rw [phiX_def, fibrationGamma_def, euclidV_def]; norm_num)
      (by rw [fibrationCurve_eval_f, fibrationB_def, fibrationGamma_def, euclidU_def,
        euclidV_def]; norm_num)
      15367968 (by norm_num) 5 480249 1 4 189728 0 2 313632 0 2 127008 0
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
  have hfg : AddGroup.FG W.Point := Affine.fg_point_of_numberField
  let Qs : Fin 5 → W.Point := ![Q₀, Q₁, Q₂, Q₃, Q₄]
  let vs : Fin 5 → (Fin 5 → ZMod 2) :=
    ![![1, 0, 0, 0, 0], ![0, 0, 0, 1, 1], ![0, 1, 1, 1, 1], ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0]]
  have hQ_vs (i : Fin 5) :
      evalParityHom88_7 (Affine.μ (.ofAdd (Qs i))) = Multiplicative.ofAdd (vs i) := by
    fin_cases i <;> [exact hv₀; exact hv₁; exact hv₂; exact hv₃; exact hv₄]
  let encRange : (Fin 5 → ZMod 2) → (Affine.μ (W := W)).range := fun c ↦
    ⟨∏ i : Fin 5, Affine.μ (.ofAdd (Qs i)) ^ (c i).val,
      Subgroup.prod_mem (Affine.μ (W := W)).range fun i _ ↦
        Subgroup.pow_mem (Affine.μ (W := W)).range ⟨.ofAdd (Qs i), rfl⟩ _⟩
  have henc_inj : Function.Injective encRange := by
    intro c d hcd
    apply benchmark_vs_linear_independent
    have hval := congrArg (fun x : (Affine.μ (W := W)).range ↦ (evalParityHom88_7 x.1).toAdd) hcd
    have hsum (e : Fin 5 → ZMod 2) :
        (evalParityHom88_7 (encRange e).1).toAdd = ∑ i : Fin 5, e i • vs i := by
      simp only [encRange, map_prod, map_pow, hQ_vs, ← ofAdd_nsmul, ← ofAdd_sum, toAdd_ofAdd]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ext j; simp [nsmul_eq_mul]
    rwa [hsum c, hsum d] at hval
  have hcard_μ : Nat.card (Affine.μ (W := W)).range = 2 ^ Module.finrank ℤ W.Point * 4 := by
    rw [card_range_μ_of_decidable W inferInstance hfg,
      card_twoTorsion_fibrationCurve_of_decidable isEuclidPair_88_7]
  have hfin_range : Finite (Affine.μ (W := W)).range := by
    apply Nat.finite_of_card_ne_zero; rw [hcard_μ]; positivity
  have hle : Nat.card (Fin 5 → ZMod 2) ≤ Nat.card (Affine.μ (W := W)).range :=
    Nat.card_le_card_of_injective encRange henc_inj
  have h32 : Nat.card (Fin 5 → ZMod 2) = 32 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  rw [h32, hcard_μ] at hle
  have h8 : 2 ^ 3 ≤ 2 ^ Module.finrank ℤ W.Point :=
    Nat.le_of_mul_le_mul_right (show 8 * 4 ≤ 2 ^ Module.finrank ℤ W.Point * 4 from hle)
      (by decide)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h8

/-- Auxiliary $Y$-coordinate expression printed in `paper2.tex` lines 498–500 with $s' = s$:
$Y_{\mathrm{printed}}(t, s) =
2\gamma\bigl(2\gamma\,s\,t - (s + \gamma)(4\gamma^2 t^3 + 2 B t)\bigr) / t^3$. -/
@[expose] def paperPrintedPhiY (m n : ℕ) (t s : ℚ) : ℚ :=
  let γ := fibrationGamma m n
  let fp := 4 * γ ^ 2 * t ^ 3 + 2 * fibrationB m n * t
  2 * γ * (2 * γ * s * t - (s + γ) * fp) / t ^ 3

/-- On the genuine Master-Hit $(8, 3, 5, 2)$ with quartic point $(t, s) = (8/3, 1492/9)$,
the auxiliary expression `paperPrintedPhiY` does not satisfy the Weierstrass cubic of $E_{5,2}$
(whereas `phiY` does by `equation_phiPoint`). -/
theorem not_equation_paperPrintedPhiY :
    IsMasterHit 8 3 5 2 ∧ IsQuarticPoint 5 2 (8 / 3) (1492 / 9) ∧
      ¬ (fibrationCurve 5 2).toAffine.Equation
        (phiX 5 2 (8 / 3) (1492 / 9)) (paperPrintedPhiY 5 2 (8 / 3) (1492 / 9)) := by
  refine ⟨isMasterHit_8_3_5_2, ?_, ?_⟩
  · rw [isQuarticPoint_iff, fibrationB_def, fibrationGamma_def, euclidU_def, euclidV_def]
    norm_num
  · rw [Affine.equation_iff, fibrationCurve_def, phiX_def, paperPrintedPhiY, fibrationB_def,
      fibrationGamma_def, euclidU_def, euclidV_def]
    norm_num

end EulerBrick

end
