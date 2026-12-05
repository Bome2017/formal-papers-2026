module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "On an elementary method for
   solving $Ax^4-By^2=1$", arXiv:2603.05809, https://arxiv.org/abs/2603.05809v1, DOI:
   https://doi.org/10.7169/facm/251013-23-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh,
"On an elementary method for solving $Ax^4-By^2=1$", arXiv:2603.05809 (2026-03-06 e-print),
https://arxiv.org/abs/2603.05809v1, DOI: 10.7169/facm/251013-23-12. Original paper copyright
(c) 2026 P. G. Walsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2603_05809/README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2603_05809.MainCase

import Papers.arxiv_2603_05809.BumbyTheorem

/-!
# The Extent of the Method and Conjecture 3.1 (`arXiv:2603.05809`, Section 3)

This module formalizes the polynomial divisibilities, Conjecture 3.1, conditional family
consequences, and unguarded-table boundary counterexamples of Section 3 (`lines 248–303`):
- `Papers.arxiv_2603_05809.extentPoly`, `Papers.arxiv_2603_05809.extentPoly_eval_seqP_mul`:
  the polynomial $P(x)$ (`line 270`) and its factorization identity linking
  `Papers.arxiv_2603_05809.seqP t (6 * k)` and `Papers.arxiv_2603_05809.seqQ t (6 * k)` via
  $P(P_k(t))$ for odd $k$.
- Explicit `ℤ[X]` divisibilities (`Papers.arxiv_2603_05809.tablePoly2Pos_dvd_extentPoly`,
  `Papers.arxiv_2603_05809.tablePoly2Neg_dvd_extentPoly`,
  `Papers.arxiv_2603_05809.tablePoly3Pos_dvd_extentPoly`,
  `Papers.arxiv_2603_05809.tablePoly3Neg_dvd_extentPoly`,
  `Papers.arxiv_2603_05809.tablePoly4Pos_dvd_extentPoly`,
  `Papers.arxiv_2603_05809.tablePoly4Neg_dvd_extentPoly`,
  `Papers.arxiv_2603_05809.tablePoly6Pos_dvd_extentPoly`,
  `Papers.arxiv_2603_05809.tablePoly6Neg_dvd_extentPoly`) showing that every table entry $p(x)$
  (`lines 284–287`) divides `extentPoly (d * i ^ 2 - 1)`.
- Explicit counterexamples (`Papers.arxiv_2603_05809.even_i_d2_jacobi_eq_one`,
  `Papers.arxiv_2603_05809.even_i_d6_jacobi_eq_one`) showing that the prose claim for the table
  (`lines 277–290`) fails when $i$ is even for $d = 2$ ($i = 2, t = 7$) and $d = 6$
  ($i = 2, t = 23$) at $n = 841, b = 21$ (and similarly at $n = 2521, b = 9$).
- `Papers.arxiv_2603_05809.WalshConjecture31At` and `Papers.arxiv_2603_05809.WalshConjecture31`:
  canonical `Prop` definitions of Conjecture 3.1 (`lines 296–302`), together with the
  unconditional case $i = 1$ (`Papers.arxiv_2603_05809.walshConjecture31At_one`), non-squareness
  for $n \equiv \pm 1 \pmod{840}$ assuming `Papers.arxiv_2603_05809.WalshConjecture31At i`, and
  the conditional quartic solution bound.

## Source correspondence

- `bumbyness.tex`:
  - Section 3 (`lines 269–270`): `Papers.arxiv_2603_05809.extentPoly`,
    `Papers.arxiv_2603_05809.extentPoly_eval_seqP_mul`.
  - Section 3 table (`lines 276–290`):
    `Papers.arxiv_2603_05809.tablePoly2Pos_dvd_extentPoly` through
    `Papers.arxiv_2603_05809.tablePoly6Neg_dvd_extentPoly`,
    `Papers.arxiv_2603_05809.even_i_d2_jacobi_eq_one`,
    `Papers.arxiv_2603_05809.even_i_d6_jacobi_eq_one`.
  - Conjecture 3.1 (`lines 296–302`): `Papers.arxiv_2603_05809.WalshConjecture31At`,
    `Papers.arxiv_2603_05809.WalshConjecture31`,
    `Papers.arxiv_2603_05809.walshConjecture31At_one`,
    `Papers.arxiv_2603_05809.not_isSquare_seqP_one_mod_840_of_conj31`,
    `Papers.arxiv_2603_05809.not_isSquare_seqP_neg_one_mod_840_of_conj31`,
    `Papers.arxiv_2603_05809.quartic_eq_one_sol_of_conj31_of_modEq_pm_one`.

## Formalization notes

- In `bumbyness.tex` (`arXiv:2603.05809v1`), lines `277–290`, the
  prose and table state without parity qualification on $i$ (written $u$ in line `276` and $i$ in
  lines `284–287`) that the listed polynomials $p(x)$ give Jacobi symbol $-1$ without fail. For
  even $i$, specifically $i = 2$, $d = 2$ ($t = 7$) and $d = 6$ ($t = 23$), at
  $n = 1 + 840 \cdot 1 = 841$ ($b = 21$), $\left(\frac{P_{841}(t)}{|p(P_{21}(t))|}\right) = +1$
  for both sign choices in $p(x)$.
-/

public section

namespace Papers.arxiv_2603_05809

open scoped Polynomial

section SextuplingPolynomial

/-- The degree-8 polynomial $P(x) = (16 (t + 1)^2 x^4 - 16 (t + 1) x^2 + 1)
(16 (t + 1)^2 x^4 - 16 (t + 1) x^2 + 3)$. -/
noncomputable def extentPoly (t : ℤ) : ℤ[X] :=
  (Polynomial.C (16 * (t + 1) ^ 2) * Polynomial.X ^ 4 -
      Polynomial.C (16 * (t + 1)) * Polynomial.X ^ 2 + 1) *
    (Polynomial.C (16 * (t + 1) ^ 2) * Polynomial.X ^ 4 -
      Polynomial.C (16 * (t + 1)) * Polynomial.X ^ 2 + Polynomial.C 3)

/-- Definitional formula for `Papers.arxiv_2603_05809.extentPoly`. -/
lemma extentPoly_def (t : ℤ) :
    extentPoly t =
      (Polynomial.C (16 * (t + 1) ^ 2) * Polynomial.X ^ 4 -
          Polynomial.C (16 * (t + 1)) * Polynomial.X ^ 2 + 1) *
        (Polynomial.C (16 * (t + 1) ^ 2) * Polynomial.X ^ 4 -
          Polynomial.C (16 * (t + 1)) * Polynomial.X ^ 2 + Polynomial.C 3) := by rfl

/-- Evaluation of `Papers.arxiv_2603_05809.extentPoly t` at `x`. -/
@[simp, grind =]
lemma extentPoly_eval (t x : ℤ) :
    (extentPoly t).eval x =
      (16 * (t + 1) ^ 2 * x ^ 4 - 16 * (t + 1) * x ^ 2 + 1) *
        (16 * (t + 1) ^ 2 * x ^ 4 - 16 * (t + 1) * x ^ 2 + 3) := by
  rw [extentPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]

/-- Exact sextupling product identity for `Papers.arxiv_2603_05809.extentPoly t`:
for odd $k \in \mathbb{Z}$,
$P_{2 k}(t) Q_{2 k}(t) P(P_k(t)) = P_{6 k}(t) Q_{6 k}(t)$. -/
theorem extentPoly_eval_seqP_mul (t : ℤ) {k : ℤ} (hk : Odd k) :
    seqP t (2 * k) * seqQ t (2 * k) * (extentPoly t).eval (seqP t k) =
      seqP t (6 * k) * seqQ t (6 * k) := by
  rw [seqP_six_mul_eq t hk, seqQ_six_mul_eq t hk, extentPoly_eval]
  ring

/-- Polynomial divisibility for $d = 2$, $t = 2 i^2 - 1$, plus sign:
$(8 i^2 x^2 + 4 i x - 1) \mid P(x)$. -/
theorem tablePoly2Pos_dvd_extentPoly (i : ℤ) :
    Polynomial.C (8 * i ^ 2) * Polynomial.X ^ 2 + Polynomial.C (4 * i) * Polynomial.X - 1 ∣
      extentPoly (2 * i ^ 2 - 1) := by
  refine ⟨(Polynomial.C (8 * i ^ 2) * Polynomial.X ^ 2 -
      Polynomial.C (4 * i) * Polynomial.X - 1) *
      (Polynomial.C (16 * (2 * i ^ 2) ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (16 * (2 * i ^ 2)) * Polynomial.X ^ 2 + Polynomial.C 3), ?_⟩
  rw [extentPoly_def, show 2 * i ^ 2 - 1 + 1 = 2 * i ^ 2 by ring]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-- Polynomial divisibility for $d = 2$, $t = 2 i^2 - 1$, minus sign:
$(8 i^2 x^2 - 4 i x - 1) \mid P(x)$. -/
theorem tablePoly2Neg_dvd_extentPoly (i : ℤ) :
    Polynomial.C (8 * i ^ 2) * Polynomial.X ^ 2 - Polynomial.C (4 * i) * Polynomial.X - 1 ∣
      extentPoly (2 * i ^ 2 - 1) := by
  refine ⟨(Polynomial.C (8 * i ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (4 * i) * Polynomial.X - 1) *
      (Polynomial.C (16 * (2 * i ^ 2) ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (16 * (2 * i ^ 2)) * Polynomial.X ^ 2 + Polynomial.C 3), ?_⟩
  rw [extentPoly_def, show 2 * i ^ 2 - 1 + 1 = 2 * i ^ 2 by ring]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-- Polynomial divisibility for $d = 3$, $t = 3 i^2 - 1$, plus sign:
$(2 i x + 1) \mid P(x)$. -/
theorem tablePoly3Pos_dvd_extentPoly (i : ℤ) :
    Polynomial.C (2 * i) * Polynomial.X + 1 ∣ extentPoly (3 * i ^ 2 - 1) := by
  refine ⟨(Polynomial.C (16 * (3 * i ^ 2) ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (16 * (3 * i ^ 2)) * Polynomial.X ^ 2 + 1) *
      ((Polynomial.C (2 * i) * Polynomial.X - 1) *
        (Polynomial.C (36 * i ^ 2) * Polynomial.X ^ 2 - Polynomial.C 3)), ?_⟩
  rw [extentPoly_def, show 3 * i ^ 2 - 1 + 1 = 3 * i ^ 2 by ring]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-- Polynomial divisibility for $d = 3$, $t = 3 i^2 - 1$, minus sign:
$(2 i x - 1) \mid P(x)$. -/
theorem tablePoly3Neg_dvd_extentPoly (i : ℤ) :
    Polynomial.C (2 * i) * Polynomial.X - 1 ∣ extentPoly (3 * i ^ 2 - 1) := by
  refine ⟨(Polynomial.C (16 * (3 * i ^ 2) ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (16 * (3 * i ^ 2)) * Polynomial.X ^ 2 + 1) *
      ((Polynomial.C (2 * i) * Polynomial.X + 1) *
        (Polynomial.C (36 * i ^ 2) * Polynomial.X ^ 2 - Polynomial.C 3)), ?_⟩
  rw [extentPoly_def, show 3 * i ^ 2 - 1 + 1 = 3 * i ^ 2 by ring]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-- Polynomial divisibility for $d = 4$, $t = 4 i^2 - 1$, plus sign:
$(4 i x + 1) \mid P(x)$. -/
theorem tablePoly4Pos_dvd_extentPoly (i : ℤ) :
    Polynomial.C (4 * i) * Polynomial.X + 1 ∣ extentPoly (4 * i ^ 2 - 1) := by
  refine ⟨(Polynomial.C (16 * (4 * i ^ 2) ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (16 * (4 * i ^ 2)) * Polynomial.X ^ 2 + 1) *
      ((Polynomial.C (4 * i) * Polynomial.X - 1) *
        (Polynomial.C (16 * i ^ 2) * Polynomial.X ^ 2 - Polynomial.C 3)), ?_⟩
  rw [extentPoly_def, show 4 * i ^ 2 - 1 + 1 = 4 * i ^ 2 by ring]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-- Polynomial divisibility for $d = 4$, $t = 4 i^2 - 1$, minus sign:
$(4 i x - 1) \mid P(x)$. -/
theorem tablePoly4Neg_dvd_extentPoly (i : ℤ) :
    Polynomial.C (4 * i) * Polynomial.X - 1 ∣ extentPoly (4 * i ^ 2 - 1) := by
  refine ⟨(Polynomial.C (16 * (4 * i ^ 2) ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (16 * (4 * i ^ 2)) * Polynomial.X ^ 2 + 1) *
      ((Polynomial.C (4 * i) * Polynomial.X + 1) *
        (Polynomial.C (16 * i ^ 2) * Polynomial.X ^ 2 - Polynomial.C 3)), ?_⟩
  rw [extentPoly_def, show 4 * i ^ 2 - 1 + 1 = 4 * i ^ 2 by ring]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-- Polynomial divisibility for $d = 6$, $t = 6 i^2 - 1$, plus sign:
$(24 i^2 x^2 + 12 i x + 1) \mid P(x)$. -/
theorem tablePoly6Pos_dvd_extentPoly (i : ℤ) :
    Polynomial.C (24 * i ^ 2) * Polynomial.X ^ 2 + Polynomial.C (12 * i) * Polynomial.X + 1 ∣
      extentPoly (6 * i ^ 2 - 1) := by
  refine ⟨(Polynomial.C (24 * i ^ 2) * Polynomial.X ^ 2 -
      Polynomial.C (12 * i) * Polynomial.X + 1) *
      (Polynomial.C (16 * (6 * i ^ 2) ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (16 * (6 * i ^ 2)) * Polynomial.X ^ 2 + Polynomial.C 3), ?_⟩
  rw [extentPoly_def, show 6 * i ^ 2 - 1 + 1 = 6 * i ^ 2 by ring]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-- Polynomial divisibility for $d = 6$, $t = 6 i^2 - 1$, minus sign:
$(24 i^2 x^2 - 12 i x + 1) \mid P(x)$. -/
theorem tablePoly6Neg_dvd_extentPoly (i : ℤ) :
    Polynomial.C (24 * i ^ 2) * Polynomial.X ^ 2 - Polynomial.C (12 * i) * Polynomial.X + 1 ∣
      extentPoly (6 * i ^ 2 - 1) := by
  refine ⟨(Polynomial.C (24 * i ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (12 * i) * Polynomial.X + 1) *
      (Polynomial.C (16 * (6 * i ^ 2) ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (16 * (6 * i ^ 2)) * Polynomial.X ^ 2 + Polynomial.C 3), ?_⟩
  rw [extentPoly_def, show 6 * i ^ 2 - 1 + 1 = 6 * i ^ 2 by ring]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

end SextuplingPolynomial

section TableCounterexamples

private def pairMulModN (d m : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1 * b.1 + d * a.2 * b.2) % m, (a.1 * b.2 + a.2 * b.1) % m)

private def pairPowModNAux (d m : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1 % m, 0)
  | fuel + 1, a, e =>
    if e = 0 then (1 % m, 0)
    else
      let half := pairPowModNAux d m fuel (pairMulModN d m a a) (e / 2)
      if e % 2 = 0 then half else pairMulModN d m a half

private def pairPowModN (d m : ℕ) (a : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
  pairPowModNAux d m 12 a e

private def seqPModN (t m k : ℕ) : ℕ :=
  let z := pairPowModN (t * (t + 1)) m (2 * t + 1, 2) (k / 2)
  if k % 2 = 0 then z.1 else (z.1 + t * z.2) % m

private lemma pairMulModN_cast (t m : ℕ) (a b : ℕ × ℕ) :
    ((pairMulModN (t * (t + 1)) m a b).1 : ZMod m) =
        (a.1 : ZMod m) * (b.1 : ZMod m) +
          ((t * (t + 1) : ℕ) : ZMod m) * (a.2 : ZMod m) * (b.2 : ZMod m) ∧
      ((pairMulModN (t * (t + 1)) m a b).2 : ZMod m) =
        (a.1 : ZMod m) * (b.2 : ZMod m) + (a.2 : ZMod m) * (b.1 : ZMod m) := by
  simp only [pairMulModN, ZMod.natCast_mod]
  push_cast
  exact ⟨rfl, rfl⟩

private lemma pairPowModNAux_cast (t m fuel : ℕ) :
    ∀ (a : ℕ × ℕ) (z : ℤ√((t : ℤ) * ((t : ℤ) + 1))) (e : ℕ), e < 2 ^ fuel →
      ((a.1 : ZMod m) = (z.re : ZMod m) ∧ (a.2 : ZMod m) = (z.im : ZMod m)) →
      ((pairPowModNAux (t * (t + 1)) m fuel a e).1 : ZMod m) = ((z ^ e).re : ZMod m) ∧
        ((pairPowModNAux (t * (t + 1)) m fuel a e).2 : ZMod m) = ((z ^ e).im : ZMod m) := by
  induction fuel with
  | zero =>
    intro a z e he _
    have he0 : e = 0 := by omega
    subst he0
    simp [pairPowModNAux]
  | succ fuel ih =>
    intro a z e he ⟨ha1, ha2⟩
    rw [pairPowModNAux]
    by_cases he0 : e = 0
    · subst he0
      simp
    · simp only [he0, ↓reduceIte]
      have hsq : ((pairMulModN (t * (t + 1)) m a a).1 : ZMod m) = ((z * z).re : ZMod m) ∧
          ((pairMulModN (t * (t + 1)) m a a).2 : ZMod m) = ((z * z).im : ZMod m) := by
        have hm := pairMulModN_cast t m a a
        simp only [hm.1, hm.2, ha1, ha2, Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast
        exact ⟨rfl, rfl⟩
      have he_half : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hhalf := ih (pairMulModN (t * (t + 1)) m a a) (z * z) (e / 2) he_half hsq
      by_cases hmod : e % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hpow_even : (z * z) ^ (e / 2) = z ^ e := by
          rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
        rw [← hpow_even]
        exact hhalf
      · simp only [hmod, ↓reduceIte]
        have hm := pairMulModN_cast t m a
          (pairPowModNAux (t * (t + 1)) m fuel (pairMulModN (t * (t + 1)) m a a) (e / 2))
        have hpow_odd : z * (z * z) ^ (e / 2) = z ^ e := by
          rw [← sq, ← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        rw [← hpow_odd, Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast
        rw [hm.1, hm.2, ha1, ha2, hhalf.1, hhalf.2]
        push_cast
        exact ⟨by ring, by ring⟩

private lemma seqPModN_cast (t m k : ℕ) (hk : k < 8192) :
    (seqPModN t m k : ZMod m) = (seqP t k : ZMod m) := by
  rw [seqPModN, seqP_def]
  have hdiv : ((k : ℤ) / 2) = ((k / 2 : ℕ) : ℤ) := by omega
  have hmod : (k : ℤ) % 2 = 0 ↔ k % 2 = 0 := by omega
  have hbase : (((2 * t + 1, 2).1 : ZMod m) = ((pellUnit (t : ℤ)).re : ZMod m) ∧
      ((2 * t + 1, 2).2 : ZMod m) = ((pellUnit (t : ℤ)).im : ZMod m)) := by
    rw [re_pellUnit, im_pellUnit]
    push_cast
    exact ⟨rfl, rfl⟩
  have hpow := pairPowModNAux_cast t m 12 (2 * t + 1, 2) (pellUnit (t : ℤ)) (k / 2) (by omega)
    hbase
  have hp : ((pairPowModN (t * (t + 1)) m (2 * t + 1, 2) (k / 2)).1 : ZMod m) =
        ((pellUnitZPow (t : ℤ) (k / 2 : ℕ)).re : ZMod m) ∧
      ((pairPowModN (t * (t + 1)) m (2 * t + 1, 2) (k / 2)).2 : ZMod m) =
        ((pellUnitZPow (t : ℤ) (k / 2 : ℕ)).im : ZMod m) := by
    simpa only [pairPowModN, pellUnitZPow_natCast] using hpow
  rw [hdiv]
  by_cases hpar : k % 2 = 0
  · have hkZ : (k : ℤ) % 2 = 0 := hmod.mpr hpar
    simp only [hpar, hkZ, ↓reduceIte]
    exact hp.1
  · have hkZ : (k : ℤ) % 2 ≠ 0 := mt hmod.mp hpar
    simp only [hpar, hkZ, ↓reduceIte, ZMod.natCast_mod]
    push_cast
    rw [hp.1, hp.2]
    rfl

private def pairPowZAux (d : ℤ) (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := pairPowZAux d a n
    (p.1 * a.1 + d * p.2 * a.2, p.1 * a.2 + p.2 * a.1)

private lemma pairPowZAux_eq (t : ℤ) (n : ℕ) :
    pairPowZAux (t * (t + 1)) (2 * t + 1, 2) n =
      ((pellUnit t ^ n).re, (pellUnit t ^ n).im) := by
  induction n with
  | zero => simp [pairPowZAux]
  | succ n ih =>
    rw [pairPowZAux, ih, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, re_pellUnit, im_pellUnit]

private def seqPIntNat (t : ℤ) (m : ℕ) : ℤ :=
  let p := pairPowZAux (t * (t + 1)) (2 * t + 1, 2) m
  p.1 + t * p.2

private lemma seqPIntNat_eq (t : ℤ) (m : ℕ) :
    seqPIntNat t m = seqP t (2 * (m : ℤ) + 1) := by
  rw [seqPIntNat, pairPowZAux_eq, seqP_two_mul_add_one, pellUnitZPow_natCast]

private def jacobiStep (s : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  let a := s.1
  let b := s.2.1
  let flip := s.2.2
  if a % 4 = 0 then (a / 4, b, flip)
  else if a % 2 = 0 then (a / 2, b, xor (b % 8 = 3 ∨ b % 8 = 5) flip)
  else if a ≤ 1 ∨ b % a = 0 then s
  else (b % a, a, xor (a % 4 = 3 ∧ b % 4 = 3) flip)

private def jacobiStepN : ℕ → ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | 0, s => s
  | n + 1, s => jacobiStepN n (jacobiStep s)

private def jacobiStateVal (s : ℕ × ℕ × Bool) : ℤ :=
  if s.2.2 then -jacobiSym (s.1 : ℤ) s.2.1 else jacobiSym (s.1 : ℤ) s.2.1

private lemma jacobiStateVal_step {s : ℕ × ℕ × Bool}
    (ha : 0 < s.1) (hb1 : 1 < s.2.1) (hb2 : s.2.1 % 2 = 1) :
    jacobiStateVal (jacobiStep s) = jacobiStateVal s ∧
      0 < (jacobiStep s).1 ∧ 1 < (jacobiStep s).2.1 ∧ (jacobiStep s).2.1 % 2 = 1 := by
  rcases s with ⟨a, b, flip⟩
  dsimp only at ha hb1 hb2
  have hb_odd : Odd b := Nat.odd_iff.mpr hb2
  rw [jacobiStep]
  dsimp only
  by_cases ha4 : a % 4 = 0
  · simp only [ha4, ↓reduceIte]
    have hdiv_pos : 0 < a / 4 := Nat.div_pos (Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero ha4))
      (by decide)
    refine ⟨?_, hdiv_pos, hb1, hb2⟩
    have h4 : (4 : ℤ) * ((a / 4 : ℕ) : ℤ) = (a : ℤ) := by omega
    have hcop : IsCoprime (2 : ℤ) (b : ℤ) := ⟨((b + 1) / 2 : ℤ), -1, by omega⟩
    have h2sq : jacobiSym ((2 : ℕ) ^ 2 : ℤ) b = 1 := jacobiSym.sq_one' (by
      exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hcop)
    have hj4 : jacobiSym ((a / 4 : ℕ) : ℤ) b = jacobiSym (a : ℤ) b := by
      rw [← h4, show (4 : ℤ) = ((2 : ℕ) ^ 2 : ℤ) by norm_num, jacobiSym.mul_left, h2sq, one_mul]
    simp only [jacobiStateVal, hj4]
  · simp only [ha4, ↓reduceIte]
    by_cases ha2 : a % 2 = 0
    · simp only [ha2, ↓reduceIte]
      have hdiv_pos : 0 < a / 2 := Nat.div_pos (Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero ha2))
        (by decide)
      refine ⟨?_, hdiv_pos, hb1, hb2⟩
      have h2a : (2 : ℤ) * ((a / 2 : ℕ) : ℤ) = (a : ℤ) := by omega
      have hJ2 : jacobiSym 2 b = if b % 8 = 3 ∨ b % 8 = 5 then -1 else 1 := by
        have hb_mod2 : b % 2 ≠ 0 := by omega
        rw [jacobiSym.at_two hb_odd, ZMod.χ₈_nat_eq_if_mod_eight]
        have hmod8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
        rcases hmod8 with hm | hm | hm | hm
        · rw [hm]; simp [hb_mod2]
        · rw [hm]; simp [hb_mod2]
        · rw [hm]; simp [hb_mod2]
        · rw [hm]; simp [hb_mod2]
      have hj2 : jacobiSym (a : ℤ) b =
          (if b % 8 = 3 ∨ b % 8 = 5 then -1 else 1) * jacobiSym ((a / 2 : ℕ) : ℤ) b := by
        rw [← h2a, jacobiSym.mul_left, hJ2]
      simp only [jacobiStateVal, hj2]
      by_cases h8 : b % 8 = 3 ∨ b % 8 = 5 <;> cases flip <;> simp [h8]
    · simp only [ha2, ↓reduceIte]
      by_cases hstop : a ≤ 1 ∨ b % a = 0
      · simp only [hstop, ↓reduceIte]
        simp [ha, hb1, hb2]
      · simp only [hstop, ↓reduceIte]
        have ha_gt1 : 1 < a := by omega
        have ha_odd : a % 2 = 1 := by omega
        have hrem_pos : 0 < b % a := Nat.pos_of_ne_zero (by omega)
        refine ⟨?_, hrem_pos, ha_gt1, ha_odd⟩
        have hqr : jacobiSym (a : ℤ) b =
            (if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1) * jacobiSym ((b % a : ℕ) : ℤ) a := by
          have hswap := jacobiSym.quadratic_reciprocity_if ha_odd hb2
          have hmod_left : jacobiSym (b : ℤ) a = jacobiSym ((b % a : ℕ) : ℤ) a := by
            rw [jacobiSym.mod_left (b : ℤ) a, Int.natCast_emod]
          rw [hmod_left] at hswap
          by_cases h33 : a % 4 = 3 ∧ b % 4 = 3
          · simp only [h33, ↓reduceIte, and_self] at hswap ⊢
            linarith
          · simp only [h33, ↓reduceIte] at hswap ⊢
            linarith
        simp only [jacobiStateVal, hqr]
        by_cases h33 : a % 4 = 3 ∧ b % 4 = 3 <;> cases flip <;> simp [h33]

private lemma jacobiStateVal_stepN (n : ℕ) :
    ∀ s : ℕ × ℕ × Bool,
      0 < s.1 → 1 < s.2.1 → s.2.1 % 2 = 1 →
      jacobiStateVal (jacobiStepN n s) = jacobiStateVal s ∧
        0 < (jacobiStepN n s).1 ∧ 1 < (jacobiStepN n s).2.1 ∧ (jacobiStepN n s).2.1 % 2 = 1 := by
  induction n with
  | zero =>
    intro s ha hb1 hb2
    exact ⟨rfl, ha, hb1, hb2⟩
  | succ n ih =>
    intro s ha hb1 hb2
    obtain ⟨h1, h2, h3, h4⟩ := jacobiStateVal_step ha hb1 hb2
    obtain ⟨h5, h6, h7, h8⟩ := ih (jacobiStep s) h2 h3 h4
    exact ⟨h5.trans h1, h6, h7, h8⟩

private lemma jacobiSym_eq_one_of_step_chain {a b b_end : ℕ}
    (ha0 : 0 < a) (hb1 : 1 < b) (hb2 : b % 2 = 1)
    (hreach : ∃ n : ℕ, jacobiStepN n (a, b, false) = (1, b_end, false)) :
    jacobiSym (a : ℤ) b = 1 := by
  obtain ⟨n, hn⟩ := hreach
  have hval := (jacobiStateVal_stepN n (a, b, false) ha0 hb1 hb2).1
  rw [hn] at hval
  simp only [jacobiStateVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, jacobiSym.one_left]
    at hval
  exact hval.symm

/-- Counterexample ($d = 2, i = 2, t = 7$, $n = 841 = 1 + 840 \cdot 1$, $b = 21$) showing that
for both sign choices $p(x) = 32 x^2 \pm 8 x - 1$,
$\left(\frac{P_{841}(7)}{|p(P_{21}(7))|}\right) = +1$ rather than $-1$. -/
theorem even_i_d2_jacobi_eq_one :
    paramB 1 = 21 ∧
      jacobiSym (seqP 7 841) (32 * seqP 7 21 ^ 2 + 8 * seqP 7 21 - 1).natAbs = 1 ∧
      jacobiSym (seqP 7 841) (32 * seqP 7 21 ^ 2 - 8 * seqP 7 21 - 1).natAbs = 1 := by
  have hb : paramB 1 = 21 := by
    have hv1 : threeOrd 1 = 1 := by
      have h0 : padicValInt 3 1 = 0 := padicValInt.one
      rw [threeOrd_def, h0]
    have hD1 : paramD 1 = 8 := by
      rw [paramD_def, hv1]
      norm_num
    rw [paramB_def, hD1, hv1]
    norm_num
  have hP21 : seqP 7 21 = 565096933903349 := by
    have heq : seqPIntNat 7 10 = 565096933903349 := by decide
    simpa [seqPIntNat_eq] using heq
  refine ⟨hb, ?_, ?_⟩
  · rw [hP21]
    have hm_eq : (32 * (565096933903349 : ℤ) ^ 2 + 8 * 565096933903349 - 1).natAbs =
        10218705430622916151920220532423 := by decide
    rw [hm_eq]
    have hP841 : seqPModN 7 10218705430622916151920220532423 841 =
        5439343598403267400651020908180 := by decide
    have hmod_eq : (seqP 7 841 : ZMod 10218705430622916151920220532423) =
        ((5439343598403267400651020908180 : ℤ) : ZMod 10218705430622916151920220532423) := by
      have hc := seqPModN_cast 7 10218705430622916151920220532423 841 (by decide)
      rw [hP841] at hc
      exact hc.symm
    have hmod_int := (ZMod.intCast_eq_intCast_iff _ _ _).mp hmod_eq
    rw [jacobiSym.mod_left' hmod_int]
    refine jacobiSym_eq_one_of_step_chain (b_end := 7) (by decide) (by decide) (by decide)
      ⟨65, ?_⟩
    have hs1 : jacobiStepN 25
        (5439343598403267400651020908180, 10218705430622916151920220532423, false) =
        (282321096583960144493, 2409408659335143285547, true) := by decide
    have hs2 : jacobiStepN 25 (282321096583960144493, 2409408659335143285547, true) =
        (773174068, 1256042547, true) := by decide
    have hs3 : jacobiStepN 15 (773174068, 1256042547, true) = (1, 7, false) := by decide
    have hadd : ∀ a b s, jacobiStepN (a + b) s = jacobiStepN b (jacobiStepN a s) := by
      intro a b s
      induction a generalizing s with
      | zero => simp [jacobiStepN]
      | succ a ih => rw [Nat.add_right_comm, jacobiStepN, ih, jacobiStepN]
    rw [show (65 : ℕ) = 25 + 25 + 15 by rfl, hadd, hadd, hs1, hs2, hs3]
  · rw [hP21]
    have hm_eq : (32 * (565096933903349 : ℤ) ^ 2 - 8 * 565096933903349 - 1).natAbs =
        10218705430622907110369278078839 := by decide
    rw [hm_eq]
    have hP841 : seqPModN 7 10218705430622907110369278078839 841 =
        5439343598403254130301844489053 := by decide
    have hmod_eq : (seqP 7 841 : ZMod 10218705430622907110369278078839) =
        ((5439343598403254130301844489053 : ℤ) : ZMod 10218705430622907110369278078839) := by
      have hc := seqPModN_cast 7 10218705430622907110369278078839 841 (by decide)
      rw [hP841] at hc
      exact hc.symm
    have hmod_int := (ZMod.intCast_eq_intCast_iff _ _ _).mp hmod_eq
    rw [jacobiSym.mod_left' hmod_int]
    refine jacobiSym_eq_one_of_step_chain (b_end := 25) (by decide) (by decide) (by decide)
      ⟨57, ?_⟩
    have hs1 : jacobiStepN 25
        (5439343598403254130301844489053, 10218705430622907110369278078839, false) =
        (51963514503935113, 70793299663522835, false) := by decide
    have hs2 : jacobiStepN 25 (51963514503935113, 70793299663522835, false) =
        (2532, 14509, false) := by decide
    have hs3 : jacobiStepN 7 (2532, 14509, false) = (1, 25, false) := by decide
    have hadd : ∀ a b s, jacobiStepN (a + b) s = jacobiStepN b (jacobiStepN a s) := by
      intro a b s
      induction a generalizing s with
      | zero => simp [jacobiStepN]
      | succ a ih => rw [Nat.add_right_comm, jacobiStepN, ih, jacobiStepN]
    rw [show (57 : ℕ) = 25 + 25 + 7 by rfl, hadd, hadd, hs1, hs2, hs3]

/-- Counterexample ($d = 6, i = 2, t = 23$, $n = 841 = 1 + 840 \cdot 1$, $b = 21$) showing that
for both sign choices $p(x) = 96 x^2 \pm 24 x + 1$,
$\left(\frac{P_{841}(23)}{|p(P_{21}(23))|}\right) = +1$ rather than $-1$. -/
theorem even_i_d6_jacobi_eq_one :
    paramB 1 = 21 ∧
      jacobiSym (seqP 23 841) (96 * seqP 23 21 ^ 2 + 24 * seqP 23 21 + 1).natAbs = 1 ∧
      jacobiSym (seqP 23 841) (96 * seqP 23 21 ^ 2 - 24 * seqP 23 21 + 1).natAbs = 1 := by
  have hb : paramB 1 = 21 := by
    have hv1 : threeOrd 1 = 1 := by
      have h0 : padicValInt 3 1 = 0 := padicValInt.one
      rw [threeOrd_def, h0]
    have hD1 : paramD 1 = 8 := by
      rw [paramD_def, hv1]
      norm_num
    rw [paramB_def, hD1, hv1]
    norm_num
  have hP21 : seqP 23 21 = 53234193344386157493 := by
    have heq : seqPIntNat 23 10 = 53234193344386157493 := by decide
    simpa [seqPIntNat_eq] using heq
  refine ⟨hb, ?_, ?_⟩
  · rw [hP21]
    have hm_eq : (96 * (53234193344386157493 : ℤ) ^ 2 + 24 * 53234193344386157493 + 1).natAbs =
        272052416738638796893118430636431672104537 := by decide
    rw [hm_eq]
    have hP841 : seqPModN 23 272052416738638796893118430636431672104537 841 =
        144618299588147074574587978262482393789316 := by decide
    have hmod_eq : (seqP 23 841 : ZMod 272052416738638796893118430636431672104537) =
        ((144618299588147074574587978262482393789316 : ℤ) :
          ZMod 272052416738638796893118430636431672104537) := by
      have hc := seqPModN_cast 23 272052416738638796893118430636431672104537 841 (by decide)
      rw [hP841] at hc
      exact hc.symm
    have hmod_int := (ZMod.intCast_eq_intCast_iff _ _ _).mp hmod_eq
    rw [jacobiSym.mod_left' hmod_int]
    refine jacobiSym_eq_one_of_step_chain (b_end := 73) (by decide) (by decide) (by decide)
      ⟨82, ?_⟩
    have hs1 : jacobiStepN 25
        (144618299588147074574587978262482393789316,
          272052416738638796893118430636431672104537, false) =
        (1426471749635423634528840691023, 3393449264422446044482906224755, false) := by decide
    have hs2 : jacobiStepN 25
        (1426471749635423634528840691023, 3393449264422446044482906224755, false) =
        (58667863560404715, 13988445589273959031, true) := by decide
    have hs3 : jacobiStepN 25 (58667863560404715, 13988445589273959031, true) =
        (835, 2359, true) := by decide
    have hs4 : jacobiStepN 7 (835, 2359, true) = (1, 73, false) := by decide
    have hadd : ∀ a b s, jacobiStepN (a + b) s = jacobiStepN b (jacobiStepN a s) := by
      intro a b s
      induction a generalizing s with
      | zero => simp [jacobiStepN]
      | succ a ih => rw [Nat.add_right_comm, jacobiStepN, ih, jacobiStepN]
    rw [show (82 : ℕ) = 25 + 25 + 25 + 7 by rfl, hadd, hadd, hadd, hs1, hs2, hs3, hs4]
  · rw [hP21]
    have hm_eq : (96 * (53234193344386157493 : ℤ) ^ 2 - 24 * 53234193344386157493 + 1).natAbs =
        272052416738638796890563189355901136544873 := by decide
    rw [hm_eq]
    have hP841 : seqPModN 23 272052416738638796890563189355901136544873 841 =
        144618299588147074570728216052358003112283 := by decide
    have hmod_eq : (seqP 23 841 : ZMod 272052416738638796890563189355901136544873) =
        ((144618299588147074570728216052358003112283 : ℤ) :
          ZMod 272052416738638796890563189355901136544873) := by
      have hc := seqPModN_cast 23 272052416738638796890563189355901136544873 841 (by decide)
      rw [hP841] at hc
      exact hc.symm
    have hmod_int := (ZMod.intCast_eq_intCast_iff _ _ _).mp hmod_eq
    rw [jacobiSym.mod_left' hmod_int]
    refine jacobiSym_eq_one_of_step_chain (b_end := 11) (by decide) (by decide) (by decide)
      ⟨83, ?_⟩
    have hs1 : jacobiStepN 25
        (144618299588147074570728216052358003112283,
          272052416738638796890563189355901136544873, false) =
        (3626219826534963279591434524255, 77350463010403361382003029728431, true) := by decide
    have hs2 : jacobiStepN 25
        (3626219826534963279591434524255, 77350463010403361382003029728431, true) =
        (2510617298897494752, 4381901006407960859, false) := by decide
    have hs3 : jacobiStepN 25 (2510617298897494752, 4381901006407960859, false) =
        (39821, 756133, false) := by decide
    have hs4 : jacobiStepN 8 (39821, 756133, false) = (1, 11, false) := by decide
    have hadd : ∀ a b s, jacobiStepN (a + b) s = jacobiStepN b (jacobiStepN a s) := by
      intro a b s
      induction a generalizing s with
      | zero => simp [jacobiStepN]
      | succ a ih => rw [Nat.add_right_comm, jacobiStepN, ih, jacobiStepN]
    rw [show (83 : ℕ) = 25 + 25 + 25 + 8 by rfl, hadd, hadd, hadd, hs1, hs2, hs3, hs4]

end TableCounterexamples

section Conjecture31

/-- Fixed-$i$ instance of the Jacobi-symbol reciprocity conjecture for $t = 3 i^2 - 1$:
for every nonzero $s \in \mathbb{Z}$ (writing $n = 1 + 840 s$ and $b = \mathrm{paramB}(s)$),
$\left(\frac{P_n(t)}{2 i P_b(t) + 1}\right) = (-1)^{(i - 1) / 2}
\left(\frac{2 t Q_b(t) + 1}{2 i P_b(t) + 1}\right) = -1$. -/
def WalshConjecture31At (i : ℕ) : Prop :=
  ∀ {s : ℤ}, s ≠ 0 →
    let t : ℤ := 3 * (i : ℤ) ^ 2 - 1
    let b : ℤ := paramB s
    jacobiSym (seqP t (1 + 840 * s)) (2 * (i : ℤ) * seqP t b + 1).natAbs =
        (-1 : ℤ) ^ ((i - 1) / 2) *
          jacobiSym (2 * t * seqQ t b + 1) (2 * (i : ℤ) * seqP t b + 1).natAbs ∧
      (-1 : ℤ) ^ ((i - 1) / 2) *
          jacobiSym (2 * t * seqQ t b + 1) (2 * (i : ℤ) * seqP t b + 1).natAbs = -1

/-- Universal Jacobi-symbol reciprocity conjecture for the family $t = 3 i^2 - 1$:
`Papers.arxiv_2603_05809.WalshConjecture31At i` holds for every odd natural number $i \ge 1$. -/
def WalshConjecture31 : Prop :=
  ∀ i : ℕ, Odd i → WalshConjecture31At i

/-- Definitional unfolding of `Papers.arxiv_2603_05809.WalshConjecture31At`. -/
lemma walshConjecture31At_def (i : ℕ) :
    WalshConjecture31At i ↔
      ∀ {s : ℤ}, s ≠ 0 →
        let t : ℤ := 3 * (i : ℤ) ^ 2 - 1
        let b : ℤ := paramB s
        jacobiSym (seqP t (1 + 840 * s)) (2 * (i : ℤ) * seqP t b + 1).natAbs =
            (-1 : ℤ) ^ ((i - 1) / 2) *
              jacobiSym (2 * t * seqQ t b + 1) (2 * (i : ℤ) * seqP t b + 1).natAbs ∧
          (-1 : ℤ) ^ ((i - 1) / 2) *
              jacobiSym (2 * t * seqQ t b + 1) (2 * (i : ℤ) * seqP t b + 1).natAbs = -1 := by
  unfold WalshConjecture31At
  rfl

/-- Definitional unfolding of `Papers.arxiv_2603_05809.WalshConjecture31`. -/
lemma walshConjecture31_def :
    WalshConjecture31 ↔ ∀ i : ℕ, Odd i → WalshConjecture31At i := by
  unfold WalshConjecture31
  rfl

/-- Unconditional verification of the $i = 1$ ($t = 2$) base case
`Papers.arxiv_2603_05809.WalshConjecture31At 1`. -/
theorem walshConjecture31At_one : WalshConjecture31At 1 := by
  intro s hs
  have hJ : jacobiSym (seqP 2 (1 + 840 * s)) (2 * seqP 2 (paramB s) + 1).natAbs = -1 :=
    jacobiSym_seqP_one_add_840_mul hs
  dsimp only
  norm_num only
  rw [show (2 : ℤ) * seqP 2 (paramB s) = seqP 2 (paramB s) * 2 by ring] at hJ ⊢
  rw [hJ]
  have hb_odd : Odd (paramB s) := odd_paramB hs
  set b := paramB s
  set r : ℤ := (b - 1) / 2
  have hb_mod4 : b % 4 = 1 := paramB_emod_four hs
  have hr_even : Even r := ⟨(b - 1) / 4, by dsimp [r]; omega⟩
  have hb_eq : b = 2 * r + 1 := by dsimp [r]; omega
  have hr_ge1 : 1 ≤ r := by
    have := three_le_paramB s
    dsimp [r]
    omega
  have hPr_ge1 : 1 ≤ seqP 2 r := one_le_seqP (by omega) r
  have hQr_ge1 : 1 ≤ seqQ 2 r := one_le_seqQ (by omega) hr_ge1
  set M : ℤ := seqP 2 b * 2 + 1
  have hM_pos : 0 < M := by
    have := one_le_seqP (by omega : (1 : ℤ) ≤ 2) b
    dsimp [M]
    omega
  set N : ℕ := M.natAbs
  have hN_cast : (N : ℤ) = M := Int.natAbs_of_nonneg hM_pos.le
  have hPb_mod8 : seqP 2 b % 8 = 1 := seqP_two_odd_emod_eight hb_odd
  have hN_mod4 : N % 4 = 3 := by dsimp [M] at hM_pos hN_cast; omega
  have hPb_sq : seqP 2 b = (2 * seqP 2 r ^ 2 - 1) + 4 * seqP 2 r * seqQ 2 r := by
    rw [hb_eq]
    exact seqP_two_mul_add_one_sq hr_even
  have hQb_sq : seqQ 2 b = (2 * seqP 2 r ^ 2 - 1) + 6 * seqP 2 r * seqQ 2 r := by
    rw [hb_eq]
    exact seqQ_two_mul_add_one_sq hr_even
  have hM_expr : M = 4 * seqP 2 r ^ 2 + 8 * seqP 2 r * seqQ 2 r - 1 := by
    dsimp [M]
    rw [hPb_sq]
    ring
  have hNum_expr : 4 * seqQ 2 b + 1 = 8 * seqP 2 r ^ 2 + 24 * seqP 2 r * seqQ 2 r - 3 := by
    rw [hQb_sq]
    ring
  set K : ℤ := 8 * seqP 2 r * seqQ 2 r - 1
  have hK_pos : 0 < K := by dsimp [K]; nlinarith
  set K_nat : ℕ := K.natAbs
  have hK_cast : (K_nat : ℤ) = K := Int.natAbs_of_nonneg hK_pos.le
  have hK_nat_mod4 : K_nat % 4 = 3 := by dsimp [K] at hK_pos hK_cast; omega
  have hJ4Q : jacobiSym (4 * seqQ 2 b + 1) N = -1 := by
    have hstep4 : jacobiSym (4 * seqQ 2 b + 1) N = jacobiSym K N := by
      refine jacobiSym.mod_left' ?_
      rw [hN_cast]
      exact Int.modEq_iff_dvd.mpr ⟨-2, by rw [hNum_expr, hM_expr]; dsimp [K]; ring⟩
    have hstep5 : jacobiSym (K_nat : ℤ) N = -jacobiSym (N : ℤ) K_nat :=
      jacobiSym.quadratic_reciprocity_three_mod_four hK_nat_mod4 hN_mod4
    have hstep6 : jacobiSym (N : ℤ) K_nat = jacobiSym ((2 * seqP 2 r) ^ 2) K_nat := by
      refine jacobiSym.mod_left' ?_
      rw [hK_cast, hN_cast, hM_expr]
      exact Int.modEq_iff_dvd.mpr ⟨-1, by dsimp [K]; ring⟩
    have hcop : Int.gcd (2 * seqP 2 r) K_nat = 1 := by
      refine Int.isCoprime_iff_gcd_eq_one.mp ?_
      refine ⟨4 * seqQ 2 r, -1, ?_⟩
      rw [hK_cast]
      dsimp [K]
      ring
    have hsq1 : jacobiSym ((2 * seqP 2 r) ^ 2) K_nat = 1 := jacobiSym.sq_one' hcop
    rw [hstep4, ← hK_cast, hstep5, hstep6, hsq1]
  rw [one_mul]
  exact ⟨hJ4Q.symm, hJ4Q⟩

/-- Conditional elimination of $n \equiv 1 \pmod{840}$ ($n \ne 1$) for $t = 3 i^2 - 1$
assuming `Papers.arxiv_2603_05809.WalshConjecture31At i`. -/
theorem not_isSquare_seqP_one_mod_840_of_conj31 {i : ℕ}
    (hconj : WalshConjecture31At i) {n : ℤ} (hmod : n ≡ 1 [ZMOD 840]) (hne : n ≠ 1) :
    ¬ IsSquare (seqP (3 * (i : ℤ) ^ 2 - 1) n) := by
  obtain ⟨s, hs_eq⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    apply hne
    omega
  have hn_eq : n = 1 + 840 * s := by linear_combination hs_eq
  rw [hn_eq]
  obtain ⟨h1, h2⟩ := hconj hs0
  have hjac : jacobiSym (seqP (3 * (i : ℤ) ^ 2 - 1) (1 + 840 * s))
      (2 * (i : ℤ) * seqP (3 * (i : ℤ) ^ 2 - 1) (paramB s) + 1).natAbs = -1 := h1.trans h2
  have hnsq := ZMod.nonsquare_of_jacobiSym_eq_neg_one hjac
  rintro ⟨x, hx⟩
  apply hnsq
  refine ⟨(x : ZMod (2 * (i : ℤ) * seqP (3 * (i : ℤ) ^ 2 - 1) (paramB s) + 1).natAbs), ?_⟩
  rw [hx]
  push_cast
  ring

/-- Conditional elimination of $n \equiv -1 \pmod{840}$ ($n \ne -1$) for $t = 3 i^2 - 1$
assuming `Papers.arxiv_2603_05809.WalshConjecture31At i`. -/
theorem not_isSquare_seqP_neg_one_mod_840_of_conj31 {i : ℕ}
    (hconj : WalshConjecture31At i) {n : ℤ} (hmod : n ≡ -1 [ZMOD 840]) (hne : n ≠ -1) :
    ¬ IsSquare (seqP (3 * (i : ℤ) ^ 2 - 1) n) := by
  rw [← seqP_neg]
  have hmod' : -n ≡ 1 [ZMOD 840] := by simpa using hmod.neg
  exact not_isSquare_seqP_one_mod_840_of_conj31 hconj hmod' (by omega)

/-- Conditional quartic reduction: for $i \ge 1$ and $t = 3 i^2 - 1$, assuming
`Papers.arxiv_2603_05809.WalshConjecture31At i`, any positive integer solution $(x, y)$ to
$(t + 1) x^4 - t y^2 = 1$ whose Pell index $n$ satisfies $n \equiv \pm 1 \pmod{840}$ must be the
trivial solution $(x, y) = (1, 1)$ (corresponding to $n = 1$). -/
theorem quartic_eq_one_sol_of_conj31_of_modEq_pm_one {i : ℕ} (hi : 1 ≤ i)
    (hconj : WalshConjecture31At i) {x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : (3 * (i : ℤ) ^ 2) * x ^ 4 - (3 * (i : ℤ) ^ 2 - 1) * y ^ 2 = 1)
    (hmod_elim : ∀ n : ℕ, Odd n → seqP (3 * (i : ℤ) ^ 2 - 1) (n : ℤ) = x ^ 2 →
      (n : ℤ) ≡ 1 [ZMOD 840] ∨ (n : ℤ) ≡ -1 [ZMOD 840]) :
    x = 1 ∧ y = 1 := by
  have ht : (1 : ℤ) ≤ 3 * (i : ℤ) ^ 2 - 1 := by
    have : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi
    nlinarith
  have hquad : (3 * (i : ℤ) ^ 2 - 1 + 1) * (x ^ 2) ^ 2 -
      (3 * (i : ℤ) ^ 2 - 1) * y ^ 2 = 1 := by
    linear_combination hxy
  obtain ⟨m, hx2, hy_eq⟩ :=
    (pell_eq_one_pos_iff_exists_seq ht).mp ⟨by nlinarith, hy, hquad⟩
  let n : ℕ := 2 * m + 1
  have hn_odd : Odd n := ⟨m, rfl⟩
  have hx2' : seqP (3 * (i : ℤ) ^ 2 - 1) (n : ℤ) = x ^ 2 := by
    dsimp [n]
    exact hx2.symm
  have hsq : IsSquare (seqP (3 * (i : ℤ) ^ 2 - 1) (n : ℤ)) := ⟨x, by linear_combination hx2'⟩
  rcases hmod_elim n hn_odd hx2' with h1 | hneg1
  · have hn1 : (n : ℤ) = 1 := by
      by_contra hne
      exact not_isSquare_seqP_one_mod_840_of_conj31 hconj h1 hne hsq
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.cast_zero, mul_zero, zero_add, seqP_one, seqQ_one] at hx2 hy_eq
    exact ⟨by nlinarith, hy_eq⟩
  · exfalso
    exact not_isSquare_seqP_neg_one_mod_840_of_conj31 hconj hneg1 (by omega) hsq

/-- Unconditional joint-hypothesis non-vacuity witness at $i = 1$ ($t = 2$, Bumby's case)
verifying all hypotheses of
`Papers.arxiv_2603_05809.quartic_eq_one_sol_of_conj31_of_modEq_pm_one` (at $x = 1, y = 1$) as
well as `Papers.arxiv_2603_05809.not_isSquare_seqP_one_mod_840_of_conj31` (at $n = 841$). -/
theorem quartic_eq_one_sol_of_conj31_nonvacuous :
    (1 : ℕ) ≤ 1 ∧
      WalshConjecture31At 1 ∧
      (1 : ℤ) ≤ 1 ∧
      (1 : ℤ) ≤ 1 ∧
      (3 * ((1 : ℕ) : ℤ) ^ 2) * (1 : ℤ) ^ 4 -
        (3 * ((1 : ℕ) : ℤ) ^ 2 - 1) * (1 : ℤ) ^ 2 = 1 ∧
      (∀ n : ℕ, Odd n → seqP (3 * ((1 : ℕ) : ℤ) ^ 2 - 1) (n : ℤ) = (1 : ℤ) ^ 2 →
        (n : ℤ) ≡ 1 [ZMOD 840] ∨ (n : ℤ) ≡ -1 [ZMOD 840]) ∧
      ((841 : ℤ) ≡ 1 [ZMOD 840] ∧ (841 : ℤ) ≠ 1) := by
  refine ⟨le_rfl, walshConjecture31At_one, le_rfl, le_rfl, by norm_num, ?_, ?_⟩
  · intro n hn hsq
    have hn_odd : Odd (n : ℤ) := by
      rcases hn with ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
    have ht2 : (3 * ((1 : ℕ) : ℤ) ^ 2 - 1 : ℤ) = 2 := by norm_num
    have hIs : IsSquare (seqP 2 (n : ℤ)) := by
      refine ⟨1, ?_⟩
      rw [ht2] at hsq
      linarith
    rcases (seqP_two_eq_sq_iff_of_odd hn_odd).mp hIs with h1 | hneg1 | h3 | hneg3
    · left
      rw [h1]
    · omega
    · exfalso
      have hn3 : n = 3 := by omega
      subst hn3
      rw [ht2] at hsq
      simp at hsq
    · omega
  · exact ⟨by rw [Int.ModEq]; omega, by omega⟩

end Conjecture31

end Papers.arxiv_2603_05809
