module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Thejitha, S. N. Fathima, "Overcolored
   Partition Restricted by Parity of the Parts", arXiv:2603.01669 (v3),
   https://arxiv.org/abs/2603.01669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01669.GeneratingFunctions
public import Papers.arxiv_2603_01669.ThetaDissection

/-!
# Congruences Modulo $4$ and $8$ via $\phi$-Product Iteration

Formalizes Section 3 (`Proof of Theorem \ref{tmod4}-\ref{tmod8}`) of
`Paper_4.tex` (`arXiv:2603.01669v3`) on canonical carriers under
standard Lean axioms:

- Lemma 3.1 (`\label{cai}`): finite-step iteration and coefficientwise infinite product
  $\bar{A}_{r,s}(q) = \phi(q)^s \prod_{i=1}^\infty \phi(q^{2^i})^{(r+s) \cdot 2^{i-1}}$.
- Theorem 1.3 (`\label{tmod4}`) and Theorem 1.1 (`\label{dasm4}`): exact congruences modulo $4$
  for $\bar{a}_{r,s}(n)$ and $\bar{a}_r^*(n)$.
- Repaired Theorem 1.4 (`\label{tmod8}`) and repaired Theorem 1.2 (`\label{dasm8}`): the exact
  generating-function identities in $(\mathbb{Z}/8\mathbb{Z})⟦X⟧$ and the resulting additive
  congruences modulo $8$ summing over quadratic representations.

## Main declarations

- `Papers.«arxiv-2603.01669».overcoloredSeries_step`,
  `Papers.«arxiv-2603.01669».overcoloredSeries_eq_finite_prod`,
  `Papers.«arxiv-2603.01669».coeff_overcoloredSeries_eq_coeff_partial_prod`,
  `Papers.«arxiv-2603.01669».hasProd_overcoloredSeries_tail`,
  `Papers.«arxiv-2603.01669».overcoloredSeries_eq_tprod_phi`: Lemma 3.1 (`\label{cai}`).
- `Papers.«arxiv-2603.01669».overcoloredSeries_zmod4`,
  `Papers.«arxiv-2603.01669».overcoloredCount_mod4`,
  `Papers.«arxiv-2603.01669».evenOvercoloredCount_mod4`: Theorems 1.3 and 1.1 (`\label{tmod4}`,
  `\label{dasm4}`).
- `Papers.«arxiv-2603.01669».sqAddTwoSqRepCount`,
  `Papers.«arxiv-2603.01669».overcoloredSeries_zmod8`,
  `Papers.«arxiv-2603.01669».overcoloredCount_mod8`,
  `Papers.«arxiv-2603.01669».overcoloredSeries_zmod8_odd_even_sq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_mod8_odd_even_sq`,
  `Papers.«arxiv-2603.01669».evenOvercoloredCount_mod8`: repaired Theorems 1.4 and 1.2
  (`\label{tmod8}`, `\label{dasm8}`).

## Source correspondence

Corresponds to Section 3 and Theorems 1.1–1.4 of `Paper_4.tex`
(`arXiv:2603.01669v3`):
- `L302–318` (`\label{cai}`): `overcoloredSeries_step`, `overcoloredSeries_eq_finite_prod`,
  `overcoloredSeries_eq_tprod_phi`.
- `L184–194` (`\label{tmod4}`), `L320–334`: `overcoloredSeries_zmod4`, `overcoloredCount_mod4`.
- `L145–155` (`\label{dasm4}`): `evenOvercoloredCount_mod4`.
- `L195–208` (`\label{tmod8}`), `L337–355`: `overcoloredSeries_zmod8`,
  `overcoloredSeries_zmod8_odd_even_sq`, `overcoloredCount_mod8`,
  `overcoloredCount_mod8_odd_even_sq` (repaired).
- `L156–169` (`\label{dasm8}`): `evenOvercoloredCount_mod8` (repaired).

## Formalization notes

Cited Theorem 1.2 (`\label{dasm8}`, `L156–169`) writes overlapping quadratic conditions ($k^2$,
$2(2k)^2$, $2(2k-1)^2$, $4k^2$, and $k^2 + 2\ell^2$) as disjoint piecewise cases instead of
summing their contributions with representation multiplicity. In `v3`, Theorem 1.4 (`\label{tmod8}`,
`L195–208`) and its proof (`L337–355`, especially `L350–352`) were revised by splitting $n = k^2$
into odd squares $(2k-1)^2$ and even squares $(2k)^2$ ($k \ge 1$) with coefficients $2s$ and
$2(s + (r+s)(r+s+1))$; however, `L204` still omits the factor $s$ in printing $4(r+s)$ instead of
$4s(r+s)$ (which appears in `L352`), and the fifth case $n = k^2 + 2\ell^2$ ($k, \ell \ge 1$) still
overlaps the earlier forms and omits representation multiplicity (`sqAddTwoSqRepCount n`).
`overcoloredSeries_zmod8` and `overcoloredSeries_zmod8_odd_even_sq` formalize the exact modulo-$8$
series identity (`L350–352`), and `overcoloredCount_mod8`, `overcoloredCount_mod8_odd_even_sq`,
and `evenOvercoloredCount_mod8` state the repaired additive congruences modulo $8$.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### Private Helpers -/

private lemma ramanujanPhiPow_pow (R : Type*) [CommRing R] (z : ℤ) (k : ℕ) :
    ramanujanPhiPow R z ^ k = ramanujanPhiPow R (z * (k : ℤ)) := by
  rw [ramanujanPhiPow_def, ramanujanPhiPow_def, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    ← zpow_mul]

private lemma expand_congr_index {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) (f : R⟦X⟧) : expand a ha f = expand b hb f := by
  subst hab
  rfl

private lemma expand_one_add_C_mul {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) (c : R)
    (f : R⟦X⟧) : expand m hm (1 + C c * f) = 1 + C c * expand m hm f := by
  rw [map_add, map_one, map_mul, expand_C]

private lemma expand_one_add_two_C_mul {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) (a b : R)
    (f g : R⟦X⟧) :
    expand m hm (1 + C a * f + C b * g) = 1 + C a * expand m hm f + C b * expand m hm g := by
  rw [map_add, map_add, map_one, map_mul, map_mul, expand_C, expand_C]

private lemma expand_sub_one_dvd_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    X ^ m ∣ expand m hm f - 1 := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, hf]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0, sub_zero]
    refine coeff_expand_of_not_dvd m hm f fun hdvd ↦ ?_
    exact hd0 (Nat.eq_zero_of_dvd_of_lt hdvd hd)

private lemma coeff_mul_eq_left_of_X_pow_dvd {R : Type*} [CommRing R] {n : ℕ} {P T : R⟦X⟧}
    (hT : X ^ (n + 1) ∣ T - 1) : coeff n (P * T) = coeff n P := by
  obtain ⟨q, hq⟩ := hT
  have hT_eq : T = 1 + X ^ (n + 1) * q := by linear_combination hq
  rw [hT_eq, mul_add, mul_one, map_add]
  have hzero : coeff n (P * (X ^ (n + 1) * q)) = 0 := by
    rw [show P * (X ^ (n + 1) * q) = X ^ (n + 1) * (P * q) by ring, coeff_X_pow_mul']
    simp
  rw [hzero, add_zero]

private lemma prod_Ico_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∏ i ∈ Finset.Ico 1 (n + 1), f i) = ∏ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Ico_succ_top (by omega), Finset.prod_range_succ, ih]

/-! ### Lemma 3.1 (`\label{cai}`): Iterative $\phi$-Product Factorization -/

section LemmaThreeOne

/-- One-step $\phi$-product identity (`Paper_4.tex:315`):
$\bar{A}_{r,s}(q) = \phi(q)^s \phi(q^2)^{r-s} \bar{A}_{r,s}(q^2)^2$. -/
theorem overcoloredSeries_step (R : Type*) [CommRing R] (r s : ℕ) :
    overcoloredSeries R r s =
      ramanujanPhi R ^ s *
        expand 2 (NeZero.ne 2) (ramanujanPhiPow R ((r : ℤ) - s)) *
        expand 2 (NeZero.ne 2) (overcoloredSeries R r s ^ 2) := by
  rw [overcoloredSeries_eq_eulerPow, ← ramanujanPhiPow_natCast, ramanujanPhiPow_eq_eulerPow,
    expand_ramanujanPhiPow_eq_eulerPow, map_pow, map_mul, map_mul,
    expand_eulerPow, expand_eulerPow, expand_eulerPow]
  simp only [mul_pow, eulerPow_pow]
  rw [eulerPow_congr_index (mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)) (NeZero.ne 4)
      (by decide : 2 * 2 = 4),
    eulerPow_congr_index (mul_ne_zero (NeZero.ne 2) (NeZero.ne 4)) (NeZero.ne 8)
      (by decide : 2 * 4 = 8),
    eulerPow_congr_index (mul_ne_zero (NeZero.ne 2) one_ne_zero) (NeZero.ne 2)
      (by decide : 2 * 1 = 2)]
  have hre :
      (eulerPow R 2 (NeZero.ne 2) (5 * (s : ℤ)) *
          eulerPow R 1 one_ne_zero (-2 * (s : ℤ)) *
          eulerPow R 4 (NeZero.ne 4) (-2 * (s : ℤ))) *
        (eulerPow R 4 (NeZero.ne 4) (5 * ((r : ℤ) - s)) *
          eulerPow R 2 (NeZero.ne 2) (-2 * ((r : ℤ) - s)) *
          eulerPow R 8 (NeZero.ne 8) (-2 * ((r : ℤ) - s))) *
        (eulerPow R 4 (NeZero.ne 4) ((3 * (s : ℤ) - 2 * r) * ((2 : ℕ) : ℤ)) *
          eulerPow R 2 (NeZero.ne 2) ((-2 * (s : ℤ)) * ((2 : ℕ) : ℤ)) *
          eulerPow R 8 (NeZero.ne 8) (((r : ℤ) - s) * ((2 : ℕ) : ℤ))) =
      (eulerPow R 2 (NeZero.ne 2) (5 * (s : ℤ)) *
          eulerPow R 2 (NeZero.ne 2) (-2 * ((r : ℤ) - s)) *
          eulerPow R 2 (NeZero.ne 2) ((-2 * (s : ℤ)) * ((2 : ℕ) : ℤ))) *
        eulerPow R 1 one_ne_zero (-2 * (s : ℤ)) *
        (eulerPow R 4 (NeZero.ne 4) (-2 * (s : ℤ)) *
          eulerPow R 4 (NeZero.ne 4) (5 * ((r : ℤ) - s)) *
          eulerPow R 4 (NeZero.ne 4) ((3 * (s : ℤ) - 2 * r) * ((2 : ℕ) : ℤ))) *
        (eulerPow R 8 (NeZero.ne 8) (-2 * ((r : ℤ) - s)) *
          eulerPow R 8 (NeZero.ne 8) (((r : ℤ) - s) * ((2 : ℕ) : ℤ))) := by
    ring
  rw [hre]
  simp only [← eulerPow_add]
  have h2 : 5 * (s : ℤ) + -2 * ((r : ℤ) - s) + (-2 * (s : ℤ)) * ((2 : ℕ) : ℤ) =
      3 * (s : ℤ) - 2 * r := by
    push_cast; ring
  have h4 : -2 * (s : ℤ) + 5 * ((r : ℤ) - s) + (3 * (s : ℤ) - 2 * r) * ((2 : ℕ) : ℤ) =
      (r : ℤ) - s := by
    push_cast; ring
  have h8 : -2 * ((r : ℤ) - s) + ((r : ℤ) - s) * ((2 : ℕ) : ℤ) = 0 := by
    push_cast; ring
  rw [h2, h4, h8, eulerPow_zero, mul_one]

/-- Finite $K$-step iteration of `overcoloredSeries_step` (`\label{cai}`): for `1 ≤ K`,
$\bar{A}_{r,s}(q) = \phi(q)^s \bigl(\prod_{i=1}^{K-1} \phi(q^{2^i})^{(r+s)2^{i-1}}\bigr)
\phi(q^{2^K})^{(r-s)2^{K-1}} \bar{A}_{r,s}(q^{2^K})^{2^K}$. -/
theorem overcoloredSeries_eq_finite_prod (R : Type*) [CommRing R] (r s K : ℕ) (hK : 1 ≤ K) :
    overcoloredSeries R r s =
      ramanujanPhi R ^ s *
        (∏ i ∈ Finset.Ico 1 K,
          expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
            (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) *
        expand (2 ^ K) (pow_ne_zero K (NeZero.ne 2))
          (ramanujanPhiPow R (((r : ℤ) - s) * (2 ^ (K - 1) : ℕ))) *
        expand (2 ^ K) (pow_ne_zero K (NeZero.ne 2))
          (overcoloredSeries R r s ^ (2 ^ K)) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one, pow_one, Nat.sub_self, pow_zero,
      Nat.cast_one]
    exact overcoloredSeries_step R r s
  | succ K hK ih =>
    have hpowK : 2 ^ K ≠ 0 := pow_ne_zero K (NeZero.ne 2)
    have hpowK1 : 2 ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) (NeZero.ne 2)
    have h2K1 : 2 ^ K * 2 = 2 ^ (K + 1) := by ring
    set P := ∏ i ∈ Finset.Ico 1 K,
      expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
        (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))
    have hstep_exp :
        expand (2 ^ K) hpowK (overcoloredSeries R r s ^ (2 ^ K)) =
          expand (2 ^ K) hpowK (ramanujanPhiPow R ((s : ℤ) * (2 ^ K : ℕ))) *
            expand (2 ^ (K + 1)) hpowK1
              (ramanujanPhiPow R (((r : ℤ) - s) * (2 ^ K : ℕ))) *
            expand (2 ^ (K + 1)) hpowK1
              (overcoloredSeries R r s ^ (2 ^ (K + 1))) := by
      rw [map_pow]
      conv_lhs => rw [overcoloredSeries_step R r s]
      simp only [map_mul, mul_pow, ← map_pow]
      rw [← pow_mul, ← ramanujanPhiPow_natCast, Nat.cast_mul, ramanujanPhiPow_pow, ← pow_mul,
        ← pow_succ', ← expand_mul, ← expand_mul,
        expand_congr_index (mul_ne_zero hpowK (NeZero.ne 2)) hpowK1 h2K1,
        expand_congr_index (mul_ne_zero hpowK (NeZero.ne 2)) hpowK1 h2K1]
    have hmerge :
        expand (2 ^ K) hpowK (ramanujanPhiPow R (((r : ℤ) - s) * (2 ^ (K - 1) : ℕ))) *
          expand (2 ^ K) hpowK (ramanujanPhiPow R ((s : ℤ) * (2 ^ K : ℕ))) =
          expand (2 ^ K) hpowK (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (K - 1) : ℕ))) := by
      rw [← map_mul, ← ramanujanPhiPow_add]
      congr 2
      have h2K : (2 ^ K : ℕ) = 2 * 2 ^ (K - 1) := by
        cases K with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [h2K]
      push_cast
      ring
    have hprod_succ :
        (∏ i ∈ Finset.Ico 1 (K + 1),
          expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
            (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) =
          P * expand (2 ^ K) hpowK (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (K - 1) : ℕ))) :=
      Finset.prod_Ico_succ_top hK _
    conv_lhs => rw [ih, hstep_exp]
    rw [show ∀ a b c d e f : R⟦X⟧, (a * b * c) * (d * e * f) = a * (b * (c * d)) * e * f by
      intros; ring]
    rw [hmerge, ← hprod_succ, Nat.add_sub_cancel]

/-- Coefficient stabilization for the iterative $\phi$-product factorization: for `1 ≤ K` and
`n < 2 ^ K`, the coefficient of $q^n$ in $\bar{A}_{r,s}(q)$ equals that of the $K$-step partial
product. -/
theorem coeff_overcoloredSeries_eq_coeff_partial_prod (R : Type*) [CommRing R] (r s K n : ℕ)
    (hK : 1 ≤ K) (hn : n < 2 ^ K) :
    coeff n (overcoloredSeries R r s) =
      coeff n (ramanujanPhi R ^ s *
        ∏ i ∈ Finset.Ico 1 K,
          expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
            (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) := by
  have hK0 : 2 ^ K ≠ 0 := pow_ne_zero K (NeZero.ne 2)
  have hd1 : X ^ (n + 1) ∣
      expand (2 ^ K) hK0 (ramanujanPhiPow R (((r : ℤ) - s) * (2 ^ (K - 1) : ℕ))) - 1 :=
    (pow_dvd_pow (X : R⟦X⟧) hn).trans
      (expand_sub_one_dvd_X_pow hK0 (constantCoeff_ramanujanPhiPow R _))
  have hd2 : X ^ (n + 1) ∣
      expand (2 ^ K) hK0 (overcoloredSeries R r s ^ (2 ^ K)) - 1 :=
    (pow_dvd_pow (X : R⟦X⟧) hn).trans
      (expand_sub_one_dvd_X_pow hK0 (by simp))
  conv_lhs => rw [overcoloredSeries_eq_finite_prod R r s K hK]
  rw [coeff_mul_eq_left_of_X_pow_dvd hd2, coeff_mul_eq_left_of_X_pow_dvd hd1]

/-- Convergence of the infinite $\phi$-product tail in `PowerSeries.WithPiTopology`
(`\label{cai}`). -/
theorem hasProd_overcoloredSeries_tail (R : Type*) [CommRing R] [TopologicalSpace R]
    (r s : ℕ) :
    let _ : TopologicalSpace R⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace R;
    HasProd
      (fun i : ℕ ↦
        expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2))
          (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ i : ℕ))))
      (overcoloredSeries R r s * ramanujanPhiPow R (-(s : ℤ))) := by
  let _ : TopologicalSpace R⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace R
  let g : ℕ → R⟦X⟧ := fun i ↦
    expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2))
      (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ i : ℕ)))
  have hF : ∀ n i, i ∉ Finset.range n → X ^ (n + 1) ∣ g i - 1 := by
    intro n i hi
    have hni : n ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    have h1 : i + 1 < 2 ^ (i + 1) := Nat.lt_pow_self Nat.one_lt_two
    exact (pow_dvd_pow (X : R⟦X⟧) (by omega)).trans
      (expand_sub_one_dvd_X_pow _ (constantCoeff_ramanujanPhiPow R _))
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range n) hF
  have heq : PowerSeries.mk (fun n ↦ coeff n (∏ i ∈ Finset.range n, g i)) =
      overcoloredSeries R r s * ramanujanPhiPow R (-(s : ℤ)) := by
    ext n
    rw [coeff_mk]
    have hpr : (∏ i ∈ Finset.Ico 1 (n + 1),
        expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
          (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) =
        ∏ i ∈ Finset.range n, g i := by
      rw [prod_Ico_one_eq_prod_range]; rfl
    have hmul : overcoloredSeries R r s * ramanujanPhiPow R (-(s : ℤ)) =
        (ramanujanPhi R ^ s * ∏ i ∈ Finset.range n, g i) * ramanujanPhiPow R (-(s : ℤ)) +
        (overcoloredSeries R r s - ramanujanPhi R ^ s * ∏ i ∈ Finset.range n, g i) *
          ramanujanPhiPow R (-(s : ℤ)) := by ring
    have hcoeff_zero : coeff n ((overcoloredSeries R r s -
        ramanujanPhi R ^ s * ∏ i ∈ Finset.range n, g i) * ramanujanPhiPow R (-(s : ℤ))) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hpq_le : pq.1 ≤ n := by rw [Finset.mem_antidiagonal] at hpq; omega
      have hpq_lt : pq.1 < 2 ^ (n + 1) :=
        lt_of_le_of_lt hpq_le (lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self Nat.one_lt_two))
      rw [map_sub, coeff_overcoloredSeries_eq_coeff_partial_prod R r s (n + 1) pq.1
        (by omega) hpq_lt, hpr, sub_self, zero_mul]
    have hcancel : (ramanujanPhi R ^ s * ∏ i ∈ Finset.range n, g i) *
        ramanujanPhiPow R (-(s : ℤ)) = ∏ i ∈ Finset.range n, g i := by
      rw [← ramanujanPhiPow_natCast, mul_right_comm, ramanujanPhiPow_mul_neg_cancel, one_mul]
    rw [hmul, map_add, hcoeff_zero, add_zero, hcancel]
  rwa [heq] at hp

/-- Infinite $\phi$-product identity (`\label{cai}`) in `PowerSeries.WithPiTopology`:
$\bar{A}_{r,s}(q) = \phi(q)^s \prod_{i=0}^\infty \phi(q^{2^{i+1}})^{(r+s)2^i}$. -/
theorem overcoloredSeries_eq_tprod_phi (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r s : ℕ) :
    let _ : TopologicalSpace R⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace R;
    overcoloredSeries R r s =
      ramanujanPhi R ^ s *
        ∏' i : ℕ,
          expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2))
            (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ i : ℕ))) := by
  dsimp only
  let _ : TopologicalSpace R⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace R
  have : T2Space R⟦X⟧ := WithPiTopology.instT2Space R
  have htprod : ∏' i : ℕ,
      expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2))
        (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ i : ℕ))) =
      overcoloredSeries R r s * ramanujanPhiPow R (-(s : ℤ)) :=
    (hasProd_overcoloredSeries_tail R r s).tprod_eq
  rw [htprod, ← ramanujanPhiPow_natCast, mul_left_comm, ramanujanPhiPow_mul_neg_cancel, mul_one]

end LemmaThreeOne

/-! ### Theorems 1.3 (`\label{tmod4}`) and 1.1 (`\label{dasm4}`): Congruences Modulo $4$ -/

section ModFour

private lemma exists_int_sq_iff_nat_sqrt {n : ℕ} :
    (∃ k : ℤ, (n : ℤ) = k ^ 2) ↔ Nat.sqrt n ^ 2 = n := by
  constructor
  · rintro ⟨k, hk⟩
    have hn : n = k.natAbs ^ 2 := by zify; simpa [sq_abs] using hk
    rw [hn, Nat.sqrt_eq']
  · intro h
    exact ⟨(Nat.sqrt n : ℤ), by exact_mod_cast h.symm⟩

private lemma coeff_phiTail_of_exists_sq (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n)
    (hsq : ∃ k : ℤ, (n : ℤ) = k ^ 2) :
    coeff n (phiTail R) = 1 := by
  rw [coeff_phiTail, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd (exists_int_sq_iff_nat_sqrt.mp hsq) h]

private lemma coeff_phiTail_of_not_exists_sq (R : Type*) [Semiring R] {n : ℕ}
    (hnsq : ¬ ∃ k : ℤ, (n : ℤ) = k ^ 2) :
    coeff n (phiTail R) = 0 := by
  rw [coeff_phiTail]
  split_ifs with h0 hsq
  · rfl
  · exact absurd (exists_int_sq_iff_nat_sqrt.mpr hsq) hnsq
  · rfl

private lemma exists_mul_sq_iff_dvd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∃ k : ℤ, (n : ℤ) = (m : ℤ) * k ^ 2) ↔
      m ∣ n ∧ 1 ≤ n / m ∧ Nat.sqrt (n / m) ^ 2 = n / m := by
  constructor
  · rintro ⟨k, hk⟩
    have hnat : n = m * k.natAbs ^ 2 := by zify; simpa [sq_abs] using hk
    have hdiv : n / m = k.natAbs ^ 2 := by rw [hnat, Nat.mul_div_cancel_left _ hm]
    have hpos : 1 ≤ n / m := by
      by_contra hlt
      have h0 : n / m = 0 := by omega
      rw [h0] at hdiv
      have hk0 : k.natAbs = 0 := by nlinarith
      simp [hk0] at hnat
      omega
    exact ⟨⟨k.natAbs ^ 2, hnat⟩, hpos, by rw [hdiv, Nat.sqrt_eq']⟩
  · rintro ⟨⟨q, rfl⟩, _, hsq⟩
    rw [Nat.mul_div_cancel_left q hm] at hsq
    exact ⟨(Nat.sqrt q : ℤ), by exact_mod_cast (by rw [hsq] : m * q = m * Nat.sqrt q ^ 2)⟩

private lemma coeff_expand_phiTail_of_exists (R : Type*) [CommRing R] {m n : ℕ} (hm : m ≠ 0)
    (hn : 1 ≤ n) (hsq : ∃ k : ℤ, (n : ℤ) = (m : ℤ) * k ^ 2) :
    coeff n (expand m hm (phiTail R)) = 1 := by
  obtain ⟨⟨q, rfl⟩, hpos, hnsq⟩ := (exists_mul_sq_iff_dvd (Nat.pos_of_ne_zero hm) hn).mp hsq
  rw [coeff_expand_mul, coeff_phiTail_of_exists_sq R (by
    rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hm)] at hpos; exact hpos)]
  rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hm)] at hnsq
  exact ⟨(Nat.sqrt q : ℤ), by exact_mod_cast hnsq.symm⟩

private lemma coeff_expand_phiTail_of_not_exists (R : Type*) [CommRing R] {m n : ℕ} (hm : m ≠ 0)
    (hnsq : ¬ ∃ k : ℤ, (n : ℤ) = (m : ℤ) * k ^ 2) :
    coeff n (expand m hm (phiTail R)) = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
      ← coeff_zero_eq_constantCoeff_apply, coeff_phiTail]
    simp
  · by_cases hdvd : m ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      rw [coeff_expand_mul]
      refine coeff_phiTail_of_not_exists_sq R fun ⟨k, hk⟩ ↦ hnsq ⟨k, ?_⟩
      push_cast; rw [← hk]
    · exact coeff_expand_of_not_dvd m hm (phiTail R) hdvd

private lemma ramanujanPhi_pow_zmod4 (t : ℕ) :
    ramanujanPhi (ZMod 4) ^ t = 1 + C ((2 * t : ℕ) : ZMod 4) * phiTail (ZMod 4) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, ramanujanPhi_eq_one_add_two_mul_phiTail]
    have h4 : C ((2 * t : ℕ) : ZMod 4) * C (2 : ZMod 4) = 0 := by
      have hz : ((2 * t : ℕ) : ZMod 4) * ((2 : ℕ) : ZMod 4) = 0 := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact ⟨t, by ring⟩
      simpa [← map_mul] using congrArg C hz
    have hadd : C ((2 * t : ℕ) : ZMod 4) + C (2 : ZMod 4) =
        C ((2 * (t + 1) : ℕ) : ZMod 4) := by
      rw [← map_add]; congr 1; push_cast; ring
    linear_combination phiTail (ZMod 4) ^ 2 * h4 + phiTail (ZMod 4) * hadd

/-- Generating-function identity in `(ZMod 4)⟦X⟧` (`Paper_4.tex:331`):
$\bar{A}_{r,s}(q) \equiv 1 + 2 s \sum_{n \ge 1} q^{n^2} +
2(r+s) \sum_{n \ge 1} q^{2n^2} \pmod 4$. -/
theorem overcoloredSeries_zmod4 (r s : ℕ) :
    overcoloredSeries (ZMod 4) r s =
      1 + C ((2 * s : ℕ) : ZMod 4) * phiTail (ZMod 4) +
        C ((2 * (r + s) : ℕ) : ZMod 4) * expand 2 (NeZero.ne 2) (phiTail (ZMod 4)) := by
  ext n
  have hnlt : n < 2 ^ (n + 2) :=
    lt_trans (Nat.lt_succ_self n)
      (lt_trans (Nat.lt_pow_self Nat.one_lt_two) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  rw [coeff_overcoloredSeries_eq_coeff_partial_prod (ZMod 4) r s (n + 2) n (by omega) hnlt]
  have hprod : (∏ i ∈ Finset.Ico 1 (n + 2),
      expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
        (ramanujanPhiPow (ZMod 4) (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) =
      expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4) ^ (r + s)) := by
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < n + 2)]
    have htail : (∏ i ∈ Finset.Ico 2 (n + 2),
        expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
          (ramanujanPhiPow (ZMod 4) (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hpow : (2 ^ (i - 1) : ℕ) = 2 ^ (i - 2) * 2 ^ 1 := by
        rw [← pow_add, show i - 2 + 1 = i - 1 by omega]
      rw [show ((r : ℤ) + s) * (2 ^ (i - 1) : ℕ) =
        (((r : ℤ) + s) * (2 ^ (i - 2) : ℕ)) * (2 ^ 1 : ℕ) by rw [hpow, Nat.cast_mul, mul_assoc]]
      exact expand_ramanujanPhiPow_mul_two_pow_zmod 1 (2 ^ i) _ _
    rw [htail, mul_one, expand_congr_index _ (NeZero.ne 2) (pow_one 2),
      Nat.sub_self, pow_zero, Nat.cast_one, mul_one, ← Nat.cast_add, ramanujanPhiPow_natCast]
  rw [hprod]
  congr 1
  rw [ramanujanPhi_pow_zmod4 s, ramanujanPhi_pow_zmod4 (r + s), expand_one_add_C_mul]
  have hcross : C ((2 * s : ℕ) : ZMod 4) * C ((2 * (r + s) : ℕ) : ZMod 4) = 0 := by
    have hz : ((2 * s : ℕ) : ZMod 4) * ((2 * (r + s) : ℕ) : ZMod 4) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨s * (r + s), by ring⟩
    rw [← map_mul, hz, map_zero]
  have hmul : (1 + C ((2 * s : ℕ) : ZMod 4) * phiTail (ZMod 4)) *
      (1 + C ((2 * (r + s) : ℕ) : ZMod 4) * expand 2 (NeZero.ne 2) (phiTail (ZMod 4))) =
      1 + C ((2 * s : ℕ) : ZMod 4) * phiTail (ZMod 4) +
        C ((2 * (r + s) : ℕ) : ZMod 4) * expand 2 (NeZero.ne 2) (phiTail (ZMod 4)) := by
    linear_combination (phiTail (ZMod 4) * expand 2 (NeZero.ne 2) (phiTail (ZMod 4))) * hcross
  rw [hmul]

private lemma sq_ne_two_mul_sq_nat : ∀ a b : ℕ, 1 ≤ a → a ^ 2 ≠ 2 * b ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha heq
    obtain ⟨c, rfl⟩ : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨b ^ 2, heq⟩
    have hbc : b ^ 2 = 2 * c ^ 2 := by linarith
    exact ih b (by nlinarith) c (by nlinarith) hbc

/-- For `1 ≤ n`, $n$ cannot be both a square $k^2$ and twice a square $2 k^2$. -/
theorem sq_ne_two_mul_sq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((∃ k : ℤ, (n : ℤ) = k ^ 2) ∧ (∃ k : ℤ, (n : ℤ) = 2 * k ^ 2)) := by
  rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have h1 : n = k₁.natAbs ^ 2 := by zify; simpa [sq_abs] using hk₁
  have h2 : n = 2 * k₂.natAbs ^ 2 := by zify; simpa [sq_abs] using hk₂
  have ha1 : 1 ≤ k₁.natAbs := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at h1; omega
  exact sq_ne_two_mul_sq_nat k₁.natAbs k₂.natAbs ha1 (h1.symm.trans h2)

/-- Congruence modulo $4$ (`\label{tmod4}`) for $\bar{a}_{r,s}(n)$ ($n \ge 1$). -/
theorem overcoloredCount_mod4 {r s n : ℕ} (hn : 1 ≤ n) :
    ((∃ k : ℤ, (n : ℤ) = k ^ 2) → (overcoloredCount r s n : ℤ) ≡ 2 * s [ZMOD 4]) ∧
      ((∃ k : ℤ, (n : ℤ) = 2 * k ^ 2) → (overcoloredCount r s n : ℤ) ≡ 2 * (r + s) [ZMOD 4]) ∧
      ((¬ ∃ k : ℤ, (n : ℤ) = k ^ 2) → (¬ ∃ k : ℤ, (n : ℤ) = 2 * k ^ 2) →
        (overcoloredCount r s n : ℤ) ≡ 0 [ZMOD 4]) := by
  have hcoeff := congrArg (coeff n) (overcoloredSeries_zmod4 r s)
  rw [coeff_overcoloredSeries, map_add, map_add, coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
    coeff_C_mul, coeff_C_mul] at hcoeff
  simp only [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  refine ⟨fun hsq ↦ ?_, fun h2sq ↦ ?_, fun hnsq hn2sq ↦ ?_⟩
  · have hn2 : ¬ ∃ k : ℤ, (n : ℤ) = 2 * k ^ 2 :=
      fun h2 ↦ sq_ne_two_mul_sq_of_pos hn ⟨hsq, h2⟩
    rw [coeff_phiTail_of_exists_sq (ZMod 4) hn hsq,
      coeff_expand_phiTail_of_not_exists (ZMod 4) (NeZero.ne 2) hn2,
      mul_one, mul_zero, add_zero] at hcoeff
    push_cast at hcoeff ⊢; exact hcoeff
  · have hnsq : ¬ ∃ k : ℤ, (n : ℤ) = k ^ 2 :=
      fun h1 ↦ sq_ne_two_mul_sq_of_pos hn ⟨h1, h2sq⟩
    rw [coeff_phiTail_of_not_exists_sq (ZMod 4) hnsq,
      coeff_expand_phiTail_of_exists (ZMod 4) (NeZero.ne 2) hn (by simpa using h2sq),
      mul_zero, mul_one, zero_add] at hcoeff
    push_cast at hcoeff ⊢; exact hcoeff
  · rw [coeff_phiTail_of_not_exists_sq (ZMod 4) hnsq,
      coeff_expand_phiTail_of_not_exists (ZMod 4) (NeZero.ne 2) (by simpa using hn2sq),
      mul_zero, mul_zero, add_zero] at hcoeff
    push_cast at hcoeff ⊢; exact hcoeff

/-- Congruence modulo $4$ (`\label{dasm4}`) for $\bar{a}_r^*(n)$ ($n \ge 1$). -/
theorem evenOvercoloredCount_mod4 {r n : ℕ} (hn : 1 ≤ n) :
    ((∃ k : ℤ, (n : ℤ) = k ^ 2) → (evenOvercoloredCount r n : ℤ) ≡ 2 [ZMOD 4]) ∧
      ((∃ k : ℤ, (n : ℤ) = 2 * k ^ 2) → (evenOvercoloredCount r n : ℤ) ≡ 2 * (r + 1) [ZMOD 4]) ∧
      ((¬ ∃ k : ℤ, (n : ℤ) = k ^ 2) → (¬ ∃ k : ℤ, (n : ℤ) = 2 * k ^ 2) →
        (evenOvercoloredCount r n : ℤ) ≡ 0 [ZMOD 4]) := by
  simpa only [evenOvercoloredCount_apply, Nat.cast_one, mul_one] using
    overcoloredCount_mod4 (r := r) (s := 1) hn

end ModFour

/-! ### Repaired Theorems 1.4 (`\label{tmod8}`) and 1.2 (`\label{dasm8}`) Modulo $8$ -/

section ModEight

/-- Number of representations $n = a^2 + 2 b^2$ with positive integers $a, b \ge 1$. -/
def sqAddTwoSqRepCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = n)).card

theorem sqAddTwoSqRepCount_def (n : ℕ) :
    sqAddTwoSqRepCount n =
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = n)).card := by
  rfl

theorem sqAddTwoSqRepCount_eq_zero_iff (n : ℕ) :
    sqAddTwoSqRepCount n = 0 ↔ ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ^ 2 + 2 * b ^ 2 = n := by
  simp only [sqAddTwoSqRepCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro h ⟨a, b, ha, hb, hab⟩
    exact h (a, b) ⟨⟨⟨ha, by nlinarith⟩, ⟨hb, by nlinarith⟩⟩, hab⟩
  · rintro h ⟨a, b⟩ ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hab⟩
    exact h ⟨a, b, ha, hb, hab⟩

/-- Coefficient of $q^n$ in `phiTail R * expand 2 _ (phiTail R)` equals `sqAddTwoSqRepCount n`. -/
theorem coeff_phiTail_mul_expand_two_eq (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (phiTail R * expand 2 (NeZero.ne 2) (phiTail R)) = (sqAddTwoSqRepCount n : R) := by
  classical
  rw [coeff_mul, sqAddTwoSqRepCount_def, Finset.card_eq_sum_ones, Nat.cast_sum]
  let A := Finset.antidiagonal n
  have hsumA :
      (∑ x ∈ A, coeff x.1 (phiTail R) * coeff x.2 (expand 2 (NeZero.ne 2) (phiTail R))) =
        ∑ x ∈ A.filter (fun x ↦
          (∃ a : ℤ, (x.1 : ℤ) = a ^ 2) ∧ (∃ b : ℤ, (x.2 : ℤ) = 2 * b ^ 2) ∧
            1 ≤ x.1 ∧ 1 ≤ x.2),
          coeff x.1 (phiTail R) * coeff x.2 (expand 2 (NeZero.ne 2) (phiTail R)) := by
    symm
    refine Finset.sum_filter_of_ne fun x _ hne ↦ ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hnsq
      rw [coeff_phiTail_of_not_exists_sq R hnsq, zero_mul] at hne
      exact hne rfl
    · by_contra hn2sq
      rw [coeff_expand_phiTail_of_not_exists R (NeZero.ne 2) (by simpa using hn2sq),
        mul_zero] at hne
      exact hne rfl
    · by_contra hx0
      have h0 : x.1 = 0 := by omega
      rw [h0, coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
        coeff_phiTail] at hne
      simp at hne
    · by_contra hx0
      have h0 : x.2 = 0 := by omega
      rw [h0, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
        ← coeff_zero_eq_constantCoeff_apply, coeff_phiTail] at hne
      simp at hne
  rw [hsumA]
  symm
  refine Finset.sum_nbij (fun p ↦ (p.1 ^ 2, 2 * p.2 ^ 2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    refine ⟨hp.2, ⟨(p.1 : ℤ), by push_cast; rfl⟩, ⟨(p.2 : ℤ), by push_cast; rfl⟩,
      Nat.one_le_pow 2 p.1 hp.1.1.1, ?_⟩
    have := Nat.one_le_pow 2 p.2 hp.1.2.1; omega
  · intro p₁ _ p₂ _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h1)
      (Nat.pow_left_injective (by decide : 2 ≠ 0)
        (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2))
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨hsum, ⟨a, ha⟩, ⟨b, hb⟩, hx1, hx2⟩ := hx
    dsimp only [A] at hsum
    rw [Finset.mem_antidiagonal] at hsum
    have hxa : x.1 = a.natAbs ^ 2 := by zify; simpa [sq_abs] using ha
    have hxb : x.2 = 2 * b.natAbs ^ 2 := by zify; simpa [sq_abs] using hb
    have ha1 : 1 ≤ a.natAbs := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hxa; omega
    have hb1 : 1 ≤ b.natAbs := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hxb; omega
    refine ⟨(a.natAbs, b.natAbs), ?_, Prod.ext hxa.symm hxb.symm⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨ha1, by nlinarith⟩, ⟨hb1, by nlinarith⟩⟩, by rw [← hxa, ← hxb, hsum]⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hx1 : 1 ≤ p.1 ^ 2 := Nat.one_le_pow 2 p.1 hp.1.1.1
    have hx2 : 1 ≤ 2 * p.2 ^ 2 := by have := Nat.one_le_pow 2 p.2 hp.1.2.1; omega
    rw [coeff_phiTail_of_exists_sq R hx1 ⟨(p.1 : ℤ), by push_cast; rfl⟩,
      coeff_expand_phiTail_of_exists R (NeZero.ne 2) hx2 ⟨(p.2 : ℤ), by push_cast; rfl⟩,
      mul_one, Nat.cast_one]

private lemma exists_two_mul_two_mul_sq_iff {n : ℕ} :
    (∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2) ↔ ∃ k : ℤ, (n : ℤ) = 8 * k ^ 2 := by
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

private lemma exists_two_mul_odd_sq_iff {n : ℕ} :
    (∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2) ↔
      (∃ k : ℤ, (n : ℤ) = 2 * k ^ 2) ∧ ¬ (∃ k : ℤ, (n : ℤ) = 8 * k ^ 2) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨2 * k - 1, hk⟩, ?_⟩
    rintro ⟨m, hm⟩
    have hmod : (2 * (2 * k - 1) ^ 2) % 8 = (8 * m ^ 2) % 8 := by rw [← hk, hm]
    have h1 : (2 * (2 * k - 1) ^ 2) % 8 = 2 := by
      have : 2 * (2 * k - 1) ^ 2 = 8 * (k * (k - 1)) + 2 := by ring
      omega
    omega
  · rintro ⟨⟨k, hk⟩, hn8⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact absurd ⟨m, by linarith⟩ hn8
    · exact ⟨m + 1, by linarith⟩

/-- Coefficient of `q^n` (`1 ≤ n`) in `S2 - S8` is the indicator of $n = 2(2k-1)^2$. -/
theorem coeff_expand_two_phiTail_sub_expand_eight_phiTail (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    ((∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2) →
      coeff n (expand 2 (NeZero.ne 2) (phiTail R) - expand 8 (NeZero.ne 8) (phiTail R)) = 1) ∧
      ((¬ ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2) →
        coeff n (expand 2 (NeZero.ne 2) (phiTail R) -
          expand 8 (NeZero.ne 8) (phiTail R)) = 0) := by
  rw [map_sub]
  constructor
  · intro h
    obtain ⟨h2, hn8⟩ := exists_two_mul_odd_sq_iff.mp h
    rw [coeff_expand_phiTail_of_exists R (NeZero.ne 2) hn (by simpa using h2),
      coeff_expand_phiTail_of_not_exists R (NeZero.ne 8) (by simpa using hn8), sub_zero]
  · intro h
    by_cases h8 : ∃ k : ℤ, (n : ℤ) = 8 * k ^ 2
    · obtain ⟨k, hk⟩ := h8
      rw [coeff_expand_phiTail_of_exists R (NeZero.ne 2) hn ⟨2 * k, by push_cast; linarith⟩,
        coeff_expand_phiTail_of_exists R (NeZero.ne 8) hn ⟨k, by push_cast; linarith⟩, sub_self]
    · have hn2 : ¬ ∃ k : ℤ, (n : ℤ) = 2 * k ^ 2 :=
        fun h2 ↦ h (exists_two_mul_odd_sq_iff.mpr ⟨h2, h8⟩)
      rw [coeff_expand_phiTail_of_not_exists R (NeZero.ne 2) (by simpa using hn2),
        coeff_expand_phiTail_of_not_exists R (NeZero.ne 8) (by simpa using h8), sub_self]

private lemma two_dvd_mul_sub_one (t : ℕ) : 2 ∣ t * (t - 1) := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · rw [show 2 * k + 1 - 1 = 2 * k by omega]
    exact ⟨(2 * k + 1) * k, by ring⟩

private lemma four_mul_phiTail_sq_zmod8 :
    C (4 : ZMod 8) * phiTail (ZMod 8) ^ 2 =
      C (4 : ZMod 8) * expand 2 (NeZero.ne 2) (phiTail (ZMod 8)) := by
  have hdvd : C (2 : ℤ) ∣ phiTail ℤ ^ 2 - expand 2 (NeZero.ne 2) (phiTail ℤ) := by
    simpa only [pow_one, Nat.sub_self, pow_zero, Nat.cast_ofNat] using
      C_prime_pow_dvd_pow_sub_expand_pow Nat.prime_two le_rfl (phiTail ℤ)
  have hdvd8 : C (8 : ℤ) ∣ C (4 : ℤ) * (phiTail ℤ ^ 2 - expand 2 (NeZero.ne 2) (phiTail ℤ)) := by
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by rw [hq, ← mul_assoc, ← map_mul]; norm_num⟩
  have hmap := map_dvd (PowerSeries.map (Int.castRingHom (ZMod 8))).toMonoidHom hdvd8
  change PowerSeries.map (Int.castRingHom (ZMod 8)) (C (8 : ℤ)) ∣
      PowerSeries.map (Int.castRingHom (ZMod 8))
        (C (4 : ℤ) * (phiTail ℤ ^ 2 - expand 2 (NeZero.ne 2) (phiTail ℤ))) at hmap
  have hzero : PowerSeries.map (Int.castRingHom (ZMod 8)) (C (8 : ℤ)) = 0 := by
    rw [map_C, map_ofNat, show (8 : ZMod 8) = 0 by decide, map_zero]
  rw [hzero, zero_dvd_iff, map_mul, map_C, map_ofNat, map_sub, map_pow, PowerSeries.map_expand,
    map_phiTail, mul_sub, sub_eq_zero] at hmap
  exact hmap

private lemma cast_two_mul_mul_sub_one_zmod8 (t : ℕ) :
    ((2 * t * (t - 1) : ℕ) : ZMod 8) = 2 * (t : ZMod 8) * ((t : ZMod 8) - 1) := by
  cases t with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one]; push_cast; ring

private lemma ramanujanPhi_pow_zmod8 (t : ℕ) :
    ramanujanPhi (ZMod 8) ^ t =
      1 + C (2 * (t : ZMod 8)) * phiTail (ZMod 8) +
        C (2 * (t : ZMod 8) * ((t : ZMod 8) - 1)) *
          expand 2 (NeZero.ne 2) (phiTail (ZMod 8)) := by
  set S := phiTail (ZMod 8)
  set S2 := expand 2 (NeZero.ne 2) S
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, ramanujanPhi_eq_one_add_two_mul_phiTail]
    obtain ⟨m, hm⟩ := two_dvd_mul_sub_one t
    have h4sq : C (4 * (t : ZMod 8)) * S ^ 2 = C (4 * (t : ZMod 8)) * S2 := by
      have hmul : C (4 * (t : ZMod 8)) = C (t : ZMod 8) * C (4 : ZMod 8) := by
        rw [← map_mul, mul_comm]
      rw [hmul, mul_assoc, four_mul_phiTail_sq_zmod8, ← mul_assoc]
    have hkill : C (2 * (t : ZMod 8) * ((t : ZMod 8) - 1)) * C (2 : ZMod 8) = 0 := by
      have hz : ((2 * t * (t - 1) : ℕ) : ZMod 8) * ((2 : ℕ) : ZMod 8) = 0 := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact ⟨m, by rw [show 2 * t * (t - 1) * 2 = 4 * (t * (t - 1)) by ring, hm]; ring⟩
      simpa [← map_mul, ← cast_two_mul_mul_sub_one_zmod8] using congrArg C hz
    have h4def : C (2 * (t : ZMod 8)) * C (2 : ZMod 8) = C (4 * (t : ZMod 8)) := by
      rw [← map_mul]; congr 1; ring
    have h1 : C (2 * (t : ZMod 8)) + C (2 : ZMod 8) = C (2 * ((t + 1 : ℕ) : ZMod 8)) := by
      rw [← map_add]; congr 1; push_cast; ring
    have h2 : C (2 * (t : ZMod 8) * ((t : ZMod 8) - 1)) + C (4 * (t : ZMod 8)) =
        C (2 * ((t + 1 : ℕ) : ZMod 8) * (((t + 1 : ℕ) : ZMod 8) - 1)) := by
      rw [← map_add]; congr 1; push_cast; ring
    linear_combination S ^ 2 * h4def + h4sq + (S2 * S) * hkill + S * h1 + S2 * h2

/-- Exact generating-function identity in `(ZMod 8)⟦X⟧` (`Paper_4.tex:350–352`):
expresses $\bar{A}_{r,s}(q) \pmod 8$ in terms of $S(q) = \sum_{n \ge 1} q^{n^2}$,
$S(q^8)$, $S(q^2) - S(q^8)$, $S(q^4)$, and $S(q) S(q^2)$. -/
theorem overcoloredSeries_zmod8 (r s : ℕ) :
    let S := phiTail (ZMod 8)
    let S2 := expand 2 (NeZero.ne 2) S
    let S4 := expand 4 (NeZero.ne 4) S
    let S8 := expand 8 (NeZero.ne 8) S
    overcoloredSeries (ZMod 8) r s =
      1 + C ((2 * s : ℕ) : ZMod 8) * S +
        C ((2 * (3 * r + 2 * s + s ^ 2) : ℕ) : ZMod 8) * S8 +
        C ((2 * (r + s ^ 2) : ℕ) : ZMod 8) * (S2 - S8) +
        C ((2 * (r + s) * (r + s + 1) : ℕ) : ZMod 8) * S4 +
        C ((4 * s * (r + s) : ℕ) : ZMod 8) * (S * S2) := by
  dsimp only
  set S := phiTail (ZMod 8)
  set S2 := expand 2 (NeZero.ne 2) S
  set S4 := expand 4 (NeZero.ne 4) S
  set S8 := expand 8 (NeZero.ne 8) S
  ext n
  have hnlt : n < 2 ^ (n + 3) :=
    lt_trans (Nat.lt_succ_self n)
      (lt_trans (Nat.lt_pow_self Nat.one_lt_two) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  rw [coeff_overcoloredSeries_eq_coeff_partial_prod (ZMod 8) r s (n + 3) n (by omega) hnlt]
  have hprod : (∏ i ∈ Finset.Ico 1 (n + 3),
      expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
        (ramanujanPhiPow (ZMod 8) (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) =
      expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 8) ^ (r + s)) *
        expand 4 (NeZero.ne 4) (ramanujanPhiPow (ZMod 8) (((r : ℤ) + s) * (2 ^ 1 : ℕ))) := by
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < n + 3),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : 2 < n + 3)]
    have htail : (∏ i ∈ Finset.Ico 3 (n + 3),
        expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
          (ramanujanPhiPow (ZMod 8) (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hpow : (2 ^ (i - 1) : ℕ) = 2 ^ (i - 3) * 2 ^ 2 := by
        rw [← pow_add, show i - 3 + 2 = i - 1 by omega]
      rw [show ((r : ℤ) + s) * (2 ^ (i - 1) : ℕ) =
        (((r : ℤ) + s) * (2 ^ (i - 3) : ℕ)) * (2 ^ 2 : ℕ) by rw [hpow, Nat.cast_mul, mul_assoc]]
      exact expand_ramanujanPhiPow_mul_two_pow_zmod 2 (2 ^ i) _ _
    rw [htail, mul_one,
      expand_congr_index _ (NeZero.ne 2) (pow_one 2),
      expand_congr_index _ (NeZero.ne 4) (by decide : 2 ^ 2 = 4),
      Nat.sub_self, pow_zero, Nat.cast_one, mul_one, ← Nat.cast_add, ramanujanPhiPow_natCast]
  have hf3 : expand 4 (NeZero.ne 4) (ramanujanPhiPow (ZMod 8) (((r : ℤ) + s) * (2 ^ 1 : ℕ))) =
      1 + C (4 * ((r : ZMod 8) + s)) * (S4 + S8) := by
    have h42 := ramanujanPhiPow_mul_two_pow_zmod_succ (k := 1) le_rfl ((r : ℤ) + s)
    change ramanujanPhiPow (ZMod 8) (((r : ℤ) + s) * (2 ^ 1 : ℕ)) =
      1 + C (((((r : ℤ) + s) * (2 ^ 2 : ℕ) : ℤ) : ZMod 8)) * (S + S2) at h42
    rw [h42, expand_one_add_C_mul, map_add]
    rw [show expand 4 (NeZero.ne 4) S2 = S8 by dsimp only [S2, S8]; rw [← expand_mul]]
    rw [show (((((r : ℤ) + s) * (2 ^ 2 : ℕ) : ℤ) : ZMod 8)) = 4 * ((r : ZMod 8) + s) by
      push_cast; ring]
  have hf2 : expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 8) ^ (r + s)) =
      1 + C (2 * ((r : ZMod 8) + s)) * S2 +
        C (2 * ((r : ZMod 8) + s) * (((r : ZMod 8) + s) - 1)) * S4 := by
    rw [ramanujanPhi_pow_zmod8 (r + s), expand_one_add_two_C_mul]
    rw [show expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (phiTail (ZMod 8))) = S4 by
      dsimp only [S4, S]; rw [← expand_mul]]
    push_cast; rfl
  rw [hprod, ← mul_assoc, ramanujanPhi_pow_zmod8 s, hf2, hf3]
  congr 1
  have h8 : (8 : ZMod 8) = 0 := by decide
  obtain ⟨m_s, hms⟩ := two_dvd_mul_sub_one s
  obtain ⟨m_rs, hmrs⟩ := two_dvd_mul_sub_one (r + s)
  have h4s : C (2 * (s : ZMod 8) * ((s : ZMod 8) - 1)) = C (4 * (m_s : ZMod 8)) := by
    rw [← cast_two_mul_mul_sub_one_zmod8, mul_assoc 2, hms]; congr 1; push_cast; ring
  have h4rs : C (2 * ((r : ZMod 8) + s) * (((r : ZMod 8) + s) - 1)) =
      C (4 * (m_rs : ZMod 8)) := by
    have hnat : ((2 * (r + s) * (r + s - 1) : ℕ) : ZMod 8) =
        2 * ((r : ZMod 8) + s) * (((r : ZMod 8) + s) - 1) := by
      simpa [Nat.cast_add] using cast_two_mul_mul_sub_one_zmod8 (r + s)
    rw [← hnat, mul_assoc 2, hmrs]; congr 1; push_cast; ring
  have hc42 : ∀ x y : ZMod 8, C (4 * x) * C (2 * y) = 0 := fun x y ↦ by
    rw [← map_mul, show (4 * x) * (2 * y) = 8 * (x * y) by ring, h8, zero_mul, map_zero]
  have hc44 : ∀ x y : ZMod 8, C (4 * x) * C (4 * y) = 0 := fun x y ↦ by
    rw [← map_mul, show (4 * x) * (4 * y) = 8 * (2 * x * y) by ring, h8, zero_mul, map_zero]
  have hc24 : ∀ x y : ZMod 8, C (2 * x) * C (4 * y) = 0 := fun x y ↦ by
    rw [← map_mul, show (2 * x) * (4 * y) = 8 * (x * y) by ring, h8, zero_mul, map_zero]
  have hs2 : C (2 * ((r : ZMod 8) + s)) + C (4 * (m_s : ZMod 8)) =
      C (2 * ((r : ZMod 8) + s ^ 2)) := by
    rw [← h4s, ← map_add]; congr 1; ring
  have hs4 : C (4 * (m_rs : ZMod 8)) + C (4 * ((r : ZMod 8) + s)) =
      C (2 * ((r : ZMod 8) + s) * ((r : ZMod 8) + s + 1)) := by
    rw [← h4rs, ← map_add]; congr 1; ring
  have hs8 : C (2 * ((r : ZMod 8) + s ^ 2)) + C (4 * ((r : ZMod 8) + s)) =
      C (2 * (3 * (r : ZMod 8) + 2 * s + s ^ 2)) := by
    rw [← map_add]; congr 1; ring
  have hc1 : C (2 * (s : ZMod 8)) * C (2 * ((r : ZMod 8) + s)) =
      C (4 * (s : ZMod 8) * ((r : ZMod 8) + s)) := by
    rw [← map_mul]; congr 1; ring
  have h12 : (1 + C (2 * (s : ZMod 8)) * S + C (4 * (m_s : ZMod 8)) * S2) *
        (1 + C (2 * ((r : ZMod 8) + s)) * S2 + C (4 * (m_rs : ZMod 8)) * S4) =
      1 + C (2 * (s : ZMod 8)) * S + C (2 * ((r : ZMod 8) + s ^ 2)) * S2 +
        C (4 * (m_rs : ZMod 8)) * S4 + C (4 * (s : ZMod 8) * ((r : ZMod 8) + s)) * (S * S2) := by
    linear_combination (S * S4) * hc24 s m_rs + S2 ^ 2 * hc42 m_s (r + s) +
      (S2 * S4) * hc44 m_s m_rs + (S * S2) * hc1 + S2 * hs2
  have hs_rs : C (4 * (s : ZMod 8) * ((r : ZMod 8) + s)) * C (4 * ((r : ZMod 8) + s)) = 0 := by
    simpa [mul_assoc] using hc44 ((s : ZMod 8) * ((r : ZMod 8) + s)) (r + s)
  rw [h4s, h4rs]
  push_cast
  linear_combination (S4 + S8) * S * hc24 s (r + s) +
    (S4 + S8) * S2 * hc24 (r + s ^ 2) (r + s) + (S4 + S8) * S4 * hc44 m_rs (r + s) +
    (S4 + S8) * (S * S2) * hs_rs + S4 * hs4 + S8 * hs8 +
    (1 + C (4 * ((r : ZMod 8) + s)) * (S4 + S8)) * h12

/-- Repaired exact additive congruence modulo $8$ (`\label{tmod8}`) for $\bar{a}_{r,s}(n)$
($n \ge 1$), summing the contributions of all quadratic representations of $n$. -/
theorem overcoloredCount_mod8 {r s n : ℕ} (hn : 1 ≤ n)
    [Decidable (∃ k : ℤ, (n : ℤ) = k ^ 2)]
    [Decidable (∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2)]
    [Decidable (∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2)]
    [Decidable (∃ k : ℤ, (n : ℤ) = 4 * k ^ 2)] :
    (overcoloredCount r s n : ℤ) ≡
      (if ∃ k : ℤ, (n : ℤ) = k ^ 2 then 2 * (s : ℤ) else 0) +
        (if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2 then
          2 * (3 * (r : ℤ) + 2 * s + s ^ 2) else 0) +
        (if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + s ^ 2) else 0) +
        (if ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2 then
          2 * ((r : ℤ) + s) * ((r : ℤ) + s + 1) else 0) +
        4 * (s : ℤ) * (r + s) * (sqAddTwoSqRepCount n : ℤ) [ZMOD 8] := by
  have hcoeff := congrArg (coeff n) (overcoloredSeries_zmod8 r s)
  rw [coeff_overcoloredSeries, map_add, map_add, map_add, map_add, map_add, coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_phiTail_mul_expand_two_eq] at hcoeff
  have h1 : coeff n (phiTail (ZMod 8)) =
      if ∃ k : ℤ, (n : ℤ) = k ^ 2 then (1 : ZMod 8) else 0 := by
    split_ifs with h
    · exact coeff_phiTail_of_exists_sq (ZMod 8) hn h
    · exact coeff_phiTail_of_not_exists_sq (ZMod 8) h
  have h8 : coeff n (expand 8 (NeZero.ne 8) (phiTail (ZMod 8))) =
      if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2 then (1 : ZMod 8) else 0 := by
    split_ifs with h
    · exact coeff_expand_phiTail_of_exists (ZMod 8) (NeZero.ne 8) hn
        (by simpa using exists_two_mul_two_mul_sq_iff.mp h)
    · exact coeff_expand_phiTail_of_not_exists (ZMod 8) (NeZero.ne 8)
        (by simpa using mt exists_two_mul_two_mul_sq_iff.mpr h)
  have h2odd : coeff n (expand 2 (NeZero.ne 2) (phiTail (ZMod 8)) -
      expand 8 (NeZero.ne 8) (phiTail (ZMod 8))) =
      if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2 then (1 : ZMod 8) else 0 := by
    have ht := coeff_expand_two_phiTail_sub_expand_eight_phiTail (ZMod 8) hn
    split_ifs with h
    · exact ht.1 h
    · exact ht.2 h
  have h4 : coeff n (expand 4 (NeZero.ne 4) (phiTail (ZMod 8))) =
      if ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2 then (1 : ZMod 8) else 0 := by
    split_ifs with h
    · exact coeff_expand_phiTail_of_exists (ZMod 8) (NeZero.ne 4) hn (by simpa using h)
    · exact coeff_expand_phiTail_of_not_exists (ZMod 8) (NeZero.ne 4) (by simpa using h)
  rw [h1, h8, h2odd, h4] at hcoeff
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  push_cast at hcoeff ⊢
  simp only [mul_ite, mul_one, mul_zero] at hcoeff ⊢
  exact hcoeff

/-- Vanishing case of the repaired modulo-$8$ congruence (`\label{tmod8}`): when $n \ge 1$ has
none of the five quadratic representation types, $\bar{a}_{r,s}(n) \equiv 0 \pmod 8$. -/
theorem overcoloredCount_mod8_eq_zero_of_none {r s n : ℕ} (hn : 1 ≤ n)
    (h1 : ¬ ∃ k : ℤ, (n : ℤ) = k ^ 2)
    (h2 : ¬ ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2)
    (h3 : ¬ ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2)
    (h4 : ¬ ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2)
    (h5 : ¬ ∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2) :
    (overcoloredCount r s n : ℤ) ≡ 0 [ZMOD 8] := by
  classical
  have hmod := overcoloredCount_mod8 (r := r) (s := s) hn
  have hcnt0 : sqAddTwoSqRepCount n = 0 :=
    (sqAddTwoSqRepCount_eq_zero_iff n).mpr (by simpa only [eq_comm] using h5)
  simpa only [h1, h2, h3, h4, ↓reduceIte, hcnt0, Nat.cast_zero, mul_zero, add_zero] using hmod

/-- Global non-representation case of the repaired modulo-$8$ congruence (`\label{tmod8}`): when
$n \ge 1$ is not of the form $k^2 + 2 \ell^2$ ($k, \ell \in \mathbb{Z}$),
$\bar{a}_{r,s}(n) \equiv 0 \pmod 8$. -/
theorem overcoloredCount_mod8_eq_zero_of_not_sq_add_two_sq {r s n : ℕ} (hn : 1 ≤ n)
    (h5 : ¬ ∃ k l : ℤ, (n : ℤ) = k ^ 2 + 2 * l ^ 2) :
    (overcoloredCount r s n : ℤ) ≡ 0 [ZMOD 8] := by
  refine overcoloredCount_mod8_eq_zero_of_none hn ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, hk⟩; exact h5 ⟨k, 0, by linarith⟩
  · rintro ⟨k, hk⟩; exact h5 ⟨0, 2 * k, by linarith⟩
  · rintro ⟨k, hk⟩; exact h5 ⟨0, 2 * k - 1, by linarith⟩
  · rintro ⟨k, hk⟩; exact h5 ⟨2 * k, 0, by linarith⟩
  · rintro ⟨a, b, _, _, hab⟩; exact h5 ⟨(a : ℤ), (b : ℤ), by exact_mod_cast hab⟩

/-- Repaired exact additive congruence modulo $8$ (`\label{dasm8}`) for
$\bar{a}_r^*(n) = \bar{a}_{r,1}(n)$ ($n \ge 1$). -/
theorem evenOvercoloredCount_mod8 {r n : ℕ} (hn : 1 ≤ n)
    [Decidable (∃ k : ℤ, (n : ℤ) = k ^ 2)]
    [Decidable (∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2)]
    [Decidable (∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2)]
    [Decidable (∃ k : ℤ, (n : ℤ) = 4 * k ^ 2)] :
    (evenOvercoloredCount r n : ℤ) ≡
      (if ∃ k : ℤ, (n : ℤ) = k ^ 2 then 2 else 0) +
        (if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2 then 6 * ((r : ℤ) + 1) else 0) +
        (if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + 1) else 0) +
        (if ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2 then 2 * ((r : ℤ) + 1) * ((r : ℤ) + 2) else 0) +
        4 * ((r : ℤ) + 1) * (sqAddTwoSqRepCount n : ℤ) [ZMOD 8] := by
  have h := overcoloredCount_mod8 (r := r) (s := 1) hn
  rw [evenOvercoloredCount_apply]
  convert h using 1
  simp only [Nat.cast_one, mul_one, one_pow]
  have hr6 : 2 * (3 * (r : ℤ) + 2 + 1) = 6 * ((r : ℤ) + 1) := by ring
  have hr2 : (r : ℤ) + 1 + 1 = (r : ℤ) + 2 := by ring
  rw [hr6, hr2]

/-- Vanishing case of the repaired modulo-$8$ congruence (`\label{dasm8}`): when $n \ge 1$ has
none of the five quadratic representation types, $\bar{a}_r^*(n) \equiv 0 \pmod 8$. -/
theorem evenOvercoloredCount_mod8_eq_zero_of_none {r n : ℕ} (hn : 1 ≤ n)
    (h1 : ¬ ∃ k : ℤ, (n : ℤ) = k ^ 2)
    (h2 : ¬ ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2)
    (h3 : ¬ ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2)
    (h4 : ¬ ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2)
    (h5 : ¬ ∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ n = k ^ 2 + 2 * l ^ 2) :
    (evenOvercoloredCount r n : ℤ) ≡ 0 [ZMOD 8] := by
  rw [evenOvercoloredCount_apply]
  exact overcoloredCount_mod8_eq_zero_of_none hn h1 h2 h3 h4 h5

/-- Explicit `v3` generating-function identity in `(ZMod 8)⟦X⟧` (`Paper_4.tex:350–352`),
splitting `S` into odd squares `S - S4` and even squares `S4`. -/
theorem overcoloredSeries_zmod8_odd_even_sq (r s : ℕ) :
    let S := phiTail (ZMod 8)
    let S2 := expand 2 (NeZero.ne 2) S
    let S4 := expand 4 (NeZero.ne 4) S
    let S8 := expand 8 (NeZero.ne 8) S
    overcoloredSeries (ZMod 8) r s =
      1 + C ((2 * s : ℕ) : ZMod 8) * (S - S4) +
        C ((2 * (s + (r + s) * (r + s + 1)) : ℕ) : ZMod 8) * S4 +
        C ((2 * (r + s ^ 2) : ℕ) : ZMod 8) * (S2 - S8) +
        C ((2 * (3 * r + 2 * s + s ^ 2) : ℕ) : ZMod 8) * S8 +
        C ((4 * s * (r + s) : ℕ) : ZMod 8) * (S * S2) := by
  dsimp only
  set S := phiTail (ZMod 8)
  set S2 := expand 2 (NeZero.ne 2) S
  set S4 := expand 4 (NeZero.ne 4) S
  set S8 := expand 8 (NeZero.ne 8) S
  have h := overcoloredSeries_zmod8 r s
  dsimp only at h
  change overcoloredSeries (ZMod 8) r s =
      1 + C ((2 * s : ℕ) : ZMod 8) * S +
        C ((2 * (3 * r + 2 * s + s ^ 2) : ℕ) : ZMod 8) * S8 +
        C ((2 * (r + s ^ 2) : ℕ) : ZMod 8) * (S2 - S8) +
        C ((2 * (r + s) * (r + s + 1) : ℕ) : ZMod 8) * S4 +
        C ((4 * s * (r + s) : ℕ) : ZMod 8) * (S * S2) at h
  have hsplit : C ((2 * (s + (r + s) * (r + s + 1)) : ℕ) : ZMod 8) =
      C ((2 * s : ℕ) : ZMod 8) + C ((2 * (r + s) * (r + s + 1) : ℕ) : ZMod 8) := by
    rw [← map_add]
    congr 1
    push_cast
    ring
  rw [h, hsplit]
  ring

private lemma exists_nat_pos_even_sq_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2) ↔ ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2 := by
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), by push_cast; ring⟩
  · rintro ⟨k, hk⟩
    have hnat : n = (2 * k.natAbs) ^ 2 := by
      zify
      rw [hk, ← sq_abs k]
      ring
    have hk0 : 1 ≤ k.natAbs := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hnat; omega
    exact ⟨k.natAbs, hk0, hnat⟩

private lemma exists_nat_pos_odd_sq_iff {n : ℕ} :
    (∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2) ↔
      (∃ k : ℤ, (n : ℤ) = k ^ 2) ∧ ¬ ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2 := by
  constructor
  · rintro ⟨k, hk1, rfl⟩
    have hsub : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    refine ⟨⟨2 * (k : ℤ) - 1, by rw [Nat.cast_pow, hsub]⟩, ?_⟩
    rintro ⟨m, hm⟩
    rw [Nat.cast_pow, hsub] at hm
    have hmod : (2 * (k : ℤ) - 1) ^ 2 = 4 * ((k : ℤ) * ((k : ℤ) - 1)) + 1 := by ring
    omega
  · rintro ⟨⟨k, hk⟩, hn4⟩
    have hnat : n = k.natAbs ^ 2 := by zify; simpa [sq_abs] using hk
    rcases Nat.even_or_odd k.natAbs with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact absurd ⟨(c : ℤ), by zify at hnat hc; rw [hnat, hc]; ring⟩ hn4
    · refine ⟨c + 1, by omega, ?_⟩
      rw [hnat, hc, show 2 * (c + 1) - 1 = 2 * c + 1 by omega]

private lemma exists_nat_pos_two_mul_odd_sq_iff {n : ℕ} :
    (∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2) ↔
      ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2 := by
  constructor
  · rintro ⟨k, hk1, rfl⟩
    have hsub : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    exact ⟨(k : ℤ), by push_cast [hsub]; rfl⟩
  · rintro ⟨k, hk⟩
    rcases le_or_gt (1 : ℤ) k with hk1 | hk0
    · refine ⟨k.toNat, by omega, ?_⟩
      zify
      have hsub : ((2 * k.toNat - 1 : ℕ) : ℤ) = 2 * k - 1 := by omega
      rw [hsub, hk]
    · refine ⟨(1 - k).toNat, by omega, ?_⟩
      zify
      have hsub : ((2 * (1 - k).toNat - 1 : ℕ) : ℤ) = 1 - 2 * k := by omega
      rw [hsub, hk]
      ring

private lemma exists_nat_pos_two_mul_even_sq_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2) ↔ ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2 := by
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), by push_cast; rfl⟩
  · rintro ⟨k, hk⟩
    have hnat : n = 2 * (2 * k.natAbs) ^ 2 := by
      zify
      rw [hk, mul_pow, ← sq_abs k]
      ring
    have hk0 : 1 ≤ k.natAbs := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hnat; omega
    exact ⟨k.natAbs, hk0, hnat⟩

/-- Explicit `v3` additive congruence modulo $8$ for $\bar{a}_{r,s}(n)$ ($n \ge 1$), matching the
`1 ≤ k` odd/even square split (`\label{tmod8}`, `Paper_4.tex:195–208`, `350–352`) while preserving
the `4 s (r + s)` factor and `sqAddTwoSqRepCount n` multiplicity. -/
theorem overcoloredCount_mod8_odd_even_sq {r s n : ℕ} (hn : 1 ≤ n)
    [Decidable (∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2)]
    [Decidable (∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2)]
    [Decidable (∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2)]
    [Decidable (∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2)] :
    (overcoloredCount r s n : ℤ) ≡
      (if ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2 then 2 * (s : ℤ) else 0) +
        (if ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2 then
          2 * ((s : ℤ) + ((r : ℤ) + s) * ((r : ℤ) + s + 1)) else 0) +
        (if ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + s ^ 2) else 0) +
        (if ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2 then
          2 * (3 * (r : ℤ) + s ^ 2 + 2 * s) else 0) +
        4 * (s : ℤ) * (r + s) * (sqAddTwoSqRepCount n : ℤ) [ZMOD 8] := by
  classical
  have hmod := overcoloredCount_mod8 (r := r) (s := s) hn
  have hsq_part :
      (if ∃ k : ℤ, (n : ℤ) = k ^ 2 then 2 * (s : ℤ) else 0) +
          (if ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2 then
            2 * ((r : ℤ) + s) * ((r : ℤ) + s + 1) else 0) =
        (if ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2 then 2 * (s : ℤ) else 0) +
          (if ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2 then
            2 * ((s : ℤ) + ((r : ℤ) + s) * ((r : ℤ) + s + 1)) else 0) := by
    by_cases h4 : ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2
    · obtain ⟨k, hk⟩ := h4
      have h1 : ∃ k : ℤ, (n : ℤ) = k ^ 2 := ⟨2 * k, by linarith⟩
      have hodd : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2 :=
        fun h ↦ (exists_nat_pos_odd_sq_iff.mp h).2 ⟨k, hk⟩
      have heven : ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2 :=
        (exists_nat_pos_even_sq_iff hn).mpr ⟨k, hk⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd ⟨k, hk⟩ hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hodd,
        ite_eq_left_iff.mpr fun hc ↦ absurd heven hc]
      ring
    · have hneven : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2 :=
        mt (exists_nat_pos_even_sq_iff hn).mp h4
      by_cases h1 : ∃ k : ℤ, (n : ℤ) = k ^ 2
      · have hodd : ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2 :=
          exists_nat_pos_odd_sq_iff.mpr ⟨h1, h4⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc h4,
          ite_eq_left_iff.mpr fun hc ↦ absurd hodd hc,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hneven]
      · have hnodd : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2 :=
          fun h ↦ h1 (exists_nat_pos_odd_sq_iff.mp h).1
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc h4,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hnodd,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hneven]
  have h2odd_part :
      (if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + s ^ 2) else 0) =
        (if ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + s ^ 2) else 0) := by
    by_cases h : ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2
    · have hnat := exists_nat_pos_two_mul_odd_sq_iff.mpr h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hnat hc]
    · have hnat : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2 :=
        mt exists_nat_pos_two_mul_odd_sq_iff.mp h
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hnat]
  have h2even_part :
      (if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2 then
          2 * (3 * (r : ℤ) + 2 * s + s ^ 2) else 0) =
        (if ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2 then
          2 * (3 * (r : ℤ) + s ^ 2 + 2 * s) else 0) := by
    by_cases h : ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2
    · have hnat := (exists_nat_pos_two_mul_even_sq_iff hn).mpr h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hnat hc]
      ring
    · have hnat : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2 :=
        mt (exists_nat_pos_two_mul_even_sq_iff hn).mp h
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hnat]
  have hrhs :
      (if ∃ k : ℤ, (n : ℤ) = k ^ 2 then 2 * (s : ℤ) else 0) +
          (if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k) ^ 2 then
            2 * (3 * (r : ℤ) + 2 * s + s ^ 2) else 0) +
          (if ∃ k : ℤ, (n : ℤ) = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + s ^ 2) else 0) +
          (if ∃ k : ℤ, (n : ℤ) = 4 * k ^ 2 then
            2 * ((r : ℤ) + s) * ((r : ℤ) + s + 1) else 0) +
          4 * (s : ℤ) * (r + s) * (sqAddTwoSqRepCount n : ℤ) =
        (if ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k - 1) ^ 2 then 2 * (s : ℤ) else 0) +
          (if ∃ k : ℕ, 1 ≤ k ∧ n = (2 * k) ^ 2 then
            2 * ((s : ℤ) + ((r : ℤ) + s) * ((r : ℤ) + s + 1)) else 0) +
          (if ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k - 1) ^ 2 then 2 * ((r : ℤ) + s ^ 2) else 0) +
          (if ∃ k : ℕ, 1 ≤ k ∧ n = 2 * (2 * k) ^ 2 then
            2 * (3 * (r : ℤ) + s ^ 2 + 2 * s) else 0) +
          4 * (s : ℤ) * (r + s) * (sqAddTwoSqRepCount n : ℤ) := by
    linarith [hsq_part, h2odd_part, h2even_part]
  rwa [hrhs] at hmod

end ModEight

end Papers.arxiv_2603_01669
