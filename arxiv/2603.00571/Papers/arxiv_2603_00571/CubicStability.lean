module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "The Bombieri--van der
   Poorten Formula for Partial Quotients of Higher Degree Algebraic Irrationals",
   arXiv:2603.00571 (v1), https://arxiv.org/abs/2603.00571. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00571/README.md.
-/

public import «Papers».arxiv_2603_00571.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bombieri--van der Poorten Formula: Global Stability in the Cubic Case

This module formalizes Section 2 of Karsten Müller, *The Bombieri--van der Poorten Formula for
Partial Quotients of Higher Degree Algebraic Irrationals* (`arXiv:2603.00571v1`).

## Main declarations

- `Papers.arxiv_2603_00571.cubicCorrTerm`: the cubic algebraic correction term
  $V_n = \frac{q_n}{d_n}(2 x_n^2 - x_n \alpha - \alpha^2)$.
- `Papers.arxiv_2603_00571.abs_cubicCorrTerm_eq`,
  `Papers.arxiv_2603_00571.cubicCorrTerm_pos_of_gt`,
  `Papers.arxiv_2603_00571.cubicCorrTerm_neg_of_lt`: exact closed form
  $\lvert V_n \rvert = \frac{2 x_n + \alpha}{q_n^2(x_n^2 + x_n \alpha + \alpha^2)}$ and sign
  determination $\mathrm{sgn}(V_n) = \mathrm{sgn}(x_n - \alpha)$.
- `Papers.arxiv_2603_00571.abs_remainderTerm_three_lt_one`,
  `Papers.arxiv_2603_00571.remainderTerm_three_mem_Ioo`: global stability
  $\lvert R_n \rvert < 1$ and sharp remainder bounds $-1 < R_n < 0$ for all convergents
  $p_n / q_n$ of $\alpha = \sqrt[3]{k}$ with $q_n \ge 2$ (both for $x_n > \alpha$ and for
  $x_n < \alpha$).
- `Papers.arxiv_2603_00571.partialQuot_three_eq_floor`,
  `Papers.arxiv_2603_00571.partialQuot_three_bounds_of_gt`,
  `Papers.arxiv_2603_00571.partialQuot_three_bounds_of_lt`: exact length-$2$ window
  $H_n - 2 < b_{n+1} \le H_n$ for all convergents of $\alpha = \sqrt[3]{k}$ with $q_n \ge 2$.
- `Papers.arxiv_2603_00571.partialQuot_three_floor_of_gt`,
  `Papers.arxiv_2603_00571.partialQuot_three_floor_of_gt_eq_zero_iff`,
  `Papers.arxiv_2603_00571.partialQuot_three_floor_of_lt`,
  `Papers.arxiv_2603_00571.partialQuot_three_floor_of_lt_eq_zero_iff`: Bombieri--van der Poorten
  floor formulas $b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor + \varepsilon_n$ for convergents from
  above ($\varepsilon_n \in \{-1, 0\}$) and from below ($\varepsilon_n \in \{0, 1\}$), together with
  the exact necessary and sufficient conditions for $\varepsilon_n = 0$.

## Source correspondence

- Lemma 2.1 (labeled Lemma 2.2 in the source proof), Theorem 2.1, Theorem 2.2, Theorem 2.3, and
  Subsection 2.1 of `Bombieri_Van_der_Poorren_formula.tex` (`arXiv:2603.00571v1`).

## Formalization notes

- In Theorem 2.3 and Subsection 2.1 of `arXiv:2603.00571v1`, the sign of $-V_n$ in
  $\theta_n = (H_n - q_{n-1}/q_n) - V_n$ is treated as $+V_n$, reversing the offset sets
  $\{-1, 0\}$ and $\{0, 1\}$ between convergents from above ($x_n > \alpha$, where $V_n \in (0, 1)$
  so $\varepsilon_n \in \{-1, 0\}$) and convergents from below ($x_n < \alpha$, where
  $V_n \in (-1, 0)$ so $\varepsilon_n \in \{0, 1\}$), and omitting the exact threshold
  $V_n \le \mathrm{fract}(H_n - q_{n-1}/q_n)$ (for $x_n > \alpha$) or
  $\mathrm{fract}(H_n - q_{n-1}/q_n) - V_n < 1$ (for $x_n < \alpha$) for $\varepsilon_n = 0$.
  Similarly, in Subsection 2.1 for $x_n < \alpha$,
  $R_n = \lvert V_n \rvert - q_{n-1}/q_n \in (-1, 0)$ yields the exact window
  $H_n - 2 < b_{n+1} \le H_n$ rather than $H_n \le b_{n+1}$.
-/

@[expose] public section

namespace Papers.arxiv_2603_00571

/-! ### Cubic algebraic correction term and exact factorization -/

/-- The cubic algebraic correction term $V_n = \frac{q_n}{d_n}(2 x_n^2 - x_n \alpha - \alpha^2)$
of Section 2. -/
noncomputable def cubicCorrTerm (k : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
  ((cfDen α n : ℝ) / algDist 3 k α n) * (2 * x_n ^ 2 - x_n * α - α ^ 2)

theorem cubicCorrTerm_def (k : ℕ) (α : ℝ) (n : ℕ) :
    cubicCorrTerm k α n =
      ((cfDen α n : ℝ) / algDist 3 k α n) *
        (2 * ((α.convergent n : ℚ) : ℝ) ^ 2 - ((α.convergent n : ℚ) : ℝ) * α - α ^ 2) :=
  rfl

/-- Relation $V_n = -V_n^{(3)}$ between the Section 2 cubic correction term and the Section 1
degree-$3$ linearization error term. -/
theorem cubicCorrTerm_eq_neg_algCorrTerm (k : ℕ) (α : ℝ) (n : ℕ) :
    cubicCorrTerm k α n = -algCorrTerm 3 k α n := by
  rw [cubicCorrTerm_def, algCorrTerm]
  simp only [Nat.reduceSub, pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, one_mul, Nat.cast_ofNat]
  ring

/-- Cubic remainder decomposition $R_n = -V_n - \frac{q_{n-1}}{q_n}$. -/
theorem remainderTerm_three_eq (k : ℕ) (α : ℝ) (n : ℕ) :
    remainderTerm 3 k α n = -cubicCorrTerm k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ) := by
  rw [remainderTerm_def, cubicCorrTerm_eq_neg_algCorrTerm, neg_neg]

/-- Algebraic factorization $V_n = \frac{q_n}{d_n}(x_n - \alpha)(2 x_n + \alpha)$. -/
theorem cubicCorrTerm_eq_factor (k : ℕ) (α : ℝ) (n : ℕ) :
    let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
    cubicCorrTerm k α n = ((cfDen α n : ℝ) / algDist 3 k α n) * ((x_n - α) * (2 * x_n + α)) := by
  intro x_n
  rw [cubicCorrTerm_def]
  dsimp only [x_n]
  ring

/-- For an irrational $m$-th root $\alpha = \sqrt[m]{k}$ ($m \ne 0$, $k > 0$), every convergent
$x_n = p_n / q_n$ satisfies $1 \le x_n$. -/
theorem one_le_convergent_of_irrational_realNthRoot {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) (n : ℕ) :
    (1 : ℝ) ≤ ((realNthRoot m k).convergent n : ℚ) := by
  set α := realNthRoot m k
  have hk2 : 2 ≤ k := two_le_of_irrational_realNthRoot hk hirr
  have hα_gt_one : 1 < α := one_lt_realNthRoot hm hk2
  have hfloor : (1 : ℤ) ≤ ⌊α⌋ := Int.le_floor.mpr (by exact_mod_cast hα_gt_one.le)
  have hle : ∀ r : ℕ, (cfContsAux α (r + 1)).2 ≤ (cfContsAux α (r + 1)).1 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases r with _ | _ | r
      · rw [cfContsAux_one]
        exact hfloor
      · have hrec := cfContsAux_succ_succ_of_irrational hirr 0
        rw [Prod.mk.injEq] at hrec
        simp only [cfNum_zero, cfDen_zero, prevCfNum_zero, prevCfDen_zero, mul_one,
          add_zero] at hrec
        have hb : 1 ≤ partialQuot α 1 := one_le_partialQuot_succ hirr 0
        rw [hrec.1, hrec.2]
        nlinarith
      · have hrec := cfContsAux_succ_succ_of_irrational hirr (r + 1)
        rw [Prod.mk.injEq] at hrec
        have hb : 1 ≤ partialQuot α (r + 2) := one_le_partialQuot_succ hirr (r + 1)
        have ih0 : (cfContsAux α (r + 1)).2 ≤ (cfContsAux α (r + 1)).1 := ih r (by omega)
        have ih1 : (cfContsAux α (r + 2)).2 ≤ (cfContsAux α (r + 2)).1 := ih (r + 1) (by omega)
        change (cfContsAux α (r + 3)).2 ≤ (cfContsAux α (r + 3)).1
        rw [hrec.1, hrec.2]
        simp only [cfNum, cfDen, prevCfNum, prevCfDen] at ih0 ih1 ⊢
        nlinarith
  rw [convergent_cast_eq_div]
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  rw [le_div_iff₀ hq_pos, one_mul]
  exact_mod_cast hle n

/-- Lemma 2.1 (first part): for $\alpha = \sqrt[3]{k}$ irrational ($k > 0$),
$\lvert V_n \rvert = \frac{2 x_n + \alpha}{q_n^2 (x_n^2 + x_n \alpha + \alpha^2)}$. -/
theorem abs_cubicCorrTerm_eq {k : ℕ} (hk : 0 < k) (hirr : Irrational (realNthRoot 3 k)) (n : ℕ) :
    let α := realNthRoot 3 k
    let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
    |cubicCorrTerm k α n| =
      (2 * x_n + α) / ((cfDen α n : ℝ) ^ 2 * (x_n ^ 2 + x_n * α + α ^ 2)) := by
  intro α x_n
  have hα_pos : 0 < α := realNthRoot_pos hk
  have hx_ge_one : 1 ≤ x_n := one_le_convergent_of_irrational_realNthRoot (by omega) hk hirr n
  have h2x_pos : 0 < 2 * x_n + α := by linarith
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hd_pos : 0 < algDist 3 k α n := algDist_pos (by omega) hirr n
  have hd_eq : algDist 3 k α n = (cfDen α n : ℝ) ^ 3 * |x_n - α| * (x_n ^ 2 + x_n * α + α ^ 2) := by
    have h := algDist_eq_mul_geomSum (m := 3) (k := k) (by omega) hk n
    dsimp only at h
    rw [h]
    congr 1
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, one_mul, mul_one]
    ring
  have hx_ne : |x_n - α| ≠ 0 := by
    rw [abs_ne_zero, sub_ne_zero]
    intro hxeq
    dsimp only [x_n, α] at hxeq
    exact hirr ⟨(realNthRoot 3 k).convergent n, hxeq⟩
  have hquad_pos : 0 < x_n ^ 2 + x_n * α + α ^ 2 := by positivity
  rw [cubicCorrTerm_eq_factor]
  rw [abs_mul, abs_div, abs_of_pos hq_pos, abs_of_pos hd_pos, abs_mul, abs_of_pos h2x_pos, hd_eq]
  field_simp [hq_pos.ne', hx_ne, hquad_pos.ne']
  ring

/-- Lemma 2.1 (sign when $x_n > \alpha$): if $x_n > \alpha$, then $0 < V_n$. -/
theorem cubicCorrTerm_pos_of_gt {k : ℕ} (hk : 0 < k) (hirr : Irrational (realNthRoot 3 k)) {n : ℕ}
    (hgt : realNthRoot 3 k < ((realNthRoot 3 k).convergent n : ℚ)) :
    0 < cubicCorrTerm k (realNthRoot 3 k) n := by
  set α := realNthRoot 3 k
  set x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
  have hα_pos : 0 < α := realNthRoot_pos hk
  have hx_ge_one : 1 ≤ x_n := one_le_convergent_of_irrational_realNthRoot (by omega) hk hirr n
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hd_pos : 0 < algDist 3 k α n := algDist_pos (by omega) hirr n
  rw [cubicCorrTerm_eq_factor]
  have hsub : 0 < x_n - α := sub_pos.mpr hgt
  have hsum : 0 < 2 * x_n + α := by linarith
  positivity

/-- Lemma 2.1 (sign when $x_n < \alpha$): if $x_n < \alpha$, then $V_n < 0$. -/
theorem cubicCorrTerm_neg_of_lt {k : ℕ} (hk : 0 < k) (hirr : Irrational (realNthRoot 3 k)) {n : ℕ}
    (hlt : (((realNthRoot 3 k).convergent n : ℚ) : ℝ) < realNthRoot 3 k) :
    cubicCorrTerm k (realNthRoot 3 k) n < 0 := by
  set α := realNthRoot 3 k
  set x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
  have hα_pos : 0 < α := realNthRoot_pos hk
  have hx_ge_one : 1 ≤ x_n := one_le_convergent_of_irrational_realNthRoot (by omega) hk hirr n
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hd_pos : 0 < algDist 3 k α n := algDist_pos (by omega) hirr n
  rw [cubicCorrTerm_eq_factor]
  have hsub : x_n - α < 0 := sub_neg.mpr hlt
  have hsum : 0 < 2 * x_n + α := by linarith
  have hfac : (x_n - α) * (2 * x_n + α) < 0 := mul_neg_of_neg_of_pos hsub hsum
  exact mul_neg_of_pos_of_neg (div_pos hq_pos hd_pos) hfac

/-- Lemma 2.1 (sign equality):
$\mathrm{SignType.sign}(V_n) = \mathrm{SignType.sign}(x_n - \alpha)$. -/
theorem sign_cubicCorrTerm_eq {k : ℕ} (hk : 0 < k) (hirr : Irrational (realNthRoot 3 k)) (n : ℕ) :
    let α := realNthRoot 3 k
    let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
    SignType.sign (cubicCorrTerm k α n) = SignType.sign (x_n - α) := by
  intro α x_n
  rcases lt_trichotomy x_n α with hlt | heq | hgt
  · have hv : cubicCorrTerm k α n < 0 := cubicCorrTerm_neg_of_lt hk hirr hlt
    rw [sign_neg hv, sign_neg (sub_neg.mpr hlt)]
  · exfalso
    dsimp only [x_n, α] at heq
    exact hirr ⟨(realNthRoot 3 k).convergent n, heq⟩
  · have hv : 0 < cubicCorrTerm k α n := cubicCorrTerm_pos_of_gt hk hirr hgt
    rw [sign_pos hv, sign_pos (sub_pos.mpr hgt)]

/-- Strict quadratic bound $0 < \lvert V_n \rvert < 1 / q_n^2$ for all convergents of
$\alpha = \sqrt[3]{k}$. -/
theorem abs_cubicCorrTerm_lt_one_div_cfDen_sq {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) (n : ℕ) :
    let α := realNthRoot 3 k
    0 < |cubicCorrTerm k α n| ∧ |cubicCorrTerm k α n| < 1 / (cfDen α n : ℝ) ^ 2 := by
  intro α
  set x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
  have hk2 : 2 ≤ k := two_le_of_irrational_realNthRoot hk hirr
  have hα_gt_one : 1 < α := one_lt_realNthRoot (by omega) hk2
  have hx_ge_one : 1 ≤ x_n := one_le_convergent_of_irrational_realNthRoot (by omega) hk hirr n
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hq_sq_pos : (0 : ℝ) < (cfDen α n : ℝ) ^ 2 := sq_pos_of_pos hq_pos
  have hnum_pos : 0 < 2 * x_n + α := by linarith
  have hden_gt : 2 * x_n + α < x_n ^ 2 + x_n * α + α ^ 2 := by
    nlinarith
  have hden_pos : 0 < x_n ^ 2 + x_n * α + α ^ 2 := by linarith
  rw [abs_cubicCorrTerm_eq hk hirr n]
  refine ⟨div_pos hnum_pos (mul_pos hq_sq_pos hden_pos), ?_⟩
  rw [div_lt_div_iff₀ (mul_pos hq_sq_pos hden_pos) hq_sq_pos, one_mul]
  nlinarith

/-! ### Global stability and sharp partial-quotient bounds (Theorems 2.1, 2.2, 2.3) -/

/-- Theorem 2.1 (Global stability in the cubic case): for $\alpha = \sqrt[3]{k}$ irrational
($k > 0$) and any convergent $p_n / q_n$ with $q_n \ge 2$, $\lvert R_n \rvert < 1$. -/
theorem abs_remainderTerm_three_lt_one {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ} (hq : 2 ≤ cfDen (realNthRoot 3 k) n) :
    |remainderTerm 3 k (realNthRoot 3 k) n| < 1 := by
  set α := realNthRoot 3 k
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have ⟨hpq_pos_int, hpq_lt_int⟩ := prevCfDen_pos_and_lt_of_two_le hirr hq
  have hpq_nonneg : (0 : ℝ) ≤ prevCfDen α n := by exact_mod_cast hpq_pos_int.le
  have ⟨_, hv_lt⟩ := abs_cubicCorrTerm_lt_one_div_cfDen_sq hk hirr n
  have hsum_lt_one : |cubicCorrTerm k α n| + (prevCfDen α n : ℝ) / (cfDen α n : ℝ) < 1 := by
    by_cases hq2 : cfDen α n = 2
    · have hpq1 : prevCfDen α n = 1 := by omega
      rw [hq2] at hv_lt ⊢
      rw [hpq1]
      norm_num at hv_lt ⊢
      linarith
    · have hq3 : (3 : ℝ) ≤ cfDen α n := by exact_mod_cast (by omega : 3 ≤ cfDen α n)
      have hpq_le : (prevCfDen α n : ℝ) ≤ (cfDen α n : ℝ) - 1 := by
        exact_mod_cast (by omega : prevCfDen α n ≤ cfDen α n - 1)
      have hv_lt_inv : |cubicCorrTerm k α n| < 1 / (cfDen α n : ℝ) := by
        refine hv_lt.trans ?_
        rw [div_lt_div_iff₀ (sq_pos_of_pos hq_pos) hq_pos, one_mul, one_mul]
        nlinarith
      have hdiv_le : (prevCfDen α n : ℝ) / (cfDen α n : ℝ) ≤ 1 - 1 / (cfDen α n : ℝ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hq_pos]
        linarith
      linarith
  rw [remainderTerm_three_eq, sub_eq_add_neg, ← neg_add]
  calc |-(cubicCorrTerm k α n + (prevCfDen α n : ℝ) / (cfDen α n : ℝ))|
      = |cubicCorrTerm k α n + (prevCfDen α n : ℝ) / (cfDen α n : ℝ)| := abs_neg _
    _ ≤ |cubicCorrTerm k α n| + |(prevCfDen α n : ℝ) / (cfDen α n : ℝ)| := abs_add_le _ _
    _ = |cubicCorrTerm k α n| + (prevCfDen α n : ℝ) / (cfDen α n : ℝ) := by
        rw [abs_of_nonneg (div_nonneg hpq_nonneg hq_pos.le)]
    _ < 1 := hsum_lt_one

/-- Sharp cubic remainder bounds: for $\alpha = \sqrt[3]{k}$ irrational ($k > 0$) and any
convergent $p_n / q_n$ with $q_n \ge 2$, we have $-1 < R_n < 0$ (both for $x_n > \alpha$ and
for $x_n < \alpha$). -/
theorem remainderTerm_three_mem_Ioo {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ} (hq : 2 ≤ cfDen (realNthRoot 3 k) n) :
    -1 < remainderTerm 3 k (realNthRoot 3 k) n ∧ remainderTerm 3 k (realNthRoot 3 k) n < 0 := by
  set α := realNthRoot 3 k
  have hR_gt : -1 < remainderTerm 3 k α n :=
    (abs_lt.mp (abs_remainderTerm_three_lt_one hk hirr hq)).1
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hq_ge : (2 : ℝ) ≤ cfDen α n := Int.cast_le.mpr hq
  have ⟨hpq_pos_int, _⟩ := prevCfDen_pos_and_lt_of_two_le hirr hq
  have hpq_ge : (1 : ℝ) ≤ prevCfDen α n := by exact_mod_cast hpq_pos_int
  have ⟨_, hv_lt⟩ := abs_cubicCorrTerm_lt_one_div_cfDen_sq hk hirr n
  have h_inv_lt : 1 / (cfDen α n : ℝ) ^ 2 < 1 / (cfDen α n : ℝ) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hq_pos) hq_pos, one_mul, one_mul]
    nlinarith
  have h_inv_le : 1 / (cfDen α n : ℝ) ≤ (prevCfDen α n : ℝ) / (cfDen α n : ℝ) :=
    div_le_div_of_nonneg_right hpq_ge hq_pos.le
  have hneg_le : -cubicCorrTerm k α n ≤ |cubicCorrTerm k α n| := neg_le_abs _
  refine ⟨hR_gt, ?_⟩
  rw [remainderTerm_three_eq]
  linarith

/-- Corollary of Theorem 2.1: for $\alpha = \sqrt[3]{k}$ irrational ($k > 0$) and $q_n \ge 2$,
$b_{n+1} = \lfloor H_n + R_n \rfloor$ and $H_n - 2 < b_{n+1} \le H_n$. -/
theorem partialQuot_three_eq_floor {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ} (hq : 2 ≤ cfDen (realNthRoot 3 k) n) :
    partialQuot (realNthRoot 3 k) (n + 1) =
      ⌊leadingTerm 3 k (realNthRoot 3 k) n + remainderTerm 3 k (realNthRoot 3 k) n⌋ ∧
    leadingTerm 3 k (realNthRoot 3 k) n - 2 < (partialQuot (realNthRoot 3 k) (n + 1) : ℝ) ∧
    (partialQuot (realNthRoot 3 k) (n + 1) : ℝ) ≤ leadingTerm 3 k (realNthRoot 3 k) n := by
  set α := realNthRoot 3 k
  have ⟨hR_gt, hR_lt⟩ := remainderTerm_three_mem_Ioo hk hirr hq
  have hθ := completeQuot_eq_leadingTerm_add_remainderTerm (m := 3) (k := k) (by omega) hk hirr n
  dsimp only at hθ
  refine ⟨?_, ?_, ?_⟩
  · rw [partialQuot_succ, hθ]
  · rw [partialQuot_succ, hθ]
    have h1 : leadingTerm 3 k α n + remainderTerm 3 k α n - 1 <
        (⌊leadingTerm 3 k α n + remainderTerm 3 k α n⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith
  · rw [partialQuot_succ, hθ]
    exact (Int.floor_le _).trans (by linarith)

/-- Theorem 2.2: for $\alpha = \sqrt[3]{k}$ irrational ($k > 0$), $q_n \ge 2$, and
$x_n = p_n / q_n > \alpha$, the next partial quotient $b_{n+1}$ satisfies
$H_n - 2 < b_{n+1} \le H_n$. -/
theorem partialQuot_three_bounds_of_gt {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ} (hq : 2 ≤ cfDen (realNthRoot 3 k) n)
    (hgt : realNthRoot 3 k < ((realNthRoot 3 k).convergent n : ℚ)) :
    leadingTerm 3 k (realNthRoot 3 k) n - 2 < (partialQuot (realNthRoot 3 k) (n + 1) : ℝ) ∧
    (partialQuot (realNthRoot 3 k) (n + 1) : ℝ) ≤ leadingTerm 3 k (realNthRoot 3 k) n := by
  set α := realNthRoot 3 k
  have hR_abs := abs_remainderTerm_three_lt_one hk hirr hq
  have hv_pos : 0 < cubicCorrTerm k α n := cubicCorrTerm_pos_of_gt hk hirr hgt
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have ⟨hpq_pos_int, _⟩ := prevCfDen_pos_and_lt_of_two_le hirr hq
  have hpq_pos : (0 : ℝ) < prevCfDen α n := Int.cast_pos.mpr hpq_pos_int
  have hR_neg : remainderTerm 3 k α n < 0 := by
    rw [remainderTerm_three_eq]
    have hdiv : 0 < (prevCfDen α n : ℝ) / (cfDen α n : ℝ) := div_pos hpq_pos hq_pos
    linarith
  have hR_gt : -1 < remainderTerm 3 k α n := (abs_lt.mp hR_abs).1
  have hθ := completeQuot_eq_leadingTerm_add_remainderTerm (m := 3) (k := k) (by omega) hk hirr n
  dsimp only at hθ
  rw [partialQuot_succ, hθ]
  refine ⟨?_, ?_⟩
  · have h1 : leadingTerm 3 k α n + remainderTerm 3 k α n - 1 <
        (⌊leadingTerm 3 k α n + remainderTerm 3 k α n⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith
  · exact (Int.floor_le _).trans (by linarith)

private lemma completeQuot_three_eq_sub {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) (n : ℕ) :
    let α := realNthRoot 3 k
    completeQuot α n =
      (leadingTerm 3 k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)) -
        cubicCorrTerm k α n := by
  intro α
  have hθ := completeQuot_eq_leadingTerm_add_remainderTerm (m := 3) (k := k) (by omega) hk hirr n
  dsimp only at hθ
  rw [hθ, remainderTerm_three_eq]
  ring

/-- Theorem 2.3 (repaired for convergents from above): for $\alpha = \sqrt[3]{k}$ irrational
($k > 0$), $q_n \ge 2$, and $x_n > \alpha$, we have $0 < V_n < 1$ and
$b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor + \varepsilon_n$ with $\varepsilon_n \in \{-1, 0\}$. -/
theorem partialQuot_three_floor_of_gt {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ} (hq : 2 ≤ cfDen (realNthRoot 3 k) n)
    (hgt : realNthRoot 3 k < ((realNthRoot 3 k).convergent n : ℚ)) :
    ∃ ε : ℤ, ε ∈ ({-1, 0} : Set ℤ) ∧
      partialQuot (realNthRoot 3 k) (n + 1) =
        ⌊leadingTerm 3 k (realNthRoot 3 k) n -
          (prevCfDen (realNthRoot 3 k) n : ℝ) / (cfDen (realNthRoot 3 k) n : ℝ)⌋ + ε := by
  set α := realNthRoot 3 k
  set A_n : ℝ := leadingTerm 3 k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)
  have hv_pos : 0 < cubicCorrTerm k α n := cubicCorrTerm_pos_of_gt hk hirr hgt
  have ⟨_, hv_lt⟩ := abs_cubicCorrTerm_lt_one_div_cfDen_sq hk hirr n
  have hq_ge : (2 : ℝ) ≤ cfDen α n := Int.cast_le.mpr hq
  have hv_lt_one : cubicCorrTerm k α n < 1 := by
    rw [abs_of_pos hv_pos] at hv_lt
    have h4 : (1 : ℝ) / (cfDen α n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by nlinarith)]
      nlinarith
    linarith
  have hθ_eq : completeQuot α n = A_n - cubicCorrTerm k α n := completeQuot_three_eq_sub hk hirr n
  have hfloor_le : ⌊completeQuot α n⌋ ≤ ⌊A_n⌋ :=
    Int.floor_mono (by linarith)
  have hle_floor : ⌊A_n⌋ - 1 ≤ ⌊completeQuot α n⌋ := by
    rw [Int.le_floor, Int.cast_sub, Int.cast_one]
    have h1 : (⌊A_n⌋ : ℝ) ≤ A_n := Int.floor_le A_n
    linarith
  refine ⟨partialQuot α (n + 1) - ⌊A_n⌋, ?_, by ring⟩
  rw [partialQuot_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Precision criterion in Theorem 2.3 (repaired): when $x_n > \alpha$ and
$V_n \le \mathrm{fract}(H_n - q_{n-1}/q_n)$, the ambiguity vanishes ($\varepsilon_n = 0$). -/
theorem partialQuot_three_floor_of_gt_eq_zero {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ}
    (hgt : realNthRoot 3 k < ((realNthRoot 3 k).convergent n : ℚ))
    (hfr : cubicCorrTerm k (realNthRoot 3 k) n ≤
      Int.fract (leadingTerm 3 k (realNthRoot 3 k) n -
        (prevCfDen (realNthRoot 3 k) n : ℝ) / (cfDen (realNthRoot 3 k) n : ℝ))) :
    partialQuot (realNthRoot 3 k) (n + 1) =
      ⌊leadingTerm 3 k (realNthRoot 3 k) n -
        (prevCfDen (realNthRoot 3 k) n : ℝ) / (cfDen (realNthRoot 3 k) n : ℝ)⌋ := by
  set α := realNthRoot 3 k
  set A_n : ℝ := leadingTerm 3 k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)
  have hv_pos : 0 < cubicCorrTerm k α n := cubicCorrTerm_pos_of_gt hk hirr hgt
  have hθ_eq : completeQuot α n = A_n - cubicCorrTerm k α n := completeQuot_three_eq_sub hk hirr n
  rw [partialQuot_succ, hθ_eq]
  apply le_antisymm (Int.floor_mono (by linarith))
  rw [Int.le_floor]
  have hA : (⌊A_n⌋ : ℝ) = A_n - Int.fract A_n := by
    linarith [Int.floor_add_fract A_n]
  linarith

/-- Exact precision characterization in Theorem 2.3 (repaired): for $\alpha = \sqrt[3]{k}$
irrational ($k > 0$) and $x_n > \alpha$, we have
$b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor$ ($\varepsilon_n = 0$) if and only if
$V_n \le \mathrm{fract}(H_n - q_{n-1}/q_n)$. -/
theorem partialQuot_three_floor_of_gt_eq_zero_iff {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ}
    (hgt : realNthRoot 3 k < ((realNthRoot 3 k).convergent n : ℚ)) :
    partialQuot (realNthRoot 3 k) (n + 1) =
      ⌊leadingTerm 3 k (realNthRoot 3 k) n -
        (prevCfDen (realNthRoot 3 k) n : ℝ) / (cfDen (realNthRoot 3 k) n : ℝ)⌋ ↔
    cubicCorrTerm k (realNthRoot 3 k) n ≤
      Int.fract (leadingTerm 3 k (realNthRoot 3 k) n -
        (prevCfDen (realNthRoot 3 k) n : ℝ) / (cfDen (realNthRoot 3 k) n : ℝ)) := by
  set α := realNthRoot 3 k
  set A_n : ℝ := leadingTerm 3 k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)
  refine ⟨fun h => ?_, partialQuot_three_floor_of_gt_eq_zero hk hirr hgt⟩
  have hθ_eq : completeQuot α n = A_n - cubicCorrTerm k α n := completeQuot_three_eq_sub hk hirr n
  rw [partialQuot_succ, hθ_eq] at h
  have hfl : (⌊A_n⌋ : ℝ) ≤ A_n - cubicCorrTerm k α n := by
    rw [← h]
    exact Int.floor_le _
  have hA : (⌊A_n⌋ : ℝ) = A_n - Int.fract A_n := by
    linarith [Int.floor_add_fract A_n]
  linarith

/-- Subsection 2.1 (bounds for convergents from below): for $\alpha = \sqrt[3]{k}$ irrational
($k > 0$), $q_n \ge 2$, and $x_n < \alpha$, $H_n - 2 < b_{n+1} \le H_n$. -/
theorem partialQuot_three_bounds_of_lt {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ} (hq : 2 ≤ cfDen (realNthRoot 3 k) n)
    (hlt : (((realNthRoot 3 k).convergent n : ℚ) : ℝ) < realNthRoot 3 k) :
    leadingTerm 3 k (realNthRoot 3 k) n - 2 < (partialQuot (realNthRoot 3 k) (n + 1) : ℝ) ∧
    (partialQuot (realNthRoot 3 k) (n + 1) : ℝ) ≤ leadingTerm 3 k (realNthRoot 3 k) n := by
  set α := realNthRoot 3 k
  have hv_neg : cubicCorrTerm k α n < 0 := cubicCorrTerm_neg_of_lt hk hirr hlt
  have ⟨_, hv_lt⟩ := abs_cubicCorrTerm_lt_one_div_cfDen_sq hk hirr n
  rw [abs_of_neg hv_neg] at hv_lt
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hq_ge : (2 : ℝ) ≤ cfDen α n := Int.cast_le.mpr hq
  have ⟨hpq_pos_int, _⟩ := prevCfDen_pos_and_lt_of_two_le hirr hq
  have hpq_ge : (1 : ℝ) ≤ prevCfDen α n := by exact_mod_cast hpq_pos_int
  have h_inv_lt : 1 / (cfDen α n : ℝ) ^ 2 < 1 / (cfDen α n : ℝ) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hq_pos) hq_pos, one_mul, one_mul]
    nlinarith
  have h_inv_le : 1 / (cfDen α n : ℝ) ≤ (prevCfDen α n : ℝ) / (cfDen α n : ℝ) :=
    div_le_div_of_nonneg_right hpq_ge hq_pos.le
  have hR_gt : -1 < remainderTerm 3 k α n :=
    (abs_lt.mp (abs_remainderTerm_three_lt_one hk hirr hq)).1
  have hR_neg : remainderTerm 3 k α n < 0 := by
    rw [remainderTerm_three_eq]
    linarith
  have hθ := completeQuot_eq_leadingTerm_add_remainderTerm (m := 3) (k := k) (by omega) hk hirr n
  dsimp only at hθ
  rw [partialQuot_succ, hθ]
  refine ⟨?_, ?_⟩
  · have h1 : leadingTerm 3 k α n + remainderTerm 3 k α n - 1 <
        (⌊leadingTerm 3 k α n + remainderTerm 3 k α n⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith
  · exact (Int.floor_le _).trans (by linarith)

/-- Subsection 2.1 (repaired floor formula for convergents from below): for $\alpha = \sqrt[3]{k}$
irrational ($k > 0$), $q_n \ge 2$, and $x_n < \alpha$, we have $-1 < V_n < 0$ and
$b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor + \varepsilon_n$ with $\varepsilon_n \in \{0, 1\}$. -/
theorem partialQuot_three_floor_of_lt {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ} (hq : 2 ≤ cfDen (realNthRoot 3 k) n)
    (hlt : (((realNthRoot 3 k).convergent n : ℚ) : ℝ) < realNthRoot 3 k) :
    ∃ ε : ℤ, ε ∈ ({0, 1} : Set ℤ) ∧
      partialQuot (realNthRoot 3 k) (n + 1) =
        ⌊leadingTerm 3 k (realNthRoot 3 k) n -
          (prevCfDen (realNthRoot 3 k) n : ℝ) / (cfDen (realNthRoot 3 k) n : ℝ)⌋ + ε := by
  set α := realNthRoot 3 k
  set A_n : ℝ := leadingTerm 3 k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)
  have hv_neg : cubicCorrTerm k α n < 0 := cubicCorrTerm_neg_of_lt hk hirr hlt
  have ⟨_, hv_lt⟩ := abs_cubicCorrTerm_lt_one_div_cfDen_sq hk hirr n
  have hq_ge : (2 : ℝ) ≤ cfDen α n := Int.cast_le.mpr hq
  have hv_gt_neg_one : -1 < cubicCorrTerm k α n := by
    rw [abs_of_neg hv_neg] at hv_lt
    have h4 : (1 : ℝ) / (cfDen α n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by nlinarith)]
      nlinarith
    linarith
  have hθ_eq : completeQuot α n = A_n - cubicCorrTerm k α n := completeQuot_three_eq_sub hk hirr n
  have hle_floor : ⌊A_n⌋ ≤ ⌊completeQuot α n⌋ :=
    Int.floor_mono (by linarith)
  have hfloor_le : ⌊completeQuot α n⌋ ≤ ⌊A_n⌋ + 1 := by
    have hlt_cast : (⌊completeQuot α n⌋ : ℝ) < (⌊A_n⌋ : ℝ) + 2 := by
      have h1 : (⌊completeQuot α n⌋ : ℝ) ≤ completeQuot α n := Int.floor_le _
      have h2 : A_n - 1 < (⌊A_n⌋ : ℝ) := Int.sub_one_lt_floor A_n
      linarith
    have hlt_int : ⌊completeQuot α n⌋ < ⌊A_n⌋ + 2 := by exact_mod_cast hlt_cast
    omega
  refine ⟨partialQuot α (n + 1) - ⌊A_n⌋, ?_, by ring⟩
  rw [partialQuot_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Exact precision characterization in Subsection 2.1 (repaired): for $\alpha = \sqrt[3]{k}$
irrational ($k > 0$) and $x_n < \alpha$, we have
$b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor$ ($\varepsilon_n = 0$) if and only if
$\mathrm{fract}(H_n - q_{n-1}/q_n) - V_n < 1$. -/
theorem partialQuot_three_floor_of_lt_eq_zero_iff {k : ℕ} (hk : 0 < k)
    (hirr : Irrational (realNthRoot 3 k)) {n : ℕ}
    (hlt : (((realNthRoot 3 k).convergent n : ℚ) : ℝ) < realNthRoot 3 k) :
    partialQuot (realNthRoot 3 k) (n + 1) =
      ⌊leadingTerm 3 k (realNthRoot 3 k) n -
        (prevCfDen (realNthRoot 3 k) n : ℝ) / (cfDen (realNthRoot 3 k) n : ℝ)⌋ ↔
    Int.fract (leadingTerm 3 k (realNthRoot 3 k) n -
      (prevCfDen (realNthRoot 3 k) n : ℝ) / (cfDen (realNthRoot 3 k) n : ℝ)) -
      cubicCorrTerm k (realNthRoot 3 k) n < 1 := by
  set α := realNthRoot 3 k
  set A_n : ℝ := leadingTerm 3 k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)
  have hv_neg : cubicCorrTerm k α n < 0 := cubicCorrTerm_neg_of_lt hk hirr hlt
  have hθ_eq : completeQuot α n = A_n - cubicCorrTerm k α n := completeQuot_three_eq_sub hk hirr n
  have hA : (⌊A_n⌋ : ℝ) = A_n - Int.fract A_n := by
    linarith [Int.floor_add_fract A_n]
  rw [partialQuot_succ, hθ_eq]
  refine ⟨fun h => ?_, fun hfr => ?_⟩
  · have hlt_one : A_n - cubicCorrTerm k α n < (⌊A_n - cubicCorrTerm k α n⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    rw [h] at hlt_one
    linarith
  · apply le_antisymm _ (Int.floor_mono (by linarith))
    have hlt_cast : (⌊A_n - cubicCorrTerm k α n⌋ : ℝ) < (⌊A_n⌋ : ℝ) + 1 := by
      have hfl : (⌊A_n - cubicCorrTerm k α n⌋ : ℝ) ≤ A_n - cubicCorrTerm k α n := Int.floor_le _
      linarith
    have hlt_int : ⌊A_n - cubicCorrTerm k α n⌋ < ⌊A_n⌋ + 1 := by exact_mod_cast hlt_cast
    omega

end Papers.arxiv_2603_00571
