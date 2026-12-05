module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, with an
   appendix by Ken Ono, "Dominant Zeros of Nekrasov--Okounkov Polynomials", arXiv:2606.15394,
   https://arxiv.org/abs/2606.15394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15394.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Combinatorial Positivity of Reciprocal Divisor-Sum Coefficients

This module formalizes Appendix B (Ken Ono's combinatorial solution to Challenge 3) of Heim and
Neuhauser's paper, proving under standard Lean axioms that every coefficient $c_m$ of
$C(t) = S(t)^{-1}$ is strictly positive.

## Main declarations

* `Papers.arxiv_2606_15394.onoPSeries`, `onoQSeries`, `onoQ`: the auxiliary formal power series
  $P(t) = (1 + t)/(1 - t) = 1 + 2t + 2t^2 + \cdots$ and $Q(t) = 1 - P(t) S(t) = \sum_{n \ge 1}
  q_n t^n$ in $\mathbb{Z}⟦X⟧$.
* `Papers.arxiv_2606_15394.RowMarkedRect`, `ColoredRect`, `EvenColoredRect`, `OddColoredRect`:
  row-marked rectangles $R_m$ of area $m$, colored row-marked rectangles $X_N$ of area $\le N$,
  and the even-area and odd-area subsets $X_N^+$ and $X_N^-$.
* `Papers.arxiv_2606_15394.onoQ_eq_card_even_sub_odd`: Lemma B.2, expressing $q_n$ for $n \ge 1$
  as $|X_{n+1}^+| - |X_{n+1}^-|$.
* `Papers.arxiv_2606_15394.onoPhi`, `onoPhi_injective`: Lemma B.3, constructing an explicit
  injection $\Phi_N : X_N^- \hookrightarrow X_N^+$ for every $N \ge 2$.
* `Papers.arxiv_2606_15394.onoQ_nonneg`, `coeffC_pos_of_ono`: Theorem B.1 ($q_n \ge 0$ for all
  $n \ge 1$) and Corollary B.4 ($c_m > 0$ for all $m \ge 0$).

## Source correspondence

* Source: Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono,
  *Dominant Zeros of Nekrasov--Okounkov Polynomials*, `arXiv:2606.15394`
  (`HN_Frobenius_13062026.tex`, Appendix B, `app:ono-challenge3`,
  Theorem `thm:ono-q-nonnegative`, Lemmas `lem:ono-signedcount` and `lem:ono-injection`,
  Corollary `cor:ono-c-positive`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15394

open scoped ArithmeticFunction PowerSeries

/-! ### Auxiliary formal power series $P(t)$ and $Q(t)$ -/

/-- The auxiliary formal power series $P(t) = \frac{1+t}{1-t} = 1 + 2t + 2t^2 + \cdots \in
\mathbb{Z}⟦X⟧$. -/
noncomputable def onoPSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 2

theorem onoPSeries_def : onoPSeries = PowerSeries.mk fun n ↦ if n = 0 then 1 else 2 := by
  rfl

@[simp]
theorem coeff_onoPSeries (n : ℕ) :
    PowerSeries.coeff n onoPSeries = if n = 0 then 1 else 2 := by
  exact PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_onoPSeries : PowerSeries.constantCoeff onoPSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_onoPSeries]
  simp

theorem coeff_onoPSeries_pos (n : ℕ) : 0 < PowerSeries.coeff n onoPSeries := by
  rw [coeff_onoPSeries]
  split_ifs <;> decide

/-- The series $P(t)$ satisfies $P(t)(1 - t) = 1 + t$ in $\mathbb{Z}⟦X⟧$. -/
theorem onoPSeries_mul_one_sub_X :
    onoPSeries * (1 - PowerSeries.X) = 1 + PowerSeries.X := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
    ← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_mul_X_pow', coeff_onoPSeries]
  rcases n with _ | _ | n <;> simp

/-- The remainder formal power series $Q(t) = 1 - P(t) S(t) \in \mathbb{Z}⟦X⟧$. -/
noncomputable def onoQSeries : ℤ⟦X⟧ :=
  1 - onoPSeries * divisorAltSeriesZ

theorem onoQSeries_def : onoQSeries = 1 - onoPSeries * divisorAltSeriesZ := by
  rfl

/-- The $n$th coefficient $q_n = [t^n] Q(t)$ of $Q(t) = 1 - P(t) S(t)$. -/
noncomputable def onoQ (n : ℕ) : ℤ :=
  PowerSeries.coeff n onoQSeries

theorem onoQ_def : onoQ = fun n ↦ PowerSeries.coeff n onoQSeries := by
  rfl

theorem onoQ_apply (n : ℕ) : onoQ n = PowerSeries.coeff n onoQSeries := by
  rfl

@[simp]
theorem coeff_onoQSeries (n : ℕ) : PowerSeries.coeff n onoQSeries = onoQ n := by
  rfl

@[simp]
theorem onoQ_zero : onoQ 0 = 0 := by
  rw [onoQ_apply, onoQSeries_def, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, map_mul,
    constantCoeff_onoPSeries, constantCoeff_divisorAltSeriesZ]
  ring

@[simp]
theorem constantCoeff_onoQSeries : PowerSeries.constantCoeff onoQSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_onoQSeries, onoQ_zero]

/-- Negative-coefficient formula for $q_n = -[t^n] P(t) S(t)$ when $n \ge 1$. -/
theorem onoQ_eq_neg_coeff {n : ℕ} (hn : 1 ≤ n) :
    onoQ n =
      -((-1 : ℤ) ^ n * (ArithmeticFunction.sigma 1 (n + 1) : ℤ) +
        2 * ∑ m ∈ Finset.range n, (-1 : ℤ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℤ)) := by
  rw [onoQ_apply, onoQSeries_def, map_sub, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), zero_sub,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
      PowerSeries.coeff i onoPSeries * PowerSeries.coeff j divisorAltSeriesZ]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, coeff_onoPSeries, ↓reduceIte, one_mul, coeff_divisorAltSeriesZ]
  have htail : ∑ m ∈ Finset.range n,
      (if m + 1 = 0 then (1 : ℤ) else 2) *
        ((-1 : ℤ) ^ (n - (m + 1)) * (ArithmeticFunction.sigma 1 (n - (m + 1) + 1) : ℤ)) =
      2 * ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (ArithmeticFunction.sigma 1 (k + 1) : ℤ) := by
    rw [Finset.mul_sum]
    have hsimp : ∑ m ∈ Finset.range n,
        (if m + 1 = 0 then (1 : ℤ) else 2) *
          ((-1 : ℤ) ^ (n - (m + 1)) * (ArithmeticFunction.sigma 1 (n - (m + 1) + 1) : ℤ)) =
        ∑ m ∈ Finset.range n,
          2 * ((-1 : ℤ) ^ (n - 1 - m) * (ArithmeticFunction.sigma 1 (n - 1 - m + 1) : ℤ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Nat.sub_sub, add_comm 1 m]
    rw [hsimp]
    exact Finset.sum_range_reflect (fun k ↦
      2 * ((-1 : ℤ) ^ k * (ArithmeticFunction.sigma 1 (k + 1) : ℤ))) n
  rw [htail, add_comm]

/-- Signed divisor-sum formula for $q_n$ for every $n \ge 1$ (`\eqref{eq:ono-q-signed}` with
$N = n + 1$). -/
theorem onoQ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    onoQ n =
      (-1 : ℤ) ^ (n + 1) * (ArithmeticFunction.sigma 1 (n + 1) : ℤ) +
        2 * ∑ r ∈ Finset.Icc 1 n, (-1 : ℤ) ^ r * (ArithmeticFunction.sigma 1 r : ℤ) := by
  rw [onoQ_eq_neg_coeff hn]
  have hsum : ∑ m ∈ Finset.range n, (-1 : ℤ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℤ) =
      -∑ r ∈ Finset.Icc 1 n, (-1 : ℤ) ^ r * (ArithmeticFunction.sigma 1 r : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun m ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc]
      have hmr := Finset.mem_range.mp hm
      omega
    · intro a _ b _ hab
      dsimp at hab
      omega
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    · intro m _
      rw [pow_succ (-1 : ℤ) m]
      ring
  rw [hsum, pow_succ (-1 : ℤ) n]
  ring

private lemma onoQ_succ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    onoQ (n + 1) = onoQ n + (-1 : ℤ) ^ (n + 2) * (ArithmeticFunction.sigma 1 (n + 2) : ℤ) +
      (-1 : ℤ) ^ (n + 1) * (ArithmeticFunction.sigma 1 (n + 1) : ℤ) := by
  rw [onoQ_of_pos (by omega), onoQ_of_pos hn]
  have hIcc : Finset.Icc 1 (n + 1) = Insert.insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

/-- Verification of the first ten values $q_1, \ldots, q_{10}$. -/
theorem onoQ_one_to_ten :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map onoQ = [1, 0, 3, 4, 10, 14, 21, 23, 28, 34] := by
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have hs4 : ArithmeticFunction.sigma 1 4 = 7 := by decide
  have hs5 : ArithmeticFunction.sigma 1 5 = 6 := by decide
  have hs6 : ArithmeticFunction.sigma 1 6 = 12 := by decide
  have hs7 : ArithmeticFunction.sigma 1 7 = 8 := by decide
  have hs8 : ArithmeticFunction.sigma 1 8 = 15 := by decide
  have hs9 : ArithmeticFunction.sigma 1 9 = 13 := by decide
  have hs10 : ArithmeticFunction.sigma 1 10 = 18 := by decide
  have hs11 : ArithmeticFunction.sigma 1 11 = 12 := by decide
  have h1 : onoQ 1 = 1 := by
    rw [onoQ_of_pos (by decide)]
    norm_num [hs1, hs2]
  have h2 : onoQ 2 = 0 := by
    rw [onoQ_succ_of_pos (by decide), h1]
    norm_num [hs2, hs3]
  have h3 : onoQ 3 = 3 := by
    rw [onoQ_succ_of_pos (by decide), h2]
    norm_num [hs3, hs4]
  have h4 : onoQ 4 = 4 := by
    rw [onoQ_succ_of_pos (by decide), h3]
    norm_num [hs4, hs5]
  have h5 : onoQ 5 = 10 := by
    rw [onoQ_succ_of_pos (by decide), h4]
    norm_num [hs5, hs6]
  have h6 : onoQ 6 = 14 := by
    rw [onoQ_succ_of_pos (by decide), h5]
    norm_num [hs6, hs7]
  have h7 : onoQ 7 = 21 := by
    rw [onoQ_succ_of_pos (by decide), h6]
    norm_num [hs7, hs8]
  have h8 : onoQ 8 = 23 := by
    rw [onoQ_succ_of_pos (by decide), h7]
    norm_num [hs8, hs9]
  have h9 : onoQ 9 = 28 := by
    rw [onoQ_succ_of_pos (by decide), h8]
    norm_num [hs9, hs10]
  have h10 : onoQ 10 = 34 := by
    rw [onoQ_succ_of_pos (by decide), h9]
    norm_num [hs10, hs11]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-! ### Row-marked rectangles $R_m$ and colored sets $X_N, X_N^+, X_N^-$ -/

/-- A row-marked rectangle $(a, b, i) \in R_m$ of height $a \ge 1$, width $b \ge 1$, area
$a b = m$, and marked row $1 \le i \le a$. -/
@[ext]
structure RowMarkedRect (m : ℕ) where
  /-- Height $a \ge 1$ of the rectangle. -/
  a : ℕ
  /-- Width $b \ge 1$ of the rectangle. -/
  b : ℕ
  /-- Index $1 \le i \le a$ of the marked row. -/
  i : ℕ
  ha : 1 ≤ a
  hb : 1 ≤ b
  hab : a * b = m
  hi₁ : 1 ≤ i
  hi₂ : i ≤ a
  deriving DecidableEq

/-- Explicit equivalence between row-marked rectangles of area $m$ and pairs of a divisor
$a \mid m$ and a marked row index in $\mathrm{Fin}\,a$. -/
def rowMarkedRectEquiv (m : ℕ) :
    RowMarkedRect m ≃ Σ a : m.divisors, Fin a.1 where
  toFun x :=
    ⟨⟨x.a, Nat.mem_divisors.mpr ⟨⟨x.b, x.hab.symm⟩, by
        rw [← x.hab]
        exact (Nat.mul_pos x.ha x.hb).ne'⟩⟩,
      ⟨x.i - 1, by dsimp; have := x.hi₁; have := x.hi₂; omega⟩⟩
  invFun p :=
    have hdvd : p.1.1 ∣ m := (Nat.mem_divisors.mp p.1.2).1
    have hm0 : m ≠ 0 := (Nat.mem_divisors.mp p.1.2).2
    have ha0 : p.1.1 ≠ 0 := fun h ↦ by
      rw [h, zero_dvd_iff] at hdvd
      exact hm0 hdvd
    { a := p.1.1
      b := m / p.1.1
      i := p.2.1 + 1
      ha := Nat.pos_of_ne_zero ha0
      hb := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) (Nat.pos_of_ne_zero ha0)
      hab := Nat.mul_div_cancel' hdvd
      hi₁ := Nat.le_add_left 1 p.2.1
      hi₂ := p.2.isLt }
  left_inv x := by
    ext <;> dsimp
    · exact (Nat.eq_div_of_mul_eq_right (by have := x.ha; omega) x.hab).symm
    · have := x.hi₁
      omega
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    exact Sigma.ext (Subtype.ext rfl) (by simp)

instance (m : ℕ) : Fintype (RowMarkedRect m) :=
  Fintype.ofEquiv _ (rowMarkedRectEquiv m).symm

/-- For every $m \ge 1$, the cardinality of $R_m$ equals $\sigma(m)$ (`\eqref{eq:ono-Rm-sigma}`). -/
theorem card_rowMarkedRect_eq_sigma {m : ℕ} (_hm : 1 ≤ m) :
    Fintype.card (RowMarkedRect m) = ArithmeticFunction.sigma 1 m := by
  rw [Fintype.card_congr (rowMarkedRectEquiv m), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort m.divisors (fun a ↦ a), ← ArithmeticFunction.sigma_one_apply]

theorem card_rowMarkedRect (m : ℕ) :
    Fintype.card (RowMarkedRect m) = ArithmeticFunction.sigma 1 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Fintype.card_congr (rowMarkedRectEquiv 0), Fintype.card_sigma]
    simp
  · exact card_rowMarkedRect_eq_sigma hm

/-- A colored row-marked rectangle $(a, b, i, \varepsilon) \in X_N$ of area $ab \le N$ and color
$\varepsilon \in \{0, 1\}$, restricted to $\varepsilon = 0$ on the boundary $ab = N$. -/
@[ext]
structure ColoredRect (N : ℕ) where
  /-- Height $a \ge 1$ of the rectangle. -/
  a : ℕ
  /-- Width $b \ge 1$ of the rectangle. -/
  b : ℕ
  /-- Index $1 \le i \le a$ of the marked row. -/
  i : ℕ
  /-- Color $\varepsilon \in \{0, 1\}$, forced to $0$ when $ab = N$. -/
  eps : Fin 2
  ha : 1 ≤ a
  hb : 1 ≤ b
  hab : a * b ≤ N
  hi₁ : 1 ≤ i
  hi₂ : i ≤ a
  heps : a * b = N → eps = 0
  deriving DecidableEq

/-- Explicit decomposition of colored row-marked rectangles of area $\le N$ by total area
$r \in \{1, \ldots, N\}$. -/
def coloredRectEquiv (N : ℕ) :
    ColoredRect N ≃
      Σ r : Finset.Icc 1 N, RowMarkedRect r.1 × {eps : Fin 2 // r.1 = N → eps = 0} where
  toFun x :=
    ⟨⟨x.a * x.b, Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt (Nat.mul_pos x.ha x.hb), x.hab⟩⟩,
      ⟨{ a := x.a
         b := x.b
         i := x.i
         ha := x.ha
         hb := x.hb
         hab := rfl
         hi₁ := x.hi₁
         hi₂ := x.hi₂ },
       ⟨x.eps, x.heps⟩⟩⟩
  invFun p :=
    { a := p.2.1.a
      b := p.2.1.b
      i := p.2.1.i
      eps := p.2.2.1
      ha := p.2.1.ha
      hb := p.2.1.hb
      hab := by rw [p.2.1.hab]; exact (Finset.mem_Icc.mp p.1.2).2
      hi₁ := p.2.1.hi₁
      hi₂ := p.2.1.hi₂
      heps := fun h ↦ p.2.2.2 (by rw [← p.2.1.hab, h]) }
  left_inv x := by
    ext <;> rfl
  right_inv p := by
    rcases p with ⟨⟨r, hr⟩, ⟨rect, ⟨eps, heps⟩⟩⟩
    obtain ⟨a, b, i, ha, hb, hab, hi₁, hi₂⟩ := rect
    dsimp at hab
    cases hab
    rfl

instance (N : ℕ) : Fintype (ColoredRect N) :=
  Fintype.ofEquiv _ (coloredRectEquiv N).symm

/-- The even-area subset $X_N^+ \subseteq X_N$. -/
abbrev EvenColoredRect (N : ℕ) : Type :=
  {x : ColoredRect N // Even (x.a * x.b)}

/-- The odd-area subset $X_N^- \subseteq X_N$. -/
abbrev OddColoredRect (N : ℕ) : Type :=
  {x : ColoredRect N // Odd (x.a * x.b)}

instance (N : ℕ) : Fintype (EvenColoredRect N) :=
  @Subtype.fintype _ _
    (fun x ↦ decidable_of_iff (x.a * x.b % 2 = 0) Nat.even_iff.symm) _

instance (N : ℕ) : Fintype (OddColoredRect N) :=
  @Subtype.fintype _ _
    (fun x ↦ decidable_of_iff (x.a * x.b % 2 = 1) Nat.odd_iff.symm) _

/-! ### Lemma B.2: Signed count interpretation of $q_n$ -/

private lemma sum_coloredRect_neg_one_pow (N : ℕ) :
    ∑ x : ColoredRect N, (-1 : ℤ) ^ (x.a * x.b) =
      (Fintype.card (EvenColoredRect N) : ℤ) - (Fintype.card (OddColoredRect N) : ℤ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ColoredRect N))
    (fun x ↦ Even (x.a * x.b))]
  have heven : ∑ x ∈ (Finset.univ : Finset (ColoredRect N)).filter (fun x ↦ Even (x.a * x.b)),
      (-1 : ℤ) ^ (x.a * x.b) = (Fintype.card (EvenColoredRect N) : ℤ) := by
    have h1 : ∑ x ∈ (Finset.univ : Finset (ColoredRect N)).filter (fun x ↦ Even (x.a * x.b)),
        (-1 : ℤ) ^ (x.a * x.b) =
        ∑ _ ∈ (Finset.univ : Finset (ColoredRect N)).filter (fun x ↦ Even (x.a * x.b)),
          (1 : ℤ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (Finset.mem_filter.mp hx).2.neg_one_pow
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    rw [Fintype.card_subtype]
  have hodd : ∑ x ∈ (Finset.univ : Finset (ColoredRect N)).filter (fun x ↦ ¬ Even (x.a * x.b)),
      (-1 : ℤ) ^ (x.a * x.b) = -(Fintype.card (OddColoredRect N) : ℤ) := by
    have h1 : ∑ x ∈ (Finset.univ : Finset (ColoredRect N)).filter (fun x ↦ ¬ Even (x.a * x.b)),
        (-1 : ℤ) ^ (x.a * x.b) =
        ∑ _ ∈ (Finset.univ : Finset (ColoredRect N)).filter (fun x ↦ ¬ Even (x.a * x.b)),
          (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hx).2).neg_one_pow
    have hcard : ((Finset.univ : Finset (ColoredRect N)).filter
        (fun x ↦ ¬ Even (x.a * x.b))).card = Fintype.card (OddColoredRect N) := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp [Nat.not_even_iff_odd]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one, hcard]
  rw [heven, hodd, sub_eq_add_neg]

private lemma card_colorSet_eq_one {r N : ℕ} (h : r = N) :
    Fintype.card {eps : Fin 2 // r = N → eps = 0} = 1 := by
  subst h
  refine Fintype.card_eq_one_iff.mpr ⟨⟨0, fun _ ↦ rfl⟩, fun ⟨eps, heps⟩ ↦ ?_⟩
  exact Subtype.ext (heps rfl)

private lemma card_colorSet_eq_two {r N : ℕ} (h : r ≠ N) :
    Fintype.card {eps : Fin 2 // r = N → eps = 0} = 2 := by
  have e : {eps : Fin 2 // r = N → eps = 0} ≃ Fin 2 :=
    { toFun := fun x ↦ x.1
      invFun := fun eps ↦ ⟨eps, fun hr ↦ absurd hr h⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Lemma B.2 (`lem:ono-signedcount`): for every $n \ge 1$, putting $N = n + 1$,
$q_n = |X_N^+| - |X_N^-|$. -/
theorem onoQ_eq_card_even_sub_odd {n : ℕ} (hn : 1 ≤ n) :
    onoQ n =
      (Fintype.card (EvenColoredRect (n + 1)) : ℤ) -
        (Fintype.card (OddColoredRect (n + 1)) : ℤ) := by
  rw [← sum_coloredRect_neg_one_pow (n + 1), onoQ_of_pos hn]
  have hsum : ∑ x : ColoredRect (n + 1), (-1 : ℤ) ^ (x.a * x.b) =
      ∑ r ∈ Finset.Icc 1 (n + 1),
        (Fintype.card {eps : Fin 2 // r = n + 1 → eps = 0} : ℤ) *
          (-1 : ℤ) ^ r * (ArithmeticFunction.sigma 1 r : ℤ) := by
    rw [Fintype.sum_equiv (coloredRectEquiv (n + 1)) (fun x ↦ (-1 : ℤ) ^ (x.a * x.b))
      (fun p ↦ (-1 : ℤ) ^ p.1.1) (fun _ ↦ rfl)]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_rowMarkedRect,
      nsmul_eq_mul, Nat.cast_mul]
    rw [Finset.sum_coe_sort (Finset.Icc 1 (n + 1)) (fun r ↦
      (ArithmeticFunction.sigma 1 r : ℤ) *
        (Fintype.card {eps : Fin 2 // r = n + 1 → eps = 0} : ℤ) * (-1 : ℤ) ^ r)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsum]
  have hIcc : Finset.Icc 1 (n + 1) = Insert.insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), card_colorSet_eq_one rfl, Nat.cast_one, one_mul]
  have hrest : ∑ r ∈ Finset.Icc 1 n,
      (Fintype.card {eps : Fin 2 // r = n + 1 → eps = 0} : ℤ) *
        (-1 : ℤ) ^ r * (ArithmeticFunction.sigma 1 r : ℤ) =
      2 * ∑ r ∈ Finset.Icc 1 n, (-1 : ℤ) ^ r * (ArithmeticFunction.sigma 1 r : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≠ n + 1 := by
      have := (Finset.mem_Icc.mp hr).2
      omega
    rw [card_colorSet_eq_two hrn, Nat.cast_ofNat, mul_assoc]
  rw [hrest]

/-! ### Lemma B.3: Explicit injection $\Phi_N : X_N^- \hookrightarrow X_N^+$ -/

/-- The explicit map $\Phi_N : X_N^- \to X_N^+$ for $N \ge 2$ (`lem:ono-injection`). -/
def onoPhi (N : ℕ) (hN : 2 ≤ N) (x : OddColoredRect N) : EvenColoredRect N :=
  let a := x.1.a
  let b := x.1.b
  let i := x.1.i
  let eps := x.1.eps
  have ha1 : 1 ≤ a := x.1.ha
  have hb1 : 1 ≤ b := x.1.hb
  have hab : a * b ≤ N := x.1.hab
  have hi1 : 1 ≤ i := x.1.hi₁
  have hi2 : i ≤ a := x.1.hi₂
  have hx_odd : Odd (a * b) := x.2
  have ha_odd : Odd a := (Nat.odd_mul.mp hx_odd).1
  have hb_odd : Odd b := (Nat.odd_mul.mp hx_odd).2
  if hb : 1 < b then
    ⟨{ a := a
       b := b - 1
       i := i
       eps := eps
       ha := ha1
       hb := by omega
       hab := by
         calc
           a * (b - 1) ≤ a * b := Nat.mul_le_mul_left a (Nat.sub_le b 1)
           _ ≤ N := hab
       hi₁ := hi1
       hi₂ := hi2
       heps := fun h ↦ by
         have hlt : a * (b - 1) < a * b :=
           Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
         omega },
      by
        have hbe : Even (b - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hb_odd; omega)
        exact hbe.mul_left a⟩
  else if haN : a < N then
    if heps0 : eps = 0 then
      ⟨{ a := a + 1
         b := 1
         i := i
         eps := 0
         ha := by omega
         hb := le_rfl
         hab := by omega
         hi₁ := hi1
         hi₂ := by omega
         heps := fun _ ↦ rfl },
        by
          have hae : Even (a + 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp ha_odd; omega)
          simpa using hae⟩
    else if hi1' : i = 1 then
      ⟨{ a := a + 1
         b := 1
         i := a + 1
         eps := 0
         ha := by omega
         hb := le_rfl
         hab := by omega
         hi₁ := by omega
         hi₂ := le_rfl
         heps := fun _ ↦ rfl },
        by
          have hae : Even (a + 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp ha_odd; omega)
          simpa using hae⟩
    else
      ⟨{ a := a - 1
         b := 1
         i := i - 1
         eps := 1
         ha := by omega
         hb := le_rfl
         hab := by omega
         hi₁ := by omega
         hi₂ := by omega
         heps := fun h ↦ by omega },
        by
          have hae : Even (a - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp ha_odd; omega)
          simpa using hae⟩
  else
    have hb_eq : b = 1 := by omega
    have ha_eq : a = N := by
      have ha_le : a ≤ N := by
        calc
          a = a * 1 := (mul_one a).symm
          _ = a * b := by rw [hb_eq]
          _ ≤ N := hab
      omega
    have hN_odd : Odd N := ha_eq ▸ ha_odd
    have hN3 : 3 ≤ N := by
      have := Nat.odd_iff.mp hN_odd
      omega
    if hi1' : i = 1 then
      ⟨{ a := 1
         b := N - 1
         i := 1
         eps := 1
         ha := le_rfl
         hb := by omega
         hab := by omega
         hi₁ := le_rfl
         hi₂ := le_rfl
         heps := fun h ↦ by omega },
        by
          have hNe : Even (N - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hN_odd; omega)
          simpa using hNe⟩
    else
      ⟨{ a := N - 1
         b := 1
         i := i - 1
         eps := 1
         ha := by omega
         hb := le_rfl
         hab := by omega
         hi₁ := by omega
         hi₂ := by omega
         heps := fun h ↦ by omega },
        by
          have hNe : Even (N - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hN_odd; omega)
          simpa using hNe⟩

private def onoPhiRecover (N : ℕ) (y : EvenColoredRect N) : ℕ × ℕ × ℕ × Fin 2 :=
  if 1 < y.1.b then
    if y.1.a = 1 ∧ y.1.b = N - 1 ∧ y.1.i = 1 ∧ y.1.eps = 1 then (N, 1, 1, 0)
    else (y.1.a, y.1.b + 1, y.1.i, y.1.eps)
  else if y.1.eps = 0 then
    if y.1.i < y.1.a then (y.1.a - 1, 1, y.1.i, 0)
    else (y.1.a - 1, 1, 1, 1)
  else if y.1.a < N - 1 then (y.1.a + 1, 1, y.1.i + 1, 1)
  else (N, 1, y.1.i + 1, 0)

private lemma onoPhiRecover_onoPhi (N : ℕ) (hN : 2 ≤ N) (x : OddColoredRect N) :
    onoPhiRecover N (onoPhi N hN x) = (x.1.a, x.1.b, x.1.i, x.1.eps) := by
  have hx_odd : Odd (x.1.a * x.1.b) := x.2
  have hb_odd : Odd x.1.b := (Nat.odd_mul.mp hx_odd).2
  have ha_odd : Odd x.1.a := (Nat.odd_mul.mp hx_odd).1
  by_cases hb : 1 < x.1.b
  · have hb3 : 3 ≤ x.1.b := by
      have := Nat.odd_iff.mp hb_odd
      omega
    have hnot : ¬ (x.1.a = 1 ∧ x.1.b - 1 = N - 1 ∧ x.1.i = 1 ∧ x.1.eps = 1) := by
      rintro ⟨ha1, hbN, _, heps1⟩
      have hb_eq : x.1.b = N := by omega
      have heps0 : x.1.eps = 0 := x.1.heps (by rw [ha1, hb_eq, one_mul])
      rw [heps0] at heps1
      exact absurd heps1 (by decide)
    have hblt : 1 < x.1.b - 1 := by omega
    simp only [onoPhi, onoPhiRecover, hb, hblt, hnot, ↓reduceDIte, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) (Prod.ext rfl rfl))
  · have hb_eq : x.1.b = 1 := by
      have := x.1.hb
      omega
    by_cases haN : x.1.a < N
    · by_cases heps0 : x.1.eps = 0
      · have hi_lt : x.1.i < x.1.a + 1 := by
          have := x.1.hi₂
          omega
        simp only [onoPhi, onoPhiRecover, hb, haN, heps0, ↓reduceDIte, ↓reduceIte,
          show ¬ (1 < (1 : ℕ)) by decide, hi_lt]
        simp [hb_eq]
      · have heps1 : x.1.eps = 1 := by
          rcases h_eq : x.1.eps with ⟨v, hv⟩
          have hv' : v = 0 ∨ v = 1 := by omega
          rcases hv' with rfl | rfl
          · exact absurd h_eq heps0
          · rfl
        by_cases hi1 : x.1.i = 1
        · simp only [onoPhi, onoPhiRecover, hb, haN, heps0, hi1, ↓reduceDIte, ↓reduceIte,
            show ¬ (1 < (1 : ℕ)) by decide, show ¬ (x.1.a + 1 < x.1.a + 1) by omega]
          simp [hb_eq, heps1]
        · have ha2 : 2 ≤ x.1.a := by
            have := x.1.hi₁
            have := x.1.hi₂
            omega
          have ha_sub : x.1.a - 1 < N - 1 := by omega
          have hi_ge : 1 ≤ x.1.i := x.1.hi₁
          simp only [onoPhi, onoPhiRecover, hb, haN, heps0, hi1, ↓reduceDIte, ↓reduceIte,
            show ¬ (1 < (1 : ℕ)) by decide, show (1 : Fin 2) ≠ 0 by decide, ha_sub]
          ext <;> simp [hb_eq, heps1] <;> omega
    · have ha_eq : x.1.a = N := by
        have hab1 : x.1.a * x.1.b ≤ N := x.1.hab
        rw [hb_eq, mul_one] at hab1
        omega
      have heps0 : x.1.eps = 0 := x.1.heps (by rw [ha_eq, hb_eq, mul_one])
      have hN_odd : Odd N := ha_eq ▸ ha_odd
      have hN3 : 3 ≤ N := by
        have := Nat.odd_iff.mp hN_odd
        omega
      by_cases hi1 : x.1.i = 1
      · have hNlt : 1 < N - 1 := by omega
        simp only [onoPhi, onoPhiRecover, hb, haN, hi1, hNlt, ↓reduceDIte, ↓reduceIte,
          and_self]
        simp [ha_eq, hb_eq, heps0]
      · have hi_ge : 1 ≤ x.1.i := x.1.hi₁
        simp only [onoPhi, onoPhiRecover, hb, haN, hi1, ↓reduceDIte, ↓reduceIte,
          show ¬ (1 < (1 : ℕ)) by decide, show (1 : Fin 2) ≠ 0 by decide,
          show ¬ (N - 1 < N - 1) by omega]
        exact Prod.ext (by simp [ha_eq]) (Prod.ext (by simp [hb_eq])
          (Prod.ext (by simp; omega) (by simp [heps0])))

/-- Lemma B.3 (`lem:ono-injection`): for every $N \ge 2$, $\Phi_N : X_N^- \hookrightarrow X_N^+$
is injective. -/
theorem onoPhi_injective (N : ℕ) (hN : 2 ≤ N) :
    Function.Injective (onoPhi N hN) := by
  intro x y hxy
  have hrec := congrArg (onoPhiRecover N) hxy
  rw [onoPhiRecover_onoPhi N hN x, onoPhiRecover_onoPhi N hN y] at hrec
  rcases Prod.mk.inj hrec with ⟨ha, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hb, hrest'⟩
  rcases Prod.mk.inj hrest' with ⟨hi, heps⟩
  exact Subtype.ext (ColoredRect.ext ha hb hi heps)

/-! ### Theorem B.1 and Corollary B.4: Nonnegativity of $q_n$ and positivity of $c_m$ -/

/-- Theorem B.1 (`thm:ono-q-nonnegative`): for every $n \ge 1$, $q_n \ge 0$. -/
theorem onoQ_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ onoQ n := by
  rw [onoQ_eq_card_even_sub_odd hn]
  have hle := Fintype.card_le_of_injective _ (onoPhi_injective (n + 1) (by omega))
  omega

/-- Generating-function relation $C(t)(1 - Q(t)) = P(t)$ in $\mathbb{Z}⟦X⟧$ (`\eqref{eq:ono-C-PQ}`).
-/
theorem reciprocalDivisorSeriesZ_mul_one_sub_onoQSeries :
    reciprocalDivisorSeriesZ * (1 - onoQSeries) = onoPSeries := by
  rw [onoQSeries_def, sub_sub_cancel, mul_comm onoPSeries divisorAltSeriesZ, ← mul_assoc,
    reciprocalDivisorSeriesZ_mul_divisorAltSeriesZ, one_mul]

/-- Convolution recurrence $c_m = [t^m] P(t) + \sum_{j=1}^m q_j c_{m - j}$ implied by
$C(t)(1 - Q(t)) = P(t)$. -/
theorem coeffC_eq_onoP_add_sum (m : ℕ) :
    coeffC m = PowerSeries.coeff m onoPSeries +
      ∑ j ∈ Finset.Icc 1 m, onoQ j * coeffC (m - j) := by
  have hcoeff := congrArg (PowerSeries.coeff m) reciprocalDivisorSeriesZ_mul_one_sub_onoQSeries
  rw [mul_sub, mul_one, map_sub, coeff_reciprocalDivisorSeriesZ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
      PowerSeries.coeff i reciprocalDivisorSeriesZ * PowerSeries.coeff j onoQSeries] at hcoeff
  have hconv : ∑ i ∈ Finset.range (m + 1),
      PowerSeries.coeff i reciprocalDivisorSeriesZ * PowerSeries.coeff (m - i) onoQSeries =
      ∑ j ∈ Finset.Icc 1 m, onoQ j * coeffC (m - j) := by
    have href : ∑ i ∈ Finset.range (m + 1),
        PowerSeries.coeff i reciprocalDivisorSeriesZ * PowerSeries.coeff (m - i) onoQSeries =
        ∑ j ∈ Finset.range (m + 1), onoQ j * coeffC (m - j) := by
      have hrefl := Finset.sum_range_reflect (fun j ↦
        PowerSeries.coeff (m - j) reciprocalDivisorSeriesZ *
          PowerSeries.coeff j onoQSeries) (m + 1)
      calc
        ∑ i ∈ Finset.range (m + 1),
            PowerSeries.coeff i reciprocalDivisorSeriesZ *
              PowerSeries.coeff (m - i) onoQSeries =
            ∑ i ∈ Finset.range (m + 1),
              PowerSeries.coeff (m - (m + 1 - 1 - i)) reciprocalDivisorSeriesZ *
                PowerSeries.coeff (m + 1 - 1 - i) onoQSeries := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him := Finset.mem_range.mp hi
          rw [show m + 1 - 1 - i = m - i by omega, show m - (m - i) = i by omega]
        _ = ∑ j ∈ Finset.range (m + 1),
              PowerSeries.coeff (m - j) reciprocalDivisorSeriesZ *
                PowerSeries.coeff j onoQSeries := hrefl
        _ = ∑ j ∈ Finset.range (m + 1), onoQ j * coeffC (m - j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [coeff_reciprocalDivisorSeriesZ, coeff_onoQSeries, mul_comm]
    rw [href, Finset.sum_range_succ']
    simp only [Nat.sub_zero, onoQ_zero, zero_mul, add_zero]
    refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc]
      have hkm := Finset.mem_range.mp hk
      omega
    · intro a _ b _ hab
      dsimp at hab
      omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    · intro k _
      dsimp
  rw [hconv] at hcoeff
  linarith

theorem X_dvd_onoQSeries : (PowerSeries.X : ℤ⟦X⟧) ∣ onoQSeries := by
  rw [PowerSeries.X_dvd_iff, constantCoeff_onoQSeries]

theorem coeff_pow_onoQSeries_nonneg :
    ∀ k n : ℕ, 0 ≤ PowerSeries.coeff n (onoQSeries ^ k)
  | 0, n => by
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs <;> norm_num
  | k + 1, n => by
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_nonneg fun p _ ↦ ?_
      refine mul_nonneg (coeff_pow_onoQSeries_nonneg k p.1) ?_
      rw [coeff_onoQSeries]
      rcases Nat.eq_zero_or_pos p.2 with hp0 | hp1
      · simp [hp0]
      · exact onoQ_nonneg hp1

/-- Finite geometric-series truncation identity for $c_m = [t^m] P(t)\sum_{k=0}^m Q(t)^k$. -/
theorem coeffC_eq_sum_pow_onoQSeries (m : ℕ) :
    coeffC m = ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff m (onoPSeries * onoQSeries ^ k) := by
  have hgeom : (1 - onoQSeries) * ∑ k ∈ Finset.range (m + 1), onoQSeries ^ k =
      1 - onoQSeries ^ (m + 1) := by
    have hg := geom_sum_mul onoQSeries (m + 1)
    rw [mul_comm (1 - onoQSeries)]
    linear_combination -hg
  have hprod : ∑ k ∈ Finset.range (m + 1), onoPSeries * onoQSeries ^ k =
      reciprocalDivisorSeriesZ * (1 - onoQSeries ^ (m + 1)) := by
    calc
      ∑ k ∈ Finset.range (m + 1), onoPSeries * onoQSeries ^ k
          = onoPSeries * ∑ k ∈ Finset.range (m + 1), onoQSeries ^ k := by
              rw [Finset.mul_sum]
      _ = (reciprocalDivisorSeriesZ * (1 - onoQSeries)) *
            ∑ k ∈ Finset.range (m + 1), onoQSeries ^ k := by
              rw [reciprocalDivisorSeriesZ_mul_one_sub_onoQSeries]
      _ = reciprocalDivisorSeriesZ *
            ((1 - onoQSeries) * ∑ k ∈ Finset.range (m + 1), onoQSeries ^ k) := by
              rw [mul_assoc]
      _ = reciprocalDivisorSeriesZ * (1 - onoQSeries ^ (m + 1)) := by
              rw [hgeom]
  have hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) ∣
      reciprocalDivisorSeriesZ * onoQSeries ^ (m + 1) :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd X_dvd_onoQSeries (m + 1)) _
  have hzero : PowerSeries.coeff m (reciprocalDivisorSeriesZ * onoQSeries ^ (m + 1)) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hdvd m (Nat.lt_succ_self m)
  have hcoeff := congrArg (PowerSeries.coeff m) hprod
  rw [map_sum, mul_sub, mul_one, map_sub, coeff_reciprocalDivisorSeriesZ, hzero, sub_zero]
    at hcoeff
  exact hcoeff.symm

/-- Corollary B.4 (`cor:ono-c-positive`): for every $m \ge 0$, $c_m > 0$. -/
theorem coeffC_pos_of_ono (m : ℕ) : 0 < coeffC m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rw [coeffC_eq_onoP_add_sum]
      have hP : 0 < PowerSeries.coeff m onoPSeries := coeff_onoPSeries_pos m
      have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 m, onoQ j * coeffC (m - j) := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
        exact mul_nonneg (onoQ_nonneg hj1) (ih (m - j) (by omega)).le
      linarith

end Papers.arxiv_2606_15394

end
