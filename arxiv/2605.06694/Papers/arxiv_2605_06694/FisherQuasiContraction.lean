module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Fabiano, Sedigheh Barootkoob,
   Hossein Lakzian, "Discontinuity at the fixed point in suprametric spaces", arXiv:2605.06694
   (v1), https://arxiv.org/abs/2605.06694v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06694.Continuity

import Mathlib.Tactic

/-!
# Fisher's Quasi-Contraction in Suprametric Spaces

This module formalizes Section 3 of Fabiano, Barootkoob, and Lakzian (`arXiv:2605.06694v1`) on
Fisher-type quasi-contractions in complete suprametric spaces:

1. **Fisher maximum functional**: `Papers.arxiv_2605_06694.fisherMax` and its monotonicity,
   nonnegativity, symmetry, and fixed-point evaluation properties.
2. **Unbounded counterexample for $\rho > 0$**: `Papers.arxiv_2605_06694.counterexampleDist` and
   `Papers.arxiv_2605_06694.fisher_unbounded_counterexample`, showing that without orbit
   boundedness or a smallness constraint on $\rho$, Theorem `\ref{1f}` fails on $(\mathbb{N}, d)$
   with $\rho = 1$, $T(x) = x + 1$, $n = m = 1$, and $\lambda = 1/2$.
3. **Repaired Fisher quasi-contraction theorem and corollaries**:
   `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint` under orbit boundedness,
   `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint_of_small` under the explicit
   smallness condition when $n \ge m$, and
   `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint_metric` in the metric case
   $\rho = 0$.

## Main declarations

- `Papers.arxiv_2605_06694.fisherMax`, `Papers.arxiv_2605_06694.fisherMax_le`,
  `Papers.arxiv_2605_06694.fisherMax_nonneg`, `Papers.arxiv_2605_06694.fisherMax_fixedPoint`.
- `Papers.arxiv_2605_06694.counterexampleDist`,
  `Papers.arxiv_2605_06694.isSuprametric_one_counterexampleDist`,
  `Papers.arxiv_2605_06694.isComplete_counterexampleDist`,
  `Papers.arxiv_2605_06694.fisher_unbounded_counterexample`.
- `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint`,
  `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint_of_small`,
  `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint_metric`.

## Source correspondence

- `supra-net-nsh.tex`:
  - Lines 653–666: `Papers.arxiv_2605_06694.fisherMax`,
    `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint`,
    `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint_of_small`,
    `Papers.arxiv_2605_06694.fisher_quasiContraction_fixedPoint_metric`.
  - Lines 668–740 (proof of `\label{1f}` & counterexample to line 670):
    `Papers.arxiv_2605_06694.fisher_unbounded_counterexample`.

## Formalization Notes

- In Section 3 (`supra-net-nsh.tex`, lines 653–722, Theorem `\ref{1f}`), the statement omits any
  orbit-boundedness or smallness condition on the suprametric constant $\rho \ge 0$, and line 670
  asserts that one may assume $1 - \rho \frac{\lambda}{1 - \lambda} \max_{0 \le i \le n}
  d(T^i x, T^m x) \ne 0$ (and implicitly $> 0$ at lines 675 and 694) by increasing
  $\lambda \in (1/2, 1)$. However, $\lambda \mapsto \frac{\lambda}{1 - \lambda}$ increases to
  $+\infty$ as $\lambda \to 1^-$, so increasing $\lambda$ decreases
  $1 - \rho \frac{\lambda}{1 - \lambda} M_x$ and can make it zero or negative. Without orbit
  boundedness or an explicit smallness hypothesis $\rho \frac{\lambda'}{1 - \lambda'}
  \max_{0 \le r \le n} d(T^r x, T^m x) < 1$ for some $\lambda' \in (1/2, 1)$ with
  $\lambda \le \lambda'$, the theorem fails for $\rho > 0$: on $X = \mathbb{N}$ with
  $d(x, x) = 0$ and $d(x, y) = 4^{|x - y|} \cdot 10^{\max(x, y)}$ ($x \ne y$), $\rho = 1$,
  $T(x) = x + 1$, $n = m = 1$, and $\lambda = 1/2$, all hypotheses of Theorem `\ref{1f}` hold
  yet $T$ has no fixed point (`fisher_unbounded_counterexample`).
-/

public section

open Filter Function Set Suprametric
open scoped Topology

namespace Papers.arxiv_2605_06694

/-! ### Fisher Maximum Functional -/

section FisherMax

variable {X : Type*}

/-- Fisher's maximum over iterate pairs up to orders $n$ and $m$:
$\max\big(\{d(T^i x, T^j y) : 0 \le i \le n,\, 0 \le j \le m\} \cup
\{d(T^i x, T^{i'} x) : 0 \le i, i' \le n\} \cup
\{d(T^j y, T^{j'} y) : 0 \le j, j' \le m\}\big)$. -/
@[expose] def fisherMax (d : X → X → ℝ) (T : X → X) (n m : ℕ) (x y : X) : ℝ :=
  max
    ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦
      (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j ↦ d (T^[i] x) (T^[j] y))
    (max
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i' ↦ d (T^[i] x) (T^[i'] x))
      ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j ↦
        (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j' ↦ d (T^[j] y) (T^[j'] y)))

/-- Definitional unfolding of `fisherMax`. -/
lemma fisherMax_def (d : X → X → ℝ) (T : X → X) (n m : ℕ) :
    fisherMax d T n m = fun x y ↦
      max
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦
          (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j ↦ d (T^[i] x) (T^[j] y))
        (max
          ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦
            (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i' ↦
              d (T^[i] x) (T^[i'] x))
          ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j ↦
            (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j' ↦
              d (T^[j] y) (T^[j'] y))) :=
  rfl

/-- Pointwise evaluation of `fisherMax`. -/
@[simp, grind =]
lemma fisherMax_apply (d : X → X → ℝ) (T : X → X) (n m : ℕ) (x y : X) :
    fisherMax d T n m x y =
      max
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦
          (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j ↦ d (T^[i] x) (T^[j] y))
        (max
          ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦
            (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i' ↦
              d (T^[i] x) (T^[i'] x))
          ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j ↦
            (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j' ↦
              d (T^[j] y) (T^[j'] y))) :=
  rfl

/-- Every cross-orbit distance $d(T^i x, T^j y)$ with $i \le n$ and $j \le m$ is bounded above by
`fisherMax d T n m x y`. -/
lemma le_fisherMax_cross {d : X → X → ℝ} {T : X → X} {n m : ℕ} {x y : X}
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) :
    d (T^[i] x) (T^[j] y) ≤ fisherMax d T n m x y := by
  have hj' : j ∈ Finset.range (m + 1) := Finset.mem_range_succ_iff.mpr hj
  have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range_succ_iff.mpr hi
  refine (Finset.le_sup' (fun j ↦ d (T^[i] x) (T^[j] y)) hj').trans ?_
  refine (Finset.le_sup' (fun i ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
    fun j ↦ d (T^[i] x) (T^[j] y)) hi').trans ?_
  exact le_max_left _ _

/-- Every left self-orbit distance $d(T^i x, T^{i'} x)$ with $i, i' \le n$ is bounded above by
`fisherMax d T n m x y`. -/
lemma le_fisherMax_left {d : X → X → ℝ} {T : X → X} {n m : ℕ} {x y : X}
    {i i' : ℕ} (hi : i ≤ n) (hi' : i' ≤ n) :
    d (T^[i] x) (T^[i'] x) ≤ fisherMax d T n m x y := by
  have h1 : i' ∈ Finset.range (n + 1) := Finset.mem_range_succ_iff.mpr hi'
  have h2 : i ∈ Finset.range (n + 1) := Finset.mem_range_succ_iff.mpr hi
  refine (Finset.le_sup' (fun i' ↦ d (T^[i] x) (T^[i'] x)) h1).trans ?_
  refine (Finset.le_sup' (fun i ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun i' ↦ d (T^[i] x) (T^[i'] x)) h2).trans ?_
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- Every right self-orbit distance $d(T^j y, T^{j'} y)$ with $j, j' \le m$ is bounded above by
`fisherMax d T n m x y`. -/
lemma le_fisherMax_right {d : X → X → ℝ} {T : X → X} {n m : ℕ} {x y : X}
    {j j' : ℕ} (hj : j ≤ m) (hj' : j' ≤ m) :
    d (T^[j] y) (T^[j'] y) ≤ fisherMax d T n m x y := by
  have h1 : j' ∈ Finset.range (m + 1) := Finset.mem_range_succ_iff.mpr hj'
  have h2 : j ∈ Finset.range (m + 1) := Finset.mem_range_succ_iff.mpr hj
  refine (Finset.le_sup' (fun j' ↦ d (T^[j] y) (T^[j'] y)) h1).trans ?_
  refine (Finset.le_sup' (fun j ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
    fun j' ↦ d (T^[j] y) (T^[j'] y)) h2).trans ?_
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Upper bound criterion for `fisherMax`. -/
lemma fisherMax_le {d : X → X → ℝ} {T : X → X} {n m : ℕ} {x y : X} {B : ℝ}
    (h1 : ∀ i ≤ n, ∀ j ≤ m, d (T^[i] x) (T^[j] y) ≤ B)
    (h2 : ∀ i ≤ n, ∀ i' ≤ n, d (T^[i] x) (T^[i'] x) ≤ B)
    (h3 : ∀ j ≤ m, ∀ j' ≤ m, d (T^[j] y) (T^[j'] y) ≤ B) :
    fisherMax d T n m x y ≤ B := by
  refine max_le ?_ (max_le ?_ ?_)
  · refine Finset.sup'_le _ _ fun i hi ↦ Finset.sup'_le _ _ fun j hj ↦ ?_
    exact h1 i (Finset.mem_range_succ_iff.mp hi) j (Finset.mem_range_succ_iff.mp hj)
  · refine Finset.sup'_le _ _ fun i hi ↦ Finset.sup'_le _ _ fun i' hi' ↦ ?_
    exact h2 i (Finset.mem_range_succ_iff.mp hi) i' (Finset.mem_range_succ_iff.mp hi')
  · refine Finset.sup'_le _ _ fun j hj ↦ Finset.sup'_le _ _ fun j' hj' ↦ ?_
    exact h3 j (Finset.mem_range_succ_iff.mp hj) j' (Finset.mem_range_succ_iff.mp hj')

/-- Nonnegativity of `fisherMax` on any suprametric space. -/
lemma fisherMax_nonneg {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (T : X → X) (n m : ℕ) (x y : X) :
    0 ≤ fisherMax d T n m x y :=
  (hd.nonneg x y).trans (le_fisherMax_cross (Nat.zero_le n) (Nat.zero_le m))

/-- Symmetry of `fisherMax` when $d$ is symmetric. -/
lemma fisherMax_symm {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (T : X → X) (n m : ℕ) (x y : X) :
    fisherMax d T n m x y = fisherMax d T m n y x := by
  refine le_antisymm ?_ ?_
  · refine fisherMax_le (fun i hi j hj ↦ ?_) (fun i hi i' hi' ↦ ?_) (fun j hj j' hj' ↦ ?_)
    · rw [hd.symm]
      exact le_fisherMax_cross hj hi
    · exact le_fisherMax_right hi hi'
    · exact le_fisherMax_left hj hj'
  · refine fisherMax_le (fun j hj i hi ↦ ?_) (fun j hj j' hj' ↦ ?_) (fun i hi i' hi' ↦ ?_)
    · rw [hd.symm]
      exact le_fisherMax_cross hi hj
    · exact le_fisherMax_right hj hj'
    · exact le_fisherMax_left hi hi'

/-- At two fixed points $u, v$ of $T$, `fisherMax d T n m u v` collapses to $d(u, v)$. -/
lemma fisherMax_fixedPoint {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X} {u v : X} (hu : T u = u) (hv : T v = v) (n m : ℕ) :
    fisherMax d T n m u v = d u v := by
  refine le_antisymm ?_ ?_
  · refine fisherMax_le (fun i _ j _ ↦ ?_) (fun i _ i' _ ↦ ?_) (fun j _ j' _ ↦ ?_)
    · rw [Function.iterate_fixed hu, Function.iterate_fixed hv]
    · rw [Function.iterate_fixed hu, Function.iterate_fixed hu, hd.self]
      exact hd.nonneg u v
    · rw [Function.iterate_fixed hv, Function.iterate_fixed hv, hd.self]
      exact hd.nonneg u v
  · simpa using le_fisherMax_cross (d := d) (T := T) (Nat.zero_le n) (Nat.zero_le m)

end FisherMax

/-! ### Unbounded Counterexample when $\rho > 0$ -/

section Counterexample

/-- Distance on $\mathbb{N}$ defined by $d(x, x) = 0$ and
$d(x, y) = 4^{|x - y|} \cdot 10^{\max(x, y)}$ for $x \ne y$. -/
def counterexampleDist (x y : ℕ) : ℝ :=
  if x = y then 0 else (4 : ℝ) ^ (max x y - min x y) * (10 : ℝ) ^ (max x y)

/-- Diagonal vanishing of `counterexampleDist`. -/
@[simp, grind =]
lemma counterexampleDist_self (x : ℕ) : counterexampleDist x x = 0 := by
  simp [counterexampleDist]

/-- Off-diagonal formula for `counterexampleDist`. -/
lemma counterexampleDist_of_ne {x y : ℕ} (hxy : x ≠ y) :
    counterexampleDist x y = (4 : ℝ) ^ (max x y - min x y) * (10 : ℝ) ^ (max x y) := by
  simp [counterexampleDist, hxy]

/-- Every pair of distinct natural numbers has `counterexampleDist` at least $40$. -/
lemma forty_le_counterexampleDist_of_ne {x y : ℕ} (hxy : x ≠ y) :
    (40 : ℝ) ≤ counterexampleDist x y := by
  rw [counterexampleDist_of_ne hxy]
  have hlt : min x y < max x y := min_lt_max.mpr hxy
  have hdiff : 1 ≤ max x y - min x y := Nat.sub_pos_of_lt hlt
  have hmax : 1 ≤ max x y := Nat.one_le_of_lt hlt
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (max x y - min x y) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hdiff
  have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ (max x y) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hmax
  nlinarith

/-- `counterexampleDist` is a suprametric on $\mathbb{N}$ with constant $\rho = 1$. -/
theorem isSuprametric_one_counterexampleDist : IsSuprametric 1 counterexampleDist := by
  have hnonneg : ∀ x y : ℕ, 0 ≤ counterexampleDist x y := by
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · rw [counterexampleDist_of_ne hxy]
      positivity
  have heq : ∀ x y : ℕ, counterexampleDist x y = 0 ↔ x = y := by
    intro x y
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hxy
    linarith [forty_le_counterexampleDist_of_ne hxy]
  have hsymm : ∀ x y : ℕ, counterexampleDist x y = counterexampleDist y x := by
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · rw [counterexampleDist_of_ne hxy, counterexampleDist_of_ne (Ne.symm hxy), max_comm, min_comm]
  refine ⟨zero_le_one, hnonneg, heq, hsymm, fun x y z ↦ ?_⟩
  by_cases hxy : x = y
  · simp only [hxy, counterexampleDist_self]
    have hyz := hnonneg y z
    have hzy' := hnonneg z y
    positivity
  by_cases hxz : x = z
  · simp only [hxz, counterexampleDist_self]
    linarith
  by_cases hzy : z = y
  · simp only [hzy, counterexampleDist_self, add_zero, mul_zero]
    exact le_rfl
  have hdiff_le : max x y - min x y ≤ (max x z - min x z) + (max z y - min z y) := by
    omega
  have hmax_le : max x y ≤ max x z + max z y := by
    omega
  have h4 : (4 : ℝ) ^ (max x y - min x y) ≤
      (4 : ℝ) ^ (max x z - min x z) * (4 : ℝ) ^ (max z y - min z y) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hdiff_le
  have h10 : (10 : ℝ) ^ (max x y) ≤ (10 : ℝ) ^ (max x z) * (10 : ℝ) ^ (max z y) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hmax_le
  have hprod : counterexampleDist x y ≤ counterexampleDist x z * counterexampleDist z y := by
    rw [counterexampleDist_of_ne hxy, counterexampleDist_of_ne hxz, counterexampleDist_of_ne hzy]
    calc
      (4 : ℝ) ^ (max x y - min x y) * (10 : ℝ) ^ (max x y)
          ≤ ((4 : ℝ) ^ (max x z - min x z) * (4 : ℝ) ^ (max z y - min z y)) *
              ((10 : ℝ) ^ (max x z) * (10 : ℝ) ^ (max z y)) :=
            mul_le_mul h4 h10 (by positivity) (by positivity)
      _ = ((4 : ℝ) ^ (max x z - min x z) * (10 : ℝ) ^ (max x z)) *
            ((4 : ℝ) ^ (max z y - min z y) * (10 : ℝ) ^ (max z y)) := by ring
  linarith [hnonneg x z, hnonneg z y]

/-- $(\mathbb{N}, \mathrm{counterexampleDist})$ is complete because every Cauchy sequence is
eventually constant. -/
theorem isComplete_counterexampleDist : IsComplete counterexampleDist := by
  intro u hu
  rcases hu 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨u N, ?_⟩
  rw [isSuprametric_one_counterexampleDist.convergesTo_iff_eps]
  intro ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have heq : u n = u N := by
    by_contra hne
    linarith [hN n hn N le_rfl, forty_le_counterexampleDist_of_ne hne]
  rw [heq, counterexampleDist_self]
  exact hε

private lemma eventually_eq_of_convergesTo_counterexampleDist {y : ℕ → ℕ} {z : ℕ}
    (hy : ConvergesTo counterexampleDist y z) :
    ∀ᶠ n in atTop, y n = z := by
  rw [isSuprametric_one_counterexampleDist.convergesTo_iff_eps] at hy
  rcases hy 1 zero_lt_one with ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hne
  linarith [hN n hn, forty_le_counterexampleDist_of_ne hne]

/-- The successor map $T(x) = x + 1$ on $(\mathbb{N}, \mathrm{counterexampleDist})$ satisfies all
three continuity/semicontinuity conditions (i), (ii), and (iii). -/
theorem counterexample_continuity_conditions :
    IsKContinuous counterexampleDist 1 Nat.succ ∧
      (∀ x₀ : ℕ, IsTOrbitallyLowerSemicontinuousAt counterexampleDist Nat.succ
        (disp counterexampleDist Nat.succ) x₀) ∧
      SatisfiesConditionCK counterexampleDist 1 Nat.succ := by
  refine ⟨⟨le_rfl, fun y z hy ↦ ?_⟩, fun x₀ y z _ hy ↦ ?_, ⟨zero_le_one, fun y z hy ↦ ?_⟩⟩
  · rw [isSuprametric_one_counterexampleDist.convergesTo_iff_eps]
    intro ε hε
    rcases Filter.eventually_atTop.mp (eventually_eq_of_convergesTo_counterexampleDist hy) with
      ⟨N, hN⟩
    simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hN
    refine ⟨N, fun n hn ↦ ?_⟩
    simp only [Function.iterate_one]
    rw [hN n hn, counterexampleDist_self]
    exact hε
  · have hev : (fun n ↦ ENNReal.ofReal (disp counterexampleDist Nat.succ (y n))) =ᶠ[atTop]
        fun _ ↦ ENNReal.ofReal (disp counterexampleDist Nat.succ z) :=
      (eventually_eq_of_convergesTo_counterexampleDist hy).mono fun n hn ↦ by simp [hn]
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  · have hev : (fun n ↦ ENNReal.ofReal (disp counterexampleDist Nat.succ (y n))) =ᶠ[atTop]
        fun _ ↦ ENNReal.ofReal (disp counterexampleDist Nat.succ z) :=
      (eventually_eq_of_convergesTo_counterexampleDist hy).mono fun n hn ↦ by simp [hn]
    rw [Filter.limsup_congr hev, Filter.limsup_const, ENNReal.ofReal_one, one_mul]

/-- The successor map $T(x) = x + 1$ on $(\mathbb{N}, \mathrm{counterexampleDist})$ satisfies
Fisher's quasi-contraction inequality with $n = 1$, $m = 1$, and $\lambda = 1 / 2$. -/
theorem counterexample_fisher_contraction (x y : ℕ) :
    counterexampleDist (Nat.succ^[1] x) (Nat.succ^[1] y) ≤
      (1 / 2 : ℝ) * fisherMax counterexampleDist Nat.succ 1 1 x y := by
  simp only [Function.iterate_one]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hne1 : Nat.succ x ≠ Nat.succ y := Nat.succ_ne_succ_iff.mpr hxy.ne
    have hne2 : x ≠ Nat.succ y := by omega
    have hmax1 : max (Nat.succ x) (Nat.succ y) = Nat.succ y :=
      max_eq_right (Nat.succ_le_succ hxy.le)
    have hmin1 : min (Nat.succ x) (Nat.succ y) = Nat.succ x :=
      min_eq_left (Nat.succ_le_succ hxy.le)
    have hmax2 : max x (Nat.succ y) = Nat.succ y := max_eq_right (by omega)
    have hmin2 : min x (Nat.succ y) = x := min_eq_left (by omega)
    have hdiff : max x (Nat.succ y) - min x (Nat.succ y) =
        (max (Nat.succ x) (Nat.succ y) - min (Nat.succ x) (Nat.succ y)) + 1 := by
      omega
    have hrel : counterexampleDist x (Nat.succ y) =
        4 * counterexampleDist (Nat.succ x) (Nat.succ y) := by
      rw [counterexampleDist_of_ne hne2, counterexampleDist_of_ne hne1, hdiff, hmax2, hmax1,
        pow_succ]
      ring
    have hle : counterexampleDist x (Nat.succ y) ≤
        fisherMax counterexampleDist Nat.succ 1 1 x y := by
      simpa using le_fisherMax_cross (d := counterexampleDist) (T := Nat.succ)
        (n := 1) (m := 1) (x := x) (y := y) (i := 0) (j := 1) (by omega) le_rfl
    have hnn : 0 ≤ counterexampleDist (Nat.succ x) (Nat.succ y) :=
      isSuprametric_one_counterexampleDist.nonneg _ _
    linarith
  · simp only [counterexampleDist_self]
    exact mul_nonneg (by norm_num) (fisherMax_nonneg isSuprametric_one_counterexampleDist _ _ _ _ _)
  · have hne1 : Nat.succ x ≠ Nat.succ y := Nat.succ_ne_succ_iff.mpr hyx.ne'
    have hne2 : Nat.succ x ≠ y := by omega
    have hmax1 : max (Nat.succ x) (Nat.succ y) = Nat.succ x :=
      max_eq_left (Nat.succ_le_succ hyx.le)
    have hmin1 : min (Nat.succ x) (Nat.succ y) = Nat.succ y :=
      min_eq_right (Nat.succ_le_succ hyx.le)
    have hmax2 : max (Nat.succ x) y = Nat.succ x := max_eq_left (by omega)
    have hmin2 : min (Nat.succ x) y = y := min_eq_right (by omega)
    have hdiff : max (Nat.succ x) y - min (Nat.succ x) y =
        (max (Nat.succ x) (Nat.succ y) - min (Nat.succ x) (Nat.succ y)) + 1 := by
      omega
    have hrel : counterexampleDist (Nat.succ x) y =
        4 * counterexampleDist (Nat.succ x) (Nat.succ y) := by
      rw [counterexampleDist_of_ne hne2, counterexampleDist_of_ne hne1, hdiff, hmax2, hmax1,
        pow_succ]
      ring
    have hle : counterexampleDist (Nat.succ x) y ≤
        fisherMax counterexampleDist Nat.succ 1 1 x y := by
      simpa using le_fisherMax_cross (d := counterexampleDist) (T := Nat.succ)
        (n := 1) (m := 1) (x := x) (y := y) (i := 1) (j := 0) le_rfl (by omega)
    have hnn : 0 ≤ counterexampleDist (Nat.succ x) (Nat.succ y) :=
      isSuprametric_one_counterexampleDist.nonneg _ _
    linarith

/-- Counterexample to the un-repaired Theorem `\ref{1f}` when $\rho > 0$: $(\mathbb{N}, d)$ is a
complete suprametric space with constant $\rho = 1$, $T(x) = x + 1$ satisfies conditions
(i)–(iii) and Fisher's quasi-contraction inequality with $n = m = 1$ and $\lambda = 1 / 2$,
yet $T$ has no fixed point. -/
theorem fisher_unbounded_counterexample :
    IsSuprametric 1 counterexampleDist ∧
      IsComplete counterexampleDist ∧
      IsKContinuous counterexampleDist 1 Nat.succ ∧
      (∀ x₀ : ℕ, IsTOrbitallyLowerSemicontinuousAt counterexampleDist Nat.succ
        (disp counterexampleDist Nat.succ) x₀) ∧
      SatisfiesConditionCK counterexampleDist 1 Nat.succ ∧
      (∀ x y : ℕ, counterexampleDist (Nat.succ^[1] x) (Nat.succ^[1] y) ≤
        (1 / 2 : ℝ) * fisherMax counterexampleDist Nat.succ 1 1 x y) ∧
      (∀ x : ℕ, Nat.succ x ≠ x) :=
  ⟨isSuprametric_one_counterexampleDist, isComplete_counterexampleDist,
    counterexample_continuity_conditions.1, counterexample_continuity_conditions.2.1,
    counterexample_continuity_conditions.2.2, counterexample_fisher_contraction,
    Nat.succ_ne_self⟩

end Counterexample

/-! ### Repaired Fisher Quasi-Contraction Theorem and Corollaries -/

section FixedPointTheorem

variable {X : Type*}

private lemma fisherMax_iterate_le {d : X → X → ℝ} {T : X → X} {n m p q : ℕ}
    {x : X} {B : ℝ}
    (hB : ∀ u v : ℕ, u ≤ max (p + n) (q + m) → v ≤ max (p + n) (q + m) →
      d (T^[u] x) (T^[v] x) ≤ B) :
    fisherMax d T n m (T^[p] x) (T^[q] x) ≤ B := by
  refine fisherMax_le (fun a ha b hb ↦ ?_) (fun a ha a' ha' ↦ ?_) (fun b hb b' hb' ↦ ?_)
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact hB _ _ (by omega) (by omega)
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact hB _ _ (by omega) (by omega)
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact hB _ _ (by omega) (by omega)

private lemma orbit_cauchy_of_bddAbove {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X} {n m : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hT : ∀ x y : X, d (T^[n] x) (T^[m] y) ≤ lam * fisherMax d T n m x y)
    {x₀ : X} (hbdd : BddAbove (Set.range fun q : ℕ ↦ d x₀ (T^[q] x₀))) :
    IsCauchySeq d (fun q ↦ T^[q] x₀) := by
  rcases hbdd with ⟨M', hM'⟩
  set M := max 0 M'
  have hM0 : 0 ≤ M := le_max_left 0 M'
  have hM : ∀ q : ℕ, d x₀ (T^[q] x₀) ≤ M := fun q ↦
    (hM' ⟨q, rfl⟩).trans (le_max_right 0 M')
  set M₀ := M + M + ρ * M * M
  have hM₀_nn : 0 ≤ M₀ := by
    dsimp [M₀]
    have hρ := hd.rho_nonneg
    positivity
  have hdiam : ∀ p q : ℕ, d (T^[p] x₀) (T^[q] x₀) ≤ M₀ := by
    intro p q
    have hp : d (T^[p] x₀) x₀ ≤ M := by rw [hd.symm]; exact hM p
    have hq : d x₀ (T^[q] x₀) ≤ M := hM q
    have hmul : ρ * d (T^[p] x₀) x₀ * d x₀ (T^[q] x₀) ≤ ρ * M * M := by
      have h1 : ρ * d (T^[p] x₀) x₀ ≤ ρ * M := mul_le_mul_of_nonneg_left hp hd.rho_nonneg
      exact mul_le_mul h1 hq (hd.nonneg x₀ (T^[q] x₀)) (mul_nonneg hd.rho_nonneg hM0)
    linarith [hd.triangle (T^[p] x₀) (T^[q] x₀) x₀]
  set K := max n m
  have hK_pos : 0 < K := lt_of_lt_of_le (Nat.zero_lt_of_lt hn) (le_max_left n m)
  have hiter : ∀ N : ℕ, ∀ p q : ℕ, N * K ≤ p → N * K ≤ q →
      d (T^[p] x₀) (T^[q] x₀) ≤ lam ^ N * M₀ := by
    intro N
    induction N with
    | zero =>
      intro p q _ _
      simpa using hdiam p q
    | succ N ih =>
      intro p q hp hq
      have hpn : n ≤ p := by
        have h1 : K ≤ (N + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos N)
        exact (le_max_left n m).trans (h1.trans hp)
      have hqm : m ≤ q := by
        have h1 : K ≤ (N + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos N)
        exact (le_max_right n m).trans (h1.trans hq)
      have hp' : N * K ≤ p - n := by
        have : N * K + n ≤ p :=
          (Nat.add_le_add_left (le_max_left n m) (N * K)).trans (by rwa [← Nat.succ_mul])
        omega
      have hq' : N * K ≤ q - m := by
        have : N * K + m ≤ q :=
          (Nat.add_le_add_left (le_max_right n m) (N * K)).trans (by rwa [← Nat.succ_mul])
        omega
      have hp_eq : T^[p] x₀ = T^[n] (T^[p - n] x₀) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hpn]
      have hq_eq : T^[q] x₀ = T^[m] (T^[q - m] x₀) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hqm]
      rw [hp_eq, hq_eq]
      have hmax_le : fisherMax d T n m (T^[p - n] x₀) (T^[q - m] x₀) ≤ lam ^ N * M₀ := by
        refine fisherMax_le (fun i _ j _ ↦ ?_) (fun i _ i' _ ↦ ?_) (fun j _ j' _ ↦ ?_)
        · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
          exact ih _ _ (le_trans hp' (Nat.le_add_left _ _)) (le_trans hq' (Nat.le_add_left _ _))
        · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
          exact ih _ _ (le_trans hp' (Nat.le_add_left _ _)) (le_trans hp' (Nat.le_add_left _ _))
        · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
          exact ih _ _ (le_trans hq' (Nat.le_add_left _ _)) (le_trans hq' (Nat.le_add_left _ _))
      calc
        d (T^[n] (T^[p - n] x₀)) (T^[m] (T^[q - m] x₀))
            ≤ lam * fisherMax d T n m (T^[p - n] x₀) (T^[q - m] x₀) := hT _ _
        _ ≤ lam * (lam ^ N * M₀) := mul_le_mul_of_nonneg_left hmax_le hlam0
        _ = lam ^ (N + 1) * M₀ := by rw [pow_succ']; ring
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ lam ^ N * M₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul tendsto_const_nhds
  rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨N, hN⟩
  refine ⟨N * K, fun p hp q hq ↦ ?_⟩
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hlam0 N) hM₀_nn)] at hlt
  exact (hiter N p q hp hq).trans_lt hlt

private lemma fixedPoint_of_convergesTo_orbit {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X}
    (hcont : (∃ k : ℕ, IsKContinuous d k T) ∨
      (∀ x₀ : X, IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) ∨
      (∃ k : ℝ, SatisfiesConditionCK d k T))
    {x₀ u : X} (hu : ConvergesTo d (fun q ↦ T^[q] x₀) u) :
    T u = u := by
  have hdisp : Tendsto (fun q ↦ disp d T (T^[q] x₀)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hd.isCauchySeq_of_convergesTo hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun q hq ↦ ?_⟩
    have hlt := hN q hq (q + 1) (Nat.le_succ_of_le hq)
    dsimp only at hlt
    rw [Function.iterate_succ_apply'] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (disp_nonneg hd T (T^[q] x₀)), disp_apply]
    exact hlt
  rcases hcont with ⟨k, _, hk⟩ | hlsc | hck
  · have h1 : ConvergesTo d (fun q ↦ T^[k - 1] (T^[q] x₀)) u := by
      convert hu.shift (k - 1) using 2 with q
      rw [← Function.iterate_add_apply, Nat.add_comm]
    have h2 : ConvergesTo d (fun q ↦ T^[k] (T^[q] x₀)) (T u) := hk (fun q ↦ T^[q] x₀) u h1
    have h3 : ConvergesTo d (fun q ↦ T^[k] (T^[q] x₀)) u := by
      convert hu.shift k using 2 with q
      rw [← Function.iterate_add_apply, Nat.add_comm]
    exact hd.convergesTo_unique h2 h3
  · exact satisfiesConditionCAt_of_orbitallyLsc hd (hlsc x₀) (fun q ↦ T^[q] x₀) u
      (fun q ↦ ⟨q, rfl⟩) hu hdisp
  · rcases hck with ⟨k, hck⟩
    exact satisfiesConditionCAt_of_conditionCK hd hck x₀ (fun q ↦ T^[q] x₀) u
      (fun q ↦ ⟨q, rfl⟩) hu hdisp

/-- Repaired Theorem `\ref{1f}` (Fisher's quasi-contraction theorem in complete suprametric
spaces): on a nonempty complete suprametric space $(X, d)$ with constant $\rho \ge 0$, if
$T : X \to X$ satisfies $d(T^n x, T^m y) \le \lambda \, \mathrm{fisherMax}(d, T, n, m, x, y)$
for fixed $n, m \ge 1$ and $\lambda \in [0, 1)$, all forward $T$-orbits are $d$-bounded, and at
least one of conditions (i)–(iii) holds, then $T$ has a unique fixed point $u \in X$ and
$T^q x_0 \to u$ for every $x_0 \in X$. -/
theorem fisher_quasiContraction_fixedPoint [Nonempty X] {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {T : X → X}
    {n m : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hT : ∀ x y : X, d (T^[n] x) (T^[m] y) ≤ lam * fisherMax d T n m x y)
    (hbdd : ∀ x : X, BddAbove (Set.range fun q : ℕ ↦ d x (T^[q] x)))
    (hcont : (∃ k : ℕ, IsKContinuous d k T) ∨
      (∀ x₀ : X, IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) ∨
      (∃ k : ℝ, SatisfiesConditionCK d k T)) :
    ∃! u : X, T u = u ∧ ∀ x₀ : X, ConvergesTo d (fun q ↦ T^[q] x₀) u := by
  have hexists : ∀ x₀ : X, ∃ u : X, T u = u ∧ ConvergesTo d (fun q ↦ T^[q] x₀) u := by
    intro x₀
    rcases hcomp _ (orbit_cauchy_of_bddAbove hd hn hlam0 hlam1 hT (hbdd x₀)) with ⟨u, hu⟩
    exact ⟨u, fixedPoint_of_convergesTo_orbit hd hcont hu, hu⟩
  have hunique : ∀ u v : X, T u = u → T v = v → u = v := by
    intro u v hu hv
    have hle : d u v ≤ lam * d u v := by
      calc
        d u v = d (T^[n] u) (T^[m] v) := by
          rw [Function.iterate_fixed hu, Function.iterate_fixed hv]
        _ ≤ lam * fisherMax d T n m u v := hT u v
        _ = lam * d u v := by rw [fisherMax_fixedPoint hd hu hv n m]
    have h0 : d u v ≤ 0 := by nlinarith [hd.nonneg u v]
    exact hd.eq_zero_iff.mp (le_antisymm h0 (hd.nonneg u v))
  rcases hexists (Classical.arbitrary X) with ⟨u, hu_fix, _⟩
  refine ⟨u, ⟨hu_fix, fun x₀ ↦ ?_⟩, fun v hv ↦ hunique v u hv.1 hu_fix⟩
  rcases hexists x₀ with ⟨u₀, hu₀_fix, hu₀_conv⟩
  rwa [hunique u₀ u hu₀_fix hu_fix] at hu₀_conv

private lemma bddAbove_orbit_of_small {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X} {n m : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m) (hmn : m ≤ n)
    {lam : ℝ} (_hlam1 : lam < 1)
    (hT : ∀ x y : X, d (T^[n] x) (T^[m] y) ≤ lam * fisherMax d T n m x y)
    (hsmall : ∃ lam' ∈ Set.Ioo (1 / 2 : ℝ) 1, lam ≤ lam' ∧
      ∀ x : X, ρ * (lam' / (1 - lam')) *
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦
          d (T^[r] x) (T^[m] x)) < 1)
    (x : X) :
    BddAbove (Set.range fun q : ℕ ↦ d x (T^[q] x)) := by
  classical
  rcases hsmall with ⟨μ, ⟨hμ_half, hμ_one⟩, hlam_le, hρ_small⟩
  have hμ_pos : 0 < μ := by linarith
  have h1μ_pos : 0 < 1 - μ := by linarith
  have hTμ : ∀ a b : X, d (T^[n] a) (T^[m] b) ≤ μ * fisherMax d T n m a b := fun a b ↦
    (hT a b).trans (mul_le_mul_of_nonneg_right hlam_le (fisherMax_nonneg hd T n m a b))
  set Mx := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦ d (T^[r] x) (T^[m] x)
  have hMx_nn : 0 ≤ Mx :=
    (hd.nonneg (T^[0] x) (T^[m] x)).trans
      (Finset.le_sup' (fun r ↦ d (T^[r] x) (T^[m] x))
        (Finset.mem_range_succ_iff.mpr (Nat.zero_le n)))
  have hMx_le : ∀ r ≤ n, d (T^[r] x) (T^[m] x) ≤ Mx := fun r hr ↦
    Finset.le_sup' (fun r ↦ d (T^[r] x) (T^[m] x)) (Finset.mem_range_succ_iff.mpr hr)
  set Δ := 1 - ρ * (μ / (1 - μ)) * Mx
  have hΔ_pos : 0 < Δ := by linarith [hρ_small x]
  set B := max ((μ / (1 - μ)) * Mx) (((μ / (1 - μ)) * Mx) / Δ)
  have hratio_gt : 1 < μ / (1 - μ) := by
    rw [one_lt_div h1μ_pos]
    linarith
  have hMx_le_B : Mx ≤ B := by
    calc
      Mx = 1 * Mx := (one_mul Mx).symm
      _ ≤ (μ / (1 - μ)) * Mx := mul_le_mul_of_nonneg_right hratio_gt.le hMx_nn
      _ ≤ B := le_max_left _ _
  by_contra hnot_bdd
  have hex : ∃ q : ℕ, B < d (T^[q] x) (T^[m] x) := by
    by_contra hall
    push Not at hall
    refine hnot_bdd ⟨d x (T^[m] x) + B + ρ * d x (T^[m] x) * B, ?_⟩
    rintro _ ⟨q, rfl⟩
    have hq : d (T^[m] x) (T^[q] x) ≤ B := by rw [hd.symm]; exact hall q
    have hmul : ρ * d x (T^[m] x) * d (T^[m] x) (T^[q] x) ≤ ρ * d x (T^[m] x) * B :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg hd.rho_nonneg (hd.nonneg _ _))
    linarith [hd.triangle x (T^[q] x) (T^[m] x)]
  set N := Nat.find hex
  have hN_gt : B < d (T^[N] x) (T^[m] x) := Nat.find_spec hex
  have hN_min : ∀ r < N, d (T^[r] x) (T^[m] x) ≤ B := fun r hr ↦ not_lt.mp (Nat.find_min hex hr)
  have hN_gt_n : n < N := by
    by_contra hle
    push Not at hle
    linarith [hMx_le N hle]
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.zero_lt_of_lt hn) hN_gt_n.le
  have h3 : ∀ r < N, d (T^[r] x) (T^[m] x) < d (T^[N] x) (T^[m] x) := fun r hr ↦
    (hN_min r hr).trans_lt hN_gt
  have hkey : (1 + ρ * d (T^[N] x) (T^[m] x)) * (μ * Mx) < (1 - μ) * d (T^[N] x) (T^[m] x) := by
    have hdiv : ((μ / (1 - μ)) * Mx) / Δ < d (T^[N] x) (T^[m] x) :=
      (le_max_right _ _).trans_lt hN_gt
    rw [div_lt_iff₀ hΔ_pos] at hdiv
    have hmul1 : (μ / (1 - μ)) * Mx * (1 - μ) = μ * Mx := by
      field_simp [h1μ_pos.ne']
    have hmul2 : d (T^[N] x) (T^[m] x) * Δ * (1 - μ) =
        (1 - μ) * d (T^[N] x) (T^[m] x) - ρ * d (T^[N] x) (T^[m] x) * (μ * Mx) := by
      dsimp [Δ]
      field_simp [h1μ_pos.ne']
    nlinarith [mul_lt_mul_of_pos_right hdiv h1μ_pos]
  have h5 : ∀ r ≤ n, ∀ i < N, μ * d (T^[r] x) (T^[i] x) < d (T^[N] x) (T^[m] x) := by
    intro r hr i hi
    have htri := hd.triangle (T^[r] x) (T^[i] x) (T^[m] x)
    rw [hd.symm (T^[m] x) (T^[i] x)] at htri
    have h1 : d (T^[r] x) (T^[m] x) ≤ Mx := hMx_le r hr
    have h2 : d (T^[i] x) (T^[m] x) ≤ d (T^[N] x) (T^[m] x) := (h3 i hi).le
    have hprod : ρ * d (T^[r] x) (T^[m] x) * d (T^[i] x) (T^[m] x) ≤
        ρ * Mx * d (T^[N] x) (T^[m] x) := by
      have ha : ρ * d (T^[r] x) (T^[m] x) ≤ ρ * Mx := mul_le_mul_of_nonneg_left h1 hd.rho_nonneg
      exact mul_le_mul ha h2 (hd.nonneg _ _) (mul_nonneg hd.rho_nonneg hMx_nn)
    have hbound : d (T^[r] x) (T^[i] x) ≤
        d (T^[N] x) (T^[m] x) + (1 + ρ * d (T^[N] x) (T^[m] x)) * Mx := by
      linarith
    have hmulμ := mul_le_mul_of_nonneg_left hbound hμ_pos.le
    nlinarith
  have hN_ne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN_pos⟩
  set W := (Finset.range N).sup' hN_ne fun r ↦ (Finset.range N).sup' hN_ne fun i ↦
    d (T^[r] x) (T^[i] x)
  have hW_le : ∀ r < N, ∀ i < N, d (T^[r] x) (T^[i] x) ≤ W := fun r hr i hi ↦
    (Finset.le_sup' (fun i ↦ d (T^[r] x) (T^[i] x)) (Finset.mem_range.mpr hi)).trans
      (Finset.le_sup' (fun r ↦ (Finset.range N).sup' hN_ne fun i ↦ d (T^[r] x) (T^[i] x))
        (Finset.mem_range.mpr hr))
  have h6 : ∀ r < N, ∀ i < N, μ * d (T^[r] x) (T^[i] x) < d (T^[N] x) (T^[m] x) := by
    have hltW : μ * W < d (T^[N] x) (T^[m] x) := by
      by_contra hleW
      push Not at hleW
      have hW_pos : 0 < W := by
        have hN_pos' : 0 < d (T^[N] x) (T^[m] x) := lt_of_le_of_lt (by linarith) hN_gt
        nlinarith
      have hall_lt : ∀ r ∈ Finset.range N, ∀ i ∈ Finset.range N, d (T^[r] x) (T^[i] x) < W := by
        intro r hr i hi
        rw [Finset.mem_range] at hr hi
        by_cases hrn : r ≤ n
        · have := (h5 r hrn i hi).trans_le hleW
          exact lt_of_mul_lt_mul_left this hμ_pos.le
        by_cases hin : i ≤ n
        · rw [hd.symm]
          have := (h5 i hin r hr).trans_le hleW
          exact lt_of_mul_lt_mul_left this hμ_pos.le
        push Not at hrn hin
        have hr_eq : T^[r] x = T^[n] (T^[r - n] x) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hrn.le]
        have hi_eq : T^[i] x = T^[m] (T^[i - m] x) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (hmn.trans hin.le)]
        have hfmax : fisherMax d T n m (T^[r - n] x) (T^[i - m] x) ≤ W :=
          fisherMax_iterate_le fun u v hu hv ↦ hW_le u (by omega) v (by omega)
        calc
          d (T^[r] x) (T^[i] x) = d (T^[n] (T^[r - n] x)) (T^[m] (T^[i - m] x)) := by
            rw [hr_eq, hi_eq]
          _ ≤ μ * fisherMax d T n m (T^[r - n] x) (T^[i - m] x) := hTμ _ _
          _ ≤ μ * W := mul_le_mul_of_nonneg_left hfmax hμ_pos.le
          _ < W := by nlinarith
      have hcontra : W < W :=
        (Finset.sup'_lt_iff hN_ne).mpr fun r hr ↦ (Finset.sup'_lt_iff hN_ne).mpr (hall_lt r hr)
      exact lt_irrefl W hcontra
    intro r hr i hi
    exact (mul_le_mul_of_nonneg_left (hW_le r hr i hi) hμ_pos.le).trans_lt hltW
  have hN_top : ∀ j ≤ m, μ * d (T^[N] x) (T^[j] x) < d (T^[N] x) (T^[m] x) := by
    intro j hj
    have htri := hd.triangle (T^[N] x) (T^[j] x) (T^[m] x)
    rw [hd.symm (T^[m] x) (T^[j] x)] at htri
    have hj_le : d (T^[j] x) (T^[m] x) ≤ Mx := hMx_le j (hj.trans hmn)
    have hprod : ρ * d (T^[N] x) (T^[m] x) * d (T^[j] x) (T^[m] x) ≤
        ρ * d (T^[N] x) (T^[m] x) * Mx :=
      mul_le_mul_of_nonneg_left hj_le (mul_nonneg hd.rho_nonneg (hd.nonneg _ _))
    have hbound : d (T^[N] x) (T^[j] x) ≤
        d (T^[N] x) (T^[m] x) + (1 + ρ * d (T^[N] x) (T^[m] x)) * Mx := by
      linarith
    have hmulμ := mul_le_mul_of_nonneg_left hbound hμ_pos.le
    nlinarith
  set W' := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun u ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun v ↦ d (T^[u] x) (T^[v] x)
  have hW'_le : ∀ u ≤ N, ∀ v ≤ N, d (T^[u] x) (T^[v] x) ≤ W' := fun u hu v hv ↦
    (Finset.le_sup' (fun v ↦ d (T^[u] x) (T^[v] x)) (Finset.mem_range_succ_iff.mpr hv)).trans
      (Finset.le_sup' (fun u ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        fun v ↦ d (T^[u] x) (T^[v] x)) (Finset.mem_range_succ_iff.mpr hu))
  have hNm_pos : 0 < d (T^[N] x) (T^[m] x) := lt_of_le_of_lt (by linarith) hN_gt
  have hW'_pos : 0 < W' := hNm_pos.trans_le (hW'_le N le_rfl m (by omega))
  set Mstar := max W' (d (T^[N] x) (T^[m] x) / μ)
  have hMstar_pos : 0 < Mstar := lt_of_lt_of_le hW'_pos (le_max_left _ _)
  have hN_right : ∀ v < N, d (T^[N] x) (T^[v] x) < Mstar := by
    intro v hv_lt
    by_cases hvm : v ≤ m
    · exact ((lt_div_iff₀' hμ_pos).mpr (hN_top v hvm)).trans_le (le_max_right _ _)
    · push Not at hvm
      have hN_eq : T^[N] x = T^[n] (T^[N - n] x) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
      have hv_eq : T^[v] x = T^[m] (T^[v - m] x) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
      have hfmax : fisherMax d T n m (T^[N - n] x) (T^[v - m] x) ≤ W' :=
        fisherMax_iterate_le fun a b ha hb ↦ hW'_le a (by omega) b (by omega)
      have hltW' : d (T^[N] x) (T^[v] x) < W' := by
        calc
          d (T^[N] x) (T^[v] x) = d (T^[n] (T^[N - n] x)) (T^[m] (T^[v - m] x)) := by
            rw [hN_eq, hv_eq]
          _ ≤ μ * fisherMax d T n m (T^[N - n] x) (T^[v - m] x) := hTμ _ _
          _ ≤ μ * W' := mul_le_mul_of_nonneg_left hfmax hμ_pos.le
          _ < W' := by nlinarith
      exact hltW'.trans_le (le_max_left _ _)
  have hW'_lt_Mstar : W' < Mstar := by
    refine (Finset.sup'_lt_iff Finset.nonempty_range_add_one).mpr fun u hu ↦
      (Finset.sup'_lt_iff Finset.nonempty_range_add_one).mpr fun v hv ↦ ?_
    rw [Finset.mem_range_succ_iff] at hu hv
    rcases lt_or_eq_of_le hu with hu_lt | rfl
    · rcases lt_or_eq_of_le hv with hv_lt | rfl
      · exact ((lt_div_iff₀' hμ_pos).mpr (h6 u hu_lt v hv_lt)).trans_le (le_max_right _ _)
      · rw [hd.symm]
        exact hN_right u hu_lt
    · rcases lt_or_eq_of_le hv with hv_lt | rfl
      · exact hN_right v hv_lt
      · rw [hd.self]
        exact hMstar_pos
  have hW'_lt_div : W' < d (T^[N] x) (T^[m] x) / μ := by
    rcases lt_max_iff.mp hW'_lt_Mstar with h1 | h2
    · exact absurd h1 (lt_irrefl W')
    · exact h2
  have hμW'_lt : μ * W' < d (T^[N] x) (T^[m] x) := (lt_div_iff₀' hμ_pos).mp hW'_lt_div
  have hN_eq : T^[N] x = T^[n] (T^[N - n] x) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
  have hfmax0 : fisherMax d T n m (T^[N - n] x) (T^[0] x) ≤ W' :=
    fisherMax_iterate_le fun a b ha hb ↦ hW'_le a (by omega) b (by omega)
  have hfinal : d (T^[N] x) (T^[m] x) ≤ μ * W' := by
    calc
      d (T^[N] x) (T^[m] x) = d (T^[n] (T^[N - n] x)) (T^[m] (T^[0] x)) := by
        rw [hN_eq]; rfl
      _ ≤ μ * fisherMax d T n m (T^[N - n] x) (T^[0] x) := hTμ _ _
      _ ≤ μ * W' := mul_le_mul_of_nonneg_left hfmax0 hμ_pos.le
  linarith

/-- Smallness corollary to Theorem `\ref{1f}`: when $n \ge m$ and there exists
$\lambda' \in (1/2, 1)$ with $\lambda \le \lambda'$ such that
$\rho \frac{\lambda'}{1 - \lambda'} \max_{0 \le r \le n} d(T^r x, T^m x) < 1$ for all $x \in X$,
every forward orbit is bounded and $T$ has a unique fixed point to which all Picard orbits
converge. -/
theorem fisher_quasiContraction_fixedPoint_of_small [Nonempty X] {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {T : X → X}
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hT : ∀ x y : X, d (T^[n] x) (T^[m] y) ≤ lam * fisherMax d T n m x y)
    (hsmall : ∃ lam' ∈ Set.Ioo (1 / 2 : ℝ) 1, lam ≤ lam' ∧
      ∀ x : X, ρ * (lam' / (1 - lam')) *
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦
          d (T^[r] x) (T^[m] x)) < 1)
    (hcont : (∃ k : ℕ, IsKContinuous d k T) ∨
      (∀ x₀ : X, IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) ∨
      (∃ k : ℝ, SatisfiesConditionCK d k T)) :
    ∃! u : X, T u = u ∧ ∀ x₀ : X, ConvergesTo d (fun q ↦ T^[q] x₀) u :=
  fisher_quasiContraction_fixedPoint hd hcomp hn hm hlam0 hlam1 hT
    (bddAbove_orbit_of_small hd hn hm hmn hlam1 hT hsmall) hcont

/-- Metric corollary ($\rho = 0$) to Theorem `\ref{1f}`: on any nonempty complete metric space
(`IsSuprametric 0 d`), Fisher's quasi-contraction condition for any $n, m \ge 1$ automatically
implies orbit boundedness and existence of a unique globally attracting fixed point under any of
conditions (i)–(iii). -/
theorem fisher_quasiContraction_fixedPoint_metric [Nonempty X] {d : X → X → ℝ}
    (hd : IsSuprametric 0 d) (hcomp : IsComplete d) {T : X → X}
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hT : ∀ x y : X, d (T^[n] x) (T^[m] y) ≤ lam * fisherMax d T n m x y)
    (hcont : (∃ k : ℕ, IsKContinuous d k T) ∨
      (∀ x₀ : X, IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) ∨
      (∃ k : ℝ, SatisfiesConditionCK d k T)) :
    ∃! u : X, T u = u ∧ ∀ x₀ : X, ConvergesTo d (fun q ↦ T^[q] x₀) u := by
  have hsmall : ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q → q ≤ p →
      (∀ x y : X, d (T^[p] x) (T^[q] y) ≤ lam * fisherMax d T p q x y) →
      ∃! u : X, T u = u ∧ ∀ x₀ : X, ConvergesTo d (fun r ↦ T^[r] x₀) u := by
    intro p q hp hq hqp hTpq
    refine fisher_quasiContraction_fixedPoint_of_small hd hcomp hp hq hqp hlam0 hlam1 hTpq ?_ hcont
    refine ⟨max (3 / 4) lam, ⟨?_, ?_⟩, le_max_right _ _, fun x ↦ by simp⟩
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · exact max_lt (by norm_num) hlam1
  rcases le_total m n with hmn | hnm
  · exact hsmall n m hn hm hmn hT
  · refine hsmall m n hm hn hnm fun x y ↦ ?_
    rw [hd.symm, fisherMax_symm hd T m n x y]
    exact hT y x

end FixedPointTheorem

end Papers.arxiv_2605_06694
