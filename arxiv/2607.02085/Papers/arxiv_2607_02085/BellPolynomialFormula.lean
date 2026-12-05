module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import Papers.arxiv_2607_02085.GeneratingFunctions
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.FaaDiBruno
public import PaperLib.Combinatorics.Enumerative.AssociatedStirling

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bell Polynomial Closed-Form Formula for $r_2(n, k)$ (Section 6)

Formalization of Section 6 (`\label{BellP}`, Definition 13, Theorems 14–15, Remark 16, and
Example 17) from `SnailRaceProblem_with_author_details.tex` (`lines 510–644`) of Yu Chen and
Wenxiang Zhu, *A Snail Race Problem* (`arXiv:2607.02085`), deriving a second closed-form formula for
$r_2(n, k)$ in terms of incomplete (partial) exponential Bell polynomials
`Combinatorics.incompleteBellPoly` and $2$-associated Stirling numbers `Nat.stirlingSecondAssoc2`.

## Main declarations

- `Papers.arxiv_2607_02085.incompleteBellPoly_eq_paper_sum`,
  `Papers.arxiv_2607_02085.bellUnitFromTwo`: multinomial-partition form `\eqref{bellp01}` of
  partial Bell polynomials and the shifted unit sequence $(0, 1, 1, \dots)$.
- `Papers.arxiv_2607_02085.faaDiBruno_formula`,
  `faaDiBruno_piAntidiag_formula`: Faà di Bruno's formula (Theorem 14, `\eqref{faa}`).
- `Papers.arxiv_2607_02085.iteratedDeriv_one_sub_inv_pow`,
  `Papers.arxiv_2607_02085.iteratedDeriv_exp_sub_one_sub_pow`,
  `Papers.arxiv_2607_02085.incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2`:
  Leibniz factors and identification $B_{i, k}(0, 1, 1, \dots) = S_2(i, k)$.
- `Papers.arxiv_2607_02085.snailRaceCount_two_eq_sum_incompleteBellPoly`,
  `Papers.arxiv_2607_02085.snailRaceCount_two_eq_sum_stirlingSecondAssoc2`,
  `Papers.arxiv_2607_02085.snailRaceCount_two_eq_sum_incompleteBellPoly_of_algebra`: Theorem 15
  (`\label{thm-formula2}`, `\eqref{bellp05}`).
- `Papers.arxiv_2607_02085.remark_incompleteBellPoly_eq_zero_of_no_solution`,
  `Papers.arxiv_2607_02085.remark_bellUnitFromTwo_no_solution_of_lt_two_mul`,
  `Papers.arxiv_2607_02085.remark_bellUnitFromTwo_eq_zero_of_lt_two_mul`,
  `Papers.arxiv_2607_02085.example_bellPoly_k1`,
  `Papers.arxiv_2607_02085.example_bellPoly_k2_n6`: Remark 16 and Example 17 (1)–(2).

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - Definition 13 (`\label{def-BellP}`, `\eqref{bellp01}`, `\eqref{bellp02}`, `lines 515–531`):
    `incompleteBellPoly_eq_paper_sum`, `bellUnitFromTwo`.
  - Theorem 14 (`\label{thm-faa}`, `\eqref{faa}`, `lines 533–541`): `faaDiBruno_formula`,
    `faaDiBruno_piAntidiag_formula`.
  - Theorem 15 (`\label{thm-formula2}`, `\eqref{bellp05}`, `lines 545–595`):
    `iteratedDeriv_one_sub_inv_pow`, `iteratedDeriv_exp_sub_one_sub_pow`,
    `incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2`,
    `snailRaceCount_two_eq_sum_incompleteBellPoly`,
    `snailRaceCount_two_eq_sum_stirlingSecondAssoc2`,
    `snailRaceCount_two_eq_sum_incompleteBellPoly_of_algebra`.
  - Remark 16 (`lines 597–600`): `remark_incompleteBellPoly_eq_zero_of_no_solution`,
    `remark_bellUnitFromTwo_no_solution_of_lt_two_mul`,
    `remark_bellUnitFromTwo_eq_zero_of_lt_two_mul`.
  - Example 17 (1)–(2) (`lines 602–644`): `example_bellPoly_k1_unique_solution`,
    `example_bellPoly_k1`, `example_bellPoly_k2_n6`.

## Formalization notes

None.
-/

public section

open Finset Filter Topology
open scoped PowerSeries

namespace Papers.arxiv_2607_02085

/-! ### Partial Bell Polynomials (Definition 13) -/

/-- Exact multinomial-partition representation of `Combinatorics.incompleteBellPoly` over a field
`R` of characteristic `0` when $k \le i$. -/
theorem incompleteBellPoly_eq_paper_sum {R : Type*} [Field R] [Algebra ℚ R]
    {i k : ℕ} (hk : k ≤ i) (x : ℕ → R) :
    Combinatorics.incompleteBellPoly i k x =
      ∑ s ∈ (Finset.piAntidiag (Finset.Icc 1 (i - k + 1)) k).filter
          (fun s ↦ ∑ j ∈ Finset.Icc 1 (i - k + 1), j * s j = i),
        ((i.factorial : R) /
            (∏ j ∈ Finset.Icc 1 (i - k + 1), ((s j).factorial : R))) *
          ∏ j ∈ Finset.Icc 1 (i - k + 1),
            (x j / algebraMap ℚ R (j.factorial : ℚ)) ^ s j := by
  rw [Combinatorics.incompleteBellPoly_eq_sum_piAntidiag_Icc hk x]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_div₀, map_natCast, map_prod]
  simp only [map_natCast, map_inv₀, inv_mul_eq_div]

/-- The $1$-indexed sequence $(0, 1, 1, \dots)$ with `0` at index `1` and `1` for indices
`j ≥ 2`, representing $(0, 1, 1, \dots, 1)$ in $B_{i, k}(0, 1, 1, \dots, 1)$. -/
def bellUnitFromTwo (R : Type*) [Zero R] [One R] (j : ℕ) : R :=
  if 2 ≤ j then 1 else 0

/-- Definitional unfolding of `bellUnitFromTwo`. -/
theorem bellUnitFromTwo_def (R : Type*) [Zero R] [One R] :
    bellUnitFromTwo R = fun j ↦ if 2 ≤ j then 1 else 0 := by
  ext j
  rw [bellUnitFromTwo]

/-- Pointwise evaluation of `bellUnitFromTwo`. -/
@[simp]
theorem bellUnitFromTwo_apply (R : Type*) [Zero R] [One R] (j : ℕ) :
    bellUnitFromTwo R j = if 2 ≤ j then 1 else 0 := by
  rw [bellUnitFromTwo]

/-! ### Faà di Bruno's Formula (Theorem 14, `\eqref{faa}`) -/

/-- Faà di Bruno's formula in partial Bell polynomial form for $i$-times continuously
differentiable functions $f$ and $\varphi$ at $x$. -/
theorem faaDiBruno_formula {f φ : ℝ → ℝ} {x : ℝ} {i : ℕ}
    (hf : ContDiffAt ℝ i f (φ x)) (hφ : ContDiffAt ℝ i φ x) :
    iteratedDeriv i (fun t ↦ f (φ t)) x =
      ∑ k ∈ Finset.range (i + 1),
        iteratedDeriv k f (φ x) *
          Combinatorics.incompleteBellPoly i k (fun j ↦ iteratedDeriv j φ x) :=
  Combinatorics.iteratedDeriv_comp_eq_sum_incompleteBellPoly hf hφ

/-- Single-sum Faà di Bruno formula over all nonnegative integer tuples
$s : \{1, \dots, i\} \to \mathbb{N}$ satisfying $\sum_{j=1}^i j s_j = i$. -/
theorem faaDiBruno_piAntidiag_formula {f φ : ℝ → ℝ} {x : ℝ} {i : ℕ}
    (hf : ContDiffAt ℝ i f (φ x)) (hφ : ContDiffAt ℝ i φ x) :
    iteratedDeriv i (fun t ↦ f (φ t)) x =
      ∑ s ∈ (Fintype.piFinset fun _ : Finset.Icc 1 i ↦ Finset.range (i + 1)).filter
          (fun s ↦ ∑ j : Finset.Icc 1 i, j.1 * s j = i),
        ((i.factorial : ℝ) / (∏ j : Finset.Icc 1 i, ((s j).factorial : ℝ))) *
          iteratedDeriv (∑ j : Finset.Icc 1 i, s j) f (φ x) *
          ∏ j : Finset.Icc 1 i, (iteratedDeriv j.1 φ x / (j.1.factorial : ℝ)) ^ s j := by
  cases i with
  | zero =>
    have : IsEmpty (Finset.Icc 1 0) := ⟨fun ⟨j, hj⟩ ↦ by simp at hj⟩
    have h0 : (Fintype.piFinset fun _ : Finset.Icc 1 0 ↦ Finset.range 1).filter
        (fun s ↦ ∑ j : Finset.Icc 1 0, j.1 * s j = 0) = {fun _ ↦ 0} := by
      ext s
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _
        ext j
        exact IsEmpty.elim this j
      · rintro rfl
        refine ⟨fun j ↦ IsEmpty.elim this j, ?_⟩
        simp
    rw [h0, Finset.sum_singleton]
    simp [iteratedDeriv_zero]
  | succ n =>
    rw [faaDiBruno_formula hf hφ,
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n + 1)),
      Combinatorics.incompleteBellPoly_succ_zero, mul_zero, zero_add,
      show Finset.Ico 1 (n + 1 + 1) = Finset.Icc 1 (n + 1) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
    let S := (Fintype.piFinset fun _ : Finset.Icc 1 (n + 1) ↦ Finset.range (n + 2)).filter
      (fun s ↦ ∑ j : Finset.Icc 1 (n + 1), j.1 * s j = n + 1)
    let g : (Finset.Icc 1 (n + 1) → ℕ) → ℕ := fun s ↦ ∑ j : Finset.Icc 1 (n + 1), s j
    have hmaps : ∀ s ∈ S, g s ∈ Finset.Icc 1 (n + 1) := by
      intro s hs
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hs
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra hlt
        have hg0 : g s = 0 := by omega
        have hs0 : ∀ j : Finset.Icc 1 (n + 1), s j = 0 := fun j ↦
          Finset.sum_eq_zero_iff.mp hg0 j (Finset.mem_univ j)
        have hz : ∑ j : Finset.Icc 1 (n + 1), j.1 * s j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hs0 j]
        omega
      · calc
          g s = ∑ j : Finset.Icc 1 (n + 1), 1 * s j := by simp [g]
          _ ≤ ∑ j : Finset.Icc 1 (n + 1), j.1 * s j :=
              Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Finset.mem_Icc.mp j.2).1
          _ = n + 1 := hs.2
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 (n + 1)) hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [Combinatorics.incompleteBellPoly_eq_sum_piAntidiag hk'.2 (by omega : n + 1 - k + 1 ≤ n + 1),
      Finset.mul_sum]
    refine Finset.sum_bij (fun l _ j ↦ l j.1) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hl
      simp only [S, g, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      have hsum_k : ∑ j : Finset.Icc 1 (n + 1), l j.1 = k := by
        rw [Finset.sum_coe_sort (Finset.Icc 1 (n + 1)) l]
        exact hl.1.1
      refine ⟨⟨fun j ↦ ?_, ?_⟩, hsum_k⟩
      · have hle : l j.1 ≤ ∑ j' : Finset.Icc 1 (n + 1), l j'.1 :=
          Finset.single_le_sum (f := fun j' : Finset.Icc 1 (n + 1) ↦ l j'.1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      · rw [← Finset.sum_coe_sort (Finset.Icc 1 (n + 1)) (fun m ↦ m * l m)] at hl
        exact hl.2
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hl₁ hl₂
      ext j
      by_cases hj : j ∈ Finset.Icc 1 (n + 1)
      · exact congrFun heq ⟨j, hj⟩
      · rw [not_imp_comm.mp (hl₁.1.2 j) hj, not_imp_comm.mp (hl₂.1.2 j) hj]
    · intro s hs
      simp only [S, g, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hs
      let l : ℕ → ℕ := fun j ↦ if hj : j ∈ Finset.Icc 1 (n + 1) then s ⟨j, hj⟩ else 0
      have hl_eq : ∀ j : Finset.Icc 1 (n + 1), l j.1 = s j := fun j ↦ by
        have hj := Finset.mem_Icc.mp j.2; simp [l, hj]
      refine ⟨l, ?_, funext hl_eq⟩
      simp only [Finset.mem_filter, Finset.mem_piAntidiag]
      refine ⟨⟨?_, fun j hj ↦ ?_⟩, ?_⟩
      · rw [← Finset.sum_coe_sort (Finset.Icc 1 (n + 1)) l]
        simpa [hl_eq] using hs.2
      · by_contra hmem
        exact hj (dite_eq_right (fun h ↦ absurd h hmem))
      · rw [← Finset.sum_coe_sort (Finset.Icc 1 (n + 1)) (fun m ↦ m * l m)]
        simpa [hl_eq] using hs.1.2
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hl
      have hsum_k : ∑ j : Finset.Icc 1 (n + 1), l j.1 = k := by
        rw [Finset.sum_coe_sort (Finset.Icc 1 (n + 1)) l]
        exact hl.1.1
      rw [hsum_k]
      have hprod1 :
          (algebraMap ℚ ℝ
            (((n + 1).factorial : ℚ) / (∏ j ∈ Finset.Icc 1 (n + 1), ((l j).factorial : ℚ)))) =
            ((n + 1).factorial : ℝ) /
              (∏ j : Finset.Icc 1 (n + 1), ((l j.1).factorial : ℝ)) := by
        rw [map_div₀, map_natCast, map_prod]
        simp_rw [map_natCast]
        rw [← Finset.prod_coe_sort (Finset.Icc 1 (n + 1)) (fun j ↦ ((l j).factorial : ℝ))]
      have hprod2 :
          ∏ j ∈ Finset.Icc 1 (n + 1),
              (algebraMap ℚ ℝ ((j.factorial : ℚ)⁻¹) * iteratedDeriv j φ x) ^ l j =
            ∏ j : Finset.Icc 1 (n + 1), (iteratedDeriv j.1 φ x / (j.1.factorial : ℝ)) ^ l j.1 := by
        rw [← Finset.prod_coe_sort (Finset.Icc 1 (n + 1))
          (fun j ↦ (algebraMap ℚ ℝ ((j.factorial : ℚ)⁻¹) * iteratedDeriv j φ x) ^ l j)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [inv_mul_eq_div]
      rw [hprod1, hprod2]
      ring

/-! ### Derivatives and Bell–Stirling Identification (Theorem 15) -/

private lemma iteratedDeriv_one_sub_inv_pow_of_lt_one (k r : ℕ) {x : ℝ} (hx : x < 1) :
    iteratedDeriv r (fun t : ℝ ↦ ((1 - t) ^ (k + 1))⁻¹) x =
      ((k + r).factorial : ℝ) / (k.factorial : ℝ) * ((1 - x) ^ (k + 1 + r))⁻¹ := by
  induction r generalizing x with
  | zero =>
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [iteratedDeriv_zero, add_zero, div_self hk0, one_mul]
  | succ r ih =>
    have hev : iteratedDeriv r (fun t : ℝ ↦ ((1 - t) ^ (k + 1))⁻¹) =ᶠ[𝓝 x]
        fun t : ℝ ↦ ((k + r).factorial : ℝ) / (k.factorial : ℝ) * ((1 - t) ^ (k + 1 + r))⁻¹ :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) fun y hy ↦ ih hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (k + 1 + r))
        (((k + 1 + r : ℕ) : ℝ) * (1 - x) ^ (k + r) * (-1)) x := by
      simpa only [show k + 1 + r - 1 = k + r by omega] using
        HasDerivAt.fun_pow h1 (k + 1 + r)
    have hx1 : 1 - x ≠ 0 := by linarith
    have h3 : HasDerivAt (fun t : ℝ ↦ ((1 - t) ^ (k + 1 + r))⁻¹)
        (-(((k + 1 + r : ℕ) : ℝ) * (1 - x) ^ (k + r) * (-1)) /
          ((1 - x) ^ (k + 1 + r)) ^ 2) x :=
      HasDerivAt.fun_inv h2 (pow_ne_zero _ hx1)
    have h4 := h3.const_mul (((k + r).factorial : ℝ) / (k.factorial : ℝ))
    rw [h4.deriv, show k + (r + 1) = (k + r) + 1 by omega, Nat.factorial_succ (k + r)]
    have hpow : (1 - x) ^ (k + 1 + (r + 1)) = (1 - x) ^ (k + 1 + r) * (1 - x) := by
      rw [show k + 1 + (r + 1) = (k + 1 + r) + 1 by omega, pow_succ]
    have hpow2 : (1 - x) ^ (k + 1 + r) = (1 - x) ^ (k + r) * (1 - x) := by
      rw [show k + 1 + r = (k + r) + 1 by omega, pow_succ]
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    rw [hpow]
    field_simp [hk0, hx1]
    rw [hpow2]
    ring

/-- Iterated derivative at $x = 0$ of $(1 - x)^{-(k+1)}$:
$\left.\frac{d^r}{dx^r} (1 - x)^{-(k+1)}\right|_{x=0} = \frac{(k + r)!}{k!}$. -/
theorem iteratedDeriv_one_sub_inv_pow (k r : ℕ) :
    iteratedDeriv r (fun x : ℝ ↦ ((1 - x) ^ (k + 1))⁻¹) 0 =
      ((k + r).factorial : ℝ) / (k.factorial : ℝ) := by
  simpa using iteratedDeriv_one_sub_inv_pow_of_lt_one k r (by norm_num : (0 : ℝ) < 1)

private lemma iteratedDeriv_one_exp_sub_one_sub (x : ℝ) :
    iteratedDeriv 1 (fun t : ℝ ↦ Real.exp t - 1 - t) x = Real.exp x - 1 := by
  rw [iteratedDeriv_one]
  have h : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1 - t) (Real.exp x - 1) x := by
    simpa using ((Real.hasDerivAt_exp x).sub_const 1).fun_sub (hasDerivAt_id x)
  exact h.deriv

private lemma iteratedDeriv_add_two_exp_sub_one_sub (m : ℕ) (x : ℝ) :
    iteratedDeriv (m + 2) (fun t : ℝ ↦ Real.exp t - 1 - t) x = Real.exp x := by
  induction m generalizing x with
  | zero =>
    rw [show 0 + 2 = 1 + 1 from rfl, iteratedDeriv_succ,
      show iteratedDeriv 1 (fun t : ℝ ↦ Real.exp t - 1 - t) = fun t ↦ Real.exp t - 1 from
        funext iteratedDeriv_one_exp_sub_one_sub]
    exact ((Real.hasDerivAt_exp x).sub_const 1).deriv
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDeriv_succ,
      show iteratedDeriv (m + 2) (fun t : ℝ ↦ Real.exp t - 1 - t) = Real.exp from
        funext ih]
    exact (Real.hasDerivAt_exp x).deriv

private lemma iteratedDeriv_exp_sub_one_sub_zero (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ Real.exp t - 1 - t) 0 = bellUnitFromTwo ℝ m := by
  rcases m with _ | _ | m
  · simp
  · rw [iteratedDeriv_one_exp_sub_one_sub]
    simp
  · rw [iteratedDeriv_add_two_exp_sub_one_sub]
    simp

/-- Iterated derivative of $(e^x - 1 - x)^k$ at $x = 0$:
$\left.\frac{d^i}{dx^i} (e^x - 1 - x)^k\right|_{x=0} = k!\, B_{i, k}(0, 1, 1, \dots, 1)$. -/
theorem iteratedDeriv_exp_sub_one_sub_pow (i k : ℕ) :
    iteratedDeriv i (fun x : ℝ ↦ (Real.exp x - 1 - x) ^ k) 0 =
      (k.factorial : ℝ) * Combinatorics.incompleteBellPoly i k (bellUnitFromTwo ℝ) := by
  let f : ℝ → ℝ := fun u ↦ u ^ k
  let φ : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t
  have hf : ContDiffAt ℝ i f (φ 0) := (contDiff_id.pow k).contDiffAt
  have hφ : ContDiffAt ℝ i φ 0 :=
    ((Real.contDiff_exp.sub contDiff_const).sub contDiff_id).contDiffAt
  rw [show (fun x : ℝ ↦ (Real.exp x - 1 - x) ^ k) = f ∘ φ from rfl,
    Combinatorics.iteratedDeriv_comp_eq_sum_incompleteBellPoly hf hφ]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hseq : (fun m ↦ iteratedDeriv m φ 0) = bellUnitFromTwo ℝ :=
    funext iteratedDeriv_exp_sub_one_sub_zero
  rw [hφ0, hseq]
  simp only [f, iteratedDeriv_fun_pow_zero]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hki)) hmem
  · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega : i < k), mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j ≠ k := by omega
    simp [hjk]

private lemma expGenSeries_bellUnitFromTwo_rat :
    PowerSeries.expGenSeries (bellUnitFromTwo ℚ) =
      PowerSeries.exp ℚ - 1 - PowerSeries.X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_X]
  · simp [PowerSeries.coeff_X]

private lemma coeff_exp_sub_one_pow_rat (i k : ℕ) :
    PowerSeries.coeff i ((PowerSeries.exp ℚ - 1) ^ k) =
      (k.factorial : ℚ) * ((Nat.stirlingSecond i k : ℚ) / (i.factorial : ℚ)) := by
  have hexp : PowerSeries.expGenSeries (fun _ ↦ (1 : ℚ)) = PowerSeries.exp ℚ - 1 := by
    ext m
    cases m <;> simp
  have hbell := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow i k (fun _ ↦ (1 : ℚ))
  rw [hexp, PowerSeries.coeff_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
    Combinatorics.incompleteBellPoly_const_one] at hbell
  change ((k.factorial : ℚ)⁻¹) * PowerSeries.coeff i ((PowerSeries.exp ℚ - 1) ^ k) =
    (i.factorial : ℚ)⁻¹ * (Nat.stirlingSecond i k : ℚ) at hbell
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← one_mul (PowerSeries.coeff i ((PowerSeries.exp ℚ - 1) ^ k)), ← mul_inv_cancel₀ hk0,
    mul_assoc, hbell]
  ring

private lemma stirlingSecond_eq_sum_choose_incompleteBellPoly_rat (i k : ℕ) :
    (Nat.stirlingSecond i k : ℚ) =
      ∑ j ∈ Finset.range (k + 1),
        (i.choose j : ℚ) *
          Combinatorics.incompleteBellPoly (i - j) (k - j) (bellUnitFromTwo ℚ) := by
  have hpow : (PowerSeries.exp ℚ - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.C (k.choose j : ℚ) *
          (PowerSeries.X ^ j * (PowerSeries.expGenSeries (bellUnitFromTwo ℚ)) ^ (k - j)) := by
    rw [show PowerSeries.exp ℚ - 1 = PowerSeries.X + PowerSeries.expGenSeries (bellUnitFromTwo ℚ)
      by rw [expGenSeries_bellUnitFromTwo_rat]; ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_natCast (PowerSeries.C (R := ℚ))]
    ring
  have hcoeff := congrArg (PowerSeries.coeff i) hpow
  rw [coeff_exp_sub_one_pow_rat, map_sum] at hcoeff
  have hmul := congrArg (fun q : ℚ ↦ (i.factorial : ℚ) / (k.factorial : ℚ) * q) hcoeff
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hL : (i.factorial : ℚ) / (k.factorial : ℚ) *
      ((k.factorial : ℚ) * ((Nat.stirlingSecond i k : ℚ) / (i.factorial : ℚ))) =
      (Nat.stirlingSecond i k : ℚ) := by
    field_simp [hk0, hi0]
  rw [hL, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_C_mul]
  by_cases hji : j ≤ i
  · have hcpow :
        PowerSeries.coeff i
            (PowerSeries.X ^ j * (PowerSeries.expGenSeries (bellUnitFromTwo ℚ)) ^ (k - j)) =
          PowerSeries.coeff (i - j) (PowerSeries.expGenSeries (bellUnitFromTwo ℚ) ^ (k - j)) := by
      have hi_eq : i = (i - j) + j := by omega
      nth_rw 1 [hi_eq]
      rw [PowerSeries.coeff_X_pow_mul]
    rw [hcpow]
    have hbell := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow
      (i - j) (k - j) (bellUnitFromTwo ℚ)
    rw [PowerSeries.coeff_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at hbell
    change (((k - j).factorial : ℚ)⁻¹) *
        PowerSeries.coeff (i - j) (PowerSeries.expGenSeries (bellUnitFromTwo ℚ) ^ (k - j)) =
      ((i - j).factorial : ℚ)⁻¹ *
        Combinatorics.incompleteBellPoly (i - j) (k - j) (bellUnitFromTwo ℚ) at hbell
    have hkj0 : ((k - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hij0 : ((i - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbell' :
        PowerSeries.coeff (i - j) (PowerSeries.expGenSeries (bellUnitFromTwo ℚ) ^ (k - j)) =
          ((k - j).factorial : ℚ) / ((i - j).factorial : ℚ) *
            Combinatorics.incompleteBellPoly (i - j) (k - j) (bellUnitFromTwo ℚ) := by
      rw [← one_mul (PowerSeries.coeff (i - j) _), ← mul_inv_cancel₀ hkj0, mul_assoc, hbell]
      ring
    have hch_k : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
        (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hch_i : (i.choose j : ℚ) * (j.factorial : ℚ) * ((i - j).factorial : ℚ) =
        (i.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hji
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hbell']
    field_simp [hk0, hij0]
    apply mul_right_cancel₀ hj0
    calc
      (i.factorial : ℚ) * (k.choose j : ℚ) * ((k - j).factorial : ℚ) *
          Combinatorics.incompleteBellPoly (i - j) (k - j) (bellUnitFromTwo ℚ) * (j.factorial : ℚ)
        = (i.factorial : ℚ) * ((k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ)) *
            Combinatorics.incompleteBellPoly (i - j) (k - j) (bellUnitFromTwo ℚ) := by ring
      _ = ((i.choose j : ℚ) * (j.factorial : ℚ) * ((i - j).factorial : ℚ)) *
            (k.factorial : ℚ) *
            Combinatorics.incompleteBellPoly (i - j) (k - j) (bellUnitFromTwo ℚ) := by
          rw [hch_k, hch_i]
      _ = (k.factorial : ℚ) * ((i - j).factorial : ℚ) *
            Combinatorics.incompleteBellPoly (i - j) (k - j) (bellUnitFromTwo ℚ) *
            (i.choose j : ℚ) * (j.factorial : ℚ) := by ring
  · have hlt : i < j := not_le.mp hji
    have hc0 : PowerSeries.coeff i
        (PowerSeries.X ^ j * (PowerSeries.expGenSeries (bellUnitFromTwo ℚ)) ^ (k - j)) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]
    rw [hc0, mul_zero, mul_zero, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]

private lemma incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2_rat (i k : ℕ) :
    Combinatorics.incompleteBellPoly i k (bellUnitFromTwo ℚ) =
      (Nat.stirlingSecondAssoc2 i k : ℚ) := by
  induction i using Nat.strong_induction_on generalizing k with
  | ind i ih =>
    cases i with
    | zero =>
      cases k with
      | zero => simp
      | succ k => simp
    | succ i =>
      have h1 := stirlingSecond_eq_sum_choose_incompleteBellPoly_rat (i + 1) k
      have h2 : (Nat.stirlingSecond (i + 1) k : ℚ) =
          ∑ j ∈ Finset.range (k + 1),
            ((i + 1).choose j : ℚ) * (Nat.stirlingSecondAssoc2 (i + 1 - j) (k - j) : ℚ) := by
        exact_mod_cast Nat.stirlingSecond_eq_sum_choose_mul_stirlingSecondAssoc2 (i + 1) k
      rw [h1, Finset.sum_range_succ', Finset.sum_range_succ'] at h2
      have htail :
          ∑ j ∈ Finset.range k, ((i + 1).choose (j + 1) : ℚ) *
              Combinatorics.incompleteBellPoly (i + 1 - (j + 1)) (k - (j + 1))
                (bellUnitFromTwo ℚ) =
            ∑ j ∈ Finset.range k, ((i + 1).choose (j + 1) : ℚ) *
              (Nat.stirlingSecondAssoc2 (i + 1 - (j + 1)) (k - (j + 1)) : ℚ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ih (i + 1 - (j + 1)) (by omega) (k - (j + 1))]
      rw [htail] at h2
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h2
      linarith

/-- Identification of $B_{i, k}(0, 1, 1, \dots, 1)$ with the $2$-associated Stirling number
$S_2(i, k)$ over any commutative $\mathbb{Q}$-algebra `R`. -/
theorem incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2 {R : Type*} [CommRing R]
    [Algebra ℚ R] (i k : ℕ) :
    Combinatorics.incompleteBellPoly i k (bellUnitFromTwo R) =
      (Nat.stirlingSecondAssoc2 i k : R) := by
  have hq := congrArg (algebraMap ℚ R)
    (incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2_rat i k)
  rw [Combinatorics.map_incompleteBellPoly, map_natCast] at hq
  have hfun : (fun m ↦ algebraMap ℚ R (bellUnitFromTwo ℚ m)) = bellUnitFromTwo R := by
    ext m
    simp
  rw [hfun] at hq
  exact hq

/-- Vanishing of $B_{i, k}(0, 1, 1, \dots, 1)$ whenever $i < 2 k$. -/
theorem incompleteBellPoly_bellUnitFromTwo_eq_zero_of_lt_two_mul {R : Type*} [CommRing R]
    [Algebra ℚ R] {i k : ℕ} (h : i < 2 * k) :
    Combinatorics.incompleteBellPoly i k (bellUnitFromTwo R) = 0 := by
  rw [incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2,
    Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul h, Nat.cast_zero]

/-- Partial Bell polynomial closed form for $r_2(n, k)$ when $n, k \ge 1$:
$$r_2(n, k) = \sum_{i = 2}^n \binom{n}{i} (k + n - i)!\, B_{i, k}(0, 1, 1, \dots, 1).$$ -/
theorem snailRaceCount_two_eq_sum_incompleteBellPoly {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (snailRaceCount 2 n k : ℝ) =
      ∑ i ∈ Finset.Icc 2 n,
        (n.choose i : ℝ) * ((k + n - i).factorial : ℝ) *
          Combinatorics.incompleteBellPoly i k (bellUnitFromTwo ℝ) := by
  let f : ℝ → ℝ := fun x ↦ (Real.exp x - 1 - x) ^ k
  let g : ℝ → ℝ := fun x ↦ ((1 - x) ^ (k + 1))⁻¹
  have hfg_eq :
      (fun x : ℝ ↦ (Real.exp x - expTaylorPoly (2 - 1) x) ^ k /
          (2 - expTaylorPoly (2 - 1) x) ^ (k + 1)) = f * g := by
    ext x
    change (Real.exp x - expTaylorPoly (2 - 1) x) ^ k /
        (2 - expTaylorPoly (2 - 1) x) ^ (k + 1) =
      (Real.exp x - 1 - x) ^ k * ((1 - x) ^ (k + 1))⁻¹
    rw [show (2 : ℕ) - 1 = 1 from rfl, expTaylorPoly_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
    rw [div_eq_mul_inv]
    ring_nf
  have hf_cd : ContDiffAt ℝ n f 0 :=
    (((Real.contDiff_exp.sub contDiff_const).sub contDiff_id).pow k).contDiffAt
  have hg_cd : ContDiffAt ℝ n g 0 := by
    have hpow : ContDiffAt ℝ n (fun x : ℝ ↦ (1 - x) ^ (k + 1)) 0 :=
      ((contDiff_const.sub contDiff_id).pow (k + 1)).contDiffAt
    exact hpow.inv (by norm_num)
  have hleib := iteratedDeriv_mul hf_cd hg_cd
  rw [← hfg_eq, iteratedDeriv_snailRaceEGFFun_zero (m := 2) (by omega) k n] at hleib
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 =
        (n.choose i : ℝ) * ((k + n - i).factorial : ℝ) *
          Combinatorics.incompleteBellPoly i k (bellUnitFromTwo ℝ) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDeriv_exp_sub_one_sub_pow, iteratedDeriv_one_sub_inv_pow]
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show k + (n - i) = k + n - i by omega]
    field_simp [hk0]
  rw [hleib, Finset.sum_congr rfl hterm,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
    show Finset.Ico 1 (n + 1) = insert 1 (Finset.Icc 2 n) by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
      omega,
    Finset.sum_insert (by simp)]
  rw [incompleteBellPoly_bellUnitFromTwo_eq_zero_of_lt_two_mul (by omega : 0 < 2 * k),
    incompleteBellPoly_bellUnitFromTwo_eq_zero_of_lt_two_mul (by omega : 1 < 2 * k)]
  simp

/-- Natural-number closed form for $r_2(n, k)$ in terms of $2$-associated Stirling numbers when
$n, k \ge 1$:
$$r_2(n, k) = \sum_{i = 2}^n \binom{n}{i} (k + n - i)!\, S_2(i, k).$$ -/
theorem snailRaceCount_two_eq_sum_stirlingSecondAssoc2 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    snailRaceCount 2 n k =
      ∑ i ∈ Finset.Icc 2 n,
        n.choose i * (k + n - i).factorial * Nat.stirlingSecondAssoc2 i k := by
  have hr := snailRaceCount_two_eq_sum_incompleteBellPoly hn hk
  simp_rw [incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2] at hr
  exact_mod_cast hr

/-- Partial Bell polynomial closed form for $r_2(n, k)$ over any commutative
$\mathbb{Q}$-algebra `R` when $n, k \ge 1$:
$$r_2(n, k) = \sum_{i = 2}^n \binom{n}{i} (k + n - i)!\, B_{i, k}(0, 1, 1, \dots, 1).$$ -/
theorem snailRaceCount_two_eq_sum_incompleteBellPoly_of_algebra (R : Type*) [CommRing R]
    [Algebra ℚ R] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (snailRaceCount 2 n k : R) =
      ∑ i ∈ Finset.Icc 2 n,
        (n.choose i : R) * ((k + n - i).factorial : R) *
          Combinatorics.incompleteBellPoly i k (bellUnitFromTwo R) := by
  have hnat := congrArg (Nat.cast (R := R))
    (snailRaceCount_two_eq_sum_stirlingSecondAssoc2 hn hk)
  rw [hnat]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2]

/-! ### Vanishing Criterion and Concrete Cases (Remark 16 and Example 17) -/

/-- If the defining Bell-index system $\sum_{j=1}^{i-k+1} s_j = k$,
$\sum_{j=1}^{i-k+1} j s_j = i$ has no nonnegative integer solution, then
$B_{i, k}(x_1, \dots, x_{i-k+1}) = 0$. -/
theorem remark_incompleteBellPoly_eq_zero_of_no_solution {R : Type*} [CommRing R] [Algebra ℚ R]
    {i k : ℕ} (x : ℕ → R)
    (hno : ¬ ∃ s : Finset.Icc 1 (i - k + 1) → ℕ,
      (∑ j : Finset.Icc 1 (i - k + 1), s j = k) ∧
      (∑ j : Finset.Icc 1 (i - k + 1), j.1 * s j = i)) :
    Combinatorics.incompleteBellPoly i k x = 0 := by
  by_cases hki : k ≤ i
  · rw [Combinatorics.incompleteBellPoly_eq_sum_piAntidiag_Icc hki x]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hs
    exfalso
    apply hno
    refine ⟨fun j ↦ s j.1, ?_, ?_⟩
    · rw [Finset.sum_coe_sort (Finset.Icc 1 (i - k + 1)) s]
      exact hs.1.1
    · rw [Finset.sum_coe_sort (Finset.Icc 1 (i - k + 1)) (fun j ↦ j * s j)]
      exact hs.2
  · exact Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega) x

/-- For $i < 2 k$, the Bell-index system $\sum_{j=2}^{i-k+1} s_j = k$,
$\sum_{j=2}^{i-k+1} j s_j = i$ has no nonnegative integer solution $(s_2, \dots, s_{i - k + 1})$.
-/
theorem remark_bellUnitFromTwo_no_solution_of_lt_two_mul {i k : ℕ} (h : i < 2 * k) :
    ¬ ∃ s : Finset.Icc 2 (i - k + 1) → ℕ,
      (∑ j : Finset.Icc 2 (i - k + 1), s j = k) ∧
      (∑ j : Finset.Icc 2 (i - k + 1), j.1 * s j = i) := by
  rintro ⟨s, hs1, hs2⟩
  have hle : 2 * k ≤ i := calc
    2 * k = 2 * ∑ j : Finset.Icc 2 (i - k + 1), s j := by rw [hs1]
    _ = ∑ j : Finset.Icc 2 (i - k + 1), 2 * s j := Finset.mul_sum ..
    _ ≤ ∑ j : Finset.Icc 2 (i - k + 1), j.1 * s j :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Finset.mem_Icc.mp j.2).1
    _ = i := hs2
  omega

/-- Direct proof that $B_{i, k}(0, 1, \dots, 1) = 0$ whenever $i < 2 k$, since the underlying
Bell-index system has no nonnegative integer solution. -/
theorem remark_bellUnitFromTwo_eq_zero_of_lt_two_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {i k : ℕ} (h : i < 2 * k) :
    Combinatorics.incompleteBellPoly i k (bellUnitFromTwo R) = 0 := by
  by_cases hki : k ≤ i
  · rw [Combinatorics.incompleteBellPoly_eq_sum_piAntidiag_Icc hki (bellUnitFromTwo R)]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hs
    by_cases hs1 : s 1 = 0
    · exfalso
      apply remark_bellUnitFromTwo_no_solution_of_lt_two_mul h
      refine ⟨fun j ↦ s j.1, ?_, ?_⟩
      · have hsub : Finset.Icc 1 (i - k + 1) = insert 1 (Finset.Icc 2 (i - k + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Finset.sum_coe_sort (Finset.Icc 2 (i - k + 1)) s]
        have := hs.1.1
        rw [hsub, Finset.sum_insert (by simp), hs1, zero_add] at this
        exact this
      · have hsub : Finset.Icc 1 (i - k + 1) = insert 1 (Finset.Icc 2 (i - k + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Finset.sum_coe_sort (Finset.Icc 2 (i - k + 1)) (fun j ↦ j * s j)]
        have := hs.2
        rw [hsub, Finset.sum_insert (by simp), hs1, mul_zero, zero_add] at this
        exact this
    · have h1_mem : 1 ∈ Finset.Icc 1 (i - k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hprod0 :
          ∏ j ∈ Finset.Icc 1 (i - k + 1),
              (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * bellUnitFromTwo R j) ^ s j = 0 := by
        refine Finset.prod_eq_zero h1_mem ?_
        simp [hs1]
      rw [hprod0, mul_zero]
  · exact Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega) _

/-- For $i \ge 2$, the $k = 1$ Bell-index system $\sum_{j=2}^i s_j = 1$,
$\sum_{j=2}^i j s_j = i$ has the unique nonnegative integer solution
$(s_2, s_3, \dots, s_i) = (0, 0, \dots, 1)$. -/
theorem example_bellPoly_k1_unique_solution {i : ℕ} (hi : 2 ≤ i) (s : Finset.Icc 2 i → ℕ) :
    ((∑ j : Finset.Icc 2 i, s j = 1) ∧ (∑ j : Finset.Icc 2 i, j.1 * s j = i)) ↔
      (∀ j : Finset.Icc 2 i, s j = if j.1 = i then 1 else 0) := by
  constructor
  · rintro ⟨hs1, hs2⟩
    have hex : ∃ j0 : Finset.Icc 2 i, s j0 = 1 ∧ ∀ j ≠ j0, s j = 0 := by
      have hne0 : ∃ j0 : Finset.Icc 2 i, s j0 ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hz : ∑ j : Finset.Icc 2 i, s j = 0 := Finset.sum_eq_zero fun j _ ↦ hnone j
        omega
      obtain ⟨j0, hj0⟩ := hne0
      have hle : s j0 ≤ 1 := by
        calc
          s j0 ≤ ∑ j : Finset.Icc 2 i, s j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
          _ = 1 := hs1
      have hj0_eq : s j0 = 1 := by omega
      have hrest0 : ∑ j ∈ Finset.univ.erase j0, s j = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ s (Finset.mem_univ j0)
        omega
      refine ⟨j0, hj0_eq, fun j hj ↦ ?_⟩
      exact Finset.sum_eq_zero_iff.mp hrest0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    obtain ⟨j0, hj0_eq, hj0_zero⟩ := hex
    have hj0_val : j0.1 = i := by
      rw [Finset.sum_eq_single j0 (fun j _ hj ↦ by simp [hj0_zero j hj])
        (fun h ↦ absurd (Finset.mem_univ j0) h), hj0_eq, mul_one] at hs2
      exact hs2
    intro j
    by_cases hj : j.1 = i
    · have hj_eq : j = j0 := Subtype.ext (hj.trans hj0_val.symm)
      subst hj_eq
      simp [hj0_eq, hj]
    · have hj_ne : j ≠ j0 := fun h ↦ hj (congrArg Subtype.val h |>.trans hj0_val)
      simp [hj, hj0_zero j hj_ne]
  · intro hs
    let ji : Finset.Icc 2 i := ⟨i, Finset.mem_Icc.mpr ⟨hi, le_rfl⟩⟩
    constructor
    · rw [Finset.sum_eq_single ji]
      · simp [hs ji, ji]
      · intro j _ hj
        have hjval : j.1 ≠ i := fun h ↦ hj (Subtype.ext h)
        simp [hs j, hjval]
      · intro h; exact absurd (Finset.mem_univ ji) h
    · rw [Finset.sum_eq_single ji]
      · simp [hs ji, ji]
      · intro j _ hj
        have hjval : j.1 ≠ i := fun h ↦ hj (Subtype.ext h)
        simp [hs j, hjval]
      · intro h; exact absurd (Finset.mem_univ ji) h

/-- Specialization at $k = 1$: for $i \ge 2$, $B_{i, 1}(0, 1, \dots, 1) = 1$, and for $n \ge 2$,
$$r_2(n, 1) = \sum_{i = 2}^n \binom{n}{i} (n + 1 - i)!
  = \sum_{i = 2}^n \frac{n!\, (n + 1 - i)}{i!}.$$ -/
theorem example_bellPoly_k1 {n : ℕ} (hn : 2 ≤ n) :
    (∀ i, 2 ≤ i → Combinatorics.incompleteBellPoly i 1 (bellUnitFromTwo ℝ) = 1) ∧
      (snailRaceCount 2 n 1 : ℝ) =
        ∑ i ∈ Finset.Icc 2 n, (n.choose i : ℝ) * ((n + 1 - i).factorial : ℝ) ∧
      ∑ i ∈ Finset.Icc 2 n, (n.choose i : ℝ) * ((n + 1 - i).factorial : ℝ) =
        ∑ i ∈ Finset.Icc 2 n,
          (n.factorial : ℝ) * ((n + 1 - i : ℕ) : ℝ) / (i.factorial : ℝ) := by
  have hbell : ∀ i, 2 ≤ i → Combinatorics.incompleteBellPoly i 1 (bellUnitFromTwo ℝ) = 1 :=
    fun i hi ↦ by
      rw [Combinatorics.incompleteBellPoly_one (by omega : 1 ≤ i), bellUnitFromTwo_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  refine ⟨hbell, ?_, ?_⟩
  · have h := snailRaceCount_two_eq_sum_incompleteBellPoly (by omega : 1 ≤ n) le_rfl
    rw [h]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 := (Finset.mem_Icc.mp hi).1
    rw [hbell i hi2, mul_one, show 1 + n - i = n + 1 - i by omega]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hch : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    have hfac : ((n + 1 - i).factorial : ℝ) =
        ((n + 1 - i : ℕ) : ℝ) * ((n - i).factorial : ℝ) := by
      rw [show n + 1 - i = (n - i) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [hfac]
    field_simp [hi0]
    linear_combination ((n + 1 - i : ℕ) : ℝ) * hch

/-- Explicit evaluations at $k = 2, n = 6$: $B_{2, 2}(0, 1) = B_{3, 2}(0, 1, 1) = 0$,
$B_{4, 2}(0, 1, 1) = 3$, $B_{5, 2}(0, 1, 1, 1) = 10$, $B_{6, 2}(0, 1, 1, 1, 1) = 25$, and
$r_2(6, 2) = 1490$. -/
theorem example_bellPoly_k2_n6 :
    Combinatorics.incompleteBellPoly 2 2 (bellUnitFromTwo ℝ) = 0 ∧
      Combinatorics.incompleteBellPoly 3 2 (bellUnitFromTwo ℝ) = 0 ∧
      Combinatorics.incompleteBellPoly 4 2 (bellUnitFromTwo ℝ) = 3 ∧
      Combinatorics.incompleteBellPoly 5 2 (bellUnitFromTwo ℝ) = 10 ∧
      Combinatorics.incompleteBellPoly 6 2 (bellUnitFromTwo ℝ) = 25 ∧
      (snailRaceCount 2 6 2 : ℝ) =
        ∑ i ∈ Finset.Icc 2 6, ((6 : ℕ).choose i : ℝ) * ((8 - i).factorial : ℝ) *
          Combinatorics.incompleteBellPoly i 2 (bellUnitFromTwo ℝ) ∧
      ∑ i ∈ Finset.Icc 2 6, ((6 : ℕ).choose i : ℝ) * ((8 - i).factorial : ℝ) *
          Combinatorics.incompleteBellPoly i 2 (bellUnitFromTwo ℝ) = 1490 := by
  have hb2 : Combinatorics.incompleteBellPoly 2 2 (bellUnitFromTwo ℝ) = 0 :=
    incompleteBellPoly_bellUnitFromTwo_eq_zero_of_lt_two_mul (by omega)
  have hb3 : Combinatorics.incompleteBellPoly 3 2 (bellUnitFromTwo ℝ) = 0 :=
    incompleteBellPoly_bellUnitFromTwo_eq_zero_of_lt_two_mul (by omega)
  have hb4 : Combinatorics.incompleteBellPoly 4 2 (bellUnitFromTwo ℝ) = 3 := by
    rw [incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2]
    exact_mod_cast (by decide : Nat.stirlingSecondAssoc2 4 2 = 3)
  have hb5 : Combinatorics.incompleteBellPoly 5 2 (bellUnitFromTwo ℝ) = 10 := by
    rw [incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2]
    exact_mod_cast (by decide : Nat.stirlingSecondAssoc2 5 2 = 10)
  have hb6 : Combinatorics.incompleteBellPoly 6 2 (bellUnitFromTwo ℝ) = 25 := by
    rw [incompleteBellPoly_bellUnitFromTwo_eq_stirlingSecondAssoc2]
    exact_mod_cast (by decide : Nat.stirlingSecondAssoc2 6 2 = 25)
  have hmain := snailRaceCount_two_eq_sum_incompleteBellPoly (n := 6) (k := 2) (by omega) (by omega)
  have h8 : ∑ i ∈ Finset.Icc 2 6, ((6 : ℕ).choose i : ℝ) * ((2 + 6 - i).factorial : ℝ) *
        Combinatorics.incompleteBellPoly i 2 (bellUnitFromTwo ℝ) =
      ∑ i ∈ Finset.Icc 2 6, ((6 : ℕ).choose i : ℝ) * ((8 - i).factorial : ℝ) *
        Combinatorics.incompleteBellPoly i 2 (bellUnitFromTwo ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show 2 + 6 - i = 8 - i by omega]
  rw [h8] at hmain
  have hval : ∑ i ∈ Finset.Icc 2 6, ((6 : ℕ).choose i : ℝ) * ((8 - i).factorial : ℝ) *
      Combinatorics.incompleteBellPoly i 2 (bellUnitFromTwo ℝ) = 1490 := by
    rw [show Finset.Icc 2 6 = {2, 3, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hb2, hb3, hb4, hb5, hb6]
    norm_num [Nat.choose, Nat.factorial]
  exact ⟨hb2, hb3, hb4, hb5, hb6, hmain, hval⟩

end Papers.arxiv_2607_02085
