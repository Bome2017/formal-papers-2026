module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine L. Mahu, Benoît F. Sehba,
   Cecilia D. Williams, "Weighted Product Inequalities for the Sine Function: A Gamma-Function
   Approach and Sharp Comparisons", arXiv:2604.13106 (v1), https://arxiv.org/abs/2604.13106.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Jensen

/-!
# Gamma-Function Log-Convexity and Weighted Sine Product Inequalities

This module formalizes Sections 2 and 3 of Augustine L. Mahu, Benoît F. Sehba, and
Cecilia D. Williams, *"Weighted Product Inequalities for the Sine Function: A Gamma-Function
Approach and Sharp Comparisons"*, `arXiv:2604.13106v1`.

## Main declarations

* `Papers.arxiv_2604_13106.gamma_weighted_le_prod_rpow` and
  `Papers.arxiv_2604_13106.gamma_weighted_le_prod_rpow_Ioc`: weighted geometric-mean convexity
  inequality for Euler's Gamma function (with `gamma_weighted_boundary_zero_counterexample`).
* `Papers.arxiv_2604_13106.gamma_reflection_weighted_le_prod_rpow`: symmetric paired Gamma
  inequality (with `gamma_reflection_boundary_zero_counterexample`).
* `Papers.arxiv_2604_13106.prod_sin_pi_rpow_le` and
  `Papers.arxiv_2604_13106.prod_sin_rpow_le_of_pos`: weighted sine product inequalities via
  Euler's reflection formula (Corollary 3.1, eq. (3), `BLWilliams.tex:86-90, 186-194`).
* `Papers.arxiv_2604_13106.evenBoundP`, `Papers.arxiv_2604_13106.evenBoundQ`,
  `Papers.arxiv_2604_13106.prod_even_sin_le_evenBoundP`, and
  `Papers.arxiv_2604_13106.prod_even_sin_le_evenBoundQ`: competing upper bounds for `2k`-angle
  products.
* `Papers.arxiv_2604_13106.cyclicBoundS`, `Papers.arxiv_2604_13106.cyclicBoundT`,
  `Papers.arxiv_2604_13106.prod_cyclic_sin_le_cyclicBoundS`,
  `Papers.arxiv_2604_13106.prod_cyclic_sin_le_cyclicBoundT`,
  `Papers.arxiv_2604_13106.prod_cyclic_repeatLast_le_S`, and
  `Papers.arxiv_2604_13106.prod_cyclic_repeatLast_le_T`: competing upper bounds for general
  `n`-angle cyclic products and repeated-endpoint variations.

## Source correspondence

* `arXiv:2604.13106v1` Section 2, Lemma 2.1 (`BLWilliams.tex:133-142`) ->
  `Papers.arxiv_2604_13106.gamma_weighted_le_prod_rpow`,
  `Papers.arxiv_2604_13106.gamma_weighted_le_prod_rpow_Ioc`.
* `arXiv:2604.13106v1` Section 3, Theorem 3.1 (`BLWilliams.tex:154-165`) ->
  `Papers.arxiv_2604_13106.gamma_reflection_weighted_le_prod_rpow`.
* `arXiv:2604.13106v1` Section 3, Corollary 3.1 (`BLWilliams.tex:186-194`) ->
  `Papers.arxiv_2604_13106.prod_sin_pi_rpow_le`.
* `arXiv:2604.13106v1` Section 3, Propositions 3.1–3.4 (`BLWilliams.tex:203-286`) ->
  `Papers.arxiv_2604_13106.prod_even_sin_le_evenBoundP`,
  `Papers.arxiv_2604_13106.prod_even_sin_le_evenBoundQ`,
  `Papers.arxiv_2604_13106.prod_cyclic_sin_le_cyclicBoundS`,
  `Papers.arxiv_2604_13106.prod_cyclic_sin_le_cyclicBoundT`.
* `arXiv:2604.13106v1` Section 3, Corollary 3.2 (`BLWilliams.tex:295-317`) ->
  `Papers.arxiv_2604_13106.prod_cyclic_repeatLast_le_S`,
  `Papers.arxiv_2604_13106.prod_cyclic_repeatLast_le_T`.

## Formalization Notes

See `README.md#formalization-notes` for details on the domain clarification for Lemma 2.1 and
Theorem 3.1 (`BLWilliams.tex:115-118, 128-142, 154-165`): the source writes `a_i ∈ [0, 1]` while
defining `Γ(x)` for `x > 0`; excluding the pole at `0` (where Mathlib totalizes `Real.Gamma 0 = 0`,
causing the unguarded `[0, 1]` inequalities to fail as witnessed by
`gamma_weighted_boundary_zero_counterexample` and `gamma_reflection_boundary_zero_counterexample`)
yields the domain `(0, ∞)` (and `(0, 1]`) for Lemma 2.1 and `(0, 1)` for Theorem 3.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_13106

open Finset Set

/-! ### Log-convexity of Gamma and the reflection-formula sine inequality -/

private lemma sum_one_div_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p_ : ι → ℝ} (hp_ : ∀ i ∈ s, 1 < p_ i) : 0 < ∑ i ∈ s, 1 / p_ i :=
  Finset.sum_pos (fun i hi ↦ one_div_pos.mpr (zero_lt_one.trans (hp_ i hi))) hs

private lemma harmonic_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p_ : ι → ℝ} {p : ℝ} (hp_ : ∀ i ∈ s, 1 < p_ i)
    (hp : 1 / p = ∑ i ∈ s, 1 / p_ i) : 0 < p := by
  have hsum : 0 < 1 / p := hp ▸ sum_one_div_pos hs hp_
  exact one_div_pos.mp hsum

private lemma sum_div_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p_ : ι → ℝ} {p : ℝ} (hp_ : ∀ i ∈ s, 1 < p_ i)
    (hp : 1 / p = ∑ i ∈ s, 1 / p_ i) : ∑ i ∈ s, p / p_ i = 1 := by
  have hp0 : p ≠ 0 := (harmonic_pos hs hp_ hp).ne'
  calc
    ∑ i ∈ s, p / p_ i = ∑ i ∈ s, p * (1 / p_ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = p * ∑ i ∈ s, 1 / p_ i := (Finset.mul_sum _ _ _).symm
    _ = p * (1 / p) := by rw [← hp]
    _ = 1 := mul_one_div_cancel hp0

private lemma convex_comb_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p_ a : ι → ℝ} {p : ℝ} (hp_ : ∀ i ∈ s, 1 < p_ i)
    (hp : 1 / p = ∑ i ∈ s, 1 / p_ i) (ha : ∀ i ∈ s, 0 < a i) :
    0 < ∑ i ∈ s, p * a i / p_ i := by
  have hp0 : 0 < p := harmonic_pos hs hp_ hp
  refine Finset.sum_pos (fun i hi ↦ ?_) hs
  have hpi : 0 < p_ i := zero_lt_one.trans (hp_ i hi)
  exact div_pos (mul_pos hp0 (ha i hi)) hpi

/-- Weighted geometric-mean convexity inequality for Euler's Gamma function: if `1 < p_ i` for
`i ∈ s`, `1 / p = ∑ i ∈ s, 1 / p_ i`, and
`0 < a i` for `i ∈ s`, then `Γ(∑ i ∈ s, p * a i / p_ i) ≤ ∏ i ∈ s, Γ(a i) ^ (p / p_ i)`. -/
theorem gamma_weighted_le_prod_rpow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {p_ a : ι → ℝ} {p : ℝ} (hp_ : ∀ i ∈ s, 1 < p_ i)
    (hp : 1 / p = ∑ i ∈ s, 1 / p_ i) (ha : ∀ i ∈ s, 0 < a i) :
    Real.Gamma (∑ i ∈ s, p * a i / p_ i) ≤ ∏ i ∈ s, Real.Gamma (a i) ^ (p / p_ i) := by
  have hp0 : 0 < p := harmonic_pos hs hp_ hp
  have hw_nonneg : ∀ i ∈ s, 0 ≤ p / p_ i := fun i hi ↦
    div_nonneg hp0.le (zero_lt_one.trans (hp_ i hi)).le
  have hw_sum : ∑ i ∈ s, p / p_ i = 1 := sum_div_eq_one hs hp_ hp
  have hjensen := Real.convexOn_log_Gamma.map_sum_le hw_nonneg hw_sum (fun i hi ↦ ha i hi)
  simp only [Function.comp_apply, smul_eq_mul] at hjensen
  have harg : (∑ i ∈ s, (p / p_ i) * a i) = ∑ i ∈ s, p * a i / p_ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [harg] at hjensen
  have hlog_rhs :
      (∑ i ∈ s, (p / p_ i) * Real.log (Real.Gamma (a i))) =
        Real.log (∏ i ∈ s, Real.Gamma (a i) ^ (p / p_ i)) := by
    have hne : ∀ i ∈ s, Real.Gamma (a i) ^ (p / p_ i) ≠ 0 := fun i hi ↦
      (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (ha i hi)) _).ne'
    rw [Real.log_prod hne]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.log_rpow (Real.Gamma_pos_of_pos (ha i hi))]
  rw [hlog_rhs] at hjensen
  have hlhs_pos : 0 < Real.Gamma (∑ i ∈ s, p * a i / p_ i) :=
    Real.Gamma_pos_of_pos (convex_comb_pos hs hp_ hp ha)
  have hrhs_pos : 0 < ∏ i ∈ s, Real.Gamma (a i) ^ (p / p_ i) :=
    Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (ha i hi)) _
  exact (Real.log_le_log_iff hlhs_pos hrhs_pos).mp hjensen

/-- Bounded-interval `(0, 1]` specialization of Lemma 2.1 (`BLWilliams.tex:133-142`):
for `1 < p_ i`, `1 / p = ∑ i ∈ s, 1 / p_ i`, and `a i ∈ Set.Ioc 0 1`,
`Γ(∑ i ∈ s, p * a i / p_ i) ≤ ∏ i ∈ s, Γ(a i) ^ (p / p_ i)`. -/
theorem gamma_weighted_le_prod_rpow_Ioc {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {p_ a : ι → ℝ} {p : ℝ} (hp_ : ∀ i ∈ s, 1 < p_ i)
    (hp : 1 / p = ∑ i ∈ s, 1 / p_ i) (ha : ∀ i ∈ s, a i ∈ Set.Ioc 0 1) :
    Real.Gamma (∑ i ∈ s, p * a i / p_ i) ≤ ∏ i ∈ s, Real.Gamma (a i) ^ (p / p_ i) :=
  gamma_weighted_le_prod_rpow s hs hp_ hp (fun i hi ↦ (ha i hi).1)

/-- Boundary witness explaining why Lemma 2.1 (`BLWilliams.tex:136`) excludes `a_i = 0`:
under Mathlib's totalization `Real.Gamma 0 = 0`, taking `a = ![0, 1] ∈ [0, 1]^2` with
`p_0 = p_1 = 2` and `p = 1` gives `∏ i, Γ(a_i)^(p/p_i) = 0 < Γ(1/2)`. -/
theorem gamma_weighted_boundary_zero_counterexample :
    let p_ : Fin 2 → ℝ := fun _ ↦ 2
    let p : ℝ := 1
    let a : Fin 2 → ℝ := ![0, 1]
    (∀ i : Fin 2, 1 < p_ i) ∧ 1 / p = ∑ i : Fin 2, 1 / p_ i ∧
      (∀ i : Fin 2, a i ∈ Set.Icc 0 1) ∧
      ∏ i : Fin 2, Real.Gamma (a i) ^ (p / p_ i) <
        Real.Gamma (∑ i : Fin 2, p * a i / p_ i) := by
  intro p_ p a
  have hp_ : ∀ i : Fin 2, 1 < p_ i := fun _ ↦ by norm_num [p_]
  have hp : 1 / p = ∑ i : Fin 2, 1 / p_ i := by norm_num [p, p_, Fin.sum_univ_two]
  have ha : ∀ i : Fin 2, a i ∈ Set.Icc 0 1 := fun i ↦ by
    fin_cases i <;> norm_num [a]
  have hrhs : ∏ i : Fin 2, Real.Gamma (a i) ^ (p / p_ i) = 0 := by
    rw [Fin.prod_univ_two]
    simp [a, p, p_, Real.Gamma_zero, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
  have harg : ∑ i : Fin 2, p * a i / p_ i = 1 / 2 := by
    norm_num [Fin.sum_univ_two, p, p_, a]
  rw [hrhs, harg]
  exact ⟨hp_, hp, ha, Real.Gamma_pos_of_pos (by norm_num)⟩

/-- Symmetric paired Gamma inequality (Theorem 3.1, eq. (6), `BLWilliams.tex:154-165`):
for `1 < p_ i`, `1 / p = ∑ i ∈ s, 1 / p_ i`, and `a i ∈ (0, 1)`,
`Γ(∑ i ∈ s, p * a i / p_ i) * Γ(∑ i ∈ s, p * (1 - a i) / p_ i) ≤
  ∏ i ∈ s, (Γ(a i) * Γ(1 - a i)) ^ (p / p_ i)`. -/
theorem gamma_reflection_weighted_le_prod_rpow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {p_ a : ι → ℝ} {p : ℝ} (hp_ : ∀ i ∈ s, 1 < p_ i)
    (hp : 1 / p = ∑ i ∈ s, 1 / p_ i) (ha : ∀ i ∈ s, a i ∈ Set.Ioo 0 1) :
    Real.Gamma (∑ i ∈ s, p * a i / p_ i) * Real.Gamma (∑ i ∈ s, p * (1 - a i) / p_ i) ≤
      ∏ i ∈ s, (Real.Gamma (a i) * Real.Gamma (1 - a i)) ^ (p / p_ i) := by
  have h1 := gamma_weighted_le_prod_rpow s hs hp_ hp (fun i hi ↦ (ha i hi).1)
  have h2 := gamma_weighted_le_prod_rpow s hs hp_ hp (fun i hi ↦ sub_pos.mpr (ha i hi).2)
  have h2_nonneg : 0 ≤ Real.Gamma (∑ i ∈ s, p * (1 - a i) / p_ i) :=
    (Real.Gamma_pos_of_pos (convex_comb_pos hs hp_ hp (fun i hi ↦ sub_pos.mpr (ha i hi).2))).le
  have hrhs1_nonneg : 0 ≤ ∏ i ∈ s, Real.Gamma (a i) ^ (p / p_ i) :=
    Finset.prod_nonneg fun i hi ↦
      (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (ha i hi).1) _).le
  calc
    Real.Gamma (∑ i ∈ s, p * a i / p_ i) * Real.Gamma (∑ i ∈ s, p * (1 - a i) / p_ i)
        ≤ (∏ i ∈ s, Real.Gamma (a i) ^ (p / p_ i)) *
            (∏ i ∈ s, Real.Gamma (1 - a i) ^ (p / p_ i)) :=
          mul_le_mul h1 h2 h2_nonneg hrhs1_nonneg
    _ = ∏ i ∈ s, Real.Gamma (a i) ^ (p / p_ i) * Real.Gamma (1 - a i) ^ (p / p_ i) :=
          Finset.prod_mul_distrib.symm
    _ = ∏ i ∈ s, (Real.Gamma (a i) * Real.Gamma (1 - a i)) ^ (p / p_ i) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [← Real.mul_rpow (Real.Gamma_pos_of_pos (ha i hi).1).le
            (Real.Gamma_pos_of_pos (sub_pos.mpr (ha i hi).2)).le]

/-- Boundary witness explaining why Theorem 3.1 (`BLWilliams.tex:157`) excludes `a_i ∈ {0, 1}`:
under Mathlib's totalization `Real.Gamma 0 = 0`, taking `a = ![0, 1/2] ∈ [0, 1]^2` with
`p_0 = p_1 = 2` and `p = 1` gives `∏ i, (Γ(a_i) * Γ(1 - a_i))^(p/p_i) = 0 < Γ(1/4) * Γ(3/4)`. -/
theorem gamma_reflection_boundary_zero_counterexample :
    let p_ : Fin 2 → ℝ := fun _ ↦ 2
    let p : ℝ := 1
    let a : Fin 2 → ℝ := ![0, 1 / 2]
    (∀ i : Fin 2, 1 < p_ i) ∧ 1 / p = ∑ i : Fin 2, 1 / p_ i ∧
      (∀ i : Fin 2, a i ∈ Set.Icc 0 1) ∧
      ∏ i : Fin 2, (Real.Gamma (a i) * Real.Gamma (1 - a i)) ^ (p / p_ i) <
        Real.Gamma (∑ i : Fin 2, p * a i / p_ i) *
          Real.Gamma (∑ i : Fin 2, p * (1 - a i) / p_ i) := by
  intro p_ p a
  have hp_ : ∀ i : Fin 2, 1 < p_ i := fun _ ↦ by norm_num [p_]
  have hp : 1 / p = ∑ i : Fin 2, 1 / p_ i := by norm_num [p, p_, Fin.sum_univ_two]
  have ha : ∀ i : Fin 2, a i ∈ Set.Icc 0 1 := fun i ↦ by
    fin_cases i <;> norm_num [a]
  have hrhs : ∏ i : Fin 2, (Real.Gamma (a i) * Real.Gamma (1 - a i)) ^ (p / p_ i) = 0 := by
    rw [Fin.prod_univ_two]
    simp [a, p, p_, Real.Gamma_zero, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
  have harg1 : ∑ i : Fin 2, p * a i / p_ i = 1 / 4 := by
    norm_num [Fin.sum_univ_two, p, p_, a]
  have harg2 : ∑ i : Fin 2, p * (1 - a i) / p_ i = 3 / 4 := by
    norm_num [Fin.sum_univ_two, p, p_, a]
  rw [hrhs, harg1, harg2]
  exact ⟨hp_, hp, ha,
    mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))⟩

private lemma sin_pi_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < Real.sin (Real.pi * x) := by
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) ?_
  calc
    Real.pi * x < Real.pi * 1 := mul_lt_mul_of_pos_left hx.2 Real.pi_pos
    _ = Real.pi := mul_one Real.pi

/-- Weighted sine product inequality (Corollary 3.1, `BLWilliams.tex:186-194`): for `1 < p_ i`,
`1 / p = ∑ i ∈ s, 1 / p_ i`, and `a i ∈ (0, 1)`,
`∏ i ∈ s, sin(π * a i) ^ (1 / p_ i) ≤ sin(π * ∑ i ∈ s, (p / p_ i) * a i) ^ (1 / p)`. -/
theorem prod_sin_pi_rpow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {p_ a : ι → ℝ} {p : ℝ} (hp_ : ∀ i ∈ s, 1 < p_ i)
    (hp : 1 / p = ∑ i ∈ s, 1 / p_ i) (ha : ∀ i ∈ s, a i ∈ Set.Ioo 0 1) :
    ∏ i ∈ s, Real.sin (Real.pi * a i) ^ (1 / p_ i) ≤
      Real.sin (Real.pi * ∑ i ∈ s, p / p_ i * a i) ^ (1 / p) := by
  have hp0 : 0 < p := harmonic_pos hs hp_ hp
  have hw_sum : ∑ i ∈ s, p / p_ i = 1 := sum_div_eq_one hs hp_ hp
  set A : ℝ := ∑ i ∈ s, p / p_ i * a i
  have hA_eq : A = ∑ i ∈ s, p * a i / p_ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h1A_eq : 1 - A = ∑ i ∈ s, p * (1 - a i) / p_ i := by
    calc
      1 - A = (∑ i ∈ s, p / p_ i) - ∑ i ∈ s, p / p_ i * a i := by rw [hw_sum]
      _ = ∑ i ∈ s, (p / p_ i - p / p_ i * a i) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ i ∈ s, p * (1 - a i) / p_ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hA_mem : A ∈ Set.Ioo 0 1 := by
    refine ⟨?_, ?_⟩
    · rw [hA_eq]
      exact convex_comb_pos hs hp_ hp (fun i hi ↦ (ha i hi).1)
    · rw [← sub_pos, h1A_eq]
      exact convex_comb_pos hs hp_ hp (fun i hi ↦ sub_pos.mpr (ha i hi).2)
  have hmain := gamma_reflection_weighted_le_prod_rpow s hs hp_ hp ha
  rw [← hA_eq, ← h1A_eq, Real.Gamma_mul_Gamma_one_sub A] at hmain
  have hrhs_refl :
      (∏ i ∈ s, (Real.Gamma (a i) * Real.Gamma (1 - a i)) ^ (p / p_ i)) =
        Real.pi / ∏ i ∈ s, Real.sin (Real.pi * a i) ^ (p / p_ i) := by
    have hprod_eq :
        (∏ i ∈ s, (Real.Gamma (a i) * Real.Gamma (1 - a i)) ^ (p / p_ i)) =
          ∏ i ∈ s, (Real.pi / Real.sin (Real.pi * a i)) ^ (p / p_ i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.Gamma_mul_Gamma_one_sub (a i)]
    rw [hprod_eq]
    have hdiv :
        (∏ i ∈ s, (Real.pi / Real.sin (Real.pi * a i)) ^ (p / p_ i)) =
          (∏ i ∈ s, Real.pi ^ (p / p_ i)) / ∏ i ∈ s, Real.sin (Real.pi * a i) ^ (p / p_ i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      exact Real.div_rpow Real.pi_pos.le (sin_pi_pos_of_mem_Ioo (ha i hi)).le _
    rw [hdiv, ← Real.rpow_sum_of_pos Real.pi_pos, hw_sum, Real.rpow_one]
  rw [hrhs_refl] at hmain
  have hsinA : 0 < Real.sin (Real.pi * A) := sin_pi_pos_of_mem_Ioo hA_mem
  have hprod_pos : 0 < ∏ i ∈ s, Real.sin (Real.pi * a i) ^ (p / p_ i) :=
    Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (sin_pi_pos_of_mem_Ioo (ha i hi)) _
  have hstep1 : ∏ i ∈ s, Real.sin (Real.pi * a i) ^ (p / p_ i) ≤ Real.sin (Real.pi * A) := by
    rw [div_le_div_iff₀ hsinA hprod_pos] at hmain
    exact le_of_mul_le_mul_left hmain Real.pi_pos
  have hstep2 :
      (∏ i ∈ s, Real.sin (Real.pi * a i) ^ (p / p_ i)) ^ (1 / p) ≤
        Real.sin (Real.pi * A) ^ (1 / p) :=
    Real.rpow_le_rpow hprod_pos.le hstep1 (one_div_pos.mpr hp0).le
  have hlhs_pow :
      (∏ i ∈ s, Real.sin (Real.pi * a i) ^ (p / p_ i)) ^ (1 / p) =
        ∏ i ∈ s, Real.sin (Real.pi * a i) ^ (1 / p_ i) := by
    rw [(Real.finsetProd_rpow s (fun i ↦ Real.sin (Real.pi * a i) ^ (p / p_ i))
      (fun i hi ↦ (Real.rpow_pos_of_pos (sin_pi_pos_of_mem_Ioo (ha i hi)) _).le) (1 / p)).symm]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (sin_pi_pos_of_mem_Ioo (ha i hi)).le]
    congr 1
    field_simp [hp0.ne']
  rwa [hlhs_pow] at hstep2

/-- Classical weighted sine product inequality (Section 1 equation (3), `BLWilliams.tex:86-90`):
for positive weights `α i > 0` (`i ∈ s`) and angles `θ i ∈ (0, π)`,
`∏ i ∈ s, sin(θ i) ^ α i ≤ sin(∑ i ∈ s, (α i / ∑ j ∈ s, α j) * θ i) ^ (∑ i ∈ s, α i)`. -/
theorem prod_sin_rpow_le_of_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {α θ : ι → ℝ} (hα : ∀ i ∈ s, 0 < α i) (hθ : ∀ i ∈ s, θ i ∈ Set.Ioo 0 Real.pi) :
    ∏ i ∈ s, Real.sin (θ i) ^ α i ≤
      Real.sin (∑ i ∈ s, (α i / ∑ j ∈ s, α j) * θ i) ^ (∑ i ∈ s, α i) := by
  set αSum : ℝ := ∑ j ∈ s, α j
  have hαSum : 0 < αSum := Finset.sum_pos hα hs
  let p_ : ι → ℝ := fun i ↦ 2 * αSum / α i
  let a : ι → ℝ := fun i ↦ θ i / Real.pi
  let p : ℝ := 2
  have hp_ : ∀ i ∈ s, 1 < p_ i := by
    intro i hi
    have hle : α i ≤ αSum := Finset.single_le_sum (fun j hj ↦ (hα j hj).le) hi
    rw [one_lt_div (hα i hi)]
    linarith
  have hp : 1 / p = ∑ i ∈ s, 1 / p_ i := by
    have hterm : ∀ i ∈ s, 1 / p_ i = α i / (2 * αSum) := fun i _ ↦ by
      simp only [p_, one_div, inv_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, show ∑ i ∈ s, α i = αSum from rfl]
    simp only [p]
    field_simp [hαSum.ne']
  have ha : ∀ i ∈ s, a i ∈ Set.Ioo 0 1 := by
    intro i hi
    refine ⟨div_pos (hθ i hi).1 Real.pi_pos, ?_⟩
    rw [div_lt_one Real.pi_pos]
    exact (hθ i hi).2
  have hcor := prod_sin_pi_rpow_le s hs hp_ hp ha
  have hstep1 :
      (∏ i ∈ s, Real.sin (Real.pi * a i) ^ (1 / p_ i)) ^ (2 * αSum) ≤
        (Real.sin (Real.pi * ∑ i ∈ s, p / p_ i * a i) ^ (1 / p)) ^ (2 * αSum) := by
    refine Real.rpow_le_rpow ?_ hcor (by positivity)
    exact Finset.prod_nonneg fun i hi ↦
      (Real.rpow_pos_of_pos (sin_pi_pos_of_mem_Ioo (ha i hi)) _).le
  have hlhs_eq :
      (∏ i ∈ s, Real.sin (Real.pi * a i) ^ (1 / p_ i)) ^ (2 * αSum) =
        ∏ i ∈ s, Real.sin (θ i) ^ α i := by
    rw [(Real.finsetProd_rpow s (fun i ↦ Real.sin (Real.pi * a i) ^ (1 / p_ i))
      (fun i hi ↦ (Real.rpow_pos_of_pos (sin_pi_pos_of_mem_Ioo (ha i hi)) _).le)
      (2 * αSum)).symm]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpi_a : Real.pi * a i = θ i := mul_div_cancel₀ _ Real.pi_pos.ne'
    have hexp : (1 / p_ i) * (2 * αSum) = α i := by
      simp only [p_]
      field_simp [(hα i hi).ne', hαSum.ne']
    rw [hpi_a, ← Real.rpow_mul (Real.sin_pos_of_pos_of_lt_pi (hθ i hi).1 (hθ i hi).2).le, hexp]
  have hrhs_eq :
      (Real.sin (Real.pi * ∑ i ∈ s, p / p_ i * a i) ^ (1 / p)) ^ (2 * αSum) =
        Real.sin (∑ i ∈ s, (α i / αSum) * θ i) ^ αSum := by
    have hsum_eq : Real.pi * ∑ i ∈ s, p / p_ i * a i = ∑ i ∈ s, (α i / αSum) * θ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [p, p_, a]
      field_simp [hαSum.ne', Real.pi_pos.ne']
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * ∑ i ∈ s, p / p_ i * a i) := by
      rw [hsum_eq]
      refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).le
      · exact Finset.sum_pos (fun i hi ↦ mul_pos (div_pos (hα i hi) hαSum) (hθ i hi).1) hs
      · calc
          ∑ i ∈ s, (α i / αSum) * θ i < ∑ i ∈ s, (α i / αSum) * Real.pi := by
            refine Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ ?_
            exact mul_lt_mul_of_pos_left (hθ i hi).2 (div_pos (hα i hi) hαSum)
          _ = (∑ i ∈ s, α i / αSum) * Real.pi := (Finset.sum_mul _ _ _).symm
          _ = 1 * Real.pi := by rw [← Finset.sum_div, show ∑ i ∈ s, α i = αSum from rfl,
            div_self hαSum.ne']
          _ = Real.pi := one_mul Real.pi
    rw [← Real.rpow_mul hsin_nonneg, hsum_eq]
    have hexp2 : (1 / p) * (2 * αSum) = αSum := by
      simp only [p]
      ring
    rw [hexp2]
  rwa [hlhs_eq, hrhs_eq] at hstep1

/-! ### Even-index (`2k`-angle) paired bounds -/

/-- Total weight `λ = ∑_{i=1}^k ((1 - λ_{2i}) + λ_{2i-1})` for a `2k`-tuple `lam`
(indexed `0`-based by `Fin (2 * k)`). -/
@[expose] def evenWeightSum {k : ℕ} (lam : Fin (2 * k) → ℝ) : ℝ :=
  ∑ i : Fin k, ((1 - lam ⟨2 * i.1 + 1, by omega⟩) + lam ⟨2 * i.1, by omega⟩)

/-- Unnormalized numerator `σ_P = ∑_{i=1}^k λ_{2i-1}` for the first `2k`-angle bound. -/
@[expose] def evenArgP {k : ℕ} (lam : Fin (2 * k) → ℝ) : ℝ :=
  ∑ i : Fin k, lam ⟨2 * i.1, by omega⟩

/-- Unnormalized numerator `σ_Q = 2 ∑_{i=1}^k λ_{2i-1} (1 - λ_{2i})` for the second `2k`-angle
bound. -/
@[expose] def evenArgQ {k : ℕ} (lam : Fin (2 * k) → ℝ) : ℝ :=
  2 * ∑ i : Fin k, lam ⟨2 * i.1, by omega⟩ * (1 - lam ⟨2 * i.1 + 1, by omega⟩)

/-- First upper bound `P` in Proposition 3.1 (`BLWilliams.tex:203-215`). -/
@[expose] def evenBoundP {k : ℕ} (lam : Fin (2 * k) → ℝ) : ℝ :=
  Real.sin (Real.pi * (evenArgP lam / evenWeightSum lam)) ^ evenWeightSum lam

/-- Second upper bound `Q` in Proposition 3.2 (`BLWilliams.tex:234-243`). -/
@[expose] def evenBoundQ {k : ℕ} (lam : Fin (2 * k) → ℝ) : ℝ :=
  Real.sin (Real.pi * (evenArgQ lam / evenWeightSum lam)) ^ evenWeightSum lam

@[simp]
lemma evenWeightSum_def {k : ℕ} (lam : Fin (2 * k) → ℝ) :
    evenWeightSum lam =
      ∑ i : Fin k, ((1 - lam ⟨2 * i.1 + 1, by omega⟩) + lam ⟨2 * i.1, by omega⟩) :=
  rfl

@[simp]
lemma evenArgP_def {k : ℕ} (lam : Fin (2 * k) → ℝ) :
    evenArgP lam = ∑ i : Fin k, lam ⟨2 * i.1, by omega⟩ :=
  rfl

@[simp]
lemma evenArgQ_def {k : ℕ} (lam : Fin (2 * k) → ℝ) :
    evenArgQ lam = 2 * ∑ i : Fin k, lam ⟨2 * i.1, by omega⟩ * (1 - lam ⟨2 * i.1 + 1, by omega⟩) :=
  rfl

@[simp]
lemma evenBoundP_def {k : ℕ} (lam : Fin (2 * k) → ℝ) :
    evenBoundP lam = Real.sin (Real.pi * (evenArgP lam / evenWeightSum lam)) ^ evenWeightSum lam :=
  rfl

@[simp]
lemma evenBoundQ_def {k : ℕ} (lam : Fin (2 * k) → ℝ) :
    evenBoundQ lam = Real.sin (Real.pi * (evenArgQ lam / evenWeightSum lam)) ^ evenWeightSum lam :=
  rfl

/-- Positivity of `evenWeightSum lam` for `k ≥ 1` and `lam j ∈ (0, 1)`. -/
lemma evenWeightSum_pos {k : ℕ} (hk : 1 ≤ k) {lam : Fin (2 * k) → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Ioo 0 1) : 0 < evenWeightSum lam := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have h1 : 0 < 1 - lam ⟨2 * i.1 + 1, by omega⟩ := sub_pos.mpr (hlam _).2
  have h2 : 0 < lam ⟨2 * i.1, by omega⟩ := (hlam _).1
  linarith

private lemma sum_fin_two_mul {k : ℕ} (f : Fin (2 * k) → ℝ) :
    (∑ j : Fin (2 * k), f j) =
      ∑ i : Fin k, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g : Fin ((2 * k + 1) + 1) → ℝ := fun j ↦ f ⟨j.1, by omega⟩
    have hsplit : (∑ j : Fin (2 * (k + 1)), f j) = ∑ j : Fin ((2 * k + 1) + 1), g j := by
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hhead :
        (∑ i : Fin (2 * k), g i.castSucc.castSucc) =
          ∑ i : Fin k, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) :=
      ih (fun j : Fin (2 * k) ↦ g j.castSucc.castSucc)
    rw [hsplit, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hhead, Fin.sum_univ_castSucc]
    simp only [g, Fin.val_castSucc, Fin.val_last]
    ring

private lemma prod_fin_two_mul {k : ℕ} (f : Fin (2 * k) → ℝ) :
    (∏ j : Fin (2 * k), f j) =
      ∏ i : Fin k, (f ⟨2 * i.1, by omega⟩ * f ⟨2 * i.1 + 1, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g : Fin ((2 * k + 1) + 1) → ℝ := fun j ↦ f ⟨j.1, by omega⟩
    have hsplit : (∏ j : Fin (2 * (k + 1)), f j) = ∏ j : Fin ((2 * k + 1) + 1), g j := by
      refine Finset.prod_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hhead :
        (∏ i : Fin (2 * k), g i.castSucc.castSucc) =
          ∏ i : Fin k, (f ⟨2 * i.1, by omega⟩ * f ⟨2 * i.1 + 1, by omega⟩) :=
      ih (fun j : Fin (2 * k) ↦ g j.castSucc.castSucc)
    rw [hsplit, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hhead, Fin.prod_univ_castSucc]
    simp only [g, Fin.val_castSucc, Fin.val_last]
    ring

/-- First upper bound for `2k`-angle products (Proposition 3.1, `BLWilliams.tex:203-215`):
for `k ≥ 1` and `lam j ∈ (0, 1)`,
`∏ i : Fin k, sin(π * lam (2i)) ^ (1 - lam (2i + 1)) * sin(π * lam (2i + 1)) ^ lam (2i) ≤
  evenBoundP lam`. -/
theorem prod_even_sin_le_evenBoundP {k : ℕ} (hk : 1 ≤ k) {lam : Fin (2 * k) → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Ioo 0 1) :
    (∏ i : Fin k,
      Real.sin (Real.pi * lam ⟨2 * i.1, by omega⟩) ^ (1 - lam ⟨2 * i.1 + 1, by omega⟩) *
        Real.sin (Real.pi * lam ⟨2 * i.1 + 1, by omega⟩) ^ lam ⟨2 * i.1, by omega⟩) ≤
      evenBoundP lam := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, Nat.mul_pos (by norm_num) hk⟩⟩
  let p_ : Fin (2 * k) → ℝ := fun j ↦
    if hev : Even j.1 then
      1 / (1 - lam ⟨j.1 + 1, by rcases hev with ⟨m, hm⟩; have := j.2; omega⟩)
    else
      1 / lam ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
  let a : Fin (2 * k) → ℝ := lam
  let p : ℝ := 1 / evenWeightSum lam
  have hp_ : ∀ j ∈ (Finset.univ : Finset (Fin (2 * k))), 1 < p_ j := by
    intro j _
    simp only [p_]
    split_ifs with hev
    · exact one_lt_one_div (sub_pos.mpr (hlam _).2) (sub_lt_self 1 (hlam _).1)
    · exact one_lt_one_div (hlam _).1 (hlam _).2
  have hp : 1 / p = ∑ j ∈ Finset.univ, 1 / p_ j := by
    simp only [p, one_div_one_div]
    rw [sum_fin_two_mul]
    simp only [evenWeightSum_def, p_]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : Even (2 * i.1) := even_two_mul i.1
    have hodd : ¬Even (2 * i.1 + 1) := by simp
    simp only [hev, hodd, ↓reduceDIte, one_div_one_div, add_tsub_cancel_right]
  have hcor := prod_sin_pi_rpow_le Finset.univ Finset.univ_nonempty hp_ hp (fun j _ ↦ hlam j)
  have hlhs :
      (∏ j : Fin (2 * k), Real.sin (Real.pi * a j) ^ (1 / p_ j)) =
        ∏ i : Fin k,
          Real.sin (Real.pi * lam ⟨2 * i.1, by omega⟩) ^ (1 - lam ⟨2 * i.1 + 1, by omega⟩) *
            Real.sin (Real.pi * lam ⟨2 * i.1 + 1, by omega⟩) ^ lam ⟨2 * i.1, by omega⟩ := by
    rw [prod_fin_two_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hev : Even (2 * i.1) := even_two_mul i.1
    have hodd : ¬Even (2 * i.1 + 1) := by simp
    simp only [a, p_, hev, hodd, ↓reduceDIte, one_div_one_div, add_tsub_cancel_right]
  have hrhs :
      Real.sin (Real.pi * ∑ j : Fin (2 * k), p / p_ j * a j) ^ (1 / p) = evenBoundP lam := by
    have hsum :
        (∑ j : Fin (2 * k), p / p_ j * a j) = evenArgP lam / evenWeightSum lam := by
      rw [sum_fin_two_mul]
      simp only [p, p_, a, evenArgP_def]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev : Even (2 * i.1) := even_two_mul i.1
      have hodd : ¬Even (2 * i.1 + 1) := by simp
      simp only [hev, hodd, ↓reduceDIte, div_div_eq_mul_div, div_one, add_tsub_cancel_right]
      ring
    rw [hsum]
    simp only [p, one_div_one_div, evenBoundP_def]
  rwa [hlhs, hrhs] at hcor

/-- Second upper bound for `2k`-angle products (Proposition 3.2, `BLWilliams.tex:234-243`):
for `k ≥ 1` and `lam j ∈ (0, 1)`,
`∏ i : Fin k, sin(π * lam (2i)) ^ (1 - lam (2i + 1)) * sin(π * lam (2i + 1)) ^ lam (2i) ≤
  evenBoundQ lam`. -/
theorem prod_even_sin_le_evenBoundQ {k : ℕ} (hk : 1 ≤ k) {lam : Fin (2 * k) → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Ioo 0 1) :
    (∏ i : Fin k,
      Real.sin (Real.pi * lam ⟨2 * i.1, by omega⟩) ^ (1 - lam ⟨2 * i.1 + 1, by omega⟩) *
        Real.sin (Real.pi * lam ⟨2 * i.1 + 1, by omega⟩) ^ lam ⟨2 * i.1, by omega⟩) ≤
      evenBoundQ lam := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, Nat.mul_pos (by norm_num) hk⟩⟩
  let p_ : Fin (2 * k) → ℝ := fun j ↦
    if hev : Even j.1 then
      1 / (1 - lam ⟨j.1 + 1, by rcases hev with ⟨m, hm⟩; have := j.2; omega⟩)
    else
      1 / lam ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
  let a : Fin (2 * k) → ℝ := fun j ↦
    if Even j.1 then lam j else 1 - lam j
  let p : ℝ := 1 / evenWeightSum lam
  have hp_ : ∀ j ∈ (Finset.univ : Finset (Fin (2 * k))), 1 < p_ j := by
    intro j _
    simp only [p_]
    split_ifs with hev
    · exact one_lt_one_div (sub_pos.mpr (hlam _).2) (sub_lt_self 1 (hlam _).1)
    · exact one_lt_one_div (hlam _).1 (hlam _).2
  have hp : 1 / p = ∑ j ∈ Finset.univ, 1 / p_ j := by
    simp only [p, one_div_one_div]
    rw [sum_fin_two_mul]
    simp only [evenWeightSum_def, p_]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : Even (2 * i.1) := even_two_mul i.1
    have hodd : ¬Even (2 * i.1 + 1) := by simp
    simp only [hev, hodd, ↓reduceDIte, one_div_one_div, add_tsub_cancel_right]
  have ha : ∀ j ∈ (Finset.univ : Finset (Fin (2 * k))), a j ∈ Set.Ioo 0 1 := by
    intro j _
    simp only [a]
    split_ifs with hev
    · exact hlam j
    · exact ⟨sub_pos.mpr (hlam j).2, sub_lt_self 1 (hlam j).1⟩
  have hcor := prod_sin_pi_rpow_le Finset.univ Finset.univ_nonempty hp_ hp ha
  have hlhs :
      (∏ j : Fin (2 * k), Real.sin (Real.pi * a j) ^ (1 / p_ j)) =
        ∏ i : Fin k,
          Real.sin (Real.pi * lam ⟨2 * i.1, by omega⟩) ^ (1 - lam ⟨2 * i.1 + 1, by omega⟩) *
            Real.sin (Real.pi * lam ⟨2 * i.1 + 1, by omega⟩) ^ lam ⟨2 * i.1, by omega⟩ := by
    rw [prod_fin_two_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hev : Even (2 * i.1) := even_two_mul i.1
    have hodd : ¬Even (2 * i.1 + 1) := by simp
    simp only [a, p_, hev, hodd, ↓reduceIte, ↓reduceDIte, one_div_one_div, add_tsub_cancel_right]
    have hsin : Real.sin (Real.pi * (1 - lam ⟨2 * i.1 + 1, by omega⟩)) =
        Real.sin (Real.pi * lam ⟨2 * i.1 + 1, by omega⟩) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [hsin]
  have hrhs :
      Real.sin (Real.pi * ∑ j : Fin (2 * k), p / p_ j * a j) ^ (1 / p) = evenBoundQ lam := by
    have hsum :
        (∑ j : Fin (2 * k), p / p_ j * a j) = evenArgQ lam / evenWeightSum lam := by
      rw [sum_fin_two_mul]
      simp only [p, p_, a, evenArgQ_def, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev : Even (2 * i.1) := even_two_mul i.1
      have hodd : ¬Even (2 * i.1 + 1) := by simp
      simp only [hev, hodd, ↓reduceIte, ↓reduceDIte, div_div_eq_mul_div, div_one,
        add_tsub_cancel_right]
      ring
    rw [hsum]
    simp only [p, one_div_one_div, evenBoundQ_def]
  rwa [hlhs, hrhs] at hcor

/-! ### General `n`-angle cyclic bounds -/

/-- Total weight `λ = ∑_{i=1}^n λ_i` for an `n`-tuple `lam`. -/
@[expose] def cyclicWeightSum {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, lam i

/-- Unnormalized numerator `σ = ∑_{i=1}^{n-1} λ_{i+1}(1 - λ_i) + λ_1 λ_n` for the first
general cyclic bound `S`. -/
@[expose] def cyclicArgS {n : ℕ} (lam : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i : Fin n, lam i.succ * (1 - lam i.castSucc)) + lam 0 * lam (Fin.last n)

/-- Unnormalized numerator `τ = ∑_{i=1}^{n-1} λ_{i+1} λ_i + λ_1 λ_n` for the second general
cyclic bound `T`. -/
@[expose] def cyclicArgT {n : ℕ} (lam : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i : Fin n, lam i.succ * lam i.castSucc) + lam 0 * lam (Fin.last n)

/-- First cyclic upper bound `S` in Proposition 3.3 (`BLWilliams.tex:257-268`). -/
@[expose] def cyclicBoundS {n : ℕ} (lam : Fin (n + 1) → ℝ) : ℝ :=
  Real.sin (Real.pi / cyclicWeightSum lam * cyclicArgS lam) ^ cyclicWeightSum lam

/-- Second cyclic upper bound `T` in Proposition 3.4 (`BLWilliams.tex:276-286`). -/
@[expose] def cyclicBoundT {n : ℕ} (lam : Fin (n + 1) → ℝ) : ℝ :=
  Real.sin (Real.pi / cyclicWeightSum lam * cyclicArgT lam) ^ cyclicWeightSum lam

@[simp]
lemma cyclicWeightSum_def {n : ℕ} (lam : Fin n → ℝ) :
    cyclicWeightSum lam = ∑ i : Fin n, lam i :=
  rfl

@[simp]
lemma cyclicArgS_def {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    cyclicArgS lam =
      (∑ i : Fin n, lam i.succ * (1 - lam i.castSucc)) + lam 0 * lam (Fin.last n) :=
  rfl

@[simp]
lemma cyclicArgT_def {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    cyclicArgT lam =
      (∑ i : Fin n, lam i.succ * lam i.castSucc) + lam 0 * lam (Fin.last n) :=
  rfl

@[simp]
lemma cyclicBoundS_def {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    cyclicBoundS lam =
      Real.sin (Real.pi / cyclicWeightSum lam * cyclicArgS lam) ^ cyclicWeightSum lam :=
  rfl

@[simp]
lemma cyclicBoundT_def {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    cyclicBoundT lam =
      Real.sin (Real.pi / cyclicWeightSum lam * cyclicArgT lam) ^ cyclicWeightSum lam :=
  rfl

/-- Positivity of `cyclicWeightSum lam` for `lam : Fin (n + 1) → ℝ` with `lam i ∈ (0, 1)`. -/
lemma cyclicWeightSum_pos {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) : 0 < cyclicWeightSum lam :=
  Finset.sum_pos (fun i _ ↦ (hlam i).1) Finset.univ_nonempty

private def cyclicNextWeight {n : ℕ} (lam : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun i : Fin n ↦ lam i.succ) (lam 0)

@[simp]
private lemma cyclicNextWeight_castSucc {n : ℕ} (lam : Fin (n + 1) → ℝ) (i : Fin n) :
    cyclicNextWeight lam i.castSucc = lam i.succ :=
  Fin.snoc_castSucc _ _ i

@[simp]
private lemma cyclicNextWeight_last {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    cyclicNextWeight lam (Fin.last n) = lam 0 :=
  Fin.snoc_last _ _

private lemma cyclicNextWeight_mem_Ioo {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) (j : Fin (n + 1)) :
    cyclicNextWeight lam j ∈ Set.Ioo 0 1 := by
  refine Fin.lastCases ?_ ?_ j
  · simpa using hlam 0
  · intro i
    simpa using hlam i.succ

private lemma sum_cyclicNextWeight {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), cyclicNextWeight lam j) = cyclicWeightSum lam := by
  rw [Fin.sum_univ_castSucc, cyclicWeightSum_def, Fin.sum_univ_succ]
  simp only [cyclicNextWeight_castSucc, cyclicNextWeight_last]
  ring

/-- First upper bound for general `n`-angle cyclic products
(Proposition 3.3, `BLWilliams.tex:257-268`): for `lam : Fin (n + 1) → ℝ` with `lam i ∈ (0, 1)`,
`(∏ i : Fin n, sin(π * lam i.castSucc) ^ lam i.succ) * sin(π * lam (Fin.last n)) ^ lam 0 ≤
  cyclicBoundS lam`. -/
theorem prod_cyclic_sin_le_cyclicBoundS {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) :
    (∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ) *
      Real.sin (Real.pi * lam (Fin.last n)) ^ lam 0 ≤ cyclicBoundS lam := by
  let p_ : Fin (n + 1) → ℝ := fun j ↦ 1 / cyclicNextWeight lam j
  let a : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ 1 - lam i.castSucc) (lam (Fin.last n))
  let p : ℝ := 1 / cyclicWeightSum lam
  have hp_ : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 1 < p_ j := by
    intro j _
    have hmem := cyclicNextWeight_mem_Ioo hlam j
    exact one_lt_one_div hmem.1 hmem.2
  have hp : 1 / p = ∑ j ∈ Finset.univ, 1 / p_ j := by
    simp only [p, p_, one_div_one_div]
    exact (sum_cyclicNextWeight lam).symm
  have ha : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), a j ∈ Set.Ioo 0 1 := by
    intro j _
    refine Fin.lastCases ?_ ?_ j
    · simpa [a] using hlam (Fin.last n)
    · intro i
      simp only [a, Fin.snoc_castSucc]
      exact ⟨sub_pos.mpr (hlam i.castSucc).2, sub_lt_self 1 (hlam i.castSucc).1⟩
  have hcor := prod_sin_pi_rpow_le Finset.univ Finset.univ_nonempty hp_ hp ha
  have hlhs :
      (∏ j : Fin (n + 1), Real.sin (Real.pi * a j) ^ (1 / p_ j)) =
        (∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ) *
          Real.sin (Real.pi * lam (Fin.last n)) ^ lam 0 := by
    rw [Fin.prod_univ_castSucc]
    simp only [a, p_, one_div_one_div, Fin.snoc_castSucc, Fin.snoc_last, cyclicNextWeight_castSucc,
      cyclicNextWeight_last]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsin :
        Real.sin (Real.pi * (1 - lam i.castSucc)) = Real.sin (Real.pi * lam i.castSucc) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [hsin]
  have hrhs :
      Real.sin (Real.pi * ∑ j : Fin (n + 1), p / p_ j * a j) ^ (1 / p) = cyclicBoundS lam := by
    have hsum :
        Real.pi * ∑ j : Fin (n + 1), p / p_ j * a j =
          Real.pi / cyclicWeightSum lam * cyclicArgS lam := by
      rw [Fin.sum_univ_castSucc]
      simp only [p, p_, a, div_div_eq_mul_div, div_one, Fin.snoc_castSucc, Fin.snoc_last,
        cyclicNextWeight_castSucc, cyclicNextWeight_last, cyclicArgS_def]
      have hfactor :
          (∑ x : Fin n, 1 / cyclicWeightSum lam * lam x.succ * (1 - lam x.castSucc)) =
            1 / cyclicWeightSum lam * ∑ x : Fin n, lam x.succ * (1 - lam x.castSucc) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [hfactor]
      ring
    rw [hsum]
    simp only [p, one_div_one_div, cyclicBoundS_def]
  rwa [hlhs, hrhs] at hcor

/-- Second upper bound for general `n`-angle cyclic products
(Proposition 3.4, `BLWilliams.tex:276-286`): for `lam : Fin (n + 1) → ℝ` with `lam i ∈ (0, 1)`,
`(∏ i : Fin n, sin(π * lam i.castSucc) ^ lam i.succ) * sin(π * lam (Fin.last n)) ^ lam 0 ≤
  cyclicBoundT lam`. -/
theorem prod_cyclic_sin_le_cyclicBoundT {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) :
    (∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ) *
      Real.sin (Real.pi * lam (Fin.last n)) ^ lam 0 ≤ cyclicBoundT lam := by
  let p_ : Fin (n + 1) → ℝ := fun j ↦ 1 / cyclicNextWeight lam j
  let p : ℝ := 1 / cyclicWeightSum lam
  have hp_ : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 1 < p_ j := by
    intro j _
    have hmem := cyclicNextWeight_mem_Ioo hlam j
    exact one_lt_one_div hmem.1 hmem.2
  have hp : 1 / p = ∑ j ∈ Finset.univ, 1 / p_ j := by
    simp only [p, p_, one_div_one_div]
    exact (sum_cyclicNextWeight lam).symm
  have hcor := prod_sin_pi_rpow_le Finset.univ Finset.univ_nonempty hp_ hp (fun j _ ↦ hlam j)
  have hlhs :
      (∏ j : Fin (n + 1), Real.sin (Real.pi * lam j) ^ (1 / p_ j)) =
        (∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ) *
          Real.sin (Real.pi * lam (Fin.last n)) ^ lam 0 := by
    rw [Fin.prod_univ_castSucc]
    simp only [p_, one_div_one_div, cyclicNextWeight_castSucc, cyclicNextWeight_last]
  have hrhs :
      Real.sin (Real.pi * ∑ j : Fin (n + 1), p / p_ j * lam j) ^ (1 / p) = cyclicBoundT lam := by
    have hsum :
        Real.pi * ∑ j : Fin (n + 1), p / p_ j * lam j =
          Real.pi / cyclicWeightSum lam * cyclicArgT lam := by
      rw [Fin.sum_univ_castSucc]
      simp only [p, p_, div_div_eq_mul_div, div_one, cyclicNextWeight_castSucc,
        cyclicNextWeight_last, cyclicArgT_def]
      have hfactor :
          (∑ x : Fin n, 1 / cyclicWeightSum lam * lam x.succ * lam x.castSucc) =
            1 / cyclicWeightSum lam * ∑ x : Fin n, lam x.succ * lam x.castSucc := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [hfactor]
      ring
    rw [hsum]
    simp only [p, one_div_one_div, cyclicBoundT_def]
  rwa [hlhs, hrhs] at hcor

/-- Repeated-endpoint variation of Proposition 3.3 (Corollary 3.2 first bound,
`BLWilliams.tex:295-305`): obtained by setting `λ_{n+1} = λ_n` in
`prod_cyclic_sin_le_cyclicBoundS`. -/
theorem prod_cyclic_repeatLast_le_S {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) :
    let lamTot := (∑ i : Fin n, lam i.castSucc) + 2 * lam (Fin.last n)
    (∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ) *
        Real.sin (Real.pi * lam (Fin.last n)) ^ (lam 0 + lam (Fin.last n)) ≤
      Real.sin (Real.pi / lamTot *
        ((∑ i : Fin n, lam i.succ * (1 - lam i.castSucc)) +
          lam (Fin.last n) * (lam 0 + 1 - lam (Fin.last n)))) ^ lamTot := by
  intro lamTot
  let lam' : Fin (n + 2) → ℝ := Fin.snoc lam (lam (Fin.last n))
  have hlam' : ∀ j, lam' j ∈ Set.Ioo 0 1 := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [lam'] using hlam (Fin.last n)
    · intro i
      simpa [lam'] using hlam i
  have hprop := prod_cyclic_sin_le_cyclicBoundS hlam'
  have hweight : cyclicWeightSum lam' = lamTot := by
    simp only [cyclicWeightSum_def, lam', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      lamTot]
    ring
  have hcast : ∀ i : Fin n, lam' i.castSucc.castSucc = lam i.castSucc := fun i ↦ by
    simp [lam']
  have hsuc : ∀ i : Fin n, lam' i.castSucc.succ = lam i.succ := fun i ↦ by
    change lam' i.succ.castSucc = lam i.succ
    exact Fin.snoc_castSucc _ _ _
  have hlast_suc : lam' (Fin.last n).succ = lam (Fin.last n) := by
    have heq : ((Fin.last n : Fin (n + 1)).succ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [heq]
    simp [lam']
  have hlast_cast : lam' (Fin.last n).castSucc = lam (Fin.last n) := by
    simp [lam']
  have hlast_fin : lam' (Fin.last (n + 1)) = lam (Fin.last n) := by
    simp [lam']
  have h0 : lam' 0 = lam 0 := by
    have heq : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [heq]
    simp [lam']
  have hlhs :
      (∏ i : Fin (n + 1), Real.sin (Real.pi * lam' i.castSucc) ^ lam' i.succ) *
          Real.sin (Real.pi * lam' (Fin.last (n + 1))) ^ lam' 0 =
        (∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ) *
          Real.sin (Real.pi * lam (Fin.last n)) ^ (lam 0 + lam (Fin.last n)) := by
    rw [Fin.prod_univ_castSucc]
    have hprod :
        (∏ i : Fin n, Real.sin (Real.pi * lam' i.castSucc.castSucc) ^ lam' i.castSucc.succ) =
          ∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hcast, hsuc]
    rw [hprod, hlast_cast, hlast_suc, hlast_fin, h0, mul_assoc,
      ← Real.rpow_add (sin_pi_pos_of_mem_Ioo (hlam (Fin.last n))), add_comm]
  have hrhs :
      cyclicBoundS lam' =
        Real.sin (Real.pi / lamTot *
          ((∑ i : Fin n, lam i.succ * (1 - lam i.castSucc)) +
            lam (Fin.last n) * (lam 0 + 1 - lam (Fin.last n)))) ^ lamTot := by
    simp only [cyclicBoundS_def, hweight]
    congr 2
    rw [cyclicArgS_def, Fin.sum_univ_castSucc]
    have hsum :
        (∑ i : Fin n, lam' i.castSucc.succ * (1 - lam' i.castSucc.castSucc)) =
          ∑ i : Fin n, lam i.succ * (1 - lam i.castSucc) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcast, hsuc]
    rw [hsum, hlast_cast, hlast_suc, hlast_fin, h0]
    ring
  rwa [hlhs, hrhs] at hprop

/-- Repeated-endpoint variation of Proposition 3.4 (Corollary 3.2 second bound,
`BLWilliams.tex:295-315`): obtained by setting `λ_{n+1} = λ_n` in
`prod_cyclic_sin_le_cyclicBoundT`. -/
theorem prod_cyclic_repeatLast_le_T {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) :
    let lamTot := (∑ i : Fin n, lam i.castSucc) + 2 * lam (Fin.last n)
    (∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ) *
        Real.sin (Real.pi * lam (Fin.last n)) ^ (lam 0 + lam (Fin.last n)) ≤
      Real.sin (Real.pi / lamTot *
        ((∑ i : Fin n, lam i.succ * lam i.castSucc) +
          lam (Fin.last n) * (lam 0 + lam (Fin.last n)))) ^ lamTot := by
  intro lamTot
  let lam' : Fin (n + 2) → ℝ := Fin.snoc lam (lam (Fin.last n))
  have hlam' : ∀ j, lam' j ∈ Set.Ioo 0 1 := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [lam'] using hlam (Fin.last n)
    · intro i
      simpa [lam'] using hlam i
  have hprop := prod_cyclic_sin_le_cyclicBoundT hlam'
  have hweight : cyclicWeightSum lam' = lamTot := by
    simp only [cyclicWeightSum_def, lam', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      lamTot]
    ring
  have hcast : ∀ i : Fin n, lam' i.castSucc.castSucc = lam i.castSucc := fun i ↦ by
    simp [lam']
  have hsuc : ∀ i : Fin n, lam' i.castSucc.succ = lam i.succ := fun i ↦ by
    change lam' i.succ.castSucc = lam i.succ
    exact Fin.snoc_castSucc _ _ _
  have hlast_suc : lam' (Fin.last n).succ = lam (Fin.last n) := by
    have heq : ((Fin.last n : Fin (n + 1)).succ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [heq]
    simp [lam']
  have hlast_cast : lam' (Fin.last n).castSucc = lam (Fin.last n) := by
    simp [lam']
  have hlast_fin : lam' (Fin.last (n + 1)) = lam (Fin.last n) := by
    simp [lam']
  have h0 : lam' 0 = lam 0 := by
    have heq : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [heq]
    simp [lam']
  have hlhs :
      (∏ i : Fin (n + 1), Real.sin (Real.pi * lam' i.castSucc) ^ lam' i.succ) *
          Real.sin (Real.pi * lam' (Fin.last (n + 1))) ^ lam' 0 =
        (∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ) *
          Real.sin (Real.pi * lam (Fin.last n)) ^ (lam 0 + lam (Fin.last n)) := by
    rw [Fin.prod_univ_castSucc]
    have hprod :
        (∏ i : Fin n, Real.sin (Real.pi * lam' i.castSucc.castSucc) ^ lam' i.castSucc.succ) =
          ∏ i : Fin n, Real.sin (Real.pi * lam i.castSucc) ^ lam i.succ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hcast, hsuc]
    rw [hprod, hlast_cast, hlast_suc, hlast_fin, h0, mul_assoc,
      ← Real.rpow_add (sin_pi_pos_of_mem_Ioo (hlam (Fin.last n))), add_comm]
  have hrhs :
      cyclicBoundT lam' =
        Real.sin (Real.pi / lamTot *
          ((∑ i : Fin n, lam i.succ * lam i.castSucc) +
            lam (Fin.last n) * (lam 0 + lam (Fin.last n)))) ^ lamTot := by
    simp only [cyclicBoundT_def, hweight]
    congr 2
    rw [cyclicArgT_def, Fin.sum_univ_castSucc]
    have hsum :
        (∑ i : Fin n, lam' i.castSucc.succ * lam' i.castSucc.castSucc) =
          ∑ i : Fin n, lam i.succ * lam i.castSucc := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcast, hsuc]
    rw [hsum, hlast_cast, hlast_suc, hlast_fin, h0]
    ring
  rwa [hlhs, hrhs] at hprop

end Papers.arxiv_2604_13106
