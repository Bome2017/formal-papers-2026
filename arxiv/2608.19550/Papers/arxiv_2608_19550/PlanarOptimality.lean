module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.PlanarOptimalityBase

import Mathlib.FieldTheory.Finite.Basic

/-!
# Optimality of Planar Balanced Quasi-Arcs and the Full Fundamental Triangle

Global optimality of balanced quasi-arcs of parameter $(q - 1)/2$ among all balanced
triangle-side point configurations in $\mathrm{PG}(2, q)$ for odd $q$, together with exact
counting and asymptotic expectation formulas for the full fundamental triangle in
$\mathrm{PG}(2, q)$, under standard Lean axioms.

## Main declarations

All declarations below live in `Papers.arxiv_2608_19550`:

* `planarSideBaseExpectation`, `optimalPlanarSideExpectation`,
  `planarSideBaseExpectation_half_eq_optimal`: base expectation function $F(a)$ and optimal
  odd-$q$ recovery expectation formula.
* `multisetRecoveryExpectation_eq_of_balanced_triangle_sides`,
  `worstCaseRecoveryExpectation_eq_of_balanced_triangle_sides`,
  `multisetRecoveryExpectation_fundamentalPoint_eq_of_balanced_triangle_sides`: exact expectation
  formula $F(a) + t / \binom{3a + 2}{3}$ and independence of the chosen fundamental point $P_i$.
* `planarSideBaseExpectation_succ_sub`, `planarSideBaseExpectation_strictAntiOn`,
  `planarSideBaseExpectation_nat_strictAnti`: strict monotonicity of $F(a)$ on $[0, \infty)$.
* `generalThreeSecantCount_ge_of_gt_half`: lower bound $t \ge 2a(a - (q - 1)/2)$ on general
  $3$-secant lines when $a > (q - 1)/2$.
* `optimalPlanarSideExpectation_le_of_balanced_triangle_sides`,
  `optimalPlanarSideExpectation_le_worstCase_of_balanced_triangle_sides`,
  `multisetRecoveryExpectation_eq_optimalPlanarSideExpectation_iff`,
  `worstCaseRecoveryExpectation_eq_optimalPlanarSideExpectation_iff`,
  `exists_attains_optimalPlanarSideExpectation`, `exists_optimal_planar_side_witness_zmod_five`,
  `tendsto_optimalPlanarSideExpectation`, `tendsto_optimalPlanarSideExpectation_div_three`:
  odd-$q$ optimality, equality characterization at $a = (q - 1)/2$ for balanced quasi-arcs,
  attainment, concrete $\mathbb{F}_5$ witness, and asymptotic limits $17 / 6$ and $17 / 18$.
* `fullTriangleExpectationFormula`, `ncard_simplexEdges_pg_two`,
  `multisetRecoveryExpectation_simplexEdges_pg_two`,
  `worstCaseRecoveryExpectation_simplexEdges_pg_two`, `tendsto_fullTriangleExpectationFormula`,
  `tendsto_fullTriangleExpectationFormula_div_three`: exact size $3q$, closed-form expectation
  $(17q^2 - 18q + 4)/((3q - 2)(2q - 1))$, and asymptotic limits $17 / 6$ and $17 / 18$ for the
  full fundamental triangle in $\mathrm{PG}(2, q)$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`), Section 3.2, lines 1141–1344:

* Theorem  (lines 1143–1289) and Equations
  , , ,
  :
  `planarSideBaseExpectation`, `optimalPlanarSideExpectation`,
  `planarSideBaseExpectation_half_eq_optimal`,
  `multisetRecoveryExpectation_eq_of_balanced_triangle_sides`,
  `worstCaseRecoveryExpectation_eq_of_balanced_triangle_sides`,
  `planarSideBaseExpectation_strictAntiOn`, `generalThreeSecantCount_ge_of_gt_half`,
  `optimalPlanarSideExpectation_le_of_balanced_triangle_sides`,
  `multisetRecoveryExpectation_eq_optimalPlanarSideExpectation_iff`,
  `exists_attains_optimalPlanarSideExpectation`, `exists_optimal_planar_side_witness_zmod_five`,
  `tendsto_optimalPlanarSideExpectation`, `tendsto_optimalPlanarSideExpectation_div_three`.
* Full fundamental triangle proposition (lines 1293–1341):
  `fullTriangleExpectationFormula`, `ncard_simplexEdges_pg_two`,
  `multisetRecoveryExpectation_simplexEdges_pg_two`,
  `worstCaseRecoveryExpectation_simplexEdges_pg_two`, `tendsto_fullTriangleExpectationFormula`,
  `tendsto_fullTriangleExpectationFormula_div_three`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Optimality Among Balanced Triangle-Side Configurations -/

section OptimalSimpleSideConfiguration

/-- Base recovery expectation function
$F(a) = \frac{3(17a^3 + 26a^2 + 13a + 2)}{(2a + 1)(3a + 1)(3a + 2)}$ for a balanced triangle-side
point set with $a$ interior points per side and zero general $3$-secant lines. -/
@[expose] noncomputable def planarSideBaseExpectation (a : ℝ) : ℝ :=
  3 * (17 * a ^ 3 + 26 * a ^ 2 + 13 * a + 2) / ((2 * a + 1) * (3 * a + 1) * (3 * a + 2))

/-- Explicit unfolding of `planarSideBaseExpectation`. -/
theorem planarSideBaseExpectation_def (a : ℝ) :
    planarSideBaseExpectation a =
      3 * (17 * a ^ 3 + 26 * a ^ 2 + 13 * a + 2) /
        ((2 * a + 1) * (3 * a + 1) * (3 * a + 2)) :=
  rfl

/-- Optimal recovery expectation formula
$\frac{3(17q^3 + q^2 - q - 1)}{2q(3q - 1)(3q + 1)}$ attained by balanced quasi-arcs of parameter
$(q - 1)/2$ for odd $q$. -/
@[expose] noncomputable def optimalPlanarSideExpectation (q : ℝ) : ℝ :=
  3 * (17 * q ^ 3 + q ^ 2 - q - 1) / (2 * q * (3 * q - 1) * (3 * q + 1))

/-- Explicit unfolding of `optimalPlanarSideExpectation`. -/
theorem optimalPlanarSideExpectation_def (q : ℝ) :
    optimalPlanarSideExpectation q =
      3 * (17 * q ^ 3 + q ^ 2 - q - 1) / (2 * q * (3 * q - 1) * (3 * q + 1)) :=
  rfl

/-- Evaluating $F((q - 1)/2)$ yields `optimalPlanarSideExpectation q` whenever $q \neq 0$ and
$3q \pm 1 \neq 0$. -/
theorem planarSideBaseExpectation_half_eq_optimal {q : ℝ}
    (hq0 : q ≠ 0) (hq1 : 3 * q - 1 ≠ 0) (hq2 : 3 * q + 1 ≠ 0) :
    planarSideBaseExpectation ((q - 1) / 2) = optimalPlanarSideExpectation q := by
  rw [planarSideBaseExpectation_def, optimalPlanarSideExpectation_def]
  have hd1 : 2 * ((q - 1) / 2) + 1 = q := by ring
  have hd2 : 3 * ((q - 1) / 2) + 1 = (3 * q - 1) / 2 := by ring
  have hd3 : 3 * ((q - 1) / 2) + 2 = (3 * q + 1) / 2 := by ring
  rw [hd1, hd2, hd3]
  field_simp [hq0, hq1, hq2]
  ring

private lemma cast_choose_three {k : ℕ} (hk : 2 ≤ k) :
    (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
  have hdesc : (k.descFactorial 3 : ℝ) = 6 * (k.choose 3 : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k 3
  have hexp : (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk]
    push_cast
    ring
  linarith

/-- Closed-form identity $3 + \phi_{3a+3}(a) = F(a)$ for every $a \in \mathbb{N}$. -/
theorem three_add_sidePhi_eq_planarSideBaseExpectation (a : ℕ) :
    3 + sidePhi (3 * a + 3) a = planarSideBaseExpectation a := by
  rw [sidePhi_eq_ratFunc (by omega), planarSideBaseExpectation_def]
  have hsub : 3 * (a : ℝ) + 1 - (a : ℝ) = 2 * (a : ℝ) + 1 := by ring
  rw [hsub]
  have hd1 : (3 * (a : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (3 * (a : ℝ) + 1) ≠ 0 := by positivity
  have hd4 : (2 * (a : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hd1, hd2, hd4]
  ring

private lemma balanced_triangle_sides_perm {F : Type*} [Field F]
    {S : Set (PG 2 F)} {a : ℕ} (σ : Equiv.Perm (Fin 3))
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a) :
    let S' := Projectivization.mapEquiv (permLinearEquiv F σ) '' S
    (∀ i, fundamentalPoint 2 F i ∈ S') ∧
      S' ⊆ simplexEdges (fundamentalPoint 2 F) ∧
      ∀ i j, i ≠ j → Set.ncard (S' ∩ edgeInterior (fundamentalPoint 2 F) i j) = a := by
  let f := Projectivization.mapEquiv (permLinearEquiv F σ)
  refine ⟨fun i ↦ ⟨fundamentalPoint 2 F (σ.symm i), hP _, ?_⟩, ?_, fun i j hij ↦ ?_⟩
  · simpa using mapEquiv_permLinearEquiv_fundamentalPoint (F := F) σ (σ.symm i)
  · conv_rhs => rw [← image_permLinearEquiv_simplexEdges (F := F) σ]
    exact Set.image_subset_iff.mpr fun x hx ↦ ⟨x, hS hx, rfl⟩
  · have him : f '' (S ∩ edgeInterior (fundamentalPoint 2 F) (σ.symm i) (σ.symm j)) =
        (f '' S) ∩ edgeInterior (fundamentalPoint 2 F) i j := by
      rw [Set.image_inter f.injective, image_permLinearEquiv_edgeInterior,
        σ.apply_symm_apply, σ.apply_symm_apply]
    rw [← him, Set.ncard_image_of_injective _ f.injective]
    exact hbal (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)

private lemma multisetRecoveryExpectation_zero_eq_of_balanced_triangle_sides
    {F : Type*} [Field F] [Fintype F] {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a) :
    multisetRecoveryExpectation (fundamentalPoint 2 F 0) (setMultiset S) =
      planarSideBaseExpectation a +
        (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) := by
  have ha12 := hbal 1 2 (by decide)
  have ha02 := hbal 0 2 (by decide)
  have ha01 := hbal 0 1 (by decide)
  have hS_card : Set.ncard S = 3 * a + 3 := by
    rw [ncard_triangle_sides_of_edgeInterior_counts hP hS ha12 ha02 ha01]
    omega
  have hcard : (setMultiset S).card = 3 * a + 3 := by
    rw [card_setMultiset, hS_card]
  have hn1 : 3 * a + 3 - 1 = 3 * a + 2 := by omega
  rw [multisetRecoveryExpectation_eq_one_add_sum_beta
    (mem_span_setMultiset_of_fundamentalPoint_mem hP _), hcard, hn1,
    sum_Icc_split_one_two_three (by omega : 2 ≤ 3 * a + 2)]
  have hb1 : betaCount (fundamentalPoint 2 F 0) (setMultiset S) 1 = 3 * a + 2 := by
    rw [betaCount_setMultiset_one (hP 0), hS_card]
    omega
  have ht1 : (betaCount (fundamentalPoint 2 F 0) (setMultiset S) 1 : ℝ) /
      ((3 * a + 2).choose 1 : ℝ) = 1 := by
    rw [hb1, Nat.choose_one_right, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hb2 := betaCount_two_fundamentalPoint_zero_of_subset_simplexEdges hP hS ha12 ha02 ha01
  have h2a : 2 + a + a + a = 3 * a + 2 := by omega
  rw [h2a] at hb2
  have hle_ch2 : (a + 1).choose 2 + (a + 1).choose 2 ≤ (3 * a + 2).choose 2 :=
    (choose_two_add_choose_two_le_add_choose_two (a + 1) (a + 1)).trans
      (Nat.choose_le_choose 2 (by omega))
  have ht2 : (betaCount (fundamentalPoint 2 F 0) (setMultiset S) 2 : ℝ) /
      ((3 * a + 2).choose 2 : ℝ) =
      1 - 2 * ((a + 1).choose 2 : ℝ) / ((3 * a + 2).choose 2 : ℝ) := by
    rw [hb2, Nat.sub_sub, Nat.cast_sub hle_ch2, Nat.cast_add, sub_div,
      div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ 3 * a + 2)).ne')]
    ring
  have hsum3 : (∑ s ∈ Finset.Icc 3 (3 * a + 2),
      (betaCount (fundamentalPoint 2 F 0) (setMultiset S) s : ℝ) / ((3 * a + 2).choose s : ℝ)) =
      binomialRatioSum (3 * a + 3) (a + 2) +
        (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) := by
    have hterm : ∀ s ∈ Finset.Icc 3 (3 * a + 2),
        (betaCount (fundamentalPoint 2 F 0) (setMultiset S) s : ℝ) / ((3 * a + 2).choose s : ℝ) =
          ((a + 2).choose s : ℝ) / ((3 * a + 2).choose s : ℝ) +
          (if s = 3 then (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ)
            else 0) := by
      intro s hs
      rw [betaCount_ge_three_fundamentalPoint_zero_of_subset_simplexEdges hP hS ha12
        (Finset.mem_Icc.mp hs).1, Nat.cast_add, add_div]
      split_ifs with hs3
      · subst hs3; rfl
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hbi : (∑ s ∈ Finset.Icc 3 (3 * a + 2),
        ((a + 2).choose s : ℝ) / ((3 * a + 2).choose s : ℝ)) =
        binomialRatioSum (3 * a + 3) (a + 2) := by
      rw [binomialRatioSum_def, hn1]
    have hsec : (∑ s ∈ Finset.Icc 3 (3 * a + 2),
        (if s = 3 then (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) else 0)) =
        (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) := by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
        (h (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim]
    rw [hbi, hsec]
  rw [ht1, ht2, hsum3]
  have hphi : 3 - 2 * ((a + 1).choose 2 : ℝ) / ((3 * a + 2).choose 2 : ℝ) +
      binomialRatioSum (3 * a + 3) (a + 2) = planarSideBaseExpectation a := by
    rw [← three_add_sidePhi_eq_planarSideBaseExpectation a, sidePhi_def, hn1]
    ring
  linarith

/-- For any point set $S$ supported on the sides of the fundamental triangle containing all three
fundamental points with exactly $a \ge 1$ interior points per side, the recovery expectation at
every fundamental point $P_i$ equals $F(a) + t / \binom{3a + 2}{3}$, where $t$ is the number of
general $3$-secant lines to $S$. -/
theorem multisetRecoveryExpectation_eq_of_balanced_triangle_sides
    {F : Type*} [Field F] [Fintype F] {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a)
    (i : Fin 3) :
    multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) =
      planarSideBaseExpectation a +
        (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i 0
  obtain ⟨hP', hS', hbal'⟩ := balanced_triangle_sides_perm σ hP hS hbal
  rw [multisetRecoveryExpectation_perm σ i S, Equiv.swap_apply_left,
    multisetRecoveryExpectation_zero_eq_of_balanced_triangle_sides ha hP' hS' hbal',
    generalThreeSecantCount_image_permLinearEquiv σ S]

/-- Worst-case recovery expectation $M(S) = F(a) + t / \binom{3a + 2}{3}$ for any balanced
triangle-side point set $S$ with $a \ge 1$. -/
theorem worstCaseRecoveryExpectation_eq_of_balanced_triangle_sides
    {F : Type*} [Field F] [Fintype F] {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a) :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S) =
      planarSideBaseExpectation a +
        (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) :=
  worstCaseRecoveryExpectation_eq_of_const
    (multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal)

/-- The recovery expectation $\mathbb{E}[\tau_{P_i}(S)]$ for a balanced triangle-side point set
with $a \ge 1$ is independent of the choice of fundamental point $P_i$. -/
theorem multisetRecoveryExpectation_fundamentalPoint_eq_of_balanced_triangle_sides
    {F : Type*} [Field F] [Fintype F] {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a)
    (i j : Fin 3) :
    multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) =
      multisetRecoveryExpectation (fundamentalPoint 2 F j) (setMultiset S) := by
  rw [multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal i,
    multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal j]

/-- Exact finite-difference identity for $F(a + 1) - F(a)$ on $[0, \infty)$. -/
theorem planarSideBaseExpectation_succ_sub {a : ℝ} (ha : 0 ≤ a) :
    planarSideBaseExpectation (a + 1) - planarSideBaseExpectation a =
      -(3 * (a + 1) * (9 * a ^ 3 + 35 * a ^ 2 + 32 * a + 4)) /
        ((2 * a + 1) * (2 * a + 3) * (3 * a + 1) * (3 * a + 2) * (3 * a + 4) * (3 * a + 5)) := by
  rw [planarSideBaseExpectation_def, planarSideBaseExpectation_def]
  have hd0 : ((2 * a + 1) * (3 * a + 1) * (3 * a + 2)) ≠ 0 := by positivity
  have hd1 : ((2 * (a + 1) + 1) * (3 * (a + 1) + 1) * (3 * (a + 1) + 2)) ≠ 0 := by positivity
  have hd2 : ((2 * a + 1) * (2 * a + 3) * (3 * a + 1) *
      (3 * a + 2) * (3 * a + 4) * (3 * a + 5)) ≠ 0 := by positivity
  rw [div_sub_div _ _ hd1 hd0, div_eq_div_iff (mul_ne_zero hd1 hd0) hd2]
  ring

/-- Unit-step decrease $F(a + 1) < F(a)$ for $a \ge 0$. -/
theorem planarSideBaseExpectation_succ_lt {a : ℝ} (ha : 0 ≤ a) :
    planarSideBaseExpectation (a + 1) < planarSideBaseExpectation a := by
  rw [← sub_neg, planarSideBaseExpectation_succ_sub ha]
  refine div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- Strict antitonicity of $F$ on $[0, \infty)$. -/
theorem planarSideBaseExpectation_strictAntiOn :
    StrictAntiOn planarSideBaseExpectation (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  let d : ℝ := y - x
  have hd : 0 < d := sub_pos.mpr hxy
  have hdx : ((2 * x + 1) * (3 * x + 1) * (3 * x + 2)) ≠ 0 := by positivity
  have hdy : ((2 * y + 1) * (3 * y + 1) * (3 * y + 2)) ≠ 0 := by positivity
  have hdiff : planarSideBaseExpectation x - planarSideBaseExpectation y =
      3 * d * ((9 * x ^ 4 + 26 * x ^ 3 + 19 * x ^ 2 + 4 * x) +
        d * (18 * x ^ 3 + 39 * x ^ 2 + 19 * x + 2) + d ^ 2 * (9 * x ^ 2 + 13 * x + 2)) /
      ((2 * x + 1) * (3 * x + 1) * (3 * x + 2) * (2 * y + 1) * (3 * y + 1) * (3 * y + 2)) := by
    rw [planarSideBaseExpectation_def, planarSideBaseExpectation_def,
      div_sub_div _ _ hdx hdy, div_eq_div_iff (mul_ne_zero hdx hdy) (by positivity)]
    dsimp only [d]
    ring
  have hsum_pos : 0 < (9 * x ^ 4 + 26 * x ^ 3 + 19 * x ^ 2 + 4 * x) +
      d * (18 * x ^ 3 + 39 * x ^ 2 + 19 * x + 2) + d ^ 2 * (9 * x ^ 2 + 13 * x + 2) := by
    have ht1 : 0 ≤ 9 * x ^ 4 + 26 * x ^ 3 + 19 * x ^ 2 + 4 * x := by positivity
    have ht2 : 0 < d * (18 * x ^ 3 + 39 * x ^ 2 + 19 * x + 2) := by positivity
    have ht3 : 0 < d ^ 2 * (9 * x ^ 2 + 13 * x + 2) := by positivity
    linarith
  have hpos : 0 < planarSideBaseExpectation x - planarSideBaseExpectation y := by
    rw [hdiff]
    exact div_pos (mul_pos (mul_pos (by norm_num) hd) hsum_pos) (by positivity)
  linarith

/-- Strict antitonicity of $a \mapsto F(a)$ on $\mathbb{N}$. -/
theorem planarSideBaseExpectation_nat_strictAnti :
    StrictAnti (fun a : ℕ ↦ planarSideBaseExpectation a) := fun _ _ hab ↦
  planarSideBaseExpectation_strictAntiOn (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_lt.mpr hab)

/-- Over a finite field $F$ of odd order $q$, any balanced triangle-side configuration with
$a > h$ ($h = (q - 1)/2$) has at least $2a(a - h)$ general $3$-secant lines. -/
theorem generalThreeSecantCount_ge_of_gt_half {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {S : Set (PG 2 F)} {a : ℕ}
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a)
    (hlt : (Fintype.card F - 1) / 2 < a) :
    2 * a * (a - (Fintype.card F - 1) / 2) ≤ generalThreeSecantCount S := by
  classical
  obtain ⟨⟨A, B, C⟩, rfl, _⟩ := exists_unique_planarQuasiArcSet_of_subset_simplexEdges hP hS
  have hA : Set.ncard A = a := by
    have h01 := hbal 0 1 (by decide)
    rw [planarQuasiArcSet_inter_edgeInterior_01,
      Set.ncard_image_of_injective _ injective_planarSidePoint12] at h01
    exact h01
  have hB : Set.ncard B = a := by
    have h12 := hbal 1 2 (by decide)
    rw [planarQuasiArcSet_inter_edgeInterior_12,
      Set.ncard_image_of_injective _ injective_planarSidePoint23] at h12
    exact h12
  have hC : Set.ncard C = a := by
    have h02 := hbal 0 2 (by decide)
    rw [planarQuasiArcSet_inter_edgeInterior_02,
      Set.ncard_image_of_injective _ injective_planarSidePoint13] at h02
    exact h02
  rw [generalThreeSecantCount_planarQuasiArcSet]
  let A' : Finset Fˣ := (Set.toFinite A).toFinset
  let B' : Finset Fˣ := (Set.toFinite B).toFinset
  let C' : Finset Fˣ := (Set.toFinite C).toFinset
  have hA' : A'.card = a := by simpa [A', ← Set.ncard_coe_finset] using hA
  have hB' : B'.card = a := by simpa [B', ← Set.ncard_coe_finset] using hB
  have hC' : C'.card = a := by simpa [C', ← Set.ncard_coe_finset] using hC
  let T : Finset (Fˣ × Fˣ) := (A' ×ˢ B').filter (fun p ↦ p.1 * p.2 ∈ C')
  have hT_coe : (T : Set (Fˣ × Fˣ)) = {p : Fˣ × Fˣ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 ∈ C} := by
    ext p
    simp [T, A', B', C', and_assoc]
  rw [← hT_coe, Set.ncard_coe_finset]
  let h := (Fintype.card F - 1) / 2
  have htwo_h : 2 * h = Fintype.card F - 1 := by
    obtain ⟨k, hk⟩ := hodd
    dsimp only [h]
    omega
  let fiber : Fˣ → Finset (Fˣ × Fˣ) := fun x ↦
    (B'.filter (fun y ↦ x * y ∈ C')).map ⟨fun y ↦ (x, y), fun _ _ hy ↦ (Prod.ext_iff.mp hy).2⟩
  have hT_bi : T = A'.biUnion fiber := by
    ext ⟨x, y⟩
    simp only [T, fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨x, hx, y, ⟨hy, hxy⟩, rfl⟩
    · rintro ⟨x', hx', y', ⟨hy', hxy'⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
      exact ⟨⟨hx', hy'⟩, hxy'⟩
  have hdisj : (A' : Set Fˣ).PairwiseDisjoint fiber := by
    intro x₁ _ x₂ _ hne
    change Disjoint (fiber x₁) (fiber x₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [fiber, Finset.mem_map, Finset.mem_filter] at hp₁ hp₂
    obtain ⟨y₁, _, rfl⟩ := hp₁
    obtain ⟨y₂, _, h2⟩ := hp₂
    exact hne (Prod.ext_iff.mp h2).1.symm
  rw [hT_bi, Finset.card_biUnion hdisj]
  have hfiber_lb : ∀ x ∈ A', 2 * (a - h) ≤ (fiber x).card := by
    intro x _
    dsimp only [fiber]
    rw [Finset.card_map]
    let Bx : Finset Fˣ := B'.image (fun y ↦ x * y)
    have hBx_card : Bx.card = a := by
      rw [Finset.card_image_of_injective _ (mul_right_injective x), hB']
    have hfilt_eq : (B'.filter (fun y ↦ x * y ∈ C')).card = (Bx ∩ C').card := by
      refine Finset.card_bij (fun y _ ↦ x * y)
        (fun y hy ↦ Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1,
           (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ heq ↦ mul_right_injective x heq) (fun z hz ↦ ?_)
      obtain ⟨hzBx, hzC⟩ := Finset.mem_inter.mp hz
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hzBx
      exact ⟨y, Finset.mem_filter.mpr ⟨hyB, hzC⟩, rfl⟩
    have hunion_le : (Bx ∪ C').card ≤ Fintype.card F - 1 := by
      simpa [Fintype.card_units] using Finset.card_le_univ (Bx ∪ C')
    have hinc := Finset.card_union_add_card_inter Bx C'
    rw [hBx_card, hC'] at hinc
    rw [hfilt_eq]
    omega
  calc 2 * a * (a - h)
      = ∑ _x ∈ A', 2 * (a - h) := by
          rw [Finset.sum_const, hA', smul_eq_mul]; ring
    _ ≤ ∑ x ∈ A', (fiber x).card := Finset.sum_le_sum hfiber_lb

private lemma large_a_difference_id (a h : ℝ)
    (ha1 : 2 * a + 1 ≠ 0) (ha2 : 3 * a + 1 ≠ 0) (ha3 : 3 * a + 2 ≠ 0)
    (hh1 : 2 * h + 1 ≠ 0) (hh2 : 3 * h + 1 ≠ 0) (hh3 : 3 * h + 2 ≠ 0) :
    planarSideBaseExpectation a + 4 * (a - h) / ((3 * a + 1) * (3 * a + 2)) -
        planarSideBaseExpectation h =
      (a - h) * (a * (144 * h ^ 3 + 177 * h ^ 2 + 59 * h + 10 - a * (27 * h ^ 2 + 39 * h + 6)) +
          (72 * h ^ 3 + 102 * h ^ 2 + 46 * h + 8)) /
        ((2 * a + 1) * (3 * a + 1) * (3 * a + 2) * (2 * h + 1) * (3 * h + 1) * (3 * h + 2)) := by
  rw [planarSideBaseExpectation_def, planarSideBaseExpectation_def]
  have hda : ((2 * a + 1) * (3 * a + 1) * (3 * a + 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha1 ha2) ha3
  have hda2 : ((3 * a + 1) * (3 * a + 2)) ≠ 0 := mul_ne_zero ha2 ha3
  have hdh : ((2 * h + 1) * (3 * h + 1) * (3 * h + 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hh1 hh2) hh3
  have hadd : (3 * (17 * a ^ 3 + 26 * a ^ 2 + 13 * a + 2)) /
      ((2 * a + 1) * (3 * a + 1) * (3 * a + 2)) +
      4 * (a - h) / ((3 * a + 1) * (3 * a + 2)) =
      (3 * (17 * a ^ 3 + 26 * a ^ 2 + 13 * a + 2) + 4 * (a - h) * (2 * a + 1)) /
      ((2 * a + 1) * (3 * a + 1) * (3 * a + 2)) := by
    rw [div_add_div _ _ hda hda2, div_eq_div_iff (mul_ne_zero hda hda2) hda]
    ring
  have hd_l : (((2 * a + 1) * (3 * a + 1) * (3 * a + 2)) *
      ((2 * h + 1) * (3 * h + 1) * (3 * h + 2))) ≠ 0 :=
    mul_ne_zero hda hdh
  have hd_r : ((2 * a + 1) * (3 * a + 1) * (3 * a + 2) *
      (2 * h + 1) * (3 * h + 1) * (3 * h + 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hda hh1) hh2) hh3
  rw [hadd, div_sub_div _ _ hda hdh, div_eq_div_iff hd_l hd_r]
  ring

private lemma large_a_difference_pos {a h : ℝ} (hh : 0 ≤ h) (hha : h < a) (ha2h : a ≤ 2 * h) :
    planarSideBaseExpectation h <
      planarSideBaseExpectation a + 4 * (a - h) / ((3 * a + 1) * (3 * a + 2)) := by
  have ha0 : 0 < a := lt_of_le_of_lt hh hha
  have ha1 : (2 * a + 1) ≠ 0 := by positivity
  have ha2 : (3 * a + 1) ≠ 0 := by positivity
  have ha3 : (3 * a + 2) ≠ 0 := by positivity
  have hh1 : (2 * h + 1) ≠ 0 := by positivity
  have hh2 : (3 * h + 1) ≠ 0 := by positivity
  have hh3 : (3 * h + 2) ≠ 0 := by positivity
  rw [← sub_pos, large_a_difference_id a h ha1 ha2 ha3 hh1 hh2 hh3]
  have hlin : a * (27 * h ^ 2 + 39 * h + 6) ≤ 2 * h * (27 * h ^ 2 + 39 * h + 6) :=
    mul_le_mul_of_nonneg_right ha2h (by positivity)
  have hinner : 0 < 144 * h ^ 3 + 177 * h ^ 2 + 59 * h + 10 - a * (27 * h ^ 2 + 39 * h + 6) := by
    have hcoeff : 90 * h ^ 3 + 99 * h ^ 2 + 47 * h + 10 =
        144 * h ^ 3 + 177 * h ^ 2 + 59 * h + 10 - 2 * h * (27 * h ^ 2 + 39 * h + 6) := by ring
    have hpos90 : 0 < 90 * h ^ 3 + 99 * h ^ 2 + 47 * h + 10 := by positivity
    linarith
  have hnum : 0 < (a - h) *
      (a * (144 * h ^ 3 + 177 * h ^ 2 + 59 * h + 10 - a * (27 * h ^ 2 + 39 * h + 6)) +
        (72 * h ^ 3 + 102 * h ^ 2 + 46 * h + 8)) :=
    mul_pos (sub_pos.mpr hha) (add_pos (mul_pos ha0 hinner) (by positivity))
  exact div_pos hnum (by positivity)

private lemma optimalPlanarSideExpectation_eq_half {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    optimalPlanarSideExpectation (Fintype.card F) =
      planarSideBaseExpectation ((Fintype.card F - 1) / 2 : ℕ) := by
  have hq3 : 3 ≤ Fintype.card F := three_le_card_of_odd hodd
  have hh_cast : (((Fintype.card F - 1) / 2 : ℕ) : ℝ) = ((Fintype.card F : ℝ) - 1) / 2 := by
    obtain ⟨k, hk⟩ := hodd
    have hk_eq : (Fintype.card F - 1) / 2 = k := by omega
    rw [hk_eq, hk]
    push_cast
    ring
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqr : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq3
  rw [hh_cast, planarSideBaseExpectation_half_eq_optimal hq0 (by linarith) (by linarith)]

private lemma gt_half_expectation_strict_gt {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a)
    (ha_le : a ≤ Fintype.card F - 1)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a)
    (hlt : (Fintype.card F - 1) / 2 < a) (i : Fin 3) :
    optimalPlanarSideExpectation (Fintype.card F) <
      multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) := by
  let h : ℕ := (Fintype.card F - 1) / 2
  have hq3 : 3 ≤ Fintype.card F := three_le_card_of_odd hodd
  have hh_cast : (h : ℝ) = ((Fintype.card F : ℝ) - 1) / 2 := by
    obtain ⟨k, hk⟩ := hodd
    have hk_eq : h = k := by dsimp only [h]; omega
    rw [hk_eq, hk]
    push_cast
    ring
  have hopt_eq : optimalPlanarSideExpectation (Fintype.card F) = planarSideBaseExpectation h :=
    optimalPlanarSideExpectation_eq_half hodd
  have ht := generalThreeSecantCount_ge_of_gt_half hodd hP hS hbal hlt
  have ht_real : 2 * (a : ℝ) * ((a : ℝ) - (h : ℝ)) ≤ (generalThreeSecantCount S : ℝ) := by
    rw [← Nat.cast_sub hlt.le]
    exact_mod_cast ht
  have hchoose_pos : (0 : ℝ) < ((3 * a + 2).choose 3 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hterm_eq : 2 * (a : ℝ) * ((a : ℝ) - (h : ℝ)) / ((3 * a + 2).choose 3 : ℝ) =
      4 * ((a : ℝ) - (h : ℝ)) / ((3 * (a : ℝ) + 1) * (3 * (a : ℝ) + 2)) := by
    rw [cast_choose_three (by omega : 2 ≤ 3 * a + 2)]
    push_cast
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : 3 * (a : ℝ) + 2 - 1 = 3 * (a : ℝ) + 1 := by ring
    have h2 : 3 * (a : ℝ) + 2 - 2 = 3 * (a : ℝ) := by ring
    rw [h1, h2]
    have hd_l : (3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1) * (3 * (a : ℝ)) / 6 ≠ 0 := by positivity
    have hd_r : (3 * (a : ℝ) + 1) * (3 * (a : ℝ) + 2) ≠ 0 := by positivity
    rw [div_eq_div_iff hd_l hd_r]
    ring
  have ha2h : (a : ℝ) ≤ 2 * (h : ℝ) := by
    rw [hh_cast]
    have hsub_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    have h1 : (a : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
      rw [← hsub_cast]
      exact_mod_cast ha_le
    linarith
  have hstrict := large_a_difference_pos (Nat.cast_nonneg h) (Nat.cast_lt.mpr hlt) ha2h
  rw [← hopt_eq] at hstrict
  rw [multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal i]
  have hdiv_le : 2 * (a : ℝ) * ((a : ℝ) - (h : ℝ)) / ((3 * a + 2).choose 3 : ℝ) ≤
      (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) :=
    div_le_div_of_nonneg_right ht_real hchoose_pos.le
  rw [hterm_eq] at hdiv_le
  linarith

/-- **Global odd-$q$ optimality among balanced triangle-side sets**: over a finite field $F$ of
odd order $q$, any balanced triangle-side configuration $S$ with $1 \le a \le q - 1$ satisfies
$\mathrm{optimalPlanarSideExpectation}(q) \le \mathbb{E}[\tau_{P_i}(S)]$ for every $i$. -/
theorem optimalPlanarSideExpectation_le_of_balanced_triangle_sides
    {F : Type*} [Field F] [Fintype F] (hodd : Odd (Fintype.card F))
    {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a) (ha_le : a ≤ Fintype.card F - 1)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a)
    (i : Fin 3) :
    optimalPlanarSideExpectation (Fintype.card F) ≤
      multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) := by
  let h : ℕ := (Fintype.card F - 1) / 2
  rcases le_or_gt a h with hah | hha
  · have hopt_eq : optimalPlanarSideExpectation (Fintype.card F) = planarSideBaseExpectation h :=
      optimalPlanarSideExpectation_eq_half hodd
    have hFa : planarSideBaseExpectation h ≤ planarSideBaseExpectation a :=
      planarSideBaseExpectation_nat_strictAnti.antitone hah
    have hnn : 0 ≤ (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) := by positivity
    rw [hopt_eq, multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal i]
    linarith
  · exact (gt_half_expectation_strict_gt hodd ha ha_le hP hS hbal hha i).le

/-- **Global odd-$q$ optimality for worst-case expectation $M(S)$** among balanced triangle-side
configurations with $1 \le a \le q - 1$. -/
theorem optimalPlanarSideExpectation_le_worstCase_of_balanced_triangle_sides
    {F : Type*} [Field F] [Fintype F] (hodd : Odd (Fintype.card F))
    {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a) (ha_le : a ≤ Fintype.card F - 1)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a) :
    optimalPlanarSideExpectation (Fintype.card F) ≤
      worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S) :=
  (optimalPlanarSideExpectation_le_of_balanced_triangle_sides hodd ha ha_le hP hS hbal 0).trans
    (multisetRecoveryExpectation_le_worstCase (fundamentalPoint 2 F) (setMultiset S) 0)

/-- **Equality characterization for odd-$q$ optimality**: among balanced triangle-side
configurations with $1 \le a \le q - 1$, $\mathbb{E}[\tau_{P_i}(S)]$ achieves the optimal value if
and only if $a = (q - 1)/2$ and $S$ is a balanced quasi-arc. -/
theorem multisetRecoveryExpectation_eq_optimalPlanarSideExpectation_iff
    {F : Type*} [Field F] [Fintype F] (hodd : Odd (Fintype.card F))
    {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a) (ha_le : a ≤ Fintype.card F - 1)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a)
    (i : Fin 3) :
    multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) =
        optimalPlanarSideExpectation (Fintype.card F) ↔
      a = (Fintype.card F - 1) / 2 ∧ IsBalancedQuasiArc (fundamentalPoint 2 F) a S := by
  let h : ℕ := (Fintype.card F - 1) / 2
  have hopt_eq : optimalPlanarSideExpectation (Fintype.card F) = planarSideBaseExpectation h :=
    optimalPlanarSideExpectation_eq_half hodd
  constructor
  · intro heq
    have hah : a ≤ h := by
      by_contra hgt
      have hlt := gt_half_expectation_strict_gt hodd ha ha_le hP hS hbal (not_le.mp hgt) i
      linarith
    rw [multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal i, hopt_eq] at heq
    have hFa : planarSideBaseExpectation h ≤ planarSideBaseExpectation a :=
      planarSideBaseExpectation_nat_strictAnti.antitone hah
    have hchoose_pos : (0 : ℝ) < ((3 * a + 2).choose 3 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hdiv_nn : 0 ≤ (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) := by
      positivity
    have hF_eq : planarSideBaseExpectation a = planarSideBaseExpectation h := by linarith
    have ha_eq : a = h := planarSideBaseExpectation_nat_strictAnti.injective hF_eq
    have hdiv_zero : (generalThreeSecantCount S : ℝ) / ((3 * a + 2).choose 3 : ℝ) = 0 := by
      linarith
    have ht_zero : generalThreeSecantCount S = 0 := by
      rw [div_eq_zero_iff] at hdiv_zero
      exact_mod_cast hdiv_zero.resolve_right hchoose_pos.ne'
    have hwa : IsWeakArc (fundamentalPoint 2 F) S :=
      (isWeakArc_iff_generalThreeSecantCount_eq_zero hS).mpr ht_zero
    exact ⟨ha_eq, isBalancedQuasiArc_iff.mpr
      ⟨hwa, hP, hS, fun i j hij ↦ ⟨Set.toFinite _, hbal i j hij⟩⟩⟩
  · rintro ⟨ha_eq, hq⟩
    have hwa : IsWeakArc (fundamentalPoint 2 F) S := (isBalancedQuasiArc_iff.mp hq).1
    have ht_zero : generalThreeSecantCount S = 0 :=
      (isWeakArc_iff_generalThreeSecantCount_eq_zero hS).mp hwa
    rw [multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal i,
      ht_zero, Nat.cast_zero, zero_div, add_zero, hopt_eq, ha_eq]

/-- Equality characterization for worst-case recovery expectation $M(S)$ among balanced
triangle-side configurations with $1 \le a \le q - 1$. -/
theorem worstCaseRecoveryExpectation_eq_optimalPlanarSideExpectation_iff
    {F : Type*} [Field F] [Fintype F] (hodd : Odd (Fintype.card F))
    {S : Set (PG 2 F)} {a : ℕ} (ha : 1 ≤ a) (ha_le : a ≤ Fintype.card F - 1)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (hbal : ∀ i j, i ≠ j → Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) i j) = a) :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S) =
        optimalPlanarSideExpectation (Fintype.card F) ↔
      a = (Fintype.card F - 1) / 2 ∧ IsBalancedQuasiArc (fundamentalPoint 2 F) a S := by
  rw [worstCaseRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal,
    ← multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha hP hS hbal 0]
  exact multisetRecoveryExpectation_eq_optimalPlanarSideExpectation_iff
    hodd ha ha_le hP hS hbal 0

/-- **Attainment of the optimal odd-$q$ expectation**: over every finite field $F$ of odd order
$q$, there exists a balanced quasi-arc $S$ of parameter $(q - 1)/2$ attaining
`optimalPlanarSideExpectation q` at every fundamental point $P_i$. -/
theorem exists_attains_optimalPlanarSideExpectation (F : Type*) [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    ∃ S : Set (PG 2 F),
      IsBalancedQuasiArc (fundamentalPoint 2 F) ((Fintype.card F - 1) / 2) S ∧
      1 ≤ (Fintype.card F - 1) / 2 ∧
      (∀ i : Fin 3,
        multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) =
          optimalPlanarSideExpectation (Fintype.card F)) ∧
      worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S) =
        optimalPlanarSideExpectation (Fintype.card F) := by
  let S := planarQuasiArcSet (unitSquares F) (unitSquares F) (unitNonsquares F)
  have hS : IsBalancedQuasiArc (fundamentalPoint 2 F) ((Fintype.card F - 1) / 2) S :=
    isBalancedQuasiArc_unitSquares_unitNonsquares hodd
  have hq3 : 3 ≤ Fintype.card F := three_le_card_of_odd hodd
  have ha1 : 1 ≤ (Fintype.card F - 1) / 2 := by omega
  have ha_le : (Fintype.card F - 1) / 2 ≤ Fintype.card F - 1 := by omega
  rcases isBalancedQuasiArc_iff.mp hS with ⟨_, hP, hsub, hbal⟩
  have heq : ∀ i : Fin 3,
      multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) =
        optimalPlanarSideExpectation (Fintype.card F) := fun i ↦
    (multisetRecoveryExpectation_eq_optimalPlanarSideExpectation_iff
      hodd ha1 ha_le hP hsub (fun i j hij ↦ (hbal i j hij).2) i).mpr ⟨rfl, hS⟩
  exact ⟨S, hS, ha1, heq, worstCaseRecoveryExpectation_eq_of_const heq⟩

/-- Local primality witness `Fact (Nat.Prime 5)` providing `Field (ZMod 5)` for the concrete
non-vacuity witness over $\mathbb{F}_5$. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-vacuity witness over $\mathbb{F}_5$: an optimal balanced quasi-arc of parameter
$(5 - 1)/2 = 2$ attaining `optimalPlanarSideExpectation 5`, together with a balanced triangle-side
point set of parameter $a = 3$ whose recovery expectation is strictly larger. -/
theorem exists_optimal_planar_side_witness_zmod_five :
    ∃ S_opt S_sub : Set (PG 2 (ZMod 5)),
      IsBalancedQuasiArc (fundamentalPoint 2 (ZMod 5)) 2 S_opt ∧
      (∀ i : Fin 3,
        multisetRecoveryExpectation (fundamentalPoint 2 (ZMod 5) i) (setMultiset S_opt) =
          optimalPlanarSideExpectation 5) ∧
      (∀ i : Fin 3, fundamentalPoint 2 (ZMod 5) i ∈ S_sub) ∧
      S_sub ⊆ simplexEdges (fundamentalPoint 2 (ZMod 5)) ∧
      (∀ i j, i ≠ j →
        Set.ncard (S_sub ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) i j) = 3) ∧
      optimalPlanarSideExpectation 5 <
        multisetRecoveryExpectation (fundamentalPoint 2 (ZMod 5) 0) (setMultiset S_sub) := by
  have hodd : Odd (Fintype.card (ZMod 5)) := by rw [ZMod.card]; decide
  obtain ⟨S_opt, hS_opt, _, heq, _⟩ := exists_attains_optimalPlanarSideExpectation (ZMod 5) hodd
  rw [ZMod.card] at hS_opt heq
  let u₁ : (ZMod 5)ˣ := Units.mk0 1 (by decide)
  let u₂ : (ZMod 5)ˣ := Units.mk0 2 (by decide)
  let u₃ : (ZMod 5)ˣ := Units.mk0 3 (by decide)
  let U : Set (ZMod 5)ˣ := {u₁, u₂, u₃}
  have hU_card : Set.ncard U = 3 := by
    dsimp only [U]
    rw [Set.ncard_insert_of_notMem (by
      rintro (h | h) <;> exact absurd (congr_arg Units.val h) (by decide)),
      Set.ncard_insert_of_notMem (fun h ↦
        absurd (congr_arg Units.val (Set.mem_singleton_iff.mp h)) (by decide)),
      Set.ncard_singleton]
  let S_sub := planarQuasiArcSet U U U
  have hbal_sub : ∀ i j, i ≠ j →
      Set.ncard (S_sub ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) i j) = 3 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change (planarQuasiArcSet U U U ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 0 1).ncard = 3
      rw [planarQuasiArcSet_inter_edgeInterior_01,
        Set.ncard_image_of_injective _ injective_planarSidePoint12, hU_card]
    · change (planarQuasiArcSet U U U ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 0 2).ncard = 3
      rw [planarQuasiArcSet_inter_edgeInterior_02,
        Set.ncard_image_of_injective _ injective_planarSidePoint13, hU_card]
    · change (planarQuasiArcSet U U U ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 1 0).ncard = 3
      rw [edgeInterior_comm, planarQuasiArcSet_inter_edgeInterior_01,
        Set.ncard_image_of_injective _ injective_planarSidePoint12, hU_card]
    · exact absurd rfl hij
    · change (planarQuasiArcSet U U U ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 1 2).ncard = 3
      rw [planarQuasiArcSet_inter_edgeInterior_12,
        Set.ncard_image_of_injective _ injective_planarSidePoint23, hU_card]
    · change (planarQuasiArcSet U U U ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 2 0).ncard = 3
      rw [edgeInterior_comm, planarQuasiArcSet_inter_edgeInterior_02,
        Set.ncard_image_of_injective _ injective_planarSidePoint13, hU_card]
    · change (planarQuasiArcSet U U U ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 2 1).ncard = 3
      rw [edgeInterior_comm, planarQuasiArcSet_inter_edgeInterior_12,
        Set.ncard_image_of_injective _ injective_planarSidePoint23, hU_card]
    · exact absurd rfl hij
  have hgt := gt_half_expectation_strict_gt hodd (by decide : 1 ≤ 3)
    (by rw [ZMod.card]; decide) (fundamentalPoint_mem_planarQuasiArcSet U U U)
    (planarQuasiArcSet_subset_simplexEdges U U U) hbal_sub
    (by rw [ZMod.card]; decide) 0
  rw [ZMod.card] at hgt
  exact ⟨S_opt, S_sub, hS_opt, heq, fundamentalPoint_mem_planarQuasiArcSet U U U,
    planarQuasiArcSet_subset_simplexEdges U U U, hbal_sub, hgt⟩

/-- Asymptotic limit $\lim_{q \to \infty} \mathrm{optimalPlanarSideExpectation}(q) = 17 / 6$. -/
theorem tendsto_optimalPlanarSideExpectation :
    Filter.Tendsto optimalPlanarSideExpectation Filter.atTop (nhds (17 / 6 : ℝ)) := by
  have hinv : Filter.Tendsto (fun q : ℝ ↦ q⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hnum : Filter.Tendsto (fun q : ℝ ↦ 3 * (17 + q⁻¹ - q⁻¹ ^ 2 - q⁻¹ ^ 3))
      Filter.atTop (nhds ((3 * (17 + 0 - 0 ^ 2 - 0 ^ 3) : ℝ))) :=
    (tendsto_const_nhds (x := (3 : ℝ))).mul
      ((((tendsto_const_nhds (x := (17 : ℝ))).add hinv).sub (hinv.pow 2)).sub (hinv.pow 3))
  have hden : Filter.Tendsto (fun q : ℝ ↦ 2 * (3 - q⁻¹) * (3 + q⁻¹))
      Filter.atTop (nhds ((2 * (3 - 0) * (3 + 0) : ℝ))) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (3 : ℝ))).sub hinv)).mul
      ((tendsto_const_nhds (x := (3 : ℝ))).add hinv)
  have hratio : Filter.Tendsto
      (fun q : ℝ ↦ 3 * (17 + q⁻¹ - q⁻¹ ^ 2 - q⁻¹ ^ 3) / (2 * (3 - q⁻¹) * (3 + q⁻¹)))
      Filter.atTop (nhds (17 / 6 : ℝ)) := by
    convert hnum.div hden (by norm_num) using 2
    norm_num
  refine hratio.congr' (Filter.eventually_atTop.2 ⟨1, fun q hq ↦ ?_⟩)
  have hq0 : q ≠ 0 := by linarith
  rw [optimalPlanarSideExpectation_def]
  field_simp [hq0]

/-- Normalized asymptotic limit
$\lim_{q \to \infty} \mathrm{optimalPlanarSideExpectation}(q) / 3 = 17 / 18$. -/
theorem tendsto_optimalPlanarSideExpectation_div_three :
    Filter.Tendsto (fun q : ℝ ↦ optimalPlanarSideExpectation q / 3)
      Filter.atTop (nhds (17 / 18 : ℝ)) := by
  simpa [show (17 / 6 : ℝ) / 3 = 17 / 18 by norm_num] using
    tendsto_optimalPlanarSideExpectation.div_const (3 : ℝ)

end OptimalSimpleSideConfiguration

/-! ### 2. Full Fundamental Triangle in $\mathrm{PG}(2, q)$ -/

section FullFundamentalTriangle

/-- Closed-form recovery expectation formula
$\frac{17q^2 - 18q + 4}{(3q - 2)(2q - 1)}$ for the full fundamental triangle in
$\mathrm{PG}(2, q)$. -/
@[expose] noncomputable def fullTriangleExpectationFormula (q : ℝ) : ℝ :=
  (17 * q ^ 2 - 18 * q + 4) / ((3 * q - 2) * (2 * q - 1))

/-- Explicit unfolding of `fullTriangleExpectationFormula`. -/
theorem fullTriangleExpectationFormula_def (q : ℝ) :
    fullTriangleExpectationFormula q =
      (17 * q ^ 2 - 18 * q + 4) / ((3 * q - 2) * (2 * q - 1)) :=
  rfl

/-- The full fundamental triangle `simplexEdges (fundamentalPoint 2 F)` equals
`planarQuasiArcSet Set.univ Set.univ Set.univ`. -/
theorem simplexEdges_eq_planarQuasiArcSet_univ (F : Type*) [Field F] :
    simplexEdges (fundamentalPoint 2 F) =
      planarQuasiArcSet (Set.univ : Set Fˣ) (Set.univ : Set Fˣ) (Set.univ : Set Fˣ) := by
  apply Set.Subset.antisymm
  · intro Q hQ
    rcases mem_simplexEdges_pg_two_iff.mp hQ with ⟨i, rfl⟩ | h01 | h12 | h02
    · exact fundamentalPoint_mem_planarQuasiArcSet _ _ _ i
    · rw [← range_planarSidePoint12] at h01
      obtain ⟨a, rfl⟩ := h01
      exact planarSideSet_subset_planarQuasiArcSet _ _ _ (mem_planarSideSet_12_iff.mpr trivial)
    · rw [← range_planarSidePoint23] at h12
      obtain ⟨b, rfl⟩ := h12
      exact planarSideSet_subset_planarQuasiArcSet _ _ _ (mem_planarSideSet_23_iff.mpr trivial)
    · rw [← range_planarSidePoint13] at h02
      obtain ⟨c, rfl⟩ := h02
      exact planarSideSet_subset_planarQuasiArcSet _ _ _ (mem_planarSideSet_13_iff.mpr trivial)
  · exact planarQuasiArcSet_subset_simplexEdges _ _ _

/-- The full fundamental triangle in $\mathrm{PG}(2, F)$ over a finite field of order $q$ has
exact cardinality $3q$. -/
theorem ncard_simplexEdges_pg_two (F : Type*) [Field F] [Fintype F] :
    Set.ncard (simplexEdges (fundamentalPoint 2 F)) = 3 * Fintype.card F := by
  have hP : ∀ i, fundamentalPoint 2 F i ∈ simplexEdges (fundamentalPoint 2 F) := fun i ↦ by
    rw [simplexEdges_eq_planarQuasiArcSet_univ]
    exact fundamentalPoint_mem_planarQuasiArcSet _ _ _ i
  have hbal : ∀ i j, i ≠ j →
      Set.ncard (simplexEdges (fundamentalPoint 2 F) ∩ edgeInterior (fundamentalPoint 2 F) i j) =
        Fintype.card F - 1 := by
    intro i j hij
    have hinter : simplexEdges (fundamentalPoint 2 F) ∩ edgeInterior (fundamentalPoint 2 F) i j =
        edgeInterior (fundamentalPoint 2 F) i j :=
      Set.inter_eq_right.mpr fun Q hQ ↦
        mem_simplexEdges_iff.mpr ⟨i, j, hij, (mem_edgeInterior_iff.mp hQ).1⟩
    rw [hinter]
    exact ncard_edgeInterior (independent_fundamentalPoint 2 F) hij
  rw [ncard_triangle_sides_of_edgeInterior_counts hP Set.Subset.rfl
    (hbal 1 2 (by decide)) (hbal 0 2 (by decide)) (hbal 0 1 (by decide))]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  omega

/-- The full fundamental triangle in $\mathrm{PG}(2, F)$ has exactly $(q - 1)^2$ general
$3$-secant lines. -/
theorem generalThreeSecantCount_simplexEdges_pg_two (F : Type*) [Field F] [Fintype F] :
    generalThreeSecantCount (simplexEdges (fundamentalPoint 2 F)) = (Fintype.card F - 1) ^ 2 := by
  classical
  rw [simplexEdges_eq_planarQuasiArcSet_univ, generalThreeSecantCount_planarQuasiArcSet]
  have huniv : {p : Fˣ × Fˣ | p.1 ∈ (Set.univ : Set Fˣ) ∧ p.2 ∈ (Set.univ : Set Fˣ) ∧
      p.1 * p.2 ∈ (Set.univ : Set Fˣ)} = Set.univ := by
    ext; simp
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_units, sq]

/-- **Full fundamental triangle expectation**: for every finite field $F$ of order $q$ and every
fundamental point $P_i$, the recovery expectation of the full fundamental triangle equals
$\frac{17q^2 - 18q + 4}{(3q - 2)(2q - 1)}$. -/
theorem multisetRecoveryExpectation_simplexEdges_pg_two (F : Type*) [Field F] [Fintype F]
    (i : Fin 3) :
    multisetRecoveryExpectation (fundamentalPoint 2 F i)
        (setMultiset (simplexEdges (fundamentalPoint 2 F))) =
      fullTriangleExpectationFormula (Fintype.card F) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have ha1 : 1 ≤ Fintype.card F - 1 := by omega
  have hP : ∀ j, fundamentalPoint 2 F j ∈ simplexEdges (fundamentalPoint 2 F) := fun j ↦ by
    rw [simplexEdges_eq_planarQuasiArcSet_univ]
    exact fundamentalPoint_mem_planarQuasiArcSet _ _ _ j
  have hbal : ∀ u v, u ≠ v →
      Set.ncard (simplexEdges (fundamentalPoint 2 F) ∩ edgeInterior (fundamentalPoint 2 F) u v) =
        Fintype.card F - 1 := fun u v huv ↦ by
    have hinter : simplexEdges (fundamentalPoint 2 F) ∩ edgeInterior (fundamentalPoint 2 F) u v =
        edgeInterior (fundamentalPoint 2 F) u v :=
      Set.inter_eq_right.mpr fun Q hQ ↦
        mem_simplexEdges_iff.mpr ⟨u, v, huv, (mem_edgeInterior_iff.mp hQ).1⟩
    rw [hinter]
    exact ncard_edgeInterior (independent_fundamentalPoint 2 F) huv
  rw [multisetRecoveryExpectation_eq_of_balanced_triangle_sides ha1 hP Set.Subset.rfl hbal i,
    generalThreeSecantCount_simplexEdges_pg_two, planarSideBaseExpectation_def,
    fullTriangleExpectationFormula_def,
    cast_choose_three (by omega : 2 ≤ 3 * (Fintype.card F - 1) + 2)]
  have hsub : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
  push_cast
  rw [hsub]
  have hqr : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  let q : ℝ := (Fintype.card F : ℝ)
  change 3 * (17 * (q - 1) ^ 3 + 26 * (q - 1) ^ 2 + 13 * (q - 1) + 2) /
      ((2 * (q - 1) + 1) * (3 * (q - 1) + 1) * (3 * (q - 1) + 2)) +
      (q - 1) ^ 2 /
        ((3 * (q - 1) + 2) * (3 * (q - 1) + 2 - 1) * (3 * (q - 1) + 2 - 2) / 6) =
      (17 * q ^ 2 - 18 * q + 4) / ((3 * q - 2) * (2 * q - 1))
  have hd1 : ((2 * (q - 1) + 1) * (3 * (q - 1) + 1) * (3 * (q - 1) + 2)) ≠ 0 := by
    dsimp only [q]; linarith [mul_pos (mul_pos (by linarith : 0 < 2 * (q - 1) + 1)
      (by linarith : 0 < 3 * (q - 1) + 1)) (by linarith : 0 < 3 * (q - 1) + 2)]
  have hd2 : ((3 * (q - 1) + 2) * (3 * (q - 1) + 2 - 1) * (3 * (q - 1) + 2 - 2) / 6) ≠ 0 := by
    dsimp only [q]
    have hp : 0 < (3 * (q - 1) + 2) * (3 * (q - 1) + 2 - 1) * (3 * (q - 1) + 2 - 2) / 6 := by
      refine div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
    exact hp.ne'
  have hd3 : ((3 * q - 2) * (2 * q - 1)) ≠ 0 := by
    dsimp only [q]
    exact (mul_pos (by linarith) (by linarith)).ne'
  rw [div_add_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

/-- Worst-case recovery expectation $M(S) = \frac{17q^2 - 18q + 4}{(3q - 2)(2q - 1)}$ for the
full fundamental triangle in $\mathrm{PG}(2, q)$. -/
theorem worstCaseRecoveryExpectation_simplexEdges_pg_two (F : Type*) [Field F] [Fintype F] :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F)
        (setMultiset (simplexEdges (fundamentalPoint 2 F))) =
      fullTriangleExpectationFormula (Fintype.card F) :=
  worstCaseRecoveryExpectation_eq_of_const (multisetRecoveryExpectation_simplexEdges_pg_two F)

/-- Asymptotic limit $\lim_{q \to \infty} \mathrm{fullTriangleExpectationFormula}(q) = 17 / 6$. -/
theorem tendsto_fullTriangleExpectationFormula :
    Filter.Tendsto fullTriangleExpectationFormula Filter.atTop (nhds (17 / 6 : ℝ)) := by
  have hinv : Filter.Tendsto (fun q : ℝ ↦ q⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hnum : Filter.Tendsto (fun q : ℝ ↦ 17 - 18 * q⁻¹ + 4 * q⁻¹ ^ 2)
      Filter.atTop (nhds ((17 - 18 * 0 + 4 * 0 ^ 2 : ℝ))) :=
    ((tendsto_const_nhds (x := (17 : ℝ))).sub
      ((tendsto_const_nhds (x := (18 : ℝ))).mul hinv)).add
      ((tendsto_const_nhds (x := (4 : ℝ))).mul (hinv.pow 2))
  have hden : Filter.Tendsto (fun q : ℝ ↦ (3 - 2 * q⁻¹) * (2 - q⁻¹))
      Filter.atTop (nhds (((3 - 2 * 0) * (2 - 0) : ℝ))) :=
    ((tendsto_const_nhds (x := (3 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv)
  have hratio : Filter.Tendsto
      (fun q : ℝ ↦ (17 - 18 * q⁻¹ + 4 * q⁻¹ ^ 2) / ((3 - 2 * q⁻¹) * (2 - q⁻¹)))
      Filter.atTop (nhds (17 / 6 : ℝ)) := by
    convert hnum.div hden (by norm_num) using 2
    norm_num
  refine hratio.congr' (Filter.eventually_atTop.2 ⟨1, fun q hq ↦ ?_⟩)
  have hq0 : q ≠ 0 := by linarith
  rw [fullTriangleExpectationFormula_def]
  field_simp [hq0]

/-- Normalized asymptotic limit
$\lim_{q \to \infty} \mathrm{fullTriangleExpectationFormula}(q) / 3 = 17 / 18$. -/
theorem tendsto_fullTriangleExpectationFormula_div_three :
    Filter.Tendsto (fun q : ℝ ↦ fullTriangleExpectationFormula q / 3)
      Filter.atTop (nhds (17 / 18 : ℝ)) := by
  simpa [show (17 / 6 : ℝ) / 3 = 17 / 18 by norm_num] using
    tendsto_fullTriangleExpectationFormula.div_const (3 : ℝ)

end FullFundamentalTriangle

end Papers.arxiv_2608_19550
