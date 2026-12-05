module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Vassilev, "A note on an inequality
   involving the sides and medians in a triangle", arXiv:2602.15054 (v2),
   https://arxiv.org/abs/2602.15054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15054.AngleBisectors
public import Papers.arxiv_2602_15054.Medians
public import Papers.arxiv_2602_15054.Splitters

/-!
# Nonnegative Cevian Combinations, Counterexamples, and Open Problem 1

This module formalizes the concluding results of Section 4 of Peter Vassilev, *A note on an
inequality involving the sides and medians in a triangle* (`arXiv:2602.15054v2`), under standard
Lean axioms:

* Corollary 2 (`nonneg_comb_side_sqrt_ineq` and `nonneg_comb_side_sq_ineq`): nonnegative linear
  combinations $f_i = \alpha m_i + \beta h_i + \gamma l_i$ ($\alpha, \beta, \gamma \ge 0$) satisfy
  both $(\sqrt{bc} - a) f_a + (\sqrt{ac} - b) f_b + (\sqrt{ab} - c) f_c \ge 0$ and
  $(bc - a^2) f_a + (ac - b^2) f_b + (ab - c^2) f_c \ge 0$.
* Arbitrary internal Cevian counterexample (`exists_arbitrary_cevian_counterexample`): there exist
  a Euclidean triangle and a concurrent internal Cevian family failing both inequalities
  simultaneously.
* Open Problem 1 (`OpenProblemCevianInequality`,
  `openProblemCevianInequality_concurrent_fails_both`, `openProblemCevianInequality_holds`, and
  `openProblemCevianInequality_of_splitters`): constructive affirmative resolution exhibiting a
  triangle with $a \le b \le c$ and concurrent internal Cevians satisfying both
  $C_a \ge C_b \ge C_c$ and $b C_b \ge \max(a C_a, c C_c)$ while violating both $(1^*)$ and
  $(2^*)$ (both via an explicit interior point on `(2, 5, 6)` and via the `v2` Nagel splitters on
  `(4, 16, 18)`).

## Main declarations

* `Papers.arxiv_2602_15054.cevianLength`: length $C_i = \mathrm{dist}(p_i, D_i)$ of the Cevian
  from vertex `i` to `D i`, together with `cevianLength_pos_of_isInternalCevianFamily`,
  `cevianLength_cevianPoint_sq`, and `splitterLength_eq_cevianLength`.
* `Papers.arxiv_2602_15054.nonneg_comb_side_sqrt_ineq` and
  `Papers.arxiv_2602_15054.nonneg_comb_side_sq_ineq`: Corollary 2 for nonnegative linear
  combinations of medians, altitudes, and internal angle bisectors.
* `Papers.arxiv_2602_15054.exists_arbitrary_cevian_counterexample`: concurrent internal Cevian
  counterexample failing both `(1^*)` and `(2^*)`.
* `Papers.arxiv_2602_15054.OpenProblemCevianInequality`,
  `Papers.arxiv_2602_15054.openProblemCevianInequality_concurrent_fails_both`,
  `Papers.arxiv_2602_15054.openProblemCevianInequality_holds`, and
  `Papers.arxiv_2602_15054.openProblemCevianInequality_of_splitters`: formal statement of Open
  Problem 1 and its constructive resolutions failing both `(1^*)` and `(2^*)`.

## Source correspondence

* Corollary 2 (`mediansinequalityv2.tex`, Section 4, lines 389–399): `nonneg_comb_side_sqrt_ineq`,
  `nonneg_comb_side_sq_ineq`.
* Arbitrary-Cevian counterexample (`mediansinequalityv2.tex`, Section 4, lines 401–404):
  `exists_arbitrary_cevian_counterexample`.
* Open Problem 1 (`mediansinequalityv2.tex`, Section 4, lines 407–423):
  `OpenProblemCevianInequality`, `openProblemCevianInequality_concurrent_fails_both`,
  `openProblemCevianInequality_holds`.
* Remark on Nagel splitters (`mediansinequalityv2.tex`, Section 4, lines 425–469):
  `splitterLength_eq_cevianLength`, `openProblemCevianInequality_of_splitters`.
-/

public section

namespace Papers.arxiv_2602_15054

open EuclideanGeometry Affine PaperLib.Affine.Simplex

section EuclideanTorsor

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Cevian lengths and Stewart's formula for concurrent Cevians -/

/-- Length $C_i = \mathrm{dist}(p_i, D_i)$ of the Cevian of a Euclidean triangle `T` from vertex
`i : Fin 3` to `D i`. -/
noncomputable def cevianLength (T : Affine.Triangle ℝ P) (D : Fin 3 → P) (i : Fin 3) : ℝ :=
  dist (T.points i) (D i)

theorem cevianLength_def (T : Affine.Triangle ℝ P) (D : Fin 3 → P) :
    cevianLength T D = fun i ↦ dist (T.points i) (D i) := by
  rfl

@[simp]
theorem cevianLength_apply (T : Affine.Triangle ℝ P) (D : Fin 3 → P) (i : Fin 3) :
    cevianLength T D i = dist (T.points i) (D i) := by
  rfl

theorem cevianLength_nonneg (T : Affine.Triangle ℝ P) (D : Fin 3 → P) (i : Fin 3) :
    0 ≤ cevianLength T D i :=
  dist_nonneg

/-- Every internal Cevian of a non-degenerate Euclidean triangle has strictly positive length. -/
theorem cevianLength_pos_of_isInternalCevianFamily {T : Affine.Triangle ℝ P} {D : Fin 3 → P}
    (hD : IsInternalCevianFamily T D) (i : Fin 3) :
    0 < cevianLength T D i := by
  rw [isInternalCevianFamily_iff] at hD
  rw [cevianLength_apply, dist_pos]
  intro heq
  have hmem : D i ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) :=
    (T.faceOpposite i).closedInterior_subset_affineSpan
      ((T.faceOpposite i).interior_subset_closedInterior (hD i))
  rw [← heq] at hmem
  exact T.points_notMem_affineSpan_faceOpposite i hmem

/-- Stewart's squared-length formula for the `i`-th Cevian of an interior point `M ∈ T.interior`,
with barycentric ratio $t = w_k / (w_j + w_k)$ along `[T.points j, T.points k]`. -/
theorem cevianLength_cevianPoint_sq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let t := barycentricCoord T M k / (barycentricCoord T M j + barycentricCoord T M k)
    cevianLength T (fun r ↦ cevianPoint T M r) i ^ 2 =
      (1 - t) * sideLength T k ^ 2 + t * sideLength T j ^ 2 -
        t * (1 - t) * sideLength T i ^ 2 := by
  intro t
  rw [cevianLength_apply, cevianPoint_eq_lineMap_opposite T hM hij hjk hik]
  have hj : 0 < barycentricCoord T M j := barycentricCoord_pos_of_mem_interior T hM j
  have hk : 0 < barycentricCoord T M k := barycentricCoord_pos_of_mem_interior T hM k
  have hjk_pos : 0 < barycentricCoord T M j + barycentricCoord T M k := add_pos hj hk
  have ht0 : 0 ≤ t := div_nonneg hk.le hjk_pos.le
  have ht1 : t ≤ 1 := (div_le_one hjk_pos).mpr (by linarith)
  exact dist_point_lineMap_opposite_sq T hij hjk hik ht0 ht1

private lemma affineCombination_mem_interior_of_pos (T : Affine.Triangle ℝ P) (w : Fin 3 → ℝ)
    (hw_sum : ∑ r : Fin 3, w r = 1) (hw_pos : ∀ r : Fin 3, 0 < w r) :
    Finset.univ.affineCombination ℝ T.points w ∈ T.interior := by
  rw [T.affineCombination_mem_interior_iff hw_sum]
  have hsum3 : w 0 + w 1 + w 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hw_sum
  have h0 := hw_pos 0; have h1 := hw_pos 1; have h2 := hw_pos 2
  intro r
  fin_cases r <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    exact ⟨by linarith, by linarith⟩

private lemma cevianLength_affineCombination_sq (T : Affine.Triangle ℝ P) (w : Fin 3 → ℝ)
    (hw_sum : ∑ r : Fin 3, w r = 1) (hw_pos : ∀ r : Fin 3, 0 < w r)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let M := Finset.univ.affineCombination ℝ T.points w
    let t := w k / (w j + w k)
    cevianLength T (fun r ↦ cevianPoint T M r) i ^ 2 =
      (1 - t) * sideLength T k ^ 2 + t * sideLength T j ^ 2 -
        t * (1 - t) * sideLength T i ^ 2 := by
  intro M t
  have hM : M ∈ T.interior := affineCombination_mem_interior_of_pos T w hw_sum hw_pos
  have hb : ∀ r : Fin 3, barycentricCoord T M r = w r := fun r ↦
    congrFun (barycentricCoord_affineCombination T hw_sum) r
  have hsq := cevianLength_cevianPoint_sq T hM hij hjk hik
  dsimp only at hsq
  rw [hb k, hb j] at hsq
  exact hsq

/-! ### Corollary 2: Nonnegative combinations of medians, altitudes, and angle bisectors -/

/-- Corollary 2, first inequality (`mediansinequalityv2.tex`, Section 4, line 391): for any
$\alpha, \beta, \gamma \ge 0$ and $f_i = \alpha m_i + \beta h_i + \gamma l_i$,
$(\sqrt{bc} - a) f_a + (\sqrt{ac} - b) f_b + (\sqrt{ab} - c) f_c \ge 0$. -/
theorem nonneg_comb_side_sqrt_ineq (T : Affine.Triangle ℝ P) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let f : Fin 3 → ℝ := fun i ↦
      α * medianLength T i + β * T.height i + γ * angleBisectorLength T i
    0 ≤ (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * f 0 +
      (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * f 1 +
      (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * f 2 := by
  intro f
  have hm := main_median_side_ineq T
  have hh := altitude_side_sqrt_ineq T
  have hl := angleBisector_side_sqrt_ineq T
  have hlin :
      (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * f 0 +
      (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * f 1 +
      (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * f 2 =
      α * ((Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * medianLength T 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * medianLength T 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * medianLength T 2) +
      β * ((Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * T.height 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * T.height 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * T.height 2) +
      γ * ((Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) *
          angleBisectorLength T 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) *
          angleBisectorLength T 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) *
          angleBisectorLength T 2) := by
    dsimp [f]
    ring
  rw [hlin]
  nlinarith

/-- Corollary 2, second inequality (`mediansinequalityv2.tex`, Section 4, line 392): for any
$\alpha, \beta, \gamma \ge 0$ and $f_i = \alpha m_i + \beta h_i + \gamma l_i$,
$(bc - a^2) f_a + (ac - b^2) f_b + (ab - c^2) f_c \ge 0$. -/
theorem nonneg_comb_side_sq_ineq (T : Affine.Triangle ℝ P) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let f : Fin 3 → ℝ := fun i ↦
      α * medianLength T i + β * T.height i + γ * angleBisectorLength T i
    0 ≤ (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * f 0 +
      (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * f 1 +
      (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * f 2 := by
  intro f
  have hm := kee_wai_lau_median_ineq T
  have hh := altitude_side_sq_ineq T
  have hl := angleBisector_side_sq_ineq T
  have hlin :
      (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * f 0 +
      (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * f 1 +
      (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * f 2 =
      α * ((sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * medianLength T 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * medianLength T 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * medianLength T 2) +
      β * ((sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * T.height 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * T.height 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * T.height 2) +
      γ * ((sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * angleBisectorLength T 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * angleBisectorLength T 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * angleBisectorLength T 2) := by
    dsimp [f]
    ring
  rw [hlin]
  nlinarith

end EuclideanTorsor

/-! ### Counterexample for arbitrary internal Cevians -/

/-- Counterexample to the analogues of `\eqref{INEQ}` and `\eqref{INEQS}` for arbitrary internal
Cevians (`mediansinequalityv2.tex`, Section 4, lines 401–404): on an isosceles triangle with sides
$(3, 10, 10)$ and concurrent Cevians through the interior point with barycentric weights
$(98/100, 1/100, 1/100)$, both linear combinations are strictly negative. -/
theorem exists_arbitrary_cevian_counterexample :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (D : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      IsInternalCevianFamily T D ∧
      (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * cevianLength T D 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * cevianLength T D 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * cevianLength T D 2 < 0 ∧
      (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * cevianLength T D 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * cevianLength T D 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * cevianLength T D 2 < 0 := by
  obtain ⟨T, ha, hb, hc⟩ := exists_triangle_of_side_lengths
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 10)
    (by norm_num) (by norm_num) (by norm_num)
  let w : Fin 3 → ℝ := ![98 / 100, 1 / 100, 1 / 100]
  have hw_sum : ∑ r : Fin 3, w r = 1 := by
    simp [Fin.sum_univ_three, w]
    norm_num
  have hw_pos : ∀ r : Fin 3, 0 < w r := by
    intro r
    fin_cases r <;> simp [w]
  let M : EuclideanSpace ℝ (Fin 2) := Finset.univ.affineCombination ℝ T.points w
  have hM : M ∈ T.interior := affineCombination_mem_interior_of_pos T w hw_sum hw_pos
  let D : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ cevianPoint T M i
  have hC0_sq : cevianLength T D 0 ^ 2 = 391 / 4 := by
    have h := cevianLength_affineCombination_sq T w hw_sum hw_pos
      (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    dsimp only at h
    rw [h, ha, hb, hc]
    simp [w]
    norm_num
  have hC1_sq : cevianLength T D 1 ^ 2 = 961291 / 9801 := by
    have h := cevianLength_affineCombination_sq T w hw_sum hw_pos
      (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
    dsimp only at h
    rw [h, ha, hb, hc]
    simp [w]
    norm_num
  have hC2_sq : cevianLength T D 2 ^ 2 = 961291 / 9801 := by
    have h := cevianLength_affineCombination_sq T w hw_sum hw_pos
      (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    dsimp only at h
    rw [h, ha, hb, hc]
    simp [w]
    norm_num
  have hC0_lt : cevianLength T D 0 < 10 :=
    (sq_lt_sq₀ (cevianLength_nonneg T D 0) (by norm_num)).mp (by rw [hC0_sq]; norm_num)
  have hC1_gt : 9 < cevianLength T D 1 :=
    (sq_lt_sq₀ (by norm_num) (cevianLength_nonneg T D 1)).mp (by rw [hC1_sq]; norm_num)
  have hC2_gt : 9 < cevianLength T D 2 :=
    (sq_lt_sq₀ (by norm_num) (cevianLength_nonneg T D 2)).mp (by rw [hC2_sq]; norm_num)
  have hsqrt100 : Real.sqrt (10 * 10) = 10 := by
    rw [show (10 : ℝ) * 10 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt30 : Real.sqrt (3 * 10) < 6 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨T, D, isInternalCevianFamily_cevianPoint T hM, ?_, ?_⟩
  · rw [ha, hb, hc, hsqrt100]
    nlinarith
  · rw [ha, hb, hc]
    linarith

/-! ### Open Problem 1 and its constructive resolution -/

/-- Open Problem 1 (`mediansinequalityv2.tex`, Section 4, lines 407–423): existence of a triangle
with side lengths $a \le b \le c$ and internal Cevians $D_0, D_1, D_2$ satisfying both
$C_a \ge C_b \ge C_c$ and $b C_b \ge \max(a C_a, c C_c)$ while violating at least one of the
side–Cevian inequalities $(1^*)$ or $(2^*)$. -/
def OpenProblemCevianInequality : Prop :=
  ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (D : Fin 3 → EuclideanSpace ℝ (Fin 2)),
    IsInternalCevianFamily T D ∧
    sideLength T 0 ≤ sideLength T 1 ∧ sideLength T 1 ≤ sideLength T 2 ∧
    cevianLength T D 2 ≤ cevianLength T D 1 ∧ cevianLength T D 1 ≤ cevianLength T D 0 ∧
    max (sideLength T 0 * cevianLength T D 0) (sideLength T 2 * cevianLength T D 2) ≤
      sideLength T 1 * cevianLength T D 1 ∧
    ((Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * cevianLength T D 0 +
      (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * cevianLength T D 1 +
      (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * cevianLength T D 2 < 0 ∨
     (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * cevianLength T D 0 +
      (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * cevianLength T D 1 +
      (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * cevianLength T D 2 < 0)

/-- Concurrent interior-point witness for Open Problem 1 failing both $(1^*)$ and $(2^*)$
simultaneously: on the scalene triangle with sides $(a, b, c) = (2, 5, 6)$, the concurrent
internal Cevians through the interior point $M$ with barycentric coordinates $(5/7, 1/7, 1/7)$
satisfy $C_a \ge C_b \ge C_c$ and $b C_b \ge \max(a C_a, c C_c)$, yet violate both $(1^*)$ and
$(2^*)$. -/
theorem openProblemCevianInequality_concurrent_fails_both :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2)),
      M ∈ T.interior ∧
      let D : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ cevianPoint T M i
      IsInternalCevianFamily T D ∧
      sideLength T 0 ≤ sideLength T 1 ∧ sideLength T 1 ≤ sideLength T 2 ∧
      cevianLength T D 2 ≤ cevianLength T D 1 ∧ cevianLength T D 1 ≤ cevianLength T D 0 ∧
      max (sideLength T 0 * cevianLength T D 0) (sideLength T 2 * cevianLength T D 2) ≤
        sideLength T 1 * cevianLength T D 1 ∧
      (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * cevianLength T D 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * cevianLength T D 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * cevianLength T D 2 < 0 ∧
      (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * cevianLength T D 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * cevianLength T D 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * cevianLength T D 2 < 0 := by
  obtain ⟨T, ha, hb, hc⟩ := exists_triangle_of_side_lengths
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 6)
    (by norm_num) (by norm_num) (by norm_num)
  let w : Fin 3 → ℝ := ![5 / 7, 1 / 7, 1 / 7]
  have hw_sum : ∑ r : Fin 3, w r = 1 := by
    simp [Fin.sum_univ_three, w]
    norm_num
  have hw_pos : ∀ r : Fin 3, 0 < w r := by
    intro r
    fin_cases r <;> simp [w]
  let M : EuclideanSpace ℝ (Fin 2) := Finset.univ.affineCombination ℝ T.points w
  have hM : M ∈ T.interior := affineCombination_mem_interior_of_pos T w hw_sum hw_pos
  let D : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ cevianPoint T M i
  have hC0_sq : cevianLength T D 0 ^ 2 = 59 / 2 := by
    have h := cevianLength_affineCombination_sq T w hw_sum hw_pos
      (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    dsimp only at h
    rw [h, ha, hb, hc]
    simp [w]
    norm_num
  have hC1_sq : cevianLength T D 1 ^ 2 = 979 / 36 := by
    have h := cevianLength_affineCombination_sq T w hw_sum hw_pos
      (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
    dsimp only at h
    rw [h, ha, hb, hc]
    simp [w]
    norm_num
  have hC2_sq : cevianLength T D 2 ^ 2 = 33 / 2 := by
    have h := cevianLength_affineCombination_sq T w hw_sum hw_pos
      (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    dsimp only at h
    rw [h, ha, hb, hc]
    simp [w]
    norm_num
  have hC2_le_C1 : cevianLength T D 2 ≤ cevianLength T D 1 :=
    (sq_le_sq₀ (cevianLength_nonneg T D 2) (cevianLength_nonneg T D 1)).mp
      (by rw [hC2_sq, hC1_sq]; norm_num)
  have hC1_le_C0 : cevianLength T D 1 ≤ cevianLength T D 0 :=
    (sq_le_sq₀ (cevianLength_nonneg T D 1) (cevianLength_nonneg T D 0)).mp
      (by rw [hC1_sq, hC0_sq]; norm_num)
  have hprod0 : sideLength T 0 * cevianLength T D 0 ≤ sideLength T 1 * cevianLength T D 1 := by
    rw [ha, hb]
    have hsq : (2 * cevianLength T D 0) ^ 2 ≤ (5 * cevianLength T D 1) ^ 2 := by
      have h1 : (2 * cevianLength T D 0) ^ 2 = 4 * cevianLength T D 0 ^ 2 := by ring
      have h2 : (5 * cevianLength T D 1) ^ 2 = 25 * cevianLength T D 1 ^ 2 := by ring
      rw [h1, h2, hC0_sq, hC1_sq]
      norm_num
    exact (sq_le_sq₀ (mul_nonneg (by norm_num) (cevianLength_nonneg T D 0))
      (mul_nonneg (by norm_num) (cevianLength_nonneg T D 1))).mp hsq
  have hprod2 : sideLength T 2 * cevianLength T D 2 ≤ sideLength T 1 * cevianLength T D 1 := by
    rw [hb, hc]
    have hsq : (6 * cevianLength T D 2) ^ 2 ≤ (5 * cevianLength T D 1) ^ 2 := by
      have h1 : (6 * cevianLength T D 2) ^ 2 = 36 * cevianLength T D 2 ^ 2 := by ring
      have h2 : (5 * cevianLength T D 1) ^ 2 = 25 * cevianLength T D 1 ^ 2 := by ring
      rw [h1, h2, hC2_sq, hC1_sq]
      norm_num
    exact (sq_le_sq₀ (mul_nonneg (by norm_num) (cevianLength_nonneg T D 2))
      (mul_nonneg (by norm_num) (cevianLength_nonneg T D 1))).mp hsq
  have hC0_lt_544 : cevianLength T D 0 < 544 / 100 :=
    (sq_lt_sq₀ (cevianLength_nonneg T D 0) (by norm_num)).mp (by rw [hC0_sq]; norm_num)
  have hC1_gt_521 : 521 / 100 < cevianLength T D 1 :=
    (sq_lt_sq₀ (by norm_num) (cevianLength_nonneg T D 1)).mp (by rw [hC1_sq]; norm_num)
  have hC2_gt_406 : 406 / 100 < cevianLength T D 2 :=
    (sq_lt_sq₀ (by norm_num) (cevianLength_nonneg T D 2)).mp (by rw [hC2_sq]; norm_num)
  have hsqrt30 : Real.sqrt (5 * 6) < 548 / 100 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt12 : Real.sqrt (2 * 6) < 347 / 100 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsqrt10 : Real.sqrt (2 * 5) < 317 / 100 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hC0_lt : 2 * cevianLength T D 0 < 1087 / 100 := by
    have hsq : (2 * cevianLength T D 0) ^ 2 < ((1087 : ℝ) / 100) ^ 2 := by
      have h1 : (2 * cevianLength T D 0) ^ 2 = 4 * cevianLength T D 0 ^ 2 := by ring
      rw [h1, hC0_sq]
      norm_num
    exact (sq_lt_sq₀ (mul_nonneg (by norm_num) (cevianLength_nonneg T D 0)) (by norm_num)).mp hsq
  have hC2_gt : 812 / 100 < 2 * cevianLength T D 2 := by
    have hsq : ((812 : ℝ) / 100) ^ 2 < (2 * cevianLength T D 2) ^ 2 := by
      have h2 : (2 * cevianLength T D 2) ^ 2 = 4 * cevianLength T D 2 ^ 2 := by ring
      rw [h2, hC2_sq]
      norm_num
    exact (sq_lt_sq₀ (by norm_num) (mul_nonneg (by norm_num) (cevianLength_nonneg T D 2))).mp hsq
  have hC0_nonneg : 0 ≤ cevianLength T D 0 := cevianLength_nonneg T D 0
  have hterm0 : (Real.sqrt (5 * 6) - 2) * cevianLength T D 0 ≤ 11832 / 625 := by
    nlinarith
  have hterm1 : (Real.sqrt (2 * 6) - 5) * cevianLength T D 1 ≤ -(79713 / 10000) := by
    nlinarith
  have hterm2 : (Real.sqrt (2 * 5) - 6) * cevianLength T D 2 ≤ -(57449 / 5000) := by
    nlinarith
  refine ⟨T, M, hM, isInternalCevianFamily_cevianPoint T hM,
    by norm_num [ha, hb], by norm_num [hb, hc], hC2_le_C1, hC1_le_C0,
    max_le hprod0 hprod2, ?_, ?_⟩
  · rw [ha, hb, hc]
    exact lt_of_le_of_lt (add_le_add (add_le_add hterm0 hterm1) hterm2) (by norm_num)
  · rw [ha, hb, hc]
    change (5 * 6 - 2 ^ 2) * cevianLength T D 0 +
      (2 * 6 - 5 ^ 2) * cevianLength T D 1 +
      (2 * 5 - 6 ^ 2) * cevianLength T D 2 < 0
    linarith

/-- Affirmative constructive resolution of Open Problem 1, deduced immediately from
`openProblemCevianInequality_concurrent_fails_both`. -/
theorem openProblemCevianInequality_holds : OpenProblemCevianInequality := by
  obtain ⟨T, M, _, hD, ha_le_b, hb_le_c, hC2_le_C1, hC1_le_C0, hmax, _, h2⟩ :=
    openProblemCevianInequality_concurrent_fails_both
  exact ⟨T, _, hD, ha_le_b, hb_le_c, hC2_le_C1, hC1_le_C0, hmax, Or.inr h2⟩

/-- Each splitter length equals the `cevianLength` of `splitterFoot T`. -/
theorem splitterLength_eq_cevianLength {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Triangle ℝ P) (i : Fin 3) :
    splitterLength T i = cevianLength T (splitterFoot T) i := by
  rw [splitterLength_apply, cevianLength_apply, splitterFoot_apply]

/-- Alternative constructive resolution of Open Problem 1 via the Nagel splitters on the obtuse
`(4, 16, 18)` triangle (`mediansinequalityv2.tex`, Section 4, Remark, lines 425–469). -/
theorem openProblemCevianInequality_of_splitters : OpenProblemCevianInequality := by
  obtain ⟨T, ha, hb, hc, hD, _, _, _, hn21, hn10, hmax, _, _, hfail2⟩ :=
    exists_splitter_openProblem_counterexample
  refine ⟨T, splitterFoot T, hD, by linarith, by linarith, ?_, ?_, ?_, Or.inr ?_⟩
  · simpa [splitterLength_eq_cevianLength] using hn21
  · simpa [splitterLength_eq_cevianLength] using hn10
  · simpa [splitterLength_eq_cevianLength] using hmax
  · simpa [splitterLength_eq_cevianLength] using hfail2

end Papers.arxiv_2602_15054
