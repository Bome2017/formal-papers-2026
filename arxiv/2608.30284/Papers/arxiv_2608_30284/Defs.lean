module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dragomir Grozev, Nikolai Nikolov, "A Note on the Converse Sendov Problem", arXiv:2608.30284
(2026-08-31), https://arxiv.org/abs/2608.30284. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-!
# Converse Sendov Problem: Definitions, Extremal Bounds, and Auxiliary Lemmas

Foundational definitions, sharp radial bounds, extremal polynomials, rotation symmetries,
logarithmic-derivative identities, and geometric-median functionals for the formalization of
Dragomir Grozev and Nikolai Nikolov, *A Note on the Converse Sendov Problem* (`arXiv:2608.30284`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_30284`:

- **Sharp bounds**:
  - `converseSendovEvenBound`, `converseSendovEvenBound_def`,
    `converseSendovEvenBound_nonneg`, `converseSendovEvenBound_zero`,
    `converseSendovEvenBound_one`, `converseSendovEvenBound_sq`,
    `converseSendovEvenBound_pos`, `strictAntiOn_converseSendovEvenBound`.
  - `converseSendovOddBound`, `converseSendovOddBound_def`,
    `converseSendovOddBound_nonneg`, `converseSendovOddBound_zero`,
    `converseSendovOddBound_one`, `converseSendovOddBound_sq`,
    `converseSendovOddBound_pos`, `strictAntiOn_converseSendovOddBound`,
    `converseSendovOddBound_lt_converseSendovEvenBound`,
    `one_sub_lt_converseSendovOddBound`.
- **Converse Sendov radius**:
  - `converseSendovRadiusSet`, `converseSendovRadiusSet_def`,
    `converseSendovRadius`, `converseSendovRadius_def`,
    `mem_converseSendovRadiusSet_iff`, `bddAbove_converseSendovRadiusSet`,
    `nonempty_converseSendovRadiusSet`, `infDist_le_converseSendovRadius`,
    `converseSendovRadiusSet_eq_tuple`.
- **Root-set distances, Gauss–Lucas, logarithmic derivative, and rotation**:
  - `rootSet_nonempty_of_natDegree_pos`, `mem_roots_iff_mem_rootSet`,
    `exists_mem_rootSet_dist_eq_infDist`, `le_infDist_rootSet_iff`,
    `infDist_rootSet_le_norm_sub_of_mem_roots`,
    `infDist_rootSet_eq_inf'_of_eq_C_mul_prod`,
    `norm_le_one_of_isRoot_derivative`,
    `eval_derivative_div_eval_of_monic_ne_zero`,
    `isRoot_derivative_iff_sum_inv_eq_zero`,
    `rotatePoly`, `rotatePoly_def`, `monic_rotatePoly`,
    `natDegree_rotatePoly`, `roots_rotatePoly`,
    `rootSet_rotatePoly`, `isRoot_derivative_rotatePoly`,
    `infDist_rootSet_rotatePoly`, `rotatePoly_rotatePoly_inv`.
- **Extremal polynomials**:
  - `converseSendovEvenExtremal`, `converseSendovEvenExtremal_def`,
    `monic_converseSendovEvenExtremal`,
    `natDegree_converseSendovEvenExtremal`,
    `roots_converseSendovEvenExtremal`.
  - `converseSendovOddCos`, `converseSendovOddCos_def`,
    `converseSendovOddCos_mem_Ioo`, `exists_cos_eq_converseSendovOddCos`,
    `converseSendovOddExtremal`, `converseSendovOddExtremal_def`,
    `monic_converseSendovOddExtremal`,
    `natDegree_converseSendovOddExtremal`,
    `roots_converseSendovOddExtremal`,
    `converseSendovOddExtremal_eq_of_cos_eq`.
- **Geometric-median functionals**:
  - `sumDist`, `sumDist_def`, `sumDist_nonneg`,
    `continuous_sumDist`, `minSumDist`, `minSumDist_def`,
    `minSumDist_nonneg`, `minSumDist_le`, `le_minSumDist_iff`,
    `exists_isMin_sumDist`, `exists_sumDist_eq_minSumDist`.

## Source correspondence

All references are to `Sendov_converse_problem.tex` (`arXiv:2608.30284`):
- Section 1 (definition of $R_n(r)$): `converseSendovRadiusSet`,
  `converseSendovRadius`, `converseSendovRadiusSet_eq_tuple`.
- Theorem 1, equations (1)–(2): `converseSendovEvenBound`, `converseSendovOddBound`,
  `converseSendovEvenExtremal`, `converseSendovOddCos`,
  `converseSendovOddExtremal`, and their monotonicity and comparison lemmas.
- Proposition 2, equation (3): `sumDist`, `minSumDist`, `exists_isMin_sumDist`,
  `exists_sumDist_eq_minSumDist`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2608_30284

/-! ### Sharp Bounds `E(r)` and `O_n(r)` -/

/-- The sharp converse Sendov bound $E(r) = \sqrt{1 - r^2}$ for even-degree polynomials. -/
noncomputable def converseSendovEvenBound (r : ℝ) : ℝ :=
  Real.sqrt (1 - r ^ 2)

/-- Unfolding lemma for `converseSendovEvenBound`. -/
theorem converseSendovEvenBound_def (r : ℝ) :
    converseSendovEvenBound r = Real.sqrt (1 - r ^ 2) := rfl

/-- The even converse Sendov bound is everywhere nonnegative. -/
@[simp]
theorem converseSendovEvenBound_nonneg (r : ℝ) : 0 ≤ converseSendovEvenBound r :=
  Real.sqrt_nonneg _

/-- Value of the even converse Sendov bound at `r = 0`. -/
@[simp]
theorem converseSendovEvenBound_zero : converseSendovEvenBound 0 = 1 := by
  simp [converseSendovEvenBound_def]

/-- Value of the even converse Sendov bound at `r = 1`. -/
@[simp]
theorem converseSendovEvenBound_one : converseSendovEvenBound 1 = 0 := by
  simp [converseSendovEvenBound_def]

/-- Square of the even converse Sendov bound for `|r| ≤ 1`. -/
theorem converseSendovEvenBound_sq {r : ℝ} (hr : |r| ≤ 1) :
    converseSendovEvenBound r ^ 2 = 1 - r ^ 2 := by
  rw [converseSendovEvenBound_def, Real.sq_sqrt]
  have hsq : r ^ 2 ≤ 1 := by nlinarith [abs_le.mp hr]
  linarith

/-- Positivity of the even converse Sendov bound on `[0, 1)`. -/
theorem converseSendovEvenBound_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < converseSendovEvenBound r := by
  rw [converseSendovEvenBound_def]
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- The even converse Sendov bound is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_converseSendovEvenBound :
    StrictAntiOn converseSendovEvenBound (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [converseSendovEvenBound_def, converseSendovEvenBound_def]
  refine Real.sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) ?_
  nlinarith [hx.1, hy.1]

/-- The sharp converse Sendov bound
$O_n(r) = (1 + r)\sqrt{\frac{(n - 1)(1 - r)}{(n - 1) + (n + 1)r}}$ for odd-degree polynomials. -/
noncomputable def converseSendovOddBound (n : ℕ) (r : ℝ) : ℝ :=
  (1 + r) * Real.sqrt (((n : ℝ) - 1) * (1 - r) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * r))

/-- Unfolding lemma for `converseSendovOddBound`. -/
theorem converseSendovOddBound_def (n : ℕ) (r : ℝ) :
    converseSendovOddBound n r =
      (1 + r) * Real.sqrt (((n : ℝ) - 1) * (1 - r) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * r)) :=
  rfl

/-- Nonnegativity of the odd converse Sendov bound for `0 ≤ r`. -/
theorem converseSendovOddBound_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ converseSendovOddBound n r :=
  mul_nonneg (by linarith) (Real.sqrt_nonneg _)

/-- Value of the odd converse Sendov bound at `r = 0` when `2 ≤ n`. -/
@[simp]
theorem converseSendovOddBound_zero {n : ℕ} (hn : 2 ≤ n) :
    converseSendovOddBound n 0 = 1 := by
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  simp [converseSendovOddBound_def, div_self hn']

/-- Value of the odd converse Sendov bound at `r = 1`. -/
@[simp]
theorem converseSendovOddBound_one (n : ℕ) : converseSendovOddBound n 1 = 0 := by
  simp [converseSendovOddBound_def]

private lemma oddBound_denom_pos {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 ≤ r) :
    0 < ((n : ℝ) - 1) + ((n : ℝ) + 1) * r := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Square of the odd converse Sendov bound for `2 ≤ n` and `r ∈ [0, 1]`. -/
theorem converseSendovOddBound_sq {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    converseSendovOddBound n r ^ 2 =
      (1 + r) ^ 2 * (((n : ℝ) - 1) * (1 - r) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * r)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < ((n : ℝ) - 1) + ((n : ℝ) + 1) * r := oddBound_denom_pos hn hr0
  have hrad : 0 ≤ ((n : ℝ) - 1) * (1 - r) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * r) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
  rw [converseSendovOddBound_def, mul_pow, Real.sq_sqrt hrad]

/-- Positivity of the odd converse Sendov bound for `2 ≤ n` and `r ∈ [0, 1)`. -/
theorem converseSendovOddBound_pos {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < converseSendovOddBound n r := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < ((n : ℝ) - 1) + ((n : ℝ) + 1) * r := oddBound_denom_pos hn hr0
  rw [converseSendovOddBound_def]
  refine mul_pos (by linarith) (Real.sqrt_pos.mpr ?_)
  exact div_pos (mul_pos (by linarith) (by linarith)) hden

/-- For `2 ≤ n`, the odd converse Sendov bound is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_converseSendovOddBound {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (converseSendovOddBound n) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdx : 0 < ((n : ℝ) - 1) + ((n : ℝ) + 1) * x := oddBound_denom_pos hn hx.1
  have hdy : 0 < ((n : ℝ) - 1) + ((n : ℝ) + 1) * y := oddBound_denom_pos hn hy.1
  have hsq : converseSendovOddBound n y ^ 2 < converseSendovOddBound n x ^ 2 := by
    rw [converseSendovOddBound_sq hn hy.1 hy.2, converseSendovOddBound_sq hn hx.1 hx.2, ← sub_pos]
    have hdiff :
        (1 + x) ^ 2 * (((n : ℝ) - 1) * (1 - x) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * x)) -
          (1 + y) ^ 2 * (((n : ℝ) - 1) * (1 - y) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * y)) =
          ((n : ℝ) - 1) * (y - x) *
            (((n : ℝ) - 1) * (x + y + (x + y) ^ 2 + x * y * (x + y)) +
              2 * (1 + x * y + x * y * (x + y))) /
            ((((n : ℝ) - 1) + ((n : ℝ) + 1) * x) * (((n : ℝ) - 1) + ((n : ℝ) + 1) * y)) := by
      rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hdx.ne' hdy.ne']
      congr 1
      ring
    rw [hdiff]
    have hpos :
        0 < ((n : ℝ) - 1) * (x + y + (x + y) ^ 2 + x * y * (x + y)) +
          2 * (1 + x * y + x * y * (x + y)) := by
      have hx0 : 0 ≤ x := hx.1
      have hy0 : 0 ≤ y := hy.1
      have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith
      positivity
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hpos) (mul_pos hdx hdy)
  nlinarith [converseSendovOddBound_nonneg n hx.1, converseSendovOddBound_nonneg n hy.1]

/-- For `2 ≤ n` and `0 < r < 1`, the odd converse Sendov bound is strictly less than the even
bound. -/
theorem converseSendovOddBound_lt_converseSendovEvenBound {n : ℕ} {r : ℝ} (hn : 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    converseSendovOddBound n r < converseSendovEvenBound r := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < ((n : ℝ) - 1) + ((n : ℝ) + 1) * r := oddBound_denom_pos hn hr0.le
  have hsq : converseSendovOddBound n r ^ 2 < converseSendovEvenBound r ^ 2 := by
    rw [converseSendovOddBound_sq hn hr0.le hr1.le,
      converseSendovEvenBound_sq (abs_le.mpr ⟨by linarith, hr1.le⟩), ← sub_pos]
    have hdiff :
        (1 - r ^ 2) -
          (1 + r) ^ 2 * (((n : ℝ) - 1) * (1 - r) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * r)) =
          (1 - r ^ 2) * (2 * r) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * r) := by
      rw [eq_div_iff hden.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hden.ne']
      ring
    rw [hdiff]
    exact div_pos (mul_pos (by nlinarith) (by linarith)) hden
  nlinarith [converseSendovOddBound_nonneg n hr0.le, converseSendovEvenBound_nonneg r]

/-- For `2 ≤ n` and `0 < r < 1`, `1 - r` is strictly less than the odd converse Sendov bound. -/
theorem one_sub_lt_converseSendovOddBound {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 < r)
    (hr1 : r < 1) :
    1 - r < converseSendovOddBound n r := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < ((n : ℝ) - 1) + ((n : ℝ) + 1) * r := oddBound_denom_pos hn hr0.le
  have hsq : (1 - r) ^ 2 < converseSendovOddBound n r ^ 2 := by
    rw [converseSendovOddBound_sq hn hr0.le hr1.le, ← sub_pos]
    have hdiff :
        (1 + r) ^ 2 * (((n : ℝ) - 1) * (1 - r) / (((n : ℝ) - 1) + ((n : ℝ) + 1) * r)) -
          (1 - r) ^ 2 =
          (1 - r) * (2 * r * (((n : ℝ) - 2) + (n : ℝ) * r)) /
            (((n : ℝ) - 1) + ((n : ℝ) + 1) * r) := by
      rw [eq_div_iff hden.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hden.ne']
      ring
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) (mul_pos (by linarith) (by nlinarith))) hden
  nlinarith [converseSendovOddBound_nonneg n hr0.le]

/-! ### Root-Set Distances, Gauss–Lucas, Logarithmic Derivative, and Rotation -/

/-- A complex polynomial of positive natural degree has a nonempty root set in `ℂ`. -/
theorem rootSet_nonempty_of_natDegree_pos {p : ℂ[X]} (hp : 0 < p.natDegree) :
    (p.rootSet ℂ).Nonempty := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  obtain ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hp)
  exact ⟨z, (mem_rootSet_of_ne hp0).mpr (by simpa using hz)⟩

/-- For a nonzero complex polynomial, membership in the multiset `roots` coincides with membership
in `rootSet ℂ`. -/
theorem mem_roots_iff_mem_rootSet {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} :
    z ∈ p.roots ↔ z ∈ p.rootSet ℂ := by
  rw [mem_roots hp, mem_rootSet_of_ne hp, coe_aeval_eq_eval, IsRoot]

/-- A complex polynomial of positive degree has a root attaining `Metric.infDist w (p.rootSet ℂ)`.
-/
theorem exists_mem_rootSet_dist_eq_infDist {p : ℂ[X]} (hp : 0 < p.natDegree) (w : ℂ) :
    ∃ z ∈ p.rootSet ℂ, dist w z = Metric.infDist w (p.rootSet ℂ) := by
  obtain ⟨z, hz, hdist⟩ :=
    (p.rootSet_finite ℂ).isCompact.exists_infDist_eq_dist (rootSet_nonempty_of_natDegree_pos hp) w
  exact ⟨z, hz, hdist.symm⟩

/-- For a complex polynomial of positive degree, `d ≤ Metric.infDist w (p.rootSet ℂ)` holds if and
only if every root in `p.roots` has distance at least `d` from `w`. -/
theorem le_infDist_rootSet_iff {p : ℂ[X]} (hp : 0 < p.natDegree) {w : ℂ} {d : ℝ} :
    d ≤ Metric.infDist w (p.rootSet ℂ) ↔ ∀ z ∈ p.roots, d ≤ ‖z - w‖ := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  rw [Metric.le_infDist (rootSet_nonempty_of_natDegree_pos hp)]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa [dist_eq_norm, norm_sub_rev] using h ((mem_roots_iff_mem_rootSet hp0).mp hz)
  · simpa [dist_eq_norm, norm_sub_rev] using h z ((mem_roots_iff_mem_rootSet hp0).mpr hz)

/-- The distance from `w` to `p.rootSet ℂ` is at most `‖z - w‖` for every `z ∈ p.roots`. -/
theorem infDist_rootSet_le_norm_sub_of_mem_roots {p : ℂ[X]} (hp : p ≠ 0) {w z : ℂ}
    (hz : z ∈ p.roots) :
    Metric.infDist w (p.rootSet ℂ) ≤ ‖z - w‖ := by
  rw [← norm_sub_rev, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ((mem_roots_iff_mem_rootSet hp).mp hz)

/-- For `p = C c * ∏ j : Fin n, (X - C (z j))` with `1 ≤ n` and `c ≠ 0`, `Metric.infDist w
(p.rootSet ℂ)` equals the finite minimum of `‖z j - w‖`. -/
theorem infDist_rootSet_eq_inf'_of_eq_C_mul_prod {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} {c : ℂ}
    {z : Fin n → ℂ} (hc : c ≠ 0) (hp : p = C c * ∏ j : Fin n, (X - C (z j))) (w : ℂ) :
    Metric.infDist w (p.rootSet ℂ) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun j ↦ ‖z j - w‖) := by
  have hprod_ne : (∏ j : Fin n, (X - C (z j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero (z j)
  have hp0 : p ≠ 0 := hp ▸ mul_ne_zero (C_ne_zero.mpr hc) hprod_ne
  have hmem : ∀ a : ℂ, a ∈ p.rootSet ℂ ↔ ∃ j : Fin n, z j = a := by
    intro a
    rw [mem_rootSet_of_ne hp0, coe_aeval_eq_eval, hp, eval_mul, eval_C, eval_prod,
      mul_eq_zero, or_iff_right hc, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  have hne : (p.rootSet ℂ).Nonempty := ⟨z ⟨0, by omega⟩, (hmem _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun j _ ↦ ?_
    rw [← norm_sub_rev, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ((hmem (z j)).mpr ⟨j, rfl⟩)
  · rw [Metric.le_infDist hne]
    intro a ha
    obtain ⟨j, rfl⟩ := (hmem a).mp ha
    rw [dist_eq_norm, norm_sub_rev]
    exact Finset.inf'_le (fun i ↦ ‖z i - w‖) (Finset.mem_univ j)

/-- By the Gauss–Lucas theorem, if all zeros of a monic polynomial `p` of degree at least `2` lie
in the closed unit disk, then every critical point `w` satisfies `‖w‖ ≤ 1`. -/
theorem norm_le_one_of_isRoot_derivative {p : ℂ[X]} (hp : p.Monic) (hdeg : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) {w : ℂ}
    (hw : p.derivative.IsRoot w) :
    ‖w‖ ≤ 1 := by
  have hpos_deg : 0 < p.degree :=
    natDegree_pos_iff_degree_pos.mp (by omega)
  have hderiv_ne : p.derivative ≠ 0 := by
    rw [← leadingCoeff_ne_zero, leadingCoeff_derivative, hp.leadingCoeff, one_mul]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hw_mem : w ∈ p.derivative.rootSet ℂ :=
    (mem_rootSet_of_ne hderiv_ne).mpr (by simpa using hw)
  have hw_hull : w ∈ convexHull ℝ (p.rootSet ℂ) :=
    rootSet_derivative_subset_convexHull_rootSet hpos_deg hw_mem
  have hw_ball : w ∈ Metric.closedBall (0 : ℂ) 1 :=
    convexHull_min hroots (convex_closedBall (0 : ℂ) 1) hw_hull
  simpa using hw_ball

private lemma eval_derivative_multiset_prod_X_sub_C (s : Multiset ℂ) {w : ℂ}
    (hw : (s.map fun z ↦ X - C z).prod.eval w ≠ 0) :
    (s.map fun z ↦ X - C z).prod.derivative.eval w =
      (s.map fun z ↦ X - C z).prod.eval w * (s.map fun z ↦ (w - z)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
      mul_ne_zero_iff] at hw ⊢
    have ih' := ih hw.2
    rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X,
      eval_C, ih', Multiset.sum_cons]
    calc
      (s.map fun z ↦ X - C z).prod.eval w +
          (w - a) * ((s.map fun z ↦ X - C z).prod.eval w * (s.map fun z ↦ (w - z)⁻¹).sum) =
          (w - a) * (w - a)⁻¹ * (s.map fun z ↦ X - C z).prod.eval w +
            (w - a) * ((s.map fun z ↦ X - C z).prod.eval w * (s.map fun z ↦ (w - z)⁻¹).sum) := by
        rw [mul_inv_cancel₀ hw.1, one_mul]
      _ = (w - a) * (s.map fun z ↦ X - C z).prod.eval w *
            ((w - a)⁻¹ + (s.map fun z ↦ (w - z)⁻¹).sum) := by
        ring

/-- Logarithmic-derivative identity for a monic complex polynomial away from its roots. -/
theorem eval_derivative_div_eval_of_monic_ne_zero {p : ℂ[X]} (hp : p.Monic) {w : ℂ}
    (hw : p.eval w ≠ 0) :
    p.derivative.eval w / p.eval w = (p.roots.map fun z ↦ (w - z)⁻¹).sum := by
  have hp_prod : p = (p.roots.map fun z ↦ X - C z).prod := by
    have h := (IsAlgClosed.splits p).eq_prod_roots
    rwa [hp.leadingCoeff, C_1, one_mul] at h
  have hw' : (p.roots.map fun z ↦ X - C z).prod.eval w ≠ 0 := hp_prod ▸ hw
  have hderiv := eval_derivative_multiset_prod_X_sub_C p.roots hw'
  rw [← hp_prod] at hderiv
  exact (div_eq_iff hw).mpr (by rw [hderiv, mul_comm])

/-- Away from the zeros of a monic complex polynomial, `w` is a critical point if and only if
the sum of `(w - z)⁻¹` over the roots `z` vanishes. -/
theorem isRoot_derivative_iff_sum_inv_eq_zero {p : ℂ[X]} (hp : p.Monic) {w : ℂ}
    (hw : p.eval w ≠ 0) :
    p.derivative.IsRoot w ↔ (p.roots.map fun z ↦ (w - z)⁻¹).sum = 0 := by
  rw [← eval_derivative_div_eval_of_monic_ne_zero hp hw, div_eq_zero_iff, IsRoot]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right hw⟩

/-- Rotated polynomial $u^{-\deg p} p(u X)$, preserving monicity when $u \neq 0$. -/
noncomputable def rotatePoly (p : ℂ[X]) (u : ℂ) : ℂ[X] :=
  C (u⁻¹ ^ p.natDegree) * p.comp (C u * X)

/-- Unfolding lemma for `rotatePoly`. -/
theorem rotatePoly_def (p : ℂ[X]) (u : ℂ) :
    rotatePoly p u = C (u⁻¹ ^ p.natDegree) * p.comp (C u * X) := rfl

/-- Rotating a monic polynomial by a nonzero scalar `u` yields a monic polynomial. -/
@[simp]
theorem monic_rotatePoly {p : ℂ[X]} {u : ℂ} (hp : p.Monic) (hu : u ≠ 0) :
    (rotatePoly p u).Monic := by
  have hcu : (C u * X).natDegree ≠ 0 := by simp [natDegree_C_mul_X _ hu]
  have hlead : (p.comp (C u * X)).leadingCoeff = u ^ p.natDegree := by
    rw [leadingCoeff_comp hcu, hp.leadingCoeff, leadingCoeff_C_mul_X, one_mul]
  have hmul : (C (u⁻¹ ^ p.natDegree)).leadingCoeff * (p.comp (C u * X)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_C, hlead, ← mul_pow, inv_mul_cancel₀ hu, one_pow]
    exact one_ne_zero
  rw [rotatePoly_def, Monic, leadingCoeff_mul' hmul, leadingCoeff_C, hlead, ← mul_pow,
    inv_mul_cancel₀ hu, one_pow]

/-- Rotating by a nonzero scalar `u` preserves `natDegree`. -/
@[simp]
theorem natDegree_rotatePoly (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) :
    (rotatePoly p u).natDegree = p.natDegree := by
  by_cases hp0 : p = 0
  · simp [rotatePoly_def, hp0]
  · have hcu_deg : (C u * X).natDegree = 1 := natDegree_C_mul_X _ hu
    have hmul : p.leadingCoeff * (C u * X).leadingCoeff ^ p.natDegree ≠ 0 := by
      simpa [leadingCoeff_C_mul_X, pow_ne_zero_iff] using
        mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (pow_ne_zero _ hu)
    rw [rotatePoly_def, natDegree_C_mul (pow_ne_zero _ (inv_ne_zero hu)),
      natDegree_comp_eq_of_mul_ne_zero hmul, hcu_deg, mul_one]

private lemma rotatePoly_multiset_prod_X_sub_C (s : Multiset ℂ) {u : ℂ} (hu : u ≠ 0) :
    C (u⁻¹ ^ s.card) * (s.map fun a ↦ X - C a).prod.comp (C u * X) =
      (s.map fun a ↦ X - C (u⁻¹ * a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
      mul_comp, sub_comp, X_comp, C_comp]
    have hlin : C u⁻¹ * (C u * X - C a) = X - C (u⁻¹ * a) := by
      rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul]
    rw [map_mul, mul_mul_mul_comm, hlin, ih]

/-- Roots of `rotatePoly p u` are the roots of `p` scaled by `u⁻¹`. -/
@[simp]
theorem roots_rotatePoly {p : ℂ[X]} {u : ℂ} (hp : p.Monic) (hu : u ≠ 0) :
    (rotatePoly p u).roots = p.roots.map (u⁻¹ * ·) := by
  have hp_prod : p = (p.roots.map fun a ↦ X - C a).prod := by
    have h := (IsAlgClosed.splits p).eq_prod_roots
    rwa [hp.leadingCoeff, C_1, one_mul] at h
  have hdeg : p.natDegree = p.roots.card := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have hcomp : p.comp (C u * X) = (p.roots.map fun a ↦ X - C a).prod.comp (C u * X) :=
    congrArg (·.comp (C u * X)) hp_prod
  rw [rotatePoly_def, hdeg, hcomp, rotatePoly_multiset_prod_X_sub_C p.roots hu,
    show (p.roots.map fun a ↦ X - C (u⁻¹ * a)) =
      (p.roots.map (u⁻¹ * ·)).map (fun a ↦ X - C a) by simp [Multiset.map_map],
    roots_multiset_prod_X_sub_C]

/-- Root set of `rotatePoly p u` as the image of `p.rootSet ℂ` under `u⁻¹ * ·`. -/
@[simp]
theorem rootSet_rotatePoly {p : ℂ[X]} {u : ℂ} (hu : u ≠ 0) :
    (rotatePoly p u).rootSet ℂ = (u⁻¹ * ·) '' p.rootSet ℂ := by
  by_cases hp0 : p = 0
  · simp [rotatePoly_def, hp0]
  have hrot0 : rotatePoly p u ≠ 0 := by
    intro hzero
    have hev : ∀ z : ℂ, p.eval z = 0 := by
      intro z
      have hz := congr_arg (fun q : ℂ[X] ↦ q.eval (u⁻¹ * z)) hzero
      simp only [rotatePoly_def, eval_mul, eval_C, eval_comp, eval_X,
        mul_inv_cancel_left₀ hu, eval_zero, mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, hu,
        false_and, false_or] at hz
      exact hz
    exact hp0 (Polynomial.funext fun z ↦ by simpa using hev z)
  ext z
  rw [mem_rootSet_of_ne hrot0, coe_aeval_eq_eval, rotatePoly_def, eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hu))]
  constructor
  · intro hz
    refine ⟨u * z, (mem_rootSet_of_ne hp0).mpr (by simpa using hz), ?_⟩
    simp [← mul_assoc, inv_mul_cancel₀ hu]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_rootSet_of_ne hp0, coe_aeval_eq_eval] at hw
    simpa [mul_inv_cancel_left₀ hu] using hw

/-- `u⁻¹ * w` is a critical point of `rotatePoly p u` if and only if `w` is a critical point
of `p`. -/
theorem isRoot_derivative_rotatePoly {p : ℂ[X]} {u w : ℂ} (hu : u ≠ 0) :
    (rotatePoly p u).derivative.IsRoot (u⁻¹ * w) ↔ p.derivative.IsRoot w := by
  rw [IsRoot, IsRoot, rotatePoly_def, derivative_C_mul, derivative_comp, derivative_mul,
    derivative_C, zero_mul, zero_add, derivative_X, mul_one, eval_mul, eval_C, eval_mul,
    eval_comp, eval_mul, eval_C, eval_X, mul_inv_cancel_left₀ hu]
  simp [hu]

/-- Unitary rotation preserves the distance from a point to the polynomial's root set. -/
theorem infDist_rootSet_rotatePoly {p : ℂ[X]} {u : ℂ} (hu : ‖u‖ = 1) (hp : 0 < p.natDegree)
    (w : ℂ) :
    Metric.infDist (u⁻¹ * w) ((rotatePoly p u).rootSet ℂ) = Metric.infDist w (p.rootSet ℂ) := by
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hdist : ∀ x y : ℂ, dist (u⁻¹ * x) (u⁻¹ * y) = dist x y := fun x y ↦ by
    simp [dist_eq_norm, ← mul_sub, hu]
  have hne : (p.rootSet ℂ).Nonempty := rootSet_nonempty_of_natDegree_pos hp
  have hne' : ((rotatePoly p u).rootSet ℂ).Nonempty :=
    rootSet_nonempty_of_natDegree_pos (by rwa [natDegree_rotatePoly p hu0])
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist hne]
    intro z hz
    have hz' : u⁻¹ * z ∈ (rotatePoly p u).rootSet ℂ := by
      rw [rootSet_rotatePoly hu0]
      exact ⟨z, hz, rfl⟩
    rw [← hdist w z]
    exact Metric.infDist_le_dist_of_mem hz'
  · rw [Metric.le_infDist hne']
    intro z hz
    rw [rootSet_rotatePoly hu0] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    rw [hdist w z₀]
    exact Metric.infDist_le_dist_of_mem hz₀

/-- Rotating by `u` and then by `u⁻¹` recovers a monic polynomial. -/
@[simp]
theorem rotatePoly_rotatePoly_inv {p : ℂ[X]} {u : ℂ} (hp : p.Monic) (hu : u ≠ 0) :
    rotatePoly (rotatePoly p u) u⁻¹ = p := by
  have hp_prod : p = (p.roots.map fun a ↦ X - C a).prod := by
    have h := (IsAlgClosed.splits p).eq_prod_roots
    rwa [hp.leadingCoeff, C_1, one_mul] at h
  have hq_prod : rotatePoly p u = (p.roots.map fun a ↦ X - C (u⁻¹ * a)).prod := by
    have hdeg : p.natDegree = p.roots.card := (IsAlgClosed.splits p).natDegree_eq_card_roots
    have hcomp : p.comp (C u * X) = (p.roots.map fun a ↦ X - C a).prod.comp (C u * X) :=
      congrArg (·.comp (C u * X)) hp_prod
    rw [rotatePoly_def, hdeg, hcomp, rotatePoly_multiset_prod_X_sub_C p.roots hu]
  have hq_deg : (rotatePoly p u).natDegree = (rotatePoly p u).roots.card :=
    (IsAlgClosed.splits (rotatePoly p u)).natDegree_eq_card_roots
  rw [rotatePoly_def, hq_deg, roots_rotatePoly hp hu, hq_prod,
    show (p.roots.map fun a ↦ X - C (u⁻¹ * a)) =
      (p.roots.map (u⁻¹ * ·)).map (fun a ↦ X - C a) by simp [Multiset.map_map],
    rotatePoly_multiset_prod_X_sub_C (p.roots.map (u⁻¹ * ·)) (inv_ne_zero hu)]
  simp only [Multiset.map_map, Function.comp_def, inv_inv, mul_inv_cancel_left₀ hu, ← hp_prod]

/-! ### Converse Sendov Radius `R_n(r)` -/

/-- Set of nearest-root distances `Metric.infDist w (p.rootSet ℂ)` over monic degree-`n` complex
polynomials with all roots in the closed unit disk and a critical point `w` of norm `r`. -/
def converseSendovRadiusSet (n : ℕ) (r : ℝ) : Set ℝ :=
  { d : ℝ | ∃ (p : ℂ[X]) (w : ℂ), p.Monic ∧ p.natDegree = n ∧
    p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧ p.derivative.IsRoot w ∧
    ‖w‖ = r ∧ d = Metric.infDist w (p.rootSet ℂ) }

/-- Unfolding lemma for `converseSendovRadiusSet`. -/
theorem converseSendovRadiusSet_def (n : ℕ) (r : ℝ) :
    converseSendovRadiusSet n r =
      { d : ℝ | ∃ (p : ℂ[X]) (w : ℂ), p.Monic ∧ p.natDegree = n ∧
        p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧ p.derivative.IsRoot w ∧
        ‖w‖ = r ∧ d = Metric.infDist w (p.rootSet ℂ) } := rfl

/-- The converse Sendov radius $R_n(r)$, defined as the supremum of `converseSendovRadiusSet n r`.
-/
noncomputable def converseSendovRadius (n : ℕ) (r : ℝ) : ℝ :=
  sSup (converseSendovRadiusSet n r)

/-- Unfolding lemma for `converseSendovRadius`. -/
theorem converseSendovRadius_def (n : ℕ) (r : ℝ) :
    converseSendovRadius n r = sSup (converseSendovRadiusSet n r) := rfl

/-- Membership characterization for `converseSendovRadiusSet`. -/
@[simp]
theorem mem_converseSendovRadiusSet_iff (n : ℕ) (r d : ℝ) :
    d ∈ converseSendovRadiusSet n r ↔
      ∃ (p : ℂ[X]) (w : ℂ), p.Monic ∧ p.natDegree = n ∧
        p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧ p.derivative.IsRoot w ∧
        ‖w‖ = r ∧ d = Metric.infDist w (p.rootSet ℂ) :=
  Iff.rfl

/-- For `1 ≤ n` and any `r : ℝ`, `converseSendovRadiusSet n r` is bounded above by `1 + r`. -/
theorem bddAbove_converseSendovRadiusSet {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    BddAbove (converseSendovRadiusSet n r) := by
  refine ⟨1 + r, fun d hd ↦ ?_⟩
  obtain ⟨p, w, _, hdeg, hroots, _, hw, rfl⟩ := hd
  have hp_pos : 0 < p.natDegree := by omega
  obtain ⟨z, hz⟩ := rootSet_nonempty_of_natDegree_pos hp_pos
  have hz_norm : ‖z‖ ≤ 1 := by simpa using hroots hz
  calc
    Metric.infDist w (p.rootSet ℂ) ≤ dist w z := Metric.infDist_le_dist_of_mem hz
    _ = ‖w - z‖ := dist_eq_norm w z
    _ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
    _ ≤ 1 + r := by linarith

/-- For `2 ≤ n` and `r ∈ [0, 1]`, `converseSendovRadiusSet n r` is nonempty, witnessed by
`(X - C (r : ℂ)) ^ n` and `w = (r : ℂ)`. -/
theorem nonempty_converseSendovRadiusSet {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    (converseSendovRadiusSet n r).Nonempty := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  refine ⟨0, (X - C (r : ℂ)) ^ n, (r : ℂ), (monic_X_sub_C _).pow n, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro z hz
    have hp0 : ((X - C (r : ℂ)) ^ n) ≠ 0 := ((monic_X_sub_C _).pow n).ne_zero
    rw [mem_rootSet_of_ne hp0, map_pow, map_sub, aeval_X, aeval_C,
      pow_eq_zero_iff hn0, sub_eq_zero] at hz
    subst hz
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  · rw [IsRoot, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp [zero_pow hn1]
  · simpa [Complex.norm_real] using hr0
  · have hp0 : ((X - C (r : ℂ)) ^ n) ≠ 0 := ((monic_X_sub_C _).pow n).ne_zero
    have hmem : (r : ℂ) ∈ ((X - C (r : ℂ)) ^ n).rootSet ℂ :=
      (mem_rootSet_of_ne hp0).mpr (by simp [zero_pow hn0])
    exact (Metric.infDist_zero_of_mem hmem).symm

/-- Any valid monic degree-`n` polynomial (`1 ≤ n`) with roots in the closed unit disk and critical
point `w` has `Metric.infDist w (p.rootSet ℂ) ≤ converseSendovRadius n ‖w‖`. -/
theorem infDist_le_converseSendovRadius {n : ℕ} {p : ℂ[X]} {w : ℂ} (hn : 1 ≤ n) (hp : p.Monic)
    (hdeg : p.natDegree = n) (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hw : p.derivative.IsRoot w) :
    Metric.infDist w (p.rootSet ℂ) ≤ converseSendovRadius n ‖w‖ :=
  le_csSup (bddAbove_converseSendovRadiusSet hn ‖w‖)
    ⟨p, w, hp, hdeg, hroots, hw, rfl, rfl⟩

/-- Equivalence between `converseSendovRadiusSet n r` and the root-tuple formulation for `1 ≤ n`.
-/
theorem converseSendovRadiusSet_eq_tuple {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    converseSendovRadiusSet n r =
      { d : ℝ | ∃ (c : ℂ) (z : Fin n → ℂ) (w : ℂ), c ≠ 0 ∧ (∀ j, ‖z j‖ ≤ 1) ∧
        (C c * ∏ j : Fin n, (X - C (z j))).derivative.IsRoot w ∧ ‖w‖ = r ∧
        d = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun j ↦ ‖z j - w‖) } := by
  ext d
  constructor
  · rintro ⟨p, w, hp, hdeg, hroots, hw_deriv, hw_norm, rfl⟩
    let l : List ℂ := p.roots.toList
    have hl : (l : Multiset ℂ) = p.roots := Multiset.coe_toList p.roots
    have hl_len : l.length = n := by
      have hcard : p.natDegree = p.roots.card := (IsAlgClosed.splits p).natDegree_eq_card_roots
      rw [Multiset.length_toList, ← hcard, hdeg]
    let z : Fin n → ℂ := fun j ↦ l[j.1]'(by omega)
    have hlist : List.ofFn z = l := List.ext_getElem (by simp [hl_len]) fun i hi1 hi2 ↦ by
      simp [z]
    have hp_prod : p = C (1 : ℂ) * ∏ j : Fin n, (X - C (z j)) := by
      have hprod : (∏ j : Fin n, (X - C (z j))) = (p.roots.map fun a ↦ X - C a).prod := by
        rw [Fin.prod_univ_def, ← List.ofFn_eq_map,
          show (List.ofFn fun j ↦ X - C (z j)) = (List.ofFn z).map (fun a ↦ X - C a) by
            simp [List.map_ofFn, Function.comp_def],
          hlist, ← hl, Multiset.map_coe, Multiset.prod_coe]
      rw [C_1, one_mul, hprod]
      have hsplit := (IsAlgClosed.splits p).eq_prod_roots
      rwa [hp.leadingCoeff, C_1, one_mul] at hsplit
    refine ⟨1, z, w, one_ne_zero, fun j ↦ ?_, hp_prod ▸ hw_deriv, hw_norm, ?_⟩
    · have hj_mem : z j ∈ p.roots := by
        rw [← hl, Multiset.mem_coe]
        exact List.getElem_mem _
      simpa using hroots ((mem_roots_iff_mem_rootSet hp.ne_zero).mp hj_mem)
    · exact infDist_rootSet_eq_inf'_of_eq_C_mul_prod hn one_ne_zero hp_prod w
  · rintro ⟨c, z, w, hc, hz, hw_deriv, hw_norm, rfl⟩
    let p : ℂ[X] := ∏ j : Fin n, (X - C (z j))
    have hp_monic : p.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (z j)
    have hp_deg : p.natDegree = n := by simp [p]
    have hp_roots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro a ha
      rw [mem_rootSet_of_ne hp_monic.ne_zero, coe_aeval_eq_eval] at ha
      simp only [p, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
        Finset.mem_univ, true_and, sub_eq_zero] at ha
      obtain ⟨j, rfl⟩ := ha
      simpa using hz j
    have hw_deriv' : p.derivative.IsRoot w := by
      rw [IsRoot, derivative_C_mul, eval_mul, eval_C, mul_eq_zero] at hw_deriv
      exact hw_deriv.resolve_left hc
    refine ⟨p, w, hp_monic, hp_deg, hp_roots, hw_deriv', hw_norm, ?_⟩
    exact (infDist_rootSet_eq_inf'_of_eq_C_mul_prod hn (one_ne_zero)
      (by simp [p]) w).symm

/-! ### Extremal Polynomials -/

/-- Extremal polynomial $(z - r - i\sqrt{1 - r^2})^m (z - r + i\sqrt{1 - r^2})^m$ for even
degrees `2 * m`. -/
noncomputable def converseSendovEvenExtremal (m : ℕ) (r : ℝ) : ℂ[X] :=
  (X - C ((r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2))) ^ m *
    (X - C ((r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2))) ^ m

/-- Unfolding lemma for `converseSendovEvenExtremal`. -/
theorem converseSendovEvenExtremal_def (m : ℕ) (r : ℝ) :
    converseSendovEvenExtremal m r =
      (X - C ((r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2))) ^ m *
        (X - C ((r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2))) ^ m :=
  rfl

/-- The even extremal polynomial is monic. -/
@[simp]
theorem monic_converseSendovEvenExtremal (m : ℕ) (r : ℝ) :
    (converseSendovEvenExtremal m r).Monic :=
  ((monic_X_sub_C _).pow m).mul ((monic_X_sub_C _).pow m)

/-- The even extremal polynomial has natural degree `2 * m`. -/
@[simp]
theorem natDegree_converseSendovEvenExtremal (m : ℕ) (r : ℝ) :
    (converseSendovEvenExtremal m r).natDegree = 2 * m := by
  rw [converseSendovEvenExtremal_def,
    ((monic_X_sub_C _).pow m).natDegree_mul ((monic_X_sub_C _).pow m),
    (monic_X_sub_C _).natDegree_pow, (monic_X_sub_C _).natDegree_pow]
  simp_rw [natDegree_X_sub_C]
  ring

/-- The root multiset of the even extremal polynomial consists of `m` copies each of
$r \pm i\sqrt{1 - r^2}$. -/
@[simp]
theorem roots_converseSendovEvenExtremal (m : ℕ) (r : ℝ) :
    (converseSendovEvenExtremal m r).roots =
      m • {(r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2)} +
        m • {(r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2)} := by
  rw [converseSendovEvenExtremal_def, roots_mul ((monic_converseSendovEvenExtremal m r).ne_zero),
    roots_pow, roots_pow, roots_X_sub_C, roots_X_sub_C]

/-- The cosine parameter $\frac{(2m + 1)r^2 + 2mr + 1}{2(m + (m + 1)r)}$ for the odd extremal
polynomial of degree `2 * m + 1`. -/
noncomputable def converseSendovOddCos (m : ℕ) (r : ℝ) : ℝ :=
  ((2 * (m : ℝ) + 1) * r ^ 2 + 2 * (m : ℝ) * r + 1) / (2 * ((m : ℝ) + ((m : ℝ) + 1) * r))

/-- Unfolding lemma for `Polynomial.converseSendovOddCos`. -/
theorem converseSendovOddCos_def (m : ℕ) (r : ℝ) :
    converseSendovOddCos m r =
      ((2 * (m : ℝ) + 1) * r ^ 2 + 2 * (m : ℝ) * r + 1) / (2 * ((m : ℝ) + ((m : ℝ) + 1) * r)) :=
  rfl

/-- For `1 ≤ m` and `0 < r < 1`, `converseSendovOddCos m r` lies strictly in `(0, 1)`. -/
theorem converseSendovOddCos_mem_Ioo {m : ℕ} {r : ℝ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r < 1) :
    converseSendovOddCos m r ∈ Set.Ioo 0 1 := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < 2 * ((m : ℝ) + ((m : ℝ) + 1) * r) := by nlinarith
  have hnum_pos : 0 < (2 * (m : ℝ) + 1) * r ^ 2 + 2 * (m : ℝ) * r + 1 := by nlinarith
  have hgap :
      2 * ((m : ℝ) + ((m : ℝ) + 1) * r) - ((2 * (m : ℝ) + 1) * r ^ 2 + 2 * (m : ℝ) * r + 1) =
        (1 - r) * (2 * (m : ℝ) - 1 + (2 * (m : ℝ) + 1) * r) := by
    ring
  refine ⟨div_pos hnum_pos hden, (div_lt_one hden).mpr ?_⟩
  rw [← sub_pos, hgap]
  exact mul_pos (by linarith) (by nlinarith)

/-- For `1 ≤ m` and `0 < r < 1`, there exists `θ ∈ (0, π / 2)` whose cosine equals
`converseSendovOddCos m r`. -/
theorem exists_cos_eq_converseSendovOddCos {m : ℕ} {r : ℝ} (hm : 1 ≤ m) (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), Real.cos θ = converseSendovOddCos m r := by
  obtain ⟨h0, h1⟩ := converseSendovOddCos_mem_Ioo hm hr0 hr1
  refine ⟨Real.arccos (converseSendovOddCos m r),
    ⟨Real.arccos_pos.mpr h1, Real.arccos_lt_pi_div_two.mpr h0⟩,
    Real.cos_arccos (by linarith) h1.le⟩

/-- Extremal polynomial $(z + 1)(z - e^{i\theta})^m(z - e^{-i\theta})^m$ for odd degrees
`2 * m + 1`. -/
noncomputable def converseSendovOddExtremal (m : ℕ) (θ : ℝ) : ℂ[X] :=
  (X + 1) * (X - C (Complex.exp (Complex.I * θ))) ^ m *
    (X - C (Complex.exp (-Complex.I * θ))) ^ m

/-- Unfolding lemma for `converseSendovOddExtremal`. -/
theorem converseSendovOddExtremal_def (m : ℕ) (θ : ℝ) :
    converseSendovOddExtremal m θ =
      (X + 1) * (X - C (Complex.exp (Complex.I * θ))) ^ m *
        (X - C (Complex.exp (-Complex.I * θ))) ^ m :=
  rfl

/-- The odd extremal polynomial is monic. -/
@[simp]
theorem monic_converseSendovOddExtremal (m : ℕ) (θ : ℝ) :
    (converseSendovOddExtremal m θ).Monic :=
  ((monic_X_add_C 1).mul ((monic_X_sub_C _).pow m)).mul ((monic_X_sub_C _).pow m)

/-- The odd extremal polynomial has natural degree `2 * m + 1`. -/
@[simp]
theorem natDegree_converseSendovOddExtremal (m : ℕ) (θ : ℝ) :
    (converseSendovOddExtremal m θ).natDegree = 2 * m + 1 := by
  have h1 : ((X + 1 : ℂ[X]) * (X - C (Complex.exp (Complex.I * θ))) ^ m).Monic :=
    (monic_X_add_C 1).mul ((monic_X_sub_C _).pow m)
  rw [converseSendovOddExtremal_def, h1.natDegree_mul ((monic_X_sub_C _).pow m),
    (show (X + 1 : ℂ[X]) = X + C 1 by simp),
    (monic_X_add_C (1 : ℂ)).natDegree_mul ((monic_X_sub_C _).pow m),
    natDegree_X_add_C, (monic_X_sub_C _).natDegree_pow, (monic_X_sub_C _).natDegree_pow]
  simp_rw [natDegree_X_sub_C]
  ring

/-- The root multiset of the odd extremal polynomial consists of `-1` together with `m` copies each
of $e^{i\theta}$ and $e^{-i\theta}$. -/
@[simp]
theorem roots_converseSendovOddExtremal (m : ℕ) (θ : ℝ) :
    (converseSendovOddExtremal m θ).roots =
      {-1} + m • {Complex.exp (Complex.I * θ)} + m • {Complex.exp (-Complex.I * θ)} := by
  have h1 : ((X + 1 : ℂ[X]) * (X - C (Complex.exp (Complex.I * θ))) ^ m) ≠ 0 :=
    ((monic_X_add_C (1 : ℂ)).mul ((monic_X_sub_C _).pow m)).ne_zero
  have h2 : (X - C (Complex.exp (-Complex.I * θ))) ^ m ≠ 0 :=
    ((monic_X_sub_C _).pow m).ne_zero
  have h3 : (X + 1 : ℂ[X]) ≠ 0 := (monic_X_add_C (1 : ℂ)).ne_zero
  have h4 : (X - C (Complex.exp (Complex.I * θ))) ^ m ≠ 0 :=
    ((monic_X_sub_C _).pow m).ne_zero
  rw [converseSendovOddExtremal_def, roots_mul (mul_ne_zero h1 h2), roots_mul (mul_ne_zero h3 h4),
    show (X + 1 : ℂ[X]) = X + C 1 by simp, roots_X_add_C, roots_pow, roots_pow, roots_X_sub_C,
    roots_X_sub_C]

private lemma converseSendovOddExtremal_eq_of_cos (m : ℕ) (θ : ℝ) :
    converseSendovOddExtremal m θ =
      (X + 1) * (X ^ 2 - C (2 * (Real.cos θ : ℂ)) * X + 1) ^ m := by
  have hquad :
      (X - C (Complex.exp (Complex.I * θ))) * (X - C (Complex.exp (-Complex.I * θ))) =
        X ^ 2 - C (2 * (Real.cos θ : ℂ)) * X + 1 := by
    have hsum : Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) =
        2 * (Real.cos θ : ℂ) := by
      have hpos : Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.sin θ * Complex.I := by
        simpa [mul_comm] using Complex.exp_mul_I (θ : ℂ)
      have hneg : Complex.exp (-Complex.I * θ) = Complex.cos θ - Complex.sin θ * Complex.I := by
        simpa [mul_comm, Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg] using
          Complex.exp_mul_I ((-θ : ℝ) : ℂ)
      rw [hpos, hneg]
      simp [two_mul]
    have hprod : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc
      (X - C (Complex.exp (Complex.I * θ))) * (X - C (Complex.exp (-Complex.I * θ))) =
          X ^ 2 - C (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) * X +
            C (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) := by
        simp only [map_add, map_mul]
        ring
      _ = X ^ 2 - C (2 * (Real.cos θ : ℂ)) * X + 1 := by
        rw [hsum, hprod, C_1]
  rw [converseSendovOddExtremal_def, mul_assoc, ← mul_pow, hquad]

/-- The odd extremal polynomial depends on `θ` only through `Real.cos θ`. -/
theorem converseSendovOddExtremal_eq_of_cos_eq {m : ℕ} {θ₁ θ₂ : ℝ}
    (h : Real.cos θ₁ = Real.cos θ₂) :
    converseSendovOddExtremal m θ₁ = converseSendovOddExtremal m θ₂ := by
  rw [converseSendovOddExtremal_eq_of_cos, converseSendovOddExtremal_eq_of_cos, h]

/-! ### Geometric-Median Distance Functionals -/

/-- Sum of Euclidean distances from a point `a : ℂ` to a finite configuration `z : Fin n → ℂ`.
-/
noncomputable def sumDist {n : ℕ} (z : Fin n → ℂ) (a : ℂ) : ℝ :=
  ∑ j : Fin n, ‖z j - a‖

/-- Unfolding lemma for `sumDist`. -/
theorem sumDist_def {n : ℕ} (z : Fin n → ℂ) (a : ℂ) :
    sumDist z a = ∑ j : Fin n, ‖z j - a‖ := rfl

/-- `sumDist` is everywhere nonnegative. -/
@[simp]
theorem sumDist_nonneg {n : ℕ} (z : Fin n → ℂ) (a : ℂ) : 0 ≤ sumDist z a :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `sumDist z` is continuous on `ℂ`. -/
theorem continuous_sumDist {n : ℕ} (z : Fin n → ℂ) : Continuous (sumDist z) := by
  unfold sumDist
  fun_prop

/-- Infimum over `a : ℂ` of the sum of distances `sumDist z a` to `z : Fin n → ℂ`. -/
noncomputable def minSumDist {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ⨅ a : ℂ, sumDist z a

/-- Unfolding lemma for `minSumDist`. -/
theorem minSumDist_def {n : ℕ} (z : Fin n → ℂ) :
    minSumDist z = ⨅ a : ℂ, sumDist z a := rfl

/-- `minSumDist` is nonnegative. -/
@[simp]
theorem minSumDist_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ minSumDist z :=
  Real.iInf_nonneg fun a ↦ sumDist_nonneg z a

/-- `minSumDist z` is bounded above by `sumDist z a` for every `a : ℂ`. -/
theorem minSumDist_le {n : ℕ} (z : Fin n → ℂ) (a : ℂ) : minSumDist z ≤ sumDist z a :=
  ciInf_le ⟨0, fun _ ⟨b, hb⟩ ↦ hb ▸ sumDist_nonneg z b⟩ a

/-- A real number `d` is at most `minSumDist z` if and only if `d ≤ sumDist z a`
for every `a : ℂ`. -/
theorem le_minSumDist_iff {n : ℕ} (z : Fin n → ℂ) {d : ℝ} :
    d ≤ minSumDist z ↔ ∀ a : ℂ, d ≤ sumDist z a :=
  le_ciInf_iff ⟨0, fun _ ⟨b, hb⟩ ↦ hb ▸ sumDist_nonneg z b⟩

/-- Every nonempty finite point configuration in `ℂ` admits a geometric median minimizing
`sumDist z`. -/
theorem exists_isMin_sumDist {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) :
    ∃ a₀ : ℂ, ∀ a : ℂ, sumDist z a₀ ≤ sumDist z a := by
  let j₀ : Fin n := ⟨0, by omega⟩
  have hcoercive : Filter.Tendsto (sumDist z) (Filter.cocompact ℂ) Filter.atTop := by
    have hnorm : Filter.Tendsto (fun a : ℂ ↦ ‖a‖ - ‖z j₀‖) (Filter.cocompact ℂ) Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_norm_cocompact_atTop tendsto_const_nhds
    refine Filter.tendsto_atTop_mono (fun a ↦ ?_) hnorm
    have htri : ‖a‖ - ‖z j₀‖ ≤ ‖z j₀ - a‖ := by
      have := norm_sub_le (z j₀) (z j₀ - a)
      simp only [sub_sub_cancel] at this
      linarith
    have hmem : ‖z j₀ - a‖ ≤ sumDist z a :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j - a)) (Finset.mem_univ j₀)
    exact htri.trans hmem
  exact (continuous_sumDist z).exists_forall_le hcoercive

/-- For `1 ≤ n`, `minSumDist z` is attained at some geometric median `a₀ : ℂ`. -/
theorem exists_sumDist_eq_minSumDist {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) :
    ∃ a₀ : ℂ, sumDist z a₀ = minSumDist z := by
  obtain ⟨a₀, ha₀⟩ := exists_isMin_sumDist hn z
  exact ⟨a₀, le_antisymm ((le_minSumDist_iff z).mpr ha₀) (minSumDist_le z a₀)⟩

end Papers.arxiv_2608_30284
