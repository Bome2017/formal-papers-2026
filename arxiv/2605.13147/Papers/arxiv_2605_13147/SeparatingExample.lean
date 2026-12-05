module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, "On fixed point results in
   metric spaces for large triangle-perimeter contractions", arXiv:2605.13147,
   https://arxiv.org/abs/2605.13147v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13147.MainResult

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Separating Metric Example and Dynamics for Large Triangle-Perimeter Contractions

Formalization under standard Lean axioms of the complete separating metric space
$X = [0, 1] \cup \{4n, 4n + 1 : n \ge 1\}$ and piecewise self-map $T : X \to X$ from Section 3 of
Ovidiu Popescu, *"On fixed point results in metric spaces for large triangle-perimeter
contractions"* (`arXiv:2605.13147v1`), proving that the class of large triangle-perimeter
contractions is strictly broader than both Burton's large contractions and Petrov's uniform
triangle-perimeter contractions, together with the explicit fixed-point and Picard-orbit dynamics
of $T$.

## Main declarations

- `Papers.arxiv_2605_13147.popescuTailSet`, `Papers.arxiv_2605_13147.popescuSepSet`,
  `Papers.arxiv_2605_13147.isClosed_popescuTailSet`,
  `Papers.arxiv_2605_13147.isClosed_popescuSepSet`,
  `Papers.arxiv_2605_13147.instCompleteSpacePopescuSepSet`,
  `Papers.arxiv_2605_13147.three_le_card_popescuSepSet`: the discrete tail
  $\{4n, 4n + 1 : n \ge 1\}$, the complete metric subspace
  $X = [0, 1] \cup \{4n, 4n + 1 : n \ge 1\} \subseteq \mathbb{R}$, and its three-point cardinality
  certificate.
- `Papers.arxiv_2605_13147.popescuSepMap`,
  `Papers.arxiv_2605_13147.coe_popescuSepMap_of_mem_Icc`,
  `Papers.arxiv_2605_13147.coe_popescuSepMap_four_mul`,
  `Papers.arxiv_2605_13147.coe_popescuSepMap_four_mul_add_one`,
  `Papers.arxiv_2605_13147.coe_popescuSepMap_mem_Ico`,
  `Papers.arxiv_2605_13147.dist_popescuSepMap_lt_one`,
  `Papers.arxiv_2605_13147.trianglePerimeter_popescuSepMap_lt_two`,
  `Papers.arxiv_2605_13147.trianglePerimeter_popescuSepMap_lt_three`: the piecewise self-map
  $T : X \to X$ and its image range $T(X) \subseteq [0, 1)$.
- `Papers.arxiv_2605_13147.not_isLargeContraction_popescuSepMap`,
  `Papers.arxiv_2605_13147.trianglePerimeter_popescuSepMap_eps_div`,
  `Papers.arxiv_2605_13147.not_isTrianglePerimeterContraction_popescuSepMap`: refutation of
  Burton's large-contraction condition along $(4n + 1, 4n)$ and refutation of Petrov's uniform
  triangle-perimeter contraction condition along $(\varepsilon, 2\varepsilon, 3\varepsilon)$.
- `Papers.arxiv_2605_13147.popescuSepDelta`,
  `Papers.arxiv_2605_13147.trianglePerimeter_popescuSepMap_le_delta`,
  `Papers.arxiv_2605_13147.isLargeTrianglePerimeterContraction_popescuSepMap`,
  `Papers.arxiv_2605_13147.exists_complete_largeTrianglePerimeter_not_large_not_petrov`:
  piecewise contraction modulus $\delta(\varepsilon)$, case-by-case perimeter contraction bound, and
  strict broadness synthesis theorem.
- `Papers.arxiv_2605_13147.isFixedPt_popescuSepMap_iff`,
  `Papers.arxiv_2605_13147.fixedPoints_popescuSepMap`,
  `Papers.arxiv_2605_13147.minimalPeriod_ne_two_popescuSepMap`,
  `Papers.arxiv_2605_13147.coe_iterate_popescuSepMap_one`,
  `Papers.arxiv_2605_13147.bounded_orbit_popescuSepMap_one`,
  `Papers.arxiv_2605_13147.tendsto_iterate_popescuSepMap_one`,
  `Papers.arxiv_2605_13147.iterate_popescuSepMap_one_ne_zero`,
  `Papers.arxiv_2605_13147.popescuSepMap_exists_isFixedPt_and_ncard_le_two`,
  `Papers.arxiv_2605_13147.popescuSepMap_existsUnique_isFixedPt`: explicit fixed-point uniqueness,
  absence of periodic points of prime period $2$, non-stationary convergent Picard orbit
  $T^{[n]}(1) = 1 / (n + 1) \to 0$, and direct instantiation of Popescu's main fixed-point theorem
  and uniqueness criterion on `popescuSepSet`.

## Source correspondence

- Source file: `Large_triangles.tex` (`arXiv:2605.13147v1`),
  Section 3, Example 3.2 (lines 288–325), Abstract (lines 81–83), Introduction (line 98), and
  Conclusions (lines 328–330).
- Carrier space and completeness (lines 289–291): `popescuTailSet`, `popescuSepSet`,
  `one_le_abs_sub_of_mem_popescuTailSet`, `isClosed_popescuTailSet`, `isClosed_popescuSepSet`,
  `instCompleteSpacePopescuSepSet`, `three_le_card_popescuSepSet`.
- Piecewise self-map definition (line 289): `popescuSepMap`, `coe_popescuSepMap_of_mem_Icc`,
  `coe_popescuSepMap_four_mul`, `coe_popescuSepMap_four_mul_add_one`, `coe_popescuSepMap_mem_Ico`.
- Example 3.2, Item 1 (lines 294–296): `dist_fourMulAddOne_fourMul`,
  `dist_popescuSepMap_fourMulAddOne_fourMul`, `not_isLargeContraction_popescuSepMap`.
- Example 3.2, Item 2 (lines 298–300): `trianglePerimeter_popescuSepMap_eps_div`,
  `tendsto_ratio_popescuSepMap_nhds_zero`, `not_isTrianglePerimeterContraction_popescuSepMap`.
- Example 3.2, Item 3 (lines 302–322): `popescuSepDelta`,
  `ratio_popescuSepMap_eq_of_lt_le_one`, `ratio_popescuSepMap_lt_of_le_one_eq_four_mul`,
  `ratio_popescuSepMap_lt_of_le_one_eq_four_mul_add_one`,
  `ratio_popescuSepMap_lt_of_le_one_mem_tail`, `ratio_popescuSepMap_lt_of_mem_tail`,
  `trianglePerimeter_popescuSepMap_le_delta`, `isLargeTrianglePerimeterContraction_popescuSepMap`.
- Strict broadness synthesis (lines 82, 98, 291, 329):
  `exists_complete_largeTrianglePerimeter_not_large_not_petrov`.
- Dynamics and non-vacuity on $X$ for Theorem 3.1 and Remark 3.1:
  `isFixedPt_popescuSepMap_iff`, `fixedPoints_popescuSepMap`,
  `minimalPeriod_ne_two_popescuSepMap`, `coe_iterate_popescuSepMap_one`,
  `bounded_orbit_popescuSepMap_one`, `tendsto_iterate_popescuSepMap_one`,
  `iterate_popescuSepMap_one_ne_zero`, `popescuSepMap_exists_isFixedPt_and_ncard_le_two`,
  `popescuSepMap_existsUnique_isFixedPt`.

## Formalization Notes

- **Displayed relational symbols in Example 3.2, Item 3 (`arXiv:2605.13147v1`, lines 306, 310, 314,
  317)**: After observing $d(Tx, Ty) < 1$, $d(Ty, Tz) < 1$, and $d(Tx, Tz) < 1$ (so
  $P(Tx, Ty, Tz) < 3$, and in lines 313 and 316 also $P(x, y, z) \ge 8$), the four displayed chains
  print `=` in place of `<` before $\frac{3}{8n - 2x}$, $\frac{3}{8n + 2 - 2x}$, and $\frac{3}{8}$.
  Because $T(X) \subseteq [0, 1)$, every image perimeter in fact satisfies $P(Tx, Ty, Tz) < 2 < 3$,
  so the ratios are strictly less than the displayed fractions and hence satisfy the stated upper
  bounds $\le 1 / 2$ and $< 1 / 2$; see `ratio_popescuSepMap_lt_of_le_one_eq_four_mul`,
  `ratio_popescuSepMap_lt_of_le_one_eq_four_mul_add_one`,
  `ratio_popescuSepMap_lt_of_le_one_mem_tail`, and `ratio_popescuSepMap_lt_of_mem_tail`.
-/

@[expose] public section

namespace Papers.arxiv_2605_13147

open Set Filter Function
open scoped Topology

/-! ### Carrier space $X = [0, 1] \cup \{4n, 4n + 1 : n \ge 1\}$ and completeness -/

/-- Discrete tail subset $\{4n, 4n + 1 : n \in \mathbb{N},\; n \ge 1\} \subseteq \mathbb{R}$. -/
def popescuTailSet : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (x = 4 * (n : ℝ) ∨ x = 4 * (n : ℝ) + 1)}

/-- Explicit definitional formula for `popescuTailSet`. -/
lemma popescuTailSet_def :
    popescuTailSet = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (x = 4 * (n : ℝ) ∨ x = 4 * (n : ℝ) + 1)} :=
  rfl

@[simp, grind =]
lemma mem_popescuTailSet_iff {x : ℝ} :
    x ∈ popescuTailSet ↔ ∃ n : ℕ, 1 ≤ n ∧ (x = 4 * (n : ℝ) ∨ x = 4 * (n : ℝ) + 1) :=
  Iff.rfl

/-- Separating metric subset $X = [0, 1] \cup \{4n, 4n + 1 : n \ge 1\} \subseteq \mathbb{R}$,
equipped as a subtype with the Euclidean distance $d(x, y) = |x - y|$. -/
def popescuSepSet : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∪ popescuTailSet

/-- Explicit definitional formula for `popescuSepSet`. -/
lemma popescuSepSet_def : popescuSepSet = Set.Icc (0 : ℝ) 1 ∪ popescuTailSet :=
  rfl

@[simp, grind =]
lemma mem_popescuSepSet_iff {x : ℝ} :
    x ∈ popescuSepSet ↔ x ∈ Set.Icc (0 : ℝ) 1 ∨ x ∈ popescuTailSet :=
  Iff.rfl

/-- Every multiple $4n$ with $n \ge 1$ belongs to `popescuTailSet`. -/
theorem four_mul_mem_popescuTailSet {n : ℕ} (hn : 1 ≤ n) : (4 * (n : ℝ)) ∈ popescuTailSet :=
  ⟨n, hn, Or.inl rfl⟩

/-- Every shifted multiple $4n + 1$ with $n \ge 1$ belongs to `popescuTailSet`. -/
theorem four_mul_add_one_mem_popescuTailSet {n : ℕ} (hn : 1 ≤ n) :
    (4 * (n : ℝ) + 1) ∈ popescuTailSet :=
  ⟨n, hn, Or.inr rfl⟩

/-- Every element of `popescuTailSet` is at least $4$. -/
theorem four_le_of_mem_popescuTailSet {x : ℝ} (hx : x ∈ popescuTailSet) : 4 ≤ x := by
  obtain ⟨n, hn, rfl | rfl⟩ := hx
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-- No element of `popescuTailSet` belongs to $[0, 1]$. -/
theorem not_mem_Icc_of_mem_popescuTailSet {x : ℝ} (hx : x ∈ popescuTailSet) :
    x ∉ Set.Icc (0 : ℝ) 1 := by
  intro hIcc
  have h4 : 4 ≤ x := four_le_of_mem_popescuTailSet hx
  linarith [hIcc.2]

/-- The compact interval $[0, 1]$ and `popescuTailSet` are disjoint. -/
theorem disjoint_Icc_popescuTailSet : Disjoint (Set.Icc (0 : ℝ) 1) popescuTailSet :=
  Set.disjoint_left.mpr fun _ hIcc htail ↦ not_mem_Icc_of_mem_popescuTailSet htail hIcc

private lemma four_mul_ne_four_mul_add_one (n m : ℕ) : (4 * (n : ℝ)) ≠ 4 * (m : ℝ) + 1 := by
  intro h
  have hZ : ((4 * (n : ℤ) : ℤ) : ℝ) = ((4 * (m : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    exact h
  have hZ' : (4 * (n : ℤ) : ℤ) = 4 * (m : ℤ) + 1 := Int.cast_injective hZ
  omega

private lemma four_mul_add_one_inj {n m : ℕ} (h : (4 * (n : ℝ) + 1) = 4 * (m : ℝ) + 1) :
    n = m := by
  have hR : (n : ℝ) = (m : ℝ) := by linarith
  exact Nat.cast_injective hR

private lemma exists_nat_eq_of_mem_popescuTailSet {x : ℝ} (hx : x ∈ popescuTailSet) :
    ∃ k : ℕ, 4 ≤ k ∧ (k % 4 = 0 ∨ k % 4 = 1) ∧ x = (k : ℝ) := by
  obtain ⟨n, hn, rfl | rfl⟩ := hx
  · refine ⟨4 * n, by omega, Or.inl (by omega), ?_⟩
    push_cast
    ring
  · refine ⟨4 * n + 1, by omega, Or.inr (by omega), ?_⟩
    push_cast
    ring

/-- Distinct elements of `popescuTailSet` are separated by distance at least $1$. -/
theorem one_le_abs_sub_of_mem_popescuTailSet {x y : ℝ} (hx : x ∈ popescuTailSet)
    (hy : y ∈ popescuTailSet) (hxy : x ≠ y) : 1 ≤ |x - y| := by
  obtain ⟨kx, _, _, rfl⟩ := exists_nat_eq_of_mem_popescuTailSet hx
  obtain ⟨ky, _, _, rfl⟩ := exists_nat_eq_of_mem_popescuTailSet hy
  rcases lt_or_gt_of_ne (fun h : kx = ky ↦ hxy (by rw [h])) with hlt | hgt
  · have hle : ((kx + 1 : ℕ) : ℝ) ≤ (ky : ℝ) := by exact_mod_cast hlt
    push_cast at hle
    rw [abs_of_neg (by linarith)]
    linarith
  · have hle : ((ky + 1 : ℕ) : ℝ) ≤ (kx : ℝ) := by exact_mod_cast hgt
    push_cast at hle
    rw [abs_of_pos (by linarith)]
    linarith

/-- The discrete tail `popescuTailSet` is closed in $\mathbb{R}$. -/
theorem isClosed_popescuTailSet : IsClosed popescuTailSet := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num)
  by_cases hxy : x = y
  · exact hxy ▸ hy
  · let r : ℝ := min (1 / 2) (dist x y)
    have hr : 0 < r := lt_min (by norm_num) (dist_pos.mpr hxy)
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp hx r hr
    have hzy : z ≠ y := by
      rintro rfl
      exact lt_irrefl _ (hzx.trans_le (min_le_right _ _))
    have hzx_half : dist x z < 1 / 2 := hzx.trans_le (min_le_left _ _)
    have hlt : |y - z| < 1 := by
      rw [← Real.dist_eq]
      calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ = dist x y + dist x z := by rw [dist_comm y x]
        _ < 1 / 2 + 1 / 2 := add_lt_add hyx hzx_half
        _ = 1 := by norm_num
    have hge : 1 ≤ |y - z| := one_le_abs_sub_of_mem_popescuTailSet hy hz hzy.symm
    linarith

/-- The separating subset `popescuSepSet` is closed in $\mathbb{R}$. -/
theorem isClosed_popescuSepSet : IsClosed popescuSepSet :=
  isClosed_Icc.union isClosed_popescuTailSet

/-- As a closed subspace of $\mathbb{R}$, `popescuSepSet` is a complete metric space. -/
instance instCompleteSpacePopescuSepSet : CompleteSpace popescuSepSet :=
  isClosed_popescuSepSet.completeSpace_coe

/-- Every point of `popescuSepSet` has nonnegative underlying real coordinate. -/
theorem coe_popescuSepSet_nonneg (x : popescuSepSet) : 0 ≤ (x : ℝ) := by
  rcases x.2 with hIcc | htail
  · exact hIcc.1
  · linarith [four_le_of_mem_popescuTailSet htail]

/-- A point of `popescuSepSet` lies in $[0, 1]$ if and only if its real coordinate is at most
$1$. -/
theorem coe_mem_Icc_iff_le_one {x : popescuSepSet} :
    (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 ↔ (x : ℝ) ≤ 1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨coe_popescuSepSet_nonneg x, h⟩⟩

/-- A point of `popescuSepSet` lies in `popescuTailSet` if and only if its real coordinate exceeds
$1$. -/
theorem coe_mem_popescuTailSet_iff_one_lt {x : popescuSepSet} :
    (x : ℝ) ∈ popescuTailSet ↔ 1 < (x : ℝ) := by
  constructor
  · intro htail
    linarith [four_le_of_mem_popescuTailSet htail]
  · intro hgt
    rcases x.2 with hIcc | htail
    · linarith [hIcc.2]
    · exact htail

/-- The point $0 \in X$ inside `popescuSepSet`. -/
def zeroPopescuSepPt : popescuSepSet :=
  ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩

/-- Explicit definitional formula for `zeroPopescuSepPt`. -/
lemma zeroPopescuSepPt_def :
    zeroPopescuSepPt = ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩ :=
  rfl

@[simp, grind =]
lemma coe_zeroPopescuSepPt : (zeroPopescuSepPt : ℝ) = 0 :=
  rfl

/-- The point $1 \in X$ inside `popescuSepSet`. -/
def onePopescuSepPt : popescuSepSet :=
  ⟨1, Or.inl ⟨by norm_num, by norm_num⟩⟩

/-- Explicit definitional formula for `onePopescuSepPt`. -/
lemma onePopescuSepPt_def :
    onePopescuSepPt = ⟨1, Or.inl ⟨by norm_num, by norm_num⟩⟩ :=
  rfl

@[simp, grind =]
lemma coe_onePopescuSepPt : (onePopescuSepPt : ℝ) = 1 :=
  rfl

/-- Inclusion of a point $t \in [0, 1]$ into `popescuSepSet`. -/
def iccPopescuSepPt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : popescuSepSet :=
  ⟨t, Or.inl ht⟩

/-- Explicit definitional formula for `iccPopescuSepPt`. -/
lemma iccPopescuSepPt_def (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iccPopescuSepPt t ht = ⟨t, Or.inl ht⟩ :=
  rfl

@[simp, grind =]
lemma coe_iccPopescuSepPt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (iccPopescuSepPt t ht : ℝ) = t :=
  rfl

/-- The tail point $4n \in X$ ($n \ge 1$) inside `popescuSepSet`. -/
def fourMulPopescuSepPt (n : ℕ) (hn : 1 ≤ n) : popescuSepSet :=
  ⟨4 * (n : ℝ), Or.inr (four_mul_mem_popescuTailSet hn)⟩

/-- Explicit definitional formula for `fourMulPopescuSepPt`. -/
lemma fourMulPopescuSepPt_def (n : ℕ) (hn : 1 ≤ n) :
    fourMulPopescuSepPt n hn = ⟨4 * (n : ℝ), Or.inr (four_mul_mem_popescuTailSet hn)⟩ :=
  rfl

@[simp, grind =]
lemma coe_fourMulPopescuSepPt (n : ℕ) (hn : 1 ≤ n) :
    (fourMulPopescuSepPt n hn : ℝ) = 4 * (n : ℝ) :=
  rfl

/-- The tail point $4n + 1 \in X$ ($n \ge 1$) inside `popescuSepSet`. -/
def fourMulAddOnePopescuSepPt (n : ℕ) (hn : 1 ≤ n) : popescuSepSet :=
  ⟨4 * (n : ℝ) + 1, Or.inr (four_mul_add_one_mem_popescuTailSet hn)⟩

/-- Explicit definitional formula for `fourMulAddOnePopescuSepPt`. -/
lemma fourMulAddOnePopescuSepPt_def (n : ℕ) (hn : 1 ≤ n) :
    fourMulAddOnePopescuSepPt n hn =
      ⟨4 * (n : ℝ) + 1, Or.inr (four_mul_add_one_mem_popescuTailSet hn)⟩ :=
  rfl

@[simp, grind =]
lemma coe_fourMulAddOnePopescuSepPt (n : ℕ) (hn : 1 ≤ n) :
    (fourMulAddOnePopescuSepPt n hn : ℝ) = 4 * (n : ℝ) + 1 :=
  rfl

/-- The separating space `popescuSepSet` contains at least three distinct points
(`3 ≤ ENat.card popescuSepSet`). -/
theorem three_le_card_popescuSepSet : 3 ≤ ENat.card popescuSepSet := by
  refine exists_three_pairwise_ne_of_three_le_card.mpr
    ⟨zeroPopescuSepPt, onePopescuSepPt, fourMulPopescuSepPt 1 le_rfl, ?_, ?_, ?_⟩ <;>
    (intro h; apply Subtype.ext_iff.mp at h; norm_num at h)

/-! ### Piecewise self-map $T : X \to X$ and image bounds -/

/-- Piecewise self-mapping $T : X \to X$ on `popescuSepSet` defined by $T(x) = x / (x + 1)$ for
$x \in [0, 1]$, $T(4n) = 0$ for $n \ge 1$, and $T(4n + 1) = 1 - 1 / n$ for $n \ge 1$. -/
noncomputable def popescuSepMap (x : popescuSepSet) : popescuSepSet :=
  if hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 then
    ⟨(x : ℝ) / ((x : ℝ) + 1), by
      have hx₀ : 0 ≤ (x : ℝ) := hx.1
      exact Or.inl ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
  else if (x : ℝ) = 4 * ((x.2.resolve_left hx).choose : ℝ) then
    zeroPopescuSepPt
  else
    ⟨1 - 1 / ((x.2.resolve_left hx).choose : ℝ), by
      have hn : (1 : ℝ) ≤ ((x.2.resolve_left hx).choose : ℝ) := by
        exact_mod_cast (x.2.resolve_left hx).choose_spec.1
      have hle : 1 / ((x.2.resolve_left hx).choose : ℝ) ≤ 1 :=
        div_le_one_of_le₀ hn (by positivity)
      have hpos : 0 < 1 / ((x.2.resolve_left hx).choose : ℝ) := by positivity
      exact Or.inl ⟨by linarith, by linarith⟩⟩

/-- Explicit definitional formula for `popescuSepMap`. -/
lemma popescuSepMap_def (x : popescuSepSet) :
    popescuSepMap x =
      if hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 then
        ⟨(x : ℝ) / ((x : ℝ) + 1), by
          have hx₀ : 0 ≤ (x : ℝ) := hx.1
          exact Or.inl ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
      else if (x : ℝ) = 4 * ((x.2.resolve_left hx).choose : ℝ) then
        zeroPopescuSepPt
      else
        ⟨1 - 1 / ((x.2.resolve_left hx).choose : ℝ), by
          have hn : (1 : ℝ) ≤ ((x.2.resolve_left hx).choose : ℝ) := by
            exact_mod_cast (x.2.resolve_left hx).choose_spec.1
          have hle : 1 / ((x.2.resolve_left hx).choose : ℝ) ≤ 1 :=
            div_le_one_of_le₀ hn (by positivity)
          have hpos : 0 < 1 / ((x.2.resolve_left hx).choose : ℝ) := by positivity
          exact Or.inl ⟨by linarith, by linarith⟩⟩ :=
  rfl

/-- On $[0, 1]$, `popescuSepMap` evaluates to $x / (x + 1)$. -/
theorem coe_popescuSepMap_of_mem_Icc {x : popescuSepSet} (hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    (popescuSepMap x : ℝ) = (x : ℝ) / ((x : ℝ) + 1) := by
  rw [popescuSepMap_def, dite_eq_left hx]

/-- Whenever $(x : \mathbb{R}) \le 1$, `popescuSepMap x` has real value $x / (x + 1)$. -/
theorem coe_popescuSepMap_of_le_one {x : popescuSepSet} (hx : (x : ℝ) ≤ 1) :
    (popescuSepMap x : ℝ) = (x : ℝ) / ((x : ℝ) + 1) :=
  coe_popescuSepMap_of_mem_Icc (coe_mem_Icc_iff_le_one.mpr hx)

@[simp, grind =]
lemma coe_popescuSepMap_iccPopescuSepPt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (popescuSepMap (iccPopescuSepPt t ht) : ℝ) = t / (t + 1) :=
  coe_popescuSepMap_of_mem_Icc ht

@[simp, grind =]
lemma popescuSepMap_zeroPopescuSepPt : popescuSepMap zeroPopescuSepPt = zeroPopescuSepPt := by
  apply Subtype.ext
  rw [coe_popescuSepMap_of_le_one (by norm_num)]
  norm_num

/-- At any point $x \in X$ with $(x : \mathbb{R}) = 4n$ ($n \ge 1$), `popescuSepMap x` equals
$0$. -/
theorem coe_popescuSepMap_of_eq_four_mul {x : popescuSepSet} {n : ℕ} (hn : 1 ≤ n)
    (hx : (x : ℝ) = 4 * (n : ℝ)) : (popescuSepMap x : ℝ) = 0 := by
  have hnotIcc : (x : ℝ) ∉ Set.Icc (0 : ℝ) 1 := by
    rw [hx]
    exact not_mem_Icc_of_mem_popescuTailSet (four_mul_mem_popescuTailSet hn)
  rw [popescuSepMap_def, dite_eq_right hnotIcc]
  split_ifs with hmul
  · rfl
  · exfalso
    rcases (x.2.resolve_left hnotIcc).choose_spec.2 with h1 | h2
    · exact hmul h1
    · exact four_mul_ne_four_mul_add_one n (x.2.resolve_left hnotIcc).choose (hx.symm.trans h2)

@[simp, grind =]
lemma popescuSepMap_fourMulPopescuSepPt (n : ℕ) (hn : 1 ≤ n) :
    popescuSepMap (fourMulPopescuSepPt n hn) = zeroPopescuSepPt := by
  apply Subtype.ext
  exact coe_popescuSepMap_of_eq_four_mul hn rfl

/-- Evaluation of `popescuSepMap` at $4n$ ($n \ge 1$) on underlying real coordinates. -/
theorem coe_popescuSepMap_four_mul (n : ℕ) (hn : 1 ≤ n) :
    (popescuSepMap (fourMulPopescuSepPt n hn) : ℝ) = 0 :=
  coe_popescuSepMap_of_eq_four_mul hn rfl

/-- At any point $x \in X$ with $(x : \mathbb{R}) = 4n + 1$ ($n \ge 1$), `popescuSepMap x` equals
$1 - 1 / n$. -/
theorem coe_popescuSepMap_of_eq_four_mul_add_one {x : popescuSepSet} {n : ℕ} (hn : 1 ≤ n)
    (hx : (x : ℝ) = 4 * (n : ℝ) + 1) : (popescuSepMap x : ℝ) = 1 - 1 / (n : ℝ) := by
  have hnotIcc : (x : ℝ) ∉ Set.Icc (0 : ℝ) 1 := by
    rw [hx]
    exact not_mem_Icc_of_mem_popescuTailSet (four_mul_add_one_mem_popescuTailSet hn)
  rw [popescuSepMap_def, dite_eq_right hnotIcc]
  split_ifs with hmul
  · exfalso
    exact four_mul_ne_four_mul_add_one (x.2.resolve_left hnotIcc).choose n (hmul.symm.trans hx)
  · rcases (x.2.resolve_left hnotIcc).choose_spec.2 with h1 | h2
    · exact absurd h1 hmul
    · have hmn : (x.2.resolve_left hnotIcc).choose = n := four_mul_add_one_inj (h2.symm.trans hx)
      change 1 - 1 / ((x.2.resolve_left hnotIcc).choose : ℝ) = 1 - 1 / (n : ℝ)
      rw [hmn]

/-- Evaluation of `popescuSepMap` at $4n + 1$ ($n \ge 1$) on underlying real coordinates. -/
@[simp, grind =]
theorem coe_popescuSepMap_four_mul_add_one (n : ℕ) (hn : 1 ≤ n) :
    (popescuSepMap (fourMulAddOnePopescuSepPt n hn) : ℝ) = 1 - 1 / (n : ℝ) :=
  coe_popescuSepMap_of_eq_four_mul_add_one hn rfl

/-- Every image $T(x)$ under `popescuSepMap` lies in the half-open interval $[0, 1)$. -/
theorem coe_popescuSepMap_mem_Ico (x : popescuSepSet) :
    (popescuSepMap x : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
  rcases x.2 with hIcc | htail
  · rw [coe_popescuSepMap_of_mem_Icc hIcc]
    have hx₀ : 0 ≤ (x : ℝ) := hIcc.1
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  · obtain ⟨n, hn, hx_eq | hx_eq⟩ := htail
    · rw [coe_popescuSepMap_of_eq_four_mul hn hx_eq]
      exact ⟨le_rfl, zero_lt_one⟩
    · rw [coe_popescuSepMap_of_eq_four_mul_add_one hn hx_eq]
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hle : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hnR (by positivity)
      have hpos : 0 < 1 / (n : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩

/-- Every pair of image points under `popescuSepMap` lies at strict distance $< 1$. -/
theorem dist_popescuSepMap_lt_one (x y : popescuSepSet) :
    dist (popescuSepMap x) (popescuSepMap y) < 1 := by
  have hx : (popescuSepMap x : ℝ) ∈ Set.Ico (0 : ℝ) 1 := coe_popescuSepMap_mem_Ico x
  have hy : (popescuSepMap y : ℝ) ∈ Set.Ico (0 : ℝ) 1 := coe_popescuSepMap_mem_Ico y
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- The image triangle perimeter $p(Tx, Ty, Tz)$ under `popescuSepMap` is strictly less than $2$ for
every triple $x, y, z \in X$, since $Tx, Ty, Tz \in [0, 1)$. -/
theorem trianglePerimeter_popescuSepMap_lt_two (x y z : popescuSepSet) :
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) < 2 := by
  have hx : (popescuSepMap x : ℝ) ∈ Set.Ico (0 : ℝ) 1 := coe_popescuSepMap_mem_Ico x
  have hy : (popescuSepMap y : ℝ) ∈ Set.Ico (0 : ℝ) 1 := coe_popescuSepMap_mem_Ico y
  have hz : (popescuSepMap z : ℝ) ∈ Set.Ico (0 : ℝ) 1 := coe_popescuSepMap_mem_Ico z
  let hi : ℝ := max (popescuSepMap x : ℝ) (max (popescuSepMap y : ℝ) (popescuSepMap z : ℝ))
  let lo : ℝ := min (popescuSepMap x : ℝ) (min (popescuSepMap y : ℝ) (popescuSepMap z : ℝ))
  have hhi_lt : hi < 1 := max_lt hx.2 (max_lt hy.2 hz.2)
  have hlo_nonneg : 0 ≤ lo := le_min hx.1 (le_min hy.1 hz.1)
  have hxh : (popescuSepMap x : ℝ) ≤ hi := le_max_left _ _
  have hyh : (popescuSepMap y : ℝ) ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
  have hzh : (popescuSepMap z : ℝ) ≤ hi := (le_max_right _ _).trans (le_max_right _ _)
  have hxl : lo ≤ (popescuSepMap x : ℝ) := min_le_left _ _
  have hyl : lo ≤ (popescuSepMap y : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hzl : lo ≤ (popescuSepMap z : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  rw [trianglePerimeter_def, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases le_total (popescuSepMap x : ℝ) (popescuSepMap y : ℝ) with hxy | hyx <;>
    rcases le_total (popescuSepMap y : ℝ) (popescuSepMap z : ℝ) with hyz | hzy <;>
    rcases le_total (popescuSepMap x : ℝ) (popescuSepMap z : ℝ) with hxz | hzx
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- The image triangle perimeter $p(Tx, Ty, Tz)$ under `popescuSepMap` is strictly less than $3$ for
every triple $x, y, z \in X$. -/
theorem trianglePerimeter_popescuSepMap_lt_three (x y z : popescuSepSet) :
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) < 3 :=
  (trianglePerimeter_popescuSepMap_lt_two x y z).trans (by norm_num)

/-! ### Refutation of Burton's large contraction and Petrov's uniform perimeter contraction -/

/-- Distance $d(4n + 1, 4n) = 1$ between adjacent tail points in `popescuSepSet`. -/
theorem dist_fourMulAddOne_fourMul (n : ℕ) (hn : 1 ≤ n) :
    dist (fourMulAddOnePopescuSepPt n hn) (fourMulPopescuSepPt n hn) = 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, coe_fourMulAddOnePopescuSepPt, coe_fourMulPopescuSepPt]
  norm_num

/-- Image distance $d(T(4n + 1), T(4n)) = 1 - 1 / n$ for $n \ge 1$. -/
theorem dist_popescuSepMap_fourMulAddOne_fourMul (n : ℕ) (hn : 1 ≤ n) :
    dist (popescuSepMap (fourMulAddOnePopescuSepPt n hn))
      (popescuSepMap (fourMulPopescuSepPt n hn)) = 1 - 1 / (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hnR (by positivity)
  rw [Subtype.dist_eq, Real.dist_eq, coe_popescuSepMap_four_mul_add_one,
    popescuSepMap_fourMulPopescuSepPt, coe_zeroPopescuSepPt, sub_zero, abs_of_nonneg (by linarith)]

/-- `popescuSepMap` is not a Burton large contraction, since $d(4n + 1, 4n) = 1$ while
$d(T(4n + 1), T(4n)) = 1 - 1 / n \to 1$ as $n \to \infty$. -/
theorem not_isLargeContraction_popescuSepMap : ¬ IsLargeContraction popescuSepMap := by
  intro hT
  obtain ⟨δ, _, hδ₁, hbound⟩ := hT.exists_delta (by norm_num : (0 : ℝ) < 1)
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ₁
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - δ))
  let n : ℕ := max k 1
  have hn₁ : 1 ≤ n := le_max_right k 1
  have hn_gt : 1 / (1 - δ) < (n : ℝ) :=
    hk.trans_le (by exact_mod_cast le_max_left k 1)
  have hn_pos : 0 < (n : ℝ) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁
    linarith
  have hd : (1 : ℝ) ≤ dist (fourMulAddOnePopescuSepPt n hn₁) (fourMulPopescuSepPt n hn₁) := by
    rw [dist_fourMulAddOne_fourMul]
  have hle : 1 - 1 / (n : ℝ) ≤ δ * 1 := by
    rw [← dist_popescuSepMap_fourMulAddOne_fourMul n hn₁,
      ← dist_fourMulAddOne_fourMul n hn₁]
    exact hbound hd
  have hinv_lt : 1 / (n : ℝ) < 1 - δ := (div_lt_iff₀ h1mδ).mp hn_gt |> fun h ↦ by
    exact (div_lt_iff₀ hn_pos).mpr (by linarith)
  linarith

private lemma trianglePerimeter_of_le {x y z : popescuSepSet}
    (hxy : (x : ℝ) ≤ (y : ℝ)) (hyz : (y : ℝ) ≤ (z : ℝ)) :
    trianglePerimeter x y z = 2 * ((z : ℝ) - (x : ℝ)) := by
  rw [trianglePerimeter_def, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

private lemma max_dist_of_le {x y z : popescuSepSet}
    (hxy : (x : ℝ) ≤ (y : ℝ)) (hyz : (y : ℝ) ≤ (z : ℝ)) :
    max (dist x y) (max (dist y z) (dist x z)) = (z : ℝ) - (x : ℝ) := by
  have h1 : dist x y = (y : ℝ) - (x : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
    ring
  have h2 : dist y z = (z : ℝ) - (y : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
    ring
  have h3 : dist x z = (z : ℝ) - (x : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
    ring
  have h23 : max ((z : ℝ) - (y : ℝ)) ((z : ℝ) - (x : ℝ)) = (z : ℝ) - (x : ℝ) :=
    max_eq_right (by linarith)
  rw [h1, h2, h3, h23, max_eq_right (by linarith)]

private lemma div_add_one_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (a + 1) ≤ b / (b + 1) := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  rw [div_le_div_iff₀ ha1 hb1]
  nlinarith

private lemma trianglePerimeter_popescuSepMap_eq_of_le_one {x y z : popescuSepSet}
    (hxy : (x : ℝ) ≤ (y : ℝ)) (hyz : (y : ℝ) ≤ (z : ℝ)) (hz : (z : ℝ) ≤ 1) :
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) =
      trianglePerimeter x y z / (((x : ℝ) + 1) * ((z : ℝ) + 1)) := by
  have hx₀ : 0 ≤ (x : ℝ) := coe_popescuSepSet_nonneg x
  have hx1 : (x : ℝ) ≤ 1 := (hxy.trans hyz).trans hz
  have hy1 : (y : ℝ) ≤ 1 := hyz.trans hz
  have hTx : (popescuSepMap x : ℝ) = (x : ℝ) / ((x : ℝ) + 1) := coe_popescuSepMap_of_le_one hx1
  have hTy : (popescuSepMap y : ℝ) = (y : ℝ) / ((y : ℝ) + 1) := coe_popescuSepMap_of_le_one hy1
  have hTz : (popescuSepMap z : ℝ) = (z : ℝ) / ((z : ℝ) + 1) := coe_popescuSepMap_of_le_one hz
  have hTxy : (popescuSepMap x : ℝ) ≤ (popescuSepMap y : ℝ) := by
    rw [hTx, hTy]
    exact div_add_one_mono hx₀ hxy
  have hTyz : (popescuSepMap y : ℝ) ≤ (popescuSepMap z : ℝ) := by
    rw [hTy, hTz]
    exact div_add_one_mono (hx₀.trans hxy) hyz
  have hx_pos : 0 < (x : ℝ) + 1 := by linarith
  have hz_pos : 0 < (z : ℝ) + 1 := by linarith
  rw [trianglePerimeter_of_le hTxy hTyz, trianglePerimeter_of_le hxy hyz, hTx, hTz]
  field_simp
  ring

/-- Exact perimeter ratio
$p(Tx, Ty, Tz) / p(x, y, z) = \frac{1}{(\varepsilon + 1)(3\varepsilon + 1)}$ along the collinear
family $x = \varepsilon$, $y = 2\varepsilon$, $z = 3\varepsilon$ for
$0 < \varepsilon \le 1 / 3$. -/
theorem trianglePerimeter_popescuSepMap_eps_div {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : 3 * ε ≤ 1) :
    let x := iccPopescuSepPt ε ⟨hε₀.le, by linarith⟩
    let y := iccPopescuSepPt (2 * ε) ⟨by linarith, by linarith⟩
    let z := iccPopescuSepPt (3 * ε) ⟨by linarith, hε₁⟩
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
        trianglePerimeter x y z =
      1 / ((ε + 1) * (3 * ε + 1)) := by
  intro x y z
  have hx_val : (x : ℝ) = ε := rfl
  have hy_val : (y : ℝ) = 2 * ε := rfl
  have hz_val : (z : ℝ) = 3 * ε := rfl
  have hxy : (x : ℝ) ≤ (y : ℝ) := by linarith
  have hyz : (y : ℝ) ≤ (z : ℝ) := by linarith
  have hz : (z : ℝ) ≤ 1 := by linarith
  have hP_pos : 0 < trianglePerimeter x y z := by
    rw [trianglePerimeter_of_le hxy hyz]
    linarith
  have hP_ne : trianglePerimeter x y z ≠ 0 := hP_pos.ne'
  rw [trianglePerimeter_popescuSepMap_eq_of_le_one hxy hyz hz, hx_val, hz_val]
  field_simp

/-- As $\varepsilon \to 0$, the perimeter contraction ratio
$\frac{1}{(\varepsilon + 1)(3\varepsilon + 1)}$ converges to $1$. -/
theorem tendsto_ratio_popescuSepMap_nhds_zero :
    Tendsto (fun ε : ℝ ↦ 1 / ((ε + 1) * (3 * ε + 1))) (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ 1 / ((ε + 1) * (3 * ε + 1))) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
    exact (continuousAt_id.add continuousAt_const).mul
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
  simpa using hcont.tendsto

/-- `popescuSepMap` is not a Petrov uniform triangle-perimeter contraction, since its perimeter
ratio on $(\varepsilon, 2\varepsilon, 3\varepsilon)$ approaches $1$ as $\varepsilon \to 0^+$. -/
theorem not_isTrianglePerimeterContraction_popescuSepMap :
    ¬ IsTrianglePerimeterContraction popescuSepMap := by
  intro hT
  obtain ⟨α, hα⟩ := isTrianglePerimeterContraction_iff.mp hT
  have hα₀ : 0 ≤ α := hα.alpha_nonneg
  have hα₁ : α < 1 := hα.alpha_lt_one
  let ε : ℝ := (1 - α) / 6
  have hε₀ : 0 < ε := by dsimp [ε]; linarith
  have hε₁ : 3 * ε ≤ 1 := by dsimp [ε]; linarith
  let x : popescuSepSet := iccPopescuSepPt ε ⟨hε₀.le, by linarith⟩
  let y : popescuSepSet := iccPopescuSepPt (2 * ε) ⟨by linarith, by linarith⟩
  let z : popescuSepSet := iccPopescuSepPt (3 * ε) ⟨by linarith, hε₁⟩
  have hxy : x ≠ y := fun h ↦ by
    have hv : ε = 2 * ε := Subtype.ext_iff.mp h
    linarith
  have hyz : y ≠ z := fun h ↦ by
    have hv : 2 * ε = 3 * ε := Subtype.ext_iff.mp h
    linarith
  have hxz : x ≠ z := fun h ↦ by
    have hv : ε = 3 * ε := Subtype.ext_iff.mp h
    linarith
  have hP_pos : 0 < trianglePerimeter x y z := trianglePerimeter_pos_of_ne_left hxy
  have hbound : trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) ≤
      α * trianglePerimeter x y z := hα.bound hxy hyz hxz
  have hdiv_le :
      trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
        trianglePerimeter x y z ≤ α :=
    (div_le_iff₀ hP_pos).mpr hbound
  rw [trianglePerimeter_popescuSepMap_eps_div hε₀ hε₁] at hdiv_le
  have hden_pos : 0 < (ε + 1) * (3 * ε + 1) := by positivity
  have hmul : 1 ≤ α * ((ε + 1) * (3 * ε + 1)) := (div_le_iff₀ hden_pos).mp hdiv_le
  have hq : (ε + 1) * (3 * ε + 1) ≤ 1 + 5 * ε := by nlinarith
  have hε_def : 6 * ε = 1 - α := by dsimp [ε]; ring
  nlinarith

/-! ### Contraction modulus $\delta(\varepsilon)$ and large triangle-perimeter contraction proof -/

/-- Piecewise perimeter contraction modulus for `popescuSepMap`:
$\delta(\varepsilon) = \frac{1}{1 + \varepsilon}$ when $\varepsilon \le 1$ and
$\delta(\varepsilon) = \frac{1}{2}$ when $\varepsilon > 1$. -/
noncomputable def popescuSepDelta (ε : ℝ) : ℝ :=
  if ε ≤ 1 then 1 / (1 + ε) else 1 / 2

/-- Explicit definitional formula for `popescuSepDelta`. -/
lemma popescuSepDelta_def (ε : ℝ) :
    popescuSepDelta ε = if ε ≤ 1 then 1 / (1 + ε) else 1 / 2 :=
  rfl

/-- Formula $\delta(\varepsilon) = 1 / (1 + \varepsilon)$ for $\varepsilon \le 1$. -/
theorem popescuSepDelta_of_le_one {ε : ℝ} (hε : ε ≤ 1) :
    popescuSepDelta ε = 1 / (1 + ε) := by
  rw [popescuSepDelta_def]
  split_ifs
  rfl

/-- Formula $\delta(\varepsilon) = 1 / 2$ for $\varepsilon > 1$. -/
theorem popescuSepDelta_of_one_lt {ε : ℝ} (hε : 1 < ε) :
    popescuSepDelta ε = 1 / 2 := by
  rw [popescuSepDelta_def]
  split_ifs with hle
  · linarith
  · rfl

/-- Positivity $0 < \delta(\varepsilon)$ for every $\varepsilon > 0$. -/
theorem popescuSepDelta_pos {ε : ℝ} (hε : 0 < ε) : 0 < popescuSepDelta ε := by
  rw [popescuSepDelta_def]
  split_ifs
  · positivity
  · norm_num

/-- Strict contraction bound $\delta(\varepsilon) < 1$ for every $\varepsilon > 0$. -/
theorem popescuSepDelta_lt_one {ε : ℝ} (hε : 0 < ε) : popescuSepDelta ε < 1 := by
  rw [popescuSepDelta_def]
  split_ifs
  · exact (div_lt_one (by linarith)).mpr (by linarith)
  · norm_num

/-- Uniform lower bound $1 / 2 \le \delta(\varepsilon)$ for every $\varepsilon > 0$. -/
theorem half_le_popescuSepDelta {ε : ℝ} (hε : 0 < ε) : 1 / 2 ≤ popescuSepDelta ε := by
  rw [popescuSepDelta_def]
  split_ifs with hle
  · exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  · exact le_rfl

/-- Ordered triple in $[0, 1]$ ($0 \le x < y < z \le 1$): exact perimeter ratio
$p(Tx, Ty, Tz) / p(x, y, z) = \frac{1}{(x + 1)(z + 1)}$. -/
theorem ratio_popescuSepMap_eq_of_lt_le_one {x y z : popescuSepSet}
    (hxy : (x : ℝ) < (y : ℝ)) (hyz : (y : ℝ) < (z : ℝ)) (hz : (z : ℝ) ≤ 1) :
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
        trianglePerimeter x y z =
      1 / (((x : ℝ) + 1) * ((z : ℝ) + 1)) := by
  have hP_pos : 0 < trianglePerimeter x y z := by
    rw [trianglePerimeter_of_le hxy.le hyz.le]
    linarith
  have hP_ne : trianglePerimeter x y z ≠ 0 := hP_pos.ne'
  rw [trianglePerimeter_popescuSepMap_eq_of_le_one hxy.le hyz.le hz]
  field_simp

/-- Ordered triple with $0 \le x < y \le 1$ and $z = 4n$ ($n \ge 1$):
$p(Tx, Ty, Tz) / p(x, y, z) < \frac{3}{8n - 2x} \le \frac{1}{2}$. -/
theorem ratio_popescuSepMap_lt_of_le_one_eq_four_mul {x y z : popescuSepSet} {n : ℕ}
    (hxy : (x : ℝ) < (y : ℝ)) (hy : (y : ℝ) ≤ 1) (hn : 1 ≤ n)
    (hz : (z : ℝ) = 4 * (n : ℝ)) :
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
        trianglePerimeter x y z <
      3 / (8 * (n : ℝ) - 2 * (x : ℝ)) ∧
    3 / (8 * (n : ℝ) - 2 * (x : ℝ)) ≤ 1 / 2 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx1 : (x : ℝ) ≤ 1 := hxy.le.trans hy
  have hyz : (y : ℝ) ≤ (z : ℝ) := by linarith
  have hP : trianglePerimeter x y z = 8 * (n : ℝ) - 2 * (x : ℝ) := by
    rw [trianglePerimeter_of_le hxy.le hyz, hz]
    ring
  have hden : 6 ≤ 8 * (n : ℝ) - 2 * (x : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · rw [hP]
    exact div_lt_div_of_pos_right (trianglePerimeter_popescuSepMap_lt_three x y z) (by linarith)
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-- Ordered triple with $0 \le x < y \le 1$ and $z = 4n + 1$ ($n \ge 1$):
$p(Tx, Ty, Tz) / p(x, y, z) < \frac{3}{8n + 2 - 2x} \le \frac{1}{2}$. -/
theorem ratio_popescuSepMap_lt_of_le_one_eq_four_mul_add_one {x y z : popescuSepSet} {n : ℕ}
    (hxy : (x : ℝ) < (y : ℝ)) (hy : (y : ℝ) ≤ 1) (hn : 1 ≤ n)
    (hz : (z : ℝ) = 4 * (n : ℝ) + 1) :
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
        trianglePerimeter x y z <
      3 / (8 * (n : ℝ) + 2 - 2 * (x : ℝ)) ∧
    3 / (8 * (n : ℝ) + 2 - 2 * (x : ℝ)) ≤ 1 / 2 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx1 : (x : ℝ) ≤ 1 := hxy.le.trans hy
  have hyz : (y : ℝ) ≤ (z : ℝ) := by linarith
  have hP : trianglePerimeter x y z = 8 * (n : ℝ) + 2 - 2 * (x : ℝ) := by
    rw [trianglePerimeter_of_le hxy.le hyz, hz]
    ring
  have hden : 8 ≤ 8 * (n : ℝ) + 2 - 2 * (x : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · rw [hP]
    exact div_lt_div_of_pos_right (trianglePerimeter_popescuSepMap_lt_three x y z) (by linarith)
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-- Ordered triple with $0 \le x \le 1$ and $y, z \in \{4n, 4n + 1 : n \ge 1\}$ ($y < z$):
$8 \le p(x, y, z)$ and $p(Tx, Ty, Tz) / p(x, y, z) < 3 / 8$. -/
theorem ratio_popescuSepMap_lt_of_le_one_mem_tail {x y z : popescuSepSet}
    (hx : (x : ℝ) ≤ 1) (hy : (y : ℝ) ∈ popescuTailSet) (hz : (z : ℝ) ∈ popescuTailSet)
    (hyz : (y : ℝ) < (z : ℝ)) :
    8 ≤ trianglePerimeter x y z ∧
      trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
        trianglePerimeter x y z < 3 / 8 := by
  have hy4 : 4 ≤ (y : ℝ) := four_le_of_mem_popescuTailSet hy
  have hz_sub_y : 1 ≤ |(z : ℝ) - (y : ℝ)| :=
    one_le_abs_sub_of_mem_popescuTailSet hz hy hyz.ne'
  rw [abs_of_pos (by linarith)] at hz_sub_y
  have hz5 : 5 ≤ (z : ℝ) := by linarith
  have hP : 8 ≤ trianglePerimeter x y z := by
    rw [trianglePerimeter_of_le (by linarith) hyz.le]
    linarith
  refine ⟨hP, ?_⟩
  calc trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
          trianglePerimeter x y z
      < 3 / trianglePerimeter x y z :=
        div_lt_div_of_pos_right (trianglePerimeter_popescuSepMap_lt_three x y z) (by linarith)
    _ ≤ 3 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP

private lemma four_le_sub_of_mem_popescuTailSet_lt {x y z : ℝ}
    (hx : x ∈ popescuTailSet) (hy : y ∈ popescuTailSet) (hz : z ∈ popescuTailSet)
    (hxy : x < y) (hyz : y < z) : 4 ≤ z - x := by
  obtain ⟨kx, _, hkx_mod, rfl⟩ := exists_nat_eq_of_mem_popescuTailSet hx
  obtain ⟨ky, _, hky_mod, rfl⟩ := exists_nat_eq_of_mem_popescuTailSet hy
  obtain ⟨kz, _, hkz_mod, rfl⟩ := exists_nat_eq_of_mem_popescuTailSet hz
  have hxy_nat : kx < ky := by exact_mod_cast hxy
  have hyz_nat : ky < kz := by exact_mod_cast hyz
  have hdiff_nat : kx + 4 ≤ kz := by omega
  have hdiff_real : ((kx + 4 : ℕ) : ℝ) ≤ (kz : ℝ) := by exact_mod_cast hdiff_nat
  push_cast at hdiff_real
  linarith

/-- Ordered triple in $\{4n, 4n + 1 : n \ge 1\}$ ($x < y < z$):
$8 \le p(x, y, z)$ and $p(Tx, Ty, Tz) / p(x, y, z) < 3 / 8$. -/
theorem ratio_popescuSepMap_lt_of_mem_tail {x y z : popescuSepSet}
    (hx : (x : ℝ) ∈ popescuTailSet) (hy : (y : ℝ) ∈ popescuTailSet)
    (hz : (z : ℝ) ∈ popescuTailSet) (hxy : (x : ℝ) < (y : ℝ)) (hyz : (y : ℝ) < (z : ℝ)) :
    8 ≤ trianglePerimeter x y z ∧
      trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
        trianglePerimeter x y z < 3 / 8 := by
  have h4 : 4 ≤ (z : ℝ) - (x : ℝ) :=
    four_le_sub_of_mem_popescuTailSet_lt hx hy hz hxy hyz
  have hP : 8 ≤ trianglePerimeter x y z := by
    rw [trianglePerimeter_of_le hxy.le hyz.le]
    linarith
  refine ⟨hP, ?_⟩
  calc trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) /
          trianglePerimeter x y z
      < 3 / trianglePerimeter x y z :=
        div_lt_div_of_pos_right (trianglePerimeter_popescuSepMap_lt_three x y z) (by linarith)
    _ ≤ 3 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP

private lemma max_dist_comm_left {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    max (dist y x) (max (dist x z) (dist y z)) = max (dist x y) (max (dist y z) (dist x z)) := by
  rw [dist_comm y x, max_comm (dist x z) (dist y z)]

private lemma max_dist_comm_right {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    max (dist x z) (max (dist z y) (dist x y)) = max (dist x y) (max (dist y z) (dist x z)) := by
  rw [dist_comm z y, max_comm (dist y z) (dist x y), max_left_comm, max_comm (dist x z) (dist y z)]

private lemma max_dist_comm_outer {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    max (dist z y) (max (dist y x) (dist z x)) = max (dist x y) (max (dist y z) (dist x z)) := by
  rw [dist_comm z y, dist_comm y x, dist_comm z x, max_left_comm]

private lemma max_dist_rotate {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    max (dist y z) (max (dist z x) (dist y x)) = max (dist x y) (max (dist y z) (dist x z)) := by
  rw [dist_comm z x, dist_comm y x, max_comm (dist x z) (dist x y), max_left_comm]

private lemma trianglePerimeter_popescuSepMap_le_delta_of_lt {ε : ℝ} (hε : 0 < ε)
    {x y z : popescuSepSet} (hxy : (x : ℝ) < (y : ℝ)) (hyz : (y : ℝ) < (z : ℝ))
    (hmax : ε ≤ max (dist x y) (max (dist y z) (dist x z))) :
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) ≤
      popescuSepDelta ε * trianglePerimeter x y z := by
  have hP_pos : 0 < trianglePerimeter x y z := by
    rw [trianglePerimeter_of_le hxy.le hyz.le]
    linarith
  by_cases hz1 : (z : ℝ) ≤ 1
  · have hx₀ : 0 ≤ (x : ℝ) := coe_popescuSepSet_nonneg x
    have hzx : ε ≤ (z : ℝ) - (x : ℝ) := by
      rwa [max_dist_of_le hxy.le hyz.le] at hmax
    have hε_le : ε ≤ 1 := by linarith
    have hden : 1 + ε ≤ ((x : ℝ) + 1) * ((z : ℝ) + 1) := by nlinarith
    rw [popescuSepDelta_of_le_one hε_le,
      trianglePerimeter_popescuSepMap_eq_of_le_one hxy.le hyz.le hz1]
    calc trianglePerimeter x y z / (((x : ℝ) + 1) * ((z : ℝ) + 1))
        ≤ trianglePerimeter x y z / (1 + ε) :=
          div_le_div_of_nonneg_left hP_pos.le (by linarith) hden
      _ = 1 / (1 + ε) * trianglePerimeter x y z := by ring
  · push Not at hz1
    have hz_tail : (z : ℝ) ∈ popescuTailSet := coe_mem_popescuTailSet_iff_one_lt.mpr hz1
    have hhalf_le : 1 / 2 ≤ popescuSepDelta ε := half_le_popescuSepDelta hε
    have hle_half :
        trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) ≤
          (1 / 2 : ℝ) * trianglePerimeter x y z := by
      by_cases hy1 : (y : ℝ) ≤ 1
      · obtain ⟨n, hn, hz_eq | hz_eq⟩ := hz_tail
        · obtain ⟨hlt, hle⟩ := ratio_popescuSepMap_lt_of_le_one_eq_four_mul hxy hy1 hn hz_eq
          exact (div_le_iff₀ hP_pos).mp (hlt.le.trans hle)
        · obtain ⟨hlt, hle⟩ :=
            ratio_popescuSepMap_lt_of_le_one_eq_four_mul_add_one hxy hy1 hn hz_eq
          exact (div_le_iff₀ hP_pos).mp (hlt.le.trans hle)
      · push Not at hy1
        have hy_tail : (y : ℝ) ∈ popescuTailSet := coe_mem_popescuTailSet_iff_one_lt.mpr hy1
        by_cases hx1 : (x : ℝ) ≤ 1
        · obtain ⟨_, hlt⟩ := ratio_popescuSepMap_lt_of_le_one_mem_tail hx1 hy_tail hz_tail hyz
          exact (div_le_iff₀ hP_pos).mp (hlt.le.trans (by norm_num))
        · push Not at hx1
          have hx_tail : (x : ℝ) ∈ popescuTailSet := coe_mem_popescuTailSet_iff_one_lt.mpr hx1
          obtain ⟨_, hlt⟩ := ratio_popescuSepMap_lt_of_mem_tail hx_tail hy_tail hz_tail hxy hyz
          exact (div_le_iff₀ hP_pos).mp (hlt.le.trans (by norm_num))
    exact hle_half.trans (mul_le_mul_of_nonneg_right hhalf_le hP_pos.le)

/-- Away-from-zero triangle-perimeter contraction inequality for `popescuSepMap` with explicit
modulus `popescuSepDelta`: whenever $\varepsilon > 0$ and $x, y, z \in X$ are pairwise distinct with
$\max\{d(x, y), d(y, z), d(x, z)\} \ge \varepsilon$,
$p(Tx, Ty, Tz) \le \delta(\varepsilon) \, p(x, y, z)$. -/
theorem trianglePerimeter_popescuSepMap_le_delta {ε : ℝ} (hε : 0 < ε)
    {x y z : popescuSepSet} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hmax : ε ≤ max (dist x y) (max (dist y z) (dist x z))) :
    trianglePerimeter (popescuSepMap x) (popescuSepMap y) (popescuSepMap z) ≤
      popescuSepDelta ε * trianglePerimeter x y z := by
  have hxyR : (x : ℝ) ≠ (y : ℝ) := Subtype.ext_iff.not.mp hxy
  have hyzR : (y : ℝ) ≠ (z : ℝ) := Subtype.ext_iff.not.mp hyz
  have hxzR : (x : ℝ) ≠ (z : ℝ) := Subtype.ext_iff.not.mp hxz
  rcases lt_or_gt_of_ne hxyR with hxy_lt | hyx_lt
  · rcases lt_or_gt_of_ne hyzR with hyz_lt | hzy_lt
    · exact trianglePerimeter_popescuSepMap_le_delta_of_lt hε hxy_lt hyz_lt hmax
    · rcases lt_or_gt_of_ne hxzR with hxz_lt | hzx_lt
      · rw [← trianglePerimeter_comm_right (popescuSepMap x), ← trianglePerimeter_comm_right x]
        refine trianglePerimeter_popescuSepMap_le_delta_of_lt hε hxz_lt hzy_lt ?_
        rwa [max_dist_comm_right]
      · rw [trianglePerimeter_rotate (popescuSepMap z), trianglePerimeter_rotate z]
        refine trianglePerimeter_popescuSepMap_le_delta_of_lt hε hzx_lt hxy_lt ?_
        rwa [← max_dist_rotate z x y]
  · rcases lt_or_gt_of_ne hyzR with hyz_lt | hzy_lt
    · rcases lt_or_gt_of_ne hxzR with hxz_lt | hzx_lt
      · rw [← trianglePerimeter_comm_left (popescuSepMap x), ← trianglePerimeter_comm_left x]
        refine trianglePerimeter_popescuSepMap_le_delta_of_lt hε hyx_lt hxz_lt ?_
        rwa [max_dist_comm_left]
      · rw [← trianglePerimeter_rotate (popescuSepMap x), ← trianglePerimeter_rotate x]
        refine trianglePerimeter_popescuSepMap_le_delta_of_lt hε hyz_lt hzx_lt ?_
        rwa [max_dist_rotate]
    · rw [← trianglePerimeter_comm_outer (popescuSepMap x), ← trianglePerimeter_comm_outer x]
      refine trianglePerimeter_popescuSepMap_le_delta_of_lt hε hzy_lt hyx_lt ?_
      rwa [max_dist_comm_outer]

/-- `popescuSepMap` is a large triangle-perimeter contraction on `popescuSepSet`. -/
theorem isLargeTrianglePerimeterContraction_popescuSepMap :
    IsLargeTrianglePerimeterContraction popescuSepMap :=
  isLargeTrianglePerimeterContraction_of_forall_pos_exists_delta fun ε hε ↦
    ⟨popescuSepDelta ε, popescuSepDelta_pos hε, popescuSepDelta_lt_one hε,
      fun _ _ _ hxy hyz hxz hmax ↦
        trianglePerimeter_popescuSepMap_le_delta hε hxy hyz hxz hmax⟩

/-- **Strict broadness of large triangle-perimeter contractions**: there exists a complete metric
space $X$ with `3 ≤ ENat.card X` and a self-map $T : X \to X$ that is a large triangle-perimeter
contraction, yet is neither a Burton large contraction nor a Petrov uniform triangle-perimeter
contraction. -/
theorem exists_complete_largeTrianglePerimeter_not_large_not_petrov :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (T : X → X),
      3 ≤ ENat.card X ∧
      IsLargeTrianglePerimeterContraction T ∧
      ¬ IsLargeContraction T ∧
      ¬ IsTrianglePerimeterContraction T :=
  ⟨popescuSepSet, inferInstance, inferInstance, popescuSepMap,
    three_le_card_popescuSepSet,
    isLargeTrianglePerimeterContraction_popescuSepMap,
    not_isLargeContraction_popescuSepMap,
    not_isTrianglePerimeterContraction_popescuSepMap⟩

/-! ### Fixed-point uniqueness, absence of period-$2$ points, and explicit Picard orbit -/

/-- Every nonzero point $x \in X$ moves strictly downward under `popescuSepMap`:
$(T(x) : \mathbb{R}) < (x : \mathbb{R})$. -/
theorem coe_popescuSepMap_lt_of_ne_zero {x : popescuSepSet} (hx : x ≠ zeroPopescuSepPt) :
    (popescuSepMap x : ℝ) < (x : ℝ) := by
  rcases x.2 with hIcc | htail
  · rw [coe_popescuSepMap_of_mem_Icc hIcc]
    have hx_ne : (x : ℝ) ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
    have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne hIcc.1 hx_ne.symm
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  · have hTx : (popescuSepMap x : ℝ) < 1 := (coe_popescuSepMap_mem_Ico x).2
    have hx4 : 4 ≤ (x : ℝ) := four_le_of_mem_popescuTailSet htail
    linarith

/-- `zeroPopescuSepPt` ($0 \in X$) is the unique fixed point of `popescuSepMap`. -/
theorem isFixedPt_popescuSepMap_iff (x : popescuSepSet) :
    IsFixedPt popescuSepMap x ↔ x = zeroPopescuSepPt := by
  constructor
  · intro hfix
    by_contra hne
    have hlt : (popescuSepMap x : ℝ) < (x : ℝ) := coe_popescuSepMap_lt_of_ne_zero hne
    rw [hfix.eq] at hlt
    exact lt_irrefl _ hlt
  · rintro rfl
    exact popescuSepMap_zeroPopescuSepPt

/-- The fixed-point set of `popescuSepMap` is the singleton $\{0\}$. -/
theorem fixedPoints_popescuSepMap : fixedPoints popescuSepMap = {zeroPopescuSepPt} :=
  Set.ext isFixedPt_popescuSepMap_iff

/-- `popescuSepMap` has no periodic points of minimal period $2$. -/
theorem minimalPeriod_ne_two_popescuSepMap (x : popescuSepSet) :
    minimalPeriod popescuSepMap x ≠ 2 := by
  rw [Function.minimalPeriod_ne_two_iff]
  intro h2
  change IsFixedPt popescuSepMap x
  rw [isFixedPt_popescuSepMap_iff]
  by_contra hne
  have hlt1 : (popescuSepMap x : ℝ) < (x : ℝ) := coe_popescuSepMap_lt_of_ne_zero hne
  by_cases hTx : popescuSepMap x = zeroPopescuSepPt
  · rw [hTx, popescuSepMap_zeroPopescuSepPt] at h2
    exact hne h2.symm
  · have hlt2 : (popescuSepMap (popescuSepMap x) : ℝ) < (popescuSepMap x : ℝ) :=
      coe_popescuSepMap_lt_of_ne_zero hTx
    rw [h2] at hlt2
    linarith

/-- Explicit Picard iterate formula starting at $x_0 = 1 \in X$:
$(T^{[n]}(1) : \mathbb{R}) = \frac{1}{n + 1}$ for every $n \in \mathbb{N}$. -/
theorem coe_iterate_popescuSepMap_one (n : ℕ) :
    (popescuSepMap^[n] onePopescuSepPt : ℝ) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [iterate_succ_apply']
    have hk_le : (popescuSepMap^[k] onePopescuSepPt : ℝ) ≤ 1 := by
      rw [ih]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    rw [coe_popescuSepMap_of_le_one hk_le, ih]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The Picard orbit of $x_0 = 1 \in X$ under `popescuSepMap` stays within distance $1$ of $x_0$
for all $n \ge 1$. -/
theorem bounded_orbit_popescuSepMap_one :
    ∀ n ≥ 1, dist onePopescuSepPt (popescuSepMap^[n] onePopescuSepPt) ≤ 1 := by
  intro n hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Subtype.dist_eq, Real.dist_eq, coe_onePopescuSepPt, coe_iterate_popescuSepMap_one]
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The Picard orbit $(T^{[n]}(1))_{n \ge 0}$ under `popescuSepMap` converges to $0 \in X$. -/
theorem tendsto_iterate_popescuSepMap_one :
    Tendsto (fun n ↦ popescuSepMap^[n] onePopescuSepPt) atTop (𝓝 zeroPopescuSepPt) := by
  rw [tendsto_subtype_rng]
  simp only [coe_iterate_popescuSepMap_one, coe_zeroPopescuSepPt]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- No iterate $T^{[n]}(1)$ equals the limit fixed point $0 \in X$, witnessing a genuine
non-stationary convergent Picard orbit on `popescuSepSet`. -/
theorem iterate_popescuSepMap_one_ne_zero (n : ℕ) :
    popescuSepMap^[n] onePopescuSepPt ≠ zeroPopescuSepPt := by
  intro h
  have hR : (popescuSepMap^[n] onePopescuSepPt : ℝ) = (zeroPopescuSepPt : ℝ) :=
    congrArg Subtype.val h
  rw [coe_iterate_popescuSepMap_one, coe_zeroPopescuSepPt] at hR
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Direct instantiation of Popescu's main fixed-point theorem on the non-Burton, non-Petrov
separating map `popescuSepMap`. -/
theorem popescuSepMap_exists_isFixedPt_and_ncard_le_two :
    (∃ p : popescuSepSet, IsFixedPt popescuSepMap p) ∧
      (fixedPoints popescuSepMap).ncard ≤ 2 :=
  isLargeTrianglePerimeterContraction_popescuSepMap.exists_isFixedPt_and_ncard_le_two
    minimalPeriod_ne_two_popescuSepMap
    ⟨onePopescuSepPt, 1, zero_lt_one, bounded_orbit_popescuSepMap_one⟩

/-- Direct instantiation of the uniqueness criterion for strictly approaching Picard iterations on
the non-Burton, non-Petrov separating map `popescuSepMap`. -/
theorem popescuSepMap_existsUnique_isFixedPt :
    ∃! p : popescuSepSet, IsFixedPt popescuSepMap p :=
  isLargeTrianglePerimeterContraction_popescuSepMap.existsUnique_isFixedPt_of_tendsto_iterate_ne
    ⟨onePopescuSepPt, zeroPopescuSepPt, tendsto_iterate_popescuSepMap_one,
      iterate_popescuSepMap_one_ne_zero⟩

end Papers.arxiv_2605_13147
