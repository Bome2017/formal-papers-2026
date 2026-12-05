module

public import Mathlib.Topology.DerivedSet
public import Papers.arxiv_2607_23113.Defs

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Periodic Floor-Residue Examples Modulo Meager Sets

Concrete 3-periodic floor-residue families on $\mathbb{R}$ for Marek Balcerzak and Paolo Leonetti,
*Linear relations modulo meager sets* (`arXiv:2607.23113`,
`main8.tex`, Section 2.2), formalized under standard Lean axioms.

Given a residue set $R \subseteq \mathbb{Z}$, we study the 3-periodic subset
`TopologicalSpace.floorModThreeSet R` defined by $\{x \in \mathbb{R} : \lfloor x \rfloor \in R +
3\mathbb{Z}\}$, establish its Baire measurability, non-meagerness, isolated-boundary property
$(\partial A)' = \emptyset$, and integer-shift identities, and prove a complete two-translate
characterization of when $\mathbf{1}_{B + \{u\}} + \mathbf{1}_{B + \{v\}} =_b \mathbf{1}_{B + \{c\}}
+ \mathbf{1}_{B + \{d\}}$ for $B = \{x \in \mathbb{R} : \lfloor x \rfloor \in 3\mathbb{Z}\}$.

Using this characterization, we analyze both three-set examples in Section 2.2 of the source paper,
recording compiling counterexamples and the sharp repaired characterization for the first example
and proving all properties of the second example.

## Main declarations

- **Periodic floor-residue sets (`floorModThreeSet`)**:
  - `TopologicalSpace.floorModThreeSet`, `TopologicalSpace.floorModThreeSet_def`,
    `TopologicalSpace.mem_floorModThreeSet_iff`.
  - `TopologicalSpace.floorModThreeSet_empty`, `TopologicalSpace.floorModThreeSet_union`,
    `TopologicalSpace.floorModThreeSet_zero_one_two`.
  - `TopologicalSpace.floorModThreeSet_add_singleton_intCast`,
    `TopologicalSpace.floorModThreeSet_add_singleton_of_mem_zmultiples`,
    `TopologicalSpace.floorModThreeSet_add_singleton_three_mul`,
    `TopologicalSpace.mem_meagreStabilizer_floorModThreeSet_of_mem_zmultiples`.
  - `TopologicalSpace.baireMeasurableSet_floorModThreeSet`,
    `TopologicalSpace.derivedSet_frontier_floorModThreeSet_eq_empty`,
    `TopologicalSpace.not_isMeagre_floorModThreeSet`,
    `TopologicalSpace.not_isMeagre_compl_floorModThreeSet`,
    `TopologicalSpace.floorModThreeSet_notMem_residual`.
  - `TopologicalSpace.indicator_floorModThreeSet_zero_add_residualEq_iff`:
    two-translate relation modulo meager sets for `floorModThreeSet {0}`.
- **First periodic three-set family (`example3AFamily`, $R_1 = \{0\}, R_2 = \{1,2\},
  R_3 = \{0,1\}$)**:
  - `TopologicalSpace.example3AFamily`, `TopologicalSpace.example3AFamily_def`,
    `TopologicalSpace.example3AFamily_zero`, `TopologicalSpace.example3AFamily_one`,
    `TopologicalSpace.example3AFamily_two`.
  - `TopologicalSpace.iUnion_example3AFamily`, `TopologicalSpace.iInter_example3AFamily`,
    `TopologicalSpace.baireMeasurableSet_example3AFamily`,
    `TopologicalSpace.not_isMeagre_example3AFamily`,
    `TopologicalSpace.not_isMeagre_compl_example3AFamily`,
    `TopologicalSpace.example3AFamily_notMem_residual`,
    `TopologicalSpace.derivedSet_frontier_example3AFamily_eq_empty`.
  - `TopologicalSpace.one_neg_one_zero_notMem_meagreRelSet_example3AFamily`,
    `TopologicalSpace.meagreRelSet_example3AFamily_ne_union_cosets`,
    `TopologicalSpace.pair_zero_mem_meagreRelSet_example3AFamily`,
    `TopologicalSpace.zero_mem_derivedSet_meagreRelSet_example3AFamily`,
    `TopologicalSpace.not_zero_notMem_derivedSet_meagreRelSet_example3AFamily`.
  - `TopologicalSpace.meagreRelSet_example3AFamily_eq`,
    `TopologicalSpace.meagreRelSet_example3AFamily_inter_ball_zero_one`,
    `TopologicalSpace.apply_two_eq_zero_of_mem_meagreRelSet_example3AFamily_of_mem_ball`,
    `TopologicalSpace.not_principalDiag_subset_meagreRelSet_example3AFamily`.
- **Second periodic three-set family (`example3BFamily`, $R_1 = \{0,1\}, R_2 = \{0,2\},
  R_3 = \{1,2\}$)**:
  - `TopologicalSpace.example3BFamily`, `TopologicalSpace.example3BFamily_def`,
    `TopologicalSpace.example3BFamily_zero`, `TopologicalSpace.example3BFamily_one`,
    `TopologicalSpace.example3BFamily_two`.
  - `TopologicalSpace.iUnion_example3BFamily`, `TopologicalSpace.iInter_example3BFamily`,
    `TopologicalSpace.baireMeasurableSet_example3BFamily`,
    `TopologicalSpace.not_isMeagre_example3BFamily`,
    `TopologicalSpace.not_isMeagre_compl_example3BFamily`,
    `TopologicalSpace.example3BFamily_notMem_residual`,
    `TopologicalSpace.derivedSet_frontier_example3BFamily_eq_empty`.
  - `TopologicalSpace.meagreRelSet_example3BFamily_eq`,
    `TopologicalSpace.principalDiag_subset_meagreRelSet_example3BFamily`,
    `TopologicalSpace.zero_mem_derivedSet_meagreRelSet_example3BFamily`,
    `TopologicalSpace.not_isModMeagrePartition_example3BFamily`.
  - `TopologicalSpace.modThreePartitionFamily`, `TopologicalSpace.modThreePartitionFamily_def`,
    `TopologicalSpace.modThreePartitionFamily_zero`,
    `TopologicalSpace.modThreePartitionFamily_one`,
    `TopologicalSpace.modThreePartitionFamily_two`,
    `TopologicalSpace.isModMeagrePartition_modThreePartitionFamily`,
    `TopologicalSpace.example3BFamily_zero_eq_union`,
    `TopologicalSpace.example3BFamily_one_eq_union`,
    `TopologicalSpace.example3BFamily_two_eq_union`,
    `TopologicalSpace.exists_isModMeagrePartition_example3BFamily`,
    `TopologicalSpace.isModMeagrePartition_pairwiseInter_example3BFamily`.

## Source correspondence

Coverage of `main8.tex`:
- Periodic floor-residue construction (`\eqref{eq:dfinizioneexample3case}`, `line 376`):
  `TopologicalSpace.floorModThreeSet`, `TopologicalSpace.floorModThreeSet_def`,
  `TopologicalSpace.mem_floorModThreeSet_iff`,
  `TopologicalSpace.floorModThreeSet_empty`, `TopologicalSpace.floorModThreeSet_union`,
  `TopologicalSpace.floorModThreeSet_zero_one_two`,
  `TopologicalSpace.baireMeasurableSet_floorModThreeSet`,
  `TopologicalSpace.derivedSet_frontier_floorModThreeSet_eq_empty`,
  `TopologicalSpace.not_isMeagre_floorModThreeSet`,
  `TopologicalSpace.not_isMeagre_compl_floorModThreeSet`,
  `TopologicalSpace.floorModThreeSet_notMem_residual`,
  `TopologicalSpace.floorModThreeSet_add_singleton_intCast`,
  `TopologicalSpace.floorModThreeSet_add_singleton_of_mem_zmultiples`,
  `TopologicalSpace.floorModThreeSet_add_singleton_three_mul`,
  `TopologicalSpace.mem_meagreStabilizer_floorModThreeSet_of_mem_zmultiples`,
  `TopologicalSpace.indicator_floorModThreeSet_zero_add_residualEq_iff`.
- Example 2.9 (`\label{example:3A}`, `lines 373–383`):
  `TopologicalSpace.example3AFamily`, `TopologicalSpace.example3AFamily_def`,
  `TopologicalSpace.example3AFamily_zero`, `TopologicalSpace.example3AFamily_one`,
  `TopologicalSpace.example3AFamily_two`, `TopologicalSpace.iUnion_example3AFamily`,
  `TopologicalSpace.iInter_example3AFamily`,
  `TopologicalSpace.baireMeasurableSet_example3AFamily`,
  `TopologicalSpace.not_isMeagre_example3AFamily`,
  `TopologicalSpace.not_isMeagre_compl_example3AFamily`,
  `TopologicalSpace.example3AFamily_notMem_residual`,
  `TopologicalSpace.derivedSet_frontier_example3AFamily_eq_empty`,
  `TopologicalSpace.one_neg_one_zero_notMem_meagreRelSet_example3AFamily`,
  `TopologicalSpace.meagreRelSet_example3AFamily_ne_union_cosets`,
  `TopologicalSpace.pair_zero_mem_meagreRelSet_example3AFamily`,
  `TopologicalSpace.zero_mem_derivedSet_meagreRelSet_example3AFamily`,
  `TopologicalSpace.not_zero_notMem_derivedSet_meagreRelSet_example3AFamily`,
  `TopologicalSpace.meagreRelSet_example3AFamily_eq`,
  `TopologicalSpace.meagreRelSet_example3AFamily_inter_ball_zero_one`,
  `TopologicalSpace.apply_two_eq_zero_of_mem_meagreRelSet_example3AFamily_of_mem_ball`,
  `TopologicalSpace.not_principalDiag_subset_meagreRelSet_example3AFamily`.
- Example 2.10 (`\label{example:3B}`, `lines 385–392, 444`):
  `TopologicalSpace.example3BFamily`, `TopologicalSpace.example3BFamily_def`,
  `TopologicalSpace.example3BFamily_zero`, `TopologicalSpace.example3BFamily_one`,
  `TopologicalSpace.example3BFamily_two`, `TopologicalSpace.iUnion_example3BFamily`,
  `TopologicalSpace.iInter_example3BFamily`,
  `TopologicalSpace.baireMeasurableSet_example3BFamily`,
  `TopologicalSpace.not_isMeagre_example3BFamily`,
  `TopologicalSpace.not_isMeagre_compl_example3BFamily`,
  `TopologicalSpace.example3BFamily_notMem_residual`,
  `TopologicalSpace.derivedSet_frontier_example3BFamily_eq_empty`,
  `TopologicalSpace.meagreRelSet_example3BFamily_eq`,
  `TopologicalSpace.principalDiag_subset_meagreRelSet_example3BFamily`,
  `TopologicalSpace.zero_mem_derivedSet_meagreRelSet_example3BFamily`,
  `TopologicalSpace.not_isModMeagrePartition_example3BFamily`,
  `TopologicalSpace.modThreePartitionFamily`, `TopologicalSpace.modThreePartitionFamily_def`,
  `TopologicalSpace.modThreePartitionFamily_zero`,
  `TopologicalSpace.modThreePartitionFamily_one`,
  `TopologicalSpace.modThreePartitionFamily_two`,
  `TopologicalSpace.isModMeagrePartition_modThreePartitionFamily`,
  `TopologicalSpace.example3BFamily_zero_eq_union`,
  `TopologicalSpace.example3BFamily_one_eq_union`,
  `TopologicalSpace.example3BFamily_two_eq_union`,
  `TopologicalSpace.exists_isModMeagrePartition_example3BFamily`,
  `TopologicalSpace.isModMeagrePartition_pairwiseInter_example3BFamily`.

## Formalization notes

In `main8.tex` (`arXiv:2607.23113`), Example 2.9
(`\label{example:3A}`, `lines 373–383`) defines $A_i = \{x \in \mathbb{R} : \lfloor x \rfloor \in
R_i + 3\mathbb{Z}\}$ for $R_1 = \{0\}$, $R_2 = \{1, 2\}$, and $R_3 = \{0, 1\}$, states on
`line 380` that $\mathcal{D}(A_1, A_2, A_3) = (3\mathbb{Z})^3 \cup ((3\mathbb{Z} + 1) \times
(3\mathbb{Z} - 1) \times 3\mathbb{Z})$, and concludes on `line 382` that $(0, 0, 0) \notin
\mathcal{D}(A_1, A_2, A_3)'$:
1. The vector $(1, -1, 0) \in (3\mathbb{Z} + 1) \times (3\mathbb{Z} - 1) \times 3\mathbb{Z}$ does
   not belong to $\mathcal{D}(A_1, A_2, A_3)$, because on the open interval $(1, 2)$ the shifted
   sum $\mathbf{1}_{A_1 + 1} + \mathbf{1}_{A_2 - 1} + \mathbf{1}_{A_3}$ equals $3$ whereas
   $\mathbf{1}_{A_1} + \mathbf{1}_{A_2} + \mathbf{1}_{A_3}$ equals $2$
   (`TopologicalSpace.one_neg_one_zero_notMem_meagreRelSet_example3AFamily`,
   `TopologicalSpace.meagreRelSet_example3AFamily_ne_union_cosets`).
2. Because $R_1 = \{0\}$ and $R_2 = \{1, 2\}$ partition $\mathbb{Z} / 3\mathbb{Z}$, the sets $A_1$
   and $A_2$ partition $\mathbb{R}$, so $(t, t, 0) \in \mathcal{D}(A_1, A_2, A_3)$ for every
   $t \in \mathbb{R}$ (`TopologicalSpace.pair_zero_mem_meagreRelSet_example3AFamily`). In
   particular, $(0, 0, 0) \in \mathcal{D}(A_1, A_2, A_3)'$
   (`TopologicalSpace.zero_mem_derivedSet_meagreRelSet_example3AFamily`,
   `TopologicalSpace.not_zero_notMem_derivedSet_meagreRelSet_example3AFamily`).
3. The exact relation set is the union of two one-parameter coset families
   $\{x \in \mathbb{R}^3 : (x_2 - x_1 \in 3\mathbb{Z} \wedge x_3 \in 3\mathbb{Z}) \vee
   (x_2 + 1 \in 3\mathbb{Z} \wedge x_3 - x_1 - 1 \in 3\mathbb{Z})\}$
   (`TopologicalSpace.meagreRelSet_example3AFamily_eq`). Intersecting with the open unit ball around
   $0$ yields $\{(t, t, 0) : |t| < 1\}$
   (`TopologicalSpace.meagreRelSet_example3AFamily_inter_ball_zero_one`), so every shift in
   $\mathcal{D}(A_1, A_2, A_3)$ near the origin still has zero third coordinate and
   $\Delta_3 \not\subseteq \mathcal{D}(A_1, A_2, A_3)$.
-/

public section

open Filter Function Set
open scoped Pointwise Topology

namespace Papers.arxiv_2607_23113

open TopologicalSpace

/-! ### 1. Periodic floor-residue sets `floorModThreeSet` -/

/-- For a residue set $R \subseteq \mathbb{Z}$, the 3-periodic real subset
$\{x \in \mathbb{R} : \lfloor x \rfloor \in R + 3\mathbb{Z}\}$. -/
def floorModThreeSet (R : Set ℤ) : Set ℝ :=
  {x : ℝ | ⌊x⌋ ∈ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ)}

/-- Explicit equational unfolding of `floorModThreeSet`. -/
lemma floorModThreeSet_def (R : Set ℤ) :
    floorModThreeSet R = {x : ℝ | ⌊x⌋ ∈ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ)} := by
  rfl

@[simp, grind =]
lemma mem_floorModThreeSet_iff {R : Set ℤ} {x : ℝ} :
    x ∈ floorModThreeSet R ↔ ⌊x⌋ ∈ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) := by
  rfl

private lemma mem_add_zmultiples_three_int_iff {R : Set ℤ} {n : ℤ} :
    n ∈ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) ↔ ∃ r ∈ R, (3 : ℤ) ∣ n - r := by
  rw [Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, m, hm, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at hm
    rcases hm with ⟨k, rfl⟩
    refine ⟨r, hr, k, ?_⟩
    simp [mul_comm]
  · rintro ⟨r, hr, k, hk⟩
    refine ⟨r, hr, k • (3 : ℤ), AddSubgroup.zsmul_mem_zmultiples (3 : ℤ) k, ?_⟩
    change r + k * 3 = n
    omega

private lemma mem_floorModThreeSet_iff_dvd {R : Set ℤ} {x : ℝ} :
    x ∈ floorModThreeSet R ↔ ∃ r ∈ R, (3 : ℤ) ∣ ⌊x⌋ - r := by
  rw [mem_floorModThreeSet_iff, mem_add_zmultiples_three_int_iff]

private lemma mem_zmultiples_three_real_iff {t : ℝ} :
    t ∈ AddSubgroup.zmultiples (3 : ℝ) ↔ ∃ k : ℤ, (k : ℝ) * 3 = t := by
  rw [AddSubgroup.mem_zmultiples_iff]
  simp [zsmul_eq_mul]

private lemma one_notMem_zmultiples_three_real :
    (1 : ℝ) ∉ AddSubgroup.zmultiples (3 : ℝ) := by
  rw [mem_zmultiples_three_real_iff]
  rintro ⟨k, hk⟩
  have hk_int : k * 3 = 1 := by exact_mod_cast hk
  omega

private lemma two_notMem_zmultiples_three_real :
    (2 : ℝ) ∉ AddSubgroup.zmultiples (3 : ℝ) := by
  rw [mem_zmultiples_three_real_iff]
  rintro ⟨k, hk⟩
  have hk_int : k * 3 = 2 := by exact_mod_cast hk
  omega

private lemma eq_zero_of_mem_zmultiples_three_of_abs_lt {t : ℝ}
    (ht : t ∈ AddSubgroup.zmultiples (3 : ℝ)) (habs : |t| < 3) :
    t = 0 := by
  rcases mem_zmultiples_three_real_iff.mp ht with ⟨k, rfl⟩
  rw [abs_lt] at habs
  have h1 : -3 < (k : ℝ) * 3 := habs.1
  have h2 : (k : ℝ) * 3 < 3 := habs.2
  have hk1 : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
  have hk2 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  simp [hk0]

/-- The periodic floor-residue set associated to the empty residue set is empty. -/
@[simp]
theorem floorModThreeSet_empty : floorModThreeSet ∅ = ∅ := by
  ext x
  simp [floorModThreeSet_def]

/-- `floorModThreeSet` distributes over binary unions of residue sets. -/
theorem floorModThreeSet_union (R₁ R₂ : Set ℤ) :
    floorModThreeSet (R₁ ∪ R₂) = floorModThreeSet R₁ ∪ floorModThreeSet R₂ := by
  ext x
  simp only [mem_floorModThreeSet_iff_dvd, Set.mem_union]
  exact ⟨fun ⟨r, hr, hd⟩ ↦ hr.elim (fun h1 ↦ Or.inl ⟨r, h1, hd⟩) (fun h2 ↦ Or.inr ⟨r, h2, hd⟩),
    fun h ↦ h.elim (fun ⟨r, h1, hd⟩ ↦ ⟨r, Or.inl h1, hd⟩)
      (fun ⟨r, h2, hd⟩ ↦ ⟨r, Or.inr h2, hd⟩)⟩

private lemma floorModThreeSet_insert (a : ℤ) (R : Set ℤ) :
    floorModThreeSet (insert a R) = floorModThreeSet {a} ∪ floorModThreeSet R := by
  rw [Set.insert_eq, floorModThreeSet_union]

/-- The full residue system $\{0, 1, 2\}$ mod $3$ yields all of $\mathbb{R}$. -/
@[simp]
theorem floorModThreeSet_zero_one_two :
    floorModThreeSet ({0, 1, 2} : Set ℤ) = Set.univ := by
  ext x
  simp only [mem_floorModThreeSet_iff_dvd, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_univ, iff_true]
  refine ⟨⌊x⌋ % 3, ?_, ?_⟩
  · omega
  · exact ⟨⌊x⌋ / 3, by omega⟩

/-- Shifting `floorModThreeSet R` on the right by an integer $m \in \mathbb{Z}$ shifts the residue
set $R$ by $m$. -/
theorem floorModThreeSet_add_singleton_intCast (R : Set ℤ) (m : ℤ) :
    floorModThreeSet R + {(m : ℝ)} = floorModThreeSet (R + {m}) := by
  ext x
  rw [mem_add_singleton_iff, mem_floorModThreeSet_iff_dvd, mem_floorModThreeSet_iff_dvd]
  rw [Int.floor_sub_intCast]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, k, hk⟩
    refine ⟨r + m, ⟨r, hr, m, rfl, rfl⟩, k, by omega⟩
  · rintro ⟨s, ⟨r, hr, _, rfl, rfl⟩, k, hk⟩
    dsimp only at hk
    exact ⟨r, hr, k, by omega⟩

/-- Every real multiple $t \in 3\mathbb{Z}$ is an exact right period of `floorModThreeSet R`. -/
theorem floorModThreeSet_add_singleton_of_mem_zmultiples (R : Set ℤ) {t : ℝ}
    (ht : t ∈ AddSubgroup.zmultiples (3 : ℝ)) :
    floorModThreeSet R + {t} = floorModThreeSet R := by
  rcases mem_zmultiples_three_real_iff.mp ht with ⟨k, rfl⟩
  have hcast : ((k : ℝ) * 3) = (((3 * k : ℤ) : ℝ)) := by push_cast; ring
  rw [hcast, floorModThreeSet_add_singleton_intCast]
  ext x
  simp only [mem_floorModThreeSet_iff_dvd, Set.add_singleton, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, m, hm⟩
    exact ⟨r, hr, m + k, by omega⟩
  · rintro ⟨r, hr, m, hm⟩
    exact ⟨r + 3 * k, ⟨r, hr, rfl⟩, m - k, by omega⟩

/-- Explicit integer-multiple specialization of `floorModThreeSet_add_singleton_of_mem_zmultiples`:
shifting `floorModThreeSet R` by $3k$ leaves it unchanged. -/
theorem floorModThreeSet_add_singleton_three_mul (R : Set ℤ) (k : ℤ) :
    floorModThreeSet R + {(3 * (k : ℝ))} = floorModThreeSet R := by
  refine floorModThreeSet_add_singleton_of_mem_zmultiples R ?_
  rw [mem_zmultiples_three_real_iff]
  exact ⟨k, by ring⟩

/-- Every $t \in 3\mathbb{Z}$ belongs to the single-set stabilizer
`meagreStabilizer (floorModThreeSet R)`. -/
theorem mem_meagreStabilizer_floorModThreeSet_of_mem_zmultiples (R : Set ℤ) {t : ℝ}
    (ht : t ∈ AddSubgroup.zmultiples (3 : ℝ)) :
    t ∈ meagreStabilizer (floorModThreeSet R) := by
  rw [mem_meagreStabilizer_iff, floorModThreeSet_add_singleton_of_mem_zmultiples R ht]

private lemma floorModThreeSet_eq_biUnion_Ico (R : Set ℤ) :
    floorModThreeSet R =
      ⋃ n ∈ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ), Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
  ext x
  simp only [mem_floorModThreeSet_iff, Set.mem_iUnion, Set.mem_Ico, ← Int.floor_eq_iff]
  exact ⟨fun hx ↦ ⟨⌊x⌋, hx, rfl⟩, fun ⟨n, hn, hfl⟩ ↦ hfl ▸ hn⟩

/-- For every residue set $R \subseteq \mathbb{Z}$, `floorModThreeSet R` has the Baire property in
$\mathbb{R}$. -/
theorem baireMeasurableSet_floorModThreeSet (R : Set ℤ) :
    BaireMeasurableSet (floorModThreeSet R) := by
  rw [floorModThreeSet_eq_biUnion_Ico]
  refine BaireMeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ ?_
  rw [← Set.Ici_inter_Iio, ← Set.compl_Iio]
  exact isOpen_Iio.baireMeasurableSet.compl.inter isOpen_Iio.baireMeasurableSet

private lemma Ioo_intCast_subset_floorModThreeSet {R : Set ℤ} {n : ℤ}
    (hn : n ∈ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ)) :
    Set.Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ floorModThreeSet R := by
  intro x hx
  rw [mem_floorModThreeSet_iff]
  have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨le_of_lt hx.1, hx.2⟩
  rwa [hfl]

private lemma Ioo_intCast_subset_compl_floorModThreeSet {R : Set ℤ} {n : ℤ}
    (hn : n ∉ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ)) :
    Set.Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ (floorModThreeSet R)ᶜ := by
  intro x hx
  rw [Set.mem_compl_iff, mem_floorModThreeSet_iff]
  have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨le_of_lt hx.1, hx.2⟩
  rwa [hfl]

private lemma frontier_floorModThreeSet_subset_range_intCast (R : Set ℤ) :
    frontier (floorModThreeSet R) ⊆ Set.range (Int.cast : ℤ → ℝ) := by
  intro x hx
  by_contra hnotInt
  have hlt : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hnotInt ⟨⌊x⌋, heq⟩
  have hmemIoo : x ∈ Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) := ⟨hlt, Int.lt_floor_add_one x⟩
  by_cases hR : ⌊x⌋ ∈ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ)
  · have hint : x ∈ interior (floorModThreeSet R) :=
      mem_interior.mpr ⟨Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1),
        Ioo_intCast_subset_floorModThreeSet hR, isOpen_Ioo, hmemIoo⟩
    exact hx.2 hint
  · have hint_compl : x ∈ interior (floorModThreeSet R)ᶜ :=
      mem_interior.mpr ⟨Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1),
        Ioo_intCast_subset_compl_floorModThreeSet hR, isOpen_Ioo, hmemIoo⟩
    rw [interior_compl] at hint_compl
    exact hint_compl hx.1

private lemma derivedSet_range_intCast_eq_empty :
    derivedSet (Set.range (Int.cast : ℤ → ℝ)) = ∅ := by
  ext z
  simp only [mem_derivedSet, Set.mem_empty_iff_false, iff_false]
  rw [accPt_iff_nhds]
  push Not
  by_cases hz : z ∈ Set.range (Int.cast : ℤ → ℝ)
  · rcases hz with ⟨m, rfl⟩
    refine ⟨Metric.ball (m : ℝ) 1, Metric.ball_mem_nhds (m : ℝ) zero_lt_one, ?_⟩
    rintro _ ⟨hy_ball, ⟨k, rfl⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball
    have hk1 : -1 < k - m := by exact_mod_cast hy_ball.1
    have hk2 : k - m < 1 := by exact_mod_cast hy_ball.2
    have hkm : k = m := by omega
    exact congrArg Int.cast hkm
  · have hlt : (⌊z⌋ : ℝ) < z :=
      lt_of_le_of_ne (Int.floor_le z) fun heq ↦ hz ⟨⌊z⌋, heq⟩
    refine ⟨Set.Ioo (⌊z⌋ : ℝ) ((⌊z⌋ : ℝ) + 1),
      isOpen_Ioo.mem_nhds ⟨hlt, Int.lt_floor_add_one z⟩, ?_⟩
    rintro _ ⟨⟨hy1, hy2⟩, ⟨k, rfl⟩⟩
    have hk1 : ⌊z⌋ < k := by exact_mod_cast hy1
    have hk2 : k < ⌊z⌋ + 1 := by exact_mod_cast hy2
    omega

/-- For every residue set $R \subseteq \mathbb{Z}$, all boundary points of `floorModThreeSet R` are
isolated in $\mathbb{R}$, so `derivedSet (frontier (floorModThreeSet R)) = ∅`. -/
theorem derivedSet_frontier_floorModThreeSet_eq_empty (R : Set ℤ) :
    derivedSet (frontier (floorModThreeSet R)) = ∅ := by
  refine Set.subset_empty_iff.mp ?_
  calc derivedSet (frontier (floorModThreeSet R))
      ⊆ derivedSet (Set.range (Int.cast : ℤ → ℝ)) :=
        derivedSet_mono _ _ (frontier_floorModThreeSet_subset_range_intCast R)
    _ = ∅ := derivedSet_range_intCast_eq_empty

private lemma not_isMeagre_Ioo {a b : ℝ} (hab : a < b) :
    ¬ IsMeagre (Set.Ioo a b) := by
  intro hm
  have hdense : Dense (Set.Ioo a b)ᶜ := dense_of_mem_residual hm
  rcases hdense.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo (Set.nonempty_Ioo.mpr hab) with
    ⟨x, hxIoo, hxCompl⟩
  exact hxCompl hxIoo

/-- Whenever the residue set $R \subseteq \mathbb{Z}$ is nonempty, `floorModThreeSet R` is not
meager in $\mathbb{R}$. -/
theorem not_isMeagre_floorModThreeSet {R : Set ℤ} (hR : R.Nonempty) :
    ¬ IsMeagre (floorModThreeSet R) := by
  rcases hR with ⟨r, hr⟩
  have hr_mem : r ∈ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) :=
    ⟨r, hr, 0, AddSubgroup.zero_mem _, add_zero r⟩
  intro hm
  exact not_isMeagre_Ioo (lt_add_one (r : ℝ))
    (hm.mono (Ioo_intCast_subset_floorModThreeSet hr_mem))

/-- Whenever some integer $n \in \mathbb{Z}$ avoids $R + 3\mathbb{Z}$, the complement
`(floorModThreeSet R)ᶜ` is not meager in $\mathbb{R}$. -/
theorem not_isMeagre_compl_floorModThreeSet {R : Set ℤ}
    (hR : ∃ n : ℤ, n ∉ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ)) :
    ¬ IsMeagre (floorModThreeSet R)ᶜ := by
  rcases hR with ⟨n, hn⟩
  intro hm
  exact not_isMeagre_Ioo (lt_add_one (n : ℝ))
    (hm.mono (Ioo_intCast_subset_compl_floorModThreeSet hn))

/-- Whenever some integer $n \in \mathbb{Z}$ avoids $R + 3\mathbb{Z}$, `floorModThreeSet R` is not
comeager in $\mathbb{R}$. -/
theorem floorModThreeSet_notMem_residual {R : Set ℤ}
    (hR : ∃ n : ℤ, n ∉ R + (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ)) :
    floorModThreeSet R ∉ residual ℝ := by
  intro hres
  exact not_isMeagre_compl_floorModThreeSet hR (by rwa [IsMeagre, compl_compl])

/-! ### 2. Two-translate characterization for `floorModThreeSet {0}` -/

private lemma mem_floorModThreeSet_singleton_iff {a : ℤ} {x : ℝ} :
    x ∈ floorModThreeSet {a} ↔ ⌊x⌋ % 3 = a % 3 := by
  simp only [mem_floorModThreeSet_iff_dvd, Set.mem_singleton_iff, exists_eq_left,
    Int.dvd_iff_emod_eq_zero]
  omega

private lemma mem_floorModThreeSet_pair_iff {a b : ℤ} {x : ℝ} :
    x ∈ floorModThreeSet {a, b} ↔ ⌊x⌋ % 3 = a % 3 ∨ ⌊x⌋ % 3 = b % 3 := by
  rw [floorModThreeSet_insert, Set.mem_union, mem_floorModThreeSet_singleton_iff,
    mem_floorModThreeSet_singleton_iff]

private lemma compl_floorModThreeSet_zero :
    (floorModThreeSet {0})ᶜ = floorModThreeSet {1, 2} := by
  ext x
  simp only [Set.mem_compl_iff, mem_floorModThreeSet_singleton_iff,
    mem_floorModThreeSet_pair_iff]
  omega

private lemma compl_floorModThreeSet_one :
    (floorModThreeSet {1})ᶜ = floorModThreeSet {0, 2} := by
  ext x
  simp only [Set.mem_compl_iff, mem_floorModThreeSet_singleton_iff,
    mem_floorModThreeSet_pair_iff]
  omega

private lemma compl_floorModThreeSet_two :
    (floorModThreeSet {2})ᶜ = floorModThreeSet {0, 1} := by
  ext x
  simp only [Set.mem_compl_iff, mem_floorModThreeSet_singleton_iff,
    mem_floorModThreeSet_pair_iff]
  omega

private lemma floorModThreeSet_zero_add_one :
    floorModThreeSet {0} + {(1 : ℝ)} = floorModThreeSet {1} := by
  simpa using floorModThreeSet_add_singleton_intCast {0} 1

private lemma floorModThreeSet_zero_add_two :
    floorModThreeSet {0} + {(2 : ℝ)} = floorModThreeSet {2} := by
  simpa using floorModThreeSet_add_singleton_intCast {0} 2

private lemma floorModThreeSet_zero_add_neg_one :
    floorModThreeSet {0} + {(-1 : ℝ)} = floorModThreeSet {2} := by
  have h := floorModThreeSet_add_singleton_intCast {0} (-1)
  simp only [Int.cast_neg, Int.cast_one, Set.singleton_add_singleton, zero_add] at h
  rw [h]
  ext x
  simp only [mem_floorModThreeSet_iff_dvd, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩

private lemma floorModThreeSet_zero_translate_eq_of_sub_mem {w₁ w₂ : ℝ}
    (h : w₁ - w₂ ∈ AddSubgroup.zmultiples (3 : ℝ)) :
    floorModThreeSet {0} + {w₁} = floorModThreeSet {0} + {w₂} := by
  have hw : w₁ = (w₁ - w₂) + w₂ := by ring
  rw [hw, ← add_singleton_add_singleton,
    floorModThreeSet_add_singleton_of_mem_zmultiples {0} h]

private noncomputable def modThreeJump (w s : ℝ) : ℝ :=
  if s - w ∈ AddSubgroup.zmultiples (3 : ℝ) then 1
  else if s - (w + 1) ∈ AddSubgroup.zmultiples (3 : ℝ) then -1
  else 0

private lemma modThreeJump_eq_of_mem {w s : ℝ}
    (h : s - w ∈ AddSubgroup.zmultiples (3 : ℝ)) :
    modThreeJump w s = 1 := by
  simp [modThreeJump, h]

private lemma modThreeJump_self (w : ℝ) : modThreeJump w w = 1 :=
  modThreeJump_eq_of_mem (by simp)

private lemma modThreeJump_nonneg_of_notMem {w s : ℝ}
    (h : s - (w + 1) ∉ AddSubgroup.zmultiples (3 : ℝ)) :
    0 ≤ modThreeJump w s := by
  dsimp only [modThreeJump]
  split_ifs <;> norm_num

private lemma modThreeJump_le_zero_of_notMem {w s : ℝ}
    (h : s - w ∉ AddSubgroup.zmultiples (3 : ℝ)) :
    modThreeJump w s ≤ 0 := by
  dsimp only [modThreeJump]
  split_ifs with h1
  · exact (h h1).elim
  · norm_num
  · norm_num

private lemma sub_mem_of_modThreeJump_eq_one {w s : ℝ} (h : modThreeJump w s = 1) :
    s - w ∈ AddSubgroup.zmultiples (3 : ℝ) := by
  by_contra hnot
  have hle := modThreeJump_le_zero_of_notMem hnot
  linarith

private lemma modThreeJump_congr_of_sub_mem {w₁ w₂ : ℝ}
    (hw : w₁ - w₂ ∈ AddSubgroup.zmultiples (3 : ℝ)) (s : ℝ) :
    modThreeJump w₁ s = modThreeJump w₂ s := by
  have h1 : s - w₁ ∈ AddSubgroup.zmultiples (3 : ℝ) ↔
      s - w₂ ∈ AddSubgroup.zmultiples (3 : ℝ) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hadd := AddSubgroup.add_mem _ h hw
      have heq : (s - w₁) + (w₁ - w₂) = s - w₂ := by ring
      rwa [heq] at hadd
    · have hsub := AddSubgroup.sub_mem _ h hw
      have heq : (s - w₂) - (w₁ - w₂) = s - w₁ := by ring
      rwa [heq] at hsub
  have h2 : s - (w₁ + 1) ∈ AddSubgroup.zmultiples (3 : ℝ) ↔
      s - (w₂ + 1) ∈ AddSubgroup.zmultiples (3 : ℝ) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hadd := AddSubgroup.add_mem _ h hw
      have heq : (s - (w₁ + 1)) + (w₁ - w₂) = s - (w₂ + 1) := by ring
      rwa [heq] at hadd
    · have hsub := AddSubgroup.sub_mem _ h hw
      have heq : (s - (w₂ + 1)) - (w₁ - w₂) = s - (w₁ + 1) := by ring
      rwa [heq] at hsub
  simp only [modThreeJump, h1, h2]

private lemma sub_mem_of_forall_modThreeJump_eq {x y : ℝ}
    (h : ∀ s : ℝ, modThreeJump x s = modThreeJump y s) :
    x - y ∈ AddSubgroup.zmultiples (3 : ℝ) := by
  have hyx : y - x ∈ AddSubgroup.zmultiples (3 : ℝ) := by
    apply sub_mem_of_modThreeJump_eq_one
    rw [h y, modThreeJump_self]
  simpa using AddSubgroup.neg_mem _ hyx

private lemma sub_mem_or_sub_mem_of_add_ge_one {u v s : ℝ}
    (h : 1 ≤ modThreeJump u s + modThreeJump v s) :
    u - s ∈ AddSubgroup.zmultiples (3 : ℝ) ∨ v - s ∈ AddSubgroup.zmultiples (3 : ℝ) := by
  by_contra hnot
  push Not at hnot
  have hu : s - u ∉ AddSubgroup.zmultiples (3 : ℝ) := fun hsu ↦
    hnot.1 (by simpa using AddSubgroup.neg_mem _ hsu)
  have hv : s - v ∉ AddSubgroup.zmultiples (3 : ℝ) := fun hsv ↦
    hnot.2 (by simpa using AddSubgroup.neg_mem _ hsv)
  have hu0 := modThreeJump_le_zero_of_notMem hu
  have hv0 := modThreeJump_le_zero_of_notMem hv
  linarith

private lemma exists_delta_indicator_floorModThreeSet_zero_jump (w s : ℝ) :
    ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      (floorModThreeSet {0} + {w}).indicator (1 : ℝ → ℝ) (s + h) -
        (floorModThreeSet {0} + {w}).indicator (1 : ℝ → ℝ) (s - h) =
        modThreeJump w s := by
  classical
  by_cases hint : s - w ∈ Set.range (Int.cast : ℤ → ℝ)
  · rcases hint with ⟨m, hm⟩
    refine ⟨1, zero_lt_one, fun h ⟨hh0, hh1⟩ ↦ ?_⟩
    have hfl_plus : ⌊s + h - w⌋ = m := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> linarith
    have hfl_minus : ⌊s - h - w⌋ = m - 1 := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · push_cast
        linarith
      · push_cast
        linarith
    rw [add_singleton_indicator_one_apply, add_singleton_indicator_one_apply]
    have hmem_plus : s + h - w ∈ floorModThreeSet {0} ↔ (3 : ℤ) ∣ m := by
      rw [mem_floorModThreeSet_iff_dvd, hfl_plus]
      simp
    have hmem_minus : s - h - w ∈ floorModThreeSet {0} ↔ (3 : ℤ) ∣ m - 1 := by
      rw [mem_floorModThreeSet_iff_dvd, hfl_minus]
      simp
    have hz1 : s - w ∈ AddSubgroup.zmultiples (3 : ℝ) ↔ (3 : ℤ) ∣ m := by
      rw [← hm, mem_zmultiples_three_real_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
      · have hk_int : k * 3 = m := by exact_mod_cast hk
        omega
      · exact_mod_cast (by omega : k * 3 = m)
    have hz2 : s - (w + 1) ∈ AddSubgroup.zmultiples (3 : ℝ) ↔ (3 : ℤ) ∣ m - 1 := by
      have hm1 : s - (w + 1) = ((m - 1 : ℤ) : ℝ) := by push_cast; linarith
      rw [hm1, mem_zmultiples_three_real_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
      · have hk_int : k * 3 = m - 1 := by exact_mod_cast hk
        omega
      · exact_mod_cast (by omega : k * 3 = m - 1)
    dsimp only [modThreeJump]
    by_cases hd0 : (3 : ℤ) ∣ m
    · have hd1 : ¬ (3 : ℤ) ∣ m - 1 := by
        rcases hd0 with ⟨k, rfl⟩
        rintro ⟨l, hl⟩
        omega
      have hp : s + h - w ∈ floorModThreeSet {0} := hmem_plus.mpr hd0
      have hm_not : s - h - w ∉ floorModThreeSet {0} := hmem_minus.not.mpr hd1
      simp [hz1.mpr hd0, hp, hm_not]
    · by_cases hd1 : (3 : ℤ) ∣ m - 1
      · have hp : s + h - w ∉ floorModThreeSet {0} := hmem_plus.not.mpr hd0
        have hm_in : s - h - w ∈ floorModThreeSet {0} := hmem_minus.mpr hd1
        have hnot1 : s - w ∉ AddSubgroup.zmultiples (3 : ℝ) := hz1.not.mpr hd0
        simp [hnot1, hz2.mpr hd1, hp, hm_in]
      · have hp : s + h - w ∉ floorModThreeSet {0} := hmem_plus.not.mpr hd0
        have hm_not : s - h - w ∉ floorModThreeSet {0} := hmem_minus.not.mpr hd1
        have hnot1 : s - w ∉ AddSubgroup.zmultiples (3 : ℝ) := hz1.not.mpr hd0
        have hnot2 : s - (w + 1) ∉ AddSubgroup.zmultiples (3 : ℝ) := hz2.not.mpr hd1
        simp [hnot1, hnot2, hp, hm_not]
  · set m : ℤ := ⌊s - w⌋
    have hlow : (m : ℝ) < s - w :=
      lt_of_le_of_ne (Int.floor_le (s - w)) fun heq ↦ hint ⟨m, heq⟩
    have hhigh : s - w < (m : ℝ) + 1 := Int.lt_floor_add_one (s - w)
    set δ : ℝ := min ((s - w) - (m : ℝ)) ((m : ℝ) + 1 - (s - w))
    have hδ : 0 < δ := lt_min (sub_pos.mpr hlow) (sub_pos.mpr hhigh)
    refine ⟨δ, hδ, fun h ⟨hh0, hhδ⟩ ↦ ?_⟩
    have hh1 : h < (s - w) - (m : ℝ) := lt_of_lt_of_le hhδ (min_le_left _ _)
    have hh2 : h < (m : ℝ) + 1 - (s - w) := lt_of_lt_of_le hhδ (min_le_right _ _)
    have hfl_plus : ⌊s + h - w⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfl_minus : ⌊s - h - w⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hsame : (s + h - w ∈ floorModThreeSet {0}) ↔ (s - h - w ∈ floorModThreeSet {0}) := by
      simp [mem_floorModThreeSet_iff, hfl_plus, hfl_minus]
    have hnot1 : s - w ∉ AddSubgroup.zmultiples (3 : ℝ) := by
      rw [mem_zmultiples_three_real_iff]
      rintro ⟨k, hk⟩
      exact hint ⟨k * 3, by push_cast; exact hk⟩
    have hnot2 : s - (w + 1) ∉ AddSubgroup.zmultiples (3 : ℝ) := by
      rw [mem_zmultiples_three_real_iff]
      rintro ⟨k, hk⟩
      exact hint ⟨k * 3 + 1, by push_cast; linarith⟩
    rw [add_singleton_indicator_one_apply, add_singleton_indicator_one_apply]
    dsimp only [modThreeJump]
    by_cases hmem : s - h - w ∈ floorModThreeSet {0}
    · simp [hnot1, hnot2, hsame.mpr hmem, hmem]
    · simp [hnot1, hnot2, hsame.not.mpr hmem, hmem]

private lemma exists_mem_Ioo_add_and_sub_mem_of_mem_residual {E : Set ℝ}
    (hE : E ∈ residual ℝ) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h ∈ Set.Ioo (0 : ℝ) δ, s + h ∈ E ∧ s - h ∈ E := by
  have hmE : IsMeagre Eᶜ := by rwa [IsMeagre, compl_compl]
  have hm_plus : IsMeagre ((fun h : ℝ ↦ s + h) ⁻¹' Eᶜ) :=
    hmE.preimage_of_isOpenMap (continuous_const.add continuous_id) (isOpenMap_add_left s)
  have hm_minus : IsMeagre (((fun h : ℝ ↦ s + h) ∘ (Neg.neg : ℝ → ℝ)) ⁻¹' Eᶜ) :=
    hmE.preimage_of_isOpenMap ((continuous_const.add continuous_id).comp continuous_neg)
      ((isOpenMap_add_left s).comp (isOpenMap_neg (G := ℝ)))
  by_contra hnone
  push Not at hnone
  apply not_isMeagre_Ioo hδ
  refine (hm_plus.union hm_minus).mono fun h hh ↦ ?_
  by_cases hp : s + h ∈ E
  · exact Or.inr (show s + -h ∉ E by simpa [sub_eq_add_neg] using hnone h hh hp)
  · exact Or.inl hp

private lemma modThreeJump_sum_eq_iff {u v c d : ℝ} :
    (∀ s : ℝ, modThreeJump u s + modThreeJump v s = modThreeJump c s + modThreeJump d s) ↔
      ((u - c ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
          v - d ∈ AddSubgroup.zmultiples (3 : ℝ)) ∨
        (u - d ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
          v - c ∈ AddSubgroup.zmultiples (3 : ℝ))) := by
  refine ⟨fun hJ ↦ ?_, ?_⟩
  · by_cases hcd : c - (d + 1) ∈ AddSubgroup.zmultiples (3 : ℝ)
    · have hdc : d - (c + 1) ∉ AddSubgroup.zmultiples (3 : ℝ) := by
        intro hmem
        have hsum := AddSubgroup.add_mem _ hcd hmem
        have heq : (c - (d + 1)) + (d - (c + 1)) = -2 := by ring
        rw [heq] at hsum
        exact two_notMem_zmultiples_three_real (by simpa using AddSubgroup.neg_mem _ hsum)
      have hge1 : 1 ≤ modThreeJump u d + modThreeJump v d := by
        have hJd := hJ d
        have hdd := modThreeJump_self d
        have hcd0 := modThreeJump_nonneg_of_notMem hdc
        linarith
      rcases sub_mem_or_sub_mem_of_add_ge_one hge1 with hud | hvd
      · refine Or.inr ⟨hud, sub_mem_of_forall_modThreeJump_eq fun s ↦ ?_⟩
        have hus := modThreeJump_congr_of_sub_mem hud s
        have hJs := hJ s
        linarith
      · refine Or.inl ⟨sub_mem_of_forall_modThreeJump_eq fun s ↦ ?_, hvd⟩
        have hvs := modThreeJump_congr_of_sub_mem hvd s
        have hJs := hJ s
        linarith
    · have hge1 : 1 ≤ modThreeJump u c + modThreeJump v c := by
        have hJc := hJ c
        have hcc := modThreeJump_self c
        have hdc0 := modThreeJump_nonneg_of_notMem hcd
        linarith
      rcases sub_mem_or_sub_mem_of_add_ge_one hge1 with huc | hvc
      · refine Or.inl ⟨huc, sub_mem_of_forall_modThreeJump_eq fun s ↦ ?_⟩
        have hus := modThreeJump_congr_of_sub_mem huc s
        have hJs := hJ s
        linarith
      · refine Or.inr ⟨sub_mem_of_forall_modThreeJump_eq fun s ↦ ?_, hvc⟩
        have hvs := modThreeJump_congr_of_sub_mem hvc s
        have hJs := hJ s
        linarith
  · rintro (⟨huc, hvd⟩ | ⟨hud, hvc⟩) s
    · rw [modThreeJump_congr_of_sub_mem huc s, modThreeJump_congr_of_sub_mem hvd s]
    · rw [modThreeJump_congr_of_sub_mem hud s, modThreeJump_congr_of_sub_mem hvc s, add_comm]

/-- For $B = \{x \in \mathbb{R} : \lfloor x \rfloor \in 3\mathbb{Z}\}$ and arbitrary shifts
$u, v, c, d \in \mathbb{R}$, the sum of characteristic functions $\mathbf{1}_{B + \{u\}} +
\mathbf{1}_{B + \{v\}}$ agrees modulo meager sets with $\mathbf{1}_{B + \{c\}} +
\mathbf{1}_{B + \{d\}}$ if and only if $\{u, v\}$ and $\{c, d\}$ represent the same multiset of
cosets modulo $3\mathbb{Z}$. -/
theorem indicator_floorModThreeSet_zero_add_residualEq_iff {u v c d : ℝ} :
    ((fun z ↦ (floorModThreeSet {0} + {u}).indicator (1 : ℝ → ℝ) z +
        (floorModThreeSet {0} + {v}).indicator (1 : ℝ → ℝ) z) =ᵇ
      (fun z ↦ (floorModThreeSet {0} + {c}).indicator (1 : ℝ → ℝ) z +
        (floorModThreeSet {0} + {d}).indicator (1 : ℝ → ℝ) z)) ↔
      ((u - c ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
          v - d ∈ AddSubgroup.zmultiples (3 : ℝ)) ∨
        (u - d ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
          v - c ∈ AddSubgroup.zmultiples (3 : ℝ))) := by
  rw [← modThreeJump_sum_eq_iff]
  refine ⟨fun heq s ↦ ?_, fun hJ ↦ ?_⟩
  · rcases exists_delta_indicator_floorModThreeSet_zero_jump u s with ⟨δu, hδu, hu⟩
    rcases exists_delta_indicator_floorModThreeSet_zero_jump v s with ⟨δv, hδv, hv⟩
    rcases exists_delta_indicator_floorModThreeSet_zero_jump c s with ⟨δc, hδc, hc⟩
    rcases exists_delta_indicator_floorModThreeSet_zero_jump d s with ⟨δd, hδd, hd⟩
    set δ : ℝ := min (min δu δv) (min δc δd)
    have hδ : 0 < δ := lt_min (lt_min hδu hδv) (lt_min hδc hδd)
    rcases exists_mem_Ioo_add_and_sub_mem_of_mem_residual heq s hδ with ⟨h, ⟨hh0, hhδ⟩, hp, hm⟩
    have hpu : h ∈ Set.Ioo (0 : ℝ) δu :=
      ⟨hh0, lt_of_lt_of_le hhδ ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hpv : h ∈ Set.Ioo (0 : ℝ) δv :=
      ⟨hh0, lt_of_lt_of_le hhδ ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hpc : h ∈ Set.Ioo (0 : ℝ) δc :=
      ⟨hh0, lt_of_lt_of_le hhδ ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hpd : h ∈ Set.Ioo (0 : ℝ) δd :=
      ⟨hh0, lt_of_lt_of_le hhδ ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hup : (floorModThreeSet {0} + {u}).indicator (1 : ℝ → ℝ) (s + h) +
        (floorModThreeSet {0} + {v}).indicator (1 : ℝ → ℝ) (s + h) =
      (floorModThreeSet {0} + {c}).indicator (1 : ℝ → ℝ) (s + h) +
        (floorModThreeSet {0} + {d}).indicator (1 : ℝ → ℝ) (s + h) := hp
    have hum : (floorModThreeSet {0} + {u}).indicator (1 : ℝ → ℝ) (s - h) +
        (floorModThreeSet {0} + {v}).indicator (1 : ℝ → ℝ) (s - h) =
      (floorModThreeSet {0} + {c}).indicator (1 : ℝ → ℝ) (s - h) +
        (floorModThreeSet {0} + {d}).indicator (1 : ℝ → ℝ) (s - h) := hm
    have ju := hu h hpu
    have jv := hv h hpv
    have jc := hc h hpc
    have jd := hd h hpd
    linarith
  · rcases modThreeJump_sum_eq_iff.mp hJ with ⟨huc, hvd⟩ | ⟨hud, hvc⟩
    · rw [floorModThreeSet_zero_translate_eq_of_sub_mem huc,
        floorModThreeSet_zero_translate_eq_of_sub_mem hvd]
    · rw [floorModThreeSet_zero_translate_eq_of_sub_mem hud,
        floorModThreeSet_zero_translate_eq_of_sub_mem hvc]
      exact Eventually.of_forall fun z ↦ add_comm _ _

/-! ### 3. First periodic three-set family `example3AFamily` -/

/-- The 3-periodic three-set family on $\mathbb{R}$ associated with residue sets $R_1 = \{0\}$,
$R_2 = \{1, 2\}$, and $R_3 = \{0, 1\}$ modulo $3$. -/
def example3AFamily : Fin 3 → Set ℝ :=
  ![floorModThreeSet {0}, floorModThreeSet {1, 2}, floorModThreeSet {0, 1}]

/-- Explicit equational unfolding of `example3AFamily`. -/
lemma example3AFamily_def :
    example3AFamily =
      ![floorModThreeSet {0}, floorModThreeSet {1, 2}, floorModThreeSet {0, 1}] := by
  rfl

@[simp]
lemma example3AFamily_zero : example3AFamily 0 = floorModThreeSet {0} := by
  rfl

@[simp]
lemma example3AFamily_one : example3AFamily 1 = floorModThreeSet {1, 2} := by
  rfl

@[simp]
lemma example3AFamily_two : example3AFamily 2 = floorModThreeSet {0, 1} := by
  rfl

/-- The union $A_1 \cup A_2 \cup A_3$ of `example3AFamily` equals $\mathbb{R}$. -/
theorem iUnion_example3AFamily : (⋃ i, example3AFamily i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ floorModThreeSet {0}
  · exact ⟨0, hx⟩
  · refine ⟨1, ?_⟩
    rw [example3AFamily_one, ← compl_floorModThreeSet_zero]
    exact hx

/-- The triple intersection $A_1 \cap A_2 \cap A_3$ of `example3AFamily` is empty. -/
theorem iInter_example3AFamily : (⋂ i, example3AFamily i) = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hx
  have h0 : x ∈ floorModThreeSet {0} := hx 0
  have h1 : x ∈ (floorModThreeSet {0})ᶜ := by
    rw [compl_floorModThreeSet_zero]
    exact hx 1
  exact h1 h0

/-- Every set in `example3AFamily` has the Baire property. -/
theorem baireMeasurableSet_example3AFamily (i : Fin 3) :
    BaireMeasurableSet (example3AFamily i) := by
  fin_cases i <;> exact baireMeasurableSet_floorModThreeSet _

/-- None of the sets in `example3AFamily` is meager in $\mathbb{R}$. -/
theorem not_isMeagre_example3AFamily (i : Fin 3) :
    ¬ IsMeagre (example3AFamily i) := by
  fin_cases i
  · exact not_isMeagre_floorModThreeSet ⟨0, rfl⟩
  · exact not_isMeagre_floorModThreeSet ⟨1, Or.inl rfl⟩
  · exact not_isMeagre_floorModThreeSet ⟨0, Or.inl rfl⟩

/-- None of the complements `(example3AFamily i)ᶜ` is meager in $\mathbb{R}$. -/
theorem not_isMeagre_compl_example3AFamily (i : Fin 3) :
    ¬ IsMeagre (example3AFamily i)ᶜ := by
  fin_cases i
  · refine not_isMeagre_compl_floorModThreeSet ⟨1, ?_⟩
    rw [mem_add_zmultiples_three_int_iff]
    rintro ⟨r, rfl, k, hk⟩
    omega
  · refine not_isMeagre_compl_floorModThreeSet ⟨0, ?_⟩
    rw [mem_add_zmultiples_three_int_iff]
    rintro ⟨r, rfl | rfl, k, hk⟩ <;> omega
  · refine not_isMeagre_compl_floorModThreeSet ⟨2, ?_⟩
    rw [mem_add_zmultiples_three_int_iff]
    rintro ⟨r, rfl | rfl, k, hk⟩ <;> omega

/-- None of the sets in `example3AFamily` is comeager in $\mathbb{R}$. -/
theorem example3AFamily_notMem_residual (i : Fin 3) :
    example3AFamily i ∉ residual ℝ := by
  intro hres
  exact not_isMeagre_compl_example3AFamily i (by rwa [IsMeagre, compl_compl])

/-- Every set in `example3AFamily` has isolated boundary points:
`derivedSet (frontier (example3AFamily i)) = ∅`. -/
theorem derivedSet_frontier_example3AFamily_eq_empty (i : Fin 3) :
    derivedSet (frontier (example3AFamily i)) = ∅ := by
  fin_cases i <;> exact derivedSet_frontier_floorModThreeSet_eq_empty _

private lemma sum_fin_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private lemma example3AFamily_two_eq_compl_add_neg_one :
    example3AFamily 2 = (floorModThreeSet {0} + {(-1 : ℝ)})ᶜ := by
  rw [example3AFamily_two, floorModThreeSet_zero_add_neg_one, compl_floorModThreeSet_two]

private lemma sum_indicator_example3AFamily_shift (x : Fin 3 → ℝ) (z : ℝ) :
    (∑ i, (example3AFamily i + {x i}).indicator (1 : ℝ → ℝ) z) =
      2 + (floorModThreeSet {0} + {x 0}).indicator (1 : ℝ → ℝ) z -
        (floorModThreeSet {0} + {x 1}).indicator (1 : ℝ → ℝ) z -
        (floorModThreeSet {0} + {x 2 - 1}).indicator (1 : ℝ → ℝ) z := by
  rw [sum_fin_three, example3AFamily_zero, example3AFamily_one,
    ← compl_floorModThreeSet_zero, compl_add_singleton, compl_indicator_one_apply,
    example3AFamily_two_eq_compl_add_neg_one, compl_add_singleton,
    add_singleton_add_singleton, compl_indicator_one_apply]
  have hx2 : (-1 : ℝ) + x 2 = x 2 - 1 := by ring
  rw [hx2]
  ring

private lemma sum_indicator_example3AFamily (z : ℝ) :
    (∑ i, (example3AFamily i).indicator (1 : ℝ → ℝ) z) =
      2 - (floorModThreeSet {0} + {(-1 : ℝ)}).indicator (1 : ℝ → ℝ) z := by
  have h := sum_indicator_example3AFamily_shift 0 z
  simp only [Pi.zero_apply, add_singleton_zero, zero_sub] at h
  linarith

/-- Sharp characterization of $\mathcal{D}(A_1, A_2, A_3)$ for `example3AFamily`: a shift tuple
$x \in \mathbb{R}^3$ preserves $\mathbf{1}_{A_1} + \mathbf{1}_{A_2} + \mathbf{1}_{A_3}$ modulo
meager sets if and only if $(x_2 - x_1 \in 3\mathbb{Z} \wedge x_3 \in 3\mathbb{Z})$ or
$(x_2 + 1 \in 3\mathbb{Z} \wedge x_3 - x_1 - 1 \in 3\mathbb{Z})$. -/
theorem meagreRelSet_example3AFamily_eq :
    meagreRelSet example3AFamily =
      {x : Fin 3 → ℝ |
        (x 1 - x 0 ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
          x 2 ∈ AddSubgroup.zmultiples (3 : ℝ)) ∨
        (x 1 + 1 ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
          x 2 - x 0 - 1 ∈ AddSubgroup.zmultiples (3 : ℝ))} := by
  ext x
  rw [mem_meagreRelSet_iff, Set.mem_ofPred_eq]
  have heq : ((fun z ↦ ∑ i, (example3AFamily i + {x i}).indicator (1 : ℝ → ℝ) z) =ᵇ
      (fun z ↦ ∑ i, (example3AFamily i).indicator (1 : ℝ → ℝ) z)) ↔
    ((fun z ↦ (floorModThreeSet {0} + {x 0}).indicator (1 : ℝ → ℝ) z +
        (floorModThreeSet {0} + {(-1 : ℝ)}).indicator (1 : ℝ → ℝ) z) =ᵇ
      (fun z ↦ (floorModThreeSet {0} + {x 1}).indicator (1 : ℝ → ℝ) z +
        (floorModThreeSet {0} + {x 2 - 1}).indicator (1 : ℝ → ℝ) z)) := by
    rw [Filter.EventuallyEq, Filter.EventuallyEq]
    refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
    rw [sum_indicator_example3AFamily_shift, sum_indicator_example3AFamily]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, indicator_floorModThreeSet_zero_add_residualEq_iff]
  have h1 : x 0 - x 1 ∈ AddSubgroup.zmultiples (3 : ℝ) ↔
      x 1 - x 0 ∈ AddSubgroup.zmultiples (3 : ℝ) := by
    refine ⟨fun h ↦ by simpa using AddSubgroup.neg_mem _ h,
      fun h ↦ by simpa using AddSubgroup.neg_mem _ h⟩
  have h2 : (-1 : ℝ) - (x 2 - 1) ∈ AddSubgroup.zmultiples (3 : ℝ) ↔
      x 2 ∈ AddSubgroup.zmultiples (3 : ℝ) := by
    have heq2 : (-1 : ℝ) - (x 2 - 1) = -x 2 := by ring
    rw [heq2, AddSubgroup.neg_mem_iff]
  have h3 : x 0 - (x 2 - 1) ∈ AddSubgroup.zmultiples (3 : ℝ) ↔
      x 2 - x 0 - 1 ∈ AddSubgroup.zmultiples (3 : ℝ) := by
    have heq3 : x 0 - (x 2 - 1) = -(x 2 - x 0 - 1) := by ring
    rw [heq3, AddSubgroup.neg_mem_iff]
  have h4 : (-1 : ℝ) - x 1 ∈ AddSubgroup.zmultiples (3 : ℝ) ↔
      x 1 + 1 ∈ AddSubgroup.zmultiples (3 : ℝ) := by
    have heq4 : (-1 : ℝ) - x 1 = -(x 1 + 1) := by ring
    rw [heq4, AddSubgroup.neg_mem_iff]
  rw [h1, h2, h3, h4, and_comm (a := x 2 - x 0 - 1 ∈ _)]

/-- The tuple $(1, -1, 0) \in (3\mathbb{Z} + 1) \times (3\mathbb{Z} - 1) \times 3\mathbb{Z}$ does
not belong to `meagreRelSet example3AFamily`. -/
theorem one_neg_one_zero_notMem_meagreRelSet_example3AFamily :
    ![(1 : ℝ), -1, 0] ∉ meagreRelSet example3AFamily := by
  rw [meagreRelSet_example3AFamily_eq, Set.mem_ofPred_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rintro (⟨h1, -⟩ | ⟨-, h2⟩)
  · have heq : (-1 : ℝ) - 1 = -2 := by ring
    rw [heq, AddSubgroup.neg_mem_iff] at h1
    exact two_notMem_zmultiples_three_real h1
  · have heq : (0 : ℝ) - 1 - 1 = -2 := by ring
    rw [heq, AddSubgroup.neg_mem_iff] at h2
    exact two_notMem_zmultiples_three_real h2

/-- Disproof of the discrete-coset formula $(3\mathbb{Z})^3 \cup ((3\mathbb{Z} + 1) \times
(3\mathbb{Z} - 1) \times 3\mathbb{Z})$ for `meagreRelSet example3AFamily`. -/
theorem meagreRelSet_example3AFamily_ne_union_cosets :
    meagreRelSet example3AFamily ≠
      {x : Fin 3 → ℝ | ∀ i, x i ∈ (AddSubgroup.zmultiples (3 : ℝ) : Set ℝ)} ∪
        {x : Fin 3 → ℝ | x 0 - 1 ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
          x 1 + 1 ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
          x 2 ∈ AddSubgroup.zmultiples (3 : ℝ)} := by
  intro heq
  apply one_neg_one_zero_notMem_meagreRelSet_example3AFamily
  rw [heq]
  refine Or.inr ?_
  simp

/-- Because `example3AFamily 0` and `example3AFamily 1` partition $\mathbb{R}$, every tuple
$(t, t, 0)$ with $t \in \mathbb{R}$ belongs to `meagreRelSet example3AFamily`. -/
theorem pair_zero_mem_meagreRelSet_example3AFamily (t : ℝ) :
    ![t, t, 0] ∈ meagreRelSet example3AFamily := by
  rw [meagreRelSet_example3AFamily_eq, Set.mem_ofPred_eq]
  exact Or.inl ⟨by simp, by simp⟩

/-- The origin $(0, 0, 0)$ is an accumulation point of `meagreRelSet example3AFamily`. -/
theorem zero_mem_derivedSet_meagreRelSet_example3AFamily :
    (0 : Fin 3 → ℝ) ∈ derivedSet (meagreRelSet example3AFamily) := by
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  let φ : ℝ → Fin 3 → ℝ := fun t ↦ ![t, t, 0]
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_id
    · exact continuous_const
  have hφ0 : φ 0 = 0 := by
    ext i
    fin_cases i <;> rfl
  have hpre : φ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hφ_cont.continuousAt.preimage_mem_nhds (hφ0 ▸ hU)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  refine ⟨φ (ε / 2), ⟨hball hmem, pair_zero_mem_meagreRelSet_example3AFamily (ε / 2)⟩, ?_⟩
  intro hzero
  have h0eq : φ (ε / 2) 0 = 0 := congrFun hzero 0
  dsimp only [φ] at h0eq
  simp only [Matrix.cons_val_zero] at h0eq
  linarith

/-- Explicit negation of $(0, 0, 0) \notin \mathcal{D}(A_1, A_2, A_3)'$ for `example3AFamily`. -/
theorem not_zero_notMem_derivedSet_meagreRelSet_example3AFamily :
    ¬ ((0 : Fin 3 → ℝ) ∉ derivedSet (meagreRelSet example3AFamily)) :=
  not_not.mpr zero_mem_derivedSet_meagreRelSet_example3AFamily

/-- Inside the open unit ball around $0 \in \mathbb{R}^3$, `meagreRelSet example3AFamily` consists
precisely of the line segment $\{(t, t, 0) : |t| < 1\}$. -/
theorem meagreRelSet_example3AFamily_inter_ball_zero_one :
    meagreRelSet example3AFamily ∩ Metric.ball 0 1 =
      {x : Fin 3 → ℝ | |x 0| < 1 ∧ x 1 = x 0 ∧ x 2 = 0} := by
  ext x
  rw [Set.mem_inter_iff, meagreRelSet_example3AFamily_eq, Set.mem_ofPred_eq,
    Metric.mem_ball, dist_pi_lt_iff zero_lt_one, Set.mem_ofPred_eq]
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨h10, hx2⟩ | ⟨hx1, -⟩, hnorm⟩
    · have h0 := hnorm 0
      have h1 := hnorm 1
      have h2 := hnorm 2
      have hdiff_lt : |x 1 - x 0| < 3 := by
        calc |x 1 - x 0| ≤ |x 1| + |x 0| := abs_sub _ _
          _ < 3 := by linarith
      have hx10_eq : x 1 - x 0 = 0 := eq_zero_of_mem_zmultiples_three_of_abs_lt h10 hdiff_lt
      have hx2_eq : x 2 = 0 :=
        eq_zero_of_mem_zmultiples_three_of_abs_lt hx2 (by linarith)
      exact ⟨h0, by linarith, hx2_eq⟩
    · exfalso
      have h1 := hnorm 1
      rw [abs_lt] at h1
      have hlt : |x 1 + 1| < 3 := by
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      have heq0 : x 1 + 1 = 0 := eq_zero_of_mem_zmultiples_three_of_abs_lt hx1 hlt
      linarith
  · rintro ⟨hx0, hx1, hx2⟩
    refine ⟨Or.inl ⟨by simp [hx1], by simp [hx2]⟩, fun i ↦ ?_⟩
    fin_cases i
    · exact hx0
    · change |x 1| < 1
      rwa [hx1]
    · change |x 2| < 1
      simp [hx2]

/-- Every element of `meagreRelSet example3AFamily` inside the open unit ball around $0$ has third
coordinate $x_2 = 0$. -/
theorem apply_two_eq_zero_of_mem_meagreRelSet_example3AFamily_of_mem_ball {x : Fin 3 → ℝ}
    (hx : x ∈ meagreRelSet example3AFamily) (hball : x ∈ Metric.ball 0 1) :
    x 2 = 0 := by
  have hmem : x ∈ meagreRelSet example3AFamily ∩ Metric.ball 0 1 := ⟨hx, hball⟩
  rw [meagreRelSet_example3AFamily_inter_ball_zero_one] at hmem
  exact hmem.2.2

/-- The principal diagonal $\Delta_3$ is not contained in `meagreRelSet example3AFamily`. -/
theorem not_principalDiag_subset_meagreRelSet_example3AFamily :
    ¬ principalDiag ℝ 3 ⊆ meagreRelSet example3AFamily := by
  intro hsub
  have hmem := hsub (const_mem_principalDiag (k := 3) (1 : ℝ))
  rw [meagreRelSet_example3AFamily_eq, Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨-, h1⟩ | ⟨h2, -⟩
  · exact one_notMem_zmultiples_three_real h1
  · exact two_notMem_zmultiples_three_real (by simpa [one_add_one_eq_two] using h2)

/-! ### 4. Second periodic three-set family `example3BFamily` -/

/-- The 3-periodic three-set family on $\mathbb{R}$ associated with residue sets $R_1 = \{0, 1\}$,
$R_2 = \{0, 2\}$, and $R_3 = \{1, 2\}$ modulo $3$. -/
def example3BFamily : Fin 3 → Set ℝ :=
  ![floorModThreeSet {0, 1}, floorModThreeSet {0, 2}, floorModThreeSet {1, 2}]

/-- Explicit equational unfolding of `example3BFamily`. -/
lemma example3BFamily_def :
    example3BFamily =
      ![floorModThreeSet {0, 1}, floorModThreeSet {0, 2}, floorModThreeSet {1, 2}] := by
  rfl

@[simp]
lemma example3BFamily_zero : example3BFamily 0 = floorModThreeSet {0, 1} := by
  rfl

@[simp]
lemma example3BFamily_one : example3BFamily 1 = floorModThreeSet {0, 2} := by
  rfl

@[simp]
lemma example3BFamily_two : example3BFamily 2 = floorModThreeSet {1, 2} := by
  rfl

/-- The union $A_1 \cup A_2 \cup A_3$ of `example3BFamily` equals $\mathbb{R}$. -/
theorem iUnion_example3BFamily : (⋃ i, example3BFamily i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ floorModThreeSet {0, 1}
  · exact ⟨0, hx⟩
  · refine ⟨1, ?_⟩
    rw [example3BFamily_one, floorModThreeSet_insert]
    refine Or.inr ?_
    rw [← compl_floorModThreeSet_two] at hx
    exact not_not.mp hx

/-- The triple intersection $A_1 \cap A_2 \cap A_3$ of `example3BFamily` is empty. -/
theorem iInter_example3BFamily : (⋂ i, example3BFamily i) = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hx
  rcases mem_floorModThreeSet_iff_dvd.mp (hx 0) with ⟨r0, hr0, k0, hk0⟩
  rcases mem_floorModThreeSet_iff_dvd.mp (hx 1) with ⟨r1, hr1, k1, hk1⟩
  rcases mem_floorModThreeSet_iff_dvd.mp (hx 2) with ⟨r2, hr2, k2, hk2⟩
  rcases hr0 with rfl | rfl <;> rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;> omega

/-- Every set in `example3BFamily` has the Baire property. -/
theorem baireMeasurableSet_example3BFamily (i : Fin 3) :
    BaireMeasurableSet (example3BFamily i) := by
  fin_cases i <;> exact baireMeasurableSet_floorModThreeSet _

/-- None of the sets in `example3BFamily` is meager in $\mathbb{R}$. -/
theorem not_isMeagre_example3BFamily (i : Fin 3) :
    ¬ IsMeagre (example3BFamily i) := by
  fin_cases i
  · exact not_isMeagre_floorModThreeSet ⟨0, Or.inl rfl⟩
  · exact not_isMeagre_floorModThreeSet ⟨0, Or.inl rfl⟩
  · exact not_isMeagre_floorModThreeSet ⟨1, Or.inl rfl⟩

/-- None of the complements `(example3BFamily i)ᶜ` is meager in $\mathbb{R}$. -/
theorem not_isMeagre_compl_example3BFamily (i : Fin 3) :
    ¬ IsMeagre (example3BFamily i)ᶜ := by
  fin_cases i
  · refine not_isMeagre_compl_floorModThreeSet ⟨2, ?_⟩
    rw [mem_add_zmultiples_three_int_iff]
    rintro ⟨r, rfl | rfl, k, hk⟩ <;> omega
  · refine not_isMeagre_compl_floorModThreeSet ⟨1, ?_⟩
    rw [mem_add_zmultiples_three_int_iff]
    rintro ⟨r, rfl | rfl, k, hk⟩ <;> omega
  · refine not_isMeagre_compl_floorModThreeSet ⟨0, ?_⟩
    rw [mem_add_zmultiples_three_int_iff]
    rintro ⟨r, rfl | rfl, k, hk⟩ <;> omega

/-- None of the sets in `example3BFamily` is comeager in $\mathbb{R}$. -/
theorem example3BFamily_notMem_residual (i : Fin 3) :
    example3BFamily i ∉ residual ℝ := by
  intro hres
  exact not_isMeagre_compl_example3BFamily i (by rwa [IsMeagre, compl_compl])

/-- Every set in `example3BFamily` has isolated boundary points:
`derivedSet (frontier (example3BFamily i)) = ∅`. -/
theorem derivedSet_frontier_example3BFamily_eq_empty (i : Fin 3) :
    derivedSet (frontier (example3BFamily i)) = ∅ := by
  fin_cases i <;> exact derivedSet_frontier_floorModThreeSet_eq_empty _

private lemma sum_indicator_floorModThreeSet_zero_one_two (w : ℝ) :
    (floorModThreeSet {0} + {(2 : ℝ)}).indicator (1 : ℝ → ℝ) w +
      (floorModThreeSet {0} + {(1 : ℝ)}).indicator (1 : ℝ → ℝ) w +
      (floorModThreeSet {0}).indicator (1 : ℝ → ℝ) w = 1 := by
  classical
  rw [floorModThreeSet_zero_add_two, floorModThreeSet_zero_add_one]
  have hmod : ⌊w⌋ % 3 = 0 ∨ ⌊w⌋ % 3 = 1 ∨ ⌊w⌋ % 3 = 2 := by omega
  rcases hmod with h | h | h <;>
    · simp only [Set.indicator_apply, Pi.one_apply, mem_floorModThreeSet_singleton_iff, h]
      norm_num

private lemma sum_indicator_floorModThreeSet_shifted (t z : ℝ) :
    (floorModThreeSet {0} + {2 + t}).indicator (1 : ℝ → ℝ) z +
      (floorModThreeSet {0} + {1 + t}).indicator (1 : ℝ → ℝ) z +
      (floorModThreeSet {0} + {t}).indicator (1 : ℝ → ℝ) z = 1 := by
  rw [← add_singleton_add_singleton (floorModThreeSet {0}) 2 t,
    ← add_singleton_add_singleton (floorModThreeSet {0}) 1 t,
    add_singleton_indicator_one_apply (floorModThreeSet {0} + {2}) t z,
    add_singleton_indicator_one_apply (floorModThreeSet {0} + {1}) t z,
    add_singleton_indicator_one_apply (floorModThreeSet {0}) t z]
  exact sum_indicator_floorModThreeSet_zero_one_two (z - t)

/-- Exact characterization of $\mathcal{D}(A_1, A_2, A_3)$ for `example3BFamily`:
$\mathcal{D}(A_1, A_2, A_3) = \Delta_3 + \{0\} \times ((3\mathbb{Z})^2 \cup
((3\mathbb{Z} - 1) \times (3\mathbb{Z} + 1)))$. -/
theorem meagreRelSet_example3BFamily_eq :
    meagreRelSet example3BFamily =
      principalDiag ℝ 3 +
        prependZero 3 ''
          ({y : Fin 2 → ℝ | ∀ j, y j ∈ AddSubgroup.zmultiples (3 : ℝ)} ∪
            {y : Fin 2 → ℝ |
              y 0 + 1 ∈ AddSubgroup.zmultiples (3 : ℝ) ∧
              y 1 - 1 ∈ AddSubgroup.zmultiples (3 : ℝ)}) := by
  have hcompl0 : (example3BFamily 0)ᶜ = floorModThreeSet {0} + {(2 : ℝ)} := by
    rw [example3BFamily_zero, ← compl_floorModThreeSet_two, compl_compl,
      floorModThreeSet_zero_add_two]
  have hcompl1 : (example3BFamily 1)ᶜ = floorModThreeSet {0} + {(1 : ℝ)} := by
    rw [example3BFamily_one, ← compl_floorModThreeSet_one, compl_compl,
      floorModThreeSet_zero_add_one]
  have hcompl2 : (example3BFamily 2)ᶜ = floorModThreeSet {0} := by
    rw [example3BFamily_two, ← compl_floorModThreeSet_zero, compl_compl]
  rw [← meagreRelSet_compl]
  ext x
  rw [mem_meagreRelSet_iff, mem_principalDiag_add_image_prependZero_iff (by decide : 1 ≤ 3)]
  have heq : ((fun z ↦ ∑ i : Fin 3, ((example3BFamily i)ᶜ + {x i}).indicator (1 : ℝ → ℝ) z) =ᵇ
      (fun z ↦ ∑ i : Fin 3, (example3BFamily i)ᶜ.indicator (1 : ℝ → ℝ) z)) ↔
    ((fun z ↦ (floorModThreeSet {0} + {1 + x 1}).indicator (1 : ℝ → ℝ) z +
        (floorModThreeSet {0} + {x 2}).indicator (1 : ℝ → ℝ) z) =ᵇ
      (fun z ↦ (floorModThreeSet {0} + {1 + x 0}).indicator (1 : ℝ → ℝ) z +
        (floorModThreeSet {0} + {x 0}).indicator (1 : ℝ → ℝ) z)) := by
    rw [Filter.EventuallyEq, Filter.EventuallyEq]
    refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
    rw [sum_fin_three, sum_fin_three, hcompl0, hcompl1, hcompl2,
      add_singleton_add_singleton, add_singleton_add_singleton,
      sum_indicator_floorModThreeSet_zero_one_two z]
    have hsh := sum_indicator_floorModThreeSet_shifted (x 0) z
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, indicator_floorModThreeSet_zero_add_residualEq_iff]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.forall_fin_two, tailFamily_apply]
  have hsub1 : (1 + x 1) - (1 + x 0) = x 1 - x 0 := by ring
  have hsub2 : (1 + x 1) - x 0 = x 1 - x 0 + 1 := by ring
  have hsub3 : x 2 - (1 + x 0) = x 2 - x 0 - 1 := by ring
  rw [hsub1, hsub2, hsub3]
  rfl

/-- The principal diagonal $\Delta_3$ is contained in `meagreRelSet example3BFamily`. -/
theorem principalDiag_subset_meagreRelSet_example3BFamily :
    principalDiag ℝ 3 ⊆ meagreRelSet example3BFamily := by
  intro x hx
  rw [meagreRelSet_example3BFamily_eq,
    mem_principalDiag_add_image_prependZero_iff (by decide : 1 ≤ 3)]
  rcases mem_principalDiag_iff.mp hx with ⟨t, rfl⟩
  exact Or.inl fun j ↦ by simp

/-- The origin $(0, 0, 0)$ belongs to the derived set of `meagreRelSet example3BFamily`. -/
theorem zero_mem_derivedSet_meagreRelSet_example3BFamily :
    (0 : Fin 3 → ℝ) ∈ derivedSet (meagreRelSet example3BFamily) := by
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  let φ : ℝ → Fin 3 → ℝ := fun t _ ↦ t
  have hφ_cont : Continuous φ := continuous_pi fun _ ↦ continuous_id
  have hφ0 : φ 0 = 0 := rfl
  have hpre : φ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hφ_cont.continuousAt.preimage_mem_nhds (hφ0 ▸ hU)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  refine ⟨φ (ε / 2),
    ⟨hball hmem, principalDiag_subset_meagreRelSet_example3BFamily (const_mem_principalDiag _)⟩, ?_⟩
  intro hzero
  have h0eq : φ (ε / 2) 0 = 0 := congrFun hzero 0
  dsimp only [φ] at h0eq
  linarith

/-- Although $\Delta_3 \subseteq \mathcal{D}(A_1, A_2, A_3)$, `example3BFamily` is not a partition
of $\mathbb{R}$ modulo meager sets. -/
theorem not_isModMeagrePartition_example3BFamily :
    ¬ IsModMeagrePartition example3BFamily := by
  rw [isModMeagrePartition_iff]
  rintro ⟨-, hdisj⟩
  have hm : IsMeagre (example3BFamily 0 ∩ example3BFamily 1) :=
    hdisj (by decide : (0 : Fin 3) ≠ 1)
  have hsub : floorModThreeSet {0} ⊆ example3BFamily 0 ∩ example3BFamily 1 := by
    intro x hx
    rw [Set.mem_inter_iff, example3BFamily_zero, example3BFamily_one,
      floorModThreeSet_insert, floorModThreeSet_insert]
    exact ⟨Or.inl hx, Or.inl hx⟩
  exact not_isMeagre_floorModThreeSet ⟨0, rfl⟩ (hm.mono hsub)

/-- The canonical three-part periodic partition $(B_1, B_2, B_3)$ of $\mathbb{R}$ given by residue
classes $\{1\}$, $\{0\}$, and $\{2\}$ modulo $3$, satisfying $A_1 = B_1 \cup B_2$,
$A_2 = B_2 \cup B_3$, and $A_3 = B_3 \cup B_1$ for `example3BFamily`. -/
def modThreePartitionFamily : Fin 3 → Set ℝ :=
  ![floorModThreeSet {1}, floorModThreeSet {0}, floorModThreeSet {2}]

/-- Explicit equational unfolding of `modThreePartitionFamily`. -/
lemma modThreePartitionFamily_def :
    modThreePartitionFamily =
      ![floorModThreeSet {1}, floorModThreeSet {0}, floorModThreeSet {2}] := by
  rfl

@[simp]
lemma modThreePartitionFamily_zero : modThreePartitionFamily 0 = floorModThreeSet {1} := by
  rfl

@[simp]
lemma modThreePartitionFamily_one : modThreePartitionFamily 1 = floorModThreeSet {0} := by
  rfl

@[simp]
lemma modThreePartitionFamily_two : modThreePartitionFamily 2 = floorModThreeSet {2} := by
  rfl

private lemma inter_floorModThreeSet_singleton_eq_empty {a b : ℤ}
    (hab : (a - b) % 3 ≠ 0) :
    floorModThreeSet {a} ∩ floorModThreeSet {b} = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hxa, hxb⟩
  rcases mem_floorModThreeSet_iff_dvd.mp hxa with ⟨_, rfl, k1, hk1⟩
  rcases mem_floorModThreeSet_iff_dvd.mp hxb with ⟨_, rfl, k2, hk2⟩
  omega

/-- `modThreePartitionFamily` forms a partition of $\mathbb{R}$ modulo meager sets. -/
theorem isModMeagrePartition_modThreePartitionFamily :
    IsModMeagrePartition modThreePartitionFamily := by
  rw [isModMeagrePartition_iff]
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · have huniv : (⋃ i, modThreePartitionFamily i) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ floorModThreeSet ({0, 1, 2} : Set ℤ) := by
        rw [floorModThreeSet_zero_one_two]
        exact Set.mem_univ x
      rw [floorModThreeSet_insert, floorModThreeSet_insert] at hx
      rcases hx with h0 | h1 | h2
      · exact ⟨1, h0⟩
      · exact ⟨0, h1⟩
      · exact ⟨2, h2⟩
    rw [huniv]
    exact Filter.univ_mem
  · dsimp only
    have hemp : modThreePartitionFamily i ∩ modThreePartitionFamily j = ∅ := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact inter_floorModThreeSet_singleton_eq_empty (by decide)
      · exact inter_floorModThreeSet_singleton_eq_empty (by decide)
      · exact inter_floorModThreeSet_singleton_eq_empty (by decide)
      · exact (hij rfl).elim
      · exact inter_floorModThreeSet_singleton_eq_empty (by decide)
      · exact inter_floorModThreeSet_singleton_eq_empty (by decide)
      · exact inter_floorModThreeSet_singleton_eq_empty (by decide)
      · exact (hij rfl).elim
    rw [hemp]
    exact IsMeagre.empty

/-- Exact union identity $A_1 = B_1 \cup B_2$ for `example3BFamily` and
`modThreePartitionFamily`. -/
theorem example3BFamily_zero_eq_union :
    example3BFamily 0 = modThreePartitionFamily 0 ∪ modThreePartitionFamily 1 := by
  rw [example3BFamily_zero, modThreePartitionFamily_zero, modThreePartitionFamily_one,
    floorModThreeSet_insert, Set.union_comm]

/-- Exact union identity $A_2 = B_2 \cup B_3$ for `example3BFamily` and
`modThreePartitionFamily`. -/
theorem example3BFamily_one_eq_union :
    example3BFamily 1 = modThreePartitionFamily 1 ∪ modThreePartitionFamily 2 := by
  rw [example3BFamily_one, modThreePartitionFamily_one, modThreePartitionFamily_two,
    floorModThreeSet_insert]

/-- Exact union identity $A_3 = B_3 \cup B_1$ for `example3BFamily` and
`modThreePartitionFamily`. -/
theorem example3BFamily_two_eq_union :
    example3BFamily 2 = modThreePartitionFamily 2 ∪ modThreePartitionFamily 0 := by
  rw [example3BFamily_two, modThreePartitionFamily_two, modThreePartitionFamily_zero,
    floorModThreeSet_insert, Set.union_comm]

/-- There exists a partition $\{B_1, B_2, B_3\}$ of $\mathbb{R}$ modulo meager sets such that
$A_1 =_b B_1 \cup B_2$, $A_2 =_b B_2 \cup B_3$, and $A_3 =_b B_3 \cup B_1$ for `example3BFamily`. -/
theorem exists_isModMeagrePartition_example3BFamily :
    ∃ B : Fin 3 → Set ℝ, IsModMeagrePartition B ∧
      (example3BFamily 0 =ᵇ B 0 ∪ B 1) ∧
      (example3BFamily 1 =ᵇ B 1 ∪ B 2) ∧
      (example3BFamily 2 =ᵇ B 2 ∪ B 0) :=
  ⟨modThreePartitionFamily, isModMeagrePartition_modThreePartitionFamily,
    example3BFamily_zero_eq_union ▸ EventuallyEqSet.rfl,
    example3BFamily_one_eq_union ▸ EventuallyEqSet.rfl,
    example3BFamily_two_eq_union ▸ EventuallyEqSet.rfl⟩

/-- The pairwise intersections $(A_1 \cap A_2, A_2 \cap A_3, A_1 \cap A_3)$ of `example3BFamily`
form a partition of $\mathbb{R}$ modulo meager sets. -/
theorem isModMeagrePartition_pairwiseInter_example3BFamily :
    IsModMeagrePartition
      ![example3BFamily 0 ∩ example3BFamily 1,
        example3BFamily 1 ∩ example3BFamily 2,
        example3BFamily 0 ∩ example3BFamily 2] := by
  have heq :
      ![example3BFamily 0 ∩ example3BFamily 1,
        example3BFamily 1 ∩ example3BFamily 2,
        example3BFamily 0 ∩ example3BFamily 2] =
      fun i ↦ modThreePartitionFamily (![1, 2, 0] i) := by
    ext i x
    fin_cases i
    · change x ∈ example3BFamily 0 ∩ example3BFamily 1 ↔ x ∈ modThreePartitionFamily 1
      simp only [Set.mem_inter_iff, example3BFamily_zero, example3BFamily_one,
        modThreePartitionFamily_one, mem_floorModThreeSet_pair_iff,
        mem_floorModThreeSet_singleton_iff]
      omega
    · change x ∈ example3BFamily 1 ∩ example3BFamily 2 ↔ x ∈ modThreePartitionFamily 2
      simp only [Set.mem_inter_iff, example3BFamily_one, example3BFamily_two,
        modThreePartitionFamily_two, mem_floorModThreeSet_pair_iff,
        mem_floorModThreeSet_singleton_iff]
      omega
    · change x ∈ example3BFamily 0 ∩ example3BFamily 2 ↔ x ∈ modThreePartitionFamily 0
      simp only [Set.mem_inter_iff, example3BFamily_zero, example3BFamily_two,
        modThreePartitionFamily_zero, mem_floorModThreeSet_pair_iff,
        mem_floorModThreeSet_singleton_iff]
      omega
  rw [heq, isModMeagrePartition_iff]
  rcases isModMeagrePartition_iff.mp isModMeagrePartition_modThreePartitionFamily with
    ⟨hcov, hdisj⟩
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · have huniv : (⋃ i : Fin 3, modThreePartitionFamily (![1, 2, 0] i)) =
        ⋃ i : Fin 3, modThreePartitionFamily i := by
      ext x
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨![1, 2, 0] i, hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      fin_cases j
      · exact ⟨2, hj⟩
      · exact ⟨0, hj⟩
      · exact ⟨1, hj⟩
    rwa [huniv]
  · refine hdisj ?_
    fin_cases i <;> fin_cases j <;> simp_all

end Papers.arxiv_2607_23113

end
