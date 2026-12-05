module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nahidul Hasan Sabit, Faija Anjum,
   "Stability of Partitions Induced by Nearest-Center Assignment Under Perturbations",
   arXiv:2604.15578, https://arxiv.org/abs/2604.15578. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Preliminaries: Partitions, Partition Distance, Perturbations, and Stability Radius

Foundational definitions, metric properties, and combinatorial assignment-switching bounds for
clustering-induced partitions on finite labeled sets `[n] = Fin n` and labeled point configurations
in `EuclideanSpace ℝ (Fin d)`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_15578.IndexPartition`: finite partitions of `Finset.univ : Finset (Fin n)`,
  with block co-membership equivalence `part_eq_part_iff_exists_mem_parts`.
- `Papers.arxiv_2604_15578.partitionIndicator`: pairwise co-membership indicator `1_P(i, j)`.
- `Papers.arxiv_2604_15578.disagreeingPairs`: ordered pairs `(i, j)` with `i < j` on which
  `partitionIndicator` differs between two partitions.
- `Papers.arxiv_2604_15578.partitionDist`: normalized pairwise disagreement metric `d(P, Q)`.
- `Papers.arxiv_2604_15578.PointConfig`, `Papers.arxiv_2604_15578.ClusteringRule`: labeled
  point configurations `(Fin n → EuclideanSpace ℝ (Fin d))` (with sup-norm characterization
  `norm_sub_eq_sup'`) and clustering maps into partitions.
- `Papers.arxiv_2604_15578.stabilityRadius`: `ℝ≥0∞`-valued stability radius `r(X, A)`, defined
  as the supremum over real perturbation thresholds `ε ≥ 0` and proved equal to the `ℝ≥0∞`
  perturbation supremum in `stabilityRadius_eq_sSup_ennreal`.
- `Papers.arxiv_2604_15578.partitionOfAssign`, `Papers.arxiv_2604_15578.switchedIndexSet`:
  partition induced by a cluster-index assignment and the set of indices whose assignment changes,
  together with `card_disagreeingPairs_partitionOfAssign_le`,
  `partitionDist_partitionOfAssign_le_two_mul_div_n`, and `partitionDist_partitionOfAssign_le_min`.

## Source correspondence

From `main.tex` (`arXiv:2604.15578`, Section 3, Section 8.3, and
Appendix A.2):
- Section 3, Definition (Partition): `IndexPartition`, `part_eq_part_iff_exists_mem_parts`,
  `partitionOfAssign`.
- Section 3, Definition (Clustering rule): `ClusteringRule`.
- Section 3, Definition (Partition distance): `partitionIndicator`, `disagreeingPairs`,
  `partitionDist`, `partitionDist_nonneg`, `partitionDist_le_one`, `partitionDist_self`,
  `partitionDist_comm`, `partitionDist_eq_zero_iff`, `partitionDist_triangle`.
- Section 3, Definition (Perturbation): `PointConfig`, `norm_sub_le_iff`, `norm_apply_sub_le`,
  `norm_sub_eq_sup'`.
- Section 3, Definition (Stability radius): `stabilityRadius`, `stabilityRadius_eq_sSup_ennreal`,
  `le_stabilityRadius_of_forall_lt`, `eq_of_enorm_sub_lt_stabilityRadius`,
  `eq_of_ofReal_norm_sub_lt_stabilityRadius`.
- Section 8.3 Proposition & Appendix A.2 Lemma (Partition distance bound from switched indices):
  `switchedIndexSet`, `card_disagreeingPairs_partitionOfAssign_le`,
  `partitionDist_partitionOfAssign_le_two_mul_div_n`, `partitionDist_partitionOfAssign_le_min`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2604_15578

/-! ### Partitions of `[n]` and Partition Distance -/

/-- A partition of the finite labeled index set `Fin n` into nonempty pairwise disjoint blocks,
represented via Mathlib's `Finpartition (Finset.univ : Finset (Fin n))`. -/
abbrev IndexPartition (n : ℕ) :=
  Finpartition (Finset.univ : Finset (Fin n))

/-- Two indices `i, j : Fin n` satisfy `P.part i = P.part j` if and only if there exists a block
`C ∈ P.parts` containing both `i` and `j`. -/
lemma part_eq_part_iff_exists_mem_parts {n : ℕ} (P : IndexPartition n) (i j : Fin n) :
    P.part i = P.part j ↔ ∃ C ∈ P.parts, i ∈ C ∧ j ∈ C := by
  constructor
  · intro h
    exact ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i), P.mem_part (Finset.mem_univ i),
      h ▸ P.mem_part (Finset.mem_univ j)⟩
  · rintro ⟨C, hC, hi, hj⟩
    exact (P.part_eq_of_mem hC hi).trans (P.part_eq_of_mem hC hj).symm

/-- Co-membership indicator $\mathbf{1}_P(i, j) \in \{0, 1\}$, equal to `1` when `i` and `j` lie
in the same block of `P` and `0` otherwise. -/
noncomputable def partitionIndicator {n : ℕ} (P : IndexPartition n) (i j : Fin n) : ℝ :=
  if P.part i = P.part j then 1 else 0

/-- Defining equation for `partitionIndicator`. -/
lemma partitionIndicator_def {n : ℕ} (P : IndexPartition n) (i j : Fin n) :
    partitionIndicator P i j = if P.part i = P.part j then 1 else 0 := by rfl

/-- Evaluation of `partitionIndicator` when `i` and `j` lie in the same block of `P`. -/
@[simp]
lemma partitionIndicator_of_part_eq {n : ℕ} {P : IndexPartition n} {i j : Fin n}
    (h : P.part i = P.part j) : partitionIndicator P i j = 1 := by
  simp [partitionIndicator, h]

/-- Evaluation of `partitionIndicator` when `i` and `j` lie in distinct blocks of `P`. -/
@[simp]
lemma partitionIndicator_of_part_ne {n : ℕ} {P : IndexPartition n} {i j : Fin n}
    (h : P.part i ≠ P.part j) : partitionIndicator P i j = 0 := by
  simp [partitionIndicator, h]

/-- `partitionIndicator P i j = partitionIndicator Q i j` holds iff `P` and `Q` agree on whether
`i` and `j` belong to the same block. -/
lemma partitionIndicator_eq_iff {n : ℕ} (P Q : IndexPartition n) (i j : Fin n) :
    partitionIndicator P i j = partitionIndicator Q i j ↔
      (P.part i = P.part j ↔ Q.part i = Q.part j) := by
  simp only [partitionIndicator]
  split_ifs <;> simp_all

/-- The finite set of ordered pairs `(i, j)` with `i < j` on which `partitionIndicator` differs
between `P` and `Q`. -/
noncomputable def disagreeingPairs {n : ℕ} (P Q : IndexPartition n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ partitionIndicator P p.1 p.2 ≠ partitionIndicator Q p.1 p.2

/-- Membership characterization for `disagreeingPairs` in terms of `partitionIndicator`. -/
@[simp]
lemma mem_disagreeingPairs_iff {n : ℕ} (P Q : IndexPartition n) (p : Fin n × Fin n) :
    p ∈ disagreeingPairs P Q ↔
      p.1 < p.2 ∧ partitionIndicator P p.1 p.2 ≠ partitionIndicator Q p.1 p.2 := by
  classical
  simp [disagreeingPairs]

/-- Membership characterization for `disagreeingPairs` in terms of block equality `P.part`. -/
lemma mem_disagreeingPairs_iff_part {n : ℕ} (P Q : IndexPartition n) (p : Fin n × Fin n) :
    p ∈ disagreeingPairs P Q ↔
      p.1 < p.2 ∧ ¬(P.part p.1 = P.part p.2 ↔ Q.part p.1 = Q.part p.2) := by
  rw [mem_disagreeingPairs_iff, ne_eq, partitionIndicator_eq_iff]

/-- `disagreeingPairs P Q` is a subset of the strictly upper-triangular pairs `{(i, j) | i < j}`.
-/
lemma disagreeingPairs_subset_lt {n : ℕ} (P Q : IndexPartition n) :
    disagreeingPairs P Q ⊆ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
  fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, (mem_disagreeingPairs_iff P Q p).mp hp |>.1⟩

/-- The number of strictly upper-triangular pairs `(i, j)` with `i < j` in `Fin n` is `n.choose 2`.
-/
lemma card_filter_lt_eq_choose_two (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
  have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      ext <;> omega
    · intro s hs
      rcases (Finset.mem_powersetCard.mp hs).2 |> Finset.card_eq_two.mp with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Every disagreeing pair is covered by the union of disagreeing pairs with an intermediate
partition `R`. -/
lemma disagreeingPairs_subset_union {n : ℕ} (P Q R : IndexPartition n) :
    disagreeingPairs P R ⊆ disagreeingPairs P Q ∪ disagreeingPairs Q R := by
  intro p hp
  rw [mem_disagreeingPairs_iff] at hp
  rw [Finset.mem_union, mem_disagreeingPairs_iff, mem_disagreeingPairs_iff]
  by_cases hq : partitionIndicator P p.1 p.2 = partitionIndicator Q p.1 p.2
  · exact Or.inr ⟨hp.1, fun hqr ↦ hp.2 (hq.trans hqr)⟩
  · exact Or.inl ⟨hp.1, hq⟩

/-- Normalized pairwise disagreement distance between two partitions of `Fin n`:
$$d(P, Q) = \frac{1}{\binom{n}{2}} \left|\{(i, j) : i < j,\ \mathbf{1}_P(i, j) \ne
\mathbf{1}_Q(i, j)\}\right|.$$ -/
noncomputable def partitionDist {n : ℕ} (P Q : IndexPartition n) : ℝ :=
  ((disagreeingPairs P Q).card : ℝ) / ((n.choose 2 : ℕ) : ℝ)

/-- Defining equation for `partitionDist`. -/
lemma partitionDist_def {n : ℕ} (P Q : IndexPartition n) :
    partitionDist P Q = ((disagreeingPairs P Q).card : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by rfl

/-- Nonnegativity of `partitionDist`. -/
lemma partitionDist_nonneg {n : ℕ} (P Q : IndexPartition n) : 0 ≤ partitionDist P Q := by
  rw [partitionDist_def]
  positivity

/-- Upper bound `partitionDist P Q ≤ 1` for all partitions `P, Q` of `Fin n`. -/
theorem partitionDist_le_one {n : ℕ} (P Q : IndexPartition n) : partitionDist P Q ≤ 1 := by
  rw [partitionDist_def]
  have hcard : (disagreeingPairs P Q).card ≤ n.choose 2 :=
    (Finset.card_le_card (disagreeingPairs_subset_lt P Q)).trans_eq (card_filter_lt_eq_choose_two n)
  by_cases hc : n.choose 2 = 0
  · simp [hc]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))]
    exact Nat.cast_le.mpr hcard

/-- Distance from a partition to itself vanishes. -/
@[simp]
lemma partitionDist_self {n : ℕ} (P : IndexPartition n) : partitionDist P P = 0 := by
  have hempty : disagreeingPairs P P = ∅ := by ext p; simp
  simp [partitionDist_def, hempty]

/-- Symmetry of `partitionDist`. -/
lemma partitionDist_comm {n : ℕ} (P Q : IndexPartition n) :
    partitionDist P Q = partitionDist Q P := by
  have heq : disagreeingPairs P Q = disagreeingPairs Q P := by
    ext p
    simp only [mem_disagreeingPairs_iff, and_congr_right_iff]
    exact fun _ ↦ ne_comm
  simp [partitionDist_def, heq]

/-- Triangle inequality for `partitionDist`. -/
theorem partitionDist_triangle {n : ℕ} (P Q R : IndexPartition n) :
    partitionDist P R ≤ partitionDist P Q + partitionDist Q R := by
  simp only [partitionDist_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_le_card (disagreeingPairs_subset_union P Q R)).trans
    (Finset.card_union_le _ _)

/-- Two partitions of `Fin n` are equal if and only if they induce the same co-membership relation.
-/
lemma indexPartition_eq_iff {n : ℕ} (P Q : IndexPartition n) :
    P = Q ↔ ∀ i j : Fin n, (P.part i = P.part j ↔ Q.part i = Q.part j) := by
  refine ⟨fun h ↦ by subst h; simp, fun hrel ↦ ?_⟩
  have hsub : ∀ (A B : IndexPartition n),
      (∀ i j : Fin n, A.part i = A.part j ↔ B.part i = B.part j) → A.parts ⊆ B.parts := by
    intro A B hAB C hC
    obtain ⟨i, hi⟩ := A.nonempty_of_mem_parts hC
    suffices hB : B.part i = C from hB ▸ B.part_mem.2 (Finset.mem_univ i)
    rw [← A.part_eq_of_mem hC hi]
    ext j
    rw [A.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i),
      B.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)]
    exact (hAB j i).symm
  exact Finpartition.ext (Finset.Subset.antisymm (hsub P Q hrel)
    (hsub Q P fun i j ↦ (hrel i j).symm))

/-- For `2 ≤ n`, `partitionDist P Q = 0` holds if and only if `P = Q`. -/
theorem partitionDist_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (P Q : IndexPartition n) :
    partitionDist P Q = 0 ↔ P = Q := by
  have hcast : ((n.choose 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  rw [partitionDist_def, div_eq_zero_iff, or_iff_left hcast, Nat.cast_eq_zero, Finset.card_eq_zero]
  refine ⟨fun hempty ↦ (indexPartition_eq_iff P Q).mpr fun i j ↦ ?_,
    by rintro rfl; ext p; simp⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · by_contra hne
    exact Finset.notMem_empty _ (hempty ▸ (mem_disagreeingPairs_iff_part P Q (i, j)).mpr ⟨hlt, hne⟩)
  · simp
  · by_contra hne
    refine Finset.notMem_empty _ (hempty ▸ (mem_disagreeingPairs_iff_part P Q (j, i)).mpr ⟨hgt, ?_⟩)
    exact fun hji ↦ hne ⟨fun hij ↦ (hji.mp hij.symm).symm, fun hq ↦ (hji.mpr hq.symm).symm⟩

/-! ### Labeled Point Configurations, Clustering Rules, and Stability Radius -/

/-- A labeled configuration of `n` points in `EuclideanSpace ℝ (Fin d)`. Under Mathlib's product
sup-norm, `‖X - X'‖ = max_{i : Fin n} ‖X i - X' i‖`. -/
abbrev PointConfig (d n : ℕ) :=
  Fin n → EuclideanSpace ℝ (Fin d)

/-- A clustering rule mapping each labeled configuration of `n` points in `EuclideanSpace ℝ (Fin d)`
to a partition of `Fin n`. -/
abbrev ClusteringRule (d n : ℕ) :=
  PointConfig d n → IndexPartition n

/-- Equivalence between `‖X - X'‖ ≤ ε` and componentwise Euclidean bounds `∀ i, ‖X i - X' i‖ ≤ ε`
for `0 ≤ ε`. -/
lemma norm_sub_le_iff {d n : ℕ} (X X' : PointConfig d n) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖X - X'‖ ≤ ε ↔ ∀ i : Fin n, ‖X i - X' i‖ ≤ ε := by
  rw [pi_norm_le_iff_of_nonneg hε]
  rfl

/-- Componentwise bound `‖X i - X' i‖ ≤ ‖X - X'‖`. -/
lemma norm_apply_sub_le {d n : ℕ} (X X' : PointConfig d n) (i : Fin n) :
    ‖X i - X' i‖ ≤ ‖X - X'‖ :=
  norm_le_pi_norm (X - X') i

/-- For nonempty configurations (`1 ≤ n`), the perturbation norm `‖X - X'‖` equals the finite
maximum $\max_{i \in \mathrm{Fin}\,n} \|X_i - X_i'\|$. -/
lemma norm_sub_eq_sup' {d n : ℕ} (hn : 1 ≤ n) (X X' : PointConfig d n) :
    ‖X - X'‖ =
      have : NeZero n := ⟨by omega⟩
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖X i - X' i‖) := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖X i - X' i‖) :=
      (norm_nonneg (X 0 - X' 0)).trans
        (Finset.le_sup' (fun i ↦ ‖X i - X' i‖) (Finset.mem_univ 0))
    exact (norm_sub_le_iff X X' hnn).mpr fun i ↦
      Finset.le_sup' (fun j ↦ ‖X j - X' j‖) (Finset.mem_univ i)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ norm_apply_sub_le X X' i

/-- Stability radius $r(X, A) \in [0, \infty]$ of a configuration `X` under a clustering rule `A`:
$$r(X, A) = \sup \left\{ \varepsilon \ge 0 : A(X') = A(X)\ \text{for all } X' \text{ with }
\|X - X'\| \le \varepsilon \right\},$$
taken in `ℝ≥0∞` via `ENNReal.ofReal` so unbounded stability sets evaluate cleanly to `⊤`. -/
noncomputable def stabilityRadius {d n : ℕ} (A : ClusteringRule d n) (X : PointConfig d n) :
    ENNReal :=
  sSup (ENNReal.ofReal '' {ε : ℝ | 0 ≤ ε ∧ ∀ X' : PointConfig d n, ‖X - X'‖ ≤ ε → A X' = A X})

/-- Defining equation for `stabilityRadius`. -/
lemma stabilityRadius_def {d n : ℕ} (A : ClusteringRule d n) (X : PointConfig d n) :
    stabilityRadius A X =
      sSup (ENNReal.ofReal ''
        {ε : ℝ | 0 ≤ ε ∧ ∀ X' : PointConfig d n, ‖X - X'‖ ≤ ε → A X' = A X}) := by rfl

/-- Equivalent `ℝ≥0∞` supremum representation of `stabilityRadius` over all thresholds
`ε : ENNReal`. -/
theorem stabilityRadius_eq_sSup_ennreal {d n : ℕ} (A : ClusteringRule d n) (X : PointConfig d n) :
    stabilityRadius A X =
      sSup {ε : ENNReal | ∀ X' : PointConfig d n, (‖X - X'‖₊ : ENNReal) ≤ ε → A X' = A X} := by
  rw [stabilityRadius_def]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨ε, ⟨hε0, hε⟩, rfl⟩
    refine le_sSup fun X' hX' ↦ hε X' ?_
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hX'
    rwa [ENNReal.coe_toReal, coe_nnNorm, ENNReal.toReal_ofReal hε0] at h1
  · refine sSup_le fun η hη ↦ le_of_forall_lt fun δ hδ ↦ ?_
    obtain ⟨γ, hδγ, hγη⟩ := exists_between hδ
    have hγ_top : γ ≠ ⊤ := ne_top_of_lt hγη
    refine hδγ.trans_le (le_sSup ⟨γ.toReal, ⟨ENNReal.toReal_nonneg, fun X' hX' ↦ hη X' ?_⟩,
      ENNReal.ofReal_toReal hγ_top⟩)
    calc (‖X - X'‖₊ : ENNReal)
        = ENNReal.ofReal ‖X - X'‖ := (ofReal_norm (X - X')).symm
      _ ≤ ENNReal.ofReal γ.toReal := ENNReal.ofReal_le_ofReal hX'
      _ = γ := ENNReal.ofReal_toReal hγ_top
      _ ≤ η := hγη.le

/-- If `A X' = A X` holds whenever `‖X - X'‖ ≤ ε` for every real `0 ≤ ε < r`, then
`ENNReal.ofReal r ≤ stabilityRadius A X`. -/
theorem le_stabilityRadius_of_forall_lt {d n : ℕ} {A : ClusteringRule d n} {X : PointConfig d n}
    {r : ℝ} (hr : ∀ ε : ℝ, 0 ≤ ε → ε < r → ∀ X' : PointConfig d n, ‖X - X'‖ ≤ ε → A X' = A X) :
    ENNReal.ofReal r ≤ stabilityRadius A X := by
  by_cases hrpos : r ≤ 0
  · simp [ENNReal.ofReal_of_nonpos hrpos]
  · push Not at hrpos
    rw [stabilityRadius_def]
    refine le_of_forall_lt fun δ hδ ↦ ?_
    have hδ_top : δ ≠ ⊤ := ne_top_of_lt hδ
    have hδ_lt : δ.toReal < r := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hδ
      rwa [ENNReal.toReal_ofReal hrpos.le] at h1
    obtain ⟨ε, hδ_lt_ε, hε_lt_r⟩ := exists_between hδ_lt
    have hε0 : 0 < ε := ENNReal.toReal_nonneg.trans_lt hδ_lt_ε
    have hδ_lt_ofReal : δ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal hδ_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hε0).mpr hδ_lt_ε
    exact hδ_lt_ofReal.trans_le (le_sSup ⟨ε, ⟨hε0.le, hr ε hε0.le hε_lt_r⟩, rfl⟩)

/-- If `(‖X - X'‖₊ : ENNReal) < stabilityRadius A X`, then `A X' = A X`. -/
theorem eq_of_enorm_sub_lt_stabilityRadius {d n : ℕ} {A : ClusteringRule d n}
    {X X' : PointConfig d n} (h : (‖X - X'‖₊ : ENNReal) < stabilityRadius A X) :
    A X' = A X := by
  rw [stabilityRadius_eq_sSup_ennreal, lt_sSup_iff] at h
  rcases h with ⟨ε, hε, hlt⟩
  exact hε X' hlt.le

/-- Real-valued version of `eq_of_enorm_sub_lt_stabilityRadius`: if
`ENNReal.ofReal ‖X - X'‖ < stabilityRadius A X`, then `A X' = A X`. -/
theorem eq_of_ofReal_norm_sub_lt_stabilityRadius {d n : ℕ} {A : ClusteringRule d n}
    {X X' : PointConfig d n} (h : ENNReal.ofReal ‖X - X'‖ < stabilityRadius A X) :
    A X' = A X := by
  apply eq_of_enorm_sub_lt_stabilityRadius
  rwa [ofReal_norm] at h

/-! ### Partitions Induced by Cluster Assignments and Switching Bounds -/

/-- The partition of `Fin n` induced by a cluster assignment map `ℓ : Fin n → Fin k`, where two
indices belong to the same block iff they are assigned the same label. -/
noncomputable def partitionOfAssign {n k : ℕ} (ℓ : Fin n → Fin k) : IndexPartition n := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker ℓ)

/-- Two indices belong to the same block of `partitionOfAssign ℓ` iff `ℓ i = ℓ j`. -/
@[simp]
lemma partitionOfAssign_part_eq_iff {n k : ℕ} (ℓ : Fin n → Fin k) (i j : Fin n) :
    (partitionOfAssign ℓ).part i = (partitionOfAssign ℓ).part j ↔ ℓ i = ℓ j := by
  classical
  simp only [partitionOfAssign]
  rw [← (Finpartition.ofSetoid (Setoid.ker ℓ)).mem_part_iff_part_eq_part
      (Finset.mem_univ i) (Finset.mem_univ j),
    Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  exact eq_comm

/-- Pairwise co-membership indicator for `partitionOfAssign ℓ`. -/
@[simp]
lemma partitionIndicator_partitionOfAssign {n k : ℕ} (ℓ : Fin n → Fin k) (i j : Fin n) :
    partitionIndicator (partitionOfAssign ℓ) i j = if ℓ i = ℓ j then 1 else 0 := by
  simp [partitionIndicator_def]

/-- Two cluster assignments induce the same partition iff they agree on pairwise co-assignment. -/
lemma partitionOfAssign_eq_iff {n k : ℕ} (ℓ ℓ' : Fin n → Fin k) :
    partitionOfAssign ℓ = partitionOfAssign ℓ' ↔ ∀ i j : Fin n, (ℓ i = ℓ j ↔ ℓ' i = ℓ' j) := by
  simp [indexPartition_eq_iff]

/-- Equal assignment functions induce equal partitions. -/
lemma partitionOfAssign_congr {n k : ℕ} {ℓ ℓ' : Fin n → Fin k} (h : ∀ i, ℓ i = ℓ' i) :
    partitionOfAssign ℓ = partitionOfAssign ℓ' :=
  congr_arg partitionOfAssign (funext h)

/-- The finite set of indices `i : Fin n` whose assigned cluster label differs between `ℓ` and
`ℓ'`. -/
def switchedIndexSet {n k : ℕ} (ℓ ℓ' : Fin n → Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ℓ i ≠ ℓ' i

/-- Defining equation for `switchedIndexSet`. -/
lemma switchedIndexSet_def {n k : ℕ} (ℓ ℓ' : Fin n → Fin k) :
    switchedIndexSet ℓ ℓ' = Finset.univ.filter fun i ↦ ℓ i ≠ ℓ' i := by rfl

/-- Membership characterization for `switchedIndexSet`. -/
@[simp]
lemma mem_switchedIndexSet_iff {n k : ℕ} (ℓ ℓ' : Fin n → Fin k) (i : Fin n) :
    i ∈ switchedIndexSet ℓ ℓ' ↔ ℓ i ≠ ℓ' i := by
  simp [switchedIndexSet]

/-- Each switched index can affect at most `n - 1` unordered pairs, so the number of disagreeing
pairs between `partitionOfAssign ℓ` and `partitionOfAssign ℓ'` is at most
`(switchedIndexSet ℓ ℓ').card * (n - 1)`. -/
theorem card_disagreeingPairs_partitionOfAssign_le {n k : ℕ} (ℓ ℓ' : Fin n → Fin k) :
    (disagreeingPairs (partitionOfAssign ℓ) (partitionOfAssign ℓ')).card ≤
      (switchedIndexSet ℓ ℓ').card * (n - 1) := by
  let pairOf (s t : Fin n) : Fin n × Fin n := if s < t then (s, t) else (t, s)
  have hsub : disagreeingPairs (partitionOfAssign ℓ) (partitionOfAssign ℓ') ⊆
      (switchedIndexSet ℓ ℓ').biUnion (fun s ↦ (Finset.univ.erase s).image (pairOf s)) := by
    rintro ⟨i, j⟩ hp
    rw [mem_disagreeingPairs_iff_part, partitionOfAssign_part_eq_iff,
      partitionOfAssign_part_eq_iff] at hp
    rcases hp with ⟨hij, hdis⟩
    have hsw : ℓ i ≠ ℓ' i ∨ ℓ j ≠ ℓ' j := by
      by_contra hboth; push Not at hboth; exact hdis (by rw [hboth.1, hboth.2])
    rw [Finset.mem_biUnion]
    rcases hsw with hi | hj
    · exact ⟨i, (mem_switchedIndexSet_iff ℓ ℓ' i).mpr hi, Finset.mem_image.mpr
        ⟨j, Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩, by simp [pairOf, hij]⟩⟩
    · exact ⟨j, (mem_switchedIndexSet_iff ℓ ℓ' j).mpr hj, Finset.mem_image.mpr
        ⟨i, Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ i⟩, by simp [pairOf, lt_asymm hij]⟩⟩
  calc (disagreeingPairs (partitionOfAssign ℓ) (partitionOfAssign ℓ')).card
      ≤ ((switchedIndexSet ℓ ℓ').biUnion
          (fun s ↦ (Finset.univ.erase s).image (pairOf s))).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ switchedIndexSet ℓ ℓ', ((Finset.univ.erase s).image (pairOf s)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ switchedIndexSet ℓ ℓ', (n - 1) := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.card_image_le.trans_eq ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    _ = (switchedIndexSet ℓ ℓ').card * (n - 1) := by simp

private lemma choose_two_cast_real {n : ℕ} (hn : 2 ≤ n) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hmul : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Even.two_dvd (Nat.even_mul_pred_self n))
  have hcast : ((n.choose 2 * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congr_arg Nat.cast hmul
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
  linarith

/-- If at most `m` indices change their assigned labels between `ℓ` and `ℓ'` (`2 ≤ n`), then
$$d(\mathrm{partitionOfAssign}(\ell), \mathrm{partitionOfAssign}(\ell')) \le \frac{2m}{n}.$$ -/
theorem partitionDist_partitionOfAssign_le_two_mul_div_n {n k : ℕ} (hn : 2 ≤ n)
    (ℓ ℓ' : Fin n → Fin k) {m : ℝ} (hm : ((switchedIndexSet ℓ ℓ').card : ℝ) ≤ m) :
    partitionDist (partitionOfAssign ℓ) (partitionOfAssign ℓ') ≤ 2 * m / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard : ((disagreeingPairs (partitionOfAssign ℓ) (partitionOfAssign ℓ')).card : ℝ) ≤
      m * ((n : ℝ) - 1) := by
    have hnat : ((disagreeingPairs (partitionOfAssign ℓ) (partitionOfAssign ℓ')).card : ℝ) ≤
        (((switchedIndexSet ℓ ℓ').card * (n - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_disagreeingPairs_partitionOfAssign_le ℓ ℓ')
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hnat
    exact hnat.trans (mul_le_mul_of_nonneg_right hm hn1_pos.le)
  rw [partitionDist_def, choose_two_cast_real hn]
  refine (div_le_div_of_nonneg_right hcard (by positivity)).trans_eq ?_
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  field_simp

/-- If at most `m` indices change their assigned labels between `ℓ` and `ℓ'` (`2 ≤ n`), then
$$d(\mathrm{partitionOfAssign}(\ell), \mathrm{partitionOfAssign}(\ell')) \le
\min\!\left(1, \frac{2m}{n - 1}\right).$$ -/
theorem partitionDist_partitionOfAssign_le_min {n k : ℕ} (hn : 2 ≤ n)
    (ℓ ℓ' : Fin n → Fin k) {m : ℝ} (hm : ((switchedIndexSet ℓ ℓ').card : ℝ) ≤ m) :
    partitionDist (partitionOfAssign ℓ) (partitionOfAssign ℓ') ≤
      min 1 (2 * m / ((n : ℝ) - 1)) := by
  refine le_min (partitionDist_le_one _ _) ?_
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (partitionDist_partitionOfAssign_le_two_mul_div_n hn ℓ ℓ' hm).trans
    (div_le_div_of_nonneg_left (by positivity) hn1_pos (sub_le_self (n : ℝ) zero_le_one))

end Papers.arxiv_2604_15578
