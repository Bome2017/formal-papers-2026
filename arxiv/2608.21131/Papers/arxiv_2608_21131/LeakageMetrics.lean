module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isamu Isozaki, Madison Bratina, Edward Kim,
   "Billion-Scale Nearest-Neighbor Search under Fully Homomorphic Encryption on a Single GPU,
   Balancing Leakage and Cost", arXiv:2608.21131, https://arxiv.org/abs/2608.21131. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2608_21131.Hierarchy
public import Papers.arxiv_2608_21131.IntersectionAttack
public import Papers.arxiv_2608_21131.RankScoring

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-Side and Database-Side Access-Pattern Leakage Metrics (`arXiv:2608.21131`)

Formalizes the query-side and database-side leakage metrics from §5.1–5.2 (`main.tex:722-876`)
of Isozaki, Bratina, and Kim (`arXiv:2608.21131`), reusing `Cslib.Probability.jaccard` from
`CslibFrontier.Probability.LocalitySensitiveHash.MinHash`, `Cslib.Probability.PMF.uniformOfFinset`,
and Mathlib's `EuclideanSpace` / `InnerProductGeometry.angle`.

## Main definitions

* `relativeLocalization`: relative localization via `Cslib.Probability.jaccard`.
* `groupFootprint`: set of anonymity groups touched by a query access set `S`.
* `accessUniqueness`: anonymity-set size `U_τ(q) = |{q' ≠ q : J(O(q'), O(q)) ≥ τ}|`.
* `accessCount`, `coAccessCount`, `normalizedCoAccess`, `membershipVec`: cell access counts
  `n_i`, pairwise co-access counts `c_{ij}`, normalized co-access `J_{ij} = c_{ij} / √(n_i n_j)`,
  and `0/1` query-membership vectors in `EuclideanSpace ℝ Q`.
* `neighborRecoveryAtK`: Neighbor Recovery@`k` metric `NR@k`.
* `sameClusterPairs`, `adjustedRandIndex`: Hubert–Arabie Adjusted Rand Index (ARI) for Parent
  Recovery.
* `similarityLift`, `meanPairSim`: query-similarity lift `μ_cond / μ_rand`.

## Main results

* `jaccard_seededPad_eq_groupFootprint`: under uniform-size-`G` partition seeded padding,
  observation Jaccard overlap collapses exactly to group-footprint Jaccard overlap.
* `accessUniqueness_one_eq_card_eq`, `accessUniqueness_one_le_seeded`: `τ = 1` characterizes
  exact trace equality and seeded partition padding weakly increases uniqueness to group occupancy.
* `normalizedCoAccess_eq_cosineSim_membershipVec`: `J_{ij}` equals the cosine similarity of the
  cells' `0/1` query-membership vectors.
* `normalizedCoAccess_mem_Icc`, `normalizedCoAccess_eq_one_iff`,
  `normalizedCoAccess_replicate_eq`: bounds, exact characterization of `J_{ij} = 1`, and scale
  invariance under query replication.
* `coarsePick_coAccess_eq_one_of_same_parent`, `seededPad_coAccess_eq_one_of_same_group`:
  same-parent leaves in coarse picks and same-group leaves under seeded partition padding have
  `J_{ij} = 1`.
* `neighborRecoveryAtK_mem_Icc`, `expected_neighborRecovery_uniform_eq`: `NR@k ∈ [0, 1]` and
  the exact hypergeometric random-chance baseline over `n` cells equals `k / n`
  (`10⁻⁵` for `k = 10, n = 10⁶`; `0.01` for `k = 10, n = 1000`).
* `adjustedRandIndex_comm`, `adjustedRandIndex_le_one`,
  `adjustedRandIndex_eq_one_of_same_partition`, `parentRecovery_ari_eq_one`,
  `strongestPartner_same_parent`: ARI properties and exact parent recovery from co-access.
* `similarityLift_gt_of_lower_baseline`, `similarityLift_eq_one_of_universal_pad`: lower
  random-pair baseline produces strictly larger lift for the same additive signal, and universal
  padding collapses lift to `1`.
-/

public section

namespace Papers.arxiv_2608_21131

section QuerySideMetrics

/-- Relative localization between two access sets via `Cslib.Probability.jaccard`
(`main.tex:727-729`). -/
abbrev relativeLocalization {α : Type*} [DecidableEq α] (A B : Finset α) : ℚ :=
  Cslib.Probability.jaccard A B

/-- Set of anonymity groups touched by a query access set `S` under group map `g`. -/
def groupFootprint {α : Type*} [DecidableEq α] (g : α → Finset α) (S : Finset α) :
    Finset (Finset α) :=
  S.image g

private lemma mem_seededPad_iff_group_mem {α : Type*} [DecidableEq α]
    {g : α → Finset α} {G : ℕ} (hpart : IsPartitionGroupMap g G) (S : Finset α) (x : α) :
    x ∈ seededPad g S ↔ g x ∈ groupFootprint g S := by
  simp only [mem_seededPad_iff, groupFootprint, Finset.mem_image]
  constructor
  · rintro ⟨r, hrS, hxr⟩
    refine ⟨r, hrS, ?_⟩
    rcases hpart.eq_or_disjoint r x with heq | hdisj
    · exact heq
    · exact absurd hxr (Finset.disjoint_right.mp hdisj (hpart.mem_self x))
  · rintro ⟨r, hrS, heq⟩
    exact ⟨r, hrS, heq.symm ▸ hpart.mem_self x⟩

private lemma partition_biUnion_card {α : Type*} [DecidableEq α]
    {g : α → Finset α} {G : ℕ} (hpart : IsPartitionGroupMap g G)
    (F : Finset (Finset α)) (hF : ∀ B ∈ F, ∃ r : α, B = g r) :
    (F.biUnion id).card = F.card * G := by
  have hdisj : (F : Set (Finset α)).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases hF B₁ hB₁ with ⟨r₁, rfl⟩
    rcases hF B₂ hB₂ with ⟨r₂, rfl⟩
    rcases hpart.eq_or_disjoint r₁ r₂ with heq | hd
    · exact absurd heq hne
    · exact hd
  rw [Finset.card_biUnion hdisj]
  have hcard : ∀ B ∈ F, (id B).card = G := by
    intro B hB
    rcases hF B hB with ⟨r, rfl⟩
    exact hpart.card_eq r
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]

private lemma seededPad_eq_biUnion_groupFootprint {α : Type*} [DecidableEq α]
    (g : α → Finset α) (S : Finset α) :
    seededPad g S = (groupFootprint g S).biUnion id := by
  ext x
  simp [mem_seededPad_iff, groupFootprint]

/-- **Group-granularity overlap collapse** (§5.1, `main.tex:771-776`):
under uniform-size-`G` partition seeded padding (`0 < G`), the Jaccard similarity of two padded
observations equals the Jaccard similarity of their touched anonymity-group footprints. -/
theorem jaccard_seededPad_eq_groupFootprint {α : Type*} [DecidableEq α]
    {g : α → Finset α} {G : ℕ} (hG : 0 < G) (hpart : IsPartitionGroupMap g G)
    (S₁ S₂ : Finset α) :
    Cslib.Probability.jaccard (seededPad g S₁) (seededPad g S₂) =
      Cslib.Probability.jaccard (groupFootprint g S₁) (groupFootprint g S₂) := by
  have hinter : seededPad g S₁ ∩ seededPad g S₂ =
      (groupFootprint g S₁ ∩ groupFootprint g S₂).biUnion id := by
    ext x
    simp only [Finset.mem_inter, mem_seededPad_iff_group_mem hpart, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨g x, ⟨h1, h2⟩, hpart.mem_self x⟩
    · rintro ⟨B, ⟨hB1, hB2⟩, hxB⟩
      rcases Finset.mem_image.mp hB1 with ⟨r, _, rfl⟩
      have hgx : g r = g x := by
        rcases hpart.eq_or_disjoint r x with heq | hdisj
        · exact heq
        · exact absurd hxB (Finset.disjoint_right.mp hdisj (hpart.mem_self x))
      rw [← hgx]
      exact ⟨hB1, hB2⟩
  have hunion : seededPad g S₁ ∪ seededPad g S₂ =
      (groupFootprint g S₁ ∪ groupFootprint g S₂).biUnion id := by
    ext x
    simp [mem_seededPad_iff, groupFootprint, or_and_right, exists_or]
  by_cases hemp : (groupFootprint g S₁ ∪ groupFootprint g S₂).Nonempty
  · have hF_inter : ∀ B ∈ groupFootprint g S₁ ∩ groupFootprint g S₂, ∃ r, B = g r := by
      intro B hB
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hB).1 with ⟨r, _, rfl⟩
      exact ⟨r, rfl⟩
    have hF_union : ∀ B ∈ groupFootprint g S₁ ∪ groupFootprint g S₂, ∃ r, B = g r := by
      intro B hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
        exact ⟨r, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨r, _, rfl⟩
        exact ⟨r, rfl⟩
    have hcard_inter :
        (seededPad g S₁ ∩ seededPad g S₂).card =
          (groupFootprint g S₁ ∩ groupFootprint g S₂).card * G := by
      rw [hinter]
      exact partition_biUnion_card hpart _ hF_inter
    have hcard_union :
        (seededPad g S₁ ∪ seededPad g S₂).card =
          (groupFootprint g S₁ ∪ groupFootprint g S₂).card * G := by
      rw [hunion]
      exact partition_biUnion_card hpart _ hF_union
    have hemp_pad : (seededPad g S₁ ∪ seededPad g S₂).Nonempty := by
      rw [← Finset.card_pos, hcard_union]
      exact Nat.mul_pos (Finset.card_pos.mpr hemp) hG
    rw [Cslib.Probability.jaccard_eq_div hemp_pad, Cslib.Probability.jaccard_eq_div hemp,
      hcard_inter, hcard_union]
    have hGne : (G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
    push_cast
    exact mul_div_mul_right _ _ hGne
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    have hS1 : S₁ = ∅ := Finset.image_eq_empty.mp hemp.1
    have hS2 : S₂ = ∅ := Finset.image_eq_empty.mp hemp.2
    subst hS1; subst hS2
    simp [seededPad_empty, groupFootprint, Cslib.Probability.jaccard_self]

/-- Access-pattern uniqueness (anonymity-set size)
`U_τ(q) = |{q' ∈ queries | q' ≠ q ∧ J(obs q', obs q) ≥ τ}|` (`main.tex:738-741`). -/
def accessUniqueness {Q α : Type*} [DecidableEq Q] [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) (τ : ℚ) (q : Q) : ℕ :=
  (queries.filter fun q' ↦ q' ≠ q ∧ τ ≤ Cslib.Probability.jaccard (obs q') (obs q)).card

/-- Access-pattern uniqueness for `q ∈ queries` is bounded above by `|queries| - 1`. -/
theorem accessUniqueness_le_card_sub_one {Q α : Type*} [DecidableEq Q] [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) (τ : ℚ) {q : Q} (hq : q ∈ queries) :
    accessUniqueness queries obs τ q ≤ queries.card - 1 := by
  unfold accessUniqueness
  have hsub : (queries.filter fun q' ↦ q' ≠ q ∧ τ ≤ Cslib.Probability.jaccard (obs q') (obs q)) ⊆
      queries.erase q := by
    intro q' hq'
    rw [Finset.mem_filter] at hq'
    exact Finset.mem_erase.mpr ⟨hq'.2.1, hq'.1⟩
  calc
    (queries.filter fun q' ↦ q' ≠ q ∧ τ ≤ Cslib.Probability.jaccard (obs q') (obs q)).card
        ≤ (queries.erase q).card := Finset.card_le_card hsub
    _ = queries.card - 1 := Finset.card_erase_of_mem hq

/-- Raising the overlap threshold `τ` monotonically decreases `accessUniqueness`. -/
theorem accessUniqueness_antitone {Q α : Type*} [DecidableEq Q] [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) {τ₁ τ₂ : ℚ} (hτ : τ₁ ≤ τ₂) (q : Q) :
    accessUniqueness queries obs τ₂ q ≤ accessUniqueness queries obs τ₁ q := by
  unfold accessUniqueness
  refine Finset.card_le_card fun q' hq' ↦ ?_
  rw [Finset.mem_filter] at hq' ⊢
  exact ⟨hq'.1, hq'.2.1, le_trans hτ hq'.2.2⟩

/-- At `τ = 1`, `accessUniqueness` counts exact trace equality (`main.tex:741`). -/
theorem accessUniqueness_one_eq_card_eq {Q α : Type*} [DecidableEq Q] [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) (q : Q) :
    accessUniqueness queries obs 1 q =
      (queries.filter fun q' ↦ q' ≠ q ∧ obs q' = obs q).card := by
  unfold accessUniqueness
  congr 1
  refine Finset.filter_congr fun q' _ ↦ ?_
  constructor
  · rintro ⟨hne, hge⟩
    have heq : Cslib.Probability.jaccard (obs q') (obs q) = 1 :=
      le_antisymm (Cslib.Probability.jaccard_le_one _ _) hge
    exact ⟨hne, Cslib.Probability.jaccard_eq_one_iff.mp heq⟩
  · rintro ⟨hne, heq⟩
    exact ⟨hne, le_of_eq (Cslib.Probability.jaccard_eq_one_iff.mpr heq).symm⟩

/-- Under uniform-size-`G` partition seeded padding, exact-match uniqueness (`τ = 1`) equals
group-footprint occupancy and is at least the unpadded exact-match uniqueness
(`main.tex:773-774`). -/
theorem accessUniqueness_one_seeded_eq_and_ge {Q α : Type*} [DecidableEq Q] [DecidableEq α]
    (queries : Finset Q) (S : Q → Finset α) {g : α → Finset α} {G : ℕ}
    (hG : 0 < G) (hpart : IsPartitionGroupMap g G) (q : Q) :
    accessUniqueness queries (fun q' ↦ seededPad g (S q')) 1 q =
        (queries.filter fun q' ↦ q' ≠ q ∧ groupFootprint g (S q') = groupFootprint g (S q)).card ∧
      accessUniqueness queries S 1 q ≤
        accessUniqueness queries (fun q' ↦ seededPad g (S q')) 1 q := by
  have heq : accessUniqueness queries (fun q' ↦ seededPad g (S q')) 1 q =
      (queries.filter fun q' ↦ q' ≠ q ∧ groupFootprint g (S q') = groupFootprint g (S q)).card := by
    unfold accessUniqueness
    congr 1
    refine Finset.filter_congr fun q' _ ↦ ?_
    rw [jaccard_seededPad_eq_groupFootprint hG hpart]
    constructor
    · rintro ⟨hne, hge⟩
      have h1 : Cslib.Probability.jaccard (groupFootprint g (S q')) (groupFootprint g (S q)) = 1 :=
        le_antisymm (Cslib.Probability.jaccard_le_one _ _) hge
      exact ⟨hne, Cslib.Probability.jaccard_eq_one_iff.mp h1⟩
    · rintro ⟨hne, heq⟩
      exact ⟨hne, le_of_eq (Cslib.Probability.jaccard_eq_one_iff.mpr heq).symm⟩
  refine ⟨heq, ?_⟩
  rw [accessUniqueness_one_eq_card_eq, heq]
  refine Finset.card_le_card fun q' hq' ↦ ?_
  rw [Finset.mem_filter] at hq' ⊢
  exact ⟨hq'.1, hq'.2.1, congrArg (groupFootprint g) hq'.2.2⟩

end QuerySideMetrics

section CoAccessMetrics

/-- Access count `n_i = #{q ∈ queries : i ∈ obs q}` of cell `i` (`main.tex:745`). -/
def accessCount {Q α : Type*} [DecidableEq α] (queries : Finset Q) (obs : Q → Finset α)
    (i : α) : ℕ :=
  (queries.filter fun q ↦ i ∈ obs q).card

/-- Co-access count `c_{ij} = #{q ∈ queries : i ∈ obs q ∧ j ∈ obs q}` of cells `i, j`
(`main.tex:745`). -/
def coAccessCount {Q α : Type*} [DecidableEq α] (queries : Finset Q) (obs : Q → Finset α)
    (i j : α) : ℕ :=
  (queries.filter fun q ↦ i ∈ obs q ∧ j ∈ obs q).card

/-- Normalized co-access `J_{ij} = c_{ij} / √(n_i * n_j)` (`main.tex:746`, `main.tex:790-792`). -/
noncomputable def normalizedCoAccess {Q α : Type*} [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) (i j : α) : ℝ :=
  (coAccessCount queries obs i j : ℝ) /
    Real.sqrt ((accessCount queries obs i : ℝ) * (accessCount queries obs j : ℝ))

/-- Binary `0/1` query-membership indicator vector of cell `i` in `EuclideanSpace ℝ Q`
(`main.tex:792`). -/
noncomputable def membershipVec {Q α : Type*} [DecidableEq α]
    (obs : Q → Finset α) (i : α) : EuclideanSpace ℝ Q :=
  (EuclideanSpace.equiv Q ℝ).symm fun q ↦ if i ∈ obs q then 1 else 0

private lemma membershipVec_apply {Q α : Type*} [DecidableEq α]
    (obs : Q → Finset α) (i : α) (q : Q) :
    membershipVec obs i q = if i ∈ obs q then 1 else 0 := by
  rfl

private lemma inner_membershipVec {Q α : Type*} [Fintype Q] [DecidableEq α]
    (obs : Q → Finset α) (i j : α) :
    inner ℝ (membershipVec obs i) (membershipVec obs j) =
      (coAccessCount Finset.univ obs i j : ℝ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, membershipVec_apply, coAccessCount]
  have hterm : ∀ q : Q,
      (if j ∈ obs q then (1 : ℝ) else 0) * (if i ∈ obs q then (1 : ℝ) else 0) =
        if i ∈ obs q ∧ j ∈ obs q then (1 : ℝ) else 0 := by
    intro q
    by_cases hi : i ∈ obs q <;> by_cases hj : j ∈ obs q <;> simp [hi, hj]
  simp_rw [hterm]
  rw [Finset.sum_boole]

private lemma norm_membershipVec {Q α : Type*} [Fintype Q] [DecidableEq α]
    (obs : Q → Finset α) (i : α) :
    ‖membershipVec obs i‖ = Real.sqrt (accessCount Finset.univ obs i : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [membershipVec_apply, accessCount]
  have hterm : ∀ q : Q, ‖(if i ∈ obs q then (1 : ℝ) else 0)‖ ^ 2 =
      if i ∈ obs q then (1 : ℝ) else 0 := by
    intro q
    by_cases hi : i ∈ obs q <;> simp [hi]
  simp_rw [hterm]
  rw [Finset.sum_boole]

/-- **Normalized co-access equals cosine similarity of query-membership vectors** (§5.2,
`main.tex:790-792`): for accessed cells `i, j` (`n_i > 0, n_j > 0`),
`J_{ij} = cosineSim (membershipVec obs i) (membershipVec obs j)`. -/
theorem normalizedCoAccess_eq_cosineSim_membershipVec {Q α : Type*} [Fintype Q] [DecidableEq α]
    (obs : Q → Finset α) {i j : α}
    (hi : 0 < accessCount Finset.univ obs i) (hj : 0 < accessCount Finset.univ obs j) :
    normalizedCoAccess Finset.univ obs i j =
      cosineSim (membershipVec obs i) (membershipVec obs j) := by
  have hni : ‖membershipVec obs i‖ ≠ 0 := by
    rw [norm_membershipVec]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi)).ne'
  have hnj : ‖membershipVec obs j‖ ≠ 0 := by
    rw [norm_membershipVec]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)).ne'
  rw [cosineSim_eq_inner_div (norm_ne_zero_iff.mp hni) (norm_ne_zero_iff.mp hnj),
    inner_membershipVec, norm_membershipVec, norm_membershipVec,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  rfl

/-- Normalized co-access is symmetric (`J_{ij} = J_{ji}`). -/
theorem normalizedCoAccess_comm {Q α : Type*} [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) (i j : α) :
    normalizedCoAccess queries obs i j = normalizedCoAccess queries obs j i := by
  unfold normalizedCoAccess coAccessCount
  have hfilt : (queries.filter fun q ↦ i ∈ obs q ∧ j ∈ obs q) =
      queries.filter fun q ↦ j ∈ obs q ∧ i ∈ obs q := by
    refine Finset.filter_congr fun q _ ↦ and_comm
  rw [hfilt, mul_comm]

/-- Normalized co-access always lies in `[0, 1]`. -/
theorem normalizedCoAccess_mem_Icc {Q α : Type*} [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) (i j : α) :
    0 ≤ normalizedCoAccess queries obs i j ∧ normalizedCoAccess queries obs i j ≤ 1 := by
  unfold normalizedCoAccess
  constructor
  · positivity
  · have hle_i : coAccessCount queries obs i j ≤ accessCount queries obs i :=
      Finset.card_le_card fun q hq ↦ by
        rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
    have hle_j : coAccessCount queries obs i j ≤ accessCount queries obs j :=
      Finset.card_le_card fun q hq ↦ by
        rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.2⟩
    by_cases hden :
        Real.sqrt ((accessCount queries obs i : ℝ) * (accessCount queries obs j : ℝ)) = 0
    · rw [hden, div_zero]
      norm_num
    · have hpos :
          0 < Real.sqrt ((accessCount queries obs i : ℝ) * (accessCount queries obs j : ℝ)) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hden)
      rw [div_le_one hpos]
      have hsq : ((coAccessCount queries obs i j : ℝ)) ^ 2 ≤
          (accessCount queries obs i : ℝ) * (accessCount queries obs j : ℝ) := by
        have hi' : (coAccessCount queries obs i j : ℝ) ≤ (accessCount queries obs i : ℝ) :=
          Nat.cast_le.mpr hle_i
        have hj' : (coAccessCount queries obs i j : ℝ) ≤ (accessCount queries obs j : ℝ) :=
          Nat.cast_le.mpr hle_j
        nlinarith [Nat.cast_nonneg (α := ℝ) (coAccessCount queries obs i j)]
      calc
        (coAccessCount queries obs i j : ℝ)
            = Real.sqrt ((coAccessCount queries obs i j : ℝ) ^ 2) :=
              (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt ((accessCount queries obs i : ℝ) * (accessCount queries obs j : ℝ)) :=
              Real.sqrt_le_sqrt hsq

/-- Characterization of unit co-access (`J_{ij} = 1`): `J_{ij} = 1` iff both cells are accessed
by the exact same nonempty subset of queries. -/
theorem normalizedCoAccess_eq_one_iff {Q α : Type*} [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) (i j : α) :
    normalizedCoAccess queries obs i j = 1 ↔
      0 < accessCount queries obs i ∧
        queries.filter (fun q ↦ i ∈ obs q) = queries.filter (fun q ↦ j ∈ obs q) := by
  classical
  set Si := queries.filter fun q ↦ i ∈ obs q
  set Sj := queries.filter fun q ↦ j ∈ obs q
  set Sij := queries.filter fun q ↦ i ∈ obs q ∧ j ∈ obs q
  have hSij_eq : Sij = Si ∩ Sj := by
    ext q
    simp only [Sij, Si, Sj, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hsub_i : Sij ⊆ Si := by rw [hSij_eq]; exact Finset.inter_subset_left
  have hsub_j : Sij ⊆ Sj := by rw [hSij_eq]; exact Finset.inter_subset_right
  constructor
  · intro heq
    have heq' : (Sij.card : ℝ) / Real.sqrt ((Si.card : ℝ) * (Sj.card : ℝ)) = 1 := heq
    have hden_ne : Real.sqrt ((Si.card : ℝ) * (Sj.card : ℝ)) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at heq'
      norm_num at heq'
    have hprod_pos : 0 < (Si.card : ℝ) * (Sj.card : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : (Si.card : ℝ) * (Sj.card : ℝ) = 0 := le_antisymm hle (by positivity)
      exact hden_ne (by simp [h0])
    have hi_pos : 0 < Si.card := by
      by_contra h0
      have h0' : Si.card = 0 := by omega
      simp [h0'] at hprod_pos
    have hj_pos : 0 < Sj.card := by
      by_contra h0
      have h0' : Sj.card = 0 := by omega
      simp [h0'] at hprod_pos
    have hc_eq : (Sij.card : ℝ) = Real.sqrt ((Si.card : ℝ) * (Sj.card : ℝ)) :=
      (div_eq_one_iff_eq hden_ne).mp heq'
    have hsq_real : (Sij.card : ℝ) * (Sij.card : ℝ) = (Si.card : ℝ) * (Sj.card : ℝ) := by
      have h1 := congrArg (· ^ 2) hc_eq
      rw [sq, Real.sq_sqrt (by positivity : 0 ≤ (Si.card : ℝ) * (Sj.card : ℝ))] at h1
      exact h1
    have hsq_nat : Sij.card * Sij.card = Si.card * Sj.card := by
      exact_mod_cast hsq_real
    have hci : Sij.card ≤ Si.card := Finset.card_le_card hsub_i
    have hcj : Sij.card ≤ Sj.card := Finset.card_le_card hsub_j
    have heq_i : Sij.card = Si.card := by nlinarith
    have heq_j : Sij.card = Sj.card := by nlinarith
    have hSij_i : Sij = Si := Finset.eq_of_subset_of_card_le hsub_i heq_i.ge
    have hSij_j : Sij = Sj := Finset.eq_of_subset_of_card_le hsub_j heq_j.ge
    exact ⟨hi_pos, hSij_i.symm.trans hSij_j⟩
  · rintro ⟨hi_pos, hEq⟩
    have hSij_i : Sij = Si := by
      rw [hSij_eq, ← hEq, Finset.inter_self]
    unfold normalizedCoAccess coAccessCount accessCount
    change (Sij.card : ℝ) / Real.sqrt ((Si.card : ℝ) * (Sj.card : ℝ)) = 1
    rw [hSij_i, ← hEq, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hne : (Si.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi_pos.ne'
    exact div_self hne

/-- **Scale invariance of normalized co-access** (§5.2, `main.tex:807-809`):
scaling numerator and both access counts by a common positive factor `s` leaves `c / √(n_i n_j)`
unchanged. -/
theorem coAccess_ratio_scale_invariant {s c ni nj : ℝ} (hs : 0 < s) :
    (s * c) / Real.sqrt ((s * ni) * (s * nj)) = c / Real.sqrt (ni * nj) := by
  have hmul : (s * ni) * (s * nj) = s ^ 2 * (ni * nj) := by ring
  rw [hmul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  exact mul_div_mul_left c (Real.sqrt (ni * nj)) hs.ne'

/-- Replicating a query stream `m ≥ 1` times leaves `normalizedCoAccess` strictly invariant
(`main.tex:807-809`). -/
theorem normalizedCoAccess_replicate_eq {Q α : Type*} [DecidableEq α]
    (queries : Finset Q) (obs : Q → Finset α) {m : ℕ} (hm : 0 < m) (i j : α) :
    normalizedCoAccess ((Finset.univ : Finset (Fin m)) ×ˢ queries) (fun p ↦ obs p.2) i j =
      normalizedCoAccess queries obs i j := by
  have hacc : ∀ x : α,
      accessCount ((Finset.univ : Finset (Fin m)) ×ˢ queries) (fun p ↦ obs p.2) x =
        m * accessCount queries obs x := by
    intro x
    unfold accessCount
    have hfilt : (((Finset.univ : Finset (Fin m)) ×ˢ queries).filter fun p ↦ x ∈ obs p.2) =
        (Finset.univ : Finset (Fin m)) ×ˢ (queries.filter fun q ↦ x ∈ obs q) := by
      ext ⟨k, q⟩
      simp
    rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hco :
      coAccessCount ((Finset.univ : Finset (Fin m)) ×ˢ queries) (fun p ↦ obs p.2) i j =
        m * coAccessCount queries obs i j := by
    unfold coAccessCount
    have hfilt :
        (((Finset.univ : Finset (Fin m)) ×ˢ queries).filter fun p ↦ i ∈ obs p.2 ∧ j ∈ obs p.2) =
          (Finset.univ : Finset (Fin m)) ×ˢ (queries.filter fun q ↦ i ∈ obs q ∧ j ∈ obs q) := by
      ext ⟨k, q⟩
      simp
    rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  unfold normalizedCoAccess
  rw [hco, hacc i, hacc j]
  push_cast
  exact coAccess_ratio_scale_invariant (Nat.cast_pos.mpr hm)

/-- **Same-parent inseparability in coarse picks** (§5.2, `main.tex:760-762`, `main.tex:830-831`):
because a coarse pick fetches a coarse cell's entire leaf block, any two same-parent leaves have
normalized co-access `J_{ij} = 1` whenever accessed. -/
theorem coarsePick_coAccess_eq_one_of_same_parent {Q Base Leaf Coarse : Type*}
    [Fintype Leaf] [DecidableEq Leaf] [DecidableEq Coarse]
    (H : TwoLevelHierarchy Base Leaf Coarse) (queries : Finset Q)
    (coarsePick : Q → Finset Coarse) {i j : Leaf}
    (hpar : H.parent i = H.parent j)
    (hi : 0 < accessCount queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i) :
    normalizedCoAccess queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i j = 1 := by
  rw [normalizedCoAccess_eq_one_iff]
  refine ⟨hi, Finset.filter_congr fun q _ ↦ ?_⟩
  exact H.same_parent_mem_coarseNeighborhood_iff hpar (coarsePick q)

/-- **Same-group inseparability under seeded partition padding** (§5.1–5.2, `main.tex:771-776`,
`main.tex:873-875`): two cells placed in the same fixed anonymity group have `J_{ij} = 1`
regardless of their true parents or geometric distance, explaining why fixed groups corrupt
Parent Recovery and Neighbor Recovery. -/
theorem seededPad_coAccess_eq_one_of_same_group {Q α : Type*} [DecidableEq α]
    (queries : Finset Q) (S : Q → Finset α) {g : α → Finset α} {G : ℕ}
    (hpart : IsPartitionGroupMap g G) {i j : α} (hgrp : g i = g j)
    (hi : 0 < accessCount queries (fun q ↦ seededPad g (S q)) i) :
    normalizedCoAccess queries (fun q ↦ seededPad g (S q)) i j = 1 := by
  rw [normalizedCoAccess_eq_one_iff]
  refine ⟨hi, Finset.filter_congr fun q _ ↦ ?_⟩
  rw [mem_seededPad_iff_group_mem hpart, mem_seededPad_iff_group_mem hpart, hgrp]

end CoAccessMetrics

section NeighborRecovery

/-- Neighbor Recovery@`k` (`main.tex:749-754`): mean overlap fraction between predicted top-`k`
co-access neighbors and true `k` nearest neighbors over evaluated cells `I`. -/
noncomputable def neighborRecoveryAtK {ι : Type*} [DecidableEq ι] (I : Finset ι) (k : ℕ)
    (predTopK trueTopK : ι → Finset ι) : ℝ :=
  (∑ i ∈ I, ((predTopK i ∩ trueTopK i).card : ℝ) / (k : ℝ)) / (I.card : ℝ)

/-- Neighbor Recovery@`k` lies in `[0, 1]` whenever `k > 0` and true neighbor sets have size
`≤ k` (`main.tex:814-815`). -/
theorem neighborRecoveryAtK_mem_Icc {ι : Type*} [DecidableEq ι] (I : Finset ι) {k : ℕ}
    (hk : 0 < k) (predTopK trueTopK : ι → Finset ι)
    (hcard : ∀ i ∈ I, (trueTopK i).card ≤ k) :
    0 ≤ neighborRecoveryAtK I k predTopK trueTopK ∧
      neighborRecoveryAtK I k predTopK trueTopK ≤ 1 := by
  unfold neighborRecoveryAtK
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · positivity
  · by_cases hI : I.card = 0
    · simp [hI]
    · have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
      rw [div_le_one hIpos]
      calc
        (∑ i ∈ I, ((predTopK i ∩ trueTopK i).card : ℝ) / (k : ℝ))
            ≤ ∑ _i ∈ I, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [div_le_one hkpos]
              have hle : (predTopK i ∩ trueTopK i).card ≤ (trueTopK i).card :=
                Finset.card_le_card Finset.inter_subset_right
              exact_mod_cast le_trans hle (hcard i hi)
        _ = (I.card : ℝ) := by simp

/-- Neighbor Recovery@`k` equals `1` iff the predicted and true `k`-neighbor sets match exactly
for every cell `i ∈ I` (`main.tex:815-816`). -/
theorem neighborRecoveryAtK_eq_one_iff {ι : Type*} [DecidableEq ι] {I : Finset ι}
    (hI : I.Nonempty) {k : ℕ} (hk : 0 < k) (predTopK trueTopK : ι → Finset ι)
    (hpred : ∀ i ∈ I, (predTopK i).card = k) (htrue : ∀ i ∈ I, (trueTopK i).card = k) :
    neighborRecoveryAtK I k predTopK trueTopK = 1 ↔ ∀ i ∈ I, predTopK i = trueTopK i := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  constructor
  · intro heq i hi
    unfold neighborRecoveryAtK at heq
    have hsum : ∑ j ∈ I, ((predTopK j ∩ trueTopK j).card : ℝ) / (k : ℝ) = (I.card : ℝ) :=
      (div_eq_one_iff_eq hIpos.ne').mp heq
    have hle : ∀ j ∈ I, ((predTopK j ∩ trueTopK j).card : ℝ) / (k : ℝ) ≤ 1 := by
      intro j hj
      rw [div_le_one hkpos]
      have h1 : (predTopK j ∩ trueTopK j).card ≤ (trueTopK j).card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [htrue j hj] at h1
      exact_mod_cast h1
    have hsum_ones : ∑ _j ∈ I, (1 : ℝ) = (I.card : ℝ) := by simp
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp (hsum.trans hsum_ones.symm)
    have hi_one : ((predTopK i ∩ trueTopK i).card : ℝ) / (k : ℝ) = 1 := hall i hi
    have hcard_inter : (predTopK i ∩ trueTopK i).card = k := by
      have hreal : ((predTopK i ∩ trueTopK i).card : ℝ) = (k : ℝ) :=
        (div_eq_one_iff_eq hkpos.ne').mp hi_one
      exact_mod_cast hreal
    have h1 : predTopK i ∩ trueTopK i = predTopK i :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hpred i hi, hcard_inter])
    have h2 : predTopK i ∩ trueTopK i = trueTopK i :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [htrue i hi, hcard_inter])
    exact h1.symm.trans h2
  · intro hall
    unfold neighborRecoveryAtK
    have hterm : ∀ i ∈ I, ((predTopK i ∩ trueTopK i).card : ℝ) / (k : ℝ) = 1 := by
      intro i hi
      rw [hall i hi, Finset.inter_self, htrue i hi, div_self hkpos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hIpos.ne']

/-- **Exact hypergeometric random-chance baseline for Neighbor Recovery@`k`** (§5.2,
`main.tex:817-819`): over `n = |U|` cells, a uniformly random `k`-element prediction set achieves
expected overlap fraction `E[|P ∩ T| / k] = k / n` (`10⁻⁵` for `k = 10, n = 10⁶`; `0.01` for
`k = 10, n = 1000`). -/
theorem expected_neighborRecovery_uniform_eq {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card U) (T : Finset U) (hT : T.card = k) :
    let hne : ((Finset.univ : Finset U).powersetCard k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
      exact Nat.choose_pos hkn
    (∑ P : Finset U,
        ((Cslib.Probability.PMF.uniformOfFinset
            ((Finset.univ : Finset U).powersetCard k) hne) P).toReal *
          (((P ∩ T).card : ℝ) / (k : ℝ))) =
      (k : ℝ) / (Fintype.card U : ℝ) := by
  intro hne
  set μ := Cslib.Probability.PMF.uniformOfFinset ((Finset.univ : Finset U).powersetCard k) hne
  have hcard_inter : ∀ P : Finset U,
      ((P ∩ T).card : ℝ) = ∑ x ∈ T, if x ∈ P then (1 : ℝ) else 0 := by
    intro P
    rw [Finset.sum_boole]
    have hfilt : (T.filter fun x ↦ x ∈ P) = P ∩ T := by
      ext x; simp [and_comm]
    rw [hfilt]
  have hprob_x : ∀ x : U,
      (∑ P : Finset U, (μ P).toReal * if x ∈ P then (1 : ℝ) else 0) =
        (k : ℝ) / (Fintype.card U : ℝ) := by
    intro x
    have h1 : (∑ P : Finset U, (μ P).toReal * if x ∈ P then (1 : ℝ) else 0) =
        (μ.toOuterMeasure {P : Finset U | x ∈ P}).toReal := by
      symm
      exact Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite μ {P : Finset U | x ∈ P}
    rw [h1]
    have hcard_univ : k ≤ (Finset.univ : Finset U).card := by simpa using hkn
    have h2 := uniformOfFinset_powersetCard_mem_prob (Finset.univ : Finset U) hcard_univ hne
      (Finset.mem_univ x)
    simpa [μ, Finset.card_univ] using h2
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  calc
    (∑ P : Finset U, (μ P).toReal * (((P ∩ T).card : ℝ) / (k : ℝ)))
        = (∑ P : Finset U, (μ P).toReal * ((P ∩ T).card : ℝ)) / (k : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun P _ ↦ by ring
    _ = (∑ P : Finset U, ∑ x ∈ T, (μ P).toReal * if x ∈ P then (1 : ℝ) else 0) / (k : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun P _ ↦ by rw [hcard_inter P, Finset.mul_sum]
    _ = (∑ x ∈ T, ∑ P : Finset U, (μ P).toReal * if x ∈ P then (1 : ℝ) else 0) / (k : ℝ) := by
          rw [Finset.sum_comm]
    _ = (∑ _x ∈ T, ((k : ℝ) / (Fintype.card U : ℝ))) / (k : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ hprob_x x
    _ = ((k : ℝ) * ((k : ℝ) / (Fintype.card U : ℝ))) / (k : ℝ) := by
          rw [Finset.sum_const, hT, nsmul_eq_mul]
    _ = (k : ℝ) / (Fintype.card U : ℝ) := by
          field_simp [hk_ne]

/-- Numerical check of the paper's two chance baselines for `k = 10`: `10 / 10⁶ = 10⁻⁵` on leaves
and `10 / 1000 = 0.01` on coarse cells (`main.tex:818`). -/
theorem neighborRecovery_chance_values :
    (10 : ℝ) / (10 ^ 6 : ℝ) = (1 : ℝ) / 100000 ∧ (10 : ℝ) / (1000 : ℝ) = (1 : ℝ) / 100 := by
  norm_num

end NeighborRecovery

section ParentRecoveryARI

/-- Number of same-cluster unordered pairs `∑_a choose(|f⁻¹(a) ∩ s|, 2)` induced by labeling `f`
on finite set `s` (`main.tex:762`, `main.tex:796`). -/
def sameClusterPairs {I A : Type*} [DecidableEq A] (s : Finset I) (f : I → A) : ℕ :=
  ∑ a ∈ s.image f, ((s.filter fun i ↦ f i = a).card).choose 2

/-- Hubert–Arabie Adjusted Rand Index (ARI) between two labelings `f₁, f₂` on finite set `s`
(`main.tex:760-765`, `main.tex:794-797`). -/
noncomputable def adjustedRandIndex {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset I) (f₁ : I → A) (f₂ : I → B) : ℝ :=
  ((sameClusterPairs s (fun i ↦ (f₁ i, f₂ i)) : ℝ) -
      (sameClusterPairs s f₁ : ℝ) * (sameClusterPairs s f₂ : ℝ) / ((s.card).choose 2 : ℝ)) /
    (((sameClusterPairs s f₁ : ℝ) + (sameClusterPairs s f₂ : ℝ)) / 2 -
      (sameClusterPairs s f₁ : ℝ) * (sameClusterPairs s f₂ : ℝ) / ((s.card).choose 2 : ℝ))

private lemma sum_choose_two_le_choose_two_sum {ι : Type*} (t : Finset ι) (w : ι → ℕ) :
    ∑ i ∈ t, (w i).choose 2 ≤ (∑ i ∈ t, w i).choose 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : (w a).choose 2 + (∑ i ∈ t, w i).choose 2 ≤
          (w a + ∑ i ∈ t, w i).choose 2 := by
        have h2 : ∀ x y : ℕ, x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := by
          intro x y
          rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
          have hx : 2 ∣ x * (x - 1) := Nat.even_mul_pred_self x |>.two_dvd
          have hy : 2 ∣ y * (y - 1) := Nat.even_mul_pred_self y |>.two_dvd
          have hxy : 2 ∣ (x + y) * (x + y - 1) := Nat.even_mul_pred_self (x + y) |>.two_dvd
          rcases hx with ⟨kx, hkx⟩
          rcases hy with ⟨ky, hky⟩
          rcases hxy with ⟨kxy, hkxy⟩
          have hmul : x * (x - 1) + y * (y - 1) ≤ (x + y) * (x + y - 1) := by
            rcases Nat.eq_zero_or_pos x with rfl | hxpos
            · simp
            · rcases Nat.eq_zero_or_pos y with rfl | hypos
              · simp
              · have h1 : x * (x - 1) + y * (y - 1) + 2 * x * y = (x + y) * (x + y - 1) := by
                  zify [hxpos, hypos, (show 1 ≤ x + y by omega)]
                  ring
                omega
          omega
        exact h2 _ _
      exact le_trans (Nat.add_le_add_left ih _) hadd

/-- `sameClusterPairs s f` depends only on the equivalence relation `f i = f j` on `s`. -/
theorem sameClusterPairs_eq_of_same_partition {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset I) (f₁ : I → A) (f₂ : I → B)
    (heq : ∀ i ∈ s, ∀ j ∈ s, f₁ i = f₁ j ↔ f₂ i = f₂ j) :
    sameClusterPairs s f₁ = sameClusterPairs s f₂ := by
  classical
  unfold sameClusterPairs
  have hmap : ∀ a ∈ s.image f₁, ∃ i ∈ s, f₁ i = a := fun a ha ↦ Finset.mem_image.mp ha
  refine Finset.sum_bij
    (fun a ha ↦ f₂ (Classical.choose (hmap a ha)))
    ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_image.mpr ⟨_, (Classical.choose_spec (hmap a ha)).1, rfl⟩
  · intro a₁ ha₁ a₂ ha₂ h2
    have hspec₁ := Classical.choose_spec (hmap a₁ ha₁)
    have hspec₂ := Classical.choose_spec (hmap a₂ ha₂)
    have h1 := (heq _ hspec₁.1 _ hspec₂.1).mpr h2
    rw [← hspec₁.2, ← hspec₂.2, h1]
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
    refine ⟨f₁ i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
    have hspec := Classical.choose_spec (hmap (f₁ i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    exact (heq _ hspec.1 _ hi).mp hspec.2
  · intro a ha
    have hspec := Classical.choose_spec (hmap a ha)
    congr 2
    refine Finset.filter_congr fun j hj ↦ ?_
    calc
      f₁ j = a ↔ f₁ j = f₁ (Classical.choose (hmap a ha)) := by rw [hspec.2]
      _ ↔ f₂ j = f₂ (Classical.choose (hmap a ha)) := heq j hj _ hspec.1

/-- `sameClusterPairs` is bounded above by the total number of pairs `s.card.choose 2`. -/
theorem sameClusterPairs_le_choose_two {I A : Type*} [DecidableEq A] (s : Finset I) (f : I → A) :
    sameClusterPairs s f ≤ s.card.choose 2 := by
  classical
  unfold sameClusterPairs
  have hsum : ∑ a ∈ s.image f, (s.filter fun i ↦ f i = a).card = s.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨f i, ⟨i, hi, rfl⟩, hi, rfl⟩⟩
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc
    (∑ a ∈ s.image f, ((s.filter fun i ↦ f i = a).card).choose 2)
        ≤ (∑ a ∈ s.image f, (s.filter fun i ↦ f i = a).card).choose 2 :=
          sum_choose_two_le_choose_two_sum _ _
    _ = s.card.choose 2 := by rw [hsum]

private lemma sameClusterPairs_prod_le_left {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset I) (f₁ : I → A) (f₂ : I → B) :
    sameClusterPairs s (fun i ↦ (f₁ i, f₂ i)) ≤ sameClusterPairs s f₁ := by
  classical
  unfold sameClusterPairs
  have hpart : ∀ a ∈ s.image f₁,
      ∑ p ∈ (s.image fun i ↦ (f₁ i, f₂ i)).filter (fun p ↦ p.1 = a),
        ((s.filter fun i ↦ (f₁ i, f₂ i) = p).card).choose 2 ≤
      ((s.filter fun i ↦ f₁ i = a).card).choose 2 := by
    intro a _
    have hsum_card :
        ∑ p ∈ (s.image fun i ↦ (f₁ i, f₂ i)).filter (fun p ↦ p.1 = a),
          (s.filter fun i ↦ (f₁ i, f₂ i) = p).card =
        (s.filter fun i ↦ f₁ i = a).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨p, ⟨_, hp1⟩, hi, hpi⟩
          exact ⟨hi, (congrArg Prod.fst hpi).trans hp1⟩
        · rintro ⟨hi, hia⟩
          exact ⟨(f₁ i, f₂ i), ⟨⟨i, hi, rfl⟩, hia⟩, hi, rfl⟩
      · intro p₁ _ p₂ _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc
      (∑ p ∈ (s.image fun i ↦ (f₁ i, f₂ i)).filter (fun p ↦ p.1 = a),
          ((s.filter fun i ↦ (f₁ i, f₂ i) = p).card).choose 2)
          ≤ (∑ p ∈ (s.image fun i ↦ (f₁ i, f₂ i)).filter (fun p ↦ p.1 = a),
              (s.filter fun i ↦ (f₁ i, f₂ i) = p).card).choose 2 :=
            sum_choose_two_le_choose_two_sum _ _
      _ = ((s.filter fun i ↦ f₁ i = a).card).choose 2 := by rw [hsum_card]
  have hfiber :
      (∑ p ∈ s.image (fun i ↦ (f₁ i, f₂ i)),
        ((s.filter fun i ↦ (f₁ i, f₂ i) = p).card).choose 2) =
      ∑ a ∈ s.image f₁,
        ∑ p ∈ (s.image fun i ↦ (f₁ i, f₂ i)).filter (fun p ↦ p.1 = a),
          ((s.filter fun i ↦ (f₁ i, f₂ i) = p).card).choose 2 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  rw [hfiber]
  exact Finset.sum_le_sum hpart

private lemma sameClusterPairs_prod_comm {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset I) (f₁ : I → A) (f₂ : I → B) :
    sameClusterPairs s (fun i ↦ (f₁ i, f₂ i)) = sameClusterPairs s (fun i ↦ (f₂ i, f₁ i)) := by
  refine sameClusterPairs_eq_of_same_partition s _ _ fun i _ j _ ↦ ?_
  simp only [Prod.mk.injEq, and_comm]

/-- Adjusted Rand Index is symmetric in the two clusterings. -/
theorem adjustedRandIndex_comm {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset I) (f₁ : I → A) (f₂ : I → B) :
    adjustedRandIndex s f₁ f₂ = adjustedRandIndex s f₂ f₁ := by
  unfold adjustedRandIndex
  rw [sameClusterPairs_prod_comm s f₁ f₂, mul_comm (sameClusterPairs s f₁ : ℝ),
    add_comm (sameClusterPairs s f₁ : ℝ)]

/-- Adjusted Rand Index is invariant under injective label permutations. -/
theorem adjustedRandIndex_comp_injective {I A B A' B' : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (s : Finset I) (f₁ : I → A) (f₂ : I → B) {e₁ : A → A'} {e₂ : B → B'}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) :
    adjustedRandIndex s (e₁ ∘ f₁) (e₂ ∘ f₂) = adjustedRandIndex s f₁ f₂ := by
  have h1 : sameClusterPairs s (e₁ ∘ f₁) = sameClusterPairs s f₁ :=
    sameClusterPairs_eq_of_same_partition s _ _ fun i _ j _ ↦ he₁.eq_iff
  have h2 : sameClusterPairs s (e₂ ∘ f₂) = sameClusterPairs s f₂ :=
    sameClusterPairs_eq_of_same_partition s _ _ fun i _ j _ ↦ he₂.eq_iff
  have h12 : sameClusterPairs s (fun i ↦ ((e₁ ∘ f₁) i, (e₂ ∘ f₂) i)) =
      sameClusterPairs s (fun i ↦ (f₁ i, f₂ i)) :=
    sameClusterPairs_eq_of_same_partition s _ _ fun i _ j _ ↦ by
      simp [Prod.mk.injEq, he₁.eq_iff, he₂.eq_iff]
  unfold adjustedRandIndex
  rw [h1, h2, h12]

/-- Adjusted Rand Index is always at most `1` whenever the denominator `maxIdx - expected > 0`
(`main.tex:814-816`). -/
theorem adjustedRandIndex_le_one {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset I) (f₁ : I → A) (f₂ : I → B)
    (hden :
      ((sameClusterPairs s f₁ : ℝ) * (sameClusterPairs s f₂ : ℝ)) / ((s.card).choose 2 : ℝ) <
        ((sameClusterPairs s f₁ : ℝ) + (sameClusterPairs s f₂ : ℝ)) / 2) :
    adjustedRandIndex s f₁ f₂ ≤ 1 := by
  unfold adjustedRandIndex
  have hpos : 0 < ((sameClusterPairs s f₁ : ℝ) + (sameClusterPairs s f₂ : ℝ)) / 2 -
      ((sameClusterPairs s f₁ : ℝ) * (sameClusterPairs s f₂ : ℝ)) / ((s.card).choose 2 : ℝ) := by
    linarith
  rw [div_le_one hpos]
  have hle1 : (sameClusterPairs s (fun i ↦ (f₁ i, f₂ i)) : ℝ) ≤ (sameClusterPairs s f₁ : ℝ) :=
    Nat.cast_le.mpr (sameClusterPairs_prod_le_left s f₁ f₂)
  have hle2 : (sameClusterPairs s (fun i ↦ (f₁ i, f₂ i)) : ℝ) ≤ (sameClusterPairs s f₂ : ℝ) := by
    rw [sameClusterPairs_prod_comm]
    exact Nat.cast_le.mpr (sameClusterPairs_prod_le_left s f₂ f₁)
  linarith

/-- **Exact recovery gives `ARI = 1`** (`main.tex:815-816`):
whenever `f₁` and `f₂` induce the exact same nontrivial partition on `s`
(`0 < sameClusterPairs s f₁ < s.card.choose 2`), `adjustedRandIndex s f₁ f₂ = 1`. -/
theorem adjustedRandIndex_eq_one_of_same_partition {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset I) (f₁ : I → A) (f₂ : I → B)
    (heq : ∀ i ∈ s, ∀ j ∈ s, f₁ i = f₁ j ↔ f₂ i = f₂ j)
    (hpos : 0 < sameClusterPairs s f₁)
    (hlt : sameClusterPairs s f₁ < (s.card).choose 2) :
    adjustedRandIndex s f₁ f₂ = 1 := by
  have h2 : sameClusterPairs s f₂ = sameClusterPairs s f₁ :=
    (sameClusterPairs_eq_of_same_partition s f₁ f₂ heq).symm
  have h12 : sameClusterPairs s (fun i ↦ (f₁ i, f₂ i)) = sameClusterPairs s f₁ :=
    sameClusterPairs_eq_of_same_partition s _ _ fun i hi j hj ↦ by
      simp only [Prod.mk.injEq, and_iff_left_iff_imp]
      exact (heq i hi j hj).mp
  unfold adjustedRandIndex
  rw [h12, h2]
  have hApos : (0 : ℝ) < (sameClusterPairs s f₁ : ℝ) := Nat.cast_pos.mpr hpos
  have hAlt : (sameClusterPairs s f₁ : ℝ) < ((s.card).choose 2 : ℝ) := Nat.cast_lt.mpr hlt
  have hTpos : (0 : ℝ) < ((s.card).choose 2 : ℝ) := lt_trans hApos hAlt
  have hhalf : ((sameClusterPairs s f₁ : ℝ) + (sameClusterPairs s f₁ : ℝ)) / 2 =
      (sameClusterPairs s f₁ : ℝ) := by ring
  rw [hhalf]
  have hden_ne : (sameClusterPairs s f₁ : ℝ) -
      (sameClusterPairs s f₁ : ℝ) * (sameClusterPairs s f₁ : ℝ) / ((s.card).choose 2 : ℝ) ≠ 0 := by
    have hlt_exp :
        (sameClusterPairs s f₁ : ℝ) * (sameClusterPairs s f₁ : ℝ) / ((s.card).choose 2 : ℝ) <
          (sameClusterPairs s f₁ : ℝ) := by
      rw [div_lt_iff₀ hTpos]
      nlinarith
    linarith
  exact div_self hden_ne

/-- Query-support signature of a cell `i`: the set of queries accessing `i`. -/
def querySupport {Q α : Type*} [DecidableEq α] (queries : Finset Q) (obs : Q → Finset α)
    (i : α) : Finset Q :=
  queries.filter fun q ↦ i ∈ obs q

/-- **Exact Parent Recovery from coarse-pick co-access** (§5.1–5.2, `main.tex:760-765`,
`main.tex:828-831`): if every evaluated leaf is accessed at least once, distinct coarse parents
have distinct query supports, and the parent partition is nontrivial, then unit co-access
(`J_{ij} = 1`) characterizes same-parent equivalence identically and achieves `ARI = 1`. -/
theorem parentRecovery_ari_eq_one {Q Base Leaf Coarse : Type*}
    [Fintype Leaf] [DecidableEq Q] [DecidableEq Leaf] [DecidableEq Coarse]
    (H : TwoLevelHierarchy Base Leaf Coarse) (queries : Finset Q)
    (coarsePick : Q → Finset Coarse) (leaves : Finset Leaf)
    (hacc : ∀ i ∈ leaves, 0 < accessCount queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i)
    (hsep : ∀ i ∈ leaves, ∀ j ∈ leaves,
      querySupport queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i =
        querySupport queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) j →
      H.parent i = H.parent j)
    (hpos : 0 < sameClusterPairs leaves H.parent)
    (hlt : sameClusterPairs leaves H.parent < leaves.card.choose 2) :
    (∀ i ∈ leaves, ∀ j ∈ leaves,
        normalizedCoAccess queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i j = 1 ↔
          H.parent i = H.parent j) ∧
      adjustedRandIndex leaves
        (querySupport queries (fun q ↦ H.coarseNeighborhood (coarsePick q))) H.parent = 1 := by
  have heq : ∀ i ∈ leaves, ∀ j ∈ leaves,
      querySupport queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i =
        querySupport queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) j ↔
      H.parent i = H.parent j := by
    intro i hi j hj
    refine ⟨hsep i hi j hj, fun hpar ↦ ?_⟩
    exact Finset.filter_congr fun q _ ↦ H.same_parent_mem_coarseNeighborhood_iff hpar (coarsePick q)
  refine ⟨fun i hi j hj ↦ ?_, ?_⟩
  · rw [normalizedCoAccess_eq_one_iff]
    exact ⟨fun ⟨_, hs⟩ ↦ (heq i hi j hj).mp hs, fun hpar ↦ ⟨hacc i hi, (heq i hi j hj).mpr hpar⟩⟩
  · rw [adjustedRandIndex_comm]
    exact adjustedRandIndex_eq_one_of_same_partition leaves H.parent _
      (fun i hi j hj ↦ (heq i hi j hj).symm) hpos hlt

/-- **Zero cross-parent merges in strongest-partner co-access linking** (§5.2, `main.tex:794-796`):
when `i` has at least one same-parent sibling and every cross-parent leaf has strictly sub-unit
co-access (`J_{ik} < 1`), any strongest co-access partner `p ≠ i` of `i` shares `i`'s coarse
parent. -/
theorem strongestPartner_same_parent {Q Base Leaf Coarse : Type*}
    [Fintype Leaf] [DecidableEq Leaf] [DecidableEq Coarse]
    (H : TwoLevelHierarchy Base Leaf Coarse) (queries : Finset Q)
    (coarsePick : Q → Finset Coarse) {i p : Leaf}
    (hi : 0 < accessCount queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i)
    (hsib : ∃ s : Leaf, s ≠ i ∧ H.parent s = H.parent i)
    (hcross : ∀ k : Leaf, H.parent k ≠ H.parent i →
      normalizedCoAccess queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i k < 1)
    (hbest : ∀ j : Leaf, j ≠ i →
      normalizedCoAccess queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i j ≤
        normalizedCoAccess queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i p) :
    H.parent p = H.parent i := by
  by_contra hne
  rcases hsib with ⟨s, hsi, hspar⟩
  have h1 : normalizedCoAccess queries (fun q ↦ H.coarseNeighborhood (coarsePick q)) i s = 1 :=
    coarsePick_coAccess_eq_one_of_same_parent H queries coarsePick hspar.symm hi
  have hle := hbest s hsi
  have hlt := hcross p hne
  linarith

end ParentRecoveryARI

section SimilarityLift

/-- Query-similarity lift `μ_cond / μ_rand` (`main.tex:797-798`, `main.tex:819-824`). -/
noncomputable def similarityLift (condMean randMean : ℝ) : ℝ :=
  condMean / randMean

/-- Mean pairwise similarity over a finite set of query pairs. -/
noncomputable def meanPairSim {Q : Type*} (pairs : Finset (Q × Q)) (sim : Q → Q → ℝ) : ℝ :=
  (∑ p ∈ pairs, sim p.1 p.2) / (pairs.card : ℝ)

/-- Lift equals `1` iff conditional and random-pair means coincide (for nonzero baseline). -/
theorem similarityLift_eq_one_iff {condMean randMean : ℝ} (hr : randMean ≠ 0) :
    similarityLift condMean randMean = 1 ↔ condMean = randMean :=
  div_eq_one_iff_eq hr

/-- Lift exceeds `1` iff shared-cell pairs have strictly higher mean similarity than random pairs
(for positive baseline, `main.tex:821-822`). -/
theorem similarityLift_gt_one_iff {condMean randMean : ℝ} (hr : 0 < randMean) :
    1 < similarityLift condMean randMean ↔ randMean < condMean :=
  one_lt_div hr

/-- **Baseline dependence of similarity lift** (§5.2, `main.tex:838-841`, `main.tex:860-862`):
a corpus with lower positive random-pair cosine baseline (`0 < r₁ < r₂`, e.g. Deep1B `0.07` vs.
DataComp `0.44`) achieves strictly higher similarity lift for the same or larger additive
conditional cosine gain (`0 < Δ₂ ≤ Δ₁`). -/
theorem similarityLift_gt_of_lower_baseline {r₁ r₂ Δ₁ Δ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hΔ₂ : 0 < Δ₂) (hΔ : Δ₂ ≤ Δ₁) :
    similarityLift (r₂ + Δ₂) r₂ < similarityLift (r₁ + Δ₁) r₁ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  unfold similarityLift
  rw [add_div, add_div, div_self hr₁.ne', div_self hr₂.ne']
  have h1 : Δ₂ / r₂ < Δ₂ / r₁ := div_lt_div_of_pos_left hΔ₂ hr₁ hr
  have h2 : Δ₂ / r₁ ≤ Δ₁ / r₁ := div_le_div_of_nonneg_right hΔ hr₁.le
  linarith

/-- Under universal padding where every query fetches every cell (`obs q = Finset.univ`), every
query pair shares a cell so the conditioned similarity equals the random-pair baseline and
`similarityLift = 1` (`main.tex:823-824`). -/
theorem similarityLift_eq_one_of_universal_pad {Q α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (pairs : Finset (Q × Q)) (sim : Q → Q → ℝ)
    (hrand : meanPairSim pairs sim ≠ 0) :
    let sharedPairs := pairs.filter fun _ ↦
      ((Finset.univ : Finset α) ∩ (Finset.univ : Finset α)).Nonempty
    similarityLift (meanPairSim sharedPairs sim) (meanPairSim pairs sim) = 1 := by
  intro sharedPairs
  have hshared : sharedPairs = pairs := by
    ext p
    simp [sharedPairs, Finset.univ_nonempty]
  rw [hshared]
  exact (similarityLift_eq_one_iff hrand).mpr rfl

/-- Non-degenerate joint-hypothesis witness inhabiting `TwoLevelHierarchy`,
`parentRecovery_ari_eq_one`, `normalizedCoAccess_eq_cosineSim_membershipVec`, and
`jaccard_seededPad_eq_groupFootprint` simultaneously on 4 leaves, 2 coarse cells, and 2 queries.
-/
theorem leakageMetrics_nonvacuity :
    ∃ (H : TwoLevelHierarchy (Fin 4) (Fin 4) (Fin 2))
      (coarsePick : Fin 2 → Finset (Fin 2))
      (g : Fin 4 → Finset (Fin 4)),
      IsPartitionGroupMap g 2 ∧
      adjustedRandIndex Finset.univ
        (querySupport Finset.univ (fun q ↦ H.coarseNeighborhood (coarsePick q))) H.parent = 1 ∧
      normalizedCoAccess Finset.univ (fun q ↦ H.coarseNeighborhood (coarsePick q)) 0 1 = 1 ∧
      normalizedCoAccess Finset.univ (fun q ↦ H.coarseNeighborhood (coarsePick q)) 0 2 = 0 ∧
      Cslib.Probability.jaccard (seededPad g ({0} : Finset (Fin 4)))
          (seededPad g ({1} : Finset (Fin 4))) = 1 := by
  let H : TwoLevelHierarchy (Fin 4) (Fin 4) (Fin 2) :=
    { leafOf := id
      parent := fun ℓ ↦ if ℓ.val < 2 then 0 else 1 }
  let coarsePick : Fin 2 → Finset (Fin 2) := fun q ↦ {q}
  let g : Fin 4 → Finset (Fin 4) := fun i ↦ if i.val < 2 then {0, 1} else {2, 3}
  have hpart : IsPartitionGroupMap g 2 := by
    rw [isPartitionGroupMap_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [g]
    · intro r; fin_cases r <;> decide
    · intro r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> decide
  have hacc : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      0 < accessCount Finset.univ (fun q ↦ H.coarseNeighborhood (coarsePick q)) i := by
    intro i _
    unfold accessCount
    refine Finset.card_pos.mpr ⟨H.parent i, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      (TwoLevelHierarchy.mem_coarseNeighborhood_iff H).mpr (by simp [coarsePick])⟩
  have hsep : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      querySupport Finset.univ (fun q ↦ H.coarseNeighborhood (coarsePick q)) i =
        querySupport Finset.univ (fun q ↦ H.coarseNeighborhood (coarsePick q)) j →
      H.parent i = H.parent j := by
    intro i _ j _ hq
    have hmem : H.parent i ∈ querySupport Finset.univ
        (fun q ↦ H.coarseNeighborhood (coarsePick q)) i := by
      rw [querySupport, Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        (TwoLevelHierarchy.mem_coarseNeighborhood_iff H).mpr (by simp [coarsePick])⟩
    rw [hq, querySupport, Finset.mem_filter, TwoLevelHierarchy.mem_coarseNeighborhood_iff] at hmem
    have hEq : H.parent j = H.parent i := Finset.mem_singleton.mp hmem.2
    exact hEq.symm
  have hpos : 0 < sameClusterPairs (Finset.univ : Finset (Fin 4)) H.parent := by
    decide
  have hlt : sameClusterPairs (Finset.univ : Finset (Fin 4)) H.parent <
      (Finset.univ : Finset (Fin 4)).card.choose 2 := by
    decide
  have hari := (parentRecovery_ari_eq_one H Finset.univ coarsePick Finset.univ
    hacc hsep hpos hlt).2
  have h01 : normalizedCoAccess Finset.univ
      (fun q ↦ H.coarseNeighborhood (coarsePick q)) 0 1 = 1 :=
    coarsePick_coAccess_eq_one_of_same_parent H Finset.univ coarsePick
      (by decide) (hacc 0 (Finset.mem_univ _))
  have h02 : normalizedCoAccess Finset.univ
      (fun q ↦ H.coarseNeighborhood (coarsePick q)) 0 2 = 0 := by
    have hco0 : coAccessCount Finset.univ
        (fun q ↦ H.coarseNeighborhood (coarsePick q)) 0 2 = 0 := by
      unfold coAccessCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _
      rw [TwoLevelHierarchy.mem_coarseNeighborhood_iff,
        TwoLevelHierarchy.mem_coarseNeighborhood_iff]
      fin_cases q <;> simp [H, coarsePick]
    unfold normalizedCoAccess
    rw [hco0]
    simp
  have hjacc : Cslib.Probability.jaccard (seededPad g ({0} : Finset (Fin 4)))
      (seededPad g ({1} : Finset (Fin 4))) = 1 := by
    rw [jaccard_seededPad_eq_groupFootprint (by omega) hpart]
    have hg01 : groupFootprint g ({0} : Finset (Fin 4)) =
        groupFootprint g ({1} : Finset (Fin 4)) := by
      decide
    rw [hg01, Cslib.Probability.jaccard_self]
  exact ⟨H, coarsePick, g, hpart, hari, h01, h02, hjacc⟩

end SimilarityLift

end Papers.arxiv_2608_21131
