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
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Access-Pattern Defenses, Repeated-Query Intersection Attack, and Equal-Budget Padding
(`arXiv:2608.21131`)

Formalizes the access-pattern padding defenses (no padding, fresh random padding, seeded
fixed-group padding), the repeated-query intersection attack `R_t(q) = ⋂_{i=1}^t O_i(q)`, the
contrast between seeded durability and exponential collapse of random padding under i.i.d.
repeats (using `Cslib.Probability.PMF.iid`), single-observation collapse at `t = 1`, and the
equal-budget defense algebra `B = N_c G_c = N_ℓ G_ℓ` (§5.1–5.2, `main.tex:696-720`,
`main.tex:734-737`, `main.tex:768-779`, `main.tex:899-959`) from Isozaki, Bratina, and Kim
(`arXiv:2608.21131`).

## Main definitions

* `randomPad`, `seededPad`: fresh random decoy union `S ∪ D` and deterministic fixed-group union
  `⋃_{r ∈ S} g(r)`.
* `IsAnonymityGroupMap`, `IsPartitionGroupMap`: size-`G` anonymity-group predicates.
* `intersectionAttack`: `t`-repeat observation intersection `⋂_{i : Fin t} O_i`.
* `randomResidual`, `decoyInclusionProb`, `expectedRandomResidualCard`: i.i.d. random-padding
  residual set, per-decoy inclusion probability `p_x`, and expected residual cardinality `E[|R_t|]`.
* `uniformDecoyPMF`: uniform distribution over `m`-element decoy subsets of `univ \ S`.

## Main results

* `subset_intersectionAttack`, `intersectionAttack_one`, `intersectionAttack_antitone`: true
  cells always survive, `t = 1` collapses to a single observation, and `R_t` narrows monotonically.
* `intersectionAttack_seededPad_eq`: seeded padding is strictly invariant under any `t ≥ 1`
  repeats (`R_t(q) = ⋃_{r ∈ S(q)} g(r)`).
* `randomResidual_mem_prob_eq_pow`: under `Cslib.Probability.PMF.iid`, every decoy `x ∉ S`
  survives `t` repeats with exact probability `p_x ^ t`.
* `expectedRandomResidualCard_eq`: `E[|R_t|] = |S| + ∑_{x ∉ S} p_x ^ t`.
* `tendsto_expectedRandomResidualCard`, `tendsto_randomResidual_exact_recovery`: whenever
  `p_x < 1` for all `x ∉ S`, `E[|R_t|] → |S|` and `P[R_t = S] → 1` as `t → ∞`.
* `decoyInclusionProb_uniformDecoyPMF`, `expectedRandomResidualCard_uniform`: for uniform
  `m`-decoy draws (`m < |U \ S|`), `p_x = m / |U \ S|` and
  `E[|R_t|] = |S| + |U \ S| * (m / |U \ S|) ^ t → |S|`.
* `equalBudget_group_ratio`, `equalBudget_coarse_gt_leaf`, `equalBudget_datacomp_operating_point`:
  under shared budget `B = N_c G_c = N_ℓ G_ℓ`, `G_c / G_ℓ = N_ℓ / N_c`, so `N_c < N_ℓ` gives a
  strictly larger coarse anonymity group (`G_c = 4 G_ℓ` at `N_c = 16, N_ℓ = 64`).
-/

public section

namespace Papers.arxiv_2608_21131

open scoped ENNReal

section PaddingSchemes

/-- Random-padded observation `O = S ∪ D` with fresh decoy set `D` (`main.tex:699-701`). -/
def randomPad {α : Type*} [DecidableEq α] (S D : Finset α) : Finset α :=
  S ∪ D

/-- Seeded (fixed-group) padded observation `O = ⋃_{r ∈ S} g(r)` (`main.tex:701-703`). -/
def seededPad {α : Type*} [DecidableEq α] (g : α → Finset α) (S : Finset α) : Finset α :=
  S.biUnion g

/-- Fixed anonymity-group map of uniform size `G` containing each cell itself (`main.tex:701-702`).
-/
def IsAnonymityGroupMap {α : Type*} (g : α → Finset α) (G : ℕ) : Prop :=
  (∀ r, r ∈ g r) ∧ (∀ r, (g r).card = G)

/-- Partition-based anonymity-group map: every cell belongs to a size-`G` block and any two blocks
are either equal or disjoint (`main.tex:701-703`, `main.tex:771-776`). -/
def IsPartitionGroupMap {α : Type*} (g : α → Finset α) (G : ℕ) : Prop :=
  IsAnonymityGroupMap g G ∧ ∀ r₁ r₂, g r₁ = g r₂ ∨ Disjoint (g r₁) (g r₂)

/-- Membership characterization of `seededPad g S`. -/
@[simp]
theorem mem_seededPad_iff {α : Type*} [DecidableEq α] (g : α → Finset α) (S : Finset α) (x : α) :
    x ∈ seededPad g S ↔ ∃ r ∈ S, x ∈ g r := by
  simp [seededPad]

/-- Seeded padding of the empty set is empty. -/
@[simp]
theorem seededPad_empty {α : Type*} [DecidableEq α] (g : α → Finset α) :
    seededPad g ∅ = ∅ := by
  simp [seededPad]

/-- Characterization of `IsPartitionGroupMap g G`. -/
theorem isPartitionGroupMap_iff {α : Type*} (g : α → Finset α) (G : ℕ) :
    IsPartitionGroupMap g G ↔
      (∀ r, r ∈ g r) ∧ (∀ r, (g r).card = G) ∧
        ∀ r₁ r₂, g r₁ = g r₂ ∨ Disjoint (g r₁) (g r₂) := by
  unfold IsPartitionGroupMap IsAnonymityGroupMap
  exact and_assoc

/-- Every cell lies in its own anonymity group under a partition group map. -/
theorem IsPartitionGroupMap.mem_self {α : Type*} {g : α → Finset α} {G : ℕ}
    (h : IsPartitionGroupMap g G) (r : α) : r ∈ g r :=
  h.1.1 r

/-- Every anonymity group has size `G` under a partition group map. -/
theorem IsPartitionGroupMap.card_eq {α : Type*} {g : α → Finset α} {G : ℕ}
    (h : IsPartitionGroupMap g G) (r : α) : (g r).card = G :=
  h.1.2 r

/-- Any two anonymity groups are either equal or disjoint under a partition group map. -/
theorem IsPartitionGroupMap.eq_or_disjoint {α : Type*} {g : α → Finset α} {G : ℕ}
    (h : IsPartitionGroupMap g G) (r₁ r₂ : α) : g r₁ = g r₂ ∨ Disjoint (g r₁) (g r₂) :=
  h.2 r₁ r₂

/-- The true access set `S` is always contained in `randomPad S D`. -/
theorem subset_randomPad {α : Type*} [DecidableEq α] (S D : Finset α) :
    S ⊆ randomPad S D :=
  Finset.subset_union_left

/-- The true access set `S` is contained in `seededPad g S` whenever `r ∈ g r` for all `r ∈ S`. -/
theorem subset_seededPad {α : Type*} [DecidableEq α] {g : α → Finset α} {S : Finset α}
    (hmem : ∀ r ∈ S, r ∈ g r) :
    S ⊆ seededPad g S := by
  intro r hr
  exact Finset.mem_biUnion.mpr ⟨r, hr, hmem r hr⟩

/-- Upper bound on seeded-padded observation size when each group has size `G`. -/
theorem card_seededPad_le {α : Type*} [DecidableEq α] {g : α → Finset α} {S : Finset α} {G : ℕ}
    (hcard : ∀ r ∈ S, (g r).card = G) :
    (seededPad g S).card ≤ S.card * G := by
  calc
    (seededPad g S).card ≤ ∑ r ∈ S, (g r).card := Finset.card_biUnion_le
    _ = ∑ _r ∈ S, G := Finset.sum_congr rfl hcard
    _ = S.card * G := by simp

/-- Exact seeded-padded observation size `|S| * G` when the selected cells have pairwise disjoint
size-`G` anonymity groups. -/
theorem card_seededPad_eq_of_pairwiseDisjoint {α : Type*} [DecidableEq α]
    {g : α → Finset α} {S : Finset α} {G : ℕ}
    (hcard : ∀ r ∈ S, (g r).card = G)
    (hdisj : (S : Set α).PairwiseDisjoint g) :
    (seededPad g S).card = S.card * G := by
  rw [seededPad, Finset.card_biUnion hdisj]
  calc
    (∑ r ∈ S, (g r).card) = ∑ _r ∈ S, G := Finset.sum_congr rfl hcard
    _ = S.card * G := by simp

end PaddingSchemes

section IntersectionAttackDeterministic

/-- Repeated-observation intersection attack `R_t = ⋂_{i : Fin t} O_i` (`main.tex:710-713`). -/
def intersectionAttack {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (obs : Fin t → Finset α) : Finset α :=
  Finset.univ.filter fun x ↦ ∀ i : Fin t, x ∈ obs i

/-- Membership characterization of `intersectionAttack`. -/
@[simp]
theorem mem_intersectionAttack_iff {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (obs : Fin t → Finset α) (x : α) :
    x ∈ intersectionAttack obs ↔ ∀ i : Fin t, x ∈ obs i := by
  simp [intersectionAttack]

/-- Any true access set `S` present in every observation survives the intersection attack. -/
theorem subset_intersectionAttack {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    {S : Finset α} {obs : Fin t → Finset α} (h : ∀ i : Fin t, S ⊆ obs i) :
    S ⊆ intersectionAttack obs := by
  intro x hx
  rw [mem_intersectionAttack_iff]
  exact fun i ↦ h i hx

/-- At `t = 1`, the intersection attack collapses to the single observation (`main.tex:718-720`). -/
@[simp]
theorem intersectionAttack_one {α : Type*} [Fintype α] [DecidableEq α]
    (obs : Fin 1 → Finset α) :
    intersectionAttack obs = obs 0 := by
  ext x
  simp only [mem_intersectionAttack_iff, Fin.forall_fin_one]

/-- Adding one more repeated observation intersects the previous residual set with the new
observation. -/
theorem intersectionAttack_succ {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (obs : Fin (t + 1) → Finset α) :
    intersectionAttack obs =
      intersectionAttack (fun i : Fin t ↦ obs i.castSucc) ∩ obs (Fin.last t) := by
  ext x
  simp only [mem_intersectionAttack_iff, Finset.mem_inter, Fin.forall_fin_succ']

/-- Repeated observation narrows the candidate set monotonically as `t` increases
(`main.tex:734-737`). -/
theorem intersectionAttack_antitone {α : Type*} [Fintype α] [DecidableEq α]
    (obs : ℕ → Finset α) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    intersectionAttack (fun i : Fin t₂ ↦ obs i.val) ⊆
      intersectionAttack (fun i : Fin t₁ ↦ obs i.val) := by
  intro x hx
  rw [mem_intersectionAttack_iff] at hx ⊢
  intro i
  exact hx ⟨i.val, lt_of_lt_of_le i.isLt hle⟩

/-- Cardinality of the intersection set is non-increasing in the number of repeats `t`. -/
theorem card_intersectionAttack_antitone {α : Type*} [Fintype α] [DecidableEq α]
    (obs : ℕ → Finset α) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (intersectionAttack (fun i : Fin t₂ ↦ obs i.val)).card ≤
      (intersectionAttack (fun i : Fin t₁ ↦ obs i.val)).card :=
  Finset.card_le_card (intersectionAttack_antitone obs hle)

/-- **Seeded padding durability** (§5.1, `main.tex:715-716`, `main.tex:771-776`):
because seeded padding fetches the exact same fixed-group union `⋃_{r ∈ S} g(r)` on every repeat,
the intersection attack leaves the observation strictly unchanged for all `t ≥ 1`. -/
theorem intersectionAttack_seededPad_eq {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → Finset α) (S : Finset α) {t : ℕ} (ht : 0 < t) :
    intersectionAttack (fun _ : Fin t ↦ seededPad g S) = seededPad g S := by
  ext x
  simp only [mem_intersectionAttack_iff]
  exact ⟨fun h ↦ h ⟨0, ht⟩, fun hx _ ↦ hx⟩

/-- Under seeded padding, the residual hiding-set size stays flat across all `t ≥ 1` repeats
(`main.tex:736-737`, `main.tex:772-774`). -/
theorem card_intersectionAttack_seededPad_eq {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → Finset α) (S : Finset α) {t : ℕ} (ht : 0 < t) :
    (intersectionAttack (fun _ : Fin t ↦ seededPad g S)).card = (seededPad g S).card := by
  rw [intersectionAttack_seededPad_eq g S ht]

end IntersectionAttackDeterministic

section RandomPaddingCollapse

/-- Single-observation inclusion probability `p_x = P_{D ~ μ}[x ∈ D]` of cell `x` in a fresh
random decoy set `D`. -/
noncomputable def decoyInclusionProb {α : Type*} (μ : PMF (Finset α)) (x : α) : ℝ :=
  (μ.toOuterMeasure {D : Finset α | x ∈ D}).toReal

/-- Single-observation decoy inclusion probability lies in `[0, 1]`. -/
theorem decoyInclusionProb_mem_Icc {α : Type*} (μ : PMF (Finset α)) (x : α) :
    0 ≤ decoyInclusionProb μ x ∧ decoyInclusionProb μ x ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _⟩

private lemma iid_forall_mem_ennreal {α : Type*} [Finite α] (μ : PMF (Finset α)) (x : α) (t : ℕ) :
    (Cslib.Probability.PMF.iid μ t).toOuterMeasure {D : Fin t → Finset α | ∀ i, x ∈ D i} =
      (μ.toOuterMeasure {D : Finset α | x ∈ D}) ^ t := by
  classical
  have := Fintype.ofFinite α
  have hlhs :
      (Cslib.Probability.PMF.iid μ t).toOuterMeasure {D : Fin t → Finset α | ∀ i, x ∈ D i} =
        ∑ D : Fin t → Finset α,
          ∏ i : Fin t, (if x ∈ D i then μ (D i) else 0) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Cslib.Probability.PMF.iid_apply]
    by_cases h : ∀ i : Fin t, x ∈ D i
    · have hmem : D ∈ {D : Fin t → Finset α | ∀ i, x ∈ D i} := h
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [h i]
    · have hmem : D ∉ {D : Fin t → Finset α | ∀ i, x ∈ D i} := h
      rw [Set.indicator_of_notMem hmem, mul_zero]
      push Not at h
      rcases h with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hrhs :
      (μ.toOuterMeasure {D : Finset α | x ∈ D}) ^ t =
        ∏ _i : Fin t, ∑ D : Finset α, (if x ∈ D then μ D else 0) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    by_cases h : x ∈ D
    · have hmem : D ∈ {D : Finset α | x ∈ D} := h
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      simp [h]
    · have hmem : D ∉ {D : Finset α | x ∈ D} := h
      rw [Set.indicator_of_notMem hmem, mul_zero]
      simp [h]
  rw [hlhs, hrhs, Fintype.prod_sum]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Residual candidate set after intersecting `t` random-padded observations `S ∪ D_i`
(`main.tex:700`, `main.tex:712-715`). -/
def randomResidual (S : Finset α) {t : ℕ} (D : Fin t → Finset α) : Finset α :=
  intersectionAttack (fun i ↦ randomPad S (D i))

/-- Membership characterization of `randomResidual S D`. -/
theorem mem_randomResidual_iff (S : Finset α) {t : ℕ} (D : Fin t → Finset α) (x : α) :
    x ∈ randomResidual S D ↔ x ∈ S ∨ ∀ i : Fin t, x ∈ D i := by
  simp only [randomResidual, mem_intersectionAttack_iff, randomPad, Finset.mem_union]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- The true access set `S` is always a subset of `randomResidual S D`. -/
theorem subset_randomResidual (S : Finset α) {t : ℕ} (D : Fin t → Finset α) :
    S ⊆ randomResidual S D :=
  subset_intersectionAttack fun _ ↦ subset_randomPad S _

/-- **Per-decoy exponential decay under i.i.d. repeats** (`main.tex:714-715`):
under `t` i.i.d. fresh decoy draws `D ~ iid μ t`, any decoy cell `x ∉ S` survives the
intersection attack with exact probability `(decoyInclusionProb μ x) ^ t`. -/
theorem randomResidual_mem_prob_eq_pow (μ : PMF (Finset α)) (S : Finset α)
    {x : α} (hx : x ∉ S) (t : ℕ) :
    ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
        {D : Fin t → Finset α | x ∈ randomResidual S D}).toReal =
      (decoyInclusionProb μ x) ^ t := by
  have hset : {D : Fin t → Finset α | x ∈ randomResidual S D} =
      {D : Fin t → Finset α | ∀ i, x ∈ D i} := by
    ext D
    simp [mem_randomResidual_iff, hx]
  rw [hset, iid_forall_mem_ennreal, ENNReal.toReal_pow, decoyInclusionProb]

/-- Expected residual candidate-set size `E_{D ~ iid μ t}[|R_t(q)|]` under `t` independent random
padding draws (`main.tex:734-737`). -/
noncomputable def expectedRandomResidualCard (μ : PMF (Finset α)) (S : Finset α) (t : ℕ) : ℝ :=
  ∑ D : Fin t → Finset α,
    ((Cslib.Probability.PMF.iid μ t) D).toReal * ((randomResidual S D).card : ℝ)

private lemma sum_pmf_toReal_eq_one {β : Type*} [Fintype β] (p : PMF β) :
    ∑ b : β, (p b).toReal = 1 := by
  have htsum : ∑ b : β, p b = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hne : ∀ b ∈ (Finset.univ : Finset β), p b ≠ ⊤ := fun b _ ↦ p.apply_ne_top b
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

/-- **Exact expected narrowing formula** (`main.tex:714-715`, `main.tex:734-736`):
under `t` i.i.d. fresh decoy draws `D ~ iid μ t`,
`E[|R_t(q)|] = |S| + ∑_{x ∉ S} (decoyInclusionProb μ x) ^ t`. -/
theorem expectedRandomResidualCard_eq (μ : PMF (Finset α)) (S : Finset α) (t : ℕ) :
    expectedRandomResidualCard μ S t =
      (S.card : ℝ) + ∑ x ∈ Finset.univ \ S, (decoyInclusionProb μ x) ^ t := by
  unfold expectedRandomResidualCard
  have hcard : ∀ D : Fin t → Finset α,
      ((randomResidual S D).card : ℝ) =
        ∑ x : α, if x ∈ randomResidual S D then (1 : ℝ) else 0 := by
    intro D
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun x ↦ x ∈ randomResidual S D) = randomResidual S D := by
      ext x
      simp
    rw [hfilt]
  calc
    (∑ D : Fin t → Finset α,
        ((Cslib.Probability.PMF.iid μ t) D).toReal * ((randomResidual S D).card : ℝ))
        = ∑ D : Fin t → Finset α, ∑ x : α,
            ((Cslib.Probability.PMF.iid μ t) D).toReal *
              (if x ∈ randomResidual S D then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun D _ ↦ ?_
          rw [hcard D, Finset.mul_sum]
    _ = ∑ x : α, ∑ D : Fin t → Finset α,
            ((Cslib.Probability.PMF.iid μ t) D).toReal *
              (if x ∈ randomResidual S D then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ x : α,
            ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
              {D : Fin t → Finset α | x ∈ randomResidual S D}).toReal := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          symm
          exact Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite _ _
    _ = (∑ x ∈ S,
            ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
              {D : Fin t → Finset α | x ∈ randomResidual S D}).toReal) +
          ∑ x ∈ Finset.univ \ S,
            ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
              {D : Fin t → Finset α | x ∈ randomResidual S D}).toReal := by
          rw [← Finset.sum_union Finset.disjoint_sdiff]
          congr 1
          ext x
          simp
    _ = (S.card : ℝ) + ∑ x ∈ Finset.univ \ S, (decoyInclusionProb μ x) ^ t := by
          congr 1
          · have hones : ∀ x ∈ S,
                ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
                  {D : Fin t → Finset α | x ∈ randomResidual S D}).toReal = 1 := by
              intro x hx
              have huniv : {D : Fin t → Finset α | x ∈ randomResidual S D} = Set.univ := by
                ext D
                simp [mem_randomResidual_iff, hx]
              rw [huniv, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              simpa using sum_pmf_toReal_eq_one (Cslib.Probability.PMF.iid μ t)
            rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            exact randomResidual_mem_prob_eq_pow μ S (Finset.mem_sdiff.mp hx).2 t

private lemma tendsto_sum_pow_zero {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (h0 : ∀ x ∈ s, 0 ≤ p x) (h1 : ∀ x ∈ s, p x < 1) :
    Filter.Tendsto (fun t : ℕ ↦ ∑ x ∈ s, (p x) ^ t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hpa : Filter.Tendsto (fun t : ℕ ↦ (p a) ^ t) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one
          (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s))
      have hps := ih (fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ h1 x (Finset.mem_insert_of_mem hx))
      have hadd := hpa.add hps
      rw [add_zero] at hadd
      exact hadd.congr fun t ↦ (Finset.sum_insert ha).symm

/-- **Asymptotic collapse of expected residual size** (`main.tex:714-715`, `main.tex:735-736`):
whenever every non-true cell has decoy inclusion probability `< 1`, `E[|R_t(q)|] → |S|` as
`t → ∞`. -/
theorem tendsto_expectedRandomResidualCard (μ : PMF (Finset α)) (S : Finset α)
    (hlt : ∀ x ∉ S, decoyInclusionProb μ x < 1) :
    Filter.Tendsto (fun t ↦ expectedRandomResidualCard μ S t)
      Filter.atTop (nhds (S.card : ℝ)) := by
  have hsum :
      Filter.Tendsto (fun t : ℕ ↦ ∑ x ∈ Finset.univ \ S, (decoyInclusionProb μ x) ^ t)
        Filter.atTop (nhds 0) :=
    tendsto_sum_pow_zero (Finset.univ \ S) (decoyInclusionProb μ)
      (fun x _ ↦ (decoyInclusionProb_mem_Icc μ x).1)
      (fun x hx ↦ hlt x (Finset.mem_sdiff.mp hx).2)
  have hadd := tendsto_const_nhds (x := (S.card : ℝ)).add hsum
  rw [add_zero] at hadd
  exact hadd.congr fun t ↦ (expectedRandomResidualCard_eq μ S t).symm

/-- **Union bound on exact recovery failure** (`main.tex:714-715`, `main.tex:769-771`):
the probability that any decoy survives `t` i.i.d. repeats is at most `∑_{x ∉ S} p_x ^ t`. -/
theorem randomResidual_ne_prob_le (μ : PMF (Finset α)) (S : Finset α) (t : ℕ) :
    ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
        {D : Fin t → Finset α | randomResidual S D ≠ S}).toReal ≤
      ∑ x ∈ Finset.univ \ S, (decoyInclusionProb μ x) ^ t := by
  have hle :
      ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
          {D : Fin t → Finset α | randomResidual S D ≠ S}).toReal ≤
        ∑ D : Fin t → Finset α,
          ((Cslib.Probability.PMF.iid μ t) D).toReal *
            (((randomResidual S D \ S).card : ℝ)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hne : randomResidual S D ≠ S
    · have hne' : D ∈ {D : Fin t → Finset α | randomResidual S D ≠ S} := hne
      simp only [hne', ↓reduceIte]
      have hpos : 0 < (randomResidual S D \ S).card := by
        rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hne
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          (subset_randomResidual S D)
      exact_mod_cast Nat.succ_le_of_lt hpos
    · have hne' : D ∉ {D : Fin t → Finset α | randomResidual S D ≠ S} := hne
      simp only [hne', ↓reduceIte]
      exact Nat.cast_nonneg _
  have hdiff :
      (∑ D : Fin t → Finset α,
          ((Cslib.Probability.PMF.iid μ t) D).toReal * ((randomResidual S D \ S).card : ℝ)) =
        ∑ x ∈ Finset.univ \ S, (decoyInclusionProb μ x) ^ t := by
    have hsplit : ∀ D : Fin t → Finset α,
        ((randomResidual S D \ S).card : ℝ) =
          ((randomResidual S D).card : ℝ) - (S.card : ℝ) := by
      intro D
      have hsub := subset_randomResidual S D
      have hnat : (randomResidual S D \ S).card + S.card = (randomResidual S D).card :=
        Finset.card_sdiff_add_card_eq_card hsub
      have hreal : ((randomResidual S D \ S).card : ℝ) + (S.card : ℝ) =
          ((randomResidual S D).card : ℝ) := by exact_mod_cast hnat
      linarith
    calc
      (∑ D : Fin t → Finset α,
          ((Cslib.Probability.PMF.iid μ t) D).toReal * ((randomResidual S D \ S).card : ℝ))
          = (∑ D : Fin t → Finset α,
              ((Cslib.Probability.PMF.iid μ t) D).toReal * ((randomResidual S D).card : ℝ)) -
              (∑ D : Fin t → Finset α,
                ((Cslib.Probability.PMF.iid μ t) D).toReal * (S.card : ℝ)) := by
            simp_rw [hsplit, mul_sub]
            exact Finset.sum_sub_distrib _ _
      _ = expectedRandomResidualCard μ S t - (S.card : ℝ) := by
            rw [expectedRandomResidualCard, ← Finset.sum_mul,
              sum_pmf_toReal_eq_one, one_mul]
      _ = ∑ x ∈ Finset.univ \ S, (decoyInclusionProb μ x) ^ t := by
            rw [expectedRandomResidualCard_eq]
            ring
  linarith

/-- **Asymptotic exact recovery against random padding** (`main.tex:714-715`, `main.tex:769-771`):
whenever `decoyInclusionProb μ x < 1` for every `x ∉ S`, the probability that the intersection
attack recovers `S` exactly tends to `1` as `t → ∞`. -/
theorem tendsto_randomResidual_exact_recovery (μ : PMF (Finset α)) (S : Finset α)
    (hlt : ∀ x ∉ S, decoyInclusionProb μ x < 1) :
    Filter.Tendsto
      (fun t ↦ ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
        {D : Fin t → Finset α | randomResidual S D = S}).toReal)
      Filter.atTop (nhds 1) := by
  have hsum :
      Filter.Tendsto (fun t : ℕ ↦ ∑ x ∈ Finset.univ \ S, (decoyInclusionProb μ x) ^ t)
        Filter.atTop (nhds 0) :=
    tendsto_sum_pow_zero (Finset.univ \ S) (decoyInclusionProb μ)
      (fun x _ ↦ (decoyInclusionProb_mem_Icc μ x).1)
      (fun x hx ↦ hlt x (Finset.mem_sdiff.mp hx).2)
  have hlower :
      Filter.Tendsto
        (fun t : ℕ ↦ 1 - ∑ x ∈ Finset.univ \ S, (decoyInclusionProb μ x) ^ t)
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro t
    have hcompl :
        ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
          {D : Fin t → Finset α | randomResidual S D = S}).toReal +
        ((Cslib.Probability.PMF.iid μ t).toOuterMeasure
          {D : Fin t → Finset α | randomResidual S D ≠ S}).toReal = 1 := by
      have hset : ({D : Fin t → Finset α | randomResidual S D = S})ᶜ =
          {D : Fin t → Finset α | randomResidual S D ≠ S} := by
        ext D; simp
      rw [← hset]
      exact Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl _ _
    have hle := randomResidual_ne_prob_le μ S t
    linarith
  · intro t
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

end RandomPaddingCollapse

section UniformRandomDecoys

private lemma powersetCard_nonempty {α : Type*} {s : Finset α} {m : ℕ} (hm : m ≤ s.card) :
    (s.powersetCard m).Nonempty := by
  rw [← Finset.card_pos, Finset.card_powersetCard]
  exact Nat.choose_pos hm

private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    {V : Finset α} {x : α} (hx : x ∈ V) {m : ℕ} (hm : 1 ≤ m) :
    ((V.powersetCard m).filter fun D ↦ x ∈ D).card = (V.card - 1).choose (m - 1) := by
  have hbij :
      ((V.powersetCard m).filter fun D ↦ x ∈ D).card =
        ((V.erase x).powersetCard (m - 1)).card := by
    refine Finset.card_bij (fun D _ ↦ D.erase x) ?_ ?_ ?_
    · intro D hD
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hD
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase x hD.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hD.2, hD.1.2]
    · intro D₁ hD₁ D₂ hD₂ heq
      rw [Finset.mem_filter] at hD₁ hD₂
      rw [← Finset.insert_erase hD₁.2, ← Finset.insert_erase hD₂.2, heq]
    · intro E hE
      rw [Finset.mem_powersetCard] at hE
      have hxE : x ∉ E := fun h ↦ (Finset.notMem_erase x V) (hE.1 h)
      refine ⟨insert x E, ?_, Finset.erase_insert hxE⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset hx (hE.1.trans (Finset.erase_subset x V)), ?_⟩,
        Finset.mem_insert_self x E⟩
      rw [Finset.card_insert_of_notMem hxE, hE.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

/-- Inclusion probability of any element `x ∈ V` in a uniformly random `m`-subset of `V` equals
`m / |V|` (`main.tex:700-715`, `main.tex:817-819`). -/
theorem uniformOfFinset_powersetCard_mem_prob {α : Type*}
    (V : Finset α) {m : ℕ} (hm : m ≤ V.card) (hne : (V.powersetCard m).Nonempty)
    {x : α} (hxV : x ∈ V) :
    ((Cslib.Probability.PMF.uniformOfFinset (V.powersetCard m) hne).toOuterMeasure
        {D : Finset α | x ∈ D}).toReal =
      (m : ℝ) / (V.card : ℝ) := by
  classical
  have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨x, hxV⟩
  have hchoose_pos : 0 < V.card.choose m := Nat.choose_pos hm
  have hprob :
      ((Cslib.Probability.PMF.uniformOfFinset (V.powersetCard m) hne).toOuterMeasure
          {D : Finset α | x ∈ D}).toReal =
        (((V.powersetCard m).filter fun D ↦ x ∈ D).card : ℝ) / ((V.powersetCard m).card : ℝ) := by
    simpa using Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal
      (V.powersetCard m) hne {D : Finset α | x ∈ D}
  rw [hprob, Finset.card_powersetCard]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hemp : ((V.powersetCard 0).filter fun D ↦ x ∈ D) = ∅ := by
      ext D
      simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact Finset.notMem_empty x
    rw [hemp]
    simp
  · rw [card_powersetCard_filter_mem hxV hmpos]
    have hVne : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hVpos.ne'
    have hCne : (V.card.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
    rw [div_eq_div_iff hCne hVne]
    have hnat : V.card * (V.card - 1).choose (m - 1) = m * V.card.choose m := by
      cases hV : V.card with
      | zero => omega
      | succ n =>
          cases m with
          | zero => omega
          | succ k =>
              have h := Nat.add_one_mul_choose_eq n k
              simpa [Nat.succ_eq_add_one, Nat.mul_comm] using h
    have hreal : (V.card : ℝ) * ((V.card - 1).choose (m - 1) : ℝ) =
        (m : ℝ) * (V.card.choose m : ℝ) := by exact_mod_cast hnat
    linarith

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Uniform distribution over all `m`-element decoy subsets disjoint from `S`
(`main.tex:700-704`). -/
noncomputable def uniformDecoyPMF (S : Finset α) (m : ℕ)
    (hm : m ≤ (Finset.univ \ S).card) : PMF (Finset α) :=
  Cslib.Probability.PMF.uniformOfFinset
    ((Finset.univ \ S).powersetCard m) (powersetCard_nonempty hm)

/-- Exact decoy inclusion probability for uniform `m`-element decoy subsets of `univ \ S`:
every `x ∉ S` is included with probability `m / |univ \ S|` (`main.tex:700-715`). -/
theorem decoyInclusionProb_uniformDecoyPMF (S : Finset α) {m : ℕ}
    (hm : m ≤ (Finset.univ \ S).card) {x : α} (hx : x ∉ S) :
    decoyInclusionProb (uniformDecoyPMF S m hm) x =
      (m : ℝ) / ((Finset.univ \ S).card : ℝ) :=
  uniformOfFinset_powersetCard_mem_prob (Finset.univ \ S) hm (powersetCard_nonempty hm)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)

/-- Closed-form expected residual size under uniform `m`-element random decoy draws:
`E[|R_t|] = |S| + |U \ S| * (m / |U \ S|) ^ t` (`main.tex:714-715`, `main.tex:735-736`). -/
theorem expectedRandomResidualCard_uniform (S : Finset α) {m : ℕ}
    (hm : m ≤ (Finset.univ \ S).card) (t : ℕ) :
    expectedRandomResidualCard (uniformDecoyPMF S m hm) S t =
      (S.card : ℝ) +
        ((Finset.univ \ S).card : ℝ) * ((m : ℝ) / ((Finset.univ \ S).card : ℝ)) ^ t := by
  rw [expectedRandomResidualCard_eq]
  congr 1
  have hconst : ∀ x ∈ Finset.univ \ S,
      (decoyInclusionProb (uniformDecoyPMF S m hm) x) ^ t =
        ((m : ℝ) / ((Finset.univ \ S).card : ℝ)) ^ t := by
    intro x hx
    rw [decoyInclusionProb_uniformDecoyPMF S hm (Finset.mem_sdiff.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Whenever `m < |U \ S|`, uniform `m`-element random padding decays to `|S|` in expectation and
recovers `S` with probability tending to `1` as `t → ∞`. -/
theorem tendsto_uniformRandomPadding_collapse (S : Finset α) {m : ℕ}
    (hm : m < (Finset.univ \ S).card) :
    Filter.Tendsto (fun t ↦ expectedRandomResidualCard (uniformDecoyPMF S m hm.le) S t)
        Filter.atTop (nhds (S.card : ℝ)) ∧
      Filter.Tendsto
        (fun t ↦ ((Cslib.Probability.PMF.iid (uniformDecoyPMF S m hm.le) t).toOuterMeasure
          {D : Fin t → Finset α | randomResidual S D = S}).toReal)
        Filter.atTop (nhds 1) := by
  have hlt : ∀ x ∉ S, decoyInclusionProb (uniformDecoyPMF S m hm.le) x < 1 := by
    intro x hx
    rw [decoyInclusionProb_uniformDecoyPMF S hm.le hx]
    have hVpos : (0 : ℝ) < ((Finset.univ \ S).card : ℝ) := by
      have : 0 < (Finset.univ \ S).card := by omega
      exact_mod_cast this
    rw [div_lt_one hVpos]
    exact_mod_cast hm
  exact ⟨tendsto_expectedRandomResidualCard _ S hlt,
    tendsto_randomResidual_exact_recovery _ S hlt⟩

end UniformRandomDecoys

section EqualBudgetDefense

/-- **Equal-budget group-size ratio** (§5.2, `main.tex:899-904`):
under a shared padding budget `B = Nc * Gc = Nl * Gl`, the ratio of coarse to leaf anonymity
group sizes equals `Nl / Nc`. -/
theorem equalBudget_group_ratio {B Nc Nl Gc Gl : ℝ}
    (hNc : Nc ≠ 0) (hGl : Gl ≠ 0)
    (hc : B = Nc * Gc) (hl : B = Nl * Gl) :
    Gc / Gl = Nl / Nc := by
  rw [div_eq_div_iff hGl hNc]
  linarith [hc.symm.trans hl]

/-- **Coarse reveal is cheaper to hide** (§5.2, `main.tex:901-905`):
whenever `0 < Nc < Nl` and `0 < Gl`, a shared budget `B = Nc * Gc = Nl * Gl` gives strictly larger
anonymity group size on the coarse reveal (`Gl < Gc`). -/
theorem equalBudget_coarse_gt_leaf {B Nc Nl Gc Gl : ℝ}
    (hNc : 0 < Nc) (hlt : Nc < Nl) (hGl : 0 < Gl)
    (hc : B = Nc * Gc) (hl : B = Nl * Gl) :
    Gl < Gc := by
  nlinarith [hc.symm.trans hl]

/-- At the paper's DataComp/Deep1B operating point `Nc = 16`, `Nl = 64`, shared budget
`B = 16 * Gc = 64 * Gl` yields `Gc = 4 * Gl` (`main.tex:900-904`). -/
theorem equalBudget_datacomp_operating_point {B Gc Gl : ℝ}
    (hc : B = 16 * Gc) (hl : B = 64 * Gl) :
    Gc = 4 * Gl := by
  linarith

/-- Verification of the paper's four equal-budget padding table operating points
`B ∈ {64, 128, 256, 512}` (`main.tex:918-921`, `main.tex:940`). -/
theorem equalBudget_table_points :
    (16 * 4 = 64 ∧ 64 * 1 = 64) ∧
    (16 * 8 = 128 ∧ 64 * 2 = 128) ∧
    (16 * 16 = 256 ∧ 64 * 4 = 256) ∧
    (16 * 32 = 512 ∧ 64 * 8 = 512) := by
  norm_num

/-- Non-degenerate joint witness contrasting random vs. seeded padding on a 4-cell universe with
true set `S = {0}` and observed size `2` (`G = 2`, `m = 1`): seeded padding remains flat at
size `2` for every `t ≥ 1`, while uniform random padding has expected residual size
`1 + 3 * (1 / 3) ^ t → 1`. -/
theorem intersectionAttack_nonvacuity :
    ∃ (g : Fin 4 → Finset (Fin 4)) (S : Finset (Fin 4)) (hm : 1 ≤ (Finset.univ \ S).card),
      IsPartitionGroupMap g 2 ∧
      S.card = 1 ∧
      (∀ t : ℕ, 0 < t → (intersectionAttack (fun _ : Fin t ↦ seededPad g S)).card = 2) ∧
      Filter.Tendsto
        (fun t ↦ expectedRandomResidualCard (uniformDecoyPMF S 1 hm) S t)
        Filter.atTop (nhds 1) := by
  let g : Fin 4 → Finset (Fin 4) := fun i ↦ if i.val < 2 then {0, 1} else {2, 3}
  let S : Finset (Fin 4) := {0}
  have hpart : IsPartitionGroupMap g 2 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r; fin_cases r <;> simp [g]
    · intro r; fin_cases r <;> decide
    · intro r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> decide
  have hseed : seededPad g S = {0, 1} := by
    ext x
    fin_cases x <;> simp [seededPad, g, S]
  have hlt : 1 < (Finset.univ \ S).card := by decide
  refine ⟨g, S, hlt.le, hpart, by decide, ?_, ?_⟩
  · intro t ht
    rw [card_intersectionAttack_seededPad_eq g S ht, hseed]
    decide
  · have hcoll := (tendsto_uniformRandomPadding_collapse S hlt).1
    have hcard : (S.card : ℝ) = 1 := by simp [S]
    rwa [hcard] at hcoll

end EqualBudgetDefense

end Papers.arxiv_2608_21131
