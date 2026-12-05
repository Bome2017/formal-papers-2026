module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.HierarchicalClustering
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# K-Medoids Objective and Partitioning Around Medoids (PAM) Recovery

This module formalizes the $K$-medoids objective $\Phi_{N,n}$, one-swap local optimality,
greedy one-swap PAM descent `pamMedoids`, nearest-medoid partition `pamPartition`, and the
deterministic one-medoid-per-cluster and exact cluster-recovery theorems
(`lem:kmedoid-one-per-cluster` and `thm:kmedoids`).

## Main declarations

- `pointMedoidDist`, `kmedoidsObj`, `IsOneSwapLocalOpt`, `improvingSwaps`, `pamMedoids`:
  $K$-medoids objective, one-swap local optimality predicate, and terminating PAM swap descent.
- `nearestMedoid`, `pamPartition`, `isClusterPartition_pamPartition`: nearest-medoid assignment
  and induced partition of `\mathrm{Fin}\,N`.
- `one_medoid_per_cluster_of_isOneSwapLocalOpt`: on `\mathcal{E}_{N,n}(r - b_n) \cap
  \mathcal{W}_N(\delta_0)`, every size-`K` one-swap local optimum places exactly one medoid in each
  latent cluster `G_k`.
- `pamPartition_eq_truePartition_of_bounds`: exact recovery `pamPartition d M = truePartition Z`.

## Source correspondence

- `main.tex` (Section 3.3 and Section 6.2):
  - `def:kmedoids`: `kmedoidsObj`, `IsOneSwapLocalOpt`, `pamMedoids`, `pamPartition`.
  - `lem:kmedoid-one-per-cluster`: `one_medoid_per_cluster_of_isOneSwapLocalOpt`.
  - `thm:kmedoids` (deterministic step): `pamPartition_eq_truePartition_of_bounds`.

-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_21985

/-! ### 1. K-Medoids Objective and Partitioning Around Medoids (PAM) -/

section KMedoids

/-- Pointwise minimum dissimilarity `\min_{m \in \mathcal{M}} d(i, m)` from observation `i`
to medoid set `\mathcal{M}` (returning `0` when `\mathcal{M} = \emptyset`). -/
noncomputable def pointMedoidDist {N : ℕ} (d : Fin N → Fin N → ℝ)
    (M : Finset (Fin N)) (i : Fin N) : ℝ :=
  if hM : M.Nonempty then M.inf' hM (fun m ↦ d i m) else 0

/-- Unfolding formula for `pointMedoidDist`. -/
lemma pointMedoidDist_def {N : ℕ} (d : Fin N → Fin N → ℝ) (M : Finset (Fin N)) (i : Fin N) :
    pointMedoidDist d M i = if hM : M.Nonempty then M.inf' hM (fun m ↦ d i m) else 0 :=
  rfl

/-- Evaluation of `pointMedoidDist` on a nonempty medoid set. -/
@[simp, grind =]
lemma pointMedoidDist_of_nonempty {N : ℕ} (d : Fin N → Fin N → ℝ) {M : Finset (Fin N)}
    (hM : M.Nonempty) (i : Fin N) :
    pointMedoidDist d M i = M.inf' hM (fun m ↦ d i m) := by
  simp [pointMedoidDist_def, hM]

/-- Upper bound on `pointMedoidDist` from any medoid `m \in \mathcal{M}`. -/
lemma pointMedoidDist_le {N : ℕ} (d : Fin N → Fin N → ℝ) {M : Finset (Fin N)}
    {m : Fin N} (hm : m ∈ M) (i : Fin N) :
    pointMedoidDist d M i ≤ d i m := by
  rw [pointMedoidDist_of_nonempty d ⟨m, hm⟩ i]
  exact Finset.inf'_le (fun m' ↦ d i m') hm

/-- Lower bound on `pointMedoidDist` when every medoid in nonempty `\mathcal{M}` has
dissimilarity at least `c` from `i`. -/
lemma le_pointMedoidDist {N : ℕ} (d : Fin N → Fin N → ℝ) {M : Finset (Fin N)}
    (hM : M.Nonempty) {i : Fin N} {c : ℝ} (hc : ∀ m ∈ M, c ≤ d i m) :
    c ≤ pointMedoidDist d M i := by
  rw [pointMedoidDist_of_nonempty d hM i]
  exact Finset.le_inf' hM (fun m' ↦ d i m') hc

/-- When `m \in \mathcal{M}`, `d(m, m) = 0`, and `d(m, m') \ge 0` for all `m' \in \mathcal{M}`,
`pointMedoidDist d M m = 0`. -/
lemma pointMedoidDist_eq_zero_of_mem {N : ℕ} (d : Fin N → Fin N → ℝ) {M : Finset (Fin N)}
    {m : Fin N} (hm : m ∈ M) (hdiag : d m m = 0) (hnn : ∀ m' ∈ M, 0 ≤ d m m') :
    pointMedoidDist d M m = 0 :=
  le_antisymm ((pointMedoidDist_le d hm m).trans_eq hdiag)
    (le_pointMedoidDist d ⟨m, hm⟩ hnn)

/-- `K`-medoids objective `\Phi_{N,n}(\mathcal{M}) = \frac{1}{N} \sum_{i=1}^N
\min_{m \in \mathcal{M}} d(i, m)` (guarded to `0` when `\mathcal{M} = \emptyset` or `N = 0`).
-/
noncomputable def kmedoidsObj {N : ℕ} (d : Fin N → Fin N → ℝ) (M : Finset (Fin N)) : ℝ :=
  if hM : M.Nonempty then
    (∑ i : Fin N, M.inf' hM (fun m ↦ d i m)) / (N : ℝ)
  else 0

/-- Unfolding formula for `kmedoidsObj`. -/
lemma kmedoidsObj_def {N : ℕ} (d : Fin N → Fin N → ℝ) (M : Finset (Fin N)) :
    kmedoidsObj d M =
      if hM : M.Nonempty then (∑ i : Fin N, M.inf' hM (fun m ↦ d i m)) / (N : ℝ) else 0 :=
  rfl

/-- Representation of `kmedoidsObj` as the average of `pointMedoidDist`. -/
lemma kmedoidsObj_eq_sum_div {N : ℕ} (d : Fin N → Fin N → ℝ) (M : Finset (Fin N)) :
    kmedoidsObj d M = (∑ i : Fin N, pointMedoidDist d M i) / (N : ℝ) := by
  by_cases hM : M.Nonempty
  · simp [kmedoidsObj_def, hM]
  · simp [kmedoidsObj_def, pointMedoidDist_def, hM]

/-- One-swap local optimality predicate for `K`-medoids: `|\mathcal{M}| = K` and no single
replacement of `m \in \mathcal{M}` by `j \notin \mathcal{M}` strictly decreases `kmedoidsObj`.
-/
def IsOneSwapLocalOpt {N : ℕ} (d : Fin N → Fin N → ℝ) (K : ℕ) (M : Finset (Fin N)) : Prop :=
  M.card = K ∧ ∀ m ∈ M, ∀ j ∉ M, kmedoidsObj d M ≤ kmedoidsObj d (insert j (M.erase m))

/-- Set of one-swap neighbors of `\mathcal{M}` that strictly improve `kmedoidsObj`. -/
noncomputable def improvingSwaps {N : ℕ} (d : Fin N → Fin N → ℝ)
    (M : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  ((M ×ˢ (Finset.univ \ M)).image (fun p ↦ insert p.2 (M.erase p.1))).filter
    (fun M' ↦ kmedoidsObj d M' < kmedoidsObj d M)

private lemma mem_improvingSwaps {N : ℕ} (d : Fin N → Fin N → ℝ) (M M' : Finset (Fin N)) :
    M' ∈ improvingSwaps d M ↔
      (∃ m ∈ M, ∃ j ∉ M, M' = insert j (M.erase m)) ∧ kmedoidsObj d M' < kmedoidsObj d M := by
  rw [improvingSwaps, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨m, j⟩, hp, rfl⟩, hlt⟩
    rw [Finset.mem_product, Finset.mem_sdiff] at hp
    exact ⟨⟨m, hp.1, j, hp.2.2, rfl⟩, hlt⟩
  · rintro ⟨⟨m, hm, j, hj, rfl⟩, hlt⟩
    exact ⟨⟨(m, j), Finset.mem_product.mpr ⟨hm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩,
      rfl⟩, hlt⟩

private lemma card_swap_eq {N : ℕ} {M : Finset (Fin N)} {m j : Fin N}
    (hm : m ∈ M) (hj : j ∉ M) :
    (insert j (M.erase m)).card = M.card := by
  have hj_er : j ∉ M.erase m := fun h ↦ hj (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hj_er, Finset.card_erase_of_mem hm]
  have hpos : 0 < M.card := Finset.card_pos.mpr ⟨m, hm⟩
  omega

/-- Well-founded termination rank counting size-`K` medoid subsets with strictly smaller objective.
-/
noncomputable def pamRank {N : ℕ} (d : Fin N → Fin N → ℝ) (K : ℕ)
    (M : Finset (Fin N)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin N))).filter
    (fun M' ↦ M'.card = K ∧ kmedoidsObj d M' < kmedoidsObj d M)).card

lemma pamRank_lt_of_mem_improvingSwaps {N : ℕ} (d : Fin N → Fin N → ℝ) {K : ℕ}
    {M M' : Finset (Fin N)} (hM' : M' ∈ improvingSwaps d M) (hcard : M'.card = K) :
    pamRank d K M' < pamRank d K M := by
  have hlt : kmedoidsObj d M' < kmedoidsObj d M := ((mem_improvingSwaps d M M').mp hM').2
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨M', ?_, ?_⟩)
  · intro X hX; rw [Finset.mem_filter] at hX ⊢
    exact ⟨Finset.mem_univ X, hX.2.1, hX.2.2.trans hlt⟩
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ M', hcard, hlt⟩
  · rw [Finset.mem_filter]; exact fun h ↦ lt_irrefl _ h.2.2

lemma swap_card_of_mem {N K : ℕ} {d : Fin N → Fin N → ℝ} {M M' : Finset (Fin N)}
    (hM : M.card = K) (hM' : M' ∈ improvingSwaps d M) : M'.card = K := by
  obtain ⟨⟨m, hm, j, hj, rfl⟩, _⟩ := (mem_improvingSwaps d M M').mp hM'
  exact (card_swap_eq hm hj).trans hM

/-- Recursive helper implementing greedy one-swap descent for `pamMedoids`. -/
noncomputable def pamMedoidsAux {N : ℕ} (d : Fin N → Fin N → ℝ) (K : ℕ)
    (M : Finset (Fin N)) (hM : M.card = K) : Finset (Fin N) :=
  if h : (improvingSwaps d M).Nonempty then
    pamMedoidsAux d K (Classical.choose h) (swap_card_of_mem hM (Classical.choose_spec h))
  else M
termination_by pamRank d K M
decreasing_by
  exact pamRank_lt_of_mem_improvingSwaps d (Classical.choose_spec h)
    (swap_card_of_mem hM (Classical.choose_spec h))

/-- Canonical deterministic PAM (Partitioning Around Medoids) output starting from initial medoid
set `\mathcal{M}_0`, iterating improving one-medoid swaps until local optimality. -/
noncomputable def pamMedoids {N : ℕ} (d : Fin N → Fin N → ℝ) (K : ℕ)
    (M₀ : Finset (Fin N)) : Finset (Fin N) :=
  if h : M₀.card = K then pamMedoidsAux d K M₀ h else M₀

private lemma isOneSwapLocalOpt_pamMedoidsAux {N : ℕ} (d : Fin N → Fin N → ℝ) (K : ℕ)
    (M : Finset (Fin N)) (hM : M.card = K) :
    IsOneSwapLocalOpt d K (pamMedoidsAux d K M hM) := by
  rw [pamMedoidsAux]; split_ifs with hne
  · set M' := Classical.choose hne
    have hM' := Classical.choose_spec hne
    have hM'_card := swap_card_of_mem hM hM'
    have _ := pamRank_lt_of_mem_improvingSwaps d hM' hM'_card
    exact isOneSwapLocalOpt_pamMedoidsAux d K M' hM'_card
  · refine ⟨hM, fun m hm j hj ↦ ?_⟩; by_contra! hlt
    exact hne ⟨insert j (M.erase m), (mem_improvingSwaps d M _).mpr ⟨⟨m, hm, j, hj, rfl⟩, hlt⟩⟩
termination_by pamRank d K M

private lemma kmedoidsObj_pamMedoidsAux_le {N : ℕ} (d : Fin N → Fin N → ℝ) (K : ℕ)
    (M : Finset (Fin N)) (hM : M.card = K) :
    kmedoidsObj d (pamMedoidsAux d K M hM) ≤ kmedoidsObj d M := by
  rw [pamMedoidsAux]; split_ifs with hne
  · set M' := Classical.choose hne
    have hM' := Classical.choose_spec hne
    have hM'_card := swap_card_of_mem hM hM'
    have _ := pamRank_lt_of_mem_improvingSwaps d hM' hM'_card
    exact (kmedoidsObj_pamMedoidsAux_le d K M' hM'_card).trans
      ((mem_improvingSwaps d M M').mp hM').2.le
  · exact le_rfl
termination_by pamRank d K M

/-- When `|\mathcal{M}_0| = K`, `pamMedoids d K M₀` is a one-swap local optimum. -/
theorem isOneSwapLocalOpt_pamMedoids {N : ℕ} (d : Fin N → Fin N → ℝ) (K : ℕ)
    (M₀ : Finset (Fin N)) (hM₀ : M₀.card = K) :
    IsOneSwapLocalOpt d K (pamMedoids d K M₀) := by
  simp only [pamMedoids, hM₀, ↓reduceDIte]; exact isOneSwapLocalOpt_pamMedoidsAux d K M₀ hM₀

/-- When `|\mathcal{M}_0| = K`, `pamMedoids d K M₀` does not increase `kmedoidsObj`. -/
theorem kmedoidsObj_pamMedoids_le {N : ℕ} (d : Fin N → Fin N → ℝ) (K : ℕ)
    (M₀ : Finset (Fin N)) (hM₀ : M₀.card = K) :
    kmedoidsObj d (pamMedoids d K M₀) ≤ kmedoidsObj d M₀ := by
  simp only [pamMedoids, hM₀, ↓reduceDIte]; exact kmedoidsObj_pamMedoidsAux_le d K M₀ hM₀

/-- Canonical nearest medoid assigned to observation `i` from nonempty medoid set `\mathcal{M}`
(breaking ties by smallest index in `\mathrm{Fin}\,N`). -/
noncomputable def nearestMedoid {N : ℕ} (d : Fin N → Fin N → ℝ)
    (M : Finset (Fin N)) (hM : M.Nonempty) (i : Fin N) : Fin N :=
  (M.filter (fun m ↦ d i m = M.inf' hM (fun m' ↦ d i m'))).min'
    (let ⟨m, hm, heq⟩ := Finset.exists_mem_eq_inf' (s := M) hM (fun m' : Fin N ↦ d i m')
     ⟨m, Finset.mem_filter.mpr ⟨hm, heq.symm⟩⟩)

/-- `nearestMedoid d M hM i` belongs to `\mathcal{M}`. -/
lemma nearestMedoid_mem {N : ℕ} (d : Fin N → Fin N → ℝ) {M : Finset (Fin N)}
    (hM : M.Nonempty) (i : Fin N) : nearestMedoid d M hM i ∈ M :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- `nearestMedoid d M hM i` achieves `pointMedoidDist d M i`. -/
lemma dist_nearestMedoid {N : ℕ} (d : Fin N → Fin N → ℝ) {M : Finset (Fin N)}
    (hM : M.Nonempty) (i : Fin N) :
    d i (nearestMedoid d M hM i) = pointMedoidDist d M i := by
  rw [pointMedoidDist_of_nonempty d hM i]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (M.filter (fun m ↦ d i m = M.inf' hM (fun m' ↦ d i m'))) _)).2

/-- When `m \in \mathcal{M}` is strictly closer to `i` than every other medoid in `\mathcal{M}`,
`nearestMedoid d M hM i = m`. -/
lemma nearestMedoid_eq_of_strict_min {N : ℕ} (d : Fin N → Fin N → ℝ) {M : Finset (Fin N)}
    (hM : M.Nonempty) {i m : Fin N} (hm : m ∈ M)
    (hstrict : ∀ m' ∈ M, m' ≠ m → d i m < d i m') :
    nearestMedoid d M hM i = m := by
  have hmem := nearestMedoid_mem d hM i; by_contra hne
  have hlt := hstrict _ hmem hne; have hle := pointMedoidDist_le d hm i
  rw [dist_nearestMedoid d hM i] at hlt; linarith

/-- Nearest-medoid partition induced by medoid set `\mathcal{M}` (returning `\emptyset` when
`\mathcal{M} = \emptyset`). -/
noncomputable def pamPartition {N : ℕ} (d : Fin N → Fin N → ℝ)
    (M : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  if hM : M.Nonempty then
    (M.image (fun m ↦ Finset.univ.filter (fun i : Fin N ↦ nearestMedoid d M hM i = m))).filter
      Finset.Nonempty
  else ∅

/-- Unfolding formula for `pamPartition` when `\mathcal{M}` is nonempty. -/
lemma pamPartition_of_nonempty {N : ℕ} (d : Fin N → Fin N → ℝ) {M : Finset (Fin N)}
    (hM : M.Nonempty) :
    pamPartition d M =
      (M.image (fun m ↦ Finset.univ.filter (fun i : Fin N ↦ nearestMedoid d M hM i = m))).filter
        Finset.Nonempty := by
  simp [pamPartition, hM]

/-- For any nonempty `\mathcal{M}`, `pamPartition d M` is a valid
`ProbabilityTheory.IsClusterPartition` of `\mathrm{Fin}\,N`. -/
theorem isClusterPartition_pamPartition {N : ℕ} (d : Fin N → Fin N → ℝ)
    {M : Finset (Fin N)} (hM : M.Nonempty) :
    ProbabilityTheory.IsClusterPartition Finset.univ (pamPartition d M) id := by
  rw [pamPartition_of_nonempty d hM, ProbabilityTheory.isClusterPartition_iff]
  refine ⟨Finset.ext fun i ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, id_eq, Finset.mem_univ,
      iff_true]
    exact ⟨Finset.univ.filter (fun j ↦ nearestMedoid d M hM j = nearestMedoid d M hM i),
      ⟨⟨nearestMedoid d M hM i, nearestMedoid_mem d hM i, rfl⟩,
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hC₁ hC₂
    obtain ⟨⟨m₁, _, rfl⟩, _⟩ := hC₁; obtain ⟨⟨m₂, _, rfl⟩, _⟩ := hC₂
    dsimp only [Function.onFun, id_eq]; rw [Finset.disjoint_left]
    intro i hi₁ hi₂; rw [Finset.mem_filter] at hi₁ hi₂
    have hm12 : m₁ = m₂ := hi₁.2.symm.trans hi₂.2; subst hm12; exact hne rfl

private lemma pam_pair_bounds {N K : ℕ} (Z : Fin N → Fin K)
    (d : Fin N → Fin N → ℝ) (Γ_n : Fin K → Fin K → ℝ) {r Δ_in Δ_out b_n : ℝ}
    (hE : ∀ i j : Fin N, i ≠ j → |d i j - Γ_n (Z i) (Z j)| ≤ r - b_n)
    (hΓ_in : ∀ k : Fin K, Γ_n k k ≤ Δ_in + b_n)
    (hΓ_out : ∀ k k' : Fin K, k ≠ k' → Δ_out - b_n ≤ Γ_n k k') :
    (∀ i j : Fin N, i ≠ j → Z i = Z j → d i j ≤ Δ_in + r) ∧
      (∀ i j : Fin N, Z i ≠ Z j → Δ_out - r ≤ d i j) :=
  ⟨fun i j hij hZ ↦ by
    have h1 := (abs_sub_le_iff.mp (hE i j hij)).1
    have h2 := hΓ_in (Z j); rw [hZ] at h1; linarith,
   fun i j hZ ↦ by
    have h1 := (abs_sub_le_iff.mp (hE i j (fun h ↦ hZ (congrArg Z h)))).2
    have h2 := hΓ_out (Z i) (Z j) hZ; linarith⟩

/-- **Deterministic one-medoid-per-cluster lemma**: under separation and empirical frequency
control on `\mathcal{E}_{N,n}(r - b_n) \cap \mathcal{W}_N(\delta_0)`, every one-swap local
optimum `\mathcal{M}` of size `K` places exactly one medoid in each latent cluster `G_k`. -/
theorem one_medoid_per_cluster_of_isOneSwapLocalOpt {N K : ℕ} (Z : Fin N → Fin K)
    (d : Fin N → Fin N → ℝ) (Γ_n : Fin K → Fin K → ℝ) (w : Fin K → ℝ)
    {wMin η r δ₀ Δ_in Δ_out b_n : ℝ} {N₀ : ℕ}
    (hK : 2 ≤ K) (hwMin_pos : 0 < wMin) (hwMin_le : wMin ≤ 1 / 2)
    (hη_pos : 0 < η) (hη_eq : η = Δ_out - Δ_in) (hΔ_in : 0 ≤ Δ_in)
    (hr_pos : 0 < r) (hr_lt : r < wMin * η / 16) (hδ₀ : δ₀ = wMin / 2)
    (hN₀ : N₀ = Nat.ceil (16 * (Δ_in + r) / (wMin * η))) (hN : max N₀ K ≤ N)
    (hb_nonneg : 0 ≤ b_n) (hb_lt : b_n < r)
    (hnonneg : ∀ i j : Fin N, 0 ≤ d i j) (hdiag : ∀ i : Fin N, d i i = 0)
    (hE : ∀ i j : Fin N, i ≠ j → |d i j - Γ_n (Z i) (Z j)| ≤ r - b_n)
    (hΓ_in : ∀ k : Fin K, Γ_n k k ≤ Δ_in + b_n)
    (hΓ_out : ∀ k k' : Fin K, k ≠ k' → Δ_out - b_n ≤ Γ_n k k')
    (hw : ∀ ℓ : Fin K, wMin ≤ w ℓ)
    (hW : ∀ ℓ : Fin K, |(clusterClass Z ℓ).card / (N : ℝ) - w ℓ| ≤ δ₀)
    {M : Finset (Fin N)} (hM : IsOneSwapLocalOpt d K M) :
    ∀ k : Fin K, (M ∩ clusterClass Z k).card = 1 := by
  have hN_pos : (0 : ℝ) < N := by
    have : 2 ≤ N := le_trans hK (le_trans (le_max_right N₀ K) hN); positivity
  obtain ⟨hin, hout⟩ := pam_pair_bounds Z d Γ_n hE hΓ_in hΓ_out
  have hvu_ge : η / 2 ≤ (Δ_out - r) - (Δ_in + r) := by
    have hr_small : r < η / 32 := by nlinarith
    linarith
  have hw_hat : ∀ ℓ : Fin K, wMin / 2 ≤ (clusterClass Z ℓ).card / (N : ℝ) := fun ℓ ↦ by
    linarith [(abs_sub_le_iff.mp (hW ℓ)).2, hw ℓ]
  have hge_one : ∀ k : Fin K, 1 ≤ (M ∩ clusterClass Z k).card := by
    intro k; by_contra! hlt_one
    have hcard0 : (M ∩ clusterClass Z k).card = 0 := by omega
    have hdisj_Mk := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcard0)
    have hk_ne : (clusterClass Z k).Nonempty := by
      rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
      have h1 : 0 < wMin / 2 * N := by positivity
      linarith [(le_div_iff₀ hN_pos).mp (hw_hat k)]
    obtain ⟨j, hj⟩ := hk_ne; have hj_notM := Finset.disjoint_right.mp hdisj_Mk hj
    have hmaps : ∀ m ∈ M, Z m ∈ (Finset.univ : Finset (Fin K)).erase k := fun m hm ↦
      Finset.mem_erase.mpr ⟨fun hmk ↦ Finset.disjoint_left.mp hdisj_Mk hm
        ((mem_clusterClass Z k m).mpr hmk), Finset.mem_univ _⟩
    have hcard_lt : ((Finset.univ : Finset (Fin K)).erase k).card < M.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, hM.1]
      omega
    obtain ⟨m₁, hm₁, m₂, hm₂, hm12, hZm⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    set k' := Z m₁; have hm₂_k' : Z m₂ = k' := hZm.symm; set M' := insert j (M.erase m₂)
    have hM_ne : M.Nonempty := ⟨m₁, hm₁⟩
    have hMer_ne : (M.erase m₂).Nonempty := ⟨m₁, Finset.mem_erase.mpr ⟨hm12, hm₁⟩⟩
    have hM'_ne : M'.Nonempty := ⟨j, Finset.mem_insert_self _ _⟩
    have hdiff_bound : ∀ i : Fin N, pointMedoidDist d M i - pointMedoidDist d M' i ≥
        -2 * (r - b_n) + (if i ∈ clusterClass Z k then (Δ_out - r) - (Δ_in + r) else 0) +
          (if i = m₂ then -(Δ_in + r) else 0) := by
      intro i
      have hΨ_ge_M' : pointMedoidDist d M' i ≤ pointMedoidDist d (M.erase m₂) i := by
        rw [pointMedoidDist_of_nonempty d hM'_ne i, pointMedoidDist_of_nonempty d hMer_ne i]
        exact Finset.inf'_mono (fun m ↦ d i m) (Finset.subset_insert j (M.erase m₂)) hMer_ne
      have hM_eq_min : pointMedoidDist d M i =
          min (pointMedoidDist d (M.erase m₂) i) (d i m₂) := by
        rw [pointMedoidDist_of_nonempty d hM_ne i, pointMedoidDist_of_nonempty d hMer_ne i,
          min_comm, ← Finset.inf'_insert (f := fun m ↦ d i m) (b := m₂) hMer_ne]
        simp only [Finset.insert_erase hm₂]
      by_cases hik : i ∈ clusterClass Z k
      · have him₂ : i ≠ m₂ := fun h ↦ Finset.disjoint_left.mp hdisj_Mk hm₂ (h ▸ hik)
        simp only [hik, ↓reduceIte, him₂]
        have hM_ge_v := le_pointMedoidDist d hM_ne fun m hm ↦ hout i m fun hZ ↦
          Finset.disjoint_left.mp hdisj_Mk hm
            ((mem_clusterClass Z k m).mpr (hZ.symm.trans ((mem_clusterClass Z k i).mp hik)))
        have hM'_le_u : pointMedoidDist d M' i ≤ Δ_in + r := by
          have h1 := pointMedoidDist_le d (Finset.mem_insert_self j (M.erase m₂)) i
          rcases eq_or_ne i j with rfl | hij
          · rw [hdiag i] at h1; linarith
          · exact h1.trans (hin i j hij
              (((mem_clusterClass Z k i).mp hik).trans ((mem_clusterClass Z k j).mp hj).symm))
        linarith
      · simp only [hik, ↓reduceIte]; rcases eq_or_ne i m₂ with rfl | him₂
        · simp only [↓reduceIte]
          have hMm₂ := pointMedoidDist_eq_zero_of_mem d hm₂ (hdiag i) (fun m' _ ↦ hnonneg i m')
          have hM'm₂ := (pointMedoidDist_le d (M := M') (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hm12, hm₁⟩)) i).trans (hin i m₁ hm12.symm hm₂_k')
          linarith
        · simp only [him₂, ↓reduceIte]; rcases eq_or_ne i m₁ with rfl | him₁
          · have hMm₁ := pointMedoidDist_eq_zero_of_mem d hm₁ (hdiag i) (fun m' _ ↦ hnonneg i m')
            have hM'm₁ := pointMedoidDist_eq_zero_of_mem d (M := M') (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hm12, hm₁⟩)) (hdiag i) (fun m' _ ↦ hnonneg i m')
            linarith
          · have hΨ_le := pointMedoidDist_le d (Finset.mem_erase.mpr ⟨hm12, hm₁⟩) i
            have ha1 := abs_sub_le_iff.mp (hE i m₁ him₁)
            have ha2 := abs_sub_le_iff.mp (hE i m₂ him₂); rw [hm₂_k'] at ha2
            rcases le_total (pointMedoidDist d (M.erase m₂) i) (d i m₂) with hle | hle
            · rw [min_eq_left hle] at hM_eq_min; linarith
            · rw [min_eq_right hle] at hM_eq_min; linarith
    have hsum_diff : ∑ i : Fin N, (pointMedoidDist d M i - pointMedoidDist d M' i) ≥
        -2 * (r - b_n) * N + (clusterClass Z k).card * ((Δ_out - r) - (Δ_in + r)) -
          (Δ_in + r) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdiff_bound i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hs; linarith
    have hobj_diff : kmedoidsObj d M - kmedoidsObj d M' ≥ -2 * (r - b_n) +
        ((clusterClass Z k).card / (N : ℝ)) * ((Δ_out - r) - (Δ_in + r)) - (Δ_in + r) / N := by
      rw [kmedoidsObj_eq_sum_div, kmedoidsObj_eq_sum_div, ← sub_div, ← Finset.sum_sub_distrib,
        ge_iff_le, le_div_iff₀ hN_pos]
      have hmul : (-2 * (r - b_n) + ((clusterClass Z k).card / (N : ℝ)) *
          ((Δ_out - r) - (Δ_in + r)) - (Δ_in + r) / N) * N = -2 * (r - b_n) * N +
          (clusterClass Z k).card * ((Δ_out - r) - (Δ_in + r)) - (Δ_in + r) := by field_simp
      linarith
    have hterm2 : wMin * η / 4 ≤
        ((clusterClass Z k).card / (N : ℝ)) * ((Δ_out - r) - (Δ_in + r)) := by
      have h1 : (wMin / 2) * (η / 2) ≤
          ((clusterClass Z k).card / (N : ℝ)) * ((Δ_out - r) - (Δ_in + r)) :=
        mul_le_mul (hw_hat k) hvu_ge (by positivity) (by positivity)
      linarith
    have hterm3 : (Δ_in + r) / (N : ℝ) ≤ wMin * η / 16 := by
      have hceil : 16 * (Δ_in + r) / (wMin * η) ≤ (N₀ : ℝ) := hN₀ ▸ Nat.le_ceil _
      have hN₀N : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr (le_trans (le_max_left N₀ K) hN)
      have hwη_pos : 0 < wMin * η := mul_pos hwMin_pos hη_pos
      rw [div_le_iff₀ hN_pos]; rw [div_le_iff₀ hwη_pos] at hceil; nlinarith
    exact absurd (hM.2 m₂ hm₂ j hj_notM)
      (not_le.mpr (by linarith : kmedoidsObj d M' < kmedoidsObj d M))
  have hsum_le : ∑ k : Fin K, (M ∩ clusterClass Z k).card ≤ K := by
    rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (clusterClass_disjoint Z hne))]
    exact (Finset.card_le_card (Finset.biUnion_subset.mpr fun k _ ↦
      Finset.inter_subset_left)).trans_eq hM.1
  by_contra! hne_one; obtain ⟨k₀, hk₀⟩ := hne_one
  have hk₀_gt : 2 ≤ (M ∩ clusterClass Z k₀).card := by have := hge_one k₀; omega
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin K ↦ (M ∩ clusterClass Z k).card) (Finset.mem_univ k₀)
  have hrest : K - 1 ≤ ∑ k ∈ Finset.univ.erase k₀, (M ∩ clusterClass Z k).card := by
    have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase k₀) ↦ hge_one k
    simpa [Finset.card_erase_of_mem (Finset.mem_univ k₀)] using hs
  omega

/-- **Deterministic PAM recovery**: under the separation and empirical frequency assumptions,
for every one-swap local optimum `\mathcal{M}` of size `K` (and in particular for
`pamMedoids d K M₀`), `pamPartition d M = truePartition Z`. -/
theorem pamPartition_eq_truePartition_of_bounds {N K : ℕ} (Z : Fin N → Fin K)
    (d : Fin N → Fin N → ℝ) (Γ_n : Fin K → Fin K → ℝ) (w : Fin K → ℝ)
    {wMin η r δ₀ Δ_in Δ_out b_n : ℝ} {N₀ : ℕ}
    (hK : 2 ≤ K) (hwMin_pos : 0 < wMin) (hwMin_le : wMin ≤ 1 / 2)
    (hη_pos : 0 < η) (hη_eq : η = Δ_out - Δ_in) (hΔ_in : 0 ≤ Δ_in)
    (hr_pos : 0 < r) (hr_lt : r < wMin * η / 16) (hδ₀ : δ₀ = wMin / 2)
    (hN₀ : N₀ = Nat.ceil (16 * (Δ_in + r) / (wMin * η))) (hN : max N₀ K ≤ N)
    (hb_nonneg : 0 ≤ b_n) (hb_lt : b_n < r)
    (hnonneg : ∀ i j : Fin N, 0 ≤ d i j) (hdiag : ∀ i : Fin N, d i i = 0)
    (hE : ∀ i j : Fin N, i ≠ j → |d i j - Γ_n (Z i) (Z j)| ≤ r - b_n)
    (hΓ_in : ∀ k : Fin K, Γ_n k k ≤ Δ_in + b_n)
    (hΓ_out : ∀ k k' : Fin K, k ≠ k' → Δ_out - b_n ≤ Γ_n k k')
    (hw : ∀ ℓ : Fin K, wMin ≤ w ℓ)
    (hW : ∀ ℓ : Fin K, |(clusterClass Z ℓ).card / (N : ℝ) - w ℓ| ≤ δ₀)
    {M : Finset (Fin N)} (hM : IsOneSwapLocalOpt d K M) :
    pamPartition d M = truePartition Z := by
  have hone := one_medoid_per_cluster_of_isOneSwapLocalOpt Z d Γ_n w hK hwMin_pos hwMin_le hη_pos
    hη_eq hΔ_in hr_pos hr_lt hδ₀ hN₀ hN hb_nonneg hb_lt hnonneg hdiag hE hΓ_in hΓ_out hw hW hM
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by rw [hM.1]; omega)
  have hne_cls : ∀ k : Fin K, (clusterClass Z k).Nonempty := fun k ↦ by
    have hk1 : (M ∩ clusterClass Z k).card = 1 := hone k
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (hk1 ▸ zero_lt_one)
    exact ⟨m, (Finset.mem_inter.mp hm).2⟩
  obtain ⟨hin, hout⟩ := pam_pair_bounds Z d Γ_n hE hΓ_in hΓ_out
  have huv : Δ_in + r < Δ_out - r := by
    have h1 : wMin * η ≤ (1 / 2) * η := mul_le_mul_of_nonneg_right hwMin_le hη_pos.le
    linarith
  have hmed_spec : ∀ k : Fin K, ∃ m ∈ M,
      (∀ i : Fin N, nearestMedoid d M hM_ne i = m ↔ Z i = k) := by
    intro k; obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (hone k)
    have hm_inter : m ∈ M ∩ clusterClass Z k := hm ▸ Finset.mem_singleton_self m
    rw [Finset.mem_inter, mem_clusterClass] at hm_inter
    refine ⟨m, hm_inter.1, fun i ↦ ⟨fun hnear ↦ ?_, fun hZi ↦ ?_⟩⟩
    · by_contra hne_k; obtain ⟨m_i, hm_i⟩ := Finset.card_eq_one.mp (hone (Z i))
      have hm_i_inter : m_i ∈ M ∩ clusterClass Z (Z i) := hm_i ▸ Finset.mem_singleton_self m_i
      rw [Finset.mem_inter, mem_clusterClass] at hm_i_inter
      have hdim_i : d i m_i ≤ Δ_in + r := by
        rcases eq_or_ne i m_i with rfl | him
        · rw [hdiag i]; linarith
        · exact hin i m_i him hm_i_inter.2.symm
      have hle := pointMedoidDist_le d hm_i_inter.1 i
      rw [← dist_nearestMedoid d hM_ne i, hnear] at hle
      linarith [hout i m (fun h ↦ hne_k (h.trans hm_inter.2))]
    · refine nearestMedoid_eq_of_strict_min d hM_ne hm_inter.1 fun m' hm' hmm' ↦ ?_
      have hdim : d i m ≤ Δ_in + r := by
        rcases eq_or_ne i m with rfl | him
        · rw [hdiag i]; linarith
        · exact hin i m him (hZi.trans hm_inter.2.symm)
      have hZm' : Z m' ≠ k := fun hZm' ↦ hmm' (Finset.mem_singleton.mp
        (hm ▸ Finset.mem_inter.mpr ⟨hm', (mem_clusterClass Z k m').mpr hZm'⟩))
      linarith [hout i m' (hZi.symm ▸ hZm'.symm)]
  rw [pamPartition_of_nonempty d hM_ne, truePartition_eq_image_of_nonempty Z hne_cls]
  ext C; rw [Finset.mem_filter, Finset.mem_image, Finset.mem_image]; constructor
  · rintro ⟨⟨m, hm, rfl⟩, ⟨i, hi⟩⟩; rw [Finset.mem_filter] at hi
    obtain ⟨m', _, hm'⟩ := hmed_spec (Z i)
    have hmm' : m = m' := hi.2.symm.trans ((hm' i).mpr rfl)
    refine ⟨Z i, Finset.mem_univ _, Finset.ext fun j ↦ ?_⟩
    rw [mem_clusterClass, Finset.mem_filter]
    exact ⟨fun hj ↦ ⟨Finset.mem_univ j, hmm' ▸ (hm' j).mpr hj⟩, fun hj ↦ (hm' j).mp (hmm' ▸ hj.2)⟩
  · rintro ⟨k, _, rfl⟩; obtain ⟨m, hm, hm_iff⟩ := hmed_spec k
    refine ⟨⟨m, hm, Finset.ext fun j ↦ ?_⟩, hne_cls k⟩
    rw [Finset.mem_filter, mem_clusterClass]
    exact ⟨fun hj ↦ (hm_iff j).mp hj.2, fun hj ↦ ⟨Finset.mem_univ j, (hm_iff j).mpr hj⟩⟩

end KMedoids

end Papers.arxiv_2609_21985
