module

/- Source paper attribution (adapted work):
   Adapted from: Rafał Filipów, Adam Kwela, and Paolo Leonetti,
   "Sets of Ramsey-limit points and IP-limit points", arXiv:2601.12187 (v1),
   https://arxiv.org/abs/2601.12187 (DOI: https://doi.org/10.1090/proc/17799).
   Copyright (c) 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2601_12187.PLike

/-!
# Sharpness of Local Compactness for Property `P⁻`

This module formalizes the sharpness counterexample showing that the local-compactness hypothesis
cannot be dropped from the metric-space characterization of property `P⁻` under standard Lean
axioms:

1. **Fiberwise-finite ideal `fiberFinIdeal`** (`Papers.arxiv_2601_12187.fiberFinIdeal`): the free
   ideal on `ℕ` (corresponding to `Fin × Fin` under `Nat.pair`) whose canonical partition regular
   function `fiberFinIdeal.toPartitionRegularFun` satisfies `P⁻`
   (`Papers.arxiv_2601_12187.isPMinus_toPartitionRegularFun_fiberFinIdeal`).
2. **Non-locally-compact fan grid space `FanGridSpace`**
   (`Papers.arxiv_2601_12187.FanGridSpace`): the countable metric subspace `↥fanGridSet` of
   `ℝ × ℝ` whose origin `fanGridOrigin` is an accumulation point of `Set.univ`
   (`Papers.arxiv_2601_12187.accPt_fanGridOrigin`) at which local compactness fails
   (`Papers.arxiv_2601_12187.not_locallyCompactSpace_fanGridSpace`).
3. **Isolated cluster point outside limit points**: for the canonical grid enumeration
   `Papers.arxiv_2601_12187.fanGridSeq`, the origin `fanGridOrigin` is an isolated point of
   `fiberFinIdeal.clusterPoints fanGridSeq` that does not belong to
   `fiberFinIdeal.limitPoints fanGridSeq`: see
   `exists_not_locallyCompact_isPMinus_isolated_clusterPoint_notMem_limitPoints`.

## Main declarations

- `Papers.arxiv_2601_12187.fiberFinIdeal`, `Papers.arxiv_2601_12187.fiberFinIdeal_def`,
  `Papers.arxiv_2601_12187.mem_fiberFinIdeal_iff`,
  `Papers.arxiv_2601_12187.notMem_fiberFinIdeal_iff`
- `Papers.arxiv_2601_12187.isPMinus_toPartitionRegularFun_fiberFinIdeal`
- `Papers.arxiv_2601_12187.fanGridSet`, `Papers.arxiv_2601_12187.FanGridSpace`,
  `Papers.arxiv_2601_12187.fanGridOrigin`, `Papers.arxiv_2601_12187.fanGridSeq`,
  `Papers.arxiv_2601_12187.accPt_fanGridOrigin`,
  `Papers.arxiv_2601_12187.not_locallyCompactSpace_fanGridSpace`
- `Papers.arxiv_2601_12187.fanGridOrigin_mem_clusterPoints_fiberFinIdeal_fanGridSeq`,
  `Papers.arxiv_2601_12187.clusterPoints_fiberFinIdeal_fanGridSeq`,
  `Papers.arxiv_2601_12187.not_accPt_fanGridOrigin_clusterPoints_fiberFinIdeal_fanGridSeq`,
  `Papers.arxiv_2601_12187.fanGridOrigin_notMem_limitPoints_fiberFinIdeal_fanGridSeq`
- `exists_not_locallyCompact_isPMinus_isolated_clusterPoint_notMem_limitPoints`
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-! ### Fiberwise-finite ideal on `ℕ` -/

/-- The fiberwise-finite ideal on `ℕ` (corresponding to `Fin × Fin` under `Nat.pair`), consisting
of subsets `S ⊆ ℕ` whose `k`-th column `{m : ℕ | Nat.pair k m ∈ S}` is finite for every `k : ℕ`. -/
def fiberFinIdeal : SetIdeal ℕ where
  sets := {S : Set ℕ | ∀ k : ℕ, {m : ℕ | Nat.pair k m ∈ S}.Finite}
  isFreeIdeal' :=
    ⟨fun _ _ hA hB k ↦ ((hA k).union (hB k)).subset fun _ hm ↦ hm,
      fun _ _ hAB hB k ↦ (hB k).subset fun _ hm ↦ hAB hm,
      fun _ hS k ↦ hS.preimage fun _ _ _ _ h ↦ by
        have h' := congrArg (fun n ↦ (Nat.unpair n).2) h
        simp only [Nat.unpair_pair] at h'
        exact h',
      fun h ↦ Set.infinite_univ (h 0)⟩

lemma fiberFinIdeal_def :
    fiberFinIdeal.sets = {S : Set ℕ | ∀ k : ℕ, {m : ℕ | Nat.pair k m ∈ S}.Finite} := by rfl

@[simp, grind =]
lemma mem_fiberFinIdeal_iff {S : Set ℕ} :
    S ∈ fiberFinIdeal ↔ ∀ k : ℕ, {m : ℕ | Nat.pair k m ∈ S}.Finite := Iff.rfl

/-- A subset `S ⊆ ℕ` lies outside `fiberFinIdeal` iff some column `{m | Nat.pair k m ∈ S}` is
infinite. -/
lemma notMem_fiberFinIdeal_iff {S : Set ℕ} :
    S ∉ fiberFinIdeal ↔ ∃ k : ℕ, {m : ℕ | Nat.pair k m ∈ S}.Infinite := by
  rw [mem_fiberFinIdeal_iff]; push Not; rfl

private noncomputable def diagColSeq {C : ℕ → Set ℕ} (hC : ∀ n, (C n).Infinite) : ℕ → ℕ
  | 0 => Classical.choose (hC 0).nonempty
  | n + 1 => Classical.choose ((hC (n + 1)).exists_gt (diagColSeq hC n))

private lemma diagColSeq_mem {C : ℕ → Set ℕ} (hC : ∀ n, (C n).Infinite) :
    ∀ n, diagColSeq hC n ∈ C n
  | 0 => Classical.choose_spec (hC 0).nonempty
  | n + 1 => (Classical.choose_spec ((hC (n + 1)).exists_gt (diagColSeq hC n))).1

private lemma diagColSeq_strictMono {C : ℕ → Set ℕ} (hC : ∀ n, (C n).Infinite) :
    StrictMono (diagColSeq hC) := strictMono_nat_of_lt_succ fun n ↦
  (Classical.choose_spec ((hC (n + 1)).exists_gt (diagColSeq hC n))).2

/-- The canonical partition regular function `fiberFinIdeal.toPartitionRegularFun` associated to
`fiberFinIdeal` satisfies property `P⁻`. -/
theorem isPMinus_toPartitionRegularFun_fiberFinIdeal :
    fiberFinIdeal.toPartitionRegularFun.IsPMinus := by
  rw [PartitionRegularFun.isPMinus_iff]; intro A hA hpos hdiff
  have hpos' : ∀ n, A n ∉ fiberFinIdeal := by
    simpa [SetIdeal.generatedIdeal_toPartitionRegularFun] using hpos
  have hdiff' : ∀ n, A n \ A (n + 1) ∈ fiberFinIdeal := by
    simpa [SetIdeal.generatedIdeal_toPartitionRegularFun] using hdiff
  obtain ⟨k₀, hk₀⟩ := notMem_fiberFinIdeal_iff.mp (hpos' 0)
  let C : ℕ → Set ℕ := fun n ↦ {m : ℕ | Nat.pair k₀ m ∈ A n}
  have hC : ∀ n, (C n).Infinite := fun n ↦ by
    induction n with
    | zero => exact hk₀
    | succ n ih =>
      refine (ih.sdiff ((mem_fiberFinIdeal_iff.mp (hdiff' n)) k₀)).mono ?_
      intro m ⟨hm_n, hm_not⟩; by_contra hm_succ; exact hm_not ⟨hm_n, hm_succ⟩
  let f : ℕ → ℕ := fun i ↦ Nat.pair k₀ (diagColSeq hC i)
  have hf_notMem : Set.range f ∉ fiberFinIdeal := notMem_fiberFinIdeal_iff.mpr
    ⟨k₀, (Set.infinite_range_of_injective (diagColSeq_strictMono hC).injective).mono
      (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)⟩
  refine ⟨⟨⟨Set.range f, fiberFinIdeal.infinite_of_notMem hf_notMem⟩,
      SetIdeal.mem_domain_toPartitionRegularFun_iff.mpr hf_notMem⟩,
    fun n ↦ PartitionRegularFun.subsetsMod_iff.mpr
      ⟨(Finset.range n).image f, fun s hs ↦ ?_⟩⟩
  simp only [SetIdeal.toFun_toPartitionRegularFun, PartitionRegularFun.coe_sdiffSub,
    InfiniteSubset.coe_sdiffFinset, Set.mem_sdiff, Finset.mem_coe, Finset.mem_image,
    Finset.mem_range, not_exists, not_and] at hs
  obtain ⟨⟨i, rfl⟩, hnot⟩ := hs
  exact hA (not_lt.mp fun hlt ↦ hnot i hlt rfl) (diagColSeq_mem hC i)

/-! ### Non-locally-compact fan grid space -/

/-- Underlying subset of `ℝ × ℝ` consisting of `(0, 0)` together with the countable grid
`n ↦ (1 / (n.unpair.1 + 1), 1 / (n.unpair.1 + n.unpair.2 + 2))`. -/
@[expose]
noncomputable def fanGridSet : Set (ℝ × ℝ) :=
  {(0, 0)} ∪ Set.range (fun n : ℕ ↦
    ((1 : ℝ) / (n.unpair.1 + 1), (1 : ℝ) / (n.unpair.1 + n.unpair.2 + 2)))

lemma fanGridSet_def : fanGridSet = {(0, 0)} ∪ Set.range (fun n : ℕ ↦
    ((1 : ℝ) / (n.unpair.1 + 1), (1 : ℝ) / (n.unpair.1 + n.unpair.2 + 2))) := rfl

@[simp, grind =]
lemma mem_fanGridSet_iff {z : ℝ × ℝ} : z ∈ fanGridSet ↔ z = (0, 0) ∨
    ∃ n : ℕ, ((1 : ℝ) / (n.unpair.1 + 1), (1 : ℝ) / (n.unpair.1 + n.unpair.2 + 2)) = z := by
  rw [fanGridSet_def]; simp

/-- Non-locally-compact metric subspace `↥fanGridSet` of `ℝ × ℝ`. -/
abbrev FanGridSpace : Type := ↥fanGridSet

/-- The origin `(0, 0)` as a point of `FanGridSpace`. -/
def fanGridOrigin : FanGridSpace := ⟨(0, 0), Or.inl rfl⟩

lemma fanGridOrigin_def : fanGridOrigin = ⟨(0, 0), Or.inl rfl⟩ := by rfl

@[simp, grind =]
lemma coe_fanGridOrigin : (fanGridOrigin : ℝ × ℝ) = (0, 0) := by rfl

/-- Canonical enumeration `n ↦ (1 / (n.unpair.1 + 1), 1 / (n.unpair.1 + n.unpair.2 + 2))` of the
nonzero grid points in `FanGridSpace`. -/
noncomputable def fanGridSeq : ℕ → FanGridSpace :=
  fun n ↦ ⟨((1 : ℝ) / (n.unpair.1 + 1), (1 : ℝ) / (n.unpair.1 + n.unpair.2 + 2)), Or.inr ⟨n, rfl⟩⟩

lemma fanGridSeq_def : fanGridSeq =
    fun n ↦ ⟨((1 : ℝ) / (n.unpair.1 + 1), (1 : ℝ) / (n.unpair.1 + n.unpair.2 + 2)),
      Or.inr ⟨n, rfl⟩⟩ := by rfl

@[simp, grind =]
lemma coe_fanGridSeq (n : ℕ) : (fanGridSeq n : ℝ × ℝ) =
    ((1 : ℝ) / (n.unpair.1 + 1), (1 : ℝ) / (n.unpair.1 + n.unpair.2 + 2)) := by rfl

private lemma tendsto_one_div_nat_add_one :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN

private lemma dist_fanGridSeq_pair_fanGridOrigin (k m : ℕ) :
    dist (fanGridSeq (Nat.pair k m)) fanGridOrigin = (1 : ℝ) / (k + 1) := by
  change dist (fanGridSeq (Nat.pair k m) : ℝ × ℝ) (fanGridOrigin : ℝ × ℝ) = _
  rw [coe_fanGridSeq, coe_fanGridOrigin, Nat.unpair_pair, Prod.dist_eq]
  simp only [Real.dist_eq, sub_zero]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), max_eq_left]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- The origin `fanGridOrigin` is an accumulation point of `Set.univ` in `FanGridSpace`. -/
theorem accPt_fanGridOrigin : AccPt fanGridOrigin (Filter.principal Set.univ) := by
  rw [accPt_iff_nhds]; intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨fanGridSeq (Nat.pair k 0), ⟨hball ?_, Set.mem_univ _⟩, fun heq ↦ ?_⟩
  · rwa [Metric.mem_ball, dist_fanGridSeq_pair_fanGridOrigin]
  · have h1 := congrArg (fun q : FanGridSpace ↦ (q : ℝ × ℝ).1) heq
    simp only [coe_fanGridSeq, coe_fanGridOrigin, Nat.unpair_pair] at h1
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]

/-- The metric space `FanGridSpace` is not locally compact. -/
theorem not_locallyCompactSpace_fanGridSpace : ¬ LocallyCompactSpace FanGridSpace := by
  intro hloc
  obtain ⟨k, hk_compact⟩ := (tendsto_one_div_nat_add_one.eventually
    (Metric.eventually_isCompact_closedBall fanGridOrigin)).exists
  obtain ⟨q, -, φ, hφ_mono, hφ_tend⟩ := hk_compact.tendsto_subseq fun m : ℕ ↦
    Metric.mem_closedBall.mpr (dist_fanGridSeq_pair_fanGridOrigin k m).le
  have hval_tend := continuous_subtype_val.continuousAt.tendsto.comp hφ_tend
  have hcol_tend : Filter.Tendsto (fun m : ℕ ↦ ((1 : ℝ) / (k + 1), (1 : ℝ) / (k + m + 2)))
      Filter.atTop (𝓝 ((1 : ℝ) / (k + 1), (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds (((Filter.tendsto_add_atTop_iff_nat (k + 1)).mpr
      tendsto_one_div_nat_add_one).congr fun m ↦ by push_cast; ring)
  have hsub_tend : Filter.Tendsto (fun i : ℕ ↦ (fanGridSeq (Nat.pair k (φ i)) : ℝ × ℝ))
      Filter.atTop (𝓝 ((1 : ℝ) / (k + 1), (0 : ℝ))) :=
    (hcol_tend.comp hφ_mono.tendsto_atTop).congr fun i ↦ by simp [Nat.unpair_pair]
  rcases mem_fanGridSet_iff.mp (tendsto_nhds_unique hval_tend hsub_tend ▸ q.2) with h0 | ⟨n, hn⟩
  · linarith [congrArg Prod.fst h0, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  · linarith [congrArg Prod.snd hn,
      show (0 : ℝ) < 1 / ((n.unpair.1 : ℝ) + n.unpair.2 + 2) by positivity]

private lemma one_div_succ_mem_Ioo (a : ℕ) :
    (1 : ℝ) / (a + 1) ∈ Set.Ioo ((1 : ℝ) / (a + 3 / 2)) ((1 : ℝ) / (a + 1 / 2)) :=
  ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

private lemma eq_of_one_div_succ_mem_Ioo {a b : ℕ}
    (h : (1 : ℝ) / (b + 1) ∈ Set.Ioo ((1 : ℝ) / (a + 3 / 2)) ((1 : ℝ) / (a + 1 / 2))) : b = a := by
  have h₁ := (one_div_lt_one_div (by positivity) (by positivity)).mp h.1
  have h₂ := (one_div_lt_one_div (by positivity) (by positivity)).mp h.2
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [show (b : ℝ) + 1 ≤ (a : ℝ) by exact_mod_cast Nat.succ_le_of_lt hlt]
  · linarith [show (a : ℝ) + 1 ≤ (b : ℝ) by exact_mod_cast Nat.succ_le_of_lt hgt]

private lemma fanGridSeq_notMem_clusterPoints_fiberFinIdeal (n₀ : ℕ) :
    fanGridSeq n₀ ∉ fiberFinIdeal.clusterPoints fanGridSeq := by
  rw [SetIdeal.mem_clusterPoints_iff]; push Not
  let k₀ := n₀.unpair.1; let m₀ := n₀.unpair.2
  let I₁ : Set ℝ := Set.Ioo ((1 : ℝ) / (k₀ + 3 / 2)) ((1 : ℝ) / (k₀ + 1 / 2))
  let I₂ : Set ℝ :=
    Set.Ioo ((1 : ℝ) / ((k₀ + m₀ + 1 : ℕ) + 3 / 2)) ((1 : ℝ) / ((k₀ + m₀ + 1 : ℕ) + 1 / 2))
  let U : Set FanGridSpace := {q : FanGridSpace | (q : ℝ × ℝ).1 ∈ I₁ ∧ (q : ℝ × ℝ).2 ∈ I₂}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val))
  have hn₀_mem : fanGridSeq n₀ ∈ U := ⟨one_div_succ_mem_Ioo k₀,
    (show ((fanGridSeq n₀ : ℝ × ℝ).2) = (1 : ℝ) / ((k₀ + m₀ + 1 : ℕ) + 1) by
      simp only [coe_fanGridSeq, k₀, m₀]; push_cast; ring) ▸ one_div_succ_mem_Ioo (k₀ + m₀ + 1)⟩
  refine ⟨U, hU_open.mem_nhds hn₀_mem,
    fiberFinIdeal.subset_mem (B := {n₀}) (fun s hs ↦ ?_) (fiberFinIdeal.singleton_mem n₀)⟩
  have hs₁ : s.unpair.1 = k₀ := eq_of_one_div_succ_mem_Ioo hs.1
  have hs₂_eq : ((fanGridSeq s : ℝ × ℝ).2) =
      (1 : ℝ) / ((s.unpair.1 + s.unpair.2 + 1 : ℕ) + 1) := by
    simp only [coe_fanGridSeq]; push_cast; ring
  have hs₂_sum := eq_of_one_div_succ_mem_Ioo (hs₂_eq ▸ hs.2)
  rw [Set.mem_singleton_iff, ← Nat.pair_unpair s, ← Nat.pair_unpair n₀, hs₁,
    show s.unpair.2 = m₀ by omega]

/-- The origin `fanGridOrigin` is a `fiberFinIdeal`-cluster point of `fanGridSeq`. -/
theorem fanGridOrigin_mem_clusterPoints_fiberFinIdeal_fanGridSeq :
    fanGridOrigin ∈ fiberFinIdeal.clusterPoints fanGridSeq := by
  rw [SetIdeal.mem_clusterPoints_iff]; intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine notMem_fiberFinIdeal_iff.mpr ⟨k, Set.infinite_univ.mono fun m _ ↦ hball ?_⟩
  rwa [Metric.mem_ball, dist_fanGridSeq_pair_fanGridOrigin]

/-- The `fiberFinIdeal`-cluster point set of `fanGridSeq` in `FanGridSpace` is `{fanGridOrigin}`. -/
theorem clusterPoints_fiberFinIdeal_fanGridSeq :
    fiberFinIdeal.clusterPoints fanGridSeq = {fanGridOrigin} := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_)
    (Set.singleton_subset_iff.mpr fanGridOrigin_mem_clusterPoints_fiberFinIdeal_fanGridSeq)
  rcases mem_fanGridSet_iff.mp q.2 with h0 | ⟨n, hn⟩
  · exact Set.mem_singleton_iff.mpr (Subtype.ext h0)
  · have hqn : q = fanGridSeq n := Subtype.ext hn.symm
    exact absurd (hqn ▸ hq) (fanGridSeq_notMem_clusterPoints_fiberFinIdeal n)

/-- The origin `fanGridOrigin` is an isolated point of `fiberFinIdeal.clusterPoints fanGridSeq`. -/
theorem not_accPt_fanGridOrigin_clusterPoints_fiberFinIdeal_fanGridSeq :
    ¬ AccPt fanGridOrigin (Filter.principal (fiberFinIdeal.clusterPoints fanGridSeq)) := by
  rw [clusterPoints_fiberFinIdeal_fanGridSeq, accPt_iff_nhds]; push Not
  exact ⟨Set.univ, Filter.univ_mem, fun _ hy ↦ hy.2⟩

/-- The origin `fanGridOrigin` is not a `fiberFinIdeal`-limit point of `fanGridSeq`. -/
theorem fanGridOrigin_notMem_limitPoints_fiberFinIdeal_fanGridSeq :
    fanGridOrigin ∉ fiberFinIdeal.limitPoints fanGridSeq := by
  rw [SetIdeal.mem_limitPoints_iff]; rintro ⟨E, hE, hconv⟩
  obtain ⟨k₀, hk₀_inf⟩ := notMem_fiberFinIdeal_iff.mp hE
  let U : Set FanGridSpace := {q : FanGridSpace | (q : ℝ × ℝ).1 < (1 : ℝ) / (k₀ + 1)}
  have hU_open : IsOpen U := isOpen_Iio.preimage (continuous_fst.comp continuous_subtype_val)
  have h0_mem : fanGridOrigin ∈ U := by change (0 : ℝ) < (1 : ℝ) / (k₀ + 1); positivity
  obtain ⟨K, hK⟩ := hconv U (hU_open.mem_nhds h0_mem)
  have hK_fin : {m : ℕ | Nat.pair k₀ m ∈ (K : Set ℕ)}.Finite := K.finite_toSet.preimage
    fun _ _ _ _ h ↦ by
      have h' := congrArg (fun n ↦ (Nat.unpair n).2) h; simp only [Nat.unpair_pair] at h'; exact h'
  obtain ⟨m₀, hm₀E, hm₀K⟩ := (hk₀_inf.sdiff hK_fin).nonempty
  have hmemU : fanGridSeq (Nat.pair k₀ m₀) ∈ U := hK (Nat.pair k₀ m₀) ⟨hm₀E, hm₀K⟩
  change ((fanGridSeq (Nat.pair k₀ m₀) : ℝ × ℝ).1) < (1 : ℝ) / (k₀ + 1) at hmemU
  simp only [coe_fanGridSeq, Nat.unpair_pair] at hmemU; exact lt_irrefl _ hmemU

/-- Sharpness of the local-compactness hypothesis in the metric characterization of `P⁻`:
`FanGridSpace` is a metric space admitting an accumulation point of `Set.univ` that is not locally
compact, `fiberFinIdeal.toPartitionRegularFun` satisfies `P⁻`, and there exists a point
`p : FanGridSpace` that is an isolated point of `fiberFinIdeal.clusterPoints fanGridSeq`
(equivalently of `fiberFinIdeal.toPartitionRegularFun.clusterPoints fanGridSeq` and of
`fiberFinIdeal.toPartitionRegularFun.generatedIdeal.clusterPoints fanGridSeq`) yet belongs neither
to `fiberFinIdeal.limitPoints fanGridSeq` nor to
`fiberFinIdeal.toPartitionRegularFun.limitPoints fanGridSeq`. -/
theorem exists_not_locallyCompact_isPMinus_isolated_clusterPoint_notMem_limitPoints :
    (∃ q : FanGridSpace, AccPt q (Filter.principal Set.univ)) ∧
      ¬ LocallyCompactSpace FanGridSpace ∧
      fiberFinIdeal.toPartitionRegularFun.IsPMinus ∧
      ∃ p : FanGridSpace,
        p ∈ fiberFinIdeal.clusterPoints fanGridSeq ∧
          ¬ AccPt p (Filter.principal (fiberFinIdeal.clusterPoints fanGridSeq)) ∧
          p ∉ fiberFinIdeal.limitPoints fanGridSeq ∧
          p ∈ fiberFinIdeal.toPartitionRegularFun.clusterPoints fanGridSeq ∧
          ¬ AccPt p (Filter.principal
            (fiberFinIdeal.toPartitionRegularFun.clusterPoints fanGridSeq)) ∧
          p ∈ fiberFinIdeal.toPartitionRegularFun.generatedIdeal.clusterPoints fanGridSeq ∧
          ¬ AccPt p (Filter.principal
            (fiberFinIdeal.toPartitionRegularFun.generatedIdeal.clusterPoints fanGridSeq)) ∧
          p ∉ fiberFinIdeal.toPartitionRegularFun.limitPoints fanGridSeq := by
  refine ⟨⟨fanGridOrigin, accPt_fanGridOrigin⟩, not_locallyCompactSpace_fanGridSpace,
    isPMinus_toPartitionRegularFun_fiberFinIdeal, fanGridOrigin, ?_⟩
  rw [PartitionRegularFun.clusterPoints_generatedIdeal, ← fiberFinIdeal.clusterPoints_def,
    ← fiberFinIdeal.limitPoints_def]
  have hcl := fanGridOrigin_mem_clusterPoints_fiberFinIdeal_fanGridSeq
  have hiso := not_accPt_fanGridOrigin_clusterPoints_fiberFinIdeal_fanGridSeq
  have hnlim := fanGridOrigin_notMem_limitPoints_fiberFinIdeal_fanGridSeq
  exact ⟨hcl, hiso, hnlim, hcl, hiso, hcl, hiso, hnlim⟩

end Papers.arxiv_2601_12187
