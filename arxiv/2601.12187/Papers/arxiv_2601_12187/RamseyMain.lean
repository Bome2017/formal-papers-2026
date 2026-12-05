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

public import Papers.arxiv_2601_12187.AnalyticSouslin
public import Papers.arxiv_2601_12187.Hindman
public import Papers.arxiv_2601_12187.PLike
public import Papers.arxiv_2601_12187.Ramsey
public import Papers.arxiv_2601_12187.SparseEncoding

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Sets of Ramsey-Limit Points and Metric Consequences for Ramsey and Finite-Sums Convergence

This module establishes the metric-space consequences of the `P`-like classification for the Ramsey
pairs function `Papers.arxiv_2601_12187.ramseyPairsFun` (`r`) and the finite-sums function
`Papers.arxiv_2601_12187.finiteSumsFun` (`FS`), together with the descriptive set-theoretic
characterization of sets of Ramsey-limit points in Polish spaces under standard Lean axioms:

1. **Metric consequences for `r` and `FS`**: deduces `¬ ramseyPairsFun.IsPBar` and
   `¬ finiteSumsFun.IsPBar` from `P⁻` and `¬ P⁺`, and obtains in every metric space with an
   accumulation point sequences whose limit-point set differs from the cluster-point set and
   sequences whose limit-point set fails to be closed, while in locally compact metric spaces every
   isolated point of the cluster-point set is a limit point.
2. **Characterization of Ramsey-limit point families in Polish spaces**: defines the prefix-chain
   pair sets `Papers.arxiv_2601_12187.ramseyChainSet`, proves the one-step chain refinement lemma
   `Papers.arxiv_2601_12187.exists_sdiff_pairSubsets_subset_ramseyChainSet_succ`, and shows that
   in any Polish space `X` (without requiring uncountability of `X`) every nonempty analytic subset
   `C ⊆ X` is simultaneously realized as `ramseyPairsFun.limitPoints y` and
   `ramseyIdeal.limitPoints y` for a single sequence `y : NatPair → X`. Consequently,
   `ramseyPairsFun.limitPointsFamily X = ramseyIdeal.limitPointsFamily X` coincides with the class
   of analytic subsets of `X`.
3. **Concrete realization on `ℝ`**: verifies that `0 : ℝ` is an accumulation point of `Set.univ`
   and realizes the dense, non-closed subset `Set.range ((↑) : ℚ → ℝ)` simultaneously as
   `ramseyPairsFun.limitPoints y` and `ramseyIdeal.limitPoints y`, witnessing both non-closedness
   of `ramseyPairsFun.limitPoints y` and `ramseyPairsFun.limitPoints y ≠
   ramseyPairsFun.clusterPoints y` on `ℝ`.

## Main declarations

- `Papers.arxiv_2601_12187.not_isPBar_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.not_isPBar_finiteSumsFun`
- `Papers.arxiv_2601_12187.exists_limitPoints_ramseyPairsFun_ne_clusterPoints`,
  `Papers.arxiv_2601_12187.exists_not_isClosed_limitPoints_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.isolated_clusterPoints_mem_limitPoints_ramseyPairsFun`
- `Papers.arxiv_2601_12187.exists_limitPoints_finiteSumsFun_ne_clusterPoints`,
  `Papers.arxiv_2601_12187.exists_not_isClosed_limitPoints_finiteSumsFun`,
  `Papers.arxiv_2601_12187.isolated_clusterPoints_mem_limitPoints_finiteSumsFun`
- `Papers.arxiv_2601_12187.ramseyChainSet`,
  `Papers.arxiv_2601_12187.ramseyChainSet_anti_prefix`,
  `Papers.arxiv_2601_12187.disjoint_ramseyChainSet_append_singleton`,
  `Papers.arxiv_2601_12187.exists_sdiff_pairSubsets_subset_ramseyChainSet_succ`
- `Papers.arxiv_2601_12187.exists_ramseyLimitPoints_eq_of_analyticSet`,
  `Papers.arxiv_2601_12187.ramseyPairsFun_limitPointsFamily_eq_analyticSet`,
  `Papers.arxiv_2601_12187.ramseyIdeal_limitPointsFamily_eq_analyticSet`,
  `Papers.arxiv_2601_12187.ramseyLimitPointsFamily_eq_ramseyIdeal_and_analyticSet`
- `Papers.arxiv_2601_12187.exists_real_ramseyLimitPoints_eq_ratCast_range`

## Source correspondence

- : `Papers.arxiv_2601_12187.not_isPBar_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.not_isPBar_finiteSumsFun`,
  `Papers.arxiv_2601_12187.exists_limitPoints_ramseyPairsFun_ne_clusterPoints`,
  `Papers.arxiv_2601_12187.exists_not_isClosed_limitPoints_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.isolated_clusterPoints_mem_limitPoints_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.exists_limitPoints_finiteSumsFun_ne_clusterPoints`,
  `Papers.arxiv_2601_12187.exists_not_isClosed_limitPoints_finiteSumsFun`,
  `Papers.arxiv_2601_12187.isolated_clusterPoints_mem_limitPoints_finiteSumsFun`
- : `Papers.arxiv_2601_12187.ramseyChainSet`,
  `Papers.arxiv_2601_12187.ramseyChainSet_anti_prefix`,
  `Papers.arxiv_2601_12187.disjoint_ramseyChainSet_append_singleton`,
  `Papers.arxiv_2601_12187.exists_sdiff_pairSubsets_subset_ramseyChainSet_succ`
- , , :
  `Papers.arxiv_2601_12187.exists_ramseyLimitPoints_eq_of_analyticSet`,
  `Papers.arxiv_2601_12187.ramseyPairsFun_limitPointsFamily_eq_analyticSet`,
  `Papers.arxiv_2601_12187.ramseyIdeal_limitPointsFamily_eq_analyticSet`,
  `Papers.arxiv_2601_12187.ramseyLimitPointsFamily_eq_ramseyIdeal_and_analyticSet`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-! ### Metric consequences for `ramseyPairsFun` and `finiteSumsFun` -/

/-- The Ramsey pairs function `ramseyPairsFun` does not satisfy property `P^|`. -/
theorem not_isPBar_ramseyPairsFun : ¬ ramseyPairsFun.IsPBar :=
  PartitionRegularFun.not_isPBar_of_isPMinus_of_not_isPPlus
    isPMinus_ramseyPairsFun not_isPPlus_ramseyPairsFun

/-- The finite-sums function `finiteSumsFun` does not satisfy property `P^|`. -/
theorem not_isPBar_finiteSumsFun : ¬ finiteSumsFun.IsPBar :=
  PartitionRegularFun.not_isPBar_of_isPMinus_of_not_isPPlus
    isPMinus_finiteSumsFun not_isPPlus_finiteSumsFun

section MetricConsequences

variable {X : Type*} [MetricSpace X]

/-- In any metric space with an accumulation point, some `NatPair`-indexed sequence has distinct
sets of `ramseyPairsFun`-limit points and `ramseyPairsFun`-cluster points. -/
theorem exists_limitPoints_ramseyPairsFun_ne_clusterPoints
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) :
    ∃ x : NatPair → X, ramseyPairsFun.limitPoints x ≠ ramseyPairsFun.clusterPoints x :=
  PartitionRegularFun.exists_limitPoints_ne_clusterPoints_of_not_isPPlus
    hX not_isPPlus_ramseyPairsFun

/-- In any metric space with an accumulation point, some `NatPair`-indexed sequence has a
non-closed set of `ramseyPairsFun`-limit points. -/
theorem exists_not_isClosed_limitPoints_ramseyPairsFun
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) :
    ∃ x : NatPair → X, ¬ IsClosed (ramseyPairsFun.limitPoints x) :=
  PartitionRegularFun.exists_not_isClosed_limitPoints_of_not_isPBar
    hX not_isPBar_ramseyPairsFun

/-- In any locally compact metric space, every isolated point of `ramseyPairsFun.clusterPoints x`
belongs to `ramseyPairsFun.limitPoints x`. -/
theorem isolated_clusterPoints_mem_limitPoints_ramseyPairsFun [LocallyCompactSpace X]
    (x : NatPair → X) {p : X} (hp : p ∈ ramseyPairsFun.clusterPoints x)
    (hiso : ¬ AccPt p (Filter.principal (ramseyPairsFun.clusterPoints x))) :
    p ∈ ramseyPairsFun.limitPoints x :=
  PartitionRegularFun.isolated_clusterPoints_mem_limitPoints_of_isPMinus
    isPMinus_ramseyPairsFun x hp hiso

/-- In any metric space with an accumulation point, some sequence in `X` has distinct sets of
`finiteSumsFun`-limit points and `finiteSumsFun`-cluster points. -/
theorem exists_limitPoints_finiteSumsFun_ne_clusterPoints
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) :
    ∃ x : ℕ → X, finiteSumsFun.limitPoints x ≠ finiteSumsFun.clusterPoints x :=
  PartitionRegularFun.exists_limitPoints_ne_clusterPoints_of_not_isPPlus
    hX not_isPPlus_finiteSumsFun

/-- In any metric space with an accumulation point, some sequence in `X` has a non-closed set of
`finiteSumsFun`-limit points. -/
theorem exists_not_isClosed_limitPoints_finiteSumsFun
    (hX : ∃ p : X, AccPt p (Filter.principal Set.univ)) :
    ∃ x : ℕ → X, ¬ IsClosed (finiteSumsFun.limitPoints x) :=
  PartitionRegularFun.exists_not_isClosed_limitPoints_of_not_isPBar
    hX not_isPBar_finiteSumsFun

/-- In any locally compact metric space, every isolated point of `finiteSumsFun.clusterPoints x`
belongs to `finiteSumsFun.limitPoints x`. -/
theorem isolated_clusterPoints_mem_limitPoints_finiteSumsFun [LocallyCompactSpace X]
    (x : ℕ → X) {p : X} (hp : p ∈ finiteSumsFun.clusterPoints x)
    (hiso : ¬ AccPt p (Filter.principal (finiteSumsFun.clusterPoints x))) :
    p ∈ finiteSumsFun.limitPoints x :=
  PartitionRegularFun.isolated_clusterPoints_mem_limitPoints_of_isPMinus
    isPMinus_finiteSumsFun x hp hiso

end MetricConsequences

/-! ### Prefix-chain pair sets and one-step refinement -/

/-- Set `A_s` of ordered pairs `{i, j} ∈ [ℕ]^2` (`i < j`) forming a prefix chain
`s <+: f i <+: f j` with respect to a bijection `f : ℕ ≃ List ℕ`. -/
def ramseyChainSet (f : ℕ ≃ List ℕ) (s : List ℕ) : Set NatPair :=
  {p : NatPair | ∃ i j : ℕ, ∃ hij : i < j, p = NatPair.ofLt hij ∧ s <+: f i ∧ f i <+: f j}

theorem ramseyChainSet_def (f : ℕ ≃ List ℕ) (s : List ℕ) :
    ramseyChainSet f s =
      {p : NatPair |
        ∃ i j : ℕ, ∃ hij : i < j, p = NatPair.ofLt hij ∧ s <+: f i ∧ f i <+: f j} := by rfl

@[simp, grind =]
lemma mem_ramseyChainSet_ofLt_iff {f : ℕ ≃ List ℕ} {s : List ℕ} {i j : ℕ} (hij : i < j) :
    NatPair.ofLt hij ∈ ramseyChainSet f s ↔ s <+: f i ∧ f i <+: f j := by
  rw [ramseyChainSet_def]
  refine ⟨fun ⟨i', j', hij', heq, hs, hfi⟩ ↦ ?_, fun h ↦ ⟨i, j, hij, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := (NatPair.ofLt_inj hij hij').mp heq
  exact ⟨hs, hfi⟩

/-- `ramseyChainSet f` is antitone with respect to the list prefix order `<+:`. -/
lemma ramseyChainSet_anti_prefix {f : ℕ ≃ List ℕ} {s t : List ℕ} (hst : s <+: t) :
    ramseyChainSet f t ⊆ ramseyChainSet f s := by
  rintro p ⟨i, j, hij, rfl, hti, hij_pre⟩
  exact (mem_ramseyChainSet_ofLt_iff hij).mpr ⟨hst.trans hti, hij_pre⟩

/-- Appending distinct elements `m ≠ k` to `s` yields disjoint chain pair sets. -/
lemma disjoint_ramseyChainSet_append_singleton {f : ℕ ≃ List ℕ} {s : List ℕ} {m k : ℕ}
    (hmk : m ≠ k) :
    Disjoint (ramseyChainSet f (s ++ [m])) (ramseyChainSet f (s ++ [k])) := by
  refine Set.disjoint_left.mpr fun p hpm hpk ↦ ?_
  obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
  obtain ⟨⟨r₁, hr₁⟩, _⟩ := (mem_ramseyChainSet_ofLt_iff hij).mp hpm
  obtain ⟨⟨r₂, hr₂⟩, _⟩ := (mem_ramseyChainSet_ofLt_iff hij).mp hpk
  have heq : s ++ (m :: r₁) = s ++ (k :: r₂) := by
    simpa [List.append_assoc] using hr₁.trans hr₂.symm
  exact hmk (List.cons.inj (List.append_cancel_left heq)).1

/-- If `[F]^2 ⊆ ramseyChainSet f s` for an infinite subset `F ⊆ ℕ`, then after removing a finite
set `K` all pairs in `[F \ K]^2` lie in `ramseyChainSet f (s ++ [n])` for some `n : ℕ`. -/
theorem exists_sdiff_pairSubsets_subset_ramseyChainSet_succ (f : ℕ ≃ List ℕ) (s : List ℕ)
    (F : InfiniteSubset ℕ) (hF : pairSubsets F ⊆ ramseyChainSet f s) :
    ∃ (n : ℕ) (K : Finset ℕ), pairSubsets (F.sdiffFinset K) ⊆ ramseyChainSet f (s ++ [n]) := by
  classical
  let K : Finset ℕ := {f.symm s}
  let F' : InfiniteSubset ℕ := F.sdiffFinset K
  have hF'_sub : pairSubsets F' ⊆ ramseyChainSet f s :=
    (pairSubsets_mono (F.sdiffFinset_subset K)).trans hF
  obtain ⟨i₀, hi₀⟩ := F'.nonempty
  have hex : ∃ L : ℕ, ∃ i ∈ F', (f i).length = L := ⟨(f i₀).length, i₀, hi₀, rfl⟩
  obtain ⟨m, hmF', hm_len⟩ := Nat.find_spec hex
  have hm_min : ∀ i ∈ F', (f m).length ≤ (f i).length := fun i hi ↦
    hm_len ▸ Nat.find_min' hex ⟨i, hi, rfl⟩
  obtain ⟨r, hr⟩ := (F'.sdiffFinset (Finset.range (m + 1))).nonempty
  obtain ⟨hrF', hr_not⟩ := InfiniteSubset.mem_sdiffFinset.mp hr
  have hmr : m < r := by rw [Finset.mem_range] at hr_not; omega
  obtain ⟨t, ht⟩ : s <+: f m :=
    ((mem_ramseyChainSet_ofLt_iff hmr).mp
      (hF'_sub ((mem_pairSubsets_ofLt_iff hmr).mpr ⟨hmF', hrF'⟩))).1
  cases t with
  | nil =>
    have hsm : s = f m := by simpa using ht
    exact False.elim ((InfiniteSubset.mem_sdiffFinset.mp hmF').2 (by simp [K, hsm]))
  | cons n t' =>
    have hsn_fm : s ++ [n] <+: f m := ⟨t', by simpa [List.append_assoc] using ht⟩
    refine ⟨n, K, fun p hp ↦ ?_⟩
    obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
    obtain ⟨hi, _⟩ := (mem_pairSubsets_ofLt_iff hij).mp hp
    have hfi_fj : f i <+: f j := ((mem_ramseyChainSet_ofLt_iff hij).mp (hF'_sub hp)).2
    have hfm_fi : f m <+: f i := by
      rcases lt_trichotomy m i with hmi | rfl | him
      · exact ((mem_ramseyChainSet_ofLt_iff hmi).mp
          (hF'_sub ((mem_pairSubsets_ofLt_iff hmi).mpr ⟨hmF', hi⟩))).2
      · exact List.prefix_rfl
      · obtain ⟨u, hu⟩ := ((mem_ramseyChainSet_ofLt_iff him).mp
          (hF'_sub ((mem_pairSubsets_ofLt_iff him).mpr ⟨hi, hmF'⟩))).2
        have hlen_le := hm_min i hi
        have hlen_eq := congrArg List.length hu
        simp only [List.length_append] at hlen_eq
        rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0), List.append_nil] at hu
        exact hu ▸ List.prefix_rfl
    exact (mem_ramseyChainSet_ofLt_iff hij).mpr ⟨hsn_fm.trans hfm_fi, hfi_fj⟩

/-! ### Characterization of Ramsey-limit point sets in Polish spaces -/

section RamseyMain

private lemma natPair_nonempty (p : NatPair) : p.1.Nonempty :=
  Finset.card_pos.mp (by rw [p.2]; decide)

private noncomputable def ramseySouslinSeq {X : Type*} (branchPt : (ℕ → ℕ) → X)
    (p : NatPair) : X := by
  classical
  exact if p ∈ ramseyChainSet natEquivListNat [] then
    branchPt (bairePadZero (natEquivListNat (p.1.max' (natPair_nonempty p))))
  else
    branchPt (bairePadZero [])

private lemma ramseySouslinSeq_ofLt_of_mem {X : Type*} (branchPt : (ℕ → ℕ) → X) {i j : ℕ}
    (hij : i < j) (hp : NatPair.ofLt hij ∈ ramseyChainSet natEquivListNat []) :
    ramseySouslinSeq branchPt (NatPair.ofLt hij) =
      branchPt (bairePadZero (natEquivListNat j)) := by
  classical
  unfold ramseySouslinSeq
  simp only [hp, ↓reduceIte]
  have hmax : (NatPair.ofLt hij).1.max' (natPair_nonempty (NatPair.ofLt hij)) = j := by
    refine le_antisymm (Finset.max'_le _ _ _ fun a ha ↦ ?_)
      (Finset.le_max' _ j (by rw [NatPair.val_ofLt]; simp))
    rw [NatPair.val_ofLt, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hij.le
    · exact le_rfl
  rw [hmax]

private lemma ramseySouslinSeq_of_notMem {X : Type*} (branchPt : (ℕ → ℕ) → X) {p : NatPair}
    (hp : p ∉ ramseyChainSet natEquivListNat []) :
    ramseySouslinSeq branchPt p = branchPt (bairePadZero []) := by
  classical unfold ramseySouslinSeq; simp only [hp, ↓reduceIte]

private lemma subset_limitPoints_ramseyIdeal_ramseySouslinSeq
    {X : Type*} [TopologicalSpace X] {C : Set X} {scheme : List ℕ → Set X}
    {branchPt : (ℕ → ℕ) → X} (hanti : ∀ ⦃s t : List ℕ⦄, s <+: t → scheme t ⊆ scheme s)
    (hrange : Set.range branchPt = C) (hpad : ∀ s : List ℕ, branchPt (bairePadZero s) ∈ scheme s)
    (hnhds : ∀ (x : ℕ → ℕ) (U : Set X), U ∈ 𝓝 (branchPt x) →
      ∃ n : ℕ, scheme (baireInit x n) ⊆ U) :
    C ⊆ ramseyIdeal.limitPoints (ramseySouslinSeq branchPt) := by
  classical
  intro c hc; obtain ⟨x, rfl⟩ := hrange ▸ hc
  let idx : ℕ → ℕ := fun n ↦ natEquivListNat.symm (baireInit x n)
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
    natEquivListNat_symm_strictMono_prefix (baireInit_prefix_of_le x (Nat.le_succ n))
      (fun heq ↦ (Nat.ne_of_lt (Nat.lt_succ_self n)) (baireInit_inj_length heq))
  have hidx_apply : ∀ n : ℕ, natEquivListNat (idx n) = baireInit x n := fun n ↦
    natEquivListNat.apply_symm_apply (baireInit x n)
  let D : Set ℕ := Set.range idx
  have hD_inf : D.Infinite := Set.infinite_range_of_injective hidx_strict.injective
  rw [SetIdeal.mem_limitPoints_iff]
  refine ⟨pairSubsets D, notMem_ramseyIdeal_iff.mpr ⟨D, hD_inf, Set.Subset.rfl⟩, fun U hU ↦ ?_⟩
  obtain ⟨n, hn⟩ := hnhds x U hU
  let G : Finset NatPair := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).biUnion
    (fun q ↦ if h : q.1 < q.2 then {NatPair.ofLt (hidx_strict h)} else ∅)
  refine ⟨G, fun p ⟨hpD, hpG⟩ ↦ ?_⟩
  obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
  obtain ⟨⟨m, rfl⟩, ⟨k, rfl⟩⟩ := (mem_pairSubsets_ofLt_iff hij).mp hpD
  have hmk : m < k := hidx_strict.lt_iff_lt.mp hij
  have hnk : n < k := by
    by_contra! hkn; apply hpG; rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨(m, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, by simp [hmk]⟩
  have hp_chain : NatPair.ofLt hij ∈ ramseyChainSet natEquivListNat [] := by
    rw [mem_ramseyChainSet_ofLt_iff, hidx_apply, hidx_apply]
    exact ⟨List.nil_prefix, baireInit_prefix_of_le x hmk.le⟩
  rw [ramseySouslinSeq_ofLt_of_mem branchPt hij hp_chain, hidx_apply]
  exact hn (hanti (baireInit_prefix_of_le x hnk.le) (hpad (baireInit x k)))

private lemma limitPoints_ramseyPairsFun_ramseySouslinSeq_subset
    {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} {scheme : List ℕ → Set X}
    {branchPt : (ℕ → ℕ) → X} (hclosed : ∀ s : List ℕ, (scheme s).Nonempty ∧ IsClosed (scheme s))
    (hanti : ∀ ⦃s t : List ℕ⦄, s <+: t → scheme t ⊆ scheme s)
    (hinter : ∀ x : ℕ → ℕ, (⋂ n : ℕ, scheme (baireInit x n)) = {branchPt x})
    (hrange : Set.range branchPt = C) (hpad : ∀ s : List ℕ, branchPt (bairePadZero s) ∈ scheme s) :
    ramseyPairsFun.limitPoints (ramseySouslinSeq branchPt) ⊆ C := by
  classical
  intro z hz; obtain ⟨F_dom, hF_conv⟩ := PartitionRegularFun.mem_limitPoints_iff.mp hz
  let F : InfiniteSubset ℕ := F_dom.1
  have hconv : ∀ U ∈ 𝓝 z, ∃ K : Finset ℕ,
      ∀ p ∈ pairSubsets (F.sdiffFinset K), ramseySouslinSeq branchPt p ∈ U := fun U hU ↦ by
    obtain ⟨K, hK⟩ := ramseyPairsFun.tendstoSubseq_iff.mp hF_conv U hU
    exact ⟨K, fun p hp ↦ hK p (by rwa [toFun_ramseyPairsFun, PartitionRegularFun.coe_sdiffSub,
      ← SetLike.mem_coe, coe_pairSubsetsInf])⟩
  by_cases hcase : ∃ K₀ : Finset ℕ,
      pairSubsets (F.sdiffFinset K₀) ⊆ ramseyChainSet natEquivListNat []
  · let State := {s : List ℕ //
      ∃ K : Finset ℕ, pairSubsets (F.sdiffFinset K) ⊆ ramseyChainSet natEquivListNat s}
    let stepEx : ∀ st : State, ∃ (d : ℕ) (K' : Finset ℕ),
        pairSubsets ((F.sdiffFinset st.2.choose).sdiffFinset K') ⊆
          ramseyChainSet natEquivListNat (st.1 ++ [d]) := fun st ↦
      exists_sdiff_pairSubsets_subset_ramseyChainSet_succ
        natEquivListNat st.1 (F.sdiffFinset st.2.choose) st.2.choose_spec
    let stepDigit : State → ℕ := fun st ↦ (stepEx st).choose
    let nextState : State → State := fun st ↦ ⟨st.1 ++ [stepDigit st], by
      obtain ⟨K', hK'⟩ := (stepEx st).choose_spec
      rw [InfiniteSubset.sdiffFinset_sdiffFinset] at hK'; exact ⟨st.2.choose ∪ K', hK'⟩⟩
    let chain : ℕ → State := Nat.rec ⟨[], hcase⟩ (fun _ st ↦ nextState st)
    let x : ℕ → ℕ := fun k ↦ stepDigit (chain k)
    have hbaire : ∀ k : ℕ, baireInit x k = (chain k).1 := fun k ↦ by
      induction k with
      | zero => rw [baireInit_zero]; rfl
      | succ k ih => rw [baireInit_succ, ih]
    have hKn : ∀ n : ℕ, ∃ K_n : Finset ℕ,
        pairSubsets (F.sdiffFinset K_n) ⊆ ramseyChainSet natEquivListNat (baireInit x n) :=
      fun n ↦ hbaire n ▸ (chain n).2
    have hzx : z = branchPt x := by
      by_contra hne_zx
      have hz_not_inter : z ∉ ⋂ n : ℕ, scheme (baireInit x n) := by
        rw [hinter x, Set.mem_singleton_iff]; exact hne_zx
      rw [Set.mem_iInter] at hz_not_inter; push Not at hz_not_inter
      obtain ⟨n, hzn⟩ := hz_not_inter
      obtain ⟨K, hK⟩ := hconv (scheme (baireInit x n))ᶜ
        ((hclosed (baireInit x n)).2.isOpen_compl.mem_nhds hzn)
      obtain ⟨K_n, hK_n⟩ := hKn n
      obtain ⟨p, hp_tail⟩ := (pairSubsets_infinite (F.sdiffFinset (K ∪ K_n)).infinite).nonempty
      obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
      have hpK : NatPair.ofLt hij ∈ pairSubsets (F.sdiffFinset K) :=
        pairSubsets_mono (F.sdiffFinset_anti_right Finset.subset_union_left) hp_tail
      have hpKn : NatPair.ofLt hij ∈ ramseyChainSet natEquivListNat (baireInit x n) :=
        hK_n (pairSubsets_mono (F.sdiffFinset_anti_right Finset.subset_union_right) hp_tail)
      have hp_nil : NatPair.ofLt hij ∈ ramseyChainSet natEquivListNat [] :=
        ramseyChainSet_anti_prefix List.nil_prefix hpKn
      have hpre_j : baireInit x n <+: natEquivListNat j :=
        ((mem_ramseyChainSet_ofLt_iff hij).mp hpKn).1.trans
          ((mem_ramseyChainSet_ofLt_iff hij).mp hpKn).2
      have hy_mem : ramseySouslinSeq branchPt (NatPair.ofLt hij) ∈ scheme (baireInit x n) := by
        rw [ramseySouslinSeq_ofLt_of_mem branchPt hij hp_nil]
        exact hanti hpre_j (hpad (natEquivListNat j))
      exact (hK (NatPair.ofLt hij) hpK) hy_mem
    exact hrange ▸ ⟨x, hzx.symm⟩
  · push Not at hcase
    have hz0 : z = branchPt (bairePadZero []) := by
      by_contra hne_z0
      obtain ⟨K, hK⟩ := hconv {branchPt (bairePadZero [])}ᶜ
        (isOpen_compl_singleton.mem_nhds hne_z0)
      obtain ⟨p, hpF, hp_not⟩ := Set.not_subset.mp (hcase K)
      exact (hK p hpF) (ramseySouslinSeq_of_notMem branchPt hp_not)
    exact hrange ▸ ⟨bairePadZero [], hz0.symm⟩

/-- Every nonempty analytic subset `C` of a Polish space `X` is realized simultaneously as
`ramseyPairsFun.limitPoints y` and `ramseyIdeal.limitPoints y` for a single sequence
`y : NatPair → X`. -/
theorem exists_ramseyLimitPoints_eq_of_analyticSet {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {C : Set X} (hC : MeasureTheory.AnalyticSet C) (hne : C.Nonempty) :
    ∃ y : NatPair → X, C = ramseyPairsFun.limitPoints y ∧ C = ramseyIdeal.limitPoints y := by
  obtain ⟨scheme, branchPt, hclosed, hanti, hinter, -, hrange, hpad, hnhds⟩ :=
    exists_souslinScheme_of_analyticSet hC hne
  let y : NatPair → X := ramseySouslinSeq branchPt
  have h1 : C ⊆ ramseyIdeal.limitPoints y :=
    subset_limitPoints_ramseyIdeal_ramseySouslinSeq hanti hrange hpad hnhds
  have h2 : ramseyIdeal.limitPoints y ⊆ ramseyPairsFun.limitPoints y :=
    ramseyIdeal_def ▸ ramseyPairsFun.idealLimitPoints_subset_limitPoints y
  have h3 : ramseyPairsFun.limitPoints y ⊆ C :=
    limitPoints_ramseyPairsFun_ramseySouslinSeq_subset hclosed hanti hinter hrange hpad
  exact ⟨y, Set.Subset.antisymm (h1.trans h2) h3, Set.Subset.antisymm h1 (h2.trans h3)⟩

/-- In any Polish space `X`, the family `ramseyPairsFun.limitPointsFamily X` coincides with the
class of analytic subsets of `X`. -/
theorem ramseyPairsFun_limitPointsFamily_eq_analyticSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] :
    ramseyPairsFun.limitPointsFamily X = {A : Set X | MeasureTheory.AnalyticSet A} := by
  refine Set.Subset.antisymm ?_ fun C hC ↦ ?_
  · exact ramseyPairsFun.limitPointsFamily_subset_analyticSet
      analyticSet_domain_ramseyPairsFun measurable_toFun_ramseyPairsFun
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ramseyPairsFun.empty_mem_limitPointsFamily
    · obtain ⟨y, hy, -⟩ := exists_ramseyLimitPoints_eq_of_analyticSet hC hne
      exact PartitionRegularFun.mem_limitPointsFamily_iff.mpr (Or.inl ⟨y, hy⟩)

/-- In any Polish space `X`, the family `ramseyIdeal.limitPointsFamily X` coincides with the class
of analytic subsets of `X`. -/
theorem ramseyIdeal_limitPointsFamily_eq_analyticSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] :
    ramseyIdeal.limitPointsFamily X = {A : Set X | MeasureTheory.AnalyticSet A} := by
  refine Set.Subset.antisymm ?_ fun C hC ↦ ?_
  · rw [SetIdeal.limitPointsFamily_def]
    exact ramseyIdeal.toPartitionRegularFun.limitPointsFamily_subset_analyticSet
      (ramseyIdeal.domain_toPartitionRegularFun ▸ analyticSet_coideal_ramseyIdeal)
      ramseyIdeal.measurable_toFun_toPartitionRegularFun
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · exact SetIdeal.mem_limitPointsFamily_iff.mpr (Or.inr rfl)
    · obtain ⟨y, -, hy⟩ := exists_ramseyLimitPoints_eq_of_analyticSet hC hne
      exact SetIdeal.mem_limitPointsFamily_iff.mpr (Or.inl ⟨y, hy⟩)

/-- In any Polish space `X`, both `ramseyPairsFun.limitPointsFamily X` and
`ramseyIdeal.limitPointsFamily X` coincide with the class of analytic subsets of `X`. -/
theorem ramseyLimitPointsFamily_eq_ramseyIdeal_and_analyticSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] :
    ramseyPairsFun.limitPointsFamily X = ramseyIdeal.limitPointsFamily X ∧
      ramseyIdeal.limitPointsFamily X = {A : Set X | MeasureTheory.AnalyticSet A} :=
  ⟨ramseyPairsFun_limitPointsFamily_eq_analyticSet.trans
    ramseyIdeal_limitPointsFamily_eq_analyticSet.symm,
    ramseyIdeal_limitPointsFamily_eq_analyticSet⟩

end RamseyMain

/-! ### Concrete intended-domain realization on `ℝ` -/

section RealBenchmark

private lemma accPt_zero_real_univ : AccPt (0 : ℝ) (Filter.principal Set.univ) := by
  rw [accPt_iff_nhds]; intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε / 2, ⟨hball ?_, Set.mem_univ _⟩, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith

private lemma not_isClosed_range_ratCast_real : ¬ IsClosed (Set.range ((↑) : ℚ → ℝ)) := by
  intro hcl
  have huniv : Set.range ((↑) : ℚ → ℝ) = Set.univ := by
    rw [← hcl.closure_eq, Rat.denseRange_cast.closure_eq]
  have hdense : Dense (⋂ q : ℚ, ({(q : ℝ)}ᶜ : Set ℝ)) := by
    refine dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton) fun q ↦ ?_
    rw [dense_iff_inter_open]; intro U hU ⟨x, hxU⟩
    by_cases hxq : x = (q : ℝ)
    · subst hxq; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hxU
      refine ⟨(q : ℝ) + ε / 2, hball ?_, fun heq : (q : ℝ) + ε / 2 = (q : ℝ) ↦ by linarith⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    · exact ⟨x, hxU, hxq⟩
  obtain ⟨r, hr⟩ := hdense.nonempty
  obtain ⟨q, rfl⟩ : r ∈ Set.range ((↑) : ℚ → ℝ) := huniv.symm ▸ Set.mem_univ r
  exact Set.mem_iInter.mp hr q rfl

/-- Concrete realization on the locally compact, uncountable Polish metric space `ℝ`: `0 : ℝ` is an
accumulation point of `Set.univ`, and the dense, non-closed subset `Set.range ((↑) : ℚ → ℝ)` is
simultaneously realized as `ramseyPairsFun.limitPoints y` and `ramseyIdeal.limitPoints y` for a
single sequence `y : NatPair → ℝ`, witnessing both non-closedness of `ramseyPairsFun.limitPoints y`
and `ramseyPairsFun.limitPoints y ≠ ramseyPairsFun.clusterPoints y`. -/
theorem exists_real_ramseyLimitPoints_eq_ratCast_range :
    AccPt (0 : ℝ) (Filter.principal Set.univ) ∧
      ¬ IsClosed (Set.range ((↑) : ℚ → ℝ)) ∧
      ∃ y : NatPair → ℝ,
        Set.range ((↑) : ℚ → ℝ) = ramseyPairsFun.limitPoints y ∧
          Set.range ((↑) : ℚ → ℝ) = ramseyIdeal.limitPoints y ∧
          ¬ IsClosed (ramseyPairsFun.limitPoints y) ∧
          ramseyPairsFun.limitPoints y ≠ ramseyPairsFun.clusterPoints y := by
  have hC : MeasureTheory.AnalyticSet (Set.range ((↑) : ℚ → ℝ)) :=
    (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.analyticSet
  have hne : (Set.range ((↑) : ℚ → ℝ)).Nonempty := ⟨0, 0, Rat.cast_zero⟩
  obtain ⟨y, hy_r, hy_I⟩ := exists_ramseyLimitPoints_eq_of_analyticSet hC hne
  have hnot_cl : ¬ IsClosed (ramseyPairsFun.limitPoints y) :=
    hy_r ▸ not_isClosed_range_ratCast_real
  have hne_cl : ramseyPairsFun.limitPoints y ≠ ramseyPairsFun.clusterPoints y := fun heq ↦
    hnot_cl (heq ▸ ramseyPairsFun.isClosed_clusterPoints y)
  exact ⟨accPt_zero_real_univ, not_isClosed_range_ratCast_real, y, hy_r, hy_I, hnot_cl, hne_cl⟩

end RealBenchmark

end Papers.arxiv_2601_12187
