module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, "Extensions of Hindman's
   theorem via finite colorings of topological groups", arXiv:2608.31088,
   https://arxiv.org/abs/2608.31088. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.RemotePoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_31088.RemoteUltrafilters

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.Baire.Perfect

/-!
# Remote Points, Polish Left Topological Groups, and Meager Ideals

This module formalizes the compact-plus-nowhere-dense ideal `\mathrm{NC}(X)`, the remote-point
machinery on Stone--Čech compactifications, the partition theorem for locally compact Polish left
topological groups and its Euclidean positive-rational corollary, and the meager and
compact-plus-meager ideal results from Serhii Bardyla, *Extensions of Hindman's theorem via finite
colorings of topological groups* (`arXiv:2608.31088`), under standard Lean axioms:

1. **The compact-plus-nowhere-dense ideal `\mathrm{NC}(X)`**:
   - `ncIdeal`, properness on non-compact Hausdorff spaces (`ncIdeal_isProper`), left-invariance on
     left topological groups (`isLeftInvariant_ncIdeal`, `isAddLeftInvariant_ncIdeal`),
     non-near-maximality on non-compact Polish spaces (`not_isNearMaximal_ncIdeal`), and
     exhaustiveness on locally compact $\sigma$-compact spaces (`isExhaustive_ncIdeal`).
2. **Remote points and non-`\mathrm{NC}`-compactness**:
   - Dow's remote-point existence theorem (`dow_hasRemotePoint`), $R$-filters (`IsRFilter`),
     family ultrafilters and closed-open-zero-cozero ultrafilters
     (`TopologicalSpace.IsFamilyUltrafilter`,
     `TopologicalSpace.IsClosedOpenZeroCozeroUltrafilter`), the Bardyla--Šupina characterization
     (`bardyla_supina_hasRemotePoint_iff`), and non-`\mathrm{NC}(Y)`-compactness of dense subsets
     of open sets whose closure admits a remote point
     (`not_isJCompact_ncIdeal_of_dense_of_hasRemotePoint`).
3. **Locally compact Polish left topological groups and `\mathbb{Q}_+^n \subseteq \mathbb{R}^n`**:
   - `exists_open_ncIdeal_monochromatic_finiteProducts` and
     `exists_open_ncIdeal_monochromatic_finiteSums`, together with
     `euclideanPosRatSubsemigroup`, `isAddNicelyExhaustive_ncIdeal_euclideanPosRat`, and
     `exists_open_ncIdeal_monochromatic_finiteSums_euclideanPosRat`.
4. **Meager and compact-plus-meager ideals**:
   - `meagreIdeal`, `meagreIdeal_isProper`, `isJCompactSpace_of_dense_isMeagre`, `mcIdeal`,
     `mcIdeal_isProper`, and `exists_open_mcIdeal_monochromatic_finiteSums_euclidean`, plus the
     joint intended-domain witness `exists_nontrivial_polishGroups_witness`.

## Main declarations

- `Papers.arxiv_2608_31088.ncIdeal`, `Papers.arxiv_2608_31088.ncIdeal_isProper`,
  `Papers.arxiv_2608_31088.isLeftInvariant_ncIdeal`,
  `Papers.arxiv_2608_31088.isAddLeftInvariant_ncIdeal`,
  `Papers.arxiv_2608_31088.not_isNearMaximal_ncIdeal`,
  `Papers.arxiv_2608_31088.isExhaustive_ncIdeal`.
- `Papers.arxiv_2608_31088.dow_hasRemotePoint`, `Papers.arxiv_2608_31088.IsRFilter`,
  `Papers.arxiv_2608_31088.isFamilyUltrafilter_iff_isRFilter`,
  `Papers.arxiv_2608_31088.bardyla_supina_hasRemotePoint_iff`,
  `Papers.arxiv_2608_31088.not_isJCompact_ncIdeal_of_dense_of_hasRemotePoint`.
- `Papers.arxiv_2608_31088.isOpen_subset_closure_iff_subset_closure_inter`,
  `Papers.arxiv_2608_31088.exists_open_ncIdeal_monochromatic_finiteProducts`,
  `Papers.arxiv_2608_31088.exists_open_ncIdeal_monochromatic_finiteSums`,
  `Papers.arxiv_2608_31088.euclideanPosRatSubsemigroup`,
  `Papers.arxiv_2608_31088.isAddNicelyExhaustive_ncIdeal_euclideanPosRat`,
  `Papers.arxiv_2608_31088.exists_open_ncIdeal_monochromatic_finiteSums_euclideanPosRat`.
- `Papers.arxiv_2608_31088.meagreIdeal`, `Papers.arxiv_2608_31088.meagreIdeal_isProper`,
  `Papers.arxiv_2608_31088.isJCompactSpace_of_dense_isMeagre`,
  `Papers.arxiv_2608_31088.mcIdeal`, `Papers.arxiv_2608_31088.mcIdeal_isProper`,
  `Papers.arxiv_2608_31088.exists_open_mcIdeal_monochromatic_finiteSums_euclidean`,
  `Papers.arxiv_2608_31088.exists_nontrivial_polishGroups_witness`.

## Source correspondence

- `main__4_.tex`, Section 1 (`ncIdeal` on lines 231--233,
  `\label{appl}` on lines 240--252, and `\label{NC}` on lines 254--268), Section 3 (`\label{dow}`,
  `IsRFilter` / `TopologicalSpace.IsFamilyUltrafilter` /
  `TopologicalSpace.IsClosedOpenZeroCozeroUltrafilter`, and the
  proof of `\label{appl}` on lines 485--602), and Section 4 (lines 612--640).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_31088

universe u

open Filter Set Topology
open scoped Cardinal Topology

/-! ### 1. The Compact-Plus-Nowhere-Dense Ideal `\mathrm{NC}(X)` -/

section NCIdeal

/-- The order ideal `\mathrm{NC}(X)` of subsets of a topological space `X` contained in the union
of a compact set and a nowhere dense set. -/
def ncIdeal (X : Type*) [TopologicalSpace X] : Order.Ideal (Set X) where
  carrier := {A : Set X | ∃ K N : Set X, IsCompact K ∧ IsNowhereDense N ∧ A ⊆ K ∪ N}
  nonempty' := ⟨∅, ∅, ∅, isCompact_empty, isNowhereDense_empty, Set.empty_subset _⟩
  directed' := by
    rintro A ⟨K₁, N₁, hK₁, hN₁, hA⟩ B ⟨K₂, N₂, hK₂, hN₂, hB⟩
    refine ⟨A ∪ B, ⟨K₁ ∪ K₂, N₁ ∪ N₂, hK₁.union hK₂, hN₁.union hN₂, ?_⟩,
      Set.subset_union_left, Set.subset_union_right⟩
    rintro x (hxA | hxB)
    · rcases hA hxA with hxK | hxN
      · exact Or.inl (Or.inl hxK)
      · exact Or.inr (Or.inl hxN)
    · rcases hB hxB with hxK | hxN
      · exact Or.inl (Or.inr hxK)
      · exact Or.inr (Or.inr hxN)
  lower' := fun _ _ hAB ⟨K, N, hK, hN, hB⟩ ↦ ⟨K, N, hK, hN, hAB.trans hB⟩

/-- Definitional unfolding of the carrier of `ncIdeal X`. -/
theorem ncIdeal_def (X : Type*) [TopologicalSpace X] :
    (ncIdeal X : Set (Set X)) =
      {A : Set X | ∃ K N : Set X, IsCompact K ∧ IsNowhereDense N ∧ A ⊆ K ∪ N} := by
  rfl

/-- Membership characterization for `ncIdeal X`. -/
@[simp, grind =]
theorem mem_ncIdeal_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ ncIdeal X ↔ ∃ K N : Set X, IsCompact K ∧ IsNowhereDense N ∧ A ⊆ K ∪ N := by
  rfl

/-- Every compact subset belongs to `ncIdeal X`. -/
theorem mem_ncIdeal_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) :
    K ∈ ncIdeal X :=
  ⟨K, ∅, hK, isNowhereDense_empty, Set.subset_union_left⟩

/-- Every nowhere dense subset belongs to `ncIdeal X`. -/
theorem mem_ncIdeal_of_isNowhereDense {X : Type*} [TopologicalSpace X] {N : Set X}
    (hN : IsNowhereDense N) : N ∈ ncIdeal X :=
  ⟨∅, N, isCompact_empty, hN, Set.subset_union_right⟩

/-- On any non-compact Hausdorff space `X`, `ncIdeal X` is a proper ideal (`Set.univ ∉ ncIdeal X`).
-/
theorem ncIdeal_isProper {X : Type*} [TopologicalSpace X] [T2Space X] (hnc : ¬ CompactSpace X) :
    (ncIdeal X).IsProper := by
  rw [Order.Ideal.isProper_iff_top_notMem]
  rintro ⟨K, N, hK, hN, huniv⟩
  have hKc_ne : Kᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact hnc (isCompact_univ_iff.mp (hempty ▸ hK))
  have hKc_sub : Kᶜ ⊆ interior (closure N) := by
    refine interior_maximal ?_ hK.isClosed.isOpen_compl
    intro x hxK
    rcases huniv (Set.mem_univ x) with hxK' | hxN
    · exact False.elim (hxK hxK')
    · exact subset_closure hxN
  rw [hN] at hKc_sub
  obtain ⟨x, hx⟩ := hKc_ne
  exact hKc_sub hx

/-- On any left topological group `G` (`[ContinuousConstSMul G G]`), `ncIdeal G` is left-invariant
under left shifts. -/
@[to_additive isAddLeftInvariant_ncIdeal
  /-- On any left topological additive group `G` (`[ContinuousConstVAdd G G]`), `ncIdeal G` is
  additively left-invariant under left translations. -/]
theorem isLeftInvariant_ncIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] : IsLeftInvariant (ncIdeal G) := by
  rw [isLeftInvariant_iff]
  rintro A ⟨K, N, hK, hN, hA⟩ x
  let e : G ≃ₜ G := leftMulHomeomorph x
  have heq : (x * ·) '' A = e '' A := by
    ext y
    simp [e]
  rw [heq]
  refine ⟨e '' K, e '' N, hK.image e.continuous, e.isInducing.isNowhereDense_image hN, ?_⟩
  exact (Set.image_mono hA).trans (Set.image_union e K N).le

private lemma exists_seq_no_tendsto_of_polish {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (hnc : ¬ CompactSpace X) :
    ∃ a : ℕ → X, Function.Injective a ∧
      ∀ (l : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (a ∘ φ) atTop (𝓝 l) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hnot_seq : ¬ SeqCompactSpace X := fun _ ↦ hnc LindelofSpace.compactSpace
  rw [seqCompactSpace_iff, IsSeqCompact] at hnot_seq
  push Not at hnot_seq
  obtain ⟨y, -, hy⟩ := hnot_seq
  have hfin_fiber : ∀ z : X, {k : ℕ | y k = z}.Finite := fun z ↦ by
    by_contra hinf
    have hgt : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ y k = z := fun m ↦ by
      by_contra hnone
      push Not at hnone
      exact hinf ((Set.finite_Iic m).subset fun k hk ↦ le_of_not_gt fun hlt ↦ hnone k hlt hk)
    let φ : ℕ → ℕ := Nat.rec (hgt 0).choose fun _ prev ↦ (hgt prev).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hgt (φ n)).choose_spec.1
    have hφ_const : y ∘ φ = fun _ ↦ z := funext fun n ↦ by
      cases n with
      | zero => exact (hgt 0).choose_spec.2
      | succ n => exact (hgt (φ n)).choose_spec.2
    refine hy z (Set.mem_univ z) φ hφ_mono ?_
    rw [hφ_const]
    exact tendsto_const_nhds
  have hstep : ∀ (n : ℕ) (prev : Fin n → ℕ),
      ∃ k : ℕ, (∀ i : Fin n, prev i < k) ∧ (∀ i : Fin n, y k ≠ y (prev i)) := by
    intro n prev
    let S : Set ℕ := ⋃ i : Fin n, {k : ℕ | y k = y (prev i)}
    have hSfin : S.Finite := Set.finite_iUnion fun i ↦ hfin_fiber (y (prev i))
    let m₁ : ℕ := Finset.univ.sup prev + 1
    have hm₁ : ∀ i : Fin n, prev i < m₁ := fun i ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := prev) (Finset.mem_univ i))
    have hex : ∃ k : ℕ, m₁ ≤ k ∧ k ∉ S := by
      by_contra hnone
      push Not at hnone
      exact (Set.Ici_infinite m₁).not_finite (hSfin.subset fun k hk ↦ hnone k hk)
    obtain ⟨k, hk1, hk2⟩ := hex
    exact ⟨k, fun i ↦ lt_of_lt_of_le (hm₁ i) hk1, fun i heq ↦ hk2 (Set.mem_iUnion.mpr ⟨i, heq⟩)⟩
  let prefixSeq : ∀ n : ℕ, Fin n → ℕ :=
    Nat.rec Fin.elim0 fun n prev ↦ Fin.snoc prev (hstep n prev).choose
  let build : ℕ → ℕ := fun n ↦ prefixSeq (n + 1) (Fin.last n)
  have hprefix_eq : ∀ (n m : ℕ) (hm : m < n), prefixSeq n ⟨m, hm⟩ = build m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · have hcast : (⟨m, hm⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
        rw [hcast]
        dsimp only [prefixSeq]
        rw [Fin.snoc_castSucc]
        exact ih m hlt
      · rfl
  have hbuild_spec : ∀ n : ℕ,
      (∀ m < n, build m < build n) ∧ (∀ m < n, y (build n) ≠ y (build m)) := fun n ↦ by
    have hfind := (hstep n (prefixSeq n)).choose_spec
    have hlast : build n = (hstep n (prefixSeq n)).choose := by
      dsimp only [build, prefixSeq]
      exact Fin.snoc_last _ _
    rw [hlast]
    exact ⟨fun m hm ↦ hprefix_eq n m hm ▸ hfind.1 ⟨m, hm⟩,
      fun m hm ↦ hprefix_eq n m hm ▸ hfind.2 ⟨m, hm⟩⟩
  have hmono : StrictMono build :=
    strictMono_nat_of_lt_succ fun n ↦ (hbuild_spec (n + 1)).1 n (Nat.lt_succ_self n)
  refine ⟨y ∘ build, fun i j hij ↦ ?_,
    fun l φ hφ ht ↦ hy l (Set.mem_univ l) (build ∘ φ) (hmono.comp hφ) ht⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim ((hbuild_spec j).2 i hlt hij.symm)
  · rfl
  · exact False.elim ((hbuild_spec i).2 j hgt hij)

private lemma open_notMem_ncIdeal_of_range_subset {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] {b : ℕ → X}
    (hb_not : ∀ (l : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (b ∘ φ) atTop (𝓝 l))
    {W : Set X} (hW : IsOpen W) (hbW : Set.range b ⊆ W) :
    W ∉ ncIdeal X := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  rintro ⟨K, N, hK, hN, hWK⟩
  have hfinK : {n : ℕ | b n ∈ K}.Finite := by
    by_contra hinf
    have hgt : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ b k ∈ K := fun m ↦ by
      by_contra hnone
      push Not at hnone
      exact hinf ((Set.finite_Iic m).subset fun k hk ↦ le_of_not_gt fun hlt ↦ hnone k hlt hk)
    let φ : ℕ → ℕ := Nat.rec (hgt 0).choose fun _ prev ↦ (hgt prev).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hgt (φ n)).choose_spec.1
    have hφ_mem : ∀ n, b (φ n) ∈ K := fun n ↦ by
      cases n with
      | zero => exact (hgt 0).choose_spec.2
      | succ n => exact (hgt (φ n)).choose_spec.2
    obtain ⟨l, -, ψ, hψ_mono, htend⟩ := hK.isSeqCompact hφ_mem
    exact hb_not l (φ ∘ ψ) (hφ_mono.comp hψ_mono) htend
  have hex_out : ∃ n : ℕ, b n ∉ K := by
    by_contra h_all
    push Not at h_all
    exact Set.infinite_univ.not_finite (hfinK.subset fun n _ ↦ h_all n)
  obtain ⟨n₀, hn₀K⟩ := hex_out
  have hWK_open : IsOpen (W \ K) := hW.sdiff hK.isClosed
  have hWK_sub : W \ K ⊆ interior (closure N) := by
    refine interior_maximal ?_ hWK_open
    rintro x ⟨hxW, hxK⟩
    rcases hWK hxW with hxK' | hxN
    · exact False.elim (hxK hxK')
    · exact subset_closure hxN
  rw [hN] at hWK_sub
  exact hWK_sub ⟨hbW ⟨n₀, rfl⟩, hn₀K⟩

/-- On any non-compact Polish space `X`, `ncIdeal X` is not near-maximal. -/
theorem not_isNearMaximal_ncIdeal {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (hnc : ¬ CompactSpace X) : ¬ IsNearMaximal (ncIdeal X) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨a, ha_inj, ha_not⟩ := exists_seq_no_tendsto_of_polish hnc
  let a₀ : ℕ → X := fun n ↦ a (2 * n)
  let a₁ : ℕ → X := fun n ↦ a (2 * n + 1)
  have heven_mono : StrictMono (fun n : ℕ ↦ 2 * n) := fun i j hij ↦ by
    dsimp only
    omega
  have hodd_mono : StrictMono (fun n : ℕ ↦ 2 * n + 1) := fun i j hij ↦ by
    dsimp only
    omega
  have ha₀_not : ∀ (l : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (a₀ ∘ φ) atTop (𝓝 l) :=
    fun l φ hφ ht ↦ ha_not l ((fun n ↦ 2 * n) ∘ φ) (heven_mono.comp hφ) ht
  have ha₁_not : ∀ (l : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (a₁ ∘ φ) atTop (𝓝 l) :=
    fun l φ hφ ht ↦ ha_not l ((fun n ↦ 2 * n + 1) ∘ φ) (hodd_mono.comp hφ) ht
  let A₀ : Set X := Set.range a₀
  let A₁ : Set X := Set.range a₁
  have hA₀_closed : IsClosed A₀ := isClosed_range_of_not_tendsto ha₀_not
  have hA₁_closed : IsClosed A₁ := isClosed_range_of_not_tendsto ha₁_not
  have hdisj_A : Disjoint A₀ A₁ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have heq : 2 * m + 1 = 2 * n := ha_inj hm
    omega
  obtain ⟨W₀, hW₀_open, hA₀_W₀, hclW₀_sub⟩ :=
    normal_exists_closure_subset hA₀_closed hA₁_closed.isOpen_compl hdisj_A.subset_compl_right
  have hA₁_sub_compl : A₁ ⊆ (closure W₀)ᶜ := Set.subset_compl_comm.mp hclW₀_sub
  obtain ⟨W₁, hW₁_open, hA₁_W₁, hclW₁_sub⟩ :=
    normal_exists_closure_subset hA₁_closed isClosed_closure.isOpen_compl hA₁_sub_compl
  have hW₀_notMem : W₀ ∉ ncIdeal X :=
    open_notMem_ncIdeal_of_range_subset ha₀_not hW₀_open hA₀_W₀
  have hW₁_notMem : W₁ ∉ ncIdeal X :=
    open_notMem_ncIdeal_of_range_subset ha₁_not hW₁_open hA₁_W₁
  rw [isNearMaximal_iff]
  rintro ⟨u, hu⟩
  rcases Ultrafilter.mem_or_compl_mem u W₀ with hW₀u | hW₀cu
  · have hmem : (closure W₀)ᶜ ∈ ncIdeal X := hu W₀ hW₀u
    have hW₁_sub : W₁ ⊆ (closure W₀)ᶜ := subset_closure.trans hclW₁_sub
    exact hW₁_notMem ((ncIdeal X).lower hW₁_sub hmem)
  · have hmem : (closure (W₀ᶜ))ᶜ ∈ ncIdeal X := hu W₀ᶜ hW₀cu
    rw [hW₀_open.isClosed_compl.closure_eq, compl_compl] at hmem
    exact hW₀_notMem hmem

/-- On any locally compact $\sigma$-compact space `X`, `ncIdeal X` is exhaustive. -/
theorem isExhaustive_ncIdeal {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] : IsExhaustive (ncIdeal X) := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  refine isExhaustive_iff.mpr ⟨fun n ↦ interior (K n), fun n ↦ ?_, ?_, ?_⟩
  · exact ⟨(ncIdeal X).lower interior_subset (mem_ncIdeal_of_isCompact (K.isCompact n)),
      isOpen_interior⟩
  · intro m n hmn
    exact interior_mono (K.subset hmn)
  · refine Set.iUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n + 1, K.subset_interior_succ n hn⟩

end NCIdeal

/-! ### 2. Remote Points, $R$-Ultrafilters, and Non-`\mathrm{NC}`-Compactness -/

section RemotePoints

/-- **Dow's Theorem**: every non-compact separable metrizable space admits a remote point in its
Stone--Čech remainder. -/
theorem dow_hasRemotePoint {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.MetrizableSpace X] (hnc : ¬ CompactSpace X) :
    TopologicalSpace.HasRemotePoint X :=
  TopologicalSpace.hasRemotePoint_of_separableSpace_of_metrizableSpace hnc

/-- A proper filter `F` on `X` is an *`R`-filter* for a property `R : Set (Set X)` if `F` admits a
filter base consisting of sets in `R`. -/
def IsRFilter {X : Type*} (F : Filter X) (R : Set (Set X)) : Prop :=
  F.NeBot ∧ TopologicalSpace.HasSetBase F R

/-- Definitional unfolding of `IsRFilter`. -/
theorem isRFilter_def {X : Type*} (F : Filter X) (R : Set (Set X)) :
    IsRFilter F R = (F.NeBot ∧ TopologicalSpace.HasSetBase F R) := by
  rfl

/-- Characterization of `IsRFilter`. -/
@[simp, grind =]
theorem isRFilter_iff {X : Type*} {F : Filter X} {R : Set (Set X)} :
    IsRFilter F R ↔ F.NeBot ∧ TopologicalSpace.HasSetBase F R := by
  rfl

/-- Characterization of `TopologicalSpace.IsFamilyUltrafilter` in terms of `IsRFilter`. -/
theorem isFamilyUltrafilter_iff_isRFilter {X : Type*} {F : Filter X} {R : Set (Set X)} :
    TopologicalSpace.IsFamilyUltrafilter F R ↔
      IsRFilter F R ∧ ∀ A ∈ R, A ∈ F ∨ Aᶜ ∈ F := by
  rw [TopologicalSpace.isFamilyUltrafilter_iff, isRFilter_iff, and_assoc]

/-- **Bardyla--Šupina Theorem**: a Tychonoff space `X` has a remote point if and only if `X`
admits a closed-open-zero-cozero ultrafilter with no accumulation (cluster) points in `X`. -/
theorem bardyla_supina_hasRemotePoint_iff {X : Type*} [TopologicalSpace X] [T35Space X] :
    TopologicalSpace.HasRemotePoint X ↔
      ∃ F : Filter X,
        TopologicalSpace.IsClosedOpenZeroCozeroUltrafilter F ∧ ∀ x : X, ¬ ClusterPt x F :=
  TopologicalSpace.hasRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter

private lemma isNowhereDense_preimage_closure_of_isOpen {Y : Type*} [TopologicalSpace Y]
    {Q N : Set Y} (hQ : IsOpen Q) (hN : IsNowhereDense N) :
    IsNowhereDense ((Subtype.val : ↥(closure Q) → Y) ⁻¹' N) := by
  let X := ↥(closure Q)
  let N' : Set X := (Subtype.val : X → Y) ⁻¹' N
  change interior (closure N') = ∅
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := closure N'))
  have hWQ_sub : W ∩ Q ⊆ interior (closure N) := by
    refine interior_maximal ?_ (hW_open.inter hQ)
    rintro y ⟨hyW, hyQ⟩
    have hyX : (⟨y, subset_closure hyQ⟩ : X) ∈ interior (closure N') := by
      rw [← hW_eq]
      exact hyW
    have hy_clN' : (⟨y, subset_closure hyQ⟩ : X) ∈ closure N' := interior_subset hyX
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hy_clN'
    exact closure_mono (Set.image_preimage_subset Subtype.val N) hy_clN'
  rw [hN, Set.subset_empty_iff] at hWQ_sub
  have hdisj_Q : Disjoint W Q := Set.disjoint_iff_inter_eq_empty.mpr hWQ_sub
  have hdisj_clQ : Disjoint W (closure Q) := hdisj_Q.closure_right hW_open
  rw [← hW_eq]
  ext x
  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  exact fun hxW ↦ Set.disjoint_left.mp hdisj_clQ hxW x.2

private lemma preimage_mem_ncIdeal_closure_of_isOpen {Y : Type*} [TopologicalSpace Y]
    {Q A : Set Y} (hQ : IsOpen Q) (hA : A ∈ ncIdeal Y) :
    (Subtype.val : ↥(closure Q) → Y) ⁻¹' A ∈ ncIdeal ↥(closure Q) := by
  obtain ⟨K, N, hK, hN, hAKN⟩ := mem_ncIdeal_iff.mp hA
  let X := ↥(closure Q)
  let K' : Set X := (Subtype.val : X → Y) ⁻¹' K
  let N' : Set X := (Subtype.val : X → Y) ⁻¹' N
  have hK'_comp : IsCompact K' := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : X → Y) '' K' = K ∩ closure Q := by
      ext y
      exact ⟨fun ⟨x, hxK, hxy⟩ ↦ hxy ▸ ⟨hxK, x.2⟩,
        fun ⟨hyK, hyQ⟩ ↦ ⟨⟨y, hyQ⟩, hyK, rfl⟩⟩
    rw [himg]
    exact hK.inter_right isClosed_closure
  exact ⟨K', N', hK'_comp, isNowhereDense_preimage_closure_of_isOpen hQ hN,
    Set.preimage_mono hAKN⟩

/-- If `Q` is an open subset of a space `Y` such that `closure Q` has a remote point, then every
dense subset `D ⊆ Q` (`Q ⊆ closure D`) fails to be `ncIdeal Y`-compact in `Y`. -/
theorem not_isJCompact_ncIdeal_of_dense_of_hasRemotePoint {Y : Type*} [TopologicalSpace Y]
    {Q D : Set Y} (hQ : IsOpen Q) (hrem : TopologicalSpace.HasRemotePoint ↥(closure Q))
    (hDQ : D ⊆ Q) (hdense : Q ⊆ closure D) : ¬ IsJCompact (ncIdeal Y) D := by
  classical
  let X := ↥(closure Q)
  have _ : T35Space X := hrem.t35Space
  obtain ⟨F, hF, hfree⟩ := bardyla_supina_hasRemotePoint_iff.mp hrem
  have _ : F.NeBot := hF.neBot
  let D' : Set X := (Subtype.val : X → Y) ⁻¹' D
  have hcl_eq : closure Q = closure D :=
    Subset.antisymm (closure_minimal hdense isClosed_closure)
      (closure_minimal (hDQ.trans subset_closure) isClosed_closure)
  have himg_D' : (Subtype.val : X → Y) '' D' = D := by
    ext y
    exact ⟨fun ⟨_, hyD, hxy⟩ ↦ hxy ▸ hyD,
      fun hyD ↦ ⟨⟨y, subset_closure (hDQ hyD)⟩, hyD, rfl⟩⟩
  have hD'_dense : Dense D' := fun x ↦ by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg_D']
    change x.1 ∈ closure D
    rw [← hcl_eq]
    exact x.2
  have hV_nd : ∀ {N : Set X}, IsNowhereDense N →
      ∃ V : Set X, IsOpen V ∧ N ⊆ V ∧ Vᶜ ∈ F := by
    intro N hN
    have hcompl_open : IsOpen (closure N)ᶜ := isClosed_closure.isOpen_compl
    have hcompl_dense : Dense (closure N)ᶜ :=
      (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, hN.closure⟩).2
    have hcompl_F : (closure N)ᶜ ∈ F := hF.mem_of_dense_isOpen hcompl_open hcompl_dense
    obtain ⟨C, hC_closed, hCF, hC_sub⟩ :=
      hF.closed_ultrafilter.hasSetBase.exists_mem_subset hcompl_F
    refine ⟨Cᶜ, hC_closed.isOpen_compl, subset_closure.trans (Set.subset_compl_comm.mp hC_sub), ?_⟩
    simpa only [compl_compl] using hCF
  have hU_comp : ∀ {K : Set X}, IsCompact K →
      ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Uᶜ ∈ F := by
    intro K hK
    have hK_notF : K ∉ F := fun hKF ↦ by
      obtain ⟨x, -, hx⟩ := hK.exists_clusterPt (Filter.le_principal_iff.mpr hKF)
      exact hfree x hx
    have hKc_F : Kᶜ ∈ F :=
      (hF.closed_ultrafilter.mem_or_compl_mem hK.isClosed).resolve_left hK_notF
    obtain ⟨C, hC_closed, hCF, hC_sub⟩ :=
      hF.closed_ultrafilter.hasSetBase.exists_mem_subset hKc_F
    refine ⟨Cᶜ, hC_closed.isOpen_compl, Set.subset_compl_comm.mp hC_sub, ?_⟩
    simpa only [compl_compl] using hCF
  have hφ_ex : ∀ B : ncIdeal X, ∃ W : Set X, IsOpen W ∧ (B : Set X) ⊆ W ∧ Wᶜ ∈ F := by
    intro B
    obtain ⟨K, N, hK, hN, hB⟩ := mem_ncIdeal_iff.mp B.2
    obtain ⟨U, hUo, hKU, hUcF⟩ := hU_comp hK
    obtain ⟨V, hVo, hNV, hVcF⟩ := hV_nd hN
    refine ⟨U ∪ V, hUo.union hVo, hB.trans (Set.union_subset_union hKU hNV), ?_⟩
    rw [Set.compl_union]
    exact Filter.inter_mem hUcF hVcF
  choose φ hφ_open hφ_sub hφ_compl using hφ_ex
  have hφ_uncov : ∀ 𝒜 : Finset (ncIdeal X), ∃ x ∈ D', x ∉ ⋃ B ∈ 𝒜, φ B := by
    intro 𝒜
    have hinter_F : (⋂ B ∈ 𝒜, (φ B)ᶜ) ∈ F :=
      (Filter.biInter_finset_mem 𝒜).mpr fun B _ ↦ hφ_compl B
    obtain ⟨O, hOo, hOF, hO_sub⟩ := hF.open_ultrafilter.hasSetBase.exists_mem_subset hinter_F
    obtain ⟨z, hzO, hzD'⟩ := hD'_dense.inter_open_nonempty O hOo (F.nonempty_of_mem hOF)
    refine ⟨z, hzD', fun hcov ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hcov with ⟨B, hB𝒜, hzφ⟩
    exact Set.mem_iInter₂.mp (hO_sub hzO) B hB𝒜 hzφ
  have _hX_not_comp : ¬ IsJCompact (ncIdeal X) D' := fun hcomp ↦ by
    rw [isJCompact_def] at hcomp
    obtain ⟨𝒜, h𝒜⟩ := hcomp φ hφ_open hφ_sub
    obtain ⟨z, hzD', hz_not⟩ := hφ_uncov 𝒜
    exact hz_not (h𝒜 hzD')
  let res : ncIdeal Y → ncIdeal X := fun A ↦
    ⟨(Subtype.val : X → Y) ⁻¹' A.1, preimage_mem_ncIdeal_closure_of_isOpen hQ A.2⟩
  let ψ : ncIdeal Y → Set Y := fun A ↦
    (Subtype.val : X → Y) '' φ (res A) ∪ (closure Q)ᶜ
  have hψ_open : ∀ A : ncIdeal Y, IsOpen (ψ A) := fun A ↦ by
    obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp (hφ_open (res A))
    have heq : ψ A = W ∪ (closure Q)ᶜ := by
      ext y
      simp only [ψ, ← hW_eq, Set.mem_union, Set.mem_image, Set.mem_preimage, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_compl_iff]
      by_cases hy : y ∈ closure Q
      · simp [hy]
      · simp [hy]
    rw [heq]
    exact hWo.union isClosed_closure.isOpen_compl
  have hψ_sub : ∀ A : ncIdeal Y, (A : Set Y) ⊆ ψ A := fun A y hyA ↦ by
    by_cases hy : y ∈ closure Q
    · exact Or.inl ⟨⟨y, hy⟩, hφ_sub (res A) hyA, rfl⟩
    · exact Or.inr hy
  intro hY_comp
  rw [isJCompact_def] at hY_comp
  obtain ⟨𝒜, h𝒜_cov⟩ := hY_comp ψ hψ_open hψ_sub
  obtain ⟨z, hzD', hz_not⟩ := hφ_uncov (𝒜.image res)
  have hzD : z.1 ∈ D := hzD'
  rcases Set.mem_iUnion₂.mp (h𝒜_cov hzD) with ⟨A, hA𝒜, hzψ⟩
  rcases hzψ with ⟨w, hwφ, hw_eq⟩ | hz_ncl
  · have hwz : w = z := Subtype.ext hw_eq
    subst hwz
    exact hz_not (Set.mem_iUnion₂.mpr ⟨res A, Finset.mem_image_of_mem res hA𝒜, hwφ⟩)
  · exact hz_ncl z.2

end RemotePoints

/-! ### 3. Locally Compact Polish Left Topological Groups and `\mathbb{Q}_+^n` -/

section PolishGroupTheorem

/-- In any topological space, a set `E` is dense in an open set `Q` (`Q ⊆ closure E`) if and only
if `E ∩ Q` is dense in `Q` (`Q ⊆ closure (E ∩ Q)`). -/
theorem isOpen_subset_closure_iff_subset_closure_inter {X : Type*} [TopologicalSpace X]
    {Q E : Set X} (hQ : IsOpen Q) :
    Q ⊆ closure E ↔ Q ⊆ closure (E ∩ Q) := by
  refine ⟨fun h x hxQ ↦ mem_closure_iff.mpr fun U hUo hxU ↦ ?_,
    fun h ↦ h.trans (closure_mono Set.inter_subset_left)⟩
  obtain ⟨y, ⟨hyU, hyQ⟩, hyE⟩ := mem_closure_iff.mp (h hxQ) (U ∩ Q) (hUo.inter hQ) ⟨hxU, hxQ⟩
  exact ⟨y, hyU, hyE, hyQ⟩

private lemma exists_open_noncompact_closure_of_notMem_ncIdeal {X : Type*} [TopologicalSpace X]
    {E : Set X} (hE : E ∉ ncIdeal X) :
    ∃ Q' : Set X, IsOpen Q' ∧ ¬ IsCompact (closure Q') ∧ Q' ⊆ closure (E ∩ Q') := by
  let Q' : Set X := interior (closure E)
  refine ⟨Q', isOpen_interior, fun hK ↦ hE ?_,
    (isOpen_subset_closure_iff_subset_closure_inter isOpen_interior).mp interior_subset⟩
  let N : Set X := closure E \ Q'
  have hN_closed : IsClosed N := isClosed_closure.sdiff isOpen_interior
  have hN_nd : IsNowhereDense N := by
    rw [IsClosed.isNowhereDense_iff hN_closed, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hx_sub : interior N ⊆ Q' :=
      interior_maximal (interior_subset.trans Set.sdiff_subset) isOpen_interior
    exact (interior_subset hx).2 (hx_sub hx)
  refine ⟨closure Q', N, hK, hN_nd, fun x hxE ↦ ?_⟩
  by_cases hxQ' : x ∈ Q'
  · exact Or.inl (subset_closure hxQ')
  · exact Or.inr ⟨subset_closure hxE, hxQ'⟩

@[to_additive countable_addSubsemigroup_closure]
private lemma countable_subsemigroup_closure {M : Type*} [Semigroup M] {D : Set M}
    (hD : D.Countable) : (Subsemigroup.closure D : Set M).Countable := by
  let W : ℕ → Set M := Nat.rec D fun _ prev ↦ prev ∪ Set.image2 (· * ·) prev prev
  have hW_cnt : ∀ n, (W n).Countable := fun n ↦ by
    induction n with
    | zero => exact hD
    | succ n ih => exact ih.union (ih.image2 ih _)
  have hW_mono : Monotone W := monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
  let U : Subsemigroup M :=
    { carrier := ⋃ n, W n
      mul_mem' := by
        intro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr ?_⟩
        exact Set.mem_image2_of_mem (hW_mono (le_max_left m n) hm)
          (hW_mono (le_max_right m n) hn) }
  have hle : Subsemigroup.closure D ≤ U :=
    Subsemigroup.closure_le.mpr (Set.subset_iUnion W 0)
  exact (Set.countable_iUnion hW_cnt).mono hle

/-- **Partition Theorem for Locally Compact Polish Left Topological Groups**: for any locally
compact Polish left topological group `G`, any `C ∈ ncIdeal G`, and any subsemigroup `S` dense in
an open subset `Q ⊆ G` with non-compact closure, there exists an open set `P ⊇ C` outside
`ncIdeal G` such that every finite coloring of `S \ P` admits a family `𝒜` of closed discrete
injective sequences in `S \ P` with monochromatic pairwise disjoint finite-product sets whose union
is dense in an open subset `Q'` with non-compact closure (and with each `finiteProducts a` closed
and discrete whenever `ncIdeal G` is nicely exhaustive with respect to `S`). -/
@[to_additive exists_open_ncIdeal_monochromatic_finiteSums
  /-- **Partition Theorem for Locally Compact Polish Left Topological Additive Groups**: for any
  locally compact Polish left topological additive group `G`, any `C ∈ ncIdeal G`, and any additive
  subsemigroup `S` dense in an open subset `Q ⊆ G` with non-compact closure, there exists an open
  set `P ⊇ C` outside `ncIdeal G` such that every finite coloring of `S \ P` admits a family `𝒜` of
  closed discrete injective sequences in `S \ P` with monochromatic pairwise disjoint finite-sum
  sets whose union is dense in an open subset `Q'` with non-compact closure (and with each
  `finiteSums a` closed and discrete whenever `ncIdeal G` is additively nicely exhaustive with
  respect to `S`). -/]
theorem exists_open_ncIdeal_monochromatic_finiteProducts {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousConstSMul G G] [LocallyCompactSpace G] [PolishSpace G]
    {C : Set G} (hC : C ∈ ncIdeal G) {S : Subsemigroup G}
    (hS : ∃ Q : Set G, IsOpen Q ∧ ¬ IsCompact (closure Q) ∧ Q ⊆ closure (S : Set G)) :
    ∃ P : Set G, IsOpen P ∧ C ⊆ P ∧ P ∉ ncIdeal G ∧
      ∀ {α : Type*} [Finite α] (c : ↑((S : Set G) \ P) → α),
        ∃ 𝒜 : Set (ℕ → G),
          (∀ a ∈ 𝒜, Function.Injective a ∧ Set.range a ⊆ (S : Set G) \ P ∧
            IsClosed (Set.range a) ∧ IsDiscrete (Set.range a)) ∧
          (∃ (hsub : ∀ a ∈ 𝒜, finiteProducts a ⊆ (S : Set G) \ P) (col : α),
            ∀ a (ha : a ∈ 𝒜) x (hx : x ∈ finiteProducts a),
              c ⟨x, hsub a ha hx⟩ = col) ∧
          𝒜.PairwiseDisjoint finiteProducts ∧
          (∃ Q' : Set G, IsOpen Q' ∧ ¬ IsCompact (closure Q') ∧
            Q' ⊆ closure ((⋃ a ∈ 𝒜, finiteProducts a) ∩ Q')) ∧
          (IsNicelyExhaustive (ncIdeal G) S →
            ∀ a ∈ 𝒜, IsClosed (finiteProducts a) ∧ IsDiscrete (finiteProducts a)) := by
  let _ : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  have _ : SecondCountableTopology G := UniformSpace.secondCountable_of_separable G
  obtain ⟨Q, hQ_open, hQ_ncomp, hQ_sub_clS⟩ := hS
  have hG_ncomp : ¬ CompactSpace G := fun _ ↦ hQ_ncomp isClosed_closure.isCompact
  have _ : Infinite G := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hG_ncomp Finite.compactSpace
  have hInv : IsLeftInvariant (ncIdeal G) := isLeftInvariant_ncIdeal
  have hExh : IsExhaustive (ncIdeal G) := isExhaustive_ncIdeal
  have hNotNM : ¬ IsNearMaximal (ncIdeal G) := not_isNearMaximal_ncIdeal hG_ncomp
  have hChi : ℵ₁ ≤ idealChi (ncIdeal G) := aleph_one_le_idealChi_of_isExhaustive hExh
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense (↥(S : Set G))
  let D : Set G := (Subtype.val : ↥(S : Set G) → G) '' D₀
  have hDS : D ⊆ (S : Set G) := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hD_cnt : D.Countable := hD₀_cnt.image Subtype.val
  have hS_sub_clD : (S : Set G) ⊆ closure D := fun s hs ↦ by
    have hmem : (⟨s, hs⟩ : ↥(S : Set G)) ∈ closure D₀ := hD₀_dense ⟨s, hs⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hmem
    exact hmem
  let S' : Subsemigroup G := Subsemigroup.closure D
  have hS'_le : S' ≤ S := Subsemigroup.closure_le.mpr hDS
  have hQ_sub_clS' : Q ⊆ closure (S' : Set G) :=
    hQ_sub_clS.trans (closure_minimal (hS_sub_clD.trans (closure_mono Subsemigroup.subset_closure))
      isClosed_closure)
  have hS'_cnt : Countable ↥S' := (countable_subsemigroup_closure hD_cnt).to_subtype
  have hS'_card : #S' < idealChi (ncIdeal G) :=
    Cardinal.mk_le_aleph0.trans_lt (Cardinal.aleph0_lt_aleph_one.trans_le hChi)
  have hclQ_ncomp : ¬ CompactSpace ↥(closure Q) := fun h ↦
    hQ_ncomp (isCompact_iff_compactSpace.mpr h)
  have hclQ_rem : TopologicalSpace.HasRemotePoint ↥(closure Q) := dow_hasRemotePoint hclQ_ncomp
  have hSQ_notJC : ¬ IsJCompact (ncIdeal G) ((S' : Set G) ∩ Q) :=
    not_isJCompact_ncIdeal_of_dense_of_hasRemotePoint hQ_open hclQ_rem Set.inter_subset_right
      ((isOpen_subset_closure_iff_subset_closure_inter hQ_open).mp hQ_sub_clS')
  have hS'_notJC : ¬ IsJCompact (ncIdeal G) (S' : Set G) :=
    fun h ↦ hSQ_notJC (h.mono Set.inter_subset_left)
  have hS'_notMem : (S' : Set G) ∉ ncIdeal G := fun hmem ↦ by
    refine hS'_notJC ?_
    rw [isJCompact_def]
    exact fun φ _ hsub ↦ ⟨{⟨(S' : Set G), hmem⟩}, fun x hx ↦
      Set.mem_iUnion₂.mpr ⟨⟨(S' : Set G), hmem⟩, Finset.mem_singleton_self _, hsub _ hx⟩⟩
  obtain ⟨P, hP_open, hCP, hP_notNM, hPart⟩ := exists_open_avoiding_monochromatic_finiteProducts
    hInv hExh hC hS'_notJC hS'_card
  refine ⟨P, hP_open, hCP, hP_notNM hNotNM, fun {α} _ c ↦ ?_⟩
  have hSP_sub : (S' : Set G) \ P ⊆ (S : Set G) \ P :=
    Set.sdiff_subset_sdiff hS'_le Subset.rfl
  let c' : ↑((S' : Set G) \ P) → α := fun x ↦ c ⟨x.1, hSP_sub x.2⟩
  obtain ⟨𝒜, h𝒜_seq, ⟨hsub', col, hcol⟩, h𝒜_disj, h𝒜_notJ, h𝒜_nice⟩ := hPart c'
  have hsub : ∀ a ∈ 𝒜, finiteProducts a ⊆ (S : Set G) \ P :=
    fun a ha ↦ (hsub' a ha).trans hSP_sub
  refine ⟨𝒜, fun a ha ↦ ?_, ⟨hsub, col, fun a ha x hx ↦ hcol a ha x hx⟩, h𝒜_disj,
    exists_open_noncompact_closure_of_notMem_ncIdeal h𝒜_notJ, fun hNice ↦ h𝒜_nice ?_⟩
  · obtain ⟨hinj, hrange, hcl, hdisc⟩ := h𝒜_seq a ha
    exact ⟨hinj, hrange.trans hSP_sub, hcl, hdisc⟩
  · obtain ⟨B, hBJ, hB_mono, hB_cov, hB_left⟩ := isNicelyExhaustive_iff.mp hNice
    refine isNicelyExhaustive_iff.mpr ⟨B, hBJ, hB_mono, hB_cov, fun i ↦ ⟨?_, ?_⟩⟩
    · by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hS'_notMem ((ncIdeal G).lower hempty (hBJ i).1)
    · rintro s hs x ⟨hxS', hxBi⟩
      exact ⟨S'.mul_mem hs hxS', ((hB_left i).2 s (hS'_le hs) x ⟨hS'_le hxS', hxBi⟩).2⟩

/-- The additive subsemigroup `\mathbb{Q}_+^n` of `EuclideanSpace ℝ (Fin n)` consisting of vectors
all of whose coordinates are strictly positive rational numbers. -/
def euclideanPosRatSubsemigroup (n : ℕ) : AddSubsemigroup (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ q : ℚ, 0 < q ∧ x i = (q : ℝ)}
  add_mem' := by
    intro x y hx hy i
    obtain ⟨q₁, hq₁_pos, hq₁⟩ := hx i
    obtain ⟨q₂, hq₂_pos, hq₂⟩ := hy i
    refine ⟨q₁ + q₂, add_pos hq₁_pos hq₂_pos, ?_⟩
    simp [hq₁, hq₂, Rat.cast_add]

/-- Definitional unfolding of the carrier of `euclideanPosRatSubsemigroup n`. -/
theorem euclideanPosRatSubsemigroup_def (n : ℕ) :
    (euclideanPosRatSubsemigroup n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ q : ℚ, 0 < q ∧ x i = (q : ℝ)} := by
  rfl

/-- Membership characterization for `euclideanPosRatSubsemigroup n`. -/
@[simp, grind =]
theorem mem_euclideanPosRatSubsemigroup_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanPosRatSubsemigroup n ↔
      ∀ i : Fin n, ∃ q : ℚ, 0 < q ∧ x i = (q : ℝ) := by
  rfl

private lemma isCompact_closedBox_euclidean (n : ℕ) (r : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ r} := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have himg : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ r} =
      e.symm '' (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-r) r) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc, ← abs_le]
    refine ⟨fun h ↦ ⟨e x, fun i ↦ by simpa [e] using h i, e.symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ i
    simpa [e] using hy i
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

/-- For every `n ≥ 1`, `ncIdeal (EuclideanSpace ℝ (Fin n))` is additively nicely exhaustive with
respect to `euclideanPosRatSubsemigroup n`. -/
theorem isAddNicelyExhaustive_ncIdeal_euclideanPosRat (n : ℕ) [NeZero n] :
    IsAddNicelyExhaustive (ncIdeal (EuclideanSpace ℝ (Fin n)))
      (euclideanPosRatSubsemigroup n) := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    {x | ∀ i : Fin n, |x i| < ((m + 1 : ℕ) : ℝ)}
  have hB_open : ∀ m, IsOpen (B m) := fun m ↦ by
    have heq : B m = ⋂ i : Fin n,
        (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i|) ⁻¹' Set.Iio ((m + 1 : ℕ) : ℝ) := by
      ext x
      simp [B]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage (continuous_abs.comp (PiLp.continuous_apply 2 _ i))
  have hB_mem : ∀ m, B m ∈ ncIdeal (EuclideanSpace ℝ (Fin n)) := fun m ↦ by
    refine (ncIdeal _).lower ?_
      (mem_ncIdeal_of_isCompact (isCompact_closedBox_euclidean n ((m + 1 : ℕ) : ℝ)))
    intro x hx i
    exact (hx i).le
  refine isAddNicelyExhaustive_iff.mpr ⟨B, fun m ↦ ⟨hB_mem m, hB_open m⟩, ?_, ?_, ?_⟩
  · intro m₁ m₂ hm x hx i
    exact (hx i).trans_le (by exact_mod_cast Nat.add_le_add_right hm 1)
  · refine Set.iUnion_eq_univ_iff.mpr fun x ↦ ?_
    let M : ℕ := Finset.univ.sup fun i : Fin n ↦ Nat.ceil |x i|
    refine ⟨M, fun i ↦ ?_⟩
    have h1 : |x i| ≤ (Nat.ceil |x i| : ℝ) := Nat.le_ceil |x i|
    have h2 : Nat.ceil |x i| ≤ M := Finset.le_sup (f := fun j ↦ Nat.ceil |x j|) (Finset.mem_univ i)
    calc
      |x i| ≤ (Nat.ceil |x i| : ℝ) := h1
      _ ≤ (M : ℝ) := by exact_mod_cast h2
      _ < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
  · intro m
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ ((m + 1 : ℕ) : ℝ)
    have hvS : v ∈ euclideanPosRatSubsemigroup n := fun _ ↦
      ⟨(m + 1 : ℕ), by positivity, (Rat.cast_natCast (m + 1)).symm⟩
    have hvB : v ∉ B m := fun h ↦ by
      have h0 : |((m + 1 : ℕ) : ℝ)| < ((m + 1 : ℕ) : ℝ) := h (0 : Fin n)
      rw [abs_of_pos (by positivity)] at h0
      exact lt_irrefl _ h0
    refine ⟨⟨v, hvS, hvB⟩, ?_⟩
    rintro s hs x ⟨hxS, hxB⟩
    refine ⟨(euclideanPosRatSubsemigroup n).add_mem hs hxS, fun hsxB ↦ hxB fun i ↦ ?_⟩
    obtain ⟨qs, hqs_pos, hqs⟩ := hs i
    obtain ⟨qx, hqx_pos, hqx⟩ := hxS i
    have hs_pos : 0 < s i := by rw [hqs]; exact_mod_cast hqs_pos
    have hx_pos : 0 < x i := by rw [hqx]; exact_mod_cast hqx_pos
    have hsum := hsxB i
    have hadd_apply : (s + x) i = s i + x i := rfl
    rw [hadd_apply, abs_of_pos (add_pos hs_pos hx_pos)] at hsum
    rw [abs_of_pos hx_pos]
    linarith

/-- **Euclidean Positive-Rational Partition Corollary**: for every `n ≥ 1` and every
`C ∈ ncIdeal (EuclideanSpace ℝ (Fin n))`, there exists an open set `P ⊇ C` outside
`ncIdeal (EuclideanSpace ℝ (Fin n))` such that for every finite coloring of `\mathbb{Q}_+^n \ P`
there exists an infinite family `𝒜` of injective sequences in `\mathbb{Q}_+^n \ P` whose finite-sum
sets are closed, discrete, pairwise disjoint, monochromatic, and jointly dense in an open unbounded
subset `Q'` of `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_open_ncIdeal_monochromatic_finiteSums_euclideanPosRat (n : ℕ) [NeZero n]
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ ncIdeal (EuclideanSpace ℝ (Fin n))) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen P ∧ C ⊆ P ∧ P ∉ ncIdeal (EuclideanSpace ℝ (Fin n)) ∧
        ∀ {α : Type*} [Finite α]
          (c : ↑((euclideanPosRatSubsemigroup n : Set (EuclideanSpace ℝ (Fin n))) \ P) → α),
          ∃ 𝒜 : Set (ℕ → EuclideanSpace ℝ (Fin n)),
            𝒜.Infinite ∧
            (∀ a ∈ 𝒜, Function.Injective a ∧
              Set.range a ⊆
                (euclideanPosRatSubsemigroup n : Set (EuclideanSpace ℝ (Fin n))) \ P ∧
              IsClosed (finiteSums a) ∧ IsDiscrete (finiteSums a)) ∧
            (∃ (hsub : ∀ a ∈ 𝒜, finiteSums a ⊆
                (euclideanPosRatSubsemigroup n : Set (EuclideanSpace ℝ (Fin n))) \ P)
                (col : α),
              ∀ a (ha : a ∈ 𝒜) x (hx : x ∈ finiteSums a),
                c ⟨x, hsub a ha hx⟩ = col) ∧
            𝒜.PairwiseDisjoint finiteSums ∧
            (∃ Q' : Set (EuclideanSpace ℝ (Fin n)),
              IsOpen Q' ∧ ¬ Bornology.IsBounded Q' ∧
                Q' ⊆ closure ((⋃ a ∈ 𝒜, finiteSums a) ∩ Q')) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := euclideanPosRatSubsemigroup n
  let Q : Set E := {x : E | ∀ i : Fin n, 0 < x i}
  have hQ_open : IsOpen Q := by
    have heq : Q = ⋂ i : Fin n, (fun x : E ↦ x i) ⁻¹' Set.Ioi (0 : ℝ) := by
      ext x
      simp [Q]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
  have hQ_ncomp : ¬ IsCompact (closure Q) := fun hK ↦ by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E)
    let m : ℕ := Nat.ceil (max r 0) + 1
    let v : E := WithLp.toLp 2 fun _ ↦ (m : ℝ)
    have hvQ : v ∈ Q := fun _ ↦ by
      change (0 : ℝ) < (m : ℝ)
      positivity
    have hv_ball : v ∈ Metric.ball (0 : E) r := hr (subset_closure hvQ)
    rw [Metric.mem_ball, dist_zero_right] at hv_ball
    have hcoord : |v (0 : Fin n)| ≤ ‖v‖ := PiLp.norm_apply_le v (0 : Fin n)
    have hv0 : |v (0 : Fin n)| = (m : ℝ) := abs_of_pos (by change (0 : ℝ) < (m : ℝ); positivity)
    have hrm : r < (m : ℝ) := by
      have h1 : max r 0 ≤ (Nat.ceil (max r 0) : ℝ) := Nat.le_ceil _
      dsimp only [m]
      push_cast
      linarith [le_max_left r 0]
    linarith
  have hQ_dense : Q ⊆ closure (S : Set E) := fun x hxQ ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    choose q hq_gt hq_lt using fun i : Fin n ↦
      exists_rat_btwn (lt_add_of_pos_right (x i) hδ)
    let y : E := WithLp.toLp 2 fun i ↦ (q i : ℝ)
    have hyS : y ∈ S := fun i ↦
      ⟨q i, by exact_mod_cast (hxQ i).trans (hq_gt i), rfl⟩
    refine ⟨y, hyS, ?_⟩
    rw [dist_eq_norm]
    have hterm_sq : ∀ i : Fin n, ‖(x - y) i‖ ^ 2 ≤ δ ^ 2 := fun i ↦ by
      have hdiff : ‖(x - y) i‖ ≤ δ := by
        change |x i - (q i : ℝ)| ≤ δ
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hq_gt i))]
        linarith [hq_lt i]
      exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have hsq_le : ‖x - y‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        ∑ i : Fin n, ‖(x - y) i‖ ^ 2 ≤ ∑ _ : Fin n, δ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm_sq i
        _ = (n : ℝ) * δ ^ 2 := by simp
    have hsq_lt : ‖x - y‖ ^ 2 < ε ^ 2 := by
      refine hsq_le.trans_lt ?_
      dsimp only [δ]
      have hdenom : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
      have hn_lt : (n : ℝ) * ε ^ 2 < ((n : ℝ) + 1) ^ 2 * ε ^ 2 := by
        have h1 : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        exact mul_lt_mul_of_pos_right h1 (by positivity)
      calc
        (n : ℝ) * (ε / ((n : ℝ) + 1)) ^ 2 = ((n : ℝ) * ε ^ 2) / ((n : ℝ) + 1) ^ 2 := by
          rw [div_pow, mul_div_assoc]
        _ < (((n : ℝ) + 1) ^ 2 * ε ^ 2) / ((n : ℝ) + 1) ^ 2 :=
          div_lt_div_of_pos_right hn_lt hdenom
        _ = ε ^ 2 := mul_div_cancel_left₀ (ε ^ 2) hdenom.ne'
    by_contra hge
    push Not at hge
    have hpow : ε ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hε.le hge 2
    linarith
  have hNice : IsAddNicelyExhaustive (ncIdeal E) S :=
    isAddNicelyExhaustive_ncIdeal_euclideanPosRat n
  obtain ⟨P, hP_open, hCP, hP_notMem, hPart⟩ :=
    exists_open_ncIdeal_monochromatic_finiteSums hC ⟨Q, hQ_open, hQ_ncomp, hQ_dense⟩
  refine ⟨P, hP_open, hCP, hP_notMem, fun {α} _ c ↦ ?_⟩
  obtain ⟨𝒜, h𝒜_seq, h𝒜_col, h𝒜_disj, ⟨Q', hQ'_open, hQ'_ncomp, hQ'_dense⟩, h𝒜_cd⟩ :=
    hPart c
  have hcd := h𝒜_cd hNice
  have hQ'_unbdd : ¬ Bornology.IsBounded Q' := fun hbdd ↦
    hQ'_ncomp (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure)
  have hQ'_ne : Q'.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hQ'_unbdd (hempty ▸ Bornology.isBounded_empty)
  have h𝒜_inf : 𝒜.Infinite := fun hfin ↦ by
    let U : Set E := ⋃ a ∈ 𝒜, finiteSums a
    have hU_closed : IsClosed U := hfin.isClosed_biUnion fun a ha ↦ (hcd a ha).1
    have hU_cnt : U.Countable := hfin.countable.biUnion fun a _ ↦ countable_finiteSums a
    have hQ'_sub_U : Q' ⊆ U :=
      hQ'_dense.trans ((closure_mono Set.inter_subset_left).trans
        (IsClosed.closure_subset_iff hU_closed |>.mpr Subset.rfl))
    have hQ'_cnt : Q'.Countable := hU_cnt.mono hQ'_sub_U
    have _ : Nontrivial E := by
      refine ⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ ?_⟩
      have h0 : (0 : ℝ) = 1 := congrArg (fun z : E ↦ z (0 : Fin n)) h
      norm_num at h0
    exact not_isMeagre_of_isOpen hQ'_open hQ'_ne hQ'_cnt.isMeagre
  exact ⟨𝒜, h𝒜_inf, fun a ha ↦ ⟨(h𝒜_seq a ha).1, (h𝒜_seq a ha).2.1, (hcd a ha).1, (hcd a ha).2⟩,
    h𝒜_col, h𝒜_disj, ⟨Q', hQ'_open, hQ'_unbdd, hQ'_dense⟩⟩

end PolishGroupTheorem

/-! ### 4. The Meager Ideal `\mathcal{M}(X)` and Compact-Plus-Meager Ideal `\mathcal{MC}(X)` -/

section MeagreIdeals

/-- The order ideal `\mathcal{M}(X)` of meager subsets of a topological space `X`. -/
def meagreIdeal (X : Type*) [TopologicalSpace X] : Order.Ideal (Set X) where
  carrier := {A : Set X | IsMeagre A}
  nonempty' := ⟨∅, IsMeagre.empty⟩
  directed' := fun A hA B hB ↦
    ⟨A ∪ B, hA.union hB, Set.subset_union_left, Set.subset_union_right⟩
  lower' := fun _ _ hAB hB ↦ hB.mono hAB

/-- Definitional unfolding of the carrier of `meagreIdeal X`. -/
theorem meagreIdeal_def (X : Type*) [TopologicalSpace X] :
    (meagreIdeal X : Set (Set X)) = {A : Set X | IsMeagre A} := by
  rfl

/-- Membership characterization for `meagreIdeal X`. -/
@[simp, grind =]
theorem mem_meagreIdeal_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ meagreIdeal X ↔ IsMeagre A := by
  rfl

/-- On any nonempty Baire space `X`, `meagreIdeal X` is a proper ideal. -/
theorem meagreIdeal_isProper {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X] :
    (meagreIdeal X).IsProper :=
  Order.Ideal.isProper_iff_top_notMem.mpr (not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty)

/-- Every topological space `X` admitting a dense meager subset is `J`-compact with respect to
every ideal `J` containing `meagreIdeal X`. -/
theorem isJCompactSpace_of_dense_isMeagre {X : Type*} [TopologicalSpace X]
    {J : Order.Ideal (Set X)} (hD : ∃ D : Set X, Dense D ∧ IsMeagre D)
    (hMJ : meagreIdeal X ≤ J) : IsJCompactSpace J := by
  classical
  obtain ⟨D, hD_dense, hD_meagre⟩ := hD
  rw [isJCompactSpace_iff, isJCompact_def]
  intro φ hopen hsub
  have hDJ : D ∈ J := hMJ hD_meagre
  let dElem : J := ⟨D, hDJ⟩
  have hφD_open : IsOpen (φ dElem) := hopen dElem
  have hφD_dense : Dense (φ dElem) := hD_dense.mono (hsub dElem)
  let E : Set X := (φ dElem)ᶜ
  have hE_nd : IsNowhereDense E :=
    (isClosed_compl_and_isNowhereDense_compl.mpr ⟨hφD_open, hφD_dense⟩).2
  have hEJ : E ∈ J := hMJ hE_nd.isMeagre
  let eElem : J := ⟨E, hEJ⟩
  refine ⟨{dElem, eElem}, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ φ dElem
  · exact Set.mem_iUnion₂.mpr ⟨dElem, Finset.mem_insert_self _ _, hx⟩
  · exact Set.mem_iUnion₂.mpr
      ⟨eElem, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hsub eElem hx⟩

/-- The order ideal `\mathcal{MC}(X)` of subsets of `X` contained in the union of a compact set
and a meager set. -/
def mcIdeal (X : Type*) [TopologicalSpace X] : Order.Ideal (Set X) where
  carrier := {A : Set X | ∃ K M : Set X, IsCompact K ∧ IsMeagre M ∧ A ⊆ K ∪ M}
  nonempty' := ⟨∅, ∅, ∅, isCompact_empty, IsMeagre.empty, Set.empty_subset _⟩
  directed' := by
    rintro A ⟨K₁, M₁, hK₁, hM₁, hA⟩ B ⟨K₂, M₂, hK₂, hM₂, hB⟩
    refine ⟨A ∪ B, ⟨K₁ ∪ K₂, M₁ ∪ M₂, hK₁.union hK₂, hM₁.union hM₂, ?_⟩,
      Set.subset_union_left, Set.subset_union_right⟩
    rintro x (hxA | hxB)
    · rcases hA hxA with hxK | hxM
      · exact Or.inl (Or.inl hxK)
      · exact Or.inr (Or.inl hxM)
    · rcases hB hxB with hxK | hxM
      · exact Or.inl (Or.inr hxK)
      · exact Or.inr (Or.inr hxM)
  lower' := fun _ _ hAB ⟨K, M, hK, hM, hB⟩ ↦ ⟨K, M, hK, hM, hAB.trans hB⟩

/-- Definitional unfolding of the carrier of `mcIdeal X`. -/
theorem mcIdeal_def (X : Type*) [TopologicalSpace X] :
    (mcIdeal X : Set (Set X)) =
      {A : Set X | ∃ K M : Set X, IsCompact K ∧ IsMeagre M ∧ A ⊆ K ∪ M} := by
  rfl

/-- Membership characterization for `mcIdeal X`. -/
@[simp, grind =]
theorem mem_mcIdeal_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ mcIdeal X ↔ ∃ K M : Set X, IsCompact K ∧ IsMeagre M ∧ A ⊆ K ∪ M := by
  rfl

/-- Inclusion `ncIdeal X ≤ mcIdeal X`. -/
theorem ncIdeal_le_mcIdeal (X : Type*) [TopologicalSpace X] : ncIdeal X ≤ mcIdeal X :=
  fun _ ⟨K, N, hK, hN, hA⟩ ↦ ⟨K, N, hK, hN.isMeagre, hA⟩

/-- On any non-compact Hausdorff Baire space `X`, `mcIdeal X` is a proper ideal. -/
theorem mcIdeal_isProper {X : Type*} [TopologicalSpace X] [T2Space X] [BaireSpace X]
    (hnc : ¬ CompactSpace X) : (mcIdeal X).IsProper := by
  rw [Order.Ideal.isProper_iff_top_notMem]
  rintro ⟨K, M, hK, hM, huniv⟩
  have hKc_ne : Kᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact hnc (isCompact_univ_iff.mp (hempty ▸ hK))
  have hKc_sub_M : Kᶜ ⊆ M := fun x hxK ↦ by
    rcases huniv (Set.mem_univ x) with hxK' | hxM
    · exact False.elim (hxK hxK')
    · exact hxM
  exact not_isMeagre_of_isOpen hK.isClosed.isOpen_compl hKc_ne (hM.mono hKc_sub_M)

private noncomputable def smulHomeomorph (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] (r : ℝ) (hr : r ≠ 0) : E ≃ₜ E where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := inv_smul_smul₀ hr x
  right_inv x := smul_inv_smul₀ hr x
  continuous_toFun := continuous_const_smul r
  continuous_invFun := continuous_const_smul r⁻¹

private lemma isClosed_and_isDiscrete_subset_ray {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) {T : Set E}
    (hT : T ⊆ Set.range fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) • x) :
    IsClosed T ∧ IsDiscrete T := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let O : ℕ → Set E := fun i ↦ Metric.ball (0 : E) ((i + 1 : ℕ) : ℝ)
  have hO_open : ∀ i, IsOpen (O i) := fun _ ↦ Metric.isOpen_ball
  have hO_cov : (⋃ i, O i) = Set.univ := Set.iUnion_eq_univ_iff.mpr fun y ↦ by
    obtain ⟨i, hi⟩ := exists_nat_gt ‖y‖
    refine ⟨i, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact hi.trans (by push_cast; linarith)
  have hfin : ∀ i, (T ∩ O i).Finite := fun i ↦ by
    let bound : ℕ := Nat.ceil (((i + 1 : ℕ) : ℝ) / ‖x‖)
    refine (((Finset.range bound).finite_toSet).image
      fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) • x).subset ?_
    rintro y ⟨hyT, hyO⟩
    obtain ⟨m, rfl⟩ := hT hyT
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hyO
    have hm_lt : ((m + 1 : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) / ‖x‖ :=
      (lt_div_iff₀ hx_pos).mpr hyO
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (bound : ℝ) :=
      hm_lt.le.trans (Nat.le_ceil _)
    have hm_bound : m < bound := by
      have hcast : m + 1 ≤ bound := by exact_mod_cast hm_le
      omega
    exact ⟨m, Finset.mem_range.mpr hm_bound, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hO_cov y
    refine ⟨O i \ (T ∩ O i), fun z hz hzT ↦ hz.2 ⟨hzT, hz.1⟩,
      (hO_open i).sdiff (hfin i).isClosed, hi, fun h ↦ hy h.1⟩
  · refine ⟨discreteTopology_iff_forall_isOpen.mpr fun U ↦ ?_⟩
    rw [isOpen_induced_iff]
    refine ⟨⋃ z ∈ U, (O (Set.iUnion_eq_univ_iff.mp hO_cov z.1).choose \
        ((T ∩ O (Set.iUnion_eq_univ_iff.mp hO_cov z.1).choose) \ {z.1})), ?_, ?_⟩
    · refine isOpen_biUnion fun z _ ↦ ?_
      let i := (Set.iUnion_eq_univ_iff.mp hO_cov z.1).choose
      exact (hO_open i).sdiff (hfin i).sdiff.isClosed
    · ext ⟨y, hyT⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨z, hzT⟩, hzU, hyO, hy_not⟩
        have hyz : y = z := by
          by_contra hne
          exact hy_not ⟨⟨hyT, hyO⟩, hne⟩
        subst hyz
        exact hzU
      · intro hyU
        refine ⟨⟨y, hyT⟩, hyU, (Set.iUnion_eq_univ_iff.mp hO_cov y).choose_spec, ?_⟩
        rintro ⟨_, hne⟩
        exact hne rfl

/-- **Euclidean Compact-Plus-Meager Partition Proposition**: for every `n ≥ 1` and every
`C ∈ mcIdeal (EuclideanSpace ℝ (Fin n))`, there exists an open set `P ⊇ C` outside
`mcIdeal (EuclideanSpace ℝ (Fin n))` such that every finite coloring of
`EuclideanSpace ℝ (Fin n) \ P` admits an injective sequence `a` in
`EuclideanSpace ℝ (Fin n) \ P` whose finite-sum set `finiteSums a` is closed, discrete, and
monochromatic. -/
theorem exists_open_mcIdeal_monochromatic_finiteSums_euclidean (n : ℕ) [NeZero n]
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ mcIdeal (EuclideanSpace ℝ (Fin n))) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen P ∧ C ⊆ P ∧ P ∉ mcIdeal (EuclideanSpace ℝ (Fin n)) ∧
        ∀ {α : Type*} [Finite α]
          (c : ↑((Set.univ : Set (EuclideanSpace ℝ (Fin n))) \ P) → α),
          ∃ a : ℕ → EuclideanSpace ℝ (Fin n),
            Function.Injective a ∧
            Set.range a ⊆ Set.univ \ P ∧
            IsClosed (finiteSums a) ∧ IsDiscrete (finiteSums a) ∧
            ∃ (hsub : finiteSums a ⊆ Set.univ \ P) (col : α),
              ∀ x (hx : x ∈ finiteSums a), c ⟨x, hsub hx⟩ = col := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    refine ⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ ?_⟩
    have h0 : (0 : ℝ) = 1 := congrArg (fun z : E ↦ z (0 : Fin n)) h
    norm_num at h0
  have hE_ncomp : ¬ CompactSpace E := not_compactSpace_iff.mpr inferInstance
  obtain ⟨K, D, hK, hD, hC_sub⟩ := mem_mcIdeal_iff.mp hC
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : E)
  let k : ℕ := Nat.ceil (max R 0) + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let Bk : Set E := {z : E | ∀ i : Fin n, |z i| < (k : ℝ)}
  let Kbox : Set E := {z : E | ∀ i : Fin n, |z i| ≤ (k : ℝ)}
  have hK_sub_Bk : K ⊆ Bk := fun z hz i ↦ by
    have hball := hKR hz
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hcoord : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
    have hRk : R < (k : ℝ) := by
      have h1 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
      have h2 : R ≤ max R 0 := le_max_left R 0
      dsimp only [k]
      push_cast
      linarith
    linarith
  let C' : Set E := Bk ∪ D
  have hC_sub_C' : C ⊆ C' := hC_sub.trans (Set.union_subset_union_left D hK_sub_Bk)
  let Dm : ℕ → Set E := fun m ↦
    (smulHomeomorph E ((m + 1 : ℕ) : ℝ) (by positivity)).symm '' D
  have hDm_meagre : ∀ m, IsMeagre (Dm m) := fun m ↦
    (smulHomeomorph E ((m + 1 : ℕ) : ℝ) (by positivity)).symm.isInducing.isMeagre_image hD
  have hpre_sub : ∀ (m : ℕ) (z : E), ((m + 1 : ℕ) : ℝ) • z ∈ C' → z ∈ Bk ∪ Dm m := by
    intro m z hz
    rcases hz with hzBk | hzD
    · left
      intro i
      have hi := hzBk i
      have hsmul : (((m + 1 : ℕ) : ℝ) • z) i = ((m + 1 : ℕ) : ℝ) * z i := rfl
      rw [hsmul, abs_mul, abs_of_pos (by positivity)] at hi
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      have hle : |z i| ≤ ((m + 1 : ℕ) : ℝ) * |z i| := le_mul_of_one_le_left (abs_nonneg _) h1
      exact hle.trans_lt hi
    · right
      exact ⟨((m + 1 : ℕ) : ℝ) • z, hzD,
        (smulHomeomorph E ((m + 1 : ℕ) : ℝ) (by positivity)).left_inv z⟩
  let raySet : E → Set E := fun x ↦ Set.range fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) • x
  have hex_disj : ∃ x : E, Disjoint (raySet x) C' := by
    by_contra h_all
    push Not at h_all
    have hKbox_closed : IsClosed Kbox := (isCompact_closedBox_euclidean n (k : ℝ)).isClosed
    let w : E := WithLp.toLp 2 fun _ ↦ ((k + 1 : ℕ) : ℝ)
    have hw_compl : w ∈ Kboxᶜ := fun hw ↦ by
      have hw0 : |((k + 1 : ℕ) : ℝ)| ≤ (k : ℝ) := hw (0 : Fin n)
      rw [abs_of_pos (by positivity)] at hw0
      push_cast at hw0
      linarith
    have hcompl_sub : Kboxᶜ ⊆ ⋃ m : ℕ, Dm m := fun z hz ↦ by
      obtain ⟨_, ⟨m, rfl⟩, hmC'⟩ := Set.not_disjoint_iff.mp (h_all z)
      rcases hpre_sub m z hmC' with hzBk | hzDm
      · exact False.elim (hz fun i ↦ (hzBk i).le)
      · exact Set.mem_iUnion.mpr ⟨m, hzDm⟩
    exact not_isMeagre_of_isOpen hKbox_closed.isOpen_compl ⟨w, hw_compl⟩
      ((isMeagre_iUnion hDm_meagre).mono hcompl_sub)
  obtain ⟨x, hx_disj⟩ := hex_disj
  have h0_Bk : (0 : E) ∈ Bk := fun _ ↦ by simpa using hk_pos
  have hx_ne : x ≠ 0 := by
    rintro rfl
    exact Set.disjoint_left.mp hx_disj ⟨0, by simp⟩ (Or.inl h0_Bk)
  have hray_cd : IsClosed (raySet x) ∧ IsDiscrete (raySet x) :=
    isClosed_and_isDiscrete_subset_ray hx_ne Subset.rfl
  let P : Set E := (raySet x)ᶜ
  have hP_open : IsOpen P := hray_cd.1.isOpen_compl
  have hCP : C ⊆ P := hC_sub_C'.trans hx_disj.subset_compl_left
  have hP_notMC : P ∉ mcIdeal E := fun hPMC ↦ by
    have hray_meagre : IsMeagre (raySet x) := (Set.countable_range _).isMeagre
    have hray_MC : raySet x ∈ mcIdeal E :=
      ⟨∅, raySet x, isCompact_empty, hray_meagre, Set.subset_union_right⟩
    have huniv_MC : (Set.univ : Set E) ∈ mcIdeal E := by
      have heq : P ∪ raySet x = Set.univ := Set.compl_union_self (raySet x)
      rw [← heq]
      exact (mcIdeal E).sup_mem hPMC hray_MC
    exact (Order.Ideal.isProper_iff_top_notMem.mp (mcIdeal_isProper hE_ncomp)) huniv_MC
  refine ⟨P, hP_open, hCP, hP_notMC, fun {α} _ c ↦ ?_⟩
  let Sx : AddSubsemigroup E :=
    { carrier := raySet x
      add_mem' := by
        rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
        refine ⟨m₁ + m₂ + 1, ?_⟩
        rw [← add_smul]
        exact congrArg (· • x) (by push_cast; ring) }
  have _ : IsLeftCancelAdd ↥Sx :=
    ⟨fun a b d h ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val h))⟩
  have _ : Infinite ↥Sx := by
    refine Infinite.of_injective (fun m : ℕ ↦ (⟨((m + 1 : ℕ) : ℝ) • x, ⟨m, rfl⟩⟩ : ↥Sx)) ?_
    intro m₁ m₂ hm
    have hval : ((m₁ + 1 : ℕ) : ℝ) • x = ((m₂ + 1 : ℕ) : ℝ) • x := congrArg Subtype.val hm
    have hsub_zero : (((m₁ + 1 : ℕ) : ℝ) - ((m₂ + 1 : ℕ) : ℝ)) • x = 0 := by
      rw [sub_smul, hval, sub_self]
    rcases smul_eq_zero.mp hsub_zero with hsc | hx0
    · have heq_real : ((m₁ + 1 : ℕ) : ℝ) = ((m₂ + 1 : ℕ) : ℝ) := sub_eq_zero.mp hsc
      have heq_nat : m₁ + 1 = m₂ + 1 := by exact_mod_cast heq_real
      omega
    · exact False.elim (hx_ne hx0)
  have hsx_sub_SP : ∀ s : ↥Sx, (s : E) ∈ Set.univ \ P :=
    fun s ↦ ⟨Set.mem_univ _, not_not.mpr s.2⟩
  let c' : ↥Sx → α := fun s ↦ c ⟨s.1, hsx_sub_SP s⟩
  obtain ⟨a₀, col, ha₀_inj, ha₀_mono⟩ := hindman_injective_of_isLeftCancelAdd c'
  let a : ℕ → E := fun m ↦ (a₀ m : E)
  have ha_inj : Function.Injective a := Subtype.val_injective.comp ha₀_inj
  have hcoe_sum : ∀ {r : ℕ} (f : Fin (r + 1) → ↥Sx),
      ((finSuccSum f : ↥Sx) : E) = finSuccSum (fun j ↦ (f j : E)) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro f
      rw [finSuccSum_succ, finSuccSum_succ, AddMemClass.coe_add, ih]
  have hfs_lift : ∀ y ∈ finiteSums a, ∃ s ∈ finiteSums a₀, (s : E) = y := by
    intro y hy
    obtain ⟨r, idx, hidx, rfl⟩ := mem_finiteSums_iff_exists_strictMono.mp hy
    refine ⟨finSuccSum (fun j ↦ a₀ (idx j)),
      mem_finiteSums_iff_exists_strictMono.mpr ⟨r, idx, hidx, rfl⟩, hcoe_sum _⟩
  have hfs_ray : finiteSums a ⊆ raySet x := fun y hy ↦ by
    obtain ⟨s, -, rfl⟩ := hfs_lift y hy
    exact s.2
  have hfs_SP : finiteSums a ⊆ Set.univ \ P := fun y hy ↦
    ⟨Set.mem_univ y, not_not.mpr (hfs_ray hy)⟩
  have hfs_cd : IsClosed (finiteSums a) ∧ IsDiscrete (finiteSums a) :=
    isClosed_and_isDiscrete_subset_ray hx_ne hfs_ray
  refine ⟨a, ha_inj, (range_subset_finiteSums a).trans hfs_SP, hfs_cd.1, hfs_cd.2,
    hfs_SP, col, fun y hy ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := hfs_lift y hy
  exact ha₀_mono s hs

end MeagreIdeals

/-! ### 5. Joint Intended-Domain Witnesses -/

section Witnesses

/-- Joint intended-domain witness instantiating the Polish-group partition theorem, the Euclidean
positive-rational corollary, the dense-meager `J`-compactness lemma, and the compact-plus-meager
Euclidean partition proposition on `EuclideanSpace ℝ (Fin 1)`, `EuclideanSpace ℝ (Fin 2)`, and
`↥(Set.range (Rat.cast : ℚ → ℝ))`. -/
theorem exists_nontrivial_polishGroups_witness :
    (ncIdeal (EuclideanSpace ℝ (Fin 1))).IsProper ∧
      IsAddLeftInvariant (ncIdeal (EuclideanSpace ℝ (Fin 1))) ∧
      IsAddNicelyExhaustive (ncIdeal (EuclideanSpace ℝ (Fin 1)))
        (euclideanPosRatSubsemigroup 1) ∧
      ¬ IsNearMaximal (ncIdeal (EuclideanSpace ℝ (Fin 1))) ∧
      TopologicalSpace.HasRemotePoint (EuclideanSpace ℝ (Fin 1)) ∧
      IsJCompactSpace (meagreIdeal ↥(Set.range (Rat.cast : ℚ → ℝ))) ∧
      (mcIdeal (EuclideanSpace ℝ (Fin 2))).IsProper ∧
      (∃ P : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen P ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ P ∧
        P ∉ ncIdeal (EuclideanSpace ℝ (Fin 2)) ∧
        ∃ 𝒜 : Set (ℕ → EuclideanSpace ℝ (Fin 2)),
          𝒜.Infinite ∧
          (∀ a ∈ 𝒜, Function.Injective a ∧ IsClosed (finiteSums a) ∧
            IsDiscrete (finiteSums a)) ∧
          𝒜.PairwiseDisjoint finiteSums ∧
          ∃ Q' : Set (EuclideanSpace ℝ (Fin 2)),
            IsOpen Q' ∧ ¬ Bornology.IsBounded Q' ∧
              Q' ⊆ closure ((⋃ a ∈ 𝒜, finiteSums a) ∩ Q')) ∧
      (∃ P : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen P ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ P ∧
        P ∉ mcIdeal (EuclideanSpace ℝ (Fin 2)) ∧
        ∃ a : ℕ → EuclideanSpace ℝ (Fin 2),
          Function.Injective a ∧ Set.range a ⊆ Set.univ \ P ∧
          IsClosed (finiteSums a) ∧ IsDiscrete (finiteSums a)) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Qsub := ↥(Set.range (Rat.cast : ℚ → ℝ))
  have _ : Nontrivial E1 := by
    refine ⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ ?_⟩
    have h0 : (0 : ℝ) = 1 := congrArg (fun z : E1 ↦ z (0 : Fin 1)) h
    norm_num at h0
  have _ : Nontrivial E2 := by
    refine ⟨0, WithLp.toLp 2 fun _ ↦ (1 : ℝ), fun h ↦ ?_⟩
    have h0 : (0 : ℝ) = 1 := congrArg (fun z : E2 ↦ z (0 : Fin 2)) h
    norm_num at h0
  have hnc1 : ¬ CompactSpace E1 := not_compactSpace_iff.mpr inferInstance
  have hnc2 : ¬ CompactSpace E2 := not_compactSpace_iff.mpr inferInstance
  have _ : Countable Qsub := (Set.countable_range _).to_subtype
  have hQ_meagre : IsMeagre (Set.univ : Set Qsub) := by
    have hcov : (Set.univ : Set Qsub) = ⋃ r : Qsub, ({r} : Set Qsub) := by
      ext r
      simp
    rw [hcov]
    refine isMeagre_iUnion fun r ↦ IsNowhereDense.isMeagre ?_
    rw [IsClosed.isNowhereDense_iff isClosed_singleton, Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hzr : z = r := interior_subset hz
    subst hzr
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq⟩ := z.2
    let q' : ℚ := q + 1 / ((k : ℚ) + 1)
    let z' : Qsub := ⟨(q' : ℝ), ⟨q', rfl⟩⟩
    have hdist : dist z' z < ε := by
      change |(q' : ℝ) - z.1| < ε
      rw [← hq]
      have hdiff : (q' : ℝ) - (q : ℝ) = 1 / ((k : ℝ) + 1) := by
        dsimp only [q']
        push_cast
        ring
      rw [hdiff, abs_of_pos (by positivity)]
      exact hk
    have heq : z' = z := interior_subset (hball hdist)
    have hval : (q' : ℝ) = (q : ℝ) := by
      have h1 := congrArg Subtype.val heq
      simpa only [z', ← hq] using h1
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hzero : (q' : ℝ) - (q : ℝ) = 1 / ((k : ℝ) + 1) := by
      dsimp only [q']
      push_cast
      ring
    linarith
  have hB2_nc : Metric.closedBall (0 : E2) 1 ∈ ncIdeal E2 :=
    mem_ncIdeal_of_isCompact (isCompact_closedBall (0 : E2) 1)
  have hB2_mc : Metric.closedBall (0 : E2) 1 ∈ mcIdeal E2 :=
    ncIdeal_le_mcIdeal E2 hB2_nc
  obtain ⟨P₁, hP₁_open, hB_P₁, hP₁_notNC, hPart₁⟩ :=
    exists_open_ncIdeal_monochromatic_finiteSums_euclideanPosRat 2 hB2_nc
  obtain ⟨𝒜, h𝒜_inf, h𝒜_seq, _, h𝒜_disj, hQ'⟩ :=
    hPart₁ (fun x ↦ decide (‖(x : E2)‖ < 10))
  obtain ⟨P₂, hP₂_open, hB_P₂, hP₂_notMC, hPart₂⟩ :=
    exists_open_mcIdeal_monochromatic_finiteSums_euclidean 2 hB2_mc
  obtain ⟨a, ha_inj, ha_sub, ha_cl, ha_disc, _⟩ :=
    hPart₂ (fun x ↦ decide (‖(x : E2)‖ < 10))
  exact ⟨ncIdeal_isProper hnc1, isAddLeftInvariant_ncIdeal,
    isAddNicelyExhaustive_ncIdeal_euclideanPosRat 1, not_isNearMaximal_ncIdeal hnc1,
    dow_hasRemotePoint hnc1,
    isJCompactSpace_of_dense_isMeagre ⟨Set.univ, dense_univ, hQ_meagre⟩ le_rfl,
    mcIdeal_isProper hnc2,
    ⟨P₁, hP₁_open, hB_P₁, hP₁_notNC, 𝒜, h𝒜_inf,
      fun b hb ↦ ⟨(h𝒜_seq b hb).1, (h𝒜_seq b hb).2.2.1, (h𝒜_seq b hb).2.2.2⟩,
      h𝒜_disj, hQ'⟩,
    ⟨P₂, hP₂_open, hB_P₂, hP₂_notMC, a, ha_inj, ha_sub, ha_cl, ha_disc⟩⟩

end Witnesses

end Papers.arxiv_2608_31088
