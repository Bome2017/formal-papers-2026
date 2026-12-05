module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyuhyun Lim, "On minimal collections of
   sequences for testing continuity", arXiv:2605.11397, https://arxiv.org/abs/2605.11397.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Countable
public import Papers.arxiv_2605_11397.Defs

import Mathlib.Basic.Denumerable
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order

/-!
# Minimal Test Sets and Good Maximal Chains

This module formalizes the existence of minimal test sets
and Subsections 4.1, 4.2, and 4.4 of Gyuhyun Lim, *"On minimal collections of sequences for
testing continuity"* (`arXiv:2605.11397`), constructing minimal test sets and good maximal
chains at a point $p$ via maximal almost disjoint families of sequence ranges, and contrasting
the non-$T_1$ regime.

## Main declarations

- **Range family $\mathcal{I}_p$ and enumeration**: `rangeSeqFamily` with `_def`,
  `@[simp, grind =] mem_rangeSeqFamily_iff`, `mem_rangeSeqFamily_iff_nhds`,
  `nonempty_rangeSeqFamily_of_nhdsKernel_eq`, `nonempty_rangeSeqFamily`, and
  `exists_injective_convergentSeq_range_eq`.
- **Harmonic reciprocal example on $\mathbb{R}$**: `harmonicRecipSet`,
  `harmonicRecipSet_mem_rangeSeqFamily`, `alternatingHarmonicSeq`,
  `range_alternatingHarmonicSeq`, and `not_tendsto_alternatingHarmonicSeq`.
- **Almost disjointness and MAD families**: `AlmostDisjointAt`, `IsMADFamilyAt` with `_def` and
  `@[simp, grind =]` `_iff` APIs, `exists_isMADFamilyAt_superset`, and `exists_isMADFamilyAt`.
- **Minimal test sets and good maximal chains**: `seqOfRangeSeq`, `madTestSetOfEnum`,
  `canonicalMinTestSet`, `madTestSetOfEnum_mem_testSets`, `canonicalMinTestSet_mem_testSets`,
  `isMinimalTestSet_madTestSetOfEnum`, `isMinimalTestSet_canonicalMinTestSet`,
  `exists_nonempty_isMinimalTestSet`, `exists_isMinimalTestSet`, and `exists_isGoodMaxChain`.
- **Non-$T_1$ neighborhood kernel behavior**: `constSeq_mem_convergentSeqs_of_mem_nhdsKernel`,
  `constSeq_mem_witnessSeqs_of_mem_nhdsKernel`, `mem_discontinuousAtSet_of_mem_nhdsKernel_ne`, and
  `exists_nonT1_discontinuous_constOn_nhdsKernel`.

## Source correspondence

- `main.tex`:
  - Introduction: Theorem `\ref{thm:minimal_exists_intro}`.
  - Subsection 4.1: Definition `\ref{def:IP_T1}`, Example `\ref{ex:IP_real_T1}`,
    Lemmas `\ref{lem:IP_nonempty}` and `\ref{lem:enumerate_IP}`.
  - Subsection 4.2: Definitions `\ref{def:perpP}`, `\ref{def:MAD}`, `\ref{def:Amin_T1}`,
    Lemmas `\ref{lem:MAD_exists}`, `\ref{lem:Amin_is_testset}`, `\ref{lem:Amin_minimal}`,
    and Corollary `\ref{cor:good_chain_exists_T1}`.
  - Subsection 4.4: constant sequences in $K_P$ and
    discontinuities constant on $K_P$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology
open PaperLib

namespace Papers.arxiv_2605_11397

/-! ### Recasting the problem in terms of ranges -/

section RangeSeqFamily

/-- The family $\mathcal{I}_p$ of countably infinite subsets $M \subseteq X \setminus \{p\}$
such that $M \setminus U$ is finite for every open neighborhood $U$ of $p$. -/
def rangeSeqFamily (X : Type*) [TopologicalSpace X] (p : X) : Set (Set X) :=
  {M : Set X |
    M ⊆ {p}ᶜ ∧ M.Countable ∧ M.Infinite ∧ ∀ U : Set X, IsOpen U → p ∈ U → (M \ U).Finite}

/-- Definitional unfolding of `rangeSeqFamily`. -/
theorem rangeSeqFamily_def (X : Type*) [TopologicalSpace X] (p : X) :
    rangeSeqFamily X p =
      {M : Set X |
        M ⊆ {p}ᶜ ∧ M.Countable ∧ M.Infinite ∧ ∀ U : Set X, IsOpen U → p ∈ U → (M \ U).Finite} :=
  rfl

/-- Membership characterization for `rangeSeqFamily`. -/
@[simp, grind =]
theorem mem_rangeSeqFamily_iff {X : Type*} [TopologicalSpace X] {p : X} {M : Set X} :
    M ∈ rangeSeqFamily X p ↔
      M ⊆ {p}ᶜ ∧ M.Countable ∧ M.Infinite ∧ ∀ U : Set X, IsOpen U → p ∈ U → (M \ U).Finite :=
  Iff.rfl

/-- Neighborhood-filter characterization of `rangeSeqFamily`. -/
theorem mem_rangeSeqFamily_iff_nhds {X : Type*} [TopologicalSpace X] {p : X} {M : Set X} :
    M ∈ rangeSeqFamily X p ↔
      M ⊆ {p}ᶜ ∧ M.Countable ∧ M.Infinite ∧ ∀ U ∈ 𝓝 p, (M \ U).Finite := by
  rw [mem_rangeSeqFamily_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h U hU ↦ ?_, fun h U hUo hpU ↦ h U (hUo.mem_nhds hpU)⟩
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp hU
  exact (h V hVo hpV).subset (Set.sdiff_subset_sdiff_right hVU)

/-- The harmonic reciprocal set $\{1 / (n + 1) : n \in \mathbb{N}\} \subseteq \mathbb{R}$. -/
noncomputable def harmonicRecipSet : Set ℝ :=
  Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))

/-- Definitional unfolding of `harmonicRecipSet`. -/
theorem harmonicRecipSet_def :
    harmonicRecipSet = Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
  rfl

private lemma tendsto_harmonicRecip :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simp_rw [one_div]
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop)
  linarith

/-- The harmonic reciprocal set belongs to `rangeSeqFamily ℝ 0`. -/
theorem harmonicRecipSet_mem_rangeSeqFamily :
    harmonicRecipSet ∈ rangeSeqFamily ℝ 0 := by
  rw [mem_rangeSeqFamily_iff]
  refine ⟨?_, Set.countable_range _, Set.infinite_range_of_injective fun m n h ↦ ?_,
    fun U hUo h0U ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact one_div_ne_zero hpos.ne'
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hm.ne' hn.ne', one_mul, one_mul] at h
    exact Nat.cast_injective (add_right_cancel h).symm
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_harmonicRecip (hUo.mem_nhds h0U))
    refine ((Finset.range N).finite_toSet.image
      (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hnU⟩
    refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    by_contra hle
    exact hnU (hN n (Nat.le_of_not_lt hle))

/-- Sequence enumerating `harmonicRecipSet` that takes the value $1$ at every even index and
$1 / (k + 1)$ at odd index $2k + 1$. -/
noncomputable def alternatingHarmonicSeq (n : ℕ) : ℝ :=
  if n % 2 = 0 then 1 else 1 / (((n / 2 : ℕ) : ℝ) + 1)

/-- Definitional unfolding of `alternatingHarmonicSeq`. -/
theorem alternatingHarmonicSeq_def (n : ℕ) :
    alternatingHarmonicSeq n = if n % 2 = 0 then 1 else 1 / (((n / 2 : ℕ) : ℝ) + 1) :=
  rfl

/-- The range of `alternatingHarmonicSeq` equals `harmonicRecipSet`. -/
theorem range_alternatingHarmonicSeq :
    Set.range alternatingHarmonicSeq = harmonicRecipSet := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    by_cases hn : n % 2 = 0
    · refine ⟨0, ?_⟩
      simp [alternatingHarmonicSeq, hn]
    · refine ⟨n / 2, ?_⟩
      simp [alternatingHarmonicSeq, hn]
  · rintro ⟨k, rfl⟩
    refine ⟨2 * k + 1, ?_⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [alternatingHarmonicSeq, hdiv]

/-- Although `Set.range alternatingHarmonicSeq` belongs to `rangeSeqFamily ℝ 0`,
`alternatingHarmonicSeq` does not converge to $0$. -/
theorem not_tendsto_alternatingHarmonicSeq :
    ¬ Tendsto alternatingHarmonicSeq atTop (𝓝 0) := by
  intro hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ne_of_tendsto_of_nhdsKernel_eq
    (nhdsKernel_eq_singleton_of_t1At (t1At_of_t1Space ℝ 0)) hlim one_ne_zero)
  have hmod : (2 * N) % 2 = 0 := by omega
  exact hN (2 * N) (by omega) (by simp [alternatingHarmonicSeq, hmod])

private lemma eventually_forall_ne_of_tendsto_of_nhdsKernel_eq {X : Type*} [TopologicalSpace X]
    {p : X} (hker : nhdsKernel X p = {p}) {x : ℕ → X} (hx : Tendsto x atTop (𝓝 p))
    {S : Set X} (hS : S.Finite) (hpS : p ∉ S) :
    ∀ᶠ n in atTop, ∀ y ∈ S, x n ≠ y := by
  classical
  have hall : ∀ F : Finset X, (∀ y ∈ F, y ≠ p) → ∀ᶠ n in atTop, ∀ y ∈ F, x n ≠ y := by
    intro F
    refine Finset.induction_on F
      (fun _ ↦ Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h))
      fun a F _ ih hFp ↦ ?_
    have hap : a ≠ p := hFp a (Finset.mem_insert_self a F)
    have hFp' : ∀ y ∈ F, y ≠ p := fun y hy ↦ hFp y (Finset.mem_insert_of_mem hy)
    refine (eventually_ne_of_tendsto_of_nhdsKernel_eq hker hx hap).and (ih hFp') |>.mono
      fun n ⟨hna, hnF⟩ y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hyF
    · exact hna
    · exact hnF y hyF
  exact (hall hS.toFinset fun y hy h ↦ hpS (h ▸ hS.mem_toFinset.mp hy)).mono
    fun n hn y hy ↦ hn y (hS.mem_toFinset.mpr hy)

private lemma range_mem_rangeSeqFamily_of_tendsto {X : Type*} [TopologicalSpace X] {p : X}
    (hker : nhdsKernel X p = {p}) {x : ℕ → X} (hx_ne : ∀ n, x n ≠ p)
    (hx_lim : Tendsto x atTop (𝓝 p)) :
    Set.range x ∈ rangeSeqFamily X p := by
  rw [mem_rangeSeqFamily_iff]
  refine ⟨?_, Set.countable_range x, ?_, fun U hUo hpU ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hx_ne n
  · intro hfin
    have hp_notMem : p ∉ Set.range x := by
      rintro ⟨n, hn⟩
      exact hx_ne n hn
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      (eventually_forall_ne_of_tendsto_of_nhdsKernel_eq hker hx_lim hfin hp_notMem)
    exact hn n le_rfl (x n) (mem_range_self n) rfl
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim (hUo.mem_nhds hpU))
    refine ((Finset.range N).finite_toSet.image x).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hnU⟩
    refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    by_contra hle
    exact hnU (hN n (Nat.le_of_not_lt hle))

/-- If `nhdsKernel X p = {p}`, $p$ is non-isolated, and $X$ is Fréchet–Urysohn at $p$, then
`rangeSeqFamily X p` is nonempty. -/
theorem nonempty_rangeSeqFamily_of_nhdsKernel_eq {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hker : nhdsKernel X p = {p}) (hni : NonIsolatedAt X p) :
    (rangeSeqFamily X p).Nonempty := by
  obtain ⟨x, hx_mem, hx_lim⟩ :=
    (frechetUrysohnAt_iff.mp hFU) ({p}ᶜ) (nonIsolatedAt_iff_mem_closure.mp hni)
  exact ⟨Set.range x, range_mem_rangeSeqFamily_of_tendsto hker hx_mem hx_lim⟩

/-- If $X$ is $T_1$ at $p$, $p$ is non-isolated, and $X$ is Fréchet–Urysohn at $p$, then
`rangeSeqFamily X p` is nonempty. -/
theorem nonempty_rangeSeqFamily {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p) (hni : NonIsolatedAt X p) :
    (rangeSeqFamily X p).Nonempty :=
  nonempty_rangeSeqFamily_of_nhdsKernel_eq hFU (nhdsKernel_eq_singleton_of_t1At hT1) hni

private lemma eventually_notMem_of_injective_of_finite {X : Type*} {T : ℕ → X}
    (hT : Injective T) {F : Set X} (hF : F.Finite) :
    ∀ᶠ n in atTop, T n ∉ F := by
  obtain ⟨B, hB⟩ := (hF.preimage hT.injOn).bddAbove
  exact eventually_atTop.mpr ⟨B + 1, fun n hn hnF ↦ Nat.not_succ_le_self B (hn.trans (hB hnF))⟩

/-- Every set $M \in \mathrm{rangeSeqFamily}(X, p)$ is the range of an injective sequence in
`convergentSeqs X p`. -/
theorem exists_injective_convergentSeq_range_eq {X : Type*} [TopologicalSpace X] {p : X}
    {M : Set X} (hM : M ∈ rangeSeqFamily X p) :
    ∃ T : ℕ → X, Injective T ∧ Set.range T = M ∧ T ∈ convergentSeqs X p := by
  classical
  obtain ⟨_, hM_cnt, hM_inf, _⟩ := mem_rangeSeqFamily_iff.mp hM
  let e : ℕ ≃ M :=
    (@Denumerable.eqv M
      (@Denumerable.ofEncodableOfInfinite M
        (@Encodable.ofCountable M hM_cnt.to_subtype) hM_inf.to_subtype)).symm
  let T : ℕ → X := fun n ↦ (e n).1
  have hT_inj : Injective T := fun m n h ↦ e.injective (Subtype.ext h)
  have hT_range : Set.range T = M := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [T]⟩⟩
    rintro ⟨n, rfl⟩
    exact (e n).2
  have hT_conv : T ∈ convergentSeqs X p := by
    rw [mem_convergentSeqs_iff, tendsto_atTop']
    intro U hU
    have hMU : (M \ U).Finite := (mem_rangeSeqFamily_iff_nhds.mp hM).2.2.2 U hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_notMem_of_injective_of_finite hT_inj hMU)
    exact ⟨N, fun n hn ↦ by_contra fun hnU ↦ hN n hn ⟨(e n).2, hnU⟩⟩
  exact ⟨T, hT_inj, hT_range, hT_conv⟩

end RangeSeqFamily

/-! ### Building a minimal test set from a MAD family -/

section MADConstruction

/-- Two subsets $A, B \subseteq X \setminus \{p\}$ are **almost disjoint at $p$** if
$A \cap B$ is finite. -/
def AlmostDisjointAt (X : Type*) (p : X) (A B : Set X) : Prop :=
  A ⊆ {p}ᶜ ∧ B ⊆ {p}ᶜ ∧ (A ∩ B).Finite

/-- Definitional unfolding of `AlmostDisjointAt`. -/
theorem almostDisjointAt_def (X : Type*) (p : X) (A B : Set X) :
    AlmostDisjointAt X p A B = (A ⊆ {p}ᶜ ∧ B ⊆ {p}ᶜ ∧ (A ∩ B).Finite) :=
  rfl

/-- Characterization of `AlmostDisjointAt`. -/
@[simp, grind =]
theorem almostDisjointAt_iff {X : Type*} {p : X} {A B : Set X} :
    AlmostDisjointAt X p A B ↔ A ⊆ {p}ᶜ ∧ B ⊆ {p}ᶜ ∧ (A ∩ B).Finite :=
  Iff.rfl

/-- A subfamily $\mathcal{M} \subseteq \mathrm{rangeSeqFamily}(X, p)$ is a **maximal almost
disjoint family at $p$** if distinct members of $\mathcal{M}$ are almost disjoint at $p$ and
every $M \in \mathrm{rangeSeqFamily}(X, p)$ meets some member of $\mathcal{M}$ infinitely. -/
def IsMADFamilyAt (X : Type*) [TopologicalSpace X] (p : X) (ℳ : Set (Set X)) : Prop :=
  ℳ ⊆ rangeSeqFamily X p ∧
    (∀ M₁ ∈ ℳ, ∀ M₂ ∈ ℳ, M₁ ≠ M₂ → AlmostDisjointAt X p M₁ M₂) ∧
    (∀ M ∈ rangeSeqFamily X p, ∃ N ∈ ℳ, (M ∩ N).Infinite)

/-- Definitional unfolding of `IsMADFamilyAt`. -/
theorem isMADFamilyAt_def (X : Type*) [TopologicalSpace X] (p : X) (ℳ : Set (Set X)) :
    IsMADFamilyAt X p ℳ =
      (ℳ ⊆ rangeSeqFamily X p ∧
        (∀ M₁ ∈ ℳ, ∀ M₂ ∈ ℳ, M₁ ≠ M₂ → AlmostDisjointAt X p M₁ M₂) ∧
        (∀ M ∈ rangeSeqFamily X p, ∃ N ∈ ℳ, (M ∩ N).Infinite)) :=
  rfl

/-- Characterization of `IsMADFamilyAt`. -/
@[simp, grind =]
theorem isMADFamilyAt_iff {X : Type*} [TopologicalSpace X] {p : X} {ℳ : Set (Set X)} :
    IsMADFamilyAt X p ℳ ↔
      ℳ ⊆ rangeSeqFamily X p ∧
        (∀ M₁ ∈ ℳ, ∀ M₂ ∈ ℳ, M₁ ≠ M₂ → AlmostDisjointAt X p M₁ M₂) ∧
        (∀ M ∈ rangeSeqFamily X p, ∃ N ∈ ℳ, (M ∩ N).Infinite) :=
  Iff.rfl

/-- By Zorn's lemma, any pairwise almost disjoint subfamily of `rangeSeqFamily X p` extends to
a maximal almost disjoint family in `rangeSeqFamily X p`. -/
theorem exists_isMADFamilyAt_superset {X : Type*} [TopologicalSpace X] (p : X)
    {𝒜₀ : Set (Set X)} (h𝒜₀_sub : 𝒜₀ ⊆ rangeSeqFamily X p)
    (h𝒜₀_disj : ∀ M₁ ∈ 𝒜₀, ∀ M₂ ∈ 𝒜₀, M₁ ≠ M₂ → AlmostDisjointAt X p M₁ M₂) :
    ∃ ℳ : Set (Set X), IsMADFamilyAt X p ℳ ∧ 𝒜₀ ⊆ ℳ := by
  let 𝔄 : Set (Set (Set X)) :=
    {𝒜 : Set (Set X) |
      𝒜 ⊆ rangeSeqFamily X p ∧ ∀ M₁ ∈ 𝒜, ∀ M₂ ∈ 𝒜, M₁ ≠ M₂ → AlmostDisjointAt X p M₁ M₂}
  have h𝒜₀_mem : 𝒜₀ ∈ 𝔄 := ⟨h𝒜₀_sub, h𝒜₀_disj⟩
  have hub : ∀ c ⊆ 𝔄, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝔄, ∀ s ∈ c, s ⊆ ub := by
    intro c hc_sub hc_chain _
    refine ⟨⋃₀ c, ⟨?_, fun M₁ ⟨𝒜₁, h𝒜₁, hM₁⟩ M₂ ⟨𝒜₂, h𝒜₂, hM₂⟩ hne ↦ ?_⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro M ⟨𝒜, h𝒜, hM⟩
      exact (hc_sub h𝒜).1 hM
    · rcases hc_chain.total h𝒜₁ h𝒜₂ with h12 | h21
      · exact (hc_sub h𝒜₂).2 M₁ (h12 hM₁) M₂ hM₂ hne
      · exact (hc_sub h𝒜₁).2 M₁ hM₁ M₂ (h21 hM₂) hne
  obtain ⟨ℳ, hsub, hℳ_mem, hℳ_max⟩ := zorn_subset_nonempty 𝔄 hub 𝒜₀ h𝒜₀_mem
  refine ⟨ℳ, isMADFamilyAt_iff.mpr ⟨hℳ_mem.1, hℳ_mem.2, fun M hM ↦ ?_⟩, hsub⟩
  by_contra hnot
  push Not at hnot
  have h_ins_mem : insert M ℳ ∈ 𝔄 := by
    refine ⟨Set.insert_subset hM hℳ_mem.1, fun A hA B hB hAB ↦ ?_⟩
    have hA_sub : A ⊆ {p}ᶜ := (mem_rangeSeqFamily_iff.mp (Set.insert_subset hM hℳ_mem.1 hA)).1
    have hB_sub : B ⊆ {p}ᶜ := (mem_rangeSeqFamily_iff.mp (Set.insert_subset hM hℳ_mem.1 hB)).1
    rcases mem_insert_iff.mp hA with rfl | hAℳ <;> rcases mem_insert_iff.mp hB with rfl | hBℳ
    · exact False.elim (hAB rfl)
    · exact almostDisjointAt_iff.mpr ⟨hA_sub, hB_sub, hnot B hBℳ⟩
    · exact almostDisjointAt_iff.mpr ⟨hA_sub, hB_sub, Set.inter_comm A B ▸ hnot A hAℳ⟩
    · exact hℳ_mem.2 A hAℳ B hBℳ hAB
  have hM_mem : M ∈ ℳ :=
    hℳ_max h_ins_mem (Set.subset_insert M ℳ) (mem_insert M ℳ)
  have hM_fin : M.Finite := by simpa using hnot M hM_mem
  exact (mem_rangeSeqFamily_iff.mp hM).2.2.1 hM_fin

/-- By Zorn's lemma, there exists a maximal almost disjoint family in
`rangeSeqFamily X p`. -/
theorem exists_isMADFamilyAt (X : Type*) [TopologicalSpace X] (p : X) :
    ∃ ℳ : Set (Set X), IsMADFamilyAt X p ℳ := by
  obtain ⟨ℳ, hℳ, -⟩ := exists_isMADFamilyAt_superset p (Set.empty_subset _)
    fun _ h ↦ False.elim h
  exact ⟨ℳ, hℳ⟩

/-- Chosen injective sequence in `convergentSeqs X p` enumerating
$M \in \mathrm{rangeSeqFamily}(X, p)$. -/
noncomputable def seqOfRangeSeq {X : Type*} [TopologicalSpace X] {p : X} {M : Set X}
    (hM : M ∈ rangeSeqFamily X p) : ℕ → X :=
  Classical.choose (exists_injective_convergentSeq_range_eq hM)

/-- `seqOfRangeSeq hM` is injective. -/
theorem seqOfRangeSeq_injective {X : Type*} [TopologicalSpace X] {p : X} {M : Set X}
    (hM : M ∈ rangeSeqFamily X p) :
    Injective (seqOfRangeSeq hM) :=
  (Classical.choose_spec (exists_injective_convergentSeq_range_eq hM)).1

/-- The range of `seqOfRangeSeq hM` is $M$. -/
theorem range_seqOfRangeSeq {X : Type*} [TopologicalSpace X] {p : X} {M : Set X}
    (hM : M ∈ rangeSeqFamily X p) :
    Set.range (seqOfRangeSeq hM) = M :=
  (Classical.choose_spec (exists_injective_convergentSeq_range_eq hM)).2.1

/-- `seqOfRangeSeq hM` belongs to `convergentSeqs X p`. -/
theorem seqOfRangeSeq_mem_convergentSeqs {X : Type*} [TopologicalSpace X] {p : X} {M : Set X}
    (hM : M ∈ rangeSeqFamily X p) :
    seqOfRangeSeq hM ∈ convergentSeqs X p :=
  (Classical.choose_spec (exists_injective_convergentSeq_range_eq hM)).2.2

/-- The family of sequences $\{T^M : M \in \mathcal{M}\}$ associated with an enumeration
$T : \forall M \in \mathcal{M}, \mathbb{N} \to X$ of a family $\mathcal{M}$. -/
def madTestSetOfEnum {X : Type*} (ℳ : Set (Set X))
    (T : ∀ M ∈ ℳ, ℕ → X) : Set (ℕ → X) :=
  {S : ℕ → X | ∃ (M : Set X) (hM : M ∈ ℳ), S = T M hM}

/-- Definitional unfolding of `madTestSetOfEnum`. -/
theorem madTestSetOfEnum_def (X : Type*) (ℳ : Set (Set X))
    (T : ∀ M ∈ ℳ, ℕ → X) :
    madTestSetOfEnum ℳ T = {S : ℕ → X | ∃ (M : Set X) (hM : M ∈ ℳ), S = T M hM} :=
  rfl

/-- Membership characterization for `madTestSetOfEnum`. -/
@[simp, grind =]
theorem mem_madTestSetOfEnum_iff {X : Type*} {ℳ : Set (Set X)}
    {T : ∀ M ∈ ℳ, ℕ → X} {S : ℕ → X} :
    S ∈ madTestSetOfEnum ℳ T ↔ ∃ (M : Set X) (hM : M ∈ ℳ), S = T M hM :=
  Iff.rfl

/-- Canonical minimal test set $A_{\min}$ built from a MAD family $\mathcal{M}$ using
`seqOfRangeSeq`. -/
noncomputable def canonicalMinTestSet {X : Type*} [TopologicalSpace X] (p : X)
    {ℳ : Set (Set X)} (hℳ : IsMADFamilyAt X p ℳ) : Set (ℕ → X) :=
  madTestSetOfEnum ℳ (fun _ hM ↦ seqOfRangeSeq (hℳ.1 hM))

/-- Definitional unfolding of `canonicalMinTestSet`. -/
theorem canonicalMinTestSet_def (X : Type*) [TopologicalSpace X] (p : X)
    {ℳ : Set (Set X)} (hℳ : IsMADFamilyAt X p ℳ) :
    canonicalMinTestSet p hℳ = madTestSetOfEnum ℳ (fun _ hM ↦ seqOfRangeSeq (hℳ.1 hM)) :=
  rfl

/-- Membership characterization for `canonicalMinTestSet`. -/
@[simp, grind =]
theorem mem_canonicalMinTestSet_iff {X : Type*} [TopologicalSpace X] {p : X}
    {ℳ : Set (Set X)} (hℳ : IsMADFamilyAt X p ℳ) {S : ℕ → X} :
    S ∈ canonicalMinTestSet p hℳ ↔
      ∃ (M : Set X) (hM : M ∈ ℳ), S = seqOfRangeSeq (hℳ.1 hM) :=
  Iff.rfl

/-- When $X$ is Fréchet–Urysohn and $T_1$ at $p$, any enumeration of a MAD family in
`rangeSeqFamily X p` by convergent sequences with the prescribed ranges forms a test set. -/
theorem madTestSetOfEnum_mem_testSets {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p)
    {ℳ : Set (Set X)} (hℳ : IsMADFamilyAt X p ℳ)
    {T : ∀ M ∈ ℳ, ℕ → X}
    (hT_range : ∀ (M : Set X) (hM : M ∈ ℳ), Set.range (T M hM) = M)
    (hT_conv : ∀ (M : Set X) (hM : M ∈ ℳ), T M hM ∈ convergentSeqs X p) :
    madTestSetOfEnum ℳ T ∈ testSets X p := by
  rw [mem_testSets_iff]
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact hT_conv M hM
  · obtain ⟨S, hS⟩ := (mem_discontinuousAtSet_iff_nonempty_witnessSeqs hFU).mp hf
    obtain ⟨hS_conv, hS_not⟩ := mem_witnessSeqs_iff.mp hS
    rw [Metric.tendsto_nhds] at hS_not
    push Not at hS_not
    obtain ⟨ε, hε, hS_freq⟩ := hS_not
    have hex : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (f (S n)) (f p) := fun N ↦
      Filter.frequently_atTop.mp hS_freq N
    choose g hg using hex
    let φ : ℕ → ℕ := Nat.rec (g 0) fun _ k ↦ g (k + 1)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hg (φ k + 1)).1
    let R : ℕ → X := S ∘ φ
    have hR_dist : ∀ k, ε ≤ dist (f (R k)) (f p) := by
      intro k
      cases k with
      | zero => exact (hg 0).2
      | succ k => exact (hg (φ k + 1)).2
    have hR_ne : ∀ k, R k ≠ p := by
      intro k hk
      have hle := hR_dist k
      rw [hk, dist_self] at hle
      linarith
    have hR_lim : Tendsto R atTop (𝓝 p) :=
      (mem_convergentSeqs_iff.mp hS_conv).comp hφ_mono.tendsto_atTop
    have hR_mem : Set.range R ∈ rangeSeqFamily X p :=
      range_mem_rangeSeqFamily_of_tendsto (nhdsKernel_eq_singleton_of_t1At hT1) hR_ne hR_lim
    obtain ⟨M, hM, hRM_inf⟩ := hℳ.2.2 (Set.range R) hR_mem
    refine ⟨T M hM, mem_madTestSetOfEnum_iff.mpr ⟨M, hM, rfl⟩,
      mem_witnessSeqs_iff.mpr ⟨mem_convergentSeqs_iff.mp (hT_conv M hM), fun hlim ↦ ?_⟩⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim ε hε)
    let J : Set ℕ := {j : ℕ | T M hM j ∈ Set.range R ∩ M}
    have hJ_inf : J.Infinite := by
      intro hJ_fin
      apply hRM_inf
      refine (hJ_fin.image (T M hM)).subset fun y hy ↦ ?_
      have hyM : y ∈ Set.range (T M hM) := (hT_range M hM).symm ▸ hy.2
      obtain ⟨j, rfl⟩ := hyM
      exact ⟨j, hy, rfl⟩
    have hex_j : ∃ j ∈ J, N ≤ j := by
      by_contra hnot
      push Not at hnot
      exact hJ_inf ((Finset.range N).finite_toSet.subset fun j hj ↦
        Finset.mem_coe.mpr (Finset.mem_range.mpr (hnot j hj)))
    obtain ⟨j, hjJ, hjN⟩ := hex_j
    obtain ⟨k, hk⟩ := hjJ.1
    have hlt := hN j hjN
    have hle := hR_dist k
    rw [Function.comp_apply, ← hk] at hlt
    linarith

/-- When $X$ is Fréchet–Urysohn and $T_1$ at $p$, `canonicalMinTestSet p hℳ` is a test set. -/
theorem canonicalMinTestSet_mem_testSets {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p)
    {ℳ : Set (Set X)} (hℳ : IsMADFamilyAt X p ℳ) :
    canonicalMinTestSet p hℳ ∈ testSets X p :=
  madTestSetOfEnum_mem_testSets hFU hT1 hℳ
    (fun _ hM ↦ range_seqOfRangeSeq (hℳ.1 hM))
    (fun _ hM ↦ seqOfRangeSeq_mem_convergentSeqs (hℳ.1 hM))

/-- When $X$ is Fréchet–Urysohn and $T_1$ at $p$, any injective enumeration of a MAD family in
`rangeSeqFamily X p` by convergent sequences with the prescribed ranges is a minimal test set. -/
theorem isMinimalTestSet_madTestSetOfEnum {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p)
    {ℳ : Set (Set X)} (hℳ : IsMADFamilyAt X p ℳ)
    {T : ∀ M ∈ ℳ, ℕ → X}
    (hT_inj : ∀ (M : Set X) (hM : M ∈ ℳ), Injective (T M hM))
    (hT_range : ∀ (M : Set X) (hM : M ∈ ℳ), Set.range (T M hM) = M)
    (hT_conv : ∀ (M : Set X) (hM : M ∈ ℳ), T M hM ∈ convergentSeqs X p) :
    IsMinimalTestSet X p (madTestSetOfEnum ℳ T) := by
  classical
  rw [isMinimalTestSet_iff]
  refine ⟨madTestSetOfEnum_mem_testSets hFU hT1 hℳ hT_range hT_conv, fun B hB hBA ↦ ?_⟩
  by_contra hne
  have hnot_sub : ¬ madTestSetOfEnum ℳ T ⊆ B := fun hAB ↦ hne (Subset.antisymm hBA hAB)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨S₀, hS₀A, hS₀B⟩ := hnot_sub
  obtain ⟨M₀, hM₀, rfl⟩ := mem_madTestSetOfEnum_iff.mp hS₀A
  let h : X → ℝ := fun x ↦ if x ∈ M₀ then 1 else 0
  have hpM₀ : p ∉ M₀ := fun hp ↦ (mem_rangeSeqFamily_iff.mp (hℳ.1 hM₀)).1 hp rfl
  have hhp : h p = 0 := ite_eq_right hpM₀
  have hT₀_wit : T M₀ hM₀ ∈ witnessSeqs X p h := by
    refine mem_witnessSeqs_iff.mpr ⟨mem_convergentSeqs_iff.mp (hT_conv M₀ hM₀), fun hlim ↦ ?_⟩
    have hconst : h ∘ T M₀ hM₀ = fun _ ↦ 1 := by
      ext n
      have hnM₀ : T M₀ hM₀ n ∈ M₀ := (hT_range M₀ hM₀).subset (mem_range_self n)
      exact ite_eq_left hnM₀
    rw [hconst, hhp] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hh_discont : h ∈ discontinuousAtSet X p :=
    mem_discontinuousAtSet_of_mem_witnessSeqs hT₀_wit
  obtain ⟨S, hSB, hS_wit⟩ := (mem_testSets_iff.mp hB).2 h hh_discont
  obtain ⟨M, hM, rfl⟩ := mem_madTestSetOfEnum_iff.mp (hBA hSB)
  rcases eq_or_ne M M₀ with rfl | hMM₀
  · exact hS₀B hSB
  · have h_inter_fin : (M ∩ M₀).Finite := (almostDisjointAt_iff.mp (hℳ.2.1 M hM M₀ hM₀ hMM₀)).2.2
    have hev_not : ∀ᶠ n in atTop, T M hM n ∉ M₀ := by
      refine (eventually_notMem_of_injective_of_finite (hT_inj M hM) h_inter_fin).mono
        fun n hn hnM₀ ↦ ?_
      have hnM : T M hM n ∈ M := (hT_range M hM).subset (mem_range_self n)
      exact hn ⟨hnM, hnM₀⟩
    have hlim : Tendsto (h ∘ T M hM) atTop (𝓝 (h p)) := by
      rw [hhp]
      refine tendsto_const_nhds.congr' (hev_not.mono fun n hn ↦ ?_)
      exact (ite_eq_right hn).symm
    exact (mem_witnessSeqs_iff.mp hS_wit).2 hlim

/-- When $X$ is Fréchet–Urysohn and $T_1$ at $p$, `canonicalMinTestSet p hℳ` is a minimal test
set. -/
theorem isMinimalTestSet_canonicalMinTestSet {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p)
    {ℳ : Set (Set X)} (hℳ : IsMADFamilyAt X p ℳ) :
    IsMinimalTestSet X p (canonicalMinTestSet p hℳ) :=
  isMinimalTestSet_madTestSetOfEnum hFU hT1 hℳ
    (fun _ hM ↦ seqOfRangeSeq_injective (hℳ.1 hM))
    (fun _ hM ↦ range_seqOfRangeSeq (hℳ.1 hM))
    (fun _ hM ↦ seqOfRangeSeq_mem_convergentSeqs (hℳ.1 hM))

/-- Under the standing framework at $p$, there exists a nonempty minimal test set in
`testSets X p`. -/
theorem exists_nonempty_isMinimalTestSet {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p) (hni : NonIsolatedAt X p)
    (hDp : (discontinuousAtSet X p).Nonempty) :
    ∃ A : Set (ℕ → X), A.Nonempty ∧ IsMinimalTestSet X p A := by
  obtain ⟨M₀, hM₀⟩ := nonempty_rangeSeqFamily hFU hT1 hni
  obtain ⟨ℳ, hℳ, -⟩ := exists_isMADFamilyAt_superset p (Set.singleton_subset_iff.mpr hM₀)
    fun A hA B hB hAB ↦ False.elim (hAB ((Set.mem_singleton_iff.mp hA).trans
      (Set.mem_singleton_iff.mp hB).symm))
  have hmin := isMinimalTestSet_canonicalMinTestSet hFU hT1 hℳ
  have hne : canonicalMinTestSet p hℳ ≠ ∅ := fun hEq ↦
    empty_notMem_testSets hDp (hEq ▸ (isMinimalTestSet_iff.mp hmin).1)
  exact ⟨canonicalMinTestSet p hℳ, Set.nonempty_iff_ne_empty.mpr hne, hmin⟩

/-- Under the standing framework at $p$, there exists a minimal test set in `testSets X p`. -/
theorem exists_isMinimalTestSet {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p) (hni : NonIsolatedAt X p)
    (hDp : (discontinuousAtSet X p).Nonempty) :
    ∃ A : Set (ℕ → X), IsMinimalTestSet X p A := by
  obtain ⟨A, -, hmin⟩ := exists_nonempty_isMinimalTestSet hFU hT1 hni hDp
  exact ⟨A, hmin⟩

/-- Under the standing framework at $p$, there exists a good maximal chain in `testSets X p`. -/
theorem exists_isGoodMaxChain {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p) (hni : NonIsolatedAt X p)
    (hDp : (discontinuousAtSet X p).Nonempty) :
    ∃ 𝒞 : Set (Set (ℕ → X)), IsGoodMaxChain X p 𝒞 := by
  obtain ⟨A, hA_min⟩ := exists_isMinimalTestSet hFU hT1 hni hDp
  have h_sub : ({A} : Set (Set (ℕ → X))) ⊆ testSets X p :=
    Set.singleton_subset_iff.mpr (isMinimalTestSet_iff.mp hA_min).1
  have h_chain : IsChain (· ⊆ ·) ({A} : Set (Set (ℕ → X))) :=
    Set.subsingleton_singleton.isChain
  obtain ⟨𝒞, h𝒞_max, h𝒞_sub⟩ := exists_isMaxChainInTestSets_superset h_sub h_chain
  have hA_mem : A ∈ 𝒞 := h𝒞_sub (Set.mem_singleton A)
  have hsInter : ⋂₀ 𝒞 = A :=
    sInter_eq_of_isMinimalTestSet_of_mem_chain hA_min
      (isMaxChainInTestSets_iff.mp h𝒞_max).1
      (isMaxChainInTestSets_iff.mp h𝒞_max).2.1 hA_mem
  refine ⟨𝒞, isGoodMaxChain_iff.mpr ⟨h𝒞_max, ?_⟩⟩
  rw [hsInter]
  exact (isMinimalTestSet_iff.mp hA_min).1

end MADConstruction

/-! ### Non-$T_1$ spaces and the neighborhood kernel -/

section NonT1Spaces

/-- Every point $x$ in `nhdsKernel X p` defines a constant sequence converging to $p$. -/
theorem constSeq_mem_convergentSeqs_of_mem_nhdsKernel {X : Type*} [TopologicalSpace X] {p x : X}
    (hx : x ∈ nhdsKernel X p) :
    (fun _ : ℕ ↦ x) ∈ convergentSeqs X p := by
  rw [mem_convergentSeqs_iff, tendsto_atTop']
  intro U hU
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp hU
  exact ⟨0, fun _ _ ↦ hVU (mem_nhdsKernel_iff.mp hx V hVo hpV)⟩

/-- If $x \in \mathrm{nhdsKernel}(X, p)$ and $f(x) \neq f(p)$, then the constant sequence at $x$
belongs to `witnessSeqs X p f`. -/
theorem constSeq_mem_witnessSeqs_of_mem_nhdsKernel {X : Type*} [TopologicalSpace X] {p x : X}
    {f : X → ℝ} (hx : x ∈ nhdsKernel X p) (hfx : f x ≠ f p) :
    (fun _ : ℕ ↦ x) ∈ witnessSeqs X p f := by
  refine mem_witnessSeqs_iff.mpr ⟨mem_convergentSeqs_iff.mp
    (constSeq_mem_convergentSeqs_of_mem_nhdsKernel hx), fun hlim ↦ ?_⟩
  exact hfx (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- If $x \in \mathrm{nhdsKernel}(X, p)$ and $f(x) \neq f(p)$, then $f$ is discontinuous at $p$. -/
theorem mem_discontinuousAtSet_of_mem_nhdsKernel_ne {X : Type*} [TopologicalSpace X] {p x : X}
    {f : X → ℝ} (hx : x ∈ nhdsKernel X p) (hfx : f x ≠ f p) :
    f ∈ discontinuousAtSet X p :=
  mem_discontinuousAtSet_of_mem_witnessSeqs (constSeq_mem_witnessSeqs_of_mem_nhdsKernel hx hfx)

private def IndiscreteBool : Type := Bool

private instance : TopologicalSpace IndiscreteBool := ⊤

/-- There exist a non-$T_1$ topological space $X$, a point $p \in X$ with
$\{p\} \subsetneq \mathrm{nhdsKernel}(X, p)$, and a function $f : X \to \mathbb{R}$ that is
constant on `nhdsKernel X p` yet discontinuous at $p$. -/
theorem exists_nonT1_discontinuous_constOn_nhdsKernel :
    ∃ (X : Type) (_ : TopologicalSpace X) (p : X) (f : X → ℝ),
      ¬ T1At X p ∧
      ({p} : Set X) ⊂ nhdsKernel X p ∧
      (∀ x ∈ nhdsKernel X p, f x = f p) ∧
      (∀ x ∈ nhdsKernel X p, (fun _ : ℕ ↦ x) ∉ witnessSeqs X p f) ∧
      f ∈ discontinuousAtSet X p ∧
      ∃ T ∈ witnessSeqs X p f, ∀ n, T n ∉ nhdsKernel X p := by
  classical
  let X := ℝ × IndiscreteBool
  let bFalse : IndiscreteBool := false
  let bTrue : IndiscreteBool := true
  let p : X := ((0 : ℝ), bFalse)
  let q : X := ((0 : ℝ), bTrue)
  have hker_iff : ∀ x : X, x ∈ nhdsKernel X p ↔ x.1 = 0 := by
    intro ⟨r, b⟩
    refine ⟨fun hx ↦ ?_, fun hr ↦ ?_⟩
    · by_contra hr
      let U : Set X := ({r}ᶜ : Set ℝ) ×ˢ (Set.univ : Set IndiscreteBool)
      have hUo : IsOpen U := isOpen_compl_singleton.prod isOpen_univ
      have hpU : p ∈ U := ⟨Ne.symm hr, trivial⟩
      exact (mem_nhdsKernel_iff.mp hx U hUo hpU).1 rfl
    · rw [mem_nhdsKernel_iff]
      intro U hUo hpU
      obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hU₁₂⟩ := isOpen_prod_iff.mp hUo 0 bFalse hpU
      have hU₂_univ : U₂ = Set.univ := by
        rcases (TopologicalSpace.isOpen_top_iff U₂).mp hU₂ with h_empty | h_univ
        · rw [h_empty] at hp₂
          exact False.elim hp₂
        · exact h_univ
      have hxb : b ∈ U₂ := hU₂_univ ▸ trivial
      exact hU₁₂ ⟨hr ▸ hp₁, hxb⟩
  have hq_ker : q ∈ nhdsKernel X p := (hker_iff q).mpr rfl
  have hqp : q ≠ p := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have hnotT1 : ¬ T1At X p := by
    intro hT1
    have hEq := nhdsKernel_eq_singleton_of_t1At hT1
    have hq_mem : q ∈ nhdsKernel X p := hq_ker
    rw [hEq, Set.mem_singleton_iff] at hq_mem
    exact hqp hq_mem
  have hssub : ({p} : Set X) ⊂ nhdsKernel X p := by
    refine ⟨Set.singleton_subset_iff.mpr (self_mem_nhdsKernel p), fun hsub ↦ ?_⟩
    exact hqp (Set.mem_singleton_iff.mp (hsub hq_ker))
  let f : X → ℝ := fun x ↦ if x.1 = 0 then 0 else 1
  have hf_const : ∀ x ∈ nhdsKernel X p, f x = f p := by
    intro x hx
    have hx0 : x.1 = 0 := (hker_iff x).mp hx
    simp [f, p, hx0]
  have hf_not_const_wit : ∀ x ∈ nhdsKernel X p, (fun _ : ℕ ↦ x) ∉ witnessSeqs X p f := by
    intro x hx hwit
    have hconst : f ∘ (fun _ : ℕ ↦ x) = fun _ ↦ f p := by
      ext n
      exact hf_const x hx
    have hlim := (mem_witnessSeqs_iff.mp hwit).2
    rw [hconst] at hlim
    exact hlim tendsto_const_nhds
  let T : ℕ → X := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1), bFalse)
  have hT_not_ker : ∀ n, T n ∉ nhdsKernel X p := by
    intro n hn
    have h0 := (hker_iff (T n)).mp hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact one_div_ne_zero hpos.ne' h0
  have hT_wit : T ∈ witnessSeqs X p f := by
    refine mem_witnessSeqs_iff.mpr ⟨?_, fun hlim ↦ ?_⟩
    · have hprod : Tendsto T atTop (𝓝 (0 : ℝ) ×ˢ 𝓝 bFalse) :=
        tendsto_harmonicRecip.prodMk tendsto_const_nhds
      rwa [← nhds_prod_eq] at hprod
    · have hconst : f ∘ T = fun _ ↦ 1 := by
        ext n
        have hne : (T n).1 ≠ 0 := fun h0 ↦ hT_not_ker n ((hker_iff (T n)).mpr h0)
        exact ite_eq_right hne
      have hfp : f p = 0 := ite_eq_left rfl
      rw [hconst, hfp] at hlim
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  exact ⟨X, inferInstance, p, f, hnotT1, hssub, hf_const, hf_not_const_wit,
    mem_discontinuousAtSet_of_mem_witnessSeqs hT_wit, T, hT_wit, hT_not_ker⟩

end NonT1Spaces

end Papers.arxiv_2605_11397
