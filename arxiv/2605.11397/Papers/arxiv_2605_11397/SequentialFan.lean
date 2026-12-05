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

public import Mathlib.SetTheory.Cardinal.Continuum
public import PaperLib.Topology.TopologicalSpace.Sequences.FrechetUrysohn
public import Papers.arxiv_2605_11397.BadChain
public import Papers.arxiv_2605_11397.Defs
public import Papers.arxiv_2605_11397.MinimalTestSet

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Coexistence of Bad and Good Maximal Chains and the Sequential Fan Model

This module formalizes the coexistence of bad and good maximal chains and Subsection 4.3 of Gyuhyun
Lim, *"On minimal collections of sequences for testing continuity"* (`arXiv:2605.11397`),
establishing the coexistence of bad and good maximal chains under the standing framework and
analyzing the countable sequential fan $S_\omega$ as a concrete model of cardinal efficiency.

## Main declarations

- **Coexistence of bad and good maximal chains**: `exists_isBadMaxChain_and_isGoodMaxChain`.
- **Sequential fan spokes and standing framework**: `fanSpoke` with `fanSpoke_def`,
  `@[simp, grind =] mem_fanSpoke_iff`, `apex_notMem_fanSpoke`, `fanSpoke_subset_compl_apex`,
  `disjoint_fanSpoke`, `fanSpoke_inj`, `fanSpoke_countable`, `fanSpoke_infinite`, together with
  `frechetUrysohnAt_seqFan_apex`, `t1At_seqFan_apex`, `nonIsolatedAt_seqFan_apex`,
  `nonempty_discontinuousAtSet_seqFan_apex`, and
  `exists_isBadMaxChain_and_isGoodMaxChain_seqFan`.
- **Range family and MAD family on the sequential fan**: `mem_rangeSeqFamily_seqFan_iff` and
  `isMADFamilyAt_range_fanSpoke`.
- **Minimal test set and cardinal efficiency**: `fanRaySeq` with `fanRaySeq_def`,
  `@[simp, grind =] fanRaySeq_apply`, `fanRaySeq_injective`, `range_fanRaySeq`,
  `fanRaySeq_mem_convergentSeqs`, `fanRaySeq_inj`; `fanMinTestSet` with `fanMinTestSet_def`,
  `@[simp, grind =] mem_fanMinTestSet_iff`, `isMinimalTestSet_fanMinTestSet`,
  `mk_fanMinTestSet`, `strictMono_seqFan_mem_convergentSeqs`,
  `mk_convergentSeqs_seqFan_apex`, and `mk_fanMinTestSet_lt_mk_convergentSeqs`.

## Source correspondence

- `main.tex`:
  - Introduction: Theorem `\ref{thm:chains_exist_intro}`
    (`exists_isBadMaxChain_and_isGoodMaxChain`).
  - Subsection 4.3:
    - Sequential fan spokes $B_n$ and standing framework (`fanSpoke`,
      `frechetUrysohnAt_seqFan_apex`, `t1At_seqFan_apex`, `nonIsolatedAt_seqFan_apex`,
      `nonempty_discontinuousAtSet_seqFan_apex`, `exists_isBadMaxChain_and_isGoodMaxChain_seqFan`).
    - Proposition `\ref{prop:sequential_fan_IP}` (`mem_rangeSeqFamily_seqFan_iff`).
    - Proposition `\ref{prop:sequential_fan_MAD}` (`isMADFamilyAt_range_fanSpoke`).
    - Corollary `\ref{cor:sequential_fan_minimal}` (`fanRaySeq`, `fanMinTestSet`,
      `isMinimalTestSet_fanMinTestSet`, `mk_fanMinTestSet`,
      `strictMono_seqFan_mem_convergentSeqs`, `mk_convergentSeqs_seqFan_apex`,
      `mk_fanMinTestSet_lt_mk_convergentSeqs`).

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Filter Function Set Topology
open PaperLib

namespace Papers.arxiv_2605_11397

/-! ### Coexistence of bad and good maximal chains -/

section ChainCoexistence

/-- Under the standing framework at $p$, the poset of test sets at $p$ admits both a bad
maximal chain and a good maximal chain. -/
theorem exists_isBadMaxChain_and_isGoodMaxChain {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (hT1 : T1At X p) (hni : NonIsolatedAt X p)
    (hDp : (discontinuousAtSet X p).Nonempty) :
    ∃ 𝒞_bad 𝒞_good : Set (Set (ℕ → X)),
      IsBadMaxChain X p 𝒞_bad ∧ IsGoodMaxChain X p 𝒞_good := by
  obtain ⟨𝒞_bad, hbad⟩ := exists_isBadMaxChain hDp
  obtain ⟨𝒞_good, hgood⟩ := exists_isGoodMaxChain hFU hT1 hni hDp
  exact ⟨𝒞_bad, 𝒞_good, hbad, hgood⟩

end ChainCoexistence

/-! ### Sequential fan spokes and standing framework -/

section SequentialFanFramework

/-- The $n$-th spoke $B_n = \{x_{n, m} : m \in \mathbb{N}\}$ of the countable sequential fan
`SeqFan`. -/
def fanSpoke (n : ℕ) : Set SeqFan :=
  Set.range (SeqFan.pt n)

/-- Definitional unfolding of `fanSpoke`. -/
theorem fanSpoke_def (n : ℕ) : fanSpoke n = Set.range (SeqFan.pt n) :=
  rfl

/-- Membership characterization for `fanSpoke`. -/
@[simp, grind =]
theorem mem_fanSpoke_iff {n : ℕ} {x : SeqFan} :
    x ∈ fanSpoke n ↔ ∃ m : ℕ, SeqFan.pt n m = x :=
  Iff.rfl

/-- The apex `SeqFan.apex` does not belong to any spoke `fanSpoke n`. -/
theorem apex_notMem_fanSpoke (n : ℕ) : SeqFan.apex ∉ fanSpoke n := by
  rw [mem_fanSpoke_iff]
  rintro ⟨m, hm⟩
  exact SeqFan.pt_ne_apex n m hm

/-- Every spoke `fanSpoke n` is contained in `{SeqFan.apex}ᶜ`. -/
theorem fanSpoke_subset_compl_apex (n : ℕ) : fanSpoke n ⊆ {SeqFan.apex}ᶜ := by
  intro x hx hEq
  rw [Set.mem_singleton_iff.mp hEq] at hx
  exact apex_notMem_fanSpoke n hx

/-- Distinct spokes `fanSpoke m` and `fanSpoke n` are disjoint. -/
theorem disjoint_fanSpoke {m n : ℕ} (hmn : m ≠ n) : Disjoint (fanSpoke m) (fanSpoke n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  obtain ⟨j, rfl⟩ := mem_fanSpoke_iff.mp hxm
  obtain ⟨k, hk⟩ := mem_fanSpoke_iff.mp hxn
  exact hmn (SeqFan.pt_inj.mp hk).1.symm

/-- Two spokes `fanSpoke m` and `fanSpoke n` are equal if and only if $m = n$. -/
@[simp, grind =]
theorem fanSpoke_inj {m n : ℕ} : fanSpoke m = fanSpoke n ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hm : SeqFan.pt m 0 ∈ fanSpoke n := h ▸ mem_fanSpoke_iff.mpr ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := mem_fanSpoke_iff.mp hm
  exact (SeqFan.pt_inj.mp hk).1.symm

/-- Every spoke `fanSpoke n` is countable. -/
theorem fanSpoke_countable (n : ℕ) : (fanSpoke n).Countable := by
  rw [fanSpoke_def]
  exact Set.countable_range (SeqFan.pt n)

/-- Every spoke `fanSpoke n` is infinite. -/
theorem fanSpoke_infinite (n : ℕ) : (fanSpoke n).Infinite := by
  rw [fanSpoke_def]
  exact Set.infinite_range_of_injective fun _ _ h ↦ (SeqFan.pt_inj.mp h).2

/-- The sequential fan `SeqFan` is Fréchet–Urysohn at `SeqFan.apex`. -/
theorem frechetUrysohnAt_seqFan_apex : FrechetUrysohnAt SeqFan SeqFan.apex :=
  FrechetUrysohnSpace.frechetUrysohnAt SeqFan.apex

/-- The sequential fan `SeqFan` is $T_1$ at `SeqFan.apex`. -/
theorem t1At_seqFan_apex : T1At SeqFan SeqFan.apex :=
  t1At_of_t1Space SeqFan SeqFan.apex

/-- The apex `SeqFan.apex` is non-isolated in `SeqFan`. -/
theorem nonIsolatedAt_seqFan_apex : NonIsolatedAt SeqFan SeqFan.apex := by
  rw [nonIsolatedAt_iff]
  intro U hU
  obtain ⟨f, hf⟩ := SeqFan.mem_nhds_apex_iff.mp hU
  exact ⟨SeqFan.pt 0 (f 0), hf (SeqFan.mem_basicNbhd_pt.mpr le_rfl),
    SeqFan.pt_ne_apex 0 (f 0)⟩

/-- There exists a real-valued function on `SeqFan` discontinuous at `SeqFan.apex`. -/
theorem nonempty_discontinuousAtSet_seqFan_apex :
    (discontinuousAtSet SeqFan SeqFan.apex).Nonempty :=
  nonIsolatedAt_iff_nonempty_discontinuousAtSet.mp nonIsolatedAt_seqFan_apex

/-- At `SeqFan.apex`, there exist both a bad maximal chain and a good maximal chain in
`testSets SeqFan SeqFan.apex`. -/
theorem exists_isBadMaxChain_and_isGoodMaxChain_seqFan :
    ∃ 𝒞_bad 𝒞_good : Set (Set (ℕ → SeqFan)),
      IsBadMaxChain SeqFan SeqFan.apex 𝒞_bad ∧ IsGoodMaxChain SeqFan SeqFan.apex 𝒞_good :=
  exists_isBadMaxChain_and_isGoodMaxChain frechetUrysohnAt_seqFan_apex t1At_seqFan_apex
    nonIsolatedAt_seqFan_apex nonempty_discontinuousAtSet_seqFan_apex

end SequentialFanFramework

/-! ### Characterization of $\mathcal{I}_P$ and explicit MAD family on `SeqFan` -/

section SequentialFanMAD

private lemma exists_spoke_mem_of_ne_apex {x : SeqFan} (hx : x ≠ SeqFan.apex) :
    ∃ n : ℕ, x ∈ fanSpoke n := by
  rcases SeqFan.eq_pt_or_apex x with ⟨n, m, rfl⟩ | rfl
  · exact ⟨n, mem_fanSpoke_iff.mpr ⟨m, rfl⟩⟩
  · exact False.elim (hx rfl)

/-- A subset $M \subseteq S_\omega \setminus \{P\}$ belongs to
`rangeSeqFamily SeqFan SeqFan.apex` if and only if $M$ is countably infinite and contained in the
union of finitely many spokes. -/
theorem mem_rangeSeqFamily_seqFan_iff {M : Set SeqFan} (hM : M ⊆ {SeqFan.apex}ᶜ) :
    M ∈ rangeSeqFamily SeqFan SeqFan.apex ↔
      M.Countable ∧ M.Infinite ∧ ∃ F : Finset ℕ, M ⊆ ⋃ n ∈ F, fanSpoke n := by
  classical
  rw [mem_rangeSeqFamily_iff]
  refine ⟨fun ⟨_, hM_cnt, hM_inf, hM_fin⟩ ↦ ⟨hM_cnt, hM_inf, ?_⟩,
    fun ⟨hM_cnt, hM_inf, F, hMF⟩ ↦ ⟨hM, hM_cnt, hM_inf, fun U hUo hapex ↦ ?_⟩⟩
  · let J : Set ℕ := {n : ℕ | ∃ m : ℕ, SeqFan.pt n m ∈ M}
    by_cases hJ : J.Finite
    · refine ⟨hJ.toFinset, fun x hx ↦ ?_⟩
      obtain ⟨n, hxn⟩ := exists_spoke_mem_of_ne_apex (hM hx)
      obtain ⟨m, rfl⟩ := mem_fanSpoke_iff.mp hxn
      exact Set.mem_iUnion₂.mpr ⟨n, hJ.mem_toFinset.mpr ⟨m, hx⟩, hxn⟩
    · let f : ℕ → ℕ := fun n ↦
        if h : ∃ m : ℕ, SeqFan.pt n m ∈ M then Classical.choose h + 1 else 0
      let U : Set SeqFan := SeqFan.basicNbhd f
      have hMU_fin : (M \ U).Finite :=
        hM_fin U (SeqFan.isOpen_basicNbhd f) (SeqFan.apex_mem_basicNbhd f)
      have hJ_inf : Infinite J := (Set.infinite_coe_iff).mpr hJ
      have hMU_sub : Finite ↥(M \ U) := hMU_fin.to_subtype
      let g : J → ↥(M \ U) := fun n ↦
        ⟨SeqFan.pt n.1 (Classical.choose n.2),
          Classical.choose_spec n.2, fun hnU ↦ by
            have hle : f n.1 ≤ Classical.choose n.2 := SeqFan.mem_basicNbhd_pt.mp hnU
            have hfn : f n.1 = Classical.choose n.2 + 1 := dite_eq_left n.2
            omega⟩
      have hg_inj : Injective g := fun n₁ n₂ h ↦
        Subtype.ext (SeqFan.pt_inj.mp (Subtype.ext_iff.mp h)).1
      exact False.elim ((Infinite.of_injective g hg_inj).false)
  · obtain ⟨f, hfU⟩ := SeqFan.isOpen_iff_basicNbhd.mp hUo hapex
    let S : Finset (ℕ × ℕ) := F ×ˢ Finset.range (F.sup f)
    refine (S.finite_toSet.image fun p : ℕ × ℕ ↦ SeqFan.pt p.1 p.2).subset ?_
    rintro x ⟨hxM, hxU⟩
    obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp (hMF hxM)
    obtain ⟨m, rfl⟩ := mem_fanSpoke_iff.mp hxn
    have hm_lt : m < f n :=
      Nat.lt_of_not_le fun hle ↦ hxU (hfU (SeqFan.mem_basicNbhd_pt.mpr hle))
    exact ⟨(n, m), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨hnF, Finset.mem_range.mpr (lt_of_lt_of_le hm_lt (Finset.le_sup hnF))⟩), rfl⟩

/-- The family `{fanSpoke n | n : ℕ}` of all spokes is a maximal almost disjoint family in
`rangeSeqFamily SeqFan SeqFan.apex`. -/
theorem isMADFamilyAt_range_fanSpoke :
    IsMADFamilyAt SeqFan SeqFan.apex (Set.range fanSpoke) := by
  rw [isMADFamilyAt_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [mem_rangeSeqFamily_seqFan_iff (fanSpoke_subset_compl_apex n)]
    exact ⟨fanSpoke_countable n, fanSpoke_infinite n,
      ⟨{n}, fun x hx ↦ Set.mem_iUnion₂.mpr ⟨n, Finset.mem_singleton_self n, hx⟩⟩⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg fanSpoke h)
    rw [almostDisjointAt_iff]
    refine ⟨fanSpoke_subset_compl_apex m, fanSpoke_subset_compl_apex n, ?_⟩
    rw [(disjoint_fanSpoke hmn).inter_eq]
    exact Set.finite_empty
  · intro M hM
    have hM_sub : M ⊆ {SeqFan.apex}ᶜ := (mem_rangeSeqFamily_iff.mp hM).1
    obtain ⟨_, hM_inf, F, hMF⟩ := (mem_rangeSeqFamily_seqFan_iff hM_sub).mp hM
    by_contra hnot
    push Not at hnot
    have hM_eq : M ⊆ ⋃ n ∈ F, M ∩ fanSpoke n := by
      intro x hx
      obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp (hMF hx)
      exact Set.mem_iUnion₂.mpr ⟨n, hnF, hx, hxn⟩
    have hfin : (⋃ n ∈ F, M ∩ fanSpoke n).Finite :=
      F.finite_toSet.biUnion fun n _ ↦ hnot (fanSpoke n) ⟨n, rfl⟩
    exact hM_inf (hfin.subset hM_eq)

end SequentialFanMAD

/-! ### Minimal test set on `SeqFan` and cardinal efficiency -/

section SequentialFanMinimal

/-- The canonical sequence $T_n(k) = x_{n, k}$ enumerating the $n$-th spoke of `SeqFan`. -/
def fanRaySeq (n : ℕ) : ℕ → SeqFan :=
  SeqFan.pt n

/-- Definitional unfolding of `fanRaySeq`. -/
theorem fanRaySeq_def (n : ℕ) : fanRaySeq n = SeqFan.pt n :=
  rfl

/-- Evaluation of `fanRaySeq`. -/
@[simp, grind =]
theorem fanRaySeq_apply (n k : ℕ) : fanRaySeq n k = SeqFan.pt n k :=
  rfl

/-- For each $n \in \mathbb{N}$, the canonical sequence `fanRaySeq n` is injective. -/
theorem fanRaySeq_injective (n : ℕ) : Injective (fanRaySeq n) :=
  fun _ _ h ↦ (SeqFan.pt_inj.mp h).2

/-- The range of `fanRaySeq n` is the $n$-th spoke `fanSpoke n`. -/
theorem range_fanRaySeq (n : ℕ) : Set.range (fanRaySeq n) = fanSpoke n :=
  (fanSpoke_def n).symm

/-- Each canonical spoke sequence `fanRaySeq n` converges to `SeqFan.apex`. -/
theorem fanRaySeq_mem_convergentSeqs (n : ℕ) :
    fanRaySeq n ∈ convergentSeqs SeqFan SeqFan.apex :=
  mem_convergentSeqs_iff.mpr (SeqFan.tendsto_pt_atTop_apex n)

/-- Two canonical spoke sequences `fanRaySeq m` and `fanRaySeq n` are equal if and only if
$m = n$. -/
@[simp, grind =]
theorem fanRaySeq_inj {m n : ℕ} : fanRaySeq m = fanRaySeq n ↔ m = n :=
  ⟨fun h ↦ (SeqFan.pt_inj.mp (congrFun h 0)).1, fun h ↦ h ▸ rfl⟩

/-- The canonical minimal test set $A_{\min}^{\mathrm{fan}} = \{T_n : n \in \mathbb{N}\}$ on
`SeqFan`. -/
def fanMinTestSet : Set (ℕ → SeqFan) :=
  Set.range fanRaySeq

/-- Definitional unfolding of `fanMinTestSet`. -/
theorem fanMinTestSet_def : fanMinTestSet = Set.range fanRaySeq :=
  rfl

/-- Membership characterization for `fanMinTestSet`. -/
@[simp, grind =]
theorem mem_fanMinTestSet_iff {T : ℕ → SeqFan} :
    T ∈ fanMinTestSet ↔ ∃ n : ℕ, fanRaySeq n = T :=
  Iff.rfl

/-- The family `fanMinTestSet` is a minimal test set in `testSets SeqFan SeqFan.apex`. -/
theorem isMinimalTestSet_fanMinTestSet :
    IsMinimalTestSet SeqFan SeqFan.apex fanMinTestSet := by
  classical
  let T : ∀ M ∈ Set.range fanSpoke, ℕ → SeqFan :=
    fun _ hM ↦ fanRaySeq (Classical.choose hM)
  have h_eq : madTestSetOfEnum (Set.range fanSpoke) T = fanMinTestSet := by
    ext S
    rw [mem_madTestSetOfEnum_iff, mem_fanMinTestSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨M, hM, rfl⟩
      exact ⟨Classical.choose hM, rfl⟩
    · rintro ⟨n, rfl⟩
      have hM : fanSpoke n ∈ Set.range fanSpoke := ⟨n, rfl⟩
      exact ⟨fanSpoke n, hM,
        congrArg fanRaySeq (fanSpoke_inj.mp (Classical.choose_spec hM)).symm⟩
  rw [← h_eq]
  exact isMinimalTestSet_madTestSetOfEnum frechetUrysohnAt_seqFan_apex t1At_seqFan_apex
    isMADFamilyAt_range_fanSpoke
    (fun _ hM ↦ fanRaySeq_injective (Classical.choose hM))
    (fun _ hM ↦ (range_fanRaySeq (Classical.choose hM)).trans (Classical.choose_spec hM))
    (fun _ hM ↦ fanRaySeq_mem_convergentSeqs (Classical.choose hM))

/-- The minimal test set `fanMinTestSet` has cardinality $\aleph_0$. -/
theorem mk_fanMinTestSet : #fanMinTestSet = ℵ₀ := by
  simpa [fanMinTestSet_def] using
    Cardinal.mk_range_eq_of_injective (fun _ _ ↦ fanRaySeq_inj.mp)

/-- Every strictly increasing subsequence along the first spoke converges to `SeqFan.apex`. -/
theorem strictMono_seqFan_mem_convergentSeqs {a : ℕ → ℕ} (ha : StrictMono a) :
    (fun k ↦ SeqFan.pt 0 (a k)) ∈ convergentSeqs SeqFan SeqFan.apex :=
  mem_convergentSeqs_iff.mpr ((SeqFan.tendsto_pt_atTop_apex 0).comp ha.tendsto_atTop)

/-- The full family `convergentSeqs SeqFan SeqFan.apex` has cardinality $2^{\aleph_0}$. -/
theorem mk_convergentSeqs_seqFan_apex :
    #(convergentSeqs SeqFan SeqFan.apex) = 2 ^ ℵ₀ := by
  refine le_antisymm ?_ ?_
  · calc #(convergentSeqs SeqFan SeqFan.apex)
        ≤ #(ℕ → SeqFan) := Cardinal.mk_set_le _
      _ = (#SeqFan) ^ ℵ₀ := by simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat]
      _ ≤ ℵ₀ ^ ℵ₀ := Cardinal.power_le_power_right Cardinal.mk_le_aleph0
      _ = 2 ^ ℵ₀ := Cardinal.aleph0_power_aleph0
  · let step : Bool → ℕ := fun b ↦ if b then 2 else 1
    have hstep_pos : ∀ b, 0 < step b := by decide
    have hstep_inj : Injective step := by decide
    let a : (ℕ → Bool) → ℕ → ℕ :=
      fun b ↦ Nat.rec (step (b 0)) fun k prev ↦ prev + step (b (k + 1))
    have ha_mono : ∀ b, StrictMono (a b) := fun b ↦
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_add_of_pos_right (hstep_pos (b (k + 1)))
    let φ : (ℕ → Bool) → ↥(convergentSeqs SeqFan SeqFan.apex) :=
      fun b ↦ ⟨fun k ↦ SeqFan.pt 0 (a b k), strictMono_seqFan_mem_convergentSeqs (ha_mono b)⟩
    have hφ_inj : Injective φ := by
      intro b₁ b₂ h
      have ha_eq : ∀ k, a b₁ k = a b₂ k := fun k ↦
        (SeqFan.pt_inj.mp (congrFun (Subtype.ext_iff.mp h) k)).2
      ext k
      cases k with
      | zero => exact hstep_inj (ha_eq 0)
      | succ k =>
        have hadd : a b₁ k + step (b₁ (k + 1)) = a b₂ k + step (b₂ (k + 1)) := ha_eq (k + 1)
        rw [ha_eq k] at hadd
        exact hstep_inj (add_left_cancel hadd)
    calc (2 ^ ℵ₀ : Cardinal.{0})
        = #(ℕ → Bool) := by simp
      _ ≤ #(convergentSeqs SeqFan SeqFan.apex) := Cardinal.mk_le_of_injective hφ_inj

/-- In `SeqFan`, the minimal test set `fanMinTestSet` has strictly smaller cardinality than
`convergentSeqs SeqFan SeqFan.apex`. -/
theorem mk_fanMinTestSet_lt_mk_convergentSeqs :
    #fanMinTestSet < #(convergentSeqs SeqFan SeqFan.apex) := by
  rw [mk_fanMinTestSet, mk_convergentSeqs_seqFan_apex]
  exact Cardinal.aleph0_lt_continuum

end SequentialFanMinimal

end Papers.arxiv_2605_11397
