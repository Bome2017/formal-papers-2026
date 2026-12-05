module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reznichenko E. A., Sadovnichiy Yu., "A New
   Approach to Universal Measurability", arXiv:2609.14414, https://arxiv.org/abs/2609.14414.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14414.MeasureProperties
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

/-!
# Universal $\tau$-Measurability, Rudin--Knowles, and Universal Measure Zero Spaces

Formalizes §1.2 of Reznichenko--Sadovnichiy (`gums-en-corrected.tex`, lines 609--636,
`arXiv:2609.14414v2`) under standard Lean axioms:

1. **Rudin--Knowles theorem on compact Hausdorff spaces**: a compact Hausdorff space $K$ is
   scattered if and only if every Radon probability measure (equivalently, every finite signed
   Radon measure) on $K$ concentrates on a countable subset.
2. **Characterization of universal $\tau$-measurability (Theorem `t:gum:1`)**: a Tychonoff space
   $X$ is universally $\tau$-measurable ($M_\tau(X) = M_R(X)$) if and only if $X$ is
   $\mu$-measurable in $\beta X$ for every $\mu \in P(\beta X)$, if and only if $X$ is
   $\mu$-measurable in $Y$ for every $\mu \in P(\beta Y)$ under some (equivalently, every)
   topological embedding $X \hookrightarrow Y$ into a Tychonoff space $Y$.
3. **Universal measure zero characterizations (Propositions `p:umnR` and `p:umnR-ast`)**: a
   Tychonoff space $X$ is universally $R$-measure zero if and only if every compact subset of $X$
   is scattered; for $p \in \{a, \sigma, \tau\}$, $X$ is universally $p$-measure zero if and
   only if $X$ is universally $p$-measurable and every compact subset of $X$ is scattered.

## Main declarations

- `Papers.arxiv_2609_14414.rudin_knowles_compact`,
  `Papers.arxiv_2609_14414.rudin_knowles_compact_signed`: Rudin--Knowles theorem on compact
  Hausdorff spaces.
- `Papers.arxiv_2609_14414.universallyTauMeasurable_nullMeasurable_any_embedding`,
  `Papers.arxiv_2609_14414.tfae_universallyTauMeasurable`: Theorem `t:gum:1`.
- `Papers.arxiv_2609_14414.universallyRMeasureZero_iff_forall_compact_isScattered`: Proposition
  `p:umnR`.
- `Papers.arxiv_2609_14414.universallyPMeasureZero_iff`: Proposition `p:umnR-ast`.

## Source correspondence

- `gums-en-corrected.tex` (§1.2, `L609-636`,
  `arXiv:2609.14414v2`).
-/

public section

namespace Papers.arxiv_2609_14414

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

universe u v

/-! ### 1. Borel, compactification, and regularity helpers -/

section Helpers

private lemma stoneCech_isEmpty_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsEmpty (StoneCech X) := by
  refine ⟨fun z ↦ ?_⟩
  have hemp : (Set.univ : Set (StoneCech X)) = ∅ := by
    rw [← denseRange_stoneCechUnit.closure_range, range_eq_empty, closure_empty]
  exact (Set.eq_empty_iff_forall_notMem.mp hemp z) (Set.mem_univ z)

private lemma variation_univ_eq_one_of_prob {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {ν : MeasureDual K} (hν : ν ∈ probMeasures K) :
    measureDualVariation K ν Set.univ = 1 := by
  let : MeasurableSpace K := borel K
  have h1 := norm_measureDualToStrong_eq_variation K ν
  rw [norm_eq_apply_one_of_mem_nonnegMeasures ((mem_probMeasures_iff K).mp hν).1,
    ((mem_probMeasures_iff K).mp hν).2] at h1
  exact (ENNReal.toReal_eq_one_iff _).mp h1.symm

private lemma measureToDual_mem_nonnegMeasures {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (ν : @Measure K (borel K)) [IsFiniteMeasure ν] :
    measureToDual K ν ∈ nonnegMeasures K :=
  (mem_nonnegMeasures_iff K).mpr fun f hf ↦ by
    let : MeasurableSpace K := borel K
    rw [measureToDual_apply]
    exact integral_nonneg fun x ↦ hf x

private lemma measureDualVariation_measureToDual {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (ν : @Measure K (borel K)) [IsFiniteMeasure ν]
    (hν : let _ : MeasurableSpace K := borel K; ν.Regular) :
    measureDualVariation K (measureToDual K ν) = ν := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : (measureDualToSignedMeasure K (measureToDual K ν)).variation.Regular :=
    regular_variation_measureDualToSignedMeasure K _
  have : (ν.toSignedMeasure).variation.Regular := by
    rw [Measure.variation_toSignedMeasure]
    exact hν
  have hclm : VectorMeasure.integralContinuousMap
        (measureDualToSignedMeasure K (measureToDual K ν)) =
      VectorMeasure.integralContinuousMap ν.toSignedMeasure := by
    ext f
    rw [integralContinuousMap_measureDualToSignedMeasure, measureDualToStrong_apply,
      measureToDual_apply, integralContinuousMap_toSignedMeasure]
  rw [measureDualVariation_def, integralContinuousMap_injective hclm,
    Measure.variation_toSignedMeasure]

private lemma regular_comap_of_isClosedEmbedding {L Z : Type*} [TopologicalSpace L]
    [TopologicalSpace Z] [T2Space Z] {i : L → Z}
    (hi : Topology.IsClosedEmbedding i) (ν : @Measure Z (borel Z)) [IsFiniteMeasure ν]
    (hν : let _ : MeasurableSpace Z := borel Z; ν.Regular) :
    let _ : MeasurableSpace L := borel L
    let _ : MeasurableSpace Z := borel Z
    (ν.comap i).Regular := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have hme : MeasurableEmbedding i := hi.measurableEmbedding
  have : IsFiniteMeasure (ν.comap i) :=
    ⟨by
      rw [hme.comap_apply]
      exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top ν _)⟩
  have : (ν.comap i).OuterRegular := Measure.OuterRegular.comap' ν hi.continuous hme
  refine ⟨fun U₀ hU₀ r hr ↦ ?_⟩
  rw [hme.comap_apply] at hr
  obtain ⟨U, hUo, rfl⟩ := hi.isInducing.isOpen_iff.mp hU₀
  rw [Set.image_preimage_eq_inter_range] at hr
  let ν₀ : Measure Z := ν.restrict (Set.range i)
  have hν₀_reg : ν₀.Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top ν (Set.range i))
  have hr' : r < ν₀ U := by rwa [Measure.restrict_apply hUo.measurableSet]
  obtain ⟨M, hMU, hMc, hMr⟩ := hUo.exists_lt_isCompact hr'
  rw [Measure.restrict_apply hMc.isClosed.measurableSet] at hMr
  have hM'c : IsCompact (M ∩ Set.range i) := hMc.inter_right hi.isClosed_range
  refine ⟨i ⁻¹' (M ∩ Set.range i), fun x hx ↦ hMU hx.1,
    hi.isInducing.isCompact_preimage' hM'c Set.inter_subset_right, ?_⟩
  rw [hme.comap_apply, Set.image_preimage_eq_inter_range,
    Set.inter_eq_left.mpr Set.inter_subset_right]
  exact hMr

end Helpers

/-! ### 2. Rudin--Knowles theorem on compact Hausdorff spaces -/

section RudinKnowles

private lemma scattered_finite_regular_concentrates_countable {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (hK : TopologicalSpace.IsScatteredSpace K)
    (ν : @Measure K (borel K)) [IsFiniteMeasure ν]
    (hν : let _ : MeasurableSpace K := borel K; ν.Regular) :
    ∃ C : Set K, C.Countable ∧ ν Cᶜ = 0 := by
  classical
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let C : Set K := Measure.positiveSingletons ν
  have hC_cnt : C.Countable := Measure.countable_positiveSingletons ν
  refine ⟨C, hC_cnt, ?_⟩
  let ν₀ : Measure K := Measure.diffusePart ν
  have hν₀_def : ν₀ = ν.restrict Cᶜ := Measure.diffusePart_def ν
  have hν₀_reg : ν₀.Regular := by
    rw [hν₀_def]
    exact Measure.Regular.restrict_of_measure_ne_top (measure_ne_top ν Cᶜ)
  let F : Set K := {x : K | ∀ U : Set K, IsOpen U → x ∈ U → ν₀ U ≠ 0}
  have hFc_open : IsOpen Fᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    simp only [Set.mem_compl_iff, F, Set.mem_ofPred_eq, not_forall, not_not] at hx
    rcases hx with ⟨U, hUo, hxU, hU0⟩
    refine ⟨U, fun y hyU hyF ↦ (hyF U hUo hyU) hU0, hUo, hxU⟩
  have hν₀_Fc : ν₀ Fᶜ = 0 := by
    rw [hFc_open.measure_eq_iSup_isCompact ν₀]
    refine ENNReal.iSup_eq_zero.mpr fun L ↦ ENNReal.iSup_eq_zero.mpr fun hLF ↦
      ENNReal.iSup_eq_zero.mpr fun hLc ↦ ?_
    have hex : ∀ x : K, x ∈ L → ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ν₀ U = 0 := fun x hxL ↦ by
      have hxFc : x ∈ Fᶜ := hLF hxL
      simp only [Set.mem_compl_iff, F, Set.mem_ofPred_eq, not_forall, not_not] at hxFc
      rcases hxFc with ⟨U, hUo, hxU, hU0⟩
      exact ⟨U, hUo, hxU, hU0⟩
    choose U hUo hxU hU0 using fun x : ↥L ↦ hex x.1 x.2
    obtain ⟨t, ht_cov⟩ := hLc.elim_finite_subcover (fun x : ↥L ↦ U x) (fun x ↦ hUo x)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
    refine le_antisymm ?_ bot_le
    calc ν₀ L ≤ ν₀ (⋃ x ∈ t, U x) := measure_mono ht_cov
      _ ≤ ∑ x ∈ t, ν₀ (U x) := measure_biUnion_finset_le t (fun x ↦ U x)
      _ = 0 := Finset.sum_eq_zero fun x _ ↦ hU0 x
  by_contra hne
  have hν₀_univ : ν₀ Set.univ ≠ 0 := by
    rw [hν₀_def, Measure.restrict_apply_univ]
    exact hne
  have hF_ne : F.Nonempty := by
    by_contra hFe
    rw [Set.not_nonempty_iff_eq_empty] at hFe
    have hFc_univ : Fᶜ = Set.univ := by rw [hFe, Set.compl_empty]
    rw [hFc_univ] at hν₀_Fc
    exact hν₀_univ hν₀_Fc
  obtain ⟨x₀, hx₀F, U, hUo, hUF⟩ := (isScatteredSpace_iff.mp hK) F hF_ne
  have hx₀U : x₀ ∈ U := by
    have hmem : x₀ ∈ ({x₀} : Set K) := Set.mem_singleton x₀
    rw [← hUF] at hmem
    exact hmem.1
  have hUsdiff : U \ {x₀} ⊆ Fᶜ := fun y ⟨hyU, hyx⟩ hyF ↦
    hyx (Set.mem_singleton_iff.mp (hUF ▸ ⟨hyU, hyF⟩))
  have hν₀_sdiff : ν₀ (U \ {x₀}) = 0 := le_antisymm ((measure_mono hUsdiff).trans_eq hν₀_Fc) bot_le
  have hν₀_pt : ν₀ {x₀} = 0 := Measure.diffusePart_apply_singleton ν x₀
  have hν₀_U : ν₀ U = 0 := by
    refine le_antisymm ?_ bot_le
    calc ν₀ U ≤ ν₀ ((U \ {x₀}) ∪ {x₀}) := measure_mono fun y hy ↦
          if hyx : y = x₀ then Or.inr hyx else Or.inl ⟨hy, hyx⟩
      _ ≤ ν₀ (U \ {x₀}) + ν₀ {x₀} := measure_union_le _ _
      _ = 0 := by rw [hν₀_sdiff, hν₀_pt, add_zero]
  exact hx₀F U hUo hx₀U hν₀_U

private lemma split_open_inter_perfect {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {P U : Set K}
    (hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
      ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P)
    (hU : IsOpen U) (hne : (U ∩ P).Nonempty) :
    ∃ W₀ W₁ : Set K,
      IsOpen W₀ ∧ IsOpen W₁ ∧ (W₀ ∩ P).Nonempty ∧ (W₁ ∩ P).Nonempty ∧
        closure W₀ ⊆ U ∧ closure W₁ ⊆ U ∧ Disjoint (closure W₀) (closure W₁) := by
  obtain ⟨x₀, x₁, hne_x, hx₀, hx₁⟩ := hP_perfect U hU hne
  obtain ⟨V₀, V₁, hV₀o, hV₁o, hx₀V, hx₁V, hdisj⟩ := t2_separation hne_x
  have hshrink : ∀ (x : K) (V : Set K), IsOpen V → x ∈ V ∩ U →
      ∃ W : Set K, IsOpen W ∧ x ∈ W ∧ closure W ⊆ V ∩ U := fun x V hVo hxVU ↦ by
    obtain ⟨W, ⟨hxW, hWo⟩, hWsub⟩ :=
      (hasBasis_opens_closure x).mem_iff.mp ((hVo.inter hU).mem_nhds hxVU)
    exact ⟨W, hWo, hxW, hWsub⟩
  obtain ⟨W₀, hW₀o, hx₀W, hW₀sub⟩ := hshrink x₀ V₀ hV₀o ⟨hx₀V, hx₀.1⟩
  obtain ⟨W₁, hW₁o, hx₁W, hW₁sub⟩ := hshrink x₁ V₁ hV₁o ⟨hx₁V, hx₁.1⟩
  exact ⟨W₀, W₁, hW₀o, hW₁o, ⟨x₀, hx₀W, hx₀.2⟩, ⟨x₁, hx₁W, hx₁.2⟩,
    hW₀sub.trans Set.inter_subset_right, hW₁sub.trans Set.inter_subset_right,
    hdisj.mono (hW₀sub.trans Set.inter_subset_left) (hW₁sub.trans Set.inter_subset_left)⟩

private structure CantorCell (K : Type*) [TopologicalSpace K] (P : Set K) where
  openSet : Set K
  isOpen_openSet : IsOpen openSet
  inter_nonempty : (openSet ∩ P).Nonempty

private noncomputable def cantorStep {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {P : Set K}
    (hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
      ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P)
    (c : CantorCell K P) (b : Bool) : CantorCell K P :=
  let h := split_open_inter_perfect hP_perfect c.isOpen_openSet c.inter_nonempty
  if b then
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.2.1⟩
  else
    ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2.1⟩

private lemma cantorStep_closure_subset {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {P : Set K}
    (hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
      ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P)
    (c : CantorCell K P) (b : Bool) :
    closure (cantorStep hP_perfect c b).openSet ⊆ c.openSet := by
  dsimp only [cantorStep]
  cases b
  · exact (split_open_inter_perfect hP_perfect c.isOpen_openSet
      c.inter_nonempty).choose_spec.choose_spec.2.2.2.2.1
  · exact (split_open_inter_perfect hP_perfect c.isOpen_openSet
      c.inter_nonempty).choose_spec.choose_spec.2.2.2.2.2.1

private lemma cantorStep_disjoint {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {P : Set K}
    (hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
      ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P)
    (c : CantorCell K P) :
    Disjoint (closure (cantorStep hP_perfect c false).openSet)
      (closure (cantorStep hP_perfect c true).openSet) := by
  dsimp only [cantorStep]
  exact (split_open_inter_perfect hP_perfect c.isOpen_openSet
    c.inter_nonempty).choose_spec.choose_spec.2.2.2.2.2.2

private noncomputable def cantorTree {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {P : Set K}
    (hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
      ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P)
    (hP_ne : P.Nonempty) : ∀ n : ℕ, (Fin n → Bool) → CantorCell K P
  | 0, _ => ⟨Set.univ, isOpen_univ, by simpa using hP_ne⟩
  | n + 1, s => cantorStep hP_perfect (cantorTree hP_perfect hP_ne n (Fin.init s)) (s (Fin.last n))

private lemma cantorTree_closure_succ_subset {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {P : Set K}
    (hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
      ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P)
    (hP_ne : P.Nonempty) (n : ℕ) (s : Fin (n + 1) → Bool) :
    closure (cantorTree hP_perfect hP_ne (n + 1) s).openSet ⊆
      (cantorTree hP_perfect hP_ne n (Fin.init s)).openSet :=
  cantorStep_closure_subset hP_perfect _ _

private lemma cantorTree_closure_mono_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {P : Set K}
    (hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
      ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P)
    (hP_ne : P.Nonempty) {n m : ℕ} (hnm : n ≤ m) (s : Fin m → Bool) :
    closure (cantorTree hP_perfect hP_ne m s).openSet ⊆
      closure (cantorTree hP_perfect hP_ne n fun i ↦ s (Fin.castLE hnm i)).openSet := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp hnm
    exact Subset.rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact Subset.rfl
    · have hnm' : n ≤ m := Nat.lt_succ_iff.mp hlt
      have h1 : closure (cantorTree hP_perfect hP_ne (m + 1) s).openSet ⊆
          closure (cantorTree hP_perfect hP_ne m (Fin.init s)).openSet :=
        (cantorTree_closure_succ_subset hP_perfect hP_ne m s).trans subset_closure
      exact h1.trans (ih hnm' (Fin.init s))

private lemma cantorTree_pairwise_disjoint {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {P : Set K}
    (hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
      ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P)
    (hP_ne : P.Nonempty) (n : ℕ) {s₁ s₂ : Fin n → Bool} (hne : s₁ ≠ s₂) :
    Disjoint (closure (cantorTree hP_perfect hP_ne n s₁).openSet)
      (closure (cantorTree hP_perfect hP_ne n s₂).openSet) := by
  induction n with
  | zero => exact False.elim (hne (Subsingleton.elim s₁ s₂))
  | succ n ih =>
    by_cases hinit : Fin.init s₁ = Fin.init s₂
    · have hlast : s₁ (Fin.last n) ≠ s₂ (Fin.last n) := fun hl ↦ hne <| funext fun i ↦ by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact congrFun hinit j
        · exact hl
      dsimp only [cantorTree]
      rw [hinit]
      cases hb1 : s₁ (Fin.last n) <;> cases hb2 : s₂ (Fin.last n)
      · exact False.elim (hlast (hb1.trans hb2.symm))
      · exact cantorStep_disjoint hP_perfect _
      · exact (cantorStep_disjoint hP_perfect _).symm
      · exact False.elim (hlast (hb1.trans hb2.symm))
    · exact (ih hinit).mono
        ((cantorTree_closure_succ_subset hP_perfect hP_ne n s₁).trans subset_closure)
        ((cantorTree_closure_succ_subset hP_perfect hP_ne n s₂).trans subset_closure)

private lemma card_fin_restrict_eq {n m : ℕ} (hnm : n ≤ m) (s₀ : Fin n → Bool) :
    (Finset.univ.filter (fun t : Fin m → Bool ↦
      (fun i : Fin n ↦ t (Fin.castLE hnm i)) = s₀)).card = 2 ^ (m - n) := by
  let e : {t : Fin m → Bool // (fun i : Fin n ↦ t (Fin.castLE hnm i)) = s₀} ≃
      (Fin (m - n) → Bool) :=
    { toFun := fun t j ↦ t.1 ⟨n + j.1, by omega⟩
      invFun := fun u ↦ ⟨fun k ↦ if hk : k.1 < n then s₀ ⟨k.1, hk⟩ else u ⟨k.1 - n, by omega⟩,
        funext fun i ↦ by simp [i.isLt]⟩
      left_inv := fun t ↦ Subtype.ext <| funext fun k ↦ by
        by_cases hk : k.1 < n
        · simp only [hk, ↓reduceDIte]
          exact (congrFun t.2 ⟨k.1, hk⟩).symm
        · simp only [hk, ↓reduceDIte]
          exact congrArg t.1 (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp hk)))
      right_inv := fun u ↦ funext fun j ↦ by
        have hnot : ¬ (n + j.1 < n) := by omega
        simp [hnot] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- **Rudin--Knowles theorem on compact Hausdorff spaces** (probability measure version):
every Radon probability measure on a compact Hausdorff space `K` concentrates on a countable
set if and only if `K` is scattered. -/
theorem rudin_knowles_compact {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    (∀ μ ∈ probMeasures K,
      ∃ C : Set K, C.Countable ∧ (measureDualVariation K μ) Cᶜ = 0) ↔
    TopologicalSpace.IsScatteredSpace K := by
  classical
  refine ⟨fun hprob ↦ ?_, fun hK μ _ ↦ ?_⟩
  · by_contra hnot
    rw [isScatteredSpace_iff] at hnot
    push Not at hnot
    obtain ⟨S, hSne, hS_no_iso⟩ := hnot
    let P : Set K := closure S
    have hP_ne : P.Nonempty := hSne.mono subset_closure
    have hP_perfect : ∀ V : Set K, IsOpen V → (V ∩ P).Nonempty →
        ∃ x₀ x₁ : K, x₀ ≠ x₁ ∧ x₀ ∈ V ∩ P ∧ x₁ ∈ V ∩ P := fun V hVo ⟨x₀, hx₀V, hx₀P⟩ ↦ by
      by_contra hno
      push Not at hno
      have hVP_sub : V ∩ P = {x₀} := by
        ext y
        refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy]; exact ⟨hx₀V, hx₀P⟩⟩
        by_contra hne
        exact hno x₀ y (Ne.symm hne) ⟨hx₀V, hx₀P⟩ hy
      obtain ⟨z, hzV, hzS⟩ := mem_closure_iff.mp hx₀P V hVo hx₀V
      have hz_eq : z = x₀ := Set.mem_singleton_iff.mp (hVP_sub ▸ ⟨hzV, subset_closure hzS⟩)
      subst hz_eq
      have hVS_eq : V ∩ S = {z} := by
        ext y
        refine ⟨fun ⟨hyV, hyS⟩ ↦ hVP_sub ▸ ⟨hyV, subset_closure hyS⟩,
          fun hy ↦ by rw [hy]; exact ⟨hzV, hzS⟩⟩
      exact hS_no_iso z hzS V hVo hVS_eq
    let tree := cantorTree hP_perfect hP_ne
    let xNode : ∀ n : ℕ, (Fin n → Bool) → K := fun n s ↦
      ((tree n s).inter_nonempty).choose
    have hxNode_mem : ∀ n s, xNode n s ∈ closure (tree n s).openSet := fun n s ↦
      subset_closure ((tree n s).inter_nonempty).choose_spec.1
    let μSeq : ℕ → MeasureDual K := fun n ↦
      ((2 : ℝ)⁻¹ ^ n) • ∑ s : Fin n → Bool, diracDual K (xNode n s)
    have hμ_eval : ∀ (k : ℕ) (g : C(K, ℝ)),
        μSeq k g = (2 : ℝ)⁻¹ ^ k * ∑ t : Fin k → Bool, g (xNode k t) := fun k g ↦ by
      rw [← measureDualToStrong_apply K _ g]
      simp only [μSeq, map_smul, map_sum, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        measureDualToStrong_apply, diracDual_apply, smul_eq_mul]
    have hμSeq_prob : ∀ n, μSeq n ∈ probMeasures K := fun n ↦ (mem_probMeasures_iff K).mpr
      ⟨(mem_nonnegMeasures_iff K).mpr fun f hf ↦ by
        rw [hμ_eval]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ hf (xNode n s)), by
        rw [hμ_eval]
        simp only [ContinuousMap.coe_one, Pi.one_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, mul_one]
        rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]⟩
    let F : Filter (MeasureDual K) := Filter.map μSeq Filter.atTop
    have hF_ne : F.NeBot := Filter.map_neBot
    have hF_le : F ≤ 𝓟 (probMeasures K) :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hμSeq_prob))
    obtain ⟨μ, hμ_prob, hμ_clust⟩ := (isCompact_probMeasures K).exists_clusterPt hF_le
    let : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    let ν := measureDualVariation K μ
    have : IsFiniteMeasure ν := isFiniteMeasure_measureDualVariation K μ
    have hν_pt : ∀ x : K, ν {x} = 0 := fun x ↦ by
      have hle_pow : ∀ n : ℕ, (ν {x}).toReal ≤ (2 : ℝ)⁻¹ ^ n := fun n ↦ by
        have hs₀ : ∃ s₀ : Fin n → Bool, ∀ s : Fin n → Bool, s ≠ s₀ →
            x ∉ closure (tree n s).openSet := by
          by_cases hex : ∃ s₀ : Fin n → Bool, x ∈ closure (tree n s₀).openSet
          · obtain ⟨s₀, hs₀⟩ := hex
            exact ⟨s₀, fun s hne hs ↦
              Set.disjoint_left.mp (cantorTree_pairwise_disjoint hP_perfect hP_ne n hne) hs hs₀⟩
          · push Not at hex
            exact ⟨fun _ ↦ false, fun s _ ↦ hex s⟩
        obtain ⟨s₀, hs₀⟩ := hs₀
        let B : Set K := ⋃ s ∈ Finset.univ.erase s₀, closure (tree n s).openSet
        have hBc : IsClosed B := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
        have hdisj : Disjoint B {x} := Set.disjoint_singleton_right.mpr fun hxB ↦ by
          simp only [B, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hxB
          obtain ⟨s, hne, hxs⟩ := hxB
          exact hs₀ s hne hxs
        obtain ⟨f, hf0, hf1, hf01⟩ :=
          exists_continuous_zero_one_of_isClosed hBc isClosed_singleton hdisj
        have hμm_le : ∀ m ≥ n, μSeq m f ≤ (2 : ℝ)⁻¹ ^ n := fun m hnm ↦ by
          let restr : (Fin m → Bool) → (Fin n → Bool) := fun t i ↦ t (Fin.castLE hnm i)
          have hsum_le : ∑ t : Fin m → Bool, f (xNode m t) ≤
              ∑ _t ∈ Finset.univ.filter (fun t : Fin m → Bool ↦ restr t = s₀), (1 : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t ↦ restr t = s₀)]
            have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin m → Bool ↦ ¬ restr t = s₀),
                f (xNode m t) = 0 := Finset.sum_eq_zero fun t ht ↦ by
              have hne : restr t ≠ s₀ := (Finset.mem_filter.mp ht).2
              have hxB : xNode m t ∈ B := by
                simp only [B, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
                exact ⟨restr t, hne,
                  cantorTree_closure_mono_le hP_perfect hP_ne hnm t (hxNode_mem m t)⟩
              exact hf0 hxB
            rw [hzero, add_zero]
            exact Finset.sum_le_sum fun t _ ↦ (hf01 (xNode m t)).2
          rw [hμ_eval]
          refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_fin_restrict_eq hnm s₀, Nat.cast_pow,
            Nat.cast_ofNat]
          have hm_eq : m = n + (m - n) := (Nat.add_sub_cancel' hnm).symm
          conv_lhs =>
            arg 1
            rw [hm_eq, pow_add]
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
        have hμf_le : μ f ≤ (2 : ℝ)⁻¹ ^ n := le_of_forall_pos_le_add fun ε hε ↦ by
          let U : Set (MeasureDual K) := {η | μ f - ε < η f}
          have hU_nhds : U ∈ 𝓝 μ :=
            (isOpen_lt continuous_const (WeakDual.eval_continuous f)).mem_nhds
              (by dsimp [U]; linarith)
          have hV_F : μSeq '' Set.Ici n ∈ F :=
            Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ ⟨m, hm, rfl⟩⟩)
          have : (𝓝 μ ⊓ F).NeBot := hμ_clust
          obtain ⟨η, hηU, m, hm, rfl⟩ :=
            Filter.nonempty_of_mem
              (Filter.inter_mem (mem_inf_of_left hU_nhds) (mem_inf_of_right hV_F))
          dsimp [U] at hηU
          linarith [hμm_le m hm]
        have hνx_le : (ν {x}).toReal ≤ μ f := by
          rw [measureDual_apply_eq_integral_of_mem_nonnegMeasures
            ((mem_probMeasures_iff K).mp hμ_prob).1]
          have hind_eq : (ν {x}).toReal = ∫ y, Set.indicator {x} (fun _ ↦ (1 : ℝ)) y ∂ν := by
            rw [integral_indicator (measurableSet_singleton x), setIntegral_const, smul_eq_mul,
              mul_one, measureReal_def]
          rw [hind_eq]
          refine integral_mono
            (Integrable.indicator (integrable_const (1 : ℝ)) (measurableSet_singleton x))
            f.continuous.integrable_of_compactSpace fun y ↦ ?_
          by_cases hyx : y = x
          · subst hyx; simp [hf1 (Set.mem_singleton y)]
          · simp [hyx, (hf01 y).1]
        exact hνx_le.trans hμf_le
      have h0 : (ν {x}).toReal = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
        linarith [hle_pow n]) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
        (measure_ne_top _ _)
    obtain ⟨C, hC_cnt, hC_zero⟩ := hprob μ hμ_prob
    have hC_meas_zero : ν C = 0 := by
      rw [← Set.biUnion_of_singleton C]
      exact (measure_biUnion_null_iff hC_cnt).mpr fun x _ ↦ hν_pt x
    have huniv0 : ν Set.univ = 0 := le_antisymm
      ((measure_mono (by simp : Set.univ ⊆ C ∪ Cᶜ)).trans
        ((measure_union_le C Cᶜ).trans_eq (by rw [hC_meas_zero, hC_zero, add_zero])))
      bot_le
    have huniv1 : ν Set.univ = 1 := variation_univ_eq_one_of_prob hμ_prob
    exact one_ne_zero (huniv1.symm.trans huniv0)
  · let : MeasurableSpace K := borel K
    have := isFiniteMeasure_measureDualVariation K μ
    have := regular_measureDualVariation K μ
    exact scattered_finite_regular_concentrates_countable hK
      (measureDualVariation K μ) inferInstance

/-- **Rudin--Knowles theorem on compact Hausdorff spaces** (signed measure version):
every finite signed Radon measure on a compact Hausdorff space `K` concentrates on a countable
set if and only if `K` is scattered. -/
theorem rudin_knowles_compact_signed {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] :
    (∀ μ : MeasureDual K,
      ∃ C : Set K, C.Countable ∧ (measureDualVariation K μ) Cᶜ = 0) ↔
    TopologicalSpace.IsScatteredSpace K :=
  ⟨fun h ↦ rudin_knowles_compact.mp fun μ _ ↦ h μ,
   fun hK μ ↦ by
     let : MeasurableSpace K := borel K
     have := isFiniteMeasure_measureDualVariation K μ
     have := regular_measureDualVariation K μ
     exact scattered_finite_regular_concentrates_countable hK (measureDualVariation K μ)
       inferInstance⟩

end RudinKnowles

/-! ### 3. Characterization of universal $\tau$-measurability (Theorem `t:gum:1`) -/

section UniversalTauMeasurability

private lemma exists_compactification_closure_range {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {e : X → Y} (he : Topology.IsEmbedding e) :
    let j : X → StoneCech Y := stoneCechUnit ∘ e
    let K₀ := ↥(closure (Set.range j))
    ∃ (e₀ : X → K₀) (φ : C(StoneCech X, K₀)),
      (∀ x, (e₀ x : StoneCech Y) = j x) ∧
      IsHausdorffCompactification e₀ ∧
      Function.Surjective φ ∧
      (∀ x, φ (stoneCechUnit x) = e₀ x) ∧
      (Subtype.val : K₀ → StoneCech Y) ∘ φ = stoneCechMap ⟨e, he.continuous⟩ ∧
      φ ⁻¹' Set.range e₀ = Set.range (stoneCechUnit : X → StoneCech X) ∧
      (∀ S : Set X, φ ⁻¹' (Subtype.val ⁻¹' (j '' S)) = stoneCechUnit '' S) ∧
      (stoneCechMap ⟨e, he.continuous⟩) ⁻¹' Set.range j = Set.range stoneCechUnit ∧
      (∀ S : Set X, (stoneCechMap ⟨e, he.continuous⟩) ⁻¹' (j '' S) = stoneCechUnit '' S) := by
  intro j K₀
  have hj_emb : Topology.IsEmbedding j := isDenseEmbedding_stoneCechUnit.isEmbedding.comp he
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let e₀ : X → K₀ := fun x ↦ ⟨j x, subset_closure (Set.mem_range_self x)⟩
  have he₀_emb : Topology.IsEmbedding e₀ :=
    Topology.IsEmbedding.of_comp (hj_emb.continuous.subtype_mk _) continuous_subtype_val hj_emb
  have he₀_dense : DenseRange e₀ := fun ⟨y, hy⟩ ↦ mem_closure_iff.mpr fun U hUo hyU ↦ by
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨_, hyV, x, rfl⟩ := mem_closure_iff.mp hy V hVo hyU
    exact ⟨e₀ x, hyV, Set.mem_range_self x⟩
  have he₀_comp : IsHausdorffCompactification e₀ :=
    ⟨inferInstance, inferInstance,
      { toIsInducing := he₀_emb.isInducing, dense := he₀_dense, injective := he₀_emb.injective }⟩
  let φ : C(StoneCech X, K₀) :=
    ⟨stoneCechExtend he₀_comp.continuous, continuous_stoneCechExtend he₀_comp.continuous⟩
  have hφ_unit : ∀ x : X, φ (stoneCechUnit x) = e₀ x :=
    stoneCechExtend_stoneCechUnit he₀_comp.continuous
  have hφ_comp : (φ : StoneCech X → K₀) ∘ stoneCechUnit = e₀ := funext hφ_unit
  have hφ_surj : Function.Surjective φ :=
    isHausdorffCompactification_stoneCechUnit.surjective_of_continuous_comp_eq he₀_comp
      φ.continuous hφ_comp
  have hφ_pre : φ ⁻¹' Set.range e₀ = Set.range (stoneCechUnit : X → StoneCech X) :=
    isHausdorffCompactification_stoneCechUnit.preimage_range_eq he₀_comp φ.continuous hφ_comp
  have hφ_val : (Subtype.val : K₀ → StoneCech Y) ∘ φ = stoneCechMap ⟨e, he.continuous⟩ :=
    stoneCech_hom_ext (continuous_subtype_val.comp φ.continuous)
      (stoneCechMap ⟨e, he.continuous⟩).continuous (funext fun x ↦ by
        simp [hφ_unit x, e₀, j])
  have hφ_pre_img : ∀ S : Set X, φ ⁻¹' (Subtype.val ⁻¹' (j '' S)) = stoneCechUnit '' S := fun S ↦ by
    ext z
    refine ⟨fun hz ↦ ?_, fun ⟨x, hxS, hxz⟩ ↦ ?_⟩
    · rcases hz with ⟨x, hxS, hzx⟩
      have hze : φ z = e₀ x := Subtype.ext hzx.symm
      have hz_unit : z = stoneCechUnit x :=
        isHausdorffCompactification_stoneCechUnit.eq_apply_of_map_eq he₀_comp
          φ.continuous hφ_comp hze
      exact ⟨x, hxS, hz_unit.symm⟩
    · rw [← hxz, Set.mem_preimage, Set.mem_preimage, hφ_unit x]
      exact ⟨x, hxS, rfl⟩
  have hsc_pre_range :
      (stoneCechMap ⟨e, he.continuous⟩) ⁻¹' Set.range j = Set.range stoneCechUnit := by
    rw [← hφ_val, Set.preimage_comp]
    convert hφ_pre using 2
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩⟩
  have hsc_pre_img : ∀ S : Set X,
      (stoneCechMap ⟨e, he.continuous⟩) ⁻¹' (j '' S) = stoneCechUnit '' S := fun S ↦ by
    rw [← hφ_val, Set.preimage_comp]
    exact hφ_pre_img S
  exact ⟨e₀, φ, fun _ ↦ rfl, he₀_comp, hφ_surj, hφ_unit, hφ_val, hφ_pre, hφ_pre_img,
    hsc_pre_range, hsc_pre_img⟩

/-- If `X` is universally $\tau$-measurable, then for every topological embedding `e : X → Y` into
a Tychonoff space `Y` (in any universe) and every `μ ∈ probMeasures (StoneCech Y)`, the embedded
image `Set.range (stoneCechUnit ∘ e)` is null-measurable with respect to `μ⁺`. -/
theorem universallyTauMeasurable_nullMeasurable_any_embedding
    {X : Type u} [TopologicalSpace X] [T35Space X]
    {Y : Type v} [TopologicalSpace Y] [T35Space Y]
    {e : X → Y} (he : Topology.IsEmbedding e)
    (hX : IsUniversallyPMeasurable .tau X) :
    ∀ μ ∈ probMeasures (StoneCech Y),
      @NullMeasurableSet (StoneCech Y) (borel (StoneCech Y))
        (Set.range (stoneCechUnit ∘ e)) (measureDualPosPart (StoneCech Y) μ) := by
  intro μ hμ
  let : MeasurableSpace (StoneCech Y) := borel (StoneCech Y)
  have : BorelSpace (StoneCech Y) := ⟨rfl⟩
  rcases isEmpty_or_nonempty X with hX_empty | hX_ne
  · have hr : Set.range (stoneCechUnit ∘ e) = ∅ := Set.range_eq_empty _
    rw [hr]
    exact MeasurableSet.empty.nullMeasurableSet
  let j : X → StoneCech Y := stoneCechUnit ∘ e
  let K₀_set : Set (StoneCech Y) := closure (Set.range j)
  let K₀ := ↥K₀_set
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  obtain ⟨e₀, φ, he₀_val, he₀_comp, hφ_surj, hφ_unit, hφ_val, hφ_pre, hφ_pre_img, -, -⟩ :=
    exists_compactification_closure_range he
  let ν : Measure (StoneCech Y) := measureDualPosPart (StoneCech Y) μ
  have : IsFiniteMeasure ν := isFiniteMeasure_measureDualPosPart (StoneCech Y) μ
  have : ν.Regular := regular_measureDualPosPart (StoneCech Y) μ
  let A : Set (StoneCech Y) := K₀_set \ Set.range j
  let s : ℝ≥0∞ := ⨆ (K : Set (StoneCech Y)) (_ : K ⊆ A) (_ : IsCompact K), ν K
  have hs_le : s ≤ ν Set.univ := iSup₂_le fun _ _ ↦ iSup_le fun _ ↦ measure_mono (Set.subset_univ _)
  have hs_ne_top : s ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top ν Set.univ) hs_le
  have hK_ex : ∀ n : ℕ, ∃ K : Set (StoneCech Y), K ⊆ A ∧ IsCompact K ∧
      (s = 0 ∨ s - (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < ν K) := fun n ↦ by
    by_cases hs0 : s = 0
    · exact ⟨∅, Set.empty_subset _, isCompact_empty, Or.inl hs0⟩
    · have hden : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≠ 0 := by simp
      have hlt : s - (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < s :=
        ENNReal.sub_lt_self hs_ne_top hs0 hden
      simp only [s, lt_iSup_iff, exists_prop] at hlt
      obtain ⟨K, hKA, hKc, hKlt⟩ := hlt
      exact ⟨K, hKA, hKc, Or.inr hKlt⟩
  choose K_seq hK_sub hK_comp hK_lt using hK_ex
  let S' : Set (StoneCech Y) := ⋃ n : ℕ, K_seq n
  have hS'_sub : S' ⊆ A := Set.iUnion_subset hK_sub
  have hS'_meas : MeasurableSet S' :=
    MeasurableSet.iUnion fun n ↦ (hK_comp n).isClosed.measurableSet
  have hνS'_eq : ν S' = s := by
    refine le_antisymm ?_ ?_
    · refine le_of_not_gt fun hgt ↦ ?_
      obtain ⟨K, hKS', hKc, hKgt⟩ :=
        hS'_meas.exists_lt_isCompact_of_ne_top (measure_ne_top ν S') hgt
      have hKle : ν K ≤ s :=
        le_iSup₂_of_le K (hKS'.trans hS'_sub) (le_iSup_of_le hKc le_rfl)
      exact (lt_of_le_of_lt hKle hKgt).false
    · by_cases hs0 : s = 0
      · rw [hs0]; exact bot_le
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
        have hlt_n := (hK_lt n).resolve_left hs0
        have hinv : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < ε := by
          rw [one_div]
          exact (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hn
        have hs_le_add : s ≤ ν (K_seq n) + (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) :=
          tsub_le_iff_right.mp hlt_n.le
        exact hs_le_add.trans (add_le_add (measure_mono (Set.subset_iUnion K_seq n)) hinv.le)
  have hdisj_K_null : ∀ K : Set (StoneCech Y), IsCompact K → K ⊆ K₀_set \ S' →
      K ⊆ (Set.range j)ᶜ → ν K = 0 := fun K hKc hKS' hKj ↦ by
    have hKA : K ⊆ A := fun y hy ↦ ⟨(hKS' hy).1, hKj hy⟩
    have hle_all : ∀ n : ℕ, ν K + ν (K_seq n) ≤ s := fun n ↦ by
      have hdisj : Disjoint K (K_seq n) := Set.disjoint_left.mpr fun y hyK hyKn ↦
        (hKS' hyK).2 (Set.mem_iUnion.mpr ⟨n, hyKn⟩)
      have hunion := measure_union hdisj (hK_comp n).isClosed.measurableSet (μ := ν)
      have hsubA : K ∪ K_seq n ⊆ A := Set.union_subset hKA (hK_sub n)
      have hle_s : ν (K ∪ K_seq n) ≤ s :=
        le_iSup₂_of_le (K ∪ K_seq n) hsubA (le_iSup_of_le (hKc.union (hK_comp n)) le_rfl)
      exact hunion.symm.trans_le hle_s
    have hsum_le : ν K + s ≤ s := by
      by_cases hs0 : s = 0
      · rw [hs0, add_zero]
        have h0 := hle_all 0
        rw [hs0] at h0
        exact le_trans le_self_add h0
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
        have hinv : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < ε := by
          rw [one_div]
          exact (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hn
        have hs_le_add : s ≤ ν (K_seq n) + ε :=
          (tsub_le_iff_right.mp ((hK_lt n).resolve_left hs0).le).trans (add_le_add le_rfl hinv.le)
        calc ν K + s ≤ ν K + (ν (K_seq n) + ε) := add_le_add le_rfl hs_le_add
          _ = (ν K + ν (K_seq n)) + ε := (add_assoc _ _ _).symm
          _ ≤ s + ε := add_le_add (hle_all n) le_rfl
    have hle0 : ν K + s ≤ 0 + s := hsum_le.trans_eq (zero_add s).symm
    exact le_antisymm ((ENNReal.add_le_add_iff_right hs_ne_top).mp hle0) bot_le
  let ν_Y : Measure (StoneCech Y) := ν.restrict (K₀_set \ S')
  let : MeasurableSpace K₀ := borel K₀
  have : BorelSpace K₀ := ⟨rfl⟩
  have hsub_ce : Topology.IsClosedEmbedding (Subtype.val : K₀ → StoneCech Y) :=
    isClosed_closure.isClosedEmbedding_subtypeVal
  have hsub_me : MeasurableEmbedding (Subtype.val : K₀ → StoneCech Y) :=
    hsub_ce.measurableEmbedding
  let ν_K₀ : Measure K₀ := ν_Y.comap Subtype.val
  have hν_Y_fin : IsFiniteMeasure ν_Y := inferInstance
  have hν_Y_reg : ν_Y.Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top ν (K₀_set \ S'))
  have hν_K₀_fin : IsFiniteMeasure ν_K₀ :=
    ⟨by
      rw [hsub_me.comap_apply]
      exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top ν_Y _)⟩
  have hν_K₀_reg : ν_K₀.Regular := regular_comap_of_isClosedEmbedding hsub_ce ν_Y hν_Y_reg
  have hν_K₀_map : ν_K₀.map Subtype.val = ν_Y := Measure.ext fun B hB ↦ by
    rw [Measure.map_apply hsub_me.measurable hB, hsub_me.comap_apply,
      Set.image_preimage_eq_inter_range, Subtype.range_coe]
    change ν.restrict (K₀_set \ S') (B ∩ K₀_set) = ν.restrict (K₀_set \ S') B
    rw [Measure.restrict_apply (hB.inter isClosed_closure.measurableSet),
      Measure.restrict_apply hB, Set.inter_assoc,
      Set.inter_eq_right.mpr Set.sdiff_subset]
  let μ₁ : MeasureDual K₀ := measureToDual K₀ ν_K₀
  have hμ₁_nonneg : μ₁ ∈ nonnegMeasures K₀ := measureToDual_mem_nonnegMeasures ν_K₀
  have hμ₁_var : measureDualVariation K₀ μ₁ = ν_K₀ :=
    measureDualVariation_measureToDual ν_K₀ hν_K₀_reg
  let ι_C : C(K₀, ℝ) →ₗᵢ[ℝ] C(StoneCech X, ℝ) :=
    { toFun := fun g ↦ g.comp φ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun g ↦ le_antisymm
        ((ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun z ↦ g.norm_coe_le_norm (φ z))
        ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ by
          obtain ⟨z, rfl⟩ := hφ_surj y
          exact (g.comp φ).norm_coe_le_norm z) }
  let P_sub : Subspace ℝ C(StoneCech X, ℝ) := LinearMap.range ι_C.toLinearMap
  let mkP : C(K₀, ℝ) → P_sub := fun g ↦ ⟨ι_C g, LinearMap.mem_range.mpr ⟨g, rfl⟩⟩
  have hP_mem : ∀ f : P_sub, ∃ g : C(K₀, ℝ), ι_C g = f := fun f ↦
    LinearMap.mem_range.mp f.2
  let L₀_fun : P_sub → ℝ := fun f ↦ μ₁ (Classical.choose (hP_mem f))
  have hL₀_eq : ∀ g : C(K₀, ℝ), L₀_fun (mkP g) = μ₁ g := fun g ↦ by
    dsimp only [L₀_fun]
    have hg : ι_C (Classical.choose (hP_mem (mkP g))) = ι_C g :=
      Classical.choose_spec (hP_mem (mkP g))
    rw [ι_C.injective hg]
  let L₀ : StrongDual ℝ P_sub :=
    LinearMap.mkContinuous
      { toFun := L₀_fun
        map_add' := fun f₁ f₂ ↦ by
          have h12 : ι_C (Classical.choose (hP_mem (f₁ + f₂))) =
              ι_C (Classical.choose (hP_mem f₁) + Classical.choose (hP_mem f₂)) := by
            rw [map_add, Classical.choose_spec (hP_mem f₁),
              Classical.choose_spec (hP_mem f₂)]
            exact Classical.choose_spec (hP_mem (f₁ + f₂))
          dsimp only [L₀_fun]
          rw [ι_C.injective h12, map_add]
        map_smul' := fun c f ↦ by
          have hcf : ι_C (Classical.choose (hP_mem (c • f))) =
              ι_C (c • Classical.choose (hP_mem f)) := by
            rw [map_smul, Classical.choose_spec (hP_mem f)]
            exact Classical.choose_spec (hP_mem (c • f))
          dsimp only [L₀_fun]
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [ι_C.injective hcf, map_smul, smul_eq_mul] }
      ‖measureDualToStrong K₀ μ₁‖ fun f ↦ by
        have hf_norm : ‖Classical.choose (hP_mem f)‖ = ‖f‖ := by
          rw [← ι_C.norm_map, Classical.choose_spec (hP_mem f)]
          rfl
        rw [← hf_norm]
        have hle := (measureDualToStrong K₀ μ₁).le_opNorm (Classical.choose (hP_mem f))
        rw [measureDualToStrong_apply] at hle
        exact hle
  have hL₀_norm : ‖L₀‖ = ‖measureDualToStrong K₀ μ₁‖ := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    have hnorm : ‖mkP g‖ = ‖g‖ := ι_C.norm_map g
    rw [measureDualToStrong_apply, ← hnorm, ← hL₀_eq g]
    exact L₀.le_opNorm (mkP g)
  obtain ⟨L_ext, hL_ext, hL_norm⟩ := exists_extension_norm_eq P_sub L₀
  let μ_tilde : MeasureDual (StoneCech X) := (measureDualToStrong (StoneCech X)).symm L_ext
  have hμ_tilde_apply : ∀ f : C(StoneCech X, ℝ), μ_tilde f = L_ext f := fun f ↦ by
    rw [← measureDualToStrong_apply (StoneCech X) μ_tilde f]
    exact DFunLike.congr_fun ((measureDualToStrong (StoneCech X)).apply_symm_apply L_ext) f
  have hμ_tilde_norm : ‖measureDualToStrong (StoneCech X) μ_tilde‖ = μ_tilde 1 := by
    have heq_one : (mkP (1 : C(K₀, ℝ)) : C(StoneCech X, ℝ)) = (1 : C(StoneCech X, ℝ)) :=
      ContinuousMap.ext fun _ ↦ rfl
    have h1 : μ_tilde 1 = μ₁ 1 := by
      rw [hμ_tilde_apply, ← heq_one, hL_ext (mkP 1)]
      exact hL₀_eq 1
    rw [show measureDualToStrong (StoneCech X) μ_tilde = L_ext from
      (measureDualToStrong (StoneCech X)).apply_symm_apply L_ext, hL_norm, hL₀_norm,
      norm_eq_apply_one_of_mem_nonnegMeasures hμ₁_nonneg, h1]
  have hμ_tilde_nonneg : μ_tilde ∈ nonnegMeasures (StoneCech X) :=
    mem_nonnegMeasures_of_apply_one_eq_norm hμ_tilde_norm
  have hμ_tilde_map : measureDualMap φ μ_tilde = μ₁ := DFunLike.ext _ _ fun g ↦ by
    rw [measureDualMap_apply, hμ_tilde_apply]
    change L_ext (mkP g : C(StoneCech X, ℝ)) = μ₁ g
    exact (hL_ext (mkP g)).trans (hL₀_eq g)
  have hμ_tilde_tau : μ_tilde ∈ isMeasureClass .tau X := by
    rw [mem_isMeasureClass_tau]
    intro K hKc hKsub
    let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
    have : BorelSpace (StoneCech X) := ⟨rfl⟩
    have hvar_map : (measureDualVariation (StoneCech X) μ_tilde).map φ = ν_K₀ := by
      rw [← measureDualVariation_measureDualMap_of_mem_nonnegMeasures φ hμ_tilde_nonneg,
        hμ_tilde_map, hμ₁_var]
    have hφK_sub : φ '' K ⊆ (Set.range e₀)ᶜ := fun y ⟨z, hzK, hzy⟩ ⟨x, hx⟩ ↦
      hKsub hzK (by rw [← hφ_pre]; exact ⟨x, hx.trans hzy.symm⟩)
    let L_Y : Set (StoneCech Y) := Subtype.val '' (φ '' K)
    have hL_Yc : IsCompact L_Y := (hKc.image φ.continuous).image continuous_subtype_val
    have hL_Y_sub : L_Y ⊆ K₀_set := fun y ⟨w, _, hw⟩ ↦ hw ▸ w.2
    have hL_Y_disj : L_Y ⊆ (Set.range j)ᶜ := fun y ⟨w, hw, hwy⟩ ⟨x, hx⟩ ↦
      hφK_sub hw ⟨x, Subtype.ext ((he₀_val x).trans (hx.trans hwy.symm))⟩
    have hK_le : measureDualVariation (StoneCech X) μ_tilde K ≤ ν (L_Y \ S') := by
      calc measureDualVariation (StoneCech X) μ_tilde K
          ≤ measureDualVariation (StoneCech X) μ_tilde (φ ⁻¹' (φ '' K)) :=
            measure_mono (Set.subset_preimage_image φ K)
        _ = ((measureDualVariation (StoneCech X) μ_tilde).map φ) (φ '' K) :=
            (Measure.map_apply φ.continuous.measurable
              (hKc.image φ.continuous).isClosed.measurableSet).symm
        _ = ν_K₀ (φ '' K) := by rw [hvar_map]
        _ = ν_Y L_Y := by rw [hsub_me.comap_apply]
        _ = ν (L_Y ∩ (K₀_set \ S')) := Measure.restrict_apply hL_Yc.isClosed.measurableSet
        _ = ν (L_Y \ S') := by
            congr 1
            ext y
            exact ⟨fun ⟨hyL, _, hyS⟩ ↦ ⟨hyL, hyS⟩,
              fun ⟨hyL, hyS⟩ ↦ ⟨hyL, hL_Y_sub hyL, hyS⟩⟩
    have hLS'_zero : ν (L_Y \ S') = 0 := by
      refine le_antisymm ?_ bot_le
      have hLS'_meas : MeasurableSet (L_Y \ S') := hL_Yc.isClosed.measurableSet.diff hS'_meas
      rw [hLS'_meas.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν _)]
      refine iSup₂_le fun M hM_sub ↦ iSup_le fun hMc ↦ ?_
      have hM_KS' : M ⊆ K₀_set \ S' := fun y hy ↦ ⟨hL_Y_sub (hM_sub hy).1, (hM_sub hy).2⟩
      have hM_j : M ⊆ (Set.range j)ᶜ := fun y hy ↦ hL_Y_disj (hM_sub hy).1
      exact (hdisj_K_null M hMc hM_KS' hM_j).le
    exact le_antisymm (hK_le.trans_eq hLS'_zero) bot_le
  have hμ_tilde_R : μ_tilde ∈ isMeasureClass .R X := by
    rw [isUniversallyPMeasurable_iff, isUniversallyPQMeasurable_iff] at hX
    rw [← hX]
    exact hμ_tilde_tau
  obtain ⟨S, ⟨K_S, hKS_comp, rfl⟩, hμ_S⟩ := mem_isMeasureClass_R.mp hμ_tilde_R
  let B : Set (StoneCech Y) := j '' (⋃ n, K_S n)
  have hB_meas : MeasurableSet B := by
    dsimp only [B]
    rw [Set.image_iUnion]
    exact MeasurableSet.iUnion fun n ↦
      (hKS_comp n).image (continuous_stoneCechUnit.comp he.continuous) |>.isClosed.measurableSet
  have hB_sub : B ⊆ Set.range j := Set.image_subset_range _ _
  have hj_sub_K₀ : Set.range j ⊆ K₀_set \ S' := fun y ⟨x, hx⟩ ↦
    ⟨subset_closure ⟨x, hx⟩, fun hyS' ↦ (hS'_sub hyS').2 ⟨x, hx⟩⟩
  have h_diff_zero : ν ((K₀_set \ S') \ B) = 0 := by
    let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
    have : BorelSpace (StoneCech X) := ⟨rfl⟩
    have hvar_map : (measureDualVariation (StoneCech X) μ_tilde).map φ = ν_K₀ := by
      rw [← measureDualVariation_measureDualMap_of_mem_nonnegMeasures φ hμ_tilde_nonneg,
        hμ_tilde_map, hμ₁_var]
    have hcompl_eq : ν ((K₀_set \ S') \ B) = ν_Y Bᶜ := by
      rw [Measure.restrict_apply hB_meas.compl]
      congr 1
      ext y
      simp [and_comm]
    rw [hcompl_eq, ← hν_K₀_map, Measure.map_apply hsub_me.measurable hB_meas.compl, ← hvar_map,
      Measure.map_apply φ.continuous.measurable
        (hB_meas.compl.preimage continuous_subtype_val.measurable),
      Set.preimage_compl, Set.preimage_compl, hφ_pre_img (⋃ n, K_S n), hμ_S]
  refine ⟨B, hB_meas, ?_⟩
  rw [ae_eq_set]
  exact ⟨measure_mono_null (Set.sdiff_subset_sdiff_left hj_sub_K₀) h_diff_zero,
    by rw [Set.sdiff_eq_empty.mpr hB_sub, measure_empty]⟩

/-- **Theorem `t:gum:1`**: four-way equivalence characterizing universal $\tau$-measurability of a
Tychonoff space `X` via null-measurability in $\beta X$ and in arbitrary Tychonoff embeddings. -/
theorem tfae_universallyTauMeasurable (X : Type u) [TopologicalSpace X] [T35Space X] :
    List.TFAE
      [IsUniversallyPMeasurable .tau X,
       ∀ μ ∈ probMeasures (StoneCech X),
         @NullMeasurableSet (StoneCech X) (borel (StoneCech X))
           (Set.range (stoneCechUnit : X → StoneCech X))
           (measureDualPosPart (StoneCech X) μ),
       ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (e : X → Y),
         Topology.IsEmbedding e ∧
         ∀ μ ∈ probMeasures (StoneCech Y),
           @NullMeasurableSet (StoneCech Y) (borel (StoneCech Y))
             (Set.range (stoneCechUnit ∘ e)) (measureDualPosPart (StoneCech Y) μ),
       ∀ (Y : Type u) [TopologicalSpace Y] [T35Space Y] (e : X → Y),
         Topology.IsEmbedding e →
         ∀ μ ∈ probMeasures (StoneCech Y),
           @NullMeasurableSet (StoneCech Y) (borel (StoneCech Y))
             (Set.range (stoneCechUnit ∘ e)) (measureDualPosPart (StoneCech Y) μ)] := by
  tfae_have 1 → 4 := fun hX Y _ _ e he μ hμ ↦
    universallyTauMeasurable_nullMeasurable_any_embedding he hX μ hμ
  tfae_have 4 → 2 := fun h μ hμ ↦ by
    simpa [Function.comp_def] using h X id Topology.IsEmbedding.id μ hμ
  tfae_have 2 → 3 := fun h ↦ ⟨X, inferInstance, inferInstance, id, Topology.IsEmbedding.id,
    fun μ hμ ↦ by simpa [Function.comp_def] using h μ hμ⟩
  tfae_have 3 → 1 := by
    classical
    rintro ⟨Y, _, _, e, he, hY⟩
    rw [isUniversallyPMeasurable_iff, isUniversallyPQMeasurable_iff]
    refine Set.Subset.antisymm (fun ξ hξ ↦ ?_) (isMeasureClass_R_subset_tau X)
    rcases isEmpty_or_nonempty X with hX_empty | hX_ne
    · have : IsEmpty (StoneCech X) := stoneCech_isEmpty_of_isEmpty X
      refine mem_isMeasureClass_R.mpr ⟨∅, isCompact_empty.isSigmaCompact, ?_⟩
      have hemp : (stoneCechUnit '' (∅ : Set X))ᶜ = ∅ := Set.eq_empty_of_isEmpty _
      rw [hemp, measure_empty]
    have hP_sub : measureSpace .P .tau X ⊆ isMeasureClass .R X := fun μ hμ ↦ by
      let f : C(X, Y) := ⟨e, he.continuous⟩
      let ν : MeasureDual (StoneCech Y) := measureDualMap (stoneCechMap f) μ
      have hν_prob : ν ∈ probMeasures (StoneCech Y) :=
        ((measureSpace_P .tau Y) ▸ measureDualMap_stoneCechMap_mapsTo f .P .tau hμ).2
      have hμ_mem : μ ∈ isMeasureClass .tau X ∧ μ ∈ probMeasures (StoneCech X) := by
        simpa only [measureSpace_P, Set.mem_inter_iff] using hμ
      let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
      have : BorelSpace (StoneCech X) := ⟨rfl⟩
      let : MeasurableSpace (StoneCech Y) := borel (StoneCech Y)
      have : BorelSpace (StoneCech Y) := ⟨rfl⟩
      let ρ : Measure (StoneCech Y) := measureDualVariation (StoneCech Y) ν
      have hρ_eq : ρ = (measureDualVariation (StoneCech X) μ).map (stoneCechMap f) := by
        dsimp [ρ, ν]
        exact measureDualVariation_measureDualMap_of_mem_nonnegMeasures (stoneCechMap f)
          ((mem_probMeasures_iff _).mp hμ_mem.2).1
      have : IsFiniteMeasure ρ := isFiniteMeasure_measureDualVariation (StoneCech Y) ν
      have : ρ.Regular := regular_measureDualVariation (StoneCech Y) ν
      have hnull : NullMeasurableSet (Set.range (stoneCechUnit ∘ e)) ρ := by
        have hpos : measureDualPosPart (StoneCech Y) ν = ρ :=
          (measureDualVariation_eq_posPart_of_mem_nonnegMeasures
            ((mem_probMeasures_iff _).mp hν_prob).1).symm
        rw [← hpos]
        exact hY ν hν_prob
      obtain ⟨B₁, hB₁_sub, hB₁_meas, hB₁_ae⟩ := hnull.exists_measurable_subset_ae_eq
      obtain ⟨B₂, hB₂_sub, hB₂_meas, hB₂_ae⟩ := hnull.compl.exists_measurable_subset_ae_eq
      have hK₁_ex : ∀ n : ℕ, ∃ K : Set (StoneCech Y), K ⊆ B₁ ∧ IsCompact K ∧
          ρ (B₁ \ K) < (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := fun n ↦
        hB₁_meas.exists_isCompact_sdiff_lt (measure_ne_top ρ B₁) (by simp)
      have hK₂_ex : ∀ n : ℕ, ∃ K : Set (StoneCech Y), K ⊆ B₂ ∧ IsCompact K ∧
          ρ (B₂ \ K) < (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := fun n ↦
        hB₂_meas.exists_isCompact_sdiff_lt (measure_ne_top ρ B₂) (by simp)
      choose K₁ hK₁_sub hK₁_comp hK₁_lt using hK₁_ex
      choose K₂ hK₂_sub hK₂_comp hK₂_lt using hK₂_ex
      let S₁ : Set (StoneCech Y) := ⋃ n, K₁ n
      let S₂ : Set (StoneCech Y) := ⋃ n, K₂ n
      have hS₁_meas : MeasurableSet S₁ :=
        MeasurableSet.iUnion fun n ↦ (hK₁_comp n).isClosed.measurableSet
      have hB₁_diff : ρ (B₁ \ S₁) = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
        have hlt_n := hK₁_lt n
        have hinv : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < ε := by
          rw [one_div]
          exact (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hn
        calc ρ (B₁ \ S₁) ≤ ρ (B₁ \ K₁ n) :=
              measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion K₁ n))
          _ ≤ ε := (hlt_n.trans hinv).le
          _ = 0 + ε := (zero_add (ε : ℝ≥0∞)).symm
      have hB₂_diff : ρ (B₂ \ S₂) = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
        have hlt_n := hK₂_lt n
        have hinv : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < ε := by
          rw [one_div]
          exact (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hn
        calc ρ (B₂ \ S₂) ≤ ρ (B₂ \ K₂ n) :=
              measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion K₂ n))
          _ ≤ ε := (hlt_n.trans hinv).le
          _ = 0 + ε := (zero_add (ε : ℝ≥0∞)).symm
      obtain ⟨-, -, -, -, -, -, -, -, -, hsc_pre_range, hsc_pre_img⟩ :=
        exists_compactification_closure_range he
      have hK₂_zero : ∀ n : ℕ, ρ (K₂ n) = 0 := fun n ↦ by
        have hpre_sub :
            (stoneCechMap f) ⁻¹' K₂ n ⊆ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ :=
          fun z hz ⟨x, hx⟩ ↦ by
            have hmem : (stoneCechMap f) z ∈ (Set.range (stoneCechUnit ∘ e))ᶜ :=
              (hK₂_sub n).trans hB₂_sub hz
            exact hmem ⟨x, by rw [← hx, stoneCechMap_apply_unit]; rfl⟩
        have hpre_comp : IsCompact ((stoneCechMap f) ⁻¹' K₂ n) :=
          ((hK₂_comp n).isClosed.preimage (stoneCechMap f).continuous).isCompact
        rw [hρ_eq, Measure.map_apply (stoneCechMap f).continuous.measurable
          (hK₂_comp n).isClosed.measurableSet]
        exact mem_isMeasureClass_tau.mp hμ_mem.1 _ hpre_comp hpre_sub
      have hS₂_zero : ρ S₂ = 0 := measure_iUnion_null hK₂_zero
      have hS₁₂_compl : ρ (S₁ ∪ S₂)ᶜ = 0 := by
        have hsub : (S₁ ∪ S₂)ᶜ ⊆
            ((Set.range (stoneCechUnit ∘ e) \ B₁) ∪ (B₁ \ S₁)) ∪
              (((Set.range (stoneCechUnit ∘ e))ᶜ \ B₂) ∪ (B₂ \ S₂)) := fun y hy ↦ by
          by_cases hyr : y ∈ Set.range (stoneCechUnit ∘ e)
          · by_cases hyB₁ : y ∈ B₁
            · exact Or.inl (Or.inr ⟨hyB₁, fun hyS₁ ↦ hy (Or.inl hyS₁)⟩)
            · exact Or.inl (Or.inl ⟨hyr, hyB₁⟩)
          · by_cases hyB₂ : y ∈ B₂
            · exact Or.inr (Or.inr ⟨hyB₂, fun hyS₂ ↦ hy (Or.inr hyS₂)⟩)
            · exact Or.inr (Or.inl ⟨hyr, hyB₂⟩)
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · exact measure_union_null (ae_eq_set.mp hB₁_ae).2 hB₁_diff
        · exact measure_union_null (ae_eq_set.mp hB₂_ae).2 hB₂_diff
      have hS₁_compl : ρ S₁ᶜ = 0 :=
        measure_mono_null (fun y hy ↦ if hy2 : y ∈ S₂ then Or.inr hy2
          else Or.inl fun h ↦ h.elim hy hy2) (measure_union_null hS₁₂_compl hS₂_zero)
      let j : X → StoneCech Y := stoneCechUnit ∘ e
      have hj_emb : Topology.IsEmbedding j := isDenseEmbedding_stoneCechUnit.isEmbedding.comp he
      let L : ℕ → Set X := fun n ↦ j ⁻¹' K₁ n
      have hL_comp : ∀ n : ℕ, IsCompact (L n) := fun n ↦
        hj_emb.isInducing.isCompact_preimage' (hK₁_comp n) ((hK₁_sub n).trans hB₁_sub)
      have hL_img : ∀ n : ℕ, j '' L n = K₁ n := fun n ↦
        Set.image_preimage_eq_iff.mpr ((hK₁_sub n).trans hB₁_sub)
      let S : Set X := ⋃ n, L n
      have hS_sigma : IsSigmaCompact S := ⟨L, hL_comp, rfl⟩
      have hjS_eq : j '' S = S₁ := by
        simp only [S, S₁, Set.image_iUnion]
        exact Set.iUnion_congr hL_img
      refine mem_isMeasureClass_R.mpr ⟨S, hS_sigma, ?_⟩
      rw [← hsc_pre_img S, hjS_eq, ← Set.preimage_compl,
        ← Measure.map_apply (stoneCechMap f).continuous.measurable hS₁_meas.compl, ← hρ_eq]
      exact hS₁_compl
    rw [isMeasureClass_eq_cone_diff .tau X] at hξ
    rcases hξ with ⟨μ, hμ, ν, hν, t, q, _, _, hξeq⟩
    rw [hξeq]
    have hμ_sub : μ ∈ measureClassSubmodule .R X :=
      (mem_measureClassSubmodule_iff .R X).mpr (hP_sub hμ)
    have hν_sub : ν ∈ measureClassSubmodule .R X :=
      (mem_measureClassSubmodule_iff .R X).mpr (hP_sub hν)
    exact (mem_measureClassSubmodule_iff .R X).mp
      ((measureClassSubmodule .R X).sub_mem
        ((measureClassSubmodule .R X).smul_mem t hμ_sub)
        ((measureClassSubmodule .R X).smul_mem q hν_sub))
  tfae_finish

end UniversalTauMeasurability

/-! ### 4. Universal measure zero characterizations (Propositions `p:umnR` and `p:umnR-ast`) -/

section UniversalMeasureZero

/-- **Proposition `p:umnR`**: a Tychonoff space `X` is universally $R$-measure zero if and only if
every compact subset of `X` is scattered. -/
theorem universallyRMeasureZero_iff_forall_compact_isScattered
    (X : Type*) [TopologicalSpace X] [T35Space X] :
    IsUniversallyPMeasureZero .R X ↔
      ∀ K : Set X, IsCompact K → TopologicalSpace.IsScatteredSpace K := by
  rw [isUniversallyPMeasureZero_iff, isUniversallyPQMeasurable_iff]
  refine ⟨fun h K hKc ↦ ?_, fun h ↦ Set.Subset.antisymm (fun μ hμ ↦ ?_)
    (isMeasureClass_d_subset_R X)⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
    refine rudin_knowles_compact.mp fun ν₀ hν₀ ↦ ?_
    let f : C(K, StoneCech X) :=
      ⟨stoneCechUnit ∘ Subtype.val, continuous_stoneCechUnit.comp continuous_subtype_val⟩
    let μ : MeasureDual (StoneCech X) := measureDualMap f ν₀
    have hμ_R : μ ∈ isMeasureClass .R X := by
      let : MeasurableSpace K := borel K
      have : BorelSpace K := ⟨rfl⟩
      let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
      have : BorelSpace (StoneCech X) := ⟨rfl⟩
      refine mem_isMeasureClass_R.mpr ⟨K, hKc.isSigmaCompact, ?_⟩
      rw [measureDualVariation_measureDualMap_of_mem_nonnegMeasures f
        ((mem_probMeasures_iff K).mp hν₀).1,
        Measure.map_apply f.continuous.measurable
          (hKc.image continuous_stoneCechUnit).isClosed.measurableSet.compl]
      have hpre : f ⁻¹' (stoneCechUnit '' K)ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hx ⟨x.1, x.2, rfl⟩
      rw [hpre, measure_empty]
    have hμ_d : μ ∈ isMeasureClass .d X := h ▸ hμ_R
    obtain ⟨C, hC_cnt, hC_zero⟩ := mem_isMeasureClass_d.mp hμ_d
    refine ⟨Subtype.val ⁻¹' C, hC_cnt.preimage Subtype.coe_injective, ?_⟩
    let : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
    have : BorelSpace (StoneCech X) := ⟨rfl⟩
    have hsc_meas : MeasurableSet (stoneCechUnit '' C)ᶜ :=
      (hC_cnt.image stoneCechUnit).measurableSet.compl
    have hpre_eq : f ⁻¹' (stoneCechUnit '' C)ᶜ = (Subtype.val ⁻¹' C)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, f, ContinuousMap.coe_mk,
        Function.comp_apply, isDenseEmbedding_stoneCechUnit.injective.eq_iff, exists_eq_right]
    rw [← hpre_eq, ← Measure.map_apply f.continuous.measurable hsc_meas,
      ← measureDualVariation_measureDualMap_of_mem_nonnegMeasures f
        ((mem_probMeasures_iff K).mp hν₀).1]
    exact hC_zero
  · obtain ⟨S, ⟨K, hKc, rfl⟩, hS_zero⟩ := mem_isMeasureClass_R.mp hμ
    let : MeasurableSpace (StoneCech X) := borel (StoneCech X)
    have : BorelSpace (StoneCech X) := ⟨rfl⟩
    let ν := measureDualVariation (StoneCech X) μ
    have : IsFiniteMeasure ν := isFiniteMeasure_measureDualVariation (StoneCech X) μ
    have : ν.Regular := regular_measureDualVariation (StoneCech X) μ
    have hC_ex : ∀ n : ℕ, ∃ C_n : Set X, C_n ⊆ K n ∧ C_n.Countable ∧
        ν (stoneCechUnit '' (K n \ C_n)) = 0 := fun n ↦ by
      have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hKc n)
      let i : (K n) → StoneCech X := stoneCechUnit ∘ Subtype.val
      have hi_emb : Topology.IsEmbedding i :=
        isDenseEmbedding_stoneCechUnit.isEmbedding.comp Topology.IsEmbedding.subtypeVal
      have hi_ce : Topology.IsClosedEmbedding i :=
        ⟨hi_emb, (isCompact_range hi_emb.continuous).isClosed⟩
      let : MeasurableSpace (K n) := borel (K n)
      have : BorelSpace (K n) := ⟨rfl⟩
      let ν_n : Measure (K n) := ν.comap i
      have : IsFiniteMeasure ν_n := ⟨by
        rw [hi_ce.measurableEmbedding.comap_apply]
        exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top ν _)⟩
      have hν_n_reg : ν_n.Regular := regular_comap_of_isClosedEmbedding hi_ce ν inferInstance
      obtain ⟨C', hC'_cnt, hC'_zero⟩ :=
        scattered_finite_regular_concentrates_countable (h (K n) (hKc n)) ν_n hν_n_reg
      refine ⟨Subtype.val '' C', Subtype.coe_image_subset _ _, hC'_cnt.image _, ?_⟩
      have himg : i '' C'ᶜ = stoneCechUnit '' (K n \ Subtype.val '' C') := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.1, ⟨x.2, fun ⟨y, hyC', hyx⟩ ↦ hx (Subtype.ext hyx.symm ▸ hyC')⟩, rfl⟩
        · rintro ⟨x, ⟨hxK, hxC⟩, rfl⟩
          exact ⟨⟨x, hxK⟩, fun hxC' ↦ hxC ⟨⟨x, hxK⟩, hxC', rfl⟩, rfl⟩
      rw [← himg, ← hi_ce.measurableEmbedding.comap_apply]
      exact hC'_zero
    choose C_n hC_sub hC_cnt hC_zero using hC_ex
    let C : Set X := ⋃ n, C_n n
    have hC_cnt' : C.Countable := Set.countable_iUnion hC_cnt
    have hsub : (stoneCechUnit '' C)ᶜ ⊆
        (stoneCechUnit '' ⋃ n, K n)ᶜ ∪ ⋃ n, stoneCechUnit '' (K n \ C_n n) := fun z hz ↦ by
      by_cases hzS : z ∈ stoneCechUnit '' ⋃ n, K n
      · obtain ⟨x, hxS, rfl⟩ := hzS
        obtain ⟨n, hxK⟩ := Set.mem_iUnion.mp hxS
        refine Or.inr (Set.mem_iUnion.mpr ⟨n, x, ⟨hxK, fun hxCn ↦ ?_⟩, rfl⟩)
        exact hz ⟨x, Set.mem_iUnion.mpr ⟨n, hxCn⟩, rfl⟩
      · exact Or.inl hzS
    refine mem_isMeasureClass_d.mpr ⟨C, hC_cnt', measure_mono_null hsub ?_⟩
    exact measure_union_null hS_zero (measure_iUnion_null hC_zero)

/-- **Proposition `p:umnR-ast`**: for $p \in \{a, \sigma, \tau\}$, a Tychonoff space `X` is
universally $p$-measure zero if and only if it is universally $p$-measurable and every compact
subset of `X` is scattered. -/
theorem universallyPMeasureZero_iff {p : MeasureClass}
    (hp : p ∈ ({MeasureClass.a, .sigma, .tau} : Set MeasureClass))
    (X : Type*) [TopologicalSpace X] [T35Space X] :
    IsUniversallyPMeasureZero p X ↔
      IsUniversallyPMeasurable p X ∧
        ∀ K : Set X, IsCompact K → TopologicalSpace.IsScatteredSpace K := by
  have hRp : isMeasureClass .R X ⊆ isMeasureClass p X := by
    rcases hp with rfl | rfl | rfl
    · exact (isMeasureClass_R_subset_tau X).trans
        ((isMeasureClass_tau_subset_sigma X).trans (isMeasureClass_sigma_subset_a X))
    · exact (isMeasureClass_R_subset_tau X).trans (isMeasureClass_tau_subset_sigma X)
    · exact isMeasureClass_R_subset_tau X
  have hdR : isMeasureClass .d X ⊆ isMeasureClass .R X := isMeasureClass_d_subset_R X
  rw [isUniversallyPMeasureZero_iff, isUniversallyPQMeasurable_iff,
    isUniversallyPMeasurable_iff, isUniversallyPQMeasurable_iff,
    ← universallyRMeasureZero_iff_forall_compact_isScattered,
    isUniversallyPMeasureZero_iff, isUniversallyPQMeasurable_iff]
  refine ⟨fun hpd ↦ ⟨?_, ?_⟩, fun ⟨hpR, hRd⟩ ↦ hpR.trans hRd⟩
  · exact Set.Subset.antisymm (hpd ▸ hdR) hRp
  · exact Set.Subset.antisymm (hRp.trans (hpd ▸ Subset.rfl)) hdR

end UniversalMeasureZero

end Papers.arxiv_2609_14414
