module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The converse to Borsuk's
   result on fans fails", arXiv:2604.12517, https://arxiv.org/abs/2604.12517. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.Dendroid
public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.Connected.Continuum
import PaperLib.Topology.Dimension.SeparableCoincidence
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Dimension Theory Preliminaries and the Standard Cantor Map

This module formalizes the topological dimension preliminaries and the standard Cantor surjection
`cantorSet → unitInterval` used in Section 2 and Section 3 of Vejnar (`arXiv:2604.12517`):

- Countable closed sum theorem for covering dimension (`hasCoveringDimLE_of_countable_closed_union`)
  and coincidence of covering and small inductive dimension
  (`smallInductiveDimension_eq_one_of_le`) on separable metrizable spaces.
- Upper bound `dim T ≤ 1` for any compact Hausdorff space `T` admitting a continuous surjection
  `f : cantorSet → T` whose fibers have cardinality at most `2`, with `2`-element fibers occurring
  only countably many times (`hasCoveringDimLE_one_of_countable_two_fibers`).
- Uncountability of `cantorSet`, uncountability of singleton fibers of an at-most-`2`-to-`1`
  surjection `cantorSet → T`, and nonemptiness of the `2`-fiber locus when `T` is connected.
- Construction and exact fiber classification of the standard Cantor surjection
  `cantorToUnitInterval : cantorSet → unitInterval`.

## Main declarations

- `Papers.arxiv_2604_12517.hasCoveringDimLE_of_countable_closed_union`
- `Papers.arxiv_2604_12517.smallInductiveDimension_eq_one_of_le`
- `Papers.arxiv_2604_12517.hasCoveringDimLE_one_of_countable_two_fibers`
- `Papers.arxiv_2604_12517.cantorSet_uncountable`
- `Papers.arxiv_2604_12517.uncountable_and_twoFibers_nonempty`
- `Papers.arxiv_2604_12517.cantorZero`, `Papers.arxiv_2604_12517.cantorOne`
- `Papers.arxiv_2604_12517.cantorToUnitInterval`
- `Papers.arxiv_2604_12517.cantorToUnitInterval_fiber_encard_le_two`
- `Papers.arxiv_2604_12517.cantorToUnitInterval_twoFibers_countable`
- `Papers.arxiv_2604_12517.cantorToUnitInterval_twoFibers_infinite`

## Source correspondence

- `main.tex`, Section 2 (`countablesumtheorem`, lines 145–153),
  Section 3 Notation (lines 172–177), and Section 3 Generalization (lines 335–336).
-/

@[expose] public section

namespace Papers.arxiv_2604_12517

open Set Filter Topology TopologicalSpace

section DimensionPreliminaries

/-- Countable closed sum theorem for covering dimension on metrizable spaces: if `X` is a
metrizable space covered by a countable family of closed sets `F i` each satisfying
`HasCoveringDimLE (F i) n`, then `HasCoveringDimLE X n`. -/
theorem hasCoveringDimLE_of_countable_closed_union {X ι : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [Countable ι] {F : ι → Set X} (hF_closed : ∀ i, IsClosed (F i))
    (hF_cov : (⋃ i, F i) = univ) {n : ℕ} (hF_dim : ∀ i, HasCoveringDimLE (F i) n) :
    HasCoveringDimLE X n :=
  hasCoveringDimLE_of_countable_isClosed_cover hF_closed hF_cov hF_dim

/-- For a separable metrizable space `X`, `HasCoveringDimLE X 1` together with
`¬ HasCoveringDimLE X 0` implies `smallInductiveDimension X = 1`. -/
theorem smallInductiveDimension_eq_one_of_le {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] (h1 : HasCoveringDimLE X 1)
    (h0 : ¬ HasCoveringDimLE X 0) : smallInductiveDimension X = 1 := by
  rw [smallInductiveDimension_eq_coveringDim X]
  have hlt : ¬ HasCoveringDimLT X 1 := by
    intro hlt1
    have hsm : HasSmallInductiveDimensionLE X 0 :=
      hasCoveringDimLT_iff_hasSmallInductiveDimensionLT.mp hlt1
    exact h0 (hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mpr hsm)
  exact coveringDim_eq 1 h1 hlt

/-- Every countable compact Hausdorff space `K` has covering dimension at most `0`. -/
theorem hasCoveringDimLE_zero_of_countable_compact_t2 {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Countable K] : HasCoveringDimLE K 0 := by
  have : Countable (univ : Set K) := Set.countable_univ
  refine hasCoveringDimLE_of_countable_isClosed_cover (ι := K)
    (F := fun x ↦ ({x} : Set K)) (fun _ ↦ isClosed_singleton) (iUnion_of_singleton K) ?_
  intro x
  exact hasCoveringDimLE_zero_of_subsingleton ({x} : Set K)

/-- `cantorSet` is compact. -/
theorem isCompact_cantorSet : IsCompact cantorSet :=
  isCompact_Icc.of_isClosed_subset isClosed_cantorSet cantorSet_subset_unitInterval

/-- `cantorSet` is zero-dimensional (`ZeroDimensionalSpace cantorSet`). -/
theorem zeroDimensionalSpace_cantorSet : ZeroDimensionalSpace cantorSet := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]
  intro c U hU hcU
  have h0 := zeroDimensionalSpace_cantor
  rw [zeroDimensionalSpace_iff_forall_isOpen] at h0
  obtain ⟨V, hV_cl, hcV, hVU⟩ := h0 (cantorSetHomeomorphNatToBool c)
    (cantorSetHomeomorphNatToBool.symm ⁻¹' U)
    (hU.preimage cantorSetHomeomorphNatToBool.symm.continuous)
    (by simpa using hcU)
  refine ⟨cantorSetHomeomorphNatToBool ⁻¹' V,
    hV_cl.preimage cantorSetHomeomorphNatToBool.continuous, hcV, fun x hx ↦ ?_⟩
  have hmem := hVU hx
  rw [mem_preimage, Homeomorph.symm_apply_apply] at hmem
  exact hmem

/-- If `T` is a compact Hausdorff space and `f : cantorSet → T` is a continuous surjection whose
fibers all have cardinality at most `2`, with `2`-element fibers occurring only countably often,
then `T` is second-countable, metrizable, and satisfies `HasCoveringDimLE T 1`. -/
theorem hasCoveringDimLE_one_of_countable_two_fibers {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (f : cantorSet → T) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    SecondCountableTopology T ∧ MetrizableSpace T ∧ HasCoveringDimLE T 1 := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hclosed : IsClosedMap f := hf_cont.isClosedMap
  have hsec : SecondCountableTopology T :=
    secondCountableTopology_of_isClosedMap_surjective hf_cont hclosed hf_surj
      fun y ↦ (isClosed_singleton.preimage hf_cont).isCompact
  have hmet : MetrizableSpace T := TopologicalSpace.metrizableSpace_of_t3_secondCountable T
  refine ⟨hsec, hmet, ?_⟩
  rw [hasCoveringDimLE_iff_hasSmallInductiveDimensionLE]
  change HasSmallInductiveDimensionLT T 2
  rw [hasSmallInductiveDimensionLT_succ_iff]
  intro y U hU hyU
  have hFy_fin : (f ⁻¹' {y}).Finite :=
    Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top (by decide) (hf_le2 y))
  have hclopen_each : ∀ c ∈ f ⁻¹' {y},
      ∃ V : Set cantorSet, IsClopen V ∧ c ∈ V ∧ V ⊆ f ⁻¹' U := by
    intro c hc
    have hzero := zeroDimensionalSpace_cantorSet
    rw [zeroDimensionalSpace_iff_forall_isOpen] at hzero
    have hcU : c ∈ f ⁻¹' U := by
      rw [mem_preimage] at hc ⊢
      rw [mem_singleton_iff] at hc
      rwa [hc]
    exact hzero c (f ⁻¹' U) (hU.preimage hf_cont) hcU
  choose! Vc hVc_clopen hVc_mem hVc_sub using hclopen_each
  let V : Set cantorSet := ⋃ c ∈ f ⁻¹' {y}, Vc c
  have hV_clopen : IsClopen V := hFy_fin.isClopen_biUnion hVc_clopen
  have hFy_sub_V : f ⁻¹' {y} ⊆ V := fun c hc ↦ mem_biUnion hc (hVc_mem c hc)
  have hV_sub_U : V ⊆ f ⁻¹' U := iUnion₂_subset hVc_sub
  let W : Set T := (f '' Vᶜ)ᶜ
  have hVc_closed : IsClosed (f '' Vᶜ) :=
    (hV_clopen.isOpen.isClosed_compl.isCompact.image hf_cont).isClosed
  have hW_open : IsOpen W := hVc_closed.isOpen_compl
  have hyW : y ∈ W := by
    rintro ⟨c, hcVc, rfl⟩
    exact hcVc (hFy_sub_V rfl)
  have hW_sub_U : W ⊆ U := by
    intro z hzW
    obtain ⟨c, rfl⟩ := hf_surj z
    by_cases hcV : c ∈ V
    · exact hV_sub_U hcV
    · exact (hzW ⟨c, hcV, rfl⟩).elim
  have hV_closed : IsClosed (f '' V) :=
    (hV_clopen.isClosed.isCompact.image hf_cont).isClosed
  have hW_sub_fV : W ⊆ f '' V := by
    intro z hzW
    obtain ⟨c, rfl⟩ := hf_surj z
    by_cases hcV : c ∈ V
    · exact ⟨c, hcV, rfl⟩
    · exact (hzW ⟨c, hcV, rfl⟩).elim
  have hclW_sub : closure W ⊆ f '' V := closure_minimal hW_sub_fV hV_closed
  have hfr_sub : frontier W ⊆ {z : T | (f ⁻¹' {z}).encard = 2} := by
    intro z hz_fr
    have hz_cl : z ∈ f '' V := hclW_sub hz_fr.1
    have hz_notW : z ∉ W := by
      rw [frontier, hW_open.interior_eq] at hz_fr
      exact hz_fr.2
    have hz_fVc : z ∈ f '' Vᶜ := not_not.mp hz_notW
    obtain ⟨c₁, hc₁V, rfl⟩ := hz_cl
    obtain ⟨c₂, hc₂Vc, hc₂_eq⟩ := hz_fVc
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hc₂Vc (h ▸ hc₁V)
    have hpair_sub : ({c₁, c₂} : Set cantorSet) ⊆ f ⁻¹' {f c₁} := by
      rintro c (rfl | h)
      · rfl
      · rw [mem_singleton_iff.mp h]; exact hc₂_eq
    have hge2 : (2 : ℕ∞) ≤ (f ⁻¹' {f c₁}).encard := by
      calc (2 : ℕ∞) = ({c₁, c₂} : Set cantorSet).encard := (encard_pair hc_ne).symm
        _ ≤ (f ⁻¹' {f c₁}).encard := encard_le_encard hpair_sub
    exact le_antisymm (hf_le2 (f c₁)) hge2
  have hfr_cnt : (frontier W).Countable := hf_cnt.mono hfr_sub
  have : Countable (frontier W) := hfr_cnt.to_subtype
  have : CompactSpace (frontier W) := isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
  have hfr_dim0 : HasCoveringDimLE (frontier W) 0 := hasCoveringDimLE_zero_of_countable_compact_t2
  have hfr_small : HasSmallInductiveDimensionLT (frontier W) 1 :=
    hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mp hfr_dim0
  exact ⟨W, hW_open, hyW, hW_sub_U, hfr_small⟩

end DimensionPreliminaries

section CantorProperties

/-- `1 ∈ cantorSet`, witnessed by the constant sequence `2` in base `3`. -/
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  have hmem := ofDigits_bool_to_fin_three_mem_cantorSet (fun _ ↦ true)
  have heq : Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) = 1 :=
    Real.ofDigits_const_last_eq_one 2
  simpa only [Bool.cond_true, heq] using hmem

/-- The distinguished left endpoint `0 ∈ cantorSet`. -/
noncomputable def cantorZero : cantorSet := ⟨0, zero_mem_cantorSet⟩

/-- The distinguished right endpoint `1 ∈ cantorSet`. -/
noncomputable def cantorOne : cantorSet := ⟨1, one_mem_cantorSet⟩

@[simp]
lemma coe_cantorZero : (cantorZero : ℝ) = 0 := rfl

@[simp]
lemma coe_cantorOne : (cantorOne : ℝ) = 1 := rfl

lemma cantorZero_ne_cantorOne : cantorZero ≠ cantorOne := by
  intro h
  have := congrArg Subtype.val h
  norm_num at this

/-- `cantorSet` is not connected (separated by `(-∞, 1/2)` and `(1/2, ∞)`). -/
theorem not_connectedSpace_cantorSet : ¬ ConnectedSpace cantorSet := by
  intro hconn
  have hhalf : (1 / 2 : ℝ) ∉ cantorSet := by
    intro hmem
    have h1 : (1 / 2 : ℝ) ∈ preCantorSet 1 := mem_iInter.mp hmem 1
    simp only [preCantorSet_succ, preCantorSet_zero, mem_union, mem_image, mem_Icc] at h1
    rcases h1 with ⟨x, ⟨hx0, hx1⟩, hx⟩ | ⟨x, ⟨hx0, hx1⟩, hx⟩ <;> linarith
  have hpre : IsPreconnected (univ : Set cantorSet) := isPreconnected_univ
  let U : Set cantorSet := {c | (c : ℝ) < 1 / 2}
  let V : Set cantorSet := {c | 1 / 2 < (c : ℝ)}
  have hU : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const continuous_subtype_val
  have hcov : (univ : Set cantorSet) ⊆ U ∪ V := by
    intro c _
    rcases lt_trichotomy (c : ℝ) (1 / 2) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact (hhalf (heq ▸ c.2)).elim
    · exact Or.inr hgt
  have hdisj : (univ : Set cantorSet) ∩ (U ∩ V) = ∅ := by
    ext c
    simp only [mem_inter_iff, mem_univ, true_and, mem_empty_iff_false, iff_false, not_and, U, V,
      mem_ofPred_eq]
    intro h1 h2
    linarith
  rcases isPreconnected_iff_subset_of_disjoint.mp hpre U V hU hV hcov hdisj with hsubU | hsubV
  · have h1 : cantorOne ∈ U := hsubU (mem_univ cantorOne)
    change (cantorOne : ℝ) < 1 / 2 at h1
    rw [coe_cantorOne] at h1
    norm_num at h1
  · have h0 : cantorZero ∈ V := hsubV (mem_univ cantorZero)
    change 1 / 2 < (cantorZero : ℝ) at h0
    rw [coe_cantorZero] at h0
    norm_num at h0

/-- `cantorSet` is uncountable. -/
theorem cantorSet_uncountable : ¬ Countable cantorSet := by
  intro hcnt
  have hbool : Countable (ℕ → Bool) :=
    Function.Injective.countable cantorSetHomeomorphNatToBool.symm.injective
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n ↦ !(g n n)
  obtain ⟨n, hn⟩ := hg diag
  have hnn := congrFun hn n
  cases hval : g n n <;> simp [diag, hval] at hnn

/-- For any continuous surjection `f : cantorSet → T` onto a connected Hausdorff space whose
fibers all have cardinality at most `2` with countably many `2`-element fibers, `T` is
uncountable, the singleton-fiber locus `{y : T | (f ⁻¹' {y}).encard = 1}` is uncountable,
and `{y : T | (f ⁻¹' {y}).encard = 2}` is nonempty. -/
theorem uncountable_and_twoFibers_nonempty {T : Type*} [TopologicalSpace T] [T2Space T]
    [ConnectedSpace T] (f : cantorSet → T) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    ¬ Countable T ∧
    ¬ {y : T | (f ⁻¹' {y}).encard = 1}.Countable ∧
    {y : T | (f ⁻¹' {y}).encard = 2}.Nonempty := by
  have hT_uncnt : ¬ Countable T := by
    intro hT
    have hcov : (univ : Set cantorSet) = ⋃ y : T, f ⁻¹' {y} := by
      ext c; simp
    have hfin : ∀ y : T, (f ⁻¹' {y}).Finite := fun y ↦
      Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top (by decide) (hf_le2 y))
    have huniv_cnt : (univ : Set cantorSet).Countable := by
      rw [hcov]
      exact countable_iUnion fun y ↦ (hfin y).countable
    exact cantorSet_uncountable (countable_univ_iff.mp huniv_cnt)
  have hsingle_uncnt : ¬ {y : T | (f ⁻¹' {y}).encard = 1}.Countable := by
    intro h1
    have huniv : (univ : Set T) =
        {y : T | (f ⁻¹' {y}).encard = 1} ∪ {y : T | (f ⁻¹' {y}).encard = 2} := by
      ext y
      simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
      have hne : (f ⁻¹' {y}).Nonempty := hf_surj y
      have hpos : 1 ≤ (f ⁻¹' {y}).encard := one_le_encard_iff_nonempty.mpr hne
      have hle := hf_le2 y
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle)
      rw [← hn] at hpos hle ⊢
      norm_cast at hpos hle ⊢
      omega
    exact hT_uncnt (countable_univ_iff.mp (huniv ▸ h1.union hf_cnt))
  have hD_ne : {y : T | (f ⁻¹' {y}).encard = 2}.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hinj : Function.Injective f := by
      intro c₁ c₂ hfeq
      have hle1 : (f ⁻¹' {f c₁}).encard ≤ 1 := by
        have hle := hf_le2 (f c₁)
        have hne2 : (f ⁻¹' {f c₁}).encard ≠ 2 := by
          intro h2
          have : f c₁ ∈ (∅ : Set T) := hemp ▸ h2
          exact this
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle)
        rw [← hn] at hle hne2 ⊢
        norm_cast at hle hne2 ⊢
        omega
      have hss : (f ⁻¹' {f c₁}).Subsingleton := encard_le_one_iff_subsingleton.mp hle1
      exact hss rfl hfeq.symm
    have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
    let e : cantorSet ≃ₜ T :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hf_surj⟩) hf_cont
    exact not_connectedSpace_cantorSet (e.connectedSpace_iff.mpr inferInstance)
  exact ⟨hT_uncnt, hsingle_uncnt, hD_ne⟩

end CantorProperties

section CantorMap

/-- The standard Cantor surjection `f₀ : cantorSet → unitInterval`, sending the ternary Cantor
point `∑ 2 a_i / 3^{i+1}` (`a_i ∈ {0, 1}`) to `∑ a_i / 2^{i+1} ∈ [0, 1]`. -/
noncomputable def cantorToUnitInterval (c : cantorSet) : unitInterval :=
  ⟨Real.ofDigits (fun i ↦ cond (cantorSetHomeomorphNatToBool c i) (1 : Fin 2) 0),
    Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

theorem continuous_cantorToUnitInterval : Continuous cantorToUnitInterval := by
  refine Continuous.subtype_mk (Real.continuous_ofDigits.comp ?_) _
  exact continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ cond b (1 : Fin 2) 0)).comp
      ((continuous_apply i).comp cantorSetHomeomorphNatToBool.continuous)

theorem surjective_cantorToUnitInterval : Function.Surjective cantorToUnitInterval := by
  intro y
  obtain ⟨d, _, hd⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) y.2
  let ω : ℕ → Bool := fun i ↦ decide (d i = 1)
  refine ⟨cantorSetHomeomorphNatToBool.symm ω, ?_⟩
  ext
  simp only [cantorToUnitInterval]
  rw [cantorSetHomeomorphNatToBool.apply_symm_apply]
  convert hd using 2
  ext i
  rcases hdi : d i with ⟨_ | _ | _, hlt⟩
  · simp [ω, hdi]
  · simp [ω, hdi]
  · omega

private lemma ofDigits_binary_eq_zero_iff (d : ℕ → Fin 2) :
    Real.ofDigits d = 0 ↔ ∀ i, d i = 0 := by
  constructor
  · intro h0 i
    have hnonneg : ∀ n, 0 ≤ Real.ofDigitsTerm d n := fun _ ↦ Real.ofDigitsTerm_nonneg
    have hle : Real.ofDigitsTerm d i ≤ Real.ofDigits d :=
      Real.summable_ofDigitsTerm.le_tsum i (fun _ _ ↦ Real.ofDigitsTerm_nonneg)
    have hterm0 : Real.ofDigitsTerm d i = 0 := le_antisymm (h0 ▸ hle) (hnonneg i)
    simp only [Real.ofDigitsTerm, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff',
      Nat.cast_eq_zero, OfNat.ofNat_ne_zero, ne_eq] at hterm0
    rcases hdi : d i with ⟨_ | _ | _, hlt⟩
    · rfl
    · simp [hdi] at hterm0
    · omega
  · intro hd
    simp [Real.ofDigits, Real.ofDigitsTerm, hd]

private lemma ofDigits_binary_eq_one_iff (d : ℕ → Fin 2) :
    Real.ofDigits d = 1 ↔ ∀ i, d i = 1 := by
  constructor
  · intro h1 i
    by_contra hne1
    have hdi0 : d i = 0 := by
      rcases hdi : d i with ⟨_ | _ | _, hlt⟩
      · rfl
      · exact (hne1 hdi).elim
      · omega
    have hle : Real.ofDigits d ≤ 1 - ((2 : ℝ) ^ (i + 1))⁻¹ := by
      have hsum : Real.ofDigits d + ((2 : ℝ) ^ (i + 1))⁻¹ =
          Real.ofDigits (Function.update d i 1) := by
        rw [Real.ofDigits_eq_sum_add_ofDigits d (i + 1),
          Real.ofDigits_eq_sum_add_ofDigits (Function.update d i 1) (i + 1)]
        have htail : Real.ofDigits (fun j ↦ d (j + (i + 1))) =
            Real.ofDigits (fun j ↦ Function.update d i 1 (j + (i + 1))) := by
          congr 1; ext j
          simp [Function.update, show j + (i + 1) ≠ i by omega]
        rw [htail, Finset.sum_range_succ, Finset.sum_range_succ]
        have hprev : ∑ k ∈ Finset.range i, Real.ofDigitsTerm d k =
            ∑ k ∈ Finset.range i, Real.ofDigitsTerm (Function.update d i 1) k :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [Real.ofDigitsTerm, Function.update, (Finset.mem_range.mp hk).ne]
        rw [hprev]
        simp only [Real.ofDigitsTerm, hdi0, Function.update_self, Fin.coe_ofNat_eq_mod,
          Nat.zero_mod, Nat.cast_zero, zero_mul, Nat.one_mod, Nat.cast_one, one_mul]
        ring
      linarith [Real.ofDigits_le_one (Function.update d i 1)]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (i + 1))⁻¹ := by positivity
    linarith
  · intro hd
    have heq : d = fun _ ↦ (1 : Fin 2) := funext hd
    rw [heq]
    exact Real.ofDigits_const_last_eq_one 1

private lemma ofDigits_binary_ne_eq_iff {d₁ d₂ : ℕ → Fin 2} (hne : d₁ ≠ d₂) :
    Real.ofDigits d₁ = Real.ofDigits d₂ ↔
      ∃ n : ℕ, (∀ i < n, d₁ i = d₂ i) ∧
        ((d₁ n = 0 ∧ d₂ n = 1 ∧ (∀ j, d₁ (n + 1 + j) = 1) ∧ ∀ j, d₂ (n + 1 + j) = 0) ∨
         (d₁ n = 1 ∧ d₂ n = 0 ∧ (∀ j, d₁ (n + 1 + j) = 0) ∧ ∀ j, d₂ (n + 1 + j) = 1)) := by
  classical
  have hex : ∃ k, d₁ k ≠ d₂ k := Function.ne_iff.mp hne
  let n : ℕ := Nat.find hex
  have hn_ne : d₁ n ≠ d₂ n := Nat.find_spec hex
  have hn_lt : ∀ i < n, d₁ i = d₂ i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have htail_eq : Real.ofDigits d₁ = Real.ofDigits d₂ ↔
      Real.ofDigits (fun i ↦ d₁ (i + n)) = Real.ofDigits (fun i ↦ d₂ (i + n)) := by
    rw [Real.ofDigits_eq_sum_add_ofDigits d₁ n, Real.ofDigits_eq_sum_add_ofDigits d₂ n]
    have hsum_eq : ∑ i ∈ Finset.range n, Real.ofDigitsTerm d₁ i =
        ∑ i ∈ Finset.range n, Real.ofDigitsTerm d₂ i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Real.ofDigitsTerm, hn_lt i (Finset.mem_range.mp hi)]
    rw [hsum_eq, add_left_cancel_iff, mul_eq_mul_left_iff]
    simp
  have hstep : ∀ (a b : ℕ → Fin 2), a 0 = 0 → b 0 = 1 →
      (Real.ofDigits a = Real.ofDigits b ↔ (∀ j, a (j + 1) = 1) ∧ ∀ j, b (j + 1) = 0) := by
    intro a b ha0 hb0
    rw [Real.ofDigits_eq_sum_add_ofDigits a 1, Real.ofDigits_eq_sum_add_ofDigits b 1]
    simp only [Finset.sum_range_one, Real.ofDigitsTerm, ha0, hb0, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.cast_zero, zero_mul, zero_add, Nat.one_mod, Nat.cast_one, one_mul,
      pow_one]
    have ha_le : (2 : ℝ)⁻¹ * Real.ofDigits (fun i ↦ a (i + 1)) ≤ (2 : ℝ)⁻¹ :=
      mul_le_of_le_one_right (by norm_num) (Real.ofDigits_le_one _)
    have hb_ge : (2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * Real.ofDigits (fun i ↦ b (i + 1)) := by
      have : 0 ≤ (2 : ℝ)⁻¹ * Real.ofDigits (fun i ↦ b (i + 1)) :=
        mul_nonneg (by norm_num) (Real.ofDigits_nonneg _)
      linarith
    constructor
    · intro heq
      have ha1 : Real.ofDigits (fun i ↦ a (i + 1)) = 1 := by linarith
      have hb1 : Real.ofDigits (fun i ↦ b (i + 1)) = 0 := by linarith
      exact ⟨(ofDigits_binary_eq_one_iff _).mp ha1, (ofDigits_binary_eq_zero_iff _).mp hb1⟩
    · rintro ⟨ha1, hb1⟩
      rw [(ofDigits_binary_eq_one_iff _).mpr ha1, (ofDigits_binary_eq_zero_iff _).mpr hb1]
      ring
  constructor
  · intro heq
    rw [htail_eq] at heq
    refine ⟨n, hn_lt, ?_⟩
    rcases hd1 : d₁ n with ⟨_ | _ | _, hk₁⟩ <;> rcases hd2 : d₂ n with ⟨_ | _ | _, hk₂⟩
    · exact (hn_ne (hd1.trans hd2.symm)).elim
    · left
      have hd1' : d₁ n = 0 := hd1
      have hd2' : d₂ n = 1 := hd2
      have h0 : (fun i ↦ d₁ (i + n)) 0 = 0 := by simpa using hd1'
      have h1_eq : (fun i ↦ d₂ (i + n)) 0 = 1 := by simpa using hd2'
      obtain ⟨h1, h2⟩ := (hstep (fun i ↦ d₁ (i + n)) (fun i ↦ d₂ (i + n)) h0 h1_eq).mp heq
      exact ⟨rfl, rfl,
        fun j ↦ by simpa [Nat.add_assoc, Nat.add_comm] using h1 j,
        fun j ↦ by simpa [Nat.add_assoc, Nat.add_comm] using h2 j⟩
    · omega
    · right
      have hd1' : d₁ n = 1 := hd1
      have hd2' : d₂ n = 0 := hd2
      have h0 : (fun i ↦ d₂ (i + n)) 0 = 0 := by simpa using hd2'
      have h1_eq : (fun i ↦ d₁ (i + n)) 0 = 1 := by simpa using hd1'
      obtain ⟨h1, h2⟩ := (hstep (fun i ↦ d₂ (i + n)) (fun i ↦ d₁ (i + n)) h0 h1_eq).mp heq.symm
      exact ⟨rfl, rfl,
        fun j ↦ by simpa [Nat.add_assoc, Nat.add_comm] using h2 j,
        fun j ↦ by simpa [Nat.add_assoc, Nat.add_comm] using h1 j⟩
    · exact (hn_ne (hd1.trans hd2.symm)).elim
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨m, hm_lt, hcase⟩
    have hmn : m = n := by
      by_contra hmn
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · rcases hcase with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ <;>
          exact absurd (hn_lt m hlt) (by rw [h0, h1]; decide)
      · exact hmn rfl
      · exact hn_ne (hm_lt n hgt)
    subst hmn
    rw [htail_eq]
    rcases hcase with ⟨hd1, hd2, h1, h2⟩ | ⟨hd1, hd2, h1, h2⟩
    · exact (hstep (fun i ↦ d₁ (i + n)) (fun i ↦ d₂ (i + n))
        (by simpa using hd1) (by simpa using hd2)).mpr
        ⟨fun j ↦ by simpa [Nat.add_assoc, Nat.add_comm] using h1 j,
         fun j ↦ by simpa [Nat.add_assoc, Nat.add_comm] using h2 j⟩
    · exact ((hstep (fun i ↦ d₂ (i + n)) (fun i ↦ d₁ (i + n))
        (by simpa using hd2) (by simpa using hd1)).mpr
        ⟨fun j ↦ by simpa [Nat.add_assoc, Nat.add_comm] using h2 j,
         fun j ↦ by simpa [Nat.add_assoc, Nat.add_comm] using h1 j⟩).symm

/-- Every fiber of `cantorToUnitInterval` has cardinality at most `2`. -/
theorem cantorToUnitInterval_fiber_encard_le_two (y : unitInterval) :
    (cantorToUnitInterval ⁻¹' {y}).encard ≤ 2 := by
  by_cases hss : (cantorToUnitInterval ⁻¹' {y}).Subsingleton
  · exact (encard_le_one_iff_subsingleton.mpr hss).trans (by decide)
  · rw [Set.not_subsingleton_iff] at hss
    obtain ⟨c₁, hc₁, c₂, hc₂, h12⟩ := hss
    let d : cantorSet → ℕ → Fin 2 := fun c i ↦ cond (cantorSetHomeomorphNatToBool c i) 1 0
    have hd_inj : Function.Injective d := by
      intro a b hab
      apply cantorSetHomeomorphNatToBool.injective
      ext i
      have hi := congrFun hab i
      cases ha : cantorSetHomeomorphNatToBool a i <;>
        cases hb : cantorSetHomeomorphNatToBool b i <;> simp_all [d]
    have heq12 : Real.ofDigits (d c₁) = Real.ofDigits (d c₂) :=
      (congrArg Subtype.val hc₁).trans (congrArg Subtype.val hc₂).symm
    obtain ⟨n, hn_lt, hcase12⟩ := (ofDigits_binary_ne_eq_iff (hd_inj.ne h12)).mp heq12
    have hsub : cantorToUnitInterval ⁻¹' {y} ⊆ {c₁, c₂} := by
      intro c₃ hc₃
      simp only [mem_insert_iff, mem_singleton_iff]
      by_contra hne
      push Not at hne
      rcases hne with ⟨h31, h32⟩
      have heq13 : Real.ofDigits (d c₁) = Real.ofDigits (d c₃) :=
        (congrArg Subtype.val hc₁).trans (congrArg Subtype.val hc₃).symm
      obtain ⟨m, hm_lt, hcase13⟩ := (ofDigits_binary_ne_eq_iff (hd_inj.ne h31.symm)).mp heq13
      have hnm : n = m := by
        by_contra hnm
        rcases lt_trichotomy n m with hlt | rfl | hgt
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have hne_step : d c₁ (n + k + 1) ≠ d c₁ (n + k + 1 + 1) := by
            rcases hcase13 with ⟨h0, _, h1, _⟩ | ⟨h1, _, h0, _⟩
            · have h10 := h1 0
              rw [h0, h10]
              decide
            · have h00 := h0 0
              rw [h1, h00]
              decide
          have heq_step : d c₁ (n + k + 1) = d c₁ (n + k + 1 + 1) := by
            rcases hcase12 with ⟨_, _, h1, _⟩ | ⟨_, _, h0, _⟩
            · have ha : d c₁ (n + k + 1) = 1 := by convert h1 k using 2; omega
              have hb : d c₁ (n + k + 1 + 1) = 1 := by convert h1 (k + 1) using 2; omega
              exact ha.trans hb.symm
            · have ha : d c₁ (n + k + 1) = 0 := by convert h0 k using 2; omega
              have hb : d c₁ (n + k + 1 + 1) = 0 := by convert h0 (k + 1) using 2; omega
              exact ha.trans hb.symm
          exact hne_step heq_step
        · exact hnm rfl
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
          have hne_step : d c₁ (m + k + 1) ≠ d c₁ (m + k + 1 + 1) := by
            rcases hcase12 with ⟨h0, _, h1, _⟩ | ⟨h1, _, h0, _⟩
            · have h10 := h1 0
              rw [h0, h10]
              decide
            · have h00 := h0 0
              rw [h1, h00]
              decide
          have heq_step : d c₁ (m + k + 1) = d c₁ (m + k + 1 + 1) := by
            rcases hcase13 with ⟨_, _, h1, _⟩ | ⟨_, _, h0, _⟩
            · have ha : d c₁ (m + k + 1) = 1 := by convert h1 k using 2; omega
              have hb : d c₁ (m + k + 1 + 1) = 1 := by convert h1 (k + 1) using 2; omega
              exact ha.trans hb.symm
            · have ha : d c₁ (m + k + 1) = 0 := by convert h0 k using 2; omega
              have hb : d c₁ (m + k + 1 + 1) = 0 := by convert h0 (k + 1) using 2; omega
              exact ha.trans hb.symm
          exact hne_step heq_step
      subst hnm
      apply hd_inj.ne h32
      ext i
      rcases lt_trichotomy i n with hlt | rfl | hgt
      · exact congrArg Fin.val ((hm_lt i hlt).symm.trans (hn_lt i hlt))
      · rcases hcase12 with ⟨h10, h21, _⟩ | ⟨h11, h20, _⟩ <;>
          rcases hcase13 with ⟨h10', h31', _⟩ | ⟨h11', h30, _⟩
        · exact congrArg Fin.val (h31'.trans h21.symm)
        · have h01 : (0 : Fin 2) = 1 := h10.symm.trans h11'
          exact absurd h01 (by decide)
        · have h10'' : (1 : Fin 2) = 0 := h11.symm.trans h10'
          exact absurd h10'' (by decide)
        · exact congrArg Fin.val (h30.trans h20.symm)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        rcases hcase12 with ⟨h10, _, _, h2tail⟩ | ⟨h11, _, _, h2tail⟩ <;>
          rcases hcase13 with ⟨h10', _, _, h3tail⟩ | ⟨h11', _, _, h3tail⟩
        · have h2 : d c₂ (n + k + 1) = 0 := by convert h2tail k using 2; omega
          have h3 : d c₃ (n + k + 1) = 0 := by convert h3tail k using 2; omega
          exact congrArg Fin.val (h3.trans h2.symm)
        · have h01 : (0 : Fin 2) = 1 := h10.symm.trans h11'
          exact absurd h01 (by decide)
        · have h10'' : (1 : Fin 2) = 0 := h11.symm.trans h10'
          exact absurd h10'' (by decide)
        · have h2 : d c₂ (n + k + 1) = 1 := by convert h2tail k using 2; omega
          have h3 : d c₃ (n + k + 1) = 1 := by convert h3tail k using 2; omega
          exact congrArg Fin.val (h3.trans h2.symm)
    calc (cantorToUnitInterval ⁻¹' {y}).encard ≤ ({c₁, c₂} : Set cantorSet).encard :=
          encard_le_encard hsub
      _ = 2 := encard_pair h12

private lemma cantorSetHomeomorphNatToBool_symm_false :
    cantorSetHomeomorphNatToBool.symm (fun _ ↦ false) = cantorZero := by
  apply Subtype.ext
  rw [coe_cantorZero]
  have h0 : Real.ofDigits (fun _ : ℕ ↦ (0 : Fin 3)) = 0 := by
    simp [Real.ofDigits, Real.ofDigitsTerm]
  exact h0

private lemma cantorSetHomeomorphNatToBool_symm_true :
    cantorSetHomeomorphNatToBool.symm (fun _ ↦ true) = cantorOne := by
  apply Subtype.ext
  rw [coe_cantorOne]
  exact Real.ofDigits_const_last_eq_one 2

/-- The unique preimage of `0` under `cantorToUnitInterval` is `cantorZero`. -/
theorem cantorToUnitInterval_preimage_zero :
    cantorToUnitInterval ⁻¹' {(0 : unitInterval)} = {cantorZero} := by
  ext c
  simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, cantorToUnitInterval,
    Set.Icc.coe_zero, coe_cantorZero]
  rw [ofDigits_binary_eq_zero_iff]
  constructor
  · intro h
    have hω : cantorSetHomeomorphNatToBool c = fun _ ↦ false := by
      ext i
      have hi := h i
      cases hb : cantorSetHomeomorphNatToBool c i <;> simp_all
    have hc : c = cantorZero := by
      apply cantorSetHomeomorphNatToBool.injective
      rw [hω, ← cantorSetHomeomorphNatToBool_symm_false,
        cantorSetHomeomorphNatToBool.apply_symm_apply]
    exact congrArg Subtype.val hc
  · intro hci i
    have hce : c = cantorZero := Subtype.ext hci
    subst hce
    have h0 : cantorSetHomeomorphNatToBool cantorZero = fun _ ↦ false := by
      rw [← cantorSetHomeomorphNatToBool_symm_false,
        cantorSetHomeomorphNatToBool.apply_symm_apply]
    simp [h0]

/-- The unique preimage of `1` under `cantorToUnitInterval` is `cantorOne`. -/
theorem cantorToUnitInterval_preimage_one :
    cantorToUnitInterval ⁻¹' {(1 : unitInterval)} = {cantorOne} := by
  ext c
  simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, cantorToUnitInterval,
    Set.Icc.coe_one, coe_cantorOne]
  rw [ofDigits_binary_eq_one_iff]
  constructor
  · intro h
    have hω : cantorSetHomeomorphNatToBool c = fun _ ↦ true := by
      ext i
      have hi := h i
      cases hb : cantorSetHomeomorphNatToBool c i <;> simp_all
    have hc : c = cantorOne := by
      apply cantorSetHomeomorphNatToBool.injective
      rw [hω, ← cantorSetHomeomorphNatToBool_symm_true,
        cantorSetHomeomorphNatToBool.apply_symm_apply]
    exact congrArg Subtype.val hc
  · intro hci i
    have hce : c = cantorOne := Subtype.ext hci
    subst hce
    have h1 : cantorSetHomeomorphNatToBool cantorOne = fun _ ↦ true := by
      rw [← cantorSetHomeomorphNatToBool_symm_true,
        cantorSetHomeomorphNatToBool.apply_symm_apply]
    simp [h1]

private noncomputable def dyadicSeq (n : ℕ) (p : Fin n → Fin 2) : ℕ → Fin 2 :=
  fun i ↦ if h : i < n then p ⟨i, h⟩ else if i = n then 1 else 0

private noncomputable def dyadicUnitInterval (n : ℕ) (p : Fin n → Fin 2) : unitInterval :=
  ⟨Real.ofDigits (dyadicSeq n p), Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- The set of points in `unitInterval` with a `2`-element fiber under `cantorToUnitInterval` is
countable. -/
theorem cantorToUnitInterval_twoFibers_countable :
    {y : unitInterval | (cantorToUnitInterval ⁻¹' {y}).encard = 2}.Countable := by
  have hsub : {y : unitInterval | (cantorToUnitInterval ⁻¹' {y}).encard = 2} ⊆
      range (fun q : Σ n : ℕ, (Fin n → Fin 2) ↦ dyadicUnitInterval q.1 q.2) := by
    intro y hy
    obtain ⟨c₁, c₂, hc₁, hc₂, h12⟩ := one_lt_encard_iff.mp (by rw [hy]; decide)
    let d : cantorSet → ℕ → Fin 2 := fun c i ↦ cond (cantorSetHomeomorphNatToBool c i) 1 0
    have hd_inj : Function.Injective d := by
      intro a b hab
      apply cantorSetHomeomorphNatToBool.injective
      ext i
      have hi := congrFun hab i
      cases ha : cantorSetHomeomorphNatToBool a i <;>
        cases hb : cantorSetHomeomorphNatToBool b i <;> simp_all [d]
    have heq12 : Real.ofDigits (d c₁) = Real.ofDigits (d c₂) :=
      (congrArg Subtype.val hc₁).trans (congrArg Subtype.val hc₂).symm
    obtain ⟨n, _, hcase⟩ := (ofDigits_binary_ne_eq_iff (hd_inj.ne h12)).mp heq12
    rcases hcase with ⟨_, h21, _, h2tail⟩ | ⟨h11, _, h1tail, _⟩
    · refine ⟨⟨n, fun i ↦ d c₂ i⟩, Subtype.ext ?_⟩
      rw [← congrArg Subtype.val hc₂]
      dsimp only [dyadicUnitInterval, cantorToUnitInterval]
      congr 1
      ext i
      rcases lt_trichotomy i n with hlt | rfl | hgt
      · simp [dyadicSeq, d, hlt]
      · simp only [dyadicSeq, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        exact congrArg Fin.val h21.symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        have hnotlt : ¬ (n + k + 1 < n) := by omega
        have hne_n : n + k + 1 ≠ n := by omega
        have htail : d c₂ (n + k + 1) = 0 := by convert h2tail k using 2; omega
        simp only [dyadicSeq, hnotlt, hne_n, ↓reduceDIte, ↓reduceIte]
        exact congrArg Fin.val htail.symm
    · refine ⟨⟨n, fun i ↦ d c₁ i⟩, Subtype.ext ?_⟩
      rw [← congrArg Subtype.val hc₁]
      dsimp only [dyadicUnitInterval, cantorToUnitInterval]
      congr 1
      ext i
      rcases lt_trichotomy i n with hlt | rfl | hgt
      · simp [dyadicSeq, d, hlt]
      · simp only [dyadicSeq, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        exact congrArg Fin.val h11.symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        have hnotlt : ¬ (n + k + 1 < n) := by omega
        have hne_n : n + k + 1 ≠ n := by omega
        have htail : d c₁ (n + k + 1) = 0 := by convert h1tail k using 2; omega
        simp only [dyadicSeq, hnotlt, hne_n, ↓reduceDIte, ↓reduceIte]
        exact congrArg Fin.val htail.symm
  exact (countable_range _).mono hsub

/-- The set of points in `unitInterval` with a `2`-element fiber under `cantorToUnitInterval` is
infinite. -/
theorem cantorToUnitInterval_twoFibers_infinite :
    {y : unitInterval | (cantorToUnitInterval ⁻¹' {y}).encard = 2}.Infinite := by
  let seq : ℕ → unitInterval := fun n ↦ dyadicUnitInterval n (fun _ ↦ 0)
  have hmem : ∀ n : ℕ, seq n ∈ {y : unitInterval | (cantorToUnitInterval ⁻¹' {y}).encard = 2} := by
    intro n
    let ω₁ : ℕ → Bool := fun i ↦ decide (i = n)
    let ω₂ : ℕ → Bool := fun i ↦ decide (n < i)
    let c₁ : cantorSet := cantorSetHomeomorphNatToBool.symm ω₁
    let c₂ : cantorSet := cantorSetHomeomorphNatToBool.symm ω₂
    have h12 : c₁ ≠ c₂ := by
      intro h
      have hω := congrFun (cantorSetHomeomorphNatToBool.symm.injective h) n
      simp [ω₁, ω₂] at hω
    have hc₁ : cantorToUnitInterval c₁ = seq n := by
      ext
      dsimp only [cantorToUnitInterval, seq, dyadicUnitInterval]
      rw [cantorSetHomeomorphNatToBool.apply_symm_apply]
      congr 1
      ext i
      rcases lt_trichotomy i n with hlt | rfl | hgt
      · simp [ω₁, dyadicSeq, hlt, hlt.ne]
      · simp [ω₁, dyadicSeq]
      · simp [ω₁, dyadicSeq, hgt.not_gt, hgt.ne']
    have hc₂ : cantorToUnitInterval c₂ = seq n := by
      rw [← hc₁]
      ext
      dsimp only [cantorToUnitInterval]
      rw [cantorSetHomeomorphNatToBool.apply_symm_apply,
        cantorSetHomeomorphNatToBool.apply_symm_apply]
      refine (ofDigits_binary_ne_eq_iff (by
        intro h
        have h0 := congrFun h n
        simp [ω₁, ω₂] at h0)).mpr ⟨n, fun i hi ↦ ?_, Or.inl ⟨?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩⟩
      · have hne_i : i ≠ n := hi.ne
        have hnotgt_i : ¬ (n < i) := hi.not_gt
        simp [ω₁, ω₂, hne_i, hnotgt_i]
      · simp [ω₂]
      · simp [ω₁]
      · have hgt_j : n < n + 1 + j := by omega
        simp [ω₂, hgt_j]
      · have hne_j : n + 1 + j ≠ n := by omega
        simp [ω₁, hne_j]
    have hge2 : (2 : ℕ∞) ≤ (cantorToUnitInterval ⁻¹' {seq n}).encard := by
      calc (2 : ℕ∞) = ({c₁, c₂} : Set cantorSet).encard := (encard_pair h12).symm
        _ ≤ (cantorToUnitInterval ⁻¹' {seq n}).encard :=
            encard_le_encard (insert_subset hc₁ (singleton_subset_iff.mpr hc₂))
    exact le_antisymm (cantorToUnitInterval_fiber_encard_le_two (seq n)) hge2
  have hinj : Function.Injective seq := by
    intro m n hmn
    have hval : (seq m : ℝ) = (seq n : ℝ) := congrArg Subtype.val hmn
    have hformula : ∀ k : ℕ, (seq k : ℝ) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
      intro k
      dsimp only [seq, dyadicUnitInterval]
      rw [Real.ofDigits_eq_sum_add_ofDigits _ (k + 1)]
      have htail : Real.ofDigits (fun i ↦ dyadicSeq k (fun _ ↦ 0) (i + (k + 1))) = 0 := by
        rw [ofDigits_binary_eq_zero_iff]
        intro i
        have h1 : ¬ (i + (k + 1) < k) := by omega
        have h2 : i + (k + 1) ≠ k := by omega
        simp [dyadicSeq, h1, h2]
      rw [htail, mul_zero, add_zero, Finset.sum_range_succ]
      have hzero : ∑ i ∈ Finset.range k, Real.ofDigitsTerm (dyadicSeq k (fun _ ↦ 0)) i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [Real.ofDigitsTerm, dyadicSeq, Finset.mem_range.mp hi]
      rw [hzero, zero_add]
      simp [Real.ofDigitsTerm, dyadicSeq]
    rw [hformula m, hformula n, inv_inj] at hval
    have hnat : m + 1 = n + 1 :=
      (pow_right_inj₀ (by norm_num) (by norm_num)).mp hval
    omega
  exact (infinite_range_of_injective hinj).mono (range_subset_iff.mpr hmem)

end CantorMap

end Papers.arxiv_2604_12517
