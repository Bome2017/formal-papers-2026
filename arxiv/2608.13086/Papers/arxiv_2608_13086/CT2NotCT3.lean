module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.OptVietoris
public import Papers.arxiv_2608_13086.Basic
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.Topology.Cardinal.Pondiczery
import PaperLib.Topology.Metrizable.ProductWeight
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Weight-Density Equality for $CT_3$-Spaces and Order-Theoretic $CT_2$-Criteria

This module formalizes the first three parts of Section 5 of Yang and Wu ("Axioms of Continuous
Separation", §5, L856–944); the Stone--Čech and sequence hyperfan counterexamples (L946–997)
are formalized in `Papers.arxiv-2608.13086.StoneCechHyperfan`:

- Equality of topological weight and topological density on every subspace of a $CT_3$-space
  (`topologicalWeight_eq_topologicalDensity_subspace_of_ct3`) and metrizability of separable
  subspaces (`metrizableSpace_subspace_of_ct3_separable`).
- Failure of $CT_3$ for any space containing $2^{\omega_1}$
  (`not_ct3Space_of_isEmbedding_cantorOmega1`) and for $\mathbb{I}^m$ and $2^m$ whenever $m$ is
  uncountable (`not_ct3Space_unitInterval_pow`, `not_ct3Space_bool_pow`).
- An order-theoretic sufficient condition for $CT_2$ on spaces with a discrete complement of a
  point (`ct2Space_of_unique_nonIsolated_order`) and its countable specialization
  (`ct2Space_of_countable_unique_nonIsolated`).

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Theorem `CT3-imp-second` (L860–896): `topologicalWeight_eq_topologicalDensity_subspace_of_ct3`,
    `topologicalWeight_eq_topologicalDensity_of_ct3`, `metrizableSpace_subspace_of_ct3_separable`.
  - Corollary & Example (L902–908): `not_ct3Space_of_isEmbedding_cantorOmega1`,
    `not_ct3Space_unitInterval_pow`, `not_ct3Space_bool_pow`.
  - Theorem `CT_2notCT3` & Remark (L913–944): `ct2Space_of_unique_nonIsolated_order`,
    `ct2Space_of_countable_unique_nonIsolated`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Cardinal Filter Function Set TopologicalSpace Topology

/-! ### Weight Equals Density on Subspaces of $CT_3$-Spaces -/

section WeightEqDensity

universe u

private lemma topologicalWeight_le_density_of_ct3_infinite {X : Type u} [TopologicalSpace X]
    [T1Space X] [CT3Space X] (Y : Set X) (hinf : ℵ₀ ≤ topologicalDensity Y) :
    topologicalWeight Y ≤ topologicalDensity Y := by
  classical
  have : RegularSpace X := ct3Space_to_regularSpace X
  obtain ⟨φ, hφ⟩ := (ct3Space_iff_pointClosed X).mp ‹CT3Space X›
  obtain ⟨hφ_cont, hφ_sep⟩ := isCT3MapPoint_iff.mp hφ
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity Y
  have hD_inf : Infinite D :=
    Cardinal.infinite_iff.mpr (by rw [hD_card]; exact hinf)
  let S : Set (D × Finset D) := {p | p.2.Nonempty ∧ p.1 ∉ p.2}
  let toPointClosed : S → pointClosed X := fun p ↦
    ⟨((p.1.1.1 : X),
      VietorisCloseds.finset (p.1.2.image fun x : D ↦ (x.1 : X)) (p.2.1.image _)), by
      rw [mem_pointClosed_iff, VietorisCloseds.coe_finset, Finset.mem_coe, Finset.mem_image]
      rintro ⟨x, hxF, hxeq⟩
      exact p.2.2 (Subtype.ext (Subtype.ext hxeq) ▸ hxF)⟩
  let basisSet : S → Set Y := fun p ↦
    (Subtype.val : Y → X) ⁻¹' ((φ (toPointClosed p)).1 : Set X)ᶜ
  let ℬ : Set (Set Y) := insert Set.univ (Set.range basisSet)
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U (rfl | ⟨p, rfl⟩)
      · exact isOpen_univ
      · exact (φ (toPointClosed p)).1.isClosed.isOpen_compl.preimage continuous_subtype_val
    · intro y U hyU hU_open
      obtain ⟨U_X, hU_X_open, hU_eq⟩ := isOpen_induced_iff.mp hU_open
      let B₀ : Set X := closure Y ∩ U_Xᶜ
      by_cases hB₀ne : B₀.Nonempty
      · have hB₀_closed : IsClosed B₀ := isClosed_closure.inter hU_X_open.isClosed_compl
        let B : VietorisCloseds X := VietorisCloseds.ofNonemptyCloseds ⟨⟨B₀, hB₀_closed⟩, hB₀ne⟩
        have hy_not_B : (y : X) ∉ (B : Set X) := by
          intro hyB
          rw [← hU_eq] at hyU
          exact hyB.2 hyU
        let q₀ : pointClosed X := ⟨((y : X), B), mem_pointClosed_iff.mpr hy_not_B⟩
        obtain ⟨hq₀_cov, hq₀_y, hq₀_disj⟩ := hφ_sep q₀
        let W₁ : Set (VietorisCloseds X) :=
          NonemptyCloseds.VietorisSubspace.upperOpen ({(y : X)}ᶜ)
        let W₂ : Set (VietorisCloseds X) :=
          NonemptyCloseds.VietorisSubspace.upperOpen (B : Set X)ᶜ
        have hW_open : IsOpen (W₁ ×ˢ W₂) :=
          (NonemptyCloseds.VietorisSubspace.isOpen_upperOpen
            isClosed_singleton.isOpen_compl).prod
            (NonemptyCloseds.VietorisSubspace.isOpen_upperOpen B.isClosed.isOpen_compl)
        have hq₀_mem : φ q₀ ∈ W₁ ×ˢ W₂ := by
          refine ⟨?_, ?_⟩
          · rw [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff, Set.subset_compl_singleton_iff]
            exact hq₀_y
          · rw [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
              Set.subset_compl_iff_disjoint_left]
            exact hq₀_disj
        have hpre_nhds : φ ⁻¹' (W₁ ×ˢ W₂) ∈ 𝓝 q₀ :=
          (hW_open.preimage hφ_cont).mem_nhds hq₀_mem
        rw [nhds_subtype, Filter.mem_comap] at hpre_nhds
        obtain ⟨W_prod, hW_prod_nhds, hW_prod_sub⟩ := hpre_nhds
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_prod_nhds
        obtain ⟨U₁, hU₁_nhds, G₂, hG₂_nhds, hUG_sub⟩ := hW_prod_nhds
        obtain ⟨k, V₀, V, hV₀_open, hV_open, hBV, hVG₂⟩ :=
          NonemptyCloseds.VietorisSubspace.mem_nhds_iff.mp hG₂_nhds
        rw [NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff] at hBV
        obtain ⟨R₁, hR₁_nhds, R₂, hR₂_nhds, hR_disj⟩ :=
          Filter.disjoint_iff.mp (RegularSpace.regular hB₀_closed hy_not_B)
        obtain ⟨R₁', hR₁'_open, hB₀R₁', hR₁'_sub⟩ := mem_nhdsSet_iff_exists.mp hR₁_nhds
        obtain ⟨U₁', hU₁'_sub, hU₁'_open, hyU₁'⟩ :=
          mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hR₂_nhds)
        have h_exists_d : ∃ d : D, (d.1 : X) ∈ U₁' := by
          have hpre_open : IsOpen ((Subtype.val : Y → X) ⁻¹' U₁') :=
            hU₁'_open.preimage continuous_subtype_val
          obtain ⟨d, hdU₁', hdD⟩ := hD_dense.inter_open_nonempty _ hpre_open ⟨y, hyU₁'⟩
          exact ⟨⟨d, hdD⟩, hdU₁'⟩
        obtain ⟨d, hdU₁'⟩ := h_exists_d
        let V' : Fin (k + 1) → Set X := Fin.cons V₀ V
        have hV'_open : ∀ i, IsOpen (V' i) := Fin.forall_fin_succ.mpr ⟨hV₀_open, hV_open⟩
        have h_exists_di : ∀ i : Fin (k + 1),
            ∃ d_i : D, (d_i.1 : X) ∈ V₀ ∩ R₁' ∩ V' i := by
          intro i
          have hBi_ne : (B₀ ∩ (V₀ ∩ R₁' ∩ V' i)).Nonempty := by
            have hmem_i : (B₀ ∩ V' i).Nonempty := by
              refine Fin.cases ?_ (fun j ↦ hBV.2 j) i
              change (B₀ ∩ V₀).Nonempty
              exact hB₀ne.mono (Set.subset_inter Set.Subset.rfl hBV.1)
            obtain ⟨z, hzB₀, hzV'⟩ := hmem_i
            exact ⟨z, hzB₀, ⟨hBV.1 hzB₀, hB₀R₁' hzB₀⟩, hzV'⟩
          obtain ⟨z, hzB₀, hzOpen⟩ := hBi_ne
          have hOpen : IsOpen (V₀ ∩ R₁' ∩ V' i) :=
            (hV₀_open.inter hR₁'_open).inter (hV'_open i)
          obtain ⟨w, hwOpen, hwY⟩ :=
            mem_closure_iff.mp hzB₀.1 (V₀ ∩ R₁' ∩ V' i) hOpen hzOpen
          obtain ⟨d_i, hd_iOpen, hd_iD⟩ :=
            hD_dense.inter_open_nonempty _ (hOpen.preimage continuous_subtype_val)
              ⟨⟨w, hwY⟩, hwOpen⟩
          exact ⟨⟨d_i, hd_iD⟩, hd_iOpen⟩
        choose di hdi using h_exists_di
        let F : Finset D := Finset.univ.image di
        have hF_ne : F.Nonempty := Finset.univ_nonempty.image di
        have hd_not_F : d ∉ F := by
          intro hdF
          rcases Finset.mem_image.mp hdF with ⟨i, -, hdieq⟩
          have hdR₂ : (d.1 : X) ∈ R₂ := (hU₁'_sub hdU₁').2
          have hdR₁ : (d.1 : X) ∈ R₁ := hR₁'_sub (hdieq ▸ (hdi i).1.2)
          exact Set.disjoint_left.mp hR_disj hdR₁ hdR₂
        let p : S := ⟨(d, F), ⟨hF_ne, hd_not_F⟩⟩
        have hq'_prod : ((toPointClosed p).1 : X × VietorisCloseds X) ∈ W_prod := by
          refine hUG_sub (Set.mk_mem_prod (hU₁'_sub hdU₁').1 (hVG₂ ?_))
          rw [NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff]
          refine ⟨?_, fun j ↦ ?_⟩
          · intro x hx
            rw [VietorisCloseds.coe_finset, Finset.mem_coe, Finset.mem_image] at hx
            rcases hx with ⟨e, heF, rfl⟩
            rcases Finset.mem_image.mp heF with ⟨i, -, rfl⟩
            exact (hdi i).1.1
          · refine ⟨(di j.succ).1.1, ?_, (hdi j.succ).2⟩
            rw [VietorisCloseds.coe_finset, Finset.mem_coe, Finset.mem_image]
            exact ⟨di j.succ, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
        have hφp_mem : φ (toPointClosed p) ∈ W₁ ×ˢ W₂ :=
          hW_prod_sub hq'_prod
        have hy_mem : y ∈ basisSet p := by
          have hsub := (NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff).mp hφp_mem.1
          exact Set.subset_compl_singleton_iff.mp hsub
        have hsubU : basisSet p ⊆ U := by
          intro z hz
          have hnot1 : (z : X) ∉ ((φ (toPointClosed p)).1 : Set X) := hz
          have hcov : ((φ (toPointClosed p)).1 : Set X) ∪ (φ (toPointClosed p)).2 = Set.univ :=
            (hφ_sep (toPointClosed p)).1
          have hz2 : (z : X) ∈ ((φ (toPointClosed p)).2 : Set X) :=
            ((Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ _)).resolve_left hnot1
          have hsub2 := (NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff).mp hφp_mem.2
          have hzNotB : (z : X) ∉ B₀ := hsub2 hz2
          have hzU_X : (z : X) ∈ U_X := by
            by_contra hzNotU
            exact hzNotB ⟨subset_closure z.2, hzNotU⟩
          rw [← hU_eq]
          exact hzU_X
        exact ⟨basisSet p, Or.inr ⟨p, rfl⟩, hy_mem, hsubU⟩
      · have hU_univ : U = Set.univ := by
          ext z
          simp only [Set.mem_univ, iff_true]
          rw [← hU_eq]
          by_contra hzU_X
          exact hB₀ne ⟨z.1, subset_closure z.2, hzU_X⟩
        exact ⟨Set.univ, Or.inl rfl, Set.mem_univ y, hU_univ ▸ Set.Subset.rfl⟩
  have hℬ_card : #ℬ ≤ #D := by
    have h1 : #ℬ ≤ #({Set.univ} : Set (Set Y)) + #(Set.range basisSet) := by
      have hℬ_eq : ℬ = ({Set.univ} : Set (Set Y)) ∪ Set.range basisSet := Set.insert_eq _ _
      rw [hℬ_eq]
      exact Cardinal.mk_union_le _ _
    have h2 : #(Set.range basisSet) ≤ #S := Cardinal.mk_range_le
    have h3 : #S ≤ #(D × Finset D) := Cardinal.mk_set_le S
    have h4 : #(D × Finset D) = #D := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_finset_of_infinite D, Cardinal.mul_eq_self (Cardinal.infinite_iff.mp hD_inf)]
    have h5 : #({Set.univ} : Set (Set Y)) + #D = #D := by
      rw [Cardinal.mk_singleton]
      exact Cardinal.add_eq_right (Cardinal.infinite_iff.mp hD_inf)
        (le_trans one_le_aleph0 (Cardinal.infinite_iff.mp hD_inf))
    exact h1.trans ((add_le_add le_rfl (h2.trans (h3.trans_eq h4))).trans_eq h5)
  exact (topologicalWeight_le_card_of_isTopologicalBasis hℬ_basis).trans
    (hℬ_card.trans_eq hD_card)

/-- Theorem `CT3-imp-second` (first part): for every subspace $Y$ of a $CT_3$-space $X$,
$w(Y) = d(Y)$. -/
theorem topologicalWeight_eq_topologicalDensity_subspace_of_ct3
    (X : Type u) [TopologicalSpace X] [T1Space X] [CT3Space X] (Y : Set X) :
    topologicalWeight Y = topologicalDensity Y := by
  refine le_antisymm ?_ ((topologicalDensity_le_piWeight Y).trans (piWeight_le_topologicalWeight Y))
  by_cases hempty : IsEmpty Y
  · rw [topologicalWeight_of_isEmpty, topologicalDensity_of_isEmpty]
  · have : Nonempty Y := not_isEmpty_iff.mp hempty
    by_cases hfin : topologicalDensity Y < ℵ₀
    · obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity Y
      have hD_fin : D.Finite := Cardinal.lt_aleph0_iff_finite.mp (hD_card.symm ▸ hfin)
      have hD_univ : D = Set.univ := by rw [← hD_fin.isClosed.closure_eq, hD_dense.closure_eq]
      have : Finite Y := Set.finite_univ_iff.mp (hD_univ ▸ hD_fin)
      have : DiscreteTopology Y := Finite.instDiscreteTopology
      rw [topologicalWeight_eq_card_of_discreteTopology Y, ← hD_card, hD_univ, Cardinal.mk_univ]
    · exact topologicalWeight_le_density_of_ct3_infinite Y (not_lt.mp hfin)

/-- Every $CT_3$-space has equal topological weight and topological density: $w(X) = d(X)$. -/
theorem topologicalWeight_eq_topologicalDensity_of_ct3
    (X : Type u) [TopologicalSpace X] [T1Space X] [CT3Space X] :
    topologicalWeight X = topologicalDensity X := by
  have he := Homeomorph.Set.univ X
  rw [← he.topologicalWeight_eq, ← he.topologicalDensity_eq]
  exact topologicalWeight_eq_topologicalDensity_subspace_of_ct3 X Set.univ

/-- Theorem `CT3-imp-second` (second part): every separable subspace of a $CT_3$-space is
metrizable. -/
theorem metrizableSpace_subspace_of_ct3_separable
    (X : Type*) [TopologicalSpace X] [T1Space X] [CT3Space X]
    {Y : Set X} [SeparableSpace Y] : MetrizableSpace Y := by
  have : RegularSpace X := ct3Space_to_regularSpace X
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense Y
  have hd_le : topologicalDensity Y ≤ ℵ₀ :=
    (topologicalDensity_le_card_of_dense hD_dense).trans (Cardinal.mk_le_aleph0_iff.mpr hD_cnt)
  have hw_le : topologicalWeight Y ≤ ℵ₀ :=
    (topologicalWeight_eq_topologicalDensity_subspace_of_ct3 X Y).trans_le hd_le
  obtain ⟨ℬ, hℬ, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Y
  have : SecondCountableTopology Y :=
    ⟨⟨ℬ, Cardinal.le_aleph0_iff_set_countable.mp (hℬ_card.trans_le hw_le), hℬ.eq_generateFrom⟩⟩
  exact metrizableSpace_of_t3_secondCountable Y

end WeightEqDensity

/-! ### Non-$CT_3$ Product Spaces Containing $2^{\omega_1}$ -/

section ProductCounterexamples

private lemma not_firstCountableTopology_pi_of_uncountable {ι : Type*} (hι : ¬ Countable ι)
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, Nontrivial (Y i)]
    [∀ i, T1Space (Y i)] : ¬ FirstCountableTopology (∀ i, Y i) := by
  classical
  intro hfc
  let y₀ : ∀ i, Y i := fun i ↦ Classical.arbitrary (Y i)
  obtain ⟨b, hb⟩ := Classical.axiom_of_choice (fun i ↦ exists_ne (y₀ i))
  have := hfc.nhds_generated_countable y₀
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 y₀)
  have hF : ∀ n : ℕ, ∃ (F : Finset ι) (V : ∀ i, Set (Y i)),
      (∀ i ∈ F, V i ∈ 𝓝 (y₀ i)) ∧ {x : ∀ i, Y i | ∀ i ∈ F, x i ∈ V i} ⊆ U n := by
    intro n
    have hmem : U n ∈ 𝓝 y₀ := hU.mem n
    rw [nhds_pi, Filter.mem_pi'] at hmem
    obtain ⟨F, V, hV, hsub⟩ := hmem
    exact ⟨F, V, fun i hi ↦ hV i, hsub⟩
  choose F V hV hFV using hF
  have hcov : (⋃ n : ℕ, (F n : Set ι)) ≠ Set.univ := by
    intro heq
    have hcnt : Countable (Set.univ : Set ι) := by
      rw [← heq]
      exact (Set.countable_iUnion fun n ↦ (F n).countable_toSet).to_subtype
    exact hι ((Equiv.Set.univ ι).countable_iff.mp hcnt)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ∀ n : ℕ, i₀ ∉ F n := by
    by_contra! hmem
    apply hcov
    ext i
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact hmem i
  let O : Set (∀ i, Y i) := (fun x ↦ x i₀) ⁻¹' {b i₀}ᶜ
  have hO_nhds : O ∈ 𝓝 y₀ :=
    (isClosed_singleton.isOpen_compl.preimage (continuous_apply i₀)).mem_nhds
      (by simp [(hb i₀).symm])
  obtain ⟨n, hn_sub⟩ := hU.mem_iff.mp hO_nhds
  let x : ∀ i, Y i := Function.update y₀ i₀ (b i₀)
  have hx_mem : x ∈ U n := by
    apply hFV n
    intro i hi
    have hne : i ≠ i₀ := fun heq ↦ hi₀ n (heq ▸ hi)
    simpa [x, Function.update_of_ne hne] using mem_of_mem_nhds (hV n i hi)
  have hxO : x ∈ O := hn_sub hx_mem
  simp [O, x] at hxO

private lemma isEmbedding_of_leftInverse {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {e : A → B} {ψ : B → A} (he : Continuous e) (hψ : Continuous ψ)
    (hl : Function.LeftInverse ψ e) : Topology.IsEmbedding e := by
  refine ⟨Topology.isInducing_iff_nhds.mpr fun a ↦ le_antisymm he.continuousAt.le_comap ?_,
    hl.injective⟩
  calc
    Filter.comap e (𝓝 (e a))
      ≤ Filter.comap e (Filter.comap ψ (𝓝 (ψ (e a)))) :=
        Filter.comap_mono hψ.continuousAt.le_comap
    _ = Filter.comap (ψ ∘ e) (𝓝 a) := by rw [Filter.comap_comap, hl a]
    _ = 𝓝 a := by rw [hl.comp_eq_id, Filter.comap_id]

/-- Any $T_1$-space containing an embedded copy of $2^{\omega_1}$ is not $CT_3$. -/
theorem not_ct3Space_of_isEmbedding_cantorOmega1 {X : Type*} [TopologicalSpace X] [T1Space X]
    (e : ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType → Bool) → X)
    (he : Topology.IsEmbedding e) : ¬ CT3Space X := by
  intro hct3
  let κ : Type := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType
  have hκ_card : #κ = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  have : SeparableSpace (κ → Bool) :=
    separableSpace_fun_of_card_le_continuum (hκ_card.le.trans Cardinal.aleph_one_le_continuum)
  let e_range : (κ → Bool) → Set.range e := Set.rangeFactorization e
  have he_surj : Function.Surjective e_range := Set.rangeFactorization_surjective
  have he_cont : Continuous e_range := he.continuous.subtype_mk _
  have : SeparableSpace (Set.range e) := he_surj.denseRange.separableSpace he_cont
  have : MetrizableSpace (Set.range e) := metrizableSpace_subspace_of_ct3_separable _
  have he_range_emb : Topology.IsEmbedding e_range :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp he
  have : MetrizableSpace (κ → Bool) := he_range_emb.metrizableSpace
  have hκ_unc : ¬ Countable κ := by
    rw [not_countable_iff, ← Cardinal.aleph0_lt_mk_iff, hκ_card, ← Cardinal.aleph_zero,
      Cardinal.aleph_lt_aleph]
    exact zero_lt_one
  exact not_firstCountableTopology_pi_of_uncountable hκ_unc (Y := fun _ ↦ Bool) inferInstance

private lemma exists_embedding_aleph1_of_not_countable {ι : Type*} (hι : ¬ Countable ι) :
    Nonempty ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType ↪ ι) := by
  have hunc : Uncountable ι := not_countable_iff.mp hι
  have hlt : (Cardinal.aleph0 : Cardinal) < #ι := Cardinal.aleph0_lt_mk_iff.mpr hunc
  have hle : Cardinal.aleph 1 ≤ #ι := Cardinal.succ_aleph0 ▸ Order.succ_le_of_lt hlt
  refine Cardinal.lift_mk_le'.mp ?_
  rw [Cardinal.mk_ord_toType, Cardinal.lift_aleph, Ordinal.lift_one]
  have hle' : Cardinal.lift.{0} (Cardinal.aleph 1) ≤ Cardinal.lift.{0} #ι :=
    Cardinal.lift_le.mpr hle
  rwa [Cardinal.lift_aleph, Ordinal.lift_one] at hle'

/-- Example: for every uncountable index type $m$, the Cantor cube $2^m$ is not $CT_3$. -/
theorem not_ct3Space_bool_pow {ι : Type*} (hι : ¬ Countable ι) : ¬ CT3Space (ι → Bool) := by
  classical
  obtain ⟨f⟩ := exists_embedding_aleph1_of_not_countable hι
  let e : ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType → Bool) → (ι → Bool) :=
    fun x i ↦ if h : ∃ k, f k = i then x (Classical.choose h) else false
  let ψ : (ι → Bool) → ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType → Bool) :=
    fun z k ↦ z (f k)
  have he_cont : Continuous e := continuous_pi fun i ↦ by
    by_cases h : ∃ k, f k = i
    · simp only [e, h, ↓reduceDIte]
      exact continuous_apply _
    · simp only [e, h, ↓reduceDIte]
      exact continuous_const
  have hψ_cont : Continuous ψ := continuous_pi fun k ↦ continuous_apply (f k)
  have hl : Function.LeftInverse ψ e := fun x ↦ by
    ext k
    have h : ∃ k', f k' = f k := ⟨k, rfl⟩
    simp only [ψ, e, h, ↓reduceDIte]
    rw [f.injective (Classical.choose_spec h)]
  exact not_ct3Space_of_isEmbedding_cantorOmega1 e (isEmbedding_of_leftInverse he_cont hψ_cont hl)

/-- Example: for every uncountable index type $m$, the Tychonoff cube $\mathbb{I}^m$ is not
$CT_3$. -/
theorem not_ct3Space_unitInterval_pow {ι : Type*} (hι : ¬ Countable ι) :
    ¬ CT3Space (ι → Set.Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨f⟩ := exists_embedding_aleph1_of_not_countable hι
  let g : Bool → Set.Icc (0 : ℝ) 1 := fun b ↦
    if b then ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ else ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨⟩ ⟨⟩ h
    · rfl
    · have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h
      exact absurd h01 zero_ne_one
    · have h10 : (1 : ℝ) = 0 := congrArg Subtype.val h
      exact absurd h10 one_ne_zero
    · rfl
  have hg_emb : Topology.IsEmbedding g :=
    (continuous_of_discreteTopology.isClosedEmbedding hg_inj).isEmbedding
  let e₁ : ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType → Bool) → (ι → Bool) :=
    fun x i ↦ if h : ∃ k, f k = i then x (Classical.choose h) else false
  let ψ : (ι → Bool) → ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType → Bool) :=
    fun z k ↦ z (f k)
  have he₁_cont : Continuous e₁ := continuous_pi fun i ↦ by
    by_cases h : ∃ k, f k = i
    · simp only [e₁, h, ↓reduceDIte]
      exact continuous_apply _
    · simp only [e₁, h, ↓reduceDIte]
      exact continuous_const
  have hl : Function.LeftInverse ψ e₁ := fun x ↦ by
    ext k
    have h : ∃ k', f k' = f k := ⟨k, rfl⟩
    simp only [ψ, e₁, h, ↓reduceDIte]
    rw [f.injective (Classical.choose_spec h)]
  have he₁_emb : Topology.IsEmbedding e₁ :=
    isEmbedding_of_leftInverse he₁_cont (continuous_pi fun k ↦ continuous_apply (f k)) hl
  have hpi_emb : Topology.IsEmbedding (Pi.map fun _ : ι ↦ g) :=
    Topology.IsEmbedding.piMap fun _ ↦ hg_emb
  exact not_ct3Space_of_isEmbedding_cantorOmega1 _ (hpi_emb.comp he₁_emb)

end ProductCounterexamples

/-! ### Order-Theoretic Sufficient Condition for $CT_2$ (`CT_2notCT3`) -/

section OrderCriteria

private lemma ct2Space_of_discrete {X : Type*} [TopologicalSpace X] [T1Space X]
    [DiscreteTopology X] : CT2Space X := by
  refine (ct2Space_iff_offDiag X).mpr ⟨fun p ↦
    (VietorisCloseds.ofNonemptyCloseds
      ⟨⟨{p.1.1}ᶜ, isClosed_discrete _⟩, ⟨p.1.2, (mem_offDiag_iff.mp p.2).symm⟩⟩,
     VietorisCloseds.singleton p.1.1),
    isCT2MapOffDiag_iff.mpr ⟨continuous_of_discreteTopology, fun p ↦ ?_⟩⟩
  have hne : p.1.1 ≠ p.1.2 := mem_offDiag_iff.mp p.2
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    by_cases hx : x = p.1.1
    · exact Or.inr (by simp [VietorisCloseds.coe_singleton, hx])
    · exact Or.inl hx
  · intro h
    exact h rfl
  · dsimp only
    rw [← SetLike.mem_coe, VietorisCloseds.coe_singleton, Set.mem_singleton_iff]
    exact hne.symm

private lemma ct2Space_of_unique_nonIsolated_order_aux {X : Type*} [TopologicalSpace X] [T1Space X]
    (x₀ : X) (D : Set X) (hXD : D ∪ {x₀} = Set.univ) [DiscreteTopology D] [LinearOrder D]
    (hclosed : ∀ S : Set D, BddAbove S → IsClosed ((Subtype.val : D → X) '' S)) :
    CT2Space X := by
  classical
  by_cases hx₀D : x₀ ∈ D
  · have hDuniv : D = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      have hy : y ∈ D ∪ {x₀} := hXD.symm ▸ Set.mem_univ y
      rcases hy with hyD | rfl
      · exact hyD
      · exact hx₀D
    have : DiscreteTopology X := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro y
      have hopenD : IsOpen (Set.univ : Set X) := isOpen_univ
      rw [← hDuniv] at hopenD
      have himg : (Subtype.val : D → X) '' ({⟨y, hDuniv ▸ Set.mem_univ y⟩} : Set D) = {y} := by
        ext z
        simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
        exact eq_comm
      rw [← himg]
      exact hopenD.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_discrete _)
    exact ct2Space_of_discrete
  · have hD_eq : D = {x₀}ᶜ := by
      ext y
      constructor
      · intro hyD hyx
        exact hx₀D (hyx ▸ hyD)
      · intro hyne
        have hy : y ∈ D ∪ {x₀} := hXD.symm ▸ Set.mem_univ y
        exact hy.resolve_right hyne
    have hD_open : IsOpen D := hD_eq ▸ isClosed_singleton.isOpen_compl
    have hopen_sing : ∀ d : D, IsOpen ({d.1} : Set X) := fun d ↦ by
      have himg : (Subtype.val : D → X) '' ({d} : Set D) = {d.1} := by
        ext z
        simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
        exact eq_comm
      rw [← himg]
      exact hD_open.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_discrete _)
    let upSet : D → Set X := fun d ↦ {y : X | y = x₀ ∨ ∃ hy : y ∈ D, d < ⟨y, hy⟩}
    have hupSet_compl : ∀ d : D, (upSet d)ᶜ = (Subtype.val : D → X) '' {e : D | e ≤ d} := by
      intro d
      ext y
      constructor
      · intro hy
        simp only [upSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_exists] at hy
        have hyD : y ∈ D := hD_eq ▸ hy.1
        have hle : ⟨y, hyD⟩ ≤ d := not_lt.mp (hy.2 hyD)
        exact ⟨⟨y, hyD⟩, hle, rfl⟩
      · rintro ⟨e, he, rfl⟩ (hx | ⟨hyD, hlt⟩)
        · exact hx₀D (hx ▸ e.2)
        · exact not_lt_of_ge he (by simpa using hlt)
    have hupSet_open : ∀ d : D, IsOpen (upSet d) := fun d ↦ by
      rw [← isClosed_compl_iff, hupSet_compl d]
      exact hclosed {e : D | e ≤ d} ⟨d, fun _ he ↦ he⟩
    let cCompl : D → VietorisCloseds X := fun d ↦
      VietorisCloseds.ofNonemptyCloseds
        ⟨⟨{d.1}ᶜ, (hopen_sing d).isClosed_compl⟩, ⟨x₀, fun h ↦ hx₀D (h ▸ d.2)⟩⟩
    have mem_D_of_ne : ∀ {y : X}, y ≠ x₀ → y ∈ D := fun hy ↦ hD_eq ▸ hy
    let φ : offDiag X → VietorisCloseds X × VietorisCloseds X := fun p ↦
      if h₁ : p.1.1 = x₀ then
        let d₂ : D := ⟨p.1.2, mem_D_of_ne (fun h ↦ mem_offDiag_iff.mp p.2 (h₁.trans h.symm))⟩
        (VietorisCloseds.singleton d₂.1, cCompl d₂)
      else if h₂ : p.1.2 = x₀ then
        let d₁ : D := ⟨p.1.1, mem_D_of_ne h₁⟩
        (cCompl d₁, VietorisCloseds.singleton d₁.1)
      else
        let d₁ : D := ⟨p.1.1, mem_D_of_ne h₁⟩
        let d₂ : D := ⟨p.1.2, mem_D_of_ne h₂⟩
        if d₁ < d₂ then (cCompl d₁, VietorisCloseds.singleton d₁.1)
        else (VietorisCloseds.singleton d₂.1, cCompl d₂)
    have hconst_u : ∀ (d₂ : D) (p : offDiag X), p.1.2 = d₂.1 →
        (p.1.1 = x₀ ∨ ∃ hy : p.1.1 ∈ D, d₂ < ⟨p.1.1, hy⟩) →
        φ p = (VietorisCloseds.singleton d₂.1, cCompl d₂) := by
      intro d₂ p hp₂ hp₁
      have hp₂ne : p.1.2 ≠ x₀ := fun h ↦ hx₀D (h ▸ hp₂ ▸ d₂.2)
      by_cases hp₁eq : p.1.1 = x₀
      · simp only [φ, hp₁eq, ↓reduceDIte]
        apply Prod.ext <;> apply SetLike.coe_injective
        · simp [VietorisCloseds.coe_singleton, hp₂]
        · simp [cCompl, VietorisCloseds.coe_ofNonemptyCloseds, hp₂]
      · have hp₁D : p.1.1 ∈ D := mem_D_of_ne hp₁eq
        have hlt : d₂ < ⟨p.1.1, hp₁D⟩ := by
          rcases hp₁ with h | ⟨hy, hlt⟩
          · exact absurd h hp₁eq
          · simpa using hlt
        have hnotlt : ¬ (⟨p.1.1, hp₁D⟩ : D) < ⟨p.1.2, mem_D_of_ne hp₂ne⟩ := by
          have hp₂d : (⟨p.1.2, mem_D_of_ne hp₂ne⟩ : D) = d₂ := Subtype.ext hp₂
          rw [hp₂d]
          exact not_lt_of_gt hlt
        simp only [φ, hp₁eq, ↓reduceDIte, hp₂ne, hnotlt, ↓reduceIte]
        apply Prod.ext <;> apply SetLike.coe_injective
        · simp [VietorisCloseds.coe_singleton, hp₂]
        · simp [cCompl, VietorisCloseds.coe_ofNonemptyCloseds, hp₂]
    have hconst_b : ∀ (d₁ : D) (p : offDiag X), p.1.1 = d₁.1 →
        (p.1.2 = x₀ ∨ ∃ hy : p.1.2 ∈ D, d₁ < ⟨p.1.2, hy⟩) →
        φ p = (cCompl d₁, VietorisCloseds.singleton d₁.1) := by
      intro d₁ p hp₁ hp₂
      have hp₁ne : p.1.1 ≠ x₀ := fun h ↦ hx₀D (h ▸ hp₁ ▸ d₁.2)
      by_cases hp₂eq : p.1.2 = x₀
      · simp only [φ, hp₁ne, ↓reduceDIte, hp₂eq]
        apply Prod.ext <;> apply SetLike.coe_injective
        · simp [cCompl, VietorisCloseds.coe_ofNonemptyCloseds, hp₁]
        · simp [VietorisCloseds.coe_singleton, hp₁]
      · have hp₂D : p.1.2 ∈ D := mem_D_of_ne hp₂eq
        have hlt : d₁ < ⟨p.1.2, hp₂D⟩ := by
          rcases hp₂ with h | ⟨hy, hlt⟩
          · exact absurd h hp₂eq
          · simpa using hlt
        have hlt' : (⟨p.1.1, mem_D_of_ne hp₁ne⟩ : D) < ⟨p.1.2, hp₂D⟩ := by
          have hp₁d : (⟨p.1.1, mem_D_of_ne hp₁ne⟩ : D) = d₁ := Subtype.ext hp₁
          rwa [hp₁d]
        simp only [φ, hp₁ne, ↓reduceDIte, hp₂eq, hlt', ↓reduceIte]
        apply Prod.ext <;> apply SetLike.coe_injective
        · simp [cCompl, VietorisCloseds.coe_ofNonemptyCloseds, hp₁]
        · simp [VietorisCloseds.coe_singleton, hp₁]
    refine (ct2Space_iff_offDiag X).mpr ⟨φ, isCT2MapOffDiag_iff.mpr ⟨?_, fun p ↦ ?_⟩⟩
    · rw [continuous_iff_continuousAt]
      intro p
      by_cases h₁ : p.1.1 = x₀
      · have h₂ : p.1.2 ≠ x₀ := fun h ↦ mem_offDiag_iff.mp p.2 (h₁.trans h.symm)
        let d₂ : D := ⟨p.1.2, mem_D_of_ne h₂⟩
        let U : Set (offDiag X) := Subtype.val ⁻¹' (upSet d₂ ×ˢ {d₂.1})
        have hU_open : IsOpen U :=
          ((hupSet_open d₂).prod (hopen_sing d₂)).preimage continuous_subtype_val
        have hpU : p ∈ U := ⟨Or.inl h₁, rfl⟩
        have hconst : ∀ q ∈ U, φ q = φ p := fun q ⟨hq₁, hq₂⟩ ↦
          (hconst_u d₂ q hq₂ hq₁).trans (hconst_u d₂ p rfl (Or.inl h₁)).symm
        exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU_open.mem_nhds hpU, fun q hq ↦ (hconst q hq).symm⟩)
      · let d₁ : D := ⟨p.1.1, mem_D_of_ne h₁⟩
        by_cases h₂ : p.1.2 = x₀
        · let U : Set (offDiag X) := Subtype.val ⁻¹' ({d₁.1} ×ˢ upSet d₁)
          have hU_open : IsOpen U :=
            ((hopen_sing d₁).prod (hupSet_open d₁)).preimage continuous_subtype_val
          have hpU : p ∈ U := ⟨rfl, Or.inl h₂⟩
          have hconst : ∀ q ∈ U, φ q = φ p := fun q ⟨hq₁, hq₂⟩ ↦
            (hconst_b d₁ q hq₁ hq₂).trans (hconst_b d₁ p rfl (Or.inl h₂)).symm
          exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨U, hU_open.mem_nhds hpU, fun q hq ↦ (hconst q hq).symm⟩)
        · let d₂ : D := ⟨p.1.2, mem_D_of_ne h₂⟩
          by_cases hlt12 : d₁ < d₂
          · let U : Set (offDiag X) := Subtype.val ⁻¹' ({d₁.1} ×ˢ upSet d₁)
            have hU_open : IsOpen U :=
              ((hopen_sing d₁).prod (hupSet_open d₁)).preimage continuous_subtype_val
            have hpU : p ∈ U := ⟨rfl, Or.inr ⟨mem_D_of_ne h₂, hlt12⟩⟩
            have hconst : ∀ q ∈ U, φ q = φ p := fun q ⟨hq₁, hq₂⟩ ↦
              (hconst_b d₁ q hq₁ hq₂).trans
                (hconst_b d₁ p rfl (Or.inr ⟨mem_D_of_ne h₂, hlt12⟩)).symm
            exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨U, hU_open.mem_nhds hpU, fun q hq ↦ (hconst q hq).symm⟩)
          · have hlt21 : d₂ < d₁ :=
              lt_of_le_of_ne (not_lt.mp hlt12)
                (fun h ↦ mem_offDiag_iff.mp p.2 (congrArg Subtype.val h).symm)
            let U : Set (offDiag X) := Subtype.val ⁻¹' (upSet d₂ ×ˢ {d₂.1})
            have hU_open : IsOpen U :=
              ((hupSet_open d₂).prod (hopen_sing d₂)).preimage continuous_subtype_val
            have hpU : p ∈ U := ⟨Or.inr ⟨mem_D_of_ne h₁, hlt21⟩, rfl⟩
            have hconst : ∀ q ∈ U, φ q = φ p := fun q ⟨hq₁, hq₂⟩ ↦
              (hconst_u d₂ q hq₂ hq₁).trans
                (hconst_u d₂ p rfl (Or.inr ⟨mem_D_of_ne h₁, hlt21⟩)).symm
            exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨U, hU_open.mem_nhds hpU, fun q hq ↦ (hconst q hq).symm⟩)
    · have hpne : p.1.1 ≠ p.1.2 := mem_offDiag_iff.mp p.2
      have hsep_b : ∀ d : D, p.1.1 = d.1 →
          ((cCompl d : Set X) ∪ (VietorisCloseds.singleton d.1 : Set X) = Set.univ ∧
            p.1.1 ∉ (cCompl d : Set X) ∧ p.1.2 ∉ (VietorisCloseds.singleton d.1 : Set X)) := by
        intro d hd
        refine ⟨?_, ?_, ?_⟩
        · ext z
          simp only [Set.mem_univ, iff_true]
          by_cases hz : z = d.1
          · exact Or.inr (by simp [VietorisCloseds.coe_singleton, hz])
          · exact Or.inl hz
        · intro h
          exact h hd
        · rw [VietorisCloseds.coe_singleton, Set.mem_singleton_iff]
          exact hd ▸ hpne.symm
      have hsep_u : ∀ d : D, p.1.2 = d.1 →
          ((VietorisCloseds.singleton d.1 : Set X) ∪ (cCompl d : Set X) = Set.univ ∧
            p.1.1 ∉ (VietorisCloseds.singleton d.1 : Set X) ∧ p.1.2 ∉ (cCompl d : Set X)) := by
        intro d hd
        refine ⟨?_, ?_, ?_⟩
        · ext z
          simp only [Set.mem_univ, iff_true]
          by_cases hz : z = d.1
          · exact Or.inl (by simp [VietorisCloseds.coe_singleton, hz])
          · exact Or.inr hz
        · rw [VietorisCloseds.coe_singleton, Set.mem_singleton_iff]
          exact hd ▸ hpne
        · intro h
          exact h hd
      dsimp only [φ]
      split_ifs with h₁ h₂
      · exact hsep_u ⟨p.1.2, mem_D_of_ne (fun h ↦ hpne (h₁.trans h.symm))⟩ rfl
      · exact hsep_b ⟨p.1.1, mem_D_of_ne h₁⟩ rfl
      · exact hsep_b ⟨p.1.1, mem_D_of_ne h₁⟩ rfl
      · exact hsep_u ⟨p.1.2, mem_D_of_ne h₂⟩ rfl

/-- Theorem `CT_2notCT3`: if $X = D \cup \{x_0\}$ is a $T_1$-space where $D$ is a discrete
subspace and there exists a linear order on $D$ such that every upper-bounded subset of $D$ is
closed in $X$, then $X$ is $CT_2$. -/
theorem ct2Space_of_unique_nonIsolated_order {X : Type*} [TopologicalSpace X] [T1Space X]
    (x₀ : X) (D : Set X) (hXD : D ∪ {x₀} = Set.univ) [DiscreteTopology D]
    (hord : ∃ (_ : LinearOrder D),
      ∀ S : Set D, BddAbove S → IsClosed ((Subtype.val : D → X) '' S)) :
    CT2Space X := by
  obtain ⟨r, hclosed⟩ := hord
  exact @ct2Space_of_unique_nonIsolated_order_aux X _ _ x₀ D hXD _ r hclosed

/-- Remark following Theorem `CT_2notCT3`: if $X = D \cup \{x_0\}$ is a $T_1$-space where $D$ is
countable and discrete, then the order condition holds and hence $X$ is $CT_2$. -/
theorem ct2Space_of_countable_unique_nonIsolated {X : Type*} [TopologicalSpace X] [T1Space X]
    (x₀ : X) (D : Set X) (hXD : D ∪ {x₀} = Set.univ) [DiscreteTopology D] [Countable D] :
    CT2Space X := by
  obtain ⟨e, he⟩ := exists_injective_nat D
  refine ct2Space_of_unique_nonIsolated_order x₀ D hXD ⟨LinearOrder.lift' e he, fun S ⟨b, hb⟩ ↦ ?_⟩
  have hS_sub : S ⊆ e ⁻¹' Set.Iic (e b) := fun d hd ↦ hb hd
  have hS_fin : S.Finite := ((Set.finite_Iic (e b)).preimage he.injOn).subset hS_sub
  exact (hS_fin.image Subtype.val).isClosed

end OrderCriteria

end Papers.arxiv_2608_13086
