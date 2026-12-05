module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Scott topologies on
   meet-continuous domains", arXiv:2609.21274v1, https://arxiv.org/abs/2609.21274v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21274.CompleteLatticeInput
public import Mathlib.Order.WithBot

/-!
# L-DCPOs, Local Test Families, Least Elements, and Bounded Completeness

This module formalizes Sections 3 and 4 (`\label{sec:local-tests}` and `\label{sec:bottom}`) of
`arXiv:2609.21274`:

- Principal-ideal localization: each `Set.Iic r` is a
  sub-dcpo whose Scott topology equals the subspace topology, and `P` is meet-continuous iff every
  `Set.Iic r` is meet-continuous.
- Local test unions and finite Scott-product equality for countable
  meet-continuous L-dcpos.
- Adjoining a new least element `WithBot P`, bottom-free finite
  Scott-product equality when nonempty subsets of principal ideals have suprema, and sobriety +
  finite-product equality for countable
  meet-continuous bounded-complete dcpos.

## Main declarations

- `Papers.arxiv_2609_21274.isDirectedComplete_Iic`,
  `Papers.arxiv_2609_21274.scott_Iic_eq_induced`,
  `Papers.arxiv_2609_21274.isMeetContinuous_iff_forall_Iic`
- `Papers.arxiv_2609_21274.countable_local_test_union`
- `Papers.arxiv_2609_21274.ldcpo_exists_countable_completeScottTestFamily`,
  `Papers.arxiv_2609_21274.ldcpo_prod_scott`,
  `Papers.arxiv_2609_21274.ldcpo_finite_product_scott`
- `Papers.arxiv_2609_21274.isDirectedComplete_withBot`,
  `Papers.arxiv_2609_21274.isOpen_scott_withBot_iff`,
  `Papers.arxiv_2609_21274.isMeetContinuous_withBot_iff`,
  `Papers.arxiv_2609_21274.quasiSober_withBot_iff`
- `Papers.arxiv_2609_21274.isLDcpo_withBot_of_nonempty_Iic`,
  `Papers.arxiv_2609_21274.bottom_free_local_product_scott`
- `Papers.arxiv_2609_21274.bounded_complete_finite_product_scott`,
  `Papers.arxiv_2609_21274.bounded_complete_quasiSober`

## Source correspondence

- `Scott_topologies_on_meet_continuous_domains.tex`
  (`arXiv:2609.21274`):
  - `\label{lem:principal-localization}`: `Papers.arxiv_2609_21274.isDirectedComplete_Iic`,
    `Papers.arxiv_2609_21274.scott_Iic_eq_induced`,
    `Papers.arxiv_2609_21274.isMeetContinuous_iff_forall_Iic`
  - `\label{prop:local-tests}`, `\label{eq:local-test-union}`:
    `Papers.arxiv_2609_21274.countable_local_test_union`
  - `\label{thm:L-dcpo-products}`, `\label{eq:L-dcpo-products}`:
    `Papers.arxiv_2609_21274.ldcpo_exists_countable_completeScottTestFamily`,
    `Papers.arxiv_2609_21274.ldcpo_prod_scott`,
    `Papers.arxiv_2609_21274.ldcpo_finite_product_scott`
  - `\label{lem:adjoin-bottom}`, `\label{eq:bottom-scott}`:
    `Papers.arxiv_2609_21274.isDirectedComplete_withBot`,
    `Papers.arxiv_2609_21274.isOpen_scott_withBot_iff`,
    `Papers.arxiv_2609_21274.isMeetContinuous_withBot_iff`,
    `Papers.arxiv_2609_21274.quasiSober_withBot_iff`
  - `\label{cor:bottom-free-local-products}`:
    `Papers.arxiv_2609_21274.isLDcpo_withBot_of_nonempty_Iic`,
    `Papers.arxiv_2609_21274.bottom_free_local_product_scott`
  - `\label{prop:bounded-complete-sober}`:
    `Papers.arxiv_2609_21274.bounded_complete_finite_product_scott`,
    `Papers.arxiv_2609_21274.bounded_complete_quasiSober`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21274

open Set Topology

/-! ### Helper Transport Lemmas -/

private lemma continuous_scott_of_scottContinuous' {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : ScottContinuous f) :
    @Continuous α β (scott α univ) (scott β univ) f := by
  let _ : TopologicalSpace α := scott α univ
  let _ : TopologicalSpace β := scott β univ
  have _ : IsScott α univ := ⟨rfl⟩
  have _ : IsScott β univ := ⟨rfl⟩
  exact (IsScott.scottContinuousOn_iff_continuous (D := univ)
    (fun _ _ _ ↦ trivial)).mp (scottContinuousOn_univ.mpr hf)

private lemma scott_eq_induced_of_orderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    scott α univ = TopologicalSpace.induced e (scott β univ) := by
  have h1 : @Continuous α β (scott α univ) (scott β univ) e :=
    continuous_scott_of_scottContinuous' fun _ _ _ u hu ↦ by
      simpa [e.isLUB_image] using hu
  have h2 : @Continuous β α (scott β univ) (scott α univ) e.symm :=
    continuous_scott_of_scottContinuous' fun _ _ _ u hu ↦ by
      simpa [e.symm.isLUB_image] using hu
  let _ : TopologicalSpace α := scott α univ
  let _ : TopologicalSpace β := scott β univ
  exact le_antisymm (continuous_iff_le_induced.mp h1) <| by
    intro U hU
    rw [isOpen_induced_iff]
    refine ⟨e.symm ⁻¹' U, hU.preimage h2, ?_⟩
    ext x
    simp

/-! ### Section 3: L-DCPOs and Local Test Families -/

/-- Every principal ideal `Set.Iic r` in a directed-complete preorder is directed-complete. -/
theorem isDirectedComplete_Iic {P : Type*} [Preorder P] [Order.IsDirectedComplete P] (r : P) :
    Order.IsDirectedComplete (Iic r) :=
  isDirectedComplete_of_isClosed_scott (@isClosed_Iic (WithScott P) _ _ _ _)

/-- On every principal ideal `Set.Iic r` of a directed-complete preorder, the intrinsic Scott
topology coincides with the subspace topology induced by `scott P univ`. -/
theorem scott_Iic_eq_induced {P : Type*} [Preorder P] [Order.IsDirectedComplete P] (r : P) :
    scott (Iic r) univ = TopologicalSpace.induced (Subtype.val : Iic r → P) (scott P univ) :=
  scott_eq_induced_of_isClosed (@isClosed_Iic (WithScott P) _ _ _ _)

/-- A directed-complete partial order `P` is meet-continuous if and only if every principal ideal
`Set.Iic r` is meet-continuous. -/
theorem isMeetContinuous_iff_forall_Iic {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P] :
    Order.IsMeetContinuousDcpo P ↔
      ∀ r : P, @Order.IsMeetContinuousDcpo (Iic r) _ (isDirectedComplete_Iic r) := by
  constructor
  · intro hMC r
    refine @Order.IsMeetContinuousDcpo.mk (Iic r) _ (isDirectedComplete_Iic r)
      fun x D u hDne hDdir hDlub hxu ↦ ?_
    refine Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun U hU hxU ↦ ?_
    have hUind : IsOpen[TopologicalSpace.induced (Subtype.val : Iic r → P) (scott P univ)] U := by
      rwa [← scott_Iic_eq_induced r]
    let _ : TopologicalSpace P := scott P univ
    rw [isOpen_induced_iff] at hUind
    obtain ⟨W, hWopen, rfl⟩ := hUind
    have hDlub' : IsLUB (Subtype.val '' D) u.1 :=
      (isLUB_subtype_iff_of_isClosed_scott (@isClosed_Iic (WithScott P) _ _ _ _)
        hDne hDdir u).mp hDlub
    have hmem := hMC.mem_closure_scott (hDne.image Subtype.val)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)) hDlub' hxu
    obtain ⟨w, hwW, hwx, _, ⟨d, hdD, rfl⟩, hwd⟩ :=
      (Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mp hmem) W hWopen hxU
    have hwr : w ≤ r := hwx.trans x.2
    exact ⟨⟨w, hwr⟩, hwW, hwx, d, hdD, hwd⟩
  · intro hloc
    refine ⟨fun x D u hDne hDdir hDlub hxu ↦ ?_⟩
    refine Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun U hU hxU ↦ ?_
    let r : P := u
    have hDr : D ⊆ Iic r := fun d hdD ↦ hDlub.1 hdD
    let D' : Set (Iic r) := Subtype.val ⁻¹' D
    have hD'ne : D'.Nonempty := by
      obtain ⟨d, hdD⟩ := hDne
      exact ⟨⟨d, hDr hdD⟩, hdD⟩
    have hD'dir : DirectedOn (· ≤ ·) D' := fun a ha b hb ↦ by
      obtain ⟨c, hcD, hac, hbc⟩ := hDdir a.1 ha b.1 hb
      exact ⟨⟨c, hDr hcD⟩, hcD, hac, hbc⟩
    have hD'lub : IsLUB D' ⟨r, le_rfl⟩ :=
      ⟨fun a ha ↦ hDlub.1 ha, fun b hb ↦ hDlub.2 fun d hdD ↦ hb (a := ⟨d, hDr hdD⟩) hdD⟩
    have hU' : IsOpen[scott (Iic r) univ] (Subtype.val ⁻¹' U) := by
      rw [scott_Iic_eq_induced r]
      exact @isOpen_induced (Iic r) P (scott P univ) Subtype.val U hU
    let _ := isDirectedComplete_Iic r
    let _ := hloc r
    have hmem := Order.IsMeetContinuousDcpo.mem_closure_scott (x := (⟨x, hxu⟩ : Iic r))
      (D := D') (u := (⟨r, le_rfl⟩ : Iic r)) hD'ne hD'dir hD'lub hxu
    obtain ⟨w, hwU, hwx, d, hdD', hwd⟩ :=
      (Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mp hmem) (Subtype.val ⁻¹' U) hU' hxU
    exact ⟨w.1, hwU, hwx, d.1, hdD', hwd⟩

/-- If `P` is a countable dcpo and each principal ideal `Set.Iic r` admits a countable complete
Scott test family `𝒟 r`, then their image union `⋃ r, (Subtype.val '' ·) '' 𝒟 r` is a countable
complete Scott test family for `P`. -/
theorem countable_local_test_union {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    [Countable P] (𝒟 : ∀ r : P, Set (Set (Iic r)))
    (hcnt : ∀ r : P, (𝒟 r).Countable)
    (htest : ∀ r : P, Order.IsCompleteScottTestFamily (𝒟 r)) :
    let 𝒟P : Set (Set P) := ⋃ r : P, (fun S : Set (Iic r) ↦ Subtype.val '' S) '' (𝒟 r)
    𝒟P.Countable ∧ Order.IsCompleteScottTestFamily 𝒟P := by
  intro 𝒟P
  have h𝒟P_cnt : 𝒟P.Countable := countable_iUnion fun r ↦ (hcnt r).image _
  have h𝒟P_dir : ∀ D ∈ 𝒟P, D.Nonempty ∧ DirectedOn (· ≤ ·) D := by
    intro D hD
    obtain ⟨r, S, hSr, rfl⟩ := by simpa [𝒟P] using hD
    exact ⟨((htest r).nonempty_mem hSr).image _,
      directedOn_image.mpr (((htest r).directedOn_mem hSr).mono fun _ _ h ↦ h)⟩
  refine ⟨h𝒟P_cnt, Order.isCompleteScottTestFamily_iff.mpr ⟨h𝒟P_dir, fun U hUup ↦ ?_⟩⟩
  let _ : TopologicalSpace P := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  constructor
  · intro hUopen D hD u hDlub huU
    have hUinacc : DirSupInacc U :=
      dirSupInaccOn_univ.mp ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp
        hUopen).2
    exact hUinacc (h𝒟P_dir D hD).1 (h𝒟P_dir D hD).2 hDlub huU
  · intro hpass
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
    refine ⟨hUup, fun D hDne hDdir r hDlub hrU ↦ ?_⟩
    have hUr_up : IsUpperSet (Subtype.val ⁻¹' U : Set (Iic r)) :=
      fun _ _ hxy hxU ↦ hUup hxy hxU
    have hUr_open : IsOpen[scott (Iic r) univ] (Subtype.val ⁻¹' U) := by
      refine ((htest r).isOpen_iff_of_isUpperSet hUr_up).mpr fun S hSr u hSu huU ↦ ?_
      have hSim_mem : Subtype.val '' S ∈ 𝒟P := by
        simpa [𝒟P] using ⟨r, S, hSr, rfl⟩
      have hSim_lub : IsLUB (Subtype.val '' S) u.1 :=
        (isLUB_subtype_iff_of_isClosed_scott (@isClosed_Iic (WithScott P) _ _ _ _)
          ((htest r).nonempty_mem hSr) ((htest r).directedOn_mem hSr) u).mp hSu
      obtain ⟨_, ⟨x, hxS, rfl⟩, hxU⟩ := hpass _ hSim_mem hSim_lub huU
      exact ⟨x, hxS, hxU⟩
    let _ : TopologicalSpace (Iic r) := scott (Iic r) univ
    have _ : IsScott (Iic r) univ := ⟨rfl⟩
    have hUr_inacc : DirSupInacc (Subtype.val ⁻¹' U : Set (Iic r)) :=
      dirSupInaccOn_univ.mp ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp
        hUr_open).2
    have hDr : D ⊆ Iic r := fun d hdD ↦ hDlub.1 hdD
    let D' : Set (Iic r) := Subtype.val ⁻¹' D
    have hD'ne : D'.Nonempty := by
      obtain ⟨d, hdD⟩ := hDne
      exact ⟨⟨d, hDr hdD⟩, hdD⟩
    have hD'dir : DirectedOn (· ≤ ·) D' := fun a ha b hb ↦ by
      obtain ⟨c, hcD, hac, hbc⟩ := hDdir a.1 ha b.1 hb
      exact ⟨⟨c, hDr hcD⟩, hcD, hac, hbc⟩
    have hD'lub : IsLUB D' ⟨r, le_rfl⟩ :=
      ⟨fun a ha ↦ hDlub.1 ha, fun b hb ↦ hDlub.2 fun d hdD ↦ hb (a := ⟨d, hDr hdD⟩) hdD⟩
    obtain ⟨d, hdD', hdU⟩ := hUr_inacc hD'ne hD'dir hD'lub hrU
    exact ⟨d.1, hdD', hdU⟩

/-- Every countable meet-continuous L-dcpo admits a countable family of directed subsets complete
for Scott openness. -/
theorem ldcpo_exists_countable_completeScottTestFamily {P : Type*} [PartialOrder P]
    [Order.IsLDcpo P] [Order.IsMeetContinuousDcpo P] [Countable P] :
    ∃ 𝒟 : Set (Set P), 𝒟.Countable ∧ Order.IsCompleteScottTestFamily 𝒟 := by
  have hmc : ∀ r : P, @Order.IsMeetContinuousDcpo (Iic r) _ (isDirectedComplete_Iic r) :=
    isMeetContinuous_iff_forall_Iic.mp ‹Order.IsMeetContinuousDcpo P›
  have hloc : ∀ r : P, ∃ 𝒟r : Set (Set (Iic r)),
      𝒟r.Countable ∧ Order.IsCompleteScottTestFamily 𝒟r := fun r ↦ by
    let L := Order.IsLDcpo.completeLatticeIic r
    have hmc' : @Order.IsMeetContinuousDcpo (Iic r) L.toPartialOrder.toPreorder
        Order.instIsDirectedCompleteOfCompleteLattice := by
      convert hmc r
    exact @completeLattice_exists_countable_completeScottTestFamily (Iic r) L hmc' inferInstance
  choose 𝒟 hcnt htest using hloc
  exact ⟨_, countable_local_test_union 𝒟 hcnt htest⟩

/-- Binary Scott product equality for countable meet-continuous L-dcpos. -/
theorem ldcpo_prod_scott {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Order.IsLDcpo P]
    [Order.IsLDcpo Q] [Order.IsMeetContinuousDcpo P] [Order.IsMeetContinuousDcpo Q]
    [Countable P] [Countable Q] :
    scott (P × Q) univ = @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ) := by
  obtain ⟨𝒟P, hPcnt, hP⟩ := ldcpo_exists_countable_completeScottTestFamily (P := P)
  obtain ⟨𝒟Q, hQcnt, hQ⟩ := ldcpo_exists_countable_completeScottTestFamily (P := Q)
  exact scott_prod_eq_of_countable_test_families hPcnt hQcnt hP hQ

private theorem ldcpo_fin_product_aux :
    ∀ (n : ℕ) (P : Fin n → Type*) [∀ i, PartialOrder (P i)] [∀ i, Order.IsLDcpo (P i)]
      [∀ i, Order.IsMeetContinuousDcpo (P i)] [∀ i, Countable (P i)],
      @Order.IsMeetContinuousDcpo (∀ i, P i) _ Order.instIsDirectedCompletePi ∧
        scott (∀ i, P i) univ = @Pi.topologicalSpace (Fin n) P (fun i ↦ scott (P i) univ)
  | 0, P, _, _, _, _ => by
    refine ⟨?_, Subsingleton.elim _ _⟩
    refine @Order.IsMeetContinuousDcpo.mk (∀ i : Fin 0, P i) _ Order.instIsDirectedCompletePi
      fun x D u hDne _ _ _ ↦ ?_
    refine Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun U _ hxU ↦ ?_
    obtain ⟨d, hdD⟩ := hDne
    have hxd : x ≤ d := (Subsingleton.elim x d).le
    exact ⟨x, hxU, mem_Iic.mpr le_rfl, d, hdD, hxd⟩
  | n + 1, P, hpo, hld, hmc_all, hcnt => by
    let Q := ∀ i : Fin n, P i.succ
    have ih := ldcpo_fin_product_aux n (fun i : Fin n ↦ P i.succ)
    have hQmc : @Order.IsMeetContinuousDcpo Q _ Order.instIsDirectedCompletePi := ih.1
    have hQtop : scott Q univ =
        @Pi.topologicalSpace (Fin n) (fun i ↦ P i.succ) (fun i ↦ scott (P i.succ) univ) := ih.2
    let e : (∀ i : Fin (n + 1), P i) ≃o P 0 × Q :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨a, g⟩ ↦ by ext <;> simp
        map_rel_iff' := fun {f g} ↦
          ⟨fun h i ↦ Fin.cases h.1 (fun j ↦ h.2 j) i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩ }
    have hPQmc :
        @Order.IsMeetContinuousDcpo (P 0 × Q) _ Order.instIsDirectedCompleteProd :=
      @Order.IsMeetContinuousDcpo.prod (P 0) Q _ _ _ _ (hmc_all 0) hQmc
    have hmc :
        @Order.IsMeetContinuousDcpo (∀ i, P i) _ Order.instIsDirectedCompletePi :=
      @Order.IsMeetContinuousDcpo.of_orderIso (P 0 × Q) (∀ i, P i) _ _ _ _ hPQmc e.symm
    have hprod_eq : scott (P 0 × Q) univ =
        @instTopologicalSpaceProd (P 0) Q (scott (P 0) univ) (scott Q univ) := by
      let _ : Order.IsMeetContinuousDcpo Q := hQmc
      exact ldcpo_prod_scott
    have he_scott : scott (∀ i, P i) univ =
        TopologicalSpace.induced e (scott (P 0 × Q) univ) :=
      scott_eq_induced_of_orderIso e
    have he_pi : @Pi.topologicalSpace (Fin (n + 1)) P (fun i ↦ scott (P i) univ) =
        TopologicalSpace.induced e
          (@instTopologicalSpaceProd (P 0) Q (scott (P 0) univ) (scott Q univ)) := by
      rw [hQtop]
      let _ : ∀ i, TopologicalSpace (P i) := fun i ↦ scott (P i) univ
      let _ : TopologicalSpace Q := @Pi.topologicalSpace (Fin n) (fun i ↦ P i.succ)
        (fun i ↦ scott (P i.succ) univ)
      let homeo : (∀ i : Fin (n + 1), P i) ≃ₜ P 0 × Q :=
        { toEquiv := e.toEquiv
          continuous_toFun :=
            (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)
          continuous_invFun := continuous_pi fun i ↦ by
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · exact continuous_fst
            · exact (continuous_apply j).comp continuous_snd }
      exact homeo.isInducing.eq_induced
    refine ⟨hmc, ?_⟩
    rw [he_scott, hprod_eq, ← he_pi]

private lemma continuous_piCongrLeft'_inv_coord {ι κ : Type*} (σ : ι ≃ κ)
    (P : ι → Type*) [∀ i, Preorder (P i)] (i : ι) :
    Continuous[@Pi.topologicalSpace κ (fun k ↦ P (σ.symm k))
        (fun k ↦ scott (P (σ.symm k)) univ),
      scott (P i) univ]
      (fun g : ∀ k, P (σ.symm k) ↦ (Equiv.piCongrLeft' P σ).symm g i) := by
  have h1 : Continuous[@Pi.topologicalSpace κ (fun k ↦ P (σ.symm k))
        (fun k ↦ scott (P (σ.symm k)) univ),
      scott (P (σ.symm (σ i))) univ]
      (fun g : ∀ k, P (σ.symm k) ↦ (Equiv.piCongrLeft' P σ).symm g (σ.symm (σ i))) := by
    have heq : (fun g : ∀ k, P (σ.symm k) ↦ (Equiv.piCongrLeft' P σ).symm g (σ.symm (σ i))) =
        fun g ↦ g (σ i) := by
      ext g
      exact congrFun ((Equiv.piCongrLeft' P σ).apply_symm_apply g) (σ i)
    rw [heq]
    let _ : ∀ k, TopologicalSpace (P (σ.symm k)) := fun k ↦ scott (P (σ.symm k)) univ
    exact continuous_apply (σ i)
  have h2 : ∀ (j : ι), j = i →
      Continuous[@Pi.topologicalSpace κ (fun k ↦ P (σ.symm k))
          (fun k ↦ scott (P (σ.symm k)) univ),
        scott (P j) univ]
        (fun g : ∀ k, P (σ.symm k) ↦ (Equiv.piCongrLeft' P σ).symm g j) →
      Continuous[@Pi.topologicalSpace κ (fun k ↦ P (σ.symm k))
          (fun k ↦ scott (P (σ.symm k)) univ),
        scott (P i) univ]
        (fun g : ∀ k, P (σ.symm k) ↦ (Equiv.piCongrLeft' P σ).symm g i) := by
    rintro j rfl hj
    exact hj
  exact h2 (σ.symm (σ i)) (σ.symm_apply_apply i) h1

/-- Finite-product Scott equality for countable meet-continuous L-dcpos (no global least elements
assumed). -/
theorem ldcpo_finite_product_scott {ι : Type*} [Finite ι] (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, Order.IsLDcpo (P i)]
    [∀ i, Order.IsMeetContinuousDcpo (P i)] [∀ i, Countable (P i)] :
    scott (∀ i, P i) univ = @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ) := by
  let _ := Fintype.ofFinite ι
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P' : Fin (Fintype.card ι) → Type _ := fun k ↦ P (σ.symm k)
  let e : (∀ i : ι, P i) ≃o (∀ k : Fin (Fintype.card ι), P' k) :=
    { toEquiv := Equiv.piCongrLeft' P σ
      map_rel_iff' := fun {f g} ↦ by
        refine ⟨fun h i ↦ ?_, fun h k ↦ h (σ.symm k)⟩
        have h' := h (σ i)
        change f (σ.symm (σ i)) ≤ g (σ.symm (σ i)) at h'
        have hσ := σ.symm_apply_apply i
        generalize σ.symm (σ i) = j at h' hσ
        subst hσ
        exact h' }
  have hfin := (ldcpo_fin_product_aux (Fintype.card ι) P').2
  have he_scott : scott (∀ i, P i) univ =
      TopologicalSpace.induced e (scott (∀ k, P' k) univ) :=
    scott_eq_induced_of_orderIso e
  have he_pi : @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ) =
      TopologicalSpace.induced e
        (@Pi.topologicalSpace (Fin (Fintype.card ι)) P' (fun k ↦ scott (P' k) univ)) := by
    let _ : ∀ i, TopologicalSpace (P i) := fun i ↦ scott (P i) univ
    let _ : ∀ k, TopologicalSpace (P' k) := fun k ↦ scott (P' k) univ
    let homeo : (∀ i : ι, P i) ≃ₜ (∀ k : Fin (Fintype.card ι), P' k) :=
      { toEquiv := e.toEquiv
        continuous_toFun := continuous_pi fun k ↦ by
          change Continuous fun f : ∀ i, P i ↦ f (σ.symm k)
          exact continuous_apply (σ.symm k)
        continuous_invFun := continuous_pi fun i ↦ continuous_piCongrLeft'_inv_coord σ P i }
    exact homeo.isInducing.eq_induced
  rw [he_scott, hfin, ← he_pi]

/-! ### Section 4: Adjoining a Least Element and Bounded Completeness -/

/-- Adjoining a new least element `⊥` to a directed-complete preorder preserves directed
completeness. -/
theorem isDirectedComplete_withBot (P : Type*) [Preorder P] [Order.IsDirectedComplete P] :
    Order.IsDirectedComplete (WithBot P) where
  exists_isLUB {D} hDne hDdir := by
    by_cases hsub : ∃ a : P, (a : WithBot P) ∈ D
    · let D₀ : Set P := (fun a : P ↦ (a : WithBot P)) ⁻¹' D
      have hD₀ne : D₀.Nonempty := hsub
      have hD₀dir : DirectedOn (· ≤ ·) D₀ := fun a ha b hb ↦ by
        obtain ⟨z, hzD, haz, hbz⟩ := hDdir (a : WithBot P) ha (b : WithBot P) hb
        cases z with
        | bot => exact absurd haz (WithBot.not_coe_le_bot a)
        | coe c => exact ⟨c, hzD, WithBot.coe_le_coe.mp haz, WithBot.coe_le_coe.mp hbz⟩
      obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hD₀ne hD₀dir
      refine ⟨(u : WithBot P), fun x hxD ↦ ?_, fun b hb ↦ ?_⟩
      · cases x with
        | bot => exact bot_le
        | coe a => exact WithBot.coe_le_coe.mpr (hu.1 hxD)
      · cases b with
        | bot =>
          obtain ⟨a, haD⟩ := hsub
          exact absurd (hb haD) (WithBot.not_coe_le_bot a)
        | coe c => exact WithBot.coe_le_coe.mpr (hu.2 fun a haD₀ ↦ WithBot.coe_le_coe.mp (hb haD₀))
    · have hDeq : D = {⊥} := by
        ext x
        cases x with
        | bot =>
          refine ⟨fun _ ↦ mem_singleton ⊥, fun _ ↦ ?_⟩
          obtain ⟨y, hyD⟩ := hDne
          cases y with
          | bot => exact hyD
          | coe a => exact absurd ⟨a, hyD⟩ hsub
        | coe a => exact ⟨fun ha ↦ absurd ⟨a, ha⟩ hsub, fun ha ↦ absurd (mem_singleton_iff.mp ha)
            WithBot.coe_ne_bot⟩
      rw [hDeq]
      exact ⟨⊥, isLUB_singleton⟩

/-- The Scott topology on `WithBot P` consists precisely of `Set.univ` together with the
Scott-open subsets of `P` viewed inside `WithBot P` (excluding `⊥`). -/
theorem isOpen_scott_withBot_iff {P : Type*} [Preorder P] {S : Set (WithBot P)} :
    IsOpen[scott (WithBot P) univ] S ↔
      S = univ ∨ (⊥ ∉ S ∧ IsOpen[scott P univ] ((fun a : P ↦ (a : WithBot P)) ⁻¹' S)) := by
  let _ : TopologicalSpace (WithBot P) := scott (WithBot P) univ
  have _ : IsScott (WithBot P) univ := ⟨rfl⟩
  let _ : TopologicalSpace P := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  constructor
  · rintro ⟨hSup, hSinacc⟩
    by_cases hbot : (⊥ : WithBot P) ∈ S
    · exact Or.inl (eq_univ_iff_forall.mpr fun x ↦ hSup bot_le hbot)
    · refine Or.inr ⟨hbot, ?_⟩
      rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
      refine ⟨fun a b hab haS ↦ hSup (WithBot.coe_le_coe.mpr hab) haS,
        fun D hDne hDdir u hDlub huS ↦ ?_⟩
      let D' : Set (WithBot P) := (fun a : P ↦ (a : WithBot P)) '' D
      have hD'ne : D'.Nonempty := hDne.image _
      have hD'dir : DirectedOn (· ≤ ·) D' :=
        directedOn_image.mpr (hDdir.mono fun _ _ h ↦ WithBot.coe_le_coe.mpr h)
      have hD'lub : IsLUB D' (u : WithBot P) := by
        refine ⟨?_, fun b hb ↦ ?_⟩
        · rintro _ ⟨a, haD, rfl⟩
          exact WithBot.coe_le_coe.mpr (hDlub.1 haD)
        · cases b with
          | bot =>
            obtain ⟨a, haD⟩ := hDne
            exact absurd (hb ⟨a, haD, rfl⟩) (WithBot.not_coe_le_bot a)
          | coe c => exact WithBot.coe_le_coe.mpr (hDlub.2 fun a haD ↦
              WithBot.coe_le_coe.mp (hb ⟨a, haD, rfl⟩))
      obtain ⟨_, ⟨a, haD, rfl⟩, haS⟩ := hSinacc hD'ne hD'dir hD'lub huS
      exact ⟨a, haD, haS⟩
  · rintro (rfl | ⟨hbot, hS₀⟩)
    · exact ⟨isUpperSet_univ, fun D ⟨d, hd⟩ _ _ _ _ ↦ ⟨d, hd, mem_univ _⟩⟩
    · rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ] at hS₀
      refine ⟨fun x y hxy hxS ↦ ?_, fun D hDne hDdir u hDlub huS ↦ ?_⟩
      · cases x with
        | bot => exact absurd hxS hbot
        | coe a =>
          cases y with
          | bot => exact absurd hxy (WithBot.not_coe_le_bot a)
          | coe b => exact hS₀.1 (WithBot.coe_le_coe.mp hxy) hxS
      · cases u with
        | bot => exact absurd huS hbot
        | coe r =>
          let D₀ : Set P := (fun a : P ↦ (a : WithBot P)) ⁻¹' D
          have hD₀ne : D₀.Nonempty := by
            by_contra hne
            have hDeq : D ⊆ {⊥} := fun d hdD ↦ by
              cases d with
              | bot => exact mem_singleton ⊥
              | coe a => exact absurd ⟨a, hdD⟩ hne
            have hbot_ub : (⊥ : WithBot P) ∈ upperBounds D := fun d hd ↦ by
              rw [mem_singleton_iff.mp (hDeq hd)]
            exact WithBot.not_coe_le_bot r (hDlub.2 hbot_ub)
          have hD₀dir : DirectedOn (· ≤ ·) D₀ := fun a ha b hb ↦ by
            obtain ⟨z, hzD, haz, hbz⟩ := hDdir (a : WithBot P) ha (b : WithBot P) hb
            cases z with
            | bot => exact absurd haz (WithBot.not_coe_le_bot a)
            | coe c => exact ⟨c, hzD, WithBot.coe_le_coe.mp haz, WithBot.coe_le_coe.mp hbz⟩
          have hD₀lub : IsLUB D₀ r := by
            refine ⟨fun a ha ↦ WithBot.coe_le_coe.mp (hDlub.1 ha), fun b hb ↦ ?_⟩
            refine WithBot.coe_le_coe.mp (hDlub.2 fun d hdD ↦ ?_)
            cases d with
            | bot => exact bot_le
            | coe a => exact WithBot.coe_le_coe.mpr (hb hdD)
          obtain ⟨a, haD₀, haS⟩ := hS₀.2 hD₀ne hD₀dir hD₀lub huS
          exact ⟨(a : WithBot P), haD₀, haS⟩

/-- A directed-complete preorder `P` is meet-continuous if and only if `WithBot P` is
meet-continuous. -/
theorem isMeetContinuous_withBot_iff {P : Type*} [Preorder P] [Order.IsDirectedComplete P] :
    Order.IsMeetContinuousDcpo P ↔
      @Order.IsMeetContinuousDcpo (WithBot P) _ (isDirectedComplete_withBot P) := by
  let _ := isDirectedComplete_withBot P
  constructor
  · intro hMC
    refine ⟨fun x D u hDne hDdir hDlub hxu ↦ ?_⟩
    refine Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun U hU hxU ↦ ?_
    rcases isOpen_scott_withBot_iff.mp hU with rfl | ⟨hbot, hU₀⟩
    · obtain ⟨d, hdD⟩ := hDne
      exact ⟨⊥, mem_univ ⊥, mem_Iic.mpr bot_le, d, hdD, bot_le⟩
    · cases x with
      | bot => exact absurd hxU hbot
      | coe a =>
        have ha_le : (a : WithBot P) ≤ u := hxu
        cases u with
        | bot => exact absurd ha_le (WithBot.not_coe_le_bot a)
        | coe r =>
          let D₀ : Set P := (fun y : P ↦ (y : WithBot P)) ⁻¹' D
          have hD₀ne : D₀.Nonempty := by
            by_contra hne
            have hDeq : D ⊆ {⊥} := fun d hdD ↦ by
              cases d with
              | bot => exact mem_singleton ⊥
              | coe b => exact absurd ⟨b, hdD⟩ hne
            exact WithBot.not_coe_le_bot r
              (hDlub.2 fun d hd ↦ by rw [mem_singleton_iff.mp (hDeq hd)])
          have hD₀dir : DirectedOn (· ≤ ·) D₀ := fun b₁ hb₁ b₂ hb₂ ↦ by
            obtain ⟨z, hzD, h1z, h2z⟩ := hDdir (b₁ : WithBot P) hb₁ (b₂ : WithBot P) hb₂
            cases z with
            | bot => exact absurd h1z (WithBot.not_coe_le_bot b₁)
            | coe c => exact ⟨c, hzD, WithBot.coe_le_coe.mp h1z, WithBot.coe_le_coe.mp h2z⟩
          have hD₀lub : IsLUB D₀ r := by
            refine ⟨fun b hb ↦ WithBot.coe_le_coe.mp (hDlub.1 hb), fun b hb ↦ ?_⟩
            refine WithBot.coe_le_coe.mp (hDlub.2 fun d hdD ↦ ?_)
            cases d with
            | bot => exact bot_le
            | coe c => exact WithBot.coe_le_coe.mpr (hb hdD)
          have har : a ≤ r := WithBot.coe_le_coe.mp ha_le
          have hmem := hMC.mem_closure_scott hD₀ne hD₀dir hD₀lub har
          obtain ⟨w, hwU, hwa, d, hdD₀, hwd⟩ :=
            (Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mp hmem) _ hU₀ hxU
          exact ⟨(w : WithBot P), hwU, WithBot.coe_le_coe.mpr hwa, (d : WithBot P), hdD₀,
            WithBot.coe_le_coe.mpr hwd⟩
  · intro hMC
    refine ⟨fun x D u hDne hDdir hDlub hxu ↦ ?_⟩
    refine Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun U hU hxU ↦ ?_
    let U' : Set (WithBot P) := (fun a : P ↦ (a : WithBot P)) '' U
    have hU'open : IsOpen[scott (WithBot P) univ] U' := by
      refine isOpen_scott_withBot_iff.mpr (Or.inr ⟨?_, ?_⟩)
      · rintro ⟨a, _, ha⟩
        exact WithBot.coe_ne_bot ha
      · rwa [WithBot.coe_injective.preimage_image U]
    let D' : Set (WithBot P) := (fun a : P ↦ (a : WithBot P)) '' D
    have hD'ne : D'.Nonempty := hDne.image _
    have hD'dir : DirectedOn (· ≤ ·) D' :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ WithBot.coe_le_coe.mpr h)
    have hD'lub : IsLUB D' (u : WithBot P) := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨a, haD, rfl⟩
        exact WithBot.coe_le_coe.mpr (hDlub.1 haD)
      · cases b with
        | bot =>
          obtain ⟨a, haD⟩ := hDne
          exact absurd (hb ⟨a, haD, rfl⟩) (WithBot.not_coe_le_bot a)
        | coe c => exact WithBot.coe_le_coe.mpr (hDlub.2 fun a haD ↦
            WithBot.coe_le_coe.mp (hb ⟨a, haD, rfl⟩))
    have hmem := hMC.mem_closure_scott hD'ne hD'dir hD'lub (WithBot.coe_le_coe.mpr hxu)
    obtain ⟨w, hwU', hwx, _, ⟨d, hdD, rfl⟩, hwd⟩ :=
      (Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mp hmem) U' hU'open ⟨x, hxU, rfl⟩
    obtain ⟨w₀, hw₀U, rfl⟩ := hwU'
    exact ⟨w₀, hw₀U, WithBot.coe_le_coe.mp hwx, d, hdD, WithBot.coe_le_coe.mp hwd⟩

private lemma isOpen_withScott_withBot_iff {P : Type*} [PartialOrder P]
    {S : Set (WithScott (WithBot P))} :
    IsOpen S ↔ S = univ ∨
      (WithScott.toScott (⊥ : WithBot P) ∉ S ∧
        IsOpen ((fun x : WithScott P ↦
          WithScott.toScott ((WithScott.ofScott x : P) : WithBot P)) ⁻¹' S)) := by
  have h : IsOpen[WithScott.instTopologicalSpace] S ↔
      WithScott.toScott ⁻¹' S = univ ∨
        (⊥ ∉ WithScott.toScott ⁻¹' S ∧
          IsOpen[scott P univ] ((fun a : P ↦ (a : WithBot P)) ⁻¹' (WithScott.toScott ⁻¹' S))) :=
    @isOpen_scott_withBot_iff P _ (WithScott.toScott ⁻¹' S)
  refine h.trans ⟨?_, ?_⟩
  · rintro (hu | ⟨hbot, hS₀⟩)
    · exact Or.inl (by ext x; exact Set.ext_iff.mp hu (WithScott.ofScott x))
    · exact Or.inr ⟨hbot, hS₀⟩
  · rintro (rfl | ⟨hbot, hS₀⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hbot, hS₀⟩

/-- The Scott space of `P` is sober if and only if the Scott space of `WithBot P` is sober. -/
theorem quasiSober_withBot_iff {P : Type*} [PartialOrder P] :
    QuasiSober (WithScott P) ↔ QuasiSober (WithScott (WithBot P)) := by
  let liftS : WithScott P → WithScott (WithBot P) :=
    fun x ↦ WithScott.toScott ((WithScott.ofScott x : P) : WithBot P)
  have hbot_mem : ∀ S : Set (WithScott P), WithScott.toScott (⊥ : WithBot P) ∉ liftS '' S := by
    rintro S ⟨x, _, hx⟩
    exact WithBot.coe_ne_bot (WithScott.toScott.injective hx)
  have hpre_img : ∀ S : Set (WithScott P), liftS ⁻¹' (liftS '' S) = S := fun S ↦ by
    ext x
    refine ⟨fun ⟨y, hyS, hyx⟩ ↦ ?_, fun hxS ↦ ⟨x, hxS, rfl⟩⟩
    have : y = x := WithScott.ofScott.injective (WithBot.coe_injective
      (WithScott.toScott.injective hyx))
    simpa [this] using hyS
  constructor
  · intro hSober
    refine ⟨fun {A} hAirr hAcl ↦ ?_⟩
    have hA_low : IsLowerSet A := IsScott.isLowerSet_of_isClosed hAcl
    let A₀ : Set (WithScott P) := liftS ⁻¹' A
    by_cases hA₀ne : A₀.Nonempty
    · have hA₀cl : IsClosed A₀ := by
        rw [← isOpen_compl_iff]
        rcases isOpen_withScott_withBot_iff.mp hAcl.isOpen_compl with hU | ⟨_, hU₀⟩
        · obtain ⟨x, hxA₀⟩ := hA₀ne
          have hx_compl : liftS x ∈ Aᶜ := hU ▸ mem_univ _
          exact absurd hxA₀ hx_compl
        · exact hU₀
      have hA₀irr : IsIrreducible A₀ := by
        refine ⟨hA₀ne, fun U V hUopen hVopen hAU hAV ↦ ?_⟩
        have hU'open : IsOpen (liftS '' U) := by
          refine isOpen_withScott_withBot_iff.mpr (Or.inr ⟨hbot_mem U, ?_⟩)
          change IsOpen (liftS ⁻¹' (liftS '' U))
          rwa [hpre_img]
        have hV'open : IsOpen (liftS '' V) := by
          refine isOpen_withScott_withBot_iff.mpr (Or.inr ⟨hbot_mem V, ?_⟩)
          change IsOpen (liftS ⁻¹' (liftS '' V))
          rwa [hpre_img]
        have hAU' : (A ∩ (liftS '' U)).Nonempty := by
          obtain ⟨x, hxA₀, hxU⟩ := hAU
          exact ⟨liftS x, hxA₀, x, hxU, rfl⟩
        have hAV' : (A ∩ (liftS '' V)).Nonempty := by
          obtain ⟨x, hxA₀, hxV⟩ := hAV
          exact ⟨liftS x, hxA₀, x, hxV, rfl⟩
        obtain ⟨z, hzA, ⟨x, hxU, hzx⟩, ⟨y, hyV, hzy⟩⟩ :=
          hAirr.isPreirreducible (liftS '' U) (liftS '' V) hU'open hV'open hAU' hAV'
        have hxy : x = y := WithScott.ofScott.injective (WithBot.coe_injective
          (WithScott.toScott.injective (hzx.trans hzy.symm)))
        refine ⟨x, ?_, hxU, hxy ▸ hyV⟩
        change liftS x ∈ A
        simpa [hzx] using hzA
      obtain ⟨a, ha⟩ := hSober.sober hA₀irr hA₀cl
      have haA₀ : a ∈ A₀ := ha.symm ▸ subset_closure rfl
      have haA : liftS a ∈ A := haA₀
      have hA_eq : A = closure {liftS a} := by
        rw [IsScott.closure_singleton]
        ext z
        cases hzw : WithScott.ofScott z with
        | bot =>
          have hzb : z = WithScott.toScott (⊥ : WithBot P) :=
            WithScott.ofScott.injective hzw
          rw [hzb]
          refine ⟨fun _ ↦ ?_, fun _ ↦ hA_low (bot_le : (⊥ : WithBot P) ≤ _) haA⟩
          change (⊥ : WithBot P) ≤ (WithScott.ofScott a : P)
          exact bot_le
        | coe b =>
          have hzb : z = WithScott.toScott (b : WithBot P) :=
            WithScott.ofScott.injective hzw
          rw [hzb]
          constructor
          · intro hbA
            have hb_mem : WithScott.toScott b ∈ A₀ := hbA
            have hb_cl : WithScott.toScott b ∈ closure {a} := ha ▸ hb_mem
            rw [IsScott.closure_singleton] at hb_cl
            exact WithBot.coe_le_coe.mpr hb_cl
          · intro hba
            exact hA_low hba haA
      exact ⟨liftS a, hA_eq.symm⟩
    · have hA_eq : A = {WithScott.toScott (⊥ : WithBot P)} := by
        ext z
        cases hzw : WithScott.ofScott z with
        | bot =>
          have hzb : z = WithScott.toScott (⊥ : WithBot P) :=
            WithScott.ofScott.injective hzw
          rw [hzb]
          refine ⟨fun _ ↦ mem_singleton _, fun _ ↦ ?_⟩
          obtain ⟨w, hwA⟩ := hAirr.nonempty
          exact hA_low (bot_le : (⊥ : WithBot P) ≤ _) hwA
        | coe b =>
          have hzb : z = WithScott.toScott (b : WithBot P) :=
            WithScott.ofScott.injective hzw
          rw [hzb]
          refine ⟨fun hbA ↦ absurd ⟨WithScott.toScott b, hbA⟩ hA₀ne, fun hb ↦ ?_⟩
          exact absurd (WithScott.toScott.injective (mem_singleton_iff.mp hb)) WithBot.coe_ne_bot
      refine ⟨WithScott.toScott (⊥ : WithBot P), ?_⟩
      change closure {WithScott.toScott (⊥ : WithBot P)} = A
      rw [IsScott.closure_singleton, hA_eq]
      ext z
      cases hzw : WithScott.ofScott z with
      | bot =>
        have hzb : z = WithScott.toScott (⊥ : WithBot P) :=
          WithScott.ofScott.injective hzw
        rw [hzb]
        simp [mem_Iic]
      | coe b =>
        have hzb : z = WithScott.toScott (b : WithBot P) :=
          WithScott.ofScott.injective hzw
        rw [hzb]
        refine ⟨fun h ↦ absurd h (WithBot.not_coe_le_bot b),
          fun h ↦ absurd (WithScott.toScott.injective h) WithBot.coe_ne_bot⟩
  · intro hSober
    refine ⟨fun {A₀} hA₀irr hA₀cl ↦ ?_⟩
    let A : Set (WithScott (WithBot P)) := insert (WithScott.toScott ⊥) (liftS '' A₀)
    have hAcl : IsClosed A := by
      rw [← isOpen_compl_iff]
      refine isOpen_withScott_withBot_iff.mpr (Or.inr ⟨by simp [A], ?_⟩)
      have heq : liftS ⁻¹' Aᶜ = A₀ᶜ := by
        ext x
        simp only [mem_preimage, mem_compl_iff, mem_insert_iff, A]
        constructor
        · intro h hxA₀
          exact h (Or.inr ⟨x, hxA₀, rfl⟩)
        · rintro h (hbot | ⟨y, hyA₀, hyx⟩)
          · exact WithBot.coe_ne_bot (WithScott.toScott.injective hbot)
          · have hxy : y = x := WithScott.ofScott.injective (WithBot.coe_injective
              (WithScott.toScott.injective hyx))
            exact h (hxy ▸ hyA₀)
      change IsOpen (liftS ⁻¹' Aᶜ)
      rw [heq]
      exact hA₀cl.isOpen_compl
    have hAirr : IsIrreducible A := by
      refine ⟨⟨WithScott.toScott ⊥, mem_insert _ _⟩, fun U V hUopen hVopen hAU hAV ↦ ?_⟩
      rcases isOpen_withScott_withBot_iff.mp hUopen with rfl | ⟨hUbot, hU₀⟩
      · simpa using hAV
      rcases isOpen_withScott_withBot_iff.mp hVopen with rfl | ⟨hVbot, hV₀⟩
      · simpa using hAU
      have hAU₀ : (A₀ ∩ (liftS ⁻¹' U)).Nonempty := by
        obtain ⟨z, hzA, hzU⟩ := hAU
        rcases hzA with rfl | ⟨x, hxA₀, rfl⟩
        · exact absurd hzU hUbot
        · exact ⟨x, hxA₀, hzU⟩
      have hAV₀ : (A₀ ∩ (liftS ⁻¹' V)).Nonempty := by
        obtain ⟨z, hzA, hzV⟩ := hAV
        rcases hzA with rfl | ⟨x, hxA₀, rfl⟩
        · exact absurd hzV hVbot
        · exact ⟨x, hxA₀, hzV⟩
      obtain ⟨x, hxA₀, hxU, hxV⟩ := hA₀irr.isPreirreducible _ _ hU₀ hV₀ hAU₀ hAV₀
      exact ⟨liftS x, Or.inr ⟨x, hxA₀, rfl⟩, hxU, hxV⟩
    obtain ⟨z, hz⟩ := hSober.sober hAirr hAcl
    have hzA : z ∈ A := hz ▸ subset_closure rfl
    rcases hzA with rfl | ⟨a, haA₀, rfl⟩
    · obtain ⟨w, hwA₀⟩ := hA₀irr.nonempty
      have hw_mem : liftS w ∈ closure {WithScott.toScott (⊥ : WithBot P)} := by
        rw [hz]
        exact Or.inr ⟨w, hwA₀, rfl⟩
      rw [IsScott.closure_singleton] at hw_mem
      exact absurd hw_mem (WithBot.not_coe_le_bot _)
    · refine ⟨a, ?_⟩
      change closure {a} = A₀
      rw [IsScott.closure_singleton]
      ext x
      have hx_iff : x ∈ A₀ ↔ liftS x ∈ A := by
        simp only [A, mem_insert_iff]
        constructor
        · exact fun hx ↦ Or.inr ⟨x, hx, rfl⟩
        · rintro (hbot | ⟨y, hyA₀, hyx⟩)
          · exact absurd (WithScott.toScott.injective hbot) WithBot.coe_ne_bot
          · have hy : y = x := WithScott.ofScott.injective (WithBot.coe_injective
              (WithScott.toScott.injective hyx))
            exact hy ▸ hyA₀
      rw [hx_iff, ← hz, IsScott.closure_singleton]
      simp only [mem_Iic]
      exact WithBot.coe_le_coe.symm

/-- If every nonempty subset of every principal ideal in `P` has a supremum in that ideal, then
`WithBot P` is an L-dcpo. -/
theorem isLDcpo_withBot_of_nonempty_Iic (P : Type*) [PartialOrder P] [Order.IsDirectedComplete P]
    (hlocal : ∀ (r : P) (S : Set (Iic r)), S.Nonempty → ∃ u : Iic r, IsLUB S u) :
    @Order.IsLDcpo (WithBot P) _ := by
  refine @Order.IsLDcpo.mk (WithBot P) _ (isDirectedComplete_withBot P) fun r S ↦ ?_
  cases r with
  | bot =>
    refine ⟨⟨⊥, mem_Iic.mpr bot_le⟩, fun x _ ↦ ?_, fun b _ ↦ ?_⟩
    · exact Subtype.coe_le_coe.mp (le_antisymm (mem_Iic.mp x.2) bot_le).le
    · exact Subtype.coe_le_coe.mp bot_le
  | coe r₀ =>
    let S₀ : Set (Iic r₀) :=
      {x : Iic r₀ | (⟨(x.1 : WithBot P), mem_Iic.mpr (WithBot.coe_le_coe.mpr x.2)⟩ :
        Iic (r₀ : WithBot P)) ∈ S}
    by_cases hS₀ne : S₀.Nonempty
    · obtain ⟨u, hu⟩ := hlocal r₀ S₀ hS₀ne
      refine ⟨⟨(u.1 : WithBot P), mem_Iic.mpr (WithBot.coe_le_coe.mpr u.2)⟩,
        fun x hxS ↦ ?_, fun b hb ↦ ?_⟩
      · rcases x with ⟨x, hx⟩
        cases x with
        | bot => exact bot_le
        | coe a =>
          have hle : (⟨a, WithBot.coe_le_coe.mp hx⟩ : Iic r₀) ≤ u := hu.1 hxS
          exact WithBot.coe_le_coe.mpr hle
      · rcases b with ⟨b, hb_le⟩
        cases b with
        | bot =>
          obtain ⟨a, haS₀⟩ := hS₀ne
          exact absurd (hb haS₀) (WithBot.not_coe_le_bot a.1)
        | coe c =>
          have hle_u : u ≤ (⟨c, WithBot.coe_le_coe.mp hb_le⟩ : Iic r₀) :=
            hu.2 fun a haS₀ ↦
              (WithBot.coe_le_coe.mp (show (a.1 : WithBot P) ≤ c from hb haS₀) : a.1 ≤ c)
          exact WithBot.coe_le_coe.mpr hle_u
    · refine ⟨⟨⊥, mem_Iic.mpr bot_le⟩, fun x hxS ↦ ?_, fun b _ ↦ bot_le⟩
      rcases x with ⟨x, hx⟩
      cases x with
      | bot => exact le_rfl
      | coe a => exact absurd ⟨⟨a, WithBot.coe_le_coe.mp hx⟩, hxS⟩ hS₀ne

/-- Bottom-free finite Scott product equality: for a finite family of countable meet-continuous
dcpos in which every nonempty subset of every principal ideal has a supremum in that ideal, the
Scott topology on the product equals the product of the factor Scott topologies. -/
theorem bottom_free_local_product_scott {ι : Type*} [Finite ι] (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, Order.IsDirectedComplete (P i)]
    [∀ i, Order.IsMeetContinuousDcpo (P i)] [∀ i, Countable (P i)]
    (hlocal : ∀ (i : ι) (r : P i) (S : Set (Iic r)), S.Nonempty → ∃ u : Iic r, IsLUB S u) :
    scott (∀ i, P i) univ = @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ) := by
  let _ := Fintype.ofFinite ι
  let _ : ∀ i, Order.IsLDcpo (WithBot (P i)) :=
    fun i ↦ isLDcpo_withBot_of_nonempty_Iic (P i) (hlocal i)
  let _ : ∀ i, Order.IsMeetContinuousDcpo (WithBot (P i)) :=
    fun i ↦ (isMeetContinuous_withBot_iff (P := P i)).mp inferInstance
  have hprod : scott (∀ i, WithBot (P i)) univ =
      @Pi.topologicalSpace ι (fun i ↦ WithBot (P i)) (fun i ↦ scott (WithBot (P i)) univ) :=
    ldcpo_finite_product_scott (fun i ↦ WithBot (P i))
  let Oi : ∀ i, Set (WithBot (P i)) := fun i ↦ {x | x ≠ ⊥}
  have hOi_open : ∀ i, IsOpen[scott (WithBot (P i)) univ] (Oi i) := fun i ↦ by
    refine isOpen_scott_withBot_iff.mpr (Or.inr ⟨by simp [Oi], ?_⟩)
    convert isOpen_univ using 1
    ext a
    simp [Oi]
  let O : Set (∀ i, WithBot (P i)) := Set.univ.pi Oi
  have hO_open_pi :
      IsOpen[@Pi.topologicalSpace ι (fun i ↦ WithBot (P i))
        (fun i ↦ scott (WithBot (P i)) univ)] O :=
    @isOpen_set_pi ι (fun i ↦ WithBot (P i)) (fun i ↦ scott (WithBot (P i)) univ)
      Set.univ Oi finite_univ fun i _ ↦ hOi_open i
  have hO_open : IsOpen[scott (∀ i, WithBot (P i)) univ] O := by
    rwa [hprod]
  let emb : (∀ i, P i) → (∀ i, WithBot (P i)) := fun f i ↦ (f i : WithBot (P i))
  let embO : (∀ i, P i) ≃o O :=
    { toFun := fun f ↦ ⟨emb f, fun i _ ↦ WithBot.coe_ne_bot⟩
      invFun := fun g i ↦ (g.1 i).unbot (g.2 i (mem_univ i))
      left_inv := fun f ↦ funext fun i ↦ by simp [emb]
      right_inv := fun g ↦ Subtype.ext (funext fun i ↦ WithBot.coe_unbot (g.1 i) _)
      map_rel_iff' := fun {f g} ↦
        ⟨fun h i ↦ WithBot.coe_le_coe.mp (h i), fun h i ↦ WithBot.coe_le_coe.mpr (h i)⟩ }
  have hemb_scott : scott (∀ i, P i) univ =
      TopologicalSpace.induced emb (scott (∀ i, WithBot (P i)) univ) := by
    have h1 := scott_eq_induced_of_orderIso embO
    have h2 := scott_eq_induced_of_isOpen hO_open
    rw [h1, h2, induced_compose]
    rfl
  have hfactor : ∀ i, scott (P i) univ =
      TopologicalSpace.induced (fun a : P i ↦ (a : WithBot (P i)))
        (scott (WithBot (P i)) univ) := by
    intro i
    let _ : TopologicalSpace (P i) := scott (P i) univ
    let _ : TopologicalSpace (WithBot (P i)) := scott (WithBot (P i)) univ
    apply le_antisymm
    · refine continuous_iff_le_induced.mp ?_
      rw [continuous_def]
      intro S hS
      rcases isOpen_scott_withBot_iff.mp hS with rfl | ⟨_, hS₀⟩
      · exact isOpen_univ
      · exact hS₀
    · intro U hU
      rw [isOpen_induced_iff]
      refine ⟨(fun a : P i ↦ (a : WithBot (P i))) '' U, ?_, ?_⟩
      · refine isOpen_scott_withBot_iff.mpr (Or.inr ⟨?_, ?_⟩)
        · rintro ⟨a, _, ha⟩; exact WithBot.coe_ne_bot ha
        · convert hU using 1
          ext a; simp
      · ext a; simp
  have hemb_pi : @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ) =
      TopologicalSpace.induced emb
        (@Pi.topologicalSpace ι (fun i ↦ WithBot (P i))
          (fun i ↦ scott (WithBot (P i)) univ)) := by
    calc @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ)
        = ⨅ i, TopologicalSpace.induced (fun x : ∀ j, P j ↦ x i) (scott (P i) univ) := rfl
      _ = ⨅ i, TopologicalSpace.induced (fun x : ∀ j, P j ↦ x i)
            (TopologicalSpace.induced (fun a : P i ↦ (a : WithBot (P i)))
              (scott (WithBot (P i)) univ)) := by simp_rw [← hfactor]
      _ = ⨅ i, TopologicalSpace.induced (fun x : ∀ j, P j ↦ (emb x) i)
            (scott (WithBot (P i)) univ) := by
          refine iInf_congr fun i ↦ ?_
          rw [induced_compose]
          rfl
      _ = TopologicalSpace.induced emb
            (⨅ i, TopologicalSpace.induced (fun x : ∀ j, WithBot (P j) ↦ x i)
              (scott (WithBot (P i)) univ)) := by
          rw [induced_iInf]
          refine iInf_congr fun i ↦ ?_
          rw [induced_compose]
          rfl
      _ = TopologicalSpace.induced emb
            (@Pi.topologicalSpace ι (fun i ↦ WithBot (P i))
              (fun i ↦ scott (WithBot (P i)) univ)) := rfl
  rw [hemb_scott, hprod, ← hemb_pi]

/-! ### Section 4 (cont.): Bounded Completeness -/

/-- Bounded-complete finite Scott product equality: finite products of countable meet-continuous
dcpos in which every nonempty upper-bounded subset has a supremum satisfy the Scott product
equality. -/
theorem bounded_complete_finite_product_scott {ι : Type*} [Finite ι] (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, Order.IsDirectedComplete (P i)]
    [∀ i, Order.IsMeetContinuousDcpo (P i)] [∀ i, Countable (P i)]
    (hbc : ∀ (i : ι) (S : Set (P i)), S.Nonempty → BddAbove S → ∃ u : P i, IsLUB S u) :
    scott (∀ i, P i) univ = @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ) := by
  refine bottom_free_local_product_scott P fun i r S hSne ↦ ?_
  obtain ⟨u, hu⟩ := hbc i (Subtype.val '' S) (hSne.image Subtype.val)
    ⟨r, fun _ ⟨x, _, hxy⟩ ↦ hxy ▸ x.2⟩
  have hur : u ≤ r := hu.2 fun _ ⟨x, _, hxy⟩ ↦ hxy ▸ x.2
  refine ⟨⟨u, hur⟩, fun x hxS ↦ hu.1 (mem_image_of_mem Subtype.val hxS),
    fun b hb ↦ hu.2 fun _ ⟨x, hxS, hxy⟩ ↦ hxy ▸ hb hxS⟩

/-- Every countable meet-continuous dcpo in which every nonempty upper-bounded subset has a
supremum has a sober Scott space (no least element assumed). -/
theorem bounded_complete_quasiSober {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    [Order.IsMeetContinuousDcpo P] [Countable P]
    (hbc : ∀ S : Set P, S.Nonempty → BddAbove S → ∃ u : P, IsLUB S u) :
    QuasiSober (WithScott P) := by
  classical
  let _ : Order.IsDirectedComplete (WithBot P) := isDirectedComplete_withBot P
  have hB_mc : Order.IsMeetContinuousDcpo (WithBot P) :=
    (isMeetContinuous_withBot_iff (P := P)).mp inferInstance
  have hB_lub : ∀ S : Set (WithBot P), BddAbove S → ∃ u : WithBot P, IsLUB S u := by
    intro S ⟨b, hb⟩
    cases b with
    | bot =>
      by_cases hSne : S.Nonempty
      · refine ⟨⊥, fun y hyS ↦ (le_antisymm (hb hyS) bot_le).le, fun _ _ ↦ bot_le⟩
      · exact ⟨⊥, fun y hyS ↦ absurd ⟨y, hyS⟩ hSne, fun _ _ ↦ bot_le⟩
    | coe b₀ =>
      let S₀ : Set P := (fun a : P ↦ (a : WithBot P)) ⁻¹' S
      by_cases hS₀ne : S₀.Nonempty
      · have hS₀bdd : BddAbove S₀ := ⟨b₀, fun a ha ↦ WithBot.coe_le_coe.mp (hb ha)⟩
        obtain ⟨u, hu⟩ := hbc S₀ hS₀ne hS₀bdd
        refine ⟨(u : WithBot P), fun x hxS ↦ ?_, fun c hc ↦ ?_⟩
        · cases x with
          | bot => exact bot_le
          | coe a => exact WithBot.coe_le_coe.mpr (hu.1 hxS)
        · cases c with
          | bot =>
            obtain ⟨a, ha⟩ := hS₀ne
            exact absurd (hc ha) (WithBot.not_coe_le_bot a)
          | coe c₀ =>
            exact WithBot.coe_le_coe.mpr (hu.2 fun a ha ↦ WithBot.coe_le_coe.mp (hc ha))
      · refine ⟨⊥, fun y hyS ↦ ?_, fun _ _ ↦ bot_le⟩
        cases y with
        | bot => exact le_rfl
        | coe a => exact absurd ⟨a, hyS⟩ hS₀ne
  let hB_inf : SemilatticeInf (WithBot P) :=
    { inf := fun x y ↦ (hB_lub {z : WithBot P | z ≤ x ∧ z ≤ y} ⟨x, fun _ h ↦ h.1⟩).choose
      inf_le_left := fun x y ↦
        (hB_lub {z : WithBot P | z ≤ x ∧ z ≤ y} ⟨x, fun _ h ↦ h.1⟩).choose_spec.2
          (fun _ h ↦ h.1)
      inf_le_right := fun x y ↦
        (hB_lub {z : WithBot P | z ≤ x ∧ z ≤ y} ⟨x, fun _ h ↦ h.1⟩).choose_spec.2
          (fun _ h ↦ h.2)
      le_inf := fun x y z hxy hxz ↦
        (hB_lub {w : WithBot P | w ≤ y ∧ w ≤ z} ⟨y, fun _ h ↦ h.1⟩).choose_spec.1 ⟨hxy, hxz⟩ }
  let hK_lub : ∀ S : Set (WithTop (WithBot P)), ∃ u : WithTop (WithBot P), IsLUB S u := fun S ↦ by
    let S_B : Set (WithBot P) := (fun x : WithBot P ↦ (x : WithTop (WithBot P))) ⁻¹' S
    by_cases htop : (⊤ : WithTop (WithBot P)) ∈ S
    · exact ⟨⊤, fun x _ ↦ le_top, fun b hb ↦ hb htop⟩
    · by_cases hbdd : BddAbove S_B
      · obtain ⟨u, hu⟩ := hB_lub S_B hbdd
        refine ⟨(u : WithTop (WithBot P)), fun x hxS ↦ ?_, fun b hb ↦ ?_⟩
        · cases x with
          | top => exact absurd hxS htop
          | coe x₀ => exact WithTop.coe_le_coe.mpr (hu.1 hxS)
        · cases b with
          | top => exact le_top
          | coe b₀ =>
            exact WithTop.coe_le_coe.mpr (hu.2 fun x₀ hxS₀ ↦ WithTop.coe_le_coe.mp (hb hxS₀))
      · refine ⟨⊤, fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
        cases b with
        | top => exact le_rfl
        | coe b₀ =>
          exfalso
          apply hbdd
          refine ⟨b₀, fun x₀ hxS₀ ↦ WithTop.coe_le_coe.mp (hb hxS₀)⟩
  let _ : SupSet (WithTop (WithBot P)) := ⟨fun S ↦ (hK_lub S).choose⟩
  let hK_cl : CompleteLattice (WithTop (WithBot P)) :=
    completeLatticeOfSup (WithTop (WithBot P)) fun S ↦ (hK_lub S).choose_spec
  let _ : SemilatticeInf (WithTop (WithBot P)) := WithTop.semilatticeInf
  have hK_mc : Order.IsMeetContinuousDcpo (WithTop (WithBot P)) := by
    refine isMeetContinuous_iff_isLUB_inf_image.mpr fun x D hDne hDdir u hDlub ↦ ?_
    by_cases htopD : (⊤ : WithTop (WithBot P)) ∈ D
    · have hu_top : u = ⊤ := le_antisymm le_top (hDlub.1 htopD)
      rw [hu_top, inf_top_eq]
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d, _, rfl⟩
        exact inf_le_left
      · exact hb ⟨⊤, htopD, inf_top_eq x⟩
    · let D₀ : Set (WithBot P) := (fun a : WithBot P ↦ (a : WithTop (WithBot P))) ⁻¹' D
      have hD₀ne : D₀.Nonempty := by
        obtain ⟨d, hdD⟩ := hDne
        cases d with
        | top => exact absurd hdD htopD
        | coe a => exact ⟨a, hdD⟩
      have hD₀dir : DirectedOn (· ≤ ·) D₀ := fun a ha b hb ↦ by
        obtain ⟨z, hzD, haz, hbz⟩ := hDdir (a : WithTop _) ha (b : WithTop _) hb
        cases z with
        | top => exact absurd hzD htopD
        | coe c => exact ⟨c, hzD, WithTop.coe_le_coe.mp haz, WithTop.coe_le_coe.mp hbz⟩
      obtain ⟨u₀, hu₀⟩ := Order.IsDirectedComplete.exists_isLUB hD₀ne hD₀dir
      have hu_eq : u = (u₀ : WithTop (WithBot P)) := by
        refine hDlub.unique ⟨fun d hdD ↦ ?_, fun b hb ↦ ?_⟩
        · cases d with
          | top => exact absurd hdD htopD
          | coe a => exact WithTop.coe_le_coe.mpr (hu₀.1 hdD)
        · cases b with
          | top => exact le_top
          | coe c =>
            exact WithTop.coe_le_coe.mpr (hu₀.2 fun a haD₀ ↦ WithTop.coe_le_coe.mp (hb haD₀))
      rw [hu_eq]
      cases x with
      | top =>
        simpa [top_inf_eq] using hu_eq ▸ hDlub
      | coe x₀ =>
        have hB_inf_lub := (isMeetContinuous_iff_isLUB_inf_image.mp hB_mc) x₀ hD₀ne hD₀dir hu₀
        refine ⟨?_, fun b hb ↦ ?_⟩
        · rintro _ ⟨d, hdD, rfl⟩
          cases d with
          | top => exact absurd hdD htopD
          | coe a =>
            change ((x₀ ⊓ a : WithBot P) : WithTop (WithBot P)) ≤ (x₀ ⊓ u₀ : WithBot P)
            exact WithTop.coe_le_coe.mpr (hB_inf_lub.1 ⟨a, hdD, rfl⟩)
        · cases b with
          | top => exact le_top
          | coe b₀ =>
            refine WithTop.coe_le_coe.mpr (hB_inf_lub.2 ?_)
            rintro _ ⟨a, haD₀, rfl⟩
            exact WithTop.coe_le_coe.mp (hb ⟨(a : WithTop _), haD₀, rfl⟩)
  let hK_dc : @Order.IsDirectedComplete (WithTop (WithBot P)) hK_cl.toPartialOrder.toPreorder :=
    @Order.instIsDirectedCompleteOfCompleteLattice (WithTop (WithBot P)) hK_cl
  have hK_mc' : @Order.IsMeetContinuousDcpo (WithTop (WithBot P)) hK_cl.toPartialOrder.toPreorder
      hK_dc := by
    convert hK_mc
  have hK_sober : @QuasiSober (WithScott (WithTop (WithBot P)))
      (@WithScott.instTopologicalSpace (WithTop (WithBot P)) hK_cl.toPartialOrder.toPreorder) :=
    @completeLattice_quasiSober (WithTop (WithBot P)) hK_cl hK_mc' inferInstance
  let S : Set (WithTop (WithBot P)) := range (fun x : WithBot P ↦ (x : WithTop (WithBot P)))
  have hS_closed : IsClosed[scott (WithTop (WithBot P)) univ] S := by
    let _ : TopologicalSpace (WithTop (WithBot P)) := scott (WithTop (WithBot P)) univ
    have _ : IsScott (WithTop (WithBot P)) univ := ⟨rfl⟩
    rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
    refine ⟨?_, ?_⟩
    · intro a b hab hb
      obtain ⟨x₀, rfl⟩ := hb
      cases b with
      | top => exact absurd hab (not_le_of_gt (WithTop.coe_lt_top x₀))
      | coe b₀ => exact ⟨b₀, rfl⟩
    · intro D hDS hDne hDdir u hu
      let D₀ : Set (WithBot P) := (fun x : WithBot P ↦ (x : WithTop (WithBot P))) ⁻¹' D
      have hD₀ne : D₀.Nonempty := by
        obtain ⟨d, hdD⟩ := hDne
        obtain ⟨d₀, rfl⟩ := hDS hdD
        exact ⟨d₀, hdD⟩
      have hD₀dir : DirectedOn (· ≤ ·) D₀ := fun a ha b hb ↦ by
        obtain ⟨z, hzD, haz, hbz⟩ := hDdir (a : WithTop _) ha (b : WithTop _) hb
        obtain ⟨c, rfl⟩ := hDS hzD
        exact ⟨c, hzD, WithTop.coe_le_coe.mp haz, WithTop.coe_le_coe.mp hbz⟩
      obtain ⟨u₀, hu₀⟩ := Order.IsDirectedComplete.exists_isLUB hD₀ne hD₀dir
      have hu₀_top : IsLUB D (u₀ : WithTop (WithBot P)) := by
        refine ⟨fun d hdD ↦ ?_, fun b hb ↦ ?_⟩
        · obtain ⟨a, rfl⟩ := hDS hdD
          exact WithTop.coe_le_coe.mpr (hu₀.1 hdD)
        · cases b with
          | top => exact le_top
          | coe b₀ =>
            exact WithTop.coe_le_coe.mpr (hu₀.2 fun a haD₀ ↦ WithTop.coe_le_coe.mp (hb haD₀))
      have hueq : u = (u₀ : WithTop (WithBot P)) := hu.unique hu₀_top
      exact ⟨u₀, hueq.symm⟩
  have hS_sober : QuasiSober (WithScott S) := by
    have hK_dc' : Order.IsDirectedComplete (WithTop (WithBot P)) := by
      convert hK_dc
    have hK_sober' : QuasiSober (WithScott (WithTop (WithBot P))) := by
      convert hK_sober
    exact @quasiSober_of_scott_isClosed (WithTop (WithBot P)) _ hK_dc' S hS_closed hK_sober'
  have hB_sober : QuasiSober (WithScott (WithBot P)) := by
    let e : WithBot P ≃o S :=
      { toFun := fun x ↦ ⟨(x : WithTop (WithBot P)), ⟨x, rfl⟩⟩
        invFun := fun y ↦ y.2.choose
        left_inv := fun x ↦
          WithTop.coe_injective (Exists.choose_spec (⟨x, rfl⟩ : (x : WithTop (WithBot P)) ∈ S))
        right_inv := fun y ↦ Subtype.ext (y.2.choose_spec)
        map_rel_iff' := fun {x y} ↦ WithTop.coe_le_coe }
    let homeo : WithScott (WithBot P) ≃ₜ WithScott S :=
      { toEquiv := WithScott.ofScott.trans (e.toEquiv.trans WithScott.toScott)
        continuous_toFun := continuous_iff_le_induced.mpr (scott_eq_induced_of_orderIso e).le
        continuous_invFun := continuous_iff_le_induced.mpr
          (scott_eq_induced_of_orderIso e.symm).le }
    exact @Topology.IsClosedEmbedding.quasiSober _ _ _ _ _ homeo.isClosedEmbedding hS_sober
  exact quasiSober_withBot_iff.mpr hB_sober

end Papers.arxiv_2609_21274
