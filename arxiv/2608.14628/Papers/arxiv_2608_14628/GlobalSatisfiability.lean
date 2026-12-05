module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14628.FunctionalRepresentation

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Global Satisfiability and Automatic Global Satisfiability of Contraction-Closed Families

This module formalizes global satisfiability (`\label{def:global_satisfiable}` and Definition 4.8)
from Section 4 (`L1169–1174`, `L1208–1210`) of Berrekkal, Ellis-Monaghan, Moody, and de Mulatier,
*A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte
polynomial* (`arXiv:2608.14628v1`), together with the structural theorem
`InteractionFamily.isGloballySatisfiable_of_contractionClosed` showing that every
contraction-closed interaction family over a nonempty finite spin set is automatically globally
satisfiable.

## Main declarations

- `HypergraphicalModel.IsGloballySatisfiable`, `HypergraphicalModel.isGloballySatisfiable_iff`,
  `HypergraphicalModel.IsGloballySatisfiable.countingFunc_pos`: global satisfiability for
  hypergraphical models and positivity of the counting function.
- `InteractionFamily.IsGloballySatisfiable`, `InteractionFamily.isGloballySatisfiable_iff`,
  `InteractionFamily.IsGloballySatisfiable.inducedModel`,
  `InteractionFamily.isGloballySatisfiable_iff_forall_loopless`: global satisfiability for
  interaction families and equivalence between Definitions 4.6 and 4.8 for finite spin sets.
- `InteractionFamily.evalMultiset_replicate`, `InteractionFamily.phi_zero_eq_one_of_isFuncRepr`,
  `InteractionFamily.isGloballySatisfiable_of_contractionClosed`: automatic global satisfiability
  of every contraction-closed interaction family over a nonempty finite spin set.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Global Satisfiability (`def:global_satisfiable`, `L1169–1174`, `L1208–1210`) -/

namespace HypergraphicalModel

/-- Definition 4.6 (`def:global_satisfiable`, model level): A hypergraphical model `M` is
*globally satisfiable* if some constant spin configuration `fun _ ↦ s₀` satisfies `M.phi e = 1`
for every active hyperedge `e ∈ H.edges`. -/
def IsGloballySatisfiable {V E S : Type*} {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) : Prop :=
  ∃ s₀ : S, ∀ e ∈ H.edges, M.phi e (fun _ ↦ s₀) = 1

/-- Characterization of `HypergraphicalModel.IsGloballySatisfiable`. -/
lemma isGloballySatisfiable_iff {V E S : Type*} {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) :
    M.IsGloballySatisfiable ↔ ∃ s₀ : S, ∀ e ∈ H.edges, M.phi e (fun _ ↦ s₀) = 1 :=
  Iff.rfl

/-- A globally satisfiable model has a positive counting function `M.countingFunc A` for every
`A : Finset E`. -/
lemma IsGloballySatisfiable.countingFunc_pos {V E S : Type*} [Finite S]
    {H : MultisetHypergraph V E} {M : HypergraphicalModel H S} (hgs : M.IsGloballySatisfiable)
    (A : Finset E) : 0 < M.countingFunc A := by
  classical
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨s₀, hs₀⟩ := hgs
  rw [HypergraphicalModel.countingFunc_def, Nat.card_pos_iff]
  exact ⟨⟨⟨fun _ ↦ s₀, fun e _ heH ↦ hs₀ e heH⟩⟩, inferInstance⟩

end HypergraphicalModel

namespace InteractionFamily

section GlobalSat

variable {S : Type*}

/-- Evaluating `I.evalMultiset` on `Multiset.replicate k s₀` recovers `I.phi k (fun _ ↦ s₀)`. -/
@[simp] lemma evalMultiset_replicate (I : InteractionFamily S) (k : ℕ) (s₀ : S) :
    I.evalMultiset (Multiset.replicate k s₀) = I.phi k (fun _ ↦ s₀) := by
  rw [← I.evalMultiset_ofFn (fun _ : Fin k ↦ s₀), List.ofFn_const, Multiset.coe_replicate]

/-- Definition 4.6 (`def:global_satisfiable`, family level): An interaction family `I` is
*globally satisfiable* if there exists `s₀ : S` with `I.phi k (fun _ ↦ s₀) = 1` for all `k : ℕ`.
-/
def IsGloballySatisfiable (I : InteractionFamily S) : Prop :=
  ∃ s₀ : S, ∀ k : ℕ, I.phi k (fun _ ↦ s₀) = 1

/-- Characterization of `InteractionFamily.IsGloballySatisfiable`. -/
lemma isGloballySatisfiable_iff (I : InteractionFamily S) :
    I.IsGloballySatisfiable ↔ ∃ s₀ : S, ∀ k : ℕ, I.phi k (fun _ ↦ s₀) = 1 :=
  Iff.rfl

/-- Every model `I.inducedModel H` induced by a globally satisfiable interaction family `I` is
globally satisfiable. -/
lemma IsGloballySatisfiable.inducedModel {V E : Type*} [DecidableEq E]
    {I : InteractionFamily S} (hgs : I.IsGloballySatisfiable) (H : MultisetHypergraph V E) :
    (I.inducedModel H).IsGloballySatisfiable := by
  obtain ⟨s₀, hs₀⟩ := hgs
  refine ⟨s₀, fun e he ↦ ?_⟩
  rw [I.inducedModel_phi_of_mem H he]
  have hrep : H.restrictState he (fun _ ↦ s₀) = Multiset.replicate (H.inc e).card s₀ := by
    rw [Multiset.eq_replicate]
    refine ⟨H.card_restrictState he _, fun x hx ↦ ?_⟩
    rw [MultisetHypergraph.restrictState_def, Multiset.mem_pmap] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl
  rw [hrep, I.evalMultiset_replicate, hs₀]

/-- Equivalence between `I.IsGloballySatisfiable` (Def. 4.6) and global satisfiability of all
induced loopless models (Def. 4.8) when the spin set `S` is finite. -/
theorem isGloballySatisfiable_iff_forall_loopless [Finite S] (I : InteractionFamily S) :
    I.IsGloballySatisfiable ↔
      ∀ H : MultisetHypergraph ℕ ℕ, H.IsLoopless → (I.inducedModel H).IsGloballySatisfiable := by
  classical
  have : Fintype S := Fintype.ofFinite S
  refine ⟨fun h H _ ↦ h.inducedModel H, fun hH ↦ ?_⟩
  rcases isEmpty_or_nonempty S with hE | _
  · let H₀ : MultisetHypergraph ℕ ℕ :=
      { verts := ∅
        edges := ∅
        inc := fun _ ↦ 0
        inc_subset_verts := fun _ he ↦ (Finset.notMem_empty _ he).elim
        inc_eq_zero_of_notMem := fun _ _ ↦ rfl }
    have hL₀ : H₀.IsLoopless :=
      (MultisetHypergraph.isLoopless_iff H₀).mpr fun _ he ↦ (Finset.notMem_empty _ he).elim
    obtain ⟨s₀, _⟩ := hH H₀ hL₀
    exact (hE.false s₀).elim
  · by_contra hnot
    dsimp only [IsGloballySatisfiable] at hnot
    push Not at hnot
    choose k hk using hnot
    let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    let M : ℕ := 1 + Finset.univ.sup k
    let edgeSet (i : Fin (Fintype.card S)) : Finset ℕ :=
      (Finset.range (k (eS i))).image (fun j ↦ i.1 * M + j)
    let allVerts : Finset ℕ := Finset.univ.biUnion edgeSet
    let H : MultisetHypergraph ℕ ℕ :=
      { verts := allVerts
        edges := Finset.univ.image (fun i : Fin (Fintype.card S) ↦ i.1)
        inc := fun e ↦
          if he : e < Fintype.card S then (edgeSet ⟨e, he⟩).val else 0
        inc_subset_verts := fun e he v hv ↦ by
          rw [Finset.mem_image] at he
          obtain ⟨i, _, rfl⟩ := he
          simp only [i.isLt, ↓reduceDIte, Finset.mem_val] at hv
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
        inc_eq_zero_of_notMem := fun e he ↦ by
          by_cases hlt : e < Fintype.card S
          · exact (he (Finset.mem_image.mpr ⟨⟨e, hlt⟩, Finset.mem_univ _, rfl⟩)).elim
          · exact dite_eq_right hlt }
    have hloopless : H.IsLoopless := by
      rw [MultisetHypergraph.isLoopless_iff]
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      simp only [H, i.isLt, ↓reduceDIte]
      exact (edgeSet i).nodup
    obtain ⟨s₀, hs₀⟩ := hH H hloopless
    let i₀ : Fin (Fintype.card S) := eS.symm s₀
    have hi₀ : i₀.1 ∈ H.edges :=
      Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
    have hsat := hs₀ i₀.1 hi₀
    rw [I.inducedModel_phi_of_mem H hi₀] at hsat
    have hinc_card : (H.inc i₀.1).card = k s₀ := by
      have hinj : Function.Injective (fun j ↦ i₀.1 * M + j) := fun a b h ↦ Nat.add_left_cancel h
      change (if h : i₀.1 < Fintype.card S then (edgeSet ⟨i₀.1, h⟩).val else 0).card = k s₀
      rw [dite_eq_left i₀.isLt, Finset.card_val, Finset.card_image_of_injective _ hinj,
        Finset.card_range]
      simp [i₀]
    have hrep : H.restrictState hi₀ (fun _ ↦ s₀) = Multiset.replicate (k s₀) s₀ := by
      rw [Multiset.eq_replicate]
      refine ⟨(H.card_restrictState hi₀ _).trans hinc_card, fun x hx ↦ ?_⟩
      rw [MultisetHypergraph.restrictState_def, Multiset.mem_pmap] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
    rw [hrep, I.evalMultiset_replicate] at hsat
    exact hk s₀ hsat

end GlobalSat

/-! ### 2. Automatic Global Satisfiability for Contraction-Closed Families -/

section ContractionClosedSat

/-- Any functionally representable interaction family satisfies `Φ^0 = 1`. -/
lemma phi_zero_eq_one_of_isFuncRepr {S : Type*} {I : InteractionFamily S} (hI : I.IsFuncRepr)
    (s : Fin 0 → S) : I.phi 0 s = 1 := by
  obtain ⟨_, _, hfd⟩ := (I.isFuncRepr_iff).mp hI
  obtain ⟨d₀⟩ := hfd 0
  exact (d₀.mem_iff s).mpr fun j ↦ Fin.elim0 j.1

private lemma multiset_map_const_eq_replicate {α β : Type*} (s : Finset α) (b : β) :
    s.val.map (fun _ ↦ b) = Multiset.replicate #s b := by
  rw [Multiset.eq_replicate]
  refine ⟨by simp, fun x hx ↦ ?_⟩
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx
  rfl

private lemma phi_const_eq_of_one_const {S : Type*} {I : InteractionFamily S}
    (hlb : I.IsLoopblind) (h1 : ∀ x : S, I.phi 1 (fun _ ↦ x) = 1) (k : ℕ) (x y : S)
    (h0 : I.phi 0 Fin.elim0 = 1) :
    I.phi k (fun _ ↦ x) = I.phi k (fun _ ↦ y) := by
  rw [I.isLoopblind_iff] at hlb
  by_contra hne
  let A : Multiset (Fin 1) := Multiset.replicate k (0 : Fin 1)
  have hnc : ¬ ∃ c : ℂ, ∀ s : Fin 1 → S, I.evalMultiset (A.map s) = c := by
    rintro ⟨c, hc⟩
    have hx := hc (fun _ ↦ x)
    have hy := hc (fun _ ↦ y)
    simp only [A, Multiset.map_replicate, I.evalMultiset_replicate] at hx hy
    exact hne (hx.trans hy.symm)
  obtain ⟨A', ⟨_, hA'⟩, _⟩ := hlb 1 Nat.zero_lt_one A hnc
  rcases Finset.eq_empty_or_nonempty A' with rfl | hneA'
  · apply hnc
    refine ⟨1, fun s ↦ ?_⟩
    rw [hA' s]
    simpa [I.evalMultiset_zero] using h0
  · obtain ⟨i, hi⟩ := hneA'
    have hA'eq : A' = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨(Fin.eq_zero i) ▸ hi, fun j _ ↦ Fin.eq_zero j⟩
    apply hnc
    refine ⟨1, fun s ↦ ?_⟩
    rw [hA' s, hA'eq, Finset.singleton_val, Multiset.map_singleton, ← Multiset.replicate_one,
      I.evalMultiset_replicate]
    have hs : (fun _ : Fin 1 ↦ s 0) = s := funext fun j ↦ by rw [Fin.eq_zero j]
    rw [← hs]
    exact h1 (s 0)

private lemma evalMultiset_univ_map {S : Type*} (I : InteractionFamily S) {m : ℕ}
    (f : Fin m → S) :
    I.evalMultiset ((Finset.univ : Finset (Fin m)).val.map f) = I.phi m f := by
  let b : Fin #(Finset.univ : Finset (Fin m)) ≃ (Finset.univ : Finset (Fin m)) :=
    (finCongr (Finset.card_fin m)).trans
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [I.evalMultiset_finset_equiv Finset.univ f b]
  have hcast : ∀ (n : ℕ) (hn : n = m) (g : Fin n → S),
      (∀ i : Fin n, g i = f (Fin.cast hn i)) → I.phi n g = I.phi m f := by
    rintro _ rfl g hg; congr 1; funext i; exact hg i
  exact hcast _ (Finset.card_fin m) _ fun i ↦ by
    dsimp only [b, Equiv.trans_apply, finCongr_apply]
    rfl

private lemma caseA_contractionClosed {S : Type*} [Finite S] [Nonempty S]
    {I : InteractionFamily S} (hI : I.IsContractionClosed)
    (hx : ∃ x : S, I.phi 1 (fun _ ↦ x) ≠ 1) :
    I.IsGloballySatisfiable := by
  classical
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨hfr, hcc⟩ := (I.isContractionClosed_iff).mp hI
  obtain ⟨hlb, hbool, hfd⟩ := (I.isFuncRepr_iff).mp hfr
  rw [I.isLoopblind_iff] at hlb
  rw [I.isBoolean_iff] at hbool
  obtain ⟨xBad, hxBad⟩ := hx
  obtain ⟨d₁⟩ := hfd 1
  have hlt1 : #d₁.indep < 1 := by
    have hsub : Nat.card (I.solutionSet 1) < Nat.card S := by
      have hinj : Function.Injective (fun s : I.solutionSet 1 ↦ s.1 0) := fun s₁ s₂ h ↦
        Subtype.ext (funext fun i ↦ (Fin.eq_zero i).symm ▸ h)
      have hmem : xBad ∉ Set.range (fun s : I.solutionSet 1 ↦ s.1 0) := by
        rintro ⟨s, hs⟩
        have hs' : s.1 = fun _ ↦ xBad := funext fun i ↦ (Fin.eq_zero i).symm ▸ hs
        exact hxBad (hs' ▸ ((I.mem_solutionSet 1 s.1).mp s.2))
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      let fSet : Finset S := Finset.univ.image (fun s : I.solutionSet 1 ↦ s.1 0)
      have hcard_eq : Fintype.card (I.solutionSet 1) = #fSet :=
        Finset.card_univ.symm.trans (Finset.card_image_of_injective Finset.univ hinj).symm
      rw [hcard_eq]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun hEq ↦ hmem (by
          have hmem' : xBad ∈ fSet := hEq.symm ▸ Finset.mem_univ xBad
          obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem'
          exact ⟨s, hs⟩)⟩)
    have hcard_sol := d₁.natCard_solutionSet
    rw [hcard_sol] at hsub
    have hpos : 0 < Nat.card S := Nat.card_pos
    by_contra hge
    have hle : Nat.card S ^ 1 ≤ Nat.card S ^ #d₁.indep :=
      Nat.pow_le_pow_right hpos (Nat.not_lt.mp hge)
    rw [pow_one] at hle
    omega
  have hind1 : d₁.indep = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt1)
  have h0dep : (0 : Fin 1) ∈ d₁.dep := d₁.mem_dep_of_notMem_indep (by simp [hind1])
  let s₀ : S := d₁.sigma (fun i ↦ (Finset.notMem_empty i.1 (hind1 ▸ i.2)).elim) ⟨0, h0dep⟩
  have hs₀1 : I.phi 1 (fun _ ↦ s₀) = 1 := by
    rw [d₁.mem_iff]
    intro j
    have hj0 : j = ⟨0, h0dep⟩ := Subtype.ext (Fin.eq_zero j.1)
    rw [hj0]
    dsimp only [s₀]
    congr 1
    funext i; exact (Finset.notMem_empty i.1 (hind1 ▸ i.2)).elim
  refine ⟨s₀, ?_⟩
  by_contra hbad
  push Not at hbad
  let m := Nat.find hbad
  have hm_spec : I.phi m (fun _ ↦ s₀) ≠ 1 := Nat.find_spec hbad
  have hm_lt : ∀ r < m, I.phi r (fun _ ↦ s₀) = 1 := fun r hr ↦ by
    by_contra hne
    exact Nat.find_min hbad hr hne
  have hm0 : m ≠ 0 := by
    intro hm; rw [hm] at hm_spec; exact hm_spec (phi_zero_eq_one_of_isFuncRepr hfr _)
  have hm1 : m ≠ 1 := by
    intro hm; rw [hm] at hm_spec; exact hm_spec hs₀1
  have hm_ge2 : 2 ≤ m := by omega
  have hm_zero : I.phi m (fun _ ↦ s₀) = 0 :=
    (hbool m (fun _ ↦ s₀)).resolve_right hm_spec
  obtain ⟨dm⟩ := hfd m
  by_cases hindm : dm.indep = ∅
  · have hm_pos : 0 < m := by omega
    let t := dm.extend (fun i ↦ (Finset.notMem_empty i.1 (hindm ▸ i.2)).elim)
    let j0 : Fin m := ⟨0, hm_pos⟩
    have hj0 : j0 ∈ dm.dep := dm.mem_dep_of_notMem_indep (by simp [hindm])
    have ht_const : t = fun _ ↦ t j0 := by
      funext i
      have hi : i ∈ dm.dep := dm.mem_dep_of_notMem_indep (by simp [hindm])
      change dm.extend _ i = dm.extend _ j0
      rw [dm.extend_of_mem_dep _ hi, dm.extend_of_mem_dep _ hj0]
      exact dm.sigma_const_dep _ ⟨i, hi⟩ ⟨j0, hj0⟩
    have ht1 : I.phi m (fun _ ↦ t j0) = 1 := by
      have h1 := dm.phi_extend_eq_one
        (fun i : dm.indep ↦ (Finset.notMem_empty i.1 (hindm ▸ i.2)).elim)
      change I.phi m t = 1 at h1
      rwa [ht_const] at h1
    let A : Multiset (Fin 1) := Multiset.replicate m (0 : Fin 1)
    have hnc : ¬ ∃ c : ℂ, ∀ u : Fin 1 → S, I.evalMultiset (A.map u) = c := by
      rintro ⟨c, hc⟩
      have ha := hc (fun _ ↦ s₀)
      have hb := hc (fun _ ↦ t j0)
      simp only [A, Multiset.map_replicate, I.evalMultiset_replicate] at ha hb
      rw [hm_zero] at ha
      rw [ht1] at hb
      exact zero_ne_one (ha.trans hb.symm)
    obtain ⟨A', ⟨_, hA'⟩, _⟩ := hlb 1 Nat.zero_lt_one A hnc
    rcases Finset.eq_empty_or_nonempty A' with rfl | hneA'
    · exact hnc ⟨1, fun u ↦ by
        rw [hA' u]
        simpa [I.evalMultiset_zero] using phi_zero_eq_one_of_isFuncRepr hfr Fin.elim0⟩
    · obtain ⟨i, hi⟩ := hneA'
      have hA'eq : A' = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨(Fin.eq_zero i) ▸ hi, fun j _ ↦ Fin.eq_zero j⟩
      have h0s := hA' (fun _ ↦ s₀)
      simp only [A, Multiset.map_replicate, I.evalMultiset_replicate, hm_zero, hA'eq,
        Finset.singleton_val, ← Multiset.replicate_one] at h0s
      rw [hs₀1] at h0s
      exact zero_ne_one h0s
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hindm
    let t := dm.extend (fun _ ↦ s₀)
    have hti₀ : t i₀ = s₀ := dm.extend_of_mem_indep _ hi₀
    let π : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ i₀
    let t' : Fin m → S := t ∘ π
    have ht'1 : I.phi m t' = 1 := by rw [I.symm m π t]; exact dm.phi_extend_eq_one _
    have ht'0 : t' ⟨0, by omega⟩ = s₀ := by
      simp only [t', Function.comp_apply, π, Equiv.swap_apply_left, hti₀]
    have hk1m : 1 ≤ m := by omega
    have h0cast : (⟨0, by omega⟩ : Fin m) ∈ d₁.depCast hk1m :=
      (d₁.mem_depCast hk1m _).mpr ⟨0, h0dep, rfl⟩
    let u0 : {j : Fin m // j ∉ d₁.depCast hk1m} → S := fun j ↦ t' j.1
    let uc : {j : Fin m // j ∉ d₁.depCast hk1m} → S := fun _ ↦ s₀
    have hext_u0 : d₁.extendSigma hk1m u0 = t' := by
      funext j
      by_cases hj : j ∈ d₁.depCast hk1m
      · obtain ⟨i, _, hij⟩ := (d₁.mem_depCast hk1m j).mp hj
        have hj0 : j = ⟨0, by omega⟩ := by rw [← hij, Fin.eq_zero i]; rfl
        rw [hj0, show (⟨0, by omega⟩ : Fin m) = Fin.castLE hk1m 0 from rfl,
          d₁.extendSigma_of_mem_dep hk1m u0 h0dep]
        have heq0 : d₁.sigma (fun x : d₁.indep ↦ u0 ⟨Fin.castLE hk1m x.1,
            d₁.castLE_indep_notMem_depCast hk1m x.2⟩) ⟨0, h0dep⟩ = s₀ := by
          dsimp only [s₀]
          congr 1
          funext x
          exact (Finset.notMem_empty x.1 (hind1 ▸ x.2)).elim
        rw [heq0]
        exact ht'0.symm
      · exact d₁.extendSigma_of_notMem hk1m u0 hj
    have hext_uc : d₁.extendSigma hk1m uc = fun _ ↦ s₀ := by
      funext j
      by_cases hj : j ∈ d₁.depCast hk1m
      · obtain ⟨i, _, hij⟩ := (d₁.mem_depCast hk1m j).mp hj
        have hj0 : j = ⟨0, by omega⟩ := by rw [← hij, Fin.eq_zero i]; rfl
        rw [hj0, show (⟨0, by omega⟩ : Fin m) = Fin.castLE hk1m 0 from rfl,
          d₁.extendSigma_of_mem_dep hk1m uc h0dep]
        dsimp only [s₀]
        congr 1
        funext x
        exact (Finset.notMem_empty x.1 (hind1 ▸ x.2)).elim
      · exact d₁.extendSigma_of_notMem hk1m uc hj
    rcases (I.isContractionClosedAt_iff d₁).mp (hcc 1 d₁) m hk1m Finset.univ with
        ⟨c, hc⟩ | ⟨A', hA', _⟩
    · have h1 := hc u0
      have h0 := hc uc
      rw [hext_u0, evalMultiset_univ_map, ht'1] at h1
      rw [hext_uc, multiset_map_const_eq_replicate, Finset.card_fin,
        I.evalMultiset_replicate, hm_zero] at h0
      exact zero_ne_one (h0.trans h1.symm)
    · have hc_eq := hA' uc
      rw [hext_uc, multiset_map_const_eq_replicate, Finset.card_fin,
        multiset_map_const_eq_replicate, I.evalMultiset_replicate, I.evalMultiset_replicate,
        hm_zero] at hc_eq
      have hlt_m : #A' < m := by
        have hle : #A' ≤ Fintype.card {j : Fin m // j ∉ d₁.depCast hk1m} :=
          Finset.card_le_univ A'
        have hlt_card : Fintype.card {j : Fin m // j ∉ d₁.depCast hk1m} < m := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
          have hpos : 0 < #(d₁.depCast hk1m) := Finset.card_pos.mpr ⟨⟨0, by omega⟩, h0cast⟩
          omega
        exact lt_of_le_of_lt hle hlt_card
      rw [hm_lt #A' hlt_m] at hc_eq
      exact zero_ne_one hc_eq

private lemma caseB_sigma_nonconst {S : Type*} [Nonempty S]
    {I : InteractionFamily S} {m : ℕ} (hm0 : ∀ x : S, I.phi m (fun _ ↦ x) = 0)
    (d : FuncDecomp I m) (k₀ : Fin m) (hk₀ : d.dep = {k₀}) (i₀ : Fin m) (hi₀ : i₀ ∈ d.indep) :
    ∃ (sI : d.indep → S) (a b : S),
      d.sigma (Function.update sI ⟨i₀, hi₀⟩ a) ⟨k₀, hk₀ ▸ Finset.mem_singleton_self _⟩ ≠
      d.sigma (Function.update sI ⟨i₀, hi₀⟩ b) ⟨k₀, hk₀ ▸ Finset.mem_singleton_self _⟩ := by
  classical
  let k₀' : d.dep := ⟨k₀, hk₀ ▸ Finset.mem_singleton_self _⟩
  let i₀' : d.indep := ⟨i₀, hi₀⟩
  by_contra hconst
  push Not at hconst
  have hsingle : ∀ (f : d.indep → S) (j : d.indep) (v : S),
      d.sigma (Function.update f j v) k₀' = d.sigma f k₀' := fun f j v ↦ by
    let π : Equiv.Perm d.indep := Equiv.swap j i₀'
    have hcomp : Function.update f j v ∘ π = Function.update (f ∘ π) i₀' v := by
      funext x
      by_cases hx : x = i₀'
      · subst hx; simp [π]
      · have hxne : π x ≠ j := fun h ↦ by
          have h' : x = π.symm j := (Equiv.eq_symm_apply π).mpr h
          have hsym : π.symm j = i₀' := by simp [π]
          exact hx (h'.trans hsym)
        simp [Function.update_of_ne hxne, Function.update_of_ne hx]
    have h1 := congrFun (d.sigma_perm_indep π (Function.update f j v)) k₀'
    have h2 := congrFun (d.sigma_perm_indep π f) k₀'
    have hupd : Function.update (f ∘ π) i₀' (f j) = f ∘ π := by
      funext x
      by_cases hx : x = i₀'
      · subst hx; simp [π]
      · simp [Function.update_of_ne hx]
    rw [hcomp] at h1
    rw [← h1, hconst (f ∘ π) v (f j), hupd, h2]
  have hdiff : ∀ (n : ℕ) (f₁ f₂ : d.indep → S),
      #(Finset.univ.filter fun j : d.indep ↦ f₁ j ≠ f₂ j) ≤ n →
      d.sigma f₁ k₀' = d.sigma f₂ k₀' := by
    intro n
    induction n with
    | zero =>
      intro f₁ f₂ hn
      have heq : f₁ = f₂ := funext fun j ↦ by
        by_contra hne
        have hpos : 0 < #(Finset.univ.filter fun x : d.indep ↦ f₁ x ≠ f₂ x) :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      rw [heq]
    | succ n ih =>
      intro f₁ f₂ hn
      by_cases heq : f₁ = f₂
      · rw [heq]
      · have hne : ∃ j : d.indep, f₁ j ≠ f₂ j := by
          by_contra hall; push Not at hall; exact heq (funext hall)
        obtain ⟨j, hj⟩ := hne
        let f₃ : d.indep → S := Function.update f₁ j (f₂ j)
        have hle3 : #(Finset.univ.filter fun x : d.indep ↦ f₃ x ≠ f₂ x) ≤ n := by
          let S₁ : Finset d.indep := Finset.univ.filter fun x : d.indep ↦ f₁ x ≠ f₂ x
          let S₃ : Finset d.indep := Finset.univ.filter fun x : d.indep ↦ f₃ x ≠ f₂ x
          have hsub : S₃ ⊆ S₁.erase j := fun x hx ↦ by
            rw [Finset.mem_filter] at hx
            rw [Finset.mem_erase, Finset.mem_filter]
            have hxj : x ≠ j := fun h ↦ hx.2 (by rw [h]; exact Function.update_self _ _ _)
            exact ⟨hxj, Finset.mem_univ _, by simpa [f₃, hxj] using hx.2⟩
          have hjS₁ : j ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hlt1 : #S₃ ≤ #(S₁.erase j) := Finset.card_le_card hsub
          have hlt2 : #(S₁.erase j) < #S₁ := Finset.card_erase_lt_of_mem hjS₁
          have hS₁ : #S₁ ≤ n + 1 := hn
          change #S₃ ≤ n
          omega
        exact (hsingle f₁ j (f₂ j)).symm.trans (ih f₃ f₂ hle3)
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let y₀ : S := d.sigma (fun _ ↦ x₀) k₀'
  have hy_eq : d.sigma (fun _ ↦ y₀) k₀' = y₀ :=
    hdiff (Fintype.card d.indep) (fun _ ↦ y₀) (fun _ ↦ x₀) (Finset.card_le_univ _)
  have hphi1 : I.phi m (fun _ ↦ y₀) = 1 := by
    rw [d.mem_iff]
    intro j
    have hjeq : j = k₀' := Subtype.ext (Finset.mem_singleton.mp (hk₀ ▸ j.2))
    rw [hjeq, hy_eq]
  exact one_ne_zero (hphi1.symm.trans (hm0 y₀))

private lemma caseB_dep_singleton {S : Type*} (hq : 1 < Nat.card S) {I : InteractionFamily S}
    {m : ℕ} (hm0 : ∀ x : S, I.phi m (fun _ ↦ x) = 0) (d : FuncDecomp I m)
    (hi₀ : d.indep.Nonempty) :
    ∃ k₀ : Fin m, d.dep = {k₀} := by
  obtain ⟨i₀, hi₀_mem⟩ := hi₀
  have hdep_ne : d.dep.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x₀⟩ := (Nat.card_pos_iff.mp (lt_trans zero_lt_one hq)).1
    have h1 : I.phi m (fun _ ↦ x₀) = 1 :=
      (d.mem_iff _).mpr fun j ↦ (Finset.notMem_empty j.1 (hemp ▸ j.2)).elim
    exact one_ne_zero (h1.symm.trans (hm0 x₀))
  obtain ⟨k₀, hk₀⟩ := hdep_ne
  refine ⟨k₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hk₀, fun j₂ hj₂ ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨x₀⟩ := (Nat.card_pos_iff.mp (lt_trans zero_lt_one hq)).1
  let t : Fin m → S := d.extend (fun _ ↦ x₀)
  let y₀ : S := d.sigma (fun _ ↦ x₀) ⟨k₀, hk₀⟩
  have htk : t k₀ = y₀ := d.extend_of_mem_dep (fun _ ↦ x₀) hk₀
  have htj : t j₂ = y₀ := (d.extend_of_mem_dep (fun _ ↦ x₀) hj₂).trans
    (d.sigma_const_dep (fun _ ↦ x₀) ⟨j₂, hj₂⟩ ⟨k₀, hk₀⟩)
  have hyx : y₀ ≠ x₀ := by
    intro hy
    have htconst : t = fun _ ↦ x₀ := by
      funext i
      by_cases hi : i ∈ d.indep
      · exact d.extend_of_mem_indep _ hi
      · have hid := d.mem_dep_of_notMem_indep hi
        exact (d.extend_of_mem_dep _ hid).trans
          ((d.sigma_const_dep _ ⟨i, hid⟩ ⟨k₀, hk₀⟩).trans hy)
    have ht1 : I.phi m t = 1 := d.phi_extend_eq_one (fun _ ↦ x₀)
    rw [htconst, hm0 x₀] at ht1
    exact zero_ne_one ht1
  let t' : Fin m → S := t ∘ Equiv.swap i₀ j₂
  have ht'1 : I.phi m t' = 1 := by
    rw [I.symm m _ t]
    exact d.phi_extend_eq_one _
  have hsame := (d.mem_iff t').mp ht'1
  have h1 := hsame ⟨k₀, hk₀⟩
  have h2 := hsame ⟨j₂, hj₂⟩
  have hconst_d : d.sigma (fun i : d.indep ↦ t' i.1) ⟨k₀, hk₀⟩ =
      d.sigma (fun i : d.indep ↦ t' i.1) ⟨j₂, hj₂⟩ := d.sigma_const_dep _ _ _
  have htk' : t' k₀ = y₀ := by
    have hkne1 : k₀ ≠ i₀ := fun h ↦ d.notMem_dep_of_mem_indep hi₀_mem (h ▸ hk₀)
    have hkne2 : k₀ ≠ j₂ := fun h ↦ hne h.symm
    simp [t', Equiv.swap_apply_of_ne_of_ne hkne1 hkne2, htk]
  have hti₀ : t i₀ = x₀ := d.extend_of_mem_indep _ hi₀_mem
  have htj' : t' j₂ = x₀ := by
    simp [t', Equiv.swap_apply_right, hti₀]
  exact hyx (htk'.symm.trans (h1.trans (hconst_d.trans (h2.symm.trans htj'))))

private lemma caseB_two_eq_one_iff {S : Type*} [Finite S] (hq : 1 < Nat.card S)
    {I : InteractionFamily S} (hI : I.IsContractionClosed)
    {m : ℕ} (_hm2 : 2 ≤ m) (hm0 : ∀ x : S, I.phi m (fun _ ↦ x) = 0)
    (_hm_lt : ∀ r < m, ∀ x : S, I.phi r (fun _ ↦ x) = 1) :
    (∀ a : S, I.phi 2 ![a, a] = 1) ∧ (∃ a b : S, I.phi 2 ![a, b] = 0) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Nonempty S := (Nat.card_pos_iff.mp (lt_trans zero_lt_one hq)).1
  obtain ⟨hfr, hcc⟩ := (I.isContractionClosed_iff).mp hI
  obtain ⟨_, hbool, hfd⟩ := (I.isFuncRepr_iff).mp hfr
  obtain ⟨d⟩ := hfd m
  have hind_ne : d.indep.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hm_pos : 0 < m := by omega
    let t := d.extend (fun i ↦ (Finset.notMem_empty i.1 (hemp ▸ i.2)).elim)
    let j0 : Fin m := ⟨0, hm_pos⟩
    have hj0 : j0 ∈ d.dep := d.mem_dep_of_notMem_indep (by simp [hemp])
    have ht_const : t = fun _ ↦ t j0 := by
      funext i
      have hi : i ∈ d.dep := d.mem_dep_of_notMem_indep (by simp [hemp])
      change d.extend _ i = d.extend _ j0
      rw [d.extend_of_mem_dep _ hi, d.extend_of_mem_dep _ hj0]
      exact d.sigma_const_dep _ ⟨i, hi⟩ ⟨j0, hj0⟩
    have ht1 : I.phi m t = 1 :=
      d.phi_extend_eq_one (fun i ↦ (Finset.notMem_empty i.1 (hemp ▸ i.2)).elim)
    rw [ht_const, hm0 (t j0)] at ht1
    exact zero_ne_one ht1
  obtain ⟨k₀, hk₀⟩ := caseB_dep_singleton hq hm0 d hind_ne
  obtain ⟨i₀, hi₀⟩ := hind_ne
  have hi₀k₀ : i₀ ≠ k₀ := fun h ↦
    d.notMem_dep_of_mem_indep hi₀ (hk₀ ▸ h ▸ Finset.mem_singleton_self _)
  let hk : m ≤ m + 1 := Nat.le_succ m
  have hdep_eq : d.depCast hk = {k₀.castSucc} := by
    ext j
    simp only [FuncDecomp.mem_depCast, hk₀, Finset.mem_singleton]
    exact ⟨fun ⟨_, hi, hj⟩ ↦ Fin.ext (by simp [← hj, hi]),
      fun hj ↦ ⟨k₀, rfl, Fin.ext (by simp [hj])⟩⟩
  have hi₀_not : i₀.castSucc ∉ d.depCast hk := by
    rw [hdep_eq, Finset.mem_singleton]
    exact fun h ↦ hi₀k₀ (Fin.castSucc_inj.mp h)
  have hlast_not : Fin.last m ∉ d.depCast hk := by
    rw [hdep_eq, Finset.mem_singleton]
    exact (Fin.castSucc_ne_last k₀).symm
  let i₀' : {j : Fin (m + 1) // j ∉ d.depCast hk} := ⟨i₀.castSucc, hi₀_not⟩
  let last' : {j : Fin (m + 1) // j ∉ d.depCast hk} := ⟨Fin.last m, hlast_not⟩
  have hi₀_last : i₀' ≠ last' := fun h ↦
    Fin.castSucc_ne_last i₀ (congrArg Subtype.val h)
  let A : Finset (Fin (m + 1)) := insert (Fin.last m) ((Finset.univ.erase i₀).map Fin.castSuccEmb)
  have hA_card : #A = m := by
    have hnot : Fin.last m ∉ (Finset.univ.erase i₀).map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun x _ ↦ Fin.castSucc_ne_last x
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hA_eval_iff : ∀ u : {j : Fin (m + 1) // j ∉ d.depCast hk} → S,
      I.evalMultiset (A.val.map (d.extendSigma hk u)) = 1 ↔
        d.sigma (fun x : d.indep ↦ u ⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩)
            ⟨k₀, hk₀ ▸ Finset.mem_singleton_self _⟩ =
          d.sigma (fun x : d.indep ↦
              if x.1 = i₀ then u last' else u ⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩)
            ⟨k₀, hk₀ ▸ Finset.mem_singleton_self _⟩ := by
    intro u
    let bA : Fin m ≃ A :=
      { toFun := fun j ↦
          if hj : j = i₀ then
            ⟨Fin.last m, Finset.mem_insert_self _ _⟩
          else
            ⟨j.castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, by simp⟩)⟩
        invFun := fun a ↦
          if ha : a.1 = Fin.last m then i₀
          else ⟨a.1.1, by
            have ha' := a.2
            dsimp only [A] at ha'
            rw [Finset.mem_insert] at ha'
            rcases ha' with h | h
            · exact (ha h).elim
            · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
              rw [← hj]
              exact j.isLt⟩
        left_inv := fun j ↦ by
          by_cases hj : j = i₀
          · simp [hj]
          · simp [hj, Fin.castSucc_ne_last j]
        right_inv := fun a ↦ by
          by_cases ha : a.1 = Fin.last m
          · ext; simp [ha]
          · have ha' := a.2
            dsimp only [A] at ha'
            rw [Finset.mem_insert] at ha'
            rcases ha' with h | h
            · exact (ha h).elim
            · obtain ⟨j, hj, hja⟩ := Finset.mem_map.mp h
              have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
              have hval : (⟨a.1.1, by rw [← hja]; exact j.isLt⟩ : Fin m) = j := by
                ext; simp [← hja]
              simp only [ha, ↓reduceDIte, hval, hne]
              exact Subtype.ext hja }
    let bA' : Fin #A ≃ A := (finCongr hA_card).trans bA
    rw [I.evalMultiset_finset_equiv A (d.extendSigma hk u) bA']
    let v : Fin m → S := fun j ↦ d.extendSigma hk u (bA j).1
    have hphi_eq : I.phi #A (fun i ↦ d.extendSigma hk u (bA' i).1) = I.phi m v := by
      have hcast : ∀ (n : ℕ) (hn : n = m) (f : Fin n → S),
          (∀ i : Fin n, f i = v (Fin.cast hn i)) → I.phi n f = I.phi m v := by
        rintro _ rfl f hf; congr 1; funext i; exact hf i
      exact hcast _ hA_card _ fun _ ↦ rfl
    rw [hphi_eq, d.mem_iff]
    have hbA : ∀ j : Fin m, (bA j).1 = if j = i₀ then Fin.last m else j.castSucc := fun j ↦ by
      dsimp only [bA, Equiv.coe_fn_mk]; split_ifs <;> rfl
    have hvk₀ : v k₀ =
        d.sigma (fun x : d.indep ↦ u ⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩)
          ⟨k₀, hk₀ ▸ Finset.mem_singleton_self _⟩ := by
      dsimp only [v]
      rw [hbA k₀, ite_eq_right hi₀k₀.symm]
      exact d.extendSigma_of_mem_dep hk u (hk₀ ▸ Finset.mem_singleton_self _)
    have hvind : (fun x : d.indep ↦ v x.1) = fun x : d.indep ↦
        if x.1 = i₀ then u last' else u ⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩ := by
      funext x
      dsimp only [v]
      by_cases hx : x.1 = i₀
      · rw [hbA x.1, ite_eq_left hx, ite_eq_left hx]
        exact d.extendSigma_of_notMem hk u hlast_not
      · rw [hbA x.1, ite_eq_right hx, ite_eq_right hx]
        exact d.extendSigma_of_mem_indep hk u x.2
    rw [hvind]
    constructor
    · intro h
      have h' := h ⟨k₀, hk₀ ▸ Finset.mem_singleton_self _⟩
      rwa [hvk₀] at h'
    · intro h j
      have hjeq : j = ⟨k₀, hk₀ ▸ Finset.mem_singleton_self _⟩ :=
        Subtype.ext (Finset.mem_singleton.mp (hk₀ ▸ j.2))
      rw [hjeq, hvk₀, h]
  have hdiag : ∀ u : {j : Fin (m + 1) // j ∉ d.depCast hk} → S,
      u i₀' = u last' → I.evalMultiset (A.val.map (d.extendSigma hk u)) = 1 := fun u heq ↦ by
    rw [hA_eval_iff u]
    congr 1
    funext x
    by_cases hx : x.1 = i₀
    · rw [ite_eq_left hx, ← heq]
      congr 1; exact Subtype.ext (congrArg Fin.castSucc hx)
    · exact (ite_eq_right hx).symm
  obtain ⟨sI₀, a₀, b₀, hne_sig⟩ := caseB_sigma_nonconst hm0 d k₀ hk₀ i₀ hi₀
  let uBad : {j : Fin (m + 1) // j ∉ d.depCast hk} → S := fun j ↦
    if hj : j = last' then b₀
    else sI₀ ⟨⟨j.1.1, by
      have hjne : j.1 ≠ Fin.last m := fun h ↦ hj (Subtype.ext h)
      exact Fin.lt_last_iff_ne_last.mpr hjne⟩, by
      have hjnot : j.1 ≠ k₀.castSucc := fun heq ↦
        j.2 (Eq.mp (congrArg (j.1 ∈ ·) hdep_eq.symm) (Finset.mem_singleton.mpr heq))
      exact d.mem_indep_of_notMem_dep (by
        rw [hk₀, Finset.mem_singleton]
        intro heq
        exact hjnot (Fin.ext ((congrArg Fin.val heq).trans (Fin.val_castSucc k₀).symm)))⟩
  let uBad' : {j : Fin (m + 1) // j ∉ d.depCast hk} → S :=
    Function.update uBad i₀' a₀
  have huBad'_i₀ : uBad' i₀' = a₀ := Function.update_self _ _ _
  have huBad'_last : uBad' last' = b₀ := by
    dsimp only [uBad']
    rw [Function.update_of_ne hi₀_last.symm]
    exact dite_eq_left rfl
  have huBad'_other : ∀ (x : d.indep),
      uBad' ⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩ =
        Function.update sI₀ ⟨i₀, hi₀⟩ a₀ x := fun x ↦ by
    by_cases hx : x.1 = i₀
    · have hxsub : (⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩ :
          {j : Fin (m + 1) // j ∉ d.depCast hk}) = i₀' := Subtype.ext (congrArg Fin.castSucc hx)
      have hxsub' : x = ⟨i₀, hi₀⟩ := Subtype.ext hx
      rw [hxsub, hxsub', huBad'_i₀, Function.update_self]
    · have hne_i : (⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩ :
          {j : Fin (m + 1) // j ∉ d.depCast hk}) ≠ i₀' :=
        fun h ↦ hx (Fin.castSucc_inj.mp (congrArg Subtype.val h))
      have hne_l : (⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩ :
          {j : Fin (m + 1) // j ∉ d.depCast hk}) ≠ last' :=
        fun h ↦ Fin.castSucc_ne_last x.1 (congrArg Subtype.val h)
      have hxeq : x ≠ ⟨i₀, hi₀⟩ := fun h ↦ hx (congrArg Subtype.val h)
      dsimp only [uBad', uBad]
      rw [Function.update_of_ne hne_i, Function.update_of_ne hxeq, dite_eq_right hne_l]
      congr 1
  have huBad'_zero : I.evalMultiset (A.val.map (d.extendSigma hk uBad')) = 0 := by
    have hnot1 : I.evalMultiset (A.val.map (d.extendSigma hk uBad')) ≠ 1 := by
      rw [ne_eq, hA_eval_iff uBad']
      have h1 : (fun x : d.indep ↦ uBad' ⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩) =
          Function.update sI₀ ⟨i₀, hi₀⟩ a₀ := funext huBad'_other
      have h2 : (fun x : d.indep ↦
          if x.1 = i₀ then uBad' last'
          else uBad' ⟨x.1.castSucc, d.castLE_indep_notMem_depCast hk x.2⟩) =
            Function.update sI₀ ⟨i₀, hi₀⟩ b₀ := by
        funext x
        by_cases hx : x.1 = i₀
        · rw [ite_eq_left hx, huBad'_last, show x = ⟨i₀, hi₀⟩ from Subtype.ext hx,
            Function.update_self]
        · rw [ite_eq_right hx, huBad'_other x]
          have hxeq : x ≠ ⟨i₀, hi₀⟩ := fun h ↦ hx (congrArg Subtype.val h)
          rw [Function.update_of_ne hxeq, Function.update_of_ne hxeq]
      rw [h1, h2]
      exact hne_sig
    exact (hbool.evalMultiset_mem _).resolve_right hnot1
  have hnc : ¬ ∃ c : ℂ, ∀ u : {j : Fin (m + 1) // j ∉ d.depCast hk} → S,
      I.evalMultiset (A.val.map (d.extendSigma hk u)) = c := by
    rintro ⟨c, hc⟩
    have h0 := hc uBad'
    have h1 := hc (fun _ ↦ a₀)
    rw [huBad'_zero] at h0
    rw [hdiag _ rfl] at h1
    exact zero_ne_one (h0.trans h1.symm)
  rcases (I.isContractionClosedAt_iff d).mp (hcc m d) (m + 1) hk A with
      hconst | ⟨A', hA', _⟩
  · exact (hnc hconst).elim
  · have hi₀_mem : i₀' ∈ A' := by
      by_contra hnot
      let u1 := Function.update uBad' i₀' b₀
      have heq_on : A'.val.map u1 = A'.val.map uBad' :=
        Multiset.map_congr rfl fun j hj ↦ by
          have hne : j ≠ i₀' := fun h ↦ hnot (Finset.mem_val.mp (h ▸ hj))
          simp only [u1, Function.update_of_ne hne]
      have hev1 : I.evalMultiset (A.val.map (d.extendSigma hk u1)) = 1 := by
        refine hdiag u1 ?_
        simp only [u1, Function.update_self, Function.update_of_ne hi₀_last.symm, huBad'_last]
      have h1 := hA' u1
      have h0 := hA' uBad'
      rw [hev1, heq_on, ← h0, huBad'_zero] at h1
      exact one_ne_zero h1
    have hlast_mem : last' ∈ A' := by
      by_contra hnot
      let u1 := Function.update uBad' last' a₀
      have heq_on : A'.val.map u1 = A'.val.map uBad' :=
        Multiset.map_congr rfl fun j hj ↦ by
          have hne : j ≠ last' := fun h ↦ hnot (Finset.mem_val.mp (h ▸ hj))
          simp only [u1, Function.update_of_ne hne]
      have hev1 : I.evalMultiset (A.val.map (d.extendSigma hk u1)) = 1 := by
        refine hdiag u1 ?_
        simp only [u1, Function.update_of_ne hi₀_last, huBad'_i₀, Function.update_self]
      have h1 := hA' u1
      have h0 := hA' uBad'
      rw [hev1, heq_on, ← h0, huBad'_zero] at h1
      exact one_ne_zero h1
    have hA'_no_other : ∀ j₀ ∈ A', j₀ = i₀' ∨ j₀ = last' := by
      intro j₀ hj₀
      by_contra hother
      push Not at hother
      obtain ⟨hj0i, hj0l⟩ := hother
      let bA' : Fin #A' ≃ A' := (Finset.equivFin A').symm
      let iA : Fin #A' := bA'.symm ⟨i₀', hi₀_mem⟩
      let lA : Fin #A' := bA'.symm ⟨last', hlast_mem⟩
      let jA : Fin #A' := bA'.symm ⟨j₀, hj₀⟩
      have hji : jA ≠ iA := fun h ↦ hj0i (congrArg Subtype.val (bA'.symm.injective h))
      have hjl : jA ≠ lA := fun h ↦ hj0l (congrArg Subtype.val (bA'.symm.injective h))
      have hil : iA ≠ lA := fun h ↦ hi₀_last (congrArg Subtype.val (bA'.symm.injective h))
      obtain ⟨dA⟩ := hfd #A'
      have heval_A' : ∀ f : Fin #A' → S,
          I.phi #A' f = I.evalMultiset (A'.val.map fun x ↦
            if hx : x ∈ A' then f (bA'.symm ⟨x, hx⟩) else a₀) := fun f ↦ by
        let u : {j : Fin (m + 1) // j ∉ d.depCast hk} → S :=
          fun x ↦ if hx : x ∈ A' then f (bA'.symm ⟨x, hx⟩) else a₀
        rw [I.evalMultiset_finset_equiv A' u bA']
        congr 1
        funext i
        simp [u, (bA' i).2]
      have heq_one_of_il : ∀ f : Fin #A' → S, f iA = f lA → I.phi #A' f = 1 := fun f hf ↦ by
        rw [heval_A' f, ← hA' _]
        refine hdiag _ ?_
        simp only [hi₀_mem, hlast_mem, ↓reduceDIte]
        exact hf
      have hex_ne : ∃ w : S, w ≠ a₀ := by
        by_contra hall
        push Not at hall
        have hsub : Subsingleton S := ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
        have h1 : Nat.card S = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨a₀⟩⟩
        omega
      obtain ⟨w₀, hw₀⟩ := hex_ne
      have hother_indep : ∀ kA : Fin #A', kA ≠ iA → kA ≠ lA → kA ∈ dA.indep := by
        intro kA hki hkl
        by_contra hnot_ind
        have hk_dep := dA.mem_dep_of_notMem_indep hnot_ind
        let f1 : Fin #A' → S := fun _ ↦ a₀
        let f2 : Fin #A' → S := fun t ↦ if t = kA then w₀ else a₀
        have hf1 : I.phi #A' f1 = 1 := heq_one_of_il f1 rfl
        have hf2 : I.phi #A' f2 = 1 := heq_one_of_il f2 (by simp [f2, hki.symm, hkl.symm])
        have h1d := (dA.mem_iff f1).mp hf1 ⟨kA, hk_dep⟩
        have h2d := (dA.mem_iff f2).mp hf2 ⟨kA, hk_dep⟩
        have hind_eq : (fun x : dA.indep ↦ f1 x.1) = fun x : dA.indep ↦ f2 x.1 := by
          funext x
          have hxk : x.1 ≠ kA := fun h ↦ dA.notMem_dep_of_mem_indep x.2 (h ▸ hk_dep)
          simp [f1, f2, hxk]
        rw [hind_eq] at h1d
        simp only [f2, ↓reduceIte] at h2d
        exact hw₀ (h1d.trans h2d.symm).symm
      have hdep_sub : dA.dep ⊆ {iA, lA} := by
        intro kA hkA
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact dA.notMem_dep_of_mem_indep (hother_indep kA hnot.1 hnot.2) hkA
      have hdep_ne : dA.dep.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        let f0 : Fin #A' → S := fun i ↦ uBad' (bA' i)
        have hf01 : I.phi #A' f0 = 1 :=
          (dA.mem_iff f0).mpr fun x ↦ (Finset.notMem_empty x.1 (hemp ▸ x.2)).elim
        have h0eq : I.evalMultiset (A'.val.map uBad') = 1 := by
          rw [I.evalMultiset_finset_equiv A' uBad' bA']
          exact hf01
        have h0 := hA' uBad'
        rw [huBad'_zero, h0eq] at h0
        exact zero_ne_one h0
      have hnot_both : ¬ (iA ∈ dA.dep ∧ lA ∈ dA.dep) := by
        rintro ⟨hi_d, hl_d⟩
        let f1 : Fin #A' → S := fun _ ↦ a₀
        let f2 : Fin #A' → S := fun t ↦ if t = iA ∨ t = lA then w₀ else a₀
        have hf1 : I.phi #A' f1 = 1 := heq_one_of_il f1 rfl
        have hf2 : I.phi #A' f2 = 1 := heq_one_of_il f2 (by simp [f2])
        have h1d := (dA.mem_iff f1).mp hf1 ⟨iA, hi_d⟩
        have h2d := (dA.mem_iff f2).mp hf2 ⟨iA, hi_d⟩
        have hind_eq : (fun x : dA.indep ↦ f1 x.1) = fun x : dA.indep ↦ f2 x.1 := by
          funext x
          have hxi : x.1 ≠ iA := fun h ↦ dA.notMem_dep_of_mem_indep x.2 (h ▸ hi_d)
          have hxl : x.1 ≠ lA := fun h ↦ dA.notMem_dep_of_mem_indep x.2 (h ▸ hl_d)
          simp [f1, f2, hxi, hxl]
        rw [hind_eq] at h1d
        simp only [f2, true_or, ↓reduceIte] at h2d
        exact hw₀ (h1d.trans h2d.symm).symm
      let t₁ : Fin #A' → S := fun i ↦ if i = jA then w₀ else a₀
      let t₃ : Fin #A' → S := fun i ↦ if i = iA ∨ i = lA then w₀ else a₀
      have ht₁ : I.phi #A' t₁ = 1 := heq_one_of_il t₁ (by simp [t₁, hji.symm, hjl.symm])
      have ht₃ : I.phi #A' t₃ = 1 := heq_one_of_il t₃ (by simp [t₃])
      have hj_ind : jA ∈ dA.indep := hother_indep jA hji hjl
      by_cases hi_d : iA ∈ dA.dep
      · have hl_ind : lA ∈ dA.indep :=
          dA.mem_indep_of_notMem_dep fun hl_d ↦ hnot_both ⟨hi_d, hl_d⟩
        let π : Equiv.Perm dA.indep := Equiv.swap ⟨lA, hl_ind⟩ ⟨jA, hj_ind⟩
        have hperm := congrFun (dA.sigma_perm_indep π fun x ↦ t₁ x.1) ⟨iA, hi_d⟩
        have hcomp : (fun x : dA.indep ↦ t₁ (π x).1) = fun x : dA.indep ↦ t₃ x.1 := by
          funext x
          by_cases hxl : x = ⟨lA, hl_ind⟩
          · rw [hxl, Equiv.swap_apply_left]; simp [t₁, t₃]
          · by_cases hxj : x = ⟨jA, hj_ind⟩
            · rw [hxj, Equiv.swap_apply_right]; simp [t₁, t₃, hjl, hjl.symm, hji]
            · have hfix : π x = x := Equiv.swap_apply_of_ne_of_ne hxl hxj
              have hne_j : x.1 ≠ jA := fun h ↦ hxj (Subtype.ext h)
              have hne_l : x.1 ≠ lA := fun h ↦ hxl (Subtype.ext h)
              have hne_i : x.1 ≠ iA := fun h ↦ dA.notMem_dep_of_mem_indep x.2 (h ▸ hi_d)
              rw [hfix]; simp [t₁, t₃, hne_j, hne_l, hne_i]
        have hd1 := (dA.mem_iff t₁).mp ht₁ ⟨iA, hi_d⟩
        have hd3 := (dA.mem_iff t₃).mp ht₃ ⟨iA, hi_d⟩
        have hi1 : t₁ iA = a₀ := by simp [t₁, hji.symm]
        have hi3 : t₃ iA = w₀ := by simp [t₃]
        dsimp only [Function.comp_def] at hperm
        rw [hcomp] at hperm
        exact hw₀ ((hi3.symm.trans (hd3.trans (hperm.trans hd1.symm))).trans hi1)
      · have hi_ind : iA ∈ dA.indep := dA.mem_indep_of_notMem_dep hi_d
        obtain ⟨kA, hkA⟩ := hdep_ne
        have hkA_eq : kA = lA := by
          rcases Finset.mem_insert.mp (hdep_sub hkA) with rfl | hmem
          · exact (hi_d hkA).elim
          · exact Finset.mem_singleton.mp hmem
        have hl_d : lA ∈ dA.dep := hkA_eq ▸ hkA
        let π : Equiv.Perm dA.indep := Equiv.swap ⟨iA, hi_ind⟩ ⟨jA, hj_ind⟩
        have hperm := congrFun (dA.sigma_perm_indep π fun x ↦ t₁ x.1) ⟨lA, hl_d⟩
        have hcomp : (fun x : dA.indep ↦ t₁ (π x).1) = fun x : dA.indep ↦ t₃ x.1 := by
          funext x
          by_cases hxi : x = ⟨iA, hi_ind⟩
          · rw [hxi, Equiv.swap_apply_left]; simp [t₁, t₃]
          · by_cases hxj : x = ⟨jA, hj_ind⟩
            · rw [hxj, Equiv.swap_apply_right]; simp [t₁, t₃, hji, hji.symm, hjl]
            · have hfix : π x = x := Equiv.swap_apply_of_ne_of_ne hxi hxj
              have hne_j : x.1 ≠ jA := fun h ↦ hxj (Subtype.ext h)
              have hne_i : x.1 ≠ iA := fun h ↦ hxi (Subtype.ext h)
              have hne_l : x.1 ≠ lA := fun h ↦ dA.notMem_dep_of_mem_indep x.2 (h ▸ hl_d)
              rw [hfix]; simp [t₁, t₃, hne_j, hne_l, hne_i]
        have hd1 := (dA.mem_iff t₁).mp ht₁ ⟨lA, hl_d⟩
        have hd3 := (dA.mem_iff t₃).mp ht₃ ⟨lA, hl_d⟩
        have hl1 : t₁ lA = a₀ := by simp [t₁, hjl.symm]
        have hl3 : t₃ lA = w₀ := by simp [t₃]
        dsimp only [Function.comp_def] at hperm
        rw [hcomp] at hperm
        exact hw₀ ((hl3.symm.trans (hd3.trans (hperm.trans hd1.symm))).trans hl1)
    have hA'_eq : A' = {i₀', last'} := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hA'_no_other j, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    have hphi2_eval : ∀ x y : S, I.phi 2 ![x, y] =
        I.evalMultiset (A'.val.map fun j ↦ if j = i₀' then x else y) := fun x y ↦ by
      rw [hA'_eq, Finset.insert_val_of_notMem (by simp [hi₀_last]), Finset.singleton_val,
        Multiset.map_cons, Multiset.map_singleton]
      simp only [↓reduceIte, hi₀_last.symm]
      have hlist : (x ::ₘ ({y} : Multiset S)) = (List.ofFn ![x, y] : Multiset S) := by
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl
      rw [hlist, I.evalMultiset_ofFn]
    refine ⟨fun a ↦ ?_, ⟨uBad' i₀', uBad' last', ?_⟩⟩
    · rw [hphi2_eval]
      have hu : (fun j : {j : Fin (m + 1) // j ∉ d.depCast hk} ↦
          if j = i₀' then a else a) = fun _ ↦ a := by funext _; split_ifs <;> rfl
      rw [hu, ← hA' _]
      exact hdiag _ rfl
    · rw [hphi2_eval]
      have heq_map : A'.val.map (fun j ↦ if j = i₀' then uBad' i₀' else uBad' last') =
          A'.val.map uBad' := by
        refine Multiset.map_congr rfl fun j hj ↦ ?_
        rcases hA'_no_other j hj with rfl | rfl
        · simp
        · simp [hi₀_last.symm]
      rw [heq_map, ← hA' uBad', huBad'_zero]

private lemma caseB_contractionClosed {S : Type*} [Finite S] [Nonempty S] (hq : 1 < Nat.card S)
    {I : InteractionFamily S} (hI : I.IsContractionClosed)
    (h1 : ∀ x : S, I.phi 1 (fun _ ↦ x) = 1) :
    I.IsGloballySatisfiable := by
  classical
  obtain ⟨hfr, hcc⟩ := (I.isContractionClosed_iff).mp hI
  obtain ⟨hlb, hbool, hfd⟩ := (I.isFuncRepr_iff).mp hfr
  have hconst : ∀ (k : ℕ) (x y : S), I.phi k (fun _ ↦ x) = I.phi k (fun _ ↦ y) :=
    fun k x y ↦ phi_const_eq_of_one_const hlb h1 k x y (phi_zero_eq_one_of_isFuncRepr hfr _)
  by_cases hsat : ∀ k : ℕ, ∃ x : S, I.phi k (fun _ ↦ x) = 1
  · obtain ⟨x₀⟩ := ‹Nonempty S›
    refine ⟨x₀, fun k ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsat k
    exact (hconst k x₀ x).trans hx
  · exfalso
    push Not at hsat
    let m := Nat.find hsat
    have hm_spec : ∀ x : S, I.phi m (fun _ ↦ x) ≠ 1 := Nat.find_spec hsat
    have hm_lt : ∀ r < m, ∀ x : S, I.phi r (fun _ ↦ x) = 1 := fun r hr x ↦ by
      have hex : ¬ ∀ y : S, I.phi r (fun _ ↦ y) ≠ 1 := Nat.find_min hsat hr
      push Not at hex
      obtain ⟨y, hy⟩ := hex
      exact (hconst r x y).trans hy
    have hm0 : ∀ x : S, I.phi m (fun _ ↦ x) = 0 := fun x ↦
      ((I.isBoolean_iff).mp hbool m (fun _ ↦ x)).resolve_right (hm_spec x)
    obtain ⟨x₀⟩ := ‹Nonempty S›
    have hm_ne0 : m ≠ 0 := by
      intro hm; rw [hm] at hm_spec; exact hm_spec x₀ (phi_zero_eq_one_of_isFuncRepr hfr _)
    have hm_ne1 : m ≠ 1 := by
      intro hm; rw [hm] at hm_spec; exact hm_spec x₀ (h1 x₀)
    have hm2 : 2 ≤ m := by omega
    obtain ⟨hdiag2, a2, b2, hbad2⟩ := caseB_two_eq_one_iff hq hI hm2 hm0 hm_lt
    have hm_ne2 : m ≠ 2 := by
      intro hm
      have hvec : (fun _ : Fin 2 ↦ x₀) = ![x₀, x₀] := by funext i; fin_cases i <;> rfl
      have h0 := hm ▸ hm0 x₀
      exact one_ne_zero ((hdiag2 x₀).symm.trans (hvec ▸ h0))
    have hm3 : 3 ≤ m := by omega
    obtain ⟨d⟩ := hfd m
    have hind_ne : d.indep.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      let t := d.extend (fun i ↦ (Finset.notMem_empty i.1 (hemp ▸ i.2)).elim)
      let j0 : Fin m := ⟨0, by omega⟩
      have hj0 : j0 ∈ d.dep := d.mem_dep_of_notMem_indep (by simp [hemp])
      have ht_const : t = fun _ ↦ t j0 := by
        funext i
        have hi : i ∈ d.dep := d.mem_dep_of_notMem_indep (by simp [hemp])
        change d.extend _ i = d.extend _ j0
        rw [d.extend_of_mem_dep _ hi, d.extend_of_mem_dep _ hj0]
        exact d.sigma_const_dep _ ⟨i, hi⟩ ⟨j0, hj0⟩
      have ht1 : I.phi m t = 1 :=
        d.phi_extend_eq_one (fun i ↦ (Finset.notMem_empty i.1 (hemp ▸ i.2)).elim)
      rw [ht_const, hm0 (t j0)] at ht1
      exact zero_ne_one ht1
    obtain ⟨k₀, hk₀⟩ := caseB_dep_singleton hq hm0 d hind_ne
    have hind_card : #d.indep = m - 1 := by
      have hsum := d.card_indep_add_card_dep
      rw [hk₀, Finset.card_singleton] at hsum
      omega
    have h2le_ind : 1 < #d.indep := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp h2le_ind
    obtain ⟨d₂⟩ := hfd 2
    have hd₂_dep_ne : d₂.dep.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1_bad : I.phi 2 ![a2, b2] = 1 :=
        (d₂.mem_iff _).mpr fun j ↦ (Finset.notMem_empty j.1 (hemp ▸ j.2)).elim
      exact zero_ne_one (hbad2.symm.trans h1_bad)
    have hd₂_ind_ne : d₂.indep.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hlt2 : Nat.card (I.solutionSet 2) ≤ 1 := by
        rw [d₂.natCard_solutionSet, hemp, Finset.card_empty, pow_zero]
      have : Fintype S := Fintype.ofFinite S
      have hinj : Function.Injective (fun a : S ↦
          (⟨![a, a], (I.mem_solutionSet 2 _).mpr (hdiag2 a)⟩ : I.solutionSet 2)) :=
        fun a b h ↦ congrFun (congrArg Subtype.val h) 0
      have hle := Fintype.card_le_of_injective _ hinj
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
      have hle1 : Nat.card S ≤ 1 := hle.trans hlt2
      omega
    have hd₂_sum := d₂.card_indep_add_card_dep
    have hd₂_dep_card1 : #d₂.dep = 1 := by
      have h1 := Finset.card_pos.mpr hd₂_dep_ne
      have h2 := Finset.card_pos.mpr hd₂_ind_ne
      omega
    obtain ⟨j₂, hj₂_eq⟩ := Finset.card_eq_one.mp hd₂_dep_card1
    have hj₂ : j₂ ∈ d₂.dep := hj₂_eq ▸ Finset.mem_singleton_self _
    let i₂ : Fin 2 := if j₂ = 0 then 1 else 0
    have hij₂ : i₂ ≠ j₂ := by fin_cases j₂ <;> simp [i₂]
    have hi₂ : i₂ ∈ d₂.indep :=
      d₂.mem_indep_of_notMem_dep (by rw [hj₂_eq, Finset.mem_singleton]; exact hij₂)
    have hd₂_ind_eq : d₂.indep = {i₂} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₂, fun x hx ↦ ?_⟩
      have hxne : x ≠ j₂ := fun h ↦ d₂.notMem_dep_of_mem_indep hx (h ▸ hj₂)
      fin_cases x <;> fin_cases j₂ <;> simp_all [i₂]
    have hd₂_sig : ∀ a : S,
        d₂.sigma (fun _ : d₂.indep ↦ a) ⟨j₂, hj₂⟩ = a := fun a ↦ by
      have hdiag := (d₂.mem_iff (fun _ ↦ a)).mp (by
        have heq : (fun _ : Fin 2 ↦ a) = ![a, a] := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hdiag2 a) ⟨j₂, hj₂⟩
      exact hdiag.symm
    let hk2m : 2 ≤ m := hm2
    let t : Fin m → S := d.extend (fun _ ↦ x₀)
    have ht1 : I.phi m t = 1 := d.phi_extend_eq_one _
    have htp₁ : t p₁ = x₀ := d.extend_of_mem_indep _ hp₁
    have htp₂ : t p₂ = x₀ := d.extend_of_mem_indep _ hp₂
    let p₁' : Fin m := p₁
    let p₂' : Fin m := p₂
    let q₁ : Fin m := Fin.castLE hk2m i₂
    let q₂ : Fin m := Fin.castLE hk2m j₂
    have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hij₂ (Fin.castLE_inj.mp h)
    let π₁ : Equiv.Perm (Fin m) := Equiv.swap q₁ p₁'
    let π₂ : Equiv.Perm (Fin m) := Equiv.swap q₂ (π₁.symm p₂')
    let π : Equiv.Perm (Fin m) := π₂.trans π₁
    have hπq₁ : π q₁ = p₁' := by
      have hne : q₁ ≠ π₁.symm p₂' := by
        intro h
        have h' := congrArg π₁ h
        rw [π₁.apply_symm_apply] at h'
        exact hp₁₂ (by simpa [π₁, Equiv.swap_apply_left] using h')
      simp only [π, Equiv.trans_apply, π₂, Equiv.swap_apply_of_ne_of_ne hq₁₂ hne,
        π₁, Equiv.swap_apply_left]
    have hπq₂ : π q₂ = p₂' := by
      simp [π, π₂]
    let t' : Fin m → S := t ∘ π
    have ht'1 : I.phi m t' = 1 := by rw [I.symm m π t]; exact ht1
    have ht'q₁ : t' q₁ = x₀ := by
      dsimp only [t']; rw [Function.comp_apply, hπq₁]; exact htp₁
    have ht'q₂ : t' q₂ = x₀ := by
      dsimp only [t']; rw [Function.comp_apply, hπq₂]; exact htp₂
    have hdep2_eq : d₂.depCast hk2m = {q₂} := by
      ext j
      simp only [FuncDecomp.mem_depCast, hj₂_eq, Finset.mem_singleton]
      exact ⟨fun ⟨_, hi, hj⟩ ↦ Fin.ext (by simp [← hj, hi, q₂]),
        fun hj ↦ ⟨j₂, rfl, Fin.ext (by simp [hj, q₂])⟩⟩
    let u₁ : {j : Fin m // j ∉ d₂.depCast hk2m} → S := fun j ↦ t' j.1
    let uc : {j : Fin m // j ∉ d₂.depCast hk2m} → S := fun _ ↦ x₀
    have hext_u₁ : d₂.extendSigma hk2m u₁ = t' := by
      funext j
      by_cases hj : j ∈ d₂.depCast hk2m
      · have hjq : j = q₂ := by rwa [hdep2_eq, Finset.mem_singleton] at hj
        rw [hjq, d₂.extendSigma_of_mem_dep hk2m u₁ hj₂]
        have heq_in : (fun x : d₂.indep ↦ u₁ ⟨Fin.castLE hk2m x.1,
            d₂.castLE_indep_notMem_depCast hk2m x.2⟩) = fun _ ↦ x₀ := by
          funext x
          have hxi : x.1 = i₂ := by
            rw [← Finset.mem_singleton, ← hd₂_ind_eq]
            exact x.2
          simp [u₁, hxi, q₁, ht'q₁]
        rw [heq_in, hd₂_sig x₀, ht'q₂]
      · exact d₂.extendSigma_of_notMem hk2m u₁ hj
    have hext_uc : d₂.extendSigma hk2m uc = fun _ ↦ x₀ := by
      funext j
      by_cases hj : j ∈ d₂.depCast hk2m
      · have hjq : j = q₂ := by rwa [hdep2_eq, Finset.mem_singleton] at hj
        rw [hjq, d₂.extendSigma_of_mem_dep hk2m uc hj₂]
        exact hd₂_sig x₀
      · exact d₂.extendSigma_of_notMem hk2m uc hj
    rcases (I.isContractionClosedAt_iff d₂).mp (hcc 2 d₂) m hk2m Finset.univ with
        ⟨c, hc⟩ | ⟨A', hA', _⟩
    · have h1u := hc u₁
      have h0u := hc uc
      rw [hext_u₁, evalMultiset_univ_map, ht'1] at h1u
      rw [hext_uc, multiset_map_const_eq_replicate, Finset.card_fin,
        I.evalMultiset_replicate, hm0 x₀] at h0u
      exact zero_ne_one (h0u.trans h1u.symm)
    · have h0u := hA' uc
      rw [hext_uc, multiset_map_const_eq_replicate, Finset.card_fin,
        multiset_map_const_eq_replicate, I.evalMultiset_replicate, I.evalMultiset_replicate,
        hm0 x₀] at h0u
      have hlt_m : #A' < m := by
        have hle : #A' ≤ Fintype.card {j : Fin m // j ∉ d₂.depCast hk2m} :=
          Finset.card_le_univ A'
        have hlt_c : Fintype.card {j : Fin m // j ∉ d₂.depCast hk2m} < m := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hdep2_eq,
            Finset.card_singleton]
          omega
        exact lt_of_le_of_lt hle hlt_c
      rw [hm_lt #A' hlt_m x₀] at h0u
      exact zero_ne_one h0u

/-- Every contraction-closed interaction family `I` over a finite nonempty spin set `S` is
automatically globally satisfiable (`∃ s₀ : S, ∀ k : ℕ, I.phi k (fun _ ↦ s₀) = 1`). In
particular, any constant restricted interaction function in Section 3.2 takes the value `1`. -/
theorem isGloballySatisfiable_of_contractionClosed {S : Type*} [Finite S] [Nonempty S]
    {I : InteractionFamily S} (hI : I.IsContractionClosed) :
    I.IsGloballySatisfiable := by
  by_cases h1 : Nat.card S = 1
  · obtain ⟨hsub, hne⟩ := Nat.card_eq_one_iff_unique.mp h1
    obtain ⟨s₀⟩ := hne
    refine ⟨s₀, fun k ↦ ?_⟩
    obtain ⟨hfr, _⟩ := (I.isContractionClosed_iff).mp hI
    obtain ⟨_, _, hfd⟩ := (I.isFuncRepr_iff).mp hfr
    obtain ⟨d⟩ := hfd k
    have heq : d.extend (fun _ ↦ s₀) = fun _ ↦ s₀ := funext fun _ ↦ hsub.elim _ _
    rw [← heq]
    exact d.phi_extend_eq_one _
  · have hpos : 0 < Nat.card S := Nat.card_pos
    have hq : 1 < Nat.card S := by omega
    by_cases hex : ∃ x : S, I.phi 1 (fun _ ↦ x) ≠ 1
    · exact caseA_contractionClosed hI hex
    · push Not at hex
      exact caseB_contractionClosed hq hI hex

end ContractionClosedSat

end InteractionFamily

end Papers.arxiv_2608_14628
