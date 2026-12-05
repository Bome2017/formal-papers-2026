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
public import Papers.arxiv_2608_14628.GlobalSatisfiability

/-!
# Deletion and Contraction for Contraction-Closed Models

Formalizes Section 3.2 (`L990–1103`) of Berrekkal, Ellis-Monaghan, Moody, and de Mulatier,
*A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte
polynomial* (`arXiv:2608.14628v1`), under standard Lean axioms.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Hypergraph Edge Deletion -/

namespace MultisetHypergraph

variable {V E : Type*} [DecidableEq E]

/-- Single-edge deletion on `MultisetHypergraph V E`, retaining `H.verts` and removing `e₀`. -/
@[expose] def deleteEdge (H : MultisetHypergraph V E) (e₀ : E) : MultisetHypergraph V E :=
  H.eraseEdge e₀

/-- Definitional unfolding of `MultisetHypergraph.deleteEdge`. -/
lemma deleteEdge_def (H : MultisetHypergraph V E) (e₀ : E) :
    H.deleteEdge e₀ = H.eraseEdge e₀ := by rfl

/-- `H.deleteEdge e₀` equals `H.eraseEdge e₀`. -/
@[simp] lemma deleteEdge_eq_eraseEdge (H : MultisetHypergraph V E) (e₀ : E) :
    H.deleteEdge e₀ = H.eraseEdge e₀ := by rfl

end MultisetHypergraph

/-!
### 2. Restricted Interaction Functions (`def:restricted_interaction`, `prop:restricted_in_class`)
-/

namespace FuncDecomp

variable {V E S : Type*} [DecidableEq V]
variable {I : InteractionFamily S} {H : MultisetHypergraph V E} {e : E}

/-- For `f ∈ H.edges`, `(H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum ⊆ H.verts \ D`. -/
lemma edgeVerts_union_indepVerts_sdiff_subset (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges) :
    (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum ⊆ H.verts \ d.depVerts enum := by
  intro v hv; rw [Finset.mem_sdiff, Finset.mem_union] at hv
  rcases hv.1 with hvf | hvi
  · exact Finset.mem_sdiff.mpr ⟨H.inc_subset_verts hf ((H.mem_edgeVerts f v).mp hvf), hv.2⟩
  · exact Finset.mem_sdiff.mpr ⟨d.indepVerts_subset_verts he enum hvi, hv.2⟩

/-- Restricted interaction function `φ̃^f` evaluated on `S^{V \ D}` via `d.extendVerts`. -/
def restrictedPhi [DecidableEq E] (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (f : E)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) : ℂ :=
  (I.inducedModel H).phi f (d.extendVerts he enum s')

/-- Definitional unfolding of `FuncDecomp.restrictedPhi`. -/
lemma restrictedPhi_def [DecidableEq E] (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (f : E) :
    d.restrictedPhi he enum f = fun s' : (H.verts \ d.depVerts enum : Finset V) → S ↦
      (I.inducedModel H).phi f (d.extendVerts he enum s') := by rfl

/-- Evaluation of `FuncDecomp.restrictedPhi` at a configuration `s'`. -/
@[simp] lemma restrictedPhi_apply [DecidableEq E] (d : FuncDecomp I (H.inc e).card)
    (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (f : E)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) :
    d.restrictedPhi he enum f s' = (I.inducedModel H).phi f (d.extendVerts he enum s') := by rfl

private noncomputable def restrictedSpin (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E}
    (s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S)
    (v : V) (hv : v ∈ H.inc f) : S :=
  if hvD : v ∈ d.depVerts enum then
    d.sigmaVerts enum (fun i : d.indepVerts enum ↦
      s ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ i.2,
        Finset.disjoint_left.mp (d.disjoint_indepVerts_depVerts enum) i.2⟩⟩) ⟨v, hvD⟩
  else s ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((H.mem_edgeVerts f v).mpr hv), hvD⟩⟩

/-- Restricted interaction function `φ̃^f` directly on the intrinsic domain `S^{(f ∪ I) \ D}`. -/
noncomputable def restrictedPhiDomain (d : FuncDecomp I (H.inc e).card) (_he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (_hf : f ∈ H.edges)
    (s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S) : ℂ :=
  I.evalMultiset ((H.inc f).pmap (restrictedSpin d enum s) (fun _ hv ↦ hv))

/-- Definitional unfolding of `FuncDecomp.restrictedPhiDomain`. -/
lemma restrictedPhiDomain_def (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges)
    (s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S) :
    d.restrictedPhiDomain he enum hf s = I.evalMultiset ((H.inc f).pmap (fun v hv ↦
      if hvD : v ∈ d.depVerts enum then
        d.sigmaVerts enum (fun i : d.indepVerts enum ↦
          s ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ i.2,
            Finset.disjoint_left.mp (d.disjoint_indepVerts_depVerts enum) i.2⟩⟩) ⟨v, hvD⟩
      else s ⟨v, Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ ((H.mem_edgeVerts f v).mpr hv), hvD⟩⟩) (fun _ hv ↦ hv)) := by
  change I.evalMultiset ((H.inc f).pmap (restrictedSpin d enum s) (fun _ hv ↦ hv)) = _; rfl

/-- Agreement between `d.restrictedPhi` and `d.restrictedPhiDomain` on any configuration `s'`. -/
lemma restrictedPhi_eq_restrictedPhiDomain [DecidableEq E] (d : FuncDecomp I (H.inc e).card)
    (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S) :
    d.restrictedPhi he enum f s' = d.restrictedPhiDomain he enum hf
      (fun v ↦ s' ⟨v.1, d.edgeVerts_union_indepVerts_sdiff_subset he enum hf v.2⟩) := by
  rw [restrictedPhi_apply, I.inducedModel_phi_of_mem H hf, MultisetHypergraph.restrictState_def]
  change I.evalMultiset _ = I.evalMultiset ((H.inc f).pmap (restrictedSpin d enum _) _)
  congr 1; refine Multiset.pmap_congr (H.inc f) fun v hv _ _ ↦ ?_; dsimp only [restrictedSpin]
  by_cases hvD : v ∈ d.depVerts enum
  · rw [d.extendVerts_of_mem he enum s' hvD, dite_eq_left hvD]
  · rw [d.extendVerts_of_notMem he enum s' hvD, dite_eq_right hvD]

/-- Well-definedness of `d.restrictedPhi`: it depends only on `(f ∪ I) \ D`. -/
lemma restrictedPhi_congr [DecidableEq E] (d : FuncDecomp I (H.inc e).card) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (f : E)
    {s₁' s₂' : (H.verts \ d.depVerts enum : Finset V) → S}
    (hs : ∀ v : (H.verts \ d.depVerts enum : Finset V),
      v.1 ∈ H.edgeVerts f ∪ d.indepVerts enum → s₁' v = s₂' v) :
    d.restrictedPhi he enum f s₁' = d.restrictedPhi he enum f s₂' := by
  by_cases hf : f ∈ H.edges
  · rw [d.restrictedPhi_eq_restrictedPhiDomain he enum hf s₁',
      d.restrictedPhi_eq_restrictedPhiDomain he enum hf s₂']
    congr 1; funext v
    exact hs ⟨v.1, d.edgeVerts_union_indepVerts_sdiff_subset he enum hf v.2⟩
      (Finset.mem_sdiff.mp v.2).1
  · simp [restrictedPhi_apply, I.inducedModel_phi_of_notMem H hf]

/-- Agreement between `d.restrictedPhiDomain` and `d.restrictedPhi` whenever `s'` extends `s`. -/
lemma restrictedPhiDomain_eq_restrictedPhi [DecidableEq E] (d : FuncDecomp I (H.inc e).card)
    (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges)
    (s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S)
    (s' : (H.verts \ d.depVerts enum : Finset V) → S)
    (hext : ∀ (v : V) (hv : v ∈ (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum),
      s' ⟨v, d.edgeVerts_union_indepVerts_sdiff_subset he enum hf hv⟩ = s ⟨v, hv⟩) :
    d.restrictedPhiDomain he enum hf s = d.restrictedPhi he enum f s' := by
  rw [d.restrictedPhi_eq_restrictedPhiDomain he enum hf s']
  congr 1; funext ⟨v, hv⟩; exact (hext v hv).symm

private lemma pmap_congr_val {α β : Type*} {p q : α → Prop} {m₁ m₂ : Multiset α}
    (hm : m₁ = m₂) (hm₁ : ∀ a ∈ m₁, p a) (hm₂ : ∀ a ∈ m₂, q a)
    (f : ∀ a, p a → β) (g : ∀ a, q a → β) (hfg : ∀ a (hp : p a) (hq : q a), f a hp = g a hq) :
    m₁.pmap f hm₁ = m₂.pmap g hm₂ := by
  subst hm; exact Multiset.pmap_congr m₁ fun a _ hp hq ↦ hfg a hp hq

private lemma multiset_pmap_eq_map_of_eq {α β γ : Type*} {p : β → Prop}
    (f : ∀ b, p b → γ) (g : α → β) (h : α → γ) {m : Multiset α} {m₀ : Multiset β}
    (heq : m₀ = m.map g) (hm₀ : ∀ b ∈ m₀, p b)
    (hfg : ∀ a (ha : p (g a)), f (g a) ha = h a) : m₀.pmap f hm₀ = m.map h := by
  subst m₀
  have hm : ∀ a ∈ m, p (g a) := fun a ha ↦ hm₀ (g a) (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.map_cons, Multiset.pmap_cons]
    exact congrArg₂ (· ::ₘ ·) (hfg a (hm a (Multiset.mem_cons_self a m)))
      (ih (fun b hb ↦ hm₀ b (Multiset.mem_map.mpr
        (by obtain ⟨x, hx, rfl⟩ :=
          Multiset.mem_map.mp hb; exact ⟨x, Multiset.mem_cons_of_mem hx, rfl⟩)))
        (fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)))

private lemma finset_pmap_subtype {α β : Type*} [DecidableEq α] (W : Finset α)
    (s : W → β) {A : Finset α} (hA : A ⊆ W) :
    A.val.pmap (fun a ha ↦ s ⟨a, ha⟩) hA =
      (Finset.univ.filter fun w : W ↦ w.1 ∈ A).val.map s := by
  let B : Finset W := Finset.univ.filter fun w : W ↦ w.1 ∈ A
  have hs : B.map ⟨Subtype.val, Subtype.val_injective⟩ = A := by
    ext a; simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ hw, fun ha ↦ ⟨⟨a, hA ha⟩, ha, rfl⟩⟩
  exact multiset_pmap_eq_map_of_eq _ Subtype.val s (congrArg Finset.val hs).symm hA fun _ _ ↦ rfl

/-- Uniqueness of the representing subset `f* ⊆ H.verts \ d.depVerts enum` when non-constant. -/
theorem restrictedPhi_subset_unique [DecidableEq E] (d : FuncDecomp I (H.inc e).card)
    (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (f : E)
    (hnc : ¬ ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c)
    {A₁ A₂ : Finset V} (hA₁ : A₁ ⊆ H.verts \ d.depVerts enum) (hA₂ : A₂ ⊆ H.verts \ d.depVerts enum)
    (h₁ : ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = I.evalMultiset (A₁.val.pmap (fun v hv ↦ s' ⟨v, hv⟩) hA₁))
    (h₂ : ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = I.evalMultiset (A₂.val.pmap (fun v hv ↦ s' ⟨v, hv⟩) hA₂)) :
    A₁ = A₂ := by
  classical
  let W := (H.verts \ d.depVerts enum : Finset V)
  let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ∀ (A : Finset V) (hA : A ⊆ W),
      (Finset.univ.filter fun v : W ↦ v.1 ∈ A).map emb = A := fun A hA ↦ by
    ext v; simp only [emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨w, hw, heqw⟩ ↦ heqw ▸ hw, fun hv ↦ ⟨⟨v, hA hv⟩, hv, rfl⟩⟩
  have hB_eq : (Finset.univ.filter fun v : W ↦ v.1 ∈ A₁) =
      (Finset.univ.filter fun v : W ↦ v.1 ∈ A₂) := by
    refine I.subset_unique_of_nonconst ?_ fun s' ↦ ?_
    · rintro ⟨c, hc⟩
      exact hnc ⟨c, fun s' ↦ (h₁ s').trans (by rw [finset_pmap_subtype W s' hA₁]; exact hc s')⟩
    · rw [← finset_pmap_subtype W s' hA₁, ← finset_pmap_subtype W s' hA₂, ← h₁ s', ← h₂ s']
  rw [← hmap A₁ hA₁, ← hmap A₂ hA₂]; exact congrArg (Finset.map emb) hB_eq

private noncomputable def extendEdgeEquiv (E_v F_v : Finset V)
    {k : ℕ} (hcard : #E_v = k) (enum : Fin k ≃ E_v) :
    Fin #(E_v ∪ F_v) ≃ (E_v ∪ F_v : Finset V) :=
  let D := (E_v ∪ F_v) \ E_v
  have hk : k ≤ #(E_v ∪ F_v) := hcard ▸ Finset.card_le_card Finset.subset_union_left
  have hD : #D = #(E_v ∪ F_v) - k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.subset_union_left, hcard]
  let enumD : Fin #D ≃ D := (Finset.equivFin D).symm
  { toFun := fun j ↦
      if hj : j.1 < k then ⟨(enum ⟨j.1, hj⟩).1, Finset.mem_union_left _ (enum ⟨j.1, hj⟩).2⟩
      else ⟨(enumD ⟨j.1 - k, by omega⟩).1, (Finset.mem_sdiff.mp (enumD ⟨j.1 - k, by omega⟩).2).1⟩
    invFun := fun v ↦
      if hv : v.1 ∈ E_v then Fin.castLE hk (enum.symm ⟨v.1, hv⟩)
      else ⟨k + (enumD.symm ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).1, by omega⟩
    left_inv := fun j ↦ by
      by_cases hj : j.1 < k
      · simp only [hj, ↓reduceDIte]; rw [dite_eq_left (enum ⟨j.1, hj⟩).2]; exact Fin.ext (by simp)
      · simp only [hj, ↓reduceDIte]
        have hy : (enumD ⟨j.1 - k, by omega⟩).1 ∉ E_v :=
          (Finset.mem_sdiff.mp (enumD ⟨j.1 - k, by omega⟩).2).2
        rw [dite_eq_right hy]; apply Fin.ext; dsimp only
        have hidx : (enumD.symm ⟨(enumD ⟨j.1 - k, by omega⟩).1, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp (enumD ⟨j.1 - k, by omega⟩).2).1, hy⟩⟩).1 = j.1 - k := by
          have heq : (⟨(enumD ⟨j.1 - k, by omega⟩).1, Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp (enumD ⟨j.1 - k, by omega⟩).2).1, hy⟩⟩ : D) =
              enumD ⟨j.1 - k, by omega⟩ := Subtype.ext rfl
          rw [heq, enumD.symm_apply_apply]
        omega
    right_inv := fun v ↦ by
      by_cases hv : v.1 ∈ E_v
      · simp only [hv, ↓reduceDIte]
        have hlt : (Fin.castLE hk (enum.symm ⟨v.1, hv⟩)).1 < k := (enum.symm ⟨v.1, hv⟩).isLt
        rw [dite_eq_left hlt]; apply Subtype.ext; dsimp only
        have heq : (⟨(Fin.castLE hk (enum.symm ⟨v.1, hv⟩)).1, hlt⟩ : Fin k) =
            enum.symm ⟨v.1, hv⟩ := Fin.ext rfl
        rw [heq]; exact congrArg Subtype.val (enum.apply_symm_apply ⟨v.1, hv⟩)
      · simp only [hv, ↓reduceDIte]
        let idx := enumD.symm ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
        have hnlt : ¬ (k + idx.1 < k) := by omega
        rw [dite_eq_right hnlt]; apply Subtype.ext; dsimp only
        have heq : (⟨k + idx.1 - k, by omega⟩ : Fin #D) = idx := Fin.ext (by dsimp only; omega)
        rw [heq]; exact congrArg Subtype.val (enumD.apply_symm_apply _) }

private lemma extendEdgeEquiv_castLE (E_v F_v : Finset V)
    {k : ℕ} (hcard : #E_v = k) (enum : Fin k ≃ E_v) (hk : k ≤ #(E_v ∪ F_v)) (i : Fin k) :
    (extendEdgeEquiv E_v F_v hcard enum (Fin.castLE hk i)).1 = (enum i).1 := by
  dsimp only [extendEdgeEquiv, Equiv.coe_fn_mk]
  have hlt : (Fin.castLE hk i).1 < k := i.isLt; rw [dite_eq_left hlt]; rfl

/-- Dichotomy for `d.restrictedPhiDomain he enum hf` on `S^{(f ∪ I) \ D}`. -/
theorem restrictedPhiDomain_cases (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges) :
    (∃ c : ℂ, ∀ s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S,
      d.restrictedPhiDomain he enum hf s = c) ∨
    (∃! f_star : Finset V,
      ∃ hsub : f_star ⊆ (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum,
        ∀ s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S,
          d.restrictedPhiDomain he enum hf s =
            I.evalMultiset (f_star.val.pmap (fun v hv ↦ s ⟨v, hv⟩) hsub)) := by
  classical
  let k := (H.inc e).card; let k' := #(H.edgeVerts e ∪ H.edgeVerts f)
  have hcard_e : #(H.edgeVerts e) = k := by
    rw [H.edgeVerts_def, Multiset.toFinset_card_of_nodup
      ((MultisetHypergraph.isLoopless_iff H).mp hH e he)]
  have hk : k ≤ k' := hcard_e ▸ Finset.card_le_card Finset.subset_union_left
  let enum' : Fin k' ≃ (H.edgeVerts e ∪ H.edgeVerts f : Finset V) :=
    extendEdgeEquiv (H.edgeVerts e) (H.edgeVerts f) hcard_e enum
  have hdep_iff : ∀ j : Fin k', j ∈ d.depCast hk ↔ (enum' j).1 ∈ d.depVerts enum := fun j ↦ by
    rw [d.mem_depCast hk j, d.mem_depVerts enum (enum' j).1]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨i, hi, heq ▸ (extendEdgeEquiv_castLE _ _ hcard_e enum hk i).symm⟩,
      fun ⟨i, hi, hij⟩ ↦ ⟨i, hi, enum'.injective (Subtype.ext
        (by rw [extendEdgeEquiv_castLE _ _ hcard_e enum hk i, hij]))⟩⟩
  let W : Finset V := (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum
  have hUW : ∀ v : V, v ∈ (H.edgeVerts e ∪ H.edgeVerts f) \ d.depVerts enum ↔ v ∈ W := fun v ↦ by
    simp only [W, Finset.mem_sdiff, Finset.mem_union, ← d.indepVerts_union_depVerts enum]; tauto
  let freeEquiv : {j : Fin k' // j ∉ d.depCast hk} ≃ W :=
    { toFun := fun j ↦ ⟨(enum' j.1).1, (hUW (enum' j.1).1).mp
        (Finset.mem_sdiff.mpr ⟨(enum' j.1).2, fun h ↦ j.2 ((hdep_iff j.1).mpr h)⟩)⟩
      invFun := fun v ↦ ⟨enum'.symm ⟨v.1, (Finset.mem_sdiff.mp ((hUW v.1).mpr v.2)).1⟩,
        fun h ↦ (Finset.mem_sdiff.mp v.2).2 (by simpa using (hdep_iff _).mp h)⟩
      left_inv := fun j ↦ Subtype.ext (enum'.symm_apply_apply j.1)
      right_inv := fun v ↦ by
        apply Subtype.ext; dsimp only; exact congrArg Subtype.val (enum'.apply_symm_apply _) }
  let A : Finset (Fin k') := Finset.univ.filter fun j : Fin k' ↦ (enum' j).1 ∈ H.edgeVerts f
  have hmap_eq : ∀ s : W → S, A.val.map (d.extendSigma hk (s ∘ freeEquiv)) =
      (H.inc f).pmap (restrictedSpin d enum s) (fun _ hv ↦ hv) := fun s ↦ by
    let g : Fin k' → V := fun j ↦ (enum' j).1
    have himg : A.image g = H.edgeVerts f := by
      ext v; simp only [A, g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ hj, fun hv ↦ ⟨enum'.symm ⟨v, Finset.mem_union_right _ hv⟩,
        by simpa using hv, congrArg Subtype.val (enum'.apply_symm_apply _)⟩⟩
    have hinc_eq : H.inc f = A.val.map g := by
      refine (Multiset.Nodup.ext ((MultisetHypergraph.isLoopless_iff H).mp hH f hf)
        (A.nodup.map fun _ _ h ↦ enum'.injective (Subtype.ext h))).mpr fun v ↦ ?_
      rw [← H.mem_edgeVerts f v]; conv_lhs => rw [← himg]
      rw [Finset.mem_image, Multiset.mem_map]
      exact ⟨fun ⟨j, hj, heq⟩ ↦ ⟨j, hj, heq⟩, fun ⟨j, hj, heq⟩ ↦ ⟨j, hj, heq⟩⟩
    refine (multiset_pmap_eq_map_of_eq _ g _ hinc_eq (fun _ hv ↦ hv) fun j _ ↦ ?_).symm
    dsimp only [restrictedSpin]
    by_cases hj : j ∈ d.depCast hk
    · rw [dite_eq_left ((hdep_iff j).mp hj)]
      let i₀ : Fin k := ⟨j.1, d.lt_of_mem_depCast hj⟩
      have hi₀ : i₀ ∈ d.dep := d.mem_dep_of_castLE_mem_depCast hj
      have hj_eq : j = Fin.castLE hk i₀ := Fin.ext rfl
      have hext_eq : d.extendSigma hk (s ∘ freeEquiv) j =
          d.sigma (fun x : d.indep ↦ (s ∘ freeEquiv) ⟨Fin.castLE hk x.1,
            d.castLE_indep_notMem_depCast hk x.2⟩) ⟨i₀, hi₀⟩ := by
        conv_lhs => rw [hj_eq]; exact d.extendSigma_of_mem_dep hk (s ∘ freeEquiv) hi₀
      rw [hext_eq, d.sigmaVerts_def]; congr 1
      · funext x; congr 1
        exact Subtype.ext (extendEdgeEquiv_castLE _ _ hcard_e enum hk x.1).symm
      · apply Subtype.ext; rw [enum.symm_apply_eq]; apply Subtype.ext
        dsimp only [g]; rw [hj_eq]; exact extendEdgeEquiv_castLE _ _ hcard_e enum hk i₀
    · rw [dite_eq_right (fun h ↦ hj ((hdep_iff j).mpr h)),
        d.extendSigma_of_notMem hk (s ∘ freeEquiv) hj]; rfl
  rcases (I.isContractionClosedAt_iff d).mp hcc k' hk A with ⟨c, hc⟩ | ⟨A', hA', hAuniq⟩
  · refine Or.inl ⟨c, fun s ↦ ?_⟩
    change I.evalMultiset ((H.inc f).pmap (restrictedSpin d enum s) (fun _ hv ↦ hv)) = c
    rw [← hmap_eq s]; exact hc (s ∘ freeEquiv)
  · right
    let emb : {j : Fin k' // j ∉ d.depCast hk} ↪ V :=
      ⟨fun j ↦ (freeEquiv j).1, fun a b h ↦ freeEquiv.injective (Subtype.ext h)⟩
    have hf_star_sub : A'.map emb ⊆ W := fun v hv ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv; exact (freeEquiv j).2
    have hpmap_emb : ∀ (C : Finset {j : Fin k' // j ∉ d.depCast hk}) (hC : C.map emb ⊆ W)
        (s : W → S), (C.map emb).val.pmap (fun v hv ↦ s ⟨v, hv⟩) hC = C.val.map (s ∘ freeEquiv) :=
      fun C hC s ↦ multiset_pmap_eq_map_of_eq _ emb _ (by simp [Finset.map_val]) hC fun _ _ ↦ rfl
    refine ⟨A'.map emb, ⟨hf_star_sub, fun s ↦ ?_⟩, fun B ⟨hBsub, hBs⟩ ↦ ?_⟩
    · change I.evalMultiset ((H.inc f).pmap (restrictedSpin d enum s) (fun _ hv ↦ hv)) = _
      rw [← hmap_eq s, hA' (s ∘ freeEquiv), ← hpmap_emb A' hf_star_sub s]
    · let B' : Finset {j : Fin k' // j ∉ d.depCast hk} :=
        (Finset.univ.filter fun w : W ↦ w.1 ∈ B).map freeEquiv.symm.toEmbedding
      have hB_map : B'.map emb = B := by
        ext v; simp only [B', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩
          change (freeEquiv (freeEquiv.symm w')).1 ∈ B; simpa using hw'
        · intro hvB
          refine ⟨freeEquiv.symm ⟨v, hBsub hvB⟩, ⟨⟨v, hBsub hvB⟩, hvB, rfl⟩, ?_⟩
          change (freeEquiv (freeEquiv.symm ⟨v, hBsub hvB⟩)).1 = v; simp
      have hB'eq : B' = A' := by
        refine hAuniq B' fun s_fin ↦ ?_
        let s : W → S := s_fin ∘ freeEquiv.symm
        have hs_eq : s ∘ freeEquiv = s_fin := funext fun x ↦ by simp [s]
        have h1 := hBs s
        change I.evalMultiset ((H.inc f).pmap (restrictedSpin d enum s) (fun _ hv ↦ hv)) = _ at h1
        rw [← hmap_eq s, hs_eq] at h1
        have hpmap_B : B.val.pmap (fun v hv ↦ s ⟨v, hv⟩) hBsub =
            (B'.map emb).val.pmap (fun v hv ↦ s ⟨v, hv⟩) (hB_map ▸ hBsub) :=
          pmap_congr_val (congrArg Finset.val hB_map.symm) hBsub (hB_map ▸ hBsub)
            _ _ fun _ _ _ ↦ rfl
        rw [h1, hpmap_B, hpmap_emb B' (hB_map ▸ hBsub) s, hs_eq]
      rw [← hB_map, hB'eq]

/-- Dichotomy for `d.restrictedPhi he enum f` on `S^{V \ D}`. -/
theorem restrictedPhi_cases [DecidableEq E] (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges) :
    (∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c) ∨
    (∃! f_star : Finset V,
      ∃ hsub : f_star ⊆ (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum,
        ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
          d.restrictedPhi he enum f s' =
            I.evalMultiset (f_star.val.pmap (fun v hv ↦ s' ⟨v, hv⟩)
              (hsub.trans (d.edgeVerts_union_indepVerts_sdiff_subset he enum hf)))) := by
  by_cases hconst : ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c
  · exact Or.inl hconst
  · right; have hsubW := d.edgeVerts_union_indepVerts_sdiff_subset he enum hf
    rcases d.restrictedPhiDomain_cases hcc hH he enum hf with ⟨c, hc⟩ | ⟨f_star, ⟨hsub, hf_star⟩, _⟩
    · exact (hconst ⟨c, fun s' ↦ (d.restrictedPhi_eq_restrictedPhiDomain he enum hf s').trans
        (hc _)⟩).elim
    · have hrep : ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
          d.restrictedPhi he enum f s' = I.evalMultiset
            (f_star.val.pmap (fun v hv ↦ s' ⟨v, hv⟩) (hsub.trans hsubW)) := fun s' ↦ by
        rw [d.restrictedPhi_eq_restrictedPhiDomain he enum hf s', hf_star _]
        congr 1; exact Multiset.pmap_congr f_star.val fun _ _ _ _ ↦ rfl
      exact ⟨f_star, ⟨hsub, hrep⟩, fun B ⟨hBsub, hBs⟩ ↦
        (d.restrictedPhi_subset_unique he enum f hconst (hsub.trans hsubW) (hBsub.trans hsubW)
          hrep hBs).symm⟩

/-- If `I` is globally satisfiable, any constant `d.restrictedPhi he enum f` equals `1`. -/
lemma restrictedPhi_eq_one_of_const [DecidableEq E] (d : FuncDecomp I (H.inc e).card)
    (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    {f : E} (hf : f ∈ H.edges) (hgs : I.IsGloballySatisfiable)
    (hconst : ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c) :
    ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S, d.restrictedPhi he enum f s' = 1 := by
  obtain ⟨c, hc⟩ := hconst; obtain ⟨s₀, hs₀⟩ := (I.isGloballySatisfiable_iff).mp hgs
  let s₀' : (H.verts \ d.depVerts enum : Finset V) → S := fun _ ↦ s₀
  have hext : d.extendVerts he enum s₀' = fun _ ↦ s₀ := by
    funext v; by_cases hv : v.1 ∈ d.depVerts enum
    · rw [d.extendVerts_of_mem he enum s₀' hv, d.sigmaVerts_def]
      exact ((d.mem_iff (fun _ ↦ s₀)).mp (hs₀ (H.inc e).card) _).symm
    · exact d.extendVerts_of_notMem he enum s₀' hv
  have hval1 : d.restrictedPhi he enum f s₀' = 1 := by
    rw [d.restrictedPhi_apply, hext, I.inducedModel_phi_of_mem H hf]
    have hrep : H.restrictState hf (fun _ ↦ s₀) = Multiset.replicate (H.inc f).card s₀ := by
      rw [Multiset.eq_replicate]; refine ⟨H.card_restrictState hf _, fun x hx ↦ ?_⟩
      rw [MultisetHypergraph.restrictState_def, Multiset.mem_pmap] at hx
      obtain ⟨_, _, rfl⟩ := hx; rfl
    rw [hrep, I.evalMultiset_replicate, hs₀]
  intro s'; rw [hc s', ← hc s₀', hval1]

/-- For a contraction-closed family over finite nonempty `S`, constant `restrictedPhi` is `1`. -/
lemma restrictedPhi_eq_one_of_const_of_contractionClosed [DecidableEq E] [Finite S] [Nonempty S]
    (d : FuncDecomp I (H.inc e).card) (hI : I.IsContractionClosed) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges)
    (hconst : ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c) :
    ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S, d.restrictedPhi he enum f s' = 1 :=
  d.restrictedPhi_eq_one_of_const he enum hf
    (InteractionFamily.isGloballySatisfiable_of_contractionClosed hI) hconst

/-- Normalized dichotomy for `d.restrictedPhi he enum f` over finite nonempty `S`. -/
theorem restrictedPhi_cases_of_contractionClosed [DecidableEq E] [Finite S] [Nonempty S]
    (d : FuncDecomp I (H.inc e).card) (hI : I.IsContractionClosed) (hH : H.IsLoopless)
    (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges) :
    (∀ s' : (H.verts \ d.depVerts enum : Finset V) → S, d.restrictedPhi he enum f s' = 1) ∨
    (∃! f_star : Finset V,
      ∃ hsub : f_star ⊆ (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum,
        ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
          d.restrictedPhi he enum f s' =
            I.evalMultiset (f_star.val.pmap (fun v hv ↦ s' ⟨v, hv⟩)
              (hsub.trans (d.edgeVerts_union_indepVerts_sdiff_subset he enum hf)))) := by
  rcases d.restrictedPhi_cases (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum hf with
      hconst | huniq
  · exact Or.inl (d.restrictedPhi_eq_one_of_const_of_contractionClosed hI he enum hf hconst)
  · exact Or.inr huniq

/-! ### 3. Contracted Hyperedges and Contracted Hypergraph (`def:induced_hyper_contraction`) -/

section ContractHypergraph

variable [DecidableEq E]

/-- Contracted hyperedge vertex set `f*` for `f ∈ H.edges.erase e`. -/
noncomputable def contractEdgeVerts (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (f : E) : Finset V := by
  classical
  exact if hf : f ∈ H.edges.erase e then
    if hconst : ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
        d.restrictedPhi he enum f s' = c then ∅
    else Classical.choose ((d.restrictedPhi_cases hcc hH he enum
      (Finset.mem_erase.mp hf).2).resolve_left hconst)
  else ∅

/-- Contracted edge vertex set vanishes outside `H.edges.erase e`. -/
@[simp] lemma contractEdgeVerts_of_notMem (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∉ H.edges.erase e) :
    d.contractEdgeVerts hcc hH he enum f = ∅ := by rw [contractEdgeVerts]; exact dite_eq_right hf

/-- Contracted edge vertex set vanishes whenever `d.restrictedPhi he enum f` is constant. -/
lemma contractEdgeVerts_of_const (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (f : E)
    (hconst : ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c) : d.contractEdgeVerts hcc hH he enum f = ∅ := by
  rw [contractEdgeVerts]; by_cases hf : f ∈ H.edges.erase e
  · rw [dite_eq_left hf, dite_eq_left hconst]
  · exact dite_eq_right hf

/-- Contracted edge vertex set vanishes whenever `d.restrictedPhiDomain he enum hf` is constant. -/
lemma contractEdgeVerts_of_const_domain (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges)
    (hconst : ∃ c : ℂ,
      ∀ s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S,
        d.restrictedPhiDomain he enum hf s = c) : d.contractEdgeVerts hcc hH he enum f = ∅ := by
  obtain ⟨c, hc⟩ := hconst
  exact d.contractEdgeVerts_of_const hcc hH he enum f
    ⟨c, fun s' ↦ (d.restrictedPhi_eq_restrictedPhiDomain he enum hf s').trans (hc _)⟩

/-- For `f ∈ H.edges`, `d.contractEdgeVerts ⊆ (H.edgeVerts f ∪ d.indepVerts enum) \ D`. -/
lemma contractEdgeVerts_subset (d : FuncDecomp I (H.inc e).card) (hcc : I.IsContractionClosedAt d)
    (hH : H.IsLoopless) (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    {f : E} (hf : f ∈ H.edges) :
    d.contractEdgeVerts hcc hH he enum f ⊆
      (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum := by
  rw [contractEdgeVerts]; by_cases hfe : f ∈ H.edges.erase e
  · rw [dite_eq_left hfe]; by_cases hconst : ∃ c : ℂ,
        ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S, d.restrictedPhi he enum f s' = c
    · rw [dite_eq_left hconst]; exact Finset.empty_subset _
    · rw [dite_eq_right hconst]
      exact (Classical.choose_spec
        ((d.restrictedPhi_cases hcc hH he enum hf).resolve_left hconst)).1.1
  · rw [dite_eq_right hfe]; exact Finset.empty_subset _

/-- `d.contractEdgeVerts` is always contained in `H.verts \ d.depVerts enum`. -/
lemma contractEdgeVerts_subset_verts (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (f : E) :
    d.contractEdgeVerts hcc hH he enum f ⊆ H.verts \ d.depVerts enum := by
  by_cases hfe : f ∈ H.edges.erase e
  · exact (d.contractEdgeVerts_subset hcc hH he enum (Finset.mem_erase.mp hfe).2).trans
      (d.edgeVerts_union_indepVerts_sdiff_subset he enum (Finset.mem_erase.mp hfe).2)
  · rw [d.contractEdgeVerts_of_notMem hcc hH he enum hfe]; exact Finset.empty_subset _

/-- Evaluation of `d.restrictedPhi` via `d.contractEdgeVerts` in the non-constant case. -/
lemma restrictedPhi_eq_contractEdgeVerts_of_nonconst (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges.erase e)
    (hnc : ¬ ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c) (s' : (H.verts \ d.depVerts enum : Finset V) → S) :
    d.restrictedPhi he enum f s' = I.evalMultiset ((d.contractEdgeVerts hcc hH he enum f).val.pmap
      (fun v hv ↦ s' ⟨v, hv⟩) (d.contractEdgeVerts_subset_verts hcc hH he enum f)) := by
  have hex := (d.restrictedPhi_cases hcc hH he enum (Finset.mem_erase.mp hf).2).resolve_left hnc
  have hceq : d.contractEdgeVerts hcc hH he enum f = Classical.choose hex := by
    rw [contractEdgeVerts, dite_eq_left hf, dite_eq_right hnc]
  rw [(Classical.choose_spec hex).1.2 s']
  exact congrArg I.evalMultiset
    (pmap_congr_val (congrArg Finset.val hceq.symm) _ _ _ _ fun _ _ _ ↦ rfl)

/-- Characterization of `d.contractEdgeVerts` in the non-constant case on `S^{V \ D}`. -/
lemma contractEdgeVerts_eq_of_nonconst (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges.erase e)
    (hnc : ¬ ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c)
    {A : Finset V} (hA : A ⊆ H.verts \ d.depVerts enum)
    (hrep : ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = I.evalMultiset (A.val.pmap (fun v hv ↦ s' ⟨v, hv⟩) hA)) :
    d.contractEdgeVerts hcc hH he enum f = A :=
  d.restrictedPhi_subset_unique he enum f hnc (d.contractEdgeVerts_subset_verts hcc hH he enum f)
    hA (d.restrictedPhi_eq_contractEdgeVerts_of_nonconst hcc hH he enum hf hnc) hrep

/-- Characterization of `d.contractEdgeVerts` in the non-constant case on `S^{(f ∪ I) \ D}`. -/
lemma contractEdgeVerts_eq_of_nonconst_domain (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges.erase e)
    (hnc : ¬ ∃ c : ℂ, ∀ s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S,
      d.restrictedPhiDomain he enum (Finset.mem_erase.mp hf).2 s = c)
    {A : Finset V} (hA : A ⊆ (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum)
    (hrep : ∀ s : ((H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum : Finset V) → S,
      d.restrictedPhiDomain he enum (Finset.mem_erase.mp hf).2 s =
        I.evalMultiset (A.val.pmap (fun v hv ↦ s ⟨v, hv⟩) hA)) :
    d.contractEdgeVerts hcc hH he enum f = A := by
  classical
  have hfH : f ∈ H.edges := (Finset.mem_erase.mp hf).2
  have hsubW := d.edgeVerts_union_indepVerts_sdiff_subset he enum hfH
  let W := (H.edgeVerts f ∪ d.indepVerts enum) \ d.depVerts enum
  have hnc' : ¬ ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f s' = c := by
    rintro ⟨c, hc⟩; rcases isEmpty_or_nonempty S with hE | ⟨⟨a₀⟩⟩
    · by_cases hW : W.Nonempty
      · obtain ⟨w₀, hw₀⟩ := hW; exact hnc ⟨0, fun s ↦ (hE.false (s ⟨w₀, hw₀⟩)).elim⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hW
        refine hnc ⟨d.restrictedPhiDomain he enum hfH
          (fun v ↦ (Finset.notMem_empty v.1 (hW ▸ v.2)).elim), fun s ↦ ?_⟩
        congr 1; funext v; exact (Finset.notMem_empty v.1 (hW ▸ v.2)).elim
    · refine hnc ⟨c, fun s ↦ (d.restrictedPhiDomain_eq_restrictedPhi he enum hfH s
        (fun v ↦ if hv : v.1 ∈ W then s ⟨v.1, hv⟩ else a₀) fun v hv ↦ dite_eq_left hv).trans
        (hc _)⟩
  refine d.contractEdgeVerts_eq_of_nonconst hcc hH he enum hf hnc' (hA.trans hsubW) fun s' ↦ ?_
  rw [d.restrictedPhi_eq_restrictedPhiDomain he enum hfH s', hrep _]
  congr 1; exact Multiset.pmap_congr A.val fun _ _ _ _ ↦ rfl

/-- The contracted hypergraph `H /_{I,σ} e`. -/
@[expose] noncomputable def contractHypergraph (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) : MultisetHypergraph V E where
  verts := H.verts \ d.depVerts enum
  edges := H.edges.erase e
  inc f := if f ∈ H.edges.erase e then (d.contractEdgeVerts hcc hH he enum f).val else 0
  inc_subset_verts f hf v hv := by
    rw [ite_eq_left_iff.mpr fun h ↦ (h hf).elim, Finset.mem_val] at hv
    exact d.contractEdgeVerts_subset_verts hcc hH he enum f hv
  inc_eq_zero_of_notMem f hf := ite_eq_right_iff.mpr fun h ↦ (hf h).elim

/-- Vertex set of `d.contractHypergraph`. -/
@[simp] lemma contractHypergraph_verts (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    (d.contractHypergraph hcc hH he enum).verts = H.verts \ d.depVerts enum := by rfl

/-- Edge set of `d.contractHypergraph`. -/
@[simp] lemma contractHypergraph_edges (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    (d.contractHypergraph hcc hH he enum).edges = H.edges.erase e := by rfl

/-- Incidence multiset of `d.contractHypergraph` at `f ∈ H.edges.erase e`. -/
@[simp] lemma contractHypergraph_inc_of_mem (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges.erase e) :
    (d.contractHypergraph hcc hH he enum).inc f = (d.contractEdgeVerts hcc hH he enum f).val :=
  ite_eq_left_iff.mpr fun h ↦ (h hf).elim

/-- Incidence multiset of `d.contractHypergraph` at `f ∉ H.edges.erase e`. -/
@[simp] lemma contractHypergraph_inc_of_notMem (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∉ H.edges.erase e) :
    (d.contractHypergraph hcc hH he enum).inc f = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (hf h).elim

/-- Every contracted hypergraph `d.contractHypergraph` is loopless. -/
lemma contractHypergraph_isLoopless (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    (d.contractHypergraph hcc hH he enum).IsLoopless := by
  rw [MultisetHypergraph.isLoopless_iff]
  intro f hf; rw [d.contractHypergraph_inc_of_mem hcc hH he enum hf]
  exact (d.contractEdgeVerts hcc hH he enum f).nodup

/-- Local interaction agreement under global satisfiability and `Φ^0 = 1`. -/
lemma contractHypergraph_phi_eq_of_globallySatisfiable (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (hgs : I.IsGloballySatisfiable)
    (hphi0 : I.phi 0 Fin.elim0 = 1) {f : E} (hf : f ∈ H.edges.erase e)
    (s' : (d.contractHypergraph hcc hH he enum).verts → S) :
    (I.inducedModel (d.contractHypergraph hcc hH he enum)).phi f s' =
      (I.inducedModel H).phi f (d.extendVerts he enum s') := by
  have hf' : f ∈ (d.contractHypergraph hcc hH he enum).edges := hf
  have hfH : f ∈ H.edges := (Finset.mem_erase.mp hf).2
  change (I.inducedModel (d.contractHypergraph hcc hH he enum)).phi f s' =
    d.restrictedPhi he enum f s'
  rw [I.inducedModel_phi_of_mem (d.contractHypergraph hcc hH he enum) hf' s',
    MultisetHypergraph.restrictState_def]
  by_cases hconst : ∃ c : ℂ, ∀ t : (H.verts \ d.depVerts enum : Finset V) → S,
      d.restrictedPhi he enum f t = c
  · have hinc0 : (d.contractHypergraph hcc hH he enum).inc f = 0 := by
      rw [d.contractHypergraph_inc_of_mem hcc hH he enum hf,
        d.contractEdgeVerts_of_const hcc hH he enum f hconst]; rfl
    simp only [hinc0, Multiset.pmap_zero, I.evalMultiset_zero, hphi0,
      d.restrictedPhi_eq_one_of_const he enum hfH hgs hconst s']
  · rw [d.restrictedPhi_eq_contractEdgeVerts_of_nonconst hcc hH he enum hf hconst s']
    exact congrArg I.evalMultiset
      (pmap_congr_val (d.contractHypergraph_inc_of_mem hcc hH he enum hf) _ _ _ _ fun _ _ _ ↦ rfl)

/-- Agreement of local interaction functions on `d.contractHypergraph` over finite `S`. -/
theorem contractHypergraph_phi_eq [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges.erase e)
    (s' : (d.contractHypergraph (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum).verts → S) :
    (I.inducedModel (d.contractHypergraph (((I.isContractionClosed_iff).mp hI).2 _ d)
        hH he enum)).phi f s' =
      (I.inducedModel H).phi f (d.extendVerts he enum s') := by
  have hcc := ((I.isContractionClosed_iff).mp hI).2 _ d
  rcases isEmpty_or_nonempty S with hE | _
  · let H' := d.contractHypergraph hcc hH he enum
    by_cases hne : H'.verts.Nonempty
    · obtain ⟨v, hv⟩ := hne; exact (hE.false (s' ⟨v, hv⟩)).elim
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hV' : H.verts \ d.depVerts enum = ∅ := hne
      have hind0 : d.indep = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦
        Finset.notMem_empty _ (hV' ▸ (d.indepVerts_subset_sdiff_depVerts he enum)
          ((d.mem_indepVerts enum _).mpr ⟨i, hi, rfl⟩))
      have hdep0 : d.dep = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
        hE.false (d.sigma (fun i ↦ (Finset.notMem_empty i.1 (hind0 ▸ i.2)).elim) ⟨j, hj⟩)
      have hdep_empty : d.depVerts enum = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by
        obtain ⟨j, hj, _⟩ := (d.mem_depVerts enum v).mp hv; exact Finset.notMem_empty _ (hdep0 ▸ hj)
      have hV_empty : H.verts = ∅ :=
        (by rw [hdep_empty, Finset.sdiff_empty] : H.verts \ d.depVerts enum =
          H.verts).symm.trans hV'
      have hfH : f ∈ H.edges := (Finset.mem_erase.mp hf).2
      have hincH0 : H.inc f = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun v hv ↦
        Finset.notMem_empty _ (hV_empty ▸ H.inc_subset_verts hfH hv)
      have hincH'0 : H'.inc f = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun v hv ↦
        Finset.notMem_empty _ (hne ▸ H'.inc_subset_verts hf hv)
      change (I.inducedModel H').phi f s' = (I.inducedModel H).phi f (d.extendVerts he enum s')
      rw [I.inducedModel_phi_of_mem H' hf s', I.inducedModel_phi_of_mem H hfH _,
        H'.restrictState_of_inc_zero hf hincH'0 s', H.restrictState_of_inc_zero hfH hincH0 _]
  · exact d.contractHypergraph_phi_eq_of_globallySatisfiable hcc hH he enum
      (InteractionFamily.isGloballySatisfiable_of_contractionClosed hI)
      (InteractionFamily.phi_zero_eq_one_of_isFuncRepr
        ((I.isContractionClosed_iff).mp hI).1 Fin.elim0) hf s'

end ContractHypergraph

end FuncDecomp

/-! ### 4. Model Deletion and Contraction (`def:model_delcon`) -/

namespace InteractionFamily

variable {V E S : Type*} [DecidableEq E]

/-- Hypergraphical model obtained by deleting edge `e` from `H`. -/
def deleteModel (I : InteractionFamily S) (H : MultisetHypergraph V E) (e : E) :
    HypergraphicalModel (H.eraseEdge e) S := I.inducedModel (H.eraseEdge e)

/-- Definitional unfolding of `InteractionFamily.deleteModel`. -/
lemma deleteModel_def (I : InteractionFamily S) (H : MultisetHypergraph V E) (e : E) :
    I.deleteModel H e = I.inducedModel (H.eraseEdge e) := by rfl

/-- `I.deleteModel H e` equals `I.inducedModel (H.eraseEdge e)`. -/
@[simp] lemma deleteModel_eq_inducedModel (I : InteractionFamily S) (H : MultisetHypergraph V E)
    (e : E) : I.deleteModel H e = I.inducedModel (H.eraseEdge e) := by rfl

/-- Interaction function of `I.deleteModel H e` at `f ≠ e`. -/
lemma deleteModel_phi_of_ne (I : InteractionFamily S) (H : MultisetHypergraph V E)
    {e f : E} (hne : f ≠ e) : (I.deleteModel H e).phi f = (I.inducedModel H).phi f := by
  funext s; by_cases hf : f ∈ H.edges
  · have hf' : f ∈ (H.eraseEdge e).edges := Finset.mem_erase.mpr ⟨hne, hf⟩
    rw [deleteModel_eq_inducedModel, I.inducedModel_phi_of_mem (H.eraseEdge e) hf' s,
      I.inducedModel_phi_of_mem H hf s, H.eraseEdge_restrictState hf' s]
  · have hf' : f ∉ (H.eraseEdge e).edges := fun h ↦ hf (Finset.mem_erase.mp h).2
    rw [deleteModel_eq_inducedModel, I.inducedModel_phi_of_notMem (H.eraseEdge e) hf' s,
      I.inducedModel_phi_of_notMem H hf s]

/-- Interaction function of `I.deleteModel H e` at the deleted edge `e`. -/
lemma deleteModel_phi_self (I : InteractionFamily S) (H : MultisetHypergraph V E) (e : E) :
    (I.deleteModel H e).phi e = 0 := by
  funext s; exact I.inducedModel_phi_of_notMem (H.eraseEdge e) (Finset.notMem_erase e H.edges) s

end InteractionFamily

namespace FuncDecomp

variable {V E S : Type*} [DecidableEq V]
variable {I : InteractionFamily S} {H : MultisetHypergraph V E} {e : E}

/-- Cardinality of `d.depVerts enum` equals `#d.dep`. -/
lemma card_depVerts_eq (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) : #(d.depVerts enum) = #d.dep := by
  rw [d.depVerts_def, Finset.card_map]

section ContractAndRank

variable [DecidableEq E]

/-- Hypergraphical model obtained by contracting edge `e` along decomposition `d` and `enum`. -/
noncomputable def contractModel (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    HypergraphicalModel (d.contractHypergraph hcc hH he enum) S :=
  I.inducedModel (d.contractHypergraph hcc hH he enum)

/-- Definitional unfolding of `FuncDecomp.contractModel`. -/
lemma contractModel_def (d : FuncDecomp I (H.inc e).card) (hcc : I.IsContractionClosedAt d)
    (hH : H.IsLoopless) (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.contractModel hcc hH he enum =
      I.inducedModel (d.contractHypergraph hcc hH he enum) := by rfl

/-- `d.contractModel` equals `I.inducedModel (d.contractHypergraph ...)`. -/
@[simp] lemma contractModel_eq_inducedModel (d : FuncDecomp I (H.inc e).card)
    (hcc : I.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.contractModel hcc hH he enum =
      I.inducedModel (d.contractHypergraph hcc hH he enum) := by rfl

/-- Evaluation of `(d.contractModel ...).phi` on a surviving edge `f ∈ H.edges.erase e`. -/
lemma contractModel_phi [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges.erase e)
    (s' : (d.contractHypergraph (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum).verts → S) :
    (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum).phi f s' =
      (I.inducedModel H).phi f (d.extendVerts he enum s') :=
  d.contractHypergraph_phi_eq hI hH he enum hf s'

/-! ### 5. Deletion–Contraction Recurrence for Rank Functions (`theo:contraction_closure`) -/

/-- Counting function identity under contraction: `R_{M(H; I)}(insert e A) = R_{M(H / e; I)}(A)`.
-/
theorem countingFunc_insert_eq_contractModel [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {A : Finset E} (hA : A ⊆ H.edges.erase e) :
    (I.inducedModel H).countingFunc (insert e A) =
      (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d)
        hH he enum).countingFunc A := by
  have hext_sol : ∀ (s : H.verts → S), (I.inducedModel H).phi e s = 1 →
      d.extendVerts he enum
        (fun v : (H.verts \ d.depVerts enum : Finset V) ↦ s ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩) =
        s := fun s hs ↦ by
    let s_sol : (I.inducedModel H).solutionSet e :=
      ⟨s, ((I.inducedModel H).mem_solutionSet e s).mpr hs⟩
    have h1 := congrArg Subtype.val
      ((d.inducedModelSolutionEquiv hH he enum).apply_symm_apply s_sol)
    have h2 : (d.inducedModelSolutionEquiv hH he enum).symm s_sol =
        fun v ↦ s ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ :=
      funext fun v ↦ d.inducedModelSolutionEquiv_symm_apply hH he enum s_sol v
    rw [d.inducedModelSolutionEquiv_apply, h2] at h1; exact h1
  rw [HypergraphicalModel.countingFunc_def, HypergraphicalModel.countingFunc_def]
  refine Nat.card_congr
    { toFun := fun s ↦ ⟨fun v ↦ s.1 ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩, fun f hf _ ↦ ?_⟩
      invFun := fun s' ↦ ⟨d.extendVerts he enum s'.1, fun f hf _ ↦ ?_⟩
      left_inv := fun s ↦ Subtype.ext (hext_sol s.1 (s.2 e (Finset.mem_insert_self e A) he))
      right_inv := fun s' ↦ by
        ext v; have h1 := congrFun ((d.inducedModelSolutionEquiv hH he enum).symm_apply_apply
          (fun w : (H.verts \ d.depVerts enum : Finset V) ↦ s'.1 ⟨w.1, w.2⟩)) ⟨v.1, v.2⟩
        rw [d.inducedModelSolutionEquiv_symm_apply, d.inducedModelSolutionEquiv_apply] at h1
        exact h1 }
  · have hfA : f ∈ H.edges.erase e := hA hf
    let s₀' : (H.verts \ d.depVerts enum : Finset V) → S :=
      fun v ↦ s.1 ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
    change (I.inducedModel (d.contractHypergraph
      (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum)).phi f s₀' = 1
    rw [d.contractHypergraph_phi_eq hI hH he enum hfA s₀',
      hext_sol s.1 (s.2 e (Finset.mem_insert_self e A) he)]
    exact s.2 f (Finset.mem_insert_of_mem hf) (Finset.mem_erase.mp hfA).2
  · rcases Finset.mem_insert.mp hf with rfl | hfA
    · exact d.inducedModel_phi_extendVerts_eq_one hH he enum s'.1
    · have hf' : f ∈ (d.contractHypergraph
        (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum).edges := hA hfA
      rw [← d.contractHypergraph_phi_eq hI hH he enum hf' s'.1]; exact s'.2 f hfA hf'

/-- Rank contraction identity: `(r_M / e)(A) = #(d.depVerts enum) + r_{M /_{I,σ} e}(A)`. -/
theorem rankContract_eq_card_dep_add_contractModel [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {A : Finset E} (hA : A ⊆ H.edges.erase e) :
    rankContract (I.inducedModel H).rankFunc e A =
      (#(d.depVerts enum) : WithTop ℝ) +
        (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d)
          hH he enum).rankFunc A := by
  let hcc := ((I.isContractionClosed_iff).mp hI).2 _ d
  let M := I.inducedModel H; let M' := d.contractModel hcc hH he enum
  rw [rankContract_apply, M.rankFunc_def, M'.rankFunc_def,
    d.countingFunc_insert_eq_contractModel hI hH he enum hA]
  by_cases h0 : M'.countingFunc A = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; simp
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hsub : d.depVerts enum ⊆ H.verts := d.depVerts_subset_verts he enum
    have hle : #(d.depVerts enum) ≤ #H.verts := Finset.card_le_card hsub
    have hcard_verts : ((d.contractHypergraph hcc hH he enum).verts).card =
        #H.verts - #(d.depVerts enum) := by
      rw [d.contractHypergraph_verts, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rw [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_eq_coe, hcard_verts,
      Nat.cast_sub hle]; ring

/-- Rank contraction identity in terms of `#d.dep`: `(r_M / e)(A) = #d.dep + r_{M /_{I,σ} e}(A)`.
-/
theorem rankContract_eq_card_dep_add_contractModel' [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {A : Finset E} (hA : A ⊆ H.edges.erase e) :
    rankContract (I.inducedModel H).rankFunc e A =
      (#d.dep : WithTop ℝ) +
        (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d)
          hH he enum).rankFunc A := by
  rw [← d.card_depVerts_eq enum]
  exact d.rankContract_eq_card_dep_add_contractModel hI hH he enum hA

end ContractAndRank

end FuncDecomp

section DeleteRank

variable {V E S : Type*} [DecidableEq E]

/-- Counting function equality under single-edge deletion for any `A ⊆ H.edges.erase e`. -/
lemma countingFunc_eraseEdge_eq (I : InteractionFamily S) (H : MultisetHypergraph V E) (e : E)
    {A : Finset E} (hA : A ⊆ H.edges.erase e) :
    (I.inducedModel (H.eraseEdge e)).countingFunc A = (I.inducedModel H).countingFunc A := by
  rw [HypergraphicalModel.countingFunc_def, HypergraphicalModel.countingFunc_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ ?_)
  have hphi : ∀ f ∈ A, (I.inducedModel (H.eraseEdge e)).phi f s = (I.inducedModel H).phi f s :=
    fun f hfA ↦ by
      have hf' : f ∈ (H.eraseEdge e).edges := hA hfA
      rw [I.inducedModel_phi_of_mem (H.eraseEdge e) hf' s,
        I.inducedModel_phi_of_mem H (Finset.mem_erase.mp hf').2 s,
        H.eraseEdge_restrictState hf' s]
  exact ⟨fun h f hfA _ ↦ (hphi f hfA).symm.trans (h f hfA (hA hfA)),
    fun h f hfA hf' ↦ (hphi f hfA).trans (h f hfA (Finset.mem_erase.mp hf').2)⟩

/-- Rank deletion identity: `(r_M \ e)(A) = r_{M(H.eraseEdge e; I)}(A)`. -/
theorem rankDelete_eq_deleteModel (I : InteractionFamily S) (H : MultisetHypergraph V E) (e : E)
    {A : Finset E} (hA : A ⊆ H.edges.erase e) :
    rankDelete (I.inducedModel H).rankFunc e A = (I.inducedModel (H.eraseEdge e)).rankFunc A := by
  rw [rankDelete_apply, HypergraphicalModel.rankFunc_def, HypergraphicalModel.rankFunc_def,
    countingFunc_eraseEdge_eq I H e hA, H.eraseEdge_verts]

/-- Rank deletion identity written with `I.deleteModel H e`. -/
theorem rankDelete_eq_deleteModel' (I : InteractionFamily S) (H : MultisetHypergraph V E) (e : E)
    {A : Finset E} (hA : A ⊆ H.edges.erase e) :
    rankDelete (I.inducedModel H).rankFunc e A = (I.deleteModel H e).rankFunc A :=
  rankDelete_eq_deleteModel I H e hA

end DeleteRank

/-! ### 6. Partition Function Deletion–Contraction Recurrence (`cor:partition_delcon`) -/

namespace FuncDecomp

variable {V E S : Type*} [DecidableEq V] [DecidableEq E]
variable {I : InteractionFamily S} {H : MultisetHypergraph V E} {e : E}

/-- Deletion–contraction recurrence for `evalRankPoly` on a contraction-closed model. -/
theorem evalRankPoly_delcon [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (v : E → ℂ) :
    (I.inducedModel H).evalRankPoly v =
      (I.inducedModel (H.eraseEdge e)).evalRankPoly v +
        v e * (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d)
          hH he enum).evalRankPoly v := by
  rw [HypergraphicalModel.evalRankPoly_def, HypergraphicalModel.evalRankPoly_def,
    HypergraphicalModel.evalRankPoly_def]
  let P0 := H.edges.powerset.filter fun A ↦ e ∉ A
  let P1 := H.edges.powerset.filter fun A ↦ e ∈ A
  have hdisj : Disjoint P0 P1 := Finset.disjoint_left.mpr fun A h0 h1 ↦
    (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hunion : P0 ∪ P1 = H.edges.powerset := by
    ext A; simp only [P0, P1, Finset.mem_union, Finset.mem_filter]; tauto
  rw [← hunion, Finset.sum_union hdisj]; congr 1
  · have hP0 : P0 = (H.edges.erase e).powerset := by
      ext A; simp only [P0, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    rw [H.eraseEdge_edges, hP0]
    exact Finset.sum_congr rfl fun A hA ↦ by
      rw [countingFunc_eraseEdge_eq I H e (Finset.mem_powerset.mp hA)]
  · rw [d.contractModel_eq_inducedModel, d.contractHypergraph_edges, Finset.mul_sum]
    refine Finset.sum_bij (fun A _ ↦ A.erase e) ?_ ?_ ?_ ?_
    · intro A hA
      exact Finset.mem_powerset.mpr
        (Finset.erase_subset_erase e (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1))
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2, heq]
    · intro B hB
      have hB_sub : B ⊆ H.edges.erase e := Finset.mem_powerset.mp hB
      have heB : e ∉ B := fun h ↦ Finset.notMem_erase e H.edges (hB_sub h)
      refine ⟨insert e B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨he, hB_sub.trans (Finset.erase_subset e H.edges)⟩),
        Finset.mem_insert_self e B⟩, Finset.erase_insert heB⟩
    · intro A hA
      have heA : e ∈ A := (Finset.mem_filter.mp hA).2
      have hcnt := d.countingFunc_insert_eq_contractModel hI hH he enum
        (Finset.erase_subset_erase e (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1))
      rw [Finset.insert_erase heA] at hcnt
      rw [hcnt, d.contractModel_eq_inducedModel, ← Finset.mul_prod_erase A v heA]; ring

/-- Contraction scaling identity for the rank generating function when `1 < Nat.card S`. -/
lemma rankGenFunc_contract_eq [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (hq : 1 < Nat.card S) (v : E → ℂ) :
    (Nat.card S : ℂ) ^ #H.verts *
        rankGenFunc (Nat.card S : ℂ) v (H.edges.erase e)
          (rankContract (I.inducedModel H).rankFunc e) =
      (Nat.card S : ℂ) ^ #(d.contractHypergraph
          (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum).verts *
        rankGenFunc (Nat.card S : ℂ) v
          (d.contractHypergraph (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum).edges
          (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d) hH he enum).rankFunc := by
  let hcc := ((I.isContractionClosed_iff).mp hI).2 _ d
  let H' := d.contractHypergraph hcc hH he enum; let M' := d.contractModel hcc hH he enum
  have hq0 : (Nat.card S : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hsub : d.depVerts enum ⊆ H.verts := d.depVerts_subset_verts he enum
  have hcard_add : #(d.depVerts enum) + #H'.verts = #H.verts := by
    have hV' : #H'.verts = #H.verts - #(d.depVerts enum) := by
      dsimp only [H']
      rw [d.contractHypergraph_verts, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hle : #(d.depVerts enum) ≤ #H.verts := Finset.card_le_card hsub
    omega
  rw [rankGenFunc_def, rankGenFunc_def, d.contractHypergraph_edges, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [d.rankContract_eq_card_dep_add_contractModel hI hH he enum (Finset.mem_powerset.mp hA)]
  cases hr : M'.rankFunc A with
  | top => simp [rankPow_top]
  | coe r =>
    have hcoe : (#(d.depVerts enum) : WithTop ℝ) + (r : WithTop ℝ) =
        (((#(d.depVerts enum) : ℝ) + r : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_natCast, ← WithTop.coe_add]
    rw [hcoe, rankPow_coe, rankPow_coe, ← mul_assoc, ← mul_assoc]; congr 1
    rw [← Complex.cpow_natCast _ #H.verts, ← Complex.cpow_natCast _ #H'.verts,
      ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]; congr 1
    have hcast_sum : (#(d.depVerts enum) : ℂ) + (#H'.verts : ℂ) = (#H.verts : ℂ) := by
      exact_mod_cast hcard_add
    push_cast; linear_combination -hcast_sum

/-- Deletion–contraction recurrence for the partition function of a contraction-closed model. -/
theorem partitionFunction_delcon [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (g : E → ℂ) :
    (I.inducedModel H).partitionFunction g =
      (I.inducedModel (H.eraseEdge e)).partitionFunction g +
        (Complex.exp (g e) - 1) *
          (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d)
            hH he enum).partitionFunction g := by
  have hbool : I.IsBoolean := ((I.isFuncRepr_iff).mp ((I.isContractionClosed_iff).mp hI).1).2.1
  rw [(I.inducedModel H).partitionFunction_eq_evalRankPoly (hbool.inducedModel H) g,
    (I.inducedModel (H.eraseEdge e)).partitionFunction_eq_evalRankPoly
      (hbool.inducedModel (H.eraseEdge e)) g,
    (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d)
      hH he enum).partitionFunction_eq_evalRankPoly (hbool.inducedModel _) g]
  exact d.evalRankPoly_delcon hI hH he enum fun f ↦ Complex.exp (g f) - 1

/-- Deletion–contraction recurrence for the partition function written with `I.deleteModel H e`. -/
theorem partitionFunction_delcon_deleteModel [Finite S] (d : FuncDecomp I (H.inc e).card)
    (hI : I.IsContractionClosed) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (g : E → ℂ) :
    (I.inducedModel H).partitionFunction g =
      (I.deleteModel H e).partitionFunction g +
        (Complex.exp (g e) - 1) *
          (d.contractModel (((I.isContractionClosed_iff).mp hI).2 _ d)
            hH he enum).partitionFunction g :=
  d.partitionFunction_delcon hI hH he enum g

end FuncDecomp

end Papers.arxiv_2608_14628
