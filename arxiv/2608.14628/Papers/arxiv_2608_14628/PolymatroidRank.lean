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

public import PaperLib.Combinatorics.Polymatroid.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2608_14628.DeletionContraction

/-!
# Polymatroid Rank Functions of Hypergraphical Models

This module formalizes Section 4 (`sec:polrank`) of Berrekkal, Ellis-Monaghan, Moody, and de
Mulatier, *A formal framework for higher-order spin models via hypergraphs, polymatroids, and
the Tutte polynomial* (`arXiv:2608.14628v1`).

## Main declarations

- **Normalization and monotonicity** (Propositions 4.3 and 4.4):
  `HypergraphicalModel.rankFunc_monotone` (together with `HypergraphicalModel.rankFunc_empty`
  and `HypergraphicalModel.rankFunc_mono` from `RankFunction`).
- **Group–coset condition** (Definition 4.5, `def:group_coset_class`):
  `HypergraphicalModel.IsGroupCoset`, `InteractionFamily.IsGroupCoset`,
  `InteractionFamily.isGroupCoset_of_addSubgroup`,
  `InteractionFamily.isGroupCoset_of_singleton`,
  `InteractionFamily.IsGroupCoset.inducedModel_of_isLoopless`, and
  `InteractionFamily.IsGroupCoset.inducedModel_of_isGloballySatisfiable`.
- **Submodularity** (Theorem 4.7, `thm:submodularity`):
  `HypergraphicalModel.countingFunc_mul_le` and `HypergraphicalModel.rankFunc_submodular`.
- **Integer-valuedness** (Theorem 4.9, `thm:structural_integer_rank`):
  `InteractionFamily.countingFunc_eq_pow_of_contractionClosed` and
  `InteractionFamily.rankFunc_eq_nat_of_contractionClosed`.
- **Polymatroid rank** (Corollary 4.10, `cor:rank_is_polymatroid`):
  `HypergraphicalModel.natRank`, `InteractionFamily.rankFunc_eq_natRank_of_contractionClosed`,
  `InteractionFamily.toPolymatroid`, `InteractionFamily.toPolymatroid_ground`,
  `InteractionFamily.toPolymatroid_rk_coe`, `InteractionFamily.rankFunc_eq_toPolymatroid_rk`,
  and `InteractionFamily.toPolymatroid_isKPolymatroid`.
-/

public section

namespace Papers.arxiv_2608_14628

open Finset

/-! ### 1. Normalization and Monotonicity -/

namespace HypergraphicalModel

variable {V E S : Type*} {H : MultisetHypergraph V E}

/-- The rank function of any hypergraphical model over a finite spin set with `1 < Nat.card S`
is monotonically increasing. -/
theorem rankFunc_monotone [Finite S] (M : HypergraphicalModel H S) (hq : 1 < Nat.card S) :
    Monotone M.rankFunc :=
  fun _ _ hAB ↦ M.rankFunc_mono hq hAB

end HypergraphicalModel

/-! ### 2. Group–Coset Condition -/

private lemma preimage_coset_eq_of_mem {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (f : G₁ →+ G₂) (K : AddSubgroup G₂) (a : G₂) {s₀ : G₁}
    (hs₀ : f s₀ ∈ (fun x ↦ a + x) '' (K : Set G₂)) :
    f ⁻¹' ((fun x ↦ a + x) '' (K : Set G₂)) =
      (fun x ↦ s₀ + x) '' ((K.comap f : AddSubgroup G₁) : Set G₁) := by
  obtain ⟨k₀, hk₀, hfk₀⟩ := hs₀
  dsimp only at hfk₀
  ext s
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_comap]
  constructor
  · rintro ⟨k, hk, hfs⟩
    refine ⟨s - s₀, ?_, by abel⟩
    have hsub : f (s - s₀) = k - k₀ := by
      rw [map_sub, ← hfs, ← hfk₀]
      abel
    rw [hsub]
    exact K.sub_mem hk hk₀
  · rintro ⟨x, hx, rfl⟩
    refine ⟨k₀ + f x, K.add_mem hk₀ hx, ?_⟩
    rw [map_add, ← hfk₀, add_assoc]

private lemma multiset_pmap_eq_ofFn {α β : Type*} {p : α → Prop} (g : ∀ a, p a → β)
    {m : Multiset α} {l : List α} (hl : (l : Multiset α) = m) (hm : ∀ a ∈ m, p a) :
    m.pmap g hm =
      (List.ofFn (fun i : Fin l.length ↦
        g l[i] (hm l[i] (hl ▸ Multiset.mem_coe.mpr (List.getElem_mem i.isLt)))) : Multiset β) := by
  subst hl
  change (List.pmap g l (fun a ha ↦ hm a (Multiset.mem_coe.mpr ha)) : Multiset β) = _
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp

namespace HypergraphicalModel

/-- A hypergraphical model over an abelian spin group `S` is group–coset if for every active
hyperedge `e ∈ H.edges`, the solution set `M.solutionSet e` is a coset of an additive subgroup
of `H.verts → S`. -/
def IsGroupCoset {V E S : Type*} [AddCommGroup S] {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) : Prop :=
  ∀ e ∈ H.edges, ∃ (K : AddSubgroup (H.verts → S)) (a : H.verts → S),
    M.solutionSet e = (fun x ↦ a + x) '' (K : Set (H.verts → S))

/-- Characterization of `HypergraphicalModel.IsGroupCoset`. -/
lemma isGroupCoset_iff {V E S : Type*} [AddCommGroup S] {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) :
    M.IsGroupCoset ↔
      ∀ e ∈ H.edges, ∃ (K : AddSubgroup (H.verts → S)) (a : H.verts → S),
        M.solutionSet e = (fun x ↦ a + x) '' (K : Set (H.verts → S)) :=
  Iff.rfl

end HypergraphicalModel

namespace InteractionFamily

/-- An interaction family over an abelian spin group `S` is group–coset if for every arity
`k : ℕ`, its solution set `I.solutionSet k` is a coset of an additive subgroup of `Fin k → S`. -/
def IsGroupCoset {S : Type*} [AddCommGroup S] (I : InteractionFamily S) : Prop :=
  ∀ k : ℕ, ∃ (K : AddSubgroup (Fin k → S)) (a : Fin k → S),
    I.solutionSet k = (fun x ↦ a + x) '' (K : Set (Fin k → S))

/-- Characterization of `InteractionFamily.IsGroupCoset`. -/
lemma isGroupCoset_iff {S : Type*} [AddCommGroup S] (I : InteractionFamily S) :
    I.IsGroupCoset ↔
      ∀ k : ℕ, ∃ (K : AddSubgroup (Fin k → S)) (a : Fin k → S),
        I.solutionSet k = (fun x ↦ a + x) '' (K : Set (Fin k → S)) :=
  Iff.rfl

/-- An interaction family whose solution sets are additive subgroups is group–coset. -/
lemma isGroupCoset_of_addSubgroup {S : Type*} [AddCommGroup S] {I : InteractionFamily S}
    (h : ∀ k : ℕ, ∃ K : AddSubgroup (Fin k → S), I.solutionSet k = (K : Set (Fin k → S))) :
    I.IsGroupCoset := by
  intro k
  obtain ⟨K, hK⟩ := h k
  refine ⟨K, 0, ?_⟩
  rw [hK]
  simp

/-- An interaction family whose solution sets are singletons is group–coset. -/
lemma isGroupCoset_of_singleton {S : Type*} [AddCommGroup S] {I : InteractionFamily S}
    (h : ∀ k : ℕ, ∃ a : Fin k → S, I.solutionSet k = {a}) :
    I.IsGroupCoset := by
  intro k
  obtain ⟨a, ha⟩ := h k
  refine ⟨⊥, a, ?_⟩
  rw [ha]
  ext x
  simp

private lemma inducedModel_solutionSet_eq_preimage {V E S : Type*} [AddCommGroup S] [DecidableEq E]
    (I : InteractionFamily S) (H : MultisetHypergraph V E) {e : E} (he : e ∈ H.edges)
    (l : List V) (hl : (l : Multiset V) = H.inc e) :
    let f : (H.verts → S) →+ (Fin l.length → S) :=
      { toFun := fun s i ↦ s ⟨l[i], H.inc_subset_verts he
          (hl ▸ Multiset.mem_coe.mpr (List.getElem_mem i.isLt))⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    (I.inducedModel H).solutionSet e = f ⁻¹' (I.solutionSet l.length) := by
  intro f
  ext s
  simp only [HypergraphicalModel.mem_solutionSet, Set.mem_preimage,
    InteractionFamily.mem_solutionSet]
  rw [I.inducedModel_phi_of_mem H he s, MultisetHypergraph.restrictState_def]
  have hpmap := multiset_pmap_eq_ofFn (fun v hv ↦ s ⟨v, hv⟩) hl (H.inc_subset_verts he)
  rw [hpmap, I.evalMultiset_ofFn]
  rfl

/-- Every loopless hypergraphical model induced by a group–coset interaction family is
group–coset. -/
theorem IsGroupCoset.inducedModel_of_isLoopless {V E S : Type*} [AddCommGroup S] [DecidableEq E]
    {I : InteractionFamily S} (hgc : I.IsGroupCoset) {H : MultisetHypergraph V E}
    (hH : H.IsLoopless) :
    (I.inducedModel H).IsGroupCoset := by
  classical
  intro e he
  obtain ⟨l, hl⟩ : ∃ l : List V, (l : Multiset V) = H.inc e := Quotient.exists_rep (H.inc e)
  have hnodup : l.Nodup := by
    have hnd : (H.inc e).Nodup := (H.isLoopless_iff.mp hH) e he
    rwa [← hl, Multiset.coe_nodup] at hnd
  let f : (H.verts → S) →+ (Fin l.length → S) :=
    { toFun := fun s i ↦ s ⟨l[i], H.inc_subset_verts he
        (hl ▸ Multiset.mem_coe.mpr (List.getElem_mem i.isLt))⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hsol : (I.inducedModel H).solutionSet e = f ⁻¹' (I.solutionSet l.length) :=
    inducedModel_solutionSet_eq_preimage I H he l hl
  obtain ⟨K, a, hK⟩ := hgc l.length
  let s₀ : H.verts → S := fun v ↦
    if h : ∃ i : Fin l.length, l[i] = v.1 then a (Classical.choose h) else 0
  have hfs₀ : f s₀ = a := by
    funext i
    have hex : ∃ j : Fin l.length, l[j] = l[i] := ⟨i, rfl⟩
    have hval : f s₀ i = a (Classical.choose hex) := by
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, s₀]
      split_ifs
      rfl
    rw [hval]
    have hch : l[(Classical.choose hex : Fin l.length)] = l[i] := Classical.choose_spec hex
    have hij : (Classical.choose hex : Fin l.length).val = i.val :=
      (List.Nodup.getElem_inj_iff hnodup).mp hch
    exact congrArg a (Fin.ext hij)
  have hmem : f s₀ ∈ (fun x ↦ a + x) '' (K : Set (Fin l.length → S)) := by
    refine ⟨0, K.zero_mem, ?_⟩
    dsimp only
    rw [add_zero, hfs₀]
  refine ⟨K.comap f, s₀, ?_⟩
  rw [hsol, hK, preimage_coset_eq_of_mem f K a hmem]

/-- Every hypergraphical model (possibly with loops) induced by a globally satisfiable
group–coset interaction family is group–coset. -/
theorem IsGroupCoset.inducedModel_of_isGloballySatisfiable {V E S : Type*} [AddCommGroup S]
    [DecidableEq E] {I : InteractionFamily S} (hgc : I.IsGroupCoset)
    (hgs : I.IsGloballySatisfiable) (H : MultisetHypergraph V E) :
    (I.inducedModel H).IsGroupCoset := by
  obtain ⟨c, hc⟩ := I.isGloballySatisfiable_iff.mp hgs
  intro e he
  obtain ⟨l, hl⟩ : ∃ l : List V, (l : Multiset V) = H.inc e := Quotient.exists_rep (H.inc e)
  let f : (H.verts → S) →+ (Fin l.length → S) :=
    { toFun := fun s i ↦ s ⟨l[i], H.inc_subset_verts he
        (hl ▸ Multiset.mem_coe.mpr (List.getElem_mem i.isLt))⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hsol : (I.inducedModel H).solutionSet e = f ⁻¹' (I.solutionSet l.length) :=
    inducedModel_solutionSet_eq_preimage I H he l hl
  obtain ⟨K, a, hK⟩ := hgc l.length
  let s₀ : H.verts → S := fun _ ↦ c
  have hmem : f s₀ ∈ (fun x ↦ a + x) '' (K : Set (Fin l.length → S)) := by
    rw [← hK, InteractionFamily.mem_solutionSet]
    exact hc l.length
  refine ⟨K.comap f, s₀, ?_⟩
  rw [hsol, hK, preimage_coset_eq_of_mem f K a hmem]

end InteractionFamily

/-! ### 3. Submodularity for Globally Satisfiable Group–Coset Models -/

private lemma addSubgroup_mem_sup_iff {G : Type*} [AddCommGroup G]
    (H₁ H₂ : AddSubgroup G) (x : G) :
    x ∈ H₁ ⊔ H₂ ↔ ∃ a ∈ H₁, ∃ b ∈ H₂, a + b = x := by
  let S : AddSubgroup G :=
    { carrier := {x | ∃ a ∈ H₁, ∃ b ∈ H₂, a + b = x}
      zero_mem' := ⟨0, H₁.zero_mem, 0, H₂.zero_mem, zero_add 0⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, H₁.add_mem ha₁ ha₂, b₁ + b₂, H₂.add_mem hb₁ hb₂, by abel⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨-a, H₁.neg_mem ha, -b, H₂.neg_mem hb, by abel⟩ }
  have hle : H₁ ⊔ H₂ ≤ S := sup_le
    (fun a ha ↦ ⟨a, ha, 0, H₂.zero_mem, add_zero a⟩)
    (fun b hb ↦ ⟨0, H₁.zero_mem, b, hb, zero_add b⟩)
  refine ⟨fun hx ↦ hle hx, ?_⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  exact (H₁ ⊔ H₂).add_mem ((le_sup_left : H₁ ≤ H₁ ⊔ H₂) ha) ((le_sup_right : H₂ ≤ H₁ ⊔ H₂) hb)

private lemma addSubgroup_card_mul_card {G : Type*} [AddCommGroup G]
    (H₁ H₂ : AddSubgroup G) :
    Nat.card H₁ * Nat.card H₂ = Nat.card ↥(H₁ ⊓ H₂) * Nat.card ↥(H₁ ⊔ H₂) := by
  classical
  have hdecomp : ∀ z : ↥(H₁ ⊔ H₂), ∃ p : H₁ × H₂, p.1.1 + p.2.1 = z.1 := by
    intro z
    obtain ⟨a, ha, b, hb, hab⟩ := (addSubgroup_mem_sup_iff H₁ H₂ z.1).mp z.2
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  let sec : ↥(H₁ ⊔ H₂) → H₁ × H₂ := fun z ↦ Classical.choose (hdecomp z)
  have hsec : ∀ z : ↥(H₁ ⊔ H₂), (sec z).1.1 + (sec z).2.1 = z.1 :=
    fun z ↦ Classical.choose_spec (hdecomp z)
  let hle₁ : H₁ ≤ H₁ ⊔ H₂ := le_sup_left
  let hle₂ : H₂ ≤ H₁ ⊔ H₂ := le_sup_right
  let e : (H₁ × H₂) ≃ (↥(H₁ ⊓ H₂) × ↥(H₁ ⊔ H₂)) :=
    { toFun := fun p ↦
        let z : ↥(H₁ ⊔ H₂) :=
          ⟨p.1.1 + p.2.1, (H₁ ⊔ H₂).add_mem (hle₁ p.1.2) (hle₂ p.2.2)⟩
        let w : ↥(H₁ ⊓ H₂) :=
          ⟨p.1.1 - (sec z).1.1,
            H₁.sub_mem p.1.2 (sec z).1.2,
            by
              have heq : p.1.1 - (sec z).1.1 = (sec z).2.1 - p.2.1 := by
                have h := hsec z
                change (sec z).1.1 + (sec z).2.1 = p.1.1 + p.2.1 at h
                exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h, add_comm])
              rw [heq]
              exact H₂.sub_mem (sec z).2.2 p.2.2⟩
        (w, z)
      invFun := fun q ↦
        (⟨(sec q.2).1.1 + q.1.1, H₁.add_mem (sec q.2).1.2 q.1.2.1⟩,
         ⟨(sec q.2).2.1 - q.1.1, H₂.sub_mem (sec q.2).2.2 q.1.2.2⟩)
      left_inv := fun p ↦ by
        let z : ↥(H₁ ⊔ H₂) :=
          ⟨p.1.1 + p.2.1, (H₁ ⊔ H₂).add_mem (hle₁ p.1.2) (hle₂ p.2.2)⟩
        have h := hsec z
        change (sec z).1.1 + (sec z).2.1 = p.1.1 + p.2.1 at h
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (sec z).1.1 + (p.1.1 - (sec z).1.1) = p.1.1
          abel
        · change (sec z).2.1 - (p.1.1 - (sec z).1.1) = p.2.1
          have h' : (sec z).1.1 + (sec z).2.1 - p.1.1 = p.2.1 := by rw [h]; abel
          rw [← h']
          abel
      right_inv := fun q ↦ by
        have hz : ((sec q.2).1.1 + q.1.1) + ((sec q.2).2.1 - q.1.1) = q.2.1 := by
          calc ((sec q.2).1.1 + q.1.1) + ((sec q.2).2.1 - q.1.1)
              = (sec q.2).1.1 + (sec q.2).2.1 := by abel
            _ = q.2.1 := hsec q.2
        have hzeq : (⟨((sec q.2).1.1 + q.1.1) + ((sec q.2).2.1 - q.1.1),
            (H₁ ⊔ H₂).add_mem (hle₁ (H₁.add_mem (sec q.2).1.2 q.1.2.1))
              (hle₂ (H₂.sub_mem (sec q.2).2.2 q.1.2.2))⟩ : ↥(H₁ ⊔ H₂)) = q.2 :=
          Subtype.ext hz
        refine Prod.ext (Subtype.ext ?_) hzeq
        change ((sec q.2).1.1 + q.1.1) - (sec _).1.1 = q.1.1
        rw [hzeq]
        abel }
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_congr e

namespace HypergraphicalModel

/-- Multiplicative submodularity of the counting function for a globally satisfiable group–coset
hypergraphical model: `R_M(A) * R_M(B) ≤ R_M(A ∪ B) * R_M(A ∩ B)`. -/
theorem countingFunc_mul_le {V E S : Type*} [AddCommGroup S] [Finite S] [DecidableEq E]
    {H : MultisetHypergraph V E} {M : HypergraphicalModel H S}
    (hgs : M.IsGloballySatisfiable) (hgc : M.IsGroupCoset) (A B : Finset E) :
    M.countingFunc A * M.countingFunc B ≤
      M.countingFunc (A ∪ B) * M.countingFunc (A ∩ B) := by
  classical
  obtain ⟨s₀, hs₀⟩ := M.isGloballySatisfiable_iff.mp hgs
  let c : H.verts → S := fun _ ↦ s₀
  have hcoset : ∀ e ∈ H.edges, ∃ K : AddSubgroup (H.verts → S),
      M.solutionSet e = (fun x ↦ c + x) '' (K : Set (H.verts → S)) := by
    intro e he
    obtain ⟨K, a, hK⟩ := hgc e he
    have hc_mem : c ∈ (fun x ↦ a + x) '' (K : Set (H.verts → S)) := by
      rw [← hK, M.mem_solutionSet]
      exact hs₀ e he
    obtain ⟨k₀, hk₀, hck₀⟩ := hc_mem
    dsimp only at hck₀
    refine ⟨K, ?_⟩
    rw [hK]
    ext s
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k - k₀, K.sub_mem hk hk₀, ?_⟩
      rw [← hck₀]
      abel
    · rintro ⟨x, hx, rfl⟩
      refine ⟨k₀ + x, K.add_mem hk₀ hx, ?_⟩
      rw [← hck₀, add_assoc]
  let Ke : E → AddSubgroup (H.verts → S) := fun e ↦
    if he : e ∈ H.edges then Classical.choose (hcoset e he) else ⊤
  have hKe : ∀ e ∈ H.edges,
      M.solutionSet e = (fun x ↦ c + x) '' (Ke e : Set (H.verts → S)) := by
    intro e he
    have hKe_eq : Ke e = Classical.choose (hcoset e he) := by
      dsimp only [Ke]
      split_ifs
      rfl
    rw [hKe_eq]
    exact Classical.choose_spec (hcoset e he)
  let sub : Finset E → AddSubgroup (H.verts → S) := fun X ↦
    ⨅ (e : E) (_ : e ∈ X) (_ : e ∈ H.edges), Ke e
  have hmem_sub : ∀ (X : Finset E) (x : H.verts → S),
      x ∈ sub X ↔ ∀ e ∈ X, e ∈ H.edges → x ∈ Ke e := by
    intro X x
    simp [sub]
  have hcard_eq : ∀ X : Finset E, M.countingFunc X = Nat.card ↥(sub X) := by
    intro X
    rw [M.countingFunc_eq_natCard_solutionSet]
    refine Nat.card_congr
      { toFun := fun s ↦ ⟨s.1 - c, (hmem_sub X (s.1 - c)).mpr fun e heX heH ↦ by
          have hs : s.1 ∈ M.solutionSet e :=
            (M.mem_solutionSet e s.1).mpr ((M.mem_subsetSolutionSet X s.1).mp s.2 e heX heH)
          rw [hKe e heH] at hs
          obtain ⟨x, hx, hcx⟩ := hs
          dsimp only at hcx
          have hxe : s.1 - c = x := by rw [← hcx]; abel
          rwa [hxe]⟩
        invFun := fun x ↦ ⟨c + x.1, (M.mem_subsetSolutionSet X (c + x.1)).mpr fun e heX heH ↦ by
          have hx : x.1 ∈ Ke e := (hmem_sub X x.1).mp x.2 e heX heH
          have hmem : c + x.1 ∈ M.solutionSet e := by
            rw [hKe e heH]
            exact ⟨x.1, hx, rfl⟩
          exact (M.mem_solutionSet e (c + x.1)).mp hmem⟩
        left_inv := fun s ↦ Subtype.ext (by ext v; simp only [Pi.add_apply, Pi.sub_apply]; abel)
        right_inv := fun x ↦ Subtype.ext (by ext v; simp only [Pi.add_apply, Pi.sub_apply]; abel) }
  have hinf : sub A ⊓ sub B = sub (A ∪ B) := by
    ext x
    simp only [AddSubgroup.mem_inf, hmem_sub, Finset.mem_union]
    constructor
    · rintro ⟨hA, hB⟩ e (heA | heB) heH
      · exact hA e heA heH
      · exact hB e heB heH
    · intro hAB
      exact ⟨fun e heA heH ↦ hAB e (Or.inl heA) heH, fun e heB heH ↦ hAB e (Or.inr heB) heH⟩
  have hsup : sub A ⊔ sub B ≤ sub (A ∩ B) := by
    refine sup_le ?_ ?_
    · intro x hx
      rw [hmem_sub] at hx ⊢
      intro e he heH
      exact hx e (Finset.mem_inter.mp he).1 heH
    · intro x hx
      rw [hmem_sub] at hx ⊢
      intro e he heH
      exact hx e (Finset.mem_inter.mp he).2 heH
  have hcard_sup_le : Nat.card ↥(sub A ⊔ sub B) ≤ Nat.card ↥(sub (A ∩ B)) := by
    have : Finite ↥(sub (A ∩ B)) := inferInstance
    exact Nat.card_le_card_of_injective (AddSubgroup.inclusion hsup)
      (AddSubgroup.inclusion_injective hsup)
  rw [hcard_eq A, hcard_eq B, hcard_eq (A ∪ B), hcard_eq (A ∩ B),
    addSubgroup_card_mul_card (sub A) (sub B), hinf]
  exact Nat.mul_le_mul_left _ hcard_sup_le

/-- Submodularity of the rank function for a globally satisfiable group–coset hypergraphical
model over a finite spin group with `1 < Nat.card S`. -/
theorem rankFunc_submodular {V E S : Type*} [AddCommGroup S] [Finite S] [DecidableEq E]
    {H : MultisetHypergraph V E} {M : HypergraphicalModel H S}
    (hq : 1 < Nat.card S) (hgs : M.IsGloballySatisfiable) (hgc : M.IsGroupCoset)
    (A B : Finset E) :
    M.rankFunc (A ∪ B) + M.rankFunc (A ∩ B) ≤ M.rankFunc A + M.rankFunc B := by
  have hA : 0 < M.countingFunc A := hgs.countingFunc_pos A
  have hB : 0 < M.countingFunc B := hgs.countingFunc_pos B
  have hAB : 0 < M.countingFunc (A ∪ B) := hgs.countingFunc_pos (A ∪ B)
  have hAiB : 0 < M.countingFunc (A ∩ B) := hgs.countingFunc_pos (A ∩ B)
  rw [M.rankFunc_def (A ∪ B), M.rankFunc_def (A ∩ B), M.rankFunc_def A, M.rankFunc_def B,
    ite_eq_right_iff.mpr fun h ↦ (hAB.ne' h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hAiB.ne' h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hA.ne' h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hB.ne' h).elim,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  have hq1 : (1 : ℝ) < (Nat.card S : ℝ) := by exact_mod_cast hq
  have hApos : (0 : ℝ) < (M.countingFunc A : ℝ) := Nat.cast_pos.mpr hA
  have hBpos : (0 : ℝ) < (M.countingFunc B : ℝ) := Nat.cast_pos.mpr hB
  have hABpos : (0 : ℝ) < (M.countingFunc (A ∪ B) : ℝ) := Nat.cast_pos.mpr hAB
  have hAiBpos : (0 : ℝ) < (M.countingFunc (A ∩ B) : ℝ) := Nat.cast_pos.mpr hAiB
  have hmul : (M.countingFunc A : ℝ) * (M.countingFunc B : ℝ) ≤
      (M.countingFunc (A ∪ B) : ℝ) * (M.countingFunc (A ∩ B) : ℝ) := by
    exact_mod_cast M.countingFunc_mul_le hgs hgc A B
  have hlog : Real.logb (Nat.card S : ℝ) ((M.countingFunc A : ℝ) * (M.countingFunc B : ℝ)) ≤
      Real.logb (Nat.card S : ℝ)
        ((M.countingFunc (A ∪ B) : ℝ) * (M.countingFunc (A ∩ B) : ℝ)) :=
    Real.logb_le_logb_of_le hq1 (mul_pos hApos hBpos) hmul
  rw [Real.logb_mul hApos.ne' hBpos.ne', Real.logb_mul hABpos.ne' hAiBpos.ne'] at hlog
  linarith

end HypergraphicalModel

/-! ### 4. Integer-Valuedness for Contraction-Closed Interaction Families -/

namespace InteractionFamily

/-- For a contraction-closed interaction family `I` over a finite spin set `S` and any
loopless hypergraph `H`, every counting function value `(I.inducedModel H).countingFunc A` is a
power `Nat.card S ^ (#H.verts - r)` for some `r ≤ #H.verts`. -/
theorem countingFunc_eq_pow_of_contractionClosed {V E S : Type*} [DecidableEq E]
    [Finite S] {I : InteractionFamily S} (hI : I.IsContractionClosed)
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) (A : Finset E) :
    ∃ r : ℕ, r ≤ #H.verts ∧
      (I.inducedModel H).countingFunc A = Nat.card S ^ (#H.verts - r) := by
  classical
  have hmain : ∀ (n : ℕ) {H : MultisetHypergraph V E}, H.IsLoopless →
      ∀ {A : Finset E}, A ⊆ H.edges → #A = n →
        ∃ r : ℕ, r ≤ #H.verts ∧
          (I.inducedModel H).countingFunc A = Nat.card S ^ (#H.verts - r) := by
    intro n
    induction n with
    | zero =>
      intro H _ A _ hcard
      have hAempty : A = ∅ := Finset.card_eq_zero.mp hcard
      subst hAempty
      exact ⟨0, Nat.zero_le _, by simp [HypergraphicalModel.countingFunc_empty]⟩
    | succ n ih =>
      intro H hH A hA hcard
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, heA⟩ := hne
      have he : e ∈ H.edges := hA heA
      let A' : Finset E := A.erase e
      have hA'sub : A' ⊆ H.edges.erase e := Finset.erase_subset_erase e hA
      have hA'card : #A' = n := by
        dsimp only [A']
        rw [Finset.card_erase_of_mem heA]
        omega
      have hfr : I.IsFuncRepr := (I.isContractionClosed_iff.mp hI).1
      have hdecomp : Nonempty (FuncDecomp I (H.inc e).card) :=
        (I.isFuncRepr_iff.mp hfr).2.2 (H.inc e).card
      let d : FuncDecomp I (H.inc e).card := Classical.choice hdecomp
      have hcard_ev : #(H.edgeVerts e) = (H.inc e).card := by
        rw [MultisetHypergraph.edgeVerts_def]
        exact Multiset.toFinset_card_of_nodup ((H.isLoopless_iff.mp hH) e he)
      let enum : Fin (H.inc e).card ≃ H.edgeVerts e :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard_ev])
      let hcc : I.IsContractionClosedAt d := (I.isContractionClosed_iff.mp hI).2 _ d
      let H' : MultisetHypergraph V E := d.contractHypergraph hcc hH he enum
      have hH' : H'.IsLoopless := d.contractHypergraph_isLoopless hcc hH he enum
      have hA'sub' : A' ⊆ H'.edges := by
        rw [d.contractHypergraph_edges]
        exact hA'sub
      obtain ⟨r', hr', hpow'⟩ := ih hH' hA'sub' hA'card
      have hsub : d.depVerts enum ⊆ H.verts := d.depVerts_subset_verts he enum
      have hcard_dep : #(d.depVerts enum) = #d.dep := d.card_depVerts_eq enum
      have hdep_le : #d.dep ≤ #H.verts := by
        rw [← hcard_dep]
        exact Finset.card_le_card hsub
      have hverts' : #H'.verts = #H.verts - #d.dep := by
        rw [d.contractHypergraph_verts, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          hcard_dep]
      refine ⟨#d.dep + r', by omega, ?_⟩
      have hstep : (I.inducedModel H).countingFunc A = (I.inducedModel H').countingFunc A' := by
        rw [← Finset.insert_erase heA]
        simpa only [FuncDecomp.contractModel_eq_inducedModel] using
          d.countingFunc_insert_eq_contractModel hI hH he enum hA'sub
      rw [hstep, hpow', hverts']
      congr 1
      omega
  rw [← (I.inducedModel H).countingFunc_inter_edges A]
  exact hmain #(A ∩ H.edges) hH Finset.inter_subset_right rfl

/-- For a contraction-closed interaction family `I` over a finite spin set with `1 < Nat.card S`
and any loopless hypergraph `H`, every rank value `(I.inducedModel H).rankFunc A` is a
nonnegative integer bounded above by `#H.verts`. -/
theorem rankFunc_eq_nat_of_contractionClosed {V E S : Type*} [DecidableEq E] [Finite S]
    {I : InteractionFamily S} (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) (A : Finset E) :
    ∃ r : ℕ, r ≤ #H.verts ∧ (I.inducedModel H).rankFunc A = ((r : ℝ) : WithTop ℝ) := by
  obtain ⟨r, hr, hpow⟩ := I.countingFunc_eq_pow_of_contractionClosed hI hH A
  refine ⟨r, hr, ?_⟩
  rw [(I.inducedModel H).rankFunc_eq_of_countingFunc_eq_pow hq hpow]
  congr 1
  rw [Nat.cast_sub hr]
  ring

end InteractionFamily

/-! ### 5. Natural-Number Rank and Polymatroid Construction -/

namespace HypergraphicalModel

variable {V E S : Type*} {H : MultisetHypergraph V E}

/-- Natural-number rank candidate `#H.verts - Nat.log (Nat.card S) (M.countingFunc A)`. -/
noncomputable def natRank (M : HypergraphicalModel H S) (A : Finset E) : ℕ :=
  #H.verts - Nat.log (Nat.card S) (M.countingFunc A)

/-- Definitional unfolding of `HypergraphicalModel.natRank`. -/
lemma natRank_def (M : HypergraphicalModel H S) (A : Finset E) :
    M.natRank A = #H.verts - Nat.log (Nat.card S) (M.countingFunc A) := by
  rfl

/-- `M.natRank` depends only on `A ∩ H.edges`. -/
@[simp] lemma natRank_inter_edges [DecidableEq E] (M : HypergraphicalModel H S) (A : Finset E) :
    M.natRank (A ∩ H.edges) = M.natRank A := by
  simp only [natRank_def, countingFunc_inter_edges]

/-- `M.natRank A` is bounded above by `#H.verts`. -/
lemma natRank_le_card_verts (M : HypergraphicalModel H S) (A : Finset E) :
    M.natRank A ≤ #H.verts :=
  Nat.sub_le _ _

/-- Normalization of `M.natRank` at the empty edge set when `1 < Nat.card S`. -/
@[simp] lemma natRank_empty (M : HypergraphicalModel H S) (hq : 1 < Nat.card S) :
    M.natRank ∅ = 0 := by
  rw [natRank_def, M.countingFunc_empty, Nat.log_pow hq #H.verts, Nat.sub_self]

/-- Exact evaluation of `M.natRank A` when `M.countingFunc A = Nat.card S ^ (#H.verts - r)`. -/
lemma natRank_eq_of_countingFunc_eq_pow (M : HypergraphicalModel H S) (hq : 1 < Nat.card S)
    {A : Finset E} {r : ℕ} (hr : r ≤ #H.verts)
    (hk : M.countingFunc A = Nat.card S ^ (#H.verts - r)) :
    M.natRank A = r := by
  rw [natRank_def, hk, Nat.log_pow hq (#H.verts - r)]
  omega

/-- Monotonicity of `M.natRank` for finite spin set `S`. -/
lemma natRank_mono [Finite S] (M : HypergraphicalModel H S) {A B : Finset E} (hAB : A ⊆ B) :
    M.natRank A ≤ M.natRank B := by
  rw [natRank_def, natRank_def]
  exact Nat.sub_le_sub_left (Nat.log_mono_right (M.countingFunc_antitone hAB)) #H.verts

end HypergraphicalModel

namespace InteractionFamily

/-- For a contraction-closed interaction family `I` over a finite spin set with `1 < Nat.card S`
and any loopless hypergraph `H`, the `WithTop ℝ`-valued rank function agrees with `natRank`. -/
theorem rankFunc_eq_natRank_of_contractionClosed {V E S : Type*} [DecidableEq E] [Finite S]
    {I : InteractionFamily S} (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) (A : Finset E) :
    (I.inducedModel H).rankFunc A = (((I.inducedModel H).natRank A : ℝ) : WithTop ℝ) := by
  obtain ⟨r, hr, hpow⟩ := I.countingFunc_eq_pow_of_contractionClosed hI hH A
  rw [(I.inducedModel H).natRank_eq_of_countingFunc_eq_pow hq hr hpow,
    (I.inducedModel H).rankFunc_eq_of_countingFunc_eq_pow hq hpow]
  congr 1
  rw [Nat.cast_sub hr]
  ring

private lemma natRank_submodular_of_contractionClosed {V E S : Type*} [AddCommGroup S] [Finite S]
    [DecidableEq E] {I : InteractionFamily S} (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    (hgc : I.IsGroupCoset) {H : MultisetHypergraph V E} (hH : H.IsLoopless) (A B : Finset E) :
    (I.inducedModel H).natRank (A ∩ B) + (I.inducedModel H).natRank (A ∪ B) ≤
      (I.inducedModel H).natRank A + (I.inducedModel H).natRank B := by
  have hne : Nonempty S := (Nat.card_pos_iff.mp (lt_trans zero_lt_one hq)).1
  have hgs : (I.inducedModel H).IsGloballySatisfiable :=
    (I.isGloballySatisfiable_of_contractionClosed hI).inducedModel H
  have hgcM : (I.inducedModel H).IsGroupCoset := hgc.inducedModel_of_isLoopless hH
  have hsub := (I.inducedModel H).rankFunc_submodular hq hgs hgcM A B
  rw [I.rankFunc_eq_natRank_of_contractionClosed hq hI hH (A ∪ B),
    I.rankFunc_eq_natRank_of_contractionClosed hq hI hH (A ∩ B),
    I.rankFunc_eq_natRank_of_contractionClosed hq hI hH A,
    I.rankFunc_eq_natRank_of_contractionClosed hq hI hH B,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hsub
  have hnat : (I.inducedModel H).natRank (A ∪ B) + (I.inducedModel H).natRank (A ∩ B) ≤
      (I.inducedModel H).natRank A + (I.inducedModel H).natRank B := by
    exact_mod_cast hsub
  omega

/-- The polymatroid on ground set `H.edges` associated to a contraction-closed group–coset
interaction family `I` on a loopless hypergraph `H`. -/
noncomputable def toPolymatroid {V E S : Type*} [AddCommGroup S] [Finite S] [DecidableEq E]
    (I : InteractionFamily S) (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    (hgc : I.IsGroupCoset) {H : MultisetHypergraph V E} (hH : H.IsLoopless) :
    Polymatroid E :=
  Polymatroid.ofSetRank (H.edges : Set E) H.edges.finite_toSet
    (fun X ↦ (I.inducedModel H).natRank
      (H.edges.finite_toSet.subset (Set.inter_subset_right : X ∩ (H.edges : Set E) ⊆ _)).toFinset)
    (by
      have hemp : (H.edges.finite_toSet.subset
          (Set.inter_subset_right : (∅ : Set E) ∩ (H.edges : Set E) ⊆ _)).toFinset = ∅ := by
        ext e; simp
      rw [hemp, (I.inducedModel H).natRank_empty hq])
    (by
      intro X Y hXY _
      apply (I.inducedModel H).natRank_mono
      intro e he
      simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff] at he ⊢
      exact ⟨hXY he.1, he.2⟩)
    (by
      intro X Y _ _
      let FX := (H.edges.finite_toSet.subset
        (Set.inter_subset_right : X ∩ (H.edges : Set E) ⊆ _)).toFinset
      let FY := (H.edges.finite_toSet.subset
        (Set.inter_subset_right : Y ∩ (H.edges : Set E) ⊆ _)).toFinset
      have hinter : (H.edges.finite_toSet.subset
          (Set.inter_subset_right : (X ∩ Y) ∩ (H.edges : Set E) ⊆ _)).toFinset = FX ∩ FY := by
        ext e; simp [FX, FY]; tauto
      have hunion : (H.edges.finite_toSet.subset
          (Set.inter_subset_right : (X ∪ Y) ∩ (H.edges : Set E) ⊆ _)).toFinset = FX ∪ FY := by
        ext e; simp [FX, FY]; tauto
      rw [hinter, hunion]
      exact natRank_submodular_of_contractionClosed hq hI hgc hH FX FY)

/-- The ground set of `I.toPolymatroid hq hI hgc hH` is `(H.edges : Set E)`. -/
@[simp] lemma toPolymatroid_ground {V E S : Type*} [AddCommGroup S] [Finite S] [DecidableEq E]
    (I : InteractionFamily S) (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    (hgc : I.IsGroupCoset) {H : MultisetHypergraph V E} (hH : H.IsLoopless) :
    (I.toPolymatroid hq hI hgc hH).E = (H.edges : Set E) :=
  Polymatroid.ofSetRank_ground ..

/-- On any finite edge subset `A : Finset E`, the rank of `I.toPolymatroid hq hI hgc hH` agrees
with `(I.inducedModel H).natRank A`. -/
@[simp] lemma toPolymatroid_rk_coe {V E S : Type*} [AddCommGroup S] [Finite S] [DecidableEq E]
    (I : InteractionFamily S) (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    (hgc : I.IsGroupCoset) {H : MultisetHypergraph V E} (hH : H.IsLoopless) (A : Finset E) :
    (I.toPolymatroid hq hI hgc hH).rk (A : Set E) = (I.inducedModel H).natRank A := by
  change (Polymatroid.ofSetRank ..).rk (A : Set E) = _
  rw [Polymatroid.ofSetRank_rk]
  have hfin : (H.edges.finite_toSet.subset
      (Set.inter_subset_right :
        ((A : Set E) ∩ (H.edges : Set E)) ∩ (H.edges : Set E) ⊆ _)).toFinset = A ∩ H.edges := by
    ext e
    simp
  rw [hfin, (I.inducedModel H).natRank_inter_edges]

/-- The total rank of `I.toPolymatroid hq hI hgc hH` equals `(I.inducedModel H).natRank H.edges`.
-/
@[simp] lemma toPolymatroid_r {V E S : Type*} [AddCommGroup S] [Finite S] [DecidableEq E]
    (I : InteractionFamily S) (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    (hgc : I.IsGroupCoset) {H : MultisetHypergraph V E} (hH : H.IsLoopless) :
    (I.toPolymatroid hq hI hgc hH).r = (I.inducedModel H).natRank H.edges := by
  rw [Polymatroid.r_def, I.toPolymatroid_ground hq hI hgc hH, I.toPolymatroid_rk_coe]

/-- The `WithTop ℝ`-valued rank function of `I.inducedModel H` coincides with the rank function
of `I.toPolymatroid hq hI hgc hH` on every `A : Finset E`. -/
theorem rankFunc_eq_toPolymatroid_rk {V E S : Type*} [AddCommGroup S] [Finite S] [DecidableEq E]
    (I : InteractionFamily S) (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    (hgc : I.IsGroupCoset) {H : MultisetHypergraph V E} (hH : H.IsLoopless) (A : Finset E) :
    (I.inducedModel H).rankFunc A =
      (((I.toPolymatroid hq hI hgc hH).rk (A : Set E) : ℝ) : WithTop ℝ) := by
  rw [I.toPolymatroid_rk_coe hq hI hgc hH A,
    I.rankFunc_eq_natRank_of_contractionClosed hq hI hH A]

/-- If every active edge `e ∈ H.edges` has singleton rank at most `k`, then
`I.toPolymatroid hq hI hgc hH` is a `k`-polymatroid. -/
theorem toPolymatroid_isKPolymatroid {V E S : Type*} [AddCommGroup S] [Finite S] [DecidableEq E]
    (I : InteractionFamily S) (hq : 1 < Nat.card S) (hI : I.IsContractionClosed)
    (hgc : I.IsGroupCoset) {H : MultisetHypergraph V E} (hH : H.IsLoopless) {k : ℕ}
    (hk : ∀ e ∈ H.edges, (I.inducedModel H).natRank {e} ≤ k) :
    (I.toPolymatroid hq hI hgc hH).IsKPolymatroid k := by
  rw [Polymatroid.isKPolymatroid_def, I.toPolymatroid_ground hq hI hgc hH]
  intro e he
  rw [← Finset.coe_singleton, I.toPolymatroid_rk_coe hq hI hgc hH {e}]
  exact hk e he

end InteractionFamily

end Papers.arxiv_2608_14628
