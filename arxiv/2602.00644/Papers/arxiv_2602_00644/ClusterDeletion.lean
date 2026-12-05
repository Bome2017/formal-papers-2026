module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00644.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 1): Cluster Vertex Deletion + `h` Kernelization and Pathwidth Bound

This module formalizes the first half of Section 4 of arXiv:2602.00644:

* **Lemma 4 (`lem1`)**: For an optimal `T_{h+1}`-free edge deletion set `F` and any connected
  component `C` of `G \ X` (where `X` is a cluster vertex deletion set), the subset `C' ⊆ C` of
  vertices in components of `G \ F` disjoint from `X` induces a disjoint union of cliques in
  `G \ F` with at most one clique of size strictly less than `h`.
* **Reduction Rule 1 (`redn1`) and Lemma 5**: If a neighborhood twin class `P_S ⊆ C` satisfies
  `|P_S| ≥ |X| * (h - 1) + h`, deleting any `h` vertices of `P_S` and decreasing `k` by
  `h * (|C| - h + |S|)` is safe (preserves yes/no equivalence).
* **Theorem 6**: In a reduced instance, every connected component of `G \ X` has size at most
  `2^|X| * (|X| + 1) * (h - 1)`, and `G` admits an explicit path decomposition `B_i = X ∪ C_i` of
  width at most `|X| + 2^|X| * (|X| + 1) * (h - 1)`, together with the DP state-space bound.

## Main results

* `Papers.arxiv_2602_00644.lemma4_at_most_one_small_component`
* `Papers.arxiv_2602_00644.lemma4_exists_size_h_component`
* `Papers.arxiv_2602_00644.lemma5_reductionRule1_safe`
* `Papers.arxiv_2602_00644.theorem6_reduced_component_card_le`
* `Papers.arxiv_2602_00644.theorem6_pathwidth_le`
-/

public section

namespace Papers.arxiv_2602_00644

open SimpleGraph Finset

section ClusterComponents

variable {V : Type*}

/-- A finite vertex subset `C` is a *cluster component* of `G \ X` if `C` is disjoint from `X`,
induces a clique in `G`, and every neighbor of `C` outside `C` lies in `X`. -/
@[expose]
def IsClusterComponent (G : SimpleGraph V) (X C : Finset V) : Prop :=
  Disjoint C X ∧
  (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
  (∀ u ∈ C, ∀ v : V, G.Adj u v → v ∈ C ∨ v ∈ X)

/-- Finite vertex set of a connected component `K` of `G[V \ X]`. -/
@[expose]
noncomputable def cvdCompFinset [Fintype V] (G : SimpleGraph V) (X : Finset V)
    (K : (G.induce (X : Set V)ᶜ).ConnectedComponent) : Finset V :=
  let _ := Classical.decEq V
  let _ : ∀ (v : V) (hv : v ∉ X), Decidable (⟨v, hv⟩ ∈ K.supp) :=
    fun _ _ ↦ Classical.propDecidable _
  Finset.univ.filter fun v : V ↦ ∃ hv : v ∉ X, ⟨v, hv⟩ ∈ K.supp

/-- Every connected component of `G[V \ X]` (when `X` is a cluster vertex deletion set) defines a
`IsClusterComponent G X C`. -/
theorem isClusterComponent_of_connectedComponent [Fintype V]
    {G : SimpleGraph V} {X : Finset V} (hX : IsClusterGraph (G.induce (X : Set V)ᶜ))
    (K : (G.induce (X : Set V)ᶜ).ConnectedComponent) :
    IsClusterComponent G X (cvdCompFinset G X K) := by
  classical
  set C := cvdCompFinset G X K
  have hmemC : ∀ v, v ∈ C ↔ ∃ hv : v ∉ X, ⟨v, hv⟩ ∈ K.supp := fun v ↦ by
    simp [C, cvdCompFinset]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvC hvX
    obtain ⟨hv, _⟩ := (hmemC v).mp hvC
    exact hv hvX
  · intro u hu v hv huv
    obtain ⟨huX, huK⟩ := (hmemC u).mp hu
    obtain ⟨hvX, hvK⟩ := (hmemC v).mp hv
    have hreach : (G.induce (X : Set V)ᶜ).Reachable ⟨u, huX⟩ ⟨v, hvX⟩ := by
      rw [ConnectedComponent.mem_supp_iff] at huK hvK
      exact ConnectedComponent.exact (huK.trans hvK.symm)
    obtain ⟨w⟩ := hreach
    have walk_adj : ∀ {a b : ((X : Set V)ᶜ : Set V)},
        (G.induce (X : Set V)ᶜ).Walk a b → a ≠ b → (G.induce (X : Set V)ᶜ).Adj a b := by
      intro a b p
      induction p with
      | nil => intro hne; exact (hne rfl).elim
      | @cons p₁ p₂ p₃ hp₁₂ rest ih =>
        intro hne
        by_cases h23 : p₂ = p₃
        · subst h23; exact hp₁₂
        · exact hX hp₁₂ (ih h23) hne
    exact walk_adj w (fun h ↦ huv (congrArg Subtype.val h))
  · intro u hu v huv
    by_cases hvX : v ∈ X
    · exact .inr hvX
    · left
      obtain ⟨huX, huK⟩ := (hmemC u).mp hu
      refine (hmemC v).mpr ⟨hvX, ?_⟩
      rw [ConnectedComponent.mem_supp_iff] at huK ⊢
      rw [← huK, ConnectedComponent.eq]
      exact (show (G.induce (X : Set V)ᶜ).Adj ⟨v, hvX⟩ ⟨u, huX⟩ from huv.symm).reachable

/-- The subset `C' ⊆ C` of vertices whose connected component in `G \ F` does not intersect `X`. -/
@[expose]
noncomputable def cvdIsolatedPart (G : SimpleGraph V) (X C : Finset V)
    (F : Finset (Sym2 V)) : Finset V :=
  let _ : DecidableRel (G.deleteEdges (F : Set (Sym2 V))).Reachable := Classical.decRel _
  C.filter fun v ↦ ∀ x ∈ X, ¬ (G.deleteEdges (F : Set (Sym2 V))).Reachable v x

/-- Membership characterization for `cvdIsolatedPart G X C F`. -/
theorem mem_cvdIsolatedPart {G : SimpleGraph V} {X C : Finset V}
    {F : Finset (Sym2 V)} {v : V} :
    v ∈ cvdIsolatedPart G X C F ↔
      v ∈ C ∧ ∀ x ∈ X, ¬ (G.deleteEdges (F : Set (Sym2 V))).Reachable v x := by
  simp [cvdIsolatedPart]

/-- The neighborhood twin class `P_S := {v ∈ C | N_G(v) ∩ X = S}` for `S ⊆ X`. -/
@[expose]
noncomputable def cvdTwinClass (G : SimpleGraph V) (X C S : Finset V) : Finset V :=
  let _ := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  C.filter fun v ↦ X.filter (fun x ↦ G.Adj v x) = S

/-- Membership characterization for `cvdTwinClass G X C S`. -/
theorem mem_cvdTwinClass {G : SimpleGraph V} [DecidableRel G.Adj]
    {X C S : Finset V} {v : V} :
    v ∈ cvdTwinClass G X C S ↔ v ∈ C ∧ X.filter (fun x ↦ G.Adj v x) = S := by
  classical
  simp only [cvdTwinClass, Finset.mem_filter]
  constructor <;> rintro ⟨hv, h⟩ <;> refine ⟨hv, ?_⟩
  · rw [← h]; ext x; simp
  · rw [← h]; ext x; simp

/-- Any two distinct vertices in the same twin class `cvdTwinClass G X C S` are true twins
in `G`. -/
theorem isTrueTwin_of_mem_cvdTwinClass {G : SimpleGraph V} {X C S : Finset V}
    (hC : IsClusterComponent G X C) {u v : V}
    (hu : u ∈ cvdTwinClass G X C S) (hv : v ∈ cvdTwinClass G X C S) (hne : u ≠ v) :
    G.IsTrueTwin u v := by
  classical
  simp only [cvdTwinClass, Finset.mem_filter] at hu hv
  refine ⟨hC.2.1 u hu.1 v hv.1 hne, fun w hwu hwv ↦ ?_⟩
  constructor
  · intro huw
    rcases hC.2.2 u hu.1 w huw with hwC | hwX
    · exact hC.2.1 v hv.1 w hwC hwv.symm
    · have hwS : w ∈ S := hu.2 ▸ Finset.mem_filter.mpr ⟨hwX, huw⟩
      have hwV : w ∈ X.filter (fun x ↦ G.Adj v x) := hv.2.symm ▸ hwS
      exact (Finset.mem_filter.mp hwV).2
  · intro hvw
    rcases hC.2.2 v hv.1 w hvw with hwC | hwX
    · exact hC.2.1 u hu.1 w hwC hwu.symm
    · have hwS : w ∈ S := hv.2 ▸ Finset.mem_filter.mpr ⟨hwX, hvw⟩
      have hwU : w ∈ X.filter (fun x ↦ G.Adj u x) := hu.2.symm ▸ hwS
      exact (Finset.mem_filter.mp hwU).2

/-- Every vertex in `C'` has its entire connected component in `G \ F` contained in `C'`. -/
theorem reachable_subset_cvdIsolatedPart {G : SimpleGraph V} {X C : Finset V}
    (hC : IsClusterComponent G X C) {F : Finset (Sym2 V)} {u v : V}
    (hu : u ∈ cvdIsolatedPart G X C F)
    (hr : (G.deleteEdges (F : Set (Sym2 V))).Reachable u v) :
    v ∈ cvdIsolatedPart G X C F := by
  classical
  simp only [cvdIsolatedPart, Finset.mem_filter] at hu ⊢
  refine ⟨?_, fun x hx hrvx ↦ hu.2 x hx (hr.trans hrvx)⟩
  obtain ⟨w⟩ := hr
  have stay : ∀ {a b : V}, (G.deleteEdges (F : Set (Sym2 V))).Walk a b →
      a ∈ C → (∀ x ∈ X, ¬ (G.deleteEdges (F : Set (Sym2 V))).Reachable a x) → b ∈ C := by
    intro a b p
    induction p with
    | nil => intro ha _; exact ha
    | @cons p₁ p₂ p₃ hp₁₂ rest ih =>
      intro hp₁ hno
      have hadj : G.Adj p₁ p₂ := (deleteEdges_adj.mp hp₁₂).1
      rcases hC.2.2 p₁ hp₁ p₂ hadj with hp₂C | hp₂X
      · exact ih hp₂C (fun x hx hr2x ↦ hno x hx (hp₁₂.reachable.trans hr2x))
      · exact (hno p₂ hp₂X hp₁₂.reachable).elim
  exact stay w hu.1 hu.2

/-- Every edge of `G` between `C'` and `V \ C'` must belong to `F`. -/
theorem mem_of_adj_cvdIsolatedPart {G : SimpleGraph V} {X C : Finset V}
    (hC : IsClusterComponent G X C) {F : Finset (Sym2 V)} {u v : V}
    (hu : u ∈ cvdIsolatedPart G X C F) (hv : v ∉ cvdIsolatedPart G X C F)
    (hadj : G.Adj u v) : s(u, v) ∈ F := by
  by_contra hnot
  have hdel : (G.deleteEdges (F : Set (Sym2 V))).Adj u v :=
    deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnot (Finset.mem_coe.mp hm)⟩
  exact hv (reachable_subset_cvdIsolatedPart hC hu hdel.reachable)

/-- Any vertex `v ∈ C \ C'` lies in a component of `G \ F` intersecting `X`. Hence
`|(C \ C')| ≤ |X| * (h - 1)` whenever `HasBoundedComponents (G \ F) h`. -/
theorem card_sdiff_cvdIsolatedPart_le [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {X C : Finset V} (hC : IsClusterComponent G X C) {F : Finset (Sym2 V)} {h : ℕ}
    (hFbnd : HasBoundedComponents (G.deleteEdges (F : Set (Sym2 V))) h) :
    (C \ cvdIsolatedPart G X C F).card ≤ X.card * (h - 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set G' := G.deleteEdges (F : Set (Sym2 V))
  have hsub : C \ cvdIsolatedPart G X C F ⊆
      X.biUnion fun x ↦ (Finset.univ.filter fun v ↦ G'.Reachable x v).erase x := by
    intro v hv
    obtain ⟨hvC, hvNot⟩ := Finset.mem_sdiff.mp hv
    simp only [cvdIsolatedPart, Finset.mem_filter, hvC, true_and, not_forall, Classical.not_not]
      at hvNot
    obtain ⟨x, hxX, hrvx⟩ := hvNot
    refine Finset.mem_biUnion.mpr ⟨x, hxX, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
    · intro hvx; subst hvx; exact Finset.disjoint_left.mp hC.1 hvC hxX
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrvx.symm⟩
  calc
    (C \ cvdIsolatedPart G X C F).card
      ≤ (X.biUnion fun x ↦ (Finset.univ.filter fun v ↦ G'.Reachable x v).erase x).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ X, ((Finset.univ.filter fun v ↦ G'.Reachable x v).erase x).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ X, (h - 1) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hcard : (Finset.univ.filter fun v ↦ G'.Reachable x v).card ≤ h :=
          (hasBoundedComponents_iff_card_filter.mp hFbnd) x
        have hxmem : x ∈ Finset.univ.filter fun v ↦ G'.Reachable x v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, Reachable.refl x⟩
        rw [Finset.card_erase_of_mem hxmem]
        omega
    _ = X.card * (h - 1) := by rw [Finset.sum_const, smul_eq_mul]

end ClusterComponents

section Lemma4

variable {V : Type*}

/-- **Lemma 4 (`lem1`), core exchange statement**: In an optimal solution `F`, among all connected
components of `G \ F` contained in `C'`, at most one can have size strictly less than `h`.
Equivalently, any two distinct vertices `u₁, u₂ ∈ C'` in distinct components of `G \ F` cannot both
have components of size `≤ h - 1`. -/
theorem lemma4_at_most_one_small_component [Fintype V] {G : SimpleGraph V}
    {X C : Finset V} (hC : IsClusterComponent G X C) {h : ℕ} {F : Finset (Sym2 V)}
    (hF : IsOptimalTFreeEdgeDeletionSet G h F) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ cvdIsolatedPart G X C F) (hu₂ : u₂ ∈ cvdIsolatedPart G X C F)
    (hsep : ¬ (G.deleteEdges (F : Set (Sym2 V))).Reachable u₁ u₂) :
    let G' := G.deleteEdges (F : Set (Sym2 V))
    let _ : DecidableRel G'.Reachable := Classical.decRel G'.Reachable
    let H₁ := Finset.univ.filter fun w ↦ G'.Reachable u₁ w
    let H₂ := Finset.univ.filter fun w ↦ G'.Reachable u₂ w
    h ≤ H₁.card ∨ h ≤ H₂.card := by
  classical
  dsimp only
  set G' := G.deleteEdges (F : Set (Sym2 V))
  set H₁ := Finset.univ.filter fun w ↦ G'.Reachable u₁ w
  set H₂ := Finset.univ.filter fun w ↦ G'.Reachable u₂ w
  -- Prove contradiction if both `H₁.card < h` and `H₂.card < h`
  have step : ∀ {a b : V}, a ∈ cvdIsolatedPart G X C F → b ∈ cvdIsolatedPart G X C F →
      ¬ G'.Reachable a b →
      let Ha := Finset.univ.filter fun w ↦ G'.Reachable a w
      let Hb := Finset.univ.filter fun w ↦ G'.Reachable b w
      Ha.card ≤ Hb.card → Hb.card < h → False := by
    intro a b ha hb hnab Ha Hb hle hlt
    have haC : a ∈ C := (mem_cvdIsolatedPart.mp ha).1
    have hHa_sub_C' : Ha ⊆ cvdIsolatedPart G X C F := fun w hw ↦
      reachable_subset_cvdIsolatedPart hC ha (Finset.mem_filter.mp hw).2
    have hHb_sub_C' : Hb ⊆ cvdIsolatedPart G X C F := fun w hw ↦
      reachable_subset_cvdIsolatedPart hC hb (Finset.mem_filter.mp hw).2
    have hHa_sub_C : Ha ⊆ C := fun w hw ↦ (mem_cvdIsolatedPart.mp (hHa_sub_C' hw)).1
    have hHb_sub_C : Hb ⊆ C := fun w hw ↦ (mem_cvdIsolatedPart.mp (hHb_sub_C' hw)).1
    have hdisj : Disjoint Ha Hb := Finset.disjoint_left.mpr fun w h1 h2 ↦
      hnab ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have ha_in_Ha : a ∈ Ha := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Reachable.refl a⟩
    have ha_not_Hb : a ∉ Hb := Finset.disjoint_left.mp hdisj ha_in_Ha
    let E_to_Hb : Finset (Sym2 V) := Hb.image fun w ↦ s(a, w)
    let E_to_Ha : Finset (Sym2 V) := (Ha.erase a).image fun w ↦ s(a, w)
    let F' : Finset (Sym2 V) := (F \ E_to_Hb) ∪ E_to_Ha
    -- Every edge in E_to_Hb belongs to F
    have hE_Hb_sub_F : E_to_Hb ⊆ F := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      have haw_adj : G.Adj a w := hC.2.1 a haC w (hHb_sub_C hw) (fun h ↦ ha_not_Hb (h ▸ hw))
      by_contra hnotF
      have hdel : G'.Adj a w := deleteEdges_adj.mpr ⟨haw_adj, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩
      exact hnab (hdel.reachable.trans (Finset.mem_filter.mp hw).2.symm)
    -- Every edge in E_to_Ha belongs to E(G) \ F
    have hE_Ha_sub_G : (E_to_Ha : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      obtain ⟨hne, hwHa⟩ := Finset.mem_erase.mp hw
      exact hC.2.1 a haC w (hHa_sub_C hwHa) hne.symm
    have hE_Ha_disj_F : Disjoint E_to_Ha F := by
      rw [Finset.disjoint_left]
      intro e he heF
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact hF.not_reachable_of_mem heF (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
    -- Injectivity of `w ↦ s(a, w)`
    have hinj : Function.Injective (fun w : V ↦ s(a, w)) := by
      intro w₁ w₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    have hcard_Hb : E_to_Hb.card = Hb.card := Finset.card_image_of_injective _ hinj
    have hcard_Ha : E_to_Ha.card = Ha.card - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem ha_in_Ha]
    have hF'_card : F'.card < F.card := by
      have hdisj' : Disjoint (F \ E_to_Hb) E_to_Ha :=
        Disjoint.mono_left Finset.sdiff_subset hE_Ha_disj_F.symm
      rw [Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hE_Hb_sub_F,
        hcard_Hb, hcard_Ha]
      have hHb_le_F : Hb.card ≤ F.card := hcard_Hb ▸ Finset.card_le_card hE_Hb_sub_F
      have hHa_pos : 1 ≤ Ha.card := Finset.card_pos.mpr ⟨a, ha_in_Ha⟩
      omega
    have hF'_sub : (F' : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h1 | h2
      · exact hF.1.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp h1).1)
      · exact hE_Ha_sub_G (Finset.mem_coe.mpr h2)
    -- Show every component of G \ F' has size ≤ h
    have hF'_bnd : HasBoundedComponents (G.deleteEdges (F' : Set (Sym2 V))) h := by
      set G'' := G.deleteEdges (F' : Set (Sym2 V))
      -- Every edge of G'' keeps vertices inside `Ha \ {a}`, `insert a Hb`, or their old component
      have hno_cross : ∀ x y : V, G''.Adj x y →
          ((x ∈ insert a Hb ↔ y ∈ insert a Hb) ∧
           (x ∈ Ha.erase a ↔ y ∈ Ha.erase a) ∧
           (x ∉ insert a Hb → x ∉ Ha.erase a → G'.Reachable x y)) := by
        intro x y hxy
        obtain ⟨hadjG, hnotF'⟩ := deleteEdges_adj.mp hxy
        have hnotF'_fin : s(x, y) ∉ F' := fun hm ↦ hnotF' (Finset.mem_coe.mpr hm)
        have hnot_E_Ha : s(x, y) ∉ E_to_Ha := fun hm ↦ hnotF'_fin (Finset.mem_union_right _ hm)
        have hF_or_Hb : s(x, y) ∉ F ∨ s(x, y) ∈ E_to_Hb := by
          by_cases hmem : s(x, y) ∈ F
          · right
            by_contra hnotHb
            exact hnotF'_fin (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, hnotHb⟩))
          · exact .inl hmem
        rcases hF_or_Hb with hnotF | hmemHb
        · -- Edge was already in G'
          have hxyG' : G'.Adj x y :=
            deleteEdges_adj.mpr ⟨hadjG, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩
          have hnot_a_Ha : ¬ (x = a ∧ y ∈ Ha.erase a) ∧ ¬ (y = a ∧ x ∈ Ha.erase a) := by
            constructor
            · rintro ⟨rfl, hy⟩; exact hnot_E_Ha (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
            · rintro ⟨rfl, hx⟩
              exact hnot_E_Ha (Finset.mem_image.mpr ⟨x, hx, Sym2.eq_swap⟩)
          refine ⟨?_, ?_, fun _ _ ↦ hxyG'.reachable⟩
          · constructor <;> intro hx
            · rcases Finset.mem_insert.mp hx with rfl | hxHb
              · have hyHa : y ∈ Ha := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxyG'.reachable⟩
                exact (hnot_a_Ha.1 ⟨rfl, Finset.mem_erase.mpr ⟨hadjG.ne.symm, hyHa⟩⟩).elim
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ y, (Finset.mem_filter.mp hxHb).2.trans hxyG'.reachable⟩)
            · rcases Finset.mem_insert.mp hx with rfl | hyHb
              · have hxHa : x ∈ Ha := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ x, hxyG'.symm.reachable⟩
                exact (hnot_a_Ha.2 ⟨rfl, Finset.mem_erase.mpr ⟨hadjG.ne, hxHa⟩⟩).elim
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ x, (Finset.mem_filter.mp hyHb).2.trans hxyG'.symm.reachable⟩)
          · constructor <;> intro hx
            · obtain ⟨hxne, hxHa⟩ := Finset.mem_erase.mp hx
              have hyHa : y ∈ Ha := Finset.mem_filter.mpr
                ⟨Finset.mem_univ y, (Finset.mem_filter.mp hxHa).2.trans hxyG'.reachable⟩
              refine Finset.mem_erase.mpr ⟨?_, hyHa⟩
              intro hya; exact hnot_a_Ha.2 ⟨hya, hx⟩
            · obtain ⟨hyne, hyHa⟩ := Finset.mem_erase.mp hx
              have hxHa : x ∈ Ha := Finset.mem_filter.mpr
                ⟨Finset.mem_univ x, (Finset.mem_filter.mp hyHa).2.trans hxyG'.symm.reachable⟩
              refine Finset.mem_erase.mpr ⟨?_, hxHa⟩
              intro hxa; exact hnot_a_Ha.1 ⟨hxa, hx⟩
        · -- Edge belongs to E_to_Hb: one endpoint is `a`, the other is in `Hb`
          obtain ⟨w, hwHb, heq⟩ := Finset.mem_image.mp hmemHb
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨by simp [hwHb], ?_, fun h1 _ ↦ (h1 (Finset.mem_insert_self _ _)).elim⟩
            have hw_not_Ha : w ∉ Ha.erase a := fun hm ↦
              Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hm).2 hwHb
            simp [hw_not_Ha]
          · refine ⟨by simp [hwHb], ?_, fun h1 _ ↦ (h1 (Finset.mem_insert_of_mem hwHb)).elim⟩
            have hw_not_Ha : w ∉ Ha.erase a := fun hm ↦
              Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hm).2 hwHb
            simp [hw_not_Ha]
      have hwalk : ∀ {x y : V}, G''.Walk x y →
          ((x ∈ insert a Hb ↔ y ∈ insert a Hb) ∧
           (x ∈ Ha.erase a ↔ y ∈ Ha.erase a) ∧
           (x ∉ insert a Hb → x ∉ Ha.erase a → G'.Reachable x y)) := by
        intro x y p
        induction p with
        | nil => exact ⟨Iff.rfl, Iff.rfl, fun _ _ ↦ Reachable.refl _⟩
        | @cons p₁ p₂ p₃ hp₁₂ _ ih =>
          have h1 := hno_cross p₁ p₂ hp₁₂
          refine ⟨h1.1.trans ih.1, h1.2.1.trans ih.2.1, fun h1a h1b ↦ ?_⟩
          have h2a : p₂ ∉ insert a Hb := fun h ↦ h1a (h1.1.mpr h)
          have h2b : p₂ ∉ Ha.erase a := fun h ↦ h1b (h1.2.1.mpr h)
          exact (h1.2.2 h1a h1b).trans (ih.2.2 h2a h2b)
      rw [hasBoundedComponents_iff_card_filter]
      intro v
      by_cases hv1 : v ∈ insert a Hb
      · have hsub : (Finset.univ.filter fun w ↦ G''.Reachable v w) ⊆ insert a Hb := by
          intro w hw
          obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
          exact (hwalk p).1.mp hv1
        have hcard1 : (insert a Hb).card = Hb.card + 1 := Finset.card_insert_of_notMem ha_not_Hb
        have hle1 : (Finset.univ.filter fun w ↦ G''.Reachable v w).card ≤ (insert a Hb).card :=
          Finset.card_le_card hsub
        omega
      · by_cases hv2 : v ∈ Ha.erase a
        · have hsub : (Finset.univ.filter fun w ↦ G''.Reachable v w) ⊆ Ha.erase a := by
            intro w hw
            obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
            exact (hwalk p).2.1.mp hv2
          have hle2 : (Finset.univ.filter fun w ↦ G''.Reachable v w).card ≤ Ha.card :=
            (Finset.card_le_card hsub).trans Finset.card_erase_le
          omega
        · have hsub : (Finset.univ.filter fun w ↦ G''.Reachable v w) ⊆
              Finset.univ.filter fun w ↦ G'.Reachable v w := by
            intro w hw
            obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hwalk p).2.2 hv1 hv2⟩
          exact (Finset.card_le_card hsub).trans
            ((hasBoundedComponents_iff_card_filter.mp hF.1.2) v)
    have hopt := hF.2 F' ⟨hF'_sub, hF'_bnd⟩
    omega
  by_contra hnot
  push Not at hnot
  rcases le_total H₁.card H₂.card with hle | hle
  · exact step hu₁ hu₂ hsep hle hnot.2
  · exact step hu₂ hu₁ (fun hr ↦ hsep hr.symm) hle hnot.1

/-- **Lemma 4 (`lem1`), existence of an `h`-clique component**: Whenever `h ≤ |C'|` (`1 ≤ h`) in an
optimal solution `F`, there exists a connected component `H` of `G \ F` with `H ⊆ C'` and
`|H| = h`. -/
theorem lemma4_exists_size_h_component [Finite V] {G : SimpleGraph V}
    {X C : Finset V} (hC : IsClusterComponent G X C) {h : ℕ} (hh : 1 ≤ h)
    {F : Finset (Sym2 V)} (hF : IsOptimalTFreeEdgeDeletionSet G h F)
    (hcard : h ≤ (cvdIsolatedPart G X C F).card) :
    ∃ H : Finset V, H ⊆ cvdIsolatedPart G X C F ∧ H.card = h ∧
      ∀ u ∈ H, ∀ v : V, (G.deleteEdges (F : Set (Sym2 V))).Reachable u v ↔ v ∈ H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set G' := G.deleteEdges (F : Set (Sym2 V))
  set C' := cvdIsolatedPart G X C F
  have hne : C'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hne
  set H₀ := Finset.univ.filter fun w ↦ G'.Reachable u₀ w
  have hH₀_le : H₀.card ≤ h := (hasBoundedComponents_iff_card_filter.mp hF.1.2) u₀
  have hH₀_sub : H₀ ⊆ C' := fun w hw ↦
    reachable_subset_cvdIsolatedPart hC hu₀ (Finset.mem_filter.mp hw).2
  by_cases hfull : H₀.card = h
  · refine ⟨H₀, hH₀_sub, hfull, fun u hu v ↦ ?_⟩
    have hu_reach : G'.Reachable u₀ u := (Finset.mem_filter.mp hu).2
    simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ hu_reach.trans hr, fun hr ↦ hu_reach.symm.trans hr⟩
  · have hlt : H₀.card < h := lt_of_le_of_ne hH₀_le hfull
    have hex_other : ∃ u₁ ∈ C', u₁ ∉ H₀ := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (fun w hw ↦ hall w hw)
      omega
    obtain ⟨u₁, hu₁C', hu₁not⟩ := hex_other
    have hsep : ¬ G'.Reachable u₀ u₁ := fun hr ↦
      hu₁not (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hr⟩)
    have hor := lemma4_at_most_one_small_component hC hF hu₀ hu₁C' hsep
    dsimp only at hor
    have hH₁_ge : h ≤ (Finset.univ.filter fun w ↦ G'.Reachable u₁ w).card := by
      rcases hor with h0 | h1
      · change h ≤ H₀.card at h0; omega
      · exact h1
    let H₁ := Finset.univ.filter fun w ↦ G'.Reachable u₁ w
    have hH₁_le : H₁.card ≤ h := (hasBoundedComponents_iff_card_filter.mp hF.1.2) u₁
    refine ⟨H₁, fun w hw ↦ reachable_subset_cvdIsolatedPart hC hu₁C' (Finset.mem_filter.mp hw).2,
      le_antisymm hH₁_le hH₁_ge, fun u hu v ↦ ?_⟩
    have hu_reach : G'.Reachable u₁ u := (Finset.mem_filter.mp hu).2
    simp only [H₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ hu_reach.trans hr, fun hr ↦ hu_reach.symm.trans hr⟩

end Lemma4

section ReductionRule1

variable {V : Type*}

/-- Reduction Rule 1 (`redn1`) edge-deletion cost `h * (|C| - h + |N_X|)` when deleting `h`
vertices of a neighborhood twin class `P ⊆ C` with neighborhood `N_X ⊆ X`. -/
@[expose]
def reductionRule1Cost (C N_X : Finset V) (h : ℕ) : ℕ :=
  h * (C.card - h + N_X.card)

/-- Exact count of edges in `G` between a subset `S ⊆ cvdTwinClass G X C N_X` of size `h` and
`V \ S`. -/
theorem card_cutEdges_of_subset_cvdTwinClass [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {X C N_X S : Finset V} (hC : IsClusterComponent G X C)
    (hNX : N_X ⊆ X) (hS : S ⊆ cvdTwinClass G X C N_X) :
    (G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)).card =
      S.card * (C.card - S.card + N_X.card) := by
  classical
  have hSC : S ⊆ C := fun u hu ↦ by
    have h := hS hu
    simp only [cvdTwinClass, Finset.mem_filter] at h
    exact h.1
  have hdisj_C_NX : Disjoint (C \ S) N_X :=
    Disjoint.mono Finset.sdiff_subset hNX hC.1
  let pairs := S ×ˢ ((C \ S) ∪ N_X)
  let mkEdge (p : V × V) : Sym2 V := s(p.1, p.2)
  have hinj : Set.InjOn mkEdge (pairs : Set (V × V)) := by
    rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    simp only [Finset.mem_coe, pairs, Finset.mem_product] at h1 h2
    have hv₁notS : v₁ ∉ S := by
      rcases Finset.mem_union.mp h1.2 with hv | hv
      · exact (Finset.mem_sdiff.mp hv).2
      · exact fun hm ↦ Finset.disjoint_left.mp hC.1 (hSC hm) (hNX hv)
    have hv₂notS : v₂ ∉ S := by
      rcases Finset.mem_union.mp h2.2 with hv | hv
      · exact (Finset.mem_sdiff.mp hv).2
      · exact fun hm ↦ Finset.disjoint_left.mp hC.1 (hSC hm) (hNX hv)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hv₂notS h1.1).elim
  have himg : pairs.image mkEdge =
      G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v) := by
    ext e
    simp only [Finset.mem_image, pairs, Finset.mem_product, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨huS, hv⟩, rfl⟩
      have huT := mem_cvdTwinClass.mp (hS huS)
      rcases hv with ⟨hvC, hvnotS⟩ | hvNX
      · refine ⟨hC.2.1 u huT.1 v hvC (fun h ↦ hvnotS (h ▸ huS)), u, huS, v, hvnotS, rfl⟩
      · have hvnotS : v ∉ S := fun hm ↦ Finset.disjoint_left.mp hC.1 (hSC hm) (hNX hvNX)
        have hvAdj : G.Adj u v := by
          have : v ∈ X.filter (fun x ↦ G.Adj u x) := huT.2.symm ▸ hvNX
          exact (Finset.mem_filter.mp this).2
        exact ⟨hvAdj, u, huS, v, hvnotS, rfl⟩
    · rintro ⟨heG, u, huS, v, hvnotS, rfl⟩
      have huT := mem_cvdTwinClass.mp (hS huS)
      have huv : G.Adj u v := heG
      refine ⟨(u, v), ⟨huS, ?_⟩, rfl⟩
      rcases hC.2.2 u huT.1 v huv with hvC | hvX
      · exact .inl ⟨hvC, hvnotS⟩
      · exact .inr (huT.2 ▸ Finset.mem_filter.mpr ⟨hvX, huv⟩)
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_union_of_disjoint hdisj_C_NX, Finset.card_sdiff_of_subset hSC]

/-- Any two finite subsets `A, B : Finset V` of equal cardinality admit a permutation `σ` of `V`
sending `A` onto `B` and fixing every element outside `A ∪ B`. -/
private lemma exists_perm_swap_finsets [DecidableEq V] (A B : Finset V)
    (hcard : A.card = B.card) :
    ∃ σ : Equiv.Perm V,
      (∀ v : V, σ v ∈ B ↔ v ∈ A) ∧
      (∀ v : V, σ v ≠ v → v ∈ A ∪ B ∧ σ v ∈ A ∪ B) ∧
      (∀ v : V, v ∉ A → v ∉ B → σ v = v) := by
  have hcard_diff : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨eDiff⟩ := Fintype.truncEquivOfCardEq (by simp [hcard_diff] :
    Fintype.card {x : V // x ∈ A \ B} = Fintype.card {x : V // x ∈ B \ A})
  let σ : Equiv.Perm V :=
    { toFun := fun v ↦
        if h1 : v ∈ A \ B then (eDiff ⟨v, h1⟩).1
        else if h2 : v ∈ B \ A then (eDiff.symm ⟨v, h2⟩).1
        else v
      invFun := fun v ↦
        if h1 : v ∈ A \ B then (eDiff ⟨v, h1⟩).1
        else if h2 : v ∈ B \ A then (eDiff.symm ⟨v, h2⟩).1
        else v
      left_inv := fun v ↦ by
        by_cases h1 : v ∈ A \ B
        · have hm2 : (eDiff ⟨v, h1⟩).1 ∈ B \ A := (eDiff ⟨v, h1⟩).2
          have hm1 : (eDiff ⟨v, h1⟩).1 ∉ A \ B := fun h ↦
            (Finset.mem_sdiff.mp hm2).2 (Finset.mem_sdiff.mp h).1
          simp [h1, hm1, hm2]
        · by_cases h2 : v ∈ B \ A
          · have hm1 : (eDiff.symm ⟨v, h2⟩).1 ∈ A \ B := (eDiff.symm ⟨v, h2⟩).2
            simp [h1, h2, hm1]
          · simp [h1, h2]
      right_inv := fun v ↦ by
        by_cases h1 : v ∈ A \ B
        · have hm2 : (eDiff ⟨v, h1⟩).1 ∈ B \ A := (eDiff ⟨v, h1⟩).2
          have hm1 : (eDiff ⟨v, h1⟩).1 ∉ A \ B := fun h ↦
            (Finset.mem_sdiff.mp hm2).2 (Finset.mem_sdiff.mp h).1
          simp [h1, hm1, hm2]
        · by_cases h2 : v ∈ B \ A
          · have hm1 : (eDiff.symm ⟨v, h2⟩).1 ∈ A \ B := (eDiff.symm ⟨v, h2⟩).2
            simp [h1, h2, hm1]
          · simp [h1, h2] }
  refine ⟨σ, fun v ↦ ?_, fun v hne ↦ ?_, fun v hvA hvB ↦ ?_⟩
  · by_cases h1 : v ∈ A \ B
    · have hσv : σ v = (eDiff ⟨v, h1⟩).1 := by simp only [σ, Equiv.coe_fn_mk, h1, ↓reduceDIte]
      rw [hσv]
      exact ⟨fun _ ↦ (Finset.mem_sdiff.mp h1).1,
        fun _ ↦ (Finset.mem_sdiff.mp (eDiff ⟨v, h1⟩).2).1⟩
    · by_cases h2 : v ∈ B \ A
      · have hσv : σ v = (eDiff.symm ⟨v, h2⟩).1 := by
          simp only [σ, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        rw [hσv]
        have hnotB : (eDiff.symm ⟨v, h2⟩).1 ∉ B := (Finset.mem_sdiff.mp (eDiff.symm ⟨v, h2⟩).2).2
        have hnotA : v ∉ A := (Finset.mem_sdiff.mp h2).2
        simp [hnotB, hnotA]
      · have hσv : σ v = v := by simp only [σ, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        rw [hσv]
        simp only [Finset.mem_sdiff, not_and, Classical.not_not] at h1 h2
        exact ⟨fun hvB ↦ by_contra fun hvA ↦ hvA (h2 hvB), fun hvA ↦ h1 hvA⟩
  · by_cases h1 : v ∈ A \ B
    · have hσv : σ v = (eDiff ⟨v, h1⟩).1 := by simp only [σ, Equiv.coe_fn_mk, h1, ↓reduceDIte]
      rw [hσv]
      exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1,
        Finset.mem_union_right _ (Finset.mem_sdiff.mp (eDiff ⟨v, h1⟩).2).1⟩
    · by_cases h2 : v ∈ B \ A
      · have hσv : σ v = (eDiff.symm ⟨v, h2⟩).1 := by
          simp only [σ, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        rw [hσv]
        exact ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1,
          Finset.mem_union_left _ (Finset.mem_sdiff.mp (eDiff.symm ⟨v, h2⟩).2).1⟩
      · exact (hne (by simp only [σ, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte])).elim
  · have h1 : v ∉ A \ B := fun h ↦ hvA (Finset.mem_sdiff.mp h).1
    have h2 : v ∉ B \ A := fun h ↦ hvB (Finset.mem_sdiff.mp h).1
    simp only [σ, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]

/-- Two subsets `S₁, S₂` of equal cardinality inside the same twin class `cvdTwinClass G X C N_X`
have isomorphic complements `G.induce S₁ᶜ ≃g G.induce S₂ᶜ`. -/
theorem iso_induce_compl_of_subset_cvdTwinClass {G : SimpleGraph V}
    {X C N_X S₁ S₂ : Finset V} (hC : IsClusterComponent G X C)
    (hS₁ : S₁ ⊆ cvdTwinClass G X C N_X) (hS₂ : S₂ ⊆ cvdTwinClass G X C N_X)
    (hcard : S₁.card = S₂.card) :
    Nonempty (G.induce (S₁ : Set V)ᶜ ≃g G.induce (S₂ : Set V)ᶜ) := by
  classical
  obtain ⟨σ, hσ_S, hσ_moved, _⟩ := exists_perm_swap_finsets S₁ S₂ hcard
  have hσ_mem_P : ∀ v : V, σ v ≠ v →
      v ∈ cvdTwinClass G X C N_X ∧ σ v ∈ cvdTwinClass G X C N_X := fun v hne ↦ by
    obtain ⟨h1, h2⟩ := hσ_moved v hne
    have hsub : S₁ ∪ S₂ ⊆ cvdTwinClass G X C N_X := Finset.union_subset hS₁ hS₂
    exact ⟨hsub h1, hsub h2⟩
  have hσ_adj : ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl]
    · have hσne : σ u ≠ σ v := σ.injective.ne huv
      by_cases hu : σ u = u <;> by_cases hv : σ v = v
      · rw [hu, hv]
      · rw [hu]
        obtain ⟨hvP, hσvP⟩ := hσ_mem_P v hv
        by_cases huσv : u = σ v
        · subst huσv; exact (hσne hu).elim
        · have h1 := (isTrueTwin_of_mem_cvdTwinClass hC hσvP hvP hv).2 u
            huσv huv
          exact ⟨fun h ↦ (h1.mp h.symm).symm, fun h ↦ (h1.mpr h.symm).symm⟩
      · rw [hv]
        obtain ⟨huP, hσuP⟩ := hσ_mem_P u hu
        exact (isTrueTwin_of_mem_cvdTwinClass hC hσuP huP hu).2 v
          (fun h ↦ hσne (by rw [hv, h])) (Ne.symm huv)
      · obtain ⟨huP, hσuP⟩ := hσ_mem_P u hu
        obtain ⟨hvP, hσvP⟩ := hσ_mem_P v hv
        have huC : u ∈ C := by simp only [cvdTwinClass, Finset.mem_filter] at huP; exact huP.1
        have hvC : v ∈ C := by simp only [cvdTwinClass, Finset.mem_filter] at hvP; exact hvP.1
        have hσuC : σ u ∈ C := by simp only [cvdTwinClass, Finset.mem_filter] at hσuP; exact hσuP.1
        have hσvC : σ v ∈ C := by simp only [cvdTwinClass, Finset.mem_filter] at hσvP; exact hσvP.1
        exact ⟨fun _ ↦ hC.2.1 u huC v hvC huv, fun _ ↦ hC.2.1 (σ u) hσuC (σ v) hσvC hσne⟩
  refine ⟨{
    toFun := fun x ↦ ⟨σ x.1, fun hm ↦ x.2 ((hσ_S x.1).mp hm)⟩
    invFun := fun y ↦ ⟨σ.symm y.1, fun hm ↦ y.2 (by
      have := (hσ_S (σ.symm y.1)).mpr hm
      simpa using this)⟩
    left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1)
    map_rel_iff' := fun {x y} ↦ hσ_adj x.1 y.1 }⟩

/-- **Lemma 5 (Safeness of Reduction Rule 1, `redn1`)**: Let `X` be a cluster vertex deletion set,
`C` a cluster component of `G \ X`, `N_X ⊆ X`, and `P = cvdTwinClass G X C N_X`. If `1 ≤ h` and
`|X| * (h - 1) + h ≤ |P|`, then for any `S ⊆ P` with `|S| = h`,
`HasTFreeEdgeDeletion G k h` holds if and only if
`cost ≤ k ∧ HasTFreeEdgeDeletion (G.induce Sᶜ) (k - cost) h`, where
`cost = h * (|C| - h + |N_X|)`. -/
theorem lemma5_reductionRule1_safe [Finite V] {G : SimpleGraph V}
    {X C N_X S : Finset V} (hC : IsClusterComponent G X C) (hNX : N_X ⊆ X)
    {k h : ℕ} (hh : 1 ≤ h)
    (hP_large : X.card * (h - 1) + h ≤ (cvdTwinClass G X C N_X).card)
    (hS : S ⊆ cvdTwinClass G X C N_X) (hScard : S.card = h) :
    HasTFreeEdgeDeletion G k h ↔
      reductionRule1Cost C N_X h ≤ k ∧
        HasTFreeEdgeDeletion (G.induce (S : Set V)ᶜ) (k - reductionRule1Cost C N_X h) h := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set P := cvdTwinClass G X C N_X
  set cost := reductionRule1Cost C N_X h
  constructor
  · -- Forward direction
    intro hYes
    obtain ⟨F, hFopt⟩ := exists_isOptimalTFreeEdgeDeletionSet G hh
    have hFcard : F.card ≤ k := by
      rw [hFopt.card_eq]
      exact Nat.sInf_le hYes
    set C' := cvdIsolatedPart G X C F
    have hC'_sub_C : C' ⊆ C := fun v hv ↦ by
      simp only [C', cvdIsolatedPart, Finset.mem_filter] at hv; exact hv.1
    have hP_sub_C : P ⊆ C := fun v hv ↦ by
      simp only [P, cvdTwinClass, Finset.mem_filter] at hv; exact hv.1
    have hdiff_le : (C \ C').card ≤ X.card * (h - 1) :=
      card_sdiff_cvdIsolatedPart_le hC hFopt.1.2
    have hP_inter_ge : h ≤ (C' ∩ P).card := by
      have h1 : (P \ C') ⊆ C \ C' := Finset.sdiff_subset_sdiff hP_sub_C Subset.rfl
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_sdiff_add_card_inter P C'
      rw [Finset.inter_comm] at h3
      omega
    have hC'_ge : h ≤ C'.card := hP_inter_ge.trans (Finset.card_le_card Finset.inter_subset_left)
    obtain ⟨H, hH_sub_C', hHcard, hHcomp⟩ := lemma4_exists_size_h_component hC hh hFopt hC'_ge
    -- Pick a subset `H₀ ⊆ C' ∩ P` of size `h` and permute `C'` to map `H` onto `H₀`
    obtain ⟨H₀, hH₀_sub, hH₀card⟩ := Finset.exists_subset_card_eq hP_inter_ge
    have hH₀_sub_C' : H₀ ⊆ C' := hH₀_sub.trans Finset.inter_subset_left
    have hH₀_sub_P : H₀ ⊆ P := hH₀_sub.trans Finset.inter_subset_right
    obtain ⟨τ, hτ_H, hτ_moved, hτ_fix⟩ := exists_perm_swap_finsets H H₀ (hHcard.trans hH₀card.symm)
    have hτ_fix_out : ∀ v : V, v ∉ C' → τ v = v := fun v hv ↦
      hτ_fix v (fun h ↦ hv (hH_sub_C' h)) (fun h ↦ hv (hH₀_sub_C' h))
    have hτ_C' : ∀ v : V, τ v ∈ C' ↔ v ∈ C' := fun v ↦ by
      by_cases hmv : τ v = v
      · rw [hmv]
      · obtain ⟨h1, h2⟩ := hτ_moved v hmv
        have hsub : H ∪ H₀ ⊆ C' := Finset.union_subset hH_sub_C' hH₀_sub_C'
        exact ⟨fun _ ↦ hsub h1, fun _ ↦ hsub h2⟩
    -- Build `F₁` by applying `τ` ONLY to edges inside `C'` and keeping all other edges of `F`
    let F_in : Finset (Sym2 V) := F.filter fun e ↦ ∀ w ∈ e, w ∈ C'
    let F_out : Finset (Sym2 V) := F.filter fun e ↦ ¬ (∀ w ∈ e, w ∈ C')
    let F₁ : Finset (Sym2 V) := (F_in.image (Sym2.map τ)) ∪ F_out
    -- Check `F₁ ⊆ E(G)` and `|F₁| ≤ |F|`
    have hF₁_sub : (F₁ : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h1 | h2
      · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨he₀F, he₀C'⟩ := Finset.mem_filter.mp he₀
        have he₀G := hFopt.1.1 (Finset.mem_coe.mpr he₀F)
        induction e₀ using Sym2.ind with
        | _ u v =>
          change G.Adj (τ u) (τ v)
          have huC : τ u ∈ C := hC'_sub_C ((hτ_C' u).mpr (he₀C' u (Sym2.mem_mk_left u v)))
          have hvC : τ v ∈ C := hC'_sub_C ((hτ_C' v).mpr (he₀C' v (Sym2.mem_mk_right u v)))
          exact hC.2.1 (τ u) huC (τ v) hvC (τ.injective.ne (G.ne_of_adj he₀G))
      · exact hFopt.1.1 (Finset.mem_coe.mpr (Finset.mem_filter.mp h2).1)
    have hF₁_card : F₁.card ≤ F.card := by
      have hdisj : Disjoint F_in F_out := Finset.disjoint_left.mpr fun e h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : F_in ∪ F_out = F := by
        ext e; simp only [F_in, F_out, Finset.mem_union, Finset.mem_filter]; tauto
      calc
        F₁.card ≤ (F_in.image (Sym2.map τ)).card + F_out.card := Finset.card_union_le _ _
        _ ≤ F_in.card + F_out.card := Nat.add_le_add_right Finset.card_image_le _
        _ = F.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    -- Show `τ` is a graph isomorphism from `G \ F` to `G \ F₁`!
    let hτ_iso : G.deleteEdges (F : Set (Sym2 V)) ≃g G.deleteEdges (F₁ : Set (Sym2 V)) :=
      { toEquiv := τ
        map_rel_iff' := fun {u v} ↦ by
          simp only [deleteEdges_adj, Finset.mem_coe]
          by_cases hu : u ∈ C' <;> by_cases hv : v ∈ C'
          · have hτu : τ u ∈ C' := (hτ_C' u).mpr hu
            have hτv : τ v ∈ C' := (hτ_C' v).mpr hv
            have hτ_mem : s(τ u, τ v) ∈ F₁ ↔ s(u, v) ∈ F := by
              simp only [F₁, Finset.mem_union, Finset.mem_image, F_in, F_out, Finset.mem_filter]
              constructor
              · rintro (⟨e₀, ⟨he₀F, _⟩, heq⟩ | ⟨_, hnot⟩)
                · have hinj : Function.Injective (Sym2.map τ) := Sym2.map.injective τ.injective
                  have : e₀ = s(u, v) := hinj (by simpa using heq)
                  exact this ▸ he₀F
                · exact (hnot fun w hw ↦ by
                    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption).elim
              · intro hmem
                left
                refine ⟨s(u, v), ⟨hmem, fun w hw ↦ ?_⟩, rfl⟩
                rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
            rw [hτ_mem]
            constructor
            · rintro ⟨hadj, hnot⟩
              refine ⟨hC.2.1 u (hC'_sub_C hu) v (hC'_sub_C hv) (fun h ↦ hadj.ne (by rw [h])), hnot⟩
            · rintro ⟨hadj, hnot⟩
              exact ⟨hC.2.1 (τ u) (hC'_sub_C hτu) (τ v) (hC'_sub_C hτv) (τ.injective.ne hadj.ne),
                hnot⟩
          · -- `u ∈ C'`, `v ∉ C'`: neither side has an edge!
            have hτu : τ u ∈ C' := (hτ_C' u).mpr hu
            have hτv : τ v = v := hτ_fix_out v hv
            constructor
            · rintro ⟨hadj, hnot⟩
              exfalso; apply hnot
              refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
              · rw [hτv] at hadj ⊢
                exact mem_of_adj_cvdIsolatedPart hC hτu hv hadj
              · intro hall; exact hv (hτv ▸ hall (τ v) (Sym2.mem_mk_right _ _))
            · rintro ⟨hadj, hnot⟩
              exact (hnot (mem_of_adj_cvdIsolatedPart hC hu hv hadj)).elim
          · -- `u ∉ C'`, `v ∈ C'`: neither side has an edge!
            have hτu : τ u = u := hτ_fix_out u hu
            have hτv : τ v ∈ C' := (hτ_C' v).mpr hv
            constructor
            · rintro ⟨hadj, hnot⟩
              exfalso; apply hnot
              refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
              · rw [hτu] at hadj ⊢
                exact Sym2.eq_swap ▸ mem_of_adj_cvdIsolatedPart hC hτv hu hadj.symm
              · intro hall; exact hu (hτu ▸ hall (τ u) (Sym2.mem_mk_left _ _))
            · rintro ⟨hadj, hnot⟩
              exact (hnot (Sym2.eq_swap ▸ mem_of_adj_cvdIsolatedPart hC hv hu hadj.symm)).elim
          · -- `u ∉ C'`, `v ∉ C'`: `τ` fixes both `u` and `v`!
            have hτu : τ u = u := hτ_fix_out u hu
            have hτv : τ v = v := hτ_fix_out v hv
            rw [hτu, hτv]
            have hmem_iff : s(u, v) ∈ F₁ ↔ s(u, v) ∈ F := by
              simp only [F₁, Finset.mem_union, Finset.mem_image, F_in, F_out, Finset.mem_filter]
              constructor
              · rintro (⟨e₀, ⟨_, he₀C'⟩, heq⟩ | ⟨hF, _⟩)
                · have hu_in : u ∈ Sym2.map τ e₀ := heq ▸ Sym2.mem_mk_left u v
                  obtain ⟨w, hw, hw_eq⟩ := Sym2.mem_map.mp hu_in
                  exact (hu (hw_eq ▸ (hτ_C' w).mpr (he₀C' w hw))).elim
                · exact hF
              · intro hF
                right
                exact ⟨hF, fun hall ↦ hu (hall u (Sym2.mem_mk_left u v))⟩
            rw [hmem_iff] }
    have hF₁_bnd : HasBoundedComponents (G.deleteEdges (F₁ : Set (Sym2 V))) h :=
      (Iso.hasBoundedComponents_iff hτ_iso).mp hFopt.1.2
    -- Every edge of `G` crossing `H₀` and `V \ H₀` belongs to `F₁`
    let E_cut : Finset (Sym2 V) :=
      G.edgeFinset.filter fun e ↦ ∃ u ∈ H₀, ∃ v ∉ H₀, e = s(u, v)
    have hE_cut_sub : E_cut ⊆ F₁ := by
      intro e he
      obtain ⟨heG, u, huH₀, v, hvnotH₀, rfl⟩ := Finset.mem_filter.mp he
      by_contra hnotF₁
      have hadj1 : (G.deleteEdges (F₁ : Set (Sym2 V))).Adj u v :=
        deleteEdges_adj.mpr ⟨mem_edgeFinset.mp heG, fun hm ↦ hnotF₁ (Finset.mem_coe.mp hm)⟩
      have hadj0 : (G.deleteEdges (F : Set (Sym2 V))).Adj (τ.symm u) (τ.symm v) := by
        have hstep : (G.deleteEdges (F₁ : Set (Sym2 V))).Adj (hτ_iso (τ.symm u))
            (hτ_iso (τ.symm v)) := by
          simpa [hτ_iso] using hadj1
        exact hτ_iso.map_rel_iff.mp hstep
      have huH : τ.symm u ∈ H := (hτ_H (τ.symm u)).mp (by simpa using huH₀)
      have hvH : τ.symm v ∈ H := (hHcomp (τ.symm u) huH (τ.symm v)).mp hadj0.reachable
      have hvH₀ : v ∈ H₀ := by simpa using (hτ_H (τ.symm v)).mpr hvH
      exact hvnotH₀ hvH₀
    have hE_cut_card : E_cut.card = cost := by
      have := card_cutEdges_of_subset_cvdTwinClass hC hNX hH₀_sub_P
      rw [hH₀card] at this
      exact this
    have hcost_le_F₁ : cost ≤ F₁.card := hE_cut_card ▸ Finset.card_le_card hE_cut_sub
    have hcost_le_k : cost ≤ k := hcost_le_F₁.trans (hF₁_card.trans hFcard)
    refine ⟨hcost_le_k, ?_⟩
    -- Restrict `F₁ \ E_cut` to `G.induce H₀ᶜ`
    let F_rem := F₁ \ E_cut
    let liftEdge (e : Sym2 ((H₀ : Set V)ᶜ : Set V)) : Sym2 V := Sym2.map Subtype.val e
    have hlift_inj : Function.Injective liftEdge := Sym2.map.injective Subtype.val_injective
    let F_ind : Finset (Sym2 ((H₀ : Set V)ᶜ : Set V)) :=
      Finset.univ.filter fun e ↦ liftEdge e ∈ F_rem
    have hF_ind_card : F_ind.card ≤ k - cost := by
      have h1 : F_ind.card = (F_ind.image liftEdge).card :=
        (Finset.card_image_of_injective _ hlift_inj).symm
      have h2 : F_ind.image liftEdge ⊆ F_rem := fun e he ↦ by
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he₀).2
      have h3 : F_rem.card = F₁.card - cost := by
        rw [Finset.card_sdiff_of_subset hE_cut_sub, hE_cut_card]
      have h4 := Finset.card_le_card h2
      omega
    have hF_ind_sub : (F_ind : Set (Sym2 ((H₀ : Set V)ᶜ : Set V))) ⊆
        (G.induce (H₀ : Set V)ᶜ).edgeSet := by
      intro e he
      have heRem : liftEdge e ∈ F_rem := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have heG := hF₁_sub (Finset.mem_coe.mpr (Finset.mem_sdiff.mp heRem).1)
      induction e using Sym2.ind with
      | _ a b => exact heG
    have hF_ind_bnd : HasBoundedComponents
        ((G.induce (H₀ : Set V)ᶜ).deleteEdges (F_ind : Set (Sym2 ((H₀ : Set V)ᶜ : Set V)))) h := by
      have hle_ind : (G.induce (H₀ : Set V)ᶜ).deleteEdges
            (F_ind : Set (Sym2 ((H₀ : Set V)ᶜ : Set V))) ≤
          (G.deleteEdges (F₁ : Set (Sym2 V))).induce (H₀ : Set V)ᶜ := by
        intro a b hab
        obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hab
        refine deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnot ?_⟩
        rw [Finset.mem_coe]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
          ⟨Finset.mem_coe.mp hm, fun hcut ↦ ?_⟩⟩
        obtain ⟨_, u, huH₀, _, _, heq⟩ := Finset.mem_filter.mp hcut
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact a.2 (ha ▸ huH₀)
        · exact b.2 (hb ▸ huH₀)
      exact (hF₁_bnd.induce (H₀ : Set V)ᶜ).anti hle_ind
    have hH₀_yes : HasTFreeEdgeDeletion (G.induce (H₀ : Set V)ᶜ) (k - cost) h :=
      ⟨F_ind, ⟨hF_ind_sub, hF_ind_bnd⟩, hF_ind_card⟩
    obtain ⟨iso⟩ := iso_induce_compl_of_subset_cvdTwinClass hC hH₀_sub_P hS
      (hH₀card.trans hScard.symm)
    exact (Iso.hasTFreeEdgeDeletion_iff iso).mp hH₀_yes
  · -- Backward direction
    rintro ⟨hcost_le, F', ⟨hF'sub, hF'bnd⟩, hF'card⟩
    let liftEdge (e : Sym2 ((S : Set V)ᶜ : Set V)) : Sym2 V := Sym2.map Subtype.val e
    let E_cut : Finset (Sym2 V) :=
      G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)
    let F : Finset (Sym2 V) := (F'.image liftEdge) ∪ E_cut
    have hFsub : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h1 | h2
      · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h1
        have he₀G := hF'sub (Finset.mem_coe.mpr he₀)
        induction e₀ using Sym2.ind with
        | _ a b => exact he₀G
      · exact mem_edgeFinset.mp (Finset.mem_filter.mp h2).1
    have hE_cut_card : E_cut.card = cost := by
      have := card_cutEdges_of_subset_cvdTwinClass hC hNX hS
      rw [hScard] at this
      exact this
    have hFcard : F.card ≤ k := by
      have h1 := Finset.card_union_le (F'.image liftEdge) E_cut
      have h2 : (F'.image liftEdge).card ≤ F'.card := Finset.card_image_le
      have h3 : F.card ≤ F'.card + cost := by
        calc
          F.card ≤ (F'.image liftEdge).card + E_cut.card := h1
          _ ≤ F'.card + E_cut.card := Nat.add_le_add_right h2 _
          _ = F'.card + cost := by rw [hE_cut_card]
      exact h3.trans (by omega)
    refine ⟨F, ⟨hFsub, ?_⟩, hFcard⟩
    let Gdel := G.deleteEdges (F : Set (Sym2 V))
    let G'del := (G.induce (S : Set V)ᶜ).deleteEdges (F' : Set (Sym2 ((S : Set V)ᶜ : Set V)))
    -- No edge of Gdel crosses between `S` and `Sᶜ`
    have hno_cross : ∀ u v : V, Gdel.Adj u v → (u ∈ S ↔ v ∈ S) := by
      intro u v huv
      obtain ⟨hadj, hnotF⟩ := deleteEdges_adj.mp huv
      constructor <;> intro hmem
      · by_contra hvnot
        apply hnotF
        rw [Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨mem_edgeFinset.mpr hadj, u, hmem, v, hvnot, rfl⟩)
      · by_contra hunot
        apply hnotF
        rw [Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨mem_edgeFinset.mpr hadj, v, hmem, u, hunot, Sym2.eq_swap⟩)
    have hwalk_S : ∀ {u v : V}, Gdel.Walk u v → (u ∈ S ↔ v ∈ S) := by
      intro u v p
      induction p with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (hno_cross _ _ h).trans ih
    have hwalk_out : ∀ {u v : V} (p : Gdel.Walk u v),
        ∀ (hu : u ∉ S) (hv : v ∉ S), G'del.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v p
      induction p with
      | nil => intro hu hv; exact Reachable.refl _
      | @cons a b c hab rest ih =>
        intro ha hc
        have hb : b ∉ S := fun hm ↦ ha ((hno_cross a b hab).mpr hm)
        have hstep : G'del.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          obtain ⟨hadj, hnotF⟩ := deleteEdges_adj.mp hab
          refine deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnotF ?_⟩
          rw [Finset.mem_coe]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_coe.mp hm, rfl⟩)
        exact hstep.reachable.trans (ih hb hc)
    rw [hasBoundedComponents_iff_card_filter]
    intro v
    by_cases hv : v ∈ S
    · have hsub : (Finset.univ.filter fun w ↦ Gdel.Reachable v w) ⊆ S := by
        intro w hw
        obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
        exact (hwalk_S p).mp hv
      exact (Finset.card_le_card hsub).trans hScard.le
    · have hsub : (Finset.univ.filter fun w ↦ Gdel.Reachable v w) ⊆
          (Finset.univ.filter fun w : ((S : Set V)ᶜ : Set V) ↦
            G'del.Reachable ⟨v, hv⟩ w).image Subtype.val := by
        intro w hw
        obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
        have hw_out : w ∉ S := fun hm ↦ hv ((hwalk_S p).mpr hm)
        exact Finset.mem_image.mpr
          ⟨⟨w, hw_out⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwalk_out p hv hw_out⟩, rfl⟩
      calc
        (Finset.univ.filter fun w ↦ Gdel.Reachable v w).card
          ≤ ((Finset.univ.filter fun w : ((S : Set V)ᶜ : Set V) ↦
              G'del.Reachable ⟨v, hv⟩ w).image Subtype.val).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun w : ((S : Set V)ᶜ : Set V) ↦
              G'del.Reachable ⟨v, hv⟩ w).card := Finset.card_image_le
        _ ≤ h := (hasBoundedComponents_iff_card_filter.mp hF'bnd) ⟨v, hv⟩

end ReductionRule1

section Theorem6

variable {V : Type*}

/-- **Theorem 6, reduced cluster component size bound**: If Reduction Rule 1 is no longer
applicable to a cluster component `C` of `G \ X` (every twin class `P_S` has size strictly less
than `|X| * (h - 1) + h`), then `|C| ≤ 2^|X| * (|X| + 1) * (h - 1)` (for `1 ≤ h`). -/
theorem theorem6_reduced_component_card_le {G : SimpleGraph V}
    {X C : Finset V} {h : ℕ} (hh : 1 ≤ h)
    (hred : ∀ S ∈ X.powerset, (cvdTwinClass G X C S).card < X.card * (h - 1) + h) :
    C.card ≤ 2 ^ X.card * ((X.card + 1) * (h - 1)) := by
  classical
  have hcover : C ⊆ X.powerset.biUnion fun S ↦ cvdTwinClass G X C S := by
    intro v hv
    refine Finset.mem_biUnion.mpr ⟨X.filter (fun x ↦ G.Adj v x),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    simp only [cvdTwinClass, Finset.mem_filter]
    exact ⟨hv, trivial⟩
  calc
    C.card ≤ (X.powerset.biUnion fun S ↦ cvdTwinClass G X C S).card := Finset.card_le_card hcover
    _ ≤ ∑ S ∈ X.powerset, (cvdTwinClass G X C S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ X.powerset, ((X.card + 1) * (h - 1)) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hlt := hred S hS
        have heq : X.card * (h - 1) + h - 1 = (X.card + 1) * (h - 1) := by
          cases h with
          | zero => omega
          | succ h' => simp [Nat.add_mul]
        omega
    _ = 2 ^ X.card * ((X.card + 1) * (h - 1)) := by
        rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]

/-- **Theorem 6, explicit path decomposition and pathwidth bound**: If `X` is a cluster vertex
deletion set of `G` and every connected component of `G \ X` has size at most `M`, then `G` admits
a path decomposition `B_i = X ∪ C_i` of width at most `|X| + M` (in fact `|X| + M - 1`).
In particular, when Reduction Rule 1 is exhausted (`M = 2^|X| * (|X| + 1) * (h - 1)`),
`G.pathwidth ≤ |X| + 2^|X| * (|X| + 1) * (h - 1)`. -/
theorem theorem6_pathwidth_le_of_component_bound [Finite V] {G : SimpleGraph V}
    {X : Finset V} {M : ℕ}
    (hcomp : ∀ K : (G.induce (X : Set V)ᶜ).ConnectedComponent, Nat.card K.supp ≤ M) :
    G.pathwidth ≤ X.card + M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Gc := G.induce (X : Set V)ᶜ
  have : Fintype Gc.ConnectedComponent := Fintype.ofFinite _
  let r := Fintype.card Gc.ConnectedComponent
  by_cases hr : r = 0
  · -- `V \ X` is empty, so a single bag `B_0 = X` covers all of `V`
    have hVsub : ∀ v : V, v ∈ X := fun v ↦ by
      by_contra hv
      have hpos : 0 < r := Fintype.card_pos_iff.mpr ⟨Gc.connectedComponentMk ⟨v, hv⟩⟩
      omega
    have hpd : G.IsPathDecompositionOfWidthLe (fun _ : Fin 1 ↦ (X : Set V)) (X.card + M) := by
      refine ⟨⟨le_rfl, ?_, ?_, ?_⟩, fun _ ↦ ?_⟩
      · ext v; simp [hVsub v]
      · intro u v _; exact ⟨0, hVsub u, hVsub v⟩
      · intro _ _ _ _ _ v hv; exact hv.1
      · refine ⟨Set.toFinite _, ?_⟩
        rw [Set.ncard_coe_finset]
        omega
    exact (G.pathwidth_le_iff).mpr ⟨1, fun _ ↦ (X : Set V), hpd⟩
  · have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr
    let eK : Fin r ≃ Gc.ConnectedComponent := (Fintype.equivFin Gc.ConnectedComponent).symm
    let B : Fin r → Set V := fun i ↦ (X : Set V) ∪ (Subtype.val '' (eK i).supp)
    have hpd : G.IsPathDecompositionOfWidthLe B (X.card + M) := by
      refine ⟨⟨hrpos, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_union, Set.mem_image]
        by_cases hv : v ∈ X
        · exact ⟨⟨0, hrpos⟩, .inl hv⟩
        · refine ⟨eK.symm (Gc.connectedComponentMk ⟨v, hv⟩), .inr ⟨⟨v, hv⟩, ?_, rfl⟩⟩
          simp [ConnectedComponent.mem_supp_iff]
      · intro u v huv
        by_cases hu : u ∈ X
        · by_cases hv : v ∈ X
          · exact ⟨⟨0, hrpos⟩, .inl hu, .inl hv⟩
          · refine ⟨eK.symm (Gc.connectedComponentMk ⟨v, hv⟩), .inl hu, .inr ⟨⟨v, hv⟩, ?_, rfl⟩⟩
            simp [ConnectedComponent.mem_supp_iff]
        · by_cases hv : v ∈ X
          · refine ⟨eK.symm (Gc.connectedComponentMk ⟨u, hu⟩), .inr ⟨⟨u, hu⟩, ?_, rfl⟩, .inl hv⟩
            simp [ConnectedComponent.mem_supp_iff]
          · refine ⟨eK.symm (Gc.connectedComponentMk ⟨u, hu⟩),
              .inr ⟨⟨u, hu⟩, by simp [ConnectedComponent.mem_supp_iff], rfl⟩,
              .inr ⟨⟨v, hv⟩, ?_, rfl⟩⟩
            simp only [Equiv.apply_symm_apply, ConnectedComponent.mem_supp_iff,
              ConnectedComponent.eq]
            exact (show Gc.Adj ⟨v, hv⟩ ⟨u, hu⟩ from huv.symm).reachable
      · intro i j l hij hjl v ⟨hvi, hvl⟩
        rcases hvi with hvX | ⟨x, hx, rfl⟩
        · exact .inl hvX
        · rcases hvl with hvX | ⟨y, hy, hyx⟩
          · exact (x.2 hvX).elim
          · have hxy : x = y := Subtype.ext hyx.symm
            subst hxy
            rw [ConnectedComponent.mem_supp_iff] at hx hy
            have heq : i = l := eK.injective (hx.symm.trans hy)
            have hij_eq : i = j := le_antisymm hij (heq ▸ hjl)
            subst hij_eq
            exact .inr ⟨x, hx, rfl⟩
      · have hcard1 : (X : Set V).ncard = X.card := Set.ncard_coe_finset X
        have hcard2 : (Subtype.val '' (eK i).supp).ncard ≤ M := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq]
          exact hcomp (eK i)
        have hle : (B i).ncard ≤ (X : Set V).ncard + (Subtype.val '' (eK i).supp).ncard :=
          Set.ncard_union_le (X : Set V) (Subtype.val '' (eK i).supp)
        exact ⟨Set.toFinite _, by omega⟩
    exact (G.pathwidth_le_iff).mpr ⟨r, B, hpd⟩

/-- **Theorem 6 (combined CVD + `h` pathwidth bound)**: If `X` is a cluster vertex deletion set of
`G` and Reduction Rule 1 has been exhaustively applied to every connected component of `G \ X`,
then `G.pathwidth ≤ |X| + 2^|X| * ((|X| + 1) * (h - 1))`. -/
theorem theorem6_pathwidth_le [Fintype V] {G : SimpleGraph V}
    {X : Finset V} {h : ℕ} (hh : 1 ≤ h)
    (hred : ∀ K : (G.induce (X : Set V)ᶜ).ConnectedComponent,
      ∀ S ∈ X.powerset, (cvdTwinClass G X (cvdCompFinset G X K) S).card < X.card * (h - 1) + h) :
    G.pathwidth ≤ X.card + 2 ^ X.card * ((X.card + 1) * (h - 1)) := by
  classical
  refine theorem6_pathwidth_le_of_component_bound fun K ↦ ?_
  let C := cvdCompFinset G X K
  have hmemC : ∀ v, v ∈ C ↔ ∃ hv : v ∉ X, ⟨v, hv⟩ ∈ K.supp := fun v ↦ by
    simp [C, cvdCompFinset]
  have hcardK : Nat.card K.supp = C.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun (x : K.supp) _ ↦ x.1.1) ?_ ?_ ?_
    · intro x _; exact (hmemC _).mpr ⟨x.1.2, x.2⟩
    · intro x _ y _ hxy; exact Subtype.ext (Subtype.ext hxy)
    · intro v hv
      obtain ⟨hvX, hvK⟩ := (hmemC v).mp hv
      exact ⟨⟨⟨v, hvX⟩, hvK⟩, Finset.mem_univ _, rfl⟩
  rw [hcardK]
  exact theorem6_reduced_component_card_le hh (hred K)

/-- **Theorem 6, DP state-space bound**: At a bag `B` of size `b`, a dynamic programming state for
`T_{h+1}`-Free Edge Deletion records a partition of `B` into at most `b` blocks (encoded as a map
`B → Fin b`) together with the size in `{1, ..., h}` of the component containing each block
(encoded as a map `B → Fin h`). The total number of DP states at bag `B` is at most `(b * h)^b`. -/
theorem theorem6_dp_state_card (b h : ℕ) :
    Fintype.card ((Fin b → Fin b) × (Fin b → Fin h)) = (b * h) ^ b := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← mul_pow]

end Theorem6

end Papers.arxiv_2602_00644
