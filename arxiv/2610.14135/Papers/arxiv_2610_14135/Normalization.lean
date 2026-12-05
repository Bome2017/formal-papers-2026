module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.SwitchModule

import Papers.arxiv_2610_14135.CorrectedMoment
import Papers.arxiv_2610_14135.EdgePreservation
import Papers.arxiv_2610_14135.IncidenceDiamond
import PaperLib.Combinatorics.SimpleGraph.WhitneyLineGraph.StrongIso
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Marked-Map Normalization for Two-Token Graphs

Formalization under standard Lean axioms of the local cut-normalization and marked-map
normalization theorem of Section 5.3 ("Incidence and boundary pairs") of Yuanming Luo and Hao Hu,
*Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- `Papers.arxiv_2610_14135.switchHom_sq_eq_one`: every element in the image of `switchHom`
  squares to `1`.
- `Papers.arxiv_2610_14135.switchHom_inv`: every element in the image of `switchHom` is its own
  inverse.
- `Papers.arxiv_2610_14135.marked_map_normalization_switchHom`,
  `Papers.arxiv_2610_14135.marked_map_normalization`, and
  `Papers.arxiv_2610_14135.marked_map_normalization_of_connected`: Theorem
  `\label{thm:marked-map-normalization}`, normalizing any edge-preserving isomorphism
  `φ : G.twoTokenGraph ≃g H.twoTokenGraph` by a commuting product `η ∈ switchSubgroup G hG hV` so
  that `φ (η⁻¹ P) = σ.twoToken P` on `G.tokenEdgeSet` for an isomorphism `σ : G ≃g H`.

## Source correspondence

`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`, Section 5.3:
- `\label{thm:marked-map-normalization}` (lines 685–808): `marked_map_normalization_switchHom`,
  `marked_map_normalization`, `marked_map_normalization_of_connected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Basic Helpers -/

section Helpers

variable {V W : Type*}

private lemma finite_tokenPair [Finite V] : Finite {s : Finset V // s.card = 2} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact inferInstance

private lemma finite_connectedComponent [Finite W] (H : SimpleGraph W) :
    Finite H.ConnectedComponent :=
  Finite.of_surjective H.connectedComponentMk fun C ↦ by
    obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨v, rfl⟩

private lemma finite_twinTwoCuts {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (twinTwoCuts G) := by
  let _ := finite_tokenPair (V := V)
  exact Subtype.finite

private lemma finite_cutComponentPair {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (CutComponentPair G) :=
  let _ := finite_twinTwoCuts G
  let _ : ∀ S : twinTwoCuts G, Finite (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
    fun _ ↦ finite_connectedComponent _
  Finite.instSigma

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

private lemma tokenPair_ne_of_notMem {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) :
    tokenPair hab ≠ tokenPair hcd := by
  intro h; rw [tokenPair_eq_iff hab hcd] at h
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction

private lemma eq_of_choose_two_eq {a b : ℕ} (ha : 2 ≤ a) (h : a.choose 2 = b.choose 2) :
    a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hle : (a + 1).choose 2 ≤ b.choose 2 := Nat.choose_mono 2 hab
    rw [Nat.choose_succ_succ a 1, Nat.choose_one_right, h] at hle; omega
  · rfl
  · rcases b with _ | _ | b'
    · have h2 : (2 : ℕ).choose 2 ≤ a.choose 2 := Nat.choose_mono 2 ha; simp [h] at h2
    · have h2 : (2 : ℕ).choose 2 ≤ a.choose 2 := Nat.choose_mono 2 ha; simp [h] at h2
    · have hle : (b' + 2 + 1).choose 2 ≤ a.choose 2 := Nat.choose_mono 2 hba
      rw [Nat.choose_succ_succ (b' + 2) 1, Nat.choose_one_right, ← h] at hle; omega

private lemma noncommProd_fix_apply {ι X : Type*} {G : SimpleGraph X} {s : Finset ι}
    {f : ι → (G ≃g G)} {comm : (s : Set ι).Pairwise (Commute on f)}
    {P : X} (hfix : ∀ i ∈ s, f i P = P) : (s.noncommProd f comm) P = P :=
  Finset.noncommProd_induction s f comm (fun α : G ≃g G ↦ α P = P)
    (fun α β hα hβ ↦ by simp [RelIso.mul_apply, hβ, hα]) rfl hfix

private lemma noncommProd_image_eq {ι X : Type*} {G : SimpleGraph X} {s : Finset ι}
    {f : ι → (G ≃g G)} {comm : (s : Set ι).Pairwise (Commute on f)} {T : Set X}
    (himg : ∀ i ∈ s, ⇑(f i) '' T = T) : ⇑(s.noncommProd f comm) '' T = T :=
  Finset.noncommProd_induction s f comm (fun α : G ≃g G ↦ ⇑α '' T = T)
    (fun α β hα hβ ↦ by
      have hcomp : (⇑(α * β) : X → X) = α ∘ β := rfl
      rw [hcomp, Set.image_comp, hβ, hα])
    (by simp) himg

private lemma isTwins_adj_iff {G : SimpleGraph V} {a b z : V} (h : G.IsTwin a b)
    (hza : z ≠ a) (hzb : z ≠ b) : G.Adj a z ↔ G.Adj b z :=
  ((isTwin_iff_forall_adj_of_ne G a b).mp h).2 z hza hzb

private lemma image_commonNeighbors {α β : Type*} {X : SimpleGraph α} {Y : SimpleGraph β}
    (e : X ≃g Y) (x y : α) :
    e '' X.commonNeighbors x y = Y.commonNeighbors (e x) (e y) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e.map_adj_iff.mpr hz.1, e.map_adj_iff.mpr hz.2⟩
  · intro hw
    refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
    · simpa using e.symm.map_adj_iff.mpr hw.1
    · simpa using e.symm.map_adj_iff.mpr hw.2

private lemma ncard_commonNeighbors_iso {α β : Type*} {X : SimpleGraph α} {Y : SimpleGraph β}
    (e : X ≃g Y) (x y : α) :
    (Y.commonNeighbors (e x) (e y)).ncard = (X.commonNeighbors x y).ncard := by
  rw [← image_commonNeighbors e x y, Set.ncard_image_of_injective _ e.injective]

private lemma ncard_neighborSet_iso {α β : Type*} {X : SimpleGraph α} {Y : SimpleGraph β}
    (e : X ≃g Y) (x : α) : (Y.neighborSet (e x)).ncard = (X.neighborSet x).ncard := by
  have himg : e '' X.neighborSet x = Y.neighborSet (e x) := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact e.map_adj_iff.mpr hz
    · intro hw; exact ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hw, e.apply_symm_apply w⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

end Helpers

/-! ### 2. Local Cut Normalization and Twin-Cut Witness Construction -/

section LocalNormalization

variable {V W : Type*}

private lemma walk_to_pair_adj {G : SimpleGraph V} {a b : V} (hab : a ≠ b) :
    ∀ {u : V} (_ : G.Walk u a) (hu : u ∉ (tokenPair hab).1),
      ∃ (z : V) (hz : z ∉ (tokenPair hab).1),
        (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨z, hz⟩ =
          (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨u, hu⟩ ∧
        ∃ s ∈ (tokenPair hab).1, G.Adj z s
  | _, .nil, hu => (hu ((mem_tokenPair_iff hab).mpr (.inl rfl))).elim
  | u, .cons (v := y) huy q, hu => by
    by_cases hy : y ∈ (tokenPair hab).1
    · exact ⟨u, hu, rfl, y, hy, huy⟩
    · obtain ⟨z, hz, hmk, s, hs, hzs⟩ := walk_to_pair_adj hab q hy
      have hcomp : (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨u, hu⟩ =
          (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨y, hy⟩ :=
        ConnectedComponent.sound (Adj.reachable huy)
      exact ⟨z, hz, hmk.trans hcomp.symm, s, hs, hzs⟩

private lemma exists_adj_both_in_component {G : SimpleGraph V} (hG : G.Connected)
    {a b : V} (hab : a ≠ b) (htw : G.IsTwin a b)
    (C : (G.induce ((tokenPair hab).1 : Set V)ᶜ).ConnectedComponent) :
    ∃ (z : V) (hz : z ∉ (tokenPair hab).1),
      (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨z, hz⟩ = C ∧
        G.Adj z a ∧ G.Adj z b := by
  obtain ⟨⟨w, hw⟩, hCw⟩ := C.exists_rep; obtain ⟨p⟩ := hG w a
  obtain ⟨z, hz, hmk, s, hs, hzs⟩ := walk_to_pair_adj hab p hw
  have hza : z ≠ a := fun h ↦ hz ((mem_tokenPair_iff hab).mpr (.inl h))
  have hzb : z ≠ b := fun h ↦ hz ((mem_tokenPair_iff hab).mpr (.inr h))
  rw [mem_tokenPair_iff] at hs; refine ⟨z, hz, hmk.trans hCw, ?_⟩
  rcases hs with rfl | rfl
  exacts [⟨hzs, ((isTwins_adj_iff htw hza hzb).mp hzs.symm).symm⟩,
    ⟨((isTwins_adj_iff htw hza hzb).mpr hzs.symm).symm, hzs⟩]

private lemma recover_pair_of_disjoint [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) (hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet)
    {v w a z : V} (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a) (hvz : v ≠ z) (hwz : w ≠ z)
    (haz : a ≠ z) (hva_adj : G.Adj v a) (hwa_adj : G.Adj w a)
    (hvz_adj : G.Adj v z) (hwz_adj : G.Adj w z)
    {V' W' P₀ Q₀ A : W} (htw_VW' : H.IsTwin V' W') (hVW' : V' ≠ W')
    (hPQ_set : (P₀ = V' ∧ Q₀ = W') ∨ (P₀ = W' ∧ Q₀ = V'))
    (hP₀Q₀ : P₀ ≠ Q₀) (hP₀A : P₀ ≠ A) (hQ₀A : Q₀ ≠ A)
    (hφ_vw : φ (tokenPair hvw) = tokenPair hVW')
    (hφ_va : φ (tokenPair hva) = tokenPair hP₀A)
    (hφ_wa : φ (tokenPair hwa) = tokenPair hQ₀A)
    (hdisj : Disjoint (φ (tokenPair hvz)).1 (tokenPair hP₀A).1) :
    ∃ (Z : W) (_hZV' : Z ≠ V') (_hZW' : Z ≠ W') (hP₀Z : P₀ ≠ Z) (hQ₀Z : Q₀ ≠ Z),
      H.Adj V' Z ∧ H.Adj W' Z ∧
      φ (tokenPair hvz) = tokenPair hQ₀Z ∧
      φ (tokenPair hwz) = tokenPair hP₀Z := by
  classical
  let _ := finite_tokenPair (V := V)
  let _ := finite_tokenPair (V := W)
  have hP₀_not : P₀ ∉ (φ (tokenPair hvz)).1 :=
    Finset.disjoint_right.mp hdisj ((mem_tokenPair_iff hP₀A).mpr (.inl rfl))
  have hA_not : A ∉ (φ (tokenPair hvz)).1 :=
    Finset.disjoint_right.mp hdisj ((mem_tokenPair_iff hP₀A).mpr (.inr rfl))
  have hVW'_eq : tokenPair hVW' = tokenPair hP₀Q₀ := by
    rcases hPQ_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, tokenPair_comm hP₀Q₀.symm]
  have hadj_vw_vz : H.twoTokenGraph.Adj (tokenPair hP₀Q₀) (φ (tokenPair hvz)) := by
    rw [← hVW'_eq, ← hφ_vw, φ.map_adj_iff]
    exact (tokenGraph_two_adj_tokenPair_left G hvw hvz).mpr hwz_adj
  obtain ⟨s, t, Z, hst, hsZ, htZ, heq_st, heq_vz⟩ := (twoTokenGraph_adj_iff H).mp hadj_vw_vz
  have hst_eq : s = Q₀ ∧ t = P₀ := by
    rw [tokenPair_eq_iff] at heq_st
    rcases heq_st with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exfalso; apply hP₀_not; rw [heq_vz, mem_tokenPair_iff, ← hs]; exact .inl rfl
    · exact ⟨ht.symm, hs.symm⟩
  obtain ⟨hs_eq, ht_eq⟩ := hst_eq
  have hP₀Z : P₀ ≠ Z := ht_eq ▸ htZ.ne
  have hQ₀Z : Q₀ ≠ Z := hs_eq ▸ hsZ
  have htZ' : H.Adj P₀ Z := ht_eq ▸ htZ
  have heq_vz' : φ (tokenPair hvz) = tokenPair hQ₀Z := by
    rw [heq_vz]; exact Subtype.ext (by simp [val_tokenPair, hs_eq])
  have ⟨hZV', hZW', hV'Z, hW'Z, hAV', hAW'⟩ :
      Z ≠ V' ∧ Z ≠ W' ∧ H.Adj V' Z ∧ H.Adj W' Z ∧ A ≠ V' ∧ A ≠ W' := by
    rcases hPQ_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hP₀Z.symm, hQ₀Z.symm, htZ',
        (isTwins_adj_iff htw_VW' hP₀Z.symm hQ₀Z.symm).mp htZ', hP₀A.symm, hQ₀A.symm⟩
    · exact ⟨hQ₀Z.symm, hP₀Z.symm,
        (isTwins_adj_iff htw_VW' hQ₀Z.symm hP₀Z.symm).mpr htZ', htZ', hQ₀A.symm, hP₀A.symm⟩
  have hAZ : A ≠ Z := fun h ↦ hA_not (by rw [heq_vz', h, mem_tokenPair_iff]; exact .inr rfl)
  have hQ₀A_adj : H.Adj Q₀ A := by
    rw [← tokenPair_mem_tokenEdgeSet_iff H hQ₀A, ← hφ_wa, ← hφ]
    exact ⟨tokenPair hwa, (tokenPair_mem_tokenEdgeSet_iff G hwa).mpr hwa_adj, rfl⟩
  have haz_not : tokenPair haz ∉ G.tokenEdgeSet := by
    rw [tokenPair_mem_tokenEdgeSet_iff]
    intro hadj
    exact not_twoTokenGraph_adj_of_disjoint H (by rw [hφ_va]; exact hdisj.symm)
      (φ.map_adj_iff.mpr ((tokenGraph_two_adj_tokenPair_left G hva hvz).mpr hadj))
  have haz_cn : tokenPair haz ∈
      G.twoTokenGraph.commonNeighbors (tokenPair hva) (tokenPair hvz) := by
    refine ⟨?_, ?_⟩
    · rw [tokenPair_comm hva]; exact (tokenGraph_two_adj_tokenPair_left G hva.symm haz).mpr hvz_adj
    · rw [tokenPair_comm hvz, tokenPair_comm haz]
      exact (tokenGraph_two_adj_tokenPair_left G hvz.symm haz.symm).mpr hva_adj
  have hcodeg_va_vz :
      (G.twoTokenGraph.commonNeighbors (tokenPair hva) (tokenPair hvz)).ncard = 2 :=
    codeg_two_of_disjoint_images φ hφ (by rw [hφ_va]; exact hdisj.symm)
      ⟨tokenPair haz, haz_cn, haz_not⟩
  have hcodeg_H :
      (H.twoTokenGraph.commonNeighbors (tokenPair hP₀A) (tokenPair hQ₀Z)).ncard = 2 := by
    rw [← hφ_va, ← heq_vz', ncard_commonNeighbors_iso φ, hcodeg_va_vz]
  have hcn_H_eq : H.twoTokenGraph.commonNeighbors (tokenPair hP₀A) (tokenPair hQ₀Z) =
      {tokenPair hVW', tokenPair hAZ} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · intro T hT
      rw [mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint
        H hP₀A hQ₀Z hP₀Q₀ hP₀Z hQ₀A.symm hAZ]
      rcases Set.mem_insert_iff.mp hT with rfl | hT'
      · exact .inr ⟨htZ', hQ₀A_adj.symm, .inl hVW'_eq⟩
      · obtain rfl := Set.mem_singleton_iff.mp hT'; exact .inr ⟨htZ', hQ₀A_adj.symm, .inr rfl⟩
    · have hne : tokenPair hVW' ≠ tokenPair hAZ := by
        intro h; rw [tokenPair_eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        exacts [hAV' h1.symm, hAW' h2.symm]
      rw [hcodeg_H, Set.ncard_pair hne]
  have haz_ne_vw : tokenPair haz ≠ tokenPair hvw :=
    tokenPair_ne_of_notMem haz hvw hva.symm hwa.symm
  have hφ_az : φ (tokenPair haz) = tokenPair hAZ := by
    have hmem : φ (tokenPair haz) ∈
        H.twoTokenGraph.commonNeighbors (tokenPair hP₀A) (tokenPair hQ₀Z) := by
      rw [← hφ_va, ← heq_vz', ← image_commonNeighbors φ]; exact ⟨_, haz_cn, rfl⟩
    rw [hcn_H_eq] at hmem
    rcases Set.mem_insert_iff.mp hmem with h | h
    · exact (haz_ne_vw (φ.injective (h.trans hφ_vw.symm))).elim
    · exact Set.mem_singleton_iff.mp h
  have hwz_cn : tokenPair hwz ∈
      G.twoTokenGraph.commonNeighbors (tokenPair hvw) (tokenPair haz) := by
    refine ⟨?_, ?_⟩
    · rw [tokenPair_comm hvw]; exact (tokenGraph_two_adj_tokenPair_left G hvw.symm hwz).mpr hvz_adj
    · rw [tokenPair_comm haz, tokenPair_comm hwz]
      exact (tokenGraph_two_adj_tokenPair_left G haz.symm hwz.symm).mpr hwa_adj.symm
  have hφ_wz_mem : φ (tokenPair hwz) ∈
      H.twoTokenGraph.commonNeighbors (tokenPair hP₀Q₀) (tokenPair hAZ) := by
    rw [← hVW'_eq, ← hφ_vw, ← hφ_az, ← image_commonNeighbors φ]; exact ⟨_, hwz_cn, rfl⟩
  rw [mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint
    H hP₀Q₀ hAZ hP₀A hP₀Z hQ₀A hQ₀Z] at hφ_wz_mem
  have hwz_ne_va : tokenPair hwz ≠ tokenPair hva :=
    tokenPair_ne_of_notMem hwz hva hvw.symm hwa
  have hwz_ne_wa : tokenPair hwz ≠ tokenPair hwa := by
    rw [tokenPair_comm hwz]
    exact tokenPair_ne_of_notMem hwz.symm hwa hwz.symm haz.symm
  have hwz_ne_vz : tokenPair hwz ≠ tokenPair hvz :=
    tokenPair_ne_of_notMem hwz hvz hvw.symm hwz
  have hφ_wz : φ (tokenPair hwz) = tokenPair hP₀Z := by
    rcases hφ_wz_mem with ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩
    · exact h
    · exact (hwz_ne_wa (φ.injective (h.trans hφ_wa.symm))).elim
    · exact (hwz_ne_va (φ.injective (h.trans hφ_va.symm))).elim
    · exact (hwz_ne_vz (φ.injective (h.trans heq_vz'.symm))).elim
  exact ⟨Z, hZV', hZW', hP₀Z, hQ₀Z, hV'Z, hW'Z, heq_vz', hφ_wz⟩

private noncomputable def cutSwitchBits {V : Type*} {G : SimpleGraph V}
    (S : twinTwoCuts G) (ε : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2)
    (p : CutComponentPair G) : ZMod 2 :=
  let _ := Classical.propDecidable
  if h : p.1 = S then ε (h ▸ p.2) else 0

private lemma cutSwitchBits_self {V : Type*} {G : SimpleGraph V}
    (S : twinTwoCuts G) (ε : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    cutSwitchBits S ε ⟨S, C⟩ = ε C := by
  dsimp only [cutSwitchBits]
  split_ifs with h
  · cases h; rfl
  · exact (h rfl).elim

private lemma cutSwitchBits_ne {V : Type*} {G : SimpleGraph V}
    {S : twinTwoCuts G} (ε : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2)
    {p : CutComponentPair G} (hp : p.1 ≠ S) :
    cutSwitchBits S ε p = 0 := by
  dsimp only [cutSwitchBits]
  split_ifs with h
  · exact (hp h).elim
  · rfl

private lemma switchHom_apply_cut_self {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) (ε : CutComponentPair G → ZMod 2)
    (S : twinTwoCuts G) :
    switchHom G hG hV (Multiplicative.ofAdd ε) S.1 = S.1 := by
  classical
  let _ := finite_cutComponentPair G
  let inst := Fintype.ofFinite (CutComponentPair G)
  let f : CutComponentPair G → (G.twoTokenGraph ≃g G.twoTokenGraph) :=
    fun p ↦ if ε p = 1 then componentSwitch G p.1 p.2 else 1
  have hcomm : ((Finset.univ : Finset (CutComponentPair G)) :
      Set (CutComponentPair G)).Pairwise (Commute on f) := fun p₁ _ p₂ _ _ ↦ by
    dsimp [Function.onFun, f]; split_ifs <;> simp [componentSwitch_commute hG hV]
  rw [switchHom_apply_noncommProd G hG hV inst ε hcomm]
  refine noncommProd_fix_apply fun ⟨R, C⟩ _ ↦ ?_
  dsimp only [f]
  split_ifs
  · by_cases hRS : R = S
    · subst hRS; exact componentSwitch_apply_self G R C
    · exact componentSwitch_apply_of_disjoint R C (disjoint_of_isTwinTwoCut_ne hG (Ne.symm hRS))
  · rfl

private lemma switchHom_apply_of_support_cut {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) (S : twinTwoCuts G)
    (ε : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2)
    {u z : V} (huS : u ∈ S.1.1) (hzS : z ∉ S.1.1) (huz : u ≠ z) :
    let C := (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨z, hzS⟩
    switchHom G hG hV (Multiplicative.ofAdd (cutSwitchBits S ε)) (tokenPair huz) =
      if ε C = 1 then componentSwitch G S C (tokenPair huz) else tokenPair huz := by
  classical
  intro C
  let _ := finite_cutComponentPair G
  let inst := Fintype.ofFinite (CutComponentPair G)
  let f : CutComponentPair G → (G.twoTokenGraph ≃g G.twoTokenGraph) :=
    fun p ↦ if cutSwitchBits S ε p = 1 then componentSwitch G p.1 p.2 else 1
  have hcomm : ((Finset.univ : Finset (CutComponentPair G)) :
      Set (CutComponentPair G)).Pairwise (Commute on f) := fun p₁ _ p₂ _ _ ↦ by
    dsimp [Function.onFun, f]; split_ifs <;> simp [componentSwitch_commute hG hV]
  rw [switchHom_apply_noncommProd G hG hV inst (cutSwitchBits S ε) hcomm]
  let p₀ : CutComponentPair G := ⟨S, C⟩
  rw [← Finset.mul_noncommProd_erase (s := Finset.univ) (a := p₀) (Finset.mem_univ p₀) f hcomm]
  have hfix : ((Finset.univ.erase p₀).noncommProd f
      (hcomm.mono (Finset.coe_subset.mpr (Finset.erase_subset p₀ Finset.univ))))
      (tokenPair huz) = tokenPair huz := by
    refine noncommProd_fix_apply fun ⟨R, D⟩ hp ↦ ?_
    have hne : (⟨R, D⟩ : CutComponentPair G) ≠ p₀ := Finset.ne_of_mem_erase hp
    dsimp only [f]
    split_ifs with hbit
    · by_cases hRS : R = S
      · subst hRS
        have hDC : D ≠ C := fun h ↦ hne (by subst h; rfl)
        exact componentSwitch_apply_of_mem_not_component R D
          ((mem_tokenPair_iff huz).mpr (.inr rfl)) hzS hDC.symm
      · exfalso; rw [cutSwitchBits_ne ε hRS] at hbit; exact absurd hbit (by decide)
    · rfl
  simp only [RelIso.mul_apply, hfix]
  dsimp only [f, p₀]
  rw [cutSwitchBits_self]
  split_ifs <;> rfl

private lemma local_cut_normalization [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (hcard : Nat.card V = Nat.card W)
    (hV : 5 ≤ Nat.card V) (φ : G.twoTokenGraph ≃g H.twoTokenGraph)
    (hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet)
    {v : V} (hnot : ¬ PairwiseIntersecting (φ '' G.tokenEdgeStar v)) :
    ∃ (S : twinTwoCuts G) (ε : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2),
      v ∈ S.1.1 ∧
      ∀ u ∈ S.1.1, PairwiseIntersecting
        ((switchHom G hG hV (Multiplicative.ofAdd (cutSwitchBits S ε))).trans φ ''
          G.tokenEdgeStar u) := by
  classical
  let _ := finite_tokenPair (V := V)
  let _ := finite_tokenPair (V := W)
  let _ := finite_cutComponentPair G
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hpair_ex : ∃ (x y : V) (hvx : G.Adj v x) (hvy : G.Adj v y),
      x ≠ y ∧ Disjoint (φ (tokenPair hvx.ne)).1 (φ (tokenPair hvy.ne)).1 := by
    by_contra hall; push Not at hall
    refine hnot ((pairwiseIntersecting_iff _).mpr fun P Q hP hQ hdisj ↦ ?_)
    obtain ⟨P', hP', rfl⟩ := hP; obtain ⟨Q', hQ', rfl⟩ := hQ
    rcases hP' with ⟨x, hvx, rfl⟩; rcases hQ' with ⟨y, hvy, rfl⟩
    by_cases hxy : x = y
    · subst hxy
      have hne : (φ (tokenPair hvx.ne)).1.Nonempty :=
        Finset.card_pos.mp (by rw [(φ (tokenPair hvx.ne)).2]; omega)
      exact Finset.not_disjoint_iff.mpr ⟨_, hne.choose_spec, hne.choose_spec⟩ hdisj
    · exact hall x y hvx hvy hxy hdisj
  obtain ⟨x, y, hvx, hvy, hxy, hdisj⟩ := hpair_ex
  obtain ⟨w, V', W', X', Y', hvw, hwx, hwy, hVW', hVX', hVY', hWX', hWY', hXY',
    hnxy, hnXY', hcn_xy, _, htw_vw, htw_VW', himg⟩ :=
    incidence_diamond hG hH hcard hV φ hφ hvx hvy hxy hdisj
  obtain ⟨hφ_vx, hφ_wx, hφ_vy, hφ_wy, _, hφ_vw⟩ :=
    himg hwx hwy hvw hWX' hVX' hVY' hWY' hXY' hVW'
  have hwx_adj : G.Adj w x :=
    (hcn_xy ▸ Set.mem_insert_of_mem v rfl : w ∈ G.commonNeighbors x y).1.symm
  have hwy_adj : G.Adj w y :=
    (hcn_xy ▸ Set.mem_insert_of_mem v rfl : w ∈ G.commonNeighbors x y).2.symm
  have hW'X' : H.Adj W' X' := by
    rw [← tokenPair_mem_tokenEdgeSet_iff H hWX', ← hφ_vx, ← hφ]
    exact ⟨_, (tokenPair_mem_tokenEdgeSet_iff G hvx.ne).mpr hvx, rfl⟩
  have hV'X' : H.Adj V' X' := by
    rw [← tokenPair_mem_tokenEdgeSet_iff H hVX', ← hφ_wx, ← hφ]
    exact ⟨_, (tokenPair_mem_tokenEdgeSet_iff G hwx).mpr hwx_adj, rfl⟩
  have hV'Y' : H.Adj V' Y' := by
    rw [← tokenPair_mem_tokenEdgeSet_iff H hVY', ← hφ_vy, ← hφ]
    exact ⟨_, (tokenPair_mem_tokenEdgeSet_iff G hvy.ne).mpr hvy, rfl⟩
  have hW'Y' : H.Adj W' Y' := by
    rw [← tokenPair_mem_tokenEdgeSet_iff H hWY', ← hφ_wy, ← hφ]
    exact ⟨_, (tokenPair_mem_tokenEdgeSet_iff G hwy).mpr hwy_adj, rfl⟩
  have has_target : ∀ z : ↥({v, w} : Set V)ᶜ, G.Adj v z.1 →
      ∃ (Z : ↥({V', W'} : Set W)ᶜ) (b : ZMod 2),
        H.Adj V' Z.1 ∧ H.Adj W' Z.1 ∧
        (b = 0 → φ (tokenPair (ne_fst_of_mem_compl z)) = tokenPair (ne_fst_of_mem_compl Z) ∧
                 φ (tokenPair (ne_snd_of_mem_compl z)) = tokenPair (ne_snd_of_mem_compl Z)) ∧
        (b = 1 → φ (tokenPair (ne_fst_of_mem_compl z)) = tokenPair (ne_snd_of_mem_compl Z) ∧
                 φ (tokenPair (ne_snd_of_mem_compl z)) = tokenPair (ne_fst_of_mem_compl Z)) := by
    intro ⟨z, hz⟩ hvz
    have hzw : w ≠ z := ne_snd_of_mem_compl ⟨z, hz⟩
    have hwz_adj : G.Adj w z :=
      (isTwins_adj_iff htw_vw (ne_fst_of_mem_compl ⟨z, hz⟩).symm hzw.symm).mp hvz
    by_cases hzx : z = x
    · subst hzx
      refine ⟨⟨X', by simp [hVX'.symm, hWX'.symm]⟩, 1, hV'X', hW'X',
        fun h0 ↦ absurd h0 h10, fun _ ↦ ⟨hφ_vx, hφ_wx⟩⟩
    · by_cases hzy : z = y
      · subst hzy
        refine ⟨⟨Y', by simp [hVY'.symm, hWY'.symm]⟩, 0, hV'Y', hW'Y',
          fun _ ↦ ⟨hφ_vy, hφ_wy⟩, fun h1 ↦ absurd h1 h01⟩
      · have hadj_vw_vz : H.twoTokenGraph.Adj (tokenPair hVW')
            (φ (tokenPair (ne_fst_of_mem_compl ⟨z, hz⟩))) := by
          rw [← hφ_vw, φ.map_adj_iff]
          exact (tokenGraph_two_adj_tokenPair_left G hvw _).mpr hwz_adj
        obtain ⟨p, q, r, hpq, hpr, hqr, heq_vw, heq_vz⟩ :=
          (twoTokenGraph_adj_iff H).mp hadj_vw_vz
        have hp_cases : (p = V' ∧ q = W') ∨ (p = W' ∧ q = V') := by
          rw [tokenPair_eq_iff] at heq_vw
          exact heq_vw.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩)
        rcases hp_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hdisj_vx : Disjoint (φ (tokenPair (ne_fst_of_mem_compl ⟨z, hz⟩))).1
              (tokenPair hWX').1 := by
            rw [heq_vz, Finset.disjoint_left]; intro t ht1 ht2
            rw [mem_tokenPair_iff] at ht1 ht2
            rcases ht1 with h | h <;> rcases ht2 with h' | h'
            · exact hVW' (h.symm.trans h')
            · exact hVX' (h.symm.trans h')
            · exact hqr.ne.symm (h.symm.trans h')
            · obtain rfl : r = X' := h.symm.trans h'
              have := φ.injective (heq_vz.trans hφ_wx.symm)
              rw [tokenPair_eq_iff] at this
              rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hvw h1
              · exact hzw h2.symm
          obtain ⟨Z, hZV', hZW', _, hV'Z, hV'Z', hW'Z', h1, h2⟩ :=
            recover_pair_of_disjoint φ hφ hvw hvx.ne hwx (ne_fst_of_mem_compl ⟨z, hz⟩) hzw
              (Ne.symm hzx) hvx hwx_adj hvz hwz_adj htw_VW' hVW' (.inr ⟨rfl, rfl⟩)
              hVW'.symm hWX' hVX' hφ_vw hφ_vx hφ_wx hdisj_vx
          refine ⟨⟨Z, by simp [hZV', hZW']⟩, 0, hV'Z', hW'Z',
            fun _ ↦ ⟨h1, h2⟩, fun h1 ↦ absurd h1 h01⟩
        · have hdisj_vy : Disjoint (φ (tokenPair (ne_fst_of_mem_compl ⟨z, hz⟩))).1
              (tokenPair hVY').1 := by
            rw [heq_vz, Finset.disjoint_left]; intro t ht1 ht2
            rw [mem_tokenPair_iff] at ht1 ht2
            rcases ht1 with h | h <;> rcases ht2 with h' | h'
            · exact hVW'.symm (h.symm.trans h')
            · exact hWY' (h.symm.trans h')
            · exact hqr.ne.symm (h.symm.trans h')
            · obtain rfl : r = Y' := h.symm.trans h'
              have := φ.injective (heq_vz.trans hφ_wy.symm)
              rw [tokenPair_eq_iff] at this
              rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hvw h1
              · exact hzw h2.symm
          obtain ⟨Z, hZV', hZW', _, hW'Z, hV'Z', hW'Z', h1, h2⟩ :=
            recover_pair_of_disjoint φ hφ hvw hvy.ne hwy (ne_fst_of_mem_compl ⟨z, hz⟩) hzw
              (Ne.symm hzy) hvy hwy_adj hvz hwz_adj htw_VW' hVW' (.inl ⟨rfl, rfl⟩)
              hVW' hVY' hWY' hφ_vw hφ_vy hφ_wy hdisj_vy
          refine ⟨⟨Z, by simp [hZV', hZW']⟩, 1, hV'Z', hW'Z',
            fun h0 ↦ absurd h0 h10, fun _ ↦ ⟨h1, h2⟩⟩
  let f_loc (z : ↥({v, w} : Set V)ᶜ) : ↥({V', W'} : Set W)ᶜ :=
    if hz : G.Adj v z.1 then (has_target z hz).choose
    else ⟨X', by simp [hVX'.symm, hWX'.symm]⟩
  let ε_loc (z : ↥({v, w} : Set V)ᶜ) : ZMod 2 :=
    if hz : G.Adj v z.1 then (has_target z hz).choose_spec.choose else 0
  have hdiff_img : ∀ z : ↥({v, w} : Set V)ᶜ, G.Adj v z.1 →
      isoPermVec φ (diffVec hvw z) =
        (if ε_loc z = 0 then (1 : ℝ) else -1) • diffVec hVW' (f_loc z) := by
    intro z hz
    have hsp := (has_target z hz).choose_spec.choose_spec
    have hf : f_loc z = (has_target z hz).choose := dite_eq_left hz
    have hε : ε_loc z = (has_target z hz).choose_spec.choose := dite_eq_left hz
    rw [hf]
    conv_lhs => rw [diffVec_def, isoPermVec_sub, isoPermVec_tokenBasisVec,
      isoPermVec_tokenBasisVec]
    rw [hε]
    rcases zmod2_eq_zero_or_one (has_target z hz).choose_spec.choose with hb | hb
    · obtain ⟨h1, h2⟩ := hsp.2.2.1 hb
      rw [hb]; simp only [ite_true, one_smul]
      rw [diffVec_def]
      exact congrArg₂ (· - ·) (congrArg tokenBasisVec h1) (congrArg tokenBasisVec h2)
    · obtain ⟨h1, h2⟩ := hsp.2.2.2 hb
      rw [hb]; simp only [h10, ite_false]
      rw [diffVec_def, neg_one_smul, neg_sub]
      exact congrArg₂ (· - ·) (congrArg tokenBasisVec h1) (congrArg tokenBasisVec h2)
  have hε_const_of_walk : ∀ {z z' : ↥({v, w} : Set V)ᶜ},
      G.Adj v z.1 → G.Adj v z'.1 → (G.induce ({v, w} : Set V)ᶜ).Walk z z' →
      ε_loc z = ε_loc z' := by
    intro z z' hz hz' p
    let _ : Fintype {s : Finset V // s.card = 2} := Fintype.ofFinite _
    let _ : Fintype {s : Finset W // s.card = 2} := Fintype.ofFinite _
    let _ : Fintype ↥({v, w} : Set V)ᶜ := Fintype.ofFinite _
    let _ : Fintype ↥({V', W'} : Set W)ᶜ := Fintype.ofFinite _
    have hlhs : diffVec hvw z ⬝ᵥ (tokenShiftOp G ^ p.length) (diffVec hvw z') =
        2 * (deletedShiftMat G hvw ^ p.length) z z' :=
      tokenShiftOp_pow_diffVec_dotProduct G htw_vw p.length z z'
    have hrhs : diffVec hvw z ⬝ᵥ (tokenShiftOp G ^ p.length) (diffVec hvw z') =
        (if ε_loc z = 0 then (1 : ℝ) else -1) * (if ε_loc z' = 0 then (1 : ℝ) else -1) *
          (2 * (deletedShiftMat H hVW' ^ p.length) (f_loc z) (f_loc z')) := by
      rw [← isoPermVec_dotProduct φ, isoPermVec_tokenShiftOp_pow, hdiff_img z hz, hdiff_img z' hz',
        map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        tokenShiftOp_pow_diffVec_dotProduct H htw_VW' p.length (f_loc z) (f_loc z')]
      ring
    have hge1 : 1 ≤ (deletedShiftMat G hvw ^ p.length) z z' :=
      one_le_deletedShiftMat_pow_of_walk G hvw p
    have hge0 : 0 ≤ (deletedShiftMat H hVW' ^ p.length) (f_loc z) (f_loc z') :=
      deletedShiftMat_pow_nonneg H hVW' p.length (f_loc z) (f_loc z')
    by_contra hne
    have h01' : (ε_loc z = 0 ∧ ε_loc z' = 1) ∨ (ε_loc z = 1 ∧ ε_loc z' = 0) := by
      rcases zmod2_eq_zero_or_one (ε_loc z) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (ε_loc z') with h2 | h2 <;> simp_all
    rcases h01' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [h1, h2] at hrhs; simp only [ite_true, h10, ite_false] at hrhs; linarith
  let xU : ↥({v, w} : Set V)ᶜ := ⟨x, by simp [hvx.ne.symm, hwx.symm]⟩
  let yU : ↥({v, w} : Set V)ᶜ := ⟨y, by simp [hvy.ne.symm, hwy.symm]⟩
  have hε_x : ε_loc xU = 1 := by
    have hsp := (has_target xU hvx).choose_spec.choose_spec
    have hε : ε_loc xU = (has_target xU hvx).choose_spec.choose := dite_eq_left hvx
    rcases zmod2_eq_zero_or_one (ε_loc xU) with h0 | h1
    · exfalso; obtain ⟨h1, _⟩ := hsp.2.2.1 (hε ▸ h0)
      have h1' : tokenPair hWX' = tokenPair (ne_fst_of_mem_compl (has_target xU hvx).choose) :=
        hφ_vx.symm.trans h1
      rw [tokenPair_eq_iff] at h1'
      rcases h1' with ⟨h, _⟩ | ⟨h, _⟩
      · exact hVW'.symm h
      · exact (ne_snd_of_mem_compl (has_target xU hvx).choose).symm h.symm
    · exact h1
  have hε_y : ε_loc yU = 0 := by
    have hsp := (has_target yU hvy).choose_spec.choose_spec
    have hε : ε_loc yU = (has_target yU hvy).choose_spec.choose := dite_eq_left hvy
    rcases zmod2_eq_zero_or_one (ε_loc yU) with h0 | h1
    · exact h0
    · exfalso; obtain ⟨h1, _⟩ := hsp.2.2.2 (hε ▸ h1)
      have h1' : tokenPair hVY' = tokenPair (ne_snd_of_mem_compl (has_target yU hvy).choose) :=
        hφ_vy.symm.trans h1
      rw [tokenPair_eq_iff] at h1'
      rcases h1' with ⟨h, _⟩ | ⟨h, _⟩
      · exact hVW' h
      · exact (ne_fst_of_mem_compl (has_target yU hvy).choose).symm h.symm
  have hnt_compl : Nontrivial (G.induce ({v, w} : Set V)ᶜ).ConnectedComponent := by
    refine ⟨⟨(G.induce ({v, w} : Set V)ᶜ).connectedComponentMk xU,
      (G.induce ({v, w} : Set V)ᶜ).connectedComponentMk yU, fun h ↦ ?_⟩⟩
    obtain ⟨p⟩ := ConnectedComponent.exact h
    have heq := hε_const_of_walk hvx hvy p
    rw [hε_x, hε_y] at heq; exact absurd heq h10
  have hS_cut : IsTwinTwoCut G (tokenPair hvw) := by
    rw [isTwinTwoCut_iff]; refine ⟨v, w, hvw, rfl, htw_vw, ?_⟩
    rw [coe_tokenPair hvw]; exact hnt_compl
  let S : twinTwoCuts G := ⟨tokenPair hvw, (mem_twinTwoCuts_iff G _).mpr hS_cut⟩
  have hS_eq : S.1 = tokenPair hvw := rfl
  have hzS_compl : ∀ {z : V}, z ∉ S.1.1 ↔ z ∈ ({v, w} : Set V)ᶜ := fun {z} ↦ by
    simp [S, mem_tokenPair_iff]
  let ε_S (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) : ZMod 2 :=
    ε_loc ⟨(exists_adj_both_in_component hG hvw htw_vw C).choose,
      hzS_compl.mp (exists_adj_both_in_component hG hvw htw_vw C).choose_spec.choose⟩
  have hε_S_eq : ∀ (z : ↥({v, w} : Set V)ᶜ) (hzv : G.Adj v z.1),
      ε_S ((G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨z.1, hzS_compl.mpr z.2⟩) =
        ε_loc z := by
    intro z hzv
    let C := (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨z.1, hzS_compl.mpr z.2⟩
    let hex := exists_adj_both_in_component hG hvw htw_vw C
    let z₀ : ↥({v, w} : Set V)ᶜ := ⟨hex.choose, hzS_compl.mp hex.choose_spec.choose⟩
    have hz₀_adj : G.Adj v z₀.1 := hex.choose_spec.choose_spec.2.1.symm
    obtain ⟨p⟩ := ConnectedComponent.exact hex.choose_spec.choose_spec.1
    have hset : ({v, w} : Set V) = (S.1.1 : Set V) := (coe_tokenPair hvw).symm
    let hom : G.induce (S.1.1 : Set V)ᶜ →g G.induce ({v, w} : Set V)ᶜ :=
      ⟨fun a ↦ ⟨a.1, (Set.mem_compl_iff _ _).mpr (by rw [hset]; exact a.2)⟩, fun h ↦ h⟩
    exact hε_const_of_walk hz₀_adj hzv (p.map hom)
  let θ_S := switchHom G hG hV (Multiplicative.ofAdd (cutSwitchBits S ε_S))
  have hvS : v ∈ S.1.1 := hS_eq ▸ (mem_tokenPair_iff hvw).mpr (.inl rfl)
  have hwS : w ∈ S.1.1 := hS_eq ▸ (mem_tokenPair_iff hvw).mpr (.inr rfl)
  have hv_star : PairwiseIntersecting (θ_S.trans φ '' G.tokenEdgeStar v) := by
    refine pairwiseIntersecting_of_mem (w := V') fun P hP ↦ ?_
    obtain ⟨Q, ⟨z, hvz, rfl⟩, rfl⟩ := hP
    change V' ∈ (φ (θ_S (tokenPair hvz.ne))).1
    by_cases hzS : z ∈ S.1.1
    · have hzw : z = w := by
        rw [hS_eq, mem_tokenPair_iff] at hzS; exact hzS.resolve_left hvz.ne.symm
      subst hzw
      have hself : θ_S (tokenPair hvz.ne) = tokenPair hvw :=
        switchHom_apply_cut_self hG hV (cutSwitchBits S ε_S) S
      rw [hself, hφ_vw, mem_tokenPair_iff]; exact .inl rfl
    · let zU : ↥({v, w} : Set V)ᶜ := ⟨z, hzS_compl.mp hzS⟩
      let C := (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨z, hzS⟩
      have hθ := switchHom_apply_of_support_cut hG hV S ε_S hvS hzS hvz.ne
      change θ_S (tokenPair hvz.ne) = _ at hθ
      have hε_eq : ε_S C = ε_loc zU := hε_S_eq zU hvz
      have hε_def : ε_loc zU = (has_target zU hvz).choose_spec.choose := dite_eq_left hvz
      have hsp := (has_target zU hvz).choose_spec.choose_spec
      rcases zmod2_eq_zero_or_one (ε_S C) with h0 | h1
      · rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h h01] at hθ
        obtain ⟨h1', _⟩ := hsp.2.2.1 (hε_def.symm.trans (hε_eq.symm.trans h0))
        rw [hθ, h1', mem_tokenPair_iff]; exact .inl rfl
      · rw [h1, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn] at hθ
        have hcomp := componentSwitch_apply_tokenPair_mem hvw hS_eq hzS rfl hvz.ne
          (ne_snd_of_mem_compl zU)
        obtain ⟨_, h2'⟩ := hsp.2.2.2 (hε_def.symm.trans (hε_eq.symm.trans h1))
        rw [hθ, hcomp]
        erw [h2']
        rw [mem_tokenPair_iff]; exact .inl rfl
  have hw_star : PairwiseIntersecting (θ_S.trans φ '' G.tokenEdgeStar w) := by
    refine pairwiseIntersecting_of_mem (w := W') fun P hP ↦ ?_
    obtain ⟨Q, ⟨z, hwz, rfl⟩, rfl⟩ := hP
    change W' ∈ (φ (θ_S (tokenPair hwz.ne))).1
    by_cases hzS : z ∈ S.1.1
    · have hzv : z = v := by
        rw [hS_eq, mem_tokenPair_iff] at hzS; exact hzS.resolve_right hwz.ne.symm
      subst hzv
      have hself : θ_S (tokenPair hwz.ne) = tokenPair hvw := by
        rw [tokenPair_comm hwz.ne]; exact switchHom_apply_cut_self hG hV (cutSwitchBits S ε_S) S
      rw [hself, hφ_vw, mem_tokenPair_iff]; exact .inr rfl
    · let zU : ↥({v, w} : Set V)ᶜ := ⟨z, hzS_compl.mp hzS⟩
      have hvz : G.Adj v z :=
        (isTwins_adj_iff htw_vw (ne_fst_of_mem_compl zU).symm (ne_snd_of_mem_compl zU).symm).mpr hwz
      let C := (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨z, hzS⟩
      have hθ := switchHom_apply_of_support_cut hG hV S ε_S hwS hzS hwz.ne
      change θ_S (tokenPair hwz.ne) = _ at hθ
      have hε_eq : ε_S C = ε_loc zU := hε_S_eq zU hvz
      have hε_def : ε_loc zU = (has_target zU hvz).choose_spec.choose := dite_eq_left hvz
      have hsp := (has_target zU hvz).choose_spec.choose_spec
      rcases zmod2_eq_zero_or_one (ε_S C) with h0 | h1
      · rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h h01] at hθ
        obtain ⟨_, h2'⟩ := hsp.2.2.1 (hε_def.symm.trans (hε_eq.symm.trans h0))
        rw [hθ, h2', mem_tokenPair_iff]; exact .inl rfl
      · rw [h1, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn] at hθ
        have hcomp := componentSwitch_apply_tokenPair_mem hvw.symm
          (hS_eq.trans (tokenPair_comm hvw)) hzS rfl hwz.ne hvz.ne
        obtain ⟨h1', _⟩ := hsp.2.2.2 (hε_def.symm.trans (hε_eq.symm.trans h1))
        rw [hθ, hcomp]
        erw [h1']
        rw [mem_tokenPair_iff]; exact .inl rfl
  refine ⟨S, ε_S, hvS, fun u hu ↦ ?_⟩
  rw [hS_eq, mem_tokenPair_iff] at hu
  rcases hu with rfl | rfl
  exacts [hv_star, hw_star]

private lemma exists_local_switch_for_cut [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (hcard : Nat.card V = Nat.card W)
    (hV : 5 ≤ Nat.card V) (φ : G.twoTokenGraph ≃g H.twoTokenGraph)
    (hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet) (S : twinTwoCuts G)
    (hbad : ∃ v ∈ S.1.1, ¬ PairwiseIntersecting (φ '' G.tokenEdgeStar v)) :
    ∃ (ε : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2),
      ∀ u ∈ S.1.1, PairwiseIntersecting
        ((switchHom G hG hV (Multiplicative.ofAdd (cutSwitchBits S ε))).trans φ ''
          G.tokenEdgeStar u) := by
  obtain ⟨v, hvS, hvbad⟩ := hbad
  obtain ⟨S', ε, hvS', hgood⟩ := local_cut_normalization hG hH hcard hV φ hφ hvbad
  have hSS' : S' = S := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_of_isTwinTwoCut_ne hG hne) hvS' hvS
  subst hSS'
  exact ⟨ε, hgood⟩

end LocalNormalization

/-! ### 3. Marked-Map Normalization Theorem -/

section MarkedMapNormalization

variable {V W : Type*}

/-- Every element in the image of `switchHom` squares to `1`. -/
theorem switchHom_sq_eq_one {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hV : 5 ≤ Nat.card V) (x : Multiplicative (CutComponentPair G → ZMod 2)) :
    switchHom G hG hV x * switchHom G hG hV x = 1 := by
  rw [← map_mul]
  have hsq : x * x = 1 := by
    apply Multiplicative.toAdd.injective
    ext p
    simp only [toAdd_mul, toAdd_one, Pi.add_apply, Pi.zero_apply]
    rcases zmod2_eq_zero_or_one (x.toAdd p) with h | h <;> rw [h] <;> rfl
  rw [hsq, map_one]

/-- Every element in the image of `switchHom` is its own inverse. -/
theorem switchHom_inv {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hV : 5 ≤ Nat.card V) (x : Multiplicative (CutComponentPair G → ZMod 2)) :
    (switchHom G hG hV x)⁻¹ = switchHom G hG hV x :=
  inv_eq_of_mul_eq_one_left (switchHom_sq_eq_one hG hV x)

private lemma switchHom_image_tokenEdgeSet [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) (x : Multiplicative (CutComponentPair G → ZMod 2)) :
    ⇑(switchHom G hG hV x) '' G.tokenEdgeSet = G.tokenEdgeSet := by
  classical
  let _ := finite_cutComponentPair G
  let inst := Fintype.ofFinite (CutComponentPair G)
  let f : CutComponentPair G → (G.twoTokenGraph ≃g G.twoTokenGraph) :=
    fun p ↦ if x.toAdd p = 1 then componentSwitch G p.1 p.2 else 1
  have hcomm : ((Finset.univ : Finset (CutComponentPair G)) :
      Set (CutComponentPair G)).Pairwise (Commute on f) := fun p₁ _ p₂ _ _ ↦ by
    dsimp [Function.onFun, f]; split_ifs <;> simp [componentSwitch_commute hG hV]
  have hx_eq : x = Multiplicative.ofAdd x.toAdd := rfl
  rw [hx_eq, switchHom_apply_noncommProd G hG hV inst x.toAdd hcomm]
  refine noncommProd_image_eq fun p _ ↦ ?_
  split_ifs
  · exact componentSwitch_image_tokenEdgeSet G p.1 p.2
  · simp

private lemma switchHom_image_tokenEdgeStar_of_eq_zero [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) (ε : CutComponentPair G → ZMod 2) {u : V}
    (hzero : ∀ R : twinTwoCuts G, u ∈ R.1.1 →
      ∀ D : (G.induce (R.1.1 : Set V)ᶜ).ConnectedComponent, ε ⟨R, D⟩ = 0) :
    ⇑(switchHom G hG hV (Multiplicative.ofAdd ε)) '' G.tokenEdgeStar u = G.tokenEdgeStar u := by
  classical
  let _ := finite_cutComponentPair G
  let inst := Fintype.ofFinite (CutComponentPair G)
  let f : CutComponentPair G → (G.twoTokenGraph ≃g G.twoTokenGraph) :=
    fun p ↦ if ε p = 1 then componentSwitch G p.1 p.2 else 1
  have hcomm : ((Finset.univ : Finset (CutComponentPair G)) :
      Set (CutComponentPair G)).Pairwise (Commute on f) := fun p₁ _ p₂ _ _ ↦ by
    dsimp [Function.onFun, f]; split_ifs <;> simp [componentSwitch_commute hG hV]
  rw [switchHom_apply_noncommProd G hG hV inst ε hcomm]
  refine noncommProd_image_eq fun ⟨R, D⟩ _ ↦ ?_
  dsimp only [f]
  by_cases huR : u ∈ R.1.1
  · have h0 : ε ⟨R, D⟩ = 0 := hzero R huR D
    have h10 : (0 : ZMod 2) ≠ 1 := by decide
    rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    simp
  · split_ifs
    · exact componentSwitch_image_tokenEdgeStar R D huR
    · simp

private lemma mem_tokenEdgeEquiv_iff (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    v ∈ (G.tokenEdgeEquiv e).1.1 ↔ v ∈ (e : Sym2 V) := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := he.ne
    have hval : (G.tokenEdgeEquiv ⟨s(a, b), he⟩).1 = tokenPair hab :=
      offDiagSym2EquivTokenTwo_apply_mk hab
    rw [hval, mem_tokenPair_iff hab]
    simp [Sym2.mem_iff]

private lemma lineGraph_adj_iff_tokenEdgeEquiv (G : SimpleGraph V) {e₁ e₂ : G.edgeSet} :
    G.lineGraph.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ¬ Disjoint (G.tokenEdgeEquiv e₁).1.1 (G.tokenEdgeEquiv e₂).1.1 := by
  rw [lineGraph_adj_iff_exists, Finset.not_disjoint_iff]
  simp only [mem_tokenEdgeEquiv_iff]

private lemma ncard_neighborSet_lineGraph_eq_twoTokenGraph [Finite V] (G : SimpleGraph V)
    (e : G.edgeSet) :
    (G.lineGraph.neighborSet e).ncard =
      (G.twoTokenGraph.neighborSet (G.tokenEdgeEquiv e).1).ncard := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    have hval : (G.tokenEdgeEquiv ⟨s(u, v), he⟩).1 = tokenPair huv.ne :=
      offDiagSym2EquivTokenTwo_apply_mk huv.ne
    rw [hval, SimpleGraph.ncard_neighborSet_lineGraph G huv,
      ncard_neighborSet_twoTokenGraph_of_adj G huv.ne huv]

private lemma iso_of_pairwiseIntersecting_stars [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (hV : 5 ≤ Nat.card V)
    (ψ : G.twoTokenGraph ≃g H.twoTokenGraph) (hψ : ψ '' G.tokenEdgeSet = H.tokenEdgeSet)
    (hstar : ∀ v : V, PairwiseIntersecting (ψ '' G.tokenEdgeStar v)) :
    ∃ σ : G ≃g H, ∀ P ∈ G.tokenEdgeSet, σ.twoToken P = ψ P := by
  classical
  let _ : Finite G.edgeSet := Subtype.finite
  let _ : Finite H.edgeSet := Subtype.finite
  let ψ_tok : G.tokenEdgeSet ≃ H.tokenEdgeSet :=
    { toFun := fun P ↦ ⟨ψ P.1, hψ ▸ Set.mem_image_of_mem ψ P.2⟩
      invFun := fun Q ↦ ⟨ψ.symm Q.1, by
        have hQ : Q.1 ∈ ψ '' G.tokenEdgeSet := hψ.symm ▸ Q.2
        obtain ⟨P, hP, hPQ⟩ := hQ
        simpa [← hPQ] using hP⟩
      left_inv := fun P ↦ Subtype.ext (ψ.symm_apply_apply P.1)
      right_inv := fun Q ↦ Subtype.ext (ψ.apply_symm_apply Q.1) }
  let f_edge : G.edgeSet ≃ H.edgeSet := (G.tokenEdgeEquiv.trans ψ_tok).trans H.tokenEdgeEquiv.symm
  have hf_tok : ∀ e : G.edgeSet, (H.tokenEdgeEquiv (f_edge e)).1 = ψ (G.tokenEdgeEquiv e).1 :=
    fun e ↦ congrArg Subtype.val (H.tokenEdgeEquiv.apply_symm_apply (ψ_tok (G.tokenEdgeEquiv e)))
  have hfwd : ∀ {e₁ e₂ : G.edgeSet}, G.lineGraph.Adj e₁ e₂ →
      H.lineGraph.Adj (f_edge e₁) (f_edge e₂) := by
    intro e₁ e₂ hadj
    rw [lineGraph_adj_iff_tokenEdgeEquiv] at hadj ⊢
    refine ⟨f_edge.injective.ne hadj.1, ?_⟩
    obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hadj.2
    have hv₁' : (G.tokenEdgeEquiv e₁).1 ∈ G.tokenEdgeStar v :=
      (mem_tokenEdgeStar_iff G v _).mpr ⟨hv₁, (G.tokenEdgeEquiv e₁).2⟩
    have hv₂' : (G.tokenEdgeEquiv e₂).1 ∈ G.tokenEdgeStar v :=
      (mem_tokenEdgeStar_iff G v _).mpr ⟨hv₂, (G.tokenEdgeEquiv e₂).2⟩
    rw [hf_tok, hf_tok]
    exact (pairwiseIntersecting_iff _).mp (hstar v)
      (Set.mem_image_of_mem _ hv₁') (Set.mem_image_of_mem _ hv₂')
  have hnc_edge : ∀ e : G.edgeSet,
      (H.lineGraph.neighborSet (f_edge e)).ncard = (G.lineGraph.neighborSet e).ncard := fun e ↦ by
    rw [ncard_neighborSet_lineGraph_eq_twoTokenGraph H (f_edge e), hf_tok,
      ncard_neighborSet_iso ψ, ← ncard_neighborSet_lineGraph_eq_twoTokenGraph G e]
  have himg_nbr : ∀ e : G.edgeSet,
      f_edge '' G.lineGraph.neighborSet e = H.lineGraph.neighborSet (f_edge e) := fun e ↦ by
    refine Set.eq_of_subset_of_ncard_le (fun _ ⟨e', he', heq⟩ ↦ heq ▸ hfwd he') ?_
      (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ f_edge.injective, hnc_edge e]
  let ψLine : G.lineGraph ≃g H.lineGraph :=
    { toEquiv := f_edge
      map_rel_iff' := fun {e₁ e₂} ↦ ⟨fun h ↦ by
        have hm : f_edge e₂ ∈ H.lineGraph.neighborSet (f_edge e₁) := h
        rw [← himg_nbr e₁] at hm
        obtain ⟨e', he', heq⟩ := hm
        exact f_edge.injective heq ▸ he', hfwd⟩ }
  let σ : G ≃g H := SimpleGraph.Iso.ofLineGraphIso hG hH hV ψLine
  have hσ_line : σ.lineGraph = ψLine := SimpleGraph.Iso.lineGraph_ofLineGraphIso hG hH hV ψLine
  refine ⟨σ, fun P hP ↦ ?_⟩
  obtain ⟨u, v, huv, rfl⟩ := hP
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have he_tok : (G.tokenEdgeEquiv e).1 = tokenPair huv.ne :=
    offDiagSym2EquivTokenTwo_apply_mk huv.ne
  have hline_e : (H.tokenEdgeEquiv (σ.lineGraph e)).1 = ψ (tokenPair huv.ne) := by
    rw [hσ_line]; change (H.tokenEdgeEquiv (f_edge e)).1 = _; rw [hf_tok, he_tok]
  have hsym : ((σ.lineGraph e : H.edgeSet) : Sym2 W) = s(σ u, σ v) := by
    simp [SimpleGraph.Iso.lineGraph_apply, e]
  rw [← hline_e, tokenGraph_two_apply_tokenPair σ huv.ne]
  apply Subtype.ext; ext w
  rw [mem_tokenPair_iff, mem_tokenEdgeEquiv_iff, hsym, Sym2.mem_iff]

/-- Theorem `\label{thm:marked-map-normalization}` (explicit `switchHom` form): any
edge-preserving isomorphism `φ : G.twoTokenGraph ≃g H.twoTokenGraph` between connected finite
simple graphs of common order at least `5` factors on `G.tokenEdgeSet` as `σ.twoToken` composed
with a commuting product of component switches `η = switchHom G hG hV x`. -/
theorem marked_map_normalization_switchHom [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (hcard : Nat.card V = Nat.card W)
    (hV : 5 ≤ Nat.card V) (φ : G.twoTokenGraph ≃g H.twoTokenGraph)
    (hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet) :
    ∃ (σ : G ≃g H) (x : Multiplicative (CutComponentPair G → ZMod 2)),
      ∀ P ∈ G.tokenEdgeSet, φ ((switchHom G hG hV x)⁻¹ P) = σ.twoToken P := by
  classical
  let HasBad (S : twinTwoCuts G) : Prop :=
    ∃ v ∈ S.1.1, ¬ PairwiseIntersecting (φ '' G.tokenEdgeStar v)
  let ε_cut (S : twinTwoCuts G) : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2 :=
    if hS : HasBad S then (exists_local_switch_for_cut hG hH hcard hV φ hφ S hS).choose
    else 0
  let ε : CutComponentPair G → ZMod 2 := fun p ↦ ε_cut p.1 p.2
  let θ := switchHom G hG hV (Multiplicative.ofAdd ε)
  let ψ : G.twoTokenGraph ≃g H.twoTokenGraph := θ.trans φ
  have hψ : ψ '' G.tokenEdgeSet = H.tokenEdgeSet := by
    have hcomp : (⇑ψ : _ → _) = ⇑φ ∘ ⇑θ := rfl
    rw [hcomp, Set.image_comp, switchHom_image_tokenEdgeSet hG hV (Multiplicative.ofAdd ε), hφ]
  have hstar : ∀ v : V, PairwiseIntersecting (ψ '' G.tokenEdgeStar v) := by
    intro v
    by_cases hbad_v : PairwiseIntersecting (φ '' G.tokenEdgeStar v)
    · by_cases hv_cut : ∃ S : twinTwoCuts G, v ∈ S.1.1
      · obtain ⟨S, hvS⟩ := hv_cut
        by_cases hbadS : HasBad S
        · have hgood := (exists_local_switch_for_cut hG hH hcard hV φ hφ S hbadS).choose_spec
          have hcut_eq : cutSwitchBits S (ε_cut S) =
              cutSwitchBits S (exists_local_switch_for_cut hG hH hcard hV φ hφ S hbadS).choose := by
            simp only [ε_cut, hbadS, ↓reduceDIte]
          let ε_rest : CutComponentPair G → ZMod 2 := fun p ↦ if p.1 = S then 0 else ε p
          have hadd : Multiplicative.ofAdd ε =
              Multiplicative.ofAdd (cutSwitchBits S (ε_cut S)) * Multiplicative.ofAdd ε_rest := by
            apply Multiplicative.toAdd.injective
            ext ⟨R, D⟩
            simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, ε_rest]
            by_cases hRS : R = S
            · subst hRS
              rw [cutSwitchBits_self, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, add_zero]
            · rw [cutSwitchBits_ne _ hRS, ite_eq_right_iff.mpr fun h ↦ absurd h hRS, zero_add]
          let θ_S := switchHom G hG hV (Multiplicative.ofAdd (cutSwitchBits S (ε_cut S)))
          let θ_rest := switchHom G hG hV (Multiplicative.ofAdd ε_rest)
          have hθ_eq : θ = θ_S * θ_rest := by dsimp only [θ]; rw [hadd, map_mul]
          have himg_rest : ⇑θ_rest '' G.tokenEdgeStar v = G.tokenEdgeStar v := by
            refine switchHom_image_tokenEdgeStar_of_eq_zero hG hV ε_rest fun R hvR D ↦ ?_
            have hRS : R = S := by
              by_contra hne
              exact Finset.disjoint_left.mp (disjoint_of_isTwinTwoCut_ne hG hne) hvR hvS
            simp [ε_rest, hRS]
          have himg_ψ : ⇑ψ '' G.tokenEdgeStar v = ⇑(θ_S.trans φ) '' G.tokenEdgeStar v := by
            have h1 : (⇑ψ : _ → _) = ⇑φ ∘ (⇑θ_S ∘ ⇑θ_rest) := funext fun P ↦ by
              change φ (θ P) = φ (θ_S (θ_rest P)); rw [hθ_eq, RelIso.mul_apply]
            have h2 : (⇑(θ_S.trans φ) : _ → _) = ⇑φ ∘ ⇑θ_S := rfl
            rw [h1, Set.image_comp, Set.image_comp, himg_rest, ← Set.image_comp, ← h2]
          rw [himg_ψ]
          simpa [θ_S, hcut_eq] using hgood v hvS
        · have himg_θ : ⇑θ '' G.tokenEdgeStar v = G.tokenEdgeStar v := by
            refine switchHom_image_tokenEdgeStar_of_eq_zero hG hV ε fun R hvR D ↦ ?_
            have hRS : R = S := by
              by_contra hne
              exact Finset.disjoint_left.mp (disjoint_of_isTwinTwoCut_ne hG hne) hvR hvS
            subst hRS
            simp [ε, ε_cut, hbadS]
          have hcomp : (⇑ψ : _ → _) = ⇑φ ∘ ⇑θ := rfl
          rw [hcomp, Set.image_comp, himg_θ]
          exact hbad_v
      · have himg_θ : ⇑θ '' G.tokenEdgeStar v = G.tokenEdgeStar v :=
          switchHom_image_tokenEdgeStar_of_eq_zero hG hV ε fun R hvR _ ↦
            (hv_cut ⟨R, hvR⟩).elim
        have hcomp : (⇑ψ : _ → _) = ⇑φ ∘ ⇑θ := rfl
        rw [hcomp, Set.image_comp, himg_θ]
        exact hbad_v
    · obtain ⟨S, _, hvS, _⟩ := local_cut_normalization hG hH hcard hV φ hφ hbad_v
      have hbadS : HasBad S := ⟨v, hvS, hbad_v⟩
      have hgood := (exists_local_switch_for_cut hG hH hcard hV φ hφ S hbadS).choose_spec
      have hcut_eq : cutSwitchBits S (ε_cut S) =
          cutSwitchBits S (exists_local_switch_for_cut hG hH hcard hV φ hφ S hbadS).choose := by
        simp only [ε_cut, hbadS, ↓reduceDIte]
      let ε_rest : CutComponentPair G → ZMod 2 := fun p ↦ if p.1 = S then 0 else ε p
      have hadd : Multiplicative.ofAdd ε =
          Multiplicative.ofAdd (cutSwitchBits S (ε_cut S)) * Multiplicative.ofAdd ε_rest := by
        apply Multiplicative.toAdd.injective
        ext ⟨R, D⟩
        simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, ε_rest]
        by_cases hRS : R = S
        · subst hRS
          rw [cutSwitchBits_self, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, add_zero]
        · rw [cutSwitchBits_ne _ hRS, ite_eq_right_iff.mpr fun h ↦ absurd h hRS, zero_add]
      let θ_S := switchHom G hG hV (Multiplicative.ofAdd (cutSwitchBits S (ε_cut S)))
      let θ_rest := switchHom G hG hV (Multiplicative.ofAdd ε_rest)
      have hθ_eq : θ = θ_S * θ_rest := by dsimp only [θ]; rw [hadd, map_mul]
      have himg_rest : ⇑θ_rest '' G.tokenEdgeStar v = G.tokenEdgeStar v := by
        refine switchHom_image_tokenEdgeStar_of_eq_zero hG hV ε_rest fun R hvR D ↦ ?_
        have hRS : R = S := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_of_isTwinTwoCut_ne hG hne) hvR hvS
        simp [ε_rest, hRS]
      have himg_ψ : ⇑ψ '' G.tokenEdgeStar v = ⇑(θ_S.trans φ) '' G.tokenEdgeStar v := by
        have h1 : (⇑ψ : _ → _) = ⇑φ ∘ (⇑θ_S ∘ ⇑θ_rest) := funext fun P ↦ by
          change φ (θ P) = φ (θ_S (θ_rest P)); rw [hθ_eq, RelIso.mul_apply]
        have h2 : (⇑(θ_S.trans φ) : _ → _) = ⇑φ ∘ ⇑θ_S := rfl
        rw [h1, Set.image_comp, Set.image_comp, himg_rest, ← Set.image_comp, ← h2]
      rw [himg_ψ]
      simpa [θ_S, hcut_eq] using hgood v hvS
  obtain ⟨σ, hσ⟩ := iso_of_pairwiseIntersecting_stars hG hH hV ψ hψ hstar
  refine ⟨σ, Multiplicative.ofAdd ε, fun P hP ↦ ?_⟩
  rw [switchHom_inv]
  exact (hσ P hP).symm

/-- Theorem `\label{thm:marked-map-normalization}` (`switchSubgroup` form): any edge-preserving
isomorphism `φ : G.twoTokenGraph ≃g H.twoTokenGraph` between connected finite simple graphs of
common order at least `5` satisfies `φ (η⁻¹ P) = σ.twoToken P` on `G.tokenEdgeSet` for some
`σ : G ≃g H` and `η ∈ switchSubgroup G hG hV`. -/
theorem marked_map_normalization [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (hcard : Nat.card V = Nat.card W)
    (hV : 5 ≤ Nat.card V) (φ : G.twoTokenGraph ≃g H.twoTokenGraph)
    (hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet) :
    ∃ (σ : G ≃g H) (η : G.twoTokenGraph ≃g G.twoTokenGraph),
      η ∈ switchSubgroup G hG hV ∧
      ∀ P ∈ G.tokenEdgeSet, φ (η⁻¹ P) = σ.twoToken P := by
  obtain ⟨σ, x, hσ⟩ := marked_map_normalization_switchHom hG hH hcard hV φ hφ
  exact ⟨σ, switchHom G hG hV x, (mem_switchSubgroup_iff G hG hV _).mpr ⟨x, rfl⟩, hσ⟩

/-- Combined edge-preservation + marked-map normalization for connected finite graphs of order at
least `5`: derives `H.Connected`, `Nat.card V = Nat.card W`, and
`φ '' G.tokenEdgeSet = H.tokenEdgeSet` automatically from
`φ : G.twoTokenGraph ≃g H.twoTokenGraph`. -/
theorem marked_map_normalization_of_connected [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hV : 5 ≤ Nat.card V) (φ : G.twoTokenGraph ≃g H.twoTokenGraph) :
    ∃ (σ : G ≃g H) (η : G.twoTokenGraph ≃g G.twoTokenGraph),
      η ∈ switchSubgroup G hG hV ∧
      ∀ P ∈ G.tokenEdgeSet, φ (η⁻¹ P) = σ.twoToken P := by
  have hchoose : (Nat.card V).choose 2 = (Nat.card W).choose 2 := by
    rw [← natCard_tokenTwo_eq_choose_two V, ← natCard_tokenTwo_eq_choose_two W]
    exact Nat.card_congr φ.toEquiv
  have hcard : Nat.card V = Nat.card W := eq_of_choose_two_eq (by omega) hchoose
  have hH : H.Connected := (H.twoTokenGraph_connected_iff (by omega)).mp
    (φ.connected_iff.mp ((G.twoTokenGraph_connected_iff (by omega)).mpr hG))
  have hφ : φ '' G.tokenEdgeSet = H.tokenEdgeSet := image_tokenEdgeSet_eq hG hV φ
  exact marked_map_normalization hG hH hcard hV φ hφ

end MarkedMapNormalization

end Papers.arxiv_2610_14135
