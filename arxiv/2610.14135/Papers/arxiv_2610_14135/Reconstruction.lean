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

public import Papers.arxiv_2610_14135.Normalization
public import Papers.arxiv_2610_14135.TokenComponents
public import Papers.arxiv_2610_14135.ReconstructionSmall

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Completion of the Two-Token Graph Reconstruction Theorem

Formalization under standard Lean axioms of the connected reconstruction corollary, the
component-type multiplicity formula, Steps 2–3, and the general reconstruction theorem of
Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs*
(`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- **Connected reconstruction (Section 6 Corollary, lines 820–822)**:
  `Papers.arxiv_2610_14135.nonempty_iso_of_twoTokenGraph_iso_of_connected`.
- **Component-type multiplicities (lines 905–922)**:
  `Papers.arxiv_2610_14135.componentMult`, `Papers.arxiv_2610_14135.componentMult_def`,
  `Papers.arxiv_2610_14135.componentMult_congr`,
  `Papers.arxiv_2610_14135.componentMult_twoTokenGraph_twoTokenGraph`.
- **Multiplicity recovery and general reconstruction (`\label{thm:all}`, lines 92–95, 923–945)**:
  `Papers.arxiv_2610_14135.componentMult_eq_of_twoTokenGraph_iso`,
  `Papers.arxiv_2610_14135.componentMult_top_fin_one_eq_of_twoTokenGraph_iso`,
  `Papers.arxiv_2610_14135.componentMult_top_fin_two_eq_of_twoTokenGraph_iso`,
  `Papers.arxiv_2610_14135.twoTokenGraph_reconstruction`,
  `Papers.arxiv_2610_14135.twoTokenGraph_reconstruction_of_le`,
  `Papers.arxiv_2610_14135.nonempty_twoTokenGraph_iso_iff`.

## Source correspondence

`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`:
- Section 6, Corollary (lines 820–829): `nonempty_iso_of_twoTokenGraph_iso_of_connected`.
- Section 6, Proof of Theorem `\label{thm:all}`, Step 2 (lines 905–937): `componentMult`,
  `componentMult_twoTokenGraph_twoTokenGraph`, `componentMult_eq_of_twoTokenGraph_iso`.
- Section 6, Proof of Theorem `\label{thm:all}`, edgeless case and Step 3 (lines 868–874,
  939–945), and Section 1, Theorem `\label{thm:all}` (lines 92–95):
  `componentMult_top_fin_one_eq_of_twoTokenGraph_iso`,
  `componentMult_top_fin_two_eq_of_twoTokenGraph_iso`,
  `twoTokenGraph_reconstruction`, `twoTokenGraph_reconstruction_of_le`,
  `nonempty_twoTokenGraph_iso_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Connected Reconstruction (Section 6 Corollary) -/

section ConnectedReconstruction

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

private lemma natCard_eq_of_twoTokenGraph_iso {U V : Type*}
    {G : SimpleGraph U} {H : SimpleGraph V} (hU : 3 ≤ Nat.card U)
    (φ : G.twoTokenGraph ≃g H.twoTokenGraph) : Nat.card U = Nat.card V := by
  have hchoose : (Nat.card U).choose 2 = (Nat.card V).choose 2 := by
    rw [← natCard_tokenTwo_eq_choose_two U, ← natCard_tokenTwo_eq_choose_two V]
    exact Nat.card_congr φ.toEquiv
  exact eq_of_choose_two_eq (by omega) hchoose

/-- Connected two-token reconstruction (Section 6 Corollary): if `G` is finite and connected of
order at least `3`, and `G.twoTokenGraph ≃g H.twoTokenGraph` with `V` finite, then `G ≃g H`. -/
theorem nonempty_iso_of_twoTokenGraph_iso_of_connected
    {U V : Type*} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card U)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) : Nonempty (G ≃g H) := by
  obtain ⟨φ⟩ := hiso
  have hcard_eq : Nat.card U = Nat.card V := natCard_eq_of_twoTokenGraph_iso hcard φ
  have hH : H.Connected := (H.twoTokenGraph_connected_iff (by omega)).mp
    (φ.connected_iff.mp ((G.twoTokenGraph_connected_iff hcard).mpr hG))
  by_cases h3 : Nat.card U = 3
  · exact nonempty_iso_of_twoTokenGraph_iso_card_three hG hH h3 (hcard_eq ▸ h3) ⟨φ⟩
  · by_cases h4 : Nat.card U = 4
    · exact nonempty_iso_of_twoTokenGraph_iso_card_four hG hH h4 (hcard_eq ▸ h4) ⟨φ⟩
    · have h5 : 5 ≤ Nat.card U := by omega
      obtain ⟨σ, _, _, _⟩ := marked_map_normalization_of_connected hG h5 φ
      exact ⟨σ⟩

end ConnectedReconstruction

/-! ### 2. Component-Type Multiplicities and Multiplicity Formula -/

section ComponentMultiplicity

private def induceSuppIso {U₁ U₂ : Type*} {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂}
    (e : K₁ ≃g K₂) (C : K₁.ConnectedComponent) :
    K₁.induce C.supp ≃g K₂.induce (e.connectedComponentEquiv C).supp where
  toEquiv := ConnectedComponent.isoEquivSupp e C
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff

/-- Multiplicity `μ_K(Γ)` of connected components of `K` isomorphic to `Γ`. -/
noncomputable def componentMult {U W : Type*} (K : SimpleGraph U) (Γ : SimpleGraph W) : ℕ :=
  Set.ncard {C : K.ConnectedComponent | Nonempty (K.induce C.supp ≃g Γ)}

/-- Definitional unfolding of `componentMult`. -/
theorem componentMult_def {U W : Type*} (K : SimpleGraph U) (Γ : SimpleGraph W) :
    componentMult K Γ =
      Set.ncard {C : K.ConnectedComponent | Nonempty (K.induce C.supp ≃g Γ)} := by
  rfl

/-- `Nat.card` form of `componentMult`. -/
theorem componentMult_eq_natCard {U W : Type*} (K : SimpleGraph U) (Γ : SimpleGraph W) :
    componentMult K Γ =
      Nat.card {C : K.ConnectedComponent // Nonempty (K.induce C.supp ≃g Γ)} := by
  rw [componentMult_def, ← Nat.card_coe_set_eq]
  rfl

/-- Component multiplicity `componentMult K Γ` is invariant under graph isomorphisms in both
`K` and `Γ`. -/
theorem componentMult_congr {U₁ U₂ W₁ W₂ : Type*}
    {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂}
    {Γ₁ : SimpleGraph W₁} {Γ₂ : SimpleGraph W₂}
    (eK : K₁ ≃g K₂) (eΓ : Γ₁ ≃g Γ₂) :
    componentMult K₁ Γ₁ = componentMult K₂ Γ₂ := by
  rw [componentMult_eq_natCard, componentMult_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquiv eK.connectedComponentEquiv fun C ↦ ?_)
  constructor
  · rintro ⟨σ⟩; exact ⟨(induceSuppIso eK C).symm.trans (σ.trans eΓ)⟩
  · rintro ⟨σ⟩; exact ⟨(induceSuppIso eK C).trans (σ.trans eΓ.symm)⟩

private lemma finite_connectedComponent {U : Type*} [Finite U] (K : SimpleGraph U) :
    Finite K.ConnectedComponent :=
  Finite.of_surjective K.connectedComponentMk fun C ↦ by
    obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨v, rfl⟩

private lemma finite_tokenTwo (V : Type*) [Finite V] : Finite {s : Finset V // s.card = 2} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact inferInstance

private lemma three_le_natCard_tokenTwo {W : Type*} (hW : 3 ≤ Nat.card W) :
    3 ≤ Nat.card {s : Finset W // s.card = 2} := by
  rw [natCard_tokenTwo_eq_choose_two]
  have hle : (3 : ℕ).choose 2 ≤ (Nat.card W).choose 2 := Nat.choose_le_choose 2 hW
  exact le_trans (by decide : 3 ≤ (3 : ℕ).choose 2) hle

private lemma componentMult_eq_zero_of_lt_natCard {U W : Type*} [Finite U]
    (K : SimpleGraph U) (Γ : SimpleGraph W) (hlt : Nat.card U < Nat.card W) :
    componentMult K Γ = 0 := by
  rw [componentMult_eq_natCard]
  have hempty : IsEmpty {C : K.ConnectedComponent // Nonempty (K.induce C.supp ≃g Γ)} := ⟨by
    rintro ⟨C, ⟨σ⟩⟩
    have hle : Nat.card C.supp ≤ Nat.card U := Finite.card_subtype_le (fun u : U ↦ u ∈ C.supp)
    have heq : Nat.card C.supp = Nat.card W := Nat.card_congr σ.toEquiv
    omega⟩
  exact Nat.card_of_isEmpty

/-- Step 2 multiplicity formula (`\label{thm:all}`, lines 909–912): for any finite graph `K` and
finite connected graph `Γ` of order at least `3`,
`μ_{F₂(K)}(F₂(Γ)) = μ_K(Γ) + ι(K) * μ_K(F₂(Γ))`. -/
theorem componentMult_twoTokenGraph_twoTokenGraph {U W : Type*} [Finite U] [Finite W]
    (K : SimpleGraph U) {Γ : SimpleGraph W} (hΓ : Γ.Connected) (hW : 3 ≤ Nat.card W) :
    componentMult K.twoTokenGraph Γ.twoTokenGraph =
      componentMult K Γ +
        Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 1} *
          componentMult K Γ.twoTokenGraph := by
  classical
  let _ : Finite {s : Finset U // s.card = 2} := finite_tokenTwo U
  let _ : Finite {s : Finset W // s.card = 2} := finite_tokenTwo W
  let _ : Finite K.ConnectedComponent := finite_connectedComponent K
  let _ : Finite K.twoTokenGraph.ConnectedComponent := finite_connectedComponent K.twoTokenGraph
  have hΓ_tok_card : 3 ≤ Nat.card {s : Finset W // s.card = 2} := three_le_natCard_tokenTwo hW
  have hΓ_tok_prime : Γ.twoTokenGraph.IsCartesianPrime :=
    twoTokenGraph_isCartesianPrime hΓ hW
  let E₁ := {C : K.ConnectedComponent // Nonempty (K.induce C.supp ≃g Γ)}
  let E₂ := {I : K.ConnectedComponent // Nat.card I.supp = 1} ×
    {D : K.ConnectedComponent // Nonempty (K.induce D.supp ≃g Γ.twoTokenGraph)}
  let MSub := {M : K.twoTokenGraph.ConnectedComponent //
    Nonempty (K.twoTokenGraph.induce M.supp ≃g Γ.twoTokenGraph)}
  have hC_ge3 : ∀ C : E₁, 3 ≤ Nat.card C.1.supp := fun ⟨_, ⟨σ⟩⟩ ↦ by
    rw [Nat.card_congr σ.toEquiv]; exact hW
  have hID_ne : ∀ (I : {I : K.ConnectedComponent // Nat.card I.supp = 1})
      (D : {D : K.ConnectedComponent // Nonempty (K.induce D.supp ≃g Γ.twoTokenGraph)}),
      I.1 ≠ D.1 := fun I D heq ↦ by
    obtain ⟨σ⟩ := D.2
    have hD_card : 3 ≤ Nat.card D.1.supp := by
      rw [Nat.card_congr σ.toEquiv]; exact hΓ_tok_card
    have hI_card := I.2
    rw [heq] at hI_card
    omega
  let f : E₁ ⊕ E₂ → MSub := fun
    | Sum.inl C =>
      let C' : {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp} :=
        ⟨C.1, by have := hC_ge3 C; omega⟩
      let M := (tokenComponentEquivSector K).symm (Sum.inl C')
      ⟨M, by
        have hM : tokenComponentEquivSector K M = Sum.inl C' :=
          (tokenComponentEquivSector K).apply_symm_apply _
        obtain ⟨⟨iso⟩, _⟩ := component_iso_and_isCartesianPrime_of_eq_inl K hM (hC_ge3 C)
        obtain ⟨σ⟩ := C.2
        exact ⟨iso.trans σ.twoToken⟩⟩
    | Sum.inr (I, D) =>
      let hID := hID_ne I D
      let M := (tokenComponentEquivSector K).symm (Sum.inr (tokenPair hID))
      ⟨M, by
        have hM : tokenComponentEquivSector K M = Sum.inr (tokenPair hID) :=
          (tokenComponentEquivSector K).apply_symm_apply _
        obtain ⟨iso⟩ := component_iso_right_of_eq_inr_card_one K hID hM I.2
        obtain ⟨σ⟩ := D.2
        exact ⟨iso.trans σ⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      rcases x with C₁ | ⟨I₁, D₁⟩ <;> rcases y with C₂ | ⟨I₂, D₂⟩
      · have hM_eq := congrArg (fun z : MSub ↦ tokenComponentEquivSector K z.1) hxy
        simp only [f, Equiv.apply_symm_apply, Sum.inl.injEq, Subtype.mk.injEq] at hM_eq
        exact congrArg Sum.inl (Subtype.ext hM_eq)
      · have hM_eq := congrArg (fun z : MSub ↦ tokenComponentEquivSector K z.1) hxy
        simp only [f, Equiv.apply_symm_apply] at hM_eq
        cases hM_eq
      · have hM_eq := congrArg (fun z : MSub ↦ tokenComponentEquivSector K z.1) hxy
        simp only [f, Equiv.apply_symm_apply] at hM_eq
        cases hM_eq
      · have hM_eq := congrArg (fun z : MSub ↦ tokenComponentEquivSector K z.1) hxy
        simp only [f, Equiv.apply_symm_apply, Sum.inr.injEq] at hM_eq
        rw [tokenPair_eq_iff] at hM_eq
        rcases hM_eq with ⟨hI, hD⟩ | ⟨hID₁₂, _⟩
        · exact congrArg Sum.inr (Prod.ext (Subtype.ext hI) (Subtype.ext hD))
        · exfalso
          obtain ⟨σ⟩ := D₂.2
          have hD2 : 3 ≤ Nat.card D₂.1.supp := by
            rw [Nat.card_congr σ.toEquiv]; exact hΓ_tok_card
          have hI1 := I₁.2
          rw [hID₁₂] at hI1
          omega
    · rintro ⟨M, ⟨ψ⟩⟩
      cases hM : tokenComponentEquivSector K M with
      | inl C =>
        by_cases h2 : Nat.card C.1.supp = 2
        · exfalso
          obtain ⟨_, hsub⟩ := component_iso_top_fin_one_of_eq_inl K hM h2
          let _ : Finite M.supp := Subtype.finite
          have hcard_le : Nat.card M.supp ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
          have hcard_M : 3 ≤ Nat.card M.supp := by
            rw [Nat.card_congr ψ.toEquiv]; exact hΓ_tok_card
          omega
        · have h3 : 3 ≤ Nat.card C.1.supp := by have := C.2; omega
          obtain ⟨⟨iso⟩, _⟩ := component_iso_and_isCartesianPrime_of_eq_inl K hM h3
          have hcomp : Nonempty (K.induce C.1.supp ≃g Γ) :=
            nonempty_iso_of_twoTokenGraph_iso_of_connected C.1.connected_toSimpleGraph h3
              ⟨iso.symm.trans ψ⟩
          refine ⟨Sum.inl ⟨C.1, hcomp⟩, Subtype.ext ?_⟩
          change (tokenComponentEquivSector K).symm (Sum.inl ⟨C.1, C.2⟩) = M
          rw [← hM, (tokenComponentEquivSector K).symm_apply_apply]
      | inr S =>
        obtain ⟨C₁, C₂, hC, hS⟩ := Finset.card_eq_two.mp S.2
        have hSeq : S = tokenPair hC := Subtype.ext (by rw [hS, val_tokenPair hC])
        rw [hSeq] at hM
        have hM_prime : (K.twoTokenGraph.induce M.supp).IsCartesianPrime :=
          (Iso.isCartesianPrime_iff ψ.symm).mp hΓ_tok_prime
        have hnot2 : ¬ (2 ≤ Nat.card C₁.supp ∧ 2 ≤ Nat.card C₂.supp) := fun ⟨h1, h2⟩ ↦
          not_isCartesianPrime_of_eq_inr K hC hM h1 h2 hM_prime
        have _ : Nonempty C₁.supp := C₁.nonempty_supp.to_subtype
        have _ : Nonempty C₂.supp := C₂.nonempty_supp.to_subtype
        have hc1_pos : 0 < Nat.card C₁.supp := Nat.card_pos
        have hc2_pos : 0 < Nat.card C₂.supp := Nat.card_pos
        have h1_or_h2 : Nat.card C₁.supp = 1 ∨ Nat.card C₂.supp = 1 := by omega
        rcases h1_or_h2 with h1 | h2
        · obtain ⟨iso⟩ := component_iso_right_of_eq_inr_card_one K hC hM h1
          refine ⟨Sum.inr (⟨C₁, h1⟩, ⟨C₂, ⟨iso.symm.trans ψ⟩⟩), Subtype.ext ?_⟩
          change (tokenComponentEquivSector K).symm (Sum.inr (tokenPair _)) = M
          rw [show tokenPair (hID_ne ⟨C₁, h1⟩ ⟨C₂, ⟨iso.symm.trans ψ⟩⟩) = tokenPair hC from rfl,
            ← hM, (tokenComponentEquivSector K).symm_apply_apply]
        · obtain ⟨iso⟩ := component_iso_left_of_eq_inr_card_one K hC hM h2
          refine ⟨Sum.inr (⟨C₂, h2⟩, ⟨C₁, ⟨iso.symm.trans ψ⟩⟩), Subtype.ext ?_⟩
          change (tokenComponentEquivSector K).symm (Sum.inr (tokenPair _)) = M
          rw [tokenPair_comm, ← hM, (tokenComponentEquivSector K).symm_apply_apply]
  rw [componentMult_eq_natCard, componentMult_eq_natCard, componentMult_eq_natCard]
  rw [Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_sum, Nat.card_prod]

end ComponentMultiplicity

/-! ### 3. Multiplicity Recovery and Theorem 1.1 -/

section Reconstruction

private lemma lt_choose_two_of_four_le {r : ℕ} (hr : 4 ≤ r) : r < r.choose 2 := by
  rw [Nat.choose_two_right]
  have hmul : 2 * (r + 1) ≤ r * (r - 1) := by
    cases r with
    | zero => omega
    | succ r' => simp only [Nat.succ_sub_one]; nlinarith
  have hdiv : r + 1 ≤ r * (r - 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  omega

private lemma componentMult_eq_aux {U V W : Type*} [Finite U] [Finite V] [Finite W]
    {G : SimpleGraph U} {H : SimpleGraph V} (hUV : Nat.card U = Nat.card V)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph))
    (hι : Nat.card {C : G.ConnectedComponent // Nat.card C.supp = 1} =
      Nat.card {C : H.ConnectedComponent // Nat.card C.supp = 1}) :
    ∀ (d : ℕ) (Γ : SimpleGraph W),
      Γ.Connected → 3 ≤ Nat.card W → Nat.card U - Nat.card W = d →
      componentMult G Γ = componentMult H Γ := by
  intro d
  induction d using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    intro Γ hΓ hW hd
    obtain ⟨φ⟩ := hiso
    by_cases hgt : Nat.card U < Nat.card W
    · rw [componentMult_eq_zero_of_lt_natCard G Γ hgt,
        componentMult_eq_zero_of_lt_natCard H Γ (hUV ▸ hgt)]
    · have hle : Nat.card W ≤ Nat.card U := le_of_not_gt hgt
      have htok_eq : componentMult G.twoTokenGraph Γ.twoTokenGraph =
          componentMult H.twoTokenGraph Γ.twoTokenGraph :=
        componentMult_congr φ Iso.refl
      rw [componentMult_twoTokenGraph_twoTokenGraph G hΓ hW,
        componentMult_twoTokenGraph_twoTokenGraph H hΓ hW, hι] at htok_eq
      by_cases h3 : Nat.card W = 3
      · have hself : Γ.twoTokenGraph ≃g Γ := twoTokenGraph_iso_self_of_card_three Γ h3
        rw [componentMult_congr Iso.refl hself, componentMult_congr Iso.refl hself] at htok_eq
        have hmul : (1 + Nat.card {C : H.ConnectedComponent // Nat.card C.supp = 1}) *
            componentMult G Γ =
            (1 + Nat.card {C : H.ConnectedComponent // Nat.card C.supp = 1}) *
            componentMult H Γ := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      · have h4 : 4 ≤ Nat.card W := by omega
        have hlt_ch : Nat.card W < (Nat.card W).choose 2 := lt_choose_two_of_four_le h4
        let _ : Finite {s : Finset W // s.card = 2} := finite_tokenTwo W
        have hcard_tok : Nat.card {s : Finset W // s.card = 2} = (Nat.card W).choose 2 :=
          natCard_tokenTwo_eq_choose_two W
        have hΓ_tok_mult : componentMult G Γ.twoTokenGraph =
            componentMult H Γ.twoTokenGraph := by
          by_cases hgt2 : Nat.card U < Nat.card {s : Finset W // s.card = 2}
          · rw [componentMult_eq_zero_of_lt_natCard G _ hgt2,
              componentMult_eq_zero_of_lt_natCard H _ (hUV ▸ hgt2)]
          · have hlt_d : Nat.card U - Nat.card {s : Finset W // s.card = 2} < d := by omega
            exact ih _ hlt_d Γ.twoTokenGraph
              ((Γ.twoTokenGraph_connected_iff hW).mpr hΓ) (by omega) rfl
        rw [hΓ_tok_mult] at htok_eq
        omega

/-- Step 2 of Theorem `\label{thm:all}` (lines 923–937): if `G` and `H` are finite graphs of
common order at least `3` with `G` having an edge and `G.twoTokenGraph ≃g H.twoTokenGraph`, then
`componentMult G Γ = componentMult H Γ` for every finite connected graph `Γ` of order at least `3`.
-/
theorem componentMult_eq_of_twoTokenGraph_iso
    {U V W : Type*} [Finite U] [Finite V] [Finite W]
    {G : SimpleGraph U} {H : SimpleGraph V} {Γ : SimpleGraph W}
    (hU : 3 ≤ Nat.card U) (hUV : Nat.card U = Nat.card V)
    (hGe : G.edgeSet.Nonempty)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph))
    (hΓ : Γ.Connected) (hW : 3 ≤ Nat.card W) :
    componentMult G Γ = componentMult H Γ := by
  obtain ⟨_, hι⟩ := natCard_connectedComponent_and_isolates_eq_of_twoTokenGraph_iso
    G H hU hUV hGe hiso
  exact componentMult_eq_aux hUV hiso hι (Nat.card U - Nat.card W) Γ hΓ hW rfl

private noncomputable def isoTopFinOneOfCardOne {α : Type*} (K : SimpleGraph α)
    (h1 : Nat.card α = 1) : K ≃g (⊤ : SimpleGraph (Fin 1)) :=
  let _ : Subsingleton α := (Nat.card_eq_one_iff_unique.mp h1).1
  let _ : Nonempty α := (Nat.card_eq_one_iff_unique.mp h1).2
  { toFun := fun _ ↦ 0
    invFun := fun _ ↦ Classical.arbitrary α
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _
    map_rel_iff' := fun {a b} ↦ by rw [Subsingleton.elim a b]; simp }

private noncomputable def isoTopFinTwoOfConnectedCardTwo {α : Type*} [Finite α]
    (K : SimpleGraph α) (hK : K.Connected) (h2 : Nat.card α = 2) :
    K ≃g (⊤ : SimpleGraph (Fin 2)) :=
  let _ : DecidableEq α := Classical.decEq α
  let e : α ≃ Fin 2 := Finite.equivFinOfCardEq h2
  { toEquiv := e
    map_rel_iff' := fun {a b} ↦ by
      change (e a ≠ e b) ↔ K.Adj a b
      rw [ne_eq, e.injective.eq_iff]
      refine ⟨fun hab ↦ ?_, fun hadj ↦ hadj.ne⟩
      obtain ⟨p⟩ := hK a b
      cases p with
      | nil => exact (hab rfl).elim
      | @cons _ w _ haw _ =>
        have hwa : w ≠ a := haw.ne.symm
        have hw_eq : w = b := by
          by_contra hwb
          have hfin : Fintype α := Fintype.ofFinite α
          have hsub : ({a, b, w} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
          have hcard3 : ({a, b, w} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hwa.symm]),
              Finset.card_pair (Ne.symm hwb)]
          have hle := Finset.card_le_card hsub
          rw [hcard3, Finset.card_univ, ← Nat.card_eq_fintype_card, h2] at hle
          omega
        exact hw_eq ▸ haw }

/-- Multiplicity of `K₁` (`⊤ : SimpleGraph (Fin 1)`) equals the number of isolated vertices. -/
theorem componentMult_top_fin_one_eq {U : Type*} (K : SimpleGraph U) :
    componentMult K (⊤ : SimpleGraph (Fin 1)) =
      Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 1} := by
  rw [componentMult_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ ?_)
  constructor
  · rintro ⟨σ⟩
    rw [Nat.card_congr σ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro h1
    exact ⟨isoTopFinOneOfCardOne (K.induce C.supp) h1⟩

/-- Multiplicity of `K₂` (`⊤ : SimpleGraph (Fin 2)`) equals the number of order-`2` components. -/
theorem componentMult_top_fin_two_eq {U : Type*} [Finite U] (K : SimpleGraph U) :
    componentMult K (⊤ : SimpleGraph (Fin 2)) =
      Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 2} := by
  rw [componentMult_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ ?_)
  constructor
  · rintro ⟨σ⟩
    rw [Nat.card_congr σ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro h2
    exact ⟨isoTopFinTwoOfConnectedCardTwo (K.induce C.supp) C.connected_toSimpleGraph h2⟩

/-- Step 3 (order-`1` components): under the hypotheses of Step 2, `G` and `H` have the same
number of `K₁` components. -/
theorem componentMult_top_fin_one_eq_of_twoTokenGraph_iso
    {U V : Type*} [Finite U] [Finite V] {G : SimpleGraph U} {H : SimpleGraph V}
    (hU : 3 ≤ Nat.card U) (hUV : Nat.card U = Nat.card V) (hGe : G.edgeSet.Nonempty)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) :
    componentMult G (⊤ : SimpleGraph (Fin 1)) =
      componentMult H (⊤ : SimpleGraph (Fin 1)) := by
  rw [componentMult_top_fin_one_eq, componentMult_top_fin_one_eq]
  exact (natCard_connectedComponent_and_isolates_eq_of_twoTokenGraph_iso
    G H hU hUV hGe hiso).2

private lemma exists_componentEquiv_ge_three
    {U V : Type*} [Finite U] [Finite V] {G : SimpleGraph U} {H : SimpleGraph V}
    (hU : 3 ≤ Nat.card U) (hUV : Nat.card U = Nat.card V) (hGe : G.edgeSet.Nonempty)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) :
    ∃ e₃ : {C : G.ConnectedComponent // 3 ≤ Nat.card C.supp} ≃
        {D : H.ConnectedComponent // 3 ≤ Nat.card D.supp},
      ∀ C, Nonempty (G.induce C.1.supp ≃g H.induce (e₃ C).1.supp) := by
  let S₁ := {C : G.ConnectedComponent // 3 ≤ Nat.card C.supp}
  let S₂ := {D : H.ConnectedComponent // 3 ≤ Nat.card D.supp}
  let _ : Finite G.ConnectedComponent := finite_connectedComponent G
  let _ : Finite H.ConnectedComponent := finite_connectedComponent H
  let R : S₁ ⊕ S₂ → S₁ ⊕ S₂ → Prop := fun
    | Sum.inl C₁, Sum.inl C₂ => Nonempty (G.induce C₁.1.supp ≃g G.induce C₂.1.supp)
    | Sum.inl C₁, Sum.inr D₂ => Nonempty (G.induce C₁.1.supp ≃g H.induce D₂.1.supp)
    | Sum.inr D₁, Sum.inl C₂ => Nonempty (H.induce D₁.1.supp ≃g G.induce C₂.1.supp)
    | Sum.inr D₁, Sum.inr D₂ => Nonempty (H.induce D₁.1.supp ≃g H.induce D₂.1.supp)
  have hR_equiv : Equivalence R :=
    { refl := fun x ↦ by cases x <;> exact ⟨Iso.refl⟩
      symm := fun {x y} h ↦ by
        cases x <;> cases y <;> obtain ⟨e⟩ := h <;> exact ⟨e.symm⟩
      trans := fun {x y z} h₁ h₂ ↦ by
        cases x <;> cases y <;> cases z <;>
          obtain ⟨e₁⟩ := h₁ <;> obtain ⟨e₂⟩ := h₂ <;> exact ⟨e₁.trans e₂⟩ }
  let s : Setoid (S₁ ⊕ S₂) := ⟨R, hR_equiv⟩
  let Q := Quotient s
  let f₁ : S₁ → Q := fun C ↦ Quotient.mk s (Sum.inl C)
  let f₂ : S₂ → Q := fun D ↦ Quotient.mk s (Sum.inr D)
  have hfiber_card : ∀ q : Q, Nat.card {C : S₁ // f₁ C = q} = Nat.card {D : S₂ // f₂ D = q} := by
    intro q
    have hq : Quotient.mk s q.out = q := Quotient.out_eq q
    cases h_out : q.out with
    | inl C₀ =>
      have hq' : Quotient.mk s (Sum.inl C₀) = q := h_out ▸ hq
      have e₁ : {C : S₁ // f₁ C = q} ≃
          {C : G.ConnectedComponent // Nonempty (G.induce C.supp ≃g G.induce C₀.1.supp)} :=
        { toFun := fun C ↦ ⟨C.1.1, Quotient.exact (C.2.trans hq'.symm)⟩
          invFun := fun C ↦ ⟨⟨C.1, C.2.elim fun σ ↦ by
            rw [Nat.card_congr σ.toEquiv]; exact C₀.2⟩,
            (Quotient.sound (a := Sum.inl ⟨C.1, _⟩) (b := Sum.inl C₀) C.2).trans hq'⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have e₂ : {D : S₂ // f₂ D = q} ≃
          {D : H.ConnectedComponent // Nonempty (H.induce D.supp ≃g G.induce C₀.1.supp)} :=
        { toFun := fun D ↦ ⟨D.1.1, Quotient.exact (D.2.trans hq'.symm)⟩
          invFun := fun D ↦ ⟨⟨D.1, D.2.elim fun σ ↦ by
            rw [Nat.card_congr σ.toEquiv]; exact C₀.2⟩,
            (Quotient.sound (a := Sum.inr ⟨D.1, _⟩) (b := Sum.inl C₀) D.2).trans hq'⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e₁, Nat.card_congr e₂, ← componentMult_eq_natCard,
        ← componentMult_eq_natCard]
      exact componentMult_eq_of_twoTokenGraph_iso hU hUV hGe hiso
        C₀.1.connected_toSimpleGraph C₀.2
    | inr D₀ =>
      have hq' : Quotient.mk s (Sum.inr D₀) = q := h_out ▸ hq
      have e₁ : {C : S₁ // f₁ C = q} ≃
          {C : G.ConnectedComponent // Nonempty (G.induce C.supp ≃g H.induce D₀.1.supp)} :=
        { toFun := fun C ↦ ⟨C.1.1, Quotient.exact (C.2.trans hq'.symm)⟩
          invFun := fun C ↦ ⟨⟨C.1, C.2.elim fun σ ↦ by
            rw [Nat.card_congr σ.toEquiv]; exact D₀.2⟩,
            (Quotient.sound (a := Sum.inl ⟨C.1, _⟩) (b := Sum.inr D₀) C.2).trans hq'⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have e₂ : {D : S₂ // f₂ D = q} ≃
          {D : H.ConnectedComponent // Nonempty (H.induce D.supp ≃g H.induce D₀.1.supp)} :=
        { toFun := fun D ↦ ⟨D.1.1, Quotient.exact (D.2.trans hq'.symm)⟩
          invFun := fun D ↦ ⟨⟨D.1, D.2.elim fun σ ↦ by
            rw [Nat.card_congr σ.toEquiv]; exact D₀.2⟩,
            (Quotient.sound (a := Sum.inr ⟨D.1, _⟩) (b := Sum.inr D₀) D.2).trans hq'⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e₁, Nat.card_congr e₂, ← componentMult_eq_natCard,
        ← componentMult_eq_natCard]
      exact componentMult_eq_of_twoTokenGraph_iso hU hUV hGe hiso
        D₀.1.connected_toSimpleGraph D₀.2
  let eq_q : ∀ q : Q, {C : S₁ // f₁ C = q} ≃ {D : S₂ // f₂ D = q} := fun q ↦
    (Finite.card_eq.mp (hfiber_card q)).some
  let e₃ : S₁ ≃ S₂ :=
    (Equiv.sigmaFiberEquiv f₁).symm.trans
      ((Equiv.sigmaCongrRight eq_q).trans (Equiv.sigmaFiberEquiv f₂))
  refine ⟨e₃, fun C ↦ ?_⟩
  have hfib : f₂ (e₃ C) = f₁ C := (eq_q (f₁ C) ⟨C, rfl⟩).2
  exact Quotient.exact hfib.symm

private lemma sum_natCard_supp_partition {U : Type*} [Finite U] (K : SimpleGraph U)
    [Fintype {C : K.ConnectedComponent // 3 ≤ Nat.card C.supp}] :
    Nat.card U =
      Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 1} +
        2 * Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 2} +
        ∑ C : {C : K.ConnectedComponent // 3 ≤ Nat.card C.supp}, Nat.card C.1.supp := by
  classical
  let _ : Finite K.ConnectedComponent := finite_connectedComponent K
  let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  have hsum_all := K.sum_connectedComponent_ncard_supp
  have hpos : ∀ C : K.ConnectedComponent, 1 ≤ Nat.card C.supp := fun C ↦ by
    have _ : Nonempty C.supp := C.nonempty_supp.to_subtype
    exact Nat.card_pos
  have hnc_eq : ∀ C : K.ConnectedComponent, C.supp.ncard = Nat.card C.supp := fun C ↦
    Nat.card_coe_set_eq C.supp
  simp_rw [hnc_eq] at hsum_all
  let s1 := Finset.univ.filter (fun C : K.ConnectedComponent ↦ Nat.card C.supp = 1)
  let s1c := Finset.univ.filter (fun C : K.ConnectedComponent ↦ ¬ (Nat.card C.supp = 1))
  let s2 := Finset.univ.filter (fun C : K.ConnectedComponent ↦ Nat.card C.supp = 2)
  let s3 := Finset.univ.filter (fun C : K.ConnectedComponent ↦ 3 ≤ Nat.card C.supp)
  have hsplit1 : (∑ C : K.ConnectedComponent, Nat.card C.supp) =
      (∑ C ∈ s1, Nat.card C.supp) + ∑ C ∈ s1c, Nat.card C.supp :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun C : K.ConnectedComponent ↦ Nat.card C.supp = 1)
      (fun C : K.ConnectedComponent ↦ Nat.card C.supp)).symm
  have hs1c_f2 : s1c.filter (fun C : K.ConnectedComponent ↦ Nat.card C.supp = 2) = s2 := by
    ext C; simp only [s1c, s2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hs1c_f2c : s1c.filter (fun C : K.ConnectedComponent ↦ ¬ (Nat.card C.supp = 2)) = s3 := by
    ext C; simp only [s1c, s3, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hpos C; omega
  have hsplit2 : (∑ C ∈ s1c, Nat.card C.supp) =
      (∑ C ∈ s2, Nat.card C.supp) + ∑ C ∈ s3, Nat.card C.supp := by
    rw [← hs1c_f2, ← hs1c_f2c]
    exact (Finset.sum_filter_add_sum_filter_not s1c
      (fun C : K.ConnectedComponent ↦ Nat.card C.supp = 2)
      (fun C : K.ConnectedComponent ↦ Nat.card C.supp)).symm
  have hterm1 : (∑ C ∈ s1, Nat.card C.supp) =
      Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 1} := by
    have h1 : ∀ C ∈ s1, Nat.card C.supp = 1 := fun C hC ↦ (Finset.mem_filter.mp hC).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hterm2 : (∑ C ∈ s2, Nat.card C.supp) =
      2 * Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 2} := by
    have h2 : ∀ C ∈ s2, Nat.card C.supp = 2 := fun C hC ↦ (Finset.mem_filter.mp hC).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hterm3 : (∑ C ∈ s3, Nat.card C.supp) =
      ∑ C : {C : K.ConnectedComponent // 3 ≤ Nat.card C.supp}, Nat.card C.1.supp := by
    rw [← Finset.sum_coe_sort s3 (fun C ↦ Nat.card C.supp)]
    let es3 : s3 ≃ {C : K.ConnectedComponent // 3 ≤ Nat.card C.supp} :=
      Equiv.subtypeEquivRight fun C ↦ by simp [s3]
    exact Fintype.sum_equiv es3 _ _ fun C ↦ rfl
  rw [← hsum_all, hsplit1, hsplit2, hterm1, hterm2, hterm3]
  omega

/-- Step 3 (order-`2` components): under the hypotheses of Step 2, `G` and `H` have the same
number of `K₂` components. -/
theorem componentMult_top_fin_two_eq_of_twoTokenGraph_iso
    {U V : Type*} [Finite U] [Finite V] {G : SimpleGraph U} {H : SimpleGraph V}
    (hU : 3 ≤ Nat.card U) (hUV : Nat.card U = Nat.card V) (hGe : G.edgeSet.Nonempty)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) :
    componentMult G (⊤ : SimpleGraph (Fin 2)) =
      componentMult H (⊤ : SimpleGraph (Fin 2)) := by
  classical
  let _ : Finite G.ConnectedComponent := finite_connectedComponent G
  let _ : Finite H.ConnectedComponent := finite_connectedComponent H
  let _ : Fintype {C : G.ConnectedComponent // 3 ≤ Nat.card C.supp} := Fintype.ofFinite _
  let _ : Fintype {D : H.ConnectedComponent // 3 ≤ Nat.card D.supp} := Fintype.ofFinite _
  obtain ⟨e₃, he₃⟩ := exists_componentEquiv_ge_three hU hUV hGe hiso
  have hsum3 : (∑ C : {C : G.ConnectedComponent // 3 ≤ Nat.card C.supp}, Nat.card C.1.supp) =
      ∑ D : {D : H.ConnectedComponent // 3 ≤ Nat.card D.supp}, Nat.card D.1.supp :=
    Fintype.sum_equiv e₃ _ _ fun C ↦ by
      obtain ⟨σ⟩ := he₃ C
      exact Nat.card_congr σ.toEquiv
  obtain ⟨_, hι⟩ := natCard_connectedComponent_and_isolates_eq_of_twoTokenGraph_iso
    G H hU hUV hGe hiso
  have hpG := sum_natCard_supp_partition G
  have hpH := sum_natCard_supp_partition H
  rw [componentMult_top_fin_two_eq, componentMult_top_fin_two_eq]
  omega

private lemma iso_apply_val_eq {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {eComp : G.ConnectedComponent ≃ H.ConnectedComponent}
    (σ : ∀ C : G.ConnectedComponent, G.induce C.supp ≃g H.induce (eComp C).supp)
    {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂) {u : U}
    (h₁ : u ∈ C₁.supp) (h₂ : u ∈ C₂.supp) :
    (σ C₁ ⟨u, h₁⟩).1 = (σ C₂ ⟨u, h₂⟩).1 := by
  subst hC; rfl

private lemma iso_symm_apply_val_eq {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {eComp : G.ConnectedComponent ≃ H.ConnectedComponent}
    (σ : ∀ C : G.ConnectedComponent, G.induce C.supp ≃g H.induce (eComp C).supp)
    {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂) {v : V}
    (h₁ : v ∈ (eComp C₁).supp) (h₂ : v ∈ (eComp C₂).supp) :
    ((σ C₁).symm ⟨v, h₁⟩).1 = ((σ C₂).symm ⟨v, h₂⟩).1 := by
  subst hC; rfl

private noncomputable def isoOfComponentIso {U V : Type*}
    {G : SimpleGraph U} {H : SimpleGraph V}
    (eComp : G.ConnectedComponent ≃ H.ConnectedComponent)
    (σ : ∀ C : G.ConnectedComponent, G.induce C.supp ≃g H.induce (eComp C).supp) :
    G ≃g H := by
  refine
    { toFun := fun u ↦ (σ (G.connectedComponentMk u) ⟨u, rfl⟩).1
      invFun := fun v ↦
        ((σ (eComp.symm (H.connectedComponentMk v))).symm
          ⟨v, by rw [ConnectedComponent.mem_supp_iff, eComp.apply_symm_apply]⟩).1
      left_inv := fun u ↦ ?_
      right_inv := fun v ↦ ?_
      map_rel_iff' := fun {u₁ u₂} ↦ ?_ }
  · dsimp only
    let C := G.connectedComponentMk u
    let v := (σ C ⟨u, rfl⟩).1
    have hv : v ∈ (eComp C).supp := (σ C ⟨u, rfl⟩).2
    have hC_eq : eComp.symm (H.connectedComponentMk v) = C := by
      rw [(ConnectedComponent.mem_supp_iff (eComp C) v).mp hv, eComp.symm_apply_apply]
    change ((σ (eComp.symm (H.connectedComponentMk v))).symm _).1 = u
    rw [iso_symm_apply_val_eq σ hC_eq _ hv]
    have hpt : (⟨v, hv⟩ : (eComp C).supp) = σ C ⟨u, rfl⟩ := Subtype.ext rfl
    rw [hpt, (σ C).symm_apply_apply]
  · dsimp only
    let D := H.connectedComponentMk v
    let C := eComp.symm D
    have hv_mem : v ∈ (eComp C).supp := by
      rw [ConnectedComponent.mem_supp_iff, eComp.apply_symm_apply]
    let u := ((σ C).symm ⟨v, hv_mem⟩).1
    have hu : u ∈ C.supp := ((σ C).symm ⟨v, hv_mem⟩).2
    have hmk_eq : G.connectedComponentMk u = C := (ConnectedComponent.mem_supp_iff C u).mp hu
    have hval : (σ (G.connectedComponentMk u) ⟨u, rfl⟩).1 = (σ C ⟨u, hu⟩).1 :=
      iso_apply_val_eq σ hmk_eq rfl hu
    have hpt : (⟨u, hu⟩ : C.supp) = (σ C).symm ⟨v, hv_mem⟩ := Subtype.ext rfl
    change (σ (G.connectedComponentMk u) ⟨u, rfl⟩).1 = v
    rw [hval, hpt, (σ C).apply_symm_apply]
  · constructor
    · intro hH
      have hv₁ : H.connectedComponentMk (σ (G.connectedComponentMk u₁) ⟨u₁, rfl⟩).1 =
          eComp (G.connectedComponentMk u₁) :=
        (σ (G.connectedComponentMk u₁) ⟨u₁, rfl⟩).2
      have hv₂ : H.connectedComponentMk (σ (G.connectedComponentMk u₂) ⟨u₂, rfl⟩).1 =
          eComp (G.connectedComponentMk u₂) :=
        (σ (G.connectedComponentMk u₂) ⟨u₂, rfl⟩).2
      have hmk_eq : G.connectedComponentMk u₁ = G.connectedComponentMk u₂ :=
        eComp.injective
          (hv₁.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj hH).trans hv₂))
      let C := G.connectedComponentMk u₁
      have hu₂C : u₂ ∈ C.supp := (ConnectedComponent.mem_supp_iff C u₂).mpr hmk_eq.symm
      have hval2 : (σ (G.connectedComponentMk u₂) ⟨u₂, rfl⟩).1 = (σ C ⟨u₂, hu₂C⟩).1 :=
        iso_apply_val_eq σ hmk_eq.symm _ hu₂C
      have hH' : (H.induce (eComp C).supp).Adj (σ C ⟨u₁, rfl⟩) (σ C ⟨u₂, hu₂C⟩) := by
        change H.Adj (σ C ⟨u₁, rfl⟩).1 (σ C ⟨u₂, hu₂C⟩).1
        rw [← hval2]; exact hH
      exact ((σ C).map_rel_iff (a := ⟨u₁, rfl⟩) (b := ⟨u₂, hu₂C⟩)).mp hH'
    · intro hG
      have hmk_eq : G.connectedComponentMk u₁ = G.connectedComponentMk u₂ :=
        ConnectedComponent.connectedComponentMk_eq_of_adj hG
      let C := G.connectedComponentMk u₁
      have hu₂C : u₂ ∈ C.supp := (ConnectedComponent.mem_supp_iff C u₂).mpr hmk_eq.symm
      have hG' : (G.induce C.supp).Adj ⟨u₁, rfl⟩ ⟨u₂, hu₂C⟩ := hG
      have hH' : H.Adj (σ C ⟨u₁, rfl⟩).1 (σ C ⟨u₂, hu₂C⟩).1 :=
        ((σ C).map_rel_iff (a := ⟨u₁, rfl⟩) (b := ⟨u₂, hu₂C⟩)).mpr hG'
      have hval2 : (σ C ⟨u₂, hu₂C⟩).1 = (σ (G.connectedComponentMk u₂) ⟨u₂, rfl⟩).1 :=
        iso_apply_val_eq σ hmk_eq _ rfl
      change H.Adj (σ C ⟨u₁, rfl⟩).1 (σ (G.connectedComponentMk u₂) ⟨u₂, rfl⟩).1
      rw [← hval2]
      exact hH'

private noncomputable def splitComp {α : Type*} [Finite α] (K : SimpleGraph α) :
    K.ConnectedComponent ≃
      {C : K.ConnectedComponent // Nat.card C.supp = 1} ⊕
        ({C : K.ConnectedComponent // Nat.card C.supp = 2} ⊕
          {C : K.ConnectedComponent // 3 ≤ Nat.card C.supp}) where
  toFun C :=
    if h1 : Nat.card C.supp = 1 then Sum.inl ⟨C, h1⟩
    else if h2 : Nat.card C.supp = 2 then Sum.inr (Sum.inl ⟨C, h2⟩)
    else Sum.inr (Sum.inr ⟨C, by
      let _ : Finite C.supp := Subtype.finite
      have _ : Nonempty C.supp := C.nonempty_supp.to_subtype
      have hpos : 0 < Nat.card C.supp := Nat.card_pos
      omega⟩)
  invFun
    | Sum.inl C => C.1
    | Sum.inr (Sum.inl C) => C.1
    | Sum.inr (Sum.inr C) => C.1
  left_inv C := by dsimp only; split_ifs <;> rfl
  right_inv x := by
    rcases x with ⟨C, h1⟩ | ⟨C, h2⟩ | ⟨C, h3⟩
    · dsimp only; rw [dite_eq_left h1]
    · have h1 : Nat.card C.supp ≠ 1 := by omega
      dsimp only; rw [dite_eq_right h1, dite_eq_left h2]
    · have h1 : Nat.card C.supp ≠ 1 := by omega
      have h2 : Nat.card C.supp ≠ 2 := by omega
      dsimp only; rw [dite_eq_right h1, dite_eq_right h2]

private lemma splitComp_apply_of_card_one {α : Type*} [Finite α] (K : SimpleGraph α)
    {C : K.ConnectedComponent} (h1 : Nat.card C.supp = 1) :
    splitComp K C = Sum.inl ⟨C, h1⟩ :=
  (splitComp K).eq_symm_apply.mp rfl

private lemma splitComp_apply_of_card_two {α : Type*} [Finite α] (K : SimpleGraph α)
    {C : K.ConnectedComponent} (h2 : Nat.card C.supp = 2) :
    splitComp K C = Sum.inr (Sum.inl ⟨C, h2⟩) :=
  (splitComp K).eq_symm_apply.mp rfl

private lemma splitComp_apply_of_three_le {α : Type*} [Finite α] (K : SimpleGraph α)
    {C : K.ConnectedComponent} (h3 : 3 ≤ Nat.card C.supp) :
    splitComp K C = Sum.inr (Sum.inr ⟨C, h3⟩) :=
  (splitComp K).eq_symm_apply.mp rfl

private lemma nonempty_iso_of_edgeSet_nonempty
    {U V : Type*} [Finite U] [Finite V] {G : SimpleGraph U} {H : SimpleGraph V}
    (hU : 3 ≤ Nat.card U) (hUV : Nat.card U = Nat.card V) (hGe : G.edgeSet.Nonempty)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) : Nonempty (G ≃g H) := by
  classical
  let _ : Finite G.ConnectedComponent := finite_connectedComponent G
  let _ : Finite H.ConnectedComponent := finite_connectedComponent H
  obtain ⟨_, hι⟩ := natCard_connectedComponent_and_isolates_eq_of_twoTokenGraph_iso
    G H hU hUV hGe hiso
  have hμ2 : Nat.card {C : G.ConnectedComponent // Nat.card C.supp = 2} =
      Nat.card {D : H.ConnectedComponent // Nat.card D.supp = 2} := by
    have hm := componentMult_top_fin_two_eq_of_twoTokenGraph_iso hU hUV hGe hiso
    rwa [componentMult_top_fin_two_eq, componentMult_top_fin_two_eq] at hm
  let e₁ : {C : G.ConnectedComponent // Nat.card C.supp = 1} ≃
      {D : H.ConnectedComponent // Nat.card D.supp = 1} := (Finite.card_eq.mp hι).some
  let e₂ : {C : G.ConnectedComponent // Nat.card C.supp = 2} ≃
      {D : H.ConnectedComponent // Nat.card D.supp = 2} := (Finite.card_eq.mp hμ2).some
  obtain ⟨e₃, he₃⟩ := exists_componentEquiv_ge_three hU hUV hGe hiso
  let eComp : G.ConnectedComponent ≃ H.ConnectedComponent :=
    (splitComp G).trans ((Equiv.sumCongr e₁ (Equiv.sumCongr e₂ e₃)).trans (splitComp H).symm)
  have hiso_comp : ∀ C : G.ConnectedComponent,
      Nonempty (G.induce C.supp ≃g H.induce (eComp C).supp) := fun C ↦ by
    dsimp only [eComp, Equiv.trans_apply]
    by_cases h1 : Nat.card C.supp = 1
    · rw [splitComp_apply_of_card_one G h1]
      exact ⟨(isoTopFinOneOfCardOne (G.induce C.supp) h1).trans
        (isoTopFinOneOfCardOne (H.induce (e₁ ⟨C, h1⟩).1.supp) (e₁ ⟨C, h1⟩).2).symm⟩
    · by_cases h2 : Nat.card C.supp = 2
      · rw [splitComp_apply_of_card_two G h2]
        exact ⟨(isoTopFinTwoOfConnectedCardTwo (G.induce C.supp) C.connected_toSimpleGraph h2).trans
          (isoTopFinTwoOfConnectedCardTwo (H.induce (e₂ ⟨C, h2⟩).1.supp)
            (e₂ ⟨C, h2⟩).1.connected_toSimpleGraph (e₂ ⟨C, h2⟩).2).symm⟩
      · have h3 : 3 ≤ Nat.card C.supp := by
          let _ : Finite C.supp := Subtype.finite
          have _ : Nonempty C.supp := C.nonempty_supp.to_subtype
          have hpos : 0 < Nat.card C.supp := Nat.card_pos
          omega
        rw [splitComp_apply_of_three_le G h3]
        exact he₃ ⟨C, h3⟩
  exact ⟨isoOfComponentIso eComp fun C ↦ (hiso_comp C).some⟩

private lemma nonempty_iso_of_edgeSet_empty
    {U V : Type*} [Finite U] [Finite V] {G : SimpleGraph U} {H : SimpleGraph V}
    (hV : 3 ≤ Nat.card V) (hUV : Nat.card U = Nat.card V)
    (hGe : ¬ G.edgeSet.Nonempty) (φ : G.twoTokenGraph ≃g H.twoTokenGraph) :
    Nonempty (G ≃g H) := by
  have hG_empty : G.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hGe
  have hG_card0 : Nat.card G.edgeSet = 0 := by simp [hG_empty]
  have htok_card : Nat.card G.twoTokenGraph.edgeSet = Nat.card H.twoTokenGraph.edgeSet :=
    Nat.card_congr φ.mapEdgeSet
  rw [natCard_edgeSet_twoTokenGraph, natCard_edgeSet_twoTokenGraph, hG_card0, mul_zero] at htok_card
  have hH_card0 : Nat.card H.edgeSet = 0 := by
    rcases mul_eq_zero.mp htok_card.symm with h | h
    · omega
    · exact h
  let _ : Finite H.edgeSet := Subtype.finite
  have hH_empty_inst : IsEmpty H.edgeSet := Nat.card_eq_zero.mp hH_card0 |>.resolve_right
    (not_infinite_iff_finite.mpr inferInstance)
  have hG_bot : G = ⊥ := SimpleGraph.edgeSet_eq_empty.mp hG_empty
  have hH_bot : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp (Set.isEmpty_coe_sort.mp hH_empty_inst)
  subst hG_bot hH_bot
  exact ⟨{ toEquiv := (Finite.card_eq.mp hUV).some, map_rel_iff' := Iff.rfl }⟩

/-- Theorem `\label{thm:all}` (Reconstruction): for any finite simple graphs `G` and `H` of order
at least `3`, `G.twoTokenGraph ≃g H.twoTokenGraph` implies `G ≃g H`. -/
theorem twoTokenGraph_reconstruction {U V : Type*} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V}
    (hU : 3 ≤ Nat.card U) (hV : 3 ≤ Nat.card V)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) : Nonempty (G ≃g H) := by
  obtain ⟨φ⟩ := hiso
  have hUV : Nat.card U = Nat.card V := natCard_eq_of_twoTokenGraph_iso hU φ
  by_cases hGe : G.edgeSet.Nonempty
  · exact nonempty_iso_of_edgeSet_nonempty hU hUV hGe ⟨φ⟩
  · exact nonempty_iso_of_edgeSet_empty hV hUV hGe φ

/-- Companion variant of Theorem `\label{thm:all}` requiring `3 ≤ Nat.card U` only, automatically
deducing `Nat.card U = Nat.card V` and `3 ≤ Nat.card V` from `G.twoTokenGraph ≃g H.twoTokenGraph`.
-/
theorem twoTokenGraph_reconstruction_of_le {U V : Type*} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V}
    (hU : 3 ≤ Nat.card U)
    (hiso : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) : Nonempty (G ≃g H) := by
  obtain ⟨φ⟩ := hiso
  have hUV : Nat.card U = Nat.card V := natCard_eq_of_twoTokenGraph_iso hU φ
  exact twoTokenGraph_reconstruction hU (by omega) ⟨φ⟩

/-- Equivalence form of Theorem `\label{thm:all}` (Abstract): for finite simple graphs `G` and `H`
of order at least `3`, `G.twoTokenGraph ≃g H.twoTokenGraph` holds if and only if `G ≃g H`. -/
theorem nonempty_twoTokenGraph_iso_iff {U V : Type*} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V}
    (hU : 3 ≤ Nat.card U) (hV : 3 ≤ Nat.card V) :
    Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph) ↔ Nonempty (G ≃g H) :=
  ⟨twoTokenGraph_reconstruction hU hV, fun ⟨σ⟩ ↦ ⟨σ.twoToken⟩⟩

end Reconstruction

end Papers.arxiv_2610_14135
