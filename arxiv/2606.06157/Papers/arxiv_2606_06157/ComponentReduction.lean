module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Tang, Wenqian Zhang, "Spectral
   radius and maximum matching covered graphs with bounded matching number", arXiv:2606.06157
   (v1), https://arxiv.org/abs/2606.06157v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06157.Defs
public import PaperLib.Combinatorics.SpectralGraph.EigenvectorTransfer

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Claim 1 Component Reduction and Saturation Erratum Counterexample for `arXiv:2606.06157`

This module formalizes Claim 1 of Tang–Zhang (`arXiv:2606.06157`, `paper.tex:204-217`) and
documents the saturation erratum in `paper.tex:208` under standard Lean axioms:

1. **Erratum 1 counterexample (`paper.tex:208`)**: `erratumClaim1G` and `erratumClaim1G1`
   on `Fin 8` with `k = 2` satisfy `erratumClaim1G ≤ erratumClaim1G1`,
   `InFamilyG erratumClaim1G 8 2`, `4` components in `erratumClaim1G1 - {0, 1}`, and
   `¬ InFamilyG erratumClaim1G1 8 2` because `4 ≤ erratumClaim1G1.matchingNumber`.
2. **Sharp Claim 1 reduction (`claim1_reduction`)**: any finite simple graph `G` of order `n`
   admitting `S : Finset V` with `2 ≤ S.card` and `S.card + k ≤ c(G - S)` satisfies
   `G.adjSpectralRadius ≤ (HbGraph n k S.card).adjSpectralRadius`, with equality if and only
   if `Nonempty (G ≃g HbGraph n k S.card)`, proved via (A) saturation to `joinCliqueUnion`,
   (B) merging components down to `S.card + k`, and (C) eigenvector edge-transfer induction to
   `HbGraph n k S.card`.
-/

public section

namespace Papers.arxiv_2606_06157

open SimpleGraph

/-! ### 1. Erratum 1 Counterexample (`paper.tex:208`) -/

section ErratumClaim1

/-- Counterexample graph $G$ on `Fin 8` disproving the `G_1 \in \mathcal{G}_{n,k}` assertion in
the saturation step (`paper.tex:208`) for `n = 8, k = 2`: `0` is universal, `1, 6, 7` are adjacent
only to `0`, and `{2, 3}` and `{4, 5}` are edges. -/
def erratumClaim1G : SimpleGraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧
      (u = 0 ∨ v = 0 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨
        (u = 5 ∧ v = 4))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `erratumClaim1G`. -/
theorem erratumClaim1G_def :
    erratumClaim1G.Adj = fun u v ↦
      u ≠ v ∧
        (u = 0 ∨ v = 0 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨
          (u = 5 ∧ v = 4)) := by rfl

/-- Pointwise characterization of adjacency in `erratumClaim1G`. -/
@[simp] theorem erratumClaim1G_adj {u v : Fin 8} :
    erratumClaim1G.Adj u v ↔
      u ≠ v ∧
        (u = 0 ∨ v = 0 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨
          (u = 5 ∧ v = 4)) := by exact Iff.rfl

/-- Decidability of adjacency in `erratumClaim1G`. -/
instance instDecidableRelErratumClaim1GAdj : DecidableRel erratumClaim1G.Adj :=
  fun _ _ ↦ decidable_of_iff _ erratumClaim1G_adj.symm

/-- Saturated graph $G_1$ of `erratumClaim1G` (`paper.tex:208`) with respect to `S = {0, 1}`
and components `{2, 3}, {4, 5}, {6}, {7}` of `G - S`: `0` and `1` are adjacent to all other
vertices, and `{2, 3}` and `{4, 5}` remain edges. -/
def erratumClaim1G1 : SimpleGraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧
      (u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `erratumClaim1G1`. -/
theorem erratumClaim1G1_def :
    erratumClaim1G1.Adj = fun u v ↦
      u ≠ v ∧
        (u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)) := by rfl

/-- Pointwise characterization of adjacency in `erratumClaim1G1`. -/
@[simp] theorem erratumClaim1G1_adj {u v : Fin 8} :
    erratumClaim1G1.Adj u v ↔
      u ≠ v ∧
        (u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)) := by exact Iff.rfl

/-- Decidability of adjacency in `erratumClaim1G1`. -/
instance instDecidableRelErratumClaim1G1Adj : DecidableRel erratumClaim1G1.Adj :=
  fun _ _ ↦ decidable_of_iff _ erratumClaim1G1_adj.symm

private def erratumLblFin (a : Fin 8) : Fin 4 :=
  if a = 2 ∨ a = 3 then 0 else if a = 4 ∨ a = 5 then 1 else if a = 6 then 2 else 3

private lemma erratumLblFin_eq_of_adj :
    ∀ a b : Fin 8, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
      erratumClaim1G1.Adj a b → erratumLblFin a = erratumLblFin b := by
  decide

private lemma erratumLblFin_eq_of_walk {u v : ↥(({0, 1} : Set (Fin 8))ᶜ)}
    (w : (erratumClaim1G1.induce ({0, 1} : Set (Fin 8))ᶜ).Walk u v) :
    erratumLblFin u.1 = erratumLblFin v.1 := by
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih =>
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
    exact (erratumLblFin_eq_of_adj a b ha.1 ha.2 hb.1 hb.2 hab).trans ih

private lemma card_erratumClaim1G1_induce_comp :
    Nat.card (erratumClaim1G1.induce ({0, 1} : Set (Fin 8))ᶜ).ConnectedComponent = 4 := by
  let H := erratumClaim1G1.induce ({0, 1} : Set (Fin 8))ᶜ
  let φ : Fin 4 → H.ConnectedComponent := fun i ↦ match i with
    | 0 => H.connectedComponentMk ⟨2, by simp⟩
    | 1 => H.connectedComponentMk ⟨4, by simp⟩
    | 2 => H.connectedComponentMk ⟨6, by simp⟩
    | 3 => H.connectedComponentMk ⟨7, by simp⟩
  let lbl : H.ConnectedComponent → Fin 4 :=
    SimpleGraph.ConnectedComponent.lift (fun x ↦ erratumLblFin x.1)
      (fun _ _ p _ ↦ erratumLblFin_eq_of_walk p)
  have hφ_inj : Function.Injective φ := fun i j heq ↦ by
    have hlbl : lbl (φ i) = lbl (φ j) := congrArg lbl heq
    dsimp only [φ, lbl] at hlbl
    fin_cases i <;> fin_cases j <;>
      simp only [SimpleGraph.ConnectedComponent.lift_mk, erratumLblFin] at hlbl <;>
      first | rfl | exact False.elim (by revert hlbl; decide)
  have h23 : H.Adj ⟨2, by simp⟩ ⟨3, by simp⟩ := by simp [H, erratumClaim1G1_adj]
  have h45 : H.Adj ⟨4, by simp⟩ ⟨5, by simp⟩ := by simp [H, erratumClaim1G1_adj]
  have hφ_surj : Function.Surjective φ := fun c ↦ by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      rcases x with ⟨v, hv⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      fin_cases v
      · exact absurd rfl hv.1
      · exact absurd rfl hv.2
      · exact ⟨0, rfl⟩
      · exact ⟨0, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h23⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h45⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hequiv := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  rw [← Nat.card_congr hequiv, Nat.card_fin]

private lemma erratumClaim1G_adj_eq_zero_of_mem {x y : Fin 8}
    (hx : x ∈ ({1, 6, 7} : Finset (Fin 8))) (hxy : erratumClaim1G.Adj x y) : y = 0 := by
  fin_cases x <;> fin_cases y <;> simp_all [erratumClaim1G_adj]

private lemma erratumClaim1G_matchingNumber_le : erratumClaim1G.matchingNumber ≤ 3 := by
  classical
  refine SimpleGraph.matchingNumber_le_iff.mpr fun j hj ↦ ?_
  rcases SimpleGraph.cliqueUnion_two_isContained_iff.mp hj with ⟨f, g, hf, hg, hfg, hadj⟩
  let T : Finset (Fin 8) := {1, 6, 7}
  let M : Finset (Fin 8) := Finset.univ.image f ∪ Finset.univ.image g
  have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    rintro x hxf hxg
    rcases Finset.mem_image.mp hxf with ⟨i₁, -, rfl⟩
    rcases Finset.mem_image.mp hxg with ⟨i₂, -, heq⟩
    exact hfg i₁ i₂ heq.symm
  have hM_card : M.card = 2 * j := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    omega
  have hzero_pair : ∀ a ∈ T ∩ M, ∃ i : Fin j,
      (f i = a ∧ g i = 0) ∨ (g i = a ∧ f i = 0) := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨haT, haM⟩
    rcases Finset.mem_union.mp haM with haf | hag
    · rcases Finset.mem_image.mp haf with ⟨i, -, rfl⟩
      exact ⟨i, Or.inl ⟨rfl, erratumClaim1G_adj_eq_zero_of_mem haT (hadj i)⟩⟩
    · rcases Finset.mem_image.mp hag with ⟨i, -, rfl⟩
      exact ⟨i, Or.inr ⟨rfl, erratumClaim1G_adj_eq_zero_of_mem haT (hadj i).symm⟩⟩
  have hTM_le : (T ∩ M).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    obtain ⟨i₁, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ := hzero_pair a ha
    · obtain ⟨i₂, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ := hzero_pair b hb
      · rw [hg (h1.trans h2.symm)]
      · exact absurd (h1.trans h2.symm) (hfg i₂ i₁).symm
    · obtain ⟨i₂, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ := hzero_pair b hb
      · exact absurd (h1.trans h2.symm) (hfg i₁ i₂)
      · rw [hf (h1.trans h2.symm)]
  have hT_card : T.card = 3 := by decide
  have hunion := (Finset.card_union_add_card_inter M T).symm
  have hMT_le : (M ∪ T).card ≤ 8 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (M ∪ T)
  rw [Finset.inter_comm] at hunion
  omega

/-- Concrete counterexample disproving the assertion in the saturation step (`paper.tex:208`) that
saturating `S` and each component of `G - S` produces a graph in `\mathcal{G}_{n,k}`:
for `n = 8, k = 2`, `erratumClaim1G ≤ erratumClaim1G1`, `InFamilyG erratumClaim1G 8 2`,
`erratumClaim1G1 - {0, 1}` still has `4` components, yet `¬ InFamilyG erratumClaim1G1 8 2`
because `4 ≤ erratumClaim1G1.matchingNumber`. -/
theorem erratumClaim1_counterexample :
    erratumClaim1G ≤ erratumClaim1G1 ∧
      InFamilyG erratumClaim1G 8 2 ∧
      Nat.card (erratumClaim1G1.induce ({0, 1} : Set (Fin 8))ᶜ).ConnectedComponent = 4 ∧
      ¬ InFamilyG erratumClaim1G1 8 2 := by
  have hle : erratumClaim1G ≤ erratumClaim1G1 := fun u v h ↦ by
    rw [erratumClaim1G_adj] at h
    rw [erratumClaim1G1_adj]
    tauto
  have hind : erratumClaim1G.induce ({0, 1} : Set (Fin 8))ᶜ =
      erratumClaim1G1.induce ({0, 1} : Set (Fin 8))ᶜ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv
    simp [erratumClaim1G_adj, erratumClaim1G1_adj, hu.1, hu.2, hv.1, hv.2]
  have hG_in : InFamilyG erratumClaim1G 8 2 := by
    rw [inFamilyG_iff]
    refine ⟨Fintype.card_fin 8, ?_, ({0, 1} : Finset (Fin 8)), by decide, ?_⟩
    · simpa using erratumClaim1G_matchingNumber_le
    · have hScoe : (({0, 1} : Finset (Fin 8)) : Set (Fin 8)) = ({0, 1} : Set (Fin 8)) := by
        simp
      rw [hScoe, hind, card_erratumClaim1G1_induce_comp]
      decide
  have hG1_not : ¬ InFamilyG erratumClaim1G1 8 2 := by
    intro hG1
    rw [inFamilyG_iff] at hG1
    rcases hG1 with ⟨-, hmatch, -⟩
    have h4 : 4 ≤ erratumClaim1G1.matchingNumber := by
      refine SimpleGraph.le_matchingNumber_iff.mpr
        (SimpleGraph.cliqueUnion_two_isContained_iff.mpr ?_)
      let f : Fin 4 → Fin 8 := ![0, 1, 2, 4]
      let g : Fin 4 → Fin 8 := ![6, 7, 3, 5]
      refine ⟨f, g, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [f]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [g]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [f, g]
      · intro i
        fin_cases i <;> decide
    omega
  exact ⟨hle, hG_in, card_erratumClaim1G1_induce_comp, hG1_not⟩

end ErratumClaim1

/-! ### 2. Sharp Claim 1 Reduction (`paper.tex:204-217`) -/

section Claim1Reduction

private lemma stepA_saturation {n k : ℕ}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (S : Finset V) (hS2 : 2 ≤ S.card)
    (hcomp : S.card + k ≤ Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    ∃ (q : ℕ) (ns : Fin q → ℕ),
      S.card + k ≤ q ∧
      (∀ i, 1 ≤ ns i) ∧
      ∑ i, ns i = n - S.card ∧
      G.adjSpectralRadius ≤ (joinCliqueUnion S.card ns).adjSpectralRadius ∧
      (G.adjSpectralRadius = (joinCliqueUnion S.card ns).adjSpectralRadius ↔
        Nonempty (G ≃g joinCliqueUnion S.card ns)) := by
  classical
  let s := S.card
  let C := (G.induce ((S : Set V)ᶜ)).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite C
  let q := Nat.card C
  have hq_card : Fintype.card C = q := (Nat.card_eq_fintype_card (α := C)).symm
  let eC : C ≃ Fin q := Fintype.equivFinOfCardEq hq_card
  let ns : Fin q → ℕ := fun i ↦
    Fintype.card {v : ↥((S : Set V)ᶜ) //
      (G.induce ((S : Set V)ᶜ)).connectedComponentMk v = eC.symm i}
  have hns_pos : ∀ i, 1 ≤ ns i := fun i ↦ by
    obtain ⟨v, hv⟩ := SimpleGraph.ConnectedComponent.exists.mp ⟨eC.symm i, rfl⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hv.symm⟩⟩
  let eS : S ≃ Fin s := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eFib : ↥((S : Set V)ᶜ) ≃ Σ i : Fin q, {v : ↥((S : Set V)ᶜ) //
      (G.induce ((S : Set V)ᶜ)).connectedComponentMk v = eC.symm i} :=
    { toFun := fun v ↦ ⟨eC ((G.induce ((S : Set V)ᶜ)).connectedComponentMk v),
        ⟨v, by simp⟩⟩
      invFun := fun ⟨_, v⟩ ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨i, ⟨v, hv⟩⟩
        have heq : eC ((G.induce ((S : Set V)ᶜ)).connectedComponentMk v) = i := by
          rw [hv]; simp
        exact Sigma.ext heq (by cases heq; rfl) }
  let eFiber (i : Fin q) : {v : ↥((S : Set V)ᶜ) //
      (G.induce ((S : Set V)ᶜ)).connectedComponentMk v = eC.symm i} ≃ Fin (ns i) :=
    Fintype.equivFin _
  let eComp : ↥((S : Set V)ᶜ) ≃ Σ i : Fin q, Fin (ns i) :=
    eFib.trans (Equiv.sigmaCongrRight eFiber)
  let eSum : V ≃ S ⊕ ↥((S : Set V)ᶜ) :=
    { toFun := fun v ↦ if hv : v ∈ (S : Set V) then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp only [Sum.elim_inl]; by_cases h : v ∈ (S : Set V)
          · simp [h]
          · exact absurd hv h
        · simp only [Sum.elim_inr]; by_cases h : v ∈ (S : Set V)
          · exact absurd h hv
          · simp [h] }
  let eV : V ≃ Fin s ⊕ Σ i : Fin q, Fin (ns i) :=
    eSum.trans (Equiv.sumCongr eS eComp)
  have heV_inl : ∀ {x : V} (hx : x ∈ (S : Set V)), eV x = .inl (eS ⟨x, hx⟩) := fun hx ↦ by
    dsimp only [eV, Equiv.trans_apply, eSum, Equiv.coe_fn_mk, Equiv.sumCongr_apply]
    split_ifs; rfl
  have heV_inr : ∀ {x : V} (hx : x ∉ (S : Set V)), eV x = .inr (eComp ⟨x, hx⟩) := fun hx ↦ by
    dsimp only [eV, Equiv.trans_apply, eSum, Equiv.coe_fn_mk, Equiv.sumCongr_apply]
    split_ifs; rfl
  have hcard_sum : s + ∑ i : Fin q, ns i = n := by
    have h1 := Fintype.card_congr eV
    rw [hcard, card_joinCliqueUnion_verts] at h1
    exact h1.symm
  have hsum : ∑ i : Fin q, ns i = n - s := by omega
  let hhom : G →g joinCliqueUnion s ns :=
    { toFun := eV
      map_rel' := by
        intro u v huv
        have hne : eV u ≠ eV v := eV.injective.ne (G.ne_of_adj huv)
        by_cases hu : u ∈ (S : Set V) <;> by_cases hv : v ∈ (S : Set V)
        · have heu := heV_inl hu
          have hev := heV_inl hv
          rw [heu, hev, joinCliqueUnion_adj_inl]
          intro h; apply hne; rw [heu, hev, h]
        · rw [heV_inl hu, heV_inr hv]; exact joinCliqueUnion_adj_inl_inr _ _
        · rw [heV_inr hu, heV_inl hv]; exact joinCliqueUnion_adj_inr_inl _ _
        · have heu := heV_inr hu
          have hev := heV_inr hv
          have hcomp_eq : (G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨u, hu⟩ =
              (G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ :=
            SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv
          have hfst : (eComp ⟨u, hu⟩).1 = (eComp ⟨v, hv⟩).1 := by
            simp [eComp, eFib, hcomp_eq]
          rw [heu, hev, joinCliqueUnion_adj_inr]
          exact ⟨fun h ↦ hne (by rw [heu, hev, h]), hfst⟩ }
  have hS_ne : (S : Set V).Nonempty := Finset.card_pos.mp (by omega)
  have _ : Nonempty V := ⟨hS_ne.some⟩
  have hconn := connected_joinCliqueUnion (by omega : 1 ≤ s) ns
  refine ⟨q, ns, hcomp, hns_pos, hsum,
    hhom.adjSpectralRadius_le_of_injective (show Function.Injective hhom from eV.injective),
    hconn.adjSpectralRadius_eq_iff_nonempty_iso_of_hom_injective hhom
      (show Function.Injective hhom from eV.injective)⟩

private lemma stepB_merge {s q t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (htq : t ≤ q)
    (ns : Fin q → ℕ) (hns : ∀ i : Fin q, 1 ≤ ns i) :
    ∃ ns' : Fin t → ℕ,
      (∀ i, 1 ≤ ns' i) ∧
      ∑ i : Fin t, ns' i = ∑ j : Fin q, ns j ∧
      (joinCliqueUnion s ns).adjSpectralRadius ≤ (joinCliqueUnion s ns').adjSpectralRadius ∧
      ((joinCliqueUnion s ns).adjSpectralRadius = (joinCliqueUnion s ns').adjSpectralRadius →
        Nonempty (joinCliqueUnion s ns ≃g joinCliqueUnion s ns')) := by
  classical
  let lastIdx : Fin t := ⟨t - 1, by omega⟩
  let tailSum : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ t - 1 ≤ j.1), ns j
  let ns' : Fin t → ℕ := fun i ↦ if h : i.1 < t - 1 then ns ⟨i.1, by omega⟩ else tailSum
  have htail_pos : 1 ≤ tailSum := by
    let j₀ : Fin q := ⟨t - 1, by omega⟩
    have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin q ↦ t - 1 ≤ j.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
      exact le_rfl
    exact (hns j₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  have hns'_pos : ∀ i : Fin t, 1 ≤ ns' i := fun i ↦ by
    dsimp only [ns']
    split_ifs
    · exact hns _
    · exact htail_pos
  let tailType := {u : Σ j : Fin q, Fin (ns j) // t - 1 ≤ u.1.1}
  have htail_card : Fintype.card tailType = tailSum := by
    let eT : tailType ≃ Σ j : {j : Fin q // t - 1 ≤ j.1}, Fin (ns j.1) :=
      { toFun := fun ⟨⟨j, x⟩, hj⟩ ↦ ⟨⟨j, hj⟩, x⟩
        invFun := fun ⟨⟨j, hj⟩, x⟩ ↦ ⟨⟨j, x⟩, hj⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr eT, Fintype.card_sigma]
    have hsub :
        (∑ j : {j : Fin q // t - 1 ≤ j.1}, Fintype.card (Fin (ns j.1))) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ t - 1 ≤ j.1), ns j := by
      simp_rw [Fintype.card_fin]
      exact (Finset.sum_subtype (Finset.univ.filter (fun j : Fin q ↦ t - 1 ≤ j.1))
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun j ↦ ns j)).symm
    exact hsub
  have hns'_last : ns' lastIdx = tailSum := by
    dsimp only [ns', lastIdx]; simp
  let eTail : tailType ≃ Fin (ns' lastIdx) :=
    Fintype.equivFinOfCardEq (htail_card.trans hns'_last.symm)
  let toR : (Σ j : Fin q, Fin (ns j)) → (Σ i : Fin t, Fin (ns' i)) := fun u ↦
    if h : u.1.1 < t - 1 then
      ⟨⟨u.1.1, by omega⟩, u.2.cast (by dsimp only [ns']; simp [h])⟩
    else
      ⟨lastIdx, eTail ⟨u, by omega⟩⟩
  let invR : (Σ i : Fin t, Fin (ns' i)) → (Σ j : Fin q, Fin (ns j)) := fun ⟨i, x⟩ ↦
    if h : i.1 < t - 1 then
      ⟨⟨i.1, by omega⟩, x.cast (by dsimp only [ns']; simp [h])⟩
    else
      have hlast : lastIdx.1 = t - 1 := rfl
      have hi_eq : i = lastIdx := Fin.ext (by have := i.isLt; rw [hlast]; omega)
      (eTail.symm (x.cast (by rw [hi_eq]))).1
  have hleftR : Function.LeftInverse invR toR := by
    rintro ⟨j, x⟩
    dsimp only [toR]
    by_cases hj : j.1 < t - 1
    · simp only [hj, ↓reduceDIte, invR]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · simp only [hj, ↓reduceDIte, invR, lastIdx, lt_self_iff_false, Fin.cast_eq_self,
        eTail.symm_apply_apply]
  have hrightR : Function.RightInverse invR toR := by
    rintro ⟨i, x⟩
    dsimp only [invR]
    by_cases hi : i.1 < t - 1
    · simp only [hi, ↓reduceDIte, toR]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · have hi_lt := i.isLt
      have hlast : lastIdx.1 = t - 1 := rfl
      have hi_eq : i = lastIdx := Fin.ext (by rw [hlast]; omega)
      subst i
      simp only [hi, ↓reduceDIte, toR, Fin.cast_eq_self]
      have hu : t - 1 ≤ (eTail.symm x).1.1.1 := (eTail.symm x).2
      have hnot : ¬ (eTail.symm x).1.1.1 < t - 1 := by omega
      simp only [hnot, ↓reduceDIte, Subtype.coe_eta, eTail.apply_symm_apply]
  let eR : (Σ j : Fin q, Fin (ns j)) ≃ (Σ i : Fin t, Fin (ns' i)) :=
    ⟨toR, invR, hleftR, hrightR⟩
  have hsum : ∑ i : Fin t, ns' i = ∑ j : Fin q, ns j := by
    have hcard := Fintype.card_congr eR
    simpa [Fintype.card_sigma] using hcard.symm
  let eTot : (Fin s ⊕ Σ j : Fin q, Fin (ns j)) ≃ (Fin s ⊕ Σ i : Fin t, Fin (ns' i)) :=
    Equiv.sumCongr (Equiv.refl _) eR
  let g : joinCliqueUnion s ns →g joinCliqueUnion s ns' :=
    { toFun := eTot
      map_rel' := by
        intro u v huv
        rcases u with u | ⟨j₁, x₁⟩ <;> rcases v with v | ⟨j₂, x₂⟩
        · simpa [eTot, joinCliqueUnion_adj_inl] using huv
        · simp [eTot]
        · simp [eTot]
        · simp only [joinCliqueUnion_adj_inr] at huv
          rcases huv with ⟨hne, hj⟩
          subst hj
          have hfst : (eR ⟨j₁, x₁⟩).1 = (eR ⟨j₁, x₂⟩).1 := by
            dsimp only [eR, Equiv.coe_fn_mk, toR]
            by_cases h1 : j₁.1 < t - 1 <;> simp [h1]
          simpa [eTot, joinCliqueUnion_adj_inr] using ⟨fun h ↦ hne (by cases h; rfl), hfst⟩ }
  have hconn' := connected_joinCliqueUnion hs ns'
  have _ : Nonempty (Fin s ⊕ Σ j : Fin q, Fin (ns j)) := ⟨.inl ⟨0, hs⟩⟩
  refine ⟨ns', hns'_pos, hsum,
    g.adjSpectralRadius_le_of_injective (show Function.Injective g from eTot.injective), ?_⟩
  intro heq
  rcases eq_or_lt_of_le htq with rfl | hlt
  · exact (hconn'.adjSpectralRadius_eq_iff_nonempty_iso_of_hom_injective g
      (show Function.Injective g from eTot.injective)).mp heq
  · have hnot : ¬ (Function.Bijective g ∧
        ∀ u v, (joinCliqueUnion s ns).Adj u v ↔ (joinCliqueUnion s ns').Adj (g u) (g v)) := by
      rintro ⟨-, hadj_iff⟩
      let u0 : Fin s ⊕ Σ j : Fin q, Fin (ns j) := .inr ⟨⟨t - 1, by omega⟩, ⟨0, hns _⟩⟩
      let v0 : Fin s ⊕ Σ j : Fin q, Fin (ns j) := .inr ⟨⟨t, by omega⟩, ⟨0, hns _⟩⟩
      have hne_uv : u0 ≠ v0 := by
        intro h
        have hv1 := congrArg (fun z : Fin s ⊕ Σ j : Fin q, Fin (ns j) ↦ match z with
          | .inl _ => 0 | .inr w => w.1.1) h
        dsimp only [u0, v0] at hv1
        omega
      have hnadj : ¬ (joinCliqueUnion s ns).Adj u0 v0 := by
        simp only [u0, v0, joinCliqueUnion_adj_inr, ne_eq, not_and]
        intro _ h1; have hval := congrArg Fin.val h1; dsimp only at hval; omega
      have hadj' : (joinCliqueUnion s ns').Adj (g u0) (g v0) := by
        have hne' : eR ⟨⟨t - 1, by omega⟩, ⟨0, hns _⟩⟩ ≠
            eR ⟨⟨t, by omega⟩, ⟨0, hns _⟩⟩ := by
          intro h
          apply hne_uv
          exact congrArg Sum.inr (eR.injective h)
        have h1 : ¬ ((t - 1 : ℕ) < t - 1) := by omega
        have h2 : ¬ (t < t - 1) := by omega
        change (joinCliqueUnion s ns').Adj (.inr (eR _)) (.inr (eR _))
        rw [joinCliqueUnion_adj_inr]
        refine ⟨hne', ?_⟩
        dsimp only [eR, Equiv.coe_fn_mk, toR]
        simp only [h1, h2, ↓reduceDIte]
      exact hnadj ((hadj_iff u0 v0).mpr hadj')
    have hlt_rho := hconn'.adjSpectralRadius_lt_of_hom_injective_of_not_iso g
      (show Function.Injective g from eTot.injective) hnot
    exact absurd heq hlt_rho.ne

private def joinCliqueUnionIsoReindex {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (s : ℕ) (ns : ι₂ → ℕ) :
    joinCliqueUnion s (ns ∘ e) ≃g joinCliqueUnion s ns :=
  let eR : (Σ i : ι₁, Fin (ns (e i))) ≃ (Σ j : ι₂, Fin (ns j)) :=
    { toFun := fun ⟨i, x⟩ ↦ ⟨e i, x⟩
      invFun := fun ⟨j, x⟩ ↦ ⟨e.symm j, x.cast (by simp)⟩
      left_inv := fun ⟨i, x⟩ ↦
        Sigma.ext (e.symm_apply_apply i) ((Fin.heq_ext_iff (by simp)).mpr rfl)
      right_inv := fun ⟨j, x⟩ ↦
        Sigma.ext (e.apply_symm_apply j) ((Fin.heq_ext_iff (by simp)).mpr rfl) }
  { toEquiv := Equiv.sumCongr (Equiv.refl (Fin s)) eR
    map_rel_iff' := by
      rintro (u | ⟨i₁, x₁⟩) (v | ⟨i₂, x₂⟩)
      · simp
      · simp
      · simp
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, joinCliqueUnion_adj_inr, ne_eq]
        constructor
        · rintro ⟨hne, heq⟩
          exact ⟨fun h ↦ hne (congrArg eR h), e.injective heq⟩
        · rintro ⟨hne, heq⟩
          exact ⟨fun h ↦ hne (eR.injective h), congrArg e heq⟩ }

private lemma joinCliqueUnion_transferEdges_iso {s t : ℕ} (ns : Fin t → ℕ)
    {i₀ j₀ : Fin t} (hij : j₀ ≠ i₀) (hj₀ : 2 ≤ ns j₀) :
    let emb : ∀ i : Fin t, Fin (ns i) ↪ Fin s ⊕ Σ r : Fin t, Fin (ns r) := fun i ↦
      ⟨fun a ↦ .inr ⟨i, a⟩, fun _ _ h ↦ by
        injection h with h'; exact eq_of_heq (Sigma.mk.inj_iff.mp h').2⟩
    let v : Fin s ⊕ Σ r : Fin t, Fin (ns r) := .inr ⟨j₀, ⟨0, by omega⟩⟩
    let U : Finset (Fin s ⊕ Σ r : Fin t, Fin (ns r)) :=
      (Finset.univ.erase ⟨0, by omega⟩).map (emb j₀)
    let W : Finset (Fin s ⊕ Σ r : Fin t, Fin (ns r)) := Finset.univ.map (emb i₀)
    let ns' : Fin t → ℕ :=
      fun i ↦ if i = i₀ then ns i₀ + 1 else if i = j₀ then ns j₀ - 1 else ns i
    Nonempty ((joinCliqueUnion s ns).transferEdges v (U : Set _) (W : Set _) ≃g
      joinCliqueUnion s ns') := by
  intro emb v U W ns'
  let p₀ : Σ r : Fin t, Fin (ns r) := ⟨j₀, ⟨0, by omega⟩⟩
  let toR : (Σ r : Fin t, Fin (ns r)) → (Σ r : Fin t, Fin (ns' r)) := fun ⟨i, a⟩ ↦
    if hi : i = i₀ then
      ⟨i₀, ⟨a.1, by
        have ha := a.isLt; have hns_eq := congrArg ns hi
        simp only [ns', ↓reduceIte]; omega⟩⟩
    else if hj : i = j₀ then
      if ha : a.1 = 0 then
        ⟨i₀, ⟨ns i₀, by simp only [ns', ↓reduceIte]; omega⟩⟩
      else
        ⟨j₀, ⟨a.1 - 1, by
          have ha' := a.isLt; have hns_eq := congrArg ns hj
          simp only [ns', hij, ↓reduceIte]; omega⟩⟩
    else
      ⟨i, a.cast (by dsimp only [ns']; simp [hi, hj])⟩
  let invR : (Σ r : Fin t, Fin (ns' r)) → (Σ r : Fin t, Fin (ns r)) := fun ⟨i, b⟩ ↦
    if hi : i = i₀ then
      if hb : b.1 < ns i₀ then ⟨i₀, ⟨b.1, by omega⟩⟩ else ⟨j₀, ⟨0, by omega⟩⟩
    else if hj : i = j₀ then
      ⟨j₀, ⟨b.1 + 1, by
        have hlt := b.isLt; simp only [ns', hj, hij, ↓reduceIte] at hlt; omega⟩⟩
    else
      ⟨i, b.cast (by dsimp only [ns']; simp [hi, hj])⟩
  have hleftR : Function.LeftInverse invR toR := by
    rintro ⟨i, a⟩
    dsimp only [toR]
    by_cases hi : i = i₀
    · subst i
      simp only [↓reduceDIte, invR, a.isLt]
    · by_cases hj : i = j₀
      · subst i
        by_cases ha : a.1 = 0
        · simp only [hi, ↓reduceDIte, ha, invR, lt_self_iff_false]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext ha.symm))
        · simp only [hi, ↓reduceDIte, ha, invR]
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          dsimp only
          omega
      · simp only [hi, hj, ↓reduceDIte, invR]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  have hrightR : Function.RightInverse invR toR := by
    rintro ⟨i, b⟩
    dsimp only [invR]
    by_cases hi : i = i₀
    · subst i
      have hblt : b.1 < ns i₀ + 1 := by simpa [ns'] using b.isLt
      by_cases hb : b.1 < ns i₀
      · simp only [↓reduceDIte, hb, toR]
      · simp only [↓reduceDIte, hb, toR, hij]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp only
        omega
    · by_cases hj : i = j₀
      · subst i
        simp only [hi, ↓reduceDIte, toR, Nat.add_one_ne_zero b.1]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp only
        omega
      · simp only [hi, hj, ↓reduceDIte, toR]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  let eR : (Σ r : Fin t, Fin (ns r)) ≃ (Σ r : Fin t, Fin (ns' r)) :=
    ⟨toR, invR, hleftR, hrightR⟩
  let fib : (Σ r : Fin t, Fin (ns r)) → Fin t := fun ⟨i, a⟩ ↦
    if i = j₀ ∧ a.1 = 0 then i₀ else i
  have hfib : ∀ p : Σ r : Fin t, Fin (ns r), (eR p).1 = fib p := fun ⟨i, a⟩ ↦ by
    dsimp only [eR, Equiv.coe_fn_mk, toR, fib]
    by_cases hi : i = i₀
    · subst i; simp [hij.symm]
    · by_cases hj : i = j₀
      · subst i; by_cases ha : a.1 = 0 <;> simp [hi, ha]
      · simp [hi, hj]
  have hp₀_iff : ∀ p : Σ r : Fin t, Fin (ns r), p = p₀ ↔ p.1 = j₀ ∧ p.2.1 = 0 := by
    rintro ⟨i, a⟩
    simp only [p₀, Sigma.mk.inj_iff]
    constructor
    · rintro ⟨rfl, ha⟩; exact ⟨rfl, by simp [eq_of_heq ha]⟩
    · rintro ⟨rfl, ha⟩; exact ⟨rfl, heq_of_eq (Fin.ext ha)⟩
  have hmemU : ∀ p : Σ r : Fin t, Fin (ns r),
      (.inr p : Fin s ⊕ Σ r : Fin t, Fin (ns r)) ∈ (U : Set _) ↔ p.1 = j₀ ∧ p ≠ p₀ := by
    intro p
    rw [Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, hpa⟩
      have hpa' : ⟨j₀, a⟩ = p := Sum.inr.inj hpa
      rw [← hpa']
      refine ⟨rfl, fun heq ↦ ?_⟩
      exact (Finset.mem_erase.mp ha).1 (Fin.ext ((hp₀_iff ⟨j₀, a⟩).mp heq).2)
    · rintro ⟨hp1, hne⟩
      rcases p with ⟨i, a⟩; dsimp only at hp1; subst i
      refine ⟨a, Finset.mem_erase.mpr ⟨fun ha0 ↦ ?_, Finset.mem_univ _⟩, rfl⟩
      exact hne ((hp₀_iff ⟨j₀, a⟩).mpr ⟨rfl, congrArg Fin.val ha0⟩)
  have hmemW : ∀ p : Σ r : Fin t, Fin (ns r),
      (.inr p : Fin s ⊕ Σ r : Fin t, Fin (ns r)) ∈ (W : Set _) ↔ p.1 = i₀ := by
    intro p
    rw [Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro ⟨a, -, hpa⟩
      exact congrArg Sigma.fst (Sum.inr.inj hpa).symm
    · intro hp1
      rcases p with ⟨i, a⟩; dsimp only at hp1; subst i
      exact ⟨a, Finset.mem_univ _, rfl⟩
  have hinl_not_U : ∀ u : Fin s,
      (.inl u : Fin s ⊕ Σ r : Fin t, Fin (ns r)) ∉ (U : Set _) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_map] at hu
    rcases hu with ⟨_, _, h⟩; cases h
  refine ⟨{
    toEquiv := Equiv.sumCongr (Equiv.refl (Fin s)) eR
    map_rel_iff' := ?_ }⟩
  rintro (u | p₁) (w | p₂)
  · simp [transferEdges_adj, v]
  · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
      joinCliqueUnion_adj_inl_inr, true_iff, transferEdges_adj, true_and, v]
    refine Or.inl ?_
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · cases h
    · exact hinl_not_U u h
  · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr, Sum.map_inl,
      joinCliqueUnion_adj_inr_inl, true_iff, transferEdges_adj, true_and, v]
    refine Or.inl ?_
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hinl_not_U w h
    · cases h
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, joinCliqueUnion_adj_inr, hfib]
    have hne_iff : eR p₁ ≠ eR p₂ ↔ p₁ ≠ p₂ := eR.injective.ne_iff
    rw [hne_iff]
    by_cases h1 : p₁ = p₀ <;> by_cases h2 : p₂ = p₀
    · subst p₁; subst p₂; simp
    · subst p₁
      have hfib1 : fib p₀ = i₀ := by simp [fib, p₀]
      have hfib2 : fib p₂ = p₂.1 := by
        rcases p₂ with ⟨i, a⟩; dsimp only [fib]
        split_ifs with h
        · exact False.elim (h2 ((hp₀_iff ⟨i, a⟩).mpr h))
        · rfl
      rw [hfib1, hfib2]
      have hne12 : p₀ ≠ p₂ := Ne.symm h2
      have hne_v : (.inr p₂ : Fin s ⊕ Σ r : Fin t, Fin (ns r)) ≠ v :=
        fun h ↦ h2 (Sum.inr.inj h)
      rw [transferEdges_adj, joinCliqueUnion_adj_inr, hmemU, hmemW]
      constructor
      · rintro ⟨-, hp2i⟩
        exact Or.inr (Or.inl ⟨rfl, hp2i.symm, hne_v⟩)
      · rintro (⟨⟨-, hp2j⟩, hnot⟩ | ⟨-, hp2i, -⟩ | ⟨h2v, -⟩)
        · exact absurd (Or.inl ⟨rfl, ⟨hp2j.symm, h2⟩⟩) hnot
        · exact ⟨hne12, hp2i.symm⟩
        · exact absurd h2v hne_v
    · subst p₂
      have hfib1 : fib p₁ = p₁.1 := by
        rcases p₁ with ⟨i, a⟩; dsimp only [fib]
        split_ifs with h
        · exact False.elim (h1 ((hp₀_iff ⟨i, a⟩).mpr h))
        · rfl
      have hfib2 : fib p₀ = i₀ := by simp [fib, p₀]
      rw [hfib1, hfib2]
      have hne_v : (.inr p₁ : Fin s ⊕ Σ r : Fin t, Fin (ns r)) ≠ v :=
        fun h ↦ h1 (Sum.inr.inj h)
      simp only [transferEdges_adj, joinCliqueUnion_adj_inr, hmemU, hmemW]
      constructor
      · rintro ⟨-, hp1i⟩
        exact Or.inr (Or.inr ⟨rfl, hp1i, hne_v⟩)
      · rintro (⟨⟨-, hp1j⟩, hnot⟩ | ⟨h1v, -⟩ | ⟨-, hp1i, -⟩)
        · exact absurd (Or.inr ⟨rfl, ⟨hp1j, h1⟩⟩) hnot
        · exact absurd h1v hne_v
        · exact ⟨h1, hp1i⟩
    · have hfib1 : fib p₁ = p₁.1 := by
        rcases p₁ with ⟨i, a⟩; dsimp only [fib]
        split_ifs with h
        · exact False.elim (h1 ((hp₀_iff ⟨i, a⟩).mpr h))
        · rfl
      have hfib2 : fib p₂ = p₂.1 := by
        rcases p₂ with ⟨i, a⟩; dsimp only [fib]
        split_ifs with h
        · exact False.elim (h2 ((hp₀_iff ⟨i, a⟩).mpr h))
        · rfl
      rw [hfib1, hfib2]
      have h1v : (.inr p₁ : Fin s ⊕ Σ r : Fin t, Fin (ns r)) ≠ v :=
        fun h ↦ h1 (Sum.inr.inj h)
      have h2v : (.inr p₂ : Fin s ⊕ Σ r : Fin t, Fin (ns r)) ≠ v :=
        fun h ↦ h2 (Sum.inr.inj h)
      rw [transferEdges_adj_of_ne (joinCliqueUnion s ns) (U : Set _) (W : Set _) h1v h2v,
        joinCliqueUnion_adj_inr]

private lemma stepC_transfer_aux {n k s : ℕ} (hs : 2 ≤ s) :
    ∀ (m : ℕ) (ns : Fin (s + k) → ℕ),
      (∀ i, 1 ≤ ns i) →
      ∑ i, ns i = n - s →
      (n - s) - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ ns = m →
      (joinCliqueUnion s ns).adjSpectralRadius ≤ (HbGraph n k s).adjSpectralRadius ∧
        ((joinCliqueUnion s ns).adjSpectralRadius = (HbGraph n k s).adjSpectralRadius ↔
          Nonempty (joinCliqueUnion s ns ≃g HbGraph n k s)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ns hns hsum hm
    have hne_fin : (Finset.univ : Finset (Fin (s + k))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne_fin ns
    have h2sk : 2 * s + k ≤ n := by
      have hle : s + k ≤ ∑ i : Fin (s + k), ns i := by
        calc s + k = ∑ _ : Fin (s + k), 1 := by simp
          _ ≤ ∑ i : Fin (s + k), ns i := Finset.sum_le_sum fun i _ ↦ hns i
      omega
    by_cases hbase : ∀ j : Fin (s + k), j ≠ i₀ → ns j = 1
    · have hi₀_eq : ns i₀ = n - k - 2 * s + 1 := by
        have hsplit := (Finset.add_sum_erase Finset.univ ns (Finset.mem_univ i₀)).symm
        have herase : ∑ j ∈ Finset.univ.erase i₀, ns j = s + k - 1 := by
          calc ∑ j ∈ Finset.univ.erase i₀, ns j
              = ∑ _ ∈ Finset.univ.erase i₀, 1 :=
                Finset.sum_congr rfl fun j hj ↦ hbase j (Finset.mem_erase.mp hj).1
            _ = s + k - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        rw [herase] at hsplit
        omega
      let t' := k + s - 1
      have ht' : t' + 1 = s + k := by omega
      let σ : Fin (t' + 1) ≃ Fin (s + k) :=
        (finCongr ht').trans (Equiv.swap ⟨0, by omega⟩ i₀)
      have hσ0 : σ 0 = i₀ := by
        have h0cast : finCongr ht' 0 = ⟨0, by omega⟩ := Fin.ext rfl
        dsimp only [σ]
        rw [Equiv.trans_apply, h0cast, Equiv.swap_apply_left]
      have h0 : (ns ∘ σ) 0 = n - k - 2 * s + 1 := by
        simpa [hσ0] using hi₀_eq
      have hrest : ∀ j : Fin t', (ns ∘ σ) j.succ = 1 := fun j ↦ by
        refine hbase (σ j.succ) fun h ↦ ?_
        have hinj : j.succ = 0 := σ.injective (h.trans hσ0.symm)
        exact Fin.succ_ne_zero j hinj
      let e₁ : joinCliqueUnion s ns ≃g joinCliqueUnion s (ns ∘ σ) :=
        (joinCliqueUnionIsoReindex σ s ns).symm
      let e₂ : joinCliqueUnion s (ns ∘ σ) ≃g
          extremalJoinClique s (n - k - 2 * s + 1) t' 1 :=
        joinCliqueUnionIsoExtremalJoinClique h0 hrest
      let e₃ : extremalJoinClique s (n - k - 2 * s + 1) t' 1 ≃g HbGraph n k s :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := fun {a b} ↦ by rw [HbGraph_def]; rfl }
      let e : joinCliqueUnion s ns ≃g HbGraph n k s := e₁.trans (e₂.trans e₃)
      exact ⟨le_of_eq e.adjSpectralRadius_eq, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ e.adjSpectralRadius_eq⟩⟩
    · push Not at hbase
      obtain ⟨j₀, hij, hj₀_ne⟩ := hbase
      have hj₀ : 2 ≤ ns j₀ := by have := hns j₀; omega
      have hj₀_le : ns j₀ ≤ ns i₀ := by
        rw [← hi₀]
        exact Finset.le_sup' ns (Finset.mem_univ j₀)
      let G' := joinCliqueUnion s ns
      have hG'_conn : G'.Connected := connected_joinCliqueUnion (by omega) ns
      obtain ⟨x, hx_pos, -, hx_eig⟩ := hG'_conn.exists_pos_unit_eigenvector_adjSpectralRadius
      let ρ := G'.adjSpectralRadius
      let X : Fin (s + k) → ℝ := fun i ↦ ∑ a : Fin (ns i), x (.inr ⟨i, a⟩)
      let X_S : ℝ := ∑ u : Fin s, x (.inl u)
      have hX_pos : ∀ i, 0 < X i := fun i ↦
        lt_of_lt_of_le (hx_pos (.inr ⟨i, ⟨0, hns i⟩⟩))
          (Finset.single_le_sum (fun a _ ↦ (hx_pos (.inr ⟨i, a⟩)).le)
            (Finset.mem_univ (⟨0, hns i⟩ : Fin (ns i))))
      have hXS_pos : 0 < X_S :=
        lt_of_lt_of_le (hx_pos (.inl ⟨0, by omega⟩))
          (Finset.single_le_sum (fun u _ ↦ (hx_pos (.inl u)).le)
            (Finset.mem_univ (⟨0, by omega⟩ : Fin s)))
      have hrow : ∀ (i : Fin (s + k)) (a : Fin (ns i)),
          ρ * x (.inr ⟨i, a⟩) = X_S + X i - x (.inr ⟨i, a⟩) := by
        intro i a
        have he := congrFun hx_eig (.inr ⟨i, a⟩)
        simp only [Pi.smul_apply, smul_eq_mul] at he
        rw [← he, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
        have hleft : ∑ u : Fin s, G'.adjMatrix ℝ (.inr ⟨i, a⟩) (.inl u) * x (.inl u) = X_S := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [G', adjMatrix_apply]
        have hright_ne : ∀ j : Fin (s + k), j ≠ i →
            ∑ b : Fin (ns j),
                G'.adjMatrix ℝ (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) * x (.inr ⟨j, b⟩) = 0 := by
          intro j hj
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hnadj : ¬ G'.Adj (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) := by simp [G', hj.symm]
          simp [adjMatrix_apply, hnadj]
        have hright_i :
            ∑ b : Fin (ns i), G'.adjMatrix ℝ (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) * x (.inr ⟨i, b⟩) =
              X i - x (.inr ⟨i, a⟩) := by
          have hsplit : X i = x (.inr ⟨i, a⟩) +
              ∑ b ∈ Finset.univ.erase a, x (.inr ⟨i, b⟩) :=
            (Finset.add_sum_erase Finset.univ (fun b ↦ x (.inr ⟨i, b⟩)) (Finset.mem_univ a)).symm
          have hsplit2 :
              ∑ b : Fin (ns i), G'.adjMatrix ℝ (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) * x (.inr ⟨i, b⟩) =
                G'.adjMatrix ℝ (.inr ⟨i, a⟩) (.inr ⟨i, a⟩) * x (.inr ⟨i, a⟩) +
                  ∑ b ∈ Finset.univ.erase a,
                    G'.adjMatrix ℝ (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) * x (.inr ⟨i, b⟩) :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)).symm
          rw [hsplit2, adjMatrix_apply]
          simp only [G'.loopless.irrefl _, ↓reduceIte, zero_mul, zero_add]
          have herase :
              ∑ b ∈ Finset.univ.erase a,
                  G'.adjMatrix ℝ (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) * x (.inr ⟨i, b⟩) =
                ∑ b ∈ Finset.univ.erase a, x (.inr ⟨i, b⟩) := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
            have hadj : G'.Adj (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) := by simp [G', hne]
            simp [adjMatrix_apply, hadj]
          rw [herase]; linarith
        have hsum_j :
            ∑ j : Fin (s + k),
                ∑ b : Fin (ns j),
                  G'.adjMatrix ℝ (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) * x (.inr ⟨j, b⟩) =
              X i - x (.inr ⟨i, a⟩) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            Finset.sum_eq_zero (fun j hj ↦ hright_ne j (Finset.mem_erase.mp hj).1),
            add_zero, hright_i]
        rw [hleft, hsum_j]
        ring
      have heq_X : ∀ i : Fin (s + k), (ρ + 1 - (ns i : ℝ)) * X i = (ns i : ℝ) * X_S := by
        intro i
        have hsum_a : ∑ a : Fin (ns i), ρ * x (.inr ⟨i, a⟩) =
            ∑ a : Fin (ns i), (X_S + X i - x (.inr ⟨i, a⟩)) :=
          Finset.sum_congr rfl fun a _ ↦ hrow i a
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_a
        change ρ * X i = (ns i : ℝ) * X_S + (ns i : ℝ) * X i - X i at hsum_a
        linarith
      have hden_pos : ∀ i : Fin (s + k), 0 < ρ + 1 - (ns i : ℝ) := fun i ↦ by
        have hni_pos : (0 : ℝ) < (ns i : ℝ) := Nat.cast_pos.mpr (hns i)
        have hprod_pos : 0 < (ρ + 1 - (ns i : ℝ)) * X i := by
          rw [heq_X i]; exact mul_pos hni_pos hXS_pos
        exact pos_of_mul_pos_left hprod_pos (hX_pos i).le
      have hX_le : X j₀ ≤ X i₀ := by
        have h1 := heq_X i₀
        have h2 := heq_X j₀
        have hd1 := hden_pos i₀
        have hd2 := hden_pos j₀
        have hcast_le : (ns j₀ : ℝ) ≤ (ns i₀ : ℝ) := Nat.cast_le.mpr hj₀_le
        have hρ_nn : 0 ≤ ρ := G'.adjSpectralRadius_nonneg
        have hid : (X i₀ - X j₀) * ((ρ + 1 - (ns i₀ : ℝ)) * (ρ + 1 - (ns j₀ : ℝ))) =
            X_S * ((ns i₀ : ℝ) - (ns j₀ : ℝ)) * (ρ + 1) := by
          linear_combination (ρ + 1 - (ns j₀ : ℝ)) * h1 - (ρ + 1 - (ns i₀ : ℝ)) * h2
        have hrhs_nn : 0 ≤ X_S * ((ns i₀ : ℝ) - (ns j₀ : ℝ)) * (ρ + 1) :=
          mul_nonneg (mul_nonneg hXS_pos.le (sub_nonneg.mpr hcast_le)) (by linarith)
        rw [← hid] at hrhs_nn
        have hsub_nn : 0 ≤ X i₀ - X j₀ :=
          nonneg_of_mul_nonneg_left hrhs_nn (mul_pos hd1 hd2)
        linarith
      classical
      let emb : ∀ i : Fin (s + k),
          Fin (ns i) ↪ Fin s ⊕ Σ r : Fin (s + k), Fin (ns r) := fun i ↦
        ⟨fun a ↦ .inr ⟨i, a⟩, fun _ _ h ↦ by
          injection h with h'; exact eq_of_heq (Sigma.mk.inj_iff.mp h').2⟩
      let v : Fin s ⊕ Σ r : Fin (s + k), Fin (ns r) := .inr ⟨j₀, ⟨0, by omega⟩⟩
      let U : Finset (Fin s ⊕ Σ r : Fin (s + k), Fin (ns r)) :=
        (Finset.univ.erase ⟨0, by omega⟩).map (emb j₀)
      let W : Finset (Fin s ⊕ Σ r : Fin (s + k), Fin (ns r)) := Finset.univ.map (emb i₀)
      have hvW : v ∉ W := by
        dsimp only [W]
        rw [Finset.mem_map]
        rintro ⟨a, -, ha⟩
        exact hij (congrArg Sigma.fst (Sum.inr.inj ha)).symm
      have hno : ∀ w ∈ W, ¬ G'.Adj v w := by
        intro w hw
        dsimp only [W] at hw
        rw [Finset.mem_map] at hw
        rcases hw with ⟨a, -, rfl⟩
        change ¬ (joinCliqueUnion s ns).Adj (.inr ⟨j₀, ⟨0, by omega⟩⟩) (.inr ⟨i₀, a⟩)
        rw [joinCliqueUnion_adj_inr]
        exact fun ⟨_, h⟩ ↦ hij h
      have hW_ne : W.Nonempty :=
        ⟨emb i₀ ⟨0, hns i₀⟩, Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      have hsum_UW : ∑ u ∈ U, x u ≤ ∑ w ∈ W, x w := by
        have hW_eq : ∑ w ∈ W, x w = X i₀ := by
          dsimp only [W]; rw [Finset.sum_map]; rfl
        have hU_eq : ∑ u ∈ U, x u = ∑ a ∈ Finset.univ.erase ⟨0, by omega⟩, x (.inr ⟨j₀, a⟩) := by
          dsimp only [U]; rw [Finset.sum_map]; rfl
        have hsplit : x v + ∑ u ∈ U, x u = X j₀ := by
          rw [hU_eq]
          exact Finset.add_sum_erase Finset.univ (fun a ↦ x (.inr ⟨j₀, a⟩)) (Finset.mem_univ _)
        linarith [hx_pos v]
      have hlt_tr : G'.adjSpectralRadius <
          (G'.transferEdges v (U : Set _) (W : Set _)).adjSpectralRadius :=
        SimpleGraph.adjSpectralRadius_lt_transferEdges hx_pos hx_eig hvW hno hW_ne hsum_UW
      let ns' : Fin (s + k) → ℕ :=
        fun i ↦ if i = i₀ then ns i₀ + 1 else if i = j₀ then ns j₀ - 1 else ns i
      obtain ⟨eTrans⟩ := joinCliqueUnion_transferEdges_iso (s := s) ns hij hj₀
      have hns'_pos : ∀ i, 1 ≤ ns' i := fun i ↦ by
        dsimp only [ns']
        split_ifs with h1 h2
        · omega
        · omega
        · exact hns i
      have hsum' : ∑ i : Fin (s + k), ns' i = n - s := by
        have hs1 := (Finset.add_sum_erase Finset.univ ns (Finset.mem_univ i₀)).symm
        have hs2 := (Finset.add_sum_erase (Finset.univ.erase i₀) ns
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)).symm
        have hs1' := (Finset.add_sum_erase Finset.univ ns' (Finset.mem_univ i₀)).symm
        have hs2' := (Finset.add_sum_erase (Finset.univ.erase i₀) ns'
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)).symm
        have hrest_eq : ∑ i ∈ (Finset.univ.erase i₀).erase j₀, ns' i =
            ∑ i ∈ (Finset.univ.erase i₀).erase j₀, ns i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne_j : i ≠ j₀ := (Finset.mem_erase.mp hi).1
          have hne_i : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [ns', hne_i, hne_j]
        have hi₀' : ns' i₀ = ns i₀ + 1 := by simp [ns']
        have hj₀' : ns' j₀ = ns j₀ - 1 := by simp [ns', hij]
        omega
      let M' := Finset.univ.sup' hne_fin ns'
      have hM'_ge : ns i₀ + 1 ≤ M' := by
        have h1 : ns' i₀ = ns i₀ + 1 := by simp [ns']
        rw [← h1]
        exact Finset.le_sup' ns' (Finset.mem_univ i₀)
      have hM_le : ns i₀ ≤ n - s := by
        rw [← hsum]
        exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have hM'_le : M' ≤ n - s := by
        obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' hne_fin ns'
        dsimp only [M']
        rw [hi₁, ← hsum']
        exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₁)
      have hm_lt : (n - s) - M' < m := by
        have hM_eq : Finset.univ.sup' hne_fin ns = ns i₀ := hi₀
        omega
      have hIH := (ih ((n - s) - M') hm_lt ns' hns'_pos hsum' rfl).1
      have hlt_hb : G'.adjSpectralRadius < (HbGraph n k s).adjSpectralRadius :=
        lt_of_lt_of_le (eTrans.adjSpectralRadius_eq ▸ hlt_tr) hIH
      exact ⟨hlt_hb.le, ⟨fun heq ↦ absurd heq hlt_hb.ne,
        fun ⟨e⟩ ↦ absurd e.adjSpectralRadius_eq hlt_hb.ne⟩⟩

/-- **Sharp component-reduction bound (`paper.tex:204-217`)**: if `G` is a finite simple graph of
order `n` admitting a vertex subset `S` with `2 ≤ S.card` and
`S.card + k ≤ Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent`, then
`G.adjSpectralRadius ≤ (HbGraph n k S.card).adjSpectralRadius`, with equality if and only if
`Nonempty (G ≃g HbGraph n k S.card)`. -/
theorem claim1_reduction {n k : ℕ}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (S : Finset V) (hS2 : 2 ≤ S.card)
    (hcomp : S.card + k ≤ Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    G.adjSpectralRadius ≤ (HbGraph n k S.card).adjSpectralRadius ∧
      (G.adjSpectralRadius = (HbGraph n k S.card).adjSpectralRadius ↔
        Nonempty (G ≃g HbGraph n k S.card)) := by
  obtain ⟨q, ns, hq_ge, hns_pos, hsum, hleA, hiffA⟩ :=
    stepA_saturation hcard S hS2 hcomp
  obtain ⟨ns', hns'_pos, hsum', hleB, himpB⟩ :=
    stepB_merge (by omega : 1 ≤ S.card) (by omega : 1 ≤ S.card + k) hq_ge ns hns_pos
  have hsum'' : ∑ i : Fin (S.card + k), ns' i = n - S.card := hsum'.trans hsum
  obtain ⟨hleC, hiffC⟩ := stepC_transfer_aux hS2 _ ns' hns'_pos hsum'' rfl
  refine ⟨hleA.trans (hleB.trans hleC), ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq⟩⟩
  have hAB : G.adjSpectralRadius = (joinCliqueUnion S.card ns).adjSpectralRadius := by linarith
  have hBC : (joinCliqueUnion S.card ns).adjSpectralRadius =
      (joinCliqueUnion S.card ns').adjSpectralRadius := by linarith
  have hCH : (joinCliqueUnion S.card ns').adjSpectralRadius =
      (HbGraph n k S.card).adjSpectralRadius := by linarith
  obtain ⟨eA⟩ := hiffA.mp hAB
  obtain ⟨eB⟩ := himpB hBC
  obtain ⟨eC⟩ := hiffC.mp hCH
  exact ⟨eA.trans (eB.trans eC)⟩

end Claim1Reduction

end Papers.arxiv_2606_06157
