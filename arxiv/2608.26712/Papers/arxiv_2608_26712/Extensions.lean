/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26712.Defs
public import Papers.arxiv_2608_26712.MainResults
public import Papers.arxiv_2608_26712.SpectralCalculations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extensions and Stability Results for arXiv:2608.26712

This module proves the Section 2 extension theorems, spectral-level characterization, finite
stability gap corollary, and non-vacuity / extremal witnesses for Guo, Pan, Li, and Chen,
*Signless Laplacian spectral conditions for rainbow matchings in a collection of bipartite graphs*
(`arXiv:2608.26712`, v2), using standard Lean axioms:

- Theorem 2.2 (`theorem_2_2`, `Thm-high-members`, `Main.tex:162-165`): extension of Theorem 2.1
  to collections of `m ≥ t` bipartite graphs where at least `t` members satisfy
  `q(G_i) ≥ b + t - 1`.
- Theorem 2.3 (`theorem_2_3`, `thm-quant`, `Main.tex:170-173`): lower bound
  `ν_r(G) ≥ T - 1` and equality characterization in terms of the spectral level
  `T = maxSpectralLevel G a b`.
- Corollary 2.2 (`corollary_2_2`, `cor-finite-gap`, `Main.tex:183-186`): finite extremal gap for
  `d_△(G, C_t) < ε` when `ν_r(G) < t` and `q_t^↓(G) ≥ b + t - 1 - Δ`.
- Unconditional non-vacuity and extremal tightness witnesses (`theorem_2_2_nonvacuous`,
  `theorem_2_2_extremal_witness`, `theorem_2_3_nonvacuous_one`, `theorem_2_3_extremal_witness`,
  `corollary_2_2_nonvacuous`).
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph Matrix

public section

/-! ### Private spectral, distance, and combinatorial helpers -/

private theorem signlessLapSpectralRadius_congr_eq {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.signlessLapSpectralRadius = G₂.signlessLapSpectralRadius := by
  subst h; exact SimpleGraph.signlessLapSpectralRadius_congr _ _

private theorem signlessLapSpectralRadius_bot {V : Type*} [Fintype V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).signlessLapSpectralRadius = 0 := by
  classical
  have hle : (⊥ : SimpleGraph V).signlessLapSpectralRadius ≤ 0 := by
    rcases isEmpty_or_nonempty V with _ | _
    · rw [SimpleGraph.signlessLapSpectralRadius_isEmpty]
    · obtain ⟨v, _, hv_norm, hv_eig⟩ :=
        SimpleGraph.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius (⊥ : SimpleGraph V)
      have hquad : v ⬝ᵥ ((⊥ : SimpleGraph V).signlessLapMatrix ℝ *ᵥ v) = 0 := by
        rw [SimpleGraph.dotProduct_signlessLapMatrix_mulVec]; simp
      calc (⊥ : SimpleGraph V).signlessLapSpectralRadius
          = (⊥ : SimpleGraph V).signlessLapSpectralRadius * (v ⬝ᵥ v) := by rw [hv_norm, mul_one]
        _ = v ⬝ᵥ ((⊥ : SimpleGraph V).signlessLapMatrix ℝ *ᵥ v) := by
            rw [hv_eig, dotProduct_smul, smul_eq_mul, mul_comm]
        _ ≤ 0 := hquad.le
  exact le_antisymm hle (SimpleGraph.signlessLapSpectralRadius_nonneg _)

private theorem qDown_congr_dec {V : Type*} [Fintype V] {m : ℕ}
    (G : Fin m → SimpleGraph V) (inst₁ inst₂ : ∀ i, DecidableRel (G i).Adj)
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    @qDown V _ m G inst₁ t = @qDown V _ m G inst₂ t := by
  have hle : ∀ d₁ d₂ : ∀ i, DecidableRel (G i).Adj,
      @qDown V _ m G d₁ t ≤ @qDown V _ m G d₂ t := fun d₁ d₂ ↦ by
    obtain ⟨I, hIcard, hI⟩ :=
      (@le_qDown_iff V _ m G d₁ (@qDown V _ m G d₁ t) t ht1 htm).mp le_rfl
    exact (@le_qDown_iff V _ m G d₂ (@qDown V _ m G d₁ t) t ht1 htm).mpr
      ⟨I, hIcard, fun i hi ↦ by
        rw [SimpleGraph.signlessLapSpectralRadius_congr (d₂ i) (d₁ i)]; exact hI i hi⟩
  exact le_antisymm (hle inst₁ inst₂) (hle inst₂ inst₁)

private theorem eq_bot_of_iso_extremal_one {V : Type*} {a b : ℕ} {H : SimpleGraph V}
    (iso : H ≃g extremalBipartiteGraph 1 a b) : H = ⊥ := by
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro huv
  have hadj := iso.map_rel_iff.mpr huv
  generalize iso u = p at hadj; generalize iso v = q at hadj
  rw [extremalBipartiteGraph_def] at hadj
  rcases p with (x | y) | z <;> rcases q with (x' | y') | z' <;> simp at hadj
  · exact x.elim0
  · exact x'.elim0

private theorem all_mem_eq_of_subset_high_spectral {V : Type*} [Fintype V] [DecidableEq V]
    {m t a b : ℕ} (ht : 2 ≤ t) (hta : t ≤ a) (hab : a ≤ b)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b)
    (G : Fin m → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hbip : ∀ i, (G i).IsBipartiteWith (X : Set V) (Y : Set V))
    (hno : ¬ HasRainbowMatching G t)
    {I₀ : Finset (Fin m)} (hI₀_card : t ≤ I₀.card)
    (hI₀_q : ∀ i ∈ I₀, sharpThreshold t b ≤ (G i).signlessLapSpectralRadius) :
    ∃ H ∈ ExtremalBipartiteSet X Y t a b, ∀ i ∈ I₀, G i = H := by
  classical
  have hsub : ∀ S : Finset (Fin m), S ⊆ I₀ → S.card = t →
      (∀ i ∈ S, ∀ j ∈ S, G i = G j) ∧
      ∀ i ∈ S, G i ∈ ExtremalBipartiteSet X Y t a b := by
    intro S hS_sub hS_card
    let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    let GS : Fin t → SimpleGraph V := fun j ↦ G (eS j).1
    have hnoS : ¬ HasRainbowMatching GS t := by
      intro hrm
      rw [hasRainbowMatching_fin_iff] at hrm
      obtain ⟨e, he, hdisj⟩ := hrm
      let c : Fin t ↪ Fin m :=
        ⟨fun j ↦ (eS j).1, fun j₁ j₂ h ↦ eS.injective (Subtype.ext h)⟩
      apply hno; rw [hasRainbowMatching_def]; exact ⟨c, e, he, hdisj⟩
    rcases theorem_2_1 ht hta hab X Y hXY hcover hX hY GS
      (fun j ↦ hbip (eS j).1) (fun j ↦ hI₀_q (eS j).1 (hS_sub (eS j).2)) with
      hrm | ⟨hEq, ⟨iso⟩⟩
    · exact (hnoS hrm).elim
    · refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ ?_⟩
      · have h1 := hEq (eS.symm ⟨i, hi⟩) ⟨0, by omega⟩
        have h2 := hEq (eS.symm ⟨j, hj⟩) ⟨0, by omega⟩
        dsimp only [GS] at h1 h2; rw [Equiv.apply_symm_apply] at h1 h2
        exact h1.trans h2.symm
      · have h1 := hEq (eS.symm ⟨i, hi⟩) ⟨0, by omega⟩
        dsimp only [GS] at h1; rw [Equiv.apply_symm_apply] at h1
        refine ⟨hbip i, ⟨?_⟩⟩; rw [h1]; exact iso
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hI₀_card
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  obtain ⟨_, hS₀_ext⟩ := hsub S₀ hS₀_sub hS₀_card
  refine ⟨G i₀, hS₀_ext i₀ hi₀, fun i hi ↦ ?_⟩
  by_cases hii₀ : i = i₀
  · rw [hii₀]
  · have hi₀_I₀ : i₀ ∈ I₀ := hS₀_sub hi₀
    have hR₀_card : t - 2 ≤ ((I₀.erase i).erase i₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hii₀, hi₀_I₀⟩),
        Finset.card_erase_of_mem hi]; omega
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hR₀_card
    have hi₀_not_R : i₀ ∉ R := fun h ↦ (Finset.mem_erase.mp (hR_sub h)).1 rfl
    have hi_not_R : i ∉ R := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hR_sub h)).2).1 rfl
    have hi_not_ins : i ∉ insert i₀ R := fun h ↦ by
      rcases Finset.mem_insert.mp h with rfl | hR
      · exact hii₀ rfl
      · exact hi_not_R hR
    let S' : Finset (Fin m) := insert i (insert i₀ R)
    have hS'_sub : S' ⊆ I₀ := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hi₀_I₀
        · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (hR_sub hx''))
    have hS'_card : S'.card = t := by
      dsimp only [S']
      rw [Finset.card_insert_of_notMem hi_not_ins, Finset.card_insert_of_notMem hi₀_not_R,
        hR_card]; omega
    exact (hsub S' hS'_sub hS'_card).1 i (Finset.mem_insert_self _ _)
      i₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

private theorem avoid_bipartite_edge_aux {V : Type*} {t b : ℕ}
    {H : SimpleGraph V} {P Q : Finset V} (hPQ : Disjoint P Q) (hPcard : P.card = b)
    {L : Fin (t - 1) → V} {R : Fin b → V} (hRinj : Function.Injective R)
    (hRP : ∀ y, R y ∈ P) (hLQ : ∀ x, L x ∈ Q)
    (hHL : ∀ x y, H.Adj (L x) (R y))
    {u v : V} (huP : u ∈ P) (hvQ : v ∈ Q) (hnoH : ¬ H.Adj u v) :
    ∃ y₁ : Fin b, (∀ y : Fin b, y ≠ y₁ → R y ≠ u ∧ R y ≠ v) ∧
      ∀ x : Fin (t - 1), L x ≠ u ∧ L x ≠ v := by
  classical
  have himg_eq : Finset.univ.image R = P := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw; exact hRP y
    · rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_fin, hPcard]
  obtain ⟨y₁, _, hy₁⟩ := Finset.mem_image.mp (himg_eq ▸ huP)
  refine ⟨y₁, fun y hy ↦ ⟨fun hEq ↦ hy (hRinj (hEq.trans hy₁.symm)), ?_⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · intro hEq; exact Finset.disjoint_left.mp hPQ (hEq ▸ hRP y) hvQ
  · intro hEq; exact Finset.disjoint_right.mp hPQ (hEq ▸ hLQ x) huP
  · intro hEq; apply hnoH; rw [← hy₁, ← hEq]; exact (hHL x y₁).symm

private theorem matching_avoiding_edge_of_extremal {V : Type*} [Fintype V] [DecidableEq V]
    {t a b : ℕ} (ht : 2 ≤ t) (hta : t ≤ a) (hab : a ≤ b)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b)
    {H G' : SimpleGraph V} (hH : H ∈ ExtremalBipartiteSet X Y t a b)
    (hG'bip : G'.IsBipartiteWith (X : Set V) (Y : Set V)) (hnotle : ¬ (G' ≤ H)) :
    ∃ (e' : Sym2 V) (f : Fin (t - 1) → Sym2 V),
      e' ∈ G'.edgeSet ∧ (∀ k, f k ∈ H.edgeSet) ∧
      (Pairwise fun k₁ k₂ ↦ ∀ v, v ∈ f k₁ → v ∉ f k₂) ∧
      (∀ k v, v ∈ f k → v ∉ e') := by
  classical
  have hle_iff : G' ≤ H ↔ ∀ u v, G'.Adj u v → H.Adj u v := Iff.rfl
  rw [hle_iff] at hnotle; push Not at hnotle
  obtain ⟨u, v, huvG, huvH⟩ := hnotle
  obtain ⟨hHbip, ⟨iso⟩⟩ := hH
  let x₀ : Fin (t - 1) := ⟨0, by omega⟩
  let y₀ : Fin b := ⟨0, by omega⟩
  let L : Fin (t - 1) → V := fun x ↦ iso.symm (.inl (.inl x))
  let R : Fin b → V := fun y ↦ iso.symm (.inl (.inr y))
  have hLinj : Function.Injective L := fun x₁ x₂ h ↦
    Sum.inl.inj (Sum.inl.inj (iso.symm.injective h))
  have hRinj : Function.Injective R := fun y₁ y₂ h ↦
    Sum.inr.inj (Sum.inl.inj (iso.symm.injective h))
  have hHL : ∀ x y, H.Adj (L x) (R y) := fun x y ↦ by
    change H.Adj (iso.symm (.inl (.inl x))) (iso.symm (.inl (.inr y)))
    rw [iso.symm.map_rel_iff, extremalBipartiteGraph_def, SimpleGraph.sum_adj_inl,
      completeBipartiteGraph_adj]
    exact Or.inl ⟨rfl, rfl⟩
  have hLR_ne : ∀ x y, L x ≠ R y := fun x y h ↦
    Sum.inl_ne_inr (Sum.inl.inj (iso.symm.injective h))
  have hex_avoid : ∃ y₁ : Fin b, (∀ y : Fin b, y ≠ y₁ → R y ≠ u ∧ R y ≠ v) ∧
      ∀ x : Fin (t - 1), L x ≠ u ∧ L x ≠ v := by
    rcases Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ (L x₀)) with hx₀X | hx₀Y
    · have hRY : ∀ y, R y ∈ Y := fun y ↦ by
        rcases hHbip.mem_of_adj (hHL x₀ y) with ⟨_, hyY⟩ | ⟨hx₀Y, _⟩
        · exact hyY
        · exact (Finset.disjoint_left.mp hXY hx₀X hx₀Y).elim
      have hLX : ∀ x, L x ∈ X := fun x ↦ by
        rcases hHbip.mem_of_adj (hHL x y₀) with ⟨hxX, _⟩ | ⟨_, hy₀X⟩
        · exact hxX
        · exact (Finset.disjoint_right.mp hXY (hRY y₀) hy₀X).elim
      rcases hG'bip.mem_of_adj huvG with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · obtain ⟨y₁, hR, hL⟩ := avoid_bipartite_edge_aux hXY.symm hY hRinj hRY hLX hHL
          hvY huX (fun h ↦ huvH h.symm)
        exact ⟨y₁, fun y hy ↦ ⟨(hR y hy).2, (hR y hy).1⟩, fun x ↦ ⟨(hL x).2, (hL x).1⟩⟩
      · exact avoid_bipartite_edge_aux hXY.symm hY hRinj hRY hLX hHL huY hvX huvH
    · have hRX : ∀ y, R y ∈ X := fun y ↦ by
        rcases hHbip.mem_of_adj (hHL x₀ y) with ⟨hx₀X, _⟩ | ⟨_, hyX⟩
        · exact (Finset.disjoint_left.mp hXY hx₀X hx₀Y).elim
        · exact hyX
      have hLY : ∀ x, L x ∈ Y := fun x ↦ by
        rcases hHbip.mem_of_adj (hHL x y₀) with ⟨_, hy₀Y⟩ | ⟨hxY, _⟩
        · exact (Finset.disjoint_right.mp hXY hy₀Y (hRX y₀)).elim
        · exact hxY
      have hba : b ≤ a := by
        rw [← Fintype.card_fin b, ← hX]
        exact Finset.card_le_card_of_injOn R (fun y _ ↦ hRX y) (fun _ _ _ _ h ↦ hRinj h)
      have hXb : X.card = b := by omega
      rcases hG'bip.mem_of_adj huvG with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · exact avoid_bipartite_edge_aux hXY hXb hRinj hRX hLY hHL huX hvY huvH
      · obtain ⟨y₁, hR, hL⟩ := avoid_bipartite_edge_aux hXY hXb hRinj hRX hLY hHL
          hvX huY (fun h ↦ huvH h.symm)
        exact ⟨y₁, fun y hy ↦ ⟨(hR y hy).2, (hR y hy).1⟩, fun x ↦ ⟨(hL x).2, (hL x).1⟩⟩
  obtain ⟨y₁, hR_avoid, hL_avoid⟩ := hex_avoid
  have herase_card : t - 1 ≤ ((Finset.univ : Finset (Fin b)).erase y₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y₁), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq herase_card
  let eT : Fin (t - 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let g : Fin (t - 1) → Fin b := fun k ↦ (eT k).1
  have hginj : Function.Injective g := fun k₁ k₂ h ↦ eT.injective (Subtype.ext h)
  have hg_ne : ∀ k, g k ≠ y₁ := fun k ↦ (Finset.mem_erase.mp (hT_sub (eT k).2)).1
  let f : Fin (t - 1) → Sym2 V := fun k ↦ s(L k, R (g k))
  refine ⟨s(u, v), f, huvG, fun k ↦ hHL k (g k), fun k₁ k₂ hne w hw₁ hw₂ ↦ ?_,
    fun k w hwk hwe ↦ ?_⟩
  · rw [Sym2.mem_iff] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
    · exact hne (hLinj h)
    · exact hLR_ne k₁ (g k₂) h
    · exact hLR_ne k₂ (g k₁) h.symm
    · exact hne (hginj (hRinj h))
  · rw [Sym2.mem_iff] at hwk hwe
    rcases hwk with rfl | rfl <;> rcases hwe with rfl | rfl
    · exact (hL_avoid k).1 rfl
    · exact (hL_avoid k).2 rfl
    · exact (hR_avoid (g k) (hg_ne k)).1 rfl
    · exact (hR_avoid (g k) (hg_ne k)).2 rfl

private theorem rainbowMatchingNumber_extremal_le_eq {V : Type*} [Fintype V] {m t a b : ℕ}
    (ht : 1 ≤ t) (htb : t ≤ b)
    (G : Fin m → SimpleGraph V)
    {H : SimpleGraph V} (hH : H ≃g extremalBipartiteGraph t a b)
    (hle : ∀ i : Fin m, G i ≤ H)
    {I : Finset (Fin m)} (hIcard : t ≤ I.card) (hIeq : ∀ i ∈ I, G i = H) :
    rainbowMatchingNumber G = t - 1 := by
  classical
  have hnu : matchingNumber H = t - 1 :=
    (Iso.matchingNumber_eq hH).trans (matchingNumber_extremalBipartiteGraph ht htb)
  apply le_antisymm
  · exact (rainbowMatchingNumber_le_matchingNumber hle).trans hnu.le
  · rw [le_rainbowMatchingNumber_iff, hasRainbowMatching_def]
    obtain ⟨e, he, hdisj⟩ := le_matchingNumber_iff.mp hnu.ge
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (by omega : t - 1 ≤ I.card)
    let eS : Fin (t - 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    let c : Fin (t - 1) ↪ Fin m :=
      ⟨fun j ↦ (eS j).1, fun j₁ j₂ h ↦ eS.injective (Subtype.ext h)⟩
    refine ⟨c, e, fun j ↦ ?_, hdisj⟩
    have hEq : G (c j) = H := hIeq _ (hS_sub (eS j).2)
    rw [hEq]; exact he j

private theorem distToExtremalCollection_eq_zero_of_mem {V : Type*} [Fintype V] {m t a b : ℕ}
    {X Y : Finset V} {G : Fin m → SimpleGraph V}
    (hG : G ∈ ExtremalCollectionClass X Y m t a b) :
    distToExtremalCollection G X Y t a b ≤ 0 := by
  classical
  have hbdd : BddBelow
      ((fun F ↦ edgeSymmDiffDist G F a b) '' ExtremalCollectionClass X Y m t a b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨F, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hle := csInf_le hbdd ⟨G, hG, rfl⟩
  have hzero : edgeSymmDiffDist G G a b = 0 := by
    have hsup : ((Finset.univ : Finset (Fin m)).sup
        (fun i ↦ (symmDiff (G i).edgeFinset (G i).edgeFinset).card)) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ by simp)
    change (((Finset.univ : Finset (Fin m)).sup
        (fun i ↦ (symmDiff (G i).edgeFinset (G i).edgeFinset).card) : ℕ) : ℝ) /
        ((a : ℝ) * (b : ℝ)) = 0
    rw [hsup, Nat.cast_zero, zero_div]
  exact hle.trans hzero.le

private theorem isBipartiteWith_sum_parts {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hG : G ≤ completeBipartiteGraph (Fin a) (Fin b)) :
    let X : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let Y : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = a ∧ Y.card = b ∧
      G.IsBipartiteWith (X : Set (Fin a ⊕ Fin b)) (Y : Set (Fin a ⊕ Fin b)) := by
  intro X Y
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hzX hzY
    simp only [X, Y, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hzX hzY
    obtain ⟨u, rfl⟩ := hzX; obtain ⟨v, hv⟩ := hzY; exact Sum.inr_ne_inl hv
  have hcov : X ∪ Y = Finset.univ := by ext z; rcases z with u | v <;> simp [X, Y]
  refine ⟨hXY, hcov, by simp [X], by simp [Y], ⟨Finset.disjoint_coe.mpr hXY, fun u v hadj ↦ ?_⟩⟩
  rcases hG hadj with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases u with x | y <;> rcases v with x' | y'
  all_goals simp_all [X, Y]

/-! ### Main Extension Theorems and Stability Corollary -/

/-- Theorem 2.2 (`Thm-high-members`, `Main.tex:162-165`): for `2 ≤ t ≤ min m a` and `a ≤ b`,
if a collection `G` of `m` bipartite graphs on `(X, Y)` has at least `t` members satisfying
`q(G_i) ≥ b + t - 1`, then either `G` admits a rainbow matching of size `t`, or
`ν_r(G) = t - 1` and there exists `H ∈ ExtremalBipartiteSet X Y t a b` such that every `G_i`
is a spanning subgraph of `H` and every member with `q(G_i) ≥ b + t - 1` equals `H`. -/
theorem theorem_2_2 {V : Type*} [Fintype V] [DecidableEq V] {m t a b : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ min m a) (hab : a ≤ b)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b)
    (G : Fin m → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hbip : ∀ i, (G i).IsBipartiteWith (X : Set V) (Y : Set V))
    (hq : ∃ I : Finset (Fin m), t ≤ I.card ∧
      ∀ i ∈ I, sharpThreshold t b ≤ (G i).signlessLapSpectralRadius) :
    HasRainbowMatching G t ∨
      (rainbowMatchingNumber G = t - 1 ∧
        ∃ H ∈ ExtremalBipartiteSet X Y t a b,
          (∀ i : Fin m, G i ≤ H) ∧
          ∀ i : Fin m, sharpThreshold t b ≤ (G i).signlessLapSpectralRadius → G i = H) := by
  classical
  have hta : t ≤ a := le_trans htm (min_le_right m a)
  by_cases hrm : HasRainbowMatching G t
  · exact Or.inl hrm
  · right
    let I₀ : Finset (Fin m) :=
      Finset.univ.filter fun i ↦ sharpThreshold t b ≤ (G i).signlessLapSpectralRadius
    obtain ⟨I, hIcard, hI⟩ := hq
    have hI₀_card : t ≤ I₀.card :=
      le_trans hIcard (Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩)
    have hI₀_q : ∀ i ∈ I₀, sharpThreshold t b ≤ (G i).signlessLapSpectralRadius :=
      fun i hi ↦ (Finset.mem_filter.mp hi).2
    obtain ⟨H, hH, hI₀_eq⟩ := all_mem_eq_of_subset_high_spectral ht hta hab X Y hXY hcover hX hY
      G hbip hrm hI₀_card hI₀_q
    have hle : ∀ i : Fin m, G i ≤ H := by
      intro j
      by_contra hnotle
      have hj_not : j ∉ I₀ := fun hj ↦ hnotle (hI₀_eq j hj).le
      obtain ⟨e', f, he', hf, hfdisj, hfe'⟩ :=
        matching_avoiding_edge_of_extremal ht hta hab X Y hXY hcover hX hY hH (hbip j) hnotle
      obtain ⟨S, hS_sub, hS_card⟩ :=
        Finset.exists_subset_card_eq (by omega : t - 1 ≤ I₀.card)
      let eS : Fin (t - 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
      let cFun : Fin t → Fin m := fun k ↦
        if hk : k.val < t - 1 then (eS ⟨k.val, hk⟩).1 else j
      have hcInj : Function.Injective cFun := by
        intro k₁ k₂ hEq
        dsimp only [cFun] at hEq
        by_cases h1 : k₁.val < t - 1 <;> by_cases h2 : k₂.val < t - 1 <;>
          simp only [h1, h2, ↓reduceDIte] at hEq
        · exact Fin.ext (by simpa using congrArg Fin.val (eS.injective (Subtype.ext hEq)))
        · exact (hj_not (hS_sub (hEq ▸ (eS ⟨k₁.val, h1⟩).2))).elim
        · exact (hj_not (hS_sub (hEq.symm ▸ (eS ⟨k₂.val, h2⟩).2))).elim
        · exact Fin.ext (by omega)
      let eFun : Fin t → Sym2 V := fun k ↦ if hk : k.val < t - 1 then f ⟨k.val, hk⟩ else e'
      apply hrm; rw [hasRainbowMatching_def]
      refine ⟨⟨cFun, hcInj⟩, eFun, fun k ↦ ?_, fun k₁ k₂ hne w hw₁ hw₂ ↦ ?_⟩
      · simp only [Function.Embedding.coeFn_mk, cFun, eFun]
        by_cases hk : k.val < t - 1 <;> simp only [hk, ↓reduceDIte]
        · rw [hI₀_eq _ (hS_sub (eS ⟨k.val, hk⟩).2)]; exact hf ⟨k.val, hk⟩
        · exact he'
      · dsimp only [eFun] at hw₁ hw₂
        by_cases h1 : k₁.val < t - 1 <;> by_cases h2 : k₂.val < t - 1 <;>
          simp only [h1, h2, ↓reduceDIte] at hw₁ hw₂
        · exact hfdisj (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))) w hw₁ hw₂
        · exact hfe' ⟨k₁.val, h1⟩ w hw₁ hw₂
        · exact hfe' ⟨k₂.val, h2⟩ w hw₂ hw₁
        · exact hne (Fin.ext (by omega))
    rcases hH with ⟨hHbip, ⟨iso⟩⟩
    have hnu : rainbowMatchingNumber G = t - 1 :=
      rainbowMatchingNumber_extremal_le_eq (by omega) (le_trans hta hab) G iso hle
        hI₀_card hI₀_eq
    exact ⟨hnu, H, ⟨hHbip, ⟨iso⟩⟩, hle,
      fun i hi ↦ hI₀_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Theorem 2.3 (`thm-quant`, `Main.tex:170-173`): for `1 ≤ m`, `1 ≤ a ≤ b`, and a collection
`G` of `m` bipartite graphs on `(X, Y)` with `|X| = a` and `|Y| = b`, let
`T = maxSpectralLevel G a b`. Then `ν_r(G) ≥ T - 1`, with equality if and only if there exists
`H ∈ ExtremalBipartiteSet X Y T a b` such that every `G_i` is a spanning subgraph of `H` and at
least `T` members of `G` equal `H`. -/
theorem theorem_2_3 {V : Type*} [Fintype V] [DecidableEq V] {m a b : ℕ}
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hab : a ≤ b)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b)
    (G : Fin m → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hbip : ∀ i, (G i).IsBipartiteWith (X : Set V) (Y : Set V)) :
    let T := maxSpectralLevel G a b
    T - 1 ≤ rainbowMatchingNumber G ∧
      (rainbowMatchingNumber G = T - 1 ↔
        ∃ H ∈ ExtremalBipartiteSet X Y T a b,
          (∀ i : Fin m, G i ≤ H) ∧
          ∃ I : Finset (Fin m), T ≤ I.card ∧ ∀ i ∈ I, G i = H) := by
  classical
  intro T
  rcases Nat.eq_or_lt_of_le (le_max_left 1 _ : 1 ≤ T) with hT1 | hT_gt1
  · have hT_eq : T = 1 := hT1.symm
    rw [hT_eq]
    refine ⟨Nat.zero_le _, ?_⟩
    constructor
    · intro hrm0
      have hno1 : ¬ HasRainbowMatching G 1 := rainbowMatchingNumber_lt_iff.mp (by omega)
      have hGbot : ∀ i : Fin m, G i = ⊥ := fun i ↦ by
        ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro huv
        apply hno1; rw [hasRainbowMatching_def]
        exact ⟨⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩, fun _ ↦ s(u, v),
          fun _ ↦ huv, fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim⟩
      obtain ⟨H, ⟨hHbip, ⟨iso⟩⟩⟩ :=
        exists_mem_extremalBipartiteSet (by omega : 1 ≤ 1) ha X Y hXY hcover hX hY
      have hHbot : H = ⊥ := eq_bot_of_iso_extremal_one iso
      refine ⟨H, ⟨hHbip, ⟨iso⟩⟩, fun i ↦ ?_, Finset.univ, ?_, fun i _ ↦ ?_⟩
      · rw [hGbot i]; exact bot_le
      · simpa using hm
      · rw [hGbot i, hHbot]
    · rintro ⟨H, ⟨_, ⟨iso⟩⟩, hle, _⟩
      have hnu : matchingNumber H = 0 :=
        (Iso.matchingNumber_eq iso).trans
          (matchingNumber_extremalBipartiteGraph (by omega : 1 ≤ 1) (le_trans ha hab))
      have hle0 : rainbowMatchingNumber G ≤ 0 :=
        (rainbowMatchingNumber_le_matchingNumber hle).trans hnu.le
      omega
  · have hT_ge2 : 2 ≤ T := hT_gt1
    let S := (Finset.Icc 2 (min m a)).filter fun t ↦ sharpThreshold t b ≤ qDown G t
    have hT_def : T = max 1 (S.sup id) := rfl
    have hS_ne : S.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hsup0 : S.sup id = 0 := by rw [hE]; rfl
      rw [hsup0] at hT_def; omega
    have hT_sup : T = S.sup id := hT_def.trans (max_eq_right (by omega))
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup S hS_ne id
    have hT_mem : T ∈ S := by rwa [hT_sup.trans ht₀_eq]
    have hT_icc : T ∈ Finset.Icc 2 (min m a) := (Finset.mem_filter.mp hT_mem).1
    have hT_q : sharpThreshold T b ≤ qDown G T := (Finset.mem_filter.mp hT_mem).2
    have hT_min : T ≤ min m a := (Finset.mem_Icc.mp hT_icc).2
    have hTm : T ≤ m := le_trans hT_min (min_le_left m a)
    have hTa : T ≤ a := le_trans hT_min (min_le_right m a)
    have hq_ex : ∃ I : Finset (Fin m), T ≤ I.card ∧
        ∀ i ∈ I, sharpThreshold T b ≤ (G i).signlessLapSpectralRadius :=
      (le_qDown_iff G (by omega : 1 ≤ T) hTm).mp hT_q
    have h22 := theorem_2_2 hT_ge2 hT_min hab X Y hXY hcover hX hY G hbip hq_ex
    have hlb : T - 1 ≤ rainbowMatchingNumber G := by
      rcases h22 with hrm | ⟨heq, _⟩
      · exact Nat.le_trans (Nat.sub_le T 1) (le_rainbowMatchingNumber_iff.mpr hrm)
      · omega
    refine ⟨hlb, ?_⟩
    constructor
    · intro heq
      have hno : ¬ HasRainbowMatching G T := rainbowMatchingNumber_lt_iff.mp (by omega)
      rcases h22 with hrm | ⟨_, H, hH, hle, hG_eq⟩
      · exact (hno hrm).elim
      · obtain ⟨I, hIcard, hIq⟩ := hq_ex
        exact ⟨H, hH, hle, I, hIcard, fun i hi ↦ hG_eq i (hIq i hi)⟩
    · rintro ⟨H, ⟨_, ⟨iso⟩⟩, hle, I, hIcard, hIeq⟩
      exact rainbowMatchingNumber_extremal_le_eq (by omega) (le_trans hTa hab) G iso hle
        hIcard hIeq

/-- Corollary 2.2 (`cor-finite-gap`, `Main.tex:183-186`): for `2 ≤ t ≤ a ≤ b`, `t ≤ m`, a fixed
bipartition `(X, Y)` of `V` with `|X| = a` and `|Y| = b`, and any `ε > 0`, there exists `Δ > 0`
such that every collection `G` of `m` bipartite graphs on `(X, Y)` with `ν_r(G) < t` and
`q_t^↓(G) ≥ b + t - 1 - Δ` satisfies `d_△(G, C_t) < ε`. -/
theorem corollary_2_2 {V : Type*} [Fintype V] [DecidableEq V] {m t a b : ℕ}
    (ht : 2 ≤ t) (hta : t ≤ a) (hab : a ≤ b) (htm : t ≤ m)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : ℝ, 0 < Δ ∧
      ∀ (G : Fin m → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
        (∀ i, (G i).IsBipartiteWith (X : Set V) (Y : Set V)) →
        rainbowMatchingNumber G < t →
        sharpThreshold t b - Δ ≤ qDown G t →
        distToExtremalCollection G X Y t a b < ε := by
  classical
  let B : Finset (Fin m → SimpleGraph V) :=
    Finset.univ.filter fun F ↦
      (∀ i, (F i).IsBipartiteWith (X : Set V) (Y : Set V)) ∧
      rainbowMatchingNumber F < t ∧
      ε ≤ distToExtremalCollection F X Y t a b
  have hB_lt : ∀ F ∈ B, qDown F t < sharpThreshold t b := by
    intro F hF
    obtain ⟨hFbip, hFrm, hFdist⟩ := (Finset.mem_filter.mp hF).2
    by_contra hge
    push Not at hge
    obtain ⟨I, hIcard, hIq⟩ := (le_qDown_iff F (by omega : 1 ≤ t) htm).mp hge
    have hno : ¬ HasRainbowMatching F t := rainbowMatchingNumber_lt_iff.mp hFrm
    rcases theorem_2_2 ht (le_min htm hta) hab X Y hXY hcover hX hY F hFbip ⟨I, hIcard, hIq⟩ with
      hrm | ⟨_, H, hH, hFle, hFeq⟩
    · exact hno hrm
    · have hFmem : F ∈ ExtremalCollectionClass X Y m t a b :=
        ⟨H, hH, hFle, I, hIcard, fun i hi ↦ hFeq i (hIq i hi)⟩
      have hdist0 := distToExtremalCollection_eq_zero_of_mem hFmem
      linarith
  by_cases hB : B.Nonempty
  · let M : ℝ := B.sup' hB (fun F ↦ qDown F t)
    have hM_lt : M < sharpThreshold t b := (Finset.sup'_lt_iff hB).mpr hB_lt
    let Δ : ℝ := (sharpThreshold t b - M) / 2
    refine ⟨Δ, by dsimp only [Δ]; linarith, fun G inst hGbip hGrm hGq ↦ ?_⟩
    by_contra hge; push Not at hge
    have hGB : G ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGbip, hGrm, hge⟩
    have hleM : qDown G t ≤ M := by
      rw [qDown_congr_dec G inst _ (by omega : 1 ≤ t) htm]
      exact Finset.le_sup' (fun F ↦ qDown F t) hGB
    dsimp only [Δ] at hGq; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    refine ⟨1, one_pos, fun G _ hGbip hGrm _ ↦ ?_⟩
    by_contra hge; push Not at hge
    have hGB : G ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGbip, hGrm, hge⟩
    rw [hB] at hGB
    exact (Finset.notMem_empty G hGB).elim

/-! ### Non-vacuity and extremal tightness witnesses -/

/-- Non-vacuity witness for `theorem_2_2`: at `m = 3, t = 2, a = 2, b = 3`, two copies of
`K_{2, 3}` and one empty graph satisfy all hypotheses and admit a rainbow matching of size `2`. -/
theorem theorem_2_2_nonvacuous :
    ∃ (X Y : Finset (Fin 2 ⊕ Fin 3))
      (G : Fin 3 → SimpleGraph (Fin 2 ⊕ Fin 3)),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 2 ∧ Y.card = 3 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 3)) (Y : Set (Fin 2 ⊕ Fin 3))) ∧
      (∃ I : Finset (Fin 3), 2 ≤ I.card ∧
        ∀ i ∈ I, ∀ [DecidableRel (G i).Adj],
          sharpThreshold 2 3 ≤ (G i).signlessLapSpectralRadius) ∧
      HasRainbowMatching G 2 := by
  classical
  obtain ⟨hXY, hcov, hXc, hYc, hbipK⟩ := isBipartiteWith_sum_parts
    (le_rfl : completeBipartiteGraph (Fin 2) (Fin 3) ≤ completeBipartiteGraph (Fin 2) (Fin 3))
  let G : Fin 3 → SimpleGraph (Fin 2 ⊕ Fin 3) :=
    fun i ↦ if i.val < 2 then completeBipartiteGraph (Fin 2) (Fin 3) else ⊥
  have hbip : ∀ i, (G i).IsBipartiteWith _ _ := fun i ↦ by
    dsimp only [G]; split_ifs <;>
      [exact hbipK; exact ⟨Finset.disjoint_coe.mpr hXY, fun _ _ h ↦ h.elim⟩]
  refine ⟨_, _, G, hXY, hcov, hXc, hYc, hbip, ⟨{0, 1}, by decide, fun i hi d ↦ ?_⟩, ?_⟩
  · have hi2 : i.val < 2 := by fin_cases i <;> simp_all
    have hGi : G i = completeBipartiteGraph (Fin 2) (Fin 3) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hi2 h
    rw [signlessLapSpectralRadius_congr_eq hGi,
      signlessLapSpectralRadius_completeBipartiteGraph (by omega) (by omega), sharpThreshold_def]
    norm_num
  · rw [hasRainbowMatching_def]
    let c : Fin 2 ↪ Fin 3 := ⟨fun j ↦ ⟨j.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using h)⟩
    refine ⟨c, fun j ↦ s(Sum.inl j, Sum.inr ⟨j.val, by omega⟩), fun j ↦ ?_,
      fun i j hij v hvi hvj ↦ ?_⟩
    · have hj2 : (c j).val < 2 := j.isLt
      change (G (c j)).Adj (.inl j) (.inr ⟨j.val, _⟩)
      simp only [G, hj2, ↓reduceIte, completeBipartiteGraph_adj]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [Sym2.mem_iff] at hvi hvj
      rcases hvi with rfl | rfl <;> rcases hvj with h | h
      · exact hij (Sum.inl.inj h)
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl h
      · exact hij (Fin.ext (by simpa using congrArg (fun x ↦ x.val) (Sum.inr.inj h)))

private theorem witness_m3_t2_props :
    let X : Finset (Fin 3 ⊕ Fin 4) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let Y : Finset (Fin 3 ⊕ Fin 4) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let G : Fin 3 → SimpleGraph (Fin 3 ⊕ Fin 4) :=
      fun i ↦ if i.val < 2 then graphHr 2 3 4 2 else ⊥
    let H : SimpleGraph (Fin 3 ⊕ Fin 4) := graphHr 2 3 4 2
    Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 3 ∧ Y.card = 4 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 3 ⊕ Fin 4)) (Y : Set (Fin 3 ⊕ Fin 4))) ∧
      H ∈ ExtremalBipartiteSet X Y 2 3 4 ∧ (∀ i, G i ≤ H) ∧
      (∀ i : Fin 3, i ∈ ({0, 1} : Finset (Fin 3)) → G i = H) ∧
      (∀ i : Fin 3, ∀ [DecidableRel (G i).Adj],
        sharpThreshold 2 4 ≤ (G i).signlessLapSpectralRadius → G i = H) ∧
      (∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ [DecidableRel (G i).Adj],
        sharpThreshold 2 4 ≤ (G i).signlessLapSpectralRadius) ∧
      rainbowMatchingNumber G = 1 ∧ ¬ HasRainbowMatching G 2 := by
  classical
  intro X Y G H
  obtain ⟨hXY, hcov, hXc, hYc, hbipH⟩ :=
    isBipartiteWith_sum_parts (graphHr_le_completeBipartiteGraph 2 3 4 2)
  have hbip : ∀ i, (G i).IsBipartiteWith (X : Set (Fin 3 ⊕ Fin 4)) (Y : Set (Fin 3 ⊕ Fin 4)) :=
    fun i ↦ by
      dsimp only [G]; split_ifs <;>
        [exact hbipH; exact ⟨Finset.disjoint_coe.mpr hXY, fun _ _ h ↦ h.elim⟩]
  have hH : H ∈ ExtremalBipartiteSet X Y 2 3 4 :=
    ⟨hbipH, ⟨graphHkIsoExtremal (by omega) (by omega)⟩⟩
  have hle : ∀ i, G i ≤ H := fun i ↦ by
    dsimp only [G]; split_ifs <;> [exact le_rfl; exact bot_le]
  have hIeq : ∀ i ∈ ({0, 1} : Finset (Fin 3)), G i = H := fun i hi ↦ by
    have hi2 : i.val < 2 := by fin_cases i <;> simp_all
    exact ite_eq_left_iff.mpr fun h ↦ absurd hi2 h
  have hqI : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ [DecidableRel (G i).Adj],
      sharpThreshold 2 4 ≤ (G i).signlessLapSpectralRadius := fun i hi d ↦ by
    rw [signlessLapSpectralRadius_congr_eq (hIeq i hi),
      signlessLapSpectralRadius_graphHk (by omega) (by omega) (by omega)]
  have hq_imp : ∀ i : Fin 3, ∀ [DecidableRel (G i).Adj],
      sharpThreshold 2 4 ≤ (G i).signlessLapSpectralRadius → G i = H := fun i d hqi ↦ by
    by_cases hi2 : i.val < 2
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hi2 h
    · exfalso
      have hbot : G i = ⊥ := ite_eq_right_iff.mpr fun h ↦ absurd h hi2
      rw [signlessLapSpectralRadius_congr_eq hbot, signlessLapSpectralRadius_bot,
        sharpThreshold_def] at hqi
      norm_num at hqi
  have hrm_eq : rainbowMatchingNumber G = 1 :=
    rainbowMatchingNumber_extremal_le_eq (by omega : 1 ≤ 2) (by omega : 2 ≤ 4) G
      (graphHkIsoExtremal (by omega) (by omega)) hle
      (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card) hIeq
  exact ⟨hXY, hcov, hXc, hYc, hbip, hH, hle, hIeq, hq_imp, hqI, hrm_eq,
    rainbowMatchingNumber_lt_iff.mp (by omega)⟩

/-- Extremal tightness witness for `theorem_2_2`: at `m = 3, t = 2, a = 3, b = 4`, taking
`G 0 = G 1 = H_2` and `G 2 = ⊥` realizes the extremal equality branch `ν_r(G) = 1 = t - 1`. -/
theorem theorem_2_2_extremal_witness :
    ∃ (X Y : Finset (Fin 3 ⊕ Fin 4))
      (G : Fin 3 → SimpleGraph (Fin 3 ⊕ Fin 4)),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 3 ∧ Y.card = 4 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 3 ⊕ Fin 4)) (Y : Set (Fin 3 ⊕ Fin 4))) ∧
      (∃ I : Finset (Fin 3), 2 ≤ I.card ∧
        ∀ i ∈ I, ∀ [DecidableRel (G i).Adj],
          sharpThreshold 2 4 ≤ (G i).signlessLapSpectralRadius) ∧
      ¬ HasRainbowMatching G 2 ∧
      rainbowMatchingNumber G = 1 ∧
      ∃ H ∈ ExtremalBipartiteSet X Y 2 3 4,
        (∀ i : Fin 3, G i ≤ H) ∧
        ∀ i : Fin 3, ∀ [DecidableRel (G i).Adj],
          sharpThreshold 2 4 ≤ (G i).signlessLapSpectralRadius → G i = H := by
  classical
  obtain ⟨hXY, hcov, hXc, hYc, hbip, hH, hle, _, hq_imp, hqI, hrm_eq, hno⟩ := witness_m3_t2_props
  exact ⟨_, _, _, hXY, hcov, hXc, hYc, hbip, ⟨{0, 1}, by decide, hqI⟩, hno, hrm_eq,
    _, hH, hle, hq_imp⟩

/-- Non-vacuity witness for `theorem_2_3` at `T = 1`: at `m = 2, a = 2, b = 2`, two copies of `⊥`
satisfy `maxSpectralLevel G 2 2 = 1` and `ν_r(G) = 0 = T - 1`. -/
theorem theorem_2_3_nonvacuous_one :
    ∃ (X Y : Finset (Fin 2 ⊕ Fin 2))
      (G : Fin 2 → SimpleGraph (Fin 2 ⊕ Fin 2)),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 2 ∧ Y.card = 2 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 2)) (Y : Set (Fin 2 ⊕ Fin 2))) ∧
      (∀ [∀ i, DecidableRel (G i).Adj], maxSpectralLevel G 2 2 = 1) ∧
      rainbowMatchingNumber G = 0 ∧
      ∃ H ∈ ExtremalBipartiteSet X Y 1 2 2,
        (∀ i : Fin 2, G i ≤ H) ∧
        ∃ I : Finset (Fin 2), 1 ≤ I.card ∧ ∀ i ∈ I, G i = H := by
  classical
  obtain ⟨hXY, hcov, hXc, hYc, _⟩ := isBipartiteWith_sum_parts
    (le_rfl : completeBipartiteGraph (Fin 2) (Fin 2) ≤ completeBipartiteGraph (Fin 2) (Fin 2))
  let G : Fin 2 → SimpleGraph (Fin 2 ⊕ Fin 2) := fun _ ↦ ⊥
  have hbip : ∀ i, (G i).IsBipartiteWith _ _ := fun _ ↦
    ⟨Finset.disjoint_coe.mpr hXY, fun _ _ h ↦ h.elim⟩
  have hT : ∀ d : ∀ i, DecidableRel (G i).Adj, @maxSpectralLevel _ _ _ G d 2 2 = 1 := by
    intro d
    have hfilt : ((Finset.Icc 2 (min 2 2)).filter
        fun t ↦ sharpThreshold t 2 ≤ @qDown _ _ _ G d t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht
      have ht2 : t = 2 := by have := Finset.mem_Icc.mp ht; omega
      subst ht2; intro hle
      obtain ⟨I, hIcard, hI⟩ :=
        (@le_qDown_iff _ _ _ G d (sharpThreshold 2 2) 2 (by omega) le_rfl).mp hle
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      have hqi := hI i hi
      have hbot : @SimpleGraph.signlessLapSpectralRadius _ _ (G i) (d i) = 0 :=
        @signlessLapSpectralRadius_bot _ _ (d i)
      rw [hbot, sharpThreshold_def] at hqi; norm_num at hqi
    have hmax : max 1 (((Finset.Icc 2 (min 2 2)).filter
        fun t ↦ sharpThreshold t 2 ≤ @qDown _ _ _ G d t).sup id) = 1 := by
      rw [hfilt]; norm_num
    exact hmax
  have h23 := theorem_2_3 (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) le_rfl _ _ hXY hcov hXc hYc G hbip
  rw [hT _] at h23
  obtain ⟨H, ⟨hHbip, ⟨iso⟩⟩⟩ := exists_mem_extremalBipartiteSet (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 2) _ _ hXY hcov hXc hYc
  have hHbot : H = ⊥ := eq_bot_of_iso_extremal_one iso
  have hrm0 : rainbowMatchingNumber G = 0 :=
    h23.2.mpr ⟨H, ⟨hHbip, ⟨iso⟩⟩, fun _ ↦ bot_le, Finset.univ, by decide, fun _ _ ↦ hHbot.symm⟩
  exact ⟨_, _, G, hXY, hcov, hXc, hYc, hbip, fun {d} ↦ hT d, hrm0, H, ⟨hHbip, ⟨iso⟩⟩,
    fun _ ↦ bot_le, Finset.univ, by decide, fun _ _ ↦ hHbot.symm⟩

/-- Extremal tightness witness for `theorem_2_3` at `T = 2`: at `m = 3, a = 3, b = 4`, taking
`G 0 = G 1 = H_2` and `G 2 = ⊥` achieves `maxSpectralLevel G 3 4 = 2` and
`ν_r(G) = 1 = T - 1`. -/
theorem theorem_2_3_extremal_witness :
    ∃ (X Y : Finset (Fin 3 ⊕ Fin 4))
      (G : Fin 3 → SimpleGraph (Fin 3 ⊕ Fin 4)),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 3 ∧ Y.card = 4 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 3 ⊕ Fin 4)) (Y : Set (Fin 3 ⊕ Fin 4))) ∧
      (∀ [∀ i, DecidableRel (G i).Adj], maxSpectralLevel G 3 4 = 2) ∧
      rainbowMatchingNumber G = 1 ∧
      ∃ H ∈ ExtremalBipartiteSet X Y 2 3 4,
        (∀ i : Fin 3, G i ≤ H) ∧
        ∃ I : Finset (Fin 3), 2 ≤ I.card ∧ ∀ i ∈ I, G i = H := by
  classical
  obtain ⟨hXY, hcov, hXc, hYc, hbip, hH, hle, hIeq, _, hqI, hrm_eq, _⟩ := witness_m3_t2_props
  let G : Fin 3 → SimpleGraph (Fin 3 ⊕ Fin 4) :=
    fun i ↦ if i.val < 2 then graphHr 2 3 4 2 else ⊥
  have hT : ∀ d : ∀ i, DecidableRel (G i).Adj, @maxSpectralLevel _ _ _ G d 3 4 = 2 := by
    intro d
    have hfilt : ((Finset.Icc 2 (min 3 3)).filter
        fun t ↦ sharpThreshold t 4 ≤ @qDown _ _ _ G d t) = {2} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ht2, ht3⟩, hqt⟩
        have hlt3 : t < 3 := by
          by_contra hge3
          have ht_eq3 : t = 3 := by omega
          subst ht_eq3
          obtain ⟨I, hIcard, hI⟩ :=
            (@le_qDown_iff _ _ _ G d (sharpThreshold 3 4) 3 (by omega) le_rfl).mp hqt
          have hI_eq3 : I.card = 3 :=
            le_antisymm (by simpa using Finset.card_le_univ I) hIcard
          have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI_eq3)
          have hq2 := hI 2 (hIuniv ▸ Finset.mem_univ (2 : Fin 3))
          have hbot : G 2 = ⊥ := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
          rw [signlessLapSpectralRadius_congr_eq hbot, signlessLapSpectralRadius_bot,
            sharpThreshold_def] at hq2
          norm_num at hq2
        omega
      · rintro rfl
        refine ⟨⟨le_rfl, by decide⟩, ?_⟩
        exact (@le_qDown_iff _ _ _ G d (sharpThreshold 2 4) 2 (by omega) (by omega)).mpr
          ⟨{0, 1}, by decide, fun i hi ↦ hqI i hi⟩
    have hmax : max 1 (((Finset.Icc 2 (min 3 3)).filter
        fun t ↦ sharpThreshold t 4 ≤ @qDown _ _ _ G d t).sup id) = 2 := by
      rw [hfilt]; norm_num
    exact hmax
  exact ⟨_, _, G, hXY, hcov, hXc, hYc, hbip, fun {d} ↦ hT d, hrm_eq, _, hH, hle,
    {0, 1}, by decide, hIeq⟩

/-- Non-vacuity witness for `corollary_2_2`: at `m = 2, t = 2, a = 2, b = 3` and `ε = 1 / 2`,
exhibits `Δ > 0` satisfying the universal stability bound of `corollary_2_2` together with an
explicit collection `G` satisfying all its hypotheses and conclusion. -/
theorem corollary_2_2_nonvacuous :
    ∃ (X Y : Finset (Fin 2 ⊕ Fin 3)) (Δ : ℝ),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 2 ∧ Y.card = 3 ∧ 0 < Δ ∧
      (∀ (G : Fin 2 → SimpleGraph (Fin 2 ⊕ Fin 3)) [∀ i, DecidableRel (G i).Adj],
        (∀ i, (G i).IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 3)) (Y : Set (Fin 2 ⊕ Fin 3))) →
        rainbowMatchingNumber G < 2 →
        sharpThreshold 2 3 - Δ ≤ qDown G 2 →
        distToExtremalCollection G X Y 2 2 3 < 1 / 2) ∧
      ∃ (G : Fin 2 → SimpleGraph (Fin 2 ⊕ Fin 3)),
        (∀ i, (G i).IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 3)) (Y : Set (Fin 2 ⊕ Fin 3))) ∧
        rainbowMatchingNumber G < 2 ∧
        (∀ [∀ i, DecidableRel (G i).Adj], sharpThreshold 2 3 - Δ ≤ qDown G 2) ∧
        distToExtremalCollection G X Y 2 2 3 < 1 / 2 := by
  classical
  obtain ⟨hXY, hcov, hXc, hYc, hbipH⟩ :=
    isBipartiteWith_sum_parts (graphHr_le_completeBipartiteGraph 2 2 3 2)
  obtain ⟨Δ, hΔpos, hΔ⟩ := corollary_2_2 (m := 2) (t := 2) (a := 2) (b := 3)
    le_rfl le_rfl (by omega) le_rfl _ _ hXY hcov hXc hYc (by norm_num : (0 : ℝ) < 1 / 2)
  let G : Fin 2 → SimpleGraph (Fin 2 ⊕ Fin 3) := fun _ ↦ graphHr 2 2 3 2
  have hrm_eq : rainbowMatchingNumber G = 1 :=
    rainbowMatchingNumber_extremal_le_eq (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) G
      (graphHkIsoExtremal (by omega) le_rfl) (fun _ ↦ le_rfl)
      (by decide : 2 ≤ (Finset.univ : Finset (Fin 2)).card) (fun _ _ ↦ rfl)
  have hqG : ∀ d : ∀ i, DecidableRel (G i).Adj,
      sharpThreshold 2 3 - Δ ≤ @qDown _ _ _ G d 2 := fun d ↦ by
    have hq_mem : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        sharpThreshold 2 3 ≤ @SimpleGraph.signlessLapSpectralRadius _ _ (G i) (d i) :=
      fun i _ ↦ by
        dsimp only [G]
        rw [SimpleGraph.signlessLapSpectralRadius_congr (d i) (decidableRel_graphHr 2 2 3 2),
          signlessLapSpectralRadius_graphHk (by omega) le_rfl (by omega)]
    have hq2 := (@le_qDown_iff _ _ _ G d (sharpThreshold 2 3) 2 (by omega) le_rfl).mpr
      ⟨Finset.univ, by decide, hq_mem⟩
    linarith
  have hdist : distToExtremalCollection G _ _ 2 2 3 < 1 / 2 :=
    hΔ G (fun _ ↦ hbipH) (by omega) (hqG _)
  exact ⟨_, _, Δ, hXY, hcov, hXc, hYc, hΔpos, hΔ, G, fun _ ↦ hbipH, by omega,
    fun {d} ↦ hqG d, hdist⟩

end

end Papers.arxiv_2608_26712
