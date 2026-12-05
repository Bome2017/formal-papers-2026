module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.SKPathTables

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color-Coded Piece-Closing Sums for the SK Model

Formalization under standard Lean axioms of the piece-closing weight identities $p_{aa'}(S)$,
$q_a(S)$, and $\zeta(S)$ in Section 4.3 (`\label{subsec:sk-colorful}`, L1039–1052) of Qiang Wu,
*"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"*
(`arXiv:2610.37630v1`).

## Main declarations

- `Papers.arxiv_2610_37630.skPathClose`, `Papers.arxiv_2610_37630.skReturnClose`,
  `Papers.arxiv_2610_37630.skCycleClose`, `Papers.arxiv_2610_37630.colorfulPathPiecesBetween`,
  `Papers.arxiv_2610_37630.colorfulAnchoredCyclePieces`,
  `Papers.arxiv_2610_37630.colorfulOutsideCyclePieces`,
  `Papers.arxiv_2610_37630.skPathClose_eq_sum`, `Papers.arxiv_2610_37630.skReturnClose_eq_sum`,
  `Papers.arxiv_2610_37630.skCycleClose_eq_sum`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 4.3
  (`\label{subsec:sk-colorful}`, `\eqref{eq:sk-path-close}`–`\eqref{eq:sk-cycle-close}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset
open scoped BigOperators

section ClosingSumsAndPieces

/-- Total weight $p_{aa'}(S)$ of colorful paths between $a < a'$ in $A^+$ with outside colors $S$.
-/
noncomputable def skPathClose {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (a a' : enlargedSet A) (S : Finset (Fin (2 * L))) : ℝ :=
  if a.1 < a'.1 ∧ 1 ≤ S.card then
    ∑ j : OutsideVertex N A, skPathTable hM h ω A χ a S j * augPairWeight hM h ω (Fin.succ j.1) a'.1
  else 0
lemma skPathClose_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ)
    (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (a a' : enlargedSet A)
    (S : Finset (Fin (2 * L))) : skPathClose hM h ω A χ a a' S = if a.1 < a'.1 ∧ 1 ≤ S.card then
      ∑ j : OutsideVertex N A,
        skPathTable hM h ω A χ a S j * augPairWeight hM h ω (Fin.succ j.1) a'.1 else 0 := by
  unfold skPathClose; rfl
/-- Total weight $q_a(S)$ of colorful cycles meeting $A^+$ only at $a$ with outside colors $S$. -/
noncomputable def skReturnClose {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) : ℝ :=
  if 2 ≤ S.card then
    (∑ j : OutsideVertex N A,
      skPathTable hM h ω A χ a S j * augPairWeight hM h ω (Fin.succ j.1) a.1) / 2
  else 0
lemma skReturnClose_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) : skReturnClose hM h ω A χ a S =
      if 2 ≤ S.card then (∑ j : OutsideVertex N A,
        skPathTable hM h ω A χ a S j * augPairWeight hM h ω (Fin.succ j.1) a.1) / 2 else 0 := by
  unfold skReturnClose; rfl
/-- Total weight $\zeta(S)$ of colorful cycles contained in $A^c$ with outside color set $S$. -/
noncomputable def skCycleClose {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (S : Finset (Fin (2 * L))) : ℝ :=
  if 3 ≤ S.card then
    (∑ r ∈ Finset.univ.filter (fun r : OutsideVertex N A ↦ χ r ∈ S), ∑ j : OutsideVertex N A,
      skCyclePathTable hM h ω A χ r S j *
        augPairWeight hM h ω (Fin.succ j.1) (Fin.succ r.1)) / (2 * (S.card : ℝ))
  else 0
lemma skCycleClose_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ)
    (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (S : Finset (Fin (2 * L))) :
    skCycleClose hM h ω A χ S = if 3 ≤ S.card then
      (∑ r ∈ Finset.univ.filter (fun r : OutsideVertex N A ↦ χ r ∈ S), ∑ j : OutsideVertex N A,
        skCyclePathTable hM h ω A χ r S j *
          augPairWeight hM h ω (Fin.succ j.1) (Fin.succ r.1)) / (2 * (S.card : ℝ)) else 0 := by
  unfold skCycleClose; rfl
/-- Colorful path pieces in $\mathscr P_A$ between endpoints $a, a' \in A^+$ with outside colors
$S$. -/
noncomputable def colorfulPathPiecesBetween {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (a a' : enlargedSet A) (S : Finset (Fin (2 * L))) :
    Finset (Finset (AugEdge N)) := by
  classical exact (pathPieces N A).filter fun Q ↦ IsColorfulAugGraph A χ Q ∧
    augColorSet A χ Q = S ∧ augUsedVertices Q ∩ enlargedSet A = {a.1, a'.1}
@[simp] lemma mem_colorfulPathPiecesBetween_iff {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (a a' : enlargedSet A) (S : Finset (Fin (2 * L)))
    (Q : Finset (AugEdge N)) : Q ∈ colorfulPathPiecesBetween A χ a a' S ↔ Q ∈ pathPieces N A ∧
      IsColorfulAugGraph A χ Q ∧ augColorSet A χ Q = S ∧
      augUsedVertices Q ∩ enlargedSet A = {a.1, a'.1} := by
  unfold colorfulPathPiecesBetween; classical simp
/-- Colorful cycle pieces in $\mathscr C_A$ meeting $A^+$ solely at $a$ with outside colors $S$. -/
noncomputable def colorfulAnchoredCyclePieces {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (a : enlargedSet A) (S : Finset (Fin (2 * L))) :
    Finset (Finset (AugEdge N)) := by
  classical exact (cyclePieces N A).filter fun Q ↦
    IsColorfulAugGraph A χ Q ∧ augColorSet A χ Q = S ∧ augUsedVertices Q ∩ enlargedSet A = {a.1}
@[simp] lemma mem_colorfulAnchoredCyclePieces_iff {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (a : enlargedSet A) (S : Finset (Fin (2 * L)))
    (Q : Finset (AugEdge N)) : Q ∈ colorfulAnchoredCyclePieces A χ a S ↔ Q ∈ cyclePieces N A ∧
      IsColorfulAugGraph A χ Q ∧ augColorSet A χ Q = S ∧
      augUsedVertices Q ∩ enlargedSet A = {a.1} := by
  unfold colorfulAnchoredCyclePieces; classical simp
/-- Colorful cycle pieces in $\mathscr C_A$ contained entirely in $A^c$ with outside colors $S$. -/
noncomputable def colorfulOutsideCyclePieces {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (S : Finset (Fin (2 * L))) : Finset (Finset (AugEdge N)) := by
  classical exact (cyclePieces N A).filter fun Q ↦
    IsColorfulAugGraph A χ Q ∧ augColorSet A χ Q = S ∧ augUsedVertices Q ∩ enlargedSet A = ∅
@[simp] lemma mem_colorfulOutsideCyclePieces_iff {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (S : Finset (Fin (2 * L))) (Q : Finset (AugEdge N)) :
    Q ∈ colorfulOutsideCyclePieces A χ S ↔ Q ∈ cyclePieces N A ∧ IsColorfulAugGraph A χ Q ∧
      augColorSet A χ Q = S ∧ augUsedVertices Q ∩ enlargedSet A = ∅ := by
  unfold colorfulOutsideCyclePieces; classical simp
private lemma augPieceWeight_pathWalkEdges {M : MixedSpinOrders} (hM : M.IsSK) {N ℓ : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (v : Fin (ℓ + 1) → Fin (N + 1)) (hinj : Function.Injective v) :
    augPieceWeight hM h ω (pathWalkEdges v hinj) =
      ∏ j : Fin ℓ, augPairWeight hM h ω (v j.castSucc) (v j.succ) := by
  let f : Fin ℓ → AugEdge N := fun j ↦
    mkAugEdge (hinj.ne (Fin.ne_of_val_ne (by simp : (j.castSucc : ℕ) ≠ j.succ)))
  have hcard : (Finset.univ.image f).card = ℓ := by
    rw [← pathWalkEdges_def v hinj, card_pathWalkEdges]
  have hf_inj := Finset.injOn_of_card_image_eq (by rw [hcard, Finset.card_univ, Fintype.card_fin])
  rw [augPieceWeight_def, pathWalkEdges_def, Finset.prod_image hf_inj]
  exact Finset.prod_congr rfl fun j _ ↦ (augPairWeight_of_ne hM h ω _).symm
private def stdModNext {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (t : Fin ℓ) : Fin ℓ :=
  ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
private lemma stdModNext_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (t : Fin ℓ) : t ≠ stdModNext hℓ t := by
  intro h; have hv := congrArg Fin.val h; dsimp [stdModNext] at hv
  by_cases hlt : t.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show t.1 + 1 = ℓ by omega, Nat.mod_self] at hv; omega
private lemma cycleNext_edge_injective {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : Function.Injective fun j : Fin ℓ ↦
    mkAugEdge ((Fin.succ_injective ℓ).ne (cycleNext_ne_self hℓ j)) := by
  let f : Fin ℓ → AugEdge ℓ := fun j ↦
    mkAugEdge ((Fin.succ_injective ℓ).ne (cycleNext_ne_self hℓ j))
  have hcard : (Finset.univ.image f).card = ℓ := by
    rw [← cycleWalkEdges_def hℓ Fin.succ (Fin.succ_injective ℓ), card_cycleWalkEdges]
  have hinj := Finset.injOn_of_card_image_eq (by rw [hcard, Finset.card_univ, Fintype.card_fin])
  exact fun x y hxy ↦ hinj (by simp) (by simp) hxy
private lemma cycleNext_bijective {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : Function.Bijective (cycleNext hℓ) := by
  refine (Fintype.bijective_iff_surjective_and_card (cycleNext hℓ)).mpr ⟨fun k ↦ ?_, rfl⟩
  have hdeg := augDegree_cycleWalkEdges hℓ Fin.succ (Fin.succ_injective ℓ) k
  rw [augDegree_def, cycleWalkEdges_def, Finset.filter_image, Finset.card_image_of_injective _
    (cycleNext_edge_injective hℓ)] at hdeg
  let S := Finset.univ.filter fun j : Fin ℓ ↦
    Fin.succ k ∈ (mkAugEdge ((Fin.succ_injective ℓ).ne (cycleNext_ne_self hℓ j))).1
  have hce : (S.erase k).card = 1 := by rw [Finset.card_erase_of_mem (by simp [S]), hdeg]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hce
  obtain ⟨hjk, hjS⟩ := Finset.mem_erase.mp (hj ▸ Finset.mem_singleton_self j)
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_mkAugEdge_iff,
    Fin.succ_inj] at hjS
  exact ⟨j, (hjS.resolve_left hjk.symm).symm⟩
private lemma cycleNext_orbit_surjective {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Function.Surjective (fun t : Fin ℓ ↦ ((cycleNext hℓ)^[t.1]) ⟨0, by omega⟩) := by
  classical
  let g := cycleNext hℓ; let z : Fin ℓ := ⟨0, by omega⟩; have hg_bij := cycleNext_bijective hℓ
  let orb : Finset (Fin ℓ) := Finset.univ.image fun t : Fin ℓ ↦ (g^[t.1]) z
  have hz_orb : z ∈ orb := Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩
  have hpow_ℓ : (g^[ℓ]) z ∈ orb := by
    obtain ⟨a, b, hab, heq⟩ : ∃ a b : Fin (ℓ + 1), a < b ∧ (g^[a.1]) z = (g^[b.1]) z := by
      by_contra hdist; push Not at hdist
      have hle := Fintype.card_le_of_injective (fun a : Fin (ℓ + 1) ↦ (g^[a.1]) z) fun a b h ↦
        (lt_trichotomy a b).elim (fun hlt ↦ absurd h (hdist a b hlt))
          (fun he ↦ he.elim id fun hgt ↦ absurd h.symm (hdist b a hgt))
      simp at hle
    have hsh := congrArg (g^[ℓ - b.1]) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show ℓ - b.1 + b.1 = ℓ by have := b.isLt; omega] at hsh
    exact Finset.mem_image.mpr ⟨⟨ℓ - b.1 + a.1, by have := b.isLt; omega⟩, Finset.mem_univ _, hsh⟩
  have hg_maps : ∀ x ∈ orb, g x ∈ orb := fun x hx ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    rw [← Function.iterate_succ_apply' g, Nat.succ_eq_add_one]
    exact if hlt : t.1 + 1 < ℓ then Finset.mem_image.mpr ⟨⟨t.1 + 1, hlt⟩, Finset.mem_univ _, rfl⟩
      else by rw [show t.1 + 1 = ℓ by omega]; exact hpow_ℓ
  have hg_iff : ∀ x : Fin ℓ, g x ∈ orb ↔ x ∈ orb := by
    have hcard_img : (orb.image g).card = orb.card := Finset.card_image_of_injective _ hg_bij.1
    have heq := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hg_maps) (by omega)
    exact fun x ↦ ⟨fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (heq ▸ hx); exact hg_bij.1 hyx ▸ hy, hg_maps x⟩
  let ef : Fin ℓ → AugEdge ℓ := fun j ↦
    mkAugEdge ((Fin.succ_injective ℓ).ne (cycleNext_ne_self hℓ j))
  let Q₀ := cycleWalkEdges hℓ Fin.succ (Fin.succ_injective ℓ); let H₁ := orb.image ef
  have hH₁_sub : H₁ ⊆ Q₀ := by
    dsimp [H₁, Q₀]; rw [cycleWalkEdges_def]; exact Finset.image_subset_image (Finset.subset_univ _)
  have hdeg_H₁ : ∀ u ∈ outsideSet (∅ : Finset (Fin ℓ)), u ∈ augUsedVertices H₁ →
      augDegree H₁ u = 2 := fun u _ hu ↦ by
    obtain ⟨e, he, hue⟩ := (mem_augUsedVertices_iff H₁ u).mp hu
    obtain ⟨j₀, hj₀_orb, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨k, rfl⟩ : ∃ k : Fin ℓ, u = Fin.succ k := by
      rcases (mem_mkAugEdge_iff _).mp hue with rfl | rfl <;> exact ⟨_, rfl⟩
    have hk_orb : k ∈ orb := ((mem_mkAugEdge_iff _).mp hue).elim
      (fun h1 ↦ Fin.succ_injective ℓ h1 ▸ hj₀_orb)
      (fun h2 ↦ by rw [Fin.succ_injective ℓ h2]; exact hg_maps j₀ hj₀_orb)
    have hfilt : H₁.filter (fun e' ↦ Fin.succ k ∈ e'.1) = Q₀.filter (fun e' ↦ Fin.succ k ∈ e'.1) :=
      Finset.Subset.antisymm (Finset.filter_subset_filter _ hH₁_sub) fun e' he' ↦ by
        obtain ⟨he'Q, hk_e'⟩ := Finset.mem_filter.mp he'
        dsimp [Q₀] at he'Q; rw [cycleWalkEdges_def] at he'Q
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he'Q
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ef ?_, hk_e'⟩
        exact ((mem_mkAugEdge_iff _).mp hk_e').elim (fun h1 ↦ Fin.succ_injective ℓ h1 ▸ hk_orb)
          (fun h2 ↦ (hg_iff j).mp (by dsimp [g]; rw [← Fin.succ_injective ℓ h2]; exact hk_orb))
    rw [augDegree_def, hfilt, ← augDegree_def]
    exact augDegree_cycleWalkEdges hℓ Fin.succ (Fin.succ_injective ℓ) k
  obtain ⟨𝒬, ⟨h𝒬_sub, _, h𝒬_cov, _⟩, _⟩ := existsUnique_piece_decomposition ∅ H₁ hdeg_H₁
  obtain ⟨Q₁, hQ₁_mem, _⟩ := Finset.mem_biUnion.mp
    (h𝒬_cov ▸ Finset.mem_image_of_mem ef hz_orb : ef z ∈ 𝒬.biUnion id)
  have hQ₁_sub_H₁ : Q₁ ⊆ H₁ := fun e he ↦ h𝒬_cov ▸ Finset.mem_biUnion.mpr ⟨Q₁, hQ₁_mem, he⟩
  have hQ₀_cyc : Q₀ ∈ pathPieces ℓ ∅ ∪ cyclePieces ℓ ∅ :=
    Finset.mem_union_right _ ((mem_cyclePieces_iff ∅ Q₀).mpr (isCyclePiece_iff ∅ Q₀ |>.mpr
      ⟨ℓ, hℓ, Fin.succ, Fin.succ_injective ℓ, by
        rw [show (Finset.univ.image (Fin.succ (n := ℓ))) ∩ enlargedSet ∅ = ∅ by
          ext x; simp [enlargedSet_def]]; simp, rfl⟩))
  have hQ₁_eq_Q₀ := piece_subset_piece_eq (h𝒬_sub hQ₁_mem) hQ₀_cyc (hQ₁_sub_H₁.trans hH₁_sub)
  have hH₁_eq_Q₀ := Finset.Subset.antisymm hH₁_sub (hQ₁_eq_Q₀ ▸ hQ₁_sub_H₁)
  have horb_card : orb.card = ℓ := by
    have hc := congrArg Finset.card hH₁_eq_Q₀
    rwa [Finset.card_image_of_injective _ (cycleNext_edge_injective hℓ), card_cycleWalkEdges] at hc
  have horb_univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ orb) (by simp [horb_card])
  exact fun y ↦ Finset.mem_image.mp (horb_univ ▸ Finset.mem_univ y) |>.imp fun _ ht ↦ ht.2
private noncomputable def cycleOrbitEquiv {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : Fin ℓ ≃ Fin ℓ :=
  Equiv.ofBijective (fun t : Fin ℓ ↦ ((cycleNext hℓ)^[t.1]) ⟨0, by omega⟩)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨cycleNext_orbit_surjective hℓ, rfl⟩)
private lemma cycleNext_cycleOrbitEquiv {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (t : Fin ℓ) :
    cycleNext hℓ (cycleOrbitEquiv hℓ t) = cycleOrbitEquiv hℓ (stdModNext hℓ t) := by
  dsimp [cycleOrbitEquiv, stdModNext]
  rw [← Function.iterate_succ_apply' (cycleNext hℓ), Nat.succ_eq_add_one]
  by_cases hlt : t.1 + 1 < ℓ
  · simp [Nat.mod_eq_of_lt hlt]
  · rw [show t.1 + 1 = ℓ by omega, Nat.mod_self, Function.iterate_zero_apply]
    obtain ⟨s, hs⟩ := cycleNext_orbit_surjective hℓ ((cycleNext hℓ)^[ℓ] ⟨0, by omega⟩)
    dsimp only at hs; by_cases hs0 : s.1 = 0
    · simpa [hs0] using hs.symm
    · have hprev : ((cycleNext hℓ)^[s.1 - 1]) ⟨0, by omega⟩ =
          ((cycleNext hℓ)^[ℓ - 1]) ⟨0, by omega⟩ := (cycleNext_bijective hℓ).1 (by
        rw [← Function.iterate_succ_apply' (cycleNext hℓ), Nat.succ_eq_add_one,
          show s.1 - 1 + 1 = s.1 by omega, ← Function.iterate_succ_apply' (cycleNext hℓ),
          Nat.succ_eq_add_one, show ℓ - 1 + 1 = ℓ by omega, hs])
      have hv := congrArg Fin.val ((cycleOrbitEquiv hℓ).injective hprev :
        (⟨s.1 - 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩)
      dsimp at hv; omega
private noncomputable def stdCycleWalkEdges {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) : Finset (AugEdge N) :=
  cycleWalkEdges hℓ (v ∘ (cycleOrbitEquiv hℓ).symm) (hinj.comp (cycleOrbitEquiv hℓ).symm.injective)
private lemma stdCycleWalkEdges_eq_image {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) : stdCycleWalkEdges hℓ v hinj =
      Finset.univ.image fun t : Fin ℓ ↦ mkAugEdge (hinj.ne (stdModNext_ne_self hℓ t)) := by
  unfold stdCycleWalkEdges; rw [cycleWalkEdges_def]; ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨(cycleOrbitEquiv hℓ).symm j, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨cycleOrbitEquiv hℓ t, ?_⟩⟩
  · rw [← hj]; apply Subtype.ext
    have hstep := cycleNext_cycleOrbitEquiv hℓ ((cycleOrbitEquiv hℓ).symm j)
    rw [Equiv.apply_symm_apply] at hstep; simp [mkAugEdge_val, hstep]
  · rw [← ht]; apply Subtype.ext; simp [mkAugEdge_val, cycleNext_cycleOrbitEquiv]
private lemma stdCycleWalkEdges_congr {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) {v₁ v₂ : Fin ℓ → Fin (N + 1)}
    (hinj₁ : Function.Injective v₁) (hinj₂ : Function.Injective v₂) (hv : v₁ = v₂) :
    stdCycleWalkEdges hℓ v₁ hinj₁ = stdCycleWalkEdges hℓ v₂ hinj₂ := by subst hv; rfl
private lemma pathWalkEdges_congr {N ℓ : ℕ} {v₁ v₂ : Fin (ℓ + 1) → Fin (N + 1)}
    (hinj₁ : Function.Injective v₁) (hinj₂ : Function.Injective v₂) (hv : v₁ = v₂) :
    pathWalkEdges v₁ hinj₁ = pathWalkEdges v₂ hinj₂ := by subst hv; rfl
private lemma card_stdCycleWalkEdges {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) : (stdCycleWalkEdges hℓ v hinj).card = ℓ :=
  card_cycleWalkEdges hℓ _ _
private lemma augUsedVertices_stdCycleWalkEdges {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) :
    augUsedVertices (stdCycleWalkEdges hℓ v hinj) = Finset.univ.image v := by
  unfold stdCycleWalkEdges; rw [augUsedVertices_cycleWalkEdges]; ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨(cycleOrbitEquiv hℓ).symm j, hj⟩,
    fun ⟨t, ht⟩ ↦ ⟨cycleOrbitEquiv hℓ t, by simpa using ht⟩⟩
private lemma augDegree_stdCycleWalkEdges {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) (t : Fin ℓ) :
    augDegree (stdCycleWalkEdges hℓ v hinj) (v t) = 2 := by
  simpa [stdCycleWalkEdges] using augDegree_cycleWalkEdges hℓ (v ∘ (cycleOrbitEquiv hℓ).symm)
    (hinj.comp (cycleOrbitEquiv hℓ).symm.injective) (cycleOrbitEquiv hℓ t)
private lemma mem_cyclePieces_iff_std {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) :
    Q ∈ cyclePieces N A ↔ ∃ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
      (hinj : Function.Injective v),
        ((Finset.univ.image v) ∩ enlargedSet A).card ≤ 1 ∧ Q = stdCycleWalkEdges hℓ v hinj := by
  rw [mem_cyclePieces_iff, isCyclePiece_iff]
  refine ⟨fun ⟨ℓ, hℓ, w, hwinj, hcap, hQ⟩ ↦ ⟨ℓ, hℓ, w ∘ cycleOrbitEquiv hℓ,
    hwinj.comp (cycleOrbitEquiv hℓ).injective, ?_, ?_⟩, fun ⟨ℓ, hℓ, v, hinj, hcap, hQ⟩ ↦
    ⟨ℓ, hℓ, v ∘ (cycleOrbitEquiv hℓ).symm, hinj.comp (cycleOrbitEquiv hℓ).symm.injective, ?_, hQ⟩⟩
  · have himg : Finset.univ.image (w ∘ cycleOrbitEquiv hℓ) = Finset.univ.image w := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨cycleOrbitEquiv hℓ t, ht⟩,
        fun ⟨j, hj⟩ ↦ ⟨(cycleOrbitEquiv hℓ).symm j, by simpa using hj⟩⟩
    rwa [himg]
  · unfold stdCycleWalkEdges
    have hcomp : (w ∘ cycleOrbitEquiv hℓ) ∘ (cycleOrbitEquiv hℓ).symm = w := by ext j; simp
    simpa [hcomp] using hQ
  · rw [← augUsedVertices_cycleWalkEdges hℓ _ (hinj.comp (cycleOrbitEquiv hℓ).symm.injective)]
    change (augUsedVertices (stdCycleWalkEdges hℓ v hinj) ∩ enlargedSet A).card ≤ 1
    rwa [augUsedVertices_stdCycleWalkEdges]
private lemma augPieceWeight_stdCycleWalkEdges {M : MixedSpinOrders} (hM : M.IsSK) {N ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (h : ℝ) (ω : Interaction M N → ℝ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) : augPieceWeight hM h ω (stdCycleWalkEdges hℓ v hinj) =
      ∏ t : Fin ℓ, augPairWeight hM h ω (v t) (v (stdModNext hℓ t)) := by
  let f : Fin ℓ → AugEdge N := fun t ↦ mkAugEdge (hinj.ne (stdModNext_ne_self hℓ t))
  have hcard : (Finset.univ.image f).card = ℓ := by
    rw [← stdCycleWalkEdges_eq_image hℓ v hinj]; exact card_stdCycleWalkEdges hℓ v hinj
  have hf_inj := Finset.injOn_of_card_image_eq (by rw [hcard, Finset.card_univ, Fintype.card_fin])
  rw [augPieceWeight_def, stdCycleWalkEdges_eq_image, Finset.prod_image hf_inj]
  exact Finset.prod_congr rfl fun t _ ↦ (augPairWeight_of_ne hM h ω _).symm
private def hasAugPair {N : ℕ} (H : Finset (AugEdge N)) (u v : Fin (N + 1)) : Prop :=
  ∃ huv : u ≠ v, mkAugEdge huv ∈ H
private lemma hasAugPair_comm {N : ℕ} {H : Finset (AugEdge N)} {u v : Fin (N + 1)} :
    hasAugPair H u v ↔ hasAugPair H v u :=
  ⟨fun ⟨h, he⟩ ↦ ⟨h.symm, mkAugEdge_comm h ▸ he⟩, fun ⟨h, he⟩ ↦ ⟨h.symm, mkAugEdge_comm h ▸ he⟩⟩
private lemma unique_neighbor_of_augDegree_one {N : ℕ} {H : Finset (AugEdge N)}
    {u y₁ y₂ : Fin (N + 1)} (hdeg : augDegree H u = 1) (hy₁ : hasAugPair H u y₁)
    (hy₂ : hasAugPair H u y₂) : y₁ = y₂ := by
  obtain ⟨huy₁, hy₁⟩ := hy₁; obtain ⟨huy₂, hy₂⟩ := hy₂
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (augDegree_def H u ▸ hdeg)
  have h1 : mkAugEdge huy₁ = e := Finset.mem_singleton.mp
    (he ▸ Finset.mem_filter.mpr ⟨hy₁, (mem_mkAugEdge_iff huy₁).mpr (Or.inl rfl)⟩)
  have h2 : mkAugEdge huy₂ = e := Finset.mem_singleton.mp
    (he ▸ Finset.mem_filter.mpr ⟨hy₂, (mem_mkAugEdge_iff huy₂).mpr (Or.inl rfl)⟩)
  exact ((mkAugEdge_eq_iff huy₁ huy₂).mp (h1.trans h2.symm)).elim And.right fun ⟨c, _⟩ ↦
    absurd c huy₂
private lemma mem_pair_of_augDegree_two {N : ℕ} {H : Finset (AugEdge N)} {u x y z : Fin (N + 1)}
    (hdeg : augDegree H u = 2) (hxy : x ≠ y) (hx : hasAugPair H u x) (hy : hasAugPair H u y)
    (hz : hasAugPair H u z) : z = x ∨ z = y := by
  obtain ⟨hux, hx⟩ := hx; obtain ⟨huy, hy⟩ := hy; obtain ⟨huz, hz⟩ := hz
  have hne_e : mkAugEdge hux ≠ mkAugEdge huy := fun h ↦
    ((mkAugEdge_eq_iff hux huy).mp h).elim (fun ⟨_, h2⟩ ↦ hxy h2) fun ⟨h1, _⟩ ↦ huy h1
  have hsub : ({mkAugEdge hux, mkAugEdge huy} : Finset (AugEdge N)) ⊆
      H.filter (fun e ↦ u ∈ e.1) := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact Finset.mem_filter.mpr ⟨hx, (mem_mkAugEdge_iff hux).mpr (Or.inl rfl)⟩
    · exact Finset.mem_singleton.mp he' ▸ Finset.mem_filter.mpr
        ⟨hy, (mem_mkAugEdge_iff huy).mpr (Or.inl rfl)⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [← augDegree_def, hdeg, Finset.card_pair hne_e])
  rcases Finset.mem_insert.mp (heq ▸ Finset.mem_filter.mpr
    ⟨hz, (mem_mkAugEdge_iff huz).mpr (Or.inl rfl)⟩) with h1 | h2
  · exact ((mkAugEdge_eq_iff huz hux).mp h1).elim (fun ⟨_, r⟩ ↦ Or.inl r) fun ⟨c, _⟩ ↦ absurd c hux
  · exact ((mkAugEdge_eq_iff huz huy).mp (Finset.mem_singleton.mp h2)).elim (fun ⟨_, r⟩ ↦ Or.inr r)
      fun ⟨c, _⟩ ↦ absurd c huy
private lemma hasAugPair_pathWalk {N ℓ : ℕ} (v : Fin (ℓ + 1) → Fin (N + 1))
    (hinj : Function.Injective v) (j : Fin ℓ) :
    hasAugPair (pathWalkEdges v hinj) (v j.castSucc) (v j.succ) :=
  ⟨hinj.ne (Fin.ne_of_val_ne (by simp)), by
    rw [pathWalkEdges_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
private lemma pathWalk_eq_of_edges_eq {N ℓ : ℕ} (hℓ : 1 ≤ ℓ) {v₁ v₂ : Fin (ℓ + 1) → Fin (N + 1)}
    (hinj₁ : Function.Injective v₁) (hinj₂ : Function.Injective v₂)
    (hedges : pathWalkEdges v₁ hinj₁ = pathWalkEdges v₂ hinj₂) (h0 : v₁ 0 = v₂ 0) : v₁ = v₂ := by
  have hall : ∀ t : ℕ, (ht : t < ℓ + 1) → v₁ ⟨t, ht⟩ = v₂ ⟨t, ht⟩ := fun t ↦ by
    induction t using Nat.strong_induction_on with | ind t ih =>
    intro ht; rcases t with _ | _ | t'
    · exact h0
    · have he₁ := hasAugPair_pathWalk v₁ hinj₁ ⟨0, hℓ⟩
      have he₂ := hasAugPair_pathWalk v₂ hinj₂ ⟨0, hℓ⟩
      change hasAugPair _ (v₂ 0) _ at he₂; rw [← hedges, ← h0] at he₂
      exact unique_neighbor_of_augDegree_one (augDegree_pathWalkEdges_zero hℓ v₁ hinj₁) he₁ he₂
    · have ht0 := ih t' (by omega) (by omega); have ht1 := ih (t' + 1) (by omega) (by omega)
      let k : Fin (ℓ + 1) := ⟨t' + 1, by omega⟩
      have hdeg2 := augDegree_pathWalkEdges_internal v₁ hinj₁ (k := k)
        (Fin.ne_of_val_ne (by dsimp [k]; omega)) (Fin.ne_of_val_ne (by dsimp [k, Fin.last]; omega))
      have hnext₂ : hasAugPair (pathWalkEdges v₁ hinj₁) (v₁ k) (v₂ ⟨t' + 2, ht⟩) := by
        have he := hasAugPair_pathWalk v₂ hinj₂ ⟨t' + 1, by omega⟩
        change hasAugPair _ (v₂ k) (v₂ ⟨t' + 2, ht⟩) at he; rwa [← hedges, ← ht1] at he
      exact (mem_pair_of_augDegree_two hdeg2
        (fun h ↦ absurd (congrArg Fin.val (hinj₁ h)) (by dsimp; omega))
        (hasAugPair_comm.mp (hasAugPair_pathWalk v₁ hinj₁ ⟨t', by omega⟩))
        (hasAugPair_pathWalk v₁ hinj₁ ⟨t' + 1, by omega⟩) hnext₂).elim
        (fun hb ↦ absurd (congrArg Fin.val (hinj₂ (ht0.symm.trans hb.symm))) (by dsimp; omega))
        Eq.symm
  funext k; exact hall k.1 k.isLt
private lemma pathWalkEdges_rev {N ℓ : ℕ} (v : Fin (ℓ + 1) → Fin (N + 1))
    (hinj : Function.Injective v) :
    pathWalkEdges (v ∘ Fin.rev) (hinj.comp Fin.rev_injective) = pathWalkEdges v hinj := by
  refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) (by simp)
  rw [pathWalkEdges_def] at he ⊢; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
  refine Finset.mem_image.mpr ⟨Fin.rev j, Finset.mem_univ _, Subtype.ext ?_⟩
  have h1 : Fin.rev j.castSucc = (Fin.rev j).succ := by ext; simp [Fin.rev]; omega
  have h2 : Fin.rev j.succ = (Fin.rev j).castSucc := by ext; simp [Fin.rev]
  simp [mkAugEdge_val, h1, h2, Finset.pair_comm]
private lemma hasAugPair_stdCycleWalk {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) (t : Fin ℓ) :
    hasAugPair (stdCycleWalkEdges hℓ v hinj) (v t) (v (stdModNext hℓ t)) :=
  ⟨hinj.ne (stdModNext_ne_self hℓ t), by
    rw [stdCycleWalkEdges_eq_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
private lemma stdCycleWalk_eq_of_eq_zero_one {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) {v₁ v₂ : Fin ℓ → Fin (N + 1)}
    (hinj₁ : Function.Injective v₁) (hinj₂ : Function.Injective v₂)
    (hedges : stdCycleWalkEdges hℓ v₁ hinj₁ = stdCycleWalkEdges hℓ v₂ hinj₂)
    (h0 : v₁ ⟨0, by omega⟩ = v₂ ⟨0, by omega⟩) (h1 : v₁ ⟨1, by omega⟩ = v₂ ⟨1, by omega⟩) :
    v₁ = v₂ := by
  have hall : ∀ t : ℕ, (ht : t < ℓ) → v₁ ⟨t, ht⟩ = v₂ ⟨t, ht⟩ := fun t ↦ by
    induction t using Nat.strong_induction_on with | ind t ih =>
    intro ht; rcases t with _ | _ | t'
    · exact h0
    · exact h1
    · have ht0 := ih t' (by omega) (by omega); have ht1 := ih (t' + 1) (by omega) (by omega)
      let k : Fin ℓ := ⟨t' + 1, by omega⟩
      have hm1 : stdModNext hℓ ⟨t', by omega⟩ = k := by
        ext; simp [stdModNext, k, Nat.mod_eq_of_lt (show t' + 1 < ℓ by omega)]
      have hm2 : stdModNext hℓ k = ⟨t' + 2, ht⟩ := by ext; simp [stdModNext, k, Nat.mod_eq_of_lt ht]
      have hprev : hasAugPair (stdCycleWalkEdges hℓ v₁ hinj₁) (v₁ k) (v₁ ⟨t', by omega⟩) := by
        have he := hasAugPair_stdCycleWalk hℓ v₁ hinj₁ ⟨t', by omega⟩
        rw [hm1] at he; exact hasAugPair_comm.mp he
      have hnext₁ : hasAugPair (stdCycleWalkEdges hℓ v₁ hinj₁) (v₁ k) (v₁ ⟨t' + 2, ht⟩) := by
        have he := hasAugPair_stdCycleWalk hℓ v₁ hinj₁ k; rwa [hm2] at he
      have hnext₂ : hasAugPair (stdCycleWalkEdges hℓ v₁ hinj₁) (v₁ k) (v₂ ⟨t' + 2, ht⟩) := by
        have he := hasAugPair_stdCycleWalk hℓ v₂ hinj₂ k; rwa [hm2, ← hedges, ← ht1] at he
      exact (mem_pair_of_augDegree_two (augDegree_stdCycleWalkEdges hℓ v₁ hinj₁ k)
        (fun h ↦ absurd (congrArg Fin.val (hinj₁ h)) (by dsimp; omega)) hprev hnext₁ hnext₂).elim
        (fun hb ↦ absurd (congrArg Fin.val (hinj₂ (ht0.symm.trans hb.symm))) (by dsimp; omega))
        Eq.symm
  funext k; exact hall k.1 k.isLt
private def cycleShift {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (k t : Fin ℓ) : Fin ℓ :=
  ⟨(k.1 + t.1) % ℓ, Nat.mod_lt _ (by omega)⟩
private lemma cycleShift_injective {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (k : Fin ℓ) :
    Function.Injective (cycleShift hℓ k) := by
  intro t₁ t₂ h; have hv := congrArg Fin.val h; dsimp [cycleShift] at hv
  have := t₁.isLt; have := t₂.isLt; have := k.isLt
  by_cases c1 : k.1 + t₁.1 < ℓ <;> by_cases c2 : k.1 + t₂.1 < ℓ
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; ext; omega
  · rw [Nat.mod_eq_of_lt c1, show k.1 + t₂.1 = (k.1 + t₂.1 - ℓ) + ℓ by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt c2, show k.1 + t₁.1 = (k.1 + t₁.1 - ℓ) + ℓ by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show k.1 + t₁.1 = (k.1 + t₁.1 - ℓ) + ℓ by omega,
      show k.1 + t₂.1 = (k.1 + t₂.1 - ℓ) + ℓ by omega, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; ext; omega
private lemma stdCycleWalkEdges_shift {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) (k : Fin ℓ) :
    stdCycleWalkEdges hℓ (v ∘ cycleShift hℓ k) (hinj.comp (cycleShift_injective hℓ k)) =
      stdCycleWalkEdges hℓ v hinj := by
  refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_)
    (by rw [card_stdCycleWalkEdges, card_stdCycleWalkEdges])
  rw [stdCycleWalkEdges_eq_image] at he ⊢; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
  refine Finset.mem_image.mpr ⟨cycleShift hℓ k t, Finset.mem_univ _, Subtype.ext ?_⟩
  have hstep : cycleShift hℓ k (stdModNext hℓ t) = stdModNext hℓ (cycleShift hℓ k t) := by
    ext; dsimp [cycleShift, stdModNext]
    rw [Nat.add_mod k.1, Nat.mod_mod, ← Nat.add_mod, ← add_assoc]
    conv_rhs => rw [Nat.add_mod ((k.1 + t.1) % ℓ) 1 ℓ, Nat.mod_mod, ← Nat.add_mod]
  simp [mkAugEdge_val, hstep]
private def cycleRefl {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (t : Fin ℓ) : Fin ℓ :=
  ⟨(ℓ - t.1) % ℓ, Nat.mod_lt _ (by omega)⟩
private lemma cycleRefl_involutive {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : Function.Involutive (cycleRefl hℓ) :=
  fun t ↦ by
    ext; dsimp [cycleRefl]; by_cases ht0 : t.1 = 0
    · simp [ht0]
    · rw [Nat.mod_eq_of_lt (show ℓ - t.1 < ℓ by omega),
        show ℓ - (ℓ - t.1) = t.1 by have := t.isLt; omega, Nat.mod_eq_of_lt t.isLt]
private lemma stdCycleWalkEdges_refl {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) :
    stdCycleWalkEdges hℓ (v ∘ cycleRefl hℓ) (hinj.comp (cycleRefl_involutive hℓ).injective) =
      stdCycleWalkEdges hℓ v hinj := by
  refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_)
    (by rw [card_stdCycleWalkEdges, card_stdCycleWalkEdges])
  rw [stdCycleWalkEdges_eq_image] at he ⊢; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
  let s := cycleRefl hℓ (stdModNext hℓ t)
  refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, Subtype.ext ?_⟩
  have hstep : stdModNext hℓ s = cycleRefl hℓ t := by
    ext; dsimp [s, cycleRefl, stdModNext]; by_cases hlt : t.1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show ℓ - (t.1 + 1) < ℓ by omega),
        show ℓ - (t.1 + 1) + 1 = ℓ - t.1 by omega]
    · rw [show t.1 = ℓ - 1 by have := t.isLt; omega, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self,
        Nat.sub_zero, Nat.mod_self, zero_add, show ℓ - (ℓ - 1) = 1 by omega]
  simp [mkAugEdge_val, s, hstep, Finset.pair_comm]
private lemma stdCycleWalk_eq_or_refl_of_eq_zero {N ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {v₁ v₂ : Fin ℓ → Fin (N + 1)}
    (hinj₁ : Function.Injective v₁) (hinj₂ : Function.Injective v₂)
    (hedges : stdCycleWalkEdges hℓ v₁ hinj₁ = stdCycleWalkEdges hℓ v₂ hinj₂)
    (h0 : v₁ ⟨0, by omega⟩ = v₂ ⟨0, by omega⟩) : v₂ = v₁ ∨ v₂ = v₁ ∘ cycleRefl hℓ := by
  let z0 : Fin ℓ := ⟨0, by omega⟩; let z1 : Fin ℓ := ⟨1, by omega⟩
  let zlast : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hm0 : stdModNext hℓ z0 = z1 :=
    Fin.ext (by dsimp [stdModNext, z0, z1]; exact Nat.mod_eq_of_lt (by omega))
  have hml : stdModNext hℓ zlast = z0 :=
    Fin.ext (by dsimp [stdModNext, zlast, z0]; rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self])
  have he_fwd : hasAugPair (stdCycleWalkEdges hℓ v₁ hinj₁) (v₁ z0) (v₁ z1) := by
    have he := hasAugPair_stdCycleWalk hℓ v₁ hinj₁ z0; rwa [hm0] at he
  have he_bwd : hasAugPair (stdCycleWalkEdges hℓ v₁ hinj₁) (v₁ z0) (v₁ zlast) := by
    have he := hasAugPair_stdCycleWalk hℓ v₁ hinj₁ zlast
    rw [hml] at he; exact hasAugPair_comm.mp he
  have he_v2 : hasAugPair (stdCycleWalkEdges hℓ v₁ hinj₁) (v₁ z0) (v₂ z1) := by
    have he := hasAugPair_stdCycleWalk hℓ v₂ hinj₂ z0; rwa [hm0, ← hedges, ← h0] at he
  rcases mem_pair_of_augDegree_two (augDegree_stdCycleWalkEdges hℓ v₁ hinj₁ z0)
    (fun h ↦ absurd (congrArg Fin.val (hinj₁ h)) (by dsimp [z1, zlast]; omega))
    he_fwd he_bwd he_v2 with h1 | hl
  · exact Or.inl (stdCycleWalk_eq_of_eq_zero_one hℓ hinj₁ hinj₂ hedges h0 h1.symm).symm
  · right
    have hrefl_0 : (v₁ ∘ cycleRefl hℓ) z0 = v₂ z0 := by simpa [cycleRefl, z0] using h0
    have hrefl_1 : (v₁ ∘ cycleRefl hℓ) z1 = v₂ z1 := by
      have hr1 : cycleRefl hℓ z1 = zlast :=
        Fin.ext (by dsimp [cycleRefl, z1, zlast]; exact Nat.mod_eq_of_lt (by omega))
      simpa [hr1] using hl.symm
    exact (stdCycleWalk_eq_of_eq_zero_one hℓ (hinj₁.comp (cycleRefl_involutive hℓ).injective) hinj₂
      ((stdCycleWalkEdges_refl hℓ v₁ hinj₁).trans hedges) hrefl_0 hrefl_1).symm
private noncomputable def allColorfulOutsideWalks {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (s : ℕ) (S : Finset (Fin (2 * L))) :
    Finset (Fin (s + 1) → OutsideVertex N A) := by
  classical exact Finset.univ.filter fun u ↦ Function.Injective u ∧ Finset.univ.image (χ ∘ u) = S
private lemma mem_allColorfulOutsideWalks_iff {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (s : ℕ) (S : Finset (Fin (2 * L)))
    (u : Fin (s + 1) → OutsideVertex N A) :
    u ∈ allColorfulOutsideWalks A χ s S ↔ Function.Injective u ∧ Finset.univ.image (χ ∘ u) = S := by
  unfold allColorfulOutsideWalks; classical simp
private lemma comp_mem_allColorfulOutsideWalks {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    {χ : SKColoring N A L} {s : ℕ} {S : Finset (Fin (2 * L))} {u : Fin (s + 1) → OutsideVertex N A}
    (hu : u ∈ allColorfulOutsideWalks A χ s S) {σ : Fin (s + 1) → Fin (s + 1)}
    (hσ : Function.Bijective σ) : u ∘ σ ∈ allColorfulOutsideWalks A χ s S := by
  obtain ⟨hinj, himg⟩ := (mem_allColorfulOutsideWalks_iff A χ s S u).mp hu
  refine (mem_allColorfulOutsideWalks_iff A χ s S _).mpr ⟨hinj.comp hσ.1, ?_⟩
  rw [← himg]; ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨σ t, ht⟩, fun ⟨t, ht⟩ ↦ let ⟨t', ht'⟩ := hσ.2 t; ⟨t', ht' ▸ ht⟩⟩
private lemma sum_skOutsideTailWalks {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (s : ℕ) (S : Finset (Fin (2 * L))) (F : (Fin (s + 1) → OutsideVertex N A) → ℝ) :
    (∑ j : OutsideVertex N A, ∑ u ∈ skOutsideTailWalks A χ s S j, F u) =
      ∑ u ∈ allColorfulOutsideWalks A χ s S, F u := by
  classical
  rw [← Finset.sum_fiberwise (s := allColorfulOutsideWalks A χ s S) (g := fun u ↦ u (Fin.last s))]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr (by
    ext u
    simp only [Finset.mem_filter, mem_allColorfulOutsideWalks_iff, mem_skOutsideTailWalks_iff]
    tauto) (fun _ _ ↦ rfl)
private lemma sum_skPathTable_mul {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) {s : ℕ}
    {S : Finset (Fin (2 * L))} (hS : S.card = s + 1) (a : enlargedSet A) (x : Fin (N + 1)) :
    (∑ j : OutsideVertex N A,
      skPathTable hM h ω A χ a S j * augPairWeight hM h ω (Fin.succ j.1) x) =
      ∑ u ∈ allColorfulOutsideWalks A χ s S,
        skOutsidePathWalkWeight hM h ω a u *
          augPairWeight hM h ω (Fin.succ (u (Fin.last s)).1) x := by
  rw [← sum_skOutsideTailWalks]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [skPathTable_eq_walk_sum hM h ω A χ s hS a j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [((mem_skOutsideTailWalks_iff A χ s S j u).mp hu).2.1]
private lemma sum_skOutsideWalks {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (s : ℕ)
    (S : Finset (Fin (2 * L))) (F : (Fin (s + 1) → OutsideVertex N A) → ℝ) :
    (∑ r ∈ Finset.univ.filter (fun r : OutsideVertex N A ↦ χ r ∈ S),
      ∑ j : OutsideVertex N A, ∑ u ∈ skOutsideWalks A χ s r S j, F u) =
      ∑ u ∈ allColorfulOutsideWalks A χ s S, F u := by
  classical
  have hmaps : Set.MapsTo (fun u : Fin (s + 1) → OutsideVertex N A ↦ u 0)
    (allColorfulOutsideWalks A χ s S : Set _)
    (Finset.univ.filter (fun r : OutsideVertex N A ↦ χ r ∈ S) : Set _) := fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((mem_allColorfulOutsideWalks_iff A χ s S u).mp hu).2 ▸
        Finset.mem_image_of_mem (χ ∘ u) (Finset.mem_univ 0)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_fiberwise (s := (allColorfulOutsideWalks A χ s S).filter (fun u ↦ u 0 = r))
    (g := fun u ↦ u (Fin.last s))]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr (by
    ext u; simp only [Finset.mem_filter, mem_allColorfulOutsideWalks_iff, mem_skOutsideWalks_iff]
    tauto) (fun _ _ ↦ rfl)
private def toOutsideVertex {N : ℕ} {A : Finset (Fin N)} (x : Fin (N + 1)) (hx : x ∈ outsideSet A) :
    OutsideVertex N A :=
  ⟨x.pred (fun h0 ↦ zero_notMem_outsideSet A (h0 ▸ hx)), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    (succ_mem_outsideSet_iff A _).mp (by simpa [Fin.succ_pred] using hx)⟩⟩
@[simp] private lemma succ_toOutsideVertex {N : ℕ} {A : Finset (Fin N)} (x : Fin (N + 1))
    (hx : x ∈ outsideSet A) : Fin.succ (toOutsideVertex x hx).1 = x :=
  Fin.succ_pred x (fun h0 ↦ zero_notMem_outsideSet A (h0 ▸ hx))
private def mkOutsideWalk {N m : ℕ} {A : Finset (Fin N)} (f : Fin m → Fin (N + 1))
    (hf : ∀ t, f t ∈ outsideSet A) : Fin m → OutsideVertex N A := fun t ↦
  toOutsideVertex (f t) (hf t)
private lemma mkOutsideWalk_injective {N m : ℕ} {A : Finset (Fin N)} {f : Fin m → Fin (N + 1)}
    (hf : ∀ t, f t ∈ outsideSet A) (hfinj : Function.Injective f) :
    Function.Injective (mkOutsideWalk f hf) := fun t₁ t₂ ht ↦ by
  have hs := congrArg (fun x : OutsideVertex N A ↦ Fin.succ x.1) ht
  dsimp [mkOutsideWalk] at hs; rw [succ_toOutsideVertex, succ_toOutsideVertex] at hs; exact hfinj hs
private lemma card_augOutsideVertices_of_colorful {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    {χ : SKColoring N A L} {S : Finset (Fin (2 * L))} {H : Finset (AugEdge N)}
    (hcol : IsColorfulAugGraph A χ H) (hS : augColorSet A χ H = S) :
    (augOutsideVertices A H).card = S.card := by
  rw [← hS, augColorSet_def, Finset.card_image_of_injOn ((isColorfulAugGraph_iff A χ H).mp hcol)]
private lemma colorful_of_augOutsideVertices_eq {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    {χ : SKColoring N A L} {s : ℕ} {S : Finset (Fin (2 * L))} (hS : S.card = s + 1)
    {u : Fin (s + 1) → OutsideVertex N A} (hu : u ∈ allColorfulOutsideWalks A χ s S)
    {H : Finset (AugEdge N)} (hout : augOutsideVertices A H = Finset.univ.image u) :
    IsColorfulAugGraph A χ H ∧ augColorSet A χ H = S := by
  obtain ⟨hinj, himg⟩ := (mem_allColorfulOutsideWalks_iff A χ s S u).mp hu
  have hcol : augColorSet A χ H = S := by rw [augColorSet_def, hout, Finset.image_image]; exact himg
  refine ⟨(isColorfulAugGraph_iff A χ H).mpr (Finset.injOn_of_card_image_eq ?_), hcol⟩
  rw [← augColorSet_def, hcol, hS, hout, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]
private lemma card_inter_enlarged_add_outside {N : ℕ} (A : Finset (Fin N))
    (U : Finset (Fin (N + 1))) : (U ∩ enlargedSet A).card + (U ∩ outsideSet A).card = U.card := by
  rw [← Finset.card_union_of_disjoint (Disjoint.mono inf_le_right inf_le_right
    (disjoint_enlargedSet_outsideSet A)), ← Finset.inter_union_distrib_left,
    enlargedSet_union_outsideSet, Finset.inter_univ]
private lemma sum_fiberwise_const_card {α β : Type*} [DecidableEq β] {W : Finset α} {T : Finset β}
    {f : {x // x ∈ W} → β} (hmaps : Set.MapsTo f (W.attach : Set _) (T : Set β)) {m : ℕ}
    (hfib : ∀ y ∈ T, (W.attach.filter (fun x ↦ f x = y)).card = m) (g : β → ℝ) :
    (∑ x ∈ W.attach, g (f x)) = (m : ℝ) * ∑ y ∈ T, g y := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, hfib y hy, nsmul_eq_mul]
private def extPathWalk {N s : ℕ} {A : Finset (Fin N)} (a a' : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) (k : Fin (s + 3)) : Fin (N + 1) :=
  if k.1 = 0 then a.1 else if hkl : k.1 < s + 2 then Fin.succ (u ⟨k.1 - 1, by omega⟩).1 else a'.1
@[simp] private lemma extPathWalk_zero {N s : ℕ} {A : Finset (Fin N)} (a a' : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) : extPathWalk a a' u 0 = a.1 := rfl
private lemma extPathWalk_mid {N s : ℕ} {A : Finset (Fin N)} (a a' : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) (t : Fin (s + 1)) :
    extPathWalk a a' u ⟨t.1 + 1, by omega⟩ = Fin.succ (u t).1 := by
  dsimp [extPathWalk]; simp [show t.1 + 1 < s + 2 by omega]
@[simp] private lemma extPathWalk_last {N s : ℕ} {A : Finset (Fin N)} (a a' : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) : extPathWalk a a' u (Fin.last (s + 2)) = a'.1 := by
  simp [extPathWalk, Fin.last]
private lemma extPathWalk_injective {N s : ℕ} {A : Finset (Fin N)} {a a' : enlargedSet A}
    (haa' : a.1 ≠ a'.1) {u : Fin (s + 1) → OutsideVertex N A} (hu : Function.Injective u) :
    Function.Injective (extPathWalk a a' u) := by
  intro k₁ k₂ h; dsimp [extPathWalk] at h
  by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
  · ext; omega
  · simp only [h10, h20, ↓reduceIte] at h; split_ifs at h
    · exact absurd (h ▸ a.2) (succ_notMem_enlargedSet_of_outsideVertex _)
    · exact absurd h haa'
  · simp only [h10, h20, ↓reduceIte] at h; split_ifs at h
    · exact absurd (h.symm ▸ a.2) (succ_notMem_enlargedSet_of_outsideVertex _)
    · exact absurd h.symm haa'
  · simp only [h10, h20, ↓reduceIte] at h
    by_cases h1l : k₁.1 < s + 2 <;> by_cases h2l : k₂.1 < s + 2 <;>
      simp only [h1l, h2l, ↓reduceDIte] at h
    · have hu_eq := congrArg Fin.val (hu (Subtype.ext (Fin.succ_injective N h)))
      dsimp at hu_eq; ext; omega
    · exact absurd (h.symm ▸ a'.2) (succ_notMem_enlargedSet_of_outsideVertex _)
    · exact absurd (h ▸ a'.2) (succ_notMem_enlargedSet_of_outsideVertex _)
    · ext; omega
private lemma augOutsideVertices_extPathWalk {N s : ℕ} {A : Finset (Fin N)} {a a' : enlargedSet A}
    (haa' : a.1 ≠ a'.1) {u : Fin (s + 1) → OutsideVertex N A} (hu : Function.Injective u) :
    augOutsideVertices A (pathWalkEdges (extPathWalk a a' u) (extPathWalk_injective haa' hu)) =
      Finset.univ.image u := by
  ext x; rw [mem_augOutsideVertices_iff, augUsedVertices_pathWalkEdges (by omega)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨⟨t.1 + 1, by omega⟩, ht ▸ extPathWalk_mid a a' u t⟩⟩
  dsimp [extPathWalk] at hk; split_ifs at hk
  · exact absurd (hk ▸ a.2) (succ_notMem_enlargedSet_of_outsideVertex x)
  · exact ⟨_, Subtype.ext (Fin.succ_injective N hk)⟩
  · exact absurd (hk ▸ a'.2) (succ_notMem_enlargedSet_of_outsideVertex x)
private lemma augPieceWeight_extPathWalk {M : MixedSpinOrders} (hM : M.IsSK) {N s : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) {A : Finset (Fin N)} (a a' : enlargedSet A) (haa' : a.1 ≠ a'.1)
    (u : Fin (s + 1) → OutsideVertex N A) (hu : Function.Injective u) :
    augPieceWeight hM h ω (pathWalkEdges (extPathWalk a a' u) (extPathWalk_injective haa' hu)) =
      skOutsidePathWalkWeight hM h ω a u *
        augPairWeight hM h ω (Fin.succ (u (Fin.last s)).1) a'.1 := by
  rw [augPieceWeight_pathWalkEdges, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  rw [skOutsidePathWalkWeight_def, skOutsideWalkWeight_def]; congr 1
  · congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
    change augPairWeight hM h ω (extPathWalk a a' u ⟨(t.castSucc).1 + 1, by omega⟩)
      (extPathWalk a a' u ⟨(t.succ).1 + 1, by omega⟩) = _
    rw [extPathWalk_mid, extPathWalk_mid]
  · change augPairWeight hM h ω (extPathWalk a a' u ⟨(Fin.last s).1 + 1, by omega⟩)
      (extPathWalk a a' u (Fin.last (s + 2))) = _
    rw [extPathWalk_mid, extPathWalk_last]
private lemma pathWalkEdges_inter_enlargedSet {N ℓ : ℕ} {A : Finset (Fin N)} (hℓ : 1 ≤ ℓ)
    {v : Fin (ℓ + 1) → Fin (N + 1)} (hinj : Function.Injective v) (hv0 : v 0 ∈ enlargedSet A)
    (hvl : v (Fin.last ℓ) ∈ enlargedSet A)
    (hvint : ∀ j : Fin (ℓ + 1), j ≠ 0 → j ≠ Fin.last ℓ → v j ∈ outsideSet A) :
    augUsedVertices (pathWalkEdges v hinj) ∩ enlargedSet A = {v 0, v (Fin.last ℓ)} := by
  ext x; rw [augUsedVertices_pathWalkEdges hℓ]
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨⟨k, hk⟩, hx⟩ ↦ ?_,
    fun hx ↦ hx.elim (fun h ↦ h ▸ ⟨⟨0, rfl⟩, hv0⟩) (fun h ↦ h ▸ ⟨⟨Fin.last ℓ, rfl⟩, hvl⟩)⟩
  by_cases hk0 : k = 0; · exact Or.inl (hk0 ▸ hk.symm)
  by_cases hkl : k = Fin.last ℓ; · exact Or.inr (hkl ▸ hk.symm)
  exact absurd (hk ▸ hx) ((mem_outsideSet_iff_notMem_enlargedSet A _).mp (hvint k hk0 hkl))
/-- For $a < a'$ in $A^+$ and $|S| \ge 1$, the path-closing formula $p_{aa'}(S)$ equals the sum of
augmented piece weights over `colorfulPathPiecesBetween A χ a a' S`. -/
theorem skPathClose_eq_sum {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    {a a' : enlargedSet A} (haa' : a.1 < a'.1) {S : Finset (Fin (2 * L))} (hS : 1 ≤ S.card) :
    skPathClose hM h ω A χ a a' S =
      ∑ Q ∈ colorfulPathPiecesBetween A χ a a' S, augPieceWeight hM h ω Q := by
  classical
  let s := S.card - 1; have hScard : S.card = s + 1 := by omega
  have hne : a.1 ≠ a'.1 := ne_of_lt haa'
  rw [skPathClose_def]; simp only [haa', hS, and_self, ↓reduceIte]
  rw [sum_skPathTable_mul hM h ω A χ hScard a a'.1]
  refine Finset.sum_bij (fun u hu ↦ pathWalkEdges (extPathWalk a a' u) (extPathWalk_injective hne
    ((mem_allColorfulOutsideWalks_iff A χ s S u).mp hu).1)) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq
    ↦ ?_) (fun Q hQ ↦ ?_) (fun u hu ↦ (augPieceWeight_extPathWalk hM h ω a a' hne u
    ((mem_allColorfulOutsideWalks_iff A χ s S u).mp hu).1).symm)
  · have hinj := ((mem_allColorfulOutsideWalks_iff A χ s S u).mp hu).1
    obtain ⟨hcol, hcs⟩ := colorful_of_augOutsideVertices_eq hScard hu
      (augOutsideVertices_extPathWalk hne hinj)
    have hint : ∀ k : Fin (s + 3), k ≠ 0 → k ≠ Fin.last (s + 2) →
        extPathWalk a a' u k ∈ outsideSet A := fun k hk0 hkl ↦ by
      have h1 : k.1 ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
      have h2 : k.1 < s + 2 :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun hl ↦ hkl (Fin.ext hl)
      simpa [extPathWalk, h1, h2] using succ_mem_outsideSet_of_outsideVertex _
    rw [mem_colorfulPathPiecesBetween_iff]; refine ⟨?_, hcol, hcs, ?_⟩
    · rw [mem_pathPieces_iff, isPathPiece_iff]
      exact ⟨s + 2, by omega, extPathWalk a a' u, extPathWalk_injective hne hinj,
        by simp, by simp, hint, rfl⟩
    · simpa using pathWalkEdges_inter_enlargedSet (by omega) (extPathWalk_injective hne hinj)
        (by simp) (by simp) hint
  · have hext := pathWalk_eq_of_edges_eq (by omega) _ _ heq (by simp)
    funext t; have ht := congrFun hext ⟨t.1 + 1, by omega⟩
    rw [extPathWalk_mid, extPathWalk_mid] at ht; exact Subtype.ext (Fin.succ_injective N ht)
  · obtain ⟨hp, hcol, hcs, henl⟩ := (mem_colorfulPathPiecesBetween_iff A χ a a' S Q).mp hQ
    obtain ⟨ℓ, hℓ, w₀, hwinj₀, hw0₀, hwl₀, hwint₀, rfl⟩ :=
      (isPathPiece_iff A Q).mp ((mem_pathPieces_iff A Q).mp hp)
    have hpair₀ := pathWalkEdges_inter_enlargedSet hℓ hwinj₀ hw0₀ hwl₀ hwint₀
    obtain ⟨w, hwinj, hw0, hwl, hwint, hw_edges⟩ : ∃ (w : Fin (ℓ + 1) → Fin (N + 1))
        (hwinj : Function.Injective w), w 0 = a.1 ∧ w (Fin.last ℓ) = a'.1 ∧
          (∀ j : Fin (ℓ + 1), j ≠ 0 → j ≠ Fin.last ℓ → w j ∈ outsideSet A) ∧
          pathWalkEdges w hwinj = pathWalkEdges w₀ hwinj₀ := by
      rcases Finset.mem_insert.mp (hpair₀ ▸ henl ▸ Finset.mem_insert_self _ _) with ha0 | hal
      · rcases Finset.mem_insert.mp (hpair₀ ▸ henl ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)) with ha'0 | ha'l
        · exact absurd (ha0.trans ha'0.symm) hne
        · exact ⟨w₀, hwinj₀, ha0.symm, (Finset.mem_singleton.mp ha'l).symm, hwint₀, rfl⟩
      · obtain hal := (Finset.mem_singleton.mp hal).symm
        rcases Finset.mem_insert.mp (henl ▸ hpair₀ ▸ Finset.mem_insert_self _ _) with h1 | h2
        · exact absurd (hwinj₀ (h1.trans hal.symm)) (Fin.ne_of_val_ne (by simp; omega))
        · refine ⟨w₀ ∘ Fin.rev, hwinj₀.comp Fin.rev_injective, by simpa using hal,
            by simpa using Finset.mem_singleton.mp h2, fun j hj0 hjl ↦ hwint₀ (Fin.rev j)
              (fun h ↦ hjl (Fin.rev_involutive.injective (by simpa using h)))
              (fun h ↦ hj0 (Fin.rev_involutive.injective (by simpa using h))),
            pathWalkEdges_rev w₀ hwinj₀⟩
    have hcard_out := card_augOutsideVertices A _ ▸ card_augOutsideVertices_of_colorful hcol hcs
    have htot := card_inter_enlarged_add_outside A (augUsedVertices (pathWalkEdges w₀ hwinj₀))
    rw [henl, Finset.card_pair hne, hcard_out, hScard, augUsedVertices_pathWalkEdges hℓ,
      Finset.card_image_of_injective _ hwinj₀, Finset.card_univ, Fintype.card_fin] at htot
    obtain rfl : ℓ = s + 2 := by omega
    let u := mkOutsideWalk (fun t : Fin (s + 1) ↦ w t.castSucc.succ) fun t ↦ hwint t.castSucc.succ
      (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne (Fin.castSucc_lt_last t).ne)
    have hu_inj : Function.Injective u :=
      mkOutsideWalk_injective _
        (hwinj.comp ((Fin.succ_injective _).comp (Fin.castSucc_injective _)))
    have hext_eq : extPathWalk a a' u = w := funext fun k ↦ by
      dsimp [extPathWalk, u, mkOutsideWalk]; split_ifs with hk0 hkl
      · exact hw0 ▸ congrArg w (Fin.ext hk0.symm)
      · rw [succ_toOutsideVertex]; exact congrArg w (Fin.ext (by dsimp; omega))
      · exact hwl ▸ congrArg w (Fin.ext (by dsimp [Fin.last]; omega))
    have hed_eq :=
      (pathWalkEdges_congr (extPathWalk_injective hne hu_inj) hwinj hext_eq).trans hw_edges
    have himg : Finset.univ.image (χ ∘ u) = S := by
      rw [← Finset.image_image, ← augOutsideVertices_extPathWalk hne hu_inj, hed_eq,
        ← augColorSet_def, hcs]
    exact ⟨u, (mem_allColorfulOutsideWalks_iff A χ s S u).mpr ⟨hu_inj, himg⟩, hed_eq⟩
private def extAnchoredWalk {N s : ℕ} {A : Finset (Fin N)} (a : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) : Fin (s + 2) → Fin (N + 1) :=
  Fin.cases a.1 fun t ↦ Fin.succ (u t).1
@[simp] private lemma extAnchoredWalk_zero {N s : ℕ} {A : Finset (Fin N)} (a : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) : extAnchoredWalk a u 0 = a.1 := Fin.cases_zero
@[simp] private lemma extAnchoredWalk_succ {N s : ℕ} {A : Finset (Fin N)} (a : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) (t : Fin (s + 1)) :
    extAnchoredWalk a u t.succ = Fin.succ (u t).1 := Fin.cases_succ t
private lemma extAnchoredWalk_injective {N s : ℕ} {A : Finset (Fin N)} (a : enlargedSet A)
    {u : Fin (s + 1) → OutsideVertex N A} (hu : Function.Injective u) :
    Function.Injective (extAnchoredWalk a u) := by
  intro k₁ k₂ h; cases k₁ using Fin.cases with
  | zero => cases k₂ using Fin.cases with
    | zero => rfl
    | succ t₂ =>
      simp only [extAnchoredWalk_zero, extAnchoredWalk_succ] at h
      exact absurd (h ▸ a.2) (succ_notMem_enlargedSet_of_outsideVertex (u t₂))
  | succ t₁ => cases k₂ using Fin.cases with
    | zero =>
      simp only [extAnchoredWalk_zero, extAnchoredWalk_succ] at h
      exact absurd (h.symm ▸ a.2) (succ_notMem_enlargedSet_of_outsideVertex (u t₁))
    | succ t₂ =>
      simp only [extAnchoredWalk_succ] at h
      exact congrArg Fin.succ (hu (Subtype.ext (Fin.succ_injective N h)))
private lemma augOutsideVertices_extAnchoredWalk {N s : ℕ} (hs : 1 ≤ s) {A : Finset (Fin N)}
    (a : enlargedSet A) {u : Fin (s + 1) → OutsideVertex N A} (hu : Function.Injective u) :
    augOutsideVertices A (stdCycleWalkEdges (by omega : 3 ≤ s + 2) (extAnchoredWalk a u)
      (extAnchoredWalk_injective a hu)) = Finset.univ.image u := by
  ext x; rw [mem_augOutsideVertices_iff, augUsedVertices_stdCycleWalkEdges]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨t.succ, by simp [ht]⟩⟩
  cases k using Fin.cases with
  | zero => exact absurd (hk ▸ a.2) (succ_notMem_enlargedSet_of_outsideVertex x)
  | succ t => exact ⟨t, Subtype.ext (Fin.succ_injective N (by simpa using hk))⟩
private lemma augPieceWeight_extAnchoredWalk {M : MixedSpinOrders} (hM : M.IsSK) {N s : ℕ}
    (hs : 1 ≤ s) (h : ℝ) (ω : Interaction M N → ℝ) {A : Finset (Fin N)} (a : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) (hu : Function.Injective u) :
    augPieceWeight hM h ω (stdCycleWalkEdges (by omega : 3 ≤ s + 2) (extAnchoredWalk a u)
      (extAnchoredWalk_injective a hu)) =
      skOutsidePathWalkWeight hM h ω a u *
        augPairWeight hM h ω (Fin.succ (u (Fin.last s)).1) a.1 := by
  let hℓ : 3 ≤ s + 2 := by omega
  rw [augPieceWeight_stdCycleWalkEdges, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  rw [skOutsidePathWalkWeight_def, skOutsideWalkWeight_def]
  have h1 : stdModNext hℓ 0 = (0 : Fin (s + 1)).succ := Fin.ext (by dsimp [stdModNext])
  have hl_eq : (Fin.last (s + 1) : Fin (s + 2)) = (Fin.last s).succ := rfl
  have hl : stdModNext hℓ (Fin.last (s + 1)) = 0 := Fin.ext (by simp [stdModNext, Fin.last])
  have hmid : (∏ t : Fin s, augPairWeight hM h ω (extAnchoredWalk a u t.castSucc.succ)
      (extAnchoredWalk a u (stdModNext hℓ t.castSucc.succ))) =
      ∏ t : Fin s, augPairWeight hM h ω (Fin.succ (u t.castSucc).1) (Fin.succ (u t.succ).1) :=
    Finset.prod_congr rfl fun t _ ↦ by
      have hm : stdModNext hℓ t.castSucc.succ = t.succ.succ :=
        Fin.ext (by dsimp [stdModNext]; exact Nat.mod_eq_of_lt (by omega))
      rw [hm, extAnchoredWalk_succ, extAnchoredWalk_succ]
  rw [h1, extAnchoredWalk_zero, extAnchoredWalk_succ, hmid, ← hl_eq, hl, extAnchoredWalk_zero,
    hl_eq, extAnchoredWalk_succ, mul_assoc]
private lemma len_eq_of_stdCycleWalkEdges_colorful {N ℓ : ℕ} {A : Finset (Fin N)} {L : ℕ}
    {χ : SKColoring N A L} {S : Finset (Fin (2 * L))} (hℓ : 3 ≤ ℓ) {w : Fin ℓ → Fin (N + 1)}
    (hwinj : Function.Injective w) (hcol : IsColorfulAugGraph A χ (stdCycleWalkEdges hℓ w hwinj))
    (hcs : augColorSet A χ (stdCycleWalkEdges hℓ w hwinj) = S) :
    (augUsedVertices (stdCycleWalkEdges hℓ w hwinj) ∩ enlargedSet A).card + S.card = ℓ := by
  have hcard_out := card_augOutsideVertices A _ ▸ card_augOutsideVertices_of_colorful hcol hcs
  have htot := card_inter_enlarged_add_outside A (augUsedVertices (stdCycleWalkEdges hℓ w hwinj))
  rw [hcard_out] at htot
  rw [augUsedVertices_stdCycleWalkEdges] at htot ⊢
  rwa [Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin] at htot
private lemma three_le_enlarged_add_color_of_mem_cyclePieces {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    {χ : SKColoring N A L} {S : Finset (Fin (2 * L))} {Q : Finset (AugEdge N)}
    (hc : Q ∈ cyclePieces N A) (hcol : IsColorfulAugGraph A χ Q) (hcs : augColorSet A χ Q = S) :
    3 ≤ (augUsedVertices Q ∩ enlargedSet A).card + S.card ∧
      (augUsedVertices Q ∩ enlargedSet A).card ≤ 1 := by
  obtain ⟨ℓ, hℓ, w, hwinj, hcap, rfl⟩ := (mem_cyclePieces_iff_std A Q).mp hc
  have htot := len_eq_of_stdCycleWalkEdges_colorful hℓ hwinj hcol hcs
  rw [augUsedVertices_stdCycleWalkEdges] at htot ⊢; exact ⟨by omega, hcap⟩
/-- For every $a \in A^+$ and $S \subseteq [2L]$, the return-closing formula $q_a(S)$ equals the
sum of augmented piece weights over `colorfulAnchoredCyclePieces A χ a S`. -/
theorem skReturnClose_eq_sum {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ) (ω : Interaction M
    N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (a : enlargedSet A) (S : Finset (Fin
    (2 * L))) : skReturnClose hM h ω A χ a S = ∑ Q ∈ colorfulAnchoredCyclePieces A χ a S,
    augPieceWeight hM h ω Q := by
  classical
  rw [skReturnClose_def]; by_cases hS2 : 2 ≤ S.card
  · simp only [hS2, ↓reduceIte]
    let s := S.card - 1; have hs1 : 1 ≤ s := by omega
    have hℓ : 3 ≤ s + 2 := by omega
    have hScard : S.card = s + 1 := by omega
    let W := allColorfulOutsideWalks A χ s S
    let cyc : {u // u ∈ W} → Finset (AugEdge N) := fun u ↦ stdCycleWalkEdges hℓ (extAnchoredWalk a
      u.1) (extAnchoredWalk_injective a ((mem_allColorfulOutsideWalks_iff A χ s S u.1).mp u.2).1)
    have hrw : (∑ j : OutsideVertex N A, skPathTable hM h ω A χ a S j * augPairWeight hM h ω
      (Fin.succ j.1) a.1) = ∑ u ∈ W.attach, augPieceWeight hM h ω (cyc u) := by
      rw [sum_skPathTable_mul hM h ω A χ hScard a a.1, ← Finset.sum_attach W]
      exact Finset.sum_congr rfl fun u _ ↦ (augPieceWeight_extAnchoredWalk hM hs1 h ω a u.1
        ((mem_allColorfulOutsideWalks_iff A χ s S u.1).mp u.2).1).symm
    have hmaps : Set.MapsTo cyc (W.attach : Set _)
        (colorfulAnchoredCyclePieces A χ a S : Set _) := fun u _ ↦ by
      have hinj := ((mem_allColorfulOutsideWalks_iff A χ s S u.1).mp u.2).1
      obtain ⟨hcol, hcs⟩ := colorful_of_augOutsideVertices_eq hScard u.2
        (augOutsideVertices_extAnchoredWalk hs1 a hinj)
      have henl : (Finset.univ.image (extAnchoredWalk a u.1)) ∩ enlargedSet A = {a.1} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        refine ⟨fun ⟨⟨k, hk⟩, hx⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨⟨0, by simp⟩, a.2⟩⟩
        cases k using Fin.cases with
        | zero => exact hk.symm
        | succ t =>
          have hk' : Fin.succ (u.1 t).1 = x := by simpa using hk
          exact absurd (hk' ▸ hx) (succ_notMem_enlargedSet_of_outsideVertex (u.1 t))
      rw [Finset.mem_coe, mem_colorfulAnchoredCyclePieces_iff]; refine ⟨?_, hcol, hcs, ?_⟩
      · rw [mem_cyclePieces_iff_std]; exact ⟨s + 2, hℓ, extAnchoredWalk a u.1,
          extAnchoredWalk_injective a hinj, by rw [henl, Finset.card_singleton], rfl⟩
      · dsimp [cyc]; rwa [augUsedVertices_stdCycleWalkEdges]
    suffices hfib : ∀ Q ∈ colorfulAnchoredCyclePieces A χ a S,
        (W.attach.filter (fun u ↦ cyc u = Q)).card = 2 by
      rw [hrw, sum_fiberwise_const_card hmaps hfib]; ring
    intro Q hQ
    obtain ⟨hc, hcol, hcs, henl⟩ := (mem_colorfulAnchoredCyclePieces_iff A χ a S Q).mp hQ
    obtain ⟨ℓ', hℓ', w₀, hwinj₀, _, rfl⟩ := (mem_cyclePieces_iff_std A Q).mp hc
    have htot := len_eq_of_stdCycleWalkEdges_colorful hℓ' hwinj₀ hcol hcs
    rw [henl, Finset.card_singleton, hScard] at htot; obtain rfl : ℓ' = s + 2 := by omega
    have hhℓ : hℓ' = hℓ := Subsingleton.elim _ _; subst hhℓ
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (show a.1 ∈ Finset.univ.image w₀ by
      rw [← augUsedVertices_stdCycleWalkEdges hℓ' w₀ hwinj₀]
      exact (Finset.mem_inter.mp (henl ▸ Finset.mem_singleton_self a.1)).1)
    let w := w₀ ∘ cycleShift hℓ' k₀
    have hwinj : Function.Injective w := hwinj₀.comp (cycleShift_injective hℓ' k₀)
    have hw_edges := stdCycleWalkEdges_shift hℓ' w₀ hwinj₀ k₀
    have hw0 : w 0 = a.1 := by dsimp [w, cycleShift]; simpa [Nat.mod_eq_of_lt k₀.isLt] using hk₀
    have hw_out : ∀ t : Fin (s + 1), w t.succ ∈ outsideSet A := fun t ↦ by
      rw [mem_outsideSet_iff_notMem_enlargedSet]; intro htenl
      have hmem : w t.succ ∈ augUsedVertices (stdCycleWalkEdges hℓ' w₀ hwinj₀) ∩ enlargedSet A := by
        rw [← hw_edges, augUsedVertices_stdCycleWalkEdges]
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ t.succ), htenl⟩
      rw [henl, Finset.mem_singleton, ← hw0] at hmem; exact Fin.succ_ne_zero t (hwinj hmem)
    let u₀ := mkOutsideWalk (fun t : Fin (s + 1) ↦ w t.succ) hw_out
    have hu₀_inj := mkOutsideWalk_injective hw_out (hwinj.comp (Fin.succ_injective _))
    have hext_u₀ : extAnchoredWalk a u₀ = w :=
      funext fun k ↦ Fin.cases hw0.symm (fun t ↦ by simp [u₀, mkOutsideWalk]) k
    have hQ_u₀ := (stdCycleWalkEdges_congr hℓ' (extAnchoredWalk_injective a hu₀_inj) hwinj
      hext_u₀).trans hw_edges
    have hu₀_mem : u₀ ∈ W := (mem_allColorfulOutsideWalks_iff A χ s S u₀).mpr ⟨hu₀_inj, by
      rw [← Finset.image_image, ← augOutsideVertices_extAnchoredWalk hs1 a hu₀_inj, hQ_u₀, ←
        augColorSet_def, hcs]⟩
    have hrefl_ext : extAnchoredWalk a (u₀ ∘ Fin.rev) = extAnchoredWalk a u₀ ∘ cycleRefl hℓ' := by
      funext k; cases k using Fin.cases with
      | zero => simp [cycleRefl]
      | succ t =>
        have hr : cycleRefl hℓ' t.succ = (Fin.rev t).succ := Fin.ext (by
          dsimp [cycleRefl, Fin.rev]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        simp [hr]
    have hu₀_rev_mem : u₀ ∘ Fin.rev ∈ W := comp_mem_allColorfulOutsideWalks hu₀_mem
      Fin.rev_bijective
    have hfib_eq : W.attach.filter (fun u ↦ cyc u = stdCycleWalkEdges hℓ' w₀ hwinj₀) = {⟨u₀,
      hu₀_mem⟩, ⟨u₀ ∘ Fin.rev, hu₀_rev_mem⟩} := by
      ext ⟨u, hu_m⟩; simp only [Finset.mem_filter, Finset.mem_attach, true_and,
        Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
      refine ⟨fun hcu ↦ ?_, fun h ↦ h.elim (fun hr ↦ hr ▸ hQ_u₀) fun hr ↦ ?_⟩
      · rcases stdCycleWalk_eq_or_refl_of_eq_zero hℓ' (extAnchoredWalk_injective a hu₀_inj) _
          (hQ_u₀.trans hcu.symm) (by simp) with h1 | h2
        · exact Or.inl (funext fun t ↦ Subtype.ext (Fin.succ_injective N
            (by simpa using congrFun h1 t.succ)))
        · rw [← hrefl_ext] at h2
          exact Or.inr (funext fun t ↦ Subtype.ext (Fin.succ_injective N
            (by simpa using congrFun h2 t.succ)))
      · subst hr; dsimp [cyc]
        exact (stdCycleWalkEdges_congr hℓ' _ _ hrefl_ext).trans ((stdCycleWalkEdges_refl hℓ'
          (extAnchoredWalk a u₀) (extAnchoredWalk_injective a hu₀_inj)).trans hQ_u₀)
    have hne_rev : (⟨u₀, hu₀_mem⟩ : {u // u ∈ W}) ≠ ⟨u₀ ∘ Fin.rev, hu₀_rev_mem⟩ := fun heq ↦ by
      have h0 := congrFun (congrArg Subtype.val heq) 0; dsimp [Fin.rev] at h0
      exact Fin.ne_of_val_ne (by simp; omega : (0 : ℕ) ≠ s) (hu₀_inj h0)
    rw [hfib_eq, Finset.card_pair hne_rev]
  · simp only [hS2, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    obtain ⟨hc, hcol, hcs, _⟩ := (mem_colorfulAnchoredCyclePieces_iff A χ a S Q).mp hQ
    have ⟨h3, h1⟩ := three_le_enlarged_add_color_of_mem_cyclePieces hc hcol hcs; omega
/-- For every $S \subseteq [2L]$, the outside cycle-closing formula $\zeta(S)$ equals the sum of
augmented piece weights over `colorfulOutsideCyclePieces A χ S`. -/
theorem skCycleClose_eq_sum {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ) (ω : Interaction M
    N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (S : Finset (Fin (2 * L))) :
    skCycleClose hM h ω A χ S = ∑ Q ∈ colorfulOutsideCyclePieces A χ S, augPieceWeight hM h ω Q :=
    by
  classical
  rw [skCycleClose_def]; by_cases hS3 : 3 ≤ S.card
  · simp only [hS3, ↓reduceIte]
    let s := S.card - 1; have hℓ : 3 ≤ s + 1 := by omega
    have hScard : S.card = s + 1 := by omega
    let W := allColorfulOutsideWalks A χ s S
    let outCyc : {u // u ∈ W} → Finset (AugEdge N) := fun u ↦ stdCycleWalkEdges hℓ
      (embedOutsideVertex ∘ u.1) (embedOutsideVertex.injective.comp
      ((mem_allColorfulOutsideWalks_iff A χ s S u.1).mp u.2).1)
    have hout_u : ∀ (u : Fin (s + 1) → OutsideVertex N A) (hinj : Function.Injective u),
        augOutsideVertices A (stdCycleWalkEdges hℓ (embedOutsideVertex ∘ u)
          (embedOutsideVertex.injective.comp hinj)) = Finset.univ.image u := fun u _ ↦ by
      ext x; rw [mem_augOutsideVertices_iff, augUsedVertices_stdCycleWalkEdges]; simp
    have hrw : (∑ r ∈ Finset.univ.filter (fun r : OutsideVertex N A ↦ χ r ∈ S), ∑ j : OutsideVertex
      N A, skCyclePathTable hM h ω A χ r S j * augPairWeight hM h ω (Fin.succ j.1) (Fin.succ r.1))
      = ∑ u ∈ W.attach, augPieceWeight hM h ω (outCyc u) := by
      symm; trans (∑ u ∈ W, (skOutsideWalkWeight hM h ω u *
          augPairWeight hM h ω (Fin.succ (u (Fin.last s)).1) (Fin.succ (u 0).1)))
      · rw [← Finset.sum_attach W]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [outCyc]; rw [augPieceWeight_stdCycleWalkEdges, Fin.prod_univ_castSucc]
        rw [skOutsideWalkWeight_def]; congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [show stdModNext hℓ t.castSucc = t.succ from
            Fin.ext (by dsimp [stdModNext]; exact Nat.mod_eq_of_lt (by omega))]; simp
        · rw [show stdModNext hℓ (Fin.last s) = 0 from Fin.ext
            (by dsimp [stdModNext, Fin.last]; rw [Nat.mod_self])]; simp
      · rw [← sum_skOutsideWalks]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [skCyclePathTable_eq_walk_sum hM h ω A χ s hScard r j, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u hu ↦ by
          obtain ⟨_, rfl, rfl, _⟩ := (mem_skOutsideWalks_iff A χ s r S j u).mp hu; rfl
    have hmaps : Set.MapsTo outCyc (W.attach : Set _)
        (colorfulOutsideCyclePieces A χ S : Set _) := fun u _ ↦ by
      have hinj := ((mem_allColorfulOutsideWalks_iff A χ s S u.1).mp u.2).1
      obtain ⟨hcol, hcs⟩ := colorful_of_augOutsideVertices_eq hScard u.2 (hout_u u.1 hinj)
      have henl : (Finset.univ.image (embedOutsideVertex ∘ u.1)) ∩ enlargedSet A = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Function.comp_apply, embedOutsideVertex_apply, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨t, rfl⟩; exact succ_notMem_enlargedSet_of_outsideVertex (u.1 t)
      rw [Finset.mem_coe, mem_colorfulOutsideCyclePieces_iff]; refine ⟨?_, hcol, hcs, ?_⟩
      · rw [mem_cyclePieces_iff_std]; exact ⟨s + 1, hℓ, embedOutsideVertex ∘ u.1,
          embedOutsideVertex.injective.comp hinj, by simp [henl], rfl⟩
      · dsimp [outCyc]; rwa [augUsedVertices_stdCycleWalkEdges]
    suffices hfib : ∀ Q ∈ colorfulOutsideCyclePieces A χ S,
        (W.attach.filter (fun u ↦ outCyc u = Q)).card = 2 * S.card by
      have hSc_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
      have hne0 : (2 * (S.card : ℝ)) ≠ 0 := by linarith
      rw [hrw, sum_fiberwise_const_card hmaps hfib, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ hne0]
    intro Q hQ
    obtain ⟨hc, hcol, hcs, henl⟩ := (mem_colorfulOutsideCyclePieces_iff A χ S Q).mp hQ
    obtain ⟨ℓ', hℓ', w, hwinj, _, rfl⟩ := (mem_cyclePieces_iff_std A Q).mp hc
    have htot := len_eq_of_stdCycleWalkEdges_colorful hℓ' hwinj hcol hcs
    rw [henl, Finset.card_empty, zero_add, hScard] at htot; obtain rfl : ℓ' = s + 1 := by omega
    have hhℓ : hℓ' = hℓ := Subsingleton.elim _ _; subst hhℓ
    have hw_out : ∀ t : Fin (s + 1), w t ∈ outsideSet A := fun t ↦
      (mem_outsideSet_iff_notMem_enlargedSet A _).mpr fun htenl ↦ Finset.notMem_empty (w t)
        (henl ▸ Finset.mem_inter.mpr ⟨by
          rw [augUsedVertices_stdCycleWalkEdges]
          exact Finset.mem_image_of_mem w (Finset.mem_univ t), htenl⟩)
    let u₀ := mkOutsideWalk w hw_out
    have hu₀_inj := mkOutsideWalk_injective hw_out hwinj
    let v₀ := embedOutsideVertex ∘ u₀
    have hv₀ : Function.Injective v₀ := embedOutsideVertex.injective.comp hu₀_inj
    have hQ_u₀ := stdCycleWalkEdges_congr hℓ' hv₀ hwinj (funext fun t ↦ succ_toOutsideVertex (w t)
      _)
    have hu₀_mem : u₀ ∈ W := (mem_allColorfulOutsideWalks_iff A χ s S u₀).mpr ⟨hu₀_inj, by
      rw [← Finset.image_image, ← hout_u u₀ hu₀_inj, hQ_u₀, ← augColorSet_def, hcs]⟩
    let actFn : Fin (s + 1) × Bool → (Fin (s + 1) → OutsideVertex N A) := fun p ↦ u₀ ∘ (if p.2 then
      cycleShift hℓ' p.1 ∘ cycleRefl hℓ' else cycleShift hℓ' p.1)
    have hact_memW : ∀ p, actFn p ∈ W := fun ⟨k, b⟩ ↦ comp_mem_allColorfulOutsideWalks hu₀_mem
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        split_ifs
        · exact (cycleShift_injective hℓ' k).comp (cycleRefl_involutive hℓ').injective
        · exact cycleShift_injective hℓ' k, rfl⟩)
    let act : Fin (s + 1) × Bool → {u // u ∈ W} := fun p ↦ ⟨actFn p, hact_memW p⟩
    have hact_inj : Function.Injective act := by
      rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
      have heq' : actFn (k₁, b₁) = actFn (k₂, b₂) := congrArg Subtype.val heq
      have h0_val : ∀ (k : Fin (s + 1)) (b : Bool), actFn (k, b) 0 = u₀ k := fun k b ↦ by
        cases b
        · dsimp [actFn, cycleShift]; congr 1; ext; simp [Nat.mod_eq_of_lt k.isLt]
        · dsimp [actFn, cycleRefl, cycleShift]; congr 1; ext
          simp [Nat.mod_self, Nat.mod_eq_of_lt k.isLt]
      have h0_eq : actFn (k₁, b₁) 0 = actFn (k₂, b₂) 0 := congrFun heq' 0
      rw [h0_val, h0_val] at h0_eq; obtain rfl : k₁ = k₂ := hu₀_inj h0_eq
      by_cases hb : b₁ = b₂; · subst hb; rfl
      exfalso
      have hrefl_eq : u₀ ∘ cycleShift hℓ' k₁ = (u₀ ∘ cycleShift hℓ' k₁) ∘ cycleRefl hℓ' := by
        cases b₁ <;> cases b₂ <;> first | exact absurd rfl hb | exact heq' | exact heq'.symm
      have hz1 := congrFun hrefl_eq ⟨1, by omega⟩; dsimp [cycleRefl] at hz1
      have hv := congrArg Fin.val ((hu₀_inj.comp (cycleShift_injective hℓ' k₁)) hz1)
      dsimp at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hfib_eq : W.attach.filter (fun u ↦ outCyc u = stdCycleWalkEdges hℓ' w hwinj) =
      Finset.univ.image act := by
      ext ⟨u, hu_m⟩; simp only [Finset.mem_filter, Finset.mem_attach, true_and,
        Finset.mem_image, Finset.mem_univ]
      refine ⟨fun hcu ↦ ?_, fun ⟨⟨k, b⟩, hkb⟩ ↦ ?_⟩
      · dsimp [outCyc] at hcu
        have hu_inj := ((mem_allColorfulOutsideWalks_iff A χ s S u).mp hu_m).1
        have himg_u : Finset.univ.image u = Finset.univ.image u₀ := by
          rw [← hout_u u hu_inj, hcu, ← hQ_u₀, hout_u u₀ hu₀_inj]
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (himg_u ▸ Finset.mem_image_of_mem u
          (Finset.mem_univ 0))
        have h0_eq : (v₀ ∘ cycleShift hℓ' k) ⟨0, by omega⟩ =
            (embedOutsideVertex ∘ u) ⟨0, by omega⟩ := by
          change Fin.succ (u₀ (cycleShift hℓ' k 0)).1 = Fin.succ (u 0).1
          rw [show cycleShift hℓ' k 0 = k from Fin.ext
            (by simp [cycleShift, Nat.mod_eq_of_lt k.isLt]), hk]
        have hed_sh := (stdCycleWalkEdges_shift hℓ' v₀ hv₀ k).trans (hQ_u₀.trans hcu.symm)
        rcases stdCycleWalk_eq_or_refl_of_eq_zero hℓ' _ _ hed_sh h0_eq with h1 | h2
        · exact ⟨(k, false), Subtype.ext (funext fun t ↦ embedOutsideVertex.injective (congrFun
            h1.symm t))⟩
        · exact ⟨(k, true), Subtype.ext (funext fun t ↦ embedOutsideVertex.injective (congrFun
            h2.symm t))⟩
      · rw [← hkb]; dsimp [outCyc, act, actFn]; cases b
        · exact (stdCycleWalkEdges_shift hℓ' v₀ hv₀ k).trans hQ_u₀
        · exact (stdCycleWalkEdges_refl hℓ' (v₀ ∘ cycleShift hℓ' k) (hv₀.comp (cycleShift_injective
            hℓ' k))).trans ((stdCycleWalkEdges_shift hℓ' v₀ hv₀ k).trans hQ_u₀)
    rw [hfib_eq, Finset.card_image_of_injective _ hact_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm, hScard]
  · simp only [hS3, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    obtain ⟨hc, hcol, hcs, henl⟩ := (mem_colorfulOutsideCyclePieces_iff A χ S Q).mp hQ
    have ⟨h3, _⟩ := three_le_enlarged_add_color_of_mem_cyclePieces hc hcol hcs
    rw [henl, Finset.card_empty, zero_add] at h3; omega

end ClosingSumsAndPieces

end Papers.arxiv_2610_37630
