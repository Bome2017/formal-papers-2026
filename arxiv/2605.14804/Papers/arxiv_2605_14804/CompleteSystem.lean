module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea C. Burgess, David A. Pike, Shahriyar
   Pourakbar-Saffar, "Uniquely 2-colourable 4-cycle decompositions", arXiv:2605.14804,
   https://arxiv.org/abs/2605.14804. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14804.ExclusivelyAlt
public import Papers.arxiv_2605_14804.FlowerAnchoring
public import Papers.arxiv_2605_14804.FlowerTables

import Mathlib.Tactic.FinCases

/-!
# Uniquely 2-Colourable 4-Cycle Systems (`thm: U24CS`) and Admissibility

This module constructs uniquely `2`-colourable `4`-cycle decompositions of `K_{8h+1}` for all
`h ≥ 6`, establishing Theorem `thm: U24CS` (`n ≥ 49`, `n ≡ 1 (mod 8)`), together with the
Section 1 admissibility characterization of `4`-cycle systems (`n ≡ 1 (mod 8)`).

## Main declarations

* `starPartGraph`, `starPartHom`: embedded `h`-partite graph `MG (fun _ ↦ 2)` on
  `V₀ ⊕ (Fin h × LPoint 2)`.
* `U24CSV`, `u24csCore`, `u24csPetal`, `u24csP0`, `u24csPsi`, `u24csDecomp`: explicit `4`-cycle
  decomposition of `completeGraph (U24CSV h)` for `6 ≤ h`.
* `u24csDecomp_isHDecomposition`, `u24csDecomp_isWeakDecompColoring`,
  `u24csDecomp_isUniquelyDecompColorable`.
* `four_cycle_system_admissible_iff`, `four_cycle_system_iff_mod_eight`.
* `exists_uniquely_two_colorable_four_cycle_system`,
  `exists_uniquely_two_colorable_four_cycle_system_fin`,
  `exists_uniquely_two_colorable_four_cycle_system_exact` (`thm: U24CS`).

## Source correspondence

`U2C4CD_-_arXiv_submission.tex` (`arXiv:2605.14804`):
* Section 1 (line 166): `four_cycle_system_admissible_iff`, `four_cycle_system_iff_mod_eight`.
* Section 1 & Section 3 (`thm: U24CS`, lines 363–366, 575–660): `u24csDecomp`,
  `u24csDecomp_isUniquelyDecompColorable`, `exists_uniquely_two_colorable_four_cycle_system`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14804

open SimpleGraph

section StarEmbedding

/-- Generic multipartite subgraph `G*` embedded on `V₀ ⊕ (Fin h × LPoint 2)`, containing all
edges between distinct parts `i₁ ≠ i₂`. -/
def starPartGraph (V₀ : Type*) (h : ℕ) : SimpleGraph (V₀ ⊕ (Fin h × LPoint 2)) where
  Adj u v := match u, v with
    | .inr (i₁, _), .inr (i₂, _) => i₁ ≠ i₂
    | _, _ => False
  symm := ⟨by
    rintro (_ | ⟨i₁, _⟩) (_ | ⟨i₂, _⟩) hadj
    · exact hadj
    · exact hadj
    · exact hadj
    · exact hadj.symm⟩
  loopless := ⟨by
    rintro (_ | ⟨i, _⟩) h
    · exact h
    · exact h rfl⟩

@[simp]
theorem starPartGraph_adj_inr_inr {V₀ : Type*} {h : ℕ} (i₁ i₂ : Fin h) (x₁ x₂ : LPoint 2) :
    (starPartGraph V₀ h).Adj (.inr (i₁, x₁)) (.inr (i₂, x₂)) ↔ i₁ ≠ i₂ := by rfl

@[simp]
theorem not_starPartGraph_adj_inl_left {V₀ : Type*} {h : ℕ} (a : V₀)
    (v : V₀ ⊕ (Fin h × LPoint 2)) : ¬ (starPartGraph V₀ h).Adj (.inl a) v := by
  rcases v with b | ⟨i, x⟩ <;> intro h <;> exact h

@[simp]
theorem not_starPartGraph_adj_inl_right {V₀ : Type*} {h : ℕ}
    (u : V₀ ⊕ (Fin h × LPoint 2)) (b : V₀) : ¬ (starPartGraph V₀ h).Adj u (.inl b) := by
  rcases u with a | ⟨i, x⟩ <;> intro h <;> exact h

/-- Graph embedding `MG (fun _ : Fin h ↦ 2) ↪g starPartGraph V₀ h`. -/
def starPartHom (V₀ : Type*) (h : ℕ) :
    MG (fun _ : Fin h ↦ 2) ↪g starPartGraph V₀ h where
  toFun p := .inr (p.1, p.2)
  inj' := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    cases Sum.inr.inj heq
    rfl
  map_rel_iff' := by rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩; rfl

@[simp]
theorem starPartHom_apply {V₀ : Type*} {h : ℕ} (p : Σ _ : Fin h, LPoint 2) :
    starPartHom V₀ h p = .inr (p.1, p.2) := by rfl

/-- Lift an `H`-decomposition of `MG (fun _ : Fin h ↦ 2)` along `starPartHom V₀ h` to
`starPartGraph V₀ h`. -/
theorem isHDecomposition_lift_star {V₀ : Type*} {h : ℕ} {ι W : Type*}
    {C : SimpleGraph W} {B : ι → (MG (fun _ : Fin h ↦ 2)).Subgraph}
    (hB : (MG (fun _ : Fin h ↦ 2)).IsHDecomposition C B) :
    (starPartGraph V₀ h).IsHDecomposition C
      (fun q ↦ (B q).map (starPartHom V₀ h).toHom) := by
  let c : Copy (MG (fun _ : Fin h ↦ 2)) (starPartGraph V₀ h) :=
    (starPartHom V₀ h).toHom.toCopy (starPartHom V₀ h).injective
  refine (isHDecomposition_iff).mpr ⟨?_, ?_, ?_⟩
  · intro q
    obtain ⟨eq⟩ := hB.iso q
    exact ⟨(c.isoSubgraphMap (B q)).symm.trans eq⟩
  · intro q₁ q₂ hne
    rw [SimpleGraph.disjoint_left]
    intro a b ha hb
    simp only [Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map] at ha hb
    obtain ⟨u₁, v₁, h1, rfl, rfl⟩ := ha
    obtain ⟨u₂, v₂, h2, hu, hv⟩ := hb
    have hu' : u₂ = u₁ := (starPartHom V₀ h).injective hu
    have hv' : v₂ = v₁ := (starPartHom V₀ h).injective hv
    rw [hu', hv'] at h2
    exact SimpleGraph.disjoint_left.mp (hB.pairwise_disjoint hne) u₁ v₁ h1 h2
  · refine le_antisymm (iSup_le fun q a b hab ↦ ?_) fun a b hab ↦ ?_
    · simp only [Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map] at hab
      obtain ⟨u, v, huv, rfl, rfl⟩ := hab
      exact (starPartHom V₀ h).map_rel_iff.mpr ((B q).adj_sub huv)
    · rcases a with a₀ | ⟨i₁, x₁⟩
      · exact (not_starPartGraph_adj_inl_left a₀ b hab).elim
      · rcases b with b₀ | ⟨i₂, x₂⟩
        · exact (not_starPartGraph_adj_inl_right _ b₀ hab).elim
        · have hadj : (MG (fun _ : Fin h ↦ 2)).Adj ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ :=
            (starPartGraph_adj_inr_inr i₁ i₂ x₁ x₂).mp hab
          have hcov : (⨆ q, (B q).spanningCoe).Adj ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ := by
            rw [hB.iSup_eq]; exact hadj
          obtain ⟨q, hq⟩ := iSup_adj.mp hcov
          rw [iSup_adj]
          exact ⟨q, ⟨i₁, x₁⟩, ⟨i₂, x₂⟩, hq, rfl, rfl⟩

/-- Weak-colouring characterization for a decomposition lifted via `starPartHom V₀ h`. -/
theorem isWeakDecompColoring_lift_star {V₀ : Type*} {h : ℕ} {ι α : Type*}
    {B : ι → (MG (fun _ : Fin h ↦ 2)).Subgraph} {φ : V₀ ⊕ (Fin h × LPoint 2) → α} :
    IsWeakDecompColoring (fun q ↦ (B q).map (starPartHom V₀ h).toHom) φ ↔
      IsWeakDecompColoring B (fun p ↦ φ (.inr (p.1, p.2))) := by
  simp only [isWeakDecompColoring_iff, Subgraph.map_verts]
  constructor
  · intro hw q
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ := hw q
    exact ⟨u, hu, v, hv, huv⟩
  · intro hw q
    obtain ⟨u, hu, v, hv, huv⟩ := hw q
    exact ⟨.inr (u.1, u.2), ⟨u, hu, rfl⟩, .inr (v.1, v.2), ⟨v, hv, rfl⟩, huv⟩

private lemma isMin_lpoint_bot {l : ℕ} (hl : 0 < l) :
    IsMin (⟨⟨0, hl⟩, 0, 0⟩ : LPoint l) := fun y _ ↦ by
  rw [LPoint.le_iff]
  change (LPoint.equivFin l ⟨⟨0, hl⟩, 0, 0⟩).val ≤ (LPoint.equivFin l y).val
  rw [LPoint.equivFin_apply]
  have h0 : (⟨0, hl⟩ : Fin l).val = 0 := rfl
  have h2 : (0 : Fin 2).val = 0 := rfl
  rw [h0, h2]
  exact Nat.zero_le _

private lemma isMax_lpoint_top {l : ℕ} (hl : 0 < l) :
    IsMax (⟨⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩, 1, 1⟩ : LPoint l) := fun y _ ↦ by
  rw [LPoint.le_iff]
  change (LPoint.equivFin l y).val ≤
    (LPoint.equivFin l ⟨⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩, 1, 1⟩).val
  have hy := (LPoint.equivFin l y).isLt
  have htop :
      (LPoint.equivFin l ⟨⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩, 1, 1⟩).val = 4 * l - 1 := by
    rw [LPoint.equivFin_apply]
    change 4 * (l - 1) + 2 * 1 + 1 = 4 * l - 1
    omega
  omega

/-- Third-coordinate colouring is a weak `2`-colouring of `eaDecomp h ls` (`∀ i, 2 ≤ ls i`). -/
theorem isWeakDecompColoring_eaDecomp_trd (h : ℕ) (hh : 6 ≤ h) (ls : Fin h → ℕ)
    (hls : ∀ i : Fin h, 2 ≤ ls i) :
    IsWeakDecompColoring (eaDecomp h ls)
      (fun ⟨_, x⟩ ↦ x.trd : (Σ i : Fin h, LPoint (ls i)) → Fin 2) := by
  obtain ⟨⟨φ, hφ⟩, _⟩ :=
    isExclusivelyAltColorable_iff.mp (eaDecomp_isExclusivelyAltColorable hh hls)
  rcases isSuperAltColoring_iff.mp hφ with ⟨hAlt, hBd⟩
  have hbot_pos : ∀ i : Fin h, 0 < ls i := fun i ↦ lt_of_lt_of_le (by decide) (hls i)
  let botPt : ∀ i : Fin h, LPoint (ls i) := fun i ↦ ⟨⟨0, hbot_pos i⟩, 0, 0⟩
  let topPt : ∀ i : Fin h, LPoint (ls i) :=
    fun i ↦ ⟨⟨ls i - 1, Nat.sub_lt (hbot_pos i) Nat.zero_lt_one⟩, 1, 1⟩
  have hpart : ∀ i : Fin h, ∀ x : LPoint (ls i), φ ⟨i, x⟩ = φ ⟨i, botPt i⟩ ↔ x.trd = 0 := by
    intro i
    obtain ⟨c, hc⟩ := (isAltColoring_part_trd_dichotomy hAlt i).1
    have hbot : φ ⟨i, botPt i⟩ = c := (hc (botPt i)).mpr rfl
    rwa [hbot]
  have hstep : ∀ (i : Fin h) (hi : i.val + 1 < h),
      φ ⟨⟨i.val + 1, hi⟩, botPt ⟨i.val + 1, hi⟩⟩ = φ ⟨i, botPt i⟩ := by
    intro i hi
    have h1 : φ ⟨i, topPt i⟩ ≠ φ ⟨⟨i.val + 1, hi⟩, botPt ⟨i.val + 1, hi⟩⟩ :=
      hBd i hi (topPt i) (botPt ⟨i.val + 1, hi⟩)
        (isMax_lpoint_top (hbot_pos i)) (isMin_lpoint_bot (hbot_pos ⟨i.val + 1, hi⟩))
    have h2 : φ ⟨i, topPt i⟩ ≠ φ ⟨i, botPt i⟩ := fun h ↦ by
      have htr := (hpart i (topPt i)).mp h
      change (1 : Fin 2) = 0 at htr
      exact absurd htr (by decide)
    have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by fin_cases c <;> simp
    rcases hfin2 (φ ⟨i, topPt i⟩) with hA | hA <;>
      rcases hfin2 (φ ⟨i, botPt i⟩) with hB | hB <;>
      rcases hfin2 (φ ⟨⟨i.val + 1, hi⟩, botPt ⟨i.val + 1, hi⟩⟩) with hC | hC
    · exact absurd (hA.trans hB.symm) h2
    · exact absurd (hA.trans hB.symm) h2
    · exact absurd (hA.trans hC.symm) h1
    · exact hC.trans hB.symm
    · exact hC.trans hB.symm
    · exact absurd (hA.trans hC.symm) h1
    · exact absurd (hA.trans hB.symm) h2
    · exact absurd (hA.trans hB.symm) h2
  have hh0 : 0 < h := lt_of_lt_of_le (by decide) hh
  let c₀ : Fin 2 := φ ⟨⟨0, hh0⟩, botPt ⟨0, hh0⟩⟩
  have hconst : ∀ (k : ℕ) (hk : k < h), φ ⟨⟨k, hk⟩, botPt ⟨k, hk⟩⟩ = c₀ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      exact (hstep ⟨m, by omega⟩ hm).trans (ih (by omega))
  have hall : ∀ (i : Fin h) (x : LPoint (ls i)), φ ⟨i, x⟩ = c₀ ↔ x.trd = 0 := fun i x ↦ by
    have hbot : φ ⟨i, botPt i⟩ = c₀ := hconst i.val i.isLt
    rw [← hbot, hpart i x]
  have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by fin_cases c <;> simp
  have hfun : (fun ⟨_, x⟩ ↦ x.trd : (Σ i : Fin h, LPoint (ls i)) → Fin 2) =
      (if c₀ = 0 then id else Equiv.swap (0 : Fin 2) 1) ∘ φ := by
    funext ⟨i, x⟩
    dsimp only [Function.comp_apply]
    have h01 := hall i x
    by_cases hc : c₀ = 0
    · simp only [hc, ↓reduceIte, id_eq] at h01 ⊢
      rcases hfin2 x.trd with htr | htr
      · rw [htr]; exact (h01.mpr htr).symm
      · have hne : φ ⟨i, x⟩ ≠ 0 := fun h0 ↦ by
          have h0' := h01.mp h0; rw [htr] at h0'; exact absurd h0' (by decide)
        rw [htr]; exact ((hfin2 (φ ⟨i, x⟩)).resolve_left hne).symm
    · have hc1 : c₀ = 1 := (hfin2 c₀).resolve_left hc
      simp only [hc1, one_ne_zero, ↓reduceIte] at h01 ⊢
      rcases hfin2 x.trd with htr | htr
      · rw [h01.mpr htr, htr]; decide
      · have hne : φ ⟨i, x⟩ ≠ 1 := fun h1 ↦ by
          have h1' := h01.mp h1; rw [htr] at h1'; exact absurd h1' (by decide)
        rw [htr, (hfin2 (φ ⟨i, x⟩)).resolve_right hne]; decide
  rw [hfun]
  have hAltW : IsWeakDecompColoring (eaDecomp h ls) φ := (isAltColoring_iff.mp hAlt).1
  split_ifs
  · exact hAltW
  · exact hAltW.comp_injective (Equiv.swap (0 : Fin 2) 1).injective

end StarEmbedding

section CompleteGraphFlower

/-- Canonical `(8 * h + 1)`-element vertex type `Fin 1 ⊕ (Fin h × LPoint 2)` for `K_{8h+1}`. -/
abbrev U24CSV (h : ℕ) : Type := Fin 1 ⊕ (Fin h × LPoint 2)

private lemma card_u24csV (h : ℕ) : Fintype.card (U24CSV h) = 8 * h + 1 := by
  simp only [U24CSV, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, LPoint.card]
  omega

/-- Central singleton subgraph `K_1` on `{.inl 0}` inside `completeGraph (U24CSV h)`. -/
def u24csCore (h : ℕ) : (completeGraph (U24CSV h)).Subgraph where
  verts := {.inl 0}
  Adj _ _ := False
  adj_sub hadj := hadj.elim
  edge_vert hadj := hadj.elim
  symm := ⟨fun _ _ hadj ↦ hadj.elim⟩

@[simp]
theorem mem_u24csCore_verts (h : ℕ) (v : U24CSV h) :
    v ∈ (u24csCore h).verts ↔ v = .inl 0 := by rfl

/-- Petal subgraph `H_i ≃ K_9` induced on `{.inl 0} ∪ {.inr (i, x) | x : LPoint 2}`. -/
def u24csPetal (h : ℕ) (i : Fin h) : (completeGraph (U24CSV h)).Subgraph where
  verts := {v : U24CSV h | v = .inl 0 ∨ ∃ x : LPoint 2, v = .inr (i, x)}
  Adj u v := u ≠ v ∧ (u = .inl 0 ∨ ∃ x : LPoint 2, u = .inr (i, x)) ∧
    (v = .inl 0 ∨ ∃ y : LPoint 2, v = .inr (i, y))
  adj_sub hadj := hadj.1
  edge_vert hadj := hadj.2.1
  symm := ⟨fun _ _ hadj ↦ ⟨hadj.1.symm, hadj.2.2, hadj.2.1⟩⟩

@[simp]
theorem mem_u24csPetal_verts (h : ℕ) (i : Fin h) (v : U24CSV h) :
    v ∈ (u24csPetal h i).verts ↔ v = .inl 0 ∨ ∃ x : LPoint 2, v = .inr (i, x) := by rfl

private lemma u24csCore_le_petal (h : ℕ) (i : Fin h) : u24csCore h ≤ u24csPetal h i :=
  ⟨fun _ hv ↦ Or.inl hv, fun _ _ hadj ↦ hadj.elim⟩

private lemma u24csPetal_inter (h : ℕ) {i₁ i₂ : Fin h} (hne : i₁ ≠ i₂) :
    (u24csPetal h i₁).verts ∩ (u24csPetal h i₂).verts = (u24csCore h).verts := by
  ext v
  simp only [Set.mem_inter_iff, mem_u24csPetal_verts, mem_u24csCore_verts]
  constructor
  · rintro ⟨rfl | ⟨x, rfl⟩, h2⟩
    · rfl
    · rcases h2 with h2 | ⟨y, hy⟩
      · exact absurd h2 (by simp)
      · exact absurd (Prod.mk.inj (Sum.inr.inj hy)).1 hne
  · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

private lemma u24csPetal_cover (h : ℕ) (hh : 0 < h) (v : U24CSV h) :
    ∃ i : Fin h, v ∈ (u24csPetal h i).verts := by
  rcases v with a | ⟨i, x⟩
  · rw [Fin.fin_one_eq_zero a]; exact ⟨⟨0, hh⟩, Or.inl rfl⟩
  · exact ⟨i, Or.inr ⟨x, rfl⟩⟩

private lemma u24csStar_disjoint_flower (h : ℕ) :
    Disjoint (starPartGraph (Fin 1) h) (⨆ i : Fin h, (u24csPetal h i).spanningCoe) := by
  rw [SimpleGraph.disjoint_left]
  intro u v h1 h2
  rw [iSup_adj] at h2
  obtain ⟨i, h2⟩ := h2
  rcases u with _ | ⟨i₁, _⟩
  · exact not_starPartGraph_adj_inl_left _ _ h1
  · rcases v with _ | ⟨i₂, _⟩
    · exact not_starPartGraph_adj_inl_right _ _ h1
    · have hi₁ : i₁ = i := by
        rcases h2.2.1 with ha | ⟨_, hx⟩
        · exact absurd ha (by simp)
        · exact (Prod.mk.inj (Sum.inr.inj hx)).1
      have hi₂ : i₂ = i := by
        rcases h2.2.2 with hb | ⟨_, hy⟩
        · exact absurd hb (by simp)
        · exact (Prod.mk.inj (Sum.inr.inj hy)).1
      exact (starPartGraph_adj_inr_inr i₁ i₂ _ _).mp h1 (hi₁.trans hi₂.symm)

/-- Partition of `completeGraph (U24CSV h)` into `starPartGraph (Fin 1) h` and the `K_9`-petals. -/
theorem u24csStar_sup_flower (h : ℕ) :
    starPartGraph (Fin 1) h ⊔ (⨆ i : Fin h, (u24csPetal h i).spanningCoe) =
      completeGraph (U24CSV h) := by
  ext u v
  simp only [sup_adj, completeGraph_eq_top, top_adj]
  constructor
  · rintro (h1 | h2)
    · rcases u with a | ⟨i₁, x₁⟩ <;> rcases v with b | ⟨i₂, x₂⟩
      · exact (not_starPartGraph_adj_inl_left a (.inl b) h1).elim
      · exact (not_starPartGraph_adj_inl_left a (.inr (i₂, x₂)) h1).elim
      · exact (not_starPartGraph_adj_inl_right (.inr (i₁, x₁)) b h1).elim
      · intro heq; exact h1 (Prod.mk.inj (Sum.inr.inj heq)).1
    · rw [iSup_adj] at h2; obtain ⟨i, h2⟩ := h2; exact h2.1
  · intro hne
    rcases u with a | ⟨i₁, x₁⟩ <;> rcases v with b | ⟨i₂, x₂⟩
    · exfalso
      have heq := (Fin.fin_one_eq_zero a).trans (Fin.fin_one_eq_zero b).symm
      exact hne (congrArg Sum.inl heq)
    · right; rw [iSup_adj]; refine ⟨i₂, hne, Or.inl (congrArg Sum.inl (Fin.fin_one_eq_zero a)),
        Or.inr ⟨x₂, rfl⟩⟩
    · right; rw [iSup_adj]; refine ⟨i₁, hne, Or.inr ⟨x₁, rfl⟩,
        Or.inl (congrArg Sum.inl (Fin.fin_one_eq_zero b))⟩
    · by_cases hi : i₁ = i₂
      · subst hi; right; rw [iSup_adj]; exact ⟨i₁, hne, Or.inr ⟨x₁, rfl⟩, Or.inr ⟨x₂, rfl⟩⟩
      · left; exact (starPartGraph_adj_inr_inr i₁ i₂ x₁ x₂).mpr hi

private def u24csThetaFun {h : ℕ} (i : Fin h) : U24CSV h → U24CSV h
  | .inl a => .inl a
  | .inr (_, x) => .inr (i, x)

private lemma u24csThetaFun_mem {h : ℕ} (i j : Fin h) {v : U24CSV h}
    (hv : v ∈ (u24csPetal h j).verts) :
    u24csThetaFun i v ∈ (u24csPetal h i).verts := by
  rcases v with a | ⟨_, x⟩
  · exact Or.inl (congrArg Sum.inl (Fin.fin_one_eq_zero a))
  · exact Or.inr ⟨x, rfl⟩

private lemma u24csThetaFun_left_inv {h : ℕ} (hh : 0 < h) (i : Fin h) {v : U24CSV h}
    (hv : v ∈ (u24csPetal h ⟨0, hh⟩).verts) :
    u24csThetaFun ⟨0, hh⟩ (u24csThetaFun i v) = v := by
  rcases v with a | ⟨j, x⟩
  · rfl
  · rcases hv with h1 | ⟨x', hx'⟩
    · exact absurd h1 (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx'); rfl

private lemma u24csThetaFun_right_inv {h : ℕ} (hh : 0 < h) (i : Fin h) {v : U24CSV h}
    (hv : v ∈ (u24csPetal h i).verts) :
    u24csThetaFun i (u24csThetaFun ⟨0, hh⟩ v) = v := by
  rcases v with a | ⟨j, x⟩
  · rfl
  · rcases hv with h1 | ⟨x', hx'⟩
    · exact absurd h1 (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx'); rfl

/-- Isomorphism `(u24csPetal h ⟨0, hh⟩).coe ≃g (u24csPetal h i).coe` fixing `.inl 0`. -/
def u24csTheta (h : ℕ) (hh : 0 < h) (i : Fin h) :
    (u24csPetal h ⟨0, hh⟩).coe ≃g (u24csPetal h i).coe where
  toFun v := ⟨u24csThetaFun i v.1, u24csThetaFun_mem i ⟨0, hh⟩ v.2⟩
  invFun v := ⟨u24csThetaFun ⟨0, hh⟩ v.1, u24csThetaFun_mem ⟨0, hh⟩ i v.2⟩
  left_inv v := Subtype.ext (u24csThetaFun_left_inv hh i v.2)
  right_inv v := Subtype.ext (u24csThetaFun_right_inv hh i v.2)
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Subgraph.coe_adj, u24csPetal]
    refine ⟨fun ⟨hne, _⟩ ↦ ⟨fun heq ↦ hne (congrArg (u24csThetaFun i) heq), hu, hv⟩,
      fun ⟨hne, _⟩ ↦ ⟨fun heq ↦ hne ?_,
        u24csThetaFun_mem i ⟨0, hh⟩ hu, u24csThetaFun_mem i ⟨0, hh⟩ hv⟩⟩
    calc u = u24csThetaFun ⟨0, hh⟩ (u24csThetaFun i u) := (u24csThetaFun_left_inv hh i hu).symm
      _ = u24csThetaFun ⟨0, hh⟩ (u24csThetaFun i v) := congrArg _ heq
      _ = v := u24csThetaFun_left_inv hh i hv

private lemma u24csTheta_zero (h : ℕ) (hh : 0 < h) :
    u24csTheta h hh ⟨0, hh⟩ = Iso.refl := by
  ext ⟨v, hv⟩
  rcases v with a | ⟨j, x⟩
  · rfl
  · rcases hv with h1 | ⟨x', hx'⟩
    · exact absurd h1 (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx'); rfl

private lemma u24csTheta_fix (h : ℕ) (hh : 0 < h) (i : Fin h) (s : U24CSV h)
    (hs : s ∈ (u24csCore h).verts) :
    (u24csTheta h hh i ⟨s, (u24csCore_le_petal h ⟨0, hh⟩).1 hs⟩).1 = s := by
  rw [mem_u24csCore_verts] at hs; subst hs; rfl

private lemma fin2_cases' (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

private def fin9ToLPoint2 (k : Fin 9) : U24CSV 1 :=
  if _ : k.val < 4 then
    .inr (0, ⟨⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩, 0⟩)
  else if _ : k.val < 8 then
    .inr (0, ⟨⟨(k.val - 4) / 2, by omega⟩, ⟨(k.val - 4) % 2, by omega⟩, 1⟩)
  else .inl 0

private def u24csToFin9 (v : U24CSV 1) : Fin 9 :=
  match v with
  | .inl _ => 8
  | .inr (_, x) =>
    if x.trd = 0 then ⟨2 * x.fst.val + x.snd.val, by have := x.fst.isLt; have := x.snd.isLt; omega⟩
    else ⟨4 + (2 * x.fst.val + x.snd.val), by have := x.fst.isLt; have := x.snd.isLt; omega⟩

private lemma fin9ToLPoint2_left_inv (k : Fin 9) : u24csToFin9 (fin9ToLPoint2 k) = k := by
  fin_cases k <;> rfl

private lemma fin9ToLPoint2_right_inv (v : U24CSV 1) : fin9ToLPoint2 (u24csToFin9 v) = v := by
  rcases v with a | ⟨i, ⟨a, b, c⟩⟩
  · rw [Fin.fin_one_eq_zero a]; rfl
  · rw [Fin.fin_one_eq_zero i]
    rcases fin2_cases' a with rfl | rfl <;>
      rcases fin2_cases' b with rfl | rfl <;>
      rcases fin2_cases' c with rfl | rfl <;> rfl

private def castU24CSV1 {h : ℕ} (hh : 0 < h) : U24CSV 1 → U24CSV h
  | .inl a => .inl a
  | .inr (_, x) => .inr (⟨0, hh⟩, x)

private def castToU24CSV1 {h : ℕ} : U24CSV h → U24CSV 1
  | .inl a => .inl a
  | .inr (_, x) => .inr (0, x)

private lemma castToU24CSV1_castU24CSV1 {h : ℕ} (hh : 0 < h) (w : U24CSV 1) :
    castToU24CSV1 (castU24CSV1 hh w) = w := by
  rcases w with a | ⟨i, x⟩
  · rfl
  · rw [Fin.fin_one_eq_zero i]; rfl

private lemma castU24CSV1_castToU24CSV1_of_mem {h : ℕ} (hh : 0 < h) {v : U24CSV h}
    (hv : v ∈ (u24csPetal h ⟨0, hh⟩).verts) :
    castU24CSV1 hh (castToU24CSV1 v) = v := by
  rcases v with a | ⟨j, x⟩
  · rfl
  · rcases hv with h1 | ⟨x', hx'⟩
    · exact absurd h1 (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx'); rfl

private lemma castU24CSV1_fin9ToLPoint2_mem (h : ℕ) (hh : 0 < h) (k : Fin 9) :
    castU24CSV1 hh (fin9ToLPoint2 k) ∈ (u24csPetal h ⟨0, hh⟩).verts := by
  rcases fin9ToLPoint2 k with a | ⟨_, x⟩
  · exact Or.inl (congrArg Sum.inl (Fin.fin_one_eq_zero a))
  · exact Or.inr ⟨x, rfl⟩

/-- Canonical graph isomorphism `completeGraph (Fin 9) ≃g (u24csPetal h ⟨0, hh⟩).coe`. -/
def u24csPetalZeroIso (h : ℕ) (hh : 0 < h) :
    completeGraph (Fin 9) ≃g (u24csPetal h ⟨0, hh⟩).coe where
  toFun k := ⟨castU24CSV1 hh (fin9ToLPoint2 k), castU24CSV1_fin9ToLPoint2_mem h hh k⟩
  invFun v := u24csToFin9 (castToU24CSV1 v.1)
  left_inv k := by
    dsimp only
    rw [castToU24CSV1_castU24CSV1, fin9ToLPoint2_left_inv]
  right_inv v := by
    ext; dsimp only
    rw [fin9ToLPoint2_right_inv, castU24CSV1_castToU24CSV1_of_mem hh v.2]
  map_rel_iff' := by
    intro k₁ k₂
    simp only [completeGraph_eq_top, top_adj, Subgraph.coe_adj, u24csPetal]
    refine ⟨fun ⟨hne, _⟩ heq ↦ hne (congrArg (fun k ↦ castU24CSV1 hh (fin9ToLPoint2 k)) heq),
      fun hne ↦ ⟨fun heq ↦ hne ?_, castU24CSV1_fin9ToLPoint2_mem h hh k₁,
        castU24CSV1_fin9ToLPoint2_mem h hh k₂⟩⟩
    have h0 := congrArg (fun v ↦ u24csToFin9 (castToU24CSV1 v)) heq
    change u24csToFin9 (castToU24CSV1 (castU24CSV1 hh (fin9ToLPoint2 k₁))) =
      u24csToFin9 (castToU24CSV1 (castU24CSV1 hh (fin9ToLPoint2 k₂))) at h0
    rwa [castToU24CSV1_castU24CSV1, castToU24CSV1_castU24CSV1,
      fin9ToLPoint2_left_inv, fin9ToLPoint2_left_inv] at h0

private lemma u24csPetalZeroIso_trd_zero (h : ℕ) (hh : 0 < h) (k : Fin 9) :
    k ∈ k9P1 ↔
      ∃ x : LPoint 2, (u24csPetalZeroIso h hh k).1 = .inr (⟨0, hh⟩, x) ∧ x.trd = 0 := by
  rw [mem_k9P1_iff]
  fin_cases k <;>
    simp [u24csPetalZeroIso, castU24CSV1, fin9ToLPoint2]

private lemma u24csPetalZeroIso_trd_one (h : ℕ) (hh : 0 < h) (k : Fin 9) :
    k ∈ k9P2 ↔
      ∃ x : LPoint 2, (u24csPetalZeroIso h hh k).1 = .inr (⟨0, hh⟩, x) ∧ x.trd = 1 := by
  rw [mem_k9P2_iff]
  fin_cases k <;>
    simp [u24csPetalZeroIso, castU24CSV1, fin9ToLPoint2]

/-- Part-zero anchor sets `{A₀, B₀}` for `u24csPetal h ⟨0, hh⟩`. -/
def u24csP0 (h : ℕ) (hh : 0 < h) : Fin 2 → Set (U24CSV h) :=
  ![{v | ∃ x : LPoint 2, v = .inr (⟨0, hh⟩, x) ∧ x.trd = 0},
    {v | ∃ x : LPoint 2, v = .inr (⟨0, hh⟩, x) ∧ x.trd = 1}]

private lemma u24csP0_sub (h : ℕ) (hh : 0 < h) (c : Fin 2) :
    u24csP0 h hh c ⊆ (u24csPetal h ⟨0, hh⟩).verts := by
  intro v hv
  rcases fin2_cases' c with rfl | rfl <;> rcases hv with ⟨x, rfl, _⟩ <;> exact Or.inr ⟨x, rfl⟩

private lemma u24csP0_image_k9 (h : ℕ) (hh : 0 < h) (c : Fin 2) :
    (u24csPetalZeroIso h hh) '' ![k9P1, k9P2] c = Subtype.val ⁻¹' u24csP0 h hh c := by
  ext ⟨v, hv⟩
  simp only [Set.mem_image, Set.mem_preimage, Subtype.ext_iff]
  rcases fin2_cases' c with rfl | rfl
  · simp only [Matrix.cons_val_zero, u24csP0]
    constructor
    · rintro ⟨k, hk, hkv⟩
      rw [u24csPetalZeroIso_trd_zero h hh k] at hk; obtain ⟨x, hx, htrd⟩ := hk
      exact ⟨x, hkv.symm.trans hx, htrd⟩
    · rintro ⟨x, rfl, htrd⟩
      let k := (u24csPetalZeroIso h hh).symm ⟨.inr (⟨0, hh⟩, x), Or.inr ⟨x, rfl⟩⟩
      refine ⟨k, (u24csPetalZeroIso_trd_zero h hh k).mpr ⟨x, ?_, htrd⟩, ?_⟩ <;>
        exact congrArg Subtype.val ((u24csPetalZeroIso h hh).apply_symm_apply _)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, u24csP0]
    constructor
    · rintro ⟨k, hk, hkv⟩
      rw [u24csPetalZeroIso_trd_one h hh k] at hk; obtain ⟨x, hx, htrd⟩ := hk
      exact ⟨x, hkv.symm.trans hx, htrd⟩
    · rintro ⟨x, rfl, htrd⟩
      let k := (u24csPetalZeroIso h hh).symm ⟨.inr (⟨0, hh⟩, x), Or.inr ⟨x, rfl⟩⟩
      refine ⟨k, (u24csPetalZeroIso_trd_one h hh k).mpr ⟨x, ?_, htrd⟩, ?_⟩ <;>
        exact congrArg Subtype.val ((u24csPetalZeroIso h hh).apply_symm_apply _)

/-- Canonical `2`-colouring of `u24csDecomp`: `.inl 0 ↦ 1` and `.inr (i, x) ↦ x.trd`. -/
def u24csPsi (h : ℕ) : U24CSV h → Fin 2
  | .inl _ => 1
  | .inr (_, x) => x.trd

@[simp]
theorem u24csPsi_inl (h : ℕ) (a : Fin 1) : u24csPsi h (.inl a) = 1 := by rfl

@[simp]
theorem u24csPsi_inr (h : ℕ) (i : Fin h) (x : LPoint 2) :
    u24csPsi h (.inr (i, x)) = x.trd := by rfl

private lemma u24csPsi_comp_petalZeroIso (h : ℕ) (hh : 0 < h) (k : Fin 9) :
    u24csPsi h (u24csPetalZeroIso h hh k).1 = k9Psi k := by
  fin_cases k <;>
    simp [u24csPetalZeroIso, castU24CSV1, fin9ToLPoint2, u24csPsi_inl, u24csPsi_inr, k9Psi_apply]

private lemma u24csPsi_weak_flower (h : ℕ) (hh : 0 < h) :
    IsWeakDecompColoring
      (flowerDecompIn (S := u24csCore h) hh (u24csPetal h) (u24csTheta h hh)
        (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
        (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh).toHom))
      (u24csPsi h) := by
  rw [isWeakDecompColoring_flowerDecompIn_iff]
  refine ⟨isWeakDecompColoring_iff.mpr fun s ↦ s.elim, fun i ↦ ?_⟩
  rw [isWeakDecompColoring_iff]
  intro d
  obtain ⟨u, hu, v, hv, huv⟩ := (isWeakDecompColoring_iff.mp isWeakDecompColoring_k9Psi) d
  have hu' : u24csPetalZeroIso h hh u ∈
      ((k9Decomp d).map (u24csPetalZeroIso h hh).toHom).verts := ⟨u, hu, rfl⟩
  have hv' : u24csPetalZeroIso h hh v ∈
      ((k9Decomp d).map (u24csPetalZeroIso h hh).toHom).verts := ⟨v, hv, rfl⟩
  refine ⟨_, hu', _, hv', ?_⟩
  have hinv : ∀ p : (u24csPetal h ⟨0, hh⟩).verts,
      u24csPsi h (u24csTheta h hh i p).1 = u24csPsi h p.1 := by
    rintro ⟨v, hv⟩; rcases v with a | ⟨j, x⟩ <;> rfl
  rw [hinv, hinv, u24csPsi_comp_petalZeroIso h hh u, u24csPsi_comp_petalZeroIso h hh v]
  exact huv

private lemma u24csFlowerAnchors_eq (h : ℕ) (hh : 0 < h) (i : Fin h) :
    flowerAnchors hh (u24csPetal h) (u24csTheta h hh) (u24csP0 h hh) i =
      fun c ↦ {v | ∃ x : LPoint 2, v = .inr (i, x) ∧ x.trd = c} := by
  funext c
  ext v
  rw [mem_flowerAnchors]
  rcases fin2_cases' c with rfl | rfl
  · dsimp only [u24csP0, Matrix.cons_val_zero]
    constructor
    · rintro ⟨hv, x, hx, htrd⟩
      have heq : (u24csTheta h hh i).symm ⟨v, hv⟩ =
          ⟨.inr (⟨0, hh⟩, x), Or.inr ⟨x, rfl⟩⟩ := Subtype.ext hx
      have hθ := congrArg (fun p ↦ (u24csTheta h hh i p).1) heq
      simp only [(u24csTheta h hh i).apply_symm_apply] at hθ
      exact ⟨x, hθ, htrd⟩
    · rintro ⟨x, rfl, htrd⟩
      exact ⟨Or.inr ⟨x, rfl⟩, x, rfl, htrd⟩
  · dsimp only [u24csP0, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor
    · rintro ⟨hv, x, hx, htrd⟩
      have heq : (u24csTheta h hh i).symm ⟨v, hv⟩ =
          ⟨.inr (⟨0, hh⟩, x), Or.inr ⟨x, rfl⟩⟩ := Subtype.ext hx
      have hθ := congrArg (fun p ↦ (u24csTheta h hh i p).1) heq
      simp only [(u24csTheta h hh i).apply_symm_apply] at hθ
      exact ⟨x, hθ, htrd⟩
    · rintro ⟨x, rfl, htrd⟩
      exact ⟨Or.inr ⟨x, rfl⟩, x, rfl, htrd⟩

private lemma u24cs_isHDecomposition_flower (h : ℕ) (hh : 0 < h) :
    (⨆ i : Fin h, (u24csPetal h i).spanningCoe).IsHDecomposition (cycleGraph 4)
      (flowerDecomp hh (u24csPetal h) (u24csCore_le_petal h ⟨0, hh⟩) (u24csTheta h hh)
        (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
        (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh).toHom)) := by
  have hB_S : (u24csCore h).coe.IsHDecomposition (cycleGraph 4)
      (Empty.elim : Empty → (u24csCore h).coe.Subgraph) := by
    rw [isHDecomposition_iff]
    refine ⟨fun s ↦ s.elim, fun s ↦ s.elim, ?_⟩
    ext ⟨u, hu⟩ ⟨v, hv⟩
    rw [mem_u24csCore_verts] at hu hv; subst hu hv; simp [u24csCore]
  let B0 : Empty ⊕ Fin 9 → (u24csPetal h ⟨0, hh⟩).coe.Subgraph :=
    Sum.elim
      (fun s : Empty ↦ Subgraph.map (Subgraph.inclusion (u24csCore_le_petal h ⟨0, hh⟩))
        (Empty.elim s))
      (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh).toHom)
  have hB_0 : (u24csPetal h ⟨0, hh⟩).coe.IsHDecomposition (cycleGraph 4) B0 := by
    have hk9 := k9Decomp_isHDecomposition.congr (u24csPetalZeroIso h hh) Iso.refl
    refine (isHDecomposition_iff).mpr ⟨?_, ?_, ?_⟩
    · rintro (s | j)
      · exact s.elim
      · exact hk9.iso j
    · rintro (s₁ | j₁) (s₂ | j₂) hne
      · exact s₁.elim
      · exact s₁.elim
      · exact s₂.elim
      · exact hk9.pairwise_disjoint (fun h ↦ hne (congrArg Sum.inr h))
    · refine le_antisymm (iSup_le fun x ↦ ?_) fun a b hab ↦ ?_
      · rcases x with s | j
        · exact s.elim
        · exact ((k9Decomp j).map (u24csPetalZeroIso h hh).toHom).spanningCoe_le
      · have hcov : (⨆ j : Fin 9,
            ((k9Decomp j).map (u24csPetalZeroIso h hh).toHom).spanningCoe).Adj a b := by
          rw [hk9.iSup_eq]; exact hab
        obtain ⟨j, hj⟩ := iSup_adj.mp hcov
        exact iSup_adj.mpr ⟨.inr j, hj⟩
  exact isHDecomposition_flowerDecomp hh (u24csPetal h) (u24csCore_le_petal h)
    (fun u v hu hv hadj ↦ by
      rw [mem_u24csCore_verts] at hu hv; subst hu hv; exact absurd rfl hadj.1)
    (fun _ _ hne ↦ u24csPetal_inter h hne)
    (u24csTheta h hh) (u24csTheta_fix h hh) hB_S hB_0

/-- The `4`-cycle decomposition of `completeGraph (U24CSV h)` constructed from `EA_h` and
`K_9`-petals (`6 ≤ h`). -/
def u24csDecomp (h : ℕ) (hh : 6 ≤ h) :
    EaDecompIdx h (fun _ ↦ 2) ⊕ (Empty ⊕ Fin h × Fin 9) →
      (completeGraph (U24CSV h)).Subgraph :=
  Sum.elim
    (fun q ↦ ((eaDecompUniform h q).map (starPartHom (Fin 1) h).toHom).map
      (Hom.ofLE (le_trans le_sup_left (le_of_eq (u24csStar_sup_flower h)))))
    (fun x ↦ flowerDecompIn (S := u24csCore h) (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh)
      (u24csPetal h) (u24csTheta h (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh))
      (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
      (fun j ↦ (k9Decomp j).map
        (u24csPetalZeroIso h (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh)).toHom) x)

/-- Definitional expansion of `u24csDecomp`. -/
theorem u24csDecomp_def (h : ℕ) (hh : 6 ≤ h) :
    u24csDecomp h hh =
      Sum.elim
        (fun q ↦ ((eaDecompUniform h q).map (starPartHom (Fin 1) h).toHom).map
          (Hom.ofLE (le_trans le_sup_left (le_of_eq (u24csStar_sup_flower h)))))
        (fun x ↦ flowerDecompIn (S := u24csCore h) (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh)
          (u24csPetal h) (u24csTheta h (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh))
          (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
          (fun j ↦ (k9Decomp j).map
            (u24csPetalZeroIso h (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh)).toHom) x) := by
  rfl

/-- `u24csDecomp h hh` is a `4`-cycle decomposition of `completeGraph (U24CSV h)`. -/
theorem u24csDecomp_isHDecomposition (h : ℕ) (hh : 6 ≤ h) :
    (completeGraph (U24CSV h)).IsHDecomposition (cycleGraph 4) (u24csDecomp h hh) := by
  let hh0 : 0 < h := Nat.lt_of_lt_of_le (by decide : 0 < 6) hh
  have h1 := isHDecomposition_lift_star (V₀ := Fin 1) (eaDecompUniform_isHDecomposition hh)
  have h2 := u24cs_isHDecomposition_flower h hh0
  have hsum := isHDecomposition_sum_elim_of_disjoint h1 h2
    (u24csStar_disjoint_flower h) (u24csStar_sup_flower h)
  have heq_fn : flowerDecompIn (S := u24csCore h) hh0 (u24csPetal h) (u24csTheta h hh0)
        (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
        (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh0).toHom) =
      (fun x ↦ (flowerDecomp hh0 (u24csPetal h) (u24csCore_le_petal h ⟨0, hh0⟩)
        (u24csTheta h hh0) (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
        (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh0).toHom) x).map
        (Hom.ofLE (le_trans le_sup_right (le_of_eq (u24csStar_sup_flower h))))) := by
    funext x
    rw [flowerDecompIn_eq_map_ofLE hh0 (u24csPetal h) (u24csCore_le_petal h ⟨0, hh0⟩)
      (u24csTheta h hh0) (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
      (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh0).toHom)
      (le_trans le_sup_right (le_of_eq (u24csStar_sup_flower h)))]
  rw [u24csDecomp_def, heq_fn]
  exact hsum

/-- `u24csPsi h` is a weak `2`-colouring of `u24csDecomp h hh`. -/
theorem u24csDecomp_isWeakDecompColoring (h : ℕ) (hh : 6 ≤ h) :
    IsWeakDecompColoring (u24csDecomp h hh) (u24csPsi h) := by
  let hh0 : 0 < h := Nat.lt_of_lt_of_le (by decide : 0 < 6) hh
  rw [u24csDecomp_def, isWeakDecompColoring_sum_elim_iff]
  refine ⟨?_, ?_⟩
  · simp only [isWeakDecompColoring_map_ofLE_iff, isWeakDecompColoring_lift_star]
    rw [eaDecompUniform_def]
    exact isWeakDecompColoring_eaDecomp_trd h hh (fun _ ↦ 2) fun _ ↦ le_rfl
  · exact u24csPsi_weak_flower h hh0

/-- `u24csDecomp h hh` is uniquely `2`-colourable (`thm: U24CS` core construction). -/
theorem u24csDecomp_isUniquelyDecompColorable (h : ℕ) (hh : 6 ≤ h) :
    IsUniquelyDecompColorable (u24csDecomp h hh) 2 := by
  let hh0 : 0 < h := Nat.lt_of_lt_of_le (by decide : 0 < 6) hh
  let v₀ : U24CSV h := .inr (⟨0, hh0⟩, ⟨0, 0, 0⟩)
  rw [isUniquelyDecompColorable_two_iff_isAnchored_singleton (u24csDecomp h hh) v₀, isAnchored_iff]
  have hdisj : Pairwise (fun c₁ c₂ : Fin 2 ↦
      Disjoint (![({v₀} : Set (U24CSV h)), ∅] c₁) (![({v₀} : Set (U24CSV h)), ∅] c₂)) := by
    intro c₁ c₂ hne
    rcases fin2_cases' c₁ with rfl | rfl <;> rcases fin2_cases' c₂ with rfl | rfl
    · exact absurd rfl hne
    · simp
    · simp
    · exact absurd rfl hne
  have hanch_k9 : IsAnchored
      (Sum.elim (fun s : Empty ↦ Subgraph.map (Subgraph.inclusion (u24csCore_le_petal h ⟨0, hh0⟩))
        (Empty.elim s)) (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh0).toHom))
      (fun c : Fin 2 ↦ Subtype.val ⁻¹' u24csP0 h hh0 c) := by
    have heq : (fun c : Fin 2 ↦ Subtype.val ⁻¹' u24csP0 h hh0 c) =
        fun c ↦ (u24csPetalZeroIso h hh0) '' ![k9P1, k9P2] c := by
      funext c; exact (u24csP0_image_k9 h hh0 c).symm
    have helim : (fun s : Empty ↦ Subgraph.map (Subgraph.inclusion (u24csCore_le_petal h ⟨0, hh0⟩))
        (Empty.elim s)) = (Empty.elim : Empty → (u24csPetal h ⟨0, hh0⟩).coe.Subgraph) := by
      funext s; exact s.elim
    rw [heq, helim, isAnchored_sum_empty_elim_iff]
    exact (isAnchored_map_iso_iff (u24csPetalZeroIso h hh0) k9Decomp ![k9P1, k9P2]).mpr
      k9Decomp_isAnchored
  have hproto := flowerDecompIn_isProtoAnchored_two hh0 (u24csPetal h)
    ⟨.inl 0, rfl⟩ (u24csCore_le_petal h) (fun _ _ hne ↦ u24csPetal_inter h hne)
    (u24csPetal_cover h hh0) (u24csTheta h hh0) (u24csTheta_zero h hh0) (u24csTheta_fix h hh0)
    (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
    (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh0).toHom) (u24csP0 h hh0)
    (u24csP0_sub h hh0) hanch_k9
  have hpsi_het : ∀ i : Fin h, AreHeterochromatic
      (flowerAnchors hh0 (u24csPetal h) (u24csTheta h hh0) (u24csP0 h hh0) i) (u24csPsi h) := by
    intro i
    rw [u24csFlowerAnchors_eq h hh0 i, areHeterochromatic_iff]
    refine ⟨?_, ?_⟩
    · rintro j _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [u24csPsi_inr, hx, hy]
    · rintro j₁ j₂ hne _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [u24csPsi_inr, hx, hy, hne]
  have hpsi_0 : ∀ (hr : 0 < h) (c : Fin 2) (v : U24CSV h),
      v ∈ flowerAnchors hh0 (u24csPetal h) (u24csTheta h hh0) (u24csP0 h hh0) ⟨0, hr⟩ c →
      u24csPsi h v = c := by
    intro hr c v hv
    rw [u24csFlowerAnchors_eq h hh0 ⟨0, hr⟩] at hv
    rcases hv with ⟨x, rfl, hx⟩
    simp [u24csPsi_inr, hx]
  have hhet_anchor : AreHeterochromatic ![({v₀} : Set (U24CSV h)), ∅] (u24csPsi h) := by
    rw [areHeterochromatic_iff]; constructor
    · intro j u v hu hv
      rcases fin2_cases' j with rfl | rfl
      · simp only [Matrix.cons_val_zero, Set.mem_singleton_iff] at hu hv; rw [hu, hv]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_empty_iff_false] at hu
    · intro j₁ j₂ hne u v hu hv
      rcases fin2_cases' j₁ with rfl | rfl <;> rcases fin2_cases' j₂ with rfl | rfl
      · exact absurd rfl hne
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_empty_iff_false] at hv
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_empty_iff_false] at hu
      · exact absurd rfl hne
  have hbase_anchor : ∀ (c : Fin 2) (v : U24CSV h),
      v ∈ ![({v₀} : Set (U24CSV h)), ∅] c → u24csPsi h v = c := by
    intro c v hv
    rcases fin2_cases' c with rfl | rfl
    · simp only [Matrix.cons_val_zero, Set.mem_singleton_iff] at hv; subst hv; rfl
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_empty_iff_false] at hv
  refine ⟨by decide, hdisj, u24csPsi h,
    ⟨u24csDecomp_isWeakDecompColoring h hh, hhet_anchor, hbase_anchor⟩, ?_⟩
  rintro φ ⟨hφ_weak, _, hφ_0⟩
  rw [u24csDecomp_def, isWeakDecompColoring_sum_elim_iff] at hφ_weak
  have hstar := hφ_weak.1
  simp only [isWeakDecompColoring_map_ofLE_iff, isWeakDecompColoring_lift_star] at hstar
  have hfl : IsWeakDecompColoring (flowerDecompIn (S := u24csCore h) hh0 (u24csPetal h)
      (u24csTheta h hh0) (Empty.elim : Empty → (u24csCore h).coe.Subgraph)
      (fun j ↦ (k9Decomp j).map (u24csPetalZeroIso h hh0).toHom)) φ := hφ_weak.2
  have hφ_het : ∀ i : Fin h, AreHeterochromatic
      (flowerAnchors hh0 (u24csPetal h) (u24csTheta h hh0) (u24csP0 h hh0) i) φ := by
    intro i
    rw [u24csFlowerAnchors_eq h hh0 i]
    obtain ⟨_, hhet⟩ := eaDecompUniform_part_trd_dichotomy hh hstar i
    rw [areHeterochromatic_iff] at hhet ⊢
    refine ⟨fun j u v hu hv ↦ ?_, fun j₁ j₂ hne u v hu hv ↦ ?_⟩
    · rcases hu with ⟨x, rfl, hx⟩; rcases hv with ⟨y, rfl, hy⟩
      exact hhet.1 j ⟨i, x⟩ ⟨i, y⟩ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    · rcases hu with ⟨x, rfl, hx⟩; rcases hv with ⟨y, rfl, hy⟩
      exact hhet.2 j₁ j₂ hne ⟨i, x⟩ ⟨i, y⟩ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  have hφ_0_anchor : ∀ (hr : 0 < h) (c : Fin 2) (v : U24CSV h),
      v ∈ flowerAnchors hh0 (u24csPetal h) (u24csTheta h hh0) (u24csP0 h hh0) ⟨0, hr⟩ c →
      φ v = c := by
    intro hr c v hv
    rw [u24csFlowerAnchors_eq h hh0 ⟨0, hr⟩] at hv
    rcases hv with ⟨x, rfl, hx⟩
    obtain ⟨c₀, hc₀⟩ := (eaDecompUniform_part_trd_dichotomy hh hstar ⟨0, hr⟩).1
    have hv₀ : φ (.inr (⟨0, hr⟩, ⟨0, 0, 0⟩)) = 0 :=
      hφ_0 0 v₀ (by simp only [Matrix.cons_val_zero, Set.mem_singleton_iff])
    have hc₀_eq : c₀ = 0 := by
      have htr : (⟨0, 0, 0⟩ : LPoint 2).trd = 0 := rfl
      exact ((hc₀ ⟨0, 0, 0⟩).mpr htr).symm.trans hv₀
    subst hc₀_eq
    rcases fin2_cases' c with rfl | rfl
    · exact (hc₀ x).mpr hx
    · have hne : φ (.inr (⟨0, hr⟩, x)) ≠ 0 := fun h0 ↦ by
        have ht := (hc₀ x).mp h0; rw [hx] at ht; exact absurd ht (by decide)
      exact (fin2_cases' (φ (.inr (⟨0, hr⟩, x)))).resolve_left hne
  exact hproto.unique hfl hφ_het hφ_0_anchor (u24csPsi_weak_flower h hh0) hpsi_het hpsi_0

end CompleteGraphFlower

section AdmissibilityAndU24CS

/-- Arithmetic equivalence of the Section 1 `4`-cycle system admissibility condition (`0 < n`). -/
theorem four_cycle_system_admissible_iff (n : ℕ) (hn : 0 < n) :
    (n = 1 ∨ (4 ≤ n ∧ Odd n ∧ 4 ∣ n * (n - 1) / 2)) ↔ n % 8 = 1 := by
  constructor
  · rintro (rfl | ⟨h4, ⟨k, rfl⟩, hdvd⟩)
    · decide
    · rcases hdvd with ⟨q, hq⟩
      have heq : (2 * k + 1) * (2 * k) / 2 = (2 * k + 1) * k := by
        rw [show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
          Nat.mul_div_right _ (by decide)]
      rw [show 2 * k + 1 - 1 = 2 * k by omega, heq] at hq
      have h4k : 4 ∣ (2 * k + 1) * k := ⟨q, hq⟩
      have hcop : Nat.Coprime 4 (2 * k + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr (by simp))
      obtain ⟨m, rfl⟩ := hcop.dvd_of_dvd_mul_left h4k
      omega
  · intro hmod
    by_cases h1 : n = 1
    · exact Or.inl h1
    · right
      have h9 : 9 ≤ n := by omega
      refine ⟨by omega, ⟨n / 2, by omega⟩, ?_⟩
      have hdiv : 8 ∣ n - 1 := by omega
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨k * n, ?_⟩
      have hn1 : n * (n - 1) = 8 * (k * n) := by rw [hk]; ring
      rw [hn1, show 8 * (k * n) = 2 * (4 * (k * n)) by ring, Nat.mul_div_right _ (by decide),
        mul_comm 4 (k * n)]

private lemma completeGraph_fin_degree (n : ℕ) (v : Fin n) :
    (completeGraph (Fin n)).degree v = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (completeGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]

private lemma completeGraph_fin_card_edgeFinset (n : ℕ) :
    (completeGraph (Fin n)).edgeFinset.card = n * (n - 1) / 2 := by
  have h2 := (completeGraph (Fin n)).sum_degrees_eq_twice_card_edges
  simp_rw [completeGraph_fin_degree n] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

private lemma u24cs_exists_decomp_of_pos (h : ℕ) (hh : 0 < h) :
    (completeGraph (U24CSV h)).HasHDecomposition (cycleGraph 4) := by
  classical
  have h1 := isHDecomposition_lift_star (V₀ := Fin 1)
    (isHDecomposition_alphaPatchDecomp h (fun _ ↦ 2))
  have h2 := u24cs_isHDecomposition_flower h hh
  have hsum := isHDecomposition_sum_elim_of_disjoint h1 h2
    (u24csStar_disjoint_flower h) (u24csStar_sup_flower h)
  have _inst : Fintype (AlphaPatchIdx h (fun _ ↦ 2) ⊕ (Empty ⊕ Fin h × Fin 9)) :=
    Fintype.ofFinite _
  exact hsum.hasExactHDecomposition.hasHDecomposition

/-- Section 1 admissibility theorem (line 166): for `0 < n`, a `4`-cycle system of order `n`
exists if and only if `n ≡ 1 (mod 8)`. -/
theorem four_cycle_system_iff_mod_eight (n : ℕ) (hn : 0 < n) :
    (completeGraph (Fin n)).HasHDecomposition (cycleGraph 4) ↔ n % 8 = 1 := by
  constructor
  · intro hdec
    obtain ⟨hdvd, heven⟩ := hdec.cycleGraph_necessity (by decide : 3 ≤ 4)
    have hdeg := heven ⟨0, hn⟩
    rw [completeGraph_fin_degree] at hdeg
    rw [completeGraph_fin_card_edgeFinset] at hdvd
    by_cases h1 : n = 1
    · subst h1; decide
    · obtain ⟨k, hk⟩ := hdeg
      have hm_odd : Odd n := ⟨k, by omega⟩
      by_cases h3 : n = 3
      · subst h3; exact absurd hdvd (by decide)
      · exact (four_cycle_system_admissible_iff n hn).mp (Or.inr ⟨by omega, hm_odd, hdvd⟩)
  · intro hmod
    by_cases h1 : n = 1
    · subst h1
      have hbot : completeGraph (Fin 1) = ⊥ := by
        ext a b; rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]; simp
      rw [hbot]
      exact hasHDecomposition_bot
    · have hh : 0 < n / 8 := by omega
      have hcard : Fintype.card (U24CSV (n / 8)) = n := by rw [card_u24csV]; omega
      let e : U24CSV (n / 8) ≃ Fin n := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
      exact (SimpleGraph.Iso.completeGraph e).hasHDecomposition_iff.mp
        (u24cs_exists_decomp_of_pos (n / 8) hh)

/-- **Theorem `thm: U24CS`** (L363–366, L575–660): for every finite vertex type `V` of
admissible order `n ≥ 49` (`n % 8 = 1`), `completeGraph V` admits a uniquely `2`-colourable
`4`-cycle decomposition. -/
theorem exists_uniquely_two_colorable_four_cycle_system {V : Type*} [Fintype V]
    (hge : 49 ≤ Fintype.card V) (hmod : Fintype.card V % 8 = 1) :
    ∃ (ι : Type) (B : ι → (completeGraph V).Subgraph),
      (completeGraph V).IsHDecomposition (cycleGraph 4) B ∧ IsUniquelyDecompColorable B 2 := by
  let h : ℕ := Fintype.card V / 8
  have hh : 6 ≤ h := by omega
  have hcard : Fintype.card (U24CSV h) = Fintype.card V := by
    rw [card_u24csV]; dsimp [h]; omega
  let e : U24CSV h ≃ V := Fintype.equivOfCardEq hcard
  let eG : completeGraph (U24CSV h) ≃g completeGraph V := SimpleGraph.Iso.completeGraph e
  exact ⟨_, fun q ↦ (u24csDecomp h hh q).map eG.toHom,
    (u24csDecomp_isHDecomposition h hh).congr eG Iso.refl,
    (eG.isUniquelyDecompColorable_iff).mp (u24csDecomp_isUniquelyDecompColorable h hh)⟩

/-- **Theorem `thm: U24CS`** (`Fin n` form): for all `n ≥ 49` with `n % 8 = 1`,
`completeGraph (Fin n)` admits a uniquely `2`-colourable `4`-cycle decomposition. -/
theorem exists_uniquely_two_colorable_four_cycle_system_fin (n : ℕ) (hge : 49 ≤ n)
    (hmod : n % 8 = 1) :
    ∃ (ι : Type) (B : ι → (completeGraph (Fin n)).Subgraph),
      (completeGraph (Fin n)).IsHDecomposition (cycleGraph 4) B ∧ IsUniquelyDecompColorable B 2 :=
  exists_uniquely_two_colorable_four_cycle_system
    (by simpa [Fintype.card_fin] using hge) (by simpa [Fintype.card_fin] using hmod)

/-- **Theorem `thm: U24CS`** (exact-count form): for all `n ≥ 49` with `n % 8 = 1`,
`completeGraph (Fin n)` admits a uniquely `2`-colourable `4`-cycle decomposition indexed by
`Fin (n * (n - 1) / 8)`. -/
theorem exists_uniquely_two_colorable_four_cycle_system_exact (n : ℕ) (hge : 49 ≤ n)
    (hmod : n % 8 = 1) :
    ∃ B : Fin (n * (n - 1) / 8) → (completeGraph (Fin n)).Subgraph,
      (completeGraph (Fin n)).IsHDecomposition (cycleGraph 4) B ∧
        IsUniquelyDecompColorable B 2 := by
  classical
  let h : ℕ := n / 8
  have hh : 6 ≤ h := by omega
  have hcardV : Fintype.card (U24CSV h) = Fintype.card (Fin n) := by
    rw [card_u24csV, Fintype.card_fin]; dsimp [h]; omega
  let e : U24CSV h ≃ Fin n := Fintype.equivOfCardEq hcardV
  let eG : completeGraph (U24CSV h) ≃g completeGraph (Fin n) := SimpleGraph.Iso.completeGraph e
  let eEA : ExclusiviserIdx (Nat.le_trans (by decide : 3 ≤ 6) hh) (fun _ : Fin h ↦ 2)
      (BlockABIdx h hh (fun _ ↦ 2)) ≃ EaDecompIdx h (fun _ ↦ 2) :=
    ⟨fun q ↦ ⟨hh, q⟩, fun p ↦ p.2, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let ι₀ := ExclusiviserIdx (Nat.le_trans (by decide : 3 ≤ 6) hh) (fun _ : Fin h ↦ 2)
    (BlockABIdx h hh (fun _ ↦ 2)) ⊕ (Empty ⊕ Fin h × Fin 9)
  have : ∀ j : Fin 3, Finite (ExclusiviserBlockIdx (BlockABIdx h hh (fun _ ↦ 2)) j) := by
    rintro ⟨j, hj⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · change Finite (BlockABIdx h hh (fun _ ↦ 2)); infer_instance
    · change Finite PEmpty; infer_instance
    · change Finite PEmpty; infer_instance
  let _inst : Fintype ι₀ := Fintype.ofFinite _
  let eSum : ι₀ ≃ EaDecompIdx h (fun _ ↦ 2) ⊕ (Empty ⊕ Fin h × Fin 9) :=
    Equiv.sumCongr eEA (Equiv.refl _)
  let B₀ : ι₀ → (completeGraph (Fin n)).Subgraph :=
    fun q ↦ (u24csDecomp h hh (eSum q)).map eG.toHom
  have hdec₀ : (completeGraph (Fin n)).IsHDecomposition (cycleGraph 4) B₀ :=
    ((u24csDecomp_isHDecomposition h hh).comp_equiv eSum).congr eG Iso.refl
  have huniq₀ : IsUniquelyDecompColorable B₀ 2 :=
    (eG.isUniquelyDecompColorable_iff).mp
      ((isUniquelyDecompColorable_comp_equiv_iff eSum).mpr
        (u24csDecomp_isUniquelyDecompColorable h hh))
  have hedge : (completeGraph (Fin n)).edgeFinset.card =
      Fintype.card ι₀ * (cycleGraph 4).edgeFinset.card := hdec₀.card_edgeFinset_eq
  have hc4 : (cycleGraph 4).edgeFinset.card = 4 := by decide
  have hkn : (completeGraph (Fin n)).edgeFinset.card = n * (n - 1) / 2 :=
    completeGraph_fin_card_edgeFinset n
  have hcardι : Fintype.card ι₀ = n * (n - 1) / 8 := by
    rw [hc4, hkn] at hedge
    omega
  let eIdx : Fin (n * (n - 1) / 8) ≃ ι₀ :=
    ((Fintype.equivFin ι₀).trans (finCongr hcardι)).symm
  exact ⟨B₀ ∘ eIdx, hdec₀.comp_equiv eIdx,
    (isUniquelyDecompColorable_comp_equiv_iff eIdx).mpr huniq₀⟩

end AdmissibilityAndU24CS

end Papers.arxiv_2605_14804
