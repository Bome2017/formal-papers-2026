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

public import Papers.arxiv_2605_14804.CocktailFlower
public import Papers.arxiv_2605_14804.CompleteSystem
public import Papers.arxiv_2605_14804.ExclusivelyAlt
public import Papers.arxiv_2605_14804.FlowerAnchoring

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Uniquely 2-Colourable 4-Cycle Decompositions of Cocktail Party Graphs (`thm: U24CD`)

This module constructs uniquely `2`-colourable `4`-cycle decompositions of the cocktail party
graphs `K_{8h+2t} - I_{4h+t}` for all `h ≥ 6` and `t ≥ 1`, establishing Theorem `thm: U24CD`
(`n ≥ 50` even), together with the Section 1 cocktail party admissibility characterization and
unique-colourability chromaticity propositions.

## Main declarations

* `U24CDV`, `u24cdPartner`, `u24cdOneFactor`, `isKFactor_u24cdOneFactor`, `u24cdGraph`,
  `u24cdCore`, `u24cdPetal`, `u24cdStar_sup_flower`, `u24cdTheta`, `u24cdPetalZeroIso`,
  `u24cdP0`, `u24cdPsi`, `u24cdDecomp`.
* `u24cdDecomp_isHDecomposition`, `u24cdDecomp_isWeakDecompColoring`,
  `u24cdDecomp_isUniquelyDecompColorable`.
* Section 1 admissibility and chromaticity: `cocktail_four_cycle_admissible_arith`,
  `cocktail_four_cycle_decomp_of_isKFactor`, `cocktail_four_cycle_decomp_fin_iff`,
  `cycle_decomp_uniquelyColorable_chromatic`, `cycle_decomp_not_uniquelyColorable_of_card_le`.
* Theorem `thm: U24CD`: `u24cdGraph_isUniquelyDecompColorable`,
  `exists_uniquely_two_colorable_cocktail_decomp`,
  `exists_uniquely_two_colorable_cocktail_decomp_fin`,
  `exists_uniquely_two_colorable_cocktail_decomp_exact`.

## Source correspondence

`U2C4CD_-_arXiv_submission.tex` (`arXiv:2605.14804`):
* Section 1 (line 166): `cocktail_four_cycle_admissible_arith`,
  `cocktail_four_cycle_decomp_of_isKFactor`, `cocktail_four_cycle_decomp_fin_iff`.
* Section 1 (line 175): `cycle_decomp_uniquelyColorable_chromatic`,
  `cycle_decomp_not_uniquelyColorable_of_card_le`.
* Section 1 & Section 3 (`thm: U24CD`, lines 368–371, 662–669, 1262–1277):
  `u24cdDecomp`, `u24cdDecomp_isUniquelyDecompColorable`,
  `exists_uniquely_two_colorable_cocktail_decomp`,
  `exists_uniquely_two_colorable_cocktail_decomp_fin`,
  `exists_uniquely_two_colorable_cocktail_decomp_exact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14804

open SimpleGraph

section CocktailPartyFlower

private lemma fin2_cases' (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

/-- Canonical `(8 * h + 2 * t)`-element vertex type `Fin (2 * t) ⊕ (Fin h × LPoint 2)` for
`K_{8h+2t} - I_{4h+t}`. -/
abbrev U24CDV (h t : ℕ) : Type := Fin (2 * t) ⊕ (Fin h × LPoint 2)

private lemma card_u24cdV (h t : ℕ) : Fintype.card (U24CDV h t) = 8 * h + 2 * t := by
  simp only [U24CDV, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, LPoint.card]
  omega

/-- Canonical `1`-factor involution on `U24CDV h t` pairing `s_{2j} ↔ s_{2j+1}` and
`(i, (fst, snd, 0)) ↔ (i, (fst, snd, 1))`. -/
def u24cdPartner (h t : ℕ) : U24CDV h t → U24CDV h t
  | .inl s => .inl (innerPartner t s)
  | .inr (i, x) => .inr (i, ⟨x.fst, x.snd, x.trd + 1⟩)

@[simp]
theorem u24cdPartner_inl (h t : ℕ) (s : Fin (2 * t)) :
    u24cdPartner h t (.inl s) = .inl (innerPartner t s) := by rfl

@[simp]
theorem u24cdPartner_inr (h t : ℕ) (i : Fin h) (x : LPoint 2) :
    u24cdPartner h t (.inr (i, x)) = .inr (i, ⟨x.fst, x.snd, x.trd + 1⟩) := by rfl

theorem u24cdPartner_involutive (h t : ℕ) : Function.Involutive (u24cdPartner h t) := by
  rintro (s | ⟨i, ⟨a, b, c⟩⟩)
  · simp [innerPartner_involutive t s]
  · simp only [u24cdPartner_inr, Sum.inr.injEq, Prod.mk.injEq, true_and]
    ext <;> dsimp
    rcases fin2_cases' c with rfl | rfl <;> rfl

theorem u24cdPartner_ne (h t : ℕ) (v : U24CDV h t) : u24cdPartner h t v ≠ v := by
  rcases v with s | ⟨i, ⟨a, b, c⟩⟩
  · simp [innerPartner_ne t s]
  · intro heq
    have htrd := congrArg (fun x : LPoint 2 ↦ x.trd) (Prod.mk.inj (Sum.inr.inj heq)).2
    rcases fin2_cases' c with rfl | rfl <;> cases htrd

private lemma isOneFactor_u24cdPartner (h t : ℕ) :
    (⊤ : SimpleGraph (U24CDV h t)).IsOneFactor (u24cdPartner h t) :=
  ⟨u24cdPartner_involutive h t, fun v ↦ (u24cdPartner_ne h t v).symm⟩

/-- Canonical `1`-factor `I_{4h+t}` on `U24CDV h t`. -/
def u24cdOneFactor (h t : ℕ) : SimpleGraph (U24CDV h t) :=
  (isOneFactor_u24cdPartner h t).toSimpleGraph

@[simp]
theorem u24cdOneFactor_adj (h t : ℕ) (u v : U24CDV h t) :
    (u24cdOneFactor h t).Adj u v ↔ u24cdPartner h t u = v := by
  rw [u24cdOneFactor, IsOneFactor.toSimpleGraph_adj]

/-- `u24cdOneFactor h t` is a `1`-factor of `completeGraph (U24CDV h t)`. -/
theorem isKFactor_u24cdOneFactor (h t : ℕ) :
    (completeGraph (U24CDV h t)).IsKFactor (u24cdOneFactor h t) 1 := by
  rw [completeGraph_eq_top]; exact (isOneFactor_u24cdPartner h t).isKFactor_toSimpleGraph

/-- Cocktail party graph `G = K_{8h+2t} - I_{4h+t}` on `U24CDV h t`. -/
def u24cdGraph (h t : ℕ) : SimpleGraph (U24CDV h t) :=
  completeGraph (U24CDV h t) \ u24cdOneFactor h t

/-- Definitional expansion of `u24cdGraph`. -/
theorem u24cdGraph_def (h t : ℕ) :
    u24cdGraph h t = completeGraph (U24CDV h t) \ u24cdOneFactor h t := by rfl

@[simp]
theorem u24cdGraph_adj (h t : ℕ) (u v : U24CDV h t) :
    (u24cdGraph h t).Adj u v ↔ u ≠ v ∧ u24cdPartner h t u ≠ v := by
  simp [u24cdGraph, u24cdOneFactor, IsOneFactor.toSimpleGraph_adj]

/-- Core subgraph `S ≃ cocktailSubGraph t` on `Set.range Sum.inl` inside `u24cdGraph h t`. -/
def u24cdCore (h t : ℕ) : (u24cdGraph h t).Subgraph where
  verts := Set.range Sum.inl
  Adj u v := ∃ s₁ s₂ : Fin (2 * t), u = .inl s₁ ∧ v = .inl s₂ ∧ (cocktailSubGraph t).Adj s₁ s₂
  adj_sub := by
    rintro u v ⟨s₁, s₂, rfl, rfl, hadj⟩
    rw [cocktailSubGraph_adj] at hadj
    rw [u24cdGraph_adj]
    exact ⟨fun heq ↦ hadj.1 (Sum.inl.inj heq), fun heq ↦ hadj.2 (Sum.inl.inj heq)⟩
  edge_vert := by rintro u v ⟨s₁, _, rfl, _, _⟩; exact ⟨s₁, rfl⟩
  symm := ⟨by rintro u v ⟨s₁, s₂, rfl, rfl, hadj⟩; exact ⟨s₂, s₁, rfl, rfl, hadj.symm⟩⟩

@[simp]
theorem mem_u24cdCore_verts (h t : ℕ) (v : U24CDV h t) :
    v ∈ (u24cdCore h t).verts ↔ ∃ s : Fin (2 * t), v = .inl s := by
  simp [u24cdCore, eq_comm]

/-- Petal subgraph `H_i ≃ cocktailGraph t` induced on `Set.range Sum.inl ∪ {.inr (i, x)}` inside
`u24cdGraph h t`. -/
def u24cdPetal (h t : ℕ) (i : Fin h) : (u24cdGraph h t).Subgraph where
  verts := {v : U24CDV h t | (∃ s : Fin (2 * t), v = .inl s) ∨ ∃ x : LPoint 2, v = .inr (i, x)}
  Adj u v := (u24cdGraph h t).Adj u v ∧
    ((∃ s : Fin (2 * t), u = .inl s) ∨ ∃ x : LPoint 2, u = .inr (i, x)) ∧
    ((∃ s : Fin (2 * t), v = .inl s) ∨ ∃ y : LPoint 2, v = .inr (i, y))
  adj_sub hadj := hadj.1
  edge_vert hadj := hadj.2.1
  symm := ⟨fun _ _ hadj ↦ ⟨hadj.1.symm, hadj.2.2, hadj.2.1⟩⟩

@[simp]
theorem mem_u24cdPetal_verts (h t : ℕ) (i : Fin h) (v : U24CDV h t) :
    v ∈ (u24cdPetal h t i).verts ↔
      (∃ s : Fin (2 * t), v = .inl s) ∨ ∃ x : LPoint 2, v = .inr (i, x) := by rfl

private lemma u24cdCore_le_petal (h t : ℕ) (i : Fin h) : u24cdCore h t ≤ u24cdPetal h t i :=
  ⟨fun _ hv ↦ Or.inl ((mem_u24cdCore_verts h t _).mp hv), by
    rintro u v ⟨s₁, s₂, rfl, rfl, hadj⟩
    rw [cocktailSubGraph_adj] at hadj
    exact ⟨(u24cdGraph_adj h t (.inl s₁) (.inl s₂)).mpr
      ⟨fun heq ↦ hadj.1 (Sum.inl.inj heq), fun heq ↦ hadj.2 (Sum.inl.inj heq)⟩,
      Or.inl ⟨s₁, rfl⟩, Or.inl ⟨s₂, rfl⟩⟩⟩

private lemma u24cdCore_ind_petal (h t : ℕ) (hh : 0 < h) ⦃u v : U24CDV h t⦄
    (hu : u ∈ (u24cdCore h t).verts) (hv : v ∈ (u24cdCore h t).verts)
    (hadj : (u24cdPetal h t ⟨0, hh⟩).Adj u v) : (u24cdCore h t).Adj u v := by
  rcases hu with ⟨s₁, rfl⟩; rcases hv with ⟨s₂, rfl⟩
  have h1 := (u24cdGraph_adj h t (.inl s₁) (.inl s₂)).mp hadj.1
  refine ⟨s₁, s₂, rfl, rfl, (cocktailSubGraph_adj t s₁ s₂).mpr ?_⟩
  exact ⟨fun heq ↦ h1.1 (congrArg Sum.inl heq), fun heq ↦ h1.2 (congrArg Sum.inl heq)⟩

private lemma u24cdPetal_inter (h t : ℕ) {i₁ i₂ : Fin h} (hne : i₁ ≠ i₂) :
    (u24cdPetal h t i₁).verts ∩ (u24cdPetal h t i₂).verts = (u24cdCore h t).verts := by
  ext v
  simp only [Set.mem_inter_iff, mem_u24cdPetal_verts, mem_u24cdCore_verts]
  constructor
  · rintro ⟨⟨s, rfl⟩ | ⟨x, rfl⟩, h2⟩
    · exact ⟨s, rfl⟩
    · rcases h2 with ⟨s, hs⟩ | ⟨y, hy⟩
      · exact absurd hs (by simp)
      · exact absurd (Prod.mk.inj (Sum.inr.inj hy)).1 hne
  · rintro ⟨s, rfl⟩; exact ⟨Or.inl ⟨s, rfl⟩, Or.inl ⟨s, rfl⟩⟩

private lemma u24cdPetal_cover (h t : ℕ) (hh : 0 < h) (v : U24CDV h t) :
    ∃ i : Fin h, v ∈ (u24cdPetal h t i).verts := by
  rcases v with s | ⟨i, x⟩
  · exact ⟨⟨0, hh⟩, Or.inl ⟨s, rfl⟩⟩
  · exact ⟨i, Or.inr ⟨x, rfl⟩⟩

private lemma u24cdStar_le_graph (h t : ℕ) : starPartGraph (Fin (2 * t)) h ≤ u24cdGraph h t := by
  rintro (s₁ | ⟨i₁, x₁⟩) (s₂ | ⟨i₂, x₂⟩) hadj
  · exact (not_starPartGraph_adj_inl_left s₁ (.inl s₂) hadj).elim
  · exact (not_starPartGraph_adj_inl_left s₁ (.inr (i₂, x₂)) hadj).elim
  · exact (not_starPartGraph_adj_inl_right (.inr (i₁, x₁)) s₂ hadj).elim
  · rw [starPartGraph_adj_inr_inr] at hadj
    rw [u24cdGraph_adj, u24cdPartner_inr]
    exact ⟨fun heq ↦ hadj (Prod.mk.inj (Sum.inr.inj heq)).1,
      fun heq ↦ hadj (Prod.mk.inj (Sum.inr.inj heq)).1⟩

private lemma u24cdStar_disjoint_flower (h t : ℕ) :
    Disjoint (starPartGraph (Fin (2 * t)) h) (⨆ i : Fin h, (u24cdPetal h t i).spanningCoe) := by
  rw [SimpleGraph.disjoint_left]
  intro u v h1 h2
  rw [iSup_adj] at h2; obtain ⟨i, h2⟩ := h2
  rcases u with _ | ⟨i₁, _⟩
  · exact not_starPartGraph_adj_inl_left _ _ h1
  · rcases v with _ | ⟨i₂, _⟩
    · exact not_starPartGraph_adj_inl_right _ _ h1
    · have hi₁ : i₁ = i := by
        rcases h2.2.1 with ⟨_, ha⟩ | ⟨_, hx⟩
        · exact absurd ha (by simp)
        · exact (Prod.mk.inj (Sum.inr.inj hx)).1
      have hi₂ : i₂ = i := by
        rcases h2.2.2 with ⟨_, hb⟩ | ⟨_, hy⟩
        · exact absurd hb (by simp)
        · exact (Prod.mk.inj (Sum.inr.inj hy)).1
      exact (starPartGraph_adj_inr_inr i₁ i₂ _ _).mp h1 (hi₁.trans hi₂.symm)

/-- Partition of `u24cdGraph h t` into `starPartGraph (Fin (2 * t)) h` and the
`K_{8+2t}-I_{4+t}` petals (`0 < h`). -/
theorem u24cdStar_sup_flower (h t : ℕ) (hh : 0 < h) :
    starPartGraph (Fin (2 * t)) h ⊔ (⨆ i : Fin h, (u24cdPetal h t i).spanningCoe) =
      u24cdGraph h t := by
  refine le_antisymm
    (sup_le (u24cdStar_le_graph h t) (iSup_le fun i ↦ (u24cdPetal h t i).spanningCoe_le))
    fun u v huv ↦ ?_
  rw [sup_adj]
  rcases u with s₁ | ⟨i₁, x₁⟩ <;> rcases v with s₂ | ⟨i₂, x₂⟩
  · right; rw [iSup_adj]
    exact ⟨⟨0, hh⟩, huv, Or.inl ⟨s₁, rfl⟩, Or.inl ⟨s₂, rfl⟩⟩
  · right; rw [iSup_adj]
    exact ⟨i₂, huv, Or.inl ⟨s₁, rfl⟩, Or.inr ⟨x₂, rfl⟩⟩
  · right; rw [iSup_adj]
    exact ⟨i₁, huv, Or.inr ⟨x₁, rfl⟩, Or.inl ⟨s₂, rfl⟩⟩
  · by_cases hi : i₁ = i₂
    · subst hi; right; rw [iSup_adj]
      exact ⟨i₁, huv, Or.inr ⟨x₁, rfl⟩, Or.inr ⟨x₂, rfl⟩⟩
    · left; exact (starPartGraph_adj_inr_inr i₁ i₂ x₁ x₂).mpr hi

private def u24cdCoreInv {h t : ℕ} (v : (u24cdCore h t).verts) : Fin (2 * t) :=
  match hv : v.1 with
  | .inl s => s
  | .inr _ => False.elim (by
      obtain ⟨s, hs⟩ := (mem_u24cdCore_verts h t v.1).mp v.2
      exact Sum.inl_ne_inr (hs.symm.trans hv))

/-- Graph isomorphism `cocktailSubGraph t ≃g (u24cdCore h t).coe`. -/
def u24cdCoreIso (h t : ℕ) : cocktailSubGraph t ≃g (u24cdCore h t).coe where
  toFun s := ⟨.inl s, ⟨s, rfl⟩⟩
  invFun v := u24cdCoreInv v
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s | ⟨i, x⟩, hv⟩
    · rfl
    · exfalso; obtain ⟨s, hs⟩ := (mem_u24cdCore_verts h t _).mp hv
      exact Sum.inr_ne_inl hs
  map_rel_iff' := by
    intro s₁ s₂
    simp only [Subgraph.coe_adj, u24cdCore]
    refine ⟨?_, fun hadj ↦ ⟨s₁, s₂, rfl, rfl, hadj⟩⟩
    rintro ⟨t₁, t₂, ht₁, ht₂, hadj⟩
    cases Sum.inl.inj ht₁; cases Sum.inl.inj ht₂; exact hadj

private def u24cdThetaFun {h t : ℕ} (i : Fin h) : U24CDV h t → U24CDV h t
  | .inl s => .inl s
  | .inr (_, x) => .inr (i, x)

private lemma u24cdThetaFun_mem {h t : ℕ} (i j : Fin h) {v : U24CDV h t}
    (hv : v ∈ (u24cdPetal h t j).verts) :
    u24cdThetaFun i v ∈ (u24cdPetal h t i).verts := by
  rcases v with s | ⟨_, x⟩
  · exact Or.inl ⟨s, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

private lemma u24cdThetaFun_left_inv {h t : ℕ} (hh : 0 < h) (i : Fin h) {v : U24CDV h t}
    (hv : v ∈ (u24cdPetal h t ⟨0, hh⟩).verts) :
    u24cdThetaFun ⟨0, hh⟩ (u24cdThetaFun i v) = v := by
  rcases v with s | ⟨j, x⟩
  · rfl
  · rcases hv with ⟨s, hs⟩ | ⟨x', hx'⟩
    · exact absurd hs (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx'); rfl

private lemma u24cdThetaFun_right_inv {h t : ℕ} (hh : 0 < h) (i : Fin h) {v : U24CDV h t}
    (hv : v ∈ (u24cdPetal h t i).verts) :
    u24cdThetaFun i (u24cdThetaFun ⟨0, hh⟩ v) = v := by
  rcases v with s | ⟨j, x⟩
  · rfl
  · rcases hv with ⟨s, hs⟩ | ⟨x', hx'⟩
    · exact absurd hs (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx'); rfl

private lemma u24cdPartner_thetaFun {h t : ℕ} (i : Fin h) (v : U24CDV h t) :
    u24cdPartner h t (u24cdThetaFun i v) = u24cdThetaFun i (u24cdPartner h t v) := by
  rcases v with s | ⟨_, x⟩ <;> rfl

private lemma u24cdPartner_mem_petal {h t : ℕ} (i : Fin h) {v : U24CDV h t}
    (hv : v ∈ (u24cdPetal h t i).verts) :
    u24cdPartner h t v ∈ (u24cdPetal h t i).verts := by
  rcases v with s | ⟨j, x⟩
  · exact Or.inl ⟨innerPartner t s, rfl⟩
  · rcases hv with ⟨_, hs⟩ | ⟨x', hx'⟩
    · exact absurd hs (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx')
      exact Or.inr ⟨⟨x.fst, x.snd, x.trd + 1⟩, rfl⟩

/-- Graph isomorphism `(u24cdPetal h t ⟨0, hh⟩).coe ≃g (u24cdPetal h t i).coe` fixing
`u24cdCore h t`. -/
def u24cdTheta (h t : ℕ) (hh : 0 < h) (i : Fin h) :
    (u24cdPetal h t ⟨0, hh⟩).coe ≃g (u24cdPetal h t i).coe where
  toFun v := ⟨u24cdThetaFun i v.1, u24cdThetaFun_mem i ⟨0, hh⟩ v.2⟩
  invFun v := ⟨u24cdThetaFun ⟨0, hh⟩ v.1, u24cdThetaFun_mem ⟨0, hh⟩ i v.2⟩
  left_inv v := Subtype.ext (u24cdThetaFun_left_inv hh i v.2)
  right_inv v := Subtype.ext (u24cdThetaFun_right_inv hh i v.2)
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Subgraph.coe_adj, u24cdPetal, u24cdGraph_adj]
    have hinj : u24cdThetaFun i u = u24cdThetaFun i v ↔ u = v :=
      ⟨fun heq ↦ by
        calc u = u24cdThetaFun ⟨0, hh⟩ (u24cdThetaFun i u) :=
              (u24cdThetaFun_left_inv hh i hu).symm
          _ = u24cdThetaFun ⟨0, hh⟩ (u24cdThetaFun i v) := congrArg _ heq
          _ = v := u24cdThetaFun_left_inv hh i hv,
      congrArg _⟩
    have hpart : u24cdPartner h t (u24cdThetaFun i u) = u24cdThetaFun i v ↔
        u24cdPartner h t u = v := by
      rw [u24cdPartner_thetaFun]
      exact ⟨fun heq ↦ by
        calc u24cdPartner h t u
            = u24cdThetaFun ⟨0, hh⟩ (u24cdThetaFun i (u24cdPartner h t u)) :=
              (u24cdThetaFun_left_inv hh i (u24cdPartner_mem_petal ⟨0, hh⟩ hu)).symm
          _ = u24cdThetaFun ⟨0, hh⟩ (u24cdThetaFun i v) := congrArg _ heq
          _ = v := u24cdThetaFun_left_inv hh i hv,
      congrArg _⟩
    refine ⟨fun ⟨⟨hne, hnp⟩, _⟩ ↦ ⟨⟨fun heq ↦ hne (hinj.mpr heq),
        fun heq ↦ hnp (hpart.mpr heq)⟩, hu, hv⟩,
      fun ⟨⟨hne, hnp⟩, _⟩ ↦ ⟨⟨fun heq ↦ hne (hinj.mp heq), fun heq ↦ hnp (hpart.mp heq)⟩,
        u24cdThetaFun_mem i ⟨0, hh⟩ hu, u24cdThetaFun_mem i ⟨0, hh⟩ hv⟩⟩

private lemma u24cdTheta_zero (h t : ℕ) (hh : 0 < h) :
    u24cdTheta h t hh ⟨0, hh⟩ = Iso.refl := by
  ext ⟨v, hv⟩
  rcases v with s | ⟨j, x⟩
  · rfl
  · rcases hv with ⟨_, hs⟩ | ⟨x', hx'⟩
    · exact absurd hs (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx'); rfl

private lemma u24cdTheta_fix (h t : ℕ) (hh : 0 < h) (i : Fin h) (s : U24CDV h t)
    (hs : s ∈ (u24cdCore h t).verts) :
    (u24cdTheta h t hh i ⟨s, (u24cdCore_le_petal h t ⟨0, hh⟩).1 hs⟩).1 = s := by
  rw [mem_u24cdCore_verts] at hs
  obtain ⟨s₀, rfl⟩ := hs
  rfl

private def fin8ToLPoint2 (m : Fin 8) : LPoint 2 :=
  if _ : m.val < 4 then ⟨⟨m.val / 2, by omega⟩, ⟨m.val % 2, by omega⟩, 0⟩
  else ⟨⟨(m.val - 4) / 2, by omega⟩, ⟨(m.val - 4) % 2, by omega⟩, 1⟩

private def lpoint2ToFin8 (x : LPoint 2) : Fin 8 :=
  if x.trd = 0 then
    ⟨2 * x.fst.val + x.snd.val, by have := x.fst.isLt; have := x.snd.isLt; omega⟩
  else
    ⟨4 + (2 * x.fst.val + x.snd.val), by have := x.fst.isLt; have := x.snd.isLt; omega⟩

private lemma fin8ToLPoint2_left_inv (m : Fin 8) :
    lpoint2ToFin8 (fin8ToLPoint2 m) = m := by
  fin_cases m <;> rfl

private lemma fin8ToLPoint2_right_inv (x : LPoint 2) :
    fin8ToLPoint2 (lpoint2ToFin8 x) = x := by
  rcases x with ⟨a, b, c⟩
  rcases fin2_cases' a with rfl | rfl <;>
    rcases fin2_cases' b with rfl | rfl <;>
    rcases fin2_cases' c with rfl | rfl <;> rfl

private lemma fin8ToLPoint2_add_four (m : Fin 8) :
    fin8ToLPoint2 (m + 4) =
      ⟨(fin8ToLPoint2 m).fst, (fin8ToLPoint2 m).snd, (fin8ToLPoint2 m).trd + 1⟩ := by
  fin_cases m <;> rfl

private lemma fin8ToLPoint2_trd (m : Fin 8) :
    (fin8ToLPoint2 m).trd = if m.val < 4 then 0 else 1 := by
  fin_cases m <;> rfl

private def u24cdPetalZeroTo (h t : ℕ) (hh : 0 < h) :
    Fin 8 ⊕ Fin (2 * t) → U24CDV h t
  | .inl m => .inr (⟨0, hh⟩, fin8ToLPoint2 m)
  | .inr s => .inl s

private def u24cdPetalZeroFrom {h t : ℕ} : U24CDV h t → Fin 8 ⊕ Fin (2 * t)
  | .inl s => .inr s
  | .inr (_, x) => .inl (lpoint2ToFin8 x)

private lemma u24cdPetalZeroTo_mem (h t : ℕ) (hh : 0 < h) (v : Fin 8 ⊕ Fin (2 * t)) :
    u24cdPetalZeroTo h t hh v ∈ (u24cdPetal h t ⟨0, hh⟩).verts := by
  rcases v with m | s
  · exact Or.inr ⟨fin8ToLPoint2 m, rfl⟩
  · exact Or.inl ⟨s, rfl⟩

private lemma u24cdPetalZero_left_inv (h t : ℕ) (hh : 0 < h) (v : Fin 8 ⊕ Fin (2 * t)) :
    u24cdPetalZeroFrom (u24cdPetalZeroTo h t hh v) = v := by
  rcases v with m | s
  · simp [u24cdPetalZeroFrom, u24cdPetalZeroTo, fin8ToLPoint2_left_inv]
  · rfl

private lemma u24cdPetalZero_right_inv {h t : ℕ} (hh : 0 < h) {v : U24CDV h t}
    (hv : v ∈ (u24cdPetal h t ⟨0, hh⟩).verts) :
    u24cdPetalZeroTo h t hh (u24cdPetalZeroFrom v) = v := by
  rcases v with s | ⟨j, x⟩
  · rfl
  · rcases hv with ⟨_, hs⟩ | ⟨x', hx'⟩
    · exact absurd hs (by simp)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hx')
      simp [u24cdPetalZeroFrom, u24cdPetalZeroTo, fin8ToLPoint2_right_inv]

private lemma u24cdPartner_petalZeroTo (h t : ℕ) (hh : 0 < h) (v : Fin 8 ⊕ Fin (2 * t)) :
    u24cdPartner h t (u24cdPetalZeroTo h t hh v) =
      u24cdPetalZeroTo h t hh (cocktailPartner t v) := by
  rcases v with m | s
  · simp only [u24cdPetalZeroTo, u24cdPartner_inr, cocktailPartner_inl,
      fin8ToLPoint2_add_four]
  · simp only [u24cdPetalZeroTo, u24cdPartner_inl, cocktailPartner_inr]

/-- Graph isomorphism `cocktailGraph t ≃g (u24cdPetal h t ⟨0, hh⟩).coe`. -/
def u24cdPetalZeroIso (h t : ℕ) (hh : 0 < h) :
    cocktailGraph t ≃g (u24cdPetal h t ⟨0, hh⟩).coe where
  toFun v := ⟨u24cdPetalZeroTo h t hh v, u24cdPetalZeroTo_mem h t hh v⟩
  invFun v := u24cdPetalZeroFrom v.1
  left_inv v := u24cdPetalZero_left_inv h t hh v
  right_inv v := Subtype.ext (u24cdPetalZero_right_inv hh v.2)
  map_rel_iff' := by
    intro u v
    change ((u24cdGraph h t).Adj (u24cdPetalZeroTo h t hh u) (u24cdPetalZeroTo h t hh v) ∧
        u24cdPetalZeroTo h t hh u ∈ (u24cdPetal h t ⟨0, hh⟩).verts ∧
        u24cdPetalZeroTo h t hh v ∈ (u24cdPetal h t ⟨0, hh⟩).verts) ↔
      (cocktailGraph t).Adj u v
    rw [u24cdGraph_adj, cocktailGraph_adj]
    have hinj : u24cdPetalZeroTo h t hh u = u24cdPetalZeroTo h t hh v ↔ u = v :=
      ⟨fun heq ↦ by
        have h0 := congrArg (u24cdPetalZeroFrom (h := h) (t := t)) heq
        rwa [u24cdPetalZero_left_inv, u24cdPetalZero_left_inv] at h0,
      congrArg _⟩
    have hpart : u24cdPartner h t (u24cdPetalZeroTo h t hh u) = u24cdPetalZeroTo h t hh v ↔
        cocktailPartner t u = v := by
      rw [u24cdPartner_petalZeroTo]
      exact ⟨fun heq ↦ by
        have h0 := congrArg (u24cdPetalZeroFrom (h := h) (t := t)) heq
        rwa [u24cdPetalZero_left_inv, u24cdPetalZero_left_inv] at h0,
      congrArg _⟩
    simp only [ne_eq, hinj, hpart, u24cdPetalZeroTo_mem h t hh, and_true]

/-- Part-zero anchor sets `{A₀, B₀}` for `u24cdPetal h t ⟨0, hh⟩`. -/
def u24cdP0 (h t : ℕ) (hh : 0 < h) : Fin 2 → Set (U24CDV h t) :=
  ![{v | ∃ x : LPoint 2, v = .inr (⟨0, hh⟩, x) ∧ x.trd = 0},
    {v | ∃ x : LPoint 2, v = .inr (⟨0, hh⟩, x) ∧ x.trd = 1}]

private lemma u24cdP0_sub (h t : ℕ) (hh : 0 < h) (c : Fin 2) :
    u24cdP0 h t hh c ⊆ (u24cdPetal h t ⟨0, hh⟩).verts := by
  intro v hv
  rcases fin2_cases' c with rfl | rfl <;> rcases hv with ⟨x, rfl, _⟩ <;> exact Or.inr ⟨x, rfl⟩

private lemma u24cdP0_image_cocktail (h t : ℕ) (hh : 0 < h) (c : Fin 2) :
    (u24cdPetalZeroIso h t hh) '' ![cocktailP1 t, cocktailP2 t] c =
      Subtype.val ⁻¹' u24cdP0 h t hh c := by
  ext ⟨v, hv⟩
  simp only [Set.mem_image, Set.mem_preimage, Subtype.ext_iff]
  rcases fin2_cases' c with rfl | rfl
  · simp only [Matrix.cons_val_zero, u24cdP0]
    constructor
    · rintro ⟨w, hw, hwv⟩
      rcases w with m | s
      · rw [mem_cocktailP1_inl] at hw
        have htrd : (fin8ToLPoint2 m).trd = 0 := by simp [fin8ToLPoint2_trd, hw]
        exact ⟨fin8ToLPoint2 m, hwv.symm, htrd⟩
      · exact absurd hw (mem_cocktailP1_inr t s)
    · rintro ⟨x, rfl, hx⟩
      refine ⟨.inl (lpoint2ToFin8 x), ?_, ?_⟩
      · rw [mem_cocktailP1_inl]
        rcases x with ⟨a, b, d⟩
        rcases fin2_cases' a with rfl | rfl <;>
          rcases fin2_cases' b with rfl | rfl <;>
          cases hx <;> decide
      · change u24cdPetalZeroTo h t hh (.inl (lpoint2ToFin8 x)) = .inr (⟨0, hh⟩, x)
        simp [u24cdPetalZeroTo, fin8ToLPoint2_right_inv]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, u24cdP0]
    constructor
    · rintro ⟨w, hw, hwv⟩
      rcases w with m | s
      · rw [mem_cocktailP2_inl] at hw
        have htrd : (fin8ToLPoint2 m).trd = 1 := by
          simp [fin8ToLPoint2_trd, show ¬ m.val < 4 by omega]
        exact ⟨fin8ToLPoint2 m, hwv.symm, htrd⟩
      · exact absurd hw (mem_cocktailP2_inr t s)
    · rintro ⟨x, rfl, hx⟩
      refine ⟨.inl (lpoint2ToFin8 x), ?_, ?_⟩
      · rw [mem_cocktailP2_inl]
        rcases x with ⟨a, b, d⟩
        rcases fin2_cases' a with rfl | rfl <;>
          rcases fin2_cases' b with rfl | rfl <;>
          cases hx <;> decide
      · change u24cdPetalZeroTo h t hh (.inl (lpoint2ToFin8 x)) = .inr (⟨0, hh⟩, x)
        simp [u24cdPetalZeroTo, fin8ToLPoint2_right_inv]

/-- Canonical `2`-colouring of `u24cdDecomp`: `.inl s ↦ s.val % 2` and `.inr (_, x) ↦ x.trd`. -/
def u24cdPsi (h t : ℕ) : U24CDV h t → Fin 2
  | .inl s => ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩
  | .inr (_, x) => x.trd

@[simp]
theorem u24cdPsi_inl (h t : ℕ) (s : Fin (2 * t)) :
    u24cdPsi h t (.inl s) = ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩ := by rfl

@[simp]
theorem u24cdPsi_inr (h t : ℕ) (i : Fin h) (x : LPoint 2) :
    u24cdPsi h t (.inr (i, x)) = x.trd := by rfl

private lemma u24cdPsi_comp_petalZeroIso (h t : ℕ) (hh : 0 < h) (v : Fin 8 ⊕ Fin (2 * t)) :
    u24cdPsi h t (u24cdPetalZeroIso h t hh v).1 = cocktailPsi t v := by
  rcases v with m | s
  · change u24cdPsi h t (.inr (⟨0, hh⟩, fin8ToLPoint2 m)) = cocktailPsi t (.inl m)
    rw [u24cdPsi_inr, cocktailPsi_inl, fin8ToLPoint2_trd]
  · change u24cdPsi h t (.inl s) = cocktailPsi t (.inr s)
    rw [u24cdPsi_inl, cocktailPsi_inr]

private lemma u24cdPsi_weak_flower (h t : ℕ) (hh : 0 < h) (ht : 1 ≤ t) :
    IsWeakDecompColoring
      (flowerDecompIn (S := u24cdCore h t) hh (u24cdPetal h t) (u24cdTheta h t hh)
        (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
        (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh).toHom))
      (u24cdPsi h t) := by
  have hw := isWeakDecompColoring_cocktailDecomp t ht
  rw [cocktailDecomp_def, isWeakDecompColoring_sum_elim_iff] at hw
  rw [isWeakDecompColoring_flowerDecompIn_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [isWeakDecompColoring_iff]
    intro s
    obtain ⟨u, hu, v, hv, huv⟩ := (isWeakDecompColoring_iff.mp hw.1) s
    rw [Subgraph.map_verts] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have hu_in : u24cdCoreIso h t u' ∈
        ((cocktailSDecomp t s).map (u24cdCoreIso h t).toHom).verts := ⟨u', hu', rfl⟩
    have hv_in : u24cdCoreIso h t v' ∈
        ((cocktailSDecomp t s).map (u24cdCoreIso h t).toHom).verts := ⟨v', hv', rfl⟩
    refine ⟨_, hu_in, _, hv_in, ?_⟩
    have hcu : u24cdPsi h t (u24cdCoreIso h t u').1 = cocktailPsi t (cocktailSubHom t u') := by
      change u24cdPsi h t (.inl u') = cocktailPsi t (cocktailSubHom t u')
      rw [u24cdPsi_inl, cocktailSubHom_apply, cocktailPsi_inr]
    have hcv : u24cdPsi h t (u24cdCoreIso h t v').1 = cocktailPsi t (cocktailSubHom t v') := by
      change u24cdPsi h t (.inl v') = cocktailPsi t (cocktailSubHom t v')
      rw [u24cdPsi_inl, cocktailSubHom_apply, cocktailPsi_inr]
    rwa [hcu, hcv]
  · rw [isWeakDecompColoring_iff]
    intro d
    obtain ⟨u, hu, v, hv, huv⟩ := (isWeakDecompColoring_iff.mp hw.2) d
    have hu' : u24cdPetalZeroIso h t hh u ∈
        ((cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh).toHom).verts := ⟨u, hu, rfl⟩
    have hv' : u24cdPetalZeroIso h t hh v ∈
        ((cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh).toHom).verts := ⟨v, hv, rfl⟩
    refine ⟨_, hu', _, hv', ?_⟩
    have hinv : ∀ p : (u24cdPetal h t ⟨0, hh⟩).verts,
        u24cdPsi h t (u24cdTheta h t hh i p).1 = u24cdPsi h t p.1 := by
      rintro ⟨v, _⟩; rcases v with s | ⟨j, x⟩ <;> rfl
    rw [hinv, hinv, u24cdPsi_comp_petalZeroIso h t hh u, u24cdPsi_comp_petalZeroIso h t hh v]
    exact huv

private lemma u24cdFlowerAnchors_eq (h t : ℕ) (hh : 0 < h) (i : Fin h) :
    flowerAnchors hh (u24cdPetal h t) (u24cdTheta h t hh) (u24cdP0 h t hh) i =
      fun c ↦ {v | ∃ x : LPoint 2, v = .inr (i, x) ∧ x.trd = c} := by
  funext c
  ext v
  rw [mem_flowerAnchors]
  rcases fin2_cases' c with rfl | rfl
  · dsimp only [u24cdP0, Matrix.cons_val_zero]
    constructor
    · rintro ⟨hv, x, hx, htrd⟩
      have heq : (u24cdTheta h t hh i).symm ⟨v, hv⟩ =
          ⟨.inr (⟨0, hh⟩, x), Or.inr ⟨x, rfl⟩⟩ := Subtype.ext hx
      have hθ := congrArg (fun p ↦ (u24cdTheta h t hh i p).1) heq
      simp only [(u24cdTheta h t hh i).apply_symm_apply] at hθ
      exact ⟨x, hθ, htrd⟩
    · rintro ⟨x, rfl, htrd⟩
      exact ⟨Or.inr ⟨x, rfl⟩, x, rfl, htrd⟩
  · dsimp only [u24cdP0, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor
    · rintro ⟨hv, x, hx, htrd⟩
      have heq : (u24cdTheta h t hh i).symm ⟨v, hv⟩ =
          ⟨.inr (⟨0, hh⟩, x), Or.inr ⟨x, rfl⟩⟩ := Subtype.ext hx
      have hθ := congrArg (fun p ↦ (u24cdTheta h t hh i p).1) heq
      simp only [(u24cdTheta h t hh i).apply_symm_apply] at hθ
      exact ⟨x, hθ, htrd⟩
    · rintro ⟨x, rfl, htrd⟩
      exact ⟨Or.inr ⟨x, rfl⟩, x, rfl, htrd⟩

private lemma u24cdPetalZero_decomp_eq (h t : ℕ) (hh : 0 < h) :
    Sum.elim
        (fun s ↦ ((cocktailSDecomp t s).map (u24cdCoreIso h t).toHom).map
          (Subgraph.inclusion (u24cdCore_le_petal h t ⟨0, hh⟩)))
        (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh).toHom) =
      fun x ↦ (cocktailDecomp t x).map (u24cdPetalZeroIso h t hh).toHom := by
  funext x
  rcases x with s | d
  · simp only [Sum.elim_inl, cocktailDecomp_inl, ← Subgraph.map_comp]
    congr 1
    ext u
    change ((Subgraph.inclusion (u24cdCore_le_petal h t ⟨0, hh⟩)) (u24cdCoreIso h t u)).1 =
      (u24cdPetalZeroIso h t hh (cocktailSubHom t u)).1
    rw [cocktailSubHom_apply]
    rfl
  · simp only [Sum.elim_inr, cocktailDecomp_inr]

private lemma u24cd_isHDecomposition_flower (h t : ℕ) (hh : 0 < h) (ht : 1 ≤ t) :
    (⨆ i : Fin h, (u24cdPetal h t i).spanningCoe).IsHDecomposition (cycleGraph 4)
      (flowerDecomp hh (u24cdPetal h t) (u24cdCore_le_petal h t ⟨0, hh⟩) (u24cdTheta h t hh)
        (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
        (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh).toHom)) := by
  have hB_S : (u24cdCore h t).coe.IsHDecomposition (cycleGraph 4)
      (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom) :=
    (isHDecomposition_cocktailSDecomp t ht).congr (u24cdCoreIso h t) Iso.refl
  have hB_0 : (u24cdPetal h t ⟨0, hh⟩).coe.IsHDecomposition (cycleGraph 4)
      (Sum.elim
        (fun s ↦ ((cocktailSDecomp t s).map (u24cdCoreIso h t).toHom).map
          (Subgraph.inclusion (u24cdCore_le_petal h t ⟨0, hh⟩)))
        (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh).toHom)) := by
    rw [u24cdPetalZero_decomp_eq]
    exact (isHDecomposition_cocktailDecomp t ht).congr (u24cdPetalZeroIso h t hh) Iso.refl
  exact isHDecomposition_flowerDecomp hh (u24cdPetal h t) (u24cdCore_le_petal h t)
    (fun _ _ hu hv hadj ↦ u24cdCore_ind_petal h t hh hu hv hadj)
    (fun _ _ hne ↦ u24cdPetal_inter h t hne)
    (u24cdTheta h t hh) (u24cdTheta_fix h t hh) hB_S hB_0

/-- The `4`-cycle decomposition of `u24cdGraph h t` constructed from `EA_h` and anchored cocktail
party petals `K_{8+2t} - I_{4+t}` (`6 ≤ h`). -/
def u24cdDecomp (h t : ℕ) (hh : 6 ≤ h) :
    EaDecompIdx h (fun _ ↦ 2) ⊕ (CocktailSIdx t ⊕ Fin h × CocktailDiffIdx t) →
      (u24cdGraph h t).Subgraph :=
  Sum.elim
    (fun q ↦ ((eaDecompUniform h q).map (starPartHom (Fin (2 * t)) h).toHom).map
      (Hom.ofLE (le_trans le_sup_left
        (le_of_eq (u24cdStar_sup_flower h t (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh))))))
    (fun x ↦ flowerDecompIn (S := u24cdCore h t)
      (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh)
      (u24cdPetal h t) (u24cdTheta h t (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh))
      (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
      (fun d ↦ (cocktailDiffDecomp t d).map
        (u24cdPetalZeroIso h t (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh)).toHom) x)

/-- Definitional expansion of `u24cdDecomp`. -/
theorem u24cdDecomp_def (h t : ℕ) (hh : 6 ≤ h) :
    u24cdDecomp h t hh =
      Sum.elim
        (fun q ↦ ((eaDecompUniform h q).map (starPartHom (Fin (2 * t)) h).toHom).map
          (Hom.ofLE (le_trans le_sup_left
            (le_of_eq (u24cdStar_sup_flower h t (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh))))))
        (fun x ↦ flowerDecompIn (S := u24cdCore h t)
          (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh)
          (u24cdPetal h t) (u24cdTheta h t (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh))
          (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
          (fun d ↦ (cocktailDiffDecomp t d).map
            (u24cdPetalZeroIso h t (Nat.lt_of_lt_of_le (by decide : 0 < 6) hh)).toHom) x) := by
  rfl

/-- `u24cdDecomp h t hh` is a `4`-cycle decomposition of `u24cdGraph h t` (`6 ≤ h`, `1 ≤ t`). -/
theorem u24cdDecomp_isHDecomposition (h t : ℕ) (hh : 6 ≤ h) (ht : 1 ≤ t) :
    (u24cdGraph h t).IsHDecomposition (cycleGraph 4) (u24cdDecomp h t hh) := by
  let hh0 : 0 < h := Nat.lt_of_lt_of_le (by decide : 0 < 6) hh
  have h1 := isHDecomposition_lift_star (V₀ := Fin (2 * t)) (eaDecompUniform_isHDecomposition hh)
  have h2 := u24cd_isHDecomposition_flower h t hh0 ht
  have hsum := isHDecomposition_sum_elim_of_disjoint h1 h2
    (u24cdStar_disjoint_flower h t) (u24cdStar_sup_flower h t hh0)
  have heq_fn : flowerDecompIn (S := u24cdCore h t) hh0 (u24cdPetal h t) (u24cdTheta h t hh0)
        (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
        (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh0).toHom) =
      (fun x ↦ (flowerDecomp hh0 (u24cdPetal h t) (u24cdCore_le_petal h t ⟨0, hh0⟩)
        (u24cdTheta h t hh0)
        (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
        (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh0).toHom) x).map
        (Hom.ofLE (le_trans le_sup_right (le_of_eq (u24cdStar_sup_flower h t hh0))))) := by
    funext x
    rw [flowerDecompIn_eq_map_ofLE hh0 (u24cdPetal h t) (u24cdCore_le_petal h t ⟨0, hh0⟩)
      (u24cdTheta h t hh0)
      (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
      (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh0).toHom)
      (le_trans le_sup_right (le_of_eq (u24cdStar_sup_flower h t hh0)))]
  rw [u24cdDecomp_def, heq_fn]
  exact hsum

/-- `u24cdPsi h t` is a weak `2`-colouring of `u24cdDecomp h t hh` (`6 ≤ h`, `1 ≤ t`). -/
theorem u24cdDecomp_isWeakDecompColoring (h t : ℕ) (hh : 6 ≤ h) (ht : 1 ≤ t) :
    IsWeakDecompColoring (u24cdDecomp h t hh) (u24cdPsi h t) := by
  let hh0 : 0 < h := Nat.lt_of_lt_of_le (by decide : 0 < 6) hh
  rw [u24cdDecomp_def, isWeakDecompColoring_sum_elim_iff]
  refine ⟨?_, ?_⟩
  · simp only [isWeakDecompColoring_map_ofLE_iff, isWeakDecompColoring_lift_star]
    rw [eaDecompUniform_def]
    exact isWeakDecompColoring_eaDecomp_trd h hh (fun _ ↦ 2) fun _ ↦ le_rfl
  · exact u24cdPsi_weak_flower h t hh0 ht

/-- `u24cdDecomp h t hh` is uniquely `2`-colourable (`thm: U24CD` core construction). -/
theorem u24cdDecomp_isUniquelyDecompColorable (h t : ℕ) (hh : 6 ≤ h) (ht : 1 ≤ t) :
    IsUniquelyDecompColorable (u24cdDecomp h t hh) 2 := by
  let hh0 : 0 < h := Nat.lt_of_lt_of_le (by decide : 0 < 6) hh
  let v₀ : U24CDV h t := .inr (⟨0, hh0⟩, ⟨0, 0, 0⟩)
  rw [isUniquelyDecompColorable_two_iff_isAnchored_singleton (u24cdDecomp h t hh) v₀,
    isAnchored_iff]
  have hdisj : Pairwise (fun c₁ c₂ : Fin 2 ↦
      Disjoint (![({v₀} : Set (U24CDV h t)), ∅] c₁) (![({v₀} : Set (U24CDV h t)), ∅] c₂)) := by
    intro c₁ c₂ hne
    rcases fin2_cases' c₁ with rfl | rfl <;> rcases fin2_cases' c₂ with rfl | rfl
    · exact absurd rfl hne
    · simp
    · simp
    · exact absurd rfl hne
  have hanch_ct : IsAnchored
      (Sum.elim
        (fun s ↦ ((cocktailSDecomp t s).map (u24cdCoreIso h t).toHom).map
          (Subgraph.inclusion (u24cdCore_le_petal h t ⟨0, hh0⟩)))
        (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh0).toHom))
      (fun c : Fin 2 ↦ Subtype.val ⁻¹' u24cdP0 h t hh0 c) := by
    have heq : (fun c : Fin 2 ↦ Subtype.val ⁻¹' u24cdP0 h t hh0 c) =
        fun c ↦ (u24cdPetalZeroIso h t hh0) '' ![cocktailP1 t, cocktailP2 t] c := by
      funext c; exact (u24cdP0_image_cocktail h t hh0 c).symm
    rw [heq, u24cdPetalZero_decomp_eq]
    exact (isAnchored_map_iso_iff (u24cdPetalZeroIso h t hh0)
      (cocktailDecomp t) ![cocktailP1 t, cocktailP2 t]).mpr (cocktailDecomp_isAnchored t ht)
  have hS_ne : (u24cdCore h t).verts.Nonempty :=
    ⟨.inl ⟨0, by omega⟩, (mem_u24cdCore_verts h t _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩
  have hproto := flowerDecompIn_isProtoAnchored_two hh0 (u24cdPetal h t) hS_ne
    (u24cdCore_le_petal h t) (fun _ _ hne ↦ u24cdPetal_inter h t hne)
    (u24cdPetal_cover h t hh0) (u24cdTheta h t hh0) (u24cdTheta_zero h t hh0)
    (u24cdTheta_fix h t hh0)
    (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
    (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh0).toHom)
    (u24cdP0 h t hh0) (u24cdP0_sub h t hh0) hanch_ct
  have hpsi_het : ∀ i : Fin h, AreHeterochromatic
      (flowerAnchors hh0 (u24cdPetal h t) (u24cdTheta h t hh0) (u24cdP0 h t hh0) i)
      (u24cdPsi h t) := by
    intro i
    rw [u24cdFlowerAnchors_eq h t hh0 i, areHeterochromatic_iff]
    refine ⟨?_, ?_⟩
    · rintro j _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [u24cdPsi_inr, hx, hy]
    · rintro j₁ j₂ hne _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [u24cdPsi_inr, hx, hy, hne]
  have hpsi_0 : ∀ (hr : 0 < h) (c : Fin 2) (v : U24CDV h t),
      v ∈ flowerAnchors hh0 (u24cdPetal h t) (u24cdTheta h t hh0)
        (u24cdP0 h t hh0) ⟨0, hr⟩ c →
      u24cdPsi h t v = c := by
    intro hr c v hv
    rw [u24cdFlowerAnchors_eq h t hh0 ⟨0, hr⟩] at hv
    rcases hv with ⟨x, rfl, hx⟩
    simp [u24cdPsi_inr, hx]
  have hhet_anchor : AreHeterochromatic ![({v₀} : Set (U24CDV h t)), ∅] (u24cdPsi h t) := by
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
  have hbase_anchor : ∀ (c : Fin 2) (v : U24CDV h t),
      v ∈ ![({v₀} : Set (U24CDV h t)), ∅] c → u24cdPsi h t v = c := by
    intro c v hv
    rcases fin2_cases' c with rfl | rfl
    · simp only [Matrix.cons_val_zero, Set.mem_singleton_iff] at hv; subst hv; rfl
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_empty_iff_false] at hv
  refine ⟨by decide, hdisj, u24cdPsi h t,
    ⟨u24cdDecomp_isWeakDecompColoring h t hh ht, hhet_anchor, hbase_anchor⟩, ?_⟩
  rintro φ ⟨hφ_weak, _, hφ_0⟩
  rw [u24cdDecomp_def, isWeakDecompColoring_sum_elim_iff] at hφ_weak
  have hstar := hφ_weak.1
  simp only [isWeakDecompColoring_map_ofLE_iff, isWeakDecompColoring_lift_star] at hstar
  have hfl : IsWeakDecompColoring (flowerDecompIn (S := u24cdCore h t) hh0 (u24cdPetal h t)
      (u24cdTheta h t hh0)
      (fun s ↦ (cocktailSDecomp t s).map (u24cdCoreIso h t).toHom)
      (fun d ↦ (cocktailDiffDecomp t d).map (u24cdPetalZeroIso h t hh0).toHom)) φ :=
    hφ_weak.2
  have hφ_het : ∀ i : Fin h, AreHeterochromatic
      (flowerAnchors hh0 (u24cdPetal h t) (u24cdTheta h t hh0) (u24cdP0 h t hh0) i) φ := by
    intro i
    rw [u24cdFlowerAnchors_eq h t hh0 i]
    obtain ⟨_, hhet⟩ := eaDecompUniform_part_trd_dichotomy hh hstar i
    rw [areHeterochromatic_iff] at hhet ⊢
    refine ⟨fun j u v hu hv ↦ ?_, fun j₁ j₂ hne u v hu hv ↦ ?_⟩
    · rcases hu with ⟨x, rfl, hx⟩; rcases hv with ⟨y, rfl, hy⟩
      exact hhet.1 j ⟨i, x⟩ ⟨i, y⟩ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    · rcases hu with ⟨x, rfl, hx⟩; rcases hv with ⟨y, rfl, hy⟩
      exact hhet.2 j₁ j₂ hne ⟨i, x⟩ ⟨i, y⟩ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  have hφ_0_anchor : ∀ (hr : 0 < h) (c : Fin 2) (v : U24CDV h t),
      v ∈ flowerAnchors hh0 (u24cdPetal h t) (u24cdTheta h t hh0)
        (u24cdP0 h t hh0) ⟨0, hr⟩ c →
      φ v = c := by
    intro hr c v hv
    rw [u24cdFlowerAnchors_eq h t hh0 ⟨0, hr⟩] at hv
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
        have ht0 := (hc₀ x).mp h0; rw [hx] at ht0; exact absurd ht0 (by decide)
      exact (fin2_cases' (φ (.inr (⟨0, hr⟩, x)))).resolve_left hne
  exact hproto.unique hfl hφ_het hφ_0_anchor (u24cdPsi_weak_flower h t hh0 ht) hpsi_het hpsi_0

end CocktailPartyFlower

section AdmissibilityChromaticityAndU24CD

/-- Section 1 arithmetic equivalence for `4`-cycle decompositions of cocktail party graphs
(`L166`): for `2 ≤ n`, `(n = 2 ∨ (4 ≤ n ∧ Even n ∧ 4 ∣ n * (n - 2) / 2)) ↔ Even n`. -/
theorem cocktail_four_cycle_admissible_arith (n : ℕ) (hn : 2 ≤ n) :
    (n = 2 ∨ (4 ≤ n ∧ Even n ∧ 4 ∣ n * (n - 2) / 2)) ↔ Even n := by
  constructor
  · rintro (rfl | ⟨_, hev, _⟩)
    · exact even_two
    · exact hev
  · intro hev
    by_cases h2 : n = 2
    · exact Or.inl h2
    · right
      obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hev
      refine ⟨by omega, even_two_mul k, ?_⟩
      have heq : (2 * k) * (2 * k - 2) / 2 = 2 * (k * (k - 1)) := by
        rw [show (2 * k) * (2 * k - 2) = 2 * (2 * (k * (k - 1))) by
          rw [show 2 * k - 2 = 2 * (k - 1) by omega]; ring]
        exact Nat.mul_div_right _ (by decide)
      rw [heq]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨m * (m + m - 1), ?_⟩; ring
      · refine ⟨(2 * m + 1) * m, ?_⟩; rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring

private lemma completeGraph_sdiff_eq_bot_of_card_two {V : Type*} [Fintype V]
    (h2 : Fintype.card V = 2) {I : SimpleGraph V} (hI : (completeGraph V).IsKFactor I 1) :
    completeGraph V \ I = ⊥ := by
  classical
  ext u v
  simp only [sdiff_adj, completeGraph_eq_top, top_adj, bot_adj, iff_false, not_and, not_not]
  intro huv
  obtain ⟨μ, hμ, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hI
  have hcard : (Finset.univ.erase u).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h2]
  have hmem1 : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hmem2 : μ u ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨hμ.ne u, Finset.mem_univ (μ u)⟩
  have heq : μ u = v := Finset.card_le_one.mp hcard.le (μ u) hmem2 v hmem1
  exact (hμ.toSimpleGraph_adj u v).mpr heq

/-- Section 1 cocktail party admissibility theorem (L166): for any finite vertex type `V` with
`2 ≤ Fintype.card V` and any `1`-factor `I` of `completeGraph V`, `completeGraph V \ I` admits a
`4`-cycle decomposition. -/
theorem cocktail_four_cycle_decomp_of_isKFactor {V : Type*} [Fintype V]
    (h2 : 2 ≤ Fintype.card V) {I : SimpleGraph V} (hI : (completeGraph V).IsKFactor I 1) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph 4) := by
  by_cases hcard2 : Fintype.card V = 2
  · rw [completeGraph_sdiff_eq_bot_of_card_two hcard2 hI]
    exact hasHDecomposition_bot
  · have hev : Even (Fintype.card V) := even_card_of_isKFactor_one hI
    obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hev
    have h4 : 4 ≤ Fintype.card V := by omega
    exact even_four_cycle_decomposition hev h4 hI

/-- Section 1 cocktail party admissibility characterization (L166): for `2 ≤ n`, there exists a
`1`-factor `I` of `completeGraph (Fin n)` such that `completeGraph (Fin n) \ I` admits a
`4`-cycle decomposition if and only if `Even n`. -/
theorem cocktail_four_cycle_decomp_fin_iff (n : ℕ) (h2 : 2 ≤ n) :
    (∃ I : SimpleGraph (Fin n), (completeGraph (Fin n)).IsKFactor I 1 ∧
      (completeGraph (Fin n) \ I).HasHDecomposition (cycleGraph 4)) ↔ Even n := by
  constructor
  · rintro ⟨I, hI, _⟩
    simpa [Fintype.card_fin] using even_card_of_isKFactor_one hI
  · intro hev
    obtain ⟨t, rfl⟩ := even_iff_exists_two_mul.mp hev
    let I : SimpleGraph (Fin (2 * t)) := innerOneFactor t
    have hI : (completeGraph (Fin (2 * t))).IsKFactor I 1 := by
      rw [completeGraph_eq_top]; exact isKFactor_innerOneFactor t
    exact ⟨I, hI, cocktail_four_cycle_decomp_of_isKFactor (by simpa using h2) hI⟩

/-- Section 1 chromaticity property (L175): every uniquely `k`-colourable `m`-cycle
decomposition (`3 ≤ m`) of a graph on `n > 1` vertices is weakly `k`-chromatic. -/
theorem cycle_decomp_uniquelyColorable_chromatic {V ι : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} {B : ι → G.Subgraph} {k : ℕ}
    (hn : 1 < Fintype.card V) (hm : 3 ≤ m) (hB : G.IsHDecomposition (cycleGraph m) B)
    (huniq : IsUniquelyDecompColorable B k) :
    IsWeakDecompChromatic B k := by
  refine huniq.isWeakDecompChromatic hn (fun i ↦ ?_)
  obtain ⟨ei⟩ := hB.iso i
  have hnc : (B i).verts.ncard = m := by
    rw [← Nat.card_coe_set_eq (B i).verts, Nat.card_congr ei.toEquiv, Nat.card_fin]
  omega

/-- Section 1 chromaticity non-existence property (L175): if `Fintype.card V ≤ k` (`1 < n`,
`3 ≤ m`), then no `m`-cycle decomposition of `G` is uniquely `k`-colourable or weakly
`k`-chromatic. -/
theorem cycle_decomp_not_uniquelyColorable_of_card_le {V ι : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} {B : ι → G.Subgraph} {k : ℕ}
    (hn : 1 < Fintype.card V) (hm : 3 ≤ m) (hle : Fintype.card V ≤ k)
    (hB : G.IsHDecomposition (cycleGraph m) B) :
    ¬ IsUniquelyDecompColorable B k ∧ ¬ IsWeakDecompChromatic B k := by
  refine not_isUniquelyDecompColorable_of_card_le hn (fun i ↦ ?_) hle
  obtain ⟨ei⟩ := hB.iso i
  have hnc : (B i).verts.ncard = m := by
    rw [← Nat.card_coe_set_eq (B i).verts, Nat.card_congr ei.toEquiv, Nat.card_fin]
  omega

/-- Explicit `K_{8h+2t} - I_{4h+t}` theorem (`6 ≤ h`, `1 ≤ t`): `u24cdDecomp h t hh` is a
uniquely `2`-colourable `4`-cycle decomposition of `u24cdGraph h t`. -/
theorem u24cdGraph_isUniquelyDecompColorable (h t : ℕ) (hh : 6 ≤ h) (ht : 1 ≤ t) :
    (u24cdGraph h t).IsHDecomposition (cycleGraph 4) (u24cdDecomp h t hh) ∧
      IsUniquelyDecompColorable (u24cdDecomp h t hh) 2 :=
  ⟨u24cdDecomp_isHDecomposition h t hh ht, u24cdDecomp_isUniquelyDecompColorable h t hh ht⟩

/-- **Theorem `thm: U24CD`** (L368–371, L662–669, L1262–1277): for every finite vertex type `V`
of admissible even order `n ≥ 50` and every `1`-factor `I` of `completeGraph V`,
`completeGraph V \ I` admits a uniquely `2`-colourable `4`-cycle decomposition. -/
theorem exists_uniquely_two_colorable_cocktail_decomp {V : Type*} [Fintype V]
    {I : SimpleGraph V} (hI : (completeGraph V).IsKFactor I 1) (hge : 50 ≤ Fintype.card V) :
    ∃ (ι : Type) (B : ι → (completeGraph V \ I).Subgraph),
      (completeGraph V \ I).IsHDecomposition (cycleGraph 4) B ∧ IsUniquelyDecompColorable B 2 := by
  have heven : Even (Fintype.card V) := even_card_of_isKFactor_one hI
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp heven
  let h : ℕ := 6
  let t : ℕ := Fintype.card V / 2 - 24
  have hh : 6 ≤ h := le_rfl
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hcard : Fintype.card (U24CDV h t) = Fintype.card V := by
    rw [card_u24cdV]; dsimp [h, t]; omega
  obtain ⟨eG⟩ :=
    completeGraph_sdiff_iso_of_isKFactor_one hcard (isKFactor_u24cdOneFactor h t) hI
  exact ⟨_, fun q ↦ (u24cdDecomp h t hh q).map eG.toHom,
    (u24cdDecomp_isHDecomposition h t hh ht).congr eG Iso.refl,
    (eG.isUniquelyDecompColorable_iff).mp (u24cdDecomp_isUniquelyDecompColorable h t hh ht)⟩

/-- **Theorem `thm: U24CD`** (`Fin n` form): for every `n ≥ 50` admitting a `1`-factor `I`
(automatically even) of `completeGraph (Fin n)`, `completeGraph (Fin n) \ I` admits a uniquely
`2`-colourable `4`-cycle decomposition. -/
theorem exists_uniquely_two_colorable_cocktail_decomp_fin (n : ℕ) (hge : 50 ≤ n)
    {I : SimpleGraph (Fin n)} (hI : (completeGraph (Fin n)).IsKFactor I 1) :
    ∃ (ι : Type) (B : ι → (completeGraph (Fin n) \ I).Subgraph),
      (completeGraph (Fin n) \ I).IsHDecomposition (cycleGraph 4) B ∧
        IsUniquelyDecompColorable B 2 :=
  exists_uniquely_two_colorable_cocktail_decomp hI (by simpa [Fintype.card_fin] using hge)

private lemma finite_cocktailDiffIdx : ∀ t : ℕ, Finite (CocktailDiffIdx t)
  | 0 => show Finite Empty from inferInstance
  | 1 => show Finite (Fin 10) from inferInstance
  | 2 => show Finite (Fin 14) from inferInstance
  | 3 => show Finite (Fin 18) from inferInstance
  | 4 => show Finite (Fin 22) from inferInstance
  | n + 5 =>
    have : Finite (CocktailDiffIdx (n + 4)) := finite_cocktailDiffIdx (n + 4)
    show Finite (CocktailDiffIdx (n + 4) ⊕ Fin 4) from inferInstance

private lemma finite_cocktailSIdx : ∀ t : ℕ, Finite (CocktailSIdx t)
  | 0 => show Finite Empty from inferInstance
  | 1 => show Finite (Fin 0) from inferInstance
  | 2 => show Finite (Fin 1) from inferInstance
  | 3 => show Finite (Fin 3) from inferInstance
  | 4 => show Finite (Fin 6) from inferInstance
  | n + 5 =>
    have : Finite (CocktailSIdx (n + 1)) := finite_cocktailSIdx (n + 1)
    have : Finite (CocktailDiffIdx (n + 1)) := finite_cocktailDiffIdx (n + 1)
    show Finite (CocktailSIdx (n + 1) ⊕ CocktailDiffIdx (n + 1)) from inferInstance

private lemma cocktail_fin_card_edgeFinset (n : ℕ) (hn : 2 ≤ n)
    {I : SimpleGraph (Fin n)} [DecidableRel I.Adj]
    (hI : (completeGraph (Fin n)).IsKFactor I 1) :
    2 * (completeGraph (Fin n) \ I).edgeFinset.card = n * (n - 2) := by
  have hdeg : ∀ v : Fin n, (completeGraph (Fin n) \ I).degree v = n - 2 := fun v ↦ by
    have hsub : I.neighborFinset v ⊆ (completeGraph (Fin n)).neighborFinset v := fun w hw ↦ by
      rw [mem_neighborFinset] at hw ⊢
      exact hI.le hw
    have hset : (completeGraph (Fin n) \ I).neighborFinset v =
        (completeGraph (Fin n)).neighborFinset v \ I.neighborFinset v := by
      ext w; simp [mem_neighborFinset]
    have hKdeg : (completeGraph (Fin n)).degree v = n - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (completeGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
        ext w; simp [ne_comm]
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have hIdeg : I.degree v = 1 := hI.degree_eq v
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_sdiff_of_subset hsub,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hKdeg, hIdeg]
    omega
  have h2 := (completeGraph (Fin n) \ I).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  convert h2.symm

/-- **Theorem `thm: U24CD`** (exact-count form): for every `n ≥ 50` admitting a `1`-factor `I`
(automatically even) of `completeGraph (Fin n)`, `completeGraph (Fin n) \ I` admits a uniquely
`2`-colourable `4`-cycle decomposition indexed by `Fin (n * (n - 2) / 8)`. -/
theorem exists_uniquely_two_colorable_cocktail_decomp_exact (n : ℕ) (hge : 50 ≤ n)
    {I : SimpleGraph (Fin n)} (hI : (completeGraph (Fin n)).IsKFactor I 1) :
    ∃ B : Fin (n * (n - 2) / 8) → (completeGraph (Fin n) \ I).Subgraph,
      (completeGraph (Fin n) \ I).IsHDecomposition (cycleGraph 4) B ∧
        IsUniquelyDecompColorable B 2 := by
  classical
  have heven : Even n := by simpa [Fintype.card_fin] using even_card_of_isKFactor_one hI
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp heven
  let h : ℕ := 6
  let t : ℕ := n / 2 - 24
  have hh : 6 ≤ h := le_rfl
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hcardV : Fintype.card (U24CDV h t) = Fintype.card (Fin n) := by
    rw [card_u24cdV, Fintype.card_fin]; dsimp [h, t]; omega
  obtain ⟨eG⟩ :=
    completeGraph_sdiff_iso_of_isKFactor_one hcardV (isKFactor_u24cdOneFactor h t) hI
  let eEA : ExclusiviserIdx (Nat.le_trans (by decide : 3 ≤ 6) hh) (fun _ : Fin h ↦ 2)
      (BlockABIdx h hh (fun _ ↦ 2)) ≃ EaDecompIdx h (fun _ ↦ 2) :=
    ⟨fun q ↦ ⟨hh, q⟩, fun p ↦ p.2, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let ι₀ := ExclusiviserIdx (Nat.le_trans (by decide : 3 ≤ 6) hh) (fun _ : Fin h ↦ 2)
    (BlockABIdx h hh (fun _ ↦ 2)) ⊕ (CocktailSIdx t ⊕ Fin h × CocktailDiffIdx t)
  have : ∀ j : Fin 3, Finite (ExclusiviserBlockIdx (BlockABIdx h hh (fun _ ↦ 2)) j) := by
    rintro ⟨j, hj⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · change Finite (BlockABIdx h hh (fun _ ↦ 2)); infer_instance
    · change Finite PEmpty; infer_instance
    · change Finite PEmpty; infer_instance
  have : Finite (CocktailSIdx t) := finite_cocktailSIdx t
  have : Finite (CocktailDiffIdx t) := finite_cocktailDiffIdx t
  let _inst : Fintype ι₀ := Fintype.ofFinite _
  let eSum : ι₀ ≃ EaDecompIdx h (fun _ ↦ 2) ⊕ (CocktailSIdx t ⊕ Fin h × CocktailDiffIdx t) :=
    Equiv.sumCongr eEA (Equiv.refl _)
  let B₀ : ι₀ → (completeGraph (Fin n) \ I).Subgraph :=
    fun q ↦ (u24cdDecomp h t hh (eSum q)).map eG.toHom
  have hdec₀ : (completeGraph (Fin n) \ I).IsHDecomposition (cycleGraph 4) B₀ :=
    ((u24cdDecomp_isHDecomposition h t hh ht).comp_equiv eSum).congr eG Iso.refl
  have huniq₀ : IsUniquelyDecompColorable B₀ 2 :=
    (eG.isUniquelyDecompColorable_iff).mp
      ((isUniquelyDecompColorable_comp_equiv_iff eSum).mpr
        (u24cdDecomp_isUniquelyDecompColorable h t hh ht))
  have hedge : (completeGraph (Fin n) \ I).edgeFinset.card =
      Fintype.card ι₀ * (cycleGraph 4).edgeFinset.card := by
    convert hdec₀.card_edgeFinset_eq
  have hc4 : (cycleGraph 4).edgeFinset.card = 4 := by decide
  have h2 := cocktail_fin_card_edgeFinset n (by omega) hI
  have hmul : 8 * Fintype.card ι₀ = n * (n - 2) := by
    rw [← h2, hedge, hc4]
    ring
  have hcardι : Fintype.card ι₀ = n * (n - 2) / 8 := by
    symm
    rw [← hmul]
    exact Nat.mul_div_right _ (by decide)
  let eIdx : Fin (n * (n - 2) / 8) ≃ ι₀ :=
    ((Fintype.equivFin ι₀).trans (finCongr hcardι)).symm
  exact ⟨B₀ ∘ eIdx, hdec₀.comp_equiv eIdx,
    (isUniquelyDecompColorable_comp_equiv_iff eIdx).mpr huniq₀⟩

end AdmissibilityChromaticityAndU24CD

end Papers.arxiv_2605_14804
