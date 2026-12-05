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

public import Papers.arxiv_2605_14804.FlowerTables
public import Papers.arxiv_2605_14804.FlowerAnchoring

import Mathlib.Tactic.FinCases

/-!
# Inductive Anchored 4-Cycle Decompositions of Cocktail Party Graphs

This module formalizes Lemma `lem: flower form 2` from Section 3 of the paper: for every integer
`t ≥ 1`, the cocktail party graph `cocktailGraph t` (`\overline{I_{t+4}}`) admits an explicit
`4`-cycle decomposition `cocktailDecomp t` extending a `4`-cycle decomposition `cocktailSDecomp t`
of `cocktailSubGraph t` (`\overline{I'_t}`) and anchored to `![cocktailP1 t, cocktailP2 t]`, and
transports this result to arbitrary finite cocktail party graphs `completeGraph V \ I_H`.

## Main declarations

* Structural maps: `cocktailLiftEmb`, `cocktailLiftHom`, `cocktailLiftLEHom`, `cocktailSubEmb`,
  `cocktailPhi`, `cocktailWingCycle`.
* Inductive decomposition: `CocktailDiffIdx`, `CocktailSIdx`, `cocktailSDecomp`,
  `cocktailDiffDecomp`, `cocktailDecomp`, `isHDecomposition_cocktailSDecomp`,
  `isHDecomposition_cocktailDecomp`.
* Colouring and anchoring: `isWeakDecompColoring_cocktailDecomp`, `cocktailDiff_forces_base_s`,
  `cocktailDecomp_isAnchored`.
* General `1`-factor theorem (`lem: flower form 2`): `cocktailInclusionHom`,
  `exists_iso_cocktailGraph`, `exists_anchored_decomp_cocktail`.

## Source correspondence

`U2C4CD_-_arXiv_submission.tex` (`arXiv:2605.14804`):
* Section 3, Lemma `lem: flower form 2` (lines 1235–1258): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14804

open SimpleGraph

section StructuralMaps

private lemma innerPartner_castLE {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (s : Fin (2 * t₁)) :
    Fin.castLE (by omega) (innerPartner t₁ s) =
      innerPartner t₂ (Fin.castLE (by omega) s) := by
  ext
  by_cases hs : s.val % 2 = 0
  · rw [Fin.val_castLE, innerPartner_even t₁ hs]
    exact (innerPartner_even t₂ (x := Fin.castLE (by omega) s) hs).symm
  · rw [Fin.val_castLE, innerPartner_odd t₁ hs]
    exact (innerPartner_odd t₂ (x := Fin.castLE (by omega) s) hs).symm

/-- Canonical vertex embedding `(Fin 8 ⊕ Fin (2 * t₁)) ↪ (Fin 8 ⊕ Fin (2 * t₂))` for
`t₁ ≤ t₂`. -/
def cocktailLiftLEEmb (t₁ t₂ : ℕ) (h : t₁ ≤ t₂) :
    (Fin 8 ⊕ Fin (2 * t₁)) ↪ (Fin 8 ⊕ Fin (2 * t₂)) where
  toFun
    | .inl m => .inl m
    | .inr s => .inr (Fin.castLE (by omega) s)
  inj' := by
    rintro (m₁ | s₁) (m₂ | s₂) heq
    · simp only [Sum.inl.injEq] at heq; rw [heq]
    · simp only [reduceCtorEq] at heq
    · simp only [reduceCtorEq] at heq
    · simp only [Sum.inr.injEq, Fin.ext_iff, Fin.val_castLE] at heq
      exact congrArg Sum.inr (Fin.ext heq)

@[simp]
theorem cocktailLiftLEEmb_inl (t₁ t₂ : ℕ) (h : t₁ ≤ t₂) (m : Fin 8) :
    cocktailLiftLEEmb t₁ t₂ h (.inl m) = .inl m := by rfl

@[simp]
theorem cocktailLiftLEEmb_inr (t₁ t₂ : ℕ) (h : t₁ ≤ t₂) (s : Fin (2 * t₁)) :
    cocktailLiftLEEmb t₁ t₂ h (.inr s) = .inr (Fin.castLE (by omega) s) := by rfl

private lemma cocktailPartner_cocktailLiftLEEmb {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (x : Fin 8 ⊕ Fin (2 * t₁)) :
    cocktailPartner t₂ (cocktailLiftLEEmb t₁ t₂ h x) =
      cocktailLiftLEEmb t₁ t₂ h (cocktailPartner t₁ x) := by
  rcases x with m | s
  · simp
  · simp [innerPartner_castLE h s]

/-- Graph embedding `cocktailGraph t₁ ↪g cocktailGraph t₂` for `t₁ ≤ t₂`. -/
def cocktailLiftLEHom (t₁ t₂ : ℕ) (h : t₁ ≤ t₂) :
    cocktailGraph t₁ ↪g cocktailGraph t₂ where
  toEmbedding := cocktailLiftLEEmb t₁ t₂ h
  map_rel_iff' := by
    intro u v
    rw [cocktailGraph_adj, cocktailGraph_adj, cocktailPartner_cocktailLiftLEEmb h u]
    simp only [ne_eq, (cocktailLiftLEEmb t₁ t₂ h).injective.eq_iff]

@[simp]
theorem cocktailLiftLEHom_inl (t₁ t₂ : ℕ) (h : t₁ ≤ t₂) (m : Fin 8) :
    cocktailLiftLEHom t₁ t₂ h (.inl m) = .inl m := by rfl

@[simp]
theorem cocktailLiftLEHom_inr (t₁ t₂ : ℕ) (h : t₁ ≤ t₂) (s : Fin (2 * t₁)) :
    cocktailLiftLEHom t₁ t₂ h (.inr s) = .inr (Fin.castLE (by omega) s) := by rfl

theorem cocktailPsi_cocktailLiftLEHom {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (x : Fin 8 ⊕ Fin (2 * t₁)) :
    cocktailPsi t₂ (cocktailLiftLEHom t₁ t₂ h x) = cocktailPsi t₁ x := by
  rcases x with m | s <;> simp

/-- Canonical vertex embedding `(Fin 8 ⊕ Fin (2 * (t - 1))) ↪ (Fin 8 ⊕ Fin (2 * t))`. -/
def cocktailLiftEmb (t : ℕ) :
    (Fin 8 ⊕ Fin (2 * (t - 1))) ↪ (Fin 8 ⊕ Fin (2 * t)) :=
  cocktailLiftLEEmb (t - 1) t (Nat.sub_le t 1)

@[simp]
theorem cocktailLiftEmb_inl (t : ℕ) (m : Fin 8) :
    cocktailLiftEmb t (.inl m) = .inl m := by rfl

@[simp]
theorem cocktailLiftEmb_inr (t : ℕ) (s : Fin (2 * (t - 1))) :
    cocktailLiftEmb t (.inr s) = .inr (Fin.castLE (by omega) s) := by rfl

/-- Graph embedding `cocktailGraph (t - 1) ↪g cocktailGraph t`. -/
def cocktailLiftHom (t : ℕ) : cocktailGraph (t - 1) ↪g cocktailGraph t :=
  cocktailLiftLEHom (t - 1) t (Nat.sub_le t 1)

@[simp]
theorem cocktailLiftHom_inl (t : ℕ) (m : Fin 8) :
    cocktailLiftHom t (.inl m) = .inl m := by rfl

@[simp]
theorem cocktailLiftHom_inr (t : ℕ) (s : Fin (2 * (t - 1))) :
    cocktailLiftHom t (.inr s) = .inr (Fin.castLE (by omega) s) := by rfl

theorem cocktailPsi_cocktailLiftHom (t : ℕ) (x : Fin 8 ⊕ Fin (2 * (t - 1))) :
    cocktailPsi t (cocktailLiftHom t x) = cocktailPsi (t - 1) x :=
  cocktailPsi_cocktailLiftLEHom (Nat.sub_le t 1) x

/-- Canonical vertex embedding `Sum.inr : Fin (2 * t) ↪ Fin 8 ⊕ Fin (2 * t)`. -/
def cocktailSubEmb (t : ℕ) : Fin (2 * t) ↪ Fin 8 ⊕ Fin (2 * t) :=
  ⟨Sum.inr, Sum.inr_injective⟩

@[simp]
theorem cocktailSubEmb_apply (t : ℕ) (s : Fin (2 * t)) :
    cocktailSubEmb t s = Sum.inr s := by rfl

private def cocktailPhiFun (t : ℕ) (ht : 5 ≤ t) :
    Fin 8 ⊕ Fin (2 * (t - 4)) → Fin (2 * t)
  | .inl m =>
    if hm : m.val < 4 then ⟨2 * m.val, by omega⟩
    else ⟨2 * (m.val - 4) + 1, by have := m.isLt; omega⟩
  | .inr s => ⟨s.val + 8, by have := s.isLt; omega⟩

private def cocktailPhiInvFun (t : ℕ) (ht : 5 ≤ t) (x : Fin (2 * t)) :
    Fin 8 ⊕ Fin (2 * (t - 4)) :=
  if hx : x.val < 8 then
    if x.val % 2 = 0 then .inl ⟨x.val / 2, by omega⟩
    else .inl ⟨x.val / 2 + 4, by omega⟩
  else .inr ⟨x.val - 8, by have := x.isLt; omega⟩

private lemma cocktailPhiFun_left_inv (t : ℕ) (ht : 5 ≤ t) :
    Function.LeftInverse (cocktailPhiInvFun t ht) (cocktailPhiFun t ht) := by
  rintro (m | s)
  · dsimp only [cocktailPhiFun]
    by_cases hm : m.val < 4
    · simp only [hm, ↓reduceDIte, cocktailPhiInvFun]
      have h8 : 2 * m.val < 8 := by omega
      have h2 : (2 * m.val) % 2 = 0 := by omega
      simp only [h8, ↓reduceDIte, h2, ↓reduceIte, Sum.inl.injEq]
      ext; dsimp; omega
    · have hm' := m.isLt
      simp only [hm, ↓reduceDIte, cocktailPhiInvFun]
      have h8 : 2 * (m.val - 4) + 1 < 8 := by omega
      have h2 : (2 * (m.val - 4) + 1) % 2 ≠ 0 := by omega
      simp only [h8, ↓reduceDIte, h2, ↓reduceIte, Sum.inl.injEq]
      ext; dsimp; omega
  · dsimp only [cocktailPhiFun, cocktailPhiInvFun]
    have h8 : ¬ s.val + 8 < 8 := by omega
    simp only [h8, ↓reduceDIte, Sum.inr.injEq]
    ext; dsimp; omega

private lemma cocktailPhiFun_right_inv (t : ℕ) (ht : 5 ≤ t) :
    Function.RightInverse (cocktailPhiInvFun t ht) (cocktailPhiFun t ht) := by
  intro x
  dsimp only [cocktailPhiInvFun]
  by_cases hx : x.val < 8
  · simp only [hx, ↓reduceDIte]
    by_cases h2 : x.val % 2 = 0
    · simp only [h2, ↓reduceIte, cocktailPhiFun]
      have h4 : x.val / 2 < 4 := by omega
      simp only [h4, ↓reduceDIte]
      ext; dsimp; omega
    · simp only [h2, ↓reduceIte, cocktailPhiFun]
      have h4 : ¬ x.val / 2 + 4 < 4 := by omega
      simp only [h4, ↓reduceDIte]
      ext; dsimp; omega
  · simp only [hx, ↓reduceDIte, cocktailPhiFun]
    ext; dsimp; omega

private lemma innerPartner_cocktailPhiFun (t : ℕ) (ht : 5 ≤ t)
    (x : Fin 8 ⊕ Fin (2 * (t - 4))) :
    innerPartner t (cocktailPhiFun t ht x) =
      cocktailPhiFun t ht (cocktailPartner (t - 4) x) := by
  rcases x with m | s
  · rw [cocktailPartner_inl]
    dsimp only [cocktailPhiFun]
    by_cases hm : m.val < 4
    · have hm4 : ¬ (m + 4).val < 4 := by
        rw [Fin.val_add]; change ¬ (m.val + 4) % 8 < 4; omega
      have hmod : (2 * m.val) % 2 = 0 := by omega
      simp only [hm, ↓reduceDIte, hm4]
      ext
      rw [innerPartner_even t hmod]
      dsimp
      rw [Fin.val_add]
      change 2 * m.val + 1 = 2 * ((m.val + 4) % 8 - 4) + 1
      omega
    · have hm' := m.isLt
      have hm4 : (m + 4).val < 4 := by
        rw [Fin.val_add]; change (m.val + 4) % 8 < 4; omega
      have hmod : (2 * (m.val - 4) + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceDIte, hm4]
      ext
      rw [innerPartner_odd t hmod]
      dsimp
      rw [Fin.val_add]
      change 2 * (m.val - 4) + 1 - 1 = 2 * ((m.val + 4) % 8)
      omega
  · rw [cocktailPartner_inr]
    dsimp only [cocktailPhiFun]
    by_cases hs : s.val % 2 = 0
    · have hs8 : (s.val + 8) % 2 = 0 := by omega
      ext
      rw [innerPartner_even t hs8]
      dsimp
      rw [innerPartner_even (t - 4) hs]
    · have hs8 : (s.val + 8) % 2 ≠ 0 := by omega
      have hspos : 0 < s.val := Nat.pos_of_ne_zero (fun h0 ↦ hs (by simp [h0]))
      ext
      rw [innerPartner_odd t hs8]
      dsimp
      rw [innerPartner_odd (t - 4) hs]
      omega

/-- Graph isomorphism `φ_{t-4} : cocktailGraph (t - 4) ≃g cocktailSubGraph t` for `5 ≤ t`,
sending `a_m ↦ s_{2m+1}`, `b_m ↦ s_{2m+2}`, and `s_k ↦ s_{k+8}`. -/
def cocktailPhi (t : ℕ) (ht : 5 ≤ t) : cocktailGraph (t - 4) ≃g cocktailSubGraph t where
  toFun := cocktailPhiFun t ht
  invFun := cocktailPhiInvFun t ht
  left_inv := cocktailPhiFun_left_inv t ht
  right_inv := cocktailPhiFun_right_inv t ht
  map_rel_iff' := by
    intro u v
    change (cocktailSubGraph t).Adj (cocktailPhiFun t ht u) (cocktailPhiFun t ht v) ↔
      (cocktailGraph (t - 4)).Adj u v
    rw [cocktailGraph_adj, cocktailSubGraph_adj, innerPartner_cocktailPhiFun t ht u]
    have hinj : Function.Injective (cocktailPhiFun t ht) :=
      (cocktailPhiFun_left_inv t ht).injective
    simp only [ne_eq, hinj.eq_iff]

theorem cocktailPhi_inl_lt (t : ℕ) (ht : 5 ≤ t) {m : Fin 8} (hm : m.val < 4) :
    (cocktailPhi t ht (.inl m)).val = 2 * m.val := by
  change (cocktailPhiFun t ht (.inl m)).val = 2 * m.val
  simp [cocktailPhiFun, hm]

theorem cocktailPhi_inl_ge (t : ℕ) (ht : 5 ≤ t) {m : Fin 8} (hm : 4 ≤ m.val) :
    (cocktailPhi t ht (.inl m)).val = 2 * (m.val - 4) + 1 := by
  change (cocktailPhiFun t ht (.inl m)).val = 2 * (m.val - 4) + 1
  simp [cocktailPhiFun, show ¬ m.val < 4 by omega]

theorem cocktailPhi_inr (t : ℕ) (ht : 5 ≤ t) (s : Fin (2 * (t - 4))) :
    (cocktailPhi t ht (.inr s)).val = s.val + 8 := by
  change (cocktailPhiFun t ht (.inr s)).val = s.val + 8
  rfl

theorem cocktailPsi_cocktailPhi (t : ℕ) (ht : 5 ≤ t) (x : Fin 8 ⊕ Fin (2 * (t - 4))) :
    cocktailPsi t (.inr (cocktailPhi t ht x)) = cocktailPsi (t - 4) x := by
  rcases x with m | s
  · rw [cocktailPsi_inr, cocktailPsi_inl]
    by_cases hm : m.val < 4
    · simp only [hm, ↓reduceIte]
      ext; dsimp; rw [cocktailPhi_inl_lt t ht hm]; omega
    · simp only [hm, ↓reduceIte]
      ext; dsimp; rw [cocktailPhi_inl_ge t ht (by omega)]; omega
  · rw [cocktailPsi_inr, cocktailPsi_inr]
    ext; dsimp; rw [cocktailPhi_inr t ht s]; omega

theorem cocktailPhi_image_P1 (t : ℕ) (ht : 5 ≤ t) :
    cocktailPhi t ht '' cocktailP1 (t - 4) =
      {s : Fin (2 * t) | s.val < 8 ∧ s.val % 2 = 0} := by
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases x with m | k
    · rw [mem_cocktailP1_inl] at hx
      rw [cocktailPhi_inl_lt t ht hx]
      omega
    · exact absurd hx (mem_cocktailP1_inr (t - 4) k)
  · rintro ⟨hs8, hmod⟩
    refine ⟨.inl ⟨s.val / 2, by omega⟩, (mem_cocktailP1_inl (t - 4) _).mpr (by dsimp; omega), ?_⟩
    ext
    rw [cocktailPhi_inl_lt t ht (by dsimp; omega)]
    dsimp; omega

theorem cocktailPhi_image_P2 (t : ℕ) (ht : 5 ≤ t) :
    cocktailPhi t ht '' cocktailP2 (t - 4) =
      {s : Fin (2 * t) | s.val < 8 ∧ s.val % 2 = 1} := by
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases x with m | k
    · rw [mem_cocktailP2_inl] at hx
      rw [cocktailPhi_inl_ge t ht hx]
      have := m.isLt
      omega
    · exact absurd hx (mem_cocktailP2_inr (t - 4) k)
  · rintro ⟨hs8, hmod⟩
    refine ⟨.inl ⟨s.val / 2 + 4, by omega⟩,
      (mem_cocktailP2_inl (t - 4) _).mpr (by dsimp; omega), ?_⟩
    ext
    rw [cocktailPhi_inl_ge t ht (by dsimp; omega)]
    dsimp; omega

private def cocktailWingFun (t : ℕ) (ht : 1 ≤ t) (i : Fin 4) :
    Fin 4 → Fin 8 ⊕ Fin (2 * t)
  | 0 => .inr ⟨2 * t - 2, by omega⟩
  | 1 => .inl ⟨i.val, by omega⟩
  | 2 => .inr ⟨2 * t - 1, by omega⟩
  | 3 => .inl ⟨i.val + 4, by omega⟩

private lemma cocktailWingFun_inj (t : ℕ) (ht : 1 ≤ t) (i : Fin 4) :
    Function.Injective (cocktailWingFun t ht i) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp only [cocktailWingFun] at hab <;> simp at hab <;> omega

private lemma cocktailGraph_adj_inr_inl (t : ℕ) (s : Fin (2 * t)) (m : Fin 8) :
    (cocktailGraph t).Adj (.inr s) (.inl m) := by
  rw [cocktailGraph_adj, cocktailPartner_inr]
  exact ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩

private lemma cocktailGraph_adj_inl_inr (t : ℕ) (m : Fin 8) (s : Fin (2 * t)) :
    (cocktailGraph t).Adj (.inl m) (.inr s) :=
  (cocktailGraph_adj_inr_inl t s m).symm

/-- The `4`-cycle `(s_{2t-1}, a_i, s_{2t}, b_i)` (`i : Fin 4`) in `cocktailGraph t` (`1 ≤ t`). -/
def cocktailWingCycle (t : ℕ) (ht : 1 ≤ t) (i : Fin 4) :
    Copy (cycleGraph 4) (cocktailGraph t) where
  toHom :=
    { toFun := cocktailWingFun t ht i
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd hab (by decide)
          | exact cocktailGraph_adj_inr_inl t _ _
          | exact cocktailGraph_adj_inl_inr t _ _ }
  injective' := cocktailWingFun_inj t ht i

@[simp]
theorem cocktailWingCycle_zero (t : ℕ) (ht : 1 ≤ t) (i : Fin 4) :
    cocktailWingCycle t ht i 0 = .inr ⟨2 * t - 2, by omega⟩ := by rfl

@[simp]
theorem cocktailWingCycle_one (t : ℕ) (ht : 1 ≤ t) (i : Fin 4) :
    cocktailWingCycle t ht i 1 = .inl ⟨i.val, by omega⟩ := by rfl

@[simp]
theorem cocktailWingCycle_two (t : ℕ) (ht : 1 ≤ t) (i : Fin 4) :
    cocktailWingCycle t ht i 2 = .inr ⟨2 * t - 1, by omega⟩ := by rfl

@[simp]
theorem cocktailWingCycle_three (t : ℕ) (ht : 1 ≤ t) (i : Fin 4) :
    cocktailWingCycle t ht i 3 = .inl ⟨i.val + 4, by omega⟩ := by rfl

private lemma cocktailWingCycle_adj_iff (t : ℕ) (ht : 1 ≤ t) (i : Fin 4)
    (u v : Fin 8 ⊕ Fin (2 * t)) :
    (cocktailWingCycle t ht i).toSubgraph.Adj u v ↔
      ∃ x : Fin (2 * t), ∃ m : Fin 8,
        (x.val = 2 * t - 2 ∨ x.val = 2 * t - 1) ∧
        (m.val = i.val ∨ m.val = i.val + 4) ∧
        ((u = .inr x ∧ v = .inl m) ∨ (u = .inl m ∧ v = .inr x)) := by
  have hadj : (cocktailWingCycle t ht i).toSubgraph.Adj u v ↔
      ∃ a b : Fin 4, (cycleGraph 4).Adj a b ∧
        cocktailWingCycle t ht i a = u ∧ cocktailWingCycle t ht i b = v := by
    simp [Copy.toSubgraph, Relation.Map]
  rw [hadj]
  let s0 : Fin (2 * t) := ⟨2 * t - 2, by omega⟩
  let s1 : Fin (2 * t) := ⟨2 * t - 1, by omega⟩
  let a0 : Fin 8 := ⟨i.val, by omega⟩
  let b0 : Fin 8 := ⟨i.val + 4, by omega⟩
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | exact ⟨s0, a0, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨s0, a0, Or.inl rfl, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
      | exact ⟨s1, a0, Or.inr rfl, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨s1, a0, Or.inr rfl, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
      | exact ⟨s1, b0, Or.inr rfl, Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨s1, b0, Or.inr rfl, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
      | exact ⟨s0, b0, Or.inl rfl, Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨s0, b0, Or.inl rfl, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨x, m, hx, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hm' : m = a0 ∨ m = b0 := by rcases hm with h | h <;> [left; right] <;> exact Fin.ext h
      have hx' : x = s0 ∨ x = s1 := by rcases hx with h | h <;> [left; right] <;> exact Fin.ext h
      rcases hx' with rfl | rfl <;> rcases hm' with rfl | rfl
      · exact ⟨0, 1, by decide, rfl, rfl⟩
      · exact ⟨0, 3, by decide, rfl, rfl⟩
      · exact ⟨2, 1, by decide, rfl, rfl⟩
      · exact ⟨2, 3, by decide, rfl, rfl⟩
    · have hm' : m = a0 ∨ m = b0 := by rcases hm with h | h <;> [left; right] <;> exact Fin.ext h
      have hx' : x = s0 ∨ x = s1 := by rcases hx with h | h <;> [left; right] <;> exact Fin.ext h
      rcases hx' with rfl | rfl <;> rcases hm' with rfl | rfl
      · exact ⟨1, 0, by decide, rfl, rfl⟩
      · exact ⟨3, 0, by decide, rfl, rfl⟩
      · exact ⟨1, 2, by decide, rfl, rfl⟩
      · exact ⟨3, 2, by decide, rfl, rfl⟩

end StructuralMaps

section RecursiveDecomposition

/-- Recursive index type for the outer `4`-cycle family `Dhat_t \ D_t` of `cocktailGraph t`. -/
@[expose] def CocktailDiffIdx : ℕ → Type
  | 0 => Empty
  | 1 => Fin 10
  | 2 => Fin 14
  | 3 => Fin 18
  | 4 => Fin 22
  | n + 5 => CocktailDiffIdx (n + 4) ⊕ Fin 4

/-- Recursive index type for the inner `4`-cycle family `D_t` of `cocktailSubGraph t`. -/
@[expose] def CocktailSIdx : ℕ → Type
  | 0 => Empty
  | 1 => Fin 0
  | 2 => Fin 1
  | 3 => Fin 3
  | 4 => Fin 6
  | n + 5 => CocktailSIdx (n + 1) ⊕ CocktailDiffIdx (n + 1)

/-- Inductive outer `4`-cycle family `Dhat_t \ D_t` of `cocktailGraph t`. -/
def cocktailDiffDecomp : (t : ℕ) → CocktailDiffIdx t → (cocktailGraph t).Subgraph
  | 0 => fun i ↦ i.elim
  | 1 => row1DiffDecomp
  | 2 => row2DiffDecomp
  | 3 => row3DiffDecomp
  | 4 => row4DiffDecomp
  | n + 5 =>
    Sum.elim
      (fun d ↦ (cocktailDiffDecomp (n + 4) d).map (cocktailLiftHom (n + 5)).toHom)
      (fun i ↦ (cocktailWingCycle (n + 5) (by omega) i).toSubgraph)

/-- Inductive inner `4`-cycle decomposition `D_t` of `cocktailSubGraph t`. -/
def cocktailSDecomp : (t : ℕ) → CocktailSIdx t → (cocktailSubGraph t).Subgraph
  | 0 => fun i ↦ i.elim
  | 1 => row1SubDecomp
  | 2 => row2SubDecomp
  | 3 => row3SubDecomp
  | 4 => row4SubDecomp
  | n + 5 =>
    Sum.elim
      (fun s ↦ ((cocktailSDecomp (n + 1) s).map (cocktailSubHom (n + 1)).toHom).map
        (cocktailPhi (n + 5) (by omega)).toHom)
      (fun d ↦ (cocktailDiffDecomp (n + 1) d).map (cocktailPhi (n + 5) (by omega)).toHom)
termination_by t => t

/-- Full inductive `4`-cycle decomposition `Dhat_t` of `cocktailGraph t`, decomposed as
`Sum.elim (embedded D_t) (Dhat_t \ D_t)`. -/
def cocktailDecomp (t : ℕ) :
    CocktailSIdx t ⊕ CocktailDiffIdx t → (cocktailGraph t).Subgraph :=
  Sum.elim (fun s ↦ (cocktailSDecomp t s).map (cocktailSubHom t).toHom) (cocktailDiffDecomp t)

/-- Definitional expansion of `cocktailDecomp`. -/
theorem cocktailDecomp_def (t : ℕ) :
    cocktailDecomp t =
      Sum.elim (fun s ↦ (cocktailSDecomp t s).map (cocktailSubHom t).toHom)
        (cocktailDiffDecomp t) := by
  rfl

@[simp]
theorem cocktailDecomp_inl (t : ℕ) (s : CocktailSIdx t) :
    cocktailDecomp t (.inl s) = (cocktailSDecomp t s).map (cocktailSubHom t).toHom := by rfl

@[simp]
theorem cocktailDecomp_inr (t : ℕ) (d : CocktailDiffIdx t) :
    cocktailDecomp t (.inr d) = cocktailDiffDecomp t d := by rfl

theorem cocktailSDecomp_add_five (n : ℕ) (x : CocktailSIdx (n + 1) ⊕ CocktailDiffIdx (n + 1)) :
    cocktailSDecomp (n + 5) x =
      (cocktailDecomp (n + 1) x).map (cocktailPhi (n + 5) (by omega)).toHom := by
  rw [cocktailSDecomp]
  rcases x with s | d <;> rfl

theorem cocktailDiffDecomp_add_five_inl (n : ℕ) (d : CocktailDiffIdx (n + 4)) :
    cocktailDiffDecomp (n + 5) (.inl d) =
      (cocktailDiffDecomp (n + 4) d).map (cocktailLiftHom (n + 5)).toHom := by
  rfl

theorem cocktailDiffDecomp_add_five_inr (n : ℕ) (i : Fin 4) :
    cocktailDiffDecomp (n + 5) (.inr i) =
      (cocktailWingCycle (n + 5) (by omega) i).toSubgraph := by
  rfl

private lemma cocktailSDecomp_one : cocktailSDecomp 1 = row1SubDecomp := by rw [cocktailSDecomp]
private lemma cocktailSDecomp_two : cocktailSDecomp 2 = row2SubDecomp := by rw [cocktailSDecomp]
private lemma cocktailSDecomp_three : cocktailSDecomp 3 = row3SubDecomp := by rw [cocktailSDecomp]
private lemma cocktailSDecomp_four : cocktailSDecomp 4 = row4SubDecomp := by rw [cocktailSDecomp]

private lemma cocktailDecomp_one : cocktailDecomp 1 = row1Decomp := by
  rw [cocktailDecomp_def, cocktailSDecomp_one]; exact row1Decomp_def.symm

private lemma cocktailDecomp_two : cocktailDecomp 2 = row2Decomp := by
  rw [cocktailDecomp_def, cocktailSDecomp_two]; exact row2Decomp_def.symm

private lemma cocktailDecomp_three : cocktailDecomp 3 = row3Decomp := by
  rw [cocktailDecomp_def, cocktailSDecomp_three]; exact row3Decomp_def.symm

private lemma cocktailDecomp_four : cocktailDecomp 4 = row4Decomp := by
  rw [cocktailDecomp_def, cocktailSDecomp_four]; exact row4Decomp_def.symm

private lemma row_diff_adj_exists_inl {t kS kDiff : ℕ}
    {S_dec : Fin kS → (cocktailSubGraph t).Subgraph}
    {Diff_dec : Fin kDiff → (cocktailGraph t).Subgraph}
    (hS : (cocktailSubGraph t).IsHDecomposition (cycleGraph 4) S_dec)
    (hFull : (cocktailGraph t).IsHDecomposition (cycleGraph 4)
      (Sum.elim (fun i ↦ (S_dec i).map (cocktailSubHom t).toHom) Diff_dec))
    (d : Fin kDiff) {u v : Fin 8 ⊕ Fin (2 * t)} (huv : (Diff_dec d).Adj u v) :
    (∃ m : Fin 8, u = .inl m) ∨ (∃ m : Fin 8, v = .inl m) := by
  rcases u with m₁ | s₁
  · exact Or.inl ⟨m₁, rfl⟩
  · rcases v with m₂ | s₂
    · exact Or.inr ⟨m₂, rfl⟩
    · exfalso
      have hG : (cocktailGraph t).Adj (cocktailSubHom t s₁) (cocktailSubHom t s₂) := by
        rw [cocktailSubHom_apply, cocktailSubHom_apply]
        exact (Diff_dec d).adj_sub huv
      have hSub : (cocktailSubGraph t).Adj s₁ s₂ := (cocktailSubHom t).map_rel_iff.mp hG
      have hcov : (⨆ i, (S_dec i).spanningCoe).Adj s₁ s₂ := by
        rw [hS.iSup_eq]; exact hSub
      obtain ⟨i, hi⟩ := iSup_adj.mp hcov
      have hsl : ((S_dec i).map (cocktailSubHom t).toHom).spanningCoe.Adj (.inr s₁) (.inr s₂) :=
        ⟨s₁, s₂, hi, cocktailSubHom_apply t s₁, cocktailSubHom_apply t s₂⟩
      have hdisj := hFull.pairwise_disjoint (Sum.inl_ne_inr (a := i) (b := d))
      exact SimpleGraph.disjoint_left.mp hdisj (.inr s₁) (.inr s₂) hsl huv

private lemma cocktailDiffDecomp_adj_exists_inl :
    ∀ (t : ℕ), 1 ≤ t → ∀ (d : CocktailDiffIdx t) {u v : Fin 8 ⊕ Fin (2 * t)},
      (cocktailDiffDecomp t d).Adj u v →
      (∃ m : Fin 8, u = .inl m) ∨ (∃ m : Fin 8, v = .inl m)
  | 0, ht => by omega
  | 1, _ => fun d _ _ huv ↦
    row_diff_adj_exists_inl row1SubDecomp_isHDecomposition
      (row1Decomp_def ▸ row1Decomp_isHDecomposition) d huv
  | 2, _ => fun d _ _ huv ↦
    row_diff_adj_exists_inl row2SubDecomp_isHDecomposition
      (row2Decomp_def ▸ row2Decomp_isHDecomposition) d huv
  | 3, _ => fun d _ _ huv ↦
    row_diff_adj_exists_inl row3SubDecomp_isHDecomposition
      (row3Decomp_def ▸ row3Decomp_isHDecomposition) d huv
  | 4, _ => fun d _ _ huv ↦
    row_diff_adj_exists_inl row4SubDecomp_isHDecomposition
      (row4Decomp_def ▸ row4Decomp_isHDecomposition) d huv
  | n + 5, _ => fun d u v huv ↦ by
    rcases d with d' | i
    · rw [cocktailDiffDecomp_add_five_inl, Subgraph.map_adj] at huv
      obtain ⟨u', v', huv', rfl, rfl⟩ := huv
      rcases cocktailDiffDecomp_adj_exists_inl (n + 4) (by omega) d' huv' with
        ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr ⟨m, rfl⟩
    · rw [cocktailDiffDecomp_add_five_inr, cocktailWingCycle_adj_iff] at huv
      obtain ⟨_, m, _, _, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := huv
      · exact Or.inr ⟨m, rfl⟩
      · exact Or.inl ⟨m, rfl⟩

private lemma cocktailSDecomp_and_cocktailDecomp_isHDecomposition :
    ∀ t : ℕ, 1 ≤ t →
      (cocktailSubGraph t).IsHDecomposition (cycleGraph 4) (cocktailSDecomp t) ∧
      (cocktailGraph t).IsHDecomposition (cycleGraph 4) (cocktailDecomp t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t) with
      rfl | rfl | rfl | rfl | ht5
    · rw [cocktailSDecomp_one, cocktailDecomp_one]
      exact ⟨row1SubDecomp_isHDecomposition, row1Decomp_isHDecomposition⟩
    · rw [cocktailSDecomp_two, cocktailDecomp_two]
      exact ⟨row2SubDecomp_isHDecomposition, row2Decomp_isHDecomposition⟩
    · rw [cocktailSDecomp_three, cocktailDecomp_three]
      exact ⟨row3SubDecomp_isHDecomposition, row3Decomp_isHDecomposition⟩
    · rw [cocktailSDecomp_four, cocktailDecomp_four]
      exact ⟨row4SubDecomp_isHDecomposition, row4Decomp_isHDecomposition⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht5
      have hPrev4 := (ih (n + 1) (by omega) (by omega)).2
      have hS_congr := hPrev4.congr (cocktailPhi (n + 5) (by omega)) Iso.refl
      have hS_eq : (fun x ↦ (cocktailDecomp (n + 1) x).map
            (cocktailPhi (n + 5) (by omega)).toHom) =
          cocktailSDecomp (n + 5) :=
        funext fun x ↦ (cocktailSDecomp_add_five n x).symm
      have hS : (cocktailSubGraph (n + 5)).IsHDecomposition (cycleGraph 4)
          (cocktailSDecomp (n + 5)) := hS_eq ▸ hS_congr
      have hPrev1 := (ih (n + 4) (by omega) (by omega)).2
      refine ⟨hS, (isHDecomposition_iff).mpr ⟨?_, ?_, ?_⟩⟩
      · rintro (s | (d | i))
        · obtain ⟨e⟩ := hS.iso s
          let cSub : Copy (cocktailSubGraph (n + 5)) (cocktailGraph (n + 5)) :=
            (cocktailSubHom (n + 5)).toCopy
          change Nonempty
            (((cocktailSDecomp (n + 5) s).map (cocktailSubHom (n + 5)).toHom).coe ≃g cycleGraph 4)
          have hc : (cocktailSubHom (n + 5)).toHom = cSub.toHom := by ext x; rfl
          rw [hc]
          exact ⟨(cSub.isoSubgraphMap (cocktailSDecomp (n + 5) s)).symm.trans e⟩
        · obtain ⟨e⟩ := hPrev1.iso (.inr d)
          change (cocktailDiffDecomp (n + 4) d).coe ≃g cycleGraph 4 at e
          let cLift : Copy (cocktailGraph (n + 4)) (cocktailGraph (n + 5)) :=
            (cocktailLiftHom (n + 5)).toCopy
          change Nonempty (((cocktailDiffDecomp (n + 4) d).map
            (cocktailLiftHom (n + 5)).toHom).coe ≃g cycleGraph 4)
          have hc : (cocktailLiftHom (n + 5)).toHom = cLift.toHom := by ext x; rfl
          rw [hc]
          exact ⟨(cLift.isoSubgraphMap (cocktailDiffDecomp (n + 4) d)).symm.trans e⟩
        · exact ⟨(cocktailWingCycle (n + 5) (by omega) i).isoToSubgraph.symm⟩
      · intro x y hxy
        rw [SimpleGraph.disjoint_left]
        intro u v ha hb
        rcases x with s₁ | (d₁ | i₁) <;> rcases y with s₂ | (d₂ | i₂)
        · simp only [cocktailDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj] at ha hb
          obtain ⟨a₁, b₁, h1, rfl, rfl⟩ := ha
          obtain ⟨a₂, b₂, h2, hfa, hfb⟩ := hb
          have ha_eq : a₂ = a₁ := (cocktailSubHom (n + 5)).injective hfa
          have hb_eq : b₂ = b₁ := (cocktailSubHom (n + 5)).injective hfb
          rw [ha_eq, hb_eq] at h2
          exact SimpleGraph.disjoint_left.mp
            (hS.pairwise_disjoint fun h ↦ hxy (congrArg Sum.inl h)) a₁ b₁ h1 h2
        · simp only [cocktailDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj] at ha
          obtain ⟨a, b, _, rfl, rfl⟩ := ha
          rcases cocktailDiffDecomp_adj_exists_inl (n + 5) (by omega) (.inl d₂) hb with
            ⟨m, hm⟩ | ⟨m, hm⟩
          · simp [cocktailSubHom_apply] at hm
          · simp [cocktailSubHom_apply] at hm
        · simp only [cocktailDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj] at ha
          obtain ⟨a, b, _, rfl, rfl⟩ := ha
          rcases cocktailDiffDecomp_adj_exists_inl (n + 5) (by omega) (.inr i₂) hb with
            ⟨m, hm⟩ | ⟨m, hm⟩
          · simp [cocktailSubHom_apply] at hm
          · simp [cocktailSubHom_apply] at hm
        · simp only [cocktailDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj] at hb
          obtain ⟨a, b, _, rfl, rfl⟩ := hb
          rcases cocktailDiffDecomp_adj_exists_inl (n + 5) (by omega) (.inl d₁) ha with
            ⟨m, hm⟩ | ⟨m, hm⟩
          · simp [cocktailSubHom_apply] at hm
          · simp [cocktailSubHom_apply] at hm
        · change (cocktailDiffDecomp (n + 5) (.inl d₁)).spanningCoe.Adj u v at ha
          change (cocktailDiffDecomp (n + 5) (.inl d₂)).spanningCoe.Adj u v at hb
          rw [cocktailDiffDecomp_add_five_inl, Subgraph.spanningCoe_adj,
            Subgraph.map_adj] at ha hb
          obtain ⟨a₁, b₁, h1, rfl, rfl⟩ := ha
          obtain ⟨a₂, b₂, h2, hfa, hfb⟩ := hb
          have ha_eq : a₂ = a₁ := (cocktailLiftHom (n + 5)).injective hfa
          have hb_eq : b₂ = b₁ := (cocktailLiftHom (n + 5)).injective hfb
          rw [ha_eq, hb_eq] at h2
          have hne : (Sum.inr d₁ : CocktailSIdx (n + 4) ⊕ CocktailDiffIdx (n + 4)) ≠ .inr d₂ :=
            fun h ↦ hxy (by rw [Sum.inr.inj h])
          exact SimpleGraph.disjoint_left.mp (hPrev1.pairwise_disjoint hne) a₁ b₁ h1 h2
        · change (cocktailDiffDecomp (n + 5) (.inl d₁)).spanningCoe.Adj u v at ha
          change (cocktailDiffDecomp (n + 5) (.inr i₂)).spanningCoe.Adj u v at hb
          rw [cocktailDiffDecomp_add_five_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj] at ha
          rw [cocktailDiffDecomp_add_five_inr, Subgraph.spanningCoe_adj,
            cocktailWingCycle_adj_iff] at hb
          obtain ⟨a, b, _, rfl, rfl⟩ := ha
          obtain ⟨z, _, hz, _, ⟨hu, _⟩ | ⟨_, hv⟩⟩ := hb
          · rcases a with ma | sa
            · exact Sum.inl_ne_inr (hu : (Sum.inl ma : Fin 8 ⊕ Fin (2 * (n + 5))) = .inr z)
            · have hu' : (Sum.inr ⟨sa.val, by have := sa.isLt; omega⟩ :
                  Fin 8 ⊕ Fin (2 * (n + 5))) = .inr z := hu
              have hval := congrArg Fin.val (Sum.inr.inj hu')
              have := sa.isLt; dsimp at hval; omega
          · rcases b with mb | sb
            · exact Sum.inl_ne_inr (hv : (Sum.inl mb : Fin 8 ⊕ Fin (2 * (n + 5))) = .inr z)
            · have hv' : (Sum.inr ⟨sb.val, by have := sb.isLt; omega⟩ :
                  Fin 8 ⊕ Fin (2 * (n + 5))) = .inr z := hv
              have hval := congrArg Fin.val (Sum.inr.inj hv')
              have := sb.isLt; dsimp at hval; omega
        · simp only [cocktailDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj] at hb
          obtain ⟨a, b, _, rfl, rfl⟩ := hb
          rcases cocktailDiffDecomp_adj_exists_inl (n + 5) (by omega) (.inr i₁) ha with
            ⟨m, hm⟩ | ⟨m, hm⟩
          · simp [cocktailSubHom_apply] at hm
          · simp [cocktailSubHom_apply] at hm
        · change (cocktailDiffDecomp (n + 5) (.inr i₁)).spanningCoe.Adj u v at ha
          change (cocktailDiffDecomp (n + 5) (.inl d₂)).spanningCoe.Adj u v at hb
          rw [cocktailDiffDecomp_add_five_inr, Subgraph.spanningCoe_adj,
            cocktailWingCycle_adj_iff] at ha
          rw [cocktailDiffDecomp_add_five_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj] at hb
          obtain ⟨a, b, _, rfl, rfl⟩ := hb
          obtain ⟨z, _, hz, _, ⟨hu, _⟩ | ⟨_, hv⟩⟩ := ha
          · rcases a with ma | sa
            · exact Sum.inl_ne_inr (hu : (Sum.inl ma : Fin 8 ⊕ Fin (2 * (n + 5))) = .inr z)
            · have hu' : (Sum.inr ⟨sa.val, by have := sa.isLt; omega⟩ :
                  Fin 8 ⊕ Fin (2 * (n + 5))) = .inr z := hu
              have hval := congrArg Fin.val (Sum.inr.inj hu')
              have := sa.isLt; dsimp at hval; omega
          · rcases b with mb | sb
            · exact Sum.inl_ne_inr (hv : (Sum.inl mb : Fin 8 ⊕ Fin (2 * (n + 5))) = .inr z)
            · have hv' : (Sum.inr ⟨sb.val, by have := sb.isLt; omega⟩ :
                  Fin 8 ⊕ Fin (2 * (n + 5))) = .inr z := hv
              have hval := congrArg Fin.val (Sum.inr.inj hv')
              have := sb.isLt; dsimp at hval; omega
        · change (cocktailDiffDecomp (n + 5) (.inr i₁)).spanningCoe.Adj u v at ha
          change (cocktailDiffDecomp (n + 5) (.inr i₂)).spanningCoe.Adj u v at hb
          rw [cocktailDiffDecomp_add_five_inr, Subgraph.spanningCoe_adj,
            cocktailWingCycle_adj_iff] at ha hb
          obtain ⟨x₁, m₁, _, hm₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha <;>
            obtain ⟨x₂, m₂, _, hm₂, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := hb
          · have hm : m₁ = m₂ := Sum.inl.inj hv
            subst hm
            exact hxy (congrArg (fun k ↦ Sum.inr (Sum.inr k)) (Fin.ext (by omega)))
          · exact Sum.inr_ne_inl hu
          · exact Sum.inl_ne_inr hu
          · have hm : m₁ = m₂ := Sum.inl.inj hu
            subst hm
            exact hxy (congrArg (fun k ↦ Sum.inr (Sum.inr k)) (Fin.ext (by omega)))
      · refine le_antisymm (iSup_le fun x ↦ (cocktailDecomp (n + 5) x).spanningCoe_le) ?_
        intro u v huv
        rw [iSup_adj]
        have lift_edge : ∀ (u' v' : Fin 8 ⊕ Fin (2 * (n + 4))),
            (cocktailLiftHom (n + 5) u' = u) →
            (cocktailLiftHom (n + 5) v' = v) →
            ((∃ m : Fin 8, u' = .inl m) ∨ (∃ m : Fin 8, v' = .inl m)) →
            ∃ x, (cocktailDecomp (n + 5) x).spanningCoe.Adj u v := by
          intro u' v' hu' hv' h_inl
          have hPrevAdj : (cocktailGraph (n + 4)).Adj u' v' :=
            (cocktailLiftHom (n + 5)).map_rel_iff.mp (by rw [hu', hv']; exact huv)
          have hcov : (⨆ y, (cocktailDecomp (n + 4) y).spanningCoe).Adj u' v' := by
            rw [hPrev1.iSup_eq]; exact hPrevAdj
          obtain ⟨y, hy⟩ := iSup_adj.mp hcov
          rcases y with s | d
          · exfalso
            simp only [cocktailDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj] at hy
            obtain ⟨a, b, _, ha, hb⟩ := hy
            rcases h_inl with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · simp [cocktailSubHom_apply] at ha
            · simp [cocktailSubHom_apply] at hb
          · refine ⟨.inr (.inl d), ?_⟩
            change (cocktailDiffDecomp (n + 5) (.inl d)).spanningCoe.Adj u v
            rw [cocktailDiffDecomp_add_five_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj]
            exact ⟨u', v', hy, hu', hv'⟩
        rcases u with m₁ | s₁ <;> rcases v with m₂ | s₂
        · exact lift_edge (.inl m₁) (.inl m₂) rfl rfl (Or.inl ⟨m₁, rfl⟩)
        · by_cases hs₂ : s₂.val < 2 * (n + 4)
          · refine lift_edge (.inl m₁) (.inr ⟨s₂.val, hs₂⟩) rfl ?_ (Or.inl ⟨m₁, rfl⟩)
            rw [cocktailLiftHom_inr]
            exact congrArg Sum.inr (Fin.ext rfl)
          · let i : Fin 4 := ⟨m₁.val % 4, Nat.mod_lt _ (by decide)⟩
            refine ⟨.inr (.inr i), ?_⟩
            change (cocktailDiffDecomp (n + 5) (.inr i)).spanningCoe.Adj (.inl m₁) (.inr s₂)
            rw [cocktailDiffDecomp_add_five_inr, Subgraph.spanningCoe_adj,
              cocktailWingCycle_adj_iff]
            have hm1 := m₁.isLt; have hs2 := s₂.isLt
            exact ⟨s₂, m₁, by omega, by dsimp [i]; omega, Or.inr ⟨rfl, rfl⟩⟩
        · by_cases hs₁ : s₁.val < 2 * (n + 4)
          · refine lift_edge (.inr ⟨s₁.val, hs₁⟩) (.inl m₂) ?_ rfl (Or.inr ⟨m₂, rfl⟩)
            rw [cocktailLiftHom_inr]
            exact congrArg Sum.inr (Fin.ext rfl)
          · let i : Fin 4 := ⟨m₂.val % 4, Nat.mod_lt _ (by decide)⟩
            refine ⟨.inr (.inr i), ?_⟩
            change (cocktailDiffDecomp (n + 5) (.inr i)).spanningCoe.Adj (.inr s₁) (.inl m₂)
            rw [cocktailDiffDecomp_add_five_inr, Subgraph.spanningCoe_adj,
              cocktailWingCycle_adj_iff]
            have hm2 := m₂.isLt; have hs1 := s₁.isLt
            exact ⟨s₁, m₂, by omega, by dsimp [i]; omega, Or.inl ⟨rfl, rfl⟩⟩
        · have hSub : (cocktailSubGraph (n + 5)).Adj s₁ s₂ := by
            apply (cocktailSubHom (n + 5)).map_rel_iff.mp
            rw [cocktailSubHom_apply, cocktailSubHom_apply]
            exact huv
          have hcov : (⨆ s, (cocktailSDecomp (n + 5) s).spanningCoe).Adj s₁ s₂ := by
            rw [hS.iSup_eq]; exact hSub
          obtain ⟨s, hs⟩ := iSup_adj.mp hcov
          refine ⟨.inl s, ?_⟩
          simp only [cocktailDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj]
          exact ⟨s₁, s₂, hs, cocktailSubHom_apply (n + 5) s₁, cocktailSubHom_apply (n + 5) s₂⟩

/-- `cocktailSDecomp t` is a `4`-cycle decomposition of `cocktailSubGraph t` for `1 ≤ t`. -/
theorem isHDecomposition_cocktailSDecomp (t : ℕ) (ht : 1 ≤ t) :
    (cocktailSubGraph t).IsHDecomposition (cycleGraph 4) (cocktailSDecomp t) :=
  (cocktailSDecomp_and_cocktailDecomp_isHDecomposition t ht).1

/-- `cocktailDecomp t` is a `4`-cycle decomposition of `cocktailGraph t` for `1 ≤ t`. -/
theorem isHDecomposition_cocktailDecomp (t : ℕ) (ht : 1 ≤ t) :
    (cocktailGraph t).IsHDecomposition (cycleGraph 4) (cocktailDecomp t) :=
  (cocktailSDecomp_and_cocktailDecomp_isHDecomposition t ht).2

end RecursiveDecomposition

section ColoringAndAnchoring

/-- The standard `2`-colouring `cocktailPsi t` is a weak `2`-colouring of `cocktailDecomp t`
for every `1 ≤ t`. -/
theorem isWeakDecompColoring_cocktailDecomp :
    ∀ t : ℕ, 1 ≤ t → IsWeakDecompColoring (cocktailDecomp t) (cocktailPsi t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t) with
      rfl | rfl | rfl | rfl | ht5
    · rw [cocktailDecomp_one]; exact isWeakDecompColoring_row1Decomp
    · rw [cocktailDecomp_two]; exact isWeakDecompColoring_row2Decomp
    · rw [cocktailDecomp_three]; exact isWeakDecompColoring_row3Decomp
    · rw [cocktailDecomp_four]; exact isWeakDecompColoring_row4Decomp
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht5
      rw [isWeakDecompColoring_iff]
      rintro (s | (d | i))
      · have hw1 := (isWeakDecompColoring_iff.mp (ih (n + 1) (by omega) (by omega))) s
        obtain ⟨u, hu, v, hv, huv⟩ := hw1
        have hs_eq : cocktailDecomp (n + 5) (.inl s) =
            ((cocktailDecomp (n + 1) s).map (cocktailPhi (n + 5) (by omega)).toHom).map
              (cocktailSubHom (n + 5)).toHom := by
          rw [cocktailDecomp_inl]
          exact congrArg (Subgraph.map (cocktailSubHom (n + 5)).toHom)
            (cocktailSDecomp_add_five n s)
        have hmem : ∀ x, x ∈ (((cocktailDecomp (n + 1) s).map
              (cocktailPhi (n + 5) (by omega)).toHom).map (cocktailSubHom (n + 5)).toHom).verts →
            x ∈ (cocktailDecomp (n + 5) (.inl s)).verts :=
          fun x hx ↦ (congrArg (fun H ↦ x ∈ H.verts) hs_eq).mpr hx
        refine ⟨(cocktailSubHom (n + 5)) (cocktailPhi (n + 5) (by omega) u),
          hmem _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩,
          (cocktailSubHom (n + 5)) (cocktailPhi (n + 5) (by omega) v),
          hmem _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
        have hcu : cocktailPsi (n + 5) ((cocktailSubHom (n + 5))
              (cocktailPhi (n + 5) (by omega) u)) = cocktailPsi (n + 1) u := by
          rw [cocktailSubHom_apply]
          exact cocktailPsi_cocktailPhi (n + 5) (by omega) u
        have hcv : cocktailPsi (n + 5) ((cocktailSubHom (n + 5))
              (cocktailPhi (n + 5) (by omega) v)) = cocktailPsi (n + 1) v := by
          rw [cocktailSubHom_apply]
          exact cocktailPsi_cocktailPhi (n + 5) (by omega) v
        rw [hcu, hcv]
        exact huv
      · have hw2 := (isWeakDecompColoring_iff.mp (ih (n + 4) (by omega) (by omega))) (.inr d)
        obtain ⟨u, hu, v, hv, huv⟩ := hw2
        rw [cocktailDecomp_inr] at hu hv
        have hd_eq : cocktailDecomp (n + 5) (.inr (.inl d)) =
            (cocktailDiffDecomp (n + 4) d).map (cocktailLiftHom (n + 5)).toHom := rfl
        have hmem : ∀ x, x ∈ ((cocktailDiffDecomp (n + 4) d).map
              (cocktailLiftHom (n + 5)).toHom).verts →
            x ∈ (cocktailDecomp (n + 5) (.inr (.inl d))).verts :=
          fun x hx ↦ (congrArg (fun H ↦ x ∈ H.verts) hd_eq).mpr hx
        refine ⟨cocktailLiftHom (n + 5) u, hmem _ ⟨u, hu, rfl⟩,
          cocktailLiftHom (n + 5) v, hmem _ ⟨v, hv, rfl⟩, ?_⟩
        have hcu : cocktailPsi (n + 5) (cocktailLiftHom (n + 5) u) =
            cocktailPsi (n + 4) u := cocktailPsi_cocktailLiftHom (n + 5) u
        have hcv : cocktailPsi (n + 5) (cocktailLiftHom (n + 5) v) =
            cocktailPsi (n + 4) v := cocktailPsi_cocktailLiftHom (n + 5) v
        rw [hcu, hcv]
        exact huv
      · have hi_eq : cocktailDecomp (n + 5) (.inr (.inr i)) =
            (cocktailWingCycle (n + 5) (by omega) i).toSubgraph := rfl
        have hmem : ∀ x, x ∈ (cocktailWingCycle (n + 5) (by omega) i).toSubgraph.verts →
            x ∈ (cocktailDecomp (n + 5) (.inr (.inr i))).verts :=
          fun x hx ↦ (congrArg (fun H ↦ x ∈ H.verts) hi_eq).mpr hx
        refine ⟨cocktailWingCycle (n + 5) (by omega) i 0, hmem _ ⟨0, trivial, rfl⟩,
          cocktailWingCycle (n + 5) (by omega) i 2, hmem _ ⟨2, trivial, rfl⟩, ?_⟩
        simp only [cocktailWingCycle_zero, cocktailWingCycle_two, cocktailPsi_inr, ne_eq,
          Fin.ext_iff]
        omega

private lemma cocktailDiff_emb_row4 :
    ∀ (t : ℕ) (ht : 4 ≤ t) (j : Fin 22),
      ∃ d : CocktailDiffIdx t,
        cocktailDiffDecomp t d = (row4DiffDecomp j).map (cocktailLiftLEHom 4 t ht).toHom
  | 0, ht, _ => by omega
  | 1, ht, _ => by omega
  | 2, ht, _ => by omega
  | 3, ht, _ => by omega
  | 4, _, j => ⟨j, by
    change row4DiffDecomp j = (row4DiffDecomp j).map (cocktailLiftLEHom 4 4 (by omega)).toHom
    have hid : (cocktailLiftLEHom 4 4 (by omega)).toHom = Hom.id := by
      ext x; rcases x with m | s <;> rfl
    rw [hid, Subgraph.map_id]⟩
  | n + 5, _, j => by
    obtain ⟨d', hd'⟩ := cocktailDiff_emb_row4 (n + 4) (by omega) j
    refine ⟨.inl d', ?_⟩
    rw [cocktailDiffDecomp_add_five_inl, hd', ← Subgraph.map_comp]
    have hcomp : (cocktailLiftHom (n + 5)).toHom.comp
        (cocktailLiftLEHom 4 (n + 4) (by omega)).toHom =
        (cocktailLiftLEHom 4 (n + 5) (by omega)).toHom := by
      ext x; rcases x with m | s <;> rfl
    rw [hcomp]

/-- For every `4 ≤ t`, any weak `2`-colouring of `cocktailDiffDecomp t` matching `cocktailPsi t`
on `P₁ ∪ P₂` is forced to agree with `cocktailPsi t` on `s₁..s₈`. -/
theorem cocktailDiff_forces_base_s {t : ℕ} (ht : 4 ≤ t)
    {φ : Fin 8 ⊕ Fin (2 * t) → Fin 2}
    (hweak : IsWeakDecompColoring (cocktailDiffDecomp t) φ)
    (hinl : ∀ m : Fin 8, φ (.inl m) = cocktailPsi t (.inl m)) :
    ∀ s : Fin 8, φ (.inr ⟨s.val, by omega⟩) = cocktailPsi t (.inr ⟨s.val, by omega⟩) := by
  let φ4 : Fin 8 ⊕ Fin 8 → Fin 2 := φ ∘ cocktailLiftLEHom 4 t ht
  have hweak4 : IsWeakDecompColoring row4DiffDecomp φ4 := by
    rw [isWeakDecompColoring_iff]
    intro j
    obtain ⟨d, hd⟩ := cocktailDiff_emb_row4 t ht j
    obtain ⟨u, hu, v, hv, huv⟩ := (isWeakDecompColoring_iff.mp hweak) d
    rw [hd, Subgraph.map_verts] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact ⟨u', hu', v', hv', huv⟩
  have hinl4 : ∀ m : Fin 8, φ4 (.inl m) = cocktailPsi 4 (.inl m) := fun m ↦ by
    dsimp [φ4]
    rw [cocktailLiftLEHom_inl, hinl m, cocktailPsi_inl, cocktailPsi_inl]
  have h4 := row4_diff_forces_s hweak4 hinl4
  intro s
  have hs := h4 s
  dsimp [φ4] at hs
  rw [cocktailLiftLEHom_inr] at hs
  have hfin : (Fin.castLE (by omega : 2 * 4 ≤ 2 * t) s : Fin (2 * t)) = ⟨s.val, by omega⟩ :=
    Fin.ext rfl
  rw [hfin, cocktailPsi_inr] at hs
  rw [hs, cocktailPsi_inr]

private lemma areHeterochromatic_cocktail_of_eq {V : Type*} {k : ℕ} {T : Fin k → Set V}
    {ψ : V → Fin k} (hbase : ∀ c v, v ∈ T c → ψ v = c) : AreHeterochromatic T ψ := by
  rw [areHeterochromatic_iff]
  exact ⟨fun j u v hu hv ↦ by rw [hbase j u hu, hbase j v hv],
    fun j₁ j₂ hj u v hu hv ↦ by rw [hbase j₁ u hu, hbase j₂ v hv]; exact hj⟩

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

/-- Lemma `lem: flower form 2` on canonical cocktail party graphs: for every `1 ≤ t`,
`cocktailDecomp t` is anchored to `![cocktailP1 t, cocktailP2 t]`. -/
theorem cocktailDecomp_isAnchored :
    ∀ t : ℕ, 1 ≤ t → IsAnchored (cocktailDecomp t) ![cocktailP1 t, cocktailP2 t] := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t) with
      rfl | rfl | rfl | rfl | ht5
    · rw [cocktailDecomp_one]; exact row1Decomp_isAnchored
    · rw [cocktailDecomp_two]; exact row2Decomp_isAnchored
    · rw [cocktailDecomp_three]; exact row3Decomp_isAnchored
    · rw [cocktailDecomp_four]; exact row4Decomp_isAnchored
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht5
      rw [isAnchored_iff]
      have hd := disjoint_cocktailP1_cocktailP2 (n + 5)
      have hdisj : Pairwise (fun c₁ c₂ : Fin 2 ↦
          Disjoint (![cocktailP1 (n + 5), cocktailP2 (n + 5)] c₁)
            (![cocktailP1 (n + 5), cocktailP2 (n + 5)] c₂)) := by
        intro c₁ c₂ hne
        rcases fin2_cases c₁ with rfl | rfl <;> rcases fin2_cases c₂ with rfl | rfl <;>
          first | exact absurd rfl hne | exact hd | exact hd.symm
      have hbase : ∀ (c : Fin 2) (v : Fin 8 ⊕ Fin (2 * (n + 5))),
          v ∈ ![cocktailP1 (n + 5), cocktailP2 (n + 5)] c → cocktailPsi (n + 5) v = c := by
        rintro c (m | s) hv <;> rcases fin2_cases c with rfl | rfl
        · simp only [Matrix.cons_val_zero, mem_cocktailP1_inl] at hv; simp [cocktailPsi_inl, hv]
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_cocktailP2_inl] at hv
          simp [cocktailPsi_inl, show ¬ m.val < 4 by omega]
        · simp at hv
        · simp at hv
      refine ⟨by decide, hdisj, cocktailPsi (n + 5),
        ⟨isWeakDecompColoring_cocktailDecomp (n + 5) (by omega),
          areHeterochromatic_cocktail_of_eq hbase, hbase⟩, ?_⟩
      rintro φ ⟨hw, _, h0⟩
      have hinl : ∀ m : Fin 8, φ (.inl m) = cocktailPsi (n + 5) (.inl m) := fun m ↦ by
        by_cases hm : m.val < 4
        · simp only [cocktailPsi_inl, hm, ↓reduceIte]
          exact h0 0 (.inl m) (by simp [hm])
        · simp only [cocktailPsi_inl, hm, ↓reduceIte]
          exact h0 1 (.inl m) (by simp; omega)
      have hdiffWeak : IsWeakDecompColoring (cocktailDiffDecomp (n + 5)) φ :=
        (isWeakDecompColoring_sum_elim_iff.mp (cocktailDecomp_def (n + 5) ▸ hw)).2
      have hbase_s := cocktailDiff_forces_base_s (t := n + 5) (by omega) hdiffWeak hinl
      have hSAnch : IsAnchored (cocktailSDecomp (n + 5))
          ![cocktailPhi (n + 5) (by omega) '' cocktailP1 (n + 1),
            cocktailPhi (n + 5) (by omega) '' cocktailP2 (n + 1)] := by
        have hAnchPrev := (isAnchored_map_iso_iff (cocktailPhi (n + 5) (by omega))
          (cocktailDecomp (n + 1)) ![cocktailP1 (n + 1), cocktailP2 (n + 1)]).mpr
          (ih (n + 1) (by omega) (by omega))
        have hS_eq : (fun x ↦ (cocktailDecomp (n + 1) x).map
            (cocktailPhi (n + 5) (by omega)).toHom) = cocktailSDecomp (n + 5) :=
          funext fun x ↦ (cocktailSDecomp_add_five n x).symm
        have hT_eq : (fun c : Fin 2 ↦ cocktailPhi (n + 5) (by omega) ''
            ![cocktailP1 (n + 1), cocktailP2 (n + 1)] c) =
            ![cocktailPhi (n + 5) (by omega) '' cocktailP1 (n + 1),
              cocktailPhi (n + 5) (by omega) '' cocktailP2 (n + 1)] := by
          funext c; rcases fin2_cases c with rfl | rfl <;> rfl
        rwa [hS_eq, hT_eq] at hAnchPrev
      have hSWeak : ∀ ψ : Fin 8 ⊕ Fin (2 * (n + 5)) → Fin 2,
          IsWeakDecompColoring (cocktailDecomp (n + 5)) ψ →
          IsWeakDecompColoring (cocktailSDecomp (n + 5)) (fun s ↦ ψ (.inr s)) := by
        intro ψ hψ
        rw [isWeakDecompColoring_iff]
        intro s
        obtain ⟨u, hu, v, hv, huv⟩ := (isWeakDecompColoring_iff.mp hψ) (.inl s)
        rw [cocktailDecomp_inl, Subgraph.map_verts] at hu hv
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨v', hv', rfl⟩ := hv
        have hu'' : (cocktailSubHom (n + 5)).toHom u' = Sum.inr u' :=
          cocktailSubHom_apply (n + 5) u'
        have hv'' : (cocktailSubHom (n + 5)).toHom v' = Sum.inr v' :=
          cocktailSubHom_apply (n + 5) v'
        rw [hu'', hv''] at huv
        exact ⟨u', hu', v', hv', huv⟩
      have hS0 : ∀ (ψ : Fin 8 ⊕ Fin (2 * (n + 5)) → Fin 2)
          (hmatch : ∀ s : Fin 8,
            ψ (.inr ⟨s.val, by omega⟩) = cocktailPsi (n + 5) (.inr ⟨s.val, by omega⟩)),
          ∀ (c : Fin 2) (s : Fin (2 * (n + 5))),
            s ∈ ![cocktailPhi (n + 5) (by omega) '' cocktailP1 (n + 1),
              cocktailPhi (n + 5) (by omega) '' cocktailP2 (n + 1)] c →
            ψ (.inr s) = c := by
        intro ψ hmatch c s hs
        have himg1 : cocktailPhi (n + 5) (by omega) '' cocktailP1 (n + 1) =
            {s : Fin (2 * (n + 5)) | s.val < 8 ∧ s.val % 2 = 0} :=
          cocktailPhi_image_P1 (n + 5) (by omega)
        have himg2 : cocktailPhi (n + 5) (by omega) '' cocktailP2 (n + 1) =
            {s : Fin (2 * (n + 5)) | s.val < 8 ∧ s.val % 2 = 1} :=
          cocktailPhi_image_P2 (n + 5) (by omega)
        rcases fin2_cases c with rfl | rfl
        · rw [Matrix.cons_val_zero, himg1] at hs
          change s.val < 8 ∧ s.val % 2 = 0 at hs
          have hs' := hmatch ⟨s.val, hs.1⟩
          have hfin : (⟨s.val, by omega⟩ : Fin (2 * (n + 5))) = s := Fin.ext rfl
          rw [hfin, cocktailPsi_inr] at hs'
          rw [hs']
          ext; dsimp; exact hs.2
        · rw [Matrix.cons_val_one, Matrix.cons_val_zero, himg2] at hs
          change s.val < 8 ∧ s.val % 2 = 1 at hs
          have hs' := hmatch ⟨s.val, hs.1⟩
          have hfin : (⟨s.val, by omega⟩ : Fin (2 * (n + 5))) = s := Fin.ext rfl
          rw [hfin, cocktailPsi_inr] at hs'
          rw [hs']
          ext; dsimp; exact hs.2
      have hPsiS0 := hS0 (cocktailPsi (n + 5)) (fun _ ↦ rfl)
      have hPhiS0 := hS0 φ hbase_s
      have hinr := hSAnch.unique
        (hSWeak φ hw) (areHeterochromatic_cocktail_of_eq hPhiS0) hPhiS0
        (hSWeak (cocktailPsi (n + 5))
          (isWeakDecompColoring_cocktailDecomp (n + 5) (by omega)))
        (areHeterochromatic_cocktail_of_eq hPsiS0) hPsiS0
      funext x
      rcases x with m | s
      · exact hinl m
      · exact congrFun hinr s

end ColoringAndAnchoring

section GeneralCocktailLemma

/-- If `I_H` is a `1`-factor on `V` and `I_S ≤ I_H.induce S` is a `1`-factor on `S`, then
`I_H.induce S = I_S`. -/
theorem induce_eq_of_isKFactor_one {V : Type*} {I_H : SimpleGraph V} {S : Set V}
    {I_S : SimpleGraph S} (hIH : (completeGraph V).IsKFactor I_H 1)
    (hIS : (completeGraph S).IsKFactor I_S 1) (hIS_le : I_S ≤ I_H.induce S) :
    I_H.induce S = I_S := by
  obtain ⟨μH, hμH, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hIH
  obtain ⟨μS, hμS, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hIS
  have hmatch : ∀ u : S, μH u.1 = (μS u).1 := fun u ↦ by
    have hadj : (hμH.toSimpleGraph.induce S).Adj u (μS u) :=
      hIS_le ((hμS.toSimpleGraph_adj u (μS u)).mpr rfl)
    exact (hμH.toSimpleGraph_adj u.1 (μS u).1).mp hadj
  ext u v
  rw [SimpleGraph.induce_adj, hμH.toSimpleGraph_adj, hμS.toSimpleGraph_adj, hmatch u,
    Subtype.coe_inj]

/-- Canonical graph embedding `(completeGraph S \ I_S) ↪g (completeGraph V \ I_H)` whenever
`I_H` and `I_S ≤ I_H.induce S` are `1`-factors. -/
def cocktailInclusionHom {V : Type*} {I_H : SimpleGraph V} {S : Set V}
    {I_S : SimpleGraph S} (hIH : (completeGraph V).IsKFactor I_H 1)
    (hIS : (completeGraph S).IsKFactor I_S 1) (hIS_le : I_S ≤ I_H.induce S) :
    (completeGraph S \ I_S) ↪g (completeGraph V \ I_H) where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := by
    have heq := induce_eq_of_isKFactor_one hIH hIS hIS_le
    intro u v
    simp only [sdiff_adj, completeGraph_eq_top, top_adj, ne_eq, ← heq]
    exact and_congr Subtype.val_injective.ne_iff Iff.rfl

@[simp]
theorem cocktailInclusionHom_apply {V : Type*} {I_H : SimpleGraph V} {S : Set V}
    {I_S : SimpleGraph S} (hIH : (completeGraph V).IsKFactor I_H 1)
    (hIS : (completeGraph S).IsKFactor I_S 1) (hIS_le : I_S ≤ I_H.induce S) (u : S) :
    cocktailInclusionHom hIH hIS hIS_le u = u.1 := by rfl

/-- Constructive isomorphism from `cocktailGraph t` to `completeGraph V \ I_H` together with the
restricted isomorphism from `cocktailSubGraph t` to `completeGraph S \ I_S`. -/
theorem exists_iso_cocktailGraph {V : Type*} [Fintype V] {t : ℕ}
    (hcard : Fintype.card V = 2 * t + 8)
    {I_H : SimpleGraph V} (hIH : (completeGraph V).IsKFactor I_H 1)
    {S : Set V} (hS_card : S.ncard = 2 * t)
    {I_S : SimpleGraph S} (hIS : (completeGraph S).IsKFactor I_S 1)
    (hIS_le : I_S ≤ I_H.induce S)
    {P₁ P₂ : Set V} (hP₁ : P₁.ncard = 4) (hP₂ : P₂.ncard = 4)
    (hdisj12 : Disjoint P₁ P₂) (hdisj1S : Disjoint P₁ S) (hdisj2S : Disjoint P₂ S)
    (hpair : ∀ u ∈ P₁, ∃ v ∈ P₂, I_H.Adj u v) :
    ∃ (e : cocktailGraph t ≃g (completeGraph V \ I_H))
      (eS : cocktailSubGraph t ≃g (completeGraph S \ I_S)),
      e '' cocktailP1 t = P₁ ∧ e '' cocktailP2 t = P₂ ∧
      ∀ s : Fin (2 * t), (eS s).1 = e (.inr s) := by
  classical
  obtain ⟨μH, hμH, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hIH
  let S₁ : Finset V := P₁.toFinset
  let S₂ : Finset V := P₂.toFinset
  let S₃ : Finset V := S.toFinset
  have hS₁ : S₁.card = 4 := by simpa [S₁, Set.ncard_eq_toFinset_card'] using hP₁
  have hS₂ : S₂.card = 4 := by simpa [S₂, Set.ncard_eq_toFinset_card'] using hP₂
  have hS₃ : S₃.card = 2 * t := by simpa [S₃, Set.ncard_eq_toFinset_card'] using hS_card
  have hS_fin : Fintype.card S = 2 * t := by
    have heqv : S ≃ S₃ := Equiv.subtypeEquivRight (fun x ↦ Set.mem_toFinset.symm)
    rw [Fintype.card_congr heqv, Fintype.card_coe, hS₃]
  have hS_eq : Fintype.card (Fin (2 * t)) = Fintype.card S := by
    rw [Fintype.card_fin, hS_fin]
  obtain ⟨eqS, heqS⟩ :=
    exists_equiv_map_eq_of_isKFactor_one hS_eq (isKFactor_innerOneFactor t) hIS
  have heqS_adj : ∀ s : Fin (2 * t), μH (eqS s).1 = (eqS (innerPartner t s)).1 := fun s ↦ by
    have h1 : (innerOneFactor t).Adj s (innerPartner t s) := (innerOneFactor_adj t s _).mpr rfl
    have h2 : I_S.Adj (eqS s) (eqS (innerPartner t s)) := by
      rw [← heqS, ← Equiv.coe_toEmbedding eqS, map_adj_apply]
      exact h1
    exact (hμH.toSimpleGraph_adj _ _).mp (hIS_le h2)
  let e₁ : Fin 4 ≃ S₁ := (S₁.equivFin.trans (finCongr hS₁)).symm
  have hp1_pair : ∀ i : Fin 4, μH (e₁ i).1 ∈ S₂ := fun i ↦ by
    have hi : (e₁ i).1 ∈ P₁ := Set.mem_toFinset.mp (e₁ i).2
    obtain ⟨v, hvP2, huv⟩ := hpair (e₁ i).1 hi
    have hμ : μH (e₁ i).1 = v := (hμH.toSimpleGraph_adj _ _).mp huv
    exact Set.mem_toFinset.mpr (hμ ▸ hvP2)
  let f₂ : Fin 4 → S₂ := fun i ↦ ⟨μH (e₁ i).1, hp1_pair i⟩
  have hf₂_inj : Function.Injective f₂ := fun i j hij ↦ by
    have hval : μH (e₁ i).1 = μH (e₁ j).1 := congrArg Subtype.val hij
    exact e₁.injective (Subtype.ext (hμH.involutive.injective hval))
  let e₂ : Fin 4 ≃ S₂ := Equiv.ofBijective f₂
    ((Fintype.bijective_iff_injective_and_card f₂).mpr
      ⟨hf₂_inj, by rw [Fintype.card_fin, Fintype.card_coe, hS₂]⟩)
  have he₂_val : ∀ i : Fin 4, (e₂ i).1 = μH (e₁ i).1 := fun _ ↦ rfl
  let f : Fin 8 ⊕ Fin (2 * t) → V
    | .inl m => if hm : m.val < 4 then (e₁ ⟨m.val, hm⟩).1 else (e₂ ⟨m.val - 4, by omega⟩).1
    | .inr s => (eqS s).1
  have hf_mem1 : ∀ (m : Fin 8) (hm : m.val < 4), f (.inl m) ∈ P₁ := fun m hm ↦ by
    simp only [f, hm, ↓reduceDIte]
    exact Set.mem_toFinset.mp (e₁ _).2
  have hf_mem2 : ∀ (m : Fin 8) (hm : ¬ m.val < 4), f (.inl m) ∈ P₂ := fun m hm ↦ by
    simp only [f, hm, ↓reduceDIte]
    exact Set.mem_toFinset.mp (e₂ _).2
  have hf_memS : ∀ (s : Fin (2 * t)), f (.inr s) ∈ S := fun s ↦ (eqS s).2
  have hf_inj : Function.Injective f := by
    rintro (m₁ | s₁) (m₂ | s₂) hxy
    · by_cases h1 : m₁.val < 4 <;> by_cases h2 : m₂.val < 4
      · simp only [f, h1, h2, ↓reduceDIte] at hxy
        have hidx := congrArg Fin.val (e₁.injective (Subtype.ext hxy))
        exact congrArg Sum.inl (Fin.ext hidx)
      · exact (Set.disjoint_left.mp hdisj12 (hf_mem1 m₁ h1) (hxy ▸ hf_mem2 m₂ h2)).elim
      · exact (Set.disjoint_left.mp hdisj12 (hf_mem1 m₂ h2) (hxy.symm ▸ hf_mem2 m₁ h1)).elim
      · simp only [f, h1, h2, ↓reduceDIte] at hxy
        have hidx := congrArg Fin.val (e₂.injective (Subtype.ext hxy))
        have hm1 := m₁.isLt; have hm2 := m₂.isLt
        exact congrArg Sum.inl (Fin.ext (by dsimp at hidx; omega))
    · by_cases h1 : m₁.val < 4
      · exact (Set.disjoint_left.mp hdisj1S (hf_mem1 m₁ h1) (hxy ▸ hf_memS s₂)).elim
      · exact (Set.disjoint_left.mp hdisj2S (hf_mem2 m₁ h1) (hxy ▸ hf_memS s₂)).elim
    · by_cases h2 : m₂.val < 4
      · exact (Set.disjoint_left.mp hdisj1S (hf_mem1 m₂ h2) (hxy.symm ▸ hf_memS s₁)).elim
      · exact (Set.disjoint_left.mp hdisj2S (hf_mem2 m₂ h2) (hxy.symm ▸ hf_memS s₁)).elim
    · exact congrArg Sum.inr (eqS.injective (Subtype.ext hxy))
  let eqV : (Fin 8 ⊕ Fin (2 * t)) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard]; omega⟩)
  have hcomm : ∀ x : Fin 8 ⊕ Fin (2 * t), eqV (cocktailPartner t x) = μH (eqV x) := by
    rintro (m | s)
    · rw [cocktailPartner_inl]
      change f (.inl (m + 4)) = μH (f (.inl m))
      have hm8 := m.isLt
      have hmadd : (m + 4).val = (m.val + 4) % 8 := Fin.val_add m 4
      by_cases hm : m.val < 4
      · have hm4 : ¬ (m + 4).val < 4 := by omega
        simp only [f, hm, hm4, ↓reduceDIte]
        have hidx : (⟨(m + 4).val - 4, by omega⟩ : Fin 4) = ⟨m.val, hm⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, he₂_val]
      · have hm4 : (m + 4).val < 4 := by omega
        simp only [f, hm, hm4, ↓reduceDIte]
        have hidx : (⟨(m + 4).val, hm4⟩ : Fin 4) = ⟨m.val - 4, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, he₂_val, hμH.apply_apply]
    · rw [cocktailPartner_inr]
      exact (heqS_adj s).symm
  let e : cocktailGraph t ≃g (completeGraph V \ hμH.toSimpleGraph) :=
    { toEquiv := eqV
      map_rel_iff' := by
        intro u v
        rw [sdiff_adj, hμH.toSimpleGraph_adj, ← hcomm u, cocktailGraph_adj]
        simp only [completeGraph_eq_top, top_adj, ne_eq, eqV.injective.eq_iff] }
  let eS : cocktailSubGraph t ≃g (completeGraph S \ I_S) :=
    { toEquiv := eqS
      map_rel_iff' := by
        intro u v
        rw [sdiff_adj, ← heqS, ← Equiv.coe_toEmbedding eqS, map_adj_apply,
          innerOneFactor_adj, cocktailSubGraph_adj]
        simp only [completeGraph_eq_top, top_adj, ne_eq, Equiv.coe_toEmbedding,
          eqS.injective.eq_iff] }
  refine ⟨e, eS, ?_, ?_, fun _ ↦ rfl⟩
  · ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with m | s
      · rw [mem_cocktailP1_inl] at hx
        exact hf_mem1 m hx
      · exact absurd hx (mem_cocktailP1_inr t s)
    · intro hv
      let i := e₁.symm ⟨v, Set.mem_toFinset.mpr hv⟩
      refine ⟨.inl ⟨i.val, by omega⟩, (mem_cocktailP1_inl t _).mpr (by dsimp; omega), ?_⟩
      change f (.inl ⟨i.val, by omega⟩) = v
      simp only [f, i.isLt, ↓reduceDIte]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨v, Set.mem_toFinset.mpr hv⟩)
  · ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with m | s
      · rw [mem_cocktailP2_inl] at hx
        exact hf_mem2 m (by omega)
      · exact absurd hx (mem_cocktailP2_inr t s)
    · intro hv
      let i := e₂.symm ⟨v, Set.mem_toFinset.mpr hv⟩
      refine ⟨.inl ⟨i.val + 4, by omega⟩, (mem_cocktailP2_inl t _).mpr (by dsimp; omega), ?_⟩
      change f (.inl ⟨i.val + 4, by omega⟩) = v
      simp only [f, show ¬ i.val + 4 < 4 by omega, ↓reduceDIte]
      have hidx : (⟨i.val + 4 - 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact congrArg Subtype.val (e₂.apply_symm_apply ⟨v, Set.mem_toFinset.mpr hv⟩)

/-- Lemma `lem: flower form 2` (`L1235–1244`): for any finite vertex type `V` of order
`2 * t + 8` (`1 ≤ t`), any `1`-factor `I_H` on `V` restricting to a `1`-factor `I_S` on a
`2 * t`-element subset `S ⊆ V`, and any partition of `V \ S` into `4`-element sets `P₁, P₂`
paired by `I_H`, there exist `4`-cycle decompositions `B_S` of `completeGraph S \ I_S` and
`B_diff` extending `B_S` to `completeGraph V \ I_H` such that the combined decomposition is
anchored to `![P₁, P₂]`. -/
theorem exists_anchored_decomp_cocktail {V : Type*} [Fintype V] {t : ℕ} (ht : 1 ≤ t)
    (hcard : Fintype.card V = 2 * t + 8)
    {I_H : SimpleGraph V} (hIH : (completeGraph V).IsKFactor I_H 1)
    {S : Set V} (hS_card : S.ncard = 2 * t)
    {I_S : SimpleGraph S} (hIS : (completeGraph S).IsKFactor I_S 1)
    (hIS_le : I_S ≤ I_H.induce S)
    {P₁ P₂ : Set V} (hP₁ : P₁.ncard = 4) (hP₂ : P₂.ncard = 4)
    (hdisj12 : Disjoint P₁ P₂) (hdisj1S : Disjoint P₁ S) (hdisj2S : Disjoint P₂ S)
    (hpair : ∀ u ∈ P₁, ∃ v ∈ P₂, I_H.Adj u v) :
    ∃ (B_S : CocktailSIdx t → (completeGraph S \ I_S).Subgraph)
      (B_diff : CocktailDiffIdx t → (completeGraph V \ I_H).Subgraph),
      (completeGraph S \ I_S).IsHDecomposition (cycleGraph 4) B_S ∧
      (completeGraph V \ I_H).IsHDecomposition (cycleGraph 4)
        (Sum.elim (fun s ↦ (B_S s).map (cocktailInclusionHom hIH hIS hIS_le).toHom) B_diff) ∧
      IsAnchored
        (Sum.elim (fun s ↦ (B_S s).map (cocktailInclusionHom hIH hIS hIS_le).toHom) B_diff)
        ![P₁, P₂] := by
  obtain ⟨e, eS, hP1_img, hP2_img, heS⟩ :=
    exists_iso_cocktailGraph hcard hIH hS_card hIS hIS_le hP₁ hP₂ hdisj12 hdisj1S hdisj2S hpair
  let B_S : CocktailSIdx t → (completeGraph S \ I_S).Subgraph :=
    fun s ↦ (cocktailSDecomp t s).map eS.toHom
  let B_diff : CocktailDiffIdx t → (completeGraph V \ I_H).Subgraph :=
    fun d ↦ (cocktailDiffDecomp t d).map e.toHom
  have hS_dec : (completeGraph S \ I_S).IsHDecomposition (cycleGraph 4) B_S :=
    (isHDecomposition_cocktailSDecomp t ht).congr eS Iso.refl
  have hcomp_eq : (cocktailInclusionHom hIH hIS hIS_le).toHom.comp eS.toHom =
      e.toHom.comp (cocktailSubHom t).toHom := by
    ext s
    rw [Hom.coe_comp, Hom.coe_comp, Function.comp_apply, Function.comp_apply]
    change cocktailInclusionHom hIH hIS hIS_le (eS s) = e (cocktailSubHom t s)
    rw [cocktailInclusionHom_apply, cocktailSubHom_apply, heS s]
  have hsum_eq :
      Sum.elim (fun s ↦ (B_S s).map (cocktailInclusionHom hIH hIS hIS_le).toHom) B_diff =
        fun x ↦ (cocktailDecomp t x).map e.toHom := by
    funext x
    rcases x with s | d
    · simp only [Sum.elim_inl, cocktailDecomp_inl, B_S, ← Subgraph.map_comp, hcomp_eq]
    · rfl
  have hFull_dec : (completeGraph V \ I_H).IsHDecomposition (cycleGraph 4)
      (Sum.elim (fun s ↦ (B_S s).map (cocktailInclusionHom hIH hIS hIS_le).toHom) B_diff) := by
    rw [hsum_eq]
    exact (isHDecomposition_cocktailDecomp t ht).congr e Iso.refl
  have hAnch : IsAnchored
      (Sum.elim (fun s ↦ (B_S s).map (cocktailInclusionHom hIH hIS hIS_le).toHom) B_diff)
      ![P₁, P₂] := by
    rw [hsum_eq]
    have hT : ![P₁, P₂] = fun c ↦ e '' ![cocktailP1 t, cocktailP2 t] c := by
      funext c; fin_cases c <;> simp [hP1_img, hP2_img]
    rw [hT]
    exact (isAnchored_map_iso_iff e (cocktailDecomp t) ![cocktailP1 t, cocktailP2 t]).mpr
      (cocktailDecomp_isAnchored t ht)
  exact ⟨B_S, B_diff, hS_dec, hFull_dec, hAnch⟩

end GeneralCocktailLemma

end Papers.arxiv_2605_14804
