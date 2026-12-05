module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.PatternsMatching

/-!
# Color-Forcing System for the Crossing Pattern (`crossing`)

Formalization of the crossing matching-pattern construction and color-forcing lemma in
Section 3.3 of `arXiv:2606.16955`:

* `CrossingBase`, `crossingBranchGraph`, `crossingBranchCopies`, `crossingSystemGraph`,
  `crossingSystemCopies`, `crossingBranch_isSCycle`, `extInl_mem_crossingSystemCopies`,
  `crossingSystem_isIndCopyIn`, `crossingSystem_forcing`, `crossingSystem_isConform`
  (`dfn:construct-crossing`, `lemma:crossing-edges`).
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### `crossing` Construction (`dfn:construct-crossing`, `lemma:crossing-edges`) -/

section Crossing

/-- Base vertex linear order `(W ×ₗ Fin 3) ⊕ₗ Fin (2 * k + 1)` for the `crossing` branch
construction. -/
abbrev CrossingBase (W : Type*) (k : ℕ) : Type _ :=
  (W ×ₗ Fin 3) ⊕ₗ Fin (2 * k + 1)

private def crossBase {W : Type*} {k : ℕ} (w : W) (c : Fin 3) : CrossingBase W k :=
  toLex (Sum.inl (toLex (w, c)))

private def crossTop {W : Type*} {k : ℕ} (m : Fin (2 * k + 1)) : CrossingBase W k :=
  toLex (Sum.inr m)

private def crossEmb {W : Type*} [LinearOrder W] (k : ℕ) : W ↪o CrossingBase W k :=
  OrderEmbedding.ofStrictMono (fun w => crossBase w 0) fun _ _ h =>
    Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

private def crossTag {W : Type*} {k : ℕ} (z : CrossingBase W k) : ℕ :=
  match ofLex z with
  | Sum.inl p => (ofLex p).2.1
  | Sum.inr m => 3 + m.1

private lemma crossBase_lt_of_fst {W : Type*} [LinearOrder W] {k : ℕ} {w₁ w₂ : W}
    (h : w₁ < w₂) (c₁ c₂ : Fin 3) : crossBase (k := k) w₁ c₁ < crossBase w₂ c₂ :=
  Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

private lemma crossBase_lt_of_snd {W : Type*} [LinearOrder W] {k : ℕ} (w : W)
    {c₁ c₂ : Fin 3} (h : c₁ < c₂) : crossBase (k := k) w c₁ < crossBase w c₂ :=
  Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩))

private def crossingX {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    (j : Fin (k + 3)) : CrossingBase W k :=
  if hj0 : j.1 = 0 then crossBase (edgeMin f.1.toEdgeSet.1) 0
  else if hj1 : j.1 = 1 then crossBase (edgeMin e₂.1) 0
  else if hj2 : j.1 = 2 then crossBase (edgeMin e₂.1) 2
  else if hjk1 : j.1 ≤ k + 1 then crossTop ⟨2 * (j.1 - 3), by omega⟩
  else crossBase (edgeMin f.1.toEdgeSet.1) 1

private def crossingY {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    (j : Fin (k + 3)) : CrossingBase W k :=
  if hj0 : j.1 = 0 then crossBase (edgeMax f.1.toEdgeSet.1) 0
  else if hj1 : j.1 = 1 then crossBase (edgeMax e₂.1) 0
  else if hjk : j.1 ≤ k then crossTop ⟨2 * (j.1 - 2) + 1, by omega⟩
  else if hjk1 : j.1 = k + 1 then crossTop ⟨2 * k - 1, by omega⟩
  else crossTop ⟨2 * k - 2, by omega⟩

private def crossingK {W : Type*} [Fintype W] [LinearOrder W] {F : SimpleGraph W}
    (e₁ e₂ : F.edgeSet) (k : ℕ) (i : Fin (k + 3)) : Finset W :=
  if i.1 = 0 then Finset.univ
  else {edgeMin e₁.1, edgeMin e₂.1, edgeMax e₁.1, edgeMax e₂.1}

private noncomputable def crossingIota {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    (i : Fin (k + 3)) : W → CrossingBase W k :=
  if i.1 = 0 then fun w => crossBase w 0
  else if i.1 ≤ k then
    mapFour (edgeMin e₁.1) (edgeMin e₂.1) (edgeMax e₁.1) (edgeMax e₂.1)
      (crossingX k f i) (crossingX k f (cyclicSucc i))
      (crossingY k f i) (crossingY k f (cyclicSucc i))
  else if i.1 = k + 1 then
    mapFour (edgeMin e₁.1) (edgeMin e₂.1) (edgeMax e₁.1) (edgeMax e₂.1)
      (crossingX k f ⟨k + 2, by omega⟩) (crossingX k f ⟨k + 1, by omega⟩)
      (crossingY k f ⟨k + 2, by omega⟩) (crossingY k f ⟨k + 1, by omega⟩)
  else
    mapFour (edgeMin e₁.1) (edgeMin e₂.1) (edgeMax e₁.1) (edgeMax e₂.1)
      (crossingX k f ⟨0, by omega⟩) (crossingX k f ⟨k + 2, by omega⟩)
      (crossingY k f ⟨0, by omega⟩) (crossingY k f ⟨k + 2, by omega⟩)

private lemma crossingX_zero {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    crossingX k f ⟨0, by omega⟩ = crossBase (edgeMin f.1.toEdgeSet.1) 0 := by simp [crossingX]

private lemma crossingX_one {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    crossingX k f ⟨1, by omega⟩ = crossBase (edgeMin e₂.1) 0 := by simp [crossingX]

private lemma crossingX_two {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    crossingX k f ⟨2, by omega⟩ = crossBase (edgeMin e₂.1) 2 := by simp [crossingX]

private lemma crossingX_mid {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    {j : Fin (k + 3)} (hj3 : 3 ≤ j.1) (hjk1 : j.1 ≤ k + 1) :
    crossingX k f j = crossTop ⟨2 * (j.1 - 3), by omega⟩ := by
  dsimp only [crossingX]; split_ifs <;> first | rfl | omega

private lemma crossingX_last {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} {k : ℕ} (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    crossingX k f ⟨k + 2, by omega⟩ = crossBase (edgeMin f.1.toEdgeSet.1) 1 := by
  simp [crossingX]; omega

private lemma crossingY_zero {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    crossingY k f ⟨0, by omega⟩ = crossBase (edgeMax f.1.toEdgeSet.1) 0 := by simp [crossingY]

private lemma crossingY_one {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    crossingY k f ⟨1, by omega⟩ = crossBase (edgeMax e₂.1) 0 := by simp [crossingY]

private lemma crossingY_mid {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    {j : Fin (k + 3)} (hj2 : 2 ≤ j.1) (hjk : j.1 ≤ k) :
    crossingY k f j = crossTop ⟨2 * (j.1 - 2) + 1, by omega⟩ := by
  dsimp only [crossingY]; split_ifs <;> first | rfl | omega

private lemma crossingY_k1 {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} {k : ℕ} (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    crossingY k f ⟨k + 1, by omega⟩ = crossTop ⟨2 * k - 1, by omega⟩ := by
  simp [crossingY]; omega

private lemma crossingY_last {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} {k : ℕ} (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    crossingY k f ⟨k + 2, by omega⟩ = crossTop ⟨2 * k - 2, by omega⟩ := by
  simp [crossingY]

private lemma crossingIota_mid {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    {i : Fin (k + 3)} (hi0 : i.1 ≠ 0) (hik : i.1 ≤ k) :
    crossingIota F e₁ e₂ f i =
      mapFour (edgeMin e₁.1) (edgeMin e₂.1) (edgeMax e₁.1) (edgeMax e₂.1)
        (crossingX k f i) (crossingX k f (cyclicSucc i))
        (crossingY k f i) (crossingY k f (cyclicSucc i)) := by
  dsimp only [crossingIota]; split_ifs <;> first | rfl | omega

private lemma crossingIota_k1 {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    {i : Fin (k + 3)} (hik1 : i.1 = k + 1) :
    crossingIota F e₁ e₂ f i =
      mapFour (edgeMin e₁.1) (edgeMin e₂.1) (edgeMax e₁.1) (edgeMax e₂.1)
        (crossingX k f ⟨k + 2, by omega⟩) (crossingX k f ⟨k + 1, by omega⟩)
        (crossingY k f ⟨k + 2, by omega⟩) (crossingY k f ⟨k + 1, by omega⟩) := by
  dsimp only [crossingIota]; split_ifs <;> first | rfl | omega

private lemma crossingIota_last {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    {i : Fin (k + 3)} (hik : ¬i.1 ≤ k) (hik1 : i.1 ≠ k + 1) :
    crossingIota F e₁ e₂ f i =
      mapFour (edgeMin e₁.1) (edgeMin e₂.1) (edgeMax e₁.1) (edgeMax e₂.1)
        (crossingX k f ⟨0, by omega⟩) (crossingX k f ⟨k + 2, by omega⟩)
        (crossingY k f ⟨0, by omega⟩) (crossingY k f ⟨k + 2, by omega⟩) := by
  dsimp only [crossingIota]; split_ifs <;> first | rfl | omega

private lemma crossingX_lt_crossingY {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂)
    (j : Fin (k + 3)) : crossingX k f j < crossingY k f j := by
  by_cases h0 : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, crossingX_zero, crossingY_zero]
    exact crossBase_lt_of_fst (edgeMin_lt_edgeMax f.1.toEdgeSet) 0 0
  · by_cases h1 : j.1 = 1
    · rw [show j = ⟨1, by omega⟩ from Fin.ext h1, crossingX_one, crossingY_one]
      exact crossBase_lt_of_fst (edgeMin_lt_edgeMax e₂) 0 0
    · by_cases h2 : j.1 = 2
      · rw [show j = ⟨2, by omega⟩ from Fin.ext h2, crossingX_two,
          crossingY_mid k f (by dsimp; omega) (by dsimp; omega)]
        exact Sum.Lex.inl_lt_inr _ _
      · by_cases hjk : j.1 ≤ k
        · rw [crossingX_mid k f (by omega) (by omega), crossingY_mid k f (by omega) hjk]
          exact Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by omega))
        · by_cases hjk1 : j.1 = k + 1
          · rw [show j = ⟨k + 1, by omega⟩ from Fin.ext hjk1,
              crossingX_mid k f (by dsimp; omega) (by dsimp; omega), crossingY_k1 hk f]
            exact Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega))
          · rw [show j = ⟨k + 2, by omega⟩ from Fin.ext (by have := j.isLt; dsimp; omega),
              crossingX_last hk f, crossingY_last hk f]
            exact Sum.Lex.inl_lt_inr _ _

private lemma crossing_step_order {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    (∀ i : Fin (k + 3), 1 ≤ i.1 → i.1 ≤ k →
      crossingX k f i < crossingX k f (cyclicSucc i) ∧
      crossingX k f (cyclicSucc i) < crossingY k f i ∧
      crossingY k f i < crossingY k f (cyclicSucc i)) ∧
    (crossingX k f ⟨k + 2, by omega⟩ < crossingX k f ⟨k + 1, by omega⟩ ∧
      crossingX k f ⟨k + 1, by omega⟩ < crossingY k f ⟨k + 2, by omega⟩ ∧
      crossingY k f ⟨k + 2, by omega⟩ < crossingY k f ⟨k + 1, by omega⟩) ∧
    (crossingX k f ⟨0, by omega⟩ < crossingX k f ⟨k + 2, by omega⟩ ∧
      crossingX k f ⟨k + 2, by omega⟩ < crossingY k f ⟨0, by omega⟩ ∧
      crossingY k f ⟨0, by omega⟩ < crossingY k f ⟨k + 2, by omega⟩) := by
  refine ⟨fun i hi1 hik => ?_, ?_, ?_⟩
  · have hi_lt : i.1 + 1 < k + 3 := by omega
    rw [cyclicSucc_succ_eq hi_lt]
    by_cases hi1' : i.1 = 1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1'
      have h2_lt : 2 < k + 3 := Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.add_le_add_right hk 3)
      have hs : (⟨i.1 + 1, hi_lt⟩ : Fin (k + 3)) = ⟨2, h2_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hs, hi_eq, crossingX_one, crossingX_two, crossingY_one,
        crossingY_mid k f (by dsimp; omega) (by dsimp; omega)]
      exact ⟨crossBase_lt_of_snd _ (by decide),
        crossBase_lt_of_fst (edgeMin_lt_edgeMax e₂) _ _, Sum.Lex.inl_lt_inr _ _⟩
    · by_cases hi2' : i.1 = 2
      · have h2_lt : 2 < k + 3 := Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.add_le_add_right hk 3)
        have h3_lt : 3 < k + 3 := Nat.lt_of_lt_of_le (by decide : 3 < 5) (Nat.add_le_add_right hk 3)
        have hi_eq : i = ⟨2, h2_lt⟩ := Fin.ext hi2'
        have hs : (⟨i.1 + 1, hi_lt⟩ : Fin (k + 3)) = ⟨3, h3_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hs, hi_eq, crossingX_two, crossingX_mid k f (by dsimp; omega) (by dsimp; omega),
          crossingY_mid k f (by dsimp; omega) (by dsimp; omega)]
        refine ⟨Sum.Lex.inl_lt_inr _ _,
          Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega)), ?_⟩
        by_cases hk2 : k = 2
        · subst hk2
          rw [show (⟨3, h3_lt⟩ : Fin 5) = ⟨2 + 1, by omega⟩ from rfl, crossingY_k1 hk f]
          exact Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega))
        · rw [crossingY_mid k f (by dsimp; omega) (by dsimp; omega)]
          exact Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega))
      · rw [crossingX_mid k f (by omega) (by omega),
          crossingX_mid k f (by dsimp; omega) (by dsimp; omega),
          crossingY_mid k f (by omega) hik]
        refine ⟨Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega)),
          Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega)), ?_⟩
        by_cases hik' : i.1 = k
        · have hk1_lt : k + 1 < k + 3 := by omega
          have hs : (⟨i.1 + 1, hi_lt⟩ : Fin (k + 3)) = ⟨k + 1, hk1_lt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hs, crossingY_k1 hk f]
          exact Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by omega))
        · rw [crossingY_mid k f (by dsimp; omega) (by dsimp; omega)]
          exact Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega))
  · rw [crossingX_last hk f, crossingX_mid k f (by dsimp; omega) (by dsimp; omega),
      crossingY_last hk f, crossingY_k1 hk f]
    exact ⟨Sum.Lex.inl_lt_inr _ _,
      Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega)),
      Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by omega))⟩
  · rw [crossingX_zero, crossingX_last hk f, crossingY_zero, crossingY_last hk f]
    exact ⟨crossBase_lt_of_snd _ (by decide),
      crossBase_lt_of_fst (edgeMin_lt_edgeMax f.1.toEdgeSet) _ _, Sum.Lex.inl_lt_inr _ _⟩

private lemma crossingMono {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂) (k : ℕ) (hk : 2 ≤ k)
    (f : MatchingBranchIdx F e₁ e₂) (i : Fin (k + 3))
    (a : W) (ha : a ∈ crossingK e₁ e₂ k i)
    (b : W) (hb : b ∈ crossingK e₁ e₂ k i) (hab : a < b) :
    crossingIota F e₁ e₂ f i a < crossingIota F e₁ e₂ f i b := by
  have hcr' := isCrossingEdges_iff.mp hcr
  obtain ⟨hstep, hk1, hlast⟩ := crossing_step_order k hk f
  dsimp only [crossingK, crossingIota] at ha hb ⊢
  split_ifs at ha hb ⊢ with hi0 hik hik1
  · exact (crossEmb k).strictMono hab
  · have hs := hstep i (by omega) hik
    exact mapFour_strictMono hcr'.1 hcr'.2.1 hcr'.2.2 hs.1 hs.2.1 hs.2.2 a ha b hb hab
  · exact mapFour_strictMono hcr'.1 hcr'.2.1 hcr'.2.2
      hk1.1 hk1.2.1 hk1.2.2 a ha b hb hab
  · exact mapFour_strictMono hcr'.1 hcr'.2.1 hcr'.2.2
      hlast.1 hlast.2.1 hlast.2.2 a ha b hb hab

private lemma crossing_hedge_spec {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂) (k : ℕ) (hk : 2 ≤ k)
    (f : MatchingBranchIdx F e₁ e₂) (i : Fin (k + 3)) :
    ∃ g₁ g₂ : F.edgeSet,
      (i.1 = 0 ∨ (g₁ = e₁ ∧ g₂ = e₂) ∨ (g₁ = e₂ ∧ g₂ = e₁)) ∧
      edgeMin g₁.1 ∈ crossingK e₁ e₂ k i ∧ edgeMax g₁.1 ∈ crossingK e₁ e₂ k i ∧
      edgeMin g₂.1 ∈ crossingK e₁ e₂ k i ∧ edgeMax g₂.1 ∈ crossingK e₁ e₂ k i ∧
      crossingIota F e₁ e₂ f i (edgeMin g₁.1) = crossingX k f i ∧
      crossingIota F e₁ e₂ f i (edgeMax g₁.1) = crossingY k f i ∧
      crossingIota F e₁ e₂ f i (edgeMin g₂.1) = crossingX k f (cyclicSucc i) ∧
      crossingIota F e₁ e₂ f i (edgeMax g₂.1) = crossingY k f (cyclicSucc i) := by
  have hcr' := isCrossingEdges_iff.mp hcr
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, Nat.zero_lt_succ (k + 2)⟩ := Fin.ext hi0
    rw [hi_eq]
    refine ⟨f.1.toEdgeSet, e₂, Or.inl rfl, by simp [crossingK], by simp [crossingK],
      by simp [crossingK], by simp [crossingK],
      by simp [crossingIota, crossingX], by simp [crossingIota, crossingY],
      ?_, ?_⟩
    · rw [cyclicSucc_zero_eq_one (by omega), crossingX_one]; simp [crossingIota]
    · rw [cyclicSucc_zero_eq_one (by omega), crossingY_one]; simp [crossingIota]
  · have hmem : edgeMin e₁.1 ∈ crossingK e₁ e₂ k i ∧ edgeMax e₁.1 ∈ crossingK e₁ e₂ k i ∧
        edgeMin e₂.1 ∈ crossingK e₁ e₂ k i ∧ edgeMax e₂.1 ∈ crossingK e₁ e₂ k i := by
      simp [crossingK, hi0]
    by_cases hik : i.1 ≤ k
    · obtain ⟨ev1, ev2, ev3, ev4⟩ := mapFour_eval hcr'.1 hcr'.2.1 hcr'.2.2
        (crossingX k f i) (crossingX k f (cyclicSucc i))
        (crossingY k f i) (crossingY k f (cyclicSucc i))
      refine ⟨e₁, e₂, Or.inr (Or.inl ⟨rfl, rfl⟩), hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_⟩
      rw [crossingIota_mid F e₁ e₂ f hi0 hik]; exact ⟨ev1, ev3, ev2, ev4⟩
    · have hk1_lt : k + 1 < k + 3 := by omega
      have hk2_lt : k + 2 < k + 3 := Nat.lt_succ_self (k + 2)
      have h0_lt : 0 < k + 3 := Nat.zero_lt_succ (k + 2)
      by_cases hik1 : i.1 = k + 1
      · have hi_eq : i = ⟨k + 1, hk1_lt⟩ := Fin.ext hik1
        have hsc : cyclicSucc i = ⟨k + 2, hk2_lt⟩ := by
          rw [hi_eq, cyclicSucc_succ_eq (i := ⟨k + 1, hk1_lt⟩) (by dsimp; exact hk2_lt)]
        obtain ⟨ev1, ev2, ev3, ev4⟩ := mapFour_eval hcr'.1 hcr'.2.1 hcr'.2.2
          (crossingX k f ⟨k + 2, by omega⟩) (crossingX k f ⟨k + 1, by omega⟩)
          (crossingY k f ⟨k + 2, by omega⟩) (crossingY k f ⟨k + 1, by omega⟩)
        refine ⟨e₂, e₁, Or.inr (Or.inr ⟨rfl, rfl⟩), hmem.2.2.1, hmem.2.2.2, hmem.1, hmem.2.1, ?_⟩
        rw [crossingIota_k1 F e₁ e₂ f hik1, hsc, hi_eq]; exact ⟨ev2, ev4, ev1, ev3⟩
      · have hi_eq : i = ⟨k + 2, hk2_lt⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        have hsc : cyclicSucc i = ⟨0, h0_lt⟩ := by
          rw [hi_eq]; exact cyclicSucc_add_one_last
        obtain ⟨ev1, ev2, ev3, ev4⟩ := mapFour_eval hcr'.1 hcr'.2.1 hcr'.2.2
          (crossingX k f ⟨0, by omega⟩) (crossingX k f ⟨k + 2, by omega⟩)
          (crossingY k f ⟨0, by omega⟩) (crossingY k f ⟨k + 2, by omega⟩)
        refine ⟨e₂, e₁, Or.inr (Or.inr ⟨rfl, rfl⟩), hmem.2.2.1, hmem.2.2.2, hmem.1, hmem.2.1, ?_⟩
        rw [crossingIota_last F e₁ e₂ f hik hik1, hsc, hi_eq]; exact ⟨ev2, ev4, ev1, ev3⟩

private theorem crossingBranch_isSCycleWith {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    let xV : Fin (k + 3) → ExtVert (CrossingBase W k) (Fin (k + 3)) W :=
      fun j => extInl (crossingX k f j)
    let yV : Fin (k + 3) → ExtVert (CrossingBase W k) (Fin (k + 3)) W :=
      fun j => extInl (crossingY k f j)
    have hxyV : ∀ j : Fin (k + 3), xV j ≠ yV j :=
      fun j h => (crossingX_lt_crossingY k hk f j).ne (extInl.injective h)
    IsSCycleWith
      (matchingBranchGraph F (crossingK e₁ e₂ k) (crossingIota F e₁ e₂ f)
        (crossingMono F e₁ e₂ hcr k hk f))
      F (skeletonOfPairs xV yV hxyV) (fun j => s(xV j, yV j))
      (matchingBranchCopy (crossingK e₁ e₂ k) (crossingIota F e₁ e₂ f)
        (crossingMono F e₁ e₂ hcr k hk f)) := by
  have hcr' := isCrossingEdges_iff.mp hcr
  let tx : Fin (k + 3) → ℕ := fun j =>
    if j.1 ≤ 1 then 0 else if j.1 = 2 then 2 else if j.1 ≤ k + 1 then 3 + 2 * (j.1 - 3) else 1
  let ty : Fin (k + 3) → ℕ := fun j =>
    if j.1 ≤ 1 then 0 else if j.1 ≤ k then 3 + (2 * (j.1 - 2) + 1)
    else if j.1 = k + 1 then 3 + (2 * k - 1) else 3 + (2 * k - 2)
  have htx : ∀ j : Fin (k + 3), crossTag (crossingX k f j) = tx j := by
    intro j; have := j.isLt; dsimp only [crossingX, tx]; split_ifs <;>
      simp [crossTag, crossBase, crossTop] <;> omega
  have hty : ∀ j : Fin (k + 3), crossTag (crossingY k f j) = ty j := by
    intro j; have := j.isLt; dsimp only [crossingY, ty]; split_ifs <;>
      simp [crossTag, crossBase, crossTop] <;> omega
  obtain ⟨hinj, hconsec, hrange⟩ := matchingEndpoints_valid (by omega) f (crossEmb k)
    (crossingX k f) (crossingY k f) crossTag tx ty
    (fun _ => rfl) htx hty
    (fun j => by dsimp only [tx]; split_ifs <;> simp [*])
    (fun j => by dsimp only [ty]; split_ifs <;> simp [*]; omega)
    (fun i j hi hj h => by
      have := i.isLt; have := j.isLt; dsimp only [tx] at h
      split_ifs at h <;> exact Fin.ext (by omega))
    (fun i j hi hj h => by
      have := i.isLt; have := j.isLt; dsimp only [ty] at h
      split_ifs at h <;> exact Fin.ext (by omega))
    (fun i j hi hj h => by
      have := i.isLt; have := j.isLt; dsimp only [tx, ty] at h; split_ifs at h <;> omega)
    (crossingX_zero k f) (crossingY_zero k f) (crossingX_one k f) (crossingY_one k f)
  refine matchingBranch_isSCycleWith F (by omega) (crossEmb k)
    (crossingX k f) (crossingY k f) (crossingX_lt_crossingY k hk f) hinj hconsec
    (Or.inl (by omega)) hrange
    (crossingK e₁ e₂ k) (crossingIota F e₁ e₂ f) (crossingMono F e₁ e₂ hcr k hk f)
    (by simp [crossingIota]; rfl) ?_ ?_
  · intro i hi0
    have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hK_eq : crossingK e₁ e₂ k i =
        {edgeMin e₁.1, edgeMin e₂.1, edgeMax e₁.1, edgeMax e₂.1} := by
      dsimp only [crossingK]; split_ifs <;> first | rfl | omega
    by_cases hik : i.1 ≤ k
    · rw [hK_eq, crossingIota_mid F e₁ e₂ f hi0' hik, mapFour_image hcr'.1 hcr'.2.1 hcr'.2.2]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · have hk1_lt : k + 1 < k + 3 := by omega
      have hk2_lt : k + 2 < k + 3 := Nat.lt_succ_self (k + 2)
      have h0_lt : 0 < k + 3 := Nat.zero_lt_succ (k + 2)
      by_cases hik1 : i.1 = k + 1
      · have hi_eq : i = ⟨k + 1, hk1_lt⟩ := Fin.ext hik1
        have hsc : cyclicSucc i = ⟨k + 2, hk2_lt⟩ := by
          rw [hi_eq, cyclicSucc_succ_eq (i := ⟨k + 1, hk1_lt⟩) (by dsimp; exact hk2_lt)]
        rw [hK_eq, crossingIota_k1 F e₁ e₂ f hik1, mapFour_image hcr'.1 hcr'.2.1 hcr'.2.2,
          hsc, hi_eq]
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · have hi_eq : i = ⟨k + 2, hk2_lt⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        have hsc : cyclicSucc i = ⟨0, h0_lt⟩ := by
          rw [hi_eq]; exact cyclicSucc_add_one_last
        rw [hK_eq, crossingIota_last F e₁ e₂ f hik hik1, mapFour_image hcr'.1 hcr'.2.1 hcr'.2.2,
          hsc, hi_eq]
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · intro i
    obtain ⟨g₁, g₂, _, h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩ :=
      crossing_hedge_spec F e₁ e₂ hcr k hk f i
    exact ⟨⟨g₁, h1a, h1b, hi1a, hi1b⟩, ⟨g₂, h2a, h2b, hi2a, hi2b⟩⟩

/-- Branch `S`-cycle subgraph for a `crossing` pair of edges (`dfn:construct-crossing`). -/
noncomputable def crossingBranchGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    Subgraph (⊤ : SimpleGraph (ExtVert (CrossingBase W k) (Fin (k + 3)) W)) :=
  matchingBranchGraph F (crossingK e₁ e₂ k) (crossingIota F e₁ e₂ f)
    (crossingMono F e₁ e₂ hcr k hk f)

/-- Branch `S`-cycle copy family for a `crossing` pair of edges (`dfn:construct-crossing`). -/
noncomputable def crossingBranchCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    Set (W ↪o ExtVert (CrossingBase W k) (Fin (k + 3)) W) :=
  matchingBranchCopies (crossingK e₁ e₂ k) (crossingIota F e₁ e₂ f)
    (crossingMono F e₁ e₂ hcr k hk f)

/-- Free-amalgamation `F`-system subgraph for a `crossing` pair of edges
(`dfn:construct-crossing`). -/
noncomputable def crossingSystemGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    Subgraph (⊤ : SimpleGraph (ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (CrossingBase W k) (Fin (k + 3)) W))) :=
  branchUnionGraph F (crossingBranchGraph F e₁ e₂ hcr k hk)
    (fun f => matchingBranchCopy (crossingK e₁ e₂ k) (crossingIota F e₁ e₂ f)
      (crossingMono F e₁ e₂ hcr k hk f) ⟨0, by omega⟩)

/-- Free-amalgamation copy family for a `crossing` pair of edges (`dfn:construct-crossing`). -/
noncomputable def crossingSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    Set (W ↪o ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (CrossingBase W k) (Fin (k + 3)) W)) :=
  branchUnionCopies (crossingBranchCopies F e₁ e₂ hcr k hk)
    (fun f => matchingBranchCopy (crossingK e₁ e₂ k) (crossingIota F e₁ e₂ f)
      (crossingMono F e₁ e₂ hcr k hk f) ⟨0, by omega⟩)

/-- Each `crossing` branch forms an `S`-cycle of length `k + 3`. -/
theorem crossingBranch_isSCycle {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    ∃ S, IsSCycle (crossingBranchGraph F e₁ e₂ hcr k hk f) F
      (crossingBranchCopies F e₁ e₂ hcr k hk f) S (k + 3) :=
  ⟨_, _, _, matchingBranchCopies_def _ _ _, crossingBranch_isSCycleWith F e₁ e₂ hcr k hk f⟩

/-- The distinguished base copy `extInl` belongs to `crossingSystemCopies`. -/
theorem extInl_mem_crossingSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    (extInl : W ↪o ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (CrossingBase W k) (Fin (k + 3)) W)) ∈
      crossingSystemCopies F e₁ e₂ hcr k hk :=
  extInl_mem_branchUnionCopies _ _

/-- Every copy in `crossingSystemCopies` is an ordered induced copy of `F` in
`crossingSystemGraph`. -/
theorem crossingSystem_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    ∀ φ ∈ crossingSystemCopies F e₁ e₂ hcr k hk,
      IsIndCopyIn (crossingSystemGraph F e₁ e₂ hcr k hk) F φ :=
  matchingSystem_isIndCopyIn (by omega)
    (fun _ => crossingK e₁ e₂ k) (fun f => crossingIota F e₁ e₂ f)
    (crossingMono F e₁ e₂ hcr k hk) (crossingX k) (crossingY k)
    (crossingX_lt_crossingY k hk) (crossingBranch_isSCycleWith F e₁ e₂ hcr k hk)

/-- Color-forcing lemma for a `crossing` pair of edges (`lemma:crossing-edges`). -/
theorem crossingSystem_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k)
    {ψ : (crossingSystemGraph F e₁ e₂ hcr k hk).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (crossingSystemGraph F e₁ e₂ hcr k hk) F
        (crossingSystemCopies F e₁ e₂ hcr k hk)) ψ)
    (hf₁ : ∃ f₁ ∈ copySet (crossingSystemGraph F e₁ e₂ hcr k hk) F
        (crossingSystemCopies F e₁ e₂ hcr k hk),
      ψ (f₁.mapEdge e₁) = ψ (f₁.mapEdge e₂)) :
    ∀ g ∈ copySet (crossingSystemGraph F e₁ e₂ hcr k hk) F
        (crossingSystemCopies F e₁ e₂ hcr k hk),
      IsMonochromatic F (pullbackColoring g.toGraphEmbedding ψ) :=
  matchingSystem_forcing (by omega) (crossEmb k)
    (fun _ => crossingK e₁ e₂ k) (fun f => crossingIota F e₁ e₂ f)
    (crossingMono F e₁ e₂ hcr k hk) (crossingX k) (crossingY k)
    (crossingX_lt_crossingY k hk) (crossingBranch_isSCycleWith F e₁ e₂ hcr k hk)
    (fun _ => rfl) (fun _ => rfl)
    (fun f => crossingX_zero k f) (fun f => crossingY_zero k f)
    (fun f => crossingX_one k f) (fun f => crossingY_one k f)
    (fun f i hi1 =>
      let ⟨g₁, g₂, hpair, h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩ :=
        crossing_hedge_spec F e₁ e₂ hcr k hk f i
      ⟨g₁, g₂, hpair.resolve_left (by omega), h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩)
    hhom hf₁

/-- `n`-conformity of the `crossing` system (`lemma:crossing-edges`). -/
theorem crossingSystem_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hcr : IsCrossingEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (hbound : max (8 : ℕ∞)
      (max (min (2 * F.eoddGirth) ((4 * n + 2 : ℕ) : ℕ∞))
        ((2 * n + 4 : ℕ) : ℕ∞)) ≤ k) :
    IsConform F (crossingSystemGraph F e₁ e₂ hcr k hk).coe
      (copySet (crossingSystemGraph F e₁ e₂ hcr k hk) F
        (crossingSystemCopies F e₁ e₂ hcr k hk)) n :=
  matchingSystem_isConform (by omega)
    (fun _ => crossingK e₁ e₂ k) (fun f => crossingIota F e₁ e₂ f)
    (crossingMono F e₁ e₂ hcr k hk) (crossingX k) (crossingY k)
    (crossingX_lt_crossingY k hk) (crossingBranch_isSCycleWith F e₁ e₂ hcr k hk)
    ((scycle_l_bound_of_k_bound F hbound).trans (ENat.natCast_le_natCast.mpr (by omega)))

end Crossing

end Papers.arxiv_2606_16955
