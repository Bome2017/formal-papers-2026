module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.Prelims

/-!
# Odd Case and Even Shattering for the Five-Swap Affine Witness

This module formalizes Section 3 of SangHyun Park's paper *"Hamilton
decompositions of the directed 3-torus: a return-map and odometer view"* (`arXiv:2603.24708`),
under standard Lean axioms:

- **Affine supports & `\label{thm:5swap}`**: `oddLine0`, `oddLine1`, `oddStep1`–`oddStep4`,
  `fiveSwapColoring`, `fiveSwapColoring_kempeReachable`, `fiveSwap_valid` (`3 ≤ m`).
- **`\label{prop:odd-closed}`**: `oddClosedPermFun`, `fiveSwapColoring_perm_eq` (`3 ≤ m`).
- **`\label{prop:odd-odometer}`**: `fiveSwapColoring_returnMap_zero`–`two` (`3 ≤ m`),
  `oddConj0`, `oddConj1`, `oddConj2` (`Odd m`), and `oddConj0_semiconj`–`oddConj2_semiconj`.
- **`\label{thm:odd-hamilton}`**: `fiveSwapColoring_isHamilton_zero`–`two`,
  `fiveSwapColoring_isHamiltonDecomp`, and `odd_hasDirectedHamiltonDecomp` (`3 ≤ m`, `Odd m`).
- **`\label{prop:even-shatter}`**: `fiveSwapColoring_orbitCount_two_even`,
  `fiveSwapColoring_not_isHamilton_two_even`, and `even_shatter` (`4 ≤ m`, `Even m`).

## Main declarations

- `Papers.arxiv_2603_24708.oddLine0`, `oddLine1`, `fiveSwapColoring`, `fiveSwap_valid`
- `Papers.arxiv_2603_24708.oddClosedPermFun`, `fiveSwapColoring_perm_eq`
- `Papers.arxiv_2603_24708.oddConj0`, `oddConj1`, `oddConj2`,
  `fiveSwapColoring_isHamiltonDecomp`, `odd_hasDirectedHamiltonDecomp`
- `Papers.arxiv_2603_24708.fiveSwapColoring_orbitCount_two_even`, `even_shatter`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Theorem `\label{thm:5swap}`: `fiveSwapColoring`, `fiveSwapColoring_kempeReachable`,
    `fiveSwap_valid`.
  - Proposition `\label{prop:odd-closed}`: `oddClosedPermFun`, `fiveSwapColoring_perm_eq`.
  - Proposition `\label{prop:odd-odometer}`: `oddConj0`–`oddConj2`,
    `oddConj0_semiconj`–`oddConj2_semiconj`.
  - Theorem `\label{thm:odd-hamilton}`: `fiveSwapColoring_isHamiltonDecomp`,
    `odd_hasDirectedHamiltonDecomp`.
  - Proposition `\label{prop:even-shatter}`: `fiveSwapColoring_orbitCount_two_even`,
    `even_shatter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Affine Supports and Five-Swap Witness -/

section FiveSwap

private lemma zmod_one_ne_zero {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- The affine line $L_0 = \{v \in (\mathbb{Z}_m)^3 \mid S(v) = 0,\, k = 0\}$. -/
@[expose] def oddLine0 (m : ℕ) : Set (Vertex m) :=
  {v | layerS v = 0 ∧ v.2.2 = 0}

/-- Definitional unfolding of `oddLine0`. -/
lemma oddLine0_def (m : ℕ) : oddLine0 m = {v | layerS v = 0 ∧ v.2.2 = 0} := rfl

/-- Membership characterization for `oddLine0`. -/
@[simp, grind =] theorem mem_oddLine0_iff {m : ℕ} {v : Vertex m} :
    v ∈ oddLine0 m ↔ layerS v = 0 ∧ v.2.2 = 0 := .rfl

/-- The affine line $L_1 = \{v \in (\mathbb{Z}_m)^3 \mid S(v) = 1,\, k = 0\}$. -/
@[expose] def oddLine1 (m : ℕ) : Set (Vertex m) :=
  {v | layerS v = 1 ∧ v.2.2 = 0}

/-- Definitional unfolding of `oddLine1`. -/
lemma oddLine1_def (m : ℕ) : oddLine1 m = {v | layerS v = 1 ∧ v.2.2 = 0} := rfl

/-- Membership characterization for `oddLine1`. -/
@[simp, grind =] theorem mem_oddLine1_iff {m : ℕ} {v : Vertex m} :
    v ∈ oddLine1 m ↔ layerS v = 1 ∧ v.2.2 = 0 := .rfl

private lemma kempeMap_canonicalColoring_zero_one (m : ℕ) (v : Vertex m) :
    kempeMap (canonicalColoring m) 0 1 v = (v.1 + 1, v.2.1 - 1, v.2.2) := by
  rw [kempeMap_apply, Equiv.Perm.inv_eq_iff_eq, canonicalColoring_perm_zero,
    canonicalColoring_perm_one, bumpI_def, bumpJ_def]
  ext <;> simp

/-- The affine line `oddLine0 m` is a union of cycles of `kempeMap (canonicalColoring m) 0 1`. -/
theorem isUnionOfCycles_oddLine0 (m : ℕ) :
    IsUnionOfCycles (kempeMap (canonicalColoring m) 0 1) (oddLine0 m) := by
  intro a ha b hab
  have hS := hab.apply_eq_of_apply_eq (layerS_kempeMap (canonicalColoring m) 0 1)
  have hk := hab.apply_eq_of_apply_eq (f := fun v : Vertex m ↦ v.2.2) fun v ↦ by
    rw [kempeMap_canonicalColoring_zero_one]
  rw [mem_oddLine0_iff] at ha ⊢
  exact ⟨hS.symm.trans ha.1, hk.symm.trans ha.2⟩

/-- Step 1 of the five-swap witness: swap colors `(0, 1)` on `oddLine0 m`. -/
@[expose] noncomputable def oddStep1 (m : ℕ) : Coloring m := by
  classical
  exact kempeSwap (canonicalColoring m) 0 1 (by decide) (oddLine0 m) (isUnionOfCycles_oddLine0 m)

/-- Definitional unfolding of `oddStep1`. -/
lemma oddStep1_def (m : ℕ) :
    oddStep1 m = (by
      classical
      exact kempeSwap (canonicalColoring m) 0 1 (by decide) (oddLine0 m)
        (isUnionOfCycles_oddLine0 m)) := rfl

/-- Step 2 of the five-swap witness: swap colors `(0, 2)` on `plane m 0`. -/
@[expose] noncomputable def oddStep2 (m : ℕ) : Coloring m :=
  planeSwap (oddStep1 m) 0 2 (by decide) 0

/-- Definitional unfolding of `oddStep2`. -/
lemma oddStep2_def (m : ℕ) : oddStep2 m = planeSwap (oddStep1 m) 0 2 (by decide) 0 := rfl

/-- Step 3 of the five-swap witness: swap colors `(0, 1)` on `plane m 0`. -/
@[expose] noncomputable def oddStep3 (m : ℕ) : Coloring m :=
  planeSwap (oddStep2 m) 0 1 (by decide) 0

/-- Definitional unfolding of `oddStep3`. -/
lemma oddStep3_def (m : ℕ) : oddStep3 m = planeSwap (oddStep2 m) 0 1 (by decide) 0 := rfl

private lemma oddStep3_perm_of_layerS_ne_zero {m : ℕ} {v : Vertex m} (hv : layerS v ≠ 0)
    (c : Fin 3) : (oddStep3 m).perm c v = (canonicalColoring m).perm c v := by
  have hL0 : v ∉ oddLine0 m := fun h ↦ hv h.1
  rw [oddStep3_def, oddStep2_def, oddStep1_def]; classical
  fin_cases c <;> dsimp
  · simp [hv, hL0]
  · rw [planeSwap_perm_right _ (by decide), ite_eq_right hv,
      planeSwap_perm_of_ne _ (by decide) (by decide) (by decide)]; simp [hL0]
  · rw [planeSwap_perm_of_ne _ (by decide) (by decide) (by decide),
      planeSwap_perm_right _ (by decide), ite_eq_right hv,
      kempeSwap_perm_of_ne _ (by decide) (by decide) (by decide)]; rfl

private lemma kempeMap_oddStep3_of_layerS_one {m : ℕ} (h10 : (1 : ZMod m) ≠ 0)
    {v : Vertex m} (hv : layerS v = 1) :
    kempeMap (oddStep3 m) 0 1 v = (v.1 + 1, v.2.1 - 1, v.2.2) := by
  have hv0 : layerS v ≠ 0 := by rw [hv]; exact h10
  have hu1 : layerS (v.1 + 1, v.2.1 - 1, v.2.2) = 1 := by
    change (v.1 + 1) + (v.2.1 - 1) + v.2.2 = 1; rw [← hv]; simp [layerS_def]
  rw [kempeMap_apply, Equiv.Perm.inv_eq_iff_eq, oddStep3_perm_of_layerS_ne_zero hv0,
    oddStep3_perm_of_layerS_ne_zero (by rw [hu1]; exact h10), canonicalColoring_perm_zero,
    canonicalColoring_perm_one, bumpI_def, bumpJ_def]
  ext <;> simp

private lemma isUnionOfCycles_oddLine1_of_one_ne_zero {m : ℕ} (h10 : (1 : ZMod m) ≠ 0) :
    IsUnionOfCycles (kempeMap (oddStep3 m) 0 1) (oddLine1 m) := by
  let τ := kempeMap (oddStep3 m) 0 1
  have hstep : ∀ v ∈ oddLine1 m, τ v ∈ oddLine1 m := fun v hv ↦ by
    rw [mem_oddLine1_iff, kempeMap_oddStep3_of_layerS_one h10 hv.1]
    exact ⟨by change (v.1 + 1) + (v.2.1 - 1) + v.2.2 = 1; rw [← hv.1]; simp [layerS_def], hv.2⟩
  have hinv : ∀ v ∈ oddLine1 m, τ⁻¹ v ∈ oddLine1 m := fun v hv ↦ by
    have hu1 : layerS (v.1 - 1, v.2.1 + 1, v.2.2) = 1 := by
      change (v.1 - 1) + (v.2.1 + 1) + v.2.2 = 1; rw [← hv.1]; simp [layerS_def]
    rw [mem_oddLine1_iff, show τ⁻¹ v = (v.1 - 1, v.2.1 + 1, v.2.2) from
      Equiv.Perm.inv_eq_iff_eq.mpr (by rw [kempeMap_oddStep3_of_layerS_one h10 hu1]; ext <;> simp)]
    exact ⟨hu1, hv.2⟩
  intro a ha b ⟨k, hk⟩; subst hk
  induction k using Int.induction_on with
  | zero => simpa using ha
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact hstep _ ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm _ (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact hinv _ ih

/-- The affine line `oddLine1 m` is a union of cycles of `kempeMap (oddStep3 m) 0 1`. -/
theorem isUnionOfCycles_oddLine1 (m : ℕ) :
    IsUnionOfCycles (kempeMap (oddStep3 m) 0 1) (oddLine1 m) := by
  by_cases h10 : (1 : ZMod m) = 0
  · intro _ _ b _
    exact ⟨by rw [← mul_one (layerS b), h10, mul_zero], by rw [← mul_one b.2.2, h10, mul_zero]⟩
  · exact isUnionOfCycles_oddLine1_of_one_ne_zero h10

/-- Step 4 of the five-swap witness: swap colors `(0, 1)` on `oddLine1 m`. -/
@[expose] noncomputable def oddStep4 (m : ℕ) : Coloring m := by
  classical
  exact kempeSwap (oddStep3 m) 0 1 (by decide) (oddLine1 m) (isUnionOfCycles_oddLine1 m)

/-- Definitional unfolding of `oddStep4`. -/
lemma oddStep4_def (m : ℕ) :
    oddStep4 m = (by
      classical
      exact kempeSwap (oddStep3 m) 0 1 (by decide) (oddLine1 m)
        (isUnionOfCycles_oddLine1 m)) := rfl

/-- The five-swap witness coloring obtained by swapping colors `(0, 2)` on `plane m 1` after
`oddStep4 m`. -/
@[expose] noncomputable def fiveSwapColoring (m : ℕ) : Coloring m :=
  planeSwap (oddStep4 m) 0 2 (by decide) 1

/-- Definitional unfolding of `fiveSwapColoring`. -/
lemma fiveSwapColoring_def (m : ℕ) :
    fiveSwapColoring m = planeSwap (oddStep4 m) 0 2 (by decide) 1 := rfl

/-- `fiveSwapColoring m` is Kempe-reachable from `canonicalColoring m`. -/
theorem fiveSwapColoring_kempeReachable (m : ℕ) :
    KempeReachable m (canonicalColoring m) (fiveSwapColoring m) :=
  (((((Relation.ReflTransGen.refl.tail
    ⟨0, 1, by decide, oddLine0 m, isUnionOfCycles_oddLine0 m, rfl⟩).tail
    (kempeStep_planeSwap (oddStep1 m) 0 2 (by decide) 0)).tail
    (kempeStep_planeSwap (oddStep2 m) 0 1 (by decide) 0)).tail
    ⟨0, 1, by decide, oddLine1 m, isUnionOfCycles_oddLine1 m, rfl⟩).tail
    (kempeStep_planeSwap (oddStep4 m) 0 2 (by decide) 1))

/-- For `3 ≤ m`, the five explicit Kempe swaps starting from `canonicalColoring m` produce a
valid `Coloring m` equal to `fiveSwapColoring m`. -/
theorem fiveSwap_valid (m : ℕ) (hm : 3 ≤ m) :
    ∃ C₁ C₂ C₃ C₄ : Coloring m,
      KempeStep m (canonicalColoring m) C₁ ∧ KempeStep m C₁ C₂ ∧
      KempeStep m C₂ C₃ ∧ KempeStep m C₃ C₄ ∧ KempeStep m C₄ (fiveSwapColoring m) :=
  ⟨oddStep1 m, oddStep2 m, oddStep3 m, oddStep4 m,
    ⟨0, 1, by decide, oddLine0 m, isUnionOfCycles_oddLine0 m, rfl⟩,
    kempeStep_planeSwap (oddStep1 m) 0 2 (by decide) 0,
    kempeStep_planeSwap (oddStep2 m) 0 1 (by decide) 0,
    ⟨0, 1, by decide, oddLine1 m,
      isUnionOfCycles_oddLine1_of_one_ne_zero (zmod_one_ne_zero (by omega)), rfl⟩,
    kempeStep_planeSwap (oddStep4 m) 0 2 (by decide) 1⟩

end FiveSwap

/-! ### 2. Closed Form of the Odd Witness -/

section ClosedForm

/-- Closed-form permutation rule of `fiveSwapColoring`. -/
@[expose] def oddClosedPermFun (m : ℕ) (c : Fin 3) (v : Vertex m) : Vertex m :=
  match c.val with
  | 0 => if layerS v = 0 ∧ v.2.2 ≠ 0 then bumpJ v
      else if layerS v = 1 then bumpK v else bumpI v
  | 1 => if layerS v = 0 then bumpK v
      else if layerS v = 1 ∧ v.2.2 = 0 then bumpI v else bumpJ v
  | _ => if (layerS v = 0 ∨ layerS v = 1) ∧ v.2.2 = 0 then bumpJ v
      else if (layerS v = 0 ∨ layerS v = 1) ∧ v.2.2 ≠ 0 then bumpI v else bumpK v

/-- Definitional unfolding of `oddClosedPermFun`. -/
lemma oddClosedPermFun_def (m : ℕ) (c : Fin 3) (v : Vertex m) :
    oddClosedPermFun m c v =
      match c.val with
      | 0 => if layerS v = 0 ∧ v.2.2 ≠ 0 then bumpJ v
          else if layerS v = 1 then bumpK v else bumpI v
      | 1 => if layerS v = 0 then bumpK v
          else if layerS v = 1 ∧ v.2.2 = 0 then bumpI v else bumpJ v
      | _ => if (layerS v = 0 ∨ layerS v = 1) ∧ v.2.2 = 0 then bumpJ v
          else if (layerS v = 0 ∨ layerS v = 1) ∧ v.2.2 ≠ 0 then bumpI v else bumpK v := rfl

/-- Closed form of color `0` in `oddClosedPermFun`. -/
@[simp, grind =] theorem oddClosedPermFun_zero (m : ℕ) (v : Vertex m) :
    oddClosedPermFun m 0 v = if layerS v = 0 ∧ v.2.2 ≠ 0 then bumpJ v
      else if layerS v = 1 then bumpK v else bumpI v := rfl

/-- Closed form of color `1` in `oddClosedPermFun`. -/
@[simp, grind =] theorem oddClosedPermFun_one (m : ℕ) (v : Vertex m) :
    oddClosedPermFun m 1 v = if layerS v = 0 then bumpK v
      else if layerS v = 1 ∧ v.2.2 = 0 then bumpI v else bumpJ v := rfl

/-- Closed form of color `2` in `oddClosedPermFun`. -/
@[simp, grind =] theorem oddClosedPermFun_two (m : ℕ) (v : Vertex m) :
    oddClosedPermFun m 2 v = if (layerS v = 0 ∨ layerS v = 1) ∧ v.2.2 = 0 then bumpJ v
      else if (layerS v = 0 ∨ layerS v = 1) ∧ v.2.2 ≠ 0 then bumpI v else bumpK v := rfl

private lemma oddStep3_perm_layer_zero {m : ℕ} {v : Vertex m} (hS0 : layerS v = 0)
    (c : Fin 3) :
    (oddStep3 m).perm c v = match c.val with
      | 0 => if v.2.2 = 0 then bumpI v else bumpJ v
      | 1 => bumpK v
      | _ => if v.2.2 = 0 then bumpJ v else bumpI v := by
  rw [oddStep3_def, oddStep2_def, oddStep1_def]; classical
  fin_cases c <;> dsimp
  · rw [planeSwap_perm_left, ite_eq_left hS0,
      planeSwap_perm_of_ne _ (by decide) (by decide) (by decide),
      kempeSwap_perm_right _ (by decide)]
    by_cases hk : v.2.2 = 0 <;> simp [hS0, hk]
  · rw [planeSwap_perm_right _ (by decide), ite_eq_left hS0, planeSwap_perm_left,
      ite_eq_left hS0, kempeSwap_perm_of_ne _ (by decide) (by decide) (by decide),
      canonicalColoring_perm_two]; rfl
  · rw [planeSwap_perm_of_ne _ (by decide) (by decide) (by decide),
      planeSwap_perm_right _ (by decide), ite_eq_left hS0, kempeSwap_perm_left]
    by_cases hk : v.2.2 = 0 <;> simp [hS0, hk]

/-- For `3 ≤ m`, each color permutation of `fiveSwapColoring m` equals `oddClosedPermFun m`. -/
theorem fiveSwapColoring_perm_eq (m : ℕ) (hm : 3 ≤ m) (c : Fin 3) (v : Vertex m) :
    (fiveSwapColoring m).perm c v = oddClosedPermFun m c v := by
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  classical
  rw [fiveSwapColoring_def, oddStep4_def]
  by_cases hS1 : layerS v = 1
  · have hS0 : layerS v ≠ 0 := by rw [hS1]; exact h10
    fin_cases c <;> dsimp
    · rw [planeSwap_perm_left, ite_eq_left hS1,
        kempeSwap_perm_of_ne _ (by decide) (by decide) (by decide),
        oddStep3_perm_of_layerS_ne_zero hS0, canonicalColoring_perm_two]; simp [hS1, h10]
    · rw [planeSwap_perm_of_ne _ (by decide) (by decide) (by decide),
        kempeSwap_perm_right _ (by decide), oddStep3_perm_of_layerS_ne_zero hS0,
        oddStep3_perm_of_layerS_ne_zero hS0]
      by_cases hk : v.2.2 = 0 <;> simp [hS1, h10, hk]
    · rw [planeSwap_perm_right _ (by decide), ite_eq_left hS1, kempeSwap_perm_left,
        oddStep3_perm_of_layerS_ne_zero hS0, oddStep3_perm_of_layerS_ne_zero hS0]
      by_cases hk : v.2.2 = 0 <;> simp [hS1, hk]
  · have hL1 : v ∉ oddLine1 m := fun h ↦ hS1 h.1
    have hfive : (planeSwap (oddStep4 m) 0 2 (by decide) 1).perm c v = (oddStep3 m).perm c v := by
      rw [oddStep4_def]
      fin_cases c <;> dsimp
      · rw [planeSwap_perm_left, ite_eq_right hS1, kempeSwap_perm_left, ite_eq_right hL1]
      · rw [planeSwap_perm_of_ne _ (by decide) (by decide) (by decide),
          kempeSwap_perm_right _ (by decide), ite_eq_right hL1]
      · rw [planeSwap_perm_right _ (by decide), ite_eq_right hS1,
          kempeSwap_perm_of_ne _ (by decide) (by decide) (by decide)]
    rw [← oddStep4_def, hfive]
    by_cases hS0 : layerS v = 0
    · rw [oddStep3_perm_layer_zero hS0 c]
      fin_cases c <;> by_cases hk : v.2.2 = 0 <;> simp [hS0, h10.symm, hk]
    · rw [oddStep3_perm_of_layerS_ne_zero hS0 c]; fin_cases c <;> simp [hS0, hS1]

end ClosedForm

/-! ### 3. Return Maps and Affine Conjugacies to the Odometer -/

section ReturnAndConjugacy

private lemma zmod_two_add_ne_zero_and_ne_one {m t : ℕ} (hm : 3 ≤ m) (ht : t < m - 2) :
    (2 + (t : ZMod m)) ≠ 0 ∧ (2 + (t : ZMod m)) ≠ 1 := by
  have heq : (2 + (t : ZMod m)) = ((t + 2 : ℕ) : ZMod m) := by push_cast; ring
  have hval : ((t + 2 : ℕ) : ZMod m).val = t + 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have hv := congrArg ZMod.val (heq.symm.trans h)
  · rw [hval, ZMod.val_zero] at hv; omega
  · rw [hval, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma fiveSwapColoring_iterate_from_two {m : ℕ} (hm : 3 ≤ m) (c : Fin 3) {t : ℕ}
    (ht : t ≤ m - 2) {w : Vertex m} (hw : layerS w = 2) :
    ((((fiveSwapColoring m).perm c)^[t]) w) =
      match c.val with
      | 0 => (w.1 + t, w.2.1, w.2.2)
      | 1 => (w.1, w.2.1 + t, w.2.2)
      | _ => (w.1, w.2.1, w.2.2 + t) := by
  induction t with
  | zero => fin_cases c <;> simp
  | succ t ih =>
    have hlt : t < m - 2 := by omega
    have ⟨hne0, hne1⟩ := zmod_two_add_ne_zero_and_ne_one hm hlt
    have hS : layerS ((((fiveSwapColoring m).perm c)^[t]) w) = 2 + (t : ZMod m) := by
      rw [layerS_iterate _ (layerS_coloring_perm _ c) t w, hw]
    have ih' := ih (Nat.le_of_lt hlt)
    rw [Function.iterate_succ_apply', fiveSwapColoring_perm_eq _ hm]
    fin_cases c <;> dsimp at hS ih' ⊢
    · rw [ite_eq_right (fun h ↦ hne0 (hS.symm.trans h.1)),
        ite_eq_right (fun h ↦ hne1 (hS.symm.trans h)), ih', bumpI_def]
      ext <;> simp [Nat.cast_succ, add_assoc]
    · rw [ite_eq_right (fun h ↦ hne0 (hS.symm.trans h)),
        ite_eq_right (fun h ↦ hne1 (hS.symm.trans h.1)), ih', bumpJ_def]
      ext <;> simp [Nat.cast_succ, add_assoc]
    · have h01 : ¬ (layerS ((((fiveSwapColoring m).perm 2)^[t]) w) = 0 ∨
          layerS ((((fiveSwapColoring m).perm 2)^[t]) w) = 1) := by
        rintro (h | h) <;> [exact hne0 (hS.symm.trans h); exact hne1 (hS.symm.trans h)]
      rw [ite_eq_right (fun h ↦ h01 h.1), ite_eq_right (fun h ↦ h01 h.1), ih', bumpK_def]
      ext <;> simp [Nat.cast_succ, add_assoc]

private lemma zmod_sub_two_eq (m : ℕ) (hm : 2 ≤ m) : ((m - 2 : ℕ) : ZMod m) = -2 := by
  have hcast : (((m - 2 : ℕ) : ZMod m) + 2) = 0 := by
    norm_cast; rw [Nat.sub_add_cancel hm, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left hcast

private lemma fiveSwapColoring_returnMap_two_step {m : ℕ} (hm : 3 ≤ m) (c : Fin 3)
    (i k : ZMod m) :
    returnMap ((fiveSwapColoring m).perm c) (layerS_coloring_perm _ c) (i, k) =
      let v₂ := (fiveSwapColoring m).perm c ((fiveSwapColoring m).perm c (p0Param m (i, k)).1)
      match c.val with
      | 0 => (v₂.1 - 2, v₂.2.2)
      | 1 => (v₂.1, v₂.2.2)
      | _ => (v₂.1, v₂.2.2 - 2) := by
  have hv₁S : layerS ((fiveSwapColoring m).perm c (p0Param m (i, k)).1) = 1 := by
    rw [layerS_coloring_perm, (p0Param m (i, k)).2, zero_add]
  have hv₂S : layerS ((fiveSwapColoring m).perm c
      ((fiveSwapColoring m).perm c (p0Param m (i, k)).1)) = 2 := by
    rw [layerS_coloring_perm, hv₁S]; ring
  have hiter : (((fiveSwapColoring m).perm c)^[m]) (p0Param m (i, k)).1 =
      (((fiveSwapColoring m).perm c)^[m - 2])
        ((fiveSwapColoring m).perm c ((fiveSwapColoring m).perm c (p0Param m (i, k)).1)) := by
    have hm_eq : m = (m - 2) + 2 := by omega
    calc (((fiveSwapColoring m).perm c)^[m]) (p0Param m (i, k)).1
      _ = (((fiveSwapColoring m).perm c)^[(m - 2) + 2]) (p0Param m (i, k)).1 := by rw [← hm_eq]
      _ = _ := by
        rw [Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_one]
  rw [returnMap_eq, hiter, fiveSwapColoring_iterate_from_two hm c le_rfl hv₂S,
    zmod_sub_two_eq m (by omega)]
  fin_cases c <;> simp only [sub_eq_add_neg]

/-- Return-map formula for color `0` of `fiveSwapColoring m` when `3 ≤ m`. -/
theorem fiveSwapColoring_returnMap_zero (m : ℕ) (hm : 3 ≤ m) (i k : ZMod m) :
    returnMap ((fiveSwapColoring m).perm 0) (layerS_coloring_perm _ 0) (i, k) =
      (i - 2 + if k = 0 then 1 else 0, k + 1) := by
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  rw [fiveSwapColoring_returnMap_two_step hm 0 i k]
  let v₀ : Vertex m := (p0Param m (i, k)).1
  have hv₀S : layerS v₀ = 0 := (p0Param m (i, k)).2
  have hv₁ : (fiveSwapColoring m).perm 0 v₀ = if k = 0 then bumpI v₀ else bumpJ v₀ := by
    rw [fiveSwapColoring_perm_eq _ hm, oddClosedPermFun_zero, hv₀S]
    by_cases hk : k = 0 <;> simp [hk, v₀, h10.symm]
  have hv₂ : (fiveSwapColoring m).perm 0 ((fiveSwapColoring m).perm 0 v₀) =
      bumpK ((fiveSwapColoring m).perm 0 v₀) := by
    rw [fiveSwapColoring_perm_eq _ hm, oddClosedPermFun_zero,
      show layerS ((fiveSwapColoring m).perm 0 v₀) = 1 by simp [hv₀S]]; simp [h10]
  dsimp only; rw [hv₂, hv₁]
  by_cases hk : k = 0 <;> simp [hk, v₀, bumpI_def, bumpJ_def, bumpK_def]; ring

/-- Return-map formula for color `1` of `fiveSwapColoring m` when `3 ≤ m`. -/
theorem fiveSwapColoring_returnMap_one (m : ℕ) (hm : 3 ≤ m) (i k : ZMod m) :
    returnMap ((fiveSwapColoring m).perm 1) (layerS_coloring_perm _ 1) (i, k) =
      (i + if k = -1 then 1 else 0, k + 1) := by
  have h10 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  rw [fiveSwapColoring_returnMap_two_step hm 1 i k]
  let v₀ : Vertex m := (p0Param m (i, k)).1
  have hv₀S : layerS v₀ = 0 := (p0Param m (i, k)).2
  have hv₁ : (fiveSwapColoring m).perm 1 v₀ = bumpK v₀ := by
    rw [fiveSwapColoring_perm_eq _ hm, oddClosedPermFun_one, hv₀S]; simp
  have hiff : k + 1 = 0 ↔ k = -1 := add_eq_zero_iff_eq_neg
  dsimp only; rw [hv₁, fiveSwapColoring_perm_eq _ hm, oddClosedPermFun_one,
    show layerS (bumpK v₀) = 1 by simp [hv₀S]]
  by_cases hk : k = -1 <;> simp [h10, hk, hiff, v₀, bumpI_def, bumpJ_def, bumpK_def]

/-- Return-map formula for color `2` of `fiveSwapColoring m` when `3 ≤ m`. -/
theorem fiveSwapColoring_returnMap_two (m : ℕ) (hm : 3 ≤ m) (i k : ZMod m) :
    returnMap ((fiveSwapColoring m).perm 2) (layerS_coloring_perm _ 2) (i, k) =
      (i + 2 - if k = 0 then 2 else 0, k - 2) := by
  rw [fiveSwapColoring_returnMap_two_step hm 2 i k]
  let v₀ : Vertex m := (p0Param m (i, k)).1
  have hv₀S : layerS v₀ = 0 := (p0Param m (i, k)).2
  have hv₁ : (fiveSwapColoring m).perm 2 v₀ = if k = 0 then bumpJ v₀ else bumpI v₀ := by
    rw [fiveSwapColoring_perm_eq _ hm, oddClosedPermFun_two, hv₀S]
    by_cases hk : k = 0 <;> simp [hk, v₀]
  have hk1 : ((fiveSwapColoring m).perm 2 v₀).2.2 = k := by
    rw [hv₁]; by_cases hk : k = 0 <;> simp [hk, v₀, bumpI_def, bumpJ_def]
  dsimp only; rw [fiveSwapColoring_perm_eq _ hm, oddClosedPermFun_two,
    show layerS ((fiveSwapColoring m).perm 2 v₀) = 1 by simp [hv₀S], hk1, hv₁]
  by_cases hk : k = 0 <;> simp [hk, v₀, bumpI_def, bumpJ_def, sub_eq_add_neg, add_assoc]
  ring

/-- Explicit affine equivalence $\psi_0(i, k) = (k, i + 2k)$ conjugating the color-0 return map to
`odometer m`. -/
@[expose] def oddConj0 (m : ℕ) : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun z := (z.2, z.1 + 2 * z.2)
  invFun w := (w.2 - 2 * w.1, w.1)
  left_inv z := by ext <;> simp
  right_inv w := by ext <;> simp

/-- Definitional unfolding of `oddConj0`. -/
lemma oddConj0_def (m : ℕ) :
    (oddConj0 m : (ZMod m × ZMod m) → (ZMod m × ZMod m)) = fun z ↦ (z.2, z.1 + 2 * z.2) := rfl

/-- Evaluation of `oddConj0`. -/
@[simp, grind =] theorem oddConj0_apply (m : ℕ) (z : ZMod m × ZMod m) :
    oddConj0 m z = (z.2, z.1 + 2 * z.2) := rfl

/-- Inverse evaluation of `oddConj0`. -/
@[simp, grind =] theorem oddConj0_symm_apply (m : ℕ) (w : ZMod m × ZMod m) :
    (oddConj0 m).symm w = (w.2 - 2 * w.1, w.1) := rfl

/-- Semiconjugacy between the color-0 return map of `fiveSwapColoring m` and `odometer m`. -/
theorem oddConj0_semiconj (m : ℕ) (hm : 3 ≤ m) (z : ZMod m × ZMod m) :
    oddConj0 m (returnMap ((fiveSwapColoring m).perm 0) (layerS_coloring_perm _ 0) z) =
      odometer m (oddConj0 m z) := by
  rcases z with ⟨i, k⟩
  rw [fiveSwapColoring_returnMap_zero m hm i k]; ext <;> simp [odometer_def]; ring

/-- Explicit affine equivalence $\psi_1(i, k) = (k + 1, i)$ conjugating the color-1 return map to
`odometer m`. -/
@[expose] def oddConj1 (m : ℕ) : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun z := (z.2 + 1, z.1)
  invFun w := (w.2, w.1 - 1)
  left_inv z := by ext <;> simp
  right_inv w := by ext <;> simp

/-- Definitional unfolding of `oddConj1`. -/
lemma oddConj1_def (m : ℕ) :
    (oddConj1 m : (ZMod m × ZMod m) → (ZMod m × ZMod m)) = fun z ↦ (z.2 + 1, z.1) := rfl

/-- Evaluation of `oddConj1`. -/
@[simp, grind =] theorem oddConj1_apply (m : ℕ) (z : ZMod m × ZMod m) :
    oddConj1 m z = (z.2 + 1, z.1) := rfl

/-- Inverse evaluation of `oddConj1`. -/
@[simp, grind =] theorem oddConj1_symm_apply (m : ℕ) (w : ZMod m × ZMod m) :
    (oddConj1 m).symm w = (w.2, w.1 - 1) := rfl

/-- Semiconjugacy between the color-1 return map of `fiveSwapColoring m` and `odometer m`. -/
theorem oddConj1_semiconj (m : ℕ) (hm : 3 ≤ m) (z : ZMod m × ZMod m) :
    oddConj1 m (returnMap ((fiveSwapColoring m).perm 1) (layerS_coloring_perm _ 1) z) =
      odometer m (oddConj1 m z) := by
  rcases z with ⟨i, k⟩
  rw [fiveSwapColoring_returnMap_one m hm i k]
  by_cases hk : k = -1 <;>
    simp [hk, mt (add_eq_zero_iff_eq_neg (a := k) (b := 1)).mp, odometer_def]

private lemma isUnit_neg_two_of_odd {m : ℕ} (hm_odd : Odd m) : IsUnit (-2 : ZMod m) := by
  simpa using ((ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm_odd)).neg

/-- Explicit affine equivalence $\psi_2(i, k) = (\lambda k, \lambda(i + k))$ with
$\lambda = (-2)^{-1} \in \mathbb{Z}_m$ conjugating the color-2 return map to `odometer m` when
`Odd m`. -/
@[expose] noncomputable def oddConj2 (m : ℕ) (hm_odd : Odd m) :
    (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun z := (Ring.inverse (-2 : ZMod m) * z.2, Ring.inverse (-2 : ZMod m) * (z.1 + z.2))
  invFun w := ((-2 : ZMod m) * (w.2 - w.1), (-2 : ZMod m) * w.1)
  left_inv z := by
    have hm := Ring.mul_inverse_cancel (-2 : ZMod m) (isUnit_neg_two_of_odd hm_odd)
    ext <;> dsimp only
    · rw [show (-2 : ZMod m) * (Ring.inverse (-2 : ZMod m) * (z.1 + z.2) -
          Ring.inverse (-2 : ZMod m) * z.2) =
          ((-2 : ZMod m) * Ring.inverse (-2 : ZMod m)) * z.1 by ring, hm, one_mul]
    · rw [← mul_assoc, hm, one_mul]
  right_inv w := by
    have hm := Ring.inverse_mul_cancel (-2 : ZMod m) (isUnit_neg_two_of_odd hm_odd)
    ext <;> dsimp only
    · rw [← mul_assoc, hm, one_mul]
    · rw [show Ring.inverse (-2 : ZMod m) * ((-2 : ZMod m) * (w.2 - w.1) + (-2 : ZMod m) * w.1) =
          (Ring.inverse (-2 : ZMod m) * (-2 : ZMod m)) * w.2 by ring, hm, one_mul]

/-- Definitional unfolding of `oddConj2`. -/
lemma oddConj2_def (m : ℕ) (hm_odd : Odd m) :
    (oddConj2 m hm_odd : (ZMod m × ZMod m) → (ZMod m × ZMod m)) =
      fun z ↦ (Ring.inverse (-2 : ZMod m) * z.2, Ring.inverse (-2 : ZMod m) * (z.1 + z.2)) := rfl

/-- Evaluation of `oddConj2`. -/
@[simp, grind =] theorem oddConj2_apply (m : ℕ) (hm_odd : Odd m) (z : ZMod m × ZMod m) :
    oddConj2 m hm_odd z =
      (Ring.inverse (-2 : ZMod m) * z.2, Ring.inverse (-2 : ZMod m) * (z.1 + z.2)) := rfl

/-- Inverse evaluation of `oddConj2`. -/
@[simp, grind =] theorem oddConj2_symm_apply (m : ℕ) (hm_odd : Odd m) (w : ZMod m × ZMod m) :
    (oddConj2 m hm_odd).symm w = ((-2 : ZMod m) * (w.2 - w.1), (-2 : ZMod m) * w.1) := rfl

/-- Semiconjugacy between the color-2 return map of `fiveSwapColoring m` and `odometer m` for
`3 ≤ m` and `Odd m`. -/
theorem oddConj2_semiconj (m : ℕ) (hm : 3 ≤ m) (hm_odd : Odd m) (z : ZMod m × ZMod m) :
    oddConj2 m hm_odd (returnMap ((fiveSwapColoring m).perm 2) (layerS_coloring_perm _ 2) z) =
      odometer m (oddConj2 m hm_odd z) := by
  rcases z with ⟨i, k⟩; rw [fiveSwapColoring_returnMap_two m hm i k]
  have hmul := Ring.inverse_mul_cancel (-2 : ZMod m) (isUnit_neg_two_of_odd hm_odd)
  have hmul' := Ring.mul_inverse_cancel (-2 : ZMod m) (isUnit_neg_two_of_odd hm_odd)
  have hzero : Ring.inverse (-2 : ZMod m) * k = 0 ↔ k = 0 :=
    ⟨fun h ↦ by rw [← one_mul k, ← hmul', mul_assoc, h, mul_zero], fun h ↦ by simp [h]⟩
  ext <;> simp only [oddConj2_apply, odometer_fst, odometer_snd]
  · rw [show Ring.inverse (-2 : ZMod m) * (k - 2) =
        Ring.inverse (-2 : ZMod m) * k + Ring.inverse (-2 : ZMod m) * (-2 : ZMod m) by ring, hmul]
  · by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left (hzero.mpr hk), hk,
        show Ring.inverse (-2 : ZMod m) * (i + 2 - 2 + (0 - 2)) =
          Ring.inverse (-2 : ZMod m) * (i + 0) +
            Ring.inverse (-2 : ZMod m) * (-2 : ZMod m) by ring, hmul]
    · rw [ite_eq_right hk, ite_eq_right (mt hzero.mp hk)]; ring

end ReturnAndConjugacy

/-! ### 4. Odd Case Hamilton Decomposition -/

section OddHamilton

private lemma isHamilton_of_conj_odometer {m : ℕ} (hm : 1 ≤ m) (C : Coloring m) (c : Fin 3)
    (ψ : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m))
    (hψ : ∀ z, ψ (returnMap (C.perm c) (layerS_coloring_perm C c) z) = odometer m (ψ z)) :
    C.IsHamilton c := by
  have : NeZero m := ⟨by omega⟩
  rw [returnMap_isSingleCycle_iff, show returnMap (C.perm c) (layerS_coloring_perm C c) =
    ψ.symm ∘ odometer m ∘ ψ from funext fun z ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← hψ z, ψ.symm_apply_apply]]
  exact (isSingleCycle_conj_iff ψ.symm (odometer m)).mpr (odometer_isSingleCycle hm)

/-- Color `0` of `fiveSwapColoring m` is a single Hamilton cycle for every `3 ≤ m`. -/
theorem fiveSwapColoring_isHamilton_zero (m : ℕ) (hm : 3 ≤ m) :
    (fiveSwapColoring m).IsHamilton 0 :=
  isHamilton_of_conj_odometer (by omega) _ 0 (oddConj0 m) (oddConj0_semiconj m hm)

/-- Color `1` of `fiveSwapColoring m` is a single Hamilton cycle for every `3 ≤ m`. -/
theorem fiveSwapColoring_isHamilton_one (m : ℕ) (hm : 3 ≤ m) :
    (fiveSwapColoring m).IsHamilton 1 :=
  isHamilton_of_conj_odometer (by omega) _ 1 (oddConj1 m) (oddConj1_semiconj m hm)

/-- Color `2` of `fiveSwapColoring m` is a single Hamilton cycle when `3 ≤ m` and `Odd m`. -/
theorem fiveSwapColoring_isHamilton_two (m : ℕ) (hm : 3 ≤ m) (hm_odd : Odd m) :
    (fiveSwapColoring m).IsHamilton 2 :=
  isHamilton_of_conj_odometer (by omega) _ 2 (oddConj2 m hm_odd) (oddConj2_semiconj m hm hm_odd)

/-- For odd `m ≥ 3`, `fiveSwapColoring m` is a Hamilton decomposition. -/
theorem fiveSwapColoring_isHamiltonDecomp (m : ℕ) (hm : 3 ≤ m) (hm_odd : Odd m) :
    (fiveSwapColoring m).IsHamiltonDecomp := fun c ↦ by
  fin_cases c
  · exact fiveSwapColoring_isHamilton_zero m hm
  · exact fiveSwapColoring_isHamilton_one m hm
  · exact fiveSwapColoring_isHamilton_two m hm hm_odd

/-- For odd `m ≥ 3`, `d3Torus m` admits a directed Hamilton decomposition. -/
theorem odd_hasDirectedHamiltonDecomp (m : ℕ) [NeZero m] (hm : 3 ≤ m) (hm_odd : Odd m) :
    HasDirectedHamiltonDecomp (d3Torus m) :=
  (fiveSwapColoring m).hasDirectedHamiltonDecomp (by omega)
    (fiveSwapColoring_isHamiltonDecomp m hm hm_odd)

end OddHamilton

/-! ### 5. Failure of Color 2 for Even `m` -/

section EvenShatter

private lemma even_color2_step_iterate {m : ℕ} [NeZero m] (hm : 3 ≤ m) (r : ℕ) (i k : ZMod m)
    (hk : ∀ s < r, k - 2 * (s : ZMod m) ≠ 0) :
    ((returnPerm (fiveSwapColoring m) 2)^[r]) (i, k) =
      (i + 2 * (r : ZMod m), k - 2 * (r : ZMod m)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih fun s hs ↦ hk s (Nat.lt_succ_of_lt hs),
      returnPerm_apply, fiveSwapColoring_returnMap_two m hm,
      ite_eq_right (hk r (Nat.lt_succ_self r))]
    ext <;> simp [Nat.cast_succ] <;> ring

private lemma two_mul_half_of_parity_zero {m : ℕ} [NeZero m] (hdvd : 2 ∣ m) {x : ZMod m}
    (hx : ZMod.castHom hdvd (ZMod 2) x = 0) :
    2 * ((x.val / 2 : ℕ) : ZMod m) = x := by
  have hcast : ZMod.castHom hdvd (ZMod 2) x = (x.val : ZMod 2) := by
    rw [← map_natCast (ZMod.castHom hdvd (ZMod 2)) x.val, ZMod.natCast_zmod_val]
  have h2dvd : 2 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2).mp (hcast ▸ hx)
  calc 2 * ((x.val / 2 : ℕ) : ZMod m) = ((2 * (x.val / 2) : ℕ) : ZMod m) := by push_cast; ring
    _ = x := by rw [Nat.mul_div_cancel' h2dvd, ZMod.natCast_zmod_val]

private lemma even_color2_sameCycle_zero {m : ℕ} [NeZero m] (hm : 4 ≤ m) (hdvd : 2 ∣ m)
    {i' : ZMod m} (hi' : ZMod.castHom hdvd (ZMod 2) i' = 0) :
    (returnPerm (fiveSwapColoring m) 2).SameCycle (i', 0) (0, 0) := by
  let σ := returnPerm (fiveSwapColoring m) 2; let h := m / 2
  have h2h : 2 * h = m := Nat.mul_div_cancel' hdvd
  have hstep_h : ∀ x : ZMod m, (σ^[h]) (x, 0) = (x - 2, 0) := fun x ↦ by
    rw [show h = (h - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one,
      returnPerm_apply, fiveSwapColoring_returnMap_two m (by omega), ite_eq_left rfl,
      add_sub_cancel_right, zero_sub, even_color2_step_iterate (by omega) (h - 1) x (-2)]
    · have h0 : 2 * ((h - 1 : ℕ) : ZMod m) + 2 = 0 := by
        norm_cast; rw [show 2 * (h - 1) + 2 = m by omega, ZMod.natCast_self]
      rw [eq_neg_of_add_eq_zero_left h0]; ext <;> ring
    · intro s hs hzero
      have hEq : ((2 * (s + 1) : ℕ) : ZMod m) = 0 := by
        rwa [show (-2 : ZMod m) - 2 * (s : ZMod m) = -((2 * (s + 1) : ℕ) : ZMod m) by
          push_cast; ring, neg_eq_zero] at hzero
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (2 * (s + 1)) m).mp hEq)
      omega
  have hiter_n : ∀ n : ℕ, ∀ x : ZMod m, (σ^[n * h]) (x, 0) = (x - 2 * (n : ZMod m), 0) :=
    fun n ↦ Nat.rec (fun _ ↦ by simp) (fun n ih x ↦ by
      rw [Nat.succ_mul, Function.iterate_add_apply, hstep_h, ih, Nat.cast_succ]; ext <;> ring) n
  refine ⟨(((i'.val / 2) * h : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow, hiter_n (i'.val / 2) i',
    two_mul_half_of_parity_zero hdvd hi', sub_self]

private lemma even_color2_sameCycle_one {m : ℕ} [NeZero m] (hm : 4 ≤ m) (hdvd : 2 ∣ m)
    {i' : ZMod m} (hi' : ZMod.castHom hdvd (ZMod 2) i' = 1) :
    (returnPerm (fiveSwapColoring m) 2).SameCycle (i', 0) (1, 0) := by
  let σ := returnPerm (fiveSwapColoring m) 2
  have h0 := even_color2_sameCycle_zero hm hdvd (i' := i' - 1) (by simp [map_sub, map_one, hi'])
  have hstep_comm : ∀ n : ℕ,
      (σ^[n]) (i', 0) = (((σ^[n]) (i' - 1, 0)).1 + 1, ((σ^[n]) (i' - 1, 0)).2) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, returnPerm_apply,
        returnPerm_apply, fiveSwapColoring_returnMap_two m (by omega),
        fiveSwapColoring_returnMap_two m (by omega)]
      exact Prod.ext (by ring) rfl
  obtain ⟨n, hn⟩ := h0.exists_nat_pow_eq
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow, hstep_comm n,
    show (σ^[n]) (i' - 1, 0) = (0, 0) from hn, zero_add]

/-- For even `m ≥ 4`, color `2` of `fiveSwapColoring m` decomposes into `m + 2` directed cycles. -/
theorem fiveSwapColoring_orbitCount_two_even (m : ℕ) (hm : 4 ≤ m) (heven : Even m) :
    TauCeti.orbitCount ((fiveSwapColoring m).perm 2) = m + 2 := by
  have : NeZero m := ⟨by omega⟩
  rw [return_orbitCount_eq (fiveSwapColoring m) 2]
  let σ := returnPerm (fiveSwapColoring m) 2
  have hdvd : 2 ∣ m := even_iff_two_dvd.mp heven
  let π : ZMod m →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
  have h2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hπ2 : π 2 = 0 := by rw [← Nat.cast_ofNat (R := ZMod m), map_natCast]; decide
  let toFun_rep : ZMod m × ZMod m → ZMod m ⊕ Bool :=
    fun z ↦ if π z.2 = 1 then Sum.inl (z.1 + z.2) else Sum.inr (decide (π z.1 = 1))
  have hwd : ∀ x y : ZMod m × ZMod m, σ.SameCycle x y → toFun_rep x = toFun_rep y :=
    fun _ _ hxy ↦ hxy.apply_eq_of_apply_eq fun ⟨i, k⟩ ↦ by
      simp only [σ, returnPerm_apply, fiveSwapColoring_returnMap_two m (by omega), toFun_rep]
      rw [show π (k - 2) = π k by simp [map_sub, hπ2]]
      by_cases hk : π k = 1
      · have hk0 : k ≠ 0 := fun h ↦ by
          rw [h, map_zero] at hk; exact (by decide : (0 : ZMod 2) ≠ 1) hk
        simp only [hk, ↓reduceIte, ite_eq_right hk0, sub_zero, Sum.inl.injEq]; ring
      · have hpi : π (i + 2 - if k = 0 then 2 else 0) = π i := by
          by_cases hk0 : k = 0 <;> simp [hk0, map_add, hπ2]
        simp [hk, hpi]
  let heq : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ ZMod m ⊕ Bool :=
    { toFun := Quotient.lift toFun_rep hwd
      invFun := Sum.elim (fun u ↦ Quotient.mk _ (u - 1, 1))
        (fun b ↦ Quotient.mk _ (if b then 1 else 0, 0))
      left_inv := fun q ↦ Quotient.inductionOn q fun ⟨i, k⟩ ↦ by
        simp only [Quotient.lift_mk, toFun_rep]
        by_cases hk : π k = 1
        · simp only [hk, ↓reduceIte, Sum.elim_inl]; apply Quotient.sound
          have hk1 : π (k - 1) = 0 := by rw [map_sub, map_one, hk, sub_self]
          have hiter := even_color2_step_iterate (by omega) ((k - 1).val / 2) i k fun s _ h0 ↦ by
            have hp := congrArg π h0
            simp only [map_sub, map_mul, map_zero, hk, hπ2, zero_mul, sub_zero] at hp
            exact (by decide : (1 : ZMod 2) ≠ 0) hp
          rw [two_mul_half_of_parity_zero hdvd hk1] at hiter
          exact Equiv.Perm.SameCycle.symm ⟨(((k - 1).val / 2 : ℕ) : ℤ), by
            rw [zpow_natCast, Equiv.Perm.coe_pow, hiter]; ext <;> ring⟩
        · have hk0 : π k = 0 := (h2 (π k)).resolve_right hk
          have hiter : (σ^[k.val / 2]) (i, k) = (i + k, 0) := by
            have h1 := even_color2_step_iterate (by omega) (k.val / 2) i k fun s hs h0 ↦ by
              have hEq : ((2 * s : ℕ) : ZMod m) = k :=
                (sub_eq_zero.mp (by simpa [Nat.cast_mul, Nat.cast_ofNat] using h0)).symm
              have hv := congrArg ZMod.val hEq
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt k; omega)] at hv
              omega
            rwa [two_mul_half_of_parity_zero hdvd hk0, sub_self] at h1
          have hto0 : σ.SameCycle (i, k) (i + k, 0) :=
            ⟨((k.val / 2 : ℕ) : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow, hiter]⟩
          have hpik : π (i + k) = π i := by simp [map_add, hk0]
          simp only [hk, ↓reduceIte, Sum.elim_inr]; apply Quotient.sound
          rcases h2 (π i) with hi0 | hi1
          · simp only [hi0, (by decide : (0 : ZMod 2) ≠ 1), decide_false, Bool.false_eq_true,
              ↓reduceIte]
            exact (hto0.trans (even_color2_sameCycle_zero hm hdvd (hpik.trans hi0))).symm
          · simp only [hi1, decide_true, ↓reduceIte]
            exact (hto0.trans (even_color2_sameCycle_one hm hdvd (hpik.trans hi1))).symm
      right_inv := by rintro (u | ⟨_ | _⟩) <;> simp [toFun_rep, map_one, map_zero] }
  rw [TauCeti.orbitCount_def, Nat.card_congr heq, Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card, Fintype.card_bool]

/-- For even `m ≥ 4`, color `2` of `fiveSwapColoring m` is not a single Hamilton cycle. -/
theorem fiveSwapColoring_not_isHamilton_two_even (m : ℕ) (hm : 4 ≤ m) (heven : Even m) :
    ¬ (fiveSwapColoring m).IsHamilton 2 := by
  intro h2
  have := orbitCount_eq_one_of_isSingleCycle_perm ((fiveSwapColoring m).perm 2) h2
  have := fiveSwapColoring_orbitCount_two_even m hm heven
  omega

/-- For even `m ≥ 4`, colors `0` and `1` of `fiveSwapColoring m` are Hamilton, while color `2`
decomposes into `m + 2` directed cycles (and is not Hamilton). -/
theorem even_shatter (m : ℕ) (hm : 4 ≤ m) (heven : Even m) :
    (fiveSwapColoring m).IsHamilton 0 ∧ (fiveSwapColoring m).IsHamilton 1 ∧
    TauCeti.orbitCount ((fiveSwapColoring m).perm 2) = m + 2 ∧
    ¬ (fiveSwapColoring m).IsHamilton 2 :=
  ⟨fiveSwapColoring_isHamilton_zero m (by omega), fiveSwapColoring_isHamilton_one m (by omega),
   fiveSwapColoring_orbitCount_two_even m hm heven,
   fiveSwapColoring_not_isHamilton_two_even m hm heven⟩

end EvenShatter

end Papers.arxiv_2603_24708
