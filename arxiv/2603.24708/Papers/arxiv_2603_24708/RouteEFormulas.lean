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

public import Papers.arxiv_2603_24708.RouteEDefs
public import Papers.arxiv_2603_24708.RouteEMaps

/-!
# Derivation of the Route E Return-Map Formulas

Formalizes Appendix B (`\label{app:routeE-derivation}`, Proposition
`\label{prop:routeE-return-formulas}`) of SangHyun Park, *"Hamilton decompositions of the directed
3-torus: a return-map and odometer view"* (`arXiv:2603.24708`), under standard Lean axioms.

Starting from the three-step transducer reduction (`routeE_transducer`), we evaluate the low-layer
direction words and derive the closed-form return maps on $P_0$ for `routeEPrimaryDir m` (for all
`6 ≤ m`), `routeEDir m` (Case I `m % 6 ≠ 4`, Case II `m % 6 = 4`, uniform `R₂`, and the combined
even-`m` theorem `routeE_return_formulas`), and `routeEBoundaryNoGoDir m`.

## Main declarations

- `Papers.arxiv_2603_24708.routeEPrimary_returnMap_zero`, `routeEPrimary_returnMap_one`,
  `routeEPrimary_returnMap_two`
- `Papers.arxiv_2603_24708.routeEDir_returnMap_zero_caseI`, `routeEDir_returnMap_one_caseI`,
  `routeEDir_returnMap_zero_caseII`, `routeEDir_returnMap_one_caseII`, `routeEDir_returnMap_two`,
  `routeE_return_formulas`
- `Papers.arxiv_2603_24708.routeEBoundaryNoGo_returnMap_zero_of_notMem_add`,
  `routeEBoundaryNoGo_returnMap_zero_of_mem_add`,
  `routeEBoundaryNoGo_returnMap_one_of_notMem_add`,
  `routeEBoundaryNoGo_returnMap_one_of_mem_add`, `routeEBoundaryNoGo_returnMap_two`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Proposition `\label{prop:routeE-return-formulas}`:
    `routeE_return_formulas` and per-color/variant return-map evaluation theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Arithmetic and Low-Layer Transducer Helpers -/

private lemma nz6 {m : ℕ} (hm : 6 ≤ m) : NeZero m := ⟨by omega⟩
private lemma v0 {m : ℕ} : (0 : ZMod m).val = 0 := ZMod.val_zero
private lemma v1 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m).val = 1 := zmod_val_one (by omega)
private lemma v2 {m : ℕ} (hm : 6 ≤ m) : (2 : ZMod m).val = 2 := zmod_val_two (by omega)
private lemma vN1 {m : ℕ} (hm : 6 ≤ m) : (-1 : ZMod m).val = m - 1 := zmod_val_neg_one (by omega)
private lemma vN2 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m).val = m - 2 := zmod_val_neg_two (by omega)
private lemma zne {m : ℕ} {a b : ZMod m} (h : a.val ≠ b.val) : a ≠ b :=
  fun e ↦ h (congrArg ZMod.val e)
private lemma z01 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ 1 := zne (by rw [v0, v1 hm]; omega)
private lemma z02 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ 2 := zne (by rw [v0, v2 hm]; omega)
private lemma z0n1 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ -1 := zne (by rw [v0, vN1 hm]; omega)
private lemma z0n2 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ -2 := zne (by rw [v0, vN2 hm]; omega)
private lemma z12 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ 2 := zne (by rw [v1 hm, v2 hm]; omega)
private lemma z1n1 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ -1 := zne (by rw [v1 hm, vN1 hm]; omega)
private lemma z1n2 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ -2 := zne (by rw [v1 hm, vN2 hm]; omega)
private lemma z2n1 {m : ℕ} (hm : 6 ≤ m) : (2 : ZMod m) ≠ -1 := zne (by rw [v2 hm, vN1 hm]; omega)
private lemma z2n2 {m : ℕ} (hm : 6 ≤ m) : (2 : ZMod m) ≠ -2 := zne (by rw [v2 hm, vN2 hm]; omega)
private lemma zn1n2 {m : ℕ} (hm : 6 ≤ m) : (-1 : ZMod m) ≠ -2 := zne (by rw [vN1 hm, vN2 hm]; omega)
private lemma ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h
private lemma ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp
private lemma ze0 {m : ℕ} (x y : ZMod m) (h : x = -y) : (x = 0) ↔ (y = 0) := by rw [h, neg_eq_zero]
private lemma ze1 {m : ℕ} (x y c : ZMod m) (h : x = c - y) : (x = 0) ↔ (y = c) := by
  rw [h, sub_eq_zero, eq_comm]
private lemma wc_ext {m : ℕ} {x₁ y₁ x₂ y₂ : ZMod m}
    (hx : x₁ = x₂ := by
      simp only [wordCount_mk, Fin.reduceEq, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring)
    (hy : y₁ = y₂ := by
      simp only [wordCount_mk, Fin.reduceEq, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring) : (x₁, y₁) = (x₂, y₂) := Prod.ext hx hy
private lemma word_fst {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) (i k : ZMod m) :
    (routeEWord δ c i k).1 = δ.dir c (p0Param m (i, k)).1 := by rw [routeEWord_def]
private lemma pri_off {m : ℕ} (c : Fin 3) (v : Vertex m) (hv : layerS v ≠ 0) :
    (routeEPrimaryDir m).dir c v = (routeEDir m).dir c v :=
  routeEPrimaryDir_eq_routeEDir_of_layerS_ne_zero c hv
private lemma pri_dir {m : ℕ} (c : Fin 3) (i k : ZMod m) :
    (routeEPrimaryDir m).dir c (p0Param m (i, k)).1 =
      routeELayer0CaseI m (p0Param m (i, k)).1 c :=
  routeEPrimaryDir_dir_layerZero (p0Param m (i, k)).2 c
private lemma bng_off {m : ℕ} (c : Fin 3) (v : Vertex m) (hv : layerS v ≠ 0) :
    (routeEBoundaryNoGoDir m).dir c v = (routeEDir m).dir c v :=
  routeEBoundaryNoGoDir_eq_routeEDir_of_layerS_ne_zero c hv

/-- Two direction assignments agreeing with `routeEDir m` off `P₀` and assigning the same color-`c`
direction at `(p0Param m (i, k)).1` have identical three-step word and return-map value at
`(i, k)`. -/
theorem routeE_returnMap_eq_of_dir_eq {m : ℕ} (hm : 6 ≤ m) (δ₁ δ₂ : DirectionAssignment m)
    (hδ₁ : ∀ c v, layerS v ≠ 0 → δ₁.dir c v = (routeEDir m).dir c v)
    (hδ₂ : ∀ c v, layerS v ≠ 0 → δ₂.dir c v = (routeEDir m).dir c v) (c : Fin 3) (i k : ZMod m)
    (h0 : δ₁.dir c (p0Param m (i, k)).1 = δ₂.dir c (p0Param m (i, k)).1) :
    routeEWord δ₁ c i k = routeEWord δ₂ c i k ∧
      returnMap (δ₁.colorMap c) (layerS_colorMap δ₁ c) (i, k) =
        returnMap (δ₂.colorMap c) (layerS_colorMap δ₂ c) (i, k) := by
  rcases routeE_transducer hm δ₁ hδ₁ i k with ⟨r10, r11, r12, ⟨w11a, w11b⟩, w10b, w12b, w10c, w12c⟩
  rcases routeE_transducer hm δ₂ hδ₂ i k with ⟨r20, r21, r22, ⟨w21a, w21b⟩, w20b, w22b, w20c, w22c⟩
  have ha : (routeEWord δ₁ c i k).1 = (routeEWord δ₂ c i k).1 := by rw [word_fst, word_fst, h0]
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · have hb : (routeEWord δ₁ 0 i k).2.1 = (routeEWord δ₂ 0 i k).2.1 := by rw [w10b, w20b, ha]
    have hw := Prod.ext ha (Prod.ext hb (by rw [w10c, w20c, ha, hb]))
    exact ⟨hw, by rw [r10, r20, hw]⟩
  · have hw := Prod.ext ha (Prod.ext (w11a.trans w21a.symm) (w11b.trans w21b.symm))
    exact ⟨hw, by rw [r11, r21, hw]⟩
  · have hb : (routeEWord δ₁ 2 i k).2.1 = (routeEWord δ₂ 2 i k).2.1 := by rw [w12b, w22b, ha]
    have hw := Prod.ext ha (Prod.ext hb (by rw [w12c, w22c, ha, hb]))
    exact ⟨hw, by rw [r12, r22, hw]⟩

/-- For any direction assignment sharing the Route E rules on layers `S ≠ 0`, the color-`1` return
map at `(i, k)` is determined solely by the layer-`0` direction `δ.dir 1 (p0Param m (i, k)).1`. -/
theorem routeE_returnMap_one_of_dir {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) (i k : ZMod m) :
    returnMap (δ.colorMap 1) (layerS_colorMap δ 1) (i, k) =
      match (δ.dir 1 (p0Param m (i, k)).1).val with
      | 0 => (i + 2, k) | 1 => (i + 1, k) | _ => (i + 1, k + 1) := by
  have ht := routeE_transducer hm δ hδ i k
  have hw : routeEWord δ 1 i k = (δ.dir 1 (p0Param m (i, k)).1, 0, 1) :=
    Prod.ext (word_fst δ 1 i k) (Prod.ext ht.2.2.2.1.1 ht.2.2.2.1.2)
  rw [ht.2.1, hw]; generalize δ.dir 1 (p0Param m (i, k)).1 = d
  fin_cases d <;> (simp only [wordCount_mk]; exact Prod.ext (by simp) (by simp))

private lemma zep1 {m : ℕ} (i : ZMod m) : (i + 1 = 0) ↔ (i = -1) :=
  ⟨eq_neg_of_add_eq_zero_left, fun h ↦ by rw [h]; ring⟩
private def sel3 {α : Type*} (x y z : α) (c : Fin 3) : α :=
  if c = 0 then x else if c = 1 then y else z
private lemma fin_val0 {α : Type*} (x y z : α) : sel3 x y z 0 = x := rfl
private lemma fin_val1 {α : Type*} (x y z : α) : sel3 x y z 1 = y := rfl
private lemma fin_val2 {α : Type*} (x y z : α) : sel3 x y z 2 = z := rfl
private lemma tup3_eta (w : Fin 3 × Fin 3 × Fin 3) : w = (w.1, w.2.1, w.2.2) := rfl
private lemma ret0_of_dir {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) (i k : ZMod m) :
    returnMap (δ.colorMap 0) (layerS_colorMap δ 0) (i, k) =
      sel3 (if i = -1 then (if k = 2 then (i - 2, k + 1) else (i - 1, k))
            else (if i + k = 0 then (i - 2, k + 2) else (i - 1, k + 1)))
           (if i = 0 then (if k = 2 then (i - 3, k + 1) else (i - 2, k))
            else (if i + k = 1 then (i - 3, k + 2) else (i - 2, k + 1)))
           (if i = 0 then (if k = 1 then (i - 3, k + 2) else (i - 2, k + 1))
            else (if i + k = 0 then (i - 3, k + 3) else (i - 2, k + 2)))
        (δ.dir 0 (p0Param m (i, k)).1) := by
  rcases routeE_transducer hm δ hδ i k with ⟨r0, _, _, _, w0b, _, w0c, _⟩
  have ha := word_fst δ 0 i k; generalize δ.dir 0 (p0Param m (i, k)).1 = a at ha ⊢
  rw [r0, tup3_eta (routeEWord δ 0 i k), w0c, w0b, ha]
  fin_cases a <;> dsimp only [sel3]
  · simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte, add_zero, zep1 i]; by_cases hi : i = -1
    · subst hi; simp only [↓reduceIte, ze1 (- -1 - k + 1) k 2 (by ring)]; split_ifs <;> exact wc_ext
    · simp only [hi, ↓reduceIte, Fin.reduceEq, add_zero, ze0 (-i - k) (i + k) (by ring)]
      split_ifs <;> exact wc_ext
  · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, add_zero]; by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, ze1 (-0 - k + 1 + 1) k 2 (by ring)]
      split_ifs <;> exact wc_ext
    · simp only [hi, ↓reduceIte, Fin.reduceEq, add_zero, ze1 (-i - k + 1) (i + k) 1 (by ring)]
      split_ifs <;> exact wc_ext
  · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, add_zero]; by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, ze1 (-0 - k + 1) k 1 (by ring)]; split_ifs <;> exact wc_ext
    · simp only [hi, ↓reduceIte, Fin.reduceEq, add_zero, ze0 (-i - k) (i + k) (by ring)]
      split_ifs <;> exact wc_ext
private lemma ret2_of_dir {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) (i k : ZMod m) :
    returnMap (δ.colorMap 2) (layerS_colorMap δ 2) (i, k) =
      sel3 (if i = -1 then (if k = 1 then (i + 2, k - 2) else (i + 1, k - 1))
            else (if i + k = 1 then (i + 2, k - 3) else (i + 1, k - 2)))
           (if i = 0 then (if k = 1 then (i + 1, k - 2) else (i, k - 1))
            else (if i + k = 2 then (i + 1, k - 3) else (i, k - 2)))
           (if i = 0 then (if k = 0 then (i + 1, k - 1) else (i, k))
            else (if i + k = 1 then (i + 1, k - 2) else (i, k - 1)))
        (δ.dir 2 (p0Param m (i, k)).1) := by
  rcases routeE_transducer hm δ hδ i k with ⟨_, _, r2, _, _, w2b, _, w2c⟩
  have ha := word_fst δ 2 i k; generalize δ.dir 2 (p0Param m (i, k)).1 = a at ha ⊢
  rw [r2, tup3_eta (routeEWord δ 2 i k), w2c, w2b, ha]
  fin_cases a <;> dsimp only [sel3]
  · simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte, add_zero, zep1 i]; by_cases hi : i = -1
    · subst hi; simp only [↓reduceIte, Fin.reduceEq, add_zero, ze1 (- -1 - k) k 1 (by ring)]
      split_ifs <;> exact wc_ext
    · simp only [hi, ↓reduceIte, ze1 (-i - k + 1) (i + k) 1 (by ring)]; split_ifs <;> exact wc_ext
  · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, add_zero]; by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, Fin.reduceEq, add_zero, ze1 (-0 - k + 1) k 1 (by ring)]
      split_ifs <;> exact wc_ext
    · simp only [hi, ↓reduceIte, ze1 (-i - k + 1 + 1) (i + k) 2 (by ring)]
      split_ifs <;> exact wc_ext
  · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, add_zero]; by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, Fin.reduceEq, add_zero, ze0 (-0 - k) k (by ring)]
      split_ifs <;> exact wc_ext
    · simp only [hi, ↓reduceIte, ze1 (-i - k + 1) (i + k) 1 (by ring)]; split_ifs <;> exact wc_ext

/-! ### 2. Layer-0 Relations Between Case I, Case II, `routeEPrimaryDir`, and Color 2 -/

/-- When `m % 6 ≠ 4`, `routeEDir m` coincides identically with `routeEPrimaryDir m`. -/
theorem routeEDir_eq_routeEPrimaryDir_of_mod_ne_four {m : ℕ} (hmod : m % 6 ≠ 4) :
    routeEDir m = routeEPrimaryDir m := by
  apply DirectionAssignment.ext; intro c v
  by_cases hv : layerS v = 0
  · rw [routeEDir_dir_layerZero_caseI hmod hv, routeEPrimaryDir_dir_layerZero hv]
  · exact (pri_off c v hv).symm

private lemma caseII_iff_caseI_of_ne_corners {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (h1n2 : (i, k) ≠ (1, -2)) (h10 : (i, k) ≠ (1, 0)) :
    ((p0Param m (i, k)).1 ∈ routeEY102 m ↔ (p0Param m (i, k)).1 ∈ routeEX102 m) ∧
      ((p0Param m (i, k)).1 ∈ routeEY021 m ↔ (p0Param m (i, k)).1 ∈ routeEX021 m) ∧
      ((p0Param m (i, k)).1 ∈ routeED_II m ↔ (p0Param m (i, k)).1 ∈ routeED_I m) ∧
      ((p0Param m (i, k)).1 ∈ routeEE_II m ↔ (p0Param m (i, k)).1 ∈ routeEE_I m) := by
  have := nz6 hm; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [p0Param_mem_routeEY102_iff, p0Param_mem_routeEX102_iff]
    refine or_congr_right (or_congr_left ⟨fun ⟨hs, h2, h3⟩ ↦ ⟨hs, by omega, h3⟩,
      fun ⟨hs, h1, h3⟩ ↦ ⟨hs, ?_, h3⟩⟩)
    by_contra hc; have hi : i = 1 := (ZMod.val_injective m) (by rw [show i.val = 1 by omega, v1 hm])
    exact h1n2 (Prod.ext hi (by rw [hi] at hs; exact (eq_sub_of_add_eq' hs).trans (by ring)))
  · rw [p0Param_mem_routeEY021_iff, p0Param_mem_routeEX021_iff]
    refine or_congr_right (or_congr_left ⟨fun ⟨hk, h2, h3⟩ ↦ ⟨hk, by omega, h3⟩,
      fun ⟨hk, h1, h3⟩ ↦ ⟨hk, ?_, h3⟩⟩)
    by_contra hc
    exact h10 (Prod.ext ((ZMod.val_injective m) (by rw [show i.val = 1 by omega, v1 hm])) hk)
  · rw [p0Param_mem_routeED_II_iff, p0Param_mem_routeED_I_iff]; exact or_iff_right h1n2
  · rw [p0Param_mem_routeEE_II_iff, p0Param_mem_routeEE_I_iff]; exact or_iff_right h10
private lemma layer0_caseII_eq_caseI_of_off {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (h1n2 : (i, k) ≠ (1, -2)) (h10 : (i, k) ≠ (1, 0))
    (hadd : (p0Param m (i, k)).1 ∉ routeEY210Add m) (c : Fin 3) :
    routeELayer0CaseII m (p0Param m (i, k)).1 c = routeELayer0CaseI m (p0Param m (i, k)).1 c := by
  rcases caseII_iff_caseI_of_ne_corners hm h1n2 h10 with ⟨hy1, hy0, hd, he⟩
  have hy2 : (p0Param m (i, k)).1 ∈ routeEY210 m ↔ (p0Param m (i, k)).1 ∈ routeEX210 m := by
    rw [mem_routeEY210_iff]; exact or_iff_left hadd
  by_cases hA : (p0Param m (i, k)).1 ∈ routeEX102 m
  · exact (routeE_layer0_branch_eq_Y102 (hy1.mpr hA) c).trans
      (routeE_layer0_branch_eq_X102 hA c).symm
  by_cases hB : (p0Param m (i, k)).1 ∈ routeEX021 m
  · exact (routeE_layer0_branch_eq_Y021 hm (hy0.mpr hB) c).trans
      (routeE_layer0_branch_eq_X021 hm hB c).symm
  by_cases hC : (p0Param m (i, k)).1 ∈ routeEX210 m
  · exact (routeE_layer0_branch_eq_Y210 hm (hy2.mpr hC) c).trans
      (routeE_layer0_branch_eq_X210 hm hC c).symm
  by_cases hD : (p0Param m (i, k)).1 ∈ routeED_I m
  · exact (routeE_layer0_branch_eq_D_II hm (hd.mpr hD) c).trans
      (routeE_layer0_branch_eq_D_I hm hD c).symm
  by_cases hE : (p0Param m (i, k)).1 ∈ routeEE_I m
  · exact (routeE_layer0_branch_eq_E_II hm (he.mpr hE) c).trans
      (routeE_layer0_branch_eq_E_I hm hE c).symm
  exact (routeE_layer0_branch_eq_F_II (mt hy1.mp hA) (mt hy0.mp hB) (mt hy2.mp hC)
    (mt hd.mp hD) (mt he.mp hE) c).trans (routeE_layer0_branch_eq_F_I hA hB hC hD hE c).symm

/-- On layer `S = 0` for `6 ≤ m`, the Case II and Case I rules assign the exact same direction to
color `2` at every vertex. -/
theorem routeELayer0CaseII_two_eq_caseI {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : layerS v = 0) :
    routeELayer0CaseII m v 2 = routeELayer0CaseI m v 2 := by
  obtain ⟨⟨i, k⟩, hik⟩ := (p0Param m).surjective ⟨v, hv⟩
  have hv0 : v = (p0Param m (i, k)).1 := (congrArg Subtype.val hik).symm; subst hv0
  by_cases h1n2 : (i, k) = (1, -2)
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h1n2 with ⟨rfl, rfl⟩
    have hx := (p0Param_mem_routeEX102_iff 1 (-2)).mpr
      (.inr (.inl ⟨by ring, by rw [v1 hm], by rw [v1 hm]; omega⟩))
    rw [routeE_layer0_branch_eq_D_II hm ((p0Param_mem_routeED_II_iff 1 (-2)).mpr (.inl rfl)) 2,
      routeE_layer0_branch_eq_X102 hx 2, dirTriple_two, dirTriple_two]
  by_cases h10 : (i, k) = (1, 0)
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h10 with ⟨rfl, rfl⟩
    have hx := (p0Param_mem_routeEX021_iff 1 0).mpr
      (.inr (.inl ⟨rfl, by rw [v1 hm], by rw [v1 hm]; omega⟩))
    rw [routeE_layer0_branch_eq_E_II hm ((p0Param_mem_routeEE_II_iff 1 0).mpr (.inl rfl)) 2,
      routeE_layer0_branch_eq_X021 hm hx 2, dirTriple_two, dirTriple_two]
  by_cases hadd : (p0Param m (i, k)).1 ∈ routeEY210Add m
  · rcases caseII_iff_caseI_of_ne_corners hm h1n2 h10 with ⟨hy1, hy0, hd, he⟩
    have hy : (p0Param m (i, k)).1 ∈ routeEY210 m := mem_routeEY210_iff.mpr (.inr hadd)
    have hp := (routeE_layer0_partition_caseII hm).2.1
    rw [routeE_layer0_branch_eq_Y210 hm hy 2, routeE_layer0_branch_eq_F_I
      (mt hy1.mpr (Set.disjoint_left.mp (hp (by decide : (2 : Fin 6) ≠ 0)) hy))
      (mt hy0.mpr (Set.disjoint_left.mp (hp (by decide : (2 : Fin 6) ≠ 1)) hy))
      (Set.disjoint_left.mp (disjoint_routeEX210_routeEY210Add hm).symm hadd)
      (mt hd.mpr (Set.disjoint_left.mp (hp (by decide : (2 : Fin 6) ≠ 3)) hy))
      (mt he.mpr (Set.disjoint_left.mp (hp (by decide : (2 : Fin 6) ≠ 4)) hy)) 2,
      dirTriple_two, dirTriple_two]
  exact layer0_caseII_eq_caseI_of_off hm h1n2 h10 hadd 2

/-- For all `6 ≤ m`, color `2` of `routeEDir m` and `routeEPrimaryDir m` have identical vertex maps.
-/
theorem routeEDir_colorMap_two_eq_primary {m : ℕ} (hm : 6 ≤ m) :
    (routeEDir m).colorMap 2 = (routeEPrimaryDir m).colorMap 2 := by
  ext v : 1; simp only [DirectionAssignment.colorMap_def]; congr 1
  by_cases hv : layerS v = 0
  · by_cases hmod : m % 6 = 4
    · rw [routeEDir_dir_layerZero_caseII hmod hv, routeEPrimaryDir_dir_layerZero hv]
      exact routeELayer0CaseII_two_eq_caseI hm hv
    · rw [routeEDir_dir_layerZero_caseI hmod hv, routeEPrimaryDir_dir_layerZero hv]
  · exact (pri_off 2 v hv).symm

/-- For all `6 ≤ m`, color `2` of `routeEBoundaryNoGoDir m` and `routeEPrimaryDir m` have identical
vertex maps. -/
theorem routeEBoundaryNoGoDir_colorMap_two_eq_primary {m : ℕ} (hm : 6 ≤ m) :
    (routeEBoundaryNoGoDir m).colorMap 2 = (routeEPrimaryDir m).colorMap 2 := by
  ext v : 1; simp only [DirectionAssignment.colorMap_def]; congr 1
  by_cases hv : layerS v = 0
  · by_cases hadd : v ∈ routeEY210Add m
    · rw [routeEBoundaryNoGoDir_dir_layerZero_of_mem_add hadd 2,
        routeEPrimaryDir_dir_layerZero hv 2, ← routeELayer0CaseII_two_eq_caseI hm hv,
        routeE_layer0_branch_eq_Y210 hm (mem_routeEY210_iff.mpr (.inr hadd)) 2,
        dirTriple_two, dirTriple_two]
    · rw [routeEBoundaryNoGoDir_dir_layerZero_of_notMem_add hv hadd 2,
        routeEPrimaryDir_dir_layerZero hv 2, routeELayer0CaseII_two_eq_caseI hm hv]
  · exact (bng_off 2 v hv).trans (pri_off 2 v hv).symm

/-! ### 3. Color-1 Return-Map Derivations (Primary / Case I and Case II) -/

/-- For all `6 ≤ m`, the color-`1` return map of `routeEPrimaryDir m` is `routeER1CaseI m`. -/
theorem routeEPrimary_returnMap_one {m : ℕ} (hm : 6 ≤ m) :
    returnMap ((routeEPrimaryDir m).colorMap 1) (layerS_colorMap (routeEPrimaryDir m) 1) =
      routeER1CaseI m := by
  ext ⟨i, k⟩ : 1
  rw [routeE_returnMap_one_of_dir hm (routeEPrimaryDir m) pri_off i k, pri_dir 1 i k]
  have hb1 : ((p0Param m (i, k)).1 ∈ routeEX102 m ∨ (p0Param m (i, k)).1 ∈ routeEE_I m) ↔
      ((i + k = -1 ∧ 1 ≤ i.val ∧ i.val ≤ m - 3) ∨
        (i, k) = (0, 0) ∨ (i, k) = (-2, 0) ∨ (i, k) = (-1, -1)) := by
    rw [p0Param_mem_routeEX102_iff, p0Param_mem_routeEE_I_iff]; tauto
  have hb2 : ((p0Param m (i, k)).1 ∈ routeEX210 m ∨ (p0Param m (i, k)).1 ∈ routeED_I m) ↔
      ((i = 0 ∧ 1 ≤ k.val ∧ k.val ≤ m - 2) ∨ (i, k) = (1, -1) ∨ (i, k) = (-2, 1)) := by
    rw [p0Param_mem_routeEX210_iff hm, p0Param_mem_routeED_I_iff]; tauto
  by_cases h1 : (p0Param m (i, k)).1 ∈ routeEX102 m ∨ (p0Param m (i, k)).1 ∈ routeEE_I m
  · have hd : routeELayer0CaseI m (p0Param m (i, k)).1 1 = 0 :=
      h1.elim (fun h ↦ (routeE_layer0_branch_eq_X102 h 1).trans (dirTriple_one _ _ _))
        (fun h ↦ (routeE_layer0_branch_eq_E_I hm h 1).trans (dirTriple_one _ _ _))
    rw [hd, routeER1CaseI_apply_branch1 (hb1.mp h1)]; rfl
  · by_cases h2 : (p0Param m (i, k)).1 ∈ routeEX210 m ∨ (p0Param m (i, k)).1 ∈ routeED_I m
    · have hd : routeELayer0CaseI m (p0Param m (i, k)).1 1 = 1 :=
        h2.elim (fun h ↦ (routeE_layer0_branch_eq_X210 hm h 1).trans (dirTriple_one _ _ _))
          (fun h ↦ (routeE_layer0_branch_eq_D_I hm h 1).trans (dirTriple_one _ _ _))
      rw [hd, routeER1CaseI_apply_branch2 hm (hb2.mp h2)]; rfl
    · have hd : routeELayer0CaseI m (p0Param m (i, k)).1 1 = 2 := by
        push Not at h1 h2
        exact (em ((p0Param m (i, k)).1 ∈ routeEX021 m)).elim
          (fun hx ↦ (routeE_layer0_branch_eq_X021 hm hx 1).trans (dirTriple_one _ _ _))
          (fun hx ↦ (routeE_layer0_branch_eq_F_I h1.1 hx h2.1 h2.2 h1.2 1).trans
            (dirTriple_one _ _ _))
      rw [hd, routeER1CaseI_apply_generic (mt hb1.mpr h1) (mt hb2.mpr h2)]; rfl

/-- In Case I (`m % 6 ≠ 4`, `6 ≤ m`), the color-`1` return map of `routeEDir m` is
`routeER1CaseI m`. -/
theorem routeEDir_returnMap_one_caseI {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 ≠ 4) :
    returnMap ((routeEDir m).colorMap 1) (layerS_colorMap (routeEDir m) 1) = routeER1CaseI m := by
  rw [← routeEPrimary_returnMap_one hm]
  ext z : 1; simp only [returnMap_eq, routeEDir_eq_routeEPrimaryDir_of_mod_ne_four hmod]

private lemma r1_caseII_of_layer0 {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) {i k : ZMod m}
    (h0 : δ.dir 1 (p0Param m (i, k)).1 = routeELayer0CaseII m (p0Param m (i, k)).1 1) :
    returnMap (δ.colorMap 1) (layerS_colorMap δ 1) (i, k) = routeER1CaseII m (i, k) := by
  have := nz6 hm; rw [routeE_returnMap_one_of_dir hm δ hδ i k, h0]
  have hb1 : ((p0Param m (i, k)).1 ∈ routeEY102 m ∨ (p0Param m (i, k)).1 ∈ routeEE_II m) ↔
      ((i + k = -1 ∧ 2 ≤ i.val ∧ i.val ≤ m - 3) ∨
        (i, k) = (0, 0) ∨ (i, k) = (1, 0) ∨ (i, k) = (-2, 0) ∨ (i, k) = (-1, -1)) := by
    rw [p0Param_mem_routeEY102_iff, p0Param_mem_routeEE_II_iff]; tauto
  have hk_s : (1 ≤ k.val ∧ k.val ≤ m - 1) ↔ (1 ≤ k.val ∧ k.val ≤ m - 3) ∨ k = -2 ∨ k = -1 := by
    have := zmod_val_lt (by omega) k
    rw [← (ZMod.val_injective m).eq_iff, ← (ZMod.val_injective m).eq_iff, vN2 hm, vN1 hm]; omega
  have hb2 : ((p0Param m (i, k)).1 ∈ routeEY210 m ∨ (p0Param m (i, k)).1 ∈ routeED_II m) ↔
      ((i = 0 ∧ 1 ≤ k.val ∧ k.val ≤ m - 2) ∨ (i = 1 ∧ 1 ≤ k.val ∧ k.val ≤ m - 1) ∨
        (i, k) = (2, -2) ∨ (i, k) = (2, -1) ∨ (i, k) = (-2, 1)) := by
    rw [p0Param_mem_routeEY210_iff hm, p0Param_mem_routeED_II_iff]; refine ⟨?_, ?_⟩
    · rintro ((h0k | ⟨hi1, hk13⟩ | h1n1 | h2n2 | h2n1) | (h1n2 | hn21))
      exacts [.inl h0k, .inr (.inl ⟨hi1, hk_s.mpr (.inl hk13)⟩),
        by rcases Prod.mk.injEq _ _ _ _ |>.mp h1n1 with ⟨rfl, rfl⟩
           exact .inr (.inl ⟨rfl, hk_s.mpr (.inr (.inr rfl))⟩),
        .inr (.inr (.inl h2n2)), .inr (.inr (.inr (.inl h2n1))),
        by rcases Prod.mk.injEq _ _ _ _ |>.mp h1n2 with ⟨rfl, rfl⟩
           exact .inr (.inl ⟨rfl, hk_s.mpr (.inr (.inl rfl))⟩),
        .inr (.inr (.inr (.inr hn21)))]
    · rintro (h0k | ⟨rfl, hk19⟩ | h2n2 | h2n1 | hn21)
      exacts [.inl (.inl h0k), (hk_s.mp hk19).elim (fun h ↦ .inl (.inr (.inl ⟨rfl, h⟩)))
        (fun h ↦ h.elim (fun e ↦ e ▸ .inr (.inl rfl)) (fun e ↦ e ▸ .inl (.inr (.inr (.inl rfl))))),
        .inl (.inr (.inr (.inr (.inl h2n2)))), .inl (.inr (.inr (.inr (.inr h2n1)))),
        .inr (.inr hn21)]
  by_cases h1 : (p0Param m (i, k)).1 ∈ routeEY102 m ∨ (p0Param m (i, k)).1 ∈ routeEE_II m
  · have hd : routeELayer0CaseII m (p0Param m (i, k)).1 1 = 0 :=
      h1.elim (fun h ↦ (routeE_layer0_branch_eq_Y102 h 1).trans (dirTriple_one _ _ _))
        (fun h ↦ (routeE_layer0_branch_eq_E_II hm h 1).trans (dirTriple_one _ _ _))
    rw [hd, routeER1CaseII_apply_branch1 (hb1.mp h1)]; rfl
  · by_cases h2 : (p0Param m (i, k)).1 ∈ routeEY210 m ∨ (p0Param m (i, k)).1 ∈ routeED_II m
    · have hd : routeELayer0CaseII m (p0Param m (i, k)).1 1 = 1 :=
        h2.elim (fun h ↦ (routeE_layer0_branch_eq_Y210 hm h 1).trans (dirTriple_one _ _ _))
          (fun h ↦ (routeE_layer0_branch_eq_D_II hm h 1).trans (dirTriple_one _ _ _))
      rw [hd, routeER1CaseII_apply_branch2 hm (hb2.mp h2)]; rfl
    · have hd : routeELayer0CaseII m (p0Param m (i, k)).1 1 = 2 := by
        push Not at h1 h2
        exact (em ((p0Param m (i, k)).1 ∈ routeEY021 m)).elim
          (fun hy ↦ (routeE_layer0_branch_eq_Y021 hm hy 1).trans (dirTriple_one _ _ _))
          (fun hy ↦ (routeE_layer0_branch_eq_F_II h1.1 hy h2.1 h2.2 h1.2 1).trans
            (dirTriple_one _ _ _))
      rw [hd, routeER1CaseII_apply_generic (mt hb1.mpr h1) (mt hb2.mpr h2)]; rfl

/-- In Case II (`m % 6 = 4`, `6 ≤ m`), the color-`1` return map of `routeEDir m` is
`routeER1CaseII m`. -/
theorem routeEDir_returnMap_one_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    returnMap ((routeEDir m).colorMap 1) (layerS_colorMap (routeEDir m) 1) = routeER1CaseII m := by
  ext ⟨i, k⟩ : 1
  exact r1_caseII_of_layer0 hm (routeEDir m) (fun _ _ _ ↦ rfl)
    (routeEDir_dir_layerZero_caseII hmod (p0Param m (i, k)).2 1)

/-! ### 4. Color-0 Return-Map Derivations (Primary / Case I and Case II) -/

private lemma r0_caseI_X102 {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∈ routeEX102 m) :
    returnMap ((routeEPrimaryDir m).colorMap 0) (layerS_colorMap (routeEPrimaryDir m) 0) (i, k) =
      routeER0CaseI m (i, k) := by
  rw [ret0_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_X102 hv 0, dirTriple_zero,
    fin_val1]
  rcases (p0Param_mem_routeEX102_iff i k).mp hv with h00 | ⟨hs, hi1, hi3⟩ | hn1
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h00 with ⟨rfl, rfl⟩
    rw [ite_t rfl, ite_f (z02 hm), routeER0CaseI_apply_zero_zero]; ext <;> ring
  · have hi0 : i ≠ 0 := (zmod_one_le_val_iff (by omega) i).mp hi1
    obtain ⟨hin2, hin1⟩ := (zmod_val_le_sub_three_iff (by omega) i).mp hi3
    have hs1 : i + k ≠ 1 := fun h ↦ z1n1 hm (h.symm.trans hs)
    rw [ite_f hi0, ite_f hs1, routeER0CaseI_apply_generic (fun h ↦ hi0 (congrArg Prod.fst h))
      (fun h ↦ by
        rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩; exact z0n1 hm (by simpa using hs))
      (fun h ↦ hin2 (congrArg Prod.fst h)) (fun h ↦ hin1 (congrArg Prod.fst h)) (fun h ↦ hs1 h.1)
      (fun h ↦ h.elim (fun ⟨hk0, _⟩ ↦ hin1 (by dsimp only at hk0; rwa [hk0, add_zero] at hs))
        (fun h2 ↦ h2.elim (fun e ↦ hi0 (congrArg Prod.fst e))
          (fun e ↦ hin2 (congrArg Prod.fst e))))]
  · rcases Prod.mk.injEq _ _ _ _ |>.mp hn1 with ⟨rfl, rfl⟩
    have hs1 : (-1 : ZMod m) + -1 ≠ 1 := fun h ↦ z1n2 hm (by rw [← h]; ring)
    rw [ite_f (z0n1 hm).symm, ite_f hs1, routeER0CaseI_apply_generic
      (fun h ↦ z0n1 hm (congrArg Prod.fst h).symm) (fun h ↦ z1n1 hm (congrArg Prod.fst h).symm)
      (fun h ↦ zn1n2 hm (congrArg Prod.fst h)) (fun h ↦ z1n1 hm (congrArg Prod.snd h).symm)
      (fun h ↦ hs1 h.1) (fun h ↦ h.elim (fun h1 ↦ z0n1 hm h1.1.symm)
        (fun h2 ↦ h2.elim (fun e ↦ z0n1 hm (congrArg Prod.fst e).symm)
          (fun e ↦ zn1n2 hm (congrArg Prod.fst e))))]
private lemma r0_caseI_X021 {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∈ routeEX021 m) :
    returnMap ((routeEPrimaryDir m).colorMap 0) (layerS_colorMap (routeEPrimaryDir m) 0) (i, k) =
      routeER0CaseI m (i, k) := by
  rw [ret0_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_X021 hm hv 0, dirTriple_zero,
    fin_val0]
  rcases (p0Param_mem_routeEX021_iff i k).mp hv with h0n1 | ⟨hk0, hi1, hi3⟩ | hn11
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h0n1 with ⟨rfl, rfl⟩
    rw [ite_f (z0n1 hm), ite_f (by simpa using (z0n1 hm).symm),
      routeER0CaseI_apply_zero_neg_one hm]; ext <;> ring
  · have hi0 : i ≠ 0 := (zmod_one_le_val_iff (by omega) i).mp hi1
    rw [ite_f (((zmod_val_le_sub_three_iff (by omega) i).mp hi3).2),
      ite_f (by rw [hk0, add_zero]; exact hi0),
      routeER0CaseI_apply_branch6 hm (.inl ⟨hk0, hi1, hi3⟩)]
  · rcases Prod.mk.injEq _ _ _ _ |>.mp hn11 with ⟨rfl, rfl⟩
    rw [ite_t rfl, ite_f (z12 hm), routeER0CaseI_apply_neg_one_one hm]; ext <;> ring
private lemma r0_caseI_X210 {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∈ routeEX210 m) :
    returnMap ((routeEPrimaryDir m).colorMap 0) (layerS_colorMap (routeEPrimaryDir m) 0) (i, k) =
      routeER0CaseI m (i, k) := by
  rw [ret0_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_X210 hm hv 0, dirTriple_zero,
    fin_val2]
  rcases (p0Param_mem_routeEX210_iff hm i k).mp hv with ⟨rfl, hk1, hk2⟩ | h1n1
  · by_cases hk : k = 1
    · subst hk; rw [ite_t rfl, ite_t rfl, routeER0CaseI_apply_sum_one hm (by ring)
        (fun h ↦ z01 hm (congrArg Prod.fst h))]
    · have hk0 : k ≠ 0 := (zmod_one_le_val_iff (by omega) k).mp hk1
      have hkn1 : k ≠ -1 := (zmod_val_le_sub_two_iff (by omega) k).mp hk2
      rw [ite_t rfl, ite_f hk, routeER0CaseI_apply_generic (fun h ↦ hk0 (congrArg Prod.snd h))
        (fun h ↦ z01 hm (congrArg Prod.fst h)) (fun h ↦ z0n2 hm (congrArg Prod.fst h))
        (fun h ↦ z0n1 hm (congrArg Prod.fst h)) (fun h ↦ hk (by simpa using h.1))
        (fun h ↦ h.elim (fun h1 ↦ hk0 h1.1) (fun h2 ↦ h2.elim
          (fun e ↦ hkn1 (congrArg Prod.snd e)) (fun e ↦ z0n2 hm (congrArg Prod.fst e))))]
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h1n1 with ⟨rfl, rfl⟩
    rw [ite_f (z01 hm).symm, ite_t (by ring), routeER0CaseI_apply_one_neg_one hm]; ext <;> ring

/-- For all `6 ≤ m`, the color-`0` return map of `routeEPrimaryDir m` is `routeER0CaseI m`. -/
theorem routeEPrimary_returnMap_zero {m : ℕ} (hm : 6 ≤ m) :
    returnMap ((routeEPrimaryDir m).colorMap 0) (layerS_colorMap (routeEPrimaryDir m) 0) =
      routeER0CaseI m := by
  ext ⟨i, k⟩ : 1
  by_cases hA : (p0Param m (i, k)).1 ∈ routeEX102 m; · exact r0_caseI_X102 hm hA
  by_cases hB : (p0Param m (i, k)).1 ∈ routeEX021 m; · exact r0_caseI_X021 hm hB
  by_cases hC : (p0Param m (i, k)).1 ∈ routeEX210 m; · exact r0_caseI_X210 hm hC
  by_cases hD : (p0Param m (i, k)).1 ∈ routeED_I m
  · rw [ret0_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_D_I hm hD 0, dirTriple_zero,
      fin_val0]
    rcases Prod.mk.injEq _ _ _ _ |>.mp ((p0Param_mem_routeED_I_iff i k).mp hD) with ⟨rfl, rfl⟩
    rw [ite_f (zn1n2 hm).symm,
      ite_f (by rw [show (-2 : ZMod m) + 1 = -1 by ring]; exact (z0n1 hm).symm),
      routeER0CaseI_apply_neg_two_one hm]; ext <;> ring
  by_cases hE : (p0Param m (i, k)).1 ∈ routeEE_I m
  · rw [ret0_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_E_I hm hE 0, dirTriple_zero,
      fin_val2]
    rcases Prod.mk.injEq _ _ _ _ |>.mp ((p0Param_mem_routeEE_I_iff i k).mp hE) with ⟨rfl, rfl⟩
    rw [ite_f (z0n2 hm).symm, ite_f (by simpa using (z0n2 hm).symm),
      routeER0CaseI_apply_neg_two_zero hm]; ext <;> ring
  have hi0 : i ≠ 0 := fun h ↦ by
    subst h
    exact hC ((p0Param_mem_routeEX210_iff hm 0 k).mpr (.inl ⟨rfl,
      (zmod_one_le_val_iff (by omega) k).mpr
        (fun hk ↦ hA ((p0Param_mem_routeEX102_iff 0 k).mpr (.inl (Prod.ext rfl hk)))),
      (zmod_val_le_sub_two_iff (by omega) k).mpr
        (fun hk ↦ hB ((p0Param_mem_routeEX021_iff 0 k).mpr (.inl (Prod.ext rfl hk))))⟩))
  rw [ret0_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_F_I hA hB hC hD hE 0,
    dirTriple_zero, fin_val1, ite_f hi0]
  by_cases hs : i + k = 1
  · rw [ite_t hs, routeER0CaseI_apply_sum_one hm hs (fun h ↦ by
      rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩
      exact hB ((p0Param_mem_routeEX021_iff 1 0).mpr
        (.inr (.inl ⟨rfl, by rw [v1 hm], by rw [v1 hm]; omega⟩))))]
  · rw [ite_f hs, routeER0CaseI_apply_generic
      (fun h ↦ hA ((p0Param_mem_routeEX102_iff i k).mpr (.inl h)))
      (fun h ↦ hC ((p0Param_mem_routeEX210_iff hm i k).mpr (.inr h)))
      (fun h ↦ hE ((p0Param_mem_routeEE_I_iff i k).mpr h))
      (fun h ↦ hB ((p0Param_mem_routeEX021_iff i k).mpr (.inr (.inr h)))) (fun h ↦ hs h.1)
      (fun h ↦ h.elim (fun h1 ↦ hB ((p0Param_mem_routeEX021_iff i k).mpr (.inr (.inl h1))))
        (fun h2 ↦ h2.elim (fun e ↦ hB ((p0Param_mem_routeEX021_iff i k).mpr (.inl e)))
          (fun e ↦ hD ((p0Param_mem_routeED_I_iff i k).mpr e))))]

/-- In Case I (`m % 6 ≠ 4`, `6 ≤ m`), the color-`0` return map of `routeEDir m` is
`routeER0CaseI m`. -/
theorem routeEDir_returnMap_zero_caseI {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 ≠ 4) :
    returnMap ((routeEDir m).colorMap 0) (layerS_colorMap (routeEDir m) 0) = routeER0CaseI m := by
  rw [← routeEPrimary_returnMap_zero hm]
  ext z : 1; simp only [returnMap_eq, routeEDir_eq_routeEPrimaryDir_of_mod_ne_four hmod]

private lemma r0_formula_caseII_eq_caseI_of_off {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (h1n2 : (i, k) ≠ (1, -2)) (h10 : (i, k) ≠ (1, 0))
    (hadd : (p0Param m (i, k)).1 ∉ routeEY210Add m) :
    routeER0CaseII m (i, k) = routeER0CaseI m (i, k) := by
  have := nz6 hm; rw [p0Param_mem_routeEY210Add_iff hm] at hadd; push Not at hadd
  rcases hadd with ⟨h1k, h2n2, h2n1⟩
  have hno1 : ¬(i = 1 ∧ k.val ≤ m - 3) := fun ⟨hi, hk3⟩ ↦ by
    subst hi; exact (eq_or_ne k 0).elim (fun hk0 ↦ h10 (Prod.ext rfl hk0))
      (fun hk0 ↦ Nat.not_le.mpr (h1k rfl ((zmod_one_le_val_iff (by omega) k).mpr hk0)) hk3)
  have hb6 : ((k = 0 ∧ 2 ≤ i.val ∧ i.val ≤ m - 3) ∨
        (i, k) = (0, -1) ∨ (i, k) = (1, -2) ∨ (i, k) = (-2, 1)) ↔
      ((k = 0 ∧ 1 ≤ i.val ∧ i.val ≤ m - 3) ∨ (i, k) = (0, -1) ∨ (i, k) = (-2, 1)) := by
    have hk0_eq : (k = 0 ∧ 2 ≤ i.val ∧ i.val ≤ m - 3) ↔ (k = 0 ∧ 1 ≤ i.val ∧ i.val ≤ m - 3) :=
      ⟨fun ⟨hk, h2, h3⟩ ↦ ⟨hk, by omega, h3⟩, fun ⟨hk, h1, h3⟩ ↦ ⟨hk, by
        by_contra hc; exact h10 (Prod.ext
          ((ZMod.val_injective m) (by rw [show i.val = 1 by omega, v1 hm])) hk), h3⟩⟩
    rw [hk0_eq]; refine ⟨?_, ?_⟩
    · rintro (h | h | h | h); exacts [.inl h, .inr (.inl h), (h1n2 h).elim, .inr (.inr h)]
    · rintro (h | h | h); exacts [.inl h, .inr (.inl h), .inr (.inr (.inr h))]
  rw [routeER0CaseII_def, routeER0CaseI_def]; dsimp only
  by_cases c0 : (i, k) = (0, 0); · rw [ite_t c0, ite_t c0]
  rw [ite_f c0, ite_f c0]
  by_cases cn11 : (i, k) = (-1, 1)
  · rcases Prod.mk.injEq _ _ _ _ |>.mp cn11 with ⟨rfl, rfl⟩
    rw [ite_t rfl, ite_f (fun h ↦ z1n1 hm (congrArg Prod.fst h).symm),
      ite_f (fun h ↦ zn1n2 hm (congrArg Prod.fst h)), ite_t rfl]
  rw [ite_f cn11]
  by_cases c1n1 : (i, k) = (1, -1); · rw [ite_t (.inl c1n1), ite_t c1n1]
  rw [ite_f (fun h ↦ h.elim c1n1 h2n2), ite_f c1n1]
  by_cases cn20 : (i, k) = (-2, 0); · rw [ite_t (.inr (.inr cn20)), ite_t cn20]
  rw [ite_f (fun h ↦ h.elim hno1 (fun h2 ↦ h2.elim h2n1 cn20)), ite_f cn20, ite_f cn11]
  have hsum_eq : (i + k = 1 ∧ (i, k) ≠ (1, 0) ∧ (i, k) ≠ (2, -1)) ↔
      (i + k = 1 ∧ (i, k) ≠ (1, 0)) := and_congr_right fun _ ↦ and_iff_left h2n1
  by_cases cs : i + k = 1 ∧ (i, k) ≠ (1, 0); · rw [ite_t (hsum_eq.mpr cs), ite_t cs]
  rw [ite_f (mt hsum_eq.mp cs), ite_f cs]
  by_cases c6 : (k = 0 ∧ 1 ≤ i.val ∧ i.val ≤ m - 3) ∨ (i, k) = (0, -1) ∨ (i, k) = (-2, 1)
  · rw [ite_t (hb6.mpr c6), ite_t c6]
  · rw [ite_f (mt hb6.mp c6), ite_f c6]
private lemma r0_caseII_of_layer0 {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) {i k : ZMod m}
    (h0 : δ.dir 0 (p0Param m (i, k)).1 = routeELayer0CaseII m (p0Param m (i, k)).1 0) :
    returnMap (δ.colorMap 0) (layerS_colorMap δ 0) (i, k) = routeER0CaseII m (i, k) := by
  by_cases h1n2 : (i, k) = (1, -2)
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h1n2 with ⟨rfl, rfl⟩
    rw [ret0_of_dir hm δ hδ, h0,
      routeE_layer0_branch_eq_D_II hm ((p0Param_mem_routeED_II_iff 1 (-2)).mpr (.inl rfl)) 0,
      dirTriple_zero, fin_val0, ite_f (z1n1 hm),
      ite_f (by rw [show (1 : ZMod m) + -2 = -1 by ring]; exact (z0n1 hm).symm),
      routeER0CaseII_apply_one_neg_two hm]; ext <;> ring
  by_cases h10 : (i, k) = (1, 0)
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h10 with ⟨rfl, rfl⟩
    rw [ret0_of_dir hm δ hδ, h0,
      routeE_layer0_branch_eq_E_II hm ((p0Param_mem_routeEE_II_iff 1 0).mpr (.inl rfl)) 0,
      dirTriple_zero, fin_val2, ite_f (z01 hm).symm, ite_f (by simpa using (z01 hm).symm),
      routeER0CaseII_apply_branch4 hm (.inl ⟨rfl, by dsimp only; rw [v0]; omega⟩)]
  by_cases hadd : (p0Param m (i, k)).1 ∈ routeEY210Add m
  · rw [ret0_of_dir hm δ hδ, h0,
      routeE_layer0_branch_eq_Y210 hm (mem_routeEY210_iff.mpr (.inr hadd)) 0, dirTriple_zero,
      fin_val2]
    rcases (p0Param_mem_routeEY210Add_iff hm i k).mp hadd with ⟨rfl, _, hk3⟩ | h2n2 | h2n1
    · have hkn1 : k ≠ -1 := ((zmod_val_le_sub_three_iff (by omega) k).mp hk3).2
      rw [ite_f (z01 hm).symm, ite_f (fun h ↦ hkn1 (eq_neg_of_add_eq_zero_right h)),
        routeER0CaseII_apply_branch4 hm (.inl ⟨rfl, hk3⟩)]
    · rcases Prod.mk.injEq _ _ _ _ |>.mp h2n2 with ⟨rfl, rfl⟩
      rw [ite_f (z02 hm).symm, ite_t (by ring), routeER0CaseII_apply_two_neg_two hm]; ext <;> ring
    · rcases Prod.mk.injEq _ _ _ _ |>.mp h2n1 with ⟨rfl, rfl⟩
      rw [ite_f (z02 hm).symm,
        ite_f (by rw [show (2 : ZMod m) + -1 = 1 by ring]; exact (z01 hm).symm),
        routeER0CaseII_apply_two_neg_one hm]; ext <;> ring
  have hdir_eq := h0.trans ((layer0_caseII_eq_caseI_of_off hm h1n2 h10 hadd 0).trans
    (pri_dir 0 i k).symm)
  rw [(routeE_returnMap_eq_of_dir_eq hm δ (routeEPrimaryDir m) hδ pri_off 0 i k hdir_eq).2,
    congrFun (routeEPrimary_returnMap_zero hm) (i, k),
    r0_formula_caseII_eq_caseI_of_off hm h1n2 h10 hadd]

/-- In Case II (`m % 6 = 4`, `6 ≤ m`), the color-`0` return map of `routeEDir m` is
`routeER0CaseII m`. -/
theorem routeEDir_returnMap_zero_caseII {m : ℕ} (hm : 6 ≤ m) (hmod : m % 6 = 4) :
    returnMap ((routeEDir m).colorMap 0) (layerS_colorMap (routeEDir m) 0) = routeER0CaseII m := by
  ext ⟨i, k⟩ : 1
  exact r0_caseII_of_layer0 hm (routeEDir m) (fun _ _ _ ↦ rfl)
    (routeEDir_dir_layerZero_caseII hmod (p0Param m (i, k)).2 0)

/-! ### 5. Color-2 Return-Map Derivations (Uniform Across All `6 ≤ m`) -/

private lemma r2_X102 {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∈ routeEX102 m) :
    returnMap ((routeEPrimaryDir m).colorMap 2) (layerS_colorMap (routeEPrimaryDir m) 2) (i, k) =
      routeER2Formula m (i, k) := by
  rw [ret2_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_X102 hv 2, dirTriple_two, fin_val2]
  rcases (p0Param_mem_routeEX102_iff i k).mp hv with h00 | ⟨hs, hi1, hi3⟩ | hn1
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h00 with ⟨rfl, rfl⟩
    rw [ite_t rfl, ite_t rfl, routeER2Formula_apply_zero_zero hm]; ext <;> ring
  · have hi0 : i ≠ 0 := (zmod_one_le_val_iff (by omega) i).mp hi1
    have hin1 : i ≠ -1 := ((zmod_val_le_sub_three_iff (by omega) i).mp hi3).2
    rw [ite_f hi0, ite_f (fun h ↦ z1n1 hm (h.symm.trans hs)),
      routeER2Formula_apply_branch3 hm (.inl ⟨hs, hin1⟩)]
  · rcases Prod.mk.injEq _ _ _ _ |>.mp hn1 with ⟨rfl, rfl⟩
    rw [ite_f (z0n1 hm).symm, ite_f (fun h ↦ z1n2 hm (by rw [← h]; ring)),
      routeER2Formula_apply_neg_one_neg_one hm]; ext <;> ring
private lemma r2_X021 {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∈ routeEX021 m) :
    returnMap ((routeEPrimaryDir m).colorMap 2) (layerS_colorMap (routeEPrimaryDir m) 2) (i, k) =
      routeER2Formula m (i, k) := by
  rw [ret2_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_X021 hm hv 2, dirTriple_two,
    fin_val1]
  rcases (p0Param_mem_routeEX021_iff i k).mp hv with h0n1 | ⟨rfl, hi1, hi3⟩ | hn11
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h0n1 with ⟨rfl, rfl⟩
    rw [ite_t rfl, ite_f (z1n1 hm).symm, routeER2Formula_apply_branch3 hm (.inl ⟨by ring, z0n1 hm⟩)]
  · have hi0 : i ≠ 0 := (zmod_one_le_val_iff (by omega) i).mp hi1
    have hin1 : i ≠ -1 := ((zmod_val_le_sub_three_iff (by omega) i).mp hi3).2
    by_cases hi2 : i = 2
    · subst hi2; rw [ite_f (z02 hm).symm, ite_t (by ring), routeER2Formula_apply_two_zero]
      ext <;> ring
    · rw [ite_f hi0, ite_f (by simpa using hi2),
        routeER2Formula_apply_branch4 hm (.inl ⟨rfl, hi0, hi2, hin1⟩)]
  · rcases Prod.mk.injEq _ _ _ _ |>.mp hn11 with ⟨rfl, rfl⟩
    rw [ite_f (z0n1 hm).symm, ite_f (by rw [show (-1 : ZMod m) + 1 = 0 by ring]; exact z02 hm),
      routeER2Formula_apply_neg_one_one hm]; ext <;> ring
private lemma r2_X210 {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∈ routeEX210 m) :
    returnMap ((routeEPrimaryDir m).colorMap 2) (layerS_colorMap (routeEPrimaryDir m) 2) (i, k) =
      routeER2Formula m (i, k) := by
  rw [ret2_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_X210 hm hv 2, dirTriple_two,
    fin_val0]
  rcases (p0Param_mem_routeEX210_iff hm i k).mp hv with ⟨rfl, hk1, hk2⟩ | h1n1
  · by_cases hk : k = 1
    · subst hk; rw [ite_f (z0n1 hm), ite_t (by ring), routeER2Formula_apply_sum_one hm (by ring)
        (fun h ↦ z01 hm (congrArg Prod.fst h)) (fun h ↦ z0n1 hm (congrArg Prod.fst h))]
    · have hk0 : k ≠ 0 := (zmod_one_le_val_iff (by omega) k).mp hk1
      have hkn1 : k ≠ -1 := (zmod_val_le_sub_two_iff (by omega) k).mp hk2
      rw [ite_f (z0n1 hm), ite_f (by simpa using hk), routeER2Formula_apply_generic
        (fun h ↦ z02 hm (congrArg Prod.fst h)) (fun h ↦ hk (by simpa using h.1))
        (fun h ↦ h.elim (fun h1 ↦ hkn1 (by simpa using h1.1))
          (fun e ↦ z0n1 hm (congrArg Prod.fst e)))
        (fun h ↦ h.elim (fun h1 ↦ hk0 h1.1) (fun e ↦ z0n1 hm (congrArg Prod.fst e)))
        (fun h ↦ h.elim (fun h1 ↦ z0n1 hm h1.1) (fun e ↦ hk0 (congrArg Prod.snd e)))]
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h1n1 with ⟨rfl, rfl⟩
    rw [ite_f (z1n1 hm), ite_f (by rw [show (1 : ZMod m) + -1 = 0 by ring]; exact z01 hm),
      routeER2Formula_apply_generic (fun h ↦ z12 hm (congrArg Prod.fst h))
        (fun ⟨h, _⟩ ↦ z01 hm (by dsimp only at h; rw [← h]; ring))
        (fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ z0n1 hm (by dsimp only at h1; rw [← h1]; ring))
          (fun e ↦ z1n1 hm (congrArg Prod.fst e)))
        (fun h ↦ h.elim (fun h1 ↦ z0n1 hm h1.1.symm) (fun e ↦ z1n1 hm (congrArg Prod.fst e)))
        (fun h ↦ h.elim (fun h1 ↦ z1n1 hm h1.1) (fun e ↦ (z01 hm).symm (congrArg Prod.fst e)))]

/-- For all `6 ≤ m`, the color-`2` return map of `routeEPrimaryDir m` is `routeER2Formula m`. -/
theorem routeEPrimary_returnMap_two {m : ℕ} (hm : 6 ≤ m) :
    returnMap ((routeEPrimaryDir m).colorMap 2) (layerS_colorMap (routeEPrimaryDir m) 2) =
      routeER2Formula m := by
  ext ⟨i, k⟩ : 1
  by_cases hA : (p0Param m (i, k)).1 ∈ routeEX102 m; · exact r2_X102 hm hA
  by_cases hB : (p0Param m (i, k)).1 ∈ routeEX021 m; · exact r2_X021 hm hB
  by_cases hC : (p0Param m (i, k)).1 ∈ routeEX210 m; · exact r2_X210 hm hC
  by_cases hD : (p0Param m (i, k)).1 ∈ routeED_I m
  · rw [ret2_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_D_I hm hD 2, dirTriple_two,
      fin_val2]
    rcases Prod.mk.injEq _ _ _ _ |>.mp ((p0Param_mem_routeED_I_iff i k).mp hD) with ⟨rfl, rfl⟩
    rw [ite_f (z0n2 hm).symm,
      ite_f (by rw [show (-2 : ZMod m) + 1 = -1 by ring]; exact (z1n1 hm).symm),
      routeER2Formula_apply_branch3 hm (.inl ⟨by ring, (zn1n2 hm).symm⟩)]
  by_cases hE : (p0Param m (i, k)).1 ∈ routeEE_I m
  · rw [ret2_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_E_I hm hE 2, dirTriple_two,
      fin_val1]
    rcases Prod.mk.injEq _ _ _ _ |>.mp ((p0Param_mem_routeEE_I_iff i k).mp hE) with ⟨rfl, rfl⟩
    rw [ite_f (z0n2 hm).symm, ite_f (by simpa using (z2n2 hm).symm),
      routeER2Formula_apply_branch4 hm
        (.inl ⟨rfl, (z0n2 hm).symm, (z2n2 hm).symm, (zn1n2 hm).symm⟩)]
  rw [ret2_of_dir hm _ pri_off, pri_dir, routeE_layer0_branch_eq_F_I hA hB hC hD hE 2,
    dirTriple_two, fin_val0]
  by_cases hin1 : i = -1
  · subst hin1
    rw [ite_t rfl, ite_f (fun hk ↦ hB ((p0Param_mem_routeEX021_iff (-1) k).mpr
      (.inr (.inr (Prod.ext rfl hk))))), routeER2Formula_apply_branch5 hm (.inl ⟨rfl,
      fun hk ↦ hB ((p0Param_mem_routeEX021_iff (-1) k).mpr (.inr (.inr (Prod.ext rfl hk)))),
      fun hk ↦ hA ((p0Param_mem_routeEX102_iff (-1) k).mpr (.inr (.inr (Prod.ext rfl hk))))⟩)]
  · rw [ite_f hin1]
    by_cases hs : i + k = 1
    · rw [ite_t hs, routeER2Formula_apply_sum_one hm hs (fun h ↦ by
        rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩
        exact hB ((p0Param_mem_routeEX021_iff 1 0).mpr
          (.inr (.inl ⟨rfl, by rw [v1 hm], by rw [v1 hm]; omega⟩))))
        (fun h ↦ hin1 (congrArg Prod.fst h))]
    · have hnb3 : ¬((i + k = -1 ∧ i ≠ -1) ∨ (i, k) = (-1, -1)) := by
        rintro (⟨hsum, hne⟩ | h)
        · exact (eq_or_ne i 0).elim
            (fun e ↦ by
              subst e; exact hB ((p0Param_mem_routeEX021_iff 0 k).mpr
                (.inl (Prod.ext rfl (by simpa using hsum)))))
            (fun hi0 ↦ (eq_or_ne i (-2)).elim
              (fun e ↦ by
                subst e; exact hD ((p0Param_mem_routeED_I_iff (-2) k).mpr (Prod.ext rfl
                  (eq_of_sub_eq_zero (by rw [show k - 1 = (-2 + k) + 1 by ring, hsum]; ring)))))
              (fun hin2 ↦ hA ((p0Param_mem_routeEX102_iff i k).mpr (.inr (.inl ⟨hsum,
                (zmod_one_le_val_iff (by omega) i).mpr hi0,
                (zmod_val_le_sub_three_iff (by omega) i).mpr ⟨hin2, hne⟩⟩)))))
        · exact hin1 (congrArg Prod.fst h)
      have hnb4 : ¬((k = 0 ∧ i ≠ 0 ∧ i ≠ 2 ∧ i ≠ -1) ∨ (i, k) = (-1, 1)) := by
        rintro (⟨hk0, hi0, _, _⟩ | h)
        · exact (eq_or_ne i (-2)).elim
            (fun hin2 ↦ hE ((p0Param_mem_routeEE_I_iff i k).mpr (Prod.ext hin2 hk0)))
            (fun hin2 ↦ hB ((p0Param_mem_routeEX021_iff i k).mpr (.inr (.inl ⟨hk0,
              (zmod_one_le_val_iff (by omega) i).mpr hi0,
              (zmod_val_le_sub_three_iff (by omega) i).mpr ⟨hin2, hin1⟩⟩))))
        · exact hin1 (congrArg Prod.fst h)
      rw [ite_f hs, routeER2Formula_apply_generic
        (fun h ↦ by rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩
                    exact hB ((p0Param_mem_routeEX021_iff 2 0).mpr
                      (.inr (.inl ⟨rfl, by rw [v2 hm]; omega, by rw [v2 hm]; omega⟩))))
        (fun h ↦ hs h.1) hnb3 hnb4 (fun h ↦ h.elim (fun h1 ↦ hin1 h1.1)
          (fun e ↦ hA ((p0Param_mem_routeEX102_iff i k).mpr (.inl e))))]

/-- Uniformly for all `6 ≤ m`, the color-`2` return map of `routeEDir m` is `routeER2Formula m`. -/
theorem routeEDir_returnMap_two {m : ℕ} (hm : 6 ≤ m) :
    returnMap ((routeEDir m).colorMap 2) (layerS_colorMap (routeEDir m) 2) = routeER2Formula m := by
  rw [← routeEPrimary_returnMap_two hm]
  ext z : 1; simp only [returnMap_eq, routeEDir_colorMap_two_eq_primary hm]

/-! ### 6. Combined Route E Return-Map Formula Theorem and Boundary No-Go Helpers -/

/-- For every even `m ≥ 6`, the return maps `R₀, R₁, R₂` on `P₀` induced by `routeEDir m` coincide
with the closed-form Case I formulas when `m ≡ 0, 2 (mod 6)`, the closed-form Case II formulas when
`m ≡ 4 (mod 6)`, and the uniform `routeER2Formula m` for color `2`. -/
theorem routeE_return_formulas {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    (((m % 6 = 0 ∨ m % 6 = 2) ∧
        returnMap ((routeEDir m).colorMap 0) (layerS_colorMap (routeEDir m) 0) = routeER0CaseI m ∧
        returnMap ((routeEDir m).colorMap 1) (layerS_colorMap (routeEDir m) 1) =
          routeER1CaseI m) ∨
      (m % 6 = 4 ∧
        returnMap ((routeEDir m).colorMap 0) (layerS_colorMap (routeEDir m) 0) = routeER0CaseII m ∧
        returnMap ((routeEDir m).colorMap 1) (layerS_colorMap (routeEDir m) 1) =
          routeER1CaseII m)) ∧
      returnMap ((routeEDir m).colorMap 2) (layerS_colorMap (routeEDir m) 2) =
        routeER2Formula m := by
  refine ⟨?_, routeEDir_returnMap_two hm⟩
  obtain ⟨q, rfl⟩ := heven
  by_cases hmod : (q + q) % 6 = 4
  · exact .inr ⟨hmod, routeEDir_returnMap_zero_caseII hm hmod,
      routeEDir_returnMap_one_caseII hm hmod⟩
  · exact .inl ⟨by omega, routeEDir_returnMap_zero_caseI hm hmod,
      routeEDir_returnMap_one_caseI hm hmod⟩

/-- Off `routeEY210Add m`, the color-`0` return map of `routeEBoundaryNoGoDir m` coincides with
`routeER0CaseII m`. -/
theorem routeEBoundaryNoGo_returnMap_zero_of_notMem_add {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∉ routeEY210Add m) :
    returnMap ((routeEBoundaryNoGoDir m).colorMap 0)
      (layerS_colorMap (routeEBoundaryNoGoDir m) 0) (i, k) = routeER0CaseII m (i, k) :=
  r0_caseII_of_layer0 hm (routeEBoundaryNoGoDir m) bng_off
    (routeEBoundaryNoGoDir_dir_layerZero_of_notMem_add (p0Param m (i, k)).2 hv 0)

/-- On `routeEY210Add m`, the color-`0` return map of `routeEBoundaryNoGoDir m` takes `(2, -1)` to
`(-1, 1)` and every other point `(i, k)` of `routeEY210Add m` to the generic step `(i - 2, k + 1)`.
-/
theorem routeEBoundaryNoGo_returnMap_zero_of_mem_add {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∈ routeEY210Add m) :
    returnMap ((routeEBoundaryNoGoDir m).colorMap 0)
      (layerS_colorMap (routeEBoundaryNoGoDir m) 0) (i, k) =
        if (i, k) = (2, -1) then (-1, 1) else (i - 2, k + 1) := by
  rw [ret0_of_dir hm _ bng_off, routeEBoundaryNoGoDir_dir_layerZero_of_mem_add hv 0, dirTriple_zero,
    fin_val1]
  rcases (p0Param_mem_routeEY210Add_iff hm i k).mp hv with ⟨rfl, hk1, _⟩ | h2n2 | h2n1
  · have hk0 : k ≠ 0 := (zmod_one_le_val_iff (by omega) k).mp hk1
    rw [ite_f (z01 hm).symm, ite_f (fun h ↦ hk0 (add_left_cancel (h.trans (add_zero 1).symm))),
      ite_f (fun h ↦ z12 hm (congrArg Prod.fst h))]
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h2n2 with ⟨rfl, rfl⟩
    rw [ite_f (z02 hm).symm, ite_f (by rw [show (2 : ZMod m) + -2 = 0 by ring]; exact z01 hm),
      ite_f (fun h ↦ zn1n2 hm (congrArg Prod.snd h).symm)]
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h2n1 with ⟨rfl, rfl⟩
    rw [ite_f (z02 hm).symm, ite_t (by ring), ite_t rfl]; ext <;> ring

/-- Off `routeEY210Add m`, the color-`1` return map of `routeEBoundaryNoGoDir m` coincides with
`routeER1CaseII m`. -/
theorem routeEBoundaryNoGo_returnMap_one_of_notMem_add {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∉ routeEY210Add m) :
    returnMap ((routeEBoundaryNoGoDir m).colorMap 1)
      (layerS_colorMap (routeEBoundaryNoGoDir m) 1) (i, k) = routeER1CaseII m (i, k) :=
  r1_caseII_of_layer0 hm (routeEBoundaryNoGoDir m) bng_off
    (routeEBoundaryNoGoDir_dir_layerZero_of_notMem_add (p0Param m (i, k)).2 hv 1)

/-- On `routeEY210Add m`, the color-`1` return map of `routeEBoundaryNoGoDir m` applies the generic
step `(i + 1, k + 1)`. -/
theorem routeEBoundaryNoGo_returnMap_one_of_mem_add {m : ℕ} (hm : 6 ≤ m) {i k : ZMod m}
    (hv : (p0Param m (i, k)).1 ∈ routeEY210Add m) :
    returnMap ((routeEBoundaryNoGoDir m).colorMap 1)
      (layerS_colorMap (routeEBoundaryNoGoDir m) 1) (i, k) = (i + 1, k + 1) :=
  (routeE_generic_one hm (routeEBoundaryNoGoDir m) bng_off
    ((routeEBoundaryNoGoDir_dir_layerZero_of_mem_add hv 1).trans (dirTriple_one _ _ _))).2

/-- For all `6 ≤ m`, the color-`2` return map of `routeEBoundaryNoGoDir m` is `routeER2Formula m`.
-/
theorem routeEBoundaryNoGo_returnMap_two {m : ℕ} (hm : 6 ≤ m) :
    returnMap ((routeEBoundaryNoGoDir m).colorMap 2)
      (layerS_colorMap (routeEBoundaryNoGoDir m) 2) = routeER2Formula m := by
  rw [← routeEPrimary_returnMap_two hm]
  ext z : 1; simp only [returnMap_eq, routeEBoundaryNoGoDir_colorMap_two_eq_primary hm]

end Papers.arxiv_2603_24708
