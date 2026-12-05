module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Structural Analysis of
   Directional qLDPC Codes", arXiv:2602.19057 (v1), https://arxiv.org/abs/2602.19057. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19057.Basic

import Mathlib.Tactic.FinCases

/-!
# Route-Generated Parity-Check Matrices and Directional CSS Codes on Checkerboard Tori

Constructs the route-generated parity-check matrices and directional CSS codes on even-dimension
checkerboard tori `ZMod Lx × ZMod Ly` under standard Lean axioms, following Rowshan
(`arXiv:2602.19057v1`, Section II):

1. **Odd-offset translation and check rows (`translateAncillaByOffset`, `routeCheckRow`,
   `patternCheckRow`)**: parity preservation under odd-sum offsets from `AncillaSite` to
   `DataSite`, translated support `translatedSupport`, mod-2 step-sum parity-check rows
   `routeCheckRow` (with point evaluation `routeCheckRow_apply` and step-pair dot product
   `routeCheckRow_dotProduct`), set-indicator rows `patternCheckRow`, and equality
   `routeCheckRow_eq_patternCheckRow` when torus-reduced offsets are collision-free.
2. **Directional CSS code and row-alternating counts (`hxMatrix`, `hzMatrix`,
   `IsCommutingTorusLayout`, `directionalCSSCode`)**: `X`- and `Z`-check matrices, CSS commutation
   characterizations, construction on `InformationTheory.CSSCode`, and balanced cardinality
   `(Lx * Ly) / 4` of `AncillaXSite` and `AncillaZSite` under `rowAlternatingLayout`.
3. **Worked example on `ZMod 8 × ZMod 6`**: verification of `routeOffsets`, row-alternating
   commutation, `exampleCSSCodeNE2N86`, translated support `{(1, 1), (2, 2), (4, 2), (5, 3)}` for
   anchor `(1, 0)`, lexicographic column indices `{4, 9, 10, 14}`, and parity-check row expansion.

## Main declarations

* `Papers.arxiv_2602_19057.translateAncillaByOffset`,
  `Papers.arxiv_2602_19057.translatedSupport`,
  `Papers.arxiv_2602_19057.biUnion_translatedSupport_eq_univ`,
  `Papers.arxiv_2602_19057.routeCheckRow`,
  `Papers.arxiv_2602_19057.routeCheckRow_apply`,
  `Papers.arxiv_2602_19057.routeCheckRow_dotProduct`,
  `Papers.arxiv_2602_19057.patternCheckRow`,
  `Papers.arxiv_2602_19057.routeCheckRow_eq_patternCheckRow`.
* `Papers.arxiv_2602_19057.AncillaXSite`, `Papers.arxiv_2602_19057.AncillaZSite`,
  `Papers.arxiv_2602_19057.hxMatrix`, `Papers.arxiv_2602_19057.hzMatrix`,
  `Papers.arxiv_2602_19057.IsCommutingTorusLayout`,
  `Papers.arxiv_2602_19057.isCommutingTorusLayout_iff_dotProduct`,
  `Papers.arxiv_2602_19057.isCommutingTorusLayout_iff_even_inter_card`,
  `Papers.arxiv_2602_19057.directionalCSSCode`,
  `Papers.arxiv_2602_19057.card_ancillaXSite_rowAlternating`,
  `Papers.arxiv_2602_19057.card_ancillaZSite_rowAlternating`.
* `Papers.arxiv_2602_19057.example_NE2N_routeOffsets`,
  `Papers.arxiv_2602_19057.example_NE2N_rowAlternating_commutes_8_6`,
  `Papers.arxiv_2602_19057.exampleCSSCodeNE2N86`,
  `Papers.arxiv_2602_19057.example_NE2N_translatedSupport_8_6`,
  `Papers.arxiv_2602_19057.example_NE2N_lexDataIndices_8_6`,
  `Papers.arxiv_2602_19057.example_NE2N_routeCheckRow_8_6`.

## Source correspondence

* `_analys_dir_codes8.tex`.

## Formalization Notes

None in the route-generated parity-check and worked-example construction.
-/

public section

namespace Papers.arxiv_2602_19057

open Finset Matrix InformationTheory

/-- Translates an ancilla site `a` on an even-dimension torus by an odd-parity integer offset
`q = (qx, qy)`, landing in `DataSite Lx Ly`. -/
@[expose]
def translateAncillaByOffset {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (a : AncillaSite Lx Ly) (q : ℤ × ℤ) (hq : Odd (q.1 + q.2)) : DataSite Lx Ly :=
  ⟨(a.1.1 + (q.1 : ZMod Lx), a.1.2 + (q.2 : ZMod Ly)), by
    rw [isDataSite_def]
    dsimp only
    rw [Nat.even_iff]
    have ha := Nat.odd_iff.mp a.2
    have hq' := Int.odd_iff.mp hq
    have hx1 : ((a.1.1 + (q.1 : ZMod Lx)).val : ℤ) % 2 =
        ((a.1.1.val : ℤ) + ((q.1 : ZMod Lx).val : ℤ)) % 2 := by
      have := zmod_val_add_mod_two hLx a.1.1 (q.1 : ZMod Lx); omega
    have hx2 := zmod_val_intCast_mod_two hLx q.1
    have hy1 : ((a.1.2 + (q.2 : ZMod Ly)).val : ℤ) % 2 =
        ((a.1.2.val : ℤ) + ((q.2 : ZMod Ly).val : ℤ)) % 2 := by
      have := zmod_val_add_mod_two hLy a.1.2 (q.2 : ZMod Ly); omega
    have hy2 := zmod_val_intCast_mod_two hLy q.2
    omega⟩

@[simp, grind =]
theorem coe_translateAncillaByOffset {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly)
    (a : AncillaSite Lx Ly) (q : ℤ × ℤ) (hq : Odd (q.1 + q.2)) :
    (translateAncillaByOffset hLx hLy a q hq).1 =
      (a.1.1 + (q.1 : ZMod Lx), a.1.2 + (q.2 : ZMod Ly)) := rfl

/-- Translated support `a + P(W)` as a finite set of data sites on `ZMod Lx × ZMod Ly`. -/
@[expose]
def translatedSupport (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (a : AncillaSite Lx Ly) : Finset (DataSite Lx Ly) :=
  (supportPattern W).attach.image fun q ↦
    translateAncillaByOffset hLx hLy a q.1 (odd_sum_of_mem_supportPattern q.2)

theorem translatedSupport_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (a : AncillaSite Lx Ly) :
    translatedSupport Lx Ly hLx hLy W a =
      (supportPattern W).attach.image fun q ↦
        translateAncillaByOffset hLx hLy a q.1 (odd_sum_of_mem_supportPattern q.2) := rfl

@[simp, grind =]
theorem mem_translatedSupport_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {hLx : Even Lx} {hLy : Even Ly}
    {W : DirectionWord} {a : AncillaSite Lx Ly} {d : DataSite Lx Ly} :
    d ∈ translatedSupport Lx Ly hLx hLy W a ↔
      ∃ q ∈ supportPattern W,
        (a.1.1 + (q.1 : ZMod Lx), a.1.2 + (q.2 : ZMod Ly)) = d.1 := by
  simp only [translatedSupport, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨q, hq, hd⟩ ↦ ⟨q, hq, congrArg Subtype.val hd⟩,
    fun ⟨q, hq, hd⟩ ↦ ⟨q, hq, Subtype.ext hd⟩⟩

/-- For any nonempty direction word `W ≠ []`, the union of translated check supports `a + P(W)`
over all ancilla anchors `a : AncillaSite Lx Ly` covers the entire data lattice `DataSite Lx Ly`. -/
theorem biUnion_translatedSupport_eq_univ {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) {W : DirectionWord} (hW : W ≠ []) :
    Finset.univ.biUnion (translatedSupport Lx Ly hLx hLy W) = Finset.univ := by
  have hw : 0 < W.length := List.length_pos_iff.mpr hW
  let q₀ := routeOffset W 0
  have hq₀_mem : q₀ ∈ supportPattern W := mem_supportPattern_iff.mpr ⟨0, hw, rfl⟩
  have hq₀_odd : Odd (q₀.1 + q₀.2) := odd_routeOffset_sum W hw
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_translatedSupport_iff]
  let a : AncillaSite Lx Ly :=
    ⟨(d.1.1 - (q₀.1 : ZMod Lx), d.1.2 - (q₀.2 : ZMod Ly)), by
      rw [isAncillaSite_def]
      dsimp only
      rw [Nat.odd_iff]
      have hd := Nat.even_iff.mp d.2
      have hq := Int.odd_iff.mp hq₀_odd
      have hx1 := zmod_val_sub_mod_two hLx d.1.1 (q₀.1 : ZMod Lx)
      have hx2 := zmod_val_intCast_mod_two hLx q₀.1
      have hy1 := zmod_val_sub_mod_two hLy d.1.2 (q₀.2 : ZMod Ly)
      have hy2 := zmod_val_intCast_mod_two hLy q₀.2
      omega⟩
  exact ⟨a, q₀, hq₀_mem, Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)⟩

/-- Binary parity-check row anchored at ancilla `a` obtained by summing the mod-2 indicator
vectors along all steps `j : Fin W.length` of `W`. -/
def routeCheckRow (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (a : AncillaSite Lx Ly) : DataSite Lx Ly → ZMod 2 :=
  ∑ j : Fin W.length,
    Pi.single (translateAncillaByOffset hLx hLy a (routeOffset W j)
      (odd_routeOffset_sum W j.isLt)) 1

theorem routeCheckRow_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (a : AncillaSite Lx Ly) :
    routeCheckRow Lx Ly hLx hLy W a =
      ∑ j : Fin W.length,
        Pi.single (translateAncillaByOffset hLx hLy a (routeOffset W j)
          (odd_routeOffset_sum W j.isLt)) 1 := by rfl

@[simp, grind =]
theorem routeCheckRow_apply (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (a : AncillaSite Lx Ly) (d : DataSite Lx Ly) :
    routeCheckRow Lx Ly hLx hLy W a d =
      ∑ j : Fin W.length,
        if (a.1.1 + ((routeOffset W j).1 : ZMod Lx),
            a.1.2 + ((routeOffset W j).2 : ZMod Ly)) = d.1 then 1 else 0 := by
  rw [routeCheckRow_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.single_apply]
  by_cases h₁ : d = translateAncillaByOffset hLx hLy a (routeOffset W j)
      (odd_routeOffset_sum W j.isLt) <;>
    by_cases h₂ : (a.1.1 + ((routeOffset W j).1 : ZMod Lx),
        a.1.2 + ((routeOffset W j).2 : ZMod Ly)) = d.1
  · rw [ite_eq_left h₁, ite_eq_left h₂]
  · exact absurd (congrArg Subtype.val h₁.symm) h₂
  · exact absurd (Subtype.ext h₂.symm) h₁
  · rw [ite_eq_right h₁, ite_eq_right h₂]

/-- Dot product of two `routeCheckRow` vectors expressed as a double sum over route steps. -/
theorem routeCheckRow_dotProduct (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (a b : AncillaSite Lx Ly) :
    routeCheckRow Lx Ly hLx hLy W a ⬝ᵥ routeCheckRow Lx Ly hLx hLy W b =
      ∑ i : Fin W.length, ∑ j : Fin W.length,
        if (((routeOffset W i).1 - (routeOffset W j).1 : ℤ) : ZMod Lx) = b.1.1 - a.1.1 ∧
           (((routeOffset W i).2 - (routeOffset W j).2 : ℤ) : ZMod Ly) = b.1.2 - a.1.2
        then (1 : ZMod 2) else 0 := by
  rw [routeCheckRow_def, routeCheckRow_def, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [single_dotProduct, one_mul, Pi.single_apply]
  have heq :
      (translateAncillaByOffset hLx hLy a (routeOffset W i) (odd_routeOffset_sum W i.isLt) =
        translateAncillaByOffset hLx hLy b (routeOffset W j) (odd_routeOffset_sum W j.isLt)) ↔
      ((((routeOffset W i).1 - (routeOffset W j).1 : ℤ) : ZMod Lx) = b.1.1 - a.1.1 ∧
        (((routeOffset W i).2 - (routeOffset W j).2 : ℤ) : ZMod Ly) = b.1.2 - a.1.2) := by
    rw [Subtype.ext_iff, coe_translateAncillaByOffset, coe_translateAncillaByOffset,
      Prod.ext_iff, Int.cast_sub, Int.cast_sub]
    dsimp only
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨sub_eq_sub_iff_add_eq_add.mpr ?_, sub_eq_sub_iff_add_eq_add.mpr ?_⟩
      · rw [add_comm ((routeOffset W i).1 : ZMod Lx), hx, add_comm]
      · rw [add_comm ((routeOffset W i).2 : ZMod Ly), hy, add_comm]
    · rintro ⟨hx, hy⟩
      have hx' := sub_eq_sub_iff_add_eq_add.mp hx
      have hy' := sub_eq_sub_iff_add_eq_add.mp hy
      exact ⟨by rw [add_comm a.1.1, hx', add_comm], by rw [add_comm a.1.2, hy', add_comm]⟩
  by_cases h₁ : translateAncillaByOffset hLx hLy a (routeOffset W i)
      (odd_routeOffset_sum W i.isLt) =
      translateAncillaByOffset hLx hLy b (routeOffset W j) (odd_routeOffset_sum W j.isLt) <;>
    by_cases h₂ : (((routeOffset W i).1 - (routeOffset W j).1 : ℤ) : ZMod Lx) = b.1.1 - a.1.1 ∧
      (((routeOffset W i).2 - (routeOffset W j).2 : ℤ) : ZMod Ly) = b.1.2 - a.1.2
  · rw [ite_eq_left h₁, ite_eq_left h₂]
  · exact absurd (heq.mp h₁) h₂
  · exact absurd (heq.mpr h₂) h₁
  · rw [ite_eq_right h₁, ite_eq_right h₂]

/-- Parity-check row anchored at ancilla `a` given by the binary indicator of
`translatedSupport`. -/
def patternCheckRow (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (a : AncillaSite Lx Ly) : DataSite Lx Ly → ZMod 2 :=
  fun d ↦ if d ∈ translatedSupport Lx Ly hLx hLy W a then 1 else 0

theorem patternCheckRow_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (a : AncillaSite Lx Ly) :
    patternCheckRow Lx Ly hLx hLy W a =
      fun d ↦ if d ∈ translatedSupport Lx Ly hLx hLy W a then 1 else 0 := by rfl

@[simp, grind =]
theorem patternCheckRow_apply (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (a : AncillaSite Lx Ly) (d : DataSite Lx Ly) :
    patternCheckRow Lx Ly hLx hLy W a d =
      if d ∈ translatedSupport Lx Ly hLx hLy W a then 1 else 0 := by rfl

/-- When the torus reductions of `routeOffsets W` are pairwise distinct, the mod-2 step-sum row
`routeCheckRow` agrees with the set-indicator row `patternCheckRow`. -/
theorem routeCheckRow_eq_patternCheckRow (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (a : AncillaSite Lx Ly)
    (hnodup : ((routeOffsets W).map
      (fun q : ℤ × ℤ ↦ ((q.1 : ZMod Lx), (q.2 : ZMod Ly)))).Nodup) :
    routeCheckRow Lx Ly hLx hLy W a = patternCheckRow Lx Ly hLx hLy W a := by
  let π : ℤ × ℤ → ZMod Lx × ZMod Ly := fun q ↦ ((q.1 : ZMod Lx), (q.2 : ZMod Ly))
  let g : Fin W.length → DataSite Lx Ly := fun j ↦
    translateAncillaByOffset hLx hLy a (routeOffset W j) (odd_routeOffset_sum W j.isLt)
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ hj
    have hval : π (routeOffset W j₁) = π (routeOffset W j₂) := by
      have h1 := congrArg (fun d : DataSite Lx Ly ↦ d.1.1) hj
      have h2 := congrArg (fun d : DataSite Lx Ly ↦ d.1.2) hj
      simp only [g, coe_translateAncillaByOffset] at h1 h2
      exact Prod.ext (add_left_cancel h1) (add_left_cancel h2)
    have hmap : (routeOffsets W).map π =
        (List.range W.length).map (fun k ↦ π (routeOffset W k)) := by
      rw [routeOffsets_def, List.map_map]; rfl
    rw [hmap] at hnodup
    exact Fin.ext ((hnodup.getElem_inj_iff (i := j₁.1) (j := j₂.1)
      (hi := by simp) (hj := by simp)).mp (by simpa using hval))
  have himg : Finset.univ.image g = translatedSupport Lx Ly hLx hLy W a := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_translatedSupport_iff,
      mem_supportPattern_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨routeOffset W j, ⟨j.1, j.2, rfl⟩, congrArg Subtype.val hj⟩,
      fun ⟨q, ⟨j, hj, hqj⟩, hd⟩ ↦ ⟨⟨j, hj⟩, Subtype.ext (by simpa [g, hqj] using hd)⟩⟩
  ext d
  rw [routeCheckRow_def, patternCheckRow_apply, ← himg, Finset.sum_apply]
  change (∑ j : Fin W.length, (Pi.single (g j) (1 : ZMod 2) : DataSite Lx Ly → ZMod 2) d) =
    if d ∈ Finset.univ.image g then 1 else 0
  simp only [Pi.single_apply]
  split_ifs with hd
  · obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : g j₀ ≠ g j := fun h ↦ hj (hg_inj h).symm
      simp [hne]
    · exact fun hj0 ↦ absurd (Finset.mem_univ j₀) hj0
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : d ≠ g j := fun h ↦ hd (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ j))
    simp [hne]

/-- Ancilla sites assigned to measure `X`-type stabilizers under layout `α`. -/
abbrev AncillaXSite (Lx Ly : ℕ) (α : TorusLayout Lx Ly) :=
  {a : AncillaSite Lx Ly // α a = PauliType.X}

/-- Ancilla sites assigned to measure `Z`-type stabilizers under layout `α`. -/
abbrev AncillaZSite (Lx Ly : ℕ) (α : TorusLayout Lx Ly) :=
  {a : AncillaSite Lx Ly // α a = PauliType.Z}

/-- Binary `X`-check matrix `H_X` of the directional code for word `W` and layout `α`. -/
def hxMatrix (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (α : TorusLayout Lx Ly) :
    Matrix (AncillaXSite Lx Ly α) (DataSite Lx Ly) (ZMod 2) :=
  Matrix.of fun a d ↦ routeCheckRow Lx Ly hLx hLy W a.1 d

/-- Binary `Z`-check matrix `H_Z` of the directional code for word `W` and layout `α`. -/
def hzMatrix (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (α : TorusLayout Lx Ly) :
    Matrix (AncillaZSite Lx Ly α) (DataSite Lx Ly) (ZMod 2) :=
  Matrix.of fun b d ↦ routeCheckRow Lx Ly hLx hLy W b.1 d

theorem hxMatrix_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (α : TorusLayout Lx Ly) :
    hxMatrix Lx Ly hLx hLy W α =
      Matrix.of fun a d ↦ routeCheckRow Lx Ly hLx hLy W a.1 d := by rfl

theorem hzMatrix_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (α : TorusLayout Lx Ly) :
    hzMatrix Lx Ly hLx hLy W α =
      Matrix.of fun b d ↦ routeCheckRow Lx Ly hLx hLy W b.1 d := by rfl

@[simp, grind =]
theorem hxMatrix_apply (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (α : TorusLayout Lx Ly)
    (a : AncillaXSite Lx Ly α) (d : DataSite Lx Ly) :
    hxMatrix Lx Ly hLx hLy W α a d = routeCheckRow Lx Ly hLx hLy W a.1 d := by rfl

@[simp, grind =]
theorem hzMatrix_apply (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (W : DirectionWord) (α : TorusLayout Lx Ly)
    (b : AncillaZSite Lx Ly α) (d : DataSite Lx Ly) :
    hzMatrix Lx Ly hLx hLy W α b d = routeCheckRow Lx Ly hLx hLy W b.1 d := by rfl

/-- A torus layout `α` is CSS-commuting for direction word `W` when `H_X * H_Zᵀ = 0` over
`ZMod 2`. -/
def IsCommutingTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly) : Prop :=
  hxMatrix Lx Ly hLx hLy W α * (hzMatrix Lx Ly hLx hLy W α)ᵀ = 0

theorem isCommutingTorusLayout_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy W α ↔
      hxMatrix Lx Ly hLx hLy W α * (hzMatrix Lx Ly hLx hLy W α)ᵀ = 0 := by rfl

instance instDecidableIsCommutingTorusLayout (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly) :
    Decidable (IsCommutingTorusLayout Lx Ly hLx hLy W α) :=
  decidable_of_iff (hxMatrix Lx Ly hLx hLy W α * (hzMatrix Lx Ly hLx hLy W α)ᵀ = 0)
    (isCommutingTorusLayout_def Lx Ly hLx hLy W α).symm

/-- Row-wise orthogonality characterization of `IsCommutingTorusLayout`. -/
theorem isCommutingTorusLayout_iff_dotProduct (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly) :
    IsCommutingTorusLayout Lx Ly hLx hLy W α ↔
      ∀ (a : AncillaXSite Lx Ly α) (b : AncillaZSite Lx Ly α),
        routeCheckRow Lx Ly hLx hLy W a.1 ⬝ᵥ routeCheckRow Lx Ly hLx hLy W b.1 = 0 := by
  rw [isCommutingTorusLayout_def, ← ext_iff]
  simp [Matrix.mul_apply, dotProduct]

/-- When `routeOffsets W` has no wrap-around collisions on `ZMod Lx × ZMod Ly`, commutation holds
if and only if every `X`-check support and `Z`-check support intersect in an even number of
data qubits. -/
theorem isCommutingTorusLayout_iff_even_inter_card (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hnodup : ((routeOffsets W).map
      (fun q : ℤ × ℤ ↦ ((q.1 : ZMod Lx), (q.2 : ZMod Ly)))).Nodup) :
    IsCommutingTorusLayout Lx Ly hLx hLy W α ↔
      ∀ (a : AncillaXSite Lx Ly α) (b : AncillaZSite Lx Ly α),
        Even (translatedSupport Lx Ly hLx hLy W a.1 ∩
          translatedSupport Lx Ly hLx hLy W b.1).card := by
  rw [isCommutingTorusLayout_iff_dotProduct]
  refine forall₂_congr fun a b ↦ ?_
  rw [routeCheckRow_eq_patternCheckRow Lx Ly hLx hLy W a.1 hnodup,
    routeCheckRow_eq_patternCheckRow Lx Ly hLx hLy W b.1 hnodup]
  have hdot : patternCheckRow Lx Ly hLx hLy W a.1 ⬝ᵥ
      patternCheckRow Lx Ly hLx hLy W b.1 =
      ((translatedSupport Lx Ly hLx hLy W a.1 ∩
        translatedSupport Lx Ly hLx hLy W b.1).card : ZMod 2) := by
    simp only [dotProduct, patternCheckRow_apply]
    have hterm : ∀ d : DataSite Lx Ly,
        (if d ∈ translatedSupport Lx Ly hLx hLy W a.1 then (1 : ZMod 2) else 0) *
          (if d ∈ translatedSupport Lx Ly hLx hLy W b.1 then (1 : ZMod 2) else 0) =
          if d ∈ translatedSupport Lx Ly hLx hLy W a.1 ∩
            translatedSupport Lx Ly hLx hLy W b.1 then 1 else 0 := by
      intro d
      by_cases ha : d ∈ translatedSupport Lx Ly hLx hLy W a.1 <;>
        by_cases hb : d ∈ translatedSupport Lx Ly hLx hLy W b.1 <;>
        simp [ha, hb]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hdot, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- The binary `InformationTheory.CSSCode` associated with direction word `W` and commuting
layout `α` on the checkerboard torus `ZMod Lx × ZMod Ly`. -/
def directionalCSSCode (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    CSSCode (ZMod 2) (AncillaXSite Lx Ly α) (AncillaZSite Lx Ly α) (DataSite Lx Ly) where
  hX := hxMatrix Lx Ly hLx hLy W α
  hZ := hzMatrix Lx Ly hLx hLy W α
  comm := hcomm

theorem directionalCSSCode_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    directionalCSSCode Lx Ly hLx hLy W α hcomm =
      ⟨hxMatrix Lx Ly hLx hLy W α, hzMatrix Lx Ly hLx hLy W α,
        (isCommutingTorusLayout_def Lx Ly hLx hLy W α).mp hcomm⟩ := by rfl

@[simp, grind =]
theorem directionalCSSCode_hX (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    (directionalCSSCode Lx Ly hLx hLy W α hcomm).hX = hxMatrix Lx Ly hLx hLy W α := by rfl

@[simp, grind =]
theorem directionalCSSCode_hZ (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (W : DirectionWord) (α : TorusLayout Lx Ly)
    (hcomm : IsCommutingTorusLayout Lx Ly hLx hLy W α) :
    (directionalCSSCode Lx Ly hLx hLy W α hcomm).hZ = hzMatrix Lx Ly hLx hLy W α := by rfl

private def diagShiftAncilla (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : Even Lx) (hLy : Even Ly)
    (a : AncillaSite Lx Ly) : AncillaSite Lx Ly :=
  ⟨(a.1.1 + 1, a.1.2 + 1), by
    rw [isAncillaSite_def]
    dsimp only
    rw [Nat.odd_iff]
    have ha := Nat.odd_iff.mp a.2
    have hx1 := zmod_val_add_mod_two hLx a.1.1 1
    have hx2 := zmod_val_one_mod_two hLx
    have hy1 := zmod_val_add_mod_two hLy a.1.2 1
    have hy2 := zmod_val_one_mod_two hLy
    omega⟩

private lemma diagShiftAncilla_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    Function.Injective (diagShiftAncilla Lx Ly hLx hLy) := by
  intro a b h; ext
  · exact add_right_cancel (congrArg (fun p : AncillaSite Lx Ly ↦ p.1.1) h)
  · exact add_right_cancel (congrArg (fun p : AncillaSite Lx Ly ↦ p.1.2) h)

private lemma rowAlternating_diagShiftAncilla_eq_X_iff (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (a : AncillaSite Lx Ly) :
    rowAlternatingLayout Lx Ly (diagShiftAncilla Lx Ly hLx hLy a) = PauliType.X ↔
      rowAlternatingLayout Lx Ly a = PauliType.Z := by
  rw [rowAlternatingLayout_eq_X_iff, rowAlternatingLayout_eq_Z_iff, Nat.odd_iff]
  have hy1 := zmod_val_add_mod_two hLy a.1.2 1
  have hy2 := zmod_val_one_mod_two hLy
  simp only [diagShiftAncilla, Nat.even_iff]; omega

private lemma rowAlternating_diagShiftAncilla_eq_Z_iff (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) (a : AncillaSite Lx Ly) :
    rowAlternatingLayout Lx Ly (diagShiftAncilla Lx Ly hLx hLy a) = PauliType.Z ↔
      rowAlternatingLayout Lx Ly a = PauliType.X := by
  rw [← PauliType.ne_X_iff_eq_Z, ← PauliType.ne_Z_iff_eq_X]
  exact not_congr (rowAlternating_diagShiftAncilla_eq_X_iff Lx Ly hLx hLy a)

/-- Under the row-alternating layout on an even-dimension torus, there are `(Lx * Ly) / 4`
`X`-type ancillas. -/
theorem card_ancillaXSite_rowAlternating (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    Fintype.card (AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly)) = (Lx * Ly) / 4 := by
  let fX : AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly) →
      AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly) := fun a ↦
    ⟨diagShiftAncilla Lx Ly hLx hLy a.1,
      (rowAlternating_diagShiftAncilla_eq_Z_iff Lx Ly hLx hLy a.1).mpr a.2⟩
  let fZ : AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly) →
      AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly) := fun a ↦
    ⟨diagShiftAncilla Lx Ly hLx hLy a.1,
      (rowAlternating_diagShiftAncilla_eq_X_iff Lx Ly hLx hLy a.1).mpr a.2⟩
  have hle₁ : Fintype.card (AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly)) ≤
      Fintype.card (AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly)) :=
    Fintype.card_le_of_injective fX fun a b h ↦
      Subtype.ext (diagShiftAncilla_injective Lx Ly hLx hLy (congrArg Subtype.val h))
  have hle₂ : Fintype.card (AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly)) ≤
      Fintype.card (AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly)) :=
    Fintype.card_le_of_injective fZ fun a b h ↦
      Subtype.ext (diagShiftAncilla_injective Lx Ly hLx hLy (congrArg Subtype.val h))
  have hc := Fintype.card_subtype_compl
    (fun a : AncillaSite Lx Ly ↦ rowAlternatingLayout Lx Ly a = PauliType.X)
  have heq : Fintype.card {a : AncillaSite Lx Ly //
      ¬ (rowAlternatingLayout Lx Ly a = PauliType.X)} =
      Fintype.card (AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly)) :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ PauliType.ne_X_iff_eq_Z _)
  have hle_anc := Fintype.card_subtype_le
    (fun a : AncillaSite Lx Ly ↦ rowAlternatingLayout Lx Ly a = PauliType.X)
  change Fintype.card {a : AncillaSite Lx Ly //
    ¬ (rowAlternatingLayout Lx Ly a = PauliType.X)} =
    Fintype.card (AncillaSite Lx Ly) -
      Fintype.card (AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly)) at hc
  change Fintype.card (AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly)) ≤
    Fintype.card (AncillaSite Lx Ly) at hle_anc
  rw [card_ancillaSite Lx Ly hLx hLy] at hle_anc
  rw [heq, card_ancillaSite Lx Ly hLx hLy] at hc
  obtain ⟨mx, hmx⟩ := even_iff_exists_two_mul.mp hLx
  obtain ⟨my, hmy⟩ := even_iff_exists_two_mul.mp hLy
  have hmul : Lx * Ly = 4 * (mx * my) := by rw [hmx, hmy]; ring
  rw [hmul] at hle_anc hc ⊢
  omega

/-- Under the row-alternating layout on an even-dimension torus, there are `(Lx * Ly) / 4`
`Z`-type ancillas. -/
theorem card_ancillaZSite_rowAlternating (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    Fintype.card (AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly)) = (Lx * Ly) / 4 := by
  let fX : AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly) →
      AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly) := fun a ↦
    ⟨diagShiftAncilla Lx Ly hLx hLy a.1,
      (rowAlternating_diagShiftAncilla_eq_Z_iff Lx Ly hLx hLy a.1).mpr a.2⟩
  let fZ : AncillaZSite Lx Ly (rowAlternatingLayout Lx Ly) →
      AncillaXSite Lx Ly (rowAlternatingLayout Lx Ly) := fun a ↦
    ⟨diagShiftAncilla Lx Ly hLx hLy a.1,
      (rowAlternating_diagShiftAncilla_eq_X_iff Lx Ly hLx hLy a.1).mpr a.2⟩
  have hle₁ := Fintype.card_le_of_injective fX fun a b h ↦
    Subtype.ext (diagShiftAncilla_injective Lx Ly hLx hLy (congrArg Subtype.val h))
  have hle₂ := Fintype.card_le_of_injective fZ fun a b h ↦
    Subtype.ext (diagShiftAncilla_injective Lx Ly hLx hLy (congrArg Subtype.val h))
  have hx := card_ancillaXSite_rowAlternating Lx Ly hLx hLy
  omega

theorem card_ancillaXSite_rowAlternating_two_mul (mx my : ℕ) [NeZero mx] [NeZero my] :
    Fintype.card (AncillaXSite (2 * mx) (2 * my) (rowAlternatingLayout (2 * mx) (2 * my))) =
      mx * my := by
  rw [card_ancillaXSite_rowAlternating (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my)]
  have hmul : 2 * mx * (2 * my) = 4 * (mx * my) := by ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

theorem card_ancillaZSite_rowAlternating_two_mul (mx my : ℕ) [NeZero mx] [NeZero my] :
    Fintype.card (AncillaZSite (2 * mx) (2 * my) (rowAlternatingLayout (2 * mx) (2 * my))) =
      mx * my := by
  rw [card_ancillaZSite_rowAlternating (2 * mx) (2 * my) (even_two_mul mx) (even_two_mul my)]
  have hmul : 2 * mx * (2 * my) = 4 * (mx * my) := by ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

/-! ### Worked example: `W = NE^2N` on `ZMod 8 × ZMod 6` -/

/-- Route offset list `[(0, 1), (1, 2), (3, 2), (4, 3)]` for `W = NE^2N`. -/
theorem example_NE2N_routeOffsets :
    routeOffsets wordNE2N = [(0, 1), (1, 2), (3, 2), (4, 3)] := by decide

/-- On `ZMod 8 × ZMod 6`, the row-alternating layout commutes for `W = NE^2N`. -/
theorem example_NE2N_rowAlternating_commutes_8_6 :
    IsCommutingTorusLayout 8 6 (by decide) (by decide) wordNE2N (rowAlternatingLayout 8 6) := by
  rw [isCommutingTorusLayout_iff_dotProduct]
  intro a b
  rw [routeCheckRow_dotProduct]
  have ha := Nat.even_iff.mp ((rowAlternatingLayout_eq_X_iff 8 6 a.1).mp a.2)
  have hb := Nat.odd_iff.mp ((rowAlternatingLayout_eq_Z_iff 8 6 b.1).mp b.2)
  have hsub := zmod_val_sub_mod_two (n := 6) (by decide) b.1.1.2 a.1.1.2
  have hodd : (b.1.1.2 - a.1.1.2).val % 2 = 1 := by omega
  generalize b.1.1.1 - a.1.1.1 = dx
  generalize b.1.1.2 - a.1.1.2 = dy at hodd ⊢
  revert hodd
  fin_cases dx <;> fin_cases dy <;> decide

/-- Concrete `[[24, k]]` directional CSS code instance for `W = NE^2N` on `ZMod 8 × ZMod 6` with
row alternation. -/
def exampleCSSCodeNE2N86 :
    CSSCode (ZMod 2)
      (AncillaXSite 8 6 (rowAlternatingLayout 8 6))
      (AncillaZSite 8 6 (rowAlternatingLayout 8 6))
      (DataSite 8 6) :=
  directionalCSSCode 8 6 (by decide) (by decide) wordNE2N (rowAlternatingLayout 8 6)
    example_NE2N_rowAlternating_commutes_8_6

/-- Anchor ancilla `a = (1, 0)` on `ZMod 8 × ZMod 6`. -/
@[expose] def exampleAnchor86 : AncillaSite 8 6 := ⟨(1, 0), by decide⟩

theorem exampleAnchor86_rowAlternating :
    rowAlternatingLayout 8 6 exampleAnchor86 = PauliType.X := by decide

/-- Translated support of `a = (1, 0)` for `W = NE^2N` on `ZMod 8 × ZMod 6`, projected to
`ZMod 8 × ZMod 6`. -/
theorem example_NE2N_translatedSupport_8_6 :
    (translatedSupport 8 6 (by decide) (by decide) wordNE2N exampleAnchor86).image
      Subtype.val = {(1, 1), (2, 2), (4, 2), (5, 3)} := by decide

/-- Lexicographic data-qubit column indices `{4, 9, 10, 14}` for `a + P(NE^2N)` at `a = (1, 0)`
on `ZMod 8 × ZMod 6`. -/
theorem example_NE2N_lexDataIndices_8_6 :
    (translatedSupport 8 6 (by decide) (by decide) wordNE2N exampleAnchor86).image
      (dataSiteIndex 8) = {4, 9, 10, 14} := by decide

/-- Parity-check row `h_a = e_4 + e_9 + e_10 + e_14` contributed by `a = (1, 0)` for `W = NE^2N`
on `ZMod 8 × ZMod 6`. -/
theorem example_NE2N_routeCheckRow_8_6 :
    routeCheckRow 8 6 (by decide) (by decide) wordNE2N exampleAnchor86 =
      Pi.single ⟨(1, 1), by decide⟩ 1 + Pi.single ⟨(2, 2), by decide⟩ 1 +
        Pi.single ⟨(4, 2), by decide⟩ 1 + Pi.single ⟨(5, 3), by decide⟩ 1 := by
  ext d
  rw [routeCheckRow_apply]
  simp only [Pi.add_apply, Pi.single_apply]
  rcases d with ⟨⟨x, y⟩, hd⟩
  fin_cases x <;> fin_cases y <;> revert hd <;> decide

end Papers.arxiv_2602_19057
