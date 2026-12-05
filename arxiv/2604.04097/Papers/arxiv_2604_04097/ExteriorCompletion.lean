module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.GridCurves
import Mathlib.Tactic.FinCases

/-!
# Exterior 3-Signotope Completion and Theorem 1 (Pseudoline Characterization)

This module formalizes the exterior 3-signotope completion `completeSignotopeChi` and
`completeArrangement` of an admissible 2D USO with linear extensions of `bluePrec` and `redPrec`,
yielding the reverse direction and full equivalence of **Theorem 1**
(`\label{thm:felsnerGaertnerTschirschnitz}`, pseudoline part) from Section 2.2 (lines 173–195)
of Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Source correspondence

* Section 2, lines 143–145 & lines 173–195:
  `completeSignotopeChi`, `isSignotope_completeSignotopeChi`, `completeArrangement`,
  `completeArrangement_gridIso`, `exists_blockColoredArrangement_isGridIso`,
  `isAdmissibleUSO_iff_exists_blockColoredArrangement_isGridIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-- File-local decidability instance for `AdjInDim`. -/
local instance instDecidableAdjInDimExteriorCompletion {r : ℕ} (i : Fin r) (u v : Fin r → ℕ) :
    Decidable (AdjInDim i u v) :=
  inferInstanceAs (Decidable (u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j))
/-- File-local decidability instance for `GridAdj`. -/
local instance instDecidableGridAdjExteriorCompletion {r : ℕ} (u v : Fin r → ℕ) :
    Decidable (GridAdj u v) := inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v))

/-! ### 4. Exterior 3-signotope completion `completeSignotopeChi` -/
private lemma mem_filter_iff_lt_card {B : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hbij : Set.BijOn f (B : Set ℕ) (range n : Set ℕ)) {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ a ∈ B, ∀ b ∈ B, f a < f b → P b → P a) {a : ℕ} (ha : a ∈ B) :
    P a ↔ f a < #{x ∈ B | P x} := by
  let S := ({x ∈ B | P x}).image f
  have hcard : #S = #{x ∈ B | P x} :=
    card_image_of_injOn (hbij.2.1.mono fun _ hx ↦ (mem_filter.mp hx).1)
  have hS_sub : S ⊆ range #S := fun y hy ↦ by
    rw [mem_range]; by_contra hle; push Not at hle
    have hsub : range y ⊆ S.erase y := fun x hx ↦ by
      have hxy := mem_range.mp hx; rcases mem_image.mp hy with ⟨b, hb, rfl⟩
      rcases mem_filter.mp hb with ⟨hbB, hbP⟩
      rcases hbij.2.2 (mem_range.mpr (hxy.trans (mem_range.mp (hbij.1 hbB)))) with ⟨a', ha'B, ha'x⟩
      exact mem_erase.mpr ⟨ne_of_lt hxy, mem_image.mpr
        ⟨a', mem_filter.mpr ⟨ha'B, hdown a' ha'B b hbB (ha'x ▸ hxy) hbP⟩, ha'x⟩⟩
    have := card_le_card hsub; have := card_erase_of_mem hy
    have : 0 < #S := card_pos.mpr ⟨y, hy⟩; rw [card_range] at *; omega
  rw [← hcard, ← mem_range, ← eq_of_subset_of_card_le hS_sub (by rw [card_range]), mem_image]
  exact ⟨fun hP ↦ ⟨a, mem_filter.mpr ⟨ha, hP⟩, rfl⟩,
    fun ⟨b, hb, hfb⟩ ↦ (hbij.2.1 (mem_filter.mp hb).1 ha hfb) ▸ (mem_filter.mp hb).2⟩
private lemma between_sep_card {B : Finset ℕ} {f : ℕ → ℕ}
    (hbij : Set.BijOn f (B : Set ℕ) (range #B : Set ℕ))
    {P₁₂ P₂₃ P₁₃ : ℕ → Prop} [DecidablePred P₁₂] [DecidablePred P₂₃] [DecidablePred P₁₃]
    (htr : ∀ c ∈ B, P₁₂ c → P₂₃ c → P₁₃ c) (hcov : ∀ c ∈ B, P₁₃ c → P₁₂ c ∨ P₂₃ c)
    (h₁₂ : ∀ c ∈ B, P₁₂ c ↔ f c < #{x ∈ B | P₁₂ x})
    (h₂₃ : ∀ c ∈ B, P₂₃ c ↔ f c < #{x ∈ B | P₂₃ x}) :
    min #{x ∈ B | P₁₂ x} #{x ∈ B | P₂₃ x} ≤ #{x ∈ B | P₁₃ x} ∧
      #{x ∈ B | P₁₃ x} ≤ max #{x ∈ B | P₁₂ x} #{x ∈ B | P₂₃ x} := by
  have hcard_lt {k : ℕ} (hk : k ≤ #B) : #{x ∈ B | f x < k} = k := by
    rw [← card_image_of_injOn (hbij.2.1.mono fun _ hx ↦ (mem_filter.mp hx).1)]
    suffices ({x ∈ B | f x < k}).image f = range k by rw [this, card_range]
    ext y; simp only [mem_image, mem_filter, mem_range]
    exact ⟨fun ⟨_, ⟨_, h⟩, e⟩ ↦ e ▸ h, fun hy ↦
      let ⟨x, hx, e⟩ := hbij.2.2 (mem_range.mpr (hy.trans_le hk)); ⟨x, ⟨hx, e ▸ hy⟩, e⟩⟩
  have hm₁₂ := card_filter_le B P₁₂; have hm₂₃ := card_filter_le B P₂₃
  refine ⟨hcard_lt (min_le_left _ _ |>.trans hm₁₂) ▸ card_le_card fun c hc ↦ ?_,
    hcard_lt (max_le hm₁₂ hm₂₃) ▸ card_le_card fun c hc ↦ ?_⟩
  · rcases mem_filter.mp hc with ⟨hcB, h⟩; exact mem_filter.mpr ⟨hcB, htr c hcB
      ((h₁₂ c hcB).mpr (lt_of_lt_of_le h (min_le_left _ _)))
      ((h₂₃ c hcB).mpr (lt_of_lt_of_le h (min_le_right _ _)))⟩
  · rcases mem_filter.mp hc with ⟨hcB, hP⟩; exact mem_filter.mpr ⟨hcB, (hcov c hcB hP).elim
      (fun h1 ↦ lt_of_lt_of_le ((h₁₂ c hcB).mp h1) (le_max_left _ _))
      (fun h2 ↦ lt_of_lt_of_le ((h₂₃ c hcB).mp h2) (le_max_right _ _))⟩
/-- Inverse curve index of a pseudoline label $x$ under $L : \mathrm{Fin}\ n \to \mathbb{N}$. -/
noncomputable def invLabel {n : ℕ} (L : Fin n → ℕ) (x : ℕ) : ℕ := by
  classical exact ((univ.filter fun i : Fin n ↦ L i = x).image Fin.val).sum id
theorem invLabel_apply {n : ℕ} {L : Fin n → ℕ} (hinj : Function.Injective L) (i : Fin n) :
    invLabel L (L i) = i.1 := by
  classical
  have hset : (univ.filter fun j : Fin n ↦ L j = L i) = {i} := by ext j; simp [hinj.eq_iff]
  unfold invLabel; rw [hset, image_singleton, sum_singleton, id]
theorem exists_invLabel {n : ℕ} {L : Fin n → ℕ} {B : Finset ℕ}
    (hBij : Set.BijOn L Set.univ (B : Set ℕ)) {x : ℕ} (hx : x ∈ B) :
    ∃ i : Fin n, L i = x ∧ invLabel L x = i.1 := by
  rcases hBij.2.2 hx with ⟨i, _, rfl⟩
  exact ⟨i, rfl, invLabel_apply (fun a b h ↦ hBij.2.1 (Set.mem_univ a) (Set.mem_univ b) h) i⟩
/-- Grid row coordinate associated with blue pseudoline label `q` under linear extension `L_B`. -/
noncomputable def blueLabelRow (O : GridOrientation 2) (S₀ : Subgrid 2) {b : ℕ}
    (L_B : Fin b → ℕ) (q : ℕ) : ℕ := blueRowOf O S₀ (invLabel L_B q)
theorem blueLabelRow_def (O : GridOrientation 2) (S₀ : Subgrid 2) {b : ℕ}
    (L_B : Fin b → ℕ) (q : ℕ) :
    blueLabelRow O S₀ L_B q = blueRowOf O S₀ (invLabel L_B q) := rfl
/-- Grid column coordinate associated with red pseudoline label `p` under extension `L_R`. -/
noncomputable def redLabelCol (O : GridOrientation 2) (S₀ : Subgrid 2) {r : ℕ}
    (L_R : Fin r → ℕ) (p : ℕ) : ℕ := redColOf O S₀ (invLabel L_R p)
theorem redLabelCol_def (O : GridOrientation 2) (S₀ : Subgrid 2) {r : ℕ}
    (L_R : Fin r → ℕ) (p : ℕ) :
    redLabelCol O S₀ L_R p = redColOf O S₀ (invLabel L_R p) := rfl
/-- Count of red columns separating blue curve labels `q₁` and `q₂`. -/
noncomputable def blueSepCount (O : GridOrientation 2) (S₀ : Subgrid 2) {b : ℕ}
    (L_B : Fin b → ℕ) (q₁ q₂ : ℕ) : ℕ := by
  classical exact #((S₀.blocks 1).filter fun c ↦
    O.arc ![blueLabelRow O S₀ L_B q₂, c] ![blueLabelRow O S₀ L_B q₁, c])
/-- Complementary count of blue rows separating red curve labels `p₁` and `p₂`. -/
noncomputable def redComplCount (O : GridOrientation 2) (S₀ : Subgrid 2) {r : ℕ}
    (L_R : Fin r → ℕ) (p₁ p₂ : ℕ) : ℕ := by
  classical exact #((S₀.blocks 0).filter fun p ↦
    O.arc ![p, redLabelCol O S₀ L_R p₁] ![p, redLabelCol O S₀ L_R p₂])
/-- Exterior 3-signotope sign map completing an admissible 2D USO $(O, S_0)$ with linear extensions
$L_R$ and $L_B$ outside the grid (Section 2.2, lines 173–195). -/
noncomputable def completeSignotopeChi (O : GridOrientation 2) (S₀ : Subgrid 2) {r b : ℕ}
    (L_R : Fin r → ℕ) (L_B : Fin b → ℕ) (T : Finset ℕ) : Bool := by
  classical
  exact match sortedList T with
  | [x, y, z] =>
    if z ≤ r then decide (redComplCount O S₀ L_R x y < redComplCount O S₀ L_R y z)
    else if y ≤ r then decide (O.arc ![blueLabelRow O S₀ L_B z, redLabelCol O S₀ L_R y]
      ![blueLabelRow O S₀ L_B z, redLabelCol O S₀ L_R x])
    else if x ≤ r then decide (O.arc ![blueLabelRow O S₀ L_B z, redLabelCol O S₀ L_R x]
      ![blueLabelRow O S₀ L_B y, redLabelCol O S₀ L_R x])
    else decide (blueSepCount O S₀ L_B x y ≤ blueSepCount O S₀ L_B y z)
  | _ => false
private lemma completeChi_triple (O : GridOrientation 2) (S₀ : Subgrid 2) {r b : ℕ}
    (L_R : Fin r → ℕ) (L_B : Fin b → ℕ) {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    completeSignotopeChi O S₀ L_R L_B {x, y, z} = by
      classical exact
        if z ≤ r then decide (redComplCount O S₀ L_R x y < redComplCount O S₀ L_R y z)
        else if y ≤ r then decide (O.arc ![blueLabelRow O S₀ L_B z, redLabelCol O S₀ L_R y]
          ![blueLabelRow O S₀ L_B z, redLabelCol O S₀ L_R x])
        else if x ≤ r then decide (O.arc ![blueLabelRow O S₀ L_B z, redLabelCol O S₀ L_R x]
          ![blueLabelRow O S₀ L_B y, redLabelCol O S₀ L_R x])
        else decide (blueSepCount O S₀ L_B x y ≤ blueSepCount O S₀ L_B y z) := by
  unfold completeSignotopeChi; rw [sortedList_triple hxy hyz]
private lemma blueLabel_arc_iff {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r b : ℕ} (hb : #(S₀.blocks 0) = b)
    {L_B : Fin b → ℕ} (hBijB : Set.BijOn L_B Set.univ (blueBlock r b : Set ℕ))
    (hLinB : IsLinearExtensionOf (bluePrec O S₀) L_B) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ∈ blueBlock r b) (hq₂ : q₂ ∈ blueBlock r b) (hqlt : q₁ < q₂) :
    blueLabelRow O S₀ L_B q₁ ∈ S₀.blocks 0 ∧ blueLabelRow O S₀ L_B q₂ ∈ S₀.blocks 0 ∧
      blueLabelRow O S₀ L_B q₁ ≠ blueLabelRow O S₀ L_B q₂ ∧ ∀ c ∈ S₀.blocks 1,
        (O.arc ![blueLabelRow O S₀ L_B q₂, c] ![blueLabelRow O S₀ L_B q₁, c] ↔
          rf O S₀ ![blueLabelRow O S₀ L_B q₁, c] 1 < blueSepCount O S₀ L_B q₁ q₂) ∧
        (O.arc ![blueLabelRow O S₀ L_B q₂, c] ![blueLabelRow O S₀ L_B q₁, c] ↔
          rf O S₀ ![blueLabelRow O S₀ L_B q₂, c] 1 < blueSepCount O S₀ L_B q₁ q₂) := by
  classical
  have hUSO := hAdm.isUSO
  rcases exists_invLabel hBijB hq₁ with ⟨i₁, hL₁, hinv₁⟩
  rcases exists_invLabel hBijB hq₂ with ⟨i₂, hL₂, hinv₂⟩
  have hi₁ : i₁.1 < #(S₀.blocks 0) := hb ▸ i₁.2; have hi₂ : i₂.1 < #(S₀.blocks 0) := hb ▸ i₂.2
  have hne : i₁.1 ≠ i₂.1 := fun e ↦ (ne_of_lt hqlt) (hL₁ ▸ hL₂ ▸ congrArg L_B (Fin.ext e))
  have hno : ¬bluePrec O S₀ i₂.1 i₁.1 := fun hp ↦ lt_asymm hqlt (hL₁ ▸ hL₂ ▸ hLinB.2 i₂ i₁ hp)
  have hr₁ : blueLabelRow O S₀ L_B q₁ = blueRowOf O S₀ i₁.1 := by unfold blueLabelRow; rw [hinv₁]
  have hr₂ : blueLabelRow O S₀ L_B q₂ = blueRowOf O S₀ i₂.1 := by unfold blueLabelRow; rw [hinv₂]
  have hp₁ := hr₁ ▸ hUSO.blueRowOf_mem hi₁; have hp₂ := hr₂ ▸ hUSO.blueRowOf_mem hi₂
  have hp_ne : blueLabelRow O S₀ L_B q₁ ≠ blueLabelRow O S₀ L_B q₂ := by
    rw [hr₁, hr₂]; exact fun e ↦ hne (hUSO.blueRowOf_inj hi₁ hi₂ e)
  have hlt_i (c' : ℕ) (hc' : c' ∈ S₀.blocks 1)
      (harc : O.arc ![blueLabelRow O S₀ L_B q₂, c'] ![blueLabelRow O S₀ L_B q₁, c']) :
      i₁.1 < i₂.1 := by
    rcases lt_or_gt_of_ne hne with h | h; · exact h
    rw [hr₁, hr₂] at harc; exact False.elim <| hno ⟨h, hi₁, _, rfCoord_lt_card O
      (mem_verts_pair (hUSO.blueRowOf_mem hi₂) hc') 1,
      (hUSO.blueCurve_lt_iff_arc_left hi₂ hi₁ hne.symm hc').mpr harc⟩
  refine ⟨hp₁, hp₂, hp_ne, fun c hc ↦ ⟨?_, ?_⟩⟩
  · exact mem_filter_iff_lt_card (hUSO.bijOn_rf_row hp₁) (fun a ha b hb hfab hbP ↦ by
      have hi₁₂ := hlt_i b hb hbP; by_contra haP
      have ha' := (O.not_arc_iff_arc (adjInDim_zero_pair hp_ne.symm a).gridAdj).mp haP
      rw [hr₁, hr₂] at ha' hbP; rw [hr₁] at hfab
      exact O.arc_asymm hbP ((hUSO.blueCurve_lt_iff_arc_left hi₁ hi₂ hne hb).mp <|
        blueCurve_single_crossing hAdm hi₁₂ hi₂ hfab
          (rfCoord_lt_card O (mem_verts_pair (hUSO.blueRowOf_mem hi₁) hb) 1)
          ((hUSO.blueCurve_lt_iff_arc_left hi₁ hi₂ hne ha).mpr ha'))) hc
  · exact mem_filter_iff_lt_card (hUSO.bijOn_rf_row hp₂) (fun a ha b hb hfab hbP ↦ by
      have hi₁₂ := hlt_i b hb hbP; by_contra haP
      have ha' := (O.not_arc_iff_arc (adjInDim_zero_pair hp_ne.symm a).gridAdj).mp haP
      rw [hr₁, hr₂] at ha' hbP; rw [hr₂] at hfab
      exact O.arc_asymm hbP ((hUSO.blueCurve_lt_iff_arc_right hi₁ hi₂ hne hb).mp <|
        blueCurve_single_crossing hAdm hi₁₂ hi₂ hfab
          (rfCoord_lt_card O (mem_verts_pair (hUSO.blueRowOf_mem hi₂) hb) 1)
          ((hUSO.blueCurve_lt_iff_arc_right hi₁ hi₂ hne ha).mpr ha'))) hc
private lemma redLabel_arc_iff {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r : ℕ} (hr : #(S₀.blocks 1) = r)
    {L_R : Fin r → ℕ} (hBijR : Set.BijOn L_R Set.univ (redBlock r : Set ℕ))
    (hLinR : IsLinearExtensionOf (redPrec O S₀) L_R) {p₁ p₂ : ℕ}
    (hp₁ : p₁ ∈ redBlock r) (hp₂ : p₂ ∈ redBlock r) (hplt : p₁ < p₂) :
    redLabelCol O S₀ L_R p₁ ∈ S₀.blocks 1 ∧ redLabelCol O S₀ L_R p₂ ∈ S₀.blocks 1 ∧
      redLabelCol O S₀ L_R p₁ ≠ redLabelCol O S₀ L_R p₂ ∧
      (∀ p ∈ S₀.blocks 0,
        (O.arc ![p, redLabelCol O S₀ L_R p₁] ![p, redLabelCol O S₀ L_R p₂] ↔
          rf O S₀ ![p, redLabelCol O S₀ L_R p₁] 0 < redComplCount O S₀ L_R p₁ p₂) ∧
        (O.arc ![p, redLabelCol O S₀ L_R p₁] ![p, redLabelCol O S₀ L_R p₂] ↔
          rf O S₀ ![p, redLabelCol O S₀ L_R p₂] 0 < redComplCount O S₀ L_R p₁ p₂)) ∧
      (∀ p ∈ S₀.blocks 0,
        (O.arc ![p, redLabelCol O S₀ L_R p₂] ![p, redLabelCol O S₀ L_R p₁] ↔
          redComplCount O S₀ L_R p₁ p₂ ≤ rf O S₀ ![p, redLabelCol O S₀ L_R p₁] 0) ∧
        (O.arc ![p, redLabelCol O S₀ L_R p₂] ![p, redLabelCol O S₀ L_R p₁] ↔
          redComplCount O S₀ L_R p₁ p₂ ≤ rf O S₀ ![p, redLabelCol O S₀ L_R p₂] 0)) := by
  classical
  have hAdm' := (GridIso.swap O S₀).isAdmissibleUSO_iff.mp hAdm
  let L' : Fin r → ℕ := fun i ↦ r + 1 - L_R ⟨r - 1 - i.1, by omega⟩
  have hBij' : Set.BijOn L' Set.univ (blueBlock 0 r : Set ℕ) := by
    refine ⟨fun i _ ↦ ?_, fun i₁ _ i₂ _ hEq ↦ ?_, fun y hy ↦ ?_⟩
    · have := mem_Icc.mp (hBijR.1 (Set.mem_univ ⟨r - 1 - i.1, by omega⟩))
      exact mem_Icc.mpr ⟨by dsimp [L']; omega, by dsimp [L']; omega⟩
    · have hm₁ := mem_Icc.mp (hBijR.1 (Set.mem_univ ⟨r - 1 - i₁.1, by omega⟩))
      have hm₂ := mem_Icc.mp (hBijR.1 (Set.mem_univ ⟨r - 1 - i₂.1, by omega⟩))
      have h := congrArg Fin.val (hBijR.2.1 (Set.mem_univ _) (Set.mem_univ _)
        (show L_R ⟨r - 1 - i₁.1, by omega⟩ = L_R ⟨r - 1 - i₂.1, by omega⟩ by
          dsimp [L'] at hEq; omega))
      exact Fin.ext (by dsimp at h; omega)
    · have hy' := mem_Icc.mp hy
      rcases hBijR.2.2 (show r + 1 - y ∈ (redBlock r : Set ℕ) from mem_Icc.mpr ⟨by omega, by omega⟩)
        with ⟨j, _, hj⟩
      refine ⟨⟨r - 1 - j.1, by omega⟩, Set.mem_univ _, ?_⟩
      dsimp [L']; rw [show (⟨r - 1 - (r - 1 - j.1), by omega⟩ : Fin r) = j from
        Fin.ext (by dsimp; omega), hj]; omega
  have hLin' : IsLinearExtensionOf (bluePrec O.swap S₀.swap) L' := by
    refine ⟨fun a b h ↦ hBij'.2.1 (Set.mem_univ a) (Set.mem_univ b) h, fun i₁ i₂ hprec ↦ ?_⟩
    have hj₁₂ : redPrec O S₀ (r - 1 - i₂.1) (r - 1 - i₁.1) := by
      rw [redPrec_iff_bluePrec_swap (by omega), hr]
      rwa [show r - 1 - (r - 1 - i₁.1) = i₁.1 by omega, show r - 1 - (r - 1 - i₂.1) = i₂.1 by omega]
    have hlt := hLinR.2 ⟨r - 1 - i₂.1, by omega⟩ ⟨r - 1 - i₁.1, by omega⟩ hj₁₂
    have hm₁ := mem_Icc.mp (hBijR.1 (Set.mem_univ ⟨r - 1 - i₁.1, by omega⟩))
    have hm₂ := mem_Icc.mp (hBijR.1 (Set.mem_univ ⟨r - 1 - i₂.1, by omega⟩))
    dsimp [L']; omega
  have hrow_eq (p : ℕ) (hp : p ∈ redBlock r) :
      blueLabelRow O.swap S₀.swap L' (r + 1 - p) = redLabelCol O S₀ L_R p := by
    rcases exists_invLabel hBijR hp with ⟨j, hLj, hinvj⟩
    have hL' : L' ⟨r - 1 - j.1, by omega⟩ = r + 1 - p := by
      dsimp [L']; rw [show (⟨r - 1 - (r - 1 - j.1), by omega⟩ : Fin r) = j from
        Fin.ext (by dsimp; omega), hLj]
    unfold blueLabelRow redLabelCol
    rw [← hL', invLabel_apply hLin'.1, hinvj, redColOf_eq_blueRowOf_swap, hr]
  have hp₁I := mem_Icc.mp hp₁; have hp₂I := mem_Icc.mp hp₂
  have hb := blueLabel_arc_iff hAdm' (r := 0) (b := r) (by simpa using hr) hBij' hLin'
    (show r + 1 - p₂ ∈ blueBlock 0 r from mem_Icc.mpr ⟨by omega, by omega⟩)
    (show r + 1 - p₁ ∈ blueBlock 0 r from mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
  rw [hrow_eq p₂ hp₂, hrow_eq p₁ hp₁] at hb
  have hcnt :
      blueSepCount O.swap S₀.swap L' (r + 1 - p₂) (r + 1 - p₁) = redComplCount O S₀ L_R p₁ p₂ := by
    unfold blueSepCount redComplCount; congr 1; ext p
    simp only [mem_filter, Subgrid.swap_blocks_one, hrow_eq p₁ hp₁, hrow_eq p₂ hp₂,
      GridOrientation.swap_arc, swapVec_pair]
  have hlt_iff (p : ℕ) (hp : p ∈ S₀.blocks 0) :
      (O.arc ![p, redLabelCol O S₀ L_R p₁] ![p, redLabelCol O S₀ L_R p₂] ↔
        rf O S₀ ![p, redLabelCol O S₀ L_R p₁] 0 < redComplCount O S₀ L_R p₁ p₂) ∧
      (O.arc ![p, redLabelCol O S₀ L_R p₁] ![p, redLabelCol O S₀ L_R p₂] ↔
        rf O S₀ ![p, redLabelCol O S₀ L_R p₂] 0 < redComplCount O S₀ L_R p₁ p₂) := by
    have h := hb.2.2.2 p (by simpa using hp)
    rw [hcnt, GridOrientation.swap_arc, swapVec_pair, swapVec_pair, rf_swap_one, rf_swap_one] at h
    exact ⟨h.2, h.1⟩
  refine ⟨hb.2.1, hb.1, hb.2.2.1.symm, hlt_iff, fun p hp ↦ ?_⟩
  rw [← O.not_arc_iff_arc (adjInDim_one_pair p hb.2.2.1.symm).gridAdj]
  exact ⟨by rw [(hlt_iff p hp).1, not_lt], by rw [(hlt_iff p hp).2, not_lt]⟩
private lemma between_blueSepCount {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r b : ℕ} (hb : #(S₀.blocks 0) = b)
    {L_B : Fin b → ℕ} (hBijB : Set.BijOn L_B Set.univ (blueBlock r b : Set ℕ))
    (hLinB : IsLinearExtensionOf (bluePrec O S₀) L_B) {q₁ q₂ q₃ : ℕ}
    (hq₁ : q₁ ∈ blueBlock r b) (hq₂ : q₂ ∈ blueBlock r b) (hq₃ : q₃ ∈ blueBlock r b)
    (h₁₂ : q₁ < q₂) (h₂₃ : q₂ < q₃) :
    min (blueSepCount O S₀ L_B q₁ q₂) (blueSepCount O S₀ L_B q₂ q₃) ≤
        blueSepCount O S₀ L_B q₁ q₃ ∧
      blueSepCount O S₀ L_B q₁ q₃ ≤
        max (blueSepCount O S₀ L_B q₁ q₂) (blueSepCount O S₀ L_B q₂ q₃) := by
  classical
  have hUSO := hAdm.isUSO
  obtain ⟨hr₁, hr₂, hne₁₂, hb₁₂⟩ := blueLabel_arc_iff hAdm hb hBijB hLinB hq₁ hq₂ h₁₂
  obtain ⟨_, hr₃, hne₂₃, hb₂₃⟩ := blueLabel_arc_iff hAdm hb hBijB hLinB hq₂ hq₃ h₂₃
  obtain ⟨_, _, hne₁₃, _⟩ := blueLabel_arc_iff hAdm hb hBijB hLinB hq₁ hq₃ (h₁₂.trans h₂₃)
  refine between_sep_card (hUSO.bijOn_rf_row hr₂)
    (fun c hc ha₁₂ ha₂₃ ↦ hUSO.arc_trans_dim (k := 0) (mem_verts_pair hr₃ hc)
      (mem_verts_pair hr₂ hc) (mem_verts_pair hr₁ hc) (adjInDim_zero_pair hne₂₃.symm c)
      (adjInDim_zero_pair hne₁₂.symm c) hne₁₃.symm ha₂₃ ha₁₂)
    (fun c hc ha₁₃ ↦ by
      by_contra hnor; push Not at hnor
      exact O.arc_asymm ha₁₃ <| hUSO.arc_trans_dim (k := 0) (mem_verts_pair hr₁ hc)
        (mem_verts_pair hr₂ hc) (mem_verts_pair hr₃ hc) (adjInDim_zero_pair hne₁₂ c)
        (adjInDim_zero_pair hne₂₃ c) hne₁₃
        ((O.not_arc_iff_arc (adjInDim_zero_pair hne₁₂.symm c).gridAdj).mp hnor.1)
        ((O.not_arc_iff_arc (adjInDim_zero_pair hne₂₃.symm c).gridAdj).mp hnor.2))
    (fun c hc ↦ (hb₁₂ c hc).2) (fun c hc ↦ (hb₂₃ c hc).1)
private lemma between_redComplCount {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r : ℕ} (hr : #(S₀.blocks 1) = r)
    {L_R : Fin r → ℕ} (hBijR : Set.BijOn L_R Set.univ (redBlock r : Set ℕ))
    (hLinR : IsLinearExtensionOf (redPrec O S₀) L_R) {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁ ∈ redBlock r) (hp₂ : p₂ ∈ redBlock r) (hp₃ : p₃ ∈ redBlock r)
    (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃) :
    min (redComplCount O S₀ L_R p₁ p₂) (redComplCount O S₀ L_R p₂ p₃) ≤
        redComplCount O S₀ L_R p₁ p₃ ∧
      redComplCount O S₀ L_R p₁ p₃ ≤
        max (redComplCount O S₀ L_R p₁ p₂) (redComplCount O S₀ L_R p₂ p₃) := by
  classical
  have hUSO := hAdm.isUSO
  obtain ⟨hc₁, hc₂, hne₁₂, hlt₁₂, _⟩ := redLabel_arc_iff hAdm hr hBijR hLinR hp₁ hp₂ h₁₂
  obtain ⟨_, hc₃, hne₂₃, hlt₂₃, _⟩ := redLabel_arc_iff hAdm hr hBijR hLinR hp₂ hp₃ h₂₃
  obtain ⟨_, _, hne₁₃, _, _⟩ := redLabel_arc_iff hAdm hr hBijR hLinR hp₁ hp₃ (h₁₂.trans h₂₃)
  refine between_sep_card (hUSO.bijOn_rf_col hc₂)
    (fun p hp ha₁₂ ha₂₃ ↦ hUSO.arc_trans_dim (k := 1) (mem_verts_pair hp hc₁)
      (mem_verts_pair hp hc₂) (mem_verts_pair hp hc₃) (adjInDim_one_pair p hne₁₂)
      (adjInDim_one_pair p hne₂₃) hne₁₃ ha₁₂ ha₂₃)
    (fun p hp ha₁₃ ↦ by
      by_contra hnor; push Not at hnor
      exact O.arc_asymm ha₁₃ <| hUSO.arc_trans_dim (k := 1) (mem_verts_pair hp hc₃)
        (mem_verts_pair hp hc₂) (mem_verts_pair hp hc₁) (adjInDim_one_pair p hne₂₃.symm)
        (adjInDim_one_pair p hne₁₂.symm) hne₁₃.symm
        ((O.not_arc_iff_arc (adjInDim_one_pair p hne₂₃).gridAdj).mp hnor.2)
        ((O.not_arc_iff_arc (adjInDim_one_pair p hne₁₂).gridAdj).mp hnor.1))
    (fun p hp ↦ (hlt₁₂ p hp).2) (fun p hp ↦ (hlt₂₃ p hp).1)
private lemma mono_quad_lt {k12 k13 k14 k23 k24 k34 : ℕ}
    (h123 : min k12 k23 ≤ k13 ∧ k13 ≤ max k12 k23) (h124 : min k12 k24 ≤ k14 ∧ k14 ≤ max k12 k24)
    (h134 : min k13 k34 ≤ k14 ∧ k14 ≤ max k13 k34) (h234 : min k23 k34 ≤ k24 ∧ k24 ≤ max k23 k34) :
    IsMonotoneSignSeq [decide (k23 < k34), decide (k13 < k34), decide (k12 < k24),
        decide (k12 < k23)] ∧
      IsMonotoneSignSeq [decide (k23 ≤ k34), decide (k13 ≤ k34), decide (k12 ≤ k24),
        decide (k12 ≤ k23)] := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : k23 < k34 <;> by_cases h1 : k13 < k34 <;> by_cases h2 : k12 < k24 <;>
      by_cases h3 : k12 < k23 <;> simp only [h0, h1, h2, h3, decide_true, decide_false]
    all_goals first | decide | exact False.elim (by omega)
  · by_cases h0 : k23 ≤ k34 <;> by_cases h1 : k13 ≤ k34 <;> by_cases h2 : k12 ≤ k24 <;>
      by_cases h3 : k12 ≤ k23 <;> simp only [h0, h1, h2, h3, decide_true, decide_false]
    all_goals first | decide | exact False.elim (by omega)
private lemma mono_quad_mixed_31 {k12 k13 k23 x1 x2 x3 : ℕ}
    (h123 : min k12 k23 ≤ k13 ∧ k13 ≤ max k12 k23)
    (e12 : k12 ≤ x1 ↔ k12 ≤ x2) (e13 : k13 ≤ x1 ↔ k13 ≤ x3) (e23 : k23 ≤ x2 ↔ k23 ≤ x3) :
    IsMonotoneSignSeq
      [decide (k23 ≤ x2), decide (k13 ≤ x1), decide (k12 ≤ x1), decide (k12 < k23)] := by
  by_cases h0 : k23 ≤ x2 <;> by_cases h1 : k13 ≤ x1 <;> by_cases h2 : k12 ≤ x1 <;>
    by_cases h3 : k12 < k23 <;> simp only [h0, h1, h2, h3, decide_true, decide_false]
  all_goals first | decide | exact False.elim (by omega)
private lemma mono_quad_mixed_13 {k23 k24 k34 y2 y3 y4 : ℕ}
    (h234 : min k23 k34 ≤ k24 ∧ k24 ≤ max k23 k34)
    (e23 : y2 < k23 ↔ y3 < k23) (e24 : y2 < k24 ↔ y4 < k24) (e34 : y3 < k34 ↔ y4 < k34) :
    IsMonotoneSignSeq
      [decide (k23 ≤ k34), decide (y3 < k34), decide (y2 < k24), decide (y2 < k23)] := by
  by_cases h0 : k23 ≤ k34 <;> by_cases h1 : y3 < k34 <;> by_cases h2 : y2 < k24 <;>
    by_cases h3 : y2 < k23 <;> simp only [h0, h1, h2, h3, decide_true, decide_false]
  all_goals first | decide | exact False.elim (by omega)
/-- `completeSignotopeChi` is a 3-signotope on $\{1, \ldots, r + b\}$ (Sec. 2.2, lines 173–195). -/
theorem isSignotope_completeSignotopeChi {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r b : ℕ} (hr : #(S₀.blocks 1) = r) (hb : #(S₀.blocks 0) = b)
    {L_R : Fin r → ℕ} (hBijR : Set.BijOn L_R Set.univ (redBlock r : Set ℕ))
    (hLinR : IsLinearExtensionOf (redPrec O S₀) L_R)
    {L_B : Fin b → ℕ} (hBijB : Set.BijOn L_B Set.univ (blueBlock r b : Set ℕ))
    (hLinB : IsLinearExtensionOf (bluePrec O S₀) L_B) :
    IsSignotope 3 (Icc 1 (r + b)) (completeSignotopeChi O S₀ L_R L_B) := by
  classical
  have hUSO := hAdm.isUSO; apply isSignotope_three_of_forall_quad
  intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ h₁₂ h₂₃ h₃₄; rw [mem_Icc] at ha₁ ha₂ ha₃ ha₄
  rw [completeChi_triple _ _ _ _ h₂₃ h₃₄, completeChi_triple _ _ _ _ (h₁₂.trans h₂₃) h₃₄,
    completeChi_triple _ _ _ _ h₁₂ (h₂₃.trans h₃₄), completeChi_triple _ _ _ _ h₁₂ h₂₃]
  have mkR {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ r) : x ∈ redBlock r := mem_Icc.mpr ⟨h1, h2⟩
  have mkB {x : ℕ} (h1 : ¬x ≤ r) (h2 : x ≤ r + b) : x ∈ blueBlock r b := mem_Icc.mpr ⟨by omega, h2⟩
  have btR {x y z : ℕ} (hx : 1 ≤ x) (hz : z ≤ r) (hxy : x < y) (hyz : y < z) :=
    between_redComplCount hAdm hr hBijR hLinR (mkR hx (by omega)) (mkR (by omega) (by omega))
      (mkR (by omega) hz) hxy hyz
  have btB {x y z : ℕ} (hx : ¬x ≤ r) (hz : z ≤ r + b) (hxy : x < y) (hyz : y < z) :=
    between_blueSepCount hAdm hb hBijB hLinB (mkB hx (by omega)) (mkB (by omega) (by omega))
      (mkB (by omega) hz) hxy hyz
  by_cases hc4 : a₄ ≤ r
  · simp only [hc4, show a₃ ≤ r by omega, ↓reduceIte]; exact (mono_quad_lt (btR ha₁.1 (by omega)
      h₁₂ h₂₃) (btR ha₁.1 hc4 h₁₂ (h₂₃.trans h₃₄)) (btR ha₁.1 hc4 (h₁₂.trans h₂₃) h₃₄)
      (btR ha₂.1 hc4 h₂₃ h₃₄)).1
  · by_cases hc3 : a₃ ≤ r
    · simp only [hc4, hc3, show a₂ ≤ r by omega, ↓reduceIte]
      have r1 := mkR ha₁.1 (by omega); have r2 := mkR ha₂.1 (by omega); have r3 := mkR ha₃.1 hc3
      rcases exists_invLabel hBijB (mkB hc4 ha₄.2) with ⟨i₄, _, hinv₄⟩
      have hp : blueLabelRow O S₀ L_B a₄ ∈ S₀.blocks 0 := by
        unfold blueLabelRow; rw [hinv₄]; exact hUSO.blueRowOf_mem (hb ▸ i₄.2)
      obtain ⟨_, _, _, _, hr12⟩ := redLabel_arc_iff hAdm hr hBijR hLinR r1 r2 h₁₂
      obtain ⟨_, _, _, _, hr13⟩ := redLabel_arc_iff hAdm hr hBijR hLinR r1 r3 (h₁₂.trans h₂₃)
      obtain ⟨_, _, _, _, hr23⟩ := redLabel_arc_iff hAdm hr hBijR hLinR r2 r3 h₂₃
      simp only [Bool.decide_congr (hr23 _ hp).1, Bool.decide_congr (hr13 _ hp).1,
        Bool.decide_congr (hr12 _ hp).1]
      exact mono_quad_mixed_31 (btR ha₁.1 hc3 h₁₂ h₂₃)
        ((hr12 _ hp).1.symm.trans (hr12 _ hp).2) ((hr13 _ hp).1.symm.trans (hr13 _ hp).2)
        ((hr23 _ hp).1.symm.trans (hr23 _ hp).2)
    · by_cases hc2 : a₂ ≤ r
      · simp only [hc4, hc3, hc2, show a₁ ≤ r by omega, ↓reduceIte]
        obtain ⟨hp₁, hp₂, hp_ne, hb34⟩ := blueLabel_arc_iff hAdm hb hBijB hLinB
          (mkB hc3 ha₃.2) (mkB hc4 ha₄.2) h₃₄
        obtain ⟨hq₁, hq₂, hq_ne, _, hr12⟩ := redLabel_arc_iff hAdm hr hBijR hLinR
          (mkR ha₁.1 (by omega)) (mkR ha₂.1 hc2) h₁₂
        have ha0 := hUSO.arc_iff_rf_lt (mem_verts_pair hp₂ hq₂) (mem_verts_pair hp₁ hq₂)
          (adjInDim_zero_pair hp_ne.symm _)
        have ha1 := hUSO.arc_iff_rf_lt (mem_verts_pair hp₂ hq₁) (mem_verts_pair hp₁ hq₁)
          (adjInDim_zero_pair hp_ne.symm _)
        have ha2 := hUSO.arc_iff_rf_lt (mem_verts_pair hp₂ hq₂) (mem_verts_pair hp₂ hq₁)
          (adjInDim_one_pair _ hq_ne.symm)
        have ha3 := hUSO.arc_iff_rf_lt (mem_verts_pair hp₁ hq₂) (mem_verts_pair hp₁ hq₁)
          (adjInDim_one_pair _ hq_ne.symm)
        simp only [Bool.decide_congr ha0, Bool.decide_congr ha1, Bool.decide_congr ha2,
          Bool.decide_congr ha3]
        have b2 := ha0.symm.trans (hb34 _ hq₂).1; have b2' := ha0.symm.trans (hb34 _ hq₂).2
        have b1 := ha1.symm.trans (hb34 _ hq₁).1; have b1' := ha1.symm.trans (hb34 _ hq₁).2
        have r2 := ha2.symm.trans (hr12 _ hp₂).1; have r2' := ha2.symm.trans (hr12 _ hp₂).2
        have r1 := ha3.symm.trans (hr12 _ hp₁).1; have r1' := ha3.symm.trans (hr12 _ hp₁).2
        by_cases h0 : rf O S₀ ![blueLabelRow O S₀ L_B a₃, redLabelCol O S₀ L_R a₂] 0 <
            rf O S₀ ![blueLabelRow O S₀ L_B a₄, redLabelCol O S₀ L_R a₂] 0 <;>
        by_cases h1 : rf O S₀ ![blueLabelRow O S₀ L_B a₃, redLabelCol O S₀ L_R a₁] 0 <
            rf O S₀ ![blueLabelRow O S₀ L_B a₄, redLabelCol O S₀ L_R a₁] 0 <;>
        by_cases h2 : rf O S₀ ![blueLabelRow O S₀ L_B a₄, redLabelCol O S₀ L_R a₁] 1 <
            rf O S₀ ![blueLabelRow O S₀ L_B a₄, redLabelCol O S₀ L_R a₂] 1 <;>
        by_cases h3 : rf O S₀ ![blueLabelRow O S₀ L_B a₃, redLabelCol O S₀ L_R a₁] 1 <
            rf O S₀ ![blueLabelRow O S₀ L_B a₃, redLabelCol O S₀ L_R a₂] 1 <;>
        simp only [h0, h1, h2, h3, decide_true, decide_false]
        all_goals first | decide | exact False.elim (by omega)
      · by_cases hc1 : a₁ ≤ r
        · simp only [hc4, hc3, hc2, hc1, ↓reduceIte]
          have b2 := mkB hc2 ha₂.2; have b3 := mkB hc3 ha₃.2; have b4 := mkB hc4 ha₄.2
          rcases exists_invLabel hBijR (mkR ha₁.1 hc1) with ⟨j₁, _, hinv₁⟩
          have hc : redLabelCol O S₀ L_R a₁ ∈ S₀.blocks 1 := by
            unfold redLabelCol; rw [hinv₁]; exact hUSO.redColOf_mem (hr ▸ j₁.2)
          obtain ⟨_, _, _, hb23⟩ := blueLabel_arc_iff hAdm hb hBijB hLinB b2 b3 h₂₃
          obtain ⟨_, _, _, hb24⟩ := blueLabel_arc_iff hAdm hb hBijB hLinB b2 b4 (h₂₃.trans h₃₄)
          obtain ⟨_, _, _, hb34⟩ := blueLabel_arc_iff hAdm hb hBijB hLinB b3 b4 h₃₄
          simp only [Bool.decide_congr (hb34 _ hc).1, Bool.decide_congr (hb24 _ hc).1,
            Bool.decide_congr (hb23 _ hc).1]
          exact mono_quad_mixed_13 (btB hc2 ha₄.2 h₂₃ h₃₄)
            ((hb23 _ hc).1.symm.trans (hb23 _ hc).2) ((hb24 _ hc).1.symm.trans (hb24 _ hc).2)
            ((hb34 _ hc).1.symm.trans (hb34 _ hc).2)
        · simp only [hc4, hc3, hc2, hc1, ↓reduceIte]; exact (mono_quad_lt (btB hc1 ha₃.2
            h₁₂ h₂₃) (btB hc1 ha₄.2 h₁₂ (h₂₃.trans h₃₄)) (btB hc1 ha₄.2 (h₁₂.trans h₂₃) h₃₄)
            (btB hc2 ha₄.2 h₂₃ h₃₄)).2

/-! ### 5. Theorem 1 (reverse & iff) and Theorem 2 (`felsnerGaertnerTschirschnitzEquiv`) -/
/-- The block-colored pseudoline arrangement completing `(O, S₀)` via linear extensions `L_R` and
`L_B` (Section 2.2, lines 173–195). -/
noncomputable def completeArrangement {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r b : ℕ} (hr : #(S₀.blocks 1) = r) (hb : #(S₀.blocks 0) = b)
    {L_R : Fin r → ℕ} (hBijR : Set.BijOn L_R Set.univ (redBlock r : Set ℕ))
    (hLinR : IsLinearExtensionOf (redPrec O S₀) L_R)
    {L_B : Fin b → ℕ} (hBijB : Set.BijOn L_B Set.univ (blueBlock r b : Set ℕ))
    (hLinB : IsLinearExtensionOf (bluePrec O S₀) L_B) : BlockColoredArrangement r b where
  hr := hr ▸ S₀.card_blocks_pos 1; hb := hb ▸ S₀.card_blocks_pos 0
  chi := completeSignotopeChi O S₀ L_R L_B
  isSignotope := isSignotope_completeSignotopeChi hAdm hr hb hBijR hLinR hBijB hLinB
lemma set3_rot {a b c : ℕ} : ({c, a, b} : Finset ℕ) = {a, b, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto
lemma plaArc_zero_iff_chi (A : BlockSignotope 2) {a b c : ℕ} (hlt : a < b) :
    A.plaInducedOrientation.arc ![b, c] ![a, c] ↔ A.chi {c, a, b} = true := by
  change A.inducedOrientation.arc ![c, a] ![c, b] ↔ _
  rw [BlockSignotope.inducedOrientation_def,
    (adjInDim_one_pair c (ne_of_lt hlt)).inducedOrientation_arc_iff_of_lt A.chi hlt,
    vertexSet_eq_pair_of_ne (by decide : (0 : Fin 2) ≠ 1)]; dsimp
  rw [← set3_rot (a := c) (b := a) (c := b)]
lemma plaArc_one_iff_chi (A : BlockSignotope 2) {a b c : ℕ} (hlt : a < b) :
    A.plaInducedOrientation.arc ![c, b] ![c, a] ↔ A.chi {a, b, c} = true := by
  change A.inducedOrientation.arc ![a, c] ![b, c] ↔ _
  rw [BlockSignotope.inducedOrientation_def,
    (adjInDim_zero_pair (ne_of_lt hlt) c).inducedOrientation_arc_iff_of_lt A.chi hlt,
    vertexSet_eq_pair_of_ne (by decide : (0 : Fin 2) ≠ 1)]; dsimp; rw [insert_comm b a {c}]
private lemma labelMap_bijOn {n m : ℕ} (hnm : n = m) {B S : Finset ℕ} {L : Fin m → ℕ}
    (hBijL : Set.BijOn L Set.univ (B : Set ℕ)) {g : ℕ → ℕ}
    (hBijG : Set.BijOn (fun i : Fin n ↦ g i.1) Set.univ (S : Set ℕ)) :
    Set.BijOn (fun x ↦ g (invLabel L x)) (B : Set ℕ) (S : Set ℕ) := by
  have hinjL : Function.Injective L := fun a b h ↦ hBijL.2.1 (Set.mem_univ a) (Set.mem_univ b) h
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_, fun y hy ↦ ?_⟩
  · rcases exists_invLabel hBijL hx with ⟨i, _, hinv⟩
    dsimp only; rw [hinv]; exact hBijG.1 (Set.mem_univ ⟨i.1, hnm ▸ i.2⟩)
  · rcases exists_invLabel hBijL hx₁ with ⟨i₁, hL₁, hinv₁⟩
    rcases exists_invLabel hBijL hx₂ with ⟨i₂, hL₂, hinv₂⟩
    have hi := hBijG.2.1 (Set.mem_univ ⟨i₁.1, hnm ▸ i₁.2⟩) (Set.mem_univ ⟨i₂.1, hnm ▸ i₂.2⟩)
      (by simpa [hinv₁, hinv₂] using hEq)
    exact hL₁ ▸ hL₂ ▸ congrArg L (Fin.ext (Fin.mk.inj hi))
  · rcases hBijG.2.2 hy with ⟨i, _, hi⟩
    refine ⟨L ⟨i.1, hnm.symm ▸ i.2⟩, hBijL.1 (Set.mem_univ _), ?_⟩
    dsimp only; rw [invLabel_apply hinjL]; exact hi
lemma blueLabelRow_bijOn {O : GridOrientation 2} {S₀ : Subgrid 2} (hAdm : IsAdmissibleUSO O S₀)
    {r b : ℕ} (hb : #(S₀.blocks 0) = b) {L_B : Fin b → ℕ}
    (hBijB : Set.BijOn L_B Set.univ (blueBlock r b : Set ℕ)) :
    Set.BijOn (blueLabelRow O S₀ L_B) (blueBlock r b : Set ℕ) (S₀.blocks 0 : Set ℕ) :=
  labelMap_bijOn hb hBijB (blueRowOf_bijOn hAdm.isUSO)
lemma redLabelCol_bijOn {O : GridOrientation 2} {S₀ : Subgrid 2} (hAdm : IsAdmissibleUSO O S₀)
    {r : ℕ} (hr : #(S₀.blocks 1) = r) {L_R : Fin r → ℕ}
    (hBijR : Set.BijOn L_R Set.univ (redBlock r : Set ℕ)) :
    Set.BijOn (redLabelCol O S₀ L_R) (redBlock r : Set ℕ) (S₀.blocks 1 : Set ℕ) :=
  labelMap_bijOn hr hBijR (redColOf_bijOn hAdm.isUSO)
theorem completeArrangement_arc_iff {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r b : ℕ} (hr : #(S₀.blocks 1) = r) (hb : #(S₀.blocks 0) = b)
    {L_R : Fin r → ℕ} (hBijR : Set.BijOn L_R Set.univ (redBlock r : Set ℕ))
    (hLinR : IsLinearExtensionOf (redPrec O S₀) L_R)
    {L_B : Fin b → ℕ} (hBijB : Set.BijOn L_B Set.univ (blueBlock r b : Set ℕ))
    (hLinB : IsLinearExtensionOf (bluePrec O S₀) L_B) {u v : Fin 2 → ℕ}
    (hu : u ∈ (completeArrangement hAdm hr hb hBijR hLinR
      hBijB hLinB).toBlockSignotope.plaSubgrid.verts)
    (hv : v ∈ (completeArrangement hAdm hr hb hBijR hLinR
      hBijB hLinB).toBlockSignotope.plaSubgrid.verts) :
    (completeArrangement hAdm hr hb hBijR hLinR
      hBijB hLinB).toBlockSignotope.plaInducedOrientation.arc u v ↔
      O.arc ![blueLabelRow O S₀ L_B (u 0), redLabelCol O S₀ L_R (u 1)]
            ![blueLabelRow O S₀ L_B (v 0), redLabelCol O S₀ L_R (v 1)] := by
  classical
  set A := completeArrangement hAdm hr hb hBijR hLinR hBijB hLinB
  have hu0 : u 0 ∈ blueBlock r b := Subgrid.mem_verts.mp hu 0
  have hu1 : u 1 ∈ redBlock r := Subgrid.mem_verts.mp hu 1
  have hv0 : v 0 ∈ blueBlock r b := Subgrid.mem_verts.mp hv 0
  have hv1 : v 1 ∈ redBlock r := Subgrid.mem_verts.mp hv 1
  have hB := blueLabelRow_bijOn hAdm hb hBijB; have hR := redLabelCol_bijOn hAdm hr hBijR
  have hBi {q₁ q₂} (h₁ : q₁ ∈ blueBlock r b) (h₂ : q₂ ∈ blueBlock r b) :
      blueLabelRow O S₀ L_B q₁ = blueLabelRow O S₀ L_B q₂ ↔ q₁ = q₂ := ⟨hB.2.1 h₁ h₂, (· ▸ rfl)⟩
  have hRi {p₁ p₂} (h₁ : p₁ ∈ redBlock r) (h₂ : p₂ ∈ redBlock r) :
      redLabelCol O S₀ L_R p₁ = redLabelCol O S₀ L_R p₂ ↔ p₁ = p₂ := ⟨hR.2.1 h₁ h₂, (· ▸ rfl)⟩
  by_cases hadj : GridAdj u v
  · rcases Fin.exists_fin_two.mp hadj with hk | hk
    · have hne := hk.1; have heq := hk.2 1 (by decide)
      have hpI := mem_Icc.mp hu1; have hq₁I := mem_Icc.mp hu0; have hq₂I := mem_Icc.mp hv0
      rw [vec2_eq_pair u, vec2_eq_pair v, ← heq]; simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [← A.toBlockSignotope.plaInducedOrientation.not_arc_iff_arc
          (adjInDim_zero_pair (ne_of_lt hlt).symm (u 1)).gridAdj, ← O.not_arc_iff_arc
          (adjInDim_zero_pair (Ne.symm (mt (hBi hu0 hv0).mp (ne_of_lt hlt))) _).gridAdj,
          plaArc_zero_iff_chi A.toBlockSignotope hlt]
        change ¬completeSignotopeChi O S₀ L_R L_B {u 1, u 0, v 0} = true ↔ _
        rw [completeChi_triple _ _ _ _ (by omega) hlt]
        simp [show ¬v 0 ≤ r by omega, show ¬u 0 ≤ r by omega, hpI.2]
      · rw [plaArc_zero_iff_chi A.toBlockSignotope hgt]
        change completeSignotopeChi O S₀ L_R L_B {u 1, v 0, u 0} = true ↔ _
        rw [completeChi_triple _ _ _ _ (by omega) hgt]
        simp [show ¬u 0 ≤ r by omega, show ¬v 0 ≤ r by omega, hpI.2]
    · have hne := hk.1; have heq := hk.2 0 (by decide)
      have hqI := mem_Icc.mp hu0; have hp₁I := mem_Icc.mp hu1; have hp₂I := mem_Icc.mp hv1
      rw [vec2_eq_pair u, vec2_eq_pair v, ← heq]; simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [← A.toBlockSignotope.plaInducedOrientation.not_arc_iff_arc
          (adjInDim_one_pair (u 0) (ne_of_lt hlt).symm).gridAdj, ← O.not_arc_iff_arc
          (adjInDim_one_pair _ (Ne.symm (mt (hRi hu1 hv1).mp (ne_of_lt hlt)))).gridAdj,
          plaArc_one_iff_chi A.toBlockSignotope hlt]
        change ¬completeSignotopeChi O S₀ L_R L_B {u 1, v 1, u 0} = true ↔ _
        rw [completeChi_triple _ _ _ _ hlt (by omega)]; simp [show ¬u 0 ≤ r by omega, hp₂I.2]
      · rw [plaArc_one_iff_chi A.toBlockSignotope hgt]
        change completeSignotopeChi O S₀ L_R L_B {v 1, u 1, u 0} = true ↔ _
        rw [completeChi_triple _ _ _ _ hgt (by omega)]; simp [show ¬u 0 ≤ r by omega, hp₁I.2]
  · refine ⟨fun h ↦ False.elim (hadj (A.toBlockSignotope.plaInducedOrientation.arc_gridAdj h)),
      fun h ↦ False.elim (hadj ?_)⟩
    rcases O.arc_gridAdj h with ⟨k, hk⟩; refine ⟨k, ?_⟩; fin_cases k
    · rw [vec2_eq_pair u, vec2_eq_pair v, (hRi hu1 hv1).mp (hk.2 1 (by decide))]
      exact adjInDim_zero_pair (mt (hBi hu0 hv0).mpr hk.1) _
    · rw [vec2_eq_pair u, vec2_eq_pair v, (hBi hu0 hv0).mp (hk.2 0 (by decide))]
      exact adjInDim_one_pair _ (mt (hRi hu1 hv1).mpr hk.1)
/-- Grid isomorphism between `completeArrangement` and `(O, S₀)`. -/
noncomputable def completeArrangement_gridIso {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r b : ℕ} (hr : #(S₀.blocks 1) = r) (hb : #(S₀.blocks 0) = b)
    {L_R : Fin r → ℕ} (hBijR : Set.BijOn L_R Set.univ (redBlock r : Set ℕ))
    (hLinR : IsLinearExtensionOf (redPrec O S₀) L_R)
    {L_B : Fin b → ℕ} (hBijB : Set.BijOn L_B Set.univ (blueBlock r b : Set ℕ))
    (hLinB : IsLinearExtensionOf (bluePrec O S₀) L_B) :
    GridIso (completeArrangement hAdm hr hb hBijR hLinR
        hBijB hLinB).toBlockSignotope.plaInducedOrientation
      (completeArrangement hAdm hr hb hBijR hLinR
        hBijB hLinB).toBlockSignotope.plaSubgrid O S₀ := by
  classical
  let A := completeArrangement hAdm hr hb hBijR hLinR hBijB hLinB
  have hB := blueLabelRow_bijOn hAdm hb hBijB; have hR := redLabelCol_bijOn hAdm hr hBijR
  let eB := hB.equiv; let eR := hR.equiv
  refine
    { toEquiv :=
        { toFun := fun u ↦ ⟨![blueLabelRow O S₀ L_B (u.1 0), redLabelCol O S₀ L_R (u.1 1)],
            mem_verts_pair (hB.1 (Subgrid.mem_verts.mp u.2 0)) (hR.1 (Subgrid.mem_verts.mp u.2 1))⟩
          invFun := fun v ↦ ⟨![(eB.symm ⟨v.1 0, Subgrid.mem_verts.mp v.2 0⟩).1,
              (eR.symm ⟨v.1 1, Subgrid.mem_verts.mp v.2 1⟩).1], mem_verts_pair
            (eB.symm ⟨v.1 0, Subgrid.mem_verts.mp v.2 0⟩).2
            (eR.symm ⟨v.1 1, Subgrid.mem_verts.mp v.2 1⟩).2⟩
          left_inv := fun u ↦ Subtype.ext <| by
            ext k; fin_cases k
            exacts [congrArg Subtype.val (eB.symm_apply_apply ⟨u.1 0, Subgrid.mem_verts.mp u.2 0⟩),
              congrArg Subtype.val (eR.symm_apply_apply ⟨u.1 1, Subgrid.mem_verts.mp u.2 1⟩)]
          right_inv := fun v ↦ Subtype.ext <| by
            ext k; fin_cases k
            exacts [congrArg Subtype.val (eB.apply_symm_apply ⟨v.1 0, Subgrid.mem_verts.mp v.2 0⟩),
              congrArg Subtype.val (eR.apply_symm_apply ⟨v.1 1, Subgrid.mem_verts.mp v.2 1⟩)] }
      arc_iff := fun u v ↦ completeArrangement_arc_iff hAdm hr hb hBijR hLinR hBijB hLinB u.2 v.2
      sameDim_iff := fun u v u' v' ↦ ?_ }
  have hadj (a b' : A.toBlockSignotope.plaSubgrid.verts) (k : Fin 2) : AdjInDim k a.1 b'.1 ↔
      AdjInDim k ![blueLabelRow O S₀ L_B (a.1 0), redLabelCol O S₀ L_R (a.1 1)]
        ![blueLabelRow O S₀ L_B (b'.1 0), redLabelCol O S₀ L_R (b'.1 1)] := by
    have h0 : a.1 0 = b'.1 0 ↔ blueLabelRow O S₀ L_B (a.1 0) = blueLabelRow O S₀ L_B (b'.1 0) :=
      ⟨(· ▸ rfl), hB.2.1 (Subgrid.mem_verts.mp a.2 0) (Subgrid.mem_verts.mp b'.2 0)⟩
    have h1 : a.1 1 = b'.1 1 ↔ redLabelCol O S₀ L_R (a.1 1) = redLabelCol O S₀ L_R (b'.1 1) :=
      ⟨(· ▸ rfl), hR.2.1 (Subgrid.mem_verts.mp a.2 1) (Subgrid.mem_verts.mp b'.2 1)⟩
    fin_cases k
    · refine ⟨fun h ↦ (h1.mp (h.2 1 (by decide))) ▸ adjInDim_zero_pair (mt h0.mpr h.1) _,
        fun h ↦ ?_⟩
      rw [vec2_eq_pair a.1, vec2_eq_pair b'.1, h1.mpr (h.2 1 (by decide))]
      exact adjInDim_zero_pair (mt h0.mp h.1) _
    · refine ⟨fun h ↦ (h0.mp (h.2 0 (by decide))) ▸ adjInDim_one_pair _ (mt h1.mpr h.1),
        fun h ↦ ?_⟩
      rw [vec2_eq_pair a.1, vec2_eq_pair b'.1, h0.mpr (h.2 0 (by decide))]
      exact adjInDim_one_pair _ (mt h1.mp h.1)
  exact ⟨fun ⟨k, h₁, h₂⟩ ↦ ⟨k, (hadj u v k).mp h₁, (hadj u' v' k).mp h₂⟩,
    fun ⟨k, h₁, h₂⟩ ↦ ⟨k, (hadj u v k).mpr h₁, (hadj u' v' k).mpr h₂⟩⟩
/-- **Theorem 1 (reverse)** (`\label{thm:felsnerGaertnerTschirschnitz}`, lines 143–145). -/
theorem exists_blockColoredArrangement_isGridIso {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) :
    ∃ A : BlockColoredArrangement #(S₀.blocks 1) #(S₀.blocks 0),
      IsGridIso O S₀ A.toBlockSignotope.plaInducedOrientation A.toBlockSignotope.plaSubgrid := by
  rcases exists_isLinearExtensionOf_redPrec hAdm rfl with ⟨L_R, hBijR, hLinR⟩
  rcases exists_isLinearExtensionOf_bluePrec hAdm (r := #(S₀.blocks 1)) rfl with ⟨L_B, hBijB, hLinB⟩
  exact ⟨completeArrangement hAdm rfl rfl hBijR hLinR hBijB hLinB,
    ⟨(completeArrangement_gridIso hAdm rfl rfl hBijR hLinR hBijB hLinB).symm⟩⟩
/-- **Theorem 1 (full iff)** (`\label{thm:felsnerGaertnerTschirschnitz}`, lines 143–145). -/
theorem isAdmissibleUSO_iff_exists_blockColoredArrangement_isGridIso
    (O : GridOrientation 2) (S₀ : Subgrid 2) : IsAdmissibleUSO O S₀ ↔
      ∃ r b : ℕ, ∃ A : BlockColoredArrangement r b,
        IsGridIso O S₀ A.toBlockSignotope.plaInducedOrientation A.toBlockSignotope.plaSubgrid :=
  ⟨fun h ↦ ⟨_, _, exists_blockColoredArrangement_isGridIso h⟩, fun ⟨_, _, A, ⟨e⟩⟩ ↦
    e.isAdmissibleUSO_iff.mpr A.toBlockSignotope.isAdmissibleUSO_plaInducedOrientation⟩

end Papers.arxiv_2604_04097
