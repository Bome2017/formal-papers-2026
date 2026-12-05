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

public import Papers.arxiv_2604_04097.ThreeDimPaths
import Mathlib.Tactic.FinCases

/-!
# Admissibility of 3-Dimensional Signotope USOs (Theorem 6) and Figure 8 Counterexample

This module formalizes **Theorem 5** (`\label{thm:characterization_non_admissible}`, Gärtner
2002 Theorem 4.1), **Theorem 6**, and the Figure 8
counterexample (`isAdmissibleUSO_fig8Cube`, `fig8Cube_isAdmissibleUSO_and_not_contains`,
`exists_three_dim_admissible_not_induced`) from Section 3.1 (lines 351–390) of Sandro M. Roch,
*Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.hasHoltKleePaths_of_avoidsThreeDimForbidden` and
  `Papers.arxiv_2604_04097.isAdmissibleUSO_iff_avoidsThreeDimForbidden`: **Theorem 5**.
* `Papers.arxiv_2604_04097.BlockSignotope.isAdmissibleUSO_of_gridDim_le_three` and
  `Papers.arxiv_2604_04097.BlockSignotope.isAdmissibleUSO_dim_three`: **Theorem 6**.
* `Papers.arxiv_2604_04097.isAdmissibleUSO_fig8Cube`,
  `Papers.arxiv_2604_04097.fig8Cube_isAdmissibleUSO_and_not_contains`,
  `Papers.arxiv_2604_04097.exists_three_dim_admissible_not_induced`: admissible 3-cube USO
  not induced by any block signotope.

## Source correspondence

* Section 3.1, lines 351–396 and Figure 8.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-- File-local decidability instance for `Fin r → ℕ`. -/
local instance instDecidableEqFinVecThreeDimAdmissible {r : ℕ} : DecidableEq (Fin r → ℕ) :=
  Fintype.decidablePiFintype
/-- File-local decidability instance for `AdjInDim`. -/
local instance instDecidableAdjInDimThreeDimAdmissible {r : ℕ} (i : Fin r) (u v : Fin r → ℕ) :
    Decidable (AdjInDim i u v) :=
  inferInstanceAs (Decidable (u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j))
/-- File-local decidability instance for `GridAdj`. -/
local instance instDecidableGridAdjThreeDimAdmissible {r : ℕ} (u v : Fin r → ℕ) :
    Decidable (GridAdj u v) :=
  inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v))
/-- File-local decidability instance for `doubleTwist.arc`. -/
local instance instDecidableDoubleTwistArcThreeDimAdmissible (u v : Fin 2 → ℕ) :
    Decidable (doubleTwist.arc u v) :=
  inferInstanceAs (Decidable ((AdjInDim 1 u v ∧ u 1 < v 1) ∨
    (AdjInDim 0 u v ∧ if u 1 = 1 then v 0 < u 0 else u 0 < v 0)))

private noncomputable def toFinGrid3 {r : ℕ} (S : Subgrid r) : Subgrid 3 where
  blocks k := if hk : k.1 < S.gridDim then S.blocks (S.activeOrderIso ⟨k.1, hk⟩).1 else {0}
  nonempty k := by
    split_ifs with hk
    · exact S.nonempty _
    · exact ⟨0, by simp⟩

private noncomputable def projFinGrid3 {r : ℕ} (S : Subgrid r) (u : Fin r → ℕ) (k : Fin 3) : ℕ :=
  if hk : k.1 < S.gridDim then S.projActive u ⟨k.1, hk⟩ else 0

private noncomputable def embedFinGrid3 {r : ℕ} (S : Subgrid r) (hdim : S.gridDim ≤ 3)
    (w : Fin 3 → ℕ) : Fin r → ℕ :=
  S.embedActive (fun k : Fin S.gridDim ↦ w ⟨k.1, k.2.trans_le hdim⟩)

private lemma projFinGrid3_mem {r : ℕ} {S : Subgrid r} {u : Fin r → ℕ} (hu : u ∈ S.verts) :
    projFinGrid3 S u ∈ (toFinGrid3 S).verts := by
  rw [Subgrid.mem_verts]; intro k; dsimp [toFinGrid3, projFinGrid3]
  split_ifs with hk
  · exact Subgrid.mem_verts.mp hu (S.activeOrderIso ⟨k.1, hk⟩).1
  · simp

private lemma embedFinGrid3_mem {r : ℕ} {S : Subgrid r} (hdim : S.gridDim ≤ 3)
    {w : Fin 3 → ℕ} (hw : w ∈ (toFinGrid3 S).verts) : embedFinGrid3 S hdim w ∈ S.verts := by
  rw [Subgrid.mem_verts]; intro i; dsimp [embedFinGrid3]; rw [Subgrid.embedActive_def]
  split_ifs with hi
  · let k0 := S.activeOrderIso.symm ⟨i, hi⟩
    have hk := Subgrid.mem_verts.mp hw ⟨k0.1, k0.2.trans_le hdim⟩
    have hk_eq : (S.activeOrderIso ⟨k0.1, k0.2⟩).1 = i :=
      congrArg Subtype.val (S.activeOrderIso.apply_symm_apply ⟨i, hi⟩)
    simpa [toFinGrid3, k0.2, hk_eq] using hk
  · exact (S.nonempty i).choose_spec

private lemma embedFinGrid3_projFinGrid3 {r : ℕ} {S : Subgrid r} (hdim : S.gridDim ≤ 3)
    {u : Fin r → ℕ} (hu : u ∈ S.verts) : embedFinGrid3 S hdim (projFinGrid3 S u) = u := by
  have h : (fun k : Fin S.gridDim ↦ projFinGrid3 S u ⟨k.1, k.2.trans_le hdim⟩) =
      S.projActive u := by
    ext k; simp [projFinGrid3, k.2]
  rw [embedFinGrid3, h, S.embedActive_projActive hu]

private lemma projFinGrid3_embedFinGrid3 {r : ℕ} {S : Subgrid r} (hdim : S.gridDim ≤ 3)
    {w : Fin 3 → ℕ} (hw : w ∈ (toFinGrid3 S).verts) :
    projFinGrid3 S (embedFinGrid3 S hdim w) = w := by
  ext k; dsimp [projFinGrid3, embedFinGrid3]
  split_ifs with hk
  · exact congrFun (S.projActive_embedActive (fun j : Fin S.gridDim ↦ w ⟨j.1, j.2.trans_le hdim⟩))
      ⟨k.1, hk⟩
  · have hwk := Subgrid.mem_verts.mp hw k
    simp only [toFinGrid3, hk, ↓reduceDIte, Finset.mem_singleton] at hwk
    exact hwk.symm

private lemma adjInDim_projFinGrid3_iff {r : ℕ} {S : Subgrid r} (hdim : S.gridDim ≤ 3)
    {u v : Fin r → ℕ} (hu : u ∈ S.verts) (hv : v ∈ S.verts) (k : Fin 3) :
    AdjInDim k (projFinGrid3 S u) (projFinGrid3 S v) ↔
      ∃ hk : k.1 < S.gridDim, AdjInDim (S.activeOrderIso ⟨k.1, hk⟩).1 u v := by
  by_cases hk : k.1 < S.gridDim
  · refine ⟨fun ⟨hne, hother⟩ ↦ ⟨hk, (S.adjInDim_projActive_iff hu hv ⟨k.1, hk⟩).mp
        ⟨by simpa [projFinGrid3, hk] using hne, fun j hj ↦ ?_⟩⟩,
      fun ⟨_, hadj⟩ ↦ ?_⟩
    · have hj' : (⟨j.1, j.2.trans_le hdim⟩ : Fin 3) ≠ k :=
        fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
      simpa [projFinGrid3, j.2] using hother ⟨j.1, j.2.trans_le hdim⟩ hj'
    · rcases (S.adjInDim_projActive_iff hu hv ⟨k.1, hk⟩).mpr hadj with ⟨hne, hother⟩
      refine ⟨by simpa [projFinGrid3, hk] using hne, fun j hj ↦ ?_⟩
      dsimp [projFinGrid3]; split_ifs with hjk
      · exact hother ⟨j.1, hjk⟩ (fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h)))
      · rfl
  · refine ⟨fun ⟨hne, _⟩ ↦ False.elim (hne (by simp [projFinGrid3, hk])),
      fun ⟨hk', _⟩ ↦ False.elim (hk hk')⟩

private lemma adjInDim_embedFinGrid3_iff {r : ℕ} {S : Subgrid r} (hdim : S.gridDim ≤ 3)
    {w₁ w₂ : Fin 3 → ℕ} (hw₁ : w₁ ∈ (toFinGrid3 S).verts) (hw₂ : w₂ ∈ (toFinGrid3 S).verts)
    (k : Fin 3) :
    AdjInDim k w₁ w₂ ↔
      ∃ hk : k.1 < S.gridDim,
        AdjInDim (S.activeOrderIso ⟨k.1, hk⟩).1
          (embedFinGrid3 S hdim w₁) (embedFinGrid3 S hdim w₂) := by
  have h := adjInDim_projFinGrid3_iff hdim
    (embedFinGrid3_mem hdim hw₁) (embedFinGrid3_mem hdim hw₂) k
  rwa [projFinGrid3_embedFinGrid3 hdim hw₁, projFinGrid3_embedFinGrid3 hdim hw₂] at h

private lemma gridIsoToFinGrid3 {r : ℕ} (O : GridOrientation r) (S : Subgrid r)
    (hdim : S.gridDim ≤ 3) :
    ∃ O₃ : GridOrientation 3, Nonempty (GridIso O S O₃ (toFinGrid3 S)) := by
  let f := embedFinGrid3 S hdim
  let O₃ : GridOrientation 3 :=
    { arc := fun w₁ w₂ ↦ GridAdj w₁ w₂ ∧
        ((w₁ ∈ (toFinGrid3 S).verts ∧ w₂ ∈ (toFinGrid3 S).verts ∧ O.arc (f w₁) (f w₂)) ∨
         (¬(w₁ ∈ (toFinGrid3 S).verts ∧ w₂ ∈ (toFinGrid3 S).verts) ∧
           ∃ k, AdjInDim k w₁ w₂ ∧ w₁ k < w₂ k))
      arc_gridAdj := fun h ↦ h.1
      arc_asymm := fun {u v} ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
        rcases h₁ with ⟨hu, hv, harc₁⟩ | ⟨hnot, k, hk₁, hlt₁⟩
        · rcases h₂ with ⟨_, _, harc₂⟩ | ⟨hnot, _⟩
          · exact O.arc_asymm harc₁ harc₂
          · exact hnot ⟨hv, hu⟩
        · rcases h₂ with ⟨hv, hu, _⟩ | ⟨_, k', hk₂, hlt₂⟩
          · exact hnot ⟨hu, hv⟩
          · rw [hk₁.eq_of_adjInDim hk₂.symm] at hlt₁; exact lt_asymm hlt₁ hlt₂
      arc_total := fun {u v} hadj ↦ by
        by_cases hmem : u ∈ (toFinGrid3 S).verts ∧ v ∈ (toFinGrid3 S).verts
        · rcases hmem with ⟨hu, hv⟩
          rcases hadj with ⟨k, hk⟩
          rcases (adjInDim_embedFinGrid3_iff hdim hu hv k).mp hk with ⟨_, hadj_f⟩
          rcases O.arc_total hadj_f.gridAdj with h1 | h2
          · exact Or.inl ⟨⟨k, hk⟩, Or.inl ⟨hu, hv, h1⟩⟩
          · exact Or.inr ⟨⟨k, hk.symm⟩, Or.inl ⟨hv, hu, h2⟩⟩
        · rcases hadj with ⟨k, hk⟩
          rcases lt_or_gt_of_ne hk.1 with hlt | hgt
          · exact Or.inl ⟨⟨k, hk⟩, Or.inr ⟨hmem, k, hk, hlt⟩⟩
          · exact Or.inr ⟨⟨k, hk.symm⟩,
              Or.inr ⟨fun ⟨hv, hu⟩ ↦ hmem ⟨hu, hv⟩, k, hk.symm, hgt⟩⟩ }
  refine ⟨O₃, ⟨{
    toEquiv :=
      { toFun := fun u ↦ ⟨projFinGrid3 S u.1, projFinGrid3_mem u.2⟩
        invFun := fun w ↦ ⟨embedFinGrid3 S hdim w.1, embedFinGrid3_mem hdim w.2⟩
        left_inv := fun u ↦ Subtype.ext (embedFinGrid3_projFinGrid3 hdim u.2)
        right_inv := fun w ↦ Subtype.ext (projFinGrid3_embedFinGrid3 hdim w.2) }
    arc_iff := fun u v ↦ by
      have hu' := projFinGrid3_mem u.2; have hv' := projFinGrid3_mem v.2
      have hfu : f (projFinGrid3 S u.1) = u.1 := embedFinGrid3_projFinGrid3 hdim u.2
      have hfv : f (projFinGrid3 S v.1) = v.1 := embedFinGrid3_projFinGrid3 hdim v.2
      change O.arc u.1 v.1 ↔ O₃.arc (projFinGrid3 S u.1) (projFinGrid3 S v.1)
      refine ⟨fun harc ↦ ⟨?_, Or.inl ⟨hu', hv', by rwa [hfu, hfv]⟩⟩, fun ⟨_, h⟩ ↦ ?_⟩
      · rcases O.arc_gridAdj harc with ⟨i, hi⟩
        have hi_act := S.mem_activeCoords_of_adjInDim u.2 v.2 hi
        let k0 := S.activeOrderIso.symm ⟨i, hi_act⟩
        let k : Fin 3 := ⟨k0.1, k0.2.trans_le hdim⟩
        refine ⟨k, (adjInDim_projFinGrid3_iff hdim u.2 v.2 k).mpr ⟨k0.2, ?_⟩⟩
        have hk_eq : (S.activeOrderIso k0).1 = i :=
          congrArg Subtype.val (S.activeOrderIso.apply_symm_apply ⟨i, hi_act⟩)
        exact hk_eq ▸ hi
      · rcases h with ⟨_, _, harc⟩ | ⟨hnot, _⟩
        · rwa [hfu, hfv] at harc
        · exact False.elim (hnot ⟨hu', hv'⟩)
    sameDim_iff := fun u v u' v' ↦ by
      change SameDim u.1 v.1 u'.1 v'.1 ↔
        SameDim (projFinGrid3 S u.1) (projFinGrid3 S v.1)
          (projFinGrid3 S u'.1) (projFinGrid3 S v'.1)
      refine ⟨fun ⟨i, h₁, h₂⟩ ↦ ?_, fun ⟨k, h₁, h₂⟩ ↦ ?_⟩
      · have hi_act := S.mem_activeCoords_of_adjInDim u.2 v.2 h₁
        let k0 := S.activeOrderIso.symm ⟨i, hi_act⟩
        let k : Fin 3 := ⟨k0.1, k0.2.trans_le hdim⟩
        have hk_eq : (S.activeOrderIso k0).1 = i :=
          congrArg Subtype.val (S.activeOrderIso.apply_symm_apply ⟨i, hi_act⟩)
        exact ⟨k, (adjInDim_projFinGrid3_iff hdim u.2 v.2 k).mpr ⟨k0.2, hk_eq ▸ h₁⟩,
          (adjInDim_projFinGrid3_iff hdim u'.2 v'.2 k).mpr ⟨k0.2, hk_eq ▸ h₂⟩⟩
      · rcases (adjInDim_projFinGrid3_iff hdim u.2 v.2 k).mp h₁ with ⟨hk, h₁'⟩
        rcases (adjInDim_projFinGrid3_iff hdim u'.2 v'.2 k).mp h₂ with ⟨_, h₂'⟩
        exact ⟨(S.activeOrderIso ⟨k.1, hk⟩).1, h₁', h₂'⟩ }⟩⟩

/-- In any unique sink orientation $(O, S)$ of grid dimension at most $3$ that avoids
$\mathrm{DT}$, $\mathrm{NAC}_1$, and $\mathrm{NAC}_2$, there exist $\dim(S)$ internally
vertex-disjoint directed paths from the source to the sink of $S$
(Section 3.1, Theorem 5, lines 351–353). -/
theorem hasHoltKleePaths_of_avoidsThreeDimForbidden {r : ℕ} {O : GridOrientation r}
    {S : Subgrid r} (hdim : S.gridDim ≤ 3) (hUSO : IsUSO O S)
    (hAvoid : AvoidsThreeDimForbidden O S) : HasHoltKleePaths O S := by
  rcases gridIsoToFinGrid3 O S hdim with ⟨O₃, ⟨e⟩⟩
  exact e.hasHoltKleePaths_iff.mpr
    (hasHoltKleePaths_dim_three (e.isUSO_iff.mp hUSO) (e.avoidsThreeDimForbidden_iff.mp hAvoid))

theorem IsAdmissibleUSO.not_containsOrientation_nac1 {r : ℕ}
    {O : GridOrientation r} {S₀ : Subgrid r} (h : IsAdmissibleUSO O S₀) :
    ¬ContainsOrientation O S₀ nac1 cube3Subgrid := by
  rintro ⟨S, hS, ⟨e⟩⟩
  exact not_isAdmissibleUSO_nac1 (e.isAdmissibleUSO_iff.mp (h.mono hS))

theorem IsAdmissibleUSO.not_containsOrientation_nac2 {r : ℕ}
    {O : GridOrientation r} {S₀ : Subgrid r} (h : IsAdmissibleUSO O S₀) :
    ¬ContainsOrientation O S₀ nac2 cube3Subgrid := by
  rintro ⟨S, hS, ⟨e⟩⟩
  exact not_isAdmissibleUSO_nac2 (e.isAdmissibleUSO_iff.mp (h.mono hS))

/-- **Theorem 5** (`\label{thm:characterization_non_admissible}`, Section 3.1, lines 351–353;
Gärtner, *The Random-Facet Simplex Algorithm on Combinatorial Cubes*, 2002):
A unique sink orientation $(O, S_0)$ on a grid $S_0$ of grid dimension at most $3$ is admissible if
and only if it avoids the three forbidden configurations $\mathrm{DT}$, $\mathrm{NAC}_1$, and
$\mathrm{NAC}_2$. -/
theorem isAdmissibleUSO_iff_avoidsThreeDimForbidden {r : ℕ} {O : GridOrientation r}
    {S₀ : Subgrid r} (hdim : S₀.gridDim ≤ 3) (hUSO : IsUSO O S₀) :
    IsAdmissibleUSO O S₀ ↔ AvoidsThreeDimForbidden O S₀ :=
  ⟨fun h ↦ ⟨h.not_containsOrientation_doubleTwist, h.not_containsOrientation_nac1,
      h.not_containsOrientation_nac2⟩,
   fun hAvoid ↦ ⟨hUSO, fun _ hS ↦ hasHoltKleePaths_of_avoidsThreeDimForbidden
      ((Subgrid.gridDim_mono hS).trans hdim) (hUSO.mono hS) (hAvoid.mono hS)⟩⟩

/-- **Theorem 6** (`\label{thm:3d_usos_from_signo_admissible}`, Section 3.1, lines 357–381):
For any block signotope $B : \mathrm{BlockSignotope}\ r$ and any subgrid
$S \le B.\mathrm{toSubgrid}$ of grid dimension at most $3$, the induced unique sink orientation
$\mathcal{O}_\chi$ is admissible. -/
theorem BlockSignotope.isAdmissibleUSO_of_gridDim_le_three {r : ℕ}
    (B : BlockSignotope r) {S : Subgrid r} (hS : S ≤ B.toSubgrid) (hdim : S.gridDim ≤ 3) :
    IsAdmissibleUSO B.inducedOrientation S :=
  (isAdmissibleUSO_iff_avoidsThreeDimForbidden hdim
    (fun S' hS' ↦ B.isUSO_inducedOrientation S' (hS'.trans hS))).mpr
    (B.avoidsThreeDimForbidden hS)

/-- **Theorem 6 (3-Dimensional Case)**
(`\label{thm:3d_usos_from_signo_admissible}`, Section 3.1, lines 357–381):
For every 3-dimensional block signotope $B : \mathrm{BlockSignotope}\ 3$, the induced grid
orientation $\mathcal{O}_\chi$ on $B.\mathrm{toSubgrid}$ is an admissible unique sink
orientation. -/
theorem BlockSignotope.isAdmissibleUSO_dim_three (B : BlockSignotope 3) :
    IsAdmissibleUSO B.inducedOrientation B.toSubgrid :=
  B.isAdmissibleUSO_of_gridDim_le_three le_rfl (Subgrid.gridDim_le B.toSubgrid)

/-- The 3-cube orientation `fig8Cube` (Figure 8) is an admissible unique sink orientation on
`cube3Subgrid` (Section 3.1, lines 383–390). -/
theorem isAdmissibleUSO_fig8Cube : IsAdmissibleUSO fig8Cube cube3Subgrid := by
  refine ⟨isUSO_fig8Cube, fun S hS ↦ ?_⟩
  by_cases hEq : S = cube3Subgrid
  · exact hEq ▸ hasHoltKleePaths_fig8Cube
  · have hex : ∃ i : Fin 3, #(S.blocks i) ≤ 1 := by
      by_contra! hall
      refine hEq (Subgrid.ext (funext fun i ↦ Finset.eq_of_subset_of_card_le (hS i) ?_))
      have hcard : #(cube3Subgrid.blocks i) = 2 := by fin_cases i <;> decide
      have hi := hall i; omega
    rcases hex with ⟨i, hi⟩
    have hcard_le (k : Fin 3) : #(S.blocks k) ≤ 2 :=
      (Finset.card_le_card (hS k)).trans (by fin_cases k <;> decide)
    have hverts_le : #S.verts ≤ 4 := by
      have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [Subgrid.card_verts, huniv, Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      have h0 := hcard_le 0; have h1 := hcard_le 1; have h2 := hcard_le 2
      fin_cases i
      · exact Nat.mul_le_mul hi (Nat.mul_le_mul h1 h2)
      · exact Nat.mul_le_mul h0 (Nat.mul_le_mul hi h2)
      · exact Nat.mul_le_mul h0 (Nat.mul_le_mul h1 hi)
    have hnot_contains : ∀ {r' : ℕ} (O' : GridOrientation r') (S' : Subgrid r'),
        4 < #S'.verts → ¬ContainsOrientation fig8Cube S O' S' := by
      rintro r' O' S' hgt ⟨T, hTS, ⟨e⟩⟩
      have hT : #S'.verts = #T.verts := by simpa using Fintype.card_congr e.symm.toEquiv
      have hTS_card : #T.verts ≤ #S.verts := Finset.card_le_card (Subgrid.verts_mono hTS)
      omega
    exact hasHoltKleePaths_of_avoidsThreeDimForbidden (Subgrid.gridDim_le S)
      (isUSO_fig8Cube.mono hS)
      ⟨hnot_contains doubleTwist dtSubgrid (by decide),
       hnot_contains nac1 cube3Subgrid (by rw [card_cube3Subgrid_verts]; decide),
       hnot_contains nac2 cube3Subgrid (by rw [card_cube3Subgrid_verts]; decide)⟩

/-- **Figure 8 Counterexample to the Converse of Theorem 6**
(`\label{fig:admissible_cube_not_induced}`, Section 3.1, lines 383–390 and Appendix B, Table 3):
`fig8Cube` is an admissible unique sink orientation of the 3-dimensional cube `cube3Subgrid` that is
not contained in the grid orientation $\mathcal{O}_\chi$ induced by any block signotope $B$. -/
theorem fig8Cube_isAdmissibleUSO_and_not_contains :
    IsAdmissibleUSO fig8Cube cube3Subgrid ∧
      ∀ {r : ℕ} (B : BlockSignotope r),
        ¬ContainsOrientation B.inducedOrientation B.toSubgrid fig8Cube cube3Subgrid :=
  ⟨isAdmissibleUSO_fig8Cube, fun B ↦ B.not_containsOrientation_fig8Cube⟩

/-- **Existence of a 3-Dimensional Admissible USO Not Induced by Any Block Signotope**
(Section 3.1, lines 383–396): there exists a 3-dimensional cube subgrid $S$ and an admissible
unique sink orientation $O$ on $S$ that is not contained in the grid orientation induced by any
block signotope. -/
theorem exists_three_dim_admissible_not_induced :
    ∃ (S : Subgrid 3) (O : GridOrientation 3),
      S.gridDim = 3 ∧ S.polytopeDim = 3 ∧ IsAdmissibleUSO O S ∧
        ∀ {r : ℕ} (B : BlockSignotope r),
          ¬ContainsOrientation B.inducedOrientation B.toSubgrid O S :=
  ⟨cube3Subgrid, fig8Cube, cube3Subgrid_gridDim, cube3Subgrid_polytopeDim,
    isAdmissibleUSO_fig8Cube, fun B ↦ B.not_containsOrientation_fig8Cube⟩

end Papers.arxiv_2604_04097
