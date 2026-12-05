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

public import Papers.arxiv_2604_04097.TwoDimAdmissibility
import Mathlib.Tactic.FinCases

/-!
# Block-Colored Pseudoline Arrangements, Crossing Index, and Grid Curves

This module formalizes Section 2 (`\label{pla2uso_known}`, lines 137–196) of Sandro M. Roch,
*Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`): the Section 2.1
grid orientation `plaInducedOrientation`, the forward direction of **Theorem 1**, coincidence of
the crossing index
$\mathrm{cri}_{\mathcal{A}}$ with the refined index, monochromatic triangle-flip equivalence,
the blue and red grid curves $(\mathcal{B}, \prec_{\mathcal{B}})$ and
$(\mathcal{R}, \prec_{\mathcal{R}})$ for **Theorem 2**, and the Figures 3–4 $5 \times 5$
benchmark.

## Main declarations

* `Papers.arxiv_2604_04097.BlockSignotope.plaSubgrid`,
  `Papers.arxiv_2604_04097.BlockSignotope.plaInducedOrientation`,
  `Papers.arxiv_2604_04097.BlockSignotope.isAdmissibleUSO_plaInducedOrientation`: **Theorem 1**
  (forward direction).
* `Papers.arxiv_2604_04097.crossingIndex_vec_eq_rf_plaInducedOrientation`,
  `Papers.arxiv_2604_04097.BlockSignotope.bijOn_crossingIndex`,
  `Papers.arxiv_2604_04097.monochromaticFlipEquiv_iff_inducedOrientation_arc_iff`: crossing index
  bijection and monochromatic triangle-flip equivalence.
* `Papers.arxiv_2604_04097.IsUSO.bijOn_rf_row`, `Papers.arxiv_2604_04097.IsUSO.bijOn_rf_col`,
  `Papers.arxiv_2604_04097.blueRowOf`, `Papers.arxiv_2604_04097.redColOf`,
  `Papers.arxiv_2604_04097.blueCurve`, `Papers.arxiv_2604_04097.redCurve`,
  `Papers.arxiv_2604_04097.bluePrec`, `Papers.arxiv_2604_04097.redPrec`: blue and red grid
  curves and precedence orders for **Theorem 2**.
* `Papers.arxiv_2604_04097.fig3Subgrid`, `Papers.arxiv_2604_04097.fig3Orientation`,
  `Papers.arxiv_2604_04097.rf_fig3Orientation_eq`,
  `Papers.arxiv_2604_04097.blueRowOf_fig3Orientation`,
  `Papers.arxiv_2604_04097.redColOf_fig3Orientation`: Figures 3–4 benchmark verification.

## Source correspondence

* Section 2.1, lines 137–160.
* Section 2.2, lines 163–196.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-! ### 4. Block-colored pseudoline arrangements, crossing index $\mathrm{cri}_{\mathcal{A}}$,
monochromatic triangle flips, and Theorem 1 -/
@[simp] theorem BlockSignotope.opposite_toSubgrid {r : ℕ} (B : BlockSignotope r) :
    B.opposite.toSubgrid = B.toSubgrid := rfl
@[simp] theorem BlockSignotope.opposite_inducedOrientation {r : ℕ} (B : BlockSignotope r) :
    B.opposite.inducedOrientation = B.inducedOrientation.reverse := by
  ext u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases B.opposite.inducedOrientation.arc_gridAdj h with ⟨i, hi⟩
    rw [BlockSignotope.inducedOrientation_def, hi.inducedOrientation_arc_iff_union] at h
    rw [GridOrientation.reverse_arc, BlockSignotope.inducedOrientation_def,
      hi.symm.inducedOrientation_arc_iff_union, Finset.union_comm]
    rw [BlockSignotope.opposite_chi] at h
    rcases h with ⟨hlt, htrue⟩ | ⟨hgt, hfalse⟩
    · exact Or.inr ⟨hlt, by revert htrue; cases B.chi (vertexSet u ∪ vertexSet v) <;> decide⟩
    · exact Or.inl ⟨hgt, by revert hfalse; cases B.chi (vertexSet u ∪ vertexSet v) <;> decide⟩
  · rcases B.inducedOrientation.reverse.arc_gridAdj h with ⟨i, hi⟩
    rw [GridOrientation.reverse_arc, BlockSignotope.inducedOrientation_def,
      hi.symm.inducedOrientation_arc_iff_union, Finset.union_comm] at h
    rw [BlockSignotope.inducedOrientation_def, hi.inducedOrientation_arc_iff_union,
      BlockSignotope.opposite_chi]
    rcases h with ⟨hgt, htrue⟩ | ⟨hlt, hfalse⟩
    · exact Or.inr ⟨hgt, by simp [htrue]⟩
    · exact Or.inl ⟨hlt, by simp [hfalse]⟩
/-- The Section 2 grid $C_1 \times C_0$ of size $(b, r)$ associated with a rank-3 block signotope
$A : \mathrm{BlockSignotope}\ 2$ (rows indexed by blue pseudolines $q \in A.\mathrm{blocks}\ 1$,
columns indexed by red pseudolines $p \in A.\mathrm{blocks}\ 0$, Section 2.1, line 151 & Section 3,
line 204). -/
def BlockSignotope.plaSubgrid (A : BlockSignotope 2) : Subgrid 2 := A.toSubgrid.swap
/-- Definitional unfolding of `BlockSignotope.plaSubgrid`. -/
theorem BlockSignotope.plaSubgrid_def (A : BlockSignotope 2) :
    A.plaSubgrid = A.toSubgrid.swap := rfl
/-- The Section 2 grid orientation $\mathcal{O}$ on `A.plaSubgrid`, which is the reversed and
transposed counterpart of $\mathcal{O}_\chi$ (`A.inducedOrientation`, Section 2.1, lines 151–158 &
Section 3, lines 200–204). -/
def BlockSignotope.plaInducedOrientation (A : BlockSignotope 2) : GridOrientation 2 :=
  A.inducedOrientation.reverse.swap
/-- Definitional unfolding of `BlockSignotope.plaInducedOrientation`. -/
theorem BlockSignotope.plaInducedOrientation_def (A : BlockSignotope 2) :
    A.plaInducedOrientation = A.inducedOrientation.reverse.swap := rfl
/-- Arc characterization of `A.plaInducedOrientation`. -/
@[simp]
theorem BlockSignotope.plaInducedOrientation_arc (A : BlockSignotope 2) (u v : Fin 2 → ℕ) :
    A.plaInducedOrientation.arc u v ↔ A.inducedOrientation.arc (swapVec v) (swapVec u) := Iff.rfl
/-- Grid isomorphism `(A.opposite.inducedOrientation, A.toSubgrid) ≃ (A.plaInducedOrientation,
A.plaSubgrid)`. -/
def BlockSignotope.gridIsoPlaInducedOrientation (A : BlockSignotope 2) :
    GridIso A.opposite.inducedOrientation A.toSubgrid A.plaInducedOrientation A.plaSubgrid := by
  change GridIso A.opposite.inducedOrientation A.opposite.toSubgrid
    A.inducedOrientation.reverse.swap A.toSubgrid.swap
  rw [A.opposite_inducedOrientation]; exact GridIso.swap A.inducedOrientation.reverse A.toSubgrid
/-- `A.plaInducedOrientation` on `A.plaSubgrid` is a USO (Section 2.1, lines 143–158). -/
theorem BlockSignotope.isUSO_plaInducedOrientation (A : BlockSignotope 2) :
    IsUSO A.plaInducedOrientation A.plaSubgrid :=
  A.gridIsoPlaInducedOrientation.isUSO_iff.mp A.opposite.isUSO_inducedOrientation
/-- **Theorem 1 (forward direction)** (`\label{thm:felsnerGaertnerTschirschnitz}`, lines 143–160):
every 2D grid orientation induced by a block-colored pseudoline arrangement is admissible. -/
theorem BlockSignotope.isAdmissibleUSO_plaInducedOrientation (A : BlockSignotope 2) :
    IsAdmissibleUSO A.plaInducedOrientation A.plaSubgrid :=
  A.gridIsoPlaInducedOrientation.isAdmissibleUSO_iff.mp A.opposite.isAdmissibleUSO_dim_two
private lemma set3_perm_102 (a b c : ℕ) : ({b, a, c} : Finset ℕ) = {a, b, c} :=
  Finset.insert_comm b a {c}
private lemma set3_perm_201 (a b c : ℕ) : ({c, a, b} : Finset ℕ) = {a, b, c} := by
  ext x; simp; tauto
/-- The first component of $\mathrm{cri}_{\mathcal{A}}(p, q)$ is `A.opposite.rfBlock ![p, q] 1`. -/
theorem crossingIndex_fst_eq_rfBlock_opposite (A : BlockSignotope 2) (p q : ℕ) :
    (crossingIndex A p q).1 = A.opposite.rfBlock ![p, q] 1 := by
  rw [crossingIndex_def, BlockSignotope.rfBlock_def]; dsimp only
  rw [add_comm, vertexSet_eq_pair_of_ne (i₀ := 0) (i₁ := 1) (by decide) ![p, q]]
  congr 2 <;> ext c <;> simp only [Finset.mem_filter, BlockSignotope.opposite_blocks,
    BlockSignotope.opposite_chi, Bool.not_eq_true', Bool.not_eq_false',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [set3_perm_201 p q c]
  · rw [set3_perm_102 p c q]
/-- The second component of $\mathrm{cri}_{\mathcal{A}}(p, q)$ is `A.opposite.rfBlock ![p, q] 0`. -/
theorem crossingIndex_snd_eq_rfBlock_opposite (A : BlockSignotope 2) (p q : ℕ) :
    (crossingIndex A p q).2 = A.opposite.rfBlock ![p, q] 0 := by
  rw [crossingIndex_def, BlockSignotope.rfBlock_def]; dsimp only
  rw [add_comm, vertexSet_eq_pair_of_ne (i₀ := 0) (i₁ := 1) (by decide) ![p, q]]
  congr 2 <;> ext c <;> simp only [Finset.mem_filter, BlockSignotope.opposite_blocks,
    BlockSignotope.opposite_chi, Bool.not_eq_true', Bool.not_eq_false',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [set3_perm_102 p c q]
/-- The crossing index vector coincides with the refined index $\mathrm{rf}(\mathcal{O}, (q, p))$
of `A.plaInducedOrientation` on `A.plaSubgrid` (Section 2.1, lines 157–158). -/
theorem crossingIndex_vec_eq_rf_plaInducedOrientation (A : BlockSignotope 2) (p q : ℕ) :
    ![(crossingIndex A p q).1, (crossingIndex A p q).2] =
      rf A.plaInducedOrientation A.plaSubgrid ![q, p] := by
  classical
  rw [crossingIndex_fst_eq_rfBlock_opposite, crossingIndex_snd_eq_rfBlock_opposite,
    A.opposite.rfBlock_eq_rfCoord, A.opposite.rfBlock_eq_rfCoord,
    A.opposite_inducedOrientation, A.opposite_toSubgrid]
  ext i; fin_cases i
  · change rfCoord A.inducedOrientation.reverse A.toSubgrid ![p, q] 1 =
      rfCoord A.inducedOrientation.reverse.swap A.toSubgrid.swap ![q, p] 0
    rw [rfCoord_def, rfCoord_def]
    congr 1; ext c
    simp only [Finset.mem_filter, Subgrid.swap_blocks_zero, GridOrientation.swap_arc]
    have hupd : swapVec (Function.update (![q, p] : Fin 2 → ℕ) 0 c) =
        Function.update (![p, q] : Fin 2 → ℕ) 1 c := by ext j; fin_cases j <;> rfl
    rw [swapVec_pair, hupd]
  · change rfCoord A.inducedOrientation.reverse A.toSubgrid ![p, q] 0 =
      rfCoord A.inducedOrientation.reverse.swap A.toSubgrid.swap ![q, p] 1
    rw [rfCoord_def, rfCoord_def]
    congr 1; ext c
    simp only [Finset.mem_filter, Subgrid.swap_blocks_one, GridOrientation.swap_arc]
    have hupd : swapVec (Function.update (![q, p] : Fin 2 → ℕ) 1 c) =
        Function.update (![p, q] : Fin 2 → ℕ) 0 c := by ext j; fin_cases j <;> rfl
    rw [swapVec_pair, hupd]
/-- **Section 2.1 Grid Drawing Bijection** (lines 153–158, via Corollary 1): for any rank-3 block
signotope $A : \mathrm{BlockSignotope}\ 2$, the crossing index map
$![q, p] \mapsto ![(\mathrm{cri}_{\mathcal{A}}(p, q))_1, (\mathrm{cri}_{\mathcal{A}}(p, q))_2]$ is
a bijection from $A.\mathrm{plaSubgrid.verts}$ onto $\mathrm{rfTarget}(A.\mathrm{plaSubgrid})$. -/
theorem BlockSignotope.bijOn_crossingIndex (A : BlockSignotope 2) :
    Set.BijOn (fun v : Fin 2 → ℕ ↦ ![(crossingIndex A (v 1) (v 0)).1,
        (crossingIndex A (v 1) (v 0)).2]) (A.plaSubgrid.verts : Set (Fin 2 → ℕ))
      (rfTarget A.plaSubgrid : Set (Fin 2 → ℕ)) := by
  have hEq : (fun v : Fin 2 → ℕ ↦ ![(crossingIndex A (v 1) (v 0)).1,
      (crossingIndex A (v 1) (v 0)).2]) = rf A.plaInducedOrientation A.plaSubgrid := by
    ext v i; rw [crossingIndex_vec_eq_rf_plaInducedOrientation, ← vec2_eq_pair v]
  rw [hEq]; exact A.isUSO_plaInducedOrientation.bijOn_rf le_rfl
/-- Two rank-3 block signotopes on the same block partition are equivalent up to monochromatic
triangle flips if and only if they induce the same grid orientation on $C_0 \times C_1$
(Section 2.1, lines 139–140 & Section 3, line 200). -/
theorem monochromaticFlipEquiv_iff_inducedOrientation_arc_iff
    {A₁ A₂ : BlockSignotope 2} (hP : A₁.toBlockPartition = A₂.toBlockPartition) :
    MonochromaticFlipEquiv A₁ A₂ ↔ ∀ u ∈ A₁.toSubgrid.verts, ∀ v ∈ A₁.toSubgrid.verts,
        A₁.inducedOrientation.arc u v ↔ A₂.inducedOrientation.arc u v := by
  have hset2 : ∀ w : Fin 2 → ℕ, vertexSet w = {w 0, w 1} := fun w ↦
    vertexSet_eq_pair_of_ne (by decide) w
  refine ⟨fun ⟨_, hchi⟩ u hu v hv ↦ ?_, fun harc ↦ ⟨hP, fun T hT ↦ ?_⟩⟩
  · by_cases hadj : GridAdj u v
    · rcases hadj with ⟨i, hi⟩
      rw [BlockSignotope.inducedOrientation_def, BlockSignotope.inducedOrientation_def,
        hi.inducedOrientation_arc_iff_union, hi.inducedOrientation_arc_iff_union]
      have hT : IsHeterochromaticTriple A₁.toBlockPartition (vertexSet u ∪ vertexSet v) := by
        have hu0 : u 0 ∈ A₁.blocks 0 := Subgrid.mem_verts.mp hu 0
        have hu1 : u 1 ∈ A₁.blocks 1 := Subgrid.mem_verts.mp hu 1
        have hv0 : v 0 ∈ A₁.blocks 0 := Subgrid.mem_verts.mp hv 0
        have hv1 : v 1 ∈ A₁.blocks 1 := Subgrid.mem_verts.mp hv 1
        fin_cases i
        · have hu1v1 : v 1 = u 1 := (hi.2 1 (by decide)).symm
          rcases lt_or_gt_of_ne hi.1 with hlt | hgt
          · exact Or.inl ⟨u 0, hu0, v 0, hv0, u 1, hu1, hlt, by
              rw [hset2 u, hset2 v, hu1v1]; ext z; simp; tauto⟩
          · exact Or.inl ⟨v 0, hv0, u 0, hu0, u 1, hu1, hgt, by
              rw [hset2 u, hset2 v, hu1v1]; ext z; simp⟩
        · have hu0v0 : v 0 = u 0 := (hi.2 0 (by decide)).symm
          rcases lt_or_gt_of_ne hi.1 with hlt | hgt
          · exact Or.inr ⟨u 0, hu0, u 1, hu1, v 1, hv1, hlt, by
              rw [hset2 u, hset2 v, hu0v0]; ext z; simp⟩
          · exact Or.inr ⟨u 0, hu0, v 1, hv1, u 1, hu1, hgt, by
              rw [hset2 u, hset2 v, hu0v0]; ext z; simp; tauto⟩
      rw [hchi _ hT]
    · exact ⟨fun h ↦ False.elim (hadj (A₁.inducedOrientation.arc_gridAdj h)),
        fun h ↦ False.elim (hadj (A₂.inducedOrientation.arc_gridAdj h))⟩
  · rcases hT with ⟨p₁, hp₁, p₂, hp₂, q, hq, hlt, rfl⟩ | ⟨p, hp, q₁, hq₁, q₂, hq₂, hlt, rfl⟩
    · have hu : (![p₁, q] : Fin 2 → ℕ) ∈ A₁.toSubgrid.verts := mem_verts_pair hp₁ hq
      have hv : (![p₂, q] : Fin 2 → ℕ) ∈ A₁.toSubgrid.verts := mem_verts_pair hp₂ hq
      have hadj : AdjInDim 0 ![p₁, q] ![p₂, q] := adjInDim_zero_pair (ne_of_lt hlt) q
      have h1 := hadj.inducedOrientation_arc_iff_of_lt A₁.chi hlt
      have h2 := hadj.inducedOrientation_arc_iff_of_lt A₂.chi hlt
      have hins : insert p₂ (vertexSet ![p₁, q]) = {p₁, p₂, q} := by
        rw [hset2, set3_perm_102]; rfl
      dsimp at h1 h2; rw [hins] at h1 h2
      exact Bool.eq_iff_iff.mpr (h1.symm.trans ((harc _ hu _ hv).trans h2))
    · have hu : (![p, q₁] : Fin 2 → ℕ) ∈ A₁.toSubgrid.verts := mem_verts_pair hp hq₁
      have hv : (![p, q₂] : Fin 2 → ℕ) ∈ A₁.toSubgrid.verts := mem_verts_pair hp hq₂
      have hadj : AdjInDim 1 ![p, q₁] ![p, q₂] := adjInDim_one_pair p (ne_of_lt hlt)
      have h1 := hadj.inducedOrientation_arc_iff_of_lt A₁.chi hlt
      have h2 := hadj.inducedOrientation_arc_iff_of_lt A₂.chi hlt
      have hins : insert q₂ (vertexSet ![p, q₁]) = {p, q₁, q₂} := by
        rw [hset2, set3_perm_201]; rfl
      dsimp at h1 h2; rw [hins] at h1 h2
      exact Bool.eq_iff_iff.mpr (h1.symm.trans ((harc _ hu _ hv).trans h2))

/-! ### 5. Blue and red grid curves $(\mathcal{B}, \prec_{\mathcal{B}})$,
$(\mathcal{R}, \prec_{\mathcal{R}})$, Theorem 2, and the $5 \times 5$ Figure 3–4 benchmark -/
/-- The 1D horizontal subgrid $\{p\} \times S_1$ corresponding to row $p$. -/
def rowSubgrid (S₀ : Subgrid 2) (p : ℕ) : Subgrid 2 where
  blocks := ![{p}, S₀.blocks 1]
  nonempty i := by
    fin_cases i
    · exact ⟨p, by simp⟩
    · exact S₀.nonempty 1
/-- The 1D vertical subgrid $S_0 \times \{q\}$ corresponding to column $q$. -/
def colSubgrid (S₀ : Subgrid 2) (q : ℕ) : Subgrid 2 where
  blocks := ![S₀.blocks 0, {q}]
  nonempty i := by
    fin_cases i
    · exact S₀.nonempty 0
    · exact ⟨q, by simp⟩
theorem rowSubgrid_le {S₀ : Subgrid 2} {p : ℕ} (hp : p ∈ S₀.blocks 0) : rowSubgrid S₀ p ≤ S₀ := by
  intro i c hc; fin_cases i
  · dsimp [rowSubgrid] at hc; exact (Finset.mem_singleton.mp hc) ▸ hp
  · exact hc
theorem colSubgrid_le {S₀ : Subgrid 2} {q : ℕ} (hq : q ∈ S₀.blocks 1) : colSubgrid S₀ q ≤ S₀ := by
  intro i c hc; fin_cases i
  · exact hc
  · dsimp [colSubgrid] at hc; exact (Finset.mem_singleton.mp hc) ▸ hq
/-- In a 2D unique sink orientation $(O, S_0)$, for each fixed row $p \in S_0.\mathrm{blocks}\ 0$,
the second refined index coordinate $q \mapsto \mathrm{rf}(O, S_0, (p, q))_1$ is a bijection from
$S_0.\mathrm{blocks}\ 1$ onto $\{0, \ldots, |S_0.\mathrm{blocks}\ 1| - 1\}$ (Section 2.2, line 171,
via Lemma 1). -/
theorem IsUSO.bijOn_rf_row {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hO : IsUSO O S₀) {p : ℕ} (hp : p ∈ S₀.blocks 0) : Set.BijOn (fun q ↦ rf O S₀ ![p, q] 1)
      (S₀.blocks 1 : Set ℕ) (Finset.range #(S₀.blocks 1) : Set ℕ) := by
  have hbij := hO.bijOn_rf (rowSubgrid_le hp)
  have hrf1 : ∀ q, rf O (rowSubgrid S₀ p) ![p, q] 1 = rf O S₀ ![p, q] 1 := fun _ ↦ rfl
  refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hEq ↦ ?_, fun y hy ↦ ?_⟩
  · have hv : (![p, q] : Fin 2 → ℕ) ∈ (rowSubgrid S₀ p).verts :=
      mem_verts_pair (Finset.mem_singleton_self p) hq
    rw [Finset.mem_coe, Finset.mem_range]; dsimp only; rw [← hrf1]
    exact mem_rfTarget.mp (hbij.1 hv) 1
  · have hv₁ : (![p, q₁] : Fin 2 → ℕ) ∈ (rowSubgrid S₀ p).verts :=
      mem_verts_pair (Finset.mem_singleton_self p) hq₁
    have hv₂ : (![p, q₂] : Fin 2 → ℕ) ∈ (rowSubgrid S₀ p).verts :=
      mem_verts_pair (Finset.mem_singleton_self p) hq₂
    have hrf_eq : rf O (rowSubgrid S₀ p) ![p, q₁] = rf O (rowSubgrid S₀ p) ![p, q₂] := by
      ext i; fin_cases i
      · have h0₁ := mem_rfTarget.mp (hbij.1 hv₁) 0; have h0₂ := mem_rfTarget.mp (hbij.1 hv₂) 0
        change rf O (rowSubgrid S₀ p) ![p, q₁] 0 < 1 at h0₁
        change rf O (rowSubgrid S₀ p) ![p, q₂] 0 < 1 at h0₂
        change rf O (rowSubgrid S₀ p) ![p, q₁] 0 = rf O (rowSubgrid S₀ p) ![p, q₂] 0; omega
      · exact hEq
    exact congrFun (hbij.2.1 hv₁ hv₂ hrf_eq) 1
  · have hk : (![0, y] : Fin 2 → ℕ) ∈ rfTarget (rowSubgrid S₀ p) := by
      rw [mem_rfTarget, Fin.forall_fin_two]
      exact ⟨by simp [rowSubgrid], Finset.mem_range.mp hy⟩
    rcases hbij.2.2 hk with ⟨v, hv, hv_eq⟩
    have hv' : v ∈ (rowSubgrid S₀ p).verts := hv
    rw [Subgrid.mem_verts, Fin.forall_fin_two] at hv'
    have hv0 : v 0 = p := Finset.mem_singleton.mp hv'.1
    have hv_pair : (![p, v 1] : Fin 2 → ℕ) = v := by rw [← hv0, ← vec2_eq_pair v]
    refine ⟨v 1, hv'.2, ?_⟩
    dsimp only; rw [← hrf1, hv_pair, hv_eq]; rfl
/-- In a 2D unique sink orientation $(O, S_0)$, for each fixed column
$q \in S_0.\mathrm{blocks}\ 1$, the first refined index coordinate
$p \mapsto \mathrm{rf}(O, S_0, (p, q))_0$ is a bijection from $S_0.\mathrm{blocks}\ 0$ onto
$\{0, \ldots, |S_0.\mathrm{blocks}\ 0| - 1\}$ (Section 2.2, line 171, via Lemma 1). -/
theorem IsUSO.bijOn_rf_col {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hO : IsUSO O S₀) {q : ℕ} (hq : q ∈ S₀.blocks 1) : Set.BijOn (fun p ↦ rf O S₀ ![p, q] 0)
      (S₀.blocks 0 : Set ℕ) (Finset.range #(S₀.blocks 0) : Set ℕ) := by
  have hbij := hO.bijOn_rf (colSubgrid_le hq)
  have hrf0 : ∀ p, rf O (colSubgrid S₀ q) ![p, q] 0 = rf O S₀ ![p, q] 0 := fun _ ↦ rfl
  refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_, fun x hx ↦ ?_⟩
  · have hv : (![p, q] : Fin 2 → ℕ) ∈ (colSubgrid S₀ q).verts :=
      mem_verts_pair hp (Finset.mem_singleton_self q)
    rw [Finset.mem_coe, Finset.mem_range]; dsimp only; rw [← hrf0]
    exact mem_rfTarget.mp (hbij.1 hv) 0
  · have hv₁ : (![p₁, q] : Fin 2 → ℕ) ∈ (colSubgrid S₀ q).verts :=
      mem_verts_pair hp₁ (Finset.mem_singleton_self q)
    have hv₂ : (![p₂, q] : Fin 2 → ℕ) ∈ (colSubgrid S₀ q).verts :=
      mem_verts_pair hp₂ (Finset.mem_singleton_self q)
    have hrf_eq : rf O (colSubgrid S₀ q) ![p₁, q] = rf O (colSubgrid S₀ q) ![p₂, q] := by
      ext i; fin_cases i
      · exact hEq
      · have h1₁ := mem_rfTarget.mp (hbij.1 hv₁) 1; have h1₂ := mem_rfTarget.mp (hbij.1 hv₂) 1
        change rf O (colSubgrid S₀ q) ![p₁, q] 1 < 1 at h1₁
        change rf O (colSubgrid S₀ q) ![p₂, q] 1 < 1 at h1₂
        change rf O (colSubgrid S₀ q) ![p₁, q] 1 = rf O (colSubgrid S₀ q) ![p₂, q] 1; omega
    exact congrFun (hbij.2.1 hv₁ hv₂ hrf_eq) 0
  · have hk : (![x, 0] : Fin 2 → ℕ) ∈ rfTarget (colSubgrid S₀ q) := by
      rw [mem_rfTarget, Fin.forall_fin_two]
      exact ⟨Finset.mem_range.mp hx, by simp [colSubgrid]⟩
    rcases hbij.2.2 hk with ⟨v, hv, hv_eq⟩
    have hv' : v ∈ (colSubgrid S₀ q).verts := hv
    rw [Subgrid.mem_verts, Fin.forall_fin_two] at hv'
    have hv1 : v 1 = q := Finset.mem_singleton.mp hv'.2
    have hv_pair : (![v 0, q] : Fin 2 → ℕ) = v := by rw [← hv1, ← vec2_eq_pair v]
    refine ⟨v 0, hv'.1, ?_⟩
    dsimp only; rw [← hrf0, hv_pair, hv_eq]; rfl
/-- The row coordinate $B_{i+1} \in S_0.\mathrm{blocks}\ 0$ of the blue curve passing through
$(i, 0)$ in the refined index grid (0-indexed $i < |S_0.\mathrm{blocks}\ 0|$, Section 2.2,
lines 175–177). -/
noncomputable def blueRowOf (O : GridOrientation 2) (S₀ : Subgrid 2) (i : ℕ) : ℕ := by
  classical exact ({v ∈ S₀.verts | rf O S₀ v = ![i, 0]}.image (fun v ↦ v 0)).sum id
/-- The column coordinate $R_{j+1} \in S_0.\mathrm{blocks}\ 1$ of the red curve passing through
$(0, |S_0.\mathrm{blocks}\ 1| - 1 - j)$ in the refined index grid (0-indexed
$j < |S_0.\mathrm{blocks}\ 1|$, matching 1-indexed $(0, r - j)$ on Section 2.2, lines 175–178). -/
noncomputable def redColOf (O : GridOrientation 2) (S₀ : Subgrid 2) (j : ℕ) : ℕ := by
  classical
  exact ({v ∈ S₀.verts | rf O S₀ v = ![0, #(S₀.blocks 1) - 1 - j]}.image (fun v ↦ v 1)).sum id
/-- If a vertex $v \in S_0$ has refined index $![i, 0]$ in a 2D USO $(O, S_0)$, then
`blueRowOf O S₀ i = v 0`. -/
theorem IsUSO.blueRowOf_eq_of_rf_eq {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hO : IsUSO O S₀) {v : Fin 2 → ℕ} (hv : v ∈ S₀.verts) {i : ℕ}
    (hrf : rf O S₀ v = ![i, 0]) : blueRowOf O S₀ i = v 0 := by
  classical
  have hbij := hO.bijOn_rf le_rfl
  have hset : {w ∈ S₀.verts | rf O S₀ w = ![i, 0]} = {v} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hw, hw_rf⟩ ↦ hbij.2.1 hw hv (hw_rf.trans hrf.symm), fun hEq ↦ hEq ▸ ⟨hv, hrf⟩⟩
  dsimp [blueRowOf]; rw [hset, Finset.image_singleton, Finset.sum_singleton, id]
/-- If a vertex $v \in S_0$ has refined index $![0, |S_0.\mathrm{blocks}\ 1| - 1 - j]$ in a 2D USO
$(O, S_0)$, then `redColOf O S₀ j = v 1`. -/
theorem IsUSO.redColOf_eq_of_rf_eq {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hO : IsUSO O S₀) {v : Fin 2 → ℕ} (hv : v ∈ S₀.verts) {j : ℕ}
    (hrf : rf O S₀ v = ![0, #(S₀.blocks 1) - 1 - j]) : redColOf O S₀ j = v 1 := by
  classical
  have hbij := hO.bijOn_rf le_rfl
  have hset : {w ∈ S₀.verts | rf O S₀ w = ![0, #(S₀.blocks 1) - 1 - j]} = {v} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hw, hw_rf⟩ ↦ hbij.2.1 hw hv (hw_rf.trans hrf.symm), fun hEq ↦ hEq ▸ ⟨hv, hrf⟩⟩
  dsimp [redColOf]; rw [hset, Finset.image_singleton, Finset.sum_singleton, id]
/-- The vertical grid coordinate of the $i$-th blue curve $B_{i+1}$ at $y$ (lines 171–177). -/
noncomputable def blueCurve (O : GridOrientation 2) (S₀ : Subgrid 2) (i y : ℕ) : ℕ := by
  classical exact ({c ∈ S₀.blocks 1 | rf O S₀ ![blueRowOf O S₀ i, c] 1 = y}.image
    (fun c ↦ rf O S₀ ![blueRowOf O S₀ i, c] 0)).sum id

theorem blueCurve_def (O : GridOrientation 2) (S₀ : Subgrid 2) (i y : ℕ) :
    blueCurve O S₀ i y = by
      classical exact ({c ∈ S₀.blocks 1 | rf O S₀ ![blueRowOf O S₀ i, c] 1 = y}.image
        (fun c ↦ rf O S₀ ![blueRowOf O S₀ i, c] 0)).sum id := rfl

/-- The horizontal grid coordinate of the $j$-th red curve $R_{j+1}$ at $x$ (lines 171–178). -/
noncomputable def redCurve (O : GridOrientation 2) (S₀ : Subgrid 2) (j x : ℕ) : ℕ := by
  classical exact ({p ∈ S₀.blocks 0 | rf O S₀ ![p, redColOf O S₀ j] 0 = x}.image
    (fun p ↦ rf O S₀ ![p, redColOf O S₀ j] 1)).sum id

theorem redCurve_def (O : GridOrientation 2) (S₀ : Subgrid 2) (j x : ℕ) :
    redCurve O S₀ j x = by
      classical exact ({p ∈ S₀.blocks 0 | rf O S₀ ![p, redColOf O S₀ j] 0 = x}.image
        (fun p ↦ rf O S₀ ![p, redColOf O S₀ j] 1)).sum id := rfl
/-- Grid-crossing partial order $\prec_{\mathcal{B}}$ on blue curves (Section 2.2, line 182). -/
def bluePrec (O : GridOrientation 2) (S₀ : Subgrid 2) (i₁ i₂ : ℕ) : Prop :=
  i₁ < i₂ ∧ i₂ < #(S₀.blocks 0) ∧ ∃ y < #(S₀.blocks 1), blueCurve O S₀ i₂ y < blueCurve O S₀ i₁ y
/-- Definitional characterization of `bluePrec`. -/
theorem bluePrec_def (O : GridOrientation 2) (S₀ : Subgrid 2) (i₁ i₂ : ℕ) :
    bluePrec O S₀ i₁ i₂ ↔
      i₁ < i₂ ∧ i₂ < #(S₀.blocks 0) ∧
        ∃ y < #(S₀.blocks 1), blueCurve O S₀ i₂ y < blueCurve O S₀ i₁ y := Iff.rfl
/-- Grid-crossing partial order $\prec_{\mathcal{R}}$ on red curves (Section 2.2, line 182). -/
def redPrec (O : GridOrientation 2) (S₀ : Subgrid 2) (j₁ j₂ : ℕ) : Prop :=
  j₁ < j₂ ∧ j₂ < #(S₀.blocks 1) ∧ ∃ x < #(S₀.blocks 0), redCurve O S₀ j₁ x < redCurve O S₀ j₂ x
/-- Definitional characterization of `redPrec`. -/
theorem redPrec_def (O : GridOrientation 2) (S₀ : Subgrid 2) (j₁ j₂ : ℕ) :
    redPrec O S₀ j₁ j₂ ↔
      j₁ < j₂ ∧ j₂ < #(S₀.blocks 1) ∧
        ∃ x < #(S₀.blocks 0), redCurve O S₀ j₁ x < redCurve O S₀ j₂ x := Iff.rfl
/-- The $5 \times 5$ grid $\{6, 7, 8, 9, 10\} \times \{1, 2, 3, 4, 5\}$ of Figure 3. -/
def fig3Subgrid : Subgrid 2 := fig4BlockSignotope.plaSubgrid
/-- The Figure 3(a) grid orientation induced by Figure 4(a). -/
def fig3Orientation : GridOrientation 2 := fig4BlockSignotope.plaInducedOrientation
/-- The Figure 3(a) grid orientation is an admissible 2D USO on `fig3Subgrid`. -/
theorem isAdmissibleUSO_fig3Orientation : IsAdmissibleUSO fig3Orientation fig3Subgrid :=
  fig4BlockSignotope.isAdmissibleUSO_plaInducedOrientation
/-- The refined index of `fig3Orientation` on `fig3Subgrid` matches `fig3RefinedIndex`. -/
theorem rf_fig3Orientation_eq (q p : Fin 5) :
    rf fig3Orientation fig3Subgrid ![q.1 + 6, p.1 + 1] = fig3RefinedIndex q p := by
  dsimp [fig3Orientation, fig3Subgrid]
  rw [← crossingIndex_vec_eq_rf_plaInducedOrientation,
    crossingIndex_fig4BlockSignotope_eq p q, ← vec2_eq_pair (fig3RefinedIndex q p)]
/-- Verification of $(B_1, B_2, B_3, B_4, B_5) = (6, 7, 8, 9, 10)$ for Figure 3 (line 177). -/
theorem blueRowOf_fig3Orientation : (blueRowOf fig3Orientation fig3Subgrid 0,
     blueRowOf fig3Orientation fig3Subgrid 1, blueRowOf fig3Orientation fig3Subgrid 2,
     blueRowOf fig3Orientation fig3Subgrid 3,
     blueRowOf fig3Orientation fig3Subgrid 4) = (6, 7, 8, 9, 10) := by
  have h (q : ℕ) (hq : q < 5) (hrf : fig3RefinedIndex ⟨q, hq⟩ 1 = ![q, 0]) :
      blueRowOf fig3Orientation fig3Subgrid q = q + 6 :=
    isAdmissibleUSO_fig3Orientation.isUSO.blueRowOf_eq_of_rf_eq (v := ![q + 6, (1 : Fin 5).1 + 1])
      (by clear hrf; revert q hq; decide) ((rf_fig3Orientation_eq ⟨q, hq⟩ 1).trans hrf)
  rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) (by decide), h 4 (by decide) (by decide)]
/-- Verification of $(R_1, R_2, R_3, R_4, R_5) = (1, 4, 3, 5, 2)$ for Figure 3 (line 178). -/
theorem redColOf_fig3Orientation : (redColOf fig3Orientation fig3Subgrid 0,
     redColOf fig3Orientation fig3Subgrid 1, redColOf fig3Orientation fig3Subgrid 2,
     redColOf fig3Orientation fig3Subgrid 3,
     redColOf fig3Orientation fig3Subgrid 4) = (1, 4, 3, 5, 2) := by
  have hcard : #(fig3Subgrid.blocks 1) = 5 := by decide
  have h (j : ℕ) (q p : Fin 5)
      (hrf : fig3RefinedIndex q p = ![0, #(fig3Subgrid.blocks 1) - 1 - j]) :
      redColOf fig3Orientation fig3Subgrid j = p.1 + 1 :=
    isAdmissibleUSO_fig3Orientation.isUSO.redColOf_eq_of_rf_eq (v := ![q.1 + 6, p.1 + 1])
      (by clear hrf; revert q p; decide) ((rf_fig3Orientation_eq q p).trans hrf)
  rw [h 0 4 0 (by rw [hcard]; decide), h 1 1 3 (by rw [hcard]; decide),
    h 2 1 2 (by rw [hcard]; decide), h 3 1 4 (by rw [hcard]; decide),
    h 4 0 1 (by rw [hcard]; decide)]; rfl

end Papers.arxiv_2604_04097
