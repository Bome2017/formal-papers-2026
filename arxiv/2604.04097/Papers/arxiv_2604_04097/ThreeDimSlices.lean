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

public import Papers.arxiv_2604_04097.CubeTables
import Mathlib.Tactic.FinCases

/-!
# 3D Forbidden-Pattern Avoidance, Symmetries, and 2D Slice Reductions

This module formalizes `AvoidsThreeDimForbidden`, coordinate permutations (`Subgrid.perm`,
`GridOrientation.perm`, `GridIso.perm`), 2D slice reductions, and fiber-square/forbidden-cube
lemmas used in Gärtner's Theorem 4.1 (**Theorem 5**)
from Section 3.1 of Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on Grids*
(`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.AvoidsThreeDimForbidden`,
  `Papers.arxiv_2604_04097.BlockSignotope.avoidsThreeDimForbidden`: avoidance of $\mathrm{DT}$,
  $\mathrm{NAC}_1$, and $\mathrm{NAC}_2$ by block signotopes.
* `Papers.arxiv_2604_04097.Subgrid.perm`, `Papers.arxiv_2604_04097.GridOrientation.perm`,
  `Papers.arxiv_2604_04097.GridIso.perm`: coordinate permutations of 3D subgrids and
  orientations.
* `Papers.arxiv_2604_04097.GridIso.avoidsThreeDimForbidden_iff`: invariance of
  `AvoidsThreeDimForbidden` under grid isomorphism.

## Source correspondence

* Section 3.1, lines 351–381.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-- File-local decidability instance for `Fin r → ℕ`. -/
local instance instDecidableEqFinVecThreeDimSlices {r : ℕ} : DecidableEq (Fin r → ℕ) :=
  Fintype.decidablePiFintype
/-- File-local decidability instance for `AdjInDim`. -/
local instance instDecidableAdjInDimThreeDimSlices {r : ℕ} (i : Fin r) (u v : Fin r → ℕ) :
    Decidable (AdjInDim i u v) :=
  inferInstanceAs (Decidable (u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j))
/-- File-local decidability instance for `GridAdj`. -/
local instance instDecidableGridAdjThreeDimSlices {r : ℕ} (u v : Fin r → ℕ) :
    Decidable (GridAdj u v) := inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v))
/-- File-local decidability instance for `nac1Arc`. -/
local instance instDecidableRelNac1ArcThreeDimSlices : DecidableRel nac1Arc :=
  fun u v ↦ by unfold nac1Arc; infer_instance
/-- File-local decidability instance for `nac1.arc`. -/
local instance instDecidableRelNac1ThreeDimSlices : DecidableRel nac1.arc :=
  instDecidableRelNac1ArcThreeDimSlices
/-- File-local decidability instance for `nac2Arc`. -/
local instance instDecidableRelNac2ArcThreeDimSlices : DecidableRel nac2Arc :=
  fun u v ↦ by unfold nac2Arc; infer_instance
/-- File-local decidability instance for `nac2.arc`. -/
local instance instDecidableRelNac2ThreeDimSlices : DecidableRel nac2.arc :=
  instDecidableRelNac2ArcThreeDimSlices
/-- File-local decidability instance for `fig8CubeArc`. -/
local instance instDecidableRelFig8CubeArcThreeDimSlices : DecidableRel fig8CubeArc :=
  fun u v ↦ by unfold fig8CubeArc; infer_instance
/-- File-local decidability instance for `fig8Cube.arc`. -/
local instance instDecidableRelFig8CubeThreeDimSlices : DecidableRel fig8Cube.arc :=
  instDecidableRelFig8CubeArcThreeDimSlices

/-! ### 4. Theorems 5 and 6 (3D Admissibility) and the Figure 8 Counterexample -/

/-- A grid orientation $(O, S_0)$ avoids the three forbidden configurations $\mathrm{DT}$,
$\mathrm{NAC}_1$, and $\mathrm{NAC}_2$ of Gärtner's characterization of 3-dimensional
admissibility (Section 3.1, Theorem 5,
lines 351–353). -/
def AvoidsThreeDimForbidden {r : ℕ} (O : GridOrientation r) (S₀ : Subgrid r) : Prop :=
  ¬ContainsOrientation O S₀ doubleTwist dtSubgrid ∧
  ¬ContainsOrientation O S₀ nac1 cube3Subgrid ∧ ¬ContainsOrientation O S₀ nac2 cube3Subgrid

/-- Containment is monotone in the left subgrid. -/
theorem ContainsOrientation.mono_left {r r' : ℕ} {O : GridOrientation r}
    {S₁ S₂ : Subgrid r} (hS : S₁ ≤ S₂) {O' : GridOrientation r'} {S' : Subgrid r'}
    (h : ContainsOrientation O S₁ O' S') : ContainsOrientation O S₂ O' S' := h.mono hS

/-- Avoidance of 3D forbidden configurations is downward-closed under subgrid inclusion. -/
theorem AvoidsThreeDimForbidden.mono {r : ℕ} {O : GridOrientation r}
    {S₁ S₂ : Subgrid r} (hS : S₁ ≤ S₂) (h : AvoidsThreeDimForbidden O S₂) :
    AvoidsThreeDimForbidden O S₁ :=
  ⟨fun hc ↦ h.1 (hc.mono hS), fun hc ↦ h.2.1 (hc.mono hS), fun hc ↦ h.2.2 (hc.mono hS)⟩

/-- Avoidance of 3D forbidden configurations is invariant under grid isomorphism. -/
theorem GridIso.avoidsThreeDimForbidden_iff {r₁ r₂ : ℕ}
    {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁} {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
    (e : GridIso O₁ S₁ O₂ S₂) :
    AvoidsThreeDimForbidden O₁ S₁ ↔ AvoidsThreeDimForbidden O₂ S₂ :=
  ⟨fun h ↦ ⟨mt e.containsOrientation_iff.mpr h.1, mt e.containsOrientation_iff.mpr h.2.1,
      mt e.containsOrientation_iff.mpr h.2.2⟩,
   fun h ↦ ⟨mt e.containsOrientation_iff.mp h.1, mt e.containsOrientation_iff.mp h.2.1,
      mt e.containsOrientation_iff.mp h.2.2⟩⟩

/-- **Theorem 6 (Avoidance of Forbidden Configurations)**
(`\label{thm:3d_usos_from_signo_admissible}`, Section 3.1, lines 357–381):
For any block signotope $B : \mathrm{BlockSignotope}\ r$ and any subgrid
$S \le B.\mathrm{toSubgrid}$, the induced grid orientation $\mathcal{O}_\chi$ avoids the
3-dimensional forbidden patterns $\mathrm{DT}$, $\mathrm{NAC}_1$, and $\mathrm{NAC}_2$. -/
theorem BlockSignotope.avoidsThreeDimForbidden {r : ℕ} (B : BlockSignotope r)
    {S : Subgrid r} (hS : S ≤ B.toSubgrid) : AvoidsThreeDimForbidden B.inducedOrientation S :=
  AvoidsThreeDimForbidden.mono hS ⟨B.not_containsOrientation_doubleTwist,
    B.not_containsOrientation_nac1, B.not_containsOrientation_nac2⟩

/-- Coordinate permutation of a subgrid $S$ by $\sigma \in S_r$. -/
def Subgrid.perm {r : ℕ} (σ : Equiv.Perm (Fin r)) (S : Subgrid r) : Subgrid r where
  blocks j := S.blocks (σ j)
  nonempty j := S.nonempty (σ j)
@[simp] theorem Subgrid.perm_blocks {r : ℕ} (σ : Equiv.Perm (Fin r)) (S : Subgrid r) (j : Fin r) :
    (S.perm σ).blocks j = S.blocks (σ j) := rfl
/-- Membership in the vertex set of a permuted subgrid. -/
theorem Subgrid.mem_perm_verts_iff {r : ℕ} {σ : Equiv.Perm (Fin r)} {S : Subgrid r}
    {u : Fin r → ℕ} : u ∈ (S.perm σ).verts ↔ (u ∘ σ.symm) ∈ S.verts := by
  rw [Subgrid.mem_verts, Subgrid.mem_verts]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h j ↦ by simpa using h (σ j)⟩
/-- Coordinate permutation of a grid orientation $O$ by $\sigma \in S_r$. -/
def GridOrientation.perm {r : ℕ} (σ : Equiv.Perm (Fin r)) (O : GridOrientation r) :
    GridOrientation r where
  arc u v := O.arc (u ∘ σ.symm) (v ∘ σ.symm)
  arc_gridAdj {u v} h := by
    rcases O.arc_gridAdj h with ⟨i, hne, hother⟩
    exact ⟨σ.symm i, by simpa using hne, fun j hj ↦ by
      simpa using hother (σ j) (fun hEq ↦ hj (by simpa using congrArg σ.symm hEq))⟩
  arc_asymm h := O.arc_asymm h
  arc_total {u v} := by
    rintro ⟨j, hne, hother⟩
    refine O.arc_total ⟨σ j, by simpa using hne, fun i hi ↦ ?_⟩
    simpa using hother (σ.symm i) (fun hEq ↦ hi (by simpa using congrArg σ hEq))
@[simp] theorem GridOrientation.perm_arc {r : ℕ} (σ : Equiv.Perm (Fin r)) (O : GridOrientation r)
    (u v : Fin r → ℕ) : (O.perm σ).arc u v ↔ O.arc (u ∘ σ.symm) (v ∘ σ.symm) := Iff.rfl
/-- Dimension-preserving grid isomorphism between $(O, S)$ and its coordinate permutation
$(O.\mathrm{perm}\ \sigma, S.\mathrm{perm}\ \sigma)$. -/
def GridIso.perm {r : ℕ} (σ : Equiv.Perm (Fin r)) (O : GridOrientation r) (S : Subgrid r) :
    GridIso O S (O.perm σ) (S.perm σ) :=
  GridIso.ofCoordPerm σ.symm (fun _ ↦ Equiv.refl ℕ) (fun i c ↦ by simp [Subgrid.perm])
    (fun u _ v _ ↦ by
      change O.arc u v ↔ O.arc ((u ∘ σ) ∘ σ.symm) ((v ∘ σ) ∘ σ.symm)
      have h (w : Fin r → ℕ) : (w ∘ σ) ∘ σ.symm = w := funext fun i ↦ by simp
      rw [h u, h v])
@[simp] theorem GridIso.perm_toEquiv_val {r : ℕ} (σ : Equiv.Perm (Fin r))
    (O : GridOrientation r) (S : Subgrid r) (u : S.verts) :
    ((GridIso.perm σ O S).toEquiv u).1 = u.1 ∘ σ := rfl
/-- Action of the inverse permutation on vertices under `GridIso.perm`. -/
theorem GridIso.perm_symm_toEquiv_val {r : ℕ} (σ : Equiv.Perm (Fin r))
    (O : GridOrientation r) (S : Subgrid r) (w : (S.perm σ).verts) :
    ((GridIso.perm σ O S).symm.toEquiv w).1 = w.1 ∘ σ.symm := rfl

private lemma vec2_eq (u : Fin 2 → ℕ) : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
/-- Any 3D vector equals the explicit triple of its coordinates. -/
lemma vec3_eq (u : Fin 3 → ℕ) : u = ![u 0, u 1, u 2] := by ext i; fin_cases i <;> rfl

private def cube3Embed (a b : Fin 3 → ℕ) (u : Fin 3 → ℕ) : Fin 3 → ℕ :=
  ![if u 0 = 1 then a 0 else b 0, if u 1 = 3 then a 1 else b 1, if u 2 = 5 then a 2 else b 2]
private def cube3Inv (a : Fin 3 → ℕ) (w : Fin 3 → ℕ) : Fin 3 → ℕ :=
  ![if w 0 = a 0 then 1 else 2, if w 1 = a 1 then 3 else 4, if w 2 = a 2 then 5 else 6]
private lemma cube3Embed_mem (a b : Fin 3 → ℕ) (u : Fin 3 → ℕ) :
    cube3Embed a b u ∈ (spanSubgrid a b).verts := by
  rw [mem_spanSubgrid_verts]; intro i; fin_cases i <;> dsimp [cube3Embed] <;> split_ifs <;> simp
private lemma cube3Inv_mem (a : Fin 3 → ℕ) (w : Fin 3 → ℕ) :
    cube3Inv a w ∈ cube3Subgrid.verts := by
  rw [Subgrid.mem_verts]; intro i; fin_cases i <;> dsimp [cube3Inv] <;> split_ifs <;> decide
private lemma cube3Inv_cube3Embed {a b : Fin 3 → ℕ} (h : ∀ i, a i ≠ b i)
    {u : Fin 3 → ℕ} (hu : u ∈ cube3Subgrid.verts) : cube3Inv a (cube3Embed a b u) = u := by
  have h0 := (h 0).symm; have h1 := (h 1).symm; have h2 := (h 2).symm
  have hcases := cube3_coord_cases ⟨u, hu⟩; dsimp only at hcases; rw [vec3_eq u]
  rcases hcases with ⟨hu0 | hu0, hu1 | hu1, hu2 | hu2⟩ <;>
    simp [cube3Embed, cube3Inv, hu0, hu1, hu2, h0, h1, h2]
private lemma cube3Embed_cube3Inv {a b : Fin 3 → ℕ} (h : ∀ i, a i ≠ b i)
    {w : Fin 3 → ℕ} (hw : w ∈ (spanSubgrid a b).verts) : cube3Embed a b (cube3Inv a w) = w := by
  rw [mem_spanSubgrid_verts] at hw; rw [vec3_eq w]
  rcases hw 0 with hw0 | hw0 <;> rcases hw 1 with hw1 | hw1 <;> rcases hw 2 with hw2 | hw2 <;>
    simp [cube3Embed, cube3Inv, hw0, hw1, hw2, (h 0).symm, (h 1).symm, (h 2).symm]

private lemma adjInDim_cube3Embed_iff {a b : Fin 3 → ℕ} (h : ∀ i, a i ≠ b i)
    {u v : Fin 3 → ℕ} (hu : u ∈ cube3Subgrid.verts) (hv : v ∈ cube3Subgrid.verts) (i : Fin 3) :
    AdjInDim i (cube3Embed a b u) (cube3Embed a b v) ↔ AdjInDim i u v := by
  have heq (k : Fin 3) : cube3Embed a b u k = cube3Embed a b v k ↔ u k = v k := by
    refine ⟨fun hk ↦ ?_, fun hk ↦ by fin_cases k <;> (dsimp [cube3Embed] at hk ⊢; rw [hk])⟩
    have hu' := congrFun (cube3Inv_cube3Embed h hu) k
    have hv' := congrFun (cube3Inv_cube3Embed h hv) k
    fin_cases k <;> (dsimp [cube3Inv] at hk hu' hv' ⊢; rw [← hu', ← hv', hk])
  exact ⟨fun ⟨hne, hother⟩ ↦ ⟨mt (heq i).mpr hne, fun k hk ↦ (heq k).mp (hother k hk)⟩,
    fun ⟨hne, hother⟩ ↦ ⟨mt (heq i).mp hne, fun k hk ↦ (heq k).mpr (hother k hk)⟩⟩

private def gridIsoSpanSubgrid3 {O₀ O : GridOrientation 3} {a b : Fin 3 → ℕ} (h : ∀ i, a i ≠ b i)
    (hfwd : ∀ u ∈ cube3Subgrid.verts, ∀ v ∈ cube3Subgrid.verts,
      O₀.arc u v → O.arc (cube3Embed a b u) (cube3Embed a b v)) :
    GridIso O₀ cube3Subgrid O (spanSubgrid a b) where
  toEquiv :=
    { toFun := fun u ↦ ⟨cube3Embed a b u.1, cube3Embed_mem a b u.1⟩
      invFun := fun w ↦ ⟨cube3Inv a w.1, cube3Inv_mem a w.1⟩
      left_inv := fun u ↦ Subtype.ext (cube3Inv_cube3Embed h u.2)
      right_inv := fun w ↦ Subtype.ext (cube3Embed_cube3Inv h w.2) }
  arc_iff u v := by
    change O₀.arc u.1 v.1 ↔ O.arc (cube3Embed a b u.1) (cube3Embed a b v.1)
    refine ⟨hfwd u.1 u.2 v.1 v.2, fun hO ↦ ?_⟩
    rcases O.arc_gridAdj hO with ⟨i, hi⟩
    rcases O₀.arc_total ⟨i, (adjInDim_cube3Embed_iff h u.2 v.2 i).mp hi⟩ with huv | hvu
    · exact huv
    · exact False.elim (O.arc_asymm hO (hfwd v.1 v.2 u.1 u.2 hvu))
  sameDim_iff u v u' v' :=
    ⟨fun ⟨i, h₁, h₂⟩ ↦ ⟨i, (adjInDim_cube3Embed_iff h u.2 v.2 i).mpr h₁,
        (adjInDim_cube3Embed_iff h u'.2 v'.2 i).mpr h₂⟩,
     fun ⟨i, h₁, h₂⟩ ↦ ⟨i, (adjInDim_cube3Embed_iff h u.2 v.2 i).mp h₁,
        (adjInDim_cube3Embed_iff h u'.2 v'.2 i).mp h₂⟩⟩

private lemma nac1_arc_cases :
    ∀ u ∈ cube3Subgrid.verts, ∀ v ∈ cube3Subgrid.verts, nac1.arc u v →
    (u = ![1,3,5] ∧ v = ![2,3,5]) ∨ (u = ![1,3,6] ∧ v = ![2,3,6]) ∨
    (u = ![1,4,5] ∧ v = ![2,4,5]) ∨ (u = ![1,4,6] ∧ v = ![2,4,6]) ∨
    (u = ![1,3,5] ∧ v = ![1,4,5]) ∨ (u = ![1,3,6] ∧ v = ![1,4,6]) ∨
    (u = ![2,4,5] ∧ v = ![2,3,5]) ∨ (u = ![2,4,6] ∧ v = ![2,3,6]) ∨
    (u = ![1,3,5] ∧ v = ![1,3,6]) ∨ (u = ![2,3,5] ∧ v = ![2,3,6]) ∨
    (u = ![1,4,6] ∧ v = ![1,4,5]) ∨ (u = ![2,4,6] ∧ v = ![2,4,5]) := by decide

private lemma nac2_arc_cases :
    ∀ u ∈ cube3Subgrid.verts, ∀ v ∈ cube3Subgrid.verts, nac2.arc u v →
    (u = ![1,3,5] ∧ v = ![2,3,5]) ∨ (u = ![1,3,6] ∧ v = ![2,3,6]) ∨
    (u = ![1,4,5] ∧ v = ![2,4,5]) ∨ (u = ![1,4,6] ∧ v = ![2,4,6]) ∨
    (u = ![1,4,5] ∧ v = ![1,3,5]) ∨ (u = ![1,4,6] ∧ v = ![1,3,6]) ∨
    (u = ![2,4,5] ∧ v = ![2,3,5]) ∨ (u = ![2,4,6] ∧ v = ![2,3,6]) ∨
    (u = ![1,4,5] ∧ v = ![1,4,6]) ∨ (u = ![2,3,5] ∧ v = ![2,3,6]) ∨
    (u = ![1,3,6] ∧ v = ![1,3,5]) ∨ (u = ![2,4,6] ∧ v = ![2,4,5]) := by decide

/-- Embed a 2D coordinate vector $[x, z]$ into 3D at fixed middle coordinate $b$. -/
def slice1Vec (b : ℕ) (u : Fin 2 → ℕ) : Fin 3 → ℕ := ![u 0, b, u 1]
/-- Project a 3D coordinate vector to 2D by dropping the middle coordinate. -/
def unslice1Vec (w : Fin 3 → ℕ) : Fin 2 → ℕ := ![w 0, w 2]
/-- The 2D subgrid obtained from a 3D subgrid by deleting coordinate $1$. -/
def slice1Subgrid (S : Subgrid 3) : Subgrid 2 where
  blocks := ![S.blocks 0, S.blocks 2]
  nonempty i := by fin_cases i; exacts [S.nonempty 0, S.nonempty 2]
/-- The 3D subgrid slice obtained by restricting coordinate $1$ of $S$ to $\{b\}$. -/
def slice1FullSubgrid (S : Subgrid 3) (b : ℕ) : Subgrid 3 where
  blocks := ![S.blocks 0, {b}, S.blocks 2]
  nonempty i := by fin_cases i; exacts [S.nonempty 0, ⟨b, by simp⟩, S.nonempty 2]

@[simp] lemma slice1FullSubgrid_blocks_one (S : Subgrid 3) (b : ℕ) :
    (slice1FullSubgrid S b).blocks 1 = {b} := rfl

lemma slice1FullSubgrid_le {S : Subgrid 3} {b : ℕ} (hb : b ∈ S.blocks 1) :
    slice1FullSubgrid S b ≤ S := by
  intro i c hc; fin_cases i <;> dsimp [slice1FullSubgrid] at hc
  · exact hc
  · exact (Finset.mem_singleton.mp hc) ▸ hb
  · exact hc

lemma adjInDim_slice1Vec_iff (b : ℕ) (u v : Fin 2 → ℕ) :
    (AdjInDim 0 (slice1Vec b u) (slice1Vec b v) ↔ AdjInDim 0 u v) ∧
    ¬AdjInDim 1 (slice1Vec b u) (slice1Vec b v) ∧
    (AdjInDim 2 (slice1Vec b u) (slice1Vec b v) ↔ AdjInDim 1 u v) := by
  refine ⟨⟨fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩, fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩⟩,
    fun ⟨hne, _⟩ ↦ hne rfl,
    ⟨fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩, fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩⟩⟩
  · fin_cases j; exacts [False.elim (hj rfl), hother 2 (by decide)]
  · fin_cases j; exacts [False.elim (hj rfl), rfl, hother 1 (by decide)]
  · fin_cases j; exacts [hother 0 (by decide), False.elim (hj rfl)]
  · fin_cases j; exacts [hother 0 (by decide), rfl, False.elim (hj rfl)]

lemma gridAdj_slice1Vec_iff (b : ℕ) (u v : Fin 2 → ℕ) :
    GridAdj (slice1Vec b u) (slice1Vec b v) ↔ GridAdj u v := by
  have h := adjInDim_slice1Vec_iff b u v
  rw [gridAdj_def, gridAdj_def, Fin.exists_fin_two]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun his ↦ ?_⟩
  · fin_cases i
    · exact Or.inl (h.1.mp hi)
    · exact False.elim (h.2.1 hi)
    · exact Or.inr (h.2.2.mp hi)
  · rcases his with h0 | h1
    · exact ⟨0, h.1.mpr h0⟩
    · exact ⟨2, h.2.2.mpr h1⟩

/-- The 2D grid orientation induced on the $b$-slice of coordinate $1$. -/
def slice1Orientation (O : GridOrientation 3) (b : ℕ) : GridOrientation 2 where
  arc u v := O.arc (slice1Vec b u) (slice1Vec b v)
  arc_gridAdj h := (gridAdj_slice1Vec_iff b _ _).mp (O.arc_gridAdj h)
  arc_asymm h := O.arc_asymm h
  arc_total h := O.arc_total ((gridAdj_slice1Vec_iff b _ _).mpr h)

@[simp] lemma slice1Orientation_arc_pair (O : GridOrientation 3) (b x₀ z₀ x₁ z₁ : ℕ) :
    (slice1Orientation O b).arc ![x₀, z₀] ![x₁, z₁] ↔ O.arc ![x₀, b, z₀] ![x₁, b, z₁] := Iff.rfl

/-- Grid isomorphism between the 2D slice orientation and the 3D singleton-slice subgrid. -/
def gridIsoSlice1 (O : GridOrientation 3) (S : Subgrid 3) (b : ℕ) :
    GridIso (slice1Orientation O b) (slice1Subgrid S) O (slice1FullSubgrid S b) where
  toEquiv :=
    { toFun := fun u ↦ ⟨slice1Vec b u.1, Subgrid.mem_verts.mpr fun i ↦ by
        have hu := Subgrid.mem_verts.mp u.2
        fin_cases i
        · exact hu 0
        · simp [slice1FullSubgrid, slice1Vec]
        · exact hu 1⟩
      invFun := fun w ↦ ⟨unslice1Vec w.1, Subgrid.mem_verts.mpr fun i ↦ by
        have hw := Subgrid.mem_verts.mp w.2
        fin_cases i; exacts [hw 0, hw 2]⟩
      left_inv := fun u ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
      right_inv := fun w ↦ Subtype.ext (by
        have hw1 : w.1 1 = b := Finset.mem_singleton.mp (Subgrid.mem_verts.mp w.2 1)
        ext i; fin_cases i <;> simp [slice1Vec, unslice1Vec, hw1]) }
  arc_iff _ _ := Iff.rfl
  sameDim_iff u v u' v' := by
    change SameDim u.1 v.1 u'.1 v'.1 ↔
      SameDim (slice1Vec b u.1) (slice1Vec b v.1) (slice1Vec b u'.1) (slice1Vec b v'.1)
    have h1 := adjInDim_slice1Vec_iff b u.1 v.1
    have h2 := adjInDim_slice1Vec_iff b u'.1 v'.1
    rw [sameDim_def, sameDim_def, Fin.exists_fin_two]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi₁, hi₂⟩ ↦ ?_⟩
    · rcases h with ⟨h0, h0'⟩ | ⟨h1', h1''⟩
      · exact ⟨0, h1.1.mpr h0, h2.1.mpr h0'⟩
      · exact ⟨2, h1.2.2.mpr h1', h2.2.2.mpr h1''⟩
    · fin_cases i
      · exact Or.inl ⟨h1.1.mp hi₁, h2.1.mp hi₂⟩
      · exact False.elim (h1.2.1 hi₁)
      · exact Or.inr ⟨h1.2.2.mp hi₁, h2.2.2.mp hi₂⟩

lemma isUSO_slice1 {O : GridOrientation 3} {S : Subgrid 3} (hUSO : IsUSO O S)
    {b : ℕ} (hb : b ∈ S.blocks 1) : IsUSO (slice1Orientation O b) (slice1Subgrid S) :=
  (gridIsoSlice1 O S b).isUSO_iff.mpr (hUSO.mono (slice1FullSubgrid_le hb))

lemma not_contains_dt_slice1 {O : GridOrientation 3} {S : Subgrid 3}
    (hAvoid : AvoidsThreeDimForbidden O S) {b : ℕ} (hb : b ∈ S.blocks 1) :
    ¬ContainsOrientation (slice1Orientation O b) (slice1Subgrid S) doubleTwist dtSubgrid :=
  fun h ↦ hAvoid.1 (((gridIsoSlice1 O S b).containsOrientation_iff.mp h).mono
    (slice1FullSubgrid_le hb))

private lemma adjInDim_zero_pair2 {x₁ x₂ : ℕ} (h : x₁ ≠ x₂) (y : ℕ) :
    AdjInDim 0 ![x₁, y] ![x₂, y] :=
  ⟨h, fun j hj ↦ by fin_cases j; exacts [False.elim (hj rfl), rfl]⟩

private lemma adjInDim_one_pair2 (x : ℕ) {y₁ y₂ : ℕ} (h : y₁ ≠ y₂) :
    AdjInDim 1 ![x, y₁] ![x, y₂] :=
  ⟨h, fun j hj ↦ by fin_cases j; exacts [rfl, False.elim (hj rfl)]⟩

private lemma isSinkIn_spanSubgrid2 {O₂ : GridOrientation 2} {x₀ x₁ y₀ y₁ : ℕ}
    (h0 : O₂.arc ![x₁, y₀] ![x₀, y₀]) (h1 : O₂.arc ![x₀, y₁] ![x₀, y₀]) :
    IsSinkIn O₂ (spanSubgrid ![x₀, y₀] ![x₁, y₁]) ![x₀, y₀] := by
  refine ⟨left_mem_spanSubgrid_verts _ _, fun z hz hadj ↦ ?_⟩
  rw [mem_spanSubgrid_verts, Fin.forall_fin_two] at hz
  rcases hadj with ⟨i, hi⟩; fin_cases i
  · rw [vec2_eq z, hz.1.resolve_left hi.1.symm, (hi.2 1 (by decide)).symm]; exact h0
  · rw [vec2_eq z, (hi.2 0 (by decide)).symm, hz.2.resolve_left hi.1.symm]; exact h1

private lemma spanSubgrid2_symm10 (x₀ x₁ y₀ y₁ : ℕ) :
    spanSubgrid ![x₁, y₀] ![x₀, y₁] = spanSubgrid ![x₀, y₀] ![x₁, y₁] :=
  Subgrid.ext (funext fun i ↦ by fin_cases i <;> simp [Finset.pair_comm])

private lemma spanSubgrid2_symm01 (x₀ x₁ y₀ y₁ : ℕ) :
    spanSubgrid ![x₀, y₁] ![x₁, y₀] = spanSubgrid ![x₀, y₀] ![x₁, y₁] :=
  Subgrid.ext (funext fun i ↦ by fin_cases i <;> simp [Finset.pair_comm])

private lemma spanSubgrid2_symm11 (x₀ x₁ y₀ y₁ : ℕ) :
    spanSubgrid ![x₁, y₁] ![x₀, y₀] = spanSubgrid ![x₀, y₀] ![x₁, y₁] :=
  Subgrid.ext (funext fun i ↦ by fin_cases i <;> simp [Finset.pair_comm])

private lemma square_parallel_iff_dim2 {O₂ : GridOrientation 2} {S₂ : Subgrid 2}
    (hUSO : IsUSO O₂ S₂) {x₀ x₁ y₀ y₁ : ℕ}
    (hx₀ : x₀ ∈ S₂.blocks 0) (hx₁ : x₁ ∈ S₂.blocks 0)
    (hy₀ : y₀ ∈ S₂.blocks 1) (hy₁ : y₁ ∈ S₂.blocks 1) (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    (O₂.arc ![x₀, y₀] ![x₁, y₀] ↔ O₂.arc ![x₀, y₁] ![x₁, y₁]) ∨
    (O₂.arc ![x₀, y₀] ![x₀, y₁] ↔ O₂.arc ![x₁, y₀] ![x₁, y₁]) := by
  by_contra hnot; rcases not_or.mp hnot with ⟨hnot1, hnot2⟩
  have h00 : (![x₀, y₀] : Fin 2 → ℕ) ∈ S₂.verts := by
    rw [Subgrid.mem_verts, Fin.forall_fin_two]; exact ⟨hx₀, hy₀⟩
  have h11 : (![x₁, y₁] : Fin 2 → ℕ) ∈ S₂.verts := by
    rw [Subgrid.mem_verts, Fin.forall_fin_two]; exact ⟨hx₁, hy₁⟩
  rcases hUSO (spanSubgrid ![x₀, y₀] ![x₁, y₁]) (spanSubgrid_le_of_mem_verts h00 h11) with
    ⟨w, hw, huniq⟩
  have h1 : (O₂.arc ![x₀, y₀] ![x₁, y₀] ∧ O₂.arc ![x₁, y₁] ![x₀, y₁]) ∨
      (O₂.arc ![x₁, y₀] ![x₀, y₀] ∧ O₂.arc ![x₀, y₁] ![x₁, y₁]) := by
    rcases O₂.arc_total (adjInDim_zero_pair2 hx y₀).gridAdj with h0a | h0a
    · exact Or.inl ⟨h0a, (O₂.not_arc_iff_arc (adjInDim_zero_pair2 hx y₁).gridAdj).mp
        fun h0b ↦ hnot1 ⟨fun _ ↦ h0b, fun _ ↦ h0a⟩⟩
    · exact Or.inr ⟨h0a, (O₂.not_arc_iff_arc (adjInDim_zero_pair2 hx y₁).symm.gridAdj).mp
        fun h0b ↦ hnot1 ⟨fun h ↦ False.elim (O₂.arc_asymm h h0a),
          fun h ↦ False.elim (O₂.arc_asymm h h0b)⟩⟩
  have h2 : (O₂.arc ![x₀, y₀] ![x₀, y₁] ∧ O₂.arc ![x₁, y₁] ![x₁, y₀]) ∨
      (O₂.arc ![x₀, y₁] ![x₀, y₀] ∧ O₂.arc ![x₁, y₀] ![x₁, y₁]) := by
    rcases O₂.arc_total (adjInDim_one_pair2 x₀ hy).gridAdj with h1a | h1a
    · exact Or.inl ⟨h1a, (O₂.not_arc_iff_arc (adjInDim_one_pair2 x₁ hy).gridAdj).mp
        fun h1b ↦ hnot2 ⟨fun _ ↦ h1b, fun _ ↦ h1a⟩⟩
    · exact Or.inr ⟨h1a, (O₂.not_arc_iff_arc (adjInDim_one_pair2 x₁ hy).symm.gridAdj).mp
        fun h1b ↦ hnot2 ⟨fun h ↦ False.elim (O₂.arc_asymm h h1a),
          fun h ↦ False.elim (O₂.arc_asymm h h1b)⟩⟩
  rcases h1 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;> rcases h2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
  · have hs1 : IsSinkIn O₂ (spanSubgrid ![x₀, y₀] ![x₁, y₁]) ![x₁, y₀] :=
      spanSubgrid2_symm10 x₀ x₁ y₀ y₁ ▸ isSinkIn_spanSubgrid2 h0a h1b
    have hs2 : IsSinkIn O₂ (spanSubgrid ![x₀, y₀] ![x₁, y₁]) ![x₀, y₁] :=
      spanSubgrid2_symm01 x₀ x₁ y₀ y₁ ▸ isSinkIn_spanSubgrid2 h0b h1a
    exact hx (congrFun ((huniq _ hs2).trans (huniq _ hs1).symm) 0)
  · rcases isSinkIn_iff_forall_not_arc.mp hw with ⟨hwQ, hwnot⟩
    rw [mem_spanSubgrid_verts, Fin.forall_fin_two] at hwQ
    rw [vec2_eq w] at hwnot
    rcases hwQ with ⟨hw0 | hw0, hw1 | hw1⟩ <;> rw [hw0, hw1] at hwnot
    · exact hwnot ![x₁, y₀] (by rw [mem_spanSubgrid_verts, Fin.forall_fin_two]; simp) h0a
    · exact hwnot ![x₀, y₀] (by rw [mem_spanSubgrid_verts, Fin.forall_fin_two]; simp) h1a
    · exact hwnot ![x₁, y₁] (by rw [mem_spanSubgrid_verts, Fin.forall_fin_two]; simp) h1b
    · exact hwnot ![x₀, y₁] (by rw [mem_spanSubgrid_verts, Fin.forall_fin_two]; simp) h0b
  · rcases isSinkIn_iff_forall_not_arc.mp hw with ⟨hwQ, hwnot⟩
    rw [mem_spanSubgrid_verts, Fin.forall_fin_two] at hwQ
    rw [vec2_eq w] at hwnot
    rcases hwQ with ⟨hw0 | hw0, hw1 | hw1⟩ <;> rw [hw0, hw1] at hwnot
    · exact hwnot ![x₀, y₁] (by rw [mem_spanSubgrid_verts, Fin.forall_fin_two]; simp) h1a
    · exact hwnot ![x₁, y₁] (by rw [mem_spanSubgrid_verts, Fin.forall_fin_two]; simp) h0b
    · exact hwnot ![x₀, y₀] (by rw [mem_spanSubgrid_verts, Fin.forall_fin_two]; simp) h0a
    · exact hwnot ![x₁, y₀] (by rw [mem_spanSubgrid_verts, Fin.forall_fin_two]; simp) h1b
  · have hs1 : IsSinkIn O₂ (spanSubgrid ![x₀, y₀] ![x₁, y₁]) ![x₀, y₀] :=
      isSinkIn_spanSubgrid2 h0a h1a
    have hs2 : IsSinkIn O₂ (spanSubgrid ![x₀, y₀] ![x₁, y₁]) ![x₁, y₁] :=
      spanSubgrid2_symm11 x₀ x₁ y₀ y₁ ▸ isSinkIn_spanSubgrid2 h0b h1b
    exact hx (congrFun ((huniq _ hs1).trans (huniq _ hs2).symm) 0)

private lemma arc_trans_row_dim2 {O₂ : GridOrientation 2} {S₂ : Subgrid 2} (hUSO : IsUSO O₂ S₂)
    {x₀ c x₁ y : ℕ} (hx₀ : x₀ ∈ S₂.blocks 0) (hc : c ∈ S₂.blocks 0) (hx₁ : x₁ ∈ S₂.blocks 0)
    (hy : y ∈ S₂.blocks 1) (hx : x₀ ≠ x₁)
    (h1 : O₂.arc ![x₀, y] ![c, y]) (h2 : O₂.arc ![c, y] ![x₁, y]) :
    O₂.arc ![x₀, y] ![x₁, y] := by
  let L : Subgrid 2 := ⟨![{x₀, c, x₁}, {y}], fun i ↦ by fin_cases i <;> simp⟩
  have hLS₂ : L ≤ S₂ := by
    intro i z hz; fin_cases i <;> dsimp [L] at hz <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    · rcases hz with rfl | rfl | rfl <;> assumption
    · exact hz ▸ hy
  rcases hUSO L hLS₂ with ⟨w, hw, _⟩
  rcases isSinkIn_iff_forall_not_arc.mp hw with ⟨hwL, hwnot⟩
  rw [Subgrid.mem_verts, Fin.forall_fin_two] at hwL
  dsimp [L] at hwL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwL
  have hw_eq : w = ![w 0, y] := by rw [← hwL.2, ← vec2_eq w]
  rcases hwL.1 with hw0 | hw0 | hw0
  · have hw' : w = ![x₀, y] := hw0 ▸ hw_eq
    exact False.elim (hwnot ![c, y] (by rw [Subgrid.mem_verts, Fin.forall_fin_two]; simp [L])
      (hw' ▸ h1))
  · have hw' : w = ![c, y] := hw0 ▸ hw_eq
    exact False.elim (hwnot ![x₁, y] (by rw [Subgrid.mem_verts, Fin.forall_fin_two]; simp [L])
      (hw' ▸ h2))
  · have hw' : w = ![x₁, y] := hw0 ▸ hw_eq
    exact hw' ▸ hw.2 ![x₀, y] (by rw [Subgrid.mem_verts, Fin.forall_fin_two]; simp [L])
      (hw' ▸ (adjInDim_zero_pair2 hx.symm y).gridAdj)

private lemma no_dt_five_edges_dim2 {O₂ : GridOrientation 2} {S₂ : Subgrid 2}
    (hUSO : IsUSO O₂ S₂) (hDT : ¬ContainsOrientation O₂ S₂ doubleTwist dtSubgrid)
    {x₀ c x₁ y₀ y₁ : ℕ} (hx₀ : x₀ ∈ S₂.blocks 0) (hc : c ∈ S₂.blocks 0) (hx₁ : x₁ ∈ S₂.blocks 0)
    (hy₀ : y₀ ∈ S₂.blocks 1) (hy₁ : y₁ ∈ S₂.blocks 1)
    (hxc : x₀ ≠ c) (hcx₁ : c ≠ x₁) (hx₀₁ : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (h_x₀ : O₂.arc ![x₀, y₀] ![x₀, y₁]) (h_c : O₂.arc ![c, y₁] ![c, y₀])
    (h_x₁ : O₂.arc ![x₁, y₀] ![x₁, y₁]) (h_bot : O₂.arc ![x₀, y₀] ![c, y₀])
    (h_top : O₂.arc ![c, y₁] ![x₁, y₁]) : False := by
  have hsq1 := square_parallel_iff_dim2 hUSO hx₀ hc hy₀ hy₁ hxc hy
  have hsq2 := square_parallel_iff_dim2 hUSO hc hx₁ hy₀ hy₁ hcx₁ hy
  have h_top1 : O₂.arc ![x₀, y₁] ![c, y₁] :=
    ((hsq1.resolve_right fun h ↦ O₂.arc_asymm h_c (h.mp h_x₀)).mp h_bot)
  have h_bot2 : O₂.arc ![c, y₀] ![x₁, y₀] :=
    ((hsq2.resolve_right fun h ↦ O₂.arc_asymm h_c (h.mpr h_x₁)).mpr h_top)
  have h_long0 : O₂.arc ![x₀, y₀] ![x₁, y₀] :=
    arc_trans_row_dim2 hUSO hx₀ hc hx₁ hy₀ hx₀₁ h_bot h_bot2
  have h_long1 : O₂.arc ![x₀, y₁] ![x₁, y₁] :=
    arc_trans_row_dim2 hUSO hx₀ hc hx₁ hy₁ hx₀₁ h_top1 h_top
  let F : Subgrid 2 := ⟨![{x₀, c, x₁}, {y₀, y₁}], fun i ↦ by fin_cases i <;> simp⟩
  have hFS₂ : F ≤ S₂ := by
    intro i z hz; fin_cases i <;> dsimp [F] at hz <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    · rcases hz with rfl | rfl | rfl <;> assumption
    · rcases hz with rfl | rfl <;> assumption
  have hsF : IsSourceIn O₂ F ![x₀, y₀] := by
    refine ⟨by rw [Subgrid.mem_verts, Fin.forall_fin_two]; simp [F], fun z hz hadj ↦ ?_⟩
    rw [Subgrid.mem_verts, Fin.forall_fin_two] at hz; dsimp [F] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hadj with ⟨i, hi⟩; fin_cases i
    · rw [vec2_eq z, ← hi.2 1 (by decide)]
      rcases hz.1 with h0 | rfl | rfl
      · exact False.elim (hi.1 h0.symm)
      · exact h_bot
      · exact h_long0
    · rw [vec2_eq z, ← hi.2 0 (by decide), hz.2.resolve_left hi.1.symm]; exact h_x₀
  have htF : IsSinkIn O₂ F ![x₁, y₁] := by
    refine ⟨by rw [Subgrid.mem_verts, Fin.forall_fin_two]; simp [F], fun z hz hadj ↦ ?_⟩
    rw [Subgrid.mem_verts, Fin.forall_fin_two] at hz; dsimp [F] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hadj with ⟨i, hi⟩; fin_cases i
    · rw [vec2_eq z, ← hi.2 1 (by decide)]
      rcases hz.1 with rfl | rfl | h1
      · exact h_long1
      · exact h_top
      · exact False.elim (hi.1 h1.symm)
    · rw [vec2_eq z, ← hi.2 0 (by decide), hz.2.resolve_right hi.1.symm]; exact h_x₁
  exact O₂.arc_asymm h_c (arc_row_of_not_containsOrientation_doubleTwist hUSO hDT hFS₂ hsF htF
    hy (by simp [F]) hxc.symm)

lemma square_slice1 {O : GridOrientation 3} {S : Subgrid 3} (hUSO : IsUSO O S)
    {x₀ x₁ b z₀ z₁ : ℕ} (hx₀ : x₀ ∈ S.blocks 0) (hx₁ : x₁ ∈ S.blocks 0)
    (hb : b ∈ S.blocks 1) (hz₀ : z₀ ∈ S.blocks 2) (hz₁ : z₁ ∈ S.blocks 2)
    (hx : x₀ ≠ x₁) (hz : z₀ ≠ z₁) :
    (O.arc ![x₀, b, z₀] ![x₁, b, z₀] ↔ O.arc ![x₀, b, z₁] ![x₁, b, z₁]) ∨
    (O.arc ![x₀, b, z₀] ![x₀, b, z₁] ↔ O.arc ![x₁, b, z₀] ![x₁, b, z₁]) := by
  simpa using square_parallel_iff_dim2 (isUSO_slice1 hUSO hb) hx₀ hx₁ hz₀ hz₁ hx hz

private lemma perm_swap01_vec (a b c : ℕ) :
    (![b, a, c] : Fin 3 → ℕ) ∘ (Equiv.swap (0 : Fin 3) 1).symm = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

lemma perm_swap12_vec (a b c : ℕ) :
    (![a, c, b] : Fin 3 → ℕ) ∘ (Equiv.swap (1 : Fin 3) 2).symm = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

lemma square_slice0 {O : GridOrientation 3} {S : Subgrid 3} (hUSO : IsUSO O S)
    {a y₀ y₁ z₀ z₁ : ℕ} (ha : a ∈ S.blocks 0) (hy₀ : y₀ ∈ S.blocks 1) (hy₁ : y₁ ∈ S.blocks 1)
    (hz₀ : z₀ ∈ S.blocks 2) (hz₁ : z₁ ∈ S.blocks 2) (hy : y₀ ≠ y₁) (hz : z₀ ≠ z₁) :
    (O.arc ![a, y₀, z₀] ![a, y₁, z₀] ↔ O.arc ![a, y₀, z₁] ![a, y₁, z₁]) ∨
    (O.arc ![a, y₀, z₀] ![a, y₀, z₁] ↔ O.arc ![a, y₁, z₀] ![a, y₁, z₁]) := by
  have h := square_slice1 ((GridIso.perm (Equiv.swap 0 1) O S).isUSO_iff.mp hUSO)
    (x₀ := y₀) (x₁ := y₁) (b := a) (z₀ := z₀) (z₁ := z₁) hy₀ hy₁ ha hz₀ hz₁ hy hz
  simpa only [GridOrientation.perm_arc, perm_swap01_vec] using h

lemma square_slice2 {O : GridOrientation 3} {S : Subgrid 3} (hUSO : IsUSO O S)
    {x₀ x₁ y₀ y₁ c : ℕ} (hx₀ : x₀ ∈ S.blocks 0) (hx₁ : x₁ ∈ S.blocks 0)
    (hy₀ : y₀ ∈ S.blocks 1) (hy₁ : y₁ ∈ S.blocks 1) (hc : c ∈ S.blocks 2)
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    (O.arc ![x₀, y₀, c] ![x₁, y₀, c] ↔ O.arc ![x₀, y₁, c] ![x₁, y₁, c]) ∨
    (O.arc ![x₀, y₀, c] ![x₀, y₁, c] ↔ O.arc ![x₁, y₀, c] ![x₁, y₁, c]) := by
  have h := square_slice1 ((GridIso.perm (Equiv.swap 1 2) O S).isUSO_iff.mp hUSO)
    (x₀ := x₀) (x₁ := x₁) (b := c) (z₀ := y₀) (z₁ := y₁) hx₀ hx₁ hc hy₀ hy₁ hx hy
  simpa only [GridOrientation.perm_arc, perm_swap12_vec] using h

private lemma isSinkIn_spanSubgrid3 {O : GridOrientation 3} {a₀ b₀ a₁ b₁ a₂ b₂ : ℕ}
    (h0 : O.arc ![b₀, a₁, a₂] ![a₀, a₁, a₂])
    (h1 : O.arc ![a₀, b₁, a₂] ![a₀, a₁, a₂])
    (h2 : O.arc ![a₀, a₁, b₂] ![a₀, a₁, a₂]) :
    IsSinkIn O (spanSubgrid ![a₀, a₁, a₂] ![b₀, b₁, b₂]) ![a₀, a₁, a₂] := by
  refine ⟨left_mem_spanSubgrid_verts _ _, fun z hz hadj ↦ ?_⟩
  rw [mem_spanSubgrid_verts] at hz
  rcases hadj with ⟨i, hi⟩; fin_cases i
  · rw [vec3_eq z, (hz 0).resolve_left hi.1.symm, ← hi.2 1 (by decide), ← hi.2 2 (by decide)]
    exact h0
  · rw [vec3_eq z, ← hi.2 0 (by decide), (hz 1).resolve_left hi.1.symm, ← hi.2 2 (by decide)]
    exact h1
  · rw [vec3_eq z, ← hi.2 0 (by decide), ← hi.2 1 (by decide), (hz 2).resolve_left hi.1.symm]
    exact h2

private lemma isSourceIn_spanSubgrid3 {O : GridOrientation 3} {a₀ b₀ a₁ b₁ a₂ b₂ : ℕ}
    (h0 : O.arc ![a₀, a₁, a₂] ![b₀, a₁, a₂])
    (h1 : O.arc ![a₀, a₁, a₂] ![a₀, b₁, a₂])
    (h2 : O.arc ![a₀, a₁, a₂] ![a₀, a₁, b₂]) :
    IsSourceIn O (spanSubgrid ![a₀, a₁, a₂] ![b₀, b₁, b₂]) ![a₀, a₁, a₂] :=
  isSinkIn_spanSubgrid3 (O := O.reverse) h0 h1 h2

private lemma not_nac1_of_cube {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S)
    {a₀ c s₁ t₁ s₂ t₂ : ℕ} (ha₀ : a₀ ∈ S.blocks 0) (hc : c ∈ S.blocks 0)
    (hs₁ : s₁ ∈ S.blocks 1) (ht₁ : t₁ ∈ S.blocks 1)
    (hs₂ : s₂ ∈ S.blocks 2) (ht₂ : t₂ ∈ S.blocks 2)
    (h0 : a₀ ≠ c) (h1 : s₁ ≠ t₁) (h2 : s₂ ≠ t₂)
    (hc_s1 : O.arc ![c, s₁, t₂] ![c, s₁, s₂]) (hc_t1 : O.arc ![c, t₁, t₂] ![c, t₁, s₂])
    (ha_s1 : O.arc ![a₀, s₁, s₂] ![a₀, s₁, t₂]) (ha_t1 : O.arc ![a₀, t₁, s₂] ![a₀, t₁, t₂])
    (h0_ss : O.arc ![a₀, s₁, s₂] ![c, s₁, s₂]) (h0_tt : O.arc ![c, t₁, t₂] ![a₀, t₁, t₂])
    (h1_a : O.arc ![a₀, s₁, s₂] ![a₀, t₁, s₂] ∨ O.arc ![a₀, s₁, t₂] ![a₀, t₁, t₂]) : False := by
  have hsq_s1 := square_slice1 hUSO ha₀ hc hs₁ hs₂ ht₂ h0 h2
  have hsq_t1 := square_slice1 hUSO ha₀ hc ht₁ hs₂ ht₂ h0 h2
  have h0_st : O.arc ![a₀, s₁, t₂] ![c, s₁, t₂] :=
    (hsq_s1.resolve_right fun h ↦ O.arc_asymm hc_s1 (h.mp ha_s1)).mp h0_ss
  have h0_ts : O.arc ![c, t₁, s₂] ![a₀, t₁, s₂] :=
    (O.not_arc_iff_arc ⟨0, h0, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩).mp
      fun h ↦ O.arc_asymm h0_tt
        ((hsq_t1.resolve_right fun h' ↦ O.arc_asymm hc_t1 (h'.mp ha_t1)).mp h)
  have hsq_s2 := square_slice2 hUSO ha₀ hc hs₁ ht₁ hs₂ h0 h1
  have hsq_t2 := square_slice2 hUSO ha₀ hc hs₁ ht₁ ht₂ h0 h1
  have h1_s2_iff : O.arc ![a₀, s₁, s₂] ![a₀, t₁, s₂] ↔ O.arc ![c, s₁, s₂] ![c, t₁, s₂] :=
    hsq_s2.resolve_left fun h ↦ O.arc_asymm h0_ts (h.mp h0_ss)
  have h1_t2_iff : O.arc ![a₀, s₁, t₂] ![a₀, t₁, t₂] ↔ O.arc ![c, s₁, t₂] ![c, t₁, t₂] :=
    hsq_t2.resolve_left fun h ↦ O.arc_asymm h0_tt (h.mp h0_st)
  let T := spanSubgrid ![a₀, s₁, s₂] ![c, t₁, t₂]
  have hTS : T ≤ S := spanSubgrid_le_of_mem_verts
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [ha₀, hs₁, hs₂])
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hc, ht₁, ht₂])
  have himp1 : O.arc ![a₀, s₁, t₂] ![a₀, t₁, t₂] → O.arc ![c, s₁, s₂] ![c, t₁, s₂] := by
    intro hat2
    by_contra hnot
    have hrev : O.arc ![c, t₁, s₂] ![c, s₁, s₂] :=
      (O.not_arc_iff_arc ⟨1, h1, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩).mp hnot
    have hT1 : spanSubgrid ![a₀, t₁, t₂] ![c, s₁, s₂] = T :=
      Subgrid.ext (funext fun i ↦ by fin_cases i <;> simp [T, Finset.pair_comm])
    have hT2 : spanSubgrid ![c, s₁, s₂] ![a₀, t₁, t₂] = T :=
      Subgrid.ext (funext fun i ↦ by fin_cases i <;> simp [T, Finset.pair_comm])
    have hsink1 : IsSinkIn O T ![a₀, t₁, t₂] := hT1 ▸ isSinkIn_spanSubgrid3 h0_tt hat2 ha_t1
    have hsink2 : IsSinkIn O T ![c, s₁, s₂] := hT2 ▸ isSinkIn_spanSubgrid3 h0_ss hrev hc_s1
    rcases hUSO T hTS with ⟨_, _, huniq⟩
    exact h0 (congrFun ((huniq _ hsink1).trans (huniq _ hsink2).symm) 0)
  have himp2 : O.arc ![a₀, s₁, s₂] ![a₀, t₁, s₂] → O.arc ![c, s₁, t₂] ![c, t₁, t₂] := by
    intro has2
    by_contra hnot
    have hrev : O.arc ![c, t₁, t₂] ![c, s₁, t₂] :=
      (O.not_arc_iff_arc ⟨1, h1, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩).mp hnot
    have hT2 : spanSubgrid ![c, t₁, t₂] ![a₀, s₁, s₂] = T :=
      Subgrid.ext (funext fun i ↦ by fin_cases i <;> simp [T, Finset.pair_comm])
    have hsrc1 : IsSourceIn O T ![a₀, s₁, s₂] := isSourceIn_spanSubgrid3 h0_ss has2 ha_s1
    have hsrc2 : IsSourceIn O T ![c, t₁, t₂] := hT2 ▸ isSourceIn_spanSubgrid3 h0_tt hrev hc_t1
    rcases hUSO.existsUnique_isSourceIn hTS with ⟨_, _, huniq⟩
    exact h0 (congrFun ((huniq _ hsrc1).trans (huniq _ hsrc2).symm) 0)
  have h1_cs : O.arc ![c, s₁, s₂] ![c, t₁, s₂] := h1_a.elim h1_s2_iff.mp himp1
  have h1_as : O.arc ![a₀, s₁, s₂] ![a₀, t₁, s₂] := h1_s2_iff.mpr h1_cs
  have h1_ct : O.arc ![c, s₁, t₂] ![c, t₁, t₂] := himp2 h1_as
  have h1_at : O.arc ![a₀, s₁, t₂] ![a₀, t₁, t₂] := h1_t2_iff.mpr h1_ct
  let σ := Equiv.swap (0 : Fin 3) 1
  have hAvoid' : AvoidsThreeDimForbidden (O.perm σ) (S.perm σ) :=
    (GridIso.perm σ O S).avoidsThreeDimForbidden_iff.mp hAvoid
  have hne : ∀ i : Fin 3, (![s₁, a₀, s₂] : Fin 3 → ℕ) i ≠ (![t₁, c, t₂] : Fin 3 → ℕ) i := by
    intro i; fin_cases i; exacts [h1, h0, h2]
  have hle' : spanSubgrid ![s₁, a₀, s₂] ![t₁, c, t₂] ≤ S.perm σ := spanSubgrid_le_of_mem_verts
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hs₁, ha₀, hs₂])
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [ht₁, hc, ht₂])
  have hcomp (u : Fin 3 → ℕ) : cube3Embed ![s₁, a₀, s₂] ![t₁, c, t₂] u ∘ σ.symm =
      ![if u 1 = 3 then a₀ else c, if u 0 = 1 then s₁ else t₁, if u 2 = 5 then s₂ else t₂] := by
    ext i; fin_cases i <;> rfl
  refine hAvoid'.2.1 ⟨spanSubgrid ![s₁, a₀, s₂] ![t₁, c, t₂], hle',
    ⟨(gridIsoSpanSubgrid3 hne fun u hu v hv harc ↦ ?_).symm⟩⟩
  rw [GridOrientation.perm_arc, hcomp u, hcomp v]
  rcases nac1_arc_cases u hu v hv harc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h1_as, h1_at, h1_cs, h1_ct, h0_ss, h0_st, h0_ts, h0_tt, ha_s1, ha_t1, hc_s1, hc_t1]

lemma not_nac2_of_cube {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S)
    {s t : Fin 3 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    (h0 : s 0 ≠ t 0) (h1 : s 1 ≠ t 1) (h2 : s 2 ≠ t 2)
    (hv1u0 : O.arc ![t 0, s 1, t 2] ![t 0, s 1, s 2])
    (hv0u1 : O.arc ![s 0, t 1, t 2] ![s 0, t 1, s 2]) : False := by
  have hs_mem := Subgrid.mem_verts.mp hs.1; have ht_mem := Subgrid.mem_verts.mp ht.1
  have hs_eq := vec3_eq s; have ht_eq := vec3_eq t
  have h_su0 : O.arc ![s 0, s 1, s 2] ![t 0, s 1, s 2] := hs_eq ▸ hs.2 ![t 0, s 1, s 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [ht_mem 0, hs_mem 1, hs_mem 2])
    ⟨0, h0, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩
  have h_su1 : O.arc ![s 0, s 1, s 2] ![s 0, t 1, s 2] := hs_eq ▸ hs.2 ![s 0, t 1, s 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hs_mem 0, ht_mem 1, hs_mem 2])
    ⟨1, h1, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩
  have h_su2 : O.arc ![s 0, s 1, s 2] ![s 0, s 1, t 2] := hs_eq ▸ hs.2 ![s 0, s 1, t 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hs_mem 0, hs_mem 1, ht_mem 2])
    ⟨2, h2, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩
  have h_v0t : O.arc ![s 0, t 1, t 2] ![t 0, t 1, t 2] := ht_eq ▸ ht.2 ![s 0, t 1, t 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hs_mem 0, ht_mem 1, ht_mem 2])
    ⟨0, h0.symm, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩
  have h_v1t : O.arc ![t 0, s 1, t 2] ![t 0, t 1, t 2] := ht_eq ▸ ht.2 ![t 0, s 1, t 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [ht_mem 0, hs_mem 1, ht_mem 2])
    ⟨1, h1.symm, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩
  have h_v2t : O.arc ![t 0, t 1, s 2] ![t 0, t 1, t 2] := ht_eq ▸ ht.2 ![t 0, t 1, s 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [ht_mem 0, ht_mem 1, hs_mem 2])
    ⟨2, h2.symm, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩
  have hsq_s1 := square_slice1 hUSO (hs_mem 0) (ht_mem 0) (hs_mem 1) (hs_mem 2) (ht_mem 2) h0 h2
  have hsq_t1 := square_slice1 hUSO (hs_mem 0) (ht_mem 0) (ht_mem 1) (hs_mem 2) (ht_mem 2) h0 h2
  have hsq_s0 := square_slice0 hUSO (hs_mem 0) (hs_mem 1) (ht_mem 1) (hs_mem 2) (ht_mem 2) h1 h2
  have hsq_t0 := square_slice0 hUSO (ht_mem 0) (hs_mem 1) (ht_mem 1) (hs_mem 2) (ht_mem 2) h1 h2
  have h_u2v1 : O.arc ![s 0, s 1, t 2] ![t 0, s 1, t 2] :=
    (hsq_s1.resolve_right fun h ↦ O.arc_asymm hv1u0 (h.mp h_su2)).mp h_su0
  have h_u1v2 : O.arc ![s 0, t 1, s 2] ![t 0, t 1, s 2] :=
    (hsq_t1.resolve_right fun h ↦ O.arc_asymm hv0u1 (h.mpr h_v2t)).mpr h_v0t
  have h_u2v0 : O.arc ![s 0, s 1, t 2] ![s 0, t 1, t 2] :=
    (hsq_s0.resolve_right fun h ↦ O.arc_asymm hv0u1 (h.mp h_su2)).mp h_su1
  have h_u0v2 : O.arc ![t 0, s 1, s 2] ![t 0, t 1, s 2] :=
    (hsq_t0.resolve_right fun h ↦ O.arc_asymm hv1u0 (h.mpr h_v2t)).mpr h_v1t
  have hne : ∀ i : Fin 3, (![s 0, t 1, s 2] : Fin 3 → ℕ) i ≠ (![t 0, s 1, t 2] : Fin 3 → ℕ) i := by
    intro i; fin_cases i; exacts [h0, h1.symm, h2]
  have hle : spanSubgrid ![s 0, t 1, s 2] ![t 0, s 1, t 2] ≤ S := spanSubgrid_le_of_mem_verts
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hs_mem 0, ht_mem 1, hs_mem 2])
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [ht_mem 0, hs_mem 1, ht_mem 2])
  refine hAvoid.2.2 ⟨spanSubgrid ![s 0, t 1, s 2] ![t 0, s 1, t 2], hle,
    ⟨(gridIsoSpanSubgrid3 hne fun u hu v hv harc ↦ ?_).symm⟩⟩
  rcases nac2_arc_cases u hu v hv harc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    dsimp only [cube3Embed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Nat.reduceEqDiff]
  exacts [h_u1v2, h_v0t, h_su0, h_u2v1, h_su1, h_u2v0, h_u0v2, h_v1t, h_su2, h_v2t, hv0u1, hv1u0]

lemma adj3_0 {x₁ x₂ : ℕ} (h : x₁ ≠ x₂) (y z : ℕ) : GridAdj ![x₁, y, z] ![x₂, y, z] :=
  ⟨0, h, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩

lemma adj3_1 (x : ℕ) {y₁ y₂ : ℕ} (h : y₁ ≠ y₂) (z : ℕ) : GridAdj ![x, y₁, z] ![x, y₂, z] :=
  ⟨1, h, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩

lemma adj3_2 (x y : ℕ) {z₁ z₂ : ℕ} (h : z₁ ≠ z₂) : GridAdj ![x, y, z₁] ![x, y, z₂] :=
  ⟨2, h, fun j hj ↦ by fin_cases j <;> first | contradiction | rfl⟩

private lemma not_back_fiber_zero {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S)
    {s t : Fin 3 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    {c : ℕ} (hc : c ∈ S.blocks 0) (hcs : c ≠ s 0) (hct : c ≠ t 0)
    (h1 : s 1 ≠ t 1) (h2 : s 2 ≠ t 2)
    (hc_s1 : O.arc ![c, s 1, t 2] ![c, s 1, s 2])
    (hc_t1 : O.arc ![c, t 1, t 2] ![c, t 1, s 2]) : False := by
  have hs_mem := Subgrid.mem_verts.mp hs.1; have ht_mem := Subgrid.mem_verts.mp ht.1
  have hs_eq := vec3_eq s; have ht_eq := vec3_eq t
  have h_sc : O.arc ![s 0, s 1, s 2] ![c, s 1, s 2] := hs_eq ▸ hs.2 ![c, s 1, s 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hc, hs_mem 1, hs_mem 2])
    (hs_eq.symm ▸ adj3_0 hcs.symm (s 1) (s 2))
  have h_st1 : O.arc ![s 0, s 1, s 2] ![s 0, t 1, s 2] := hs_eq ▸ hs.2 ![s 0, t 1, s 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hs_mem 0, ht_mem 1, hs_mem 2])
    (hs_eq.symm ▸ adj3_1 (s 0) h1 (s 2))
  have h_st2 : O.arc ![s 0, s 1, s 2] ![s 0, s 1, t 2] := hs_eq ▸ hs.2 ![s 0, s 1, t 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hs_mem 0, hs_mem 1, ht_mem 2])
    (hs_eq.symm ▸ adj3_2 (s 0) (s 1) h2)
  have h_ct : O.arc ![c, t 1, t 2] ![t 0, t 1, t 2] := ht_eq ▸ ht.2 ![c, t 1, t 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [hc, ht_mem 1, ht_mem 2])
    (ht_eq.symm ▸ adj3_0 hct.symm (t 1) (t 2))
  have h_t1t : O.arc ![t 0, s 1, t 2] ![t 0, t 1, t 2] := ht_eq ▸ ht.2 ![t 0, s 1, t 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [ht_mem 0, hs_mem 1, ht_mem 2])
    (ht_eq.symm ▸ adj3_1 (t 0) h1.symm (t 2))
  have h_t2t : O.arc ![t 0, t 1, s 2] ![t 0, t 1, t 2] := ht_eq ▸ ht.2 ![t 0, t 1, s 2]
    (by rw [Subgrid.mem_verts]; intro i; fin_cases i; exacts [ht_mem 0, ht_mem 1, hs_mem 2])
    (ht_eq.symm ▸ adj3_2 (t 0) (t 1) h2.symm)
  by_cases h0 : s 0 = t 0
  · exact not_nac1_of_cube hUSO hAvoid (hs_mem 0) hc (hs_mem 1) (ht_mem 1) (hs_mem 2) (ht_mem 2)
      hcs.symm h1 h2 hc_s1 hc_t1 h_st2 (h0 ▸ h_t2t) h_sc (h0 ▸ h_ct) (Or.inl h_st1)
  · rcases O.arc_total (adj3_2 (t 0) (s 1) h2) with hu0v1 | hv1u0
    · have h_t0c_t2 : O.arc ![t 0, s 1, t 2] ![c, s 1, t 2] :=
        (O.not_arc_iff_arc (adj3_0 hct (s 1) (t 2))).mp fun h ↦
          no_dt_five_edges_dim2 (isUSO_slice1 hUSO (hs_mem 1))
            (not_contains_dt_slice1 hAvoid (hs_mem 1)) (hs_mem 0) hc (ht_mem 0) (hs_mem 2)
            (ht_mem 2) hcs.symm hct h0 h2 ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr h_st2)
            ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr hc_s1)
            ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr hu0v1)
            ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr h_sc)
            ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr h)
      have hsq := square_slice1 hUSO (ht_mem 0) hc (hs_mem 1) (hs_mem 2) (ht_mem 2) hct.symm h2
      have h_t0c_s2 : O.arc ![t 0, s 1, s 2] ![c, s 1, s 2] :=
        (hsq.resolve_right fun h ↦ O.arc_asymm hc_s1 (h.mp hu0v1)).mpr h_t0c_t2
      exact not_nac1_of_cube hUSO hAvoid (ht_mem 0) hc (hs_mem 1) (ht_mem 1) (hs_mem 2) (ht_mem 2)
        hct.symm h1 h2 hc_s1 hc_t1 hu0v1 h_t2t h_t0c_s2 h_ct (Or.inr h_t1t)
    · rcases O.arc_total (adj3_2 (s 0) (t 1) h2) with hu1v0 | hv0u1
      · have h_cs0_s2 : O.arc ![c, t 1, s 2] ![s 0, t 1, s 2] :=
          (O.not_arc_iff_arc (adj3_0 hcs.symm (t 1) (s 2))).mp fun h ↦
            no_dt_five_edges_dim2 (isUSO_slice1 hUSO (ht_mem 1))
              (not_contains_dt_slice1 hAvoid (ht_mem 1)) (hs_mem 0) hc (ht_mem 0) (hs_mem 2)
              (ht_mem 2) hcs.symm hct h0 h2 ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr hu1v0)
              ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr hc_t1)
              ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr h_t2t)
              ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr h)
              ((slice1Orientation_arc_pair _ _ _ _ _ _).mpr h_ct)
        have hsq := square_slice1 hUSO (hs_mem 0) hc (ht_mem 1) (hs_mem 2) (ht_mem 2) hcs.symm h2
        have h_cs0_t2 : O.arc ![c, t 1, t 2] ![s 0, t 1, t 2] :=
          (O.not_arc_iff_arc (adj3_0 hcs.symm (t 1) (t 2))).mp fun h ↦ O.arc_asymm h_cs0_s2
            ((hsq.resolve_right fun h' ↦ O.arc_asymm hc_t1 (h'.mp hu1v0)).mpr h)
        exact not_nac1_of_cube hUSO hAvoid (hs_mem 0) hc (hs_mem 1) (ht_mem 1) (hs_mem 2) (ht_mem 2)
          hcs.symm h1 h2 hc_s1 hc_t1 h_st2 hu1v0 h_sc h_cs0_t2 (Or.inl h_st1)
      · exact not_nac2_of_cube hUSO hAvoid hs ht h0 h1 h2 hv1u0 hv0u1

lemma fiber_square_arc_zero {O : GridOrientation 3} {S : Subgrid 3}
    (hUSO : IsUSO O S) (hAvoid : AvoidsThreeDimForbidden O S)
    {s t : Fin 3 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    {c : ℕ} (hc : c ∈ S.blocks 0) (hcs : c ≠ s 0) (hct : c ≠ t 0)
    (h1 : s 1 ≠ t 1) (h2 : s 2 ≠ t 2) :
    (O.arc ![c, s 1, s 2] ![c, t 1, s 2] ∧ O.arc ![c, t 1, s 2] ![c, t 1, t 2]) ∨
    (O.arc ![c, s 1, s 2] ![c, s 1, t 2] ∧ O.arc ![c, s 1, t 2] ![c, t 1, t 2]) := by
  have hs_mem := Subgrid.mem_verts.mp hs.1; have ht_mem := Subgrid.mem_verts.mp ht.1
  have hno2 : ¬(O.arc ![c, s 1, t 2] ![c, s 1, s 2] ∧ O.arc ![c, t 1, t 2] ![c, t 1, s 2]) :=
    fun ⟨hA, hB⟩ ↦ not_back_fiber_zero hUSO hAvoid hs ht hc hcs hct h1 h2 hA hB
  let σ := Equiv.swap (1 : Fin 3) 2; let e := GridIso.perm σ O S
  have hno1 : ¬(O.arc ![c, t 1, s 2] ![c, s 1, s 2] ∧ O.arc ![c, t 1, t 2] ![c, s 1, t 2]) := by
    rintro ⟨hA, hB⟩
    have hs' : IsSourceIn (O.perm σ) (S.perm σ) (s ∘ σ) := (e.isSourceIn_iff ⟨s, hs.1⟩).mp hs
    have ht' : IsSinkIn (O.perm σ) (S.perm σ) (t ∘ σ) := (e.isSinkIn_iff ⟨t, ht.1⟩).mp ht
    have hA' : (O.perm σ).arc ![c, (s ∘ σ) 1, (t ∘ σ) 2] ![c, (s ∘ σ) 1, (s ∘ σ) 2] := by
      dsimp [σ]; rw [GridOrientation.perm_arc, perm_swap12_vec, perm_swap12_vec]; exact hA
    have hB' : (O.perm σ).arc ![c, (t ∘ σ) 1, (t ∘ σ) 2] ![c, (t ∘ σ) 1, (s ∘ σ) 2] := by
      dsimp [σ]; rw [GridOrientation.perm_arc, perm_swap12_vec, perm_swap12_vec]; exact hB
    exact not_back_fiber_zero (e.isUSO_iff.mp hUSO) (e.avoidsThreeDimForbidden_iff.mp hAvoid)
      hs' ht' hc hcs hct h2 h1 hA' hB'
  have hsq := square_slice0 hUSO hc (hs_mem 1) (ht_mem 1) (hs_mem 2) (ht_mem 2) h1 h2
  rcases O.arc_total (adj3_1 c h1 (s 2)) with he0s | he0s <;>
    rcases O.arc_total (adj3_1 c h1 (t 2)) with he1s | he1s <;>
    rcases O.arc_total (adj3_2 c (s 1) h2) with hes0 | hes0 <;>
    rcases O.arc_total (adj3_2 c (t 1) h2) with hes1 | hes1
  exacts [Or.inl ⟨he0s, hes1⟩, Or.inr ⟨hes0, he1s⟩, Or.inl ⟨he0s, hes1⟩,
    False.elim (hno2 ⟨hes0, hes1⟩), Or.inl ⟨he0s, hes1⟩,
    False.elim (hsq.elim (fun h ↦ O.arc_asymm he1s (h.mp he0s))
      (fun h ↦ O.arc_asymm hes1 (h.mp hes0))),
    Or.inl ⟨he0s, hes1⟩, False.elim (hno2 ⟨hes0, hes1⟩), Or.inr ⟨hes0, he1s⟩, Or.inr ⟨hes0, he1s⟩,
    False.elim (hsq.elim (fun h ↦ O.arc_asymm he0s (h.mpr he1s))
      (fun h ↦ O.arc_asymm hes0 (h.mpr hes1))),
    False.elim (hno2 ⟨hes0, hes1⟩), False.elim (hno1 ⟨he0s, he1s⟩), False.elim (hno1 ⟨he0s, he1s⟩),
    False.elim (hno1 ⟨he0s, he1s⟩), False.elim (hno1 ⟨he0s, he1s⟩)]
end Papers.arxiv_2604_04097
