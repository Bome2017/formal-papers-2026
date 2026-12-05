module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik,
   "A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe
   Trees", arXiv:2610.10107 (v1), https://arxiv.org/abs/2610.10107. Original paper copyright (c)
   2026 Metrose Metsidik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_10107.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Characteristic Polynomials of Weighted Adjacency-Degree Matrices of Dendrimer and Bethe Trees

This module formalizes Section 3 of `arXiv:2610.10107v1`:

1. **Unified layered block Schur elimination on spherically symmetric finite trees**: working over
   the fraction field `FractionRing ℝ[X]`, we eliminate vertex levels bottom-up via
   `Matrix.det_fromBlocks₁₁`, showing that at each level the top-left block is scalar and the Schur
   complement updates only the diagonal entries at the parent frontier according to the rational
   recurrence of `SimpleGraph.treeRecPoly`.
2. **General characteristic polynomial factorizations**: exact factorizations of
   `((dendrimerTree n k).weightedAdjDegMatrix f g).charpoly` and
   `((betheTree n k).weightedAdjDegMatrix f g).charpoly` for `2 ≤ n`, `2 ≤ k`, and symmetric edge
   weight `f` through `SimpleGraph.treeRecPoly`.
3. **Classical matrix specializations**: squared edge-weight evaluations for the atom-bond
   connectivity (`abcWeight`) and Randić (`randicWeight`) weights at tree degrees `(1, k)`,
   `(k, k)`, and `(k - 1, k)`, together with all twelve characteristic-polynomial specializations
   (Laplacian, signless Laplacian, ABC, Randić, adjacency, and $A_\alpha$ matrices on
   `dendrimerTree n k` and `betheTree n k`).

## Main declarations

- **General characteristic polynomial factorizations (`SimpleGraph`)**:
  `charpoly_weightedAdjDegMatrix_dendrimerTree`, `charpoly_weightedAdjDegMatrix_betheTree`.
- **Squared weight parameter evaluations (`SimpleGraph`)**:
  `abcWeight_one_sq`, `abcWeight_self_sq`, `abcWeight_pred_sq`, `randicWeight_one_sq`,
  `randicWeight_self_sq`, `randicWeight_pred_sq`.
- **Classical specializations on `dendrimerTree n k` (`SimpleGraph`)**:
  `charpoly_lapMatrix_dendrimerTree`, `charpoly_signlessLapMatrix_dendrimerTree`,
  `charpoly_lapMatrix_dendrimerTree_eq_signlessLapMatrix`, `charpoly_abc_dendrimerTree`,
  `charpoly_randic_dendrimerTree`, `charpoly_adjMatrix_dendrimerTree`,
  `charpoly_aAlphaMatrix_dendrimerTree`.
- **Classical specializations on `betheTree n k` (`SimpleGraph`)**:
  `charpoly_lapMatrix_betheTree`, `charpoly_signlessLapMatrix_betheTree`,
  `charpoly_lapMatrix_betheTree_eq_signlessLapMatrix`, `charpoly_abc_betheTree`,
  `charpoly_randic_betheTree`, `charpoly_adjMatrix_betheTree`,
  `charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod`, `charpoly_aAlphaMatrix_betheTree`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2610.10107v1`:
- Section 3 (`\label{thm:D}`): `SimpleGraph.charpoly_weightedAdjDegMatrix_dendrimerTree`.
- Section 3 (`\label{thm:B}`): `SimpleGraph.charpoly_weightedAdjDegMatrix_betheTree`.
- Section 3.1 (`\label{cor:special-cases}`, `\label{tab:Dnk}`):
  `SimpleGraph.abcWeight_one_sq`, `SimpleGraph.abcWeight_self_sq`,
  `SimpleGraph.randicWeight_one_sq`, `SimpleGraph.randicWeight_self_sq`,
  `SimpleGraph.charpoly_lapMatrix_dendrimerTree`,
  `SimpleGraph.charpoly_signlessLapMatrix_dendrimerTree`,
  `SimpleGraph.charpoly_lapMatrix_dendrimerTree_eq_signlessLapMatrix`,
  `SimpleGraph.charpoly_abc_dendrimerTree`, `SimpleGraph.charpoly_randic_dendrimerTree`,
  `SimpleGraph.charpoly_adjMatrix_dendrimerTree`,
  `SimpleGraph.charpoly_aAlphaMatrix_dendrimerTree`.
- Section 3.1 (`\label{cor:special-cases}`, `\label{tab:Bnk}`):
  `SimpleGraph.abcWeight_pred_sq`, `SimpleGraph.randicWeight_pred_sq`,
  `SimpleGraph.charpoly_lapMatrix_betheTree`,
  `SimpleGraph.charpoly_signlessLapMatrix_betheTree`,
  `SimpleGraph.charpoly_lapMatrix_betheTree_eq_signlessLapMatrix`,
  `SimpleGraph.charpoly_abc_betheTree`, `SimpleGraph.charpoly_randic_betheTree`,
  `SimpleGraph.charpoly_adjMatrix_betheTree`,
  `SimpleGraph.charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod`,
  `SimpleGraph.charpoly_aAlphaMatrix_betheTree`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2610_10107

open _root_.SimpleGraph

namespace SimpleGraph

/-! ### Layered Block Schur Elimination Engine on Spherically Symmetric Trees -/

section SchurElimination

private instance instDecidableRelSphericallySymmetricTreeAdj (deg : ℕ → ℕ) :
    DecidableRel (sphericallySymmetricTree deg).Adj :=
  fun u v ↦ decidable_of_iff
    ((v ≠ .root _ ∧ v.parent = u) ∨ (u ≠ .root _ ∧ u.parent = v))
    (by rw [sphericallySymmetricTree_adj, SphericallySymmetricVertex.eq_snoc_parent_iff,
          SphericallySymmetricVertex.eq_snoc_parent_iff])

private abbrev UpperVertex (deg : ℕ → ℕ) (m : ℕ) : Type :=
  {v : SphericallySymmetricVertex deg // v.1.length ≤ m}

private abbrev LevelVertex (deg : ℕ → ℕ) (m : ℕ) : Type :=
  {v : SphericallySymmetricVertex deg // v.1.length = m}

private def upperSuccEquiv (deg : ℕ → ℕ) (m : ℕ) :
    UpperVertex deg (m + 1) ≃ LevelVertex deg (m + 1) ⊕ UpperVertex deg m where
  toFun u :=
    if h : u.1.1.length = m + 1 then Sum.inl ⟨u.1, h⟩
    else Sum.inr ⟨u.1, by omega⟩
  invFun
    | Sum.inl u => ⟨u.1, by omega⟩
    | Sum.inr u => ⟨u.1, by omega⟩
  left_inv u := by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl u => by simp [u.2]
    | Sum.inr u => by
        have hne : u.1.1.length ≠ m + 1 := by have := u.2; omega
        simp [hne]

@[instance_reducible]
private def instUniqueUpperVertexZero (deg : ℕ → ℕ) : Unique (UpperVertex deg 0) where
  default := ⟨.root deg, by simp⟩
  uniq u := by
    apply Subtype.ext
    apply Subtype.ext
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero u.2)

private lemma card_levelVertex {deg : ℕ → ℕ} [Fintype (SphericallySymmetricVertex deg)] (m : ℕ) :
    Fintype.card (LevelVertex deg m) =
      ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) m).card := by
  refine Fintype.card_of_subtype
    ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) m) fun v ↦ ?_
  rw [IsTree.mem_levelFinset_iff, dist_root_sphericallySymmetricTree]

private lemma not_adj_sphericallySymmetricTree_of_length_eq {deg : ℕ → ℕ}
    {u v : SphericallySymmetricVertex deg} (h : u.1.length = v.1.length) :
    ¬ (sphericallySymmetricTree deg).Adj u v := by
  rw [sphericallySymmetricTree_adj]
  rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp at h

private lemma adj_sphericallySymmetricTree_iff_parent_eq {deg : ℕ → ℕ} {m : ℕ}
    {u w : SphericallySymmetricVertex deg} (hu : u.1.length = m + 1) (hw : w.1.length ≤ m) :
    (sphericallySymmetricTree deg).Adj u w ↔ u.parent = w := by
  rw [sphericallySymmetricTree_adj]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, hu_eq⟩)
    · simp only [SphericallySymmetricVertex.snoc_val, List.length_append,
        List.length_singleton] at hw
      omega
    · rw [hu_eq, SphericallySymmetricVertex.parent_snoc]
  · intro hpar
    have hne : u ≠ .root deg := fun h ↦ by
      rw [h, SphericallySymmetricVertex.root_val, List.length_nil] at hu
      omega
    exact Or.inr (SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hne, hpar⟩)

private lemma card_filter_parent_eq {deg : ℕ → ℕ} [Fintype (SphericallySymmetricVertex deg)]
    {m : ℕ} {w : SphericallySymmetricVertex deg} (hw : w.1.length = m) :
    (Finset.univ.filter (fun u : LevelVertex deg (m + 1) ↦ u.1.parent = w)).card = deg m := by
  have hbij :
      (Finset.univ.filter (fun u : LevelVertex deg (m + 1) ↦ u.1.parent = w)).card =
        ((isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) w).card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ?_)
    · have hpar : u.1.parent = w := (Finset.mem_filter.mp hu).2
      have hne : u.1 ≠ .root deg := fun h ↦ by
        have hlen := u.2
        rw [h, SphericallySymmetricVertex.root_val, List.length_nil] at hlen
        omega
      rw [IsTree.mem_childrenFinset_iff, isChild_sphericallySymmetricTree_iff]
      exact SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hne, hpar⟩
    · rw [IsTree.mem_childrenFinset_iff, isChild_sphericallySymmetricTree_iff] at hv
      obtain ⟨c, hc, rfl⟩ := hv
      have hlen : (w.snoc c hc).1.length = m + 1 := by simp [hw]
      refine ⟨⟨w.snoc c hc, hlen⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact SphericallySymmetricVertex.parent_snoc w c hc
  rw [hbij, card_childrenFinset_sphericallySymmetricTree, hw]

private def frontierMatrix {F : Type*} [Field F] (deg : ℕ → ℕ)
    (diagVal edgeVal : ℕ → F) (m : ℕ) (q : F) :
    Matrix (UpperVertex deg m) (UpperVertex deg m) F :=
  Matrix.of fun u v ↦
    if u = v then
      if u.1.1.length = m then q else diagVal u.1.1.length
    else if (sphericallySymmetricTree deg).Adj u.1 v.1 then
      edgeVal (min u.1.1.length v.1.1.length)
    else 0

private lemma frontierMatrix_apply_self {F : Type*} [Field F] (deg : ℕ → ℕ)
    (diagVal edgeVal : ℕ → F) (m : ℕ) (q : F) (u : UpperVertex deg m) :
    frontierMatrix deg diagVal edgeVal m q u u =
      if u.1.1.length = m then q else diagVal u.1.1.length := by
  simp only [frontierMatrix, Matrix.of_apply, ↓reduceIte]

private lemma frontierMatrix_apply_ne {F : Type*} [Field F] (deg : ℕ → ℕ)
    (diagVal edgeVal : ℕ → F) (m : ℕ) (q : F) {u v : UpperVertex deg m} (huv : u ≠ v) :
    frontierMatrix deg diagVal edgeVal m q u v =
      if (sphericallySymmetricTree deg).Adj u.1 v.1 then
        edgeVal (min u.1.1.length v.1.1.length)
      else 0 := by
  simp only [frontierMatrix, Matrix.of_apply, huv, ↓reduceIte]

private lemma det_frontierMatrix_zero {F : Type*} [Field F] (deg : ℕ → ℕ)
    [Fintype (SphericallySymmetricVertex deg)] (diagVal edgeVal : ℕ → F) (q : F) :
    (frontierMatrix deg diagVal edgeVal 0 q).det = q := by
  let _ : Unique (UpperVertex deg 0) := instUniqueUpperVertexZero deg
  rw [Matrix.det_unique, frontierMatrix_apply_self]
  have hlen : (default : UpperVertex deg 0).1.1.length = 0 := rfl
  simp only [hlen, ↓reduceIte]

private lemma det_frontierMatrix_succ {F : Type*} [Field F] {deg : ℕ → ℕ}
    [Fintype (SphericallySymmetricVertex deg)] (diagVal edgeVal : ℕ → F) (m : ℕ) {q : F}
    (hq : q ≠ 0) :
    (frontierMatrix deg diagVal edgeVal (m + 1) q).det =
      q ^ ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) (m + 1)).card *
        (frontierMatrix deg diagVal edgeVal m
          (diagVal m - edgeVal m ^ 2 * (deg m : F) / q)).det := by
  let e := (upperSuccEquiv deg m).symm
  let A : Matrix (LevelVertex deg (m + 1)) (LevelVertex deg (m + 1)) F := q • 1
  let B : Matrix (LevelVertex deg (m + 1)) (UpperVertex deg m) F :=
    Matrix.of fun u w ↦ if u.1.parent = w.1 then edgeVal m else 0
  let C : Matrix (UpperVertex deg m) (LevelVertex deg (m + 1)) F :=
    Matrix.of fun w u ↦ if u.1.parent = w.1 then edgeVal m else 0
  let D : Matrix (UpperVertex deg m) (UpperVertex deg m) F :=
    Matrix.of fun w₁ w₂ ↦
      if w₁ = w₂ then diagVal w₁.1.1.length
      else if (sphericallySymmetricTree deg).Adj w₁.1 w₂.1 then
        edgeVal (min w₁.1.1.length w₂.1.1.length)
      else 0
  have hblock :
      (frontierMatrix deg diagVal edgeVal (m + 1) q).submatrix e e =
        Matrix.fromBlocks A B C D := by
    ext i j
    cases i with
    | inl u =>
      cases j with
      | inl v =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, e, upperSuccEquiv,
          Equiv.coe_fn_symm_mk]
        by_cases huv : u = v
        · subst huv; rw [frontierMatrix_apply_self]
          simp only [A, u.2, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one]
        · have huv' : (⟨u.1, by omega⟩ : UpperVertex deg (m + 1)) ≠ ⟨v.1, by omega⟩ :=
            fun h ↦ huv (Subtype.ext (Subtype.mk.inj h))
          rw [frontierMatrix_apply_ne _ _ _ _ _ huv']
          have hnadj := not_adj_sphericallySymmetricTree_of_length_eq (u.2.trans v.2.symm)
          simp only [A, hnadj, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne huv,
            smul_eq_mul, mul_zero]
      | inr w =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, e, upperSuccEquiv,
          Equiv.coe_fn_symm_mk, B, Matrix.of_apply]
        have hne : (⟨u.1, by omega⟩ : UpperVertex deg (m + 1)) ≠ ⟨w.1, by omega⟩ := fun h ↦ by
          have hlen := congrArg (fun x : UpperVertex deg (m + 1) ↦ x.1.1.length) h
          have hu := u.2; have hw := w.2; dsimp only at hlen; omega
        rw [frontierMatrix_apply_ne _ _ _ _ _ hne]
        have hadj := adj_sphericallySymmetricTree_iff_parent_eq u.2 w.2
        by_cases hpar : u.1.parent = w.1
        · have hwlen : w.1.1.length = m := by
            rw [← hpar, SphericallySymmetricVertex.parent_val, List.length_dropLast, u.2]; omega
          simp only [hadj.mpr hpar, hpar, ↓reduceIte, u.2, hwlen]
          rw [show min (m + 1) m = m by omega]
        · simp only [hadj.not.mpr hpar, hpar, ↓reduceIte]
    | inr w =>
      cases j with
      | inl u =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, e, upperSuccEquiv,
          Equiv.coe_fn_symm_mk, C, Matrix.of_apply]
        have hne : (⟨w.1, by omega⟩ : UpperVertex deg (m + 1)) ≠ ⟨u.1, by omega⟩ := fun h ↦ by
          have hlen := congrArg (fun x : UpperVertex deg (m + 1) ↦ x.1.1.length) h
          have hu := u.2; have hw := w.2; dsimp only at hlen; omega
        rw [frontierMatrix_apply_ne _ _ _ _ _ hne]
        have hadj := adj_sphericallySymmetricTree_iff_parent_eq u.2 w.2
        by_cases hpar : u.1.parent = w.1
        · have hwlen : w.1.1.length = m := by
            rw [← hpar, SphericallySymmetricVertex.parent_val, List.length_dropLast, u.2]; omega
          have hadj_wu : (sphericallySymmetricTree deg).Adj w.1 u.1 := (hadj.mpr hpar).symm
          simp only [hadj_wu, hpar, ↓reduceIte, u.2, hwlen]
          rw [show min m (m + 1) = m by omega]
        · have hnadj_wu : ¬ (sphericallySymmetricTree deg).Adj w.1 u.1 :=
            fun h ↦ hpar (hadj.mp h.symm)
          simp only [hnadj_wu, hpar, ↓reduceIte]
      | inr w₂ =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, upperSuccEquiv,
          Equiv.coe_fn_symm_mk, D, Matrix.of_apply]
        by_cases hww : w = w₂
        · subst hww; rw [frontierMatrix_apply_self]
          have hne_succ : w.1.1.length ≠ m + 1 := by have := w.2; omega
          simp only [hne_succ, ↓reduceIte]
        · have hne : (⟨w.1, by omega⟩ : UpperVertex deg (m + 1)) ≠ ⟨w₂.1, by omega⟩ :=
            fun h ↦ hww (Subtype.ext (Subtype.mk.inj h))
          rw [frontierMatrix_apply_ne _ _ _ _ _ hne]; simp only [hww, ↓reduceIte]
  let _ : Invertible A :=
    ⟨q⁻¹ • 1,
      by dsimp only [A]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
           inv_mul_cancel₀ hq, one_smul],
      by dsimp only [A]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
           mul_inv_cancel₀ hq, one_smul]⟩
  have hdetA : A.det =
      q ^ ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) (m + 1)).card := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, card_levelVertex]
  have hschur :
      D - C * ⅟A * B =
        frontierMatrix deg diagVal edgeVal m (diagVal m - edgeVal m ^ 2 * (deg m : F) / q) := by
    change D - C * (q⁻¹ • 1) * B = _
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext w₁ w₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, D, C, B, Matrix.of_apply,
      smul_eq_mul]
    by_cases hww : w₁ = w₂
    · subst hww; rw [frontierMatrix_apply_self]
      have hterm : ∀ u : LevelVertex deg (m + 1),
          (if u.1.parent = w₁.1 then edgeVal m else 0) *
            (if u.1.parent = w₁.1 then edgeVal m else 0) =
            if u.1.parent = w₁.1 then edgeVal m ^ 2 else 0 := fun u ↦ by split_ifs <;> ring
      simp_rw [hterm]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hwlen : w₁.1.1.length = m
      · simp only [↓reduceIte, hwlen]; rw [card_filter_parent_eq hwlen]; field_simp [hq]
      · simp only [↓reduceIte, hwlen]
        have hempty :
            Finset.univ.filter (fun u : LevelVertex deg (m + 1) ↦ u.1.parent = w₁.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro u _ hpar; apply hwlen
          rw [← hpar, SphericallySymmetricVertex.parent_val, List.length_dropLast, u.2]; omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    · rw [frontierMatrix_apply_ne _ _ _ _ _ hww]
      have hzero : ∑ u : LevelVertex deg (m + 1),
          (if u.1.parent = w₁.1 then edgeVal m else 0) *
            (if u.1.parent = w₂.1 then edgeVal m else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        split_ifs with h1 h2
        · exact absurd (Subtype.ext (h1.symm.trans h2)) hww
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      simp only [hww, ↓reduceIte, hzero, mul_zero, sub_zero]
  rw [← Matrix.det_submatrix_equiv_self e (frontierMatrix deg diagVal edgeVal (m + 1) q),
    hblock, Matrix.det_fromBlocks₁₁, hdetA, hschur]

private lemma prod_div_pow_telescope {F : Type*} [Field F] {a : ℕ → F} (ha : ∀ s, a s ≠ 0)
    {N : ℕ → ℕ} :
    ∀ {r : ℕ}, 1 ≤ r → (∀ s < r, N (s + 1) ≤ N s) →
      (∏ s ∈ Finset.range r, (if s = 0 then a 0 else a s / a (s - 1)) ^ N s) =
        a (r - 1) ^ N r * ∏ s ∈ Finset.range r, a s ^ (N s - N (s + 1)) := by
  intro r hr hmono
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
    · rw [Nat.zero_add, Finset.prod_range_one, Finset.prod_range_one]
      simp only [↓reduceIte, zero_add]
      rw [← pow_add, Nat.add_sub_of_le (hmono 0 Nat.zero_lt_one)]
    · rw [Finset.prod_range_succ, ih hr_pos fun s hs ↦ hmono s (Nat.lt_succ_of_lt hs)]
      have hr_ne : r ≠ 0 := by omega
      simp only [hr_ne, ↓reduceIte, Nat.add_sub_cancel]
      have hcancel : a (r - 1) ^ N r * (a r / a (r - 1)) ^ N r = a r ^ N r := by
        rw [← mul_pow, mul_div_cancel₀ _ (ha (r - 1))]
      have hsplit : a r ^ N r = a r ^ N (r + 1) * a r ^ (N r - N (r + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (hmono r (Nat.lt_succ_self r))]
      calc
        a (r - 1) ^ N r * (∏ s ∈ Finset.range r, a s ^ (N s - N (s + 1))) *
            (a r / a (r - 1)) ^ N r
          = (a (r - 1) ^ N r * (a r / a (r - 1)) ^ N r) *
              ∏ s ∈ Finset.range r, a s ^ (N s - N (s + 1)) := by ring
        _ = a r ^ N r * ∏ s ∈ Finset.range r, a s ^ (N s - N (s + 1)) := by rw [hcancel]
        _ = a r ^ N (r + 1) *
              ((∏ s ∈ Finset.range r, a s ^ (N s - N (s + 1))) *
                a r ^ (N r - N (r + 1))) := by rw [hsplit]; ring
        _ = a r ^ N (r + 1) * ∏ s ∈ Finset.range (r + 1), a s ^ (N s - N (s + 1)) := by
            rw [Finset.prod_range_succ]

private lemma map_charpoly_eq_det_frontierMatrix {F : Type*} [Field F] (ι : ℝ[X] →+* F)
    {deg : ℕ → ℕ} [Fintype (SphericallySymmetricVertex deg)] {n : ℕ} (hdeg_n : deg n = 0)
    (levelDeg : ℕ → ℝ)
    (hdeg_eq : ∀ v : SphericallySymmetricVertex deg,
      (((sphericallySymmetricTree deg).neighborSet v).ncard : ℝ) = levelDeg v.1.length)
    (f : ℝ → ℝ → ℝ) (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    let diagVal : ℕ → F := fun j ↦ ι (Polynomial.X - Polynomial.C (g (levelDeg j)))
    let edgeVal : ℕ → F := fun j ↦ -ι (Polynomial.C (f (levelDeg j) (levelDeg (j + 1))))
    ι (weightedAdjDegMatrix (sphericallySymmetricTree deg) f g).charpoly =
      (frontierMatrix deg diagVal edgeVal n (diagVal n)).det := by
  intro diagVal edgeVal
  let G := sphericallySymmetricTree deg
  let M := weightedAdjDegMatrix G f g
  have hlen_le : ∀ v : SphericallySymmetricVertex deg, v.1.length ≤ n := fun v ↦ by
    by_contra hgt
    have hlt : v.1[n]'(by omega) < deg n := v.2 n (by omega)
    omega
  rw [Matrix.charpoly, RingHom.map_det]
  let e : UpperVertex deg n ≃ SphericallySymmetricVertex deg :=
    Equiv.subtypeUnivEquiv hlen_le
  rw [← Matrix.det_submatrix_equiv_self e (ι.mapMatrix M.charmatrix)]
  congr 1
  ext u v
  simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, e,
    Equiv.subtypeUnivEquiv_apply]
  by_cases huv : u = v
  · subst huv
    rw [frontierMatrix_apply_self, Matrix.charmatrix_apply_eq]
    dsimp only [M]
    rw [weightedAdjDegMatrix_apply_self G f g u.1, ← G.ncard_neighborSet, hdeg_eq u.1]
    split_ifs with hlen
    · rw [hlen]
    · rfl
  · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    rw [frontierMatrix_apply_ne _ _ _ _ _ huv, Matrix.charmatrix_apply_ne _ _ _ huv']
    dsimp only [M]
    by_cases hadj : (sphericallySymmetricTree deg).Adj u.1 v.1
    · rw [weightedAdjDegMatrix_apply_of_adj f g hadj, ← G.ncard_neighborSet,
        ← G.ncard_neighborSet, hdeg_eq u.1, hdeg_eq v.1]
      simp only [hadj, ↓reduceIte, map_neg, edgeVal]
      congr 3
      rcases sphericallySymmetricTree_adj.mp hadj with ⟨c, hc, hv_eq⟩ | ⟨c, hc, hu_eq⟩
      · have hvlen : v.1.1.length = u.1.1.length + 1 := by simp [hv_eq]
        rw [hvlen, show min u.1.1.length (u.1.1.length + 1) = u.1.1.length by omega]
      · have hulen : u.1.1.length = v.1.1.length + 1 := by simp [hu_eq]
        rw [hulen, show min (v.1.1.length + 1) v.1.1.length = v.1.1.length by omega, hf]
    · rw [weightedAdjDegMatrix_apply_of_ne_of_not_adj f g huv' hadj]
      simp only [hadj, ↓reduceIte, map_zero, neg_zero]

private lemma charpoly_weightedAdjDegMatrix_sphericallySymmetricTree {deg : ℕ → ℕ}
    [Fintype (SphericallySymmetricVertex deg)] {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hdeg_zero : 1 ≤ deg 0) (hdeg_n : deg n = 0)
    (hdeg_int : ∀ j, 1 ≤ j → j < n → deg j = k - 1)
    (levelDeg : ℕ → ℝ)
    (hdeg_eq : ∀ v : SphericallySymmetricVertex deg,
      (((sphericallySymmetricTree deg).neighborSet v).ncard : ℝ) = levelDeg v.1.length)
    (hlevel_leaf : levelDeg n = 1)
    (hlevel_int : ∀ j, 1 ≤ j → j < n → levelDeg j = (k : ℝ))
    (f : ℝ → ℝ → ℝ) (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    let N := fun s ↦ ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) (n - s)).card
    (weightedAdjDegMatrix (sphericallySymmetricTree deg) f g).charpoly =
      ((Polynomial.X - Polynomial.C (g (levelDeg 0))) * treeRecPoly f g k (n - 1) -
          Polynomial.C (f (levelDeg 0) (k : ℝ) ^ 2 * (deg 0 : ℝ)) * treeRecPoly f g k (n - 2)) *
        ∏ j ∈ Finset.range n, treeRecPoly f g k j ^ (N j - N (j + 1)) := by
  intro N
  let F := FractionRing ℝ[X]
  let ι : ℝ[X] →+* F := algebraMap ℝ[X] F
  have hι_inj : Function.Injective ι := IsFractionRing.injective ℝ[X] F
  let M := weightedAdjDegMatrix (sphericallySymmetricTree deg) f g
  let diagVal : ℕ → F := fun j ↦ ι (Polynomial.X - Polynomial.C (g (levelDeg j)))
  let edgeVal : ℕ → F := fun j ↦ -ι (Polynomial.C (f (levelDeg j) (levelDeg (j + 1))))
  let P : ℕ → F := fun s ↦ ι (treeRecPoly f g k s)
  have hP : ∀ s, P s ≠ 0 := fun s h0 ↦
    treeRecPoly_ne_zero f g k s (hι_inj (h0.trans (map_zero ι).symm))
  let qseq : ℕ → F := fun s ↦ if s = 0 then P 0 else P s / P (s - 1)
  have hqseq_ne : ∀ s, qseq s ≠ 0 := fun s ↦ by
    dsimp only [qseq]; split_ifs with hs
    · exact hP 0
    · exact div_ne_zero (hP s) (hP (s - 1))
  have hinit : ι M.charpoly = (frontierMatrix deg diagVal edgeVal n (diagVal n)).det :=
    map_charpoly_eq_det_frontierMatrix ι hdeg_n levelDeg hdeg_eq f hf g
  have hstep_rec : ∀ s, s + 1 < n →
      diagVal (n - (s + 1)) - edgeVal (n - (s + 1)) ^ 2 * (deg (n - (s + 1)) : F) / qseq s =
        qseq (s + 1) := by
    intro s hs
    have hj1 : 1 ≤ n - (s + 1) := by omega
    have hjlt : n - (s + 1) < n := by omega
    have hdiag : diagVal (n - (s + 1)) = ι (Polynomial.X - Polynomial.C (g k)) := by
      dsimp only [diagVal]; rw [hlevel_int _ hj1 hjlt]
    have hdeg_cast : (deg (n - (s + 1)) : F) = ι (Polynomial.C ((k : ℝ) - 1)) := by
      rw [hdeg_int _ hj1 hjlt]
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (m := 1) (n := k) (by omega), Nat.cast_one]
      rw [← hcast, map_natCast, map_natCast]
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · have hedge : edgeVal (n - 1) ^ 2 = ι (Polynomial.C (f 1 k ^ 2)) := by
        dsimp only [edgeVal]
        rw [show n - 1 + 1 = n by omega, hlevel_int _ hj1 hjlt, hlevel_leaf, hf (k : ℝ) 1,
          neg_sq, ← map_pow, ← Polynomial.C_pow]
      have hP1 : P 1 = ι (Polynomial.X - Polynomial.C (g k)) * P 0 -
          ι (Polynomial.C (f 1 k ^ 2)) * ι (Polynomial.C ((k : ℝ) - 1)) := by
        dsimp only [P]
        rw [treeRecPoly_one, treeRecPoly_zero, map_sub, map_mul, Polynomial.C_mul, map_mul]
      have h0_ne := hP 0
      rw [Nat.zero_add, hdiag, hedge, hdeg_cast, show qseq 0 = P 0 from rfl,
        show qseq 1 = P 1 / P 0 from rfl, hP1]
      field_simp [h0_ne]
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      have hedge : edgeVal (n - (t + 2)) ^ 2 = ι (Polynomial.C (f k k ^ 2)) := by
        dsimp only [edgeVal]
        rw [show n - (t + 2) + 1 = n - (t + 1) by omega, hlevel_int _ hj1 hjlt,
          hlevel_int _ (by omega) (by omega), neg_sq, ← map_pow, ← Polynomial.C_pow]
      have hPt2 : P (t + 2) = ι (Polynomial.X - Polynomial.C (g k)) * P (t + 1) -
          ι (Polynomial.C (f k k ^ 2)) * ι (Polynomial.C ((k : ℝ) - 1)) * P t := by
        dsimp only [P]
        rw [treeRecPoly_add_two, map_sub, map_mul, map_mul, Polynomial.C_mul, map_mul]
      have h0_ne := hP t; have h1_ne := hP (t + 1)
      rw [hdiag, hedge, hdeg_cast, show qseq (t + 1) = P (t + 1) / P t by simp [qseq],
        show qseq (t + 2) = P (t + 2) / P (t + 1) by simp [qseq], hPt2]
      field_simp [h0_ne, h1_ne]
  have hind : ∀ s, s ≤ n - 1 →
      (frontierMatrix deg diagVal edgeVal n (diagVal n)).det =
        (∏ i ∈ Finset.range s, qseq i ^ N i) *
          (frontierMatrix deg diagVal edgeVal (n - s) (qseq s)).det := by
    intro s hs
    induction s with
    | zero =>
      simp only [Finset.prod_range_zero, Nat.sub_zero, one_mul]
      rw [show diagVal n = qseq 0 by dsimp only [diagVal, qseq, P]; simp [hlevel_leaf]]
    | succ s ih =>
      rw [ih (by omega)]
      have hsub : n - s = (n - (s + 1)) + 1 := by omega
      rw [hsub, det_frontierMatrix_succ (deg := deg) diagVal edgeVal (n - (s + 1)) (hqseq_ne s),
        ← hsub, hstep_rec s (by omega), Finset.prod_range_succ, ← mul_assoc]
  have h_at_pred := hind (n - 1) le_rfl
  rw [show n - (n - 1) = 1 by omega] at h_at_pred
  have hlast := det_frontierMatrix_succ (deg := deg) diagVal edgeVal 0 (hqseq_ne (n - 1))
  rw [det_frontierMatrix_zero] at hlast
  have hdet_full : ι M.charpoly =
      (diagVal 0 - edgeVal 0 ^ 2 * (deg 0 : F) / qseq (n - 1)) *
        ∏ s ∈ Finset.range n, qseq s ^ N s := by
    rw [hinit, h_at_pred, hlast,
      show ((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) 1).card = N (n - 1) by
        dsimp only [N]; rw [show n - (n - 1) = 1 by omega]]
    have hprod : (∏ i ∈ Finset.range (n - 1), qseq i ^ N i) * qseq (n - 1) ^ N (n - 1) =
        ∏ s ∈ Finset.range n, qseq s ^ N s := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.prod_range_succ]
    rw [← mul_assoc, hprod, mul_comm]
  have hN_mono : ∀ s < n, N (s + 1) ≤ N s := by
    intro s hs; dsimp only [N]
    rw [show n - s = (n - (s + 1)) + 1 by omega, card_levelFinset_sphericallySymmetricTree,
      card_levelFinset_sphericallySymmetricTree, Finset.prod_range_succ]
    by_cases htop : s + 1 = n
    · subst htop; simp only [Nat.sub_self, Finset.prod_range_zero, one_mul]; exact hdeg_zero
    · rw [hdeg_int _ (by omega) (by omega)]; exact Nat.le_mul_of_pos_right _ (by omega)
  have htel := prod_div_pow_telescope hP (by omega : 1 ≤ n) hN_mono
  have hNn : N n = 1 := by
    dsimp only [N]; rw [Nat.sub_self, card_levelFinset_sphericallySymmetricTree,
      Finset.prod_range_zero]
  rw [hNn, pow_one] at htel
  have hroot_factor : (diagVal 0 - edgeVal 0 ^ 2 * (deg 0 : F) / qseq (n - 1)) * P (n - 1) =
      ι ((Polynomial.X - Polynomial.C (g (levelDeg 0))) * treeRecPoly f g k (n - 1) -
        Polynomial.C (f (levelDeg 0) (k : ℝ) ^ 2 * (deg 0 : ℝ)) *
          treeRecPoly f g k (n - 2)) := by
    have hq_pred : qseq (n - 1) = P (n - 1) / P (n - 2) := by
      have hne : n - 1 ≠ 0 := by omega
      simp only [qseq, hne, ↓reduceIte, show n - 1 - 1 = n - 2 by omega]
    have hedge0 : edgeVal 0 ^ 2 = ι (Polynomial.C (f (levelDeg 0) (k : ℝ) ^ 2)) := by
      dsimp only [edgeVal]
      rw [zero_add, hlevel_int 1 le_rfl (by omega), neg_sq, ← map_pow, ← Polynomial.C_pow]
    have h1_ne := hP (n - 1); have h2_ne := hP (n - 2)
    rw [hq_pred, hedge0, show (deg 0 : F) = ι (Polynomial.C (deg 0 : ℝ)) by
      rw [map_natCast, map_natCast], map_sub, map_mul, map_mul, Polynomial.C_mul, map_mul]
    dsimp only [diagVal, P] at h1_ne h2_ne ⊢
    field_simp [h1_ne, h2_ne]
  refine hι_inj ?_
  rw [hdet_full, htel, ← mul_assoc, hroot_factor]; symm; rw [map_mul, map_prod]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ map_pow ι (treeRecPoly f g k j) _

end SchurElimination

/-! ### General Characteristic Polynomial Factorizations -/

section GeneralFactorizations

/-- Factorization of the characteristic polynomial of the weighted adjacency-degree matrix
`((dendrimerTree n k).weightedAdjDegMatrix f g).charpoly` of the `n`-layer dendrimer tree $D_{n,k}$
for `2 ≤ n`, `2 ≤ k`, and any symmetric edge-weight function `f` and diagonal function `g` in terms
of `SimpleGraph.treeRecPoly`. -/
theorem charpoly_weightedAdjDegMatrix_dendrimerTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (f : ℝ → ℝ → ℝ) (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix (dendrimerTree n k) f g).charpoly =
      (treeRecPoly f g k n - Polynomial.C (f k k ^ 2) * treeRecPoly f g k (n - 2)) *
        treeRecPoly f g k (n - 1) ^ (k - 1) *
        ∏ j ∈ Finset.range (n - 1),
          treeRecPoly f g k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2)) := by
  let levelDeg : ℕ → ℝ := fun j ↦ if j < n then (k : ℝ) else 1
  have hdeg_eq :
      ∀ v : SphericallySymmetricVertex (dendrimerBranching n k),
        (((sphericallySymmetricTree (dendrimerBranching n k)).neighborSet v).ncard : ℝ) =
          levelDeg v.1.length := fun v ↦ by
    rw [← dendrimerTree_def, (dendrimerTree n k).ncard_neighborSet]
    dsimp only [levelDeg]
    by_cases hv : v.1.length < n
    · simp only [hv, ↓reduceIte, degree_dendrimerTree_of_lt (by omega) hk hv]
    · have hveq : v.1.length = n := le_antisymm (DendrimerVertex.length_le n k v) (by omega)
      simp only [hv, ↓reduceIte, degree_dendrimerTree_of_eq (by omega) hveq, Nat.cast_one]
  have hdeg0 : dendrimerBranching n k 0 = k := by
    simp [dendrimerBranching_def, show n ≠ 0 by omega]
  have hgen :=
    charpoly_weightedAdjDegMatrix_sphericallySymmetricTree (deg := dendrimerBranching n k)
      hn hk (by omega : 1 ≤ dendrimerBranching n k 0) (dendrimerBranching_self n k)
      (fun j hj1 hjlt ↦ by
        simp [dendrimerBranching_def, show n ≠ 0 by omega, show j ≠ 0 by omega, hjlt])
      levelDeg hdeg_eq (by simp [levelDeg]) (fun j _ hjlt ↦ by simp [levelDeg, hjlt]) f hf g
  dsimp only at hgen
  rw [dendrimerTree_def, hgen]
  have hlevel0 : levelDeg 0 = (k : ℝ) := by simp [levelDeg, show 0 < n by omega]
  rw [hlevel0, hdeg0]
  have hroot :
      (Polynomial.X - Polynomial.C (g k)) * treeRecPoly f g k (n - 1) -
          Polynomial.C (f k k ^ 2 * (k : ℝ)) * treeRecPoly f g k (n - 2) =
        treeRecPoly f g k n - Polynomial.C (f k k ^ 2) * treeRecPoly f g k (n - 2) := by
    have hrec :
        treeRecPoly f g k n =
          (Polynomial.X - Polynomial.C (g k)) * treeRecPoly f g k (n - 1) -
            Polynomial.C (f k k ^ 2 * ((k : ℝ) - 1)) * treeRecPoly f g k (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega]
      rw [treeRecPoly_add_two, show n - 2 + 1 = n - 1 by omega]
    have hcoeff :
        Polynomial.C (f k k ^ 2 * (k : ℝ)) =
          Polynomial.C (f k k ^ 2 * ((k : ℝ) - 1)) + Polynomial.C (f k k ^ 2) := by
      rw [← map_add]; congr 1; ring
    rw [hrec, hcoeff]
    ring
  let N := fun s ↦
    ((isTree_sphericallySymmetricTree (dendrimerBranching n k)).levelFinset (.root _)
      (n - s)).card
  have hN_eq : ∀ s, N s = dendrimerBottomLevelCount n k s := fun s ↦ by
    rw [dendrimerBottomLevelCount_def, dendrimerLevelCard_def]
    congr 1
  have hprod :
      (∏ j ∈ Finset.range n, treeRecPoly f g k j ^ (N j - N (j + 1))) =
        (∏ j ∈ Finset.range (n - 1),
            treeRecPoly f g k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2))) *
          treeRecPoly f g k (n - 1) ^ (k - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjlt : j < n - 1 := Finset.mem_range.mp hj
      rw [hN_eq j, hN_eq (j + 1)]
      have hdiff :=
        dendrimerBottomLevelCount_sub_sub (n := n) hk (j := n - j) (by omega) (Nat.sub_le n j)
      rw [show n - (n - j) = j by omega] at hdiff
      rw [hdiff]
    · rw [hN_eq (n - 1), show n - 1 + 1 = n by omega, hN_eq n,
        dendrimerBottomLevelCount_pred_sub_self k (by omega)]
  rw [hroot, hprod]
  ring

/-- Factorization of the characteristic polynomial of the weighted adjacency-degree matrix
`((betheTree n k).weightedAdjDegMatrix f g).charpoly` of the `n`-layer Bethe tree $B_{n,k}$ for
`2 ≤ n`, `2 ≤ k`, and any symmetric edge-weight function `f` and diagonal function `g` in terms of
`SimpleGraph.treeRecPoly`. -/
theorem charpoly_weightedAdjDegMatrix_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (f : ℝ → ℝ → ℝ) (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix (betheTree n k) f g).charpoly =
      ((Polynomial.X - Polynomial.C (g (k - 1 : ℕ))) * treeRecPoly f g k (n - 1) -
          Polynomial.C (f (k - 1 : ℕ) k ^ 2 * ((k - 1 : ℕ) : ℝ)) * treeRecPoly f g k (n - 2)) *
        ∏ j ∈ Finset.range n,
          treeRecPoly f g k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) := by
  let levelDeg : ℕ → ℝ := fun j ↦ if j = 0 then ((k - 1 : ℕ) : ℝ) else if j < n then (k : ℝ) else 1
  have hdeg_eq :
      ∀ v : SphericallySymmetricVertex (betheBranching n k),
        (((sphericallySymmetricTree (betheBranching n k)).neighborSet v).ncard : ℝ) =
          levelDeg v.1.length := fun v ↦ by
    rw [← betheTree_def, (betheTree n k).ncard_neighborSet]
    dsimp only [levelDeg]
    by_cases hv0 : v.1.length = 0
    · simp only [hv0, ↓reduceIte, degree_betheTree_of_eq_zero (by omega) hv0]
    · simp only [hv0, ↓reduceIte]
      by_cases hvn : v.1.length < n
      · simp only [hvn, ↓reduceIte, degree_betheTree_of_pos_of_lt hk (by omega) hvn]
      · have hveq : v.1.length = n := le_antisymm (BetheVertex.length_le n k v) (by omega)
        simp only [hvn, ↓reduceIte, degree_betheTree_of_eq (by omega) hveq, Nat.cast_one]
  have hdeg0 : betheBranching n k 0 = k - 1 := by
    simp [betheBranching_def, show 0 < n by omega]
  have hgen :=
    charpoly_weightedAdjDegMatrix_sphericallySymmetricTree (deg := betheBranching n k)
      hn hk (by rw [hdeg0]; omega) (betheBranching_self n k)
      (fun j _ hjlt ↦ by simp [betheBranching_def, hjlt])
      levelDeg hdeg_eq (by simp [levelDeg, show n ≠ 0 by omega])
      (fun j hj1 hjlt ↦ by simp [levelDeg, show j ≠ 0 by omega, hjlt]) f hf g
  dsimp only at hgen
  rw [betheTree_def, hgen]
  have hlevel0 : levelDeg 0 = ((k - 1 : ℕ) : ℝ) := by simp [levelDeg]
  rw [hlevel0, hdeg0]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjlt : j < n := Finset.mem_range.mp hj
  let N := fun s ↦
    ((isTree_sphericallySymmetricTree (betheBranching n k)).levelFinset (.root _) (n - s)).card
  have hN_eq : ∀ s, N s = betheBottomLevelCount n k s := fun s ↦ by
    rw [betheBottomLevelCount_def, betheLevelCard_def]
    congr 1
  change treeRecPoly f g k j ^ (N j - N (j + 1)) = _
  rw [hN_eq j, hN_eq (j + 1)]
  have hdiff :=
    betheBottomLevelCount_sub_sub (n := n) hk (j := n - j) (by omega) (Nat.sub_le n j)
  rw [show n - (n - j) = j by omega] at hdiff
  rw [hdiff]

end GeneralFactorizations

/-! ### Classical Matrix Specializations and Squared Edge-Weight Parameters -/

section ClassicalSpecializations

/-- Squared atom-bond connectivity weight at pendant-internal degree pair `(1, k)` (`1 ≤ k`):
`abcWeight 1 k ^ 2 = (k - 1) / k`. -/
theorem abcWeight_one_sq {k : ℕ} (hk : 1 ≤ k) :
    abcWeight 1 (k : ℝ) ^ 2 = ((k : ℝ) - 1) / (k : ℝ) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [abcWeight_def, one_mul, show (1 : ℝ) + (k : ℝ) - 2 = (k : ℝ) - 1 by ring,
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]

/-- Squared atom-bond connectivity weight at internal-internal degree pair `(k, k)` (`1 ≤ k`):
`abcWeight k k ^ 2 = 2 * (k - 1) / k ^ 2`. -/
theorem abcWeight_self_sq {k : ℕ} (hk : 1 ≤ k) :
    abcWeight (k : ℝ) (k : ℝ) ^ 2 = 2 * ((k : ℝ) - 1) / (k : ℝ) ^ 2 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [abcWeight_def, show (k : ℝ) + (k : ℝ) - 2 = 2 * ((k : ℝ) - 1) by ring, ← sq,
    Real.sq_sqrt (div_nonneg (by linarith) (sq_nonneg _))]

/-- Squared atom-bond connectivity weight at Bethe root-child degree pair `(k - 1, k)` (`2 ≤ k`):
`abcWeight (k - 1 : ℕ) k ^ 2 = (2 * k - 3) / (k * (k - 1))`. -/
theorem abcWeight_pred_sq {k : ℕ} (hk : 2 ≤ k) :
    abcWeight (k - 1 : ℕ) (k : ℝ) ^ 2 = (2 * (k : ℝ) - 3) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Nat.cast_sub (by omega), Nat.cast_one, abcWeight_def,
    show (k : ℝ) - 1 + (k : ℝ) - 2 = 2 * (k : ℝ) - 3 by ring, mul_comm ((k : ℝ) - 1),
    Real.sq_sqrt (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))]

/-- Squared Randić weight at pendant-internal degree pair `(1, k)` (`1 ≤ k`):
`randicWeight 1 k ^ 2 = 1 / k`. -/
theorem randicWeight_one_sq {k : ℕ} (hk : 1 ≤ k) :
    randicWeight 1 (k : ℝ) ^ 2 = 1 / (k : ℝ) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [randicWeight_def, one_mul, div_pow, one_pow, Real.sq_sqrt (by linarith)]

/-- Squared Randić weight at internal-internal degree pair `(k, k)` (`1 ≤ k`):
`randicWeight k k ^ 2 = 1 / k ^ 2`. -/
theorem randicWeight_self_sq {k : ℕ} (hk : 1 ≤ k) :
    randicWeight (k : ℝ) (k : ℝ) ^ 2 = 1 / (k : ℝ) ^ 2 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [randicWeight_def, ← sq, div_pow, one_pow, Real.sq_sqrt (sq_pos_of_pos (by linarith)).le]

/-- Squared Randić weight at Bethe root-child degree pair `(k - 1, k)` (`2 ≤ k`):
`randicWeight (k - 1 : ℕ) k ^ 2 = 1 / (k * (k - 1))`. -/
theorem randicWeight_pred_sq {k : ℕ} (hk : 2 ≤ k) :
    randicWeight (k - 1 : ℕ) (k : ℝ) ^ 2 = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Nat.cast_sub (by omega), Nat.cast_one, randicWeight_def, mul_comm ((k : ℝ) - 1), div_pow,
    one_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]

/-! #### Specializations for `dendrimerTree n k` -/

/-- Characteristic polynomial factorization of the Laplacian matrix
`(dendrimerTree n k).lapMatrix ℝ` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.lapTreeRecPoly`. -/
theorem charpoly_lapMatrix_dendrimerTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((dendrimerTree n k).lapMatrix ℝ).charpoly =
      (lapTreeRecPoly k n - lapTreeRecPoly k (n - 2)) *
        lapTreeRecPoly k (n - 1) ^ (k - 1) *
        ∏ j ∈ Finset.range (n - 1),
          lapTreeRecPoly k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2)) := by
  rw [← weightedAdjDegMatrix_lapMatrix,
    charpoly_weightedAdjDegMatrix_dendrimerTree hn hk (fun _ _ ↦ -1) (fun _ _ ↦ rfl) id]
  simp_rw [treeRecPoly_neg_one_id_eq_lapTreeRecPoly]
  norm_num

/-- Characteristic polynomial factorization of the signless Laplacian matrix
`(dendrimerTree n k).signlessLapMatrix ℝ` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.lapTreeRecPoly`. -/
theorem charpoly_signlessLapMatrix_dendrimerTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((dendrimerTree n k).signlessLapMatrix ℝ).charpoly =
      (lapTreeRecPoly k n - lapTreeRecPoly k (n - 2)) *
        lapTreeRecPoly k (n - 1) ^ (k - 1) *
        ∏ j ∈ Finset.range (n - 1),
          lapTreeRecPoly k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2)) := by
  rw [← weightedAdjDegMatrix_signlessLapMatrix,
    charpoly_weightedAdjDegMatrix_dendrimerTree hn hk (fun _ _ ↦ 1) (fun _ _ ↦ rfl) id]
  simp_rw [← lapTreeRecPoly_def]
  norm_num

/-- Equality of the Laplacian and signless Laplacian characteristic polynomials of
`dendrimerTree n k` for `2 ≤ n` and `2 ≤ k`. -/
theorem charpoly_lapMatrix_dendrimerTree_eq_signlessLapMatrix {n k : ℕ} (hn : 2 ≤ n)
    (hk : 2 ≤ k) :
    ((dendrimerTree n k).lapMatrix ℝ).charpoly =
      ((dendrimerTree n k).signlessLapMatrix ℝ).charpoly := by
  rw [charpoly_lapMatrix_dendrimerTree hn hk, charpoly_signlessLapMatrix_dendrimerTree hn hk]

/-- Characteristic polynomial factorization of the ABC matrix
`(dendrimerTree n k).weightedAdjMatrix abcWeight` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.abcTreeRecPoly`. -/
theorem charpoly_abc_dendrimerTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((dendrimerTree n k).weightedAdjMatrix abcWeight).charpoly =
      (abcTreeRecPoly k n -
          Polynomial.C (2 * ((k : ℝ) - 1) / (k : ℝ) ^ 2) * abcTreeRecPoly k (n - 2)) *
        abcTreeRecPoly k (n - 1) ^ (k - 1) *
        ∏ j ∈ Finset.range (n - 1),
          abcTreeRecPoly k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2)) := by
  rw [← weightedAdjDegMatrix_abc,
    charpoly_weightedAdjDegMatrix_dendrimerTree hn hk abcWeight abcWeight_comm 0,
    abcWeight_self_sq (by omega)]
  simp_rw [← abcTreeRecPoly_def]

/-- Characteristic polynomial factorization of the Randić matrix
`(dendrimerTree n k).weightedAdjMatrix randicWeight` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.randicTreeRecPoly`. -/
theorem charpoly_randic_dendrimerTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((dendrimerTree n k).weightedAdjMatrix randicWeight).charpoly =
      (randicTreeRecPoly k n - Polynomial.C (1 / (k : ℝ) ^ 2) * randicTreeRecPoly k (n - 2)) *
        randicTreeRecPoly k (n - 1) ^ (k - 1) *
        ∏ j ∈ Finset.range (n - 1),
          randicTreeRecPoly k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2)) := by
  rw [← weightedAdjDegMatrix_randic,
    charpoly_weightedAdjDegMatrix_dendrimerTree hn hk randicWeight randicWeight_comm 0,
    randicWeight_self_sq (by omega)]
  simp_rw [← randicTreeRecPoly_def]

/-- Characteristic polynomial factorization of the adjacency matrix
`(dendrimerTree n k).adjMatrix ℝ` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.adjTreeRecPoly`. -/
theorem charpoly_adjMatrix_dendrimerTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((dendrimerTree n k).adjMatrix ℝ).charpoly =
      (adjTreeRecPoly k n - adjTreeRecPoly k (n - 2)) *
        adjTreeRecPoly k (n - 1) ^ (k - 1) *
        ∏ j ∈ Finset.range (n - 1),
          adjTreeRecPoly k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2)) := by
  rw [← weightedAdjDegMatrix_adjMatrix,
    charpoly_weightedAdjDegMatrix_dendrimerTree hn hk adjWeight adjWeight_comm 0, adjWeight_self]
  simp_rw [← adjTreeRecPoly_def]
  norm_num

/-- Characteristic polynomial factorization of Nikiforov's $A_\alpha$ matrix
`(dendrimerTree n k).aAlphaMatrix α` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.aAlphaTreeRecPoly`. -/
theorem charpoly_aAlphaMatrix_dendrimerTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (α : ℝ) :
    (aAlphaMatrix (dendrimerTree n k) α).charpoly =
      (aAlphaTreeRecPoly α k n -
          Polynomial.C ((1 - α) ^ 2) * aAlphaTreeRecPoly α k (n - 2)) *
        aAlphaTreeRecPoly α k (n - 1) ^ (k - 1) *
        ∏ j ∈ Finset.range (n - 1),
          aAlphaTreeRecPoly α k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2)) := by
  rw [aAlphaMatrix_def,
    charpoly_weightedAdjDegMatrix_dendrimerTree hn hk (fun _ _ ↦ 1 - α) (fun _ _ ↦ rfl)
      (fun d ↦ α * d)]
  simp_rw [← aAlphaTreeRecPoly_def]

/-! #### Specializations for `betheTree n k` -/

/-- Characteristic polynomial factorization of the Laplacian matrix `(betheTree n k).lapMatrix ℝ`
for `2 ≤ n` and `2 ≤ k` in terms of `SimpleGraph.lapTreeRecPoly`. -/
theorem charpoly_lapMatrix_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((betheTree n k).lapMatrix ℝ).charpoly =
      ((Polynomial.X - Polynomial.C ((k : ℝ) - 1)) * lapTreeRecPoly k (n - 1) -
          Polynomial.C ((k : ℝ) - 1) * lapTreeRecPoly k (n - 2)) *
        ∏ j ∈ Finset.range n, lapTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) := by
  rw [← weightedAdjDegMatrix_lapMatrix,
    charpoly_weightedAdjDegMatrix_betheTree hn hk (fun _ _ ↦ -1) (fun _ _ ↦ rfl) id]
  simp_rw [treeRecPoly_neg_one_id_eq_lapTreeRecPoly]
  rw [id_eq, Nat.cast_sub (by omega), Nat.cast_one, neg_one_sq, one_mul]

/-- Characteristic polynomial factorization of the signless Laplacian matrix
`(betheTree n k).signlessLapMatrix ℝ` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.lapTreeRecPoly`. -/
theorem charpoly_signlessLapMatrix_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((betheTree n k).signlessLapMatrix ℝ).charpoly =
      ((Polynomial.X - Polynomial.C ((k : ℝ) - 1)) * lapTreeRecPoly k (n - 1) -
          Polynomial.C ((k : ℝ) - 1) * lapTreeRecPoly k (n - 2)) *
        ∏ j ∈ Finset.range n, lapTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) := by
  rw [← weightedAdjDegMatrix_signlessLapMatrix,
    charpoly_weightedAdjDegMatrix_betheTree hn hk (fun _ _ ↦ 1) (fun _ _ ↦ rfl) id]
  simp_rw [← lapTreeRecPoly_def]
  rw [id_eq, Nat.cast_sub (by omega), Nat.cast_one, one_pow, one_mul]

/-- Equality of the Laplacian and signless Laplacian characteristic polynomials of
`betheTree n k` for `2 ≤ n` and `2 ≤ k`. -/
theorem charpoly_lapMatrix_betheTree_eq_signlessLapMatrix {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((betheTree n k).lapMatrix ℝ).charpoly =
      ((betheTree n k).signlessLapMatrix ℝ).charpoly := by
  rw [charpoly_lapMatrix_betheTree hn hk, charpoly_signlessLapMatrix_betheTree hn hk]

/-- Characteristic polynomial factorization of the ABC matrix
`(betheTree n k).weightedAdjMatrix abcWeight` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.abcTreeRecPoly`. -/
theorem charpoly_abc_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((betheTree n k).weightedAdjMatrix abcWeight).charpoly =
      (Polynomial.X * abcTreeRecPoly k (n - 1) -
          Polynomial.C ((2 * (k : ℝ) - 3) / (k : ℝ)) * abcTreeRecPoly k (n - 2)) *
        ∏ j ∈ Finset.range n, abcTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsub_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  rw [← weightedAdjDegMatrix_abc,
    charpoly_weightedAdjDegMatrix_betheTree hn hk abcWeight abcWeight_comm 0,
    abcWeight_pred_sq hk]
  simp_rw [← abcTreeRecPoly_def]
  rw [Pi.zero_apply, map_zero, sub_zero, Nat.cast_sub (by omega), Nat.cast_one]
  have hcoeff :
      (2 * (k : ℝ) - 3) / ((k : ℝ) * ((k : ℝ) - 1)) * ((k : ℝ) - 1) =
        (2 * (k : ℝ) - 3) / (k : ℝ) := by
    field_simp [hk_ne, hsub_ne]
  rw [hcoeff]

/-- Characteristic polynomial factorization of the Randić matrix
`(betheTree n k).weightedAdjMatrix randicWeight` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.randicTreeRecPoly`. -/
theorem charpoly_randic_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((betheTree n k).weightedAdjMatrix randicWeight).charpoly =
      (Polynomial.X * randicTreeRecPoly k (n - 1) -
          Polynomial.C (1 / (k : ℝ)) * randicTreeRecPoly k (n - 2)) *
        ∏ j ∈ Finset.range n, randicTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsub_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  rw [← weightedAdjDegMatrix_randic,
    charpoly_weightedAdjDegMatrix_betheTree hn hk randicWeight randicWeight_comm 0,
    randicWeight_pred_sq hk]
  simp_rw [← randicTreeRecPoly_def]
  rw [Pi.zero_apply, map_zero, sub_zero, Nat.cast_sub (by omega), Nat.cast_one]
  have hcoeff : 1 / ((k : ℝ) * ((k : ℝ) - 1)) * ((k : ℝ) - 1) = 1 / (k : ℝ) := by
    field_simp [hk_ne, hsub_ne]
  rw [hcoeff]

/-- Characteristic polynomial factorization of the adjacency matrix `(betheTree n k).adjMatrix ℝ`
for `2 ≤ n` and `2 ≤ k` in terms of `SimpleGraph.adjTreeRecPoly`. -/
theorem charpoly_adjMatrix_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((betheTree n k).adjMatrix ℝ).charpoly =
      (Polynomial.X * adjTreeRecPoly k (n - 1) -
          Polynomial.C ((k : ℝ) - 1) * adjTreeRecPoly k (n - 2)) *
        ∏ j ∈ Finset.range n, adjTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) := by
  rw [← weightedAdjDegMatrix_adjMatrix,
    charpoly_weightedAdjDegMatrix_betheTree hn hk adjWeight adjWeight_comm 0, adjWeight_def]
  simp_rw [← adjTreeRecPoly_def]
  rw [Pi.zero_apply, map_zero, sub_zero, Nat.cast_sub (by omega), Nat.cast_one, one_pow, one_mul]

/-- Compact form of `SimpleGraph.charpoly_adjMatrix_betheTree` (`2 ≤ n`, `2 ≤ k`) identifying the
root end factor `X * adjTreeRecPoly k (n - 1) - C (k - 1) * adjTreeRecPoly k (n - 2)` with
`adjTreeRecPoly k n`. -/
theorem charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod {n k : ℕ} (hn : 2 ≤ n)
    (hk : 2 ≤ k) :
    ((betheTree n k).adjMatrix ℝ).charpoly =
      adjTreeRecPoly k n *
        ∏ j ∈ Finset.range n, adjTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) := by
  rw [charpoly_adjMatrix_betheTree hn hk]
  congr 1
  conv_rhs =>
    rw [adjTreeRecPoly_def, show n = (n - 2) + 2 by omega, treeRecPoly_add_two,
      show n - 2 + 1 = n - 1 by omega]
  rw [← adjTreeRecPoly_def, ← adjTreeRecPoly_def, Pi.zero_apply, map_zero, sub_zero,
    adjWeight_self, one_pow, one_mul]

/-- Characteristic polynomial factorization of Nikiforov's $A_\alpha$ matrix
`(betheTree n k).aAlphaMatrix α` for `2 ≤ n` and `2 ≤ k` in terms of
`SimpleGraph.aAlphaTreeRecPoly`. -/
theorem charpoly_aAlphaMatrix_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (α : ℝ) :
    (aAlphaMatrix (betheTree n k) α).charpoly =
      ((Polynomial.X - Polynomial.C (α * ((k : ℝ) - 1))) * aAlphaTreeRecPoly α k (n - 1) -
          Polynomial.C ((1 - α) ^ 2 * ((k : ℝ) - 1)) * aAlphaTreeRecPoly α k (n - 2)) *
        ∏ j ∈ Finset.range n,
          aAlphaTreeRecPoly α k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) := by
  rw [aAlphaMatrix_def,
    charpoly_weightedAdjDegMatrix_betheTree hn hk (fun _ _ ↦ 1 - α) (fun _ _ ↦ rfl)
      (fun d ↦ α * d)]
  simp_rw [← aAlphaTreeRecPoly_def]
  rw [Nat.cast_sub (by omega), Nat.cast_one]

end ClassicalSpecializations

end SimpleGraph

end Papers.arxiv_2610_10107
