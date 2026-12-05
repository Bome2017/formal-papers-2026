/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric functions on eventually constant cyclic graphs", arXiv:2604.16255,
   https://arxiv.org/abs/2604.16255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16255.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Matrix-Tree Determinant Calculation for Cyclic Digraphs

Computes the directed outgoing Laplacian entries of the complete cyclic digraph `cyclicDigraph X`,
applies the subset-rooted Directed Matrix-Tree Theorem (`det_submatrix_outLaplacianMatrix`),
establishes the cyclic shift determinant identity `(I - diag(a) * C).det = 1 - ∏ i, a i`, and
evaluates the weighted sum of `U`-rooted spanning in-forests `rootedForestsOn X U` via the block
matrix determinant lemma over `FractionRing (MvPolynomial (Σ i, X i) ℤ)` in both the interior
regime (`∀ i, N + 1 ≤ |X i|`) and the boundary regime (`∃ j, |X j| = N`).

## Main declarations

- `Papers.arxiv_2604_16255.outLaplacianMatrix_cyclicDigraph_apply`,
  `Papers.arxiv_2604_16255.outLaplacianMatrix_cyclicDigraph_apply_of_two_le`
- `Papers.arxiv_2604_16255.sum_digraphWeight_rootedForestsOn_eq_det`
- `Papers.arxiv_2604_16255.det_one_sub_diagonal_mul_shift`
- `Papers.arxiv_2604_16255.sum_digraphWeight_rootedForestsOn_of_isNChoiceSet`
- `Papers.arxiv_2604_16255.sum_digraphWeight_rootedForestsOn_of_exists_card_eq`

## Source correspondence

`main.tex` (`arXiv:2604.16255`, §2.3 `L593-721`, `L899`, `L1165`):
- `Entries of L` (`L597`): `outLaplacianMatrix_cyclicDigraph_apply`,
  `outLaplacianMatrix_cyclicDigraph_apply_of_two_le`.
- Theorem `Matrix tree theorem` (`L609`): `sum_digraphWeight_rootedForestsOn_eq_det`.
- Matrix determinant lemma (`L615-721`): `det_one_sub_diagonal_mul_shift`,
  `sum_digraphWeight_rootedForestsOn_of_isNChoiceSet`.
- Boundary remarks (`L899`, `L1165`): `sum_digraphWeight_rootedForestsOn_of_exists_card_eq`.

## Formalization Notes

At `k = 1`, the `u = v ∈ X_i` and `u ∈ X_i, v ∈ X_{i+1}` cases in `Entries of L` (`L597`)
overlap because `i + 1 = i` modulo `1`, so self-loops contribute `-w u` to the diagonal entry.
`outLaplacianMatrix_cyclicDigraph_apply` states the exact formula for all `k ≥ 1`, while
`outLaplacianMatrix_cyclicDigraph_apply_of_two_le` recovers the disjoint three-branch form for
`2 ≤ k`. Likewise, `sum_digraphWeight_rootedForestsOn_of_isNChoiceSet` requires
`∀ i, N + 1 ≤ |X i|` (using natural-number exponents), while
`sum_digraphWeight_rootedForestsOn_of_exists_card_eq` handles the boundary `∃ j, |X j| = N`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_16255

section LaplacianEntries

/-- Exact entries of the weighted outgoing Laplacian of `cyclicDigraph X` for all `k ≥ 1`,
accounting for the self-loop cancellation when `k = 1`. -/
theorem outLaplacianMatrix_cyclicDigraph_apply {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type*} [CommRing R]
    (w : (Σ i : Fin k, X i) → R) (u v : Σ i : Fin k, X i) :
    (cyclicDigraph X).outLaplacianMatrix (fun e ↦ w ((cyclicDigraph X).tgt e)) u v =
      (if u = v then ∑ x : X (u.1 + 1), w ⟨u.1 + 1, x⟩ else 0) -
        (if v.1 = u.1 + 1 then w v else 0) := by
  rw [DirectedMultigraph.outLaplacianMatrix_apply]
  have hout : (∑ x : X (u.1 + 1), w ⟨u.1 + 1, x⟩) =
      ∑ e ∈ (cyclicDigraph X).outEdges u, w ((cyclicDigraph X).tgt e) := by
    refine Finset.sum_bij (fun (x : X (u.1 + 1)) _ ↦ (⟨u.1, u.2, x⟩ : CyclicEdge X))
      (fun x _ ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun e he ↦ ?_) (fun x _ ↦ ?_)
    · rw [DirectedMultigraph.mem_outEdges, cyclicDigraph_src]
    · have hpair : (u.2, x₁) = (u.2, x₂) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact (Prod.ext_iff.mp hpair).2
    · rw [DirectedMultigraph.mem_outEdges, cyclicDigraph_src] at he
      rcases u with ⟨iu, xu⟩
      rcases e with ⟨ie, xe, ye⟩
      obtain rfl : ie = iu := congrArg Sigma.fst he
      have hx : xe = xu := eq_of_heq (Sigma.mk.inj_iff.mp he).2
      subst hx
      exact ⟨ye, Finset.mem_univ ye, rfl⟩
    · rw [cyclicDigraph_tgt]
  have hadj :
      (∑ e ∈ ((cyclicDigraph X).outEdges u).filter
        (fun e ↦ (cyclicDigraph X).tgt e = v), w ((cyclicDigraph X).tgt e)) =
      if v.1 = u.1 + 1 then w v else 0 := by
    by_cases hv : v.1 = u.1 + 1
    · rw [ite_eq_left hv]
      rcases u with ⟨iu, xu⟩
      rcases v with ⟨iv, yv⟩
      dsimp only at hv
      subst hv
      have hfilt :
          ((cyclicDigraph X).outEdges ⟨iu, xu⟩).filter
            (fun e ↦ (cyclicDigraph X).tgt e = ⟨iu + 1, yv⟩) =
          {(⟨iu, xu, yv⟩ : CyclicEdge X)} := by
        ext ⟨ie, xe, ye⟩
        simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, cyclicDigraph_src,
          cyclicDigraph_tgt, Finset.mem_singleton]
        constructor
        · rintro ⟨hs, ht⟩
          obtain rfl : ie = iu := congrArg Sigma.fst hs
          have hx : xe = xu := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
          have hy : ye = yv := eq_of_heq (Sigma.mk.inj_iff.mp ht).2
          subst hx hy
          rfl
        · intro h
          cases h
          exact ⟨rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton, cyclicDigraph_tgt]
    · rw [ite_eq_right hv]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [Finset.mem_filter, DirectedMultigraph.mem_outEdges, cyclicDigraph_src,
        cyclicDigraph_tgt] at he
      exfalso
      apply hv
      have h1 : e.1 = u.1 := congrArg Sigma.fst he.1
      have h2 : (⟨e.1 + 1, e.2.2⟩ : Σ i, X i).1 = v.1 := congrArg Sigma.fst he.2
      exact h2.symm.trans (congrArg (· + 1) h1)
  rw [← hout, hadj]

/-- When `2 ≤ k`, the entries of the weighted outgoing Laplacian of `cyclicDigraph X` split into
disjoint diagonal, cyclic super-diagonal, and zero cases. -/
theorem outLaplacianMatrix_cyclicDigraph_apply_of_two_le {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {X : Fin k → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {R : Type*} [CommRing R] (w : (Σ i : Fin k, X i) → R) (u v : Σ i : Fin k, X i) :
    (cyclicDigraph X).outLaplacianMatrix (fun e ↦ w ((cyclicDigraph X).tgt e)) u v =
      if u = v then ∑ x : X (u.1 + 1), w ⟨u.1 + 1, x⟩
      else if v.1 = u.1 + 1 then -w v
      else 0 := by
  rw [outLaplacianMatrix_cyclicDigraph_apply]
  have h10 : (1 : Fin k) ≠ 0 := by
    intro h
    have hv := congrArg (fun x : Fin k ↦ x.val) h
    rw [Fin.val_one' k, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
    omega
  by_cases huv : u = v
  · subst huv
    have hne : u.1 ≠ u.1 + 1 := fun h ↦ h10 (by simpa using h.symm)
    rw [ite_eq_left (rfl : u = u), ite_eq_left (rfl : u = u),
      ite_eq_right hne, sub_zero]
  · rw [ite_eq_right huv, ite_eq_right huv, zero_sub]
    by_cases hv : v.1 = u.1 + 1
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv, neg_zero]

end LaplacianEntries

section MatrixTreeApplication

/-- **Subset-Rooted Matrix-Tree Theorem for `cyclicDigraph X`**: for any vertex subset
`U : Finset (Σ i, X i)`, the weight sum of spanning in-forests rooted at `U` equals the principal
minor obtained by deleting rows and columns in `U` from the outgoing Laplacian. -/
theorem sum_digraphWeight_rootedForestsOn_eq_det {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {R : Type*} [CommRing R]
    (w : (Σ i : Fin k, X i) → R) (U : Finset (Σ i : Fin k, X i)) :
    ∑ F ∈ rootedForestsOn X U, digraphWeight X w F =
      (((cyclicDigraph X).outLaplacianMatrix
        (fun e ↦ w ((cyclicDigraph X).tgt e))).submatrix
          (Subtype.val : {v : Σ i : Fin k, X i // v ∉ U} → Σ i : Fin k, X i)
          (Subtype.val : {v : Σ i : Fin k, X i // v ∉ U} → Σ i : Fin k, X i)).det := by
  rw [sum_digraphWeight_rootedForestsOn,
    DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_subsetInForestWeightSum]

end MatrixTreeApplication

section CyclicShiftDet

/-- Determinant of `1 - Matrix.diagonal a * C` where `C` is the `k × k` cyclic super-diagonal
shift matrix (`C i j = 1` iff `j = i + 1`). -/
theorem det_one_sub_diagonal_mul_shift {k : ℕ} [NeZero k] {R : Type*} [CommRing R]
    (a : Fin k → R) :
    (1 - Matrix.diagonal a *
      Matrix.of (fun i j : Fin k ↦ if j = i + 1 then (1 : R) else 0)).det =
      1 - ∏ i : Fin k, a i := by
  let S : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j : Fin k ↦ if j = i + 1 then (1 : R) else 0
  let M : Matrix (Fin k) (Fin k) R := 1 - Matrix.diagonal a * S
  change M.det = 1 - ∏ i : Fin k, a i
  have hM : ∀ i j : Fin k, M i j = (if i = j then 1 else 0) - if j = i + 1 then a i else 0 := by
    intro i j
    simp [M, S, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_mul]
  by_cases hk : k = 1
  · subst hk
    rw [Matrix.det_unique, Fin.prod_univ_one]
    simp [hM]
  · have hk2 : 2 ≤ k := by have := NeZero.pos k; omega
    have h10 : (1 : Fin k) ≠ 0 := by
      intro h
      have hv := congrArg (fun x : Fin k ↦ x.val) h
      rw [Fin.val_one' k, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
      omega
    have hsub_ne : ∀ i : Fin k, i ≠ i - 1 := fun i h ↦
      h10 (by simpa using (congrArg (fun x ↦ i - x) h).symm)
    let τ : Equiv.Perm (Fin k) := (finRotate k)⁻¹
    have hτ_apply : ∀ i : Fin k, τ i = i - 1 := fun i ↦ by
      simp [τ]
    have h1τ : (1 : Equiv.Perm (Fin k)) ≠ τ := by
      intro h
      have h0 : (1 : Equiv.Perm (Fin k)) 0 = τ 0 := congrArg (fun f ↦ f 0) h
      rw [Equiv.Perm.one_apply, hτ_apply] at h0
      exact (hsub_ne 0) h0
    have hperm : ∀ σ : Equiv.Perm (Fin k),
        (∀ i : Fin k, σ i = i ∨ σ i = i - 1) → σ = 1 ∨ σ = τ := by
      intro σ hσ
      by_cases hex : ∃ i₀ : Fin k, σ i₀ = i₀
      · left
        obtain ⟨i₀, hi₀⟩ := hex
        have hstep : ∀ n : ℕ, σ (i₀ + Fin.ofNat k n) = i₀ + Fin.ofNat k n := by
          intro n
          induction n with
          | zero => simpa using hi₀
          | succ n ih =>
            have hsucc : Fin.ofNat k (n + 1) = Fin.ofNat k n + 1 := by
              ext; simp [Fin.add_def, Nat.add_mod]
            rw [hsucc, ← add_assoc]
            rcases hσ (i₀ + Fin.ofNat k n + 1) with h | h
            · exact h
            · exfalso
              rw [add_sub_cancel_right, ← ih] at h
              have hinj := σ.injective h
              rw [ih] at hinj
              exact h10 (by rw [← add_sub_cancel_left (i₀ + Fin.ofNat k n) 1, hinj, sub_self])
        refine Equiv.Perm.ext fun j ↦ ?_
        have hj : i₀ + Fin.ofNat k (j - i₀).val = j := by
          rw [Fin.ofNat_val_eq_self, add_sub_cancel]
        rw [← hj, Equiv.Perm.one_apply]
        exact hstep (j - i₀).val
      · right
        push Not at hex
        ext i
        rcases hσ i with h | h
        · exact absurd h (hex i)
        · rw [h, hτ_apply]
    rw [Matrix.det_apply']
    have hsub : (∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin k, M (σ i) i) =
        ∑ σ ∈ ({1, τ} : Finset (Equiv.Perm (Fin k))),
          ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin k, M (σ i) i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hσmem ↦ ?_).symm
      have hnot : ¬ ∀ i : Fin k, σ i = i ∨ σ i = i - 1 := by
        intro h
        rcases hperm σ h with rfl | rfl <;> simp at hσmem
      push Not at hnot
      obtain ⟨i, hi1, hi2⟩ := hnot
      have hi3 : i ≠ σ i + 1 := fun h ↦ hi2 (eq_sub_of_add_eq h.symm)
      have hMi : M (σ i) i = 0 := by
        rw [hM, ite_eq_right hi1, ite_eq_right hi3, sub_zero]
      rw [Finset.prod_eq_zero (f := fun j ↦ M (σ j) j) (Finset.mem_univ i) hMi, mul_zero]
    rw [hsub, Finset.sum_pair h1τ]
    have hterm1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin k)) : ℤ) : R) *
        ∏ i : Fin k, M ((1 : Equiv.Perm (Fin k)) i) i = 1 := by
      have hdiag : ∀ i : Fin k, M i i = 1 := fun i ↦ by
        have hi : i ≠ i + 1 := fun h ↦ h10 (by simpa using h.symm)
        rw [hM, ite_eq_left rfl, ite_eq_right hi, sub_zero]
      simp [hdiag]
    have hsign_τ : ((Equiv.Perm.sign τ : ℤ) : R) = (-1 : R) ^ (k - 1) := by
      simp [τ]
    have hprod_τ : (∏ i : Fin k, M (τ i) i) = (-1 : R) ^ k * ∏ i : Fin k, a i := by
      have hstep : ∀ i : Fin k, M (τ i) i = -a (τ i) := fun i ↦ by
        have hadd : i = τ i + 1 := by rw [hτ_apply, sub_add_cancel]
        rw [hM, ite_eq_right (by rw [hτ_apply]; exact (hsub_ne i).symm),
          ite_eq_left hadd, zero_sub]
      simp_rw [hstep, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact Equiv.prod_comp τ a
    have hsign_mul : (-1 : R) ^ (k - 1) * (-1 : R) ^ k = -1 := by
      have hk1 : k = (k - 1) + 1 := by omega
      nth_rewrite 2 [hk1]
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      simp
    rw [hterm1, hsign_τ, hprod_τ, ← mul_assoc, hsign_mul, neg_one_mul, ← sub_eq_add_neg]

end CyclicShiftDet

section BlockDeterminantAndForestFormulas

private abbrev PolyRing {k : ℕ} (X : Fin k → Type*) :=
  MvPolynomial (Σ i : Fin k, X i) ℤ

private abbrev PolyFrac {k : ℕ} (X : Fin k → Type*) :=
  FractionRing (PolyRing X)

private def complEquivSigma {k : ℕ} {X : Fin k → Type*} (U : Finset (Σ i : Fin k, X i)) :
    {v : Σ i : Fin k, X i // v ∉ U} ≃ Σ i : Fin k, {x : X i // x ∉ compSlice U i} where
  toFun v := ⟨v.1.1, ⟨v.1.2, fun h ↦ v.2 ((mem_compSlice U v.1.1 v.1.2).mp h)⟩⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, fun h ↦ p.2.2 ((mem_compSlice U p.1 p.2.1).mpr h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem prod_shift_add_one {k : ℕ} [NeZero k] {R : Type*} [CommMonoid R]
    (f : Fin k → R) :
    (∏ i : Fin k, f (i + 1)) = ∏ i : Fin k, f i :=
  Equiv.prod_comp (Equiv.addRight (1 : Fin k)) f

private theorem prod_pow_shift_sub_one {k : ℕ} [NeZero k] {R : Type*} [CommMonoid R]
    (g : Fin k → R) (h : Fin k → ℕ) :
    (∏ i : Fin k, g (i + 1) ^ h i) = ∏ i : Fin k, g i ^ h (i - 1) := by
  have heq := Equiv.prod_comp (Equiv.subRight (1 : Fin k)) (fun i : Fin k ↦ g (i + 1) ^ h i)
  simpa only [Equiv.subRight_apply, sub_add_cancel] using heq.symm

private theorem sum_compl_subtype {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (U : Finset (Σ i : Fin k, X i)) (i : Fin k) :
    (∑ y : {x : X i // x ∉ compSlice U i}, (MvPolynomial.X ⟨i, y.1⟩ : PolyRing X)) =
      compSubsetEsymm (Finset.univ \ compSlice U i) ℤ 1 := by
  rw [compSubsetEsymm_one]
  refine Finset.sum_bij (fun (y : {x : X i // x ∉ compSlice U i}) _ ↦ y.1)
    (fun y _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem algebraMap_det_laplacian_submatrix {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    (U : Finset (Σ i : Fin k, X i)) :
    algebraMap (PolyRing X) (PolyFrac X)
      (((cyclicDigraph X).outLaplacianMatrix
        (fun e ↦ (MvPolynomial.X : (Σ i, X i) → PolyRing X)
          ((cyclicDigraph X).tgt e))).submatrix
            (Subtype.val : {v : Σ i : Fin k, X i // v ∉ U} → Σ i : Fin k, X i)
            (Subtype.val : {v : Σ i : Fin k, X i // v ∉ U} → Σ i : Fin k, X i)).det =
      (∏ i : Fin k, algebraMap (PolyRing X) (PolyFrac X) (compEsymm X i ℤ 1) ^
          (Fintype.card (X (i - 1)) - (compSlice U (i - 1)).card)) *
        (1 - (∏ j : Fin k, algebraMap (PolyRing X) (PolyFrac X)
            (compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1)) /
          ∏ j : Fin k, algebraMap (PolyRing X) (PolyFrac X) (compEsymm X j ℤ 1)) := by
  classical
  let φ : PolyRing X →+* PolyFrac X := algebraMap (PolyRing X) (PolyFrac X)
  let H : Matrix {v : Σ i : Fin k, X i // v ∉ U} {v : Σ i : Fin k, X i // v ∉ U}
      (PolyRing X) :=
    ((cyclicDigraph X).outLaplacianMatrix
      (fun e ↦ (MvPolynomial.X : (Σ i, X i) → PolyRing X)
        ((cyclicDigraph X).tgt e))).submatrix Subtype.val Subtype.val
  change φ H.det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  let e := complEquivSigma U
  rw [← Matrix.det_submatrix_equiv_self e.symm (H.map φ)]
  let V := Σ i : Fin k, {x : X i // x ∉ compSlice U i}
  let d : V → PolyFrac X := fun p ↦ φ (compEsymm X (p.1 + 1) ℤ 1)
  let D : Matrix V V (PolyFrac X) := Matrix.diagonal d
  let A : Matrix V (Fin k) (PolyFrac X) := Matrix.of fun p l ↦ if p.1 = l then 1 else 0
  let C : Matrix (Fin k) (Fin k) (PolyFrac X) := Matrix.of fun l m ↦ if m = l + 1 then 1 else 0
  let Bt : Matrix (Fin k) V (PolyFrac X) :=
    Matrix.of fun l p ↦ if l = p.1 then φ (MvPolynomial.X ⟨p.1, p.2.1⟩) else 0
  have hmat : ((H.map φ).submatrix e.symm e.symm) = D + (-(A * C)) * Bt := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.submatrix_apply, Matrix.map_apply, H, e, complEquivSigma,
      Equiv.coe_fn_symm_mk, outLaplacianMatrix_cyclicDigraph_apply, map_sub,
      Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, D, Matrix.diagonal_apply]
    have hcomp_sum : (∑ z : X (i + 1), (MvPolynomial.X ⟨i + 1, z⟩ : PolyRing X)) =
        compEsymm X (i + 1) ℤ 1 := (compEsymm_one X (i + 1) ℤ).symm
    have heq_idx : ((⟨i, x.1⟩ : Σ l, X l) = ⟨j, y.1⟩) ↔ ((⟨i, x⟩ : V) = ⟨j, y⟩) := by
      constructor
      · intro h
        obtain rfl : i = j := congrArg Sigma.fst h
        have hxy : x.1 = y.1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        have hxy' : x = y := Subtype.ext hxy
        subst hxy'
        rfl
      · intro h
        obtain rfl : i = j := congrArg Sigma.fst h
        have hxy : x = y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        subst hxy
        rfl
    have hdiag : φ (if (⟨i, x.1⟩ : Σ l, X l) = ⟨j, y.1⟩
          then ∑ z : X (i + 1), (MvPolynomial.X ⟨i + 1, z⟩ : PolyRing X) else 0) =
        if (⟨i, x⟩ : V) = ⟨j, y⟩ then d ⟨i, x⟩ else 0 := by
      by_cases h : (⟨i, x⟩ : V) = ⟨j, y⟩
      · rw [ite_eq_left (heq_idx.mpr h), ite_eq_left h, hcomp_sum]
      · rw [ite_eq_right (mt heq_idx.mp h), ite_eq_right h, map_zero]
    have hAC : (A * C) ⟨i, x⟩ = fun m ↦ if m = i + 1 then (1 : PolyFrac X) else 0 := by
      ext m
      simp only [Matrix.mul_apply, A, C, Matrix.of_apply]
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
      simp
    have hACBt : ((A * C) * Bt) ⟨i, x⟩ ⟨j, y⟩ =
        φ (if j = i + 1 then MvPolynomial.X ⟨j, y.1⟩ else 0) := by
      rw [Matrix.mul_apply, hAC]
      simp only [Bt, Matrix.of_apply]
      rw [Finset.sum_eq_single (i + 1) (fun m _ hm ↦ by simp [hm]) (by simp)]
      simp only [ite_true, one_mul]
      by_cases hj : j = i + 1
      · simp [hj]
      · simp [hj, Ne.symm hj]
    rw [hdiag, hACBt, sub_eq_add_neg]
  have hd_ne : ∀ p : V, d p ≠ 0 := fun p ↦ by
    have hne : compEsymm X (p.1 + 1) ℤ 1 ≠ 0 := compEsymm_one_ne_zero X (p.1 + 1) ℤ
    exact fun h0 ↦ hne ((IsFractionRing.injective (PolyRing X) (PolyFrac X))
      (by simpa [d, φ] using h0))
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hd_ne p).isUnit
  have hD_inv : D⁻¹ = Matrix.diagonal (fun p : V ↦ (d p)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [mul_inv_cancel₀ (hd_ne p)]
    · simp [hpq]
  rw [hmat, Matrix.det_add_mul (-(A * C)) Bt hD_unit]
  have hschur : 1 + Bt * D⁻¹ * (-(A * C)) = 1 - (Bt * D⁻¹ * A) * C := by
    simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  let a : Fin k → PolyFrac X := fun l ↦
    φ (compSubsetEsymm (Finset.univ \ compSlice U l) ℤ 1) / φ (compEsymm X (l + 1) ℤ 1)
  have hBDA : Bt * D⁻¹ * A = Matrix.diagonal a := by
    ext l m
    rw [Matrix.mul_apply, hD_inv]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.diagonal_apply, Bt, A, Matrix.of_apply]
    rw [Fintype.sum_sigma]
    by_cases hlm : l = m
    · subst hlm
      rw [ite_eq_left rfl, Finset.sum_eq_single l
        (fun j _ hj ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hj]) (by simp)]
      simp only [mul_one, ↓reduceIte]
      have hsum : (∑ y : {x : X l // x ∉ compSlice U l}, φ (MvPolynomial.X ⟨l, y.1⟩) *
            (d ⟨l, y⟩)⁻¹) =
          φ (compSubsetEsymm (Finset.univ \ compSlice U l) ℤ 1) *
            (φ (compEsymm X (l + 1) ℤ 1))⁻¹ := by
        rw [← sum_compl_subtype U l, map_sum, Finset.sum_mul]
      rw [hsum]
      dsimp only [a]
      rw [div_eq_mul_inv]
    · rw [ite_eq_right hlm]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hlj : l = j
      · subst hlj; simp [hlm]
      · simp [hlj]
  have hdet_D : D.det =
      ∏ i : Fin k,
        φ (compEsymm X i ℤ 1) ^ (Fintype.card (X (i - 1)) - (compSlice U (i - 1)).card) := by
    rw [Matrix.det_diagonal, Fintype.prod_sigma]
    have hcard_eq : ∀ i : Fin k, Fintype.card {x : X i // x ∉ compSlice U i} =
        Fintype.card (X i) - (compSlice U i).card := fun i ↦ by
      rw [Fintype.card_subtype_compl (fun x : X i ↦ x ∈ compSlice U i), Fintype.card_coe]
    have hprod : (∏ i : Fin k, ∏ x : {x : X i // x ∉ compSlice U i}, d ⟨i, x⟩) =
        ∏ i : Fin k,
          φ (compEsymm X (i + 1) ℤ 1) ^ (Fintype.card (X i) - (compSlice U i).card) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [d]
      rw [Finset.prod_const (φ (compEsymm X (i + 1) ℤ 1)), Finset.card_univ, hcard_eq i]
    rw [hprod]
    exact prod_pow_shift_sub_one (fun i ↦ φ (compEsymm X i ℤ 1))
      (fun i ↦ Fintype.card (X i) - (compSlice U i).card)
  have hprod_a : (∏ j : Fin k, a j) =
      (∏ j : Fin k, φ (compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1)) /
        ∏ j : Fin k, φ (compEsymm X j ℤ 1) := by
    simp only [a, Finset.prod_div_distrib]
    congr 1
    exact prod_shift_add_one (fun j ↦ φ (compEsymm X j ℤ 1))
  rw [hschur, hBDA, det_one_sub_diagonal_mul_shift a, hdet_D, hprod_a]

/-- For an $N$-choice set `U` when every component has cardinality at least `N + 1`, the weight
sum of spanning in-forests rooted at `U` equals
`∏ i, e_1(X_i)^{|X_{i-1}| - (N + 1)} * (∏ j, e_1(X_j) - ∏ j, e_1(X_j \ U_j))`. -/
theorem sum_digraphWeight_rootedForestsOn_of_isNChoiceSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} {U : Finset (Σ i : Fin k, X i)}
    (hU : IsNChoiceSet N U) (hcard : ∀ i : Fin k, N + 1 ≤ Fintype.card (X i)) :
    ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F =
      (∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - (N + 1))) *
        (∏ j : Fin k, compEsymm X j ℤ 1 -
          ∏ j : Fin k, compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1) := by
  have : ∀ i : Fin k, Nonempty (X i) := fun i ↦
    Fintype.card_pos_iff.mp (by have := hcard i; omega)
  have hU' := (isNChoiceSet_def N U).mp hU
  apply IsFractionRing.injective (PolyRing X) (PolyFrac X)
  change algebraMap (PolyRing X) (PolyFrac X) _ = algebraMap (PolyRing X) (PolyFrac X) _
  rw [sum_digraphWeight_rootedForestsOn_eq_det, algebraMap_det_laplacian_submatrix X U]
  have hexp : ∀ i : Fin k, Fintype.card (X (i - 1)) - (compSlice U (i - 1)).card =
      (Fintype.card (X (i - 1)) - (N + 1)) + 1 := fun i ↦ by
    rw [hU' (i - 1)]
    have := hcard (i - 1)
    omega
  have hprod_split :
      (∏ i : Fin k, algebraMap (PolyRing X) (PolyFrac X) (compEsymm X i ℤ 1) ^
          (Fintype.card (X (i - 1)) - (compSlice U (i - 1)).card)) =
      (∏ i : Fin k, algebraMap (PolyRing X) (PolyFrac X) (compEsymm X i ℤ 1) ^
          (Fintype.card (X (i - 1)) - (N + 1))) *
        ∏ j : Fin k, algebraMap (PolyRing X) (PolyFrac X) (compEsymm X j ℤ 1) := by
    simp_rw [hexp, pow_succ, Finset.prod_mul_distrib]
  have hdenom_ne :
      (∏ j : Fin k, algebraMap (PolyRing X) (PolyFrac X) (compEsymm X j ℤ 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
    exact compEsymm_one_ne_zero X j ℤ
      ((IsFractionRing.injective (PolyRing X) (PolyFrac X)) (by simpa using h0))
  rw [hprod_split, mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hdenom_ne]
  simp only [map_mul, map_sub, map_prod, map_pow]

/-- Boundary forest weight formula: for an $N$-choice set `U` when all components are nonempty and
at least one component has cardinality `N`, the weight sum of spanning in-forests rooted at `U`
reduces to `∏ i, e_1(X_i)^{|X_{i-1}| - N}`. -/
theorem sum_digraphWeight_rootedForestsOn_of_exists_card_eq {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {N : ℕ} {U : Finset (Σ i : Fin k, X i)} (hU : IsNChoiceSet N U)
    (hne : ∀ i : Fin k, 1 ≤ Fintype.card (X i)) (hj : ∃ j : Fin k, Fintype.card (X j) = N) :
    ∑ F ∈ rootedForestsOn X U, digraphWeight X MvPolynomial.X F =
      ∏ i : Fin k, compEsymm X i ℤ 1 ^ (Fintype.card (X (i - 1)) - N) := by
  classical
  have : ∀ i : Fin k, Nonempty (X i) := fun i ↦ Fintype.card_pos_iff.mp (by have := hne i; omega)
  have hU' := (isNChoiceSet_def N U).mp hU
  obtain ⟨j₀, hj₀⟩ := hj
  apply IsFractionRing.injective (PolyRing X) (PolyFrac X)
  change algebraMap (PolyRing X) (PolyFrac X) _ = algebraMap (PolyRing X) (PolyFrac X) _
  rw [sum_digraphWeight_rootedForestsOn_eq_det, algebraMap_det_laplacian_submatrix X U]
  have huniv : compSlice U j₀ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hU' j₀, hj₀]
  have hzero_j : compSubsetEsymm (Finset.univ \ compSlice U j₀) ℤ 1 = 0 := by
    rw [huniv, sdiff_self, Finset.bot_eq_empty, compSubsetEsymm_one, Finset.sum_empty]
  have hprod_zero :
      (∏ j : Fin k, algebraMap (PolyRing X) (PolyFrac X)
        (compSubsetEsymm (Finset.univ \ compSlice U j) ℤ 1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hzero_j, map_zero])
  have hslice : ∀ i : Fin k, (compSlice U (i - 1)).card = N := fun i ↦ hU' (i - 1)
  rw [hprod_zero, zero_div, sub_zero, mul_one]
  simp only [hslice, map_prod, map_pow]

end BlockDeterminantAndForestFormulas

end Papers.arxiv_2604_16255
