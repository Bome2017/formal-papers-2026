/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lotz, Abhiram Natarajan,
   "Khovanskii's Bezout-type Theorem for Pfaffian Functions: A Self-Contained Proof, and
   Applications", arXiv:2607.29267, https://arxiv.org/abs/2607.29267. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29267.Defs

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Rolle Determinant and Degree Bound

This module formalizes Lemma 3.3 of `arXiv:2607.29267`: the lifted Pfaffian system on `ℝⁿ⁺¹`,
the Rolle matrix `M = [∇g₁, …, ∇gₙ, η]`, the Schur-complement identity
`det (A + U * Vᵀ) = det (fromBlocks A (-U) Vᵀ 1)`, the block-matrix Leibniz degree bound, and
the sharp Pfaffian degree bound for `det M` with respect to the shortened chain `(q₁, …, qₛ)`.

All results are proved under standard Lean axioms.
-/

public section

open Set Function MvPolynomial Matrix

namespace Papers.arxiv_2607_29267

/-! ### Lifted Variables, Polynomials, and the Rolle Matrix -/

/-- Variable map embedding `Fin n ⊕ Fin (s + 1)` into `Fin (n + 1) ⊕ Fin s` by sending the
`n` base variables to the first `n` coordinates, the first `s` chain variables to `Fin s`,
and the last chain variable `Fin.last s` to the new coordinate `Fin.last n`. -/
def liftedVarMap {n s : ℕ} : Fin n ⊕ Fin (s + 1) → Fin (n + 1) ⊕ Fin s
  | Sum.inl r => Sum.inl r.castSucc
  | Sum.inr l => Fin.lastCases (Sum.inl (Fin.last n)) Sum.inr l

@[simp]
theorem liftedVarMap_inl {n s : ℕ} (r : Fin n) :
    liftedVarMap (n := n) (s := s) (Sum.inl r) = Sum.inl r.castSucc := by
  rfl

@[simp]
theorem liftedVarMap_inr_castSucc {n s : ℕ} (l : Fin s) :
    liftedVarMap (n := n) (s := s) (Sum.inr l.castSucc) = Sum.inr l := by
  simp [liftedVarMap]

@[simp]
theorem liftedVarMap_inr_last {n s : ℕ} :
    liftedVarMap (n := n) (s := s) (Sum.inr (Fin.last s)) = Sum.inl (Fin.last n) := by
  simp [liftedVarMap]

/-- Lift a polynomial `P ∈ ℝ[X₁,…,Xₙ, Y₁,…,Yₛ₊₁]` to `ℝ[X₁,…,Xₙ₊₁, Y₁,…,Yₛ]` by replacing the
last chain variable `Yₛ₊₁` with the new coordinate `Xₙ₊₁`. -/
noncomputable def liftedPoly {n s : ℕ} (P : MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) :
    MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ :=
  rename liftedVarMap P

theorem liftedPoly_def {n s : ℕ} (P : MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) :
    liftedPoly P = rename liftedVarMap P := by
  rfl

@[simp]
theorem liftedPoly_zero {n s : ℕ} :
    liftedPoly (0 : MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) = 0 :=
  map_zero _

theorem totalDegree_liftedPoly_le {n s : ℕ} (P : MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) :
    (liftedPoly P).totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ P

theorem evalWithChain_liftedPoly {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (P : MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) (z : Fin (n + 1) → ℝ) :
    evalWithChain c.initLift.q (liftedPoly P) z =
      MvPolynomial.eval
        (Sum.elim (fun r : Fin n ↦ z r.castSucc)
          (Fin.lastCases (z (Fin.last n))
            (fun l : Fin s ↦ c.q l.castSucc (fun r ↦ z r.castSucc)))) P := by
  simp only [evalWithChain_apply, liftedPoly_def, MvPolynomial.eval_rename]
  congr 2
  funext v
  cases v with
  | inl r => rfl
  | inr l =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) l
    · simp
    · simp [PfaffianChain.initLift_q]

theorem evalWithChain_liftedPoly_of_last_eq {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (P : MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) {z : Fin (n + 1) → ℝ}
    (hz : z (Fin.last n) = c.q (Fin.last s) (fun r ↦ z r.castSucc)) :
    evalWithChain c.initLift.q (liftedPoly P) z =
      evalWithChain c.q P (fun r ↦ z r.castSucc) := by
  rw [evalWithChain_liftedPoly, evalWithChain_apply]
  congr 2
  funext v
  cases v with
  | inl r => rfl
  | inr l =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) l
    · simpa using hz
    · simp

/-- The `i`-th lifted Pfaffian function `gᵢ(x, xₙ₊₁) = Qᵢ(x, q₁(x), …, qₛ(x), xₙ₊₁)`. -/
noncomputable def liftedFun {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) (i : Fin n)
    (z : Fin (n + 1) → ℝ) : ℝ :=
  evalWithChain c.initLift.q (liftedPoly (Q i)) z

@[simp]
theorem liftedFun_apply {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) (i : Fin n)
    (z : Fin (n + 1) → ℝ) :
    liftedFun c Q i z = evalWithChain c.initLift.q (liftedPoly (Q i)) z := by
  rfl

theorem liftedFun_isPfaffianWithChain {n α s β : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) (i : Fin n)
    (hQ : (Q i).totalDegree ≤ β) :
    IsPfaffianWithChain c.initLift β (liftedFun c Q i) := by
  rw [isPfaffianWithChain_iff]
  exact ⟨liftedPoly (Q i), (totalDegree_liftedPoly_le (Q i)).trans hQ, fun _ _ ↦ rfl⟩

theorem liftedFun_eq_of_last_eq {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) (i : Fin n) {z : Fin (n + 1) → ℝ}
    (hz : z (Fin.last n) = c.q (Fin.last s) (fun r ↦ z r.castSucc)) :
    liftedFun c Q i z = evalWithChain c.q (Q i) (fun r ↦ z r.castSucc) :=
  evalWithChain_liftedPoly_of_last_eq c (Q i) hz

/-- Polynomial representation of the normal vector field
`η = (h_{s+1,1}, …, h_{s+1,k}, 0, …, 0, -1)` along the shortened lifted chain `c.initLift`. -/
noncomputable def etaPoly {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (j : Fin (n + 1)) : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ :=
  Fin.lastCases (-1)
    (fun r : Fin n ↦ liftedPoly ((c.normalizeDependsOnFirst hk).chainPoly (Fin.last s) r)) j

@[simp]
theorem etaPoly_castSucc {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (r : Fin n) :
    etaPoly c hk r.castSucc =
      liftedPoly ((c.normalizeDependsOnFirst hk).chainPoly (Fin.last s) r) := by
  simp [etaPoly]

@[simp]
theorem etaPoly_last {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k) :
    etaPoly c hk (Fin.last n) = -1 := by
  simp [etaPoly]

theorem etaPoly_castSucc_eq_zero {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (r : Fin n) (hr : k ≤ r.1) :
    etaPoly c hk r.castSucc = 0 := by
  rw [etaPoly_castSucc, c.normalizeDependsOnFirst_chainPoly_eq_zero hk (Fin.last s) r hr,
    liftedPoly_zero]

theorem totalDegree_etaPoly_castSucc_le {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (r : Fin n) :
    (etaPoly c hk r.castSucc).totalDegree ≤ α := by
  rw [etaPoly_castSucc]
  exact (totalDegree_liftedPoly_le _).trans
    ((c.normalizeDependsOnFirst hk).chainPoly_deg (Fin.last s) r)

/-- The vector field `η(x, xₙ₊₁) = (h_{s+1,1}, …, h_{s+1,k}, 0, …, 0, -1)` in `ℝⁿ⁺¹`. -/
noncomputable def etaVec {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦ evalWithChain c.initLift.q (etaPoly c hk j) z

@[simp]
theorem etaVec_apply {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    etaVec c hk z j = evalWithChain c.initLift.q (etaPoly c hk j) z := by
  rfl

theorem etaVec_eq_gradientVec_of_last_eq {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    {z : Fin (n + 1) → ℝ}
    (hz : z (Fin.last n) = c.q (Fin.last s) (fun r ↦ z r.castSucc)) :
    etaVec c hk z =
      gradientVec
        (fun w : Fin (n + 1) → ℝ ↦ c.q (Fin.last s) (fun r ↦ w r.castSucc) - w (Fin.last n))
        z := by
  let π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun r ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc
  let projLast : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hcomp : HasFDerivAt (fun w : Fin (n + 1) → ℝ ↦ c.q (Fin.last s) (fun r ↦ w r.castSucc))
      ((fderiv ℝ (c.q (Fin.last s)) (π z)).comp π) z :=
    (c.differentiableAt (Fin.last s) (x := π z) trivial).hasFDerivAt.comp z π.hasFDerivAt
  have hsub : HasFDerivAt
      (fun w : Fin (n + 1) → ℝ ↦ c.q (Fin.last s) (fun r ↦ w r.castSucc) - w (Fin.last n))
      ((fderiv ℝ (c.q (Fin.last s)) (π z)).comp π - projLast) z :=
    hcomp.sub projLast.hasFDerivAt
  funext j
  rw [gradientVec_apply, partialDeriv_def, hsub.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, projLast,
    ContinuousLinearMap.proj_apply]
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · have hπ0 : π (Pi.single (Fin.last n) (1 : ℝ)) = 0 := by
      ext t
      simp [π]
    simp [etaVec_apply, etaPoly_last, evalWithChain_apply, hπ0]
  · have hπr : π (Pi.single r.castSucc (1 : ℝ)) = Pi.single r 1 := by
      ext t
      simp [π, Pi.single_apply, Fin.castSucc_inj]
    have hlast0 : (Pi.single r.castSucc (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.last n) = 0 := by
      simp [(Fin.castSucc_lt_last r).ne']
    rw [hπr, hlast0, sub_zero, etaVec_apply, etaPoly_castSucc,
      evalWithChain_liftedPoly_of_last_eq c _ hz]
    have hpd := (c.normalizeDependsOnFirst hk).pderiv_eq (Fin.last s) r (π z) trivial
    rw [PfaffianChain.normalizeDependsOnFirst_q, partialDeriv_def] at hpd
    rw [hpd, evalWithChain_apply, evalPrefixChain_apply]
    rfl

/-- The `(n + 1) × (n + 1)` Rolle matrix `M(z) = [∇g₁(z), …, ∇gₙ(z), η(z)]`. -/
noncomputable def rolleMatrix {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ)
    (z : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r col ↦
    Fin.lastCases (etaVec c hk z r) (fun i ↦ partialDeriv (liftedFun c Q i) r z) col

@[simp]
theorem rolleMatrix_apply {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ)
    (z : Fin (n + 1) → ℝ) (r col : Fin (n + 1)) :
    rolleMatrix c hk Q z r col =
      Fin.lastCases (etaVec c hk z r) (fun i ↦ partialDeriv (liftedFun c Q i) r z) col := by
  rfl

/-- Transpose invariance: `det (rolleMatrix c hk Q z)` equals the determinant of the matrix
whose first `n` rows are the gradients `∇g₁, …, ∇gₙ` and whose last row is `η`. -/
theorem rolleMatrix_det_eq_snocRow {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) (z : Fin (n + 1) → ℝ) :
    (rolleMatrix c hk Q z).det =
      (Matrix.of fun r col ↦
        Fin.lastCases (etaVec c hk z col)
          (fun i ↦ partialDeriv (liftedFun c Q i) col z) r).det := by
  rw [← Matrix.det_transpose]
  rfl

/-! ### Schur-Complement Determinant Identity and Block-Matrix Degree Bound -/

/-- Schur-complement determinant identity over any commutative ring:
`det (A + U * Vᵀ) = det (fromBlocks A (-U) Vᵀ 1)`. -/
theorem det_add_mul_transpose_eq_fromBlocks {R : Type*} [CommRing R] {t r : ℕ}
    (A : Matrix (Fin t) (Fin t) R) (U V : Matrix (Fin t) (Fin r) R) :
    (A + U * Vᵀ).det = (Matrix.fromBlocks A (-U) Vᵀ (1 : Matrix (Fin r) (Fin r) R)).det := by
  have hmul :
      Matrix.fromBlocks A (-U) Vᵀ (1 : Matrix (Fin r) (Fin r) R) *
        Matrix.fromBlocks (1 : Matrix (Fin t) (Fin t) R) 0 (-Vᵀ)
          (1 : Matrix (Fin r) (Fin r) R) =
      Matrix.fromBlocks (A + U * Vᵀ) (-U) 0 (1 : Matrix (Fin r) (Fin r) R) := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_neg, Matrix.neg_mul]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one] at hdet
  simpa using hdet.symm

/-- Negating a multivariate polynomial preserves its total degree. -/
private lemma totalDegree_neg_eq {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by
    ext d
    simp [MvPolynomial.mem_support_iff]
  simp only [MvPolynomial.totalDegree, hsupp]

/-- Total degree of an integer unit multiple `u • p` equals `p.totalDegree`. -/
private lemma totalDegree_units_smul {σ R : Type*} [CommRing R]
    (u : ℤˣ) (p : MvPolynomial σ R) :
    (u • p).totalDegree = p.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [totalDegree_neg_eq]

/-- Block-matrix Leibniz degree bound (Equation 3.4 of `arXiv:2607.29267`): if column `j` of `A`
and `Vᵀ` have degrees at most `d j`, and `U` has entries of degree at most `α` supported on a set
`S` of at most `m` rows, then `deg det (A + U * Vᵀ) ≤ ∑ j, d j + min m r * α`. -/
theorem totalDegree_det_add_mul_transpose_le {σ R : Type*} [CommRing R] {t r m α : ℕ}
    (A : Matrix (Fin t) (Fin t) (MvPolynomial σ R))
    (U V : Matrix (Fin t) (Fin r) (MvPolynomial σ R))
    (d : Fin t → ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ d j)
    (hV : ∀ j l, (V j l).totalDegree ≤ d j)
    (hU : ∀ i l, (U i l).totalDegree ≤ α)
    (S : Finset (Fin t)) (hSm : S.card ≤ m) (hUzero : ∀ i, i ∉ S → ∀ l, U i l = 0) :
    (A + U * Vᵀ).det.totalDegree ≤ (∑ j : Fin t, d j) + min m r * α := by
  classical
  rw [det_add_mul_transpose_eq_fromBlocks]
  let B : Matrix (Fin t ⊕ Fin r) (Fin t ⊕ Fin r) (MvPolynomial σ R) :=
    Matrix.fromBlocks A (-U) Vᵀ 1
  change B.det.totalDegree ≤ _
  rw [Matrix.det_apply]
  refine (totalDegree_sum_le _ _).trans (Finset.sup_le fun π _ ↦ ?_)
  rw [totalDegree_units_smul]
  by_cases hzero : ∃ c : Fin t ⊕ Fin r, B (π c) c = 0
  · obtain ⟨c, hc⟩ := hzero
    have hprod0 : (∏ x : Fin t ⊕ Fin r, B (π x) x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) hc
    simp [hprod0]
  push Not at hzero
  have hprod : (∏ c : Fin t ⊕ Fin r, B (π c) c).totalDegree ≤
      (∑ j : Fin t, (B (π (Sum.inl j)) (Sum.inl j)).totalDegree) +
      (∑ l : Fin r, (B (π (Sum.inr l)) (Sum.inr l)).totalDegree) := by
    calc (∏ c : Fin t ⊕ Fin r, B (π c) c).totalDegree
        ≤ ∑ c : Fin t ⊕ Fin r, (B (π c) c).totalDegree := totalDegree_prod_le _ _
      _ = (∑ j : Fin t, (B (π (Sum.inl j)) (Sum.inl j)).totalDegree) +
          (∑ l : Fin r, (B (π (Sum.inr l)) (Sum.inr l)).totalDegree) := Fintype.sum_sum_type _
  have hleft : ∑ j : Fin t, (B (π (Sum.inl j)) (Sum.inl j)).totalDegree ≤ ∑ j : Fin t, d j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    cases hπ : π (Sum.inl j) with
    | inl i =>
      simpa [B] using hA i j
    | inr l =>
      simpa [B] using hV j l
  let T : Finset (Fin r) := Finset.univ.filter fun l ↦ (π (Sum.inr l)).isLeft
  have hright_sum : ∑ l : Fin r, (B (π (Sum.inr l)) (Sum.inr l)).totalDegree ≤ T.card * α := by
    have hsplit : ∑ l : Fin r, (B (π (Sum.inr l)) (Sum.inr l)).totalDegree =
        ∑ l ∈ T, (B (π (Sum.inr l)) (Sum.inr l)).totalDegree := by
      refine (Finset.sum_subset (Finset.subset_univ T) fun l _ hl ↦ ?_).symm
      have hnotLeft : ¬ (π (Sum.inr l)).isLeft := by
        simpa [T] using hl
      cases hπ : π (Sum.inr l) with
      | inl i =>
        simp [hπ] at hnotLeft
      | inr l' =>
        change ((1 : Matrix (Fin r) (Fin r) (MvPolynomial σ R)) l' l).totalDegree = 0
        by_cases hll : l' = l
        · subst hll
          simp
        · simp [Matrix.one_apply_ne hll]
    rw [hsplit]
    calc ∑ l ∈ T, (B (π (Sum.inr l)) (Sum.inr l)).totalDegree
        ≤ ∑ _l ∈ T, α := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hLeft : (π (Sum.inr l)).isLeft := (Finset.mem_filter.mp hl).2
          cases hπ : π (Sum.inr l) with
          | inl i =>
            change (-U i l).totalDegree ≤ α
            rw [totalDegree_neg_eq]
            exact hU i l
          | inr l' =>
            simp [hπ] at hLeft
      _ = T.card * α := by simp
  have hT_le_r : T.card ≤ r := by
    calc T.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.subset_univ T)
      _ = r := by simp
  have hT_le_m : T.card ≤ m := by
    have hcard : T.card ≤ (S.image (Sum.inl : Fin t → Fin t ⊕ Fin r)).card := by
      refine Finset.card_le_card_of_injOn (fun l ↦ π (Sum.inr l)) (fun l hl ↦ ?_)
        (fun l₁ _ l₂ _ hEq ↦ Sum.inr.inj (π.injective hEq))
      have hLeft : (π (Sum.inr l)).isLeft := (Finset.mem_filter.mp hl).2
      cases hπ : π (Sum.inr l) with
      | inl i =>
        refine Finset.mem_image.mpr ⟨i, ?_, hπ.symm⟩
        by_contra hi
        have hU0 : U i l = 0 := hUzero i hi l
        have hB0 : B (π (Sum.inr l)) (Sum.inr l) = 0 := by
          rw [hπ]
          change -U i l = 0
          simp [hU0]
        exact hzero (Sum.inr l) hB0
      | inr l' =>
        simp [hπ] at hLeft
    exact hcard.trans (Finset.card_image_le.trans hSm)
  have hT_le : T.card ≤ min m r := le_min hT_le_m hT_le_r
  exact hprod.trans (Nat.add_le_add hleft (hright_sum.trans (Nat.mul_le_mul_right α hT_le)))

/-! ### Lemma 3.3: Pfaffian Degree Bound for the Rolle Determinant -/

/-- The polynomial matrix whose evaluation along `c.initLift.q` equals `rolleMatrix c hk Q`. -/
private noncomputable def rollePolyMatrix {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) :=
  Matrix.of fun r col ↦
    Fin.lastCases (etaPoly c hk r)
      (fun i ↦ pderivPoly (c.normalizeDependsOnFirst hk).initLift r (liftedPoly (Q i))) col

private lemma eval_rollePolyMatrix {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) (z : Fin (n + 1) → ℝ) :
    (rolleMatrix c hk Q z).det = evalWithChain c.initLift.q (rollePolyMatrix c hk Q).det z := by
  let φ : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ →+* ℝ :=
    MvPolynomial.eval (Sum.elim z fun l ↦ c.initLift.q l z)
  have hmat : rolleMatrix c hk Q z = φ.mapMatrix (rollePolyMatrix c hk Q) := by
    ext r col
    simp only [rolleMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, rollePolyMatrix,
      Matrix.of_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) col
    · simp [φ, etaVec_apply, evalWithChain_apply]
    · simp only [Fin.lastCases_castSucc]
      have hq : (c.normalizeDependsOnFirst hk).initLift.q = c.initLift.q := by
        funext l w
        simp [PfaffianChain.initLift_q, PfaffianChain.normalizeDependsOnFirst_q]
      have hfun : liftedFun c Q i =
          evalWithChain (c.normalizeDependsOnFirst hk).initLift.q (liftedPoly (Q i)) := by
        funext w
        simp [liftedFun_apply, hq]
      rw [hfun, partialDeriv_evalWithChain _ r (liftedPoly (Q i)) trivial, hq, evalWithChain_apply]
  rw [hmat, ← RingHom.map_det, evalWithChain_apply]

/-- Permutation of `Fin n` matching the row ordering of `j.castSucc.succAbove` against
replacing row `j` by the last row `Fin.last n`. -/
private noncomputable def rowSwapPerm {n : ℕ} (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun r : Fin n ↦
      if r.1 < j.1 then r
      else if h : r.1 + 1 < n then ⟨r.1 + 1, h⟩
      else j)
    (Finite.injective_iff_bijective.mp fun r₁ r₂ hEq ↦ by
      split_ifs at hEq with h1 h2 h3 h4 h5 h6
      · exact hEq
      · exfalso
        have := congrArg Fin.val hEq
        dsimp only at this
        omega
      · exfalso
        have := congrArg Fin.val hEq
        omega
      · exfalso
        have := congrArg Fin.val hEq
        dsimp only at this
        omega
      · exact Fin.ext (by
          have := congrArg Fin.val hEq
          dsimp only at this
          omega)
      · exfalso
        have := congrArg Fin.val hEq
        dsimp only at this
        omega
      · exfalso
        have := congrArg Fin.val hEq
        omega
      · exfalso
        have := congrArg Fin.val hEq
        dsimp only at this
        omega
      · exact Fin.ext (by omega))

private lemma card_filter_val_lt_le (n k : ℕ) :
    (Finset.univ.filter fun r : Fin n ↦ r.1 < k).card ≤ k := by
  have hle : (Finset.univ.filter fun r : Fin n ↦ r.1 < k).card ≤ (Finset.range k).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun r hr ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h)
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  simpa using hle

/-- **Lemma 3.3 (Rolle determinant degree)** of `arXiv:2607.29267`: if `c` is a global Pfaffian
chain of order `s + 1` and chain-degree `α` on `ℝⁿ` depending only on the first `k` coordinates,
and `Q₁, …, Qₙ ∈ ℝ[X₁, …, Xₙ, Y₁, …, Yₛ₊₁]` satisfy `deg(Qᵢ) ≤ βᵢ`, then
`z ↦ det (rolleMatrix c hk Q z)` is a Pfaffian function on `ℝⁿ⁺¹` with respect to the shortened
chain `c.initLift` of order `s` and degree at most `∑ i, (β i - 1) + min k (s + 1) * α`. -/
theorem lemma_rolle_det_degree {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (hk : c.DependsOnFirst k)
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ) (β : Fin n → ℕ)
    (hQ : ∀ i : Fin n, (Q i).totalDegree ≤ β i) :
    IsPfaffianWithChain c.initLift ((∑ i : Fin n, (β i - 1)) + min k (s + 1) * α)
      (fun z ↦ (rolleMatrix c hk Q z).det) := by
  classical
  rw [isPfaffianWithChain_iff]
  refine ⟨(rollePolyMatrix c hk Q).det, ?_, fun z _ ↦ eval_rollePolyMatrix c hk Q z⟩
  let c' := c.normalizeDependsOnFirst hk
  let M := rollePolyMatrix c hk Q
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) :=
    Matrix.of fun r col ↦ pderiv (Sum.inl r.castSucc) (liftedPoly (Q col))
  let U : Matrix (Fin n) (Fin s) (MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) :=
    Matrix.of fun r l ↦ liftPrefixPoly l (c'.initLift.chainPoly l r.castSucc)
  let V : Matrix (Fin n) (Fin s) (MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) :=
    Matrix.of fun col l ↦ pderiv (Sum.inr l) (liftedPoly (Q col))
  let vs : Fin n → MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ :=
    fun col ↦ pderiv (Sum.inl (Fin.last n)) (liftedPoly (Q col))
  have hA_deg : ∀ r col, (A r col).totalDegree ≤ β col - 1 := fun r col ↦
    (totalDegree_pderiv_le_sub_one _ _).trans
      (Nat.sub_le_sub_right ((totalDegree_liftedPoly_le (Q col)).trans (hQ col)) 1)
  have hV_deg : ∀ col l, (V col l).totalDegree ≤ β col - 1 := fun col l ↦
    (totalDegree_pderiv_le_sub_one _ _).trans
      (Nat.sub_le_sub_right ((totalDegree_liftedPoly_le (Q col)).trans (hQ col)) 1)
  have hvs_deg : ∀ col, (vs col).totalDegree ≤ β col - 1 := fun col ↦
    (totalDegree_pderiv_le_sub_one _ _).trans
      (Nat.sub_le_sub_right ((totalDegree_liftedPoly_le (Q col)).trans (hQ col)) 1)
  have hU_deg : ∀ r l, (U r l).totalDegree ≤ α := fun r l ↦
    (totalDegree_liftPrefixPoly_le l _).trans (c'.initLift.chainPoly_deg l r.castSucc)
  let S : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < k
  have hS_card : S.card ≤ k := card_filter_val_lt_le n k
  have hU_zero : ∀ r, r ∉ S → ∀ l, U r l = 0 := fun r hr l ↦ by
    have hk_le : k ≤ r.1 := by
      have : ¬ r.1 < k := by simpa [S] using hr
      omega
    have hch0 : c'.chainPoly l.castSucc r = 0 :=
      c.normalizeDependsOnFirst_chainPoly_eq_zero hk l.castSucc r hk_le
    simp [U, PfaffianChain.initLift_chainPoly_castSucc, hch0, liftPrefixPoly_zero]
  have hM_castSucc : ∀ r col : Fin n, M r.castSucc col.castSucc = (A + U * Vᵀ) r col := by
    intro r col
    simp only [M, rollePolyMatrix, Matrix.of_apply, Fin.lastCases_castSucc, pderivPoly_def,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, A, U, V]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hM_last : ∀ col : Fin n, M (Fin.last n) col.castSucc = vs col := by
    intro col
    simp [M, rollePolyMatrix, pderivPoly_def, PfaffianChain.initLift_chainPoly_last,
      liftPrefixPoly_zero, vs]
  change M.det.totalDegree ≤ _
  rw [Matrix.det_succ_column M (Fin.last n)]
  refine (totalDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · -- Last row entry `η (Fin.last n) = -1`
    have hsub : M.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = A + U * Vᵀ :=
      Matrix.ext fun r col ↦ by
        simp only [Matrix.submatrix_apply, Fin.succAbove_last]
        exact hM_castSucc r col
    have hval : M (Fin.last n) (Fin.last n) = -1 := by
      simp [M, rollePolyMatrix, etaPoly_last]
    rw [hsub, hval]
    have hsign :
        ((-1 : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) ^ ((Fin.last n).1 + (Fin.last n).1) *
          (-1) * (A + U * Vᵀ).det).totalDegree ≤ (A + U * Vᵀ).det.totalDegree := by
      have h1 :
          ((-1 : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) ^ ((Fin.last n).1 + (Fin.last n).1) *
            (-1)).totalDegree = 0 := by
        have hneg1 : (-1 : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) = C (-1 : ℝ) := by simp
        rw [hneg1, ← map_pow, ← map_mul, MvPolynomial.totalDegree_C]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [h1, zero_add])
    refine hsign.trans ((totalDegree_det_add_mul_transpose_le A U V (fun col ↦ β col - 1)
      hA_deg hV_deg hU_deg S hS_card hU_zero).trans ?_)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right α (min_le_min_left k (Nat.le_succ s))) _
  · -- Row `j.castSucc` entry `η (j.castSucc) = h_{s+1, j}`
    by_cases hj : k ≤ j.1
    · have hval : M j.castSucc (Fin.last n) = 0 := by
        simp [M, rollePolyMatrix, etaPoly_castSucc_eq_zero c hk j hj]
      simp [hval]
    have hjlt : j.1 < k := Nat.lt_of_not_ge hj
    let A' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) :=
      Matrix.of fun r col ↦ if r = j then vs col else A r col
    let U' : Matrix (Fin n) (Fin s) (MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) :=
      Matrix.of fun r l ↦ if r = j then 0 else U r l
    have hA'_deg : ∀ r col, (A' r col).totalDegree ≤ β col - 1 := fun r col ↦ by
      simp only [A', Matrix.of_apply]
      split_ifs
      · exact hvs_deg col
      · exact hA_deg r col
    have hU'_deg : ∀ r l, (U' r l).totalDegree ≤ α := fun r l ↦ by
      simp only [U', Matrix.of_apply]
      split_ifs
      · simp
      · exact hU_deg r l
    have hS'_card : (S.erase j).card ≤ k - 1 := by
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩
      rw [Finset.card_erase_of_mem hjS]
      exact Nat.sub_le_sub_right hS_card 1
    have hU'_zero : ∀ r, r ∉ S.erase j → ∀ l, U' r l = 0 := fun r hr l ↦ by
      simp only [U', Matrix.of_apply]
      split_ifs with hrj
      · rfl
      · have hrS : r ∉ S := fun h ↦ hr (Finset.mem_erase.mpr ⟨hrj, h⟩)
        exact hU_zero r hrS l
    have hsub : M.submatrix j.castSucc.succAbove (Fin.last n).succAbove =
        (A' + U' * Vᵀ).submatrix (rowSwapPerm j) id :=
      Matrix.ext fun r col ↦ by
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, id_eq]
        by_cases h1 : r.1 < j.1
        · have hsucc : j.castSucc.succAbove r = r.castSucc :=
            Fin.succAbove_of_castSucc_lt j.castSucc r (by exact h1)
          have hperm : rowSwapPerm j r = r := by
            change (if r.1 < j.1 then r else if h : r.1 + 1 < n then ⟨r.1 + 1, h⟩ else j) = r
            split_ifs
            rfl
          have hrj : r ≠ j := fun h ↦ by omega
          rw [hsucc, hperm, hM_castSucc r col]
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, A', U',
            Matrix.of_apply, hrj, ↓reduceIte]
        · by_cases h2 : r.1 + 1 < n
          · have hsucc : j.castSucc.succAbove r = (⟨r.1 + 1, h2⟩ : Fin n).castSucc := by
              rw [Fin.succAbove_of_le_castSucc j.castSucc r (by exact Nat.le_of_not_lt h1)]
              rfl
            have hperm : rowSwapPerm j r = ⟨r.1 + 1, h2⟩ := by
              change (if r.1 < j.1 then r else if h : r.1 + 1 < n then ⟨r.1 + 1, h⟩ else j) = _
              split_ifs
              rfl
            have hrj : (⟨r.1 + 1, h2⟩ : Fin n) ≠ j := fun h ↦ by
              have := congrArg Fin.val h
              dsimp only at this
              omega
            rw [hsucc, hperm, hM_castSucc ⟨r.1 + 1, h2⟩ col]
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, A', U',
              Matrix.of_apply, hrj, ↓reduceIte]
          · have hsucc : j.castSucc.succAbove r = Fin.last n := by
              rw [Fin.succAbove_of_le_castSucc j.castSucc r (by exact Nat.le_of_not_lt h1)]
              exact Fin.ext (by
                simp only [Fin.val_succ, Fin.val_last]
                omega)
            have hperm : rowSwapPerm j r = j := by
              change (if r.1 < j.1 then r else if h : r.1 + 1 < n then ⟨r.1 + 1, h⟩ else j) = j
              split_ifs
              rfl
            rw [hsucc, hperm, hM_last col]
            simp [A', U', Matrix.mul_apply]
    have hminor_deg :
        (M.submatrix j.castSucc.succAbove (Fin.last n).succAbove).det.totalDegree ≤
          (∑ col : Fin n, (β col - 1)) + min (k - 1) s * α := by
      rw [hsub, Matrix.det_permute]
      have hsign_mul :
          ((((Equiv.Perm.sign (rowSwapPerm j) : ℤ) :
              MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) * (A' + U' * Vᵀ).det).totalDegree) =
            (A' + U' * Vᵀ).det.totalDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (rowSwapPerm j)) with h | h
        · rw [h]
          simp
        · rw [h]
          simp [totalDegree_neg_eq]
      rw [hsign_mul]
      exact totalDegree_det_add_mul_transpose_le A' U' V (fun col ↦ β col - 1)
        hA'_deg hV_deg hU'_deg (S.erase j) hS'_card hU'_zero
    have heta_deg : (M j.castSucc (Fin.last n)).totalDegree ≤ α := by
      simpa [M, rollePolyMatrix] using totalDegree_etaPoly_castSucc_le c hk j
    have hpow_deg :
        ((-1 : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) ^
          (j.castSucc.1 + (Fin.last n).1)).totalDegree = 0 := by
      have hneg1 : (-1 : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) = C (-1 : ℝ) := by simp
      rw [hneg1, ← map_pow, MvPolynomial.totalDegree_C]
    calc ((-1 : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) ^ (j.castSucc.1 + (Fin.last n).1) *
            M j.castSucc (Fin.last n) *
            (M.submatrix j.castSucc.succAbove (Fin.last n).succAbove).det).totalDegree
        ≤ ((-1 : MvPolynomial (Fin (n + 1) ⊕ Fin s) ℝ) ^ (j.castSucc.1 + (Fin.last n).1) *
            M j.castSucc (Fin.last n)).totalDegree +
            (M.submatrix j.castSucc.succAbove (Fin.last n).succAbove).det.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ (0 + α) + ((∑ col : Fin n, (β col - 1)) + min (k - 1) s * α) := by
          refine Nat.add_le_add ?_ hminor_deg
          exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [hpow_deg]; exact Nat.add_le_add_left heta_deg 0)
      _ = (∑ col : Fin n, (β col - 1)) + (min (k - 1) s + 1) * α := by
          rw [Nat.add_mul, one_mul]
          omega
      _ = (∑ col : Fin n, (β col - 1)) + min k (s + 1) * α := by
          congr 2
          omega

end Papers.arxiv_2607_29267
