module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, "On the Tension Between
   Full-Rankness and Self-Reducibility for Set-Multilinear Polynomials", lipics-mfcs-2026-69, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2026.69. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2026_69.Definitions
public import Papers.lipics_mfcs_2026_69.Propagation
public import Papers.lipics_mfcs_2026_69.Barrier
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Full-Rank Examples (Appendix B)

This file formalizes Appendix B of the paper:
- **Appendix B.1 (Nisan–Wigderson polynomial)**: `nwPoly`, **Fact 17** (`relRank_nwPoly_eq_one`,
  `isFullRank_nwPoly`), and **Proposition 18** (`nwPoly_hasMidpointDecomposition`,
  `nwPoly_minSDecompWidth_midpoint`).
- **Appendix B.2 (Dyck polynomial)**: `dyckRec`, `dyckPolyRaw`, `dyckPoly`, **Fact 19**
  (`relRank_dyckPoly_eq_one`, `isFullRank_dyckPoly`), and the resulting midpoint-width barrier
  (`dyckPoly_midpoint_width_ge`, `dyckPoly_minSDecompWidth_midpoint`).
-/

namespace Papers.lipics_mfcs_2026_69

open Cslib.Circuits.Arithmetic
open MvPolynomial

/-! ### Auxiliary product-of-monomials and square-matrix rank/det helpers -/

section Helpers

private theorem prod_X_eq_monomial {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, (X (v i) : MvPolynomial σ R)) =
      monomial (∑ i ∈ s, Finsupp.single (v i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]

private theorem square_det_ne_zero_of_rank_eq_card {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (M : Matrix ι ι K) (hr : M.rank = Fintype.card ι) : M.det ≠ 0 := by
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    unfold Matrix.rank at hr
    rw [Module.finrank_pi, hr]
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp htop
  choose col hcol using fun j : ι => hsurj (Pi.single j (1 : K))
  let N : Matrix ι ι K := Matrix.of fun i j => col j i
  have hMN : M * N = 1 := by
    ext i j
    have h := congrFun (hcol j) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, N,
      Matrix.one_apply, Pi.single_apply, eq_comm] using h
  intro hdet
  have h1 : (1 : K) = 0 := by
    calc (1 : K) = (1 : Matrix ι ι K).det := Matrix.det_one.symm
      _ = (M * N).det := by rw [hMN]
      _ = M.det * N.det := Matrix.det_mul M N
      _ = 0 := by rw [hdet, zero_mul]
  exact one_ne_zero h1

private theorem square_rank_eq_card_of_det_ne_zero {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (M : Matrix ι ι K) (hdet : M.det ≠ 0) : M.rank = Fintype.card ι := by
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨N, hMN⟩ := hunit.exists_right_inv
  apply le_antisymm
  · exact M.rank_le_card_height
  · calc Fintype.card ι = (1 : Matrix ι ι K).rank := (Matrix.rank_one (n := ι) (R := K)).symm
      _ = (M * N).rank := by rw [hMN]
      _ ≤ M.rank := Matrix.rank_mul_le_left M N

private theorem rank_submatrix_equiv {m n m' n' K : Type*} [Finite m] [Fintype n]
    [Finite m'] [Fintype n'] [Field K] (M : Matrix m n K) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (M.submatrix e₁ e₂).rank = M.rank := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite m'
  apply le_antisymm
  · exact M.rank_submatrix_le e₁ e₂
  · have hback : (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = M := by
      ext i j; simp
    calc M.rank = ((M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm).rank := by rw [hback]
      _ ≤ (M.submatrix e₁ e₂).rank := (M.submatrix e₁ e₂).rank_submatrix_le e₁.symm e₂.symm

private theorem rank_smul_ne_zero {m n K : Type*} [Finite m] [Fintype n] [Field K]
    (M : Matrix m n K) {c : K} (hc : c ≠ 0) : (c • M).rank = M.rank := by
  classical
  have := Fintype.ofFinite m
  have h1 : c • M = (c • (1 : Matrix m m K)) * M := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have h2 : M = (c⁻¹ • (1 : Matrix m m K)) * (c • M) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  apply le_antisymm
  · rw [h1]; exact Matrix.rank_mul_le_right _ _
  · calc M.rank = ((c⁻¹ • (1 : Matrix m m K)) * (c • M)).rank := by rw [← h2]
      _ ≤ (c • M).rank := Matrix.rank_mul_le_right _ _

private theorem map_relMatrix_entry {σ R S : Type*} [CommSemiring R] [CommSemiring S] {d : ℕ}
    (φ : R →+* S) (blk : σ → Fin d) (A B : Finset (Fin d)) (f : MvPolynomial σ R) :
    relMatrix blk A B (MvPolynomial.map φ f) = (relMatrix blk A B f).map φ := by
  ext r c
  simp [relMatrix_apply, coeff_map]

end Helpers

/-! ### Appendix B.1: The Nisan–Wigderson polynomial (Fact 17 and Proposition 18) -/

section NisanWigderson

variable {K : Type*} [Field K]

/-- Evaluate the degree-`< m` univariate polynomial with coefficient vector `c : Fin m → Fq`
at a point `α ∈ Fq`. -/
@[expose] public def evalCoeffs {Fq : Type*} [Semiring Fq] {m : ℕ}
    (c : Fin m → Fq) (α : Fq) : Fq :=
  ∑ k : Fin m, c k * α ^ k.val

/-- The Nisan–Wigderson design polynomial `NW_{q, 2m}` (Appendix B.1) over coefficient ring `K`,
with index field `Fq` and distinct evaluation points `pts : Fin (2 * m) → Fq`. -/
@[expose] public noncomputable def nwPoly (K : Type*) [CommSemiring K]
    {Fq : Type*} [Semiring Fq] [Fintype Fq] {m : ℕ} (pts : Fin (2 * m) → Fq) :
    MvPolynomial (Fin (2 * m) × Fq) K :=
  ∑ c : Fin m → Fq, ∏ j : Fin (2 * m), X (j, evalCoeffs c (pts j))

/-- `nwPoly K pts` is set-multilinear on `Finset.univ`. -/
public theorem isSetMultilinear_nwPoly {Fq : Type*} [Semiring Fq] [Fintype Fq] {m : ℕ}
    (pts : Fin (2 * m) → Fq) :
    IsSetMultilinear (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) Finset.univ
      (nwPoly K pts) := by
  refine IsSetMultilinear.sum Finset.univ fun c _ => ?_
  have hprod := IsSetMultilinear.prod (blk := (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)))
    Finset.univ (T := fun j : Fin (2 * m) => ({j} : Finset (Fin (2 * m))))
    (f := fun j : Fin (2 * m) => (X (j, evalCoeffs c (pts j)) : MvPolynomial (Fin (2 * m) × Fq) K))
    (fun i _ j _ hij => Finset.disjoint_singleton.mpr hij)
    (fun j _ => isSetMultilinear_X (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m))
      (j, evalCoeffs c (pts j)))
  have hbi : Finset.univ.biUnion (fun j : Fin (2 * m) => ({j} : Finset (Fin (2 * m)))) =
      Finset.univ := by ext x; simp
  rwa [hbi] at hprod

/-- Evaluation of degree-`< m` polynomials over a finite field `Fq` at any `m` distinct points is
a bijection. -/
private theorem evalOn_bijective {Fq : Type*} [Field Fq] [Finite Fq] {m : ℕ}
    {pts : Fin (2 * m) → Fq} (hpts : Function.Injective pts)
    (S : Finset (Fin (2 * m))) (hS : S.card = m) :
    Function.Bijective (fun (c : Fin m → Fq) (j : S) => evalCoeffs c (pts j.1)) := by
  classical
  have := Fintype.ofFinite Fq
  have hinj : Function.Injective (fun (c : Fin m → Fq) (j : S) => evalCoeffs c (pts j.1)) := by
    intro c₁ c₂ heq
    let p : Polynomial Fq := ∑ k : Fin m, Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val
    have hp_coeff : ∀ r : ℕ, p.coeff r = if h : r < m then c₁ ⟨r, h⟩ - c₂ ⟨r, h⟩ else 0 := by
      intro r
      have hsum : p.coeff r =
          ∑ k : Fin m, (Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val).coeff r :=
        map_sum (Polynomial.lcoeff Fq r)
          (fun k : Fin m => Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val) Finset.univ
      rw [hsum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hr : r < m
      · rw [dite_eq_left hr, Finset.sum_eq_single (⟨r, hr⟩ : Fin m)]
        · simp
        · intro k _ hkne
          have : r ≠ k.val := fun h => hkne (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : r ≠ k.val := by omega
        simp [this]
    have hp_zero : p = 0 := by
      by_contra hne
      have hdeg : p.natDegree < m := by
        by_contra hge
        have hle : m ≤ p.natDegree := Nat.le_of_not_lt hge
        have hlead : p.coeff p.natDegree = 0 := by
          rw [hp_coeff, dite_eq_right (by omega)]
        exact Polynomial.leadingCoeff_ne_zero.mpr hne hlead
      have hsub : S.image pts ⊆ p.roots.toFinset := by
        intro α hα
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hα
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        have heval_j := congrFun heq ⟨j, hjS⟩
        have hev_sum : Polynomial.eval (pts j) p =
            ∑ k : Fin m, Polynomial.eval (pts j)
              (Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val) :=
          map_sum (Polynomial.evalRingHom (pts j))
            (fun k : Fin m => Polynomial.C (c₁ k - c₂ k) * Polynomial.X ^ k.val) Finset.univ
        rw [hev_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr heval_j
      have hcard_le : m ≤ p.natDegree := by
        calc m = S.card := hS.symm
          _ = (S.image pts).card := (Finset.card_image_of_injective S hpts).symm
          _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
          _ ≤ p.natDegree := Polynomial.card_roots' p
      omega
    funext k
    have hk := congrArg (fun q : Polynomial Fq => q.coeff k.val) hp_zero
    rw [hp_coeff, dite_eq_left k.isLt, Polynomial.coeff_zero] at hk
    exact sub_eq_zero.mp hk
  have hcard : Fintype.card (Fin m → Fq) = Fintype.card (S → Fq) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Exact rank of `relMatrix` for `nwPoly` under any balanced bipartition `(A, Aᶜ)`. -/
public theorem rank_relMatrix_nwPoly {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ}
    {pts : Fin (2 * m) → Fq} (hpts : Function.Injective pts)
    (A : Finset (Fin (2 * m))) (hA : A.card = m) :
    (relMatrix (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) A Aᶜ (nwPoly K pts)).rank =
      (Fintype.card Fq) ^ m := by
  classical
  have hAc : Aᶜ.card = m := by
    have := Finset.card_compl A
    rw [Fintype.card_fin, hA] at this
    omega
  let eA_fun : (Fin m → Fq) ≃ (↑A → Fq) := Equiv.ofBijective _ (evalOn_bijective hpts A hA)
  let eAc_fun : (Fin m → Fq) ≃ (↑Aᶜ → Fq) := Equiv.ofBijective _ (evalOn_bijective hpts Aᶜ hAc)
  let blkEquiv : ∀ S : Finset (Fin (2 * m)),
      (S → Fq) ≃ BlockChoice (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) S :=
    fun S =>
      { toFun := fun f j => ⟨(j.1, f j), rfl⟩
        invFun := fun r j => (r j).1.2
        left_inv := fun _ => rfl
        right_inv := fun r => by
          funext j
          exact Subtype.ext (Prod.ext (r j).2.symm rfl) }
  let eA : (Fin m → Fq) ≃ BlockChoice (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) A :=
    eA_fun.trans (blkEquiv A)
  let eAc : (Fin m → Fq) ≃ BlockChoice (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) Aᶜ :=
    eAc_fun.trans (blkEquiv Aᶜ)
  have hmat : (relMatrix (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) A Aᶜ
      (nwPoly K pts)).submatrix eA eAc = (1 : Matrix (Fin m → Fq) (Fin m → Fq) K) := by
    ext f g
    simp only [Matrix.submatrix_apply, relMatrix_apply, nwPoly, coeff_sum, Matrix.one_apply]
    have hcoeff : ∀ c : Fin m → Fq,
        (∏ j : Fin (2 * m), (X (j, evalCoeffs c (pts j)) : MvPolynomial (Fin (2 * m) × Fq) K)).coeff
          (blockMonomial Prod.fst A (eA f) + blockMonomial Prod.fst Aᶜ (eAc g)) =
        if c = f ∧ c = g then (1 : K) else 0 := by
      intro c
      rw [prod_X_eq_monomial, coeff_monomial]
      have hiff : (∑ j : Fin (2 * m), Finsupp.single (j, evalCoeffs c (pts j)) 1 =
          blockMonomial Prod.fst A (eA f) + blockMonomial Prod.fst Aᶜ (eAc g)) ↔
          c = f ∧ c = g := by
        constructor
        · intro heq
          have hpt : ∀ j : Fin (2 * m),
              (j ∈ A → evalCoeffs c (pts j) = evalCoeffs f (pts j)) ∧
              (j ∈ Aᶜ → evalCoeffs c (pts j) = evalCoeffs g (pts j)) := by
            intro j
            have hval := DFunLike.congr_fun heq (j, evalCoeffs c (pts j))
            rw [Finsupp.finsetSum_apply, Finsupp.add_apply, blockMonomial_apply,
              blockMonomial_apply] at hval
            rw [Finset.sum_eq_single j] at hval
            · simp only [Finsupp.single_apply, ↓reduceIte] at hval
              constructor
              · intro hjA
                have hjnot : j ∉ Aᶜ := by simp [hjA]
                rw [dite_eq_left hjA, dite_eq_right hjnot, add_zero] at hval
                by_contra hne
                have hneq : (eA f ⟨j, hjA⟩).1 ≠ (j, evalCoeffs c (pts j)) := by
                  intro h
                  have h2 := congrArg Prod.snd h
                  exact hne h2.symm
                rw [ite_eq_right hneq] at hval
                omega
              · intro hjAc
                have hjnot : j ∉ A := Finset.mem_compl.mp hjAc
                rw [dite_eq_right hjnot, dite_eq_left hjAc, zero_add] at hval
                by_contra hne
                have hneq : (eAc g ⟨j, hjAc⟩).1 ≠ (j, evalCoeffs c (pts j)) := by
                  intro h
                  have h2 := congrArg Prod.snd h
                  exact hne h2.symm
                rw [ite_eq_right hneq] at hval
                omega
            · intro i _ hij
              simp [hij]
            · intro h; exact absurd (Finset.mem_univ j) h
          constructor
          · exact eA_fun.injective (funext fun ⟨j, hj⟩ => (hpt j).1 hj)
          · exact eAc_fun.injective (funext fun ⟨j, hj⟩ => (hpt j).2 hj)
        · rintro ⟨rfl, rfl⟩
          ext ⟨j, α⟩
          rw [Finsupp.finsetSum_apply, Finsupp.add_apply, blockMonomial_apply, blockMonomial_apply]
          rw [Finset.sum_eq_single j]
          · by_cases hjA : j ∈ A
            · have hjnot : j ∉ Aᶜ := by simp [hjA]
              rw [dite_eq_left hjA, dite_eq_right hjnot, add_zero]
              simp [eA, eA_fun, blkEquiv, Finsupp.single_apply]
            · have hjAc : j ∈ Aᶜ := Finset.mem_compl.mpr hjA
              rw [dite_eq_right hjA, dite_eq_left hjAc, zero_add]
              simp [eAc, eAc_fun, blkEquiv, Finsupp.single_apply]
          · intro i _ hij
            simp [hij]
          · intro h; exact absurd (Finset.mem_univ j) h
      by_cases h : c = f ∧ c = g
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    simp_rw [hcoeff]
    by_cases hfg : f = g
    · subst hfg
      rw [ite_eq_left rfl, Finset.sum_eq_single f]
      · simp
      · intro c _ hcf; exact ite_eq_right fun h => hcf h.1
      · intro h; exact absurd (Finset.mem_univ f) h
    · rw [ite_eq_right hfg]
      refine Finset.sum_eq_zero fun c _ => ?_
      exact ite_eq_right fun h => hfg (h.1.symm.trans h.2)
  have hrank : (relMatrix (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) A Aᶜ (nwPoly K pts)).rank =
      (1 : Matrix (Fin m → Fq) (Fin m → Fq) K).rank := by
    rw [← hmat, rank_submatrix_equiv]
  rw [hrank, Matrix.rank_one, Fintype.card_fun, Fintype.card_fin]

/-- **Fact 17 (Relative rank = 1)**: for every balanced bipartition `(A, Aᶜ)`,
`relRank Prod.fst A Aᶜ (nwPoly K pts) = 1`. -/
public theorem relRank_nwPoly_eq_one {Fq : Type*} [Field Fq] [Fintype Fq] {m : ℕ}
    {pts : Fin (2 * m) → Fq} (hpts : Function.Injective pts)
    (A : Finset (Fin (2 * m))) (hA : A.card = m) :
    relRank (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) A Aᶜ (nwPoly K pts) = 1 := by
  have hblk : ∀ i : Fin (2 * m),
      Fintype.card {x : Fin (2 * m) × Fq // x.1 = i} = Fintype.card Fq := by
    intro i
    let e : {x : Fin (2 * m) × Fq // x.1 = i} ≃ Fq :=
      { toFun := fun x => x.1.2
        invFun := fun α => ⟨(i, α), rfl⟩
        left_inv := fun ⟨⟨j, α⟩, hj⟩ => by dsimp at hj; subst hj; rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  have hAc : Aᶜ.card = m := by
    have := Finset.card_compl A
    rw [Fintype.card_fin, hA] at this
    omega
  rw [relRank, rank_relMatrix_nwPoly hpts A hA, card_blockChoice_uniform hblk,
    card_blockChoice_uniform hblk, hA, hAc]
  have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (((Fintype.card Fq) ^ m * (Fintype.card Fq) ^ m : ℕ) : ℝ) =
      ((Fintype.card Fq : ℝ) ^ m) ^ 2 := by
    push_cast; ring
  rw [hsq, Real.sqrt_sq (by positivity), Nat.cast_pow, div_self (by positivity)]

/-- **Fact 17**: the Nisan–Wigderson polynomial `NW_{q, 2m}` is full-rank (Definition 9) for every
word-weight scale `k ≥ 1`. -/
public theorem isFullRank_nwPoly {Fq : Type*} [Field Fq] [Fintype Fq]
    {m k : ℕ} (hk : 1 ≤ k) {pts : Fin (2 * m) → Fq} (hpts : Function.Injective pts) :
    IsFullRank (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) k (nwPoly K pts) := by
  intro w hw
  rw [mem_balancedUniformWords hk] at hw
  have hcard : (wordPos w).card = m := by
    have := ((isBalancedWord_iff_even_and_card_pos hk hw.1).mp hw.2).2
    omega
  have hneg : wordNeg w = (wordPos w)ᶜ := (compl_wordPos (w := w)).symm
  rw [relrk_eq_relRank, hneg]
  exact relRank_nwPoly_eq_one hpts (wordPos w) hcard

/-- **Proposition 18 (Upper bound)**: `NW_{q, 2m}` admits a midpoint decomposition of width
`q ^ m`. -/
public theorem nwPoly_hasMidpointDecomposition {Fq : Type*} [Semiring Fq] [Fintype Fq] {m : ℕ}
    (pts : Fin (2 * m) → Fq) :
    HasSDecomposition (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) (midpointSet (2 * m))
      (nwPoly K pts) ((Fintype.card Fq) ^ m) := by
  classical
  have hcard : Fintype.card (Fin m → Fq) = (Fintype.card Fq) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
  let e : Fin ((Fintype.card Fq) ^ m) ≃ (Fin m → Fq) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun t => ∏ j ∈ midpointSet (2 * m), X (j, evalCoeffs (e t) (pts j)),
    fun t => ∏ j ∈ (midpointSet (2 * m))ᶜ, X (j, evalCoeffs (e t) (pts j)), ?_, ?_, ?_⟩
  · intro t
    have hprod := IsSetMultilinear.prod (blk := (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)))
      (midpointSet (2 * m)) (T := fun j : Fin (2 * m) => ({j} : Finset (Fin (2 * m))))
      (f := fun j => (X (j, evalCoeffs (e t) (pts j)) : MvPolynomial (Fin (2 * m) × Fq) K))
      (fun i _ j _ hij => Finset.disjoint_singleton.mpr hij)
      (fun j _ => isSetMultilinear_X (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m))
        (j, evalCoeffs (e t) (pts j)))
    have hbi : (midpointSet (2 * m)).biUnion
        (fun j : Fin (2 * m) => ({j} : Finset (Fin (2 * m)))) = midpointSet (2 * m) := by
      ext x; simp
    rwa [hbi] at hprod
  · intro t
    have hprod := IsSetMultilinear.prod (blk := (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)))
      (midpointSet (2 * m))ᶜ (T := fun j : Fin (2 * m) => ({j} : Finset (Fin (2 * m))))
      (f := fun j => (X (j, evalCoeffs (e t) (pts j)) : MvPolynomial (Fin (2 * m) × Fq) K))
      (fun i _ j _ hij => Finset.disjoint_singleton.mpr hij)
      (fun j _ => isSetMultilinear_X (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m))
        (j, evalCoeffs (e t) (pts j)))
    have hbi : (midpointSet (2 * m))ᶜ.biUnion
        (fun j : Fin (2 * m) => ({j} : Finset (Fin (2 * m)))) = (midpointSet (2 * m))ᶜ := by
      ext x; simp
    rwa [hbi] at hprod
  · rw [nwPoly]
    calc ∑ c : Fin m → Fq, ∏ j : Fin (2 * m), X (j, evalCoeffs c (pts j))
        = ∑ t : Fin ((Fintype.card Fq) ^ m), ∏ j : Fin (2 * m), X (j, evalCoeffs (e t) (pts j)) :=
          (Equiv.sum_comp e _).symm
      _ = ∑ t : Fin ((Fintype.card Fq) ^ m),
            (∏ j ∈ midpointSet (2 * m), X (j, evalCoeffs (e t) (pts j))) *
            (∏ j ∈ (midpointSet (2 * m))ᶜ, X (j, evalCoeffs (e t) (pts j))) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]

/-- **Proposition 18 (Exact minimum midpoint width)**: the minimum midpoint-decomposition width of
`NW_{q, 2m}` is exactly `q ^ m`. -/
public theorem nwPoly_minSDecompWidth_midpoint {Fq : Type*} [Field Fq] [Fintype Fq]
    {m : ℕ} {pts : Fin (2 * m) → Fq} (hpts : Function.Injective pts) :
    minSDecompWidth (Prod.fst : Fin (2 * m) × Fq → Fin (2 * m)) (midpointSet (2 * m))
      (nwPoly K pts) = (Fintype.card Fq) ^ m := by
  rw [minSDecompWidth_eq_rank_relMatrix (midpointSet (2 * m)) (isSetMultilinear_nwPoly pts)]
  have hmid : (midpointSet (2 * m)).card = m := by
    rw [card_midpointSet]; omega
  exact rank_relMatrix_nwPoly hpts (midpointSet (2 * m)) hmid

end NisanWigderson

/-! ### Appendix B.2: The Dyck polynomial (Fact 19 and midpoint width barrier) -/

section DyckPolynomial

/-- The recursive Dyck polynomial `f_{i, j}` (Appendix B.2) parameterized by an arbitrary
auxiliary weight function `y : ℕ → ℕ → R` over a commutative semiring `R`. -/
@[expose] public noncomputable def dyckRec (R : Type*) [CommSemiring R] (y : ℕ → ℕ → R)
    {d n : ℕ} (i j : ℕ) : MvPolynomial (Fin d × Fin n) R :=
  if hlt : i < j then
    if h1 : j = i + 1 then
      if hi : i < d then
        if hj : j < d then
          C (y i j * y j i) * blockInnerProd R ⟨i, hi⟩ ⟨j, hj⟩
        else 0
      else 0
    else if Even (j - i) then
      0
    else
      (if hi : i < d then
        if hj : j < d then
          C (y i j * y j i) * blockInnerProd R ⟨i, hi⟩ ⟨j, hj⟩ * dyckRec R y (i + 1) (j - 1)
        else 0
      else 0) +
      ∑ r ∈ (Finset.Ioo i j).attach,
        dyckRec R y i r.1 * dyckRec R y (r.1 + 1) j
  else 0
termination_by j - i
decreasing_by
  · omega
  · have := (Finset.mem_Ioo.mp r.2).2; omega
  · have := (Finset.mem_Ioo.mp r.2).1; omega

/-- Auxiliary variable `y_{i, j}` in `MvPolynomial (Fin d × Fin d) K`. -/
@[expose] public noncomputable def dyckYVar (K : Type*) [CommSemiring K] (d : ℕ) (i j : ℕ) :
    MvPolynomial (Fin d × Fin d) K :=
  if hi : i < d then
    if hj : j < d then X (⟨i, hi⟩, ⟨j, hj⟩) else 0
  else 0

/-- The Dyck polynomial `F_{n, d}` over `K[Y]` (before passing to the fraction field `K(Y)`). -/
@[expose] public noncomputable def dyckPolyRaw (K : Type*) [CommSemiring K] (d n : ℕ) :
    MvPolynomial (Fin d × Fin n) (MvPolynomial (Fin d × Fin d) K) :=
  dyckRec (MvPolynomial (Fin d × Fin d) K) (dyckYVar K d) 0 (d - 1)

/-- The Dyck polynomial `F_{n, d}` (Appendix B.2) viewed as a polynomial in `X` over the rational
function field `K(Y) = FractionRing (MvPolynomial (Fin d × Fin d) K)`. -/
@[expose] public noncomputable def dyckPoly (K : Type*) [Field K] (d n : ℕ) :
    MvPolynomial (Fin d × Fin n) (FractionRing (MvPolynomial (Fin d × Fin d) K)) :=
  dyckRec (FractionRing (MvPolynomial (Fin d × Fin d) K))
    (fun i j => algebraMap (MvPolynomial (Fin d × Fin d) K)
      (FractionRing (MvPolynomial (Fin d × Fin d) K)) (dyckYVar K d i j))
    0 (d - 1)

/-- `dyckRec` commutes with coefficient-ring homomorphisms. -/
private theorem map_dyckRec {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (y : ℕ → ℕ → R) {d n : ℕ} (i j : ℕ) :
    MvPolynomial.map φ (dyckRec R y (d := d) (n := n) i j) =
      dyckRec S (fun a b => φ (y a b)) (d := d) (n := n) i j := by
  have hbip : ∀ (a b : Fin d),
      MvPolynomial.map φ (blockInnerProd R (n := n) a b) = blockInnerProd S (n := n) a b :=
    fun a b => map_blockInnerProd φ a b
  induction hlen : j - i using Nat.strong_induction_on generalizing i j with
  | ind k ih =>
    conv_lhs => rw [dyckRec]
    conv_rhs => rw [dyckRec]
    by_cases hlt : i < j
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases h1 : j = i + 1
      · rw [dite_eq_left h1, dite_eq_left h1]
        split_ifs
        · simp [map_mul, map_C, hbip]
        · simp
        · simp
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases hev : Even (j - i)
        · rw [ite_eq_left hev, ite_eq_left hev, map_zero]
        · rw [ite_eq_right hev, ite_eq_right hev, map_add, map_sum]
          congr 1
          · split_ifs
            · rw [map_mul, map_mul, map_C, map_mul, hbip, ih (j - 1 - (i + 1)) (by omega) _ _ rfl]
            · simp
            · simp
          · refine Finset.sum_congr rfl fun r _ => ?_
            have hr1 := (Finset.mem_Ioo.mp r.2).1
            have hr2 := (Finset.mem_Ioo.mp r.2).2
            rw [map_mul, ih (r.1 - i) (by omega) _ _ rfl, ih (j - (r.1 + 1)) (by omega) _ _ rfl]
    · rw [dite_eq_right hlt, dite_eq_right hlt, map_zero]

/-- `dyckPoly` is the coefficient-field extension of `dyckPolyRaw`. -/
private theorem dyckPoly_eq_map_dyckPolyRaw (K : Type*) [Field K] (d n : ℕ) :
    dyckPoly K d n = MvPolynomial.map
      (algebraMap (MvPolynomial (Fin d × Fin d) K)
        (FractionRing (MvPolynomial (Fin d × Fin d) K)))
      (dyckPolyRaw K d n) := by
  exact (map_dyckRec _ _ 0 (d - 1)).symm

/-- The interval `{k : Fin d | i ≤ k.val ∧ k.val ≤ j}` as a finset of `Fin d`. -/
private def finInterval (d i j : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun x : Fin d => i ≤ x.val ∧ x.val ≤ j)

/-- Every `dyckRec R y i j` (`i < j < d`) is set-multilinear on `finInterval d i j`. -/
private theorem isSetMultilinear_dyckRec {R : Type*} [Field R] (y : ℕ → ℕ → R)
    {d n : ℕ} (i j : ℕ) (hlt : i < j) (hj : j < d) :
    IsSetMultilinear (Prod.fst : Fin d × Fin n → Fin d) (finInterval d i j)
      (dyckRec R y (d := d) (n := n) i j) := by
  induction hlen : j - i using Nat.strong_induction_on generalizing i j with
  | ind k ih =>
    rw [dyckRec, dite_eq_left hlt]
    have hi : i < d := by omega
    by_cases h1 : j = i + 1
    · rw [dite_eq_left h1, dite_eq_left hi, dite_eq_left hj]
      have hset : ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin d)) = finInterval d i j := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, finInterval, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.ext_iff]
        omega
      rw [← hset]
      have hne : (⟨i, hi⟩ : Fin d) ≠ ⟨j, hj⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [← smul_eq_C_mul]
      exact (isSetMultilinear_blockInnerProd (K := R) (n := n) hne).smul _
    · rw [dite_eq_right h1]
      by_cases hev : Even (j - i)
      · rw [ite_eq_left hev]
        exact IsSetMultilinear.zero
      · rw [ite_eq_right hev]
        have hne2 : j - i ≠ 2 := fun h => hev ⟨1, by omega⟩
        refine IsSetMultilinear.add ?_ ?_
        · rw [dite_eq_left hi, dite_eq_left hj]
          have hne : (⟨i, hi⟩ : Fin d) ≠ ⟨j, hj⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hpair : IsSetMultilinear (Prod.fst : Fin d × Fin n → Fin d)
              ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin d))
              (C (y i j * y j i) * blockInnerProd R (n := n) ⟨i, hi⟩ ⟨j, hj⟩) := by
            rw [← smul_eq_C_mul]
            exact (isSetMultilinear_blockInnerProd (K := R) (n := n) hne).smul _
          have hsub : IsSetMultilinear (Prod.fst : Fin d × Fin n → Fin d)
              (finInterval d (i + 1) (j - 1)) (dyckRec R y (i + 1) (j - 1)) :=
            ih (j - 1 - (i + 1)) (by omega) (i + 1) (j - 1) (by omega) (by omega) rfl
          have hdisj : Disjoint ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin d))
              (finInterval d (i + 1) (j - 1)) := by
            rw [Finset.disjoint_left]
            intro x hx hx2
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx
            simp only [finInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
            omega
          have hunion : ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin d)) ∪ finInterval d (i + 1) (j - 1) =
              finInterval d i j := by
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, finInterval,
              Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
            omega
          have hmul := hpair.mul hsub hdisj
          rwa [hunion] at hmul
        · refine IsSetMultilinear.sum _ fun r _ => ?_
          have hr1 := (Finset.mem_Ioo.mp r.2).1
          have hr2 := (Finset.mem_Ioo.mp r.2).2
          have hL : IsSetMultilinear (Prod.fst : Fin d × Fin n → Fin d)
              (finInterval d i r.1) (dyckRec R y i r.1) :=
            ih (r.1 - i) (by omega) i r.1 hr1 (by omega) rfl
          have hR : IsSetMultilinear (Prod.fst : Fin d × Fin n → Fin d)
              (finInterval d (r.1 + 1) j) (dyckRec R y (r.1 + 1) j) := by
            by_cases hltR : r.1 + 1 < j
            · exact ih (j - (r.1 + 1)) (by omega) (r.1 + 1) j hltR hj rfl
            · rw [dyckRec, dite_eq_right hltR]
              exact IsSetMultilinear.zero
          have hdisj : Disjoint (finInterval d i r.1) (finInterval d (r.1 + 1) j) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [finInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
            omega
          have hunion : finInterval d i r.1 ∪ finInterval d (r.1 + 1) j = finInterval d i j := by
            ext x
            simp only [Finset.mem_union, finInterval, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hmul := hL.mul hR hdisj
          rwa [hunion] at hmul

/-- `dyckPoly K (2 * m) n` (`m ≥ 1`) is set-multilinear on `Finset.univ`. -/
public theorem isSetMultilinear_dyckPoly (K : Type*) [Field K] {m n : ℕ} (hm : 1 ≤ m) :
    IsSetMultilinear (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) Finset.univ
      (dyckPoly K (2 * m) n) := by
  have h := isSetMultilinear_dyckRec (d := 2 * m) (n := n)
    (fun i j => algebraMap (MvPolynomial (Fin (2 * m) × Fin (2 * m)) K)
      (FractionRing (MvPolynomial (Fin (2 * m) × Fin (2 * m)) K)) (dyckYVar K (2 * m) i j))
    0 (2 * m - 1) (by omega) (by omega)
  have huniv : finInterval (2 * m) 0 (2 * m - 1) = Finset.univ := by
    ext x
    have hx := x.isLt
    simp only [finInterval, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rwa [huniv] at h

/-- A balanced non-crossing perfect matching on `Fin (2 * m)` pairing `A` with `Aᶜ`. -/
private structure BalancedNonCrossingMatching (m : ℕ) (A : Finset (Fin (2 * m))) where
  toFun : Fin (2 * m) → Fin (2 * m)
  invol : ∀ x, toFun (toFun x) = x
  no_fix : ∀ x, toFun x ≠ x
  cross_A : ∀ x, x ∈ A ↔ toFun x ∉ A
  noncross : ∀ x y, x < toFun x → x < y → y < toFun x → x < toFun y ∧ toFun y < toFun x

/-- Every balanced subset `A ⊆ Fin (2 * m)` (`|A| = m`) admits a non-crossing perfect matching
pairing every element of `A` with an element of `Aᶜ`. -/
private theorem exists_balanced_noncrossing_matching :
    ∀ {m : ℕ} (A : Finset (Fin (2 * m))), A.card = m →
      Nonempty (BalancedNonCrossingMatching m A)
  | 0, _, _ =>
    ⟨{ toFun := fun x => x.elim0
       invol := fun x => x.elim0
       no_fix := fun x => x.elim0
       cross_A := fun x => x.elim0
       noncross := fun x => x.elim0 }⟩
  | m + 1, A, hA => by
    -- Find an adjacent pair `(t, t + 1)` with opposite membership in `A`.
    have hex_adj : ∃ t : Fin (2 * m + 1),
        (t.castSucc ∈ A ↔ t.succ ∉ A) := by
      by_contra hnone
      have hsame : ∀ i : Fin (2 * m + 2), i ∈ A ↔ (0 : Fin (2 * m + 2)) ∈ A := by
        intro ⟨k, hk⟩
        induction k with
        | zero => rfl
        | succ k ih =>
          have ht : ¬ ((⟨k, by omega⟩ : Fin (2 * m + 1)).castSucc ∈ A ↔
              (⟨k, by omega⟩ : Fin (2 * m + 1)).succ ∉ A) :=
            fun h => hnone ⟨⟨k, by omega⟩, h⟩
          have hcast : (⟨k, by omega⟩ : Fin (2 * m + 1)).castSucc =
              (⟨k, by omega⟩ : Fin (2 * m + 2)) := Fin.ext rfl
          have hsucc : (⟨k, by omega⟩ : Fin (2 * m + 1)).succ =
              (⟨k + 1, hk⟩ : Fin (2 * m + 2)) := Fin.ext rfl
          rw [hcast, hsucc] at ht
          have ht' : (⟨k, by omega⟩ : Fin (2 * m + 2)) ∈ A ↔
              (⟨k + 1, hk⟩ : Fin (2 * m + 2)) ∈ A := by
            by_cases h1 : (⟨k, by omega⟩ : Fin (2 * m + 2)) ∈ A <;>
              by_cases h2 : (⟨k + 1, hk⟩ : Fin (2 * m + 2)) ∈ A
            · exact ⟨fun _ => h2, fun _ => h1⟩
            · exact absurd ⟨fun _ => h2, fun _ => h1⟩ ht
            · exact absurd ⟨fun h => absurd h h1, fun h => absurd h2 h⟩ ht
            · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
          exact ht'.symm.trans (ih (by omega))
      by_cases h0 : (0 : Fin (2 * m + 2)) ∈ A
      · have hAu : A = Finset.univ := by ext x; simp [(hsame x).mpr h0]
        rw [hAu, Finset.card_univ, Fintype.card_fin] at hA; omega
      · have hAe : A = ∅ := by ext x; simp [mt (hsame x).mp h0]
        rw [hAe, Finset.card_empty] at hA; omega
    obtain ⟨t, ht⟩ := hex_adj
    -- Order-preserving embedding `emb : Fin (2 * m) → Fin (2 * m + 2)` skipping `t` and `t + 1`.
    let emb : Fin (2 * m) → Fin (2 * m + 2) := fun i =>
      if h : i.val < t.val then ⟨i.val, by omega⟩ else ⟨i.val + 2, by omega⟩
    have hemb_strict : StrictMono emb := by
      intro i j hij
      apply Fin.lt_def.mpr
      dsimp only [emb]
      split_ifs <;> simp <;> omega
    have hemb_ne_t : ∀ i, emb i ≠ t.castSucc := by
      intro i h
      have hv := congrArg Fin.val h
      dsimp only [emb] at hv
      split_ifs at hv <;> simp at hv <;> omega
    have hemb_ne_ts : ∀ i, emb i ≠ t.succ := by
      intro i h
      have hv := congrArg Fin.val h
      dsimp only [emb] at hv
      split_ifs at hv <;> simp at hv <;> omega
    have hemb_surj : ∀ x : Fin (2 * m + 2), x ≠ t.castSucc → x ≠ t.succ → ∃ i, emb i = x := by
      intro x hx1 hx2
      have h1 : x.val ≠ t.val := fun h => hx1 (Fin.ext (by simp [Fin.val_castSucc, h]))
      have h2 : x.val ≠ t.val + 1 := fun h => hx2 (Fin.ext (by simp [Fin.val_succ, h]))
      by_cases hlt : x.val < t.val
      · refine ⟨⟨x.val, by omega⟩, ?_⟩
        apply Fin.ext; dsimp only [emb]; rw [dite_eq_left hlt]
      · refine ⟨⟨x.val - 2, by omega⟩, ?_⟩
        apply Fin.ext; dsimp only [emb]; rw [dite_eq_right (by omega)]; simp; omega
    let A' : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => emb i ∈ A)
    have hA'_card : A'.card = m := by
      have himg : A'.image emb = (A.erase t.castSucc).erase t.succ := by
        ext x
        simp only [Finset.mem_image, A', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨hemb_ne_ts i, hemb_ne_t i, hi⟩
        · rintro ⟨hx2, hx1, hxA⟩
          obtain ⟨i, rfl⟩ := hemb_surj x hx1 hx2
          exact ⟨i, hxA, rfl⟩
      have hcard_img : (A'.image emb).card = A'.card :=
        Finset.card_image_of_injective A' hemb_strict.injective
      rw [← hcard_img, himg]
      by_cases htA : t.castSucc ∈ A
      · have htsA : t.succ ∉ A := ht.mp htA
        rw [Finset.erase_eq_of_notMem (by simp [htsA]), Finset.card_erase_of_mem htA, hA]
        omega
      · have htsA : t.succ ∈ A := by
          by_contra h; exact htA (ht.mpr h)
        rw [Finset.erase_eq_of_notMem htA, Finset.card_erase_of_mem htsA, hA]
        omega
    obtain ⟨M'⟩ := exists_balanced_noncrossing_matching A' hA'_card
    let f : Fin (2 * m + 2) → Fin (2 * m + 2) := fun x =>
      if h1 : x = t.castSucc then t.succ
      else if h2 : x = t.succ then t.castSucc
      else
        if hlt : x.val < t.val then emb (M'.toFun ⟨x.val, by omega⟩)
        else emb (M'.toFun ⟨x.val - 2, by
          have h1v : x.val ≠ t.val := fun h => h1 (Fin.ext (by simp [Fin.val_castSucc, h]))
          have h2v : x.val ≠ t.val + 1 := fun h => h2 (Fin.ext (by simp [Fin.val_succ, h]))
          omega⟩)
    have hf_emb : ∀ i : Fin (2 * m), f (emb i) = emb (M'.toFun i) := by
      intro i
      dsimp only [f]
      rw [dite_eq_right (hemb_ne_t i), dite_eq_right (hemb_ne_ts i)]
      by_cases hlt : i.val < t.val
      · have hv : (emb i).val < t.val := by dsimp only [emb]; rw [dite_eq_left hlt]; exact hlt
        rw [dite_eq_left hv]
        congr 2; apply Fin.ext; dsimp only [emb]; rw [dite_eq_left hlt]
      · have hv : ¬ (emb i).val < t.val := by
          dsimp only [emb]; rw [dite_eq_right hlt]; simp; omega
        rw [dite_eq_right hv]
        congr 2; apply Fin.ext; dsimp only [emb]; rw [dite_eq_right hlt]; simp
    have hf_t : f t.castSucc = t.succ := by simp [f]
    have hf_ts : f t.succ = t.castSucc := by
      have hne : t.succ ≠ t.castSucc := by intro h; have := congrArg Fin.val h; simp at this
      simp [f, hne]
    refine ⟨{
      toFun := f
      invol := fun x => by
        by_cases h1 : x = t.castSucc
        · rw [h1, hf_t, hf_ts]
        · by_cases h2 : x = t.succ
          · rw [h2, hf_ts, hf_t]
          · obtain ⟨i, rfl⟩ := hemb_surj x h1 h2
            rw [hf_emb, hf_emb, M'.invol]
      no_fix := fun x => by
        by_cases h1 : x = t.castSucc
        · rw [h1, hf_t]; intro h; have := congrArg Fin.val h; simp at this
        · by_cases h2 : x = t.succ
          · rw [h2, hf_ts]; intro h; have := congrArg Fin.val h; simp at this
          · obtain ⟨i, rfl⟩ := hemb_surj x h1 h2
            rw [hf_emb]
            exact fun h => M'.no_fix i (hemb_strict.injective h)
      cross_A := fun x => by
        by_cases h1 : x = t.castSucc
        · rw [h1, hf_t]; exact ht
        · by_cases h2 : x = t.succ
          · rw [h2, hf_ts]; exact ⟨fun h h' => (ht.mp h') h, fun h => by
              by_contra h'; exact h (ht.mpr h')⟩
          · obtain ⟨i, rfl⟩ := hemb_surj x h1 h2
            rw [hf_emb]
            have hmem : ∀ j : Fin (2 * m), j ∈ A' ↔ emb j ∈ A := by
              intro j; simp [A']
            rw [← hmem i, ← hmem (M'.toFun i)]
            exact M'.cross_A i
      noncross := fun x y hxf hxy hyf => by
        by_cases hx1 : x = t.castSucc
        · rw [hx1, hf_t] at hyf
          rw [hx1] at hxy
          have h1 : t.val < y.val := Fin.lt_def.mp hxy
          have h2 : y.val < t.val + 1 := Fin.lt_def.mp hyf
          omega
        · by_cases hx2 : x = t.succ
          · rw [hx2, hf_ts] at hxf
            have : t.val + 1 < t.val := Fin.lt_def.mp hxf
            omega
          · obtain ⟨i, rfl⟩ := hemb_surj x hx1 hx2
            rw [hf_emb] at hxf hyf ⊢
            have hlt_i : i < M'.toFun i := hemb_strict.lt_iff_lt.mp hxf
            by_cases hy1 : y = t.castSucc
            · rw [hy1, hf_t]
              rw [hy1] at hxy hyf
              have hne_ts : emb (M'.toFun i) ≠ t.succ := hemb_ne_ts (M'.toFun i)
              have hval1 : (emb i).val < t.val := Fin.lt_def.mp hxy
              have hval2 : t.val < (emb (M'.toFun i)).val := Fin.lt_def.mp hyf
              have hval3 : (emb (M'.toFun i)).val ≠ t.val + 1 :=
                fun h => hne_ts (Fin.ext (by simp [Fin.val_succ, h]))
              exact ⟨Fin.lt_def.mpr (by simp [Fin.val_succ]; omega),
                Fin.lt_def.mpr (by simp [Fin.val_succ]; omega)⟩
            · by_cases hy2 : y = t.succ
              · rw [hy2, hf_ts]
                rw [hy2] at hxy hyf
                have hne_t : emb i ≠ t.castSucc := hemb_ne_t i
                have hval1 : (emb i).val < t.val + 1 := Fin.lt_def.mp hxy
                have hval2 : t.val + 1 < (emb (M'.toFun i)).val := Fin.lt_def.mp hyf
                have hval3 : (emb i).val ≠ t.val :=
                  fun h => hne_t (Fin.ext (by simp [Fin.val_castSucc, h]))
                exact ⟨Fin.lt_def.mpr (by simp [Fin.val_castSucc]; omega),
                  Fin.lt_def.mpr (by simp [Fin.val_castSucc]; omega)⟩
              · obtain ⟨j, rfl⟩ := hemb_surj y hy1 hy2
                rw [hf_emb]
                have h1 : i < j := hemb_strict.lt_iff_lt.mp hxy
                have h2 : j < M'.toFun i := hemb_strict.lt_iff_lt.mp hyf
                obtain ⟨ha, hb⟩ := M'.noncross i j hlt_i h1 h2
                exact ⟨hemb_strict ha, hemb_strict hb⟩ }⟩

/-- Predicate: interval `[i, j]` is closed under matching `M`. -/
private def IsMClosed {m : ℕ} {A : Finset (Fin (2 * m))} (M : BalancedNonCrossingMatching m A)
    (i j : ℕ) : Prop :=
  ∀ x : Fin (2 * m), i ≤ x.val → x.val ≤ j → i ≤ (M.toFun x).val ∧ (M.toFun x).val ≤ j

/-- Product of `blockInnerProd` over all matched pairs `(x, M x)` with `x < M x` in `[i, j]`. -/
private noncomputable def matchProd (K : Type*) [CommSemiring K] {m n : ℕ}
    {A : Finset (Fin (2 * m))} (M : BalancedNonCrossingMatching m A) (i j : ℕ) :
    MvPolynomial (Fin (2 * m) × Fin n) K :=
  ∏ x ∈ Finset.univ.filter (fun x : Fin (2 * m) => i ≤ x.val ∧ x.val ≤ j ∧ x < M.toFun x),
    blockInnerProd K (n := n) x (M.toFun x)

/-- Any `M`-closed interval `[i, j]` (`i ≤ j < 2 * m`) has odd `j - i` (even cardinality). -/
private theorem odd_sub_of_isMClosed {m : ℕ} {A : Finset (Fin (2 * m))}
    (M : BalancedNonCrossingMatching m A) {i j : ℕ} (hle : i ≤ j) (hj : j < 2 * m)
    (hcl : IsMClosed M i j) : ¬ Even (j - i) := by
  classical
  let S : Finset (Fin (2 * m)) := finInterval (2 * m) i j
  let L : Finset (Fin (2 * m)) := S.filter (fun x => x < M.toFun x)
  let R : Finset (Fin (2 * m)) := S.filter (fun x => M.toFun x < x)
  have hpart : S = L ∪ R := by
    ext x
    simp only [Finset.mem_union, L, R, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x (M.toFun x) with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact absurd h.symm (M.no_fix x)
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [L, R, Finset.mem_filter] at hx1 hx2
    exact lt_asymm hx1.2 hx2.2
  have hLR : L.card = R.card := by
    refine Finset.card_bij (fun x _ => M.toFun x) ?_ ?_ ?_
    · intro x hx
      simp only [L, R, S, finInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hcl x hx.1.1 hx.1.2, by rw [M.invol]; exact hx.2⟩
    · intro x _ y _ hxy
      have := congrArg M.toFun hxy
      rwa [M.invol, M.invol] at this
    · intro y hy
      simp only [L, R, S, finInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨M.toFun y, ⟨hcl y hy.1.1 hy.1.2, ?_⟩, M.invol y⟩
      rw [M.invol]; exact hy.2
  have hScard : S.card = j - i + 1 := by
    have hbij : S.card = (Finset.Icc i j).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        simp only [S, finInterval, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hx ⊢
        exact hx
      · intro x _ y _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [S, finInterval, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
    rw [hbij, Nat.card_Icc]
    omega
  have heven_S : S.card = 2 * L.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    omega
  rintro ⟨t, ht⟩
  omega

/-- Indicator weight function `yMatch M a b = 1` iff `M a = b`. -/
private def yMatch (K : Type*) [Semiring K] {m : ℕ} {A : Finset (Fin (2 * m))}
    (M : BalancedNonCrossingMatching m A) (a b : ℕ) : K :=
  if ha : a < 2 * m then
    if hb : b < 2 * m then
      if M.toFun ⟨a, ha⟩ = ⟨b, hb⟩ then 1 else 0
    else 0
  else 0

/-- Specialization of `dyckRec` at `yMatch M`: vanishes on non-`M`-closed intervals and equals a
positive integer multiple of `matchProd K M i j` on every `M`-closed interval `[i, j]`. -/
private theorem dyckRec_yMatch_eq (K : Type*) [Field K] {m n : ℕ}
    {A : Finset (Fin (2 * m))} (M : BalancedNonCrossingMatching m A) :
    ∀ (i j : ℕ), i < j → j < 2 * m →
      (¬ IsMClosed M i j → dyckRec K (yMatch K M) (d := 2 * m) (n := n) i j = 0) ∧
      (IsMClosed M i j → ∃ c : ℕ, 1 ≤ c ∧
        dyckRec K (yMatch K M) (d := 2 * m) (n := n) i j = C (c : K) * matchProd K M i j) := by
  classical
  intro i j
  induction hlen : j - i using Nat.strong_induction_on generalizing i j with
  | ind len ih =>
    intro hlt hj
    have hi : i < 2 * m := by omega
    have hpair_eq : ∀ (a b : ℕ) (ha : a < 2 * m) (hb : b < 2 * m),
        yMatch K M a b * yMatch K M b a =
          if M.toFun ⟨a, ha⟩ = ⟨b, hb⟩ then (1 : K) else 0 := by
      intro a b ha hb
      simp only [yMatch, dite_eq_left ha, dite_eq_left hb]
      by_cases hab : M.toFun ⟨a, ha⟩ = ⟨b, hb⟩
      · have hba : M.toFun ⟨b, hb⟩ = ⟨a, ha⟩ := by rw [← hab, M.invol]
        rw [ite_eq_left hab, ite_eq_left hba, mul_one]
      · rw [ite_eq_right hab, zero_mul]
    rw [dyckRec, dite_eq_left hlt]
    by_cases h1 : j = i + 1
    · rw [dite_eq_left h1, dite_eq_left hi, dite_eq_left hj, hpair_eq i j hi hj]
      constructor
      · intro hnot
        have hne : M.toFun ⟨i, hi⟩ ≠ ⟨j, hj⟩ := by
          intro heq
          apply hnot
          intro x hx1 hx2
          by_cases hxi : x.val = i
          · have : x = ⟨i, hi⟩ := Fin.ext hxi
            rw [this, heq]; simp; omega
          · have hxj : x = ⟨j, hj⟩ := Fin.ext (by simp; omega)
            rw [hxj, ← heq, M.invol]; simp; omega
        rw [ite_eq_right hne, map_zero, zero_mul]
      · intro hcl
        have heq : M.toFun ⟨i, hi⟩ = ⟨j, hj⟩ := by
          obtain ⟨hlo, hhi⟩ := hcl ⟨i, hi⟩ le_rfl (by simp; omega)
          have hne : M.toFun ⟨i, hi⟩ ≠ ⟨i, hi⟩ := M.no_fix ⟨i, hi⟩
          apply Fin.ext
          have hne_val : (M.toFun ⟨i, hi⟩).val ≠ i := fun h => hne (Fin.ext h)
          simp; omega
        rw [ite_eq_left heq]
        refine ⟨1, le_rfl, ?_⟩
        rw [Nat.cast_one]
        congr 1
        unfold matchProd
        have hsing : Finset.univ.filter (fun x : Fin (2 * m) =>
            i ≤ x.val ∧ x.val ≤ j ∧ x < M.toFun x) = {⟨i, hi⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hx1, hx2, hxlt⟩
            by_cases hxi : x.val = i
            · exact Fin.ext hxi
            · have hxj : x = ⟨j, hj⟩ := Fin.ext (by simp; omega)
              rw [hxj, ← heq, M.invol] at hxlt
              have hji : j < i := by
                have := Fin.lt_def.mp hxlt
                rw [heq] at this
                exact this
              omega
          · rintro rfl
            refine ⟨le_rfl, by simp; omega, ?_⟩
            rw [heq]; exact Fin.lt_def.mpr hlt
        rw [hsing, Finset.prod_singleton, heq]
    · rw [dite_eq_right h1]
      by_cases hev : Even (j - i)
      · rw [ite_eq_left hev]
        exact ⟨fun _ => rfl, fun hcl => absurd hev (odd_sub_of_isMClosed M (by omega) hj hcl)⟩
      · rw [ite_eq_right hev, dite_eq_left hi, dite_eq_left hj, hpair_eq i j hi hj]
        -- Helper: split `matchProd` across `M`-closed `[i, r]` and `[r+1, j]`.
        have hprod_split : ∀ r : ℕ, i < r → r < j → IsMClosed M i r → IsMClosed M (r + 1) j →
            matchProd K (n := n) M i r * matchProd K (n := n) M (r + 1) j =
              matchProd K (n := n) M i j := by
          intro r hr1 hr2 _ _
          unfold matchProd
          rw [← Finset.prod_union]
          · congr 1; ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
            omega
        have hne2 : j - i ≠ 2 := fun h => hev ⟨1, by omega⟩
        -- Helper: unwrap outer pair `(i, j)` when `M i = j`.
        have hprod_outer : M.toFun ⟨i, hi⟩ = ⟨j, hj⟩ →
            blockInnerProd K (n := n) ⟨i, hi⟩ ⟨j, hj⟩ * matchProd K M (i + 1) (j - 1) =
              matchProd K M i j := by
          intro hij
          unfold matchProd
          have hmem : (⟨i, hi⟩ : Fin (2 * m)) ∉ Finset.univ.filter (fun x : Fin (2 * m) =>
              i + 1 ≤ x.val ∧ x.val ≤ j - 1 ∧ x < M.toFun x) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← hij, ← Finset.prod_insert (f := fun x => blockInnerProd K (n := n) x (M.toFun x))
            hmem]
          congr 1; ext x
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · refine ⟨le_rfl, by simp; omega, ?_⟩
              rw [hij]; exact Fin.lt_def.mpr hlt
            · exact ⟨by omega, by omega, h3⟩
          · rintro ⟨hx1, hx2, hx3⟩
            by_cases hxi : x.val = i
            · exact Or.inl (Fin.ext hxi)
            · by_cases hxj : x.val = j
              · exfalso
                have hxje : x = ⟨j, hj⟩ := Fin.ext hxj
                rw [hxje, ← hij, M.invol] at hx3
                have hji : j < i := by
                  have := Fin.lt_def.mp hx3
                  rw [hij] at this
                  exact this
                omega
              · exact Or.inr ⟨by omega, by omega, hx3⟩
        constructor
        · intro hnot
          -- First term is 0.
          have hterm1 : (if M.toFun ⟨i, hi⟩ = ⟨j, hj⟩ then C (1 : K) else C 0) *
              blockInnerProd K (n := n) ⟨i, hi⟩ ⟨j, hj⟩ *
              dyckRec K (yMatch K M) (i + 1) (j - 1) = 0 := by
            by_cases hij : M.toFun ⟨i, hi⟩ = ⟨j, hj⟩
            · have hsub_not : ¬ IsMClosed M (i + 1) (j - 1) := by
                intro hcl_sub
                apply hnot
                intro x hx1 hx2
                by_cases hxi : x.val = i
                · rw [show x = ⟨i, hi⟩ from Fin.ext hxi, hij]; simp; omega
                · by_cases hxj : x.val = j
                  · rw [show x = ⟨j, hj⟩ from Fin.ext hxj, ← hij, M.invol]; simp; omega
                  · obtain ⟨a, b⟩ := hcl_sub x (by omega) (by omega)
                    omega
              have h0 := (ih (j - 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
                (by omega) (by omega)).1 hsub_not
              rw [h0, mul_zero]
            · rw [ite_eq_right hij, map_zero, zero_mul, zero_mul]
          have hterm1' : C (if M.toFun ⟨i, hi⟩ = ⟨j, hj⟩ then (1 : K) else 0) *
              blockInnerProd K (n := n) ⟨i, hi⟩ ⟨j, hj⟩ *
              dyckRec K (yMatch K M) (i + 1) (j - 1) = 0 := by
            by_cases hij : M.toFun ⟨i, hi⟩ = ⟨j, hj⟩
            · simpa [hij] using hterm1
            · rw [ite_eq_right hij, map_zero, zero_mul, zero_mul]
          rw [hterm1', zero_add]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hr1 := (Finset.mem_Ioo.mp r.2).1
          have hr2 := (Finset.mem_Ioo.mp r.2).2
          by_cases hclL : IsMClosed M i r.1
          · have hnotR : ¬ IsMClosed M (r.1 + 1) j := by
              intro hclR
              apply hnot
              intro x hx1 hx2
              by_cases hxr : x.val ≤ r.1
              · obtain ⟨a, b⟩ := hclL x hx1 hxr; omega
              · obtain ⟨a, b⟩ := hclR x (by omega) hx2; omega
            by_cases hltR : r.1 + 1 < j
            · have h0 := (ih (j - (r.1 + 1)) (by omega) (r.1 + 1) j rfl hltR hj).1 hnotR
              rw [h0, mul_zero]
            · have h0R : dyckRec K (yMatch K M) (d := 2 * m) (n := n) (r.1 + 1) j = 0 := by
                rw [dyckRec, dite_eq_right hltR]
              rw [h0R, mul_zero]
          · have h0 := (ih (r.1 - i) (by omega) i r.1 rfl hr1 (by omega)).1 hclL
            rw [h0, zero_mul]
        · intro hcl
          -- First term is `C (c₀ : K) * matchProd K M i j` for some `c₀ : ℕ`.
          have hterm1_ex : ∃ c₀ : ℕ,
              (M.toFun ⟨i, hi⟩ = ⟨j, hj⟩ → 1 ≤ c₀) ∧
              C (if M.toFun ⟨i, hi⟩ = ⟨j, hj⟩ then (1 : K) else 0) *
                blockInnerProd K (n := n) ⟨i, hi⟩ ⟨j, hj⟩ *
                dyckRec K (yMatch K M) (i + 1) (j - 1) =
              C (c₀ : K) * matchProd K M i j := by
            by_cases hij : M.toFun ⟨i, hi⟩ = ⟨j, hj⟩
            · have hcl_sub : IsMClosed M (i + 1) (j - 1) := by
                intro x hx1 hx2
                obtain ⟨a, b⟩ := hcl x (by omega) (by omega)
                have hne_i : M.toFun x ≠ ⟨i, hi⟩ := by
                  intro h
                  have h1 := congrArg M.toFun h
                  rw [M.invol, hij] at h1
                  have := congrArg Fin.val h1; simp at this; omega
                have hne_j : M.toFun x ≠ ⟨j, hj⟩ := by
                  intro h
                  have h1 := congrArg M.toFun h
                  rw [M.invol, ← hij, M.invol] at h1
                  have := congrArg Fin.val h1; simp at this; omega
                have ha : (M.toFun x).val ≠ i := fun h => hne_i (Fin.ext h)
                have hb : (M.toFun x).val ≠ j := fun h => hne_j (Fin.ext h)
                omega
              obtain ⟨c₀, hc₀, heq₀⟩ := (ih (j - 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
                (by omega) (by omega)).2 hcl_sub
              refine ⟨c₀, fun _ => hc₀, ?_⟩
              rw [ite_eq_left hij, map_one, one_mul, heq₀]
              rw [← mul_assoc, mul_comm (blockInnerProd K ⟨i, hi⟩ ⟨j, hj⟩) (C (c₀ : K)),
                mul_assoc, hprod_outer hij]
            · exact ⟨0, fun h => absurd h hij, by rw [ite_eq_right hij]; simp⟩
          obtain ⟨c₀, hc₀_pos, hterm1_eq⟩ := hterm1_ex
          -- Each split term `r ∈ Ioo i j` is `C (c_r : K) * matchProd K M i j`.
          have hsplit_ex : ∀ r : {x // x ∈ Finset.Ioo i j}, ∃ cr : ℕ,
              (IsMClosed M i r.1 ∧ IsMClosed M (r.1 + 1) j → 1 ≤ cr) ∧
              dyckRec K (yMatch K M) (d := 2 * m) (n := n) i r.1 *
                dyckRec K (yMatch K M) (d := 2 * m) (n := n) (r.1 + 1) j =
                C (cr : K) * matchProd K (n := n) M i j := by
            intro r
            have hr1 := (Finset.mem_Ioo.mp r.2).1
            have hr2 := (Finset.mem_Ioo.mp r.2).2
            by_cases hclL : IsMClosed M i r.1
            · by_cases hclR : IsMClosed M (r.1 + 1) j
              · have hltR : r.1 + 1 < j := by
                  by_contra hge
                  have hne := odd_sub_of_isMClosed M (by omega) hj hclR
                  exact hne ⟨0, by omega⟩
                obtain ⟨cL, hcL, hL⟩ :=
                  (ih (r.1 - i) (by omega) i r.1 rfl hr1 (by omega)).2 hclL
                obtain ⟨cR, hcR, hR⟩ :=
                  (ih (j - (r.1 + 1)) (by omega) (r.1 + 1) j rfl hltR hj).2 hclR
                refine ⟨cL * cR, fun _ => Nat.mul_pos hcL hcR, ?_⟩
                rw [hL, hR, Nat.cast_mul, map_mul]
                calc (C (cL : K) * matchProd K M i r.1) * (C (cR : K) * matchProd K M (r.1 + 1) j)
                    = (C (cL : K) * C (cR : K)) *
                        (matchProd K M i r.1 * matchProd K M (r.1 + 1) j) := by ring
                  _ = C (cL : K) * C (cR : K) * matchProd K M i j := by
                        rw [hprod_split r.1 hr1 hr2 hclL hclR]
              · refine ⟨0, fun h => absurd h.2 hclR, ?_⟩
                by_cases hltR : r.1 + 1 < j
                · rw [(ih (j - (r.1 + 1)) (by omega) (r.1 + 1) j rfl hltR hj).1 hclR]; simp
                · have h0R : dyckRec K (yMatch K M) (d := 2 * m) (n := n) (r.1 + 1) j = 0 := by
                    rw [dyckRec, dite_eq_right hltR]
                  rw [h0R]; simp
            · refine ⟨0, fun h => absurd h.1 hclL, ?_⟩
              rw [(ih (r.1 - i) (by omega) i r.1 rfl hr1 (by omega)).1 hclL]; simp
          choose cr hcr_pos hcr_eq using hsplit_ex
          refine ⟨c₀ + ∑ r ∈ (Finset.Ioo i j).attach, cr r, ?_, ?_⟩
          · by_cases hij : M.toFun ⟨i, hi⟩ = ⟨j, hj⟩
            · have := hc₀_pos hij; omega
            · -- Let `r₀ = (M i).val`; then `i < r₀ < j` and `[i, r₀]`, `[r₀+1, j]` are `M`-closed.
              set r₀ : ℕ := (M.toFun ⟨i, hi⟩).val
              have hr₀_bounds := hcl ⟨i, hi⟩ le_rfl (by simp; omega)
              have hr₀_ne_i : r₀ ≠ i := fun h => M.no_fix ⟨i, hi⟩ (Fin.ext h)
              have hr₀_ne_j : r₀ ≠ j := fun h => hij (Fin.ext h)
              have hr₀_mem : r₀ ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
              have hclL : IsMClosed M i r₀ := by
                intro x hx1 hx2
                by_cases hxi : x.val = i
                · rw [show x = ⟨i, hi⟩ from Fin.ext hxi]; omega
                · by_cases hxr : x.val = r₀
                  · have hxe : x = M.toFun ⟨i, hi⟩ := Fin.ext hxr
                    rw [hxe, M.invol]; simp; omega
                  · have hlt1 : (⟨i, hi⟩ : Fin (2 * m)) < M.toFun ⟨i, hi⟩ :=
                      Fin.lt_def.mpr (by simp; omega)
                    have hlt2 : (⟨i, hi⟩ : Fin (2 * m)) < x :=
                      Fin.lt_def.mpr (by simp; omega)
                    have hlt3 : x < M.toFun ⟨i, hi⟩ :=
                      Fin.lt_def.mpr (by omega)
                    obtain ⟨ha, hb⟩ := M.noncross ⟨i, hi⟩ x hlt1 hlt2 hlt3
                    exact ⟨Nat.le_of_lt (Fin.lt_def.mp ha), Nat.le_of_lt (Fin.lt_def.mp hb)⟩
              have hclR : IsMClosed M (r₀ + 1) j := by
                intro x hx1 hx2
                obtain ⟨a, b⟩ := hcl x (by omega) hx2
                have hgt : r₀ < (M.toFun x).val := by
                  by_contra hle
                  have hcl_mx := hclL (M.toFun x) a (by omega)
                  rw [M.invol] at hcl_mx
                  omega
                omega
              have h1_le := hcr_pos ⟨r₀, hr₀_mem⟩ ⟨hclL, hclR⟩
              have hle_sum : cr ⟨r₀, hr₀_mem⟩ ≤ ∑ r ∈ (Finset.Ioo i j).attach, cr r :=
                Finset.single_le_sum (f := cr) (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ _)
              omega
          · rw [hterm1_eq, Finset.sum_congr rfl fun r _ => hcr_eq r, ← Finset.sum_mul,
              ← add_mul, Nat.cast_add, map_add, Nat.cast_sum, map_sum]

/-- Relative rank of `matchProd K M 0 (2 * m - 1)` across `(A, Aᶜ)` equals `1`. -/
private theorem relRank_matchProd_eq_one (K : Type*) [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin (2 * m))} (M : BalancedNonCrossingMatching m A) :
    relRank (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
      (matchProd K (n := n) M 0 (2 * m - 1)) = 1 := by
  classical
  let L : Finset (Fin (2 * m)) := Finset.univ.filter (fun x : Fin (2 * m) => x < M.toFun x)
  have hfilter : Finset.univ.filter (fun x : Fin (2 * m) =>
      0 ≤ x.val ∧ x.val ≤ 2 * m - 1 ∧ x < M.toFun x) = L := by
    ext x
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
    have hx := x.isLt
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  rw [matchProd, hfilter]
  let S : Fin (2 * m) → Finset (Fin (2 * m)) := fun x => ({x, M.toFun x} : Finset (Fin (2 * m)))
  have hdisj : Set.PairwiseDisjoint (L : Set (Fin (2 * m))) S := by
    intro x hx y hy hxy
    simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    change Disjoint (S x) (S y)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzx hzy
    rcases hzx with rfl | rfl <;> rcases hzy with h | h
    · exact hxy h
    · rw [h, M.invol] at hx; exact lt_asymm hx hy
    · rw [← h, M.invol] at hy; exact lt_asymm hx hy
    · have := congrArg M.toFun h; rw [M.invol, M.invol] at this; exact hxy this
  have hbi : L.biUnion S = Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, L, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, iff_true]
    rcases lt_trichotomy z (M.toFun z) with h | h | h
    · exact ⟨z, h, Or.inl rfl⟩
    · exact absurd h.symm (M.no_fix z)
    · exact ⟨M.toFun z, by rw [M.invol]; exact h, Or.inr (M.invol z).symm⟩
  have hsm : ∀ x ∈ L, IsSetMultilinear (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) (S x)
      (blockInnerProd K (n := n) x (M.toFun x)) := fun x _ =>
    isSetMultilinear_blockInnerProd (K := K) (M.no_fix x).symm
  have hprod := relRank_prod (blk := (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)))
    (A := A) (B := Aᶜ) L hdisj hsm
    (by rw [hbi]; exact Finset.subset_univ _)
    (by rw [hbi]; exact Finset.subset_univ _)
  rw [hprod]
  refine Finset.prod_eq_one fun x _ => ?_
  by_cases hxA : x ∈ A
  · have hmx : M.toFun x ∉ A := (M.cross_A x).mp hxA
    have h1 : A ∩ S x = {x} := by
      ext z; simp only [Finset.mem_inter, S, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, rfl | rfl⟩
        · rfl
        · exact absurd hzA hmx
      · rintro rfl; exact ⟨hxA, Or.inl rfl⟩
    have h2 : Aᶜ ∩ S x = {M.toFun x} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_compl, S, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, rfl | rfl⟩
        · exact absurd hxA hzA
        · rfl
      · rintro rfl; exact ⟨hmx, Or.inr rfl⟩
    rw [h1, h2]
    exact relRank_blockInnerProd_eq_one hn (M.no_fix x).symm
  · have hmx : M.toFun x ∈ A := by
      by_contra h; exact hxA ((M.cross_A x).mpr h)
    have h1 : A ∩ S x = {M.toFun x} := by
      ext z; simp only [Finset.mem_inter, S, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, rfl | rfl⟩
        · exact absurd hzA hxA
        · rfl
      · rintro rfl; exact ⟨hmx, Or.inr rfl⟩
    have h2 : Aᶜ ∩ S x = {x} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_compl, S, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, rfl | rfl⟩
        · rfl
        · exact absurd hmx hzA
      · rintro rfl; exact ⟨hxA, Or.inl rfl⟩
    rw [h1, h2]
    rw [blockInnerProd_comm K x (M.toFun x)]
    exact relRank_blockInnerProd_eq_one hn (M.no_fix x)

/-- Fiber cardinality for the product index type `Fin (2 * m) × Fin n`. -/
private theorem card_dyck_fiber (m n : ℕ) (i : Fin (2 * m)) :
    Fintype.card {x : Fin (2 * m) × Fin n // x.1 = i} = n := by
  let e : {x : Fin (2 * m) × Fin n // x.1 = i} ≃ Fin n :=
    { toFun := fun x => x.1.2
      invFun := fun l => ⟨(i, l), rfl⟩
      left_inv := fun ⟨⟨j, l⟩, hj⟩ => by dsimp at hj; subst hj; rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin n)

/-- Exact rank of `relMatrix` for `dyckPoly` over `K(Y)` (`CharZero K`) at every balanced
bipartition `(A, Aᶜ)`. -/
public theorem rank_relMatrix_dyckPoly (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Finset (Fin (2 * m))) (hA : A.card = m) :
    (relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
      (dyckPoly K (2 * m) n)).rank = n ^ m := by
  classical
  have hAc : Aᶜ.card = m := by
    have := Finset.card_compl A; rw [Fintype.card_fin, hA] at this; omega
  have hblk := card_dyck_fiber m n
  have hcardA : Fintype.card (BlockChoice (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A) =
      n ^ m := by rw [card_blockChoice_uniform hblk, hA]
  have hcardAc : Fintype.card (BlockChoice (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) Aᶜ) =
      n ^ m := by rw [card_blockChoice_uniform hblk, hAc]
  let e : BlockChoice (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A ≃
      BlockChoice (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) Aᶜ :=
    Fintype.equivOfCardEq (hcardA.trans hcardAc.symm)
  obtain ⟨M⟩ := exists_balanced_noncrossing_matching A hA
  let R₀ := MvPolynomial (Fin (2 * m) × Fin (2 * m)) K
  let Frac := FractionRing R₀
  let σ : Fin (2 * m) × Fin (2 * m) → K := fun p => if M.toFun p.1 = p.2 then 1 else 0
  let ev : R₀ →+* K := MvPolynomial.eval σ
  have hev_y : ∀ a b, ev (dyckYVar K (2 * m) a b) = yMatch K M a b := by
    intro a b
    by_cases ha : a < 2 * m
    · by_cases hb : b < 2 * m
      · dsimp only [dyckYVar, yMatch, ev]
        rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left ha, dite_eq_left hb, MvPolynomial.eval_X]
      · dsimp only [dyckYVar, yMatch, ev]
        rw [dite_eq_left ha, dite_eq_right hb, dite_eq_left ha, dite_eq_right hb, map_zero]
    · dsimp only [dyckYVar, yMatch, ev]
      rw [dite_eq_right ha, dite_eq_right ha, map_zero]
  -- Specialized matrix over `K` has full rank `n ^ m`.
  have hcl_all : IsMClosed M 0 (2 * m - 1) := by
    intro x _ _; exact ⟨Nat.zero_le _, by have := (M.toFun x).isLt; omega⟩
  obtain ⟨c, hc_pos, hdyck_eval⟩ :=
    (dyckRec_yMatch_eq K (n := n) M 0 (2 * m - 1) (by omega) (by omega)).2 hcl_all
  have hmap_eval : MvPolynomial.map ev (dyckPolyRaw K (2 * m) n) =
      C (c : K) * matchProd K (n := n) M 0 (2 * m - 1) := by
    rw [dyckPolyRaw, map_dyckRec, ← hdyck_eval]
    congr 1; funext a b; exact hev_y a b
  have hc_ne : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrank_match : (relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
      (matchProd K (n := n) M 0 (2 * m - 1))).rank = n ^ m := by
    have hrel := relRank_matchProd_eq_one K hn M
    rw [relRank, hcardA, hcardAc] at hrel
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : ((n ^ m * n ^ m : ℕ) : ℝ) = ((n : ℝ) ^ m) ^ 2 := by push_cast; ring
    rw [hsq, Real.sqrt_sq (by positivity), div_eq_one_iff_eq (by positivity)] at hrel
    exact_mod_cast hrel
  have hmat_scale : relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
      (MvPolynomial.map ev (dyckPolyRaw K (2 * m) n)) =
      (c : K) • relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
        (matchProd K (n := n) M 0 (2 * m - 1)) := by
    ext r c'
    rw [hmap_eval, relMatrix_apply, Matrix.smul_apply, relMatrix_apply, coeff_C_mul, smul_eq_mul]
  have hrank_eval : (relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
      (MvPolynomial.map ev (dyckPolyRaw K (2 * m) n))).rank = n ^ m := by
    rw [hmat_scale, rank_smul_ne_zero _ hc_ne, hrank_match]
  -- Square matrix over `R₀`, `K`, and `Frac`.
  let Mraw := (relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
    (dyckPolyRaw K (2 * m) n)).submatrix id e
  let Meval := (relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
    (MvPolynomial.map ev (dyckPolyRaw K (2 * m) n))).submatrix id e
  let Mfrac := (relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
    (dyckPoly K (2 * m) n)).submatrix id e
  have hMeval_eq : Meval = ev.mapMatrix Mraw := by
    ext r c'; simp [Meval, Mraw, map_relMatrix_entry]
  have hMfrac_eq : Mfrac = (algebraMap R₀ Frac).mapMatrix Mraw := by
    ext r c'
    change (relMatrix Prod.fst A Aᶜ (dyckPoly K (2 * m) n)) r (e c') =
      algebraMap R₀ Frac ((relMatrix Prod.fst A Aᶜ (dyckPolyRaw K (2 * m) n)) r (e c'))
    rw [dyckPoly_eq_map_dyckPolyRaw, map_relMatrix_entry]
    rfl
  have hMeval_rank : Meval.rank =
      Fintype.card (BlockChoice (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A) := by
    rw [show Meval = (relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ
        (MvPolynomial.map ev (dyckPolyRaw K (2 * m) n))).submatrix (Equiv.refl _) e from rfl,
      rank_submatrix_equiv, hrank_eval, hcardA]
  have hdet_eval : Meval.det ≠ 0 := square_det_ne_zero_of_rank_eq_card Meval hMeval_rank
  have hdet_raw : Mraw.det ≠ 0 := by
    intro h0
    apply hdet_eval
    rw [hMeval_eq, ← RingHom.map_det, h0, map_zero]
  have hdet_frac : Mfrac.det ≠ 0 := by
    rw [hMfrac_eq, ← RingHom.map_det]
    intro h0
    exact hdet_raw (IsFractionRing.injective R₀ Frac (by rwa [map_zero]))
  have hMfrac_rank : Mfrac.rank =
      Fintype.card (BlockChoice (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A) :=
    square_rank_eq_card_of_det_ne_zero Mfrac hdet_frac
  rw [← hcardA, ← hMfrac_rank]
  exact (rank_submatrix_equiv
    (relMatrix (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ (dyckPoly K (2 * m) n))
    (Equiv.refl _) e).symm

/-- **Fact 19 (Relative rank = 1)**: over any characteristic-zero field `K`, for every balanced
bipartition `(A, Aᶜ)`, `relRank Prod.fst A Aᶜ (dyckPoly K (2 * m) n) = 1`. -/
public theorem relRank_dyckPoly_eq_one (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Finset (Fin (2 * m))) (hA : A.card = m) :
    relRank (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) A Aᶜ (dyckPoly K (2 * m) n) = 1 := by
  have hblk := card_dyck_fiber m n
  have hAc : Aᶜ.card = m := by
    have := Finset.card_compl A; rw [Fintype.card_fin, hA] at this; omega
  rw [relRank, rank_relMatrix_dyckPoly K hm hn A hA, card_blockChoice_uniform hblk,
    card_blockChoice_uniform hblk, hA, hAc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ((n ^ m * n ^ m : ℕ) : ℝ) = ((n : ℝ) ^ m) ^ 2 := by push_cast; ring
  rw [hsq, Real.sqrt_sq (by positivity), Nat.cast_pow, div_self (by positivity)]

/-- **Fact 19**: over any characteristic-zero field `K`, the Dyck polynomial `F_{n, 2m}` viewed
over `K(Y)` is full-rank (Definition 9) for every word-weight scale `k ≥ 1`. -/
public theorem isFullRank_dyckPoly (K : Type*) [Field K] [CharZero K] {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IsFullRank (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) k (dyckPoly K (2 * m) n) := by
  intro w hw
  rw [mem_balancedUniformWords hk] at hw
  have hcard : (wordPos w).card = m := by
    have := ((isBalancedWord_iff_even_and_card_pos hk hw.1).mp hw.2).2
    omega
  have hneg : wordNeg w = (wordPos w)ᶜ := (compl_wordPos (w := w)).symm
  rw [relrk_eq_relRank, hneg]
  exact relRank_dyckPoly_eq_one K hm hn (wordPos w) hcard

/-- **Appendix B.2 consequence of Theorem 14 + Fact 19**: every midpoint decomposition of the Dyck
polynomial `F_{n, 2m}` over `K(Y)` has width at least `n ^ m`. -/
public theorem dyckPoly_midpoint_width_ge (K : Type*) [Field K] [CharZero K] {m n w : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hdec : HasSDecomposition (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m))
      (midpointSet (2 * m)) (dyckPoly K (2 * m) n) w) :
    n ^ m ≤ w := by
  have hmid : (midpointSet (2 * m)).card = m := by rw [card_midpointSet]; omega
  have hblk := card_dyck_fiber m n
  have hbar := strong_barrier_uniform hn hblk ⟨m, by omega⟩ (S := midpointSet (2 * m))
    (fun A hA => relRank_dyckPoly_eq_one K hm hn A (by omega)) hdec
  have hmin : min (midpointSet (2 * m)).card (2 * m - (midpointSet (2 * m)).card) = m := by omega
  rwa [hmin] at hbar

/-- Exact minimum midpoint-decomposition width of the Dyck polynomial `F_{n, 2m}` over `K(Y)`
equals `n ^ m`. -/
public theorem dyckPoly_minSDecompWidth_midpoint (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    minSDecompWidth (Prod.fst : Fin (2 * m) × Fin n → Fin (2 * m)) (midpointSet (2 * m))
      (dyckPoly K (2 * m) n) = n ^ m := by
  rw [minSDecompWidth_eq_rank_relMatrix (midpointSet (2 * m)) (isSetMultilinear_dyckPoly K hm)]
  have hmid : (midpointSet (2 * m)).card = m := by rw [card_midpointSet]; omega
  exact rank_relMatrix_dyckPoly K hm hn (midpointSet (2 * m)) hmid

end DyckPolynomial

end Papers.lipics_mfcs_2026_69
