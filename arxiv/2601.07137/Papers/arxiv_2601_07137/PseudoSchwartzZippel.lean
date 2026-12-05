module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Kopparty, "Recovering polynomials over finite fields from noisy character values",
arXiv:2601.07137 (v1), https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Algebra.Polynomial.HasseWronskian
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Papers.arxiv_2601_07137.Pseudopolynomials
public import TauCeti.RingTheory.Polynomial.HasseWronskian

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Section 5.3: Pseudo-Schwartz-Zippel Lemma and Multiplicity-Code Distance

Formalizes the prime-field Hasse-Wronskian linear independence criterion, the Hasse derivative
expansion of matrix determinants, the pseudo-Schwartz-Zippel bound on high-multiplicity roots of
pseudopolynomials, and the minimum distance bound for the associated
pseudopolynomial multiplicity code (`Section 5.3`, lines 1655–1684 & 1964–2044) of Swastik
Kopparty, *Recovering polynomials over finite fields from noisy character values*
(`arXiv:2601.07137v1`).

## Main declarations

* **Prime-field Hasse-Wronskian criterion**:
  - `Papers.arxiv_2601_07137.hasseWronskian_ne_zero_of_injective_natDegree_of_lt_card`
  - `Papers.arxiv_2601_07137.hasseWronskian_ne_zero_of_linearIndependent_of_natDegree_lt_card`
  - `Papers.arxiv_2601_07137.linearIndependent_iff_hasseWronskian_ne_zero_of_natDegree_lt_card`
* **Hasse derivatives of products and determinants**:
  - `Papers.arxiv_2601_07137.hasseDeriv_prod`
  - `Papers.arxiv_2601_07137.hasseDeriv_prod_fin`
  - `Papers.arxiv_2601_07137.hasseDeriv_det`
  - `Papers.arxiv_2601_07137.le_rootMultiplicity_hasseWronskian_of_mulVec_eq_zero`
* **Pseudo-Schwartz-Zippel lemma**:
  - `Papers.arxiv_2601_07137.mult_ge_card_le_pdeg`
  - `Papers.arxiv_2601_07137.mult_ge_card_le_pdeg_succ`
  - `Papers.arxiv_2601_07137.mult_ge_card_mul_le_natDegree`
  - `Papers.arxiv_2601_07137.mult_ge_card_le_wronskian_bound`
  - `Papers.arxiv_2601_07137.mult_ge_card_le_min`
* **Multiplicity code (`Section 5.3`, lines 1674–1682)**:
  - `Papers.arxiv_2601_07137.pseudopolyMultEval`
  - `Papers.arxiv_2601_07137.pseudopolyMultEval_def`,
    `Papers.arxiv_2601_07137.pseudopolyMultEval_apply`,
    `Papers.arxiv_2601_07137.pseudopolyMultEval_sub`
  - `Papers.arxiv_2601_07137.hammingDist_pseudopolyMultEval_ge`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 5.3,  (lines 1655–1665 & 1964–2044):
  `mult_ge_card_le_pdeg_succ`, `mult_ge_card_le_wronskian_bound`, `mult_ge_card_le_min`.
* Section 5.3 (lines 1674–1682): `pseudopolyMultEval`, `hammingDist_pseudopolyMultEval_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset Matrix

/-! ### Prime-field Hasse-Wronskian criterion -/

section PrimeHasseWronskian

private lemma ringChar_eq_card_of_prime {K : Type*} [Field K] [Fintype K]
    (hp : (Fintype.card K).Prime) : ringChar K = Fintype.card K := by
  set p := ringChar K
  have hp' : p.Prime := CharP.char_is_prime K p
  obtain ⟨s, -, hcard⟩ := FiniteField.card K p
  have hdvd : p ∣ Fintype.card K := by
    rw [hcard]
    exact dvd_pow_self p s.ne_zero
  exact ((hp.dvd_iff_eq hp'.ne_one).mp hdvd).symm

private lemma charP_card_of_prime {K : Type*} [Field K] [Fintype K]
    (hp : (Fintype.card K).Prime) : CharP K (Fintype.card K) := by
  rw [← ringChar_eq_card_of_prime hp]
  infer_instance

/-- Over a finite field `K` of prime cardinality, a family of nonzero polynomials with pairwise
distinct degrees strictly less than `Fintype.card K` has nonzero Hasse Wronskian. -/
theorem hasseWronskian_ne_zero_of_injective_natDegree_of_lt_card
    {K : Type*} [Field K] [Fintype K] (hp : (Fintype.card K).Prime)
    {m : ℕ} {g : Fin m → K[X]} (hg : ∀ l, g l ≠ 0)
    (hinj : Function.Injective fun l ↦ (g l).natDegree)
    (hdeg : ∀ l, (g l).natDegree < Fintype.card K) :
    hasseWronskian g ≠ 0 := by
  have hchar : CharP K (Fintype.card K) := charP_card_of_prime hp
  have hinj_cast : Function.Injective fun l : Fin m ↦ ((g l).natDegree : K) := by
    intro l₁ l₂ hl
    have hmod : (g l₁).natDegree ≡ (g l₂).natDegree [MOD Fintype.card K] :=
      (CharP.natCast_eq_natCast K (Fintype.card K)).mp hl
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hdeg l₁), Nat.mod_eq_of_lt (hdeg l₂)] at hmod
    exact hinj hmod
  have hcoeff (k : ℕ) (p : K[X]) (n : ℕ) :
      (X ^ k * derivative^[k] p).coeff n = (n.descFactorial k : K) * p.coeff n := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
  let A : Matrix (Fin m) (Fin m) K[X] :=
    Matrix.of fun k l ↦ X ^ (k : ℕ) * derivative^[k] (g l)
  have hdegA (k l : Fin m) : (A k l).natDegree ≤ (g l).natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      simp [A, hcoeff, coeff_eq_zero_of_natDegree_lt hn]
  have hV :
      (Matrix.of fun k l : Fin m ↦ (descPochhammer K k).eval ((g l).natDegree : K)).det ≠ 0 :=
    TauCeti.det_descPochhammer_eval_ne_zero hinj_cast
  have htop : A.det.coeff (∑ l, (g l).natDegree) ≠ 0 := by
    rw [Matrix.coeff_det_sum_eq_of_natDegree_le A _ hdegA]
    convert mul_ne_zero (prod_ne_zero_iff.mpr fun l _ ↦ leadingCoeff_ne_zero.mpr (hg l)) hV
    rw [← Matrix.det_mul_row]
    congr 1
    ext1 k l
    simp [A, hcoeff, descPochhammer_eval_eq_descFactorial, mul_comm]
  have hA : A.det = (∏ k : Fin m, X ^ (k : ℕ)) *
      ((∏ k : Fin m, ((k : ℕ).factorial : K[X])) * hasseWronskian g) := by
    rw [prod_factorial_mul_hasseWronskian, Derivation.wronskian_def, ← Matrix.det_mul_column]
    simp [A, coe_derivative']
  intro hW
  exact htop (by rw [hA, hW, mul_zero, mul_zero, coeff_zero])

/-- Over a finite field `K` of prime cardinality, a `K`-linearly independent family of polynomials
with degrees strictly less than `Fintype.card K` has nonzero Hasse Wronskian. -/
theorem hasseWronskian_ne_zero_of_linearIndependent_of_natDegree_lt_card
    {K : Type*} [Field K] [Fintype K] (hp : (Fintype.card K).Prime)
    {m : ℕ} {g : Fin m → K[X]} (hg : LinearIndependent K g)
    (hdeg : ∀ l, (g l).natDegree < Fintype.card K) :
    hasseWronskian g ≠ 0 := by
  induction hN : ∑ l, (g l).natDegree using Nat.strong_induction_on generalizing g with
  | _ N ih =>
  by_cases hinj : Function.Injective fun l ↦ (g l).natDegree
  · exact hasseWronskian_ne_zero_of_injective_natDegree_of_lt_card hp hg.ne_zero hinj hdeg
  obtain ⟨i, j, hdegij, hij⟩ : ∃ i j, (g i).natDegree = (g j).natDegree ∧ i ≠ j := by
    simpa [Function.Injective] using hinj
  set a := (g j).leadingCoeff / (g i).leadingCoeff
  set g' := Function.update g j (g j + (-a) • g i)
  have hgi := hg.ne_zero i
  have hgj := hg.ne_zero j
  have hg' : LinearIndependent K g' := by
    convert (linearIndependent_add_smul_iff (c := Pi.single j (-a)) (i := i)
      (Pi.single_eq_of_ne hij _)).mpr hg using 1
    ext1 l
    rcases eq_or_ne l j with rfl | hl
    · simp [g']
    · simp [g', hl]
  have hlt : (g' j).natDegree < (g j).natDegree := by
    have hg'j : g' j ≠ 0 := hg'.ne_zero j
    simp only [g', Function.update_self, neg_smul, ← sub_eq_add_neg] at hg'j ⊢
    have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hgj) (leadingCoeff_ne_zero.mpr hgi)
    refine natDegree_lt_natDegree hg'j (degree_sub_lt_left ?_ hgj ?_)
    · rw [smul_eq_C_mul, degree_C_mul ha, degree_eq_natDegree hgi, degree_eq_natDegree hgj, hdegij]
    · rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hgi)]
  have hdeg' : ∀ l, (g' l).natDegree < Fintype.card K := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · exact hlt.trans (hdeg l)
    · simpa [g', hl] using hdeg l
  rw [← hasseWronskian_update_add_smul g hij (-a)]
  refine ih _ ?_ hg' hdeg' rfl
  rw [← hN]
  refine sum_lt_sum (fun l _ ↦ ?_) ⟨j, mem_univ j, hlt⟩
  rcases eq_or_ne l j with rfl | hl
  · exact hlt.le
  · simp [hl]

/-- Over a finite field `K` of prime cardinality, a family of polynomials of degree strictly less
than `Fintype.card K` is `K`-linearly independent if and only if its Hasse Wronskian is nonzero. -/
theorem linearIndependent_iff_hasseWronskian_ne_zero_of_natDegree_lt_card
    {K : Type*} [Field K] [Fintype K] (hp : (Fintype.card K).Prime)
    {m : ℕ} {g : Fin m → K[X]} (hdeg : ∀ l, (g l).natDegree < Fintype.card K) :
    LinearIndependent K g ↔ hasseWronskian g ≠ 0 :=
  ⟨fun hg ↦ hasseWronskian_ne_zero_of_linearIndependent_of_natDegree_lt_card hp hg hdeg,
    fun h ↦ by_contra fun h' ↦ h (hasseWronskian_eq_zero_of_not_linearIndependent h')⟩

end PrimeHasseWronskian

/-! ### Hasse derivatives of products and determinants -/

section HasseDerivDet

/-- Generalized Leibniz rule for `hasseDeriv`: `hasseDeriv n (∏ i ∈ s, f i)` is the sum over all
`a ∈ Finset.piAntidiag s n` of `∏ i ∈ s, hasseDeriv (a i) (f i)`. -/
theorem hasseDeriv_prod {R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    hasseDeriv n (∏ i ∈ s, f i) =
      ∑ a ∈ Finset.piAntidiag s n, ∏ i ∈ s, hasseDeriv (a i) (f i) := by
  induction s using Finset.cons_induction generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.piAntidiag_empty]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), Finset.sum_empty,
        hasseDeriv_apply_one n (Nat.pos_of_ne_zero hn)]
  | cons i s hi ih =>
    rw [Finset.prod_cons, hasseDeriv_mul, Finset.piAntidiag_cons hi, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih p.2, Finset.mul_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hai : a i = 0 := by
      by_contra h0
      exact hi ((Finset.mem_piAntidiag.mp ha).2 i h0)
    simp only [Finset.prod_cons, addRightEmbedding_apply, Pi.add_apply, ite_true, hai, zero_add]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [hji]

/-- Specialized Leibniz rule for `hasseDeriv` of a `Fin m`-indexed product of polynomials. -/
theorem hasseDeriv_prod_fin {R : Type*} [CommSemiring R] {m : ℕ}
    (f : Fin m → R[X]) (n : ℕ) :
    hasseDeriv n (∏ k : Fin m, f k) =
      ∑ a ∈ Finset.Nat.antidiagonalTuple m n, ∏ k : Fin m, hasseDeriv (a k) (f k) := by
  rw [hasseDeriv_prod Finset.univ f n, Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]

/-- The `n`-th Hasse derivative of the determinant of a polynomial matrix `A` is the sum over all
`a ∈ Finset.Nat.antidiagonalTuple m n` of the determinants obtained by applying `hasseDeriv (a k)`
to row `k`. -/
theorem hasseDeriv_det {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R[X]) (n : ℕ) :
    hasseDeriv n A.det =
      ∑ a ∈ Finset.Nat.antidiagonalTuple m n,
        (Matrix.of fun k r ↦ hasseDeriv (a k) (A k r)).det := by
  rw [← Matrix.det_transpose A, Matrix.det_apply', map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      hasseDeriv n (((Equiv.Perm.sign σ : ℤ) : R[X]) * ∏ k : Fin m, Aᵀ (σ k) k) =
        ∑ a ∈ Finset.Nat.antidiagonalTuple m n,
          ((Equiv.Perm.sign σ : ℤ) : R[X]) * ∏ k : Fin m, hasseDeriv (a k) (A k (σ k)) := by
    intro σ
    rw [← zsmul_eq_mul, map_zsmul, hasseDeriv_prod_fin, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [zsmul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Matrix.det_transpose (Matrix.of fun k r ↦ hasseDeriv (a k) (A k r)),
    Matrix.det_apply']
  rfl

/-- If `g : Fin m → F[X]` (`m ≤ c ≤ M`) has nonzero Hasse Wronskian and the matrix of Hasse
derivatives of orders `< M` evaluated at `α : F` has a nontrivial right kernel vector, then
`hasseWronskian g` vanishes at `α` with multiplicity at least `M - c + 1`. -/
theorem le_rootMultiplicity_hasseWronskian_of_mulVec_eq_zero
    {F : Type*} [CommRing F] [IsDomain F] {m c M : ℕ} (hmc : m ≤ c)
    (hcM : c ≤ M) {g : Fin m → F[X]} (hg : hasseWronskian g ≠ 0) {α : F}
    (hdep : ∃ w : Fin m → F, w ≠ 0 ∧
      ∀ l < M, ∑ r : Fin m, (hasseDeriv l (g r)).eval α * w r = 0) :
    M - c + 1 ≤ (hasseWronskian g).rootMultiplicity α := by
  refine (le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hg).mpr fun n hn ↦ ?_
  obtain ⟨w, hw0, hw⟩ := hdep
  rw [hasseWronskian_def, hasseDeriv_det, eval_finsetSum]
  simp only [Matrix.of_apply]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hasum : ∑ k : Fin m, a k = n := Finset.Nat.mem_antidiagonalTuple.mp ha
  let B : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun k r ↦ (hasseDeriv (a k) (hasseDeriv (k : ℕ) (g r))).eval α
  have hdet_eq :
      ((Matrix.of fun k r : Fin m ↦ hasseDeriv (a k) (hasseDeriv (k : ℕ) (g r))).det).eval α =
        B.det := by
    rw [← coe_evalRingHom, RingHom.map_det]
    rfl
  rw [hdet_eq]
  have hmul : B *ᵥ w = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B, Matrix.of_apply]
    have hak_le : a k ≤ n := by
      rw [← hasum]
      exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ k)
    have hltM : a k + (k : ℕ) < M := by
      have hk : (k : ℕ) < m := k.isLt
      omega
    have hcomp : ∀ r : Fin m,
        (hasseDeriv (a k) (hasseDeriv (k : ℕ) (g r))).eval α =
          ((a k + (k : ℕ)).choose (a k) : F) * (hasseDeriv (a k + (k : ℕ)) (g r)).eval α := by
      intro r
      have hc := congrArg (fun f : F[X] →ₗ[F] F[X] ↦ (f (g r)).eval α)
        (hasseDeriv_comp (R := F) (a k) (k : ℕ))
      simpa [LinearMap.comp_apply, LinearMap.smul_apply, nsmul_eq_mul] using hc
    simp_rw [hcomp, mul_assoc, ← Finset.mul_sum, hw (a k + (k : ℕ)) hltM, mul_zero]
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hw0
  have hadj : B.det • w = 0 := by
    calc B.det • w = (B.adjugate * B) *ᵥ w := by
          rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = B.adjugate *ᵥ (B *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact (mul_eq_zero.mp (congrFun hadj r₀)).resolve_right hr₀

end HasseDerivDet

/-! ### Pseudo-Schwartz-Zippel theorem -/

section PseudoSchwartzZippel

/-- For any finite field `F` and nonzero `A : F[X]` with `A.natDegree < M * Fintype.card F`, the
number of roots of `A` of multiplicity at least `M` is at most `pdeg F A`. -/
theorem mult_ge_card_le_pdeg {F : Type*} [Field F] [Fintype F] {A : F[X]} {M : ℕ}
    (hA0 : A ≠ 0) (hAdeg : A.natDegree < M * Fintype.card F) :
    (Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α).card ≤ pdeg F A := by
  classical
  have hex : ∃ l < M, pseudoDeriv F l A ≠ 0 := by
    by_contra h
    push Not at h
    have hvan : ∀ α ∈ (Finset.univ : Finset F), ∀ l < M, (hasseDeriv l A).eval α = 0 := by
      intro α _ l hl
      rw [← eval_pseudoDeriv F l A α, h l hl, eval_zero]
    have hlt : A.natDegree < (Finset.univ : Finset F).card * M := by
      simpa [Finset.card_univ, mul_comm] using hAdeg
    exact hA0 (eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt hvan hlt)
  obtain ⟨l, hlM, hpl⟩ := hex
  set S : Finset F := Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α
  have hsub : S ⊆ (pseudoDeriv F l A).roots.toFinset := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Multiset.mem_toFinset, mem_roots hpl, IsRoot.def, eval_pseudoDeriv]
    exact (le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hA0).mp hα.2 l hlM
  calc S.card ≤ (pseudoDeriv F l A).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (pseudoDeriv F l A).roots.card := Multiset.toFinset_card_le _
    _ ≤ (pseudoDeriv F l A).natDegree := card_roots' _
    _ ≤ pdeg F A := natDegree_pseudoDeriv_le_pdeg F l A

/-- For any finite field `F` and nonzero `A : F[X]` with `A.natDegree < M * Fintype.card F` and
`pdeg F A < k`, the number of roots of `A` of multiplicity at least `M` is at most `k`. -/
theorem mult_ge_card_le_pdeg_succ {F : Type*} [Field F] [Fintype F] {A : F[X]} {M k : ℕ}
    (hA0 : A ≠ 0) (hAdeg : A.natDegree < M * Fintype.card F) (hpdeg : pdeg F A < k) :
    (Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α).card ≤ k :=
  (mult_ge_card_le_pdeg hA0 hAdeg).trans hpdeg.le

/-- Multiplicity counting bound: `#{α ∈ F | M ≤ mult(A, α)} * M ≤ A.natDegree`. -/
theorem mult_ge_card_mul_le_natDegree {F : Type*} [Field F] [Fintype F] (A : F[X]) (M : ℕ) :
    (Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α).card * M ≤ A.natDegree := by
  set S : Finset F := Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α
  calc S.card * M = ∑ _ ∈ S, M := by simp
    _ ≤ ∑ α ∈ S, A.rootMultiplicity α :=
      Finset.sum_le_sum fun α hα ↦ (Finset.mem_filter.mp hα).2
    _ ≤ A.natDegree := sum_rootMultiplicity_le_natDegree A S

private noncomputable def hasseEvalX {F : Type*} [CommSemiring F] (s : ℕ) (P : (F[X])[X]) :
    F[X] :=
  P.sum fun j p ↦ hasseDeriv s p * X ^ j

private lemma hasseEvalX_zero {F : Type*} [CommSemiring F] (s : ℕ) :
    hasseEvalX s (0 : (F[X])[X]) = 0 := by
  simp [hasseEvalX]

private lemma hasseEvalX_add {F : Type*} [CommSemiring F] (s : ℕ) (P Q : (F[X])[X]) :
    hasseEvalX s (P + Q) = hasseEvalX s P + hasseEvalX s Q := by
  simp only [hasseEvalX]
  exact Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by
    rw [map_add, add_mul]

private lemma hasseEvalX_sub {F : Type*} [CommRing F] (s : ℕ) (P Q : (F[X])[X]) :
    hasseEvalX s (P - Q) = hasseEvalX s P - hasseEvalX s Q := by
  simp only [hasseEvalX]
  rw [sub_eq_add_neg, Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by
    rw [map_add, add_mul]]
  have hneg : (-Q).sum (fun j p ↦ hasseDeriv s p * X ^ j) =
      -Q.sum (fun j p ↦ hasseDeriv s p * X ^ j) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by
      rw [map_add, add_mul], neg_add_cancel, Polynomial.sum_zero_index]
  rw [hneg, ← sub_eq_add_neg]

private lemma hasseEvalX_finsetSum {F ι : Type*} [CommSemiring F] (s : ℕ) (t : Finset ι)
    (f : ι → (F[X])[X]) :
    hasseEvalX s (∑ i ∈ t, f i) = ∑ i ∈ t, hasseEvalX s (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [hasseEvalX_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hasseEvalX_add, ih]

private lemma hasseEvalX_monomial {F : Type*} [CommSemiring F] (s j : ℕ) (p : F[X]) :
    hasseEvalX s (monomial j p) = hasseDeriv s p * X ^ j := by
  simp [hasseEvalX, Polynomial.sum_monomial_index]

private lemma hasseEvalX_C {F : Type*} [CommSemiring F] (s : ℕ) (p : F[X]) :
    hasseEvalX s (C p) = hasseDeriv s p := by
  rw [← monomial_zero_left, hasseEvalX_monomial, pow_zero, mul_one]

private lemma hasseDeriv_X_mul {F : Type*} [CommRing F] (s : ℕ) (p : F[X]) :
    hasseDeriv s (X * p) = X * hasseDeriv s p + if 1 ≤ s then hasseDeriv (s - 1) p else 0 := by
  rw [hasseDeriv_mul]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hne : (0, s) ≠ (1, s - 1) := by simp
    have ha : (0, s) ∈ Finset.antidiagonal s := by simp
    have hb : (1, s - 1) ∈ Finset.antidiagonal s := by
      rw [Finset.mem_antidiagonal]
      omega
    rw [Finset.sum_eq_add_of_mem (0, s) (1, s - 1) ha hb hne]
    · simp only [hasseDeriv_zero', hasseDeriv_one', derivative_X, one_mul,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ_le_of_lt hs) h)]
    · intro ab hab ⟨h1, h2⟩
      rw [Finset.mem_antidiagonal] at hab
      have hlt : 1 < ab.1 := by
        by_contra hle
        have h01 : ab.1 = 0 ∨ ab.1 = 1 := by omega
        rcases h01 with h0 | h1'
        · exact h1 (by ext <;> omega)
        · exact h2 (by ext <;> omega)
      rw [hasseDeriv_X ab.1 hlt, zero_mul]

private lemma hasseEvalX_mul_X_sub_C_X {F : Type*} [CommRing F] (s : ℕ) (Q : (F[X])[X]) :
    hasseEvalX s (Q * (X - C (X : F[X]))) =
      if 1 ≤ s then -hasseEvalX (s - 1) Q else 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [add_mul, hasseEvalX_add, hP, hQ, hasseEvalX_add]
    split_ifs <;> ring
  | monomial j p =>
    have hmul : (monomial j p) * (X - C (X : F[X])) =
        monomial (j + 1) p - monomial j ((X : F[X]) * p) := by
      rw [← C_mul_X_pow_eq_monomial, mul_sub, mul_assoc, ← pow_succ,
        C_mul_X_pow_eq_monomial, mul_right_comm (C p) (X ^ j) (C (X : F[X])), ← C_mul,
        mul_comm p, C_mul_X_pow_eq_monomial]
    rw [hmul, hasseEvalX_sub, hasseEvalX_monomial, hasseEvalX_monomial, hasseDeriv_X_mul]
    split_ifs with hs
    · simp only [hasseEvalX_monomial]
      ring
    · simp only [add_zero]
      ring

private lemma hasseEvalX_C_mul_X_sub_C_X_pow {F : Type*} [CommRing F] (p : F[X]) :
    ∀ (r s : ℕ),
      hasseEvalX s (C p * (X - C (X : F[X])) ^ r) =
        if r ≤ s then (-1 : F[X]) ^ r * hasseDeriv (s - r) p else 0
  | 0, s => by simp [hasseEvalX_C]
  | r + 1, 0 => by
    rw [pow_succ, ← mul_assoc, hasseEvalX_mul_X_sub_C_X]
    simp
  | r + 1, s + 1 => by
    rw [pow_succ, ← mul_assoc, hasseEvalX_mul_X_sub_C_X,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ_le_succ (Nat.zero_le s)) h),
      Nat.succ_sub_one, hasseEvalX_C_mul_X_sub_C_X_pow p r s]
    by_cases hrs : r ≤ s
    · have hrs' : r + 1 ≤ s + 1 := Nat.succ_le_succ hrs
      simp only [hrs, hrs', ↓reduceIte, Nat.succ_sub_succ, pow_succ]
      ring
    · have hrs' : ¬ r + 1 ≤ s + 1 := fun h ↦ hrs (Nat.succ_le_succ_iff.mp h)
      simp [hrs, hrs']

private lemma hasseEvalX_C_mul_map_C {F : Type*} [CommRing F] (s : ℕ) (p R : F[X]) :
    hasseEvalX s (C p * R.map C) = hasseDeriv s p * R := by
  induction R using Polynomial.induction_on' with
  | add R₁ R₂ h1 h2 =>
    rw [Polynomial.map_add, mul_add, hasseEvalX_add, h1, h2, mul_add]
  | monomial j a =>
    have h1 : C p * (monomial j a).map C = monomial j (a • p) := by
      rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← mul_assoc,
        ← C_mul, smul_eq_C_mul, mul_comm p (C a)]
    rw [h1, hasseEvalX_monomial, map_smul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    ring

private lemma hasseDeriv_X_sub_C_pow {R : Type*} [CommRing R] (a : R) :
    ∀ (i t : ℕ),
      hasseDeriv t ((X - C a : R[X]) ^ i) = C ((i.choose t : ℕ) : R) * (X - C a) ^ (i - t)
  | 0, 0 => by simp
  | 0, t + 1 => by
    rw [pow_zero, hasseDeriv_apply_one (t + 1) (Nat.succ_pos t), Nat.choose_zero_succ,
      Nat.cast_zero, C_0, zero_mul]
  | i + 1, 0 => by simp
  | i + 1, t + 1 => by
    rw [pow_succ, hasseDeriv_mul]
    have hne : (t + 1, 0) ≠ (t, 1) := by simp
    have ha : (t + 1, 0) ∈ Finset.antidiagonal (t + 1) := by simp
    have hb : (t, 1) ∈ Finset.antidiagonal (t + 1) := by simp
    rw [Finset.sum_eq_add_of_mem (t + 1, 0) (t, 1) ha hb hne]
    · have h0 : hasseDeriv 0 (X - C a : R[X]) = X - C a := hasseDeriv_zero' _
      have h1 : hasseDeriv 1 (X - C a : R[X]) = 1 := by
        simp only [map_sub, hasseDeriv_one', derivative_X, derivative_C, sub_zero]
      rw [h0, h1, mul_one, hasseDeriv_X_sub_C_pow a i (t + 1), hasseDeriv_X_sub_C_pow a i t]
      rcases lt_trichotomy i t with hit | rfl | hit
      · have h1' : i.choose (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2' : i.choose t = 0 := Nat.choose_eq_zero_of_lt hit
        have h3' : (i + 1).choose (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1', h2', h3']
      · simp
      · have hsub1 : i - (t + 1) + 1 = i - t := by omega
        have hsub2 : i + 1 - (t + 1) = i - t := by omega
        rw [mul_assoc, ← pow_succ, hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add, C_add,
          add_mul]
        ring
    · intro ab hab ⟨hab1, hab2⟩
      rw [Finset.mem_antidiagonal] at hab
      have hlt : 1 < ab.2 := by
        by_contra hle
        have h01 : ab.2 = 0 ∨ ab.2 = 1 := by omega
        rcases h01 with h0 | h1'
        · exact hab1 (by ext <;> omega)
        · exact hab2 (by ext <;> omega)
      rw [map_sub, hasseDeriv_X ab.2 hlt, hasseDeriv_C ab.2 _ (by omega), sub_zero, mul_zero]

private noncomputable def spanCombMap {F V : Type*} [Semiring F] [AddCommMonoid V]
    [Module F V] {c : ℕ} (v : Fin c → V) : (Fin c → F) →ₗ[F] V where
  toFun w := ∑ j : Fin c, w j • v j
  map_add' u w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a w := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma exists_max_linearIndependent_sub {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {c : ℕ} (v : Fin c → V) (hv : ∃ j, v j ≠ 0) :
    ∃ (m : ℕ) (e : Fin m → Fin c),
      1 ≤ m ∧ m ≤ c ∧ Function.Injective e ∧
      LinearIndependent F (fun r : Fin m ↦ v (e r)) ∧
      (∀ j : Fin c, v j ∈ Submodule.span F (Set.range fun r : Fin m ↦ v (e r))) ∧
      m + Module.finrank F (LinearMap.ker (spanCombMap (F := F) v)) = c := by
  classical
  let valid : Finset (Finset (Fin c)) :=
    Finset.univ.filter fun s ↦ LinearIndependent F (fun r : s ↦ v r.1)
  obtain ⟨j₀, hj₀⟩ := hv
  have hj₀_mem : ({j₀} : Finset (Fin c)) ∈ valid := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Fintype.linearIndependent_iff.mpr fun a ha r ↦ ?_⟩
    have hsub : r = default := Subsingleton.elim _ _
    rw [Fintype.sum_unique] at ha
    rw [hsub]
    exact (smul_eq_zero.mp ha).resolve_right (by simpa using hj₀)
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image valid Finset.card ⟨{j₀}, hj₀_mem⟩
  have hI_li : LinearIndependent F (fun r : I ↦ v r.1) := (Finset.mem_filter.mp hI_mem).2
  set m := I.card
  let e : Fin m → Fin c := fun r ↦ (I.equivFin.symm r).1
  have he_inj : Function.Injective e :=
    Subtype.val_injective.comp I.equivFin.symm.injective
  have hg_li : LinearIndependent F (fun r : Fin m ↦ v (e r)) :=
    hI_li.comp (fun r : Fin m ↦ I.equivFin.symm r) I.equivFin.symm.injective
  have hrange : Set.range (fun r : Fin m ↦ v (e r)) = Set.range (fun r : I ↦ v r.1) := by
    ext x
    simp only [Set.mem_range, e]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨I.equivFin.symm r, hr⟩,
      fun ⟨r, hr⟩ ↦ ⟨I.equivFin r, by simpa using hr⟩⟩
  have hspan : ∀ j : Fin c, v j ∈ Submodule.span F (Set.range fun r : Fin m ↦ v (e r)) := by
    intro j
    rw [hrange]
    by_contra hnot
    have hj_not : j ∉ I := fun hjI ↦ hnot (Submodule.subset_span ⟨⟨j, hjI⟩, rfl⟩)
    let I' := insert j I
    have hI'_li : LinearIndependent F (fun r : I' ↦ v r.1) := by
      refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
      have hsplit : ∑ r : I', a r • v r.1 =
          a ⟨j, Finset.mem_insert_self j I⟩ • v j +
            ∑ r : I, a ⟨r.1, Finset.mem_insert_of_mem r.2⟩ • v r.1 := by
        let g' : Fin c → V := fun x ↦ if hx : x ∈ I' then a ⟨x, hx⟩ • v x else 0
        have hg' : ∀ x (hx : x ∈ I'), g' x = a ⟨x, hx⟩ • v x := fun x hx ↦ by
          dsimp only [g']
          split_ifs
          rfl
        have hL : ∑ r : I', a r • v r.1 = ∑ x ∈ I', g' x := by
          rw [← Finset.sum_attach I']
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact (hg' r.1 r.2).symm
        have hR : ∑ r : I, a ⟨r.1, Finset.mem_insert_of_mem r.2⟩ • v r.1 = ∑ x ∈ I, g' x := by
          rw [← Finset.sum_attach I]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact (hg' r.1 (Finset.mem_insert_of_mem r.2)).symm
        rw [hL, hR, Finset.sum_insert hj_not, hg' j (Finset.mem_insert_self j I)]
      rw [hsplit] at ha
      have haj0 : a ⟨j, Finset.mem_insert_self j I⟩ = 0 := by
        by_contra hne
        have hvj : v j =
            (-(a ⟨j, Finset.mem_insert_self j I⟩)⁻¹) •
              ∑ r : I, a ⟨r.1, Finset.mem_insert_of_mem r.2⟩ • v r.1 := by
          have h1 : a ⟨j, Finset.mem_insert_self j I⟩ • v j =
              -(∑ r : I, a ⟨r.1, Finset.mem_insert_of_mem r.2⟩ • v r.1) :=
            eq_neg_of_add_eq_zero_left ha
          calc v j = (a ⟨j, Finset.mem_insert_self j I⟩)⁻¹ •
                (a ⟨j, Finset.mem_insert_self j I⟩ • v j) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = _ := by rw [h1, smul_neg, neg_smul]
        apply hnot
        rw [hvj]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      rw [haj0, zero_smul, zero_add] at ha
      have hrest := Fintype.linearIndependent_iff.mp hI_li
        (fun r : I ↦ a ⟨r.1, Finset.mem_insert_of_mem r.2⟩) ha
      intro r
      rcases Finset.mem_insert.mp r.2 with hr | hr
      · have hreq : r = ⟨j, Finset.mem_insert_self j I⟩ := Subtype.ext hr
        rwa [hreq]
      · exact hrest ⟨r.1, hr⟩
    have hI'_mem : I' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI'_li⟩
    have hle := hI_max I' hI'_mem
    have hcard : I'.card = I.card + 1 := Finset.card_insert_of_notMem hj_not
    omega
  have hrange_W :
      LinearMap.range (spanCombMap (F := F) v) =
        Submodule.span F (Set.range fun r : Fin m ↦ v (e r)) := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      dsimp only [spanCombMap, LinearMap.coe_mk, AddHom.coe_mk]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hspan j)
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single (e r) 1, ?_⟩
      simp [spanCombMap]
  have hrank : Module.finrank F (LinearMap.range (spanCombMap (F := F) v)) = m := by
    rw [hrange_W, finrank_span_eq_card hg_li, Fintype.card_fin]
  have hdim := LinearMap.finrank_range_add_finrank_ker (spanCombMap (F := F) v)
  rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hm1 : 1 ≤ m := by
    simpa [m] using hI_max ({j₀} : Finset (Fin c)) hj₀_mem
  have hmc : m ≤ c := by
    simpa [m] using Finset.card_le_univ I
  exact ⟨m, e, hm1, hmc, he_inj, hg_li, hspan, hdim⟩

private lemma moment_curve_mem_subspace_card_lt {F : Type*} [Field F]
    {c : ℕ} (hc : 1 ≤ c) {W : Submodule F (Fin c → F)} (hW : Module.finrank F W < c)
    {S_mom : Finset F} (hS : ∀ α ∈ S_mom, (fun j : Fin c ↦ α ^ (j : ℕ)) ∈ W) :
    S_mom.card < c := by
  classical
  let d := Module.finrank F W
  let b := Module.finBasis F W
  let T : (Fin c → F) →ₗ[F] (Fin d → F) :=
    { toFun := fun u i ↦ ∑ j : Fin c, u j * (b i).1 j
      map_add' := fun u v ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by ext i; simp [mul_assoc, Finset.mul_sum] }
  have hdim : Module.finrank F (Fin d → F) < Module.finrank F (Fin c → F) := by
    simpa [Module.finrank_fintype_fun_eq_card, d] using hW
  obtain ⟨u, hu0, hTu⟩ := exists_ne_zero_ker_of_finrank_lt T hdim
  have huW : ∀ w ∈ W, ∑ j : Fin c, u j * w j = 0 := by
    intro w hw
    have hw_rep : w = ∑ i : Fin d, (b.repr ⟨w, hw⟩ i) • (b i).1 := by
      have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    conv_lhs => rw [hw_rep]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm (u _)]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrFun hTu i
    dsimp [T] at hi
    rw [← Finset.mul_sum, hi, mul_zero]
  let P : F[X] := ∑ j : Fin c, C (u j) * X ^ (j : ℕ)
  have hP0 : P ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu0
    intro h0
    have hc0 := congrArg (fun p : F[X] ↦ p.coeff (j₀ : ℕ)) h0
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      coeff_zero] at hc0
    rw [Finset.sum_eq_single j₀] at hc0
    · simp only [↓reduceIte] at hc0
      exact hj₀ hc0
    · intro j _ hjj₀
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hjj₀
    · intro hm
      exact absurd (Finset.mem_univ j₀) hm
  have hPdeg : P.natDegree < c := by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hc, fun j _ ↦ ?_⟩
    exact ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans_lt j.isLt
  have hsub : S_mom ⊆ P.roots.toFinset := by
    intro α hα
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact huW _ (hS α hα)
  calc S_mom.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ < c := hPdeg

private lemma wronskian_case_one {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {A : F[X]} {c k M : ℕ}
    (hA0 : A ≠ 0) (hAdeg : A.natDegree < c * Fintype.card F) (hpdeg : pdeg F A < k)
    (hcM : c < M) (hMq : M < Fintype.card F) (hkc : k + c - 2 < Fintype.card F) :
    ((Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α).card : ℝ) ≤
      (c : ℝ) / ((M : ℝ) - c + 1) * k + c := by
  classical
  set q := Fintype.card F
  have hc1 : 1 ≤ c := by
    by_contra h
    have : c = 0 := by omega
    simp [this] at hAdeg
  have hk1 : 1 ≤ k := by omega
  have hchar : CharP F q := charP_card_of_prime hp
  have hp_fact : Fact q.Prime := ⟨hp⟩
  let B : ℕ → F[X] := fun i ↦ baseLambdaCoeff F i A
  have hA_eq : A = ∑ i ∈ Finset.range c, B i * (X ^ q - X) ^ i :=
    eq_sum_baseLambdaCoeff F c A hAdeg
  have hBdeg : ∀ i ∈ Finset.range c, (B i).natDegree ≤ k - 1 := by
    intro i _
    by_cases hi : i < A.natDegree / q + 1
    · dsimp only [B]
      rw [pdeg_eq_sup_baseLambdaCoeff] at hpdeg
      have hle := Finset.le_sup (f := fun j ↦ (baseLambdaCoeff F j A).natDegree)
        (Finset.mem_range.mpr (by dsimp [q] at hi; exact hi))
      omega
    · have hAq : A.natDegree < i * q := by
        have hmod := Nat.div_add_mod A.natDegree q
        have hrem := Nat.mod_lt A.natDegree (Fintype.card_pos (α := F))
        have hi' : A.natDegree / q + 1 ≤ i := by omega
        nlinarith
      simp [B, baseLambdaCoeff_eq_zero_of_natDegree_lt F i A hAq]
  let A_hat : Fin c → F[X] := fun j ↦ ∑ i ∈ Finset.range c,
    if (j : ℕ) ≤ i then
      B i * C ((i.choose (j : ℕ) : F) * (-1 : F) ^ (i - (j : ℕ))) * X ^ (i - (j : ℕ))
    else 0
  have hAhat_deg : ∀ j : Fin c, (A_hat j).natDegree < q := by
    intro j
    refine ((natDegree_sum_le _ _).trans ?_).trans_lt hkc
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    dsimp only [Function.comp_def]
    split_ifs with hij
    · refine ((natDegree_mul_le).trans (add_le_add
        ((natDegree_mul_le).trans (add_le_add (hBdeg i (Finset.mem_range.mpr hi))
          (natDegree_C _).le)) (natDegree_X_pow_le _))).trans ?_
      omega
    · simp
  have hP'_eq : ∑ i ∈ Finset.range c, C (B i) * (X - C (X : F[X])) ^ i =
      ∑ j : Fin c, C (A_hat j) * X ^ (j : ℕ) := by
    have hexp : ∀ i ∈ Finset.range c,
        C (B i) * (X - C (X : F[X])) ^ i =
          ∑ j : Fin c,
            (if (j : ℕ) ≤ i then
              C (B i * C ((i.choose (j : ℕ) : F) * (-1 : F) ^ (i - (j : ℕ))) * X ^ (i - (j : ℕ)))
            else 0) * X ^ (j : ℕ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [sub_eq_add_neg, add_pow,
        Fin.sum_univ_eq_sum_range (fun j ↦ (if j ≤ i then
          C (B i * C ((i.choose j : F) * (-1 : F) ^ (i - j)) * X ^ (i - j)) else 0) * X ^ j) c]
      have hsub : Finset.range (i + 1) ⊆ Finset.range c := Finset.range_mono (by omega)
      have hpad : ∑ j ∈ Finset.range (i + 1),
            X ^ j * (-C (X : F[X])) ^ (i - j) * ((i.choose j : ℕ) : (F[X])[X]) =
          ∑ j ∈ Finset.range c,
            if j ≤ i then
              X ^ j * (-C (X : F[X])) ^ (i - j) * ((i.choose j : ℕ) : (F[X])[X])
            else 0 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (ite_eq_left_iff.mpr fun h ↦ absurd hle h).symm
        · intro j hj hnot
          rw [Finset.mem_range] at hj hnot
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hnot
      rw [hpad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rw [neg_eq_neg_one_mul, mul_pow, ← C_eq_natCast]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        ring
      · simp
    calc ∑ i ∈ Finset.range c, C (B i) * (X - C (X : F[X])) ^ i
        = ∑ i ∈ Finset.range c, ∑ j : Fin c,
            (if (j : ℕ) ≤ i then
              C (B i * C ((i.choose (j : ℕ) : F) * (-1 : F) ^ (i - (j : ℕ))) * X ^ (i - (j : ℕ)))
            else 0) * X ^ (j : ℕ) := Finset.sum_congr rfl hexp
      _ = ∑ j : Fin c, ∑ i ∈ Finset.range c,
            (if (j : ℕ) ≤ i then
              C (B i * C ((i.choose (j : ℕ) : F) * (-1 : F) ^ (i - (j : ℕ))) * X ^ (i - (j : ℕ)))
            else 0) * X ^ (j : ℕ) := Finset.sum_comm
      _ = ∑ j : Fin c, C (A_hat j) * X ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hC_ite : ∀ i : ℕ,
              (if (j : ℕ) ≤ i then
                C (B i * C ((i.choose (j : ℕ) : F) * (-1 : F) ^ (i - (j : ℕ))) *
                  X ^ (i - (j : ℕ)))
              else (0 : (F[X])[X])) =
              C (if (j : ℕ) ≤ i then
                B i * C ((i.choose (j : ℕ) : F) * (-1 : F) ^ (i - (j : ℕ))) * X ^ (i - (j : ℕ))
              else 0) := fun i ↦ by split_ifs <;> simp
          simp_rw [← Finset.sum_mul, hC_ite, ← map_sum]
          rfl
  have hA_mon : A = ∑ j : Fin c, A_hat j * X ^ ((j : ℕ) * q) := by
    have hev := congrArg (eval (X ^ q : F[X])) hP'_eq
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub] at hev
    rw [← hA_eq] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm q (j : ℕ)]
  have hAhat_nz : ∃ j : Fin c, A_hat j ≠ 0 := by
    by_contra h
    push Not at h
    apply hA0
    simp [hA_mon, h]
  let W := LinearMap.ker (spanCombMap (F := F) A_hat)
  obtain ⟨m, e, _, hmc, he_inj, hg_li, hg_span, hdim⟩ :=
    exists_max_linearIndependent_sub (F := F) A_hat hAhat_nz
  let g : Fin m → F[X] := fun r ↦ A_hat (e r)
  have hg_wr : hasseWronskian g ≠ 0 :=
    hasseWronskian_ne_zero_of_linearIndependent_of_natDegree_lt_card hp hg_li
      fun r ↦ hAhat_deg (e r)
  have hcoeff_ex : ∀ j : Fin c,
      ∃ c_j : Fin m → F, A_hat j = ∑ r : Fin m, c_j r • g r := by
    intro j
    obtain ⟨c_j, hc_j⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hg_span j)
    exact ⟨c_j, hc_j.symm⟩
  choose c_raw hc_raw using hcoeff_ex
  let u : Fin m → Fin c → F := fun r j ↦
    if h : ∃ r₀ : Fin m, e r₀ = j then if r = Classical.choose h then 1 else 0 else c_raw j r
  have hu_basis : ∀ r r' : Fin m, u r (e r') = if r = r' then 1 else 0 := by
    intro r r'
    have hex : ∃ r₀ : Fin m, e r₀ = e r' := ⟨r', rfl⟩
    have hch : Classical.choose hex = r' := he_inj (Classical.choose_spec hex)
    simp [u, hex, hch]
  have hAhat_rep : ∀ j : Fin c, A_hat j = ∑ r : Fin m, u r j • g r := by
    intro j
    by_cases hex : ∃ r₀ : Fin m, e r₀ = j
    · obtain ⟨r₀, hr₀⟩ := hex
      have hex' : ∃ r₀ : Fin m, e r₀ = j := ⟨r₀, hr₀⟩
      have hch : Classical.choose hex' = r₀ := he_inj ((Classical.choose_spec hex').trans hr₀.symm)
      have hud : ∀ r, u r j = if r = r₀ then 1 else 0 := fun r ↦ by
        simp only [u, hex', dite_true, hch]
      simp only [hud, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, g, hr₀]
    · have hud : ∀ r, u r j = c_raw j r := fun r ↦ by
        simp only [u, hex, dite_false]
      simp only [hud]
      exact hc_raw j
  let Q : Fin m → F[X] := fun r ↦ ∑ j : Fin c, C (u r j) * X ^ (j : ℕ)
  have hQ_deg : ∀ r : Fin m, (Q r).natDegree < q := by
    intro r
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨Fintype.card_pos, fun j _ ↦ ?_⟩
    exact ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans_lt
      (j.isLt.trans (hcM.trans hMq))
  have hQ_li : LinearIndependent F Q := by
    refine Fintype.linearIndependent_iff.mpr fun a ha r' ↦ ?_
    have hc := congrArg (fun p : F[X] ↦ p.coeff (e r' : ℕ)) ha
    simp only [finsetSum_coeff, smul_eq_C_mul, coeff_C_mul, coeff_zero] at hc
    have hQr : ∀ r : Fin m, (Q r).coeff (e r' : ℕ) = if r = r' then 1 else 0 := by
      intro r
      rw [← hu_basis r r']
      simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (e r')]
      · simp
      · intro j _ hje
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hje
      · intro hm
        exact absurd (Finset.mem_univ (e r')) hm
    simp only [hQr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hc
    exact hc
  have hQ_wr : hasseWronskian Q ≠ 0 :=
    hasseWronskian_ne_zero_of_linearIndependent_of_natDegree_lt_card hp hQ_li hQ_deg
  let M_mat : Matrix (Fin m) (Fin m) F[X] :=
    Matrix.of fun s t ↦ ∑ r : Fin m, hasseDeriv (s : ℕ) (g r) * hasseDeriv (t : ℕ) (Q r)
  have hM_eq : M_mat =
      (Matrix.of fun s r : Fin m ↦ hasseDeriv (s : ℕ) (g r)) *
        (Matrix.of fun t r : Fin m ↦ hasseDeriv (t : ℕ) (Q r))ᵀ := by
    ext s t
    simp [M_mat, Matrix.mul_apply]
  have hM_det : M_mat.det = hasseWronskian g * hasseWronskian Q := by
    rw [hM_eq, Matrix.det_mul, Matrix.det_transpose, hasseWronskian_def, hasseWronskian_def]
  have hPQ_eq : ∑ r : Fin m, C (g r) * (Q r).map C =
      ∑ i ∈ Finset.range c, C (B i) * (X - C (X : F[X])) ^ i := by
    rw [hP'_eq]
    calc ∑ r : Fin m, C (g r) * (Q r).map C
        = ∑ r : Fin m, C (g r) * ∑ j : Fin c, C (C (u r j)) * X ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [Q, Polynomial.map_sum]
      _ = ∑ r : Fin m, ∑ j : Fin c, C (u r j • g r) * X ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_eq_C_mul, map_mul]
          ring
      _ = ∑ j : Fin c, ∑ r : Fin m, C (u r j • g r) * X ^ (j : ℕ) := Finset.sum_comm
      _ = ∑ j : Fin c, C (A_hat j) * X ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, ← map_sum, ← hAhat_rep j]
  have hM_deg : ∀ s t : Fin m, (M_mat s t).natDegree ≤ k - 1 := by
    intro s t
    have hlhs : hasseEvalX (s : ℕ) (hasseDeriv (t : ℕ) (∑ r : Fin m, C (g r) * (Q r).map C)) =
        M_mat s t := by
      rw [map_sum, hasseEvalX_finsetSum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, hasseDeriv_map, hasseEvalX_C_mul_map_C]
    have hrhs : hasseEvalX (s : ℕ)
        (hasseDeriv (t : ℕ) (∑ i ∈ Finset.range c, C (B i) * (X - C (X : F[X])) ^ i)) =
        ∑ i ∈ Finset.range c,
          if i - (t : ℕ) ≤ (s : ℕ) then
            (-1 : F[X]) ^ (i - (t : ℕ)) *
              hasseDeriv ((s : ℕ) - (i - (t : ℕ))) (i.choose (t : ℕ) • B i)
          else 0 := by
      rw [map_sum, hasseEvalX_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, hasseDeriv_X_sub_C_pow, ← mul_assoc, ← map_mul,
        show B i * ((i.choose (t : ℕ) : ℕ) : F[X]) = i.choose (t : ℕ) • B i by
          rw [mul_comm, nsmul_eq_mul],
        hasseEvalX_C_mul_X_sub_C_X_pow]
    rw [← hlhs, hPQ_eq, hrhs]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    dsimp only [Function.comp_def]
    split_ifs
    · refine (natDegree_mul_le).trans ?_
      rw [← C_1, ← map_neg, ← map_pow, natDegree_C, zero_add]
      have hnsmul : (i.choose (t : ℕ) • B i).natDegree ≤ (B i).natDegree := by
        rw [nsmul_eq_mul, ← C_eq_natCast]
        exact natDegree_C_mul_le _ _
      exact (natDegree_hasseDeriv_le _ _).trans
        ((Nat.sub_le _ _).trans (hnsmul.trans (hBdeg i hi)))
    · simp
  have hH_deg : (hasseWronskian g).natDegree ≤ c * k := by
    have hsum_deg : (hasseWronskian g).natDegree + (hasseWronskian Q).natDegree =
        M_mat.det.natDegree := by
      rw [hM_det, natDegree_mul hg_wr hQ_wr]
    have hdet_deg :=
      Matrix.natDegree_det_le_of_natDegree_le M_mat (fun _ ↦ k - 1) fun s t ↦ hM_deg s t
    have hm_le : m * (k - 1) ≤ c * k := Nat.mul_le_mul hmc (Nat.sub_le k 1)
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hdet_deg
    omega
  let R_lin : F → (Fin c → F) →ₗ[F] (Fin M → F) := fun α ↦
    { toFun := fun w l ↦ ∑ j : Fin c, (hasseDeriv (l : ℕ) (A_hat j)).eval α * w j
      map_add' := fun u w ↦ by ext l; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a w ↦ by ext l; simp [mul_left_comm a, Finset.mul_sum] }
  have hW_le_ker : ∀ α : F, W ≤ LinearMap.ker (R_lin α) := by
    intro α w hw
    ext l
    simp only [R_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hw0 : ∑ j : Fin c, w j • A_hat j = 0 := hw
    have hev := congrArg (fun p : F[X] ↦ (hasseDeriv (l : ℕ) p).eval α) hw0
    simp only [map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul, map_zero,
      eval_zero] at hev
    simpa [mul_comm] using hev
  let S_col : F → Fin m → (Fin M → F) := fun α r l ↦ (hasseDeriv (l : ℕ) (g r)).eval α
  have hdim' : m + Module.finrank F W = c := hdim
  have hker_eq : ∀ α : F, LinearIndependent F (S_col α) → LinearMap.ker (R_lin α) = W := by
    intro α hcol
    have hcol_range : m ≤ Module.finrank F (LinearMap.range (R_lin α)) := by
      let f : Fin m → LinearMap.range (R_lin α) := fun r ↦
        ⟨R_lin α (Pi.single (e r) 1), Pi.single (e r) 1, rfl⟩
      have hf_eq : (Subtype.val ∘ f) = S_col α := by
        ext r l
        simp [f, S_col, R_lin, g, Pi.single_apply]
      have hf_li : LinearIndependent F f := by
        refine LinearIndependent.of_comp (LinearMap.range (R_lin α)).subtype ?_
        simpa [hf_eq] using hcol
      simpa using hf_li.fintype_card_le_finrank
    have hdim_ker := LinearMap.finrank_range_add_finrank_ker (R_lin α)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_ker
    have hfin_le : Module.finrank F (LinearMap.ker (R_lin α)) ≤ Module.finrank F W := by
      omega
    exact (Submodule.eq_of_le_of_finrank_le (hW_le_ker α) hfin_le).symm
  let S := Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α
  let S_bad := Finset.univ.filter fun α : F ↦ ¬ LinearIndependent F (S_col α)
  let S_mom := Finset.univ.filter fun α : F ↦ (fun j : Fin c ↦ α ^ (j : ℕ)) ∈ W
  have hS_sub : S ⊆ S_bad ∪ S_mom := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hli : LinearIndependent F (S_col α)
    · right
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hker_eq α hli]
      ext l
      simp only [R_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      have hvan : (hasseDeriv (l : ℕ) A).eval α = 0 :=
        (le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hA0).mp hα.2 l l.isLt
      have hexp : (hasseDeriv (l : ℕ) A).eval α =
          ∑ j : Fin c, (hasseDeriv (l : ℕ) (A_hat j)).eval α * α ^ (j : ℕ) := by
        conv_lhs => rw [hA_mon]
        rw [map_sum, eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hltq : (l : ℕ) < q ^ 1 := by
          simpa using l.isLt.trans hMq
        have hpow : (X ^ ((j : ℕ) * q) : F[X]) = ((X : F[X]) ^ (j : ℕ)) ^ (q ^ 1) := by
          rw [pow_one, ← pow_mul]
        rw [hpow, hasseDeriv_mul_pow_char_pow_of_lt _ _ hltq, eval_mul, eval_pow, eval_pow,
          eval_X, pow_one, ← pow_mul, mul_comm (j : ℕ) q, pow_mul, FiniteField.pow_card]
      simpa [hexp] using hvan
    · left
      exact ⟨Finset.mem_univ _, hli⟩
  have hS_bad_card : (S_bad.card : ℝ) ≤ (c : ℝ) / ((M : ℝ) - c + 1) * k := by
    have hmult : ∀ α ∈ S_bad, M - c + 1 ≤ (hasseWronskian g).rootMultiplicity α := by
      intro α hα
      rw [Finset.mem_filter] at hα
      obtain ⟨w, hw_sum, hw0⟩ := Fintype.not_linearIndependent_iff.mp hα.2
      have hdep : ∃ w : Fin m → F, w ≠ 0 ∧
          ∀ l < M, ∑ r : Fin m, (hasseDeriv l (g r)).eval α * w r = 0 := by
        refine ⟨w, Function.ne_iff.mpr (by rcases hw0 with ⟨r, hr⟩; exact ⟨r, hr⟩), fun l hl ↦ ?_⟩
        have hl' := congrFun hw_sum ⟨l, hl⟩
        simpa [S_col, mul_comm] using hl'
      exact le_rootMultiplicity_hasseWronskian_of_mulVec_eq_zero hmc hcM.le hg_wr hdep
    have hnat : S_bad.card * (M - c + 1) ≤ c * k := by
      calc S_bad.card * (M - c + 1)
          = ∑ _ ∈ S_bad, (M - c + 1) := by simp
        _ ≤ ∑ α ∈ S_bad, (hasseWronskian g).rootMultiplicity α :=
          Finset.sum_le_sum hmult
        _ ≤ (hasseWronskian g).natDegree := sum_rootMultiplicity_le_natDegree _ _
        _ ≤ c * k := hH_deg
    have hden_pos : (0 : ℝ) < (M : ℝ) - c + 1 := by
      have : (c : ℝ) < M := Nat.cast_lt.mpr hcM
      linarith
    have hnat_real : (S_bad.card : ℝ) * ((M : ℝ) - c + 1) ≤ (c : ℝ) * k := by
      have hcast : ((M - c + 1 : ℕ) : ℝ) = (M : ℝ) - c + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hcM.le, Nat.cast_one]
      have h1 := (Nat.cast_le (α := ℝ)).mpr hnat
      rwa [Nat.cast_mul, hcast, Nat.cast_mul] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    exact hnat_real
  have hS_mom_card : S_mom.card < c :=
    moment_curve_mem_subspace_card_lt hc1 (by omega) fun α hα ↦ (Finset.mem_filter.mp hα).2
  have hS_le : (S.card : ℝ) ≤ (S_bad.card : ℝ) + (S_mom.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS_sub).trans (Finset.card_union_le S_bad S_mom)
  have hS_mom_real : (S_mom.card : ℝ) ≤ c := by
    exact_mod_cast hS_mom_card.le
  linarith

private lemma wronskian_case_two {F : Type*} [Field F] [Fintype F]
    {A : F[X]} {c k M : ℕ}
    (hA0 : A ≠ 0) (hAdeg : A.natDegree < c * Fintype.card F) (hpdeg : pdeg F A < k)
    (hcM : c < M) (hqk : Fintype.card F ≤ k + c - 2) :
    ((Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α).card : ℝ) ≤
      (c : ℝ) / ((M : ℝ) - c + 1) * k + c := by
  set q := Fintype.card F
  set S := Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α
  have hc1 : 1 ≤ c := by
    by_contra h
    have : c = 0 := by omega
    simp [this] at hAdeg
  have hk1 : 1 ≤ k := by omega
  have hden_pos : (0 : ℝ) < (M : ℝ) - c + 1 := by
    have : (c : ℝ) < M := Nat.cast_lt.mpr hcM
    linarith
  by_cases hMc : M - c + 1 ≤ c
  · have h1 : (1 : ℝ) ≤ (c : ℝ) / ((M : ℝ) - c + 1) := by
      rw [one_le_div hden_pos]
      have hcast : ((M - c + 1 : ℕ) : ℝ) ≤ c := Nat.cast_le.mpr hMc
      rwa [Nat.cast_add, Nat.cast_sub hcM.le, Nat.cast_one] at hcast
    have hk_le : (S.card : ℝ) ≤ k := by
      exact_mod_cast mult_ge_card_le_pdeg_succ hA0 (hAdeg.trans (Nat.mul_lt_mul_of_pos_right hcM
        Fintype.card_pos)) hpdeg
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith
  · have h2cM : 2 * c ≤ M := by omega
    have hSM_lt : S.card * M < c * q :=
      (mult_ge_card_mul_le_natDegree A M).trans_lt hAdeg
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hS_lt_real : (S.card : ℝ) < (c : ℝ) * q / M := by
      rw [lt_div_iff₀ hM_pos]
      exact_mod_cast hSM_lt
    have hqk_real : (q : ℝ) ≤ (k : ℝ) + c - 2 := by
      have h2kc : 2 ≤ k + c := by omega
      have h1 : (q : ℝ) ≤ ((k + c - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hqk
      rwa [Nat.cast_sub h2kc, Nat.cast_add, Nat.cast_ofNat] at h1
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
    have hc_ge1 : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    have h2cM_real : 2 * (c : ℝ) ≤ M := by exact_mod_cast h2cM
    have hdiff : 0 < (M : ℝ) * (q - c + 2) + M * (M - c + 1) - q * (M - c + 1) := by
      have hid :
          (M : ℝ) * (q - c + 2) + M * (M - c + 1) - q * (M - c + 1) =
            (c - 1) * q + M * (M - 2 * c + 3) := by ring
      rw [hid]
      nlinarith
    have hmain : (c : ℝ) * q / M < (c : ℝ) / ((M : ℝ) - c + 1) * k + c := by
      rw [div_mul_eq_mul_div, div_add' _ _ _ hden_pos.ne', div_lt_div_iff₀ hM_pos hden_pos]
      have hk_ge : (q : ℝ) - c + 2 ≤ k := by linarith
      have h1 : (q : ℝ) * ((M : ℝ) - c + 1) < M * k + M * ((M : ℝ) - c + 1) := by nlinarith
      have h2 : (c : ℝ) * q * ((M : ℝ) - c + 1) < ((c : ℝ) * k + c * ((M : ℝ) - c + 1)) * M := by
        nlinarith
      linarith
    exact (hS_lt_real.trans hmain).le

/-- **Wronskian bound of the pseudo-Schwartz-Zippel theorem (`thm:pseudoSZ`)**: for a finite field
`F` of prime cardinality, `A ≠ 0` with `A.natDegree < c * Fintype.card F` and `pdeg F A < k`, and
`c < M < Fintype.card F`, the number of `α : F` with `M ≤ A.rootMultiplicity α` is at most
`(c : ℝ) / ((M : ℝ) - c + 1) * k + c`. -/
theorem mult_ge_card_le_wronskian_bound {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {A : F[X]} {c k M : ℕ}
    (hA0 : A ≠ 0) (hAdeg : A.natDegree < c * Fintype.card F) (hpdeg : pdeg F A < k)
    (hcM : c < M) (hMq : M < Fintype.card F) :
    ((Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α).card : ℝ) ≤
      (c : ℝ) / ((M : ℝ) - c + 1) * k + c := by
  by_cases hkc : k + c - 2 < Fintype.card F
  · exact wronskian_case_one hp hA0 hAdeg hpdeg hcM hMq hkc
  · exact wronskian_case_two hA0 hAdeg hpdeg hcM (not_lt.mp hkc)

/-- **Pseudo-Schwartz-Zippel theorem (`thm:pseudoSZ`)**: for a finite field `F` of prime
cardinality, `A ≠ 0` with `A.natDegree < c * Fintype.card F` and `pdeg F A < k`, and
`c < M < Fintype.card F`, the number of `α : F` with `M ≤ A.rootMultiplicity α` is at most
`min ((c : ℝ) / ((M : ℝ) - c + 1) * k + c) k`. -/
theorem mult_ge_card_le_min {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {A : F[X]} {c k M : ℕ}
    (hA0 : A ≠ 0) (hAdeg : A.natDegree < c * Fintype.card F) (hpdeg : pdeg F A < k)
    (hcM : c < M) (hMq : M < Fintype.card F) :
    ((Finset.univ.filter fun α : F ↦ M ≤ A.rootMultiplicity α).card : ℝ) ≤
      min ((c : ℝ) / ((M : ℝ) - c + 1) * k + c) k := by
  refine le_min (mult_ge_card_le_wronskian_bound hp hA0 hAdeg hpdeg hcM hMq) ?_
  exact_mod_cast mult_ge_card_le_pdeg_succ hA0
    (hAdeg.trans (Nat.mul_lt_mul_of_pos_right hcM Fintype.card_pos)) hpdeg

end PseudoSchwartzZippel

/-! ### Multiplicity code distance (`Section 5.3`) -/

section MultiplicityCode

/-- The `M`-th order Hasse-derivative evaluation map `α ↦ (A^[0](α), ..., A^[M-1](α))` of a
polynomial `A : F[X]` over a finite field `F`. -/
noncomputable def pseudopolyMultEval (F : Type*) [Field F] (M : ℕ)
    (A : F[X]) (α : F) : Fin M → F :=
  fun l : Fin M ↦ (hasseDeriv (l : ℕ) A).eval α

/-- Definitional unfolding of `pseudopolyMultEval`. -/
theorem pseudopolyMultEval_def (F : Type*) [Field F] (M : ℕ) (A : F[X]) (α : F) :
    pseudopolyMultEval F M A α = fun l : Fin M ↦ (hasseDeriv (l : ℕ) A).eval α := by
  funext l
  simp only [pseudopolyMultEval]

/-- Coordinate evaluation of `pseudopolyMultEval`. -/
@[simp]
theorem pseudopolyMultEval_apply (F : Type*) [Field F] (M : ℕ) (A : F[X]) (α : F)
    (l : Fin M) :
    pseudopolyMultEval F M A α l = (hasseDeriv (l : ℕ) A).eval α := by
  simp only [pseudopolyMultEval]

/-- `pseudopolyMultEval` respects subtraction of polynomials. -/
@[simp]
theorem pseudopolyMultEval_sub (F : Type*) [Field F] (M : ℕ) (A B : F[X]) (α : F) :
    pseudopolyMultEval F M (A - B) α =
      pseudopolyMultEval F M A α - pseudopolyMultEval F M B α := by
  ext l
  simp [pseudopolyMultEval_apply]

/-- Minimum distance of the pseudopolynomial multiplicity code: for distinct `A, B : F[X]` over a
prime field `F` with `natDegree < c * q`, `pdeg < k`, and `c < M < q`, the Hamming distance between
`pseudopolyMultEval F M A` and `pseudopolyMultEval F M B` is at least
`(1 - min (k / q) (min (c / (M - c + 1) * (k / q) + c / q) (c / M))) * q`. -/
theorem hammingDist_pseudopolyMultEval_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hp : (Fintype.card F).Prime) {A B : F[X]} {c k M : ℕ}
    (hAB : A ≠ B) (hAdeg : A.natDegree < c * Fintype.card F)
    (hBdeg : B.natDegree < c * Fintype.card F) (hpdegA : pdeg F A < k)
    (hpdegB : pdeg F B < k) (hcM : c < M) (hMq : M < Fintype.card F) :
    (1 - min ((k : ℝ) / Fintype.card F)
        (min ((c : ℝ) / ((M : ℝ) - c + 1) * ((k : ℝ) / Fintype.card F) +
            (c : ℝ) / Fintype.card F)
          ((c : ℝ) / M))) * Fintype.card F ≤
      hammingDist (pseudopolyMultEval F M A) (pseudopolyMultEval F M B) := by
  set q := Fintype.card F
  set D := A - B
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hAB
  have hDdeg : D.natDegree < c * q := (natDegree_sub_le A B).trans_lt (max_lt hAdeg hBdeg)
  have hDpdeg : pdeg F D < k := (pdeg_sub_le F A B).trans_lt (max_lt hpdegA hpdegB)
  set S := Finset.univ.filter fun α : F ↦ M ≤ D.rootMultiplicity α
  have hagree : ∀ α : F,
      pseudopolyMultEval F M A α = pseudopolyMultEval F M B α ↔ α ∈ S := by
    intro α
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ α),
      le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hD0]
    constructor
    · intro h l hl
      have hl' := congrFun h ⟨l, hl⟩
      simp only [pseudopolyMultEval_apply] at hl'
      simp [D, hl']
    · intro h
      ext l
      have hl' := h l.1 l.2
      simp only [D, map_sub, eval_sub, sub_eq_zero] at hl'
      exact hl'
  have hsum_card :
      hammingDist (pseudopolyMultEval F M A) (pseudopolyMultEval F M B) + S.card = q := by
    rw [hammingDist_eq_card_filter_ne]
    have hpart : (Finset.univ.filter fun α : F ↦
        pseudopolyMultEval F M A α ≠ pseudopolyMultEval F M B α) = Finset.univ \ S := by
      ext α
      simp [hagree α]
    rw [hpart, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hSle : S.card ≤ q := by simpa [q] using Finset.card_le_univ S
    omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hS_k : (S.card : ℝ) / q ≤ (k : ℝ) / q := by
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    exact_mod_cast mult_ge_card_le_pdeg_succ hD0
      (hDdeg.trans (Nat.mul_lt_mul_of_pos_right hcM Fintype.card_pos)) hDpdeg
  have hS_wr : (S.card : ℝ) / q ≤
      (c : ℝ) / ((M : ℝ) - c + 1) * ((k : ℝ) / q) + (c : ℝ) / q := by
    have hw := mult_ge_card_le_wronskian_bound hp hD0 hDdeg hDpdeg hcM hMq
    have hdiv := div_le_div_of_nonneg_right hw hq_pos.le
    have heq : ((c : ℝ) / ((M : ℝ) - c + 1) * k + c) / q =
        (c : ℝ) / ((M : ℝ) - c + 1) * ((k : ℝ) / q) + (c : ℝ) / q := by
      ring
    rwa [heq] at hdiv
  have hS_cM : (S.card : ℝ) / q ≤ (c : ℝ) / M := by
    have hM_pos : (0 : ℝ) < M := by
      have : 0 < M := lt_of_le_of_lt (Nat.zero_le c) hcM
      exact Nat.cast_pos.mpr this
    have hSM_lt : S.card * M < c * q := (mult_ge_card_mul_le_natDegree D M).trans_lt hDdeg
    have hSM_real : (S.card : ℝ) * M ≤ (c : ℝ) * q := by exact_mod_cast hSM_lt.le
    rw [div_le_div_iff₀ hq_pos hM_pos]
    exact hSM_real
  have hmin : (S.card : ℝ) / q ≤
      min ((k : ℝ) / q)
        (min ((c : ℝ) / ((M : ℝ) - c + 1) * ((k : ℝ) / q) + (c : ℝ) / q) ((c : ℝ) / M)) :=
    le_min hS_k (le_min hS_wr hS_cM)
  have hdist_real :
      (hammingDist (pseudopolyMultEval F M A) (pseudopolyMultEval F M B) : ℝ) = q - S.card := by
    have hcast :
        (hammingDist (pseudopolyMultEval F M A) (pseudopolyMultEval F M B) : ℝ) + S.card = q := by
      exact_mod_cast hsum_card
    linarith
  rw [hdist_real]
  have hmul := mul_le_mul_of_nonneg_right hmin hq_pos.le
  rw [div_mul_cancel₀ _ hq_pos.ne'] at hmul
  linarith

end MultiplicityCode

end Papers.arxiv_2601_07137
