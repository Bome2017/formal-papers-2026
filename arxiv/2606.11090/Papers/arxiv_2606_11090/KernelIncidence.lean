module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "A short proof of a
   quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over
   $\mathbb{C}$: A simple human exposition", arXiv:2606.11090 (v2),
   https://arxiv.org/abs/2606.11090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousBezoutTheorem
public import Papers.arxiv_2606_11090.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.MvPolynomial.Funext

/-!
# Kernel Adjugate Identities, Ordinary Incidence System, and Bézout Count (Sections 4 & 5)

This module formalizes Section 4 (`\label{sec:kernels}`) and Section 5.1–5.2 (`\label{sec:bezout}`)
of Karthik Sheshadri, *"A short proof of a quadratic lower bound on the border determinantal
complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human exposition"*
(`arXiv:2606.11090v2`):

1. **Jacobi's formula and rank-$1$ adjugate factorization (Section 4.1)**:
   - `pderiv_det_eq_trace_adjugate_mul`, `pderiv_det_affinePencil`, and
     `eval_pderiv_det_affinePencil`: Jacobi's identity
     $\partial_i \det A(x) = \mathrm{tr}(\mathrm{adj}\,A(x) \cdot A_i)$ (Equation (5),
     `\label{eq:jacobi}`, `main.tex:457-458`).
   - `lemma_4_1_adjugate` and `lemma_4_1_adjugate_of_isSmoothZero` (**Lemma 4.1**,
     `\label{lem:adjugate}`, `main.tex:431-444`): at any corank-$1$ point $a$ ($\mathrm{rank}\,A(a)
     = m - 1$), in particular any smooth zero of $f = \det A(x)$, any nonzero left and right kernel
     vectors $u, v$ satisfy $\mathrm{adj}\,A(a) = \lambda v u^{\mathsf T}$ and
     $\partial_i f(a) = \lambda u^{\mathsf T} A_i v$ for some $\lambda \neq 0$.
2. **Hyperplane avoidance, codimension-$1$ reduction, and isolated lifts (Sections 4.2–4.4)**:
   - `exists_forall_dotProduct_ne_zero`: hyperplane avoidance choosing $q, p \in \mathbb{C}^m$
     nonorthogonal to finitely many kernel lines (`main.tex:485-492`).
   - `exists_matrix_ker_eq_span_singleton` and `rightKernel_of_reduced_and_leftKernel`: linear map
     $\Lambda : \mathbb{C}^m \to \mathbb{C}^{m-1}$ with $\ker \Lambda = \mathbb{C} q$ eliminating
     the redundant kernel equation (`main.tex:506-518`).
   - `ordinaryIncidenceSystem` (Equation (7), `\label{eq:incidence}`, `main.tex:524-532`) and
     `lemma_4_2_isolatedLift` (**Lemma 4.2**, `\label{lem:isolatedlift}`, `main.tex:547-551`).
3. **Multihomogeneous Bézout counts for ordinary and symmetric pencils (Sections 5 & 7)**:
   - `theorem_5_1_multihomogeneousBezout` (**Theorem 5.1**, `\label{thm:bezout}`,
     `main.tex:595-605`).
   - `ordinaryBezoutCoeff` ($B(m, N)$, Equation (10), `\label{eq:Bsum}`),
     `multihomogBezoutBound_ordinaryIncidence_eq` (Equations (9)–(10)), and
     `proposition_5_2_detCount` (**Proposition 5.2**, `\label{prop:detcount}`, `main.tex:673-678`).
   - `symmetricIncidenceSystem` (Equation (12), `\label{eq:symincidence}`, `main.tex:816-824`),
     `symmetric_isolatedLift`, `multihomogBezoutBound_symmetricIncidence_eq`, and
     `symmetric_detCount` ($|S| \le 2^{N-2}\binom{m}{N-1}$, `main.tex:835-838`).
-/

public section

namespace Papers.arxiv_2606_11090

open Matrix MvPolynomial PaperLib PaperLib.AlgebraicGeometry
open scoped Topology

/-! ### 1. Jacobi's formula and Lemma 4.1 (Section 4.1) -/

section JacobiAndAdjugate

private lemma pderiv_finset_prod {K σ α : Type*} [CommRing K] [DecidableEq α] (s : Finset α)
    (f : α → MvPolynomial σ K) (i : σ) :
    pderiv i (∏ a ∈ s, f a) = ∑ j ∈ s, pderiv i (f j) * ∏ a ∈ s.erase j, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, pderiv_mul, ih, Finset.sum_insert hb, Finset.erase_insert hb,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb : j ≠ b := fun h ↦ hb (h ▸ hj)
    rw [Finset.erase_insert_of_ne hjb.symm,
      Finset.prod_insert (fun h ↦ hb (Finset.mem_of_mem_erase h))]
    ring

/-- **Algebraic Jacobi formula for multivariate polynomial matrices**: over any commutative ring
`K`, for `M : Matrix (Fin m) (Fin m) (MvPolynomial σ K)`,
$\partial_i \det M = \mathrm{tr}(\mathrm{adj}\,M \cdot \partial_i M)$ (`main.tex:457-468`). -/
theorem pderiv_det_eq_trace_adjugate_mul {K σ : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) (i : σ) :
    pderiv i M.det = (M.adjugate * M.map (pderiv i)).trace := by
  have hsum :
      pderiv i M.det =
        ∑ π : Equiv.Perm (Fin m),
          ∑ j : Fin m,
            (↑↑(Equiv.Perm.sign π) : MvPolynomial σ K) *
              (pderiv i (M (π j) j) * ∏ k ∈ Finset.univ.erase j, M (π k) k) := by
    rw [Matrix.det_apply', map_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← zsmul_eq_mul, map_zsmul, pderiv_finset_prod, zsmul_eq_mul, Finset.mul_sum]
  rw [hsum, Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcram :
      (∑ π : Equiv.Perm (Fin m),
          (↑↑(Equiv.Perm.sign π) : MvPolynomial σ K) *
            (pderiv i (M (π j) j) * ∏ k ∈ Finset.univ.erase j, M (π k) k)) =
        M.cramer (fun r ↦ pderiv i (M r j)) j := by
    rw [Matrix.cramer_apply, Matrix.det_apply']
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]
  rw [hcram]
  have hcol_sum :
      (fun r : Fin m ↦ pderiv i (M r j)) =
        ∑ r : Fin m, pderiv i (M r j) • Pi.single r (1 : MvPolynomial σ K) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hcol_sum, map_sum, Finset.sum_apply, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
  have hadj_cram : M.cramer (Pi.single r 1) j = M.adjugate j r := by
    rw [← Matrix.transpose_apply M.adjugate r j, Matrix.adjugate_transpose, Matrix.adjugate_def,
      Matrix.of_apply, Matrix.transpose_transpose]
  rw [hadj_cram, mul_comm]

/-- **Jacobi's formula for affine-linear matrix pencils (Equation (5), `main.tex:457-458`)**:
$\partial_i \det A(X) = \mathrm{tr}(\mathrm{adj}\,A(X) \cdot A_i)$. -/
theorem pderiv_det_affinePencil {K : Type*} [CommRing K] {N m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) K) (A : Fin N → Matrix (Fin m) (Fin m) K) (i : Fin N) :
    pderiv i (affinePencil A₀ A).det =
      ((affinePencil A₀ A).adjugate * (A i).map C).trace := by
  rw [pderiv_det_eq_trace_adjugate_mul]
  congr 2
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.map_apply, Matrix.map_apply, affinePencil_apply, map_add, pderiv_C, zero_add,
    map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [pderiv_X_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- **Pointwise Jacobi formula for affine-linear matrix pencils (Equation (5), `main.tex:457`)**:
$\partial_i f(a) = \mathrm{tr}(\mathrm{adj}\,A(a) \cdot A_i)$. -/
theorem eval_pderiv_det_affinePencil {K : Type*} [CommRing K] {N m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) K) (A : Fin N → Matrix (Fin m) (Fin m) K) (i : Fin N)
    (a : Fin N → K) :
    eval a (pderiv i (affinePencil A₀ A).det) =
      ((affinePencilEval A₀ A a).adjugate * A i).trace := by
  rw [pderiv_det_affinePencil, Matrix.trace, Matrix.trace, map_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul]
  have hadj :
      ∀ r c : Fin m,
        eval a ((affinePencil A₀ A).adjugate r c) = (affinePencilEval A₀ A a).adjugate r c := by
    intro r c
    have hpen : (MvPolynomial.eval a).mapMatrix (affinePencil A₀ A) = affinePencilEval A₀ A a := by
      ext r' c'
      simp [affinePencilEval_apply, affinePencil_apply, mul_comm]
    have hmat := RingHom.map_adjugate (MvPolynomial.eval a) (affinePencil A₀ A)
    rw [hpen] at hmat
    simpa using congr($hmat r c)
  simp [hadj]

private lemma det_eq_zero_iff_rank_lt {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} :
    A.det = 0 ↔ A.rank < m := by
  have hle : A.rank ≤ m := by simpa using A.rank_le_card_width
  constructor
  · intro h0
    by_contra hge
    have heq : A.rank = Fintype.card (Fin m) := by simp; omega
    obtain ⟨B, hAB⟩ := exists_mul_eq_one_of_rank_eq_card heq
    have h1 : (A * B).det = 1 := by rw [hAB, det_one]
    rw [det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hlt
    by_contra hne
    have heq : A.rank = m := by simpa using Matrix.rank_of_det_ne_zero hne
    omega

private lemma adjugate_eq_zero_of_rank_add_two_le {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.rank + 2 ≤ m) :
    A.adjugate = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  ext i j
  rw [Matrix.zero_apply, adjugate_fin_succ_eq_det_submatrix]
  have hdet : (A.submatrix j.succAbove i.succAbove).det = 0 := by
    by_contra hne
    have hr1 : r = (A.submatrix j.succAbove i.succAbove).rank := by
      simpa using (Matrix.rank_of_det_ne_zero hne).symm
    have hr2 : (A.submatrix j.succAbove i.succAbove).rank ≤ A.rank :=
      Matrix.rank_submatrix_le A j.succAbove i.succAbove
    omega
  rw [hdet, mul_zero]

private lemma exists_det_submatrix_succAbove_ne_zero {K : Type*} [Field K] {r : ℕ}
    (D : Matrix (Fin r) (Fin (r + 1)) K) (hD : D.rank = r) :
    ∃ j : Fin (r + 1), (D.submatrix id j.succAbove).det ≠ 0 := by
  have hbal := D.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hD, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
  have hker1 : Module.finrank K (LinearMap.ker D.mulVecLin) = 1 := by omega
  let b : Module.Basis (Fin 1) K (LinearMap.ker D.mulVecLin) :=
    (Module.finBasis K (LinearMap.ker D.mulVecLin)).reindex (finCongr hker1)
  let v : Fin (r + 1) → K := (b 0 : Fin (r + 1) → K)
  have hv_ne : v ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero 0)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
  refine ⟨j, fun hdet0 ↦ ?_⟩
  have hlt : (D.submatrix id j.succAbove).rank < r := det_eq_zero_iff_rank_lt.mp hdet0
  have hbal' := (D.submatrix id j.succAbove).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal'
  have hker_ne : LinearMap.ker (D.submatrix id j.succAbove).mulVecLin ≠ ⊥ :=
    Submodule.finrank_eq_zero.not.mp (by omega)
  obtain ⟨w_sub, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let w' : Fin (r + 1) → K := j.insertNth 0 w_sub
  have hw'_ker : w' ∈ LinearMap.ker D.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext a
    rw [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_succAbove _ j]
    simp only [w', Fin.insertNth_apply_same, mul_zero, zero_add, Fin.insertNth_apply_succAbove]
    have ha := congrFun hw_mem a
    simpa [mulVec, dotProduct] using ha
  have hrepr := b.sum_repr ⟨w', hw'_ker⟩
  rw [Fin.sum_univ_one] at hrepr
  let c : K := b.repr ⟨w', hw'_ker⟩ 0
  have hw'_eq : c • v = w' := congrArg Subtype.val hrepr
  have hcj : c * v j = 0 := by
    have h1 := congrFun hw'_eq j
    simpa [w', Pi.smul_apply, smul_eq_mul] using h1
  have hc0 : c = 0 := (mul_eq_zero.mp hcj).resolve_right hj
  rw [hc0, zero_smul] at hw'_eq
  apply hw_ne
  ext k
  have hk := congrFun hw'_eq.symm (j.succAbove k)
  simpa [w'] using hk

private lemma adjugate_ne_zero_of_rank_add_one_eq {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.rank + 1 = m) :
    A.adjugate ≠ 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨A.rank, hA.symm⟩
  have hAr : A.rank = r := by omega
  obtain ⟨C₀, D₀, hCD₀⟩ := A.exists_eq_mul_rank
  let e : Fin A.rank ≃ Fin r := finCongr hAr
  let C : Matrix (Fin (r + 1)) (Fin r) K := C₀.submatrix id e.symm
  let D : Matrix (Fin r) (Fin (r + 1)) K := D₀.submatrix e.symm id
  have hCD : A = C * D := by
    rw [hCD₀]
    ext a b
    simp [C, D, Matrix.mul_apply, ← e.symm.sum_comp]
  have hDrank : D.rank = r := by
    refine le_antisymm (by simpa using D.rank_le_card_height) ?_
    calc
      r = A.rank := hAr.symm
      _ = (C * D).rank := by rw [hCD]
      _ ≤ D.rank := rank_mul_le_right C D
  have hCT_rank : Cᵀ.rank = r := by
    rw [rank_transpose]
    refine le_antisymm (by simpa using C.rank_le_card_width) ?_
    calc
      r = A.rank := hAr.symm
      _ = (C * D).rank := by rw [hCD]
      _ ≤ C.rank := rank_mul_le_left C D
  obtain ⟨j, hj⟩ := exists_det_submatrix_succAbove_ne_zero D hDrank
  obtain ⟨i, hi⟩ := exists_det_submatrix_succAbove_ne_zero Cᵀ hCT_rank
  have hi' : (C.submatrix i.succAbove id).det ≠ 0 := by
    have htr : (Cᵀ.submatrix id i.succAbove) = (C.submatrix i.succAbove id)ᵀ := rfl
    rwa [htr, det_transpose] at hi
  have hsub : A.submatrix i.succAbove j.succAbove =
      C.submatrix i.succAbove id * D.submatrix id j.succAbove := by
    rw [hCD]
    ext a b
    simp [Matrix.mul_apply]
  intro hadj0
  have hji : A.adjugate j i = 0 := by rw [hadj0, Matrix.zero_apply]
  rw [adjugate_fin_succ_eq_det_submatrix, hsub, det_mul] at hji
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero hi' hj) hji

/-- Over a field `K`, any `m × m` matrix `A` with `A.det = 0` and `A.adjugate ≠ 0` has corank `1`
(`A.rank + 1 = m`). -/
theorem rank_add_one_eq_of_det_eq_zero_and_adjugate_ne_zero {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hdet : A.det = 0) (hadj : A.adjugate ≠ 0) :
    A.rank + 1 = m := by
  have hlt : A.rank < m := det_eq_zero_iff_rank_lt.mp hdet
  have hnot_two : ¬(A.rank + 2 ≤ m) := fun htwo ↦
    hadj (adjugate_eq_zero_of_rank_add_two_le htwo)
  omega

/-- Over a field `K`, if `M : Matrix (Fin m) (Fin m) K` satisfies `M.rank + 1 = m`, then its right
kernel is `1`-dimensional and every vector `v` with `M *ᵥ v = 0` is a scalar multiple of any
nonzero `v₀` with `M *ᵥ v₀ = 0`. -/
theorem exists_eq_smul_of_mulVec_eq_zero_of_rank_add_one_eq {K : Type*} [Field K] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) K} (hrank : M.rank + 1 = m) {v₀ v : Fin m → K}
    (hv₀_ne : v₀ ≠ 0) (hv₀_ker : M *ᵥ v₀ = 0) (hv_ker : M *ᵥ v = 0) :
    ∃ c : K, v = c • v₀ := by
  have hbal := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
  have hspan : Submodule.span K ({v₀} : Set (Fin m → K)) = LinearMap.ker M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hv₀_ker
    · rw [finrank_span_singleton hv₀_ne]
      omega
  have hmem : v ∈ Submodule.span K ({v₀} : Set (Fin m → K)) := by
    rw [hspan]
    exact hv_ker
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- At any smooth zero $a$ of $f = \det A(X)$ over a field `K`, $\mathrm{rank}\,A(a) + 1 = m$
(`main.tex:442-444` and `main.tex:470-474`). -/
theorem rank_affinePencilEval_of_isSmoothZero {K : Type*} [Field K] {N m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) K) (A : Fin N → Matrix (Fin m) (Fin m) K) {a : Fin N → K}
    (hsmooth : IsSmoothZero (affinePencil A₀ A).det a) :
    (affinePencilEval A₀ A a).rank + 1 = m := by
  rcases hsmooth with ⟨hdet0, i₀, hderiv_ne⟩
  rw [eval_det_affinePencil] at hdet0
  have hadj_ne : (affinePencilEval A₀ A a).adjugate ≠ 0 := by
    intro hadj0
    apply hderiv_ne
    rw [eval_pderiv_det_affinePencil, hadj0, zero_mul, Matrix.trace_zero]
  exact rank_add_one_eq_of_det_eq_zero_and_adjugate_ne_zero hdet0 hadj_ne

private lemma exists_adjugate_eq_smul_vecMulVec_of_kernels {K : Type*} [Field K] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) K} (hrank : M.rank + 1 = m) {u v : Fin m → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hu_ker : Mᵀ *ᵥ u = 0) (hv_ker : M *ᵥ v = 0) :
    ∃ lam : K, lam ≠ 0 ∧ M.adjugate = lam • Matrix.vecMulVec v u := by
  have hdet : M.det = 0 := det_eq_zero_iff_rank_lt.mpr (by omega)
  have hadj : M.adjugate ≠ 0 := adjugate_ne_zero_of_rank_add_one_eq hrank
  have hbal := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
  have hker1 : Module.finrank K (LinearMap.ker M.mulVecLin) = 1 := by omega
  have hspan_v : Submodule.span K ({v} : Set (Fin m → K)) = LinearMap.ker M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hv_ker
    · rw [hker1, finrank_span_singleton hv]
  have hcol : ∀ j : Fin m, ∃ wj : K, (fun i ↦ M.adjugate i j) = wj • v := fun j ↦ by
    have hmem : (fun i ↦ M.adjugate i j) ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext r
      have hmul : (M * M.adjugate) r j = 0 := by
        rw [mul_adjugate, hdet, zero_smul, Matrix.zero_apply]
      simpa [mulVec, dotProduct, Matrix.mul_apply] using hmul
    rw [← hspan_v, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨wj, hwj⟩
    exact ⟨wj, hwj.symm⟩
  choose w hw using hcol
  have hadj_vw : M.adjugate = Matrix.vecMulVec v w := by
    ext i j
    have hij := congrFun (hw j) i
    simpa [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hij
  have hw_ne : w ≠ 0 := fun hw0 ↦ hadj (by simp [hadj_vw, hw0])
  obtain ⟨i₀, hvi₀⟩ := Function.ne_iff.mp hv
  have hw_ker : Mᵀ *ᵥ w = 0 := by
    ext k
    have hmul0 : (M.adjugate * M) i₀ k = 0 := by
      rw [adjugate_mul, hdet, zero_smul, Matrix.zero_apply]
    rw [hadj_vw, Matrix.mul_apply] at hmul0
    have hfact : (∑ j : Fin m, vecMulVec v w i₀ j * M j k) = v i₀ * (Mᵀ *ᵥ w) k := by
      simp only [vecMulVec_apply, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left hvi₀
  have hbal_tr := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, rank_transpose, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    at hbal_tr
  have hker1_tr : Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = 1 := by omega
  have hspan_u : Submodule.span K ({u} : Set (Fin m → K)) = LinearMap.ker Mᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hu_ker
    · rw [hker1_tr, finrank_span_singleton hu]
  have hw_mem : w ∈ Submodule.span K ({u} : Set (Fin m → K)) := by
    rw [hspan_u]
    exact hw_ker
  rw [Submodule.mem_span_singleton] at hw_mem
  rcases hw_mem with ⟨lam, hlam⟩
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hw_ne (by simp [← hlam, h0])
  refine ⟨lam, hlam_ne, ?_⟩
  ext i j
  rw [hadj_vw, ← hlam]
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Corank-one outer-product factorization**: over a field `K`, if
`M : Matrix (Fin m) (Fin m) K` satisfies `M.rank + 1 = m`, there exist nonzero vectors
`v₀, u₀ : Fin m → K` with `M *ᵥ v₀ = 0`, `Mᵀ *ᵥ u₀ = 0`, and
`M.adjugate = vecMulVec v₀ u₀`. -/
theorem exists_adjugate_eq_vecMulVec_of_rank_add_one_eq {K : Type*} [Field K] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) K} (hrank : M.rank + 1 = m) :
    ∃ v₀ u₀ : Fin m → K,
      v₀ ≠ 0 ∧ u₀ ≠ 0 ∧ M *ᵥ v₀ = 0 ∧ Mᵀ *ᵥ u₀ = 0 ∧ M.adjugate = Matrix.vecMulVec v₀ u₀ := by
  have hbal := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := Submodule.finrank_eq_zero.not.mp (by omega)
  obtain ⟨v₀, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hbal_tr := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, rank_transpose, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    at hbal_tr
  have hker_tr_ne : LinearMap.ker Mᵀ.mulVecLin ≠ ⊥ := Submodule.finrank_eq_zero.not.mp (by omega)
  obtain ⟨u', hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_tr_ne
  obtain ⟨lam, hlam_ne, hadj⟩ :=
    exists_adjugate_eq_smul_vecMulVec_of_kernels hrank hu_ne hv_ne hu_mem hv_mem
  refine ⟨v₀, lam • u', hv_ne, smul_ne_zero hlam_ne hu_ne, hv_mem, ?_, ?_⟩
  · rw [mulVec_smul, show Mᵀ *ᵥ u' = 0 from hu_mem, smul_zero]
  · rw [hadj, vecMulVec_smul]

/-- **Symmetric corank-one adjugate factorization**: over a field `K`, if a symmetric matrix
`M : Matrix (Fin m) (Fin m) K` satisfies `M.rank + 1 = m`, there exist `u₀ ≠ 0` in `ker M` and
`c₀ ≠ 0` such that `M.adjugate = c₀ • vecMulVec u₀ u₀` (`main.tex:807-810`). -/
theorem isSymm_exists_adjugate_eq_smul_vecMulVec_self {K : Type*} [Field K] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) K} (hM : M.IsSymm) (hrank : M.rank + 1 = m) :
    ∃ (u₀ : Fin m → K) (c₀ : K),
      u₀ ≠ 0 ∧ c₀ ≠ 0 ∧ M *ᵥ u₀ = 0 ∧ M.adjugate = c₀ • Matrix.vecMulVec u₀ u₀ := by
  have hbal := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := Submodule.finrank_eq_zero.not.mp (by omega)
  obtain ⟨u₀, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu_ker : M *ᵥ u₀ = 0 := hu_mem
  have hu_tr : Mᵀ *ᵥ u₀ = 0 := by rwa [hM.eq]
  obtain ⟨c₀, hc₀, hadj⟩ :=
    exists_adjugate_eq_smul_vecMulVec_of_kernels hrank hu_ne hu_ne hu_tr hu_ker
  exact ⟨u₀, c₀, hu_ne, hc₀, hu_ker, hadj⟩

private lemma trace_smul_vecMulVec_mul {K : Type*} [CommRing K] {m : ℕ} (lam : K)
    (v u : Fin m → K) (B : Matrix (Fin m) (Fin m) K) :
    ((lam • Matrix.vecMulVec v u) * B).trace = lam * (u ⬝ᵥ (B *ᵥ v)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Lemma 4.1 (`\label{lem:adjugate}`, `main.tex:431-444`)**: let $f = \det A(X)$ over a field
`K`. Suppose $\mathrm{rank}\,A(a) + 1 = m$. For any nonzero left and right kernel vectors
$u, v \in K^m$ at $a$ ($A(a)^{\mathsf T} u = 0$ and $A(a) v = 0$), there exists $\lambda \neq 0$
such that $\mathrm{adj}\,A(a) = \lambda v u^{\mathsf T}$ and
$\partial_i f(a) = \lambda u^{\mathsf T} A_i v$ for every `i : Fin N`. -/
theorem lemma_4_1_adjugate {K : Type*} [Field K] {N m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) K) (A : Fin N → Matrix (Fin m) (Fin m) K) {a : Fin N → K}
    (hrank : (affinePencilEval A₀ A a).rank + 1 = m) {u v : Fin m → K}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hu_ker : (affinePencilEval A₀ A a)ᵀ *ᵥ u = 0)
    (hv_ker : affinePencilEval A₀ A a *ᵥ v = 0) :
    ∃ lam : K, lam ≠ 0 ∧
      (affinePencilEval A₀ A a).adjugate = lam • Matrix.vecMulVec v u ∧
      ∀ i : Fin N, eval a (pderiv i (affinePencil A₀ A).det) = lam * (u ⬝ᵥ (A i *ᵥ v)) := by
  obtain ⟨lam, hlam_ne, hadj⟩ :=
    exists_adjugate_eq_smul_vecMulVec_of_kernels hrank hu hv hu_ker hv_ker
  refine ⟨lam, hlam_ne, hadj, fun i ↦ ?_⟩
  rw [eval_pderiv_det_affinePencil, hadj, trace_smul_vecMulVec_mul]

/-- Smooth-zero specialization of **Lemma 4.1** (`main.tex:442-444`): whenever $f(a) = 0$ and
$\nabla f(a) \neq 0$ for $f = \det A(X)$, $\mathrm{rank}\,A(a) + 1 = m$ holds automatically and
Lemma 4.1 applies. -/
theorem lemma_4_1_adjugate_of_isSmoothZero {K : Type*} [Field K] {N m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) K) (A : Fin N → Matrix (Fin m) (Fin m) K) {a : Fin N → K}
    (hsmooth : IsSmoothZero (affinePencil A₀ A).det a) {u v : Fin m → K}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hu_ker : (affinePencilEval A₀ A a)ᵀ *ᵥ u = 0)
    (hv_ker : affinePencilEval A₀ A a *ᵥ v = 0) :
    (affinePencilEval A₀ A a).rank + 1 = m ∧
      ∃ lam : K, lam ≠ 0 ∧
        (affinePencilEval A₀ A a).adjugate = lam • Matrix.vecMulVec v u ∧
        ∀ i : Fin N, eval a (pderiv i (affinePencil A₀ A).det) = lam * (u ⬝ᵥ (A i *ᵥ v)) := by
  have hrank := rank_affinePencilEval_of_isSmoothZero A₀ A hsmooth
  exact ⟨hrank, lemma_4_1_adjugate A₀ A hrank hu hv hu_ker hv_ker⟩

end JacobiAndAdjugate

/-! ### 2. Hyperplane avoidance and redundant-equation removal (Sections 4.2 & 4.3) -/

section HyperplaneAndRedundancy

/-- **Hyperplane avoidance over $\mathbb{C}$ (`main.tex:485-492`)**: for any finite family of
nonzero vectors $\{w_s\}_{s \in S} \subset \mathbb{C}^m$, there exists $q \in \mathbb{C}^m$ such
that $w_s \cdot q \neq 0$ for all $s \in S$. -/
theorem exists_forall_dotProduct_ne_zero {ι : Type*} {m : ℕ} (S : Finset ι)
    (w : ι → Fin m → ℂ) (hw : ∀ s ∈ S, w s ≠ 0) :
    ∃ q : Fin m → ℂ, ∀ s ∈ S, w s ⬝ᵥ q ≠ 0 := by
  let L : ι → MvPolynomial (Fin m) ℂ := fun s ↦ ∑ j : Fin m, C (w s j) * X j
  have hL_ne : ∀ s ∈ S, L s ≠ 0 := fun s hs ↦ by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hw s hs)
    intro h0
    have hc : (L s).coeff (Finsupp.single j₀ 1) = 0 := by rw [h0]; simp
    simp only [L, coeff_sum, C_mul_X_eq_monomial, coeff_monomial] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · simp only [↓reduceIte] at hc
      exact hj₀ (by simp [hc])
    · intro j _ hjj₀
      have hne : Finsupp.single j 1 ≠ Finsupp.single j₀ 1 := by
        intro hsingle
        have hv := DFunLike.congr_fun hsingle j
        simp [Finsupp.single_eq_of_ne hjj₀] at hv
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ j₀)).elim
  have hprod_ne : (∏ s ∈ S, L s) ≠ 0 := Finset.prod_ne_zero_iff.mpr hL_ne
  obtain ⟨q, hq⟩ := MvPolynomial.exists_eval_ne_zero hprod_ne
  refine ⟨q, fun s hs hdot ↦ hq ?_⟩
  rw [map_prod]
  refine Finset.prod_eq_zero hs ?_
  simpa [L, dotProduct] using hdot

/-- **Codimension-$1$ projection matrix (`main.tex:506-510`)**: for `1 ≤ m` and any nonzero
$q \in \mathbb{C}^m$, there exists $\Lambda \in M_{(m-1)\times m}(\mathbb{C})$ whose right kernel
is exact line $\mathbb{C} q$: $\Lambda y = 0 \iff \exists c \in \mathbb{C},\, y = c q$. -/
theorem exists_matrix_ker_eq_span_singleton {m : ℕ} (hm : 1 ≤ m) {q : Fin m → ℂ} (hq : q ≠ 0) :
    ∃ Λ : Matrix (Fin (m - 1)) (Fin m) ℂ,
      ∀ y : Fin m → ℂ, Λ *ᵥ y = 0 ↔ ∃ c : ℂ, y = c • q := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hq
  let Λ : Matrix (Fin d) (Fin (d + 1)) ℂ :=
    Matrix.of fun r k ↦
      if k = k₀.succAbove r then q k₀
      else if k = k₀ then -q (k₀.succAbove r)
      else 0
  have hmul : ∀ (y : Fin (d + 1) → ℂ) (r : Fin d),
      (Λ *ᵥ y) r = q k₀ * y (k₀.succAbove r) - q (k₀.succAbove r) * y k₀ := fun y r ↦ by
    simp only [Λ, mulVec, dotProduct, of_apply]
    have hne : k₀.succAbove r ≠ k₀ := Fin.succAbove_ne k₀ r
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (k₀.succAbove r))]
    have hk₀_mem : k₀ ∈ Finset.univ.erase (k₀.succAbove r) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₀⟩
    rw [← Finset.add_sum_erase _ _ hk₀_mem]
    have hrest :
        (∑ x ∈ (Finset.univ.erase (k₀.succAbove r)).erase k₀,
            (if x = k₀.succAbove r then q k₀ else if x = k₀ then -q (k₀.succAbove r) else 0) *
              y x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ k₀ := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ k₀.succAbove r := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx1, hx2]
    rw [hrest, add_zero]
    have hne' : k₀ ≠ k₀.succAbove r := hne.symm
    simp only [↓reduceIte, hne']
    ring
  refine ⟨Λ, fun y ↦ ?_⟩
  constructor
  · intro hy
    refine ⟨y k₀ * (q k₀)⁻¹, ?_⟩
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = k₀
    · subst hk
      rw [inv_mul_cancel_right₀ hk₀]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
      have hr : (Λ *ᵥ y) r = 0 := by
        rw [hy]
        rfl
      rw [hmul, sub_eq_zero] at hr
      calc
        y (k₀.succAbove r) = (q k₀)⁻¹ * (q k₀ * y (k₀.succAbove r)) := by
          rw [inv_mul_cancel_left₀ hk₀]
        _ = (q k₀)⁻¹ * (q (k₀.succAbove r) * y k₀) := by rw [hr]
        _ = y k₀ * (q k₀)⁻¹ * q (k₀.succAbove r) := by ring
  · rintro ⟨c, rfl⟩
    ext r
    rw [hmul, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **Redundant-equation recovery (`main.tex:511-518`)**: if $\Lambda$ has kernel $\mathbb{C} q$,
$M^{\mathsf T} u = 0$, $u \cdot q = 1$, and $\Lambda (M v) = 0$, then $M v = 0$. -/
theorem rightKernel_of_reduced_and_leftKernel {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    {q u v : Fin m → ℂ} {Λ : Matrix (Fin (m - 1)) (Fin m) ℂ}
    (hΛ : ∀ y : Fin m → ℂ, Λ *ᵥ y = 0 ↔ ∃ c : ℂ, y = c • q)
    (hu_ker : Mᵀ *ᵥ u = 0) (huq : u ⬝ᵥ q = 1) (hred : Λ *ᵥ (M *ᵥ v) = 0) :
    M *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := (hΛ (M *ᵥ v)).mp hred
  have hleft : u ⬝ᵥ (M *ᵥ v) = 0 := by
    have htr : u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
      simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [htr, hu_ker, zero_dotProduct]
  have hright : u ⬝ᵥ (M *ᵥ v) = c := by
    rw [hc, dotProduct_smul, smul_eq_mul, huq, mul_one]
  have hc0 : c = 0 := hright.symm.trans hleft
  simp [hc, hc0]

end HyperplaneAndRedundancy

/-! ### 3. Ordinary kernel incidence system, Lemma 4.2, Theorem 5.1, and Proposition 5.2 -/

section OrdinaryIncidence

/-- The `3`-group variable index type `(x, u, v) ∈ ℂ^N × ℂ^m × ℂ^m` for the ordinary incidence
system (Equation (7), `main.tex:523-535`). -/
abbrev OrdinaryIncidenceVar (N m : ℕ) : Type :=
  Σ l : Fin 3, Fin (![N, m, m] l)

/-- Packs `(x, u, v) ∈ ℂ^N × ℂ^m × ℂ^m` into an assignment `OrdinaryIncidenceVar N m → ℂ`. -/
def mkOrdinaryTriple {N m : ℕ} (x : Fin N → ℂ) (u v : Fin m → ℂ) :
    OrdinaryIncidenceVar N m → ℂ
  | ⟨0, i⟩ => x i
  | ⟨1, j⟩ => u j
  | ⟨2, k⟩ => v k

/-- Extracts the first coordinate block $x \in \mathbb{C}^N$ from `OrdinaryIncidenceVar N m → ℂ`. -/
def ordX {N m : ℕ} (z : OrdinaryIncidenceVar N m → ℂ) : Fin N → ℂ := fun i ↦ z ⟨0, i⟩

private def ordU {N m : ℕ} (z : OrdinaryIncidenceVar N m → ℂ) : Fin m → ℂ := fun j ↦ z ⟨1, j⟩
private def ordV {N m : ℕ} (z : OrdinaryIncidenceVar N m → ℂ) : Fin m → ℂ := fun k ↦ z ⟨2, k⟩

private lemma mkOrdinaryTriple_eta {N m : ℕ} (z : OrdinaryIncidenceVar N m → ℂ) :
    mkOrdinaryTriple (ordX z) (ordU z) (ordV z) = z := by
  ext ⟨l, idx⟩
  fin_cases l <;> rfl

/-- The $(N + 2m)$-equation index type for the ordinary incidence system (Equation (7),
`main.tex:524-537`): three linear normalization equations (`x_{N-2} - 1`, `uᵀ q - 1`, `pᵀ v - 1`)
followed by `m` left-kernel equations, `m - 1` reduced right-kernel equations, and `N - 2`
derivative bilinear equations. -/
abbrev OrdinaryIncidenceEqn (N m : ℕ) : Type :=
  Option (Option (Option (Fin m ⊕ Fin (m - 1) ⊕ Fin (N - 2))))

private noncomputable def ordPencilEntry {N m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (r c : Fin m) :
    MvPolynomial (OrdinaryIncidenceVar N m) ℂ :=
  C (A₀ r c) + ∑ i : Fin N, C (A i r c) * X ⟨0, i⟩

private lemma eval_ordPencilEntry {N m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (r c : Fin m) (z : OrdinaryIncidenceVar N m → ℂ) :
    eval z (ordPencilEntry A₀ A r c) = affinePencilEval A₀ A (ordX z) r c := by
  simp [ordPencilEntry, affinePencilEval_apply, ordX, mul_comm]

private lemma isMultidegreeBounded_ordPencilEntry {N m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (r c : Fin m) :
    IsMultidegreeBounded (r := ![N, m, m]) (Pi.single (0 : Fin 3) 1)
      (ordPencilEntry A₀ A r c) := by
  refine (isMultidegreeBounded_C (r := ![N, m, m]) _ _).add
    (IsMultidegreeBounded.sum (r := ![N, m, m]) _ _ fun i _ ↦ ?_)
  exact (isMultidegreeBounded_X (r := ![N, m, m]) (0 : Fin 3) i).C_mul _

/-- The $(N + 2m)$-equation ordinary incidence polynomial system (Equation (7),
`\label{eq:incidence}`, `main.tex:524-532`). -/
noncomputable def ordinaryIncidenceSystem {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (α : ℂ)
    (q p : Fin m → ℂ) (Λ : Matrix (Fin (m - 1)) (Fin m) ℂ) :
    OrdinaryIncidenceEqn N m → MvPolynomial (OrdinaryIncidenceVar N m) ℂ
  | none => X ⟨0, ⟨N - 2, by dsimp; omega⟩⟩ - 1
  | some none => (∑ j : Fin m, C (q j) * X ⟨1, j⟩) - 1
  | some (some none) => (∑ k : Fin m, C (p k) * X ⟨2, k⟩) - 1
  | some (some (some (Sum.inl c))) =>
      ∑ r : Fin m, X ⟨1, r⟩ * ordPencilEntry A₀ A r c
  | some (some (some (Sum.inr (Sum.inl s)))) =>
      ∑ r : Fin m, C (Λ s r) * ∑ c : Fin m, ordPencilEntry A₀ A r c * X ⟨2, c⟩
  | some (some (some (Sum.inr (Sum.inr i)))) =>
      let B := A ⟨i.1, by have := i.2; omega⟩ - α • A ⟨N - 2, by omega⟩
      ∑ r : Fin m, ∑ c : Fin m, C (B r c) * (X ⟨1, r⟩ * X ⟨2, c⟩)

private lemma eval_ordinaryIncidenceSystem_eq_zero_iff {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (α : ℂ)
    (q p : Fin m → ℂ) (Λ : Matrix (Fin (m - 1)) (Fin m) ℂ)
    (z : OrdinaryIncidenceVar N m → ℂ) :
    (∀ eq : OrdinaryIncidenceEqn N m,
        eval z (ordinaryIncidenceSystem hN A₀ A α q p Λ eq) = 0) ↔
      ordX z ⟨N - 2, by omega⟩ = 1 ∧
        ordU z ⬝ᵥ q = 1 ∧
        p ⬝ᵥ ordV z = 1 ∧
        (affinePencilEval A₀ A (ordX z))ᵀ *ᵥ ordU z = 0 ∧
        Λ *ᵥ (affinePencilEval A₀ A (ordX z) *ᵥ ordV z) = 0 ∧
        ∀ i : Fin (N - 2),
          ordU z ⬝ᵥ
            ((A ⟨i.1, by have := i.2; omega⟩ - α • A ⟨N - 2, by omega⟩) *ᵥ ordV z) = 0 := by
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩
    · simpa [ordinaryIncidenceSystem, ordX, sub_eq_zero] using hall none
    · have h1 := hall (some none)
      simpa [ordinaryIncidenceSystem, ordU, dotProduct, mul_comm, sub_eq_zero] using h1
    · have h2 := hall (some (some none))
      simpa [ordinaryIncidenceSystem, ordV, dotProduct, sub_eq_zero] using h2
    · ext c
      have hc := hall (some (some (some (Sum.inl c))))
      simpa [ordinaryIncidenceSystem, eval_ordPencilEntry, mulVec, dotProduct, transpose_apply,
        ordU, mul_comm] using hc
    · ext s
      have hs := hall (some (some (some (Sum.inr (Sum.inl s)))))
      simpa [ordinaryIncidenceSystem, eval_ordPencilEntry, mulVec, dotProduct, ordV] using hs
    · have hi := hall (some (some (some (Sum.inr (Sum.inr i)))))
      simp only [ordinaryIncidenceSystem, map_sum, eval_mul, eval_C, eval_X, dotProduct, mulVec,
        Finset.mul_sum] at hi ⊢
      rw [← hi]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        dsimp [ordU, ordV]
        ring
  · rintro ⟨hx1, huq, hpv, hleft, hred, hB⟩ eq
    rcases eq with (_ | _ | _ | (c | s | i))
    · simpa [ordinaryIncidenceSystem, ordX, sub_eq_zero] using hx1
    · simpa [ordinaryIncidenceSystem, ordU, dotProduct, mul_comm, sub_eq_zero] using huq
    · simpa [ordinaryIncidenceSystem, ordV, dotProduct, sub_eq_zero] using hpv
    · have hc := congrFun hleft c
      simpa [ordinaryIncidenceSystem, eval_ordPencilEntry, mulVec, dotProduct, transpose_apply,
        ordU, mul_comm] using hc
    · have hs := congrFun hred s
      simpa [ordinaryIncidenceSystem, eval_ordPencilEntry, mulVec, dotProduct, ordV] using hs
    · have hi := hB i
      simp only [ordinaryIncidenceSystem, map_sum, eval_mul, eval_C, eval_X]
      simp only [dotProduct, mulVec, Finset.mul_sum] at hi
      rw [← hi]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        dsimp [ordU, ordV]
        ring

theorem continuous_eval_mvPolynomial {σ : Type*} (P : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℂ ↦ eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun x : σ → ℂ ↦ eval x (C c)) = fun _ ↦ c := by
      ext x
      simp
    rw [hfun]
    exact continuous_const
  | add p₁ p₂ hp₁ hp₂ =>
    have hfun :
        (fun x : σ → ℂ ↦ eval x (p₁ + p₂)) = (fun x ↦ eval x p₁) + (fun x ↦ eval x p₂) := by
      ext x
      simp
    rw [hfun]
    exact hp₁.add hp₂
  | mul_X p₁ j hp₁ =>
    have hfun :
        (fun x : σ → ℂ ↦ eval x (p₁ * X j)) = (fun x ↦ eval x p₁) * (fun x ↦ x j) := by
      ext x
      simp
    rw [hfun]
    exact hp₁.mul (continuous_apply j)

/-- **Lemma 4.2 (`\label{lem:isolatedlift}`, `main.tex:547-551`)**: for any finite set `S` of
smooth isolated solutions of the slice system (3) for $f = \det A(X)$ (`2 ≤ N`, `1 ≤ m`), there
exist normalizing vectors $q, p \in \mathbb{C}^m$ and a codimension-$1$ matrix
$\Lambda \in M_{(m-1)\times m}(\mathbb{C})$ such that every $a \in S$ lifts to an isolated complex
zero $(a, u_a, v_a)$ of the $(N + 2m)$-equation incidence system (7) projecting back to $a$ (hence
all $|S|$ lifts are pairwise distinct). -/
theorem lemma_4_2_isolatedLift {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (α : ℂ)
    (S : Finset (Fin N → ℂ))
    (hS_iso : ∀ a ∈ S, IsIsolatedZero (sliceSystemPoly (affinePencil A₀ A).det α) a)
    (hS_smooth : ∀ a ∈ S, IsSmoothZero (affinePencil A₀ A).det a) :
    ∃ (q p : Fin m → ℂ) (Λ : Matrix (Fin (m - 1)) (Fin m) ℂ)
      (lift : (Fin N → ℂ) → OrdinaryIncidenceVar N m → ℂ),
      (∀ a ∈ S, ordX (lift a) = a) ∧
      Set.InjOn lift (↑S : Set (Fin N → ℂ)) ∧
      ∀ a ∈ S, IsIsolatedZero (ordinaryIncidenceSystem hN A₀ A α q p Λ) (lift a) := by
  classical
  have hcorank : ∀ a ∈ S,
      ∃ u₀ v₀ : Fin m → ℂ,
        u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
          (affinePencilEval A₀ A a)ᵀ *ᵥ u₀ = 0 ∧
          affinePencilEval A₀ A a *ᵥ v₀ = 0 ∧
          (affinePencilEval A₀ A a).adjugate = Matrix.vecMulVec v₀ u₀ := fun a ha ↦ by
    obtain ⟨v₀, u₀, hv₀, hu₀, hv_ker, hu_ker, hadj⟩ :=
      exists_adjugate_eq_vecMulVec_of_rank_add_one_eq
        (rank_affinePencilEval_of_isSmoothZero A₀ A (hS_smooth a ha))
    exact ⟨u₀, v₀, hu₀, hv₀, hu_ker, hv_ker, hadj⟩
  choose u₀ v₀ hu₀ hv₀ hu_ker hv_ker hadj using fun (a : S) ↦ hcorank a.1 a.2
  let e₀ : Fin m → ℂ := Pi.single ⟨0, hm⟩ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, hm⟩
    simp [e₀] at h1
  let idxQ : Finset (Option S) := Finset.univ
  let wQ : Option S → Fin m → ℂ := fun s ↦ Option.elim s e₀ u₀
  obtain ⟨q, hq_all⟩ := exists_forall_dotProduct_ne_zero idxQ wQ fun s _ ↦ by
    rcases s with (_ | a)
    · exact he₀_ne
    · exact hu₀ a
  have hq_ne : q ≠ 0 := by
    intro hq0
    exact hq_all none (Finset.mem_univ _) (by simp [wQ, hq0])
  obtain ⟨p, hp_all⟩ := exists_forall_dotProduct_ne_zero (Finset.univ : Finset S) v₀ fun a _ ↦
    hv₀ a
  obtain ⟨Λ, hΛ⟩ := exists_matrix_ker_eq_span_singleton hm hq_ne
  let lift : (Fin N → ℂ) → OrdinaryIncidenceVar N m → ℂ := fun a ↦
    if ha : a ∈ S then
      mkOrdinaryTriple a ((u₀ ⟨a, ha⟩ ⬝ᵥ q)⁻¹ • u₀ ⟨a, ha⟩)
        ((p ⬝ᵥ v₀ ⟨a, ha⟩)⁻¹ • v₀ ⟨a, ha⟩)
    else mkOrdinaryTriple a 0 0
  have hproj : ∀ a ∈ S, ordX (lift a) = a := fun a ha ↦ by
    ext i
    simp [lift, ha, ordX, mkOrdinaryTriple]
  have hinj : Set.InjOn lift (↑S : Set (Fin N → ℂ)) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    rw [← hproj a₁ ha₁, ← hproj a₂ ha₂, heq]
  refine ⟨q, p, Λ, lift, hproj, hinj, fun a ha ↦ ?_⟩
  let aS : S := ⟨a, ha⟩
  have huq_ne : u₀ aS ⬝ᵥ q ≠ 0 := hq_all (some aS) (Finset.mem_univ _)
  have hpv_ne : p ⬝ᵥ v₀ aS ≠ 0 := by
    rw [dotProduct_comm]
    exact hp_all aS (Finset.mem_univ _)
  let ua : Fin m → ℂ := (u₀ aS ⬝ᵥ q)⁻¹ • u₀ aS
  let va : Fin m → ℂ := (p ⬝ᵥ v₀ aS)⁻¹ • v₀ aS
  have hlift_eq : lift a = mkOrdinaryTriple a ua va := by simp [lift, ha, ua, va, aS]
  rw [hlift_eq]
  have hua_ne : ua ≠ 0 := smul_ne_zero (inv_ne_zero huq_ne) (hu₀ aS)
  have hva_ne : va ≠ 0 := smul_ne_zero (inv_ne_zero hpv_ne) (hv₀ aS)
  have hua_ker : (affinePencilEval A₀ A a)ᵀ *ᵥ ua = 0 := by
    dsimp only [ua]
    rw [mulVec_smul, hu_ker aS, smul_zero]
  have hva_ker : affinePencilEval A₀ A a *ᵥ va = 0 := by
    dsimp only [va]
    rw [mulVec_smul, hv_ker aS, smul_zero]
  have hua_norm : ua ⬝ᵥ q = 1 := by
    simp [ua, smul_dotProduct, inv_mul_cancel₀ huq_ne]
  have hva_norm : p ⬝ᵥ va = 1 := by
    simp [va, dotProduct_smul, inv_mul_cancel₀ hpv_ne]
  have hiso_a := hS_iso a ha
  have hslice_a : sliceSystemMap (affinePencil A₀ A).det α a = 0 := by
    ext r
    rw [sliceSystemMap_apply, Pi.zero_apply]
    exact hiso_a.eval_eq_zero r
  rw [sliceSystemMap_eq_zero_iff hN] at hslice_a
  rcases hslice_a with ⟨_, ha_penult, ha_deriv⟩
  have hrank_a := rank_affinePencilEval_of_isSmoothZero A₀ A (hS_smooth a ha)
  obtain ⟨lam_a, hlam_a_ne, _, hjac_a⟩ :=
    lemma_4_1_adjugate A₀ A hrank_a hua_ne hva_ne hua_ker hva_ker
  have hz_zero :
      ∀ eq : OrdinaryIncidenceEqn N m,
        eval (mkOrdinaryTriple a ua va) (ordinaryIncidenceSystem hN A₀ A α q p Λ eq) = 0 := by
    rw [eval_ordinaryIncidenceSystem_eq_zero_iff]
    refine ⟨ha_penult, hua_norm, hva_norm, hua_ker, ?_, fun i ↦ ?_⟩
    · change Λ *ᵥ (affinePencilEval A₀ A a *ᵥ va) = 0
      rw [hva_ker, mulVec_zero]
    · have hPi := ha_deriv i
      rw [eval_derivDiffPoly, hjac_a ⟨i.1, by have := i.2; omega⟩,
        hjac_a ⟨N - 2, by omega⟩] at hPi
      have hmul :
          lam_a * (ua ⬝ᵥ ((A ⟨i.1, by have := i.2; omega⟩ - α • A ⟨N - 2, by omega⟩) *ᵥ va)) =
            0 := by
        simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        linear_combination hPi
      exact (mul_eq_zero.mp hmul).resolve_left hlam_a_ne
  have hadj_a_ne : (affinePencilEval A₀ A a).adjugate ≠ 0 := by
    rw [hadj aS]
    intro h0
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (hv₀ aS)
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hu₀ aS)
    have hrc : v₀ aS r₀ * u₀ aS c₀ = 0 := by
      simpa [vecMulVec_apply] using congr($h0 r₀ c₀)
    rcases mul_eq_zero.mp hrc with h1 | h2
    · exact hr₀ (by simp [h1])
    · exact hc₀ (by simp [h2])
  obtain ⟨r₀, hr₀_row⟩ := Function.ne_iff.mp hadj_a_ne
  obtain ⟨c₀, hrc₀_ne⟩ := Function.ne_iff.mp hr₀_row
  have hpoly_adj :
      ∀ x : Fin N → ℂ,
        (affinePencilEval A₀ A x).adjugate r₀ c₀ =
          eval x ((affinePencil A₀ A).adjugate r₀ c₀) := fun x ↦ by
    have hpen : (MvPolynomial.eval x).mapMatrix (affinePencil A₀ A) = affinePencilEval A₀ A x := by
      ext r' c'
      simp [affinePencilEval_apply, affinePencil_apply, mul_comm]
    have hmat := RingHom.map_adjugate (MvPolynomial.eval x) (affinePencil A₀ A)
    rw [hpen] at hmat
    exact (congr($hmat r₀ c₀)).symm
  have hcont_minor : Continuous (fun x : Fin N → ℂ ↦ (affinePencilEval A₀ A x).adjugate r₀ c₀) := by
    simp_rw [hpoly_adj]
    exact continuous_eval_mvPolynomial _
  have hV₁ : ∀ᶠ x in 𝓝 a, (affinePencilEval A₀ A x).adjugate r₀ c₀ ≠ 0 :=
    hcont_minor.continuousAt.eventually_ne hrc₀_ne
  rcases isIsolatedZero_iff.mp hiso_a with ⟨_, V₂, hV₂, hiso_V₂⟩
  have hcont_ordX : Continuous (ordX (N := N) (m := m)) :=
    continuous_pi fun i ↦ continuous_apply (⟨0, i⟩ : OrdinaryIncidenceVar N m)
  have hord_mk : ordX (mkOrdinaryTriple a ua va) = a := by
    ext i
    rfl
  let U : Set (OrdinaryIncidenceVar N m → ℂ) :=
    ordX ⁻¹' ({x | (affinePencilEval A₀ A x).adjugate r₀ c₀ ≠ 0} ∩ V₂)
  have hU_mem : U ∈ 𝓝 (mkOrdinaryTriple a ua va) := by
    refine hcont_ordX.continuousAt.preimage_mem_nhds ?_
    rw [hord_mk]
    exact Filter.inter_mem hV₁ hV₂
  rw [isIsolatedZero_iff]
  refine ⟨hz_zero, U, hU_mem, fun z hzU hz_sol ↦ ?_⟩
  rcases hzU with ⟨hadj_z_rc, hx_V₂⟩
  rw [eval_ordinaryIncidenceSystem_eq_zero_iff] at hz_sol
  rcases hz_sol with ⟨hx1, huq, hpv, hleft, hred, hB⟩
  let x := ordX z
  let u := ordU z
  let v := ordV z
  have hu_ne : u ≠ 0 := by
    intro hu0
    dsimp [u] at hu0
    simp [hu0] at huq
  have hv_ne : v ≠ 0 := by
    intro hv0
    dsimp [v] at hv0
    simp [hv0] at hpv
  have hdet_x : (affinePencilEval A₀ A x).det = 0 := by
    by_contra hdet_ne
    have hunit_tr : IsUnit (affinePencilEval A₀ A x)ᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact Ne.isUnit hdet_ne
    have hinj_tr := Matrix.mulVec_injective_iff_isUnit.mpr hunit_tr
    exact hu_ne (hinj_tr (by simpa [x, u] using hleft))
  have hadj_x_ne : (affinePencilEval A₀ A x).adjugate ≠ 0 := fun h0 ↦
    hadj_z_rc (congr($h0 r₀ c₀))
  have hrank_x : (affinePencilEval A₀ A x).rank + 1 = m :=
    rank_add_one_eq_of_det_eq_zero_and_adjugate_ne_zero hdet_x hadj_x_ne
  have hv_ker_x : affinePencilEval A₀ A x *ᵥ v = 0 :=
    rightKernel_of_reduced_and_leftKernel hΛ hleft huq hred
  obtain ⟨lam_x, _, _, hjac_x⟩ :=
    lemma_4_1_adjugate A₀ A hrank_x hu_ne hv_ne hleft hv_ker_x
  have hslice_x : ∀ r : Fin N,
      eval x (sliceSystemPoly (affinePencil A₀ A).det α r) = 0 := by
    have hmap : sliceSystemMap (affinePencil A₀ A).det α x = 0 := by
      rw [sliceSystemMap_eq_zero_iff hN]
      refine ⟨by simpa using hdet_x, hx1, fun i ↦ ?_⟩
      rw [eval_derivDiffPoly, hjac_x ⟨i.1, by have := i.2; omega⟩, hjac_x ⟨N - 2, by omega⟩]
      have hBi := hB i
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hBi
      linear_combination lam_x * hBi
    exact fun r ↦ by rw [← sliceSystemMap_apply, hmap]; rfl
  have hxa : x = a := hiso_V₂ x hx_V₂ hslice_x
  have hua_eq : u = ua := by
    have htr_rank : (affinePencilEval A₀ A a)ᵀ.rank + 1 = m := by
      rwa [rank_transpose]
    have hleft_a : (affinePencilEval A₀ A a)ᵀ *ᵥ u = 0 := by
      have hxa' : ordX z = a := hxa
      rwa [← hxa']
    obtain ⟨c, hu_span⟩ :=
      exists_eq_smul_of_mulVec_eq_zero_of_rank_add_one_eq htr_rank (hu₀ aS) (hu_ker aS) hleft_a
    have hscalar : c = (u₀ aS ⬝ᵥ q)⁻¹ := by
      have h1 : c * (u₀ aS ⬝ᵥ q) = 1 := by
        change u ⬝ᵥ q = 1 at huq
        rwa [hu_span, smul_dotProduct, smul_eq_mul] at huq
      exact eq_inv_of_mul_eq_one_left h1
    rw [hu_span, hscalar]
  have hva_eq : v = va := by
    have hv_ker_a : affinePencilEval A₀ A a *ᵥ v = 0 := by
      have hxa' : ordX z = a := hxa
      rwa [← hxa']
    obtain ⟨c, hv_span⟩ :=
      exists_eq_smul_of_mulVec_eq_zero_of_rank_add_one_eq hrank_a (hv₀ aS) (hv_ker aS) hv_ker_a
    have hscalar : c = (p ⬝ᵥ v₀ aS)⁻¹ := by
      have h1 : c * (p ⬝ᵥ v₀ aS) = 1 := by
        change p ⬝ᵥ v = 1 at hpv
        rwa [hv_span, dotProduct_smul, smul_eq_mul] at hpv
      exact eq_inv_of_mul_eq_one_left h1
    rw [hv_span, hscalar]
  rw [← mkOrdinaryTriple_eta z]
  dsimp [x, u, v] at hxa hua_eq hva_eq
  rw [hxa, hua_eq, hva_eq]

/-- **Theorem 5.1 (`\label{thm:bezout}`, `main.tex:595-605`, Multihomogeneous Bézout bound)**:
for any square system of $r = \sum_l r_l$ complex polynomials in variable groups of sizes `r`,
whose group degrees are bounded by `d j l`, any finite set `S` of isolated complex solutions has
cardinality at most $[Y_1^{r_1} \cdots Y_k^{r_k}] \prod_j (\sum_l d_{jl} Y_l)$. -/
public theorem theorem_5_1_multihomogeneousBezout.{u}
    {κ ι : Type u} [Fintype κ] [Fintype ι] (r : κ → ℕ)
    (F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ)
    (d : ι → κ → ℕ)
    (hcard : Fintype.card ι = ∑ l : κ, r l)
    (hdeg : ∀ j : ι, IsMultidegreeBounded (d j) (F j))
    (S : Finset ((Σ l : κ, Fin (r l)) → ℂ))
    (hS : ∀ z ∈ S, IsIsolatedZero F z) :
    S.card ≤ multihomogBezoutBound r d := by
  exact PaperLib.AlgebraicGeometry.multihomogeneous_bezout_card_le_of_isMultidegreeBounded
    r F d hcard hdeg S hS

/-- The explicit multihomogeneous Bézout sum
$B(m, N) = \sum_{k=1}^{N-1} \binom{m}{k}\binom{m-1}{N-1-k}\binom{N-2}{k-1}$
(Equation (10), `\label{eq:Bsum}`, `main.tex:665-668`). -/
def ordinaryBezoutCoeff (m N : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (N - 1), m.choose k * (m - 1).choose (N - 1 - k) * (N - 2).choose (k - 1)

/-- Binomial-sum formula for `ordinaryBezoutCoeff m N`. -/
theorem ordinaryBezoutCoeff_eq_sum (m N : ℕ) :
    ordinaryBezoutCoeff m N =
      ∑ k ∈ Finset.Icc 1 (N - 1),
        m.choose k * (m - 1).choose (N - 1 - k) * (N - 2).choose (k - 1) := by
  unfold ordinaryBezoutCoeff
  rfl

@[simp]
theorem ordinaryBezoutCoeff_zero_left (N : ℕ) : ordinaryBezoutCoeff 0 N = 0 := by
  unfold ordinaryBezoutCoeff
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  simp [Nat.choose_eq_zero_of_lt hk1]

/-- The multidegree matrix `OrdinaryIncidenceEqn N m → Fin 3 → ℕ` from the degree table in
Section 5.2 (`main.tex:635-646`). -/
def ordinaryIncidenceDeg (N m : ℕ) : OrdinaryIncidenceEqn N m → Fin 3 → ℕ
  | none => Pi.single 0 1
  | some none => Pi.single 1 1
  | some (some none) => Pi.single 2 1
  | some (some (some (Sum.inl _))) => ![1, 1, 0]
  | some (some (some (Sum.inr (Sum.inl _)))) => ![1, 0, 1]
  | some (some (some (Sum.inr (Sum.inr _)))) => ![0, 1, 1]

private lemma isMultidegreeBounded_ordinaryIncidenceSystem {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (α : ℂ)
    (q p : Fin m → ℂ) (Λ : Matrix (Fin (m - 1)) (Fin m) ℂ) (eq : OrdinaryIncidenceEqn N m) :
    IsMultidegreeBounded (r := ![N, m, m]) (ordinaryIncidenceDeg N m eq)
      (ordinaryIncidenceSystem hN A₀ A α q p Λ eq) := by
  rcases eq with (_ | _ | _ | (c | s | i))
  · exact (isMultidegreeBounded_X (r := ![N, m, m]) (0 : Fin 3) ⟨N - 2, by dsimp; omega⟩).sub
      (isMultidegreeBounded_one (r := ![N, m, m]) _)
  · refine (IsMultidegreeBounded.sum (r := ![N, m, m]) _ _ fun j _ ↦ ?_).sub
      (isMultidegreeBounded_one (r := ![N, m, m]) _)
    exact (isMultidegreeBounded_X (r := ![N, m, m]) (1 : Fin 3) j).C_mul _
  · refine (IsMultidegreeBounded.sum (r := ![N, m, m]) _ _ fun k _ ↦ ?_).sub
      (isMultidegreeBounded_one (r := ![N, m, m]) _)
    exact (isMultidegreeBounded_X (r := ![N, m, m]) (2 : Fin 3) k).C_mul _
  · refine IsMultidegreeBounded.sum (r := ![N, m, m]) _ _ fun r _ ↦ ?_
    refine ((isMultidegreeBounded_X (r := ![N, m, m]) (1 : Fin 3) r).mul
      (isMultidegreeBounded_ordPencilEntry A₀ A r c)).mono fun l ↦ ?_
    fin_cases l <;> simp [ordinaryIncidenceDeg]
  · refine IsMultidegreeBounded.sum (r := ![N, m, m]) _ _ fun r _ ↦ ?_
    refine (IsMultidegreeBounded.sum (r := ![N, m, m]) _ _ fun c _ ↦ ?_).C_mul _
    refine ((isMultidegreeBounded_ordPencilEntry A₀ A r c).mul
      (isMultidegreeBounded_X (r := ![N, m, m]) (2 : Fin 3) c)).mono fun l ↦ ?_
    fin_cases l <;> simp [ordinaryIncidenceDeg]
  · refine IsMultidegreeBounded.sum (r := ![N, m, m]) _ _ fun r _ ↦
      IsMultidegreeBounded.sum (r := ![N, m, m]) _ _ fun c _ ↦ ?_
    refine (((isMultidegreeBounded_X (r := ![N, m, m]) (1 : Fin 3) r).mul
      (isMultidegreeBounded_X (r := ![N, m, m]) (2 : Fin 3) c)).C_mul _).mono fun l ↦ ?_
    fin_cases l <;> simp [ordinaryIncidenceDeg]

theorem coeff_X_add_X_pow {κ : Type*} [DecidableEq κ] {a b : κ} (hab : a ≠ b) (M : ℕ)
    (s : κ →₀ ℕ) :
    ((X a + X b : MvPolynomial κ ℕ) ^ M).coeff s =
      if s = Finsupp.single a (s a) + Finsupp.single b (s b) ∧ s a + s b = M then
        M.choose (s a)
      else 0 := by
  classical
  rw [(Commute.all (X a : MvPolynomial κ ℕ) (X b)).add_pow, coeff_sum]
  have hterm :
      ∀ k : ℕ,
        ((X a : MvPolynomial κ ℕ) ^ k * (X b) ^ (M - k) *
            (Nat.cast (M.choose k) : MvPolynomial κ ℕ)).coeff s =
          if Finsupp.single a k + Finsupp.single b (M - k) = s then M.choose k else 0 :=
    fun k ↦ by
      have hmon :
          (X a : MvPolynomial κ ℕ) ^ k * (X b) ^ (M - k) *
              (Nat.cast (M.choose k) : MvPolynomial κ ℕ) =
            MvPolynomial.monomial (Finsupp.single a k + Finsupp.single b (M - k))
              (M.choose k) := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
          ← C_eq_natCast, Nat.cast_id, mul_comm _ (C (M.choose k)), C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial]
  simp_rw [hterm]
  by_cases hcond : s = Finsupp.single a (s a) + Finsupp.single b (s b) ∧ s a + s b = M
  · rw [ite_eq_left hcond, Finset.sum_eq_single (s a)]
    · have hsub : M - s a = s b := by omega
      rw [hsub, ite_eq_left hcond.1.symm]
    · intro k _ hka
      have hne : Finsupp.single a k + Finsupp.single b (M - k) ≠ s := by
        intro heq
        have hva : k = s a := by
          simpa [Finsupp.single_eq_of_ne hab] using DFunLike.congr_fun heq a
        exact hka hva
      rw [ite_eq_right hne]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_range]
      omega
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : Finsupp.single a k + Finsupp.single b (M - k) ≠ s := by
      intro heq
      have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hva : s a = k := by
        have h1 := DFunLike.congr_fun heq a
        simpa [Finsupp.single_eq_of_ne hab] using h1.symm
      have hvb : s b = M - k := by
        have h1 := DFunLike.congr_fun heq b
        simpa [Finsupp.single_eq_of_ne hab.symm] using h1.symm
      apply hcond
      refine ⟨?_, by omega⟩
      rw [hva, hvb]
      exact heq.symm
    rw [ite_eq_right hne]

/-- **Equations (9) & (10) (`\label{eq:Bcoefficient}` & `\label{eq:Bsum}`, `main.tex:651-669`)**:
for $N \ge 2$ and $m \ge 1$, the multihomogeneous Bézout bound of `ordinaryIncidenceDeg N m` on
groups `![N, m, m]` equals `ordinaryBezoutCoeff m N`. -/
theorem multihomogBezoutBound_ordinaryIncidence_eq {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    multihomogBezoutBound ![N, m, m] (ordinaryIncidenceDeg N m) = ordinaryBezoutCoeff m N := by
  classical
  let d2 : Option (Option (Fin m ⊕ Fin (m - 1) ⊕ Fin (N - 2))) → Fin 3 → ℕ :=
    fun eq ↦ ordinaryIncidenceDeg N m (some eq)
  let d1 : Option (Fin m ⊕ Fin (m - 1) ⊕ Fin (N - 2)) → Fin 3 → ℕ :=
    fun eq ↦ d2 (some eq)
  let d0 : (Fin m ⊕ Fin (m - 1) ⊕ Fin (N - 2)) → Fin 3 → ℕ :=
    fun eq ↦ d1 (some eq)
  have hd2_eq : ordinaryIncidenceDeg N m = fun x ↦ Option.elim x (Pi.single 0 1) d2 := by
    ext x l
    cases x <;> rfl
  have hpeel0 :
      multihomogBezoutBound ![N, m, m] (ordinaryIncidenceDeg N m) =
        multihomogBezoutBound (Function.update (![N, m, m] : Fin 3 → ℕ) 0 (N - 1)) d2 := by
    rw [hd2_eq]
    exact multihomogBezoutBound_option_single (![N, m, m] : Fin 3 → ℕ) 0 (by dsimp; omega) d2
  have hupd0 : Function.update (![N, m, m] : Fin 3 → ℕ) 0 (N - 1) = ![N - 1, m, m] := by
    ext l
    fin_cases l <;> rfl
  rw [hpeel0, hupd0]
  have hd1_eq : d2 = fun x ↦ Option.elim x (Pi.single 1 1) d1 := by
    ext x l
    cases x <;> rfl
  have hpeel1 :
      multihomogBezoutBound ![N - 1, m, m] d2 =
        multihomogBezoutBound (Function.update (![N - 1, m, m] : Fin 3 → ℕ) 1 (m - 1)) d1 := by
    rw [hd1_eq]
    exact multihomogBezoutBound_option_single (![N - 1, m, m] : Fin 3 → ℕ) 1 (by dsimp; omega) d1
  have hupd1 : Function.update (![N - 1, m, m] : Fin 3 → ℕ) 1 (m - 1) = ![N - 1, m - 1, m] := by
    ext l
    fin_cases l <;> rfl
  rw [hpeel1, hupd1]
  have hd0_eq : d1 = fun x ↦ Option.elim x (Pi.single 2 1) d0 := by
    ext x l
    cases x <;> rfl
  have hpeel2 :
      multihomogBezoutBound ![N - 1, m - 1, m] d1 =
        multihomogBezoutBound
          (Function.update (![N - 1, m - 1, m] : Fin 3 → ℕ) 2 (m - 1)) d0 := by
    rw [hd0_eq]
    exact multihomogBezoutBound_option_single (![N - 1, m - 1, m] : Fin 3 → ℕ) 2 (by dsimp; omega)
      d0
  have hupd2 :
      Function.update (![N - 1, m - 1, m] : Fin 3 → ℕ) 2 (m - 1) =
        ![N - 1, m - 1, m - 1] := by
    ext l
    fin_cases l <;> rfl
  rw [hpeel2, hupd2, multihomogBezoutBound_eq_coeff_chowPoly, multihomogChowPoly_sum,
    multihomogChowPoly_sum]
  have hf1 :
      multihomogChowPoly (fun c : Fin m ↦ d0 (Sum.inl c)) =
        (X 0 + X 1 : MvPolynomial (Fin 3) ℕ) ^ m := by
    have hd_eq : (fun c : Fin m ↦ d0 (Sum.inl c)) = fun _ ↦ ![1, 1, 0] := rfl
    rw [hd_eq, multihomogChowPoly_fin]
    simp [Fin.sum_univ_three]
  have hf2 :
      multihomogChowPoly (fun s : Fin (m - 1) ↦ d0 (Sum.inr (Sum.inl s))) =
        (X 0 + X 2 : MvPolynomial (Fin 3) ℕ) ^ (m - 1) := by
    have hd_eq : (fun s : Fin (m - 1) ↦ d0 (Sum.inr (Sum.inl s))) = fun _ ↦ ![1, 0, 1] := rfl
    rw [hd_eq, multihomogChowPoly_fin]
    simp [Fin.sum_univ_three]
  have hf3 :
      multihomogChowPoly (fun i : Fin (N - 2) ↦ d0 (Sum.inr (Sum.inr i))) =
        (X 1 + X 2 : MvPolynomial (Fin 3) ℕ) ^ (N - 2) := by
    have hd_eq : (fun i : Fin (N - 2) ↦ d0 (Sum.inr (Sum.inr i))) = fun _ ↦ ![0, 1, 1] := rfl
    rw [hd_eq, multihomogChowPoly_fin]
    simp [Fin.sum_univ_three]
  rw [hf1, hf2, hf3]
  let t : Fin 3 →₀ ℕ := multihomogTargetExp ![N - 1, m - 1, m - 1]
  have ht0 : t 0 = N - 1 := by simp [t]
  have ht1 : t 1 = m - 1 := by simp [t]
  have ht2 : t 2 = m - 1 := by simp [t]
  change ((X 0 + X 1 : MvPolynomial (Fin 3) ℕ) ^ m *
      ((X 0 + X 2) ^ (m - 1) * (X 1 + X 2) ^ (N - 2))).coeff t = ordinaryBezoutCoeff m N
  rw [coeff_mul]
  have hinner :
      ∀ u : Fin 3 →₀ ℕ,
        (((X 0 + X 2 : MvPolynomial (Fin 3) ℕ) ^ (m - 1)) * (X 1 + X 2) ^ (N - 2)).coeff u =
          if u 0 + u 1 + u 2 = (m - 1) + (N - 2) ∧ u 0 ≤ m - 1 ∧ u 1 ≤ N - 2 then
            (m - 1).choose (u 0) * (N - 2).choose (u 1)
          else 0 := fun u ↦ by
    rw [coeff_mul]
    by_cases hu : u 0 + u 1 + u 2 = (m - 1) + (N - 2) ∧ u 0 ≤ m - 1 ∧ u 1 ≤ N - 2
    · rw [ite_eq_left hu]
      let s₂ : Fin 3 →₀ ℕ := Finsupp.single 0 (u 0) + Finsupp.single 2 ((m - 1) - u 0)
      let s₃ : Fin 3 →₀ ℕ := Finsupp.single 1 (u 1) + Finsupp.single 2 ((N - 2) - u 1)
      have hs₂₃ : s₂ + s₃ = u := by
        refine Finsupp.ext fun l ↦ ?_
        fin_cases l <;> simp [s₂, s₃]
        omega
      rw [Finset.sum_eq_single (s₂, s₃)]
      · dsimp only
        rw [coeff_X_add_X_pow (by decide : (0 : Fin 3) ≠ 2),
          coeff_X_add_X_pow (by decide : (1 : Fin 3) ≠ 2)]
        have hc₂ : s₂ = Finsupp.single 0 (s₂ 0) + Finsupp.single 2 (s₂ 2) ∧
            s₂ 0 + s₂ 2 = m - 1 := by
          refine ⟨Finsupp.ext fun l ↦ by fin_cases l <;> simp [s₂], ?_⟩
          simp [s₂]
          omega
        have hc₃ : s₃ = Finsupp.single 1 (s₃ 1) + Finsupp.single 2 (s₃ 2) ∧
            s₃ 1 + s₃ 2 = N - 2 := by
          refine ⟨Finsupp.ext fun l ↦ by fin_cases l <;> simp [s₃], ?_⟩
          simp [s₃]
          omega
        rw [ite_eq_left hc₂, ite_eq_left hc₃]
        simp [s₂, s₃]
      · rintro ⟨p₂, p₃⟩ hmem hne
        dsimp only
        have hp_sum : p₂ + p₃ = u := Finset.mem_antidiagonal.mp hmem
        rw [coeff_X_add_X_pow (by decide : (0 : Fin 3) ≠ 2),
          coeff_X_add_X_pow (by decide : (1 : Fin 3) ≠ 2)]
        by_cases h2 :
            p₂ = Finsupp.single 0 (p₂ 0) + Finsupp.single 2 (p₂ 2) ∧ p₂ 0 + p₂ 2 = m - 1
        · by_cases h3 :
              p₃ = Finsupp.single 1 (p₃ 1) + Finsupp.single 2 (p₃ 2) ∧ p₃ 1 + p₃ 2 = N - 2
          · exfalso
            apply hne
            have hp₂1 : p₂ 1 = 0 := by simpa using DFunLike.congr_fun h2.1 1
            have hp₃0 : p₃ 0 = 0 := by simpa using DFunLike.congr_fun h3.1 0
            have hp₂0 : p₂ 0 = u 0 := by
              have := DFunLike.congr_fun hp_sum 0
              simpa [hp₃0] using this
            have hp₃1 : p₃ 1 = u 1 := by
              have := DFunLike.congr_fun hp_sum 1
              simpa [hp₂1] using this
            have hp₂_eq : p₂ = s₂ := by
              have hp₂2 : p₂ 2 = (m - 1) - u 0 := by omega
              rw [h2.1, hp₂0, hp₂2]
            have hp₃_eq : p₃ = s₃ := by
              have hp₃2 : p₃ 2 = (N - 2) - u 1 := by omega
              rw [h3.1, hp₃1, hp₃2]
            exact Prod.ext hp₂_eq hp₃_eq
          · rw [ite_eq_right h3, mul_zero]
        · rw [ite_eq_right h2, zero_mul]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr hs₂₃)
    · rw [ite_eq_right hu]
      refine Finset.sum_eq_zero fun ⟨p₂, p₃⟩ hmem ↦ ?_
      dsimp only
      have hp_sum : p₂ + p₃ = u := Finset.mem_antidiagonal.mp hmem
      rw [coeff_X_add_X_pow (by decide : (0 : Fin 3) ≠ 2),
        coeff_X_add_X_pow (by decide : (1 : Fin 3) ≠ 2)]
      by_cases h2 :
          p₂ = Finsupp.single 0 (p₂ 0) + Finsupp.single 2 (p₂ 2) ∧ p₂ 0 + p₂ 2 = m - 1
      · by_cases h3 :
            p₃ = Finsupp.single 1 (p₃ 1) + Finsupp.single 2 (p₃ 2) ∧ p₃ 1 + p₃ 2 = N - 2
        · exfalso
          apply hu
          have hp₂1 : p₂ 1 = 0 := by simpa using DFunLike.congr_fun h2.1 1
          have hp₃0 : p₃ 0 = 0 := by simpa using DFunLike.congr_fun h3.1 0
          have hu0 : u 0 = p₂ 0 := by
            have := DFunLike.congr_fun hp_sum 0
            simpa [hp₃0] using this.symm
          have hu1 : u 1 = p₃ 1 := by
            have := DFunLike.congr_fun hp_sum 1
            simpa [hp₂1] using this.symm
          have hu2 : u 2 = p₂ 2 + p₃ 2 := by
            simpa using (DFunLike.congr_fun hp_sum 2).symm
          omega
        · rw [ite_eq_right h3, mul_zero]
      · rw [ite_eq_right h2, zero_mul]
  simp_rw [hinner]
  let Kset : Finset ℕ := (Finset.Icc 1 (N - 1)).filter (· ≤ m)
  let pairOf : ℕ → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) := fun k ↦
    (Finsupp.single 0 k + Finsupp.single 1 (m - k),
      Finsupp.single 0 (N - 1 - k) + Finsupp.single 1 (k - 1) + Finsupp.single 2 (m - 1))
  have hpair_inj : Function.Injective pairOf := fun k₁ k₂ h ↦ by
    have h0 := DFunLike.congr_fun (congrArg Prod.fst h) 0
    simpa [pairOf] using h0
  have hsub : Kset.image pairOf ⊆ Finset.antidiagonal t := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkm⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
    rw [Finset.mem_antidiagonal]
    refine Finsupp.ext fun l ↦ ?_
    fin_cases l <;> simp [pairOf, ht0, ht1, ht2] <;> omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hpair_inj h)]
    unfold ordinaryBezoutCoeff
    have hfilter :
        (∑ k ∈ Finset.Icc 1 (N - 1),
            m.choose k * (m - 1).choose (N - 1 - k) * (N - 2).choose (k - 1)) =
          ∑ k ∈ Kset,
            m.choose k * (m - 1).choose (N - 1 - k) * (N - 2).choose (k - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1)) (· ≤ m)]
      suffices
          (∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ k ≤ m),
              m.choose k * (m - 1).choose (N - 1 - k) * (N - 2).choose (k - 1)) = 0 by
        dsimp [Kset]
        rw [this, add_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hgt : m < k := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hfilter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkm⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
    rw [coeff_X_add_X_pow (by decide : (0 : Fin 3) ≠ 1)]
    have hc1 : (pairOf k).1 =
        Finsupp.single 0 ((pairOf k).1 0) + Finsupp.single 1 ((pairOf k).1 1) ∧
        (pairOf k).1 0 + (pairOf k).1 1 = m := by
      refine ⟨Finsupp.ext fun l ↦ by fin_cases l <;> simp [pairOf], ?_⟩
      simp [pairOf]
      omega
    rw [ite_eq_left hc1]
    have hp10 : (pairOf k).1 0 = k := by simp [pairOf]
    have hp20 : (pairOf k).2 0 = N - 1 - k := by simp [pairOf]
    have hp21 : (pairOf k).2 1 = k - 1 := by simp [pairOf]
    have hp22 : (pairOf k).2 2 = m - 1 := by simp [pairOf]
    rw [hp10, hp20, hp21, hp22]
    by_cases hle : N - 1 - k ≤ m - 1
    · have hok : (N - 1 - k) + (k - 1) + (m - 1) = (m - 1) + (N - 2) ∧
          N - 1 - k ≤ m - 1 ∧ k - 1 ≤ N - 2 := ⟨by omega, hle, by omega⟩
      rw [ite_eq_left hok, mul_assoc]
    · have hnot_ok : ¬ ((N - 1 - k) + (k - 1) + (m - 1) = (m - 1) + (N - 2) ∧
          N - 1 - k ≤ m - 1 ∧ k - 1 ≤ N - 2) := fun h ↦ hle h.2.1
      rw [ite_eq_right hnot_ok, mul_zero,
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle), mul_zero, zero_mul]
  · rintro ⟨s₁, u⟩ hmem hnot
    dsimp only
    have hsum_t : s₁ + u = t := Finset.mem_antidiagonal.mp hmem
    rw [coeff_X_add_X_pow (by decide : (0 : Fin 3) ≠ 1)]
    by_cases h1 :
        s₁ = Finsupp.single 0 (s₁ 0) + Finsupp.single 1 (s₁ 1) ∧ s₁ 0 + s₁ 1 = m
    · by_cases h2 :
          u 0 + u 1 + u 2 = (m - 1) + (N - 2) ∧ u 0 ≤ m - 1 ∧ u 1 ≤ N - 2
      · exfalso
        apply hnot
        let k := s₁ 0
        have hs₁2 : s₁ 2 = 0 := by simpa using DFunLike.congr_fun h1.1 2
        have h0 : s₁ 0 + u 0 = N - 1 := by
          simpa [ht0] using DFunLike.congr_fun hsum_t 0
        have h1_sum : s₁ 1 + u 1 = m - 1 := by
          simpa [ht1] using DFunLike.congr_fun hsum_t 1
        have h2_sum : u 2 = m - 1 := by
          simpa [ht2, hs₁2] using DFunLike.congr_fun hsum_t 2
        have hk_mem : k ∈ Kset := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          dsimp [k]
          omega
        refine Finset.mem_image.mpr ⟨k, hk_mem, ?_⟩
        apply Prod.ext
        · have hs₁1 : s₁ 1 = m - s₁ 0 := by omega
          rw [h1.1, hs₁1]
        · refine Finsupp.ext fun l ↦ ?_
          fin_cases l <;> simp [pairOf, k] <;> omega
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **Proposition 5.2 (`\label{prop:detcount}`, `main.tex:673-678`)**: let $f = \det A(X)$ for an
$m \times m$ affine-linear matrix over $\mathbb{C}$ (`2 ≤ N`). If `S` is a finite set of isolated
solutions of the slice system (3) at which $\nabla f \neq 0$, then $|S| \le B(m, N)$. -/
theorem proposition_5_2_detCount {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (α : ℂ)
    (S : Finset (Fin N → ℂ))
    (hS_iso : ∀ a ∈ S, IsIsolatedZero (sliceSystemPoly (affinePencil A₀ A).det α) a)
    (hS_smooth : ∀ a ∈ S, IsSmoothZero (affinePencil A₀ A).det a) :
    S.card ≤ ordinaryBezoutCoeff m N := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hf1 : eval a (affinePencil A₀ A).det = 1 := by simp [Matrix.det_isEmpty]
      have hf0 := (hS_smooth a ha).1
      rw [hf1] at hf0
      exact one_ne_zero hf0
    simp [hS_empty]
  · have hm : 1 ≤ m := by omega
    obtain ⟨q, p, Λ, lift, _, hinj, hlift_iso⟩ :=
      lemma_4_2_isolatedLift hN hm A₀ A α S hS_iso hS_smooth
    have hcard_eq :
        Fintype.card (OrdinaryIncidenceEqn N m) = ∑ l : Fin 3, (![N, m, m] : Fin 3 → ℕ) l := by
      simp [OrdinaryIncidenceEqn, Fin.sum_univ_three]
      omega
    have hbez :=
      theorem_5_1_multihomogeneousBezout ![N, m, m]
        (ordinaryIncidenceSystem hN A₀ A α q p Λ) (ordinaryIncidenceDeg N m) hcard_eq
        (isMultidegreeBounded_ordinaryIncidenceSystem hN A₀ A α q p Λ)
        (S.image lift) (fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          exact hlift_iso a ha)
    rw [Finset.card_image_of_injOn hinj,
      multihomogBezoutBound_ordinaryIncidence_eq hN hm] at hbez
    exact hbez

end OrdinaryIncidence

end Papers.arxiv_2606_11090
