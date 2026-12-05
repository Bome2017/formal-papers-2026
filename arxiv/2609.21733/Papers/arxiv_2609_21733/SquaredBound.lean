module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Vybiral, "An explicit counterexample to
   the Hinrichs--Vybiral conjecture", arXiv:2609.21733, https://arxiv.org/abs/2609.21733.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21733.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The Squared-Function Bound, Novak's Kernel, and the Symmetric Multiaffine Family

Formalization of Sections 3 and 4 of Jan Vybíral's note (`arXiv:2609.21733`), proved under
standard Lean axioms:

1. **Proposition 2**: If $g : G \to \mathbb{C}$ is positive definite with
   $g(0) = 1$, then $f = |g|^2$ satisfies $K_f(X) \succeq \frac{1}{r} J_n \succeq \frac{1}{n} J_n$,
   where $r = \mathrm{rank} [g(x_j - x_k)]_{j,k=1}^n$.
2. **Convexity**: Convex combinations of functions satisfying `\eqref{eq:conjecture}` again
   satisfy `\eqref{eq:conjecture}`.
3. **Novak's quadrature kernel**: $f_N(x) = \prod_{\ell=1}^d \frac{1 + \cos x_\ell}{2} =
   \left|\prod_{\ell=1}^d \cos(x_\ell / 2)\right|^2$ satisfies `\eqref{eq:conjecture}`.
4. **General-$d$ symmetric multiaffine family**: Definition of
   $P(y) = \sum_{r=0}^d \lambda_r E_r(y)$ and $f(x) = P(\cos x_1, \dots, \cos x_d)$, normalization
   $f(0) = \sum_{r=0}^d \lambda_r \binom{d}{r}$, positive definiteness for $\lambda_r \ge 0$, and
   the star-configuration quadratic form $c^T M c = d + 1 - 2 d a - \frac{(d - 1)^2}{d + 1}$ with
   $c^T M c < 0 \iff 2 < (d + 1) a$.

## Main declarations

- `Papers.arxiv_2609_21733.rank_kernelMatrix_pos_of_map_zero_eq_one`
- `Papers.arxiv_2609_21733.gram_factorization_of_isPositiveDefiniteSub`
- `Papers.arxiv_2609_21733.hermitian_trace_sq_le_card_mul_trace_sq`
- `Papers.arxiv_2609_21733.normSq_isPositiveDefiniteSub_hvBound`
- `Papers.arxiv_2609_21733.convex_comb_preserves_hvBound`
- `Papers.arxiv_2609_21733.novakKernel` and `novakHalfCos`
- `Papers.arxiv_2609_21733.novakKernel_hvBound`
- `Papers.arxiv_2609_21733.symmMultiaffinePoly` and `symmCosineTestFun`
- `Papers.arxiv_2609_21733.symmCosineTestFun_zero`
- `Papers.arxiv_2609_21733.symmCosineTestFun_star_quadForm`

## Source correspondence

- `HV_Conjecure.tex`, Section 3 and Section 4.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2609_21733

open Complex Real Matrix
open scoped BigOperators ComplexConjugate

section SquaredBound

/-- For $g : G \to \mathbb{C}$ with $g(0) = 1$ and $n \ge 1$, the kernel matrix
$K_g(X) = [g(x_j - x_k)]_{j,k=1}^n$ has rank $1 \le r \le n$. -/
theorem rank_kernelMatrix_pos_of_map_zero_eq_one {G : Type*} [AddGroup G] {g : G → ℂ}
    (hg0 : g 0 = 1) {n : ℕ} (hn : 0 < n) (x : Fin n → G) :
    1 ≤ (kernelMatrix g x).rank ∧ (kernelMatrix g x).rank ≤ n := by
  refine ⟨?_, Matrix.rank_le_width (kernelMatrix g x)⟩
  by_contra hlt
  have hrank0 : (kernelMatrix g x).rank = 0 := by omega
  rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hrank0
  let i₀ : Fin n := ⟨0, hn⟩
  have hcol_mem : (kernelMatrix g x).col i₀ ∈
      Submodule.span ℂ (Set.range (kernelMatrix g x).col) :=
    Submodule.subset_span ⟨i₀, rfl⟩
  rw [hrank0, Submodule.mem_bot] at hcol_mem
  have hentry : (kernelMatrix g x).col i₀ i₀ = 0 := congr_fun hcol_mem i₀
  simp [kernelMatrix_apply, hg0] at hentry

/-- The kernel matrix $[g(x_j - x_k)]_{j,k=1}^n$ of a positive definite function
`TauCeti.IsPositiveDefiniteSub g` is positive semidefinite. -/
private theorem kernelMatrix_posSemidef_of_isPositiveDefiniteSub {G : Type*} [AddCommGroup G]
    {g : G → ℂ} (hg : TauCeti.IsPositiveDefiniteSub g) {n : ℕ} (x : Fin n → G) :
    (kernelMatrix g x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext j k
    simp only [conjTranspose_apply, kernelMatrix_apply, Complex.star_def]
    exact hg.conj_symm (x j) (x k)
  · intro c
    have hsum :
        star c ⬝ᵥ (kernelMatrix g x *ᵥ c) =
          ∑ j : Fin n, ∑ k : Fin n,
            starRingEnd ℂ (c j) * conj (starRingEnd ℂ (c k)) * g (x j - x k) := by
      simp only [dotProduct, mulVec, kernelMatrix_apply, Pi.star_apply, Complex.star_def,
        starRingEnd_self_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum]
    exact hg.sum_nonneg (fun j => starRingEnd ℂ (c j)) x

/-- Gram factorization: if `TauCeti.IsPositiveDefiniteSub g` with
$g(0) = 1$, $x_1, \dots, x_n \in G$, and $r = \mathrm{rank} [g(x_j - x_k)]_{j,k=1}^n$, then
there exist unit vectors $u_1, \dots, u_n \in \mathbb{C}^r$ satisfying
$g(x_j - x_k) = u_j^* u_k$ for all $j, k$. -/
theorem gram_factorization_of_isPositiveDefiniteSub {G : Type*} [AddCommGroup G] {g : G → ℂ}
    (hg : TauCeti.IsPositiveDefiniteSub g) (hg0 : g 0 = 1) {n : ℕ} (x : Fin n → G) :
    ∃ u : Fin n → Fin (kernelMatrix g x).rank → ℂ,
      (∀ j : Fin n, ∑ m : Fin (kernelMatrix g x).rank, star (u j m) * u j m = 1) ∧
      (∀ j k : Fin n,
        ∑ m : Fin (kernelMatrix g x).rank, star (u j m) * u k m = g (x j - x k)) := by
  classical
  let K := kernelMatrix g x
  have hK_psd : K.PosSemidef := kernelMatrix_posSemidef_of_isPositiveDefiniteSub hg x
  have hK : K.IsHermitian := hK_psd.1
  let U : Matrix (Fin n) (Fin n) ℂ := (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hspec :
      K = U * diagonal (RCLike.ofReal ∘ hK.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hK.spectral_theorem
  have hcard : Fintype.card {i : Fin n // hK.eigenvalues i ≠ 0} = K.rank :=
    hK.rank_eq_card_non_zero_eigs.symm
  let e : Fin K.rank ≃ {i : Fin n // hK.eigenvalues i ≠ 0} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let u : Fin n → Fin K.rank → ℂ :=
    fun j m => ((Real.sqrt (hK.eigenvalues (e m).1) : ℝ) : ℂ) * star (U j (e m).1)
  have hgram : ∀ j k : Fin n, ∑ m : Fin K.rank, star (u j m) * u k m = g (x j - x k) := by
    intro j k
    have hterm : ∀ m : Fin K.rank,
        star (u j m) * u k m =
          U j (e m).1 * (hK.eigenvalues (e m).1 : ℂ) * star (U k (e m).1) := by
      intro m
      have hsq :
          ((Real.sqrt (hK.eigenvalues (e m).1) : ℝ) : ℂ) *
            ((Real.sqrt (hK.eigenvalues (e m).1) : ℝ) : ℂ) =
          (hK.eigenvalues (e m).1 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hK_psd.eigenvalues_nonneg (e m).1)
      dsimp only [u]
      simp only [star_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
      calc
        U j (e m).1 * ((Real.sqrt (hK.eigenvalues (e m).1) : ℝ) : ℂ) *
            (((Real.sqrt (hK.eigenvalues (e m).1) : ℝ) : ℂ) *
              starRingEnd ℂ (U k (e m).1))
            = U j (e m).1 *
                (((Real.sqrt (hK.eigenvalues (e m).1) : ℝ) : ℂ) *
                  ((Real.sqrt (hK.eigenvalues (e m).1) : ℝ) : ℂ)) *
                starRingEnd ℂ (U k (e m).1) := by
              ring
        _ = U j (e m).1 * (hK.eigenvalues (e m).1 : ℂ) * starRingEnd ℂ (U k (e m).1) := by
              rw [hsq]
    simp_rw [hterm]
    have hsum_sub :
        ∑ m : Fin K.rank, U j (e m).1 * (hK.eigenvalues (e m).1 : ℂ) * star (U k (e m).1) =
          ∑ i : {i : Fin n // hK.eigenvalues i ≠ 0},
            U j i.1 * (hK.eigenvalues i.1 : ℂ) * star (U k i.1) :=
      Equiv.sum_comp e fun i : {i : Fin n // hK.eigenvalues i ≠ 0} =>
        U j i.1 * (hK.eigenvalues i.1 : ℂ) * star (U k i.1)
    have hsub :=
      Finset.sum_subtype (p := fun i : Fin n => hK.eigenvalues i ≠ 0) (F := inferInstance)
        (Finset.univ.filter fun i : Fin n => hK.eigenvalues i ≠ 0)
        (fun i => by simp)
        (fun i => U j i * (hK.eigenvalues i : ℂ) * star (U k i))
    have hsum_all :
        ∑ i : {i : Fin n // hK.eigenvalues i ≠ 0},
            U j i.1 * (hK.eigenvalues i.1 : ℂ) * star (U k i.1) =
          ∑ i : Fin n, U j i * (hK.eigenvalues i : ℂ) * star (U k i) := by
      rw [← hsub]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [hnot]
    have hK_entry :
        K j k = ∑ i : Fin n, U j i * (hK.eigenvalues i : ℂ) * star (U k i) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_sub, hsum_all, ← hK_entry]
    simp [K, kernelMatrix_apply]
  exact ⟨u, fun j => by simpa [hg0] using hgram j j, hgram⟩

/-- For every Hermitian matrix $A \in \mathbb{C}^{r \times r}$,
$(\mathrm{tr} A)^2 \le r \mathrm{tr}(A^2)$. -/
theorem hermitian_trace_sq_le_card_mul_trace_sq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) :
    ((A.trace).re) ^ 2 ≤ (r : ℝ) * ((A * A).trace).re := by
  have htr : (A.trace).re = ∑ m : Fin r, (A m m).re := by
    simp [Matrix.trace, Complex.re_sum]
  have htr2 : ((A * A).trace).re = ∑ m : Fin r, ∑ l : Fin r, Complex.normSq (A m l) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hconj : A l m = star (A m l) := by
      simpa [conjTranspose_apply] using (congr_fun (congr_fun hA l) m).symm
    rw [hconj, Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self]
    simp
  have hdiag_le : ∑ m : Fin r, ((A m m).re) ^ 2 ≤
      ∑ m : Fin r, ∑ l : Fin r, Complex.normSq (A m l) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have him : (A m m).im = 0 := by
      have hself : star (A m m) = A m m := by
        simpa [conjTranspose_apply] using congr_fun (congr_fun hA m) m
      have him' : -(A m m).im = (A m m).im := by
        simpa [Complex.star_def] using congr_arg Complex.im hself
      linarith
    have hnorm : ((A m m).re) ^ 2 = Complex.normSq (A m m) := by
      simp [Complex.normSq_apply, him, sq]
    rw [hnorm]
    exact Finset.single_le_sum (fun l _ => Complex.normSq_nonneg (A m l)) (Finset.mem_univ m)
  have hcs : (∑ m : Fin r, (A m m).re) ^ 2 ≤ (r : ℝ) * ∑ m : Fin r, ((A m m).re) ^ 2 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · let S : ℝ := ∑ m : Fin r, (A m m).re
      have hvar : 0 ≤ ∑ m : Fin r, ((r : ℝ) * (A m m).re - S) ^ 2 :=
        Finset.sum_nonneg fun m _ => sq_nonneg _
      have hexp :
          ∑ m : Fin r, ((r : ℝ) * (A m m).re - S) ^ 2 =
            (r : ℝ) * ((r : ℝ) * (∑ m : Fin r, ((A m m).re) ^ 2) - S ^ 2) := by
        have hsq : ∀ m : Fin r,
            ((r : ℝ) * (A m m).re - S) ^ 2 =
              (r : ℝ) ^ 2 * ((A m m).re) ^ 2 - 2 * (r : ℝ) * S * (A m m).re + S ^ 2 := fun m => by
          ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [S]
        ring
      rw [hexp] at hvar
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      nlinarith
  rw [htr, htr2]
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg r))

/-- Loewner inequality $\alpha J_n \preceq K_f(X)$ in terms of real quadratic forms for even
real-valued functions $f$. -/
private theorem smul_allOnesMatrix_le_realKernelMatrix_iff {G : Type*} [AddGroup G] {f : G → ℝ}
    (heven : ∀ x : G, f (-x) = f x) {n : ℕ} (x : Fin n → G) (α : ℝ) :
    (α • allOnesMatrix n ℝ) ≤ realKernelMatrix f x ↔
      ∀ c : Fin n → ℝ,
        α * (∑ j : Fin n, c j) ^ 2 ≤
          ∑ j : Fin n, ∑ k : Fin n, c j * c k * f (x j - x k) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (realKernelMatrix f x - α • allOnesMatrix n ℝ).IsHermitian := by
    ext j k
    have hsym : f (x k - x j) = f (x j - x k) := by
      rw [← neg_sub, heven]
    simp [conjTranspose_apply, hsym]
  have hexp : ∀ c : Fin n → ℝ,
      star c ⬝ᵥ ((realKernelMatrix f x - α • allOnesMatrix n ℝ) *ᵥ c) =
        (∑ j : Fin n, ∑ k : Fin n, c j * c k * f (x j - x k)) -
          α * (∑ j : Fin n, c j) ^ 2 := by
    intro c
    simp only [dotProduct, mulVec, Matrix.sub_apply, realKernelMatrix_apply, Matrix.smul_apply,
      allOnesMatrix_apply, smul_eq_mul, Pi.star_apply, star_trivial, mul_one, Finset.mul_sum,
      sq, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
  refine ⟨fun ⟨_, hquad⟩ c => ?_, fun hquad => ⟨hherm, fun c => ?_⟩⟩
  · linarith [hquad c, hexp c]
  · linarith [hquad c, hexp c]

/-- Proposition 2: if `TauCeti.IsPositiveDefiniteSub g` with $g(0) = 1$,
$f(y) = |g(y)|^2$, $n \ge 1$, $x_1, \dots, x_n \in G$, and
$r = \mathrm{rank} [g(x_j - x_k)]_{j,k=1}^n$, then
$$K_f(X) \succeq \frac{1}{r} J_n \succeq \frac{1}{n} J_n.$$ -/
theorem normSq_isPositiveDefiniteSub_hvBound {G : Type*} [AddCommGroup G] {g : G → ℂ}
    (hg : TauCeti.IsPositiveDefiniteSub g) (hg0 : g 0 = 1) {n : ℕ} (hn : 0 < n)
    (x : Fin n → G) :
    let r := (kernelMatrix g x).rank
    (((r : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤
        realKernelMatrix (fun y => Complex.normSq (g y)) x) ∧
      (((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤ ((r : ℝ)⁻¹ • allOnesMatrix n ℝ)) ∧
      (((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤
        realKernelMatrix (fun y => Complex.normSq (g y)) x) := by
  intro r
  have hr_bounds : 1 ≤ r ∧ r ≤ n := rank_kernelMatrix_pos_of_map_zero_eq_one hg0 hn x
  have heven : ∀ y : G, Complex.normSq (g (-y)) = Complex.normSq (g y) := by
    intro y
    rw [hg.map_neg y, Complex.normSq_conj]
  have h1 :
      ((r : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤
        realKernelMatrix (fun y => Complex.normSq (g y)) x := by
    rw [smul_allOnesMatrix_le_realKernelMatrix_iff heven x]
    intro c
    obtain ⟨u, hu_norm, hu_gram⟩ := gram_factorization_of_isPositiveDefiniteSub hg hg0 x
    let A : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.of fun p q => ∑ j : Fin n, (c j : ℂ) * u j p * star (u j q)
    have hA_herm : A.IsHermitian := by
      ext p q
      simp only [conjTranspose_apply, Matrix.of_apply, star_sum, star_mul,
        Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal, A]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hA_tr : (A.trace).re = ∑ j : Fin n, c j := by
      have htr_c : A.trace = ∑ j : Fin n, (c j : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, A]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsum_j :
            ∑ p : Fin r, (c j : ℂ) * u j p * star (u j p) =
              (c j : ℂ) * ∑ p : Fin r, star (u j p) * u j p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
        rw [hsum_j, hu_norm j, mul_one]
      rw [htr_c, Complex.re_sum]
      simp
    have hA_tr2 :
        ((A * A).trace).re =
          ∑ j : Fin n, ∑ k : Fin n, c j * c k * Complex.normSq (g (x j - x k)) := by
      have htr2_c :
          (A * A).trace =
            ∑ j : Fin n, ∑ k : Fin n,
              (c j : ℂ) * (c k : ℂ) * (Complex.normSq (g (x j - x k)) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, A]
        calc
          ∑ p : Fin r, ∑ q : Fin r,
              (∑ j : Fin n, (c j : ℂ) * u j p * star (u j q)) *
                (∑ k : Fin n, (c k : ℂ) * u k q * star (u k p))
              = ∑ p : Fin r, ∑ q : Fin r, ∑ j : Fin n, ∑ k : Fin n,
                  (c j : ℂ) * (c k : ℂ) * (star (u k p) * u j p) * (star (u j q) * u k q) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                ring
          _ = ∑ j : Fin n, ∑ k : Fin n,
                (c j : ℂ) * (c k : ℂ) * (∑ p : Fin r, star (u k p) * u j p) *
                  (∑ q : Fin r, star (u j q) * u k q) := by
                have hswap_jk :
                    ∑ j : Fin n, ∑ k : Fin n,
                        (c j : ℂ) * (c k : ℂ) * (∑ p : Fin r, star (u k p) * u j p) *
                          (∑ q : Fin r, star (u j q) * u k q) =
                      ∑ p : Fin r, ∑ q : Fin r, ∑ j : Fin n, ∑ k : Fin n,
                        (c j : ℂ) * (c k : ℂ) * (star (u k p) * u j p) *
                          (star (u j q) * u k q) := by
                  calc
                    ∑ j : Fin n, ∑ k : Fin n,
                        (c j : ℂ) * (c k : ℂ) * (∑ p : Fin r, star (u k p) * u j p) *
                          (∑ q : Fin r, star (u j q) * u k q)
                        = ∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin r, ∑ p : Fin r,
                            (c j : ℂ) * (c k : ℂ) * (star (u k p) * u j p) *
                              (star (u j q) * u k q) := by
                          simp only [Finset.mul_sum, Finset.sum_mul]
                    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin r, ∑ q : Fin r,
                          (c j : ℂ) * (c k : ℂ) * (star (u k p) * u j p) *
                            (star (u j q) * u k q) := by
                          refine Finset.sum_congr rfl fun j _ =>
                            Finset.sum_congr rfl fun k _ => Finset.sum_comm
                    _ = ∑ j : Fin n, ∑ p : Fin r, ∑ k : Fin n, ∑ q : Fin r,
                          (c j : ℂ) * (c k : ℂ) * (star (u k p) * u j p) *
                            (star (u j q) * u k q) := by
                          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                    _ = ∑ p : Fin r, ∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin r,
                          (c j : ℂ) * (c k : ℂ) * (star (u k p) * u j p) *
                            (star (u j q) * u k q) := Finset.sum_comm
                    _ = ∑ p : Fin r, ∑ j : Fin n, ∑ q : Fin r, ∑ k : Fin n,
                          (c j : ℂ) * (c k : ℂ) * (star (u k p) * u j p) *
                            (star (u j q) * u k q) := by
                          refine Finset.sum_congr rfl fun p _ =>
                            Finset.sum_congr rfl fun j _ => Finset.sum_comm
                    _ = ∑ p : Fin r, ∑ q : Fin r, ∑ j : Fin n, ∑ k : Fin n,
                          (c j : ℂ) * (c k : ℂ) * (star (u k p) * u j p) *
                            (star (u j q) * u k q) := by
                          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                exact hswap_jk.symm
          _ = ∑ j : Fin n, ∑ k : Fin n,
                (c j : ℂ) * (c k : ℂ) * (Complex.normSq (g (x j - x k)) : ℂ) := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
                rw [hu_gram k j, hu_gram j k, ← hg.conj_symm (x j) (x k),
                  Complex.normSq_eq_conj_mul_self, starRingEnd_self_apply]
                ring
      rw [htr2_c, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.mul_re]
    have hcs := hermitian_trace_sq_le_card_mul_trace_sq hA_herm
    rw [hA_tr, hA_tr2] at hcs
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    rw [inv_mul_le_iff₀ hr_pos]
    exact hcs
  have h2 : ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤ ((r : ℝ)⁻¹ • allOnesMatrix n ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_bounds.2
    have hcoeff : 0 ≤ (r : ℝ)⁻¹ - (n : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ hr_pos hr_le_n)
    exact (allOnesMatrix_posSemidef_real n).smul hcoeff
  exact ⟨h1, h2, h2.trans h1⟩

end SquaredBound

section ConvexCombinations

/-- Convex combinations preserve the Hinrichs--Vybíral matrix inequality `\eqref{eq:conjecture}`
(Section 3). -/
theorem convex_comb_preserves_hvBound {ι : Type*} {G : Type*} [AddGroup G] {w : ι → ℝ}
    {f : ι → G → ℝ} {s : Finset ι} (hw_nonneg : ∀ m ∈ s, 0 ≤ w m)
    (hw_sum : ∑ m ∈ s, w m = 1) {n : ℕ} {x : Fin n → G}
    (hf : ∀ m ∈ s, ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤ realKernelMatrix (f m) x) :
    ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤
      realKernelMatrix (fun y => ∑ m ∈ s, w m * f m y) x := by
  have hmat :
      realKernelMatrix (fun y => ∑ m ∈ s, w m * f m y) x =
        ∑ m ∈ s, w m • realKernelMatrix (f m) x := by
    ext j k
    simp [realKernelMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hlhs :
      ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) =
        ∑ m ∈ s, w m • ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) := by
    rw [← Finset.sum_smul, hw_sum, one_smul]
  rw [hlhs, hmat]
  exact Finset.sum_le_sum fun m hm => smul_le_smul_of_nonneg_left (hf m hm) (hw_nonneg m hm)

end ConvexCombinations

section NovakKernel

/-- Novak's trigonometric quadrature kernel
$f_N(x) = \prod_{\ell=1}^d \frac{1 + \cos x_\ell}{2}$ on $\mathbb{R}^d$ (Section 3). -/
noncomputable def novakKernel (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ l : Fin d, (1 + Real.cos (x l)) / 2

@[simp]
theorem novakKernel_apply (d : ℕ) (x : Fin d → ℝ) :
    novakKernel d x = ∏ l : Fin d, (1 + Real.cos (x l)) / 2 := by
  simp [novakKernel]

/-- The half-angle cosine product $g_N(x) = \prod_{\ell=1}^d \cos(x_\ell / 2)$ whose squared
modulus equals Novak's kernel `novakKernel d`. -/
noncomputable def novakHalfCos (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  ∏ l : Fin d, (Real.cos (x l / 2) : ℂ)

@[simp]
theorem novakHalfCos_apply (d : ℕ) (x : Fin d → ℝ) :
    novakHalfCos d x = ∏ l : Fin d, (Real.cos (x l / 2) : ℂ) := by
  simp [novakHalfCos]

/-- Multiplicativity of `Complex.normSq` over finite products. -/
private theorem normSq_finset_prod {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    Complex.normSq (∏ l ∈ s, z l) = ∏ l ∈ s, Complex.normSq (z l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, Complex.normSq_mul, ih]

/-- Identity $f_N(x) = \left|\prod_{\ell=1}^d \cos(x_\ell / 2)\right|^2$ (Section 3). -/
theorem novakKernel_eq_normSq_novakHalfCos (d : ℕ) (x : Fin d → ℝ) :
    novakKernel d x = Complex.normSq (novakHalfCos d x) := by
  simp only [novakKernel_apply, novakHalfCos_apply]
  rw [normSq_finset_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [Complex.normSq_ofReal]
  have hcos : Real.cos (x l) = 2 * Real.cos (x l / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      Real.cos_two_mul (x l / 2)
  linarith

/-- The half-angle cosine product `novakHalfCos d` is positive definite on $\mathbb{R}^d$. -/
theorem novakHalfCos_isPositiveDefiniteSub (d : ℕ) :
    TauCeti.IsPositiveDefiniteSub (novakHalfCos d) := by
  refine TauCeti.IsPositiveDefiniteSub.prod fun l _ => ?_
  let L : (Fin d → ℝ) →+ ℝ :=
    { toFun := fun x => x l / 2
      map_zero' := by simp
      map_add' := fun x y => by simp [add_div] }
  have hL := isRealPositiveDefinite_cos_addMonoidHom L
  rw [isRealPositiveDefinite_def] at hL
  exact hL

/-- Normalization `novakHalfCos d 0 = 1`. -/
theorem novakHalfCos_zero (d : ℕ) : novakHalfCos d 0 = 1 := by
  simp [novakHalfCos]

/-- Novak's quadrature kernel satisfies `\eqref{eq:conjecture}` for every $d$ and every $n \ge 1$
points in $\mathbb{R}^d$ (Section 3). -/
theorem novakKernel_hvBound (d : ℕ) {n : ℕ} (hn : 0 < n) (x : Fin n → (Fin d → ℝ)) :
    ((n : ℝ)⁻¹ • allOnesMatrix n ℝ) ≤ realKernelMatrix (novakKernel d) x := by
  have hfun : novakKernel d = fun y => Complex.normSq (novakHalfCos d y) :=
    funext (novakKernel_eq_normSq_novakHalfCos d)
  rw [hfun]
  exact (normSq_isPositiveDefiniteSub_hvBound
    (novakHalfCos_isPositiveDefiniteSub d) (novakHalfCos_zero d) hn x).2.2

end NovakKernel

section SymmetricMultiaffineFamily

/-- The general-$d$ symmetric multiaffine polynomial
$P(y) = \sum_{r=0}^d \lambda_r E_r(y)$ (`\eqref{eq:Pgeneral}`). -/
noncomputable def symmMultiaffinePoly {d : ℕ} (lam : Fin (d + 1) → ℝ) (y : Fin d → ℝ) : ℝ :=
  ∑ r : Fin (d + 1), lam r * elemSymm r y

@[simp]
theorem symmMultiaffinePoly_apply {d : ℕ} (lam : Fin (d + 1) → ℝ) (y : Fin d → ℝ) :
    symmMultiaffinePoly lam y = ∑ r : Fin (d + 1), lam r * elemSymm r y := by
  simp [symmMultiaffinePoly]

/-- The general-$d$ symmetric cosine test function
$f(x) = P(\cos x_1, \dots, \cos x_d) = \sum_{r=0}^d \lambda_r E_r(\cos x_1, \dots, \cos x_d)$
(`\eqref{eq:testf}`). -/
noncomputable def symmCosineTestFun {d : ℕ} (lam : Fin (d + 1) → ℝ) (x : Fin d → ℝ) : ℝ :=
  symmMultiaffinePoly lam (fun j => Real.cos (x j))

@[simp]
theorem symmCosineTestFun_apply {d : ℕ} (lam : Fin (d + 1) → ℝ) (x : Fin d → ℝ) :
    symmCosineTestFun lam x = symmMultiaffinePoly lam (fun j => Real.cos (x j)) := by
  simp [symmCosineTestFun]

/-- If $\lambda_0, \dots, \lambda_d \ge 0$, then `symmCosineTestFun lam` is positive definite on
$\mathbb{R}^d$ (Section 4, item 1). -/
theorem isRealPositiveDefinite_symmCosineTestFun {d : ℕ} {lam : Fin (d + 1) → ℝ}
    (hlam : ∀ r : Fin (d + 1), 0 ≤ lam r) :
    IsRealPositiveDefinite (symmCosineTestFun lam) := by
  rw [isRealPositiveDefinite_def]
  have hfn :
      (fun x : Fin d → ℝ => (symmCosineTestFun lam x : ℂ)) =
        fun x => ∑ r : Fin (d + 1),
          lam r • ∑ s ∈ Finset.univ.powersetCard (r : ℕ),
            ∏ j ∈ s, (Real.cos (x j) : ℂ) := by
    ext x
    simp [symmCosineTestFun_apply, symmMultiaffinePoly_apply, elemSymm_eq_sum_powersetCard,
      Complex.real_smul]
  rw [hfn]
  refine TauCeti.IsPositiveDefiniteSub.sum fun r _ => ?_
  refine (TauCeti.IsPositiveDefiniteSub.sum fun s _ => ?_).real_smul (hlam r)
  refine TauCeti.IsPositiveDefiniteSub.prod fun j _ => ?_
  let L : (Fin d → ℝ) →+ ℝ :=
    { toFun := fun x => x j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hL := isRealPositiveDefinite_cos_addMonoidHom L
  rw [isRealPositiveDefinite_def] at hL
  exact hL

/-- Normalization condition (`\eqref{eq:condf0}`):
$f(0) = P(1, \dots, 1) = \sum_{r=0}^d \lambda_r \binom{d}{r}$. -/
theorem symmCosineTestFun_zero {d : ℕ} (lam : Fin (d + 1) → ℝ) :
    symmCosineTestFun lam 0 = ∑ r : Fin (d + 1), lam r * (Nat.choose d r : ℝ) := by
  simp only [symmCosineTestFun_apply, symmMultiaffinePoly_apply, Pi.zero_apply, Real.cos_zero,
    elemSymm_eq_sum_powersetCard, Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Invariance of `elemSymm` under coordinate permutations. -/
private theorem elemSymm_comp_perm {d : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin d))
    (y : Fin d → ℝ) :
    elemSymm r (y ∘ σ) = elemSymm r y := by
  simp only [elemSymm_eq_sum_powersetCard, Function.comp_apply]
  refine Finset.sum_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by simp [hs.2]⟩
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simp [ht.2]⟩
    · ext i
      simp
  · intro s _
    rw [Finset.prod_map]
    rfl

/-- Invariance of `symmMultiaffinePoly` under coordinate permutations. -/
private theorem symmMultiaffinePoly_comp_perm {d : ℕ} (lam : Fin (d + 1) → ℝ)
    (σ : Equiv.Perm (Fin d)) (y : Fin d → ℝ) :
    symmMultiaffinePoly lam (y ∘ σ) = symmMultiaffinePoly lam y := by
  simp only [symmMultiaffinePoly_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [elemSymm_comp_perm]

/-- Symmetry at vectors with a single `-1` entry and remaining entries `1`. -/
theorem symmMultiaffinePoly_update_neg_one_eq {d : ℕ} (hd : 1 ≤ d) (lam : Fin (d + 1) → ℝ)
    (i : Fin d) :
    symmMultiaffinePoly lam (Function.update (fun _ => (1 : ℝ)) i (-1)) =
      symmMultiaffinePoly lam (Function.update (fun _ => (1 : ℝ)) ⟨0, hd⟩ (-1)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hcomp :
      (Function.update (fun _ => (1 : ℝ)) i (-1)) ∘ Equiv.swap i₀ i =
        Function.update (fun _ => (1 : ℝ)) i₀ (-1) := by
    ext k
    simp only [Function.comp_apply, Function.update_apply]
    by_cases hk : k = i₀
    · subst hk
      simp
    · have hne : Equiv.swap i₀ i k ≠ i := by
        rw [ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
        exact hk
      simp [hk, hne]
  rw [← hcomp, symmMultiaffinePoly_comp_perm]

/-- Symmetry at vectors with two distinct `-1` entries and remaining entries `1`. -/
theorem symmMultiaffinePoly_update_two_neg_ones_eq {d : ℕ} (hd2 : 2 ≤ d)
    (lam : Fin (d + 1) → ℝ) {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂) :
    symmMultiaffinePoly lam
        (Function.update (Function.update (fun _ => (1 : ℝ)) i₁ (-1)) i₂ (-1)) =
      symmMultiaffinePoly lam
        (Function.update (Function.update (fun _ => (1 : ℝ)) ⟨0, by omega⟩ (-1))
          ⟨1, hd2⟩ (-1)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁₀ : Fin d := ⟨1, hd2⟩
  have hi₀_ne : i₀ ≠ i₁₀ := by
    simp [i₀, i₁₀, Fin.ext_iff]
  have hex_perm : ∃ σ : Equiv.Perm (Fin d), σ i₀ = i₁ ∧ σ i₁₀ = i₂ := by
    by_cases h1 : i₁ = i₀
    · refine ⟨Equiv.swap i₁₀ i₂, ?_, ?_⟩
      · subst h1
        rw [Equiv.swap_apply_of_ne_of_ne hi₀_ne hi]
      · simp
    · let τ₁ : Equiv.Perm (Fin d) := Equiv.swap i₀ i₁
      let j : Fin d := τ₁.symm i₂
      have hj : j ≠ i₀ := by
        intro hjeq
        have : i₂ = τ₁ i₀ := (Equiv.symm_apply_eq τ₁).mp hjeq
        simp [τ₁] at this
        exact hi this.symm
      refine ⟨τ₁ * Equiv.swap i₁₀ j, ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hi₀_ne hj.symm]
        simp [τ₁]
      · simp [j]
  obtain ⟨σ, hσ0, hσ1⟩ := hex_perm
  have hcomp :
      (Function.update (Function.update (fun _ => (1 : ℝ)) i₁ (-1)) i₂ (-1)) ∘ σ =
        Function.update (Function.update (fun _ => (1 : ℝ)) i₀ (-1)) i₁₀ (-1) := by
    ext k
    simp only [Function.comp_apply, Function.update_apply]
    by_cases hk1 : k = i₁₀
    · subst hk1
      simp [hσ1]
    · have hne2 : σ k ≠ i₂ := by
        intro heq
        apply hk1
        exact σ.injective (heq.trans hσ1.symm)
      by_cases hk0 : k = i₀
      · subst hk0
        simp [hk1, hσ0]
      · have hne1 : σ k ≠ i₁ := by
          intro heq
          apply hk0
          exact σ.injective (heq.trans hσ0.symm)
        simp [hk1, hne2, hk0, hne1]
  rw [← hcomp, symmMultiaffinePoly_comp_perm]

/-- Star-configuration quadratic form (`\eqref{eq:matrix'}`): for $d \ge 1$, $n = d + 1$,
$x_0 = 0$, $x_j = \pi \mathbf{e}_j$ ($1 \le j \le d$), $c = (-1, 1, \dots, 1) \in \mathbb{R}^{d+1}$,
$f(0) = 1$, $a = P(-1, 1, \dots, 1)$, and $P(-1, -1, 1, \dots, 1) = 0$ (when $d \ge 2$),
$$c^T M c = d + 1 - 2 d a - \frac{(d - 1)^2}{d + 1},$$
which is strictly negative if and only if $2 < (d + 1) a$. -/
theorem symmCosineTestFun_star_quadForm {d : ℕ} (hd : 1 ≤ d) (lam : Fin (d + 1) → ℝ)
    (hf0 : symmCosineTestFun lam 0 = 1)
    (hb : ∀ (i₁ i₂ : Fin d), i₁ ≠ i₂ →
      symmMultiaffinePoly lam
        (Function.update (Function.update (fun _ => (1 : ℝ)) i₁ (-1)) i₂ (-1)) = 0) :
    let x : Fin (d + 1) → (Fin d → ℝ) := Fin.cases 0 (fun j => Pi.single j Real.pi)
    let c : Fin (d + 1) → ℝ := Fin.cases (-1) (fun _ => 1)
    let a : ℝ := symmMultiaffinePoly lam (Function.update (fun _ => (1 : ℝ)) ⟨0, hd⟩ (-1))
    (∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        c j * c k * (symmCosineTestFun lam (x j - x k) - ((d + 1 : ℝ))⁻¹) =
      (d + 1 : ℝ) - 2 * (d : ℝ) * a - ((d : ℝ) - 1) ^ 2 / (d + 1 : ℝ)) ∧
    ((∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
        c j * c k * (symmCosineTestFun lam (x j - x k) - ((d + 1 : ℝ))⁻¹) < 0) ↔
      2 < ((d : ℝ) + 1) * a) := by
  intro x c a
  have hcos_single : ∀ i : Fin d,
      (fun l : Fin d => Real.cos ((Pi.single i Real.pi : Fin d → ℝ) l)) =
        Function.update (fun _ => (1 : ℝ)) i (-1) := by
    intro i
    ext l
    by_cases hli : l = i
    · subst hli
      simp
    · simp [hli]
  have hcos_neg_single : ∀ i : Fin d,
      (fun l : Fin d => Real.cos ((-Pi.single i Real.pi : Fin d → ℝ) l)) =
        Function.update (fun _ => (1 : ℝ)) i (-1) := by
    intro i
    ext l
    rw [Pi.neg_apply, Real.cos_neg]
    exact congr_fun (hcos_single i) l
  have hcos_diff : ∀ {i₁ i₂ : Fin d}, i₁ ≠ i₂ →
      (fun l : Fin d =>
        Real.cos (((Pi.single i₁ Real.pi - Pi.single i₂ Real.pi : Fin d → ℝ)) l)) =
        Function.update (Function.update (fun _ => (1 : ℝ)) i₁ (-1)) i₂ (-1) := by
    intro i₁ i₂ hi
    ext l
    simp only [Pi.sub_apply, Function.update_apply]
    by_cases hl2 : l = i₂
    · subst hl2
      simp [hi.symm]
    · by_cases hl1 : l = i₁
      · subst hl1
        simp [hl2]
      · simp [hl2, hl1]
  have hf_single : ∀ i : Fin d, symmCosineTestFun lam (Pi.single i Real.pi) = a := by
    intro i
    rw [symmCosineTestFun_apply, hcos_single]
    exact symmMultiaffinePoly_update_neg_one_eq hd lam i
  have hf_neg_single : ∀ i : Fin d, symmCosineTestFun lam (-Pi.single i Real.pi) = a := by
    intro i
    rw [symmCosineTestFun_apply, hcos_neg_single]
    exact symmMultiaffinePoly_update_neg_one_eq hd lam i
  have hf_diff : ∀ {i₁ i₂ : Fin d}, i₁ ≠ i₂ →
      symmCosineTestFun lam (Pi.single i₁ Real.pi - Pi.single i₂ Real.pi) = 0 := by
    intro i₁ i₂ hi
    rw [symmCosineTestFun_apply, hcos_diff hi]
    exact hb i₁ i₂ hi
  have hc_sum : ∑ j : Fin (d + 1), c j = (d : ℝ) - 1 := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hquad_kernel :
      ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          c j * c k * symmCosineTestFun lam (x j - x k) =
        (d + 1 : ℝ) - 2 * (d : ℝ) * a := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, c, x, Fin.cases_zero, Fin.cases_succ, zero_sub, sub_zero,
      neg_zero, hf0, hf_neg_single, hf_single, one_mul]
    have hinner :
        ∑ j : Fin d, ∑ k : Fin d,
            symmCosineTestFun lam (Pi.single j Real.pi - Pi.single k Real.pi) =
          (d : ℝ) := by
      have hrow : ∀ j : Fin d,
          ∑ k : Fin d,
              symmCosineTestFun lam (Pi.single j Real.pi - Pi.single k Real.pi) =
            1 := by
        intro j
        rw [Finset.sum_eq_single j]
        · rw [sub_self, hf0]
        · intro k _ hkj
          exact hf_diff hkj.symm
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
      simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib, hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hquad_eq :
      ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
          c j * c k * (symmCosineTestFun lam (x j - x k) - ((d + 1 : ℝ))⁻¹) =
        (d + 1 : ℝ) - 2 * (d : ℝ) * a - ((d : ℝ) - 1) ^ 2 / (d + 1 : ℝ) := by
    have hsplit :
        ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
            c j * c k * (symmCosineTestFun lam (x j - x k) - ((d + 1 : ℝ))⁻¹) =
          (∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
              c j * c k * symmCosineTestFun lam (x j - x k)) -
            ((d + 1 : ℝ))⁻¹ * (∑ j : Fin (d + 1), c j) ^ 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib, sq, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit, hquad_kernel, hc_sum, div_eq_mul_inv]
    ring
  refine ⟨hquad_eq, ?_⟩
  rw [hquad_eq]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hid :
      ((d + 1 : ℝ) - 2 * (d : ℝ) * a - ((d : ℝ) - 1) ^ 2 / (d + 1 : ℝ)) *
          ((d : ℝ) + 1) =
        2 * (d : ℝ) * (2 - ((d : ℝ) + 1) * a) := by
    field_simp
    ring
  constructor
  · intro hlt
    have hmul :
        ((d + 1 : ℝ) - 2 * (d : ℝ) * a - ((d : ℝ) - 1) ^ 2 / (d + 1 : ℝ)) *
            ((d : ℝ) + 1) < 0 :=
      mul_neg_of_neg_of_pos hlt hd1_pos
    rw [hid] at hmul
    nlinarith
  · intro hgt
    have hmul :
        ((d + 1 : ℝ) - 2 * (d : ℝ) * a - ((d : ℝ) - 1) ^ 2 / (d + 1 : ℝ)) *
            ((d : ℝ) + 1) < 0 := by
      rw [hid]
      nlinarith
    exact neg_of_mul_neg_left hmul hd1_pos.le

end SymmetricMultiaffineFamily

end Papers.arxiv_2609_21733
