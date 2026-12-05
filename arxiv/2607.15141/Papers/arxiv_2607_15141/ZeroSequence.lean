module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov, "Perfectly equidistributed
Quasi-Monte Carlo sequences from Artin-Schreier polynomials", arXiv:2607.15141 (v1),
https://arxiv.org/abs/2607.15141v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2607_15141.DigitalNet
public import Papers.arxiv_2607_15141.PascalMatrix

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Finite Net-Check Criterion for Tensorized Pascal Powers and Faure's Theorem

This module formalizes the polynomial-shift and divisibility proof of Theorem 2 (`\label{thm:main}`,
Section 5, lines 438–618) and Faure's Theorem (Section 6, line 701) from Bonneel, Coeurjolly, and
Ostromoukhov (arXiv:2607.15141v1) on the canonical QMC carriers (`QMC.IsTMSNet`,
`QMC.IsDigitalTSSequence`, `QMC.digitalNetPoint`, `QMC.subMatrix`) from
`PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet` and
`PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalSequence`.

Given $s$ infinite tensorized Pascal power matrices $K^{(\alpha_i)} = \mathcal{P}^{\alpha_i}
\otimes W_i$ with pairwise-distinct shift parameters $\alpha_i$ and invertible $e \times e$ blocks
$W_i$, Theorem 2 establishes that if the leading $m' \times m'$ submatrices generate a
$(0, m', s)$-net for every $1 \le m' \le s(e - 1)$, then the infinite matrices generate a canonical
digital $(0, s)$-sequence (`QMC.IsDigitalTSSequence b 0 s`). Specializing to $e = 1$ and $W_i = I_1$
(where the finite check bound $s(e - 1) = 0$ is vacuous) yields Faure's theorem that distinct Pascal
power matrices $\mathcal{P}^{\alpha_i}$ always form a digital $(0, s)$-sequence, together with its
common diagonal-conjugation corollary used in Proposition 3.

## Main declarations

* `Papers.arxiv_2607_15141.tensorPascalEntry`: infinite tensorized Pascal power matrix entry
  function $(\mathcal{P}^\alpha \otimes W)_{u, v} =
  \binom{\lfloor v/e \rfloor}{\lfloor u/e \rfloor}
  \alpha^{\lfloor v/e \rfloor - \lfloor u/e \rfloor} W_{u \bmod e, v \bmod e}$.
* `Papers.arxiv_2607_15141.blockVecToPoly`: decomposition of a vector $v \in R^m$ into $e$
  component polynomials $F_c(X) = \sum_{\ell \ge 0} v_{\ell e + c} X^\ell \in R[X]$.
* `Papers.arxiv_2607_15141.coeff_blockVecToPoly`,
  `Papers.arxiv_2607_15141.blockVecToPoly_eq_zero_iff`,
  `Papers.arxiv_2607_15141.coeff_blockVecToPoly_eq_zero_of_le`: coefficient extraction and
  degree/support bounds for `blockVecToPoly`.
* `Papers.arxiv_2607_15141.subMatrix_tensorPascalEntry_mulVec`: block-row polynomial-shift
  formula relating multiplication by `QMC.subMatrix (tensorPascalEntry he α W) m` to the shifted
  polynomial coefficients $\mathrm{coeff}_{X^q} F(X + \alpha)$.
* `Papers.arxiv_2607_15141.forall_coeff_comp_X_add_C_eq_zero_iff_pow_dvd`: vanishing of the first
  $q$ coefficients of $f(X + \alpha)$ is equivalent to $(X - \alpha)^q \mid f(X)$.
* `Papers.arxiv_2607_15141.shiftProdPoly`, `Papers.arxiv_2607_15141.shiftProdPolyErase`,
  `Papers.arxiv_2607_15141.eval_shiftProdPolyErase_ne_zero`,
  `Papers.arxiv_2607_15141.shiftProdPoly_dvd_of_forall_coeff_comp_eq_zero`,
  `Papers.arxiv_2607_15141.coeff_comp_X_add_C_shiftProdPoly_mul`: properties of the product
  polynomial $\Phi(X) = \prod_i (X - \alpha_i)^{q_i}$ and cofactor
  $\Phi_i(X) = \prod_{j \ne i} (X - \alpha_j)^{q_j}$.
* `Papers.arxiv_2607_15141.compoundMatrix_tensorPascalEntry_det_ne_zero_of_le`: main
  compound-matrix determinant reduction from arbitrary size $m \ge 0$ to remainder size
  $R = \sum_i (d_i \bmod e) \le s(e - 1)$.
* `Papers.arxiv_2607_15141.isDigitalSeqNonDegenerate_tensorPascalEntry`,
  `Papers.arxiv_2607_15141.isDigitalTSSequence_tensorPascalEntry_of_le`: non-degeneracy and
  canonical digital $(0, s)$-sequence criterion for tensorized Pascal power matrices over `ZMod b`
  (Theorem 2).
* `Papers.arxiv_2607_15141.subMatrix_tensorPascalEntry_one`,
  `Papers.arxiv_2607_15141.compoundMatrix_pascalMatrix_det_ne_zero`,
  `Papers.arxiv_2607_15141.isDigitalSeqNonDegenerate_pascalEntry`,
  `Papers.arxiv_2607_15141.isDigitalTSSequence_pascalMatrix`: Faure's Theorem on non-singularity
  of compound Pascal power matrices and the canonical digital $(0, s)$-sequence property of Pascal
  powers.
* `Papers.arxiv_2607_15141.compoundMatrix_diagonal_conj_pascalMatrix_det_ne_zero`:
  non-singularity of compound matrices of common diagonal conjugates
  $\Delta \mathcal{P}^{\alpha_i} \Delta^{-1}$.

## Source correspondence

* Section 5, Theorem 2 (`\label{thm:main}`, lines 438–443) and its proof (lines 556–607):
  `tensorPascalEntry`, `blockVecToPoly`, `subMatrix_tensorPascalEntry_mulVec`,
  `forall_coeff_comp_X_add_C_eq_zero_iff_pow_dvd`, `shiftProdPoly`, `shiftProdPolyErase`,
  `coeff_comp_X_add_C_shiftProdPoly_mul`, `compoundMatrix_tensorPascalEntry_det_ne_zero_of_le`,
  `isDigitalSeqNonDegenerate_tensorPascalEntry`, `isDigitalTSSequence_tensorPascalEntry_of_le`.
* Section 6, proof of Proposition 3 (`\label{prop:init}`, lines 696–704) and Faure's Theorem:
  `subMatrix_tensorPascalEntry_one`, `compoundMatrix_pascalMatrix_det_ne_zero`,
  `isDigitalSeqNonDegenerate_pascalEntry`, `isDigitalTSSequence_pascalMatrix`,
  `compoundMatrix_diagonal_conj_pascalMatrix_det_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15141

open Matrix Polynomial

/-! ### 1. Tensorized Pascal Matrix Entries and Vector Polynomial Representation -/

section TensorPascal

variable {R : Type*} [CommRing R]

/-- The infinite tensorized Pascal power matrix entry function
$(\mathcal{P}^\alpha \otimes W)_{u, v} = \binom{\lfloor v/e \rfloor}{\lfloor u/e \rfloor}
\alpha^{\lfloor v/e \rfloor - \lfloor u/e \rfloor} W_{u \bmod e, v \bmod e}$ for block size
$e \ge 1$, shift parameter $\alpha \in R$, and $e \times e$ block matrix $W$. -/
def tensorPascalEntry {e : ℕ} (he : 1 ≤ e) (α : R)
    (W : Matrix (Fin e) (Fin e) R) (u v : ℕ) : R :=
  (((Nat.choose (v / e) (u / e) : ℕ) : R) * α ^ (v / e - u / e)) *
    W ⟨u % e, Nat.mod_lt u he⟩ ⟨v % e, Nat.mod_lt v he⟩

/-- Defining equation for `tensorPascalEntry`. -/
theorem tensorPascalEntry_def {e : ℕ} (he : 1 ≤ e) (α : R)
    (W : Matrix (Fin e) (Fin e) R) :
    tensorPascalEntry he α W = fun u v ↦
      (((Nat.choose (v / e) (u / e) : ℕ) : R) * α ^ (v / e - u / e)) *
        W ⟨u % e, Nat.mod_lt u he⟩ ⟨v % e, Nat.mod_lt v he⟩ := by
  rfl

@[simp, grind =]
theorem tensorPascalEntry_apply {e : ℕ} (he : 1 ≤ e) (α : R)
    (W : Matrix (Fin e) (Fin e) R) (u v : ℕ) :
    tensorPascalEntry he α W u v =
      (((Nat.choose (v / e) (u / e) : ℕ) : R) * α ^ (v / e - u / e)) *
        W ⟨u % e, Nat.mod_lt u he⟩ ⟨v % e, Nat.mod_lt v he⟩ := by
  rfl

/-- Entries of `tensorPascalEntry` strictly below the block diagonal (`v / e < u / e`) vanish. -/
theorem tensorPascalEntry_eq_zero_of_div_gt {e : ℕ} (he : 1 ≤ e) (α : R)
    (W : Matrix (Fin e) (Fin e) R) {u v : ℕ} (h : v / e < u / e) :
    tensorPascalEntry he α W u v = 0 := by
  simp [Nat.choose_eq_zero_of_lt h]

/-- The $c$-th component polynomial
$F_c(X) = \sum_{j < m,\, j \bmod e = c} v_j X^{\lfloor j/e \rfloor} \in R[X]$ of a vector
$v \in R^m$ grouped into blocks of length $e$. -/
noncomputable def blockVecToPoly {e m : ℕ} (v : Fin m → R) (c : Fin e) : R[X] :=
  ∑ j : Fin m, if (j : ℕ) % e = (c : ℕ) then
    Polynomial.C (v j) * Polynomial.X ^ ((j : ℕ) / e)
  else 0

/-- Defining equation for `blockVecToPoly`. -/
theorem blockVecToPoly_def {e m : ℕ} (v : Fin m → R) (c : Fin e) :
    blockVecToPoly v c =
      ∑ j : Fin m, if (j : ℕ) % e = (c : ℕ) then
        Polynomial.C (v j) * Polynomial.X ^ ((j : ℕ) / e)
      else 0 := by
  rfl

/-- Coefficient extraction for `blockVecToPoly`: the $q$-th coefficient of the $c$-th component
polynomial is $v_{q e + c}$ if $q e + c < m$, and $0$ otherwise. -/
theorem coeff_blockVecToPoly {e m : ℕ} (v : Fin m → R) (c : Fin e) (q : ℕ) :
    (blockVecToPoly v c).coeff q =
      if h : q * e + (c : ℕ) < m then v ⟨q * e + (c : ℕ), h⟩ else 0 := by
  have he : 0 < e := Nat.lt_of_le_of_lt (Nat.zero_le (c : ℕ)) c.isLt
  rw [blockVecToPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [apply_ite (fun p : R[X] ↦ p.coeff q), Polynomial.coeff_zero, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨q * e + (c : ℕ), h⟩]
    · have hmod : (q * e + (c : ℕ)) % e = (c : ℕ) := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
      have hdiv : (q * e + (c : ℕ)) / e = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
      simp [hmod, hdiv]
    · intro j _ hj
      split_ifs with hmod hdiv
      · exfalso
        apply hj
        ext
        dsimp
        rw [hdiv, ← hmod, Nat.div_add_mod']
      · rfl
      · rfl
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hmod hdiv
    · exfalso
      apply h
      have hj : q * e + (c : ℕ) = (j : ℕ) := by
        rw [hdiv, ← hmod, Nat.div_add_mod']
      rw [hj]
      exact j.isLt
    · rfl
    · rfl

/-- All coefficients of `blockVecToPoly v c` at block indices $q$ with $m \le q e + c$ vanish. -/
theorem coeff_blockVecToPoly_eq_zero_of_le {e m : ℕ}
    (v : Fin m → R) (c : Fin e) {q : ℕ} (hq : m ≤ q * e + (c : ℕ)) :
    (blockVecToPoly v c).coeff q = 0 := by
  rw [coeff_blockVecToPoly]
  have hnot : ¬ (q * e + (c : ℕ) < m) := not_lt_of_ge hq
  simp [hnot]

/-- A vector $v \in R^m$ vanishes if and only if all $e$ of its component polynomials
`blockVecToPoly v c` vanish. -/
theorem blockVecToPoly_eq_zero_iff {e m : ℕ} (he : 1 ≤ e) (v : Fin m → R) :
    v = 0 ↔ ∀ c : Fin e, blockVecToPoly v c = 0 := by
  constructor
  · rintro rfl c
    simp [blockVecToPoly_def]
  · intro h
    ext j
    let c : Fin e := ⟨(j : ℕ) % e, Nat.mod_lt (j : ℕ) he⟩
    let q : ℕ := (j : ℕ) / e
    have hj_eq : q * e + (c : ℕ) = (j : ℕ) := Nat.div_add_mod' (j : ℕ) e
    have hj_lt : q * e + (c : ℕ) < m := hj_eq.symm ▸ j.isLt
    have hcoeff := congr_arg (fun p : R[X] ↦ p.coeff q) (h c)
    rw [Polynomial.coeff_zero, coeff_blockVecToPoly] at hcoeff
    have hfin : (⟨q * e + (c : ℕ), hj_lt⟩ : Fin m) = j := Fin.ext hj_eq
    simpa [hj_lt, hfin] using hcoeff

private lemma coeff_X_add_C_pow_eq (α : R) (n k : ℕ) :
    ((Polynomial.X + Polynomial.C α) ^ n).coeff k = ((n.choose k : ℕ) : R) * α ^ (n - k) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  simp_rw [← Polynomial.C_pow, Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) k
    (fun m ↦ α ^ (n - m) * ((n.choose m : ℕ) : R))]
  by_cases h : k ∈ Finset.range (n + 1)
  · simp [h, mul_comm]
  · simp only [h, ↓reduceIte]
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at h
    simp [Nat.choose_eq_zero_of_lt h]

/-- Block-row polynomial shift action of `QMC.subMatrix (tensorPascalEntry he α W) m` on
$v \in R^m$: the $u$-th entry of $((\mathcal{P}^\alpha \otimes W)_{[m \times m]}) v$ is the
$(u \bmod e)$-th component of $W \cdot \mathrm{coeff}_{X^{\lfloor u/e \rfloor}} F(X + \alpha)$. -/
theorem subMatrix_tensorPascalEntry_mulVec {e m : ℕ}
    (he : 1 ≤ e) (α : R) (W : Matrix (Fin e) (Fin e) R) (v : Fin m → R) (u : Fin m) :
    (QMC.subMatrix (tensorPascalEntry he α W) m).mulVec v u =
      (W.mulVec fun c : Fin e ↦
        ((blockVecToPoly v c).comp (Polynomial.X + Polynomial.C α)).coeff ((u : ℕ) / e))
        ⟨(u : ℕ) % e, Nat.mod_lt (u : ℕ) he⟩ := by
  simp only [Matrix.mulVec, dotProduct, QMC.subMatrix_apply, tensorPascalEntry_apply,
    blockVecToPoly_def, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp_rw [apply_ite (fun p : R[X] ↦
      (p.comp (Polynomial.X + Polynomial.C α)).coeff ((u : ℕ) / e)),
    Polynomial.zero_comp, Polynomial.coeff_zero, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, coeff_X_add_C_pow_eq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single ⟨(j : ℕ) % e, Nat.mod_lt (j : ℕ) he⟩]
  · simp only [↓reduceIte]
    ring
  · intro c _ hc
    have hne : (j : ℕ) % e ≠ (c : ℕ) := fun h ↦ hc (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

end TensorPascal

/-! ### 2. Polynomial Shift Divisibility and Factor Extraction -/

section ShiftDivisibility

/-- For any polynomial $f \in K[X]$, shift parameter $\alpha \in K$, and $q \in \mathbb{N}$, the
first $q$ coefficients of $f(X + \alpha)$ vanish if and only if $(X - \alpha)^q \mid f(X)$. -/
theorem forall_coeff_comp_X_add_C_eq_zero_iff_pow_dvd {K : Type*} [CommRing K]
    (f : K[X]) (α : K) (q : ℕ) :
    (∀ k < q, (f.comp (Polynomial.X + Polynomial.C α)).coeff k = 0) ↔
      (Polynomial.X - Polynomial.C α) ^ q ∣ f := by
  rw [← Polynomial.X_pow_dvd_iff]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h.comp (Polynomial.X - Polynomial.C α), ?_⟩
    have hcomp := congr_arg (fun p : K[X] ↦ p.comp (Polynomial.X - Polynomial.C α)) hh
    simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp] using hcomp
  · rintro ⟨h, rfl⟩
    refine ⟨h.comp (Polynomial.X + Polynomial.C α), ?_⟩
    simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]

/-- The product polynomial $\Phi(X) = \prod_{i=0}^{s-1} (X - \alpha_i)^{q_i} \in K[X]$ associated
to shift parameters $\alpha : \mathrm{Fin}\, s \to K$ and block row counts
$q : \mathrm{Fin}\, s \to \mathbb{N}$. -/
noncomputable def shiftProdPoly {K : Type*} [CommRing K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) : K[X] :=
  ∏ i : Fin s, (Polynomial.X - Polynomial.C (α i)) ^ (q i)

/-- Defining equation for `shiftProdPoly`. -/
theorem shiftProdPoly_def {K : Type*} [CommRing K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) :
    shiftProdPoly α q = ∏ i : Fin s, (Polynomial.X - Polynomial.C (α i)) ^ (q i) := by
  rfl

/-- The cofactor polynomial $\Phi_i(X) = \prod_{j \ne i} (X - \alpha_j)^{q_j} \in K[X]$ obtained
by omitting factor $i$ from $\Phi(X)$. -/
noncomputable def shiftProdPolyErase {K : Type*} [CommRing K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) (i : Fin s) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j)) ^ (q j)

/-- Defining equation for `shiftProdPolyErase`. -/
theorem shiftProdPolyErase_def {K : Type*} [CommRing K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) (i : Fin s) :
    shiftProdPolyErase α q i =
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j)) ^ (q j) := by
  rfl

/-- The product polynomial $\Phi(X) = \prod_i (X - \alpha_i)^{q_i}$ is monic. -/
theorem monic_shiftProdPoly {K : Type*} [CommRing K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) :
    (shiftProdPoly α q).Monic := by
  rw [shiftProdPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).pow (q i)

/-- The degree of $\Phi(X) = \prod_i (X - \alpha_i)^{q_i}$ is $Q = \sum_i q_i$. -/
@[simp]
theorem natDegree_shiftProdPoly {K : Type*} [CommRing K] [Nontrivial K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) :
    (shiftProdPoly α q).natDegree = ∑ i : Fin s, q i := by
  rw [shiftProdPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).pow (q i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Polynomial.monic_X_sub_C (α i)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Factorization $\Phi(X) = (X - \alpha_i)^{q_i} \Phi_i(X)$. -/
theorem shiftProdPoly_eq_mul_shiftProdPolyErase {K : Type*} [CommRing K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) (i : Fin s) :
    shiftProdPoly α q =
      (Polynomial.X - Polynomial.C (α i)) ^ (q i) * shiftProdPolyErase α q i := by
  rw [shiftProdPoly_def, shiftProdPolyErase_def]
  exact (Finset.mul_prod_erase Finset.univ
    (fun j ↦ (Polynomial.X - Polynomial.C (α j)) ^ (q j)) (Finset.mem_univ i)).symm

/-- Evaluating $\Phi_i(X)$ at $\alpha_i$ gives $\prod_{j \ne i} (\alpha_i - \alpha_j)^{q_j}$. -/
theorem eval_shiftProdPolyErase {K : Type*} [CommRing K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) (i : Fin s) :
    (shiftProdPolyErase α q i).eval (α i) =
      ∏ j ∈ Finset.univ.erase i, (α i - α j) ^ (q j) := by
  simp [shiftProdPolyErase_def, Polynomial.eval_prod]

/-- When $\alpha_0, \dots, \alpha_{s-1}$ are pairwise distinct over an integral domain,
$\Phi_i(\alpha_i) = \prod_{j \ne i} (\alpha_i - \alpha_j)^{q_j} \ne 0$. -/
theorem eval_shiftProdPolyErase_ne_zero {K : Type*} [CommRing K] [IsDomain K] {s : ℕ}
    {α : Fin s → K} (hα : Function.Injective α) (q : Fin s → ℕ) (i : Fin s) :
    (shiftProdPolyErase α q i).eval (α i) ≠ 0 := by
  rw [eval_shiftProdPolyErase]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero (q j) ?_
  exact sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hj).symm)

/-- Over a field $K$, if $\alpha_0, \dots, \alpha_{s-1}$ are pairwise distinct and the first $q_i$
coefficients of $f(X + \alpha_i)$ vanish for each $i$, then $\Phi(X) = \prod_i (X - \alpha_i)^{q_i}$
divides $f(X)$. -/
theorem shiftProdPoly_dvd_of_forall_coeff_comp_eq_zero {K : Type*} [Field K] {s : ℕ}
    {α : Fin s → K} (hα : Function.Injective α) (q : Fin s → ℕ) (f : K[X])
    (hf : ∀ i : Fin s, ∀ k < q i,
      (f.comp (Polynomial.X + Polynomial.C (α i))).coeff k = 0) :
    shiftProdPoly α q ∣ f := by
  rw [shiftProdPoly_def]
  refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦
    (forall_coeff_comp_X_add_C_eq_zero_iff_pow_dvd f (α i) (q i)).mp (hf i)
  intro i _ j _ hij
  refine IsCoprime.pow ?_
  have hsub : α j - α i ≠ 0 := sub_ne_zero.mpr (hα.ne hij.symm)
  refine ⟨Polynomial.C (α j - α i)⁻¹, -Polynomial.C (α j - α i)⁻¹, ?_⟩
  calc
    Polynomial.C (α j - α i)⁻¹ * (Polynomial.X - Polynomial.C (α i)) +
        -Polynomial.C (α j - α i)⁻¹ * (Polynomial.X - Polynomial.C (α j))
      = Polynomial.C (α j - α i)⁻¹ *
          ((Polynomial.X - Polynomial.C (α i)) - (Polynomial.X - Polynomial.C (α j))) := by ring
    _ = Polynomial.C (α j - α i)⁻¹ * Polynomial.C (α j - α i) := by
        rw [sub_sub_sub_cancel_left, ← Polynomial.C_sub]
    _ = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hsub, Polynomial.C_1]

/-- For $f(X) = \Phi(X) h(X)$, the $X^{q_i}$-coefficient of $f(X + \alpha_i)$ is
$\Phi_i(\alpha_i) h(\alpha_i)$. -/
theorem coeff_comp_X_add_C_shiftProdPoly_mul {K : Type*} [CommRing K] {s : ℕ}
    (α : Fin s → K) (q : Fin s → ℕ) (h : K[X]) (i : Fin s) :
    ((shiftProdPoly α q * h).comp (Polynomial.X + Polynomial.C (α i))).coeff (q i) =
      (shiftProdPolyErase α q i).eval (α i) * h.eval (α i) := by
  have hfac :
      ((shiftProdPoly α q * h).comp (Polynomial.X + Polynomial.C (α i))) =
        Polynomial.X ^ (q i) *
          (((shiftProdPolyErase α q i).comp (Polynomial.X + Polynomial.C (α i))) *
            (h.comp (Polynomial.X + Polynomial.C (α i)))) := by
    rw [shiftProdPoly_eq_mul_shiftProdPolyErase α q i]
    simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, mul_assoc]
  rw [hfac, Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_comp]

end ShiftDivisibility

/-! ### 3. Main Reduction Theorem for Tensorized Pascal Matrices (Theorem 2) -/

section MainReduction

private lemma coeff_eq_zero_of_monic_mul {K : Type*} [CommRing K]
    {P H : K[X]} (hP : P.Monic) {Q k : ℕ} (hdeg : P.natDegree = Q)
    (hzero : ∀ k' ≥ k, (P * H).coeff (Q + k') = 0) :
    H.coeff k = 0 := by
  by_contra hk
  have hH : H ≠ 0 := by
    rintro rfl
    exact hk (Polynomial.coeff_zero k)
  have hle : k ≤ H.natDegree := Polynomial.le_natDegree_of_ne_zero hk
  have hlead_ne : P.leadingCoeff * H.leadingCoeff ≠ 0 := by
    rw [hP.leadingCoeff, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr hH
  have hlead : (P * H).coeff (Q + H.natDegree) ≠ 0 := by
    rw [← hdeg, ← Polynomial.natDegree_mul' hlead_ne, Polynomial.coeff_natDegree,
      Polynomial.leadingCoeff_mul' hlead_ne, hP.leadingCoeff, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr hH
  exact hlead (hzero H.natDegree hle)

private lemma blockVecToPoly_reconstruct {K : Type*} [CommRing K] {e R : ℕ} (he : 1 ≤ e)
    (H : Fin e → K[X])
    (hH_zero : ∀ (c : Fin e) (k : ℕ), R ≤ k * e + (c : ℕ) → (H c).coeff k = 0)
    (c : Fin e) :
    blockVecToPoly
      (fun j : Fin R ↦ (H ⟨(j : ℕ) % e, Nat.mod_lt (j : ℕ) he⟩).coeff ((j : ℕ) / e)) c = H c := by
  ext k
  rw [coeff_blockVecToPoly]
  split_ifs with hlt
  · have hmod : (k * e + (c : ℕ)) % e = (c : ℕ) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    have hdiv : (k * e + (c : ℕ)) / e = k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
    have hfin : (⟨(k * e + (c : ℕ)) % e, Nat.mod_lt _ he⟩ : Fin e) = c := Fin.ext hmod
    dsimp
    rw [hfin, hdiv]
  · exact (hH_zero c k (le_of_not_gt hlt)).symm

private lemma eq_zero_of_mulVec_apply_eq_zero {K : Type*} [Field K] {e : ℕ}
    {W : Matrix (Fin e) (Fin e) K} (hW : W.det ≠ 0) (y : Fin e → K)
    (hy : ∀ r₀ : Fin e, W.mulVec y r₀ = 0) (c : Fin e) :
    y c = 0 := by
  have hmul : W.mulVec y = 0 := funext hy
  have hy0 : y = 0 := by
    rw [← Matrix.one_mulVec y, ← Matrix.nonsing_inv_mul W (Ne.isUnit hW),
      ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  exact congr_fun hy0 c

private lemma coeff_comp_blockVecToPoly_eq_zero_of_complete_block
    {K : Type*} [Field K] {s e m : ℕ} (he : 1 ≤ e)
    (α : Fin s → K) (W : Fin s → Matrix (Fin e) (Fin e) K) (hW : ∀ i : Fin s, (W i).det ≠ 0)
    (d : Fin s → ℕ) (hd : ∑ i : Fin s, d i = m) (v : Fin m → K)
    (hv : ∀ (i : Fin s) (u : Fin m), (u : ℕ) < d i →
      (QMC.subMatrix (tensorPascalEntry he (α i) (W i)) m).mulVec v u = 0)
    (c : Fin e) (i : Fin s) {k : ℕ} (hk : k < d i / e) :
    ((blockVecToPoly v c).comp (Polynomial.X + Polynomial.C (α i))).coeff k = 0 := by
  refine eq_zero_of_mulVec_apply_eq_zero (hW i)
    (fun c' ↦ ((blockVecToPoly v c').comp (Polynomial.X + Polynomial.C (α i))).coeff k)
    (fun r₀ ↦ ?_) c
  have hu_lt_d : k * e + (r₀ : ℕ) < d i := by
    calc
      k * e + (r₀ : ℕ) < k * e + e := Nat.add_lt_add_left r₀.isLt _
      _ = (k + 1) * e := (Nat.succ_mul k e).symm
      _ ≤ (d i / e) * e := Nat.mul_le_mul_right e (Nat.succ_le_of_lt hk)
      _ ≤ d i := Nat.div_mul_le_self (d i) e
  have hu_lt_m : k * e + (r₀ : ℕ) < m := lt_of_lt_of_le hu_lt_d (le_of_sum_eq hd i)
  have hrow := hv i ⟨k * e + (r₀ : ℕ), hu_lt_m⟩ hu_lt_d
  rw [subMatrix_tensorPascalEntry_mulVec] at hrow
  have hdiv : (k * e + (r₀ : ℕ)) / e = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt r₀.isLt, Nat.zero_add]
  have hmod : (k * e + (r₀ : ℕ)) % e = (r₀ : ℕ) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₀.isLt]
  have hfin : (⟨(k * e + (r₀ : ℕ)) % e, Nat.mod_lt _ he⟩ : Fin e) = r₀ := Fin.ext hmod
  rw [hdiv, hfin] at hrow
  exact hrow

/-- **Main Compound-Matrix Reduction Theorem for Tensorized Pascal Powers**:
Let $K$ be a field, $e \ge 1$, $\alpha_0, \dots, \alpha_{s-1} \in K$ pairwise distinct, and
$W_0, \dots, W_{s-1} \in K^{e \times e}$ invertible. If every compound matrix of size
$1 \le m' \le s(e - 1)$ formed from the leading $m' \times m'$ submatrices of
$\mathcal{P}^{\alpha_i} \otimes W_i$ is non-singular, then every compound matrix of any size
$m \ge 0$ is non-singular. -/
theorem compoundMatrix_tensorPascalEntry_det_ne_zero_of_le
    {K : Type*} [Field K] {s e : ℕ} (he : 1 ≤ e)
    (α : Fin s → K) (hα : Function.Injective α)
    (W : Fin s → Matrix (Fin e) (Fin e) K) (hW : ∀ i : Fin s, (W i).det ≠ 0)
    (hsmall : ∀ (m' : ℕ), 1 ≤ m' → m' ≤ s * (e - 1) →
      ∀ (r : Fin s → ℕ) (hr : ∑ i : Fin s, r i = m'),
        (compoundMatrix r hr
          fun i ↦ QMC.subMatrix (tensorPascalEntry he (α i) (W i)) m').det ≠ 0)
    {m : ℕ} (d : Fin s → ℕ) (hd : ∑ i : Fin s, d i = m) :
    (compoundMatrix d hd
      fun i ↦ QMC.subMatrix (tensorPascalEntry he (α i) (W i)) m).det ≠ 0 := by
  rw [compoundMatrix_det_ne_zero_iff_forall_mulVec_eq_zero]
  intro v hv
  let q : Fin s → ℕ := fun i ↦ d i / e
  let r : Fin s → ℕ := fun i ↦ d i % e
  let Q : ℕ := ∑ i : Fin s, q i
  let R : ℕ := ∑ i : Fin s, r i
  have hm_eq : Q * e + R = m := by
    dsimp [Q, R, q, r]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    calc
      ∑ i : Fin s, (d i / e * e + d i % e) = ∑ i : Fin s, d i :=
        Finset.sum_congr rfl fun i _ ↦ Nat.div_add_mod' (d i) e
      _ = m := hd
  have hdvd : ∀ c : Fin e, shiftProdPoly α q ∣ blockVecToPoly v c := fun c ↦
    shiftProdPoly_dvd_of_forall_coeff_comp_eq_zero hα q (blockVecToPoly v c) fun i _ hk ↦
      coeff_comp_blockVecToPoly_eq_zero_of_complete_block he α W hW d hd v hv c i hk
  choose H hH using hdvd
  have hH_zero : ∀ (c : Fin e) (k : ℕ), R ≤ k * e + (c : ℕ) → (H c).coeff k = 0 := by
    intro c k hk
    refine coeff_eq_zero_of_monic_mul (monic_shiftProdPoly α q) (natDegree_shiftProdPoly α q)
      fun k' hk' ↦ ?_
    rw [← hH c]
    refine coeff_blockVecToPoly_eq_zero_of_le v c ?_
    have hle : k * e ≤ k' * e := Nat.mul_le_mul_right e hk'
    calc
      m = Q * e + R := hm_eq.symm
      _ ≤ Q * e + (k * e + (c : ℕ)) := Nat.add_le_add_left hk _
      _ ≤ Q * e + (k' * e + (c : ℕ)) := by omega
      _ = (Q + k') * e + (c : ℕ) := by ring
  let w : Fin R → K := fun j ↦ (H ⟨(j : ℕ) % e, Nat.mod_lt (j : ℕ) he⟩).coeff ((j : ℕ) / e)
  have hw_poly : ∀ c : Fin e, blockVecToPoly w c = H c :=
    blockVecToPoly_reconstruct he H hH_zero
  have hw_ann :
      ∀ (i : Fin s) (u' : Fin R), (u' : ℕ) < r i →
        (QMC.subMatrix (tensorPascalEntry he (α i) (W i)) R).mulVec w u' = 0 := by
    intro i u' hu'
    have hu'_lt_e : (u' : ℕ) < e := lt_trans hu' (Nat.mod_lt (d i) he)
    have hu_lt_d : q i * e + (u' : ℕ) < d i := by
      calc
        q i * e + (u' : ℕ) < q i * e + r i := Nat.add_lt_add_left hu' _
        _ = d i := Nat.div_add_mod' (d i) e
    have hu_lt_m : q i * e + (u' : ℕ) < m := lt_of_lt_of_le hu_lt_d (le_of_sum_eq hd i)
    have hrow := hv i ⟨q i * e + (u' : ℕ), hu_lt_m⟩ hu_lt_d
    rw [subMatrix_tensorPascalEntry_mulVec] at hrow
    have hdiv : (q i * e + (u' : ℕ)) / e = q i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt hu'_lt_e, Nat.zero_add]
    have hmod : (q i * e + (u' : ℕ)) % e = (u' : ℕ) % e := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    have hfin :
        (⟨(q i * e + (u' : ℕ)) % e, Nat.mod_lt _ he⟩ : Fin e) =
          ⟨(u' : ℕ) % e, Nat.mod_lt _ he⟩ := Fin.ext hmod
    rw [hdiv, hfin] at hrow
    have hvec_eq :
        (fun c : Fin e ↦
          ((blockVecToPoly v c).comp (Polynomial.X + Polynomial.C (α i))).coeff (q i)) =
          (shiftProdPolyErase α q i).eval (α i) •
            (fun c : Fin e ↦
              ((blockVecToPoly w c).comp
                (Polynomial.X + Polynomial.C (α i))).coeff ((u' : ℕ) / e)) := by
      ext c
      rw [hH c, coeff_comp_X_add_C_shiftProdPoly_mul, ← hw_poly c, Pi.smul_apply, smul_eq_mul,
        Nat.div_eq_of_lt hu'_lt_e, Polynomial.coeff_zero_eq_eval_zero]
      simp [Polynomial.eval_comp]
    rw [hvec_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hrow
    have hmul_zero :=
      (mul_eq_zero.mp hrow).resolve_left (eval_shiftProdPolyErase_ne_zero hα q i)
    rw [subMatrix_tensorPascalEntry_mulVec]
    exact hmul_zero
  have hw_zero : w = 0 := by
    rcases Nat.eq_zero_or_pos R with hR0 | hRpos
    · ext j
      exact False.elim (Nat.not_lt_zero j.1 (hR0 ▸ j.2))
    · have hR_le : R ≤ s * (e - 1) := by
        calc
          R = ∑ i : Fin s, r i := rfl
          _ ≤ ∑ _i : Fin s, (e - 1) :=
            Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (Nat.mod_lt (d i) he)
          _ = s * (e - 1) := by simp
      exact (compoundMatrix_det_ne_zero_iff_forall_mulVec_eq_zero r rfl _).mp
        (hsmall R hRpos hR_le r rfl) w hw_ann
  rw [blockVecToPoly_eq_zero_iff he]
  intro c
  rw [hH c, ← hw_poly c, hw_zero, (blockVecToPoly_eq_zero_iff he 0).mp rfl c, mul_zero]

/-- Any family of infinite tensorized Pascal power matrices $\mathcal{P}^{\alpha_i} \otimes W_i$
is block upper-triangular and therefore satisfies the canonical digital-sequence non-degeneracy
condition `QMC.IsDigitalSeqNonDegenerate`. -/
theorem isDigitalSeqNonDegenerate_tensorPascalEntry
    {b s e : ℕ} (hb : 1 < b) (he : 1 ≤ e) (α : Fin s → ZMod b)
    (W : Fin s → Matrix (Fin e) (Fin e) (ZMod b)) :
    QMC.IsDigitalSeqNonDegenerate b s (fun i ↦ tensorPascalEntry he (α i) (W i)) := by
  refine QMC.isDigitalSeqNonDegenerate_of_finite_col_support hb fun j r ↦ ⟨(r / e + 1) * e, ?_⟩
  intro i hi
  refine tensorPascalEntry_eq_zero_of_div_gt he (α j) (W j) ?_
  calc
    r / e < r / e + 1 := Nat.lt_succ_self _
    _ = ((r / e + 1) * e) / e := (Nat.mul_div_cancel _ he).symm
    _ ≤ i / e := Nat.div_le_div_right hi

/-- **Finite Net-Check Criterion for Tensorized Pascal Powers**:
Over $\mathrm{GF}(b)$ (`ZMod b` with prime $b$) and dimension $s \ge 1$, given $s$ tensorized
Pascal power matrices $\mathcal{P}^{\alpha_i} \otimes W_i$ with pairwise-distinct
$\alpha_i \in \mathrm{GF}(b)$ and invertible $W_i \in \mathrm{GF}(b)^{e \times e}$ ($e \ge 1$), if
their leading $m \times m$ submatrices generate a $(0, m, s)$-net in base $b$ for every
$1 \le m \le s(e - 1)$, then they generate a canonical digital $(0, s)$-sequence in base $b$. -/
theorem isDigitalTSSequence_tensorPascalEntry_of_le
    {b s e : ℕ} [Fact b.Prime] (hs : 1 ≤ s) (he : 1 ≤ e)
    (α : Fin s → ZMod b) (hα : Function.Injective α)
    (W : Fin s → Matrix (Fin e) (Fin e) (ZMod b)) (hW : ∀ i : Fin s, (W i).det ≠ 0)
    (hsmall : ∀ m : ℕ, 1 ≤ m → m ≤ s * (e - 1) →
      QMC.IsTMSNet b 0 m s (QMC.digitalNetPoint b m s
        fun i ↦ QMC.subMatrix (tensorPascalEntry he (α i) (W i)) m)) :
    QMC.IsDigitalTSSequence b 0 s (fun i ↦ tensorPascalEntry he (α i) (W i)) := by
  rw [isDigitalTSSequence_zero_iff_compoundMatrix_det_ne_zero hs
    (isDigitalSeqNonDegenerate_tensorPascalEntry (Fact.out : b.Prime).one_lt he α W)]
  intro m _hm d hd
  refine compoundMatrix_tensorPascalEntry_det_ne_zero_of_le he α hα W hW ?_ d hd
  intro m' hm'1 hm'2 r hr
  exact (isTMSNet_zero_digitalNetPoint_iff_compoundMatrix_det_ne_zero hs _).mp
    (hsmall m' hm'1 hm'2) r hr

end MainReduction

/-! ### 4. Faure's Theorem and Diagonal-Conjugated Pascal `(0, s)`-Sequences -/

section FaureTheorem

/-- Specializing `tensorPascalEntry` to block size $e = 1$ and the $1 \times 1$ identity matrix
yields the scalar Pascal power matrix entries $\binom{v}{u} \alpha^{v - u}$. -/
theorem tensorPascalEntry_one {R : Type*} [CommRing R] (α : R) (u v : ℕ) :
    tensorPascalEntry (e := 1) le_rfl α 1 u v = ((Nat.choose v u : ℕ) : R) * α ^ (v - u) := by
  have hu : (⟨u % 1, Nat.mod_lt u Nat.one_pos⟩ : Fin 1) = 0 := Subsingleton.elim _ _
  have hv : (⟨v % 1, Nat.mod_lt v Nat.one_pos⟩ : Fin 1) = 0 := Subsingleton.elim _ _
  rw [tensorPascalEntry_apply, Nat.div_one, Nat.div_one, hu, hv, Matrix.one_apply_eq, mul_one]

/-- The leading $m \times m$ submatrix of `tensorPascalEntry (e := 1) le_rfl α 1` is
`pascalMatrix m α`. -/
@[simp]
theorem subMatrix_tensorPascalEntry_one {R : Type*} [CommRing R] (m : ℕ) (α : R) :
    QMC.subMatrix (tensorPascalEntry (e := 1) le_rfl α 1) m = pascalMatrix m α := by
  ext i j
  rw [QMC.subMatrix_apply, tensorPascalEntry_one, pascalMatrix_apply]

/-- **Faure's Theorem (Compound Determinant Form)**:
Over any field $K$, for pairwise-distinct shift parameters $\alpha_0, \dots, \alpha_{s-1} \in K$
and any row-count partition $\sum_{i=0}^{s-1} d_i = m$, the compound matrix formed by stacking the
first $d_i$ rows of the Pascal power matrices $\mathcal{P}^{\alpha_i}_{[m \times m]}$ has non-zero
determinant. -/
theorem compoundMatrix_pascalMatrix_det_ne_zero
    {K : Type*} [Field K] {s m : ℕ} (α : Fin s → K) (hα : Function.Injective α)
    (d : Fin s → ℕ) (hd : ∑ i : Fin s, d i = m) :
    (compoundMatrix d hd fun i ↦ pascalMatrix m (α i)).det ≠ 0 := by
  simpa only [subMatrix_tensorPascalEntry_one] using
    compoundMatrix_tensorPascalEntry_det_ne_zero_of_le (e := 1) le_rfl α hα (fun _ ↦ 1)
      (fun _ ↦ by simp) (fun m' hm'1 hm'2 ↦ by omega) d hd

/-- Any family of infinite upper-triangular Pascal power matrices $\mathcal{P}^{\alpha_i}$ has
finite column support and therefore satisfies `QMC.IsDigitalSeqNonDegenerate`. -/
theorem isDigitalSeqNonDegenerate_pascalEntry
    {b s : ℕ} (hb : 1 < b) (α : Fin s → ZMod b) :
    QMC.IsDigitalSeqNonDegenerate b s
      (fun i u v ↦ ((Nat.choose v u : ℕ) : ZMod b) * (α i) ^ (v - u)) := by
  refine QMC.isDigitalSeqNonDegenerate_of_finite_col_support hb fun j r ↦ ⟨r + 1, ?_⟩
  intro i hi
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hi)]

/-- **Faure's Theorem (Canonical Digital `(0, s)`-Sequence Form)**:
Over $\mathrm{GF}(b)$ (`ZMod b` with prime $b$) and dimension $s \ge 1$, any family of $s$ infinite
Pascal power matrices $\mathcal{P}^{\alpha_i}$ with pairwise-distinct shift parameters
$\alpha_i \in \mathrm{GF}(b)$ generates a canonical digital $(0, s)$-sequence in base $b$. -/
theorem isDigitalTSSequence_pascalMatrix
    {b s : ℕ} [Fact b.Prime] (hs : 1 ≤ s) (α : Fin s → ZMod b) (hα : Function.Injective α) :
    QMC.IsDigitalTSSequence b 0 s (fun i u v ↦
      ((Nat.choose v u : ℕ) : ZMod b) * (α i) ^ (v - u)) := by
  rw [isDigitalTSSequence_zero_iff_compoundMatrix_det_ne_zero hs
    (isDigitalSeqNonDegenerate_pascalEntry (Fact.out : b.Prime).one_lt α)]
  intro m _hm d hd
  have hsub :
      (fun i : Fin s ↦
        QMC.subMatrix (fun u v ↦ ((Nat.choose v u : ℕ) : ZMod b) * (α i) ^ (v - u)) m) =
        fun i : Fin s ↦ pascalMatrix m (α i) := by
    ext i u v
    simp [QMC.subMatrix_apply, pascalMatrix_apply]
  rw [hsub]
  exact compoundMatrix_pascalMatrix_det_ne_zero α hα d hd

/-- Common invertible diagonal conjugates $\Delta \mathcal{P}^{\alpha_i}_{[m \times m]} \Delta^{-1}$
of Pascal power matrices with pairwise-distinct parameters $\alpha_i$ have non-singular compound
matrices for every row-count partition $\sum_i d_i = m$. -/
theorem compoundMatrix_diagonal_conj_pascalMatrix_det_ne_zero
    {K : Type*} [Field K] {s m : ℕ} (α : Fin s → K) (hα : Function.Injective α)
    (δ : Fin m → K) (hδ : ∀ u : Fin m, δ u ≠ 0)
    (d : Fin s → ℕ) (hd : ∑ i : Fin s, d i = m) :
    let Δ := Matrix.diagonal δ
    (compoundMatrix d hd fun i ↦ Δ * pascalMatrix m (α i) * Δ⁻¹).det ≠ 0 :=
  (compoundMatrix_det_ne_zero_iff_of_diagonal_conj d hd hδ
    (fun i ↦ pascalMatrix m (α i))).mpr (compoundMatrix_pascalMatrix_det_ne_zero α hα d hd)

end FaureTheorem

end Papers.arxiv_2607_15141
