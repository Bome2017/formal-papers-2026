module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralSet
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2609_08745.Marginals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Generic Interleaved Polynomial Functionals and Symmetrized Kernels

This module formalizes Sections I, II-D, and II-E of
`arXiv:2609.08745v1`:
1. The generic interleaved polynomial carrier `InterleavedTerm` and `InterleavedPoly`, indexed
constructor `InterleavedPoly.ofIndexed`, evaluation
   `evalPoly`, homogenized evaluation `evalPolyHom`, and real-valuedness on Hermitian states
   `InterleavedPoly.IsRealOnHermitian`.
2. Analytical matrix gradient `termGrad` and `polyGrad`, directional differentiation
`hasDerivAt_evalPoly`,
   uniqueness `polyGrad_unique`, and Hermiticity preservation
   `isHermitian_polyGrad_of_isRealOnHermitian`.
3. The permutation-invariant finite-copy kernel construction `termRawKernel`, `padTermKernel`,
   `genericSymKernelRaw`, and `genericSymKernel`, along with unbiased
   expectation identities on i.i.d. tensor powers `ρ^{⊗ k}`.
4. The gradient-marginal equivalence (`\label{lemma:generic_poly_algebraic}`,
   `firstMarginalKernel_genericSymKernelRaw`, `firstMarginalKernel_genericSymKernel`) with explicit
   homogenization padding shift `polyPaddingShift`, the traceless directional coincidence
   corollary, and the Section II-E remark on the
   necessity of traceless perturbations (`polyPaddingShift_eq_zero_of_homogeneous`,
   `exists_not_trace_mul_firstMarginalKernel_eq_polyGrad`).

## Main declarations

* `Papers.arxiv_2609_08745.InterleavedTerm`, `Papers.arxiv_2609_08745.InterleavedPoly`,
  `Papers.arxiv_2609_08745.InterleavedPoly.ofIndexed`,
  `Papers.arxiv_2609_08745.evalTerm`, `Papers.arxiv_2609_08745.evalPoly`,
  `Papers.arxiv_2609_08745.evalPolyHom`,
  `Papers.arxiv_2609_08745.InterleavedPoly.IsRealOnHermitian`.
* `Papers.arxiv_2609_08745.termGrad`, `Papers.arxiv_2609_08745.polyGrad`,
  `Papers.arxiv_2609_08745.hasDerivAt_evalPoly`, `Papers.arxiv_2609_08745.polyGrad_unique`,
  `Papers.arxiv_2609_08745.isHermitian_polyGrad_of_isRealOnHermitian`.
* `Papers.arxiv_2609_08745.termRawKernel`, `Papers.arxiv_2609_08745.padTermKernel`,
  `Papers.arxiv_2609_08745.genericSymKernelRaw`, `Papers.arxiv_2609_08745.genericSymKernel`,
  `Papers.arxiv_2609_08745.qExpect_genericSymKernel`.
* `Papers.arxiv_2609_08745.polyPaddingShift`,
  `Papers.arxiv_2609_08745.hasDerivAt_evalPolyHom`,
  `Papers.arxiv_2609_08745.firstMarginalKernel_genericSymKernelRaw`,
  `Papers.arxiv_2609_08745.firstMarginalKernel_genericSymKernel`,
  `Papers.arxiv_2609_08745.trace_mul_firstMarginalKernel_genericSymKernel_of_trace_zero`,
  `Papers.arxiv_2609_08745.polyPaddingShift_eq_zero_of_homogeneous`,
  `Papers.arxiv_2609_08745.firstMarginalKernel_genericSymKernel_of_homogeneous`,
  `Papers.arxiv_2609_08745.exists_not_trace_mul_firstMarginalKernel_eq_polyGrad`.

## Source correspondence

Source file: `main.tex` (`arXiv:2609.08745v1`, Section I,
Section II-D, and Section II-E).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section GenericPoly

/-! ### Generic Interleaved Polynomial Representation -/

/-- A single interleaved monomial term `coeff * Tr[∏_{j=0}^{m} (mats j * ρ)]` of degree
`m + 1 ≥ 1` in the unknown state `ρ`. -/
@[ext]
structure InterleavedTerm (d : Type*) where
  /-- Degree minus one (`m + 1 ≥ 1`). -/
  m : ℕ
  /-- Scalar prefactor of the monomial term. -/
  coeff : ℂ
  /-- Constant coefficient matrices `A_0, ..., A_m` interleaving `ρ`. -/
  mats : Fin (m + 1) → Matrix d d ℂ

/-- A generic scalar-valued polynomial functional given by a constant
term plus a finite sum of interleaved monomials of degree bounded by `maxDeg`. -/
@[ext]
structure InterleavedPoly (d : Type*) where
  /-- Constant scalar term `c₀`. -/
  constTerm : ℂ
  /-- Ambient maximum polynomial degree `k` used for kernel padding. -/
  maxDeg : ℕ
  /-- List of interleaved monomial terms of degree at most `maxDeg`. -/
  terms : List (InterleavedTerm d)
  /-- Every term has degree `t.m + 1 ≤ maxDeg`. -/
  deg_le : ∀ t ∈ terms, t.m + 1 ≤ maxDeg

/-- Construct an `InterleavedPoly` from degree-indexed coefficient matrices
`c₀ + ∑_{i=0}^{k-1} Tr[∏_{j=0}^{i} (A i j * ρ)]` matching `\label{eq:generic_poly}`. -/
def InterleavedPoly.ofIndexed {d : Type*} (k : ℕ) (c₀ : ℂ)
    (A : (i : Fin k) → Fin (i.1 + 1) → Matrix d d ℂ) : InterleavedPoly d where
  constTerm := c₀
  maxDeg := k
  terms := List.ofFn fun i : Fin k ↦ ⟨i.1, 1, A i⟩
  deg_le := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact i.isLt

section Eval

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Evaluate a single interleaved monomial term `t` at matrix `ρ`. -/
def evalTerm (t : InterleavedTerm d) (ρ : Matrix d d ℂ) : ℂ :=
  t.coeff * (finMatProd fun j ↦ t.mats j * ρ).trace

theorem evalTerm_def (t : InterleavedTerm d) (ρ : Matrix d d ℂ) :
    evalTerm t ρ = t.coeff * (finMatProd fun j ↦ t.mats j * ρ).trace :=
  rfl

/-- Evaluate a generic interleaved polynomial `P` at matrix `ρ`. -/
def evalPoly (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : ℂ :=
  P.constTerm + (P.terms.map fun t ↦ evalTerm t ρ).sum

theorem evalPoly_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    evalPoly P ρ = P.constTerm + (P.terms.map fun t ↦ evalTerm t ρ).sum :=
  rfl

/-- Homogenized polynomial `f_hom(ρ)` obtained by padding each lower-degree term with
`(Tr[ρ]) ^ (maxDeg - (t.m + 1))`. -/
def evalPolyHom (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : ℂ :=
  P.constTerm * ρ.trace ^ P.maxDeg +
    (P.terms.map fun t ↦ evalTerm t ρ * ρ.trace ^ (P.maxDeg - (t.m + 1))).sum

theorem evalPolyHom_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    evalPolyHom P ρ =
      P.constTerm * ρ.trace ^ P.maxDeg +
        (P.terms.map fun t ↦ evalTerm t ρ * ρ.trace ^ (P.maxDeg - (t.m + 1))).sum :=
  rfl

/-- On unit-trace matrices, the homogenized evaluation `evalPolyHom` coincides with `evalPoly`. -/
theorem evalPolyHom_eq_evalPoly (P : InterleavedPoly d) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    evalPolyHom P ρ = evalPoly P ρ := by
  simp [evalPolyHom_def, evalPoly_def, hρ]

/-- Evaluation formula for `InterleavedPoly.ofIndexed`. -/
theorem evalPoly_ofIndexed (k : ℕ) (c₀ : ℂ)
    (A : (i : Fin k) → Fin (i.1 + 1) → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    evalPoly (InterleavedPoly.ofIndexed k c₀ A) ρ =
      c₀ + ∑ i : Fin k, (finMatProd fun j ↦ A i j * ρ).trace := by
  rw [evalPoly_def, InterleavedPoly.ofIndexed]
  dsimp only
  rw [List.map_ofFn, List.sum_ofFn]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [evalTerm_def]

/-- Predicate asserting that `evalPoly P` takes real values on every Hermitian matrix. -/
def InterleavedPoly.IsRealOnHermitian (P : InterleavedPoly d) : Prop :=
  ∀ σ : Matrix d d ℂ, σ.IsHermitian → star (evalPoly P σ) = evalPoly P σ

theorem isRealOnHermitian_iff (P : InterleavedPoly d) :
    P.IsRealOnHermitian ↔
      ∀ σ : Matrix d d ℂ, σ.IsHermitian → star (evalPoly P σ) = evalPoly P σ :=
  Iff.rfl

theorem isRealOnHermitian_iff_im_eq_zero (P : InterleavedPoly d) :
    P.IsRealOnHermitian ↔
      ∀ σ : Matrix d d ℂ, σ.IsHermitian → (evalPoly P σ).im = 0 := by
  simp only [isRealOnHermitian_iff, Complex.star_def, Complex.conj_eq_iff_im]

theorem evalPoly_im_eq_zero {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    (evalPoly P σ).im = 0 :=
  (isRealOnHermitian_iff_im_eq_zero P).mp hP σ hσ

private lemma finMatProd_smul_right {n : ℕ} (A : Fin n → Matrix d d ℂ) (c : ℂ)
    (σ : Matrix d d ℂ) :
    finMatProd (fun j ↦ A j * (c • σ)) = c ^ n • finMatProd (fun j ↦ A j * σ) := by
  induction n with
  | zero => simp [finMatProd_zero]
  | succ n ih =>
    rw [finMatProd_succ, finMatProd_succ, Matrix.mul_smul,
      show Fin.tail (fun j ↦ A j * (c • σ)) = fun j : Fin n ↦ A j.succ * (c • σ) from rfl,
      ih (fun j ↦ A j.succ), Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']
    rfl

private lemma evalTerm_smul (t : InterleavedTerm d) (c : ℂ) (σ : Matrix d d ℂ) :
    evalTerm t (c • σ) = c ^ (t.m + 1) * evalTerm t σ := by
  rw [evalTerm_def, evalTerm_def, finMatProd_smul_right, Matrix.trace_smul, smul_eq_mul]
  ring

private lemma evalPoly_smul_real (P : InterleavedPoly d) (s : ℝ) (σ : Matrix d d ℂ) :
    evalPoly P ((s : ℂ) • σ) =
      P.constTerm + (P.terms.map fun t ↦ (s : ℂ) ^ (t.m + 1) * evalTerm t σ).sum := by
  rw [evalPoly_def]
  congr 2
  exact List.map_congr_left fun t _ ↦ evalTerm_smul t (s : ℂ) σ

/-- Homogenized evaluation `evalPolyHom` scales by `c ^ P.maxDeg` under scalar multiplication. -/
theorem evalPolyHom_smul (P : InterleavedPoly d) (c : ℂ) (σ : Matrix d d ℂ) :
    evalPolyHom P (c • σ) = c ^ P.maxDeg * evalPolyHom P σ := by
  rw [evalPolyHom_def, evalPolyHom_def, Matrix.trace_smul, smul_eq_mul, mul_pow, mul_add]
  congr 1
  · ring
  · have hmap :
        (P.terms.map fun t ↦ evalTerm t (c • σ) * (c * σ.trace) ^ (P.maxDeg - (t.m + 1))) =
          (P.terms.map fun t ↦
            c ^ P.maxDeg * (evalTerm t σ * σ.trace ^ (P.maxDeg - (t.m + 1)))) := by
      refine List.map_congr_left fun t ht ↦ ?_
      rw [evalTerm_smul, mul_pow,
        show c ^ (t.m + 1) * evalTerm t σ *
            (c ^ (P.maxDeg - (t.m + 1)) * σ.trace ^ (P.maxDeg - (t.m + 1))) =
          c ^ (t.m + 1 + (P.maxDeg - (t.m + 1))) *
            (evalTerm t σ * σ.trace ^ (P.maxDeg - (t.m + 1))) by rw [pow_add]; ring,
        Nat.add_sub_of_le (P.deg_le t ht)]
    rw [hmap]
    clear hmap
    induction P.terms with
    | nil => simp
    | cons t ts ih => simp [List.sum_cons, ih, mul_add]

omit [Fintype d] [DecidableEq d] in
private lemma isHermitian_real_smul {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (s : ℝ) :
    ((s : ℂ) • σ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hσ.eq, Complex.star_def, Complex.conj_ofReal]

/-- If `P` is real on Hermitian matrices, then `evalPolyHom P σ` is real for every Hermitian
matrix `σ` (including `Tr[σ] = 0`). -/
theorem evalPolyHom_star_eq {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    star (evalPolyHom P σ) = evalPolyHom P σ := by
  have htr_im : σ.trace.im = 0 :=
    Complex.conj_eq_iff_im.mp (by
      change star σ.trace = σ.trace
      rw [← Matrix.trace_conjTranspose, hσ.eq])
  by_cases htr : σ.trace = 0
  · rw [Complex.star_def, Complex.conj_eq_iff_im]
    by_cases hdeg : P.maxDeg = 0
    · have hnil : P.terms = [] := by
        cases hts : P.terms with
        | nil => rfl
        | cons t _ => exfalso; have := P.deg_le t (hts ▸ List.mem_cons_self); omega
      have hconst : P.constTerm = evalPoly P 0 := by simp [evalPoly_def, hnil]
      rw [evalPolyHom_def, hdeg, hnil]
      simpa [hconst] using evalPoly_im_eq_zero hP (Matrix.isHermitian_zero (n := d) (α := ℂ))
    · have hkpos : 0 < P.maxDeg := Nat.pos_of_ne_zero hdeg
      let b : ℝ := |P.constTerm.im| +
        (P.terms.map fun t ↦ if t.m + 1 = P.maxDeg then 0 else |(evalTerm t σ).im|).sum
      have hb0 : 0 ≤ b := by
        have hsum_nn (l : List (InterleavedTerm d)) :
            0 ≤ (l.map fun t ↦
              if t.m + 1 = P.maxDeg then (0 : ℝ) else |(evalTerm t σ).im|).sum := by
          induction l with
          | nil => simp
          | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_nonneg (by split_ifs <;> positivity) ih
        exact add_nonneg (abs_nonneg _) (hsum_nn P.terms)
      have hle : ∀ s : ℝ, 1 ≤ s → |(evalPolyHom P σ).im| ≤ b / s := by
        intro s hs1
        have hs0 : s ≠ 0 := by linarith
        have him_eval : (evalPoly P ((s : ℂ) • σ)).im / s ^ P.maxDeg = 0 := by
          rw [evalPoly_im_eq_zero hP (isHermitian_real_smul hσ s), zero_div]
        let r : ℝ := P.constTerm.im / s ^ P.maxDeg + (P.terms.map fun t ↦
          if t.m + 1 = P.maxDeg then 0 else (evalTerm t σ).im / s ^ (P.maxDeg - (t.m + 1))).sum
        have hhom_eq : (evalPolyHom P σ).im + r = (evalPoly P ((s : ℂ) • σ)).im / s ^ P.maxDeg := by
          rw [evalPolyHom_def, htr, zero_pow hdeg, mul_zero, zero_add, evalPoly_smul_real,
            Complex.add_im, add_div]
          have hsub (l : List (InterleavedTerm d)) (hl : ∀ t ∈ l, t.m + 1 ≤ P.maxDeg) :
              ((l.map fun t ↦ evalTerm t σ * (0 : ℂ) ^ (P.maxDeg - (t.m + 1))).sum).im +
                  (l.map fun t ↦
                    if t.m + 1 = P.maxDeg then (0 : ℝ)
                    else (evalTerm t σ).im / s ^ (P.maxDeg - (t.m + 1))).sum =
                ((l.map fun t ↦ (s : ℂ) ^ (t.m + 1) * evalTerm t σ).sum).im / s ^ P.maxDeg := by
            induction l with
            | nil => simp
            | cons t ts ih =>
              simp only [List.map_cons, List.sum_cons, Complex.add_im, add_div]
              have iht := ih fun u hu ↦ hl u (List.mem_cons_of_mem t hu)
              have hle := hl t List.mem_cons_self
              have hpow : s ^ P.maxDeg = s ^ (t.m + 1) * s ^ (P.maxDeg - (t.m + 1)) := by
                rw [← pow_add, Nat.add_sub_of_le hle]
              rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, hpow,
                mul_div_mul_left _ _ (pow_ne_zero _ hs0)]
              by_cases heq : t.m + 1 = P.maxDeg
              · simp only [heq, Nat.sub_self, pow_zero, mul_one, ↓reduceIte, div_one]; linarith
              · have hne : P.maxDeg - (t.m + 1) ≠ 0 := by omega
                simp only [heq, zero_pow hne, mul_zero, Complex.zero_im, zero_add, ↓reduceIte]
                rw [← hpow]
                linarith
          have := hsub P.terms P.deg_le
          dsimp only [r]
          linarith
        have hr_abs : |r| ≤ b / s := by
          have hdiv_le (x : ℝ) {k : ℕ} (hk : 1 ≤ k) : |x / s ^ k| ≤ |x| / s := by
            rw [abs_div, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ s) k)]
            exact div_le_div_of_nonneg_left (abs_nonneg x) (by linarith : 0 < s)
              (by simpa using pow_le_pow_right₀ hs1 hk)
          have hsum_le (l : List (InterleavedTerm d)) (hl : ∀ t ∈ l, t.m + 1 ≤ P.maxDeg) :
              |(l.map fun t ↦ if t.m + 1 = P.maxDeg then (0 : ℝ)
                  else (evalTerm t σ).im / s ^ (P.maxDeg - (t.m + 1))).sum| ≤
                (l.map fun t ↦
                  if t.m + 1 = P.maxDeg then (0 : ℝ) else |(evalTerm t σ).im|).sum / s := by
            induction l with
            | nil => simp
            | cons t ts ih =>
              simp only [List.map_cons, List.sum_cons, add_div]
              refine (abs_add_le _ _).trans (add_le_add ?_
                (ih fun u hu ↦ hl u (List.mem_cons_of_mem t hu)))
              by_cases heq : t.m + 1 = P.maxDeg
              · simp [heq]
              · have hle := hl t List.mem_cons_self
                simp only [heq, ↓reduceIte]
                exact hdiv_le _ (by omega)
          dsimp only [b, r]
          rw [add_div]
          exact (abs_add_le _ _).trans (add_le_add (hdiv_le _ hkpos) (hsum_le P.terms P.deg_le))
        have him_eq : |(evalPolyHom P σ).im| = |r| := by
          have : (evalPolyHom P σ).im = -r := by linarith
          rw [this, abs_neg]
        exact him_eq ▸ hr_abs
      by_contra ha
      have hpos : 0 < |(evalPolyHom P σ).im| := abs_pos.mpr ha
      let s : ℝ := max 1 (2 * (b + 1) / |(evalPolyHom P σ).im|)
      have hs1 : 1 ≤ s := le_max_left _ _
      have hs2 : 2 * (b + 1) / |(evalPolyHom P σ).im| ≤ s := le_max_right _ _
      have hs_pos : 0 < s := by linarith
      have h1 : |(evalPolyHom P σ).im| * s ≤ b := (le_div_iff₀ hs_pos).mp (hle s hs1)
      have h2 : 2 * (b + 1) ≤ |(evalPolyHom P σ).im| * s := by
        calc
          2 * (b + 1) = |(evalPolyHom P σ).im| * (2 * (b + 1) / |(evalPolyHom P σ).im|) := by
            field_simp
          _ ≤ |(evalPolyHom P σ).im| * s := mul_le_mul_of_nonneg_left hs2 hpos.le
      linarith
  · let t : ℝ := σ.trace.re
    have ht_eq : (t : ℂ) = σ.trace := Complex.ext rfl htr_im.symm
    have ht_ne : t ≠ 0 := fun h ↦ htr (by rw [← ht_eq, h, Complex.ofReal_zero])
    let σ₀ : Matrix d d ℂ := ((t⁻¹ : ℝ) : ℂ) • σ
    have hσ₀_herm : σ₀.IsHermitian := isHermitian_real_smul hσ t⁻¹
    have hσ₀_tr : σ₀.trace = 1 := by
      simp [σ₀, Matrix.trace_smul, ← ht_eq, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht_ne)]
    have hσ_eq : σ = (t : ℂ) • σ₀ := by
      dsimp only [σ₀]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_ne, Complex.ofReal_one, one_smul]
    have hP0 := hP σ₀ hσ₀_herm
    rw [Complex.star_def] at hP0
    conv_lhs => rw [hσ_eq]
    conv_rhs => rw [hσ_eq]
    rw [evalPolyHom_smul, evalPolyHom_eq_evalPoly P hσ₀_tr, star_mul',
      ← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal, hP0, mul_comm]

end Eval

end GenericPoly

section PolyGradient

/-! ### Analytical Gradient -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Analytical matrix gradient of a single interleaved monomial term `t` at `ρ`:
`t.coeff • ∑ a, (∏_{l=a+1}^{m} A_l ρ) * (∏_{j=0}^{a-1} A_j ρ) * A_a`. -/
def termGrad (t : InterleavedTerm d) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  t.coeff • ∑ a : Fin (t.m + 1),
    finMatProd (fun l : Fin (t.m - a.1) ↦ t.mats ⟨a.1 + 1 + l.1, by omega⟩ * ρ) *
      finMatProd (fun j : Fin a.1 ↦ t.mats ⟨j.1, by omega⟩ * ρ) * t.mats a

theorem termGrad_def (t : InterleavedTerm d) (ρ : Matrix d d ℂ) :
    termGrad t ρ =
      t.coeff • ∑ a : Fin (t.m + 1),
        finMatProd (fun l : Fin (t.m - a.1) ↦ t.mats ⟨a.1 + 1 + l.1, by omega⟩ * ρ) *
          finMatProd (fun j : Fin a.1 ↦ t.mats ⟨j.1, by omega⟩ * ρ) * t.mats a :=
  rfl

/-- Exact analytical matrix gradient `\nabla f(\rho)`
of a generic interleaved polynomial `P` at `ρ`. -/
def polyGrad (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  (P.terms.map fun t ↦ termGrad t ρ).sum

theorem polyGrad_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    polyGrad P ρ = (P.terms.map fun t ↦ termGrad t ρ).sum :=
  rfl

omit [Fintype d] [DecidableEq d] in
private lemma hasDerivAt_matrix_add_smul_entry (ρ X : Matrix d d ℂ) (i j : d) :
    HasDerivAt (fun s : ℝ ↦ (ρ + (s : ℂ) • X) i j) (X i j) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  simpa using (h1.mul_const (X i j)).const_add (ρ i j)

omit [DecidableEq d] in
private lemma hasDerivAt_matrix_mul_entry {f g : ℝ → Matrix d d ℂ} {f' g' : Matrix d d ℂ}
    (hf : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun s ↦ g s i j) (g' i j) 0) (i j : d) :
    HasDerivAt (fun s ↦ (f s * g s) i j) ((f' * g 0 + f 0 * g') i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  convert HasDerivAt.fun_sum fun k _ ↦ (hf i k).fun_mul (hg k j)

omit [DecidableEq d] in
private lemma hasDerivAt_const_matrix_mul_entry {g : ℝ → Matrix d d ℂ} {g' : Matrix d d ℂ}
    (B : Matrix d d ℂ) (hg : ∀ i j, HasDerivAt (fun s ↦ g s i j) (g' i j) 0) (i j : d) :
    HasDerivAt (fun s ↦ (B * g s) i j) ((B * g') i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hg k j).const_mul (B i k)

theorem finMatProd_congr_len {a b : ℕ} (h : a = b) (f : Fin a → Matrix d d ℂ)
    (g : Fin b → Matrix d d ℂ) (hfg : ∀ i : Fin a, f i = g ⟨i.1, h ▸ i.isLt⟩) :
    finMatProd f = finMatProd g := by
  subst h
  congr 1
  exact funext hfg

private lemma hasDerivAt_finMatProd_add_smul_entry :
    ∀ (n : ℕ) (A : Fin n → Matrix d d ℂ) (ρ X : Matrix d d ℂ) (i j : d),
      HasDerivAt (fun s : ℝ ↦ (finMatProd fun k ↦ A k * (ρ + (s : ℂ) • X)) i j)
        ((∑ a : Fin n,
          finMatProd (fun l : Fin a.1 ↦ A ⟨l.1, by omega⟩ * ρ) * (A a * X) *
            finMatProd (fun r : Fin (n - 1 - a.1) ↦
              A ⟨a.1 + 1 + r.1, by omega⟩ * ρ)) i j) 0
  | 0, _, _, _, _, _ => by
    simpa [finMatProd_zero] using hasDerivAt_const (0 : ℝ) ((1 : Matrix d d ℂ) _ _)
  | n + 1, A, ρ, X, i, j => by
    have hf := fun p q ↦
      hasDerivAt_const_matrix_mul_entry (A 0) (hasDerivAt_matrix_add_smul_entry ρ X) p q
    have hg := hasDerivAt_finMatProd_add_smul_entry n (A ∘ Fin.succ) ρ X
    have hmul := hasDerivAt_matrix_mul_entry hf hg i j
    have hfn :
        (fun s : ℝ ↦ (finMatProd fun k : Fin (n + 1) ↦ A k * (ρ + (s : ℂ) • X)) i j) =
          fun s : ℝ ↦ ((A 0 * (ρ + (s : ℂ) • X)) *
            finMatProd fun k : Fin n ↦ (A ∘ Fin.succ) k * (ρ + (s : ℂ) • X)) i j :=
      funext fun s ↦ by rw [finMatProd_succ]; rfl
    have hmat :
        (∑ a : Fin (n + 1),
          finMatProd (fun l : Fin a.1 ↦ A ⟨l.1, by omega⟩ * ρ) * (A a * X) *
            finMatProd (fun r : Fin (n + 1 - 1 - a.1) ↦ A ⟨a.1 + 1 + r.1, by omega⟩ * ρ)) =
          (A 0 * X) * finMatProd (fun k : Fin n ↦ (A ∘ Fin.succ) k * ρ) +
            (A 0 * ρ) * ∑ b : Fin n,
              finMatProd (fun l : Fin b.1 ↦ (A ∘ Fin.succ) ⟨l.1, by omega⟩ * ρ) *
                ((A ∘ Fin.succ) b * X) *
                finMatProd (fun r : Fin (n - 1 - b.1) ↦
                  (A ∘ Fin.succ) ⟨b.1 + 1 + r.1, by omega⟩ * ρ) := by
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [show finMatProd (fun l : Fin (0 : Fin (n + 1)).1 ↦ A ⟨l.1, by omega⟩ * ρ) = 1 from
            rfl, Matrix.one_mul]
        congr 1
        exact finMatProd_congr_len (by simp) _ _ fun r ↦
          congrArg (· * ρ) (congrArg A (Fin.ext (by simp; omega)))
      · rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hpref :
            finMatProd (fun l : Fin b.succ.1 ↦ A ⟨l.1, by omega⟩ * ρ) =
              (A 0 * ρ) * finMatProd (fun l : Fin b.1 ↦ (A ∘ Fin.succ) ⟨l.1, by omega⟩ * ρ) := by
          rw [finMatProd_succ]
          rfl
        have hsuf :
            finMatProd (fun r : Fin (n + 1 - 1 - b.succ.1) ↦
                A ⟨b.succ.1 + 1 + r.1, by omega⟩ * ρ) =
              finMatProd (fun r : Fin (n - 1 - b.1) ↦
                (A ∘ Fin.succ) ⟨b.1 + 1 + r.1, by omega⟩ * ρ) :=
          finMatProd_congr_len (by simp; omega) _ _ fun r ↦
            congrArg (· * ρ) (congrArg A (Fin.ext (by simp; omega)))
        rw [hpref, hsuf]
        simp only [Function.comp_apply, Matrix.mul_assoc]
    rw [hfn]
    convert hmul using 2
    rw [hmat]
    simp [Complex.ofReal_zero]

/-- Directional derivative of a single interleaved monomial `evalTerm t` along `ρ + s • X` at
`s = 0`. -/
theorem hasDerivAt_evalTerm (t : InterleavedTerm d) (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ evalTerm t (ρ + (s : ℂ) • X)) ((termGrad t ρ * X).trace) 0 := by
  have hsum :
      HasDerivAt (fun s : ℝ ↦ (finMatProd fun j ↦ t.mats j * (ρ + (s : ℂ) • X)).trace)
        ((∑ a : Fin (t.m + 1),
          finMatProd (fun l : Fin a.1 ↦ t.mats ⟨l.1, by omega⟩ * ρ) * (t.mats a * X) *
            finMatProd (fun r : Fin (t.m + 1 - 1 - a.1) ↦
              t.mats ⟨a.1 + 1 + r.1, by omega⟩ * ρ)).trace) 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply] using
      HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_finMatProd_add_smul_entry (t.m + 1) t.mats ρ X i i
  simp_rw [evalTerm_def]
  convert hsum.const_mul t.coeff using 1
  rw [termGrad_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let g : Fin (t.m - a.1) → Matrix d d ℂ := fun l ↦ t.mats ⟨a.1 + 1 + l.1, by omega⟩ * ρ
  have hg' :
      finMatProd (fun r : Fin (t.m + 1 - 1 - a.1) ↦ t.mats ⟨a.1 + 1 + r.1, by omega⟩ * ρ) =
        finMatProd g :=
    finMatProd_congr_len (by omega) _ _ fun r ↦ rfl
  rw [hg']
  have hcyc :
      (finMatProd (fun l : Fin a.1 ↦ t.mats ⟨l.1, by omega⟩ * ρ) * (t.mats a * X) *
          finMatProd g).trace =
        (finMatProd g * finMatProd (fun l : Fin a.1 ↦ t.mats ⟨l.1, by omega⟩ * ρ) *
          t.mats a * X).trace := by
    rw [Matrix.trace_mul_comm _ (finMatProd g)]
    simp only [Matrix.mul_assoc]
  exact hcyc.symm

/-- Directional derivative of `evalPoly P` along `ρ + s • X` at `s = 0` equals
`Tr[polyGrad P ρ * X]`. -/
theorem hasDerivAt_evalPoly (P : InterleavedPoly d) (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ evalPoly P (ρ + (s : ℂ) • X)) ((polyGrad P ρ * X).trace) 0 := by
  have hterms :
      HasDerivAt (fun s : ℝ ↦ (P.terms.map fun t ↦ evalTerm t (ρ + (s : ℂ) • X)).sum)
        ((P.terms.map fun t ↦ (termGrad t ρ * X).trace).sum) 0 := by
    induction P.terms with
    | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hasDerivAt_evalTerm t ρ X).add ih
  simp_rw [evalPoly_def]
  convert hterms.const_add P.constTerm using 1
  rw [polyGrad_def]
  clear hterms
  induction P.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.trace_add, ih]

/-- Any matrix `G` representing the directional derivative of `evalPoly P` along every Hermitian
perturbation `X` coincides with `polyGrad P ρ`. -/
theorem polyGrad_unique {P : InterleavedPoly d} {ρ G : Matrix d d ℂ}
    (hG : ∀ X : Matrix d d ℂ, X.IsHermitian →
      HasDerivAt (fun s : ℝ ↦ evalPoly P (ρ + (s : ℂ) • X)) ((G * X).trace) 0) :
    G = polyGrad P ρ :=
  eq_of_forall_isHermitian_trace_mul_eq fun X hX ↦ (hG X hX).unique (hasDerivAt_evalPoly P ρ X)

/-- If `P` takes real values on Hermitian matrices and `ρ` is Hermitian, then `polyGrad P ρ` is
Hermitian. -/
theorem isHermitian_polyGrad_of_isRealOnHermitian {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    (polyGrad P ρ).IsHermitian := by
  rw [Matrix.IsHermitian]
  refine eq_of_forall_isHermitian_trace_mul_eq fun X hX ↦ ?_
  have hderiv_im :
      HasDerivAt (fun s : ℝ ↦ (evalPoly P (ρ + (s : ℂ) • X)).im)
        ((polyGrad P ρ * X).trace.im) 0 := by
    have hfd := Complex.imCLM.hasFDerivAt.comp 0 (hasDerivAt_evalPoly P ρ X).hasFDerivAt
    change HasDerivAt (⇑Complex.imCLM ∘ fun s : ℝ ↦ evalPoly P (ρ + (s : ℂ) • X)) _ 0
    simpa using hfd.hasDerivAt
  have him_zero : (fun s : ℝ ↦ (evalPoly P (ρ + (s : ℂ) • X)).im) = fun _ ↦ 0 :=
    funext fun s ↦ evalPoly_im_eq_zero hP (hρ.add (isHermitian_real_smul hX s))
  have him : (polyGrad P ρ * X).trace.im = 0 := by
    rw [him_zero] at hderiv_im
    exact hderiv_im.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hstar : star ((polyGrad P ρ * X).trace) = (polyGrad P ρ * X).trace :=
    Complex.conj_eq_iff_im.mpr him
  calc
    ((polyGrad P ρ)ᴴ * X).trace = star ((Xᴴ * polyGrad P ρ).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    _ = star ((polyGrad P ρ * X).trace) := by rw [hX.eq, Matrix.trace_mul_comm]
    _ = (polyGrad P ρ * X).trace := hstar

end PolyGradient

section GenericSymKernel

/-! ### Permutation-Invariant Local Kernel Construction -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Raw un-symmetrized `(t.m + 1)`-copy kernel `K_i = coeff * (⨂ A_j) * P_{γ_{m+1}}`
representing the interleaved monomial `t`. -/
def termRawKernel (t : InterleavedTerm d) :
    Matrix (Fin (t.m + 1) → d) (Fin (t.m + 1) → d) ℂ :=
  t.coeff • (Matrix.piKronecker t.mats * permMatrix (d := d) (backwardCycle (t.m + 1)))

theorem termRawKernel_def (t : InterleavedTerm d) :
    termRawKernel t =
      t.coeff • (Matrix.piKronecker t.mats * permMatrix (d := d) (backwardCycle (t.m + 1))) :=
  rfl

private lemma finMatProd_mul_left_mul_right {n : ℕ} (σ : Matrix d d ℂ)
    (B : Fin n → Matrix d d ℂ) :
    finMatProd (fun i ↦ σ * B i) * σ = σ * finMatProd (fun i ↦ B i * σ) := by
  induction n with
  | zero => simp [finMatProd_zero]
  | succ n ih =>
    rw [finMatProd_succ, finMatProd_succ, Matrix.mul_assoc (σ * B 0),
      show Fin.tail (fun i ↦ σ * B i) = fun i : Fin n ↦ σ * B i.succ from rfl,
      ih (fun i ↦ B i.succ), ← Matrix.mul_assoc (σ * B 0), Matrix.mul_assoc σ (B 0) σ,
      Matrix.mul_assoc σ (B 0 * σ)]
    rfl

private lemma trace_finMatProd_mul_left_eq_mul_right {m : ℕ} (σ : Matrix d d ℂ)
    (A : Fin (m + 1) → Matrix d d ℂ) :
    (finMatProd fun i ↦ σ * A i).trace = (finMatProd fun i ↦ A i * σ).trace := by
  rw [finMatProd_succ, Matrix.mul_assoc σ (A 0), Matrix.trace_mul_comm σ, Matrix.mul_assoc (A 0),
    show Fin.tail (fun i ↦ σ * A i) = fun k : Fin m ↦ σ * A k.succ from rfl,
    finMatProd_mul_left_mul_right σ (fun k ↦ A k.succ), ← Matrix.mul_assoc (A 0) σ, finMatProd_succ]
  rfl

/-- Exact trace identity for `termRawKernel t` against arbitrary tensor power `σ^{⊗(m+1)}`. -/
theorem trace_termRawKernel_mul_kroneckerPower (t : InterleavedTerm d) (σ : Matrix d d ℂ) :
    (termRawKernel t * σ.kroneckerPower (Fin (t.m + 1))).trace = evalTerm t σ := by
  rw [termRawKernel_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    kroneckerPower_eq_piKronecker, trace_piKronecker_mul_permMatrix_backwardCycle_mul,
    trace_finMatProd_mul_left_eq_mul_right, evalTerm_def]

/-- Symmetrized `(t.m + 1)`-copy kernel padded into `k` copies by averaging over all
`k.choose (t.m + 1)` strictly increasing subsystem placements. -/
def padTermKernel (k : ℕ) (t : InterleavedTerm d) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ((Nat.choose k (t.m + 1) : ℂ)⁻¹) •
    ∑ e : Fin (t.m + 1) ↪o Fin k,
      liftSubset e.toEmbedding (symmetrizeKernel (termRawKernel t))

theorem padTermKernel_def (k : ℕ) (t : InterleavedTerm d) :
    padTermKernel k t =
      ((Nat.choose k (t.m + 1) : ℂ)⁻¹) •
        ∑ e : Fin (t.m + 1) ↪o Fin k,
          liftSubset e.toEmbedding (symmetrizeKernel (termRawKernel t)) :=
  rfl

private def orderEmbFinEquiv (r k : ℕ) :
    (Fin r ↪o Fin k) ≃
      {s : Finset (Fin k) // s ∈ (Finset.univ : Finset (Fin k)).powersetCard r} where
  toFun e :=
    ⟨Finset.univ.image e, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]⟩⟩
  invFun s := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
  left_inv e := by
    apply DFunLike.coe_injective
    exact (Finset.orderEmbOfFin_unique (by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin])
      (fun x ↦ Finset.mem_image_of_mem e (Finset.mem_univ x)) e.strictMono).symm
  right_inv s := Subtype.ext (by apply Finset.coe_inj.mp; simp)

private lemma card_orderEmbedding_fin_eq (r k : ℕ) :
    Fintype.card (Fin r ↪o Fin k) = k.choose r := by
  rw [Fintype.card_congr (orderEmbFinEquiv r k), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private def permOrderEmbEquiv {r k : ℕ} (π : Equiv.Perm (Fin k)) :
    (Fin r ↪o Fin k) ≃ (Fin r ↪o Fin k) :=
  let permSetEquiv :
      {s : Finset (Fin k) // s ∈ (Finset.univ : Finset (Fin k)).powersetCard r} ≃
        {s : Finset (Fin k) // s ∈ (Finset.univ : Finset (Fin k)).powersetCard r} :=
    { toFun := fun s ↦ ⟨s.1.image (fun x ↦ π⁻¹ x), Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ π⁻¹.injective, (Finset.mem_powersetCard.mp s.2).2]⟩⟩
      invFun := fun s ↦ ⟨s.1.image (fun x ↦ π x), Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ π.injective, (Finset.mem_powersetCard.mp s.2).2]⟩⟩
      left_inv := fun s ↦ Subtype.ext (by ext x; simp)
      right_inv := fun s ↦ Subtype.ext (by ext x; simp) }
  (orderEmbFinEquiv r k).trans (permSetEquiv.trans (orderEmbFinEquiv r k).symm)

private lemma range_permOrderEmbEquiv {r k : ℕ} (π : Equiv.Perm (Fin k)) (e : Fin r ↪o Fin k) :
    Set.range ((permOrderEmbEquiv π e).toEmbedding) =
      Set.range (e.toEmbedding.trans π⁻¹.toEmbedding) := by
  ext j
  change j ∈ Set.range ⇑(permOrderEmbEquiv π e) ↔ _
  simp only [permOrderEmbEquiv, Equiv.trans_apply, orderEmbFinEquiv, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin, Finset.mem_coe,
    Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range, Function.Embedding.coe_trans,
    Equiv.coe_toEmbedding, Function.comp_apply]
  exact ⟨fun ⟨a, ⟨i, hi⟩, ha⟩ ↦ ⟨i, by rw [hi, ha]⟩, fun ⟨i, hi⟩ ↦ ⟨e i, ⟨i, rfl⟩, hi⟩⟩

/-- Each padded monomial kernel `padTermKernel k t` is permutation-invariant on `Fin k`. -/
theorem isPermInvariant_padTermKernel (k : ℕ) (t : InterleavedTerm d) :
    IsPermInvariant (padTermKernel k t) := by
  intro π
  rw [padTermKernel_def, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
  refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans
    (Fintype.sum_equiv (permOrderEmbEquiv π) _ _ fun _ ↦ rfl)
  rw [← Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ), permMatrix_inv_conj_liftSubset]
  exact liftSubset_congr_range (range_permOrderEmbEquiv π e).symm
    (isPermInvariant_symmetrizeKernel (termRawKernel t))

/-- Trace evaluation of `padTermKernel k t` against `σ^{⊗ k}` when `t.m + 1 ≤ k`. -/
theorem trace_padTermKernel_mul_kroneckerPower {k : ℕ} {t : InterleavedTerm d}
    (ht : t.m + 1 ≤ k) (σ : Matrix d d ℂ) :
    (padTermKernel k t * σ.kroneckerPower (Fin k)).trace =
      evalTerm t σ * σ.trace ^ (k - (t.m + 1)) := by
  rw [padTermKernel_def, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul]
  have hterm (e : Fin (t.m + 1) ↪o Fin k) :
      (liftSubset e.toEmbedding (symmetrizeKernel (termRawKernel t)) *
          σ.kroneckerPower (Fin k)).trace =
        evalTerm t σ * σ.trace ^ (k - (t.m + 1)) := by
    rw [kroneckerPower_eq_piKronecker, trace_liftSubset_mul_piKronecker,
      show Matrix.piKronecker ((fun _ : Fin k ↦ σ) ∘ e.toEmbedding) =
          σ.kroneckerPower (Fin (t.m + 1)) from by rw [kroneckerPower_eq_piKronecker]; rfl,
      trace_symmetrizeKernel_mul_kroneckerPower, trace_termRawKernel_mul_kroneckerPower]
    congr 1
    rw [Finset.prod_const, Finset.card_univ]
    have hsub : Fintype.card {j : Fin k // j ∈ Set.range e.toEmbedding} = t.m + 1 := by
      rw [Fintype.card_congr (Equiv.ofInjective (e.toEmbedding : Fin (t.m + 1) → Fin k)
        e.injective).symm, Fintype.card_fin]
    have hsum := Fintype.card_subtype_compl (fun j : Fin k ↦ j ∈ Set.range e.toEmbedding)
    rw [Fintype.card_fin] at hsum
    have hcard : Fintype.card {j : Fin k // j ∉ Set.range e.toEmbedding} = k - (t.m + 1) := by
      omega
    rw [hcard]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin_eq, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'), one_mul]

/-- Un-Hermitianized permutation-invariant `P.maxDeg`-copy local kernel for `P`. -/
def genericSymKernelRaw (P : InterleavedPoly d) :
    Matrix (Fin P.maxDeg → d) (Fin P.maxDeg → d) ℂ :=
  P.constTerm • 1 + (P.terms.map fun t ↦ padTermKernel P.maxDeg t).sum

theorem genericSymKernelRaw_def (P : InterleavedPoly d) :
    genericSymKernelRaw P =
      P.constTerm • 1 + (P.terms.map fun t ↦ padTermKernel P.maxDeg t).sum :=
  rfl

/-- Hermitianized permutation-invariant `P.maxDeg`-copy local kernel for `P`. -/
def genericSymKernel (P : InterleavedPoly d) :
    Matrix (Fin P.maxDeg → d) (Fin P.maxDeg → d) ℂ :=
  (genericSymKernelRaw P).hermitianPart

theorem genericSymKernel_def (P : InterleavedPoly d) :
    genericSymKernel P = (genericSymKernelRaw P).hermitianPart :=
  rfl

/-- `genericSymKernel P` is always Hermitian. -/
theorem isHermitian_genericSymKernel (P : InterleavedPoly d) :
    (genericSymKernel P).IsHermitian :=
  (genericSymKernelRaw P).isHermitian_hermitianPart

private lemma isPermInvariant_conjTranspose {k : ℕ} {O : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hO : IsPermInvariant O) : IsPermInvariant Oᴴ := by
  intro π
  calc
    (permMatrix (d := d) π)ᴴ * Oᴴ * permMatrix (d := d) π
      = ((permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Oᴴ := congrArg Matrix.conjTranspose (hO π)

private lemma isPermInvariant_list_sum {k : ℕ} (l : List (Matrix (Fin k → d) (Fin k → d) ℂ))
    (hl : ∀ M ∈ l, IsPermInvariant M) : IsPermInvariant l.sum := by
  induction l with
  | nil => intro π; simp
  | cons M Ms ih =>
    rw [List.sum_cons]
    exact isPermInvariant_add (hl M List.mem_cons_self)
      (ih fun N hN ↦ hl N (List.mem_cons_of_mem M hN))

/-- `genericSymKernelRaw P` is permutation-invariant across all `P.maxDeg` copies. -/
theorem isPermInvariant_genericSymKernelRaw (P : InterleavedPoly d) :
    IsPermInvariant (genericSymKernelRaw P) := by
  rw [genericSymKernelRaw_def]
  refine isPermInvariant_add (isPermInvariant_smul P.constTerm isPermInvariant_one) ?_
  refine isPermInvariant_list_sum _ fun M hM ↦ ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hM
  exact isPermInvariant_padTermKernel P.maxDeg t

/-- `genericSymKernel P` is permutation-invariant across all `P.maxDeg` copies. -/
theorem isPermInvariant_genericSymKernel (P : InterleavedPoly d) :
    IsPermInvariant (genericSymKernel P) := by
  rw [genericSymKernel_def, Matrix.hermitianPart_def]
  exact isPermInvariant_smul _ (isPermInvariant_add (isPermInvariant_genericSymKernelRaw P)
    (isPermInvariant_conjTranspose (isPermInvariant_genericSymKernelRaw P)))

private lemma list_sum_mul_trace {α : Type*} [Fintype α] (l : List (Matrix α α ℂ))
    (B : Matrix α α ℂ) :
    (l.sum * B).trace = (l.map fun M ↦ (M * B).trace).sum := by
  induction l with
  | nil => simp
  | cons M Ms ih => simp [List.sum_cons, Matrix.add_mul, Matrix.trace_add, ih]

/-- Trace evaluation of `genericSymKernelRaw P` against `σ^{⊗ P.maxDeg}` equals `evalPolyHom P σ`
for every matrix `σ`. -/
theorem trace_genericSymKernelRaw_mul_kroneckerPower (P : InterleavedPoly d) (σ : Matrix d d ℂ) :
    (genericSymKernelRaw P * σ.kroneckerPower (Fin P.maxDeg)).trace = evalPolyHom P σ := by
  rw [genericSymKernelRaw_def, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.one_mul, kroneckerPower_eq_piKronecker,
    Matrix.trace_piKronecker, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← kroneckerPower_eq_piKronecker, evalPolyHom_def, list_sum_mul_trace, List.map_map]
  congr 1; congr 1
  exact List.map_congr_left fun t ht ↦ trace_padTermKernel_mul_kroneckerPower (P.deg_le t ht) σ

/-- Trace evaluation of `genericSymKernel P` against `σ^{⊗ P.maxDeg}` equals `evalPolyHom P σ`
whenever `P` is real on Hermitian matrices and `σ` is Hermitian. -/
theorem trace_genericSymKernel_mul_kroneckerPower {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    (genericSymKernel P * σ.kroneckerPower (Fin P.maxDeg)).trace = evalPolyHom P σ := by
  have hherm :
      genericSymKernel P =
        (1 / 2 : ℂ) • (genericSymKernelRaw P + (genericSymKernelRaw P)ᴴ) :=
    (genericSymKernel_def P).trans (Matrix.hermitianPart_def _)
  have hkr_herm : (σ.kroneckerPower (Fin P.maxDeg))ᴴ = σ.kroneckerPower (Fin P.maxDeg) := by
    rw [kroneckerPower_eq_piKronecker, Matrix.piKronecker_conjTranspose]
    congr 1; funext _; exact hσ.eq
  have hraw := trace_genericSymKernelRaw_mul_kroneckerPower P σ
  have hdag :
      ((genericSymKernelRaw P)ᴴ * σ.kroneckerPower (Fin P.maxDeg)).trace =
        evalPolyHom P σ := by
    calc
      ((genericSymKernelRaw P)ᴴ * σ.kroneckerPower (Fin P.maxDeg)).trace
        = star (((σ.kroneckerPower (Fin P.maxDeg) * genericSymKernelRaw P)ᴴᴴ).trace) := by
          rw [Matrix.conjTranspose_conjTranspose, ← Matrix.trace_conjTranspose,
            Matrix.conjTranspose_mul, hkr_herm]
      _ = star ((genericSymKernelRaw P * σ.kroneckerPower (Fin P.maxDeg)).trace) := by
          rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
      _ = star (evalPolyHom P σ) := by rw [hraw]
      _ = evalPolyHom P σ := evalPolyHom_star_eq hP hσ
  rw [hherm, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, hraw, hdag,
    smul_eq_mul]
  ring

/-- Unbiased quantum expectation of `genericSymKernel P` in `ρ^{⊗ P.maxDeg}` for any Hermitian
unit-trace state `ρ` when `P` is real on Hermitian matrices. -/
theorem qExpect_genericSymKernel {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    qExpect (ρ.kroneckerPower (Fin P.maxDeg)) (genericSymKernel P) = RCLike.re (evalPoly P ρ) := by
  rw [qExpect_def, trace_genericSymKernel_mul_kroneckerPower hP hρ, evalPolyHom_eq_evalPoly P htr]

end GenericSymKernel

section GenericPolyEquivalence

/-! ### Lemma 3 and Corollary 1 -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Data-dependent scalar shift `C(ρ) = k c₀ + ∑_i (k - i) P_i(ρ)` arising from differentiating
the homogenization factors `(Tr[ρ])^{k - i}`. -/
def polyPaddingShift (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : ℂ :=
  (P.maxDeg : ℂ) * P.constTerm +
    (P.terms.map fun t ↦ ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) * evalTerm t ρ).sum

theorem polyPaddingShift_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    polyPaddingShift P ρ =
      (P.maxDeg : ℂ) * P.constTerm +
        (P.terms.map fun t ↦ ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) * evalTerm t ρ).sum :=
  rfl

/-- Directional derivative of `evalPolyHom P` at a unit-trace matrix `ρ` along `ρ + s • X` equals
`Tr[(polyGrad P ρ + polyPaddingShift P ρ • 1) * X]`. -/
theorem hasDerivAt_evalPolyHom (P : InterleavedPoly d) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1)
    (X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ evalPolyHom P (ρ + (s : ℂ) • X))
      (((polyGrad P ρ + polyPaddingShift P ρ • 1) * X).trace) 0 := by
  let g : ℝ → ℂ := fun s ↦ (ρ + (s : ℂ) • X).trace
  have hg0 : g 0 = 1 := by simp [g, hρ]
  have hg_deriv : HasDerivAt g X.trace 0 := by
    have hlin : g = fun s : ℝ ↦ ρ.trace + (s : ℂ) * X.trace := by
      funext s; simp [g, Matrix.trace_add, Matrix.trace_smul]
    rw [hlin]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using (h1.mul_const X.trace).const_add ρ.trace
  have hg_pow (n : ℕ) : HasDerivAt (fun s : ℝ ↦ g s ^ n) ((n : ℂ) * X.trace) 0 := by
    induction n with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
    | succ k ih =>
      have hm := ih.mul hg_deriv
      rw [hg0, one_pow, mul_one, one_mul] at hm
      convert hm using 1
      · funext s; rw [pow_succ]; rfl
      · push_cast; ring
  have hconst :
      HasDerivAt (fun s : ℝ ↦ P.constTerm * g s ^ P.maxDeg)
        (((P.maxDeg : ℂ) * P.constTerm) * X.trace) 0 := by
    convert (hg_pow P.maxDeg).const_mul P.constTerm using 1; ring
  have hterms :
      HasDerivAt
        (fun s : ℝ ↦
          (P.terms.map fun t ↦ evalTerm t (ρ + (s : ℂ) • X) * g s ^ (P.maxDeg - (t.m + 1))).sum)
        ((P.terms.map fun t ↦
          (termGrad t ρ * X).trace +
            ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) * evalTerm t ρ * X.trace).sum) 0 := by
    clear * - hg_pow hg0
    induction P.terms with
    | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have ht := (hasDerivAt_evalTerm t ρ X).mul (hg_pow (P.maxDeg - (t.m + 1)))
      simp only [Complex.ofReal_zero, zero_smul, add_zero, hg0, one_pow, mul_one] at ht
      convert ht.add ih using 2; ring
  have hfun :
      (fun s : ℝ ↦ evalPolyHom P (ρ + (s : ℂ) • X)) =
        (fun s : ℝ ↦ P.constTerm * g s ^ P.maxDeg) +
          fun s : ℝ ↦
            (P.terms.map fun t ↦ evalTerm t (ρ + (s : ℂ) • X) * g s ^ (P.maxDeg - (t.m + 1))).sum :=
    funext fun s ↦ rfl
  rw [hfun]
  convert hconst.add hterms using 1
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.one_mul, polyGrad_def, polyPaddingShift_def]
  have hlist :
      ((P.terms.map fun t ↦ termGrad t ρ).sum * X).trace +
          (P.terms.map fun t ↦ ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) * evalTerm t ρ).sum * X.trace =
        (P.terms.map fun t ↦
          (termGrad t ρ * X).trace +
            ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) * evalTerm t ρ * X.trace).sum := by
    clear hconst hterms hg_pow
    induction P.terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, add_mul]
      rw [← ih]; ring
  rw [add_mul, ← hlist]; ring

/-- **Lemma 3 (`\label{lemma:generic_poly_algebraic}`, un-Hermitianized kernel)**:
when `P.maxDeg = m + 1` and `ρ.trace = 1`, the scaled first-order marginal kernel of
`genericSymKernelRaw P` equals `polyGrad P ρ + polyPaddingShift P ρ • 1`. -/
theorem firstMarginalKernel_genericSymKernelRaw {m : ℕ} {P : InterleavedPoly d}
    (hdeg : P.maxDeg = m + 1) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    ((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernelRaw P) ρ) =
      polyGrad P ρ + polyPaddingShift P ρ • 1 := by
  rcases P with ⟨c₀, k, terms, deg_le⟩
  dsimp at hdeg; subst hdeg
  let P' : InterleavedPoly d := ⟨c₀, m + 1, terms, deg_le⟩
  refine eq_of_forall_isHermitian_trace_mul_eq fun X _ ↦ ?_
  have hEq :
      (fun s : ℝ ↦
        (genericSymKernelRaw P' * (ρ + (s : ℂ) • X).kroneckerPower (Fin (m + 1))).trace) =
        fun s : ℝ ↦ evalPolyHom P' (ρ + (s : ℂ) • X) :=
    funext fun s ↦ trace_genericSymKernelRaw_mul_kroneckerPower P' (ρ + (s : ℂ) • X)
  have hd1 := hasDerivAt_trace_mul_kroneckerPower_add_smul
    (isPermInvariant_genericSymKernelRaw P') ρ X
  rw [hEq] at hd1
  exact hd1.unique (hasDerivAt_evalPolyHom P' hρ X)

/-- **Lemma 3 (`\label{lemma:generic_poly_algebraic}`, Hermitian kernel)**:
when `P.maxDeg = m + 1`, `P` is real on Hermitian matrices, `ρ` is Hermitian, and `ρ.trace = 1`,
the scaled first-order marginal kernel of `genericSymKernel P` equals
`polyGrad P ρ + polyPaddingShift P ρ • 1`. -/
theorem firstMarginalKernel_genericSymKernel {m : ℕ} {P : InterleavedPoly d}
    (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ) =
      polyGrad P ρ + polyPaddingShift P ρ • 1 := by
  rcases P with ⟨c₀, k, terms, deg_le⟩
  dsimp at hdeg; subst hdeg
  let P' : InterleavedPoly d := ⟨c₀, m + 1, terms, deg_le⟩
  refine eq_of_forall_isHermitian_trace_mul_eq fun X hX ↦ ?_
  have hEq :
      (fun s : ℝ ↦
        (genericSymKernel P' * (ρ + (s : ℂ) • X).kroneckerPower (Fin (m + 1))).trace) =
        fun s : ℝ ↦ evalPolyHom P' (ρ + (s : ℂ) • X) :=
    funext fun s ↦ trace_genericSymKernel_mul_kroneckerPower hP
      (hρ.add (isHermitian_real_smul hX s))
  have hd1 := hasDerivAt_trace_mul_kroneckerPower_add_smul
    (isPermInvariant_genericSymKernel P') ρ X
  rw [hEq] at hd1
  exact hd1.unique (hasDerivAt_evalPolyHom P' htr X)

/-- **Corollary 1 (`\label{lemma:generic_poly_equivalence}`, raw kernel)**:
for any traceless matrix `X`, the Hilbert-Schmidt pairings of `X` against the scaled marginal of
`genericSymKernelRaw P` and against `polyGrad P ρ` coincide. -/
theorem trace_mul_firstMarginalKernel_genericSymKernelRaw_of_trace_zero {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) {ρ : Matrix d d ℂ} (htr : ρ.trace = 1)
    {X : Matrix d d ℂ} (hX : X.trace = 0) :
    ((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernelRaw P) ρ * X).trace =
      (polyGrad P ρ * X).trace := by
  rw [firstMarginalKernel_genericSymKernelRaw hdeg htr, Matrix.add_mul, Matrix.trace_add,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, hX, smul_zero, add_zero]

/-- **Corollary 1 (`\label{lemma:generic_poly_equivalence}`, Hermitian kernel)**:
for any traceless matrix `X`, the Hilbert-Schmidt pairings of `X` against the scaled marginal of
`genericSymKernel P` and against `polyGrad P ρ` coincide. -/
theorem trace_mul_firstMarginalKernel_genericSymKernel_of_trace_zero {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    {X : Matrix d d ℂ} (hX : X.trace = 0) :
    ((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ * X).trace =
      (polyGrad P ρ * X).trace := by
  rw [firstMarginalKernel_genericSymKernel hdeg hP hρ htr, Matrix.add_mul, Matrix.trace_add,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, hX, smul_zero, add_zero]

/-- **Section II-E Remark (On the Necessity of Traceless Perturbations, lines 779–781)**:
for a purely homogeneous polynomial (`constTerm = 0` and all terms of degree `P.maxDeg`), the
homogenization padding shift `polyPaddingShift P ρ` vanishes. -/
theorem polyPaddingShift_eq_zero_of_homogeneous {P : InterleavedPoly d}
    (hconst : P.constTerm = 0) (hhom : ∀ t ∈ P.terms, t.m + 1 = P.maxDeg)
    (ρ : Matrix d d ℂ) :
    polyPaddingShift P ρ = 0 := by
  rw [polyPaddingShift_def, hconst, mul_zero, zero_add]
  have hmap :
      (P.terms.map fun t ↦ ((P.maxDeg - (t.m + 1) : ℕ) : ℂ) * evalTerm t ρ) =
        P.terms.map fun _ ↦ 0 :=
    List.map_congr_left fun t ht ↦ by simp [hhom t ht]
  rw [hmap]
  clear hmap
  induction P.terms with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, zero_add, ih]

/-- For a purely homogeneous polynomial, the scaled first-order marginal kernel of
`genericSymKernelRaw P` coincides identically with `polyGrad P ρ` (no scalar identity shift). -/
theorem firstMarginalKernel_genericSymKernelRaw_of_homogeneous {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hconst : P.constTerm = 0)
    (hhom : ∀ t ∈ P.terms, t.m + 1 = P.maxDeg) {ρ : Matrix d d ℂ} (htr : ρ.trace = 1) :
    ((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernelRaw P) ρ) =
      polyGrad P ρ := by
  rw [firstMarginalKernel_genericSymKernelRaw hdeg htr,
    polyPaddingShift_eq_zero_of_homogeneous hconst hhom ρ, zero_smul, add_zero]

/-- For a purely homogeneous polynomial real on Hermitian matrices, the scaled first-order marginal
kernel of `genericSymKernel P` coincides identically with `polyGrad P ρ` (Section II-E Remark,
lines 779–781). -/
theorem firstMarginalKernel_genericSymKernel_of_homogeneous {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    (hconst : P.constTerm = 0) (hhom : ∀ t ∈ P.terms, t.m + 1 = P.maxDeg)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ) =
      polyGrad P ρ := by
  rw [firstMarginalKernel_genericSymKernel hdeg hP hρ htr,
    polyPaddingShift_eq_zero_of_homogeneous hconst hhom ρ, zero_smul, add_zero]

/-- Consequently, for a purely homogeneous polynomial, the trace pairing of the scaled marginal
kernel agrees with `polyGrad P ρ` for **every** Hermitian perturbation `X`, even when
`X.trace ≠ 0`. -/
theorem trace_mul_firstMarginalKernel_genericSymKernel_of_homogeneous {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    (hconst : P.constTerm = 0) (hhom : ∀ t ∈ P.terms, t.m + 1 = P.maxDeg)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (X : Matrix d d ℂ) :
    ((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ * X).trace =
      (polyGrad P ρ * X).trace := by
  rw [firstMarginalKernel_genericSymKernel_of_homogeneous hdeg hP hconst hhom hρ htr]

/-- **Section II-E Remark (Necessity of Traceless Perturbations, lines 779–781)**:
for a mixed-degree polynomial (here `f(ρ) = 1 + Tr[ρ^2]` on `Fin 2`), density state
`ρ = (1 / 2) • 1`, and non-traceless Hermitian perturbation `X = 1`, the scaled marginal kernel
pairing differs from the analytical gradient pairing. -/
theorem exists_not_trace_mul_firstMarginalKernel_eq_polyGrad :
    ∃ (P : InterleavedPoly (Fin 2)) (hdeg : P.maxDeg = 2),
      P.IsRealOnHermitian ∧
      ∃ (ρ X : Matrix (Fin 2) (Fin 2) ℂ),
        ρ.IsDensityMatrix ∧ X.IsHermitian ∧ X.trace ≠ 0 ∧
          ((2 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ * X).trace ≠
            (polyGrad P ρ * X).trace := by
  let P : InterleavedPoly (Fin 2) := ⟨1, 2, [⟨1, 1, fun _ ↦ 1⟩], by simp⟩
  have hP : P.IsRealOnHermitian := by
    intro σ hσ
    rw [evalPoly_def]
    simp only [P, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalTerm_def,
      one_mul, finMatProd_const]
    rw [star_add, star_one, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, hσ.eq]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ_eq :
      ρ = ((Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    simp only [ρ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    split_ifs <;> norm_num
  have hρ : ρ.IsDensityMatrix := hρ_eq ▸ Matrix.isDensityMatrix_inv_card_smul_one
  let X : Matrix (Fin 2) (Fin 2) ℂ := 1
  refine ⟨P, rfl, hP, ρ, X, hρ, Matrix.isHermitian_one, by simp [X], ?_⟩
  have hm := firstMarginalKernel_genericSymKernel (P := P) (m := 1) rfl hP
    hρ.isHermitian hρ.trace
  rw [show ((1 : ℕ) + 1 : ℂ) = 2 by norm_num] at hm
  have hshift : polyPaddingShift P ρ = 2 := by
    simp [P, polyPaddingShift_def]
  rw [hm, hshift, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.one_mul, smul_eq_mul]
  have hXtr : X.trace = 2 := by simp [X]
  rw [hXtr]
  intro h
  apply (by norm_num : (2 : ℂ) * 2 ≠ 0)
  linear_combination h

end GenericPolyEquivalence

end arxiv_2609_08745

end Papers
