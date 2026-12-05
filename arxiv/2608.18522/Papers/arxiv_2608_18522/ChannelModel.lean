module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2608_18522.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Steering Vector Normalization, Dirichlet Kernel Identities, and Evidence Factorization

Analytic and algebraic properties of the centered ULA channel model and matched-filter evidence
map from `arXiv:2608.18522v1`:

1. **Steering vector and atom normalization**: unit $\ell_2$-norm of centered ULA steering vectors
   `steeringVector N u` and unit Frobenius norm of rank-1 atoms `pathAtom N_r N_t u_r u_t` and
   dictionary atoms `dictAtom`.
2. **Exact steering inner product and Dirichlet kernel**: closed-form evaluation of
   `∑ n, star (steeringVector N u₁ n) * steeringVector N u₂ n = (dirichletKernel N (u₂ - u₁) : ℂ)`
   across both off-grid and removable-singularity regimes, together with value at `0`, even
   symmetry, unit modulus bound `|dirichletKernel N δ| ≤ 1`, and global continuity on `ℝ`.
3. **Effective spatial angle bijection and BS reconstruction**: exact inversion between
   `u ∈ [-1, 1]` and `ψ = arcsin(u) ∈ [-π/2, π/2]`, equivalence between `reconstructChannel` and
   `multipathChannel`, and channel Frobenius normalization identities.
4. **Exact evidence-map and Gramian factorizations (Lemma B.1)**: rank-1 outer-product sum and
   `B_r * diagonal g * B_t^H` matrix factorization of `evidenceMap`, rank bound `rank(C) ≤ K`,
   Dirichlet kernel footprint formulas, Gramian factorizations `C * C^H` and `C^H * C`, and
   active-subspace range inclusions inside `range B_r` and `range B_t`.

## Main declarations

- `sum_normSq_steeringVector`, `euclideanNorm_steeringVector`, `frobeniusNormSq_pathAtom`,
  `channelScale_pathAtom`: unit norm identities for ULA steering vectors and rank-1 atoms.
- `sum_conj_steeringVector_mul`, `dirichletKernel_zero`, `dirichletKernel_neg`,
  `abs_dirichletKernel_le_one`, `continuous_dirichletKernel`: steering inner product identity and
  analytic properties of `dirichletKernel`.
- `sin_effectiveAngle`, `effectiveAngle_sin`, `angleCoordEquiv`,
  `reconstructChannel_eq_multipathChannel`, `reconstructChannel_ofCoords`: angle-coordinate
  bijection and analytical base-station channel reconstruction.
- `evidenceMap_multipathChannel`, `lemma_B1_evidence_factorization`, `lemma_B1_rank_le`,
  `receiveFootprint_eq_dirichletKernel`, `transmitFootprint_eq_dirichletKernel`,
  `lemma_B1_gramian_r`, `lemma_B1_gramian_t`, `lemma_B1_gramians`,
  `lemma_B1_range_mulVecLin`, `lemma_B1_conjTranspose_range_mulVecLin`: Lemma B.1 evidence-map
  and Gramian factorizations, rank bound, and subspace inclusions.

## Source correspondence

Formalizes the channel-model identities and Lemma B.1 of `arXiv:2608.18522v1`:

- `Sections/Background.tex` (`\label{eq:steering-vector}`, lines 36–48, 95–98):
  `sum_normSq_steeringVector`,
  `sin_effectiveAngle`, `effectiveAngle_sin`, `reconstructChannel_eq_multipathChannel`,
  `reconstructChannel_ofCoords`.
- `Sections/Appendix_B.tex` (`\label{eq:app_dirichlet}`, lines 29–127, 519–530):
  `sum_conj_steeringVector_mul`, `dirichletKernel_zero`, `dirichletKernel_neg`,
  `abs_dirichletKernel_le_one`, `continuous_dirichletKernel`,
  `receiveFootprint_eq_dirichletKernel`, `transmitFootprint_eq_dirichletKernel`,
  `evidenceMap_multipathChannel`, `lemma_B1_evidence_factorization`, `lemma_B1_rank_le`,
  `lemma_B1_gramian_r`, `lemma_B1_gramian_t`, `lemma_B1_gramians`,
  `lemma_B1_range_mulVecLin`, `lemma_B1_conjTranspose_range_mulVecLin`,
  `frobeniusNormSq_normalizedChannel`, `channelScale_smul_normalizedChannel`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_18522

/-! ### 1. Steering Vector and Path Atom Normalization -/

private lemma normSq_exp_I_mul_real (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma normSq_ofReal_eq (r : ℝ) : Complex.normSq (r : ℂ) = r ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma normSq_star_eq (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  rw [Complex.normSq_eq_norm_sq, norm_star, ← Complex.normSq_eq_norm_sq]

/-- Entrywise squared modulus of `steeringVector N u n` is `N⁻¹`. -/
theorem normSq_steeringVector_apply (N : ℕ) (u : ℝ) (n : Fin N) :
    Complex.normSq (steeringVector N u n) = (N : ℝ)⁻¹ := by
  rw [steeringVector_apply, Complex.normSq_mul]
  have hexp :
      Complex.normSq (Complex.exp (Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u)) =
        1 := by
    have harg :
        Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u =
          Complex.I * ((Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact normSq_exp_I_mul_real _
  have hscale : Complex.normSq ((Real.sqrt N : ℝ)⁻¹ : ℂ) = (N : ℝ)⁻¹ := by
    rw [← Complex.ofReal_inv, normSq_ofReal_eq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [hexp, mul_one, hscale]

/-- Entrywise norm of `steeringVector N u n` is `(Real.sqrt N)⁻¹`. -/
theorem norm_steeringVector_apply (N : ℕ) (u : ℝ) (n : Fin N) :
    ‖steeringVector N u n‖ = (Real.sqrt N)⁻¹ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, normSq_steeringVector_apply,
    Real.sqrt_inv]

/-- Unit $\ell_2$-energy identity `∑ n, |a_N(u)[n]|^2 = 1` for `N ≥ 1`. -/
theorem sum_normSq_steeringVector {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    ∑ n : Fin N, Complex.normSq (steeringVector N u n) = 1 := by
  simp only [normSq_steeringVector_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_inv_cancel₀ hN0

/-- Unit Euclidean norm `‖WithLp.toLp 2 (steeringVector N u)‖ = 1` for `N ≥ 1`. -/
theorem euclideanNorm_steeringVector {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    ‖WithLp.toLp 2 (steeringVector N u)‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ n : Fin N, ‖steeringVector N u n‖ ^ 2 = 1 := by
    simp_rw [← Complex.normSq_eq_norm_sq]
    exact sum_normSq_steeringVector hN u
  rw [hsum, Real.sqrt_one]

/-- Unit Frobenius norm squared `‖pathAtom N_r N_t u_r u_t‖_F^2 = 1` for `N_r, N_t ≥ 1`. -/
theorem frobeniusNormSq_pathAtom {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (u_r u_t : ℝ) :
    frobeniusNormSq (pathAtom N_r N_t u_r u_t) = 1 := by
  rw [frobeniusNormSq_def]
  simp only [pathAtom_apply, Complex.normSq_mul, normSq_star_eq, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [sum_normSq_steeringVector hr u_r, sum_normSq_steeringVector ht u_t, mul_one]

/-- Unit Frobenius scale `channelScale (pathAtom N_r N_t u_r u_t) = 1` for `N_r, N_t ≥ 1`. -/
theorem channelScale_pathAtom {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (u_r u_t : ℝ) :
    channelScale (pathAtom N_r N_t u_r u_t) = 1 := by
  rw [channelScale_def, frobeniusNormSq_pathAtom hr ht u_r u_t, Real.sqrt_one]

/-- Unit Frobenius norm squared for every dictionary atom `D_{ij}` when `N_r, N_t ≥ 1`. -/
theorem frobeniusNormSq_dictAtom {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (R_r R_t : ℕ) (grid : DirectionGrid R_r R_t) (i : Fin R_r) (j : Fin R_t) :
    frobeniusNormSq (dictAtom N_r N_t R_r R_t grid i j) = 1 := by
  rw [dictAtom_def]
  exact frobeniusNormSq_pathAtom hr ht (grid.rxGrid i) (grid.txGrid j)

/-! ### 2. Exact Steering Inner Product and Normalized Dirichlet Kernel -/

private lemma star_steeringVector_mul_steeringVector (N : ℕ) (u₁ u₂ : ℝ) (n : Fin N) :
    star (steeringVector N u₁ n) * steeringVector N u₂ n =
      ((N : ℝ)⁻¹ : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * (u₂ - u₁)) := by
  rw [steeringVector_apply, steeringVector_apply]
  have h1 :
      Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u₁ =
        ((Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u₁ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 :
      Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u₂ =
        ((Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u₂ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hconj_scale :
      star ((Real.sqrt N : ℝ)⁻¹ : ℂ) = ((Real.sqrt N : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  rw [h1, h2, star_mul, hconj_scale, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hinv :
      ((Real.sqrt N : ℝ)⁻¹ : ℂ) * ((Real.sqrt N : ℝ)⁻¹ : ℂ) = ((N : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_inv]
  calc
    Complex.exp ((Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u₁ : ℝ) * -Complex.I) *
        ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
        (((Real.sqrt N : ℝ)⁻¹ : ℂ) *
          Complex.exp ((Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u₂ : ℝ) * Complex.I))
      = (((Real.sqrt N : ℝ)⁻¹ : ℂ) * ((Real.sqrt N : ℝ)⁻¹ : ℂ)) *
          (Complex.exp ((Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u₁ : ℝ) * -Complex.I) *
            Complex.exp ((Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u₂ : ℝ) * Complex.I)) := by
        ring
    _ = ((N : ℝ)⁻¹ : ℂ) *
          Complex.exp (Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * (u₂ - u₁)) := by
        rw [hinv, ← Complex.exp_add]
        congr 2
        push_cast
        ring

private lemma exp_sub_exp_neg_mul_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Exact inner product identity between two centered ULA steering vectors:
`∑ n, star (a_N(u₁)[n]) * a_N(u₂)[n] = κ_N(u₂ - u₁)`. -/
theorem sum_conj_steeringVector_mul {N : ℕ} (hN : 1 ≤ N) (u₁ u₂ : ℝ) :
    ∑ n : Fin N, star (steeringVector N u₁ n) * steeringVector N u₂ n =
      (dirichletKernel N (u₂ - u₁) : ℂ) := by
  let δ : ℝ := u₂ - u₁
  let θ : ℝ := Real.pi * δ / 2
  let w : ℂ := Complex.exp (-Complex.I * (((N : ℝ) - 1) * θ : ℝ))
  let z : ℂ := Complex.exp (Complex.I * (2 * θ : ℝ))
  have hterm : ∀ n : Fin N,
      star (steeringVector N u₁ n) * steeringVector N u₂ n =
        ((N : ℝ)⁻¹ : ℂ) * w * z ^ (n : ℕ) := by
    intro n
    rw [star_steeringVector_mul_steeringVector]
    have hpow : z ^ (n : ℕ) = Complex.exp ((n : ℕ) * (Complex.I * (2 * θ : ℝ))) :=
      (Complex.exp_nat_mul _ _).symm
    calc
      ((N : ℝ)⁻¹ : ℂ) *
          Complex.exp (Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * (u₂ - u₁))
        = ((N : ℝ)⁻¹ : ℂ) * (w * z ^ (n : ℕ)) := by
          congr 1
          rw [hpow, ← Complex.exp_add]
          congr 1
          dsimp only [δ, θ]
          push_cast
          ring
      _ = ((N : ℝ)⁻¹ : ℂ) * w * z ^ (n : ℕ) := by ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  by_cases hs : Real.sin θ = 0
  · rw [dirichletKernel_of_sin_eq_zero hs]
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
    have hz : z = 1 := by
      dsimp only [z]
      have harg : Complex.I * ((2 * θ : ℝ) : ℂ) = (m : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [← hm]
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hz]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNN : ((N : ℝ)⁻¹ : ℂ) * (N : ℂ) = 1 := by
      rw [← Complex.ofReal_natCast N, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hN0, Complex.ofReal_one]
    rw [mul_assoc, mul_comm w _, ← mul_assoc, hNN, one_mul]
    dsimp only [w]
    have hargw :
        -Complex.I * ((((N : ℝ) - 1) * θ : ℝ) : ℂ) =
          ((-(((N : ℝ) - 1) * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hargw, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    have hsin0 : Real.sin (((N : ℝ) - 1) * θ) = 0 := by
      have hmul : ((N : ℝ) - 1) * θ = (((N : ℤ) - 1) * m : ℤ) * Real.pi := by
        rw [← hm]
        push_cast
        ring
      rw [hmul]
      exact Real.sin_int_mul_pi _
    rw [hsin0, neg_zero, Complex.ofReal_zero, zero_mul, add_zero]
    congr 2
    dsimp only [θ]
    ring
  · rw [dirichletKernel_of_sin_ne_zero hs]
    have hz : z ≠ 1 := by
      intro hz1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := by norm_num [Complex.I_ne_zero]
      have hθc : (θ : ℂ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) := by
        apply mul_left_cancel₀ h2I
        calc
          (2 : ℂ) * Complex.I * (θ : ℂ) = Complex.I * ((2 * θ : ℝ) : ℂ) := by
            push_cast
            ring
          _ = m * (2 * Real.pi * Complex.I) := hm
          _ = (2 : ℂ) * Complex.I * (((m : ℝ) * Real.pi : ℝ) : ℂ) := by
            push_cast
            ring
      have hθ : θ = (m : ℝ) * Real.pi := Complex.ofReal_inj.mp hθc
      exact hs (hθ ▸ Real.sin_int_mul_pi m)
    rw [geom_sum_eq hz]
    let e1 : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
    have hwzN : w * (z ^ N - 1) = e1 * (2 * Complex.I * (Real.sin ((N : ℝ) * θ) : ℂ)) := by
      have hw1 : w * z ^ N = e1 * Complex.exp (Complex.I * (((N : ℝ) * θ : ℝ) : ℂ)) := by
        dsimp only [w, z, e1]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hw2 : w = e1 * Complex.exp (-Complex.I * (((N : ℝ) * θ : ℝ) : ℂ)) := by
        dsimp only [w, e1]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_sub, mul_one, hw1]
      nth_rw 1 [hw2]
      rw [← mul_sub, exp_sub_exp_neg_mul_I]
    have hz1_fac : z - 1 = e1 * (2 * Complex.I * (Real.sin θ : ℂ)) := by
      have hz_eq : z = e1 * Complex.exp (Complex.I * (θ : ℂ)) := by
        dsimp only [z, e1]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h1_eq : (1 : ℂ) = e1 * Complex.exp (-Complex.I * (θ : ℂ)) := by
        dsimp only [e1]
        rw [← Complex.exp_add]
        have hzero : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
        rw [hzero, Complex.exp_zero]
      rw [hz_eq]
      nth_rw 1 [h1_eq]
      rw [← mul_sub, exp_sub_exp_neg_mul_I]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by norm_num [Complex.I_ne_zero]
    have hfac0 : e1 * (2 * Complex.I) ≠ 0 := mul_ne_zero he1 h2I
    have hdiv :
        w * ((z ^ N - 1) / (z - 1)) =
          (Real.sin ((N : ℝ) * θ) : ℂ) / (Real.sin θ : ℂ) := by
      rw [← mul_div_assoc, hwzN, hz1_fac]
      have ha :
          e1 * (2 * Complex.I * (Real.sin ((N : ℝ) * θ) : ℂ)) =
            (e1 * (2 * Complex.I)) * (Real.sin ((N : ℝ) * θ) : ℂ) := by ring
      have hb :
          e1 * (2 * Complex.I * (Real.sin θ : ℂ)) =
            (e1 * (2 * Complex.I)) * (Real.sin θ : ℂ) := by ring
      rw [ha, hb, mul_div_mul_left _ _ hfac0]
    rw [mul_assoc, hdiv, ← Complex.ofReal_inv, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    have hargN : (N : ℝ) * θ = (N : ℝ) * Real.pi * δ / 2 := by
      dsimp only [θ]
      ring
    rw [hargN]
    dsimp only [δ, θ]
    ring

/-- Normalized Dirichlet kernel at `0` equals `1` for every `N ≥ 1`. -/
theorem dirichletKernel_zero {N : ℕ} (hN : 1 ≤ N) :
    dirichletKernel N 0 = 1 := by
  have h := sum_conj_steeringVector_mul hN 0 0
  rw [sub_self] at h
  have hnorm : ∑ n : Fin N, star (steeringVector N 0 n) * steeringVector N 0 n = 1 := by
    have hterm : ∀ n : Fin N,
        star (steeringVector N 0 n) * steeringVector N 0 n =
          (Complex.normSq (steeringVector N 0 n) : ℂ) := by
      intro n
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp_rw [hterm, ← Complex.ofReal_sum, sum_normSq_steeringVector hN 0, Complex.ofReal_one]
  rw [hnorm] at h
  exact Complex.ofReal_inj.mp h.symm

/-- Even symmetry `κ_N(-δ) = κ_N(δ)` of the normalized Dirichlet kernel. -/
theorem dirichletKernel_neg (N : ℕ) (δ : ℝ) :
    dirichletKernel N (-δ) = dirichletKernel N δ := by
  rw [dirichletKernel_def, dirichletKernel_def]
  have hsin_neg : Real.sin (Real.pi * (-δ) / 2) = -Real.sin (Real.pi * δ / 2) := by
    rw [← Real.sin_neg]
    congr 1
    ring
  simp_rw [hsin_neg, neg_eq_zero]
  split_ifs with hs
  · have hcos_arg :
        ((N : ℝ) - 1) * Real.pi * (-δ) / 2 = -(((N : ℝ) - 1) * Real.pi * δ / 2) := by ring
    rw [hcos_arg, Real.cos_neg]
  · have hsinN : Real.sin ((N : ℝ) * Real.pi * (-δ) / 2) =
        -Real.sin ((N : ℝ) * Real.pi * δ / 2) := by
      rw [← Real.sin_neg]
      congr 1
      ring
    rw [hsinN, mul_neg, neg_div_neg_eq]

/-- Unit modulus bound `|κ_N(δ)| ≤ 1` for every `N ≥ 1` and `δ : ℝ`. -/
theorem abs_dirichletKernel_le_one {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) :
    |dirichletKernel N δ| ≤ 1 := by
  have hid := sum_conj_steeringVector_mul hN 0 δ
  rw [sub_zero] at hid
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hid]
  calc
    ‖∑ n : Fin N, star (steeringVector N 0 n) * steeringVector N δ n‖
      ≤ ∑ n : Fin N, ‖star (steeringVector N 0 n) * steeringVector N δ n‖ :=
        norm_sum_le _ _
    _ = ∑ n : Fin N, (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, norm_star, norm_steeringVector_apply, norm_steeringVector_apply]
    _ = 1 := by
        simp only [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Global continuity of `δ ↦ κ_N(δ)` on `ℝ` for every `N ≥ 1`, including removable
singularities. -/
theorem continuous_dirichletKernel {N : ℕ} (hN : 1 ≤ N) :
    Continuous (dirichletKernel N) := by
  have hcongr :
      dirichletKernel N =
        fun δ ↦ (∑ n : Fin N, star (steeringVector N 0 n) * steeringVector N δ n).re := by
    ext δ
    have hid := sum_conj_steeringVector_mul hN 0 δ
    rw [sub_zero] at hid
    rw [hid, Complex.ofReal_re]
  rw [hcongr]
  refine Complex.continuous_re.comp ?_
  simp_rw [steeringVector_apply]
  fun_prop

/-! ### 3. Effective Spatial Angle Bijection and Analytical Reconstruction -/

/-- Exact inversion `sin(arcsin(u)) = u` for spatial coordinates `u ∈ [-1, 1]`. -/
theorem sin_effectiveAngle {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sin (effectiveAngle u) = u := by
  rw [effectiveAngle_apply]
  exact Real.sin_arcsin' hu

/-- Exact inversion `arcsin(sin(ψ)) = ψ` for effective angles `ψ ∈ [-π/2, π/2]`. -/
theorem effectiveAngle_sin {ψ : ℝ} (hψ : ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    effectiveAngle (Real.sin ψ) = ψ := by
  rw [effectiveAngle_apply]
  exact Real.arcsin_sin' hψ

/-- Equivalence between spatial coordinates `u ∈ [-1, 1]` and effective spatial angles
`ψ ∈ [-π/2, π/2]`. -/
noncomputable def angleCoordEquiv :
    Set.Icc (-1 : ℝ) 1 ≃ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) where
  toFun u := ⟨effectiveAngle u.1, by rw [effectiveAngle_apply]; exact Real.arcsin_mem_Icc u.1⟩
  invFun ψ := ⟨Real.sin ψ.1, Real.sin_mem_Icc ψ.1⟩
  left_inv u := Subtype.ext (sin_effectiveAngle u.2)
  right_inv ψ := Subtype.ext (effectiveAngle_sin ψ.2)

@[simp]
theorem angleCoordEquiv_apply (u : Set.Icc (-1 : ℝ) 1) :
    (angleCoordEquiv u : ℝ) = effectiveAngle u.1 := by
  rfl

@[simp]
theorem angleCoordEquiv_symm_apply (ψ : Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    (angleCoordEquiv.symm ψ : ℝ) = Real.sin ψ.1 := by
  rfl

/-- Base-station analytical reconstruction equals `multipathChannel` evaluated at the decoded
gains `(paths k).gain` and sine coordinates `sin((paths k).rxAngle)`, `sin((paths k).txAngle)`. -/
theorem reconstructChannel_eq_multipathChannel (N_r N_t K : ℕ) (paths : Fin K → PathEntry) :
    reconstructChannel N_r N_t K paths =
      multipathChannel N_r N_t K (fun k ↦ (paths k).gain)
        (fun k ↦ Real.sin (paths k).rxAngle) (fun k ↦ Real.sin (paths k).txAngle) := by
  rw [reconstructChannel_def, multipathChannel_def]
  simp only [PathEntry.rxCoord_def, PathEntry.txCoord_def]

/-- When transmitted `PathEntry` angles encode `effectiveAngle (u_r k)` and
`effectiveAngle (u_t k)` with `u_r k, u_t k ∈ [-1, 1]`, `reconstructChannel` recovers
`multipathChannel` identically. -/
theorem reconstructChannel_eq_of_effectiveAngle (N_r N_t K : ℕ) (paths : Fin K → PathEntry)
    (u_r u_t : Fin K → ℝ)
    (hr : ∀ k, u_r k ∈ Set.Icc (-1 : ℝ) 1) (ht : ∀ k, u_t k ∈ Set.Icc (-1 : ℝ) 1)
    (h_rx : ∀ k, (paths k).rxAngle = effectiveAngle (u_r k))
    (h_tx : ∀ k, (paths k).txAngle = effectiveAngle (u_t k)) :
    reconstructChannel N_r N_t K paths =
      multipathChannel N_r N_t K (fun k ↦ (paths k).gain) u_r u_t := by
  rw [reconstructChannel_eq_multipathChannel]
  have hrx_sin : (fun k ↦ Real.sin (paths k).rxAngle) = u_r := by
    ext k
    rw [h_rx k, sin_effectiveAngle (hr k)]
  have htx_sin : (fun k ↦ Real.sin (paths k).txAngle) = u_t := by
    ext k
    rw [h_tx k, sin_effectiveAngle (ht k)]
  rw [hrx_sin, htx_sin]

/-- Exact channel recovery for `PathEntry.ofCoords` whenever all spatial coordinates lie in
`[-1, 1]`. -/
theorem reconstructChannel_ofCoords (N_r N_t K : ℕ) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ)
    (hr : ∀ k, u_r k ∈ Set.Icc (-1 : ℝ) 1) (ht : ∀ k, u_t k ∈ Set.Icc (-1 : ℝ) 1) :
    reconstructChannel N_r N_t K (fun k ↦ PathEntry.ofCoords (g k) (u_r k) (u_t k)) =
      multipathChannel N_r N_t K g u_r u_t := by
  have h :=
    reconstructChannel_eq_of_effectiveAngle N_r N_t K
      (fun k ↦ PathEntry.ofCoords (g k) (u_r k) (u_t k)) u_r u_t hr ht
      (fun k ↦ PathEntry.ofCoords_rxAngle (g k) (u_r k) (u_t k))
      (fun k ↦ PathEntry.ofCoords_txAngle (g k) (u_r k) (u_t k))
  simpa only [PathEntry.ofCoords_gain] using h

/-! ### 4. Channel Frobenius Normalization and Linearity -/

/-- Squared Frobenius norm of `A` vanishes if and only if `A = 0`. -/
theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_def]
  constructor
  · intro h
    ext i j
    have hi :=
      Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦
        Finset.sum_nonneg fun c _ ↦ Complex.normSq_nonneg (A r c)) |>.mp h i (Finset.mem_univ i)
    have hj :=
      Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦
        Complex.normSq_nonneg (A i c)) |>.mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj
  · rintro rfl
    simp

/-- Channel Frobenius scale `h_scale = ‖H‖_F` is strictly positive for any nonzero channel. -/
theorem channelScale_pos_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℂ} (hH : H ≠ 0) :
    0 < channelScale H := by
  rw [channelScale_def, Real.sqrt_pos]
  exact lt_of_le_of_ne (frobeniusNormSq_nonneg H)
    (Ne.symm ((frobeniusNormSq_eq_zero_iff H).not.mpr hH))

/-- Rescaling a matrix by `c : ℂ` scales `frobeniusNormSq` by `Complex.normSq c`. -/
theorem frobeniusNormSq_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℂ) (A : Matrix m n ℂ) :
    frobeniusNormSq (c • A) = Complex.normSq c * frobeniusNormSq A := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]

/-- Every nonzero channel has unit squared Frobenius norm after normalization. -/
theorem frobeniusNormSq_normalizedChannel {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℂ} (hH : H ≠ 0) :
    frobeniusNormSq (normalizedChannel H) = 1 := by
  rw [normalizedChannel_def, frobeniusNormSq_smul, ← Complex.ofReal_inv, normSq_ofReal_eq,
    inv_pow, channelScale_sq]
  exact inv_mul_cancel₀ ((frobeniusNormSq_eq_zero_iff H).not.mpr hH)

/-- Every nonzero channel has unit `channelScale` after normalization. -/
theorem channelScale_normalizedChannel {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n ℂ} (hH : H ≠ 0) :
    channelScale (normalizedChannel H) = 1 := by
  rw [channelScale_def, frobeniusNormSq_normalizedChannel hH, Real.sqrt_one]

/-- Exact reconstruction of `H` from `channelScale H` and `normalizedChannel H` for all `H`. -/
theorem channelScale_smul_normalizedChannel {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) :
    ((channelScale H : ℝ) : ℂ) • normalizedChannel H = H := by
  by_cases hH : H = 0
  · subst hH
    simp
  · have hpos : channelScale H ≠ 0 := ne_of_gt (channelScale_pos_of_ne_zero hH)
    rw [normalizedChannel_def, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hpos, Complex.ofReal_one, one_smul]

/-- Sesquilinearity of `frobeniusInner` in the second argument (scalar multiplication). -/
theorem frobeniusInner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) (c : ℂ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_eq_sum, frobeniusInner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Additivity of `frobeniusInner` in the second argument. -/
theorem frobeniusInner_add_right {m n : Type*} [Fintype m] [Fintype n]
    (A B₁ B₂ : Matrix m n ℂ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  rw [frobeniusInner_eq_sum, frobeniusInner_eq_sum, frobeniusInner_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.add_apply, mul_add]

/-- Finite-sum linearity of `frobeniusInner` in the second argument. -/
theorem frobeniusInner_sum_right {m n ι : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (A : Matrix m n ℂ) (B : ι → Matrix m n ℂ) :
    frobeniusInner A (∑ k ∈ s, B k) = ∑ k ∈ s, frobeniusInner A (B k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobeniusInner_eq_sum]
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, frobeniusInner_add_right, ih, Finset.sum_insert hk]

/-- Scaling equivariance of `evidenceMap` under channel normalization. -/
theorem evidenceMap_normalizedChannel (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    evidenceMap N_r N_t R_r R_t grid (normalizedChannel H) =
      ((channelScale H : ℝ)⁻¹ : ℂ) • evidenceMap N_r N_t R_r R_t grid H := by
  ext i j
  rw [evidenceMap_apply, normalizedChannel_def, frobeniusInner_smul_right]
  simp only [Matrix.smul_apply, smul_eq_mul, evidenceMap_apply]

/-! ### 5. Lemma B.1: Exact Evidence-Map Factorization, Rank Bound, and Gramians -/

/-- Single-path inner product `⟨D_{ij}, pathAtom u_r u_t⟩_F = b_r[i] * star(b_t[j])`. -/
theorem frobeniusInner_dictAtom_pathAtom (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (u_r u_t : ℝ) (i : Fin R_r) (j : Fin R_t) :
    frobeniusInner (dictAtom N_r N_t R_r R_t grid i j) (pathAtom N_r N_t u_r u_t) =
      receiveFootprint N_r R_r grid.rxGrid u_r i *
        star (transmitFootprint N_t R_t grid.txGrid u_t j) := by
  rw [frobeniusInner_eq_sum, receiveFootprint_apply, transmitFootprint_apply]
  simp only [dictAtom_apply, pathAtom_apply, star_mul', star_star]
  symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_mul', star_star]
  ring

/-- Evidence map of a single rank-1 atom equals the outer product of its 1D footprints. -/
theorem evidenceMap_pathAtom (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (u_r u_t : ℝ) :
    evidenceMap N_r N_t R_r R_t grid (pathAtom N_r N_t u_r u_t) =
      Matrix.vecMulVec (receiveFootprint N_r R_r grid.rxGrid u_r)
        (star (transmitFootprint N_t R_t grid.txGrid u_t)) := by
  ext i j
  rw [evidenceMap_apply, frobeniusInner_dictAtom_pathAtom]
  rfl

/-- Entrywise rank-1 sum factorization: the evidence map of a $K$-path channel decomposes into a
sum of $K$ rank-1 outer products of receive and transmit footprints. -/
theorem evidenceMap_multipathChannel (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t) =
      ∑ k : Fin K,
        g k • Matrix.vecMulVec
          (receiveFootprint N_r R_r grid.rxGrid (u_r k))
          (star (transmitFootprint N_t R_t grid.txGrid (u_t k))) := by
  ext i j
  rw [evidenceMap_apply, multipathChannel_def, frobeniusInner_sum_right]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frobeniusInner_smul_right, frobeniusInner_dictAtom_pathAtom]
  rfl

/-- Matrix factorization `C = B_r * diagonal g * B_t^H`: the evidence map of a $K$-path channel
factors through the receive and transmit footprint matrices. -/
theorem lemma_B1_evidence_factorization (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t) =
      footprintMatrixR N_r R_r K grid.rxGrid u_r *
        Matrix.diagonal g *
        (footprintMatrixT N_t R_t K grid.txGrid u_t)ᴴ := by
  rw [evidenceMap_multipathChannel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    footprintMatrixR_apply, footprintMatrixT_apply, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_ite_eq' Finset.univ k
    (fun x ↦ receiveFootprint N_r R_r grid.rxGrid (u_r x) i * g x)]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Receive footprint entry expressed via the normalized Dirichlet kernel (`N_r ≥ 1`). -/
theorem receiveFootprint_eq_dirichletKernel {N_r : ℕ} (hN : 1 ≤ N_r) (R_r : ℕ)
    (rxGrid : Fin R_r → ℝ) (u_r : ℝ) (i : Fin R_r) :
    receiveFootprint N_r R_r rxGrid u_r i = (dirichletKernel N_r (u_r - rxGrid i) : ℂ) := by
  rw [receiveFootprint_apply]
  exact sum_conj_steeringVector_mul hN (rxGrid i) u_r

/-- Transmit footprint entry expressed via the normalized Dirichlet kernel (`N_t ≥ 1`). -/
theorem transmitFootprint_eq_dirichletKernel {N_t : ℕ} (hN : 1 ≤ N_t) (R_t : ℕ)
    (txGrid : Fin R_t → ℝ) (u_t : ℝ) (j : Fin R_t) :
    transmitFootprint N_t R_t txGrid u_t j = (dirichletKernel N_t (u_t - txGrid j) : ℂ) := by
  rw [transmitFootprint_apply]
  exact sum_conj_steeringVector_mul hN (txGrid j) u_t

/-- Explicit Dirichlet-kernel expansion of the evidence map `C_{ij}` for a $K$-path channel
when `N_r, N_t ≥ 1`. -/
theorem evidenceMap_multipathChannel_apply_dirichlet {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (R_r R_t K : ℕ) (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ)
    (i : Fin R_r) (j : Fin R_t) :
    evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t) i j =
      ∑ k : Fin K,
        g k *
          (dirichletKernel N_r (u_r k - grid.rxGrid i) : ℂ) *
          (dirichletKernel N_t (u_t k - grid.txGrid j) : ℂ) := by
  rw [evidenceMap_multipathChannel]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.star_apply, receiveFootprint_eq_dirichletKernel hr,
    transmitFootprint_eq_dirichletKernel ht, Complex.star_def, Complex.conj_ofReal, mul_assoc]

/-- Active receive subspace inclusion: the column space of `C` is contained in the column space
of `B_r`. -/
theorem lemma_B1_range_mulVecLin (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    LinearMap.range
        (evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)).mulVecLin ≤
      LinearMap.range (footprintMatrixR N_r R_r K grid.rxGrid u_r).mulVecLin := by
  rw [lemma_B1_evidence_factorization, Matrix.mul_assoc, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- Active transmit subspace inclusion: the column space of `C^H` is contained in the column space
of `B_t`. -/
theorem lemma_B1_conjTranspose_range_mulVecLin (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    LinearMap.range
        (evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t))ᴴ.mulVecLin ≤
      LinearMap.range (footprintMatrixT N_t R_t K grid.txGrid u_t).mulVecLin := by
  rw [lemma_B1_evidence_factorization, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- Rank bound for the evidence map of a $K$-path channel (`rank(C) ≤ K`). -/
theorem lemma_B1_rank_le (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    (evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)).rank ≤ K := by
  have hrange := lemma_B1_range_mulVecLin N_r N_t R_r R_t K grid g u_r u_t
  have hle :
      (evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)).rank ≤
        (footprintMatrixR N_r R_r K grid.rxGrid u_r).rank :=
    Submodule.finrank_mono hrange
  have hB :
      (footprintMatrixR N_r R_r K grid.rxGrid u_r).rank ≤ K := by
    rw [Matrix.rank]
    exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun ℂ)
  exact hle.trans hB

/-- Receive evidence Gramian factorization
`C * C^H = B_r * diagonal g * (B_t^H * B_t) * (diagonal g)^H * B_r^H`. -/
theorem lemma_B1_gramian_r (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    let C := evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)
    let B_r := footprintMatrixR N_r R_r K grid.rxGrid u_r
    let B_t := footprintMatrixT N_t R_t K grid.txGrid u_t
    C * Cᴴ =
      B_r * Matrix.diagonal g * (B_tᴴ * B_t) * (Matrix.diagonal g)ᴴ * B_rᴴ := by
  dsimp only
  rw [lemma_B1_evidence_factorization]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Transmit evidence Gramian factorization
`C^H * C = B_t * (diagonal g)^H * (B_r^H * B_r) * diagonal g * B_t^H`. -/
theorem lemma_B1_gramian_t (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    let C := evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)
    let B_r := footprintMatrixR N_r R_r K grid.rxGrid u_r
    let B_t := footprintMatrixT N_t R_t K grid.txGrid u_t
    Cᴴ * C =
      B_t * (Matrix.diagonal g)ᴴ * (B_rᴴ * B_r) * Matrix.diagonal g * B_tᴴ := by
  dsimp only
  rw [lemma_B1_evidence_factorization]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Combined receive and transmit evidence Gramian factorizations. -/
theorem lemma_B1_gramians (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    let C := evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)
    let B_r := footprintMatrixR N_r R_r K grid.rxGrid u_r
    let B_t := footprintMatrixT N_t R_t K grid.txGrid u_t
    C * Cᴴ =
        B_r * Matrix.diagonal g * (B_tᴴ * B_t) * (Matrix.diagonal g)ᴴ * B_rᴴ ∧
      Cᴴ * C =
        B_t * (Matrix.diagonal g)ᴴ * (B_rᴴ * B_r) * Matrix.diagonal g * B_tᴴ :=
  ⟨lemma_B1_gramian_r N_r N_t R_r R_t K grid g u_r u_t,
    lemma_B1_gramian_t N_r N_t R_r R_t K grid g u_r u_t⟩

/-- Receive Gramian range inclusion `range(C * C^H) ≤ range(B_r)`. -/
theorem lemma_B1_gramian_r_range_mulVecLin (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    let C := evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)
    let B_r := footprintMatrixR N_r R_r K grid.rxGrid u_r
    LinearMap.range (C * Cᴴ).mulVecLin ≤ LinearMap.range B_r.mulVecLin := by
  intro C B_r
  rw [Matrix.mulVecLin_mul]
  exact (LinearMap.range_comp_le_range _ _).trans
    (lemma_B1_range_mulVecLin N_r N_t R_r R_t K grid g u_r u_t)

/-- Transmit Gramian range inclusion `range(C^H * C) ≤ range(B_t)`. -/
theorem lemma_B1_gramian_t_range_mulVecLin (N_r N_t R_r R_t K : ℕ)
    (grid : DirectionGrid R_r R_t) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ) :
    let C := evidenceMap N_r N_t R_r R_t grid (multipathChannel N_r N_t K g u_r u_t)
    let B_t := footprintMatrixT N_t R_t K grid.txGrid u_t
    LinearMap.range (Cᴴ * C).mulVecLin ≤ LinearMap.range B_t.mulVecLin := by
  intro C B_t
  rw [Matrix.mulVecLin_mul]
  exact (LinearMap.range_comp_le_range _ _).trans
    (lemma_B1_conjTranspose_range_mulVecLin N_r N_t R_r R_t K grid g u_r u_t)

/-! ### 6. Reference ASU Grid Benchmark and Intended-Domain Sanity Checks -/

/-- Every coordinate in `asuReferenceGrid` lies in the valid spatial interval `[-1, 1]`. -/
theorem asuReferenceGrid_rxGrid_mem_Icc (i : Fin 28) :
    asuReferenceGrid.rxGrid i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [asuReferenceGrid_rxGrid, uniformGridAxis_of_two_le (by decide), asuMaxCoord_def]
  have hsin_nonneg : 0 ≤ Real.sin (75 * Real.pi / 180) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
  have hsin_le_one : Real.sin (75 * Real.pi / 180) ≤ 1 := Real.sin_le_one _
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
  have hi27 : (i : ℝ) ≤ 27 := by exact_mod_cast Nat.le_pred_of_lt i.2
  have hdenom : ((28 : ℕ) : ℝ) - 1 = 27 := by norm_num
  rw [hdenom]
  constructor <;> nlinarith

/-- Non-vacuity witness on the `32 × 32` ASU configuration: a two-path channel with off-grid
directions has positive Frobenius scale, unit-norm normalized channel, exact base-station
reconstruction from its `8`-scalar path payload, and rank `≤ 2` evidence map on
`asuReferenceGrid`. -/
theorem asu_two_path_channel_benchmark :
    ∃ (H : Matrix (Fin 32) (Fin 32) ℂ) (paths : Fin 2 → PathEntry),
      H ≠ 0 ∧
      0 < channelScale H ∧
      frobeniusNormSq (normalizedChannel H) = 1 ∧
      realPayloadSize 2 = 8 ∧
      reconstructChannel 32 32 2 paths = H ∧
      (evidenceMap 32 32 28 28 asuReferenceGrid H).rank ≤ 2 := by
  let g : Fin 2 → ℂ := fun k ↦ if k.1 = 0 then (1 : ℂ) else (2 : ℂ) * Complex.I
  let u_r : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then (1 / 4 : ℝ) else (-1 / 3 : ℝ)
  let u_t : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then (-1 / 5 : ℝ) else (1 / 2 : ℝ)
  let H := multipathChannel 32 32 2 g u_r u_t
  let paths : Fin 2 → PathEntry := fun k ↦ PathEntry.ofCoords (g k) (u_r k) (u_t k)
  have hr : ∀ k, u_r k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    fin_cases k <;> norm_num [u_r]
  have ht : ∀ k, u_t k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    fin_cases k <;> norm_num [u_t]
  have hrec : reconstructChannel 32 32 2 paths = H :=
    reconstructChannel_ofCoords 32 32 2 g u_r u_t hr ht
  have hH_ne : H ≠ 0 := by
    intro h0
    have h00 :
        frobeniusInner (pathAtom 32 32 (1 / 4 : ℝ) (-1 / 5 : ℝ)) H = 0 := by
      rw [h0, frobeniusInner_eq_sum]
      simp
    have hexp :
        frobeniusInner (pathAtom 32 32 (1 / 4 : ℝ) (-1 / 5 : ℝ)) H =
          (1 : ℂ) +
            ((2 : ℂ) * Complex.I) *
              (dirichletKernel 32 (-1 / 3 - 1 / 4 : ℝ) : ℂ) *
              (dirichletKernel 32 (1 / 2 - -1 / 5 : ℝ) : ℂ) := by
      dsimp only [H]
      rw [multipathChannel_def, frobeniusInner_sum_right, Fin.sum_univ_two]
      have hg0 : g 0 = 1 := rfl
      have hu0 : u_r 0 = 1 / 4 := rfl
      have ht0 : u_t 0 = -1 / 5 := rfl
      have hterm0 :
          frobeniusInner (pathAtom 32 32 (1 / 4 : ℝ) (-1 / 5 : ℝ))
              (g 0 • pathAtom 32 32 (u_r 0) (u_t 0)) =
            (1 : ℂ) := by
        rw [hg0, hu0, ht0, frobeniusInner_smul_right, frobeniusInner_self_eq_frobeniusNormSq,
          frobeniusNormSq_pathAtom (by decide) (by decide), Complex.ofReal_one, mul_one]
      have hg1 : g 1 = (2 : ℂ) * Complex.I := rfl
      have hu1 : u_r 1 = -1 / 3 := rfl
      have ht1 : u_t 1 = 1 / 2 := rfl
      have hterm1 :
          frobeniusInner (pathAtom 32 32 (1 / 4 : ℝ) (-1 / 5 : ℝ))
              (g 1 • pathAtom 32 32 (u_r 1) (u_t 1)) =
            ((2 : ℂ) * Complex.I) *
              (dirichletKernel 32 (-1 / 3 - 1 / 4 : ℝ) : ℂ) *
              (dirichletKernel 32 (1 / 2 - -1 / 5 : ℝ) : ℂ) := by
        rw [hg1, hu1, ht1, frobeniusInner_smul_right]
        have hd :
            frobeniusInner (pathAtom 32 32 (1 / 4 : ℝ) (-1 / 5 : ℝ))
                (pathAtom 32 32 (-1 / 3 : ℝ) (1 / 2 : ℝ)) =
              (dirichletKernel 32 (-1 / 3 - 1 / 4 : ℝ) : ℂ) *
                (dirichletKernel 32 (1 / 2 - -1 / 5 : ℝ) : ℂ) := by
          rw [frobeniusInner_eq_sum]
          simp only [pathAtom_apply, star_mul', star_star]
          have hsum_eq :
              (∑ x : Fin 32,
                ∑ y : Fin 32,
                  star (steeringVector 32 (1 / 4) x) * steeringVector 32 (-1 / 5) y *
                    (steeringVector 32 (-1 / 3) x * star (steeringVector 32 (1 / 2) y))) =
                (∑ x : Fin 32,
                  star (steeringVector 32 (1 / 4) x) * steeringVector 32 (-1 / 3) x) *
                  star (∑ y : Fin 32,
                    star (steeringVector 32 (-1 / 5) y) * steeringVector 32 (1 / 2) y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [star_mul', star_star]
            ring
          rw [hsum_eq, sum_conj_steeringVector_mul (by decide),
            sum_conj_steeringVector_mul (by decide)]
          simp only [Complex.star_def, Complex.conj_ofReal]
        rw [hd]
        ring
      rw [hterm0, hterm1]
    rw [hexp] at h00
    have hre := congrArg Complex.re h00
    simp at hre
  exact ⟨H, paths, hH_ne, channelScale_pos_of_ne_zero hH_ne,
    frobeniusNormSq_normalizedChannel hH_ne, realPayloadSize_apply 2, hrec,
    lemma_B1_rank_le 32 32 28 28 2 asuReferenceGrid g u_r u_t⟩

end Papers.arxiv_2608_18522
