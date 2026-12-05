module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.FeynmanRulesCore
public import Papers.arxiv_2601_22140.FrequencyContour
public import Papers.arxiv_2601_22140.FrequencyIntegrability
public import Papers.arxiv_2601_22140.GGLRegularisation
public import Papers.arxiv_2601_22140.KMSOperators
public import Papers.arxiv_2601_22140.OneLoopDiagrams
public import Papers.arxiv_2601_22140.WavevectorIntegrals
public import Papers.arxiv_2601_22140.WavevectorInvolution
public import Papers.arxiv_2601_22140.WavevectorPolynomials

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# GGL Diagram Vanishing and End-to-End Evaluation Bridges

Formalizes GGL contour vanishing of purely retarded/advanced and non-unitary one-loop diagrams
(`main.tex:1612–1678`) and end-to-end bridges to frequency integration, small-wavevector
resummation, and Bernoulli expansions (`eq (167–177)`, `eq (277–311)`, `eq (1069–1074)`) in
`arXiv:2601.22140v1`.

## Main declarations

* `polyDivX`, `freqDPoly`, `polyDivX_mul_sub`, `polyDivX_natDegree_le`, `freqDPoly_natDegree_le`,
  `coeff_freqDPoly_eq_rescale`, `freqDPoly_one`, `freqDPoly_two`, `tendsto_freqDPoly_eval`:
  polynomial quotient and degree bounds for cancelling removable `ω' = 0` poles under GGL
  regularisation, plus Fourier-space truncation `freqDPoly` of $\mathfrak{D}(\omega)$
  (`eq (213–217)`) and convergence to `freqD` on `‖hb * ω‖ < 2π`.
* `corr4RRGGLPoly_integral_zero`, `corr3x3RarrGGLDropHalfPoly_integral_zero`,
  `corr3x3RaraGGLPoly_integral_zero`, `corr3x3RaraNonunitaryGGL_integral_zero`,
  `corr4RaGGLPoly_integral_zero`, `corr4RaNonunitaryGGL_integral_zero`: GGL vanishing of all
  retarded/advanced tadpoles and loops (`main.tex:1612–1678`).
* `classical_freqIntegral_eval`, `oneLoop_freq_integral_eval`, `oneLoop_zeroK_coth_bridge`,
  `D2_op_bernoulli_coeff`: end-to-end evaluation bridges (`eq (167–177)`, `eq (277–311)`,
  `eq (1069–1074)`).

## Source correspondence

* `main.tex`:
  - `Overview of results` (`eq (167–177)`, `eq (213–217)`, `eq (277–311)`, lines 166–177,
    211–218, 277–311).
  - `\label{sec:quantum-action-full}` (`eq (1069–1074)`, lines 1069–1074).
  - `\label{sec:one-loop}` (`main.tex:1611–1678`).
-/

namespace Papers.arxiv_2601_22140

open Complex Filter MeasureTheory Polynomial Set
open scoped BigOperators Nat Real Topology

@[expose] public section

/-- Polynomial quotient `(P(X) - P(0)) / X` used to cancel removable `ω' = 0` factors in
GGL-regularised one-loop integrands. -/
noncomputable def polyDivX (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff (i + 1)) * Polynomial.X ^ i

/-- Even polynomial truncation of `freqD` at order $\hbar^{2M}$ in Fourier space
($\partial_t \mapsto -i\omega$, i.e. $X \mapsto -i \frac{\hbar\beta}{2}\omega$ in `cotMulXSeries`,
yielding `(-1 : ℂ) ^ j = (-Complex.I) ^ (2 * j)` in `eq (213–217)`). -/
noncomputable def freqDPoly (hb : ℂ) (M : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (M + 1),
    Polynomial.C ((-1 : ℂ) ^ j * PowerSeries.coeff (2 * j) cotMulXSeries *
        (hb / 2) ^ (2 * j)) *
      Polynomial.X ^ (2 * j)

end

public section

/-! ### 1. Polynomial Quotient and GGL Nonvanishing Helpers -/

theorem polyDivX_mul_sub (P : Polynomial ℂ) (z : ℂ) :
    z * (polyDivX P).eval z = P.eval z - P.eval 0 := by
  have heval0 : P.eval 0 = P.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range]
    cases P.natDegree with
    | zero => simp
    | succ k => rw [Finset.sum_range_succ']; simp
  rw [polyDivX, Polynomial.eval_finsetSum, Finset.mul_sum, Polynomial.eval_eq_sum_range]
  cases hdeg : P.natDegree with
  | zero =>
    rw [Finset.sum_range_one, heval0]; simp
  | succ m =>
    rw [Finset.sum_range_succ' _ (m + 1)]
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
            z * (Polynomial.C (P.coeff (k + 1)) * Polynomial.X ^ k).eval z =
          ∑ k ∈ Finset.range (m + 1), P.coeff (k + 1) * z ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [pow_succ']; ring
    rw [hsum, heval0, pow_zero, mul_one, add_sub_cancel_right]

theorem polyDivX_natDegree_le (P : Polynomial ℂ) : (polyDivX P).natDegree ≤ P.natDegree - 1 := by
  rw [polyDivX]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun i hi ↦ ?_
  have hi_lt : i < P.natDegree := Finset.mem_range.mp hi
  exact (Polynomial.natDegree_C_mul_X_pow_le (P.coeff (i + 1)) i).trans (by omega)

/-- Degree bound for the $\hbar^{2M}$ Fourier truncation `freqDPoly hb M`. -/
theorem freqDPoly_natDegree_le (hb : ℂ) (M : ℕ) : (freqDPoly hb M).natDegree ≤ 2 * M := by
  rw [freqDPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun j hj ↦ ?_
  have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Every coefficient of degree `k ≤ 2 * M` in `freqDPoly hb M` matches `cotMulXSeries` rescaled
by `-Complex.I * (hb / 2)` (corresponding to $\partial_t \mapsto -i\omega$). -/
theorem coeff_freqDPoly_eq_rescale {hb : ℂ} {M k : ℕ} (hk : k ≤ 2 * M) :
    (freqDPoly hb M).coeff k =
      PowerSeries.coeff k (PowerSeries.rescale (-Complex.I * (hb / 2)) cotMulXSeries) := by
  rw [freqDPoly, Polynomial.finsetSum_coeff, PowerSeries.coeff_rescale]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single m]
    · have hI : (-Complex.I * (hb / 2)) ^ (2 * m) = (-1 : ℂ) ^ m * (hb / 2) ^ (2 * m) := by
        rw [mul_pow, pow_mul (-Complex.I) 2 m, show (-Complex.I) ^ 2 = (-1 : ℂ) by
          rw [neg_sq, Complex.I_sq]]
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, hI]
      ring
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hj (by omega))
    · intro hm_not
      exact absurd hm hm_not
  · have hsum0 : ∑ j ∈ Finset.range (M + 1),
        (if 2 * m + 1 = 2 * j then
          (-1 : ℂ) ^ j * PowerSeries.coeff (2 * j) cotMulXSeries * (hb / 2) ^ (2 * j) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr fun heq ↦ by omega
    rw [hsum0, coeff_cotMulXSeries_odd, mul_zero]

/-- Explicit $\mathcal{O}(\hbar^2)$ Fourier truncation `freqDPoly hb 1` (`eq (216–217)` under
$\partial_t \mapsto -i\omega$). -/
theorem freqDPoly_one (hb : ℂ) :
    freqDPoly hb 1 = 1 + Polynomial.C (hb ^ 2 / 12) * Polynomial.X ^ 2 := by
  rw [freqDPoly, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.mul_zero, pow_zero, coeff_cotMulXSeries_zero, mul_one, map_one,
    pow_one, coeff_cotMulXSeries_two]
  congr 1
  congr 1
  ring

/-- Explicit $\mathcal{O}(\hbar^4)$ Fourier truncation `freqDPoly hb 2` (`eq (216–217)` under
$\partial_t \mapsto -i\omega$). -/
theorem freqDPoly_two (hb : ℂ) :
    freqDPoly hb 2 =
      1 + Polynomial.C (hb ^ 2 / 12) * Polynomial.X ^ 2 -
        Polynomial.C (hb ^ 4 / 720) * Polynomial.X ^ 4 := by
  rw [freqDPoly, Finset.sum_range_succ]
  have h1 :
      ∑ j ∈ Finset.range (1 + 1),
          Polynomial.C ((-1 : ℂ) ^ j * PowerSeries.coeff (2 * j) cotMulXSeries *
            (hb / 2) ^ (2 * j)) * Polynomial.X ^ (2 * j) =
        freqDPoly hb 1 := rfl
  rw [h1, freqDPoly_one]
  simp only [show (2 : ℕ) * 2 = 4 by rfl, coeff_cotMulXSeries_four]
  have h4 : (-1 : ℂ) ^ 2 * -(1 / 45 : ℂ) * (hb / 2) ^ 4 = -(hb ^ 4 / 720) := by ring
  rw [h4, map_neg, neg_mul, sub_eq_add_neg]

/-- On `‖hb * ω‖ < 2π`, the Fourier-space polynomial truncations `(freqDPoly hb M).eval ω`
converge to `freqD hb ω = (hb * ω / 2) * coth (hb * ω / 2)`. -/
theorem tendsto_freqDPoly_eval {hb ω : ℂ} (h : ‖hb * ω‖ < 2 * Real.pi) :
    Tendsto (fun M : ℕ ↦ (freqDPoly hb M).eval ω) atTop (𝓝 (freqD hb ω)) := by
  have h2 : ‖(2 * hb) * ω‖ < 4 * Real.pi := by
    rw [mul_assoc, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hsum := (summable_smallK_coth_resummation_eq h2).hasSum.tendsto_sum_nat
  have hlim :
      Tendsto (fun M : ℕ ↦
        (1 : ℂ) - (2 : ℂ) * ∑ n ∈ Finset.range M,
          riemannZeta (2 * (n + 1)) * (2 * hb / (8 * Real.pi)) ^ (2 * (n + 1)) *
            (-2 * Complex.I * ω) ^ (2 * (n + 1)))
        atTop (𝓝 (freqD hb ω)) := by
    have ht :
        Tendsto (fun M : ℕ ↦
          (1 : ℂ) - (2 : ℂ) * ∑ n ∈ Finset.range M,
            riemannZeta (2 * (n + 1)) * (2 * hb / (8 * Real.pi)) ^ (2 * (n + 1)) *
              (-2 * Complex.I * ω) ^ (2 * (n + 1)))
          atTop
          (𝓝 ((1 : ℂ) - (2 : ℂ) * ∑' n : ℕ,
            riemannZeta (2 * (n + 1)) * (2 * hb / (8 * Real.pi)) ^ (2 * (n + 1)) *
              (-2 * Complex.I * ω) ^ (2 * (n + 1)))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hsum)
    refine ht.trans (le_of_eq (congrArg 𝓝 ?_))
    rw [smallK_coth_resummation_eq h2, freqD_def,
      show (2 * hb) * ω / 4 = hb * ω / 2 by ring]
  refine hlim.congr' (Eventually.of_forall fun M ↦ ?_)
  dsimp only
  rw [freqDPoly, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  simp only [Nat.mul_zero, pow_zero, coeff_cotMulXSeries_zero, mul_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [sub_eq_add_neg, add_comm (1 : ℂ), Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_cotMulXSeries_two_mul (Nat.succ_ne_zero n)]
  have hpowI : (-2 * Complex.I * ω) ^ (2 * (n + 1)) =
      (-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ (2 * (n + 1)) * ω ^ (2 * (n + 1)) := by
    rw [show (-2 * Complex.I * ω : ℂ) = (-2 : ℂ) * Complex.I * ω by ring, mul_pow, mul_pow,
      pow_mul Complex.I 2 (n + 1), Complex.I_sq]
    have h2n : (-2 : ℂ) ^ (2 * (n + 1)) = (2 : ℂ) ^ (2 * (n + 1)) := by
      rw [pow_mul (-2 : ℂ) 2 (n + 1), pow_mul (2 : ℂ) 2 (n + 1)]
      norm_num
    rw [h2n]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hpowI, div_pow, mul_pow, div_pow, mul_pow]
  have h8pow : (8 : ℂ) ^ (2 * (n + 1)) = (2 : ℂ) ^ (2 * (n + 1)) *
      ((2 : ℂ) ^ (2 * (n + 1)) * (2 : ℂ) ^ (2 * (n + 1))) := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [h8pow, show ((n : ℂ) + 1) = ((n.succ : ℕ) : ℂ) by push_cast; rfl,
    show 2 * (n + 1) = 2 * n.succ by rfl]
  field_simp [hpi]

private lemma natDegree_C_mul_X_add_C_le (a b : ℂ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))

private lemma natDegree_C_sub_C_mul_X_le (a b : ℂ) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

private lemma natDegree_comp_C_sub_X_le (P : Polynomial ℂ) (c : ℂ) :
    (P.comp (Polynomial.C c - Polynomial.X)).natDegree ≤ P.natDegree := by
  have h1 : (Polynomial.C c - Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact (Polynomial.natDegree_comp_le (p := P) (q := Polynomial.C c - Polynomial.X)).trans
    (by simpa using Nat.mul_le_mul_left P.natDegree h1)

private lemma ae_ne_zero : ∀ᵐ x : ℝ, (x : ℂ) ≠ 0 := by
  refine ae_iff.mpr ?_
  have hs : {x : ℝ | ¬ (x : ℂ) ≠ 0} = ({0} : Set ℝ) := by ext x; simp
  rw [hs, measure_singleton]

private lemma ae_ne_two (ω : ℝ) : ∀ᵐ x : ℝ, (x : ℂ) ≠ 0 ∧ (x : ℂ) ≠ (ω : ℂ) := by
  refine ae_iff.mpr ?_
  have hs : {x : ℝ | ¬((x : ℂ) ≠ 0 ∧ (x : ℂ) ≠ (ω : ℂ))} = ({0, ω} : Set ℝ) := by
    ext x; simp [Complex.ofReal_inj]; tauto
  rw [hs]
  exact Set.Finite.measure_zero (by simp) volume

private lemma re_D_norm_sq_pos {d : ℕ} {D : ℝ} (hD : 0 < D)
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    0 < ((D : ℂ) * (‖k‖ ^ 2 : ℂ)).re := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hD (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk))

private lemma diffusiveDenom_comp_ne {d : ℕ} (D : ℝ) {p : FourMomentum d} (hω : p.1 ≠ 0) :
    diffusiveDenom (D : ℂ) p ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  rw [diffusiveDenom_def, ← Complex.ofReal_pow] at him
  simp only [Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub] at him
  exact hω (neg_eq_zero.mp him)

private lemma diffusiveSymDenom_comp_ne {d : ℕ} (D : ℝ) {p : FourMomentum d} (hω : p.1 ≠ 0) :
    diffusiveSymDenom (D : ℂ) p ≠ 0 := by
  rw [diffusiveSymDenom_def]
  have hpos : 0 < (D * ‖p.2‖ ^ 2) ^ 2 + p.1 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hω)
  rw [show ((D : ℂ) * (‖p.2‖ ^ 2 : ℂ)) ^ 2 + (p.1 : ℂ) ^ 2 =
      (((D * ‖p.2‖ ^ 2) ^ 2 + p.1 ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma sinh_hb_ne_zero (ħ β ω : ℝ) :
    (ħ : ℂ) * (β : ℂ) * (ω : ℂ) ≠ 0 →
      Complex.sinh ((ħ : ℂ) * (β : ℂ) * (ω : ℂ) / 2) ≠ 0 := by
  intro hne
  have hneR : ħ * β * ω / 2 ≠ 0 := fun h0 ↦ by
    have h1 : ħ * β * ω = 0 := by linarith
    have hc := congrArg ((↑) : ℝ → ℂ) h1
    push_cast at hc
    exact hne hc
  rw [show (ħ : ℂ) * (β : ℂ) * (ω : ℂ) / 2 = ((ħ * β * ω / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
  exact Real.sinh_ne_zero.mpr hneR

private lemma deltaGGL_real_ne_zero {d : ℕ} (D Λ : ℝ) (hD : 0 < D) (_hΛ : 0 < Λ) (N : ℕ)
    (k : EuclideanSpace ℝ (Fin d)) (hk : k ≠ 0) (ω' : ℝ) :
    deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k) ≠ 0 := by
  have ha := re_D_norm_sq_pos hD hk
  have h1 : (D : ℂ) * (‖k‖ ^ 2 : ℂ) - Complex.I * (ω' : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul] at hre
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, Complex.zero_re] at hre
    linarith [hD, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk),
      show (D * ‖k‖ ^ 2 : ℝ) = ((D : ℂ) * (‖k‖ ^ 2 : ℂ)).re by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]]
  have h2 : (1 : ℂ) - Complex.I * (ω' : ℂ) / (Λ : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [show (1 : ℂ) - Complex.I * (ω' : ℂ) / (Λ : ℂ) =
        ((1 : ℝ) : ℂ) - ((ω' / Λ : ℝ) : ℂ) * Complex.I by push_cast; ring] at hre
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, Complex.zero_re] at hre
    norm_num at hre
  rw [deltaGGL_def, diffusiveDenom_def]
  exact mul_ne_zero h1 (pow_ne_zero N h2)

private lemma deltaGGL_neg_sub_eq {d : ℕ} (D Λ : ℂ) (N : ℕ)
    (p : FourMomentum d) (ω' : ℝ) (k₁ : EuclideanSpace ℝ (Fin d)) :
    deltaGGL D Λ N (-(p - (ω', k₁))) =
      ((D * (‖p.2 - k₁‖ ^ 2 : ℂ) - Complex.I * ((ω' : ℂ) - (p.1 : ℂ))) *
        (1 - Complex.I * ((ω' : ℂ) - (p.1 : ℂ)) / Λ) ^ N) := by
  have hneg : ‖(-(p - (ω', k₁))).2‖ = ‖p.2 - k₁‖ := by simp [norm_sub_rev]
  rw [deltaGGL_def, diffusiveDenom_def, hneg]
  simp only [Prod.fst_neg, Prod.fst_sub, Complex.ofReal_neg, Complex.ofReal_sub]
  congr 2 <;> ring

/-! ### 2. GGL Vanishing of Purely Retarded/Advanced & Non-Unitary Loops (`main.tex:1612–1678`) -/

/-- GGL vanishing of `corr4-rr` (`eq (1652–1657)`) for any polynomial truncation `P` of
$\mathfrak{D}(\omega')$ with $\deg P + 1 \le N$. -/
theorem corr4RRGGLPoly_integral_zero {d : ℕ} {χ₀ σ₀ χ₂ σ₂ β D Λ : ℝ}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (_hβ : β ≠ 0) (hD : 0 < D) (hΛ : 0 < Λ) {N : ℕ}
    (p : FourMomentum d) (_hΔ : diffusiveDenom (D : ℂ) p ≠ 0)
    (k' : EuclideanSpace ℝ (Fin d)) (hk' : k' ≠ 0)
    (P : Polynomial ℂ) (hN : P.natDegree + 1 ≤ N) :
    ∫ ω' : ℝ,
      ((‖p.2‖ ^ 2 : ℂ) / (2 * (β : ℂ) * (χ₀ : ℂ) * diffusiveDenom (D : ℂ) p ^ 2)) *
        ((D : ℂ) ^ 2 * (‖p.2‖ ^ 2 : ℂ) * (χ₂ : ℂ) -
          Complex.I * (p.1 : ℂ) * (σ₂ : ℂ)) *
        (P.eval (ω' : ℂ) * (2 * (‖k'‖ ^ 2 : ℂ) * (D : ℂ)) *
          (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N (ω', k') / ((‖k'‖ ^ 2 : ℂ) * (σ₀ : ℂ)))) = 0 := by
  rw [integral_const_mul, ggl_corr4_rr_poly_integral_zero hσ hχ₀ hD hΛ hk' P hN, mul_zero]

/-- Exact GGL vanishing of `corr4-rr` (`eq (1652–1657)`) when $\mathfrak{D}(\omega')$ is replaced
by any polynomial truncation `P` of degree $\deg P + 1 \le N$. -/
theorem corr4RRGGL_poly_drop_zero {d : ℕ} {χ₀ σ₀ χ₂ σ₂ β ħ D Λ : ℝ}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) (hD : 0 < D) (hΛ : 0 < Λ) {N : ℕ}
    {p : FourMomentum d} (hω : p.1 ≠ 0) (k' : EuclideanSpace ℝ (Fin d)) (hk' : k' ≠ 0)
    (P : Polynomial ℂ) (hN : P.natDegree + 1 ≤ N) :
    ∫ ω' : ℝ,
      corr4RRGGLIntegrand χ₀ σ₀ χ₂ σ₂ β ħ D Λ N p (ω', k') -
        ((‖p.2‖ ^ 2 : ℂ) / (2 * (β : ℂ) * (χ₀ : ℂ) * diffusiveDenom (D : ℂ) p ^ 2)) *
          ((D : ℂ) ^ 2 * (‖p.2‖ ^ 2 : ℂ) * (χ₂ : ℂ) -
            Complex.I * (p.1 : ℂ) * (σ₂ : ℂ)) *
          ((freqD ((ħ * β : ℝ) : ℂ) (ω' : ℂ) - P.eval (ω' : ℂ)) *
            (2 * (‖k'‖ ^ 2 : ℂ) * (D : ℂ)) *
            (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N (ω', k') / ((‖k'‖ ^ 2 : ℂ) * (σ₀ : ℂ)))) =
      0 := by
  have hae : (fun ω' : ℝ ↦
      corr4RRGGLIntegrand χ₀ σ₀ χ₂ σ₂ β ħ D Λ N p (ω', k') -
        ((‖p.2‖ ^ 2 : ℂ) / (2 * (β : ℂ) * (χ₀ : ℂ) * diffusiveDenom (D : ℂ) p ^ 2)) *
          ((D : ℂ) ^ 2 * (‖p.2‖ ^ 2 : ℂ) * (χ₂ : ℂ) -
            Complex.I * (p.1 : ℂ) * (σ₂ : ℂ)) *
          ((freqD ((ħ * β : ℝ) : ℂ) (ω' : ℂ) - P.eval (ω' : ℂ)) *
            (2 * (‖k'‖ ^ 2 : ℂ) * (D : ℂ)) *
            (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N (ω', k') / ((‖k'‖ ^ 2 : ℂ) * (σ₀ : ℂ)))))
      =ᵐ[volume]
      fun ω' : ℝ ↦
        ((‖p.2‖ ^ 2 : ℂ) / (2 * (β : ℂ) * (χ₀ : ℂ) * diffusiveDenom (D : ℂ) p ^ 2)) *
          ((D : ℂ) ^ 2 * (‖p.2‖ ^ 2 : ℂ) * (χ₂ : ℂ) -
            Complex.I * (p.1 : ℂ) * (σ₂ : ℂ)) *
          (P.eval (ω' : ℂ) * (2 * (‖k'‖ ^ 2 : ℂ) * (D : ℂ)) *
            (kSqSigmaOverDeltaSymGGL χ₀ σ₀ D Λ N (ω', k') / ((‖k'‖ ^ 2 : ℂ) * (σ₀ : ℂ)))) := by
    filter_upwards [ae_ne_zero] with ω' hω'
    have hω'R : ω' ≠ 0 := fun h ↦ hω' (by simp [h])
    rw [corr4RRGGLIntegrand_eq hσ hχ₀ hβ hD hΛ.ne' N hω k' hk' ω' hω'R]
    ring
  rw [integral_congr_ae hae,
    corr4RRGGLPoly_integral_zero hσ hχ₀ hβ hD hΛ p (diffusiveDenom_comp_ne D hω) k' hk' P hN]

/-- Exact GGL vanishing of the $1/\Delta_{\mathrm{GGL}}(-p'')$ piece of `corr3x3-rarr`
(`main.tex:1570–1585, 1632`) under any polynomial truncation `P` with $\deg P + 1 \le 2N$. -/
theorem corr3x3RarrGGLDropHalfPoly_integral_zero {d : ℕ} {χ₀ χ₁ σ₁ β D Λ : ℝ}
    (_hχ₀ : χ₀ ≠ 0) (_hβ : β ≠ 0) (hD : 0 < D) (hΛ : 0 < Λ) {N : ℕ}
    (p : FourMomentum d) (_hΔ : diffusiveDenom (D : ℂ) p ≠ 0)
    (k₁ : EuclideanSpace ℝ (Fin d)) (hk₁ : k₁ ≠ 0)
    (hk₂ : p.2 - k₁ ≠ 0) (P : Polynomial ℂ) (hN : P.natDegree + 1 ≤ 2 * N) :
    ∫ ω' : ℝ,
      (-((‖p.2‖ ^ 2 : ℂ) * ((χ₁ : ℂ) * (D : ℂ) - (σ₁ : ℂ)) /
        (2 * (β : ℂ) * (χ₀ : ℂ) ^ 2 * diffusiveDenom (D : ℂ) p ^ 2))) *
      ((Complex.I * (p.1 : ℂ) * kDot p (ω', k₁) * (σ₁ : ℂ) -
        (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
          (Complex.I * (χ₁ : ℂ) * (ω' : ℂ) + (σ₁ : ℂ) * kDot (ω', k₁) (p - (ω', k₁)))) *
        (P.eval ((p.1 : ℂ) - (ω' : ℂ)) /
          (deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) * deltaGGL (D : ℂ) (Λ : ℂ) N (-(p - (ω', k₁)))))) =
      0 := by
  let a₁ : ℂ := (D : ℂ) * (‖k₁‖ ^ 2 : ℂ)
  let a₂ : ℂ := (D : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ)
  have ha₁ : 0 < a₁.re := re_D_norm_sq_pos hD hk₁
  have ha₂ : 0 < a₂.re := re_D_norm_sq_pos hD hk₂
  let C₀ : ℂ := -((‖p.2‖ ^ 2 : ℂ) * ((χ₁ : ℂ) * (D : ℂ) - (σ₁ : ℂ)) /
    (2 * (β : ℂ) * (χ₀ : ℂ) ^ 2 * diffusiveDenom (D : ℂ) p ^ 2))
  let cLin : ℂ := -(D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * Complex.I * (χ₁ : ℂ)
  let cConst : ℂ := Complex.I * (p.1 : ℂ) * (inner ℝ p.2 k₁ : ℂ) * (σ₁ : ℂ) -
    (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * (σ₁ : ℂ) * (inner ℝ k₁ (p.2 - k₁) : ℂ)
  let Q : Polynomial ℂ :=
    (Polynomial.C cLin * Polynomial.X + Polynomial.C cConst) *
      P.comp (Polynomial.C (p.1 : ℂ) - Polynomial.X)
  have hQdeg : Q.natDegree ≤ 2 * N :=
    ((Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (natDegree_C_mul_X_add_C_le cLin cConst)
        (natDegree_comp_C_sub_X_le P (p.1 : ℂ)))).trans (by omega)
  have hcongr (ω' : ℝ) :
      C₀ * ((Complex.I * (p.1 : ℂ) * kDot p (ω', k₁) * (σ₁ : ℂ) -
        (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
          (Complex.I * (χ₁ : ℂ) * (ω' : ℂ) + (σ₁ : ℂ) * kDot (ω', k₁) (p - (ω', k₁)))) *
        (P.eval ((p.1 : ℂ) - (ω' : ℂ)) /
          (deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) * deltaGGL (D : ℂ) (Λ : ℂ) N (-(p - (ω', k₁)))))) =
      C₀ * (Q.eval (ω' : ℂ) /
        (((a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N) *
          ((a₂ - Complex.I * ((ω' : ℂ) - (p.1 : ℂ))) *
            (1 - Complex.I * ((ω' : ℂ) - (p.1 : ℂ)) / (Λ : ℂ)) ^ N))) := by
    have hd1 : deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) =
        (a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N := rfl
    rw [hd1, deltaGGL_neg_sub_eq]
    dsimp only [Q, C₀, cLin, cConst]
    simp only [kDot_def, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_sub, Prod.snd_sub]
    ring
  rw [integral_congr_ae (ae_of_all _ hcongr), integral_const_mul,
    ggl_retarded_two_pole_integral_zero ha₁ ha₂ hΛ p.1 Q hQdeg, mul_zero]

/-- GGL vanishing of `corr3x3-rara` (`main.tex:1611–1616`) under any polynomial truncation `P` of
$\mathfrak{D}$ with $\deg P + 1 \le 2N$. -/
theorem corr3x3RaraGGLPoly_integral_zero {d : ℕ} {χ₀ χ₁ σ₁ β D Λ : ℝ}
    (_hχ₀ : χ₀ ≠ 0) (_hβ : β ≠ 0) (hD : 0 < D) (hΛ : 0 < Λ) {N : ℕ}
    (p : FourMomentum d) (hΔ : diffusiveDenom (D : ℂ) p ≠ 0)
    (k₁ : EuclideanSpace ℝ (Fin d)) (hk₁ : k₁ ≠ 0)
    (hk₂ : p.2 - k₁ ≠ 0) (P : Polynomial ℂ) (hN : P.natDegree + 1 ≤ 2 * N) :
    ∫ ω' : ℝ,
      (-(((σ₁ : ℂ) / ((β : ℂ) * (χ₀ : ℂ) ^ 2 * diffusiveDenom (D : ℂ) p ^ 2)) *
          ((ω' : ℂ) * kDot p (p - (ω', k₁)) *
              (P.eval (p.1 : ℂ) + P.eval ((p.1 : ℂ) - (ω' : ℂ))) +
            (((p.1 : ℂ) - (ω' : ℂ)) * kDot p (ω', k₁) +
                Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
                  kDot (p - (ω', k₁)) (ω', k₁)) *
              (P.eval (p.1 : ℂ) - P.eval ((p.1 : ℂ) - (ω' : ℂ)))) *
          (Complex.I * (p.1 : ℂ) * kDot p (ω', k₁) * (σ₁ : ℂ) -
            (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
              (Complex.I * (χ₁ : ℂ) * (ω' : ℂ) + (σ₁ : ℂ) * kDot (ω', k₁) (p - (ω', k₁)))))) /
        ((ω' : ℂ) *
          (deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) * deltaGGL (D : ℂ) (Λ : ℂ) N (-(p - (ω', k₁))))) =
      0 := by
  let a₁ : ℂ := (D : ℂ) * (‖k₁‖ ^ 2 : ℂ)
  let a₂ : ℂ := (D : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ)
  have ha₁ : 0 < a₁.re := re_D_norm_sq_pos hD hk₁
  have ha₂ : 0 < a₂.re := re_D_norm_sq_pos hD hk₂
  let R₀ : Polynomial ℂ := P.comp (Polynomial.C (p.1 : ℂ) - Polynomial.X)
  let Q₁ : Polynomial ℂ :=
    Polynomial.C (kDot p (p - (0, k₁))) * (Polynomial.C (P.eval (p.1 : ℂ)) + R₀) -
      (Polynomial.C (kDot p (0, k₁)) * (Polynomial.C (p.1 : ℂ) - Polynomial.X) +
        Polynomial.C (Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
          kDot (p - (0, k₁)) (0, k₁))) * polyDivX R₀
  let Q₂ : Polynomial ℂ :=
    Polynomial.C (Complex.I * (p.1 : ℂ) * kDot p (0, k₁) * (σ₁ : ℂ) -
        (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * (σ₁ : ℂ) * kDot (0, k₁) (p - (0, k₁))) -
      Polynomial.C ((D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * Complex.I * (χ₁ : ℂ)) * Polynomial.X
  let C₀ : ℂ := -((σ₁ : ℂ) / ((β : ℂ) * (χ₀ : ℂ) ^ 2 * diffusiveDenom (D : ℂ) p ^ 2))
  let Q : Polynomial ℂ := Q₁ * Q₂
  have hR₀deg : R₀.natDegree ≤ P.natDegree := natDegree_comp_C_sub_X_le P (p.1 : ℂ)
  have hQ₁deg : Q₁.natDegree ≤ P.natDegree := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hR₀deg))
    · have ha : (Polynomial.C (kDot p (0, k₁)) * (Polynomial.C (p.1 : ℂ) - Polynomial.X) +
          Polynomial.C (Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
            kDot (p - (0, k₁)) (0, k₁)) : Polynomial ℂ).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
            (by simpa using natDegree_C_sub_C_mul_X_le (p.1 : ℂ) 1))
            (by rw [Polynomial.natDegree_C]; exact zero_le_one))
      have hb := (polyDivX_natDegree_le R₀).trans (Nat.sub_le_sub_right hR₀deg 1)
      rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
      · have hr0 : R₀.natDegree = 0 := Nat.eq_zero_of_le_zero (hR₀deg.trans h0.le)
        have hdiv0 : polyDivX R₀ = 0 := by simp [polyDivX, hr0]
        simp [hdiv0]
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hQ₂deg : Q₂.natDegree ≤ 1 :=
    natDegree_C_sub_C_mul_X_le _ ((D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * Complex.I * (χ₁ : ℂ))
  have hQdeg : Q.natDegree ≤ 2 * N :=
    ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add hQ₁deg hQ₂deg)).trans hN
  have hk_indep (ω' : ℝ) :
      kDot p (p - (ω', k₁)) = kDot p (p - (0, k₁)) ∧
      kDot p (ω', k₁) = kDot p (0, k₁) ∧
      kDot (p - (ω', k₁)) (ω', k₁) = kDot (p - (0, k₁)) (0, k₁) ∧
      kDot (ω', k₁) (p - (ω', k₁)) = kDot (0, k₁) (p - (0, k₁)) := by
    simp [kDot_def]
  have hae : (fun ω' : ℝ ↦
      (-(((σ₁ : ℂ) / ((β : ℂ) * (χ₀ : ℂ) ^ 2 * diffusiveDenom (D : ℂ) p ^ 2)) *
          ((ω' : ℂ) * kDot p (p - (ω', k₁)) *
              (P.eval (p.1 : ℂ) + P.eval ((p.1 : ℂ) - (ω' : ℂ))) +
            (((p.1 : ℂ) - (ω' : ℂ)) * kDot p (ω', k₁) +
                Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
                  kDot (p - (ω', k₁)) (ω', k₁)) *
              (P.eval (p.1 : ℂ) - P.eval ((p.1 : ℂ) - (ω' : ℂ)))) *
          (Complex.I * (p.1 : ℂ) * kDot p (ω', k₁) * (σ₁ : ℂ) -
            (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
              (Complex.I * (χ₁ : ℂ) * (ω' : ℂ) + (σ₁ : ℂ) * kDot (ω', k₁) (p - (ω', k₁)))))) /
        ((ω' : ℂ) *
          (deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) * deltaGGL (D : ℂ) (Λ : ℂ) N (-(p - (ω', k₁))))))
      =ᵐ[volume]
      fun ω' : ℝ ↦ C₀ * (Q.eval (ω' : ℂ) /
        (((a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N) *
          ((a₂ - Complex.I * ((ω' : ℂ) - (p.1 : ℂ))) *
            (1 - Complex.I * ((ω' : ℂ) - (p.1 : ℂ)) / (Λ : ℂ)) ^ N))) := by
    filter_upwards [ae_ne_zero] with ω' hω'
    have hdiv : P.eval (p.1 : ℂ) - P.eval ((p.1 : ℂ) - (ω' : ℂ)) =
        -(ω' : ℂ) * (polyDivX R₀).eval (ω' : ℂ) := by
      have h0 : R₀.eval 0 = P.eval (p.1 : ℂ) := by simp [R₀]
      have hz : R₀.eval (ω' : ℂ) = P.eval ((p.1 : ℂ) - (ω' : ℂ)) := by simp [R₀]
      have hmul := polyDivX_mul_sub R₀ (ω' : ℂ)
      rw [← h0, ← hz, ← neg_sub (R₀.eval (ω' : ℂ)) (R₀.eval 0), ← hmul]
      ring
    have hd1 : deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) =
        (a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N := rfl
    have hne1 : (a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N ≠ 0 := by
      rw [← hd1]; exact deltaGGL_real_ne_zero D Λ hD hΛ N k₁ hk₁ ω'
    have hne2 : (a₂ - Complex.I * ((ω' : ℂ) - (p.1 : ℂ))) *
        (1 - Complex.I * ((ω' : ℂ) - (p.1 : ℂ)) / (Λ : ℂ)) ^ N ≠ 0 := by
      rw [← deltaGGL_neg_sub_eq, show -(p - (ω', k₁)) = (ω' - p.1, -(p.2 - k₁)) by ext <;> simp]
      exact deltaGGL_real_ne_zero D Λ hD hΛ N (-(p.2 - k₁)) (neg_ne_zero.mpr hk₂) (ω' - p.1)
    rcases hk_indep ω' with ⟨hkA, hkB, hkC, hkD⟩
    rw [hd1, deltaGGL_neg_sub_eq, hkA, hkB, hkC, hkD, hdiv]
    dsimp only [Q, Q₁, Q₂, C₀, R₀]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
    field_simp [hω', hne1, hne2]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    ggl_retarded_two_pole_integral_zero ha₁ ha₂ hΛ p.1 Q hQdeg, mul_zero]

/-- Unconditional GGL vanishing of `corr3x3-rara-nonunitary` (`main.tex:1620–1625`) for ALL
$\hbar$ and ALL GGL exponents $1 \le N$. -/
theorem corr3x3RaraNonunitaryGGL_integral_zero {d : ℕ} {χ₀ σ₀ χ₁ σ₁ β ħ D Λ : ℝ}
    (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) (hD : 0 < D) (hΛ : 0 < Λ) {N : ℕ} (hN : 1 ≤ N)
    {p : FourMomentum d} (hω : p.1 ≠ 0) (k₁ : EuclideanSpace ℝ (Fin d)) (hk₁ : k₁ ≠ 0)
    (hk₂ : p.2 - k₁ ≠ 0) :
    ∫ ω' : ℝ, corr3x3RaraNonunitaryGGLIntegrand (χ₀ : ℂ) (σ₀ : ℂ) (χ₁ : ℂ) (σ₁ : ℂ)
        (β : ℂ) (ħ : ℂ) (D : ℂ) (Λ : ℂ) N p (ω', k₁) (p - (ω', k₁)) = 0 := by
  let a₁ : ℂ := (D : ℂ) * (‖k₁‖ ^ 2 : ℂ)
  let a₂ : ℂ := (D : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ)
  have ha₁ : 0 < a₁.re := re_D_norm_sq_pos hD hk₁
  have ha₂ : 0 < a₂.re := re_D_norm_sq_pos hD hk₂
  have hχ₀C : (χ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ₀
  have hωC : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hΔ : diffusiveDenom (D : ℂ) p ≠ 0 := diffusiveDenom_comp_ne D hω
  let C₀ : ℂ := sourceVEar (χ₀ : ℂ) (p.1 : ℂ) *
    propRR (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ) (((ħ * β : ℝ) : ℂ)) (D : ℂ) p *
    (Complex.I / ((χ₀ : ℂ) ^ 2 * diffusiveDenom (D : ℂ) p)) * (p.1 : ℂ)
  let Q₁ : Polynomial ℂ :=
    Polynomial.C ((χ₁ : ℂ) * Complex.I * (p.1 : ℂ) + (σ₁ : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ)) -
      Polynomial.C ((χ₁ : ℂ) * Complex.I) * Polynomial.X
  let Q₂ : Polynomial ℂ :=
    Polynomial.C (Complex.I * (p.1 : ℂ) * kDot p (0, k₁) * (σ₁ : ℂ) -
        (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * (σ₁ : ℂ) * kDot (0, k₁) (p - (0, k₁))) -
      Polynomial.C ((D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * Complex.I * (χ₁ : ℂ)) * Polynomial.X
  let Q : Polynomial ℂ := Q₁ * Q₂
  have hQdeg : Q.natDegree ≤ 2 * N := by
    have h1 := natDegree_C_sub_C_mul_X_le
      ((χ₁ : ℂ) * Complex.I * (p.1 : ℂ) + (σ₁ : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ))
      ((χ₁ : ℂ) * Complex.I)
    have h2 := natDegree_C_sub_C_mul_X_le
      (Complex.I * (p.1 : ℂ) * kDot p (0, k₁) * (σ₁ : ℂ) -
        (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * (σ₁ : ℂ) * kDot (0, k₁) (p - (0, k₁)))
      ((D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * Complex.I * (χ₁ : ℂ))
    exact ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)).trans (by omega)
  have hae : (fun ω' : ℝ ↦ corr3x3RaraNonunitaryGGLIntegrand (χ₀ : ℂ) (σ₀ : ℂ) (χ₁ : ℂ) (σ₁ : ℂ)
      (β : ℂ) (ħ : ℂ) (D : ℂ) (Λ : ℂ) N p (ω', k₁) (p - (ω', k₁))) =ᵐ[volume]
      fun ω' : ℝ ↦ C₀ * (Q.eval (ω' : ℂ) /
        (((a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N) *
          ((a₂ - Complex.I * ((ω' : ℂ) - (p.1 : ℂ))) *
            (1 - Complex.I * ((ω' : ℂ) - (p.1 : ℂ)) / (Λ : ℂ)) ^ N))) := by
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    have hΔS : diffusiveSymDenom (D : ℂ) p ≠ 0 := diffusiveSymDenom_comp_ne D hω
    have hsh : (ħ : ℂ) * (β : ℂ) * (p.1 : ℂ) ≠ 0 →
        Complex.sinh ((ħ : ℂ) * (β : ℂ) * (p.1 : ℂ) / 2) ≠ 0 :=
      sinh_hb_ne_zero ħ β p.1
    filter_upwards [ae_ne_two p.1] with ω' ⟨hω', hω'w⟩
    have hω'' : ((p - (ω', k₁)).1 : ℂ) ≠ 0 := by
      simp only [Prod.fst_sub, Complex.ofReal_sub, sub_ne_zero]; exact Ne.symm hω'w
    have hGGL₁ : deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) ≠ 0 :=
      deltaGGL_real_ne_zero D Λ hD hΛ N k₁ hk₁ ω'
    have hGGL₂ : deltaGGL (D : ℂ) (Λ : ℂ) N (-(p - (ω', k₁))) ≠ 0 := by
      rw [show -(p - (ω', k₁)) = (ω' - p.1, -(p.2 - k₁)) by ext <;> simp]
      exact deltaGGL_real_ne_zero D Λ hD hΛ N (-(p.2 - k₁)) (neg_ne_zero.mpr hk₂) (ω' - p.1)
    rw [corr3x3RaraNonunitaryGGLIntegrand_eq N hχ₀C hωC hω' hω'' hΔ hβC hΔS
      (Complex.ofReal_ne_zero.mpr hΛ.ne') hGGL₁ hGGL₂ hsh]
    have hd1 : deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) =
        (a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N := rfl
    rw [hd1, deltaGGL_neg_sub_eq]
    dsimp only [C₀, Q, Q₁, Q₂]
    simp only [Complex.ofReal_mul, Prod.fst_sub, Prod.snd_sub, Complex.ofReal_sub, kDot_def,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    ggl_retarded_two_pole_integral_zero ha₁ ha₂ hΛ p.1 Q hQdeg, mul_zero]

/-- GGL vanishing of `corr4-ra` (`main.tex:1661–1667`) under any polynomial truncation `P` of
$\mathfrak{D}$ with $\deg P + 1 \le N$. -/
theorem corr4RaGGLPoly_integral_zero {d : ℕ} {χ₀ σ₂ β D Λ : ℝ}
    (_hχ₀ : χ₀ ≠ 0) (_hβ : β ≠ 0) (hD : 0 < D) (hΛ : 0 < Λ) {N : ℕ}
    (p : FourMomentum d) (_hω : p.1 ≠ 0) (_hΔ : diffusiveDenom (D : ℂ) p ≠ 0)
    (k₁ : EuclideanSpace ℝ (Fin d)) (hk₁ : k₁ ≠ 0)
    (P : Polynomial ℂ) (hN : P.natDegree + 1 ≤ N) :
    ∫ ω' : ℝ,
      (leftExtTail (χ₀ : ℂ) (D : ℂ) p *
          ((σ₂ : ℂ) / ((β : ℂ) * (χ₀ : ℂ) * diffusiveDenom (D : ℂ) p))) *
        ((-Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * kDot p (ω', k₁)) * (ω' : ℂ) *
            (P.eval (p.1 : ℂ) + P.eval (ω' : ℂ)) +
          (-Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * kDot p (ω', k₁)) * (ω' : ℂ) *
            (P.eval (p.1 : ℂ) - P.eval ((p.1 : ℂ) - (ω' : ℂ))) +
          (ω' : ℂ) ^ 2 * (‖p.2‖ ^ 2 : ℂ) * (P.eval (p.1 : ℂ) - P.eval 0) +
          (p.1 : ℂ) * (ω' : ℂ) * kDot p (ω', k₁) *
            (P.eval (ω' : ℂ) - P.eval ((p.1 : ℂ) - (ω' : ℂ))) -
          (Complex.I * (p.1 : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * (‖k₁‖ ^ 2 : ℂ)) *
            (P.eval (ω' : ℂ) - P.eval 0)) /
        ((ω' : ℂ) * deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁)) = 0 := by
  let a₁ : ℂ := (D : ℂ) * (‖k₁‖ ^ 2 : ℂ)
  have ha₁ : 0 < a₁.re := re_D_norm_sq_pos hD hk₁
  let C₀ : ℂ := leftExtTail (χ₀ : ℂ) (D : ℂ) p *
    ((σ₂ : ℂ) / ((β : ℂ) * (χ₀ : ℂ) * diffusiveDenom (D : ℂ) p))
  let R₀ : Polynomial ℂ := P.comp (Polynomial.C (p.1 : ℂ) - Polynomial.X)
  let Q : Polynomial ℂ :=
    Polynomial.C (-Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * kDot p (0, k₁)) *
        (Polynomial.C (P.eval (p.1 : ℂ)) + P) +
      Polynomial.C (-Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * kDot p (0, k₁)) *
        (Polynomial.C (P.eval (p.1 : ℂ)) - R₀) +
      Polynomial.C ((‖p.2‖ ^ 2 : ℂ) * (P.eval (p.1 : ℂ) - P.eval 0)) * Polynomial.X +
      Polynomial.C ((p.1 : ℂ) * kDot p (0, k₁)) * (P - R₀) -
      Polynomial.C (Complex.I * (p.1 : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * (‖k₁‖ ^ 2 : ℂ)) *
        polyDivX P
  have hR₀deg : R₀.natDegree ≤ P.natDegree := natDegree_comp_C_sub_X_le P (p.1 : ℂ)
  have hQdeg : Q.natDegree ≤ P.natDegree := by
    have ht1 : (Polynomial.C (-Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * kDot p (0, k₁)) *
        (Polynomial.C (P.eval (p.1 : ℂ)) + P)).natDegree ≤ P.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) le_rfl))
    have ht2 : (Polynomial.C (-Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * kDot p (0, k₁)) *
        (Polynomial.C (P.eval (p.1 : ℂ)) - R₀)).natDegree ≤ P.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hR₀deg))
    have ht3 : (Polynomial.C ((‖p.2‖ ^ 2 : ℂ) * (P.eval (p.1 : ℂ) - P.eval 0)) *
        Polynomial.X).natDegree ≤ P.natDegree := by
      rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
        simp
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)).trans hpos
    have ht4 : (Polynomial.C ((p.1 : ℂ) * kDot p (0, k₁)) * (P - R₀)).natDegree ≤ P.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl hR₀deg))
    have ht5 : (Polynomial.C (Complex.I * (p.1 : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
        (‖k₁‖ ^ 2 : ℂ)) * polyDivX P).natDegree ≤ P.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans ((polyDivX_natDegree_le P).trans (by omega))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ht5)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ht4)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ht3)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)
  have hQ_N : Q.natDegree + 1 ≤ N := (Nat.add_le_add_right hQdeg 1).trans hN
  have hae : (fun ω' : ℝ ↦
      C₀ * ((-Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * kDot p (ω', k₁)) * (ω' : ℂ) *
            (P.eval (p.1 : ℂ) + P.eval (ω' : ℂ)) +
          (-Complex.I * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * kDot p (ω', k₁)) * (ω' : ℂ) *
            (P.eval (p.1 : ℂ) - P.eval ((p.1 : ℂ) - (ω' : ℂ))) +
          (ω' : ℂ) ^ 2 * (‖p.2‖ ^ 2 : ℂ) * (P.eval (p.1 : ℂ) - P.eval 0) +
          (p.1 : ℂ) * (ω' : ℂ) * kDot p (ω', k₁) *
            (P.eval (ω' : ℂ) - P.eval ((p.1 : ℂ) - (ω' : ℂ))) -
          (Complex.I * (p.1 : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) * (‖k₁‖ ^ 2 : ℂ)) *
            (P.eval (ω' : ℂ) - P.eval 0)) /
        ((ω' : ℂ) * deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁)))
      =ᵐ[volume]
      fun ω' : ℝ ↦ C₀ * (Q.eval (ω' : ℂ) /
        ((a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N)) := by
    filter_upwards [ae_ne_zero] with ω' hω'
    have hdiv : P.eval (ω' : ℂ) - P.eval 0 = (ω' : ℂ) * (polyDivX P).eval (ω' : ℂ) :=
      (polyDivX_mul_sub P (ω' : ℂ)).symm
    have hd1 : deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) =
        (a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N := rfl
    have hne : (a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N ≠ 0 := by
      rw [← hd1]; exact deltaGGL_real_ne_zero D Λ hD hΛ N k₁ hk₁ ω'
    have hk : kDot p (ω', k₁) = kDot p (0, k₁) := by simp [kDot_def]
    rw [hd1, hk, hdiv]
    dsimp only [Q, R₀]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
    field_simp [hω', hne]
  rw [integral_congr_ae hae, integral_const_mul,
    ggl_retarded_one_pole_integral_zero ha₁ hΛ Q hQ_N, mul_zero]

/-- Unconditional GGL vanishing of `corr4-ra-nonunitary` (`main.tex:1670–1676`) for ALL $\hbar$
and ALL GGL exponents $2 \le N$. -/
theorem corr4RaNonunitaryGGL_integral_zero {d : ℕ} {χ₀ σ₀ χ₂ σ₂ β ħ D Λ : ℝ}
    (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) (hD : 0 < D) (hΛ : 0 < Λ) {N : ℕ} (hN : 2 ≤ N)
    {p : FourMomentum d} (hω : p.1 ≠ 0) (k₁ : EuclideanSpace ℝ (Fin d)) (hk₁ : k₁ ≠ 0) :
    ∫ ω' : ℝ, corr4RaNonunitaryGGLIntegrand (χ₀ : ℂ) (σ₀ : ℂ) (χ₂ : ℂ) (σ₂ : ℂ)
        (β : ℂ) (ħ : ℂ) (D : ℂ) (Λ : ℂ) N p (ω', k₁) = 0 := by
  let a₁ : ℂ := (D : ℂ) * (‖k₁‖ ^ 2 : ℂ)
  have ha₁ : 0 < a₁.re := re_D_norm_sq_pos hD hk₁
  have hχ₀C : (χ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ₀
  have hωC : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hΔ : diffusiveDenom (D : ℂ) p ≠ 0 := diffusiveDenom_comp_ne D hω
  let C₀ : ℂ := sourceVEar (χ₀ : ℂ) (p.1 : ℂ) *
    propRR (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ) (((ħ * β : ℝ) : ℂ)) (D : ℂ) p * (p.1 : ℂ) /
    ((χ₀ : ℂ) * diffusiveDenom (D : ℂ) p)
  let Q : Polynomial ℂ :=
    Polynomial.C (-((χ₂ : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ))) * Polynomial.X +
      Polynomial.C ((σ₂ : ℂ) * (p.1 : ℂ) * kDot p (0, k₁) +
        Complex.I * (σ₂ : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
          (kDot p (0, k₁) - (‖k₁‖ ^ 2 : ℂ)))
  have hQdeg : Q.natDegree + 1 ≤ N := by
    have h1 := natDegree_C_mul_X_add_C_le (-((χ₂ : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ)))
      ((σ₂ : ℂ) * (p.1 : ℂ) * kDot p (0, k₁) +
        Complex.I * (σ₂ : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ) *
          (kDot p (0, k₁) - (‖k₁‖ ^ 2 : ℂ)))
    exact (Nat.add_le_add_right h1 1).trans hN
  have hae : (fun ω' : ℝ ↦ corr4RaNonunitaryGGLIntegrand (χ₀ : ℂ) (σ₀ : ℂ) (χ₂ : ℂ) (σ₂ : ℂ)
      (β : ℂ) (ħ : ℂ) (D : ℂ) (Λ : ℂ) N p (ω', k₁)) =ᵐ[volume]
      fun ω' : ℝ ↦ C₀ * (Q.eval (ω' : ℂ) /
        ((a₁ - Complex.I * (ω' : ℂ)) * (1 - Complex.I * (ω' : ℂ) / (Λ : ℂ)) ^ N)) := by
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    have hΔS : diffusiveSymDenom (D : ℂ) p ≠ 0 := diffusiveSymDenom_comp_ne D hω
    have hsh : (ħ : ℂ) * (β : ℂ) * (p.1 : ℂ) ≠ 0 →
        Complex.sinh ((ħ : ℂ) * (β : ℂ) * (p.1 : ℂ) / 2) ≠ 0 :=
      sinh_hb_ne_zero ħ β p.1
    filter_upwards [ae_ne_zero] with ω' hω'
    have hGGL : deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁) ≠ 0 :=
      deltaGGL_real_ne_zero D Λ hD hΛ N k₁ hk₁ ω'
    rw [corr4RaNonunitaryGGLIntegrand_eq N hχ₀C hωC hω' hΔ hβC hΔS
      (Complex.ofReal_ne_zero.mpr hΛ.ne') hGGL hsh]
    dsimp only [C₀, Q]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      kDot_def, show (ħ : ℂ) * (β : ℂ) = ((ħ * β : ℝ) : ℂ) by push_cast; rfl]
    change _ = _ * ((-((χ₂ : ℂ) * (D : ℂ) * (‖p.2‖ ^ 2 : ℂ)) * (ω' : ℂ) + _) /
      deltaGGL (D : ℂ) (Λ : ℂ) N (ω', k₁))
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    ggl_retarded_one_pole_integral_zero ha₁ hΛ Q hQdeg, mul_zero]

/-! ### 3. End-to-End Evaluation Bridges (`eq (167–177)`, `eq (277–311)`, `eq (1069–1074)`) -/

/-- Classical one-loop frequency integral evaluation at $\hbar = 0$ (`eq (167–177)`,
`eq (1780)`): $\int_{\mathbb{R}} \frac{\mathrm{freqIntegrandD}\,a_1\,a_2\,0\,\omega\,\omega'}{2\pi}
= \frac{i\omega}{a_1 + a_2 - i\omega}$. -/
theorem classical_freqIntegral_eval {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ) :
    (∫ ω' : ℝ, freqIntegrandD a₁ a₂ 0 (ω : ℂ) (ω' : ℂ)) / (2 * Real.pi) =
      Complex.I * (ω : ℂ) / (a₁ + a₂ - Complex.I * (ω : ℂ)) := by
  have hS : a₁ + a₂ - Complex.I * (ω : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_re, Complex.ofReal_im, sub_zero, Complex.zero_re] at hre
    linarith
  have hne1 (z : ℂ) (hz : 0 ≤ z.im) : z + Complex.I * a₁ ≠ 0 ∧ z + Complex.I ≠ 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
        zero_add, Complex.zero_im] at him
      linarith
    · have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
      linarith
  have hne2 (z : ℂ) (hz : z.im ≤ 0) :
      z - ((ω : ℂ) + Complex.I * a₂) ≠ 0 ∧ z - Complex.I ≠ 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        zero_mul, Complex.I_im, one_mul, zero_add, Complex.zero_im] at him
      linarith
    · have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.I_im, Complex.zero_im] at him
      linarith
  let F₁ : ℂ → ℂ := fun z ↦ (z + Complex.I * a₁)⁻¹ - (z + Complex.I)⁻¹
  let F₂ : ℂ → ℂ := fun z ↦ (z - Complex.I)⁻¹ - (z - ((ω : ℂ) + Complex.I * a₂))⁻¹
  let F₃ : ℂ → ℂ := fun z ↦ (z + Complex.I)⁻¹ - (z - Complex.I)⁻¹
  have hbd_two {b₁ b₂ : ℂ} (hb₁ : ∀ z : ℂ, 0 ≤ z.im → z - b₁ ≠ 0)
      (hb₂ : ∀ z : ℂ, 0 ≤ z.im → z - b₂ ≠ 0) :
      ContinuousOn (fun z : ℂ ↦ (z - b₁)⁻¹ - (z - b₂)⁻¹) {z : ℂ | 0 ≤ z.im} ∧
        DifferentiableOn ℂ (fun z : ℂ ↦ (z - b₁)⁻¹ - (z - b₂)⁻¹) {z : ℂ | 0 < z.im} ∧
        ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ →
          ‖(z - b₁)⁻¹ - (z - b₂)⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · exact ((continuousAt_id.sub continuousAt_const).inv₀ (hb₁ z hz)).sub
        ((continuousAt_id.sub continuousAt_const).inv₀ (hb₂ z hz)) |>.continuousWithinAt
    · exact (((differentiableAt_id.sub_const b₁).inv (hb₁ z hz.le)).sub
        ((differentiableAt_id.sub_const b₂).inv (hb₂ z hz.le))).differentiableWithinAt
    · refine ⟨4 * ‖b₁ - b₂‖, max (max (2 * ‖b₁‖) (2 * ‖b₂‖)) 1,
        lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz hzR ↦ ?_⟩
      have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hzR
      have h21 : 2 * ‖b₁‖ ≤ ‖z‖ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hzR
      have h22 : 2 * ‖b₂‖ ≤ ‖z‖ := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hzR
      have hd1 : ‖z‖ / 2 ≤ ‖z - b₁‖ := by have := norm_sub_norm_le z b₁; linarith
      have hd2 : ‖z‖ / 2 ≤ ‖z - b₂‖ := by have := norm_sub_norm_le z b₂; linarith
      rw [inv_sub_inv (hb₁ z hz) (hb₂ z hz),
        show z - b₂ - (z - b₁) = b₁ - b₂ by ring, norm_div, norm_mul]
      have hden : ‖z‖ ^ 2 / 4 ≤ ‖z - b₁‖ * ‖z - b₂‖ := by
        have := mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _)
        linarith [show (‖z‖ / 2) * (‖z‖ / 2) = ‖z‖ ^ 2 / 4 by ring]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden).trans_eq <| by
        field_simp
  obtain ⟨h1c, h1d, h1b⟩ := hbd_two (b₁ := -Complex.I * a₁) (b₂ := -Complex.I)
    (fun z hz ↦ by simpa [sub_neg_eq_add] using (hne1 z hz).1)
    (fun z hz ↦ by simpa [sub_neg_eq_add] using (hne1 z hz).2)
  have hF₁_int : Integrable (fun x : ℝ ↦ F₁ (x : ℂ)) :=
    (integrable_of_uhp_bound h1c h1b).congr (ae_of_all _ fun x ↦ by
      dsimp [F₁]; simp [sub_neg_eq_add])
  have hF₁_zero : ∫ x : ℝ, F₁ (x : ℂ) = 0 := by
    have hz := integral_eq_zero_of_uhp_holomorphic h1c h1d h1b
    simpa [F₁, sub_neg_eq_add] using hz
  have hbd_two_lhp :
      ContinuousOn F₂ {z : ℂ | z.im ≤ 0} ∧
        DifferentiableOn ℂ F₂ {z : ℂ | z.im < 0} ∧
        ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, z.im ≤ 0 → R₀ ≤ ‖z‖ → ‖F₂ z‖ ≤ C / ‖z‖ ^ 2 := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · exact ((continuousAt_id.sub continuousAt_const).inv₀ (hne2 z hz).2).sub
        ((continuousAt_id.sub continuousAt_const).inv₀ (hne2 z hz).1) |>.continuousWithinAt
    · exact (((differentiableAt_id.sub_const Complex.I).inv (hne2 z hz.le).2).sub
        ((differentiableAt_id.sub_const ((ω : ℂ) + Complex.I * a₂)).inv
          (hne2 z hz.le).1)).differentiableWithinAt
    · let b₁ : ℂ := Complex.I; let b₂ : ℂ := (ω : ℂ) + Complex.I * a₂
      refine ⟨4 * ‖b₂ - b₁‖, max (max (2 * ‖b₁‖) (2 * ‖b₂‖)) 1,
        lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz hzR ↦ ?_⟩
      have h21 : 2 * ‖b₁‖ ≤ ‖z‖ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hzR
      have h22 : 2 * ‖b₂‖ ≤ ‖z‖ := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hzR
      have hd1 : ‖z‖ / 2 ≤ ‖z - b₁‖ := by have := norm_sub_norm_le z b₁; linarith
      have hd2 : ‖z‖ / 2 ≤ ‖z - b₂‖ := by have := norm_sub_norm_le z b₂; linarith
      have hnz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hzR)
      dsimp only [F₂]
      rw [show (z - b₁)⁻¹ - (z - b₂)⁻¹ = (z - b₂ - (z - b₁)) / ((z - b₁) * (z - b₂)) by
          rw [inv_sub_inv (hne2 z hz).2 (hne2 z hz).1],
        show z - b₂ - (z - b₁) = -(b₂ - b₁) by ring, norm_div, norm_neg, norm_mul]
      have hden : ‖z‖ ^ 2 / 4 ≤ ‖z - b₁‖ * ‖z - b₂‖ := by
        have := mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _)
        linarith [show (‖z‖ / 2) * (‖z‖ / 2) = ‖z‖ ^ 2 / 4 by ring]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden).trans_eq <| by
        field_simp
  obtain ⟨h2c, h2d, h2b⟩ := hbd_two_lhp
  have hF₂_int : Integrable (fun x : ℝ ↦ F₂ (x : ℂ)) := by
    obtain ⟨C, R₀, hR₀, hC⟩ := h2b
    let G : ℂ → ℂ := fun z ↦ F₂ (-z)
    have hGc : ContinuousOn G {z : ℂ | 0 ≤ z.im} :=
      h2c.comp continuousOn_neg fun z hz ↦ by simpa using neg_nonpos.mpr hz
    have hGb : ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ → ‖G z‖ ≤ C / ‖z‖ ^ 2 :=
      ⟨C, R₀, hR₀, fun z hz hzR ↦ by
        simpa [G, norm_neg] using hC (-z) (by simpa using neg_nonpos.mpr hz) (by simpa using hzR)⟩
    have hGint := integrable_of_uhp_bound hGc hGb
    convert hGint.comp_neg using 1
    ext x; simp [G]
  have hF₂_zero : ∫ x : ℝ, F₂ (x : ℂ) = 0 := integral_eq_zero_of_lhp_holomorphic h2c h2d h2b
  have hF₃_eq (x : ℝ) : F₃ (x : ℂ) = (-2 * Complex.I) * (((1 + x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    dsimp only [F₃]
    have hx1 : (x : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hx2 : (x : ℂ) - Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    rw [inv_sub_inv hx1 hx2,
      show (x : ℂ) - Complex.I - ((x : ℂ) + Complex.I) = -2 * Complex.I by ring,
      show ((x : ℂ) + Complex.I) * ((x : ℂ) - Complex.I) = ((1 + x ^ 2 : ℝ) : ℂ) by
        push_cast; linear_combination -Complex.I_sq]
    push_cast; ring
  have hF₃_int : Integrable (fun x : ℝ ↦ F₃ (x : ℂ)) := by
    simp_rw [hF₃_eq]
    exact (integrable_inv_one_add_sq.ofReal).const_mul (-2 * Complex.I)
  have hF₃_val : ∫ x : ℝ, F₃ (x : ℂ) = -2 * Real.pi * Complex.I := by
    simp_rw [hF₃_eq, integral_const_mul]
    have hint : (∫ x : ℝ, (((1 + x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) = (Real.pi : ℂ) := by
      change (∫ x : ℝ, (RCLike.ofReal (1 + x ^ 2)⁻¹ : ℂ)) = (Real.pi : ℂ)
      rw [integral_ofReal, integral_univ_inv_one_add_sq]
      rfl
    rw [hint]; ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; ring
  have hcongr (x : ℝ) :
      freqIntegrandD a₁ a₂ 0 (ω : ℂ) (x : ℂ) =
        (Complex.I * (ω : ℂ) * Complex.I / (a₁ + a₂ - Complex.I * (ω : ℂ))) *
          (F₁ (x : ℂ) + F₂ (x : ℂ) + F₃ (x : ℂ)) := by
    obtain ⟨h1, _⟩ := hne1 (x : ℂ) (by simp)
    obtain ⟨h2, _⟩ := hne2 (x : ℂ) (by simp)
    have hd1 : a₁ - Complex.I * (x : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hd2 : a₂ - Complex.I * ((ω : ℂ) - (x : ℂ)) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hsplit : F₁ (x : ℂ) + F₂ (x : ℂ) + F₃ (x : ℂ) =
        ((x : ℂ) + Complex.I * a₁)⁻¹ - ((x : ℂ) - ((ω : ℂ) + Complex.I * a₂))⁻¹ := by
      dsimp only [F₁, F₂, F₃]; ring
    rw [freqIntegrandD_def, freqD_hb_zero, freqD_hb_zero, mul_one, mul_one, hsplit,
      inv_sub_inv h1 h2]
    field_simp [hd1, hd2, h1, h2, hS]
    ring_nf
    simp only [Complex.I_sq, hI3, hI4]
    ring
  simp_rw [hcongr]
  rw [integral_const_mul,
    integral_add (f := fun x : ℝ ↦ F₁ (x : ℂ) + F₂ (x : ℂ)) (g := fun x : ℝ ↦ F₃ (x : ℂ))
      (hF₁_int.add hF₂_int) hF₃_int,
    integral_add (f := fun x : ℝ ↦ F₁ (x : ℂ)) (g := fun x : ℝ ↦ F₂ (x : ℂ)) hF₁_int hF₂_int,
    hF₁_zero, hF₂_zero, hF₃_val]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hS]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- End-to-end frequency integral of the combined one-loop diagrams `corr3x3-rarr` (retarded
part) and `corr3x3-raar` (`eq (1687–1689)` + `eq (1709–1761)`). -/
theorem oneLoop_freq_integral_eval {d : ℕ} {χ₀ χ₁ σ₁ β ħ D : ℝ}
    (_hχ₀ : χ₀ ≠ 0) (hβ : 0 < β) (hħ : 0 < ħ) (hD : 0 < D)
    (p : FourMomentum d) (_hΔ : diffusiveDenom (D : ℂ) p ≠ 0)
    (k₁ : EuclideanSpace ℝ (Fin d)) (hk₁ : k₁ ≠ 0) (hk₂ : p.2 - k₁ ≠ 0) :
    let hb : ℝ := ħ * β
    let lam : ℂ := ((σ₁ : ℂ) - (χ₁ : ℂ) * (D : ℂ)) / (χ₀ : ℂ) ^ 2
    let pre : ℂ := (‖p.2‖ ^ 4 : ℂ) * (χ₀ : ℂ) ^ 2 * lam ^ 2 /
      (2 * (β : ℂ) * diffusiveDenom (D : ℂ) p ^ 2)
    (∫ ω' : ℝ,
        pre * freqIntegrandD ((D : ℂ) * (‖k₁‖ ^ 2 : ℂ)) ((D : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ))
          (hb : ℂ) (p.1 : ℂ) (ω' : ℂ)) / (2 * Real.pi) =
      pre * (freqIntegralPaper ((D : ℂ) * (‖k₁‖ ^ 2 : ℂ)) ((D : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ))
          (hb : ℂ) (p.1 : ℂ) -
        Complex.I * (hb : ℂ) * (p.1 : ℂ) / (2 * Real.pi)) := by
  intro hb lam pre
  have ha₁ : 0 < ((D : ℂ) * (‖k₁‖ ^ 2 : ℂ)).re := re_D_norm_sq_pos hD hk₁
  have ha₂ : 0 < ((D : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ)).re := re_D_norm_sq_pos hD hk₂
  rw [integral_const_mul, mul_div_assoc,
    freqIntegral_eq_paper_sub (mul_pos hħ hβ) ha₁ ha₂ p.1]

/-- End-to-end zero-wavevector resummation bridge (`eq (277–311)` + `eq (1943–1951)`):
at `k = 0` (`z = 0`, `calM = -2i ω / D`) and `‖ħβ ω‖ < 4π`, `polyP_odd_eval_zero` collapses the
quantum correction series in `eq1943_repaired_to_eq277` to `(ħβω/4) coth(ħβω/4)`. -/
theorem oneLoop_zeroK_coth_bridge {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(2 * k : ℂ))
    {D hb ω : ℂ} (hD : D ≠ 0) (h : ‖hb * ω‖ < 4 * Real.pi) :
    let M : ℂ := -2 * Complex.I * ω / D
    1 - 2 * ∑' m : ℕ,
        riemannZeta (m + 2) * (hb * D * M / (8 * Real.pi)) ^ (m + 2) *
          (polyP d (m + 1)).eval 0 =
      Complex.mulCoth (hb * ω / 4) := by
  intro M
  have hDM : D * M = -2 * Complex.I * ω := by dsimp only [M]; field_simp [hD]
  let f : ℕ → ℂ := fun m ↦
    riemannZeta (m + 2) * (hb * D * M / (8 * Real.pi)) ^ (m + 2) * (polyP d (m + 1)).eval 0
  let g : ℕ → ℂ := fun j ↦
    riemannZeta (2 * (j + 1)) * (hb / (8 * Real.pi)) ^ (2 * (j + 1)) *
      (-2 * Complex.I * ω) ^ (2 * (j + 1))
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun a b hab ↦ by dsimp at hab; omega
  have hfg : f = Function.extend (fun j : ℕ ↦ 2 * j) g 0 := by
    ext m
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [hinj.extend_apply]
      dsimp only [f, g]
      rw [polyP_odd_eval_zero hd j, mul_one,
        show hb * D * M / (8 * Real.pi) = (hb / (8 * Real.pi)) * (D * M) by ring, hDM, mul_pow,
        show 2 * j + 2 = 2 * (j + 1) by omega,
        show ((2 * j : ℕ) : ℂ) + 2 = 2 * ((j : ℂ) + 1) by push_cast; ring]
      ring
    · have hnot : 2 * j + 1 ∉ Set.range (fun a : ℕ ↦ 2 * a) := by
        rintro ⟨a, ha⟩; dsimp at ha; omega
      rw [Function.extend_apply' _ _ _ hnot]
      dsimp only [f]
      have hodd : polyP d (2 * j + 1 + 1) = 0 := by
        simpa [show 2 * j + 1 + 1 = 2 * (j + 1) by omega] using polyP_even_eq_zero hd (j + 1)
      simp [hodd]
  have htsum : ∑' m : ℕ, f m = ∑' j : ℕ, g j := by rw [hfg]; exact tsum_extend_zero hinj g
  change 1 - 2 * ∑' m : ℕ, f m = _
  rw [htsum]
  exact smallK_coth_resummation_eq h

/-- Exact Bernoulli-number expansion of $\mathfrak{D}_2(f, g)$ (`eq (1069–1074)`), obtained from
`D2_op_zeta_coeff` (`eq (222–227)`) and `riemannZeta_two_mul_nat`. -/
theorem D2_op_bernoulli_coeff {d : ℕ} (β : ℂ) (f₀ g₀ : SmoothField d) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff (2 * m) (D2_op β (liftField f₀) (liftField g₀)) =
      ∑ n ∈ Finset.Icc 1 (2 * m),
        ((-1 : ℂ) ^ (m + n) * (_root_.bernoulli (2 * m) : ℂ) * β ^ (2 * m) /
          ((2 * m)! : ℂ)) • (((dt ^ (n - 1)) f₀) * ((dt ^ (2 * m - n)) g₀)) := by
  have hm0 : m ≠ 0 := by omega
  rw [D2_op_zeta_coeff β f₀ g₀ hm, riemannZeta_two_mul_nat hm0, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : ((2 * m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsgn : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ (m + n) := by
    rw [← pow_add, show m + 1 + (n + 1) = m + n + 2 by omega, pow_add, neg_one_sq, mul_one]
  have hpow2 : (2 : ℂ) * 2 ^ (2 * m - 1) = (2 : ℂ) ^ (2 * m) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  calc
    2 * ((-1 : ℂ) ^ (m + 1) * 2 ^ (2 * m - 1) * (Real.pi : ℂ) ^ (2 * m) *
        (_root_.bernoulli (2 * m) : ℂ) / ((2 * m)! : ℂ)) *
        (β / (2 * Real.pi)) ^ (2 * m) * (-1 : ℂ) ^ (n + 1)
      = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (n + 1)) * (_root_.bernoulli (2 * m) : ℂ) * β ^ (2 * m) /
          ((2 * m)! : ℂ) *
          ((((2 : ℂ) * 2 ^ (2 * m - 1)) * (Real.pi : ℂ) ^ (2 * m)) /
            ((2 * (Real.pi : ℂ)) ^ (2 * m))) := by
        rw [div_pow]; field_simp [hpi, hfac]
    _ = (-1 : ℂ) ^ (m + n) * (_root_.bernoulli (2 * m) : ℂ) * β ^ (2 * m) / ((2 * m)! : ℂ) := by
        rw [hsgn, hpow2, ← mul_pow, div_self (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)),
          mul_one]

end

end Papers.arxiv_2601_22140
