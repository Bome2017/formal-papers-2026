module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26038.Defs

import PaperLib.Analysis.SpecialFunctions.Mehler
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Hermite Polynomial Bounds, Least Monic `L²` Norm, and Nikolskii Inequality

Formalizes Section 4 of Feng and Yao (`arXiv:2608.26038`, lines 874–1034): orthogonality and
Gaussian `L²` norms of `π_{n, N}`, Stirling root asymptotics `h_N^{1/(2N)} → e^{-1/2}`
(`\label{eq:Hermite-norm-root}`), least monic `L²` norm extremality (`\label{lem:least-monic-L2}`),
diagonal Mehler kernel bound `K_N(x, x) ≤ C N` (`\label{eq:global-kernel-bound}`), and weighted
Nikolskii inequality (`\label{lem:kernel-Nikolskii}`, `\label{eq:Nikolskii-bound}`).

## Main declarations

* `Papers.«arxiv-2608.26038».monic_scaledMonicHermite`,
  `Papers.«arxiv-2608.26038».natDegree_scaledMonicHermite`: monicity and degree `n` of `π_{n, N}`.
* `Papers.«arxiv-2608.26038».integral_scaledMonicHermite_mul_conj`,
  `Papers.«arxiv-2608.26038».gaussL2Sq_scaledMonicHermite`,
  `Papers.«arxiv-2608.26038».gaussL2Sq_scaledMonicHermite_self`: orthogonality and Gaussian `L²`
  norms `h_{n, N}` and `h_N` of `π_{n, N}`.
* `Papers.«arxiv-2608.26038».tendsto_hermiteN_rpow_inv_two_mul`: Stirling limit
  `h_N^{1/(2N)} → e^{-1/2}` (`\label{eq:Hermite-norm-root}`).
* `Papers.«arxiv-2608.26038».hermiteN_le_gaussL2Sq_of_monic`,
  `Papers.«arxiv-2608.26038».gaussL2Sq_eq_hermiteN_iff`: `π_{N, N}` uniquely minimizes `‖M‖_N^2`
  among monic polynomials of degree `N` (`\label{lem:least-monic-L2}`).
* `Papers.«arxiv-2608.26038».exists_const_hermiteDiagKernel_le`,
  `Papers.«arxiv-2608.26038».norm_eval_mul_exp_le_of_natDegree_le`: uniform kernel bound
  `K_N(x, x) ≤ C N` and weighted Nikolskii bound (`\label{lem:kernel-Nikolskii}`).

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`),
Section 4 (`\subsection{Hermite polynomials}`, lines 874–1034).

-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Real Set TauCeti
open scoped BigOperators Topology

namespace Papers.arxiv_2608_26038

/-! ### Scaled monic Hermite polynomials and Stirling norm root limit -/

/-- Explicit real polynomial expression matching `scaledMonicHermite n N` on `ℝ`. -/
private def scaledMonicHermiteReal (n N : ℕ) : Polynomial ℝ :=
  Polynomial.C ((Real.sqrt (N : ℝ))⁻¹ ^ n) *
    ((Polynomial.hermite n).map (Int.castRingHom ℝ)).comp
      (Polynomial.C (Real.sqrt (N : ℝ)) * Polynomial.X)

/-- `scaledMonicHermite n N` equals `scaledMonicHermiteReal n N` mapped into `ℂ[X]`. -/
private lemma scaledMonicHermite_eq_map (n N : ℕ) :
    scaledMonicHermite n N = (scaledMonicHermiteReal n N).map (algebraMap ℝ ℂ) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Complex.ofReal_injective).mono fun z hz ↦ ?_)
  rcases hz with ⟨x, rfl⟩; dsimp only [Set.mem_ofPred_eq]
  rw [eval_scaledMonicHermite_ofReal, Polynomial.eval_map_algebraMap, scaledMonicHermiteReal,
    map_mul, Polynomial.aeval_C, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, Complex.coe_algebraMap, ← Complex.ofReal_mul, Complex.ofReal_mul]
  congr 1
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = algebraMap ℤ ℂ from RingHom.ext_int _ _,
    ← Polynomial.aeval_def, ← Complex.coe_algebraMap, ← Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_def]

/-- For `0 < N`, `scaledMonicHermiteReal n N` has `natDegree` equal to `n`. -/
private lemma natDegree_scaledMonicHermiteReal {n N : ℕ} (hN : 0 < N) :
    (scaledMonicHermiteReal n N).natDegree = n := by
  have hs : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
  have hc : ((Real.sqrt (N : ℝ))⁻¹ ^ n) ≠ 0 := pow_ne_zero n (inv_ne_zero hs)
  have hdegH : ((Polynomial.hermite n).map (Int.castRingHom ℝ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_hermite]
  rw [scaledMonicHermiteReal, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul_X _ hs, hdegH, mul_one]

/-- For `0 < N`, `scaledMonicHermiteReal n N` is monic. -/
private lemma monic_scaledMonicHermiteReal {n N : ℕ} (hN : 0 < N) :
    (scaledMonicHermiteReal n N).Monic := by
  have hs : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
  have hmonH : ((Polynomial.hermite n).map (Int.castRingHom ℝ)).Monic :=
    (Polynomial.hermite_monic n).map (Int.castRingHom ℝ)
  have hdegH : ((Polynomial.hermite n).map (Int.castRingHom ℝ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_hermite]
  have hdegLin : (Polynomial.C (Real.sqrt (N : ℝ)) * Polynomial.X).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_C_mul_X _ hs]; exact one_ne_zero
  rw [Polynomial.Monic, scaledMonicHermiteReal, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_comp hdegLin,
    Polynomial.leadingCoeff_C_mul_X, hmonH.leadingCoeff, hdegH, one_mul, ← mul_pow,
    inv_mul_cancel₀ hs, one_pow]

/-- The scaled monic Hermite polynomial `π_{n, N}` is monic whenever `0 < N`. -/
theorem monic_scaledMonicHermite {n N : ℕ} (hN : 0 < N) : (scaledMonicHermite n N).Monic :=
  scaledMonicHermite_eq_map n N ▸ (monic_scaledMonicHermiteReal hN).map (algebraMap ℝ ℂ)

/-- The scaled monic Hermite polynomial `π_{n, N}` has degree `n` whenever `0 < N`. -/
theorem natDegree_scaledMonicHermite {n N : ℕ} (hN : 0 < N) :
    (scaledMonicHermite n N).natDegree = n :=
  (congrArg Polynomial.natDegree (scaledMonicHermite_eq_map n N)).trans
    ((Polynomial.natDegree_map _).trans (natDegree_scaledMonicHermiteReal hN))

/-- Helper simplifying the scaling prefactor in `scaledHermiteNorm n N` for `0 < N`. -/
private lemma scaledHermiteNorm_eq_mul {n N : ℕ} (hN : 0 < N) :
    scaledHermiteNorm n N = ((Real.sqrt (N : ℝ))⁻¹ ^ n * (Real.sqrt (N : ℝ))⁻¹ ^ n) *
      (Real.sqrt (N : ℝ))⁻¹ * ((n.factorial : ℝ) * Real.sqrt (2 * Real.pi)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [scaledHermiteNorm_def, show (N : ℝ) ^ ((n : ℝ) + 1 / 2) = (Real.sqrt (N : ℝ)) ^ (2 * n + 1) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring,
    div_eq_mul_inv, show 2 * n + 1 = (n + n) + 1 by omega, pow_succ, pow_add, mul_inv, mul_inv]
  ring

/-- Weighted Gaussian `L²` orthogonality of the scaled monic Hermite polynomials `π_{n, N}`
and `π_{m, N}` for `0 < N`. -/
theorem integral_scaledMonicHermite_mul_conj {n m N : ℕ} (hN : 0 < N) :
    ∫ x : ℝ, (scaledMonicHermite n N).eval (x : ℂ) *
        starRingEnd ℂ ((scaledMonicHermite m N).eval (x : ℂ)) *
        (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ) =
      if n = m then (scaledHermiteNorm n N : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  let g : ℝ → ℝ := fun x ↦ ((Real.sqrt (N : ℝ))⁻¹ ^ n * (Real.sqrt (N : ℝ))⁻¹ ^ m) *
    (aeval (Real.sqrt (N : ℝ) * x) (Polynomial.hermite n) *
      aeval (Real.sqrt (N : ℝ) * x) (Polynomial.hermite m) *
      Real.exp (-((Real.sqrt (N : ℝ) * x) ^ 2 / 2)))
  have hintegrand :
      (fun x : ℝ ↦ (scaledMonicHermite n N).eval (x : ℂ) *
        starRingEnd ℂ ((scaledMonicHermite m N).eval (x : ℂ)) *
        (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)) = fun x : ℝ ↦ Complex.ofRealCLM (g x) := by
    ext x; dsimp only [g, Complex.ofRealCLM_apply]
    rw [eval_scaledMonicHermite_ofReal, eval_scaledMonicHermite_ofReal, Complex.conj_ofReal,
      mul_pow, Real.sq_sqrt hNpos.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; ring
  have hg_int : Integrable g := by
    have hprod : Integrable (fun y : ℝ ↦
        aeval y (Polynomial.hermite n) * aeval y (Polynomial.hermite m) *
          Real.exp (-(y ^ 2 / 2))) :=
      (TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite n * Polynomial.hermite m)).congr
        (Filter.Eventually.of_forall fun y ↦ by simp)
    exact (hprod.comp_mul_left' hs_pos.ne').const_mul _
  rw [hintegrand, Complex.ofRealCLM.integral_comp_comm hg_int]
  dsimp only [g, Complex.ofRealCLM_apply]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun y : ℝ ↦ aeval y (Polynomial.hermite n) * aeval y (Polynomial.hermite m) *
      Real.exp (-(y ^ 2 / 2))) (Real.sqrt (N : ℝ)),
    abs_inv, abs_of_pos hs_pos, smul_eq_mul,
    TauCeti.integral_hermite_mul_hermite_mul_gaussian n m]
  split_ifs with hnm
  · subst hnm; rw [← mul_assoc, ← scaledHermiteNorm_eq_mul hN]
  · simp

/-- Extracting a real integral equality from a complex integral of real-valued functions. -/
private lemma integral_ofReal_eq {f : ℝ → ℝ} (hf : Integrable f) {c : ℝ}
    (h : (∫ x : ℝ, (f x : ℂ)) = (c : ℂ)) : (∫ x : ℝ, f x) = c := by
  have h1 : (∫ x : ℝ, Complex.ofRealCLM (f x)) = (c : ℂ) := h
  rw [Complex.ofRealCLM.integral_comp_comm hf] at h1
  exact Complex.ofReal_inj.mp h1

/-- Evaluation of a `Finset.range` sum of polynomials over any semiring. -/
private lemma eval_sum_range {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → Polynomial R) (z : R) :
    (∑ k ∈ Finset.range n, f k).eval z = ∑ k ∈ Finset.range n, (f k).eval z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Polynomial.eval_add, ih, Finset.sum_range_succ]

/-- Every complex polynomial is integrable against `exp(-N x^2 / 2)` for `0 < N`. -/
private lemma integrable_eval_mul_gauss {N : ℕ} (hN : 0 < N) (P : Polynomial ℂ) :
    Integrable (fun x : ℝ ↦ P.eval (x : ℂ) * (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hint_real : ∀ Q : Polynomial ℝ,
      Integrable (fun x : ℝ ↦ Q.eval x * Real.exp (-((N : ℝ) * x ^ 2 / 2))) := by
    intro Q
    let Qs : Polynomial ℝ := Q.comp (Polynomial.C (Real.sqrt (N : ℝ))⁻¹ * Polynomial.X)
    have hbase : Integrable (fun y : ℝ ↦ Qs.eval y * Real.exp (-(y ^ 2 / 2))) :=
      (integrable_eval_mul_gaussianEnvelope 0 Qs (w := 1) one_ne_zero).congr
        (Filter.Eventually.of_forall fun y ↦ by simp [sub_zero, NNReal.coe_one, mul_one, neg_div])
    refine (hbase.comp_mul_left' hs_pos.ne').congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmul : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) * x) = x := by
      rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
    have hsq : (Real.sqrt (N : ℝ) * x) ^ 2 = (N : ℝ) * x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNpos.le]
    simp [Qs, Polynomial.eval_comp, hmul, hsq]
  let Pre : Polynomial ℝ :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff i).re * Polynomial.X ^ i
  let Pim : Polynomial ℝ :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff i).im * Polynomial.X ^ i
  have hsplit :
      (fun x : ℝ ↦ P.eval (x : ℂ) * (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)) =
      fun x : ℝ ↦ ((Pre.eval x * Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℝ) : ℂ) +
        Complex.I * ((Pim.eval x * Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℝ) : ℂ) := by
    ext x
    have hP : P.eval (x : ℂ) = ((Pre.eval x : ℝ) : ℂ) + Complex.I * ((Pim.eval x : ℝ) : ℂ) := by
      rw [Polynomial.eval_eq_sum_range]
      simp only [Pre, Pim, eval_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [hP, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [hsplit]
  exact ((hint_real Pre).ofReal).add (((hint_real Pim).ofReal).const_mul Complex.I)

/-- Evaluating `P.map (starRingEnd ℂ)` at a real `x` conjugates `P.eval (x : ℂ)`. -/
private lemma eval_map_conj_ofReal (P : Polynomial ℂ) (x : ℝ) :
    (P.map (starRingEnd ℂ)).eval (x : ℂ) = starRingEnd ℂ (P.eval (x : ℂ)) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Integrability of `P(x) conj(Q(x)) exp(-N x^2 / 2)` for complex polynomials `P, Q`. -/
private lemma integrable_eval_mul_conj_gauss {N : ℕ} (hN : 0 < N) (P Q : Polynomial ℂ) :
    Integrable (fun x : ℝ ↦ P.eval (x : ℂ) * starRingEnd ℂ (Q.eval (x : ℂ)) *
      (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)) :=
  (integrable_eval_mul_gauss hN (P * Q.map (starRingEnd ℂ))).congr
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Polynomial.eval_mul, eval_map_conj_ofReal])

/-- Every complex polynomial has integrable squared norm against `exp(-N x^2 / 2)` for `0 < N`. -/
private lemma integrable_norm_sq_mul_gauss {N : ℕ} (hN : 0 < N) (P : Polynomial ℂ) :
    Integrable (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2))) := by
  refine ((integrable_eval_mul_conj_gauss hN P P).re).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

/-- Deducing `gaussL2Sq N P = c` from the complex inner-product integral of `P` with itself. -/
private lemma gaussL2Sq_eq_of_integral_mul_conj {N : ℕ} (hN : 0 < N) (P : Polynomial ℂ) {c : ℝ}
    (h : (∫ x : ℝ, P.eval (x : ℂ) * starRingEnd ℂ (P.eval (x : ℂ)) *
      (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)) = (c : ℂ)) : gaussL2Sq N P = c := by
  have hcast :
      (∫ x : ℝ, ((‖P.eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℝ) : ℂ)) =
        (c : ℂ) := by
    convert h using 3 with x
    rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.mul_conj]
  exact (gaussL2Sq_def N P).trans (integral_ofReal_eq (integrable_norm_sq_mul_gauss hN P) hcast)

/-- Squared Gaussian `L²` norm `‖π_{n, N}‖_N^2 = h_{n, N}` for `0 < N`. -/
theorem gaussL2Sq_scaledMonicHermite {n N : ℕ} (hN : 0 < N) :
    gaussL2Sq N (scaledMonicHermite n N) = scaledHermiteNorm n N := by
  have horth := integral_scaledMonicHermite_mul_conj (n := n) (m := n) hN
  simp only [↓reduceIte] at horth
  exact gaussL2Sq_eq_of_integral_mul_conj hN _ horth

/-- Squared Gaussian `L²` norm `‖π_{N, N}‖_N^2 = h_N` for `0 < N`. -/
theorem gaussL2Sq_scaledMonicHermite_self {N : ℕ} (hN : 0 < N) :
    gaussL2Sq N (scaledMonicHermite N N) = hermiteN N := by
  rw [gaussL2Sq_scaledMonicHermite hN, scaledHermiteNorm_def, hermiteN_def]

/-- Stirling root asymptotics `lim_{N → ∞} h_N^{1/(2N)} = e^{-1/2}`
(`\label{eq:Hermite-norm-root}`). -/
theorem tendsto_hermiteN_rpow_inv_two_mul :
    Filter.Tendsto
      (fun N : ℕ ↦ hermiteN (N + 1) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
  let a : ℕ → ℝ := fun n ↦ Real.log (n.factorial : ℝ) -
    (((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) + Real.log (2 * Real.pi) / 2)
  have ha : Tendsto (fun N : ℕ ↦ a (N + 1)) atTop (nhds 0) :=
    Stirling.tendsto_log_factorial_sub_stirling.comp (tendsto_add_atTop_nat 1)
  have hinv_x : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hinv_2x : Tendsto (fun N : ℕ ↦ (2 * ((N + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) := by
    have : (fun N : ℕ ↦ (2 * ((N + 1 : ℕ) : ℝ))⁻¹) =
        fun N : ℕ ↦ (1 / 2 : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ := by ext N; ring
    rw [this]; simpa using tendsto_const_nhds.mul hinv_x
  have hratio : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) + 1 / 2) / (2 * ((N + 1 : ℕ) : ℝ)))
      atTop (nhds (1 / 2 : ℝ)) := by
    have heq :
        (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) + 1 / 2) / (2 * ((N + 1 : ℕ) : ℝ))) =
        fun N : ℕ ↦ (1 / 2 : ℝ) + (1 / 4 : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ := by
      ext N; have hx : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hx]; ring
    rw [heq]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_x)
  have hlog1p : Tendsto (fun N : ℕ ↦ Real.log (1 + (((N + 1 : ℕ) : ℝ))⁻¹)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + (((N + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_x
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hexp_lim :
      Tendsto (fun N : ℕ ↦ Real.log (hermiteN (N + 1)) * (2 * ((N + 1 : ℕ) : ℝ))⁻¹)
        atTop (nhds (-(1 / 2 : ℝ))) := by
    have hdecomp :
        (fun N : ℕ ↦ Real.log (hermiteN (N + 1)) * (2 * ((N + 1 : ℕ) : ℝ))⁻¹) =
        fun N : ℕ ↦ a (N + 1) * (2 * ((N + 1 : ℕ) : ℝ))⁻¹ +
          Real.log (2 * Real.pi) * (2 * ((N + 1 : ℕ) : ℝ))⁻¹ - (1 / 2 : ℝ) +
          ((((N + 1 : ℕ) : ℝ) + 1 / 2) / (2 * ((N + 1 : ℕ) : ℝ))) *
            Real.log (1 + (((N + 1 : ℕ) : ℝ))⁻¹) - (2 * ((N + 1 : ℕ) : ℝ))⁻¹ := by
      ext N
      have hlog_h : Real.log (hermiteN (N + 1)) =
          Real.log (2 * Real.pi) / 2 + Real.log ((N + 1).factorial : ℝ) -
            (((N + 1 : ℕ) : ℝ) + 1 / 2) * Real.log ((N + 1 : ℕ) : ℝ) := by
        rw [hermiteN_def, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
          Real.log_rpow (by positivity)]
      have hlog_quot : Real.log (((N + 1 : ℕ) : ℝ) + 1) - Real.log ((N + 1 : ℕ) : ℝ) =
          Real.log (1 + (((N + 1 : ℕ) : ℝ))⁻¹) := by
        have hx_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div (by positivity) hx_pos.ne']; congr 1; field_simp [hx_pos.ne']
      dsimp only [a]; rw [hlog_h, ← hlog_quot]
      set x : ℝ := ((N + 1 : ℕ) : ℝ); have hx_ne : x ≠ 0 := by positivity
      field_simp [hx_ne]; ring
    rw [hdecomp]
    simpa using (((ha.mul hinv_2x).add (tendsto_const_nhds.mul hinv_2x)).sub
      tendsto_const_nhds).add (hratio.mul hlog1p) |>.sub hinv_2x
  have heq_rpow :
      (fun N : ℕ ↦ hermiteN (N + 1) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹)) =
      fun N : ℕ ↦ Real.exp (Real.log (hermiteN (N + 1)) * (2 * ((N + 1 : ℕ) : ℝ))⁻¹) := by
    ext N; rw [Real.rpow_def_of_pos (by rw [hermiteN_def]; positivity)]
  rw [heq_rpow]; exact Real.continuous_exp.continuousAt.tendsto.comp hexp_lim

/-! ### Least monic `L²` norm (`\label{lem:least-monic-L2}`) -/

/-- Integrability of a `Finset.range` sum of integrable complex functions. -/
private lemma integrable_sum_range (n : ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k ∈ Finset.range n, Integrable (f k)) :
    Integrable (fun y : ℝ ↦ ∑ k ∈ Finset.range n, f k y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ k ∈ Finset.range n, Integrable (f k) := fun k hk ↦
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hadd := (ih h1).add (hf n (Finset.self_mem_range_succ n))
    simp only [Finset.sum_range_succ]; exact hadd

/-- Bochner integral of a `Finset.range` sum of integrable complex functions. -/
private lemma integral_sum_range (n : ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k ∈ Finset.range n, Integrable (f k)) :
    (∫ y : ℝ, ∑ k ∈ Finset.range n, f k y) = ∑ k ∈ Finset.range n, ∫ y : ℝ, f k y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ k ∈ Finset.range n, Integrable (f k) := fun k hk ↦
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    simpa only [Finset.sum_range_succ] using
      (integral_add (integrable_sum_range n f h1) (hf n (Finset.self_mem_range_succ n))).trans
        (congrArg (· + _) (ih h1))

/-- Every complex polynomial `P` supported on degrees `< d` expands in `{π_{k, N} : k < d}`. -/
private lemma exists_coeffs_scaledMonicHermite {N : ℕ} (hN : 0 < N) :
    ∀ (d : ℕ) (P : Polynomial ℂ), (∀ j ≥ d, P.coeff j = 0) →
      ∃ c : ℕ → ℂ, P = ∑ k ∈ Finset.range d, Polynomial.C (c k) * scaledMonicHermite k N
  | 0, P, hP => ⟨fun _ ↦ 0, by ext j; simp [hP j (Nat.zero_le j)]⟩
  | d + 1, P, hP => by
    let a : ℂ := P.coeff d
    let P' : Polynomial ℂ := P - Polynomial.C a * scaledMonicHermite d N
    have hmon : (scaledMonicHermite d N).Monic := monic_scaledMonicHermite hN
    have hdeg : (scaledMonicHermite d N).natDegree = d := natDegree_scaledMonicHermite hN
    have hP' : ∀ j ≥ d, P'.coeff j = 0 := by
      intro j hj; simp only [P', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hj with rfl | hgt
      · have hcd := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg] at hcd; simp [a, hcd]
      · rw [hP j (Nat.succ_le_of_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := exists_coeffs_scaledMonicHermite hN d P' hP'
    refine ⟨Function.update c d a, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hk).ne],
      ← hc]; simp [P']

/-- Orthogonality of `π_{N, N}` to any polynomial `S` of degree `< N`. -/
private lemma integral_scaledMonicHermite_mul_conj_poly {N : ℕ} (hN : 0 < N)
    {S : Polynomial ℂ} (hS : ∀ j ≥ N, S.coeff j = 0) :
    ∫ x : ℝ, (scaledMonicHermite N N).eval (x : ℂ) * starRingEnd ℂ (S.eval (x : ℂ)) *
      (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ) = 0 := by
  obtain ⟨c, rfl⟩ := exists_coeffs_scaledMonicHermite hN N S hS
  have heq :
      (fun x : ℝ ↦ (scaledMonicHermite N N).eval (x : ℂ) *
        starRingEnd ℂ ((∑ k ∈ Finset.range N, Polynomial.C (c k) * scaledMonicHermite k N).eval
          (x : ℂ)) * (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range N, starRingEnd ℂ (c k) *
        ((scaledMonicHermite N N).eval (x : ℂ) *
          starRingEnd ℂ ((scaledMonicHermite k N).eval (x : ℂ)) *
          (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)) := by
    ext x; simp only [eval_sum_range, Polynomial.eval_mul, Polynomial.eval_C, map_sum,
      map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_sum_range _ _ fun k _ ↦
    (integrable_eval_mul_conj_gauss hN _ _).const_mul (starRingEnd ℂ (c k))]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [integral_const_mul, integral_scaledMonicHermite_mul_conj hN,
    ite_eq_right (Finset.mem_range.mp hk).ne', mul_zero]

/-- Pythagoras decomposition `‖M‖_N^2 = h_N + ‖M - π_{N, N}‖_N^2` for monic `M` of degree `N`. -/
private lemma gaussL2Sq_eq_hermiteN_add {N : ℕ} (hN : 0 < N)
    {M : Polynomial ℂ} (hM : M.Monic) (hdeg : M.natDegree = N) :
    gaussL2Sq N M = hermiteN N + gaussL2Sq N (M - scaledMonicHermite N N) := by
  let S : Polynomial ℂ := M - scaledMonicHermite N N
  have hmonPi : (scaledMonicHermite N N).Monic := monic_scaledMonicHermite hN
  have hdegPi : (scaledMonicHermite N N).natDegree = N := natDegree_scaledMonicHermite hN
  have hS : ∀ j ≥ N, S.coeff j = 0 := by
    intro j hj; simp only [S, Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · have hcM := hM.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg] at hcM
      have hcPi := hmonPi.leadingCoeff; rw [Polynomial.leadingCoeff, hdegPi] at hcPi
      rw [hcM, hcPi, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdegPi.symm ▸ hgt), sub_zero]
  have hint_pi := integrable_norm_sq_mul_gauss hN (scaledMonicHermite N N)
  have hint_S := integrable_norm_sq_mul_gauss hN S
  have hint_cross_c := integrable_eval_mul_conj_gauss hN (scaledMonicHermite N N) S
  have hint_cross : Integrable (fun x : ℝ ↦
      2 * ((scaledMonicHermite N N).eval (x : ℂ) * starRingEnd ℂ (S.eval (x : ℂ))).re *
        Real.exp (-((N : ℝ) * x ^ 2 / 2))) := by
    refine (hint_cross_c.re.const_mul 2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; change 2 * (_ * ((_ : ℝ) : ℂ)).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  have hpoint :
      (fun x : ℝ ↦ ‖M.eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2))) =
      fun x : ℝ ↦
        ‖(scaledMonicHermite N N).eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2)) +
          2 * ((scaledMonicHermite N N).eval (x : ℂ) * starRingEnd ℂ (S.eval (x : ℂ))).re *
            Real.exp (-((N : ℝ) * x ^ 2 / 2)) +
          ‖S.eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2)) := by
    ext x
    have hM_eq : M.eval (x : ℂ) = (scaledMonicHermite N N).eval (x : ℂ) + S.eval (x : ℂ) := by
      simp [S]
    have hnorm : ‖M.eval (x : ℂ)‖ ^ 2 = ‖(scaledMonicHermite N N).eval (x : ℂ)‖ ^ 2 +
        2 * ((scaledMonicHermite N N).eval (x : ℂ) * starRingEnd ℂ (S.eval (x : ℂ))).re +
        ‖S.eval (x : ℂ)‖ ^ 2 := by
      rw [hM_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add]; ring
    rw [hnorm]; ring
  have hcross_zero :
      (∫ x : ℝ, 2 * ((scaledMonicHermite N N).eval (x : ℂ) * starRingEnd ℂ (S.eval (x : ℂ))).re *
        Real.exp (-((N : ℝ) * x ^ 2 / 2))) = 0 := by
    have hre := congrArg Complex.reCLM (integral_scaledMonicHermite_mul_conj_poly hN hS)
    rw [← Complex.reCLM.integral_comp_comm hint_cross_c, map_zero] at hre
    have heq :
        (fun x : ℝ ↦
          2 * ((scaledMonicHermite N N).eval (x : ℂ) * starRingEnd ℂ (S.eval (x : ℂ))).re *
            Real.exp (-((N : ℝ) * x ^ 2 / 2))) =
        fun x : ℝ ↦ 2 * ((scaledMonicHermite N N).eval (x : ℂ) *
          starRingEnd ℂ (S.eval (x : ℂ)) * (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)).re := by
      ext x; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [heq, integral_const_mul]; exact mul_eq_zero_of_right 2 hre
  rw [gaussL2Sq_def, hpoint]
  simpa only [Pi.add_apply, hcross_zero, add_zero, ← gaussL2Sq_def,
    gaussL2Sq_scaledMonicHermite_self hN] using
    (integral_add (hint_pi.add hint_cross) hint_S).trans
      (congrArg (· + _) (integral_add hint_pi hint_cross))

/-- Among all monic complex polynomials of degree `N`, `π_{N, N}` minimizes the Gaussian weighted
`L²` norm `‖M‖_N^2 ≥ h_N` (`\label{lem:least-monic-L2}`). -/
theorem hermiteN_le_gaussL2Sq_of_monic {N : ℕ} (hN : 0 < N)
    {M : Polynomial ℂ} (hM : M.Monic) (hdeg : M.natDegree = N) :
    hermiteN N ≤ gaussL2Sq N M := by
  rw [gaussL2Sq_eq_hermiteN_add hN hM hdeg, le_add_iff_nonneg_right, gaussL2Sq_def]
  exact integral_nonneg fun x ↦ by positivity

/-- Equality `‖M‖_N^2 = h_N` holds for a monic complex polynomial `M` of degree `N` if and only if
`M = π_{N, N}` (`\label{lem:least-monic-L2}`). -/
theorem gaussL2Sq_eq_hermiteN_iff {N : ℕ} (hN : 0 < N)
    {M : Polynomial ℂ} (hM : M.Monic) (hdeg : M.natDegree = N) :
    gaussL2Sq N M = hermiteN N ↔ M = scaledMonicHermite N N := by
  constructor
  · intro heq
    rw [gaussL2Sq_eq_hermiteN_add hN hM hdeg, add_eq_left] at heq
    let S : Polynomial ℂ := M - scaledMonicHermite N N
    have hcont : Continuous (fun x : ℝ ↦
        ‖S.eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2))) := by fun_prop
    rw [gaussL2Sq_def, integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity)
      (integrable_norm_sq_mul_gauss hN S)] at heq
    have hzero_all : ∀ x : ℝ, S.eval (x : ℂ) = 0 := by
      have hall := (Continuous.ae_eq_iff_eq volume hcont continuous_zero).mp heq
      intro x; have hx := congrFun hall x
      simp only [Pi.zero_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero,
        (Real.exp_pos _).ne', or_false] at hx
      exact hx
    have hS0 : S = 0 := Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono fun z hz ↦ by
        rcases hz with ⟨x, rfl⟩; dsimp only [Set.mem_ofPred_eq]
        rw [hzero_all x, Polynomial.eval_zero])
    exact sub_eq_zero.mp hS0
  · rintro rfl; exact gaussL2Sq_scaledMonicHermite_self hN

/-! ### Mehler diagonal kernel bound and Nikolskii inequality (`\label{lem:kernel-Nikolskii}`) -/

/-- Elementary lower bound `u / 2 ≤ 1 - exp(-u)` for `0 ≤ u ≤ 1`. -/
private lemma half_le_one_sub_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have h1 : 1 ≤ (1 + u) * (1 - u / 2) := by nlinarith
  have h2 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h3 : 0 < 1 - u / 2 := by linarith
  have h4 : 1 ≤ (1 - u / 2) * Real.exp u := by nlinarith [mul_le_mul_of_nonneg_right h2 h3.le]
  rw [Real.exp_neg]
  have h5 : (Real.exp u)⁻¹ ≤ 1 - u / 2 :=
    inv_le_of_inv_le₀ h3 (by rw [← one_div]; exact (div_le_iff₀' h3).mpr h4)
  linarith

/-- Uniform diagonal bound for the Mehler kernel `K_r(y, y) ≤ (π (1 - r^2))^{-1/2}` for
`0 < r < 1`. -/
private lemma mehlerKernel_diag_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (y : ℝ) :
    Real.mehlerKernel r y y ≤ 1 / Real.sqrt (Real.pi * (1 - r ^ 2)) := by
  rw [Real.mehlerKernel_def]
  have hden : 0 < 2 * (1 - r ^ 2) := by nlinarith
  have hnum : 0 ≤ (1 + r ^ 2) * (y ^ 2 + y ^ 2) - 4 * r * y * y := by
    have : (1 + r ^ 2) * (y ^ 2 + y ^ 2) - 4 * r * y * y = 2 * ((1 - r) * y) ^ 2 := by ring
    rw [this]; positivity
  have hexp :
      Real.exp (-(((1 + r ^ 2) * (y ^ 2 + y ^ 2) - 4 * r * y * y) / (2 * (1 - r ^ 2)))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; exact div_nonneg hnum hden.le
  exact mul_le_of_le_one_right (by positivity) hexp

/-- Global diagonal bound `K_N(x, x) ≤ C N` for all `N ≥ 1` and `x ∈ ℝ`
(`\label{eq:global-kernel-bound}`). -/
theorem exists_const_hermiteDiagKernel_le :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ x : ℝ, hermiteDiagKernel N x ≤ C * (N : ℝ) := by
  refine ⟨Real.exp 1 / Real.sqrt Real.pi, by positivity, fun N hN x ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  let y : ℝ := Real.sqrt ((N : ℝ) / 2) * x
  let r : ℝ := Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hN1pos))
  have hsum :
      ∑ k ∈ Finset.range (N + 1), TauCeti.hermiteFunction k y ^ 2 ≤
        Real.exp 1 * Real.mehlerKernel r y y := by
    have hhas :=
      (Real.hasSum_hermiteFunction_bilinear (by rwa [abs_of_pos hr0]) y y).mul_left (Real.exp 1)
    have hnonneg : ∀ k ∉ Finset.range (N + 1),
        0 ≤ Real.exp 1 * (r ^ k * TauCeti.hermiteFunction k y * TauCeti.hermiteFunction k y) :=
      fun k _ ↦ mul_nonneg (Real.exp_pos 1).le
        (by rw [mul_assoc]; exact mul_nonneg (pow_nonneg hr0.le k) (mul_self_nonneg _))
    refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (sum_le_hasSum _ hnonneg hhas)
    have hkN : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hk)
    have hexp1 : 1 ≤ Real.exp 1 * r ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
      have hdiv : (k : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hN1pos]; linarith
      linarith
    calc TauCeti.hermiteFunction k y ^ 2 = 1 * TauCeti.hermiteFunction k y ^ 2 := (one_mul _).symm
      _ ≤ (Real.exp 1 * r ^ k) * TauCeti.hermiteFunction k y ^ 2 :=
          mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
      _ = Real.exp 1 * (r ^ k * TauCeti.hermiteFunction k y * TauCeti.hermiteFunction k y) := by
          ring
  have h1r2 : (1 : ℝ) / (2 * (N : ℝ)) ≤ 1 - r ^ 2 := by
    let u : ℝ := 2 / ((N + 1 : ℕ) : ℝ)
    have hu1 : u ≤ 1 := by
      rw [div_le_one hN1pos]; exact_mod_cast Nat.succ_le_succ hN
    rw [show r ^ 2 = Real.exp (-u) by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [u]; push_cast; ring]
    have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + 1 ≤ 2 * N by omega)
    have h1 : (1 : ℝ) / (2 * (N : ℝ)) ≤ u / 2 := by
      dsimp only [u]; rw [div_div, div_le_div_iff₀ (mul_pos two_pos hNpos) (mul_pos hN1pos two_pos)]
      linarith
    exact le_trans h1 (half_le_one_sub_exp_neg (by positivity) hu1)
  have hmehler : Real.mehlerKernel r y y ≤ Real.sqrt (2 * (N : ℝ) / Real.pi) := by
    refine le_trans (mehlerKernel_diag_le hr0 hr1 y) ?_
    have hpi : Real.pi / (2 * (N : ℝ)) ≤ Real.pi * (1 - r ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1r2 Real.pi_pos.le; rwa [mul_one_div] at this
    rw [one_div, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by rw [← inv_div]; exact inv_anti₀ (by positivity) hpi)
  have hker_eq : hermiteDiagKernel N x =
      Real.sqrt ((N : ℝ) / 2) * ∑ k ∈ Finset.range (N + 1), TauCeti.hermiteFunction k y ^ 2 := by
    rw [hermiteDiagKernel_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [y]; rw [orthonormalHermiteN_apply, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    congr 2; norm_num
  rw [hker_eq]
  calc Real.sqrt ((N : ℝ) / 2) * ∑ k ∈ Finset.range (N + 1), TauCeti.hermiteFunction k y ^ 2
      ≤ Real.sqrt ((N : ℝ) / 2) * (Real.exp 1 * Real.sqrt (2 * (N : ℝ) / Real.pi)) :=
        mul_le_mul_of_nonneg_left (le_trans hsum (mul_le_mul_of_nonneg_left hmehler
          (Real.exp_pos 1).le)) (Real.sqrt_nonneg _)
    _ = (Real.exp 1 / Real.sqrt Real.pi) * (N : ℝ) := by
        rw [mul_left_comm, ← Real.sqrt_mul (by positivity),
          show ((N : ℝ) / 2) * (2 * (N : ℝ) / Real.pi) = (N : ℝ) ^ 2 / Real.pi by ring,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hNpos.le]; ring

/-- Pointwise identity relating `|π_{k, N}(x)|^2 e^{-N x^2 / 2} / h_{k, N}` to `φ_{k, N}(x)^2`. -/
private lemma norm_scaledMonicHermite_sq_div_norm_eq {k N : ℕ} (hN : 0 < N) (x : ℝ) :
    ‖(scaledMonicHermite k N).eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2)) /
      scaledHermiteNorm k N = orthonormalHermiteN k N x ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN2 : (((N : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ 2 = ((N : ℝ) / 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [eval_scaledMonicHermite_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    orthonormalHermiteN_apply, TauCeti.hermiteFunction_def, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), hN2]
  have harg : Real.sqrt ((N : ℝ) / 2) * x * Real.sqrt 2 = Real.sqrt (N : ℝ) * x := by
    rw [mul_right_comm, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ two_ne_zero]
  have hexp : Real.exp (-((Real.sqrt ((N : ℝ) / 2) * x) ^ 2 / 2)) ^ 2 =
      Real.exp (-((N : ℝ) * x ^ 2 / 2)) := by
    rw [← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (by positivity)]; congr 1; ring
  rw [harg, hexp, scaledHermiteNorm_def, Real.sqrt_mul two_pos.le]
  have hpow : (((Real.sqrt (N : ℝ))⁻¹ ^ k) ^ 2) * (N : ℝ) ^ ((k : ℝ) + 1 / 2) =
      ((N : ℝ) / 2) ^ ((1 : ℝ) / 2) * Real.sqrt 2 := by
    have h1 : (((Real.sqrt (N : ℝ))⁻¹ ^ k) ^ 2) = (N : ℝ) ^ (-(k : ℝ)) := by
      have hsq_inv : ((Real.sqrt (N : ℝ))⁻¹ ^ k) ^ 2 = (Real.sqrt (N : ℝ) ^ (k * 2))⁻¹ := by
        rw [← pow_mul, inv_pow]
      rw [hsq_inv, Real.sqrt_eq_rpow (N : ℝ), ← Real.rpow_natCast,
        ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le]; congr 1; push_cast; ring
    have h2 : ((N : ℝ) / 2) ^ ((1 : ℝ) / 2) * Real.sqrt 2 = (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.div_rpow hNpos.le two_pos.le, Real.sqrt_eq_rpow (2 : ℝ),
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos two_pos _).ne']
    rw [h1, h2, ← Real.rpow_add hNpos, neg_add_cancel_left]
  have hnum : ((Real.sqrt (N : ℝ))⁻¹ ^ k) ^ 2 *
      aeval (Real.sqrt (N : ℝ) * x) (Polynomial.hermite k) ^ 2 *
      Real.exp (-((N : ℝ) * x ^ 2 / 2)) * (N : ℝ) ^ ((k : ℝ) + 1 / 2) =
      (((Real.sqrt (N : ℝ))⁻¹ ^ k) ^ 2 * (N : ℝ) ^ ((k : ℝ) + 1 / 2)) *
        (aeval (Real.sqrt (N : ℝ) * x) (Polynomial.hermite k) ^ 2 *
          Real.exp (-((N : ℝ) * x ^ 2 / 2))) := by ring
  rw [div_div_eq_mul_div, mul_div_assoc', hnum, hpow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr two_pos]

/-- Weighted Nikolskii inequality `|M(x)| e^{-N x^2 / 4} ≤ √(C N) ‖M‖_N` for every complex
polynomial `M` of degree at most `N` (`\label{eq:Nikolskii-bound}`). -/
theorem norm_eval_mul_exp_le_of_natDegree_le {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ (N : ℕ), 1 ≤ N → ∀ x : ℝ, hermiteDiagKernel N x ≤ C * (N : ℝ))
    {N : ℕ} (hN : 1 ≤ N) {M : Polynomial ℂ} (hdeg : M.natDegree ≤ N) (x : ℝ) :
    ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4)) ≤
      Real.sqrt (C * (N : ℝ)) * Real.sqrt (gaussL2Sq N M) := by
  have hNpos : 0 < N := Nat.succ_le_iff.mp hN
  have hsupp : ∀ j ≥ N + 1, M.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_succ_le hj))
  obtain ⟨c, rfl⟩ := exists_coeffs_scaledMonicHermite hNpos (N + 1) M hsupp
  have hh_pos : ∀ k : ℕ, 0 < scaledHermiteNorm k N := fun k ↦ by
    rw [scaledHermiteNorm_def]; positivity
  let P : Polynomial ℂ :=
    ∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * scaledMonicHermite k N
  have hL2 : gaussL2Sq N P = ∑ k ∈ Finset.range (N + 1), ‖c k‖ ^ 2 * scaledHermiteNorm k N := by
    refine gaussL2Sq_eq_of_integral_mul_conj hNpos P ?_
    have hexpand :
        (fun y : ℝ ↦ P.eval (y : ℂ) * starRingEnd ℂ (P.eval (y : ℂ)) *
          (Real.exp (-((N : ℝ) * y ^ 2 / 2)) : ℂ)) =
        fun y : ℝ ↦ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (c k * starRingEnd ℂ (c j)) *
            ((scaledMonicHermite k N).eval (y : ℂ) *
              starRingEnd ℂ ((scaledMonicHermite j N).eval (y : ℂ)) *
              (Real.exp (-((N : ℝ) * y ^ 2 / 2)) : ℂ)) := by
      ext y; simp only [P, eval_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexpand, Complex.ofReal_sum, integral_sum_range _ _ fun k _ ↦
      integrable_sum_range _ _ fun j _ ↦ (integrable_eval_mul_conj_gauss hNpos _ _).const_mul _]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_sum_range _ _ fun j _ ↦ (integrable_eval_mul_conj_gauss hNpos _ _).const_mul _]
    simp_rw [integral_const_mul, integral_scaledMonicHermite_mul_conj hNpos, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (N + 1)) k, ite_eq_left hk,
      Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  let u : ℕ → ℝ := fun k ↦ ‖c k‖ * Real.sqrt (scaledHermiteNorm k N)
  let v : ℕ → ℝ := fun k ↦ ‖(scaledMonicHermite k N).eval (x : ℂ)‖ *
    Real.exp (-((N : ℝ) * x ^ 2 / 4)) / Real.sqrt (scaledHermiteNorm k N)
  have htri : ‖P.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4)) ≤
      ∑ k ∈ Finset.range (N + 1), u k * v k := by
    simp only [P, eval_sum_range, Polynomial.eval_mul, Polynomial.eval_C]
    calc ‖∑ k ∈ Finset.range (N + 1), c k * (scaledMonicHermite k N).eval (x : ℂ)‖ *
          Real.exp (-((N : ℝ) * x ^ 2 / 4))
        ≤ (∑ k ∈ Finset.range (N + 1), ‖c k * (scaledMonicHermite k N).eval (x : ℂ)‖) *
            Real.exp (-((N : ℝ) * x ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le
      _ = ∑ k ∈ Finset.range (N + 1), u k * v k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [u, v]; rw [norm_mul]; field_simp [(Real.sqrt_pos.mpr (hh_pos k)).ne']
  have hu_sum : ∑ k ∈ Finset.range (N + 1), u k ^ 2 = gaussL2Sq N P := by
    rw [hL2]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [u]; rw [mul_pow, Real.sq_sqrt (hh_pos k).le]
  have hv_sum : ∑ k ∈ Finset.range (N + 1), v k ^ 2 = hermiteDiagKernel N x := by
    rw [hermiteDiagKernel_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [v]; rw [div_pow, mul_pow, Real.sq_sqrt (hh_pos k).le, ← Real.exp_nat_mul,
      show (2 : ℕ) * -((N : ℝ) * x ^ 2 / 4) = -((N : ℝ) * x ^ 2 / 2) by push_cast; ring,
      norm_scaledMonicHermite_sq_div_norm_eq hNpos x]
  have hL2_nonneg : 0 ≤ gaussL2Sq N P := by
    rw [gaussL2Sq_def]; exact integral_nonneg fun y ↦ by positivity
  have hsq_le : (‖P.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4))) ^ 2 ≤
      (C * (N : ℝ)) * gaussL2Sq N P := by
    calc (‖P.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4))) ^ 2
        ≤ (∑ k ∈ Finset.range (N + 1), u k * v k) ^ 2 := pow_le_pow_left₀ (by positivity) htri 2
      _ ≤ (∑ k ∈ Finset.range (N + 1), u k ^ 2) * (∑ k ∈ Finset.range (N + 1), v k ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1)) u v
      _ = gaussL2Sq N P * hermiteDiagKernel N x := by rw [hu_sum, hv_sum]
      _ ≤ gaussL2Sq N P * (C * (N : ℝ)) := mul_le_mul_of_nonneg_left (hC N hN x) hL2_nonneg
      _ = (C * (N : ℝ)) * gaussL2Sq N P := mul_comm _ _
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  change ‖P.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4)) ≤
    Real.sqrt (C * (N : ℝ)) * Real.sqrt (gaussL2Sq N P)
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hsqrt

end Papers.arxiv_2608_26038
