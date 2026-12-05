module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Massas, Michael Margaliot, "On the gain
   of entrainment in stable linear control systems with a nonlinear output", arXiv:2606.23149,
   https://arxiv.org/abs/2606.23149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23149.Defs
public import Papers.arxiv_2606_23149.QuadraticAndFrequency
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Fourier/Parseval Spectral Identity and Infinite-Series Controls (`arXiv:2606.23149`)

This module develops the general $L^2$/Parseval frequency-domain identity for arbitrary
$T$-periodic orbits of Hurwitz linear systems with symmetric quadratic outputs $h(z) = z^\top Q z$,
and applies it to:
1. The complex Hermitian frequency gain matrix
   `hermFreqGainMatrix A B Q ω` ($G^*(\mathrm{i}\omega) Q G(\mathrm{i}\omega)$) and its SISO
   coincidence with `freqGainMatrix A B Q ω`
   (`posSemidef_hermFreqGainMatrix_iff_freqGainMatrix_fin_one`).
2. The master Parseval spectral identity `hasSum_gainOfEntrainment_quadOutput_fourier`: for any
   $T > 0$ and any $T$-periodic orbit `(v, γ)` with `IntervalIntegrable v volume 0 T`,
   $$\mathrm{GOE}(v) = \sum_{k=1}^{\infty} 2\,\mathrm{Re}\!\left(\hat v_k^*
     G^*(\mathrm{i} k \omega) Q G(\mathrm{i} k \omega) \hat v_k\right),
     \qquad \omega = \frac{2\pi}{T}.$$
3. **Proposition 9** (`\label{prop:impulse}`, Eq. (20)) and **Proposition 13** extended to
infinite harmonic series Eq. (19) (`infHarmonicControl`) with
   absolutely summable amplitudes $\sum_{k=1}^\infty \|c^k\| < \infty$.
4. **Example 10** and **Remark 5** extended to arbitrary
   $T$-periodic controls: $\mathrm{GOE}(v) \ge 0$
   (`example_10_general_periodic_gainOfEntrainment_nonneg`) and $\mathrm{GOE}(v) > 0$ whenever the
   entrained orbit $\gamma^v$ is nonconstant
   (`example_10_general_periodic_gainOfEntrainment_pos`).

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix Real Topology ComplexOrder
open MeasureTheory Set Filter

namespace Papers.arxiv_2606_23149

variable {ι κ : Type*}

/-! ### Part 1: Hermitian Frequency Gain Matrix -/

section HermFreqGainMatrix

/-- The full complex Hermitian frequency-domain gain matrix
$G^*(\mathrm{i}\omega) Q G(\mathrm{i}\omega) \in \mathbb C^{\kappa \times \kappa}$. -/
noncomputable def hermFreqGainMatrix [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (ω : ℝ) : Matrix κ κ ℂ :=
  (transferMatrix A B (Complex.I * (ω : ℂ)))ᴴ * Q.map Complex.ofRealHom *
    transferMatrix A B (Complex.I * (ω : ℂ))

theorem hermFreqGainMatrix_def [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (ω : ℝ) :
    hermFreqGainMatrix A B Q ω =
      (transferMatrix A B (Complex.I * (ω : ℂ)))ᴴ * Q.map Complex.ofRealHom *
        transferMatrix A B (Complex.I * (ω : ℂ)) := by
  rfl

/-- `freqGainMatrix` is the real part of `hermFreqGainMatrix`. -/
theorem complexMatrixRe_hermFreqGainMatrix [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (ω : ℝ) :
    complexMatrixRe (hermFreqGainMatrix A B Q ω) = freqGainMatrix A B Q ω := by
  rw [freqGainMatrix_def, hermFreqGainMatrix_def]

/-- When $Q$ is real symmetric, `hermFreqGainMatrix A B Q ω` is Hermitian. -/
theorem isHermitian_hermFreqGainMatrix [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (ω : ℝ) :
    (hermFreqGainMatrix A B Q ω).IsHermitian := by
  have hQ_herm : (Q.map Complex.ofRealHom).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.star_def, Complex.conj_ofReal]
    exact congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hQ.eq i) j)
  rw [hermFreqGainMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ_herm.eq, Matrix.mul_assoc]

/-- For SISO systems ($m = 1$, `κ = Fin 1`), the $1 \times 1$ Hermitian matrix
$G^*(\mathrm{i}\omega) Q G(\mathrm{i}\omega)$ is automatically real, so its Hermitian positive
semidefiniteness coincides with positive semidefiniteness of its real part
$\mathrm{Re}(G^*(\mathrm{i}\omega) Q G(\mathrm{i}\omega))$. -/
theorem posSemidef_hermFreqGainMatrix_iff_freqGainMatrix_fin_one
    [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι (Fin 1) ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (ω : ℝ) :
    (hermFreqGainMatrix A B Q ω).PosSemidef ↔ (freqGainMatrix A B Q ω).PosSemidef := by
  have hH : (hermFreqGainMatrix A B Q ω).IsHermitian :=
    isHermitian_hermFreqGainMatrix A B hQ ω
  have him0 : (hermFreqGainMatrix A B Q ω 0 0).im = 0 := by
    have hconj := congrFun (congrFun hH.eq 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hconj
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  have hreal : hermFreqGainMatrix A B Q ω 0 0 =
      ((freqGainMatrix A B Q ω 0 0 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [← complexMatrixRe_hermFreqGainMatrix A B Q ω, complexMatrixRe_apply, Complex.ofReal_re]
    · simp [him0]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩
    refine ⟨isHermitian_freqGainMatrix A B hQ ω, fun x ↦ ?_⟩
    have hx := hpos (fun j ↦ (x j : ℂ))
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, hreal, ← Complex.ofReal_mul, Complex.le_def, Complex.zero_re,
      Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true, star_trivial] at hx ⊢
    exact hx
  · intro ⟨_, hpos⟩
    refine ⟨hH, fun z ↦ ?_⟩
    have h0 := hpos ![1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, Matrix.cons_val_zero,
      mul_one, one_mul] at h0
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Complex.star_def,
      hreal]
    have hnorm : (starRingEnd ℂ) (z 0) * (((freqGainMatrix A B Q ω 0 0 : ℝ) : ℂ) * z 0) =
        ((freqGainMatrix A B Q ω 0 0 * Complex.normSq (z 0) : ℝ) : ℂ) := by
      have hc : (starRingEnd ℂ) (z 0) * z 0 = ((Complex.normSq (z 0) : ℝ) : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      calc (starRingEnd ℂ) (z 0) * (((freqGainMatrix A B Q ω 0 0 : ℝ) : ℂ) * z 0)
          = ((freqGainMatrix A B Q ω 0 0 : ℝ) : ℂ) * ((starRingEnd ℂ) (z 0) * z 0) := by ring
        _ = ((freqGainMatrix A B Q ω 0 0 * Complex.normSq (z 0) : ℝ) : ℂ) := by
            rw [hc, Complex.ofReal_mul]
    rw [hnorm, Complex.le_def]
    exact ⟨mul_nonneg h0 (Complex.normSq_nonneg _), rfl⟩

end HermFreqGainMatrix

/-! ### Part 2: Vector Fourier Coefficients and Frequency-Domain ODE Identity -/

section FourierODE

/-- Coordinatewise complex Fourier coefficient
$\hat f_n = \frac{1}{T}\int_0^T e^{-2\pi \mathrm{i} n t / T} f(t)\,dt$ of a real-valued
vector signal $f : \mathbb R \to \mathbb R^\iota$ on $[0, T]$. -/
noncomputable def fourierCoeffVec {T : ℝ} (hT : 0 < T) (f : ℝ → (ι → ℝ)) (n : ℤ) : ι → ℂ :=
  fun i ↦ fourierCoeffOn hT (fun t ↦ (f t i : ℂ)) n

theorem fourierCoeffVec_def {T : ℝ} (hT : 0 < T) (f : ℝ → (ι → ℝ)) (n : ℤ) :
    fourierCoeffVec hT f n = fun i ↦ fourierCoeffOn hT (fun t ↦ (f t i : ℂ)) n := by
  rfl

@[simp]
theorem fourierCoeffVec_apply {T : ℝ} (hT : 0 < T) (f : ℝ → (ι → ℝ)) (n : ℤ) (i : ι) :
    fourierCoeffVec hT f n i = fourierCoeffOn hT (fun t ↦ (f t i : ℂ)) n := by
  rfl

private lemma fourierCoeffOn_ofReal_zero {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    fourierCoeffOn hT (fun t ↦ (f t : ℂ)) 0 = ((timeAverage T f : ℝ) : ℂ) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, intervalIntegral.integral_ofReal,
    timeAverage_real_eq, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]

private lemma fourierCoeffOn_ofReal_neg {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (n : ℤ) :
    fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (-n) =
      star (fourierCoeffOn hT (fun t ↦ (f t : ℂ)) n) := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [neg_neg, sub_zero, Complex.real_smul, star_mul', Complex.star_def,
    Complex.conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, fourier_coe_apply, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg,
    map_neg, map_intCast]
  ring

private lemma fourierCoeffOn_const_of_ne_zero {T : ℝ} (hT : 0 < T) (c : ℂ) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hT (fun _ ↦ c) n = 0 := by
  have h := TauCeti.fourierCoeffOn_const_add_mul_fourier hT c 0 0 n
  simp only [zero_mul, add_zero, Pi.single_eq_of_ne hn] at h
  exact h

private lemma fourierCoeffOn_smul_complex {T : ℝ} (hT : 0 < T) (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn hT (fun t ↦ c * f t) n = c * fourierCoeffOn hT f n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, sub_zero]
  simp only [smul_eq_mul, Complex.real_smul]
  have hfun : (fun t : ℝ ↦ (fourier (-n) (t : AddCircle T) : ℂ) * (c * f t)) =
      fun t : ℝ ↦ c * ((fourier (-n) (t : AddCircle T) : ℂ) * f t) := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

private lemma intervalIntegrable_finset_sum {α E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (s : Finset α) (f : α → ℝ → E)
    (hf : ∀ x ∈ s, IntervalIntegrable (f x) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ x ∈ s, f x t) volume a b := by
  have h := IntervalIntegrable.sum s hf
  convert h using 1
  ext t
  simp [Finset.sum_apply]

private lemma intervalIntegral_finset_sum {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (s : Finset α) (f : α → ℝ → E)
    (hf : ∀ x ∈ s, IntervalIntegrable (f x) volume a b) :
    ∫ t in a..b, ∑ x ∈ s, f x t = ∑ x ∈ s, ∫ t in a..b, f x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum s f fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

private lemma intervalIntegrable_ofReal_coord [Fintype ι] {a b : ℝ} {f : ℝ → (ι → ℝ)}
    (hf : IntervalIntegrable f volume a b) (i : ι) :
    IntervalIntegrable (fun t ↦ (f t i : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp ((ContinuousLinearMap.proj (R := ℝ) i).integrable_comp hf.1),
    Complex.ofRealCLM.integrable_comp ((ContinuousLinearMap.proj (R := ℝ) i).integrable_comp hf.2)⟩

private lemma fourierCoeffOn_finset_sum {α : Type*} {T : ℝ} (hT : 0 < T) (s : Finset α)
    (f : α → ℝ → ℂ) (hf : ∀ a ∈ s, IntervalIntegrable (f a) volume 0 T) (n : ℤ) :
    fourierCoeffOn hT (fun t ↦ ∑ a ∈ s, f a t) n = ∑ a ∈ s, fourierCoeffOn hT (f a) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [fourierCoeffOn_eq_integral]
    simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : IntervalIntegrable (f a) volume 0 T := hf a (Finset.mem_insert_self a s)
    have hs_int : IntervalIntegrable (fun t ↦ ∑ b ∈ s, f b t) volume 0 T :=
      intervalIntegrable_finset_sum s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [TauCeti.fourierCoeffOn_add hT ha_int hs_int n,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Zero-th Fourier coefficient equals the time average. -/
theorem fourierCoeffVec_zero [Fintype ι] {T : ℝ} (hT : 0 < T) (f : ℝ → (ι → ℝ))
    (hf : IntervalIntegrable f volume 0 T) (i : ι) :
    fourierCoeffVec hT f 0 i = ((timeAverage T f i : ℝ) : ℂ) := by
  rw [fourierCoeffVec_apply, fourierCoeffOn_ofReal_zero hT, timeAverage_pi_apply T hf i]

/-- Conjugate symmetry $\hat f_{-n} = \overline{\hat f_n}$ for real-valued vector signals. -/
theorem fourierCoeffVec_neg {T : ℝ} (hT : 0 < T) (f : ℝ → (ι → ℝ)) (n : ℤ) :
    fourierCoeffVec hT f (-n) = star (fourierCoeffVec hT f n) := by
  ext i
  exact fourierCoeffOn_ofReal_neg hT (fun t ↦ f t i) n

/-- Subtracting a constant does not change nonzero Fourier coefficients. -/
theorem fourierCoeffVec_sub_const_of_ne_zero [Fintype ι] {T : ℝ} (hT : 0 < T)
    {f : ℝ → (ι → ℝ)} (hf : IntervalIntegrable f volume 0 T) (c : ι → ℝ)
    {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffVec hT (fun t ↦ f t - c) n = fourierCoeffVec hT f n := by
  ext i
  rw [fourierCoeffVec_apply, fourierCoeffVec_apply]
  have hfi : IntervalIntegrable (fun t ↦ (f t i : ℂ)) volume 0 T :=
    intervalIntegrable_ofReal_coord hf i
  have hci : IntervalIntegrable (fun _ : ℝ ↦ (c i : ℂ)) volume 0 T := intervalIntegrable_const
  have hsub : (fun t ↦ ((f t - c) i : ℂ)) = fun t ↦ (f t i : ℂ) - (c i : ℂ) := by
    ext t; simp [Pi.sub_apply]
  rw [hsub, TauCeti.fourierCoeffOn_sub hT hfi hci n,
    fourierCoeffOn_const_of_ne_zero hT (c i : ℂ) hn, sub_zero]

/-- Frequency-domain transfer-function identity for arbitrary $T$-periodic orbits:
for every integer harmonic $n \in \mathbb Z$ with fundamental frequency $\omega = 2\pi / T$,
$$\hat \gamma_n = G(\mathrm{i} n \omega)\,\hat v_n.$$ -/
theorem fourierCoeffVec_periodicOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {T : ℝ} (hT : 0 < T) {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) (n : ℤ) :
    fourierCoeffVec hT γ n =
      (transferMatrix A B (Complex.I * ((n : ℝ) * (2 * Real.pi / T) : ℝ))).mulVec
        (fourierCoeffVec hT v n) := by
  set ω : ℝ := 2 * Real.pi / T
  set s : ℂ := Complex.I * ((n : ℝ) * ω : ℝ)
  have hs_re : 0 ≤ s.re := by
    simp [s]
  have hlin : (s • (1 : Matrix ι ι ℂ) - A.map Complex.ofRealHom).mulVec (fourierCoeffVec hT γ n) =
      (B.map Complex.ofRealHom).mulVec (fourierCoeffVec hT v n) := by
    by_cases hn : n = 0
    · subst hn
      have hs0 : s = 0 := by simp [s]
      have hγ_int : IntervalIntegrable γ volume 0 T := hγ.continuous.intervalIntegrable 0 T
      have havg := mulVec_timeAverage_add_mulVec_timeAverage_eq_zero hγ hv
      ext i
      have hi := congrFun havg i
      simp only [hs0, zero_smul, zero_sub, Matrix.mulVec, dotProduct, Matrix.neg_apply,
        Matrix.map_apply, Complex.ofRealHom_eq_coe,
        fourierCoeffVec_zero hT γ hγ_int, fourierCoeffVec_zero hT v hv, neg_mul,
        Finset.sum_neg_distrib]
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct] at hi
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hi
      push_cast at hcast
      linear_combination -hcast
    · ext i
      have hγ_int : IntervalIntegrable γ volume 0 T := hγ.continuous.intervalIntegrable 0 T
      have hγi_int : ∀ j : ι, IntervalIntegrable (fun t ↦ (γ t j : ℂ)) volume 0 T := fun j ↦
        intervalIntegrable_ofReal_coord hγ_int j
      have hvi_int : ∀ j : κ, IntervalIntegrable (fun t ↦ (v t j : ℂ)) volume 0 T := fun j ↦
        intervalIntegrable_ofReal_coord hv j
      let f : ℝ → ℂ := fun t ↦ (γ t i : ℂ)
      let f' : ℝ → ℂ := fun t ↦ (((A.mulVec (γ t) + B.mulVec (v t)) i : ℝ) : ℂ)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt f (f' t) t := by
        intro t _
        have hd_real : HasDerivAt (fun τ ↦ γ τ i) ((A.mulVec (γ t) + B.mulVec (v t)) i) t :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
            (hγ.hasDerivAt t)
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_real
      have hf'_eq : f' = fun t ↦
          (∑ j : ι, (A i j : ℂ) * (γ t j : ℂ)) + (∑ j : κ, (B i j : ℂ) * (v t j : ℂ)) := by
        ext t
        simp [f', Pi.add_apply, Matrix.mulVec, dotProduct]
      have hf'_int : IntervalIntegrable f' volume 0 T := by
        rw [hf'_eq]
        refine (intervalIntegrable_finset_sum Finset.univ _ fun j _ ↦
            (hγi_int j).const_mul _).add
          (intervalIntegrable_finset_sum Finset.univ _ fun j _ ↦ (hvi_int j).const_mul _)
      have hper : f T - f 0 = 0 := by
        have h0 : γ (0 + T) = γ 0 := hγ.periodic 0
        rw [zero_add] at h0
        simp [f, h0]
      have hibp := fourierCoeffOn_of_hasDerivAt hT hn hderiv hf'_int
      rw [hper, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hibp
      have hs_eq : s * fourierCoeffOn hT f n = fourierCoeffOn hT f' n := by
        rw [hibp]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
        have hn_c : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        simp only [s, ω, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.ofReal_intCast]
        field_simp [hpi, hT_c, hn_c, hI]
      have hf'_coeff : fourierCoeffOn hT f' n =
          ((A.map Complex.ofRealHom).mulVec (fourierCoeffVec hT γ n)) i +
            ((B.map Complex.ofRealHom).mulVec (fourierCoeffVec hT v n)) i := by
        rw [hf'_eq, TauCeti.fourierCoeffOn_add hT
          (intervalIntegrable_finset_sum Finset.univ _ fun j _ ↦ (hγi_int j).const_mul _)
          (intervalIntegrable_finset_sum Finset.univ _ fun j _ ↦ (hvi_int j).const_mul _) n,
          fourierCoeffOn_finset_sum hT Finset.univ _
            (fun j _ ↦ (hγi_int j).const_mul _) n,
          fourierCoeffOn_finset_sum hT Finset.univ _
            (fun j _ ↦ (hvi_int j).const_mul _) n]
        simp only [fourierCoeffOn_smul_complex, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Complex.ofRealHom_eq_coe, fourierCoeffVec_apply]
      have hstep : s * fourierCoeffVec hT γ n i =
          ((A.map Complex.ofRealHom).mulVec (fourierCoeffVec hT γ n)) i +
            ((B.map Complex.ofRealHom).mulVec (fourierCoeffVec hT v n)) i := by
        rw [← hf'_coeff, ← hs_eq]
        rfl
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      linear_combination hstep
  have hinv := congrArg (fun w ↦ (s • (1 : Matrix ι ι ℂ) - A.map Complex.ofRealHom)⁻¹.mulVec w)
    hlin
  simp only [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_sub_of_isHurwitzStable hA hs_re), Matrix.one_mulVec] at hinv
  rw [hinv, transferMatrix_def]

end FourierODE

/-! ### Part 3: Real-Product Parseval and Master Quadratic-Output Spectral Identity -/

section ParsevalMaster

private lemma memLp_two_ofReal_of_continuous {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (fun t ↦ (f t : ℂ)) 2 (volume.restrict (Ioc 0 T)) := by
  have htop : MemLp (fun t ↦ (f t : ℂ)) ⊤ (volume.restrict (Ioc 0 T)) :=
    (Complex.continuous_ofReal.comp hf).continuousOn.memLp_top_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact htop.mono_exponent le_top

private lemma hasSum_fourierCoeffOn_mul_re {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    HasSum
      (fun n : ℤ ↦
        (star (fourierCoeffOn hT (fun t ↦ (f t : ℂ)) n) *
          fourierCoeffOn hT (fun t ↦ (g t : ℂ)) n).re)
      (timeAverage T (fun t ↦ f t * g t)) := by
  have hadd := hasSum_sq_fourierCoeffOn hT (memLp_two_ofReal_of_continuous (hf.add hg))
  have hsub := hasSum_sq_fourierCoeffOn hT (memLp_two_ofReal_of_continuous (hf.sub hg))
  have hdiff := (hadd.sub hsub).mul_left (1 / 4 : ℝ)
  have hfc_int : IntervalIntegrable (fun t ↦ (f t : ℂ)) volume 0 T :=
    (Complex.continuous_ofReal.comp hf).intervalIntegrable 0 T
  have hgc_int : IntervalIntegrable (fun t ↦ (g t : ℂ)) volume 0 T :=
    (Complex.continuous_ofReal.comp hg).intervalIntegrable 0 T
  have hterm : ∀ n : ℤ,
      (1 / 4 : ℝ) *
        (‖fourierCoeffOn hT (fun t ↦ (((f + g) t : ℝ) : ℂ)) n‖ ^ 2 -
          ‖fourierCoeffOn hT (fun t ↦ (((f - g) t : ℝ) : ℂ)) n‖ ^ 2) =
        (star (fourierCoeffOn hT (fun t ↦ (f t : ℂ)) n) *
          fourierCoeffOn hT (fun t ↦ (g t : ℂ)) n).re := by
    intro n
    have ha : fourierCoeffOn hT (fun t ↦ (((f + g) t : ℝ) : ℂ)) n =
        fourierCoeffOn hT (fun t ↦ (f t : ℂ)) n + fourierCoeffOn hT (fun t ↦ (g t : ℂ)) n := by
      have hfn : (fun t ↦ (((f + g) t : ℝ) : ℂ)) = fun t ↦ (f t : ℂ) + (g t : ℂ) := by
        ext t; simp [Pi.add_apply]
      rw [hfn, TauCeti.fourierCoeffOn_add hT hfc_int hgc_int n]
    have hs : fourierCoeffOn hT (fun t ↦ (((f - g) t : ℝ) : ℂ)) n =
        fourierCoeffOn hT (fun t ↦ (f t : ℂ)) n - fourierCoeffOn hT (fun t ↦ (g t : ℂ)) n := by
      have hfn : (fun t ↦ (((f - g) t : ℝ) : ℂ)) = fun t ↦ (f t : ℂ) - (g t : ℂ) := by
        ext t; simp [Pi.sub_apply]
      rw [hfn, TauCeti.fourierCoeffOn_sub hT hfc_int hgc_int n]
    rw [ha, hs]
    set z := fourierCoeffOn hT (fun t ↦ (f t : ℂ)) n
    set w := fourierCoeffOn hT (fun t ↦ (g t : ℂ)) n
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have hlim : (1 / 4 : ℝ) *
      (((T - 0)⁻¹ • ∫ t in (0 : ℝ)..T, ‖(((f + g) t : ℝ) : ℂ)‖ ^ 2) -
        ((T - 0)⁻¹ • ∫ t in (0 : ℝ)..T, ‖(((f - g) t : ℝ) : ℂ)‖ ^ 2)) =
      timeAverage T (fun t ↦ f t * g t) := by
    simp only [sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Pi.add_apply, Pi.sub_apply]
    have h1 : IntervalIntegrable (fun t ↦ (f t + g t) ^ 2) volume 0 T :=
      ((hf.add hg).pow 2).intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun t ↦ (f t - g t) ^ 2) volume 0 T :=
      ((hf.sub hg).pow 2).intervalIntegrable 0 T
    have hsub_int : T⁻¹ * (∫ t in (0 : ℝ)..T, (f t + g t) ^ 2) -
        T⁻¹ * (∫ t in (0 : ℝ)..T, (f t - g t) ^ 2) =
        T⁻¹ * ∫ t in (0 : ℝ)..T, ((f t + g t) ^ 2 - (f t - g t) ^ 2) := by
      rw [← mul_sub, ← intervalIntegral.integral_sub h1 h2]
    have hmul_int : (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..T, ((f t + g t) ^ 2 - (f t - g t) ^ 2)) =
        ∫ t in (0 : ℝ)..T, f t * g t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [hsub_int, timeAverage_real_eq, ← mul_assoc, mul_comm (1 / 4 : ℝ) T⁻¹, mul_assoc, hmul_int,
      one_div]
  rw [hlim] at hdiff
  exact hdiff.congr_fun fun n ↦ (hterm n).symm

private lemma hasSum_pnat_of_hasSum_int_even_zero {a : ℤ → ℝ} {L : ℝ}
    (ha : HasSum a L) (h0 : a 0 = 0) (heven : ∀ n : ℤ, a (-n) = a n) :
    HasSum (fun k : ℕ+ ↦ 2 * a (k : ℤ)) L := by
  let S : Set ℤ := {n : ℤ | n ≠ 0}
  have hsub : HasSum (a ∘ (Subtype.val : S → ℤ)) L := by
    rw [hasSum_subtype_iff_of_support_subset]
    · exact ha
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      exact fun h ↦ hn (h ▸ h0)
  let e : ℕ+ ⊕ ℕ+ ≃ S :=
    { toFun := Sum.elim (fun k ↦ ⟨(k : ℤ), by change (k : ℤ) ≠ 0; positivity⟩)
        (fun k ↦ ⟨-(k : ℤ), by change -(k : ℤ) ≠ 0; exact neg_ne_zero.2 (by positivity)⟩)
      invFun := fun x ↦
        if hx : 0 < x.1 then
          Sum.inl (⟨x.1.toNat, Int.pos_iff_toNat_pos.1 hx⟩ : ℕ+)
        else
          Sum.inr (⟨(-x.1).toNat, Int.pos_iff_toNat_pos.1
            (by have : x.1 ≠ 0 := x.2; omega)⟩ : ℕ+)
      left_inv := fun s ↦ by
        cases s with
        | inl k =>
          have hk : (0 : ℤ) < (k : ℤ) := by positivity
          simp only [Sum.elim_inl, hk, ↓reduceDIte]
          congr 1
        | inr k =>
          have hk : ¬ ((0 : ℤ) < -(k : ℤ)) := by omega
          simp only [Sum.elim_inr, hk, ↓reduceDIte, neg_neg]
          congr 1
      right_inv := fun x ↦ by
        by_cases hx : 0 < x.1
        · simp only [hx, ↓reduceDIte]
          ext
          exact Int.toNat_of_nonneg hx.le
        · simp only [hx, ↓reduceDIte]
          ext
          have hneg : 0 ≤ -x.1 := by have : x.1 ≠ 0 := x.2; omega
          change -(((-x.1).toNat : ℕ) : ℤ) = x.1
          rw [Int.toNat_of_nonneg hneg, neg_neg] }
  have hsum_equiv : HasSum (fun s : ℕ+ ⊕ ℕ+ ↦ a (e s).1) L :=
    (Equiv.hasSum_iff e).2 hsub
  have hsum_pos : Summable (fun k : ℕ+ ↦ a (k : ℤ)) :=
    hsum_equiv.summable.comp_injective Sum.inl_injective
  have hsum_neg : Summable (fun k : ℕ+ ↦ a (-(k : ℤ))) :=
    hsum_equiv.summable.comp_injective Sum.inr_injective
  let f₁ : ℕ+ ⊕ ℕ+ → ℝ := Sum.elim (fun k ↦ a (k : ℤ)) (fun _ ↦ 0)
  let f₂ : ℕ+ ⊕ ℕ+ → ℝ := Sum.elim (fun _ ↦ 0) (fun k ↦ a (-(k : ℤ)))
  have hf₁ : HasSum f₁ (∑' k : ℕ+, a (k : ℤ)) := by
    rw [← Function.Injective.hasSum_iff Sum.inl_injective (by
      intro s hs
      cases s with
      | inl k => exact False.elim (hs ⟨k, rfl⟩)
      | inr _ => rfl)]
    exact hsum_pos.hasSum
  have hf₂ : HasSum f₂ (∑' k : ℕ+, a (-(k : ℤ))) := by
    rw [← Function.Injective.hasSum_iff Sum.inr_injective (by
      intro s hs
      cases s with
      | inl _ => rfl
      | inr k => exact False.elim (hs ⟨k, rfl⟩))]
    exact hsum_neg.hasSum
  have hsplit : HasSum (fun s : ℕ+ ⊕ ℕ+ ↦ a (e s).1)
      ((∑' k : ℕ+, a (k : ℤ)) + ∑' k : ℕ+, a (-(k : ℤ))) := by
    refine (hf₁.add hf₂).congr_fun fun s ↦ ?_
    cases s <;> simp [f₁, f₂, e]
  have hLeq : L = (∑' k : ℕ+, a (k : ℤ)) + ∑' k : ℕ+, a (-(k : ℤ)) :=
    hsum_equiv.unique hsplit
  have hcomb : HasSum (fun k : ℕ+ ↦ a (k : ℤ) + a (-(k : ℤ))) L := by
    rw [hLeq]
    exact hsum_pos.hasSum.add hsum_neg.hasSum
  exact hcomb.congr_fun fun k ↦ by rw [heven (k : ℤ), two_mul]

/-- **Master Parseval Spectral Identity**: for any Hurwitz linear system $(A, B)$, symmetric
quadratic weight $Q$, period $T > 0$, and $T$-periodic orbit `(v, γ)` with
`IntervalIntegrable v volume 0 T`,
$$\mathrm{GOE}(v) = \sum_{k=1}^{\infty} 2\,\mathrm{Re}\!\left(\hat v_k^*
  G^*(\mathrm{i} k \omega) Q G(\mathrm{i} k \omega) \hat v_k\right),
  \qquad \omega = \frac{2\pi}{T}.$$ -/
theorem hasSum_gainOfEntrainment_quadOutput_fourier
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {T : ℝ} (hT : 0 < T) {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    HasSum
      (fun k : ℕ+ ↦
        2 * (dotProduct (star (fourierCoeffVec hT v (k : ℤ)))
          ((hermFreqGainMatrix A B Q ((k : ℝ) * (2 * Real.pi / T))).mulVec
            (fourierCoeffVec hT v (k : ℤ)))).re)
      (gainOfEntrainment A B (quadOutput Q) T v γ) := by
  let eBar : ι → ℝ := avgEquilibrium A B T v
  let η : ℝ → (ι → ℝ) := fun t ↦ γ t - eBar
  have hη_cont : Continuous η := hγ.continuous.sub continuous_const
  have hη_int : IntervalIntegrable η volume 0 T := hη_cont.intervalIntegrable 0 T
  have hη0 : ∀ p : ι, fourierCoeffVec hT η 0 p = 0 := by
    intro p
    rw [fourierCoeffVec_zero hT η hη_int p]
    have havg : timeAverage T η = 0 := by
      rw [show η = γ - fun _ ↦ eBar by rfl,
        timeAverage_sub (hγ.continuous.intervalIntegrable 0 T) intervalIntegrable_const,
        timeAverage_const hT.ne', lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγ hv,
        sub_self]
    simp [havg]
  have hpair : ∀ p q : ι,
      HasSum
        (fun k : ℕ+ ↦
          2 * (Q p q *
            (star (fourierCoeffVec hT η (k : ℤ) p) * fourierCoeffVec hT η (k : ℤ) q).re))
        (Q p q * timeAverage T (fun t ↦ η t p * η t q)) := by
    intro p q
    have hp_cont : Continuous (fun t ↦ η t p) := (continuous_apply p).comp hη_cont
    have hq_cont : Continuous (fun t ↦ η t q) := (continuous_apply q).comp hη_cont
    have hbase := hasSum_fourierCoeffOn_mul_re hT hp_cont hq_cont
    have hmul := hbase.mul_left (Q p q)
    have hfold := hasSum_pnat_of_hasSum_int_even_zero hmul
      (by simp [← fourierCoeffVec_apply, hη0 p])
      (fun n ↦ by
        have hp := congrFun (fourierCoeffVec_neg hT η n) p
        have hq := congrFun (fourierCoeffVec_neg hT η n) q
        simp only [fourierCoeffVec_apply, Pi.star_apply] at hp hq
        rw [hp, hq]
        congr 1
        simp only [Complex.star_def, Complex.conj_conj, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]
        ring)
    exact hfold
  have hsum_pq :
      HasSum
        (fun k : ℕ+ ↦
          ∑ p : ι, ∑ q : ι,
            2 * (Q p q *
              (star (fourierCoeffVec hT η (k : ℤ) p) * fourierCoeffVec hT η (k : ℤ) q).re))
        (∑ p : ι, ∑ q : ι, Q p q * timeAverage T (fun t ↦ η t p * η t q)) :=
    hasSum_sum fun p _ ↦ hasSum_sum fun q _ ↦ hpair p q
  have hlim_eq :
      (∑ p : ι, ∑ q : ι, Q p q * timeAverage T (fun t ↦ η t p * η t q)) =
        gainOfEntrainment A B (quadOutput Q) T v γ := by
    rw [cor_8_gainOfEntrainment_quadOutput_eq_integral hA hQ hT.ne' hγ hv]
    have hpt : (fun t ↦ quadOutput Q (γ t - avgEquilibrium A B T v)) =
        fun t ↦ ∑ p : ι, ∑ q : ι, Q p q * (η t p * η t q) := by
      ext t
      simp only [quadOutput_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, η, eBar]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hint_pq : ∀ p q : ι,
        IntervalIntegrable (fun t ↦ Q p q * (η t p * η t q)) volume 0 T := fun p q ↦
      (continuous_const.mul (((continuous_apply p).comp hη_cont).mul
        ((continuous_apply q).comp hη_cont))).intervalIntegrable 0 T
    rw [hpt, timeAverage_real_eq,
      intervalIntegral_finset_sum Finset.univ _ (fun p _ ↦
        intervalIntegrable_finset_sum Finset.univ _ fun q _ ↦ hint_pq p q),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ _ (fun q _ ↦ hint_pq p q), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, timeAverage_real_eq]
    ring
  rw [hlim_eq] at hsum_pq
  refine hsum_pq.congr_fun fun k ↦ ?_
  have hk_ne : (k : ℤ) ≠ 0 := by positivity
  have hηk : fourierCoeffVec hT η (k : ℤ) =
      (transferMatrix A B (Complex.I * ((k : ℝ) * (2 * Real.pi / T) : ℝ))).mulVec
        (fourierCoeffVec hT v (k : ℤ)) := by
    rw [show η = fun t ↦ γ t - eBar by rfl,
      fourierCoeffVec_sub_const_of_ne_zero hT (hγ.continuous.intervalIntegrable 0 T) eBar hk_ne,
      fourierCoeffVec_periodicOrbit hA B hT hγ hv (k : ℤ)]
    simp only [Int.cast_natCast]
  set G : Matrix ι κ ℂ := transferMatrix A B (Complex.I * ((k : ℝ) * (2 * Real.pi / T) : ℝ))
  set w : ι → ℂ := G.mulVec (fourierCoeffVec hT v (k : ℤ))
  have hquad : dotProduct (star (fourierCoeffVec hT v (k : ℤ)))
      ((hermFreqGainMatrix A B Q ((k : ℝ) * (2 * Real.pi / T))).mulVec
        (fourierCoeffVec hT v (k : ℤ))) =
      dotProduct (star w) ((Q.map Complex.ofRealHom).mulVec w) := by
    rw [hermFreqGainMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hvec : Matrix.vecMul (star (fourierCoeffVec hT v (k : ℤ))) Gᴴ = star w := by
      ext p
      simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hvec]
  have hrew : (dotProduct (star w) ((Q.map Complex.ofRealHom).mulVec w)).re =
      ∑ p : ι, ∑ q : ι, Q p q * (star (w p) * w q).re := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.re_sum, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hmul : star (w p) * ((Q p q : ℂ) * w q) = (Q p q : ℂ) * (star (w p) * w q) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hquad, hrew, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hηk]

end ParsevalMaster

/-! ### Part 4: Fourier Coefficients of Sinusoids and Infinite-Series Controls (Props 9 & 13) -/

section InfiniteHarmonics

/-- Exact Fourier coefficient of $\sin(m \omega t + \eta)$ at positive harmonic $k$ on
$[0, 2\pi/\omega]$. -/
theorem fourierCoeffOn_sin_add {ω : ℝ} (hω : 0 < ω) (m k : ℕ+) (η : ℝ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi / ω)
      (fun t ↦ (Real.sin ((m : ℝ) * ω * t + η) : ℂ)) (k : ℤ) =
      if m = k then (-Complex.I / 2) * Complex.exp (Complex.I * (η : ℂ)) else 0 := by
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  have hfun : (fun t : ℝ ↦ (Real.sin ((m : ℝ) * ω * t + η) : ℂ)) =
      fun t : ℝ ↦
        ((-Complex.I / 2) * Complex.exp (Complex.I * (η : ℂ))) *
          (fourier (m : ℤ) (t : AddCircle (2 * Real.pi / ω - 0)) : ℂ) +
        ((Complex.I / 2) * Complex.exp (-(Complex.I * (η : ℂ)))) *
          (fourier (-(m : ℤ)) (t : AddCircle (2 * Real.pi / ω - 0)) : ℂ) := by
    ext t
    rw [Complex.ofReal_sin, Complex.sin, fourier_coe_apply, fourier_coe_apply, sub_zero]
    have harg1 : 2 * ↑Real.pi * Complex.I * ↑(m : ℤ) * ↑t / ↑(2 * Real.pi / ω) =
        Complex.I * ((m : ℝ) * ω * t : ℝ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω.ne'
      push_cast
      field_simp [hpi, hωc]
    have harg2 : 2 * ↑Real.pi * Complex.I * ↑(-(m : ℤ)) * ↑t / ↑(2 * Real.pi / ω) =
        -(Complex.I * ((m : ℝ) * ω * t : ℝ)) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω.ne'
      push_cast
      field_simp [hpi, hωc]
    rw [harg1, harg2]
    have he1 : Complex.exp ((↑((m : ℝ) * ω * t + η) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (η : ℂ)) * Complex.exp (Complex.I * ((m : ℝ) * ω * t : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have he2 : Complex.exp (-(↑((m : ℝ) * ω * t + η) : ℂ) * Complex.I) =
        Complex.exp (-(Complex.I * (η : ℂ))) *
          Complex.exp (-(Complex.I * ((m : ℝ) * ω * t : ℝ))) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [he1, he2]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
  rw [hfun]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ ((-Complex.I / 2) * Complex.exp (Complex.I * (η : ℂ))) *
        (fourier (m : ℤ) (t : AddCircle (2 * Real.pi / ω - 0)) : ℂ)) volume 0 (2 * Real.pi / ω) :=
    ((continuous_const.mul ((fourier (m : ℤ)).continuous.comp
      (QuotientAddGroup.continuous_mk))).intervalIntegrable 0 _)
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ ((Complex.I / 2) * Complex.exp (-(Complex.I * (η : ℂ)))) *
        (fourier (-(m : ℤ)) (t : AddCircle (2 * Real.pi / ω - 0)) : ℂ))
      volume 0 (2 * Real.pi / ω) :=
    ((continuous_const.mul ((fourier (-(m : ℤ))).continuous.comp
      (QuotientAddGroup.continuous_mk))).intervalIntegrable 0 _)
  rw [TauCeti.fourierCoeffOn_add hT hint1 hint2 (k : ℤ),
    fourierCoeffOn_smul_complex, fourierCoeffOn_smul_complex,
    TauCeti.fourierCoeffOn_fourier hT (m : ℤ) (k : ℤ),
    TauCeti.fourierCoeffOn_fourier hT (-(m : ℤ)) (k : ℤ)]
  have hne : (k : ℤ) ≠ -(m : ℤ) := by
    have hk0 : (0 : ℤ) < (k : ℤ) := by positivity
    have hm0 : (0 : ℤ) < (m : ℤ) := by positivity
    omega
  rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
  by_cases hmk : m = k
  · subst hmk
    simp
  · have hmkz : (k : ℤ) ≠ (m : ℤ) := by
      intro h; exact hmk (Subtype.ext (Int.ofNat.inj h.symm))
    rw [Pi.single_eq_of_ne hmkz, mul_zero, ite_eq_right_iff.2 fun h ↦ absurd h hmk]

/-- Exact Fourier coefficient of $\cos(m \omega t)$ at positive harmonic $k$ on
$[0, 2\pi/\omega]$. -/
theorem fourierCoeffOn_cos {ω : ℝ} (hω : 0 < ω) (m k : ℕ+) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi / ω)
      (fun t ↦ (Real.cos ((m : ℝ) * ω * t) : ℂ)) (k : ℤ) =
      if m = k then (1 / 2 : ℂ) else 0 := by
  have h := fourierCoeffOn_sin_add hω m k (Real.pi / 2)
  have hfn : (fun t : ℝ ↦ (Real.sin ((m : ℝ) * ω * t + Real.pi / 2) : ℂ)) =
      fun t : ℝ ↦ (Real.cos ((m : ℝ) * ω * t) : ℂ) := by
    ext t; rw [Real.sin_add_pi_div_two]
  rw [hfn] at h
  rw [h]
  split_ifs
  · have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat]
      exact Complex.exp_pi_div_two_mul_I
    rw [hexp]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (-Complex.I / 2) * Complex.I = -(Complex.I * Complex.I) / 2 := by ring
      _ = 1 / 2 := by rw [hI2]; ring
  · rfl

/-- Infinite-series multi-harmonic periodic control
$v(t) = \bar v + \sum_{k=1}^{\infty} c^k \sin(k \omega t + \eta_k)$
(`main.tex`, Eq. (19), `\label{eq:multick}` for arbitrary finite or infinite
$\mathbb K \subseteq \mathbb N_{>0}$, setting $c^k = 0$ for $k \notin \mathbb K$). -/
noncomputable def infHarmonicControl (vBar : κ → ℝ) (ω : ℝ)
    (c : ℕ+ → (κ → ℝ)) (η : ℕ+ → ℝ) (t : ℝ) : κ → ℝ :=
  vBar + ∑' k : ℕ+, Real.sin ((k : ℝ) * ω * t + η k) • c k

theorem infHarmonicControl_def (vBar : κ → ℝ) (ω : ℝ)
    (c : ℕ+ → (κ → ℝ)) (η : ℕ+ → ℝ) (t : ℝ) :
    infHarmonicControl vBar ω c η t =
      vBar + ∑' k : ℕ+, Real.sin ((k : ℝ) * ω * t + η k) • c k := by
  rfl

/-- Under $\sum_{k=1}^\infty \|c^k\| < \infty$, `infHarmonicControl` is continuous. -/
theorem continuous_infHarmonicControl [Fintype κ] (vBar : κ → ℝ) (ω : ℝ)
    {c : ℕ+ → (κ → ℝ)} (hc : Summable (fun k : ℕ+ ↦ ‖c k‖)) (η : ℕ+ → ℝ) :
    Continuous (infHarmonicControl vBar ω c η) := by
  have hsum : Continuous (fun t : ℝ ↦ ∑' k : ℕ+, Real.sin ((k : ℝ) * ω * t + η k) • c k) := by
    refine continuous_tsum (fun k ↦ ?_) hc (fun k t ↦ ?_)
    · exact (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).add continuous_const)).smul continuous_const
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  exact continuous_const.add hsum

/-- `infHarmonicControl` is $(2\pi/\omega)$-periodic for $\omega > 0$. -/
theorem periodic_infHarmonicControl (vBar : κ → ℝ) {ω : ℝ} (hω : 0 < ω)
    (c : ℕ+ → (κ → ℝ)) (η : ℕ+ → ℝ) :
    Function.Periodic (infHarmonicControl vBar ω c η) (2 * Real.pi / ω) := by
  intro t
  simp only [infHarmonicControl_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have harg : (k : ℝ) * ω * (t + 2 * Real.pi / ω) + η k =
      ((k : ℝ) * ω * t + η k) + (k : ℤ) * (2 * Real.pi) := by
    push_cast
    field_simp [hω.ne']
    ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Coordinatewise evaluation of `infHarmonicControl` when $\sum \|c^k\| < \infty$. -/
theorem infHarmonicControl_apply [Fintype κ] (vBar : κ → ℝ) (ω : ℝ)
    {c : ℕ+ → (κ → ℝ)} (hc : Summable (fun k : ℕ+ ↦ ‖c k‖)) (η : ℕ+ → ℝ) (t : ℝ) (j : κ) :
    infHarmonicControl vBar ω c η t j =
      vBar j + ∑' k : ℕ+, Real.sin ((k : ℝ) * ω * t + η k) * c k j := by
  rw [infHarmonicControl_def, Pi.add_apply]
  congr 1
  have hsumm : Summable (fun k : ℕ+ ↦ Real.sin ((k : ℝ) * ω * t + η k) • c k) := by
    refine Summable.of_norm_bounded hc fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  exact (ContinuousLinearMap.proj (R := ℝ) j).map_tsum hsumm

/-- Existence and uniqueness of the entrained $(2\pi/\omega)$-periodic orbit for
`infHarmonicControl` under $\sum \|c^k\| < \infty$. -/
theorem existsUnique_isPeriodicOrbit_infHarmonicControl [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) {ω : ℝ} (hω : 0 < ω)
    {c : ℕ+ → (κ → ℝ)} (hc : Summable (fun k : ℕ+ ↦ ‖c k‖)) (η : ℕ+ → ℝ) :
    ∃! γ : ℝ → (ι → ℝ),
      IsPeriodicOrbit A B (2 * Real.pi / ω) (infHarmonicControl vBar ω c η) γ :=
  existsUnique_isPeriodicOrbit_of_isHurwitzStable hA B (by positivity)
    (continuous_infHarmonicControl vBar ω hc η) (periodic_infHarmonicControl vBar hω c η)

/-- Exact positive-harmonic Fourier coefficient of `infHarmonicControl`. -/
theorem fourierCoeffVec_infHarmonicControl [Fintype κ]
    (vBar : κ → ℝ) {ω : ℝ} (hω : 0 < ω)
    {c : ℕ+ → (κ → ℝ)} (hc : Summable (fun k : ℕ+ ↦ ‖c k‖)) (η : ℕ+ → ℝ) (k : ℕ+) :
    fourierCoeffVec (by positivity : (0 : ℝ) < 2 * Real.pi / ω)
      (infHarmonicControl vBar ω c η) (k : ℤ) =
      ((-Complex.I / 2) * Complex.exp (Complex.I * (η k : ℂ))) •
        (fun j ↦ (c k j : ℂ)) := by
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  ext j
  rw [fourierCoeffVec_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord : (fun t : ℝ ↦ (infHarmonicControl vBar ω c η t j : ℂ)) =
      fun t : ℝ ↦ (vBar j : ℂ) +
        ∑' m : ℕ+, (Real.sin ((m : ℝ) * ω * t + η m) : ℂ) * (c m j : ℂ) := by
    ext t
    rw [infHarmonicControl_apply vBar ω hc η t j, Complex.ofReal_add]
    congr 1
    have hsumm : Summable (fun m : ℕ+ ↦ Real.sin ((m : ℝ) * ω * t + η m) * c m j) := by
      refine Summable.of_norm_bounded hc fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.sin ((m : ℝ) * ω * t + η m)| * |c m j|
          ≤ 1 * ‖c m‖ := mul_le_mul (Real.abs_sin_le_one _)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (c m) j) (abs_nonneg _) zero_le_one
        _ = ‖c m‖ := one_mul _
    change Complex.ofRealCLM (∑' m : ℕ+, Real.sin ((m : ℝ) * ω * t + η m) * c m j) = _
    rw [Complex.ofRealCLM.map_tsum hsumm]
    exact tsum_congr fun m ↦ by simp
  rw [hcoord]
  have htsum_cont : Continuous
      (fun t : ℝ ↦ ∑' m : ℕ+, (Real.sin ((m : ℝ) * ω * t + η m) : ℂ) * (c m j : ℂ)) := by
    refine continuous_tsum (fun m ↦ ?_) hc (fun m t ↦ ?_)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).add continuous_const))).mul continuous_const
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |Real.sin ((m : ℝ) * ω * t + η m)| * |c m j|
          ≤ 1 * ‖c m‖ := mul_le_mul (Real.abs_sin_le_one _)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (c m) j) (abs_nonneg _) zero_le_one
        _ = ‖c m‖ := one_mul _
  rw [TauCeti.fourierCoeffOn_add hT intervalIntegrable_const
    (htsum_cont.intervalIntegrable 0 _) (k : ℤ),
    fourierCoeffOn_const_of_ne_zero hT (vBar j : ℂ) (by positivity), zero_add]
  rw [fourierCoeffOn_eq_integral, sub_zero,
    intervalIntegral.integral_of_le hT.le]
  let F : ℕ+ → ℝ → ℂ := fun m t ↦
    fourier (-(k : ℤ)) (t : AddCircle (2 * Real.pi / ω)) •
      ((Real.sin ((m : ℝ) * ω * t + η m) : ℂ) * (c m j : ℂ))
  have hF_sum_eq : ∀ t : ℝ,
      fourier (-(k : ℤ)) (t : AddCircle (2 * Real.pi / ω)) •
        (∑' m : ℕ+, (Real.sin ((m : ℝ) * ω * t + η m) : ℂ) * (c m j : ℂ)) =
        ∑' m : ℕ+, F m t := by
    intro t
    have hsumm : Summable
        (fun m : ℕ+ ↦ (Real.sin ((m : ℝ) * ω * t + η m) : ℂ) * (c m j : ℂ)) := by
      refine Summable.of_norm_bounded hc fun m ↦ ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |Real.sin ((m : ℝ) * ω * t + η m)| * |c m j|
          ≤ 1 * ‖c m‖ := mul_le_mul (Real.abs_sin_le_one _)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (c m) j) (abs_nonneg _) zero_le_one
        _ = ‖c m‖ := one_mul _
    exact (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (fourier (-(k : ℤ)) (t : AddCircle (2 * Real.pi / ω)) : ℂ)).map_tsum hsumm |> fun h ↦ by
        simpa [F, smul_eq_mul, mul_comm] using h
  simp_rw [hF_sum_eq]
  have hF_int : ∀ m : ℕ+, Integrable (F m) (volume.restrict (Ioc 0 (2 * Real.pi / ω))) := by
    intro m
    have hcont : Continuous (F m) :=
      ((fourier (-(k : ℤ))).continuous.comp QuotientAddGroup.continuous_mk).smul
        ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
          ((continuous_const.mul continuous_id).add continuous_const))).mul continuous_const)
    exact hcont.integrableOn_Ioc
  have hF_norm_sum : Summable
      (fun m : ℕ+ ↦ ∫ t in Ioc (0 : ℝ) (2 * Real.pi / ω), ‖F m t‖) := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (hc.mul_left (2 * Real.pi / ω))
    have hle : ∀ t ∈ Ioc (0 : ℝ) (2 * Real.pi / ω), ‖F m t‖ ≤ ‖c m‖ := by
      intro t _
      have hnorm : ‖F m t‖ = |Real.sin ((m : ℝ) * ω * t + η m)| * |c m j| := by
        have h1 : ‖(fourier (-(k : ℤ)) (t : AddCircle (2 * Real.pi / ω)) : ℂ)‖ = 1 :=
          Circle.norm_coe _
        simp only [F, smul_eq_mul, norm_mul, h1, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
      rw [hnorm]
      calc |Real.sin ((m : ℝ) * ω * t + η m)| * |c m j|
          ≤ 1 * ‖c m‖ := mul_le_mul (Real.abs_sin_le_one _)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (c m) j) (abs_nonneg _) zero_le_one
        _ = ‖c m‖ := one_mul _
    calc ∫ t in Ioc (0 : ℝ) (2 * Real.pi / ω), ‖F m t‖
        ≤ ∫ _ in Ioc (0 : ℝ) (2 * Real.pi / ω), ‖c m‖ :=
          setIntegral_mono_on (hF_int m).norm (integrableOn_const measure_Ioc_lt_top.ne)
            measurableSet_Ioc hle
      _ = (2 * Real.pi / ω) * ‖c m‖ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT.le]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have htsum_smul : (1 / (2 * Real.pi / ω) : ℝ) •
      (∑' m : ℕ+, ∫ t in Ioc (0 : ℝ) (2 * Real.pi / ω), F m t) =
      ∑' m : ℕ+, (1 / (2 * Real.pi / ω) : ℝ) • ∫ t in Ioc (0 : ℝ) (2 * Real.pi / ω), F m t := by
    have hsumm_int : Summable (fun m : ℕ+ ↦ ∫ t in Ioc (0 : ℝ) (2 * Real.pi / ω), F m t) :=
      Summable.of_norm_bounded hF_norm_sum fun m ↦ norm_integral_le_integral_norm _
    exact (hsumm_int.tsum_const_smul (1 / (2 * Real.pi / ω) : ℝ)).symm
  rw [htsum_smul]
  have hterm : ∀ m : ℕ+,
      (1 / (2 * Real.pi / ω) : ℝ) • ∫ t in Ioc (0 : ℝ) (2 * Real.pi / ω), F m t =
        if m = k then ((-Complex.I / 2) * Complex.exp (Complex.I * (η k : ℂ))) * (c k j : ℂ)
        else 0 := by
    intro m
    have heq : (1 / (2 * Real.pi / ω) : ℝ) • ∫ t in Ioc (0 : ℝ) (2 * Real.pi / ω), F m t =
        fourierCoeffOn hT
          (fun t ↦ (c m j : ℂ) * (Real.sin ((m : ℝ) * ω * t + η m) : ℂ)) (k : ℤ) := by
      rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hT.le]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      simp [F, mul_comm]
    rw [heq, fourierCoeffOn_smul_complex, fourierCoeffOn_sin_add hω m k (η m)]
    split_ifs with hmk
    · subst hmk; ring
    · simp
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- **Proposition 9 (infinite-series `HasSum` form, Eqs. (19)–(20))**:
for an infinite multi-harmonic control $v(t) = \bar v + \sum_{k=1}^{\infty} c^k \sin(k\omega t +
\eta_k)$ with $\sum_{k=1}^{\infty} \|c^k\| < \infty$ and its entrained $(2\pi/\omega)$-periodic
orbit $\gamma$,
$$\mathrm{GOE}(v) = \sum_{k=1}^{\infty} \frac{1}{2} (c^k)^\top
  \mathrm{Re}\!\left(G^*(\mathrm{i}k\omega) Q G(\mathrm{i}k\omega)\right) c^k.$$ -/
theorem prop_9_hasSum_gainOfEntrainment_infHarmonicControl
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (vBar : κ → ℝ) {ω : ℝ} (hω : 0 < ω)
    {c : ℕ+ → (κ → ℝ)} (hc : Summable (fun k : ℕ+ ↦ ‖c k‖)) (η : ℕ+ → ℝ)
    {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B (2 * Real.pi / ω) (infHarmonicControl vBar ω c η) γ) :
    HasSum
      (fun k : ℕ+ ↦
        (1 / 2 : ℝ) * dotProduct (c k)
          ((freqGainMatrix A B Q ((k : ℝ) * ω)).mulVec (c k)))
      (gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
        (infHarmonicControl vBar ω c η) γ) := by
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  have hv_int : IntervalIntegrable (infHarmonicControl vBar ω c η) volume 0 (2 * Real.pi / ω) :=
    (continuous_infHarmonicControl vBar ω hc η).intervalIntegrable 0 _
  have hparseval := hasSum_gainOfEntrainment_quadOutput_fourier hA B hQ hT hγ hv_int
  refine hparseval.congr_fun fun k ↦ ?_
  have hfreq : (k : ℝ) * (2 * Real.pi / (2 * Real.pi / ω)) = (k : ℝ) * ω := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hω.ne', hpi]
  rw [hfreq, fourierCoeffVec_infHarmonicControl vBar hω hc η k]
  set α : ℂ := (-Complex.I / 2) * Complex.exp (Complex.I * (η k : ℂ))
  set M : Matrix κ κ ℂ := hermFreqGainMatrix A B Q ((k : ℝ) * ω)
  have hα : star α * α = ((1 / 4 : ℝ) : ℂ) := by
    have hconj : star α = (Complex.I / 2) * Complex.exp (-(Complex.I * (η k : ℂ))) := by
      simp only [α, star_mul', Complex.star_def, map_div₀, map_neg, Complex.conj_I, map_ofNat,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, neg_neg]
      rw [neg_mul, mul_comm]
    rw [hconj]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hexp :
        Complex.exp (-(Complex.I * (η k : ℂ))) * Complex.exp (Complex.I * (η k : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc (Complex.I / 2) * Complex.exp (-(Complex.I * ↑(η k))) *
          ((-Complex.I / 2) * Complex.exp (Complex.I * ↑(η k)))
        = (Complex.exp (-(Complex.I * ↑(η k))) * Complex.exp (Complex.I * ↑(η k))) *
            (-(Complex.I * Complex.I) / 4) := by ring
      _ = ((1 / 4 : ℝ) : ℂ) := by rw [hexp, hI2]; norm_num
  have hdot : dotProduct (star (α • fun j ↦ (c k j : ℂ)))
      (M.mulVec (α • fun j ↦ (c k j : ℂ))) =
      ((1 / 4 : ℝ) : ℂ) * dotProduct (fun j ↦ (c k j : ℂ)) (M.mulVec (fun j ↦ (c k j : ℂ))) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_smul,
      mul_comm α (star α), hα, smul_eq_mul]
    congr 2
    ext j
    simp
  rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre : (dotProduct (fun j ↦ (c k j : ℂ)) (M.mulVec (fun j ↦ (c k j : ℂ)))).re =
      dotProduct (c k) ((freqGainMatrix A B Q ((k : ℝ) * ω)).mulVec (c k)) := by
    rw [← complexMatrixRe_hermFreqGainMatrix A B Q ((k : ℝ) * ω)]
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, complexMatrixRe_apply, M]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 : (c k p : ℂ) * (M p q * (c k q : ℂ)) = ((c k p * c k q : ℝ) : ℂ) * M p q := by
      push_cast; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hre]
  ring

/-- **Proposition 9 (infinite-series `tsum` form, Eqs. (19)–(20))**. -/
theorem prop_9_gainOfEntrainment_infHarmonicControl
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (vBar : κ → ℝ) {ω : ℝ} (hω : 0 < ω)
    {c : ℕ+ → (κ → ℝ)} (hc : Summable (fun k : ℕ+ ↦ ‖c k‖)) (η : ℕ+ → ℝ)
    {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B (2 * Real.pi / ω) (infHarmonicControl vBar ω c η) γ) :
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (infHarmonicControl vBar ω c η) γ =
      (1 / 2 : ℝ) * ∑' k : ℕ+,
        dotProduct (c k) ((freqGainMatrix A B Q ((k : ℝ) * ω)).mulVec (c k)) := by
  have hsum := prop_9_hasSum_gainOfEntrainment_infHarmonicControl hA B hQ vBar hω hc η hγ
  rw [← hsum.tsum_eq, tsum_mul_left]

private lemma summable_dotProduct_of_summable_norm [Fintype κ]
    {c : ℕ+ → (κ → ℝ)} (hc : Summable (fun k : ℕ+ ↦ ‖c k‖)) :
    Summable (fun k : ℕ+ ↦ dotProduct (c k) (c k)) := by
  have hsq : Summable (fun k : ℕ+ ↦ ‖c k‖ ^ 2) := by
    have h0 : Tendsto (fun k : ℕ+ ↦ ‖c k‖) cofinite (𝓝 0) := hc.tendsto_cofinite_zero
    have hev : ∀ᶠ k : ℕ+ in cofinite, ‖c k‖ ≤ 1 :=
      h0.eventually (Iic_mem_nhds zero_lt_one)
    refine Summable.of_norm_bounded_eventually (g := fun k : ℕ+ ↦ ‖c k‖) hc ?_
    filter_upwards [hev] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖c k‖))]
    nlinarith [norm_nonneg (c k)]
  refine Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (c k j))
    (fun k ↦ ?_) (hsq.mul_left (Fintype.card κ : ℝ))
  calc dotProduct (c k) (c k)
      = ∑ j : κ, (c k j) ^ 2 := by
        simp [dotProduct, sq]
    _ ≤ ∑ _j : κ, ‖c k‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have h1 : |c k j| ≤ ‖c k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (c k) j
        nlinarith [sq_abs (c k j), abs_nonneg (c k j)]
    _ = (Fintype.card κ : ℝ) * ‖c k‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Proposition 13 (infinite-series energy upper bound)**:
for any infinite multi-harmonic control Eq. (19) with $\sum \|c^k\| < \infty$ and energy
$\sum_{k=1}^{\infty} (c^k)^\top c^k \le 1$, if $x^\top H(s) x \le M x^\top x$ for all $s > 0$,
then $\mathrm{GOE}(v) \le \frac{1}{2} \max(M, 0)$. -/
theorem prop_13_inf_gainOfEntrainment_le_of_energy_constraint
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {M : ℝ} (hM : ∀ (s : ℝ), 0 < s → ∀ x : κ → ℝ,
      dotProduct x ((freqGainMatrix A B Q s).mulVec x) ≤ M * dotProduct x x)
    (vBar : κ → ℝ) {ω : ℝ} (hω : 0 < ω)
    {c : ℕ+ → (κ → ℝ)} (hc : Summable (fun k : ℕ+ ↦ ‖c k‖)) (η : ℕ+ → ℝ)
    {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B (2 * Real.pi / ω) (infHarmonicControl vBar ω c η) γ)
    (henergy : ∑' k : ℕ+, dotProduct (c k) (c k) ≤ 1) :
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (infHarmonicControl vBar ω c η) γ ≤ (1 / 2 : ℝ) * max M 0 := by
  have hsum := prop_9_hasSum_gainOfEntrainment_infHarmonicControl hA B hQ vBar hω hc η hγ
  have hdot_sum : Summable (fun k : ℕ+ ↦ dotProduct (c k) (c k)) :=
    summable_dotProduct_of_summable_norm hc
  have hbound_sum : HasSum (fun k : ℕ+ ↦ (1 / 2 : ℝ) * (max M 0 * dotProduct (c k) (c k)))
      ((1 / 2 : ℝ) * (max M 0 * ∑' k : ℕ+, dotProduct (c k) (c k))) :=
    (hdot_sum.hasSum.mul_left (max M 0)).mul_left (1 / 2 : ℝ)
  have hle : gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (infHarmonicControl vBar ω c η) γ ≤
      (1 / 2 : ℝ) * (max M 0 * ∑' k : ℕ+, dotProduct (c k) (c k)) := by
    refine hasSum_le (fun k ↦ ?_) hsum hbound_sum
    have hkw : 0 < (k : ℝ) * ω := mul_pos (Nat.cast_pos.2 k.2) hω
    have hdot_nn : 0 ≤ dotProduct (c k) (c k) :=
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (c k j)
    have h1 := hM ((k : ℝ) * ω) hkw (c k)
    have h2 : M * dotProduct (c k) (c k) ≤ max M 0 * dotProduct (c k) (c k) :=
      mul_le_mul_of_nonneg_right (le_max_left M 0) hdot_nn
    linarith
  have hmul : max M 0 * ∑' k : ℕ+, dotProduct (c k) (c k) ≤ max M 0 := by
    calc max M 0 * ∑' k : ℕ+, dotProduct (c k) (c k)
        ≤ max M 0 * 1 := mul_le_mul_of_nonneg_left henergy (le_max_right M 0)
      _ = max M 0 := mul_one _
  linarith

/-- **Proposition 13 (infinite-series combined eigenvalue-maximizer form,
`main.tex`, lines 1277–1295)**: assuming $\omega^* > 0$ maximizes $\lambda_{\max}(H(\omega))$
over $\omega > 0$,
1. if $\lambda_{\max}(H(\omega^*)) > 0$, the single-harmonic control
   $v^*(t) = \bar v + q^*\sin(\omega^* t)$ achieves $\frac{1}{2}\lambda_{\max}(H(\omega^*))$ and
   maximizes $\mathrm{GOE}(v)$ over all energy-constrained infinite-series controls Eq. (19);
2. if $\lambda_{\max}(H(\omega^*)) \le 0$, the constant control $u(t) \equiv \bar v$ maximizes
   $\mathrm{GOE}(v)$ over all energy-constrained infinite-series controls Eq. (19). -/
theorem prop_13_inf_optimal_of_isMaxOn_eigenvalues
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {ωStar : ℝ} (hωStar : 0 < ωStar)
    (hmax : ∀ ω : ℝ, 0 < ω →
      (isHermitian_freqGainMatrix A B hQ ω).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
        (isHermitian_freqGainMatrix A B hQ ωStar).eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    (vBar : κ → ℝ) :
    let lamStar := (isHermitian_freqGainMatrix A B hQ ωStar).eigenvalues₀ ⟨0, Fintype.card_pos⟩
    (0 < lamStar →
      ∃ qStar : κ → ℝ,
        dotProduct qStar qStar = 1 ∧
        (freqGainMatrix A B Q ωStar).mulVec qStar = lamStar • qStar ∧
        gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ωStar)
          (harmonicControl vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))
          (harmonicOrbit A B vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0)) =
          (1 / 2 : ℝ) * lamStar ∧
        ∀ (ω : ℝ) (_ : 0 < ω) (c : ℕ+ → (κ → ℝ)) (_ : Summable (fun k : ℕ+ ↦ ‖c k‖))
          (η : ℕ+ → ℝ) (γ : ℝ → (ι → ℝ)),
          IsPeriodicOrbit A B (2 * Real.pi / ω) (infHarmonicControl vBar ω c η) γ →
          ∑' k : ℕ+, dotProduct (c k) (c k) ≤ 1 →
          gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
            (infHarmonicControl vBar ω c η) γ ≤
          gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ωStar)
            (harmonicControl vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))
            (harmonicOrbit A B vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))) ∧
    (lamStar ≤ 0 →
      ∀ (ω : ℝ) (_ : 0 < ω) (c : ℕ+ → (κ → ℝ)) (_ : Summable (fun k : ℕ+ ↦ ‖c k‖))
        (η : ℕ+ → ℝ) (γ : ℝ → (ι → ℝ)),
        IsPeriodicOrbit A B (2 * Real.pi / ω) (infHarmonicControl vBar ω c η) γ →
        ∑' k : ℕ+, dotProduct (c k) (c k) ≤ 1 →
        gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
          (infHarmonicControl vBar ω c η) γ ≤
        gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
          (fun _ ↦ vBar) (fun _ ↦ equilibrium A B vBar)) := by
  intro lamStar
  obtain ⟨qStar, hq_norm, hq_eig, hbound⟩ :=
    exists_maxEigenpair_freqGainMatrix A B hQ hmax
  refine ⟨fun hpos ↦ ?_, fun hnonpos ω hω c hc η γ hγ henergy ↦ ?_⟩
  · obtain ⟨_, hval, _⟩ :=
      prop_13_optimal_singleHarmonic_of_pos hA B hQ hωStar hpos hq_norm hq_eig hbound vBar
    refine ⟨qStar, hq_norm, hq_eig, hval, fun ω hω c hc η γ hγ henergy ↦ ?_⟩
    rw [hval]
    have hle := prop_13_inf_gainOfEntrainment_le_of_energy_constraint
      hA B hQ hbound vBar hω hc η hγ henergy
    rwa [max_eq_left hpos.le] at hle
  · have hT : 2 * Real.pi / ω ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω.ne'
    rw [gainOfEntrainment_const hT]
    have hle := prop_13_inf_gainOfEntrainment_le_of_energy_constraint
      hA B hQ hbound vBar hω hc η hγ henergy
    rwa [max_eq_right hnonpos, mul_zero] at hle

end InfiniteHarmonics

/-! ### Part 5: General Periodic Example 10 and Remark 5 -/

section Example10General

/-- **Example 10 & Remark 5 (arbitrary periodic controls, nonnegativity)**:
for the controllable 2D SISO system $A = \mathrm{diag}(-1,-2)$, $B = [1,1]^\top$ with indefinite
quadratic output $Q = \mathrm{diag}(1,-1)$, $\mathrm{GOE}(v) \ge 0$ for **every** $T$-periodic
control $v$ (`IntervalIntegrable v volume 0 T`). -/
theorem example_10_general_periodic_gainOfEntrainment_nonneg
    {T : ℝ} (hT : 0 < T) {v : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin 2 → ℝ)}
    (hγ : IsPeriodicOrbit example10A example10B T v γ)
    (hv : IntervalIntegrable v volume 0 T) :
    0 ≤ gainOfEntrainment example10A example10B (quadOutput example10Q) T v γ := by
  have hQ : example10Q.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example10Q_def]
  have hsum := hasSum_gainOfEntrainment_quadOutput_fourier
    isHurwitzStable_example10A example10B hQ hT hγ hv
  refine hsum.nonneg fun k ↦ ?_
  have hH_psd : (hermFreqGainMatrix example10A example10B example10Q
      ((k : ℝ) * (2 * Real.pi / T))).PosSemidef := by
    rw [posSemidef_hermFreqGainMatrix_iff_freqGainMatrix_fin_one
      example10A example10B hQ _, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_freqGainMatrix example10A example10B hQ _, fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, freqGainMatrix_example10]
    have hpos : (0 : ℝ) ≤ 3 / ((1 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2) *
        (4 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2)) := by positivity
    nlinarith [sq_nonneg (x 0)]
  have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hH_psd).2
    (fourierCoeffVec hT v (k : ℤ))
  have hre : 0 ≤ (dotProduct (star (fourierCoeffVec hT v (k : ℤ)))
      ((hermFreqGainMatrix example10A example10B example10Q
        ((k : ℝ) * (2 * Real.pi / T))).mulVec (fourierCoeffVec hT v (k : ℤ)))).re :=
    (Complex.le_def.1 hdot).1
  linarith

/-- **Example 10 & Remark 5 (arbitrary periodic controls, strict positivity)**:
for the controllable 2D SISO system $A = \mathrm{diag}(-1,-2)$, $B = [1,1]^\top$ with indefinite
quadratic output $Q = \mathrm{diag}(1,-1)$, $\mathrm{GOE}(v) > 0$ for **every** $T$-periodic
control $v$ (`IntervalIntegrable v volume 0 T`) whose entrained periodic orbit $\gamma$ is
nonconstant. -/
theorem example_10_general_periodic_gainOfEntrainment_pos
    {T : ℝ} (hT : 0 < T) {v : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin 2 → ℝ)}
    (hγ : IsPeriodicOrbit example10A example10B T v γ)
    (hv : IntervalIntegrable v volume 0 T)
    (hnc : ¬ ∃ c : Fin 2 → ℝ, ∀ t, γ t = c) :
    0 < gainOfEntrainment example10A example10B (quadOutput example10Q) T v γ := by
  have hQ : example10Q.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example10Q_def]
  have hnn := example_10_general_periodic_gainOfEntrainment_nonneg hT hγ hv
  rcases lt_or_eq_of_le hnn with hlt | heq0
  · exact hlt
  · exfalso
    have hsum := hasSum_gainOfEntrainment_quadOutput_fourier
      isHurwitzStable_example10A example10B hQ hT hγ hv
    rw [← heq0] at hsum
    have hterm_eq : ∀ k : ℕ+,
        2 * (dotProduct (star (fourierCoeffVec hT v (k : ℤ)))
          ((hermFreqGainMatrix example10A example10B example10Q
            ((k : ℝ) * (2 * Real.pi / T))).mulVec (fourierCoeffVec hT v (k : ℤ)))).re =
        2 * (3 / ((1 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2) *
          (4 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2))) *
          Complex.normSq (fourierCoeffVec hT v (k : ℤ) 0) := by
      intro k
      set s : ℝ := (k : ℝ) * (2 * Real.pi / T)
      have hH := isHermitian_hermFreqGainMatrix example10A example10B hQ s
      have him0 : (hermFreqGainMatrix example10A example10B example10Q s 0 0).im = 0 := by
        have hconj := congrFun (congrFun hH.eq 0) 0
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hconj
        have := congrArg Complex.im hconj
        simp only [Complex.conj_im] at this
        linarith
      have hreal : hermFreqGainMatrix example10A example10B example10Q s 0 0 =
          ((freqGainMatrix example10A example10B example10Q s 0 0 : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [← complexMatrixRe_hermFreqGainMatrix, complexMatrixRe_apply, Complex.ofReal_re]
        · simp [him0]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Complex.star_def,
        hreal, freqGainMatrix_example10]
      set z : ℂ := fourierCoeffVec hT v (k : ℤ) 0
      set r : ℝ := 3 / ((1 + s ^ 2) * (4 + s ^ 2))
      have hmul : (starRingEnd ℂ) z * ((r : ℂ) * z) = ((r * Complex.normSq z : ℝ) : ℂ) := by
        have hc : (starRingEnd ℂ) z * z = ((Complex.normSq z : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        calc (starRingEnd ℂ) z * ((r : ℂ) * z)
            = (r : ℂ) * ((starRingEnd ℂ) z * z) := by ring
          _ = ((r * Complex.normSq z : ℝ) : ℂ) := by rw [hc, Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_re]
      ring
    have hsum' := hsum.congr_fun fun k ↦ (hterm_eq k).symm
    have hterm_nn : ∀ k : ℕ+, 0 ≤
        2 * (3 / ((1 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2) *
          (4 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2))) *
          Complex.normSq (fourierCoeffVec hT v (k : ℤ) 0) := fun k ↦ by
      have h1 : (0 : ℝ) ≤ 2 * (3 / ((1 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2) *
          (4 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2))) := by positivity
      exact mul_nonneg h1 (Complex.normSq_nonneg _)
    have hv_zero_pos : ∀ k : ℕ+, fourierCoeffVec hT v (k : ℤ) = 0 := by
      intro k
      have hle : 2 * (3 / ((1 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2) *
            (4 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2))) *
            Complex.normSq (fourierCoeffVec hT v (k : ℤ) 0) ≤ 0 := by
        have := le_hasSum hsum' k fun j _ ↦ hterm_nn j
        exact this
      have heqk : 2 * (3 / ((1 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2) *
            (4 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2))) *
            Complex.normSq (fourierCoeffVec hT v (k : ℤ) 0) = 0 :=
        le_antisymm hle (hterm_nn k)
      have hcoeff_pos : (0 : ℝ) < 2 * (3 / ((1 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2) *
          (4 + ((k : ℝ) * (2 * Real.pi / T)) ^ 2))) := by positivity
      have hnsq : Complex.normSq (fourierCoeffVec hT v (k : ℤ) 0) = 0 :=
        (mul_eq_zero.1 heqk).resolve_left hcoeff_pos.ne'
      ext j
      fin_cases j
      exact Complex.normSq_eq_zero.1 hnsq
    have hv_zero_ne : ∀ n : ℤ, n ≠ 0 → fourierCoeffVec hT v n = 0 := by
      intro n hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · let k : ℕ+ := ⟨(-n).toNat, Int.pos_iff_toNat_pos.1 (neg_pos.2 hlt)⟩
        have hnk : n = -(k : ℤ) := by
          have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (neg_nonneg.2 hlt.le)
          change n = -(((-n).toNat : ℕ) : ℤ)
          linarith
        rw [hnk, fourierCoeffVec_neg, hv_zero_pos k, star_zero]
      · let k : ℕ+ := ⟨n.toNat, Int.pos_iff_toNat_pos.1 hgt⟩
        have hnk : n = (k : ℤ) := (Int.toNat_of_nonneg hgt.le).symm
        rw [hnk]
        exact hv_zero_pos k
    let eBar : Fin 2 → ℝ := avgEquilibrium example10A example10B T v
    let η : ℝ → (Fin 2 → ℝ) := fun t ↦ γ t - eBar
    have hη_cont : Continuous η := hγ.continuous.sub continuous_const
    have hη_int : IntervalIntegrable η volume 0 T := hη_cont.intervalIntegrable 0 T
    have hη_zero_coeff : ∀ (p : Fin 2) (n : ℤ),
        fourierCoeffOn hT (fun t ↦ (η t p : ℂ)) n = 0 := by
      intro p n
      rw [← fourierCoeffVec_apply]
      by_cases hn : n = 0
      · subst hn
        rw [fourierCoeffVec_zero hT η hη_int p]
        have havg : timeAverage T η = 0 := by
          rw [show η = γ - fun _ ↦ eBar by rfl,
            timeAverage_sub (hγ.continuous.intervalIntegrable 0 T) intervalIntegrable_const,
            timeAverage_const hT.ne',
            lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium isHurwitzStable_example10A hγ hv,
            sub_self]
        simp [havg]
      · rw [show η = fun t ↦ γ t - eBar by rfl,
          fourierCoeffVec_sub_const_of_ne_zero hT (hγ.continuous.intervalIntegrable 0 T) eBar hn,
          fourierCoeffVec_periodicOrbit isHurwitzStable_example10A example10B hT hγ hv n,
          hv_zero_ne n hn, Matrix.mulVec_zero, Pi.zero_apply]
    have hη_Icc : ∀ t ∈ Icc (0 : ℝ) T, γ t = eBar := by
      intro t ht
      ext p
      have hcont_p : ContinuousOn (fun τ : ℝ ↦ (η τ p : ℂ)) (Set.uIcc 0 T) :=
        (Complex.continuous_ofReal.comp ((continuous_apply p).comp hη_cont)).continuousOn
      have heq := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq hT
        (f := fun τ : ℝ ↦ (η τ p : ℂ)) (g := fun _ : ℝ ↦ (0 : ℂ))
        hcont_p continuousOn_const
        (fun n ↦ by
          rw [hη_zero_coeff p n, fourierCoeffOn_eq_integral]
          simp) ht
      have h0 : η t p = 0 := Complex.ofReal_eq_zero.1 heq
      exact sub_eq_zero.1 h0
    apply hnc
    refine ⟨eBar, fun t ↦ ?_⟩
    have hper : Function.Periodic γ T := hγ.periodic
    let m : ℤ := ⌊t / T⌋
    have hmem : t - (m : ℝ) * T ∈ Icc (0 : ℝ) T := by
      have h1 : (m : ℝ) ≤ t / T := Int.floor_le (t / T)
      have h2 : t / T < (m : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      constructor
      · have := (le_div_iff₀ hT).1 h1; linarith
      · have := (div_lt_iff₀ hT).1 h2; linarith
    have hshift : γ t = γ (t - (m : ℝ) * T) := by
      have := hper.int_mul m (t - (m : ℝ) * T)
      rw [sub_add_cancel] at this
      exact this
    rw [hshift]
    exact hη_Icc _ hmem

end Example10General

end Papers.arxiv_2606_23149

end
