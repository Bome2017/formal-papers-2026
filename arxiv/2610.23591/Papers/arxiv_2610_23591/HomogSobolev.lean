module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.LinearOperators

/-!
# Homogeneous Fractional Gradients, $\dot{W}^{s, p}$ Norms, and Smooth Leray Projection

This module formalizes the smooth fractional gradient $|\nabla|^s$, the homogeneous periodic
Sobolev norms $\|f\|_{\dot{W}^{s, p}(\mathbb{T}^d)} = \||\nabla|^s f\|_{L^p(\mathbb{T}^d)}$
(`homogWspNorm`) and their identification $\dot{W}^{s, 2} = \dot{H}^s$ (`draft_34_submission.tex`
line 423), together with the smooth Leray projection `leraySmooth` on smooth periodic vector
fields, from Section 1.2 and Section 2.1 of Niko Nikov and Leonardo Tolomeo, *"Gaussian measures
under the
Navier-Stokes and heat flows are mutually singular"*, `arXiv:2610.23591`.

## Main declarations

* `fracGradScalar`, `fracGradVec`: smooth fractional gradient $|\nabla|^s$ on periodic scalar and
  vector fields, with smoothness, Fourier multiplier identities, and the group law
  $|\nabla|^{s_1}(|\nabla|^{s_2} f) = |\nabla|^{s_1 + s_2} f$.
* `homogWspNorm`, `homogWspNorm_zero_of_mean_zero`, `homogWspNorm_two_eq_hdot_norm`: homogeneous
  periodic Sobolev norms $\dot{W}^{s, p}(\mathbb{T}^d)$ and equivalence $\dot{W}^{s, 2} =
  \dot{H}^s$ on smooth mean-zero vector fields.
* `leraySmooth`, `IsSmoothVec.leraySmooth`, `vecFourierCoeff_leraySmooth`, `ofSmooth_leraySmooth`,
  `torusDiv_leraySmooth`, `leraySmooth_idem`, `leraySmooth_eq_self_of_torusDiv_zero`: smooth
  Leray projection $\Pi$ on periodic vector fields and compatibility with `lerayProj`.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.2 (`\label{eqn:Leray proj defn}`, lines 262–268) and Section 2.1
  (`\label{lem:basics}`, line 423).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped Real InnerProductSpace ComplexConjugate Topology ENNReal ContDiff

/-! ### 1. Fourier Synthesis Helpers for Smooth Periodic Functions -/

private theorem norm_mFourier_le_one {d : ℕ} (n : Fin d → ℤ) (z : Torus d) :
    ‖mFourier n z‖ ≤ 1 := by
  calc ‖mFourier n z‖ ≤ ‖mFourier n‖ := ContinuousMap.norm_coe_le_norm (mFourier n) z
    _ = 1 := UnitAddTorus.mFourier_norm

private theorem mFourierCoeff_tsum_mFourier {d : ℕ} {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun n ↦ ‖c n‖) (m : Fin d → ℤ) :
    mFourierCoeff (fun z : Torus d ↦ ∑' n, c n * mFourier n z) m = c m := by
  classical
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [smul_eq_mul, ← tsum_mul_left]
  rw [integral_tsum]
  · have hterm : ∀ n : Fin d → ℤ,
        (∫ z : Torus d, mFourier (-m) z * (c n * mFourier n z)) =
          c n * Pi.single (M := fun _ ↦ ℂ) n 1 m := by
      intro n
      have heq : (fun z : Torus d ↦ mFourier (-m) z * (c n * mFourier n z)) =
          fun z ↦ c n * (mFourier (-m) z • mFourier n z) := by
        funext z; simp [smul_eq_mul]; ring
      rw [heq, integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    simp_rw [hterm]
    rw [tsum_eq_single m]
    · simp
    · intro n hnm; simp [hnm]
  · intro n
    exact ((mFourier (-m)).continuous.mul
      (continuous_const.mul (mFourier n).continuous)).aestronglyMeasurable
  · have hle : (fun n : Fin d → ℤ ↦ ∫⁻ z : Torus d, ‖mFourier (-m) z * (c n * mFourier n z)‖ₑ) ≤
        fun n ↦ ‖c n‖ₑ := by
      intro n
      calc (∫⁻ z : Torus d, ‖mFourier (-m) z * (c n * mFourier n z)‖ₑ)
          ≤ ∫⁻ _z : Torus d, ‖c n‖ₑ := by
            refine lintegral_mono fun z ↦ ?_
            have h1 : ‖mFourier (-m) z * (c n * mFourier n z)‖ ≤ ‖c n‖ := by
              rw [norm_mul, norm_mul]
              calc ‖mFourier (-m) z‖ * (‖c n‖ * ‖mFourier n z‖)
                  ≤ 1 * (‖c n‖ * 1) :=
                    mul_le_mul (norm_mFourier_le_one (-m) z)
                      (mul_le_mul_of_nonneg_left (norm_mFourier_le_one n z) (norm_nonneg _))
                      (by positivity) zero_le_one
                _ = ‖c n‖ := by ring
            exact eNorm_le_iff_norm_le.mpr h1
        _ = ‖c n‖ₑ := by simp
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hc)

private theorem realSmooth_of_hermitian_coeffs {d : ℕ} {c : (Fin d → ℤ) → ℂ}
    (hc : ∀ k : ℕ, Summable fun n ↦ ‖c n‖ * ‖n‖ ^ k)
    (hherm : ∀ n : Fin d → ℤ, conj (c n) = c (-n)) :
    let u : Torus d → ℝ := fun z ↦ (∑' n : Fin d → ℤ, c n * mFourier n z).re
    (∀ z : Torus d, (u z : ℂ) = ∑' n : Fin d → ℤ, c n * mFourier n z) ∧
      IsSmoothScalar u ∧
      ∀ m : Fin d → ℤ, mFourierCoeff (fun z ↦ (u z : ℂ)) m = c m := by
  intro u
  have hc0 : Summable fun n : Fin d → ℤ ↦ ‖c n‖ := by simpa using hc 0
  have hreal : ∀ z : Torus d, (u z : ℂ) = ∑' n : Fin d → ℤ, c n * mFourier n z := by
    intro z
    have hsum_z : Summable fun n : Fin d → ℤ ↦ c n * mFourier n z :=
      Summable.of_norm_bounded hc0 fun n ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_le_one n z)
    have hconj : conj (∑' n : Fin d → ℤ, c n * mFourier n z) =
        ∑' n : Fin d → ℤ, c n * mFourier n z := by
      calc conj (∑' n : Fin d → ℤ, c n * mFourier n z)
          = ∑' n : Fin d → ℤ, conj (c n * mFourier n z) :=
            Complex.conjCLE.toContinuousLinearMap.map_tsum hsum_z
        _ = ∑' n : Fin d → ℤ, c (-n) * mFourier (-n) z := by
            congr 1; funext n
            rw [map_mul, hherm n, UnitAddTorus.mFourier_neg]
        _ = ∑' n : Fin d → ℤ, c n * mFourier n z :=
            (Equiv.neg (Fin d → ℤ)).tsum_eq (fun n ↦ c n * mFourier n z)
    have him : (∑' n : Fin d → ℤ, c n * mFourier n z).im = 0 := by
      have h := congrArg Complex.im hconj
      simp only [Complex.conj_im] at h
      linarith
    exact Complex.ext rfl him.symm
  have hmem : (fun z : Torus d ↦ ∑' n : Fin d → ℤ, c n • mFourier n z) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
    TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions hc
  have hfun_eq : (fun z : Torus d ↦ (u z : ℂ)) =
      fun z ↦ ∑' n : Fin d → ℤ, c n • mFourier n z := by
    funext z; simp [hreal z, smul_eq_mul]
  refine ⟨hreal, ?_, fun m ↦ ?_⟩
  · rw [isSmoothScalar_def, hfun_eq]; exact hmem
  · rw [show (fun z : Torus d ↦ (u z : ℂ)) = fun z ↦ ∑' n, c n * mFourier n z from
      funext hreal]
    exact mFourierCoeff_tsum_mFourier hc0 m

private theorem summable_rpow_freqSq_mul_smooth_coeff {d : ℕ} (r : ℝ)
    {φ : Torus d → ℂ} (hφ : φ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) (k : ℕ) :
    Summable fun n : Fin d → ℤ ↦
      (if n = 0 then (0 : ℝ) else (freqSq n : ℝ) ^ r * ‖mFourierCoeff φ n‖) * ‖n‖ ^ k := by
  let M : ℕ := ⌈max r 0⌉₊
  have hdec := (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hφ zero_le_one
    (2 * M + k)).mul_left ((2 + (d : ℝ)) ^ M)
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_) hdec
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, zero_mul]; positivity
  · simp only [hn, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ (freqSq n : ℝ) := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn)
    have hrM : r ≤ (M : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
    have hfreq : 1 + (freqSq n : ℝ) ≤ (2 + (d : ℝ)) * (1 + 1 * ‖n‖) ^ 2 := by
      have hf := freqSq_le_card_mul_norm_pi_sq n
      nlinarith [norm_nonneg n, sq_nonneg ‖n‖]
    have hw : (freqSq n : ℝ) ^ r ≤ (2 + (d : ℝ)) ^ M * (1 + 1 * ‖n‖) ^ (2 * M) := by
      calc (freqSq n : ℝ) ^ r
          ≤ (freqSq n : ℝ) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hrM
        _ = (freqSq n : ℝ) ^ M := Real.rpow_natCast _ M
        _ ≤ (1 + (freqSq n : ℝ)) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ ≤ ((2 + (d : ℝ)) * (1 + 1 * ‖n‖) ^ 2) ^ M :=
            pow_le_pow_left₀ (by positivity) hfreq M
        _ = (2 + (d : ℝ)) ^ M * (1 + 1 * ‖n‖) ^ (2 * M) := by rw [mul_pow, ← pow_mul]
    have hnk : ‖n‖ ^ k ≤ (1 + 1 * ‖n‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg n) (by linarith [norm_nonneg n]) k
    calc (freqSq n : ℝ) ^ r * ‖mFourierCoeff φ n‖ * ‖n‖ ^ k
        = ((freqSq n : ℝ) ^ r * ‖n‖ ^ k) * ‖mFourierCoeff φ n‖ := by ring
      _ ≤ ((2 + (d : ℝ)) ^ M * (1 + 1 * ‖n‖) ^ (2 * M) * (1 + 1 * ‖n‖) ^ k) *
            ‖mFourierCoeff φ n‖ := by
          gcongr
      _ = (2 + (d : ℝ)) ^ M *
            (((1 + 1 * ‖n‖) ^ (2 * M) * (1 + 1 * ‖n‖) ^ k) * ‖mFourierCoeff φ n‖) := by ring
      _ = (2 + (d : ℝ)) ^ M * (‖mFourierCoeff φ n‖ * (1 + 1 * ‖n‖) ^ (2 * M + k)) := by
          rw [← pow_add]; ring

private theorem conj_mFourierCoeff_ofReal {d : ℕ} (φ : Torus d → ℝ) (n : Fin d → ℤ) :
    conj (mFourierCoeff (fun w ↦ (φ w : ℂ)) n) = mFourierCoeff (fun w ↦ (φ w : ℂ)) (-n) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [smul_eq_mul, UnitAddTorus.mFourier_neg]

/-! ### 2. Smooth Fractional Gradients and Homogeneous $\dot{W}^{s, p}$ Norms -/

/-- Smooth scalar fractional gradient $|\nabla|^s \varphi$ on $\mathbb{T}^d$, defined by Fourier
multiplication by $|n|^s$ on nonzero modes and $0$ on the zero mode. -/
def fracGradScalar {d : ℕ} (s : ℝ) (φ : Torus d → ℝ) : Torus d → ℝ :=
  fun z ↦
    (∑' n : Fin d → ℤ,
      (if n = 0 then 0
       else (((freqSq n : ℝ) ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff (fun w ↦ (φ w : ℂ)) n) *
        mFourier n z).re

theorem fracGradScalar_def {d : ℕ} (s : ℝ) (φ : Torus d → ℝ) :
    fracGradScalar s φ = fun z ↦
      (∑' n : Fin d → ℤ,
        (if n = 0 then 0
         else (((freqSq n : ℝ) ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff (fun w ↦ (φ w : ℂ)) n) *
          mFourier n z).re := by rfl

private theorem fracGradScalar_props {d : ℕ} (s : ℝ) {φ : Torus d → ℝ}
    (hφ : IsSmoothScalar φ) :
    (∀ z : Torus d,
      (fracGradScalar s φ z : ℂ) =
        ∑' n : Fin d → ℤ,
          (if n = 0 then 0
           else (((freqSq n : ℝ) ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff (fun w ↦ (φ w : ℂ)) n) *
            mFourier n z) ∧
    IsSmoothScalar (fracGradScalar s φ) ∧
    ∀ n : Fin d → ℤ,
      mFourierCoeff (fun z ↦ (fracGradScalar s φ z : ℂ)) n =
        if n = 0 then 0
        else (((freqSq n : ℝ) ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff (fun w ↦ (φ w : ℂ)) n := by
  refine realSmooth_of_hermitian_coeffs (fun k ↦ ?_) (fun n ↦ ?_)
  · refine (summable_rpow_freqSq_mul_smooth_coeff (s / 2) ((isSmoothScalar_def _).mp hφ) k).congr
      fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  · by_cases hn : n = 0
    · simp [hn]
    · have hnn : -n ≠ 0 := neg_ne_zero.mpr hn
      simp [hn, hnn, conj_mFourierCoeff_ofReal]

/-- Smoothness of $|\nabla|^s \varphi$ for smooth periodic scalar fields. -/
theorem IsSmoothScalar.fracGradScalar {d : ℕ} (s : ℝ) {φ : Torus d → ℝ}
    (hφ : IsSmoothScalar φ) : IsSmoothScalar (Papers.arxiv_2610_23591.fracGradScalar s φ) :=
  (fracGradScalar_props s hφ).2.1

/-- Fourier multiplier identity for `fracGradScalar` on smooth periodic scalar fields. -/
theorem mFourierCoeff_fracGradScalar {d : ℕ} (s : ℝ) {φ : Torus d → ℝ}
    (hφ : IsSmoothScalar φ) (n : Fin d → ℤ) :
    mFourierCoeff (fun z ↦ (fracGradScalar s φ z : ℂ)) n =
      if n = 0 then 0
      else (((freqSq n : ℝ) ^ (s / 2) : ℝ) : ℂ) * mFourierCoeff (fun w ↦ (φ w : ℂ)) n :=
  (fracGradScalar_props s hφ).2.2 n

/-- On smooth mean-zero scalar fields, $|\nabla|^0 \varphi = \varphi$. -/
theorem fracGradScalar_zero_of_mean_zero {d : ℕ} {φ : Torus d → ℝ}
    (hφ : IsSmoothScalar φ) (h0 : mFourierCoeff (fun w ↦ (φ w : ℂ)) 0 = 0) :
    fracGradScalar 0 φ = φ := by
  have heq : (fun z : Torus d ↦ (fracGradScalar 0 φ z : ℂ)) = fun z ↦ (φ z : ℂ) := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
      ((isSmoothScalar_def _).mp (hφ.fracGradScalar 0)) ((isSmoothScalar_def _).mp hφ) fun n ↦ ?_
    rw [mFourierCoeff_fracGradScalar 0 hφ n]
    by_cases hn : n = 0
    · subst hn; simp [h0]
    · simp [hn]
  funext z
  exact Complex.ofReal_injective (congrFun heq z)

/-- Group law $|\nabla|^{s_1} (|\nabla|^{s_2} \varphi) = |\nabla|^{s_1 + s_2} \varphi$ on smooth
periodic scalar fields. -/
theorem fracGradScalar_fracGradScalar {d : ℕ} (s₁ s₂ : ℝ) {φ : Torus d → ℝ}
    (hφ : IsSmoothScalar φ) :
    fracGradScalar s₁ (fracGradScalar s₂ φ) = fracGradScalar (s₁ + s₂) φ := by
  have heq : (fun z : Torus d ↦ (fracGradScalar s₁ (fracGradScalar s₂ φ) z : ℂ)) =
      fun z ↦ (fracGradScalar (s₁ + s₂) φ z : ℂ) := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
      ((isSmoothScalar_def _).mp ((hφ.fracGradScalar s₂).fracGradScalar s₁))
      ((isSmoothScalar_def _).mp (hφ.fracGradScalar (s₁ + s₂))) fun n ↦ ?_
    rw [mFourierCoeff_fracGradScalar s₁ (hφ.fracGradScalar s₂) n,
      mFourierCoeff_fracGradScalar s₂ hφ n, mFourierCoeff_fracGradScalar (s₁ + s₂) hφ n]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, ← mul_assoc]
      congr 1
      have hpos : (0 : ℝ) < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, add_div]
  funext z
  exact Complex.ofReal_injective (congrFun heq z)

/-- Smooth vector fractional gradient $|\nabla|^s f$ acting coordinatewise on
$f : \mathbb{T}^d \to \mathbb{R}^d$. -/
def fracGradVec {d : ℕ} (s : ℝ) (f : Torus d → Vec d) : Torus d → Vec d :=
  fun z ↦ WithLp.toLp 2 fun i ↦ fracGradScalar s (fun w ↦ f w i) z

theorem fracGradVec_def {d : ℕ} (s : ℝ) (f : Torus d → Vec d) :
    fracGradVec s f = fun z ↦ WithLp.toLp 2 fun i ↦ fracGradScalar s (fun w ↦ f w i) z := by
  rfl

@[simp]
theorem fracGradVec_apply {d : ℕ} (s : ℝ) (f : Torus d → Vec d) (z : Torus d) (i : Fin d) :
    fracGradVec s f z i = fracGradScalar s (fun w ↦ f w i) z := by rfl

/-- Smoothness of $|\nabla|^s f$ for smooth periodic vector fields. -/
theorem IsSmoothVec.fracGradVec {d : ℕ} (s : ℝ) {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    IsSmoothVec (Papers.arxiv_2610_23591.fracGradVec s f) :=
  (isSmoothVec_def _).mpr fun i ↦ ((isSmoothVec_def f).mp hf i).fracGradScalar s

/-- Fourier multiplier identity for `fracGradVec` on smooth periodic vector fields. -/
theorem vecFourierCoeff_fracGradVec {d : ℕ} (s : ℝ) {f : Torus d → Vec d}
    (hf : IsSmoothVec f) (n : Fin d → ℤ) :
    vecFourierCoeff (fracGradVec s f) n =
      if n = 0 then 0 else (((freqSq n : ℝ) ^ (s / 2) : ℝ) : ℂ) • vecFourierCoeff f n := by
  ext i
  rw [vecFourierCoeff_apply]
  change mFourierCoeff (fun z ↦ (fracGradScalar s (fun w ↦ f w i) z : ℂ)) n = _
  rw [mFourierCoeff_fracGradScalar s ((isSmoothVec_def f).mp hf i) n]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, vecFourierCoeff_apply]

@[simp]
theorem vecFourierCoeff_fracGradVec_zero {d : ℕ} (s : ℝ) {f : Torus d → Vec d}
    (hf : IsSmoothVec f) :
    vecFourierCoeff (fracGradVec s f) 0 = 0 := by
  simp [vecFourierCoeff_fracGradVec s hf]

/-- On smooth mean-zero vector fields, $|\nabla|^0 f = f$. -/
theorem fracGradVec_zero_of_mean_zero {d : ℕ} {f : Torus d → Vec d}
    (hf : IsSmoothVec f) (h0 : vecFourierCoeff f 0 = 0) :
    fracGradVec 0 f = f := by
  funext z; ext i
  have hi0 : mFourierCoeff (fun w ↦ (f w i : ℂ)) 0 = 0 := by
    simpa [vecFourierCoeff_apply] using congrArg (fun v : CVec d ↦ v i) h0
  rw [fracGradVec_apply]
  exact congrFun (fracGradScalar_zero_of_mean_zero ((isSmoothVec_def f).mp hf i) hi0) z

/-- Group law $|\nabla|^{s_1} (|\nabla|^{s_2} f) = |\nabla|^{s_1 + s_2} f$ on smooth periodic
vector fields. -/
theorem fracGradVec_fracGradVec {d : ℕ} (s₁ s₂ : ℝ) {f : Torus d → Vec d}
    (hf : IsSmoothVec f) :
    fracGradVec s₁ (fracGradVec s₂ f) = fracGradVec (s₁ + s₂) f := by
  funext z; ext i
  simp only [fracGradVec_apply]
  exact congrFun (fracGradScalar_fracGradScalar s₁ s₂ ((isSmoothVec_def f).mp hf i)) z

/-- Homogeneous periodic Sobolev norm $\|f\|_{\dot{W}^{s, p}(\mathbb{T}^d)} :=
\||\nabla|^s f\|_{L^p(\mathbb{T}^d)}$. -/
def homogWspNorm {d : ℕ} (s : ℝ) (p : ℝ≥0∞) (f : Torus d → Vec d) : ℝ :=
  (eLpNorm (fracGradVec s f) p (volume : Measure (Torus d))).toReal

theorem homogWspNorm_def {d : ℕ} (s : ℝ) (p : ℝ≥0∞) (f : Torus d → Vec d) :
    homogWspNorm s p f = (eLpNorm (fracGradVec s f) p (volume : Measure (Torus d))).toReal := by
  rfl

@[simp]
theorem homogWspNorm_nonneg {d : ℕ} (s : ℝ) (p : ℝ≥0∞) (f : Torus d → Vec d) :
    0 ≤ homogWspNorm s p f :=
  ENNReal.toReal_nonneg

/-- At $s = 0$, the homogeneous Sobolev norm of a smooth mean-zero vector field coincides with its
$L^p(\mathbb{T}^d)$ norm. -/
theorem homogWspNorm_zero_of_mean_zero {d : ℕ} (p : ℝ≥0∞) {f : Torus d → Vec d}
    (hf : IsSmoothVec f) (h0 : vecFourierCoeff f 0 = 0) :
    homogWspNorm 0 p f = (eLpNorm f p (volume : Measure (Torus d))).toReal := by
  rw [homogWspNorm_def, fracGradVec_zero_of_mean_zero hf h0]

/-- Equivalence $\dot{W}^{s, 2}(\mathbb{T}^d) = \dot{H}^s(\mathbb{T}^d)$ on smooth mean-zero vector
fields (`draft_34_submission.tex` line 423). -/
theorem homogWspNorm_two_eq_hdot_norm {d : ℕ} (s : ℝ) {f : Torus d → Vec d}
    (hf : IsSmoothVec f) (h0 : vecFourierCoeff f 0 = 0) :
    homogWspNorm s 2 f = ‖Hdot.ofSmooth s f hf h0‖ := by
  let g := fracGradVec s f
  have hg : IsSmoothVec g := hf.fracGradVec s
  have hg0 : vecFourierCoeff g 0 = 0 := vecFourierCoeff_fracGradVec_zero s hf
  have hmem : MemLp g 2 (volume : Measure (Torus d)) :=
    hg.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hnorm_g : homogWspNorm s 2 f = ‖hmem.toLp g‖ := by
    rw [homogWspNorm_def, Lp.norm_toLp]
  have hsq_l2 : ‖hmem.toLp g‖ ^ 2 = ∫ z : Torus d, ‖g z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with z hz
    rw [hz, real_inner_self_eq_norm_sq]
  have hsq_g0 : ‖Hdot.ofSmooth 0 g hg hg0‖ ^ 2 = ∫ z : Torus d, ‖g z‖ ^ 2 :=
    Hdot.norm_ofSmooth_zero_sq hg hg0
  have hsq_gs : ‖Hdot.ofSmooth 0 g hg hg0‖ ^ 2 = ‖Hdot.ofSmooth s f hf h0‖ ^ 2 := by
    rw [Hdot.norm_sq_eq_tsum, Hdot.norm_sq_eq_tsum]
    congr 1; funext n
    rw [Hdot.fourierCoeff_ofSmooth, Hdot.fourierCoeff_ofSmooth, Real.rpow_zero, one_mul]
    change ‖vecFourierCoeff (fracGradVec s f) n‖ ^ 2 = _
    rw [vecFourierCoeff_fracGradVec s hf n]
    by_cases hn : n = 0
    · subst hn; simp [h0]
    · simp only [hn, ↓reduceIte, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_pow]
      have hpos : (0 : ℝ) < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
      rw [← Real.rpow_natCast ((freqSq n : ℝ) ^ (s / 2)) 2, ← Real.rpow_mul hpos.le]
      ring_nf
  have hsq : homogWspNorm s 2 f ^ 2 = ‖Hdot.ofSmooth s f hf h0‖ ^ 2 := by
    rw [hnorm_g, hsq_l2, ← hsq_g0, hsq_gs]
  nlinarith [homogWspNorm_nonneg s 2 f, norm_nonneg (Hdot.ofSmooth s f hf h0)]

/-! ### 3. Smooth Leray Projection $\Pi$ on Periodic Vector Fields -/

/-- Smooth Leray projection $\Pi f$ on periodic vector fields, defined by mode-wise orthogonal
projection `modeProjVec n (vecFourierCoeff f n)`. -/
def leraySmooth {d : ℕ} (f : Torus d → Vec d) : Torus d → Vec d :=
  fun z ↦ WithLp.toLp 2 fun i ↦
    (∑' n : Fin d → ℤ, modeProjVec n (vecFourierCoeff f n) i * mFourier n z).re

theorem leraySmooth_def {d : ℕ} (f : Torus d → Vec d) :
    leraySmooth f = fun z ↦ WithLp.toLp 2 fun i ↦
      (∑' n : Fin d → ℤ, modeProjVec n (vecFourierCoeff f n) i * mFourier n z).re := by rfl

private theorem leraySmooth_coord_props {d : ℕ} {f : Torus d → Vec d}
    (hf : IsSmoothVec f) (i : Fin d) :
    IsSmoothScalar (fun z ↦ leraySmooth f z i) ∧
      ∀ n : Fin d → ℤ,
        mFourierCoeff (fun z ↦ (leraySmooth f z i : ℂ)) n =
          modeProjVec n (vecFourierCoeff f n) i := by
  have hp := realSmooth_of_hermitian_coeffs
    (c := fun n ↦ modeProjVec n (vecFourierCoeff f n) i) (fun k ↦ ?_) (fun n ↦ ?_)
  · exact ⟨hp.2.1, hp.2.2⟩
  · have hcoord : ∀ j : Fin d, Summable fun n : Fin d → ℤ ↦
        ‖mFourierCoeff (fun z ↦ (f z j : ℂ)) n‖ * (1 + 1 * ‖n‖) ^ k := fun j ↦
      TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
        ((isSmoothScalar_def _).mp ((isSmoothVec_def f).mp hf j)) zero_le_one k
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j)
    have h1 : ‖modeProjVec n (vecFourierCoeff f n) i‖ ≤
        ∑ j : Fin d, ‖mFourierCoeff (fun z ↦ (f z j : ℂ)) n‖ := by
      calc ‖modeProjVec n (vecFourierCoeff f n) i‖
          ≤ ‖vecFourierCoeff f n‖ := (PiLp.norm_apply_le _ i).trans (norm_modeProjVec_le n _)
        _ ≤ ∑ j : Fin d, ‖vecFourierCoeff f n j‖ := by
            rw [EuclideanSpace.norm_eq]
            exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
        _ = ∑ j : Fin d, ‖mFourierCoeff (fun z ↦ (f z j : ℂ)) n‖ := by
            simp only [vecFourierCoeff_apply]
    have hnk : ‖n‖ ^ k ≤ (1 + 1 * ‖n‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg n) (by linarith [norm_nonneg n]) k
    calc ‖modeProjVec n (vecFourierCoeff f n) i‖ * ‖n‖ ^ k
        ≤ (∑ j : Fin d, ‖mFourierCoeff (fun z ↦ (f z j : ℂ)) n‖) * (1 + 1 * ‖n‖) ^ k :=
          mul_le_mul h1 hnk (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = ∑ j : Fin d, ‖mFourierCoeff (fun z ↦ (f z j : ℂ)) n‖ * (1 + 1 * ‖n‖) ^ k :=
          Finset.sum_mul ..
  · have h := congrArg (fun v : CVec d ↦ v i) (cvecConj_modeProjVec n (vecFourierCoeff f n))
    simp only [cvecConj_apply] at h
    rw [h, cvecConj_vecFourierCoeff, ← modeProjVec_neg_freq]

/-- Smoothness of `leraySmooth f` for smooth periodic vector fields. -/
theorem IsSmoothVec.leraySmooth {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    IsSmoothVec (Papers.arxiv_2610_23591.leraySmooth f) :=
  (isSmoothVec_def _).mpr fun i ↦ (leraySmooth_coord_props hf i).1

/-- Fourier multiplier identity for `leraySmooth` on smooth periodic vector fields. -/
theorem vecFourierCoeff_leraySmooth {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f)
    (n : Fin d → ℤ) :
    vecFourierCoeff (leraySmooth f) n = modeProjVec n (vecFourierCoeff f n) := by
  ext i; rw [vecFourierCoeff_apply]; exact (leraySmooth_coord_props hf i).2 n

@[simp]
theorem vecFourierCoeff_leraySmooth_zero {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    vecFourierCoeff (leraySmooth f) 0 = 0 := by
  rw [vecFourierCoeff_leraySmooth hf 0, modeProjVec_zero_freq]

/-- Compatibility of `leraySmooth` with `lerayProj` on `Hdot.ofSmooth`. -/
theorem ofSmooth_leraySmooth {d : ℕ} (s : ℝ) {f : Torus d → Vec d}
    (hf : IsSmoothVec f) (h0 : vecFourierCoeff f 0 = 0) :
    Hdot.ofSmooth s (leraySmooth f) hf.leraySmooth (vecFourierCoeff_leraySmooth_zero hf) =
      lerayProj (Hdot.ofSmooth s f hf h0) :=
  Hdot.ext_fourierCoeff fun n ↦ by simp [vecFourierCoeff_leraySmooth hf n]

/-- Divergence-freeness $\nabla \cdot (\Pi f) = 0$ of `leraySmooth f` for smooth `f`. -/
theorem torusDiv_leraySmooth {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    torusDiv (leraySmooth f) = 0 := by
  have heq : (fun z : Torus d ↦ (torusDiv (leraySmooth f) z : ℂ)) = 0 := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
      ((isSmoothScalar_def _).mp hf.leraySmooth.torusDiv)
      ((isSmoothScalar_def _).mp isSmoothScalar_zero) fun n ↦ ?_
    rw [mFourierCoeff_torusDiv hf.leraySmooth n, vecFourierCoeff_leraySmooth hf n,
      cvecDot_modeProjVec_freq, mul_zero]
    simp [mFourierCoeff]
  funext z; exact Complex.ofReal_injective (by simpa using congrFun heq z)

/-- Idempotence $\Pi(\Pi f) = \Pi f$ on smooth periodic vector fields. -/
theorem leraySmooth_idem {d : ℕ} {f : Torus d → Vec d} (hf : IsSmoothVec f) :
    leraySmooth (leraySmooth f) = leraySmooth f := by
  funext z; ext i
  have heq : (fun w : Torus d ↦ (leraySmooth (leraySmooth f) w i : ℂ)) =
      fun w ↦ (leraySmooth f w i : ℂ) := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
      ((isSmoothScalar_def _).mp ((isSmoothVec_def _).mp hf.leraySmooth.leraySmooth i))
      ((isSmoothScalar_def _).mp ((isSmoothVec_def _).mp hf.leraySmooth i)) fun n ↦ ?_
    have h1 := congrArg (fun v : CVec d ↦ v i) (vecFourierCoeff_leraySmooth hf.leraySmooth n)
    simp only [vecFourierCoeff_apply] at h1
    rw [h1, vecFourierCoeff_leraySmooth hf n, modeProjVec_idem, (leraySmooth_coord_props hf i).2 n]
  exact Complex.ofReal_injective (congrFun heq z)

/-- A smooth mean-zero divergence-free vector field is fixed by `leraySmooth`. -/
theorem leraySmooth_eq_self_of_torusDiv_zero {d : ℕ} {f : Torus d → Vec d}
    (hf : IsSmoothVec f) (hdiv : torusDiv f = 0) (h0 : vecFourierCoeff f 0 = 0) :
    leraySmooth f = f := by
  funext z; ext i
  have heq : (fun w : Torus d ↦ (leraySmooth f w i : ℂ)) = fun w ↦ (f w i : ℂ) := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
      ((isSmoothScalar_def _).mp ((isSmoothVec_def _).mp hf.leraySmooth i))
      ((isSmoothScalar_def _).mp ((isSmoothVec_def f).mp hf i)) fun n ↦ ?_
    have hm : modeProjVec n (vecFourierCoeff f n) = vecFourierCoeff f n := by
      by_cases hn : n = 0
      · subst hn; simp [h0]
      · have hdn := mFourierCoeff_torusDiv hf n
        rw [hdiv] at hdn
        have hzero : mFourierCoeff (fun _ : Torus d ↦ ((0 : ℝ) : ℂ)) n = 0 := by
          simp [mFourierCoeff]
        have hdot : cvecDot (vecFourierCoeff f n) (freqCVec n) = 0 :=
          (mul_eq_zero.mp (hdn.symm.trans hzero)).resolve_left Complex.I_ne_zero
        simp [modeProjVec_def, hn, hdot]
    rw [(leraySmooth_coord_props hf i).2 n, hm, vecFourierCoeff_apply]
  exact Complex.ofReal_injective (congrFun heq z)

end Papers.arxiv_2610_23591
