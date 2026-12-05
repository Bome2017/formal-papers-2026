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

public import Papers.arxiv_2610_23591.HomogSobolev
public import PaperLib.Analysis.Fourier.TorusTransference

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous

/-!
# Torus Mihlin--Hörmander $L^p$ Multiplier Estimates (Riesz, Leray, Imaginary Powers)

This module formalizes the $L^p(\mathbb{T}^d)$ ($1 < p < \infty$) Mihlin--Hörmander bounds on
smooth mean-zero periodic functions used in Lemma `\label{lem:basics}` of Section 2.1 of Niko
Nikov and Leonardo Tolomeo, *"Gaussian measures under the
Navier-Stokes and heat flows are mutually singular"*, `arXiv:2610.23591`, under standard Lean
axioms:

* `exists_norm_iteratedFDeriv_norm_sq_cpow_le`: symbol derivative estimates for $(\|\xi\|^2)^w$ on
  $\mathbb{R}^d \setminus \{0\}$.
* `eLpNorm_torusVecGrad_le_homogWspNorm`: Riesz transform $L^p$ bound
  $\|\nabla h\|_{L^p} \lesssim \|h\|_{\dot{W}^{1, p}}$.
* `eLpNorm_leraySmooth_le`: Leray projection $L^p$ bound $\|\Pi f\|_{L^p} \lesssim \|f\|_{L^p}$.
* `imagPowSmooth`, `eLpNorm_imagPowSmooth_le`, `eLpNorm_torusTrigPoly_imagPow_le`: imaginary
  Laplacian power $|\nabla|^{\mathrm{i}\tau}$ and its polynomial-in-$\tau$ $L^p$ bound
  $C (1 + |\tau|)^{d+1}$.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 2.1 (`\label{subsec:basic est}`, Proof of Lemma `\label{lem:basics}`, lines 422–440).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped Real InnerProductSpace ComplexConjugate Topology ENNReal NNReal ContDiff

private theorem mFourierCoeff_congr_ae_vol {d : ℕ} {f g : Torus d → ℂ}
    (h : f =ᵐ[volume] g) (n : Fin d → ℤ) :
    mFourierCoeff f n = mFourierCoeff g n := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hz ↦ by dsimp only; rw [hz])

private theorem eLpNorm_smooth_multiplier_zero_mean_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : Vec d → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ d + 1, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ {m' : (Fin d → ℤ) → ℂ},
        (∀ k ≠ 0, m' k = m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) →
      (∃ B, ∀ k : Fin d → ℤ, ‖m' k‖ ≤ B) →
      ∀ {f g : Torus d → ℂ},
        f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) →
        g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) →
        mFourierCoeff f 0 = 0 →
        (∀ k : Fin d → ℤ, mFourierCoeff g k = m' k * mFourierCoeff f k) →
        eLpNorm g p volume ≤ (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm f p volume := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ := UnitAddTorus.eLpNorm_scalarMultiplierCLM_smooth_zero_mean_le
    hd (N := d + 1) (by omega) hp hp_top
  refine ⟨C, fun {m} hm {A} hmA {m'} hm' hm'B {f g} hf hg hf0 hfg ↦ ?_⟩
  let fL2 := ContinuousMap.toLp 2 (volume : Measure (Torus d)) ℂ
    ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩
  let gL2 := ContinuousMap.toLp 2 (volume : Measure (Torus d)) ℂ
    ⟨g, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg⟩
  have heq : UnitAddTorus.scalarMultiplierCLM m' hm'B fL2 = gL2 := by
    refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [UnitAddTorus.mFourierCoeff_scalarMultiplierCLM,
      mFourierCoeff_congr_ae_vol (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _),
      mFourierCoeff_congr_ae_vol (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _)]
    exact (hfg k).symm
  have hae : (UnitAddTorus.scalarMultiplierCLM m' hm'B fL2 : Torus d → ℂ) =ᵐ[volume] g := by
    rw [heq]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _
  rw [← eLpNorm_congr_ae hae]
  exact hC hm hmA hm' hm'B hf hf0

private def innerComplexCLM (d : ℕ) : Vec d →L[ℝ] (Vec d →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ (Vec d) ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ)

private theorem norm_iteratedFDeriv_clm_le_zpow {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (j : ℕ)
    {ξ : E} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ j L ξ‖ ≤ ‖L‖ * ‖ξ‖ ^ (1 - (j : ℝ)) := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rcases j with _ | _ | j
  · simp [L.le_opNorm ξ]
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    simp
  · have hL : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
    have h0 : iteratedFDeriv ℝ (j + 2) L ξ = 0 := by
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, hL,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
      simp
    rw [h0, norm_zero]
    exact mul_nonneg (norm_nonneg L) (Real.rpow_nonneg hn.le _)

private def imagPowAux {d : ℕ} (w : ℂ) (ξ : Vec d) : ℂ :=
  cexp (w * (Real.log (‖ξ‖ ^ 2) : ℂ))

private theorem contDiffOn_imagPowAux {d : ℕ} (w : ℂ) :
    ContDiffOn ℝ ∞ (imagPowAux (d := d) w) {0}ᶜ := by
  refine Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul ?_)
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
  exact (contDiff_norm_sq ℝ).contDiffOn.log fun ξ hξ ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)

private theorem fderiv_imagPowAux {d : ℕ} (w : ℂ) {ξ : Vec d} (hξ : ξ ≠ 0) :
    fderiv ℝ (imagPowAux w) ξ = ((2 * w) * imagPowAux (w - 1) ξ) • innerComplexCLM d ξ := by
  have hq : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hlog : HasFDerivAt (fun η : Vec d ↦ Real.log (‖η‖ ^ 2))
      ((‖ξ‖ ^ 2)⁻¹ • (2 • innerSL ℝ ξ)) ξ :=
    ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt).log hq
  have hclog : HasFDerivAt (fun η : Vec d ↦ (Real.log (‖η‖ ^ 2) : ℂ))
      (Complex.ofRealCLM.comp ((‖ξ‖ ^ 2)⁻¹ • (2 • innerSL ℝ ξ))) ξ :=
    Complex.ofRealCLM.hasFDerivAt.comp ξ hlog
  have hexp : HasFDerivAt (imagPowAux w)
      (imagPowAux w ξ • (w • Complex.ofRealCLM.comp ((‖ξ‖ ^ 2)⁻¹ • (2 • innerSL ℝ ξ)))) ξ :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt ξ (hclog.const_mul w)
  rw [hexp.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerComplexCLM,
    ContinuousLinearMap.compL_apply, innerSL_apply_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hexp_sub : imagPowAux (w - 1) ξ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = imagPowAux w ξ := by
    have hpos : 0 < ‖ξ‖ ^ 2 := by positivity
    simp only [imagPowAux]
    rw [show ((‖ξ‖ ^ 2 : ℝ) : ℂ) = cexp (Real.log (‖ξ‖ ^ 2) : ℂ) by
      rw [← Complex.ofReal_exp, Real.exp_log hpos], ← Complex.exp_add]
    congr 1; ring
  have hqC : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [show imagPowAux w ξ = imagPowAux (w - 1) ξ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) from hexp_sub.symm]
  field_simp [hqC]
  push_cast; ring

/-- Derivative bounds for complex powers $(\|\xi\|^2)^w$ on $\mathbb{R}^d \setminus \{0\}$. -/
theorem exists_norm_iteratedFDeriv_norm_sq_cpow_le (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℂ) {ξ : Vec d}, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun η : Vec d ↦ ((‖η‖ ^ 2 : ℝ) : ℂ) ^ w) ξ‖ ≤
        C * (1 + ‖w‖) ^ k * ‖ξ‖ ^ (2 * w.re - (k : ℝ)) := by
  suffices haux : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (w : ℂ) {ξ : Vec d}, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ m (imagPowAux w) ξ‖ ≤
        C * (1 + ‖w‖) ^ m * ‖ξ‖ ^ (2 * w.re - (m : ℝ)) by
    obtain ⟨C, hC0, hC⟩ := haux k
    refine ⟨C, hC0, fun w {ξ} hξ ↦ ?_⟩
    have hev : (fun η : Vec d ↦ ((‖η‖ ^ 2 : ℝ) : ℂ) ^ w) =ᶠ[𝓝 ξ] imagPowAux w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
      have hpos : 0 < ‖η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hη)
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
        ← Complex.ofReal_log hpos.le, mul_comm]
      rfl
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hC w hξ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · refine ⟨1, one_pos, fun w {ξ} hξ ↦ ?_⟩
      have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [norm_iteratedFDeriv_zero, imagPowAux, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        pow_zero, one_mul, Nat.cast_zero]
      rw [Real.log_pow, show w.re * ((2 : ℕ) * Real.log ‖ξ‖) = Real.log ‖ξ‖ * (2 * w.re) by
        push_cast; ring, ← Real.rpow_def_of_pos hn]
    · choose! C hC_pos hC using ih
      let B := innerComplexCLM d
      let K : ℝ := 1 + (2 ^ (m + 1) : ℝ) * (‖B‖ + 1) *
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i
      have hK_pos : 0 < K := by
        have hs : 0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i :=
          Finset.sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _)
            (hC_pos i (Finset.mem_range.mp hi)).le
        positivity
      refine ⟨K, hK_pos, fun w {ξ} hξ ↦ ?_⟩
      have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hev_fd : fderiv ℝ (imagPowAux w) =ᶠ[𝓝 ξ]
          fun η ↦ ((2 * w) * imagPowAux (w - 1) η) • B η := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
        exact fderiv_imagPowAux w hη
      rw [← norm_iteratedFDeriv_fderiv, (hev_fd.iteratedFDeriv ℝ m).eq_of_nhds]
      have hsmul := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℂ)
        (s := ({0}ᶜ : Set (Vec d)))
        ((contDiffOn_const (c := 2 * w)).mul (contDiffOn_imagPowAux (w - 1))) B.contDiff.contDiffOn
        isOpen_compl_singleton.uniqueDiffOn (Set.mem_compl_singleton_iff.mpr hξ)
        (n := m) (mod_cast le_top)
      rw [iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton
        (Set.mem_compl_singleton_iff.mpr hξ)] at hsmul
      refine hsmul.trans ?_
      have hterm : ∀ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (fun η ↦ (2 * w) * imagPowAux (w - 1) η) {0}ᶜ ξ‖ *
              ‖iteratedFDerivWithin ℝ (m - i) B {0}ᶜ ξ‖ ≤
            ((2 ^ (m + 1) : ℝ) * (‖B‖ + 1) * ((m.choose i : ℝ) * C i)) *
              (1 + ‖w‖) ^ (m + 1) * ‖ξ‖ ^ (2 * w.re - ((m + 1 : ℕ) : ℝ)) := by
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton
            (Set.mem_compl_singleton_iff.mpr hξ),
          iteratedFDerivWithin_of_isOpen (m - i) isOpen_compl_singleton
            (Set.mem_compl_singleton_iff.mpr hξ)]
        have hconst_mul : ‖iteratedFDeriv ℝ i (fun η ↦ (2 * w) * imagPowAux (w - 1) η) ξ‖ ≤
            ‖2 * w‖ * ‖iteratedFDeriv ℝ i (imagPowAux (w - 1)) ξ‖ := by
          have hcd : ContDiffAt ℝ i (imagPowAux (w - 1)) ξ :=
            ((contDiffOn_imagPowAux (w - 1)).contDiffAt
              (isOpen_compl_singleton.mem_nhds hξ)).of_le (mod_cast le_top)
          have hfun : (fun η : Vec d ↦ (2 * w) * imagPowAux (w - 1) η) =
              fun η ↦ (2 * w) • imagPowAux (w - 1) η := rfl
          rw [hfun, iteratedFDeriv_const_smul_apply' hcd, norm_smul]
        have hih := hC i (Finset.mem_range.mp hi) (w - 1) hξ
        have hB_bd := norm_iteratedFDeriv_clm_le_zpow B (m - i) hξ
        have hw1 : 1 + ‖w - 1‖ ≤ 2 * (1 + ‖w‖) := by
          have htri : ‖w - 1‖ ≤ ‖w‖ + 1 := by simpa using norm_sub_le w (1 : ℂ)
          linarith [norm_nonneg w]
        have hw_pow : ‖2 * w‖ * (1 + ‖w - 1‖) ^ i ≤ (2 ^ (m + 1) : ℝ) * (1 + ‖w‖) ^ (m + 1) := by
          have h2w : ‖2 * w‖ ≤ 2 * (1 + ‖w‖) := by
            rw [norm_mul, Complex.norm_ofNat]; linarith [norm_nonneg w]
          have hpow1 : (1 + ‖w - 1‖) ^ i ≤ (2 * (1 + ‖w‖)) ^ i :=
            pow_le_pow_left₀ (by positivity) hw1 i
          have hpow2 : (2 * (1 + ‖w‖)) ^ i ≤ (2 * (1 + ‖w‖)) ^ m :=
            pow_le_pow_right₀ (by linarith [norm_nonneg w]) him
          calc ‖2 * w‖ * (1 + ‖w - 1‖) ^ i
              ≤ (2 * (1 + ‖w‖)) * (2 * (1 + ‖w‖)) ^ m :=
                mul_le_mul h2w (hpow1.trans hpow2) (by positivity) (by positivity)
            _ = (2 ^ (m + 1) : ℝ) * (1 + ‖w‖) ^ (m + 1) := by rw [← pow_succ', mul_pow]
        have hξ_exp : ‖ξ‖ ^ (2 * (w - 1).re - (i : ℝ)) * ‖ξ‖ ^ (1 - ((m - i : ℕ) : ℝ)) =
            ‖ξ‖ ^ (2 * w.re - ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hn]
          congr 1
          simp only [Complex.sub_re, Complex.one_re, Nat.cast_sub him, Nat.cast_add, Nat.cast_one]
          ring
        have hCi_pos : 0 ≤ C i := (hC_pos i (Finset.mem_range.mp hi)).le
        calc (m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun η ↦ (2 * w) * imagPowAux (w - 1) η) ξ‖ *
              ‖iteratedFDeriv ℝ (m - i) B ξ‖
            ≤ (m.choose i : ℝ) *
                (‖2 * w‖ * (C i * (1 + ‖w - 1‖) ^ i * ‖ξ‖ ^ (2 * (w - 1).re - (i : ℝ)))) *
                ((‖B‖ + 1) * ‖ξ‖ ^ (1 - ((m - i : ℕ) : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (hconst_mul.trans (mul_le_mul_of_nonneg_left hih (norm_nonneg _)))
                (Nat.cast_nonneg _))
                (hB_bd.trans (mul_le_mul_of_nonneg_right (by linarith)
                  (Real.rpow_nonneg hn.le _)))
                (norm_nonneg _) (by positivity)
          _ = ((m.choose i : ℝ) * C i * (‖B‖ + 1)) * (‖2 * w‖ * (1 + ‖w - 1‖) ^ i) *
                (‖ξ‖ ^ (2 * (w - 1).re - (i : ℝ)) * ‖ξ‖ ^ (1 - ((m - i : ℕ) : ℝ))) := by ring
          _ ≤ ((m.choose i : ℝ) * C i * (‖B‖ + 1)) *
                ((2 ^ (m + 1) : ℝ) * (1 + ‖w‖) ^ (m + 1)) *
                ‖ξ‖ ^ (2 * w.re - ((m + 1 : ℕ) : ℝ)) := by
              rw [hξ_exp]
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_pow (by positivity)) (Real.rpow_nonneg hn.le _)
          _ = ((2 ^ (m + 1) : ℝ) * (‖B‖ + 1) * ((m.choose i : ℝ) * C i)) *
                (1 + ‖w‖) ^ (m + 1) * ‖ξ‖ ^ (2 * w.re - ((m + 1 : ℕ) : ℝ)) := by ring
      calc ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (fun η ↦ (2 * w) * imagPowAux (w - 1) η) {0}ᶜ ξ‖ *
              ‖iteratedFDerivWithin ℝ (m - i) B {0}ᶜ ξ‖
          ≤ ∑ i ∈ Finset.range (m + 1),
              ((2 ^ (m + 1) : ℝ) * (‖B‖ + 1) * ((m.choose i : ℝ) * C i)) *
                (1 + ‖w‖) ^ (m + 1) * ‖ξ‖ ^ (2 * w.re - ((m + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((2 ^ (m + 1) : ℝ) * (‖B‖ + 1) *
              ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i) *
              (1 + ‖w‖) ^ (m + 1) * ‖ξ‖ ^ (2 * w.re - ((m + 1 : ℕ) : ℝ)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.mul_sum]
        _ ≤ K * (1 + ‖w‖) ^ (m + 1) * ‖ξ‖ ^ (2 * w.re - ((m + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.rpow_nonneg hn.le _)
            dsimp only [K]; linarith

private theorem eLpNorm_homogZero_multiplier_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {m : Vec d → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (hhom : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) :
    ∃ C : ℝ≥0, ∀ {f g : Torus d → ℂ},
      f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) →
      g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) →
      mFourierCoeff f 0 = 0 → mFourierCoeff g 0 = 0 →
      (∀ k : Fin d → ℤ, k ≠ 0 →
        mFourierCoeff g k = m (WithLp.toLp 2 fun l ↦ (k l : ℝ)) * mFourierCoeff f k) →
      eLpNorm g p (volume : Measure (Torus d)) ≤
        (C : ℝ≥0∞) * eLpNorm f p (volume : Measure (Torus d)) := by
  obtain ⟨C₀, hC₀⟩ := eLpNorm_smooth_multiplier_zero_mean_le hd hp1 hp_top
  obtain ⟨A, hA⟩ := TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq
    (N := d + 1) (hm.of_le (mod_cast le_top)) hhom
  refine ⟨C₀ * A, fun {f g} hf hg hf0 hg0 hfg ↦ ?_⟩
  let m' : (Fin d → ℤ) → ℂ := fun k ↦
    if k = 0 then 0 else m (WithLp.toLp 2 fun l ↦ (k l : ℝ))
  have hm'B : ∃ B, ∀ k : Fin d → ℤ, ‖m' k‖ ≤ B := ⟨A, fun k ↦ by
    by_cases hk : k = 0
    · simp [m', hk]
    · simp only [m', hk, ↓reduceIte]
      have hne : (WithLp.toLp 2 fun l : Fin d ↦ (k l : ℝ)) ≠ 0 := fun h0 ↦
        hk (funext fun l ↦ Int.cast_eq_zero.mp (congrArg (fun v : Vec d ↦ v l) h0))
      simpa using hA 0 (Nat.zero_le _) _ hne⟩
  have hfg' : ∀ k : Fin d → ℤ, mFourierCoeff g k = m' k * mFourierCoeff f k := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [m', hg0]
    · simp [m', hk, hfg k hk]
  simpa [NNReal.coe_mul, ENNReal.coe_mul, mul_assoc] using
    hC₀ hm hA (fun k hk ↦ by simp [m', hk]) hm'B hf hg hf0 hfg'

private theorem eLpNorm_euclidean_le_sum {d : ℕ} {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {F : Torus d → EuclideanSpace ℝ ι} (hF : Continuous F) :
    eLpNorm F p (volume : Measure (Torus d)) ≤
      ∑ i : ι, eLpNorm (fun z ↦ (F z i : ℂ)) p (volume : Measure (Torus d)) := by
  calc eLpNorm F p (volume : Measure (Torus d))
      ≤ eLpNorm (∑ i : ι, fun z : Torus d ↦ ‖F z i‖) p (volume : Measure (Torus d)) := by
        refine eLpNorm_mono_eNorm hF.aestronglyMeasurable fun z ↦ eNorm_le_iff_norm_le.mpr ?_
        rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (F z i)),
          EuclideanSpace.norm_eq]
        exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
    _ ≤ ∑ i : ι, eLpNorm (fun z : Torus d ↦ ‖F z i‖) p (volume : Measure (Torus d)) :=
        eLpNorm_sum_le hp1
    _ = ∑ i : ι, eLpNorm (fun z : Torus d ↦ (F z i : ℂ)) p (volume : Measure (Torus d)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let pi_cont := ((EuclideanSpace.proj i : StrongDual ℝ _).continuous).comp hF
        have hci : Continuous (fun z : Torus d ↦ (F z i : ℂ)) :=
          Complex.continuous_ofReal.comp pi_cont
        exact le_antisymm
          (eLpNorm_mono_eNorm pi_cont.norm.aestronglyMeasurable fun _ ↦
            eNorm_le_iff_norm_le.mpr (by simp))
          (eLpNorm_mono_eNorm hci.aestronglyMeasurable fun _ ↦
            eNorm_le_iff_norm_le.mpr (by simp))

private theorem eLpNorm_coord_le {d : ℕ} {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    {F : Torus d → EuclideanSpace ℝ ι} (hF : Continuous F) (i : ι) :
    eLpNorm (fun z ↦ (F z i : ℂ)) p (volume : Measure (Torus d)) ≤
      eLpNorm F p (volume : Measure (Torus d)) := by
  have hci : Continuous (fun z : Torus d ↦ (F z i : ℂ)) :=
    Complex.continuous_ofReal.comp (((EuclideanSpace.proj i : StrongDual ℝ _).continuous).comp hF)
  refine eLpNorm_mono_eNorm hci.aestronglyMeasurable fun z ↦ eNorm_le_iff_norm_le.mpr ?_
  simpa [Complex.norm_real] using PiLp.norm_apply_le (F z) i

private theorem toReal_eLpNorm_le_of_ennreal {d : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {p : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    {F : Torus d → E₁} {G : Torus d → E₂} (hG : Continuous G)
    (h : eLpNorm F p (volume : Measure (Torus d)) ≤
      ENNReal.ofReal C * eLpNorm G p (volume : Measure (Torus d))) :
    (eLpNorm F p (volume : Measure (Torus d))).toReal ≤
      C * (eLpNorm G p (volume : Measure (Torus d))).toReal := by
  have hfin : eLpNorm G p (volume : Measure (Torus d)) ≠ ⊤ :=
    (hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)).eLpNorm_lt_top.ne
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htr

private def rieszSym {d : ℕ} (j : Fin d) (ξ : Vec d) : ℂ :=
  I * (ξ j : ℂ) / (‖ξ‖ : ℂ)

private theorem contDiffOn_rieszSym {d : ℕ} (j : Fin d) :
    ContDiffOn ℝ ∞ (rieszSym j) {0}ᶜ := by
  have hnum : ContDiffOn ℝ ∞ (fun ξ : Vec d ↦ I * (ξ j : ℂ)) {0}ᶜ :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj j : StrongDual ℝ (Vec d)).contDiff).contDiffOn
  have hden0 : ContDiffOn ℝ ∞ (fun ξ : Vec d ↦ ‖ξ‖) {0}ᶜ :=
    ((contDiff_norm_sq ℝ).contDiffOn.sqrt fun ξ hξ ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hξ))).congr
      fun ξ _ ↦ (Real.sqrt_sq (norm_nonneg ξ)).symm
  have hden : ContDiffOn ℝ ∞ (fun ξ : Vec d ↦ (‖ξ‖ : ℂ)) {0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hden0
  have hinv : ContDiffOn ℝ ∞ (fun ξ : Vec d ↦ ((‖ξ‖ : ℂ))⁻¹) {0}ᶜ :=
    ContDiffOn.inv hden fun ξ hξ ↦
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hξ))
  exact (hnum.mul hinv).congr fun ξ _ ↦ by simp only [rieszSym, div_eq_mul_inv]

private theorem rieszSym_smul {d : ℕ} (j : Fin d) {t : ℝ} (ht : 0 < t) (ξ : Vec d) :
    rieszSym j (t • ξ) = rieszSym j ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [rieszSym]
  · simp only [rieszSym, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le,
      Complex.ofReal_mul]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hnC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    field_simp [htC, hnC]

/-- **Riesz transform $L^p(\mathbb{T}^d)$ bound** ($1 < p < \infty$): $\|\nabla h\|_{L^p} \lesssim
\|h\|_{\dot{W}^{1, p}}$ for smooth mean-zero vector fields on $\mathbb{T}^d$. -/
theorem eLpNorm_torusVecGrad_le_homogWspNorm {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Torus d → Vec d), IsSmoothVec h → vecFourierCoeff h 0 = 0 →
      (eLpNorm (torusVecGrad h) p (volume : Measure (Torus d))).toReal ≤
        C * homogWspNorm 1 p h := by
  choose Cj hCj using fun j : Fin d ↦ eLpNorm_homogZero_multiplier_le hd hp1 hp_top
    (contDiffOn_rieszSym j) (fun t ht ξ ↦ rieszSym_smul j ht ξ)
  let C_tot : ℝ := 1 + ∑ q : Fin d × Fin d, (Cj q.1 : ℝ)
  have hC_pos : 0 < C_tot := by
    have hs : 0 ≤ ∑ q : Fin d × Fin d, (Cj q.1 : ℝ) := Finset.sum_nonneg fun _ _ ↦ (Cj _).2
    linarith
  refine ⟨C_tot, hC_pos, fun h hh _ ↦ ?_⟩
  have hg_smooth : IsSmoothVec (fracGradVec 1 h) := hh.fracGradVec 1
  rw [homogWspNorm_def]
  refine toReal_eLpNorm_le_of_ennreal hC_pos.le hg_smooth.continuous ?_
  calc eLpNorm (torusVecGrad h) p (volume : Measure (Torus d))
      ≤ ∑ q : Fin d × Fin d,
          eLpNorm (fun z ↦ (torusVecGrad h z q : ℂ)) p (volume : Measure (Torus d)) :=
        eLpNorm_euclidean_le_sum hp1.le hh.torusVecGrad.continuous
    _ ≤ ∑ q : Fin d × Fin d,
          (Cj q.1 : ℝ≥0∞) * eLpNorm (fracGradVec 1 h) p (volume : Measure (Torus d)) := by
        refine Finset.sum_le_sum fun ⟨j, i⟩ _ ↦ ?_
        have hf_mem := (isSmoothScalar_def _).mp ((isSmoothVec_def _).mp hg_smooth i)
        have hg_mem := (isSmoothScalar_def _).mp ((isSmoothMat_def _).mp hh.torusVecGrad (j, i))
        have hf0 : mFourierCoeff (fun z ↦ (fracGradVec 1 h z i : ℂ)) 0 = 0 := by
          simpa [vecFourierCoeff_apply] using
            congrArg (fun v : CVec d ↦ v i) (vecFourierCoeff_fracGradVec_zero 1 hh)
        have hg0 : mFourierCoeff (fun z ↦ (torusVecGrad h z (j, i) : ℂ)) 0 = 0 := by
          have h0 := matFourierCoeff_torusVecGrad hh 0 (j, i)
          simpa [matFourierCoeff_apply] using h0
        have hfg : ∀ k : Fin d → ℤ, k ≠ 0 →
            mFourierCoeff (fun z ↦ (torusVecGrad h z (j, i) : ℂ)) k =
              rieszSym j (WithLp.toLp 2 fun l ↦ (k l : ℝ)) *
                mFourierCoeff (fun z ↦ (fracGradVec 1 h z i : ℂ)) k := by
          intro k hk
          have h1 := matFourierCoeff_torusVecGrad hh k (j, i)
          rw [matFourierCoeff_apply, vecFourierCoeff_apply] at h1
          have h2 := congrArg (fun v : CVec d ↦ v i) (vecFourierCoeff_fracGradVec 1 hh k)
          simp only [vecFourierCoeff_apply, hk, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at h2
          rw [h1, h2]
          let ξk : Vec d := WithLp.toLp 2 fun l ↦ (k l : ℝ)
          have hnorm : (freqSq k : ℝ) ^ (1 / 2 : ℝ) = ‖ξk‖ := by
            rw [← Real.sqrt_eq_rpow, cast_freqSq_eq_norm_sq k, Real.sqrt_sq (norm_nonneg ξk)]
          have hn0 : (‖ξk‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
            rw [← hnorm]
            exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (freqSq_pos_iff.mpr hk)) _).ne'
          have hkj : (ξk j : ℂ) = (k j : ℂ) := by simp [ξk]
          have hr : I * (k j : ℂ) = rieszSym j ξk * (((freqSq k : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
            change I * (k j : ℂ) = (I * (ξk j : ℂ) / (‖ξk‖ : ℂ)) * _
            rw [hkj, hnorm]; field_simp [hn0]
          dsimp only; rw [← mul_assoc]; congr 1
        exact (hCj j hf_mem hg_mem hf0 hg0 hfg).trans
          (by gcongr; exact eLpNorm_coord_le hg_smooth.continuous i)
    _ ≤ ENNReal.ofReal C_tot * eLpNorm (fracGradVec 1 h) p (volume : Measure (Torus d)) := by
        rw [← Finset.sum_mul]
        gcongr
        calc ∑ q : Fin d × Fin d, (Cj q.1 : ℝ≥0∞)
            = ∑ q : Fin d × Fin d, ENNReal.ofReal (Cj q.1 : ℝ) :=
              Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_coe_nnreal.symm
          _ = ENNReal.ofReal (∑ q : Fin d × Fin d, (Cj q.1 : ℝ)) :=
              (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Cj _).2).symm
          _ ≤ ENNReal.ofReal C_tot := ENNReal.ofReal_le_ofReal (by dsimp only [C_tot]; linarith)

private def leraySym {d : ℕ} (i j : Fin d) (ξ : Vec d) : ℂ :=
  (if i = j then 1 else 0) - (ξ i : ℂ) * (ξ j : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)

private theorem contDiffOn_leraySym {d : ℕ} (i j : Fin d) :
    ContDiffOn ℝ ∞ (leraySym i j) {0}ᶜ := by
  have hcoord : ∀ l : Fin d, ContDiffOn ℝ ∞ (fun ξ : Vec d ↦ (ξ l : ℂ)) {0}ᶜ := fun l ↦
    (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj l : StrongDual ℝ (Vec d)).contDiff).contDiffOn
  have hnum : ContDiffOn ℝ ∞ (fun ξ : Vec d ↦ (ξ i : ℂ) * (ξ j : ℂ)) {0}ᶜ :=
    (hcoord i).mul (hcoord j)
  have hden : ContDiffOn ℝ ∞ (fun ξ : Vec d ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) {0}ᶜ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).contDiffOn
  have hinv : ContDiffOn ℝ ∞ (fun ξ : Vec d ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹) {0}ᶜ :=
    ContDiffOn.inv hden fun ξ hξ ↦ Complex.ofReal_ne_zero.mpr
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hξ)))
  have hquo : ContDiffOn ℝ ∞
      (fun ξ : Vec d ↦ (ξ i : ℂ) * (ξ j : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) {0}ᶜ := by
    simpa only [div_eq_mul_inv] using hnum.mul hinv
  exact contDiffOn_const.sub hquo

private theorem leraySym_smul {d : ℕ} (i j : Fin d) {t : ℝ} (ht : 0 < t) (ξ : Vec d) :
    leraySym i j (t • ξ) = leraySym i j ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [leraySym]
  · simp only [leraySym, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le,
      mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hnC : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    congr 1; field_simp [htC, hnC]

private theorem smooth_bounded_mul {d : ℕ} {m : (Fin d → ℤ) → ℂ} {B : ℝ}
    (hB : ∀ n, ‖m n‖ ≤ B) {φ : Torus d → ℂ}
    (hφ : φ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    let g : Torus d → ℂ := fun z ↦ ∑' n : Fin d → ℤ, (m n * mFourierCoeff φ n) • mFourier n z
    g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) ∧
      ∀ n : Fin d → ℤ, mFourierCoeff g n = m n * mFourierCoeff φ n := by
  intro g
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hc_dec : ∀ k : ℕ, Summable fun n : Fin d → ℤ ↦ ‖m n * mFourierCoeff φ n‖ * ‖n‖ ^ k := by
    intro k
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hφ zero_le_one
        (2 * 0 + k)).mul_left (max B 0))
    have hnk : ‖n‖ ^ k ≤ (1 + 1 * ‖n‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg n) (by linarith [norm_nonneg n]) k
    calc ‖m n * mFourierCoeff φ n‖ * ‖n‖ ^ k
        = ‖m n‖ * ‖mFourierCoeff φ n‖ * ‖n‖ ^ k := by rw [norm_mul]
      _ ≤ max B 0 * ‖mFourierCoeff φ n‖ * (1 + 1 * ‖n‖) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left _ _))
            (norm_nonneg _)) hnk (by positivity) (by positivity)
      _ = max B 0 * (‖mFourierCoeff φ n‖ * (1 + 1 * ‖n‖) ^ (2 * 0 + k)) := by ring
  refine ⟨TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions hc_dec, fun n ↦ ?_⟩
  have hc0 : Summable fun l : Fin d → ℤ ↦ ‖m l * mFourierCoeff φ l‖ := by simpa using hc_dec 0
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [g, smul_eq_mul, ← tsum_mul_left]
  rw [integral_tsum]
  · have hterm : ∀ l : Fin d → ℤ,
        (∫ z : Torus d, mFourier (-n) z * ((m l * mFourierCoeff φ l) * mFourier l z)) =
          (m l * mFourierCoeff φ l) * Pi.single (M := fun _ ↦ ℂ) l 1 n := by
      intro l
      have heq : (fun z : Torus d ↦ mFourier (-n) z * ((m l * mFourierCoeff φ l) * mFourier l z)) =
          fun z ↦ (m l * mFourierCoeff φ l) * (mFourier (-n) z • mFourier l z) := by
        funext z; simp [smul_eq_mul]; ring
      rw [heq, integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    simp_rw [hterm]
    rw [tsum_eq_single n]
    · simp
    · intro l hln; simp [hln]
  · intro l
    exact ((mFourier (-n)).continuous.mul
      (continuous_const.mul (mFourier l).continuous)).aestronglyMeasurable
  · have hle : (fun l : Fin d → ℤ ↦
        ∫⁻ z : Torus d, ‖mFourier (-n) z * ((m l * mFourierCoeff φ l) * mFourier l z)‖ₑ) ≤
        fun l ↦ ‖m l * mFourierCoeff φ l‖ₑ := by
      intro l
      calc (∫⁻ z : Torus d, ‖mFourier (-n) z * ((m l * mFourierCoeff φ l) * mFourier l z)‖ₑ)
          ≤ ∫⁻ _z : Torus d, ‖m l * mFourierCoeff φ l‖ₑ := by
            refine lintegral_mono fun z ↦ eNorm_le_iff_norm_le.mpr ?_
            have h1 : ‖mFourier (-n) z‖ ≤ 1 :=
              (ContinuousMap.norm_coe_le_norm (mFourier (-n)) z).trans_eq UnitAddTorus.mFourier_norm
            have h2 : ‖mFourier l z‖ ≤ 1 :=
              (ContinuousMap.norm_coe_le_norm (mFourier l) z).trans_eq UnitAddTorus.mFourier_norm
            rw [norm_mul, norm_mul]
            calc ‖mFourier (-n) z‖ * (‖m l * mFourierCoeff φ l‖ * ‖mFourier l z‖)
                ≤ 1 * (‖m l * mFourierCoeff φ l‖ * 1) :=
                  mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
                    (by positivity) zero_le_one
              _ = ‖m l * mFourierCoeff φ l‖ := by ring
        _ = ‖m l * mFourierCoeff φ l‖ₑ := by simp
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hc0)

/-- **Smooth Leray projection $L^p(\mathbb{T}^d)$ bound** ($1 < p < \infty$):
$\|\Pi f\|_{L^p} \lesssim \|f\|_{L^p}$ for smooth mean-zero vector fields on $\mathbb{T}^d$. -/
theorem eLpNorm_leraySmooth_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Torus d → Vec d), IsSmoothVec f → vecFourierCoeff f 0 = 0 →
      (eLpNorm (leraySmooth f) p (volume : Measure (Torus d))).toReal ≤
        C * (eLpNorm f p (volume : Measure (Torus d))).toReal := by
  choose Cq hCq using fun q : Fin d × Fin d ↦ eLpNorm_homogZero_multiplier_le hd hp1 hp_top
    (contDiffOn_leraySym q.1 q.2) (fun t ht ξ ↦ leraySym_smul q.1 q.2 ht ξ)
  let C_tot : ℝ := 1 + ∑ q : Fin d × Fin d, (Cq q : ℝ)
  have hC_pos : 0 < C_tot := by
    have hs : 0 ≤ ∑ q : Fin d × Fin d, (Cq q : ℝ) := Finset.sum_nonneg fun _ _ ↦ (Cq _).2
    linarith
  refine ⟨C_tot, hC_pos, fun f hf hf0 ↦ ?_⟩
  refine toReal_eLpNorm_le_of_ennreal hC_pos.le hf.continuous ?_
  have hM_bd : ∀ i j : Fin d, ∀ n : Fin d → ℤ, ‖(modeProjMatrix n i j : ℂ)‖ ≤ 2 := by
    intro i j n
    let ej : CVec d := WithLp.toLp 2 (Pi.single j (1 : ℂ))
    have hval : modeProjVec n ej i = (modeProjMatrix n i j : ℂ) := by
      rw [modeProjVec_apply, Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hkj; simp [ej, hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hej : ‖ej‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_one.mpr ?_
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hkj; simp [ej, hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    calc ‖(modeProjMatrix n i j : ℂ)‖ = ‖modeProjVec n ej i‖ := by rw [← hval]
      _ ≤ ‖ej‖ := (PiLp.norm_apply_le _ i).trans (norm_modeProjVec_le n ej)
      _ ≤ 2 := hej.trans (by norm_num)
  calc eLpNorm (leraySmooth f) p (volume : Measure (Torus d))
      ≤ ∑ i : Fin d, eLpNorm (fun z ↦ (leraySmooth f z i : ℂ)) p (volume : Measure (Torus d)) :=
        eLpNorm_euclidean_le_sum hp1.le hf.leraySmooth.continuous
    _ ≤ ∑ i : Fin d, ∑ j : Fin d,
          (Cq (i, j) : ℝ≥0∞) * eLpNorm f p (volume : Measure (Torus d)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let g (j : Fin d) : Torus d → ℂ := fun z ↦ ∑' n : Fin d → ℤ,
          ((modeProjMatrix n i j : ℂ) * mFourierCoeff (fun w ↦ (f w j : ℂ)) n) • mFourier n z
        have hg_pr : ∀ j : Fin d, g j ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) ∧
            ∀ n, mFourierCoeff (g j) n =
              (modeProjMatrix n i j : ℂ) * mFourierCoeff (fun w ↦ (f w j : ℂ)) n := fun j ↦
          smooth_bounded_mul (hM_bd i j) ((isSmoothScalar_def _).mp ((isSmoothVec_def f).mp hf j))
        have heq_i : (fun z : Torus d ↦ (leraySmooth f z i : ℂ)) = ∑ j : Fin d, g j := by
          have hcm : (fun z : Torus d ↦ (leraySmooth f z i : ℂ)) ∈
              TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
            (isSmoothScalar_def _).mp ((isSmoothVec_def _).mp hf.leraySmooth i)
          have hcf : ∀ n : Fin d → ℤ,
              mFourierCoeff (fun z ↦ (leraySmooth f z i : ℂ)) n =
                modeProjVec n (vecFourierCoeff f n) i := fun n ↦ by
            have h := congrArg (fun v : CVec d ↦ v i) (vecFourierCoeff_leraySmooth hf n)
            simpa [vecFourierCoeff_apply] using h
          refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hcm
            (Submodule.sum_mem _ fun j _ ↦ (hg_pr j).1) fun n ↦ ?_
          have hlin := map_sum (TauCeti.UnitAddTorus.mFourierCoeffₗ (d := Fin d) n)
            (fun j : Fin d ↦ (⟨g j, (hg_pr j).1⟩ : TauCeti.UnitAddTorus.smoothFunctions (Fin d)))
            Finset.univ
          simp only [Submodule.coe_sum, TauCeti.UnitAddTorus.mFourierCoeffₗ_apply] at hlin
          change mFourierCoeff (fun z ↦ (leraySmooth f z i : ℂ)) n =
            mFourierCoeff (∑ j : Fin d, g j) n
          rw [hcf n, modeProjVec_apply, hlin]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [(hg_pr j).2 n, vecFourierCoeff_apply]
        rw [heq_i]
        refine (eLpNorm_sum_le hp1.le).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have hfj_mem := (isSmoothScalar_def _).mp ((isSmoothVec_def f).mp hf j)
        have hfj0 : mFourierCoeff (fun w ↦ (f w j : ℂ)) 0 = 0 := by
          simpa [vecFourierCoeff_apply] using congrArg (fun v : CVec d ↦ v j) hf0
        have hg0 : mFourierCoeff (g j) 0 = 0 := by simp [(hg_pr j).2 0]
        have hfg : ∀ k : Fin d → ℤ, k ≠ 0 →
            mFourierCoeff (g j) k =
              leraySym i j (WithLp.toLp 2 fun l ↦ (k l : ℝ)) *
                mFourierCoeff (fun w ↦ (f w j : ℂ)) k := by
          intro k hk
          rw [(hg_pr j).2 k]
          congr 1
          simp only [modeProjMatrix_def, hk, ↓reduceIte, leraySym, cast_freqSq_eq_norm_sq,
            Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast]
          congr 1; split_ifs <;> simp
        exact (hCq (i, j) hfj_mem (hg_pr j).1 hfj0 hg0 hfg).trans
          (by gcongr; exact eLpNorm_coord_le hf.continuous j)
    _ ≤ ENNReal.ofReal C_tot * eLpNorm f p (volume : Measure (Torus d)) := by
        have hsum_eq : (∑ i : Fin d, ∑ j : Fin d,
            (Cq (i, j) : ℝ≥0∞) * eLpNorm f p (volume : Measure (Torus d))) =
            (∑ q : Fin d × Fin d, (Cq q : ℝ≥0∞)) * eLpNorm f p (volume : Measure (Torus d)) := by
          simp_rw [← Finset.sum_mul]
          rw [← Fintype.sum_prod_type (fun q : Fin d × Fin d ↦ (Cq q : ℝ≥0∞))]
        rw [hsum_eq]
        gcongr
        calc ∑ q : Fin d × Fin d, (Cq q : ℝ≥0∞)
            = ∑ q : Fin d × Fin d, ENNReal.ofReal (Cq q : ℝ) :=
              Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_coe_nnreal.symm
          _ = ENNReal.ofReal (∑ q : Fin d × Fin d, (Cq q : ℝ)) :=
              (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Cq _).2).symm
          _ ≤ ENNReal.ofReal C_tot := ENNReal.ofReal_le_ofReal (by dsimp only [C_tot]; linarith)

/-- Smooth imaginary fractional power $|\nabla|^{\mathrm{i}\tau} \varphi$ on complex periodic
functions. -/
def imagPowSmooth {d : ℕ} (τ : ℝ) (φ : Torus d → ℂ) : Torus d → ℂ :=
  fun z ↦ ∑' n : Fin d → ℤ,
    ((if n = 0 then 0 else (freqSq n : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) * mFourierCoeff φ n) •
      mFourier n z

theorem imagPowSmooth_def {d : ℕ} (τ : ℝ) (φ : Torus d → ℂ) :
    imagPowSmooth τ φ = fun z ↦ ∑' n : Fin d → ℤ,
      ((if n = 0 then 0 else (freqSq n : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) * mFourierCoeff φ n) •
        mFourier n z := by rfl

private theorem norm_freqSq_cpow_imag {d : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0) (α : ℝ) :
    ‖(freqSq n : ℂ) ^ (I * (α : ℂ))‖ = 1 := by
  have hpos : (0 : ℝ) < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
  rw [show (freqSq n : ℂ) = ((freqSq n : ℝ) : ℂ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp

private theorem norm_imagPow_sym_le {d : ℕ} (τ : ℝ) (n : Fin d → ℤ) :
    ‖if n = 0 then (0 : ℂ) else (freqSq n : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))‖ ≤ 1 := by
  split_ifs with hn
  · simp
  · rw [norm_freqSq_cpow_imag hn (τ / 2)]

/-- Smoothness of `imagPowSmooth τ φ` for smooth complex periodic functions. -/
theorem imagPowSmooth_mem_smoothFunctions {d : ℕ} (τ : ℝ) {φ : Torus d → ℂ}
    (hφ : φ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    imagPowSmooth τ φ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) :=
  (smooth_bounded_mul (norm_imagPow_sym_le τ) hφ).1

/-- Fourier multiplier identity for `imagPowSmooth` on smooth complex periodic functions. -/
theorem mFourierCoeff_imagPowSmooth {d : ℕ} (τ : ℝ) {φ : Torus d → ℂ}
    (hφ : φ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) (n : Fin d → ℤ) :
    mFourierCoeff (imagPowSmooth τ φ) n =
      (if n = 0 then 0 else (freqSq n : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) * mFourierCoeff φ n :=
  (smooth_bounded_mul (norm_imagPow_sym_le τ) hφ).2 n

private theorem exists_imagPow_mihlin_bound (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (τ : ℝ),
      ContDiffOn ℝ ∞ (fun η : Vec d ↦ ((‖η‖ ^ 2 : ℝ) : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) {0}ᶜ ∧
      ∀ k ≤ d + 1, ∀ ξ : Vec d, ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k
            (fun η : Vec d ↦ ((‖η‖ ^ 2 : ℝ) : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) ξ‖ ≤
          (K * (1 + |τ|) ^ (d + 1)) / ‖ξ‖ ^ k := by
  choose C hC_pos hC using fun k ↦ exists_norm_iteratedFDeriv_norm_sq_cpow_le d k
  let K : ℝ := ∑ k ∈ Finset.range (d + 2), C k
  have hK_pos : 0 < K := lt_of_lt_of_le (hC_pos 0)
    (Finset.single_le_sum (fun k _ ↦ (hC_pos k).le) (Finset.mem_range.mpr (by omega)))
  refine ⟨K, hK_pos, fun τ ↦ ⟨?_, fun k hk ξ hξ ↦ ?_⟩⟩
  · refine (contDiffOn_imagPowAux (I * ((τ / 2 : ℝ) : ℂ))).congr fun η hη ↦ ?_
    have hpos : 0 < ‖η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hη)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
      ← Complex.ofReal_log hpos.le, mul_comm]
    rfl
  · let w : ℂ := I * ((τ / 2 : ℝ) : ℂ)
    have hw_re : w.re = 0 := by simp [w]
    have hw_norm : 1 + ‖w‖ ≤ 1 + |τ| := by
      simp only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, Nat.abs_ofNat]
      linarith [abs_nonneg τ]
    have hk_le : C k ≤ K := Finset.single_le_sum (fun j _ ↦ (hC_pos j).le)
      (Finset.mem_range.mpr (by omega))
    have hpow : (1 + ‖w‖) ^ k ≤ (1 + |τ|) ^ (d + 1) :=
      (pow_le_pow_left₀ (by positivity) hw_norm k).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg τ]) hk)
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hξ_pow : ‖ξ‖ ^ (2 * w.re - (k : ℝ)) = (‖ξ‖ ^ k)⁻¹ := by
      rw [hw_re, mul_zero, zero_sub, Real.rpow_neg hn.le, Real.rpow_natCast]
    calc ‖iteratedFDeriv ℝ k (fun η : Vec d ↦ ((‖η‖ ^ 2 : ℝ) : ℂ) ^ w) ξ‖
        ≤ C k * (1 + ‖w‖) ^ k * ‖ξ‖ ^ (2 * w.re - (k : ℝ)) := hC k w hξ
      _ = C k * (1 + ‖w‖) ^ k * (‖ξ‖ ^ k)⁻¹ := by rw [hξ_pow]
      _ ≤ K * (1 + |τ|) ^ (d + 1) * (‖ξ‖ ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hk_le hpow (by positivity) hK_pos.le) (by positivity)
      _ = (K * (1 + |τ|) ^ (d + 1)) / ‖ξ‖ ^ k := (div_eq_mul_inv ..).symm

/-- **Imaginary fractional power trigonometric-polynomial $L^p(\mathbb{T}^d)$ bound**
($1 < p < \infty$): $\||\nabla|^{\mathrm{i}\tau} P\|_{L^p} \le C (1 + |\tau|)^{d + 1} \|P\|_{L^p}$
uniformly over finite mean-zero trigonometric polynomials. -/
theorem eLpNorm_torusTrigPoly_imagPow_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ), c 0 = 0 →
      eLpNorm (UnitAddTorus.torusTrigPoly S
        (fun k ↦ (if k = 0 then 0 else (freqSq k : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) * c k))
        p (volume : Measure (Torus d)) ≤
        ENNReal.ofReal (C * (1 + |τ|) ^ (d + 1)) *
          eLpNorm (UnitAddTorus.torusTrigPoly S c) p (volume : Measure (Torus d)) := by
  obtain ⟨C₀, hC₀⟩ := UnitAddTorus.eLpNorm_torusTrigPoly_mihlin_zero_mean_le
    hd (N := d + 1) (by omega) hp hp_top
  obtain ⟨K, hK_pos, hK⟩ := exists_imagPow_mihlin_bound d
  refine ⟨((C₀ : ℝ) + 1) * K, by positivity, fun τ S c hc0 ↦ ?_⟩
  let Aτ : ℝ≥0 := ⟨K * (1 + |τ|) ^ (d + 1), by positivity⟩
  have hm_eq : ∀ k : Fin d → ℤ, k ≠ 0 →
      (if k = 0 then (0 : ℂ) else (freqSq k : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) =
        (((‖WithLp.toLp 2 (fun l ↦ (k l : ℝ))‖ ^ 2 : ℝ) : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))) := by
    intro k hk; simp only [hk, ↓reduceIte, ← cast_freqSq_eq_norm_sq, Complex.ofReal_natCast]
  refine (hC₀ (hK τ).1 (A := Aτ) (hK τ).2 hm_eq S c hc0).trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C₀.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : (Aτ : ℝ) = K * (1 + |τ|) ^ (d + 1) := rfl
  rw [hval]
  have hpos : 0 ≤ K * (1 + |τ|) ^ (d + 1) := by positivity
  nlinarith

/-- **Imaginary fractional power $L^p(\mathbb{T}^d)$ bound** ($1 < p < \infty$):
$\||\nabla|^{\mathrm{i}\tau} \varphi\|_{L^p} \le C (1 + |\tau|)^{d + 1} \|\varphi\|_{L^p}$ for
smooth mean-zero complex periodic functions on $\mathbb{T}^d$. -/
theorem eLpNorm_imagPowSmooth_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) {φ : Torus d → ℂ},
      φ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) → mFourierCoeff φ 0 = 0 →
      eLpNorm (imagPowSmooth τ φ) p (volume : Measure (Torus d)) ≤
        ENNReal.ofReal (C * (1 + |τ|) ^ (d + 1)) *
          eLpNorm φ p (volume : Measure (Torus d)) := by
  obtain ⟨C₀, hC₀⟩ := eLpNorm_smooth_multiplier_zero_mean_le hd hp1 hp_top
  obtain ⟨K, hK_pos, hK⟩ := exists_imagPow_mihlin_bound d
  refine ⟨((C₀ : ℝ) + 1) * K, by positivity, fun τ {φ} hφ hφ0 ↦ ?_⟩
  let Aτ : ℝ≥0 := ⟨K * (1 + |τ|) ^ (d + 1), by positivity⟩
  let m' : (Fin d → ℤ) → ℂ := fun k ↦
    if k = 0 then 0 else (freqSq k : ℂ) ^ (I * ((τ / 2 : ℝ) : ℂ))
  have hm'_eq : ∀ k : Fin d → ℤ, k ≠ 0 →
      m' k = (((‖WithLp.toLp 2 (fun l ↦ (k l : ℝ))‖ ^ 2 : ℝ) : ℂ) ^
        (I * ((τ / 2 : ℝ) : ℂ))) := by
    intro k hk; simp only [m', hk, ↓reduceIte, ← cast_freqSq_eq_norm_sq, Complex.ofReal_natCast]
  have hbd := hC₀ (hK τ).1 (A := Aτ) (hK τ).2 hm'_eq ⟨1, norm_imagPow_sym_le τ⟩ hφ
    (imagPowSmooth_mem_smoothFunctions τ hφ) hφ0 (mFourierCoeff_imagPowSmooth τ hφ)
  refine hbd.trans ?_
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C₀.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : (Aτ : ℝ) = K * (1 + |τ|) ^ (d + 1) := rfl
  rw [hval]
  have hpos_pow : 0 ≤ K * (1 + |τ|) ^ (d + 1) := by positivity
  nlinarith

end Papers.arxiv_2610_23591
