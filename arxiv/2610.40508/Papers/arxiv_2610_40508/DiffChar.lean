module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lakshmi Lavanya, "Differentiation and
   Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group",
   arXiv:2610.40508, https://arxiv.org/abs/2610.40508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40508.DiffPDE
public import Papers.arxiv_2610_40508.ShiftChar

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LeftTranslation

/-!
# Differentiation-Property Characterisation of the Group Fourier Transform

Formalizes Subsection 4.3 (`\label{lem:limit}` and `\label{lemCD}`) and the main differentiation
characterisation theorem (`\label{thm:main-diff}`) of R. Lakshmi Lavanya, *Differentiation and
Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group*
(`arXiv:2610.40508`), together with a concrete non-vacuity witness.

## Main declarations

- `exists_left_mul_schrodingerRep_of_diff`: passage to the $\varepsilon \to 0$ limit on smoothed
  kernels (`\label{lem:limit}`), yielding $D(\lambda) \in \mathcal{B}(L^2(\mathbb{R}^n))$ with
  $\|D(\lambda)\|_{\mathrm{op}} \le \|k_\lambda\|_\infty$ and
  $k_\lambda(z, t) = D(\lambda)\pi_\lambda(z, t)$ a.e.
- `diff_kernel_factor_eq_id`: identification of $B(f)(\lambda) = D(\lambda)\pi_\lambda(f)$ and
  $D(\lambda) = I$ a.e. under the Heisenberg Dirac delta property (`\label{lemCD}`).
- `heisenberg_diff_char`, `heisenberg_diff_char_ae`: differentiation-based characterisation of
  the group Fourier transform on $\mathbb{H}^n$ (`\label{thm:main-diff}`).
- `groupFourierTransformWeak_diff_witness`: concrete non-vacuity witness showing
  `groupFourierTransformWeak n` is nonzero and satisfies both hypotheses of `heisenberg_diff_char`.

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 4, Theorem `\label{thm:main-diff}`
  (lines 493--499) and Subsection 4.3 (`\label{lem:limit}` and `\label{lemCD}`, lines 726--793).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2610_40508

local instance (n : ℕ) : Nonempty (IdentityNhdsHn n) := ⟨⟨Set.univ, isOpen_univ, mem_univ _⟩⟩
local instance (n : ℕ) : IsCodirectedOrder (IdentityNhdsHn n) where
  directed U V := ⟨⟨U.1 ∩ V.1, U.2.1.inter V.2.1, ⟨U.2.2, V.2.2⟩⟩,
    Set.inter_subset_left, Set.inter_subset_right⟩

section DiffLimit

variable {n : ℕ}

private def compactBox (n m : ℕ) : Set (HeisenbergHn n) :=
  (HeisenbergHn.toProd n) ⁻¹'
    (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) ((2 : ℝ) ^ (m + 1)) ×ˢ
      Metric.closedBall (0 : ℝ) ((2 : ℝ) ^ (m + 1)))

private lemma isCompact_compactBox (n m : ℕ) : IsCompact (compactBox n m) :=
  (HeisenbergHn.toProd n).isProperMap.isCompact_preimage
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

private lemma measurableSet_compactBox (n m : ℕ) : MeasurableSet (compactBox n m) :=
  (isCompact_compactBox n m).measurableSet

private lemma compactBox_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    compactBox n m₁ ⊆ compactBox n m₂ := by
  intro g hg
  simp only [compactBox, Set.mem_preimage, HeisenbergHn.toProd_apply, Set.mem_prod,
    Metric.mem_closedBall, dist_zero_right] at hg ⊢
  have hpow : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ (m₂ + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h 1)
  exact ⟨hg.1.trans hpow, hg.2.trans hpow⟩

private lemma iUnion_compactBox_eq_univ (n : ℕ) : ⋃ m : ℕ, compactBox n m = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨m, hm⟩ := exists_nat_ge (max ‖g.horiz‖ ‖g.vert‖)
  refine ⟨m, ?_⟩
  simp only [compactBox, Set.mem_preimage, HeisenbergHn.toProd_apply, Set.mem_prod,
    Metric.mem_closedBall, dist_zero_right]
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
  exact ⟨(le_max_left _ _).trans (hm.trans hpow), (le_max_right _ _).trans (hm.trans hpow)⟩

private lemma inv_mul_mem_compactBox_succ {n m : ℕ} {g h : HeisenbergHn n}
    (hg : g ∈ compactBox n m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hh : h ∈ tsupport (mollifierFun n ε)) :
    h⁻¹ * g ∈ compactBox n (m + 1) := by
  simp only [compactBox, Set.mem_preimage, HeisenbergHn.toProd_apply, Set.mem_prod,
    Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hg ⊢
  obtain ⟨hh1, hh2⟩ := tsupport_mollifierFun_subset n hε hh
  have hh1' : ‖h.horiz‖ ≤ 1 := hh1.trans hε1
  have hh2' : |h.vert| ≤ 1 := hh2.trans (by nlinarith)
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le m))
    simpa only [pow_one] using h1
  refine ⟨?_, ?_⟩
  · calc ‖(h⁻¹ * g).horiz‖ = ‖-h.horiz + g.horiz‖ := rfl
      _ ≤ ‖-h.horiz‖ + ‖g.horiz‖ := norm_add_le _ _
      _ = ‖h.horiz‖ + ‖g.horiz‖ := by rw [norm_neg]
      _ ≤ 1 + (2 : ℝ) ^ (m + 1) := add_le_add hh1' hg.1
      _ ≤ (2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (m + 1) := by linarith
      _ = (2 : ℝ) ^ (m + 1 + 1) := by rw [pow_succ]; ring
  · have him : |(inner ℂ g.horiz (-h.horiz)).im| ≤ (2 : ℝ) ^ (m + 1) :=
      (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
        rw [norm_neg]
        calc ‖g.horiz‖ * ‖h.horiz‖ ≤ (2 : ℝ) ^ (m + 1) * 1 :=
              mul_le_mul hg.1 hh1' (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (m + 1) := mul_one _))
    calc |(h⁻¹ * g).vert| = |-h.vert + g.vert + (1 / 2 : ℝ) * (inner ℂ g.horiz (-h.horiz)).im| :=
          rfl
      _ ≤ |-h.vert + g.vert| + |(1 / 2 : ℝ) * (inner ℂ g.horiz (-h.horiz)).im| := abs_add_le _ _
      _ ≤ |-h.vert| + |g.vert| + (1 / 2 : ℝ) * |(inner ℂ g.horiz (-h.horiz)).im| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact add_le_add (abs_add_le (-h.vert) g.vert) le_rfl
      _ ≤ 1 + (2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) := by
          rw [abs_neg]
          linarith
      _ ≤ (2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (m + 1) := by linarith
      _ = (2 : ℝ) ^ (m + 1 + 1) := by rw [pow_succ]; ring

private lemma integrable_mollifierFun_local (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (mollifierFun n ε) (haarMeasure n) :=
  ((contDiff_mollifierFun n ε).continuous.comp
    (HeisenbergHn.toProd n).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierFun n hε)

private lemma smoothKernelPairing_sub_eq_indicator_mk
    {k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)} {C : ℝ}
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (φ ψ : L2Rn n) {m : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {g : HeisenbergHn n} (hg : g ∈ compactBox n m) :
    let u_m : HeisenbergHn n → ℂ := (hk_meas φ ψ).mk (fun x ↦ l2Pairing (k x φ) ψ)
    let v : HeisenbergHn n → ℂ := (compactBox n (m + 1)).indicator u_m
    smoothKernelPairing n k ε g φ ψ - u_m g =
      ∫ h, (mollifierFun n ε h : ℂ) * (v (h⁻¹ * g) - v g) ∂(haarMeasure n) := by
  intro u_m v
  have hu_ae : (fun x ↦ l2Pairing (k x φ) ψ) =ᵐ[haarMeasure n] u_m := (hk_meas φ ψ).ae_eq_mk
  have hv_g : v g = u_m g :=
    Set.indicator_of_mem (compactBox_mono (Nat.le_succ m) hg) u_m
  have h1 : (∫ h, (mollifierFun n ε h : ℂ) ∂(haarMeasure n)) * u_m g = u_m g := by
    simp_rw [← Complex.ofRealCLM_apply]
    rw [ContinuousLinearMap.integral_comp_comm _ (integrable_mollifierFun_local n hε),
      integral_mollifierFun_eq_one n hε]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
  have hint_const : Integrable (fun h ↦ (mollifierFun n ε h : ℂ) * u_m g) (haarMeasure n) :=
    (Complex.ofRealCLM.integrable_comp (integrable_mollifierFun_local n hε)).mul_const (u_m g)
  have hint_raw : Integrable
      (fun h ↦ (mollifierFun n ε h : ℂ) * l2Pairing (k (h⁻¹ * g) φ) ψ) (haarMeasure n) :=
    smoothKernelPairing_integrable k hk_bd hk_meas hε g φ ψ
  have hmp : MeasurePreserving (fun h : HeisenbergHn n ↦ h⁻¹ * g)
      (haarMeasure n) (haarMeasure n) :=
    (measurePreserving_mul_right n g).comp (measurePreserving_inv n)
  have hint_ae : (fun h ↦ (mollifierFun n ε h : ℂ) * l2Pairing (k (h⁻¹ * g) φ) ψ) =ᵐ[haarMeasure n]
      fun h ↦ (mollifierFun n ε h : ℂ) * v (h⁻¹ * g) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hu_ae] with h hh
    by_cases hsupp : h ∈ tsupport (mollifierFun n ε)
    · dsimp only [v]
      rw [Set.indicator_of_mem (inv_mul_mem_compactBox_succ hg hε hε1 hsupp)]
      exact congrArg ((mollifierFun n ε h : ℂ) * ·) hh
    · simp only [image_eq_zero_of_notMem_tsupport hsupp, Complex.ofReal_zero, zero_mul]
  have hint_left : Integrable (fun h ↦ (mollifierFun n ε h : ℂ) * v (h⁻¹ * g)) (haarMeasure n) :=
    hint_raw.congr hint_ae
  have hsub : smoothKernelPairing n k ε g φ ψ - u_m g =
      ∫ h, ((mollifierFun n ε h : ℂ) * v (h⁻¹ * g) - (mollifierFun n ε h : ℂ) * u_m g)
        ∂(haarMeasure n) := by
    rw [smoothKernelPairing_def, integral_sub hint_left hint_const, integral_mul_const, h1,
      integral_congr_ae hint_ae]
  rw [hsub]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  dsimp only
  rw [hv_g, mul_sub]

private lemma lintegral_leftTranslation_enorm_eq {v : HeisenbergHn n → ℂ}
    (hv : Integrable v (haarMeasure n)) (h : HeisenbergHn n) :
    ∫⁻ g, ‖v (h⁻¹ * g) - v g‖ₑ ∂(haarMeasure n) =
      ENNReal.ofReal ‖MeasureTheory.Lp.leftTranslation (haarMeasure n) 1 ℂ h (hv.toL1 v) -
        hv.toL1 v‖ := by
  set V : Lp ℂ 1 (haarMeasure n) := hv.toL1 v
  have hae1 : (fun g ↦ v (h⁻¹ * g)) =ᵐ[haarMeasure n]
      (MeasureTheory.Lp.leftTranslation (haarMeasure n) 1 ℂ h V : HeisenbergHn n → ℂ) := by
    filter_upwards [(measurePreserving_mul_left n h⁻¹).quasiMeasurePreserving.ae hv.coeFn_toL1,
      MeasureTheory.Lp.coeFn_leftTranslation (μ := haarMeasure n) (p := 1) (𝕜 := ℂ) h V] with
      g hg1 hg2
    exact hg1.symm.trans hg2.symm
  have hae2 : (fun g ↦ v (h⁻¹ * g) - v g) =ᵐ[haarMeasure n]
      ⇑(MeasureTheory.Lp.leftTranslation (haarMeasure n) 1 ℂ h V - V) := by
    have hv_ae : V =ᵐ[haarMeasure n] v := hv.coeFn_toL1
    filter_upwards [hae1, hv_ae,
      Lp.coeFn_sub (MeasureTheory.Lp.leftTranslation (haarMeasure n) 1 ℂ h V) V] with
      g hg1 hg2 hg3
    simp only [hg1, ← hg2, hg3, Pi.sub_apply]
  have hl : ∫⁻ g, ‖v (h⁻¹ * g) - v g‖ₑ ∂(haarMeasure n) =
      eLpNorm (MeasureTheory.Lp.leftTranslation (haarMeasure n) 1 ℂ h V - V) 1
        (haarMeasure n) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    exact lintegral_congr_ae (hae2.mono fun g hg ↦ by simp only [hg])
  rw [hl, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

private lemma integrable_indicator_mk_compactBox
    {k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)} {C : ℝ}
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (φ ψ : L2Rn n) (m : ℕ) :
    Integrable ((compactBox n (m + 1)).indicator
      ((hk_meas φ ψ).mk (fun x ↦ l2Pairing (k x φ) ψ))) (haarMeasure n) := by
  let u_m := (hk_meas φ ψ).mk (fun x ↦ l2Pairing (k x φ) ψ)
  have hv_meas : Measurable ((compactBox n (m + 1)).indicator u_m) :=
    (hk_meas φ ψ).stronglyMeasurable_mk.measurable.indicator (measurableSet_compactBox n (m + 1))
  refine ((integrableOn_const (hs := (isCompact_compactBox n (m + 1)).measure_lt_top.ne)
    (C := |C| * ‖φ‖ * ‖ψ‖)).integrable_indicator
    (measurableSet_compactBox n (m + 1))).mono' hv_meas.aestronglyMeasurable ?_
  filter_upwards [(hk_meas φ ψ).ae_eq_mk] with x hx
  by_cases hxm : x ∈ compactBox n (m + 1)
  · simp only [Set.indicator_of_mem hxm]
    rw [← hx, l2Pairing_def]
    calc ‖⟪ψ, k x φ⟫_ℂ‖ ≤ ‖ψ‖ * ‖k x φ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖k x‖ * ‖φ‖) := mul_le_mul_of_nonneg_left ((k x).le_opNorm φ) (norm_nonneg _)
      _ ≤ ‖ψ‖ * (|C| * ‖φ‖) := by gcongr; exact (hk_bd x).trans (le_abs_self C)
      _ = |C| * ‖φ‖ * ‖ψ‖ := by ring
  · simp only [Set.indicator_of_notMem hxm, norm_zero]
    positivity

private lemma eLpNorm_smoothKernelPairing_compactBox_le
    {k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)} {C : ℝ}
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (φ ψ : L2Rn n) (m : ℕ) {r₀ ηr ε : ℝ} (hr₀_pos : 0 < r₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε_r₀ : ε ≤ r₀ / 2) (hε_sq : ε ^ 2 ≤ r₀ / 2)
    (hr₀_ball : ∀ h : HeisenbergHn n,
      HeisenbergHn.toProd n h ∈ Metric.ball ((0 : EuclideanSpace ℂ (Fin n)), (0 : ℝ)) r₀ →
        ‖MeasureTheory.Lp.leftTranslation (haarMeasure n) 1 ℂ h
            ((integrable_indicator_mk_compactBox hk_bd hk_meas φ ψ m).toL1 _) -
          (integrable_indicator_mk_compactBox hk_bd hk_meas φ ψ m).toL1 _‖ < ηr) :
    eLpNorm (fun g ↦ smoothKernelPairing n k ε g φ ψ - l2Pairing (k g φ) ψ) 1
      ((haarMeasure n).restrict (compactBox n m)) ≤ ENNReal.ofReal ηr := by
  let u_m := (hk_meas φ ψ).mk (fun x ↦ l2Pairing (k x φ) ψ)
  let v := (compactBox n (m + 1)).indicator u_m
  have hv_meas : Measurable v :=
    (hk_meas φ ψ).stronglyMeasurable_mk.measurable.indicator (measurableSet_compactBox n (m + 1))
  have hv_int : Integrable v (haarMeasure n) :=
    integrable_indicator_mk_compactBox hk_bd hk_meas φ ψ m
  let V : Lp ℂ 1 (haarMeasure n) := hv_int.toL1 v
  let δ_norm : HeisenbergHn n → ℝ :=
    fun h ↦ ‖MeasureTheory.Lp.leftTranslation (haarMeasure n) 1 ℂ h V - V‖
  have hmeas_diff : AEStronglyMeasurable
      (fun g ↦ smoothKernelPairing n k ε g φ ψ - l2Pairing (k g φ) ψ)
      ((haarMeasure n).restrict (compactBox n m)) :=
    (((contDiff_smoothKernelOp n k (le_trans (norm_nonneg (k 1)) (hk_bd 1)) hk_bd hk_meas
      ε hε φ ψ).continuous.comp (HeisenbergHn.toProd n).continuous).aestronglyMeasurable.congr
      (.of_forall fun g ↦ l2Pairing_smoothKernelOp n k _ hk_bd hk_meas ε hε g φ ψ)).sub
      (hk_meas φ ψ).restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas_diff]
  have hae_res : ∀ᵐ g ∂((haarMeasure n).restrict (compactBox n m)),
      ‖smoothKernelPairing n k ε g φ ψ - l2Pairing (k g φ) ψ‖ₑ ≤
        ∫⁻ h, ENNReal.ofReal (mollifierFun n ε h) * ‖v (h⁻¹ * g) - v g‖ₑ ∂(haarMeasure n) := by
    filter_upwards [ae_restrict_mem (measurableSet_compactBox n m),
      ae_restrict_of_ae (hk_meas φ ψ).ae_eq_mk] with g hgm hgu
    rw [hgu, smoothKernelPairing_sub_eq_indicator_mk hk_bd hk_meas φ ψ hε hε1 hgm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun h ↦ ?_)
    rw [eNorm_mul, eNorm_eq_nnNorm, Complex.nnNorm_real,
      Real.nnNorm_of_nonneg (mollifierFun_nonneg n hε h), ENNReal.ofReal,
      Real.toNNReal_of_nonneg (mollifierFun_nonneg n hε h)]
  have hF_meas : AEMeasurable
      (fun p : HeisenbergHn n × HeisenbergHn n ↦
        ENNReal.ofReal (mollifierFun n ε p.1) * ‖v (p.1⁻¹ * p.2) - v p.2‖ₑ)
      ((haarMeasure n).prod (haarMeasure n)) := by
    have hm1 : Measurable fun p : HeisenbergHn n × HeisenbergHn n ↦
        ENNReal.ofReal (mollifierFun n ε p.1) :=
      ENNReal.measurable_ofReal.comp (((contDiff_mollifierFun n ε).continuous.comp
        (HeisenbergHn.toProd n).continuous).comp continuous_fst).measurable
    have hm2 : Measurable fun p : HeisenbergHn n × HeisenbergHn n ↦ ‖v (p.1⁻¹ * p.2) - v p.2‖ₑ :=
      ((hv_meas.comp (continuous_fst.inv.mul continuous_snd).measurable).sub
        (hv_meas.comp continuous_snd.measurable)).eNorm
    exact (hm1.mul hm2).aemeasurable
  calc ∫⁻ g in compactBox n m, ‖smoothKernelPairing n k ε g φ ψ - l2Pairing (k g φ) ψ‖ₑ
        ∂(haarMeasure n)
      ≤ ∫⁻ g in compactBox n m,
          ∫⁻ h, ENNReal.ofReal (mollifierFun n ε h) * ‖v (h⁻¹ * g) - v g‖ₑ ∂(haarMeasure n)
          ∂(haarMeasure n) := lintegral_mono_ae hae_res
    _ ≤ ∫⁻ g, ∫⁻ h, ENNReal.ofReal (mollifierFun n ε h) * ‖v (h⁻¹ * g) - v g‖ₑ
          ∂(haarMeasure n) ∂(haarMeasure n) :=
        setLIntegral_le_lintegral (compactBox n m) _
    _ = ∫⁻ h, ∫⁻ g, ENNReal.ofReal (mollifierFun n ε h) * ‖v (h⁻¹ * g) - v g‖ₑ
          ∂(haarMeasure n) ∂(haarMeasure n) :=
        (lintegral_lintegral_swap hF_meas).symm
    _ = ∫⁻ h, ENNReal.ofReal (mollifierFun n ε h) * ENNReal.ofReal (δ_norm h)
          ∂(haarMeasure n) :=
        lintegral_congr fun h ↦ by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_leftTranslation_enorm_eq hv_int h]
    _ ≤ ∫⁻ h, ENNReal.ofReal (mollifierFun n ε h) * ENNReal.ofReal ηr ∂(haarMeasure n) := by
        refine lintegral_mono fun h ↦ ?_
        by_cases hsupp : h ∈ tsupport (mollifierFun n ε)
        · obtain ⟨hh1, hh2⟩ := tsupport_mollifierFun_subset n hε hsupp
          have hball : HeisenbergHn.toProd n h ∈
              Metric.ball ((0 : EuclideanSpace ℂ (Fin n)), (0 : ℝ)) r₀ := by
            rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
            exact max_lt (lt_of_le_of_lt (hh1.trans hε_r₀) (half_lt_self hr₀_pos))
              (lt_of_le_of_lt (hh2.trans hε_sq) (half_lt_self hr₀_pos))
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hr₀_ball h hball).le) zero_le
        · simp only [image_eq_zero_of_notMem_tsupport hsupp, ENNReal.ofReal_zero, zero_mul, le_rfl]
    _ = ENNReal.ofReal ηr := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_mollifierFun_local n hε)
            (.of_forall (mollifierFun_nonneg n hε)),
          integral_mollifierFun_eq_one n hε, ENNReal.ofReal_one, one_mul]

private lemma tendsto_eLpNorm_smoothKernelPairing_compactBox
    {k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)} {C : ℝ}
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (φ ψ : L2Rn n) (m : ℕ) :
    Tendsto (fun ε ↦ eLpNorm
        (fun g ↦ smoothKernelPairing n k ε g φ ψ - l2Pairing (k g φ) ψ) 1
        ((haarMeasure n).restrict (compactBox n m)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let V := (integrable_indicator_mk_compactBox hk_bd hk_meas φ ψ m).toL1 _
  let δ_norm : HeisenbergHn n → ℝ :=
    fun h ↦ ‖MeasureTheory.Lp.leftTranslation (haarMeasure n) 1 ℂ h V - V‖
  have hδ_cont : Continuous δ_norm :=
    continuous_norm.comp
      ((MeasureTheory.Lp.continuous_leftTranslation_apply (μ := haarMeasure n) (p := 1)
        (𝕜 := ℂ) ENNReal.one_ne_top V).sub continuous_const)
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨ηe, hηe_pos, hηe_lt⟩ := exists_between hη
  let ηr : ℝ := ηe.toReal
  have hηr_pos : 0 < ηr := ENNReal.toReal_pos hηe_pos.ne' (ne_top_of_lt hηe_lt)
  have hηr_le : ENNReal.ofReal ηr ≤ η := by
    rw [ENNReal.ofReal_toReal (ne_top_of_lt hηe_lt)]
    exact hηe_lt.le
  have hopen_prod : IsOpen ((HeisenbergHn.toProd n).symm ⁻¹'
      {h : HeisenbergHn n | δ_norm h < ηr}) :=
    (HeisenbergHn.toProd n).symm.isOpen_preimage.mpr (isOpen_lt hδ_cont continuous_const)
  have h1_prod : ((0 : EuclideanSpace ℂ (Fin n)), (0 : ℝ)) ∈
      (HeisenbergHn.toProd n).symm ⁻¹' {h : HeisenbergHn n | δ_norm h < ηr} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, δ_norm,
      show (HeisenbergHn.toProd n).symm (0, 0) = (1 : HeisenbergHn n) from rfl,
      map_one, LinearIsometryEquiv.coe_one, id_eq, sub_self, norm_zero]
    exact hηr_pos
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hopen_prod _ h1_prod
  let ε₀ : ℝ := min 1 (min (r₀ / 2) (Real.sqrt (r₀ / 2)))
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε_mem
  have hε : 0 < ε := hε_mem.1
  have hε1 : ε ≤ 1 := hε_mem.2.le.trans (min_le_left _ _)
  have hε_r₀ : ε ≤ r₀ / 2 := hε_mem.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_sq : ε ^ 2 ≤ r₀ / 2 := by
    have h1 : ε ≤ Real.sqrt (r₀ / 2) :=
      hε_mem.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ε ^ 2 ≤ (Real.sqrt (r₀ / 2)) ^ 2 := pow_le_pow_left₀ hε.le h1 2
      _ = r₀ / 2 := Real.sq_sqrt (by positivity)
  refine (eLpNorm_smoothKernelPairing_compactBox_le hk_bd hk_meas φ ψ m hr₀_pos hε hε1 hε_r₀
    hε_sq fun h hh ↦ ?_).trans hηr_le
  have hsymm : (HeisenbergHn.toProd n).symm (HeisenbergHn.toProd n h) = h :=
    (HeisenbergHn.toProd n).symm_apply_apply h
  have hlt := hr₀_ball hh
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsymm] at hlt
  exact hlt

private lemma exists_diag_subseq_ae {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Countable ι] [Nonempty ι]
    (μ : ι → Measure X) (f : ι → ℕ → X → ℂ) (g : ι → X → ℂ)
    (hl1 : ∀ i, Tendsto (fun r ↦ eLpNorm (f i r - g i) 1 (μ i)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ i : ι, ∀ᵐ x ∂(μ i), Tendsto (fun r ↦ f i (ns r) x) atTop (𝓝 (g i x)) := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat ι
  have hstep : ∀ (i : ι) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ᵐ x ∂(μ i), Tendsto (fun k ↦ f i (φ (ψ k)) x) atTop (𝓝 (g i x)) := fun i φ hφ ↦ by
    have hcomp : Tendsto (fun k ↦ eLpNorm (f i (φ k) - g i) 1 (μ i)) atTop (𝓝 0) :=
      (hl1 i).comp hφ.tendsto_atTop
    exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hcomp).exists_seq_tendsto_ae
  let stepFn : ℕ → { φ : ℕ → ℕ // StrictMono φ } → { φ : ℕ → ℕ // StrictMono φ } := fun s c ↦
    let h := hstep (enum s) c.1 c.2
    ⟨c.1 ∘ Classical.choose h, c.2.comp (Classical.choose_spec h).1⟩
  let chain : ℕ → { φ : ℕ → ℕ // StrictMono φ } := Nat.rec ⟨id, strictMono_id⟩ stepFn
  have hchain_tail : ∀ s d : ℕ, ∃ tail : ℕ → ℕ, StrictMono tail ∧
      (chain (s + d)).1 = (chain s).1 ∘ tail := by
    intro s d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨tail, htail_mono, htail_eq⟩ := ih
      generalize h_next : Classical.choose (hstep (enum (s + d)) (chain (s + d)).1
        (chain (s + d)).2) = ψ
      have hψ_mono : StrictMono ψ := by
        rw [← h_next]
        exact (Classical.choose_spec (hstep (enum (s + d)) (chain (s + d)).1
          (chain (s + d)).2)).1
      refine ⟨tail ∘ ψ, htail_mono.comp hψ_mono, ?_⟩
      rw [← Nat.add_assoc]
      dsimp only [chain, stepFn]
      rw [h_next, htail_eq, Function.comp_assoc]
  let ns : ℕ → ℕ := fun r ↦ (chain r).1 r
  have hns_mono : StrictMono ns := by
    refine strictMono_nat_of_lt_succ fun r ↦ ?_
    let h := hstep (enum r) (chain r).1 (chain r).2
    have hψ_mono : StrictMono (Classical.choose h) := (Classical.choose_spec h).1
    have h1 : (chain r).1 r ≤ (chain r).1 (Classical.choose h r) :=
      (chain r).2.monotone (hψ_mono.id_le r)
    have h2 : (chain (r + 1)).1 r < (chain (r + 1)).1 (r + 1) :=
      (chain (r + 1)).2 (Nat.lt_succ_self r)
    exact h1.trans_lt h2
  refine ⟨ns, hns_mono, fun i ↦ ?_⟩
  obtain ⟨s, rfl⟩ := henum i
  have hae_s : ∀ᵐ x ∂(μ (enum s)),
      Tendsto (fun k ↦ f (enum s) ((chain (s + 1)).1 k) x) atTop (𝓝 (g (enum s) x)) :=
    (Classical.choose_spec (hstep (enum s) (chain s).1 (chain s).2)).2
  filter_upwards [hae_s] with x hx
  rw [← tendsto_add_atTop_iff_nat (s + 1)]
  choose tail htail_mono htail_eq using fun m : ℕ ↦ hchain_tail (s + 1) m
  let k : ℕ → ℕ := fun m ↦ tail m (m + (s + 1))
  have hk_tendsto : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (Nat.le_add_right m (s + 1)).trans ((htail_mono m).id_le _))
      tendsto_id
  have heq : (fun m ↦ f (enum s) (ns (m + (s + 1))) x) =
      (fun j ↦ f (enum s) ((chain (s + 1)).1 j) x) ∘ k := funext fun m ↦ by
    dsimp only [ns, k, Function.comp_apply]
    rw [Nat.add_comm m (s + 1), htail_eq m, Function.comp_apply]
  rw [heq]
  exact hx.comp hk_tendsto

private lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι)
    (a : ι → ℕ → ℂ) (l : ι → ℂ) (h : ∀ i ∈ s, Tendsto (a i) atTop (𝓝 (l i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, a i r) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_l2Pairing_of_hermiteBasis_tendsto {C : ℝ}
    {K : ℕ → L2Rn n →L[ℂ] L2Rn n} {T : L2Rn n →L[ℂ] L2Rn n}
    (hK_bd : ∀ r, ‖K r‖ ≤ C) (hT_bd : ‖T‖ ≤ C)
    (hb : ∀ α β : Fin n → ℕ,
      Tendsto (fun r ↦ l2Pairing (K r (hermiteBasis n α)) (hermiteBasis n β)) atTop
        (𝓝 (l2Pairing (T (hermiteBasis n α)) (hermiteBasis n β))))
    (w : L2Rn n) (β : Fin n → ℕ) :
    Tendsto (fun r ↦ l2Pairing (K r w) (hermiteBasis n β)) atTop
      (𝓝 (l2Pairing (T w) (hermiteBasis n β))) := by
  let b := hermiteBasis n
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC1 : 0 < |C| + 1 := by positivity
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp (b.hasSum_repr w)
    (ε / (3 * (|C| + 1))) (by positivity)
  have hw_err : dist (∑ γ ∈ s, b.repr w γ • b γ) w < ε / (3 * (|C| + 1)) := hs s le_rfl
  let w₀ : L2Rn n := ∑ γ ∈ s, b.repr w γ • b γ
  have hb_norm : ‖b β‖ = 1 := b.orthonormal.norm_eq_one β
  have herr_op : ∀ A : L2Rn n →L[ℂ] L2Rn n, ‖A‖ ≤ C →
      ‖l2Pairing (A w) (b β) - l2Pairing (A w₀) (b β)‖ < ε / 3 := fun A hA ↦ by
    rw [← l2Pairing_sub_left, ← map_sub, l2Pairing_def]
    calc ‖⟪b β, A (w - w₀)⟫_ℂ‖ ≤ ‖b β‖ * ‖A (w - w₀)‖ := norm_inner_le_norm _ _
      _ = ‖A (w - w₀)‖ := by rw [hb_norm, one_mul]
      _ ≤ ‖A‖ * ‖w - w₀‖ := A.le_opNorm _
      _ ≤ (|C| + 1) * dist w₀ w := by
          rw [dist_eq_norm, norm_sub_rev]
          exact mul_le_mul ((hA.trans (le_abs_self C)).trans (by linarith)) le_rfl
            (norm_nonneg _) hC1.le
      _ < (|C| + 1) * (ε / (3 * (|C| + 1))) := mul_lt_mul_of_pos_left hw_err hC1
      _ = ε / 3 := by field_simp [hC1.ne']
  have hsum_lim :
      Tendsto (fun r ↦ l2Pairing (K r w₀) (b β)) atTop (𝓝 (l2Pairing (T w₀) (b β))) := by
    have heqK : (fun r ↦ l2Pairing (K r w₀) (b β)) =
        fun r ↦ ∑ γ ∈ s, b.repr w γ * l2Pairing (K r (b γ)) (b β) := funext fun r ↦ by
      dsimp only [w₀]
      simp only [map_sum, map_smul, l2Pairing_def, inner_sum, inner_smul_right]
    have heqT : l2Pairing (T w₀) (b β) =
        ∑ γ ∈ s, b.repr w γ * l2Pairing (T (b γ)) (b β) := by
      dsimp only [w₀]
      simp only [map_sum, map_smul, l2Pairing_def, inner_sum, inner_smul_right]
    rw [heqK, heqT]
    exact tendsto_finset_sum_complex s _ _ fun γ _ ↦ (hb γ β).const_mul (b.repr w γ)
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hsum_lim (ε / 3) (by positivity)
  refine ⟨R₀, fun r hr ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 := herr_op (K r) (hK_bd r)
  have h2 := hR₀ r hr
  rw [dist_eq_norm] at h2
  have h3 := herr_op T hT_bd
  rw [norm_sub_rev] at h3
  calc ‖l2Pairing (K r w) (b β) - l2Pairing (T w) (b β)‖
      = ‖(l2Pairing (K r w) (b β) - l2Pairing (K r w₀) (b β)) +
          (l2Pairing (K r w₀) (b β) - l2Pairing (T w₀) (b β)) +
          (l2Pairing (T w₀) (b β) - l2Pairing (T w) (b β))‖ := by ring_nf
    _ ≤ ‖(l2Pairing (K r w) (b β) - l2Pairing (K r w₀) (b β)) +
          (l2Pairing (K r w₀) (b β) - l2Pairing (T w₀) (b β))‖ +
          ‖l2Pairing (T w₀) (b β) - l2Pairing (T w) (b β)‖ := norm_add_le _ _
    _ ≤ ‖l2Pairing (K r w) (b β) - l2Pairing (K r w₀) (b β)‖ +
          ‖l2Pairing (K r w₀) (b β) - l2Pairing (T w₀) (b β)‖ +
          ‖l2Pairing (T w₀) (b β) - l2Pairing (T w) (b β)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma l2Pairing_eq_of_hermiteBasis_diff {A B : L2Rn n →L[ℂ] L2Rn n}
    (h : ∀ α β : Fin n → ℕ,
      l2Pairing (A (hermiteBasis n α)) (hermiteBasis n β) =
        l2Pairing (B (hermiteBasis n α)) (hermiteBasis n β)) : A = B := by
  have hvec : ∀ α : Fin n → ℕ, A (hermiteBasis n α) = B (hermiteBasis n α) := fun α ↦ by
    refine (hermiteBasis n).repr.injective ?_
    ext β
    rw [(hermiteBasis n).repr_apply_apply, (hermiteBasis n).repr_apply_apply]
    exact h α β
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range (hermiteBasis n)), A φ = B φ := fun φ hφ ↦ by
    induction hφ using Submodule.span_induction with
    | mem x hx => obtain ⟨α, rfl⟩ := hx; exact hvec α
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
    | smul c _ _ ih => simp [ih]
  have hdense : DenseRange (Submodule.span ℂ (Set.range (hermiteBasis n))).subtype := by
    change DenseRange (Subtype.val : Submodule.span ℂ (Set.range (hermiteBasis n)) → L2Rn n)
    rw [denseRange_subtype_val]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (hermiteBasis n).dense_span
  ext1 φ
  exact hdense.induction_on φ (isClosed_eq A.continuous B.continuous) fun ⟨u, hu⟩ ↦ hspan u hu

/-- Passage to the limit (`\label{lem:limit}`): if $k_\lambda$ is a bounded weakly measurable
kernel satisfying the differentiation identities on Schwartz functions, then there exists
$D(\lambda) \in \mathcal{B}(L^2(\mathbb{R}^n))$ with $\|D(\lambda)\|_{\mathrm{op}} \le C$
such that $k_\lambda(z, t) = D(\lambda)\,\pi_\lambda(z, t)$ for a.e. $(z, t) \in \mathbb{H}^n$. -/
theorem exists_left_mul_schrodingerRep_of_diff [NeZero n]
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) (lam : ℝ)
    (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) {C : ℝ} (hC : 0 ≤ C)
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (hk_rep : ∀ (f : L1Hn n) (φ ψ : L2Rn n), l2Pairing (B_lam f φ) ψ =
      ∫ g, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n))
    (hdiff : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) ∧
      B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ))) :
    ∃ D : L2Rn n →L[ℂ] L2Rn n, ‖D‖ ≤ C ∧
      ∀ᵐ g ∂(haarMeasure n), k g = D ∘L schrodingerRep n lam g := by
  let b := hermiteBasis n
  let ε₀ : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
  have hε₀_pos : ∀ r : ℕ, 0 < ε₀ r := fun r ↦ by dsimp only [ε₀]; positivity
  have hε₀_tendsto : Tendsto ε₀ atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall hε₀_pos)
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  let Idx := ℕ × (Fin n → ℕ) × (Fin n → ℕ)
  have : Nonempty Idx := ⟨(0, 0, 0)⟩
  obtain ⟨ns, _, hns_ae⟩ := exists_diag_subseq_ae
    (fun idx : Idx ↦ (haarMeasure n).restrict (compactBox n idx.1))
    (fun idx : Idx ↦ fun r g ↦ smoothKernelPairing n k (ε₀ r) g (b idx.2.1) (b idx.2.2))
    (fun idx : Idx ↦ fun g ↦ l2Pairing (k g (b idx.2.1)) (b idx.2.2))
    (fun idx ↦ (tendsto_eLpNorm_smoothKernelPairing_compactBox hk_bd hk_meas
      (b idx.2.1) (b idx.2.2) idx.1).comp hε₀_tendsto)
  let ε : ℕ → ℝ := fun r ↦ ε₀ (ns r)
  have hε_pos : ∀ r : ℕ, 0 < ε r := fun r ↦ hε₀_pos (ns r)
  let Good : HeisenbergHn n → Prop := fun g ↦
    ∀ α β : Fin n → ℕ,
      Tendsto (fun r ↦ smoothKernelPairing n k (ε r) g (b α) (b β)) atTop
        (𝓝 (l2Pairing (k g (b α)) (b β)))
  have hae_good : ∀ᵐ g ∂(haarMeasure n), Good g := by
    have hae_m : ∀ m : ℕ, ∀ᵐ g ∂(haarMeasure n), g ∈ compactBox n m → Good g := fun m ↦ by
      have hae_all : ∀ᵐ g ∂((haarMeasure n).restrict (compactBox n m)), Good g :=
        ae_all_iff.mpr fun α ↦ ae_all_iff.mpr fun β ↦ hns_ae (m, α, β)
      exact (ae_restrict_iff' (measurableSet_compactBox n m)).mp hae_all
    filter_upwards [ae_all_iff.mpr hae_m] with g hg
    have hg_mem : g ∈ ⋃ m : ℕ, compactBox n m := by
      rw [iUnion_compactBox_eq_univ]; exact Set.mem_univ g
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hg_mem
    exact hg m hm
  have hμ_ne : haarMeasure n ≠ 0 := by
    intro h0
    have hpos : 0 < haarMeasure n Set.univ :=
      isOpen_univ.measure_pos (haarMeasure n) ⟨1, Set.mem_univ _⟩
    simp [h0] at hpos
  have : NeZero (haarMeasure n) := ⟨hμ_ne⟩
  obtain ⟨g₀, hg₀⟩ := hae_good.exists
  let D : L2Rn n →L[ℂ] L2Rn n := k g₀ ∘L schrodingerRep n lam g₀⁻¹
  let K : ℕ → HeisenbergHn n → L2Rn n →L[ℂ] L2Rn n :=
    fun r g ↦ smoothKernelOp n k hC hk_bd hk_meas (ε r) (hε_pos r) g
  have hK_fact : ∀ (r : ℕ) (g : HeisenbergHn n),
      K r g = K r g₀ ∘L (schrodingerRep n lam g₀⁻¹ ∘L schrodingerRep n lam g) := fun r g ↦ by
    have h1 : K r g₀ = K r 1 ∘L schrodingerRep n lam g₀ :=
      smoothKernelOp_eq_comp_schrodingerRep B_lam lam k hC hk_bd hk_meas hk_rep hdiff
        (ε r) (hε_pos r) g₀
    have h2 : K r g = K r 1 ∘L schrodingerRep n lam g :=
      smoothKernelOp_eq_comp_schrodingerRep B_lam lam k hC hk_bd hk_meas hk_rep hdiff
        (ε r) (hε_pos r) g
    have hK1 : K r 1 = K r g₀ ∘L schrodingerRep n lam g₀⁻¹ := by
      have hcomp := congrArg (· ∘L schrodingerRep n lam g₀⁻¹) h1
      rw [ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.mul_def (schrodingerRep n lam g₀),
        ← map_mul, mul_inv_cancel, map_one] at hcomp
      exact (hcomp.trans (ContinuousLinearMap.comp_id (K r 1))).symm
    rw [h2, hK1, ContinuousLinearMap.comp_assoc]
  refine ⟨D, ?_, ?_⟩
  · calc ‖D‖ ≤ ‖k g₀‖ * ‖schrodingerRep n lam g₀⁻¹‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul (hk_bd g₀) (norm_schrodingerRep_le lam g₀⁻¹)
          (norm_nonneg _) ((norm_nonneg (k g₀)).trans (hk_bd g₀))
      _ = C := mul_one C
  · filter_upwards [hae_good] with g hg
    refine l2Pairing_eq_of_hermiteBasis_diff fun α β ↦ ?_
    have hlim1 : Tendsto (fun r ↦ l2Pairing (K r g (b α)) (b β)) atTop
        (𝓝 (l2Pairing (k g (b α)) (b β))) := by
      simpa only [K, l2Pairing_smoothKernelOp] using hg α β
    let w : L2Rn n := (schrodingerRep n lam g₀⁻¹ ∘L schrodingerRep n lam g) (b α)
    have hlim2_w : Tendsto (fun r ↦ l2Pairing (K r g₀ w) (b β)) atTop
        (𝓝 (l2Pairing (k g₀ w) (b β))) :=
      tendsto_l2Pairing_of_hermiteBasis_tendsto
        (fun r ↦ norm_smoothKernelOp_le n k hC hk_bd hk_meas (ε r) (hε_pos r) g₀)
        (hk_bd g₀)
        (fun α' β' ↦ by simpa only [K, l2Pairing_smoothKernelOp] using hg₀ α' β')
        w β
    have hlim2 : Tendsto (fun r ↦ l2Pairing (K r g (b α)) (b β)) atTop
        (𝓝 (l2Pairing ((D ∘L schrodingerRep n lam g) (b α)) (b β))) := by
      have heq_r : (fun r ↦ l2Pairing (K r g (b α)) (b β)) =
          fun r ↦ l2Pairing (K r g₀ w) (b β) := funext fun r ↦ by
        rw [hK_fact r g]; rfl
      rw [heq_r]
      exact hlim2_w
    exact tendsto_nhds_unique hlim1 hlim2

/-- Lemma `\label{lemCD}`: given a kernel factor $k_\lambda(g) = D(\lambda)\pi_\lambda(g)$ a.e.,
$B_\lambda(f) = D(\lambda)\pi_\lambda(f)$ for all $f \in L^1(\mathbb{H}^n)$, and under the
Dirac delta limit at $\lambda$, $D(\lambda) = I$. -/
theorem diff_kernel_factor_eq_id
    (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) (lam : ℝ)
    (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    (hk_rep : ∀ (f : L1Hn n) (φ ψ : L2Rn n), l2Pairing (B_lam f φ) ψ =
      ∫ g, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n))
    (D : L2Rn n →L[ℂ] L2Rn n)
    (hD_ae : ∀ᵐ g ∂(haarMeasure n), k g = D ∘L schrodingerRep n lam g) :
    (∀ f : L1Hn n, B_lam f = D ∘L groupFourierTransformHn n lam f) ∧
      (∀ {δ : IdentityNhdsHn n → HeisenbergHn n → ℝ}
        (hδ : IsHeisenbergDiracDeltaFamily n δ),
        (∀ φ : L2Rn n, Tendsto (fun U ↦ B_lam (hδ.toL1 U) φ) atBot (𝓝 φ)) →
          D = ContinuousLinearMap.id ℂ (L2Rn n)) := by
  have hB_eq_D : ∀ f : L1Hn n, B_lam f = D ∘L groupFourierTransformHn n lam f := fun f ↦ by
    refine l2Pairing_ext fun φ ψ ↦ ?_
    rw [hk_rep f φ ψ, ContinuousLinearMap.comp_apply,
      show l2Pairing (D (groupFourierTransformHn n lam f φ)) ψ =
        l2Pairing (groupFourierTransformHn n lam f φ) (ContinuousLinearMap.adjoint D ψ) from by
        simp only [l2Pairing_def, ContinuousLinearMap.adjoint_inner_left],
      l2Pairing_groupFourierTransformHn]
    refine integral_congr_ae ?_
    filter_upwards [hD_ae] with g hg
    rw [hg, ContinuousLinearMap.comp_apply]
    simp only [l2Pairing_def, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨hB_eq_D, fun hδ hdel ↦ ?_⟩
  ext1 φ
  have h1 : Tendsto (fun U ↦ D (groupFourierTransformHn n lam (hδ.toL1 U) φ))
      atBot (𝓝 (D φ)) :=
    (D.continuous.tendsto φ).comp (tendsto_groupFourierTransformHn_diracDelta lam hδ φ)
  have h2 : Tendsto (fun U ↦ D (groupFourierTransformHn n lam (hδ.toL1 U) φ))
      atBot (𝓝 φ) := by
    simp_rw [← ContinuousLinearMap.comp_apply, ← hB_eq_D]
    exact hdel φ
  exact tendsto_nhds_unique h1 h2

/-- Differentiation-based characterisation of the group Fourier transform (`\label{thm:main-diff}`):
every continuous linear map $B : L^1(\mathbb{H}^n) \to L^\infty_{\mathrm{weak}}$ satisfying the
Heisenberg differentiation property and the Heisenberg Dirac delta property equals
`groupFourierTransformWeak n`. -/
theorem heisenberg_diff_char {n : ℕ} [NeZero n] (B : L1Hn n →L[ℂ] WeakLInftyOp n)
    (hdiff : HasHeisenbergDiffProp B) (hdelta : HasHeisenbergDiracDeltaProp B) :
    B = groupFourierTransformWeak n := by
  obtain ⟨Λ, B_norm, hrep, _⟩ := exists_normalizedRep B
  obtain ⟨δ, hδ, hdelta_lim⟩ := hdelta
  have hdelta_lim' := hdelta_lim Λ B_norm hrep
  have hdiff_all := hdiff.ae_forall hrep
  have hae_lam : ∀ᵐ lam ∂(plancherelMeasure n), ∀ f : L1Hn n,
      B_norm lam f = groupFourierTransformHn n lam f := by
    filter_upwards [hdiff_all, hdelta_lim'] with lam hdiff_lam hdel_lam
    obtain ⟨k, hk_norm, hk_meas, hk_rep⟩ := exists_kernelRep (B_norm lam)
    have hC : 0 ≤ ‖B_norm lam‖ := norm_nonneg _
    obtain ⟨D, _, hD_ae⟩ := exists_left_mul_schrodingerRep_of_diff
      (B_norm lam) lam k hC hk_norm hk_meas hk_rep hdiff_lam
    obtain ⟨hB_eq_D, hD_id_of⟩ := diff_kernel_factor_eq_id (B_norm lam) lam k hk_rep D hD_ae
    have hD_id : D = ContinuousLinearMap.id ℂ (L2Rn n) := hD_id_of hδ hdel_lam
    intro f
    rw [hB_eq_D f, hD_id, ContinuousLinearMap.id_comp]
  ext1 f
  rw [WeakLInftyOp.eq_iff_aeFun_ae_eq]
  filter_upwards [hrep.ae_eq f, hae_lam, groupFourierTransformWeak_apply_aeFun n f] with
    lam h1 h2 h3
  rw [← h1, h2 f, h3]

/-- Pointwise-a.e. form of the differentiation-based characterisation:
$B(f)(\lambda) = \pi_\lambda(f)$ for every $f \in L^1(\mathbb{H}^n)$ and a.e.
$\lambda \in \mathbb{R}^*$. -/
theorem heisenberg_diff_char_ae {n : ℕ} [NeZero n] (B : L1Hn n →L[ℂ] WeakLInftyOp n)
    (hdiff : HasHeisenbergDiffProp B) (hdelta : HasHeisenbergDiracDeltaProp B) (f : L1Hn n) :
    ∀ᵐ lam ∂(plancherelMeasure n), (B f).aeFun lam = groupFourierTransformHn n lam f := by
  rw [heisenberg_diff_char B hdiff hdelta]
  exact groupFourierTransformWeak_apply_aeFun n f

/-- Concrete non-vacuity witness for the differentiation-based characterisation:
there exists a nonzero continuous linear map (namely `groupFourierTransformWeak n`) satisfying
both the Heisenberg differentiation property and the Heisenberg Dirac delta property, and
`heisenberg_diff_char` recovers it. -/
theorem groupFourierTransformWeak_diff_witness {n : ℕ} [NeZero n] :
    ∃ B : L1Hn n →L[ℂ] WeakLInftyOp n,
      B ≠ 0 ∧ HasHeisenbergDiffProp B ∧ HasHeisenbergDiracDeltaProp B ∧
        B = groupFourierTransformWeak n := by
  obtain ⟨B, hne, _, hdelta, hB_eq⟩ := groupFourierTransformWeak_shift_witness (n := n)
  refine ⟨B, hne, ?_, hdelta, heisenberg_diff_char B ?_ hdelta⟩
  · rw [hB_eq]; exact groupFourierTransformWeak_hasHeisenbergDiffProp n
  · rw [hB_eq]; exact groupFourierTransformWeak_hasHeisenbergDiffProp n

end DiffLimit

end Papers.arxiv_2610_40508
