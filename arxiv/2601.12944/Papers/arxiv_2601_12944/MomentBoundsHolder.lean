module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.MomentBoundsRatio

import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Hölder Pointwise Bounds and Heat-Kernel Moment Convolutions

Pointwise Hölder-type derivative-to-density bounds, global $L^p$ integrability of
heat-kernel polynomial-moment convolutions, and doubled-time pointwise bounds for fractional
powers $\phi_t^{1/a}$ from Section 3 of Lukang Sun, *Concavity of Tsallis
Entropy and Tsallis Entropy Power along Heat Flow* (`arXiv:2601.12944v3`), proved under
standard Lean axioms:
- Integral bound $\|\mathrm{D}^m \phi_t(x)\| \le \int_E Q_t(x-y) p_t(x-y) \phi_0(y)\,dy$;
- Hölder-type pointwise derivative-to-density ratio bound;
- Global $L^p$ integrability of heat-kernel polynomial-moment convolutions;
- Doubled-time pointwise bound $\|\mathrm{D}^m(\phi_t^{1/a})(x)\| \le C (\phi_{2t}(x))^{1/a}$ for
  $a > 1$ and $m \in \{1, 2, 3\}$.

## Main declarations

- `norm_iteratedFDeriv_heatFlow_le_integral_ratio`
- `norm_iteratedFDeriv_heatFlow_div_rpow_le_integral`
- `norm_iteratedFDeriv_heatFlow_div_rpow_le`
- `integrable_conv_heatKernelDerivRatioBound_rpow`
- `exists_norm_iteratedFDeriv_heatFlow_inv_rpow_le`

## Source correspondence

- `mm.tex`, Section 3:
  - Lemma 2: `norm_iteratedFDeriv_heatFlow_div_rpow_le`.
  - Lemma 3: `integrable_conv_heatKernelDerivRatioBound_rpow`.
  - Lemma 4:
    `exists_norm_iteratedFDeriv_heatFlow_inv_rpow_le`.
-/

public section

open Filter InnerProductSpace MeasureTheory Module Real Set TauCeti
open scoped Convolution ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section HolderAndMomentBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma norm_iteratedFDeriv_heatKernel_le_ratio_mul {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (z : E) :
    ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖ ≤
      heatKernelDerivRatioBound E t z * heatKernel t z := by
  have hK : 0 < heatKernel t z := heatKernel_pos ht z
  simp only [heatKernelDerivRatioBound_def, ht, ↓reduceIte, div_mul_cancel₀ _ hK.ne']
  interval_cases m
  · linarith [norm_nonneg (iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z),
      norm_nonneg (iteratedFDeriv ℝ 3 (heatKernel t : E → ℝ) z)]
  · linarith [norm_nonneg (iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z),
      norm_nonneg (iteratedFDeriv ℝ 3 (heatKernel t : E → ℝ) z)]
  · linarith [norm_nonneg (iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z),
      norm_nonneg (iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z)]

/-- Integral upper bound on $\|\mathrm{D}^m \phi_t(x)\|$ for $m \in \{1, 2, 3\}$:
$\|\mathrm{D}^m \phi_t(x)\| \le \int_E Q_t(x - y) p_t(x - y) \phi_0(y)\,dy$. -/
theorem norm_iteratedFDeriv_heatFlow_le_integral_ratio {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (x : E) :
    ‖iteratedFDeriv ℝ m (heatFlow φ₀ t) x‖ ≤
      ∫ y : E, heatKernelDerivRatioBound E t (x - y) * heatKernel t (x - y) * φ₀ y := by
  rw [iteratedFDeriv_heatFlow hφ.integrable ht m x]
  calc ‖∫ y : E, φ₀ y • iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y)‖
      ≤ ∫ y : E, ‖φ₀ y • iteratedFDeriv ℝ m (heatKernel t : E → ℝ) (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, heatKernelDerivRatioBound E t (x - y) * heatKernel t (x - y) * φ₀ y := by
        obtain ⟨M, _, hM⟩ :=
          exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le (E := E) ht zero_le_one
        have hint_dom : Integrable
            (fun y : E ↦ heatKernelDerivRatioBound E t (x - y) * heatKernel t (x - y) * φ₀ y)
            volume := by
          refine Integrable.mono' (hφ.integrable.const_mul M) ?_ (Eventually.of_forall fun y ↦ ?_)
          · exact (((continuous_heatKernelDerivRatioBound ht).comp
              (continuous_const.sub continuous_id)).mul
              ((contDiff_heatKernel t (k := 0)).continuous.comp
              (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
              hφ.integrable.aestronglyMeasurable
          · have hbd := hM (x - y)
            rw [rpow_one] at hbd
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
              (mul_nonneg (heatKernelDerivRatioBound_nonneg _ _) (heatKernel_pos ht _).le)
              (hφ.nonneg y)), mul_comm, mul_comm M _]
            exact mul_le_mul_of_nonneg_left hbd (hφ.nonneg y)
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
          (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg y), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_iteratedFDeriv_heatKernel_le_ratio_mul ht hm1 hm3 (x - y)) (hφ.nonneg y)

/-- Integral-only form of Lemma 2: for any $t > 0$,
conjugate exponents $p^{-1} + q^{-1} = 1$ with $p, q > 1$, and derivative order $m \in \{1, 2, 3\}$,
$$\|\mathrm{D}^m \phi_t(x)\| / (\phi_t(x))^{1/p} \le
  \left(\int_E Q_t(x - y)^q p_t(x - y) \phi_0(y)\,dy\right)^{1/q}.$$ -/
theorem norm_iteratedFDeriv_heatFlow_div_rpow_le_integral {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {p q : ℝ} (hpq : Real.HolderConjugate p q) {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (x : E) :
    ‖iteratedFDeriv ℝ m (heatFlow φ₀ t) x‖ / (heatFlow φ₀ t x) ^ ((1 : ℝ) / p) ≤
      (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y) ^
        ((1 : ℝ) / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hφt_pos : 0 < heatFlow φ₀ t x := heatFlow_pos hφ ht x
  rw [div_le_iff₀ (rpow_pos_of_pos hφt_pos _)]
  set f : E → ℝ := fun y ↦
    heatKernelDerivRatioBound E t (x - y) * (heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / q)
  set g : E → ℝ := fun y ↦ (heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / p)
  have hf_nn : ∀ y : E, 0 ≤ f y := fun y ↦
    mul_nonneg (heatKernelDerivRatioBound_nonneg _ _)
      (rpow_nonneg (mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y)) _)
  have hg_nn : ∀ y : E, 0 ≤ g y := fun y ↦
    rpow_nonneg (mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y)) _
  have hfg : ∀ y : E,
      heatKernelDerivRatioBound E t (x - y) * heatKernel t (x - y) * φ₀ y = f y * g y := by
    intro y
    have hbase : 0 ≤ heatKernel t (x - y) * φ₀ y :=
      mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y)
    dsimp only [f, g]
    have h1q : (1 : ℝ) / q + (1 : ℝ) / p = 1 := by
      simpa [one_div] using hpq.symm.inv_add_inv_eq_one
    calc heatKernelDerivRatioBound E t (x - y) * heatKernel t (x - y) * φ₀ y
        = heatKernelDerivRatioBound E t (x - y) *
            ((heatKernel t (x - y) * φ₀ y) ^ (1 : ℝ)) := by
            rw [Real.rpow_one, mul_assoc]
      _ = heatKernelDerivRatioBound E t (x - y) *
            ((heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / q + (1 : ℝ) / p)) := by rw [h1q]
      _ = heatKernelDerivRatioBound E t (x - y) *
            ((heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / q) *
              (heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / p)) := by
            rw [Real.rpow_add' hbase (by linarith : (1 : ℝ) / q + (1 : ℝ) / p ≠ 0)]
      _ = (heatKernelDerivRatioBound E t (x - y) *
            (heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / q)) *
            (heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / p) := by ring
  have hfq : ∀ y : E, f y ^ q =
      (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y := by
    intro y
    have hbase : 0 ≤ heatKernel t (x - y) * φ₀ y :=
      mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y)
    dsimp only [f]
    rw [Real.mul_rpow (heatKernelDerivRatioBound_nonneg _ _) (rpow_nonneg hbase _),
      one_div, Real.rpow_inv_rpow hbase hq_pos.ne', mul_assoc]
  have hgp : ∀ y : E, g y ^ p = heatKernel t (x - y) * φ₀ y := by
    intro y
    have hbase : 0 ≤ heatKernel t (x - y) * φ₀ y :=
      mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y)
    dsimp only [g]
    rw [one_div]
    exact Real.rpow_inv_rpow hbase hp_pos.ne'
  obtain ⟨Mq, _, hMq⟩ :=
    exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le (E := E) ht hq_pos.le
  have hint_fq : Integrable (fun y : E ↦ ‖f y‖ ^ q) volume := by
    have heq : (fun y : E ↦ ‖f y‖ ^ q) = fun y : E ↦
        (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y := by
      ext y
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y), hfq y]
    rw [heq]
    refine Integrable.mono' (hφ.integrable.const_mul Mq) ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact (((Real.continuous_rpow_const hq_pos.le).comp
        ((continuous_heatKernelDerivRatioBound ht).comp (continuous_const.sub continuous_id))).mul
        ((contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
        hφ.integrable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
          (heatKernel_pos ht _).le) (hφ.nonneg y)), mul_comm, mul_comm Mq _]
      exact mul_le_mul_of_nonneg_left (hMq (x - y)) (hφ.nonneg y)
  have hint_gp : Integrable (fun y : E ↦ ‖g y‖ ^ p) volume := by
    have heq : (fun y : E ↦ ‖g y‖ ^ p) = fun y : E ↦ heatKernel t (x - y) * φ₀ y := by
      ext y
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y), hgp y]
    rw [heq]
    set M₀ := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
    refine Integrable.mono' (hφ.integrable.const_mul M₀) ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hφ.integrable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y)),
        mul_comm, mul_comm M₀ _]
      exact mul_le_mul_of_nonneg_left (heatKernel_le ht _) (hφ.nonneg y)
  have hf_meas : AEStronglyMeasurable f volume :=
    ((continuous_heatKernelDerivRatioBound ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      (((contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφ.integrable.aestronglyMeasurable))
  have hg_meas : AEStronglyMeasurable g volume :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      (((contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφ.integrable.aestronglyMeasurable)
  have hmem_f : MemLp f (ENNReal.ofReal q) volume :=
    (integrable_norm_rpow_iff hf_meas (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top).mp (by simpa [ENNReal.toReal_ofReal hq_pos.le] using hint_fq)
  have hmem_g : MemLp g (ENNReal.ofReal p) volume :=
    (integrable_norm_rpow_iff hg_meas (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top).mp (by simpa [ENNReal.toReal_ofReal hp_pos.le] using hint_gp)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (Eventually.of_forall hf_nn) (Eventually.of_forall hg_nn) hmem_f hmem_g
  simp only [hfq, hgp] at hholder
  rw [← heatFlow_apply] at hholder
  calc ‖iteratedFDeriv ℝ m (heatFlow φ₀ t) x‖
      ≤ ∫ y : E, heatKernelDerivRatioBound E t (x - y) * heatKernel t (x - y) * φ₀ y :=
        norm_iteratedFDeriv_heatFlow_le_integral_ratio hφ ht hm1 hm3 x
    _ = ∫ y : E, f y * g y := integral_congr_ae (Eventually.of_forall hfg)
    _ ≤ (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y) ^
          ((1 : ℝ) / q) * (heatFlow φ₀ t x) ^ ((1 : ℝ) / p) := hholder

/-- **Lemma 2**: for any $t > 0$ and conjugate exponents
$p^{-1} + q^{-1} = 1$ with $p, q > 1$, there exists $C > 0$ (independent of $m, x, \phi_0$) such
that for every $m \in \{1, 2, 3\}$ and $x \in E$,
$$\|\mathrm{D}^m \phi_t(x)\| / (\phi_t(x))^{1/p} \le
  \left(\int_E Q_t(x - y)^q p_t(x - y) \phi_0(y)\,dy\right)^{1/q} \le
  C^{1/q} (\phi_{2t}(x))^{1/q}.$$ -/
theorem norm_iteratedFDeriv_heatFlow_div_rpow_le {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → m ≤ 3 → ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatFlow φ₀ t) x‖ / (heatFlow φ₀ t x) ^ ((1 : ℝ) / p) ≤
        (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y) ^
          ((1 : ℝ) / q) ∧
      (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y) ^
          ((1 : ℝ) / q) ≤
        C ^ ((1 : ℝ) / q) * (heatFlow φ₀ (2 * t) x) ^ ((1 : ℝ) / q) := by
  have hq_pos : 0 < q := hpq.symm.pos
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le_two_mul (E := E) ht hq_pos.le
  refine ⟨C, hC_pos, fun {m} hm1 hm3 x ↦
    ⟨norm_iteratedFDeriv_heatFlow_div_rpow_le_integral hφ ht hpq hm1 hm3 x, ?_⟩⟩
  have h2t : 0 < 2 * t := by positivity
  set M₂ := (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2)
  have hint_rhs : Integrable (fun y : E ↦ C * heatKernel (2 * t) (x - y) * φ₀ y) volume := by
    refine Integrable.mono' (hφ.integrable.const_mul (C * M₂)) ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((continuous_const.mul ((contDiff_heatKernel (2 * t) (k := 0)).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        hφ.integrable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg hC_pos.le (heatKernel_pos h2t _).le) (hφ.nonneg y))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (heatKernel_le h2t _) hC_pos.le) (hφ.nonneg y)
  have hmono :
      ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y ≤
        ∫ y : E, C * heatKernel (2 * t) (x - y) * φ₀ y := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ mul_nonneg
      (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
        (heatKernel_pos ht _).le) (hφ.nonneg y)) hint_rhs (Eventually.of_forall fun y ↦ ?_)
    exact mul_le_mul_of_nonneg_right (hC (x - y)) (hφ.nonneg y)
  have hrhs_eq :
      ∫ y : E, C * heatKernel (2 * t) (x - y) * φ₀ y = C * heatFlow φ₀ (2 * t) x := by
    simp only [mul_assoc, integral_const_mul, ← heatFlow_apply]
  have hlhs_nn : 0 ≤
      ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y :=
    integral_nonneg fun y ↦ mul_nonneg
      (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
        (heatKernel_pos ht _).le) (hφ.nonneg y)
  calc (∫ y : E,
          (heatKernelDerivRatioBound E t (x - y)) ^ q * heatKernel t (x - y) * φ₀ y) ^
          ((1 : ℝ) / q)
      ≤ (C * heatFlow φ₀ (2 * t) x) ^ ((1 : ℝ) / q) :=
        rpow_le_rpow hlhs_nn (hrhs_eq ▸ hmono) (by positivity)
    _ = C ^ ((1 : ℝ) / q) * (heatFlow φ₀ (2 * t) x) ^ ((1 : ℝ) / q) :=
        Real.mul_rpow hC_pos.le (heatFlow_nonneg hφ h2t x)

/-- **Lemma 3**: for any $t > 0$, $s \ge 0$, and $p \ge 1$,
$$\int_E \left(\int_E Q_t(x - y)^s p_t(x - y) \phi_0(y)\,dy\right)^p dx < \infty.$$ -/
theorem integrable_conv_heatKernelDerivRatioBound_rpow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {s : ℝ} (hs : 0 ≤ s) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x : E ↦
      (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y) * φ₀ y) ^ p)
      volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let μ : Measure E := volume.withDensity fun y : E ↦ ENNReal.ofReal (φ₀ y)
  have : IsProbabilityMeasure μ := hφ.isProbabilityMeasure_withDensity
  have hφ_meas : AEMeasurable (fun y : E ↦ ENNReal.ofReal (φ₀ y)) volume :=
    hφ.integrable.aemeasurable.ennreal_ofReal
  have hφ_lt_top : ∀ᵐ y ∂volume, ENNReal.ofReal (φ₀ y) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  obtain ⟨Ms, _, hMs⟩ := exists_heatKernelDerivRatioBound_rpow_mul_heatKernel_le (E := E) ht hs
  have hjensen : ∀ x : E,
      (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y) * φ₀ y) ^ p ≤
        ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ (s * p) *
          (heatKernel t (x - y)) ^ p * φ₀ y := by
    intro x
    let hx : E → ℝ := fun y ↦
      (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y)
    have hx_meas : AEMeasurable hx μ := by
      have hc : Continuous hx :=
        ((Real.continuous_rpow_const hs).comp
          ((continuous_heatKernelDerivRatioBound ht).comp (continuous_const.sub continuous_id))).mul
          ((contDiff_heatKernel t (k := 0)).continuous.comp (continuous_const.sub continuous_id))
      exact hc.aemeasurable
    have hx_int : Integrable hx μ := by
      refine Integrable.mono' (integrable_const Ms) hx_meas.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _) (heatKernel_pos ht _).le)]
      exact hMs (x - y)
    have hxp_int : Integrable ((fun r : ℝ ↦ r ^ p) ∘ hx) μ := by
      refine Integrable.mono' (integrable_const (Ms ^ p))
        ((Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
          hx_meas.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_apply]
      have hnn : 0 ≤ hx y := mul_nonneg
        (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _) (heatKernel_pos ht _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hnn p)]
      exact rpow_le_rpow hnn (hMs (x - y)) hp_pos.le
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ p) := convexOn_rpow hp
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p) (Set.Ici (0 : ℝ)) :=
      (Real.continuous_rpow_const hp_pos.le).continuousOn
    have hmem : ∀ᵐ y ∂μ, hx y ∈ Set.Ici (0 : ℝ) :=
      Eventually.of_forall fun y ↦ mul_nonneg
        (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _) (heatKernel_pos ht _).le
    have hjen := hconv.map_integral_le hcont isClosed_Ici hmem hx_int hxp_int
    have hid1 : ∫ y : E, hx y ∂μ =
        ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y) * φ₀ y := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_meas hφ_lt_top]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hφ.nonneg y), smul_eq_mul, mul_comm]
    have hid2 : ∫ y : E, (hx y) ^ p ∂μ =
        ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ (s * p) *
          (heatKernel t (x - y)) ^ p * φ₀ y := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_meas hφ_lt_top]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [hx]
      rw [ENNReal.toReal_ofReal (hφ.nonneg y), smul_eq_mul,
        Real.mul_rpow (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
          (heatKernel_pos ht _).le,
        ← Real.rpow_mul (heatKernelDerivRatioBound_nonneg _ _), mul_comm]
    rw [hid1, hid2] at hjen
    exact hjen
  set d := (finrank ℝ E : ℝ)
  set C_tdp := (4 * π * (t / p)) ^ (d / 2) / (4 * π * t) ^ (d * p / 2)
  have _hC_pos : 0 < C_tdp := by positivity
  have hK_rpow : ∀ z : E, (heatKernel t z) ^ p = C_tdp * heatKernel (t / p) z := by
    intro z
    rw [heatKernel_apply, heatKernel_apply,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul (by positivity), ← Real.exp_mul]
    have hexp : -‖z‖ ^ 2 / (4 * t) * p = -‖z‖ ^ 2 / (4 * (t / p)) := by
      field_simp [ht.ne', hp_pos.ne']
    have hpref : (4 * π * t) ^ (-d / 2 * p) =
        C_tdp * (4 * π * (t / p)) ^ (-d / 2) := by
      dsimp only [C_tdp]
      have h1 : (4 * π * (t / p)) ^ (d / 2) * (4 * π * (t / p)) ^ (-d / 2) = 1 := by
        rw [← Real.rpow_add (by positivity)]
        have : d / 2 + -d / 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      have h2 : (4 * π * t) ^ (-d / 2 * p) * (4 * π * t) ^ (d * p / 2) = 1 := by
        rw [← Real.rpow_add (by positivity)]
        have : -d / 2 * p + d * p / 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      have hne : (4 * π * t) ^ (d * p / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
      calc (4 * π * t) ^ (-d / 2 * p)
          = ((4 * π * t) ^ (-d / 2 * p) * (4 * π * t) ^ (d * p / 2)) /
              (4 * π * t) ^ (d * p / 2) := by rw [mul_div_cancel_right₀ _ hne]
        _ = 1 / (4 * π * t) ^ (d * p / 2) := by rw [h2]
        _ = ((4 * π * (t / p)) ^ (d / 2) * (4 * π * (t / p)) ^ (-d / 2)) /
              (4 * π * t) ^ (d * p / 2) := by rw [h1]
        _ = C_tdp * (4 * π * (t / p)) ^ (-d / 2) := by ring
    rw [hexp, hpref, mul_assoc]
  let K : E → ℝ := fun z ↦
    (heatKernelDerivRatioBound E t z) ^ (s * p) * heatKernel (t / p) z
  have hK_int : Integrable K volume :=
    integrable_heatKernelDerivRatioBound_rpow_mul_heatKernel ht (div_pos ht hp_pos) (by positivity)
  have hconv_int : Integrable (K ⋆ φ₀) volume :=
    hK_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφ.integrable
  have hmeas_lhs : AEStronglyMeasurable (fun x : E ↦
      (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y) * φ₀ y) ^ p)
      volume := by
    have hint_eq : (fun x : E ↦
        ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y) * φ₀ y) =
        ((fun z : E ↦ (heatKernelDerivRatioBound E t z) ^ s * heatKernel t z) ⋆ φ₀) := by
      ext x
      simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self
        (fun y : E ↦ (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y) * φ₀ y)
        volume x]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [sub_sub_cancel, mul_comm]
    have hK0_int : Integrable
        (fun z : E ↦ (heatKernelDerivRatioBound E t z) ^ s * heatKernel t z) volume :=
      integrable_heatKernelDerivRatioBound_rpow_mul_heatKernel ht ht hs
    have hbase : AEStronglyMeasurable (fun x : E ↦
        ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y) * φ₀ y)
        volume := by
      rw [hint_eq]
      exact (hK0_int.integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hφ.integrable).aestronglyMeasurable
    exact (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable hbase
  refine Integrable.mono' (hconv_int.const_mul C_tdp) hmeas_lhs (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤
      (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ s * heatKernel t (x - y) * φ₀ y) ^ p :=
    rpow_nonneg (integral_nonneg fun y ↦ mul_nonneg
      (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
        (heatKernel_pos ht _).le) (hφ.nonneg y)) p
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hconv_apply : C_tdp * (K ⋆ φ₀) x =
      ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ (s * p) *
        (heatKernel t (x - y)) ^ p * φ₀ y := by
    simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, K]
    rw [← integral_sub_left_eq_self
      (fun y : E ↦
        (heatKernelDerivRatioBound E t y) ^ (s * p) * heatKernel (t / p) y * φ₀ (x - y))
      volume x, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [sub_sub_cancel, hK_rpow]
    ring
  rw [hconv_apply]
  exact hjensen x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma norm_iteratedFDeriv_one_rpow_le {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {x : E}
    (hx : 0 < φ x) (r : ℝ) :
    ‖iteratedFDeriv ℝ 1 (fun y : E ↦ (φ y) ^ r) x‖ ≤
      |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖) := by
  rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_rpow_apply hφ hx r v, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (rpow_pos_of_pos hx _)]
  calc |r| * (φ x) ^ (r - 1) * |fderiv ℝ φ x v|
      ≤ |r| * (φ x) ^ (r - 1) * (‖fderiv ℝ φ x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ φ x).le_opNorm v) (by positivity)
    _ = |r| * ((φ x) ^ (r - 1) * ‖fderiv ℝ φ x‖) * ‖v‖ := by ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma norm_iteratedFDeriv_two_rpow_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {x : E}
    (hx : 0 < φ x) (r : ℝ) :
    ‖iteratedFDeriv ℝ 2 (fun y : E ↦ (φ y) ^ r) x‖ ≤
      |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖) +
        |r * (r - 1)| * ((φ x) ^ (r - 2) *
          (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [Fin.prod_univ_two, hv, iteratedFDeriv_two_rpow_apply hφ hx r (v 0) (v 1), Real.norm_eq_abs]
  have hd2_le : |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| ≤
      ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 1‖) := by
    simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v 0, v 1]
  have hd1_0 : |fderiv ℝ φ x (v 0)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖ := by
    rw [norm_iteratedFDeriv_one]
    exact (fderiv ℝ φ x).le_opNorm (v 0)
  have hd1_1 : |fderiv ℝ φ x (v 1)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖ := by
    rw [norm_iteratedFDeriv_one]
    exact (fderiv ℝ φ x).le_opNorm (v 1)
  calc |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 2 φ x ![v 0, v 1] +
        r * (r - 1) * (φ x) ^ (r - 2) * fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1)|
      ≤ |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| +
          |r * (r - 1) * (φ x) ^ (r - 2) * fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1)| :=
        abs_add_le _ _
    _ = |r| * (φ x) ^ (r - 1) * |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| +
          |r * (r - 1)| * (φ x) ^ (r - 2) * |fderiv ℝ φ x (v 0)| * |fderiv ℝ φ x (v 1)| := by
        simp only [abs_mul]
        rw [abs_of_pos (rpow_pos_of_pos hx _), abs_of_pos (rpow_pos_of_pos hx _)]
    _ ≤ |r| * (φ x) ^ (r - 1) * (‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 1‖)) +
          |r * (r - 1)| * (φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖) *
            (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖) := by gcongr
    _ = (|r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖) +
          |r * (r - 1)| * ((φ x) ^ (r - 2) *
            (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖))) *
          (‖v 0‖ * ‖v 1‖) := by ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma norm_iteratedFDeriv_three_rpow_le {φ : E → ℝ} (hφ : ContDiff ℝ 3 φ) {x : E}
    (hx : 0 < φ x) (r : ℝ) :
    ‖iteratedFDeriv ℝ 3 (fun y : E ↦ (φ y) ^ r) x‖ ≤
      |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) +
        3 * |r * (r - 1)| * ((φ x) ^ (r - 2) *
          (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) +
        |r * (r - 1) * (r - 2)| * ((φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = ![v 0, v 1, v 2] := by
    ext i
    fin_cases i <;> rfl
  rw [Fin.prod_univ_three, hv, iteratedFDeriv_three_rpow_apply hφ hx r (v 0) (v 1) (v 2),
    Real.norm_eq_abs]
  have hd3_le : |iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2]| ≤
      ‖iteratedFDeriv ℝ 3 φ x‖ * (‖v 0‖ * (‖v 1‖ * ‖v 2‖)) := by
    simpa [Fin.prod_univ_three, mul_assoc] using (iteratedFDeriv ℝ 3 φ x).le_opNorm ![v 0, v 1, v 2]
  have hd2_01 : |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| ≤
      ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 1‖) := by
    simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v 0, v 1]
  have hd2_02 : |iteratedFDeriv ℝ 2 φ x ![v 0, v 2]| ≤
      ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 2‖) := by
    simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v 0, v 2]
  have hd2_12 : |iteratedFDeriv ℝ 2 φ x ![v 1, v 2]| ≤
      ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 1‖ * ‖v 2‖) := by
    simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v 1, v 2]
  have hd1_0 : |fderiv ℝ φ x (v 0)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖ := by
    rw [norm_iteratedFDeriv_one]
    exact (fderiv ℝ φ x).le_opNorm (v 0)
  have hd1_1 : |fderiv ℝ φ x (v 1)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖ := by
    rw [norm_iteratedFDeriv_one]
    exact (fderiv ℝ φ x).le_opNorm (v 1)
  have hd1_2 : |fderiv ℝ φ x (v 2)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 2‖ := by
    rw [norm_iteratedFDeriv_one]
    exact (fderiv ℝ φ x).le_opNorm (v 2)
  have hmid : |iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
        iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
        iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)| ≤
      |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| * |fderiv ℝ φ x (v 2)| +
        |iteratedFDeriv ℝ 2 φ x ![v 0, v 2]| * |fderiv ℝ φ x (v 1)| +
        |iteratedFDeriv ℝ 2 φ x ![v 1, v 2]| * |fderiv ℝ φ x (v 0)| := by
    calc |iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
          iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
          iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)|
        ≤ |iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
            iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1)| +
            |iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)| := abs_add_le _ _
      _ ≤ |iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2)| +
            |iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1)| +
            |iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)| := by
          gcongr
          exact abs_add_le _ _
      _ = |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| * |fderiv ℝ φ x (v 2)| +
            |iteratedFDeriv ℝ 2 φ x ![v 0, v 2]| * |fderiv ℝ φ x (v 1)| +
            |iteratedFDeriv ℝ 2 φ x ![v 1, v 2]| * |fderiv ℝ φ x (v 0)| := by simp [abs_mul]
  calc |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2] +
        r * (r - 1) * (φ x) ^ (r - 2) *
          (iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
            iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
            iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)) +
        r * (r - 1) * (r - 2) * (φ x) ^ (r - 3) *
          fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1) * fderiv ℝ φ x (v 2)|
      ≤ |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2] +
          r * (r - 1) * (φ x) ^ (r - 2) *
            (iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
              iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
              iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0))| +
          |r * (r - 1) * (r - 2) * (φ x) ^ (r - 3) *
            fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1) * fderiv ℝ φ x (v 2)| := abs_add_le _ _
    _ ≤ |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2]| +
          |r * (r - 1) * (φ x) ^ (r - 2) *
            (iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
              iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
              iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0))| +
          |r * (r - 1) * (r - 2) * (φ x) ^ (r - 3) *
            fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1) * fderiv ℝ φ x (v 2)| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ |r| * (φ x) ^ (r - 1) * |iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2]| +
          |r * (r - 1)| * (φ x) ^ (r - 2) *
            (|iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| * |fderiv ℝ φ x (v 2)| +
              |iteratedFDeriv ℝ 2 φ x ![v 0, v 2]| * |fderiv ℝ φ x (v 1)| +
              |iteratedFDeriv ℝ 2 φ x ![v 1, v 2]| * |fderiv ℝ φ x (v 0)|) +
          |r * (r - 1) * (r - 2)| * (φ x) ^ (r - 3) *
            |fderiv ℝ φ x (v 0)| * |fderiv ℝ φ x (v 1)| * |fderiv ℝ φ x (v 2)| := by
        simp only [abs_mul]
        rw [abs_of_pos (rpow_pos_of_pos hx _), abs_of_pos (rpow_pos_of_pos hx _),
          abs_of_pos (rpow_pos_of_pos hx _)]
        gcongr
    _ ≤ |r| * (φ x) ^ (r - 1) * (‖iteratedFDeriv ℝ 3 φ x‖ * (‖v 0‖ * (‖v 1‖ * ‖v 2‖))) +
          |r * (r - 1)| * (φ x) ^ (r - 2) *
            ((‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 1‖)) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 2‖) +
              (‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 2‖)) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖) +
              (‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 1‖ * ‖v 2‖)) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖)) +
          |r * (r - 1) * (r - 2)| * (φ x) ^ (r - 3) *
            (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖) *
            (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 2‖) := by gcongr
    _ = (|r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) +
          3 * |r * (r - 1)| * ((φ x) ^ (r - 2) *
            (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) +
          |r * (r - 1) * (r - 2)| * ((φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3)) *
          (‖![v 0, v 1, v 2] 0‖ * ‖![v 0, v 1, v 2] 1‖ * ‖![v 0, v 1, v 2] 2‖) := by
        have hv0 : (![v 0, v 1, v 2] : Fin 3 → E) 0 = v 0 := rfl
        have hv1 : (![v 0, v 1, v 2] : Fin 3 → E) 1 = v 1 := rfl
        have hv2 : (![v 0, v 1, v 2] : Fin 3 → E) 2 = v 2 := rfl
        rw [hv0, hv1, hv2]
        ring

/-- **Lemma 4 pointwise doubled-time estimate**:
for any $t > 0$, $a > 1$, and derivative order $m \in \{1, 2, 3\}$, there exists $C > 0$
(independent of $m, x, \phi_0$) such that
$$\|\mathrm{D}^m (\phi_t^{1/a})(x)\| \le C (\phi_{2t}(x))^{1/a}.$$ -/
theorem exists_norm_iteratedFDeriv_heatFlow_inv_rpow_le {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {a : ℝ} (ha : 1 < a) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → m ≤ 3 → ∀ x : E,
      ‖iteratedFDeriv ℝ m (fun y : E ↦ (heatFlow φ₀ t y) ^ (1 / a)) x‖ ≤
        C * (heatFlow φ₀ (2 * t) x) ^ (1 / a) := by
  have ha_pos : 0 < a := by linarith
  have h2t : 0 < 2 * t := by positivity
  set r : ℝ := 1 / a
  have hr_pos : 0 < r := one_div_pos.mpr ha_pos
  set φ : E → ℝ := heatFlow φ₀ t
  set ψ : E → ℝ := heatFlow φ₀ (2 * t)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_heatFlow hφ.integrable ht
  set q₁ : ℝ := a
  set p₁ : ℝ := q₁ / (q₁ - 1)
  have hpq₁ : Real.HolderConjugate p₁ q₁ := (Real.HolderConjugate.conjExponent ha).symm
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := norm_iteratedFDeriv_heatFlow_div_rpow_le hφ ht hpq₁
  set q₂ : ℝ := 2 * a
  set p₂ : ℝ := q₂ / (q₂ - 1)
  have hpq₂ : Real.HolderConjugate p₂ q₂ :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q₂)).symm
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ := norm_iteratedFDeriv_heatFlow_div_rpow_le hφ ht hpq₂
  set q₃ : ℝ := 3 * a
  set p₃ : ℝ := q₃ / (q₃ - 1)
  have hpq₃ : Real.HolderConjugate p₃ q₃ :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q₃)).symm
  obtain ⟨C₃, hC₃_pos, hbd₃⟩ := norm_iteratedFDeriv_heatFlow_div_rpow_le hφ ht hpq₃
  have hterm1 : ∀ {m : ℕ}, 1 ≤ m → m ≤ 3 → ∀ x : E,
      (φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ m φ x‖ ≤ C₁ ^ r * (ψ x) ^ r := by
    intro m hm1 hm3 x
    have hφt_pos : 0 < φ x := heatFlow_pos hφ ht x
    have hexp : r - 1 = -(1 / p₁) := by
      have hsum := hpq₁.inv_add_inv_eq_one
      dsimp only [r, q₁] at *
      simp only [one_div] at hsum ⊢
      linarith
    have hdiv := (hbd₁ hm1 hm3 x).1.trans (hbd₁ hm1 hm3 x).2
    rw [hexp, Real.rpow_neg hφt_pos.le, mul_comm, ← div_eq_mul_inv]
    exact hdiv
  have hterm2 : ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ ≤ 3 → 1 ≤ m₂ → m₂ ≤ 3 → ∀ x : E,
      (φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ m₁ φ x‖ * ‖iteratedFDeriv ℝ m₂ φ x‖) ≤
        C₂ ^ r * (ψ x) ^ r := by
    intro m₁ m₂ hm₁1 hm₁3 hm₂1 hm₂3 x
    have hφt_pos : 0 < φ x := heatFlow_pos hφ ht x
    have hψ_pos : 0 < ψ x := heatFlow_pos hφ h2t x
    have hexp : r - 2 = -(1 / p₂) + -(1 / p₂) := by
      have hp2 : -(1 / p₂) = 1 / (2 * a) - 1 := by
        have hsum := hpq₂.inv_add_inv_eq_one
        simp only [one_div, q₂] at hsum ⊢
        linarith
      rw [hp2]
      dsimp only [r]
      ring
    have h1 := (hbd₂ hm₁1 hm₁3 x).1.trans (hbd₂ hm₁1 hm₁3 x).2
    have h2 := (hbd₂ hm₂1 hm₂3 x).1.trans (hbd₂ hm₂1 hm₂3 x).2
    have hpow : (φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ m₁ φ x‖ * ‖iteratedFDeriv ℝ m₂ φ x‖) =
        (‖iteratedFDeriv ℝ m₁ φ x‖ / (φ x) ^ ((1 : ℝ) / p₂)) *
          (‖iteratedFDeriv ℝ m₂ φ x‖ / (φ x) ^ ((1 : ℝ) / p₂)) := by
      rw [hexp, Real.rpow_add hφt_pos, Real.rpow_neg hφt_pos.le]
      ring
    have hprod_le :
        (C₂ ^ ((1 : ℝ) / q₂) * (ψ x) ^ ((1 : ℝ) / q₂)) *
          (C₂ ^ ((1 : ℝ) / q₂) * (ψ x) ^ ((1 : ℝ) / q₂)) = C₂ ^ r * (ψ x) ^ r := by
      have hq2_add : (1 : ℝ) / q₂ + (1 : ℝ) / q₂ = r := by
        dsimp only [r, q₂]
        ring
      calc (C₂ ^ ((1 : ℝ) / q₂) * (ψ x) ^ ((1 : ℝ) / q₂)) *
            (C₂ ^ ((1 : ℝ) / q₂) * (ψ x) ^ ((1 : ℝ) / q₂))
          = (C₂ ^ ((1 : ℝ) / q₂) * C₂ ^ ((1 : ℝ) / q₂)) *
              ((ψ x) ^ ((1 : ℝ) / q₂) * (ψ x) ^ ((1 : ℝ) / q₂)) := by ring
        _ = C₂ ^ r * (ψ x) ^ r := by
            rw [← Real.rpow_add hC₂_pos, ← Real.rpow_add hψ_pos, hq2_add]
    rw [hpow, ← hprod_le]
    exact mul_le_mul h1 h2 (div_nonneg (norm_nonneg _) (rpow_nonneg hφt_pos.le _))
      (mul_nonneg (rpow_nonneg hC₂_pos.le _) (rpow_nonneg hψ_pos.le _))
  have hterm3 : ∀ x : E,
      (φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3 ≤ C₃ ^ r * (ψ x) ^ r := by
    intro x
    have hφt_pos : 0 < φ x := heatFlow_pos hφ ht x
    have hψ_pos : 0 < ψ x := heatFlow_pos hφ h2t x
    have hexp : r - 3 = 3 * -(1 / p₃) := by
      have hp3 : -(1 / p₃) = 1 / (3 * a) - 1 := by
        have hsum := hpq₃.inv_add_inv_eq_one
        simp only [one_div, q₃] at hsum ⊢
        linarith
      rw [hp3]
      dsimp only [r]
      ring
    have h3 := (hbd₃ le_rfl (by norm_num) x).1.trans (hbd₃ le_rfl (by norm_num) x).2
    have hpow : (φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3 =
        (‖iteratedFDeriv ℝ 1 φ x‖ / (φ x) ^ ((1 : ℝ) / p₃)) ^ 3 := by
      have hpow_phi : (φ x) ^ (r - 3) = ((φ x) ^ (-(1 / p₃))) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hφt_pos.le]
        congr 1
        rw [hexp]
        norm_num
        ring
      rw [hpow_phi, Real.rpow_neg hφt_pos.le]
      ring
    have hcube_eq : (C₃ ^ ((1 : ℝ) / q₃) * (ψ x) ^ ((1 : ℝ) / q₃)) ^ 3 =
        C₃ ^ r * (ψ x) ^ r := by
      have hq3_mul : q₃⁻¹ * 3 = r := by
        dsimp only [r, q₃]
        rw [one_div]
        field_simp [ha_pos.ne']
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hC₃_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hψ_pos.le]
      norm_num
      rw [hq3_mul]
    rw [hpow, ← hcube_eq]
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (rpow_nonneg hφt_pos.le _)) h3 3
  set K₁ : ℝ := |r| * C₁ ^ r
  set K₂ : ℝ := 3 * |r * (r - 1)| * C₂ ^ r
  set K₃ : ℝ := |r * (r - 1) * (r - 2)| * C₃ ^ r
  have hK₁ : 0 < K₁ := mul_pos (abs_pos.mpr hr_pos.ne') (rpow_pos_of_pos hC₁_pos r)
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  refine ⟨K₁ + K₂ + K₃, by linarith, fun {m} hm1 hm3 x ↦ ?_⟩
  have hφt_pos : 0 < φ x := heatFlow_pos hφ ht x
  have hψ_nn : 0 ≤ (ψ x) ^ r := rpow_nonneg (heatFlow_nonneg hφ h2t x) r
  interval_cases m
  · have hnorm1 := norm_iteratedFDeriv_one_rpow_le (hφ_cd.of_le (by norm_num)) hφt_pos r
    have h1 : |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖) ≤ K₁ * (ψ x) ^ r := by
      calc |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖)
          ≤ |r| * (C₁ ^ r * (ψ x) ^ r) :=
            mul_le_mul_of_nonneg_left (hterm1 le_rfl (by norm_num) x) (abs_nonneg r)
        _ = K₁ * (ψ x) ^ r := by dsimp only [K₁]; ring
    exact hnorm1.trans (h1.trans (mul_le_mul_of_nonneg_right (by linarith) hψ_nn))
  · have hnorm2 := norm_iteratedFDeriv_two_rpow_le (hφ_cd.of_le (by norm_num)) hφt_pos r
    have h1 : |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖) ≤ K₁ * (ψ x) ^ r := by
      calc |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖)
          ≤ |r| * (C₁ ^ r * (ψ x) ^ r) :=
            mul_le_mul_of_nonneg_left (hterm1 (by norm_num) (by norm_num) x) (abs_nonneg r)
        _ = K₁ * (ψ x) ^ r := by dsimp only [K₁]; ring
    have h2 : |r * (r - 1)| * ((φ x) ^ (r - 2) *
          (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) ≤ K₂ * (ψ x) ^ r := by
      calc |r * (r - 1)| * ((φ x) ^ (r - 2) *
              (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖))
          ≤ |r * (r - 1)| * (C₂ ^ r * (ψ x) ^ r) :=
            mul_le_mul_of_nonneg_left
              (hterm2 le_rfl (by norm_num) le_rfl (by norm_num) x) (abs_nonneg _)
        _ ≤ 3 * |r * (r - 1)| * (C₂ ^ r * (ψ x) ^ r) := by
            have hnn : 0 ≤ |r * (r - 1)| * (C₂ ^ r * (ψ x) ^ r) := by positivity
            linarith
        _ = K₂ * (ψ x) ^ r := by dsimp only [K₂]; ring
    have h12 : |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖) +
        |r * (r - 1)| * ((φ x) ^ (r - 2) *
          (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) ≤ (K₁ + K₂) * (ψ x) ^ r := by
      rw [add_mul]
      exact add_le_add h1 h2
    exact hnorm2.trans (h12.trans (mul_le_mul_of_nonneg_right (by linarith) hψ_nn))
  · have hnorm3 := norm_iteratedFDeriv_three_rpow_le (hφ_cd.of_le (by norm_num)) hφt_pos r
    have h1 : |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) ≤ K₁ * (ψ x) ^ r := by
      calc |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖)
          ≤ |r| * (C₁ ^ r * (ψ x) ^ r) :=
            mul_le_mul_of_nonneg_left (hterm1 (by norm_num) le_rfl x) (abs_nonneg r)
        _ = K₁ * (ψ x) ^ r := by dsimp only [K₁]; ring
    have h2 : 3 * |r * (r - 1)| * ((φ x) ^ (r - 2) *
          (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) ≤ K₂ * (ψ x) ^ r := by
      calc 3 * |r * (r - 1)| * ((φ x) ^ (r - 2) *
              (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖))
          ≤ 3 * |r * (r - 1)| * (C₂ ^ r * (ψ x) ^ r) :=
            mul_le_mul_of_nonneg_left
              (hterm2 (by norm_num) (by norm_num) le_rfl (by norm_num) x) (by positivity)
        _ = K₂ * (ψ x) ^ r := by dsimp only [K₂]; ring
    have h3 : |r * (r - 1) * (r - 2)| * ((φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3) ≤
        K₃ * (ψ x) ^ r := by
      calc |r * (r - 1) * (r - 2)| * ((φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3)
          ≤ |r * (r - 1) * (r - 2)| * (C₃ ^ r * (ψ x) ^ r) :=
            mul_le_mul_of_nonneg_left (hterm3 x) (abs_nonneg _)
        _ = K₃ * (ψ x) ^ r := by dsimp only [K₃]; ring
    have h123 : |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) +
        3 * |r * (r - 1)| * ((φ x) ^ (r - 2) *
          (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) +
        |r * (r - 1) * (r - 2)| * ((φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3) ≤
        (K₁ + K₂ + K₃) * (ψ x) ^ r := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add h1 h2) h3
    exact hnorm3.trans h123

end HolderAndMomentBounds

end Papers.arxiv_2601_12944
