module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Angular Pointwise Vanishing Without Compactness

Counterexample showing that angular pointwise vanishing of Carleson box averages does not imply
compactness of the corresponding Bergman Toeplitz operator:

- `counterexampleAngle`, `counterexampleHeight`, `counterexamplePiece`, `counterexampleSupport`,
  `counterexampleSymbolFun`, `counterexampleSymbol`: dyadic polar rectangles and $0$-$1$ symbol.
- `diskAreaMeasure_real_counterexamplePiece`, `diskAreaMeasure_real_counterexamplePiece_bounds`:
  exact normalized area and two-sided bounds.
- `tendsto_carlesonBoxAvg_counterexampleSymbol_zero`: angular pointwise vanishing as $h \to 0^+$.
- `le_iSup_norm_carlesonBoxAvg_counterexampleSymbol`: failure of angular uniform convergence.
- `not_isCompactOperator_bergmanToeplitz_counterexampleSymbol`, `box_pointwise_counterexample`:
  non-compactness of $T_\varphi$.

## Source correspondence

* `arXiv:2609.24614`, Section 5 (`\label{thm:box-pointwise-counterexample}`):
  - Construction: `counterexampleAngle`, `counterexampleHeight`, `counterexamplePiece`,
    `counterexampleSupport`, `counterexampleSymbolFun`, `counterexampleSymbol`.
  - `\label{eq:counter-area}` & `\label{eq:counter-area-bounds}`:
    `diskAreaMeasure_real_counterexamplePiece`, `diskAreaMeasure_real_counterexamplePiece_bounds`.
  - `(i)` (`\label{eq:counter-pointwise}`): `norm_carlesonBoxAvg_counterexampleSymbol_zero_le`,
    `tendsto_carlesonBoxAvg_counterexampleSymbol_zero`.
  - `(ii)` (`\label{eq:counter-nonuniform}`): `le_norm_carlesonBoxAvg_counterexampleSymbol`,
    `le_iSup_norm_carlesonBoxAvg_counterexampleSymbol`.
  - `(iii)` (`\label{eq:counter-kernel-lower}`): `counterexampleTestPoint`,
    `norm_sq_normedBergmanKernel_counterexampleTestPoint_ge`,
    `le_re_berezinTransform_counterexampleSymbol`,
    `not_isCompactOperator_bergmanToeplitz_counterexampleSymbol`, `box_pointwise_counterexample`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2609_24614

/-! ### 1. Dyadic Parameters and Counterexample Symbol -/

section CounterexampleDefs

/-- Dyadic angular center $\theta_{n+1} = 2^{-(n+1)}$ for `n : ℕ`. -/
@[expose] def counterexampleAngle (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n + 1 : ℤ))
/-- Definitional unfolding of `counterexampleAngle`. -/
theorem counterexampleAngle_def (n : ℕ) : counterexampleAngle n = (2 : ℝ) ^ (-(n + 1 : ℤ)) := rfl
/-- Positivity of `counterexampleAngle n`. -/
theorem counterexampleAngle_pos (n : ℕ) : 0 < counterexampleAngle n := by
  rw [counterexampleAngle_def]; positivity
/-- Upper bound `counterexampleAngle n ≤ 1 / 2`. -/
theorem counterexampleAngle_le_half (n : ℕ) : counterexampleAngle n ≤ 1 / 2 := by
  rw [counterexampleAngle_def]
  exact (zpow_le_zpow_right₀ (by norm_num) (by omega : (-(n + 1 : ℤ)) ≤ -1)).trans_eq (by norm_num)
private lemma tendsto_two_zpow_neg_add (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n + m : ℕ) : ℤ))) atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ (2 : ℝ) ^ (-((n + m : ℕ) : ℤ))) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + m) from
    funext fun n ↦ by rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat m)
/-- Convergence `counterexampleAngle n → 0` as `n → ∞`. -/
theorem tendsto_counterexampleAngle_zero : Tendsto counterexampleAngle atTop (𝓝 0) := by
  convert tendsto_two_zpow_neg_add 1 using 2 with n; rw [counterexampleAngle_def]; push_cast; ring

/-- Dyadic scale $h_{n+1} = 2^{-((n+1)^2 + 10)}$ for `n : ℕ`. -/
@[expose] def counterexampleHeight (n : ℕ) : ℝ := (2 : ℝ) ^ (-(((n + 1 : ℤ) ^ 2 + 10)))
/-- Definitional unfolding of `counterexampleHeight`. -/
theorem counterexampleHeight_def (n : ℕ) :
    counterexampleHeight n = (2 : ℝ) ^ (-(((n + 1 : ℤ) ^ 2 + 10))) := rfl
/-- Positivity of `counterexampleHeight n`. -/
theorem counterexampleHeight_pos (n : ℕ) : 0 < counterexampleHeight n := by
  rw [counterexampleHeight_def]; positivity
/-- Domination `counterexampleHeight n ≤ counterexampleAngle n`. -/
theorem counterexampleHeight_le_angle (n : ℕ) : counterexampleHeight n ≤ counterexampleAngle n := by
  rw [counterexampleHeight_def, counterexampleAngle_def]
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  exact zpow_le_zpow_right₀ (by norm_num) (by nlinarith)
/-- Strict upper bound `counterexampleHeight n < 1`. -/
theorem counterexampleHeight_lt_one (n : ℕ) : counterexampleHeight n < 1 :=
  (counterexampleHeight_le_angle n).trans_lt
    ((counterexampleAngle_le_half n).trans_lt (by norm_num))
/-- Successive square decay $h_{n+2}^2 \le \frac{1}{64} h_{n+1}^2$. -/
theorem counterexampleHeight_sq_succ_le (n : ℕ) :
    counterexampleHeight (n + 1) ^ 2 ≤ (1 / 64 : ℝ) * counterexampleHeight n ^ 2 := by
  rw [counterexampleHeight_def, counterexampleHeight_def,
    ← zpow_natCast ((2 : ℝ) ^ _), ← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul, ← zpow_mul]
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  refine (zpow_le_zpow_right₀ (by norm_num) (by nlinarith :
    -(((n + 1 + 1 : ℤ) ^ 2 + 10)) * 2 ≤ (-6 : ℤ) + (-(((n + 1 : ℤ) ^ 2 + 10)) * 2))).trans_eq ?_
  rw [zpow_add₀ (by norm_num)]; norm_num

/-- Polar rectangle $E_{n+1} = \{r e^{it} : 1 - h_{n+1} < r < 1 - h_{n+1}/2,\,
|t - \theta_{n+1}| < h_{n+1}/4\}$. -/
@[expose] def counterexamplePiece (n : ℕ) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Ioo (1 - counterexampleHeight n) (1 - counterexampleHeight n / 2),
    ∃ t ∈ Ioo (counterexampleAngle n - counterexampleHeight n / 4)
      (counterexampleAngle n + counterexampleHeight n / 4),
    z = (r : ℂ) * Complex.exp (t * Complex.I)}
/-- Membership characterization for `counterexamplePiece n`. -/
@[simp, grind =]
theorem mem_counterexamplePiece_iff {n : ℕ} {z : ℂ} :
    z ∈ counterexamplePiece n ↔
      ∃ r ∈ Ioo (1 - counterexampleHeight n) (1 - counterexampleHeight n / 2),
        ∃ t ∈ Ioo (counterexampleAngle n - counterexampleHeight n / 4)
          (counterexampleAngle n + counterexampleHeight n / 4),
        z = (r : ℂ) * Complex.exp (t * Complex.I) := Iff.rfl

private lemma counterexampleRect_subset_polarCoord_target (n : ℕ) :
    Ioo (1 - counterexampleHeight n) (1 - counterexampleHeight n / 2) ×ˢ
      Ioo (counterexampleAngle n - counterexampleHeight n / 4)
        (counterexampleAngle n + counterexampleHeight n / 4) ⊆
      Complex.polarCoord.target := by
  rintro ⟨r, t⟩ ⟨hr, ht⟩
  have hh0 := counterexampleHeight_pos n; have hh1 := counterexampleHeight_lt_one n
  have hha := counterexampleAngle_le_half n; have hle := counterexampleHeight_le_angle n
  have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
  exact ⟨mem_Ioi.mpr (by linarith [hr.1]), by linarith [ht.1], by linarith [ht.2]⟩

/-- Polar-coordinate image representation of `counterexamplePiece n`. -/
theorem counterexamplePiece_eq_polarCoord (n : ℕ) :
    counterexamplePiece n = Complex.polarCoord.symm ''
      (Ioo (1 - counterexampleHeight n) (1 - counterexampleHeight n / 2) ×ˢ
        Ioo (counterexampleAngle n - counterexampleHeight n / 4)
          (counterexampleAngle n + counterexampleHeight n / 4)) := by
  ext z; simp only [mem_counterexamplePiece_iff, mem_image, mem_prod, Prod.exists]
  exact ⟨fun ⟨r, hr, t, ht, h⟩ ↦ ⟨r, t, ⟨hr, ht⟩, by
      simp [h, Complex.polarCoord_symm_apply, Complex.exp_mul_I]⟩,
    fun ⟨r, t, ⟨hr, ht⟩, h⟩ ↦ ⟨r, hr, t, ht, by
      simp [← h, Complex.polarCoord_symm_apply, Complex.exp_mul_I]⟩⟩
/-- Openness of `counterexamplePiece n`. -/
theorem isOpen_counterexamplePiece (n : ℕ) : IsOpen (counterexamplePiece n) := by
  rw [counterexamplePiece_eq_polarCoord n]
  exact Complex.polarCoord.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo)
    (counterexampleRect_subset_polarCoord_target n)
/-- Measurability of `counterexamplePiece n`. -/
theorem measurableSet_counterexamplePiece (n : ℕ) : MeasurableSet (counterexamplePiece n) :=
  (isOpen_counterexamplePiece n).measurableSet
/-- Inclusion `counterexamplePiece n ⊆ ball (0 : ℂ) 1`. -/
theorem counterexamplePiece_subset_ball (n : ℕ) : counterexamplePiece n ⊆ ball (0 : ℂ) 1 := by
  rintro z ⟨r, hr, t, _, rfl⟩
  have hh0 := counterexampleHeight_pos n; have hh1 := counterexampleHeight_lt_one n
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by linarith [hr.1]),
    Complex.norm_exp_ofReal_mul_I, mul_one]; linarith [hr.2]
/-- Inclusion `counterexamplePiece n ⊆ carlesonBox (counterexampleAngle n)
(counterexampleHeight n)`. -/
theorem counterexamplePiece_subset_carlesonBox (n : ℕ) :
    counterexamplePiece n ⊆ carlesonBox (counterexampleAngle n) (counterexampleHeight n) := by
  rintro z ⟨r, hr, t, ht, rfl⟩
  have hh0 := counterexampleHeight_pos n
  exact mem_carlesonBox_iff.mpr
    ⟨r, ⟨hr.1, by linarith [hr.2]⟩, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

/-- Countable union $\bigcup_{n \ge 0} E_{n+1}$ supporting the counterexample symbol. -/
@[expose] def counterexampleSupport : Set ℂ := ⋃ n : ℕ, counterexamplePiece n
/-- Membership characterization for `counterexampleSupport`. -/
@[simp, grind =] theorem mem_counterexampleSupport_iff {z : ℂ} :
    z ∈ counterexampleSupport ↔ ∃ n : ℕ, z ∈ counterexamplePiece n := mem_iUnion
/-- Measurability of `counterexampleSupport`. -/
theorem measurableSet_counterexampleSupport : MeasurableSet counterexampleSupport :=
  MeasurableSet.iUnion measurableSet_counterexamplePiece

/-- Indicator symbol $\varphi = \mathbf{1}_{\bigcup_{n \ge 0} E_{n+1}} : \mathbb{C} \to \mathbb{C}$.
-/
@[expose] def counterexampleSymbolFun : ℂ → ℂ := counterexampleSupport.indicator 1
/-- Value of `counterexampleSymbolFun` on `counterexampleSupport`. -/
@[simp, grind =] theorem counterexampleSymbolFun_apply_of_mem {z : ℂ}
    (hz : z ∈ counterexampleSupport) : counterexampleSymbolFun z = 1 := indicator_of_mem hz _
/-- Value of `counterexampleSymbolFun` outside `counterexampleSupport`. -/
@[grind =] theorem counterexampleSymbolFun_apply_of_notMem {z : ℂ}
    (hz : z ∉ counterexampleSupport) : counterexampleSymbolFun z = 0 := indicator_of_notMem hz _
/-- Borel measurability of `counterexampleSymbolFun`. -/
theorem measurable_counterexampleSymbolFun : Measurable counterexampleSymbolFun :=
  measurable_const.indicator measurableSet_counterexampleSupport
/-- Pointwise bound `‖counterexampleSymbolFun z‖ ≤ 1`. -/
theorem norm_counterexampleSymbolFun_le (z : ℂ) : ‖counterexampleSymbolFun z‖ ≤ 1 := by
  by_cases hz : z ∈ counterexampleSupport
  · rw [counterexampleSymbolFun_apply_of_mem hz, norm_one]
  · rw [counterexampleSymbolFun_apply_of_notMem hz, norm_zero]; exact zero_le_one
/-- Membership of `counterexampleSymbolFun` in `MemLp _ ∞ Complex.diskAreaMeasure`. -/
theorem memLp_counterexampleSymbolFun : MemLp counterexampleSymbolFun ∞ Complex.diskAreaMeasure :=
  MemLp.of_bound measurable_counterexampleSymbolFun.aestronglyMeasurable 1
    (Eventually.of_forall norm_counterexampleSymbolFun_le)
/-- The counterexample symbol $\varphi \in L^\infty(\mathbb{D}, \mathrm{d}A)$. -/
@[expose] def counterexampleSymbol : Lp ℂ ∞ Complex.diskAreaMeasure :=
  memLp_counterexampleSymbolFun.toLp counterexampleSymbolFun
/-- Almost-everywhere representative of `counterexampleSymbol`. -/
theorem counterexampleSymbol_coeFn_ae :
    (counterexampleSymbol : ℂ → ℂ) =ᵐ[Complex.diskAreaMeasure] counterexampleSymbolFun :=
  memLp_counterexampleSymbolFun.coeFn_toLp

end CounterexampleDefs

/-! ### 2. Normalized Area of the Counterexample Pieces -/

section AreaBounds

/-- Exact normalized area
$|E_{n+1}| = \frac{h_{n+1}^2}{4\pi}\left(1 - \frac{3h_{n+1}}{4}\right)$. -/
theorem diskAreaMeasure_real_counterexamplePiece (n : ℕ) :
    Complex.diskAreaMeasure.real (counterexamplePiece n) =
      counterexampleHeight n ^ 2 / (4 * Real.pi) * (1 - 3 * counterexampleHeight n / 4) := by
  have hh0 := counterexampleHeight_pos n; have hh1 := counterexampleHeight_lt_one n
  have hmeas : MeasurableSet (counterexamplePiece n) := measurableSet_counterexamplePiece n
  let R : Set (ℝ × ℝ) :=
    Ioo (1 - counterexampleHeight n) (1 - counterexampleHeight n / 2) ×ˢ
      Ioo (counterexampleAngle n - counterexampleHeight n / 4)
        (counterexampleAngle n + counterexampleHeight n / 4)
  have hR_sub : R ⊆ Complex.polarCoord.target := counterexampleRect_subset_polarCoord_target n
  have hvol : volume.real (counterexamplePiece n) =
      counterexampleHeight n ^ 2 / 4 * (1 - 3 * counterexampleHeight n / 4) := by
    rw [← (by rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one] :
        ∫ p : ℂ, (counterexamplePiece n).indicator (fun _ ↦ (1 : ℝ)) p =
          volume.real (counterexamplePiece n)), ← Complex.integral_comp_polarCoord_symm]
    have hcongr : ∀ p ∈ polarCoord.target,
        p.1 • (counterexamplePiece n).indicator (fun _ ↦ (1 : ℝ)) (Complex.polarCoord.symm p) =
          R.indicator (fun q : ℝ × ℝ ↦ q.1) p := fun p hp ↦ by
      rw [counterexamplePiece_eq_polarCoord n]
      by_cases hpR : p ∈ R
      · have hpim : Complex.polarCoord.symm p ∈ Complex.polarCoord.symm '' R := ⟨p, hpR, rfl⟩
        rw [indicator_of_mem hpim, indicator_of_mem hpR, smul_eq_mul, mul_one]
      · have hnim : Complex.polarCoord.symm p ∉ Complex.polarCoord.symm '' R := by
          rintro ⟨q, hqR, hqp⟩
          exact hpR (Complex.polarCoord.symm.injOn (hR_sub hqR) hp hqp ▸ hqR)
        rw [indicator_of_notMem hnim, indicator_of_notMem hpR, smul_zero]
    have hinter : polarCoord.target ∩ R = R := inter_eq_right.mpr hR_sub
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), hinter,
      Measure.volume_eq_prod, setIntegral_prod _
        ((continuous_fst.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
    have hinner : ∀ s ∈ Ioo (1 - counterexampleHeight n) (1 - counterexampleHeight n / 2),
        ∫ _t in Ioo (counterexampleAngle n - counterexampleHeight n / 4)
          (counterexampleAngle n + counterexampleHeight n / 4), s =
          (counterexampleHeight n / 2) * s := fun s _ ↦ by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith :
        1 - counterexampleHeight n ≤ 1 - counterexampleHeight n / 2),
      intervalIntegral.integral_const_mul, integral_id]; ring
  rw [Measure.real, Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hmeas, inter_eq_left.mpr (counterexamplePiece_subset_ball n),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ← Measure.real, hvol]; ring

/-- Two-sided area bounds $\frac{h_{n+1}^2}{16\pi} \le |E_{n+1}| \le \frac{h_{n+1}^2}{4\pi}$. -/
theorem diskAreaMeasure_real_counterexamplePiece_bounds (n : ℕ) :
    counterexampleHeight n ^ 2 / (16 * Real.pi) ≤
      Complex.diskAreaMeasure.real (counterexamplePiece n) ∧
    Complex.diskAreaMeasure.real (counterexamplePiece n) ≤
      counterexampleHeight n ^ 2 / (4 * Real.pi) := by
  rw [diskAreaMeasure_real_counterexamplePiece n]
  have hh0 := counterexampleHeight_pos n; have hh1 := counterexampleHeight_lt_one n
  have hnn : 0 ≤ counterexampleHeight n ^ 2 / (4 * Real.pi) := by positivity
  have h1 := mul_le_mul_of_nonneg_left
    (by linarith : (1 / 4 : ℝ) ≤ 1 - 3 * counterexampleHeight n / 4) hnn
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith : 1 - 3 * counterexampleHeight n / 4 ≤ 1) hnn
  exact ⟨by linarith [show counterexampleHeight n ^ 2 / (4 * Real.pi) * (1 / 4) =
    counterexampleHeight n ^ 2 / (16 * Real.pi) by ring], by linarith⟩

private lemma norm_carlesonBoxAvg_counterexampleSymbol_eq (θ : ℝ) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) :
    ‖carlesonBoxAvg h counterexampleSymbol θ‖ =
      Complex.diskAreaMeasure.real (carlesonBox θ h ∩ counterexampleSupport) /
        Complex.diskAreaMeasure.real (carlesonBox θ h) := by
  have hint_eq : ∫ z in carlesonBox θ h, counterexampleSymbol z ∂Complex.diskAreaMeasure =
      ((Complex.diskAreaMeasure.real (carlesonBox θ h ∩ counterexampleSupport) : ℝ) : ℂ) := by
    rw [setIntegral_congr_ae (measurableSet_carlesonBox θ hh0 hh1)
          (counterexampleSymbol_coeFn_ae.mono fun z hz _ ↦ hz),
      show counterexampleSymbolFun = counterexampleSupport.indicator (fun _ : ℂ ↦ (1 : ℂ)) from
        rfl, setIntegral_indicator measurableSet_counterexampleSupport,
      setIntegral_const, Complex.real_smul, mul_one]
  rw [carlesonBoxAvg_def, hint_eq, norm_mul, norm_inv,
    Complex.norm_of_nonneg (diskAreaMeasure_real_carlesonBox_pos θ hh0 hh1).le,
    Complex.norm_of_nonneg measureReal_nonneg, inv_mul_eq_div]

end AreaBounds

/-! ### 3. Angular Pointwise Vanishing of Carleson Box Averages -/

section PointwiseVanishing

private lemma exists_pos_dist_two_pi_int {θ : ℝ}
    (hθ : θ ∉ Set.range (fun k : ℤ ↦ 2 * Real.pi * k)) :
    ∃ d > 0, ∀ k : ℤ, d ≤ |θ - 2 * Real.pi * k| := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k₀ : ℤ := ⌊θ / (2 * Real.pi)⌋
  have hk₀_le : 2 * Real.pi * k₀ ≤ θ := by
    have h := (Int.floor_le (θ / (2 * Real.pi))).trans_eq (div_eq_mul_inv _ _)
    rw [← div_eq_mul_inv, le_div_iff₀ h2pi] at h; linarith
  have hk₀_lt : 2 * Real.pi * k₀ < θ := lt_of_le_of_ne hk₀_le fun h ↦ hθ ⟨k₀, h⟩
  have hlt_k₁ : θ < 2 * Real.pi * ((k₀ + 1 : ℤ) : ℝ) := by
    have h := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at h; push_cast at h ⊢; linarith
  refine ⟨min (θ - 2 * Real.pi * k₀) (2 * Real.pi * ((k₀ + 1 : ℤ) : ℝ) - θ),
    lt_min (by linarith) (by linarith), fun k ↦ ?_⟩
  rcases le_or_gt k k₀ with hk | hk
  · have h3 := mul_le_mul_of_nonneg_left (Int.cast_le.mpr hk) h2pi.le
    exact (min_le_left _ _).trans ((by linarith : _ ≤ θ - 2 * Real.pi * k).trans (le_abs_self _))
  · have h3 := mul_le_mul_of_nonneg_left (Int.cast_le.mpr (show k₀ + 1 ≤ k from hk)) h2pi.le
    exact (min_le_right _ _).trans ((by linarith : _ ≤ -(θ - 2 * Real.pi * k)).trans
      (neg_le_abs _))

private lemma eventually_carlesonBoxAvg_counterexampleSymbol_eq_zero {θ : ℝ}
    (hθ : θ ∉ Set.range (fun k : ℤ ↦ 2 * Real.pi * k)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), carlesonBoxAvg h counterexampleSymbol θ = 0 := by
  obtain ⟨d, hd0, hd⟩ := exists_pos_dist_two_pi_int hθ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp tendsto_counterexampleAngle_zero).2 (3 * d / 8) (by positivity))
  let h₀ : ℝ := min (min (d / 4) (1 / 2))
    ((Finset.range (N₀ + 1)).inf' Finset.nonempty_range_add_one
      fun n ↦ counterexampleHeight n / 2)
  have hh₀_pos : 0 < h₀ := lt_min (lt_min (by positivity) (by norm_num))
    ((Finset.lt_inf'_iff _).mpr fun n _ ↦ half_pos (counterexampleHeight_pos n))
  filter_upwards [Ioo_mem_nhdsGT hh₀_pos] with h hh
  have hh0 : 0 < h := hh.1
  have hhd4 : h < d / 4 := lt_of_lt_of_le hh.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hh1 : h < 1 := lt_of_lt_of_le hh.2
    (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num))
  have hdisj : Disjoint (carlesonBox θ h) counterexampleSupport := by
    rw [show counterexampleSupport = ⋃ n : ℕ, counterexamplePiece n from rfl,
      disjoint_iUnion_right]
    intro n; rw [Set.disjoint_left]
    rintro z ⟨s, hs, τ, hτ, rfl⟩ ⟨r, hr, t, ht, hzr⟩
    have hh1_n := counterexampleHeight_lt_one n; have hr_pos_real : 0 < r := by linarith [hr.1]
    have hnorm : s = r := by
      have hn1 := congrArg norm hzr
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith [hs.1]),
        Complex.norm_of_nonneg hr_pos_real.le,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one] at hn1
      exact hn1
    have hexp_eq : Complex.exp ((τ - t : ℝ) * Complex.I) = 1 := by
      have hexp1 : Complex.exp (τ * Complex.I) = Complex.exp (t * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos_real.ne') (by simpa [hnorm] using hzr)
      rw [show ((τ - t : ℝ) : ℂ) * Complex.I = (τ : ℂ) * Complex.I - (t : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_sub, hexp1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have hτt : τ - t = 2 * Real.pi * k := by
      have hIm := congrArg Complex.im hk; norm_num [Complex.mul_im] at hIm; linarith
    have hθ_τ : |θ - τ| < d / 4 := abs_lt.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have ht_abs : |t| < 2 * counterexampleAngle n := by
      have ha0 := counterexampleAngle_pos n; have hha := counterexampleHeight_le_angle n
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hangle_gt : 3 * d / 8 < counterexampleAngle n := by
      have htri : d ≤ |θ - τ| + |t| :=
        (hd k).trans ((by congr 1; linarith : |θ - 2 * Real.pi * k| = |(θ - τ) + t|).trans_le
          (abs_add_le _ _))
      linarith
    have hn_lt : n < N₀ := by
      by_contra hge; exact not_lt_of_gt (hN₀ n (Nat.not_lt.mp hge)) hangle_gt
    have hh_le_hn : h < counterexampleHeight n / 2 :=
      lt_of_lt_of_le hh.2 ((min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (by omega))))
    linarith [hs.1, hr.2]
  rw [← norm_eq_zero, norm_carlesonBoxAvg_counterexampleSymbol_eq θ hh0 hh1,
    hdisj.inter_eq, measureReal_empty, zero_div]

private lemma exists_dyadic_band {h : ℝ} (hh0 : 0 < h) (hh2 : h < 1 / 2) :
    ∃ N : ℕ, (2 : ℝ) ^ (-(N + 2 : ℤ)) < h ∧ h ≤ (2 : ℝ) ^ (-(N + 1 : ℤ)) := by
  have hex : ∃ k : ℕ, (2 : ℝ) ^ (-(k + 2 : ℤ)) < h := by
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 2 : ℤ))) atTop (𝓝 0) := by
      simpa using tendsto_two_zpow_neg_add 2
    rcases eventually_atTop.mp ((tendsto_order.mp htend).2 h hh0) with ⟨k, hk⟩
    exact ⟨k, hk k le_rfl⟩
  classical
  let N : ℕ := Nat.find hex
  refine ⟨N, Nat.find_spec hex, ?_⟩
  cases hN : N with
  | zero => exact hh2.le.trans_eq (by norm_num)
  | succ k =>
    have hle := le_of_not_gt
      (Nat.find_min hex (by dsimp only [N] at hN; rw [hN]; exact Nat.lt_succ_self k))
    convert hle using 2; push_cast; ring

private lemma disjoint_carlesonBox_zero_counterexamplePiece {h : ℝ} (hh0 : 0 < h) (hh2 : h < 1 / 2)
    {N : ℕ} (hN : h ≤ (2 : ℝ) ^ (-(N + 1 : ℤ))) {n : ℕ} (hn : n < N) :
    Disjoint (carlesonBox 0 h) (counterexamplePiece n) := by
  rw [Set.disjoint_left]; rintro z hzS hzE
  rw [carlesonBox_zero_eq_polarCoord h] at hzS
  rw [counterexamplePiece_eq_polarCoord n] at hzE
  rcases hzS with ⟨p, hp, rfl⟩; rcases hzE with ⟨q, hq, hqp⟩
  have hp_tar : p ∈ Complex.polarCoord.target := by
    have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
    exact ⟨mem_Ioi.mpr (by linarith [hp.1.1]), by linarith [hp.2.1], by linarith [hp.2.2]⟩
  rw [Complex.polarCoord.symm.injOn (counterexampleRect_subset_polarCoord_target n hq)
    hp_tar hqp] at hq
  have hle_ang := counterexampleHeight_le_angle n
  have h2h_le : 2 * h ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
    calc 2 * h ≤ 2 * (2 : ℝ) ^ (-(N + 1 : ℤ)) := mul_le_mul_of_nonneg_left hN zero_le_two
      _ = (2 : ℝ) ^ (-(N : ℤ)) := by
          nth_rw 1 [← zpow_one (2 : ℝ)]
          rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have hexp_lt : -(n + 1 : ℤ) < -(N : ℤ) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (lt_of_lt_of_le (by simpa [counterexampleAngle_def] using
        (by linarith [hq.2.1, hp.2.2] : counterexampleAngle n < 2 * h)) h2h_le)
  omega

private lemma counterexampleHeight_sq_add_le (N k : ℕ) :
    counterexampleHeight (N + k) ^ 2 ≤ (1 / 64 : ℝ) ^ k * counterexampleHeight N ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := counterexampleHeight_sq_succ_le (N + k); rw [Nat.add_assoc] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq
      (by rw [pow_succ']; ring))

private lemma tsum_counterexampleHeight_sq_tail (N : ℕ) :
    (∑' k : ℕ, counterexampleHeight (N + k) ^ 2) ≤
      (64 / 63 : ℝ) * (2 : ℝ) ^ (-2 * ((N + 1 : ℤ) ^ 2) - 20) := by
  have hsumm_rhs : Summable fun k : ℕ ↦ (1 / 64 : ℝ) ^ k * counterexampleHeight N ^ 2 :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have htsum := (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (counterexampleHeight_sq_add_le N) hsumm_rhs).tsum_le_tsum
    (counterexampleHeight_sq_add_le N) hsumm_rhs
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    counterexampleHeight_def, ← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul] at htsum
  convert htsum using 2 <;> [norm_num; (congr 1; ring)]

/-- Geometric-tail upper bound on `‖carlesonBoxAvg h counterexampleSymbol 0‖` when
`2 ^ (-(N + 2)) < h ≤ 2 ^ (-(N + 1))` and `0 < h < 1 / 2`. -/
theorem norm_carlesonBoxAvg_counterexampleSymbol_zero_le {h : ℝ} (hh0 : 0 < h) (hh2 : h < 1 / 2)
    {N : ℕ} (hN_low : (2 : ℝ) ^ (-(N + 2 : ℤ)) < h)
    (hN_high : h ≤ (2 : ℝ) ^ (-(N + 1 : ℤ))) :
    ‖carlesonBoxAvg h counterexampleSymbol 0‖ ≤
      (64 / 63 : ℝ) * (2 : ℝ) ^ (-2 * (N : ℤ) ^ 2 + 2 * (N : ℤ) - 20) := by
  have hh1 : h < 1 := hh2.trans (by norm_num)
  have hsub : carlesonBox 0 h ∩ counterexampleSupport ⊆ ⋃ k : ℕ, counterexamplePiece (N + k) := by
    intro z hz; rcases mem_counterexampleSupport_iff.mp hz.2 with ⟨n, hzn⟩
    have hn_ge : N ≤ n := by
      by_contra hlt
      exact Set.disjoint_left.mp
        (disjoint_carlesonBox_zero_counterexamplePiece hh0 hh2 hN_high (Nat.not_le.mp hlt))
        hz.1 hzn
    exact mem_iUnion.mpr ⟨n - N, by rwa [Nat.add_sub_of_le hn_ge]⟩
  have hsumm_sq : Summable fun k : ℕ ↦ counterexampleHeight (N + k) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (counterexampleHeight_sq_add_le N)
      ((summable_geometric_of_lt_one (r := (1 / 64 : ℝ)) (by norm_num) (by norm_num)).mul_right
        (counterexampleHeight N ^ 2))
  have hsumm_area :
      Summable fun k : ℕ ↦ Complex.diskAreaMeasure.real (counterexamplePiece (N + k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ (diskAreaMeasure_real_counterexamplePiece_bounds (N + k)).2) (hsumm_sq.div_const _)
  have hmeas_inter : Complex.diskAreaMeasure.real (carlesonBox 0 h ∩ counterexampleSupport) ≤
      (∑' k : ℕ, counterexampleHeight (N + k) ^ 2) / (4 * Real.pi) := by
    have hfin : ∀ k : ℕ, Complex.diskAreaMeasure (counterexamplePiece (N + k)) ≠ ∞ :=
      fun _ ↦ measure_ne_top _ _
    have hne_top : (∑' k : ℕ, Complex.diskAreaMeasure (counterexamplePiece (N + k))) ≠ ∞ := by
      rw [tsum_congr fun k ↦ (ENNReal.ofReal_toReal (hfin k)).symm]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hsumm_area.toNNReal
    have h2 : Complex.diskAreaMeasure.real (⋃ k : ℕ, counterexamplePiece (N + k)) ≤
        ∑' k : ℕ, Complex.diskAreaMeasure.real (counterexamplePiece (N + k)) := by
      simp only [Measure.real]; rw [← ENNReal.tsum_toReal_eq hfin]
      exact ENNReal.toReal_mono hne_top (measure_iUnion_le _)
    have h3 : (∑' k : ℕ, Complex.diskAreaMeasure.real (counterexamplePiece (N + k))) ≤
        (∑' k : ℕ, counterexampleHeight (N + k) ^ 2) / (4 * Real.pi) := by
      rw [← tsum_div_const]
      exact hsumm_area.tsum_le_tsum
        (fun k ↦ (diskAreaMeasure_real_counterexamplePiece_bounds (N + k)).2) (hsumm_sq.div_const _)
    exact (measureReal_mono hsub (measure_ne_top Complex.diskAreaMeasure _)).trans (h2.trans h3)
  have h2_sq : (2 : ℝ) ^ (-2 * (N : ℤ) - 4) ≤ h ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) hN_low.le 2
    rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul] at hp; convert hp using 2; ring
  have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  rw [norm_carlesonBoxAvg_counterexampleSymbol_eq 0 hh0 hh1]
  calc Complex.diskAreaMeasure.real (carlesonBox 0 h ∩ counterexampleSupport) /
        Complex.diskAreaMeasure.real (carlesonBox 0 h)
      ≤ ((∑' k : ℕ, counterexampleHeight (N + k) ^ 2) / (4 * Real.pi)) / (h ^ 2 / Real.pi) :=
        div_le_div₀ (by positivity) hmeas_inter (by positivity)
          (diskAreaMeasure_real_carlesonBox_bounds 0 hh0 hh1).1
    _ = (∑' k : ℕ, counterexampleHeight (N + k) ^ 2) / (4 * h ^ 2) := by
        field_simp [Real.pi_pos.ne', hh0.ne']
    _ ≤ ((64 / 63 : ℝ) * (2 : ℝ) ^ (-2 * ((N + 1 : ℤ) ^ 2) - 20)) /
          (4 * (2 : ℝ) ^ (-2 * (N : ℤ) - 4)) :=
        div_le_div₀ (by positivity) (tsum_counterexampleHeight_sq_tail N) (by positivity)
          (mul_le_mul_of_nonneg_left h2_sq (by norm_num))
    _ = (64 / 63 : ℝ) * (2 : ℝ) ^ (-2 * (N : ℤ) ^ 2 - 2 * (N : ℤ) - 20) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, mul_div_assoc,
          ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
        congr 2; ring
    _ ≤ (64 / 63 : ℝ) * (2 : ℝ) ^ (-2 * (N : ℤ) ^ 2 + 2 * (N : ℤ) - 20) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by linarith)) (by norm_num)

private lemma tendsto_carlesonBoxAvg_counterexampleSymbol_at_zero :
    Tendsto (fun h : ℝ ↦ carlesonBoxAvg h counterexampleSymbol 0) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp (by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).const_mul (64 / 63 : ℝ) :
    Tendsto (fun N : ℕ ↦ (64 / 63 : ℝ) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0))).2 ε hε)
  let δ : ℝ := (2 : ℝ) ^ (-(M + 1 : ℤ))
  have hδ_le_half : δ ≤ 1 / 2 := (zpow_le_zpow_right₀ (by norm_num)
    (by omega : (-(M + 1 : ℤ)) ≤ -1)).trans_eq (by norm_num)
  refine ⟨δ, by dsimp only [δ]; positivity, fun {h} hh0 hdist ↦ ?_⟩
  have hh_lt_δ : h < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
  have hh_lt_half : h < 1 / 2 := hh_lt_δ.trans_le hδ_le_half
  obtain ⟨N, hN_low, hN_high⟩ := exists_dyadic_band hh0 hh_lt_half
  have hMN : M ≤ N := by
    have hexp_lt : -(N + 2 : ℤ) < -(M + 1 : ℤ) :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hN_low.trans hh_lt_δ)
    omega
  have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  have hpow_le : (2 : ℝ) ^ (-2 * (N : ℤ) ^ 2 + 2 * (N : ℤ) - 20) ≤ (1 / 2 : ℝ) ^ N :=
    (zpow_le_zpow_right₀ (by norm_num) (by nlinarith :
      -2 * (N : ℤ) ^ 2 + 2 * (N : ℤ) - 20 ≤ -(N : ℤ))).trans_eq
      (by rw [zpow_neg (2 : ℝ) (N : ℤ), zpow_natCast, ← inv_pow, one_div])
  rw [dist_zero_right]
  exact (norm_carlesonBoxAvg_counterexampleSymbol_zero_le hh0 hh_lt_half hN_low hN_high).trans_lt
    ((mul_le_mul_of_nonneg_left hpow_le (by norm_num)).trans_lt (hM N hMN))

/-- Angular pointwise vanishing of Carleson box averages for `counterexampleSymbol`: for every
fixed `θ : ℝ`, `carlesonBoxAvg h counterexampleSymbol θ → 0` as `h → 0⁺`. -/
theorem tendsto_carlesonBoxAvg_counterexampleSymbol_zero (θ : ℝ) :
    Tendsto (fun h : ℝ ↦ carlesonBoxAvg h counterexampleSymbol θ) (𝓝[>] 0) (𝓝 0) := by
  by_cases hθ : θ ∈ Set.range (fun k : ℤ ↦ 2 * Real.pi * k)
  · rcases hθ with ⟨k, rfl⟩
    rw [show (fun h : ℝ ↦ carlesonBoxAvg h counterexampleSymbol (2 * Real.pi * k)) =
      fun h : ℝ ↦ carlesonBoxAvg h counterexampleSymbol 0 from funext fun h ↦ by
        simpa only [zero_add] using carlesonBoxAvg_periodic h counterexampleSymbol 0 k]
    exact tendsto_carlesonBoxAvg_counterexampleSymbol_at_zero
  · exact tendsto_const_nhds.congr'
      ((eventually_carlesonBoxAvg_counterexampleSymbol_eq_zero hθ).mono fun _ hx ↦ hx.symm)

end PointwiseVanishing

/-! ### 4. Failure of Angular Uniform Vanishing -/

section NonUniformity

/-- Lower bound `1 / 32 ≤ ‖carlesonBoxAvg (counterexampleHeight n) counterexampleSymbol
(counterexampleAngle n)‖` for every `n : ℕ`. -/
theorem le_norm_carlesonBoxAvg_counterexampleSymbol (n : ℕ) :
    (1 / 32 : ℝ) ≤
      ‖carlesonBoxAvg (counterexampleHeight n) counterexampleSymbol (counterexampleAngle n)‖ := by
  have hh0 := counterexampleHeight_pos n; have hh1 := counterexampleHeight_lt_one n
  have hsub : counterexamplePiece n ⊆
      carlesonBox (counterexampleAngle n) (counterexampleHeight n) ∩ counterexampleSupport :=
    subset_inter (counterexamplePiece_subset_carlesonBox n) (subset_iUnion counterexamplePiece n)
  rw [norm_carlesonBoxAvg_counterexampleSymbol_eq (counterexampleAngle n) hh0 hh1]
  calc (1 / 32 : ℝ)
      = (counterexampleHeight n ^ 2 / (16 * Real.pi)) /
          (2 * counterexampleHeight n ^ 2 / Real.pi) := by
        field_simp [Real.pi_pos.ne', hh0.ne']; norm_num
    _ ≤ Complex.diskAreaMeasure.real
          (carlesonBox (counterexampleAngle n) (counterexampleHeight n) ∩ counterexampleSupport) /
          Complex.diskAreaMeasure.real
            (carlesonBox (counterexampleAngle n) (counterexampleHeight n)) :=
        div_le_div₀ (by positivity) ((diskAreaMeasure_real_counterexamplePiece_bounds n).1.trans
            (measureReal_mono hsub (measure_ne_top Complex.diskAreaMeasure _)))
          (diskAreaMeasure_real_carlesonBox_pos (counterexampleAngle n) hh0 hh1)
          (diskAreaMeasure_real_carlesonBox_bounds (counterexampleAngle n) hh0 hh1).2

/-- Failure of angular uniform convergence: for every `n : ℕ`,
`1 / 32 ≤ ⨆ θ : ℝ, ‖carlesonBoxAvg (counterexampleHeight n) counterexampleSymbol θ‖`. -/
theorem le_iSup_norm_carlesonBoxAvg_counterexampleSymbol (n : ℕ) :
    (1 / 32 : ℝ) ≤ ⨆ θ : ℝ, ‖carlesonBoxAvg (counterexampleHeight n) counterexampleSymbol θ‖ :=
  (le_norm_carlesonBoxAvg_counterexampleSymbol n).trans
    (le_ciSup (bddAbove_range_norm_carlesonBoxAvg (counterexampleHeight_pos n)
      (counterexampleHeight_lt_one n) counterexampleSymbol) (counterexampleAngle n))

end NonUniformity

/-! ### 5. Non-Compactness of the Toeplitz Operator -/

section NonCompactness

/-- Test points $a_{n+1} = (1 - 3 h_{n+1}/4) e^{i\theta_{n+1}} \in \mathbb{D}$. -/
@[expose] def counterexampleTestPoint (n : ℕ) : ℂ :=
  ((1 - 3 * counterexampleHeight n / 4 : ℝ) : ℂ) *
    Complex.exp (counterexampleAngle n * Complex.I)
/-- Modulus `‖counterexampleTestPoint n‖ = 1 - 3 * counterexampleHeight n / 4`. -/
theorem norm_counterexampleTestPoint (n : ℕ) :
    ‖counterexampleTestPoint n‖ = 1 - 3 * counterexampleHeight n / 4 := by
  have hh1 := counterexampleHeight_lt_one n
  rw [show counterexampleTestPoint n = ((1 - 3 * counterexampleHeight n / 4 : ℝ) : ℂ) *
    Complex.exp (counterexampleAngle n * Complex.I) from rfl,
    norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
/-- Membership `counterexampleTestPoint n ∈ ball (0 : ℂ) 1`. -/
theorem counterexampleTestPoint_mem_ball (n : ℕ) :
    counterexampleTestPoint n ∈ ball (0 : ℂ) 1 := by
  have hh0 := counterexampleHeight_pos n
  rw [mem_ball_zero_iff, norm_counterexampleTestPoint n]; linarith
/-- Boundary approach `‖counterexampleTestPoint n‖ → 1` as `n → ∞`. -/
theorem tendsto_norm_counterexampleTestPoint :
    Tendsto (fun n : ℕ ↦ ‖counterexampleTestPoint n‖) atTop (𝓝 1) := by
  have hheight : Tendsto counterexampleHeight atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (counterexampleHeight_pos n).le) counterexampleHeight_le_angle
      tendsto_counterexampleAngle_zero
  rw [show (fun n : ℕ ↦ ‖counterexampleTestPoint n‖) =
    fun n : ℕ ↦ 1 - 3 * counterexampleHeight n / 4 from funext norm_counterexampleTestPoint]
  simpa using tendsto_const_nhds.sub ((hheight.const_mul 3).div_const 4)

private lemma norm_one_sub_exp_ofReal_mul_I_le (u : ℝ) :
    ‖1 - Complex.exp (u * Complex.I)‖ ≤ |u| := by
  have hsq : ‖1 - Complex.exp (u * Complex.I)‖ ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, sq_abs]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos2 := Real.cos_two_mul (u / 2)
    have hsc_u := Real.sin_sq_add_cos_sq u
    have hsc_half := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at hcos2; nlinarith
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq.le).trans
    ((mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq
      (by rw [abs_div, Nat.abs_ofNat]; ring))

private lemma norm_one_sub_star_counterexampleTestPoint_mul_le (n : ℕ) {z : ℂ}
    (hz : z ∈ counterexamplePiece n) :
    ‖1 - star (counterexampleTestPoint n) * z‖ ≤ 2 * counterexampleHeight n := by
  rcases mem_counterexamplePiece_iff.mp hz with ⟨r, hr, t, ht, rfl⟩
  have hh0 := counterexampleHeight_pos n; have hh1 := counterexampleHeight_lt_one n
  let b : ℝ := 1 - 3 * counterexampleHeight n / 4
  let u : ℝ := t - counterexampleAngle n
  have hb0 : 0 < b := by dsimp only [b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hu : |u| < counterexampleHeight n / 4 := by
    dsimp only [u]; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hprod : star (counterexampleTestPoint n) * ((r : ℂ) * Complex.exp (t * Complex.I)) =
      ((b * r : ℝ) : ℂ) * Complex.exp (u * Complex.I) := by
    rw [show counterexampleTestPoint n = ((b : ℝ) : ℂ) *
      Complex.exp (counterexampleAngle n * Complex.I) from rfl, star_mul',
      Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add]
    congr 1 <;> [push_cast; (congr 1; dsimp only [u]; push_cast)] <;> ring
  rw [show 1 - star (counterexampleTestPoint n) * ((r : ℂ) * Complex.exp (t * Complex.I)) =
    ((1 - b * r : ℝ) : ℂ) + ((b * r : ℝ) : ℂ) * (1 - Complex.exp (u * Complex.I)) by
      rw [hprod]; push_cast; ring]
  have hbr0 : 0 < b * r := mul_pos hb0 (by linarith [hr.1])
  have hbr1 : b * r < 1 := by nlinarith [hr.2]
  calc ‖((1 - b * r : ℝ) : ℂ) + ((b * r : ℝ) : ℂ) * (1 - Complex.exp (u * Complex.I))‖
      ≤ (1 - b * r) + (b * r) * ‖1 - Complex.exp (u * Complex.I)‖ := by
        simpa only [norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ 1 - b * r),
          Complex.norm_of_nonneg hbr0.le] using norm_add_le
          (((1 - b * r : ℝ) : ℂ)) (((b * r : ℝ) : ℂ) * (1 - Complex.exp (u * Complex.I)))
    _ ≤ (1 - b) + (1 - r) + 1 * |u| := by
        have h1 : 1 - b * r ≤ (1 - b) + (1 - r) := by nlinarith [hr.1, hr.2]
        have h2 := mul_le_mul hbr1.le (norm_one_sub_exp_ofReal_mul_I_le u)
          (norm_nonneg _) zero_le_one
        linarith
    _ ≤ 2 * counterexampleHeight n := by dsimp only [b]; linarith [hr.1, hu]

/-- Pointwise lower bound $\frac{9}{256 h_{n+1}^2} \le |k_{a_{n+1}}(z)|^2$ on
`counterexamplePiece n`. -/
theorem norm_sq_normedBergmanKernel_counterexampleTestPoint_ge (n : ℕ) {z : ℂ}
    (hz : z ∈ counterexamplePiece n) :
    (9 : ℝ) / (256 * counterexampleHeight n ^ 2) ≤
      ‖Complex.DiskBergmanSpace.normedBergmanKernel (counterexampleTestPoint n)
        (counterexampleTestPoint_mem_ball n) z‖ ^ 2 := by
  have hh0 := counterexampleHeight_pos n; have hh1 := counterexampleHeight_lt_one n
  have hzb : z ∈ ball (0 : ℂ) 1 := counterexamplePiece_subset_ball n hz
  have ha := counterexampleTestPoint_mem_ball n
  rw [Complex.DiskBergmanSpace.normedBergmanKernel_apply_of_mem _ ha hzb, norm_mul, norm_pow,
    norm_inv, mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
  have hnum : (3 * counterexampleHeight n / 4) ^ 2 ≤
      ‖((1 - ‖counterexampleTestPoint n‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
    rw [norm_counterexampleTestPoint n, Complex.norm_of_nonneg (by nlinarith)]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hden_pos : 0 < ‖1 - star (counterexampleTestPoint n) * z‖ :=
    norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha)
      (mem_ball_zero_iff.mp hzb).le)
  have hden : ‖1 - star (counterexampleTestPoint n) * z‖ ^ 4 ≤
      (2 * counterexampleHeight n) ^ 4 :=
    pow_le_pow_left₀ hden_pos.le (norm_one_sub_star_counterexampleTestPoint_mul_le n hz) 4
  calc (9 : ℝ) / (256 * counterexampleHeight n ^ 2)
      = (3 * counterexampleHeight n / 4) ^ 2 * ((2 * counterexampleHeight n) ^ 4)⁻¹ := by
        field_simp [hh0.ne']; norm_num
    _ ≤ ‖((1 - ‖counterexampleTestPoint n‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 *
          (‖1 - star (counterexampleTestPoint n) * z‖ ^ 4)⁻¹ :=
        mul_le_mul hnum (inv_anti₀ (by positivity) hden) (by positivity) (by positivity)

private lemma integrable_norm_sq_normedBergmanKernel (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    Integrable (fun z ↦ ‖Complex.DiskBergmanSpace.normedBergmanKernel a ha z‖ ^ 2)
      Complex.diskAreaMeasure := by
  let k := Complex.DiskBergmanSpace.normedBergmanKernel a ha
  refine ((Lp.memLp (Complex.DiskBergmanSpace.toLpTwo k)).integrable_norm_rpow
    (by norm_num) (by norm_num)).congr ?_
  filter_upwards [Complex.DiskBergmanSpace.toLpTwo_coeFn_ae k] with z hz
  rw [hz, ENNReal.toReal_ofNat, Real.rpow_two]

/-- Uniform positive lower bound on the Berezin transform along `counterexampleTestPoint n`. -/
theorem le_re_berezinTransform_counterexampleSymbol (n : ℕ) :
    (9 : ℝ) / (4096 * Real.pi) ≤
      (berezinTransform counterexampleSymbol (counterexampleTestPoint n)).re := by
  have ha := counterexampleTestPoint_mem_ball n; have hh0 := counterexampleHeight_pos n
  let k := Complex.DiskBergmanSpace.normedBergmanKernel (counterexampleTestPoint n) ha
  have hint_prod_int : Integrable
      (fun z ↦ counterexampleSymbolFun z * ((‖k z‖ ^ 2 : ℝ) : ℂ)) Complex.diskAreaMeasure :=
    (integrable_norm_sq_normedBergmanKernel (counterexampleTestPoint n) ha).ofReal.bdd_mul
      measurable_counterexampleSymbolFun.aestronglyMeasurable
      (Eventually.of_forall norm_counterexampleSymbolFun_le)
  have hint_eq : berezinTransform counterexampleSymbol (counterexampleTestPoint n) =
      ∫ z, counterexampleSymbolFun z * ((‖k z‖ ^ 2 : ℝ) : ℂ) ∂Complex.diskAreaMeasure := by
    rw [berezinTransform_eq_integral counterexampleSymbol ha]
    exact integral_congr_ae (counterexampleSymbol_coeFn_ae.mono fun z hz ↦ by dsimp only; rw [hz])
  have hlow_fun :
      (counterexamplePiece n).indicator (fun _ : ℂ ↦ (9 : ℝ) / (256 * counterexampleHeight n ^ 2)) ≤
        fun z ↦ (counterexampleSymbolFun z * ((‖k z‖ ^ 2 : ℝ) : ℂ)).re := fun z ↦ by
    dsimp only
    by_cases hz : z ∈ counterexamplePiece n
    · rw [indicator_of_mem hz,
        counterexampleSymbolFun_apply_of_mem (subset_iUnion counterexamplePiece n hz),
        one_mul, Complex.ofReal_re]
      exact norm_sq_normedBergmanKernel_counterexampleTestPoint_ge n hz
    · rw [indicator_of_notMem hz]
      by_cases hsupp : z ∈ counterexampleSupport
      · rw [counterexampleSymbolFun_apply_of_mem hsupp, one_mul, Complex.ofReal_re]; positivity
      · rw [counterexampleSymbolFun_apply_of_notMem hsupp, zero_mul, Complex.zero_re]
  have hint_low := integral_mono
    ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      (measurableSet_counterexamplePiece n)) hint_prod_int.re hlow_fun
  rw [integral_indicator (measurableSet_counterexamplePiece n), setIntegral_const,
    smul_eq_mul] at hint_low
  rw [hint_eq]
  change (9 : ℝ) / (4096 * Real.pi) ≤
    RCLike.re (∫ z, counterexampleSymbolFun z * ((‖k z‖ ^ 2 : ℝ) : ℂ) ∂Complex.diskAreaMeasure)
  rw [← integral_re hint_prod_int]
  calc (9 : ℝ) / (4096 * Real.pi)
      = (counterexampleHeight n ^ 2 / (16 * Real.pi)) *
          ((9 : ℝ) / (256 * counterexampleHeight n ^ 2)) := by
        field_simp [Real.pi_pos.ne', hh0.ne']; norm_num
    _ ≤ Complex.diskAreaMeasure.real (counterexamplePiece n) *
          ((9 : ℝ) / (256 * counterexampleHeight n ^ 2)) :=
        mul_le_mul_of_nonneg_right (diskAreaMeasure_real_counterexamplePiece_bounds n).1
          (by positivity)
    _ ≤ _ := hint_low

/-- Non-compactness of the Bergman Toeplitz operator `bergmanToeplitz counterexampleSymbol`. -/
theorem not_isCompactOperator_bergmanToeplitz_counterexampleSymbol :
    ¬ IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz counterexampleSymbol) := by
  intro hT
  let u : ℕ → Complex.DiskBergmanSpace 2 := fun n ↦
    Complex.DiskBergmanSpace.normedBergmanKernel
      (counterexampleTestPoint n) (counterexampleTestPoint_mem_ball n)
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦
    Complex.DiskBergmanSpace.norm_normedBergmanKernel _ _
  have hnorm_tendsto : Tendsto
      (fun n : ℕ ↦ ‖Complex.DiskBergmanSpace.bergmanToeplitz counterexampleSymbol (u n)‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using (continuous_norm.tendsto 0).comp
      (Complex.DiskBergmanSpace.tendsto_zero_of_isCompactOperator_of_tendsto_inner hT
        (Eventually.of_forall fun n ↦ (hu_norm n).le)
        (Complex.DiskBergmanSpace.tendsto_inner_normedBergmanKernel_zero (a := fun n ↦
          ⟨counterexampleTestPoint n, counterexampleTestPoint_mem_ball n⟩)
          tendsto_norm_counterexampleTestPoint))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hnorm_tendsto).2 ((9 : ℝ) / (4096 * Real.pi)) (by positivity))
  have hlow : (9 : ℝ) / (4096 * Real.pi) ≤
      ‖Complex.DiskBergmanSpace.bergmanToeplitz counterexampleSymbol (u N)‖ := by
    calc (9 : ℝ) / (4096 * Real.pi)
        ≤ (berezinTransform counterexampleSymbol (counterexampleTestPoint N)).re :=
          le_re_berezinTransform_counterexampleSymbol N
      _ ≤ ‖berezinTransform counterexampleSymbol (counterexampleTestPoint N)‖ :=
          Complex.re_le_norm _
      _ = ‖⟪u N, Complex.DiskBergmanSpace.bergmanToeplitz counterexampleSymbol (u N)⟫_ℂ‖ := by
          rw [berezinTransform_apply_of_mem counterexampleSymbol
            (counterexampleTestPoint_mem_ball N)]
      _ ≤ ‖Complex.DiskBergmanSpace.bergmanToeplitz counterexampleSymbol (u N)‖ :=
          (norm_inner_le_norm _ _).trans_eq (by rw [hu_norm N, one_mul])
  exact not_lt_of_ge hlow (hN N le_rfl)

/-- Angular pointwise vanishing of Carleson box averages does not imply compactness of the
corresponding Bergman Toeplitz operator. -/
theorem box_pointwise_counterexample :
    (∀ θ : ℝ, Tendsto (fun h : ℝ ↦ carlesonBoxAvg h counterexampleSymbol θ) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ n : ℕ, (1 / 32 : ℝ) ≤
      ⨆ θ : ℝ, ‖carlesonBoxAvg (counterexampleHeight n) counterexampleSymbol θ‖) ∧
    ¬ IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz counterexampleSymbol) :=
  ⟨tendsto_carlesonBoxAvg_counterexampleSymbol_zero,
    le_iSup_norm_carlesonBoxAvg_counterexampleSymbol,
    not_isCompactOperator_bergmanToeplitz_counterexampleSymbol⟩

end NonCompactness

end Papers.arxiv_2609_24614
