module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2608_10892.RisingSunProof

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Applications of the Sharp One-Sided John--Nirenberg Inequality for $\mathrm{BLO}$

This module formalizes Section 4 of Chao Zhang, *Sharp constants in the One-sided John--Nirenberg
inequality for functions of bounded lower oscillation* (`arXiv:2608.10892`), deriving three
families of quantitative consequences from the sharp one-sided distribution estimate:

1. **Exponential integrability and localized Muckenhoupt $A_1$ weights**: localized $A_1(I_0)$
   characteristic `muckenhouptA1ConstOn` and weight membership `MemMuckenhouptA1On`, global bridge
   to `MeasureTheory.muckenhouptA1Char`, exponential oscillation integrability and average bound
   $\le e^\alpha / (1 - \alpha)$ for $0 < \alpha < 1$, localized $A_1(I_0)$ bound for
   $w_\alpha = \exp(\alpha f / B)$, and uniform optimality of the exponent range $0 < \alpha < 1$
   on the unit ball of $\mathrm{BLO}((0, 1))$.
2. **Quantitative $L^p$ moment bounds and Stirling asymptotic**: positive-moment integrability and
   upper bound $\le (e\,\Gamma(p + 1, 1))^{1 / p} \lVert f\rVert_{\mathrm{BLO}(I_0)}$ for all
   $p > 0$ and $f \in \mathrm{BLO}(I_0)$, Stirling asymptotic equivalence
   $(e\,\Gamma(p + 1, 1))^{1 / p} \sim p / e$ as $p \to \infty$, exact $L^p$ moments of
   $-\log x$ on $(0, 1)$, and optimality of the asymptotic growth coefficient $1 / e$.
3. **Global $\mathrm{BMO}$-to-$\mathrm{BLO}$ endpoint transfer**: one-sided exponential tail
   estimates on every bounded interval $I \subset \mathbb{R}$ for operators satisfying linear
   ($\lVert Th\rVert_{\mathrm{BLO}(\mathbb{R})} \le C_T \lVert h\rVert_{\mathrm{BMO}(\mathbb{R})}$)
   or quadratic ($\lVert Sh\rVert_{\mathrm{BLO}(\mathbb{R})} \le
   C \lVert h\rVert_{\mathrm{BMO}(\mathbb{R})}^2$) global bounds, instantiated on the unbounded
   global function $x \mapsto \max(0, -\log |x|)$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2608_10892`:

* `muckenhouptA1ConstOn`, `muckenhouptA1ConstOn_mono`, `MemMuckenhouptA1On`,
  `iSup_muckenhouptA1ConstOn_eq_muckenhouptA1Char`.
* `integrableOn_and_setAverage_exp_blo_le`, `bloExpWeight`,
  `integrableOn_exp_blo`, `setAverage_div_essInf_exp_blo_le`,
  `muckenhouptA1ConstOn_bloExpWeight_le`, `memMuckenhouptA1On_bloExpWeight`.
* `not_integrableOn_exp_mul_neg_log_Ioo_zero_one`,
  `muckenhouptA1ConstOn_bloExpWeight_neg_log_eq_top`,
  `not_memMuckenhouptA1On_bloExpWeight_neg_log`,
  `exists_unit_blo_not_integrableOn_and_not_memMuckenhouptA1On`.
* `integrableOn_and_setAverage_rpow_blo_le`,
  `isEquivalent_gamma_add_one_rpow_inv_atTop`,
  `isEquivalent_bloMomentConst_atTop`,
  `integral_neg_log_rpow_Ioo_zero_one`,
  `inv_exp_one_le_of_blo_moment_asymptotic`.
* `bmoSeminormReal`, `ofReal_bmoSeminormReal`,
  `bloOneSidedBound_mono_left`,
  `global_bmo_to_blo_tail_le_of_bloSeminorm_le`,
  `global_bmo_to_blo_tail_le`,
  `global_bmo_sq_to_blo_tail_le_of_bloSeminorm_le`,
  `global_bmo_sq_to_blo_tail_le`,
  `max_zero_neg_log_abs_global_bmo_blo_witness`.

## Source correspondence

Corresponds to Section 4 of `arXiv:2608.10892`:

* Corollary 4.1 & Eq. (21)–(22):
  `muckenhouptA1ConstOn`, `muckenhouptA1ConstOn_def`,
  `muckenhouptA1ConstOn_mono`, `MemMuckenhouptA1On`,
  `memMuckenhouptA1On_def`, `memMuckenhouptA1On_iff`,
  `iSup_muckenhouptA1ConstOn_eq_muckenhouptA1Char`,
  `integrableOn_and_setAverage_exp_blo_le`, `bloExpWeight`,
  `bloExpWeight_def`, `bloExpWeight_apply`,
  `integrableOn_exp_blo`, `setAverage_div_essInf_exp_blo_le`,
  `muckenhouptA1ConstOn_bloExpWeight_le`, `memMuckenhouptA1On_bloExpWeight`,
  `not_integrableOn_exp_mul_neg_log_Ioo_zero_one`,
  `muckenhouptA1ConstOn_bloExpWeight_neg_log_eq_top`,
  `not_memMuckenhouptA1On_bloExpWeight_neg_log`,
  `exists_unit_blo_not_integrableOn_and_not_memMuckenhouptA1On`.
* Corollary 4.2 & Eq. (23)–(24):
  `integrableOn_and_setAverage_rpow_blo_le`,
  `isEquivalent_gamma_add_one_rpow_inv_atTop`,
  `isEquivalent_bloMomentConst_atTop`,
  `integral_neg_log_rpow_Ioo_zero_one`,
  `inv_exp_one_le_of_blo_moment_asymptotic`.
* Eq. (25):
  `bmoSeminormReal`, `bmoSeminormReal_def`,
  `bmoSeminormReal_nonneg`, `ofReal_bmoSeminormReal`,
  `bloOneSidedBound_mono_left`,
  `global_bmo_to_blo_tail_le_of_bloSeminorm_le`,
  `global_bmo_to_blo_tail_le`,
  `global_bmo_sq_to_blo_tail_le_of_bloSeminorm_le`,
  `global_bmo_sq_to_blo_tail_le`,
  `max_zero_neg_log_abs_global_bmo_blo_witness`.
-/

@[expose] public section

open Asymptotics Filter Function intervalIntegral MeasureTheory Metric Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2608_10892

/-! ### 1. Exponential Integrability and Localized Muckenhoupt $A_1$ Weights -/

section ExponentialIntegrabilityAndA1

/-- Localized Muckenhoupt $A_1(I_0)$ characteristic `[w]_{A_1(I₀)}` of a weight `w : ℝ → ℝ≥0∞` on
`I₀ : Set ℝ`, defined as the supremum of
`(⨍⁻ x in I, w x ∂volume) * (essInf w (volume.restrict I))⁻¹` over all nondegenerate bounded
subintervals `I ⊆ I₀`. -/
noncomputable def muckenhouptA1ConstOn (w : ℝ → ℝ≥0∞) (I₀ : Set ℝ) : ℝ≥0∞ :=
  ⨆ (I : Set ℝ) (_ : I ⊆ I₀) (_ : IsBoundedInterval I),
    (⨍⁻ x in I, w x ∂volume) * (essInf w (volume.restrict I))⁻¹

/-- Definitional unfolding of `muckenhouptA1ConstOn`. -/
theorem muckenhouptA1ConstOn_def (w : ℝ → ℝ≥0∞) (I₀ : Set ℝ) :
    muckenhouptA1ConstOn w I₀ =
      ⨆ (I : Set ℝ) (_ : I ⊆ I₀) (_ : IsBoundedInterval I),
        (⨍⁻ x in I, w x ∂volume) * (essInf w (volume.restrict I))⁻¹ := rfl

/-- Domain monotonicity of `muckenhouptA1ConstOn`: if `J ⊆ I₀`, then
`muckenhouptA1ConstOn w J ≤ muckenhouptA1ConstOn w I₀`. -/
theorem muckenhouptA1ConstOn_mono {w : ℝ → ℝ≥0∞} {J I₀ : Set ℝ} (h : J ⊆ I₀) :
    muckenhouptA1ConstOn w J ≤ muckenhouptA1ConstOn w I₀ := by
  rw [muckenhouptA1ConstOn_def, muckenhouptA1ConstOn_def]
  exact iSup₂_le fun I hIJ ↦ iSup_le fun hI ↦
    le_iSup₂_of_le I (hIJ.trans h) (le_iSup_of_le hI le_rfl)

/-- Localized Muckenhoupt $A_1(I_0)$ weight membership on `I₀ : Set ℝ`: `w` is almost everywhere
measurable on `I₀`, satisfies `0 < w x < ∞` almost everywhere on `I₀`, and has finite localized
$A_1$ characteristic `muckenhouptA1ConstOn w I₀ < ∞`. -/
def MemMuckenhouptA1On (w : ℝ → ℝ≥0∞) (I₀ : Set ℝ) : Prop :=
  AEMeasurable w (volume.restrict I₀) ∧
    (∀ᵐ x ∂volume.restrict I₀, 0 < w x ∧ w x < ∞) ∧
    muckenhouptA1ConstOn w I₀ < ∞

/-- Definitional unfolding of `MemMuckenhouptA1On`. -/
theorem memMuckenhouptA1On_def (w : ℝ → ℝ≥0∞) (I₀ : Set ℝ) :
    MemMuckenhouptA1On w I₀ =
      (AEMeasurable w (volume.restrict I₀) ∧
        (∀ᵐ x ∂volume.restrict I₀, 0 < w x ∧ w x < ∞) ∧
        muckenhouptA1ConstOn w I₀ < ∞) := rfl

@[simp, grind =]
theorem memMuckenhouptA1On_iff {w : ℝ → ℝ≥0∞} {I₀ : Set ℝ} :
    MemMuckenhouptA1On w I₀ ↔
      AEMeasurable w (volume.restrict I₀) ∧
        (∀ᵐ x ∂volume.restrict I₀, 0 < w x ∧ w x < ∞) ∧
        muckenhouptA1ConstOn w I₀ < ∞ := Iff.rfl

/-- The supremum of `muckenhouptA1ConstOn w I₀` over all bounded intervals `I₀ ⊆ ℝ`
coincides with the global Muckenhoupt $A_1$ characteristic
`MeasureTheory.muckenhouptA1Char volume w` on `ℝ`. -/
theorem iSup_muckenhouptA1ConstOn_eq_muckenhouptA1Char (w : ℝ → ℝ≥0∞) :
    (⨆ (I₀ : Set ℝ) (_ : IsBoundedInterval I₀), muckenhouptA1ConstOn w I₀) =
      muckenhouptA1Char volume w := by
  rw [muckenhouptA1Char_eq_iSup_essInf]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun I₀ _ ↦ ?_
    rw [muckenhouptA1ConstOn_def]
    refine iSup₂_le fun I _ ↦ iSup_le fun hI ↦ ?_
    obtain ⟨c, r, hr, _, hae, _, _, _⟩ := hI.exists_ball_ae_eq
    have hball : IsBoundedInterval (ball c r) := isBoundedInterval_ball c hr
    have hrest : volume.restrict I = volume.restrict (ball c r) := Measure.restrict_congr_set hae
    rw [hrest]
    exact le_iSup₂_of_le c r <| le_iSup₂_of_le hr hball.volume_pos.ne' <|
      le_iSup_of_le hball.volume_lt_top.ne le_rfl
  · refine iSup₂_le fun x r ↦ iSup₂_le fun hr _ ↦ iSup_le fun _ ↦ ?_
    have hball : IsBoundedInterval (ball x r) := isBoundedInterval_ball x hr
    refine le_iSup₂_of_le (ball x r) hball ?_
    rw [muckenhouptA1ConstOn_def]
    exact le_iSup₂_of_le (ball x r) Subset.rfl (le_iSup_of_le hball le_rfl)

private lemma restrict_ne_zero_of_isBoundedInterval {I : Set ℝ} (hI : IsBoundedInterval I) :
    volume.restrict I ≠ 0 := fun h0 ↦
  hI.volume_pos.ne' (by simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)

private lemma restrict_meas_gt_max_zero_div_le {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) {B : ℝ} (hB : B = bloSeminormOnReal f I₀) (hpos : 0 < B)
    {I : Set ℝ} (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    (volume.restrict I) {x : ℝ | t < max 0 ((f x - essInf f (volume.restrict I)) / B)} ≤
      ENNReal.ofReal (volume.real I * min 1 (Real.exp (1 - t))) := by
  let m : ℝ := essInf f (volume.restrict I)
  have hset : {x : ℝ | t < max 0 ((f x - m) / B)} ∩ I = {x ∈ I | t * B < f x - m} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, lt_max_iff, not_lt_of_gt ht, false_or,
      lt_div_iff₀ hpos, and_comm]
  rw [Measure.restrict_apply' hI.measurableSet, hset]
  have hfin : volume {x ∈ I | t * B < f x - m} ≠ ∞ :=
    ((measure_mono (sep_subset _ _)).trans_lt hI.volume_lt_top).ne
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def]
  have hjn := one_sided_john_nirenberg_blo_of_pos hI₀ hf (hB ▸ hpos) hsub hI (mul_pos ht hpos)
  rw [← hB, mul_div_cancel_right₀ t hpos.ne'] at hjn
  have hvol_le : volume.real {x ∈ I | t * B < f x - m} ≤
      volume.real I * min 1 (Real.exp (1 - t)) := by
    have h1 := (div_le_iff₀ hI.volumeReal_pos).mp hjn
    linarith [mul_comm (min 1 (Real.exp (1 - t))) (volume.real I)]
  exact ENNReal.ofReal_le_ofReal hvol_le

private lemma lintegral_min_one_exp_mul_exp_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (Real.exp (1 - t)) * (α * Real.exp (α * t))) =
      ENNReal.ofReal (Real.exp α / (1 - α) - 1) := by
  let φ : ℝ → ℝ := fun t ↦ min 1 (Real.exp (1 - t)) * (α * Real.exp (α * t))
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦
    mul_nonneg (le_min zero_le_one (Real.exp_nonneg _)) (mul_nonneg hα₀.le (Real.exp_nonneg _))
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hφ_Ioc : EqOn φ (fun t ↦ α * Real.exp (α * t)) (Ioc 0 1) := fun t ht ↦ by
    have hmin : min 1 (Real.exp (1 - t)) = 1 :=
      min_eq_left (Real.one_le_exp (sub_nonneg.mpr ht.2))
    simp [φ, hmin]
  have hφ_Ioi : EqOn φ (fun t ↦ α * Real.exp 1 * (t ^ ((1 : ℝ) - 1) * Real.exp (-((1 - α) * t))))
      (Ioi 1) := fun t (ht : 1 < t) ↦ by
    have hmin : min 1 (Real.exp (1 - t)) = Real.exp (1 - t) :=
      min_eq_right (Real.exp_le_one_iff.mpr (by linarith))
    dsimp [φ]
    rw [hmin, sub_self, Real.rpow_zero, one_mul, mul_comm (Real.exp (1 - t)), mul_assoc,
      ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint_Ioc : IntegrableOn φ (Ioc 0 1) volume :=
    IntegrableOn.congr_fun (Continuous.integrableOn_Ioc (by fun_prop)) hφ_Ioc.symm measurableSet_Ioc
  have hint_Ioi : IntegrableOn φ (Ioi 1) volume :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1) h1α zero_lt_one).const_mul
        (α * Real.exp 1))
      hφ_Ioi.symm measurableSet_Ioi
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hint : IntegrableOn φ (Ioi 0) volume := by
    rw [← hunion]
    exact hint_Ioc.union hint_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hφ_nn), ← hunion,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi]
  have val_Ioc : ∫ t in Ioc (0 : ℝ) 1, φ t = Real.exp α - 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hφ_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t := fun t _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s ↦ α * Real.exp (α * s)).intervalIntegrable 0 1)]
    simp
  have val_Ioi : ∫ t in Ioi (1 : ℝ), φ t = α * Real.exp α / (1 - α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hφ_Ioi, MeasureTheory.integral_const_mul,
      Real.integral_Ioi_rpow_mul_exp_neg_mul 1 h1α zero_le_one, mul_one,
      Real.upperIncompleteGamma_one_left h1α.le, Real.rpow_neg_one]
    have hexp : Real.exp 1 * Real.exp (-(1 - α)) = Real.exp α := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc α * Real.exp 1 * ((1 - α)⁻¹ * Real.exp (-(1 - α)))
        = α * (Real.exp 1 * Real.exp (-(1 - α))) / (1 - α) := by ring
      _ = α * Real.exp α / (1 - α) := by rw [hexp]
  rw [val_Ioc, val_Ioi]
  congr 1
  field_simp [h1α.ne']
  ring

/-- **Exponential Integrability of $\mathrm{BLO}$ Functions**: for every nondegenerate bounded
interval `I₀`, every `f ∈ BLO(I₀)` with `0 < bloSeminormOnReal f I₀`, every `0 < α < 1`, and every
bounded subinterval `I ⊆ I₀`, the normalized exponential oscillation
`x ↦ Real.exp (α * (f x - essInf f (volume.restrict I)) / bloSeminormOnReal f I₀)` is integrable on
`I` with set average at most `Real.exp α / (1 - α)`. -/
theorem integrableOn_and_setAverage_exp_blo_le {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {I : Set ℝ} (hsub : I ⊆ I₀)
    (hI : IsBoundedInterval I) :
    IntegrableOn
      (fun x ↦ Real.exp (α * (f x - essInf f (volume.restrict I)) / bloSeminormOnReal f I₀))
      I volume ∧
    (⨍ x in I, Real.exp (α * (f x - essInf f (volume.restrict I)) / bloSeminormOnReal f I₀)) ≤
      Real.exp α / (1 - α) := by
  let B : ℝ := bloSeminormOnReal f I₀
  let m : ℝ := essInf f (volume.restrict I)
  let μ : Measure ℝ := volume.restrict I
  let X : ℝ → ℝ := fun x ↦ max 0 ((f x - m) / B)
  have hfI : IntegrableOn f I volume := hf.integrableOn_subset hsub
  have hX_meas : AEMeasurable X μ :=
    aemeasurable_const.max ((hfI.aemeasurable.sub_const m).div_const B)
  have hX_nn : 0 ≤ᵐ[μ] X := ae_of_all _ fun _ ↦ le_max_left 0 _
  have hg_cont : Continuous (fun t : ℝ ↦ α * Real.exp (α * t)) := by fun_prop
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ hX_nn hX_meas
    (fun t _ ↦ hg_cont.intervalIntegrable 0 t)
    (ae_of_all _ fun _ ↦ mul_nonneg hα₀.le (Real.exp_nonneg _))
  have hprim : ∀ x : ℝ, ∫ t in (0 : ℝ)..X x, α * Real.exp (α * t) = Real.exp (α * X x) - 1 := by
    intro x
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (X x),
        HasDerivAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t := fun t _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 (X x))]
    simp
  simp_rw [hprim] at hlc
  have hlint_sub_le : ∫⁻ x, ENNReal.ofReal (Real.exp (α * X x) - 1) ∂μ ≤
      ENNReal.ofReal (volume.real I * (Real.exp α / (1 - α) - 1)) := by
    rw [hlc]
    calc ∫⁻ t in Ioi (0 : ℝ), μ {x : ℝ | t < X x} * ENNReal.ofReal (α * Real.exp (α * t))
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (volume.real I) *
            ENNReal.ofReal (min 1 (Real.exp (1 - t)) * (α * Real.exp (α * t))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have hmeas := restrict_meas_gt_max_zero_div_le hI₀ hf rfl hpos hsub hI ht
          calc μ {x : ℝ | t < X x} * ENNReal.ofReal (α * Real.exp (α * t))
              ≤ ENNReal.ofReal (volume.real I * min 1 (Real.exp (1 - t))) *
                  ENNReal.ofReal (α * Real.exp (α * t)) :=
                mul_le_mul_of_nonneg_right hmeas bot_le
            _ = ENNReal.ofReal (volume.real I) *
                  ENNReal.ofReal (min 1 (Real.exp (1 - t)) * (α * Real.exp (α * t))) := by
                rw [ENNReal.ofReal_mul hI.volumeReal_pos.le, mul_assoc,
                  ← ENNReal.ofReal_mul (le_min zero_le_one (Real.exp_nonneg _))]
      _ = ENNReal.ofReal (volume.real I) *
            ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (min 1 (Real.exp (1 - t)) * (α * Real.exp (α * t))) :=
          lintegral_const_mul _ (by measurability)
      _ = ENNReal.ofReal (volume.real I * (Real.exp α / (1 - α) - 1)) := by
          rw [lintegral_min_one_exp_mul_exp_eq hα₀ hα₁, ← ENNReal.ofReal_mul hI.volumeReal_pos.le]
  have hexp_split : ∀ x : ℝ, ENNReal.ofReal (Real.exp (α * X x)) =
      ENNReal.ofReal (Real.exp (α * X x) - 1) + 1 := fun x ↦ by
    have h1le : 1 ≤ Real.exp (α * X x) :=
      Real.one_le_exp (mul_nonneg hα₀.le (le_max_left 0 _))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h1le) zero_le_one,
      sub_add_cancel]
  have h1_lt : 1 ≤ Real.exp α / (1 - α) := by
    rw [le_div_iff₀ (sub_pos.mpr hα₁), one_mul]
    linarith [Real.add_one_le_exp α]
  have hlint_le : ∫⁻ x, ENNReal.ofReal (Real.exp (α * X x)) ∂μ ≤
      ENNReal.ofReal (volume.real I * (Real.exp α / (1 - α))) := by
    simp_rw [hexp_split]
    rw [lintegral_add_right _ measurable_const]
    have hconst : ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ = ENNReal.ofReal (volume.real I) := by
      simp [μ, measureReal_def, ENNReal.ofReal_toReal hI.volume_lt_top.ne]
    rw [hconst]
    calc (∫⁻ x, ENNReal.ofReal (Real.exp (α * X x) - 1) ∂μ) + ENNReal.ofReal (volume.real I)
        ≤ ENNReal.ofReal (volume.real I * (Real.exp α / (1 - α) - 1)) +
            ENNReal.ofReal (volume.real I) := add_le_add_left hlint_sub_le _
      _ = ENNReal.ofReal (volume.real I * (Real.exp α / (1 - α))) := by
          rw [← ENNReal.ofReal_add
            (mul_nonneg hI.volumeReal_pos.le (sub_nonneg.mpr h1_lt)) hI.volumeReal_pos.le]
          congr 1
          ring
  have hX_int : Integrable (fun x ↦ Real.exp (α * X x)) μ := by
    refine ⟨Real.continuous_exp.comp_aestronglyMeasurable
      (hX_meas.const_mul α).aestronglyMeasurable, ?_⟩
    have hfin : (∫⁻ x, ‖Real.exp (α * X x)‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (Real.exp (α * X x)) ∂μ :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hasFiniteIntegral_def, hfin]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hae_eq : (fun x ↦ Real.exp (α * X x)) =ᵐ[μ]
      fun x ↦ Real.exp (α * (f x - m) / B) := by
    refine (hf.ae_essInf_le hsub hI).mono fun x hx ↦ ?_
    dsimp [X]
    rw [max_eq_right (div_nonneg (sub_nonneg.mpr hx) hpos.le), mul_div_assoc]
  have hint_target : IntegrableOn (fun x ↦ Real.exp (α * (f x - m) / B)) I volume :=
    hX_int.congr hae_eq
  refine ⟨hint_target, ?_⟩
  have hint_val_le : ∫ x in I, Real.exp (α * (f x - m) / B) ≤
      volume.real I * (Real.exp α / (1 - α)) := by
    rw [← integral_congr_ae hae_eq,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        hX_int.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hI.volumeReal_pos.le (zero_le_one.trans h1_lt)))
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hI.volumeReal_pos]
  exact hint_val_le

/-- Exponential weight `w_{α, B, f}(x) = ENNReal.ofReal (Real.exp (α * f x / B))` associated with a
$\mathrm{BLO}$ function `f` at scale `B` and exponent `α`. -/
noncomputable def bloExpWeight (α B : ℝ) (f : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  fun x ↦ ENNReal.ofReal (Real.exp (α * f x / B))

/-- Definitional unfolding of `bloExpWeight`. -/
theorem bloExpWeight_def (α B : ℝ) (f : ℝ → ℝ) :
    bloExpWeight α B f = fun x ↦ ENNReal.ofReal (Real.exp (α * f x / B)) := rfl

@[simp, grind =]
theorem bloExpWeight_apply (α B : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bloExpWeight α B f x = ENNReal.ofReal (Real.exp (α * f x / B)) := rfl

private lemma essInf_exp_blo_eq {I₀ : Set ℝ} {f : ℝ → ℝ} (hf : MemBLOOn f I₀)
    (hpos : 0 < bloSeminormOnReal f I₀) {α : ℝ} (hα₀ : 0 < α) {I : Set ℝ} (hsub : I ⊆ I₀)
    (hI : IsBoundedInterval I) :
    essInf (fun x ↦ Real.exp (α * f x / bloSeminormOnReal f I₀)) (volume.restrict I) =
      Real.exp (α * essInf f (volume.restrict I) / bloSeminormOnReal f I₀) := by
  let B : ℝ := bloSeminormOnReal f I₀
  have hB_pos : 0 < B := hpos
  let m : ℝ := essInf f (volume.restrict I)
  let ν : Measure ℝ := volume.restrict I
  let u : ℝ → ℝ := fun x ↦ Real.exp (α * f x / B)
  have hν : ν ≠ 0 := restrict_ne_zero_of_isBoundedInterval hI
  have hu_bdd : ∃ c : ℝ, ∀ᵐ x ∂ν, c ≤ u x := ⟨0, ae_of_all _ fun _ ↦ Real.exp_nonneg _⟩
  have hlo : Real.exp (α * m / B) ≤ essInf u ν := by
    rw [le_essInf_iff_ae_le hν hu_bdd]
    refine (hf.ae_essInf_le hsub hI).mono fun x hx ↦ Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hα₀.le) hB_pos.le
  refine le_antisymm ?_ hlo
  have hess_pos : 0 < essInf u ν := (Real.exp_pos _).trans_le hlo
  have hlog_le_m : B / α * Real.log (essInf u ν) ≤ m := by
    rw [le_essInf_iff_ae_le hν (hf.bddBelow_ae_restrict hsub hI)]
    refine (ae_essInf_le_of_bddBelow hu_bdd).mono fun x hx ↦ ?_
    have hlog := Real.log_le_log hess_pos hx
    rw [Real.log_exp] at hlog
    calc B / α * Real.log (essInf u ν)
        ≤ B / α * (α * f x / B) :=
          mul_le_mul_of_nonneg_left hlog (div_nonneg hB_pos.le hα₀.le)
      _ = f x := by field_simp [hα₀.ne', hB_pos.ne']
  have hlog_le : Real.log (essInf u ν) ≤ α * m / B := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le_m (div_nonneg hα₀.le hB_pos.le)
    calc Real.log (essInf u ν)
        = α / B * (B / α * Real.log (essInf u ν)) := by field_simp [hα₀.ne', hB_pos.ne']
      _ ≤ α / B * m := h1
      _ = α * m / B := by ring
  rw [← Real.exp_log hess_pos]
  exact Real.exp_le_exp.mpr hlog_le

private lemma essInf_bloExpWeight_eq {I₀ : Set ℝ} {f : ℝ → ℝ} (hf : MemBLOOn f I₀)
    (hpos : 0 < bloSeminormOnReal f I₀) {α : ℝ} (hα₀ : 0 < α) {I : Set ℝ} (hsub : I ⊆ I₀)
    (hI : IsBoundedInterval I) :
    essInf (bloExpWeight α (bloSeminormOnReal f I₀) f) (volume.restrict I) =
      ENNReal.ofReal (Real.exp (α * essInf f (volume.restrict I) / bloSeminormOnReal f I₀)) := by
  let B : ℝ := bloSeminormOnReal f I₀
  let m : ℝ := essInf f (volume.restrict I)
  let ν : Measure ℝ := volume.restrict I
  let u : ℝ → ℝ := fun x ↦ Real.exp (α * f x / B)
  let w : ℝ → ℝ≥0∞ := bloExpWeight α B f
  have hν : ν ≠ 0 := restrict_ne_zero_of_isBoundedInterval hI
  have : NeZero ν := ⟨hν⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy⟩ := (ae_essInf_le (μ := ν) (f := w)).exists
    have htop : essInf w ν ≠ ∞ := (hy.trans_lt ENNReal.ofReal_lt_top).ne
    have htoReal_le : (essInf w ν).toReal ≤ essInf u ν := by
      rw [le_essInf_iff_ae_le hν ⟨0, ae_of_all _ fun _ ↦ Real.exp_nonneg _⟩]
      refine (ae_essInf_le (μ := ν) (f := w)).mono fun x hx ↦ ?_
      have hx' : ENNReal.ofReal (essInf w ν).toReal ≤ ENNReal.ofReal (u x) := by
        rwa [ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hx'
    rw [← ENNReal.ofReal_toReal htop, ← essInf_exp_blo_eq hf hpos hα₀ hsub hI]
    exact ENNReal.ofReal_le_ofReal htoReal_le
  · refine le_essInf_of_ae_le _ ?_
    refine (hf.ae_essInf_le hsub hI).mono fun x hx ↦ ?_
    rw [bloExpWeight_apply]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hα₀.le) hpos.le

private lemma exp_blo_eq_mul_sub (α B m y : ℝ) :
    Real.exp (α * y / B) = Real.exp (α * m / B) * Real.exp (α * (y - m) / B) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- For `f ∈ BLO(I₀)` with `0 < bloSeminormOnReal f I₀` on a bounded interval `I₀` and `0 < α < 1`,
`x ↦ Real.exp (α * f x / bloSeminormOnReal f I₀)` is integrable on `I₀`. -/
theorem integrableOn_exp_blo {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IntegrableOn (fun x ↦ Real.exp (α * f x / bloSeminormOnReal f I₀)) I₀ volume := by
  have hint := (integrableOn_and_setAverage_exp_blo_le hI₀ hf hpos hα₀ hα₁ Subset.rfl hI₀).1
  exact IntegrableOn.congr_fun
    (hint.const_mul (Real.exp (α * essInf f (volume.restrict I₀) / bloSeminormOnReal f I₀)))
    (fun x _ ↦ (exp_blo_eq_mul_sub α _ _ (f x)).symm) hI₀.measurableSet

/-- Real-valued localized $A_1$ subinterval ratio bound for `x ↦ Real.exp (α * f x / B)` when
`f ∈ BLO(I₀)`, `B = bloSeminormOnReal f I₀ > 0`, and `0 < α < 1`: on every bounded subinterval
`I ⊆ I₀`, the set average divided by the essential infimum is at most `Real.exp α / (1 - α)`. -/
theorem setAverage_div_essInf_exp_blo_le {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {I : Set ℝ} (hsub : I ⊆ I₀)
    (hI : IsBoundedInterval I) :
    (⨍ x in I, Real.exp (α * f x / bloSeminormOnReal f I₀)) /
      essInf (fun x ↦ Real.exp (α * f x / bloSeminormOnReal f I₀)) (volume.restrict I) ≤
      Real.exp α / (1 - α) := by
  let B : ℝ := bloSeminormOnReal f I₀
  let m : ℝ := essInf f (volume.restrict I)
  obtain ⟨_, havg_le⟩ := integrableOn_and_setAverage_exp_blo_le hI₀ hf hpos hα₀ hα₁ hsub hI
  rw [essInf_exp_blo_eq hf hpos hα₀ hsub hI]
  have havg_eq : (⨍ x in I, Real.exp (α * f x / B)) =
      Real.exp (α * m / B) * ⨍ x in I, Real.exp (α * (f x - m) / B) := by
    simp_rw [exp_blo_eq_mul_sub α B m (f _)]
    rw [setAverage_eq, setAverage_eq, MeasureTheory.integral_const_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [havg_eq, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  exact havg_le

/-- **Localized $A_1(I_0)$ Characteristic Bound for Exponentials of $\mathrm{BLO}$ Functions**: for
every bounded interval `I₀`, every `f ∈ BLO(I₀)` with `0 < bloSeminormOnReal f I₀`, and every
`0 < α < 1`,
`muckenhouptA1ConstOn (bloExpWeight α (bloSeminormOnReal f I₀) f) I₀ ≤
ENNReal.ofReal (Real.exp α / (1 - α))`. -/
theorem muckenhouptA1ConstOn_bloExpWeight_le {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    muckenhouptA1ConstOn (bloExpWeight α (bloSeminormOnReal f I₀) f) I₀ ≤
      ENNReal.ofReal (Real.exp α / (1 - α)) := by
  let B : ℝ := bloSeminormOnReal f I₀
  let u : ℝ → ℝ := fun x ↦ Real.exp (α * f x / B)
  have hu_int₀ : IntegrableOn u I₀ volume := integrableOn_exp_blo hI₀ hf hpos hα₀ hα₁
  rw [muckenhouptA1ConstOn_def]
  refine iSup₂_le fun I hsub ↦ iSup_le fun hI ↦ ?_
  have hu_int : IntegrableOn u I volume := hu_int₀.mono_set hsub
  have hlavg : (⨍⁻ x in I, bloExpWeight α B f x ∂volume) = ENNReal.ofReal (⨍ x in I, u x) := by
    rw [setLAverage_eq, setAverage_eq, smul_eq_mul]
    have hlint : (∫⁻ x in I, bloExpWeight α B f x ∂volume) = ENNReal.ofReal (∫ x in I, u x) :=
      (ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm
    have hvol : (volume I)⁻¹ = ENNReal.ofReal (volume.real I)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hI.volumeReal_pos, measureReal_def,
        ENNReal.ofReal_toReal hI.volume_lt_top.ne]
    rw [hlint, ENNReal.ofReal_mul (inv_nonneg.mpr hI.volumeReal_pos.le), ← hvol, div_eq_mul_inv,
      mul_comm]
  rw [hlavg, essInf_bloExpWeight_eq hf hpos hα₀ hsub hI, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← essInf_exp_blo_eq hf hpos hα₀ hsub hI]
  exact ENNReal.ofReal_le_ofReal (setAverage_div_essInf_exp_blo_le hI₀ hf hpos hα₀ hα₁ hsub hI)

/-- **Localized $A_1(I_0)$ Membership for Exponentials of $\mathrm{BLO}$ Functions**: for every
bounded interval `I₀`, every `f ∈ BLO(I₀)` with `0 < bloSeminormOnReal f I₀`, and every `0 < α < 1`,
`bloExpWeight α (bloSeminormOnReal f I₀) f` belongs to `MemMuckenhouptA1On · I₀`. -/
theorem memMuckenhouptA1On_bloExpWeight {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    MemMuckenhouptA1On (bloExpWeight α (bloSeminormOnReal f I₀) f) I₀ := by
  refine memMuckenhouptA1On_iff.mpr ⟨?_, ?_, ?_⟩
  · exact ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((hf.integrableOn.aemeasurable.const_mul α).div_const (bloSeminormOnReal f I₀)))
  · exact ae_of_all _ fun _ ↦ ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  · exact (muckenhouptA1ConstOn_bloExpWeight_le hI₀ hf hpos hα₀ hα₁).trans_lt ENNReal.ofReal_lt_top

/-- Optimality of the exponent threshold `α < 1`: for every `α ≥ 1`,
`x ↦ Real.exp (α * (-Real.log x))` is not Lebesgue integrable on `(0, 1)`, even though `-Real.log`
lies in the unit ball of `BLO(Ioo 0 1)`. -/
theorem not_integrableOn_exp_mul_neg_log_Ioo_zero_one {α : ℝ} (hα : 1 ≤ α) :
    ¬ IntegrableOn (fun x ↦ Real.exp (α * (-Real.log x))) (Ioo 0 1) volume := by
  have hcongr : IntegrableOn (fun x ↦ Real.exp (α * (-Real.log x))) (Ioo 0 1) volume ↔
      IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioo 0 1) volume :=
    integrableOn_congr_fun (fun x hx ↦ by
      rw [Real.rpow_def_of_pos hx.1]
      congr 1
      ring) measurableSet_Ioo
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  linarith

/-- For every `α ≥ 1`, the exponential weight `bloExpWeight α 1 (fun x ↦ -Real.log x)` has infinite
localized $A_1((0, 1))$ characteristic. -/
theorem muckenhouptA1ConstOn_bloExpWeight_neg_log_eq_top {α : ℝ} (hα : 1 ≤ α) :
    muckenhouptA1ConstOn (bloExpWeight α 1 (fun x ↦ -Real.log x)) (Ioo 0 1) = ∞ := by
  let w : ℝ → ℝ≥0∞ := bloExpWeight α 1 (fun x ↦ -Real.log x)
  have hI₀ : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
  have hlint_top : ∫⁻ x in Ioo (0 : ℝ) 1, w x ∂volume = ∞ := by
    by_contra hne
    have hmeas : Measurable (fun x : ℝ ↦ Real.exp (α * (-Real.log x))) := by measurability
    refine not_integrableOn_exp_mul_neg_log_Ioo_zero_one hα ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hcongr : (∫⁻ x in Ioo (0 : ℝ) 1, ‖Real.exp (α * (-Real.log x))‖ₑ ∂volume) =
        ∫⁻ x in Ioo (0 : ℝ) 1, w x ∂volume :=
      lintegral_congr fun x ↦ by
        dsimp [w]
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _), div_one]
    rw [hcongr]
    exact lt_top_iff_ne_top.mpr hne
  have hlavg_top : (⨍⁻ x in Ioo (0 : ℝ) 1, w x ∂volume) = ∞ := by
    rw [setLAverage_eq, hlint_top, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, div_one]
  have hν : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨restrict_ne_zero_of_isBoundedInterval hI₀⟩
  obtain ⟨y, hy⟩ := (ae_essInf_le (μ := volume.restrict (Ioo (0 : ℝ) 1)) (f := w)).exists
  have hinv_ne : (essInf w (volume.restrict (Ioo 0 1)))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (hy.trans_lt ENNReal.ofReal_lt_top).ne
  refine top_unique ?_
  rw [muckenhouptA1ConstOn_def]
  refine le_iSup₂_of_le (Ioo 0 1) Subset.rfl (le_iSup_of_le hI₀ ?_)
  rw [hlavg_top, ENNReal.top_mul hinv_ne]

/-- For every `α ≥ 1`, `bloExpWeight α 1 (fun x ↦ -Real.log x)` does not belong to
`MemMuckenhouptA1On · (Ioo 0 1)`. -/
theorem not_memMuckenhouptA1On_bloExpWeight_neg_log {α : ℝ} (hα : 1 ≤ α) :
    ¬ MemMuckenhouptA1On (bloExpWeight α 1 (fun x ↦ -Real.log x)) (Ioo 0 1) := by
  rw [memMuckenhouptA1On_iff, muckenhouptA1ConstOn_bloExpWeight_neg_log_eq_top hα]
  simp

/-- Uniform optimality of `0 < α < 1` on the unit sphere of `BLO(Ioo 0 1)`: for every `α ≥ 1`,
there exists `f ∈ BLO(Ioo 0 1)` with `bloSeminormOnReal f (Ioo 0 1) = 1` for which neither
exponential oscillation integrability nor localized $A_1((0, 1))$ membership holds. -/
theorem exists_unit_blo_not_integrableOn_and_not_memMuckenhouptA1On {α : ℝ} (hα : 1 ≤ α) :
    ∃ f : ℝ → ℝ, MemBLOOn f (Ioo 0 1) ∧ bloSeminormOnReal f (Ioo 0 1) = 1 ∧
      ¬ IntegrableOn
          (fun x ↦ Real.exp (α * (f x - essInf f (volume.restrict (Ioo 0 1))) /
            bloSeminormOnReal f (Ioo 0 1))) (Ioo 0 1) volume ∧
      ¬ MemMuckenhouptA1On (bloExpWeight α (bloSeminormOnReal f (Ioo 0 1)) f) (Ioo 0 1) := by
  refine ⟨fun x ↦ -Real.log x, memBLOOn_neg_log_Ioo_zero_one,
    bloSeminormOnReal_neg_log_Ioo_zero_one, ?_, ?_⟩
  · rw [essInf_neg_log_Ioo_zero_one, bloSeminormOnReal_neg_log_Ioo_zero_one]
    simpa only [sub_zero, div_one] using not_integrableOn_exp_mul_neg_log_Ioo_zero_one hα
  · rw [bloSeminormOnReal_neg_log_Ioo_zero_one]
    exact not_memMuckenhouptA1On_bloExpWeight_neg_log hα

end ExponentialIntegrabilityAndA1

/-! ### 2. Quantitative $L^p$ Moment Estimates and Stirling Asymptotic -/

section MomentEstimates

private lemma lintegral_min_one_exp_mul_rpow_eq {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (Real.exp (1 - t)) * t ^ (p - 1)) =
      ENNReal.ofReal (Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) := by
  let ψ : ℝ → ℝ := fun t ↦ min 1 (Real.exp (1 - t)) * t ^ (p - 1)
  have hψ_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ ψ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (le_min zero_le_one (Real.exp_nonneg _)) (Real.rpow_nonneg ht.le _)
  have hψ_Ioc : EqOn ψ (fun t ↦ t ^ (p - 1)) (Ioc 0 1) := fun t ht ↦ by
    have hmin : min 1 (Real.exp (1 - t)) = 1 :=
      min_eq_left (Real.one_le_exp (sub_nonneg.mpr ht.2))
    simp [ψ, hmin]
  have hψ_Ioi : EqOn ψ (fun t ↦ Real.exp 1 * (t ^ (p - 1) * Real.exp (-t))) (Ioi 1) :=
    fun t (ht : 1 < t) ↦ by
      have hmin : min 1 (Real.exp (1 - t)) = Real.exp (1 - t) :=
        min_eq_right (Real.exp_le_one_iff.mpr (by linarith))
      dsimp [ψ]
      rw [hmin, sub_eq_add_neg, Real.exp_add]
      ring
  have hp1 : -1 < p - 1 := by linarith
  have hint_Ioc : IntegrableOn ψ (Ioc 0 1) volume :=
    IntegrableOn.congr_fun
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hp1))
      hψ_Ioc.symm measurableSet_Ioc
  have hint_Ioi : IntegrableOn ψ (Ioi 1) volume :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi (s := p) zero_lt_one).const_mul (Real.exp 1))
      hψ_Ioi.symm measurableSet_Ioi
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hint : IntegrableOn ψ (Ioi 0) volume := by
    rw [← hunion]
    exact hint_Ioc.union hint_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint hψ_nn, ← hunion,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi]
  have val_Ioc : ∫ t in Ioc (0 : ℝ) 1, ψ t = 1 / p := by
    rw [setIntegral_congr_fun measurableSet_Ioc hψ_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hp1)]
    simp [Real.zero_rpow hp.ne']
  have val_Ioi : ∫ t in Ioi (1 : ℝ), ψ t = Real.exp 1 * Real.upperIncompleteGamma p 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hψ_Ioi, MeasureTheory.integral_const_mul,
      ← Real.upperIncompleteGamma_eq_integral zero_le_one]
  rw [val_Ioc, val_Ioi, ← ENNReal.ofReal_mul hp.le]
  congr 1
  have hrec := Real.upperIncompleteGamma_add_one hp zero_le_one
  rw [Real.one_rpow, one_mul] at hrec
  have hexp_inv : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc p * (1 / p + Real.exp 1 * Real.upperIncompleteGamma p 1)
      = Real.exp 1 * (p * Real.upperIncompleteGamma p 1) + 1 := by
        field_simp [hp.ne']
        ring
    _ = Real.exp 1 * (p * Real.upperIncompleteGamma p 1) + Real.exp 1 * Real.exp (-1) := by
        rw [hexp_inv]
    _ = Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1 := by
        rw [hrec, mul_add]

/-- **Quantitative $L^p$ Moment Estimate for $\mathrm{BLO}$ Functions**: for every bounded interval
`I₀`, every `f ∈ BLO(I₀)`, every `p > 0`, and every bounded subinterval `I ⊆ I₀`, the $p$-th power
oscillation `x ↦ (f x - essInf f (volume.restrict I)) ^ p` is integrable on `I` and satisfies
`(⨍ x in I, (f x - essInf f (volume.restrict I)) ^ p) ^ (1 / p) ≤
(Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) ^ (1 / p) * bloSeminormOnReal f I₀`. -/
theorem integrableOn_and_setAverage_rpow_blo_le {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) {p : ℝ} (hp : 0 < p)
    {I : Set ℝ} (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) :
    IntegrableOn (fun x ↦ (f x - essInf f (volume.restrict I)) ^ p) I volume ∧
      (⨍ x in I, (f x - essInf f (volume.restrict I)) ^ p) ^ (1 / p) ≤
        (Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) ^ (1 / p) *
          bloSeminormOnReal f I₀ := by
  let B : ℝ := bloSeminormOnReal f I₀
  let m : ℝ := essInf f (volume.restrict I)
  let μ : Measure ℝ := volume.restrict I
  rcases eq_or_lt_of_le (bloSeminormOnReal_nonneg f I₀) with hB0 | hpos
  · have hblo0 : bloSeminormOn f I₀ = 0 := by
      rw [← ofReal_bloSeminormOnReal hf, ← hB0, ENNReal.ofReal_zero]
    have hae0 : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[μ] fun x ↦ (f x - m) ^ p :=
      (ae_eq_essInf_of_bloSeminormOn_eq_zero hblo0 hsub hI).mono fun x hx ↦ by
        dsimp
        rw [hx, sub_self, Real.zero_rpow hp.ne']
    refine ⟨integrableOn_zero.congr hae0, ?_⟩
    rw [average_congr hae0.symm, ← hB0, mul_zero]
    have h0_avg : (⨍ _ : ℝ in I, (0 : ℝ)) = 0 := by simp
    rw [h0_avg, Real.zero_rpow (one_div_pos.mpr hp).ne']
  · let X : ℝ → ℝ := fun x ↦ max 0 ((f x - m) / B)
    have hfI : IntegrableOn f I volume := hf.integrableOn_subset hsub
    have hX_meas : AEMeasurable X μ :=
      aemeasurable_const.max ((hfI.aemeasurable.sub_const m).div_const B)
    have hX_nn : 0 ≤ᵐ[μ] X := ae_of_all _ fun _ ↦ le_max_left 0 _
    have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul μ hX_nn hX_meas hp
    have hlint_le : ∫⁻ x, ENNReal.ofReal (X x ^ p) ∂μ ≤
        ENNReal.ofReal (volume.real I * (Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1)) := by
      rw [hlc]
      calc ENNReal.ofReal p *
            ∫⁻ t in Ioi (0 : ℝ), μ {x : ℝ | t < X x} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ENNReal.ofReal p *
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (volume.real I) *
                ENNReal.ofReal (min 1 (Real.exp (1 - t)) * t ^ (p - 1)) := by
            refine mul_le_mul_right ?_ _
            refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
            have hmeas := restrict_meas_gt_max_zero_div_le hI₀ hf rfl hpos hsub hI ht
            calc μ {x : ℝ | t < X x} * ENNReal.ofReal (t ^ (p - 1))
                ≤ ENNReal.ofReal (volume.real I * min 1 (Real.exp (1 - t))) *
                    ENNReal.ofReal (t ^ (p - 1)) :=
                  mul_le_mul_of_nonneg_right hmeas bot_le
              _ = ENNReal.ofReal (volume.real I) *
                    ENNReal.ofReal (min 1 (Real.exp (1 - t)) * t ^ (p - 1)) := by
                  rw [ENNReal.ofReal_mul hI.volumeReal_pos.le, mul_assoc,
                    ← ENNReal.ofReal_mul (le_min zero_le_one (Real.exp_nonneg _))]
        _ = ENNReal.ofReal (volume.real I) *
              (ENNReal.ofReal p *
                ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (Real.exp (1 - t)) * t ^ (p - 1))) := by
            rw [lintegral_const_mul _ (by measurability), ← mul_assoc,
              mul_comm (ENNReal.ofReal p), mul_assoc]
        _ = ENNReal.ofReal (volume.real I *
              (Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1)) := by
            rw [lintegral_min_one_exp_mul_rpow_eq hp, ← ENNReal.ofReal_mul hI.volumeReal_pos.le]
    have hXp_int : Integrable (fun x ↦ X x ^ p) μ := by
      refine ⟨(hX_meas.pow_const p).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have hcongr : (∫⁻ x, ‖X x ^ p‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (X x ^ p) ∂μ :=
        lintegral_congr fun x ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_left 0 _) _)]
      rw [hcongr]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    have hae_eq : (fun x ↦ B ^ p * X x ^ p) =ᵐ[μ] fun x ↦ (f x - m) ^ p := by
      refine (hf.ae_essInf_le hsub hI).mono fun x hx ↦ ?_
      dsimp [X]
      rw [max_eq_right (div_nonneg (sub_nonneg.mpr hx) hpos.le), ← Real.mul_rpow hpos.le
        (div_nonneg (sub_nonneg.mpr hx) hpos.le), mul_div_cancel₀ _ hpos.ne']
    have hint_target : IntegrableOn (fun x ↦ (f x - m) ^ p) I volume :=
      (hXp_int.const_mul (B ^ p)).congr hae_eq
    refine ⟨hint_target, ?_⟩
    have hC_nn : 0 ≤ Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1 :=
      mul_nonneg (Real.exp_nonneg _) (Real.upperIncompleteGamma_nonneg _ _)
    have hX_avg_le : (⨍ x in I, X x ^ p) ≤ Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1 := by
      have hint_val_le : ∫ x in I, X x ^ p ≤
          volume.real I * (Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (le_max_left 0 _) _) hXp_int.aestronglyMeasurable]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg hI.volumeReal_pos.le hC_nn))
      rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hI.volumeReal_pos]
      exact hint_val_le
    have havg_le : (⨍ x in I, (f x - m) ^ p) ≤
        (Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) * B ^ p := by
      have havg_eq : (⨍ x in I, (f x - m) ^ p) = B ^ p * ⨍ x in I, X x ^ p := by
        rw [← average_congr hae_eq, setAverage_eq, setAverage_eq, MeasureTheory.integral_const_mul,
          smul_eq_mul, smul_eq_mul]
        ring
      rw [havg_eq, mul_comm _ (B ^ p)]
      exact mul_le_mul_of_nonneg_left hX_avg_le (Real.rpow_nonneg hpos.le _)
    have havg_nn : 0 ≤ ⨍ x in I, (f x - m) ^ p := by
      rw [setAverage_eq, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr hI.volumeReal_pos.le) (integral_nonneg_of_ae ?_)
      exact (hf.ae_essInf_le hsub hI).mono fun _ hx ↦ Real.rpow_nonneg (sub_nonneg.mpr hx) _
    calc (⨍ x in I, (f x - m) ^ p) ^ (1 / p)
        ≤ ((Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) * B ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow havg_nn havg_le (one_div_nonneg.mpr hp.le)
      _ = (Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) ^ (1 / p) * B := by
          rw [Real.mul_rpow hC_nn (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
            mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma abs_log_gamma_sub_stirling_le_two_div {u : ℝ} (hu : 0 < u) :
    |Real.log (Real.Gamma u) - ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2)| ≤
      2 / u := by
  have harg : |((u : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hu.le, abs_zero]
    linarith [Real.pi_pos]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (u : ℂ)) (δ := Real.pi / 2)
    Real.pi_div_two_pos (by linarith [Real.pi_pos]) harg (Complex.ofReal_ne_zero.mpr hu.ne')
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.Gamma_ofReal, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hu).le,
    Real.norm_of_nonneg hu.le] at hst
  simpa only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hst

private lemma tendsto_log_add_one_div_two_mul_atTop :
    Tendsto (fun p : ℝ ↦ Real.log (p + 1) / (2 * p)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun p : ℝ ↦ 2 / Real.sqrt p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero' ?_ ?_ hsq
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp1_pos : 0 < p + 1 := by linarith
    have hlog_le : Real.log (p + 1) ≤ 2 * Real.sqrt (p + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp1_pos)
      rw [Real.log_sqrt hp1_pos.le] at h1
      linarith
    have hsqrt_le : Real.sqrt (p + 1) ≤ 2 * Real.sqrt p := by
      rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc Real.log (p + 1) / (2 * p)
        ≤ (2 * Real.sqrt (p + 1)) / (2 * p) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ ≤ (2 * (2 * Real.sqrt p)) / (2 * p) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / Real.sqrt p := by
          have hsq_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp [hp_pos.ne', hsq_ne]
          rw [Real.sq_sqrt hp_pos.le]

/-- **Stirling Asymptotic for $\Gamma(p + 1)^{1 / p}$**: as `p → ∞`,
`Real.Gamma (p + 1) ^ (1 / p) ~[Filter.atTop] p / Real.exp 1`. -/
theorem isEquivalent_gamma_add_one_rpow_inv_atTop :
    (fun p : ℝ ↦ Real.Gamma (p + 1) ^ (1 / p)) ~[Filter.atTop]
      (fun p : ℝ ↦ p / Real.exp 1) := by
  refine isEquivalent_of_tendsto_one ?_
  let R : ℝ → ℝ := fun p ↦
    Real.log (Real.Gamma (p + 1)) -
      ((p + 1 / 2) * Real.log (p + 1) - (p + 1) + Real.log (2 * Real.pi) / 2)
  have hR_tendsto : Tendsto (fun p : ℝ ↦ R p / p) atTop (𝓝 0) := by
    have hbd : Tendsto (fun p : ℝ ↦ 2 / p ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp1_pos : 0 < p + 1 := by linarith
    have hR := abs_log_gamma_sub_stirling_le_two_div hp1_pos
    have hrew : (p + 1 - 1 / 2) * Real.log (p + 1) - (p + 1) + Real.log (2 * Real.pi) / 2 =
        (p + 1 / 2) * Real.log (p + 1) - (p + 1) + Real.log (2 * Real.pi) / 2 := by ring
    rw [hrew] at hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp_pos]
    calc |R p| / p
        ≤ (2 / (p + 1)) / p := div_le_div_of_nonneg_right hR hp_pos.le
      _ ≤ (2 / p) / p :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hp_pos (by linarith))
            hp_pos.le
      _ = 2 / p ^ 2 := by field_simp [hp_pos.ne']
  have hlog_one_add : Tendsto (fun p : ℝ ↦ Real.log (1 + 1 / p)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ ↦ 1 + 1 / p) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hconst_div : Tendsto (fun p : ℝ ↦ (Real.log (2 * Real.pi) / 2 - 1) / p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hexp_arg : Tendsto
      (fun p : ℝ ↦ Real.log (1 + 1 / p) + Real.log (p + 1) / (2 * p) +
        (Real.log (2 * Real.pi) / 2 - 1) / p + R p / p)
      atTop (𝓝 0) := by
    simpa using ((hlog_one_add.add tendsto_log_add_one_div_two_mul_atTop).add hconst_div).add
      hR_tendsto
  have hexp_lim : Tendsto
      (fun p : ℝ ↦ Real.exp (Real.log (1 + 1 / p) + Real.log (p + 1) / (2 * p) +
        (Real.log (2 * Real.pi) / 2 - 1) / p + R p / p))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hexp_arg
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1_pos : 0 < p + 1 := by linarith
  have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos hp1_pos
  have hlogG : Real.log (Real.Gamma (p + 1)) =
      (p + 1 / 2) * Real.log (p + 1) - (p + 1) + Real.log (2 * Real.pi) / 2 + R p := by
    dsimp [R]
    ring
  have h1p : 1 + 1 / p = (p + 1) / p := by field_simp [hp_pos.ne']
  have hlog_ratio : Real.log (1 + 1 / p) = Real.log (p + 1) - Real.log p := by
    rw [h1p, Real.log_div hp1_pos.ne' hp_pos.ne']
  dsimp [Pi.div_apply]
  rw [Real.rpow_def_of_pos hG_pos, ← Real.exp_log (div_pos hp_pos (Real.exp_pos 1)),
    Real.log_div hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, ← Real.exp_sub]
  congr 1
  rw [hlogG, hlog_ratio]
  field_simp [hp_pos.ne']
  ring

/-- **Stirling Asymptotic for the $\mathrm{BLO}$ Moment Constant**: as `p → ∞`,
`(Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) ^ (1 / p) ~[Filter.atTop] p / Real.exp 1`. -/
theorem isEquivalent_bloMomentConst_atTop :
    (fun p : ℝ ↦ (Real.exp 1 * Real.upperIncompleteGamma (p + 1) 1) ^ (1 / p)) ~[Filter.atTop]
      (fun p : ℝ ↦ p / Real.exp 1) := by
  refine IsEquivalent.trans ?_ isEquivalent_gamma_add_one_rpow_inv_atTop
  refine isEquivalent_of_tendsto_one ?_
  have hG_atTop : Tendsto (fun p : ℝ ↦ Real.Gamma (p + 1) ^ (1 / p)) atTop atTop :=
    isEquivalent_gamma_add_one_rpow_inv_atTop.symm.tendsto_atTop
      (tendsto_id.atTop_div_const (Real.exp_pos 1))
  have hexp_inv : Tendsto (fun p : ℝ ↦ Real.exp 1 ^ (1 / p)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (Real.exp_pos 1).ne').tendsto.comp h0
  have hhalf_rpow : Tendsto (fun p : ℝ ↦ (1 / 2 : ℝ) ^ (1 / p)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp h0
  have hQ_rpow : Tendsto
      (fun p : ℝ ↦ (Real.upperIncompleteGamma (p + 1) 1 / Real.Gamma (p + 1)) ^ (1 / p))
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhalf_rpow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ), hG_atTop.eventually_ge_atTop 2] with p hp hG2
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      have hp1_pos : 0 < p + 1 := by linarith
      have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos hp1_pos
      have hG_ge2 : 2 ≤ Real.Gamma (p + 1) := by
        have hpow : (2 : ℝ) ^ p ≤ (Real.Gamma (p + 1) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow zero_le_two hG2 hp_pos.le
        rw [← Real.rpow_mul hG_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
        have h2p : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ p :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hp
        rw [Real.rpow_one] at h2p
        exact h2p.trans hpow
      have hlow_le1 : TauCeti.lowerIncompleteGamma (p + 1) 1 ≤ 1 := by
        rw [TauCeti.lowerIncompleteGamma_eq_integral zero_le_one, add_sub_cancel_right]
        refine (intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ (1 : ℝ)) zero_le_one
          (by simpa [add_sub_cancel_right] using
            TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := p) (by linarith) 0 1)
          intervalIntegrable_const fun t ht ↦ ?_).trans_eq (by simp)
        have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
        exact (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg ht.1 _)).trans
          ((mul_one _).trans_le (Real.rpow_le_one ht.1 ht.2 hp_pos.le))
      have hratio_ge : 1 / 2 ≤ Real.upperIncompleteGamma (p + 1) 1 / Real.Gamma (p + 1) := by
        rw [Real.upperIncompleteGamma_eq_gamma_sub hp1_pos, sub_div, div_self hG_pos.ne']
        have hdiv_le : TauCeti.lowerIncompleteGamma (p + 1) 1 / Real.Gamma (p + 1) ≤ 1 / 2 := by
          rw [div_le_iff₀ hG_pos]
          linarith
        linarith
      exact Real.rpow_le_rpow (by positivity) hratio_ge (one_div_nonneg.mpr hp_pos.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      have hp1_pos : 0 < p + 1 := by linarith
      have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos hp1_pos
      exact Real.rpow_le_one
        (div_nonneg (Real.upperIncompleteGamma_nonneg _ _) hG_pos.le)
        ((div_le_one hG_pos).mpr (Real.upperIncompleteGamma_le_gamma hp1_pos 1))
        (one_div_nonneg.mpr hp.le)
  have hprod : Tendsto
      (fun p : ℝ ↦ Real.exp 1 ^ (1 / p) *
        (Real.upperIncompleteGamma (p + 1) 1 / Real.Gamma (p + 1)) ^ (1 / p))
      atTop (𝓝 1) := by
    simpa using hexp_inv.mul hQ_rpow
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have hp1_pos : 0 < p + 1 := by linarith
  have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos hp1_pos
  have hU_nn : 0 ≤ Real.upperIncompleteGamma (p + 1) 1 := Real.upperIncompleteGamma_nonneg _ _
  dsimp [Pi.div_apply]
  rw [Real.mul_rpow (Real.exp_nonneg 1) hU_nn, mul_div_assoc,
    Real.div_rpow hU_nn hG_pos.le]

private lemma integrableOn_and_integral_neg_log_rpow_Ioo_zero_one {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x ↦ (-Real.log x) ^ p) (Ioo 0 1) volume ∧
      ∫ x in Ioo (0 : ℝ) 1, (-Real.log x) ^ p = Real.Gamma (p + 1) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let g : ℝ → ℝ := fun x ↦ max 0 (-Real.log x)
  have hg_meas : Measurable g := by measurability
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (ae_of_all _ fun _ ↦ le_max_left 0 _) hg_meas.aemeasurable hp
  have hmeas_eq : ∀ t : ℝ, 0 < t →
      μ {x : ℝ | t < g x} * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t ^ (p - 1) * Real.exp (-t)) := fun t ht ↦ by
    have hset : {x : ℝ | t < g x} ∩ Ioo (0 : ℝ) 1 = Ioo 0 (Real.exp (-t)) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, g, lt_max_iff, not_lt_of_gt ht, false_or]
      refine ⟨fun ⟨hlt, hx0, _⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hxe⟩ ↦ ⟨?_, hx0, ?_⟩⟩
      · exact (Real.log_lt_iff_lt_exp hx0).mp (by linarith)
      · have hlog := (Real.log_lt_iff_lt_exp hx0).mpr hxe
        linarith
      · exact hxe.trans (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
    rw [Measure.restrict_apply' measurableSet_Ioo, hset, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  have hint_gamma : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-t)) (Ioi 0) volume :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hp le_rfl
  have hnn_gamma : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t ^ (p - 1) * Real.exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
  have hlint_eq : ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ = ENNReal.ofReal (Real.Gamma (p + 1)) := by
    rw [hlc, setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hmeas_eq t ht),
      ← ofReal_integral_eq_lintegral_ofReal hint_gamma hnn_gamma,
      ← Real.upperIncompleteGamma_eq_integral le_rfl, Real.upperIncompleteGamma_zero_right hp,
      ← ENNReal.ofReal_mul hp.le, ← Real.Gamma_add_one hp.ne']
  have hg_int : Integrable (fun x ↦ g x ^ p) μ := by
    refine ⟨(hg_meas.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hcongr : (∫⁻ x, ‖g x ^ p‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_left 0 _) _)]
    rw [hcongr, hlint_eq]
    exact ENNReal.ofReal_lt_top
  have hae : (fun x ↦ g x ^ p) =ᵐ[μ] fun x ↦ (-Real.log x) ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp [g]
    rw [max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))]
  refine ⟨hg_int.congr hae, ?_⟩
  rw [← integral_congr_ae hae,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (le_max_left 0 _) _) hg_int.aestronglyMeasurable,
    hlint_eq, ENNReal.toReal_ofReal (Real.Gamma_pos_of_pos (by linarith)).le]

/-- Exact $L^p$ moment of `-Real.log` on `(0, 1)` for every `p > 0`:
`(∫ x in Ioo (0 : ℝ) 1, (-Real.log x) ^ p) ^ (1 / p) = Real.Gamma (p + 1) ^ (1 / p)`. -/
theorem integral_neg_log_rpow_Ioo_zero_one {p : ℝ} (hp : 0 < p) :
    (∫ x in Ioo (0 : ℝ) 1, (-Real.log x) ^ p) ^ (1 / p) = Real.Gamma (p + 1) ^ (1 / p) := by
  rw [(integrableOn_and_integral_neg_log_rpow_Ioo_zero_one hp).2]

/-- **Optimality of the Asymptotic Moment Coefficient `1 / e`**: if a moment profile `C : ℝ → ℝ`
satisfies `(⨍_{Ioo 0 1} (f - essInf f)^p)^(1 / p) ≤ C p * bloSeminormOnReal f (Ioo 0 1)` for all
`f ∈ BLO(Ioo 0 1)` and `p > 0` with `C ~[Filter.atTop] (fun p ↦ κ * p)`, then
`Real.exp (-1) ≤ κ`. -/
theorem inv_exp_one_le_of_blo_moment_asymptotic {C : ℝ → ℝ} {κ : ℝ}
    (hbound : ∀ ⦃f : ℝ → ℝ⦄, MemBLOOn f (Ioo 0 1) → ∀ ⦃p : ℝ⦄, 0 < p →
      (⨍ x in Ioo (0 : ℝ) 1,
        (f x - essInf f (volume.restrict (Ioo 0 1))) ^ p) ^ (1 / p) ≤
        C p * bloSeminormOnReal f (Ioo 0 1))
    (hasymp : C ~[Filter.atTop] (fun p : ℝ ↦ κ * p)) :
    Real.exp (-1) ≤ κ := by
  have hC_div : Tendsto (fun p : ℝ ↦ C p / p) atTop (𝓝 κ) := by
    have ho_id : (C - fun p : ℝ ↦ κ * p) =o[atTop] (fun p : ℝ ↦ p) :=
      hasymp.isLittleO.trans_isBigO ((isBigO_refl (fun p : ℝ ↦ p) atTop).const_mul_left κ)
    have hsub := ho_id.tendsto_div_nhds_zero
    have hadd : Tendsto (fun p : ℝ ↦ (C p - κ * p) / p + κ) atTop (𝓝 (0 + κ)) :=
      hsub.add tendsto_const_nhds
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    field_simp [hp.ne']
    ring
  have hG_div : Tendsto (fun p : ℝ ↦ Real.Gamma (p + 1) ^ (1 / p) / p) atTop
      (𝓝 (Real.exp (-1))) := by
    have h1 := (isEquivalent_iff_tendsto_one
      (eventually_gt_atTop (0 : ℝ) |>.mono fun p hp ↦ (div_pos hp (Real.exp_pos 1)).ne')).mp
      isEquivalent_gamma_add_one_rpow_inv_atTop
    have hmul : Tendsto
        (fun p : ℝ ↦ (Real.Gamma (p + 1) ^ (1 / p) / (p / Real.exp 1)) * Real.exp (-1))
        atTop (𝓝 (1 * Real.exp (-1))) := h1.mul tendsto_const_nhds
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    rw [Real.exp_neg]
    field_simp [hp.ne', (Real.exp_pos 1).ne']
  refine le_of_tendsto_of_tendsto hG_div hC_div ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have hspec := hbound memBLOOn_neg_log_Ioo_zero_one hp
  rw [essInf_neg_log_Ioo_zero_one, bloSeminormOnReal_neg_log_Ioo_zero_one, mul_one,
    setAverage_eq, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, inv_one,
    one_smul] at hspec
  simp only [sub_zero] at hspec
  rw [integral_neg_log_rpow_Ioo_zero_one hp] at hspec
  exact div_le_div_of_nonneg_right hspec hp.le

end MomentEstimates

/-! ### 3. Outputs of Global $\mathrm{BMO}$-to-$\mathrm{BLO}$ Estimates -/

section GlobalBMOToBLO

/-- Real-valued global $\mathrm{BMO}$ seminorm `(TauCeti.bmoSeminorm h volume).toReal` of
`h : ℝ → ℝ` with respect to Lebesgue measure on `ℝ`. -/
noncomputable def bmoSeminormReal (h : ℝ → ℝ) : ℝ :=
  (TauCeti.bmoSeminorm h volume).toReal

/-- Definitional unfolding of `bmoSeminormReal`. -/
theorem bmoSeminormReal_def (h : ℝ → ℝ) :
    bmoSeminormReal h = (TauCeti.bmoSeminorm h volume).toReal := rfl

/-- Nonnegativity of `bmoSeminormReal`. -/
theorem bmoSeminormReal_nonneg (h : ℝ → ℝ) : 0 ≤ bmoSeminormReal h :=
  ENNReal.toReal_nonneg

/-- For `h ∈ BMO(ℝ)`, `ENNReal.ofReal (bmoSeminormReal h) = TauCeti.bmoSeminorm h volume`. -/
theorem ofReal_bmoSeminormReal {h : ℝ → ℝ} (hh : TauCeti.MemBMO h volume) :
    ENNReal.ofReal (bmoSeminormReal h) = TauCeti.bmoSeminorm h volume :=
  ENNReal.ofReal_toReal hh.bmoSeminorm_ne_top

/-- Monotonicity of `bloOneSidedBound` in the seminorm scale `B` for `0 < t`. -/
theorem bloOneSidedBound_mono_left {B₁ B₂ t : ℝ} (hB : B₁ ≤ B₂) (ht : 0 < t) :
    bloOneSidedBound B₁ t ≤ bloOneSidedBound B₂ t := by
  rcases le_or_gt B₁ 0 with hB₁ | hB₁
  · rw [bloOneSidedBound_of_nonpos hB₁]
    rcases le_or_gt B₂ 0 with hB₂ | hB₂
    · rw [bloOneSidedBound_of_nonpos hB₂]
    · rw [bloOneSidedBound_of_pos hB₂]
      exact le_min zero_le_one (Real.exp_nonneg _)
  · have hB₂ : 0 < B₂ := hB₁.trans_le hB
    rw [bloOneSidedBound_of_pos hB₁, bloOneSidedBound_of_pos hB₂]
    refine min_le_min_left 1 (Real.exp_le_exp.mpr ?_)
    exact sub_le_sub_left (div_le_div_of_nonneg_left ht.le hB₁ hB) 1

/-- **Global $\mathrm{BMO}$-to-$\mathrm{BLO}$ Tail Transfer (`ℝ≥0∞` Seminorm Form)**: if
`h ∈ BMO(ℝ)`, `T h ∈ BLO(ℝ)`, and
`bloSeminorm (T h) ≤ ENNReal.ofReal C_T * TauCeti.bmoSeminorm h volume` with `0 ≤ C_T`, then for
every bounded interval `I ⊆ ℝ` and every `t > 0`,
`volume.real {x ∈ I | t < T h x - essInf (T h) (volume.restrict I)} / volume.real I ≤
bloOneSidedBound (C_T * bmoSeminormReal h) t`. -/
theorem global_bmo_to_blo_tail_le_of_bloSeminorm_le {T : (ℝ → ℝ) → (ℝ → ℝ)} {C_T : ℝ}
    (hC : 0 ≤ C_T) {h : ℝ → ℝ} (hh : TauCeti.MemBMO h volume) (hTh : MemBLO (T h))
    (hbound : bloSeminorm (T h) ≤ ENNReal.ofReal C_T * TauCeti.bmoSeminorm h volume)
    {I : Set ℝ} (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < T h x - essInf (T h) (volume.restrict I)} / volume.real I ≤
      bloOneSidedBound (C_T * bmoSeminormReal h) t := by
  have hloc_le : bloSeminormOnReal (T h) I ≤ C_T * bmoSeminormReal h := by
    have henn : bloSeminormOn (T h) I ≤ ENNReal.ofReal C_T * TauCeti.bmoSeminorm h volume :=
      (bloSeminormOn_le_bloSeminorm (T h) I).trans hbound
    have hfin : ENNReal.ofReal C_T * TauCeti.bmoSeminorm h volume ≠ ∞ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.bmoSeminorm_lt_top).ne
    rw [bloSeminormOnReal_def, bmoSeminormReal_def]
    exact (ENNReal.toReal_mono hfin henn).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])
  exact (one_sided_john_nirenberg_blo hI (hTh.memBLOOn hI) Subset.rfl hI ht).trans
    (bloOneSidedBound_mono_left hloc_le ht)

/-- **Global $\mathrm{BMO}$-to-$\mathrm{BLO}$ Tail Transfer (Linear Scale)**: if `h ∈ BMO(ℝ)`,
`T h ∈ BLO(ℝ)`, and `bloSeminormReal (T h) ≤ C_T * bmoSeminormReal h` with `0 ≤ C_T`, then for
every bounded interval `I ⊆ ℝ` and every `t > 0`,
`volume.real {x ∈ I | t < T h x - essInf (T h) (volume.restrict I)} / volume.real I ≤
bloOneSidedBound (C_T * bmoSeminormReal h) t`. -/
theorem global_bmo_to_blo_tail_le {T : (ℝ → ℝ) → (ℝ → ℝ)} {C_T : ℝ} (hC : 0 ≤ C_T)
    {h : ℝ → ℝ} (hh : TauCeti.MemBMO h volume) (hTh : MemBLO (T h))
    (hbound : bloSeminormReal (T h) ≤ C_T * bmoSeminormReal h)
    {I : Set ℝ} (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < T h x - essInf (T h) (volume.restrict I)} / volume.real I ≤
      bloOneSidedBound (C_T * bmoSeminormReal h) t := by
  refine global_bmo_to_blo_tail_le_of_bloSeminorm_le hC hh hTh ?_ hI ht
  rw [← ofReal_bloSeminormReal hTh, ← ofReal_bmoSeminormReal hh, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hbound

/-- **Global $\mathrm{BMO}$-to-$\mathrm{BLO}$ Tail Transfer (`ℝ≥0∞` Quadratic Scale)**: if
`h ∈ BMO(ℝ)`, `S h ∈ BLO(ℝ)`, and
`bloSeminorm (S h) ≤ ENNReal.ofReal C * TauCeti.bmoSeminorm h volume ^ 2` with `0 ≤ C`, then for
every bounded interval `I ⊆ ℝ` and every `t > 0`,
`volume.real {x ∈ I | t < S h x - essInf (S h) (volume.restrict I)} / volume.real I ≤
bloOneSidedBound (C * bmoSeminormReal h ^ 2) t`. -/
theorem global_bmo_sq_to_blo_tail_le_of_bloSeminorm_le {S : (ℝ → ℝ) → (ℝ → ℝ)} {C : ℝ}
    (hC : 0 ≤ C) {h : ℝ → ℝ} (hh : TauCeti.MemBMO h volume) (hSh : MemBLO (S h))
    (hbound : bloSeminorm (S h) ≤ ENNReal.ofReal C * TauCeti.bmoSeminorm h volume ^ 2)
    {I : Set ℝ} (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < S h x - essInf (S h) (volume.restrict I)} / volume.real I ≤
      bloOneSidedBound (C * bmoSeminormReal h ^ 2) t := by
  have hloc_le : bloSeminormOnReal (S h) I ≤ C * bmoSeminormReal h ^ 2 := by
    have henn : bloSeminormOn (S h) I ≤ ENNReal.ofReal C * TauCeti.bmoSeminorm h volume ^ 2 :=
      (bloSeminormOn_le_bloSeminorm (S h) I).trans hbound
    have hsq_lt : TauCeti.bmoSeminorm h volume ^ 2 < ∞ := by
      rw [sq]
      exact ENNReal.mul_lt_top hh.bmoSeminorm_lt_top hh.bmoSeminorm_lt_top
    have hfin : ENNReal.ofReal C * TauCeti.bmoSeminorm h volume ^ 2 ≠ ∞ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsq_lt).ne
    rw [bloSeminormOnReal_def, bmoSeminormReal_def]
    exact (ENNReal.toReal_mono hfin henn).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC])
  exact (one_sided_john_nirenberg_blo hI (hSh.memBLOOn hI) Subset.rfl hI ht).trans
    (bloOneSidedBound_mono_left hloc_le ht)

/-- **Global $\mathrm{BMO}$-to-$\mathrm{BLO}$ Tail Transfer (Quadratic Scale)**: if `h ∈ BMO(ℝ)`,
`S h ∈ BLO(ℝ)`, and `bloSeminormReal (S h) ≤ C * bmoSeminormReal h ^ 2` with `0 ≤ C`, then for
every bounded interval `I ⊆ ℝ` and every `t > 0`,
`volume.real {x ∈ I | t < S h x - essInf (S h) (volume.restrict I)} / volume.real I ≤
bloOneSidedBound (C * bmoSeminormReal h ^ 2) t`. -/
theorem global_bmo_sq_to_blo_tail_le {S : (ℝ → ℝ) → (ℝ → ℝ)} {C : ℝ} (hC : 0 ≤ C)
    {h : ℝ → ℝ} (hh : TauCeti.MemBMO h volume) (hSh : MemBLO (S h))
    (hbound : bloSeminormReal (S h) ≤ C * bmoSeminormReal h ^ 2)
    {I : Set ℝ} (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < S h x - essInf (S h) (volume.restrict I)} / volume.real I ≤
      bloOneSidedBound (C * bmoSeminormReal h ^ 2) t := by
  refine global_bmo_sq_to_blo_tail_le_of_bloSeminorm_le hC hh hSh ?_ hI ht
  rw [← ofReal_bloSeminormReal hSh, ← ofReal_bmoSeminormReal hh,
    ← ENNReal.ofReal_pow (bmoSeminormReal_nonneg h), ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Concrete nondegenerate global witness on `ℝ`: the unbounded function
`h x = max 0 (-Real.log |x|)` belongs to both `BLO(ℝ)` and `BMO(ℝ)`, satisfies
`1 / 4 ≤ bmoSeminormReal h` and `bloSeminormReal h ≤ 8 * bmoSeminormReal h`, and obeys the
global-to-local one-sided exponential tail bound on every bounded interval `I ⊆ ℝ`. -/
theorem max_zero_neg_log_abs_global_bmo_blo_witness :
    let h : ℝ → ℝ := fun x ↦ max 0 (-Real.log |x|)
    (∀ M : ℝ, ∃ x : ℝ, M < h x) ∧
      MemBLO h ∧
      TauCeti.MemBMO h volume ∧
      1 / 4 ≤ bmoSeminormReal h ∧
      bloSeminormReal h ≤ 8 * bmoSeminormReal h ∧
      ∀ ⦃I : Set ℝ⦄, IsBoundedInterval I → ∀ ⦃t : ℝ⦄, 0 < t →
        volume.real {x ∈ I | t < h x - essInf h (volume.restrict I)} / volume.real I ≤
          bloOneSidedBound (8 * bmoSeminormReal h) t := by
  intro h
  have hblo : MemBLO h := memBLO_max_zero_neg_log_abs
  have hbmo : TauCeti.MemBMO h volume := hblo.memBMO
  have hunbdd : ∀ M : ℝ, ∃ x : ℝ, M < h x := fun M ↦ by
    refine ⟨Real.exp (-(max M 0 + 1)), ?_⟩
    have hexp_pos : 0 < Real.exp (-(max M 0 + 1)) := Real.exp_pos _
    dsimp [h]
    rw [abs_of_pos hexp_pos, Real.log_exp, neg_neg]
    exact (lt_of_le_of_lt (le_max_left M 0) (by linarith)).trans_le (le_max_right 0 _)
  have hbmo_ge : 1 / 4 ≤ bmoSeminormReal h := by
    have hball_eq : ball (1 : ℝ) 1 = Ioo 0 2 := by
      rw [Real.ball_eq_Ioo]
      norm_num
    have hint_02 : IntegrableOn h (Ioo 0 2) volume :=
      (hblo.1.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_01 : ∫ x in Ioo (0 : ℝ) 1, h x = 1 := by
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, h x = ∫ x in Ioo (0 : ℝ) 1, (-Real.log x) ^ (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          dsimp [h]
          rw [abs_of_pos hx.1, max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)),
            Real.rpow_one]
      rw [hcongr, (integrableOn_and_integral_neg_log_rpow_Ioo_zero_one zero_lt_one).2,
        Real.Gamma_add_one one_ne_zero, one_mul, Real.Gamma_one]
    have hint_12 : ∫ x in Ioo (1 : ℝ) 2, h x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        dsimp [h]
        rw [abs_of_pos (zero_lt_one.trans hx.1),
          max_eq_left (neg_nonpos.mpr (Real.log_nonneg hx.1.le))]
    have hint_val : ∫ x in Ioo (0 : ℝ) 2, h x = 1 := by
      have hunion : Ioc (0 : ℝ) 1 ∪ Ioc 1 2 = Ioc 0 2 :=
        Ioc_union_Ioc_eq_Ioc zero_le_one one_le_two
      have hint_Ioc : IntegrableOn h (Ioc 0 2) volume :=
        (hblo.1.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [← integral_Ioc_eq_integral_Ioo, ← hunion,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_Ioc.mono_set (Ioc_subset_Ioc_right one_le_two))
          (hint_Ioc.mono_set (Ioc_subset_Ioc_left zero_le_one)),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hint_01, hint_12, add_zero]
    have havg_ball : (⨍ y in ball (1 : ℝ) 1, h y) = 1 / 2 := by
      rw [hball_eq, setAverage_eq, Real.volume_real_Ioo, smul_eq_mul, hint_val]
      norm_num
    have hdiff_int : IntegrableOn (fun x ↦ h x - ⨍ y in ball (1 : ℝ) 1, h y) (ball 1 1) volume :=
      (hball_eq ▸ hint_02).sub (integrableOn_const measure_ball_lt_top.ne)
    have hnorm_int_ge : 1 / 2 ≤ ∫ x in ball (1 : ℝ) 1, ‖h x - ⨍ y in ball (1 : ℝ) 1, h y‖ := by
      have hsub : Ioo (1 : ℝ) 2 ⊆ ball 1 1 := by
        rw [hball_eq]
        exact Ioo_subset_Ioo zero_le_one le_rfl
      have hmono := setIntegral_mono_set hdiff_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        (ae_of_all _ hsub)
      have hval_12 : ∫ x in Ioo (1 : ℝ) 2, ‖h x - ⨍ y in ball (1 : ℝ) 1, h y‖ = 1 / 2 := by
        have hcongr : EqOn (fun x ↦ ‖h x - ⨍ y in ball (1 : ℝ) 1, h y‖) (fun _ ↦ (1 / 2 : ℝ))
            (Ioo 1 2) := fun x hx ↦ by
          rw [havg_ball]
          dsimp [h]
          rw [abs_of_pos (zero_lt_one.trans hx.1),
            max_eq_left (neg_nonpos.mpr (Real.log_nonneg hx.1.le))]
          norm_num
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
          Real.volume_real_Ioo, smul_eq_mul]
        norm_num
      linarith
    have havg_norm_ge : 1 / 4 ≤ ⨍ x in ball (1 : ℝ) 1, ‖h x - ⨍ y in ball (1 : ℝ) 1, h y‖ := by
      have hvol_ball : volume.real (ball (1 : ℝ) 1) = 2 := by
        rw [hball_eq, Real.volume_real_Ioo]
        norm_num
      rw [setAverage_eq, hvol_ball, smul_eq_mul]
      linarith
    have henn : ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (bmoSeminormReal h) := by
      calc ENNReal.ofReal (1 / 4)
          ≤ ENNReal.ofReal (⨍ x in ball (1 : ℝ) 1, ‖h x - ⨍ y in ball (1 : ℝ) 1, h y‖) :=
            ENNReal.ofReal_le_ofReal havg_norm_ge
        _ = ⨍⁻ x in ball (1 : ℝ) 1, ‖h x - ⨍ y in ball (1 : ℝ) 1, h y‖ₑ :=
            (TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hdiff_int).symm
        _ ≤ TauCeti.bmoSeminorm h volume :=
            TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm h volume 1 1
        _ = ENNReal.ofReal (bmoSeminormReal h) := (ofReal_bmoSeminormReal hbmo).symm
    exact (ENNReal.ofReal_le_ofReal_iff (bmoSeminormReal_nonneg h)).mp henn
  have hblo_le_two : bloSeminormReal h ≤ 2 := by
    rw [bloSeminormReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofNat_ne_top
      bloSeminorm_max_zero_neg_log_abs_le_two).trans_eq (by norm_num)
  have hbound : bloSeminormReal h ≤ 8 * bmoSeminormReal h := by linarith
  refine ⟨hunbdd, hblo, hbmo, hbmo_ge, hbound, fun I hI t ht ↦ ?_⟩
  exact global_bmo_to_blo_tail_le (T := id) (by norm_num) hbmo hblo hbound hI ht

end GlobalBMOToBLO

end Papers.arxiv_2608_10892
