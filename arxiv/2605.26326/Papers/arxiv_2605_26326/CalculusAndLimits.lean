module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehad Alzabut, "Dynamic-memory fractional
   calculus via generator-based memory construction: operational theory, semigroup structure,
   and applications", arXiv:2605.26326v1, https://arxiv.org/abs/2605.26326v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2605_26326.Defs

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynamic-Memory Fractional Calculus: Limits, Operational Rules, and Polynomials

Formalizes the analytical limit theorems, monotonicity preservation, fundamental calculus rules,
and power/polynomial formulas for dynamic-memory fractional integrals ($\mathcal{DMFI}$) and
derivatives ($\mathcal{RL\;DMFD}$, $\mathcal{C\;DMFD}$) under standard Lean axioms.

## Main declarations

- `IsRightApproxIdentityOn`, `tendsto_dmfi_of_isRightApproxIdentityOn`,
  `tendsto_caputoDmfd_at_one`, `tendsto_dmfi_at_zero`: one-sided approximate identity limits as
  $\alpha \to 1^-$ and $\alpha \to 0^+$.
- `caputoDmfd_nonneg_of_monotoneOn`, `caputoDmfd_nonpos_of_antitoneOn`: preservation of
  monotonicity under nonnegative memory kernels.
- `rlDmfd_dmfi_eq`, `dmfi_caputoDmfd_eq`, `eq_add_dmfi_caputoDmfd`: left- and right-inverse
  relations and dynamic-memory Taylor-type formula via Fubini and the Fundamental Theorem of
  Calculus.
- `DmfiIntegrable`, `dmfi_add`, `dmfiLinearMap`, `norm_dmfi_le`: linearity and $L^\infty$
  boundedness of $\mathcal{DMFI}$.
- `caputoDmfd_add`, `caputoDmfd_linear_comb`, `caputoDmfd_const`, `caputoDmfd_mul`,
  `exists_caputoDmfd_mul_ne`, `caputoDmfd_comp`, `integral_mul_caputoDmfd_eq`,
  `exists_caputoDmfdLeft_eq_deriv_mul_dmfiLeft_one`: linearity, vanishing on constants, nonlocal
  product rule (with failure of classical Leibniz rule), nonlocal chain rule, integration by
  parts with right-sided $\mathcal{DMFI}$, and dynamic-memory mean value formula.
- `caputoDmfdLeft_sub_rpow`, `caputoDmfd_rpow`, `caputoDmfdLeft_sum_pow`: explicit formulas on
  power functions $(t - a)^b$ and polynomials $\sum_{k=0}^n c_k (t - a)^k$, together with
  specializations to the classical Riemann–Liouville kernel.

## Source correspondence

`dynamic_memory_fractional_derivative.tex`:
- Section 3.2 (Lines 1252–1465): `IsRightApproxIdentityOn`,
  `tendsto_dmfi_of_isRightApproxIdentityOn`, `tendsto_caputoDmfd_at_one`, `tendsto_dmfi_at_zero`,
  `caputoDmfd_nonneg_of_monotoneOn`, `caputoDmfd_nonpos_of_antitoneOn`.
- Section 3.4 (Lines 1721–2131): `rlDmfd_dmfi_eq`, `dmfi_caputoDmfd_eq`, `dmfi_add`,
  `dmfiLinearMap`, `norm_dmfi_le`, `caputoDmfd_add`, `caputoDmfd_linear_comb`, `caputoDmfd_const`,
  `caputoDmfd_mul`, `exists_caputoDmfd_mul_ne`, `caputoDmfd_comp`, `integral_mul_caputoDmfd_eq`,
  `eq_add_dmfi_caputoDmfd`, `exists_caputoDmfdLeft_eq_deriv_mul_dmfiLeft_one`.
- Section 3.5 (Lines 2142–2353): `caputoDmfdLeft_sub_rpow`, `caputoDmfd_rpow`,
  `caputoDmfdLeft_sum_pow`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2605_26326

noncomputable section

/-! ### Shared Fubini and Regularity Helpers -/

section Helpers

private lemma integrableOn_comp_sub_left_Ioo {f : ℝ → ℝ} {t T : ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntegrableOn (fun s ↦ f (t - s)) (Ioo 0 t) := by
  have hi : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0).mpr (hf.mono_set (Ioo_subset_Ioo_right htT))
  have hi' : IntervalIntegrable (fun s ↦ f (t - s)) volume 0 t := by
    simpa [sub_self, sub_zero] using (hi.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0).mp hi'

private lemma integral_comp_sub_left_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {t : ℝ} (ht0 : 0 ≤ t) :
    (∫ s in Ioo 0 t, f (t - s)) = ∫ z in Ioo 0 t, f z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht0, ← intervalIntegral.integral_of_le ht0,
    intervalIntegral.integral_comp_sub_left f t, sub_self, sub_zero]

private lemma integrableOn_smul_continuousOn_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ} {g : ℝ → E} {a b : ℝ} (_hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b)) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ f s • g s) (Ioo a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas : AEStronglyMeasurable (fun s ↦ f s • g s) (volume.restrict (Ioo a b)) :=
    hf.aestronglyMeasurable.smul ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo)
  refine (hf.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_smul (f s) (g s), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC s (Ioo_subset_Icc_self hs)) (abs_nonneg (f s))

private lemma integrableOn_mul_continuousOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b)) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ f s * g s) (Ioo a b) := by
  simpa [smul_eq_mul] using integrableOn_smul_continuousOn_Ioo hab hf hg

private lemma derivWithin_Icc_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} {x : ℝ → E} (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b)) :
    ContinuousOn (derivWithin x (Icc a b)) (Icc a b) ∧
      (∀ s ∈ Ioo a b, derivWithin x (Icc a b) s = deriv x s) ∧
      (∀ t ∈ Icc a b, ∫ s in Ioo a t, derivWithin x (Icc a b) s = x t - x a) := by
  refine ⟨hx.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl,
    fun s hs ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), fun t ht ↦ ?_⟩
  have hcongr : ∫ s in Ioo a t, derivWithin x (Icc a b) s = ∫ s in Ioo a t, deriv x s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hx.mono (Icc_subset_Icc_right ht.2)) ht.1

private lemma quasiMeasurePreserving_sub_prod_Ioo (y : ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
      ((volume.restrict (Ioo 0 y)).prod (volume.restrict (Ioo 0 y))) volume := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  refine ⟨hm.aemeasurable, fun s hs ↦ ?_⟩
  let t := toMeasurable volume s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable volume s
  have ht_zero : volume t = 0 := (measure_toMeasurable s).trans hs
  refine measure_mono_null (Set.preimage_mono (subset_toMeasurable volume s)) ?_
  change (Measure.map (fun p : ℝ × ℝ ↦ p.1 - p.2)
    ((volume.restrict (Ioo 0 y)).prod (volume.restrict (Ioo 0 y)))) t = 0
  rw [Measure.map_apply hm ht_meas, Measure.prod_apply (hm ht_meas)]
  have hzero : ∀ x : ℝ, (volume.restrict (Ioo 0 y))
      (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' t)) = 0 := by
    intro u
    rw [Measure.restrict_apply ((hm ht_meas).preimage measurable_prodMk_left)]
    refine measure_mono_null Set.inter_subset_left ?_
    change volume ((fun v ↦ u - v) ⁻¹' t) = 0
    have hmu : Measurable (fun v : ℝ ↦ u - v) := measurable_const.sub measurable_id
    rw [← Measure.map_apply hmu ht_meas,
      (Measure.measurePreserving_sub_left volume u).map_eq]
    exact ht_zero
  simp [hzero]

private lemma integrableOn_finset_sum_Ioo {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ S, IntegrableOn (f i) (Ioo a b)) :
    IntegrableOn (fun x ↦ ∑ i ∈ S, f i x) (Ioo a b) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableAt_of_contDiffOn_Icc_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {a b s : ℝ} (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hs : s ∈ Ioo a b) : DifferentiableAt ℝ x s :=
  (hx.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
    (Icc_mem_nhds hs.1 hs.2)

private lemma exists_continuous_eqOn_Icc_bound {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc a b) ∧ ∃ M ≥ 0, ∀ t, ‖g t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcont : Continuous fun t ↦ f (clamp t) :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨fun t ↦ f (clamp t), hcont, fun t ht ↦ ?_, M,
    (norm_nonneg (f a)).trans (hM a ⟨le_rfl, hab⟩), fun t ↦ hM (clamp t) (hmem t)⟩
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

end Helpers

/-! ### 1. Approximate Identity Limits and Monotonicity Preservation (Section 3.2) -/

section ApproxIdentity

/-- A kernel family $K_\varepsilon(s)$ behaves as a right-sided approximate identity on $(0, T]$
along the filter `nhd` if $K_\varepsilon(s) \ge 0$ for $s > 0$,
$\int_{(0, t)} K_\varepsilon(t - s)\,\mathrm{d}s \to 1$, and the tail integral
$\int_{(0, t - \delta)} K_\varepsilon(t - s)\,\mathrm{d}s \to 0$ for every $t \in (0, T]$ and
$\delta \in (0, t)$. -/
def IsRightApproxIdentityOn (K : ℝ → ℝ → ℝ) (nhd : Filter ℝ) (T : ℝ) : Prop :=
  (∀ᶠ ε in nhd, ∀ s > 0, 0 ≤ K ε s) ∧
    (∀ t ∈ Ioc 0 T, Tendsto (fun ε ↦ ∫ s in Ioo 0 t, K ε (t - s)) nhd (𝓝 1)) ∧
    (∀ t ∈ Ioc 0 T, ∀ δ ∈ Ioo 0 t,
      Tendsto (fun ε ↦ ∫ s in Ioo 0 (t - δ), K ε (t - s)) nhd (𝓝 0))

/-- Unfolding characterization of `IsRightApproxIdentityOn`. -/
@[simp, grind =] theorem isRightApproxIdentityOn_iff {K : ℝ → ℝ → ℝ} {nhd : Filter ℝ} {T : ℝ} :
    IsRightApproxIdentityOn K nhd T ↔
      (∀ᶠ ε in nhd, ∀ s > 0, 0 ≤ K ε s) ∧
        (∀ t ∈ Ioc 0 T, Tendsto (fun ε ↦ ∫ s in Ioo 0 t, K ε (t - s)) nhd (𝓝 1)) ∧
        (∀ t ∈ Ioc 0 T, ∀ δ ∈ Ioo 0 t,
          Tendsto (fun ε ↦ ∫ s in Ioo 0 (t - δ), K ε (t - s)) nhd (𝓝 0)) := Iff.rfl

/-- **Approximate identity limit for $\mathcal{DMFI}$**: if $K_\varepsilon$ is a right-sided
approximate identity on $(0, T]$ along `nhd` and $f : \mathbb{R} \to E$ is continuous on
$[0, T]$, then $\mathcal{I}_{K_\varepsilon} f(t) \to f(t)$ for every $t \in (0, T]$. -/
theorem tendsto_dmfi_of_isRightApproxIdentityOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ → ℝ → ℝ} {nhd : Filter ℝ} {T t : ℝ} {f : ℝ → E}
    (hK : IsRightApproxIdentityOn K nhd T) (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Ioc 0 T) :
    Tendsto (fun ε ↦ dmfi (K ε) f t) nhd (𝓝 (f t)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hf_t : ContinuousOn f (Icc 0 t) := hf.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_t
  let M : ℝ := max 1 C
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have hf_bound : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ M := fun s hs ↦ (hC s hs).trans (le_max_right 1 C)
  have hcont_at : ContinuousWithinAt f (Icc 0 t) t := hf_t.continuousWithinAt ⟨ht.1.le, le_rfl⟩
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_at (η / 3) (by linarith)
  let δ : ℝ := min (t / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht.1) (half_pos hδ₀_pos)
  have hδ_lt_t : δ < t := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht.1)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀_pos)
  have hδ_mem : δ ∈ Ioo 0 t := ⟨hδ_pos, hδ_lt_t⟩
  let c₁ : ℝ := min (1 / 2) (η / (6 * (‖f t‖ + 1)))
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hc₂_pos : 0 < η / (6 * M) := div_pos hη (by positivity)
  have hev_total := Metric.tendsto_nhds.mp (hK.2.1 t ht) c₁ hc₁_pos
  have hev_tail := Metric.tendsto_nhds.mp (hK.2.2 t ht δ hδ_mem) (η / (6 * M)) hc₂_pos
  filter_upwards [hK.1, hev_total, hev_tail] with ε hK_nn htot htail
  rw [Real.dist_eq] at htot htail
  set I : ℝ := ∫ s in Ioo 0 t, K ε (t - s)
  set I₀ : ℝ := ∫ s in Ioo 0 (t - δ), K ε (t - s)
  have hI_lo : 1 / 2 < I := by linarith [(abs_lt.mp (lt_of_lt_of_le htot (min_le_left _ _))).1]
  have hI_hi : I < 3 / 2 := by linarith [(abs_lt.mp (lt_of_lt_of_le htot (min_le_left _ _))).2]
  have hI_ne : I ≠ 0 := by linarith
  have hK_int : IntegrableOn (fun s ↦ K ε (t - s)) (Ioo 0 t) := by
    by_contra hnot
    exact hI_ne (integral_undef hnot)
  have hKf_int : IntegrableOn (fun s ↦ K ε (t - s) • f s) (Ioo 0 t) :=
    integrableOn_smul_continuousOn_Ioo ht.1.le hK_int hf_t
  have hKc_int : IntegrableOn (fun s ↦ K ε (t - s) • f t) (Ioo 0 t) :=
    hK_int.smul_const (f t)
  have hdiff_int : IntegrableOn (fun s ↦ K ε (t - s) • (f s - f t)) (Ioo 0 t) := by
    refine (hKf_int.sub hKc_int).congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    simp [smul_sub]
  have hdecomp : dmfi (K ε) f t - f t =
      (∫ s in Ioo 0 t, K ε (t - s) • (f s - f t)) + (I - 1) • f t := by
    have hsub_int : (∫ s in Ioo 0 t, K ε (t - s) • (f s - f t)) =
        (∫ s in Ioo 0 t, K ε (t - s) • f s) - ∫ s in Ioo 0 t, K ε (t - s) • f t := by
      rw [← integral_sub hKf_int hKc_int]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_sub _ _ _
    rw [dmfi_def, hsub_int, integral_smul_const, sub_smul, one_smul]
    abel
  have hIoo_union : Ioo 0 t = Ioo 0 (t - δ) ∪ Ico (t - δ) t :=
    (Ioo_union_Ico_eq_Ioo (sub_pos.mpr hδ_lt_t) (sub_le_self t hδ_pos.le)).symm
  have hdisj : Disjoint (Ioo 0 (t - δ)) (Ico (t - δ) t) :=
    disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs2.1 hs1.2
  have hsub_t : Ico (t - δ) t ⊆ Ioo 0 t := Ico_subset_Ioo_left (sub_pos.mpr hδ_lt_t)
  have hsplit : (∫ s in Ioo 0 t, K ε (t - s) • (f s - f t)) =
      (∫ s in Ioo 0 (t - δ), K ε (t - s) • (f s - f t)) +
        (∫ s in Ico (t - δ) t, K ε (t - s) • (f s - f t)) := by
    rw [hIoo_union]
    exact setIntegral_union hdisj measurableSet_Ico
      (hdiff_int.mono_set (Ioo_subset_Ioo_right (sub_le_self t hδ_pos.le)))
      (hdiff_int.mono_set hsub_t)
  have htail_bound : ‖∫ s in Ioo 0 (t - δ), K ε (t - s) • (f s - f t)‖ ≤ (2 * M) * I₀ := by
    have hdom : IntegrableOn (fun s ↦ (2 * M) * K ε (t - s)) (Ioo 0 (t - δ)) :=
      (hK_int.mono_set (Ioo_subset_Ioo_right (sub_le_self t hδ_pos.le))).const_mul (2 * M)
    calc ‖∫ s in Ioo 0 (t - δ), K ε (t - s) • (f s - f t)‖
        ≤ ∫ s in Ioo 0 (t - δ), (2 * M) * K ε (t - s) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hKs : 0 ≤ K ε (t - s) := hK_nn (t - s) (by linarith [hs.2])
          have hs_mem : s ∈ Icc 0 t := ⟨hs.1.le, by linarith [hs.2]⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hKs]
          calc K ε (t - s) * ‖f s - f t‖
              ≤ K ε (t - s) * (‖f s‖ + ‖f t‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) hKs
            _ ≤ K ε (t - s) * (M + M) :=
                mul_le_mul_of_nonneg_left (add_le_add (hf_bound s hs_mem)
                  (hf_bound t ⟨ht.1.le, le_rfl⟩)) hKs
            _ = (2 * M) * K ε (t - s) := by ring
      _ = (2 * M) * I₀ := integral_const_mul _ _
  have hnear_bound : ‖∫ s in Ico (t - δ) t, K ε (t - s) • (f s - f t)‖ ≤ (η / 3) * I := by
    have hdom : IntegrableOn (fun s ↦ (η / 3) * K ε (t - s)) (Ico (t - δ) t) :=
      (hK_int.mono_set hsub_t).const_mul (η / 3)
    calc ‖∫ s in Ico (t - δ) t, K ε (t - s) • (f s - f t)‖
        ≤ ∫ s in Ico (t - δ) t, (η / 3) * K ε (t - s) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
          have hKs : 0 ≤ K ε (t - s) := hK_nn (t - s) (sub_pos.mpr hs.2)
          have hs_mem : s ∈ Icc 0 t := ⟨by linarith [hs.1], hs.2.le⟩
          have hdist : dist s t < δ₀ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
            linarith [hs.1]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hKs]
          calc K ε (t - s) * ‖f s - f t‖
              ≤ K ε (t - s) * (η / 3) :=
                mul_le_mul_of_nonneg_left
                  (le_of_lt (by simpa [dist_eq_norm] using hδ₀ hs_mem hdist)) hKs
            _ = (η / 3) * K ε (t - s) := by ring
      _ = (η / 3) * ∫ s in Ico (t - δ) t, K ε (t - s) := integral_const_mul _ _
      _ ≤ (η / 3) * I := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact setIntegral_mono_set hK_int (ae_restrict_of_forall_mem measurableSet_Ioo
            fun s hs ↦ hK_nn (t - s) (sub_pos.mpr hs.2)) hsub_t.eventuallySubset
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦ hK_nn (t - s) (by linarith [hs.2])
  have hI₀_lt : I₀ < η / (6 * M) := by
    rw [sub_zero, abs_of_nonneg hI₀_nn] at htail
    exact htail
  have hterm1 : (2 * M) * I₀ < η / 3 := by
    calc (2 * M) * I₀ < (2 * M) * (η / (6 * M)) := mul_lt_mul_of_pos_left hI₀_lt (by positivity)
      _ = η / 3 := by field_simp [hM_pos.ne']; norm_num
  have hterm2 : (η / 3) * I < η / 2 := by nlinarith
  have hterm3 : ‖(I - 1) • f t‖ < η / 6 := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |I - 1| < η / (6 * (‖f t‖ + 1)) := lt_of_lt_of_le htot (min_le_right _ _)
    have hne : ‖f t‖ + 1 ≠ 0 := by positivity
    calc |I - 1| * ‖f t‖ ≤ |I - 1| * (‖f t‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < (η / (6 * (‖f t‖ + 1))) * (‖f t‖ + 1) :=
          mul_lt_mul_of_pos_right habs (by positivity)
      _ = η / 6 := by field_simp [hne]
  rw [dist_eq_norm, hdecomp, hsplit]
  calc ‖(∫ s in Ioo 0 (t - δ), K ε (t - s) • (f s - f t)) +
          (∫ s in Ico (t - δ) t, K ε (t - s) • (f s - f t)) + (I - 1) • f t‖
      ≤ ‖∫ s in Ioo 0 (t - δ), K ε (t - s) • (f s - f t)‖ +
          ‖∫ s in Ico (t - δ) t, K ε (t - s) • (f s - f t)‖ + ‖(I - 1) • f t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * M) * I₀ + (η / 3) * I + ‖(I - 1) • f t‖ :=
        add_le_add (add_le_add htail_bound hnear_bound) le_rfl
    _ < η / 3 + η / 2 + η / 6 := add_lt_add (add_lt_add hterm1 hterm2) hterm3
    _ = η := by ring

/-- **Limit as $\alpha \to 1^-$ of $\mathcal{C\;DMFD}$ on $(0, T]$** (in terms of the
within-interval derivative on $[0, T]$): if $\Psi_{1-\alpha}$ forms a right-sided approximate
identity on $(0, T]$ as $\alpha \to 1^-$ and $x \in \mathcal{C}^1([0, T])$, then
${}^c \mathcal{D}_\Phi^\alpha x(t) \to \mathrm{derivWithin}\;x\;[0, T]\;t$ for every
$t \in (0, T]$. -/
theorem tendsto_caputoDmfd_at_one_derivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ψ : ℝ → ℝ → ℝ} {T t : ℝ} {x : ℝ → E}
    (hΨ : IsRightApproxIdentityOn (fun α s ↦ Ψ (1 - α) s) (𝓝[<] 1) T)
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (ht : t ∈ Ioc 0 T) :
    Tendsto (fun α ↦ caputoDmfd (Ψ (1 - α)) x t) (𝓝[<] 1) (𝓝 (derivWithin x (Icc 0 T) t)) := by
  have hT : 0 < T := ht.1.trans_le ht.2
  obtain ⟨hg_cont, hg_eq, _⟩ := derivWithin_Icc_props hT hx
  have hcongr : (fun α ↦ caputoDmfd (Ψ (1 - α)) x t) =
      fun α ↦ dmfi (Ψ (1 - α)) (derivWithin x (Icc 0 T)) t := by
    ext α
    rw [caputoDmfd_def]
    exact dmfi_congr (Ψ (1 - α)) fun s hs ↦ (hg_eq s ⟨hs.1, hs.2.trans_le ht.2⟩).symm
  rw [hcongr]
  exact tendsto_dmfi_of_isRightApproxIdentityOn hΨ hg_cont ht

/-- **Limit as $\alpha \to 1^-$ of $\mathcal{C\;DMFD}$** (Section 3.2): if $\Psi_{1-\alpha}$
forms a right-sided approximate identity on $(0, T]$ as $\alpha \to 1^-$ and
$x \in \mathcal{C}^1([0, T])$, then $\lim_{\alpha \to 1^-} {}^c \mathcal{D}_\Phi^\alpha x(t) =
x'(t)$ for every $t \in (0, T)$. -/
theorem tendsto_caputoDmfd_at_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ψ : ℝ → ℝ → ℝ} {T t : ℝ} {x : ℝ → E}
    (hΨ : IsRightApproxIdentityOn (fun α s ↦ Ψ (1 - α) s) (𝓝[<] 1) T)
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    Tendsto (fun α ↦ caputoDmfd (Ψ (1 - α)) x t) (𝓝[<] 1) (𝓝 (deriv x t)) := by
  have h := tendsto_caputoDmfd_at_one_derivWithin hΨ hx (Ioo_subset_Ioc_self ht)
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at h

/-- **Limit as $\alpha \to 1^-$ of $\mathcal{C\;DMFD}$** (Theorem (v), Section 3.4): under the
direct approximate-identity convergence hypothesis $\mathcal{I}_\Phi^{1-\alpha} f(t) \to f(t)$ for
all $f$ continuous on $[0, T]$, $\lim_{\alpha \to 1^-} {}^c \mathcal{D}_\Phi^\alpha x(t) = x'(t)$
for every $x \in \mathcal{C}^1([0, T])$ and $t \in (0, T)$. -/
theorem tendsto_caputoDmfd_at_one_of_tendsto_dmfi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ψ : ℝ → ℝ → ℝ} {T t : ℝ} {x : ℝ → E}
    (hΨ : ∀ f : ℝ → E, ContinuousOn f (Icc 0 T) →
      Tendsto (fun α ↦ dmfi (Ψ (1 - α)) f t) (𝓝[<] 1) (𝓝 (f t)))
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    Tendsto (fun α ↦ caputoDmfd (Ψ (1 - α)) x t) (𝓝[<] 1) (𝓝 (deriv x t)) := by
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨hg_cont, hg_eq, _⟩ := derivWithin_Icc_props hT hx
  have hcongr : (fun α ↦ caputoDmfd (Ψ (1 - α)) x t) =
      fun α ↦ dmfi (Ψ (1 - α)) (derivWithin x (Icc 0 T)) t := by
    ext α
    rw [caputoDmfd_def]
    exact dmfi_congr (Ψ (1 - α)) fun s hs ↦ (hg_eq s ⟨hs.1, hs.2.trans_le ht.2.le⟩).symm
  rw [hcongr, ← hg_eq t ht]
  exact hΨ _ hg_cont

/-- **Limit as $\alpha \to 0^+$ of $\mathcal{DMFI}$** (Section 3.2): if $\Psi_\alpha$ forms a
right-sided approximate identity on $(0, T]$ as $\alpha \to 0^+$ and $x$ is continuous on
$[0, T]$, then $\lim_{\alpha \to 0^+} \mathcal{I}_\Phi^\alpha x(t) = x(t)$ for every
$t \in (0, T]$. -/
theorem tendsto_dmfi_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ψ : ℝ → ℝ → ℝ} {T t : ℝ} {x : ℝ → E}
    (hΨ : IsRightApproxIdentityOn Ψ (𝓝[>] 0) T) (hx : ContinuousOn x (Icc 0 T)) (ht : t ∈ Ioc 0 T) :
    Tendsto (fun α ↦ dmfi (Ψ α) x t) (𝓝[>] 0) (𝓝 (x t)) :=
  tendsto_dmfi_of_isRightApproxIdentityOn hΨ hx ht

/-- **Monotonicity preservation (nondecreasing case)** (Section 3.2): if $\Psi_{1-\alpha}(s) \ge 0$
for all $s > 0$ and $x : \mathbb{R} \to \mathbb{R}$ is differentiable on $(0, T)$ and nondecreasing
on $[0, T]$, then ${}^c \mathcal{D}_\Phi^\alpha x(t) \ge 0$ for all $t \in [0, T]$. -/
theorem caputoDmfd_nonneg_of_monotoneOn {Ψ_1mα : ℝ → ℝ} {T t : ℝ} {x : ℝ → ℝ}
    (hΨ : ∀ s > 0, 0 ≤ Ψ_1mα s) (hx_diff : DifferentiableOn ℝ x (Ioo 0 T))
    (hx_mono : MonotoneOn x (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    0 ≤ caputoDmfd Ψ_1mα x t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · rw [caputoDmfd_def, dmfi_def]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hs_mem : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdiff_s : DifferentiableAt ℝ x s :=
      (hx_diff s hs_mem).differentiableAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)
    have hderiv_nn : 0 ≤ deriv x s := by
      refine ge_of_tendsto hdiff_s.hasDerivAt.tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs_mem.2)] with r hr
      rw [smul_eq_mul]
      have hsr : s + r ∈ Icc 0 T := ⟨by linarith [hs_mem.1, hr.1], by linarith [hr.2]⟩
      exact mul_nonneg (inv_nonneg.mpr hr.1.le)
        (sub_nonneg.mpr (hx_mono (Ioo_subset_Icc_self hs_mem) hsr (by linarith [hr.1])))
    rw [smul_eq_mul]
    exact mul_nonneg (hΨ (t - s) (sub_pos.mpr hs.2)) hderiv_nn

/-- **Monotonicity preservation (nonincreasing case)** (Section 3.2): if $\Psi_{1-\alpha}(s) \ge 0$
for all $s > 0$ and $x : \mathbb{R} \to \mathbb{R}$ is differentiable on $(0, T)$ and nonincreasing
on $[0, T]$, then ${}^c \mathcal{D}_\Phi^\alpha x(t) \le 0$ for all $t \in [0, T]$. -/
theorem caputoDmfd_nonpos_of_antitoneOn {Ψ_1mα : ℝ → ℝ} {T t : ℝ} {x : ℝ → ℝ}
    (hΨ : ∀ s > 0, 0 ≤ Ψ_1mα s) (hx_diff : DifferentiableOn ℝ x (Ioo 0 T))
    (hx_anti : AntitoneOn x (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    caputoDmfd Ψ_1mα x t ≤ 0 := by
  have h := caputoDmfd_nonneg_of_monotoneOn hΨ hx_diff.neg hx_anti.neg ht
  rw [caputoDmfd_neg, Left.nonneg_neg_iff] at h
  exact h

end ApproxIdentity

/-! ### 2. Fundamental Properties of $\mathcal{DMFI}$ and $\mathcal{DMFD}$ (Section 3.4) -/

section FundamentalProperties

/-- **Fubini composition identity for $\mathcal{DMFI}$**: for $f, g \in L^1(0, T)$,
$x : \mathbb{R} \to E$ continuous on $[0, T]$ (with $E$ a real Banach space), and $y \in [0, T]$,
$\mathcal{I}_f (\mathcal{I}_g x)(y) = \mathcal{I}_{f * g} x(y)$. -/
theorem dmfi_dmfi_eq_dmfi_halfLineConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → ℝ} {x : ℝ → E} {T y : ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T))
    (hx : ContinuousOn x (Icc 0 T)) (hy : y ∈ Icc 0 T) :
    dmfi f (dmfi g x) y = dmfi (halfLineConv f g) x y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp
  · have hyT : y ≤ T := hy.2
    have hx_y : ContinuousOn x (Icc 0 y) := hx.mono (Icc_subset_Icc_right hyT)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_y
    let M₀ : ℝ := max 0 M
    have hM₀_nn : 0 ≤ M₀ := le_max_left 0 M
    have hx_bound : ∀ s ∈ Icc 0 y, ‖x s‖ ≤ M₀ := fun s hs ↦ (hM s hs).trans (le_max_right 0 M)
    let μ : Measure ℝ := volume.restrict (Ioo 0 y)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let f₀ : ℝ → ℝ := (Ioo 0 y).indicator f
    let g₀ : ℝ → ℝ := (Ioo 0 y).indicator g
    let x₀ : ℝ → E := (Ioo 0 y).indicator x
    have hf₀_meas : AEStronglyMeasurable f₀ volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hf.mono_set (Ioo_subset_Ioo_right hyT)).aestronglyMeasurable
    have hg₀_meas : AEStronglyMeasurable g₀ volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hg.mono_set (Ioo_subset_Ioo_right hyT)).aestronglyMeasurable
    have hx₀_meas : AEStronglyMeasurable x₀ volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        ((hx_y.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    let K : ℝ × ℝ → E := S.indicator fun p ↦ (f₀ (y - p.1) * g₀ (p.1 - p.2)) • x₀ p.2
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f₀ (y - p.1)) (μ.prod μ) :=
        ((hf₀_meas.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume y)).mono_measure
            Measure.restrict_le_self).comp_fst
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₀ (p.1 - p.2)) (μ.prod μ) :=
        hg₀_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_prod_Ioo y)
      have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x₀ p.2) (μ.prod μ) :=
        (hx₀_meas.mono_measure Measure.restrict_le_self).comp_snd
      exact (h1.mul h2).smul h3
    have hK_slice_u : ∀ u ∈ Ioo 0 y, ∀ s ∈ Ioo 0 y, K (u, s) =
        (Ioo 0 u).indicator (fun s ↦ f (y - u) • (g (u - s) • x s)) s := by
      intro u hu s hs
      by_cases hsu : s < u
      · have hmem : s ∈ Ioo 0 u := ⟨hs.1, hsu⟩
        have hyu : y - u ∈ Ioo 0 y := ⟨sub_pos.mpr hu.2, sub_lt_self y hu.1⟩
        have hus : u - s ∈ Ioo 0 y := ⟨sub_pos.mpr hsu, by linarith [hu.2, hs.1]⟩
        simp [K, S, hsu, indicator_of_mem hmem, f₀, g₀, x₀, indicator_of_mem hyu,
          indicator_of_mem hus, indicator_of_mem hs, smul_smul]
      · simp [K, S, hsu]
    have hg_int_y : IntegrableOn g (Ioo 0 y) := hg.mono_set (Ioo_subset_Ioo_right hyT)
    have hf_sub_int : IntegrableOn (fun u ↦ f (y - u)) (Ioo 0 y) :=
      integrableOn_comp_sub_left_Ioo hf hy0.le hyT
    have hK_int : IntegrableOn K (Ioo 0 y ×ˢ Ioo 0 y) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hsub : Ioo 0 u ⊆ Ioo 0 y := Ioo_subset_Ioo_right hu.2.le
        have hint : Integrable
            ((Ioo 0 u).indicator fun s ↦ f (y - u) • (g (u - s) • x s)) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact (integrableOn_smul_continuousOn_Ioo hu.1.le
            (integrableOn_comp_sub_left_Ioo hg hu.1.le (hu.2.le.trans hyT))
            (hx_y.mono (Icc_subset_Icc_right hu.2.le))).smul (f (y - u))
        exact hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hK_slice_u u hu s hs).symm)
      · have hdom : Integrable (fun u : ℝ ↦ (M₀ * ∫ z in Ioo 0 y, ‖g z‖) * ‖f (y - u)‖) μ :=
          hf_sub_int.norm.const_mul _
        refine hdom.mono' hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hsub : Ioo 0 u ⊆ Ioo 0 y := Ioo_subset_Ioo_right hu.2.le
        have hnn : 0 ≤ ∫ s, ‖K (u, s)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have heq_norm : ∫ s, ‖K (u, s)‖ ∂μ =
            ∫ s in Ioo 0 u, ‖f (y - u)‖ * (‖g (u - s)‖ * ‖x s‖) := by
          calc ∫ s, ‖K (u, s)‖ ∂μ
              = ∫ s, (Ioo 0 u).indicator (fun s ↦ ‖f (y - u)‖ * (‖g (u - s)‖ * ‖x s‖)) s ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                rw [hK_slice_u u hu s hs, norm_indicator_eq_indicator_norm]
                by_cases hsu : s ∈ Ioo 0 u
                · simp [indicator_of_mem hsu, norm_smul (f (y - u)) (g (u - s) • x s),
                    norm_smul (g (u - s)) (x s)]
                · simp [indicator_of_notMem hsu]
            _ = _ := by
                rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
        rw [heq_norm, integral_const_mul]
        have hg_u : IntegrableOn (fun s ↦ g (u - s)) (Ioo 0 u) :=
          integrableOn_comp_sub_left_Ioo hg hu.1.le (hu.2.le.trans hyT)
        have hinner : ∫ s in Ioo 0 u, ‖g (u - s)‖ * ‖x s‖ ≤ M₀ * ∫ z in Ioo 0 y, ‖g z‖ := by
          calc ∫ s in Ioo 0 u, ‖g (u - s)‖ * ‖x s‖
              ≤ ∫ s in Ioo 0 u, M₀ * ‖g (u - s)‖ := by
                refine setIntegral_mono_on ?_ (hg_u.norm.const_mul M₀) measurableSet_Ioo
                  fun s hs ↦ ?_
                · simpa [mul_comm] using
                    integrableOn_mul_continuousOn_Ioo hu.1.le hg_u.norm (hx_y.norm.mono
                      (Icc_subset_Icc_right hu.2.le))
                · rw [mul_comm]
                  exact mul_le_mul_of_nonneg_right
                    (hx_bound s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩) (norm_nonneg (g (u - s)))
            _ = M₀ * ∫ s in Ioo 0 u, ‖g (u - s)‖ := integral_const_mul _ _
            _ = M₀ * ∫ z in Ioo 0 u, ‖g z‖ := by
                rw [integral_comp_sub_left_Ioo (fun z ↦ ‖g z‖) hu.1.le]
            _ ≤ M₀ * ∫ z in Ioo 0 y, ‖g z‖ := by
                refine mul_le_mul_of_nonneg_left ?_ hM₀_nn
                exact setIntegral_mono_set hg_int_y.norm
                  (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
                  hsub.eventuallySubset
        calc ‖f (y - u)‖ * ∫ s in Ioo 0 u, ‖g (u - s)‖ * ‖x s‖
            ≤ ‖f (y - u)‖ * (M₀ * ∫ z in Ioo 0 y, ‖g z‖) :=
              mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
          _ = (M₀ * ∫ z in Ioo 0 y, ‖g z‖) * ‖f (y - u)‖ := by ring
    have hlhs : dmfi f (dmfi g x) y = ∫ u in Ioo 0 y, ∫ s in Ioo 0 y, K (u, s) := by
      rw [dmfi_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hsub : Ioo 0 u ⊆ Ioo 0 y := Ioo_subset_Ioo_right hu.2.le
      have hslice : ∫ s in Ioo 0 y, K (u, s) =
          ∫ s in Ioo 0 y, (Ioo 0 u).indicator (fun s ↦ f (y - u) • (g (u - s) • x s)) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice_u u hu s hs
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul, dmfi_def]
    have hrhs : ∫ s in Ioo 0 y, ∫ u in Ioo 0 y, K (u, s) = dmfi (halfLineConv f g) x y := by
      rw [dmfi_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo s y ⊆ Ioo 0 y := Ioo_subset_Ioo_left hs.1.le
      have hslice : ∫ u in Ioo 0 y, K (u, s) =
          ∫ u in Ioo 0 y, (Ioo s y).indicator (fun u ↦ (f (y - u) * g (u - s)) • x s) u := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        by_cases hsu : s < u
        · have hmem : u ∈ Ioo s y := ⟨hsu, hu.2⟩
          have hyu : y - u ∈ Ioo 0 y := ⟨sub_pos.mpr hu.2, sub_lt_self y hu.1⟩
          have hus : u - s ∈ Ioo 0 y := ⟨sub_pos.mpr hsu, by linarith [hu.2, hs.1]⟩
          simp [K, S, hsu, indicator_of_mem hmem, f₀, g₀, x₀, indicator_of_mem hyu,
            indicator_of_mem hus, indicator_of_mem hs]
        · simp [K, S, hsu]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul_const]
      congr 1
      have hshift : ∫ u in Ioo s y, f (y - u) * g (u - s) =
          ∫ z in Ioo 0 (y - s), g z * f ((y - s) - z) := by
        have hcomp := intervalIntegral.integral_comp_sub_right
          (fun z ↦ f ((y - s) - z) * g z) s (a := s) (b := y)
        simp only [sub_self] at hcomp
        have h1 : ∫ u in Ioo s y, f (y - u) * g (u - s) =
            ∫ u in s..y, f ((y - s) - (u - s)) * g (u - s) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [show y - s - (u - s) = y - u by ring]
        rw [h1, hcomp, intervalIntegral.integral_of_le (sub_pos.mpr hs.2).le,
          integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ mul_comm _ _
      rw [hshift, halfLineConv_comm, halfLineConv_eq_setIntegral_Ioc, integral_Ioc_eq_integral_Ioo]
    rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]
    exact hrhs

/-- **General semigroup composition for $\mathcal{DMFI}$**: if
$\Psi_{1-\alpha} * \Psi_\alpha = \Psi_1$ on $(0, y)$, then
$\mathcal{I}_\Phi^{1-\alpha} \mathcal{I}_\Phi^\alpha x(y) = \mathcal{I}_{\Psi_1} x(y)$. -/
theorem dmfi_dmfi_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ψ : ℝ → ℝ → ℝ} {Ψ₁ : ℝ → ℝ} {x : ℝ → E} {α T y : ℝ}
    (hΨα : IntegrableOn (Ψ α) (Ioo 0 T)) (hΨ1mα : IntegrableOn (Ψ (1 - α)) (Ioo 0 T))
    (hsemi : ∀ z ∈ Ioo 0 y, halfLineConv (Ψ α) (Ψ (1 - α)) z = Ψ₁ z)
    (hx : ContinuousOn x (Icc 0 T)) (hy : y ∈ Icc 0 T) :
    dmfi (Ψ (1 - α)) (dmfi (Ψ α) x) y = dmfi Ψ₁ x y := by
  rw [dmfi_dmfi_eq_dmfi_halfLineConv hΨ1mα hΨα hx hy, dmfi_def, dmfi_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [halfLineConv_comm, hsemi (y - s) ⟨sub_pos.mpr hs.2, sub_lt_self y hs.1⟩]

/-- **Left-inverse property $\mathcal{D}_\Phi^\alpha \mathcal{I}_\Phi^\alpha x = x$**
(Theorem (i), Section 3.4): when $\Psi_\alpha * \Psi_{1-\alpha} = 1$ on $(0, T)$ and $x$ is
continuous on $[0, T]$, $\mathcal{D}_\Phi^\alpha \mathcal{I}_\Phi^\alpha x(t) = x(t)$ for
every $t \in (0, T)$. -/
theorem rlDmfd_dmfi_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ψ : ℝ → ℝ → ℝ} {x : ℝ → E} {α T t : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (hΨα : IntegrableOn (Ψ α) (Ioo 0 T)) (hΨ1mα : IntegrableOn (Ψ (1 - α)) (Ioo 0 T))
    (hsemi : ∀ z ∈ Ioo 0 T, halfLineConv (Ψ α) (Ψ (1 - α)) z = 1)
    (hx : ContinuousOn x (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    rlDmfd (Ψ (1 - α)) (dmfi (Ψ α) x) t = x t := by
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨xext, hxext, hxext_eq, -⟩ := exists_continuous_eqOn_Icc_bound hT.le hx
  have hev : dmfi (Ψ (1 - α)) (dmfi (Ψ α) x) =ᶠ[𝓝 t] fun y ↦ ∫ s in (0 : ℝ)..y, xext s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [dmfi_dmfi_eq (Ψ₁ := fun _ ↦ (1 : ℝ)) hΨα hΨ1mα
      (fun z hz ↦ hsemi z ⟨hz.1, hz.2.trans hy.2⟩) hx (Ioo_subset_Icc_self hy),
      dmfi_def, intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [one_smul, hxext_eq ⟨hs.1.le, hs.2.le.trans hy.2.le⟩]
  have hderiv : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, xext s) (xext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hxext.intervalIntegrable 0 t)
      hxext.aestronglyMeasurable.stronglyMeasurableAtFilter hxext.continuousAt
  rw [hxext_eq (Ioo_subset_Icc_self ht)] at hderiv
  rw [rlDmfd_def]
  exact (hderiv.congr_of_eventuallyEq hev).deriv

/-- **Caputo–Volterra right-inverse property
$\mathcal{I}_\Phi^\alpha {}^c \mathcal{D}_\Phi^\alpha x = x - x(0)$** (Theorem (ii), Section 3.4):
when $\Psi_\alpha * \Psi_{1-\alpha} = 1$ on $(0, t)$ and $x \in \mathcal{C}^1([0, T])$,
$\mathcal{I}_\Phi^\alpha {}^c \mathcal{D}_\Phi^\alpha x(t) = x(t) - x(0)$ for $t \in [0, T]$. -/
theorem dmfi_caputoDmfd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ψ : ℝ → ℝ → ℝ} {x : ℝ → E} {α T t : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (hΨα : IntegrableOn (Ψ α) (Ioo 0 T)) (hΨ1mα : IntegrableOn (Ψ (1 - α)) (Ioo 0 T))
    (hsemi : ∀ z ∈ Ioo 0 t, halfLineConv (Ψ α) (Ψ (1 - α)) z = 1)
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    dmfi (Ψ α) (caputoDmfd (Ψ (1 - α)) x) t = x t - x 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · have hT : 0 < T := ht0.trans_le ht.2
    obtain ⟨hg_cont, hg_eq, hg_int⟩ := derivWithin_Icc_props hT hx
    have hcongr : dmfi (Ψ α) (caputoDmfd (Ψ (1 - α)) x) t =
        dmfi (Ψ α) (dmfi (Ψ (1 - α)) (derivWithin x (Icc 0 T))) t := by
      refine dmfi_congr (Ψ α) fun u hu ↦ ?_
      rw [caputoDmfd_def]
      exact dmfi_congr (Ψ (1 - α)) fun s hs ↦
        (hg_eq s ⟨hs.1, hs.2.trans (hu.2.trans_le ht.2)⟩).symm
    rw [hcongr, dmfi_dmfi_eq_dmfi_halfLineConv hΨα hΨ1mα hg_cont ht, dmfi_def]
    have h1 : (∫ s in Ioo 0 t, halfLineConv (Ψ α) (Ψ (1 - α)) (t - s) • derivWithin x (Icc 0 T) s) =
        ∫ s in Ioo 0 t, derivWithin x (Icc 0 T) s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hsemi (t - s) ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩, one_smul]
    rw [h1, hg_int t ht]

/-- **Dynamic-memory Taylor-type formula** (Section 3.4): for $0 < \alpha < 1$,
$x \in \mathcal{C}^1([0, T])$, and $t \in [0, T]$,
$x(t) = x(0) + \mathcal{I}_\Phi^\alpha {}^c \mathcal{D}_\Phi^\alpha x(t)$. -/
theorem eq_add_dmfi_caputoDmfd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ψ : ℝ → ℝ → ℝ} {x : ℝ → E} {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hΨα : IntegrableOn (Ψ α) (Ioo 0 T)) (hΨ1mα : IntegrableOn (Ψ (1 - α)) (Ioo 0 T))
    (hsemi : ∀ z ∈ Ioo 0 t, halfLineConv (Ψ α) (Ψ (1 - α)) z = 1)
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    x t = x 0 + dmfi (Ψ α) (caputoDmfd (Ψ (1 - α)) x) t := by
  rw [dmfi_caputoDmfd_eq hα0 hα1 hΨα hΨ1mα hsemi hx ht, add_sub_cancel]

/-- Integrability predicate for `dmfi Ψ x t`. -/
@[expose] def DmfiIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : ℝ → ℝ) (x : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun s ↦ Ψ (t - s) • x s) (Ioo 0 t)

/-- Unfolding equivalence for `DmfiIntegrable`. -/
@[simp, grind =] theorem dmfiIntegrable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ} {x : ℝ → E} {t : ℝ} :
    DmfiIntegrable Ψ x t ↔ IntegrableOn (fun s ↦ Ψ (t - s) • x s) (Ioo 0 t) := Iff.rfl

/-- Functions continuous on $[0, T]$ satisfy `DmfiIntegrable Ψ x t` for $t \in [0, T]$ whenever
$\Psi \in L^1(0, T)$. -/
theorem ContinuousOn.dmfiIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ} {x : ℝ → E} {T t : ℝ} (hΨ : IntegrableOn Ψ (Ioo 0 T))
    (hx : ContinuousOn x (Icc 0 T)) (ht : t ∈ Icc 0 T) : DmfiIntegrable Ψ x t :=
  integrableOn_smul_continuousOn_Ioo ht.1
    (integrableOn_comp_sub_left_Ioo hΨ ht.1 ht.2) (hx.mono (Icc_subset_Icc_right ht.2))

/-- Additivity of `dmfi` (Theorem (iii), Section 3.4). -/
theorem dmfi_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ} {x y : ℝ → E} {t : ℝ}
    (hx : DmfiIntegrable Ψ x t) (hy : DmfiIntegrable Ψ y t) :
    dmfi Ψ (x + y) t = dmfi Ψ x t + dmfi Ψ y t := by
  simp only [dmfi_def, Pi.add_apply, smul_add]
  exact integral_add hx hy

/-- Additivity of `dmfi` on functions continuous on $[0, T]$ (Theorem (iii), Section 3.4). -/
theorem dmfi_add_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ} {x y : ℝ → E} {T t : ℝ} (hΨ : IntegrableOn Ψ (Ioo 0 T))
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    dmfi Ψ (x + y) t = dmfi Ψ x t + dmfi Ψ y t :=
  dmfi_add (ContinuousOn.dmfiIntegrable hΨ hx ht) (ContinuousOn.dmfiIntegrable hΨ hy ht)

/-- Submodule of functions satisfying `DmfiIntegrable Ψ x t`. -/
@[expose] def dmfiIntegrableSubmodule (Ψ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) : Submodule ℝ (ℝ → E) where
  carrier := {x | DmfiIntegrable Ψ x t}
  add_mem' hx hy := by
    rw [mem_ofPred_eq, dmfiIntegrable_iff] at hx hy ⊢
    simp_rw [Pi.add_apply, smul_add]
    exact hx.add hy
  zero_mem' := by simp [DmfiIntegrable]
  smul_mem' c _ hx := by
    rw [mem_ofPred_eq, dmfiIntegrable_iff] at hx ⊢
    simp_rw [Pi.smul_apply, smul_comm _ c]
    exact hx.smul c

/-- Bundled $\mathbb{R}$-linear operator for `dmfi Ψ · t` (Theorem (iii), Section 3.4). -/
@[expose] def dmfiLinearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : ℝ → ℝ) (t : ℝ) : dmfiIntegrableSubmodule Ψ E t →ₗ[ℝ] E where
  toFun x := dmfi Ψ x.1 t
  map_add' x y := dmfi_add x.2 y.2
  map_smul' c x := by simp [dmfi_const_smul]

/-- Evaluation lemma for `dmfiLinearMap`. -/
@[simp, grind =] theorem dmfiLinearMap_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ψ : ℝ → ℝ) (t : ℝ) (x : dmfiIntegrableSubmodule Ψ E t) :
    dmfiLinearMap Ψ t x = dmfi Ψ x.1 t := rfl

/-- **$L^\infty$ boundedness of $\mathcal{DMFI}$** (Theorem (iv), Section 3.4): if
$\Psi \in L^1(0, T)$, $M \ge 0$, and $\|x(s)\| \le M$ for all $s \in (0, t)$ with $t \in [0, T]$,
then $\|\mathcal{I}_\Phi^\alpha x(t)\| \le \|\Psi\|_{L^1(0, T)} M$. -/
theorem norm_dmfi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ} {x : ℝ → E} {T t M : ℝ}
    (hΨ : IntegrableOn Ψ (Ioo 0 T)) (hM_nn : 0 ≤ M)
    (hM : ∀ s ∈ Ioo 0 t, ‖x s‖ ≤ M) (ht : t ∈ Icc 0 T) :
    ‖dmfi Ψ x t‖ ≤ (∫ s in Ioo 0 T, ‖Ψ s‖) * M := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [dmfi_same, norm_zero]
    exact mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) hM_nn
  · have hΨ_sub : IntegrableOn (fun s ↦ Ψ (t - s)) (Ioo 0 t) :=
      integrableOn_comp_sub_left_Ioo hΨ ht0.le ht.2
    have hdom : IntegrableOn (fun s ↦ M * ‖Ψ (t - s)‖) (Ioo 0 t) := hΨ_sub.norm.const_mul M
    calc ‖dmfi Ψ x t‖
        ≤ ∫ s in Ioo 0 t, M * ‖Ψ (t - s)‖ := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM s hs) (abs_nonneg _)
      _ = M * ∫ s in Ioo 0 t, ‖Ψ (t - s)‖ := integral_const_mul _ _
      _ = M * ∫ z in Ioo 0 t, ‖Ψ z‖ := by
          rw [integral_comp_sub_left_Ioo (fun z ↦ ‖Ψ z‖) ht0.le]
      _ ≤ (∫ z in Ioo 0 T, ‖Ψ z‖) * M := by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ hM_nn
          exact setIntegral_mono_set hΨ.norm
            (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
            (Ioo_subset_Ioo_right ht.2).eventuallySubset

/-- **$L^\infty$ boundedness of $\mathcal{DMFI}$ on $(0, T]$** (Theorem (iv), Section 3.4): if
$\Psi \in L^1(0, T)$ and $\|x(s)\| \le M$ for all $s \in (0, t)$ with $t \in (0, T]$, then
$\|\mathcal{I}_\Phi^\alpha x(t)\| \le \|\Psi\|_{L^1(0, T)} M$. -/
theorem norm_dmfi_le_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ} {x : ℝ → E} {T t M : ℝ}
    (hΨ : IntegrableOn Ψ (Ioo 0 T)) (hM : ∀ s ∈ Ioo 0 t, ‖x s‖ ≤ M) (ht : t ∈ Ioc 0 T) :
    ‖dmfi Ψ x t‖ ≤ (∫ s in Ioo 0 T, ‖Ψ s‖) * M :=
  norm_dmfi_le hΨ ((norm_nonneg (x (t / 2))).trans (hM _ ⟨half_pos ht.1, half_lt_self ht.1⟩)) hM
    (Ioc_subset_Icc_self ht)

/-- **Additivity of $\mathcal{C\;DMFD}$** (Section 3.4): for $x, y \in \mathcal{C}^1([0, T])$ and
$\Psi_{1-\alpha} \in L^1(0, T)$,
${}^c \mathcal{D}_\Phi^\alpha(x + y)(t) = {}^c \mathcal{D}_\Phi^\alpha x(t) +
{}^c \mathcal{D}_\Phi^\alpha y(t)$ for $t \in [0, T]$. -/
theorem caputoDmfd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ψ_1mα : ℝ → ℝ} {x y : ℝ → E} {T t : ℝ}
    (hΨ : IntegrableOn Ψ_1mα (Ioo 0 T))
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (hy : ContDiffOn ℝ 1 y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    caputoDmfd Ψ_1mα (x + y) t = caputoDmfd Ψ_1mα x t + caputoDmfd Ψ_1mα y t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · have hT : 0 < T := ht0.trans_le ht.2
    obtain ⟨hx_cont, hx_eq, _⟩ := derivWithin_Icc_props hT hx
    obtain ⟨hy_cont, hy_eq, _⟩ := derivWithin_Icc_props hT hy
    have hcongr : caputoDmfd Ψ_1mα (x + y) t =
        dmfi Ψ_1mα (derivWithin x (Icc 0 T) + derivWithin y (Icc 0 T)) t := by
      rw [caputoDmfd_def]
      refine dmfi_congr Ψ_1mα fun s hs ↦ ?_
      have hs_mem : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      rw [Pi.add_apply, deriv_add (differentiableAt_of_contDiffOn_Icc_Ioo hx hs_mem)
        (differentiableAt_of_contDiffOn_Icc_Ioo hy hs_mem), hx_eq s hs_mem, hy_eq s hs_mem]
    have hcongr_x : caputoDmfd Ψ_1mα x t = dmfi Ψ_1mα (derivWithin x (Icc 0 T)) t := by
      rw [caputoDmfd_def]
      exact dmfi_congr Ψ_1mα fun s hs ↦ (hx_eq s ⟨hs.1, hs.2.trans_le ht.2⟩).symm
    have hcongr_y : caputoDmfd Ψ_1mα y t = dmfi Ψ_1mα (derivWithin y (Icc 0 T)) t := by
      rw [caputoDmfd_def]
      exact dmfi_congr Ψ_1mα fun s hs ↦ (hy_eq s ⟨hs.1, hs.2.trans_le ht.2⟩).symm
    rw [hcongr, hcongr_x, hcongr_y]
    exact dmfi_add_of_continuousOn hΨ hx_cont hy_cont ht

/-- **Linearity of $\mathcal{C\;DMFD}$** (Section 3.4): for $x, y \in \mathcal{C}^1([0, T])$,
scalars $a, b \in \mathbb{R}$, and $\Psi_{1-\alpha} \in L^1(0, T)$,
${}^c \mathcal{D}_\Phi^\alpha(a x + b y)(t) = a\,{}^c \mathcal{D}_\Phi^\alpha x(t) +
b\,{}^c \mathcal{D}_\Phi^\alpha y(t)$ for $t \in [0, T]$. -/
theorem caputoDmfd_linear_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ψ_1mα : ℝ → ℝ} {a b T t : ℝ} {x y : ℝ → E}
    (hΨ : IntegrableOn Ψ_1mα (Ioo 0 T))
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (hy : ContDiffOn ℝ 1 y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    caputoDmfd Ψ_1mα (a • x + b • y) t =
      a • caputoDmfd Ψ_1mα x t + b • caputoDmfd Ψ_1mα y t := by
  have ha : ContDiffOn ℝ 1 (a • x) (Icc 0 T) := hx.const_smul a
  have hb : ContDiffOn ℝ 1 (b • y) (Icc 0 T) := hy.const_smul b
  rw [caputoDmfd_add hΨ ha hb ht, caputoDmfd_const_smul, caputoDmfd_const_smul]

/-- **Derivative of constants** (Section 3.4): ${}^c \mathcal{D}_\Phi^\alpha C = 0$. -/
@[simp] theorem caputoDmfd_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ_1mα : ℝ → ℝ) (c : E) (t : ℝ) :
    caputoDmfd Ψ_1mα (fun _ ↦ c) t = 0 := by
  rw [caputoDmfd_def]
  have hd : deriv (fun _ : ℝ ↦ c) = 0 := by ext s; exact deriv_const s c
  rw [hd, dmfi_zero]

/-- **Nonlocal product rule** (Section 3.4): for $x, y \in \mathcal{C}^1([0, T])$ and
$\Psi_{1-\alpha} \in L^1(0, T)$,
${}^c \mathcal{D}_\Phi^\alpha(x y)(t) = \mathcal{I}_\Phi^{1-\alpha}(x' y)(t) +
\mathcal{I}_\Phi^{1-\alpha}(x y')(t)$ for $t \in [0, T]$. -/
theorem caputoDmfd_mul {Ψ_1mα : ℝ → ℝ} {x y : ℝ → ℝ} {T t : ℝ}
    (hΨ : IntegrableOn Ψ_1mα (Ioo 0 T))
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (hy : ContDiffOn ℝ 1 y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    caputoDmfd Ψ_1mα (fun s ↦ x s * y s) t =
      dmfi Ψ_1mα (fun s ↦ deriv x s * y s) t + dmfi Ψ_1mα (fun s ↦ x s * deriv y s) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · have hT : 0 < T := ht0.trans_le ht.2
    obtain ⟨hx_cont, hx_eq, _⟩ := derivWithin_Icc_props hT hx
    obtain ⟨hy_cont, hy_eq, _⟩ := derivWithin_Icc_props hT hy
    have hcongr1 : caputoDmfd Ψ_1mα (fun s ↦ x s * y s) t =
        dmfi Ψ_1mα ((fun s ↦ derivWithin x (Icc 0 T) s * y s) +
          (fun s ↦ x s * derivWithin y (Icc 0 T) s)) t := by
      rw [caputoDmfd_def]
      refine dmfi_congr Ψ_1mα fun s hs ↦ ?_
      have hs_mem : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hdx := differentiableAt_of_contDiffOn_Icc_Ioo hx hs_mem
      have hdy := differentiableAt_of_contDiffOn_Icc_Ioo hy hs_mem
      rw [Pi.add_apply, (hdx.hasDerivAt.fun_mul hdy.hasDerivAt).deriv, ← hx_eq s hs_mem,
        ← hy_eq s hs_mem]
    have hcongr2 : dmfi Ψ_1mα (fun s ↦ deriv x s * y s) t =
        dmfi Ψ_1mα (fun s ↦ derivWithin x (Icc 0 T) s * y s) t :=
      dmfi_congr Ψ_1mα fun s hs ↦ by rw [hx_eq s ⟨hs.1, hs.2.trans_le ht.2⟩]
    have hcongr3 : dmfi Ψ_1mα (fun s ↦ x s * deriv y s) t =
        dmfi Ψ_1mα (fun s ↦ x s * derivWithin y (Icc 0 T) s) t :=
      dmfi_congr Ψ_1mα fun s hs ↦ by rw [hy_eq s ⟨hs.1, hs.2.trans_le ht.2⟩]
    rw [hcongr1, hcongr2, hcongr3]
    exact dmfi_add_of_continuousOn hΨ (hx_cont.mul hy.continuousOn) (hx.continuousOn.mul hy_cont) ht

/-- **Failure of the classical local Leibniz rule** (Remark, Section 3.4): there exist a smooth
positive kernel $\Psi_{1-\alpha}$, smooth functions $x, y$, and $t > 0$ for which
${}^c \mathcal{D}_\Phi^\alpha(xy)(t) \ne x(t)\,{}^c \mathcal{D}_\Phi^\alpha y(t) +
y(t)\,{}^c \mathcal{D}_\Phi^\alpha x(t)$. -/
theorem exists_caputoDmfd_mul_ne :
    ∃ (Ψ_1mα : ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ),
      0 < t ∧ ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧ Continuous Ψ_1mα ∧ (∀ s > 0, 0 < Ψ_1mα s) ∧
        caputoDmfd Ψ_1mα (fun s ↦ x s * y s) t ≠
          x t * caputoDmfd Ψ_1mα y t + y t * caputoDmfd Ψ_1mα x t := by
  refine ⟨fun _ ↦ (1 : ℝ), id, id, 1, zero_lt_one, contDiff_id, contDiff_id,
    continuous_const, fun _ _ ↦ zero_lt_one, ?_⟩
  have hid : caputoDmfd (fun _ : ℝ ↦ (1 : ℝ)) id 1 = 1 := by
    rw [caputoDmfd_def, dmfi_def]
    have hcongr : ∫ s in Ioo (0 : ℝ) 1, (1 : ℝ) • deriv id s = ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp
    rw [hcongr, setIntegral_const]
    simp
  have hsq : caputoDmfd (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ id s * id s) 1 = 1 := by
    rw [caputoDmfd_def, dmfi_def]
    have hcongr : ∫ s in Ioo (0 : ℝ) 1, (1 : ℝ) • deriv (fun s : ℝ ↦ id s * id s) s =
        ∫ s in Ioo (0 : ℝ) 1, (2 : ℝ) * s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hd : HasDerivAt (fun u : ℝ ↦ id u * id u) (1 * s + s * 1) s :=
        (hasDerivAt_id' s).mul (hasDerivAt_id' s)
      rw [smul_eq_mul, one_mul, hd.deriv]
      ring
    rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  rw [hsq, hid]
  simp

/-- **Nonlocal chain rule** (Section 3.4): for $x \in \mathcal{C}^1([0, T])$,
$F \in \mathcal{C}^1(\mathbb{R})$, and $t \in [0, T]$,
${}^c \mathcal{D}_\Phi^\alpha(F \circ x)(t) =
\mathcal{I}_\Phi^{1-\alpha}((F' \circ x) \cdot x')(t)$. -/
theorem caputoDmfd_comp {Ψ_1mα : ℝ → ℝ} {x F : ℝ → ℝ} {T t : ℝ}
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (hF : ContDiff ℝ 1 F) (ht : t ∈ Icc 0 T) :
    caputoDmfd Ψ_1mα (F ∘ x) t = dmfi Ψ_1mα (fun s ↦ deriv F (x s) * deriv x s) t := by
  rw [caputoDmfd_def]
  refine dmfi_congr Ψ_1mα fun s hs ↦ ?_
  have hdF : DifferentiableAt ℝ F (x s) := (hF.differentiable one_ne_zero).differentiableAt
  exact deriv_comp s hdF (differentiableAt_of_contDiffOn_Icc_Ioo hx ⟨hs.1, hs.2.trans_le ht.2⟩)

/-- **Integration by parts formula** (Section 3.4): for $x, y \in \mathcal{C}^1([0, T])$ and
$\Psi_{1-\alpha}$ continuous on $[0, T]$,
$\int_0^T y(t)\,{}^c \mathcal{D}_\Phi^\alpha x(t)\,\mathrm{d}t =
\int_0^T x'(s)\,(\mathcal{I}_{\Phi, T-}^{1-\alpha} y)(s)\,\mathrm{d}s$. -/
theorem integral_mul_caputoDmfd_eq {Ψ_1mα : ℝ → ℝ} {x y : ℝ → ℝ} {T : ℝ}
    (hΨ : ContinuousOn Ψ_1mα (Icc 0 T))
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (hy : ContDiffOn ℝ 1 y (Icc 0 T)) :
    (∫ t in Ioo 0 T, y t * caputoDmfd Ψ_1mα x t) =
      ∫ s in Ioo 0 T, deriv x s * dmfiRight Ψ_1mα T y s := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioo_eq_empty_of_le hT]
  · obtain ⟨hg_cont, hg_eq, _⟩ := derivWithin_Icc_props hT hx
    obtain ⟨Ψext, hΨext, hΨext_eq, CΨ, hCΨ_nn, hΨext_le⟩ :=
      exists_continuous_eqOn_Icc_bound hT.le hΨ
    obtain ⟨yext, hyext, hyext_eq, Cy, hCy_nn, hyext_le⟩ :=
      exists_continuous_eqOn_Icc_bound hT.le hy.continuousOn
    obtain ⟨gext, hgext, hgext_eq, Cg, hCg_nn, hgext_le⟩ :=
      exists_continuous_eqOn_Icc_bound hT.le hg_cont
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let H : ℝ × ℝ → ℝ := S.indicator fun p ↦ yext p.1 * Ψext (p.1 - p.2) * gext p.2
    have hH_meas : AEStronglyMeasurable H (μ.prod μ) := by
      have hcont : Continuous fun p : ℝ × ℝ ↦ yext p.1 * Ψext (p.1 - p.2) * gext p.2 := by
        fun_prop
      exact hcont.aestronglyMeasurable.indicator hS
    have hH_int : IntegrableOn H (Ioo 0 T ×ˢ Ioo 0 T) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      refine Integrable.of_bound hH_meas (Cy * CΨ * Cg) (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ S
      · simp only [H, indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul (hyext_le p.1) (hΨext_le (p.1 - p.2))
          (abs_nonneg _) hCy_nn) (hgext_le p.2) (abs_nonneg _) (mul_nonneg hCy_nn hCΨ_nn)
      · simp only [H, indicator_of_notMem hp, norm_zero]
        positivity
    have hlhs : (∫ t in Ioo 0 T, y t * caputoDmfd Ψ_1mα x t) =
        ∫ t in Ioo 0 T, ∫ s in Ioo 0 T, H (t, s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
      have hslice : ∫ s in Ioo 0 T, H (t, s) =
          ∫ s in Ioo 0 T, (Ioo 0 t).indicator (fun s ↦ y t * (Ψ_1mα (t - s) * deriv x s)) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases hst : s < t
        · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
          simp [H, S, hst, indicator_of_mem hmem, hyext_eq (Ioo_subset_Icc_self ht),
            hΨext_eq ⟨sub_nonneg.mpr hst.le, by linarith [ht.2, hs.1]⟩,
            hgext_eq (Ioo_subset_Icc_self hs), hg_eq s hs, mul_assoc]
        · simp [H, S, hst]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_const_mul, caputoDmfd_def, dmfi_def]
      simp_rw [smul_eq_mul]
    have hrhs : (∫ s in Ioo 0 T, ∫ t in Ioo 0 T, H (t, s)) =
        ∫ s in Ioo 0 T, deriv x s * dmfiRight Ψ_1mα T y s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.1.le
      have hslice : ∫ t in Ioo 0 T, H (t, s) =
          ∫ t in Ioo 0 T, (Ioo s T).indicator (fun t ↦ deriv x s * (Ψ_1mα (t - s) * y t)) t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        by_cases hst : s < t
        · have hmem : t ∈ Ioo s T := ⟨hst, ht.2⟩
          simp [H, S, hst, indicator_of_mem hmem, hyext_eq (Ioo_subset_Icc_self ht),
            hΨext_eq ⟨sub_nonneg.mpr hst.le, by linarith [ht.2, hs.1]⟩,
            hgext_eq (Ioo_subset_Icc_self hs), hg_eq s hs]
          ring
        · simp [H, S, hst]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_const_mul, dmfiRight_def]
      simp_rw [smul_eq_mul]
    rw [hlhs, ← setIntegral_prod H hH_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ H p.swap) hH_int.swap]
    exact hrhs

/-- **Dynamic-memory mean value formula** (Remark, Section 3.4): for $x \in \mathcal{C}^1([a, b])$,
$t \in (a, b]$, $\Psi_{1-\alpha}$ continuous and nonnegative on $[0, b - a]$, and
$\mathcal{I}_{\Phi, a+}^{1-\alpha} 1(t) > 0$, there exists $\xi \in (a, t)$ such that
${}^c \mathcal{D}_{\Phi, a+}^\alpha x(t) =
x'(\xi)\,\mathcal{I}_{\Phi, a+}^{1-\alpha} 1(t)$. -/
theorem exists_caputoDmfdLeft_eq_deriv_mul_dmfiLeft_one {Ψ_1mα : ℝ → ℝ} {x : ℝ → ℝ} {a b t : ℝ}
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (ht : t ∈ Ioc a b)
    (hΨ_cont : ContinuousOn Ψ_1mα (Icc 0 (b - a)))
    (hΨ_nn : ∀ s ∈ Icc 0 (b - a), 0 ≤ Ψ_1mα s)
    (hW_pos : 0 < dmfiLeft Ψ_1mα a (fun _ ↦ (1 : ℝ)) t) :
    ∃ ξ ∈ Ioo a t,
      caputoDmfdLeft Ψ_1mα a x t = deriv x ξ * dmfiLeft Ψ_1mα a (fun _ ↦ (1 : ℝ)) t := by
  have hab : a < b := ht.1.trans_le ht.2
  obtain ⟨hg_cont, hg_eq, _⟩ := derivWithin_Icc_props hab hx
  set g : ℝ → ℝ := derivWithin x (Icc a b)
  set W : ℝ := dmfiLeft Ψ_1mα a (fun _ ↦ (1 : ℝ)) t
  let μ : ℝ := caputoDmfdLeft Ψ_1mα a x t / W
  have hΨ_sub : ContinuousOn (fun s ↦ Ψ_1mα (t - s)) (Icc a t) :=
    hΨ_cont.comp (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩
  have hg_t : ContinuousOn g (Icc a t) := hg_cont.mono (Icc_subset_Icc_right ht.2)
  have hΨ_int : IntegrableOn (fun s ↦ Ψ_1mα (t - s)) (Ioo a t) :=
    (hΨ_sub.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hΨg_int : IntegrableOn (fun s ↦ Ψ_1mα (t - s) * g s) (Ioo a t) :=
    ((hΨ_sub.mul hg_t).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hW_eq : (∫ s in Ioo a t, Ψ_1mα (t - s)) = W := by
    change (∫ s in Ioo a t, Ψ_1mα (t - s)) = dmfiLeft Ψ_1mα a (fun _ ↦ (1 : ℝ)) t
    rw [dmfiLeft_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp
  have hcap_eq : (∫ s in Ioo a t, Ψ_1mα (t - s) * g s) = caputoDmfdLeft Ψ_1mα a x t := by
    rw [caputoDmfdLeft_def, dmfiLeft_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [smul_eq_mul, hg_eq s ⟨hs.1, hs.2.trans_le ht.2⟩]
  have hzero_int : (∫ s in Ioo a t, Ψ_1mα (t - s) * (g s - μ)) = 0 := by
    have hsub_int : (∫ s in Ioo a t, Ψ_1mα (t - s) * (g s - μ)) =
        ∫ s in Ioo a t, (Ψ_1mα (t - s) * g s - μ * Ψ_1mα (t - s)) :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
    rw [hsub_int, integral_sub hΨg_int (hΨ_int.const_mul μ), integral_const_mul,
      hcap_eq, hW_eq, div_mul_cancel₀ _ hW_pos.ne', sub_self]
  have hex : ∃ ξ ∈ Ioo a t, g ξ - μ = 0 := by
    by_contra! hne
    have hconn : IsConnected ((fun s ↦ g s - μ) '' Ioo a t) :=
      (isConnected_Ioo ht.1).image _ ((hg_t.sub continuousOn_const).mono Ioo_subset_Icc_self)
    have h0_nmem : (0 : ℝ) ∉ (fun s ↦ g s - μ) '' Ioo a t := by
      rintro ⟨ξ, hξ, h0⟩; exact hne ξ hξ h0
    have hsign : (∀ s ∈ Ioo a t, 0 < g s - μ) ∨ (∀ s ∈ Ioo a t, g s - μ < 0) := by
      rcases lt_or_gt_of_ne (hne ((a + t) / 2) ⟨by linarith [ht.1], by linarith [ht.1]⟩) with
        hneg | hpos
      · right
        intro s hs
        by_contra! hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact hne s hs heq.symm
        · have hmem0 : (0 : ℝ) ∈ Icc (g ((a + t) / 2) - μ) (g s - μ) := ⟨hneg.le, hgt.le⟩
          have hsub : Icc (g ((a + t) / 2) - μ) (g s - μ) ⊆ (fun u ↦ g u - μ) '' Ioo a t :=
            hconn.isPreconnected.Icc_subset
              ⟨(a + t) / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, rfl⟩ ⟨s, hs, rfl⟩
          exact h0_nmem (hsub hmem0)
      · left
        intro s hs
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hne s hs heq
        · have hmem0 : (0 : ℝ) ∈ Icc (g s - μ) (g ((a + t) / 2) - μ) := ⟨hlt.le, hpos.le⟩
          have hsub : Icc (g s - μ) (g ((a + t) / 2) - μ) ⊆ (fun u ↦ g u - μ) '' Ioo a t :=
            hconn.isPreconnected.Icc_subset ⟨s, hs, rfl⟩
              ⟨(a + t) / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, rfl⟩
          exact h0_nmem (hsub hmem0)
    have hae_zero : ∀ᵐ s ∂(volume.restrict (Ioo a t)), Ψ_1mα (t - s) * (g s - μ) = 0 := by
      rcases hsign with hpos | hneg
      · refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_ (hΨg_int.sub (hΨ_int.const_mul μ) |>.congr
            (Filter.Eventually.of_forall fun s ↦ by dsimp; ring))).mp hzero_int
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact mul_nonneg (hΨ_nn (t - s) ⟨sub_nonneg.mpr hs.2.le, by linarith [hs.1, ht.2]⟩)
          (hpos s hs).le
      · have hzero_neg : (∫ s in Ioo a t, Ψ_1mα (t - s) * -(g s - μ)) = 0 := by
          simp_rw [mul_neg]
          rw [integral_neg, hzero_int, neg_zero]
        have hae := (setIntegral_eq_zero_iff_of_nonneg_ae ?_
            ((hΨg_int.sub (hΨ_int.const_mul μ)).neg.congr
              (Filter.Eventually.of_forall fun s ↦ by dsimp; ring))).mp hzero_neg
        · filter_upwards [hae] with s hs
          simp only [Pi.zero_apply] at hs
          linarith
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact mul_nonneg (hΨ_nn (t - s) ⟨sub_nonneg.mpr hs.2.le, by linarith [hs.1, ht.2]⟩)
            (neg_nonneg.mpr (hneg s hs).le)
    have hW_zero : W = 0 := by
      rw [← hW_eq, setIntegral_eq_zero_iff_of_nonneg_ae ?_ hΨ_int]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_zero] with s hs hprod
        exact (mul_eq_zero.mp hprod).resolve_right (hne s hs)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hΨ_nn (t - s) ⟨sub_nonneg.mpr hs.2.le, by linarith [hs.1, ht.2]⟩
    linarith
  obtain ⟨ξ, hξ, hξ_eq⟩ := hex
  refine ⟨ξ, hξ, ?_⟩
  have hgξ : deriv x ξ = μ := by
    rw [← hg_eq ξ ⟨hξ.1, hξ.2.trans_le ht.2⟩]
    exact sub_eq_zero.mp hξ_eq
  rw [hgξ, div_mul_cancel₀ _ hW_pos.ne']

end FundamentalProperties

/-! ### 3. Power and Polynomial Formulas (Section 3.5) -/

section PowerAndPolynomial

/-- **$\mathcal{C\;DMFD}$ of power functions $(t - a)^b$** (Section 3.5): for $b > 0$ and $a < t$,
${}^c \mathcal{D}_{\Phi, a+}^\alpha (t - a)^b =
b \int_a^t \Psi_{1-\alpha}(t - s)(s - a)^{b - 1}\,\mathrm{d}s$. -/
theorem caputoDmfdLeft_sub_rpow (Ψ_1mα : ℝ → ℝ) {a b t : ℝ} (_hb : 0 < b) (_hat : a < t) :
    caputoDmfdLeft Ψ_1mα a (fun s ↦ (s - a) ^ b) t =
      b * ∫ s in Ioo a t, Ψ_1mα (t - s) * (s - a) ^ (b - 1) := by
  rw [caputoDmfdLeft_def, dmfiLeft_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hd : HasDerivAt (fun u : ℝ ↦ (u - a) ^ b) (1 * b * (s - a) ^ (b - 1)) s :=
    ((hasDerivAt_id' s).sub_const a).rpow_const (p := b) (Or.inl (sub_pos.mpr hs.1).ne')
  rw [smul_eq_mul, hd.deriv]
  ring

/-- **$\mathcal{C\;DMFD}$ of power functions $t^b$ anchored at $0$** (Section 3.5): for $b > 0$
and $0 < t$,
${}^c \mathcal{D}_\Phi^\alpha t^b = b \int_0^t \Psi_{1-\alpha}(t - s) s^{b - 1}\,\mathrm{d}s$. -/
theorem caputoDmfd_rpow (Ψ_1mα : ℝ → ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    caputoDmfd Ψ_1mα (fun s ↦ s ^ b) t =
      b * ∫ s in Ioo 0 t, Ψ_1mα (t - s) * s ^ (b - 1) := by
  have heq : (fun s : ℝ ↦ s ^ b) = fun s : ℝ ↦ (s - 0) ^ b := by ext s; simp
  rw [caputoDmfd_eq_caputoDmfdLeft_zero, heq, caputoDmfdLeft_sub_rpow Ψ_1mα hb ht]
  simp only [sub_zero]

/-- **Classical specialization on $(t - a)^b$** (Remark, Section 3.5): for $\alpha < 1$, $b > 0$,
and $a < t$,
${}^c \mathcal{D}_{a+}^\alpha (t - a)^b =
\frac{\Gamma(b + 1)}{\Gamma(b + 1 - \alpha)} (t - a)^{b - \alpha}$. -/
theorem caputoDmfdLeft_rlKernel_sub_rpow {α a b t : ℝ} (hα1 : α < 1) (hb : 0 < b) (hat : a < t) :
    caputoDmfdLeft (rlKernel (1 - α)) a (fun s ↦ (s - a) ^ b) t =
      Real.Gamma (b + 1) / Real.Gamma (b + 1 - α) * (t - a) ^ (b - α) := by
  rw [caputoDmfdLeft_rlKernel_eq_caputoDeriv, caputoDeriv_sub_rpow hα1 hb hat]

/-- **Classical specialization on $t^b$ anchored at $0$** (Remark, Section 3.5): for $\alpha < 1$,
$b > 0$, and $0 < t$,
${}^c \mathcal{D}^\alpha t^b = \frac{\Gamma(b + 1)}{\Gamma(b + 1 - \alpha)} t^{b - \alpha}$. -/
theorem caputoDmfd_rlKernel_rpow {α b t : ℝ} (hα1 : α < 1) (hb : 0 < b) (ht : 0 < t) :
    caputoDmfd (rlKernel (1 - α)) (fun s ↦ s ^ b) t =
      Real.Gamma (b + 1) / Real.Gamma (b + 1 - α) * t ^ (b - α) := by
  have heq : (fun s : ℝ ↦ s ^ b) = fun s : ℝ ↦ (s - 0) ^ b := by ext s; simp
  rw [caputoDmfd_eq_caputoDmfdLeft_zero, heq, caputoDmfdLeft_rlKernel_sub_rpow hα1 hb ht]
  simp only [sub_zero]

/-- **$\mathcal{C\;DMFD}$ of polynomial functions** (Section 3.5): for
$P_n(t) = \sum_{k=0}^n c_k (t - a)^k$, $a < t$, and $\Psi_{1-\alpha} \in L^1(0, t - a)$,
${}^c \mathcal{D}_{\Phi, a+}^\alpha P_n(t) =
\sum_{k=1}^n k c_k \int_a^t \Psi_{1-\alpha}(t - s)(s - a)^{k - 1}\,\mathrm{d}s$. -/
theorem caputoDmfdLeft_sum_pow {Ψ_1mα : ℝ → ℝ} {c : ℕ → ℝ} {n : ℕ} {a t : ℝ}
    (hΨ : IntegrableOn Ψ_1mα (Ioo 0 (t - a))) (hat : a < t) :
    caputoDmfdLeft Ψ_1mα a (fun s ↦ ∑ k ∈ Finset.range (n + 1), c k * (s - a) ^ k) t =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * c k * ∫ s in Ioo a t, Ψ_1mα (t - s) * (s - a) ^ (k - 1) := by
  have hΨ_shift : IntegrableOn (fun s ↦ Ψ_1mα (t - s)) (Ioo a t) := by
    have hi0 : IntervalIntegrable Ψ_1mα volume 0 (t - a) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hat).le).mpr hΨ
    have hi1 : IntervalIntegrable (fun s ↦ Ψ_1mα (t - s)) volume a t := by
      simpa [sub_self] using (hi0.comp_sub_left t).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp hi1
  have hderiv_sum : ∀ s ∈ Ioo a t,
      deriv (fun u ↦ ∑ k ∈ Finset.range (n + 1), c k * (u - a) ^ k) s =
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * c k * (s - a) ^ (k - 1) := by
    intro s _
    have hd : HasDerivAt (fun u ↦ ∑ k ∈ Finset.range (n + 1), c k * (u - a) ^ k)
        (∑ k ∈ Finset.range (n + 1), c k * ((k : ℝ) * (s - a) ^ (k - 1) * 1)) s := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      exact (((hasDerivAt_id' s).sub_const a).pow k).const_mul (c k)
    rw [hd.deriv, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    symm
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      rw [hsub]
      ring
  rw [caputoDmfdLeft_def, dmfiLeft_def]
  have hcongr : (∫ s in Ioo a t,
      Ψ_1mα (t - s) • deriv (fun u ↦ ∑ k ∈ Finset.range (n + 1), c k * (u - a) ^ k) s) =
      ∫ s in Ioo a t, ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) * c k * (Ψ_1mα (t - s) * (s - a) ^ (k - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul, hderiv_sum s hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_term : ∀ k ∈ Finset.Icc 1 n,
      IntegrableOn (fun s ↦ (k : ℝ) * c k * (Ψ_1mα (t - s) * (s - a) ^ (k - 1))) (Ioo a t) := by
    intro k _
    have hcont_pow : ContinuousOn (fun s ↦ (s - a) ^ (k - 1)) (Icc a t) := by fun_prop
    exact (integrableOn_mul_continuousOn_Ioo hat.le hΨ_shift hcont_pow).const_mul _
  have hsum_int : ∀ S₀ : Finset ℕ, (∀ k ∈ S₀,
      IntegrableOn (fun s ↦ (k : ℝ) * c k * (Ψ_1mα (t - s) * (s - a) ^ (k - 1))) (Ioo a t)) →
      (∫ s in Ioo a t, ∑ k ∈ S₀, (k : ℝ) * c k * (Ψ_1mα (t - s) * (s - a) ^ (k - 1))) =
        ∑ k ∈ S₀, (k : ℝ) * c k * ∫ s in Ioo a t, Ψ_1mα (t - s) * (s - a) ^ (k - 1) := by
    intro S₀ hS₀
    induction S₀ using Finset.induction with
    | empty => simp
    | insert k S hk ih =>
      have hk_int := hS₀ k (Finset.mem_insert_self k S)
      have hS_int : ∀ j ∈ S,
          IntegrableOn (fun s ↦ (j : ℝ) * c j * (Ψ_1mα (t - s) * (s - a) ^ (j - 1))) (Ioo a t) :=
        fun j hj ↦ hS₀ j (Finset.mem_insert_of_mem hj)
      have hsum_integrable : IntegrableOn
          (fun s ↦ ∑ j ∈ S, (j : ℝ) * c j * (Ψ_1mα (t - s) * (s - a) ^ (j - 1))) (Ioo a t) :=
        integrableOn_finset_sum_Ioo S _ a t hS_int
      simp_rw [Finset.sum_insert hk]
      rw [integral_add hk_int hsum_integrable, integral_const_mul, ih hS_int]
  rw [hcongr, hsum_int _ hint_term]

/-- **Classical specialization on polynomial functions** (Remark, Section 3.5): for $\alpha < 1$,
$P_n(t) = \sum_{k=0}^n c_k (t - a)^k$, and $a < t$,
${}^c \mathcal{D}_{a+}^\alpha P_n(t) =
\sum_{k=1}^n c_k \frac{\Gamma(k + 1)}{\Gamma(k + 1 - \alpha)} (t - a)^{k - \alpha}$. -/
theorem caputoDmfdLeft_rlKernel_sum_pow {α a t : ℝ} {c : ℕ → ℝ} {n : ℕ}
    (hα1 : α < 1) (hat : a < t) :
    caputoDmfdLeft (rlKernel (1 - α)) a
        (fun s ↦ ∑ k ∈ Finset.range (n + 1), c k * (s - a) ^ k) t =
      ∑ k ∈ Finset.Icc 1 n,
        c k * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 - α)) *
          (t - a) ^ ((k : ℝ) - α) := by
  have hΨ : IntegrableOn (rlKernel (1 - α)) (Ioo 0 (t - a)) :=
    isAdmissibleDMG_rlKernel.integrableOn (by linarith) (sub_pos.mpr hat)
  rw [caputoDmfdLeft_sum_pow hΨ hat]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hpow := caputoDmfdLeft_sub_rpow (rlKernel (1 - α)) hk_pos hat
  have hrl := caputoDmfdLeft_rlKernel_sub_rpow hα1 hk_pos hat
  have heq_fn : (fun s : ℝ ↦ (s - a) ^ (k : ℝ)) = (fun s : ℝ ↦ (s - a) ^ k) := by
    ext s; exact Real.rpow_natCast (s - a) k
  rw [heq_fn] at hpow hrl
  have hterm : (k : ℝ) * ∫ s in Ioo a t, rlKernel (1 - α) (t - s) * (s - a) ^ (k - 1) =
      Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 - α) * (t - a) ^ ((k : ℝ) - α) := by
    rw [← hrl, hpow]
    refine congrArg ((k : ℝ) * ·) (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_)
    have hsa : 0 ≤ s - a := sub_nonneg.mpr hs.1.le
    rw [← Real.rpow_natCast (s - a) (k - 1), Nat.cast_sub hk1, Nat.cast_one]
  calc (k : ℝ) * c k * ∫ s in Ioo a t, rlKernel (1 - α) (t - s) * (s - a) ^ (k - 1)
      = c k * ((k : ℝ) * ∫ s in Ioo a t, rlKernel (1 - α) (t - s) * (s - a) ^ (k - 1)) := by ring
    _ = c k * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 - α)) *
          (t - a) ^ ((k : ℝ) - α) := by rw [hterm]; ring

end PowerAndPolynomial

end

end Papers.arxiv_2605_26326
