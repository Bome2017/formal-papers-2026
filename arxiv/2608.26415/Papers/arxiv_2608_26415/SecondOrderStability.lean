module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26415.SecondOrderApproximation
public import Papers.arxiv_2608_26415.SubcriticalBranches

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Second-Order Stability Criteria for Canonical Equilibria (`S^d`)

General second-order directional stability and instability criteria for canonical connected-support
equilibria of the aggregation-diffusion free energy on `S^d ⊆ ℝ^(d + 1)`, comparing the minimal
directional Rayleigh quotient `min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))`
against the critical threshold `κ / m`, formalized in Lean under standard Lean axioms.

## Main declarations

* **Instability below the critical Rayleigh threshold**:
  `isUnstable_of_min_calF_lt`.
* **Strict and directional stability above the critical Rayleigh threshold**:
  `isStrictlyStable_of_lt_min_calF`, `isStable_of_lt_min_calF`.
* **Critical-threshold stability for strictly cap-supported equilibria**:
  `isStrictlyStable_of_min_calF_eq_of_strictSupport_of_ne_two`,
  `isStable_of_min_calF_eq_of_strictSupport`, `thm_stability_criteria`.

## Source correspondence

* `main.tex` (`arXiv:2608.26415v1`), Subsection 5.3: Theorem 5.1 (`\label{thm:minF}`, lines
  1746–1769).

## Formalization Notes

* In `arXiv:2608.26415v1`, Theorem 5.1(c) (`main.tex` line 1768) argues that
  when `ρ` is strictly supported, the minimum of `calF` over `𝒜̃` is never achieved in `𝒜`. While
  antipodal multiples `α ψ_{-x₀} ∈ 𝒜` do attain `calF[ψ_{x₀}]` when `calF[ψ_{x₀}] ≤ calF[ψ_{x₁}]`
  (`exists_smul_psiDir_neg_axis_mem_admissibleSet`), Theorem 5.1(c) itself holds unconditionally:
  for `1 < m < 2` or whenever `calF[ψ_{x₁}] < calF[ψ_{x₀}]` the minimum is strictly unattained in
  `𝒜`; for `m = 2` the quadratic expansion is exact; and when `2 < m` with
  `calF[ψ_{x₀}] = calF[ψ_{x₁}] = κ / m`, any `𝒜`-minimizer has `a < 0`, producing a positive
  `O(ε^((2 m - 1) / (m - 1)))` cap-rim contribution that dominates the `O(ε^3)` negative remainder.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Bregman Remainder Calculus and Perturbed Energy Identity -/

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ f' t) : 0 ≤ f T := by
  simpa [hf0] using monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnn t (interior_subset ht)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

private theorem pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo 0 T, 0 < f' t) : 0 < f T := by
  simpa [hf0] using strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hpos t (by rwa [interior_Icc] at ht)) ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT

private theorem integrable_cont_mul {d : ℕ} {f g : UnitSphere d → ℝ}
    (hf : Continuous f) (hg : Integrable g (sphereMeasure d)) :
    Integrable (fun x ↦ f x * g x) (sphereMeasure d) := by
  have : Nonempty (UnitSphere d) := ⟨northPole d⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  change ‖f x * g x‖ ≤ max C 0 * ‖g x‖; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC x (mem_univ x)).trans (le_max_left C 0)) (norm_nonneg _)

private def bregmanRem (m u h : ℝ) : ℝ :=
  (1 / (m - 1)) * ((u + h) ^ m - u ^ m) - (m / (m - 1)) * u ^ (m - 1) * h

private def bregmanQuot (m u a ε : ℝ) : ℝ :=
  bregmanRem m u (ε * a) / ε ^ 2

private theorem bregmanRem_zero_right (m u : ℝ) : bregmanRem m u 0 = 0 := by
  simp [bregmanRem]

private theorem bregmanRem_two (u h : ℝ) : bregmanRem 2 u h = h ^ 2 := by
  simp only [bregmanRem, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_two, Real.rpow_one]; ring

private theorem bregmanRem_pos {m u h : ℝ} (hm : 1 < m) (hu : 0 ≤ u) (huh : 0 ≤ u + h)
    (hh : h ≠ 0) : 0 < bregmanRem m u h := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m / (m - 1) := div_pos (by linarith) hm1
  let s := u + h
  let f : ℝ → ℝ := fun t ↦ (1 / (m - 1)) * (t ^ m - u ^ m) - (m / (m - 1)) * u ^ (m - 1) * (t - u)
  let f' : ℝ → ℝ := fun t ↦ (m / (m - 1)) * (t ^ (m - 1) - u ^ (m - 1))
  have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    ((((Real.hasDerivAt_rpow_const (x := t) (p := m) (Or.inr hm.le)).sub_const
      (u ^ m)).const_mul (1 / (m - 1))).sub (((hasDerivAt_id t).sub_const u).const_mul
      ((m / (m - 1)) * u ^ (m - 1)))).congr_deriv (by simp only [f']; ring)
  have hfu : f u = 0 := by simp [f]
  have heq : bregmanRem m u h = f s := by simp only [bregmanRem, f, s]; ring
  rw [heq]
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have hsu : s < u := by dsimp only [s]; linarith
    have hlt : (-f) s < (-f) u := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s u)
      (fun t _ ↦ (hdf t).neg.continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdf t).neg.hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hm0
          (sub_neg.mpr (Real.rpow_lt_rpow (huh.trans ht.1.le) ht.2 hm1))))
      ⟨le_rfl, hsu.le⟩ ⟨hsu.le, le_rfl⟩ hsu
    change -f s < -f u at hlt; linarith
  · have hus : u < s := by dsimp only [s]; linarith
    have hlt : f u < f s := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc u s)
      (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdf t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact mul_pos hm0 (sub_pos.mpr (Real.rpow_lt_rpow hu ht.1 hm1)))
      ⟨le_rfl, hus.le⟩ ⟨hus.le, le_rfl⟩ hus
    linarith

private theorem bregmanRem_nonneg {m u h : ℝ} (hm : 1 < m) (hu : 0 ≤ u) (huh : 0 ≤ u + h) :
    0 ≤ bregmanRem m u h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [bregmanRem_zero_right]
  · exact (bregmanRem_pos hm hu huh hh).le

private theorem bregmanQuot_nonneg {m u a ε : ℝ} (hm : 1 < m) (hu : 0 ≤ u)
    (huh : 0 ≤ u + ε * a) : 0 ≤ bregmanQuot m u a ε :=
  div_nonneg (bregmanRem_nonneg hm hu huh) (sq_nonneg ε)

private theorem tendsto_bregmanQuot {u m : ℝ} (hu : 0 < u) (hm : 1 < m) (a : ℝ) :
    Tendsto (bregmanQuot m u a) (𝓝[>] 0) (𝓝 ((m / 2) * u ^ (m - 2) * a ^ 2)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let f := fun t ↦ bregmanRem m u (t * a)
  let f' := fun t ↦ (m / (m - 1)) * ((u + t * a) ^ (m - 1) - u ^ (m - 1)) * a
  let g : ℝ → ℝ := fun t ↦ t ^ 2; let g' : ℝ → ℝ := fun t ↦ 2 * t
  have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    (((((hasDerivAt_id t).mul_const a).const_add u).rpow_const (p := m) (Or.inr hm.le)
      |>.sub_const (u ^ m)).const_mul (1 / (m - 1)) |>.sub
      (((hasDerivAt_id t).mul_const a).const_mul ((m / (m - 1)) * u ^ (m - 1)))).congr_deriv
      (by dsimp only [id_eq, f']; field_simp [hm1.ne'])
  have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t :=
    fun t ↦ (hasDerivAt_pow 2 t).congr_deriv (by simp [g'])
  have hslope : Tendsto (fun t ↦ f' t / g' t) (𝓝[>] 0) (𝓝 ((m / 2) * u ^ (m - 2) * a ^ 2)) := by
    have hd_sub : HasDerivAt (fun t : ℝ ↦ (u + t * a) ^ (m - 1)) ((m - 1) * u ^ (m - 2) * a) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add u).rpow_const
        (p := m - 1) (Or.inl (by simp [hu.ne']))).congr_deriv (by
          dsimp only [id_eq]; rw [zero_mul, add_zero, show m - 1 - 1 = m - 2 by ring]; ring)
    have hmul := hd_sub.tendsto_slope_zero_right.const_mul ((m / (2 * (m - 1))) * a)
    rw [show (m / (2 * (m - 1))) * a * ((m - 1) * u ^ (m - 2) * a) =
      (m / 2) * u ^ (m - 2) * a ^ 2 by field_simp [hm1.ne']] at hmul
    refine hmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [f', g', smul_eq_mul, zero_add, zero_mul, add_zero]
    rw [eq_div_iff (mul_ne_zero two_ne_zero ht.ne')]; field_simp [ht.ne', hm1.ne']
  exact HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hdf) (Eventually.of_forall hdg)
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_ne_zero two_ne_zero ht.ne')
    ((hdf 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq
      (by simp [f, bregmanRem]))
    ((hdg 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp [g])) hslope

private def bregmanDomConst (m : ℝ) : ℝ :=
  (m / 2) * max ((1 / 2 : ℝ) ^ (m - 2)) ((3 / 2 : ℝ) ^ (m - 2))

private theorem bregmanQuot_le_of_abs_le {m u a ε : ℝ} (hm : 1 < m) (hu : 0 ≤ u) (ha : |a| ≤ u)
    (hε : ε ∈ Ioc 0 (1 / 2)) :
    bregmanQuot m u a ε ≤ bregmanDomConst m * (u ^ (m - 2) * a ^ 2) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have ha0 : a = 0 := abs_nonpos_iff.mp ha
    simp [ha0, bregmanQuot, bregmanRem_zero_right]
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let C : ℝ := bregmanDomConst m
  let ϕ : ℝ → ℝ := fun s ↦ (1 / (m - 1)) * ((1 + s) ^ m - 1) - (m / (m - 1)) * s
  let ϕ' : ℝ → ℝ := fun s ↦ (m / (m - 1)) * ((1 + s) ^ (m - 1) - 1)
  let ϕ'' : ℝ → ℝ := fun s ↦ m * (1 + s) ^ (m - 2)
  have hdϕ : ∀ s : ℝ, 0 < 1 + s → HasDerivAt ϕ (ϕ' s) s ∧ HasDerivAt ϕ' (ϕ'' s) s :=
    fun s hs ↦ ⟨(((((hasDerivAt_id s).const_add 1).rpow_const (Or.inl hs.ne')).sub_const
        1).const_mul (1 / (m - 1)) |>.sub
        ((hasDerivAt_id s).const_mul (m / (m - 1)))).congr_deriv
        (by dsimp only [id_eq, ϕ']; field_simp [hm1.ne']),
      (((((hasDerivAt_id s).const_add 1).rpow_const (Or.inl hs.ne')).sub_const 1).const_mul
        (m / (m - 1))).congr_deriv (by
          dsimp only [id_eq, ϕ'']; rw [show m - 1 - 1 = m - 2 by ring]; field_simp [hm1.ne'])⟩
  have h2C : ∀ s : ℝ, |s| ≤ 1 / 2 → ϕ'' s ≤ 2 * C := fun s hs ↦ by
    have hs_lu := abs_le.mp hs
    have hy1 : (1 / 2 : ℝ) ≤ 1 + s := by linarith
    have hy2 : 1 + s ≤ (3 / 2 : ℝ) := by linarith
    have hrpow : (1 + s) ^ (m - 2) ≤ max ((1 / 2 : ℝ) ^ (m - 2)) ((3 / 2 : ℝ) ^ (m - 2)) := by
      rcases le_total 0 (m - 2) with h2 | h2
      · exact (Real.rpow_le_rpow (by positivity) hy2 h2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hy1 h2).trans (le_max_left _ _)
    dsimp only [ϕ'', C, bregmanDomConst]
    linarith [mul_le_mul_of_nonneg_left hrpow (by linarith : 0 ≤ m)]
  have hϕ_le : ∀ t : ℝ, |t| ≤ 1 / 2 → ϕ t ≤ C * t ^ 2 := fun t ht ↦ by
    have step (σ : ℝ) (hσ : σ ^ 2 = 1) (hr : ∀ r ∈ Icc 0 |t|, |σ * r| ≤ 1 / 2) :
        ϕ (σ * |t|) ≤ C * |t| ^ 2 := by
      suffices 0 ≤ C * |t| ^ 2 - ϕ (σ * |t|) by linarith
      have hd1 : ∀ r ∈ Icc 0 |t|, HasDerivAt (fun x ↦ C * x ^ 2 - ϕ (σ * x))
          (2 * C * r - σ * ϕ' (σ * r)) r ∧
          HasDerivAt (fun x ↦ 2 * C * x - σ * ϕ' (σ * x))
          (2 * C - ϕ'' (σ * r)) r := fun r hrm ↦ by
        have hpos : 0 < 1 + σ * r := by linarith [(abs_le.mp (hr r hrm)).1]
        obtain ⟨d1, d2⟩ := hdϕ (σ * r) hpos
        exact ⟨(((hasDerivAt_pow 2 r).const_mul C).sub
            (d1.comp r ((hasDerivAt_id r).const_mul σ))).congr_deriv (by ring),
          (((hasDerivAt_id r).const_mul (2 * C)).sub
            ((d2.comp r ((hasDerivAt_id r).const_mul σ)).const_mul σ)).congr_deriv
            (by linear_combination -ϕ'' (σ * r) * hσ)⟩
      exact nonneg_of_hasDerivAt_nonneg (f := fun x ↦ C * x ^ 2 - ϕ (σ * x))
        (abs_nonneg t) (by simp [ϕ]) (fun r hrm ↦ (hd1 r hrm).1) fun r hrm ↦
        nonneg_of_hasDerivAt_nonneg (f := fun x ↦ 2 * C * x - σ * ϕ' (σ * x))
          hrm.1 (by simp [ϕ']) (fun x hx ↦ (hd1 x ⟨hx.1, hx.2.trans hrm.2⟩).2)
          (fun x hx ↦ sub_nonneg.mpr (h2C _ (hr x ⟨hx.1, hx.2.trans hrm.2⟩)))
    rcases le_total 0 t with ht0 | ht0
    · simpa [abs_of_nonneg ht0] using step 1 (by norm_num)
        (fun r hr ↦ by rw [one_mul, abs_of_nonneg hr.1]; exact hr.2.trans ht)
    · simpa [abs_of_nonpos ht0] using step (-1) (by norm_num)
        (fun r hr ↦ by rw [neg_one_mul, abs_neg, abs_of_nonneg hr.1]; exact hr.2.trans ht)
  let t : ℝ := ε * (a / u)
  have ht_abs : |t| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_pos hε.1, abs_of_pos hu_pos]
    exact (mul_le_of_le_one_right hε.1.le ((div_le_one hu_pos).mpr ha)).trans hε.2
  have h1t : 0 ≤ 1 + t := by linarith [(abs_le.mp ht_abs).1]
  have hrem_scale : bregmanRem m u (ε * a) = u ^ m * ϕ t := by
    have hut : u + ε * a = u * (1 + t) := by dsimp only [t]; field_simp [hu_pos.ne']
    have hu_m : u ^ (m - 1) * u = u ^ m := by rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
    have hum1 : u ^ (m - 1) * (ε * a) = u ^ m * t := by
      dsimp only [t]; rw [← hu_m]; field_simp [hu_pos.ne']
    dsimp only [bregmanRem, ϕ]
    rw [hut, Real.mul_rpow hu_pos.le h1t, mul_assoc (m / (m - 1)), hum1]; ring
  have hquad_scale : u ^ m * (C * t ^ 2) = ε ^ 2 * (C * (u ^ (m - 2) * a ^ 2)) := by
    dsimp only [t]
    have hu_pow : u ^ m / u ^ 2 = u ^ (m - 2) := by
      rw [show u ^ 2 = u ^ (2 : ℝ) from (Real.rpow_two u).symm, ← Real.rpow_sub hu_pos]
    calc u ^ m * (C * (ε * (a / u)) ^ 2)
        = ε ^ 2 * (C * ((u ^ m / u ^ 2) * a ^ 2)) := by field_simp [hu_pos.ne']
      _ = ε ^ 2 * (C * (u ^ (m - 2) * a ^ 2)) := by rw [hu_pow]
  rw [bregmanQuot, hrem_scale, div_le_iff₀ (sq_pos_of_pos hε.1), mul_comm _ (ε ^ 2), ← hquad_scale]
  exact mul_le_mul_of_nonneg_left (hϕ_le t ht_abs) (Real.rpow_nonneg hu_pos.le _)

private theorem energy_sub_eq_tsupport_bregmanRem {d : ℕ} {m κ lam ε₀ ε : ℝ} (hm : 1 < m)
    {ρ ψ : UnitSphere d → ℝ} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hψ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ) (hcompl : ∀ x ∉ tsupport ρ, ψ x = 0)
    (hε : ε ∈ Icc 0 ε₀) :
    IntegrableOn (fun x ↦ bregmanRem m (ρ x) (ε * ψ x)) (tsupport ρ) (sphereMeasure d) ∧
      energy d m κ (fun x ↦ ρ x + ε * ψ x) - energy d m κ ρ =
        (∫ x in tsupport ρ, bregmanRem m (ρ x) (ε * ψ x) ∂sphereMeasure d) -
          (κ / 2) * ε ^ 2 * ‖firstMoment d ψ‖ ^ 2 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hfe : IsFiniteEnergyDensity d m ρ := hρ.isFiniteEnergyDensity (by linarith)
  have hadm := hψ.isAdmissiblePerturbation
  have hprob_ε := hadm.isProbDensity_add_mul hfe.isProbDensity hε
  have hint_rpow : Integrable (fun x ↦ (1 / (m - 1)) * ((ρ x + ε * ψ x) ^ m - ρ x ^ m))
      (sphereMeasure d) := ((hψ.integrable_rpow hε).sub hfe.integrable_rpow).const_mul (1 / (m - 1))
  have hint_lin0 : Integrable (fun x ↦ (m / (m - 1)) * ρ x ^ (m - 1) * ψ x) (sphereMeasure d) :=
    integrable_cont_mul (continuous_const.mul (hρ.continuous.rpow_const fun _ ↦ Or.inr hm1.le))
      hadm.integrable
  have hint_lin : Integrable (fun x ↦ (m / (m - 1)) * ρ x ^ (m - 1) * (ε * ψ x))
      (sphereMeasure d) := by
    simpa [mul_left_comm, mul_assoc] using hint_lin0.const_mul ε
  have hint_rem : Integrable (fun x ↦ bregmanRem m (ρ x) (ε * ψ x)) (sphereMeasure d) :=
    hint_rpow.sub hint_lin
  have hfv0 := firstVarExpr_integral_eq_zero_of_ae_compl hm hρ hadm (ae_of_all _ hcompl)
  have hint_in : Integrable (fun x : UnitSphere d ↦ κ * (ψ x * ⟪centerOfMass d ρ, x.1⟫))
      (sphereMeasure d) := (integrable_cont_mul (continuous_const.mul
    (continuous_const.inner continuous_subtype_val)) hadm.integrable).congr
      (ae_of_all _ fun x ↦ by change κ * ⟪centerOfMass d ρ, x.1⟫ * ψ x = _; ring)
  have hlin_eq : ∫ x, (m / (m - 1)) * ρ x ^ (m - 1) * (ε * ψ x) ∂sphereMeasure d =
      ε * (κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫) := by
    have h1 : (∫ x, (m / (m - 1)) * ρ x ^ (m - 1) * ψ x ∂sphereMeasure d) -
        κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫ = 0 := by
      rw [inner_firstMoment_left (centerOfMass d ρ) hadm.integrable, ← integral_const_mul,
        ← integral_sub hint_lin0 hint_in, ← hfv0]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [firstVarExpr_def]; ring)
    rw [show (fun x ↦ (m / (m - 1)) * ρ x ^ (m - 1) * (ε * ψ x)) =
      fun x ↦ ε * ((m / (m - 1)) * ρ x ^ (m - 1) * ψ x) by ext x; ring,
      integral_const_mul, sub_eq_zero.mp h1]
  have hrem_compl : ∀ x ∉ tsupport ρ, bregmanRem m (ρ x) (ε * ψ x) = 0 := fun x hx ↦ by
    rw [hcompl x hx, mul_zero, bregmanRem_zero_right]
  have hcm : centerOfMass d (fun x ↦ ρ x + ε * ψ x) = centerOfMass d ρ + ε • firstMoment d ψ := by
    rw [centerOfMass_def, centerOfMass_def, firstMoment_add hfe.isProbDensity.integrable
      (hadm.integrable.const_mul ε), firstMoment_smul]
  have hsq : ‖centerOfMass d (fun x ↦ ρ x + ε * ψ x)‖ ^ 2 = ‖centerOfMass d ρ‖ ^ 2 +
      2 * ε * ⟪centerOfMass d ρ, firstMoment d ψ⟫ + ε ^ 2 * ‖firstMoment d ψ‖ ^ 2 := by
    rw [hcm, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]; ring
  have hint_diff : (∫ x, ((ρ x + ε * ψ x) ^ m - ρ x ^ m) ∂sphereMeasure d) =
      (∫ x, (ρ x + ε * ψ x) ^ m ∂sphereMeasure d) - ∫ x, ρ x ^ m ∂sphereMeasure d :=
    integral_sub (hψ.integrable_rpow hε) hfe.integrable_rpow
  refine ⟨hint_rem.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hrem_compl,
    show ∫ x, bregmanRem m (ρ x) (ε * ψ x) ∂sphereMeasure d =
      (1 / (m - 1)) * (∫ x, ((ρ x + ε * ψ x) ^ m - ρ x ^ m) ∂sphereMeasure d) -
        ε * (κ * ⟪centerOfMass d ρ, firstMoment d ψ⟫) by
      change ∫ x, ((1 / (m - 1)) * ((ρ x + ε * ψ x) ^ m - ρ x ^ m) -
        (m / (m - 1)) * ρ x ^ (m - 1) * (ε * ψ x)) ∂sphereMeasure d = _
      rw [integral_sub hint_rpow hint_lin, integral_const_mul, hlin_eq],
    hint_diff, energy_eq_entropy_sub_centerOfMass_sq m κ hprob_ε,
    energy_eq_entropy_sub_centerOfMass_sq m κ hfe.isProbDensity, hsq]; ring

private theorem energy_sub_eq_tsupport_bregmanQuot {d : ℕ} {m κ lam ε₀ ε : ℝ} (hm : 1 < m)
    {ρ ψ : UnitSphere d → ℝ} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hψ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ) (hcompl : ∀ x ∉ tsupport ρ, ψ x = 0)
    (hε : ε ∈ Ioc 0 ε₀) :
    IntegrableOn (fun x ↦ bregmanQuot m (ρ x) (ψ x) ε) (tsupport ρ) (sphereMeasure d) ∧
      energy d m κ (fun x ↦ ρ x + ε * ψ x) - energy d m κ ρ =
        ε ^ 2 * ((∫ x in tsupport ρ, bregmanQuot m (ρ x) (ψ x) ε ∂sphereMeasure d) -
          (κ / 2) * ‖firstMoment d ψ‖ ^ 2) := by
  obtain ⟨hint_rem, heq⟩ := energy_sub_eq_tsupport_bregmanRem hm hρ hψ hcompl ⟨hε.1.le, hε.2⟩
  refine ⟨hint_rem.div_const (ε ^ 2), ?_⟩
  rw [heq]
  have hmul : ε ^ 2 * (∫ x in tsupport ρ, bregmanQuot m (ρ x) (ψ x) ε ∂sphereMeasure d) =
      ∫ x in tsupport ρ, bregmanRem m (ρ x) (ε * ψ x) ∂sphereMeasure d := by
    simp only [bregmanQuot]
    rw [integral_div, mul_div_cancel₀ _ (pow_ne_zero 2 hε.1.ne')]
  linarith

/-! ### 2. Instability Below `κ / m` and Fatou Reduction Above `κ / m` -/

/-- If `min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) < κ / m` for a canonical
equilibrium `ρ` aligned along `x₀` with `x₁ ⊥ x₀`, then `ρ` is directionally unstable. -/
theorem isUnstable_of_min_calF_lt {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hlt : min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) < κ / m) :
    IsUnstable d m κ ρ := by
  let P : Set (UnitSphere d → ℝ) := {ψ ∈ admissibleSet d m ρ 1 |
    (∀ x, |ψ x| ≤ ρ x) ∧ IsFiniteEnergyPerturbation d m ρ 1 ψ}
  let M := min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))
  let y : UnitSphere d :=
    if calF d m ρ (psiDir d m ρ x₀) ≤ calF d m ρ (psiDir d m ρ x₁) then x₀ else x₁
  have hseq_P : ∀ n : ℕ, approxPsiSeq d m 1 ρ y n ∈ P := fun n ↦
    ⟨approxPsiSeq_mem_admissibleSet hd hm hκ one_pos hρ hcm y n,
      fun x ↦ by simpa using abs_approxPsiSeq_le hd hm hκ one_pos hρ hcm y n x,
      isFiniteEnergyPerturbation_approxPsiSeq hd hm hκ one_pos hρ hcm y n⟩
  have hbdd : BddBelow (calF d m ρ '' P) :=
    ⟨M, fun _ ⟨_, hψP, h⟩ ↦ h ▸
      min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet hd hm hκ hρ hcm horth hψP.1.1⟩
  have hy_eq : calF d m ρ (psiDir d m ρ y) = M := by
    dsimp only [y, M]; split_ifs with h
    exacts [(min_eq_left h).symm, (min_eq_right (not_le.mp h).le).symm]
  have hinf_le : sInf (calF d m ρ '' P) ≤ M :=
    hy_eq ▸ ge_of_tendsto' (tendsto_calF_approxPsiSeq hd hm hκ one_pos hρ hcm y)
      fun n ↦ csInf_le hbdd ⟨_, hseq_P n, rfl⟩
  obtain ⟨_, ⟨ψ, ⟨hψ_adm, hψ_abs, hψ_fe⟩, rfl⟩, hn_lt⟩ :=
    (csInf_lt_iff hbdd ⟨_, ⟨_, hseq_P 0, rfl⟩⟩).mp (hinf_le.trans_lt hlt)
  let μ_S := (sphereMeasure d).restrict (tsupport ρ)
  have hdom_int : Integrable (fun x ↦ bregmanDomConst m * (ρ x ^ (m - 2) * ψ x ^ 2)) μ_S :=
    hψ_adm.1.2.2.2.1.const_mul (bregmanDomConst m)
  have htend : Tendsto (fun ε : ℝ ↦ ∫ x, bregmanQuot m (ρ x) (ψ x) ε ∂μ_S) (𝓝[>] 0)
      (𝓝 (∫ x, (m / 2) * (ρ x ^ (m - 2) * ψ x ^ 2) ∂μ_S)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ bregmanDomConst m * (ρ x ^ (m - 2) * ψ x ^ 2)) ?_ ?_ hdom_int ?_
    · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
      exact (energy_sub_eq_tsupport_bregmanQuot (κ := κ) hm hρ hψ_fe hψ_adm.1.2.1
        hε).1.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      refine ae_of_all _ fun x ↦ ?_
      have hnn := bregmanQuot_nonneg hm (hρ.isProbDensity.nonneg x)
        (hψ_fe.isAdmissiblePerturbation.add_mul_nonneg hρ.isProbDensity.nonneg
          ⟨hε.1.le, hε.2.trans (by norm_num)⟩ x)
      rw [Real.norm_of_nonneg hnn]
      exact bregmanQuot_le_of_abs_le hm (hρ.isProbDensity.nonneg x) (hψ_abs x) hε
    · filter_upwards [ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm] with x hx
      simpa [mul_assoc] using tendsto_bregmanQuot hx hm (ψ x)
  have hfm_pos : 0 < ‖firstMoment d ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ_adm.1.2.2.2.2)
  have hlim_neg : (∫ x, (m / 2) * (ρ x ^ (m - 2) * ψ x ^ 2) ∂μ_S) -
      (κ / 2) * ‖firstMoment d ψ‖ ^ 2 < 0 := by
    rw [integral_const_mul]
    have hcal : ∫ x, ρ x ^ (m - 2) * ψ x ^ 2 ∂μ_S = calF d m ρ ψ * ‖firstMoment d ψ‖ ^ 2 := by
      dsimp only [μ_S]; rw [calF_def, div_mul_cancel₀ _ hfm_pos.ne']
    rw [hcal]
    have h1 : (m / 2) * calF d m ρ ψ - κ / 2 < 0 := by
      have := mul_lt_mul_of_pos_left hn_lt (show 0 < m / 2 by linarith)
      rw [show (m / 2) * (κ / m) = κ / 2 by field_simp [(by linarith : m ≠ 0)]] at this
      linarith
    nlinarith
  have hev := (htend.sub_const ((κ / 2) * ‖firstMoment d ψ‖ ^ 2)).eventually
    (gt_mem_nhds hlim_neg)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine isUnstable_of_exists_energy_lt (hρ.isFiniteEnergyDensity (by linarith))
    ⟨1, ψ, hψ_fe, min 1 r, ⟨lt_min one_pos hr_pos, min_le_left _ _⟩, fun ε hε ↦ ?_⟩
  have hε_Ioc : ε ∈ Ioc 0 1 := ⟨hε.1, (hε.2.trans_le (min_le_left _ _)).le⟩
  have hdist : dist ε 0 < r := by
    rw [Real.dist_0_eq_abs, abs_of_pos hε.1]; exact hε.2.trans_le (min_le_right _ _)
  have hq_neg : (∫ x in tsupport ρ, bregmanQuot m (ρ x) (ψ x) ε ∂sphereMeasure d) -
      (κ / 2) * ‖firstMoment d ψ‖ ^ 2 < 0 := hr hdist hε.1
  have heq := (energy_sub_eq_tsupport_bregmanQuot (κ := κ) hm hρ hψ_fe hψ_adm.1.2.1 hε_Ioc).2
  linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hε.1) hq_neg]

private theorem indicator_tsupport_perturbation {d : ℕ} {m κ lam ε₀ : ℝ} (hm : 1 < m)
    {ρ ψ : UnitSphere d → ℝ} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hψ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ)
    (hae_compl : ∀ᵐ x ∂sphereMeasure d, x ∉ tsupport ρ → ψ x = 0) :
    let ψ₁ := (tsupport ρ).indicator ψ
    ψ₁ =ᵐ[sphereMeasure d] ψ ∧
      (∀ x ∉ tsupport ρ, ψ₁ x = 0) ∧
      IsFiniteEnergyPerturbation d m ρ ε₀ ψ₁ ∧
      ∀ ε ∈ Icc 0 ε₀,
        energy d m κ (fun x ↦ ρ x + ε * ψ₁ x) = energy d m κ (fun x ↦ ρ x + ε * ψ x) := by
  intro ψ₁
  have hadm := hψ.isAdmissiblePerturbation
  have hfe : IsFiniteEnergyDensity d m ρ := hρ.isFiniteEnergyDensity (by linarith)
  have hae : ψ₁ =ᵐ[sphereMeasure d] ψ := by
    filter_upwards [hae_compl] with x hx
    by_cases hmem : x ∈ tsupport ρ
    · simp [ψ₁, hmem]
    · simp [ψ₁, hmem, hx hmem]
  have hcompl : ∀ x ∉ tsupport ρ, ψ₁ x = 0 := fun x hx ↦ indicator_of_notMem hx ψ
  have hadm₁ : IsAdmissiblePerturbation d ρ ε₀ ψ₁ :=
    ⟨hadm.eps_pos, hadm.integrable.congr hae.symm,
      fun h0 ↦ hadm.not_ae_eq_zero (hae.symm.trans h0),
      (integral_congr_ae hae).trans hadm.integral_eq_zero,
      fun x hx ↦ by simpa [ψ₁, hx] using hadm.le_on_tsupport hx,
      fun x hx ↦ (hcompl x hx).ge⟩
  have hfe₁ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ₁ :=
    ⟨hadm₁, fun ε hε ↦ (hψ.integrable_rpow hε).congr
      (hae.symm.mono fun x hx ↦ by dsimp only; rw [hx])⟩
  refine ⟨hae, hcompl, hfe₁, fun ε hε ↦ ?_⟩
  have hp₁ := hadm₁.isProbDensity_add_mul hfe.isProbDensity hε
  have hp := hadm.isProbDensity_add_mul hfe.isProbDensity hε
  rw [energy_eq_entropy_sub_centerOfMass_sq m κ hp₁, energy_eq_entropy_sub_centerOfMass_sq m κ hp,
    show ∫ x, (ρ x + ε * ψ₁ x) ^ m ∂sphereMeasure d =
        ∫ x, (ρ x + ε * ψ x) ^ m ∂sphereMeasure d from
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx]),
    show centerOfMass d (fun x ↦ ρ x + ε * ψ₁ x) = centerOfMass d (fun x ↦ ρ x + ε * ψ x) from
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])]

private theorem exists_energy_gt_of_admissible_reduction {d : ℕ} (hd : 2 ≤ d)
    {m κ lam ε₀ : ℝ} (hm : 1 < m) (hκ : 0 < κ) {ρ ψ : UnitSphere d → ℝ} {x₀ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (hψ : IsFiniteEnergyPerturbation d m ρ ε₀ ψ)
    (hred : ∀ ψ₁ : UnitSphere d → ℝ, IsFiniteEnergyPerturbation d m ρ ε₀ ψ₁ →
      ψ₁ ∈ admissibleSet d m ρ ε₀ → calF d m ρ ψ₁ ≤ κ / m →
      ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ,
        energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ₁ x)) :
    ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ,
      energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ x) := by
  by_cases hae_compl : ∀ᵐ x ∂sphereMeasure d, x ∉ tsupport ρ → ψ x = 0
  · obtain ⟨_, hcompl₁, hfe₁, hen_eq⟩ := indicator_tsupport_perturbation (κ := κ) hm hρ hψ hae_compl
    set ψ₁ := (tsupport ρ).indicator ψ
    have hadm₁ := hfe₁.isAdmissiblePerturbation
    suffices ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ,
        energy d m κ ρ < energy d m κ (fun x ↦ ρ x + ε * ψ₁ x) by
      obtain ⟨δ, hδ, hlt⟩ := this
      exact ⟨δ, hδ, fun ε hε ↦ by
        rw [← hen_eq ε ⟨hε.1.le, (hε.2.trans_le hδ.2).le⟩]; exact hlt ε hε⟩
    by_cases hfm0 : firstMoment d ψ₁ = 0
    · refine ⟨ε₀, ⟨hadm₁.eps_pos, le_rfl⟩, fun ε hε ↦ ?_⟩
      obtain ⟨hint_rem, heq⟩ :=
        energy_sub_eq_tsupport_bregmanRem (κ := κ) hm hρ hfe₁ hcompl₁ ⟨hε.1.le, hε.2.le⟩
      rw [hfm0, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at heq
      have hnn : ∀ x, 0 ≤ bregmanRem m (ρ x) (ε * ψ₁ x) := fun x ↦
        bregmanRem_nonneg hm (hρ.isProbDensity.nonneg x)
          (hadm₁.add_mul_nonneg hρ.isProbDensity.nonneg ⟨hε.1.le, hε.2.le⟩ x)
      have hpos : 0 < ∫ x in tsupport ρ, bregmanRem m (ρ x) (ε * ψ₁ x) ∂sphereMeasure d := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) hint_rem, pos_iff_ne_zero]
        intro hnull; apply hadm₁.not_ae_eq_zero; rw [EventuallyEq, ae_iff]
        refine measure_mono_null (fun x (hx : ψ₁ x ≠ 0) ↦ ?_) hnull
        have hx_ts : x ∈ tsupport ρ := by by_contra hnot; exact hx (hcompl₁ x hnot)
        exact ⟨(bregmanRem_pos hm (hρ.isProbDensity.nonneg x)
          (hadm₁.add_mul_nonneg hρ.isProbDensity.nonneg ⟨hε.1.le, hε.2.le⟩ x)
          (mul_ne_zero hε.1.ne' hx)).ne', hx_ts⟩
      linarith
    · by_contra hnot; push Not at hnot
      have hex_seq : ∀ n : ℕ, ∃ ε ∈ Ioo 0 (min (ε₀ / 2) (1 / ((n : ℝ) + 1))),
          ∫ x in tsupport ρ, bregmanQuot m (ρ x) (ψ₁ x) ε ∂sphereMeasure d ≤
            (κ / 2) * ‖firstMoment d ψ₁‖ ^ 2 := fun n ↦ by
        have hδn_le : min (ε₀ / 2) (1 / ((n : ℝ) + 1)) ≤ ε₀ :=
          (min_le_left _ _).trans (half_lt_self hadm₁.eps_pos).le
        obtain ⟨ε, hε, hle⟩ := hnot (min (ε₀ / 2) (1 / ((n : ℝ) + 1)))
          ⟨lt_min (half_pos hadm₁.eps_pos) (by positivity), hδn_le⟩
        have hsub := sub_nonpos.mpr hle
        rw [(energy_sub_eq_tsupport_bregmanQuot (κ := κ) hm hρ hfe₁ hcompl₁
          ⟨hε.1, (hε.2.trans_le hδn_le).le⟩).2] at hsub
        exact ⟨ε, hε, by linarith [nonpos_of_mul_nonpos_right hsub (sq_pos_of_pos hε.1)]⟩
      choose εseq hεseq_mem hεseq_le using hex_seq
      have hε_Ioc : ∀ n, εseq n ∈ Ioc 0 ε₀ := fun n ↦ ⟨(hεseq_mem n).1,
        (hεseq_mem n).2.le.trans ((min_le_left _ _).trans (half_lt_self hadm₁.eps_pos).le)⟩
      have hε_lim : Tendsto εseq atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n ↦ (hεseq_mem n).1.le)
          (fun n ↦ (hεseq_mem n).2.le.trans (min_le_right _ _))
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
          Eventually.of_forall fun n ↦ (hεseq_mem n).1⟩
      let μ_S := (sphereMeasure d).restrict (tsupport ρ)
      let B : ℝ := (κ / 2) * ‖firstMoment d ψ₁‖ ^ 2
      have hfm_pos : 0 < ‖firstMoment d ψ₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfm0)
      have hB_pos : 0 < B := mul_pos (half_pos hκ) hfm_pos
      have hq_int : ∀ n, Integrable (fun x ↦ bregmanQuot m (ρ x) (ψ₁ x) (εseq n)) μ_S := fun n ↦
        (energy_sub_eq_tsupport_bregmanQuot (κ := κ) hm hρ hfe₁ hcompl₁ (hε_Ioc n)).1
      have hq_nn : ∀ n x, 0 ≤ bregmanQuot m (ρ x) (ψ₁ x) (εseq n) := fun n x ↦
        bregmanQuot_nonneg hm (hρ.isProbDensity.nonneg x)
          (hadm₁.add_mul_nonneg hρ.isProbDensity.nonneg ⟨(hε_Ioc n).1.le, (hε_Ioc n).2⟩ x)
      have hlint_le : ∀ n,
          ∫⁻ x, ENNReal.ofReal (bregmanQuot m (ρ x) (ψ₁ x) (εseq n)) ∂μ_S ≤ ENNReal.ofReal B :=
        fun n ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hq_int n) (ae_of_all _ (hq_nn n))]
          exact ENNReal.ofReal_le_ofReal (hεseq_le n)
      have hfatou : ∫⁻ x, ENNReal.ofReal ((m / 2) * (ρ x ^ (m - 2) * ψ₁ x ^ 2)) ∂μ_S ≤
          ENNReal.ofReal B :=
        calc ∫⁻ x, ENNReal.ofReal ((m / 2) * (ρ x ^ (m - 2) * ψ₁ x ^ 2)) ∂μ_S
            = ∫⁻ x, liminf (fun n ↦
                ENNReal.ofReal (bregmanQuot m (ρ x) (ψ₁ x) (εseq n))) atTop ∂μ_S := by
              refine lintegral_congr_ae ?_
              filter_upwards [ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm] with x hx
              have ht := (ENNReal.continuous_ofReal.tendsto _).comp
                ((tendsto_bregmanQuot hx hm (ψ₁ x)).comp hε_lim)
              exact (by simpa [mul_assoc] using ht.liminf_eq.symm :
                ENNReal.ofReal ((m / 2) * (ρ x ^ (m - 2) * ψ₁ x ^ 2)) =
                  liminf (ENNReal.ofReal ∘ bregmanQuot m (ρ x) (ψ₁ x) ∘ εseq) atTop)
          _ ≤ liminf (fun n ↦
                ∫⁻ x, ENNReal.ofReal (bregmanQuot m (ρ x) (ψ₁ x) (εseq n)) ∂μ_S) atTop :=
              lintegral_liminf_le' fun n ↦
                (hq_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
          _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall hlint_le)
      have hm2_pos : 0 < m / 2 := by linarith
      have hquad_aesm : AEStronglyMeasurable (fun x ↦ ρ x ^ (m - 2) * ψ₁ x ^ 2) μ_S :=
        ((hρ.continuous.measurable.pow_const (m - 2)).aestronglyMeasurable.mul
          (hadm₁.integrable.aestronglyMeasurable.pow 2)).restrict
      rw [show (fun x ↦ ENNReal.ofReal ((m / 2) * (ρ x ^ (m - 2) * ψ₁ x ^ 2))) =
          fun x ↦ ENNReal.ofReal (m / 2) * ENNReal.ofReal (ρ x ^ (m - 2) * ψ₁ x ^ 2) from
          funext fun _ ↦ ENNReal.ofReal_mul hm2_pos.le,
        lintegral_const_mul'' _ hquad_aesm.aemeasurable.ennreal_ofReal] at hfatou
      have hquad_fin : ∫⁻ x, ENNReal.ofReal (ρ x ^ (m - 2) * ψ₁ x ^ 2) ∂μ_S < ⊤ := by
        by_contra htop; rw [not_lt_top_iff] at htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hm2_pos).ne', top_le_iff] at hfatou
        exact ENNReal.ofReal_ne_top hfatou
      have hquad_int : IntegrableOn (fun x ↦ ρ x ^ (m - 2) * ψ₁ x ^ 2)
          (tsupport ρ) (sphereMeasure d) :=
        ⟨hquad_aesm, hasFiniteIntegral_iff_eNorm.mpr
          ((lintegral_congr fun x ↦ Real.eNorm_eq_ofReal
            (mul_nonneg (Real.rpow_nonneg (hρ.isProbDensity.nonneg x) _)
              (sq_nonneg _))).trans_lt hquad_fin)⟩
      have hψ₁_adm : ψ₁ ∈ admissibleSet d m ρ ε₀ :=
        ⟨⟨hadm₁.integrable, hcompl₁,
          by rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl₁]
             exact hadm₁.integral_eq_zero,
          hquad_int, hfm0⟩, fun x hx ↦ hadm₁.le_on_tsupport hx⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hquad_int
        (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hρ.isProbDensity.nonneg x) _)
          (sq_nonneg _)), ← ENNReal.ofReal_mul hm2_pos.le] at hfatou
      have hineq := (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp hfatou
      have hcalF_le : calF d m ρ ψ₁ ≤ κ / m := by
        rw [calF_def, div_le_div_iff₀ hfm_pos (by linarith)]
        dsimp only [μ_S, B] at hineq; linarith
      obtain ⟨δ, hδ, hlt⟩ := hred ψ₁ hfe₁ hψ₁_adm hcalF_le
      obtain ⟨ε, hε, hle⟩ := hnot δ hδ
      exact (hlt ε hε).not_ge hle
  · exact prop_firstOrder_stability hm hρ hψ hae_compl

/-- If `κ / m < min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))` for a canonical
equilibrium `ρ` aligned along `x₀` with `x₁ ⊥ x₀`, then `ρ` is strictly directionally stable. -/
theorem isStrictlyStable_of_lt_min_calF {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hgt : κ / m < min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))) :
    IsStrictlyStable d m κ ρ := by
  refine ⟨hρ.isFiniteEnergyDensity (by linarith), fun ε₀ ψ hψ ↦
    exists_energy_gt_of_admissible_reduction hd hm hκ hρ hcm hψ fun ψ₁ _ hψ₁_adm hcalF_le ↦ ?_⟩
  exfalso
  linarith [min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet hd hm hκ hρ hcm horth hψ₁_adm.1]

/-- If `κ / m < min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))` for a canonical
equilibrium `ρ` aligned along `x₀` with `x₁ ⊥ x₀`, then `ρ` is directionally stable. -/
theorem isStable_of_lt_min_calF {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hgt : κ / m < min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))) :
    IsStable d m κ ρ :=
  (isStrictlyStable_of_lt_min_calF hd hm hκ hρ hcm horth hgt).isStable

/-! ### 3. Critical Rayleigh Threshold for Strictly Supported Equilibria -/

private theorem strictSupport_params_and_calF {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hstrict : tsupport ρ ≠ univ) :
    ∃ φ ∈ Ioo 0 Real.pi,
      ρ = strictSupportProfile d m κ (capCMNorm d m φ) φ x₀ ∧
      calF d m ρ (psiDir d m ρ x₁) = κ / m ∧
      (calF d m ρ (psiDir d m ρ x₀))⁻¹ - m / κ =
        -(m / ((m - 1) * κ * capCMNorm d m φ *
          (capCMNorm d m φ + Real.cos φ + (d : ℝ) * (m - 1) * capCMNorm d m φ))) *
          bifurcationG d m φ := by
  rcases (canonicalEquilibrium_params_iff hd hm hκ).mp ⟨hρ, hcm⟩ with
    ⟨rfl, _, _⟩ | ⟨η, hη, _, _, _, rfl⟩ | ⟨φ, hφ, hF, _, _, hρ_eq⟩
  · exact (hstrict (tsupport_uniformDensity d)).elim
  · exact (hstrict (tsupport_fullSupportProfile (by omega) hm hκ
      (fullSupportCMNorm_pos d hm hη) hη x₀)).elim
  · let s := capCMNorm d m φ
    have hs : 0 < s := capCMNorm_pos d hm hφ
    obtain ⟨h1, hs_eq⟩ := (strictSupport_consistency_iff (by omega) hm hκ hs hφ).mpr ⟨rfl, hF.symm⟩
    obtain ⟨hB, hC, hAC, hA⟩ := lemma_ABC_strictSupport (by omega) hm hκ hs hφ x₀ h1 hs_eq
    change momentB d m x₀ (strictSupportProfile d m κ s φ x₀) = _ at hB
    change momentC d m x₀ (strictSupportProfile d m κ s φ x₀) = _ at hC
    change momentA d m (strictSupportProfile d m κ s φ x₀) - _ = _ at hAC
    change momentA d m (strictSupportProfile d m κ s φ x₀) = _ at hA
    rw [← hρ_eq] at hB hC hAC hA
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : m ≠ 0 := by linarith
    have hm1_ne : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
    have hD_pos : 0 < s + Real.cos φ + (d : ℝ) * (m - 1) * s :=
      capCMNorm_denom_factor_pos (by omega) hm hφ
    have hsin_ne : Real.sin φ ≠ 0 := (Real.sin_pos_of_mem_Ioo hφ).ne'
    have hsin2 : Real.sin φ ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
    have hA_ne : momentA d m ρ ≠ 0 := (momentA_pos_of_canonicalEquilibrium hd hm hκ hρ hcm).ne'
    have hinv1 := calF_inv_psiDir_ortho hd hm hκ hρ hcm horth
    rw [hAC, show (d : ℝ) * m / κ / (d : ℝ) = m / κ by field_simp [hd_ne]] at hinv1
    have hF1 : calF d m ρ (psiDir d m ρ x₁) = κ / m := by
      rw [← inv_inv (calF d m ρ (psiDir d m ρ x₁)), hinv1, inv_div]
    have hCB : momentC d m x₀ ρ - momentB d m x₀ ρ ^ 2 / momentA d m ρ =
        m / ((m - 1) * κ) - m * Real.cos φ / ((m - 1) * κ * s) -
          m ^ 2 / ((m - 1) ^ 2 * κ ^ 2 * s ^ 2 * momentA d m ρ) := by
      rw [hC, hB]; field_simp [hm1_ne, hκ.ne', hs.ne', hA_ne]; ring
    have hA_fac : 1 / (m - 1) + Real.cos φ / ((m - 1) * s) + (d : ℝ) =
        (s + Real.cos φ + (d : ℝ) * (m - 1) * s) / ((m - 1) * s) := by field_simp [hm1_ne, hs.ne']
    refine ⟨φ, hφ, hρ_eq, hF1, ?_⟩
    have hsin_sq : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq φ
    rw [calF_inv_psiDir_axis hd hm hκ hρ hcm, hCB, hA, hA_fac, bifurcationG_def, hsin_sq]
    change m / ((m - 1) * κ) - m * Real.cos φ / ((m - 1) * κ * s) -
        m ^ 2 / ((m - 1) ^ 2 * κ ^ 2 * s ^ 2 *
          (m / (κ * (1 - Real.cos φ ^ 2)) *
            ((s + Real.cos φ + (d : ℝ) * (m - 1) * s) / ((m - 1) * s)))) - m / κ =
      -(m / ((m - 1) * κ * s * (s + Real.cos φ + (d : ℝ) * (m - 1) * s))) *
        ((1 - Real.cos φ ^ 2) + (Real.cos φ + (m - 2) * s) *
          (s + Real.cos φ + (d : ℝ) * (m - 1) * s))
    generalize s + Real.cos φ + (d : ℝ) * (m - 1) * s = D at hD_pos ⊢
    field_simp [hm1_ne, hm_ne, hκ.ne', hs.ne', hsin_sq ▸ hsin2, hD_pos.ne']
    ring

private theorem isStrictlyStable_of_strictSupport_ortho_lt_axis {d : ℕ} (hd : 2 ≤ d)
    {m κ lam s φ : ℝ} (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hρ_eq : ρ = strictSupportProfile d m κ s φ x₀)
    (hF₁ : calF d m ρ (psiDir d m ρ x₁) = κ / m)
    (hlt : κ / m < calF d m ρ (psiDir d m ρ x₀)) :
    IsStrictlyStable d m κ ρ := by
  refine ⟨hρ.isFiniteEnergyDensity (by linarith), fun ε₀ ψ hψ ↦
    exists_energy_gt_of_admissible_reduction hd hm hκ hρ hcm hψ fun ψ₁ hfe₁ hψ₁_adm hcalF_le ↦ ?_⟩
  exfalso
  have hgt := calF_gt_of_mem_admissibleSet_of_ortho_lt_axis hd hm hκ hs hφ
    hfe₁.isAdmissiblePerturbation.eps_pos hρ hρ_eq horth (hF₁ ▸ hlt) hψ₁_adm
  linarith

private def bregmanRem3 (m u h : ℝ) : ℝ :=
  bregmanRem m u h - (m / 2) * u ^ (m - 2) * h ^ 2

private def phi3 (m t : ℝ) : ℝ :=
  (1 / (m - 1)) * ((1 + t) ^ m - 1) - (m / (m - 1)) * t - (m / 2) * t ^ 2

private def phi3CubeConst (m : ℝ) : ℝ :=
  (m * (m - 2) * max 1 ((1 / 2 : ℝ) ^ (m - 3))) / 6

private theorem bregmanRem3_scale {m u t : ℝ} (hu : 0 < u) (h1t : 0 ≤ 1 + t) :
    bregmanRem3 m u (t * u) = u ^ m * phi3 m t := by
  have hut : u + t * u = u * (1 + t) := by ring
  have hum1 : u ^ (m - 1) * (t * u) = u ^ m * t := by
    rw [show u ^ (m - 1) * (t * u) = (u ^ (m - 1) * u) * t by ring,
      ← Real.rpow_add_one hu.ne', sub_add_cancel]
  have hum2 : u ^ (m - 2) * (t * u) ^ 2 = u ^ m * t ^ 2 := by
    rw [mul_pow, show u ^ (m - 2) * (t ^ 2 * u ^ 2) = (u ^ (m - 2) * u ^ 2) * t ^ 2 by ring,
      show u ^ 2 = u ^ (2 : ℝ) from (Real.rpow_two u).symm, ← Real.rpow_add hu, sub_add_cancel]
  dsimp only [bregmanRem3, bregmanRem, phi3]
  rw [hut, Real.mul_rpow hu.le h1t, mul_assoc (m / (m - 1)), hum1, mul_assoc (m / 2), hum2]; ring

private theorem phi3_estimates {m : ℝ} (hm2 : 2 < m) :
    0 < phi3 m 1 ∧ (∀ t, 1 ≤ t → phi3 m 1 ≤ phi3 m t) ∧ (∀ t, 0 ≤ t → 0 ≤ phi3 m t) ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 2), -phi3CubeConst m * s ^ 3 ≤ phi3 m (-s) := by
  have hm1 : 0 < m - 1 := by linarith
  let p1 : ℝ → ℝ := fun t ↦ (m / (m - 1)) * ((1 + t) ^ (m - 1) - 1) - m * t
  let p2 : ℝ → ℝ := fun t ↦ m * ((1 + t) ^ (m - 2) - 1)
  let p3 : ℝ → ℝ := fun t ↦ m * (m - 2) * (1 + t) ^ (m - 3)
  have hchain : ∀ t : ℝ, 0 < 1 + t → HasDerivAt (phi3 m) (p1 t) t ∧
      HasDerivAt p1 (p2 t) t ∧ HasDerivAt p2 (p3 t) t := fun t ht ↦ by
    have hr (q : ℝ) : HasDerivAt (fun x ↦ (1 + x) ^ q) (q * (1 + t) ^ (q - 1)) t :=
      (((hasDerivAt_id t).const_add 1).rpow_const (Or.inl ht.ne')).congr_deriv (by simp)
    exact ⟨(((((hr m).sub_const 1).const_mul (1 / (m - 1))).sub
        ((hasDerivAt_id t).const_mul (m / (m - 1)))).sub
        ((hasDerivAt_pow 2 t).const_mul (m / 2))).congr_deriv
        (by dsimp only [id_eq, p1]; field_simp [hm1.ne']; ring),
      ((((hr (m - 1)).sub_const 1).const_mul (m / (m - 1))).sub
        ((hasDerivAt_id t).const_mul m)).congr_deriv (by
          dsimp only [id_eq, p2]; rw [show m - 1 - 1 = m - 2 by ring]; field_simp [hm1.ne']),
      (((hr (m - 2)).sub_const 1).const_mul m).congr_deriv (by
        dsimp only [p3]; rw [show m - 2 - 1 = m - 3 by ring]; ring)⟩
  have hp2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ p2 t := fun t ht ↦
    mul_nonneg (by linarith) (sub_nonneg.mpr (Real.one_le_rpow (by linarith) (by linarith)))
  have hp1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ p1 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := p1) ht (by simp [p1])
      (fun x hx ↦ (hchain x (by linarith [hx.1])).2.1) (fun x hx ↦ hp2_nn x hx.1)
  have hp0_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ phi3 m t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := phi3 m) ht (by simp [phi3])
      (fun x hx ↦ (hchain x (by linarith [hx.1])).1) (fun x hx ↦ hp1_nn x hx.1)
  have hp0_one : 0 < phi3 m 1 := by
    have hp2_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < p2 t := fun t ht ↦
      mul_pos (by linarith) (sub_pos.mpr (Real.one_lt_rpow (by linarith [ht.1]) (by linarith)))
    have hp1_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < p1 t := fun t ht ↦
      pos_of_hasDerivAt_pos (f := p1) ht.1 (by simp [p1])
        (fun x hx ↦ (hchain x (by linarith [hx.1])).2.1)
        (fun x hx ↦ hp2_pos x ⟨hx.1, hx.2.trans ht.2⟩)
    exact pos_of_hasDerivAt_pos (f := phi3 m) one_pos (by simp [phi3])
      (fun x hx ↦ (hchain x (by linarith [hx.1])).1) hp1_pos
  have hp0_ge_one : ∀ t : ℝ, 1 ≤ t → phi3 m 1 ≤ phi3 m t := fun t ht ↦
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 t)
      (fun x hx ↦ (hchain x (by linarith [hx.1])).1.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hchain x (by linarith [(interior_subset hx).1])).1.hasDerivWithinAt)
      (fun x hx ↦ hp1_nn x (by linarith [(interior_subset hx).1]))
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  refine ⟨hp0_one, hp0_ge_one, hp0_nn, fun s hs ↦ ?_⟩
  let C : ℝ := phi3CubeConst m
  suffices 0 ≤ C * s ^ 3 + phi3 m (-s) by linarith
  have hd_neg : ∀ x ∈ Icc 0 s,
      HasDerivAt (fun r ↦ C * r ^ 3 + phi3 m (-r)) (3 * C * x ^ 2 - p1 (-x)) x ∧
      HasDerivAt (fun r ↦ 3 * C * r ^ 2 - p1 (-r)) (6 * C * x + p2 (-x)) x ∧
      HasDerivAt (fun r ↦ 6 * C * r + p2 (-r)) (6 * C - p3 (-x)) x := fun x hx ↦ by
    obtain ⟨d1, d2, d3⟩ := hchain (-x) (by linarith [hx.2, hs.2])
    exact ⟨(((hasDerivAt_pow 3 x).const_mul C).add (d1.comp x (hasDerivAt_id x).neg)).congr_deriv
        (by ring),
      (((hasDerivAt_pow 2 x).const_mul (3 * C)).sub (d2.comp x (hasDerivAt_id x).neg)).congr_deriv
        (by ring),
      (((hasDerivAt_id x).const_mul (6 * C)).add (d3.comp x (hasDerivAt_id x).neg)).congr_deriv
        (by ring)⟩
  have h3_nn : ∀ x ∈ Icc 0 s, 0 ≤ 6 * C - p3 (-x) := fun x hx ↦ by
    have hy1 : (1 / 2 : ℝ) ≤ 1 + -x := by linarith [hx.2, hs.2]
    have hy2 : 1 + -x ≤ 1 := by linarith [hx.1]
    have hrpow : (1 + -x) ^ (m - 3) ≤ max 1 ((1 / 2 : ℝ) ^ (m - 3)) := by
      rcases le_total 0 (m - 3) with h3 | h3
      · exact ((Real.rpow_le_rpow (by positivity) hy2 h3).trans_eq (Real.one_rpow _)).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hy1 h3).trans (le_max_right _ _)
    dsimp only [C, phi3CubeConst, p3]
    linarith [mul_le_mul_of_nonneg_left hrpow
      (mul_nonneg (by linarith : 0 ≤ m) (by linarith : 0 ≤ m - 2))]
  exact nonneg_of_hasDerivAt_nonneg (f := fun r ↦ C * r ^ 3 + phi3 m (-r)) hs.1 (by simp [phi3])
    (fun x hx ↦ (hd_neg x hx).1) fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f := fun r ↦ 3 * C * r ^ 2 - p1 (-r)) hx.1 (by simp [p1])
      (fun y hy ↦ (hd_neg y ⟨hy.1, hy.2.trans hx.2⟩).2.1) fun y hy ↦
      nonneg_of_hasDerivAt_nonneg (f := fun r ↦ 6 * C * r + p2 (-r)) hy.1 (by simp [p2])
        (fun z hz ↦ (hd_neg z ⟨hz.1, hz.2.trans (hy.2.trans hx.2)⟩).2.2)
        (fun z hz ↦ h3_nn z ⟨hz.1, hz.2.trans (hy.2.trans hx.2)⟩)

private theorem measure_slice_pos_part_ge {d : ℕ} (hd : 2 ≤ d) (x₀ : UnitSphere d)
    {a c_inv δ_L z_low z_high z₁ z₂ : ℝ} {w_perp : AmbientSpace d}
    (horth_w : ⟪(x₀ : AmbientSpace d), w_perp⟫ = 0)
    (hz : -1 < z_low ∧ z_low ≤ z₁ ∧ z₁ < z₂ ∧ z₂ ≤ z_high ∧ z_high < 1)
    (hlb : ∀ z ∈ Icc z₁ z₂, δ_L ≤ a * (z - c_inv)) :
    let L : UnitSphere d → ℝ := fun x ↦
      a * (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - c_inv) +
        ⟪w_perp, (x : AmbientSpace d)⟫
    let A_plus : Set (UnitSphere d) :=
      {x | ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∈ Icc z₁ z₂ ∧ δ_L ≤ L x}
    let r_min : ℝ := min (1 - z_low ^ 2) (1 - z_high ^ 2)
    MeasurableSet A_plus ∧ 0 < r_min ∧
      (1 / 2) * Metric.unitSphereArea d * r_min ^ (((d : ℝ) - 2) / 2) * (z₂ - z₁) ≤
        (sphereMeasure d).real A_plus := by
  intro L A_plus r_min
  obtain ⟨hz_l1, hz_l2, hz12, hz_h1, hz_h2⟩ := hz
  have hcin : Continuous (fun x : UnitSphere d ↦ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) :=
    continuous_const.inner continuous_subtype_val
  have hL_cont : Continuous L :=
    (continuous_const.mul (hcin.sub continuous_const)).add
      (continuous_const.inner continuous_subtype_val)
  let A : Set (UnitSphere d) := {x | ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∈ Icc z₁ z₂}
  have hA_m : MeasurableSet A :=
    ((isClosed_le continuous_const hcin).inter (isClosed_le hcin continuous_const)).measurableSet
  have hAp_m : MeasurableSet A_plus :=
    (hA_m.inter (isClosed_le continuous_const hL_cont).measurableSet)
  have hr_pos : 0 < r_min := by
    have h1 : z_low ^ 2 < 1 := by
      have hz_l_lt1 : z_low < 1 := lt_of_le_of_lt (hz_l2.trans (hz12.le.trans hz_h1)) hz_h2
      nlinarith
    have h2 : z_high ^ 2 < 1 := by
      have hz_h_gt : -1 < z_high := hz_l1.trans_le (hz_l2.trans (hz12.le.trans hz_h1))
      nlinarith
    exact lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
  have hA_half : (1 / 2) * (sphereMeasure d).real A ≤ (sphereMeasure d).real A_plus := by
    rcases eq_or_ne w_perp 0 with rfl | hw_ne
    · have hsub : A ⊆ A_plus := fun x hx ↦ ⟨hx, by simpa [L] using hlb _ hx⟩
      have hle := measureReal_mono hsub (measure_ne_top (sphereMeasure d) A_plus)
      linarith [measureReal_nonneg (μ := sphereMeasure d) (s := A)]
    · have hnw : 0 < ‖w_perp‖ := norm_pos_iff.mpr hw_ne
      let u : UnitSphere d := ⟨‖w_perp‖⁻¹ • w_perp, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hnw.le,
          inv_mul_cancel₀ hnw.ne']⟩
      let T : UnitSphere d → UnitSphere d := (reflectOrthogonal u).sphereEquiv 1
      have hu_x₀ : ⟪(u : AmbientSpace d), (x₀ : AmbientSpace d)⟫ = 0 := by
        change ⟪‖w_perp‖⁻¹ • w_perp, (x₀ : AmbientSpace d)⟫ = 0
        rw [real_inner_smul_left, real_inner_comm, horth_w, mul_zero]
      have hw_eq : w_perp = ‖w_perp‖ • (u : AmbientSpace d) := by
        simp [u, smul_inv_smul₀ hnw.ne']
      have hRw : reflectOrthogonal u w_perp = -w_perp := by
        conv_lhs => rw [hw_eq]
        rw [map_smul, reflectOrthogonal_apply_self, smul_neg, ← hw_eq]
      have hcov : A ⊆ A_plus ∪ T ⁻¹' A_plus := fun x hx ↦ by
        have hTx₀ : ⟪(x₀ : AmbientSpace d), (T x : AmbientSpace d)⟫ =
            ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ :=
          ((reflectOrthogonal u).inner_map_map _ _).symm.trans (by
            rw [reflectOrthogonal_apply_of_ortho u hu_x₀,
              LinearIsometryEquiv.coe_sphereEquiv_apply, reflectOrthogonal_apply_reflectOrthogonal])
        have hTw : ⟪w_perp, (T x : AmbientSpace d)⟫ = -⟪w_perp, (x : AmbientSpace d)⟫ :=
          ((reflectOrthogonal u).inner_map_map _ _).symm.trans (by
            rw [hRw, LinearIsometryEquiv.coe_sphereEquiv_apply,
              reflectOrthogonal_apply_reflectOrthogonal, inner_neg_left])
        have hsum : 2 * δ_L ≤ L x + L (T x) := by
          dsimp only [L]; rw [hTx₀, hTw]; linarith [hlb _ hx]
        by_cases hLx : δ_L ≤ L x
        · exact Or.inl ⟨hx, hLx⟩
        · exact Or.inr ⟨by rwa [hTx₀], by linarith⟩
      have hmp := (measurePreserving_reflectOrthogonal_sphereEquiv u).measure_preimage
        hAp_m.nullMeasurableSet
      have hle_m : sphereMeasure d A ≤ sphereMeasure d A_plus + sphereMeasure d A_plus :=
        (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hmp]))
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        measure_ne_top _ _⟩) hle_m
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
      simp only [Measure.real_def] at hreal ⊢; linarith
  have hexp_nn : 0 ≤ ((d : ℝ) - 2) / 2 :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) zero_le_two
  let c₀ : ℝ := r_min ^ (((d : ℝ) - 2) / 2)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hr_pos _
  have hlint_eq := lintegral_sphereMeasure_inner (by omega : 1 ≤ d) x₀
    (g := (Icc z₁ z₂).indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator measurableSet_Icc)
  have hlhs : ∫⁻ x : UnitSphere d,
      (Icc z₁ z₂).indicator (1 : ℝ → ℝ≥0∞) ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫
        ∂sphereMeasure d = sphereMeasure d A := by
    rw [← lintegral_indicator_one hA_m]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · have hx' : ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∈ Icc z₁ z₂ := hx
      rw [indicator_of_mem hx', indicator_of_mem hx]; rfl
    · have hx' : ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∉ Icc z₁ z₂ := hx
      rw [indicator_of_notMem hx', indicator_of_notMem hx]
  have hIoo_sub : Ioo z₁ z₂ ⊆ Ioo (-1 : ℝ) 1 := fun z hz ↦
    ⟨(hz_l1.trans_le hz_l2).trans hz.1, hz.2.trans (hz_h1.trans_lt hz_h2)⟩
  have hrhs_ge : ENNReal.ofReal (Metric.unitSphereArea d * c₀ * (z₂ - z₁)) ≤
      sphereMeasure d A := by
    rw [← hlhs, hlint_eq, ENNReal.ofReal_mul (mul_nonneg (Metric.unitSphereArea_nonneg d)
      hc₀_pos.le), ENNReal.ofReal_mul (Metric.unitSphereArea_nonneg d), mul_assoc]
    refine mul_le_mul_right ((lintegral_mono_set hIoo_sub).trans' ?_) _
    have hpt : ∀ z ∈ Ioo z₁ z₂, ENNReal.ofReal c₀ ≤
        ENNReal.ofReal ((1 - z ^ 2) ^ (((d : ℝ) - 2) / 2)) *
          (Icc z₁ z₂).indicator (1 : ℝ → ℝ≥0∞) z := fun z hz ↦ by
      rw [indicator_of_mem (s := Icc z₁ z₂) ⟨hz.1.le, hz.2.le⟩, Pi.one_apply, mul_one]
      have hz_lo : z_low < z := lt_of_le_of_lt hz_l2 hz.1
      have hz_hi : z < z_high := lt_of_lt_of_le hz.2 hz_h1
      have hz_sq : z ^ 2 ≤ max (z_low ^ 2) (z_high ^ 2) := by
        rcases le_total z 0 with hz0 | hz0
        · exact (by nlinarith : z ^ 2 ≤ z_low ^ 2).trans (le_max_left _ _)
        · exact (by nlinarith : z ^ 2 ≤ z_high ^ 2).trans (le_max_right _ _)
      have h1z : r_min ≤ 1 - z ^ 2 := by
        dsimp only [r_min]
        exact (le_min (min_le_left _ _) (min_le_right _ _) : _).trans' (le_refl r_min) |> fun _ ↦
          le_trans (min_le_iff.mpr (by
            rcases max_choice (z_low ^ 2) (z_high ^ 2) with h | h
            · exact Or.inl (by linarith [h])
            · exact Or.inr (by linarith [h]))) (sub_le_sub_left hz_sq (1 : ℝ))
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr_pos.le h1z hexp_nn)
    calc ENNReal.ofReal c₀ * ENNReal.ofReal (z₂ - z₁)
        = ∫⁻ _ in Ioo z₁ z₂, ENNReal.ofReal c₀ := by rw [setLIntegral_const, Real.volume_Ioo]
      _ ≤ ∫⁻ z in Ioo z₁ z₂, ENNReal.ofReal ((1 - z ^ 2) ^ (((d : ℝ) - 2) / 2)) *
            (Icc z₁ z₂).indicator 1 z :=
          setLIntegral_mono ((by fun_prop : Measurable fun z ↦
            ENNReal.ofReal ((1 - z ^ 2) ^ (((d : ℝ) - 2) / 2))).mul
            (measurable_const.indicator measurableSet_Icc)) hpt
  have hA_real_ge : Metric.unitSphereArea d * c₀ * (z₂ - z₁) ≤ (sphereMeasure d).real A := by
    rw [Measure.real_def, ← ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg
      (Metric.unitSphereArea_nonneg d) hc₀_pos.le) (sub_pos.mpr hz12).le)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hrhs_ge
  exact ⟨hAp_m, hr_pos, by linarith⟩

private theorem bregmanRem3_pos_cap_lower {m γ_fac c₁ δ_L ε φ cosx ρx Lx ψ₁x : ℝ}
    (hm2 : 2 < m) (hε : 0 < ε) (hc₁ : 0 < c₁) (hγ : 0 < γ_fac)
    (h1_pos : 0 < phi3 m 1) (hge_1 : ∀ t, 1 ≤ t → phi3 m 1 ≤ phi3 m t)
    (hc₁_le : c₁ ≤ δ_L / (2 * γ_fac))
    (hcos_in : cosx ∈ Icc (Real.cos φ + c₁ * ε) (Real.cos φ + 2 * c₁ * ε))
    (hLx : δ_L ≤ Lx) (hρ_pos : 0 < ρx)
    (hρ_val : ρx = (γ_fac * (cosx - Real.cos φ)) ^ (1 / (m - 1)))
    (hψ_eq : ψ₁x = ρx ^ (2 - m) * Lx) :
    phi3 m 1 * (γ_fac * c₁) ^ (m / (m - 1)) * ε ^ (m / (m - 1)) ≤
      bregmanRem3 m ρx (ε * ψ₁x) := by
  have hm1 : 0 < m - 1 := by linarith
  have hcos_le : Real.cos φ ≤ cosx := by linarith [hcos_in.1, mul_pos hc₁ hε]
  have hρ_m1 : ρx ^ (m - 1) = γ_fac * (cosx - Real.cos φ) := by
    rw [hρ_val, ← Real.rpow_mul (mul_nonneg hγ.le (sub_nonneg.mpr hcos_le)),
      one_div_mul_cancel hm1.ne', Real.rpow_one]
  have h2γc₁ : 2 * γ_fac * c₁ ≤ δ_L := by
    have hmul := mul_le_mul_of_nonneg_left hc₁_le (mul_nonneg zero_le_two hγ.le)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  have hρm1_le : ρx ^ (m - 1) ≤ ε * Lx := by
    rw [hρ_m1]
    have hdiff_le : cosx - Real.cos φ ≤ 2 * c₁ * ε := by linarith [hcos_in.2]
    calc γ_fac * (cosx - Real.cos φ)
        ≤ γ_fac * (2 * c₁ * ε) := mul_le_mul_of_nonneg_left hdiff_le hγ.le
      _ = (2 * γ_fac * c₁) * ε := by ring
      _ ≤ δ_L * ε := mul_le_mul_of_nonneg_right h2γc₁ hε.le
      _ ≤ ε * Lx := by linarith [mul_le_mul_of_nonneg_left hLx hε.le]
  have h1_le_t : 1 ≤ ε * ψ₁x / ρx := by
    rw [one_le_div hρ_pos, hψ_eq]
    have hprod : ρx ^ (m - 1) * ρx ^ (2 - m) = ρx := by
      rw [← Real.rpow_add hρ_pos, show m - 1 + (2 - m) = 1 by ring, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_right hρm1_le (Real.rpow_nonneg hρ_pos.le (2 - m))
    linarith
  have hrem_ge : phi3 m 1 * ρx ^ m ≤ bregmanRem3 m ρx (ε * ψ₁x) := by
    rw [show ε * ψ₁x = (ε * ψ₁x / ρx) * ρx from (div_mul_cancel₀ _ hρ_pos.ne').symm,
      bregmanRem3_scale hρ_pos (by linarith), mul_comm (phi3 m 1)]
    exact mul_le_mul_of_nonneg_left (hge_1 _ h1_le_t) (Real.rpow_nonneg hρ_pos.le _)
  have hc₁ε_le : c₁ * ε ≤ cosx - Real.cos φ := by linarith [hcos_in.1]
  have hγc₁ε_pos : 0 < γ_fac * (c₁ * ε) := mul_pos hγ (mul_pos hc₁ hε)
  have hbase_le : (γ_fac * (c₁ * ε)) ^ (1 / (m - 1)) ≤ ρx := by
    rw [hρ_val]
    exact Real.rpow_le_rpow hγc₁ε_pos.le (mul_le_mul_of_nonneg_left hc₁ε_le hγ.le)
      (one_div_pos.mpr hm1).le
  have hρ_low : (γ_fac * c₁) ^ (m / (m - 1)) * ε ^ (m / (m - 1)) ≤ ρx ^ m := by
    calc (γ_fac * c₁) ^ (m / (m - 1)) * ε ^ (m / (m - 1))
        = (γ_fac * c₁ * ε) ^ (m / (m - 1)) :=
          (Real.mul_rpow (mul_nonneg hγ.le hc₁.le) hε.le).symm
      _ = ((γ_fac * (c₁ * ε)) ^ (1 / (m - 1))) ^ m := by
          rw [mul_assoc, ← Real.rpow_mul hγc₁ε_pos.le, one_div_mul_eq_div]
      _ ≤ ρx ^ m :=
          Real.rpow_le_rpow (Real.rpow_nonneg hγc₁ε_pos.le _) hbase_le (by linarith)
  calc phi3 m 1 * (γ_fac * c₁) ^ (m / (m - 1)) * ε ^ (m / (m - 1))
      = phi3 m 1 * ((γ_fac * c₁) ^ (m / (m - 1)) * ε ^ (m / (m - 1))) := by ring
    _ ≤ phi3 m 1 * ρx ^ m := mul_le_mul_of_nonneg_left hρ_low h1_pos.le
    _ ≤ bregmanRem3 m ρx (ε * ψ₁x) := hrem_ge

private theorem bregmanRem3_general_lower {m ε₀ ε ρx ψ₁x : ℝ} (hm2 : 2 < m) (hε₀ : 0 < ε₀)
    (hε : ε ∈ Ioc 0 (ε₀ / 2)) (hρ_pos : 0 < ρx) (hlow : -((1 / ε₀) * ρx) ≤ ψ₁x)
    (hphi_nn : ∀ t, 0 ≤ t → 0 ≤ phi3 m t)
    (hphi_cube : ∀ s ∈ Icc (0 : ℝ) (1 / 2), -phi3CubeConst m * s ^ 3 ≤ phi3 m (-s)) :
    -(phi3CubeConst m / ε₀ ^ 3 * ε ^ 3 * ρx ^ m) ≤ bregmanRem3 m ρx (ε * ψ₁x) := by
  rcases le_or_gt 0 ψ₁x with hψ_nn | hψ_neg
  · have ht_nn : 0 ≤ ε * ψ₁x / ρx := div_nonneg (mul_nonneg hε.1.le hψ_nn) hρ_pos.le
    have hrem_nn : 0 ≤ bregmanRem3 m ρx (ε * ψ₁x) := by
      rw [show ε * ψ₁x = (ε * ψ₁x / ρx) * ρx from (div_mul_cancel₀ _ hρ_pos.ne').symm,
        bregmanRem3_scale hρ_pos (by linarith)]
      exact mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (hphi_nn _ ht_nn)
    have hC_nn : 0 ≤ phi3CubeConst m := div_nonneg (mul_nonneg
      (mul_nonneg (by linarith) (by linarith)) (zero_le_one.trans (le_max_left _ _))) (by norm_num)
    have hneg_nn : 0 ≤ phi3CubeConst m / ε₀ ^ 3 * ε ^ 3 * ρx ^ m :=
      mul_nonneg (mul_nonneg (div_nonneg hC_nn (pow_nonneg hε₀.le 3)) (pow_nonneg hε.1.le 3))
        (Real.rpow_nonneg hρ_pos.le m)
    linarith
  · let sx : ℝ := -(ε * ψ₁x) / ρx
    have hsx_pos : 0 < sx := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hε.1 hψ_neg)) hρ_pos
    have hsx_le_ratio : sx ≤ ε / ε₀ := by
      have h1 := mul_le_mul_of_nonneg_left hlow hε.1.le
      have h2 : -(ε * ψ₁x) ≤ (ε / ε₀) * ρx := by
        linarith [show ε * -((1 / ε₀) * ρx) = -((ε / ε₀) * ρx) by ring]
      exact (div_le_iff₀ hρ_pos).mpr h2
    have hsx_half : sx ≤ 1 / 2 := hsx_le_ratio.trans ((div_le_iff₀ hε₀).mpr (by linarith [hε.2]))
    have hrem_eq : bregmanRem3 m ρx (ε * ψ₁x) = ρx ^ m * phi3 m (-sx) := by
      have heq_sx : (-sx) * ρx = ε * ψ₁x := by dsimp only [sx]; field_simp [hρ_pos.ne']
      rw [← heq_sx, bregmanRem3_scale hρ_pos (by linarith)]
    have hcube_sx : sx ^ 3 ≤ (ε / ε₀) ^ 3 := pow_le_pow_left₀ hsx_pos.le hsx_le_ratio 3
    have hC_nn : 0 ≤ phi3CubeConst m := div_nonneg (mul_nonneg
      (mul_nonneg (by linarith) (by linarith)) (zero_le_one.trans (le_max_left _ _))) (by norm_num)
    have h1 : -(phi3CubeConst m * (ε / ε₀) ^ 3) ≤ phi3 m (-sx) :=
      (neg_le_neg (mul_le_mul_of_nonneg_left hcube_sx hC_nn)).trans
        (by simpa [neg_mul] using hphi_cube sx ⟨hsx_pos.le, hsx_half⟩)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ_pos.le m)
    rw [← hrem_eq] at h2
    have h3 : ρx ^ m * -(phi3CubeConst m * (ε / ε₀) ^ 3) =
        -(phi3CubeConst m / ε₀ ^ 3 * ε ^ 3 * ρx ^ m) := by rw [div_pow]; ring
    linarith

private theorem isStrictlyStable_of_strictSupport_both_eq {d : ℕ} (hd : 2 ≤ d)
    {m κ lam φ : ℝ} (hm2 : 2 < m) (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hρ_eq : ρ = strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
    (hF₀ : calF d m ρ (psiDir d m ρ x₀) = κ / m)
    (hF₁ : calF d m ρ (psiDir d m ρ x₁) = κ / m) :
    IsStrictlyStable d m κ ρ := by
  have hm : 1 < m := by linarith
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let s := capCMNorm d m φ
  have hs : 0 < s := capCMNorm_pos d hm hφ
  have hfe : IsFiniteEnergyDensity d m ρ := hρ.isFiniteEnergyDensity (by linarith)
  have hφ_Icc : φ ∈ Icc 0 Real.pi := ⟨hφ.1.le, hφ.2.le⟩
  have hts : tsupport ρ = closedCap x₀ φ :=
    hρ_eq ▸ tsupport_strictSupportProfile (by omega) hm hκ hs ⟨hφ.1, hφ.2.le⟩ x₀
  have hcos_gt_neg1 : -1 < Real.cos φ :=
    Real.cos_pi ▸ Real.strictAntiOn_cos hφ_Icc ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
  have hcos_lt_1 : Real.cos φ < 1 :=
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hφ_Icc hφ.1
  let c_inv := momentB d m x₀ ρ / momentA d m ρ
  have hc_gt : Real.cos φ < c_inv :=
    cos_lt_momentB_div_momentA_of_strictSupport hd hm hκ hs hφ hρ hρ_eq
  have hc_center := invPowCenter_of_canonicalEquilibrium hd hm hκ hρ hcm
  obtain ⟨hphi3_1_pos, hphi3_ge_1, hphi3_nn, hphi3_cube⟩ := phi3_estimates hm2
  refine ⟨hfe, fun ε₀ ψ hψ ↦
    exists_energy_gt_of_admissible_reduction hd hm hκ hρ hcm hψ fun ψ₁ hfe₁ hψ₁_adm hcalF_le ↦ ?_⟩
  have hε₀ : 0 < ε₀ := hfe₁.isAdmissiblePerturbation.eps_pos
  have hmin_val : min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) = κ / m := by
    rw [hF₀, hF₁, min_self]
  have hcalF_eq : calF d m ρ ψ₁ = κ / m := le_antisymm hcalF_le
    (hmin_val ▸ min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet hd hm hκ hρ hcm horth hψ₁_adm.1)
  have hmin_ψ₁ : calF d m ρ ψ₁ =
      min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) :=
    hcalF_eq.trans hmin_val.symm
  obtain ⟨hae_eq, horth_w, _, _, _⟩ := eq_of_calF_eq_min hd hm hκ hρ hcm horth hψ₁_adm.1 hmin_ψ₁
  have ha_neg : calF d m ρ (psiDir d m ρ x₀) * ⟪x₀.1, firstMoment d ψ₁⟫ < 0 :=
    neg_coeff_of_mem_admissibleSet_calF_eq_min hd hm hκ hs hφ hε₀ hρ hρ_eq horth hψ₁_adm hmin_ψ₁
  let a : ℝ := calF d m ρ (psiDir d m ρ x₀) * ⟪x₀.1, firstMoment d ψ₁⟫
  let w_perp : AmbientSpace d :=
    calF d m ρ (psiDir d m ρ x₁) • (firstMoment d ψ₁ - ⟪x₀.1, firstMoment d ψ₁⟫ • x₀.1)
  let L : UnitSphere d → ℝ := fun x ↦ a * (⟪x₀.1, x.1⟫ - c_inv) + ⟪w_perp, x.1⟫
  have hae_L : ∀ᵐ x ∂(sphereMeasure d).restrict (tsupport ρ), ψ₁ x = ρ x ^ (2 - m) * L x := by
    filter_upwards [hae_eq] with x hx
    rw [hx]; congr 2; rw [inner_sub_right, hc_center, real_inner_smul_right,
      inner_self_unitSphere, mul_one]
  let gap : ℝ := min (c_inv - Real.cos φ) (1 - Real.cos φ)
  have hgap_pos : 0 < gap := lt_min (sub_pos.mpr hc_gt) (sub_pos.mpr hcos_lt_1)
  let δ_L : ℝ := (-a) * gap / 4
  have hδ_pos : 0 < δ_L := div_pos (mul_pos (neg_pos.mpr ha_neg) hgap_pos) (by norm_num)
  let γ_fac : ℝ := (m - 1) * κ * s / m
  have hγ_pos : 0 < γ_fac := div_pos (mul_pos (mul_pos hm1 hκ) hs) (by linarith)
  let c₁ : ℝ := min (δ_L / (2 * γ_fac)) (gap / 4)
  have hc₁_pos : 0 < c₁ := lt_min (div_pos hδ_pos (by positivity)) (div_pos hgap_pos (by norm_num))
  let z_high : ℝ := (1 + Real.cos φ) / 2
  let r_min : ℝ := min (1 - Real.cos φ ^ 2) (1 - z_high ^ 2)
  have hr_pos : 0 < r_min := by
    have h1 : Real.cos φ ^ 2 < 1 := by nlinarith
    have hz1 : -1 < z_high := by dsimp only [z_high]; linarith
    have hz2 : z_high < 1 := by dsimp only [z_high]; linarith
    exact lt_min (sub_pos.mpr h1) (sub_pos.mpr (by nlinarith))
  let c_meas : ℝ := (1 / 2) * Metric.unitSphereArea d * r_min ^ (((d : ℝ) - 2) / 2) * c₁
  have hc_meas_pos : 0 < c_meas := mul_pos (mul_pos (mul_pos (by norm_num)
    (Metric.unitSphereArea_pos (by omega))) (Real.rpow_pos_of_pos hr_pos _)) hc₁_pos
  let c_pos : ℝ := c_meas * (phi3 m 1 * (γ_fac * c₁) ^ (m / (m - 1)))
  have hc_pos : 0 < c_pos := mul_pos hc_meas_pos
    (mul_pos hphi3_1_pos (Real.rpow_pos_of_pos (mul_pos hγ_pos hc₁_pos) _))
  let C₃ : ℝ := phi3CubeConst m / ε₀ ^ 3
  have hC₃_pos : 0 < C₃ := div_pos (div_pos (mul_pos (mul_pos (by linarith) (by linarith))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) (by norm_num)) (pow_pos hε₀ 3)
  let C_neg : ℝ := max (C₃ * ∫ x in tsupport ρ, ρ x ^ m ∂sphereMeasure d) 1
  have hC_neg_pos : 0 < C_neg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let p : ℝ := (2 * m - 1) / (m - 1)
  have h3p_pos : 0 < 3 - p := by
    dsimp only [p]
    rw [show 3 - (2 * m - 1) / (m - 1) = (m - 2) / (m - 1) by field_simp [hm1.ne']; ring]
    exact div_pos (by linarith) hm1
  let δ : ℝ := min (min (ε₀ / 2) 1) ((c_pos / (2 * C_neg)) ^ (1 / (3 - p)))
  have hδ_mem : δ ∈ Ioc 0 ε₀ :=
    ⟨lt_min (lt_min (half_pos hε₀) one_pos)
      (Real.rpow_pos_of_pos (div_pos hc_pos (by positivity)) _),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (half_lt_self hε₀).le⟩
  refine ⟨δ, hδ_mem, fun ε hε ↦ ?_⟩
  have hε_half : ε ≤ ε₀ / 2 :=
    (hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hε_one : ε ≤ 1 := (hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hε_Icc : ε ∈ Icc 0 ε₀ := ⟨hε.1.le, hε_half.trans (half_lt_self hε₀).le⟩
  obtain ⟨hint_rem, hen_eq⟩ :=
    energy_sub_eq_tsupport_bregmanRem (κ := κ) hm hρ hfe₁ hψ₁_adm.1.2.1 hε_Icc
  have hfm_pos : 0 < ‖firstMoment d ψ₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ₁_adm.1.2.2.2.2)
  have hquad_eq : ∫ x in tsupport ρ, (m / 2) * ρ x ^ (m - 2) * (ε * ψ₁ x) ^ 2 ∂sphereMeasure d =
      (κ / 2) * ε ^ 2 * ‖firstMoment d ψ₁‖ ^ 2 := by
    rw [show (fun x ↦ (m / 2) * ρ x ^ (m - 2) * (ε * ψ₁ x) ^ 2) =
        fun x ↦ ((m / 2) * ε ^ 2) * (ρ x ^ (m - 2) * ψ₁ x ^ 2) by ext x; ring,
      integral_const_mul]
    have h1 := hcalF_eq; rw [calF_def, div_eq_iff hfm_pos.ne'] at h1
    rw [h1]; field_simp [(by linarith : m ≠ 0)]
  have hint_quad : IntegrableOn (fun x ↦ (m / 2) * ρ x ^ (m - 2) * (ε * ψ₁ x) ^ 2)
      (tsupport ρ) (sphereMeasure d) := by
    rw [show (fun x ↦ (m / 2) * ρ x ^ (m - 2) * (ε * ψ₁ x) ^ 2) =
        fun x ↦ ((m / 2) * ε ^ 2) * (ρ x ^ (m - 2) * ψ₁ x ^ 2) by ext x; ring]
    exact hψ₁_adm.1.2.2.2.1.const_mul ((m / 2) * ε ^ 2)
  have hen_rem3 : energy d m κ (fun x ↦ ρ x + ε * ψ₁ x) - energy d m κ ρ =
      ∫ x in tsupport ρ, bregmanRem3 m (ρ x) (ε * ψ₁ x) ∂sphereMeasure d := by
    rw [hen_eq, ← hquad_eq, ← integral_sub hint_rem hint_quad]; rfl
  let z₁ : ℝ := Real.cos φ + c₁ * ε; let z₂ : ℝ := Real.cos φ + 2 * c₁ * ε
  have h2c₁ε_le : 2 * c₁ * ε ≤ gap / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) hε_one hε.1.le
      (by positivity)).trans_eq (by ring)
  have hz_bounds : -1 < Real.cos φ ∧ Real.cos φ ≤ z₁ ∧ z₁ < z₂ ∧ z₂ ≤ z_high ∧ z_high < 1 :=
    ⟨hcos_gt_neg1, by dsimp only [z₁]; linarith [mul_pos hc₁_pos hε.1],
      by dsimp only [z₁, z₂]; linarith [mul_pos hc₁_pos hε.1],
      by dsimp only [z₂, z_high]; linarith [min_le_right (c_inv - Real.cos φ) (1 - Real.cos φ)],
      by dsimp only [z_high]; linarith⟩
  have hlb_L : ∀ z ∈ Icc z₁ z₂, δ_L ≤ a * (z - c_inv) := fun z hz ↦ by
    have hzc : gap / 2 ≤ c_inv - z := by
      have : z ≤ Real.cos φ + gap / 2 := by dsimp only [z₂] at hz; linarith [hz.2]
      linarith [min_le_left (c_inv - Real.cos φ) (1 - Real.cos φ)]
    dsimp only [δ_L]; nlinarith [neg_pos.mpr ha_neg]
  obtain ⟨hAp_m, _, hAp_meas⟩ := measure_slice_pos_part_ge hd x₀ (w_perp := w_perp)
    horth_w hz_bounds hlb_L
  let A_plus : Set (UnitSphere d) := {x | ⟪x₀.1, x.1⟫ ∈ Icc z₁ z₂ ∧ δ_L ≤ L x}
  have hAp_sub : A_plus ⊆ tsupport ρ := fun x hx ↦
    hts.symm ▸ (mem_closedCap_iff_cos_le hφ_Icc).mpr (hz_bounds.2.1.trans hx.1.1)
  let α_pos : ℝ := phi3 m 1 * (γ_fac * c₁) ^ (m / (m - 1)) * ε ^ (m / (m - 1))
  let g_low : UnitSphere d → ℝ := fun x ↦
    A_plus.indicator (fun _ ↦ α_pos) x - C₃ * ε ^ 3 * ρ x ^ m
  have hg_int : IntegrableOn g_low (tsupport ρ) (sphereMeasure d) :=
    ((integrableOn_const (measure_ne_top _ _)).indicator hAp_m).sub
      (hfe.integrable_rpow.integrableOn.const_mul (C₃ * ε ^ 3))
  have hae_low : g_low ≤ᵐ[(sphereMeasure d).restrict (tsupport ρ)]
      fun x ↦ bregmanRem3 m (ρ x) (ε * ψ₁ x) := by
    filter_upwards [ae_pos_on_tsupport_of_canonicalEquilibrium hd hm hκ hρ hcm, hae_L,
      ae_restrict_mem (isClosed_tsupport ρ).measurableSet] with x hx_pos hx_eq hx_ts
    dsimp only [g_low]
    have hgen := bregmanRem3_general_lower hm2 hε₀ ⟨hε.1, hε_half⟩ hx_pos
      (hψ₁_adm.2 x hx_ts) hphi3_nn hphi3_cube
    have hneg_nn : 0 ≤ C₃ * ε ^ 3 * ρ x ^ m :=
      mul_nonneg (mul_nonneg hC₃_pos.le (pow_nonneg hε.1.le 3)) (Real.rpow_nonneg hx_pos.le _)
    by_cases hmem : x ∈ A_plus
    · rw [indicator_of_mem hmem]
      have hcos_le : Real.cos φ ≤ ⟪x₀.1, x.1⟫ := hz_bounds.2.1.trans hmem.1.1
      have hρ_val : ρ x = (γ_fac * (⟪x₀.1, x.1⟫ - Real.cos φ)) ^ (1 / (m - 1)) := by
        rw [hρ_eq, strictSupportProfile_eq_max hm κ s hφ_Icc, max_eq_right (sub_nonneg.mpr hcos_le)]
      have hcap := bregmanRem3_pos_cap_lower hm2 hε.1 hc₁_pos hγ_pos hphi3_1_pos hphi3_ge_1
        (min_le_left _ _) hmem.1 hmem.2 hx_pos hρ_val hx_eq
      linarith
    · rw [indicator_of_notMem hmem, zero_sub]
      exact hgen
  have hint_b3 : IntegrableOn (fun x ↦ bregmanRem3 m (ρ x) (ε * ψ₁ x))
      (tsupport ρ) (sphereMeasure d) := hint_rem.sub hint_quad
  have hint_mono := integral_mono_ae hg_int hint_b3 hae_low
  have hg_val : ∫ x in tsupport ρ, g_low x ∂sphereMeasure d =
      (sphereMeasure d).real A_plus * α_pos -
        (C₃ * ∫ x in tsupport ρ, ρ x ^ m ∂sphereMeasure d) * ε ^ 3 := by
    dsimp only [g_low]
    rw [integral_sub ((integrableOn_const (measure_ne_top _ _)).indicator hAp_m)
      (hfe.integrable_rpow.integrableOn.const_mul (C₃ * ε ^ 3)),
      setIntegral_indicator hAp_m, inter_eq_right.mpr hAp_sub, setIntegral_const, smul_eq_mul,
      integral_const_mul]; ring
  have hpos_part : c_pos * ε ^ p ≤ (sphereMeasure d).real A_plus * α_pos := by
    have hz_diff : z₂ - z₁ = c₁ * ε := by dsimp only [z₁, z₂]; ring
    rw [hz_diff, ← mul_assoc] at hAp_meas
    have hε_pow : ε * ε ^ (m / (m - 1)) = ε ^ p := by
      nth_rw 1 [← Real.rpow_one ε]
      rw [← Real.rpow_add hε.1]; congr 1; dsimp only [p]; field_simp [hm1.ne']; ring
    have hα_nn : 0 ≤ α_pos :=
      mul_nonneg (mul_nonneg hphi3_1_pos.le (Real.rpow_nonneg (mul_nonneg hγ_pos.le hc₁_pos.le) _))
        (Real.rpow_nonneg hε.1.le _)
    calc c_pos * ε ^ p
        = (c_meas * ε) * α_pos := by dsimp only [c_pos, α_pos]; rw [← hε_pow]; ring
      _ ≤ (sphereMeasure d).real A_plus * α_pos :=
          mul_le_mul_of_nonneg_right hAp_meas hα_nn
  have hneg_part : (C₃ * ∫ x in tsupport ρ, ρ x ^ m ∂sphereMeasure d) * ε ^ 3 ≤ C_neg * ε ^ 3 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε.1.le 3)
  have hε_lt_rpow : ε < (c_pos / (2 * C_neg)) ^ (1 / (3 - p)) :=
    hε.2.trans_le (min_le_right _ _)
  have hε3p_lt : C_neg * ε ^ (3 - p) < c_pos := by
    have hr := Real.rpow_lt_rpow hε.1.le hε_lt_rpow h3p_pos
    rw [← Real.rpow_mul (div_nonneg hc_pos.le (by positivity)),
      one_div_mul_cancel h3p_pos.ne', Real.rpow_one] at hr
    have hmul := mul_lt_mul_of_pos_left hr hC_neg_pos
    have hhalf : C_neg * (c_pos / (2 * C_neg)) = c_pos / 2 := by field_simp [hC_neg_pos.ne']
    linarith
  have hε3_split : ε ^ 3 = ε ^ p * ε ^ (3 - p) := by
    rw [← Real.rpow_add hε.1, add_sub_cancel, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hdiff_pos : 0 < c_pos * ε ^ p - C_neg * ε ^ 3 := by
    rw [hε3_split, show c_pos * ε ^ p - C_neg * (ε ^ p * ε ^ (3 - p)) =
      ε ^ p * (c_pos - C_neg * ε ^ (3 - p)) by ring]
    exact mul_pos (Real.rpow_pos_of_pos hε.1 _) (sub_pos.mpr hε3p_lt)
  rw [← sub_pos, hen_rem3]; linarith

/-- When `m ≠ 2`, any strictly supported canonical equilibrium (`tsupport ρ ≠ univ`) satisfying
`min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) = κ / m` is strictly
directionally stable. -/
theorem isStrictlyStable_of_min_calF_eq_of_strictSupport_of_ne_two {d : ℕ} (hd : 2 ≤ d)
    {m κ lam : ℝ} (hm : 1 < m) (hm_ne : m ≠ 2) (hκ : 0 < κ) {ρ : UnitSphere d → ℝ}
    {x₀ x₁ : UnitSphere d} (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hstrict : tsupport ρ ≠ univ)
    (heq : min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) = κ / m) :
    IsStrictlyStable d m κ ρ := by
  obtain ⟨φ, hφ, hρ_eq, hF₁, hF₀_sub⟩ :=
    strictSupport_params_and_calF hd hm hκ hρ hcm horth hstrict
  let s := capCMNorm d m φ
  have hs : 0 < s := capCMNorm_pos d hm hφ
  rcases lt_or_gt_of_ne hm_ne with hm_lt2 | hm_gt2
  · have hG_pos := bifurcationG_pos_of_lt_two (d := d) (by omega) hm hm_lt2 hφ
    have hD_pos := capCMNorm_denom_factor_pos (d := d) (by omega) hm hφ
    have hfac_pos : 0 < m / ((m - 1) * κ * s * (s + Real.cos φ + (d : ℝ) * (m - 1) * s)) :=
      div_pos (by linarith) (mul_pos (mul_pos (mul_pos (sub_pos.mpr hm) hκ) hs) hD_pos)
    have hinv_lt : (calF d m ρ (psiDir d m ρ x₀))⁻¹ < m / κ := by
      dsimp only [s] at hfac_pos
      linarith [hF₀_sub, mul_pos hfac_pos hG_pos]
    have hF₀_gt : κ / m < calF d m ρ (psiDir d m ρ x₀) := by
      have := inv_strictAnti₀ (inv_pos.mpr (calF_psiDir_pos hd hm hκ hρ hcm x₀)) hinv_lt
      rwa [inv_inv, inv_div] at this
    exact isStrictlyStable_of_strictSupport_ortho_lt_axis hd hm hκ hs hφ hρ hcm horth hρ_eq
      hF₁ hF₀_gt
  · have hF₀_ge : κ / m ≤ calF d m ρ (psiDir d m ρ x₀) := by
      rw [← heq]; exact min_le_left _ _
    rcases eq_or_lt_of_le hF₀_ge with hF₀_eq | hF₀_gt
    · exact isStrictlyStable_of_strictSupport_both_eq hd hm_gt2 hκ hφ hρ hcm horth hρ_eq
        hF₀_eq.symm hF₁
    · exact isStrictlyStable_of_strictSupport_ortho_lt_axis hd hm hκ hs hφ hρ hcm horth hρ_eq
        hF₁ hF₀_gt

/-- Any strictly supported canonical equilibrium (`tsupport ρ ≠ univ`) satisfying
`min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) = κ / m` is directionally
stable across all `1 < m`. -/
theorem isStable_of_min_calF_eq_of_strictSupport {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0)
    (hstrict : tsupport ρ ≠ univ)
    (heq : min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) = κ / m) :
    IsStable d m κ ρ := by
  rcases ne_or_eq m 2 with hm_ne | rfl
  · exact (isStrictlyStable_of_min_calF_eq_of_strictSupport_of_ne_two hd hm hm_ne hκ hρ hcm horth
      hstrict heq).isStable
  · refine ⟨hρ.isFiniteEnergyDensity (by norm_num), fun ε₀ ψ hψ ↦ ?_⟩
    by_cases hae_compl : ∀ᵐ x ∂sphereMeasure d, x ∉ tsupport ρ → ψ x = 0
    · obtain ⟨_, hcompl₁, hfe₁, hen_eq⟩ :=
        indicator_tsupport_perturbation (κ := κ) hm hρ hψ hae_compl
      set ψ₁ := (tsupport ρ).indicator ψ
      have hadm₁ := hfe₁.isAdmissiblePerturbation
      have hint_rem₀ := (energy_sub_eq_tsupport_bregmanRem (κ := κ) hm hρ hfe₁ hcompl₁
        ⟨hadm₁.eps_pos.le, le_rfl⟩).1
      simp_rw [bregmanRem_two, mul_pow] at hint_rem₀
      have hsq_int : IntegrableOn (fun x ↦ ψ₁ x ^ 2) (tsupport ρ) (sphereMeasure d) := by
        rw [show (fun x ↦ ψ₁ x ^ 2) = fun x ↦ (ε₀ ^ 2)⁻¹ * (ε₀ ^ 2 * ψ₁ x ^ 2) by
          ext x; field_simp [hadm₁.eps_pos.ne']]
        exact hint_rem₀.const_mul _
      refine ⟨ε₀, ⟨hadm₁.eps_pos, le_rfl⟩, fun ε hε ↦ ?_⟩
      rw [← hen_eq ε ⟨hε.1.le, hε.2.le⟩, ← sub_nonneg,
        (energy_sub_eq_tsupport_bregmanRem (κ := κ) hm hρ hfe₁ hcompl₁ ⟨hε.1.le, hε.2.le⟩).2]
      simp_rw [bregmanRem_two, mul_pow]
      rw [integral_const_mul]
      by_cases hfm0 : firstMoment d ψ₁ = 0
      · rw [hfm0, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
        exact mul_nonneg (sq_nonneg ε) (integral_nonneg fun _ ↦ sq_nonneg _)
      · have hquad_int : IntegrableOn (fun x ↦ ρ x ^ ((2 : ℝ) - 2) * ψ₁ x ^ 2)
            (tsupport ρ) (sphereMeasure d) := by
          simpa [sub_self, Real.rpow_zero] using hsq_int
        have hψ₁_tilde : ψ₁ ∈ tildeAdmissibleSet d 2 ρ :=
          ⟨hadm₁.integrable, hcompl₁,
            by rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl₁]
               exact hadm₁.integral_eq_zero,
            hquad_int, hfm0⟩
        have hge := heq ▸
          min_calF_psiDir_le_calF_of_mem_tildeAdmissibleSet hd hm hκ hρ hcm horth hψ₁_tilde
        have hfm_pos : 0 < ‖firstMoment d ψ₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfm0)
        rw [calF_def, le_div_iff₀ hfm_pos] at hge
        simp only [sub_self, Real.rpow_zero, one_mul] at hge
        nlinarith [sq_nonneg ε]
    · obtain ⟨δ, hδ, hlt⟩ := prop_firstOrder_stability hm hρ hψ hae_compl
      exact ⟨δ, hδ, fun ε hε ↦ (hlt ε hε).le⟩

/-- Combined second-order directional stability and instability criteria for canonical equilibria in
terms of `min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁))` and `κ / m`. -/
theorem thm_stability_criteria {d : ℕ} (hd : 2 ≤ d) {m κ lam : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    {ρ : UnitSphere d → ℝ} {x₀ x₁ : UnitSphere d}
    (hρ : IsCanonicalEquilibrium d m κ ρ lam)
    (hcm : centerOfMass d ρ = ‖centerOfMass d ρ‖ • (x₀ : AmbientSpace d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    (min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) < κ / m →
      IsUnstable d m κ ρ) ∧
    (κ / m < min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) →
      IsStable d m κ ρ) ∧
    (min (calF d m ρ (psiDir d m ρ x₀)) (calF d m ρ (psiDir d m ρ x₁)) = κ / m →
      tsupport ρ ≠ univ → IsStable d m κ ρ) :=
  ⟨isUnstable_of_min_calF_lt hd hm hκ hρ hcm horth,
   isStable_of_lt_min_calF hd hm hκ hρ hcm horth,
   fun heq hstrict ↦ isStable_of_min_calF_eq_of_strictSupport hd hm hκ hρ hcm horth hstrict heq⟩

end Papers.arxiv_2608_26415
