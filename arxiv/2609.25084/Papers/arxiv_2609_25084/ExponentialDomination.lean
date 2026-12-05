module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.PoissonDomination
public import Papers.arxiv_2609_25084.ShiftedDyadicApproximation
public import Papers.arxiv_2609_25084.StationaryMarkovChain

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Exponential Poisson Domination and Stationary Moments

Formalizes Lemma 2.2 (`\label{lem:domination}`) of Shmalo (`arXiv:2609.25084v1`): for bounded
nonnegative service requirements `0 ≤ B ≤ B_max` under the stability condition `ε M b₁ < 1`, the
dominating homogeneous Poisson workload `V̂` has a finite exponential moment (`E[exp(s' V̂)] < ∞`
for small `s' > 0`), all polynomial moments of `V̂` and of the retained Cox workload `V(t)` are
finite uniformly in the modulation speed `c`, and `V(t)` and `F(ct) V(t)` are stationary when `F`
is strict-sense stationary.

## Main declarations

* `Papers.«arxiv-2609.25084».laplaceExponent`,
  `Papers.«arxiv-2609.25084».exists_pos_laplaceExponent_lt_zero`.
* `Papers.«arxiv-2609.25084».prob_fullWorkload_gt_le_exp`,
  `Papers.«arxiv-2609.25084».integrable_exp_fullWorkload` (`\label{lem:domination}`).
* `Papers.«arxiv-2609.25084».integrable_fullWorkload_pow`,
  `Papers.«arxiv-2609.25084».integrable_retainedWorkload_pow`.
* `Papers.«arxiv-2609.25084».retainedWorkload_identDistrib_shift`,
  `Papers.«arxiv-2609.25084».integral_mul_retainedWorkload_eq`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_25084

public section

/-! ### 1. Laplace exponent and negative-drift parameter selection -/

section LaplaceExponent

/-- Compound Poisson drift-compensated Laplace exponent `ψ(s) = ρ (E[e^{sB}] - 1) - s`. -/
noncomputable def laplaceExponent (ν_B : Measure ℝ) (ρ s : ℝ) : ℝ :=
  ρ * ((∫ b, Real.exp (s * b) ∂ν_B) - 1) - s

private lemma exp_le_one_add_add_two_sq {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at hexp_neg
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos x).le
    rwa [inv_mul_cancel₀ (Real.exp_pos x).ne'] at h
  have hpoly : (1 - x) * (1 + x + 2 * x ^ 2) = 1 + x ^ 2 * (1 - 2 * x) := by ring
  have hge1 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
    rw [hpoly]; nlinarith
  exact le_of_mul_le_mul_left (hmul.trans hge1) h1x

/-- Under `0 ≤ ρ` and `ρ b₁ < 1` for a bounded nonnegative service law `ν_B` supported on
`[0, B_max]`, there exists `s > 0` with `laplaceExponent ν_B ρ s < 0`. -/
theorem exists_pos_laplaceExponent_lt_zero {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hstab : ρ * (∫ b, b ∂ν_B) < 1) :
    ∃ s : ℝ, 0 < s ∧ laplaceExponent ν_B ρ s < 0 := by
  set b₁ : ℝ := ∫ b, b ∂ν_B
  set s : ℝ := min (1 / (2 * B_max)) ((1 - ρ * b₁) / (4 * (ρ * B_max ^ 2 + 1)))
  have hs_pos : 0 < s := by
    refine lt_min (by positivity) ?_
    exact div_pos (sub_pos.mpr hstab) (by positivity)
  refine ⟨s, hs_pos, ?_⟩
  have hs_le1 : s ≤ 1 / (2 * B_max) := min_le_left _ _
  have hs_le2 : s ≤ (1 - ρ * b₁) / (4 * (ρ * B_max ^ 2 + 1)) := min_le_right _ _
  have hint_exp : Integrable (fun b : ℝ ↦ Real.exp (s * b)) ν_B := by
    refine Integrable.of_bound
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      (Real.exp (s * B_max)) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb.2 hs_pos.le)
  have hint_b : Integrable (fun b : ℝ ↦ b) ν_B := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B_max ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hint_rhs : Integrable (fun b : ℝ ↦ 1 + s * b + 2 * s ^ 2 * B_max ^ 2) ν_B :=
    ((integrable_const (1 : ℝ)).add (hint_b.const_mul s)).add
      (integrable_const (2 * s ^ 2 * B_max ^ 2))
  have hae_le : (fun b : ℝ ↦ Real.exp (s * b)) ≤ᵐ[ν_B]
      fun b : ℝ ↦ 1 + s * b + 2 * s ^ 2 * B_max ^ 2 := by
    filter_upwards [hB_supp] with b hb
    have hsb1 : s * b ≤ 1 / 2 := by
      calc s * b ≤ (1 / (2 * B_max)) * B_max :=
            mul_le_mul hs_le1 hb.2 hb.1 (by positivity)
        _ = 1 / 2 := by field_simp [hB_pos.ne']
    calc Real.exp (s * b) ≤ 1 + s * b + 2 * (s * b) ^ 2 :=
          exp_le_one_add_add_two_sq hsb1
      _ ≤ 1 + s * b + 2 * s ^ 2 * B_max ^ 2 := by
          have hb_sq : b ^ 2 ≤ B_max ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg hb.1, abs_of_nonneg hB_pos.le]; exact hb.2)
          nlinarith [sq_nonneg s]
  have hint_le : (∫ b, Real.exp (s * b) ∂ν_B) ≤ 1 + s * b₁ + 2 * s ^ 2 * B_max ^ 2 := by
    calc (∫ b, Real.exp (s * b) ∂ν_B)
        ≤ ∫ b, (1 + s * b + 2 * s ^ 2 * B_max ^ 2) ∂ν_B :=
          MeasureTheory.integral_mono_ae hint_exp hint_rhs hae_le
      _ = (∫ _ : ℝ, (1 : ℝ) ∂ν_B) + (∫ b, s * b ∂ν_B) +
            ∫ _ : ℝ, 2 * s ^ 2 * B_max ^ 2 ∂ν_B := by
          have h1 : Integrable (fun b : ℝ ↦ 1 + s * b) ν_B :=
            (integrable_const (1 : ℝ)).add (hint_b.const_mul s)
          rw [integral_add h1 (integrable_const _),
            integral_add (integrable_const (1 : ℝ)) (hint_b.const_mul s)]
      _ = 1 + s * b₁ + 2 * s ^ 2 * B_max ^ 2 := by
          rw [integral_const_mul]; simp [b₁]
  unfold laplaceExponent
  have hden_pos : 0 < 4 * (ρ * B_max ^ 2 + 1) := by positivity
  have hs_quad : 2 * ρ * B_max ^ 2 * s ≤ (1 - ρ * b₁) / 2 := by
    have h1 : s * (4 * (ρ * B_max ^ 2 + 1)) ≤ 1 - ρ * b₁ :=
      (le_div_iff₀ hden_pos).mp hs_le2
    nlinarith [sq_nonneg B_max]
  calc ρ * ((∫ b, Real.exp (s * b) ∂ν_B) - 1) - s
      ≤ ρ * ((1 + s * b₁ + 2 * s ^ 2 * B_max ^ 2) - 1) - s := by gcongr
    _ = s * (ρ * b₁ - 1 + 2 * ρ * B_max ^ 2 * s) := by ring
    _ ≤ s * (ρ * b₁ - 1 + (1 - ρ * b₁) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
    _ = -(s * (1 - ρ * b₁) / 2) := by ring
    _ < 0 := by
        have : 0 < s * (1 - ρ * b₁) / 2 := by
          have : 0 < 1 - ρ * b₁ := sub_pos.mpr hstab
          positivity
        linarith

end LaplaceExponent

/-! ### 2. Compound Poisson exponential moments and maximal tail bound (`\label{lem:domination}`) -/

section CompoundPoissonMaximal

private lemma ennrealWorkIoc_sum_dirac {n : ℕ} {x : ℕ → ℝ × ℝ} {a b : ℝ}
    (hx : ∀ i ∈ Finset.range n, (x i).1 ∈ Set.Ioc a b ∧ 0 ≤ (x i).2) :
    ennrealWorkIoc (∑ i ∈ Finset.range n, Measure.dirac (x i)) a b =
      ENNReal.ofReal (∑ i ∈ Finset.range n, (x i).2) := by
  induction n with
  | zero =>
    simp [ennrealWorkIoc_apply]
  | succ n ih =>
    have hx' : ∀ i ∈ Finset.range n, (x i).1 ∈ Set.Ioc a b ∧ 0 ≤ (x i).2 :=
      fun i hi ↦ hx i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    rw [Finset.sum_range_succ, ennrealWorkIoc_apply, Measure.restrict_add, lintegral_add_measure,
      ← ennrealWorkIoc_apply, ih hx', Finset.sum_range_succ,
      ENNReal.ofReal_add (Finset.sum_nonneg fun i hi ↦ (hx' i hi).2)
        (hx n (Finset.self_mem_range_succ n)).2]
    congr 1
    have hmeas_ind : Measurable
        ((Set.Ioc a b ×ˢ (Set.univ : Set ℝ)).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)) :=
      (ENNReal.measurable_ofReal.comp (measurable_snd (α := ℝ) (β := ℝ))).indicator
        (measurableSet_Ioc.prod MeasurableSet.univ)
    rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
      lintegral_dirac' (x n) hmeas_ind]
    have hmem : x n ∈ Set.Ioc a b ×ˢ Set.univ :=
      ⟨(hx n (Finset.self_mem_range_succ n)).1, Set.mem_univ _⟩
    rw [Set.indicator_of_mem hmem]

private lemma lintegral_exp_sum_infinitePi {Q : Measure (ℝ × ℝ)} [IsProbabilityMeasure Q]
    {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hQ_snd : Q.map Prod.snd = ν_B)
    {a b B_max : ℝ}
    (hQ_supp : ∀ᵐ p ∂Q, p.1 ∈ Set.Ioc a b ∧ p.2 ∈ Set.Icc (0 : ℝ) B_max)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∫⁻ x : ℕ → ℝ × ℝ,
      ENNReal.ofReal (Real.exp (s * workIoc (∑ i ∈ Finset.range n, Measure.dirac (x i)) a b))
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
    ENNReal.ofReal ((∫ z, Real.exp (s * z) ∂ν_B) ^ n) := by
  have hint_exp_B : Integrable (fun z : ℝ ↦ Real.exp (s * z)) ν_B := by
    have hν_supp : ∀ᵐ z ∂ν_B, z ∈ Set.Icc (0 : ℝ) B_max := by
      rw [← hQ_snd]
      exact (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mpr
        (by filter_upwards [hQ_supp] with p hp using hp.2)
    refine Integrable.of_bound
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      (Real.exp (s * B_max)) ?_
    filter_upwards [hν_supp] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 hs)
  have hint_exp_Q : ∫ p, Real.exp (s * p.2) ∂Q = ∫ z, Real.exp (s * z) ∂ν_B := by
    rw [← hQ_snd, integral_map measurable_snd.aemeasurable
      (by fun_prop : Measurable fun z : ℝ ↦ Real.exp (s * z)).aestronglyMeasurable]
  let P_pi := Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hae_pi : ∀ᵐ x ∂P_pi,
      ∀ i : ℕ, (x i).1 ∈ Set.Ioc a b ∧ (x i).2 ∈ Set.Icc (0 : ℝ) B_max := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).quasiMeasurePreserving.ae
      hQ_supp
  have hae_eq : (fun x : ℕ → ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (s * workIoc (∑ i ∈ Finset.range n, Measure.dirac (x i)) a b)))
      =ᵐ[P_pi] fun x : ℕ → ℝ × ℝ ↦
      ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (s * (x i).2)) := by
    filter_upwards [hae_pi] with x hx
    rw [workIoc_apply, ennrealWorkIoc_sum_dirac (fun i _ ↦ ⟨(hx i).1, (hx i).2.1⟩),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ (hx i).2.1),
      Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
  rw [lintegral_congr_ae hae_eq]
  have hm_f (i : ℕ) : Measurable fun x : ℕ → ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (s * (x i).2)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_snd (α := ℝ) (β := ℝ)).comp (measurable_pi_apply i))))
  have hindep : iIndepFun (fun i (x : ℕ → ℝ × ℝ) ↦
      ENNReal.ofReal (Real.exp (s * (x i).2))) P_pi :=
    (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
      (fun (_ : ℕ) (p : ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp (s * p.2)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (measurable_snd (α := ℝ) (β := ℝ)))))
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
    (Finset.range n) _ hindep hm_f]
  have hterm_int (i : ℕ) :
      (∫⁻ x : ℕ → ℝ × ℝ, ENNReal.ofReal (Real.exp (s * (x i).2)) ∂P_pi) =
        ENNReal.ofReal (∫ z, Real.exp (s * z) ∂ν_B) := by
    let f0 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (s * p.2))
    have hm0 : Measurable f0 :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (measurable_snd (α := ℝ) (β := ℝ))))
    change (∫⁻ x : ℕ → ℝ × ℝ, f0 (x i) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) = _
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).lintegral_comp hm0]
    have hint_Q0 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (s * p.2)) Q :=
      (integrable_map_measure
        (by fun_prop : Measurable fun z : ℝ ↦ Real.exp (s * z)).aestronglyMeasurable
        measurable_snd.aemeasurable).mp (hQ_snd.symm ▸ hint_exp_B)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Q0 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hint_exp_Q]
  simp_rw [hterm_int, Finset.prod_const, Finset.card_range,
    ← ENNReal.ofReal_pow (integral_nonneg fun z ↦ (Real.exp_pos _).le)]

/-- Exact exponential Laplace transform of `workIoc (N ω) a b` for any Poisson random measure `N`
with intensity `ρ • (volume × ν_B)`. -/
private lemma lintegral_exp_workIoc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal ρ • (volume.prod ν_B)))
    {B_max : ℝ} (_hB_max : 0 ≤ B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {a b : ℝ} (hab : a ≤ b) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * workIoc (N ω) a b)) ∂P =
      ENNReal.ofReal (Real.exp ((b - a) * ρ * ((∫ z, Real.exp (s * z) ∂ν_B) - 1))) := by
  let I : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.univ
  have hI : MeasurableSet I := measurableSet_Ioc.prod MeasurableSet.univ
  let Λ : Measure (ℝ × ℝ) := ENNReal.ofReal ρ • (volume.prod ν_B)
  let Λ_I : Measure (ℝ × ℝ) := Λ.restrict I
  have hΛ_I_univ : Λ_I Set.univ = ENNReal.ofReal (ρ * (b - a)) := by
    rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul, Measure.prod_prod,
      measure_univ, mul_one, Real.volume_Ioc, ENNReal.ofReal_mul hρ]
  have hfin_Λ_I : IsFiniteMeasure Λ_I :=
    ⟨by rw [hΛ_I_univ]; exact ENNReal.ofReal_lt_top⟩
  have hN_I : TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (N ω).restrict I) Λ_I :=
    hN.restrict hI
  have hfin_prm : TauCeti.Probability.IsPoissonRandomMeasure Λ_I.finitePoissonLawOf id Λ_I :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      (fun f hf ↦ Measure.laplaceFunctional_finitePoissonLawOf Λ_I hf)
  have hmap_law : P.map (fun ω ↦ (N ω).restrict I) = Λ_I.finitePoissonLawOf := by
    simpa using hN_I.map_eq hfin_prm
  have hwork_restrict : ∀ ξ : Measure (ℝ × ℝ), workIoc (ξ.restrict I) a b = workIoc ξ a b := by
    intro ξ
    rw [workIoc_apply, workIoc_apply, ennrealWorkIoc_apply, ennrealWorkIoc_apply,
      Measure.restrict_restrict hI, Set.inter_self]
  have hm_g : Measurable fun ξ : Measure (ℝ × ℝ) ↦
      ENNReal.ofReal (Real.exp (s * workIoc ξ a b)) := by
    have heq_w : (fun ξ : Measure (ℝ × ℝ) ↦ workIoc ξ a b) =
        fun ξ ↦ (∫⁻ p, I.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.2) p ∂ξ).toReal := by
      ext ξ; rw [workIoc_apply, ennrealWorkIoc_apply, lintegral_indicator hI]
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
    rw [heq_w]
    exact ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp (measurable_snd (α := ℝ) (β := ℝ))).indicator hI))
  have hlhs : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * workIoc (N ω) a b)) ∂P =
      ∫⁻ ξ, ENNReal.ofReal (Real.exp (s * workIoc ξ a b)) ∂Λ_I.finitePoissonLawOf := by
    simp_rw [← hwork_restrict (N _)]
    rw [← lintegral_map hm_g hN_I.measurable, hmap_law]
  rw [hlhs]
  by_cases hr0 : ρ * (b - a) = 0
  · have hΛ0 : Λ_I = 0 := by
      rw [← Measure.measure_univ_eq_zero, hΛ_I_univ, hr0, ENNReal.ofReal_zero]
    rw [hΛ0, Measure.finitePoissonLawOf_zero, lintegral_dirac' _ hm_g]
    have h0 : workIoc (0 : Measure (ℝ × ℝ)) a b = 0 := by
      rw [workIoc_apply, ennrealWorkIoc_apply]; simp
    rw [h0, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    have hexp0 : (b - a) * ρ * ((∫ z, Real.exp (s * z) ∂ν_B) - 1) = 0 := by
      calc (b - a) * ρ * ((∫ z, Real.exp (s * z) ∂ν_B) - 1)
          = (ρ * (b - a)) * ((∫ z, Real.exp (s * z) ∂ν_B) - 1) := by ring
        _ = 0 := by rw [hr0, zero_mul]
    rw [hexp0, Real.exp_zero, ENNReal.ofReal_one]
  · have hr_pos : 0 < ρ * (b - a) :=
      lt_of_le_of_ne (mul_nonneg hρ (sub_nonneg.mpr hab)) (Ne.symm hr0)
    set r : ℝ≥0 := (ρ * (b - a)).toNNReal
    have hr_coe : (r : ℝ) = ρ * (b - a) := Real.coe_toNNReal _ hr_pos.le
    have hΛ_univ_eq : Λ_I Set.univ = (r : ℝ≥0∞) := by
      rw [hΛ_I_univ, ← hr_coe, ENNReal.ofReal_coe_nnreal]
    let Q : Measure (ℝ × ℝ) := (Λ_I Set.univ)⁻¹ • Λ_I
    have hQ_prob : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, hΛ_univ_eq, ENNReal.inv_mul_cancel]
      · exact ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hr_pos).ne'
      · exact ENNReal.coe_ne_top
    have hQ_snd : Q.map Prod.snd = ν_B := by
      ext E hE
      rw [Measure.map_apply measurable_snd hE, smul_apply, smul_eq_mul, hΛ_univ_eq,
        Measure.restrict_apply (measurable_snd hE)]
      have hinter : Prod.snd ⁻¹' E ∩ I = Set.Ioc a b ×ˢ E := by
        ext ⟨t, z⟩; simp [I, and_comm]
      rw [hinter, smul_apply, smul_eq_mul, Measure.prod_prod, Real.volume_Ioc,
        ← ENNReal.ofReal_coe_nnreal, hr_coe,
        ← mul_assoc (ENNReal.ofReal ρ) (ENNReal.ofReal (b - a)),
        ← ENNReal.ofReal_mul hρ, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
        one_mul]
    have hQ_supp : ∀ᵐ p ∂Q, p.1 ∈ Set.Ioc a b ∧ p.2 ∈ Set.Icc (0 : ℝ) B_max := by
      have h1 : ∀ᵐ p ∂Q, p.1 ∈ Set.Ioc a b := by
        rw [ae_iff, smul_apply, smul_eq_mul]
        have hpre_meas : MeasurableSet (Prod.fst ⁻¹' (Set.Ioc a b)ᶜ : Set (ℝ × ℝ)) :=
          measurableSet_Ioc.compl.preimage measurable_fst
        change (Λ_I Set.univ)⁻¹ * (Λ.restrict I) (Prod.fst ⁻¹' (Set.Ioc a b)ᶜ) = 0
        rw [Measure.restrict_apply hpre_meas]
        have hemp : Prod.fst ⁻¹' (Set.Ioc a b)ᶜ ∩ I = ∅ := by
          ext ⟨t, z⟩; simp [I]
        rw [hemp, measure_empty, mul_zero]
      have h2 : ∀ᵐ p ∂Q, p.2 ∈ Set.Icc (0 : ℝ) B_max := by
        rw [ae_iff]
        change Q (Prod.snd ⁻¹' (Set.Icc (0 : ℝ) B_max)ᶜ) = 0
        rw [← Measure.map_apply measurable_snd measurableSet_Icc.compl, hQ_snd]
        exact ae_iff.mp hB_supp
      filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩
    have hQ_eq : Q = (r : ℝ≥0∞)⁻¹ • Λ_I := by
      simp [Q, hΛ_univ_eq]
    rw [Measure.finitePoissonLawOf_def, hΛ_univ_eq, ENNReal.toNNReal_coe, ← hQ_eq,
      TauCeti.Probability.lintegral_finitePoissonLaw r Q hm_g]
    simp_rw [lintegral_exp_sum_infinitePi hQ_snd hQ_supp hs]
    set m : ℝ := ∫ z, Real.exp (s * z) ∂ν_B
    have hm_nn : 0 ≤ m := integral_nonneg fun z ↦ (Real.exp_pos _).le
    rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun n ↦ pow_nonneg hm_nn n) r
      (TauCeti.Probability.hasSum_pow_poissonMeasure r m)]
    congr 1; rw [hr_coe]; ring_nf

end CompoundPoissonMaximal

/-! ### 3. Supermartingale maximal inequality and exponential tail bound -/

section TailBound

private lemma discrete_supermartingale_max_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ k ∈ Finset.Icc 1 K, Measurable (Y k))
    (hY_indep : iIndepFun Y P)
    {s : ℝ} (hs : 0 < s)
    (hY_mgf : ∀ k ∈ Finset.Icc 1 K,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y k ω)) ∂P) ≤ 1)
    {x : ℝ} :
    P {ω | ∃ k ∈ Finset.Icc 1 K, x < ∑ j ∈ Finset.Icc 1 k, Y j ω} ≤
      ENNReal.ofReal (Real.exp (-s * x)) := by
  classical
  let Y₀ (j : ℕ) (ω : Ω) : ℝ := if j ∈ Finset.Icc 1 K then Y j ω else 0
  have hY₀_meas (j : ℕ) : Measurable (Y₀ j) := by
    dsimp [Y₀]
    split_ifs with hj
    · exact hY_meas j hj
    · exact measurable_const
  have hY₀_indep : iIndepFun Y₀ P := by
    have heq : Y₀ = fun j ↦ (fun y ↦ if j ∈ Finset.Icc 1 K then y else 0) ∘ Y j := by
      ext j ω; simp [Y₀]
    rw [heq]
    exact hY_indep.comp (fun j y ↦ if j ∈ Finset.Icc 1 K then y else 0)
      (fun j ↦ by split_ifs <;> [exact measurable_id; exact measurable_const])
  let X (j : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (s * Y₀ j ω))
  have hX_meas (j : ℕ) : Measurable (X j) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hY₀_meas j)))
  have hX_indep : iIndepFun X P :=
    hY₀_indep.comp (fun _ y ↦ ENNReal.ofReal (Real.exp (s * y)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  let S (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.Icc 1 k, Y₀ j ω
  let M (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∏ j ∈ Finset.Icc 1 k, X j ω
  have hM_eq (k : ℕ) (ω : Ω) : M k ω = ENNReal.ofReal (Real.exp (s * S k ω)) := by
    simp only [M, X, S, Finset.mul_sum, Real.exp_sum]
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (Real.exp_pos _).le)]
  let E (k : ℕ) : Set Ω :=
    {ω | (∀ j ∈ Finset.Ico 1 k, S j ω ≤ x) ∧ x < S k ω}
  let F (k : ℕ) : Set Ω :=
    {ω | ∀ j ∈ Finset.Icc 1 k, S j ω ≤ x}
  have hE_meas (k : ℕ) : MeasurableSet (E k) := by
    have hE_eq : E k = (⋂ j ∈ Finset.Ico 1 k, {ω | S j ω ≤ x}) ∩ {ω | x < S k ω} := by
      ext ω; simp [E]
    rw [hE_eq]
    refine (MeasurableSet.biInter (Finset.countable_toSet (Finset.Ico 1 k)) fun j _ ↦ ?_).inter ?_
    · exact measurableSet_le (Finset.measurable_sum _ fun i _ ↦ hY₀_meas i) measurable_const
    · exact measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun i _ ↦ hY₀_meas i)
  have hF_meas (k : ℕ) : MeasurableSet (F k) := by
    have hF_eq : F k = ⋂ j ∈ Finset.Icc 1 k, {ω | S j ω ≤ x} := by
      ext ω; simp [F]
    rw [hF_eq]
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 k)) fun j _ ↦
      measurableSet_le (Finset.measurable_sum _ fun i _ ↦ hY₀_meas i) measurable_const
  have hE_disj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) E := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω₁ hω₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk₁_mem : k₁ ∈ Finset.Ico 1 k₂ :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk₁).1, hlt⟩
      linarith [hω₁.2, hω₂.1 k₁ hk₁_mem]
    · have hk₂_mem : k₂ ∈ Finset.Ico 1 k₁ :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk₂).1, hgt⟩
      linarith [hω₂.2, hω₁.1 k₂ hk₂_mem]
  have hunion : {ω | ∃ k ∈ Finset.Icc 1 K, x < ∑ j ∈ Finset.Icc 1 k, Y j ω} =
      ⋃ k ∈ Finset.Icc 1 K, E k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨k, hk, hxk⟩
      have hnonempty : ((Finset.Icc 1 K).filter fun j ↦ x < S j ω).Nonempty := by
        refine ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩⟩
        have hSk : S k ω = ∑ j ∈ Finset.Icc 1 k, Y j ω := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjK : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk).2⟩
          simp only [Y₀, hjK, ↓reduceIte]
        rwa [hSk]
      set k₀ := ((Finset.Icc 1 K).filter fun j ↦ x < S j ω).min' hnonempty
      have hk₀_mem := Finset.min'_mem _ hnonempty
      rw [Finset.mem_filter] at hk₀_mem
      refine ⟨k₀, hk₀_mem.1, fun j hj ↦ ?_, hk₀_mem.2⟩
      by_contra hgt
      push Not at hgt
      have hj_mem : j ∈ (Finset.Icc 1 K).filter fun i ↦ x < S i ω := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
          (Finset.mem_Ico.mp hj).2.le.trans (Finset.mem_Icc.mp hk₀_mem.1).2⟩, hgt⟩
      exact not_lt.mpr (Finset.min'_le _ j hj_mem) (Finset.mem_Ico.mp hj).2
    · rintro ⟨k, hk, -, hxk⟩
      refine ⟨k, hk, ?_⟩
      have hSk : S k ω = ∑ j ∈ Finset.Icc 1 k, Y j ω := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk).2⟩
        simp only [Y₀, hjK, ↓reduceIte]
      rwa [← hSk]
  have hville (m : ℕ) (hm : m ≤ K) :
      (∑ k ∈ Finset.Icc 1 m, ∫⁻ ω, (E k).indicator (M k) ω ∂P) +
        ∫⁻ ω, (F m).indicator (M m) ω ∂P ≤ 1 := by
    induction m with
    | zero =>
      have hF0 : F 0 = Set.univ := by
        ext ω
        simp only [F, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro j hj
        simp at hj
      simp [hF0, M]
    | succ m ih =>
      have hm1 : m + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hm⟩
      have hFm_eq : F m = E (m + 1) ∪ F (m + 1) := by
        ext ω
        simp only [F, E, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro hFm
          by_cases hlt : x < S (m + 1) ω
          · left
            refine ⟨fun j hj ↦ hFm j ?_, hlt⟩
            rw [Finset.mem_Ico, Nat.lt_succ_iff] at hj
            exact Finset.mem_Icc.mpr hj
          · right
            intro j hj
            rw [Finset.mem_Icc, Nat.le_succ_iff] at hj
            rcases hj.2 with hle | rfl
            · exact hFm j (Finset.mem_Icc.mpr ⟨hj.1, hle⟩)
            · exact not_lt.mp hlt
        · rintro (⟨h1, _⟩ | h2) j hj
          · exact h1 j (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj).1,
              Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
          · exact h2 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
              Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
      have hEF_disj : Disjoint (E (m + 1)) (F (m + 1)) := by
        rw [Set.disjoint_left]
        intro ω hEω hFω
        have hle := hFω (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)
        linarith [hEω.2]
      have hsplit_int :
          (∫⁻ ω, (E (m + 1)).indicator (M (m + 1)) ω ∂P) +
            (∫⁻ ω, (F (m + 1)).indicator (M (m + 1)) ω ∂P) =
          ∫⁻ ω, (F m).indicator (M (m + 1)) ω ∂P := by
        rw [← lintegral_add_left ((Finset.measurable_prod _ fun j _ ↦ hX_meas j).indicator
          (hE_meas (m + 1))), ← Set.indicator_union_of_disjoint hEF_disj, ← hFm_eq]
      have hM_succ (ω : Ω) : M (m + 1) ω = M m ω * X (m + 1) ω := by
        dsimp [M]; exact Finset.prod_Icc_succ_top (Nat.succ_pos m) _
      let gL : Ω → ℝ≥0∞ := (F m).indicator (M m)
      have hmL : Measurable gL :=
        (Finset.measurable_prod _ fun j _ ↦ hX_meas j).indicator (hF_meas m)
      have hind_LX : IndepFun gL (X (m + 1)) P := by
        have hdisj_m : Disjoint (Finset.Icc 1 m) ({m + 1} : Finset ℕ) := by simp
        have hind_f := hX_indep.indepFun_finset (Finset.Icc 1 m) ({m + 1} : Finset ℕ)
          hdisj_m hX_meas
        let φL : (Finset.Icc 1 m → ℝ≥0∞) → ℝ≥0∞ := fun v ↦
          if ∀ j ∈ Finset.Icc 1 m,
              ∏ i ∈ Finset.Icc 1 j,
                (if hi : i ∈ Finset.Icc 1 m then v ⟨i, hi⟩ else 1) ≤
                ENNReal.ofReal (Real.exp (s * x)) then
            ∏ i : Finset.Icc 1 m, v i
          else 0
        let φR : (({m + 1} : Finset ℕ) → ℝ≥0∞) → ℝ≥0∞ := fun v ↦
          v ⟨m + 1, Finset.mem_singleton_self _⟩
        have hm_φL : Measurable φL := by
          refine Measurable.ite ?_ ?_ measurable_const
          · have hset_eq : {v : Finset.Icc 1 m → ℝ≥0∞ |
                ∀ j ∈ Finset.Icc 1 m,
                  ∏ i ∈ Finset.Icc 1 j,
                    (if hi : i ∈ Finset.Icc 1 m then v ⟨i, hi⟩ else 1) ≤
                    ENNReal.ofReal (Real.exp (s * x))} =
                ⋂ j ∈ Finset.Icc 1 m, {v : Finset.Icc 1 m → ℝ≥0∞ |
                  ∏ i ∈ Finset.Icc 1 j,
                    (if hi : i ∈ Finset.Icc 1 m then v ⟨i, hi⟩ else 1) ≤
                    ENNReal.ofReal (Real.exp (s * x))} := by
              ext v; simp
            rw [hset_eq]
            refine MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 m)) fun j _ ↦ ?_
            refine measurableSet_le (Finset.measurable_prod _ fun i _ ↦ ?_) measurable_const
            by_cases hi : i ∈ Finset.Icc 1 m
            · have heq_i : (fun v : Finset.Icc 1 m → ℝ≥0∞ ↦
                  if hi' : i ∈ Finset.Icc 1 m then v ⟨i, hi'⟩ else 1) =
                  fun v ↦ v ⟨i, hi⟩ := by
                ext v; simp [hi]
              rw [heq_i]; exact measurable_pi_apply _
            · have heq_i : (fun v : Finset.Icc 1 m → ℝ≥0∞ ↦
                  if hi' : i ∈ Finset.Icc 1 m then v ⟨i, hi'⟩ else 1) =
                  fun _ ↦ 1 := by
                ext v; simp [hi]
              rw [heq_i]; exact measurable_const
          · exact Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i
        have hm_φR : Measurable φR := measurable_pi_apply _
        have hcompL : gL = φL ∘ fun ω (i : Finset.Icc 1 m) ↦ X i.1 ω := by
          ext ω
          have hiff_cond : (ω ∈ F m) ↔
              ∀ j ∈ Finset.Icc 1 m,
                ∏ i ∈ Finset.Icc 1 j,
                  (if hi : i ∈ Finset.Icc 1 m then X i ω else 1) ≤
                  ENNReal.ofReal (Real.exp (s * x)) := by
            simp only [F, Set.mem_ofPred_eq]
            refine forall₂_congr fun j hj ↦ ?_
            have hprod_eq : ∏ i ∈ Finset.Icc 1 j,
                (if hi : i ∈ Finset.Icc 1 m then X i ω else 1) = M j ω := by
              dsimp [M]
              refine Finset.prod_congr rfl fun i hi_j ↦ ?_
              have hi_m : i ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hi_j).1,
                  (Finset.mem_Icc.mp hi_j).2.trans (Finset.mem_Icc.mp hj).2⟩
              simp [hi_m]
            rw [hprod_eq]
            change S j ω ≤ x ↔ M j ω ≤ ENNReal.ofReal (Real.exp (s * x))
            rw [hM_eq]
            constructor
            · intro hle
              exact ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hs.le))
            · intro hle
              by_contra hgt
              push Not at hgt
              have hstrict : Real.exp (s * x) < Real.exp (s * S j ω) :=
                Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hgt hs)
              have henn_lt : ENNReal.ofReal (Real.exp (s * x)) <
                  ENNReal.ofReal (Real.exp (s * S j ω)) :=
                (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hstrict
              exact not_lt.mpr hle henn_lt
          dsimp only [gL, φL, Function.comp_apply, Set.indicator]
          split_ifs with h1 h2 h2
          · dsimp [M]; exact (Finset.prod_coe_sort (Finset.Icc 1 m) (fun i ↦ X i ω)).symm
          · exact False.elim (h2 (hiff_cond.mp h1))
          · exact False.elim (h1 (hiff_cond.mpr h2))
          · rfl
        have hcompR : X (m + 1) = φR ∘ fun ω (i : ({m + 1} : Finset ℕ)) ↦ X i.1 ω := rfl
        rw [hcompL, hcompR]
        exact hind_f.comp hm_φL hm_φR
      have hX_mgf : (∫⁻ ω, X (m + 1) ω ∂P) ≤ 1 := by
        have hX_eq : X (m + 1) = fun ω ↦ ENNReal.ofReal (Real.exp (s * Y (m + 1) ω)) := by
          ext ω; simp only [X, Y₀, hm1, ↓reduceIte]
        rw [hX_eq]
        exact hY_mgf (m + 1) hm1
      have hFm_step : (∫⁻ ω, (F m).indicator (M (m + 1)) ω ∂P) ≤
          ∫⁻ ω, (F m).indicator (M m) ω ∂P := by
        calc (∫⁻ ω, (F m).indicator (M (m + 1)) ω ∂P)
            = ∫⁻ ω, gL ω * X (m + 1) ω ∂P := by
                refine lintegral_congr fun ω ↦ ?_
                by_cases hω : ω ∈ F m <;> simp [gL, hω, hM_succ ω]
          _ = (∫⁻ ω, gL ω ∂P) * ∫⁻ ω, X (m + 1) ω ∂P :=
                lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
                  hmL.aemeasurable (hX_meas (m + 1)).aemeasurable hind_LX
          _ ≤ (∫⁻ ω, gL ω ∂P) * 1 :=
                mul_le_mul_of_nonneg_left hX_mgf bot_le
          _ = ∫⁻ ω, (F m).indicator (M m) ω ∂P := mul_one _
      calc (∑ k ∈ Finset.Icc 1 (m + 1), ∫⁻ ω, (E k).indicator (M k) ω ∂P) +
            ∫⁻ ω, (F (m + 1)).indicator (M (m + 1)) ω ∂P
          = (∑ k ∈ Finset.Icc 1 m, ∫⁻ ω, (E k).indicator (M k) ω ∂P) +
              ((∫⁻ ω, (E (m + 1)).indicator (M (m + 1)) ω ∂P) +
                ∫⁻ ω, (F (m + 1)).indicator (M (m + 1)) ω ∂P) := by
              rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), add_assoc]
        _ = (∑ k ∈ Finset.Icc 1 m, ∫⁻ ω, (E k).indicator (M k) ω ∂P) +
              ∫⁻ ω, (F m).indicator (M (m + 1)) ω ∂P := by
              rw [hsplit_int]
        _ ≤ (∑ k ∈ Finset.Icc 1 m, ∫⁻ ω, (E k).indicator (M k) ω ∂P) +
              ∫⁻ ω, (F m).indicator (M m) ω ∂P :=
              add_le_add_right hFm_step _
        _ ≤ 1 := ih (Nat.le_of_succ_le hm)
  have hsum_le : ENNReal.ofReal (Real.exp (s * x)) * P (⋃ k ∈ Finset.Icc 1 K, E k) ≤ 1 := by
    rw [measure_biUnion_finset hE_disj (fun k _ ↦ hE_meas k), Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal (Real.exp (s * x)) * P (E k)
        ≤ ∑ k ∈ Finset.Icc 1 K, ∫⁻ ω, (E k).indicator (M k) ω ∂P := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← lintegral_indicator_const (hE_meas k) (ENNReal.ofReal (Real.exp (s * x)))]
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : ω ∈ E k
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hM_eq]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hω.2.le hs.le))
          · simp [hω]
      _ ≤ (∑ k ∈ Finset.Icc 1 K, ∫⁻ ω, (E k).indicator (M k) ω ∂P) +
            ∫⁻ ω, (F K).indicator (M K) ω ∂P := le_self_add
      _ ≤ 1 := hville K le_rfl
  rw [hunion]
  have hmul_inv := mul_le_mul_of_nonneg_left hsum_le
    (bot_le : 0 ≤ ENNReal.ofReal (Real.exp (-s * x)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -s * x + s * x = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    mul_one] at hmul_inv
  exact hmul_inv

/-- Finite-horizon exponential Cramér–Lundberg tail bound for the restricted dominating Poisson
workload on `(-L, 0]`: `P(V̂_L(0) > x) ≤ e^{-s x}` whenever `ψ(s) ≤ 0`. -/
theorem prob_fullWorkload_restrict_gt_le_exp {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_max : 0 ≤ B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    {s : ℝ} (hs : 0 < s) (hψ : laplaceExponent ν_B ρ s ≤ 0)
    {x : ℝ} (hx : 0 ≤ x) {L : ℕ} (hL : 1 ≤ L) :
    coxMeasure P_F ν_B ρ {ω | x < reichWorkload ((fullMarkedConfig ω).restrict
      (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ))} ≤
      ENNReal.ofReal (Real.exp (-s * x)) := by
  let P := coxMeasure P_F ν_B ρ
  have hP := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B ρ
  have hL_bound (δ : ℝ) (hδ : 0 < δ) :
      P {ω | x + δ < reichWorkload ((fullMarkedConfig ω).restrict
        (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ))} ≤ ENNReal.ofReal (Real.exp (-s * x)) := by
    obtain ⟨K, hK_gt⟩ := exists_nat_gt ((L : ℝ) / δ)
    have hK_pos : 0 < K := by
      have : (0 : ℝ) < K := lt_trans (by positivity) hK_gt
      exact Nat.cast_pos.mp this
    set h : ℝ := (L : ℝ) / (K : ℝ)
    have hh_pos : 0 < h := by positivity
    have hh_lt : h < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
      rwa [div_lt_iff₀ hδ, mul_comm] at hK_gt
    let I_k (k : ℕ) : Set (ℝ × ℝ) :=
      Set.Ioc (-(k : ℝ) * h) (-((k - 1 : ℕ) : ℝ) * h) ×ˢ Set.univ
    let Y (k : ℕ) (ω : CoxSampleSpace Ω_F) : ℝ :=
      workIoc (fullMarkedConfig ω) (-(k : ℝ) * h) (-((k - 1 : ℕ) : ℝ) * h) - h
    have hI_meas (k : ℕ) : MeasurableSet (I_k k) := measurableSet_Ioc.prod MeasurableSet.univ
    let g : ℕ → Measure (ℝ × ℝ) → ℝ := fun k ξ ↦
      workIoc ξ (-(k : ℝ) * h) (-((k - 1 : ℕ) : ℝ) * h) - h
    have hg_meas (k : ℕ) : Measurable (g k) := by
      have heq_w : (fun ξ : Measure (ℝ × ℝ) ↦
          workIoc ξ (-(k : ℝ) * h) (-((k - 1 : ℕ) : ℝ) * h)) =
          fun ξ ↦ (∫⁻ p, (I_k k).indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.2) p ∂ξ).toReal := by
        ext ξ; rw [workIoc_apply, ennrealWorkIoc_apply, lintegral_indicator (hI_meas k)]
      have heq_g : g k = (fun ξ : Measure (ℝ × ℝ) ↦
          workIoc ξ (-(k : ℝ) * h) (-((k - 1 : ℕ) : ℝ) * h)) - fun _ ↦ h := rfl
      rw [heq_g, heq_w]
      exact (ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
        ((ENNReal.measurable_ofReal.comp
          (measurable_snd (α := ℝ) (β := ℝ))).indicator (hI_meas k)))).sub measurable_const
    have hY_meas (k : ℕ) (_ : k ∈ Finset.Icc 1 K) : Measurable (Y k) :=
      (hg_meas k).comp measurable_fullMarkedConfig
    have hY_indep : iIndepFun Y P := by
      have hdisj : Pairwise (Function.onFun Disjoint I_k) := by
        intro k₁ k₂ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨t, b⟩ ⟨⟨ht1a, ht1b⟩, _⟩ ⟨⟨ht2a, ht2b⟩, _⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk1_le : (k₁ : ℝ) ≤ ((k₂ - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_sub_one_of_lt hlt
          have : -((k₂ - 1 : ℕ) : ℝ) * h ≤ -(k₁ : ℝ) * h :=
            mul_le_mul_of_nonneg_right (neg_le_neg hk1_le) hh_pos.le
          linarith
        · have hk2_le : (k₂ : ℝ) ≤ ((k₁ - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_sub_one_of_lt hgt
          have : -((k₁ - 1 : ℕ) : ℝ) * h ≤ -(k₂ : ℝ) * h :=
            mul_le_mul_of_nonneg_right (neg_le_neg hk2_le) hh_pos.le
          linarith
      have hind_restrict := hP.iIndepFun_restrict hI_meas hdisj
      have hcomp_indep :
          iIndepFun (fun k ω ↦ g k ((fullMarkedConfig ω).restrict (I_k k))) P :=
        hind_restrict.comp g hg_meas
      have heq : Y = fun k ω ↦ g k ((fullMarkedConfig ω).restrict (I_k k)) := by
        ext k ω
        dsimp [Y, g]
        rw [workIoc_apply, workIoc_apply, ennrealWorkIoc_apply, ennrealWorkIoc_apply,
          Measure.restrict_restrict (hI_meas k), Set.inter_self]
      rwa [heq]
    have hY_mgf (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
        (∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y k ω)) ∂P) ≤ 1 := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlen : -((k - 1 : ℕ) : ℝ) * h - (-(k : ℝ) * h) = h := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      have hab : -(k : ℝ) * h ≤ -((k - 1 : ℕ) : ℝ) * h := by linarith
      have hexp_split (ω : CoxSampleSpace Ω_F) :
          ENNReal.ofReal (Real.exp (s * Y k ω)) =
            ENNReal.ofReal (Real.exp (-s * h)) *
              ENNReal.ofReal (Real.exp (s * workIoc (fullMarkedConfig ω)
                (-(k : ℝ) * h) (-((k - 1 : ℕ) : ℝ) * h))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        dsimp only [Y]
        congr 2
        ring
      simp_rw [hexp_split]
      have hmeas_exp_work : Measurable fun ω : CoxSampleSpace Ω_F ↦
          ENNReal.ofReal (Real.exp (s * workIoc (fullMarkedConfig ω)
            (-(k : ℝ) * h) (-((k - 1 : ℕ) : ℝ) * h))) := by
        have heq_w : (fun ω : CoxSampleSpace Ω_F ↦
            workIoc (fullMarkedConfig ω) (-(k : ℝ) * h) (-((k - 1 : ℕ) : ℝ) * h)) =
            (fun ξ : Measure (ℝ × ℝ) ↦
              (∫⁻ p, (I_k k).indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.2) p ∂ξ).toReal) ∘
              fullMarkedConfig := by
          ext ω
          rw [Function.comp_apply, workIoc_apply, ennrealWorkIoc_apply,
            lintegral_indicator (hI_meas k)]
        refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
        rw [heq_w]
        exact (ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
          ((ENNReal.measurable_ofReal.comp (measurable_snd (α := ℝ) (β := ℝ))).indicator
            (hI_meas k)))).comp measurable_fullMarkedConfig
      rw [lintegral_const_mul _ hmeas_exp_work,
        lintegral_exp_workIoc hρ hP hB_max hB_supp hab hs.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hlen]
      have harg : -s * h + h * ρ * ((∫ z, Real.exp (s * z) ∂ν_B) - 1) =
          h * laplaceExponent ν_B ρ s := by
        unfold laplaceExponent; ring
      rw [harg]
      have hle0 : h * laplaceExponent ν_B ρ s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hh_pos.le hψ
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr hle0)).trans
        (by rw [ENNReal.ofReal_one])
    have hsub : {ω | x + δ < reichWorkload ((fullMarkedConfig ω).restrict
        (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ))} ⊆
        {ω | ∃ k ∈ Finset.Icc 1 K, x < ∑ j ∈ Finset.Icc 1 k, Y j ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      let A_L := (fullMarkedConfig ω).restrict (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ)
      have hfin_AL : reichWorkloadENN A_L < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [reichWorkload_apply, htop] at hω; simp at hω; linarith
      obtain ⟨u₀, hu₀0, hu₀_gt⟩ : ∃ u : ℝ, 0 ≤ u ∧ x + δ < workIoc A_L (-u) 0 - u := by
        by_contra hall
        push Not at hall
        have hle_enn : reichWorkloadENN A_L ≤ ENNReal.ofReal (x + δ) := by
          rw [reichWorkloadENN_apply]
          refine iSup_le fun u ↦ ?_
          have h1 := hall (u : ℝ) u.2
          rw [workIoc_apply] at h1
          have hfin_u : ennrealWorkIoc A_L (-(u : ℝ)) 0 < ⊤ := by
            have hle_u : ennrealWorkIoc A_L (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ) ≤
                reichWorkloadENN A_L := by
              rw [reichWorkloadENN_apply]; exact le_iSup (fun v : ℝ≥0 ↦
                ennrealWorkIoc A_L (-(v : ℝ)) 0 - ENNReal.ofReal (v : ℝ)) u
            exact le_tsub_add.trans_lt
              (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hle_u hfin_AL, ENNReal.ofReal_lt_top⟩)
          have hle_work : ennrealWorkIoc A_L (-(u : ℝ)) 0 ≤ ENNReal.ofReal ((u : ℝ) + (x + δ)) := by
            rw [← ENNReal.ofReal_toReal hfin_u.ne]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          exact tsub_le_iff_right.mpr
            (hle_work.trans_eq ((ENNReal.ofReal_add u.2 (add_nonneg hx hδ.le)).trans
              (add_comm _ _)))
        have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
        rw [ENNReal.toReal_ofReal (by linarith)] at hreal
        rw [reichWorkload_apply] at hω
        exact not_lt.mpr hreal hω
      set u : ℝ := min u₀ (L : ℝ)
      have hu0 : 0 ≤ u := le_min hu₀0 (Nat.cast_nonneg L)
      have hu_le_L : u ≤ (L : ℝ) := min_le_right _ _
      have hu_gt : x + δ < workIoc A_L (-u) 0 - u := by
        by_cases hle : u₀ ≤ (L : ℝ)
        · have hu_eq : u = u₀ := min_eq_left hle
          rwa [hu_eq]
        · push Not at hle
          have hu_eq : u = (L : ℝ) := min_eq_right hle.le
          rw [hu_eq]
          have hboxL : MeasurableSet (Set.Ioc (-(L : ℝ)) 0 ×ˢ (Set.univ : Set ℝ)) :=
            measurableSet_Ioc.prod MeasurableSet.univ
          have hwork_eq : workIoc A_L (-u₀) 0 = workIoc A_L (-(L : ℝ)) 0 := by
            rw [workIoc_apply, workIoc_apply]
            congr 1
            have hset_eq : (Set.Ioc (-u₀) 0 ×ˢ (Set.univ : Set ℝ)) ∩
                (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ) =
                (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ) ∩ (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ) := by
              ext ⟨t, b⟩
              simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
              constructor
              · rintro ⟨_, h2⟩; exact ⟨h2, h2⟩
              · rintro ⟨h2, _⟩; exact ⟨⟨by linarith, h2.2⟩, h2⟩
            rw [ennrealWorkIoc_apply, ennrealWorkIoc_apply,
              Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
              Measure.restrict_restrict hboxL, hset_eq]
          rw [← hwork_eq]
          linarith
      have hAL_top : ennrealWorkIoc A_L (-(L : ℝ)) 0 < ⊤ := by
        let L_nn : ℝ≥0 := ⟨(L : ℝ), Nat.cast_nonneg L⟩
        have hle1 : ennrealWorkIoc A_L (-(L_nn : ℝ)) 0 - ENNReal.ofReal (L_nn : ℝ) ≤
            reichWorkloadENN A_L := by
          rw [reichWorkloadENN_apply]; exact le_iSup (fun v : ℝ≥0 ↦
            ennrealWorkIoc A_L (-(v : ℝ)) 0 - ENNReal.ofReal (v : ℝ)) L_nn
        exact le_tsub_add.trans_lt
          (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hle1 hfin_AL, ENNReal.ofReal_lt_top⟩)
      have hu_pos : 0 < u := by
        by_contra hle0
        push Not at hle0
        have hu_eq : u = 0 := le_antisymm hle0 hu0
        rw [hu_eq] at hu_gt
        have hw0 : workIoc A_L (-0) 0 = 0 := by
          rw [workIoc_apply, ennrealWorkIoc_apply]; simp
        linarith
      set k := Nat.ceil (u / h)
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (div_pos hu_pos hh_pos)).ne'
      have hkK : k ≤ K := by
        rw [Nat.ceil_le, div_le_iff₀ hh_pos]
        calc u ≤ (L : ℝ) := hu_le_L
          _ = (K : ℝ) * h := by dsimp [h]; field_simp [(Nat.cast_pos.mpr hK_pos).ne']
      have hu_le_kh : u ≤ (k : ℝ) * h :=
        (div_le_iff₀ hh_pos).mp (Nat.le_ceil _)
      have hkm1_lt_u : ((k - 1 : ℕ) : ℝ) * h < u := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        have hceil_lt : (k : ℝ) - 1 < u / h := by
          linarith [Nat.ceil_lt_add_one (div_pos hu_pos hh_pos).le]
        exact (lt_div_iff₀ hh_pos).mp hceil_lt
      have hwork_lt_top (m : ℕ) (hm : m ≤ K) :
          ennrealWorkIoc (fullMarkedConfig ω) (-(m : ℝ) * h) 0 < ⊤ := by
        have hmL : (m : ℝ) * h ≤ (L : ℝ) := by
          calc (m : ℝ) * h ≤ (K : ℝ) * h :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh_pos.le
            _ = (L : ℝ) := by dsimp [h]; field_simp [(Nat.cast_pos.mpr hK_pos).ne']
        have hsub_L : ennrealWorkIoc (fullMarkedConfig ω) (-(m : ℝ) * h) 0 ≤
            ennrealWorkIoc A_L (-(L : ℝ)) 0 := by
          rw [ennrealWorkIoc_apply, ennrealWorkIoc_apply,
            Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ)]
          refine lintegral_mono_set ?_
          rintro ⟨t, b⟩ hmem
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
            at hmem ⊢
          have hneg_le : -(L : ℝ) ≤ -(m : ℝ) * h := by
            linarith [hmL, neg_mul (m : ℝ) h]
          have htL : -(L : ℝ) < t ∧ t ≤ 0 := ⟨lt_of_le_of_lt hneg_le hmem.1, hmem.2⟩
          exact ⟨htL, htL⟩
        exact lt_of_le_of_lt hsub_L hAL_top
      have hsum_Y : ∑ j ∈ Finset.Icc 1 k, Y j ω =
          workIoc (fullMarkedConfig ω) (-(k : ℝ) * h) 0 - (k : ℝ) * h := by
        clear hω hu_gt hfin_AL hu_le_kh hkm1_lt_u
        clear_value k
        induction k with
        | zero => omega
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
          by_cases hm0 : m = 0
          · subst hm0; simp [Y, workIoc_apply, ennrealWorkIoc_apply]
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
            rw [ih hm1 (Nat.le_of_succ_le hkK)]
            dsimp [Y]
            have hadj := ennrealWorkIoc_add_adjacent (fullMarkedConfig ω)
              (a := -((m + 1 : ℕ) : ℝ) * h) (b := -(m : ℝ) * h) (c := 0)
              (by push_cast; nlinarith) (by nlinarith)
            have hfin_adj := (hwork_lt_top (m + 1) hkK).ne
            have hfin1 : ennrealWorkIoc (fullMarkedConfig ω) (-((m + 1 : ℕ) : ℝ) * h)
                (-(m : ℝ) * h) ≠ ⊤ := by
              rw [← hadj] at hfin_adj; exact (ENNReal.add_ne_top.mp hfin_adj).1
            have hfin2 : ennrealWorkIoc (fullMarkedConfig ω) (-(m : ℝ) * h) 0 ≠ ⊤ :=
              (hwork_lt_top m (Nat.le_of_succ_le hkK)).ne
            have hreal_adj : workIoc (fullMarkedConfig ω) (-((m + 1 : ℕ) : ℝ) * h) 0 =
                workIoc (fullMarkedConfig ω) (-((m + 1 : ℕ) : ℝ) * h) (-(m : ℝ) * h) +
                  workIoc (fullMarkedConfig ω) (-(m : ℝ) * h) 0 := by
              rw [workIoc_apply, workIoc_apply, workIoc_apply, ← hadj,
                ENNReal.toReal_add hfin1 hfin2]
            rw [hreal_adj]; push_cast; ring
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, ?_⟩
      rw [hsum_Y]
      have hwork_le_kh : workIoc A_L (-u) 0 ≤
          workIoc (fullMarkedConfig ω) (-(k : ℝ) * h) 0 := by
        have hkh_le_L : (k : ℝ) * h ≤ (L : ℝ) := by
          calc (k : ℝ) * h ≤ (K : ℝ) * h :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkK) hh_pos.le
            _ = (L : ℝ) := by dsimp [h]; field_simp [(Nat.cast_pos.mpr hK_pos).ne']
        have henn_le : ennrealWorkIoc A_L (-u) 0 ≤
            ennrealWorkIoc (fullMarkedConfig ω) (-(k : ℝ) * h) 0 := by
          rw [ennrealWorkIoc_apply, ennrealWorkIoc_apply,
            Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ)]
          refine lintegral_mono_set ?_
          rintro ⟨t, b⟩ hmem
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
            at hmem ⊢
          exact ⟨by linarith [hmem.1.1], hmem.1.2⟩
        rw [workIoc_apply, workIoc_apply]
        exact ENNReal.toReal_mono (hwork_lt_top k hkK).ne henn_le
      have hkh_expand : ((k - 1 : ℕ) : ℝ) * h = (k : ℝ) * h - h := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      linarith
    exact (measure_mono hsub).trans
      (discrete_supermartingale_max_le hY_meas hY_indep hs hY_mgf)
  let E_n (n : ℕ) : Set (CoxSampleSpace Ω_F) :=
    {ω | x + 1 / ((n : ℝ) + 1) < reichWorkload ((fullMarkedConfig ω).restrict
      (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ))}
  have hunion_n : {ω | x < reichWorkload ((fullMarkedConfig ω).restrict
      (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ))} = ⋃ n : ℕ, E_n n := by
    ext ω
    simp only [E_n, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hxlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (reichWorkload ((fullMarkedConfig ω).restrict
        (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ)) - x))
      refine ⟨n, ?_⟩
      have hdiff : 0 < reichWorkload ((fullMarkedConfig ω).restrict
          (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ)) - x := sub_pos.mpr hxlt
      have hlt : 1 / ((n : ℝ) + 1) < reichWorkload ((fullMarkedConfig ω).restrict
          (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ)) - x := by
        rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hdiff]
        linarith
      linarith
    · rintro ⟨n, hn⟩
      linarith [(show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)]
  have hmono_n : Monotone E_n := by
    intro m n hmn ω hω
    simp only [E_n, Set.mem_ofPred_eq] at hω ⊢
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  change P {ω | x < reichWorkload ((fullMarkedConfig ω).restrict
    (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ))} ≤ ENNReal.ofReal (Real.exp (-s * x))
  rw [hunion_n]
  exact le_of_tendsto_of_tendsto' (tendsto_measure_iUnion_atTop hmono_n) tendsto_const_nhds
    fun n ↦ hL_bound (1 / ((n : ℝ) + 1)) (by positivity)

/-- Cramér–Lundberg exponential tail bound for the dominating homogeneous Poisson workload:
`P(V̂(0) > x) ≤ e^{-s x}` for all `x ≥ 0` whenever `ψ(s) ≤ 0`. -/
theorem prob_fullWorkload_gt_le_exp {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_max : 0 ≤ B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    {s : ℝ} (hs : 0 < s) (hψ : laplaceExponent ν_B ρ s ≤ 0)
    {x : ℝ} (hx : 0 ≤ x) :
    coxMeasure P_F ν_B ρ {ω | x < fullWorkload 0 ω} ≤
      ENNReal.ofReal (Real.exp (-s * x)) := by
  let F_L (L : ℕ) : Set (CoxSampleSpace Ω_F) :=
    {ω | x < reichWorkload ((fullMarkedConfig ω).restrict
      (Set.Ioc (-((L + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) ∧
      reichWorkloadENN (fullMarkedConfig ω) < ⊤}
  have hsub_L : {ω | x < fullWorkload 0 ω} ⊆ ⋃ L : ℕ, F_L L := by
    intro ω hω
    simp only [F_L, fullWorkload_zero, Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    rw [reichWorkload_apply] at hω
    have hfin_ω : reichWorkloadENN (fullMarkedConfig ω) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop] at hω; simp at hω; linarith
    have henn_gt : ENNReal.ofReal x < reichWorkloadENN (fullMarkedConfig ω) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hx hfin_ω.ne).mpr hω
    rw [← iSup_reichWorkloadENN_restrict_Ioc (fullMarkedConfig ω)] at henn_gt
    obtain ⟨L, hL⟩ := lt_iSup_iff.mp henn_gt
    refine ⟨L, ?_, hfin_ω⟩
    have hmono_L :
        reichWorkloadENN ((fullMarkedConfig ω).restrict (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ)) ≤
          reichWorkloadENN ((fullMarkedConfig ω).restrict
            (Set.Ioc (-((L + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) :=
      reichWorkloadENN_mono ((fullMarkedConfig ω).restrict_mono_set
        (Set.prod_mono (Set.Ioc_subset_Ioc (by push_cast; linarith) le_rfl) Set.Subset.rfl))
    have hlt_L1 : ENNReal.ofReal x <
        reichWorkloadENN ((fullMarkedConfig ω).restrict
          (Set.Ioc (-((L + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) :=
      lt_of_lt_of_le hL hmono_L
    have hfin_L1 : reichWorkloadENN ((fullMarkedConfig ω).restrict
        (Set.Ioc (-((L + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) < ⊤ :=
      lt_of_le_of_lt (reichWorkloadENN_mono ((fullMarkedConfig ω).restrict_le_self)) hfin_ω
    rw [reichWorkload_apply]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hx hfin_L1.ne).mp hlt_L1
  have hmono_L : Monotone F_L := by
    intro m n hmn ω ⟨hω, hfin_ω⟩
    simp only [F_L, Set.mem_ofPred_eq] at hω ⊢
    refine ⟨?_, hfin_ω⟩
    rw [reichWorkload_apply] at hω ⊢
    have hle : reichWorkload ((fullMarkedConfig ω).restrict
          (Set.Ioc (-((m + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) ≤
        reichWorkload ((fullMarkedConfig ω).restrict
          (Set.Ioc (-((n + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) :=
      reichWorkload_mono ((fullMarkedConfig ω).restrict_mono_set
        (Set.prod_mono (Set.Ioc_subset_Ioc (by push_cast; gcongr) le_rfl) Set.Subset.rfl))
        (lt_of_le_of_lt (reichWorkloadENN_mono ((fullMarkedConfig ω).restrict_le_self)) hfin_ω)
    rw [reichWorkload_apply, reichWorkload_apply] at hle
    linarith
  exact (measure_mono hsub_L).trans
    (le_of_tendsto_of_tendsto' (tendsto_measure_iUnion_atTop hmono_L) tendsto_const_nhds
      fun L ↦ (measure_mono (fun ω (h : ω ∈ F_L L) ↦ h.1)).trans
        (prob_fullWorkload_restrict_gt_le_exp P_F ν_B hB_max hB_supp hρ hs hψ hx
          (Nat.succ_pos L)))

/-- Almost surely under `coxMeasure P_F ν_B ρ`, `reichWorkloadENN (fullMarkedConfig ω) < ⊤`
whenever `0 ≤ ρ` and `ρ b₁ < 1` for bounded nonnegative service `0 ≤ B ≤ B_max`. -/
theorem ae_reichWorkloadENN_fullMarkedConfig_lt_top {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hstab : ρ * (∫ b, b ∂ν_B) < 1) :
    ∀ᵐ ω ∂(coxMeasure P_F ν_B ρ), reichWorkloadENN (fullMarkedConfig ω) < ⊤ := by
  obtain ⟨s, hs, hψ⟩ := exists_pos_laplaceExponent_lt_zero hB_pos hB_supp hρ hstab
  let P := coxMeasure P_F ν_B ρ
  have hae_loc := ae_fullMarkedConfig_isIntegerValued P_F ν_B ρ
  have hae_marks := ae_fullMarkedConfig_marks_mem P_F ν_B ρ B_max
    (by filter_upwards [hB_supp] with b hb using hb)
  have hae_fin_L : ∀ᵐ ω ∂P, ∀ L : ℕ,
      reichWorkloadENN ((fullMarkedConfig ω).restrict
        (Set.Ioc (-((L + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) < ⊤ := by
    filter_upwards [hae_loc, hae_marks] with ω ⟨_, hfin_int⟩ hmarks L
    set L' : ℝ := ((L + 1 : ℕ) : ℝ)
    have hbox_fin : fullMarkedConfig ω (Set.Ioc (-L') 0 ×ˢ Set.univ) < ∞ := hfin_int (-L') 0
    have hbox_meas : MeasurableSet (Set.Ioc (-L') 0 ×ˢ (Set.univ : Set ℝ)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have henn_bound : ennrealWorkIoc ((fullMarkedConfig ω).restrict
        (Set.Ioc (-L') 0 ×ˢ Set.univ)) (-L') 0 ≤
        ENNReal.ofReal B_max * fullMarkedConfig ω (Set.Ioc (-L') 0 ×ˢ Set.univ) := by
      rw [ennrealWorkIoc_apply, Measure.restrict_restrict hbox_meas, Set.inter_self,
        ← lintegral_indicator hbox_meas,
        ← lintegral_indicator_const hbox_meas (ENNReal.ofReal B_max)]
      refine lintegral_mono_ae ?_
      filter_upwards [hmarks] with p hp
      by_cases hmem : p ∈ Set.Ioc (-L') 0 ×ˢ Set.univ
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        exact ENNReal.ofReal_le_ofReal hp.2
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    have hwork_top : ennrealWorkIoc ((fullMarkedConfig ω).restrict
        (Set.Ioc (-L') 0 ×ˢ Set.univ)) (-L') 0 < ⊤ :=
      lt_of_le_of_lt henn_bound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbox_fin)
    rw [reichWorkloadENN_apply]
    refine lt_of_le_of_lt (iSup_le fun u ↦ ?_) hwork_top
    refine tsub_le_self.trans ?_
    rw [ennrealWorkIoc_apply, ennrealWorkIoc_apply,
      Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
      Measure.restrict_restrict hbox_meas, Set.inter_self]
    refine lintegral_mono_set ?_
    rintro ⟨t, b⟩ ⟨_, ⟨ht1', ht2'⟩, _⟩
    exact ⟨⟨ht1', ht2'⟩, Set.mem_univ _⟩
  rw [ae_iff]
  refine le_antisymm ?_ bot_le
  have hzero_le (R : ℕ) :
      P {ω | ¬ reichWorkloadENN (fullMarkedConfig ω) < ⊤} ≤
        ENNReal.ofReal (Real.exp (-s * (R : ℝ))) := by
    let G_L (L : ℕ) : Set (CoxSampleSpace Ω_F) :=
      {ω | (R : ℝ) < reichWorkload ((fullMarkedConfig ω).restrict
        (Set.Ioc (-((L + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) ∧
        ∀ K : ℕ, reichWorkloadENN ((fullMarkedConfig ω).restrict
          (Set.Ioc (-((K + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) < ⊤}
    have hae_sub : {ω : CoxSampleSpace Ω_F | ¬ reichWorkloadENN (fullMarkedConfig ω) < ⊤}
        ≤ᵐ[P] ⋃ L : ℕ, G_L L := by
      filter_upwards [hae_fin_L] with ω hfinL htop
      rw [not_lt, top_le_iff] at htop
      have henn_gt : ENNReal.ofReal (R : ℝ) < reichWorkloadENN (fullMarkedConfig ω) := by
        rw [htop]; exact ENNReal.ofReal_lt_top
      rw [← iSup_reichWorkloadENN_restrict_Ioc (fullMarkedConfig ω)] at henn_gt
      obtain ⟨L, hL⟩ := lt_iSup_iff.mp henn_gt
      simp only [Set.mem_iUnion, G_L, Set.mem_ofPred_eq]
      refine ⟨L, ?_, hfinL⟩
      have hmono_L :
          reichWorkloadENN ((fullMarkedConfig ω).restrict (Set.Ioc (-(L : ℝ)) 0 ×ˢ Set.univ)) ≤
            reichWorkloadENN ((fullMarkedConfig ω).restrict
              (Set.Ioc (-((L + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) :=
        reichWorkloadENN_mono ((fullMarkedConfig ω).restrict_mono_set
          (Set.prod_mono (Set.Ioc_subset_Ioc (by push_cast; linarith) le_rfl) Set.Subset.rfl))
      rw [reichWorkload_apply]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (Nat.cast_nonneg R) (hfinL L).ne).mp
        (lt_of_lt_of_le hL hmono_L)
    have hmono_L : Monotone G_L := by
      intro m n hmn ω ⟨hω, hfinL⟩
      simp only [G_L, Set.mem_ofPred_eq] at hω ⊢
      refine ⟨?_, hfinL⟩
      rw [reichWorkload_apply] at hω ⊢
      have hle : reichWorkload ((fullMarkedConfig ω).restrict
            (Set.Ioc (-((m + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) ≤
          reichWorkload ((fullMarkedConfig ω).restrict
            (Set.Ioc (-((n + 1 : ℕ) : ℝ)) 0 ×ˢ Set.univ)) :=
        reichWorkload_mono ((fullMarkedConfig ω).restrict_mono_set
          (Set.prod_mono (Set.Ioc_subset_Ioc (by push_cast; gcongr) le_rfl) Set.Subset.rfl))
          (hfinL n)
      rw [reichWorkload_apply, reichWorkload_apply] at hle
      linarith
    refine (measure_mono_ae hae_sub).trans ?_
    refine le_of_tendsto_of_tendsto' (tendsto_measure_iUnion_atTop hmono_L) tendsto_const_nhds
      fun L ↦ (measure_mono (fun ω (h : ω ∈ G_L L) ↦ h.1)).trans
        (prob_fullWorkload_restrict_gt_le_exp P_F ν_B hB_pos.le hB_supp hρ hs hψ.le
          (Nat.cast_nonneg R) (Nat.succ_pos L))
  have htend_rhs : Tendsto (fun R : ℕ ↦ ENNReal.ofReal (Real.exp (-s * (R : ℝ)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs) tendsto_natCast_atTop_atTop
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rhs hzero_le

/-! ### 4. Lemma 2.2: Exponential Moment Domination -/

private lemma ofReal_exp_mul_eq_one_add_lintegral {s' v : ℝ} (hs' : 0 < s') (hv : 0 ≤ v) :
    ENNReal.ofReal (Real.exp (s' * v)) =
      1 + ∫⁻ x in Set.Ioi (0 : ℝ),
        {x : ℝ | x < v}.indicator (fun x ↦ ENNReal.ofReal (s' * Real.exp (s' * x))) x := by
  have hint_fn :
      Integrable (fun x : ℝ ↦ s' * Real.exp (s' * x)) (volume.restrict (Set.Ioo 0 v)) :=
    (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Set.Ioo_subset_Ioc_self
  have hnonneg : ∀ x, 0 ≤ s' * Real.exp (s' * x) := fun x ↦ mul_nonneg hs'.le (Real.exp_pos _).le
  have hlt_v : MeasurableSet {x : ℝ | x < v} := measurableSet_lt measurable_id measurable_const
  have hset_eq : {x : ℝ | x < v} ∩ (Set.Ioi (0 : ℝ)) = Set.Ioo 0 v := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo, and_comm]
  have hlint_eq : (∫⁻ x in Set.Ioi (0 : ℝ),
      {x : ℝ | x < v}.indicator (fun x ↦ ENNReal.ofReal (s' * Real.exp (s' * x))) x) =
      ENNReal.ofReal (∫ x in Set.Ioc 0 v, s' * Real.exp (s' * x)) := by
    rw [lintegral_indicator (μ := volume.restrict (Set.Ioi 0)) hlt_v,
      Measure.restrict_restrict hlt_v, hset_eq, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hint_fn (ae_of_all _ hnonneg)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) v,
      HasDerivAt (fun t : ℝ ↦ Real.exp (s' * t)) (s' * Real.exp (s' * x)) x := by
    intro x _
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (s' * x)).comp x ((hasDerivAt_id x).const_mul s')
  have hftc : (∫ x in Set.Ioc 0 v, s' * Real.exp (s' * x)) = Real.exp (s' * v) - 1 := by
    rw [← intervalIntegral.integral_of_le hv,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Continuous.intervalIntegrable (by fun_prop)) 0 v)]
    simp
  have hexp_ge : 1 ≤ Real.exp (s' * v) := Real.one_le_exp (mul_nonneg hs'.le hv)
  rw [hlint_eq, hftc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
  congr 1; ring

private lemma lintegral_Ioi_ofReal_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * x))) = ENNReal.ofReal (1 / a) := by
  have hint_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint_int
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  have hval : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x)) = 1 / a := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
    simp [div_eq_inv_mul]
  rw [hval]

/-- **Lemma 2.2** (`\label{lem:domination}`): under `0 ≤ ρ` and `ρ b₁ < 1` for bounded nonnegative
service `0 ≤ B ≤ B_max`, there exists `s' > 0` such that `E[exp(s' V̂(0))] < ∞`. -/
theorem integrable_exp_fullWorkload {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hstab : ρ * (∫ b, b ∂ν_B) < 1) :
    ∃ s' : ℝ, 0 < s' ∧
      Integrable (fun ω ↦ Real.exp (s' * fullWorkload 0 ω)) (coxMeasure P_F ν_B ρ) := by
  obtain ⟨s, hs, hψ⟩ := exists_pos_laplaceExponent_lt_zero hB_pos hB_supp hρ hstab
  refine ⟨s / 2, half_pos hs, ?_⟩
  set s' : ℝ := s / 2
  have hs' : 0 < s' := half_pos hs
  let P := coxMeasure P_F ν_B ρ
  have hm_W : Measurable (fullWorkload 0 : CoxSampleSpace Ω_F → ℝ) := by
    have heq : (fullWorkload 0 : CoxSampleSpace Ω_F → ℝ) =
        (fun A ↦ reichWorkloadAt A 0) ∘ fullMarkedConfig := by
      ext ω; rw [fullWorkload_def]; rfl
    rw [heq]
    exact (measurable_reichWorkloadAt 0).comp measurable_fullMarkedConfig
  have hm_exp : Measurable (fun ω ↦ Real.exp (s' * fullWorkload 0 ω)) :=
    Real.measurable_exp.comp (measurable_const.mul hm_W)
  refine ⟨hm_exp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpoint (ω : CoxSampleSpace Ω_F) :
      ‖Real.exp (s' * fullWorkload 0 ω)‖ₑ =
        1 + ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s' * Real.exp (s' * x)) *
            {p : ℝ × CoxSampleSpace Ω_F | p.1 < fullWorkload 0 p.2}.indicator 1 (x, ω) := by
    rw [Real.eNorm_of_nonneg (Real.exp_pos _).le,
      ofReal_exp_mul_eq_one_add_lintegral hs' (fullWorkload_nonneg 0 ω)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    by_cases hxv : x < reichWorkload (fullMarkedConfig ω)
    · simp [fullWorkload_zero, hxv]
    · simp [fullWorkload_zero, hxv]
  simp_rw [hpoint]
  have hmeas_ind : Measurable (Function.uncurry fun (ω : CoxSampleSpace Ω_F) (x : ℝ) ↦
      ENNReal.ofReal (s' * Real.exp (s' * x)) *
        {q : ℝ × CoxSampleSpace Ω_F | q.1 < fullWorkload 0 q.2}.indicator 1 (x, ω)) := by
    have heq_f : (Function.uncurry fun (ω : CoxSampleSpace Ω_F) (x : ℝ) ↦
        ENNReal.ofReal (s' * Real.exp (s' * x)) *
          {q : ℝ × CoxSampleSpace Ω_F | q.1 < fullWorkload 0 q.2}.indicator 1 (x, ω)) =
        fun p : CoxSampleSpace Ω_F × ℝ ↦
          ENNReal.ofReal (s' * Real.exp (s' * p.2)) *
            {q : CoxSampleSpace Ω_F × ℝ | q.2 < fullWorkload 0 q.1}.indicator 1 p := by
      ext ⟨ω, x⟩; rfl
    rw [heq_f]
    refine (ENNReal.measurable_ofReal.comp
      (measurable_const.mul
        (Real.measurable_exp.comp
          (measurable_const.mul (measurable_snd (α := CoxSampleSpace Ω_F) (β := ℝ)))))).mul ?_
    refine measurable_one.indicator ?_
    exact measurableSet_lt
      (measurable_snd (α := CoxSampleSpace Ω_F) (β := ℝ))
      (hm_W.comp (measurable_fst (α := CoxSampleSpace Ω_F) (β := ℝ)))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_lintegral_swap hmeas_ind.aemeasurable]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩
  have hinner (x : ℝ) :
      (∫⁻ ω, ENNReal.ofReal (s' * Real.exp (s' * x)) *
        {q : ℝ × CoxSampleSpace Ω_F | q.1 < fullWorkload 0 q.2}.indicator
          (1 : ℝ × CoxSampleSpace Ω_F → ℝ≥0∞) (x, ω) ∂P) =
        ENNReal.ofReal (s' * Real.exp (s' * x)) * P {ω | x < fullWorkload 0 ω} := by
    have hind_eq : (fun ω : CoxSampleSpace Ω_F ↦
        {q : ℝ × CoxSampleSpace Ω_F | q.1 < fullWorkload 0 q.2}.indicator
          (1 : ℝ × CoxSampleSpace Ω_F → ℝ≥0∞) (x, ω)) =
        {ω : CoxSampleSpace Ω_F | x < fullWorkload 0 ω}.indicator 1 := by
      ext ω
      by_cases h : x < fullWorkload 0 ω
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    have hfn_eq : (fun ω : CoxSampleSpace Ω_F ↦
        ENNReal.ofReal (s' * Real.exp (s' * x)) *
          {q : ℝ × CoxSampleSpace Ω_F | q.1 < fullWorkload 0 q.2}.indicator
            (1 : ℝ × CoxSampleSpace Ω_F → ℝ≥0∞) (x, ω)) =
        fun ω : CoxSampleSpace Ω_F ↦
          ENNReal.ofReal (s' * Real.exp (s' * x)) *
            {ω : CoxSampleSpace Ω_F | x < fullWorkload 0 ω}.indicator 1 ω := by
      ext ω; exact congrArg _ (congrFun hind_eq ω)
    rw [hfn_eq, lintegral_const_mul _
      (measurable_one.indicator (measurableSet_lt measurable_const hm_W)),
      lintegral_indicator_one (measurableSet_lt measurable_const hm_W)]
  refine (setLIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ hinner x)).trans_lt ?_
  calc (∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s' * Real.exp (s' * x)) * P {ω | x < fullWorkload 0 ω})
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s' * Real.exp (s' * x)) * ENNReal.ofReal (Real.exp (-s * x)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (prob_fullWorkload_gt_le_exp P_F ν_B hB_pos.le hB_supp hρ hs hψ.le hx.le) bot_le
    _ = ENNReal.ofReal s' *
          ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s' * x)) := by
        have hpoint_exp : (fun x : ℝ ↦
            ENNReal.ofReal (s' * Real.exp (s' * x)) * ENNReal.ofReal (Real.exp (-s * x))) =
            fun x : ℝ ↦ ENNReal.ofReal s' * ENNReal.ofReal (Real.exp (-s' * x)) := by
          ext x
          rw [← ENNReal.ofReal_mul (mul_nonneg hs'.le (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul hs'.le]
          congr 1
          have hs_eq : s = 2 * s' := by dsimp [s']; ring
          rw [hs_eq, mul_assoc, ← Real.exp_add]
          congr 2; ring
        have hm_rhs : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-s' * x))) := by
          fun_prop
        rw [hpoint_exp, lintegral_const_mul (ENNReal.ofReal s') hm_rhs]
    _ = ENNReal.ofReal s' * ENNReal.ofReal (1 / s') := by
        rw [lintegral_Ioi_ofReal_exp_neg_mul hs']
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end TailBound

end

end Papers.arxiv_2609_25084
