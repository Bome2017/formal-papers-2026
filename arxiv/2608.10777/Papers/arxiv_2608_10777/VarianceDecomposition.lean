module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.ConditionalVariance
public import Papers.arxiv_2608_10777.Defs

/-!
# Conditional Variance Decomposition of Pathwise Boltzmann Weights (Proposition 3.4)

This module formalizes Proposition 3.4 and its Appendix C law-of-total-variance derivation for
`arXiv:2608.10777v1` under standard Lean axioms:

* `stronglyMeasurable_segmentWork` and `stronglyMeasurable_exp_neg_segmentWork` on `ℱ s`.
* `condVar_pathBoltzmannWeight_eq` and `condVar_pathBoltzmannWeight_eq_of_bddBelow`
  (`eq:variance_decomposition`), decomposing `Var[Z_t; P0 | ℱ t]` into the variance of the
  bootstrapped estimator plus the nonnegative expected residual conditional variance.
* `condVar_pathBoltzmannWeight_ge_of_condExp_eq`: explicit variance-reduction inequality when
  `P0[Z_s | ℱ s] =ᵐ[P0] exp(-V(X_s, s))`.

## Main declarations

* `Papers.arxiv_2608_10777.stronglyMeasurable_segmentWork`
* `Papers.arxiv_2608_10777.stronglyMeasurable_exp_neg_segmentWork`
* `Papers.arxiv_2608_10777.condVar_pathBoltzmannWeight_eq`
* `Papers.arxiv_2608_10777.condVar_pathBoltzmannWeight_eq_of_bddBelow`
* `Papers.arxiv_2608_10777.condVar_pathBoltzmannWeight_ge_of_condExp_eq`

## Source correspondence

* `chapters/3_method.tex`.
* `chapters/5_appendix.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_10777

/-! ### Proposition 3.4 — Conditional Variance Decomposition -/

section VarianceDecomposition

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `ℱ s`-strong measurability of `segmentWork prob X t s` when `X` is `ℱ`-adapted with continuous
sample paths and `prob.f` is jointly continuous. -/
theorem stronglyMeasurable_segmentWork (prob : LQOptimalControl d m)
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ ω, Continuous (fun r ↦ X r ω))
    (hf_cont : Continuous (Function.uncurry prob.f)) {t s : ℝ≥0} :
    StronglyMeasurable[ℱ s] (segmentWork prob X t s) := by
  let : MeasurableSpace Ω := ℱ s
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t s)) :=
    isFiniteMeasure_restrict.mpr (by simp [nnvolume_Ioc])
  have hcar : Measurable (Function.uncurry fun (ω : Ω) (r : ℝ≥0) ↦
      prob.f (X (min r s) ω) (r : ℝ)) := by
    have hswap : Measurable (Function.uncurry fun (r : ℝ≥0) (ω : Ω) ↦
        prob.f (X (min r s) ω) (r : ℝ)) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω ↦ hf_cont.comp (((hX_cont ω).comp (continuous_id.min continuous_const)).prodMk
          NNReal.continuous_coe))
        (fun r ↦ hf_cont.measurable.comp
          (((hX_ad (min r s)).mono (ℱ.mono (min_le_right r s)) le_rfl).prodMk measurable_const))
    exact hswap.comp measurable_swap
  have heq : segmentWork prob X t s = fun ω ↦
      ∫ r in Set.Ioc t s, prob.f (X (min r s) ω) (r : ℝ) ∂nnvolume := by
    ext ω; rw [segmentWork_apply]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [min_eq_left hr.2]
  rw [heq]
  exact hcar.stronglyMeasurable.integral_prod_right

/-- `ℱ s`-strong measurability of the short-horizon discount factor
`Γ_{t, s} = exp(-segmentWork prob X t s)`. -/
theorem stronglyMeasurable_exp_neg_segmentWork (prob : LQOptimalControl d m)
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ ω, Continuous (fun r ↦ X r ω))
    (hf_cont : Continuous (Function.uncurry prob.f)) {t s : ℝ≥0} :
    StronglyMeasurable[ℱ s] (fun ω ↦ Real.exp (-segmentWork prob X t s ω)) :=
  Real.continuous_exp.comp_stronglyMeasurable
    (stronglyMeasurable_segmentWork prob hX_ad hX_cont hf_cont).neg

/-- **Proposition 3.4 (`condVar_pathBoltzmannWeight_eq`, `eq:variance_decomposition`)**:
for `t ≤ s ≤ 1` on a filtered finite measure space `(Ω, ℱ, P0)`, the conditional variance of
`Z_t = pathBoltzmannWeight prob X t` decomposes as
`Var[Z_t; P0 | ℱ t] =ᵐ[P0] Var[P0[Z_s | ℱ s] * exp(-Ŵ_{t, s}); P0 | ℱ t]
  + P0[Var[Z_s; P0 | ℱ s] * exp(-2 Ŵ_{t, s}) | ℱ t]`. -/
theorem condVar_pathBoltzmannWeight_eq (prob : LQOptimalControl d m)
    {P0 : Measure Ω} [IsFiniteMeasure P0] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun r ↦ prob.f (X r ω) (r : ℝ)) (Set.Ioc t 1) nnvolume)
    (hΓ_meas : AEStronglyMeasurable[ℱ s] (fun ω ↦ Real.exp (-segmentWork prob X t s ω)) P0)
    (hZs : MemLp (pathBoltzmannWeight prob X s) 2 P0)
    (hZt : MemLp (pathBoltzmannWeight prob X t) 2 P0) :
    Var[pathBoltzmannWeight prob X t; P0 | ℱ t] =ᵐ[P0]
      Var[fun ω ↦ P0[pathBoltzmannWeight prob X s | ℱ s] ω *
        Real.exp (-segmentWork prob X t s ω); P0 | ℱ t] +
      P0[fun ω ↦ Var[pathBoltzmannWeight prob X s; P0 | ℱ s] ω *
        Real.exp (-2 * segmentWork prob X t s ω) | ℱ t] := by
  let Γ : Ω → ℝ := fun ω ↦ Real.exp (-segmentWork prob X t s ω)
  have hfac : pathBoltzmannWeight prob X t =ᵐ[P0] Γ * pathBoltzmannWeight prob X s := by
    filter_upwards [hf_path] with ω hω
    rw [pathBoltzmannWeight_eq_mul_exp_neg_segmentWork prob X hts hs1 ω hω, Pi.mul_apply, mul_comm]
  have hΓZ : MemLp (Γ * pathBoltzmannWeight prob X s) 2 P0 := hZt.ae_eq hfac
  have htower := condVar_mul_tower (ℱ.mono hts) (ℱ.le s) hΓ_meas hZs hΓZ
  have hsq : Var[pathBoltzmannWeight prob X s; P0 | ℱ s] * Γ ^ 2 =
      fun ω ↦ Var[pathBoltzmannWeight prob X s; P0 | ℱ s] ω *
        Real.exp (-2 * segmentWork prob X t s ω) := by
    ext ω; dsimp only [Pi.mul_apply, Pi.pow_apply, Γ]; rw [← Real.exp_nat_mul]; ring_nf
  have hmul : P0[pathBoltzmannWeight prob X s | ℱ s] * Γ =
      fun ω ↦ P0[pathBoltzmannWeight prob X s | ℱ s] ω *
        Real.exp (-segmentWork prob X t s ω) := rfl
  rw [hsq, hmul] at htower
  exact (condVar_congr_ae (m := ℱ t) hfac).trans htower

/-- **Proposition 3.4 under Lower-Bounded Running Cost**: when `prob.f x r ≥ f_inf` on `[0, 1]`,
`exp(-segmentWork)` is `P0`-a.e. bounded by `exp(-f_inf * (s - t))`, so `MemLp Z_t 2 P0` follows
automatically from `MemLp Z_s 2 P0`. -/
theorem condVar_pathBoltzmannWeight_eq_of_bddBelow (prob : LQOptimalControl d m)
    {P0 : Measure Ω} [IsFiniteMeasure P0] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1)
    {f_inf : ℝ} (hf_lb : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1, f_inf ≤ prob.f x r)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun r ↦ prob.f (X r ω) (r : ℝ)) (Set.Ioc t 1) nnvolume)
    (hΓ_meas : AEStronglyMeasurable[ℱ s] (fun ω ↦ Real.exp (-segmentWork prob X t s ω)) P0)
    (hZs : MemLp (pathBoltzmannWeight prob X s) 2 P0) :
    Var[pathBoltzmannWeight prob X t; P0 | ℱ t] =ᵐ[P0]
      Var[fun ω ↦ P0[pathBoltzmannWeight prob X s | ℱ s] ω *
        Real.exp (-segmentWork prob X t s ω); P0 | ℱ t] +
      P0[fun ω ↦ Var[pathBoltzmannWeight prob X s; P0 | ℱ s] ω *
        Real.exp (-2 * segmentWork prob X t s ω) | ℱ t] := by
  let Γ : Ω → ℝ := fun ω ↦ Real.exp (-segmentWork prob X t s ω)
  have hΓ_bdd : ∀ᵐ ω ∂P0, |Γ ω| ≤ Real.exp (-f_inf * ((s : ℝ) - (t : ℝ))) := by
    filter_upwards [hf_path] with ω hω
    dsimp only [Γ]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_mul, neg_le_neg_iff, segmentWork_apply]
    have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ f_inf) (Set.Ioc t s) nnvolume := by
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t s)) :=
        isFiniteMeasure_restrict.mpr (by simp [nnvolume_Ioc])
      exact integrable_const f_inf
    have hconst_val : ∫ _ in Set.Ioc t s, f_inf ∂nnvolume = f_inf * ((s : ℝ) - (t : ℝ)) := by
      rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral hts (fun _ ↦ f_inf),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst_val]
    exact setIntegral_mono_on hconst_int (hω.mono_set (Set.Ioc_subset_Ioc_right hs1))
      measurableSet_Ioc fun r hr ↦ hf_lb (X r ω) (r : ℝ)
        ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr (hr.2.trans hs1)⟩
  have hfac : pathBoltzmannWeight prob X t =ᵐ[P0] Γ * pathBoltzmannWeight prob X s := by
    filter_upwards [hf_path] with ω hω
    rw [pathBoltzmannWeight_eq_mul_exp_neg_segmentWork prob X hts hs1 ω hω, Pi.mul_apply, mul_comm]
  have hΓ_top : MemLp Γ ⊤ P0 :=
    memLp_top_of_bound (hΓ_meas.mono (ℱ.le s)) (Real.exp (-f_inf * ((s : ℝ) - (t : ℝ))))
      (by simpa only [Real.norm_eq_abs] using hΓ_bdd)
  exact condVar_pathBoltzmannWeight_eq prob hts hs1 hf_path hΓ_meas hZs
    ((hΓ_top.mul hZs).ae_eq hfac.symm)

/-- **Variance Reduction Corollary of Proposition 3.4**:
when `P0[Z_s | ℱ s] =ᵐ[P0] exp(-V(X_s, s))`,
the recursive path-integral estimator has almost surely no larger conditional variance than the
full-horizon Monte Carlo estimator `Z_t`:
`Var[exp(-V(X_s, s)) * exp(-Ŵ_{t, s}); P0 | ℱ t] ≤ᵐ[P0] Var[Z_t; P0 | ℱ t]`. -/
theorem condVar_pathBoltzmannWeight_ge_of_condExp_eq (prob : LQOptimalControl d m)
    {P0 : Measure Ω} [IsFiniteMeasure P0] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1)
    (hf_path : ∀ᵐ ω ∂P0, IntegrableOn (fun r ↦ prob.f (X r ω) (r : ℝ)) (Set.Ioc t 1) nnvolume)
    (hΓ_meas : AEStronglyMeasurable[ℱ s] (fun ω ↦ Real.exp (-segmentWork prob X t s ω)) P0)
    (hZs : MemLp (pathBoltzmannWeight prob X s) 2 P0)
    (hZt : MemLp (pathBoltzmannWeight prob X t) 2 P0)
    (hV_ce : P0[pathBoltzmannWeight prob X s | ℱ s] =ᵐ[P0] fun ω ↦ Real.exp (-V (X s ω) (s : ℝ))) :
    Var[fun ω ↦ Real.exp (-V (X s ω) (s : ℝ)) *
        Real.exp (-segmentWork prob X t s ω); P0 | ℱ t] ≤ᵐ[P0]
      Var[pathBoltzmannWeight prob X t; P0 | ℱ t] := by
  have hdec := condVar_pathBoltzmannWeight_eq prob hts hs1 hf_path hΓ_meas hZs hZt
  have hcongr : Var[fun ω ↦ P0[pathBoltzmannWeight prob X s | ℱ s] ω *
        Real.exp (-segmentWork prob X t s ω); P0 | ℱ t] =ᵐ[P0]
      Var[fun ω ↦ Real.exp (-V (X s ω) (s : ℝ)) *
        Real.exp (-segmentWork prob X t s ω); P0 | ℱ t] :=
    condVar_congr_ae (hV_ce.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hvar_nn : 0 ≤ᵐ[P0] Var[pathBoltzmannWeight prob X s; P0 | ℱ s] := by
    rw [condVar]
    exact condExp_nonneg (.of_forall fun ω ↦ sq_nonneg _)
  have hrem_nn : 0 ≤ᵐ[P0] P0[fun ω ↦ Var[pathBoltzmannWeight prob X s; P0 | ℱ s] ω *
      Real.exp (-2 * segmentWork prob X t s ω) | ℱ t] :=
    condExp_nonneg (hvar_nn.mono fun ω hω ↦ mul_nonneg hω (Real.exp_pos _).le)
  filter_upwards [hdec, hcongr, hrem_nn] with ω h1 h2 h3
  dsimp only [Pi.add_apply, Pi.zero_apply] at h1 h3 ⊢
  rw [h1, h2]; linarith

end VarianceDecomposition
end Papers.arxiv_2608_10777
end
