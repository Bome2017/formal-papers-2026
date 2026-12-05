module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2601_00151.POMDPApproxMDP

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Filter Stability Coefficients and Finite-Memory Continuity Bounds (Section 4.3, Prop. 6)

Formalizes the filter stability coefficient `filterStabilityCoeff` ($L_t$), Proposition 6
(`cont_bound_policy` and `cont_bound_opt`, matching `\cite[Theorem 3.3]{kara2023convergence}`), and
a concrete non-degenerate two-state finite POMDP witness (`exists_finite_pomdp_witness`) from
Section 4.3 of `arXiv:2601.00151v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2601.00151».filterStabilityCoeff`: worst-case expected total variation error $L_t$
  between the true and $\pi$-approximate $N$-step observation-action filters.
- `Papers.«arxiv-2601.00151».cont_bound_policy`, `Papers.«arxiv-2601.00151».cont_bound_opt`:
  Proposition 6 expected fixed-policy and optimal-value continuity bounds.
- `Papers.«arxiv-2601.00151».exists_finite_pomdp_witness`: concrete two-state noisy-channel finite
  POMDP witness jointly instantiating both items of Proposition 6.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.3
  (`\label{loss_constant}`, `\label{cont_bound}`).

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section Helpers

private lemma tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) {μ ν : Measure α} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) : tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  rw [← Measure.deterministic_comp_eq_map hf, ← Measure.deterministic_comp_eq_map hf]
  exact ProbabilityTheory.tvDist_comp_le (Kernel.deterministic f hf) h

private lemma int_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private lemma abs_integral_sub_tvDist {E : Type*} [MeasurableSpace E] {α β : Measure E}
    [IsFiniteMeasure α] [IsFiniteMeasure β] {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |(∫ x, f x ∂α) - ∫ x, f x ∂β| ≤ C * tvDist α β := by
  have : IsFiniteMeasure (α ⊓ β) := isFiniteMeasure_of_le α inf_le_left
  have hbd : ∀ (m : Measure E) [IsFiniteMeasure m], |∫ x, f x ∂m| ≤ C * m.real Set.univ :=
    fun m _ ↦ by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := m) (f := f)
        (C := C) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  have hdec : ∀ {a b : Measure E} [IsFiniteMeasure a] [IsFiniteMeasure b], b ≤ a →
      ∫ x, f x ∂a = (∫ x, f x ∂(a - b)) + ∫ x, f x ∂b := fun {a b} _ _ hle ↦ by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hle]
    exact integral_add_measure (int_abs hf hC) (int_abs hf hC)
  rw [hdec (inf_le_left (a := α) (b := β)), hdec (inf_le_right (a := α) (b := β)),
    add_sub_add_right_eq_sub, tvDist_eq_sub_inf_real_univ_add, mul_add]
  exact (abs_sub _ _).trans (add_le_add (hbd _) (hbd _))

private lemma integral_coupledStateKernel {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (η : Kernel (S × U) S) [IsMarkovKernel η] (γ : Kernel S U) [IsMarkovKernel γ]
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ s, |f s| ≤ C) (s : S) :
    ∫ s₁, f s₁ ∂(coupledStateKernel η γ s) = ∫ u, (∫ s₁, f s₁ ∂(η (s, u))) ∂(γ s) := by
  have := isMarkovKernel_coupledStateKernel η γ
  rw [coupledStateKernel_def, ProbabilityTheory.Kernel.integral_comp (int_abs hf hC),
    id_prod_kernel_apply, integral_map measurable_prodMk_left.aemeasurable
    hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable]

end Helpers

/-! ### Filter Stability Coefficients and Proposition 6 (`cont_bound`) -/

section FilterStabilityAndProp6

variable {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]

private lemma measurable_tvDist_filterBelief (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X) :
    Measurable fun z : BelState X Y U N ↦
      tvDist (filterBelief P N z.1 z.2 : Measure X) (filterBelief P N π z.2 : Measure X) := by
  let κ₁ : Kernel (BelState X Y U N) X :=
    (filterKernel P N).comap (fun z ↦ ((z.1, z.2.2), z.2.1)) (by fun_prop)
  let κ₂ : Kernel (BelState X Y U N) X :=
    (filterKernel P N).comap (fun z ↦ ((π, z.2.2), z.2.1)) (by fun_prop)
  have hetv : ∀ z, etvDist (filterBelief P N z.1 z.2 : Measure X)
      (filterBelief P N π z.2 : Measure X) =
      (∫⁻ x, ‖1 - (κ₁.rnDeriv κ₂ z x).toReal‖ₑ ∂(κ₂ z)) +
        κ₁.singularPart κ₂ z Set.univ := fun z ↦ by
    have h1 : (filterBelief P N z.1 z.2 : Measure X) = κ₁ z := by
      simp [κ₁, Kernel.comap_apply, filterBelief_toMeasure]
    have h2 : (filterBelief P N π z.2 : Measure X) = κ₂ z := by
      simp [κ₂, Kernel.comap_apply, filterBelief_toMeasure]
    rw [h1, h2, etvDist_eq_lintegral_eNorm_rnDeriv_add_singularPart,
      Kernel.singularPart_eq_singularPart_measure]
    congr 1; exact lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ₁)
      (η := κ₂)).symm.mono fun x hx ↦ by simp [hx])
  have hm_int : Measurable fun z : BelState X Y U N ↦
      ∫⁻ x, ‖1 - (κ₁.rnDeriv κ₂ z x).toReal‖ₑ ∂(κ₂ z) :=
    (measurable_eNorm.comp (measurable_const.sub
      (Kernel.measurable_rnDeriv κ₁ κ₂).ennreal_toReal)).lintegral_kernel_prod_right'
  exact (show Measurable fun z : BelState X Y U N ↦
    etvDist (filterBelief P N z.1 z.2 : Measure X) (filterBelief P N π z.2 : Measure X) by
      simp_rw [hetv]; exact hm_int.add (Kernel.measurable_coe (κ₁.singularPart κ₂)
        MeasurableSet.univ)).ennreal_toReal

/-- Filter stability coefficient $L_t$ measuring expected TV distance between $N$-step filters. -/
noncomputable def filterStabilityCoeff (P : POMDP X Y U) (N : ℕ) (μ₀ π : ProbabilityMeasure X)
    (t : ℕ) : ℝ :=
  ⨆ p : InitPolicy Y U N × HistPolicy (BelState X Y U N) U,
    ∫ ω, tvDist (filterBelief P N (ω t).1.1 (ω t).1.2 : Measure X)
      (filterBelief P N π (ω t).1.2 : Measure X)
      ∂(mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ p.1) p.2)

theorem filterStabilityCoeff_def (P : POMDP X Y U) (N : ℕ) (μ₀ π : ProbabilityMeasure X)
    (t : ℕ) :
    filterStabilityCoeff P N μ₀ π t =
      ⨆ p : InitPolicy Y U N × HistPolicy (BelState X Y U N) U,
        ∫ ω, tvDist (filterBelief P N (ω t).1.1 (ω t).1.2 : Measure X)
          (filterBelief P N π (ω t).1.2 : Measure X)
          ∂(mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ p.1) p.2) := by rfl

theorem filterStabilityCoeff_nonneg (P : POMDP X Y U) (N : ℕ) (μ₀ π : ProbabilityMeasure X)
    (t : ℕ) : 0 ≤ filterStabilityCoeff P N μ₀ π t :=
  Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ tvDist_nonneg

theorem filterStabilityCoeff_le_two (P : POMDP X Y U) (N : ℕ) (μ₀ π : ProbabilityMeasure X)
    (t : ℕ) : filterStabilityCoeff P N μ₀ π t ≤ 2 :=
  Real.iSup_le (fun _ ↦ (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ tvDist_nonneg)
    (integrable_const 2) (ae_of_all _ fun _ ↦ (tvDist_le_add).trans_eq (by
      rw [probReal_univ, probReal_univ]; norm_num))).trans_eq (by simp)) (by norm_num)

theorem summable_beta_pow_mul_filterStabilityCoeff (P : POMDP X Y U) (N : ℕ)
    (μ₀ π : ProbabilityMeasure X) :
    Summable fun t : ℕ ↦ P.β ^ t * filterStabilityCoeff P N μ₀ π t :=
  ((summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one).mul_left 2).of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg P.hβ_nonneg t) (filterStabilityCoeff_nonneg P N μ₀ π t))
    (fun t ↦ (mul_le_mul_of_nonneg_left (filterStabilityCoeff_le_two P N μ₀ π t)
      (pow_nonneg P.hβ_nonneg t)).trans_eq (mul_comm _ _))

private lemma abs_cost_add_beta_integral_sub_le (P : POMDP X Y U) (N : ℕ) (π : ProbabilityMeasure X)
    {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M) (z : BelState X Y U N) (u : U)
    {f : FinMemHistory Y U N → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ h, |f h| ≤ M / (1 - P.β)) :
    |(approxFinMemCost P N π z.2 u + P.β * ∫ h₁, f h₁ ∂(approxFinMemKernel P N π (z.2, u))) -
      (finMemBelCost P N z u + P.β * ∫ z₁, f z₁.2 ∂(finMemBelKernel P N (z, u)))| ≤
      (M / (1 - P.β)) * tvDist (filterBelief P N z.1 z.2 : Measure X)
        (filterBelief P N π z.2 : Measure X) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (P.c (Classical.arbitrary X) u)).trans (hM _ u)
  have hdiv_nn : 0 ≤ M / (1 - P.β) := div_nonneg hM_nn (sub_nonneg.mpr P.hβ_lt_one.le)
  let μ₁ : Measure X := (filterBelief P N z.1 z.2 : Measure X)
  let μ₂ : Measure X := (filterBelief P N π z.2 : Measure X)
  have hcost : |approxFinMemCost P N π z.2 u - finMemBelCost P N z u| ≤ M * tvDist μ₁ μ₂ := by
    rw [approxFinMemCost_def, finMemBelCost_apply, finMemBelCost_apply, tvDist_comm]
    exact abs_integral_sub_tvDist (P.measurable_c.comp measurable_prodMk_right) fun x ↦ hM x u
  let κu : Kernel X Y := (P.O ∘ₖ P.T).comap (fun x ↦ (x, u)) measurable_prodMk_right
  have hnext (μ' : ProbabilityMeasure X) : nextObsKernel P N ((μ', z.2), u) =
      κu ∘ₘ (filterBelief P N μ' z.2 : Measure X) := by
    ext B hB
    rw [nextObsKernel_def, Kernel.comp_apply' _ _ _ hB,
      Measure.bind_apply hB (Kernel.aemeasurable _)]
    have hprod : ((filterKernel P N).comap (fun p : BelState X Y U N × U ↦ ((p.1.1, p.1.2.2),
        p.1.2.1)) (by fun_prop) ×ₖ Kernel.deterministic Prod.snd measurable_snd) ((μ', z.2), u) =
        (filterBelief P N μ' z.2 : Measure X).prod (Measure.dirac u) := by
      simp [Kernel.prod_apply, Kernel.comap_apply, filterBelief_toMeasure,
        Kernel.deterministic_apply]
    rw [hprod, lintegral_prod _ (Kernel.measurable_coe _ hB).aemeasurable]
    refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [lintegral_dirac' (f := fun y ↦ ((P.O ∘ₖ P.T) (x, y)) B) u
      ((Kernel.measurable_coe (P.O ∘ₖ P.T) hB).comp measurable_prodMk_left)]; rfl
  have htv_obs : tvDist (approxFinMemKernel P N π (z.2, u))
      ((finMemBelKernel P N (z, u)).map Prod.snd) ≤ tvDist μ₁ μ₂ := by
    rw [approxFinMemKernel_eq_nextObs_map, finMemBelKernel_map_snd]
    refine (tvDist_map_le (measurable_shiftHistory.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))) (by simp)).trans ?_
    rw [hnext π, hnext z.1, tvDist_comm]; exact ProbabilityTheory.tvDist_comp_le κu (by simp)
  have hcont : |P.β * ∫ h₁, f h₁ ∂(approxFinMemKernel P N π (z.2, u)) -
      P.β * ∫ z₁, f z₁.2 ∂(finMemBelKernel P N (z, u))| ≤
      P.β * ((M / (1 - P.β)) * tvDist μ₁ μ₂) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg P.hβ_nonneg,
      ← integral_map measurable_snd.aemeasurable hf_meas.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left
      ((abs_integral_sub_tvDist hf_meas hf_bdd).trans
        (mul_le_mul_of_nonneg_left htv_obs hdiv_nn)) P.hβ_nonneg
  have htri : |(approxFinMemCost P N π z.2 u + P.β * ∫ h₁, f h₁ ∂(approxFinMemKernel P N π
      (z.2, u))) - (finMemBelCost P N z u + P.β * ∫ z₁, f z₁.2 ∂(finMemBelKernel P N (z, u)))| ≤
      |approxFinMemCost P N π z.2 u - finMemBelCost P N z u| +
      |P.β * ∫ h₁, f h₁ ∂(approxFinMemKernel P N π (z.2, u)) -
        P.β * ∫ z₁, f z₁.2 ∂(finMemBelKernel P N (z, u))| := by
    simpa only [add_sub_add_comm] using abs_add_le _ _
  have halg : M + P.β * (M / (1 - P.β)) = M / (1 - P.β) := by
    have hne : 1 - P.β ≠ 0 := (sub_pos.mpr P.hβ_lt_one).ne'; field_simp [hne]; ring
  calc _ ≤ M * tvDist μ₁ μ₂ + P.β * ((M / (1 - P.β)) * tvDist μ₁ μ₂) :=
        htri.trans (add_le_add hcost hcont)
    _ = (M + P.β * (M / (1 - P.β))) * tvDist μ₁ μ₂ := by ring
    _ = (M / (1 - P.β)) * tvDist μ₁ μ₂ := by rw [halg]

private lemma bellman_telescoping_bound (P : POMDP X Y U) (N : ℕ)
    (μ₀ π : ProbabilityMeasure X) (γInit : InitPolicy Y U N)
    (γ : Kernel (BelState X Y U N) U) [IsMarkovKernel γ] {M δ : ℝ}
    (hM : ∀ x u, |P.c x u| ≤ M) {Δ : BelState X Y U N → ℝ}
    (hΔ_meas : Measurable Δ) (hΔ_bdd : ∃ C, ∀ z, |Δ z| ≤ C)
    (hΔ_step : ∀ z, Δ z ≤ (M / (1 - P.β)) * tvDist (filterBelief P N z.1 z.2 : Measure X)
      (filterBelief P N π z.2 : Measure X) +
      P.β * ∫ z₁, Δ z₁ ∂(coupledStateKernel (finMemBelKernel P N) γ z) + δ) :
    ∫ z, Δ z ∂(initBelLaw P N μ₀ γInit) ≤
      (M / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P N μ₀ π t + δ / (1 - P.β) := by
  obtain ⟨C, hC⟩ := hΔ_bdd
  have hne_bel : Nonempty (BelState X Y U N) := by
    by_contra hn; rw [not_nonempty_iff] at hn
    exact IsProbabilityMeasure.ne_zero (initBelLaw P N μ₀ γInit) (Measure.eq_zero_of_isEmpty _)
  have hne_u : Nonempty U := by
    by_contra hn; rw [not_nonempty_iff] at hn
    have h0 := measure_univ (μ := γ (Classical.arbitrary _))
    rw [Set.univ_eq_empty_iff.mpr hn, measure_empty] at h0; exact zero_ne_one h0
  have hM_nn : 0 ≤ M := (abs_nonneg (P.c (Classical.arbitrary X) (Classical.arbitrary U))).trans
    (hM _ _)
  have hdiv_nn : 0 ≤ M / (1 - P.β) := div_nonneg hM_nn (sub_nonneg.mpr P.hβ_lt_one.le)
  let Pγ := coupledStateKernel (finMemBelKernel P N) γ
  let ν₀ := initBelLaw P N μ₀ γInit
  let ν : ℕ → Measure (BelState X Y U N) := fun t ↦ ⇑((Pγ : Kernel _ _) ^ t) ∘ₘ ν₀
  have hν_prob : ∀ t, IsProbabilityMeasure (ν t) := fun t ↦ by
    have := isMarkovKernel_coupledStateKernel_pow (finMemBelKernel P N) γ t; infer_instance
  have htv_le : ∀ t, ∫ z, tvDist (filterBelief P N z.1 z.2 : Measure X)
      (filterBelief P N π z.2 : Measure X) ∂(ν t) ≤ filterStabilityCoeff P N μ₀ π t := fun t ↦ by
    let Q := mdpHistLaw (finMemBelKernel P N) ν₀ (HistPolicy.ofStationary γ)
    have hm_t : ν t = Q.map (fun ω ↦ (ω t).1) := by
      have hm := congrArg Measure.fst
        (mdpHistLaw_ofStationary_map_eval (finMemBelKernel P N) ν₀ γ t)
      have := isMarkovKernel_coupledStateKernel_pow (finMemBelKernel P N) γ t
      rw [Measure.fst_compProd] at hm
      change (Q.map (fun ω ↦ ω t)).map Prod.fst = ν t at hm
      rw [← hm, Measure.map_map measurable_fst (measurable_pi_apply t)]; rfl
    rw [hm_t, show (fun ω : ℕ → BelState X Y U N × U ↦ (ω t).1) = Prod.fst ∘ (fun ω ↦ ω t)
      from rfl, integral_map (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
      (measurable_tvDist_filterBelief P N π).aestronglyMeasurable]
    exact le_ciSup (f := fun p : InitPolicy Y U N × HistPolicy (BelState X Y U N) U ↦
      ∫ ω, tvDist (filterBelief P N (ω t).1.1 (ω t).1.2 : Measure X)
        (filterBelief P N π (ω t).1.2 : Measure X)
        ∂(mdpHistLaw (finMemBelKernel P N) (initBelLaw P N μ₀ p.1) p.2))
      ⟨2, Set.forall_mem_range.mpr fun p ↦ (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ tvDist_nonneg) (integrable_const 2) (ae_of_all _ fun ω ↦
          (tvDist_le_add).trans_eq (by rw [probReal_univ, probReal_univ]; norm_num))).trans_eq
        (by simp)⟩ ⟨γInit, HistPolicy.ofStationary γ⟩
  have hstep : ∀ t, ∫ z, Δ z ∂(ν t) ≤
      ((M / (1 - P.β)) * filterStabilityCoeff P N μ₀ π t + δ) +
        P.β * ∫ z, Δ z ∂(ν (t + 1)) := fun t ↦ by
    have := hν_prob t; have := hν_prob (t + 1)
    have hcomp : ∫ z, Δ z ∂(ν (t + 1)) = ∫ z, (∫ z₁, Δ z₁ ∂(Pγ z)) ∂(ν t) := by
      have := isMarkovKernel_coupledStateKernel_pow (finMemBelKernel P N) γ t
      have := isMarkovKernel_coupledStateKernel (finMemBelKernel P N) γ
      have hν_succ : ν (t + 1) = Pγ ∘ₘ ν t := by
        dsimp [ν]
        rw [show (Pγ : Kernel _ _) ^ (t + 1) = Pγ ∘ₖ (Pγ ^ t) from pow_succ' _ _,
          ← Measure.comp_assoc]
      rw [hν_succ]; exact Measure.integral_bind (Kernel.aemeasurable _) (int_abs hΔ_meas hC)
    have hitv := (int_abs (μ := ν t) (measurable_tvDist_filterBelief P N π) (C := 2) fun z ↦ by
      rw [abs_of_nonneg tvDist_nonneg]
      exact (tvDist_le_add).trans_eq (by rw [probReal_univ, probReal_univ]; norm_num)).const_mul
      (M / (1 - P.β))
    have hiP : Integrable (fun z ↦ P.β * ∫ z₁, Δ z₁ ∂(Pγ z)) (ν t) := by
      have := isMarkovKernel_coupledStateKernel (finMemBelKernel P N) γ
      exact (int_abs (μ := ν t) hΔ_meas.stronglyMeasurable.integral_kernel.measurable (C := C)
        fun z ↦ abs_integral_le_of_ae_le (ae_of_all _ hC)).const_mul P.β
    have hadd : ∫ z, ((M / (1 - P.β)) * tvDist (filterBelief P N z.1 z.2 : Measure X)
        (filterBelief P N π z.2 : Measure X) + P.β * ∫ z₁, Δ z₁ ∂(Pγ z) + δ) ∂(ν t) =
        (M / (1 - P.β)) * ∫ z, tvDist (filterBelief P N z.1 z.2 : Measure X)
          (filterBelief P N π z.2 : Measure X) ∂(ν t) + P.β * ∫ z, Δ z ∂(ν (t + 1)) + δ := by
      rw [integral_add
          (f := fun z ↦ (M / (1 - P.β)) * tvDist (filterBelief P N z.1 z.2 : Measure X)
            (filterBelief P N π z.2 : Measure X) + P.β * ∫ z₁, Δ z₁ ∂(Pγ z))
          (g := fun _ ↦ δ) (hitv.add hiP) (integrable_const δ),
        integral_add
          (f := fun z ↦ (M / (1 - P.β)) * tvDist (filterBelief P N z.1 z.2 : Measure X)
            (filterBelief P N π z.2 : Measure X))
          (g := fun z ↦ P.β * ∫ z₁, Δ z₁ ∂(Pγ z)) hitv hiP,
        integral_const_mul, integral_const_mul, ← hcomp, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hm := (integral_mono (int_abs hΔ_meas hC) ((hitv.add hiP).add (integrable_const δ))
      hΔ_step).trans_eq hadd
    linarith [mul_le_mul_of_nonneg_left (htv_le t) hdiv_nn]
  have hsumL : Summable fun t : ℕ ↦ P.β ^ t * ((M / (1 - P.β)) * filterStabilityCoeff P N μ₀ π t) :=
    ((summable_beta_pow_mul_filterStabilityCoeff P N μ₀ π).mul_left (M / (1 - P.β))).congr fun t ↦
      by ring
  have hsumD : Summable fun t : ℕ ↦ P.β ^ t * δ :=
    (summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one).mul_right δ
  have hg := geom_series_le_of_step P.hβ_nonneg P.hβ_lt_one (a := fun t ↦ ∫ z, Δ z ∂(ν t))
    (fun t ↦ by have := hν_prob t; exact abs_integral_le_of_ae_le (ae_of_all _ hC))
    hstep (by simpa only [mul_add] using hsumL.add hsumD)
  have h0 : ν 0 = ν₀ := by dsimp [ν]; rw [pow_zero]; exact Measure.id_comp
  simp_rw [mul_add] at hg
  rw [h0, hsumL.tsum_add hsumD, tsum_mul_right,
    tsum_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one] at hg
  have hL : ∑' t : ℕ, P.β ^ t * ((M / (1 - P.β)) * filterStabilityCoeff P N μ₀ π t) =
      (M / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P N μ₀ π t := by
    rw [← tsum_mul_left]; exact tsum_congr fun t ↦ by ring
  rw [hL, mul_comm _ δ, ← div_eq_mul_inv] at hg; exact hg

/-- **Proposition 6 (`\label{cont_bound}`, fixed-policy item)**: expected value discrepancy between
the $\pi$-approximate and true finite-memory belief-MDP under any finite-memory policy `γN`. -/
theorem cont_bound_policy (P : POMDP X Y U) (N : ℕ) (μ₀ π : ProbabilityMeasure X) {M : ℝ}
    (hM : ∀ x u, |P.c x u| ≤ M) (γInit : InitPolicy Y U N)
    (γN : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γN] :
    ∫ z, |approxPolicyValue P N π γN z.2 -
        belPolicyValue P N (γN.comap Prod.snd measurable_snd) z|
      ∂(initBelLaw P N μ₀ γInit) ≤
      (M / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P N μ₀ π t := by
  let γ : Kernel (BelState X Y U N) U := γN.comap Prod.snd measurable_snd
  let JN := approxPolicyValue P N π γN
  let J := belPolicyValue P N γ
  have hJN_eq : JN = mdpPolicyValue (approxFinMemCost P N π) (approxFinMemKernel P N π) γN P.β :=
    funext (approxPolicyValue_def P N π γN)
  have hJ_eq : J = mdpPolicyValue (finMemBelCost P N) (finMemBelKernel P N) γ P.β :=
    funext (belPolicyValue_def P N γ)
  have hJN_m : Measurable JN := by
    rw [hJN_eq]; exact measurable_mdpPolicyValue (measurable_approxFinMemCost P N π hM)
      (abs_approxFinMemCost_le P N π hM) P.hβ_nonneg P.hβ_lt_one
  have hJ_m : Measurable J := by
    rw [hJ_eq]; exact measurable_mdpPolicyValue (measurable_finMemBelCost P N hM)
      (abs_finMemBelCost_le P N hM) P.hβ_nonneg P.hβ_lt_one
  have hJN_b : ∀ h, |JN h| ≤ M / (1 - P.β) := by
    rw [hJN_eq]; exact abs_mdpPolicyValue_le (abs_approxFinMemCost_le P N π hM)
      P.hβ_nonneg P.hβ_lt_one
  have hJ_b : ∀ z, |J z| ≤ M / (1 - P.β) := by
    rw [hJ_eq]; exact abs_mdpPolicyValue_le (abs_finMemBelCost_le P N hM)
      P.hβ_nonneg P.hβ_lt_one
  let Δ : BelState X Y U N → ℝ := fun z ↦ |JN z.2 - J z|
  have hΔ_m : Measurable Δ := continuous_abs.measurable.comp ((hJN_m.comp measurable_snd).sub hJ_m)
  have hΔ_b : ∀ z, |Δ z| ≤ 2 * (M / (1 - P.β)) := fun z ↦ by
    rw [abs_abs]; exact (abs_sub_le (JN z.2) 0 (J z)).trans (by
      rw [sub_zero, zero_sub, abs_neg]; linarith [hJN_b z.2, hJ_b z])
  have hstep : ∀ z, Δ z ≤ (M / (1 - P.β)) * tvDist (filterBelief P N z.1 z.2 : Measure X)
      (filterBelief P N π z.2 : Measure X) +
      P.β * ∫ z₁, Δ z₁ ∂(coupledStateKernel (finMemBelKernel P N) γ z) + 0 := fun z ↦ by
    have hfpN := congrFun (approxBellmanOp_approxPolicyValue_eq P N π γN hM) z.2
    have hfp := congrFun (policyBellmanFun_mdpPolicyValue_eq (η := finMemBelKernel P N) (γ := γ)
      (measurable_finMemBelCost P N hM) (abs_finMemBelCost_le P N hM) P.hβ_nonneg P.hβ_lt_one) z
    rw [← hJ_eq] at hfp
    rw [approxBellmanOp_apply] at hfpN; rw [policyBellmanFun_apply] at hfp
    have hγz : γ z = γN z.2 := Kernel.comap_apply _ _ _
    let F₁ : U → ℝ := fun u ↦
      approxFinMemCost P N π z.2 u + P.β * ∫ h₁, JN h₁ ∂(approxFinMemKernel P N π (z.2, u))
    let F₂ : U → ℝ := fun u ↦
      finMemBelCost P N z u + P.β * ∫ z₁, J z₁ ∂(finMemBelKernel P N (z, u))
    let G : U → ℝ := fun u ↦ (M / (1 - P.β)) * tvDist (filterBelief P N z.1 z.2 : Measure X)
      (filterBelief P N π z.2 : Measure X) + P.β * ∫ z₁, Δ z₁ ∂(finMemBelKernel P N (z, u))
    have hF1_int : Integrable F₁ (γN z.2) := int_abs (((measurable_approxFinMemCost P N π hM).add
      ((hJN_m.stronglyMeasurable.integral_kernel).const_mul P.β).measurable).comp
      measurable_prodMk_left) (C := M + P.β * (M / (1 - P.β))) fun u ↦ (abs_add_le _ _).trans
        (add_le_add (abs_approxFinMemCost_le P N π hM z.2 u) (by
          rw [abs_mul, abs_of_nonneg P.hβ_nonneg]
          exact mul_le_mul_of_nonneg_left (abs_integral_le_of_ae_le (ae_of_all _ hJN_b))
            P.hβ_nonneg))
    have hF2_int : Integrable F₂ (γN z.2) := int_abs (((measurable_finMemBelCost P N hM).add
      ((hJ_m.stronglyMeasurable.integral_kernel).const_mul P.β).measurable).comp
      measurable_prodMk_left) (C := M + P.β * (M / (1 - P.β))) fun u ↦ (abs_add_le _ _).trans
        (add_le_add (abs_finMemBelCost_le P N hM z u) (by
          rw [abs_mul, abs_of_nonneg P.hβ_nonneg]
          exact mul_le_mul_of_nonneg_left (abs_integral_le_of_ae_le (ae_of_all _ hJ_b))
            P.hβ_nonneg))
    have hGi : Integrable (fun u ↦ P.β * ∫ z₁, Δ z₁ ∂(finMemBelKernel P N (z, u))) (γN z.2) :=
      (int_abs (μ := γN z.2) ((hΔ_m.stronglyMeasurable.integral_kernel
        (κ := finMemBelKernel P N)).comp_measurable (measurable_prodMk_left (x := z))).measurable
        (C := 2 * (M / (1 - P.β))) fun u ↦
        abs_integral_le_of_ae_le (ae_of_all _ hΔ_b)).const_mul P.β
    have hpw : ∀ u, |F₁ u - F₂ u| ≤ G u := fun u ↦ by
      have h1 := abs_cost_add_beta_integral_sub_le P N π hM z u hJN_m hJN_b
      have h2 : |P.β * ∫ z₁, JN z₁.2 ∂(finMemBelKernel P N (z, u)) -
          P.β * ∫ z₁, J z₁ ∂(finMemBelKernel P N (z, u))| ≤
          P.β * ∫ z₁, Δ z₁ ∂(finMemBelKernel P N (z, u)) := by
        have hJN2_int : Integrable (fun z₁ : BelState X Y U N ↦ JN z₁.2)
            (finMemBelKernel P N (z, u)) :=
          int_abs (hJN_m.comp measurable_snd) fun z₁ ↦ hJN_b z₁.2
        rw [← mul_sub, abs_mul, abs_of_nonneg P.hβ_nonneg, ← integral_sub hJN2_int
          (int_abs hJ_m hJ_b)]
        exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs P.hβ_nonneg
      exact (abs_sub_le (F₁ u) (finMemBelCost P N z u + P.β * ∫ z₁, JN z₁.2
        ∂(finMemBelKernel P N (z, u))) (F₂ u)).trans (by
          simpa only [F₁, F₂, add_sub_add_left_eq_sub, sub_add_sub_cancel] using add_le_add h1 h2)
    have hcomp := integral_coupledStateKernel (finMemBelKernel P N) γ hΔ_m hΔ_b z
    rw [hγz] at hcomp
    have hD : Δ z = |∫ u, F₁ u ∂(γN z.2) - ∫ u, F₂ u ∂(γN z.2)| := by
      dsimp only [Δ, JN]; rw [← hfpN, ← hfp, hγz]
    rw [hD, ← integral_sub hF1_int hF2_int]
    have hG_int : Integrable G (γN z.2) := (integrable_const _).add hGi
    refine abs_integral_le_integral_abs.trans
      ((integral_mono (hF1_int.sub hF2_int).abs hG_int hpw).trans_eq ?_)
    dsimp only [G]
    rw [integral_add (integrable_const _) hGi, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, ← hcomp, add_zero]
  simpa only [zero_div, add_zero] using
    bellman_telescoping_bound P N μ₀ π γInit γ hM hΔ_m ⟨_, hΔ_b⟩ hstep

/-- **Proposition 6 (`\label{cont_bound}`, optimal-value item)**: expected optimal value
discrepancy between the $\pi$-approximate finite-memory MDP and the true belief-MDP (with
countable/discrete action space admitting measurable $\delta$-optimal selectors). -/
theorem cont_bound_opt [Countable U] [Nonempty U] (P : POMDP X Y U) (N : ℕ)
    (μ₀ π : ProbabilityMeasure X) {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M)
    (γInit : InitPolicy Y U N) :
    ∫ z, |approxOptValue P N π z.2 - belOptValue P N z| ∂(initBelLaw P N μ₀ γInit) ≤
      (M / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P N μ₀ π t := by
  let VN := approxOptValue P N π
  let Vs := belOptValue P N
  have hVN_eq : VN = mdpOptValue (approxFinMemCost P N π) (approxFinMemKernel P N π) P.β :=
    funext (approxOptValue_def P N π)
  have hVs_eq : Vs = mdpOptValue (finMemBelCost P N) (finMemBelKernel P N) P.β :=
    funext fun z ↦ (belOptValue_def P N z).trans
      (mdpOptValue_def (finMemBelCost P N) (finMemBelKernel P N) P.β z).symm
  have hVN_m : Measurable VN := by
    rw [hVN_eq]; exact measurable_mdpOptValue (approxFinMemCost P N π)
      (approxFinMemKernel P N π) (measurable_approxFinMemCost P N π hM)
      (abs_approxFinMemCost_le P N π hM) P.hβ_nonneg P.hβ_lt_one
  have hVs_m : Measurable Vs := by
    rw [hVs_eq]; exact measurable_mdpOptValue (finMemBelCost P N) (finMemBelKernel P N)
      (measurable_finMemBelCost P N hM) (abs_finMemBelCost_le P N hM) P.hβ_nonneg P.hβ_lt_one
  have hVN_b : ∀ h, |VN h| ≤ M / (1 - P.β) := by
    rw [hVN_eq]; exact abs_mdpOptValue_le (abs_approxFinMemCost_le P N π hM)
      P.hβ_nonneg P.hβ_lt_one
  have hVs_b : ∀ z, |Vs z| ≤ M / (1 - P.β) := by
    rw [hVs_eq]; exact abs_mdpOptValue_le (abs_finMemBelCost_le P N hM)
      P.hβ_nonneg P.hβ_lt_one
  have hVN_fp := optBellmanFun_mdpOptValue_eq (approxFinMemCost P N π) (approxFinMemKernel P N π)
    (measurable_approxFinMemCost P N π hM) (abs_approxFinMemCost_le P N π hM)
    P.hβ_nonneg P.hβ_lt_one
  have hVs_fp := optBellmanFun_mdpOptValue_eq (finMemBelCost P N) (finMemBelKernel P N)
    (measurable_finMemBelCost P N hM) (abs_finMemBelCost_le P N hM) P.hβ_nonneg P.hβ_lt_one
  rw [← hVN_eq] at hVN_fp; rw [← hVs_eq] at hVs_fp
  let Δ : BelState X Y U N → ℝ := fun z ↦ |VN z.2 - Vs z|
  have hΔ_m : Measurable Δ := continuous_abs.measurable.comp ((hVN_m.comp measurable_snd).sub hVs_m)
  have hΔ_b : ∀ z, |Δ z| ≤ 2 * (M / (1 - P.β)) := fun z ↦ by
    rw [abs_abs]; exact (abs_sub_le (VN z.2) 0 (Vs z)).trans (by
      rw [sub_zero, zero_sub, abs_neg]; linarith [hVN_b z.2, hVs_b z])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε * (1 - P.β)
  have hδ : 0 < δ := mul_pos hε (sub_pos.mpr P.hβ_lt_one)
  obtain ⟨uN, huN_m, huN⟩ := exists_measurable_delta_opt_selector (approxFinMemCost P N π)
    (approxFinMemKernel P N π) (measurable_approxFinMemCost P N π hM)
    (abs_approxFinMemCost_le P N π hM) P.hβ_nonneg P.hβ_lt_one hδ
  obtain ⟨us, hus_m, hus⟩ := exists_measurable_delta_opt_selector (finMemBelCost P N)
    (finMemBelKernel P N) (measurable_finMemBelCost P N hM) (abs_finMemBelCost_le P N hM)
    P.hβ_nonneg P.hβ_lt_one hδ
  rw [← hVN_eq] at huN; rw [← hVs_eq] at hus
  let usw : BelState X Y U N → U := fun z ↦ if Vs z ≤ VN z.2 then us z else uN z.2
  have husw_m : Measurable usw := Measurable.ite
    (measurableSet_le hVs_m (hVN_m.comp measurable_snd)) hus_m (huN_m.comp measurable_snd)
  let γsw : Kernel (BelState X Y U N) U := Kernel.deterministic usw husw_m
  have hstep : ∀ z, Δ z ≤ (M / (1 - P.β)) * tvDist (filterBelief P N z.1 z.2 : Measure X)
      (filterBelief P N π z.2 : Measure X) +
      P.β * ∫ z₁, Δ z₁ ∂(coupledStateKernel (finMemBelKernel P N) γsw z) + δ := fun z ↦ by
    have hcomp := integral_coupledStateKernel (finMemBelKernel P N) γsw hΔ_m hΔ_b z
    rw [Kernel.deterministic_apply,
      integral_dirac' (fun u ↦ ∫ s₁, Δ s₁ ∂(finMemBelKernel P N (z, u))) (usw z)
      ((hΔ_m.stronglyMeasurable.integral_kernel (κ := finMemBelKernel P N)).comp_measurable
        (measurable_prodMk_left (x := z)))] at hcomp
    have h1 := abs_le.mp (abs_cost_add_beta_integral_sub_le P N π hM z (usw z) hVN_m hVN_b)
    have hi1 := int_abs (μ := finMemBelKernel P N (z, usw z)) (f := fun z₁ ↦ VN z₁.2)
      (hVN_m.comp measurable_snd) fun z₁ ↦ hVN_b z₁.2
    have hi2 := int_abs (μ := finMemBelKernel P N (z, usw z)) hVs_m hVs_b
    have hiΔ : Integrable Δ (finMemBelKernel P N (z, usw z)) := (hi1.sub hi2).abs
    have hVN_le (u : U) : VN z.2 ≤ approxFinMemCost P N π z.2 u +
        P.β * ∫ h₁, VN h₁ ∂(approxFinMemKernel P N π (z.2, u)) := by
      obtain ⟨hb, _⟩ := bddBelow_range_bellman (η := approxFinMemKernel P N π)
        (abs_approxFinMemCost_le P N π hM) P.hβ_nonneg hVN_b z.2
      calc VN z.2 = optBellmanFun (approxFinMemCost P N π) (approxFinMemKernel P N π) P.β VN z.2 :=
          (congrFun hVN_fp z.2).symm
        _ ≤ approxFinMemCost P N π z.2 u +
            P.β * ∫ h₁, VN h₁ ∂(approxFinMemKernel P N π (z.2, u)) := by
            rw [optBellmanFun_apply]; exact ciInf_le hb u
    have hVs_le (u : U) : Vs z ≤ finMemBelCost P N z u +
        P.β * ∫ z₁, Vs z₁ ∂(finMemBelKernel P N (z, u)) := by
      obtain ⟨hb, _⟩ := bddBelow_range_bellman (η := finMemBelKernel P N)
        (abs_finMemBelCost_le P N hM) P.hβ_nonneg hVs_b z
      calc Vs z = optBellmanFun (finMemBelCost P N) (finMemBelKernel P N) P.β Vs z :=
          (congrFun hVs_fp z).symm
        _ ≤ finMemBelCost P N z u + P.β * ∫ z₁, Vs z₁ ∂(finMemBelKernel P N (z, u)) := by
            rw [optBellmanFun_apply]; exact ciInf_le hb u
    rw [hcomp]
    by_cases hle : Vs z ≤ VN z.2
    · have husw : usw z = us z := by simp [usw, hle]
      have hus' := hus z; rw [← husw] at hus'
      have hβ_le := mul_le_mul_of_nonneg_left (integral_mono (f := fun z₁ ↦ VN z₁.2 - Vs z₁)
        (hi1.sub hi2) hiΔ fun z₁ ↦ le_abs_self _) P.hβ_nonneg
      rw [integral_sub hi1 hi2, mul_sub] at hβ_le
      dsimp only [Δ] at hβ_le
      dsimp [Δ]; rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hVN_le (usw z), hus', h1.2, hβ_le]
    · have husw : usw z = uN z.2 := by simp [usw, hle]
      have huN' := huN z.2; rw [← husw] at huN'
      have hβ_le := mul_le_mul_of_nonneg_left (integral_mono (f := fun z₁ ↦ Vs z₁ - VN z₁.2)
        (hi2.sub hi1) hiΔ fun z₁ ↦ by dsimp [Δ]; rw [abs_sub_comm]; exact le_abs_self _)
        P.hβ_nonneg
      rw [integral_sub hi2 hi1, mul_sub] at hβ_le
      dsimp only [Δ] at hβ_le
      dsimp [Δ]; rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle)), neg_sub]
      linarith [hVs_le (usw z), huN', h1.1, hβ_le]
  have hdiv : δ / (1 - P.β) = ε := by dsimp [δ]; field_simp [(sub_pos.mpr P.hβ_lt_one).ne']
  simpa only [hdiv] using bellman_telescoping_bound P N μ₀ π γInit γsw hM hΔ_m ⟨_, hΔ_b⟩ hstep

end FilterStabilityAndProp6

/-! ### Concrete Finite POMDP Witness -/

section ConcreteWitness

/-- Non-degenerate 2-state noisy-channel finite POMDP witness (`Fin 2`, `N = 1`, `β = 1/2`,
`μ₀ ≠ π`) instantiating both items of Proposition 6 (`cont_bound_policy` and `cont_bound_opt`). -/
theorem exists_finite_pomdp_witness :
    ∃ (P : POMDP (Fin 2) (Fin 2) (Fin 2)) (μ₀ π : ProbabilityMeasure (Fin 2))
      (γInit : InitPolicy (Fin 2) (Fin 2) 1) (γN : Kernel (FinMemHistory (Fin 2) (Fin 2) 1) (Fin 2))
      (_ : IsMarkovKernel γN), P.β = 1 / 2 ∧ μ₀ ≠ π ∧ (∀ x u, |P.c x u| ≤ 1) ∧
      (∫ z, |approxPolicyValue P 1 π γN z.2 -
          belPolicyValue P 1 (γN.comap Prod.snd measurable_snd) z| ∂(initBelLaw P 1 μ₀ γInit) ≤
        (1 / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P 1 μ₀ π t) ∧
      (∫ z, |approxOptValue P 1 π z.2 - belOptValue P 1 z| ∂(initBelLaw P 1 μ₀ γInit) ≤
        (1 / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P 1 μ₀ π t) := by
  let T : Kernel (Fin 2 × Fin 2) (Fin 2) :=
    ⟨fun p ↦ (3 / 4 : ℝ≥0∞) • Measure.dirac (p.1 + p.2) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (p.1 + p.2 + 1), measurable_of_countable _⟩
  let O : Kernel (Fin 2) (Fin 2) :=
    ⟨fun x ↦ (3 / 4 : ℝ≥0∞) • Measure.dirac x +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (x + 1), measurable_of_countable _⟩
  have hT : IsMarkovKernel T := ⟨fun _ ↦ ⟨by
    simp only [T, Kernel.coe_mk, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩⟩
  have hO : IsMarkovKernel O := ⟨fun _ ↦ ⟨by
    simp only [O, Kernel.coe_mk, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩⟩
  let P : POMDP (Fin 2) (Fin 2) (Fin 2) :=
    ⟨T, hT, O, hO, fun x u ↦ if x = u then 0 else 1, measurable_of_countable _, 1 / 2,
      by norm_num, by norm_num⟩
  let μ₀ : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 0, inferInstance⟩
  let π : ProbabilityMeasure (Fin 2) :=
    ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1,
      ⟨by simp [smul_eq_mul, ENNReal.inv_two_add_inv_two]⟩⟩
  have hne : μ₀ ≠ π := fun h ↦ by
    have h1 := congrArg (fun m : ProbabilityMeasure (Fin 2) ↦ (m : Measure (Fin 2)) {1}) h
    simp [μ₀, π] at h1
    exact ENNReal.inv_ne_zero.mpr (by norm_num) h1.symm
  let γInit : InitPolicy (Fin 2) (Fin 2) 1 :=
    ⟨fun _ _ ↦ Kernel.deterministic (fun _ ↦ 0) measurable_const, fun _ _ ↦ inferInstance⟩
  let γN : Kernel (FinMemHistory (Fin 2) (Fin 2) 1) (Fin 2) :=
    Kernel.deterministic (fun h ↦ h.1 (Fin.last 1)) ((measurable_pi_apply _).comp measurable_fst)
  have hc : ∀ x u, |P.c x u| ≤ 1 := fun x u ↦ by dsimp [P]; split_ifs <;> norm_num
  exact ⟨P, μ₀, π, γInit, γN, inferInstance, rfl, hne, hc,
    cont_bound_policy P 1 μ₀ π hc γInit γN, cont_bound_opt P 1 μ₀ π hc γInit⟩

end ConcreteWitness

end Papers.arxiv_2601_00151
