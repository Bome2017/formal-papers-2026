module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_27718.Defs
public import TauCeti.Probability.Distributions.FisherSnedecor.Basic
import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2603_27718.PairMeasures
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.FisherSnedecor.Cdf
import TauCeti.Probability.Distributions.FisherSnedecor.ChiSquared
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Distributions.Sums

/-!
# Unbalanced Two-Group Strata

This module formalizes the unbalanced two-group stratum examples in Section 6.3 (`secTwoGroup`,
`exampleGamma`, `inducedRepl20261115.tex`, lines 630–647) of H. S. Battey and N. Reid, *Induced
replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms:
* Normal two-group stratum mean difference (`hasLaw_normalStratumMeanDiff`) and counterexample to
  the printed variance formula `τ r₀ r₁ / (r₀ + r₁)` (`inducedRepl20261115.tex`, line 634;
  persists in v3) (`normalStratumMeanDiff_variance_counterexample`).
* Poisson two-group stratum sums, `γ`-free conditional Binomial distribution
  (`hasLaw_poissonStratumSums_and_condBinomial`), and strict monotonicity / identifiability of the
  conditional Binomial survival probability in `ψ` (`strictMonoOn_binomial_tail_poissonStratum`).
* Unbalanced Gamma stratum sums, F-ratio statistic (`gammaStratumFStat`), `F_{2r₁, 2r₀}` pivot
  (`hasLaw_gammaStratumSums_and_FStat`), and `IsParamNuisanceFreeTransform` instantiation
  (`isParamNuisanceFreeTransform_gammaStratum`).
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology unitInterval

/-! ### Unbalanced two-group strata (`secTwoGroup`, `exampleGamma`) -/

private theorem iIndepFun_elim_left {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {r₁ r₀ : ℕ} {Y₁ : Fin r₁ → Ω → M} {Y₀ : Fin r₀ → Ω → M}
    (h : iIndepFun (Sum.elim Y₁ Y₀) P) : iIndepFun Y₁ P := by
  have h' := h.precomp Sum.inl_injective; exact h'

private theorem iIndepFun_elim_right {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {r₁ r₀ : ℕ} {Y₁ : Fin r₁ → Ω → M} {Y₀ : Fin r₀ → Ω → M}
    (h : iIndepFun (Sum.elim Y₁ Y₀) P) : iIndepFun Y₀ P := by
  have h' := h.precomp Sum.inr_injective; exact h'

private theorem indepFun_sum_elim_sum {Ω M : Type*} [MeasurableSpace Ω] [AddCommMonoid M]
    [MeasurableSpace M] [MeasurableAdd₂ M] {P : Measure Ω} {r₁ r₀ : ℕ}
    {Y₁ : Fin r₁ → Ω → M} {Y₀ : Fin r₀ → Ω → M} (hIndep : iIndepFun (Sum.elim Y₁ Y₀) P)
    (hY₁ : ∀ i, AEMeasurable (Y₁ i) P) (hY₀ : ∀ j, AEMeasurable (Y₀ j) P) :
    IndepFun (fun ω ↦ ∑ i, Y₁ i ω) (fun ω ↦ ∑ j, Y₀ j ω) P := by
  let S : Finset (Fin r₁ ⊕ Fin r₀) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let T : Finset (Fin r₁ ⊕ Fin r₀) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hST := hIndep.indepFun_finset₀ S T (by simp [S, T, Finset.disjoint_left])
    (fun k ↦ by cases k with | inl i => exact hY₁ i | inr j => exact hY₀ j)
  have hmS : Measurable (fun f : S → M ↦ ∑ i : Fin r₁, f ⟨Sum.inl i, by simp [S]⟩) :=
    Finset.univ.measurable_sum fun i _ ↦ measurable_pi_apply _
  have hmT : Measurable (fun f : T → M ↦ ∑ j : Fin r₀, f ⟨Sum.inr j, by simp [T]⟩) :=
    Finset.univ.measurable_sum fun j _ ↦ measurable_pi_apply _
  exact hST.comp hmS hmT

private theorem hasLaw_sum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hIndep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal μ v) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal (Fintype.card ι * μ) (Fintype.card ι * v)) P := by
  classical
  suffices ∀ s : Finset ι,
      HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (s.card * μ) (s.card * v)) P by
    simpa using this Finset.univ
  intro s; induction s using Finset.induction with
  | empty =>
    exact ⟨aemeasurable_const, by simp [Measure.map_const, measure_univ, gaussianReal_zero_var]⟩
  | @insert a s ha ih =>
    have hfs := hIndep.indepFun_finset₀ ({a} : Finset ι) s
      (Finset.disjoint_singleton_left.mpr ha) (fun i ↦ (hX i).aemeasurable)
    have hm1 : Measurable (fun f : ({a} : Finset ι) → ℝ ↦ f ⟨a, Finset.mem_singleton_self a⟩) :=
      measurable_pi_apply _
    have hm2 : Measurable (fun f : s → ℝ ↦ ∑ i : s, f i) :=
      Finset.univ.measurable_sum fun i _ ↦ measurable_pi_apply i
    have hsum_eq : (fun ω ↦ ∑ i : s, X i.1 ω) = fun ω ↦ ∑ i ∈ s, X i ω :=
      funext fun ω ↦ Finset.sum_coe_sort s fun i ↦ X i ω
    have hind_pair : IndepFun (X a) (fun ω ↦ ∑ i ∈ s, X i ω) P := hsum_eq ▸ hfs.comp hm1 hm2
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = X a + fun ω ↦ ∑ i ∈ s, X i ω := by
      ext ω; simp [Finset.sum_insert ha]
    refine ⟨by rw [hfun]; exact (hX a).aemeasurable.add ih.aemeasurable, ?_⟩
    rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hind_pair (hX a) ih,
      Finset.card_insert_of_notMem ha]; push_cast; congr 1 <;> ring

/-- Repaired Gaussian two-group stratum mean-difference law with variance `τ (r₀ + r₁) / (r₀ r₁)`.
-/
theorem hasLaw_normalStratumMeanDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r₁ r₀ : ℕ} (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀) {γ ψ_star : ℝ} {τ : ℝ≥0}
    {Y₁ : Fin r₁ → Ω → ℝ} {Y₀ : Fin r₀ → Ω → ℝ} (hIndep : iIndepFun (Sum.elim Y₁ Y₀) P)
    (hY₁ : ∀ i, HasLaw (Y₁ i) (gaussianReal (γ + ψ_star) τ) P)
    (hY₀ : ∀ j, HasLaw (Y₀ j) (gaussianReal γ τ) P) :
    HasLaw (fun ω ↦ (∑ i, Y₁ i ω) / (r₁ : ℝ) - (∑ j, Y₀ j ω) / (r₀ : ℝ))
      (gaussianReal ψ_star (τ * (((r₀ : ℝ≥0) + r₁) / (r₀ * r₁)))) P ∧
    Var[fun ω ↦ (∑ i, Y₁ i ω) / (r₁ : ℝ) - (∑ j, Y₀ j ω) / (r₀ : ℝ); P] =
      (τ : ℝ) * (((r₀ : ℝ) + r₁) / ((r₀ : ℝ) * r₁)) := by
  have i₀ : Fin r₁ := ⟨0, hr₁⟩
  have _ : IsProbabilityMeasure P := ⟨by
    have h := congrArg (fun μ : Measure ℝ ↦ μ univ) (hY₁ i₀).map_eq
    rw [Measure.map_apply_of_aemeasurable (hY₁ i₀).aemeasurable MeasurableSet.univ,
      preimage_univ] at h; rw [h, measure_univ]⟩
  have hsum₁ := hasLaw_sum_gaussianReal (iIndepFun_elim_left hIndep) hY₁
  have hsum₀ := hasLaw_sum_gaussianReal (iIndepFun_elim_right hIndep) hY₀
  simp only [Fintype.card_fin] at hsum₁ hsum₀
  have hr₁_ne : (r₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr₀_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbar₁ : HasLaw (fun ω ↦ (∑ i, Y₁ i ω) / (r₁ : ℝ))
      (gaussianReal (γ + ψ_star) (τ / r₁)) P := by
    convert gaussianReal_div_const hsum₁ (r₁ : ℝ) using 1; congr 1
    · field_simp [hr₁_ne]
    · ext; push_cast; field_simp [hr₁_ne]
  have hbar₀ : HasLaw (fun ω ↦ -((∑ j, Y₀ j ω) / (r₀ : ℝ)))
      (gaussianReal (-γ) (τ / r₀)) P := by
    refine gaussianReal_neg ?_
    convert gaussianReal_div_const hsum₀ (r₀ : ℝ) using 1; congr 1
    · field_simp [hr₀_ne]
    · ext; push_cast; field_simp [hr₀_ne]
  have hm_div₁ : Measurable (fun x : ℝ ↦ x / (r₁ : ℝ)) := by fun_prop
  have hm_div₀ : Measurable (fun x : ℝ ↦ -(x / (r₀ : ℝ))) := by fun_prop
  have hind_bars : IndepFun (fun ω ↦ (∑ i, Y₁ i ω) / (r₁ : ℝ))
      (fun ω ↦ -((∑ j, Y₀ j ω) / (r₀ : ℝ))) P :=
    (indepFun_sum_elim_sum hIndep (fun i ↦ (hY₁ i).aemeasurable)
      (fun j ↦ (hY₀ j).aemeasurable)).comp hm_div₁ hm_div₀
  have hdiff : HasLaw (fun ω ↦ (∑ i, Y₁ i ω) / (r₁ : ℝ) - (∑ j, Y₀ j ω) / (r₀ : ℝ))
      (gaussianReal ψ_star (τ * (((r₀ : ℝ≥0) + r₁) / (r₀ * r₁)))) P := by
    have hfun : (fun ω ↦ (∑ i, Y₁ i ω) / (r₁ : ℝ) - (∑ j, Y₀ j ω) / (r₀ : ℝ)) =
        (fun ω ↦ (∑ i, Y₁ i ω) / (r₁ : ℝ)) + (fun ω ↦ -((∑ j, Y₀ j ω) / (r₀ : ℝ))) := by
      ext ω; simp [Pi.add_apply, sub_eq_add_neg]
    refine ⟨by rw [hfun]; exact hbar₁.aemeasurable.add hbar₀.aemeasurable, ?_⟩
    rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hind_bars hbar₁ hbar₀]
    congr 1; · ring
    · ext; push_cast; field_simp [hr₁_ne, hr₀_ne]
  refine ⟨hdiff, ?_⟩
  rw [← variance_id_map hdiff.aemeasurable, hdiff.map_eq, variance_id_gaussianReal]; push_cast; rfl

/-- Counterexample refuting the printed Normal two-group variance `τ r₀ r₁ / (r₀ + r₁)`
(Section 6.3, `secTwoGroup`, `inducedRepl20261115.tex`, line 634; persists in v3). -/
theorem normalStratumMeanDiff_variance_counterexample (γ ψ_star : ℝ) :
    Var[fun y : ℝ × ℝ ↦ y.1 - y.2;
      (gaussianReal (γ + ψ_star) 1).prod (gaussianReal γ 1)] = 2 ∧
    (2 : ℝ) ≠ (1 : ℝ) * (1 * 1) / (1 + 1) := by
  let P := (gaussianReal (γ + ψ_star) 1).prod (gaussianReal γ 1)
  have h1 : HasLaw Prod.fst (gaussianReal (γ + ψ_star) 1) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have h2 : HasLaw (fun y : ℝ × ℝ ↦ -y.2) (gaussianReal (-γ) 1) P :=
    gaussianReal_neg ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hind_fst_snd : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
    rw [show Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t from rfl,
      show Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) by ext; simp,
      show Prod.snd ⁻¹' t = (univ : Set ℝ) ×ˢ t by ext; simp]; simp [P, Measure.prod_prod]
  have hind' : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (fun y : ℝ × ℝ ↦ -y.2) P :=
    hind_fst_snd.comp measurable_id measurable_neg
  have hdiff : P.map (fun y : ℝ × ℝ ↦ y.1 - y.2) = gaussianReal ψ_star 2 := by
    have hfun : (fun y : ℝ × ℝ ↦ y.1 - y.2) = Prod.fst + (fun y : ℝ × ℝ ↦ -y.2) := by
      ext y; simp [Pi.add_apply, sub_eq_add_neg]
    rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hind' h1 h2]; congr 1
    · ring
    · norm_num
  refine ⟨?_, by norm_num⟩
  rw [← variance_id_map (by fun_prop), hdiff, variance_id_gaussianReal]; norm_num

/-- Poisson two-group stratum sums and `γ`-free conditional Binomial distribution. -/
theorem hasLaw_poissonStratumSums_and_condBinomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r₁ r₀ : ℕ} (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀) {γ ψ_star : ℝ≥0} (hγ : 0 < γ) (hψ : 0 < ψ_star)
    {Y₁ : Fin r₁ → Ω → ℕ} {Y₀ : Fin r₀ → Ω → ℕ} (hIndep : iIndepFun (Sum.elim Y₁ Y₀) P)
    (hY₁ : ∀ i, HasLaw (Y₁ i) (poissonMeasure (γ * ψ_star)) P)
    (hY₀ : ∀ j, HasLaw (Y₀ j) (poissonMeasure γ) P) (s : ℕ) :
    HasLaw (fun ω ↦ ∑ i, Y₁ i ω) (poissonMeasure (r₁ * γ * ψ_star)) P ∧
    HasLaw (fun ω ↦ ∑ j, Y₀ j ω) (poissonMeasure (r₀ * γ)) P ∧
    (cond P {ω | (∑ i, Y₁ i ω) + (∑ j, Y₀ j ω) = s}).map (fun ω ↦ ∑ i, Y₁ i ω) =
      binomial s ⟨((r₁ : ℝ) * ψ_star) / ((r₁ : ℝ) * ψ_star + r₀),
        ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r₀])
          (by positivity)⟩⟩ := by
  have hS₁ : HasLaw (fun ω ↦ ∑ i, Y₁ i ω) (poissonMeasure (r₁ * γ * ψ_star)) P := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using
      (iIndepFun_elim_left hIndep).hasLaw_sum_poissonMeasure (s := Finset.univ) fun i _ ↦ hY₁ i
  have hS₀ : HasLaw (fun ω ↦ ∑ j, Y₀ j ω) (poissonMeasure (r₀ * γ)) P := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (iIndepFun_elim_right hIndep).hasLaw_sum_poissonMeasure (s := Finset.univ) fun j _ ↦ hY₀ j
  refine ⟨hS₁, hS₀, ?_⟩
  have hind := indepFun_sum_elim_sum hIndep (fun i ↦ (hY₁ i).aemeasurable)
    (fun j ↦ (hY₀ j).aemeasurable)
  let S₁ := fun ω ↦ ∑ i, Y₁ i ω; let S₀ := fun ω ↦ ∑ j, Y₀ j ω
  have hS_add := hind.hasLaw_add_poissonMeasure hS₁ hS₀
  let p : unitInterval := ⟨((r₁ : ℝ) * ψ_star) / ((r₁ : ℝ) * ψ_star + r₀),
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r₀]) (by positivity)⟩⟩
  have i₀ : Fin r₁ := ⟨0, hr₁⟩
  have _ : IsProbabilityMeasure P := ⟨by
    have h := congrArg (fun μ : Measure ℕ ↦ μ univ) (hY₁ i₀).map_eq
    rw [Measure.map_apply_of_aemeasurable (hY₁ i₀).aemeasurable MeasurableSet.univ,
      preimage_univ] at h; rw [h, measure_univ]⟩
  let A : Set Ω := (S₁ + S₀) ⁻¹' {s}
  have hA_null : NullMeasurableSet A P :=
    hS_add.aemeasurable.nullMeasurable (measurableSet_singleton s)
  have hPA : P A = poissonMeasure (r₁ * γ * ψ_star + r₀ * γ) {s} := by
    rw [← hS_add.map_eq,
      Measure.map_apply_of_aemeasurable hS_add.aemeasurable (measurableSet_singleton s)]
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hS₁_ac : AEMeasurable S₁ (cond P A) := hS₁.aemeasurable.mono_ac cond_absolutelyContinuous
  change ((cond P A).map S₁) {k} = _
  rw [Measure.map_apply_of_aemeasurable hS₁_ac (measurableSet_singleton k),
    ← cond_toMeasurable_eq, cond_apply (measurableSet_toMeasurable P A), measure_toMeasurable,
    measure_congr (hA_null.toMeasurable_ae_eq.inter EventuallyEqSet.rfl)]
  by_cases hks : k ≤ s
  · have hinter : A ∩ S₁ ⁻¹' {k} = S₁ ⁻¹' {k} ∩ S₀ ⁻¹' {s - k} := by
      ext ω; simp only [A, mem_inter_iff, mem_preimage, Pi.add_apply, mem_singleton_iff]; omega
    rw [hinter, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k)
      (measurableSet_singleton (s - k)), hPA,
      show P (S₁ ⁻¹' {k}) = poissonMeasure (r₁ * γ * ψ_star) {k} by
        rw [← hS₁.map_eq,
          Measure.map_apply_of_aemeasurable hS₁.aemeasurable (measurableSet_singleton k)],
      show P (S₀ ⁻¹' {s - k}) = poissonMeasure (r₀ * γ) {s - k} by
        rw [← hS₀.map_eq,
          Measure.map_apply_of_aemeasurable hS₀.aemeasurable (measurableSet_singleton (s - k))],
      poissonMeasure_singleton, poissonMeasure_singleton, poissonMeasure_singleton,
      binomial_singleton]
    set lam₁ : ℝ := ((r₁ * γ * ψ_star : ℝ≥0) : ℝ); set lam₀ : ℝ := ((r₀ * γ : ℝ≥0) : ℝ)
    have hlam₁ : 0 < lam₁ :=
      NNReal.coe_pos.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hγ) hψ)
    have hlam₀ : 0 < lam₀ := NNReal.coe_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hγ)
    have hden_pos : 0 < Real.exp (-(lam₁ + lam₀)) * (lam₁ + lam₀) ^ s / (s.factorial : ℝ) := by
      positivity
    rw [show (((r₁ * γ * ψ_star + r₀ * γ : ℝ≥0) : ℝ)) = lam₁ + lam₀ by simp [lam₁, lam₀],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos hden_pos,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hp_val : (p : ℝ) = lam₁ / (lam₁ + lam₀) := by
      simp only [p, lam₁, lam₀, NNReal.coe_mul, NNReal.coe_natCast]
      field_simp [NNReal.coe_ne_zero.mpr hγ.ne', (by positivity : (r₁ : ℝ) * ψ_star + r₀ ≠ 0),
        (by positivity : (r₁ : ℝ) * γ * ψ_star + r₀ * γ ≠ 0)]
    have h1p_val : 1 - (p : ℝ) = lam₀ / (lam₁ + lam₀) := by
      rw [hp_val]; field_simp [(add_pos hlam₁ hlam₀).ne']; ring
    have hchoose : (s.choose k : ℝ) =
        (s.factorial : ℝ) / ((k.factorial : ℝ) * ((s - k).factorial : ℝ)) := by
      rw [Nat.choose_eq_factorial_div_factorial hks,
        Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hks) (by positivity)]
      push_cast; rfl
    have hpow : (lam₁ + lam₀) ^ s = (lam₁ + lam₀) ^ k * (lam₁ + lam₀) ^ (s - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hks]
    have hexp : Real.exp (-(lam₁ + lam₀)) = Real.exp (-lam₁) * Real.exp (-lam₀) := by
      rw [neg_add, Real.exp_add]
    rw [h1p_val, hp_val, hchoose, div_pow, div_pow, hpow, hexp]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - k)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s), Real.exp_ne_zero (-lam₁),
      Real.exp_ne_zero (-lam₀), pow_ne_zero k (add_pos hlam₁ hlam₀).ne',
      pow_ne_zero (s - k) (add_pos hlam₁ hlam₀).ne']
  · have hempty : A ∩ S₁ ⁻¹' {k} = ∅ := by
      ext ω; simp only [A, mem_inter_iff, mem_preimage, Pi.add_apply, mem_singleton_iff,
        mem_empty_iff_false, iff_false]; omega
    rw [hempty, measure_empty, mul_zero, binomial_singleton,
      Nat.choose_eq_zero_of_lt (not_le.mp hks)]; simp

private theorem choose_succ_mul_succ (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k; have h2 := ih (k + 1)
      have h3 := Nat.choose_succ_succ n k
      have h4 := Nat.choose_succ_succ (n + 1) (k + 1)
      simp only [Nat.succ_eq_add_one] at h3 h4
      nlinarith

private theorem choose_mul_eq_mul_choose_pred {s j : ℕ} (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    s.choose j * j = s * (s - 1).choose (j - 1) := by
  have hs : s = (s - 1) + 1 := by omega
  have hj : j = (j - 1) + 1 := by omega
  rw [hs, hj]; exact choose_succ_mul_succ (s - 1) (j - 1)

private theorem choose_mul_sub_eq_mul_choose {s j : ℕ} (hjs : j < s) :
    s.choose j * (s - j) = s * (s - 1).choose j := by
  have h1 := choose_mul_eq_mul_choose_pred (s := s) (j := s - j) (by omega) (by omega)
  rwa [Nat.choose_symm hjs.le, show s - j - 1 = s - 1 - j by omega,
    Nat.choose_symm (by omega : j ≤ s - 1)] at h1

private theorem sum_Ico_sub_succ (f : ℕ → ℝ) {k s : ℕ} (hks : k ≤ s) :
    ∑ i ∈ Finset.Ico k s, (f i - f (i + 1)) = f k - f s := by
  induction s, hks using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [Finset.sum_Ico_succ_top hkn, ih]; ring

private theorem strictMonoOn_binomial_tail_prob {s k : ℕ} (hks : k < s) :
    StrictMonoOn (fun x : ℝ ↦
      ∑ j ∈ Finset.Icc (k + 1) s, (s.choose j : ℝ) * x ^ j * (1 - x) ^ (s - j)) (Ioo 0 1) := by
  let S : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.Icc (k + 1) s, (s.choose j : ℝ) * x ^ j * (1 - x) ^ (s - j)
  let a : ℕ → ℝ → ℝ := fun i x ↦
    if i < s then (s : ℝ) * ((s - 1).choose i : ℝ) * x ^ i * (1 - x) ^ (s - 1 - i) else 0
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt S (a k x) x := fun x hx ↦ by
    have hterm : ∀ j ∈ Finset.Icc (k + 1) s,
        HasDerivAt (fun t : ℝ ↦ (s.choose j : ℝ) * t ^ j * (1 - t) ^ (s - j))
          (a (j - 1) x - a j x) x := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hj1 : 1 ≤ j := by omega
      have hjs : j ≤ s := hj.2
      have h1 : HasDerivAt (fun t : ℝ ↦ (s.choose j : ℝ) * t ^ j)
          ((s.choose j : ℝ) * ((j : ℝ) * x ^ (j - 1))) x :=
        (hasDerivAt_pow j x).const_mul _
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (s - j))
          (((s - j : ℕ) : ℝ) * (1 - x) ^ (s - j - 1) * (-1)) x := by
        have hc := (hasDerivAt_pow (s - j) (1 - x)).comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
        exact hc.congr_deriv (by ring)
      refine (h1.mul h2).congr_deriv ?_
      have hpred : j - 1 < s := by omega
      have hc1 : (s.choose j : ℝ) * (j : ℝ) = (s : ℝ) * ((s - 1).choose (j - 1) : ℝ) := by
        exact_mod_cast choose_mul_eq_mul_choose_pred hj1 hjs
      by_cases hlt : j < s
      · have hc2 : (s.choose j : ℝ) * ((s - j : ℕ) : ℝ) = (s : ℝ) * ((s - 1).choose j : ℝ) := by
          exact_mod_cast choose_mul_sub_eq_mul_choose hlt
        have hexp1 : s - j = s - 1 - (j - 1) := by omega
        have hexp2 : s - j - 1 = s - 1 - j := by omega
        simp only [a, hpred, hlt, ↓reduceIte]
        calc (s.choose j : ℝ) * ((j : ℝ) * x ^ (j - 1)) * (1 - x) ^ (s - j) +
              (s.choose j : ℝ) * x ^ j * (((s - j : ℕ) : ℝ) * (1 - x) ^ (s - j - 1) * -1)
            = ((s.choose j : ℝ) * (j : ℝ)) * x ^ (j - 1) * (1 - x) ^ (s - j) -
                ((s.choose j : ℝ) * ((s - j : ℕ) : ℝ)) * x ^ j * (1 - x) ^ (s - j - 1) := by ring
          _ = (s : ℝ) * ((s - 1).choose (j - 1) : ℝ) * x ^ (j - 1) * (1 - x) ^ (s - 1 - (j - 1)) -
                (s : ℝ) * ((s - 1).choose j : ℝ) * x ^ j * (1 - x) ^ (s - 1 - j) := by
              rw [hc1, hc2, hexp2, hexp1]
      · have heq : j = s := by omega
        subst j
        simp only [a, hpred, lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero,
          add_zero, pow_zero, mul_one, sub_zero, show s - 1 - (s - 1) = 0 by omega]
        rw [← mul_assoc, hc1]
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    have hbij : ∑ j ∈ Finset.Icc (k + 1) s, (a (j - 1) x - a j x) =
        ∑ i ∈ Finset.Ico k s, (a i x - a (i + 1) x) := by
      refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂; dsimp only at h; omega
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_Ico] at hi
        exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
          dsimp only; omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
    rw [hbij, sum_Ico_sub_succ (fun i ↦ a i x) hks.le]
    simp [a]
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hderiv x hx).deriv]
  simp only [a, hks, ↓reduceIte]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < ((s - 1).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hx0 : 0 < x := hx.1
  positivity

/-- Strict monotonicity and parameter identifiability of the conditional Binomial survival
probability `(binomial s (p ψ)).real (Ioi k)` in `ψ > 0` for Poisson two-group strata (`1 ≤ r₁`,
`1 ≤ r₀`, `k < s`). -/
theorem strictMonoOn_binomial_tail_poissonStratum {r₁ r₀ s k : ℕ} (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀)
    (hks : k < s) :
    let p : ℝ≥0 → unitInterval := fun ψ ↦
      ⟨((r₁ : ℝ) * ψ) / ((r₁ : ℝ) * ψ + r₀),
        ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r₀])
          (by positivity)⟩⟩
    StrictMonoOn (fun ψ : ℝ≥0 ↦ (binomial s (p ψ)).real (Ioi k)) (Ioi 0) ∧
    ∀ {ψ₁ ψ₂ : ℝ≥0}, 0 < ψ₁ → 0 < ψ₂ → binomial s (p ψ₁) = binomial s (p ψ₂) → ψ₁ = ψ₂ := by
  intro p
  have hreal_eq : ∀ ψ : ℝ≥0, (binomial s (p ψ)).real (Ioi k) =
      ∑ j ∈ Finset.Icc (k + 1) s,
        (s.choose j : ℝ) * ((p ψ : ℝ) ^ j) * (1 - (p ψ : ℝ)) ^ (s - j) := fun ψ ↦ by
    have hset : Ioi k = ((Finset.Icc (k + 1) s : Finset ℕ) : Set ℕ) ∪ Ioi s := by
      ext j; simp only [mem_Ioi, mem_union, Finset.mem_coe, Finset.mem_Icc]; omega
    have hdisj : Disjoint (((Finset.Icc (k + 1) s : Finset ℕ) : Set ℕ)) (Ioi s) :=
      disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj1; simp only [mem_Ioi] at hj2; omega
    have htail0 : binomial s (p ψ) (Ioi s) = 0 := by
      rw [← biUnion_of_singleton (Ioi s),
        measure_biUnion (Set.to_countable _)
          (fun _ _ _ _ hij ↦ disjoint_singleton.mpr hij) (fun _ _ ↦ measurableSet_singleton _)]
      rw [tsum_eq_zero_iff]; intro j
      simp [binomial_singleton, Nat.choose_eq_zero_of_lt j.2]
    have hfin : binomial s (p ψ) ((Finset.Icc (k + 1) s : Finset ℕ) : Set ℕ) =
        ∑ j ∈ Finset.Icc (k + 1) s, binomial s (p ψ) {j} := by
      rw [show ((Finset.Icc (k + 1) s : Finset ℕ) : Set ℕ) =
          ⋃ j ∈ Finset.Icc (k + 1) s, ({j} : Set ℕ) by ext j; simp,
        measure_biUnion_finset (fun _ _ _ _ hij ↦ disjoint_singleton.mpr hij)
          (fun _ _ ↦ measurableSet_singleton _)]
    rw [Measure.real, hset, measure_union hdisj (MeasurableSet.of_discrete), htail0, add_zero, hfin]
    have hterm : ∀ j ∈ Finset.Icc (k + 1) s, binomial s (p ψ) {j} =
        ENNReal.ofReal ((s.choose j : ℝ) * ((p ψ : ℝ) ^ j) * (1 - (p ψ : ℝ)) ^ (s - j)) :=
      fun j _ ↦ by rw [binomial_singleton]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by
      have hp0 : 0 ≤ (p ψ : ℝ) := (p ψ).2.1
      have hp1 : 0 ≤ 1 - (p ψ : ℝ) := sub_nonneg.mpr (p ψ).2.2
      positivity), ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ by
        have hp0 : 0 ≤ (p ψ : ℝ) := (p ψ).2.1
        have hp1 : 0 ≤ 1 - (p ψ : ℝ) := sub_nonneg.mpr (p ψ).2.2
        positivity)]
  have hp_mem : ∀ ψ : ℝ≥0, 0 < ψ → ((p ψ : ℝ)) ∈ Ioo (0 : ℝ) 1 := fun ψ hψ ↦ by
    have hr₁' : (0 : ℝ) < r₁ := Nat.cast_pos.mpr (by omega)
    have hr₀' : (0 : ℝ) < r₀ := Nat.cast_pos.mpr (by omega)
    have hψ' : (0 : ℝ) < ψ := NNReal.coe_pos.mpr hψ
    refine ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hp_strict : StrictMonoOn (fun ψ : ℝ≥0 ↦ (p ψ : ℝ)) (Ioi 0) :=
    fun ψ₁ hψ₁ ψ₂ hψ₂ hlt ↦ by
      have hr₁' : (0 : ℝ) < r₁ := Nat.cast_pos.mpr (by omega)
      have hr₀' : (0 : ℝ) < r₀ := Nat.cast_pos.mpr (by omega)
      have hψ₁' : (0 : ℝ) < ψ₁ := NNReal.coe_pos.mpr hψ₁
      have hψ₂' : (0 : ℝ) < ψ₂ := NNReal.coe_pos.mpr hψ₂
      have hlt' : (ψ₁ : ℝ) < ψ₂ := NNReal.coe_lt_coe.mpr hlt
      change ((r₁ : ℝ) * ψ₁) / ((r₁ : ℝ) * ψ₁ + r₀) < ((r₁ : ℝ) * ψ₂) / ((r₁ : ℝ) * ψ₂ + r₀)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hr₁' hr₀']
  have hmono : StrictMonoOn (fun ψ : ℝ≥0 ↦ (binomial s (p ψ)).real (Ioi k)) (Ioi 0) :=
    fun ψ₁ hψ₁ ψ₂ hψ₂ hlt ↦ by
      dsimp only; rw [hreal_eq ψ₁, hreal_eq ψ₂]
      exact strictMonoOn_binomial_tail_prob hks (hp_mem ψ₁ hψ₁) (hp_mem ψ₂ hψ₂)
        (hp_strict hψ₁ hψ₂ hlt)
  refine ⟨hmono, fun {ψ₁ ψ₂} hψ₁ hψ₂ heq ↦ hmono.injOn hψ₁ hψ₂ ?_⟩
  rw [heq]

/-- Joint density of `(S₁, S₀)` in an unbalanced Gamma stratum with shapes `(r₁, r₀)`. -/
noncomputable def gammaStratumPairDensity (r₁ r₀ : ℕ) (γ ψ : ℝ) (y : ℝ × ℝ) : ℝ :=
  if 0 < y.1 ∧ 0 < y.2 then gammaPDFReal r₁ (γ * ψ) y.1 * gammaPDFReal r₀ γ y.2 else 0

theorem gammaStratumPairDensity_def (r₁ r₀ : ℕ) (γ ψ : ℝ) :
    gammaStratumPairDensity r₁ r₀ γ ψ = fun y ↦
      if 0 < y.1 ∧ 0 < y.2 then gammaPDFReal r₁ (γ * ψ) y.1 * gammaPDFReal r₀ γ y.2 else 0 := by
  rfl

@[simp] theorem gammaStratumPairDensity_apply (r₁ r₀ : ℕ) (γ ψ : ℝ) (y : ℝ × ℝ) :
    gammaStratumPairDensity r₁ r₀ γ ψ y =
      if 0 < y.1 ∧ 0 < y.2 then gammaPDFReal r₁ (γ * ψ) y.1 * gammaPDFReal r₀ γ y.2 else 0 := by
  rfl

/-- Parameter-indexed F-ratio transformation `Z(ψ₀) = (r₀ ψ₀ S₁) / (r₁ S₀)`. -/
noncomputable def gammaStratumFStat (r₁ r₀ : ℕ) (ψ₀ : ℝ) (y : ℝ × ℝ) : ℝ :=
  ((r₀ : ℝ) * ψ₀ * y.1) / ((r₁ : ℝ) * y.2)

theorem gammaStratumFStat_def (r₁ r₀ : ℕ) (ψ₀ : ℝ) :
    gammaStratumFStat r₁ r₀ ψ₀ = fun y ↦ ((r₀ : ℝ) * ψ₀ * y.1) / ((r₁ : ℝ) * y.2) := by rfl

@[simp] theorem gammaStratumFStat_apply (r₁ r₀ : ℕ) (ψ₀ : ℝ) (y : ℝ × ℝ) :
    gammaStratumFStat r₁ r₀ ψ₀ y = ((r₀ : ℝ) * ψ₀ * y.1) / ((r₁ : ℝ) * y.2) := by rfl

private theorem map_gammaStratumFStat_prod {r₁ r₀ : ℕ} (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀)
    {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    ((gammaMeasure r₁ (γ * ψ_star)).prod (gammaMeasure r₀ γ)).map
        (gammaStratumFStat r₁ r₀ ψ_star) = fisherSnedecorMeasure (2 * r₁) (2 * r₀) := by
  have hr₁_pos : 0 < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₀_pos : 0 < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ := isProbabilityMeasure_gammaMeasure hr₁_pos (mul_pos hγ hψ)
  have _ := isProbabilityMeasure_gammaMeasure hr₀_pos hγ
  have hcomp : gammaStratumFStat r₁ r₀ ψ_star =
      (fun z : ℝ × ℝ ↦ z.1 / (2 * (r₁ : ℝ)) / (z.2 / (2 * (r₀ : ℝ)))) ∘
        Prod.map (ψ_star * ·) id := by
    ext y; simp only [gammaStratumFStat_apply, Function.comp_apply]
    change (r₀ : ℝ) * ψ_star * y.1 / ((r₁ : ℝ) * y.2) =
      (ψ_star * y.1) / (2 * (r₁ : ℝ)) / (y.2 / (2 * (r₀ : ℝ)))
    field_simp [hr₁_pos.ne', hr₀_pos.ne']
  have hscale : ((gammaMeasure r₁ (γ * ψ_star)).prod (gammaMeasure r₀ γ)).map
        (Prod.map (ψ_star * ·) id) = (gammaMeasure r₁ γ).prod (gammaMeasure r₀ γ) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      gammaMeasure_map_const_mul hψ, mul_div_cancel_right₀ γ hψ.ne']
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hscale,
    map_scaled_div_gammaMeasure hr₁_pos hr₀_pos hγ]

/-- Gamma stratum sufficient sums and `fisherSnedecorMeasure (2 * r₁) (2 * r₀)` pivot. -/
theorem hasLaw_gammaStratumSums_and_FStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r₁ r₀ : ℕ} (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀) {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star)
    {Y₁ : Fin r₁ → Ω → ℝ} {Y₀ : Fin r₀ → Ω → ℝ} (hIndep : iIndepFun (Sum.elim Y₁ Y₀) P)
    (hY₁ : ∀ i, HasLaw (Y₁ i) (expMeasure (γ * ψ_star)) P)
    (hY₀ : ∀ j, HasLaw (Y₀ j) (expMeasure γ) P) :
    HasLaw (fun ω ↦ ∑ i, Y₁ i ω) (gammaMeasure r₁ (γ * ψ_star)) P ∧
    HasLaw (fun ω ↦ ∑ j, Y₀ j ω) (gammaMeasure r₀ γ) P ∧
    HasLaw (fun ω ↦ ((r₀ : ℝ) * ψ_star * ∑ i, Y₁ i ω) / ((r₁ : ℝ) * ∑ j, Y₀ j ω))
      (fisherSnedecorMeasure (2 * r₁) (2 * r₀)) P := by
  have _ : Nonempty (Fin r₁) := ⟨⟨0, hr₁⟩⟩; have _ : Nonempty (Fin r₀) := ⟨⟨0, hr₀⟩⟩
  have hS₁ : HasLaw (fun ω ↦ ∑ i, Y₁ i ω) (gammaMeasure r₁ (γ * ψ_star)) P := by
    simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_expMeasure
      (iIndepFun_elim_left hIndep) (mul_pos hγ hψ) hY₁
  have hS₀ : HasLaw (fun ω ↦ ∑ j, Y₀ j ω) (gammaMeasure r₀ γ) P := by
    simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_expMeasure
      (iIndepFun_elim_right hIndep) hγ hY₀
  refine ⟨hS₁, hS₀, ?_⟩
  have hind := indepFun_sum_elim_sum hIndep (fun i ↦ (hY₁ i).aemeasurable)
    (fun j ↦ (hY₀ j).aemeasurable)
  have hr₁_pos : 0 < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₀_pos : 0 < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_mul : Measurable (ψ_star * ·) := by fun_prop
  have hscale₁ : HasLaw (fun ω ↦ ψ_star * ∑ i, Y₁ i ω) (gammaMeasure r₁ γ) P := by
    refine ⟨hm_mul.comp_aemeasurable hS₁.aemeasurable, ?_⟩
    change P.map ((ψ_star * ·) ∘ fun ω ↦ ∑ i, Y₁ i ω) = gammaMeasure r₁ γ
    rw [← AEMeasurable.map_map_of_aemeasurable hm_mul.aemeasurable hS₁.aemeasurable, hS₁.map_eq,
      gammaMeasure_map_const_mul hψ, mul_div_cancel_right₀ γ hψ.ne']
  refine (hasLaw_fisherSnedecor_of_gammaMeasure hr₁_pos hr₀_pos hγ
    (hind.comp hm_mul measurable_id) hscale₁ hS₀).congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, id_eq]; field_simp [hr₁_pos.ne', hr₀_pos.ne']

/-- Concrete instantiation of `IsParamNuisanceFreeTransform` on `gammaStratumPairDensity r₁ r₀`. -/
theorem isParamNuisanceFreeTransform_gammaStratum {r₁ r₀ : ℕ} (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀) :
    IsParamNuisanceFreeTransform (Γ := {γ : ℝ // 0 < γ}) (Ψ := {ψ : ℝ // 0 < ψ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ gammaStratumPairDensity r₁ r₀ γ.1 ψ.1)
      (fun ψ₀ ↦ gammaStratumFStat r₁ r₀ ψ₀.1) (fun _ ↦ Ioi 0)
      (fun _ ↦ ⇑(cdf (fisherSnedecorMeasure (2 * r₁) (2 * r₀)))) := by
  have hr₁_pos : 0 < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₀_pos : 0 < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 0 < 2 * (r₁ : ℝ) := by positivity
  have hn : 0 < 2 * (r₀ : ℝ) := by positivity
  have ha : 0 < 2 * (r₁ : ℝ) / 2 := by linarith
  have hb : 0 < 2 * (r₀ : ℝ) / 2 := by linarith
  have _ := isProbabilityMeasure_fisherSnedecorMeasure hm hn
  refine
    { isSupportedDensity := fun γ ψ ↦ by
        rw [gammaStratumPairDensity_def]
        exact isSupportedJointDensity_prod_gamma hr₁_pos (mul_pos γ.2 ψ.2) hr₀_pos γ.2
      measurable_transform := fun ψ₀ ↦ by rw [gammaStratumFStat_def]; fun_prop
      cdf_map_diag := fun γ ψ₀ ↦ by
        rw [gammaStratumPairDensity_def, pairLaw_prod_gamma hr₁_pos (mul_pos γ.2 ψ₀.2) hr₀_pos γ.2,
          map_gammaStratumFStat_prod hr₁ hr₀ γ.2 ψ₀.2]
      continuous_cdf := fun _ ↦ by
        have _ : NullSingletonClass (fisherSnedecorMeasure (2 * r₁) (2 * r₀)) := ⟨fun x ↦ by
          rw [fisherSnedecorMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton x),
            Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]⟩
        exact Measure.continuous_cdf_of_noAtoms _
      monotone_cdf := fun _ ↦ monotone_cdf (fisherSnedecorMeasure (2 * r₁) (2 * r₀))
      preimage_Ioo_eq := fun _ ↦ by
        ext x; simp only [mem_preimage, mem_Ioo, mem_Ioi, cdf_fisherSnedecorMeasure_eq hm hn x]
        by_cases hx : x ≤ 0
        · simp [hx, not_lt.mpr hx]
        · push Not at hx; have hu := fisherSnedecorMapInv_mem_Ioo hm hn hx
          rw [← fisherSnedecorMapInv_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim,
            regularizedIncompleteBeta_pos_iff ha hb, regularizedIncompleteBeta_lt_one_iff ha hb]
          exact ⟨fun _ ↦ hx, fun _ ↦ ⟨hu.1, hu.2⟩⟩
      bijOn_supp := fun _ ↦ by
        have hbij1 : BijOn (fisherSnedecorMapInv (2 * r₁) (2 * r₀)) (Ioi 0) (Ioo 0 1) :=
          ⟨fun x hx ↦ fisherSnedecorMapInv_mem_Ioo hm hn hx, fun x₁ hx₁ x₂ hx₂ heq ↦ by
            have hx₁' : 0 < x₁ := hx₁; have hx₂' : 0 < x₂ := hx₂
            rw [← fisherSnedecorMap_mapInv hm.ne' hn.ne' (x := x₁) (by positivity),
              ← fisherSnedecorMap_mapInv hm.ne' hn.ne' (x := x₂) (by positivity), heq],
            fun u hu ↦ ⟨fisherSnedecorMap (2 * r₁) (2 * r₀) u, fisherSnedecorMap_mem_Ioi hm hn hu,
              fisherSnedecorMapInv_map hm.ne' hn.ne' hu.2.ne⟩⟩
        have hbij2 : BijOn (regularizedIncompleteBeta (2 * r₁ / 2) (2 * r₀ / 2)) (Ioo 0 1)
            (Ioo 0 1) :=
          ⟨fun u hu ↦ ⟨(regularizedIncompleteBeta_pos_iff ha hb).mpr hu.1,
              (regularizedIncompleteBeta_lt_one_iff ha hb).mpr hu.2⟩,
            fun u₁ hu₁ u₂ hu₂ heq ↦ by
              rw [← inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hu₁.1 hu₁.2,
                ← inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hu₂.1 hu₂.2,
                heq],
            fun v hv ↦ ⟨inverseRegularizedIncompleteBeta (2 * r₁ / 2) (2 * r₀ / 2) v,
              inverseRegularizedIncompleteBeta_mem_Ioo ha hb hv.1 hv.2,
              regularizedIncompleteBeta_inverse ha hb hv.1 hv.2⟩⟩
        refine (hbij2.comp hbij1).congr fun x hx ↦ ?_
        have hx' : 0 < x := hx
        rw [cdf_fisherSnedecorMeasure_eq hm hn x,
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx' h).elim, ← fisherSnedecorMapInv_def]; rfl
      identifiable_param := fun γ ψ_star ψ₀ hcdf ↦ ?_ }
  have hmap : (pairLaw (gammaStratumPairDensity r₁ r₀ γ.1 ψ_star.1)).map
      (gammaStratumFStat r₁ r₀ ψ₀.1) =
      (fisherSnedecorMeasure (2 * r₁) (2 * r₀)).map (fun z ↦ (ψ₀.1 / ψ_star.1) * z) := by
    rw [gammaStratumPairDensity_def, pairLaw_prod_gamma hr₁_pos (mul_pos γ.2 ψ_star.2) hr₀_pos γ.2]
    have hcomp : gammaStratumFStat r₁ r₀ ψ₀.1 =
        (fun z ↦ (ψ₀.1 / ψ_star.1) * z) ∘ gammaStratumFStat r₁ r₀ ψ_star.1 := by
      ext y; simp only [gammaStratumFStat_apply, Function.comp_apply]; field_simp [ψ_star.2.ne']
    rw [hcomp, ← Measure.map_map (by fun_prop) (by rw [gammaStratumFStat_def]; fun_prop),
      map_gammaStratumFStat_prod hr₁ hr₀ γ.2 ψ_star.2]
  have heval := congrFun hcdf 1
  have hmeas_mul : Measurable (fun z : ℝ ↦ (ψ₀.1 / ψ_star.1) * z) := by fun_prop
  rw [hmap, Measure.cdf_map _ _ hmeas_mul.aemeasurable 1,
    show ((fun z : ℝ ↦ (ψ₀.1 / ψ_star.1) * z) ⁻¹' Iic 1) = Iic (ψ_star.1 / ψ₀.1) by
      ext z; simp only [mem_preimage, mem_Iic]
      rw [← le_div_iff₀' (div_pos ψ₀.2 ψ_star.2), one_div, inv_div], ← cdf_eq_real] at heval
  have hrat_pos : 0 < ψ_star.1 / ψ₀.1 := div_pos ψ_star.2 ψ₀.2
  rw [cdf_fisherSnedecorMeasure_eq hm hn (ψ_star.1 / ψ₀.1), cdf_fisherSnedecorMeasure_eq hm hn 1,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hrat_pos h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr zero_lt_one h).elim,
    ← fisherSnedecorMapInv_def, ← fisherSnedecorMapInv_def] at heval
  have hu1 := fisherSnedecorMapInv_mem_Ioo hm hn hrat_pos
  have hu2 := fisherSnedecorMapInv_mem_Ioo hm hn zero_lt_one
  have hinj1 : fisherSnedecorMapInv (2 * r₁) (2 * r₀) (ψ_star.1 / ψ₀.1) =
      fisherSnedecorMapInv (2 * r₁) (2 * r₀) 1 := by
    rw [← inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hu1.1 hu1.2,
      ← inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hu2.1 hu2.2, heval]
  have hrat_eq : ψ_star.1 / ψ₀.1 = 1 := by
    rw [← fisherSnedecorMap_mapInv hm.ne' hn.ne' (x := ψ_star.1 / ψ₀.1) (by positivity),
      ← fisherSnedecorMap_mapInv hm.ne' hn.ne' (x := 1) (by positivity), hinj1]
  ext; exact (div_eq_one_iff_eq ψ₀.2.ne').mp hrat_eq

end Papers.arxiv_2603_27718
