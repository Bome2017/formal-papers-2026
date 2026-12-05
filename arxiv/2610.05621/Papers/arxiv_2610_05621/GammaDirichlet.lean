module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Felipe Quintino, "Exact
   finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under
   Gamma mixture models", arXiv:2610.05621, https://arxiv.org/abs/2610.05621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05621.Defs

import PaperLib.Probability.Distributions.SymmetrizedDirichlet.Subvector
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Pi

/-!
# Conditional Gamma--Dirichlet Representation and Dirichlet Subvector Scaling

Conditional Gamma--Dirichlet decomposition given latent mixture assignments, law of total
expectation over latent component assignments, Dirichlet subvector
aggregation/scaling for degree-$p$ positive-homogeneous kernels, and shared finite-index splitting
helpers (`arXiv:2610.05621`, Sections 2.1--2.3 and 3).

## Main declarations

- `hasLaw_pi_cond_latentGammaMixture`, `gammaDirichlet_mixture_rep`,
  `gammaDirichlet_mixture_rep_sample`: conditional Gamma--Dirichlet decomposition given latent
  mixture component assignments.
- `integral_latentGammaMixture_eq_sum`: law of total expectation over latent assignments.
- `dirichlet_subvector_integrable_pow`, `dirichlet_subvector_integral_pow`: Dirichlet subvector
  aggregation identity for degree-$p$ positive-homogeneous measurable kernels.
- `finProdEquivFun`, `integral_iid_categorical`: finite-index splitting equivalence and exact sum
  formula for i.i.d. categorical expectations.

## Source correspondence

Source: `NPRI_paper.tex` (`arXiv:2610.05621`).

- Lemma `\label{lem:GD}` and Equation `\label{rep-est}` (lines 535--716):
  `gammaDirichlet_mixture_rep`, `gammaDirichlet_mixture_rep_sample`.
- Dirichlet subvector scaling identity (lines 1090--1116, 1882--1953):
  `dirichlet_subvector_integrable_pow`, `dirichlet_subvector_integral_pow`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05621

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Gamma--Dirichlet Mixture Representation (`lem:GD`) -/

private def latentEvent {k ℓ : ℕ} {Ω : Type*} (Y : Fin k → Ω → Fin ℓ)
    (j : Fin k → Fin ℓ) : Set Ω :=
  {ω : Ω | ∀ i : Fin k, Y i ω = j i}

private lemma measurableSet_latentEvent {k ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin k → Ω → Fin ℓ} (hY : ∀ i, Measurable (Y i)) (j : Fin k → Fin ℓ) :
    MeasurableSet (latentEvent Y j) := by
  have heq : latentEvent Y j = ⋂ i : Fin k, Y i ⁻¹' {j i} := by
    ext ω; simp [latentEvent]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton (j i)).preimage (hY i)

private lemma latentGammaPairMeasure_singleton_prod {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (r : Fin ℓ) (s : Set ℝ) (_hs : MeasurableSet s) :
    latentGammaPairMeasure π α lam ({r} ×ˢ s) =
      (π.weights r : ℝ≥0∞) * gammaMeasure (α r) lam s := by
  rw [latentGammaPairMeasure_eq_sum, _root_.sum_apply]
  rw [Finset.sum_eq_single r]
  · rw [_root_.smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.dirac_apply' r (measurableSet_singleton r), Set.indicator_of_mem rfl,
      Pi.one_apply, one_mul]
  · intro b _ hbr
    rw [_root_.smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.dirac_apply' b (measurableSet_singleton r),
      Set.indicator_of_notMem (by simp [hbr]), zero_mul, mul_zero]
  · simp

private lemma measure_latentEvent_inter_pi {k ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    {Y : Fin k → Ω → Fin ℓ} {X : Fin k → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) (j : Fin k → Fin ℓ)
    {s : Fin k → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    P (latentEvent Y j ∩ (fun ω i ↦ X i ω) ⁻¹' Set.pi univ s) =
      ∏ i : Fin k, (π.weights (j i) : ℝ≥0∞) * gammaMeasure (α (j i)) lam (s i) := by
  have hinter :
      latentEvent Y j ∩ (fun ω i ↦ X i ω) ⁻¹' Set.pi univ s =
        ⋂ i : Fin k, (fun ω ↦ (Y i ω, X i ω)) ⁻¹' ({j i} ×ˢ s i) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_iInter, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq, latentEvent,
      forall_and]
  rw [hinter]
  have hmeas : ∀ i : Fin k,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ (Y i ω, X i ω)) inferInstance]
        ((fun ω ↦ (Y i ω, X i ω)) ⁻¹' ({j i} ×ˢ s i)) :=
    fun i ↦ ⟨{j i} ×ˢ s i, (measurableSet_singleton (j i)).prod (hs i), rfl⟩
  rw [hYX.indep_pair.meas_iInter hmeas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcomp := (hYX.hasLaw_pair i).map_eq
  rw [← Measure.map_apply ((hYX.measurable_Y i).prodMk (hYX.measurable_X i))
    ((measurableSet_singleton (j i)).prod (hs i)), hcomp]
  exact latentGammaPairMeasure_singleton_prod (j i) (s i) (hs i)

private lemma measure_latentEvent {k ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Y : Fin k → Ω → Fin ℓ} {X : Fin k → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) (j : Fin k → Fin ℓ) :
    P (latentEvent Y j) = ∏ i : Fin k, (π.weights (j i) : ℝ≥0∞) := by
  have h := measure_latentEvent_inter_pi hYX j (s := fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)
  simp only [Set.pi_univ, Set.preimage_univ, Set.inter_univ] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have := isProbabilityMeasure_gammaMeasure (hθ.alpha_pos (j i)) hθ.lam_pos
  rw [measure_univ, mul_one]

private lemma measure_latentEvent_ne_zero {k ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Y : Fin k → Ω → Fin ℓ} {X : Fin k → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) (j : Fin k → Fin ℓ) :
    P (latentEvent Y j) ≠ 0 := by
  rw [measure_latentEvent hθ hYX j, Finset.prod_ne_zero_iff]
  intro i _
  exact ENNReal.coe_ne_zero.mpr (hθ.weights_pos (j i)).ne'

/-- Conditional joint law of $(X_1, \ldots, X_k)$ given $\{Y_1 = j_1, \ldots, Y_k = j_k\}$ equals
the product of independent $\mathrm{Gamma}(\alpha_{j_i}, \lambda)$ distributions. -/
theorem hasLaw_pi_cond_latentGammaMixture {k ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam)
    {Y : Fin k → Ω → Fin ℓ} {X : Fin k → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) (j : Fin k → Fin ℓ) :
    HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i : Fin k ↦ gammaMeasure (α (j i)) lam)
      (P[| {ω | ∀ i : Fin k, Y i ω = j i}]) where
  aemeasurable := (measurable_pi_iff.mpr hYX.measurable_X).aemeasurable
  map_eq := by
    have hprob : ∀ i : Fin k, IsProbabilityMeasure (gammaMeasure (α (j i)) lam) :=
      fun i ↦ isProbabilityMeasure_gammaMeasure (hθ.alpha_pos (j i)) hθ.lam_pos
    symm
    refine Measure.pi_eq (μ := fun i : Fin k ↦ gammaMeasure (α (j i)) lam) fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_pi_iff.mpr hYX.measurable_X) (MeasurableSet.univ_pi hs)]
    change (P[| latentEvent Y j]) ((fun ω i ↦ X i ω) ⁻¹' Set.pi univ s) = _
    rw [ProbabilityTheory.cond_apply (measurableSet_latentEvent hYX.measurable_Y j)]
    rw [measure_latentEvent_inter_pi hYX j hs, measure_latentEvent hθ hYX j]
    have hprod_ne0 : (∏ i : Fin k, (π.weights (j i) : ℝ≥0∞)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact ENNReal.coe_ne_zero.mpr (hθ.weights_pos (j i)).ne'
    have hprod_ne_top : (∏ i : Fin k, (π.weights (j i) : ℝ≥0∞)) ≠ ∞ :=
      ENNReal.prod_ne_top fun i _ ↦ ENNReal.coe_ne_top
    rw [Finset.prod_mul_distrib, ← mul_assoc, ENNReal.inv_mul_cancel hprod_ne0 hprod_ne_top,
      one_mul]

private lemma iIndepFun_and_hasLaw_of_hasLaw_pi {k ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ_alpha : ∀ r, 0 < α r) (hlam : 0 < lam) {X : Fin k → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (j : Fin k → Fin ℓ)
    (hlaw : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i : Fin k ↦ gammaMeasure (α (j i)) lam) Q) :
    iIndepFun X Q ∧ ∀ i : Fin k, HasLaw (X i) (gammaMeasure (α (j i)) lam) Q := by
  have hprob : ∀ i : Fin k, IsProbabilityMeasure (gammaMeasure (α (j i)) lam) :=
    fun i ↦ isProbabilityMeasure_gammaMeasure (hθ_alpha (j i)) hlam
  have h_ind_pi : iIndepFun (fun (i : Fin k) (x : Fin k → ℝ) ↦ x i)
      (Measure.pi fun i : Fin k ↦ gammaMeasure (α (j i)) lam) :=
    iIndepFun_pi (μ := fun i : Fin k ↦ gammaMeasure (α (j i)) lam)
      (X := fun _ t ↦ t) (fun _ ↦ aemeasurable_id)
  have h_ind_X : iIndepFun X Q := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable]
    rw [hlaw.map_eq]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hev : (Measure.pi fun i : Fin k ↦ gammaMeasure (α (j i)) lam).map
        (Function.eval i) = gammaMeasure (α (j i)) lam :=
      (measurePreserving_eval (fun i : Fin k ↦ gammaMeasure (α (j i)) lam) i).map_eq
    have hmap_i : Q.map (X i) = gammaMeasure (α (j i)) lam := by
      have hcomp : X i = Function.eval i ∘ (fun ω r ↦ X r ω) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hX_meas),
        hlaw.map_eq, hev]
    rw [hmap_i]
  refine ⟨h_ind_X, fun i ↦ ⟨(hX_meas i).aemeasurable, ?_⟩⟩
  have hcomp : X i = Function.eval i ∘ (fun ω r ↦ X r ω) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hX_meas),
    hlaw.map_eq, (measurePreserving_eval (fun i : Fin k ↦ gammaMeasure (α (j i)) lam) i).map_eq]

/-- **Lemma (`lem:GD`)**: Conditional Gamma--Dirichlet mixture representation on an arbitrary
nonempty sample block of size `k ≥ 1`. Conditional on $\{Y_1 = j_1, \ldots, Y_k = j_k\}$, the
total $T = \sum_{i=1}^k X_i$ follows $\mathrm{Gamma}(\sum_{i=1}^k \alpha_{j_i}, \lambda)$, the
normalized vector $V^* = (X_1/T, \ldots, X_k/T)$ follows
$\mathrm{Dir}(\alpha_{j_1}, \ldots, \alpha_{j_k})$, $T$ and $V^*$ are conditionally independent,
and $(X_1, \ldots, X_k) \stackrel{d}{=} T V^*$. -/
theorem gammaDirichlet_mixture_rep {k ℓ : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam)
    {Y : Fin k → Ω → Fin ℓ} {X : Fin k → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) (j : Fin k → Fin ℓ) :
    let Q := P[| {ω | ∀ i : Fin k, Y i ω = j i}]
    IsProbabilityMeasure Q ∧
      HasLaw (fun ω ↦ ∑ i : Fin k, X i ω) (gammaMeasure (∑ i : Fin k, α (j i)) lam) Q ∧
      HasLaw (fun ω ↦ dirichletNormalize (fun i : Fin k ↦ X i ω))
        (dirichletMeasure (α ∘ j)) Q ∧
      IndepFun (fun ω ↦ dirichletNormalize (fun i : Fin k ↦ X i ω))
        (fun ω ↦ ∑ i : Fin k, X i ω) Q ∧
      HasLaw (fun ω (i : Fin k) ↦ X i ω)
        (((gammaMeasure (∑ i : Fin k, α (j i)) lam).prod
          (dirichletMeasure (α ∘ j))).map (fun p i ↦ p.1 * p.2 i)) Q := by
  intro Q
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hQ_prob : IsProbabilityMeasure Q :=
    cond_isProbabilityMeasure (measure_latentEvent_ne_zero hθ hYX j)
  have hpi := hasLaw_pi_cond_latentGammaMixture hθ hYX j
  obtain ⟨hind, hX_law⟩ :=
    iIndepFun_and_hasLaw_of_hasLaw_pi hθ.alpha_pos hθ.lam_pos hYX.measurable_X j hpi
  have hαj : ∀ i : Fin k, 0 < (α ∘ j) i := fun i ↦ hθ.alpha_pos (j i)
  have hA_pos : 0 < ∑ i : Fin k, α (j i) :=
    Finset.sum_pos (fun i _ ↦ hθ.alpha_pos (j i)) Finset.univ_nonempty
  have hsum_law : HasLaw (fun ω ↦ ∑ i : Fin k, X i ω)
      (gammaMeasure (∑ i : Fin k, α (j i)) lam) Q :=
    hind.hasLaw_sum_gammaMeasure hθ.lam_pos Finset.univ_nonempty
      (fun i _ ↦ hαj i) (fun i _ ↦ hX_law i)
  have hdir_law : HasLaw (fun ω ↦ dirichletNormalize (fun i : Fin k ↦ X i ω))
      (dirichletMeasure (α ∘ j)) Q :=
    hasLaw_dirichletNormalize_gammaMeasure_of_iIndepFun hαj hθ.lam_pos hind hX_law
  have hind_dv : IndepFun (fun ω ↦ dirichletNormalize (fun i : Fin k ↦ X i ω))
      (fun ω ↦ ∑ i : Fin k, X i ω) Q :=
    indepFun_dirichletNormalize_sum_of_hasLaw_gammaMeasure hαj hθ.lam_pos hind hX_law
  have hjoint := hasLaw_dirichletNormalize_sum_prod_gammaMeasure_of_iIndepFun
    hαj hθ.lam_pos hind hX_law
  have hjoint_meas : Measurable
      (fun ω ↦ (dirichletNormalize (fun i : Fin k ↦ X i ω), ∑ i : Fin k, X i ω)) :=
    (measurable_dirichletNormalize.comp (measurable_pi_iff.mpr hYX.measurable_X)).prodMk
      (Finset.measurable_sum Finset.univ fun i _ ↦ hYX.measurable_X i)
  have : IsProbabilityMeasure (gammaMeasure (∑ i : Fin k, α (j i)) lam) :=
    isProbabilityMeasure_gammaMeasure hA_pos hθ.lam_pos
  have : IsProbabilityMeasure (dirichletMeasure (α ∘ j)) :=
    isProbabilityMeasure_dirichletMeasure hαj
  have hswap_meas : Measurable
      (fun ω ↦ (∑ i : Fin k, X i ω, dirichletNormalize (fun i : Fin k ↦ X i ω))) :=
    measurable_swap.comp hjoint_meas
  have hswap : HasLaw (fun ω ↦ (∑ i : Fin k, X i ω, dirichletNormalize (fun i : Fin k ↦ X i ω)))
      ((gammaMeasure (∑ i : Fin k, α (j i)) lam).prod (dirichletMeasure (α ∘ j))) Q := by
    have hsw : (fun ω ↦ (∑ i : Fin k, X i ω, dirichletNormalize (fun i : Fin k ↦ X i ω))) =
        Prod.swap ∘ (fun ω ↦ (dirichletNormalize (fun i : Fin k ↦ X i ω), ∑ i, X i ω)) := rfl
    refine ⟨hswap_meas.aemeasurable, ?_⟩
    rw [hsw, ← Measure.map_map measurable_swap hjoint_meas, hjoint.map_eq, Measure.prod_swap]
    rfl
  have hrep : HasLaw (fun ω (i : Fin k) ↦ X i ω)
      (((gammaMeasure (∑ i : Fin k, α (j i)) lam).prod (dirichletMeasure (α ∘ j))).map
        (fun p i ↦ p.1 * p.2 i)) Q := by
    refine ⟨(measurable_pi_iff.mpr hYX.measurable_X).aemeasurable, ?_⟩
    have hmul_meas : Measurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ fun i : Fin k ↦ p.1 * p.2 i) :=
      Measurable.of_eval fun i ↦
        measurable_fst.mul (((continuous_apply i).comp
          (EuclideanSpace.equiv (Fin k) ℝ).continuous).measurable.comp measurable_snd)
    rw [← hswap.map_eq, Measure.map_map hmul_meas hswap_meas]
    refine Measure.map_congr ?_
    have hsum_ae : ∀ᵐ ω ∂Q, 0 < ∑ i : Fin k, X i ω := by
      have hpos_g := ae_pos_gammaMeasure (∑ i : Fin k, α (j i)) lam
      rw [← hsum_law.map_eq, ae_map_iff hsum_law.aemeasurable measurableSet_Ioi] at hpos_g
      exact hpos_g
    filter_upwards [hsum_ae] with ω hS
    ext i
    simp only [Function.comp_apply]
    rw [dirichletNormalize_apply, mul_div_cancel₀ _ hS.ne']
  exact ⟨hQ_prob, hsum_law, hdir_law, hind_dv, hrep⟩

/-- `Moreover` clause of `lem:GD` for the full sample size $n \ge m$ (`NPRI_paper.tex:611--641`):
conditional on $\{Y_1 = j_1, \ldots, Y_n = j_n\}$, the normalized vector
$(X_1/S, \ldots, X_n/S)^\top$ has distribution $\mathrm{Dir}(\alpha_{j_1}, \ldots, \alpha_{j_n})$
and is conditionally independent of $S = \sum_{i=1}^n X_i$. -/
theorem gammaDirichlet_mixture_rep_sample {n ℓ : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam)
    {Y : Fin n → Ω → Fin ℓ} {X : Fin n → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) (j : Fin n → Fin ℓ) :
    let Q := P[| {ω | ∀ i : Fin n, Y i ω = j i}]
    HasLaw (fun ω ↦ dirichletNormalize (fun i : Fin n ↦ X i ω))
        (dirichletMeasure (α ∘ j)) Q ∧
      IndepFun (fun ω ↦ dirichletNormalize (fun i : Fin n ↦ X i ω))
        (fun ω ↦ ∑ i : Fin n, X i ω) Q := by
  have h := gammaDirichlet_mixture_rep hn hθ hYX j
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-! ### 2. Law of Total Expectation and Dirichlet Subvector Scaling -/

/-- Law of total expectation over latent component assignments $j \in \mathrm{Fin}\,k \to
\mathrm{Fin}\,\ell$ for any integrable function of $X_1, \ldots, X_k$. -/
theorem integral_latentGammaMixture_eq_sum {k ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam)
    {Y : Fin k → Ω → Fin ℓ} {X : Fin k → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) {φ : (Fin k → ℝ) → ℝ}
    (hφ_int : Integrable (fun ω ↦ φ (fun i : Fin k ↦ X i ω)) P) :
    ∫ ω, φ (fun i : Fin k ↦ X i ω) ∂P =
      ∑ j : Fin k → Fin ℓ, (∏ i : Fin k, (π.weights (j i) : ℝ)) *
        ∫ ω, φ (fun i : Fin k ↦ X i ω) ∂(P[| {ω | ∀ i : Fin k, Y i ω = j i}]) := by
  have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin k → Fin ℓ)), latentEvent Y j) = univ := by
    ext ω
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_univ, iff_true]
    exact ⟨fun i ↦ Y i ω, fun _ ↦ rfl⟩
  have hdisj : ((Finset.univ : Finset (Fin k → Fin ℓ)) : Set (Fin k → Fin ℓ)).PairwiseDisjoint
      (latentEvent Y) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    funext i
    exact (h₁ i).symm.trans (h₂ i)
  have hint_on : ∀ j ∈ (Finset.univ : Finset (Fin k → Fin ℓ)),
      IntegrableOn (fun ω ↦ φ (fun i : Fin k ↦ X i ω)) (latentEvent Y j) P :=
    fun _ _ ↦ hφ_int.integrableOn
  have hpart :
      ∫ ω, φ (fun i : Fin k ↦ X i ω) ∂P =
        ∑ j : Fin k → Fin ℓ, ∫ ω in latentEvent Y j, φ (fun i : Fin k ↦ X i ω) ∂P := by
    rw [← setIntegral_univ (μ := P), ← huniv]
    exact integral_biUnion_finset (Finset.univ)
      (fun j _ ↦ measurableSet_latentEvent hYX.measurable_Y j) hdisj hint_on
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcond :
      ∫ ω, φ (fun i : Fin k ↦ X i ω) ∂(P[| {ω | ∀ i : Fin k, Y i ω = j i}]) =
        (P.real (latentEvent Y j))⁻¹ * ∫ ω in latentEvent Y j, φ (fun i : Fin k ↦ X i ω) ∂P := by
    change ∫ ω, φ (fun i : Fin k ↦ X i ω) ∂(P[| latentEvent Y j]) = _
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      measureReal_def]
  have hP_pos : 0 < P.real (latentEvent Y j) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_latentEvent_ne_zero hθ hYX j) (measure_ne_top P _)
  have hPreal : P.real (latentEvent Y j) = ∏ i : Fin k, (π.weights (j i) : ℝ) := by
    rw [measureReal_def, measure_latentEvent hθ hYX j, ENNReal.toReal_prod]
    simp
  rw [hcond, ← hPreal, ← mul_assoc, mul_inv_cancel₀ hP_pos.ne', one_mul]

private noncomputable def finEmbEquiv {k n : ℕ} (e : Fin k ↪ Fin n) :
    Fin k ≃ (Finset.univ.image e) where
  toFun i := ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
  invFun x := Classical.choose (Finset.mem_image.mp x.2)
  left_inv i := e.injective (Classical.choose_spec (Finset.mem_image.mp
    (Finset.mem_image_of_mem e (Finset.mem_univ i)))).2
  right_inv x := Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2

private lemma dirichletMeasure_map_comp_equiv {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty κ]
    (σ : κ ≃ ι) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    (dirichletMeasure b).map (fun v : EuclideanSpace ℝ ι ↦ fun k : κ ↦ v (σ k)) =
      (dirichletMeasure (b ∘ σ)).map (fun v : EuclideanSpace ℝ κ ↦ v.ofLp) := by
  have _ : Nonempty ι := ⟨σ (Classical.arbitrary κ)⟩
  have hprob : ∀ i : ι, IsProbabilityMeasure (gammaMeasure (b i) 1) :=
    fun i ↦ isProbabilityMeasure_gammaMeasure (hb i) one_pos
  have hprobκ : ∀ k : κ, IsProbabilityMeasure (gammaMeasure ((b ∘ σ) k) 1) :=
    fun k ↦ isProbabilityMeasure_gammaMeasure (hb (σ k)) one_pos
  have hpi : (Measure.pi fun i : ι ↦ gammaMeasure (b i) 1).map (fun x k ↦ x (σ k)) =
      Measure.pi fun k : κ ↦ gammaMeasure ((b ∘ σ) k) 1 := by
    symm
    refine Measure.pi_eq (μ := fun k : κ ↦ gammaMeasure ((b ∘ σ) k) 1) fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (σ k))
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : ι → ℝ ↦ fun k ↦ x (σ k)) ⁻¹' Set.pi univ s =
        Set.pi univ (fun i ↦ s (σ.symm i)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h k ↦ by simpa using h (σ k)⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv σ.symm (fun i ↦ gammaMeasure (b i) 1 (s (σ.symm i)))
      (fun k ↦ gammaMeasure ((b ∘ σ) k) 1 (s k)) fun i ↦ by simp
  have hcomm : (fun x : ι → ℝ ↦ fun k : κ ↦ dirichletNormalize x (σ k)) =
      fun x : ι → ℝ ↦ (dirichletNormalize (fun k : κ ↦ x (σ k))).ofLp := by
    funext x k
    change dirichletNormalize x (σ k) = dirichletNormalize (fun r ↦ x (σ r)) k
    rw [dirichletNormalize_apply, dirichletNormalize_apply]
    congr 1
    exact (Fintype.sum_equiv σ (fun r ↦ x (σ r)) x fun _ ↦ rfl).symm
  have hmeas_eval : Measurable (fun v : EuclideanSpace ℝ ι ↦ fun k : κ ↦ v (σ k)) :=
    Measurable.of_eval fun k ↦
      ((continuous_apply (σ k)).comp (EuclideanSpace.equiv ι ℝ).continuous).measurable
  have hmeas_ofLp : Measurable (fun v : EuclideanSpace ℝ κ ↦ v.ofLp) :=
    (EuclideanSpace.equiv κ ℝ).continuous.measurable
  rw [TauCeti.Probability.dirichletMeasure_of_pos (a := b) hb,
    TauCeti.Probability.dirichletMeasure_of_pos (a := b ∘ σ) (fun k ↦ hb (σ k)),
    Measure.map_map hmeas_eval measurable_dirichletNormalize,
    Measure.map_map hmeas_ofLp measurable_dirichletNormalize]
  change (Measure.pi fun i ↦ gammaMeasure (b i) 1).map
      (fun x k ↦ dirichletNormalize x (σ k)) = _
  rw [hcomm]
  have hcomp_eq : (fun x : ι → ℝ ↦ (dirichletNormalize (fun k ↦ x (σ k))).ofLp) =
      ((fun v : EuclideanSpace ℝ κ ↦ v.ofLp) ∘ dirichletNormalize) ∘
        (fun x : ι → ℝ ↦ fun k ↦ x (σ k)) := rfl
  rw [hcomp_eq, ← Measure.map_map (hmeas_ofLp.comp measurable_dirichletNormalize)
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (σ k)), hpi]

/-- Subvector integrability on `dirichletMeasure` for any degree-$p$ positive-homogeneous
measurable kernel evaluated along an embedding `e : Fin k ↪ Fin n` (`1 ≤ k`). -/
theorem dirichlet_subvector_integrable_pow {k n p : ℕ} (hk : 1 ≤ k) (e : Fin k ↪ Fin n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {f : (Fin k → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_homog : ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : Fin k → ℝ⦄, x ∈ posOrthant k → f (c • x) = c ^ p * f x)
    (hf_int : Integrable (fun v : EuclideanSpace ℝ (Fin k) ↦ f v.ofLp)
      (dirichletMeasure (fun i : Fin k ↦ a (e i)))) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ f (fun i : Fin k ↦ u.ofLp (e i)))
      (dirichletMeasure a) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let _ : Nonempty (Fin n) := ⟨e ⟨0, hk⟩⟩
  let I : Finset (Fin n) := Finset.univ.image e
  have hI : I.Nonempty := ⟨e ⟨0, hk⟩, Finset.mem_image_of_mem e (Finset.mem_univ _)⟩
  let eI : Fin k ≃ I := finEmbEquiv e
  have hmeas_ofLp : Measurable (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp) :=
    (EuclideanSpace.equiv (Fin k) ℝ).continuous.measurable
  have hmeas_res : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i)) :=
    Measurable.of_eval fun i ↦
      ((continuous_apply (e i)).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable
  have hf_int_map : Integrable f
      ((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
        (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp)) :=
    (integrable_map_measure hf_meas.aestronglyMeasurable hmeas_ofLp.aemeasurable).mpr hf_int
  have h_eq : Integrable f ((dirichletMeasure a).map
      (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i))) := by
    by_cases hIc : Iᶜ.Nonempty
    · have hfac := ProbabilityTheory.map_restrict_dirichletMeasure_factorization ha hI hIc
      have hmeas_eI : Measurable (fun (w : I → ℝ) (i : Fin k) ↦ w (eI i)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply (eI i)
      have hcommL : (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i)) =
          (fun w i ↦ w (eI i)) ∘ (fun u (x : I) ↦ u x.1) := by
        funext u i; rfl
      have hmeas_smul : Measurable (fun z : ℝ × (Fin k → ℝ) ↦ z.1 • z.2) :=
        (continuous_fst.smul continuous_snd).measurable
      have hmap_sub :
          (dirichletMeasure a).map
              (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i)) =
            ((betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i)).prod
              ((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
                (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp))).map
              (fun z : ℝ × (Fin k → ℝ) ↦ z.1 • z.2) := by
        have hmeas_I : Measurable (fun (u : EuclideanSpace ℝ (Fin n)) (x : I) ↦ u x.1) :=
          Measurable.of_eval fun x : I ↦
            ((continuous_apply x.1).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable
        have hmeas_mulI : Measurable (fun q : ℝ × EuclideanSpace ℝ I ↦ fun x : I ↦ q.1 * q.2 x) :=
          Measurable.of_eval fun x : I ↦ measurable_fst.mul
            (((continuous_apply x).comp
              (EuclideanSpace.equiv I ℝ).continuous).measurable.comp measurable_snd)
        have hmeas_evalI :
            Measurable (fun (v : EuclideanSpace ℝ I) (i : Fin k) ↦ v (eI i)) :=
          Measurable.of_eval fun i ↦
            ((continuous_apply (eI i)).comp (EuclideanSpace.equiv I ℝ).continuous).measurable
        rw [hcommL, ← Measure.map_map hmeas_eI hmeas_I, hfac, Measure.map_map hmeas_eI hmeas_mulI]
        have hmul_comp : (fun w i ↦ w (eI i)) ∘
            (fun q : ℝ × EuclideanSpace ℝ I ↦ fun x : I ↦ q.1 * q.2 x) =
            (fun z : ℝ × (Fin k → ℝ) ↦ z.1 • z.2) ∘
              Prod.map id (fun (v : EuclideanSpace ℝ I) (i : Fin k) ↦ v (eI i)) := by
          funext q i; rfl
        rw [hmul_comp, ← Measure.map_map hmeas_smul (measurable_id.prodMap hmeas_evalI)]
        have : IsProbabilityMeasure (betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i)) :=
          ProbabilityTheory.isProbabilityMeasureBeta (Finset.sum_pos (fun i _ ↦ ha i) hI)
            (Finset.sum_pos (fun i _ ↦ ha i) hIc)
        have _ : Nonempty I := hI.to_subtype
        have : IsProbabilityMeasure (dirichletMeasure fun i : I ↦ a i.1) :=
          isProbabilityMeasure_dirichletMeasure fun i ↦ ha i.1
        rw [← Measure.map_prod_map _ _ measurable_id hmeas_evalI, Measure.map_id,
          dirichletMeasure_map_comp_equiv eI (fun i ↦ ha i.1)]
        rfl
      rw [hmap_sub]
      refine (integrable_map_measure hf_meas.aestronglyMeasurable
        hmeas_smul.aemeasurable).mpr ?_
      have hA_pos : 0 < ∑ i ∈ I, a i := Finset.sum_pos (fun i _ ↦ ha i) hI
      have hB_pos : 0 < ∑ i ∈ Iᶜ, a i := Finset.sum_pos (fun i _ ↦ ha i) hIc
      have hint_beta : Integrable (fun t : ℝ ↦ t ^ p)
          (betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i)) :=
        TauCeti.Probability.integrable_pow_betaMeasure hA_pos hB_pos p
      have hint_prod : Integrable (fun z : ℝ × (Fin k → ℝ) ↦ z.1 ^ p * f z.2)
          ((betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i)).prod
            ((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
              (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp))) :=
        hint_beta.mul_prod hf_int_map
      refine hint_prod.congr ?_
      have h_ae_t : ∀ᵐ t ∂betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i), 0 < t :=
        (TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _).mono fun _ ht ↦ ht.1
      have h_ae_v : ∀ᵐ v ∂((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
          (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp)), v ∈ posOrthant k :=
        (ae_map_iff (p := fun v : Fin k → ℝ ↦ v ∈ posOrthant k) hmeas_ofLp.aemeasurable
          (measurableSet_posOrthant k)).mpr (ae_posOrthant_dirichletMeasure _)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h_ae_t,
        Measure.quasiMeasurePreserving_snd.ae h_ae_v] with z ht hv
      exact (hf_homog ht hv).symm
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hIc
      have hsurj : Function.Surjective e := fun y ↦ by
        have hy : y ∈ I := hIc.symm ▸ Finset.mem_univ y
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
        exact ⟨i, hi⟩
      let σ : Fin k ≃ Fin n := Equiv.ofBijective e ⟨e.injective, hsurj⟩
      have heq : (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i)) =
          fun u ↦ fun i ↦ u (σ i) := rfl
      rw [heq, dirichletMeasure_map_comp_equiv σ ha]
      exact hf_int_map
  exact (integrable_map_measure hf_meas.aestronglyMeasurable hmeas_res.aemeasurable).mp h_eq

/-- **Dirichlet aggregation / subvector scaling identity** (`NPRI_paper.tex:1090--1116`,
`1882--1953`): for any embedding $e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ ($k \ge 1$)
and degree-$p$ positive-homogeneous measurable kernel $f$,
$\mathbb{E}_{\mathrm{Dir}(a)}[f(U_{e(1)}, \ldots, U_{e(k)})]
= \prod_{t=0}^{p-1} \frac{\sum_{i=1}^k a_{e(i)} + t}{\sum_{j=1}^n a_j + t}
\cdot \mathbb{E}_{\mathrm{Dir}(a \circ e)}[f(V_1, \ldots, V_k)]$. -/
theorem dirichlet_subvector_integral_pow {k n p : ℕ} (hk : 1 ≤ k) (e : Fin k ↪ Fin n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {f : (Fin k → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_homog : ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : Fin k → ℝ⦄, x ∈ posOrthant k → f (c • x) = c ^ p * f x)
    (hf_int : Integrable (fun v : EuclideanSpace ℝ (Fin k) ↦ f v.ofLp)
      (dirichletMeasure (fun i : Fin k ↦ a (e i)))) :
    ∫ u : EuclideanSpace ℝ (Fin n), f (fun i : Fin k ↦ u.ofLp (e i)) ∂dirichletMeasure a =
      (∏ t ∈ Finset.range p, ((∑ i : Fin k, a (e i) + t) / (∑ j : Fin n, a j + t))) *
        dirichletExpectation (fun i : Fin k ↦ a (e i)) f := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let _ : Nonempty (Fin n) := ⟨e ⟨0, hk⟩⟩
  let I : Finset (Fin n) := Finset.univ.image e
  have hI : I.Nonempty := ⟨e ⟨0, hk⟩, Finset.mem_image_of_mem e (Finset.mem_univ _)⟩
  let eI : Fin k ≃ I := finEmbEquiv e
  have hmeas_ofLp : Measurable (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp) :=
    (EuclideanSpace.equiv (Fin k) ℝ).continuous.measurable
  have hmeas_res : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i)) :=
    Measurable.of_eval fun i ↦
      ((continuous_apply (e i)).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable
  have hLHS :
      ∫ u : EuclideanSpace ℝ (Fin n), f (fun i : Fin k ↦ u.ofLp (e i)) ∂dirichletMeasure a =
        ∫ v : Fin k → ℝ, f v ∂((dirichletMeasure a).map
          (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i))) := by
    rw [integral_map hmeas_res.aemeasurable]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hmeas_res.aemeasurable).mpr
      (dirichlet_subvector_integrable_pow hk e ha hf_meas hf_homog hf_int) |>.1
  have hRHS_dir :
      dirichletExpectation (fun i : Fin k ↦ a (e i)) f =
        ∫ v : Fin k → ℝ, f v ∂((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
          (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp)) := by
    rw [dirichletExpectation_def, integral_map hmeas_ofLp.aemeasurable]
    exact ((integrable_map_measure hf_meas.aestronglyMeasurable
      hmeas_ofLp.aemeasurable).mpr hf_int).1
  rw [hLHS, hRHS_dir]
  by_cases hIc : Iᶜ.Nonempty
  · have hfac := ProbabilityTheory.map_restrict_dirichletMeasure_factorization ha hI hIc
    have hmeas_eI : Measurable (fun (w : I → ℝ) (i : Fin k) ↦ w (eI i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (eI i)
    have hcommL : (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i)) =
        (fun w i ↦ w (eI i)) ∘ (fun u (x : I) ↦ u x.1) := by
      funext u i; rfl
    have hmeas_I : Measurable (fun (u : EuclideanSpace ℝ (Fin n)) (x : I) ↦ u x.1) :=
      Measurable.of_eval fun x : I ↦
        ((continuous_apply x.1).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable
    have hmeas_mulI : Measurable (fun q : ℝ × EuclideanSpace ℝ I ↦ fun x : I ↦ q.1 * q.2 x) :=
      Measurable.of_eval fun x : I ↦ measurable_fst.mul
        (((continuous_apply x).comp
          (EuclideanSpace.equiv I ℝ).continuous).measurable.comp measurable_snd)
    have hmeas_evalI :
        Measurable (fun (v : EuclideanSpace ℝ I) (i : Fin k) ↦ v (eI i)) :=
      Measurable.of_eval fun i ↦
        ((continuous_apply (eI i)).comp (EuclideanSpace.equiv I ℝ).continuous).measurable
    have hmeas_smul : Measurable (fun z : ℝ × (Fin k → ℝ) ↦ z.1 • z.2) :=
      (continuous_fst.smul continuous_snd).measurable
    have : IsProbabilityMeasure (betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i)) :=
      ProbabilityTheory.isProbabilityMeasureBeta (Finset.sum_pos (fun i _ ↦ ha i) hI)
        (Finset.sum_pos (fun i _ ↦ ha i) hIc)
    have _ : Nonempty I := hI.to_subtype
    have : IsProbabilityMeasure (dirichletMeasure fun i : I ↦ a i.1) :=
      isProbabilityMeasure_dirichletMeasure fun i ↦ ha i.1
    have hmap_sub :
        (dirichletMeasure a).map
            (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i)) =
          ((betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i)).prod
            ((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
              (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp))).map
            (fun z : ℝ × (Fin k → ℝ) ↦ z.1 • z.2) := by
      rw [hcommL, ← Measure.map_map hmeas_eI hmeas_I, hfac, Measure.map_map hmeas_eI hmeas_mulI]
      have hmul_comp : (fun w i ↦ w (eI i)) ∘
          (fun q : ℝ × EuclideanSpace ℝ I ↦ fun x : I ↦ q.1 * q.2 x) =
          (fun z : ℝ × (Fin k → ℝ) ↦ z.1 • z.2) ∘
            Prod.map id (fun (v : EuclideanSpace ℝ I) (i : Fin k) ↦ v (eI i)) := by
        funext q i; rfl
      rw [hmul_comp, ← Measure.map_map hmeas_smul (measurable_id.prodMap hmeas_evalI)]
      rw [← Measure.map_prod_map _ _ measurable_id hmeas_evalI, Measure.map_id,
        dirichletMeasure_map_comp_equiv eI (fun i ↦ ha i.1)]
      rfl
    have hA_pos : 0 < ∑ i ∈ I, a i := Finset.sum_pos (fun i _ ↦ ha i) hI
    have hB_pos : 0 < ∑ i ∈ Iᶜ, a i := Finset.sum_pos (fun i _ ↦ ha i) hIc
    have h_ae_t : ∀ᵐ t ∂betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i), 0 < t :=
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _).mono fun _ ht ↦ ht.1
    have h_ae_v : ∀ᵐ v ∂((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
        (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp)), v ∈ posOrthant k :=
      (ae_map_iff (p := fun v : Fin k → ℝ ↦ v ∈ posOrthant k) hmeas_ofLp.aemeasurable
        (measurableSet_posOrthant k)).mpr (ae_posOrthant_dirichletMeasure _)
    have h_ae_hom :
        (fun z : ℝ × (Fin k → ℝ) ↦ f (z.1 • z.2)) =ᵐ[(betaMeasure (∑ i ∈ I, a i)
            (∑ i ∈ Iᶜ, a i)).prod ((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
              (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp))]
          fun z ↦ z.1 ^ p * f z.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h_ae_t,
        Measure.quasiMeasurePreserving_snd.ae h_ae_v] with z ht hv
      exact hf_homog ht hv
    have hf_int_smul : AEStronglyMeasurable f
        (((betaMeasure (∑ i ∈ I, a i) (∑ i ∈ Iᶜ, a i)).prod
          ((dirichletMeasure (fun i : Fin k ↦ a (e i))).map
            (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp))).map
          (fun z : ℝ × (Fin k → ℝ) ↦ z.1 • z.2)) := by
      rw [← hmap_sub]
      exact ((integrable_map_measure hf_meas.aestronglyMeasurable
        hmeas_res.aemeasurable).mpr (dirichlet_subvector_integrable_pow hk e ha hf_meas
          hf_homog hf_int)).1
    have : IsProbabilityMeasure (dirichletMeasure fun i : Fin k ↦ a (e i)) :=
      isProbabilityMeasure_dirichletMeasure fun i ↦ ha (e i)
    have : IsProbabilityMeasure ((dirichletMeasure fun i : Fin k ↦ a (e i)).map
        (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_ofLp.aemeasurable).mpr inferInstance
    rw [hmap_sub, integral_map hmeas_smul.aemeasurable hf_int_smul, integral_congr_ae h_ae_hom]
    rw [integral_prod_mul (fun t : ℝ ↦ t ^ p) f,
      TauCeti.Probability.integral_pow_betaMeasure_eq_prod hA_pos hB_pos p]
    have hsum_I : ∑ i ∈ I, a i = ∑ i : Fin k, a (e i) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
    have hsum_univ : (∑ i ∈ I, a i) + ∑ i ∈ Iᶜ, a i = ∑ j : Fin n, a j :=
      Finset.sum_add_sum_compl I a
    rw [hsum_univ, hsum_I]
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hIc
    have hsurj : Function.Surjective e := fun y ↦ by
      have hy : y ∈ I := hIc.symm ▸ Finset.mem_univ y
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      exact ⟨i, hi⟩
    let σ : Fin k ≃ Fin n := Equiv.ofBijective e ⟨e.injective, hsurj⟩
    have heq : (fun u : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ u.ofLp (e i)) =
        fun u ↦ fun i ↦ u (σ i) := rfl
    have hsum_eq : ∑ i : Fin k, a (e i) = ∑ j : Fin n, a j :=
      Fintype.sum_equiv σ (fun i ↦ a (e i)) a fun _ ↦ rfl
    have hprod_one : ∏ t ∈ Finset.range p,
        ((∑ i : Fin k, a (e i) + t) / (∑ j : Fin n, a j + t)) = 1 := by
      refine Finset.prod_eq_one fun t _ ↦ ?_
      rw [hsum_eq, div_self]
      have hpos : 0 < ∑ j : Fin n, a j :=
        Finset.sum_pos (fun j _ ↦ ha j) ⟨e ⟨0, hk⟩, Finset.mem_univ _⟩
      linarith [Nat.cast_nonneg (α := ℝ) t]
    rw [heq, dirichletMeasure_map_comp_equiv σ ha, hprod_one, one_mul]
    rfl

/-! ### 3. Shared Finite-Index Splitting and Categorical Expectation Helpers -/

/-- Canonical splitting equivalence between `(Fin k → β) × (Fin (n - k) → β)` and
`Fin n → β` for `k ≤ n`. -/
def finProdEquivFun {k n : ℕ} (hkn : k ≤ n) (β : Type*) :
    (Fin k → β) × (Fin (n - k) → β) ≃ (Fin n → β) where
  toFun p i := if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩
  invFun f := (fun i ↦ f (Fin.castLE hkn i), fun i ↦ f ⟨k + i.1, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (k + i.1 < k) := by omega
      simp [hnot]
  right_inv f := by
    ext i
    by_cases hi : i.1 < k
    · simp [hi]
    · simp only [dite_eq_right hi]
      congr 1
      exact Fin.ext (by dsimp; omega)

@[simp]
theorem finProdEquivFun_apply_castLE {k n : ℕ} (hkn : k ≤ n) {β : Type*}
    (p : (Fin k → β) × (Fin (n - k) → β)) (i : Fin k) :
    finProdEquivFun hkn β p (Fin.castLE hkn i) = p.1 i := by
  simp [finProdEquivFun, i.isLt]

theorem finProdEquivFun_sum {k n : ℕ} (hkn : k ≤ n) {β : Type*} (f : β → ℝ)
    (p : (Fin k → β) × (Fin (n - k) → β)) :
    ∑ i : Fin n, f (finProdEquivFun hkn β p i) =
      (∑ i : Fin k, f (p.1 i)) + ∑ i : Fin (n - k), f (p.2 i) := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    { toFun := Sum.elim (Fin.castLE hkn) (fun i ↦ ⟨k + i.1, by omega⟩)
      invFun := fun i ↦ if hi : i.1 < k then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - k, by omega⟩
      left_inv := fun s ↦ by
        rcases s with i | i
        · simp [i.isLt]
        · have hnot : ¬ (k + i.1 < k) := by omega
          simp [hnot]
      right_inv := fun i ↦ by
        by_cases hi : i.1 < k
        · simp [hi]
        · simp only [dite_eq_right hi, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e (fun x ↦ f (finProdEquivFun hkn β p (e x)))
    (fun i ↦ f (finProdEquivFun hkn β p i)) fun _ ↦ rfl]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬ (k + i.1 < k) := by omega
    simp [e, finProdEquivFun, hnot]

theorem finProdEquivFun_prod {k n : ℕ} (hkn : k ≤ n) {β : Type*} (f : β → ℝ)
    (p : (Fin k → β) × (Fin (n - k) → β)) :
    ∏ i : Fin n, f (finProdEquivFun hkn β p i) =
      (∏ i : Fin k, f (p.1 i)) * ∏ i : Fin (n - k), f (p.2 i) := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    { toFun := Sum.elim (Fin.castLE hkn) (fun i ↦ ⟨k + i.1, by omega⟩)
      invFun := fun i ↦ if hi : i.1 < k then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - k, by omega⟩
      left_inv := fun s ↦ by
        rcases s with i | i
        · simp [i.isLt]
        · have hnot : ¬ (k + i.1 < k) := by omega
          simp [hnot]
      right_inv := fun i ↦ by
        by_cases hi : i.1 < k
        · simp [hi]
        · simp only [dite_eq_right hi, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.prod_equiv e (fun x ↦ f (finProdEquivFun hkn β p (e x)))
    (fun i ↦ f (finProdEquivFun hkn β p i)) fun _ ↦ rfl]
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [e]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hnot : ¬ (k + i.1 < k) := by omega
    simp [e, finProdEquivFun, hnot]

/-- Expectation of a function of $Y_1, \ldots, Y_k$ under i.i.d. `categoricalMeasure π`. -/
theorem integral_iid_categorical {k ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {Y : Fin k → Ω → Fin ℓ} (hY_meas : ∀ i, Measurable (Y i)) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) (categoricalMeasure π) P) (φ : (Fin k → Fin ℓ) → ℝ) :
    ∫ ω, φ (fun i ↦ Y i ω) ∂P =
      ∑ j : Fin k → Fin ℓ, (∏ i : Fin k, (π.weights (j i) : ℝ)) * φ j := by
  have h_pi : P.map (fun ω i ↦ Y i ω) = Measure.pi fun _ : Fin k ↦ categoricalMeasure π := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable).mp hY_ind]
    congr 1; funext i; exact (hY_law i).map_eq
  have hmeas_φ : Measurable φ := measurable_of_finite φ
  rw [← integral_map (measurable_pi_iff.mpr hY_meas).aemeasurable hmeas_φ.aestronglyMeasurable,
    h_pi]
  have hprob : IsProbabilityMeasure (categoricalMeasure π) := inferInstance
  have hint_pi : Integrable φ (Measure.pi fun _ : Fin k ↦ categoricalMeasure π) :=
    Integrable.of_finite
  rw [integral_fintype hint_pi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : {j} = Set.pi univ (fun i : Fin k ↦ ({j i} : Set (Fin ℓ))) := by
    ext f
    simp [funext_iff]
  rw [measureReal_def, hj_eq, Measure.pi_pi]
  simp only [ENNReal.toReal_prod, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.categoricalMeasure_singleton]
  simp

end Papers.arxiv_2610_05621
