module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harekrushna Sahu, Pratik Jawanpuria, Pranay
   Sharma, "FedSEA: Achieving Benefit of Parallelization in Federated Online Learning",
   arXiv:2604.19336 (v1), https://arxiv.org/abs/2604.19336v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2604_19336.Algorithm

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Adaptedness, Integrability, and Conditional Expectation for FedSEA

Establishes the adaptedness, square-integrability, and conditional-expectation / orthogonality
identities for the `FedSEA` stochastic gradient process under `seaProductMeasure M D` and
`seaFiltration M`:

* `Papers.arxiv_2604_19336.stronglyMeasurable_fedSeaClientIter` and
  `Papers.arxiv_2604_19336.stronglyMeasurable_fedSeaVirtualIter`: $\mathcal{F}_t$-adaptedness of
  the client and virtual average iterates.
* `Papers.arxiv_2604_19336.memLp_gradF_comp_of_memLp`,
  `Papers.arxiv_2604_19336.memLp_fedSeaClientIter`, and
  `Papers.arxiv_2604_19336.memLp_fedSeaVirtualIter`: $L^2$ integrability of stochastic gradients,
  client iterates, and virtual average iterates.
* `Papers.arxiv_2604_19336.integrable_smooth_comp_of_memLp` and
  `Papers.arxiv_2604_19336.integrable_consensusError_of_memLp`: Bochner integrability of
  $L$-smooth loss compositions and consensus errors.
* `Papers.arxiv_2604_19336.condExp_norm_sum_pi_ae_eq`,
  `Papers.arxiv_2604_19336.integral_norm_sum_pi_centered_eq`,
  `Papers.arxiv_2604_19336.integral_inner_stochGradNoise_eq_zero`,
  `Papers.arxiv_2604_19336.integral_inner_past_stochGradNoise_eq_zero`, and
  `Papers.arxiv_2604_19336.integral_inner_avgGrad_eq`: conditional expectation under the round-$t$
  product law and martingale-difference orthogonality of stochastic gradient noise.

## Source correspondence

Supports the conditional expectation and expectation calculations across Section 4 of
`main.tex` (`arXiv:2604.19336v1`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section AdaptednessAndMoments

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma norm_add_sq_le_two_mul_aux {a b : E} :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a - b‖]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Every client iterate `x_{t,m}` of `FedSEA` is strongly measurable with respect to `ℱ_t`. -/
theorem stronglyMeasurable_fedSeaClientIter {M : ℕ} (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ)
    (x₁ : E) (hgradF : StronglyMeasurable (Function.uncurry gradF)) (t : ℕ) (m : Fin M) :
    StronglyMeasurable[seaFiltration (Ξ := Ξ) M t]
      (fun ω : ℕ × Fin M → Ξ ↦ fedSeaClientIter gradF η τ x₁ (fun s j ω ↦ ω (s, j)) t m ω) := by
  induction t generalizing m with
  | zero =>
    simp only [fedSeaClientIter_zero]
    exact stronglyMeasurable_const
  | succ t ih =>
    have hmono := (seaFiltration (Ξ := Ξ) M).mono (Nat.le_succ t)
    have hstep : ∀ j : Fin M, StronglyMeasurable[seaFiltration (Ξ := Ξ) M (t + 1)]
        (fun ω : ℕ × Fin M → Ξ ↦
          fedSeaClientIter gradF η τ x₁ (fun s l ω ↦ ω (s, l)) t j ω -
            η t • gradF (fedSeaClientIter gradF η τ x₁ (fun s l ω ↦ ω (s, l)) t j ω)
              (ω (t, j))) := by
      intro j
      have hx : StronglyMeasurable[seaFiltration (Ξ := Ξ) M (t + 1)]
          (fun ω : ℕ × Fin M → Ξ ↦
            fedSeaClientIter gradF η τ x₁ (fun s l ω ↦ ω (s, l)) t j ω) :=
        (ih j).mono hmono
      have hξ : Measurable[seaFiltration (Ξ := Ξ) M (t + 1)]
          (fun ω : ℕ × Fin M → Ξ ↦ ω (t, j)) :=
        seaSample_measurable_succ M t j
      have hg : StronglyMeasurable[seaFiltration (Ξ := Ξ) M (t + 1)]
          (fun ω : ℕ × Fin M → Ξ ↦
            gradF (fedSeaClientIter gradF η τ x₁ (fun s l ω ↦ ω (s, l)) t j ω) (ω (t, j))) :=
        hgradF.comp_measurable (hx.measurable.prodMk hξ)
      exact hx.sub (hg.const_smul (η t))
    by_cases hmod : t % τ = 0
    · simp only [fedSeaClientIter_succ, hmod, ↓reduceIte]
      exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hstep j).const_smul
        (M : ℝ)⁻¹
    · simp only [fedSeaClientIter_succ, hmod, ↓reduceIte]
      exact hstep m

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Every virtual average iterate `x_t` of `FedSEA` is strongly measurable with respect to `ℱ_t`. -/
theorem stronglyMeasurable_fedSeaVirtualIter {M : ℕ} (gradF : E → Ξ → E) (η : ℕ → ℝ) (τ : ℕ)
    (x₁ : E) (hgradF : StronglyMeasurable (Function.uncurry gradF)) (t : ℕ) :
    StronglyMeasurable[seaFiltration (Ξ := Ξ) M t]
      (fun ω : ℕ × Fin M → Ξ ↦
        fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ (fun s j ω ↦ ω (s, j))) t ω) := by
  simp_rw [fedSeaVirtualIter_def]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun m _ ↦
    stronglyMeasurable_fedSeaClientIter gradF η τ x₁ hgradF t m).const_smul (M : ℝ)⁻¹

private lemma measurable_seaSample_round (M t : ℕ) :
    Measurable (fun (ω : ℕ × Fin M → Ξ) (m : Fin M) ↦ ω (t, m)) :=
  measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (t, m)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
/-- Independence of client `m`'s round-`t` sample from the past filtration `ℱ_t`. -/
theorem indep_seaSample_coord {M : ℕ} (D : ℕ → Fin M → ProbabilityMeasure Ξ)
    (t : ℕ) (m : Fin M) :
    Indep (MeasurableSpace.comap (fun (ω : ℕ × Fin M → Ξ) ↦ ω (t, m)) inferInstance)
      (seaFiltration (Ξ := Ξ) M t) (seaProductMeasure M D) := by
  have hle : MeasurableSpace.comap (fun (ω : ℕ × Fin M → Ξ) ↦ ω (t, m)) inferInstance ≤
      (MeasurableSpace.pi (X := fun _ : Fin M ↦ Ξ)).comap
        (fun (ω : ℕ × Fin M → Ξ) (j : Fin M) ↦ ω (t, j)) := by
    have hcomp : (fun (ω : ℕ × Fin M → Ξ) ↦ ω (t, m)) =
        (fun (v : Fin M → Ξ) ↦ v m) ∘ (fun (ω : ℕ × Fin M → Ξ) (j : Fin M) ↦ ω (t, j)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply m).comap_le
  exact indep_of_indep_of_le_left (seaSample_indep_past M D t) hle

private lemma map_seaSample_round {M : ℕ} (D : ℕ → Fin M → ProbabilityMeasure Ξ) (t : ℕ) :
    (seaProductMeasure M D).map (fun (ω : ℕ × Fin M → Ξ) (m : Fin M) ↦ ω (t, m)) =
      Measure.pi fun m : Fin M ↦ (D t m : Measure Ξ) := by
  have hmeas : ∀ m : Fin M, AEMeasurable (fun (ω : ℕ × Fin M → Ξ) ↦ ω (t, m))
      (seaProductMeasure M D) :=
    fun m ↦ (measurable_pi_apply (t, m)).aemeasurable
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp (seaSample_iIndepFun_clients M D t)]
  congr 1
  ext m s _
  rw [seaSample_map_eq M D t m]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- The squared norm of an `L^2` vector-valued random variable is Bochner integrable. -/
theorem integrable_norm_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → E} (hX : MemLp X 2 P) : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq hX.norm.aestronglyMeasurable).mp
    ((memLp_norm_iff hX.aestronglyMeasurable).mpr hX)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The inner product of two `L^2` vector-valued random variables is Bochner integrable. -/
theorem integrable_inner_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) P :=
  ((memLp_norm_iff hX.aestronglyMeasurable).mpr hX).integrable_mul
    ((memLp_norm_iff hY.aestronglyMeasurable).mpr hY) |>.mono'
    (hX.aestronglyMeasurable.inner hY.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- Expectation of a coordinate evaluation under a product of probability measures equals the
marginal integral. -/
theorem integral_eval_pi {M : ℕ} (D : Fin M → ProbabilityMeasure Ξ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : Fin M) {g : Ξ → F}
    (hg : AEStronglyMeasurable g (D m : Measure Ξ)) :
    ∫ y : Fin M → Ξ, g (y m) ∂(Measure.pi fun j : Fin M ↦ (D j : Measure Ξ)) =
      ∫ y, g y ∂(D m : Measure Ξ) := by
  have hqp : MeasurePreserving (fun y : Fin M → Ξ ↦ y m)
      (Measure.pi fun j : Fin M ↦ (D j : Measure Ξ)) (D m : Measure Ξ) :=
    measurePreserving_eval (fun j : Fin M ↦ (D j : Measure Ξ)) m
  have hgm : AEStronglyMeasurable g
      ((Measure.pi fun j : Fin M ↦ (D j : Measure Ξ)).map (fun y : Fin M → Ξ ↦ y m)) := by
    rw [hqp.map_eq]
    exact hg
  rw [← integral_map hqp.measurable.aemeasurable hgm, hqp.map_eq]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma integral_norm_gradF_sq_le {D₀ : ProbabilityMeasure Ξ} {gradF : E → Ξ → E}
    {g₀ : E → E} {L s : ℝ} (_hL : 0 ≤ L)
    (hmem : ∀ x : E, MemLp (gradF x) 2 (D₀ : Measure Ξ))
    (hvar : ∀ x : E, ∫ y, ‖gradF x y - g₀ x‖ ^ 2 ∂(D₀ : Measure Ξ) ≤ s ^ 2)
    (hlip : ∀ x y : E, ‖g₀ x - g₀ y‖ ≤ L * ‖x - y‖) (x : E) :
    ∫ y, ‖gradF x y‖ ^ 2 ∂(D₀ : Measure Ξ) ≤
      2 * s ^ 2 + 4 * ‖g₀ 0‖ ^ 2 + 4 * L ^ 2 * ‖x‖ ^ 2 := by
  have hsub_mem : MemLp (fun y : Ξ ↦ gradF x y - g₀ x) 2 (D₀ : Measure Ξ) :=
    (hmem x).sub (memLp_const (E := E) (g₀ x))
  have h1 : Integrable (fun y ↦ ‖gradF x y - g₀ x‖ ^ 2) (D₀ : Measure Ξ) :=
    integrable_norm_sq_of_memLp hsub_mem
  have h2 : Integrable (fun _ : Ξ ↦ ‖g₀ x‖ ^ 2) (D₀ : Measure Ξ) := integrable_const _
  have hpt : ∀ y : Ξ, ‖gradF x y‖ ^ 2 ≤ 2 * ‖gradF x y - g₀ x‖ ^ 2 + 2 * ‖g₀ x‖ ^ 2 := by
    intro y
    have hadd := norm_add_sq_le_two_mul_aux (a := gradF x y - g₀ x) (b := g₀ x)
    simpa [sub_add_cancel] using hadd
  have hint : Integrable (fun y ↦ 2 * ‖gradF x y - g₀ x‖ ^ 2 + 2 * ‖g₀ x‖ ^ 2)
      (D₀ : Measure Ξ) := (h1.const_mul 2).add (h2.const_mul 2)
  have hmem_norm : Integrable (fun y ↦ ‖gradF x y‖ ^ 2) (D₀ : Measure Ξ) :=
    integrable_norm_sq_of_memLp (hmem x)
  have hmono : ∫ y, ‖gradF x y‖ ^ 2 ∂(D₀ : Measure Ξ) ≤
      2 * ∫ y, ‖gradF x y - g₀ x‖ ^ 2 ∂(D₀ : Measure Ξ) + 2 * ‖g₀ x‖ ^ 2 := by
    calc ∫ y, ‖gradF x y‖ ^ 2 ∂(D₀ : Measure Ξ)
        ≤ ∫ y, (2 * ‖gradF x y - g₀ x‖ ^ 2 + 2 * ‖g₀ x‖ ^ 2) ∂(D₀ : Measure Ξ) :=
          integral_mono hmem_norm hint hpt
      _ = 2 * ∫ y, ‖gradF x y - g₀ x‖ ^ 2 ∂(D₀ : Measure Ξ) + 2 * ‖g₀ x‖ ^ 2 := by
          rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
            integral_const]
          simp
  have hgx : ‖g₀ x‖ ^ 2 ≤ 2 * ‖g₀ 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2 := by
    have hn1 : ‖g₀ x‖ ≤ ‖g₀ 0‖ + L * ‖x‖ := by
      have hl := hlip x 0
      rw [sub_zero] at hl
      linarith [norm_sub_norm_le (g₀ x) (g₀ 0)]
    nlinarith [norm_nonneg (g₀ x), norm_nonneg (g₀ 0), mul_nonneg _hL (norm_nonneg x),
      sq_nonneg (‖g₀ 0‖ - L * ‖x‖)]
  linarith [hvar x]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Post-composition of a square-integrable random variable with an `L`-Lipschitz map is `L^2`. -/
theorem memLp_lipschitz_comp_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {L : ℝ} (hL : 0 ≤ L) {g : E → E}
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) {X : Ω → E} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ g (X ω)) 2 P := by
  have hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hg x y).continuous
  have hg_meas : AEStronglyMeasurable (fun ω ↦ g (X ω)) P :=
    hg_cont.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable
      hX.aestronglyMeasurable.aemeasurable
  have hnorm2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := integrable_norm_sq_of_memLp hX
  rw [← memLp_norm_iff hg_meas, memLp_two_iff_integrable_sq hg_meas.norm]
  refine ((integrable_const (2 * ‖g 0‖ ^ 2)).add (hnorm2.const_mul (2 * L ^ 2))).mono'
    (hg_meas.norm.pow 2) ?_
  filter_upwards with ω
  have hn1 : ‖g (X ω)‖ ≤ ‖g 0‖ + L * ‖X ω‖ := by
    have hl := hg (X ω) 0
    rw [sub_zero] at hl
    linarith [norm_sub_norm_le (g (X ω)) (g 0)]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖g (X ω)‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * L ^ 2 * ‖X ω‖ ^ 2
  nlinarith [norm_nonneg (g (X ω)), norm_nonneg (g 0), mul_nonneg hL (norm_nonneg (X ω)),
    sq_nonneg (‖g 0‖ - L * ‖X ω‖)]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Composition of `gradF` with an `ℱ_t`-measurable `L^2` iterate is `L^2` under
`seaProductMeasure`. -/
theorem memLp_gradF_comp_of_memLp {M : ℕ} (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    {t : ℕ} (m : Fin M) {X : (ℕ × Fin M → Ξ) → E}
    (hX_meas : StronglyMeasurable[seaFiltration (Ξ := Ξ) M t] X)
    (hX_memLp : MemLp X 2 (seaProductMeasure M D)) :
    MemLp (fun ω : ℕ × Fin M → Ξ ↦ gradF (X ω) (ω (t, m))) 2 (seaProductMeasure M D) := by
  let P := seaProductMeasure M D
  let ℱ := seaFiltration (Ξ := Ξ) M
  have hX_amb : Measurable X := hX_meas.measurable.mono (ℱ.le t) le_rfl
  have hY_meas : Measurable (fun ω : ℕ × Fin M → Ξ ↦ ω (t, m)) := measurable_pi_apply (t, m)
  have hcomp_meas : StronglyMeasurable (fun ω : ℕ × Fin M → Ξ ↦ gradF (X ω) (ω (t, m))) :=
    hgradF.comp_measurable (hX_amb.prodMk hY_meas)
  rw [← memLp_norm_iff hcomp_meas.aestronglyMeasurable,
    memLp_two_iff_integrable_sq hcomp_meas.norm.aestronglyMeasurable]
  have hprod : P.map (fun ω : ℕ × Fin M → Ξ ↦ (X ω, ω (t, m))) =
      (P.map X).prod (D t m : Measure Ξ) := by
    have hr := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      (ℱ.le t) hX_meas.measurable hY_meas (indep_seaSample_coord D t m) MeasurableSet.univ
    simpa [P, Measure.restrict_univ, seaSample_map_eq M D t m] using hr
  let φ : E × Ξ → ℝ := fun p ↦ ‖gradF p.1 p.2‖ ^ 2
  have hφ_meas : StronglyMeasurable φ := hgradF.norm.pow 2
  have hcomp_eq : (fun ω : ℕ × Fin M → Ξ ↦ ‖gradF (X ω) (ω (t, m))‖ ^ 2) =
      φ ∘ (fun ω ↦ (X ω, ω (t, m))) := rfl
  rw [hcomp_eq, ← integrable_map_measure hφ_meas.aestronglyMeasurable
      (hX_amb.prodMk hY_meas).aemeasurable,
    hprod, integrable_prod_iff hφ_meas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards with x
    exact integrable_norm_sq_of_memLp (hgradF_memLp t m x)
  · have hmeas_int : StronglyMeasurable (fun x : E ↦ ∫ y, ‖gradF x y‖ ^ 2 ∂(D t m : Measure Ξ)) :=
      hφ_meas.integral_prod_right'
    let C₀ : ℝ := 2 * (σ t m) ^ 2 + 4 * ‖expectedLocalGrad gradF (D t m) 0‖ ^ 2
    let C₁ : ℝ := 4 * L ^ 2
    have hX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (P.map X) := by
      have hsq_meas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ 2) (P.map X) :=
        (continuous_norm.pow 2).stronglyMeasurable.aestronglyMeasurable
      rw [integrable_map_measure hsq_meas hX_amb.aemeasurable]
      exact integrable_norm_sq_of_memLp hX_memLp
    have hdom : Integrable (fun x : E ↦ C₀ + C₁ * ‖x‖ ^ 2) (P.map X) := by
      have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
      exact (integrable_const C₀).add (hX_sq.const_mul C₁)
    have hmeas_int' : AEStronglyMeasurable
        (fun x : E ↦ ∫ y, ‖φ (x, y)‖ ∂(D t m : Measure Ξ)) (P.map X) := by
      simpa [φ, Real.norm_of_nonneg (sq_nonneg _)] using hmeas_int.aestronglyMeasurable
    refine hdom.mono' hmeas_int' ?_
    filter_upwards with x
    have hnn : 0 ≤ ∫ y, ‖gradF x y‖ ^ 2 ∂(D t m : Measure Ξ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp only [φ, Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg hnn]
    exact integral_norm_gradF_sq_le hL (hgradF_memLp t m) (hvar t m) (hlip t m) x

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Every client iterate `x_{t,m}` of `FedSEA` is square-integrable under `seaProductMeasure`. -/
theorem memLp_fedSeaClientIter {M : ℕ} (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    {L : ℝ} (hL : 0 ≤ L) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    (t : ℕ) (m : Fin M) :
    MemLp (fun ω : ℕ × Fin M → Ξ ↦ fedSeaClientIter gradF η τ x₁ (fun s j ω ↦ ω (s, j)) t m ω)
      2 (seaProductMeasure M D) := by
  induction t generalizing m with
  | zero =>
    simp only [fedSeaClientIter_zero]
    exact memLp_const x₁
  | succ t ih =>
    have hstep : ∀ j : Fin M, MemLp
        (fun ω : ℕ × Fin M → Ξ ↦
          fedSeaClientIter gradF η τ x₁ (fun s l ω ↦ ω (s, l)) t j ω -
            η t • gradF (fedSeaClientIter gradF η τ x₁ (fun s l ω ↦ ω (s, l)) t j ω)
              (ω (t, j))) 2 (seaProductMeasure M D) := by
      intro j
      have hg := memLp_gradF_comp_of_memLp gradF D σ hL hgradF hgradF_memLp hvar hlip j
        (stronglyMeasurable_fedSeaClientIter gradF η τ x₁ hgradF t j) (ih j)
      exact (ih j).sub (hg.const_smul (η t))
    by_cases hmod : t % τ = 0
    · simp only [fedSeaClientIter_succ, hmod, ↓reduceIte]
      exact (memLp_finsetSum Finset.univ fun j _ ↦ hstep j).const_smul (M : ℝ)⁻¹
    · simp only [fedSeaClientIter_succ, hmod, ↓reduceIte]
      exact hstep m

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Every virtual average iterate `x_t` of `FedSEA` is square-integrable under
`seaProductMeasure`. -/
theorem memLp_fedSeaVirtualIter {M : ℕ} (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    {L : ℝ} (hL : 0 ≤ L) (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    (t : ℕ) :
    MemLp (fun ω : ℕ × Fin M → Ξ ↦
      fedSeaVirtualIter (fedSeaClientIter gradF η τ x₁ (fun s j ω ↦ ω (s, j))) t ω)
      2 (seaProductMeasure M D) := by
  simp_rw [fedSeaVirtualIter_def]
  exact (memLp_finsetSum Finset.univ fun m _ ↦
    memLp_fedSeaClientIter gradF D σ η τ x₁ hL hgradF hgradF_memLp hvar hlip t m).const_smul
    (M : ℝ)⁻¹

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Composition of an `L`-smooth function with a square-integrable random variable is integrable. -/
theorem integrable_smooth_comp_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {X : Ω → E} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ f (X ω)) P := by
  have hf_meas : AEStronglyMeasurable (fun ω ↦ f (X ω)) P :=
    hsmooth.continuous.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable
      hX.aestronglyMeasurable.aemeasurable
  have hnorm1 : Integrable (fun ω ↦ ‖X ω‖) P := (hX.integrable one_le_two).norm
  have hnorm2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := integrable_norm_sq_of_memLp hX
  let B : Ω → ℝ := fun ω ↦ ‖f 0‖ + ‖g 0‖ * ‖X ω‖ + (L / 2) * ‖X ω‖ ^ 2
  have hB : Integrable B P :=
    ((integrable_const ‖f 0‖).add (hnorm1.const_mul ‖g 0‖)).add (hnorm2.const_mul (L / 2))
  refine hB.mono' hf_meas ?_
  filter_upwards with ω
  have hs := hsmooth.abs_sub_sub_inner_le 0 (X ω)
  simp only [sub_zero] at hs
  have hinner : ‖⟪g 0, X ω⟫‖ ≤ ‖g 0‖ * ‖X ω‖ := norm_inner_le_norm (g 0) (X ω)
  have habs : |f (X ω)| - |f 0 + ⟪g 0, X ω⟫| ≤ |f (X ω) - (f 0 + ⟪g 0, X ω⟫)| := by
    simpa [sub_sub] using abs_sub_abs_le_abs_sub (f (X ω)) (f 0 + ⟪g 0, X ω⟫)
  have hsub : f (X ω) - (f 0 + ⟪g 0, X ω⟫) = f (X ω) - f 0 - ⟪g 0, X ω⟫ :=
    sub_add_eq_sub_sub _ _ _
  rw [hsub] at habs
  have htri : |f 0 + ⟪g 0, X ω⟫| ≤ |f 0| + |⟪g 0, X ω⟫| := abs_add_le _ _
  have hf0 : |f 0| = ‖f 0‖ := (Real.norm_eq_abs (f 0)).symm
  have hin0 : |⟪g 0, X ω⟫| = ‖⟪g 0, X ω⟫‖ := (Real.norm_eq_abs _).symm
  change |f (X ω)| ≤ ‖f 0‖ + ‖g 0‖ * ‖X ω‖ + (L / 2) * ‖X ω‖ ^ 2
  linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- Consensus error `consensusError x xBar t` is Bochner integrable whenever the iterates at round
`t` are square-integrable. -/
theorem integrable_consensusError_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (x : ℕ → Fin M → Ω → E) (xBar : ℕ → Ω → E) (t : ℕ)
    (hx : ∀ m : Fin M, MemLp (x t m) 2 P) (hxBar : MemLp (xBar t) 2 P) :
    Integrable (fun ω ↦ consensusError x xBar t ω) P := by
  simp_rw [consensusError_def]
  refine (integrable_finsetSum Finset.univ fun m _ ↦ ?_).const_mul (M : ℝ)⁻¹
  exact integrable_norm_sq_of_memLp ((hx m).sub hxBar)

end AdaptednessAndMoments

section ConditionalAndOrthogonality

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Conditional expectation of the squared norm of the averaged round-`t` stochastic gradient
equals a.e. the product integral over `Fin M → Ξ`. -/
theorem condExp_norm_sum_pi_ae_eq {M : ℕ} (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    (t : ℕ) (X : Fin M → (ℕ × Fin M → Ξ) → E)
    (hX_meas : ∀ m : Fin M, StronglyMeasurable[seaFiltration (Ξ := Ξ) M t] (X m))
    (hX_memLp : ∀ m : Fin M, MemLp (X m) 2 (seaProductMeasure M D)) :
    (seaProductMeasure M D)[fun ω : ℕ × Fin M → Ξ ↦
        ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (X m ω) (ω (t, m))‖ ^ 2 |
      seaFiltration (Ξ := Ξ) M t] =ᵐ[seaProductMeasure M D]
      fun ω : ℕ × Fin M → Ξ ↦
        ∫ y : Fin M → Ξ, ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (X m ω) (y m)‖ ^ 2
          ∂(Measure.pi fun m : Fin M ↦ (D t m : Measure Ξ)) := by
  let P := seaProductMeasure M D
  let ℱ := seaFiltration (Ξ := Ξ) M
  let XTuple : (ℕ × Fin M → Ξ) → (Fin M → E) := fun ω m ↦ X m ω
  let YTuple : (ℕ × Fin M → Ξ) → (Fin M → Ξ) := fun ω m ↦ ω (t, m)
  have hX_tuple : Measurable[ℱ t] XTuple :=
    (@measurable_pi_iff (ℕ × Fin M → Ξ) (Fin M) (fun _ ↦ E) (ℱ t) _ XTuple).mpr
      fun m ↦ (hX_meas m).measurable
  have hY_tuple : Measurable YTuple := measurable_seaSample_round M t
  let fProd : (Fin M → E) × (Fin M → Ξ) → ℝ :=
    fun p ↦ ‖(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (p.1 m) (p.2 m)‖ ^ 2
  have hfProd : StronglyMeasurable fProd := by
    have hcoord : ∀ m : Fin M,
        Measurable (fun p : (Fin M → E) × (Fin M → Ξ) ↦ (p.1 m, p.2 m)) := fun m ↦
      ((measurable_pi_apply m).comp measurable_fst).prodMk
        ((measurable_pi_apply m).comp measurable_snd)
    have hsum : StronglyMeasurable (fun p : (Fin M → E) × (Fin M → Ξ) ↦
        ∑ m : Fin M, gradF (p.1 m) (p.2 m)) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun m _ ↦
        hgradF.comp_measurable (hcoord m)
    exact (hsum.const_smul (M : ℝ)⁻¹).norm.pow 2
  have hint : Integrable (fun ω ↦ fProd (XTuple ω, YTuple ω)) P := by
    have hmem_sum : MemLp (fun ω : ℕ × Fin M → Ξ ↦
        (M : ℝ)⁻¹ • ∑ m : Fin M, gradF (X m ω) (ω (t, m))) 2 P :=
      (memLp_finsetSum Finset.univ fun m _ ↦
        memLp_gradF_comp_of_memLp gradF D σ hL hgradF hgradF_memLp hvar hlip m
          (hX_meas m) (hX_memLp m)).const_smul (M : ℝ)⁻¹
    exact integrable_norm_sq_of_memLp hmem_sum
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t) hX_tuple hY_tuple (seaSample_indep_past M D t) hfProd hint
  rw [map_seaSample_round D t] at hce
  exact hce

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma integral_inner_pi_coord_eq_zero {M : ℕ} (D : Fin M → ProbabilityMeasure Ξ)
    {m₁ m₂ : Fin M} {φ₁ φ₂ : Ξ → E} (hφ₁ : MemLp φ₁ 2 (D m₁ : Measure Ξ))
    (hφ₂ : MemLp φ₂ 2 (D m₂ : Measure Ξ)) (hm : m₁ ≠ m₂)
    (hmean : ∫ y, φ₂ y ∂(D m₂ : Measure Ξ) = 0) :
    ∫ y : Fin M → Ξ, ⟪φ₁ (y m₁), φ₂ (y m₂)⟫
        ∂(Measure.pi fun m : Fin M ↦ (D m : Measure Ξ)) = 0 := by
  let ν := Measure.pi fun m : Fin M ↦ (D m : Measure Ξ)
  have hind : IndepFun (fun y : Fin M → Ξ ↦ y m₁) (fun y : Fin M → Ξ ↦ y m₂) ν :=
    (iIndepFun_pi (μ := fun m : Fin M ↦ (D m : Measure Ξ)) (fun _ ↦ aemeasurable_id)).indepFun hm
  have hmap : ν.map (fun y : Fin M → Ξ ↦ (y m₁, y m₂)) =
      (D m₁ : Measure Ξ).prod (D m₂ : Measure Ξ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply m₁).aemeasurable
      (measurable_pi_apply m₂).aemeasurable).mp hind,
      Measure.pi_map_eval (μ := fun m : Fin M ↦ (D m : Measure Ξ)) m₁,
      Measure.pi_map_eval (μ := fun m : Fin M ↦ (D m : Measure Ξ)) m₂]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
  let ψ : Ξ × Ξ → ℝ := fun p ↦ ⟪φ₁ p.1, φ₂ p.2⟫
  have hψ_meas : AEStronglyMeasurable ψ ((D m₁ : Measure Ξ).prod (D m₂ : Measure Ξ)) :=
    (hφ₁.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).inner
      (hφ₂.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hint_slice : ∀ y₁ : Ξ, Integrable (fun y₂ : Ξ ↦ ⟪φ₁ y₁, φ₂ y₂⟫) (D m₂ : Measure Ξ) := by
    intro y₁
    have hb : Integrable (fun y₂ ↦ ‖φ₁ y₁‖ * ‖φ₂ y₂‖) (D m₂ : Measure Ξ) :=
      (hφ₂.integrable one_le_two).norm.const_mul ‖φ₁ y₁‖
    have hc : AEStronglyMeasurable (fun _ : Ξ ↦ φ₁ y₁) (D m₂ : Measure Ξ) :=
      aestronglyMeasurable_const
    exact hb.mono' (hc.inner hφ₂.aestronglyMeasurable)
      (Eventually.of_forall fun y₂ ↦ norm_inner_le_norm (φ₁ y₁) (φ₂ y₂))
  have hprod_int : Integrable ψ ((D m₁ : Measure Ξ).prod (D m₂ : Measure Ξ)) := by
    rw [integrable_prod_iff hψ_meas]
    refine ⟨Eventually.of_forall hint_slice, ?_⟩
    have hbd : Integrable (fun y₁ ↦ ‖φ₁ y₁‖ * ∫ y₂, ‖φ₂ y₂‖ ∂(D m₂ : Measure Ξ))
        (D m₁ : Measure Ξ) :=
      (hφ₁.integrable one_le_two).norm.mul_const _
    refine hbd.mono' hψ_meas.norm.integral_prod_right' ?_
    filter_upwards with y₁
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_const_mul]
    exact integral_mono (hint_slice y₁).norm ((hφ₂.integrable one_le_two).norm.const_mul ‖φ₁ y₁‖)
      fun y₂ ↦ norm_inner_le_norm (φ₁ y₁) (φ₂ y₂)
  have hmeas_pair : Measurable (fun y : Fin M → Ξ ↦ (y m₁, y m₂)) :=
    (measurable_pi_apply m₁).prodMk (measurable_pi_apply m₂)
  have hψ_map : AEStronglyMeasurable ψ (ν.map (fun y : Fin M → Ξ ↦ (y m₁, y m₂))) := by
    rw [hmap]
    exact hψ_meas
  calc ∫ y : Fin M → Ξ, ⟪φ₁ (y m₁), φ₂ (y m₂)⟫ ∂ν
      = ∫ p : Ξ × Ξ, ψ p ∂(ν.map (fun y : Fin M → Ξ ↦ (y m₁, y m₂))) :=
        (integral_map hmeas_pair.aemeasurable hψ_map).symm
    _ = ∫ y₁, (∫ y₂, ⟪φ₁ y₁, φ₂ y₂⟫ ∂(D m₂ : Measure Ξ)) ∂(D m₁ : Measure Ξ) := by
        rw [hmap, integral_prod ψ hprod_int]
    _ = ∫ y₁, ⟪φ₁ y₁, ∫ y₂, φ₂ y₂ ∂(D m₂ : Measure Ξ)⟫ ∂(D m₁ : Measure Ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun y₁ ↦ ?_)
        exact _root_.integral_inner (hφ₂.integrable one_le_two) (φ₁ y₁)
    _ = 0 := by simp [hmean]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Second moment of a sum of independent mean-zero client functions under a product probability
measure equals the sum of their individual second moments. -/
theorem integral_norm_sum_pi_centered_eq {M : ℕ} (D : Fin M → ProbabilityMeasure Ξ)
    (φ : Fin M → Ξ → E) (hφ : ∀ m : Fin M, MemLp (φ m) 2 (D m : Measure Ξ))
    (hmean : ∀ m : Fin M, ∫ y, φ m y ∂(D m : Measure Ξ) = 0) :
    ∫ y : Fin M → Ξ, ‖∑ m : Fin M, φ m (y m)‖ ^ 2 ∂(Measure.pi fun m : Fin M ↦ (D m : Measure Ξ)) =
      ∑ m : Fin M, ∫ y, ‖φ m y‖ ^ 2 ∂(D m : Measure Ξ) := by
  let ν := Measure.pi fun m : Fin M ↦ (D m : Measure Ξ)
  have hcomp : ∀ m : Fin M, MemLp (fun y : Fin M → Ξ ↦ φ m (y m)) 2 ν := fun m ↦
    (hφ m).comp_measurePreserving (measurePreserving_eval (fun j : Fin M ↦ (D j : Measure Ξ)) m)
  have hint_pair : ∀ m₁ m₂ : Fin M,
      Integrable (fun y : Fin M → Ξ ↦ ⟪φ m₁ (y m₁), φ m₂ (y m₂)⟫) ν :=
    fun m₁ m₂ ↦ integrable_inner_of_memLp (hcomp m₁) (hcomp m₂)
  have hexp : ∀ y : Fin M → Ξ, ‖∑ m : Fin M, φ m (y m)‖ ^ 2 =
      ∑ m₁ : Fin M, ∑ m₂ : Fin M, ⟪φ m₁ (y m₁), φ m₂ (y m₂)⟫ := by
    intro y
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun m₁ _ ↦ inner_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦ hint_pair m₁ m₂]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hint_pair m₁ m₂,
    Finset.sum_eq_single m₁
      (fun m₂ _ hm ↦ integral_inner_pi_coord_eq_zero D (hφ m₁) (hφ m₂) hm.symm (hmean m₂))
      (fun hm₁ ↦ False.elim (hm₁ (Finset.mem_univ m₁)))]
  simp_rw [real_inner_self_eq_norm_sq]
  exact integral_eval_pi D m₁ ((hφ m₁).aestronglyMeasurable.norm.pow 2)

/-- Martingale-difference orthogonality: if `Z` is `ℱ_t`-measurable and square-integrable, its
inner product with any round-`t` centered stochastic gradient noise has zero expectation. -/
theorem integral_inner_stochGradNoise_eq_zero {M : ℕ} (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    {t : ℕ} (m : Fin M) {Z X : (ℕ × Fin M → Ξ) → E}
    (hZ_meas : StronglyMeasurable[seaFiltration (Ξ := Ξ) M t] Z)
    (hZ_memLp : MemLp Z 2 (seaProductMeasure M D))
    (hX_meas : StronglyMeasurable[seaFiltration (Ξ := Ξ) M t] X)
    (hX_memLp : MemLp X 2 (seaProductMeasure M D)) :
    ∫ ω : ℕ × Fin M → Ξ,
      ⟪Z ω, gradF (X ω) (ω (t, m)) - expectedLocalGrad gradF (D t m) (X ω)⟫
        ∂(seaProductMeasure M D) = 0 := by
  let P := seaProductMeasure M D
  let ℱ := seaFiltration (Ξ := Ξ) M
  let gLocal := expectedLocalGrad gradF (D t m)
  have hg_cont : Continuous gLocal :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hlip t m x y).continuous
  have hg_memLp : MemLp (fun ω ↦ gLocal (X ω)) 2 P :=
    memLp_lipschitz_comp_of_memLp hL (hlip t m) hX_memLp
  have hgrad_memLp : MemLp (fun ω ↦ gradF (X ω) (ω (t, m))) 2 P :=
    memLp_gradF_comp_of_memLp gradF D σ hL hgradF hgradF_memLp hvar hlip m hX_meas hX_memLp
  have hnoise_memLp : MemLp (fun ω ↦ gradF (X ω) (ω (t, m)) - gLocal (X ω)) 2 P :=
    hgrad_memLp.sub hg_memLp
  have hint : Integrable (fun ω ↦ ⟪Z ω, gradF (X ω) (ω (t, m)) - gLocal (X ω)⟫) P :=
    integrable_inner_of_memLp hZ_memLp hnoise_memLp
  let ZX : (ℕ × Fin M → Ξ) → E × E := fun ω ↦ (Z ω, X ω)
  have hZX : Measurable[ℱ t] ZX := hZ_meas.measurable.prodMk hX_meas.measurable
  let fProd : (E × E) × Ξ → ℝ := fun p ↦ ⟪p.1.1, gradF p.1.2 p.2 - gLocal p.1.2⟫
  have hfProd : StronglyMeasurable fProd :=
    (continuous_id.stronglyMeasurable.comp_measurable measurable_fst.fst).inner
      ((hgradF.comp_measurable (measurable_fst.snd.prodMk measurable_snd)).sub
        (hg_cont.stronglyMeasurable.comp_measurable measurable_fst.snd))
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t) hZX (measurable_pi_apply (t, m)) (indep_seaSample_coord D t m) hfProd hint
  rw [seaSample_map_eq M D t m] at hce
  rw [← integral_condExp (ℱ.le t), integral_congr_ae hce]
  have hzero : (fun ω : ℕ × Fin M → Ξ ↦
      ∫ y, ⟪Z ω, gradF (X ω) y - gLocal (X ω)⟫ ∂(D t m : Measure Ξ)) = fun _ ↦ 0 := by
    funext ω
    have hint_y : Integrable (fun y ↦ gradF (X ω) y - gLocal (X ω)) (D t m : Measure Ξ) :=
      ((hgradF_memLp t m (X ω)).integrable one_le_two).sub (integrable_const _)
    rw [_root_.integral_inner hint_y (Z ω)]
    have heq : ∫ y, (gradF (X ω) y - gLocal (X ω)) ∂(D t m : Measure Ξ) = 0 := by
      rw [integral_sub ((hgradF_memLp t m (X ω)).integrable one_le_two) (integrable_const _),
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      exact sub_self _
    rw [heq, inner_zero_right]
  rw [hzero, integral_zero]

/-- If `i < t`, any `ℱ_{i+1}`-measurable square-integrable `Z` is orthogonal to round-`t`
stochastic gradient noise. -/
theorem integral_inner_past_stochGradNoise_eq_zero {M : ℕ} (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    {i t : ℕ} (hit : i < t) (m : Fin M) {Z X : (ℕ × Fin M → Ξ) → E}
    (hZ_meas : StronglyMeasurable[seaFiltration (Ξ := Ξ) M (i + 1)] Z)
    (hZ_memLp : MemLp Z 2 (seaProductMeasure M D))
    (hX_meas : StronglyMeasurable[seaFiltration (Ξ := Ξ) M t] X)
    (hX_memLp : MemLp X 2 (seaProductMeasure M D)) :
    ∫ ω : ℕ × Fin M → Ξ,
      ⟪Z ω, gradF (X ω) (ω (t, m)) - expectedLocalGrad gradF (D t m) (X ω)⟫
        ∂(seaProductMeasure M D) = 0 :=
  integral_inner_stochGradNoise_eq_zero gradF D σ hL hgradF hgradF_memLp hvar hlip m
    (hZ_meas.mono ((seaFiltration (Ξ := Ξ) M).mono hit)) hZ_memLp hX_meas hX_memLp

/-- Replacing round-`t` stochastic gradients by their expected local gradients preserves inner
products with any `ℱ_t`-measurable square-integrable vector `Y`. -/
theorem integral_inner_avgGrad_eq {M : ℕ} (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hlip : ∀ t m x y,
      ‖expectedLocalGrad gradF (D t m) x - expectedLocalGrad gradF (D t m) y‖ ≤ L * ‖x - y‖)
    (t : ℕ) (X : Fin M → (ℕ × Fin M → Ξ) → E) (Y : (ℕ × Fin M → Ξ) → E)
    (hX_meas : ∀ m : Fin M, StronglyMeasurable[seaFiltration (Ξ := Ξ) M t] (X m))
    (hX_memLp : ∀ m : Fin M, MemLp (X m) 2 (seaProductMeasure M D))
    (hY_meas : StronglyMeasurable[seaFiltration (Ξ := Ξ) M t] Y)
    (hY_memLp : MemLp Y 2 (seaProductMeasure M D)) :
    ∫ ω : ℕ × Fin M → Ξ,
      ⟪(M : ℝ)⁻¹ • ∑ m : Fin M, gradF (X m ω) (ω (t, m)), Y ω⟫ ∂(seaProductMeasure M D) =
      ∫ ω : ℕ × Fin M → Ξ,
        ⟪(M : ℝ)⁻¹ • ∑ m : Fin M, expectedLocalGrad gradF (D t m) (X m ω), Y ω⟫
          ∂(seaProductMeasure M D) := by
  let P := seaProductMeasure M D
  have hg_memLp : ∀ m : Fin M, MemLp (fun ω ↦ expectedLocalGrad gradF (D t m) (X m ω)) 2 P :=
    fun m ↦ memLp_lipschitz_comp_of_memLp hL (hlip t m) (hX_memLp m)
  have hgrad_memLp : ∀ m : Fin M, MemLp (fun ω ↦ gradF (X m ω) (ω (t, m))) 2 P :=
    fun m ↦ memLp_gradF_comp_of_memLp gradF D σ hL hgradF hgradF_memLp hvar hlip m
      (hX_meas m) (hX_memLp m)
  have hint1 : ∀ m : Fin M, Integrable (fun ω ↦ ⟪gradF (X m ω) (ω (t, m)), Y ω⟫) P :=
    fun m ↦ integrable_inner_of_memLp (hgrad_memLp m) hY_memLp
  have hint2 : ∀ m : Fin M,
      Integrable (fun ω ↦ ⟪expectedLocalGrad gradF (D t m) (X m ω), Y ω⟫) P :=
    fun m ↦ integrable_inner_of_memLp (hg_memLp m) hY_memLp
  simp_rw [real_inner_smul_left, sum_inner]
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun m _ ↦ hint1 m,
    integral_finsetSum Finset.univ fun m _ ↦ hint2 m]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hzero := integral_inner_stochGradNoise_eq_zero gradF D σ hL hgradF hgradF_memLp hvar hlip m
    hY_meas hY_memLp (hX_meas m) (hX_memLp m)
  have hsub_eq : (fun ω : ℕ × Fin M → Ξ ↦
      ⟪Y ω, gradF (X m ω) (ω (t, m)) - expectedLocalGrad gradF (D t m) (X m ω)⟫) =
      (fun ω : ℕ × Fin M → Ξ ↦
        ⟪gradF (X m ω) (ω (t, m)), Y ω⟫ - ⟪expectedLocalGrad gradF (D t m) (X m ω), Y ω⟫) := by
    funext ω
    rw [inner_sub_right, real_inner_comm (Y ω), real_inner_comm (Y ω)]
  rw [hsub_eq, integral_sub (hint1 m) (hint2 m)] at hzero
  linarith

end ConditionalAndOrthogonality

end Papers.arxiv_2604_19336
