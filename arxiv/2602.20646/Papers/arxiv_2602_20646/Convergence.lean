module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.SgdProcess
public import Papers.arxiv_2602_20646.ErrorVariance
public import Papers.arxiv_2602_20646.ErrorBias
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Convergence of SGD with Perturbed Forward-Backward Passes (Section 5)

Formalizes Section 5 (`main.tex:786–937`) of `arXiv:2602.20646v1` for perturbed SGD
(`pertSgdIter`) in the general nonconvex and Polyak–Łojasiewicz (PL) regimes under standard Lean
axioms:
* `one_step_descent_nonconvex` and `convergence_nonconvex_general` (Theorem 3, `eq:l lipschitz1`),
* `convergence_nonconvex` and `convergence_nonconvex_succ` (Theorem 4, `thm: 5.2`),
* `convergence_pl_general`, `convergence_pl`, `convergence_pl_of_ne_const`, and
  `convergence_pl_eq_const` (Theorem 5, `thm54`, Eqs. `eq:new` and `eq:l lipschitz4_new`),
* `remark_nonconvex_zero_pert` and `remark_pl_zero_pert` (Remarks 1–2, `O(T^{-1/2})` and
  `O(T^{-1} ln T)` zero-perturbation rates).
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory
open scoped InnerProductSpace BigOperators

/-! ### Private inner-product conditional expectation and recurrence helpers -/

private noncomputable def weightCoordCLM {N : ℕ} {d_w : Fin N → ℕ}
    (i : Fin N) (j : Fin (d_w i)) : WeightSpace N d_w →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d_w i) ↦ ℝ)).toContinuousLinearMap).comp
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun k : Fin N ↦ EuclideanSpace ℝ (Fin (d_w k)))).toContinuousLinearMap)

private lemma abs_weightCoordCLM_le {N : ℕ} {d_w : Fin N → ℕ}
    (i : Fin N) (j : Fin (d_w i)) (w : WeightSpace N d_w) : |weightCoordCLM i j w| ≤ ‖w‖ := by
  change |(w.ofLp i).ofLp j| ≤ ‖w‖; rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (w.ofLp i) j).trans (PiLp.norm_apply_le w i)

private lemma inner_weightSpace_eq_sum {N : ℕ} {d_w : Fin N → ℕ} (a b : WeightSpace N d_w) :
    ⟪a, b⟫_ℝ = ∑ i : Fin N, ∑ j : Fin (d_w i), weightCoordCLM i j a * weightCoordCLM i j b := by
  rw [inner_weightSpace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (b.ofLp i).ofLp j * (a.ofLp i).ofLp j = (a.ofLp i).ofLp j * (b.ofLp i).ofLp j; ring

private lemma integrable_inner_of_sq {Ω E : Type*} {m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : Ω → E}
    (hf_meas : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P)
    (hg_meas : AEStronglyMeasurable g P) (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  refine ((hf2.const_mul (1 / 2)).add (hg2.const_mul (1 / 2))).mono'
    (continuous_inner.comp_aestronglyMeasurable (hf_meas.prodMk hg_meas)) ?_
  filter_upwards with ω; rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [abs_real_inner_le_norm (f ω) (g ω), sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma integrable_weightCoord_mul_of_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} {N : ℕ} {d_w : Fin N → ℕ} (i : Fin N) (j : Fin (d_w i))
    {f g : Ω → WeightSpace N d_w}
    (hf_meas : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P)
    (hg_meas : AEStronglyMeasurable g P) (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) :
    Integrable (fun ω ↦ weightCoordCLM i j (f ω) * weightCoordCLM i j (g ω)) P := by
  refine ((hf2.const_mul (1 / 2)).add (hg2.const_mul (1 / 2))).mono'
    (((weightCoordCLM i j).continuous.comp_aestronglyMeasurable hf_meas).mul
      ((weightCoordCLM i j).continuous.comp_aestronglyMeasurable hg_meas)) ?_
  filter_upwards with ω; rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  have hmul := mul_le_mul (abs_weightCoordCLM_le i j (f ω)) (abs_weightCoordCLM_le i j (g ω))
    (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma integral_inner_eq_integral_inner_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsFiniteMeasure P] (hm : m ≤ m₀) {N : ℕ} {d_w : Fin N → ℕ}
    {f g : Ω → WeightSpace N d_w} (hf_sm : StronglyMeasurable[m] f)
    (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) (hg_meas : AEStronglyMeasurable g P)
    (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) :
    ∫ ω, ⟪f ω, g ω⟫_ℝ ∂P = ∫ ω, ⟪f ω, P[g | m] ω⟫_ℝ ∂P := by
  have hg_int := integrable_of_integrable_norm_sq hg_meas hg2
  have hce_int : Integrable (P[g | m]) P := integrable_condExp
  have hf_meas : AEStronglyMeasurable f P := (hf_sm.mono hm).aestronglyMeasurable
  have hfg := fun i j ↦ integrable_weightCoord_mul_of_sq i j hf_meas hf2 hg_meas hg2
  have hfc := fun i j ↦ integrable_weightCoord_mul_of_sq i j hf_meas hf2
    hce_int.aestronglyMeasurable (integrable_norm_condExp_sq hm hg2)
  simp_rw [inner_weightSpace_eq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hfg i j,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hfc i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hfg i j,
    integral_finsetSum Finset.univ fun j _ ↦ hfc i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := m) (μ := P)
    ((weightCoordCLM i j).continuous.comp_stronglyMeasurable hf_sm) (hfg i j)
    ((weightCoordCLM i j).integrable_comp hg_int)
  have hcomm := (weightCoordCLM i j).comp_condExp_comm (m := m) hg_int
  calc ∫ ω, weightCoordCLM i j (f ω) * weightCoordCLM i j (g ω) ∂P
    _ = ∫ ω, P[(fun ω' ↦ weightCoordCLM i j (f ω')) *
          (fun ω' ↦ weightCoordCLM i j (g ω')) | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, weightCoordCLM i j (f ω) * weightCoordCLM i j (P[g | m] ω) ∂P := by
        refine integral_congr_ae ?_; filter_upwards [hpull, hcomm] with ω hp hc
        rw [hp]; exact congrArg (weightCoordCLM i j (f ω) * ·) hc.symm

private lemma integral_norm_condExp_zero_sq {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∫ ω, ‖P[fun _ : Ω ↦ (0 : E) | m] ω‖ ^ 2 ∂P = 0 := by
  change ∫ ω, ‖P[(0 : Ω → E) | m] ω‖ ^ 2 ∂P = 0; simp [condExp_zero]

private lemma mul_le_third_of_le_one_div {L γ : ℝ} (hL : 0 < L) (hγ : γ ≤ 1 / (3 * L)) :
    L * γ ≤ 1 / 3 :=
  (mul_le_mul_of_nonneg_left hγ hL.le).trans_eq (by field_simp [hL.ne'])

private lemma seq_nonconvex_telescope_le {L G B : ℕ → ℝ} {c₁ c₀ ℓStar : ℝ}
    (hc₁ : 0 < c₁) {T : ℕ} (hT : 0 < T)
    (hstep : ∀ t, L (t + 1) ≤ L t - c₁ * G t + c₀ + B t) (hlow : ℓStar ≤ L T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t ≤
      (L 0 - ℓStar) / (c₁ * T) + c₀ / c₁ + (1 / (c₁ * T)) * ∑ t ∈ Finset.range T, B t := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum : ∑ t ∈ Finset.range T, (L (t + 1) - L t) ≤
      ∑ t ∈ Finset.range T, (-c₁ * G t + c₀ + B t) :=
    Finset.sum_le_sum fun t _ ↦ by linarith [hstep t]
  rw [Finset.sum_range_sub L T, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right
    (show c₁ * ∑ t ∈ Finset.range T, G t ≤
      (L 0 - ℓStar) + (T : ℝ) * c₀ + ∑ t ∈ Finset.range T, B t by linarith) (mul_pos hc₁ hTpos).le
  rw [show c₁ * (∑ t ∈ Finset.range T, G t) / (c₁ * T) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, G t by field_simp [hc₁.ne', hTpos.ne'],
      show ((L 0 - ℓStar) + (T : ℝ) * c₀ + ∑ t ∈ Finset.range T, B t) / (c₁ * T) =
        (L 0 - ℓStar) / (c₁ * T) + c₀ / c₁ + (1 / (c₁ * T)) * ∑ t ∈ Finset.range T, B t by
        field_simp [hc₁.ne', hTpos.ne']] at hdiv
  exact hdiv

private lemma seq_pl_rec_le {a B : ℕ → ℝ} {r' r C₀ : ℝ}
    (hr'0 : 0 ≤ r') (hr'r : r' ≤ r) (hr1 : r < 1)
    (ha0 : 0 ≤ a 0) (hC₀ : 0 ≤ C₀) (hB : ∀ t, 0 ≤ B t)
    (hrec : ∀ t, a (t + 1) ≤ r' * a t + C₀ + B t) :
    ∀ T : ℕ, a T ≤ r ^ T * a 0 + (1 - r')⁻¹ * C₀ + ∑ t ∈ Finset.range T, r ^ (T - 1 - t) * B t
  | 0 => by
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
    linarith [mul_nonneg (inv_nonneg.mpr (sub_pos.mpr (hr'r.trans_lt hr1)).le) hC₀]
  | T + 1 => by
    have hr0 : 0 ≤ r := hr'0.trans hr'r
    have h1mr : 0 < 1 - r' := sub_pos.mpr (hr'r.trans_lt hr1)
    have h1 := mul_le_mul_of_nonneg_left (seq_pl_rec_le hr'0 hr'r hr1 ha0 hC₀ hB hrec T) hr'0
    have hterm1 : r' * (r ^ T * a 0) ≤ r ^ (T + 1) * a 0 := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right hr'r (mul_nonneg (pow_nonneg hr0 T) ha0)
    have hterm2 : r' * ((1 - r')⁻¹ * C₀) + C₀ = (1 - r')⁻¹ * C₀ := by field_simp [h1mr.ne']; ring
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, r ^ (T - 1 - t) * B t :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hr0 _) (hB t)
    have hrew : r * (∑ t ∈ Finset.range T, r ^ (T - 1 - t) * B t) + B T =
        ∑ t ∈ Finset.range (T + 1), r ^ ((T + 1) - 1 - t) * B t := by
      rw [Finset.mul_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        one_mul]
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [show T - t = (T - 1 - t) + 1 by have := Finset.mem_range.mp ht; omega, pow_succ']; ring
    linarith [hrec T, mul_le_mul_of_nonneg_right hr'r hsum_nn]

private lemma seq_pl_rec_mul_le {a B₀ : ℕ → ℝ} {r' r C₀ : ℝ}
    (hr'0 : 0 ≤ r') (hr'r : r' ≤ r) (hr1 : r < 1)
    (ha0 : 0 ≤ a 0) (hC₀ : 0 ≤ C₀) (hB₀ : ∀ t, 0 ≤ B₀ t)
    (hrec : ∀ t, a (t + 1) ≤ r' * a t + C₀ + r * B₀ t) (T : ℕ) :
    a T ≤ r ^ T * a 0 + (1 - r')⁻¹ * C₀ + ∑ t ∈ Finset.range T, r ^ (T - t) * B₀ t := by
  refine (seq_pl_rec_le hr'0 hr'r hr1 ha0 hC₀
    (fun t ↦ mul_nonneg (hr'0.trans hr'r) (hB₀ t)) hrec T).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [show T - t = (T - 1 - t) + 1 by have := Finset.mem_range.mp ht; omega, pow_succ]; ring

/-! ### Unified parametric one-step descent and nonconvex Theorems 3 and 4 (`main.tex:791–851`) -/

section Convergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
  {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
  {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
  [IsProbabilityMeasure dataDist] {ℱ : Filtration ℕ mΩ}
  {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ} {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))}
  {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}
  {L_dl C_df C_d2f L_f L_df L_d2f σ : ℝ}
  (hs : HasSmoothLoss net dataDist L_dl)
  (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
  (hor : HasStochasticOracle net dataDist σ)
  (hp : HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε)

include hs hop hdN hor hp

/-- Unified parametric one-step descent inequality (valid for any Fenchel weight `α > 0`):
`α = 1` gives nonconvex descent and `α = 3 / 2` gives the sharp PL recurrence. -/
private lemma one_step_descent_param
    {γ α : ℝ} (hγ0 : 0 < γ) (hα : 0 < α) (w₀ : WeightSpace N d_w)
    (hδ2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) (t : ℕ) :
    ∫ ω, populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ (t + 1) ω) ∂P ≤
      ∫ ω, populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ t ω) ∂P -
        γ * (1 / 2 - L_dl * γ / 2) * ∫ ω, ‖gradient (populationLoss net dataDist)
          (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P +
        ((1 + α) / 2) * L_dl * γ ^ 2 * σ ^ 2 +
        ((1 + α⁻¹) / 2) * L_dl * γ ^ 2 * ∫ ω, ‖pertWeightGrad net (x t ω)
          (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω) -
          weightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P +
        (1 - L_dl * γ) ^ 2 * (γ / 2) * ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω')
          (pertSgdIter net γ x δ ε w₀ t ω') (δ t ω') (ε t ω') -
          weightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω') | ℱ t] ω‖ ^ 2 ∂P := by
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) γ w₀
  have hor_iter := hp.toHasIterGradOracle hs hop hdN hor γ w₀ hδ2 hε2
  have hw2 := hp.integrable_sq_pertSgdIter hs hop hdN hor γ w₀ hδ2 hε2
  let w := pertSgdIter net γ x δ ε w₀
  let f : Ω → ℝ := fun ω ↦ populationLoss net dataDist (w t ω)
  let g : Ω → WeightSpace N d_w := fun ω ↦ gradient (populationLoss net dataDist) (w t ω)
  let uExact : Ω → WeightSpace N d_w := fun ω ↦ weightGrad net (x t ω) (w t ω) + regGrad net (w t ω)
  let d : Ω → WeightSpace N d_w := fun ω ↦
    pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) - weightGrad net (x t ω) (w t ω)
  let e : Ω → WeightSpace N d_w := fun ω ↦ uExact ω - g ω
  have hwt_sm := hfilt.stronglyMeasurable_w t
  have hwt_ae : AEStronglyMeasurable (w t) P := (hwt_sm.mono (ℱ.le t)).aestronglyMeasurable
  have hw1_ae : AEStronglyMeasurable (w (t + 1)) P :=
    ((hfilt.stronglyMeasurable_w (t + 1)).mono (ℱ.le (t + 1))).aestronglyMeasurable
  have hg_sm : StronglyMeasurable[ℱ t] g :=
    hs.lipGrad.continuous_grad.comp_stronglyMeasurable hwt_sm
  have hg_ae : AEStronglyMeasurable g P := (hg_sm.mono (ℱ.le t)).aestronglyMeasurable
  have hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
    hs.integrable_sq_grad_of_integrable_sq hwt_ae (hw2 t)
  have hg_int := integrable_of_integrable_norm_sq hg_ae hg2
  have hu_int : Integrable uExact P := hor_iter.integrable_grad t
  have he_int : Integrable e P := hu_int.sub hg_int
  have he2 : Integrable (fun ω ↦ ‖e ω‖ ^ 2) P := hor_iter.integrable_sq_dev t
  have hd_ae : AEStronglyMeasurable d P :=
    (((hfilt.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono (hfilt.ℋ_le t _)).sub
      ((hfilt.stronglyMeasurable_weightGrad hop.contDiff_one t).mono
        (hfilt.𝒢_le t 0))).aestronglyMeasurable
  have hd2 : Integrable (fun ω ↦ ‖d ω‖ ^ 2) P :=
    hfilt.integrable_sq_pertWeightGrad_sub hop hdN (hδ2 t) (hε2 t)
  have hce_d2 := integrable_norm_condExp_sq (ℱ.le t) hd2
  have hl_t : Integrable f P := hs.integrable_loss_of_integrable_sq hwt_ae (hw2 t)
  have hl_1 := hs.integrable_loss_of_integrable_sq hw1_ae (hw2 (t + 1))
  have hin_ge := integrable_inner_of_sq hg_ae hg2 he_int.aestronglyMeasurable he2
  have hin_gd := integrable_inner_of_sq hg_ae hg2 hd_ae hd2
  have hin_gdbar := integrable_inner_of_sq hg_ae hg2
    (integrable_condExp (m := ℱ t) (μ := P) (f := d)).aestronglyMeasurable hce_d2
  set c_g := γ * (1 - L_dl * γ / 2); set c_c := γ * (1 - L_dl * γ)
  set c_e := ((1 + α) / 2) * L_dl * γ ^ 2; set c_d := ((1 + α⁻¹) / 2) * L_dl * γ ^ 2
  have hpt : ∀ ω : Ω, populationLoss net dataDist (w (t + 1) ω) ≤ f ω - c_g * ‖g ω‖ ^ 2 -
      c_c * ⟪g ω, e ω⟫_ℝ - c_c * ⟪g ω, d ω⟫_ℝ + c_e * ‖e ω‖ ^ 2 + c_d * ‖d ω‖ ^ 2 := fun ω ↦ by
    have hs_pt := hs.apply_le_add_inner_add_div_norm_sq (w t ω) (w (t + 1) ω)
    have hdiff : w (t + 1) ω - w t ω = -γ • (g ω + (e ω + d ω)) := by
      dsimp only [w, uExact, d, e]; rw [pertSgdIter_succ, pertSgdStep_def, neg_smul]; abel
    have hnorm_sq : ‖g ω + (e ω + d ω)‖ ^ 2 = ‖g ω‖ ^ 2 + 2 * ⟪g ω, e ω⟫_ℝ + 2 * ⟪g ω, d ω⟫_ℝ +
        (‖e ω‖ ^ 2 + 2 * ⟪e ω, d ω⟫_ℝ + ‖d ω‖ ^ 2) := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_right]; ring
    have hcross_ed : 2 * ⟪e ω, d ω⟫_ℝ ≤ α * ‖e ω‖ ^ 2 + α⁻¹ * ‖d ω‖ ^ 2 := by
      have h1 : ⟪e ω, d ω⟫_ℝ ≤ ‖e ω‖ * ‖d ω‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm (e ω) (d ω))
      have h2 : 0 ≤ α⁻¹ * (α * ‖e ω‖ - ‖d ω‖) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hα.le) (sq_nonneg _)
      have h3 : α⁻¹ * (α * ‖e ω‖ - ‖d ω‖) ^ 2 =
          α * ‖e ω‖ ^ 2 - 2 * (‖e ω‖ * ‖d ω‖) + α⁻¹ * ‖d ω‖ ^ 2 := by
        field_simp [hα.ne']; ring
      linarith
    rw [hdiff, real_inner_smul_right, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, norm_smul, norm_neg, Real.norm_of_nonneg hγ0.le, mul_pow,
      hnorm_sq] at hs_pt
    have hmul_ed := mul_le_mul_of_nonneg_left hcross_ed
      (show 0 ≤ L_dl / 2 * γ ^ 2 by positivity [hs.l_dl_pos])
    dsimp only [f, c_g, c_c, c_e, c_d]; nlinarith [hs.l_dl_pos]
  have h1 : Integrable (fun ω ↦ f ω - c_g * ‖g ω‖ ^ 2) P := hl_t.sub (hg2.const_mul c_g)
  have h2 : Integrable (fun ω ↦ f ω - c_g * ‖g ω‖ ^ 2 - c_c * ⟪g ω, e ω⟫_ℝ) P :=
    h1.sub (hin_ge.const_mul c_c)
  have h3 : Integrable (fun ω ↦ f ω - c_g * ‖g ω‖ ^ 2 - c_c * ⟪g ω, e ω⟫_ℝ -
      c_c * ⟪g ω, d ω⟫_ℝ) P := h2.sub (hin_gd.const_mul c_c)
  have h4 : Integrable (fun ω ↦ f ω - c_g * ‖g ω‖ ^ 2 - c_c * ⟪g ω, e ω⟫_ℝ -
      c_c * ⟪g ω, d ω⟫_ℝ + c_e * ‖e ω‖ ^ 2) P := h3.add (he2.const_mul c_e)
  have hint_mono := integral_mono hl_1 (h4.add (hd2.const_mul c_d)) hpt
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add h4 (hd2.const_mul c_d), integral_add h3 (he2.const_mul c_e),
    integral_sub h2 (hin_gd.const_mul c_c), integral_sub h1 (hin_ge.const_mul c_c),
    integral_sub hl_t (hg2.const_mul c_g), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_mono
  have hge_zero : ∫ ω, ⟪g ω, e ω⟫_ℝ ∂P = 0 := by
    rw [integral_inner_eq_integral_inner_condExp (ℱ.le t) hg_sm hg2 he_int.aestronglyMeasurable he2]
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
    have hcg := condExp_of_stronglyMeasurable (ℱ.le t) hg_sm hg_int
    filter_upwards [condExp_sub hu_int hg_int (ℱ t), hor_iter.condExp_grad_eq t] with ω hs' hu'
    change ⟪g ω, P[uExact - g | ℱ t] ω⟫_ℝ = 0
    rw [hs', Pi.sub_apply, hu', hcg, sub_self, inner_zero_right]
  have he2_le : ∫ ω, ‖e ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
    rw [← integral_condExp (ℱ.le t)]
    exact (integral_mono_ae integrable_condExp (integrable_const _)
      (hor_iter.condExp_sq_dev_le t)).trans_eq (by simp)
  have hgd_le : -(c_c * ∫ ω, ⟪g ω, d ω⟫_ℝ ∂P) ≤ (γ / 2) * ∫ ω, ‖g ω‖ ^ 2 ∂P +
      ((1 - L_dl * γ) ^ 2 * (γ / 2)) * ∫ ω, ‖P[d | ℱ t] ω‖ ^ 2 ∂P := by
    rw [integral_inner_eq_integral_inner_condExp (ℱ.le t) hg_sm hg2 hd_ae hd2]
    have hint_gd' := integral_mono (hin_gdbar.const_mul (1 - L_dl * γ)).neg
      ((hg2.const_mul (1 / 2)).add (hce_d2.const_mul ((1 - L_dl * γ) ^ 2 / 2))) fun ω ↦ by
        have hsq : 0 ≤ ‖g ω + (1 - L_dl * γ) • P[d | ℱ t] ω‖ ^ 2 := sq_nonneg _
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right] at hsq
        simp only [Pi.add_apply, Pi.neg_apply]; linarith
    simp only [Pi.add_apply, Pi.neg_apply] at hint_gd'
    rw [integral_neg, integral_const_mul,
      integral_add (hg2.const_mul (1 / 2)) (hce_d2.const_mul ((1 - L_dl * γ) ^ 2 / 2)),
      integral_const_mul, integral_const_mul] at hint_gd'
    dsimp only [c_c]; nlinarith [hγ0]
  have hce_nn : 0 ≤ c_e := by dsimp only [c_e]; positivity [hs.l_dl_pos]
  rw [hge_zero, mul_zero, sub_zero,
    show c_g = γ / 2 + γ * (1 / 2 - L_dl * γ / 2) by dsimp only [c_g]; ring, add_mul] at hint_mono
  change ∫ ω, populationLoss net dataDist (w (t + 1) ω) ∂P ≤ ∫ ω, f ω ∂P -
    γ * (1 / 2 - L_dl * γ / 2) * ∫ ω, ‖g ω‖ ^ 2 ∂P + c_e * σ ^ 2 + c_d * ∫ ω, ‖d ω‖ ^ 2 ∂P +
      (1 - L_dl * γ) ^ 2 * (γ / 2) * ∫ ω, ‖P[d | ℱ t] ω‖ ^ 2 ∂P
  linarith [mul_le_mul_of_nonneg_left he2_le hce_nn]

/-- One-step nonconvex descent bound (`main.tex:802–825`) for perturbed SGD along `pertSgdIter`
when `0 < γ ≤ 1 / (3 * L_{∇ℓ})`. -/
theorem one_step_descent_nonconvex
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (3 * L_dl)) (w₀ : WeightSpace N d_w)
    (hδ2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) (t : ℕ) :
    ∫ ω, populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ (t + 1) ω) ∂P ≤
      ∫ ω, populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ t ω) ∂P -
        (γ / 6) * ∫ ω, ‖gradient (populationLoss net dataDist)
          (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P +
        L_dl * γ ^ 2 * σ ^ 2 +
        L_dl * γ ^ 2 * ∫ ω, ‖pertWeightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω)
          (δ t ω) (ε t ω) - weightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P +
        (γ / 2) * ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω')
          (δ t ω') (ε t ω') - weightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω') |
          ℱ t] ω‖ ^ 2 ∂P := by
  have hbase := one_step_descent_param hs hop hdN hor hp hγ0 one_pos w₀ hδ2 hε2 t
  rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, show (1 + (1 : ℝ)⁻¹) / 2 = 1 by norm_num,
    one_mul] at hbase
  have hLγ := mul_le_third_of_le_one_div hs.l_dl_pos hγ
  have hLγ0 : 0 ≤ L_dl * γ := mul_nonneg hs.l_dl_pos.le hγ0.le
  let w := pertSgdIter net γ x δ ε w₀
  have hg_nn : 0 ≤ ∫ ω, ‖gradient (populationLoss net dataDist) (w t ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hce_nn : 0 ≤ ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
      weightGrad net (x t ω') (w t ω') | ℱ t] ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right (show γ / 6 ≤ γ * (1 / 2 - L_dl * γ / 2) by nlinarith) hg_nn,
    mul_le_mul_of_nonneg_right (show (1 - L_dl * γ) ^ 2 ≤ 1 by nlinarith)
      (mul_nonneg (half_pos hγ0).le hce_nn)]

/-- Theorem 3 (`main.tex:791–835`, Eq. `eq:l lipschitz1`): finite-horizon nonconvex convergence
bound in terms of gradient-error variance `E[‖ũ_t - u_t‖²]` and bias `E[‖E_t[ũ_t - u_t]‖²]`. -/
theorem convergence_nonconvex_general
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (3 * L_dl)) (w₀ : WeightSpace N d_w)
    (hδ2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    {T : ℕ} (hT : 0 < T) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w') :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient (populationLoss net dataDist) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      6 * initGap net dataDist ℓStar w₀ / (γ * T) + 6 * L_dl * γ * σ ^ 2 +
        (6 * L_dl * γ / T) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖pertWeightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω) -
            weightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P +
        (3 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω')
            (δ t ω') (ε t ω') - weightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω') |
            ℱ t] ω‖ ^ 2 ∂P := by
  let w := pertSgdIter net γ x δ ε w₀
  let L : ℕ → ℝ := fun t ↦ ∫ ω, populationLoss net dataDist (w t ω) ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradient (populationLoss net dataDist) (w t ω)‖ ^ 2 ∂P
  let V : ℕ → ℝ := fun t ↦ ∫ ω, ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
    weightGrad net (x t ω) (w t ω)‖ ^ 2 ∂P
  let M : ℕ → ℝ := fun t ↦ ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
    weightGrad net (x t ω') (w t ω') | ℱ t] ω‖ ^ 2 ∂P
  have hT_ae : AEStronglyMeasurable (w T) P := (((hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) γ w₀).stronglyMeasurable_w T).mono
    (ℱ.le T)).aestronglyMeasurable
  have hlow : ℓStar ≤ L T := (by simp : ℓStar = ∫ _ω, ℓStar ∂P).trans_le <|
    integral_mono (integrable_const _) (hs.integrable_loss_of_integrable_sq hT_ae
      (hp.integrable_sq_pertSgdIter hs hop hdN hor γ w₀ hδ2 hε2 T)) fun _ ↦ hℓStar _
  have htel := seq_nonconvex_telescope_le (L := L) (G := G)
    (B := fun t ↦ L_dl * γ ^ 2 * V t + (γ / 2) * M t) (c₁ := γ / 6) (c₀ := L_dl * γ ^ 2 * σ ^ 2)
    (div_pos hγ0 (by norm_num)) hT
    (fun t ↦ by linarith [one_step_descent_nonconvex hs hop hdN hor hp hγ0 hγ w₀ hδ2 hε2 t]) hlow
  have hL0 : L 0 - ℓStar = initGap net dataDist ℓStar w₀ := by simp [L, w, initGap_def]
  rw [hL0, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htel
  refine htel.trans_eq ?_; field_simp [hγ0.ne', (Nat.cast_pos.mpr hT).ne']; ring

/-- Theorem 4 (`thm: 5.2`, `main.tex:840–851`, Eq. `eq:l lipschitz1_new`): nonconvex convergence
rate expressed explicitly in terms of forward/backward perturbation moments and conditional biases
using pre-noise forward filtrations `𝒢 t (fwdIdx k).castSucc`. -/
theorem convergence_nonconvex
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (3 * L_dl)) (w₀ : WeightSpace N d_w)
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    {T : ℕ} (hT : 0 < T) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w') :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient (populationLoss net dataDist) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      6 * initGap net dataDist ℓStar w₀ / (γ * T) + 6 * L_dl * γ * σ ^ 2 +
        (6 * L_dl * γ / T) * ∑ t ∈ Finset.range T,
          (∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P +
          ∑ k : Fin (N - 1), constCeEps C_df k * ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P) +
        (3 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k *
            ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P +
          ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k *
            ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P +
          ∑ k : Fin (N - 1), constCbEps C_df k * ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
            ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P) := by
  have hδ2 := fun t k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) γ w₀
  refine (convergence_nonconvex_general hs hop hdN hor hp hγ0 hγ w₀ hδ2 hε2 hT hℓStar).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      hfilt.integral_norm_pertWeightGrad_sub_sq_le hop hdN (hδ2 t) (hε2 t))
      (by positivity [hs.l_dl_pos]))) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
        hfilt.integral_norm_condExp_pertWeightGrad_sub_sq_le hop hdN (hδ4 t) (hε2 t))
        (by positivity)))

/-- Corollary of Theorem 4 (`thm: 5.2`) using post-noise forward filtrations `𝒢 t (fwdIdx k).succ`
via conditional-expectation tower monotonicity. -/
theorem convergence_nonconvex_succ
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (3 * L_dl)) (w₀ : WeightSpace N d_w)
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    {T : ℕ} (hT : 0 < T) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w') :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient (populationLoss net dataDist) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      6 * initGap net dataDist ℓStar w₀ / (γ * T) + 6 * L_dl * γ * σ ^ 2 +
        (6 * L_dl * γ / T) * ∑ t ∈ Finset.range T,
          (∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P +
          ∑ k : Fin (N - 1), constCeEps C_df k * ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P) +
        (3 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k *
            ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).succ] ω‖ ^ 2 ∂P +
          ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k *
            ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P +
          ∑ k : Fin (N - 1), constCbEps C_df k * ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
            ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P) := by
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) γ w₀
  refine (convergence_nonconvex hs hop hdN hor hp hγ0 hγ w₀ hδ4 hε2 hT hℓStar).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      add_le_add (add_le_add (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (integral_norm_condExp_sq_le_of_le ((𝒢 t).mono (fwdIdx k).castSucc_le_succ)
          (hfilt.𝒢_le t (fwdIdx k).succ)
          (integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)))
        (constCbDelta_nonneg N C_df C_d2f L_f L_df k)) le_rfl) le_rfl) (by positivity)))

/-! ### Convergence under the Polyak–Łojasiewicz condition: Theorem 5 (`main.tex:859–913`) -/

section PL

variable {μ ℓStar : ℝ} (hpl : HasPLCondition net dataDist μ ℓStar)
include hpl

private lemma one_step_descent_pl
    (hμL : μ ≤ L_dl) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (3 * L_dl)) (w₀ : WeightSpace N d_w)
    (hδ2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) (t : ℕ) :
    ∫ ω, (populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ (t + 1) ω) - ℓStar) ∂P ≤
      (1 - 2 * μ * γ / 3) *
        ∫ ω, (populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ t ω) - ℓStar) ∂P +
      (5 / 4) * L_dl * γ ^ 2 * σ ^ 2 +
      (1 - μ * γ / 3) * (L_dl * γ ^ 2 * ∫ ω, ‖pertWeightGrad net (x t ω)
          (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω) -
          weightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P +
        (γ / 2) * ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω')
          (δ t ω') (ε t ω') - weightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω') |
          ℱ t] ω‖ ^ 2 ∂P) := by
  let w := pertSgdIter net γ x δ ε w₀
  have hbase := one_step_descent_param hs hop hdN hor hp hγ0
    (by norm_num : (0 : ℝ) < 3 / 2) w₀ hδ2 hε2 t
  rw [show (1 + (3 / 2 : ℝ)) / 2 = 5 / 4 by norm_num,
    show (1 + (3 / 2 : ℝ)⁻¹) / 2 = 5 / 6 by norm_num] at hbase
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) γ w₀
  have hw2 := hp.integrable_sq_pertSgdIter hs hop hdN hor γ w₀ hδ2 hε2
  have hwt_ae : AEStronglyMeasurable (w t) P :=
    ((hfilt.stronglyMeasurable_w t).mono (ℱ.le t)).aestronglyMeasurable
  have hw1_ae : AEStronglyMeasurable (w (t + 1)) P :=
    ((hfilt.stronglyMeasurable_w (t + 1)).mono (ℱ.le (t + 1))).aestronglyMeasurable
  have hl_t := hs.integrable_loss_of_integrable_sq hwt_ae (hw2 t)
  have hl_1 := hs.integrable_loss_of_integrable_sq hw1_ae (hw2 (t + 1))
  have hpl_int : 2 * μ * ∫ ω, (populationLoss net dataDist (w t ω) - ℓStar) ∂P ≤
      ∫ ω, ‖gradient (populationLoss net dataDist) (w t ω)‖ ^ 2 ∂P := by
    have h := integral_mono ((hl_t.sub (integrable_const _)).const_mul (2 * μ))
      (hs.integrable_sq_grad_of_integrable_sq hwt_ae (hw2 t)) fun _ ↦ hpl.two_mul_sub_le_norm_sq _
    rwa [integral_const_mul] at h
  have hLγ := mul_le_third_of_le_one_div hs.l_dl_pos hγ
  have hμγ : μ * γ ≤ L_dl * γ := mul_le_mul_of_nonneg_right hμL hγ0.le
  have hLγ0 : 0 ≤ L_dl * γ := mul_nonneg hs.l_dl_pos.le hγ0.le
  have hg_nn : 0 ≤ ∫ ω, ‖gradient (populationLoss net dataDist) (w t ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hd_nn : 0 ≤ ∫ ω, ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
      weightGrad net (x t ω) (w t ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hce_nn : 0 ≤ ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
      weightGrad net (x t ω') (w t ω') | ℱ t] ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (show 5 / 6 ≤ 1 - μ * γ / 3 by linarith)
    (mul_nonneg (show 0 ≤ L_dl * γ ^ 2 by positivity [hs.l_dl_pos]) hd_nn)
  have h2 := mul_le_mul_of_nonneg_right (show (1 - L_dl * γ) ^ 2 ≤ 1 - μ * γ / 3 by nlinarith)
    (mul_nonneg (half_pos hγ0).le hce_nn)
  have h3 := (mul_le_mul_of_nonneg_left hpl_int (div_pos hγ0 (by norm_num : (0 : ℝ) < 3)).le).trans
    (mul_le_mul_of_nonneg_right (show γ / 3 ≤ γ * (1 / 2 - L_dl * γ / 2) by nlinarith) hg_nn)
  rw [integral_sub hl_1 (integrable_const _), integral_sub hl_t (integrable_const _)]
  rw [integral_sub hl_t (integrable_const _)] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3 ⊢; linarith

/-- General PL convergence bound (`main.tex:893–898`, Eq. `eq:new`) in terms of gradient-error
variance `E[‖ũ_t - u_t‖²]` and conditional bias `E[‖E_t[ũ_t - u_t]‖²]`, assuming `μ ≤ L_{∇ℓ}`. -/
theorem convergence_pl_general
    (hμL : μ ≤ L_dl) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (3 * L_dl)) (w₀ : WeightSpace N d_w)
    (hδ2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) (T : ℕ) :
    ∫ ω, (populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ T ω) - ℓStar) ∂P ≤
      (1 - μ * γ / 3) ^ T * initGap net dataDist ℓStar w₀ + 3 * L_dl * γ * σ ^ 2 / μ +
        L_dl * γ ^ 2 * ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) *
          ∫ ω, ‖pertWeightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω) -
            weightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ∂P +
        (γ / 2) * ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) *
          ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω')
            (δ t ω') (ε t ω') - weightGrad net (x t ω') (pertSgdIter net γ x δ ε w₀ t ω') |
            ℱ t] ω‖ ^ 2 ∂P := by
  let w := pertSgdIter net γ x δ ε w₀
  let a : ℕ → ℝ := fun t ↦ ∫ ω, (populationLoss net dataDist (w t ω) - ℓStar) ∂P
  let V : ℕ → ℝ := fun t ↦ ∫ ω, ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
    weightGrad net (x t ω) (w t ω)‖ ^ 2 ∂P
  let M : ℕ → ℝ := fun t ↦ ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
    weightGrad net (x t ω') (w t ω') | ℱ t] ω‖ ^ 2 ∂P
  let B₀ : ℕ → ℝ := fun t ↦ L_dl * γ ^ 2 * V t + (γ / 2) * M t
  have hLγ := mul_le_third_of_le_one_div hs.l_dl_pos hγ
  have hμγ : μ * γ ≤ L_dl * γ := mul_le_mul_of_nonneg_right hμL hγ0.le
  have hμγ_pos : 0 < μ * γ := mul_pos hpl.mu_pos hγ0
  have ha0 : 0 ≤ a 0 := by
    simp only [a, w, pertSgdIter_zero, integral_const, probReal_univ, one_smul]
    exact sub_nonneg.mpr (hpl.le_apply w₀)
  have hB₀ : ∀ t, 0 ≤ B₀ t := fun t ↦ add_nonneg
    (mul_nonneg (by positivity [hs.l_dl_pos]) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (half_pos hγ0).le (integral_nonneg fun _ ↦ sq_nonneg _))
  have hrec := seq_pl_rec_mul_le (by linarith : 0 ≤ 1 - 2 * μ * γ / 3)
    (by linarith : 1 - 2 * μ * γ / 3 ≤ 1 - μ * γ / 3) (by linarith : 1 - μ * γ / 3 < 1)
    ha0 (by positivity [hs.l_dl_pos]) hB₀
    (one_step_descent_pl hs hop hdN hor hp hpl hμL hγ0 hγ w₀ hδ2 hε2) T
  have hnoise_le : (1 - (1 - 2 * μ * γ / 3))⁻¹ * ((5 / 4) * L_dl * γ ^ 2 * σ ^ 2) ≤
      3 * L_dl * γ * σ ^ 2 / μ := by
    rw [show (1 - (1 - 2 * μ * γ / 3))⁻¹ * ((5 / 4) * L_dl * γ ^ 2 * σ ^ 2) =
        (15 / 8) * (L_dl * γ * σ ^ 2 / μ) by field_simp [hpl.mu_pos.ne', hγ0.ne']; ring,
      show 3 * L_dl * γ * σ ^ 2 / μ = 3 * (L_dl * γ * σ ^ 2 / μ) by ring]
    nlinarith [show 0 ≤ L_dl * γ * σ ^ 2 / μ by positivity [hs.l_dl_pos, hpl.mu_pos]]
  rw [show a 0 = initGap net dataDist ℓStar w₀ by simp [a, w, initGap_def],
    show ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) * B₀ t =
        L_dl * γ ^ 2 * ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) * V t +
          (γ / 2) * ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) * M t by
      simp_rw [show ∀ t, (1 - μ * γ / 3) ^ (T - t) * B₀ t =
          L_dl * γ ^ 2 * ((1 - μ * γ / 3) ^ (T - t) * V t) +
            (γ / 2) * ((1 - μ * γ / 3) ^ (T - t) * M t) from fun _ ↦ by dsimp only [B₀]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]] at hrec
  change a T ≤ _; linarith

/-- Theorem 5 (`thm54`, `main.tex:859–913`, Eq. `eq:l lipschitz4_new`): PL convergence bound in
terms of perturbation moments and pre-noise conditional biases `𝒢 t (fwdIdx k).castSucc`,
assuming `μ ≤ L_{∇ℓ}`. -/
theorem convergence_pl
    (hμL : μ ≤ L_dl) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (3 * L_dl)) (w₀ : WeightSpace N d_w)
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) (T : ℕ) :
    ∫ ω, (populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ T ω) - ℓStar) ∂P ≤
      (1 - μ * γ / 3) ^ T * initGap net dataDist ℓStar w₀ + 3 * L_dl * γ * σ ^ 2 / μ +
        L_dl * γ ^ 2 * ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) *
          (∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P +
          ∑ k : Fin (N - 1), constCeEps C_df k * ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P) +
        (γ / 2) * ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) *
          (∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k *
            ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P +
          ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k *
            ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P +
          ∑ k : Fin (N - 1), constCbEps C_df k * ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
            ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P) := by
  have hδ2 := fun t k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) γ w₀
  have hr_nn : 0 ≤ 1 - μ * γ / 3 := by
    linarith [mul_le_third_of_le_one_div hs.l_dl_pos hγ, mul_le_mul_of_nonneg_right hμL hγ0.le]
  refine (convergence_pl_general hs hop hdN hor hp hpl hμL hγ0 hγ w₀ hδ2 hε2 T).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (hfilt.integral_norm_pertWeightGrad_sub_sq_le hop hdN (hδ2 t)
        (hε2 t)) (pow_nonneg hr_nn _)) (by positivity [hs.l_dl_pos])))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        (hfilt.integral_norm_condExp_pertWeightGrad_sub_sq_le hop hdN (hδ4 t) (hε2 t))
        (pow_nonneg hr_nn _)) (half_pos hγ0).le))

/-- Theorem 5 (`thm54`) for any non-constant PL objective, automatically deriving `μ ≤ L_{∇ℓ}`
from `∃ w, ℓ(w) ≠ ℓ*` via `HasSmoothLoss.le_of_hasPLCondition`. -/
theorem convergence_pl_of_ne_const
    (hne : ∃ w : WeightSpace N d_w, populationLoss net dataDist w ≠ ℓStar)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (3 * L_dl)) (w₀ : WeightSpace N d_w)
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) (T : ℕ) :
    ∫ ω, (populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ T ω) - ℓStar) ∂P ≤
      (1 - μ * γ / 3) ^ T * initGap net dataDist ℓStar w₀ + 3 * L_dl * γ * σ ^ 2 / μ +
        L_dl * γ ^ 2 * ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) *
          (∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P +
          ∑ k : Fin (N - 1), constCeEps C_df k * ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P) +
        (γ / 2) * ∑ t ∈ Finset.range T, (1 - μ * γ / 3) ^ (T - t) *
          (∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k *
            ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P +
          ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k *
            ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P +
          ∑ k : Fin (N - 1), constCbEps C_df k * ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
            ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P) :=
  convergence_pl hs hop hdN hor hp hpl
    ((hs.le_of_hasPLCondition hpl).resolve_left fun hc ↦ let ⟨w, hw⟩ := hne; hw (hc w))
    hγ0 hγ w₀ hδ4 hε2 T

end PL

/-! ### Remarks 1 and 2: Zero-perturbation standard SGD rates (`main.tex:853–855, 915–917`) -/

/-- Remark 1 (`main.tex:853–855`): with zero perturbations `δ = 0, ε = 0` and step size
`γ = c_γ / √T ≤ 1 / (3 * L_{∇ℓ})`, perturbed SGD recovers the classical `O(T^{-1/2})` rate. -/
theorem remark_nonconvex_zero_pert (hδ : δ = 0) (hε : ε = 0) (w₀ : WeightSpace N d_w)
    {c_γ : ℝ} (hcγ : 0 < c_γ) {T : ℕ} (hT : 0 < T) (hγ : c_γ / Real.sqrt T ≤ 1 / (3 * L_dl))
    {ℓStar : ℝ} (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w') :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (populationLoss net dataDist)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      (6 * initGap net dataDist ℓStar w₀ / c_γ + 6 * L_dl * c_γ * σ ^ 2) / Real.sqrt T := by
  subst hδ hε
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hconv := convergence_nonconvex hs hop hdN hor hp (div_pos hcγ hsqrt) hγ w₀
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hT hℓStar
  simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 4 ≠ 0),
    integral_zero, mul_zero, Finset.sum_const_zero, add_zero,
    integral_norm_condExp_zero_sq] at hconv
  refine hconv.trans_eq ?_
  field_simp [hcγ.ne', hsqrt.ne', hTpos.ne']; rw [Real.sq_sqrt hTpos.le]; ring

/-- Remark 2 (`main.tex:915–917`): with zero perturbations `δ = 0, ε = 0` and step size
`γ = (3 / μ) * (ln T / T) ≤ 1 / (3 * L_{∇ℓ})` (`T ≥ 2`), perturbed SGD achieves `O(T⁻¹ ln T)`. -/
theorem remark_pl_zero_pert {μ ℓStar : ℝ} (hpl : HasPLCondition net dataDist μ ℓStar)
    (hδ : δ = 0) (hε : ε = 0) (w₀ : WeightSpace N d_w) {T : ℕ} (hT : 2 ≤ T)
    (hγ : (3 / μ) * (Real.log T / T) ≤ 1 / (3 * L_dl)) :
    ∫ ω, (populationLoss net dataDist
      (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ T ω) - ℓStar) ∂P ≤
      initGap net dataDist ℓStar w₀ / (T : ℝ) + 9 * L_dl * σ ^ 2 / μ ^ 2 * (Real.log T / T) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rcases hs.le_of_hasPLCondition hpl with hconst | hμL
  · simp only [hconst, sub_self, integral_zero, initGap_def, zero_div, zero_add]
    positivity [hs.l_dl_pos]
  · subst hδ hε
    let γ := (3 / μ) * (Real.log T / T)
    have hγ0 : 0 < γ := mul_pos (div_pos (by norm_num) hpl.mu_pos) (div_pos hlog_pos hTpos)
    have hconv := convergence_pl hs hop hdN hor hp hpl hμL hγ0 hγ w₀
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) T
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 4 ≠ 0),
      integral_zero, mul_zero, Finset.sum_const_zero, add_zero,
      integral_norm_condExp_zero_sq] at hconv
    have hbase_nn : 0 ≤ 1 - Real.log T / T := by
      rw [sub_nonneg, div_le_one hTpos]; linarith [Real.log_le_sub_one_of_pos hTpos]
    have hpow_le : (1 - μ * γ / 3) ^ T ≤ (T : ℝ)⁻¹ := by
      rw [show 1 - μ * γ / 3 = 1 - Real.log T / T by dsimp only [γ]; field_simp [hpl.mu_pos.ne']]
      calc (1 - Real.log T / T) ^ T
        _ ≤ (Real.exp (-(Real.log T / T))) ^ T :=
            pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (-(Real.log T / T))]) T
        _ = Real.exp ((T : ℝ) * -(Real.log T / T)) := (Real.exp_nat_mul _ T).symm
        _ = Real.exp (-Real.log T) := by congr 1; field_simp [hTpos.ne']
        _ = (T : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hTpos]
    have hterm1 : (1 - μ * γ / 3) ^ T * initGap net dataDist ℓStar w₀ ≤
        initGap net dataDist ℓStar w₀ / (T : ℝ) := by
      conv_rhs => rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hpow_le
        (by rw [initGap_def]; exact sub_nonneg.mpr (hpl.le_apply w₀))
    have hterm2 : 3 * L_dl * γ * σ ^ 2 / μ = 9 * L_dl * σ ^ 2 / μ ^ 2 * (Real.log T / T) := by
      dsimp only [γ]; field_simp [hpl.mu_pos.ne', hTpos.ne']; ring
    linarith

end Convergence

/-- Degenerate constant-objective complement to Theorem 5: when `ℓ` is identically `ℓ*`, the
expected optimality gap is `0` at every iteration `T`. -/
theorem convergence_pl_eq_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ} {net : OperatorChain N d_y d_w}
    {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))} {δ : ℕ → Ω → ForwardPert N d_y}
    {ε : ℕ → Ω → BackwardPert N d_y} {ℓStar : ℝ}
    (hconst : ∀ w : WeightSpace N d_w, populationLoss net dataDist w = ℓStar)
    (γ : ℝ) (w₀ : WeightSpace N d_w) (T : ℕ) :
    ∫ ω, (populationLoss net dataDist (pertSgdIter net γ x δ ε w₀ T ω) - ℓStar) ∂P = 0 := by
  simp [hconst]

end Papers.arxiv_2602_20646
