module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Generalizing the Fano inequality further", arXiv:2601.12027 (v1),
   https://arxiv.org/abs/2601.12027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12027.Defs

import Papers.arxiv_2601_12027.CVaRLowerBounds
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Formalization Counterexamples and Discrepancy Witnesses for `arXiv:2601.12027v1`

This module formalizes concrete counterexamples on `Bool × Bool` documenting exact domain and
attainment discrepancies in the compiled source `bare_jrnl.tex`
(`arXiv:2601.12027v1`, Section 6):

1. In  (lines 1363–1383), allowing negative thresholds `t < 0` can cause
   the hinge transform `l ↦ (l - t)_+ / Lmax` to exceed `1` (`erratum_cor_hinge_lower_out_of_range`)
   and can violate the inequality `Lmax * a_f^-(B; b_t) ≤ 𝔼[(L - t)_+]` even when
   `b_t = 𝔼[(L - t)_+] / Lmax` lies in `[0, 1]` (`erratum_cor_hinge_lower_ineq_false`).
2. In  (lines 1386–1398), minimizing over all `t ∈ ℝ` allows negative
   thresholds where the variational objective strictly exceeds `CVaR_α(L)`
   (`erratum_cor_cvar_lower_bt_neg_t`), and under the strict absolute-continuity convention of
   `InformationTheory.fDiv` (note `bare_jrnl.tex` line 623 leaves `0 * f(p/0)` unspecified), the
   infimum over `[0, Lmax]` or `[0, ∞)` need not be attained for finite-recession generators when
   `b_0 = 1` and `B < ∞` (`erratum_cor_cvar_lower_bt_unattained_min`).
3. In  (lines 1411–1415), substituting the pointwise bound at
   negative `t` fails (`erratum_cor_cvar_lower_kl_mixture_neg_t`), though the global minimum over
   `ℝ` still bounds `CVaR_α(L)` from below; in  (line 1159),
   `a ↦ D_f(Bern(a) ‖ Bern(b))` is lower semicontinuous rather than continuous at boundary `b = 0`
   (`erratum_thm_bern_ball_endpoint_discontinuous`).

## Main declarations

* `Papers.arxiv_2601_12027.erratum_cor_hinge_lower_out_of_range`
* `Papers.arxiv_2601_12027.erratum_cor_hinge_lower_ineq_false`
* `Papers.arxiv_2601_12027.erratum_cor_cvar_lower_bt_neg_t`
* `Papers.arxiv_2601_12027.erratum_cor_cvar_lower_bt_unattained_min`
* `Papers.arxiv_2601_12027.erratum_cor_cvar_lower_kl_mixture_neg_t`
* `Papers.arxiv_2601_12027.erratum_thm_bern_ball_endpoint_discontinuous`

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2601.12027v1`, Section 6,
  , , ,
  ).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical exposition.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2601_12027

section Helpers

private lemma integral_prod_bool (P : Measure (Bool × Bool)) [IsProbabilityMeasure P]
    (g : Bool × Bool → ℝ) :
    ∫ p, g p ∂P =
      P.real {(false, false)} * g (false, false) +
      P.real {(false, true)} * g (false, true) +
      P.real {(true, false)} * g (true, false) +
      P.real {(true, true)} * g (true, true) := by
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Measure.real_def, smul_eq_mul]
  ring

private lemma prod_bool_real_singleton (μ Q : Measure Bool) [SFinite Q] (a b : Bool) :
    (μ.prod Q).real {(a, b)} = μ.real {a} * Q.real {b} := by
  rw [Measure.real_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]

private lemma compProd_bool_real_singleton (μ : Measure Bool) [SFinite μ]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] (a b : Bool) :
    (μ ⊗ₘ κ).real {(a, b)} = μ.real {a} * (κ a).real {b} := by
  have hmeas : (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
    rw [Measure.compProd_apply (measurableSet_singleton (a, b)), lintegral_fintype,
      Fintype.sum_bool]
    cases a <;> simp [Set.preimage, mul_comm]
  rw [Measure.real_def, hmeas, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]

private lemma bernoulliMeasure_real_false (q : unitInterval) :
    (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl

private lemma bernoulliMeasure_real_true (q : unitInterval) :
    (bernoulliMeasure true false q).real {true} = (q : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)

private noncomputable def qHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def bernHalf : Measure Bool := bernoulliMeasure true false qHalf

private instance instIsProbabilityMeasureBernHalf : IsProbabilityMeasure bernHalf := by
  unfold bernHalf; infer_instance

private lemma bernHalf_false : bernHalf {false} = 1 / 2 := by
  rw [← ofReal_measureReal, bernHalf, bernoulliMeasure_real_false qHalf]
  norm_num [qHalf, ENNReal.ofReal_div_of_pos]

private noncomputable def errataKernel : Kernel Bool Bool :=
  Kernel.boolKernel (bernoulliMeasure true false 0) bernHalf

private instance instIsMarkovKernelErrataKernel : IsMarkovKernel errataKernel := by
  unfold errataKernel; infer_instance

private lemma errataKernel_false_ne_true : errataKernel false ≠ errataKernel true := by
  intro heq
  unfold errataKernel at heq
  rw [Kernel.boolKernel_false, Kernel.boolKernel_true] at heq
  have h1 := congrArg (fun ν : Measure Bool ↦ ν.real {true}) heq
  rw [bernoulliMeasure_real_true 0, bernHalf, bernoulliMeasure_real_true qHalf] at h1
  norm_num [qHalf] at h1

private def projSndLoss (p : Bool × Bool) : ℝ := if p.2 then 1 else 0

private lemma measurable_projSndLoss : Measurable projSndLoss := Measurable.of_discrete

private lemma projSndLoss_mem_Icc_two (p : Bool × Bool) : projSndLoss p ∈ Set.Icc (0 : ℝ) 2 := by
  dsimp [projSndLoss]; split_ifs <;> norm_num

private lemma convexOn_sub_one_sq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u ↦ (u - 1) ^ 2) := by
  refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linarith] at h

private lemma binaryFDiv_sub_one_sq_one_right (a : unitInterval) :
    binaryFDiv (fun u ↦ (u - 1) ^ 2) a 1 = if a = 1 then 0 else ⊤ :=
  binaryFDiv_one_right convexOn_sub_one_sq (by simp) a

private lemma binaryFDivSublevelInf_sub_one_sq_one (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    binaryFDivSublevelInf (fun u ↦ (u - 1) ^ 2) B 1 = 1 := by
  refine le_antisymm (binaryFDivSublevelInf_mem_Icc _ B 1).2 ?_
  rw [binaryFDivSublevelInf_def]
  refine le_csInf ⟨1, right_mem_Icc.mpr zero_le_one, by simp [binaryFDiv_self]⟩ ?_
  rintro a ⟨ha, hle⟩
  rw [binaryFDiv_sub_one_sq_one_right ⟨a, ha⟩] at hle
  by_cases ha1 : (⟨a, ha⟩ : unitInterval) = 1
  · exact (congrArg Subtype.val ha1).ge
  · simp only [ha1, ↓reduceIte] at hle
    exact absurd (top_le_iff.mp hle) hB

private lemma fDiv_sub_one_sq_errataKernel :
    fDiv (fun u ↦ (u - 1) ^ 2) (bernHalf ⊗ₘ errataKernel) (bernHalf.prod bernHalf) = 1 / 2 := by
  rw [fDiv_compProd_prod_const convexOn_sub_one_sq (by simp) bernHalf errataKernel bernHalf,
    lintegral_fintype, Fintype.sum_bool, errataKernel, Kernel.boolKernel_false,
    Kernel.boolKernel_true, fDiv_self (by simp) bernHalf]
  have hbin0 : fDiv (fun u ↦ (u - 1) ^ 2) (bernoulliMeasure true false 0) bernHalf = 1 := by
    unfold bernHalf
    have hq0 : 0 < (qHalf : ℝ) := by dsimp [qHalf]; norm_num
    have hq1 : (qHalf : ℝ) < 1 := by dsimp [qHalf]; norm_num
    rw [← binaryFDiv_def, binaryFDiv_sub_one_sq_of_pos_of_lt_one 0 hq0 hq1]
    norm_num [qHalf]
  rw [hbin0, bernHalf_false, zero_mul, zero_add, one_mul]

private lemma hingeExcessExpectation_bernHalf_prod_neg_three_halves :
    hingeExcessExpectation (bernHalf.prod bernHalf) projSndLoss (-3 / 2) / 2 = 1 := by
  rw [hingeExcessExpectation_def, integral_prod_bool (bernHalf.prod bernHalf)]
  simp only [prod_bool_real_singleton, bernHalf, bernoulliMeasure_real_false,
    bernoulliMeasure_real_true, projSndLoss, qHalf]
  norm_num

private lemma hingeExcessExpectation_errataKernel_neg_three_halves :
    hingeExcessExpectation (bernHalf ⊗ₘ errataKernel) projSndLoss (-3 / 2) = 7 / 4 := by
  rw [hingeExcessExpectation_def, integral_prod_bool (bernHalf ⊗ₘ errataKernel)]
  simp only [compProd_bool_real_singleton, errataKernel, Kernel.boolKernel_false,
    Kernel.boolKernel_true, bernHalf, bernoulliMeasure_real_false, bernoulliMeasure_real_true,
    projSndLoss, qHalf]
  norm_num

end Helpers

section ErratumHingeAndCVaRNegativeThreshold

/-- **Erratum 1a (, out-of-range hinge transform)**: for `Lmax = 2`,
`L (m, x) = if x then 2 else 0` taking values in `[0, 2]`, and `t = -1 < 0`,
`hingeTransform 2 (-1) (L (true, true)) = 3 / 2 ∉ Set.Icc 0 1`. -/
theorem erratum_cor_hinge_lower_out_of_range :
    let Lmax : ℝ := 2
    let L : Bool × Bool → ℝ := fun p ↦ if p.2 then 2 else 0
    let t : ℝ := -1
    (∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax) ∧
      hingeTransform Lmax t (L (true, true)) = 3 / 2 ∧
      hingeTransform Lmax t (L (true, true)) ∉ Set.Icc (0 : ℝ) 1 := by
  intro Lmax L t
  have hmem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax := by
    rintro ⟨_, _ | _⟩ <;> norm_num [L, Lmax]
  have hval : hingeTransform Lmax t (L (true, true)) = 3 / 2 := by
    rw [hingeTransform_apply]
    norm_num [L, Lmax, t]
  have hout : hingeTransform Lmax t (L (true, true)) ∉ Set.Icc (0 : ℝ) 1 := by
    rw [hval]
    norm_num
  exact ⟨hmem, hval, hout⟩

/-- **Erratum 1b (, strict violation for `t < 0` with `b_t ∈ [0, 1]`)**:
on `Bool × Bool` with `f(u) = (u - 1) ^ 2`, `μ = Q = Bern(1 / 2)`, `κ false = Bern(0)`,
`κ true = Bern(1 / 2)`, `Lmax = 2`, `L (m, x) = if x then 1 else 0 ∈ [0, 2]`, and `t = -3 / 2`,
the normalized benchmark excess expectation `b_t` equals `1 ∈ [0, 1]`, yet
`hingeExcessExpectation (μ ⊗ₘ κ) L t = 7 / 4 < 2 = Lmax * binaryFDivSublevelInf f B b_t`. -/
theorem erratum_cor_hinge_lower_ineq_false :
    ∃ (μ Q : Measure Bool) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure Q)
      (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (L : Bool × Bool → ℝ)
      (hb : hingeExcessExpectation (μ.prod Q) L (-3 / 2) / 2 ∈ Set.Icc (0 : ℝ) 1),
      κ false ≠ κ true ∧ Measurable L ∧ (∀ p, L p ∈ Set.Icc (0 : ℝ) 2) ∧
      fDiv (fun u ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q) = 1 / 2 ∧
      hingeExcessExpectation (μ ⊗ₘ κ) L (-3 / 2) = 7 / 4 ∧
      2 * binaryFDivSublevelInf (fun u ↦ (u - 1) ^ 2)
          (fDiv (fun u ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q))
          ⟨hingeExcessExpectation (μ.prod Q) L (-3 / 2) / 2, hb⟩ = 2 ∧
      hingeExcessExpectation (μ ⊗ₘ κ) L (-3 / 2) <
        2 * binaryFDivSublevelInf (fun u ↦ (u - 1) ^ 2)
          (fDiv (fun u ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q))
          ⟨hingeExcessExpectation (μ.prod Q) L (-3 / 2) / 2, hb⟩ := by
  have hb_mem :
      hingeExcessExpectation (bernHalf.prod bernHalf) projSndLoss (-3 / 2) / 2 ∈
        Set.Icc (0 : ℝ) 1 := by
    rw [hingeExcessExpectation_bernHalf_prod_neg_three_halves]; norm_num
  have hsub_val :
      2 * binaryFDivSublevelInf (fun u ↦ (u - 1) ^ 2)
        (fDiv (fun u ↦ (u - 1) ^ 2) (bernHalf ⊗ₘ errataKernel) (bernHalf.prod bernHalf))
        ⟨hingeExcessExpectation (bernHalf.prod bernHalf) projSndLoss (-3 / 2) / 2, hb_mem⟩ = 2 := by
    have hb1 :
        (⟨hingeExcessExpectation (bernHalf.prod bernHalf) projSndLoss (-3 / 2) / 2,
          hb_mem⟩ : unitInterval) = 1 :=
      Subtype.ext hingeExcessExpectation_bernHalf_prod_neg_three_halves
    rw [hb1, fDiv_sub_one_sq_errataKernel,
      binaryFDivSublevelInf_sub_one_sq_one (1 / 2) (by norm_num), mul_one]
  refine ⟨bernHalf, bernHalf, inferInstance, inferInstance, errataKernel, inferInstance,
    projSndLoss, hb_mem, errataKernel_false_ne_true, measurable_projSndLoss,
    projSndLoss_mem_Icc_two, fDiv_sub_one_sq_errataKernel,
    hingeExcessExpectation_errataKernel_neg_three_halves, hsub_val, ?_⟩
  rw [hingeExcessExpectation_errataKernel_neg_three_halves, hsub_val]
  norm_num

/-- **Erratum 2a (, negative thresholds violate `b_t ∈ [0, 1]` and the
pointwise Rockafellar–Uryasev comparison)**: in the same `Bool × Bool` model with `α = 1 / 2`,
`hingeExcessExpectation (μ.prod Q) L (-2) / 2 = 5 / 4 ∉ Set.Icc 0 1`, while at `t = -3 / 2` (where
`b_t = 1 ∈ [0, 1]`) the variational objective equals `5 / 2`, strictly exceeding both the
Rockafellar–Uryasev objective `(-3 / 2) + (1 - 1 / 2)⁻¹ * 𝔼[(L - (-3 / 2))_+] = 2` and
`rvExpectedShortfall (μ ⊗ₘ κ) (1 / 2) L ≤ 1 / 2`. -/
theorem erratum_cor_cvar_lower_bt_neg_t :
    ∃ (μ Q : Measure Bool) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure Q)
      (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (L : Bool × Bool → ℝ)
      (b : ℝ → unitInterval),
      κ false ≠ κ true ∧ Measurable L ∧ (∀ p, L p ∈ Set.Icc (0 : ℝ) 2) ∧
      (∀ t ≥ 0, (b t : ℝ) = hingeExcessExpectation (μ.prod Q) L t / 2) ∧
      (b (-3 / 2) : ℝ) = hingeExcessExpectation (μ.prod Q) L (-3 / 2) / 2 ∧
      hingeExcessExpectation (μ.prod Q) L (-2) / 2 ∉ Set.Icc (0 : ℝ) 1 ∧
      (-3 / 2 : ℝ) + (1 - 1 / 2)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L (-3 / 2) = 2 ∧
      rvExpectedShortfall (μ ⊗ₘ κ) (1 / 2) L ≤ 1 / 2 ∧
      cvarSublevelObj (fun u ↦ (u - 1) ^ 2)
        (fDiv (fun u ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q)) 2 (1 / 2) b (-3 / 2) = 5 / 2 ∧
      (-3 / 2 : ℝ) + (1 - 1 / 2)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L (-3 / 2) <
        cvarSublevelObj (fun u ↦ (u - 1) ^ 2)
          (fDiv (fun u ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q)) 2 (1 / 2) b (-3 / 2) ∧
      rvExpectedShortfall (μ ⊗ₘ κ) (1 / 2) L <
        cvarSublevelObj (fun u ↦ (u - 1) ^ 2)
          (fDiv (fun u ↦ (u - 1) ^ 2) (μ ⊗ₘ κ) (μ.prod Q)) 2 (1 / 2) b (-3 / 2) := by
  let f : ℝ → ℝ := fun u ↦ (u - 1) ^ 2
  let μ := bernHalf
  let κ := errataKernel
  let L := projSndLoss
  have hL_meas : Measurable L := measurable_projSndLoss
  have hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) 2 := projSndLoss_mem_Icc_two
  have hbench_neg2 : hingeExcessExpectation (μ.prod μ) L (-2) / 2 ∉ Set.Icc (0 : ℝ) 1 := by
    rw [hingeExcessExpectation_def, integral_prod_bool (μ.prod μ)]
    simp only [prod_bool_real_singleton, μ, bernHalf, bernoulliMeasure_real_false,
      bernoulliMeasure_real_true, L, projSndLoss, qHalf]
    norm_num
  have hb_mem : hingeExcessExpectation (μ.prod μ) L (-3 / 2) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hingeExcessExpectation_bernHalf_prod_neg_three_halves]; norm_num
  have hp_val : hingeExcessExpectation (μ ⊗ₘ κ) L (-3 / 2) = 7 / 4 :=
    hingeExcessExpectation_errataKernel_neg_three_halves
  have hsub_val : 2 * binaryFDivSublevelInf f (fDiv f (μ ⊗ₘ κ) (μ.prod μ))
      ⟨hingeExcessExpectation (μ.prod μ) L (-3 / 2) / 2, hb_mem⟩ = 2 := by
    have hb1 : (⟨hingeExcessExpectation (μ.prod μ) L (-3 / 2) / 2, hb_mem⟩ : unitInterval) = 1 :=
      Subtype.ext hingeExcessExpectation_bernHalf_prod_neg_three_halves
    rw [hb1, fDiv_sub_one_sq_errataKernel,
      binaryFDivSublevelInf_sub_one_sq_one (1 / 2) (by norm_num), mul_one]
  classical
  let b : ℝ → unitInterval := fun t ↦
    if ht : 0 ≤ t then hingeBenchmarkProb μ μ L (by norm_num) hL_mem ht
    else ⟨hingeExcessExpectation (μ.prod μ) L (-3 / 2) / 2, hb_mem⟩
  have hb_spec : ∀ t ≥ 0, (b t : ℝ) = hingeExcessExpectation (μ.prod μ) L t / 2 := fun t ht ↦ by
    simp only [b, ht, ↓reduceDIte, coe_hingeBenchmarkProb]
  have hnot : ¬ (0 : ℝ) ≤ -3 / 2 := by norm_num
  have hb_neg : b (-3 / 2) = ⟨hingeExcessExpectation (μ.prod μ) L (-3 / 2) / 2, hb_mem⟩ := by
    simp only [b, hnot, ↓reduceDIte]
  have hobj_val : cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod μ)) 2 (1 / 2) b (-3 / 2) = 5 / 2 := by
    rw [cvarSublevelObj_apply, hb_neg]
    linarith
  have hru_val : (-3 / 2 : ℝ) + (1 - 1 / 2)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L (-3 / 2) = 2 := by
    rw [hp_val]
    norm_num
  have hcvar_le : rvExpectedShortfall (μ ⊗ₘ κ) (1 / 2) L ≤ 1 / 2 := by
    have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    rw [rvExpectedShortfall_eq_sInf_Icc hL_meas hL_mem hα]
    have h0_mem : (0 : ℝ) + (1 - 1 / 2)⁻¹ * ∫ p, max (L p - 0) 0 ∂(μ ⊗ₘ κ) ∈
        (fun t : ℝ ↦ t + (1 - 1 / 2)⁻¹ * ∫ p, max (L p - t) 0 ∂(μ ⊗ₘ κ)) ''
          Set.Icc 0 2 :=
      ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hle_ru := csInf_le ⟨0, by
      rintro _ ⟨t, ht, rfl⟩
      exact add_nonneg ht.1 (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ le_max_right _ _))⟩
      h0_mem
    have hL_int : Integrable L (μ ⊗ₘ κ) :=
      Integrable.of_bound hL_meas.aestronglyMeasurable 2
        (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hL_mem p).1]; exact (hL_mem p).2)
    have hint_neg : hingeExcessExpectation (μ ⊗ₘ κ) L (-3 / 2) =
        (∫ p, L p ∂(μ ⊗ₘ κ)) + 3 / 2 := by
      rw [hingeExcessExpectation_def]
      have hcongr : (fun p ↦ max (L p - (-3 / 2)) 0) = fun p ↦ L p + 3 / 2 := by
        ext p
        have hp0 : 0 ≤ L p := (hL_mem p).1
        rw [max_eq_left (by linarith)]
        ring
      rw [hcongr, integral_add hL_int (integrable_const _), integral_const, probReal_univ,
        one_smul]
    have hint_0 : ∫ p, max (L p - 0) 0 ∂(μ ⊗ₘ κ) = ∫ p, L p ∂(μ ⊗ₘ κ) := by
      have hcongr : (fun p ↦ max (L p - 0) 0) = L := by
        ext p
        rw [sub_zero]
        exact max_eq_left (hL_mem p).1
      rw [hcongr]
    linarith
  exact ⟨μ, μ, inferInstance, inferInstance, κ, inferInstance, L, b,
    errataKernel_false_ne_true, hL_meas, hL_mem, hb_spec, congrArg Subtype.val hb_neg,
    hbench_neg2, hru_val, hcvar_le, hobj_val, by linarith, by linarith⟩

end ErratumHingeAndCVaRNegativeThreshold

section ErratumCVaRUnattainedMin

private def hingeSq (u : ℝ) : ℝ := (max (1 - u) 0) ^ 2

private lemma convexOn_hingeSq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) hingeSq := by
  refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [hingeSq, smul_eq_mul]
  have h1 : max (1 - (a * x + b * y)) 0 ≤ a * max (1 - x) 0 + b * max (1 - y) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
      linear_combination -hab
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hsq : (max (1 - (a * x + b * y)) 0) ^ 2 ≤
      (a * max (1 - x) 0 + b * max (1 - y) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) h1 2
  have hcvx := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (Set.mem_univ (max (1 - x) 0)) (Set.mem_univ (max (1 - y) 0)) ha hb hab
  simp only [smul_eq_mul] at hcvx
  exact hsq.trans hcvx

private lemma binaryFDiv_hingeSq_of_le (a : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (haq : (a : ℝ) ≤ (q : ℝ)) :
    binaryFDiv hingeSq a q = ENNReal.ofReal (((q : ℝ) - a) ^ 2 / (q : ℝ)) := by
  set P := bernoulliMeasure true false a
  set Q := bernoulliMeasure true false q
  have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hQ_pos : ∀ x : Bool, Q {x} ≠ 0 := fun x ↦ by
    cases x
    · rw [← ofReal_measureReal, bernoulliMeasure_real_false]
      exact (ENNReal.ofReal_pos.mpr h1q_pos).ne'
    · rw [← ofReal_measureReal, bernoulliMeasure_real_true]
      exact (ENNReal.ofReal_pos.mpr hq0).ne'
  have hac : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos
  have hcont : Continuous hingeSq := by
    unfold hingeSq
    fun_prop
  rw [binaryFDiv_def, fDiv_eq_lintegral_of_nonneg convexOn_hingeSq (by simp [hingeSq])
    (fun _ _ ↦ sq_nonneg _)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hac,
    lintegral_fintype, Fintype.sum_bool]
  have hrn_true : (P.rnDeriv Q true).toReal = (a : ℝ) / (q : ℝ) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos true) (measure_ne_top Q {true}),
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def,
      bernoulliMeasure_real_true, bernoulliMeasure_real_true]
  have hrn_false : (P.rnDeriv Q false).toReal = (1 - (a : ℝ)) / (1 - (q : ℝ)) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos false) (measure_ne_top Q {false}),
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def,
      bernoulliMeasure_real_false, bernoulliMeasure_real_false]
  have hf_false : hingeSq ((1 - (a : ℝ)) / (1 - (q : ℝ))) = 0 := by
    rw [hingeSq, max_eq_right]
    · norm_num
    · rw [sub_nonpos, le_div_iff₀ h1q_pos]
      linarith
  have hf_true : hingeSq ((a : ℝ) / (q : ℝ)) = (((q : ℝ) - a) / (q : ℝ)) ^ 2 := by
    rw [hingeSq, show (1 : ℝ) - (a : ℝ) / (q : ℝ) = ((q : ℝ) - a) / (q : ℝ) by
      field_simp [hq0.ne'], max_eq_left (div_nonneg (sub_nonneg.mpr haq) hq0.le)]
  have hQt : Q {true} = ENNReal.ofReal (q : ℝ) := by
    rw [← ofReal_measureReal, bernoulliMeasure_real_true]
  have hQf : Q {false} = ENNReal.ofReal (1 - (q : ℝ)) := by
    rw [← ofReal_measureReal, bernoulliMeasure_real_false]
  rw [hrn_false, hrn_true, hf_false, hf_true, hQf, hQt, ENNReal.ofReal_zero, zero_mul,
    add_zero, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp [hq0.ne']

private lemma binaryFDivSublevelInf_hingeSq_quarter {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryFDivSublevelInf hingeSq (1 / 4) q = max 0 ((q : ℝ) - √(q : ℝ) / 2) := by
  let m : ℝ := max 0 ((q : ℝ) - √(q : ℝ) / 2)
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm_le_q : m ≤ (q : ℝ) := max_le hq0.le (by linarith [Real.sqrt_nonneg (q : ℝ)])
  have hm1 : m ≤ 1 := hm_le_q.trans hq1.le
  let a₀ : unitInterval := ⟨m, hm0, hm1⟩
  have hB : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have ha₀_le : binaryFDiv hingeSq a₀ q ≤ 1 / 4 := by
    rw [binaryFDiv_hingeSq_of_le a₀ hq0 hq1 hm_le_q, hB]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_nn : 0 ≤ (q : ℝ) - m := sub_nonneg.mpr hm_le_q
    have hdiff_le : (q : ℝ) - m ≤ √(q : ℝ) / 2 := by
      have hm_ge : (q : ℝ) - √(q : ℝ) / 2 ≤ m := le_max_right _ _
      linarith
    have hsq : ((q : ℝ) - m) ^ 2 ≤ (√(q : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ hdiff_nn hdiff_le 2
    have hsqrt_sq : (√(q : ℝ) / 2) ^ 2 = (q : ℝ) / 4 := by
      rw [div_pow, Real.sq_sqrt hq0.le]
      norm_num
    rw [div_le_iff₀ hq0]
    linarith
  refine le_antisymm (binaryFDivSublevelInf_le_of_le hingeSq (1 / 4) ha₀_le) ?_
  rw [binaryFDivSublevelInf_def]
  refine le_csInf ⟨m, ⟨hm0, hm1⟩, ha₀_le⟩ fun a ⟨ha, hle⟩ ↦ ?_
  rcases le_total (q : ℝ) a with hqa | haq
  · exact hm_le_q.trans hqa
  · rw [binaryFDiv_hingeSq_of_le ⟨a, ha⟩ hq0 hq1 haq, hB,
      ENNReal.ofReal_le_ofReal_iff (by norm_num), div_le_iff₀ hq0] at hle
    have hsqrt_sq : √(q : ℝ) * √(q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq0.le
    have hsub : (q : ℝ) - a ≤ √(q : ℝ) / 2 := by
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    exact max_le ha.1 (by linarith)

private lemma binaryFDivSublevelInf_hingeSq_quarter_one :
    binaryFDivSublevelInf hingeSq (1 / 4) 1 = 1 := by
  refine le_antisymm (binaryFDivSublevelInf_mem_Icc hingeSq (1 / 4) 1).2 ?_
  rw [binaryFDivSublevelInf_def]
  refine le_csInf ⟨1, right_mem_Icc.mpr zero_le_one, by simp [binaryFDiv_self, hingeSq]⟩ ?_
  rintro a ⟨ha, hle⟩
  rw [binaryFDiv_one_right convexOn_hingeSq (by simp [hingeSq]) ⟨a, ha⟩] at hle
  by_cases ha1 : (⟨a, ha⟩ : unitInterval) = 1
  · exact (congrArg Subtype.val ha1).ge
  · simp only [ha1, ↓reduceIte] at hle
    exact absurd (top_le_iff.mp hle) (by norm_num)

/-- **Erratum 2b (, unattained minimum at `b 0 = 1, B < ⊤` under
strict-AC `fDiv`)**: `bare_jrnl.tex` line 623 leaves `0 * f(p/0)` unspecified; under the strict
absolute-continuity convention of `InformationTheory.fDiv`, on `Bool × Bool` with
`f(u) = (max (1 - u) 0) ^ 2` (finite recession `f'(∞) = 0`), `μ = Q = Bern(1 / 2)`,
`κ false = Bern(0)`, `κ true = Bern(1 / 2)`, `Lmax = 1`, `L ≡ 1`, and `α = 1 / 4`, we have
`B = 1 / 4 < ⊤`, `hingeBenchmarkProb μ Q L one_pos hL_mem le_rfl = 1`, `b_t > 1` for every
`t < 0` (so `[0, ∞)` is the exact set of thresholds where `b_t ∈ [0, 1]`), and the variational
objective `cvarSublevelObj` satisfies `2 / 3 < g t` for all `t ≥ 0` while approaching `2 / 3` as
`t ↓ 0`, attaining no minimum on `[0, 1]` or `[0, ∞)` (whereas under the Polyanskiy–Wu recession
convention `0 * f(p/0) = p * f'(∞)`, or whenever `f'(∞) = ∞`, attainment holds at `t = 0`). -/
theorem erratum_cor_cvar_lower_bt_unattained_min :
    ∃ (μ Q : Measure Bool) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure Q)
      (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (L : Bool × Bool → ℝ)
      (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) 1),
      κ false ≠ κ true ∧ Measurable L ∧
      (∀ t < 0, 1 < benchmarkTransformExpectation μ Q L (hingeTransform 1 t)) ∧
      fDiv (fun u : ℝ ↦ (max (1 - u) 0) ^ 2) (μ ⊗ₘ κ) (μ.prod Q) < ⊤ ∧
      (hingeBenchmarkProb μ Q L one_pos hL_mem le_rfl : ℝ) = 1 ∧
      (¬ ∃ tMin ∈ Set.Icc (0 : ℝ) 1,
        IsMinOn (cvarSublevelObj (fun u : ℝ ↦ (max (1 - u) 0) ^ 2)
          (fDiv (fun u : ℝ ↦ (max (1 - u) 0) ^ 2) (μ ⊗ₘ κ) (μ.prod Q)) 1 (1 / 4)
            (hingeBenchmarkProbFun μ Q L one_pos hL_mem))
          (Set.Icc (0 : ℝ) 1) tMin) ∧
      (¬ ∃ tMin ∈ Set.Ici (0 : ℝ),
        IsMinOn (cvarSublevelObj (fun u : ℝ ↦ (max (1 - u) 0) ^ 2)
          (fDiv (fun u : ℝ ↦ (max (1 - u) 0) ^ 2) (μ ⊗ₘ κ) (μ.prod Q)) 1 (1 / 4)
            (hingeBenchmarkProbFun μ Q L one_pos hL_mem))
          (Set.Ici (0 : ℝ)) tMin) := by
  have hhinge_def : (fun u : ℝ ↦ (max (1 - u) 0) ^ 2) = hingeSq := rfl
  simp only [hhinge_def]
  let μ := bernHalf
  let κ := errataKernel
  let L : Bool × Bool → ℝ := fun _ ↦ 1
  have hL_meas : Measurable L := measurable_const
  have hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    dsimp [L]; norm_num
  have hbench_eval : ∀ t : ℝ, hingeExcessExpectation (μ.prod μ) L t = max (1 - t) 0 := fun t ↦ by
    rw [hingeExcessExpectation_def]
    have hcongr : (fun p : Bool × Bool ↦ max (L p - t) 0) = fun _ ↦ max (1 - t) 0 := rfl
    rw [hcongr, integral_const, probReal_univ, one_smul]
  have hneg_gt_one : ∀ t < 0, 1 < benchmarkTransformExpectation μ μ L (hingeTransform 1 t) :=
    fun t ht ↦ by
      rw [benchmarkTransformExpectation_hingeTransform, hbench_eval t, div_one,
        max_eq_left (by linarith)]
      linarith
  let b : ℝ → unitInterval := hingeBenchmarkProbFun μ μ L one_pos hL_mem
  have hb_nonneg : ∀ t ≥ 0, (b t : ℝ) = max (1 - t) 0 := fun t ht ↦ by
    dsimp [b]
    rw [coe_hingeBenchmarkProbFun_of_nonneg μ μ L one_pos hL_mem ht, hbench_eval t, div_one]
  have hB_val : fDiv hingeSq (μ ⊗ₘ κ) (μ.prod μ) = 1 / 4 := by
    rw [fDiv_compProd_prod_const convexOn_hingeSq (by simp [hingeSq]) μ κ μ,
      lintegral_fintype, Fintype.sum_bool]
    dsimp [κ]
    rw [errataKernel, Kernel.boolKernel_false, Kernel.boolKernel_true,
      fDiv_self (by simp [hingeSq]) μ]
    have hbin0 : fDiv hingeSq (bernoulliMeasure true false 0) μ = 1 / 2 := by
      dsimp [μ]; unfold bernHalf
      have hq0 : 0 < (qHalf : ℝ) := by dsimp [qHalf]; norm_num
      have hq1 : (qHalf : ℝ) < 1 := by dsimp [qHalf]; norm_num
      rw [← binaryFDiv_def, binaryFDiv_hingeSq_of_le 0 hq0 hq1 hq0.le]
      norm_num [qHalf, ENNReal.ofReal_div_of_pos]
    rw [hbin0, bernHalf_false, zero_mul, zero_add]
    norm_num [← ENNReal.mul_inv]
  have hB_lt_top : fDiv hingeSq (μ ⊗ₘ κ) (μ.prod μ) < ⊤ := by
    rw [hB_val]
    exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)
  have hb0_eq : (hingeBenchmarkProb μ μ L one_pos hL_mem le_rfl : ℝ) = 1 := by
    rw [coe_hingeBenchmarkProb, hbench_eval 0]
    norm_num
  let g : ℝ → ℝ := cvarSublevelObj hingeSq (fDiv hingeSq (μ ⊗ₘ κ) (μ.prod μ)) 1 (1 / 4) b
  have hg_mid : ∀ t, 0 < t → t ≤ 3 / 4 → g t = 2 / 3 + (1 - √(1 - t)) ^ 2 / 3 := by
    intro t ht0 ht34
    have hbt_coe : (b t : ℝ) = 1 - t := by
      rw [hb_nonneg t ht0.le, max_eq_left (by linarith)]
    have hbt_pos : 0 < ((b t : unitInterval) : ℝ) := by rw [hbt_coe]; linarith
    have hbt_lt : ((b t : unitInterval) : ℝ) < 1 := by rw [hbt_coe]; linarith
    have hsqrt_ge : 1 / 2 ≤ √(1 - t) := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t), Real.sqrt_nonneg (1 - t)]
    have hsub_nn : 0 ≤ 1 - t - √(1 - t) / 2 := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t)]
    have hinf : binaryFDivSublevelInf hingeSq (1 / 4) (b t) = 1 - t - √(1 - t) / 2 := by
      rw [binaryFDivSublevelInf_hingeSq_quarter hbt_pos hbt_lt, hbt_coe, max_eq_right hsub_nn]
    dsimp [g]
    rw [cvarSublevelObj_apply, hB_val, hinf]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t)]
  have hg_gt : ∀ t ≥ 0, 2 / 3 < g t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hb1 : b 0 = 1 := by
        ext
        rw [hb_nonneg 0 le_rfl]
        norm_num
      dsimp [g]
      rw [cvarSublevelObj_apply, hB_val, hb1, binaryFDivSublevelInf_hingeSq_quarter_one]
      norm_num
    · rcases le_or_gt t (3 / 4) with ht34 | ht34
      · rw [hg_mid t ht_pos ht34]
        have hsqrt_lt : √(1 - t) < 1 := by
          nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t), Real.sqrt_nonneg (1 - t)]
        have hsq_pos : 0 < (1 - √(1 - t)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsqrt_lt)
        linarith
      · have hle : t ≤ g t := by
          dsimp [g]
          rw [cvarSublevelObj_apply]
          exact le_add_of_nonneg_right
            (mul_nonneg (by norm_num) (binaryFDivSublevelInf_mem_Icc _ _ _).1)
        linarith
  have hno_min_Ici : ¬ ∃ tMin ∈ Set.Ici (0 : ℝ), IsMinOn g (Set.Ici (0 : ℝ)) tMin := by
    rintro ⟨tMin, htMin_mem, htMin_min⟩
    have hgt := hg_gt tMin htMin_mem
    set Δ : ℝ := g tMin - 2 / 3
    have hΔ_pos : 0 < Δ := sub_pos.mpr hgt
    set δ : ℝ := min (1 / 2) (√Δ)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr hΔ_pos)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_sq : δ ^ 2 ≤ Δ := by
      calc δ ^ 2 ≤ (√Δ) ^ 2 := pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2
        _ = Δ := Real.sq_sqrt hΔ_pos.le
    set u : ℝ := 1 - δ
    have hu_ge : 1 / 2 ≤ u := by linarith
    have hu_lt : u < 1 := by linarith
    set t₁ : ℝ := 1 - u ^ 2
    have ht₁_pos : 0 < t₁ := by nlinarith
    have ht₁_34 : t₁ ≤ 3 / 4 := by nlinarith
    have hsqrt_t₁ : √(1 - t₁) = u := by
      rw [show (1 : ℝ) - t₁ = u ^ 2 by dsimp [t₁]; ring]
      exact Real.sqrt_sq (by linarith)
    have hgt₁ : g t₁ = 2 / 3 + δ ^ 2 / 3 := by
      rw [hg_mid t₁ ht₁_pos ht₁_34, hsqrt_t₁]
      dsimp [u]
      ring
    have hlt_min : g t₁ < g tMin := by
      dsimp [Δ] at hδ_sq
      linarith
    exact hlt_min.not_ge (htMin_min ht₁_pos.le)
  have hno_min_Icc : ¬ ∃ tMin ∈ Set.Icc (0 : ℝ) 1, IsMinOn g (Set.Icc (0 : ℝ) 1) tMin := by
    rintro ⟨tMin, htMin_mem, htMin_min⟩
    refine hno_min_Ici ⟨tMin, htMin_mem.1, fun t ht ↦ ?_⟩
    rcases le_total t 1 with ht1 | ht1
    · exact htMin_min ⟨ht, ht1⟩
    · have hb1 : b 1 = 0 := by
        ext
        rw [hb_nonneg 1 zero_le_one]
        norm_num
      have hinf0_le : binaryFDivSublevelInf hingeSq (fDiv hingeSq (μ ⊗ₘ κ) (μ.prod μ)) 0 ≤
          (0 : ℝ) :=
        binaryFDivSublevelInf_le_self (by simp [hingeSq]) _ 0
      have hinf0 : binaryFDivSublevelInf hingeSq (fDiv hingeSq (μ ⊗ₘ κ) (μ.prod μ)) 0 = 0 :=
        le_antisymm hinf0_le (binaryFDivSublevelInf_mem_Icc _ _ 0).1
      have hg1 : g 1 = 1 := by
        dsimp [g]
        rw [cvarSublevelObj_apply, hb1, hinf0]
        norm_num
      have hgt_ge : t ≤ g t := by
        dsimp [g]
        rw [cvarSublevelObj_apply]
        exact le_add_of_nonneg_right
          (mul_nonneg (by norm_num) (binaryFDivSublevelInf_mem_Icc _ _ _).1)
      exact (htMin_min (right_mem_Icc.mpr zero_le_one)).trans (hg1.trans_le (ht1.trans hgt_ge))
  exact ⟨μ, μ, inferInstance, inferInstance, κ, inferInstance, L, hL_mem,
    errataKernel_false_ne_true, hL_meas, hneg_gt_one, hB_lt_top, hb0_eq, hno_min_Icc,
    hno_min_Ici⟩

end ErratumCVaRUnattainedMin

section ErratumProofStepNotes

/-- **Erratum 3a (, pointwise substitution at `t < 0` fails)**:
for `μ = Bern(1 / 2)`, constant kernel `κ _ = μ`, `L ≡ 0`, `Lmax = 1`, `α = 1 / 2`, and `t = -1`,
`rvExpectedShortfall (μ ⊗ₘ κ) (1 / 2) L = 0` whereas the KL-mixture variational objective at
`t = -1` equals `1`. -/
theorem erratum_cor_cvar_lower_kl_mixture_neg_t :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (L : Bool × Bool → ℝ),
      Measurable L ∧ (∀ p, L p ∈ Set.Icc (0 : ℝ) 1) ∧
      (channelMutualInfo μ κ).toReal = 0 ∧
      rvExpectedShortfall (μ ⊗ₘ κ) (1 / 2) L = 0 ∧
      cvarKlMixtureObj 1 (1 / 2) (channelMutualInfo μ κ).toReal
        (fun t ↦ hingeExcessExpectation (μ.prod (κ ∘ₘ μ)) L t / 1) (-1) = 1 := by
  let μ := bernHalf
  let κ : Kernel Bool Bool := Kernel.const Bool μ
  have hκ_markov : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  let L : Bool × Bool → ℝ := fun _ ↦ 0
  have hI : (channelMutualInfo μ κ).toReal = 0 := by
    simp [κ, channelMutualInfo_const]
  have hcvar : rvExpectedShortfall (μ ⊗ₘ κ) (1 / 2) L = 0 :=
    rvExpectedShortfall_zero (by norm_num)
  have hobj : cvarKlMixtureObj 1 (1 / 2) (channelMutualInfo μ κ).toReal
      (fun t ↦ hingeExcessExpectation (μ.prod (κ ∘ₘ μ)) L t / 1) (-1) = 1 := by
    have hhinge : hingeExcessExpectation (μ.prod (κ ∘ₘ μ)) L (-1) = 1 := by
      rw [hingeExcessExpectation_def]
      have hcongr : (fun p : Bool × Bool ↦ max (L p - (-1)) 0) = fun _ ↦ (1 : ℝ) := by
        ext p; norm_num [L]
      rw [hcongr, integral_const, probReal_univ, one_smul]
    rw [cvarKlMixtureObj_apply, hI, hhinge]
    norm_num
  exact ⟨μ, inferInstance, κ, hκ_markov, L, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    hI, hcvar, hobj⟩

/-- **Erratum 3b (, boundary discontinuity at `b = 0`)**:
for `f(u) = (u - 1) ^ 2` and `b = 0 : unitInterval`, `binaryFDiv f 0 0 = 0` whereas
`binaryFDiv f a 0 = ⊤` for every `a : unitInterval` with `0 < (a : ℝ)`, so
`a ↦ binaryFDiv f a 0` is not continuous at `0`. -/
theorem erratum_thm_bern_ball_endpoint_discontinuous :
    binaryFDiv (fun u ↦ (u - 1) ^ 2) 0 0 = 0 ∧
      (∀ a : unitInterval, 0 < (a : ℝ) → binaryFDiv (fun u ↦ (u - 1) ^ 2) a 0 = ⊤) ∧
      ¬ ContinuousOn (fun a : unitInterval ↦ binaryFDiv (fun u ↦ (u - 1) ^ 2) a 0) Set.univ := by
  have h0 : binaryFDiv (fun u ↦ (u - 1) ^ 2) 0 0 = 0 := binaryFDiv_self (by simp) 0
  have hpos : ∀ a : unitInterval, 0 < (a : ℝ) → binaryFDiv (fun u ↦ (u - 1) ^ 2) a 0 = ⊤ := by
    intro a ha
    have hne : a ≠ 0 := Subtype.coe_ne_coe.mp ha.ne'
    rw [binaryFDiv_zero_right (by simp) a]
    simp [hne]
  have hncont : ¬ ContinuousOn
      (fun a : unitInterval ↦ binaryFDiv (fun u ↦ (u - 1) ^ 2) a 0) Set.univ := by
    intro hcont
    have hcat : ContinuousAt (fun a : unitInterval ↦ binaryFDiv (fun u ↦ (u - 1) ^ 2) a 0) 0 :=
      (continuousOn_univ.mp hcont).continuousAt
    rw [ContinuousAt, h0] at hcat
    have hev : ∀ᶠ a : unitInterval in 𝓝 0,
        binaryFDiv (fun u ↦ (u - 1) ^ 2) a 0 < 1 :=
      hcat (Iio_mem_nhds zero_lt_one)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    set x : ℝ := min (1 / 2) (δ / 2)
    have hx_pos : 0 < x := lt_min (by norm_num) (half_pos hδ_pos)
    have hx_le : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let a : unitInterval := ⟨x, hx_pos.le, hx_le⟩
    have hdist : dist a 0 < δ := by
      change dist x 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hlt := hδ hdist
    rw [hpos a hx_pos] at hlt
    exact not_lt_of_ge le_top hlt
  exact ⟨h0, hpos, hncont⟩

end ErratumProofStepNotes

end Papers.arxiv_2601_12027
