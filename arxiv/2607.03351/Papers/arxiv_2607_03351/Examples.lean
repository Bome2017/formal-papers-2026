module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2607_03351.Basic
public import Papers.arxiv_2607_03351.CovariateRep
public import Papers.arxiv_2607_03351.RieszAdaptedRep

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Examples of AutoDML Functionals and Permissible Representations

Formalizes Examples 1–4 from Section 2 and Example 5 from Appendix A.1 of
*Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`), using only standard
Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_03351

section MarginalW

variable {𝒰 𝒲 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]

/-- Marginal distribution $P_W$ of the covariate component $W$ induced by
`P : Measure ((𝒰 × 𝒲) × ℝ)`. -/
def marginalW (P : Measure ((𝒰 × 𝒲) × ℝ)) : Measure 𝒲 := (marginalX P).map Prod.snd

theorem marginalW_def (P : Measure ((𝒰 × 𝒲) × ℝ)) :
    marginalW P = (marginalX P).map Prod.snd := by rfl

theorem marginalW_eq_map (P : Measure ((𝒰 × 𝒲) × ℝ)) :
    marginalW P = P.map (fun p : (𝒰 × 𝒲) × ℝ ↦ p.1.2) := by
  rw [marginalW_def, marginalX_def, Measure.map_map measurable_snd measurable_fst]; rfl

instance instIsFiniteMeasureMarginalW (P : Measure ((𝒰 × 𝒲) × ℝ)) [IsFiniteMeasure P] :
    IsFiniteMeasure (marginalW P) := by rw [marginalW_def, marginalX_def]; infer_instance

instance instIsProbabilityMeasureMarginalW (P : Measure ((𝒰 × 𝒲) × ℝ))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (marginalW P) := by
  rw [marginalW_def, marginalX_def]; infer_instance

end MarginalW

section BinaryTreatmentBridge

variable {𝒲 : Type*} [MeasurableSpace 𝒲]

/-- Propensity score $\pi_P(w) = \mathbb{P}_P(U = 1 \mid W = w)$ defined via
`ProbabilityTheory.condDistrib` (and `0` outside finite measures). -/
def propensityFn (P : Measure ((ℝ × 𝒲) × ℝ)) (w : 𝒲) : ℝ := by
  classical
  exact if _ : IsFiniteMeasure P then
    (condDistrib (fun p : (ℝ × 𝒲) × ℝ ↦ p.1.1) (fun p ↦ p.1.2) P w).real {1} else 0

theorem propensityFn_def (P : Measure ((ℝ × 𝒲) × ℝ)) (w : 𝒲) :
    propensityFn P w = by classical exact if _ : IsFiniteMeasure P then (condDistrib
      (fun p : (ℝ × 𝒲) × ℝ ↦ p.1.1) (fun p ↦ p.1.2) P w).real {1} else 0 := by rfl

theorem propensityFn_apply (P : Measure ((ℝ × 𝒲) × ℝ)) [IsFiniteMeasure P] (w : 𝒲) :
    propensityFn P w =
      (condDistrib (fun p : (ℝ × 𝒲) × ℝ ↦ p.1.1) (fun p ↦ p.1.2) P w).real {1} := by
  classical rw [propensityFn_def]; split_ifs; rfl

@[fun_prop]
theorem measurable_propensityFn (P : Measure ((ℝ × 𝒲) × ℝ)) : Measurable (propensityFn P) := by
  classical
  by_cases hfin : IsFiniteMeasure P
  · rw [show propensityFn P = fun w ↦ (condDistrib (fun p : (ℝ × 𝒲) × ℝ ↦ p.1.1)
        (fun p ↦ p.1.2) P w).real {1} from funext (propensityFn_apply P)]
    exact (Kernel.measurable_coe _ (measurableSet_singleton (1 : ℝ))).ennreal_toReal
  · rw [show propensityFn P = fun _ ↦ 0 from funext fun w ↦ by
      rw [propensityFn_def, dite_eq_right_iff.mpr fun h ↦ absurd h hfin]]
    exact measurable_const

theorem propensityFn_nonneg (P : Measure ((ℝ × 𝒲) × ℝ)) (w : 𝒲) : 0 ≤ propensityFn P w := by
  classical rw [propensityFn_def]; split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]

theorem propensityFn_le_one (P : Measure ((ℝ × 𝒲) × ℝ)) (w : 𝒲) : propensityFn P w ≤ 1 := by
  classical rw [propensityFn_def]; split_ifs
  exacts [ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one), zero_le_one]

private def binaryTreatmentMeasure : Measure ℝ := Measure.dirac 0 + Measure.dirac 1

private instance : IsFiniteMeasure binaryTreatmentMeasure := by
  rw [binaryTreatmentMeasure]; infer_instance

private lemma ae_binaryTreatmentMeasure : ∀ᵐ u ∂binaryTreatmentMeasure, u = 0 ∨ u = 1 := by
  rw [ae_iff, binaryTreatmentMeasure, add_apply]; simp

private def binaryCondDensity (P : Measure ((ℝ × 𝒲) × ℝ)) (u : ℝ) (w : 𝒲) : ℝ :=
  if u = 1 then propensityFn P w else if u = 0 then 1 - propensityFn P w else 0

private lemma binary_hasCondDensity (P : Measure ((ℝ × 𝒲) × ℝ)) [IsProbabilityMeasure P]
    (hbin : ∀ᵐ x ∂(marginalX P), x.1 = 0 ∨ x.1 = 1) :
    HasCondDensity P binaryTreatmentMeasure (binaryCondDensity P) := by
  classical
  have hm : Measurable (Function.uncurry (binaryCondDensity P)) :=
    Measurable.ite (measurable_fst (measurableSet_singleton 1))
      ((measurable_propensityFn P).comp measurable_snd)
      (Measurable.ite (measurable_fst (measurableSet_singleton 0))
        (measurable_const.sub ((measurable_propensityFn P).comp measurable_snd)) measurable_const)
  have hnn : ∀ u w, 0 ≤ binaryCondDensity P u w := fun u w ↦ by
    dsimp only [binaryCondDensity]; split_ifs
    exacts [propensityFn_nonneg P w, sub_nonneg.mpr (propensityFn_le_one P w), le_rfl]
  have h1 : ∀ w, ∫⁻ u, ENNReal.ofReal (binaryCondDensity P u w) ∂binaryTreatmentMeasure = 1 :=
    fun w ↦ by
      rw [binaryTreatmentMeasure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
      simp only [binaryCondDensity, zero_ne_one, ↓reduceIte]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (propensityFn_le_one P w))
        (propensityFn_nonneg P w), sub_add_cancel, ENNReal.ofReal_one]
  refine hasCondDensity_iff.mpr ⟨hm, hnn, h1, fun {s} hs ↦ ?_⟩
  let cd := condDistrib (fun p : (ℝ × 𝒲) × ℝ ↦ p.1.1) (fun p ↦ p.1.2) P
  have hUm : Measurable (fun p : (ℝ × 𝒲) × ℝ ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hWm : Measurable (fun p : (ℝ × 𝒲) × ℝ ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hdis : (marginalW P) ⊗ₘ cd = P.map (fun p ↦ (p.1.2, p.1.1)) := by
    rw [marginalW_eq_map]; exact compProd_map_condDistrib hWm.aemeasurable hUm.aemeasurable
  have hswap : marginalX P = (P.map (fun p ↦ (p.1.2, p.1.1))).map Prod.swap := by
    rw [marginalX_def, Measure.map_map measurable_swap (hWm.prodMk hUm)]; rfl
  have hsupp := Measure.ae_ae_of_ae_compProd
    (hdis ▸ ae_of_ae_map measurable_swap.aemeasurable (hswap ▸ hbin))
  conv_lhs => rw [hswap, Measure.map_apply measurable_swap hs, ← hdis,
    Measure.compProd_apply (measurable_swap hs)]
  rw [← marginalW_def]; refine lintegral_congr_ae (hsupp.mono fun w hw ↦ ?_)
  have hw01 : cd w ({0, 1} : Set ℝ)ᶜ = 0 := ae_iff.mp hw
  let t : Set ℝ := {u | (u, w) ∈ s}
  have ht : MeasurableSet t := hs.preimage (measurable_id.prodMk measurable_const)
  have hm01 : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have h1v : cd w {1} = ENNReal.ofReal (propensityFn P w) := by
    rw [propensityFn_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h0v : cd w {0} = ENNReal.ofReal (1 - propensityFn P w) := by
    have heq : ({1}ᶜ ∩ {0, 1} : Set ℝ) = {0} := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff]
      exact ⟨fun ⟨h1, h01⟩ ↦ h01.resolve_right h1, fun h0 ↦ ⟨by simp [h0], Or.inl h0⟩⟩
    rw [show cd w {0} = cd w {1}ᶜ from by
        rw [← measure_inter_add_sdiff {1}ᶜ hm01, heq,
          measure_mono_null (Set.sdiff_subset_compl _ _) hw01, add_zero],
      measure_compl (measurableSet_singleton 1) (measure_ne_top _ _), measure_univ, h1v,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (propensityFn_nonneg P w)]
  have hsplit : cd w t = cd w (t ∩ {0}) + cd w (t ∩ {1}) := by
    rw [← measure_inter_add_sdiff t hm01, measure_mono_null (Set.sdiff_subset_compl _ _) hw01,
      add_zero, show t ∩ {0, 1} = (t ∩ {0}) ∪ (t ∩ {1}) from by ext u; simp; tauto,
      measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (Set.disjoint_singleton.mpr zero_ne_one)) (ht.inter (measurableSet_singleton 1))]
  dsimp only; rw [show Prod.mk w ⁻¹' (Prod.swap ⁻¹' s) = t from rfl, hsplit, binaryTreatmentMeasure,
    lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  by_cases h0 : (0, w) ∈ s <;> by_cases h1 : (1, w) ∈ s <;>
    simp [t, h0, h1, h0v, h1v, binaryCondDensity]

private def binaryWeight (c1 c0 u : ℝ) : ℝ := if u = 1 then c1 else if u = 0 then c0 else 0

private lemma measurable_binaryWeight (c1 c0 : ℝ) : Measurable (binaryWeight c1 c0) :=
  Measurable.ite (measurableSet_singleton 1) measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

omit [MeasurableSpace 𝒲] in
private lemma integralKernelOp_binaryWeight (c1 c0 : ℝ) (ν : ℝ × 𝒲 → ℝ) (x : ℝ × 𝒲) :
    integralKernelOp binaryTreatmentMeasure (binaryWeight c1 c0) ν x =
      c1 * ν (1, x.2) + c0 * ν (0, x.2) := by
  rw [integralKernelOp_apply, binaryTreatmentMeasure, integral_add_measure
    (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  simp [binaryWeight]; ring

private lemma binary_inv_bound {c a ε : ℝ} (hc : |c| ≤ 1) (hε : 0 < ε) (ha : ε ≤ a) :
    (a = 0 → c = 0) ∧ |c / a| ≤ ε⁻¹ :=
  (abs_div_le_iff_abs_le_mul (by linarith) (inv_pos.mpr hε).le).mpr
    (by nlinarith [mul_inv_cancel₀ hε.ne'])

private lemma binaryWeight_hbdd {P : Measure ((ℝ × 𝒲) × ℝ)}
    {c1 c0 κ : ℝ} (h0 : ∀ᵐ w ∂(marginalW P), (1 - propensityFn P w = 0 → c0 = 0) ∧
      |c0 / (1 - propensityFn P w)| ≤ κ)
    (h1 : ∀ᵐ w ∂(marginalW P), (propensityFn P w = 0 → c1 = 0) ∧ |c1 / propensityFn P w| ≤ κ) :
    (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod binaryTreatmentMeasure),
      binaryCondDensity P q.2 q.1 = 0 → binaryWeight c1 c0 q.2 = 0) ∧
    (∀ᵐ q ∂(((marginalX P).map Prod.snd).prod binaryTreatmentMeasure),
      |binaryWeight c1 c0 q.2 / binaryCondDensity P q.2 q.1| ≤ κ) := by
  have hp := (Measure.quasiMeasurePreserving_fst.ae h0).and
    ((Measure.quasiMeasurePreserving_fst.ae h1).and
      (Measure.quasiMeasurePreserving_snd.ae ae_binaryTreatmentMeasure))
  rw [← marginalW_def]
  refine ⟨hp.mono fun q ⟨hq0, hq1, hq2⟩ hf0 ↦ ?_, hp.mono fun q ⟨hq0, hq1, hq2⟩ ↦ ?_⟩ <;>
    rcases hq2 with h | h <;> simp only [binaryCondDensity, binaryWeight, h, zero_ne_one,
      ↓reduceIte] at *
  exacts [hq0.1 hf0, hq1.1 hf0, hq0.2, hq1.2]

private lemma binaryWeight_isAutoDMLOperator {M : (ℝ × 𝒲 → ℝ) → (ℝ × 𝒲 → ℝ)} {c1 c0 : ℝ}
    (heq : (M : (ℝ × 𝒲 → ℝ) → (ℝ × 𝒲 → ℝ)) =
      integralKernelOp binaryTreatmentMeasure (binaryWeight c1 c0))
    {calP : Set (Measure ((ℝ × 𝒲) × ℝ))} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hbin : ∀ P ∈ calP, ∀ᵐ x ∂(marginalX P), x.1 = 0 ∨ x.1 = 1)
    (hb : ∀ P ∈ calP, ∃ κ > (0 : ℝ),
      (∀ᵐ w ∂(marginalW P), (1 - propensityFn P w = 0 → c0 = 0) ∧
        |c0 / (1 - propensityFn P w)| ≤ κ) ∧
      (∀ᵐ w ∂(marginalW P), (propensityFn P w = 0 → c1 = 0) ∧ |c1 / propensityFn P w| ≤ κ)) :
    IsAutoDMLOperator calP M := by
  rw [heq]; refine lem_int_treat_func_operator (measurable_binaryWeight c1 c0) binaryCondDensity
    hprob (fun P hP ↦ have := hprob P hP; binary_hasCondDensity P (hbin P hP)) fun P hP ↦ ?_
  have := hprob P hP; obtain ⟨κ, hκ, h0, h1⟩ := hb P hP; exact ⟨κ, hκ, binaryWeight_hbdd h0 h1⟩

private lemma binaryWeight_rieszRep {M : (ℝ × 𝒲 → ℝ) → (ℝ × 𝒲 → ℝ)} {c1 c0 : ℝ}
    (heq : (M : (ℝ × 𝒲 → ℝ) → (ℝ × 𝒲 → ℝ)) =
      integralKernelOp binaryTreatmentMeasure (binaryWeight c1 c0))
    {calP : Set (Measure ((ℝ × 𝒲) × ℝ))} [IsAutoDMLOperator calP M]
    {P : Measure ((ℝ × 𝒲) × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) (hbin : ∀ᵐ x ∂(marginalX P), x.1 = 0 ∨ x.1 = 1)
    {κ : ℝ} (hκ : 0 < κ) (h0 : ∀ᵐ w ∂(marginalW P), (1 - propensityFn P w = 0 → c0 = 0) ∧
      |c0 / (1 - propensityFn P w)| ≤ κ)
    (h1 : ∀ᵐ w ∂(marginalW P), (propensityFn P w = 0 → c1 = 0) ∧ |c1 / propensityFn P w| ≤ κ) :
    rieszRep M hP hprob =ᵐ[marginalX P]
      fun x : ℝ × 𝒲 ↦ binaryWeight c1 c0 x.1 / binaryCondDensity P x.1 x.2 := by
  let _ : IsAutoDMLOperator calP (integralKernelOp binaryTreatmentMeasure (binaryWeight c1 c0)) :=
    by rwa [← heq]
  exact (rieszRep_ae_eq_of_spec _ hP ⟨hprob, hY⟩ (measurable_rieszRep M hP hprob)
    (memLp_rieszRep M hP hprob) fun ν hνm hν ↦ by rw [← heq, rieszRep_spec M hP hprob hνm hν])
    |>.trans (lem_int_treat_func_rieszRep (measurable_binaryWeight c1 c0) binaryCondDensity hP hY
      (binary_hasCondDensity P hbin) hκ (binaryWeight_hbdd h0 h1))

end BinaryTreatmentBridge

variable {𝒲 : Type*}

/-- Average Treatment Effect (ATE) operator:
$m((u, w), \nu) = \nu(1, w) - \nu(0, w)$. -/
def ateOp (ν : ℝ × 𝒲 → ℝ) (x : ℝ × 𝒲) : ℝ := ν (1, x.2) - ν (0, x.2)

theorem ateOp_def (ν : ℝ × 𝒲 → ℝ) : ateOp ν = fun x : ℝ × 𝒲 ↦ ν (1, x.2) - ν (0, x.2) := by rfl
@[simp, grind =] theorem ateOp_apply (ν : ℝ × 𝒲 → ℝ) (x : ℝ × 𝒲) :
    ateOp ν x = ν (1, x.2) - ν (0, x.2) := by rfl
private lemma ateOp_eq_integralKernelOp :
    (ateOp : (ℝ × 𝒲 → ℝ) → (ℝ × 𝒲 → ℝ)) =
      integralKernelOp binaryTreatmentMeasure (binaryWeight 1 (-1)) := by
  ext ν x; rw [ateOp_apply, integralKernelOp_binaryWeight]; ring
@[fun_prop] theorem measurable_ateOp [MeasurableSpace 𝒲] {ν : ℝ × 𝒲 → ℝ} (hν : Measurable ν) :
    Measurable (ateOp ν) :=
  (hν.comp (measurable_const.prodMk measurable_snd)).sub
    (hν.comp (measurable_const.prodMk measurable_snd))

/-- Canonical ATE Riesz representer formula:
$\alpha_P(u, w) = \frac{u}{\pi_P(w)} - \frac{1 - u}{1 - \pi_P(w)}$. -/
def ateRieszCandidate [MeasurableSpace 𝒲] (P : Measure ((ℝ × 𝒲) × ℝ)) (x : ℝ × 𝒲) : ℝ :=
  x.1 / propensityFn P x.2 - (1 - x.1) / (1 - propensityFn P x.2)
theorem ateRieszCandidate_def [MeasurableSpace 𝒲] (P : Measure ((ℝ × 𝒲) × ℝ)) :
    ateRieszCandidate P = fun x : ℝ × 𝒲 ↦
      x.1 / propensityFn P x.2 - (1 - x.1) / (1 - propensityFn P x.2) := by rfl
@[simp, grind =] theorem ateRieszCandidate_apply [MeasurableSpace 𝒲]
    (P : Measure ((ℝ × 𝒲) × ℝ)) (x : ℝ × 𝒲) :
    ateRieszCandidate P x = x.1 / propensityFn P x.2 - (1 - x.1) / (1 - propensityFn P x.2) := by
  rfl
@[fun_prop] theorem measurable_ateRieszCandidate [MeasurableSpace 𝒲]
    (P : Measure ((ℝ × 𝒲) × ℝ)) : Measurable (ateRieszCandidate P) := by
  rw [ateRieszCandidate_def]
  exact (measurable_fst.div ((measurable_propensityFn P).comp measurable_snd)).sub
    ((measurable_const.sub measurable_fst).div
      (measurable_const.sub ((measurable_propensityFn P).comp measurable_snd)))

/-- **Example 1, part 1**: under binary treatment and overlap, `ateOp` is an
AutoDML operator. -/
theorem ate_isAutoDMLOperator [MeasurableSpace 𝒲] (calP : Set (Measure ((ℝ × 𝒲) × ℝ)))
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hbin : ∀ P ∈ calP, ∀ᵐ x ∂(marginalX P), x.1 = 0 ∨ x.1 = 1)
    (hover : ∀ P ∈ calP, ∃ ε > (0 : ℝ),
      ∀ᵐ w ∂(marginalW P), ε ≤ propensityFn P w ∧ propensityFn P w ≤ 1 - ε) :
    IsAutoDMLOperator calP (ateOp (𝒲 := 𝒲)) :=
  binaryWeight_isAutoDMLOperator ateOp_eq_integralKernelOp hprob hbin fun P hP ↦
    let ⟨ε, hε, hov⟩ := hover P hP
    ⟨ε⁻¹, inv_pos.mpr hε,
      hov.mono fun _ hw ↦ binary_inv_bound (by norm_num) hε (by linarith [hw.2]),
      hov.mono fun _ hw ↦ binary_inv_bound (by norm_num) hε hw.1⟩

/-- **Example 1, part 2**: under binary treatment and overlap, the Riesz
representer of `ateOp` equals `ateRieszCandidate P` $P_X$-a.e. -/
theorem ate_rieszRep [MeasurableSpace 𝒲] {calP : Set (Measure ((ℝ × 𝒲) × ℝ))}
    {P : Measure ((ℝ × 𝒲) × ℝ)} (hP : P ∈ calP) [IsAutoDMLOperator calP (ateOp (𝒲 := 𝒲))]
    [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) (hbin : ∀ᵐ x ∂(marginalX P), x.1 = 0 ∨ x.1 = 1)
    (hover : ∃ ε > (0 : ℝ),
      ∀ᵐ w ∂(marginalW P), ε ≤ propensityFn P w ∧ propensityFn P w ≤ 1 - ε) :
    rieszRep (ateOp (𝒲 := 𝒲)) hP hprob =ᵐ[marginalX P] ateRieszCandidate P := by
  obtain ⟨ε, hε, hov⟩ := hover
  filter_upwards [binaryWeight_rieszRep ateOp_eq_integralKernelOp hP hY hbin (inv_pos.mpr hε)
    (hov.mono fun _ hw ↦ binary_inv_bound (by norm_num) hε (by linarith [hw.2]))
    (hov.mono fun _ hw ↦ binary_inv_bound (by norm_num) hε hw.1), hbin] with x hx hb
  rw [hx]; rcases hb with hb0 | hb0 <;>
    simp [hb0, binaryWeight, binaryCondDensity, ateRieszCandidate]; ring

/-- **Example 1, part 3**: any covariate map of the form
$(u, w) \mapsto (u, \tilde h(w))$ is permissible for `ateOp`. -/
theorem ate_permissible {𝒲' : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒲']
    {htilde : 𝒲 → 𝒲'} (hhtilde : Measurable htilde) :
    IsPermissibleRep (ateOp (𝒲 := 𝒲)) (fun x : ℝ × 𝒲 ↦ (x.1, htilde x.2))
      (ateOp (𝒲 := 𝒲')) :=
  isPermissibleRep_iff.mpr ⟨measurable_fst.prodMk (hhtilde.comp measurable_snd),
    fun _ hη ↦ measurable_ateOp hη, fun _ _ _ ↦ rfl⟩

/-- Average Shift Effect (ASE) operator:
$m((u, w), \nu) = \nu(u + \delta, w) - \nu(u, w)$. -/
def aseOp (δ : ℝ) (ν : ℝ × 𝒲 → ℝ) (x : ℝ × 𝒲) : ℝ := ν (x.1 + δ, x.2) - ν (x.1, x.2)

theorem aseOp_def (δ : ℝ) (ν : ℝ × 𝒲 → ℝ) :
    aseOp δ ν = fun x : ℝ × 𝒲 ↦ ν (x.1 + δ, x.2) - ν (x.1, x.2) := by rfl
@[simp, grind =] theorem aseOp_apply (δ : ℝ) (ν : ℝ × 𝒲 → ℝ) (x : ℝ × 𝒲) :
    aseOp δ ν x = ν (x.1 + δ, x.2) - ν (x.1, x.2) := by rfl
@[fun_prop] theorem measurable_aseOp [MeasurableSpace 𝒲] (δ : ℝ) {ν : ℝ × 𝒲 → ℝ}
    (hν : Measurable ν) : Measurable (aseOp δ ν) :=
  (hν.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub hν

private lemma ase_shift_lintegral_bound [MeasurableSpace 𝒲] {P : Measure ((ℝ × 𝒲) × ℝ)}
    [IsProbabilityMeasure P] {fP : ℝ → 𝒲 → ℝ} (hfP : HasCondDensity P volume fP)
    {δ κ : ℝ} (hκ : 0 < κ) (hshift : ∀ᵐ q ∂((marginalW P).prod volume),
      |fP (q.2 - δ) q.1 - fP q.2 q.1| ≤ κ * fP q.2 q.1)
    {ν : ℝ × 𝒲 → ℝ} (hνm : Measurable ν) :
    ∫⁻ x, ENNReal.ofReal (ν (x.1 + δ, x.2) ^ 2) ∂(marginalX P) ≤
      ENNReal.ofReal (1 + κ) * ∫⁻ x, ENNReal.ofReal (ν x ^ 2) ∂(marginalX P) := by
  have hsh_ae : ∀ᵐ w ∂(marginalW P), ∀ᵐ u ∂volume, fP (u - δ) w ≤ (1 + κ) * fP u w :=
    Measure.ae_ae_of_ae_prod (hshift.mono fun (q : 𝒲 × ℝ) hq ↦
      show fP (q.2 - δ) q.1 ≤ (1 + κ) * fP q.2 q.1 from by have := (abs_le.mp hq).2; linarith)
  have hm_sq : Measurable (fun x : ℝ × 𝒲 ↦ ENNReal.ofReal (ν x ^ 2)) :=
    (hνm.pow_const 2).ennreal_ofReal
  have hm_sh : Measurable (fun x : ℝ × 𝒲 ↦ ENNReal.ofReal (ν (x.1 + δ, x.2) ^ 2)) :=
    hm_sq.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  have hm_in : Measurable (fun w : 𝒲 ↦
      ∫⁻ u, ENNReal.ofReal (ν (u, w) ^ 2) * ENNReal.ofReal (fP u w) ∂volume) :=
    Measurable.lintegral_prod_right' ((hm_sq.comp measurable_swap).mul
      (hfP.measurable_uncurry.ennreal_ofReal.comp measurable_swap))
  rw [hfP.lintegral_eq hm_sh, hfP.lintegral_eq hm_sq, ← marginalW_def,
    ← lintegral_const_mul _ hm_in]
  refine lintegral_mono_ae (hsh_ae.mono fun w hw ↦ ?_)
  have htr : ∫⁻ u, ENNReal.ofReal (ν (u + δ, w) ^ 2) * ENNReal.ofReal (fP u w) ∂volume =
      ∫⁻ u, ENNReal.ofReal (ν (u, w) ^ 2) * ENNReal.ofReal (fP (u - δ) w) ∂volume := by
    simpa only [add_sub_cancel_right] using lintegral_add_right_eq_self (μ := volume)
      (fun u ↦ ENNReal.ofReal (ν (u, w) ^ 2) * ENNReal.ofReal (fP (u - δ) w)) δ
  have hm_rhs : Measurable (fun u : ℝ ↦
      ENNReal.ofReal (ν (u, w) ^ 2) * ENNReal.ofReal (fP u w)) :=
    ((hνm.comp measurable_prodMk_right).pow_const 2).ennreal_ofReal.mul
      (hfP.measurable_uncurry.comp measurable_prodMk_right).ennreal_ofReal
  rw [htr, ← lintegral_const_mul _ hm_rhs]
  exact lintegral_mono_ae (hw.mono fun u hu ↦ by
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [← ENNReal.ofReal_mul (by linarith)]; exact ENNReal.ofReal_le_ofReal hu)

/-- **Example 2, part 1**: under a conditional Lebesgue density with bounded
shift ratio, `aseOp δ` is an AutoDML operator. -/
theorem ase_isAutoDMLOperator [MeasurableSpace 𝒲] (δ : ℝ)
    (calP : Set (Measure ((ℝ × 𝒲) × ℝ))) (fP : Measure ((ℝ × 𝒲) × ℝ) → ℝ → 𝒲 → ℝ)
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hfP : ∀ P ∈ calP, HasCondDensity P volume (fP P))
    (hshift : ∀ P ∈ calP, ∃ κ_P > (0 : ℝ),
      (∀ᵐ q ∂((marginalW P).prod volume), fP P q.2 q.1 = 0 → fP P (q.2 - δ) q.1 = 0) ∧
      (∀ᵐ q ∂((marginalW P).prod volume),
        |fP P (q.2 - δ) q.1 - fP P q.2 q.1| ≤ κ_P * fP P q.2 q.1)) :
    IsAutoDMLOperator calP (aseOp (𝒲 := 𝒲) δ) := by
  refine IsAutoDMLOperator.of_lintegral_bound (fun _ hν ↦ measurable_aseOp δ hν)
    (fun _ _ _ _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp; ring) fun P hP ↦ ?_
  have := hprob P hP; obtain ⟨κ, hκ, _, hbdd⟩ := hshift P hP
  refine ⟨4 + 2 * κ, by linarith, fun ν hνm _ ↦ ?_⟩
  have h1 := ase_shift_lintegral_bound (hfP P hP) hκ hbdd hνm
  have hm_sq : Measurable (fun x : ℝ × 𝒲 ↦ ENNReal.ofReal (ν x ^ 2)) :=
    (hνm.pow_const 2).ennreal_ofReal
  have hm_sh : Measurable (fun x : ℝ × 𝒲 ↦ ENNReal.ofReal (ν (x.1 + δ, x.2) ^ 2)) :=
    hm_sq.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  have hle : ∫⁻ x, ENNReal.ofReal ((aseOp δ ν x) ^ 2) ∂(marginalX P) ≤
      ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (ν (x.1 + δ, x.2) ^ 2) ∂(marginalX P) +
        ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (ν x ^ 2) ∂(marginalX P) := by
    rw [← lintegral_const_mul _ hm_sh, ← lintegral_const_mul _ hm_sq,
      ← lintegral_add_left (hm_sh.const_mul _)]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      simp only [aseOp_apply]; nlinarith [sq_nonneg (ν (x.1 + δ, x.2) + ν x)])
  refine hle.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h1 bot_le) _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]; congr 2; ring

/-- **Example 2, part 2**: the Riesz representer of `aseOp δ` equals
$x \mapsto \frac{f_P(u - \delta \mid w) - f_P(u \mid w)}{f_P(u \mid w)}$ $P_X$-a.e. -/
theorem ase_rieszRep [MeasurableSpace 𝒲] {δ : ℝ} {calP : Set (Measure ((ℝ × 𝒲) × ℝ))}
    (fP : Measure ((ℝ × 𝒲) × ℝ) → ℝ → 𝒲 → ℝ) [IsAutoDMLOperator calP (aseOp (𝒲 := 𝒲) δ)]
    {P : Measure ((ℝ × 𝒲) × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) (hfP : HasCondDensity P volume (fP P)) {κ_P : ℝ} (hκ : 0 < κ_P)
    (hshift : (∀ᵐ q ∂((marginalW P).prod volume), fP P q.2 q.1 = 0 → fP P (q.2 - δ) q.1 = 0) ∧
      (∀ᵐ q ∂((marginalW P).prod volume),
        |fP P (q.2 - δ) q.1 - fP P q.2 q.1| ≤ κ_P * fP P q.2 q.1)) :
    rieszRep (aseOp (𝒲 := 𝒲) δ) hP hprob =ᵐ[marginalX P]
      fun x : ℝ × 𝒲 ↦ (fP P (x.1 - δ) x.2 - fP P x.1 x.2) / fP P x.1 x.2 := by
  let α : ℝ × 𝒲 → ℝ := fun x ↦ (fP P (x.1 - δ) x.2 - fP P x.1 x.2) / fP P x.1 x.2
  have hαm : Measurable α := ((hfP.measurable_uncurry.comp ((measurable_fst.sub
    measurable_const).prodMk measurable_snd)).sub hfP.measurable_uncurry).div hfP.measurable_uncurry
  have hα_lp : MemLp α 2 (marginalX P) := MemLp.of_bound hαm.aestronglyMeasurable κ_P
    ((hfP.ae_marginalX_of_ae_prod (p := fun u w ↦ |α (u, w)| ≤ κ_P)
      (by rw [← marginalW_def]; exact hshift.2.mono fun q hqb ↦
        ((abs_div_le_iff_abs_le_mul (hfP.nonneg q.2 q.1) hκ.le).mpr hqb).2)).mono
      fun x hx ↦ by rwa [Real.norm_eq_abs])
  refine (rieszRep_ae_eq_of_spec (aseOp (𝒲 := 𝒲) δ) hP ⟨hprob, hY⟩ hαm hα_lp
    fun ν hνm hν ↦ ?_).symm
  have hsh_lp : MemLp (fun x : ℝ × 𝒲 ↦ ν (x.1 + δ, x.2)) 2 (marginalX P) :=
    (((inferInstance : IsAutoDMLOperator calP (aseOp δ)).memLp_apply hP hνm hν).add hν).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hsh_int := hsh_lp.integrable one_le_two; have hν_int := hν.integrable one_le_two
  rw [show ∫ p : (ℝ × 𝒲) × ℝ, aseOp δ ν p.1 ∂P =
        ∫ x, ν (x.1 + δ, x.2) ∂(marginalX P) - ∫ x, ν x ∂(marginalX P) from by
      rw [marginalX_def, ← integral_map measurable_fst.aemeasurable
        (measurable_aseOp δ hνm).aestronglyMeasurable, ← marginalX_def]
      exact integral_sub hsh_int hν_int,
    show ∫ p : (ℝ × 𝒲) × ℝ, α p.1 * ν p.1 ∂P = ∫ x, α x * ν x ∂(marginalX P) from by
      rw [marginalX_def]; exact (integral_map (f := fun x ↦ α x * ν x) measurable_fst.aemeasurable
        (hαm.mul hνm).aestronglyMeasurable).symm,
    hfP.integral_eq hsh_int, hfP.integral_eq hν_int,
    hfP.integral_eq (φ := fun x ↦ α x * ν x) (hα_lp.integrable_mul hν)]
  have hi_sh := hfP.integrable_iff.mp hsh_int; have hi_nu := hfP.integrable_iff.mp hν_int
  rw [← integral_sub hi_sh.integral_prod_right hi_nu.integral_prod_right]
  refine integral_congr_ae (Filter.Eventually.mono (hi_sh.prod_left_ae.and
    (hi_nu.prod_left_ae.and (Measure.ae_ae_of_ae_prod hshift.1))) fun w ⟨hw_s, hw_nu, hw0⟩ ↦ by
    dsimp only at hw_s hw_nu ⊢
    rw [show ∫ u, fP P u w * ν (u + δ, w) ∂volume = ∫ u, fP P (u - δ) w * ν (u, w) ∂volume from by
        simpa only [add_sub_cancel_right] using integral_add_right_eq_self (μ := volume)
          (fun u ↦ fP P (u - δ) w * ν (u, w)) δ,
      ← integral_sub (by simpa [sub_eq_add_neg] using hw_s.comp_add_right (-δ)) hw_nu]
    refine integral_congr_ae (hw0.mono fun u hu ↦ ?_)
    by_cases hf0 : fP P u w = 0; · simp [α, hf0, hu hf0]
    · simp [α]; field_simp [hf0])

/-- **Example 2, part 3**: any covariate map of the form
$(u, w) \mapsto (u, \tilde h(w))$ is permissible for `aseOp δ`. -/
theorem ase_permissible {𝒲' : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒲'] (δ : ℝ)
    {htilde : 𝒲 → 𝒲'} (hhtilde : Measurable htilde) :
    IsPermissibleRep (aseOp (𝒲 := 𝒲) δ) (fun x : ℝ × 𝒲 ↦ (x.1, htilde x.2))
      (aseOp (𝒲 := 𝒲') δ) :=
  isPermissibleRep_iff.mpr ⟨measurable_fst.prodMk (hhtilde.comp measurable_snd),
    fun _ hη ↦ measurable_aseOp δ hη, fun _ _ _ ↦ rfl⟩

section APEExample

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Average Policy Effect (APE) operator:
$m(x, \nu) = \int \nu(\tilde x)(f_1(\tilde x) - f_0(\tilde x))\,d\mu(\tilde x)$ when
integrable and `0` otherwise. -/
def apeOp (μ : Measure 𝒳) (f₁ f₀ : 𝒳 → ℝ) (ν : 𝒳 → ℝ) (_ : 𝒳) : ℝ := by
  classical
  exact if Integrable (fun z ↦ ν z * (f₁ z - f₀ z)) μ then
    ∫ z, ν z * (f₁ z - f₀ z) ∂μ else 0

theorem apeOp_def (μ : Measure 𝒳) (f₁ f₀ : 𝒳 → ℝ) (ν : 𝒳 → ℝ) :
    apeOp μ f₁ f₀ ν = fun _ ↦ by
      classical
      exact if Integrable (fun z ↦ ν z * (f₁ z - f₀ z)) μ then
        ∫ z, ν z * (f₁ z - f₀ z) ∂μ else 0 := by rfl
theorem apeOp_eq_integral (μ : Measure 𝒳) (f₁ f₀ ν : 𝒳 → ℝ) (x : 𝒳) :
    apeOp μ f₁ f₀ ν x = ∫ z, ν z * (f₁ z - f₀ z) ∂μ := by
  rw [apeOp_def]; dsimp only; split_ifs with hi; exacts [rfl, (integral_undef hi).symm]
@[fun_prop] theorem measurable_apeOp (μ : Measure 𝒳) (f₁ f₀ : 𝒳 → ℝ) (ν : 𝒳 → ℝ) :
    Measurable (apeOp μ f₁ f₀ ν) := by rw [apeOp_def]; exact measurable_const

private lemma ape_density_facts {μ : Measure 𝒳} {f₁ f₀ : 𝒳 → ℝ}
    (hf₁ : Measurable f₁) (hf₀ : Measurable f₀) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {fP : 𝒳 → ℝ} (hfPm : Measurable fP) (hfP_nonneg : ∀ x, 0 ≤ fP x)
    (hfP_dens : marginalX P = μ.withDensity (fun x ↦ ENNReal.ofReal (fP x)))
    {κ : ℝ} (hκ : 0 < κ) (hbdd : ∀ᵐ x ∂μ, |f₁ x - f₀ x| ≤ κ * fP x) :
    MemLp (fun x ↦ (f₁ x - f₀ x) / fP x) 2 (marginalX P) ∧
      (∀ᵐ x ∂(marginalX P), |(f₁ x - f₀ x) / fP x| ≤ κ) ∧
      (∀ ν : 𝒳 → ℝ, Measurable ν → MemLp ν 2 (marginalX P) →
        Integrable (fun x ↦ ν x * (f₁ x - f₀ x)) μ ∧
        ∫ x, ν x * (f₁ x - f₀ x) ∂μ = ∫ x, ((f₁ x - f₀ x) / fP x) * ν x ∂(marginalX P)) := by
  let α : 𝒳 → ℝ := fun x ↦ (f₁ x - f₀ x) / fP x
  have hbdd_div : ∀ᵐ x ∂μ, (fP x = 0 → f₁ x - f₀ x = 0) ∧ |α x| ≤ κ :=
    hbdd.mono fun x hx ↦ (abs_div_le_iff_abs_le_mul (hfP_nonneg x) hκ.le).mpr hx
  have hα_ae : ∀ᵐ x ∂(marginalX P), (fP x = 0 → f₁ x - f₀ x = 0) ∧ |α x| ≤ κ :=
    (hfP_dens ▸ withDensity_absolutelyContinuous _ _).ae_le hbdd_div
  have hα_lp : MemLp α 2 (marginalX P) := MemLp.of_bound
    ((hf₁.sub hf₀).div hfPm).aestronglyMeasurable κ
    (hα_ae.mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le hx.2)
  refine ⟨hα_lp, hα_ae.mono fun _ hx ↦ hx.2, fun ν _ hν ↦ ?_⟩
  have hwd : Integrable (fun x ↦ fP x * (α x * ν x)) μ :=
    ((integrable_withDensity_iff hfPm.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)).mp (hfP_dens ▸ hα_lp.integrable_mul hν)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal (hfP_nonneg x), mul_comm])
  have hae : (fun x ↦ fP x * (α x * ν x)) =ᵐ[μ] fun x ↦ ν x * (f₁ x - f₀ x) :=
    hbdd_div.mono fun x ⟨hx0, _⟩ ↦ by
      by_cases hf0 : fP x = 0; · simp [α, hf0, hx0 hf0]
      · simp only [α]; field_simp [hf0]
  refine ⟨hwd.congr hae, ?_⟩
  rw [← integral_congr_ae hae, hfP_dens, integral_withDensity_eq_integral_toReal_smul
    hfPm.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hfP_nonneg x)]; ring)

/-- **Example 3, part 1**: under a density `fP P` of $P_X$ w.r.t. $\mu$
satisfying $|f_1(x) - f_0(x)| \le \kappa_P f_P(x)$ $\mu$-a.e., `apeOp μ f₁ f₀` is an AutoDML
operator. -/
theorem ape_isAutoDMLOperator {μ : Measure 𝒳} {f₁ f₀ : 𝒳 → ℝ}
    (hf₁ : Measurable f₁) (hf₀ : Measurable f₀)
    (calP : Set (Measure (𝒳 × ℝ))) (fP : Measure (𝒳 × ℝ) → 𝒳 → ℝ)
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) (hfPm : ∀ P ∈ calP, Measurable (fP P))
    (hfP_nonneg : ∀ P ∈ calP, ∀ x, 0 ≤ fP P x)
    (hfP_dens : ∀ P ∈ calP, marginalX P = μ.withDensity (fun x ↦ ENNReal.ofReal (fP P x)))
    (hbdd : ∀ P ∈ calP, ∃ κ_P > (0 : ℝ), ∀ᵐ x ∂μ, |f₁ x - f₀ x| ≤ κ_P * fP P x) :
    IsAutoDMLOperator calP (apeOp μ f₁ f₀) where
  measurable_map ν _ := measurable_apeOp μ f₁ f₀ ν
  add_ae P hP ν₁ ν₂ h₁m h₁ h₂m h₂ := by
    have := hprob P hP; obtain ⟨κ, hκ, hb⟩ := hbdd P hP
    have hd := ape_density_facts hf₁ hf₀ (hfPm P hP) (hfP_nonneg P hP) (hfP_dens P hP) hκ hb
    refine Filter.Eventually.of_forall fun _ ↦ ?_; simp only [Pi.add_apply, apeOp_eq_integral]
    rw [show (fun z ↦ (ν₁ z + ν₂ z) * (f₁ z - f₀ z)) = fun z ↦ ν₁ z * (f₁ z - f₀ z) +
      ν₂ z * (f₁ z - f₀ z) from funext fun _ ↦ add_mul _ _ _]
    exact integral_add (hd.2.2 ν₁ h₁m h₁).1 (hd.2.2 ν₂ h₂m h₂).1
  smul_ae P hP a ν _ _ := Filter.Eventually.of_forall fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, apeOp_eq_integral, mul_assoc]
    exact integral_const_mul a _
  exists_msq_bound P hP := by
    have := hprob P hP; obtain ⟨κ, hκ, hb⟩ := hbdd P hP
    have hd := ape_density_facts hf₁ hf₀ (hfPm P hP) (hfP_nonneg P hP) (hfP_dens P hP) hκ hb
    let α : 𝒳 → ℝ := fun x ↦ (f₁ x - f₀ x) / fP P x
    refine ⟨κ ^ 2, sq_nonneg κ, fun ν hνm hν ↦ ?_⟩
    have h_eq : ∀ x, apeOp μ f₁ f₀ ν x = ∫ z, α z * ν z ∂(marginalX P) :=
      fun _ ↦ (apeOp_eq_integral μ f₁ f₀ ν _).trans (hd.2.2 ν hνm hν).2
    refine ⟨(memLp_const _).ae_eq (Filter.Eventually.of_forall fun x ↦ (h_eq x).symm), ?_⟩
    simp_rw [h_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    let c := ∫ z, |ν z| ∂(marginalX P)
    have hν_abs : Integrable (fun z ↦ |ν z|) (marginalX P) := (hν.integrable one_le_two).abs
    have h1 : |∫ z, α z * ν z ∂(marginalX P)| ≤ κ * c := by
      refine (show |∫ z, α z * ν z ∂(marginalX P)| ≤ ∫ z, |α z * ν z| ∂(marginalX P) from by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun z ↦ α z * ν z).trans
        ?_
      rw [← integral_const_mul κ]; simp_rw [abs_mul]
      exact integral_mono_ae ((hd.1.integrable_mul hν).norm.congr (Filter.Eventually.of_forall
        fun z ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]; rfl))
        (hν_abs.const_mul κ) (hd.2.1.mono fun z hz ↦ mul_le_mul_of_nonneg_right hz (abs_nonneg _))
    have h2 : c ^ 2 ≤ ∫ z, ν z ^ 2 ∂(marginalX P) := by
      have hv : (0 : ℝ) ≤ Var[fun z ↦ |ν z|; marginalX P] := variance_nonneg _ _
      rw [variance_eq_sub (X := fun z ↦ |ν z|) hν.abs] at hv
      simpa only [Pi.pow_apply, sq_abs] using sub_nonneg.mp hv
    calc (∫ z, α z * ν z ∂(marginalX P)) ^ 2
        = |∫ z, α z * ν z ∂(marginalX P)| ^ 2 := (sq_abs _).symm
      _ ≤ (κ * c) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ κ ^ 2 * ∫ z, ν z ^ 2 ∂(marginalX P) := by rw [mul_pow]; gcongr

/-- **Example 3, part 2**: the Riesz representer of `apeOp μ f₁ f₀` equals
$x \mapsto \frac{f_1(x) - f_0(x)}{f_P(x)}$ $P_X$-a.e. -/
theorem ape_rieszRep {μ : Measure 𝒳} {f₁ f₀ : 𝒳 → ℝ}
    (hf₁ : Measurable f₁) (hf₀ : Measurable f₀)
    {calP : Set (Measure (𝒳 × ℝ))} (fP : Measure (𝒳 × ℝ) → 𝒳 → ℝ)
    [IsAutoDMLOperator calP (apeOp μ f₁ f₀)]
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) (hfPm : Measurable (fP P)) (hfP_nonneg : ∀ x, 0 ≤ fP P x)
    (hfP_dens : marginalX P = μ.withDensity (fun x ↦ ENNReal.ofReal (fP P x)))
    {κ_P : ℝ} (hκ : 0 < κ_P) (hbdd : ∀ᵐ x ∂μ, |f₁ x - f₀ x| ≤ κ_P * fP P x) :
    rieszRep (apeOp μ f₁ f₀) hP hprob =ᵐ[marginalX P] fun x : 𝒳 ↦ (f₁ x - f₀ x) / fP P x := by
  have hd := ape_density_facts hf₁ hf₀ hfPm hfP_nonneg hfP_dens hκ hbdd
  let α : 𝒳 → ℝ := fun x ↦ (f₁ x - f₀ x) / fP P x
  have hαm : Measurable α := (hf₁.sub hf₀).div hfPm
  refine (rieszRep_ae_eq_of_spec (apeOp μ f₁ f₀) hP ⟨hprob, hY⟩ hαm hd.1 fun ν hνm hν ↦ ?_).symm
  have hL : ∫ p : 𝒳 × ℝ, apeOp μ f₁ f₀ ν p.1 ∂P = ∫ z, α z * ν z ∂(marginalX P) := by
    rw [marginalX_def, ← integral_map measurable_fst.aemeasurable
      (measurable_apeOp μ f₁ f₀ ν).aestronglyMeasurable, ← marginalX_def]
    simp_rw [fun x ↦ (apeOp_eq_integral μ f₁ f₀ ν x).trans (hd.2.2 ν hνm hν).2]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hR : ∫ p : 𝒳 × ℝ, α p.1 * ν p.1 ∂P = ∫ z, α z * ν z ∂(marginalX P) := by
    rw [marginalX_def]; exact (integral_map (f := fun x ↦ α x * ν x) measurable_fst.aemeasurable
      (hαm.mul hνm).aestronglyMeasurable).symm
  exact hL.trans hR.symm

/-- **Example 3, part 3**: every measurable map $h : \mathcal{X} \to
\mathcal{Z}$ is permissible for `apeOp μ f₁ f₀`. -/
theorem ape_permissible {𝒵 : Type*} [MeasurableSpace 𝒵]
    (μ : Measure 𝒳) (f₁ f₀ : 𝒳 → ℝ) {h : 𝒳 → 𝒵} (hh : Measurable h) :
    IsPermissibleMap (apeOp μ f₁ f₀) h :=
  isPermissibleMap_iff.mpr ⟨fun η _ ↦ ∫ z, η (h z) * (f₁ z - f₀ z) ∂μ,
    isPermissibleRep_iff.mpr ⟨hh, fun _ _ ↦ measurable_const,
      fun η _ x ↦ (apeOp_eq_integral μ f₁ f₀ (η ∘ h) x).symm⟩⟩

end APEExample

variable {𝒲 : Type*}

/-- Mean Missing Outcome (MMO) operator:
$m((u, w), \nu) = \nu(1, w)$. -/
def mmoOp (ν : ℝ × 𝒲 → ℝ) (x : ℝ × 𝒲) : ℝ := ν (1, x.2)

theorem mmoOp_def (ν : ℝ × 𝒲 → ℝ) : mmoOp ν = fun x : ℝ × 𝒲 ↦ ν (1, x.2) := by rfl
@[simp, grind =] theorem mmoOp_apply (ν : ℝ × 𝒲 → ℝ) (x : ℝ × 𝒲) :
    mmoOp ν x = ν (1, x.2) := by rfl
@[fun_prop] theorem measurable_mmoOp [MeasurableSpace 𝒲] {ν : ℝ × 𝒲 → ℝ} (hν : Measurable ν) :
    Measurable (mmoOp ν) := hν.comp (measurable_const.prodMk measurable_snd)

private lemma mmoOp_eq_integralKernelOp :
    (mmoOp : (ℝ × 𝒲 → ℝ) → (ℝ × 𝒲 → ℝ)) =
      integralKernelOp binaryTreatmentMeasure (binaryWeight 1 0) := by
  ext ν x; rw [mmoOp_apply, integralKernelOp_binaryWeight]; ring

/-- **Example 4, part 1**: under binary censoring and lower positivity, `mmoOp`
is an AutoDML operator. -/
theorem mmo_isAutoDMLOperator [MeasurableSpace 𝒲] (calP : Set (Measure ((ℝ × 𝒲) × ℝ)))
    (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    (hbin : ∀ P ∈ calP, ∀ᵐ x ∂(marginalX P), x.1 = 0 ∨ x.1 = 1)
    (hpos : ∀ P ∈ calP, ∃ ε > (0 : ℝ), ∀ᵐ w ∂(marginalW P), ε ≤ propensityFn P w) :
    IsAutoDMLOperator calP (mmoOp (𝒲 := 𝒲)) :=
  binaryWeight_isAutoDMLOperator mmoOp_eq_integralKernelOp hprob hbin fun P hP ↦
    let ⟨ε, hε, hp⟩ := hpos P hP
    ⟨ε⁻¹, inv_pos.mpr hε, hp.mono fun _ _ ↦ ⟨fun _ ↦ rfl, by simpa using (inv_pos.mpr hε).le⟩,
      hp.mono fun _ hw ↦ binary_inv_bound (by norm_num) hε hw⟩

/-- **Example 4, part 2**: under binary censoring and lower positivity, the
Riesz representer of `mmoOp` equals $(u, w) \mapsto \frac{u}{\pi_P(w)}$ $P_X$-a.e. -/
theorem mmo_rieszRep [MeasurableSpace 𝒲] {calP : Set (Measure ((ℝ × 𝒲) × ℝ))}
    {P : Measure ((ℝ × 𝒲) × ℝ)} (hP : P ∈ calP) [IsAutoDMLOperator calP (mmoOp (𝒲 := 𝒲))]
    [hprob : IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) (hbin : ∀ᵐ x ∂(marginalX P), x.1 = 0 ∨ x.1 = 1)
    (hpos : ∃ ε > (0 : ℝ), ∀ᵐ w ∂(marginalW P), ε ≤ propensityFn P w) :
    rieszRep (mmoOp (𝒲 := 𝒲)) hP hprob =ᵐ[marginalX P]
      fun x : ℝ × 𝒲 ↦ x.1 / propensityFn P x.2 := by
  obtain ⟨ε, hε, hp⟩ := hpos
  filter_upwards [binaryWeight_rieszRep mmoOp_eq_integralKernelOp hP hY hbin (inv_pos.mpr hε)
    (hp.mono fun _ _ ↦ ⟨fun _ ↦ rfl, by simpa using (inv_pos.mpr hε).le⟩)
    (hp.mono fun _ hw ↦ binary_inv_bound (by norm_num) hε hw), hbin] with x hx hb
  rw [hx]; rcases hb with hb0 | hb0 <;> simp [hb0, binaryWeight, binaryCondDensity]

/-- **Example 4, part 3**: any covariate map of the form
$(u, w) \mapsto (u, \tilde h(w))$ is permissible for `mmoOp`. -/
theorem mmo_permissible {𝒲' : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒲']
    {htilde : 𝒲 → 𝒲'} (hhtilde : Measurable htilde) :
    IsPermissibleRep (mmoOp (𝒲 := 𝒲)) (fun x : ℝ × 𝒲 ↦ (x.1, htilde x.2))
      (mmoOp (𝒲 := 𝒲')) :=
  isPermissibleRep_iff.mpr ⟨measurable_fst.prodMk (hhtilde.comp measurable_snd),
    fun _ hη ↦ measurable_mmoOp hη, fun _ _ _ ↦ rfl⟩

/-- Non-permissible representation $h(u, w) = (2u - 1)w$ for ATE. -/
def hNotPerm (x : ℝ × ℝ) : ℝ := (2 * x.1 - 1) * x.2

theorem hNotPerm_def : hNotPerm = fun x : ℝ × ℝ ↦ (2 * x.1 - 1) * x.2 := by rfl
@[simp, grind =] theorem hNotPerm_apply (x : ℝ × ℝ) : hNotPerm x = (2 * x.1 - 1) * x.2 := by rfl
@[fun_prop] theorem measurable_hNotPerm : Measurable hNotPerm := by
  rw [hNotPerm_def]
  exact ((measurable_const.mul measurable_fst).sub measurable_const).mul measurable_snd

/-- **Example 5, part 1**: `hNotPerm` is not permissible for
`ateOp`. -/
theorem not_isPermissibleMap_hNotPerm : ¬ IsPermissibleMap (ateOp (𝒲 := ℝ)) hNotPerm := by
  rw [isPermissibleMap_iff]; rintro ⟨Mh, hrep⟩
  have h1 := hrep.comp_apply measurable_id (1, 1); have h2 := hrep.comp_apply measurable_id (0, -1)
  rw [show hNotPerm (1, 1) = hNotPerm (0, -1) by norm_num [hNotPerm_apply]] at h1
  have hval := h1.symm.trans h2; norm_num [ateOp_apply, hNotPerm_apply] at hval

/-- Concrete discrete probability measure on `(ℝ × ℝ) × ℝ` with $U \sim \mathrm{Ber}(1/2)$ on
$\{0, 1\}$ independent of $W \sim \mathrm{Ber}(1/2)$ on $\{-1, 1\}$ and $Y = 0$. -/
def notPermWitnessLaw : Measure ((ℝ × ℝ) × ℝ) :=
  ((bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩).prod
    (bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩)).prod (Measure.dirac (0 : ℝ))

theorem notPermWitnessLaw_def : notPermWitnessLaw =
    ((bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩).prod
      (bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩)).prod (Measure.dirac (0 : ℝ)) := by rfl

instance instIsProbabilityMeasureNotPermWitnessLaw :
    IsProbabilityMeasure notPermWitnessLaw := by rw [notPermWitnessLaw_def]; infer_instance

/-- **Example 5, part 2**: on `notPermWitnessLaw`, `ateOp` is an
AutoDML operator, `hNotPerm` is not permissible, and no reduced operator `Mh` satisfies
$M_h(\eta)(h(x)) = m(x, \eta \circ h)$ even $P_X$-a.e. -/
theorem notPermWitnessLaw_isAutoDML_and_not_permissible :
    notPermWitnessLaw ∈ l2OutcomeModel (ℝ × ℝ) ∧
    IsAutoDMLOperator {notPermWitnessLaw} (ateOp (𝒲 := ℝ)) ∧
    ¬ IsPermissibleMap (ateOp (𝒲 := ℝ)) hNotPerm ∧
    ¬ ∃ Mh : (ℝ → ℝ) → (ℝ → ℝ), ∀ η : ℝ → ℝ, Measurable η → Measurable (Mh η) ∧
      ∀ᵐ x ∂(marginalX notPermWitnessLaw), Mh η (hNotPerm x) = ateOp (η ∘ hNotPerm) x := by
  let phalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hX : marginalX notPermWitnessLaw =
      (bernoulliMeasure (1 : ℝ) 0 phalf).prod (bernoulliMeasure (1 : ℝ) (-1) phalf) := by
    rw [marginalX_def, notPermWitnessLaw_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hmem : notPermWitnessLaw ∈ l2OutcomeModel (ℝ × ℝ) := ⟨inferInstance, MemLp.of_bound
    (measurable_snd (α := ℝ × ℝ) (β := ℝ)).aestronglyMeasurable 0 (by
      rw [notPermWitnessLaw_def]
      exact (Measure.quasiMeasurePreserving_snd.ae ((ae_dirac_iff
        (measurableSet_singleton (0 : ℝ))).mpr rfl)).mono fun _ hp ↦ by simp [hp])⟩
  have hbin : ∀ᵐ x ∂(marginalX notPermWitnessLaw), x.1 = 0 ∨ x.1 = 1 := by
    have hsupp : ∀ᵐ u ∂bernoulliMeasure (1 : ℝ) 0 phalf, u = 0 ∨ u = 1 := by
      rw [ae_iff, show ({u : ℝ | ¬(u = 0 ∨ u = 1)}) = ({0, 1} : Set ℝ)ᶜ from by
        ext u; simp [Set.mem_insert_iff], bernoulliMeasure_def]; simp
    rw [hX]; exact Measure.quasiMeasurePreserving_fst.ae hsupp
  have hprop : ∀ᵐ w ∂(marginalW notPermWitnessLaw), propensityFn notPermWitnessLaw w = 1 / 2 := by
    have hW : marginalW notPermWitnessLaw = bernoulliMeasure (1 : ℝ) (-1) phalf := by
      rw [marginalW_def, hX, Measure.map_snd_prod, measure_univ, one_smul]
    have hmU : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := measurable_fst.comp measurable_fst
    have hmW : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := measurable_snd.comp measurable_fst
    have hmap : notPermWitnessLaw.map (fun p ↦ (p.1.2, p.1.1)) =
        notPermWitnessLaw.map (fun p ↦ p.1.2) ⊗ₘ
          Kernel.const ℝ (bernoulliMeasure (1 : ℝ) 0 phalf) := by
      rw [Measure.compProd_const, ← marginalW_eq_map, hW, show (fun p : (ℝ × ℝ) × ℝ ↦
          (p.1.2, p.1.1)) = Prod.swap ∘ Prod.fst from rfl, ← Measure.map_map measurable_swap
        measurable_fst, ← marginalX_def, hX, Measure.prod_swap]
    have hcd := condDistrib_ae_eq_of_measure_eq_compProd hmW.aemeasurable hmU.aemeasurable hmap
    rw [← marginalW_eq_map] at hcd; filter_upwards [hcd] with w hw
    rw [propensityFn_apply, hw, Kernel.const_apply, bernoulliMeasure_real_apply_of_mem_of_notMem
      phalf (measurableSet_singleton 1) rfl (by norm_num)]
  refine ⟨hmem, ate_isAutoDMLOperator {notPermWitnessLaw} (by rintro P rfl; infer_instance)
    (by rintro P rfl; exact hbin) (by rintro P rfl; exact ⟨1 / 4, by norm_num, hprop.mono fun w hw ↦
      by rw [hw]; constructor <;> norm_num⟩), not_isPermissibleMap_hNotPerm, ?_⟩
  rintro ⟨Mh, hMh⟩
  have hpt : ∀ a b : ℝ, (a = 0 ∨ a = 1) → (b = -1 ∨ b = 1) →
      Mh id (hNotPerm (a, b)) = ateOp (id ∘ hNotPerm) (a, b) := fun a b ha hb ↦ by
    by_contra hne
    have h0 : marginalX notPermWitnessLaw {(a, b)} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp (hMh id measurable_id).2)
    have hr : (marginalX notPermWitnessLaw).real {(a, b)} = 0 := by rw [measureReal_def, h0]; simp
    rw [hX, show ({(a, b)} : Set (ℝ × ℝ)) = {a} ×ˢ {b} from Set.singleton_prod_singleton.symm,
      measureReal_prod_prod] at hr
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [
      bernoulliMeasure_real_apply_of_mem_of_notMem, bernoulliMeasure_real_apply_of_notMem_of_mem,
      phalf] at hr <;> norm_num at hr
  have h1 := hpt 1 1 (Or.inr rfl) (Or.inr rfl); have h2 := hpt 0 (-1) (Or.inl rfl) (Or.inl rfl)
  rw [show hNotPerm (1, 1) = hNotPerm (0, -1) by norm_num [hNotPerm_apply]] at h1
  have hval := h1.symm.trans h2; norm_num [ateOp_apply, hNotPerm_apply] at hval

end Papers.arxiv_2607_03351
