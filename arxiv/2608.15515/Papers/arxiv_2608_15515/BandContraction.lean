module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.LocalizedDiscrepancy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Band Contraction and Time-Averaged Band Integrability

Band-contraction recurrence for the switched power coupling (`lem:band-contraction-summary`,
`eq:band-contraction-summary`) together with integrability and averaged profile bounds for
$t \mapsto \mathfrak{A}_t((r, r + 1])$, formalized in Lean with standard Lean axioms.

## Main declarations

- `activeBandMass`, `inactiveBandMass`: active and inactive terminal band probabilities
  $A_\theta(r)$ and $\overline{A}_\theta(\ell)$.
- `bandContraction_le`: Lemma `lem:band-contraction-summary` (`eq:band-contraction-summary`).
- `revLogDensity_le_mul_log_two`: uniform upper bound $\log f_{T-t}(x) \le n \log 2$.
- `integrableOn_logBandMass_Ioi`: `IntegrableOn` for $t \mapsto \mathfrak{A}_t((r, r + 1])$ on
  $(0, \infty)$ for $r > 0$.
- `integral_Ioo_one_two_logBandMass_le`, `integrableOn_Ioo_one_two_logBandMass`: $\theta$-integral
  and integrability of $\mathfrak{A}_{T-\theta}(I)$ over $\theta \in (1, 2)$.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 3 and 5.2, Lemma `lem:band-contraction-summary`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Topology

section BandContraction

private lemma revFiltration_le_bc (n : ℕ) (M t : ℝ) :
    revFiltration n M t ≤ (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
  revSigma_le n M t

private lemma measurable_reverseProcess_bc {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (t : ℝ) : Measurable (reverseProcess T M f t) :=
  (measurable_reverseProcess_revFiltration T M f t).mono (revFiltration_le_bc n M t) le_rfl

private lemma measurable_powerCoupledProcess_bc {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) {θ To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) :
    Measurable (powerCoupledProcess T M f θ To ℓ To) :=
  (measurable_powerCoupledProcess_revFiltration T M f hθTo le_rfl ℓ).mono
    (revFiltration_le_bc n M To) le_rfl

private lemma heatFlow_le_two_pow {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf1 : BooleanFunction.cubeExpect f = 1) (ht : 0 ≤ t)
    (x : Fin n → Bool) : heatFlow t f x ≤ (2 : ℝ) ^ n := by
  have hsum : (∑ y : Fin n → Bool, heatFlow t f y) = (2 : ℝ) ^ n := by
    have hce := cubeExpect_heatFlow t f
    rw [hf1, BooleanFunction.cubeExpect_def, Fintype.card_fin] at hce
    have heq : (∑ y : Fin n → Bool, heatFlow t f y) =
        @Finset.sum (Fin n → Bool) ℝ _ (@Finset.univ _ BooleanFunction.instFintypeBoolCube)
          (heatFlow t f) := by
      congr 1; exact congr_arg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)
    rw [← heq] at hce
    exact ((div_eq_iff (by positivity : (2 : ℝ) ^ n ≠ 0)).mp hce).trans (one_mul _)
  calc heatFlow t f x ≤ ∑ y : Fin n → Bool, heatFlow t f y :=
        Finset.single_le_sum (fun y _ ↦ heatFlow_nonneg hf ht y) (Finset.mem_univ x)
    _ = (2 : ℝ) ^ n := hsum

/-- Uniform upper bound $F_t(x) \le n \log 2$ for $f > 0$, $\mathbb{E}[f] = 1$, and $t \le T$. -/
theorem revLogDensity_le_mul_log_two {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 < f x) (hf1 : BooleanFunction.cubeExpect f = 1) (ht : t ≤ T)
    (x : Fin n → Bool) : revLogDensity T t f x ≤ (n : ℝ) * Real.log 2 := by
  rw [revLogDensity_def]
  have hle := Real.log_le_log (heatFlow_pos hf (sub_nonneg.mpr ht) x)
    (heatFlow_le_two_pow (fun z ↦ (hf z).le) hf1 (sub_nonneg.mpr ht) x)
  rwa [Real.log_pow] at hle

/-- Active terminal logarithmic band mass
$A_\theta(r) := \mathbb{P}(\mathcal{E}_\theta, F_{T_{\mathrm{o}}}(V_{T_{\mathrm{o}}}) \in
(r, r + 1])$. -/
@[expose] def activeBandMass {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ r : ℝ) : ℝ :=
  (cubePoissonMeasure μ₀ T M).real
    (activeEvent T M f θ ℓ ∩
      {ω | revLogDensity T To f (reverseProcess T M f To ω) ∈ Set.Ioc r (r + 1)})

/-- Definitional unfolding of `activeBandMass`. -/
lemma activeBandMass_def {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ r : ℝ) :
    activeBandMass μ₀ T M f θ To ℓ r =
      (cubePoissonMeasure μ₀ T M).real
        (activeEvent T M f θ ℓ ∩
          {ω | revLogDensity T To f (reverseProcess T M f To ω) ∈ Set.Ioc r (r + 1)}) := rfl

/-- Inactive terminal logarithmic band mass
$\overline{A}_\theta(\ell) := \mathbb{P}(\mathcal{E}_\theta^c,
F_{T_{\mathrm{o}}}(V_{T_{\mathrm{o}}}) \in (\ell, \ell + 1])$. -/
@[expose] def inactiveBandMass {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) : ℝ :=
  (cubePoissonMeasure μ₀ T M).real
    ((activeEvent T M f θ ℓ)ᶜ ∩
      {ω | revLogDensity T To f (reverseProcess T M f To ω) ∈ Set.Ioc ℓ (ℓ + 1)})

/-- Definitional unfolding of `inactiveBandMass`. -/
lemma inactiveBandMass_def {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) :
    inactiveBandMass μ₀ T M f θ To ℓ =
      (cubePoissonMeasure μ₀ T M).real
        ((activeEvent T M f θ ℓ)ᶜ ∩
          {ω | revLogDensity T To f (reverseProcess T M f To ω) ∈ Set.Ioc ℓ (ℓ + 1)}) := rfl

lemma activeBandMass_nonneg {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ r : ℝ) :
    0 ≤ activeBandMass μ₀ T M f θ To ℓ r :=
  measureReal_nonneg

lemma activeBandMass_le_one {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ r : ℝ) :
    activeBandMass μ₀ T M f θ To ℓ r ≤ 1 :=
  measureReal_le_one

lemma inactiveBandMass_nonneg {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) :
    0 ≤ inactiveBandMass μ₀ T M f θ To ℓ :=
  measureReal_nonneg

lemma activeBandMass_eq_zero_of_bound {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    {f : (Fin n → Bool) → ℝ} {θ To ℓ r B : ℝ}
    (hB : ∀ y : Fin n → Bool, revLogDensity T To f y ≤ B) (hBr : B ≤ r) :
    activeBandMass μ₀ T M f θ To ℓ r = 0 := by
  rw [activeBandMass_def]
  have hem : activeEvent T M f θ ℓ ∩
      {ω | revLogDensity T To f (reverseProcess T M f To ω) ∈ Set.Ioc r (r + 1)} = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hmem⟩
    exact absurd (hB (reverseProcess T M f To ω)) (not_le.mpr (lt_of_le_of_lt hBr hmem.1))
  rw [hem, measureReal_empty]

private lemma measureReal_inter_partition_Vtheta {n : ℕ} (μ : Measure (CubePoissonSpace n))
    [IsFiniteMeasure μ] (T M θ : ℝ) (f : (Fin n → Bool) → ℝ)
    {S : Set (CubePoissonSpace n)} (hSm : MeasurableSet S)
    (hVθ_m : Measurable (reverseProcess T M f θ)) :
    μ.real S = ∑ x : Fin n → Bool, μ.real (S ∩ {ω | reverseProcess T M f θ ω = x}) := by
  have hx_m : ∀ x, MeasurableSet (S ∩ {ω | reverseProcess T M f θ ω = x}) := fun x ↦
    hSm.inter (hVθ_m (measurableSet_singleton x))
  have hun : S = ⋃ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      (S ∩ {ω | reverseProcess T M f θ ω = x}) := by
    ext ω; constructor
    · intro hω; exact Set.mem_iUnion₂.mpr ⟨reverseProcess T M f θ ω, Finset.mem_univ _, hω, rfl⟩
    · intro hω; obtain ⟨_, _, h1, _⟩ := Set.mem_iUnion₂.mp hω; exact h1
  have hdisj : (↑(Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)).PairwiseDisjoint
      (fun x ↦ S ∩ {ω | reverseProcess T M f θ ω = x}) := fun x _ y _ hxy ↦
    Set.disjoint_left.mpr fun ω hωx hωy ↦ hxy (hωx.2.symm.trans hωy.2)
  conv_lhs => rw [hun]
  exact measureReal_biUnion_finset hdisj (fun x _ ↦ hx_m x)

private lemma band_weighted_crossing {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) (j : ℕ) :
    let μ := cubePoissonMeasure μ₀ T M
    μ.real (activeEvent T M f θ ℓ ∩
      {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ∈
        Set.Ioc (ℓ + (j : ℝ)) (ℓ + (j : ℝ) + 1)} ∩
      {ω | revLogDensity T To f (reverseProcess T M f To ω) ≤ ℓ + 1}) ≤
      Real.exp (-4) * Real.exp (-(j : ℝ)) * activeBandMass μ₀ T M f θ To ℓ (ℓ + (j : ℝ)) := by
  classical
  intro μ
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hVθ_m := measurable_reverseProcess_bc T M f θ
  have hVTo_m := measurable_reverseProcess_bc T M f To
  have hWTo_m := measurable_powerCoupledProcess_bc T M f hθTo ℓ
  let E := activeEvent T M f θ ℓ
  let BW : Set (CubePoissonSpace n) :=
    {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ∈
      Set.Ioc (ℓ + (j : ℝ)) (ℓ + (j : ℝ) + 1)}
  let BV : Set (CubePoissonSpace n) :=
    {ω | revLogDensity T To f (reverseProcess T M f To ω) ∈
      Set.Ioc (ℓ + (j : ℝ)) (ℓ + (j : ℝ) + 1)}
  let FV : Set (CubePoissonSpace n) :=
    {ω | revLogDensity T To f (reverseProcess T M f To ω) ≤ ℓ + 1}
  have hEm : MeasurableSet E := revFiltration_le_bc n M θ _
    (measurableSet_activeEvent_revFiltration T M f θ ℓ)
  have hBW_m : MeasurableSet BW :=
    ((Measurable.of_discrete (f := revLogDensity T To f)).comp hWTo_m) measurableSet_Ioc
  have hBV_m : MeasurableSet BV :=
    ((Measurable.of_discrete (f := revLogDensity T To f)).comp hVTo_m) measurableSet_Ioc
  have hFV_m : MeasurableSet FV := measurableSet_le
    ((Measurable.of_discrete (f := revLogDensity T To f)).comp hVTo_m) measurable_const
  rw [measureReal_inter_partition_Vtheta μ T M θ f ((hEm.inter hBW_m).inter hFV_m) hVθ_m,
    activeBandMass_def, measureReal_inter_partition_Vtheta μ T M θ f (hEm.inter hBV_m) hVθ_m,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  let Ex := E ∩ {ω | reverseProcess T M f θ ω = x}
  have hEx_meas : MeasurableSet[revFiltration n M θ] Ex :=
    (measurableSet_activeEvent_revFiltration T M f θ ℓ).inter
      ((measurable_reverseProcess_revFiltration T M f θ) (measurableSet_singleton x))
  have hEx_m : MeasurableSet Ex := revFiltration_le_bc n M θ _ hEx_meas
  have hpartL : μ.real (E ∩ BW ∩ FV ∩ {ω | reverseProcess T M f θ ω = x}) =
      μ.real (Ex ∩ BW ∩ FV) := by
    congr 1; ext ω; simp only [Ex, Set.mem_inter_iff]; tauto
  have hpartR : μ.real (E ∩ BV ∩ {ω | reverseProcess T M f θ ω = x}) = μ.real (Ex ∩ BV) := by
    congr 1; ext ω; simp only [Ex, Set.mem_inter_iff]; tauto
  rw [hpartL, hpartR]
  by_cases hx10 : 10 ≤ thetaGap T θ f ℓ x
  · let δ := deltaOfState T θ f ℓ x
    have hδ0 : 0 ≤ δ := deltaOfState_nonneg T θ f ℓ x
    have hδ1 : δ < 1 := deltaOfState_lt_one T θ f ℓ x
    have hδ_mul : δ * (thetaGap T θ f ℓ x + 1) = 5 := deltaOfState_mul_add_one hx10
    let h_test : (Fin n → Bool) → ℝ := fun y ↦
      if revLogDensity T To f y ∈ Set.Ioc (ℓ + (j : ℝ)) (ℓ + (j : ℝ) + 1) then 1 else 0
    have hh_nn : ∀ z, 0 ≤ h_test z := fun z ↦ by dsimp [h_test]; split_ifs <;> norm_num
    have hcomp := stoppedPowerMultiplier_weighted_comparison μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ
      hδ0 hδ1 hEx_meas h_test hh_nn
    have hW_meas : Measurable (coupledProcess T M f θ To ℓ δ (reverseProcess T M f θ) To) :=
      (measurable_snd.comp (measurable_coupledPairProcess_revFiltration T M f hθTo le_rfl ℓ δ
        (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ))).mono
        (revFiltration_le_bc n M To) le_rfl
    have hmult_int : Integrable (fun ω ↦
        stoppedPowerMultiplier T M f θ To ℓ δ (reverseProcess T M f θ) ω *
          h_test (coupledProcess T M f θ To ℓ δ (reverseProcess T M f θ) To ω)) μ := by
      have h1 := integrable_stoppedPowerMultiplierAt μ₀ hθTo le_rfl hToT.le hf ℓ hδ0
        (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ)
      refine (h1.bdd_mul (c := (1 : ℝ))
        ((Measurable.of_discrete (f := h_test)).comp hW_meas).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)).congr (ae_of_all _ fun ω ↦ mul_comm _ _)
      dsimp only [Function.comp_apply, h_test]; split_ifs <;> simp
    have hind_int : Integrable ((Ex ∩ BW ∩ FV).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).integrableOn.integrable_indicator ((hEx_m.inter hBW_m).inter hFV_m)
    have hind_le : ∫ ω in Ex, (Ex ∩ BW ∩ FV).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
        ∫ ω in Ex, Real.exp (-((j : ℝ) + 4)) *
          (stoppedPowerMultiplier T M f θ To ℓ δ (reverseProcess T M f θ) ω *
            h_test (coupledProcess T M f θ To ℓ δ (reverseProcess T M f θ) To ω)) ∂μ := by
      refine setIntegral_mono_on hind_int.integrableOn (hmult_int.const_mul _).integrableOn
        hEx_m fun ω _ ↦ ?_
      by_cases hω : ω ∈ Ex ∩ BW ∩ FV
      · rw [Set.indicator_of_mem hω]
        have hVθx : reverseProcess T M f θ ω = x := hω.1.1.2
        have hδ_eq : deltaOfState T θ f ℓ (reverseProcess T M f θ ω) = δ := by rw [hVθx]
        have hW_eq : coupledProcess T M f θ To ℓ δ (reverseProcess T M f θ) To ω =
            powerCoupledProcess T M f θ To ℓ To ω := by
          rw [powerCoupledProcess_def, powerCoupledPairProcess_def, hδ_eq]
        have hh_eq : h_test (coupledProcess T M f θ To ℓ δ (reverseProcess T M f θ) To ω) = 1 := by
          rw [hW_eq]; dsimp only [h_test]
          exact ite_eq_left_iff.mpr fun hc ↦ absurd hω.1.2 hc
        rw [hh_eq, mul_one]
        have hF_theta : revLogDensity T θ f (reverseProcess T M f θ ω) =
            ℓ - thetaGap T θ f ℓ x := by
          have h1 := thetaGap_eq_sub_of_mem_activeEvent hω.1.1.1
          rw [hVθx] at h1 ⊢; linarith
        have hW_gt : ℓ + (j : ℝ) < revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) :=
          hω.1.2.1
        have hV_le : revLogDensity T To f (reverseProcess T M f To ω) ≤ ℓ + 1 := hω.2
        have hgap_ge : (j : ℝ) + 4 ≤
            powerGap T θ To f δ
              (revLogDensity T (revStoppingTime T M f θ To ℓ ω) f
                (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω))
              (decide (To ≤ revStoppingTime T M f θ To ℓ ω))
              (reverseProcess T M f θ ω) (reverseProcess T M f To ω)
              (coupledProcess T M f θ To ℓ δ (reverseProcess T M f θ) To ω) := by
          rw [powerGap_def, hW_eq, hF_theta]
          by_cases hToτ : To ≤ revStoppingTime T M f θ To ℓ ω
          · simp only [decide_eq_true hToτ, ↓reduceIte]
            have hprod : (1 - δ) * revLogDensity T To f (reverseProcess T M f To ω) ≤
                (1 - δ) * (ℓ + 1) :=
              mul_le_mul_of_nonneg_left hV_le (sub_nonneg.mpr hδ1.le)
            linarith
          · simp only [decide_eq_false hToτ, Bool.false_eq_true, ↓reduceIte]
            have hτ_att := revStoppingTime_attained hf hθTo hToT.le ℓ ω (lt_of_not_ge hToτ)
            have hmul_att : δ * (ℓ + 1 - (ℓ - thetaGap T θ f ℓ x)) ≤
                δ * (revLogDensity T (revStoppingTime T M f θ To ℓ ω) f
                    (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω) -
                  (ℓ - thetaGap T θ f ℓ x)) :=
              mul_le_mul_of_nonneg_left (by linarith) hδ0
            linarith
        rw [stoppedPowerMultiplier_def, powerMultiplier_def, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (stoppedPowerMultiplierAt_nonneg _ _ _ _ _
          _ _ _ _ _) (hh_nn _))
    have hL_eval : μ.real (Ex ∩ BW ∩ FV) =
        ∫ ω in Ex, (Ex ∩ BW ∩ FV).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      rw [← integral_indicator hEx_m, show μ.real (Ex ∩ BW ∩ FV) =
          ∫ ω, (Ex ∩ BW ∩ FV).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
        rw [integral_indicator_const (1 : ℝ) ((hEx_m.inter hBW_m).inter hFV_m), smul_eq_mul,
          mul_one]]
      congr 1; ext ω; by_cases hωE : ω ∈ Ex
      · by_cases hωBF : ω ∈ Ex ∩ BW ∩ FV
        · rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hωBF]
        · rw [Set.indicator_of_mem hωE, Set.indicator_of_notMem hωBF]
      · have hnot : ω ∉ Ex ∩ BW ∩ FV := fun h ↦ hωE h.1.1
        rw [Set.indicator_of_notMem hωE, Set.indicator_of_notMem hnot]
    have hR_eval : (∫ ω in Ex, h_test (reverseProcess T M f To ω) ∂μ) = μ.real (Ex ∩ BV) := by
      rw [← integral_indicator hEx_m, show μ.real (Ex ∩ BV) =
          ∫ ω, (Ex ∩ BV).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
        rw [integral_indicator_const (1 : ℝ) (hEx_m.inter hBV_m), smul_eq_mul, mul_one]]
      congr 1; ext ω; by_cases hωE : ω ∈ Ex
      · rw [Set.indicator_of_mem hωE]; dsimp only [h_test]
        by_cases hωV : ω ∈ BV
        · have hm : ω ∈ Ex ∩ BV := ⟨hωE, hωV⟩
          rw [Set.indicator_of_mem hm]; exact ite_eq_left_iff.mpr fun hc ↦ absurd hωV hc
        · have hnm : ω ∉ Ex ∩ BV := fun h ↦ hωV h.2
          rw [Set.indicator_of_notMem hnm]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hωV
      · have hnm : ω ∉ Ex ∩ BV := fun h ↦ hωE h.1
        rw [Set.indicator_of_notMem hωE, Set.indicator_of_notMem hnm]
    rw [hL_eval]
    calc (∫ ω in Ex, (Ex ∩ BW ∩ FV).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)
        ≤ ∫ ω in Ex, Real.exp (-((j : ℝ) + 4)) *
            (stoppedPowerMultiplier T M f θ To ℓ δ (reverseProcess T M f θ) ω *
              h_test (coupledProcess T M f θ To ℓ δ (reverseProcess T M f θ) To ω)) ∂μ :=
          hind_le
      _ = Real.exp (-((j : ℝ) + 4)) * ∫ ω in Ex,
            stoppedPowerMultiplier T M f θ To ℓ δ (reverseProcess T M f θ) ω *
              h_test (coupledProcess T M f θ To ℓ δ (reverseProcess T M f θ) To ω) ∂μ :=
          integral_const_mul _ _
      _ ≤ Real.exp (-((j : ℝ) + 4)) * ∫ ω in Ex, h_test (reverseProcess T M f To ω) ∂μ :=
          mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le
      _ = Real.exp (-4) * Real.exp (-(j : ℝ)) * μ.real (Ex ∩ BV) := by
          rw [hR_eval, show -((j : ℝ) + 4) = -4 + -(j : ℝ) by ring, Real.exp_add]
  · have hem : Ex = ∅ := by
      ext ω; simp only [Ex, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hωE hωx; exact hx10 (hωx ▸ hωE)
    rw [hem, Set.empty_inter, Set.empty_inter, measureReal_empty]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) measureReal_nonneg

/-- **Lemma `lem:band-contraction-summary` (Eq. `eq:band-contraction-summary`)**:
$(1 - e^{-4}) A_\theta(\ell) \le e^{-4} \sum_{j=1}^\infty e^{-j} A_\theta(\ell + j) +
2 D_{\mathcal{E}_\theta}$. -/
theorem bandContraction_le {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) :
    (1 - Real.exp (-4)) * activeBandMass μ₀ T M f θ To ℓ ℓ ≤
      Real.exp (-4) * ∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) *
        activeBandMass μ₀ T M f θ To ℓ (ℓ + (j : ℝ) + 1) +
        2 * localTVDiscrepancy μ₀ T M f θ To ℓ (activeEvent T M f θ ℓ) := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  let E := activeEvent T M f θ ℓ
  have hVTo_m := measurable_reverseProcess_bc T M f To
  have hWTo_m := measurable_powerCoupledProcess_bc T M f hθTo ℓ
  have hEm : MeasurableSet E := revFiltration_le_bc n M θ _
    (measurableSet_activeEvent_revFiltration T M f θ ℓ)
  let B₀ : Set (Fin n → Bool) := {y | revLogDensity T To f y ∈ Set.Ioc ℓ (ℓ + 1)}
  let Bhi : Set (Fin n → Bool) := {y | ℓ + 1 < revLogDensity T To f y}
  let F_VTo_le : Set (CubePoissonSpace n) :=
    {ω | revLogDensity T To f (reverseProcess T M f To ω) ≤ ℓ + 1}
  have hFV_m : MeasurableSet F_VTo_le := measurableSet_le
    ((Measurable.of_discrete (f := revLogDensity T To f)).comp hVTo_m) measurable_const
  have hBhi_V : MeasurableSet (E ∩ (reverseProcess T M f To) ⁻¹' Bhi) :=
    hEm.inter (hVTo_m (Set.toFinite Bhi).measurableSet)
  have hBhi_W : MeasurableSet (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi) :=
    hEm.inter (hWTo_m (Set.toFinite Bhi).measurableSet)
  have hD0 := abs_measureReal_inter_sub_le_localTVDiscrepancy μ₀ T M f θ To ℓ E B₀
  have hDhi := abs_measureReal_inter_sub_le_localTVDiscrepancy μ₀ T M f θ To ℓ E Bhi
  have hA_le_B0 : activeBandMass μ₀ T M f θ To ℓ ℓ ≤
      μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B₀) +
        localTVDiscrepancy μ₀ T M f θ To ℓ E := by
    have hBV_eq : activeEvent T M f θ ℓ ∩
        {ω | revLogDensity T To f (reverseProcess T M f To ω) ∈ Set.Ioc ℓ (ℓ + 1)} =
        E ∩ (reverseProcess T M f To) ⁻¹' B₀ := rfl
    rw [activeBandMass_def, hBV_eq]; linarith [(abs_le.mp hD0).1]
  have hB0_split : μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B₀) ≤
      μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B₀ ∩ F_VTo_le) +
        μ.real (E ∩ (reverseProcess T M f To) ⁻¹' Bhi ∩
          {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤ ℓ + 1}) := by
    have hsub1 : E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B₀ ⊆
        (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B₀ ∩ F_VTo_le) ∪
          (E ∩ (reverseProcess T M f To) ⁻¹' Bhi ∩
            {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤ ℓ + 1}) := by
      intro ω hω
      by_cases hV : revLogDensity T To f (reverseProcess T M f To ω) ≤ ℓ + 1
      · exact Or.inl ⟨hω, hV⟩
      · exact Or.inr ⟨⟨hω.1, lt_of_not_ge hV⟩, hω.2.2⟩
    exact (measureReal_mono hsub1).trans (measureReal_union_le _ _)
  have hcross0 : μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B₀ ∩ F_VTo_le) ≤
      Real.exp (-4) * activeBandMass μ₀ T M f θ To ℓ ℓ := by
    simpa [B₀, F_VTo_le, E] using band_weighted_crossing μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ 0
  have hswap : μ.real (E ∩ (reverseProcess T M f To) ⁻¹' Bhi ∩
        {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤ ℓ + 1}) ≤
      μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩ F_VTo_le) +
        localTVDiscrepancy μ₀ T M f θ To ℓ E := by
    have hdisjW : Disjoint
        (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩ F_VTo_le)
        (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩
          (reverseProcess T M f To) ⁻¹' Bhi) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦
        have h1' : revLogDensity T To f (reverseProcess T M f To ω) ≤ ℓ + 1 := h1.2
        have h2' : ℓ + 1 < revLogDensity T To f (reverseProcess T M f To ω) := h2.2
        not_lt.mpr h1' h2'
    have hunW : E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi =
        (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩ F_VTo_le) ∪
          (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩
            (reverseProcess T M f To) ⁻¹' Bhi) := by
      ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Bhi, F_VTo_le]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases hV : revLogDensity T To f (reverseProcess T M f To ω) ≤ ℓ + 1
      · exact Or.inl ⟨h, hV⟩
      · exact Or.inr ⟨h, lt_of_not_ge hV⟩
    have hmW2 : MeasurableSet (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩
        (reverseProcess T M f To) ⁻¹' Bhi) :=
      hBhi_W.inter (hVTo_m (Set.toFinite Bhi).measurableSet)
    have hW_eq : μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi) =
        μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩ F_VTo_le) +
          μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩
            (reverseProcess T M f To) ⁻¹' Bhi) := by
      conv_lhs => rw [hunW]
      exact measureReal_union (μ := μ) hdisjW hmW2
    have hdisjV : Disjoint
        (E ∩ (reverseProcess T M f To) ⁻¹' Bhi ∩
          {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤ ℓ + 1})
        (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩
          (reverseProcess T M f To) ⁻¹' Bhi) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦
        have h1' : revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤ ℓ + 1 := h1.2
        have h2' : ℓ + 1 < revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) := h2.1.2
        not_lt.mpr h1' h2'
    have hunV : E ∩ (reverseProcess T M f To) ⁻¹' Bhi =
        (E ∩ (reverseProcess T M f To) ⁻¹' Bhi ∩
          {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤ ℓ + 1}) ∪
        (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩
          (reverseProcess T M f To) ⁻¹' Bhi) := by
      ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Bhi]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left fun h2 ↦ ⟨h2.1.1, h2.2⟩⟩
      by_cases hW : revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤ ℓ + 1
      · exact Or.inl ⟨h, hW⟩
      · exact Or.inr ⟨⟨h.1, lt_of_not_ge hW⟩, h.2⟩
    have hV_eq : μ.real (E ∩ (reverseProcess T M f To) ⁻¹' Bhi) =
        μ.real (E ∩ (reverseProcess T M f To) ⁻¹' Bhi ∩
          {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤ ℓ + 1}) +
          μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩
            (reverseProcess T M f To) ⁻¹' Bhi) := by
      conv_lhs => rw [hunV]
      exact measureReal_union (μ := μ) hdisjV hmW2
    linarith [(abs_le.mp hDhi).1]
  let Fmax := Finset.univ.sup' Finset.univ_nonempty (revLogDensity T To f)
  obtain ⟨N, hN⟩ := exists_nat_ge (max 0 (Fmax - (ℓ + 1)))
  have hF_bd : ∀ y : Fin n → Bool, revLogDensity T To f y ≤ ℓ + 1 + (N : ℝ) := fun y ↦ by
    have h1 : revLogDensity T To f y ≤ Fmax :=
      Finset.le_sup' (revLogDensity T To f) (Finset.mem_univ y)
    have h2 : Fmax - (ℓ + 1) ≤ (N : ℝ) := (le_max_right _ _).trans hN
    linarith
  have hzero_tail : ∀ j : ℕ, N ≤ j →
      activeBandMass μ₀ T M f θ To ℓ (ℓ + (j : ℝ) + 1) = 0 := fun j hj ↦
    activeBandMass_eq_zero_of_bound μ₀ T M hF_bd (by
      have hjN : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      linarith)
  have htsum_eq : (∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) *
      activeBandMass μ₀ T M f θ To ℓ (ℓ + (j : ℝ) + 1)) =
      ∑ j ∈ Finset.range N, Real.exp (-((j : ℝ) + 1)) *
        activeBandMass μ₀ T M f θ To ℓ (ℓ + (j : ℝ) + 1) :=
    tsum_eq_sum fun j hj ↦ by
      have hjN : N ≤ j :=
        Nat.le_of_not_lt fun hlt ↦ hj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
      rw [hzero_tail j hjN, mul_zero]
  have hhi_eq : E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩ F_VTo_le =
      ⋃ j ∈ Finset.range N, (E ∩
        {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ∈
          Set.Ioc (ℓ + ((j + 1 : ℕ) : ℝ)) (ℓ + ((j + 1 : ℕ) : ℝ) + 1)} ∩ F_VTo_le) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Bhi, Set.mem_iUnion,
      Finset.mem_range, Set.mem_Ioc, exists_prop]
    constructor
    · rintro ⟨⟨hωE, hωhi⟩, hωFV⟩
      set v := revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω)
      have hv_bd : v ≤ ℓ + 1 + (N : ℝ) := hF_bd _
      obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, ℓ + (j : ℝ) + 1 < v ∧ v ≤ ℓ + (j : ℝ) + 2 := by
        let k := Nat.floor (v - (ℓ + 1))
        have hpos : 0 < v - (ℓ + 1) := sub_pos.mpr hωhi
        by_cases hint : (k : ℝ) = v - (ℓ + 1)
        · have hk1 : 1 ≤ k := by
            by_contra h0; have hk0 : k = 0 := by omega
            rw [hk0, Nat.cast_zero] at hint; linarith
          have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
          exact ⟨k - 1, by linarith, by linarith⟩
        · have hk_lt := lt_of_le_of_ne (Nat.floor_le hpos.le) hint
          have hlt := Nat.lt_floor_add_one (v - (ℓ + 1))
          exact ⟨k, by linarith, by linarith⟩
      refine ⟨j, ?_, ⟨hωE, ⟨?_, ?_⟩⟩, hωFV⟩
      · by_contra hge; have hjN : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
        linarith
      · push_cast; linarith
      · push_cast; linarith
    · rintro ⟨j, _, ⟨hωE, ⟨h1, _⟩⟩, hωFV⟩
      refine ⟨⟨hωE, ?_⟩, hωFV⟩
      push_cast at h1; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hhi_disj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (fun j ↦ E ∩
      {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ∈
        Set.Ioc (ℓ + ((j + 1 : ℕ) : ℝ)) (ℓ + ((j + 1 : ℕ) : ℝ) + 1)} ∩ F_VTo_le) := by
    intro j₁ _ j₂ _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have h1' : revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤
        ℓ + ((j₁ + 1 : ℕ) : ℝ) + 1 := h1.1.2.2
    have h2' : ℓ + ((j₂ + 1 : ℕ) : ℝ) <
        revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) := h2.1.2.1
    have hcast1 : ((j₁ + 1 : ℕ) : ℝ) = (j₁ : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((j₂ + 1 : ℕ) : ℝ) = (j₂ : ℝ) + 1 := by push_cast; ring
    rw [hcast1] at h1'; rw [hcast2] at h2'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have hj : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      have h1a : ℓ + ((j₁ + 1 : ℕ) : ℝ) <
          revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) := h1.1.2.1
      have h2a : revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ≤
          ℓ + ((j₂ + 1 : ℕ) : ℝ) + 1 := h2.1.2.2
      rw [hcast1] at h1a; rw [hcast2] at h2a
      linarith
  have hhi_meas : ∀ j ∈ Finset.range N, MeasurableSet (E ∩
      {ω | revLogDensity T To f (powerCoupledProcess T M f θ To ℓ To ω) ∈
        Set.Ioc (ℓ + ((j + 1 : ℕ) : ℝ)) (ℓ + ((j + 1 : ℕ) : ℝ) + 1)} ∩ F_VTo_le) := fun j _ ↦
    (hEm.inter (((Measurable.of_discrete (f := revLogDensity T To f)).comp hWTo_m)
      measurableSet_Ioc)).inter hFV_m
  have hcross_hi : μ.real (E ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' Bhi ∩ F_VTo_le) ≤
      Real.exp (-4) * ∑ j ∈ Finset.range N, Real.exp (-((j : ℝ) + 1)) *
        activeBandMass μ₀ T M f θ To ℓ (ℓ + (j : ℝ) + 1) := by
    rw [hhi_eq, measureReal_biUnion_finset hhi_disj hhi_meas, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hbw := band_weighted_crossing μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ (j + 1)
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hbw
    simpa only [E, F_VTo_le, hcast, mul_assoc, add_assoc] using hbw
  rw [htsum_eq]
  linarith

private lemma tendsto_heatFlow_one {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf1 : BooleanFunction.cubeExpect f = 1) (x : Fin n → Bool) :
    Tendsto (fun t : ℝ ↦ heatFlow t f x) atTop (𝓝 1) := by
  have hcont_op : Continuous (fun ρ : ℝ ↦ BooleanFunction.noiseOp ρ f x) := by
    simp_rw [BooleanFunction.noiseOp_def]
    induction (Finset.univ : Finset (Finset (Fin n))) using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert S s hS ih =>
      simp_rw [Finset.sum_insert hS]
      exact (((continuous_pow S.card).mul continuous_const).mul continuous_const).add ih
  have hlim := (hcont_op.tendsto 0).comp
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [BooleanFunction.noiseOp_zero_param, hf1] at hlim
  exact hlim

/-- Integrability of $t \mapsto \mathfrak{A}_t((r, r + 1])$ on $(0, \infty)$ for $r > 0$. -/
theorem integrableOn_logBandMass_Ioi {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf1 : BooleanFunction.cubeExpect f = 1) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t ↦ logBandMass t f (Set.Ioc r (r + 1))) (Set.Ioi 0) volume := by
  have hexp_gt : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have hev_lt : ∀ᶠ t in atTop, ∀ x : Fin n → Bool, heatFlow t f x < Real.exp r :=
    eventually_all.mpr fun x ↦ (tendsto_heatFlow_one hf1 x).eventually (Iio_mem_nhds hexp_gt)
  obtain ⟨Tcut, hTcut⟩ := eventually_atTop.mp hev_lt
  let M : ℝ := max 1 Tcut
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 Tcut)
  have hzero : ∀ t, M ≤ t → logBandMass t f (Set.Ioc r (r + 1)) = 0 := by
    intro t ht
    classical
    rw [logBandMass_apply]
    have ht_cut : Tcut ≤ t := (le_max_right 1 Tcut).trans ht
    have hlt_exp : ∀ x, heatFlow t f x < Real.exp r := hTcut t ht_cut
    have hpos : ∀ x, 0 < heatFlow t f x :=
      heatFlow_pos_of_pos_time hf hf1 (hM0.trans_le ht)
    have hfun : (fun x ↦ if Real.log (heatFlow t f x) ∈ Set.Ioc r (r + 1) then
        heatFlow t f x else 0) = fun _ ↦ 0 := funext fun x ↦ by
      have hnot : Real.log (heatFlow t f x) ∉ Set.Ioc r (r + 1) := fun hmem ↦
        (Real.lt_log_iff_exp_lt (hpos x)).mp hmem.1 |>.not_ge (hlt_exp x).le
      simp [hnot]
    rw [hfun, BooleanFunction.cubeExpect_const]
  have hmeas : Measurable (fun t ↦ logBandMass t f (Set.Ioc r (r + 1))) :=
    measurable_logBandMass f measurableSet_Ioc
  have hIoc_int : IntegrableOn (fun t ↦ logBandMass t f (Set.Ioc r (r + 1)))
      (Set.Ioc 0 M) volume := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (logBandMass_nonneg hf ht.1.le _)]
    exact logBandMass_le_one hf hf1 ht.1.le _
  have hmono : IntegrableOn (fun t ↦ logBandMass t f (Set.Ioc r (r + 1)))
      (Set.Ioi M) volume := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi M)).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioi
    exact (hzero t (le_of_lt ht)).symm
  have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    refine ⟨fun ht ↦ ?_, fun h ↦ h.elim And.left fun h2 ↦ hM0.trans h2⟩
    by_cases h : t ≤ M
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr (lt_of_not_ge h)
  rw [hun]
  exact hIoc_int.union hmono

/-- Averaged profile bound over $\theta \in (1, 2)$ for $r > 2$:
$\int_1^2 \mathfrak{A}_{T - \theta}((r, r + 1]) \, \mathrm{d}\theta \le 32 e / r$. -/
theorem integral_Ioo_one_two_logBandMass_le {n : ℕ} {a T : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = 2 - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hf1 : BooleanFunction.cubeExpect f = 1) {r : ℝ} (hr : 2 < r) :
    (∫ θ in Set.Ioo (1 : ℝ) 2, logBandMass (T - θ) f (Set.Ioc r (r + 1))) ≤
      32 * Real.exp 1 / r := by
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hT2_pos : 0 < T - 2 := by linarith
  have hint_Ioi := integrableOn_logBandMass_Ioi hf hf1 (by linarith : 0 < r)
  have hsub : Set.Ioc (T - 2) (T - 1) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_trans hT2_pos ht.1
  have heq : (∫ θ in Set.Ioo (1 : ℝ) 2, logBandMass (T - θ) f (Set.Ioc r (r + 1))) =
      ∫ t in Set.Ioc (T - 2) (T - 1), logBandMass t f (Set.Ioc r (r + 1)) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_comp_sub_left (fun t ↦ logBandMass t f (Set.Ioc r (r + 1))) T,
      intervalIntegral.integral_of_le (by linarith : T - 2 ≤ T - 1)]
  rw [heq]
  have hle_Ioi : (∫ t in Set.Ioc (T - 2) (T - 1), logBandMass t f (Set.Ioc r (r + 1))) ≤
      ∫ t in Set.Ioi (0 : ℝ), logBandMass t f (Set.Ioc r (r + 1)) :=
    setIntegral_mono_set hint_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ logBandMass_nonneg hf ht.le _)
      (Eventually.of_forall hsub)
  exact hle_Ioi.trans (timeSmoothed_logBandMass_integral_le hf hf1 hr)

/-- Integrability of $\theta \mapsto \mathfrak{A}_{T - \theta}(I)$ on $(1, 2)$. -/
theorem integrableOn_Ioo_one_two_logBandMass {n : ℕ} {a T : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = 2 - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hf1 : BooleanFunction.cubeExpect f = 1) {I : Set ℝ} (hI : MeasurableSet I) :
    IntegrableOn (fun θ ↦ logBandMass (T - θ) f I) (Set.Ioo (1 : ℝ) 2) volume := by
  have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
  have hmeas : Measurable (fun θ ↦ logBandMass (T - θ) f I) :=
    (measurable_logBandMass f hI).comp (measurable_const.sub measurable_id)
  refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hpos : 0 ≤ T - θ := by linarith [hθ.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (logBandMass_nonneg hf hpos I)]
  exact logBandMass_le_one hf hf1 hpos I

end BandContraction

end Papers.arxiv_2608_15515
