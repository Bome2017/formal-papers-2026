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

public import Papers.arxiv_2608_15515.BridgeEnergyBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Localized Total Variation Discrepancy via Bridge Energy

Definition of the localized total variation discrepancy `localTVDiscrepancy` ($D_A$) and proof of
Lemma `lem:discrepancy-summary` (`eq:discrepancy-summary`): for every $A \in \mathcal{F}_\theta$
and $\theta \in [0, T_{\mathrm{o}}]$ with $T_{\mathrm{o}} - \theta \le 1$,
$$D_A \le 3 \kappa_a \Lambda_a \sqrt{\mathcal{S}_A \mathbb{P}(A)}
  + 10 \kappa_a \Lambda_a^2 \mathcal{S}_A,$$
formalized in Lean with standard Lean axioms.

## Main declarations

- `localTVDiscrepancy`: localized total variation discrepancy $D_A$ between $W_{T_{\mathrm{o}}}$
  and $V_{T_{\mathrm{o}}}$ on $A$.
- `localTVDiscrepancy_nonneg`, `abs_measureReal_inter_sub_le_localTVDiscrepancy`,
  `localTVDiscrepancy_le_of_forall`: basic API for $D_A$.
- `localTVDiscrepancy_le`: Lemma `lem:discrepancy-summary` (`eq:discrepancy-summary`).

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 3 and 4.1, Lemma `lem:discrepancy-summary`, Eq.
  `eq:discrepancy-summary`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section LocalizedDiscrepancy

private lemma revFiltration_le_loc (n : ℕ) (M t : ℝ) :
    revFiltration n M t ≤ (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
  revSigma_le n M t

private lemma continuous_sum_univ_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integrable_comp_finite_loc {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) (g : α → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  classical
  have := Fintype.ofFinite α
  exact Integrable.of_bound ((Measurable.of_discrete : Measurable g).comp hX).aestronglyMeasurable
    (∑ x : α, |g x|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (g x)) (Finset.mem_univ (X ω)))

private lemma sqrt_add_le_loc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- Localized total variation discrepancy
$D_A := \sup_{B \subseteq G} |\mathbb{P}(A, W_{T_{\mathrm{o}}} \in B)
- \mathbb{P}(A, V_{T_{\mathrm{o}}} \in B)|$. -/
@[expose] def localTVDiscrepancy {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) (A : Set (CubePoissonSpace n)) : ℝ :=
  sSup { r : ℝ | ∃ B : Set (Fin n → Bool),
    r = |(cubePoissonMeasure μ₀ T M).real
          (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) -
         (cubePoissonMeasure μ₀ T M).real (A ∩ (reverseProcess T M f To) ⁻¹' B)| }

/-- Definitional unfolding of `localTVDiscrepancy`. -/
lemma localTVDiscrepancy_def {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) (A : Set (CubePoissonSpace n)) :
    localTVDiscrepancy μ₀ T M f θ To ℓ A =
      sSup { r : ℝ | ∃ B : Set (Fin n → Bool),
        r = |(cubePoissonMeasure μ₀ T M).real
              (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) -
             (cubePoissonMeasure μ₀ T M).real (A ∩ (reverseProcess T M f To) ⁻¹' B)| } := rfl

private lemma localTVDiscrepancy_bddAbove {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ)
    (A : Set (CubePoissonSpace n)) :
    BddAbove { r : ℝ | ∃ B : Set (Fin n → Bool),
      r = |(cubePoissonMeasure μ₀ T M).real
            (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) -
           (cubePoissonMeasure μ₀ T M).real (A ∩ (reverseProcess T M f To) ⁻¹' B)| } := by
  refine ⟨1, ?_⟩
  rintro r ⟨B, rfl⟩
  have h1 : (cubePoissonMeasure μ₀ T M).real
      (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) ≤ 1 := measureReal_le_one
  have h2 : (cubePoissonMeasure μ₀ T M).real (A ∩ (reverseProcess T M f To) ⁻¹' B) ≤ 1 :=
    measureReal_le_one
  have h1n : 0 ≤ (cubePoissonMeasure μ₀ T M).real
      (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) := measureReal_nonneg
  have h2n : 0 ≤ (cubePoissonMeasure μ₀ T M).real
      (A ∩ (reverseProcess T M f To) ⁻¹' B) := measureReal_nonneg
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma localTVDiscrepancy_nonneg {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ)
    (A : Set (CubePoissonSpace n)) :
    0 ≤ localTVDiscrepancy μ₀ T M f θ To ℓ A :=
  le_csSup (localTVDiscrepancy_bddAbove μ₀ T M f θ To ℓ A) ⟨∅, by simp⟩

lemma abs_measureReal_inter_sub_le_localTVDiscrepancy {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] (T M : ℝ) (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ)
    (A : Set (CubePoissonSpace n)) (B : Set (Fin n → Bool)) :
    |(cubePoissonMeasure μ₀ T M).real
        (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) -
       (cubePoissonMeasure μ₀ T M).real (A ∩ (reverseProcess T M f To) ⁻¹' B)| ≤
      localTVDiscrepancy μ₀ T M f θ To ℓ A :=
  le_csSup (localTVDiscrepancy_bddAbove μ₀ T M f θ To ℓ A) ⟨B, rfl⟩

lemma localTVDiscrepancy_le_of_forall {n : ℕ} (μ₀ : Measure (Fin n → Bool)) (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (θ To ℓ : ℝ) (A : Set (CubePoissonSpace n)) {C : ℝ}
    (hC : 0 ≤ C)
    (hB : ∀ B : Set (Fin n → Bool),
      |(cubePoissonMeasure μ₀ T M).real
          (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) -
         (cubePoissonMeasure μ₀ T M).real (A ∩ (reverseProcess T M f To) ⁻¹' B)| ≤ C) :
    localTVDiscrepancy μ₀ T M f θ To ℓ A ≤ C := by
  rw [localTVDiscrepancy_def]
  refine Real.sSup_le ?_ hC
  rintro r ⟨B, rfl⟩
  exact hB B

private lemma setIntegral_partition_Vtheta {n : ℕ} (μ : Measure (CubePoissonSpace n))
    (T M θ : ℝ) (f : (Fin n → Bool) → ℝ) {A : Set (CubePoissonSpace n)} (hAm : MeasurableSet A)
    (hAx_m : ∀ x, MeasurableSet (A ∩ {ω | reverseProcess T M f θ ω = x}))
    (g : CubePoissonSpace n → ℝ) (hg : Integrable g μ) :
    (∫ ω in A, g ω ∂μ) =
      ∑ x : Fin n → Bool, ∫ ω in A ∩ {ω | reverseProcess T M f θ ω = x}, g ω ∂μ := by
  rw [← integral_indicator hAm]; simp_rw [← integral_indicator (hAx_m _)]
  rw [← integral_finsetSum Finset.univ fun x _ ↦ hg.indicator (hAx_m x)]
  congr 1; ext ω; by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (reverseProcess T M f θ ω)
        (fun x _ hx ↦ Set.indicator_of_notMem
          (fun (h : ω ∈ A ∩ {ω₁ | reverseProcess T M f θ ω₁ = x}) ↦ hx h.2.symm) _)]
    · have hmem : ω ∈ A ∩ {ω₁ | reverseProcess T M f θ ω₁ = reverseProcess T M f θ ω} :=
        ⟨hω, rfl⟩
      exact (Set.indicator_of_mem hmem g).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Set.indicator_of_notMem hω, Finset.sum_eq_zero]
    intro x _
    exact Set.indicator_of_notMem
      (fun (h : ω ∈ A ∩ {ω₁ | reverseProcess T M f θ ω₁ = x}) ↦ hω h.1) _

private lemma integral_prod_univ_partition_Vtheta {n : ℕ} (μ : Measure (CubePoissonSpace n))
    [IsFiniteMeasure μ] (T M θ To : ℝ) (f : (Fin n → Bool) → ℝ)
    {A : Set (CubePoissonSpace n)} (hAm : MeasurableSet A)
    (hAx_m : ∀ x, MeasurableSet (A ∩ {ω | reverseProcess T M f θ ω = x}))
    (F : ℝ × CubePoissonSpace n → ℝ)
    (hF_int : Integrable F ((volume.restrict (Set.Ioc θ To)).prod μ))
    (hF_t : ∀ t ∈ Set.Ioc θ To, Integrable (fun ω ↦ F (t, ω)) μ) :
    (∫ p in Set.univ ×ˢ A, F p ∂((volume.restrict (Set.Ioc θ To)).prod μ)) =
      ∑ x : Fin n → Bool, ∫ t in Set.Ioc θ To,
        ∫ ω in A ∩ {ω | reverseProcess T M f θ ω = x}, F (t, ω) ∂μ := by
  let ν := volume.restrict (Set.Ioc θ To)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hF_restr : Integrable F (ν.prod (μ.restrict A)) := by
    simpa only [← Measure.prod_restrict Set.univ A, Measure.restrict_univ] using
      (hF_int.restrict (s := Set.univ ×ˢ A))
  rw [← Measure.prod_restrict Set.univ A, Measure.restrict_univ, integral_prod F hF_restr]
  have hsum_t : ∀ t ∈ Set.Ioc θ To, (∫ ω in A, F (t, ω) ∂μ) =
      ∑ x : Fin n → Bool, ∫ ω in A ∩ {ω | reverseProcess T M f θ ω = x}, F (t, ω) ∂μ :=
    fun t ht ↦ setIntegral_partition_Vtheta μ T M θ f hAm hAx_m (fun ω ↦ F (t, ω)) (hF_t t ht)
  have hF_int_x : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      Integrable (fun t ↦ ∫ ω in A ∩ {ω | reverseProcess T M f θ ω = x}, F (t, ω) ∂μ) ν := by
    intro x _
    have h_ind : Integrable ((Set.univ ×ˢ (A ∩ {ω | reverseProcess T M f θ ω = x})).indicator F)
        (ν.prod μ) :=
      hF_int.indicator (MeasurableSet.univ.prod (hAx_m x))
    convert h_ind.integral_prod_left using 1
    ext t; rw [← integral_indicator (hAx_m x)]
    congr 1; ext ω
    by_cases hω : ω ∈ A ∩ {ω₁ | reverseProcess T M f θ ω₁ = x}
    · simp [hω]
    · simp [hω]
  rw [setIntegral_congr_fun measurableSet_Ioc hsum_t, integral_finsetSum Finset.univ hF_int_x]

private lemma integrable_stopped_prod_abs_le_sqrt {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (hθTo : θ ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (ℓ : ℝ) (φ : (Fin n → Bool) → ℝ) {A : Set (CubePoissonSpace n)} (hAm : MeasurableSet A)
    {C : ℝ} (hC : 0 ≤ C) (F : ℝ × CubePoissonSpace n → ℝ)
    (hF_int : Integrable F ((volume.restrict (Set.Ioc θ To)).prod (cubePoissonMeasure μ₀ T M)))
    (hF_pt : ∀ p : ℝ × CubePoissonSpace n, p.1 ∈ Set.Ioc θ To →
      |F p| ≤ C *
        ((if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
          Real.sqrt (deltaOfState T θ f ℓ (reverseProcess T M f θ p.2) ^ 2 *
            ∑ i : Fin n, scoreCoord T p.1 f i (reverseProcessPre T M f p.1 p.2) ^ 2)
        else 0) *
        Real.sqrt (bridgeEnergy a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)))) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ To)
    |∫ p in Set.univ ×ˢ A, F p ∂(ν.prod μ)| ≤
      C * Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) *
        Real.sqrt (∫ p in Set.univ ×ˢ A,
          bridgeEnergy a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
            (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ)) := by
  intro μ ν
  let ρ := ν.prod (μ.restrict A)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have h_ae_Ioc : ∀ᵐ p : ℝ × CubePoissonSpace n ∂ρ, p.1 ∈ Set.Ioc θ To := by
    rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × CubePoissonSpace n ↦ p.1 ∈ Set.Ioc θ To)
      (measurable_fst measurableSet_Ioc)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ae_of_all _ fun _ ↦ ht
  let S_term : ℝ × CubePoissonSpace n → ℝ := fun p ↦
    if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
      deltaOfState T θ f ℓ (reverseProcess T M f θ p.2) ^ 2 *
        ∑ i : Fin n, scoreCoord T p.1 f i (reverseProcessPre T M f p.1 p.2) ^ 2
    else 0
  let E_term : ℝ × CubePoissonSpace n → ℝ := fun p ↦
    bridgeEnergy a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
      (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
  let S_fn : ℝ × CubePoissonSpace n → ℝ := fun p ↦
    if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then Real.sqrt (S_term p) else 0
  let E_fn : ℝ × CubePoissonSpace n → ℝ := fun p ↦ Real.sqrt (E_term p)
  have hF_ρ : Integrable F ρ := by
    simpa only [← Measure.prod_restrict Set.univ A, Measure.restrict_univ] using
      (hF_int.restrict (s := Set.univ ×ˢ A))
  have hS_term_ρ : Integrable S_term ρ := by
    simpa only [← Measure.prod_restrict Set.univ A, Measure.restrict_univ] using
      ((integrable_scoreTerm_prod μ₀ ha0 ha1 hT hθTo hf ℓ (M := M)).restrict (s := Set.univ ×ˢ A))
  have hE_term_ρ : Integrable E_term ρ := by
    simpa only [← Measure.prod_restrict Set.univ A, Measure.restrict_univ] using
      ((integrable_bridgeEnergy_prod μ₀ ha0 ha1 hT hθTo le_rfl hf φ ℓ (M := M)).restrict
        (s := Set.univ ×ˢ A))
  have hS_fn_meas : AEStronglyMeasurable S_fn ρ := by
    have h1 : AEStronglyMeasurable (fun p ↦ Real.sqrt (S_term p)) ρ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hS_term_ρ.aestronglyMeasurable
    refine h1.congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [S_fn, S_term]; split_ifs <;> simp
  have hE_fn_meas : AEStronglyMeasurable E_fn ρ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hE_term_ρ.aestronglyMeasurable
  have hS2_eq : (fun p ↦ S_fn p ^ 2) = S_term := by
    ext p; dsimp only [S_fn, S_term]; split_ifs
    · exact Real.sq_sqrt (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    · norm_num
  have hS2_int : Integrable (fun p ↦ S_fn p ^ 2) ρ := hS2_eq ▸ hS_term_ρ
  have hE2_ae : (fun p ↦ E_fn p ^ 2) =ᵐ[ρ] E_term := by
    filter_upwards [h_ae_Ioc] with p hp
    exact Real.sq_sqrt (bridgeEnergy_nonneg ha0 ha1 hT hp.2 hf φ _ _)
  have hE2_int : Integrable (fun p ↦ E_fn p ^ 2) ρ := hE_term_ρ.congr hE2_ae.symm
  have hSE_int : Integrable (fun p ↦ S_fn p * E_fn p) ρ := by
    refine (hS2_int.add hE2_int).mono' (hS_fn_meas.mul hE_fn_meas) (ae_of_all _ fun p ↦ ?_)
    have hS0 : 0 ≤ S_fn p := by dsimp only [S_fn]; split_ifs <;> positivity
    have hE0 : 0 ≤ E_fn p := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hS0 hE0)]
    have h2 : 2 * S_fn p * E_fn p ≤ S_fn p ^ 2 + E_fn p ^ 2 := two_mul_le_add_sq (S_fn p) (E_fn p)
    change S_fn p * E_fn p ≤ S_fn p ^ 2 + E_fn p ^ 2
    nlinarith [mul_nonneg hS0 hE0]
  have hS_eval : (∫ p, S_fn p ^ 2 ∂ρ) = scoreEnergyOn μ₀ T M f θ To ℓ A := by
    rw [hS2_eq, scoreEnergyOn_eq_prod_integral μ₀ ha0 ha1 hT hθTo hf ℓ hAm,
      ← Measure.prod_restrict Set.univ A, Measure.restrict_univ]
  have hE_eval : (∫ p, E_fn p ^ 2 ∂ρ) =
      ∫ p in Set.univ ×ˢ A, E_term p ∂(ν.prod μ) := by
    rw [integral_congr_ae hE2_ae, ← Measure.prod_restrict Set.univ A, Measure.restrict_univ]
  have hcs := integral_mul_le_sqrt_mul_sqrt ρ hS2_int hE2_int hSE_int
  rw [hS_eval, hE_eval] at hcs
  have hF_ae : ∀ᵐ p ∂ρ, |F p| ≤ C * (S_fn p * E_fn p) := by
    filter_upwards [h_ae_Ioc] with p hp
    have hpt := hF_pt p hp
    by_cases hτ : p.1 ≤ revStoppingTime T M f θ To ℓ p.2
    · simpa only [S_fn, S_term, E_fn, E_term, hτ, ↓reduceIte] using hpt
    · simpa only [S_fn, S_term, E_fn, E_term, hτ, ↓reduceIte] using hpt
  calc |∫ p in Set.univ ×ˢ A, F p ∂(ν.prod μ)|
      = ‖∫ p, F p ∂ρ‖ := by
        rw [← Measure.prod_restrict Set.univ A, Measure.restrict_univ, Real.norm_eq_abs]
    _ ≤ ∫ p, |F p| ∂ρ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ ∫ p, C * (S_fn p * E_fn p) ∂ρ :=
        integral_mono_ae hF_ρ.abs (hSE_int.const_mul C) hF_ae
    _ = C * ∫ p, S_fn p * E_fn p ∂ρ := integral_const_mul C _
    _ ≤ C * (Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) *
          Real.sqrt (∫ p in Set.univ ×ˢ A, E_term p ∂(ν.prod μ))) :=
        mul_le_mul_of_nonneg_left hcs hC
    _ = C * Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) *
          Real.sqrt (∫ p in Set.univ ×ˢ A, E_term p ∂(ν.prod μ)) := by ring

private lemma duhamelSqVal_hasDerivAt_psiA {n : ℕ} {a To T θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (p : (Fin n → Bool) × (Fin n → Bool)) {t : ℝ}
    (ht : t ∈ Set.Icc θ To) :
    HasDerivAt (fun s ↦ duhamelSqVal a To T s f φ p.1 p.2)
      (-(syncJointGen T t f (duhamelSqVal a To T t f φ) p.1 p.2) +
        2 * psiAComponent a To T t f φ p.1 p.2) t := by
  have hd := hasDerivAt_duhamelSqVal ha0 ha1 hT ht.2 hf φ p.1 p.2
  simpa only [psiAComponent_def, mul_assoc] using hd

private lemma duhamelSqVal_deriv_contOn {n : ℕ} {a To T θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    ContinuousOn (fun t ↦ -(syncJointGen T t f (duhamelSqVal a To T t f φ) p.1 p.2) +
      2 * psiAComponent a To T t f φ p.1 p.2) (Set.Icc θ To) := by
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hU2c := continuous_duhamelSqVal_subtype ha0 ha1 hT le_rfl hf φ (θ := θ) (b := To)
  refine ContinuousOn.add (ContinuousOn.neg (continuousOn_iff_continuous_domRestrict.mpr ?_))
    ((psiAComponent_cont_Icc ha0 ha1 hT le_rfl hf φ p).const_mul 2)
  simp only [syncJointGen_def]
  exact continuous_const.mul (continuous_sum_univ_loc Finset.univ _ fun i _ ↦
    (continuous_edgeRatio_subtype hToT.le hf i p.1).mul
      ((hU2c (flipCoord p.1 i) (flipCoord p.2 i)).sub (hU2c p.1 p.2)))

private lemma psiA_dynkin_atom {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) (φ : (Fin n → Bool) → ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A)
    (hP_int_t : ∀ t ∈ Set.Ioc θ To, Integrable (fun ω ↦
      psiAComponent a To T t f φ (reverseProcessPre T M f t ω)
        (powerCoupledProcessPre T M f θ To ℓ t ω)) (cubePoissonMeasure μ₀ T M))
    (hB_int_t : ∀ t ∈ Set.Ioc θ To, Integrable (fun ω ↦
      if t ≤ revStoppingTime T M f θ To ℓ ω then
        perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
          (duhamelSqVal a To T t f φ) (reverseProcessPre T M f t ω)
          (powerCoupledProcessPre T M f θ To ℓ t ω)
      else 0) (cubePoissonMeasure μ₀ T M))
    (hP_int_prod : Integrable (fun p : ℝ × CubePoissonSpace n ↦
      psiAComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2))
      ((volume.restrict (Set.Ioc θ To)).prod (cubePoissonMeasure μ₀ T M)))
    (hB_int_prod : Integrable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
        perturbGen T p.1 f (deltaOfState T θ f ℓ (reverseProcess T M f θ p.2))
          (duhamelSqVal a To T p.1 f φ) (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
      else 0) ((volume.restrict (Set.Ioc θ To)).prod (cubePoissonMeasure μ₀ T M)))
    (x : Fin n → Bool) :
    let μ := cubePoissonMeasure μ₀ T M
    let Ax := A ∩ {ω | reverseProcess T M f θ ω = x}
    2 * (∫ t in Set.Ioc θ To, ∫ ω in Ax,
      psiAComponent a To T t f φ (reverseProcessPre T M f t ω)
        (powerCoupledProcessPre T M f θ To ℓ t ω) ∂μ) =
      ∫ ω in Ax,
        (duhamelSqVal a To T To f φ (reverseProcess T M f To ω)
          (powerCoupledProcess T M f θ To ℓ To ω) -
         duhamelSqVal a To T θ f φ (reverseProcess T M f θ ω)
          (reverseProcess T M f θ ω)) ∂μ -
      ∫ t in Set.Ioc θ To, ∫ ω in Ax,
        (if t ≤ revStoppingTime T M f θ To ℓ ω then
          perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
            (duhamelSqVal a To T t f φ) (reverseProcessPre T M f t ω)
            (powerCoupledProcessPre T M f θ To ℓ t ω)
        else 0) ∂μ := by
  classical
  intro μ Ax
  let ν := volume.restrict (Set.Ioc θ To)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hAx_meas : MeasurableSet[revFiltration n M θ] Ax :=
    hA.inter ((measurable_reverseProcess_revFiltration T M f θ) (measurableSet_singleton x))
  have hAx_m : MeasurableSet Ax := revFiltration_le_loc n M θ _ hAx_meas
  let δ := deltaOfState T θ f ℓ x
  let U2 : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ :=
    fun s q ↦ duhamelSqVal a To T s f φ q.1 q.2
  let U2' : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ :=
    fun t q ↦ -(syncJointGen T t f (duhamelSqVal a To T t f φ) q.1 q.2) +
      2 * psiAComponent a To T t f φ q.1 q.2
  have hdyn := dynkin_coupledPairProcess μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ
    (deltaOfState_nonneg T θ f ℓ x) (deltaOfState_lt_one T θ f ℓ x)
    (reverseProcess T M f θ) (measurable_reverseProcess_revFiltration T M f θ)
    (fun _ ↦ θ) (fun _ ↦ To) (fun _ ↦ ⟨le_rfl, hθTo, le_rfl⟩)
    measurable_const measurable_const (fun _ _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
    (Ax.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hAx_m)
    ⟨1, fun ω ↦ by by_cases hω : ω ∈ Ax <;> simp [hω]⟩
    (fun i s z ω hs _ _ _ ↦ by
      by_cases hω : ω ∈ Ax
      · simp [hω, (mem_of_revFiltration_insertPt hs.1 hAx_meas i z ω).mpr hω]
      · have hω' : (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ∉ Ax :=
          fun h ↦ hω ((mem_of_revFiltration_insertPt hs.1 hAx_meas i z ω).mp h)
        simp [hω, hω'])
    U2 U2' (duhamelSqVal_hasDerivAt_psiA ha0 ha1 hT hf φ)
    (duhamelSqVal_deriv_contOn ha0 ha1 hT hf φ)
  have hL : (∫ ω, Ax.indicator (fun _ ↦ (1 : ℝ)) ω *
      (U2 To (coupledPairProcess T M f θ To ℓ δ (reverseProcess T M f θ) To ω) -
       U2 θ (coupledPairProcess T M f θ To ℓ δ (reverseProcess T M f θ) θ ω)) ∂μ) =
      ∫ ω in Ax,
        (duhamelSqVal a To T To f φ (reverseProcess T M f To ω)
          (powerCoupledProcess T M f θ To ℓ To ω) -
         duhamelSqVal a To T θ f φ (reverseProcess T M f θ ω)
          (reverseProcess T M f θ ω)) ∂μ := by
    rw [← integral_indicator hAx_m]; congr 1; ext ω; by_cases hω : ω ∈ Ax
    · simp only [Set.indicator_of_mem hω, one_mul, U2]
      rw [coupledPairProcess_fst T M f hθTo, coupledPairProcess_theta,
        powerCoupledProcess_def, powerCoupledPairProcess_def, hω.2]
    · simp [hω]
  have h_eq_t : ∀ t ∈ Set.Ioc θ To, (∫ ω, (if θ < t ∧ t ≤ To then
      Ax.indicator (fun _ ↦ (1 : ℝ)) ω *
        (U2' t (coupledPairProcessPre T M f θ To ℓ δ (reverseProcess T M f θ) t ω) +
          jointGen T t f δ (decide (t ≤ revStoppingTime T M f θ To ℓ ω))
            (fun u v ↦ U2 t (u, v)) (reverseProcessPre T M f t ω)
            (coupledProcessPre T M f θ To ℓ δ (reverseProcess T M f θ) t ω))
      else 0) ∂μ) =
      2 * (∫ ω in Ax,
        psiAComponent a To T t f φ (reverseProcessPre T M f t ω)
          (powerCoupledProcessPre T M f θ To ℓ t ω) ∂μ) +
      ∫ ω in Ax,
        (if t ≤ revStoppingTime T M f θ To ℓ ω then
          perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
            (duhamelSqVal a To T t f φ) (reverseProcessPre T M f t ω)
            (powerCoupledProcessPre T M f θ To ℓ t ω)
        else 0) ∂μ := fun t ht ↦ by
    rw [← integral_const_mul 2, ← integral_add ((hP_int_t t ht).integrableOn.const_mul 2)
      (hB_int_t t ht).integrableOn, ← integral_indicator hAx_m]
    congr 1; ext ω; by_cases hω : ω ∈ Ax
    · simp only [Set.indicator_of_mem hω, ht.1, ht.2, and_self, ↓reduceIte, one_mul]
      have h_pair : coupledPairProcessPre T M f θ To ℓ δ (reverseProcess T M f θ) t ω =
          powerCoupledPairProcessPre T M f θ To ℓ t ω := by
        rw [powerCoupledPairProcessPre_def, hω.2]
      have h_w : coupledProcessPre T M f θ To ℓ δ (reverseProcess T M f θ) t ω =
          powerCoupledProcessPre T M f θ To ℓ t ω := by
        rw [powerCoupledProcessPre_def, ← h_pair]
      rw [h_w, jointGen_def]
      have hU2_eq : (fun u v ↦ U2 t (u, v)) = duhamelSqVal a To T t f φ := rfl
      rw [hU2_eq]
      dsimp only [U2']
      rw [h_pair, ← powerCoupledProcessPre_def, powerCoupledPairProcessPre_fst T M f ht.1, hω.2]
      by_cases hτ : t ≤ revStoppingTime T M f θ To ℓ ω
      · simp only [hτ, decide_true, ↓reduceIte]; ring
      · simp only [hτ, decide_false, Bool.false_eq_true, ↓reduceIte]; ring
    · simp [hω]
  have h1 : Integrable (fun t ↦ ∫ ω in Ax,
      psiAComponent a To T t f φ (reverseProcessPre T M f t ω)
        (powerCoupledProcessPre T M f θ To ℓ t ω) ∂μ) ν := by
    have h_ind := hP_int_prod.indicator (MeasurableSet.univ.prod hAx_m)
    convert h_ind.integral_prod_left using 1
    ext t; rw [← integral_indicator hAx_m]; congr 1; ext ω
    by_cases hω : ω ∈ Ax <;> simp [hω]
  have h2 : Integrable (fun t ↦ ∫ ω in Ax,
      (if t ≤ revStoppingTime T M f θ To ℓ ω then
        perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
          (duhamelSqVal a To T t f φ) (reverseProcessPre T M f t ω)
          (powerCoupledProcessPre T M f θ To ℓ t ω)
      else 0) ∂μ) ν := by
    have h_ind := hB_int_prod.indicator (MeasurableSet.univ.prod hAx_m)
    convert h_ind.integral_prod_left using 1
    ext t; rw [← integral_indicator hAx_m]; congr 1; ext ω
    by_cases hω : ω ∈ Ax <;> simp [hω]
  have hR : (∫ t in Set.Ioc θ To, ∫ ω, (if θ < t ∧ t ≤ To then
      Ax.indicator (fun _ ↦ (1 : ℝ)) ω *
        (U2' t (coupledPairProcessPre T M f θ To ℓ δ (reverseProcess T M f θ) t ω) +
          jointGen T t f δ (decide (t ≤ revStoppingTime T M f θ To ℓ ω))
            (fun u v ↦ U2 t (u, v)) (reverseProcessPre T M f t ω)
            (coupledProcessPre T M f θ To ℓ δ (reverseProcess T M f θ) t ω))
      else 0) ∂μ) =
      2 * (∫ t in Set.Ioc θ To, ∫ ω in Ax,
        psiAComponent a To T t f φ (reverseProcessPre T M f t ω)
          (powerCoupledProcessPre T M f θ To ℓ t ω) ∂μ) +
      ∫ t in Set.Ioc θ To, ∫ ω in Ax,
        (if t ≤ revStoppingTime T M f θ To ℓ ω then
          perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
            (duhamelSqVal a To T t f φ) (reverseProcessPre T M f t ω)
            (powerCoupledProcessPre T M f θ To ℓ t ω)
        else 0) ∂μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc h_eq_t, integral_add (h1.const_mul 2) h2,
      integral_const_mul]
  rw [hL, hR] at hdyn
  linarith

private lemma integrable_psiAComponent_slice {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (θ : ℝ) (f : (Fin n → Bool) → ℝ)
    (ℓ : ℝ) (φ : (Fin n → Bool) → ℝ) (hθTo : θ ≤ To) (t : ℝ) :
    Integrable (fun ω ↦ psiAComponent a To T t f φ (reverseProcessPre T M f t ω)
      (powerCoupledProcessPre T M f θ To ℓ t ω)) (cubePoissonMeasure μ₀ T M) :=
  integrable_comp_finite_loc (cubePoissonMeasure μ₀ T M)
    (((measurable_reverseProcessPre T M f).comp (measurable_const.prodMk measurable_id)).prodMk
      ((measurable_powerCoupledProcessPre T M f hθTo ℓ).comp
        (measurable_const.prodMk measurable_id)))
    (fun q ↦ psiAComponent a To T t f φ q.1 q.2)

private lemma integrable_stopped_perturbGen_duhamelSqVal_slice {n : ℕ}
    (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀] {a To T M : ℝ}
    {θ : ℝ} (hθTo : θ ≤ To) (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (φ : (Fin n → Bool) → ℝ) (t : ℝ) :
    Integrable (fun ω ↦ if t ≤ revStoppingTime T M f θ To ℓ ω then
      perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
        (duhamelSqVal a To T t f φ) (reverseProcessPre T M f t ω)
        (powerCoupledProcessPre T M f θ To ℓ t ω) else 0) (cubePoissonMeasure μ₀ T M) := by
  have hVθ_m : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revFiltration_le_loc n M θ) le_rfl
  have hVlt := (measurable_reverseProcessPre T M f).comp
    ((measurable_const (a := t)).prodMk measurable_id)
  have hWlt := (measurable_powerCoupledProcessPre T M f hθTo ℓ).comp
    ((measurable_const (a := t)).prodMk measurable_id)
  have hbase := integrable_comp_finite_loc (cubePoissonMeasure μ₀ T M)
    (hVθ_m.prodMk (hVlt.prodMk hWlt))
    (fun q ↦ perturbGen T t f (deltaOfState T θ f ℓ q.1) (duhamelSqVal a To T t f φ) q.2.1 q.2.2)
  exact (hbase.indicator (measurableSet_le (measurable_const (a := t))
    (measurable_revStoppingTime T M f hθTo ℓ))).congr (ae_of_all _ fun ω ↦ by
      dsimp only [Function.comp_apply, id_eq]
      by_cases hτ : t ≤ revStoppingTime T M f θ To ℓ ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | t ≤ revStoppingTime T M f θ To ℓ ω} from hτ),
          ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | t ≤ revStoppingTime T M f θ To ℓ ω} from hτ),
          ite_eq_right_iff.mpr fun h ↦ absurd h hτ])

private lemma integrable_duhamelSqVal_diff {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M θ : ℝ} (hθTo : θ ≤ To)
    (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (φ : (Fin n → Bool) → ℝ) :
    Integrable (fun ω ↦
      duhamelSqVal a To T To f φ (reverseProcess T M f To ω)
        (powerCoupledProcess T M f θ To ℓ To ω) -
      duhamelSqVal a To T θ f φ (reverseProcess T M f θ ω)
        (reverseProcess T M f θ ω)) (cubePoissonMeasure μ₀ T M) := by
  have hVθ_m : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revFiltration_le_loc n M θ) le_rfl
  have hVTo_m : Measurable (reverseProcess T M f To) :=
    (measurable_reverseProcess_revFiltration T M f To).mono (revFiltration_le_loc n M To) le_rfl
  have hWTo_m : Measurable (powerCoupledProcess T M f θ To ℓ To) :=
    (measurable_powerCoupledProcess_revFiltration T M f hθTo le_rfl ℓ).mono
      (revFiltration_le_loc n M To) le_rfl
  exact (integrable_comp_finite_loc (cubePoissonMeasure μ₀ T M) (hVTo_m.prodMk hWTo_m)
    (fun q ↦ duhamelSqVal a To T To f φ q.1 q.2)).sub
    (integrable_comp_finite_loc (cubePoissonMeasure μ₀ T M) (hVθ_m.prodMk hVθ_m)
      (fun q ↦ duhamelSqVal a To T θ f φ q.1 q.2))

private lemma psiA_dynkin_eq {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) (φ : (Fin n → Bool) → ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ To)
    2 * (∫ p in Set.univ ×ˢ A,
        psiAComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ)) =
      (∫ ω in A,
        (duhamelSqVal a To T To f φ (reverseProcess T M f To ω)
          (powerCoupledProcess T M f θ To ℓ To ω) -
         duhamelSqVal a To T θ f φ (reverseProcess T M f θ ω)
          (reverseProcess T M f θ ω)) ∂μ) -
      ∫ p in Set.univ ×ˢ A,
        (if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
          perturbGen T p.1 f (deltaOfState T θ f ℓ (reverseProcess T M f θ p.2))
            (duhamelSqVal a To T p.1 f φ) (reverseProcessPre T M f p.1 p.2)
            (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
        else 0) ∂(ν.prod μ) := by
  classical
  intro μ ν
  have hAm := revFiltration_le_loc n M θ A hA
  have hAx_m : ∀ x, MeasurableSet (A ∩ {ω | reverseProcess T M f θ ω = x}) := fun x ↦
    revFiltration_le_loc n M θ _
      (hA.inter ((measurable_reverseProcess_revFiltration T M f θ) (measurableSet_singleton x)))
  have hP_int_prod := integrable_psiAComponent_prod μ₀ ha0 ha1 hT hθTo le_rfl hf φ ℓ (M := M)
  have hB_int_prod := integrable_perturbGen_duhamelSqVal_prod μ₀ ha0 ha1 hT hθTo le_rfl hf φ ℓ
    (M := M)
  have hP_int_t : ∀ t ∈ Set.Ioc θ To, Integrable (fun ω ↦
      psiAComponent a To T t f φ (reverseProcessPre T M f t ω)
        (powerCoupledProcessPre T M f θ To ℓ t ω)) (cubePoissonMeasure μ₀ T M) :=
    fun t _ ↦ integrable_psiAComponent_slice μ₀ θ f ℓ φ hθTo t
  have hB_int_t : ∀ t ∈ Set.Ioc θ To, Integrable (fun ω ↦
      if t ≤ revStoppingTime T M f θ To ℓ ω then
        perturbGen T t f (deltaOfState T θ f ℓ (reverseProcess T M f θ ω))
          (duhamelSqVal a To T t f φ) (reverseProcessPre T M f t ω)
          (powerCoupledProcessPre T M f θ To ℓ t ω)
      else 0) (cubePoissonMeasure μ₀ T M) :=
    fun t _ ↦ integrable_stopped_perturbGen_duhamelSqVal_slice μ₀ hθTo f ℓ φ t
  have hP_part := integral_prod_univ_partition_Vtheta (cubePoissonMeasure μ₀ T M) T M θ To f hAm
    hAx_m (fun p ↦ psiAComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
      (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)) hP_int_prod hP_int_t
  have hB_part := integral_prod_univ_partition_Vtheta (cubePoissonMeasure μ₀ T M) T M θ To f hAm
    hAx_m (fun p ↦ if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
      perturbGen T p.1 f (deltaOfState T θ f ℓ (reverseProcess T M f θ p.2))
        (duhamelSqVal a To T p.1 f φ) (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) else 0) hB_int_prod hB_int_t
  have hU_int := integrable_duhamelSqVal_diff μ₀ (a := a) (To := To) (T := T) (M := M) hθTo f ℓ φ
  have hU_part := setIntegral_partition_Vtheta (cubePoissonMeasure μ₀ T M) T M θ f hAm hAx_m _
    hU_int
  rw [hP_part, hU_part, hB_part, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦
    psiA_dynkin_atom μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ φ hA hP_int_t hB_int_t hP_int_prod
      hB_int_prod x

private lemma psiA_dynkin_le {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ z, φ z = 0 ∨ φ z = 1) {A : Set (CubePoissonSpace n)}
    (hA : MeasurableSet[revFiltration n M θ] A) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ To)
    ∫ p in Set.univ ×ˢ A,
        psiAComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ) ≤
      (1 / 2 : ℝ) * μ.real A +
        2 * Real.sqrt (2 * kappa a) * lambdaConst a *
          Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) *
          Real.sqrt (∫ p in Set.univ ×ˢ A,
            bridgeEnergy a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
              (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ)) := by
  classical
  intro μ ν
  have hAm := revFiltration_le_loc n M θ A hA
  have hL0 : 0 ≤ lambdaConst a := by linarith [one_le_lambdaConst ha0 ha1]
  have hk0 : 0 ≤ kappa a := by linarith [one_lt_kappa ha0 ha1]
  have h_eq_global := psiA_dynkin_eq μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ φ hA
  have hU_int := integrable_duhamelSqVal_diff μ₀ (a := a) (To := To) (T := T) (M := M) hθTo f ℓ φ
  have hU_bdd : (∫ ω in A,
      (duhamelSqVal a To T To f φ (reverseProcess T M f To ω)
        (powerCoupledProcess T M f θ To ℓ To ω) -
       duhamelSqVal a To T θ f φ (reverseProcess T M f θ ω)
        (reverseProcess T M f θ ω)) ∂μ) ≤ μ.real A := by
    calc (∫ ω in A,
          (duhamelSqVal a To T To f φ (reverseProcess T M f To ω)
            (powerCoupledProcess T M f θ To ℓ To ω) -
           duhamelSqVal a To T θ f φ (reverseProcess T M f θ ω)
            (reverseProcess T M f θ ω)) ∂μ)
        ≤ ∫ _ in A, (1 : ℝ) ∂μ := by
          refine setIntegral_mono_on hU_int.integrableOn (integrable_const _).integrableOn hAm
            fun ω _ ↦ ?_
          have h1 := duhamelSqVal_mem_Icc ha0 ha1 hT le_rfl hf hφ (reverseProcess T M f To ω)
            (powerCoupledProcess T M f θ To ℓ To ω)
          have h2 := duhamelSqVal_mem_Icc ha0 ha1 hT hθTo hf hφ (reverseProcess T M f θ ω)
            (reverseProcess T M f θ ω)
          linarith [h1.2, h2.1]
      _ = μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_one]
  let B_stop : ℝ × CubePoissonSpace n → ℝ := fun p ↦
    if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
      perturbGen T p.1 f (deltaOfState T θ f ℓ (reverseProcess T M f θ p.2))
        (duhamelSqVal a To T p.1 f φ) (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
    else 0
  have hB_cs := integrable_stopped_prod_abs_le_sqrt μ₀ ha0 ha1 hT hθTo hf ℓ φ hAm
    (by positivity : 0 ≤ 4 * Real.sqrt (2 * kappa a) * lambdaConst a) B_stop
    (integrable_perturbGen_duhamelSqVal_prod μ₀ ha0 ha1 hT hθTo le_rfl hf φ ℓ (M := M))
    (fun p hp ↦ by
      dsimp only [B_stop]; by_cases hτ : p.1 ≤ revStoppingTime T M f θ To ℓ p.2
      · simp only [hτ, ↓reduceIte]
        have hb := abs_perturbGen_duhamelSqVal_le ha0 ha1 hT hp.2 hf
          (deltaOfState_nonneg T θ f ℓ (reverseProcess T M f θ p.2))
          (deltaOfState_lt_one T θ f ℓ (reverseProcess T M f θ p.2)) hφ
          (reverseProcessPre T M f p.1 p.2) (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
        rw [Real.norm_eq_abs] at hb
        exact hb.trans_eq (by ring)
      · simp [hτ])
  have hB_neg : -(∫ p in Set.univ ×ˢ A, B_stop p ∂(ν.prod μ)) ≤
      4 * Real.sqrt (2 * kappa a) * lambdaConst a *
        Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) *
        Real.sqrt (∫ p in Set.univ ×ˢ A,
          bridgeEnergy a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
            (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ)) :=
    (neg_le_abs _).trans hB_cs
  change 2 * _ = _ - ∫ p in Set.univ ×ˢ A, B_stop p ∂(ν.prod μ) at h_eq_global
  linarith

/-- **Lemma `lem:discrepancy-summary` (Eq. `eq:discrepancy-summary`)**: for every
$A \in \mathcal{F}_\theta$ and $\theta \in [0, T_{\mathrm{o}}]$ with
$T_{\mathrm{o}} - \theta \le 1$,
$$D_A \le 3 \kappa_a \Lambda_a \sqrt{\mathcal{S}_A \mathbb{P}(A)}
  + 10 \kappa_a \Lambda_a^2 \mathcal{S}_A.$$ -/
theorem localTVDiscrepancy_le {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hθ1 : To - θ ≤ 1) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A) :
    localTVDiscrepancy μ₀ T M f θ To ℓ A ≤
      3 * kappa a * lambdaConst a *
          Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A * (cubePoissonMeasure μ₀ T M).real A) +
        10 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  let ν := volume.restrict (Set.Ioc θ To)
  have hAm := revFiltration_le_loc n M θ A hA
  have hk1 := one_lt_kappa ha0 ha1
  have hk0 : 0 < kappa a := zero_lt_one.trans hk1
  have hL0 : 0 < lambdaConst a := zero_lt_one.trans_le (one_le_lambdaConst ha0 ha1)
  have hS0 : 0 ≤ scoreEnergyOn μ₀ T M f θ To ℓ A := scoreEnergyOn_nonneg μ₀ T M f θ To ℓ A
  have hP0 : 0 ≤ μ.real A := measureReal_nonneg
  refine localTVDiscrepancy_le_of_forall μ₀ T M f θ To ℓ A (by positivity) fun B ↦ ?_
  let φ : (Fin n → Bool) → ℝ := fun z ↦ if z ∈ B then 1 else 0
  have hφ : ∀ z, φ z = 0 ∨ φ z = 1 := fun z ↦ by dsimp [φ]; split_ifs <;> simp
  have hVTo_m : Measurable (reverseProcess T M f To) :=
    (measurable_reverseProcess_revFiltration T M f To).mono (revFiltration_le_loc n M To) le_rfl
  have hWTo_m : Measurable (powerCoupledProcess T M f θ To ℓ To) :=
    (measurable_powerCoupledProcess_revFiltration T M f hθTo le_rfl ℓ).mono
      (revFiltration_le_loc n M To) le_rfl
  have hBm : MeasurableSet B := (Set.toFinite B).measurableSet
  have h_meas_diff :
      μ.real (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) -
        μ.real (A ∩ (reverseProcess T M f To) ⁻¹' B) =
      ∫ ω in A, (φ (powerCoupledProcess T M f θ To ℓ To ω) -
        φ (reverseProcess T M f To ω)) ∂μ := by
    have hW_eq : μ.real (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) =
        ∫ ω in A, φ (powerCoupledProcess T M f θ To ℓ To ω) ∂μ := by
      rw [← integral_indicator hAm,
        show μ.real (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) =
          ∫ ω, (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
          rw [integral_indicator_const (1 : ℝ) (hAm.inter (hWTo_m hBm)), smul_eq_mul, mul_one]]
      congr 1; ext ω
      by_cases hωA : ω ∈ A <;> by_cases hωB : powerCoupledProcess T M f θ To ℓ To ω ∈ B
      · simp [hωA, hωB, φ]
      · simp [hωA, hωB, φ]
      · simp [hωA, hωB]
      · simp [hωA, hωB]
    have hV_eq : μ.real (A ∩ (reverseProcess T M f To) ⁻¹' B) =
        ∫ ω in A, φ (reverseProcess T M f To ω) ∂μ := by
      rw [← integral_indicator hAm,
        show μ.real (A ∩ (reverseProcess T M f To) ⁻¹' B) =
          ∫ ω, (A ∩ (reverseProcess T M f To) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
          rw [integral_indicator_const (1 : ℝ) (hAm.inter (hVTo_m hBm)), smul_eq_mul, mul_one]]
      congr 1; ext ω; by_cases hωA : ω ∈ A <;> by_cases hωB : reverseProcess T M f To ω ∈ B
      · simp [hωA, hωB, φ]
      · simp [hωA, hωB, φ]
      · simp [hωA, hωB]
      · simp [hωA, hωB]
    rw [hW_eq, hV_eq, ← integral_sub
      (integrable_comp_finite_loc μ hWTo_m φ).integrableOn
      (integrable_comp_finite_loc μ hVTo_m φ).integrableOn]
  have hduh := localized_duhamel_identity μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ φ hA
  let B_val : ℝ × CubePoissonSpace n → ℝ := fun p ↦
    if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
      perturbGen T p.1 f (deltaOfState T θ f ℓ (reverseProcess T M f θ p.2))
        (duhamelVal a To T p.1 f φ) (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
    else 0
  have hB_int := integrable_perturbGen_duhamelVal_prod μ₀ ha0 ha1 hT hθTo le_rfl hf φ ℓ (M := M)
  have h_prod_eq : (∫ t in Set.Ioc θ To, ∫ ω in A, B_val (t, ω) ∂μ) =
      ∫ p in Set.univ ×ˢ A, B_val p ∂(ν.prod μ) := by
    have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hB_restr : Integrable B_val (ν.prod (μ.restrict A)) := by
      simpa only [← Measure.prod_restrict Set.univ A, Measure.restrict_univ] using
        (hB_int.restrict (s := Set.univ ×ˢ A))
    rw [← Measure.prod_restrict Set.univ A, Measure.restrict_univ, integral_prod B_val hB_restr]
  have h_cs_duh := integrable_stopped_prod_abs_le_sqrt μ₀ ha0 ha1 hT hθTo hf ℓ φ hAm
    (by positivity : 0 ≤ 2 * Real.sqrt (2 * kappa a) * lambdaConst a) B_val hB_int
    (fun p hp ↦ by
      dsimp only [B_val]; by_cases hτ : p.1 ≤ revStoppingTime T M f θ To ℓ p.2
      · simp only [hτ, ↓reduceIte]
        have hb := abs_perturbGen_duhamelVal_le ha0 ha1 hT hp.2 hf
          (deltaOfState_nonneg T θ f ℓ (reverseProcess T M f θ p.2))
          (deltaOfState_lt_one T θ f ℓ (reverseProcess T M f θ p.2)) φ
          (reverseProcessPre T M f p.1 p.2) (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
        rw [Real.norm_eq_abs] at hb
        exact hb.trans_eq (by ring)
      · simp [hτ])
  let ΨA := ∫ p in Set.univ ×ˢ A,
    psiAComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
      (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ)
  let Γfn : ℝ × CubePoissonSpace n → ℝ := fun p ↦
    bridgeEnergy a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
      (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
  let Y := ∫ p in Set.univ ×ˢ A, Γfn p ∂(ν.prod μ)
  have hΓ_int := integrable_bridgeEnergy_prod μ₀ ha0 ha1 hT hθTo le_rfl hf φ ℓ (M := M)
  have hP_int := integrable_psiAComponent_prod μ₀ ha0 ha1 hT hθTo le_rfl hf φ ℓ (M := M)
  have hψB_int : Integrable (fun p : ℝ × CubePoissonSpace n ↦
      psiBComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)) (ν.prod μ) := by
    have heq : (fun p : ℝ × CubePoissonSpace n ↦
        psiBComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)) = fun p ↦
        Γfn p - psiAComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) := by
      ext p; linarith [bridgeEnergy_eq_psiA_add_psiB a To T p.1 f φ
        (reverseProcessPre T M f p.1 p.2) (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)]
    rw [heq]; exact hΓ_int.sub hP_int
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have h_ae_Ioc : ∀ᵐ p : ℝ × CubePoissonSpace n ∂(ν.prod μ), p.1 ∈ Set.Ioc θ To := by
    rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × CubePoissonSpace n ↦ p.1 ∈ Set.Ioc θ To)
      (measurable_fst measurableSet_Ioc)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ae_of_all _ fun _ ↦ ht
  have hΨB_le : (∫ p in Set.univ ×ˢ A,
      psiBComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ)) ≤
      (kappa a / 4) * μ.real A := by
    let ρ := ν.prod (μ.restrict A)
    have h_ae_pt : ∀ᵐ p : ℝ × CubePoissonSpace n ∂ρ,
        psiBComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ≤ kappa a / 4 := by
      have h_ae_ρ : ∀ᵐ p : ℝ × CubePoissonSpace n ∂ρ, p.1 ∈ Set.Ioc θ To := by
        rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × CubePoissonSpace n ↦ p.1 ∈ Set.Ioc θ To)
          (measurable_fst measurableSet_Ioc)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact ae_of_all _ fun _ ↦ ht
      filter_upwards [h_ae_ρ] with p hp
      exact bridgeEnergy_b_part_le ha0 ha1 hT hp.2 hf hφ _ _
    have hψB_ρ : Integrable (fun p : ℝ × CubePoissonSpace n ↦
        psiBComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)) ρ := by
      simpa only [← Measure.prod_restrict Set.univ A, Measure.restrict_univ] using
        (hψB_int.restrict (s := Set.univ ×ˢ A))
    have h_vol : ρ.real Set.univ ≤ μ.real A := by
      have hν_real : ν.real Set.univ ≤ 1 := by
        rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hθTo)]
        exact hθ1
      have hμA : (μ.restrict A).real Set.univ = μ.real A := by
        rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
      rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real_def, ← Measure.real_def, hμA]
      exact mul_le_of_le_one_left measureReal_nonneg hν_real
    calc (∫ p in Set.univ ×ˢ A,
          psiBComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
            (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ))
        = ∫ p, psiBComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
            (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂ρ := by
          rw [← Measure.prod_restrict Set.univ A, Measure.restrict_univ]
      _ ≤ ∫ _, (kappa a / 4 : ℝ) ∂ρ :=
          integral_mono_ae hψB_ρ (integrable_const _) h_ae_pt
      _ = (kappa a / 4) * ρ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ (kappa a / 4) * μ.real A :=
          mul_le_mul_of_nonneg_left h_vol (by positivity)
  have hY_eq : Y = ΨA + ∫ p in Set.univ ×ˢ A,
      psiBComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ∂(ν.prod μ) := by
    dsimp only [Y, ΨA, Γfn]
    rw [← integral_add hP_int.integrableOn hψB_int.integrableOn]
    refine setIntegral_congr_fun (MeasurableSet.univ.prod hAm) fun p _ ↦ ?_
    exact bridgeEnergy_eq_psiA_add_psiB a To T p.1 f φ _ _
  have hY0 : 0 ≤ Y := by
    refine setIntegral_nonneg_of_ae (h_ae_Ioc.mono fun p hp ↦ ?_)
    exact bridgeEnergy_nonneg ha0 ha1 hT hp.2 hf φ _ _
  have hΨA_dyn := psiA_dynkin_le μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ hφ hA
  change ΨA ≤ (1 / 2 : ℝ) * μ.real A +
    2 * Real.sqrt (2 * kappa a) * lambdaConst a *
      Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) * Real.sqrt Y at hΨA_dyn
  have h_young : 4 * Real.sqrt (2 * kappa a) * lambdaConst a *
      Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) * Real.sqrt Y ≤
      (1 / 2 : ℝ) * Y + 16 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A := by
    let u := 4 * Real.sqrt (2 * kappa a) * lambdaConst a *
      Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A)
    have h2 := two_mul_le_add_sq u (Real.sqrt Y)
    have hu2 : u ^ 2 = 32 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A := by
      dsimp only [u]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hS0]
      ring
    rw [Real.sq_sqrt hY0, hu2, mul_assoc] at h2
    linarith
  have hY_bd : Y ≤ kappa a * μ.real A +
      11 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A := by
    have h2Y : 2 * Y ≤ (1 + kappa a / 2) * μ.real A + (1 / 2 : ℝ) * Y +
        16 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A := by
      linarith
    have hκ_dom : 1 + kappa a / 2 ≤ (3 / 2 : ℝ) * kappa a := by linarith
    have hP_dom : (1 + kappa a / 2) * μ.real A ≤ ((3 / 2 : ℝ) * kappa a) * μ.real A :=
      mul_le_mul_of_nonneg_right hκ_dom hP0
    have hS_dom : (16 : ℝ) ≤ (33 / 2 : ℝ) := by norm_num
    have hS_term : 16 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A ≤
        (33 / 2 : ℝ) * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A := by
      have hnn : 0 ≤ kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A := by positivity
      linarith [mul_le_mul_of_nonneg_right hS_dom hnn]
    linarith
  have h_sqrtY : Real.sqrt Y ≤ Real.sqrt (kappa a * μ.real A) +
      Real.sqrt (11 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A) :=
    (Real.sqrt_le_sqrt hY_bd).trans (sqrt_add_le_loc (by positivity) (by positivity))
  have h_sqrtY' : Real.sqrt Y ≤ Real.sqrt (kappa a) * Real.sqrt (μ.real A) +
      Real.sqrt 11 * Real.sqrt (kappa a) * lambdaConst a *
        Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) := by
    refine h_sqrtY.trans_eq ?_
    rw [Real.sqrt_mul hk0.le, show 11 * kappa a * lambdaConst a ^ 2 *
        scoreEnergyOn μ₀ T M f θ To ℓ A =
        (11 * kappa a) * (lambdaConst a * Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hS0]; ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hL0.le (Real.sqrt_nonneg _)),
      Real.sqrt_mul (by positivity)]
    ring
  have h_abs : |μ.real (A ∩ (powerCoupledProcess T M f θ To ℓ To) ⁻¹' B) -
      μ.real (A ∩ (reverseProcess T M f To) ⁻¹' B)| ≤
      2 * Real.sqrt (2 * kappa a) * lambdaConst a *
        Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) * Real.sqrt Y := by
    rw [h_meas_diff, hduh, h_prod_eq]
    exact h_cs_duh
  have h_step : 2 * Real.sqrt (2 * kappa a) * lambdaConst a *
      Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) * Real.sqrt Y ≤
      2 * Real.sqrt 2 * kappa a * lambdaConst a *
        Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A * μ.real A) +
      2 * Real.sqrt 22 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A := by
    have hmul := mul_le_mul_of_nonneg_left h_sqrtY'
      (by positivity : 0 ≤ 2 * Real.sqrt (2 * kappa a) * lambdaConst a *
        Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A))
    refine hmul.trans_eq ?_
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul hS0,
      show (22 : ℝ) = 2 * 11 by norm_num, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    have hsqk : Real.sqrt (kappa a) * Real.sqrt (kappa a) = kappa a := Real.mul_self_sqrt hk0.le
    have hsqS : Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) *
        Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) = scoreEnergyOn μ₀ T M f θ To ℓ A :=
      Real.mul_self_sqrt hS0
    calc 2 * (Real.sqrt 2 * Real.sqrt (kappa a)) * lambdaConst a *
          Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) *
          (Real.sqrt (kappa a) * Real.sqrt (μ.real A) +
            Real.sqrt 11 * Real.sqrt (kappa a) * lambdaConst a *
              Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A))
        = 2 * Real.sqrt 2 * (Real.sqrt (kappa a) * Real.sqrt (kappa a)) * lambdaConst a *
            (Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) * Real.sqrt (μ.real A)) +
          2 * (Real.sqrt 2 * Real.sqrt 11) * (Real.sqrt (kappa a) * Real.sqrt (kappa a)) *
            lambdaConst a ^ 2 *
            (Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) *
              Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A)) := by ring
      _ = 2 * Real.sqrt 2 * kappa a * lambdaConst a *
            (Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A) * Real.sqrt (μ.real A)) +
          2 * (Real.sqrt 2 * Real.sqrt 11) * kappa a * lambdaConst a ^ 2 *
            scoreEnergyOn μ₀ T M f θ To ℓ A := by rw [hsqk, hsqS]
  have hc1 : 2 * Real.sqrt 2 ≤ 3 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc2 : 2 * Real.sqrt 22 ≤ 10 := by
    nlinarith [Real.sqrt_nonneg 22, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22)]
  have hfin1 : 2 * Real.sqrt 2 * kappa a * lambdaConst a *
      Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A * μ.real A) ≤
      3 * kappa a * lambdaConst a * Real.sqrt (scoreEnergyOn μ₀ T M f θ To ℓ A * μ.real A) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hk0.le) hL0.le)
      (Real.sqrt_nonneg _)
  have hfin2 : 2 * Real.sqrt 22 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A ≤
      10 * kappa a * lambdaConst a ^ 2 * scoreEnergyOn μ₀ T M f θ To ℓ A :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hk0.le) (sq_nonneg _)) hS0
  exact h_abs.trans (h_step.trans (add_le_add hfin1 hfin2))

end LocalizedDiscrepancy

end Papers.arxiv_2608_15515
