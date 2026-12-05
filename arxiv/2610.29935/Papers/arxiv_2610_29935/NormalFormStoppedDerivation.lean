module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormTruncatedIto

/-!
# Stopped Second-Order Stochastic Normal-Form Derivation

This module establishes `stopped_skdv_implies_stochNF`: for any bounded stopping time `τ ≤ T` and
any adapted continuous process `u` solving `IsSKdVMildSolOn M (τ ω)` with `‖u(t ∧ τ)‖_{L²} ≤ R`,
the interaction representation `v(t) = S(-t) u(t)` satisfies the stopped second-order stochastic
normal-form equation (`IsStoppedStochNFOn`) in `L²₀(𝕋)` with square-integrable cylindrical
Hilbert–Schmidt Wiener integrals.

## Main declarations

* `Papers.arxiv_2610_29935.IsStoppedStochNFOn`: stopped second-order stochastic normal-form
  identity on `[0, T]`.
* `Papers.arxiv_2610_29935.stopped_skdv_implies_stochNF`: rigorous stopped derivation for both
  unprojected (`M = none`) and Galerkin-projected (`M = some N`) mild solutions.

## Source correspondence

* Section 3 (`\label{NF1a}`–`\label{NF2f}`) and Section 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Stopped Second-Order Stochastic Normal-Form Derivation -/

section StoppedDerivation

private lemma continuousOn_finset_sum_local {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (S : Finset ι) {f : ι → X → E} {A : Set X} (hf : ∀ i ∈ S, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) A := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr fun x _ ↦ Finset.sum_insert has

private lemma integrableOn_finset_sum_local {ι E : Type*} [NormedAddCommGroup E]
    {A : Set ℝ} (S : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ S, IntegrableOn (f i) A) :
    IntegrableOn (fun x ↦ ∑ i ∈ S, f i x) A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have h1 : Integrable (f a) (volume.restrict A) := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) (volume.restrict A) :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact (h1.fun_add h2).congr
      (Eventually.of_forall fun x ↦ (Finset.sum_insert (f := fun i ↦ f i x) has).symm)

private lemma integral_finset_sum_local {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set ℝ} (S : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ S, IntegrableOn (f i) A) :
    (∫ x in A, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in A, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrableOn_finset_sum_local s (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert has
    rw [heq, integral_add h1 h2, Finset.sum_insert has,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma continuousOn_coeff_local {X : Type*} [TopologicalSpace X]
    {g : X → RealHSpaceZero 0} {A : Set X} (k : ℤ) (hg : ContinuousOn g A) :
    ContinuousOn (fun x ↦ (g x).coeff k) A :=
  ((RealHSpaceZero.coeffCLM 0 k).continuous.comp_continuousOn hg).congr fun x _ ↦
    (RealHSpaceZero.coeffCLM_apply k (g x)).symm

/-- **Stopped second-order stochastic normal-form equation (`eq. (3.21)` / `\label{NF2f}`)** on
`[0, τ]` (`τ ≤ T`) in $L^2_0(\mathbb{T})$, with square-integrable cylindrical Wiener integrals for
$\mathcal{I}^{(2)}$, $\mathcal{I}^{(3), 1}$, and $\mathcal{I}^{(3), 2}$. -/
def IsStoppedStochNFOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ)
    (K : ℝ) (M : Option ℕ) (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (u₀ : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
    (Ψinter v : ℝ≥0 → Ω → RealHSpaceZero 0) : Prop :=
  let Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0 := (zeroMeanInclusion 0).comp Φ
  ∃ I2 I31 I32 : ℝ≥0 → Ω → RealHSpaceZero 0,
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (v r ω) Φ0 else 0) I2 ∧
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma31 K M (r : ℝ) (v r ω) (v r ω) Φ0 else 0) I31 ∧
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma32 K M (r : ℝ) (v r ω) (v r ω) Φ0 else 0) I32 ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T, v (min t (τ ω)) ω =
        u₀ + (nfBoundary K M ((min t (τ ω) : ℝ≥0) : ℝ) (v (min t (τ ω)) ω) -
            nfBoundary K M 0 u₀) + (∫ r in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            nfDrift K M r Φ0 (v r.toNNReal ω)) + Ψinter (min t (τ ω)) ω +
          I2 t ω + I31 t ω + I32 t ω)

/-- **Stopped Lemma 5.1 (`stopped_skdv_implies_stochNF`)**: For any `M : Option ℕ`, $K \ge 1$,
stopping time $\tau \le T$, and adapted continuous process $u$ with $\|u(t \wedge \tau)\|_{L^2} \le
R$ solving `IsSKdVMildSolOn M (τ ω)` a.s., the interaction representation $\bm{u} = S(-t) u$
satisfies `IsStoppedStochNFOn`. -/
theorem stopped_skdv_implies_stochNF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {K : ℝ} (hK : 1 ≤ K) (M : Option ℕ)
    {T : ℝ≥0} {R : ℝ} (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hu_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (hu_bd : ∀ t ≤ T, ∀ ω, ‖u (min t (τ ω)) ω‖ ≤ R)
    (hu_sol : ∀ᵐ ω ∂P, IsSKdVMildSolOn M (τ ω) u₀ (stochConvZeroOfInter 0 Ψinter) u ω) :
    IsStoppedStochNFOn ℱ P β K M T τ u₀ Φ Ψinter (interactionRep u) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hK0 : 0 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  set R0 : ℝ := max R 0
  have hR0 : 0 ≤ R0 := le_max_right R 0
  let Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  let v : ℝ≥0 → Ω → RealHSpaceZero 0 := interactionRep u
  have hv_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (v t) := fun t ht ↦ by
    have heq : v t = airyGroupRealZero 0 (-(t : ℝ)) ∘ u t :=
      funext fun ω ↦ interactionRep_apply u t ω
    rw [heq]
    exact (airyGroupRealZero 0 (-(t : ℝ))).continuous.comp_stronglyMeasurable (hu_adapt t ht)
  have hv_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ v t ω) (Iic T) := fun ω ↦
    ((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
      ((NNReal.continuous_coe.neg.continuousOn).prodMk (hu_cont ω))).congr
      fun t _ ↦ interactionRep_apply u t ω
  have hv_bd : ∀ t ≤ T, ∀ ω, ‖v (min t (τ ω)) ω‖ ≤ R0 := fun t ht ω ↦ by
    dsimp only [v]; rw [interactionRep_apply, norm_airyGroupRealZero]
    exact (hu_bd t ht ω).trans (le_max_left R 0)
  have hv_le_stop : ∀ ω, ∀ s ≤ τ ω, ‖v s ω‖ ≤ R0 := fun ω s hs ↦ by
    have hsT : s ≤ T := hs.trans (hτ_le ω)
    simpa [min_eq_left hs] using hv_bd s hsT ω
  have hv_sup_le : ∀ ω, stoppedSupNorm v τ ω ≤ R0 := fun ω ↦ by
    unfold stoppedSupNorm
    refine csSup_le ⟨‖v 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ τ ω), rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hv_le_stop ω s hs
  have hm_sup := measurable_stoppedSupNorm P hv_adapt hv_cont hτ_le hτ_stop
  have hv_int2 : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 2) P :=
    (integrable_const (R0 ^ 2)).mono' (hm_sup.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (stoppedSupNorm_nonneg v τ ω) (hv_sup_le ω) 2)
  have hv_int4 : Integrable (fun ω ↦ stoppedSupNorm v τ ω ^ 4) P :=
    (integrable_const (R0 ^ 4)).mono' (hm_sup.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (stoppedSupNorm_nonneg v τ ω) 4)]
        exact pow_le_pow_left₀ (stoppedSupNorm_nonneg v τ ω) (hv_sup_le ω) 4)
  obtain ⟨⟨I2, hI2⟩, _⟩ := exists_stopped_stochInt_opGamma2 hβ K M hΦ0 hτ_le hτ_stop
    hv_adapt hv_cont hv_int2
  obtain ⟨⟨I31, hI31⟩, _⟩ := exists_stopped_stochInt_opGamma31 hβ K M hΦ0 hτ_le hτ_stop
    hv_adapt hv_cont hv_int4
  obtain ⟨⟨I32, hI32⟩, _⟩ := exists_stopped_stochInt_opGamma32 hβ K M hΦ0 hτ_le hτ_stop
    hv_adapt hv_cont hv_int4
  have hrep : ∀ k : ℤ, ComplexBoundedItoRepOn ℱ P β T
      (fun t ω ↦ (v (min t (τ ω)) ω).coeff k)
      (fun s ω ↦ if s ≤ τ ω then opN1Coeff M (s : ℝ) (v s ω).coeff (v s ω).coeff k else 0)
      (fun s ω ↦ if s ≤ τ ω then (modeEvalRealCLM 0 (s : ℝ) k).comp Φ0 else 0)
      (fun t ω ↦ (Ψinter (min t (τ ω)) ω).coeff k) :=
    stopped_interaction_mode_complexBoundedItoRepOn hβ M u₀ hΨ hu_adapt hu_cont
      hτ_le hτ_stop hu_bd hu_sol
  have hv0_ae : ∀ᵐ ω ∂P, v 0 ω = u₀ := by
    filter_upwards [hu_sol] with ω hsol
    refine ext_realHSpaceZero fun k ↦ ?_
    have hk := (isSKdVMildSolOn_iff_interaction_coeff M (hτ_le ω) u₀
      (stochConvZeroOfInter 0 Ψinter) u ω (hu_cont ω)).1 hsol k 0 (zero_le : (0 : ℝ≥0) ≤ τ ω)
    have hp0 : (interactionRep (stochConvZeroOfInter 0 Ψinter) 0 ω).coeff k = 0 := by
      have hz : Ψinter 0 ω = 0 := (isStochConvInterZero_iff.1 hΨ).eval_zero ω
      simp [interactionRep_apply, stochConvZeroOfInter_apply, hz]
    have hi0 : (∫ r in Icc (0 : ℝ) (0 : ℝ≥0),
        opN1Coeff M (r.toNNReal : ℝ) (v r.toNNReal ω).coeff (v r.toNNReal ω).coeff k) = 0 := by
      simp
    dsimp only [v] at hi0 ⊢
    rw [hk, hi0, hp0, add_zero, add_zero]
  have hmode_all : ∀ n : ℤ, ∀ᵐ ω ∂P, ∀ t ≤ T, (v (min t (τ ω)) ω).coeff n =
        u₀.coeff n + ((nfBoundary K M ((min t (τ ω) : ℝ≥0) : ℝ) (v (min t (τ ω)) ω)).coeff n -
            (nfBoundary K M 0 u₀).coeff n) + (∫ r in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            (nfDrift K M r Φ0 (v r.toNNReal ω)).coeff n) + (Ψinter (min t (τ ω)) ω).coeff n +
          (I2 t ω).coeff n + (I31 t ω).coeff n + (I32 t ω).coeff n := by
    intro n
    let Ln : RealHSpaceZero 0 →L[ℝ] ℂ := RealHSpaceZero.coeffCLM 0 n
    obtain ⟨I2L, M1_term, M3_term, hJ_sm, hIJ_int, hIJ_lim, hibp1_ae, hibp2_ae, hJ2_all_ae⟩ :=
      stopped_trunc_ito_approx hβ hK M hR0 u₀ hΦ0 hv_adapt hv_cont hτ_le hτ_stop
        hv_le_stop hv_int2 hv0_ae hrep hI2 hI31 hI32 n
    let I_tot : ℝ≥0 → Ω → ℂ := fun t ω ↦
      (I2 t ω).coeff n + ((I31 t ω).coeff n + (I32 t ω).coeff n)
    let J3 : ℕ → ℝ≥0 → Ω → ℂ := fun L t ω ↦ ∑ p ∈ step2Finset L K M n, M3_term p t ω
    let J_tot : ℕ → ℝ≥0 → Ω → ℂ := fun L t ω ↦ (I2L L t ω).coeff n + J3 L t ω
    let W_tot : ℝ≥0 → Ω → ℂ := fun t ω ↦ (v (min t (τ ω)) ω).coeff n - u₀.coeff n -
        ((nfBoundary K M ((min t (τ ω) : ℝ≥0) : ℝ) (v (min t (τ ω)) ω)).coeff n -
          (nfBoundary K M 0 u₀).coeff n) - (∫ r in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
          (nfDrift K M r Φ0 (v r.toNNReal ω)).coeff n) - (Ψinter (min t (τ ω)) ω).coeff n
    have hItot_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ I_tot t ω) (Iic T) := fun ω ↦
      (continuousOn_coeff_local n (hI2.hasContinuousSupMoment.continuousOn_path ω)).add
        ((continuousOn_coeff_local n (hI31.hasContinuousSupMoment.continuousOn_path ω)).add
          (continuousOn_coeff_local n (hI32.hasContinuousSupMoment.continuousOn_path ω)))
    have hItot_sm : ∀ t ≤ T, AEStronglyMeasurable (I_tot t) P := fun t ht ↦ by
      have hsm := ((Ln.continuous.comp_stronglyMeasurable
        ((hI2.hasContinuousSupMoment.stronglyAdapted ht).mono (ℱ.le t))).add
        ((Ln.continuous.comp_stronglyMeasurable
          ((hI31.hasContinuousSupMoment.stronglyAdapted ht).mono (ℱ.le t))).add
          (Ln.continuous.comp_stronglyMeasurable
            ((hI32.hasContinuousSupMoment.stronglyAdapted ht).mono (ℱ.le t))))).aestronglyMeasurable
          (μ := P)
      exact hsm.congr (Eventually.of_forall fun ω ↦ by
        simp [I_tot, Ln, RealHSpaceZero.coeffCLM_apply])
    have hWtot_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ W_tot t ω) (Iic T) := fun ω ↦ by
      have hmin_c : ContinuousOn (fun t : ℝ≥0 ↦ min t (τ ω)) (Iic T) :=
        (continuous_id.min continuous_const).continuousOn
      have hmin_map : Set.MapsTo (fun t : ℝ≥0 ↦ min t (τ ω)) (Iic T) (Iic T) :=
        fun t _ ↦ (min_le_right t (τ ω)).trans (hτ_le ω)
      have hc_v : ContinuousOn (fun t : ℝ≥0 ↦ (v (min t (τ ω)) ω).coeff n) (Iic T) :=
        (continuousOn_coeff_local n (hv_cont ω)).comp hmin_c hmin_map
      have hc_b : ContinuousOn
          (fun t : ℝ≥0 ↦ (nfBoundary K M ((min t (τ ω) : ℝ≥0) : ℝ) (v (min t (τ ω)) ω)).coeff n)
          (Iic T) := (continuousOn_coeff_local n
          (continuousOn_nfBoundary_curve le_rfl hK M (hv_cont ω))).comp hmin_c hmin_map
      have hc_d_vec := continuousOn_bochner_integral_Icc
        (continuousOn_nfDrift_curve_Icc le_rfl hK M hΦ0 (hv_cont ω))
      have hc_d : ContinuousOn
          (fun t : ℝ≥0 ↦ ∫ r in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            (nfDrift K M r Φ0 (v r.toNNReal ω)).coeff n) (Iic T) := by
        refine ((continuousOn_coeff_local n hc_d_vec).comp hmin_c hmin_map).congr fun t _ ↦ ?_
        have hint : IntegrableOn (fun r : ℝ ↦ nfDrift K M r Φ0 (v r.toNNReal ω))
            (Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ)) :=
          ((continuousOn_nfDrift_curve_Icc le_rfl hK M hΦ0 (hv_cont ω)).mono
            (Icc_subset_Icc_right
              (NNReal.coe_le_coe.2 ((min_le_right t (τ ω)).trans (hτ_le ω))))).integrableOn_Icc
        dsimp only [Function.comp_apply]
        simpa only [Ln, RealHSpaceZero.coeffCLM_apply] using Ln.integral_comp_comm hint
      have hc_p : ContinuousOn (fun t : ℝ≥0 ↦ (Ψinter (min t (τ ω)) ω).coeff n) (Iic T) :=
        (continuousOn_coeff_local n
          ((isStochConvInterZero_iff.1 hΨ).hasContinuousSupMoment.continuousOn_path ω)).comp
          hmin_c hmin_map
      exact ((((hc_v.sub continuousOn_const).sub (hc_b.sub continuousOn_const)).sub hc_d).sub hc_p)
    have hJW_lim : ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun L : ℕ ↦ J_tot L t ω) atTop (𝓝 (W_tot t ω)) := by
      filter_upwards [hu_sol, hibp1_ae, hibp2_ae, hJ2_all_ae] with
        ω hsol hib1 hib2 hJ2ω t ht
      set t' : ℝ := ((min t (τ ω) : ℝ≥0) : ℝ)
      have ht'_le_τ : ∀ s ∈ Icc (0 : ℝ) t', s.toNNReal ≤ τ ω := fun s hs ↦
        (Real.toNNReal_le_iff_le_coe.2 hs.2).trans (min_le_right t (τ ω))
      have hv_s_le : ∀ s ∈ Icc (0 : ℝ) t', ‖v s.toNNReal ω‖ ≤ R0 := fun s hs ↦
        hv_le_stop ω s.toNNReal (ht'_le_τ s hs)
      have hv_l2 : ∀ r : ℝ≥0, Summable (fun k : ℤ ↦ ‖(v r ω).coeff k‖ ^ 2) := fun r ↦
        (l2s_zero_le le_rfl (summable_coeff_realHSpaceZero (v r ω))).1
      have hc_mode : ∀ k : ℤ, ContinuousOn (fun s : ℝ ↦ (v s.toNNReal ω).coeff k)
          (Icc (0 : ℝ) t') := fun k ↦ (continuousOn_coeff_local k (hv_cont ω)).comp
          (continuous_real_toNNReal.continuousOn (s := Icc (0 : ℝ) t')) fun s hs ↦
            (ht'_le_τ s hs).trans (hτ_le ω)
      have hc_opN1 : ∀ k : ℤ, ContinuousOn
          (fun s : ℝ ↦ opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff k)
          (Icc (0 : ℝ) t') := fun k ↦ ((continuousOn_opN1Coeff_interaction M hu_cont ω k).mono
          (Icc_subset_Icc_right (NNReal.coe_le_coe.2
            ((min_le_right t (τ ω)).trans (hτ_le ω))))).congr fun s hs ↦ by
              dsimp only [v]; rw [Real.coe_toNNReal s hs.1]
      have hstep1_L : ∀ L : ℕ, (I2L L t ω).coeff n =
            (-Complex.I * (n : ℂ)) * (∫ s in Icc (0 : ℝ) t',
                ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
                  (if memA1c K M n n₁ (n - n₁) then
                    oscPhase s (modulation n n₁ (n - n₁)) *
                      (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁)
                  else 0) else 0) - ((∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
                (if memA1c K M n n₁ (n - n₁) then
                  oscPhase t' (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                    (v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁)
                else 0) else 0) - (∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
                (if memA1c K M n n₁ (n - n₁) then
                  oscPhase 0 (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                    u₀.coeff n₁ * u₀.coeff (n - n₁)
                else 0) else 0)) - (2 * Complex.I / 3) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ, if |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ) then
                  (if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                      ((n - p.1 - p.2 : ℤ) : ℂ) *
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2)
                  else 0) else 0) - (-(1 / 3 : ℂ)) * (∫ s in Icc (0 : ℝ) t',
                ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
                  (if memA1c K M n n₁ (n - n₁) then
                    oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                      phiPhiStar Φ0 n₁ (n - n₁)
                  else 0) else 0) := by
        intro L
        rw [← hJ2ω L t ht]
        have hsum_eq := Finset.sum_congr rfl fun n₁ (hn₁ : n₁ ∈ step1Finset L K M n) ↦
          hib1 n₁ ((mem_step1Finset_iff L K M n n₁).1 hn₁).1 t ht
        have hlhs_int : (∑ n₁ ∈ step1Finset L K M n, (-Complex.I * (n : ℂ)) *
              ∫ s in Icc (0 : ℝ) t', oscPhase s (modulation n n₁ (n - n₁)) *
                ((v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁))) =
            (-Complex.I * (n : ℂ)) * ∫ s in Icc (0 : ℝ) t',
                ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
                  (if memA1c K M n n₁ (n - n₁) then
                    oscPhase s (modulation n n₁ (n - n₁)) *
                      (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁)
                  else 0) else 0 := by
          rw [← Finset.mul_sum, ← integral_finset_sum_local
            (f := fun n₁ s ↦ oscPhase s (modulation n n₁ (n - n₁)) *
              ((v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁))) _ fun n₁ _ ↦
            (((continuous_oscPhase _).continuousOn.mul
              ((hc_mode n₁).mul (hc_mode (n - n₁))))).integrableOn_Icc]
          congr 1
          refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
          rw [← sum_step1Finset_eq_tsum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hbd_sum : (∑ n₁ ∈ step1Finset L K M n,
            (oscPhase t' (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                (v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁) -
              1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * u₀.coeff n₁ * u₀.coeff (n - n₁))) =
            (∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
              (if memA1c K M n n₁ (n - n₁) then
                oscPhase t' (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                  (v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁)
              else 0) else 0) - (∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
              (if memA1c K M n n₁ (n - n₁) then
                oscPhase 0 (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                  u₀.coeff n₁ * u₀.coeff (n - n₁)
              else 0) else 0) := by
          have h0 : (∑ n₁ ∈ step1Finset L K M n,
              1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * u₀.coeff n₁ * u₀.coeff (n - n₁)) =
              ∑ n₁ ∈ step1Finset L K M n,
                oscPhase 0 (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                  u₀.coeff n₁ * u₀.coeff (n - n₁) :=
            Finset.sum_congr rfl fun _ _ ↦ by simp [oscPhase_zero_time]
          rw [Finset.sum_sub_distrib, h0, sum_step1Finset_eq_tsum, sum_step1Finset_eq_tsum]
        have hdr_sum : (∑ n₁ ∈ step1Finset L K M n, ∫ s in Icc (0 : ℝ) t',
              -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
                (oscPhase s (modulation n n₁ (n - n₁)) * ((v s.toNNReal ω).coeff n₁ *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                    (v s.toNNReal ω).coeff (n - n₁) *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁ +
                    hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                      ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)))) =
            (2 * Complex.I / 3) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ, if |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ) then
                  (if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                      ((n - p.1 - p.2 : ℤ) : ℂ) *
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2)
                  else 0) else 0) + (-(1 / 3 : ℂ)) * (∫ s in Icc (0 : ℝ) t',
                ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
                  (if memA1c K M n n₁ (n - n₁) then
                    oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                      phiPhiStar Φ0 n₁ (n - n₁)
                  else 0) else 0) := by
          have hc_cov (n₁ : ℤ) : ContinuousOn
              (fun s : ℝ ↦ hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)) (Icc (0 : ℝ) t') := by
            have heq : (fun s : ℝ ↦ hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)) =
                fun s : ℝ ↦ oscPhase s (-(n₁ ^ 3 + (n - n₁) ^ 3)) * phiPhiStar Φ0 n₁ (n - n₁) :=
              funext fun s ↦ hsCovarComplex_mode Φ0 s n₁ (n - n₁)
            rw [heq]; exact (continuous_oscPhase _).continuousOn.mul continuousOn_const
          have hint_d1 : IntegrableOn
              (fun s : ℝ ↦ ∑ n₁ ∈ step1Finset L K M n,
                -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
                  (oscPhase s (modulation n n₁ (n - n₁)) * ((v s.toNNReal ω).coeff n₁ *
                        opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                      (v s.toNNReal ω).coeff (n - n₁) *
                        opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁)))
              (Icc (0 : ℝ) t') := (continuousOn_finset_sum_local (step1Finset L K M n) fun n₁ _ ↦
              continuousOn_const.mul ((continuous_oscPhase _).continuousOn.mul
                (((hc_mode n₁).mul (hc_opN1 (n - n₁))).add
                  ((hc_mode (n - n₁)).mul (hc_opN1 n₁))))).integrableOn_Icc
          have hint_c1 : IntegrableOn
              (fun s : ℝ ↦ ∑ n₁ ∈ step1Finset L K M n,
                -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
                  (oscPhase s (modulation n n₁ (n - n₁)) *
                    hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                      ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)))
              (Icc (0 : ℝ) t') := (continuousOn_finset_sum_local (step1Finset L K M n) fun n₁ _ ↦
              continuousOn_const.mul ((continuous_oscPhase _).continuousOn.mul
                (hc_cov n₁))).integrableOn_Icc
          rw [← integral_finset_sum_local
            (f := fun (n₁ : ℤ) (s : ℝ) ↦ -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
              (oscPhase s (modulation n n₁ (n - n₁)) * ((v s.toNNReal ω).coeff n₁ *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                  (v s.toNNReal ω).coeff (n - n₁) *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁ +
                  hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                    ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)))) _ fun n₁ _ ↦
            (continuousOn_const.mul ((continuous_oscPhase _).continuousOn.mul
              ((((hc_mode n₁).mul (hc_opN1 (n - n₁))).add
                ((hc_mode (n - n₁)).mul (hc_opN1 n₁))).add (hc_cov n₁)))).integrableOn_Icc]
          have hsp : (fun s : ℝ ↦ ∑ n₁ ∈ step1Finset L K M n,
              -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
                (oscPhase s (modulation n n₁ (n - n₁)) * ((v s.toNNReal ω).coeff n₁ *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                    (v s.toNNReal ω).coeff (n - n₁) *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁ +
                    hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                      ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0)))) =
              fun s : ℝ ↦
                (∑ n₁ ∈ step1Finset L K M n, -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
                    (oscPhase s (modulation n n₁ (n - n₁)) * ((v s.toNNReal ω).coeff n₁ *
                          opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                        (v s.toNNReal ω).coeff (n - n₁) *
                          opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁))) +
                (∑ n₁ ∈ step1Finset L K M n, -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
                    (oscPhase s (modulation n n₁ (n - n₁)) *
                      hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
                        ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0))) := by
            funext s; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsp, integral_add hint_d1 hint_c1]
          congr 1
          · rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦
              step1_drift_trunc_eq L hK0 M s (v s.toNNReal ω).2 (hv_l2 s.toNNReal) n
          · rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦
              step1_covar_trunc_eq L K M s Φ0 n
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hlhs_int, hbd_sum, hdr_sum] at hsum_eq
        linear_combination -hsum_eq
      have hstep2_L : ∀ L : ℕ, J3 L t ω =
            (2 * Complex.I / 3) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                  (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                      ((n - p.1 - p.2 : ℤ) : ℂ) *
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2)
                  else 0) else 0) - ((-(2 / 9 : ℂ)) *
              (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase t' (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                      ((n - p.2 : ℤ) : ℂ)) *
                    (v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
                    (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)
                else 0) else 0) - (-(2 / 9 : ℂ)) *
              (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase 0 (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                      ((n - p.2 : ℤ) : ℂ)) *
                    u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)
                else 0) else 0)) - (-(4 * Complex.I / 9)) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ × ℤ, if |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) then
                  (if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
                    (((p.1 + p.2.1 : ℤ) : ℂ) *
                      oscPhase s (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
                        (p.1 + p.2.1) * p.1 * p.2.1))) /
                        (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                          ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                      (v s.toNNReal ω).coeff p.2.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
                  else 0) else 0) - (-(2 * Complex.I / 9)) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) then
                  (if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
                    oscPhase s (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
                        (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
                        (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                      (v s.toNNReal ω).coeff p.2.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
                  else 0) else 0) - (4 / 9 : ℂ) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                  (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                        (n - p.1 - p.2) ^ 3)) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ)) *
                      phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2
                  else 0) else 0) - (2 / 9 : ℂ) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                  (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ)) *
                      phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2)
                  else 0) else 0) := by
        intro L
        dsimp only [J3]
        have hsum_eq := Finset.sum_congr rfl fun p (hp : p ∈ step2Finset L K M n) ↦
          hib2 p ((mem_step2Finset_iff L K M n p).1 hp).1 t ht
        have hlhs_int : (∑ p ∈ step2Finset L K M n,
            ((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) * ∫ s in Icc (0 : ℝ) t',
                oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                  ((v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                    (v s.toNNReal ω).coeff (n - p.1 - p.2))) =
            (2 * Complex.I / 3) * ∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                  (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                      ((n - p.1 - p.2 : ℤ) : ℂ) *
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2)
                  else 0) else 0 := by
          have hpull : ∀ p : ℤ × ℤ,
              ((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) * (∫ s in Icc (0 : ℝ) t',
                  oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                    ((v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2))) =
              ∫ s in Icc (0 : ℝ) t',
                (2 * Complex.I / 3) * (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                    ((n - p.1 - p.2 : ℤ) : ℂ) *
                    (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                    (v s.toNNReal ω).coeff (n - p.1 - p.2)) := fun p ↦ by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
          simp_rw [hpull]
          rw [← integral_finset_sum_local _ fun p _ ↦
            (continuousOn_const.mul ((((((continuous_oscPhase _).continuousOn.div_const _).mul
              (hc_mode p.1)).mul (hc_mode p.2)).mul (hc_mode (n - p.1 - p.2))))).integrableOn_Icc,
            ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
          rw [← sum_step2Finset_eq_tsum, Finset.mul_sum]
        have hbd_sum : (∑ p ∈ step2Finset L K M n,
            (-(2 / 9 : ℂ) * (oscPhase t' (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                  (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                    ((n - p.2 : ℤ) : ℂ)) *
                  (v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
                  (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)) - (-(2 / 9 : ℂ) *
                (1 / (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                    ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                  u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2))))) =
            (-(2 / 9 : ℂ)) * (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase t' (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                      ((n - p.2 : ℤ) : ℂ)) *
                    (v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
                    (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)
                else 0) else 0) - (-(2 / 9 : ℂ)) *
              (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase 0 (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                      ((n - p.2 : ℤ) : ℂ)) *
                    u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)
                else 0) else 0) := by
          have h0 : (∑ p ∈ step2Finset L K M n,
              1 / (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                  ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)) =
              ∑ p ∈ step2Finset L K M n, oscPhase 0 (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                  (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) *
                    ((n - p.1 : ℤ) : ℂ) * ((n - p.2 : ℤ) : ℂ)) *
                  u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2) :=
            Finset.sum_congr rfl fun _ _ ↦ by simp [oscPhase_zero_time]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
            sum_step2Finset_eq_tsum, sum_step2Finset_eq_tsum]
        have hc_cov2 (k₁ k₂ : ℤ) : ContinuousOn
            (fun s : ℝ ↦ hsCovarComplex ((modeEvalRealCLM 0 s k₁).comp Φ0)
              ((modeEvalRealCLM 0 s k₂).comp Φ0)) (Icc (0 : ℝ) t') := by
          have heq : (fun s : ℝ ↦ hsCovarComplex ((modeEvalRealCLM 0 s k₁).comp Φ0)
              ((modeEvalRealCLM 0 s k₂).comp Φ0)) =
              fun s : ℝ ↦ oscPhase s (-(k₁ ^ 3 + k₂ ^ 3)) * phiPhiStar Φ0 k₁ k₂ :=
            funext fun s ↦ hsCovarComplex_mode Φ0 s k₁ k₂
          rw [heq]; exact (continuous_oscPhase _).continuousOn.mul continuousOn_const
        have hdr_sum : (∑ p ∈ step2Finset L K M n, ∫ s in Icc (0 : ℝ) t',
              ((2 / 9 : ℂ) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ))) * (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                  (((v s.toNNReal ω).coeff p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                        opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.1 +
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                        opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.2) +
                    (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                        (n - p.1 - p.2) + ((v s.toNNReal ω).coeff (n - p.1 - p.2) *
                        hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                          ((modeEvalRealCLM 0 s p.2).comp Φ0) + (v s.toNNReal ω).coeff p.2 *
                        hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                          ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
                      (v s.toNNReal ω).coeff p.1 *
                        hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                          ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))))) =
            (((-(4 * Complex.I / 9)) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ × ℤ, if |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) then
                  (if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
                    (((p.1 + p.2.1 : ℤ) : ℂ) *
                      oscPhase s (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
                        (p.1 + p.2.1) * p.1 * p.2.1))) /
                        (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                          ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                      (v s.toNNReal ω).coeff p.2.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
                  else 0) else 0) + (-(2 * Complex.I / 9)) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) then
                  (if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
                    oscPhase s (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
                        (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
                        (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                      (v s.toNNReal ω).coeff p.2.2 *
                      (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
                  else 0) else 0)) + ((4 / 9 : ℂ) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                  (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                        (n - p.1 - p.2) ^ 3)) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ)) *
                      phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2
                  else 0) else 0) + (2 / 9 : ℂ) * (∫ s in Icc (0 : ℝ) t',
                ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                  (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ)) *
                      phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2)
                  else 0) else 0))) := by
          have hc_31 : ContinuousOn (fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n, ((2 / 9 : ℂ) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ))) * (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                  ((v s.toNNReal ω).coeff p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.1 +
                    (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.2)))
              (Icc (0 : ℝ) t') := continuousOn_finset_sum_local _ fun p _ ↦ continuousOn_const.mul
              ((continuous_oscPhase _).continuousOn.mul
                ((((hc_mode p.2).mul (hc_mode (n - p.1 - p.2))).mul (hc_opN1 p.1)).add
                  (((hc_mode p.1).mul (hc_mode (n - p.1 - p.2))).mul (hc_opN1 p.2))))
          have hc_32 : ContinuousOn (fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n, ((2 / 9 : ℂ) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ))) * (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                  ((v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                    opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                      (n - p.1 - p.2))))
              (Icc (0 : ℝ) t') := continuousOn_finset_sum_local _ fun p _ ↦ continuousOn_const.mul
              ((continuous_oscPhase _).continuousOn.mul
                (((hc_mode p.1).mul (hc_mode p.2)).mul (hc_opN1 (n - p.1 - p.2))))
          have hc_q3 : ContinuousOn (fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n, ((2 / 9 : ℂ) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ))) * (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                  ((v s.toNNReal ω).coeff (n - p.1 - p.2) *
                      hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                        ((modeEvalRealCLM 0 s p.2).comp Φ0) + (v s.toNNReal ω).coeff p.2 *
                      hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                        ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
                    (v s.toNNReal ω).coeff p.1 *
                      hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                        ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))))
              (Icc (0 : ℝ) t') := continuousOn_finset_sum_local _ fun p _ ↦ continuousOn_const.mul
              ((continuous_oscPhase _).continuousOn.mul
                ((((hc_mode (n - p.1 - p.2)).mul (hc_cov2 p.1 p.2)).add
                  ((hc_mode p.2).mul (hc_cov2 p.1 (n - p.1 - p.2)))).add
                  ((hc_mode p.1).mul (hc_cov2 p.2 (n - p.1 - p.2)))))
          rw [← integral_finset_sum_local _ fun p _ ↦
            (continuousOn_const.mul ((continuous_oscPhase _).continuousOn.mul
              (((((((hc_mode p.2).mul (hc_mode (n - p.1 - p.2))).mul (hc_opN1 p.1)).add
                (((hc_mode p.1).mul (hc_mode (n - p.1 - p.2))).mul (hc_opN1 p.2))).add
                (((hc_mode p.1).mul (hc_mode p.2)).mul (hc_opN1 (n - p.1 - p.2)))).add
                ((((hc_mode (n - p.1 - p.2)).mul (hc_cov2 p.1 p.2)).add
                  ((hc_mode p.2).mul (hc_cov2 p.1 (n - p.1 - p.2)))).add
                  ((hc_mode p.1).mul (hc_cov2 p.2 (n - p.1 - p.2)))))))).integrableOn_Icc]
          have hsp : (fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n, ((2 / 9 : ℂ) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ))) * (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                  (((v s.toNNReal ω).coeff p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                        opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.1 +
                      (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                        opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.2) +
                    (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                      opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                        (n - p.1 - p.2) + ((v s.toNNReal ω).coeff (n - p.1 - p.2) *
                        hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                          ((modeEvalRealCLM 0 s p.2).comp Φ0) + (v s.toNNReal ω).coeff p.2 *
                        hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                          ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
                      (v s.toNNReal ω).coeff p.1 *
                        hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                          ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))))) =
              fun s : ℝ ↦ ((∑ p ∈ step2Finset L K M n, ((2 / 9 : ℂ) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ))) *
                      (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                        ((v s.toNNReal ω).coeff p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                            opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.1 +
                          (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff (n - p.1 - p.2) *
                            opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff p.2))) +
                  (∑ p ∈ step2Finset L K M n, ((2 / 9 : ℂ) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ))) *
                      (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                        ((v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                          opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                            (n - p.1 - p.2))))) + (∑ p ∈ step2Finset L K M n, ((2 / 9 : ℂ) /
                    (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                      ((n - p.2 : ℤ) : ℂ))) *
                    (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
                      ((v s.toNNReal ω).coeff (n - p.1 - p.2) *
                          hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                            ((modeEvalRealCLM 0 s p.2).comp Φ0) + (v s.toNNReal ω).coeff p.2 *
                          hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                            ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
                        (v s.toNNReal ω).coeff p.1 *
                          hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                            ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0)))) := by
            funext s; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsp, integral_add (hc_31.integrableOn_Icc.fun_add hc_32.integrableOn_Icc)
            hc_q3.integrableOn_Icc, integral_add hc_31.integrableOn_Icc hc_32.integrableOn_Icc]
          congr 1
          · congr 1
            · rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦
                step2_drift_N31_trunc_eq L hK0 M s (v s.toNNReal ω).2 (hv_l2 s.toNNReal) n
            · rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦
                step2_drift_N32_trunc_eq L hK0 M s (v s.toNNReal ω).2 (hv_l2 s.toNNReal) n
          · have hq31_int : IntegrableOn
                (fun s : ℝ ↦ (4 / 9 : ℂ) * ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                    (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                      oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                          (n - p.1 - p.2) ^ 3)) /
                        (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                          ((n - p.2 : ℤ) : ℂ)) *
                        phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2
                    else 0) else 0) (Icc (0 : ℝ) t') := by
              have hfin_eq : (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                  (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                        (n - p.1 - p.2) ^ 3)) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ)) *
                      phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2
                  else 0) else 0) =
                  fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n,
                    oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                        (n - p.1 - p.2) ^ 3)) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ)) *
                      phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2 :=
                funext fun s ↦ (sum_step2Finset_eq_tsum L K M n _).symm
              exact (continuousOn_const.mul (by
                rw [hfin_eq]
                exact continuousOn_finset_sum_local _ fun p _ ↦
                  (((continuous_oscPhase _).continuousOn.div_const _).mul continuousOn_const).mul
                    (hc_mode p.2))).integrableOn_Icc
            have hq32_int : IntegrableOn
                (fun s : ℝ ↦ (2 / 9 : ℂ) * ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                    (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                      oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                          p.2 ^ 3)) /
                        (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                          ((n - p.2 : ℤ) : ℂ)) *
                        phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2)
                    else 0) else 0) (Icc (0 : ℝ) t') := by
              have hfin_eq : (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
                  (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
                    oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ)) *
                      phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2)
                  else 0) else 0) =
                  fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n,
                    oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
                      (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                        ((n - p.2 : ℤ) : ℂ)) *
                      phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) :=
                funext fun s ↦ (sum_step2Finset_eq_tsum L K M n _).symm
              exact (continuousOn_const.mul (by
                rw [hfin_eq]
                exact continuousOn_finset_sum_local _ fun p _ ↦
                  (((continuous_oscPhase _).continuousOn.div_const _).mul continuousOn_const).mul
                    (hc_mode (n - p.1 - p.2)))).integrableOn_Icc
            rw [← integral_const_mul, ← integral_const_mul, ← integral_add hq31_int hq32_int]
            exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦
              step2_covar_trunc_eq L K M s (v s.toNNReal ω).coeff Φ0 n
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hlhs_int, hbd_sum, hdr_sum] at hsum_eq
        linear_combination -hsum_eq
      have hP1 : ∀ n₁ : ℤ, ∀ᶠ L : ℕ in atTop, |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) :=
        fun n₁ ↦ (eventually_abs_le_natCast n₁).and (eventually_abs_le_natCast (n - n₁))
      have hP_N2 : ∀ p : ℤ × ℤ, ∀ᶠ L : ℕ in atTop,
          |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ) :=
        fun p ↦ (eventually_abs_le_natCast (p.1 + p.2)).and
          (eventually_abs_le_natCast (n - p.1 - p.2))
      have hP2 : ∀ p : ℤ × ℤ, ∀ᶠ L : ℕ in atTop, |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) :=
        fun p ↦ (eventually_abs_le_natCast p.1).and (eventually_abs_le_natCast p.2)
      have hP31 : ∀ p : ℤ × ℤ × ℤ, ∀ᶠ L : ℕ in atTop,
          |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) :=
        fun p ↦ (eventually_abs_le_natCast (p.1 + p.2.1)).and (eventually_abs_le_natCast p.2.2)
      have hP32 : ∀ p : ℤ × ℤ × ℤ, ∀ᶠ L : ℕ in atTop,
          |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) :=
        fun p ↦ (eventually_abs_le_natCast p.1).and (eventually_abs_le_natCast p.2.1)
      have hsm_N12 : ∀ L : ℕ, AEStronglyMeasurable
          (fun s : ℝ ↦ ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
            (if memA1c K M n n₁ (n - n₁) then
              oscPhase s (modulation n n₁ (n - n₁)) *
                (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁)
            else 0) else 0) (volume.restrict (Icc (0 : ℝ) t')) := fun L ↦ by
        have hfin : (fun s : ℝ ↦ ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
            (if memA1c K M n n₁ (n - n₁) then
              oscPhase s (modulation n n₁ (n - n₁)) *
                (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁)
            else 0) else 0) =
            fun s : ℝ ↦ ∑ n₁ ∈ step1Finset L K M n, oscPhase s (modulation n n₁ (n - n₁)) *
                (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁) :=
          funext fun s ↦ (sum_step1Finset_eq_tsum L K M n _).symm
        rw [hfin]
        exact (continuousOn_finset_sum_local _ fun n₁ _ ↦
          (((continuous_oscPhase _).continuousOn.mul (hc_mode n₁)).mul
            (hc_mode (n - n₁)))).aestronglyMeasurable measurableSet_Icc
      have hN12_sum : ∀ s ∈ Icc (0 : ℝ) t', Summable (fun n₁ : ℤ ↦
          if memA1c K M n n₁ (n - n₁) then
            oscPhase s (modulation n n₁ (n - n₁)) *
              (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁) else 0) :=
        fun s _ ↦ Summable.of_norm_bounded
          (summable_opN1Coeff_terms s (hv_l2 s.toNNReal) (hv_l2 s.toNNReal) n).norm
          fun n₁ ↦ by
            by_cases hm : memA1c K M n n₁ (n - n₁) <;>
              simp only [hm, ↓reduceIte, le_rfl, norm_zero]
            positivity
      have hN12_bd : ∀ s ∈ Icc (0 : ℝ) t', (∑' n₁ : ℤ, ‖if memA1c K M n n₁ (n - n₁) then
            oscPhase s (modulation n n₁ (n - n₁)) *
              (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁) else 0‖) ≤ R0 ^ 2 := by
        intro s hs
        have hcs := cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
          (hv_l2 s.toNNReal) ((Equiv.subLeft n).summable_iff.2 (hv_l2 s.toNNReal))
        have hle1 : (∑' n₁ : ℤ, ‖if memA1c K M n n₁ (n - n₁) then
            oscPhase s (modulation n n₁ (n - n₁)) *
              (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁) else 0‖) ≤
            ∑' n₁ : ℤ, ‖(v s.toNNReal ω).coeff n₁‖ * ‖(v s.toNNReal ω).coeff (n - n₁)‖ :=
          (hN12_sum s hs).norm.tsum_le_tsum (fun n₁ ↦ by
            by_cases hm : memA1c K M n n₁ (n - n₁)
            · simp [hm, norm_oscPhase]
            · simp only [hm, ↓reduceIte, norm_zero]; positivity) hcs.1
        refine hle1.trans ?_
        have hshift : (∑' i : ℤ, ‖(v s.toNNReal ω).coeff (n - i)‖ ^ 2) =
            ∑' m : ℤ, ‖(v s.toNNReal ω).coeff m‖ ^ 2 :=
          (Equiv.subLeft n).tsum_eq (fun m ↦ ‖(v s.toNNReal ω).coeff m‖ ^ 2)
        have htsum_v : (∑' m : ℤ, ‖(v s.toNNReal ω).coeff m‖ ^ 2) ≤ R0 ^ 2 := by
          have heq : (∑' m : ℤ, ‖(v s.toNNReal ω).coeff m‖ ^ 2) = ‖v s.toNNReal ω‖ ^ 2 := by
            rw [← l2sNorm_coeff_realHSpaceZero (v s.toNNReal ω), l2sNorm_sq]
            simp [TauCeti.CircleSobolev.weight_zero_left]
          rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (hv_s_le s hs) 2
        refine (pow_le_pow_iff_left₀
          (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg R0)
          two_ne_zero).1 (hcs.2.trans ?_)
        simp only [Equiv.subLeft_apply]
        rw [hshift, sq (R0 ^ 2)]
        exact mul_le_mul htsum_v htsum_v (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg R0)
      have hlim_N12 : Tendsto (fun L : ℕ ↦ (-Complex.I * (n : ℂ)) *
          ∫ s in Icc (0 : ℝ) t', ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
            (if memA1c K M n n₁ (n - n₁) then
              oscPhase s (modulation n n₁ (n - n₁)) *
                (v s.toNNReal ω).coeff n₁ * (v s.toNNReal ω).coeff (n - n₁)
            else 0) else 0) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t',
            opN12Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)) := by
        simpa only [← integral_const_mul, opN12Coeff_def] using
          (tendsto_setIntegral_tsum_filter_atTop hN12_sum hN12_bd hP1 hsm_N12).const_mul
            (-Complex.I * (n : ℂ))
      have hint_N12 : IntegrableOn
          (fun s : ℝ ↦ opN12Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)
          (Icc (0 : ℝ) t') := by
        exact IntegrableOn.congr_fun
          ((integrableOn_tsum_of_limit hN12_sum hN12_bd hP1 hsm_N12).const_mul
          (-Complex.I * (n : ℂ))) (fun s _ ↦ by rw [opN12Coeff_def]) measurableSet_Icc
      have hlim_B2_t : Tendsto (fun L : ℕ ↦ ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
            (if memA1c K M n n₁ (n - n₁) then
              oscPhase t' (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                (v (min t (τ ω)) ω).coeff n₁ * (v (min t (τ ω)) ω).coeff (n - n₁)
            else 0) else 0) atTop
          (𝓝 (opB2Coeff K M t' (v (min t (τ ω)) ω).coeff (v (min t (τ ω)) ω).coeff n)) := by
        simpa only [opB2Coeff_def] using tendsto_tsum_filter_atTop
          ((opB2Coeff_l2s_bound le_rfl hKpos M t'
            (summable_coeff_realHSpaceZero (v (min t (τ ω)) ω))
            (summable_coeff_realHSpaceZero (v (min t (τ ω)) ω))).1 n) hP1
      have hlim_B2_0 : Tendsto (fun L : ℕ ↦ ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
            (if memA1c K M n n₁ (n - n₁) then
              oscPhase 0 (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                u₀.coeff n₁ * u₀.coeff (n - n₁)
            else 0) else 0) atTop (𝓝 (opB2Coeff K M 0 u₀.coeff u₀.coeff n)) := by
        simpa only [opB2Coeff_def] using tendsto_tsum_filter_atTop
          ((opB2Coeff_l2s_bound le_rfl hKpos M 0
            (summable_coeff_realHSpaceZero u₀) (summable_coeff_realHSpaceZero u₀)).1 n) hP1
      have hsm_N2 : ∀ L : ℕ, AEStronglyMeasurable
          (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ) then
            (if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                (v s.toNNReal ω).coeff (n - p.1 - p.2)
            else 0) else 0) (volume.restrict (Icc (0 : ℝ) t')) := fun L ↦ by
        have hne : (2 * Complex.I / 3 : ℂ) ≠ 0 :=
          div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)
        have hc_mul : ContinuousOn
            (fun s : ℝ ↦ (2 * Complex.I / 3) *
              ∑' p : ℤ × ℤ, if |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ) then
                (if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
                  oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                    ((n - p.1 - p.2 : ℤ) : ℂ) *
                    (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                    (v s.toNNReal ω).coeff (n - p.1 - p.2)
                else 0) else 0) (Icc (0 : ℝ) t') := by
          have hc_sum : ContinuousOn
              (fun s : ℝ ↦ ∑ n₁ ∈ step1Finset L K M n,
                -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
                  (oscPhase s (modulation n n₁ (n - n₁)) * ((v s.toNNReal ω).coeff n₁ *
                        opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (n - n₁) +
                      (v s.toNNReal ω).coeff (n - n₁) *
                        opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n₁)))
              (Icc (0 : ℝ) t') :=
            continuousOn_finset_sum_local (step1Finset L K M n) fun n₁ _ ↦
              continuousOn_const.mul ((continuous_oscPhase _).continuousOn.mul
                (((hc_mode n₁).mul (hc_opN1 (n - n₁))).add
                  ((hc_mode (n - n₁)).mul (hc_opN1 n₁))))
          refine hc_sum.congr fun s _ ↦ ?_
          exact (step1_drift_trunc_eq L hK0 M s (v s.toNNReal ω).2 (hv_l2 s.toNNReal) n).symm
        exact ((hc_mul.const_smul (2 * Complex.I / 3 : ℂ)⁻¹).congr fun s _ ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]
          exact (inv_mul_cancel_left₀ hne _).symm).aestronglyMeasurable measurableSet_Icc
      have hN2_sum : ∀ s ∈ Icc (0 : ℝ) t', Summable (fun p : ℤ × ℤ ↦
          if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
              (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
              (v s.toNNReal ω).coeff (n - p.1 - p.2) else 0) :=
        fun s _ ↦ summable_opN2Coeff_terms K M s (hv_l2 s.toNNReal) (hv_l2 s.toNNReal)
          (hv_l2 s.toNNReal) n
      have hN2_bd : ∀ s ∈ Icc (0 : ℝ) t', _ ≤
          2 * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * R0 ^ 3 :=
        fun s hs ↦ tsum_norm_opN2_le K M s hR0 (hv_s_le s hs) n
      have hlim_N2 : Tendsto (fun L : ℕ ↦ (2 * Complex.I / 3) *
          ∫ s in Icc (0 : ℝ) t', ∑' p : ℤ × ℤ,
            if |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ) then
              (if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
                oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                  ((n - p.1 - p.2 : ℤ) : ℂ) *
                  (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                  (v s.toNNReal ω).coeff (n - p.1 - p.2)
              else 0) else 0) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t', opN2Coeff K M s (v s.toNNReal ω).coeff
            (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)) := by
        simpa only [← integral_const_mul, opN2Coeff_def] using
          (tendsto_setIntegral_tsum_filter_atTop hN2_sum hN2_bd hP_N2 hsm_N2).const_mul
            (2 * Complex.I / 3 : ℂ)
      have hint_N2 : IntegrableOn
          (fun s : ℝ ↦ opN2Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
            (v s.toNNReal ω).coeff n) (Icc (0 : ℝ) t') := by
        exact IntegrableOn.congr_fun
          ((integrableOn_tsum_of_limit hN2_sum hN2_bd hP_N2 hsm_N2).const_mul
          (2 * Complex.I / 3 : ℂ)) (fun s _ ↦ by rw [opN2Coeff_def]) measurableSet_Icc
      have hsm_Q2 : ∀ L : ℕ, AEStronglyMeasurable
          (fun s : ℝ ↦ ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
            (if memA1c K M n n₁ (n - n₁) then
              oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * phiPhiStar Φ0 n₁ (n - n₁)
            else 0) else 0) (volume.restrict (Icc (0 : ℝ) t')) := fun L ↦ by
        have hfin : (fun s : ℝ ↦ ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
            (if memA1c K M n n₁ (n - n₁) then
              oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * phiPhiStar Φ0 n₁ (n - n₁)
            else 0) else 0) =
            fun s : ℝ ↦ ∑ n₁ ∈ step1Finset L K M n,
              oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
                phiPhiStar Φ0 n₁ (n - n₁) :=
          funext fun s ↦ (sum_step1Finset_eq_tsum L K M n _).symm
        rw [hfin]
        exact (continuousOn_finset_sum_local _ fun _ _ ↦
          (((continuous_oscPhase _).continuousOn.div_const _).mul
            continuousOn_const)).aestronglyMeasurable measurableSet_Icc
      have hQ2_sum : ∀ s ∈ Icc (0 : ℝ) t', Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
            oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
              phiPhiStar Φ0 n₁ (n - n₁) else 0) :=
        fun s _ ↦ (opQ2Coeff_l2s_bound le_rfl K M s Φ0 hΦ0).1 n
      have hQ2_bd : ∀ s ∈ Icc (0 : ℝ) t', (∑' n₁ : ℤ, ‖if memA1c K M n n₁ (n - n₁) then
            oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
              phiPhiStar Φ0 n₁ (n - n₁) else 0‖) ≤
          ∑' n₁ : ℤ, ‖if memA1c K M n n₁ (n - n₁) then
            oscPhase 0 (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
              phiPhiStar Φ0 n₁ (n - n₁) else 0‖ := fun s _ ↦ by
        refine le_of_eq (tsum_congr fun n₁ ↦ ?_)
        by_cases hm : memA1c K M n n₁ (n - n₁) <;>
          simp [hm, norm_oscPhase]
      have hlim_Q2 : Tendsto (fun L : ℕ ↦ (-(1 / 3 : ℂ)) *
          ∫ s in Icc (0 : ℝ) t', ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
            (if memA1c K M n n₁ (n - n₁) then
              oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * phiPhiStar Φ0 n₁ (n - n₁)
            else 0) else 0) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t', opQ2Coeff K M s Φ0 n)) := by
        simpa only [← integral_const_mul, opQ2Coeff_def] using
          (tendsto_setIntegral_tsum_filter_atTop hQ2_sum hQ2_bd hP1 hsm_Q2).const_mul (-(1 / 3 : ℂ))
      have hint_Q2 : IntegrableOn (fun s : ℝ ↦ opQ2Coeff K M s Φ0 n) (Icc (0 : ℝ) t') := by
        exact IntegrableOn.congr_fun
          ((integrableOn_tsum_of_limit hQ2_sum hQ2_bd hP1 hsm_Q2).const_mul
          (-(1 / 3 : ℂ))) (fun s _ ↦ by rw [opQ2Coeff_def]) measurableSet_Icc
      have hsm_N22 : ∀ L : ℕ, AEStronglyMeasurable
          (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                (v s.toNNReal ω).coeff (n - p.1 - p.2)
            else 0) else 0) (volume.restrict (Icc (0 : ℝ) t')) := fun L ↦ by
        have hfin : (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                (v s.toNNReal ω).coeff (n - p.1 - p.2)
            else 0) else 0) =
            fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n,
              oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                (v s.toNNReal ω).coeff (n - p.1 - p.2) :=
          funext fun s ↦ (sum_step2Finset_eq_tsum L K M n _).symm
        rw [hfin]
        exact (continuousOn_finset_sum_local _ fun p _ ↦
          (((((continuous_oscPhase _).continuousOn.div_const _).mul (hc_mode p.1)).mul
            (hc_mode p.2)).mul (hc_mode (n - p.1 - p.2)))).aestronglyMeasurable measurableSet_Icc
      have hN22_sum : ∀ s ∈ Icc (0 : ℝ) t', Summable (fun p : ℤ × ℤ ↦
          if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
              (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
              (v s.toNNReal ω).coeff (n - p.1 - p.2) else 0) :=
        fun s hs ↦ Summable.of_norm_bounded (hN2_sum s hs).norm fun p ↦ by
          by_cases hm : memA2c K M n p.1 p.2 (n - p.1 - p.2)
          · obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := (memA2c_iff _ _ _ _ _ _).1 hm
            have hn2 : memN2 K M n p.1 p.2 (n - p.1 - p.2) :=
              (memN2_iff _ _ _ _ _ _).2 ⟨h1, h2, h3, h4, h5, h7, h8⟩
            simp [hm, hn2]
          · simp [hm, norm_nonneg]
      have hN22_bd : ∀ s ∈ Icc (0 : ℝ) t', _ ≤
          2 * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * R0 ^ 3 := fun s hs ↦
        ((hN22_sum s hs).norm.tsum_le_tsum (fun p ↦ by
          by_cases hm : memA2c K M n p.1 p.2 (n - p.1 - p.2)
          · obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := (memA2c_iff _ _ _ _ _ _).1 hm
            have hn2 : memN2 K M n p.1 p.2 (n - p.1 - p.2) :=
              (memN2_iff _ _ _ _ _ _).2 ⟨h1, h2, h3, h4, h5, h7, h8⟩
            simp [hm, hn2]
          · simp [hm, norm_nonneg]) (hN2_sum s hs).norm).trans (hN2_bd s hs)
      have hlim_N22 : Tendsto (fun L : ℕ ↦ (2 * Complex.I / 3) *
          ∫ s in Icc (0 : ℝ) t', ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2 *
                (v s.toNNReal ω).coeff (n - p.1 - p.2)
            else 0) else 0) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t', opN22Coeff K M s (v s.toNNReal ω).coeff
            (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)) := by
        simpa only [← integral_const_mul, opN22Coeff_def] using
          (tendsto_setIntegral_tsum_filter_atTop hN22_sum hN22_bd hP2 hsm_N22).const_mul
            (2 * Complex.I / 3 : ℂ)
      have hint_N22 : IntegrableOn
          (fun s : ℝ ↦ opN22Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
            (v s.toNNReal ω).coeff n) (Icc (0 : ℝ) t') := by
        exact IntegrableOn.congr_fun
          ((integrableOn_tsum_of_limit hN22_sum hN22_bd hP2 hsm_N22).const_mul
          (2 * Complex.I / 3 : ℂ)) (fun s _ ↦ by rw [opN22Coeff_def]) measurableSet_Icc
      have hlim_B3_t : Tendsto (fun L : ℕ ↦ (-(2 / 9 : ℂ)) *
          ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase t' (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                (v (min t (τ ω)) ω).coeff p.1 * (v (min t (τ ω)) ω).coeff p.2 *
                (v (min t (τ ω)) ω).coeff (n - p.1 - p.2)
            else 0) else 0) atTop
          (𝓝 (opB3Coeff K M t' (v (min t (τ ω)) ω).coeff (v (min t (τ ω)) ω).coeff
            (v (min t (τ ω)) ω).coeff n)) := by
        simpa only [opB3Coeff_def] using (tendsto_tsum_filter_atTop
          ((opB3Coeff_l2s_bound le_rfl hKpos M t'
            (summable_coeff_realHSpaceZero (v (min t (τ ω)) ω))
            (summable_coeff_realHSpaceZero (v (min t (τ ω)) ω))
            (summable_coeff_realHSpaceZero (v (min t (τ ω)) ω))).1 n) hP2).const_mul (-(2 / 9 : ℂ))
      have hlim_B3_0 : Tendsto (fun L : ℕ ↦ (-(2 / 9 : ℂ)) *
          ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase 0 (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) * u₀.coeff p.1 * u₀.coeff p.2 * u₀.coeff (n - p.1 - p.2)
            else 0) else 0) atTop (𝓝 (opB3Coeff K M 0 u₀.coeff u₀.coeff u₀.coeff n)) := by
        simpa only [opB3Coeff_def] using (tendsto_tsum_filter_atTop
          ((opB3Coeff_l2s_bound le_rfl hKpos M 0
            (summable_coeff_realHSpaceZero u₀) (summable_coeff_realHSpaceZero u₀)
            (summable_coeff_realHSpaceZero u₀)).1 n) hP2).const_mul (-(2 / 9 : ℂ))
      have hsm_N31 : ∀ L : ℕ, AEStronglyMeasurable
          (fun s : ℝ ↦ ∑' p : ℤ × ℤ × ℤ, if |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) then
            (if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
              (((p.1 + p.2.1 : ℤ) : ℂ) *
                oscPhase s (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
                  (p.1 + p.2.1) * p.1 * p.2.1))) /
                  (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                    ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                (v s.toNNReal ω).coeff p.2.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
            else 0) else 0) (volume.restrict (Icc (0 : ℝ) t')) := fun L ↦ by
        have hne : (-(4 * Complex.I / 9) : ℂ) ≠ 0 :=
          neg_ne_zero.2 (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num))
        have hc_mul : ContinuousOn
            (fun s : ℝ ↦ -(4 * Complex.I / 9) *
              ∑' p : ℤ × ℤ × ℤ, if |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) then
                (if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
                  (((p.1 + p.2.1 : ℤ) : ℂ) *
                    oscPhase s (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
                      (p.1 + p.2.1) * p.1 * p.2.1))) /
                      (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                        ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
                    (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                    (v s.toNNReal ω).coeff p.2.2 *
                    (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
                else 0) else 0) (Icc (0 : ℝ) t') := by
          refine (continuousOn_finset_sum_local (step2Finset L K M n) fun q _ ↦
            continuousOn_const.mul ((continuous_oscPhase _).continuousOn.mul
              ((((hc_mode q.2).mul (hc_mode (n - q.1 - q.2))).mul (hc_opN1 q.1)).add
                (((hc_mode q.1).mul (hc_mode (n - q.1 - q.2))).mul (hc_opN1 q.2))))).congr
            fun s _ ↦ (step2_drift_N31_trunc_eq L hK0 M s (v s.toNNReal ω).2
              (hv_l2 s.toNNReal) n).symm
        exact ((hc_mul.const_smul (-(4 * Complex.I / 9) : ℂ)⁻¹).congr fun s _ ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]
          exact (inv_mul_cancel_left₀ hne _).symm).aestronglyMeasurable measurableSet_Icc
      have hN31_sum : ∀ s ∈ Icc (0 : ℝ) t', _ := fun s _ ↦ (opN31Coeff_l2s_bound le_rfl hK0 M s
          (summable_coeff_realHSpaceZero (v s.toNNReal ω))
          (summable_coeff_realHSpaceZero (v s.toNNReal ω))
          (summable_coeff_realHSpaceZero (v s.toNNReal ω))
          (summable_coeff_realHSpaceZero (v s.toNNReal ω))).1 n
      have hN31_bd : ∀ s ∈ Icc (0 : ℝ) t', _ :=
        fun s hs ↦ tsum_norm_opN31_le hK0 M s hR0 (hv_s_le s hs) n
      have hlim_N31 : Tendsto (fun L : ℕ ↦ (-(4 * Complex.I / 9)) *
          ∫ s in Icc (0 : ℝ) t', ∑' p : ℤ × ℤ × ℤ,
            if |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) then
              (if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
                (((p.1 + p.2.1 : ℤ) : ℂ) *
                  oscPhase s (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
                    (p.1 + p.2.1) * p.1 * p.2.1))) /
                    (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                      ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
                  (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                  (v s.toNNReal ω).coeff p.2.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
              else 0) else 0) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t', opN31Coeff K M s (v s.toNNReal ω).coeff
            (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)) := by
        simpa only [← integral_const_mul, opN31Coeff_def] using
          (tendsto_setIntegral_tsum_filter_atTop hN31_sum hN31_bd hP31 hsm_N31).const_mul
            (-(4 * Complex.I / 9 : ℂ))
      have hint_N31 : IntegrableOn (fun s : ℝ ↦ opN31Coeff K M s (v s.toNNReal ω).coeff
          (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)
          (Icc (0 : ℝ) t') := by
        exact IntegrableOn.congr_fun
          ((integrableOn_tsum_of_limit hN31_sum hN31_bd hP31 hsm_N31).const_mul
          (-(4 * Complex.I / 9 : ℂ)))
          (fun s _ ↦ by rw [opN31Coeff_def]) measurableSet_Icc
      have hsm_N32 : ∀ L : ℕ, AEStronglyMeasurable
          (fun s : ℝ ↦ ∑' p : ℤ × ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) then
            (if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
              oscPhase s (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
                  (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
                  (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
                (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                (v s.toNNReal ω).coeff p.2.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
            else 0) else 0) (volume.restrict (Icc (0 : ℝ) t')) := fun L ↦ by
        have hne : (-(2 * Complex.I / 9) : ℂ) ≠ 0 :=
          neg_ne_zero.2 (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num))
        have hc_mul : ContinuousOn
            (fun s : ℝ ↦ -(2 * Complex.I / 9) *
              ∑' p : ℤ × ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) then
                (if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
                  oscPhase s (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
                      (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
                      (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
                    (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                    (v s.toNNReal ω).coeff p.2.2 *
                    (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
                else 0) else 0) (Icc (0 : ℝ) t') := by
          refine (continuousOn_finset_sum_local (step2Finset L K M n) fun q _ ↦
            continuousOn_const.mul ((continuous_oscPhase _).continuousOn.mul
              (((hc_mode q.1).mul (hc_mode q.2)).mul (hc_opN1 (n - q.1 - q.2))))).congr
            fun s _ ↦ (step2_drift_N32_trunc_eq L hK0 M s (v s.toNNReal ω).2
              (hv_l2 s.toNNReal) n).symm
        exact ((hc_mul.const_smul (-(2 * Complex.I / 9) : ℂ)⁻¹).congr fun s _ ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]
          exact (inv_mul_cancel_left₀ hne _).symm).aestronglyMeasurable measurableSet_Icc
      have hN32_sum : ∀ s ∈ Icc (0 : ℝ) t', _ := fun s _ ↦ (opN32Coeff_l2s_bound le_rfl hK0 M s
          (summable_coeff_realHSpaceZero (v s.toNNReal ω))
          (summable_coeff_realHSpaceZero (v s.toNNReal ω))
          (summable_coeff_realHSpaceZero (v s.toNNReal ω))
          (summable_coeff_realHSpaceZero (v s.toNNReal ω))).1 n
      have hN32_bd : ∀ s ∈ Icc (0 : ℝ) t', _ :=
        fun s hs ↦ tsum_norm_opN32_le hK0 M s hR0 (hv_s_le s hs) n
      have hlim_N32 : Tendsto (fun L : ℕ ↦ (-(2 * Complex.I / 9)) *
          ∫ s in Icc (0 : ℝ) t', ∑' p : ℤ × ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) then
              (if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
                oscPhase s (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
                    (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
                    (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
                  (v s.toNNReal ω).coeff p.1 * (v s.toNNReal ω).coeff p.2.1 *
                  (v s.toNNReal ω).coeff p.2.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2.1 - p.2.2)
              else 0) else 0) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t', opN32Coeff K M s (v s.toNNReal ω).coeff
            (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)) := by
        simpa only [← integral_const_mul, opN32Coeff_def] using
          (tendsto_setIntegral_tsum_filter_atTop hN32_sum hN32_bd hP32 hsm_N32).const_mul
            (-(2 * Complex.I / 9 : ℂ))
      have hint_N32 : IntegrableOn (fun s : ℝ ↦ opN32Coeff K M s (v s.toNNReal ω).coeff
          (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)
          (Icc (0 : ℝ) t') := by
        exact IntegrableOn.congr_fun
          ((integrableOn_tsum_of_limit hN32_sum hN32_bd hP32 hsm_N32).const_mul
          (-(2 * Complex.I / 9 : ℂ)))
          (fun s _ ↦ by rw [opN32Coeff_def]) measurableSet_Icc
      have hsm_Q31 : ∀ L : ℕ, AEStronglyMeasurable
          (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                  (n - p.1 - p.2) ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2
            else 0) else 0) (volume.restrict (Icc (0 : ℝ) t')) := fun L ↦ by
        have hfin : (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                  (n - p.1 - p.2) ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2
            else 0) else 0) =
            fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n,
              oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                  (n - p.1 - p.2) ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2 :=
          funext fun s ↦ (sum_step2Finset_eq_tsum L K M n _).symm
        rw [hfin]
        exact (continuousOn_finset_sum_local _ fun p _ ↦
          ((((continuous_oscPhase _).continuousOn.div_const _).mul continuousOn_const).mul
            (hc_mode p.2))).aestronglyMeasurable measurableSet_Icc
      have hQ31_sum : ∀ s ∈ Icc (0 : ℝ) t', _ := fun s _ ↦ (opQ31Coeff_l2s_bound le_rfl hK0 M s
          (summable_coeff_realHSpaceZero (v s.toNNReal ω)) Φ0 hΦ0).1 n
      have hQ31_bd : ∀ s ∈ Icc (0 : ℝ) t', _ :=
        fun s hs ↦ tsum_norm_opQ31_le hK0 M s hR0 (hv_s_le s hs) hΦ0 n
      have hlim_Q31 : Tendsto (fun L : ℕ ↦ (4 / 9 : ℂ) *
          ∫ s in Icc (0 : ℝ) t', ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                  (n - p.1 - p.2) ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                phiPhiStar Φ0 p.1 (n - p.1 - p.2) * (v s.toNNReal ω).coeff p.2
            else 0) else 0) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t', opQ31Coeff K M s (v s.toNNReal ω).coeff Φ0 n)) := by
        simpa only [← integral_const_mul, opQ31Coeff_def] using
          (tendsto_setIntegral_tsum_filter_atTop hQ31_sum hQ31_bd hP2 hsm_Q31).const_mul (4 / 9 : ℂ)
      have hint_Q31 : IntegrableOn
          (fun s : ℝ ↦ opQ31Coeff K M s (v s.toNNReal ω).coeff Φ0 n) (Icc (0 : ℝ) t') := by
        exact IntegrableOn.congr_fun
          ((integrableOn_tsum_of_limit hQ31_sum hQ31_bd hP2 hsm_Q31).const_mul
          (4 / 9 : ℂ)) (fun s _ ↦ by rw [opQ31Coeff_def]) measurableSet_Icc
      have hsm_Q32 : ∀ L : ℕ, AEStronglyMeasurable
          (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2)
            else 0) else 0) (volume.restrict (Icc (0 : ℝ) t')) := fun L ↦ by
        have hfin : (fun s : ℝ ↦ ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2)
            else 0) else 0) =
            fun s : ℝ ↦ ∑ p ∈ step2Finset L K M n,
              oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2) :=
          funext fun s ↦ (sum_step2Finset_eq_tsum L K M n _).symm
        rw [hfin]
        exact (continuousOn_finset_sum_local _ fun p _ ↦
          ((((continuous_oscPhase _).continuousOn.div_const _).mul continuousOn_const).mul
            (hc_mode (n - p.1 - p.2)))).aestronglyMeasurable measurableSet_Icc
      have hQ32_sum : ∀ s ∈ Icc (0 : ℝ) t', _ := fun s _ ↦ (opQ32Coeff_l2s_bound le_rfl hK0 M s
          (summable_coeff_realHSpaceZero (v s.toNNReal ω)) Φ0 hΦ0).1 n
      have hQ32_bd : ∀ s ∈ Icc (0 : ℝ) t', _ :=
        fun s hs ↦ tsum_norm_opQ32_le hK0 M s hR0 (hv_s_le s hs) hΦ0 n
      have hlim_Q32 : Tendsto (fun L : ℕ ↦ (2 / 9 : ℂ) *
          ∫ s in Icc (0 : ℝ) t', ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
            (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
              oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
                (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                  ((n - p.2 : ℤ) : ℂ)) *
                phiPhiStar Φ0 p.1 p.2 * (v s.toNNReal ω).coeff (n - p.1 - p.2)
            else 0) else 0) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t', opQ32Coeff K M s (v s.toNNReal ω).coeff Φ0 n)) := by
        simpa only [← integral_const_mul, opQ32Coeff_def] using
          (tendsto_setIntegral_tsum_filter_atTop hQ32_sum hQ32_bd hP2 hsm_Q32).const_mul (2 / 9 : ℂ)
      have hint_Q32 : IntegrableOn
          (fun s : ℝ ↦ opQ32Coeff K M s (v s.toNNReal ω).coeff Φ0 n) (Icc (0 : ℝ) t') := by
        exact IntegrableOn.congr_fun
          ((integrableOn_tsum_of_limit hQ32_sum hQ32_bd hP2 hsm_Q32).const_mul
          (2 / 9 : ℂ)) (fun s _ ↦ by rw [opQ32Coeff_def]) measurableSet_Icc
      -- Assemble J_tot L t ω → W_tot t ω
      have hJ_comb : Tendsto (fun L : ℕ ↦ J_tot L t ω) atTop (𝓝
          (((((∫ s in Icc (0 : ℝ) t',
                opN12Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
              (opB2Coeff K M t' (v (min t (τ ω)) ω).coeff (v (min t (τ ω)) ω).coeff n -
                opB2Coeff K M 0 u₀.coeff u₀.coeff n)) -
            ∫ s in Icc (0 : ℝ) t', opN2Coeff K M s (v s.toNNReal ω).coeff
              (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
            ∫ s in Icc (0 : ℝ) t', opQ2Coeff K M s Φ0 n) +
          ((((((∫ s in Icc (0 : ℝ) t', opN22Coeff K M s (v s.toNNReal ω).coeff
                  (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
                (opB3Coeff K M t' (v (min t (τ ω)) ω).coeff (v (min t (τ ω)) ω).coeff
                    (v (min t (τ ω)) ω).coeff n - opB3Coeff K M 0 u₀.coeff u₀.coeff u₀.coeff n)) -
              ∫ s in Icc (0 : ℝ) t', opN31Coeff K M s (v s.toNNReal ω).coeff
                (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
              ∫ s in Icc (0 : ℝ) t', opN32Coeff K M s (v s.toNNReal ω).coeff
                (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
              ∫ s in Icc (0 : ℝ) t', opQ31Coeff K M s (v s.toNNReal ω).coeff Φ0 n) -
            ∫ s in Icc (0 : ℝ) t', opQ32Coeff K M s (v s.toNNReal ω).coeff Φ0 n))) :=
        ((((hlim_N12.sub (hlim_B2_t.sub hlim_B2_0)).sub hlim_N2).sub hlim_Q2).add
          ((((((hlim_N22.sub (hlim_B3_t.sub hlim_B3_0)).sub hlim_N31).sub hlim_N32).sub
            hlim_Q31).sub hlim_Q32))).congr fun L ↦ by
              dsimp only [J_tot]; rw [hstep1_L L, hstep2_L L]
      suffices heq_W :
          ((((∫ s in Icc (0 : ℝ) t',
                opN12Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
              (opB2Coeff K M t' (v (min t (τ ω)) ω).coeff (v (min t (τ ω)) ω).coeff n -
                opB2Coeff K M 0 u₀.coeff u₀.coeff n)) -
            ∫ s in Icc (0 : ℝ) t', opN2Coeff K M s (v s.toNNReal ω).coeff
              (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
            ∫ s in Icc (0 : ℝ) t', opQ2Coeff K M s Φ0 n) +
          ((((((∫ s in Icc (0 : ℝ) t', opN22Coeff K M s (v s.toNNReal ω).coeff
                  (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
                (opB3Coeff K M t' (v (min t (τ ω)) ω).coeff (v (min t (τ ω)) ω).coeff
                    (v (min t (τ ω)) ω).coeff n - opB3Coeff K M 0 u₀.coeff u₀.coeff u₀.coeff n)) -
              ∫ s in Icc (0 : ℝ) t', opN31Coeff K M s (v s.toNNReal ω).coeff
                (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
              ∫ s in Icc (0 : ℝ) t', opN32Coeff K M s (v s.toNNReal ω).coeff
                (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) -
              ∫ s in Icc (0 : ℝ) t', opQ31Coeff K M s (v s.toNNReal ω).coeff Φ0 n) -
            ∫ s in Icc (0 : ℝ) t', opQ32Coeff K M s (v s.toNNReal ω).coeff Φ0 n) =
          W_tot t ω by
        rwa [heq_W] at hJ_comb
      have hduhamel := (isSKdVMildSolOn_iff_interaction_coeff M (hτ_le ω) u₀
        (stochConvZeroOfInter 0 Ψinter) u ω (hu_cont ω)).1 hsol n (min t (τ ω))
        (min_le_right t (τ ω))
      have hpsi_eq : (interactionRep (stochConvZeroOfInter 0 Ψinter) (min t (τ ω)) ω).coeff n =
          (Ψinter (min t (τ ω)) ω).coeff n := by
        rw [interactionRep_apply, stochConvZeroOfInter_apply, ← airyGroupRealZero_add,
          neg_add_cancel, airyGroupRealZero_zero]
      have hduhamel' : (v (min t (τ ω)) ω).coeff n =
          u₀.coeff n + (∫ s in Icc (0 : ℝ) t',
              opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) +
            (Ψinter (min t (τ ω)) ω).coeff n := by
        dsimp only [v] at hduhamel ⊢
        rw [hduhamel, hpsi_eq]
        congr 2
        exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [Real.coe_toNNReal s hs.1]
      have hint_opN1 : IntegrableOn
          (fun s : ℝ ↦ opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)
          (Icc (0 : ℝ) t') := (hc_opN1 n).integrableOn_Icc
      have hint_N11 : IntegrableOn
          (fun s : ℝ ↦ opN11Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n)
          (Icc (0 : ℝ) t') := (hint_opN1.sub hint_N12).congr_fun (fun s _ ↦ by
          dsimp only [Pi.sub_apply]
          have hv0_s : (v s.toNNReal ω).coeff 0 = 0 := (v s.toNNReal ω).2
          linear_combination (opN1Coeff_eq_add K M s hv0_s hv0_s
            (hv_l2 s.toNNReal) (hv_l2 s.toNNReal) n)) measurableSet_Icc
      have hint_N21 : IntegrableOn
          (fun s : ℝ ↦ opN21Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
            (v s.toNNReal ω).coeff n) (Icc (0 : ℝ) t') :=
        (hint_N2.sub hint_N22).congr_fun (fun s _ ↦ by
          dsimp only [Pi.sub_apply]
          linear_combination (opN2Coeff_eq_add K M s (hv_l2 s.toNNReal) (hv_l2 s.toNNReal)
            (hv_l2 s.toNNReal) n)) measurableSet_Icc
      have hN1_split : (∫ s in Icc (0 : ℝ) t',
            opN1Coeff M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) =
          (∫ s in Icc (0 : ℝ) t',
            opN11Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) +
          (∫ s in Icc (0 : ℝ) t',
            opN12Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) :=
        (setIntegral_congr_fun measurableSet_Icc fun s _ ↦
          opN1Coeff_eq_add K M s (v s.toNNReal ω).2 (v s.toNNReal ω).2
            (hv_l2 s.toNNReal) (hv_l2 s.toNNReal) n).trans (integral_add hint_N11 hint_N12)
      have hN2_split : (∫ s in Icc (0 : ℝ) t',
            opN2Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
              (v s.toNNReal ω).coeff n) =
          (∫ s in Icc (0 : ℝ) t', opN21Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
              (v s.toNNReal ω).coeff n) + (∫ s in Icc (0 : ℝ) t',
            opN22Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
              (v s.toNNReal ω).coeff n) := (setIntegral_congr_fun measurableSet_Icc fun s _ ↦
          opN2Coeff_eq_add K M s (hv_l2 s.toNNReal) (hv_l2 s.toNNReal) (hv_l2 s.toNNReal) n).trans
          (integral_add hint_N21 hint_N22)
      have hb_t : (nfBoundary K M t' (v (min t (τ ω)) ω)).coeff n =
          opB2Coeff K M t' (v (min t (τ ω)) ω).coeff (v (min t (τ ω)) ω).coeff n +
          opB3Coeff K M t' (v (min t (τ ω)) ω).coeff (v (min t (τ ω)) ω).coeff
            (v (min t (τ ω)) ω).coeff n := by
        simp [nfBoundary, coeff_opB2 le_rfl hK0, coeff_opB3 le_rfl hK0]
      have hb_0 : (nfBoundary K M 0 u₀).coeff n =
          opB2Coeff K M 0 u₀.coeff u₀.coeff n + opB3Coeff K M 0 u₀.coeff u₀.coeff u₀.coeff n := by
        simp [nfBoundary, coeff_opB2 le_rfl hK0, coeff_opB3 le_rfl hK0]
      have h12 := hint_N11.fun_add hint_N21
      have h123 := h12.fun_add hint_N31
      have h1234 := h123.fun_add hint_N32
      have h12345 := h1234.fun_add hint_Q2
      have h123456 := h12345.fun_add hint_Q31
      have hdrift_int : (∫ s in Icc (0 : ℝ) t', (nfDrift K M s Φ0 (v s.toNNReal ω)).coeff n) =
          (∫ s in Icc (0 : ℝ) t',
            opN11Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) +
          (∫ s in Icc (0 : ℝ) t', opN21Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
              (v s.toNNReal ω).coeff n) + (∫ s in Icc (0 : ℝ) t',
            opN31Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
              (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) + (∫ s in Icc (0 : ℝ) t',
            opN32Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
              (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) +
          (∫ s in Icc (0 : ℝ) t', opQ2Coeff K M s Φ0 n) +
          (∫ s in Icc (0 : ℝ) t', opQ31Coeff K M s (v s.toNNReal ω).coeff Φ0 n) +
          (∫ s in Icc (0 : ℝ) t', opQ32Coeff K M s (v s.toNNReal ω).coeff Φ0 n) := by
        have hpt : (fun s : ℝ ↦ (nfDrift K M s Φ0 (v s.toNNReal ω)).coeff n) =
            fun s : ℝ ↦ (((((opN11Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n +
                  opN21Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                    (v s.toNNReal ω).coeff n) +
                opN31Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                  (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) +
                opN32Coeff K M s (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff
                  (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) + opQ2Coeff K M s Φ0 n) +
                opQ31Coeff K M s (v s.toNNReal ω).coeff Φ0 n) +
                opQ32Coeff K M s (v s.toNNReal ω).coeff Φ0 n := by
          funext s
          simp [nfDrift, coeff_opN11 le_rfl hK0, coeff_opN21 le_rfl hK,
            coeff_opN31 le_rfl hK0, coeff_opN32 le_rfl hK0,
            coeff_opQ2 le_rfl hK0 M s hΦ0, coeff_opQ31 le_rfl hK0 M s _ hΦ0,
            coeff_opQ32 le_rfl hK0 M s _ hΦ0]
        rw [hpt, integral_add h123456 hint_Q32, integral_add h12345 hint_Q31,
          integral_add h1234 hint_Q2, integral_add h123 hint_N32,
          integral_add h12 hint_N31, integral_add hint_N11 hint_N21]
      dsimp only [W_tot]
      change _ = (v (min t (τ ω)) ω).coeff n - u₀.coeff n -
        ((nfBoundary K M t' (v (min t (τ ω)) ω)).coeff n - (nfBoundary K M 0 u₀).coeff n) -
        (∫ r in Icc (0 : ℝ) t', (nfDrift K M r Φ0 (v r.toNNReal ω)).coeff n) -
        (Ψinter (min t (τ ω)) ω).coeff n
      rw [hduhamel', hN1_split, hN2_split, hb_t, hb_0, hdrift_int]
      ring
    have hae_eq := ae_forall_eq_of_L2_and_ae_tendsto hItot_cont hWtot_cont hItot_sm
      hJ_sm hIJ_int hIJ_lim hJW_lim
    filter_upwards [hae_eq] with ω hω t ht
    have h := hω t ht
    dsimp only [I_tot, W_tot] at h
    linear_combination -h
  refine ⟨I2, I31, I32, hI2, hI31, hI32, ?_⟩
  filter_upwards [ae_all_iff.2 hmode_all] with ω hω t ht
  refine ext_realHSpaceZero fun n ↦ ?_
  have hn := hω n t ht
  have hint_d : IntegrableOn (fun r : ℝ ↦ nfDrift K M r Φ0 (v r.toNNReal ω))
      (Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ)) :=
    ((continuousOn_nfDrift_curve_Icc le_rfl hK M hΦ0 (hv_cont ω)).mono
      (Icc_subset_Icc_right
        (NNReal.coe_le_coe.2 ((min_le_right t (τ ω)).trans (hτ_le ω))))).integrableOn_Icc
  have hcomm := (RealHSpaceZero.coeffCLM 0 n).integral_comp_comm hint_d
  simp only [RealHSpaceZero.coeffCLM_apply] at hcomm
  dsimp only [v, Φ0] at hn hcomm ⊢
  rw [RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add,
    RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add,
    RealHSpaceZero.coeff_sub, ← hcomm]
  exact hn

end StoppedDerivation

end Papers.arxiv_2610_29935
