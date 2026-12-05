module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_20866.Trajectory
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Independence.CondExp

/-!
# Measurability, Independence, L² Bounds, and Conditional Expectations for LOSCAR-SGD

Develops measurability, prefix-filtration independence, Tonelli-based $L^2$ integrability,
and conditional expectation identities for the LOSCAR-SGD iterates, gradient noise, and
disagreement terms (`arXiv:2605.20866v1`, Sections 2–4 and Appendix A).

## Main declarations

- **Measurability & adaptedness**: `measurable_localTraj`, `measurable_xRound`,
  `measurable_wLocal`, `measurable_yRound`, `measurable_zRound`, `measurable_xAvg`,
  `measurable_yAvg`, `measurable_zAvg`, `measurable_uDrift`, `measurable_vDrift`,
  `measurable_disagreementX`–`measurable_disagreementV`, `xRoundSigma_le`, `yzRoundSigma_le`,
  `xyzRoundSigma_le`, `filtrationRT_le`, `stronglyMeasurable_wLocal_filtrationRT`,
  `stronglyMeasurable_epsNoise_filtrationRT_of_lt`,
  `stronglyMeasurable_avgNoise_filtrationRT_of_lt`, `stronglyMeasurable_xAvg_xRoundSigma`.
- **Independence**: `indep_sample_filtrationRT`, `indep_sample_filtrationRT_sup_sample`,
  `indep_mask_xyzRoundSigma`, `indep_mask_yzRoundSigma`.
- **Conditional expectation & Tonelli $L^2$ infrastructure**:
  `condExp_inner_of_stronglyMeasurable_left`, `condExp_inner_ae_eq_zero_of_condExp_eq_zero`,
  `integrable_inner_of_memLp_two`, `memLp_two_comp_prodMk_of_indep`, `memLp_epsNoise`,
  `memLp_avgNoise`, `memLp_stochGrad_eval`, `memLp_localTraj`, `memLp_xRound`, `memLp_wLocal`,
  `memLp_roundStochGrad`, `integrable_disagreementX`–`integrable_disagreementV`,
  `memLp_gradient_wLocal`, `memLp_gradient_xAvg`, `memLp_avgTrueGrad`, `integrable_f_xAvg`.
- **Conditional expectation identities**: `condExp_epsNoise_filtrationRT_ae_eq_zero`,
  `condExp_epsNoise_filtrationRT_sup_sample_ae_eq_zero`,
  `condExp_avgNoise_filtrationRT_ae_eq_zero`, `condExp_epsNoise_norm_sq_filtrationRT_ae_le`,
  `condExp_stochGrad_norm_sq_filtrationRT_ae_le`, `condExp_stochGrad_filtrationRT_ae_eq`,
  `condExp_avgStochGrad_filtrationRT_ae_eq`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`, Section 2 and
Appendix A).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Private extraction helpers for standing assumption predicates -/

section Extractors

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ}
variable {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
variable {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {σ G : ℝ}

private lemma areSamplesAndMasksIndep_meas_sample (h : AreSamplesAndMasksIndep P ξ S) :
    ∀ r i t, Measurable (ξ r i t) := (areSamplesAndMasksIndep_iff.mp h).1

private lemma areSamplesAndMasksIndep_meas_mask (h : AreSamplesAndMasksIndep P ξ S) :
    ∀ r, Measurable (S r) := (areSamplesAndMasksIndep_iff.mp h).2.1

private lemma areSamplesAndMasksIndep_iIndep (h : AreSamplesAndMasksIndep P ξ S) :
    ProbabilityTheory.iIndep
      (Sum.elim
        (fun p : ℕ × Fin n × ℕ ↦ MeasurableSpace.comap (ξ p.1 p.2.1 p.2.2) inferInstance)
        (fun r : ℕ ↦ MeasurableSpace.comap (S r) inferInstance)) P :=
  (areSamplesAndMasksIndep_iff.mp h).2.2

private lemma isUnbiasedGrad_meas (h : IsUnbiasedGrad P f g ξ) :
    ∀ i, Measurable (Function.uncurry (g i)) := (isUnbiasedGrad_iff.mp h).1

private lemma isUnbiasedGrad_integral (h : IsUnbiasedGrad P f g ξ) :
    ∀ r i t x, ∫ z, g i x z ∂(P.map (ξ r i t)) = gradient f x := (isUnbiasedGrad_iff.mp h).2.2

private lemma hasBoundedVariance_meas (h : HasBoundedVariance P f g ξ σ) :
    ∀ i, Measurable (Function.uncurry (g i)) := (hasBoundedVariance_iff.mp h).1

private lemma hasBoundedVariance_le (h : HasBoundedVariance P f g ξ σ) :
    ∀ r i t x, ∫ z, ‖g i x z - gradient f x‖ ^ 2 ∂(P.map (ξ r i t)) ≤ σ ^ 2 :=
  (hasBoundedVariance_iff.mp h).2.2

private lemma hasBoundedSecondMoment_meas (h : HasBoundedSecondMoment P g ξ G) :
    ∀ i, Measurable (Function.uncurry (g i)) := (hasBoundedSecondMoment_iff.mp h).2.1

private lemma hasBoundedSecondMoment_le (h : HasBoundedSecondMoment P g ξ G) :
    ∀ r i t x, ∫ z, ‖g i x z‖ ^ 2 ∂(P.map (ξ r i t)) ≤ G ^ 2 :=
  (hasBoundedSecondMoment_iff.mp h).2.2.2

end Extractors

/-! ### Conditional expectation pull-out and Tonelli L² criterion -/

section PullOut

/-- Pull-out property for the Euclidean inner product when the left factor is strongly
measurable with respect to `m`. -/
theorem condExp_inner_of_stronglyMeasurable_left {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : StronglyMeasurable[m] u)
    (hv : Integrable v P) (huv : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P) :
    P[fun ω ↦ ⟪u ω, v ω⟫ | m] =ᵐ[P] fun ω ↦ ⟪u ω, (P[v | m]) ω⟫ :=
  condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu huv hv

/-- Orthogonality corollary: if `P[v | m] =ᵐ[P] 0` and `u` is `m`-strongly measurable, then
`P[fun ω ↦ ⟪u ω, v ω⟫ | m] =ᵐ[P] 0`. -/
theorem condExp_inner_ae_eq_zero_of_condExp_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : StronglyMeasurable[m] u)
    (hv : Integrable v P) (huv : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P)
    (hz : P[v | m] =ᵐ[P] 0) :
    P[fun ω ↦ ⟪u ω, v ω⟫ | m] =ᵐ[P] 0 := by
  filter_upwards [condExp_inner_of_stronglyMeasurable_left hu hv huv, hz] with ω h1 h2
  simp [h1, h2]

/-- The inner product of two $L^2$ random vectors is integrable. -/
theorem integrable_inner_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) P := by
  have hprod : Integrable (fun ω ↦ ‖u ω‖ * ‖v ω‖) P := hu.norm.integrable_mul hv.norm
  have hae : AEStronglyMeasurable (fun ω ↦ ⟪u ω, v ω⟫) P :=
    hu.aestronglyMeasurable.inner hv.aestronglyMeasurable
  refine hprod.mono' hae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (v ω)

/-- Tonelli $L^2$ criterion for `φ (X ω, Y ω)` when `X` is `m`-measurable, `Y` is independent
of `m`, and the second moment of `φ (x, Y)` is uniformly bounded by `C`. -/
theorem memLp_two_comp_prodMk_of_indep {Ω α β E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} (hm : m ≤ mΩ) (hX : Measurable[m] X) (hY : Measurable Y)
    (hindep : Indep (MeasurableSpace.comap Y inferInstance) m P)
    {φ : α × β → E} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, Integrable (fun z ↦ ‖φ (x, z)‖ ^ 2) (P.map Y) ∧
      ∫ z, ‖φ (x, z)‖ ^ 2 ∂(P.map Y) ≤ C) :
    MemLp (fun ω ↦ φ (X ω, Y ω)) 2 P := by
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := (hX.mono hm le_rfl).prodMk hY
  have hcomp : Measurable (fun ω ↦ φ (X ω, Y ω)) := hφ.comp hXY
  rw [memLp_two_iff_integrable_sq_norm hcomp.stronglyMeasurable.aestronglyMeasurable]
  refine ⟨(hcomp.norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) := by
    have hres := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      hm hX hY hindep MeasurableSet.univ
    rwa [Measure.restrict_univ] at hres
  have hen : (fun ω ↦ ‖‖φ (X ω, Y ω)‖ ^ 2‖ₑ) =
      fun ω ↦ ENNReal.ofReal (‖φ (X ω, Y ω)‖ ^ 2) := by
    ext ω; exact Real.eNorm_of_nonneg (sq_nonneg _)
  have hmeas_en : Measurable (fun p : α × β ↦ ENNReal.ofReal (‖φ p‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hφ.norm.pow_const 2)
  rw [HasFiniteIntegral, hen, ← lintegral_map hmeas_en hXY, hprod,
    lintegral_prod _ hmeas_en.aemeasurable]
  have hinner : ∀ x : α,
      ∫⁻ z, ENNReal.ofReal (‖φ (x, z)‖ ^ 2) ∂(P.map Y) ≤ ENNReal.ofReal C := fun x ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hC x).1
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hC x).2
  calc
    ∫⁻ x, ∫⁻ z, ENNReal.ofReal (‖φ (x, z)‖ ^ 2) ∂(P.map Y) ∂(P.map X)
        ≤ ∫⁻ _x, ENNReal.ofReal C ∂(P.map X) := lintegral_mono hinner
    _ = ENNReal.ofReal C * (P.map X) Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma memLp_finset_sum_fun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from
    (funext fun ω ↦ Finset.sum_apply ω s f).symm]
  exact memLp_finsetSum' s hf

private lemma memLp_inv_n_finset_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ((n : ℝ))⁻¹ • ∑ i ∈ s, f i ω) 2 P :=
  (memLp_finset_sum_fun s hf).const_smul (((n : ℝ))⁻¹)

private lemma eventuallyEq_finset_sum {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [AddCommMonoid E] {ι : Type*} (s : Finset ι) {f g : ι → Ω → E}
    (h : ∀ i ∈ s, f i =ᵐ[P] g i) : (∑ i ∈ s, f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Filter.EventuallyEq.rfl
  | insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with ω h1 h2
    simp only [Finset.sum_apply, Finset.sum_insert ha] at h2 ⊢
    rw [h1, h2]

end PullOut

/-! ### Private prefix sigma-algebras and composition helpers -/

section PrefixSigma

variable {Ω Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ}

private abbrev atomSigma (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) :
    ((ℕ × Fin n × ℕ) ⊕ ℕ) → MeasurableSpace Ω :=
  Sum.elim (fun p ↦ MeasurableSpace.comap (ξ p.1 p.2.1 p.2.2) inferInstance)
    (fun r ↦ MeasurableSpace.comap (S r) inferInstance)

private abbrev prefixRoundSet (n r : ℕ) : Set ((ℕ × Fin n × ℕ) ⊕ ℕ) :=
  { p | Sum.elim (fun q ↦ q.1 < r) (fun q ↦ q < r) p }

private abbrev prefixStepSet (n r t : ℕ) : Set ((ℕ × Fin n × ℕ) ⊕ ℕ) :=
  { p | Sum.elim (fun q ↦ q.1 < r ∨ (q.1 = r ∧ q.2.2 < t)) (fun q ↦ q < r) p }

private abbrev roundSamplesSet (n r : ℕ) : Set ((ℕ × Fin n × ℕ) ⊕ ℕ) :=
  { p | Sum.elim (fun q ↦ q.1 ≤ r) (fun q ↦ q < r) p }

private abbrev prefixRoundSigma (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
    (r : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ prefixRoundSet n r, atomSigma ξ S p

private abbrev prefixStepSigma (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
    (r t : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ prefixStepSet n r t, atomSigma ξ S p

private abbrev roundSamplesSigma (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
    (r : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ roundSamplesSet n r, atomSigma ξ S p

section
variable [mΩ : MeasurableSpace Ω] {ξ : ℕ → Fin n → ℕ → Ω → Ξ}
  (hξ : ∀ r i t, Measurable (ξ r i t)) {S : ℕ → Ω → Finset (Fin d)} (hS : ∀ r, Measurable (S r))
include hξ hS

private lemma atomSigma_le (p : (ℕ × Fin n × ℕ) ⊕ ℕ) : atomSigma ξ S p ≤ mΩ := by
  rcases p with ⟨r, i, t⟩ | r
  · exact measurable_iff_comap_le.mp (hξ r i t)
  · exact measurable_iff_comap_le.mp (hS r)

private lemma prefixRoundSigma_le (r : ℕ) : prefixRoundSigma ξ S r ≤ mΩ :=
  iSup₂_le fun p _ ↦ atomSigma_le hξ hS p

private lemma prefixStepSigma_le (r t : ℕ) : prefixStepSigma ξ S r t ≤ mΩ :=
  iSup₂_le fun p _ ↦ atomSigma_le hξ hS p

private lemma roundSamplesSigma_le (r : ℕ) : roundSamplesSigma ξ S r ≤ mΩ :=
  iSup₂_le fun p _ ↦ atomSigma_le hξ hS p

end

private lemma indep_atom_iSup_of_disjoint [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
    (hindep : AreSamplesAndMasksIndep P ξ S) {q : (ℕ × Fin n × ℕ) ⊕ ℕ}
    {U : Set ((ℕ × Fin n × ℕ) ⊕ ℕ)} (hq : q ∉ U) :
    Indep (atomSigma ξ S q) (⨆ p ∈ U, atomSigma ξ S p) P := by
  have hfull : Indep (⨆ x ∈ ({q} : Set ((ℕ × Fin n × ℕ) ⊕ ℕ)), atomSigma ξ S x)
      (⨆ p ∈ U, atomSigma ξ S p) P :=
    ProbabilityTheory.indep_iSup_of_disjoint
      (atomSigma_le (areSamplesAndMasksIndep_meas_sample hindep)
        (areSamplesAndMasksIndep_meas_mask hindep))
      (areSamplesAndMasksIndep_iIndep hindep) (Set.disjoint_singleton_left.mpr hq)
  simpa using hfull

private lemma indep_sample_prefixStepSigma [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
    (hindep : AreSamplesAndMasksIndep P ξ S) (r : ℕ) (i : Fin n) (t : ℕ) :
    Indep (MeasurableSpace.comap (ξ r i t) inferInstance) (prefixStepSigma ξ S r t) P :=
  indep_atom_iSup_of_disjoint (q := Sum.inl (r, i, t)) (U := prefixStepSet n r t) hindep
    (by rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h)

private lemma prefixRoundSigma_le_prefixStepSigma (ξ : ℕ → Fin n → ℕ → Ω → Ξ)
    (S : ℕ → Ω → Finset (Fin d)) (r t : ℕ) :
    prefixRoundSigma ξ S r ≤ prefixStepSigma ξ S r t :=
  iSup₂_le fun p hp ↦ le_biSup (atomSigma ξ S) (match p with
    | Sum.inl _ => Or.inl hp | Sum.inr _ => hp)

private lemma prefixStepSigma_mono (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
    (r : ℕ) {s t : ℕ} (hst : s ≤ t) :
    prefixStepSigma ξ S r s ≤ prefixStepSigma ξ S r t :=
  iSup₂_le fun p hp ↦ le_biSup (atomSigma ξ S) (match p with
    | Sum.inl _ => hp.elim Or.inl fun ⟨hr, hu⟩ ↦ Or.inr ⟨hr, lt_of_lt_of_le hu hst⟩
    | Sum.inr _ => hp)

private lemma prefixStepSigma_le_roundSamplesSigma (ξ : ℕ → Fin n → ℕ → Ω → Ξ)
    (S : ℕ → Ω → Finset (Fin d)) (r t : ℕ) :
    prefixStepSigma ξ S r t ≤ roundSamplesSigma ξ S r :=
  iSup₂_le fun p hp ↦ le_biSup (atomSigma ξ S) (match p with
    | Sum.inl _ => hp.elim le_of_lt fun ⟨hr, _⟩ ↦ hr.le | Sum.inr _ => hp)

private lemma roundSamplesSigma_le_prefixRoundSigma_succ (ξ : ℕ → Fin n → ℕ → Ω → Ξ)
    (S : ℕ → Ω → Finset (Fin d)) (r : ℕ) :
    roundSamplesSigma ξ S r ≤ prefixRoundSigma ξ S (r + 1) :=
  iSup₂_le fun p hp ↦ le_biSup (atomSigma ξ S) (match p with
    | Sum.inl _ => Nat.lt_succ_of_le hp | Sum.inr _ => Nat.lt_succ_of_lt hp)

private lemma measurable_mask_prefixRoundSigma_succ (ξ : ℕ → Fin n → ℕ → Ω → Ξ)
    (S : ℕ → Ω → Finset (Fin d)) (r : ℕ) : Measurable[prefixRoundSigma ξ S (r + 1)] (S r) :=
  measurable_iff_comap_le.mpr (le_biSup (atomSigma ξ S) (i := Sum.inr r) (Nat.lt_succ_self r))

private lemma measurable_sample_prefixStepSigma (ξ : ℕ → Fin n → ℕ → Ω → Ξ)
    (S : ℕ → Ω → Finset (Fin d)) (r : ℕ) (i : Fin n) {s t : ℕ} (hst : s < t) :
    Measurable[prefixStepSigma ξ S r t] (ξ r i s) :=
  measurable_iff_comap_le.mpr (le_biSup (atomSigma ξ S) (i := Sum.inl (r, i, s))
    (Or.inr ⟨rfl, hst⟩))

private lemma measurable_sample_roundSamplesSigma (ξ : ℕ → Fin n → ℕ → Ω → Ξ)
    (S : ℕ → Ω → Finset (Fin d)) (r : ℕ) (i : Fin n) (s : ℕ) :
    Measurable[roundSamplesSigma ξ S r] (ξ r i s) :=
  measurable_iff_comap_le.mpr (le_biSup (atomSigma ξ S) (i := Sum.inl (r, i, s)) (le_rfl : r ≤ r))

private lemma measurable_const_of {β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    (b : β) : Measurable[m] fun _ : Ω ↦ b := by
  let _ : MeasurableSpace Ω := m; exact measurable_const

private lemma measurable_pi_eval_iff {α ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (m : MeasurableSpace α) (f : α → ∀ i, β i) :
    Measurable[m] f ↔ ∀ i, Measurable[m] (fun a ↦ f a i) := by
  let _ : MeasurableSpace α := m; exact measurable_pi_iff

private lemma measurable_finset_sum_eval {E ι : Type*} (m : MeasurableSpace Ω)
    [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  let _ : MeasurableSpace Ω := m; exact Finset.measurable_sum s hf

private lemma measurable_inv_n_finset_sum {ι : Type*} (m : MeasurableSpace Ω) (s : Finset ι)
    {f : ι → Ω → EuclideanSpace ℝ (Fin d)} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ((n : ℝ))⁻¹ • ∑ i ∈ s, f i ω) := by
  let _ : MeasurableSpace Ω := m; exact (Finset.measurable_sum s hf).const_smul ((n : ℝ)⁻¹)

private lemma measurable_pi_sub {ι E : Type*} (m : MeasurableSpace Ω) [Sub E]
    [MeasurableSpace E] [MeasurableSub₂ E] {u v w : Ω → ι → E}
    (hu : Measurable[m] u) (hv : Measurable[m] v) (h : ∀ ω i, w ω i = u ω i - v ω i) :
    Measurable[m] w :=
  (measurable_pi_eval_iff m w).mpr fun i ↦ by
    rw [show (fun ω ↦ w ω i) = fun ω ↦ u ω i - v ω i from funext fun ω ↦ h ω i]
    exact ((measurable_pi_eval_iff m u).mp hu i).sub ((measurable_pi_eval_iff m v).mp hv i)

private lemma measurable_workerAvg_comp (m : MeasurableSpace Ω)
    {v : Ω → Fin n → EuclideanSpace ℝ (Fin d)} (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ workerAvg (v ω)) := by
  rw [show (fun ω ↦ workerAvg (v ω)) = fun ω ↦ ((n : ℝ))⁻¹ • ∑ i : Fin n, v ω i from
    funext fun ω ↦ workerAvg_def (v ω)]
  exact measurable_inv_n_finset_sum m Finset.univ fun i _ ↦ (measurable_pi_eval_iff m v).mp hv i

private lemma measurable_workerAvg_eq (m : MeasurableSpace Ω)
    {v : Ω → Fin n → EuclideanSpace ℝ (Fin d)} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : ∀ ω, a ω = workerAvg (v ω)) (hv : Measurable[m] v) : Measurable[m] a := by
  rw [funext ha]; exact measurable_workerAvg_comp m hv

private lemma measurable_delayCorrectedMerge_comp (m : MeasurableSpace Ω)
    {S : Ω → Finset (Fin d)} {mFn yFn zFn : Ω → EuclideanSpace ℝ (Fin d)}
    (hS : Measurable[m] S) (hm : Measurable[m] mFn) (hy : Measurable[m] yFn)
    (hz : Measurable[m] zFn) :
    Measurable[m] (fun ω ↦ delayCorrectedMerge (S ω) (mFn ω) (yFn ω) (zFn ω)) := by
  let _ : MeasurableSpace Ω := m
  rw [show (fun ω ↦ delayCorrectedMerge (S ω) (mFn ω) (yFn ω) (zFn ω)) =
      fun ω ↦ WithLp.toLp 2 fun j ↦
        if j ∈ S ω then mFn ω j + (zFn ω j - yFn ω j) else zFn ω j from
    funext fun ω ↦ delayCorrectedMerge_def _ _ _ _]
  refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  have hc {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) : Measurable fun ω ↦ f ω j :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hf
  have hset : MeasurableSet {ω | j ∈ S ω} :=
    hS (MeasurableSet.of_discrete (s := {s : Finset (Fin d) | j ∈ s}))
  exact ((hc hm).add ((hc hz).sub (hc hy))).ite hset (hc hz)

private lemma measurable_serverMessage_comp (m : MeasurableSpace Ω)
    {S : Ω → Finset (Fin d)} {yFn : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    (hS : Measurable[m] S) (hy : Measurable[m] yFn) :
    Measurable[m] (fun ω ↦ serverMessage (S ω) (yFn ω)) :=
  measurable_workerAvg_eq m (fun _ ↦ serverMessage_def _ _)
    ((measurable_pi_eval_iff m _).mpr fun i ↦
      (measurable_uncurry_maskProj d).comp (hS.prodMk ((measurable_pi_eval_iff m yFn).mp hy i)))

private lemma measurable_disagreementVec_comp (m : MeasurableSpace Ω)
    {v : Ω → Fin n → EuclideanSpace ℝ (Fin d)} (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ disagreementVec (v ω)) := by
  rw [show (fun ω ↦ disagreementVec (v ω)) =
      fun ω ↦ ∑ i : Fin n, ‖v ω i - workerAvg (v ω)‖ ^ 2 from
    funext fun ω ↦ disagreementVec_def _]
  exact measurable_finset_sum_eval m Finset.univ fun i _ ↦
    (((measurable_pi_eval_iff m v).mp hv i).sub
      (measurable_workerAvg_comp m hv)).norm.pow_const 2

private lemma measurable_disagreement_eq (m : MeasurableSpace Ω)
    {v : Ω → Fin n → EuclideanSpace ℝ (Fin d)} {D : Ω → ℝ}
    (hD : ∀ ω, D ω = disagreementVec (v ω)) (hv : Measurable[m] v) : Measurable[m] D := by
  rw [funext hD]; exact measurable_disagreementVec_comp m hv

end PrefixSigma

/-! ### Public measurability, sigma-algebra inclusions, and adaptedness -/

/-- Measurability of `localTraj` with respect to any sub-$\sigma$-algebra making the starting
point and all local samples `ξ r i s` (`s < t`) measurable. -/
theorem measurable_localTraj {Ω Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ}
    {m : MeasurableSpace Ω}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} (η : ℕ → ℝ) (r : ℕ) (i : Fin n)
    {xStart : Ω → EuclideanSpace ℝ (Fin d)} (hxStart : Measurable[m] xStart)
    {t : ℕ} (hξ : ∀ s < t, Measurable[m] (ξ r i s)) :
    Measurable[m] (fun ω ↦ localTraj g ξ η r i (xStart ω) t ω) := by
  induction t with
  | zero =>
    rw [show (fun ω ↦ localTraj g ξ η r i (xStart ω) 0 ω) = xStart from
      funext fun ω ↦ localTraj_zero _ _ _ _ _ _ _]
    exact hxStart
  | succ t ih =>
    rw [show (fun ω ↦ localTraj g ξ η r i (xStart ω) (t + 1) ω) =
        fun ω ↦ localTraj g ξ η r i (xStart ω) t ω -
          η r • g i (localTraj g ξ η r i (xStart ω) t ω) (ξ r i t ω) from
      funext fun ω ↦ localTraj_succ _ _ _ _ _ _ _ _]
    have hw := ih fun s hs ↦ hξ s (Nat.lt_succ_of_lt hs)
    have hgrad : Measurable[m] (fun ω ↦
        g i (localTraj g ξ η r i (xStart ω) t ω) (ξ r i t ω)) :=
      (hg i).comp (hw.prodMk (hξ t (Nat.lt_succ_self t)))
    exact hw.sub (hgrad.const_smul (η r))

section PrefixMeas

variable {Ω Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
variable {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
variable (hg : ∀ i, Measurable (Function.uncurry (g i)))
variable (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
variable (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
include hg

private lemma measurable_xRound_prefixRoundSigma (r : ℕ) :
    Measurable[prefixRoundSigma ξ S r] (xRound τWorker M ζ g ξ S η xInit r) := by
  induction r with
  | zero =>
    rw [funext (xRound_zero τWorker M ζ g ξ S η xInit)]
    exact measurable_const_of (prefixRoundSigma ξ S 0) xInit
  | succ r ih =>
    refine (measurable_pi_eval_iff _ _).mpr fun i ↦ ?_
    rw [show (fun ω ↦ xRound τWorker M ζ g ξ S η xInit (r + 1) ω i) =
        fun ω ↦ delayCorrectedMerge (S r ω)
          (serverMessage (S r ω) (yRound τWorker M ζ g ξ S η xInit r ω))
          (yRound τWorker M ζ g ξ S η xInit r ω i)
          (zRound τWorker M ζ g ξ S η xInit r ω i) from
      funext fun ω ↦ xRound_succ _ _ _ _ _ _ _ _ _ _ i]
    have hx_round : Measurable[roundSamplesSigma ξ S r] (xRound τWorker M ζ g ξ S η xInit r) :=
      ih.mono ((prefixRoundSigma_le_prefixStepSigma ξ S r 0).trans
        (prefixStepSigma_le_roundSamplesSigma ξ S r 0)) le_rfl
    have hloc (t : ℕ) (j : Fin n) : Measurable[roundSamplesSigma ξ S r]
        (fun ω ↦ localTraj g ξ η r j (xRound τWorker M ζ g ξ S η xInit r ω j) t ω) :=
      measurable_localTraj hg η r j ((measurable_pi_eval_iff _ _).mp hx_round j)
        fun s _ ↦ measurable_sample_roundSamplesSigma ξ S r j s
    have hy : Measurable[roundSamplesSigma ξ S r] (yRound τWorker M ζ g ξ S η xInit r) :=
      (measurable_pi_eval_iff _ _).mpr fun j ↦ by
        rw [show (fun ω ↦ yRound τWorker M ζ g ξ S η xInit r ω j) =
            fun ω ↦ localTraj g ξ η r j (xRound τWorker M ζ g ξ S η xInit r ω j)
              (preCommSteps τWorker M j) ω from
          funext fun ω ↦ by rw [yRound_apply, wLocal_def]]
        exact hloc _ j
    have hz : Measurable[roundSamplesSigma ξ S r] (zRound τWorker M ζ g ξ S η xInit r) :=
      (measurable_pi_eval_iff _ _).mpr fun j ↦ by
        rw [show (fun ω ↦ zRound τWorker M ζ g ξ S η xInit r ω j) =
            fun ω ↦ localTraj g ξ η r j (xRound τWorker M ζ g ξ S η xInit r ω j)
              (totalLocalSteps τWorker M ζ j) ω from
          funext fun ω ↦ by rw [zRound_apply, wLocal_def]]
        exact hloc _ j
    have hy' := hy.mono (roundSamplesSigma_le_prefixRoundSigma_succ ξ S r) le_rfl
    have hz' := hz.mono (roundSamplesSigma_le_prefixRoundSigma_succ ξ S r) le_rfl
    have hS' := measurable_mask_prefixRoundSigma_succ ξ S r
    exact measurable_delayCorrectedMerge_comp _ hS' (measurable_serverMessage_comp _ hS' hy')
      ((measurable_pi_eval_iff _ _).mp hy' i) ((measurable_pi_eval_iff _ _).mp hz' i)

private lemma measurable_wLocal_prefixStepSigma (r : ℕ) (i : Fin n) (t : ℕ) :
    Measurable[prefixStepSigma ξ S r t] (wLocal τWorker M ζ g ξ S η xInit r i t) := by
  rw [funext (wLocal_def τWorker M ζ g ξ S η xInit r i t)]
  have hx := measurable_xRound_prefixRoundSigma τWorker M ζ hg ξ S η xInit r
  have hx' := ((measurable_pi_eval_iff _ _).mp hx i).mono
    (prefixRoundSigma_le_prefixStepSigma ξ S r t) le_rfl
  exact measurable_localTraj hg η r i hx' fun s hs ↦ measurable_sample_prefixStepSigma ξ S r i hs

private lemma measurable_yRound_roundSamplesSigma (r : ℕ) :
    Measurable[roundSamplesSigma ξ S r] (yRound τWorker M ζ g ξ S η xInit r) :=
  (measurable_pi_eval_iff _ _).mpr fun i ↦ by
    rw [show (fun ω ↦ yRound τWorker M ζ g ξ S η xInit r ω i) =
        wLocal τWorker M ζ g ξ S η xInit r i (preCommSteps τWorker M i) from
      funext fun ω ↦ yRound_apply _ _ _ _ _ _ _ _ _ _ i]
    exact (measurable_wLocal_prefixStepSigma τWorker M ζ hg ξ S η xInit r i _).mono
      (prefixStepSigma_le_roundSamplesSigma ξ S r _) le_rfl

private lemma measurable_zRound_roundSamplesSigma (r : ℕ) :
    Measurable[roundSamplesSigma ξ S r] (zRound τWorker M ζ g ξ S η xInit r) :=
  (measurable_pi_eval_iff _ _).mpr fun i ↦ by
    rw [show (fun ω ↦ zRound τWorker M ζ g ξ S η xInit r ω i) =
        wLocal τWorker M ζ g ξ S η xInit r i (totalLocalSteps τWorker M ζ i) from
      funext fun ω ↦ zRound_apply _ _ _ _ _ _ _ _ _ _ i]
    exact (measurable_wLocal_prefixStepSigma τWorker M ζ hg ξ S η xInit r i _).mono
      (prefixStepSigma_le_roundSamplesSigma ξ S r _) le_rfl

private lemma filtrationRT_le_prefixStepSigma (r t : ℕ) :
    filtrationRT τWorker M ζ g ξ S η xInit r t ≤ prefixStepSigma ξ S r t := by
  rw [filtrationRT_def]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [xRoundSigma_def, ← measurable_iff_comap_le]
    exact (measurable_xRound_prefixRoundSigma τWorker M ζ hg ξ S η xInit r).mono
      (prefixRoundSigma_le_prefixStepSigma ξ S r t) le_rfl
  · refine iSup₂_le fun s i ↦ sup_le ?_ ?_
    · rw [← measurable_iff_comap_le]
      exact (measurable_wLocal_prefixStepSigma τWorker M ζ hg ξ S η xInit r i.1 s.1).mono
        (prefixStepSigma_mono ξ S r s.2.le) le_rfl
    · rw [← measurable_iff_comap_le]
      exact measurable_sample_prefixStepSigma ξ S r i.1 s.2
  · refine iSup_le fun i ↦ ?_
    rw [← measurable_iff_comap_le]
    exact measurable_wLocal_prefixStepSigma τWorker M ζ hg ξ S η xInit r i.1 t

private lemma xyzRoundSigma_le_roundSamplesSigma (r : ℕ) :
    xyzRoundSigma τWorker M ζ g ξ S η xInit r ≤ roundSamplesSigma ξ S r := by
  rw [xyzRoundSigma_def]
  refine sup_le ?_ ?_
  · rw [xRoundSigma_def, ← measurable_iff_comap_le]
    exact (measurable_xRound_prefixRoundSigma τWorker M ζ hg ξ S η xInit r).mono
      ((prefixRoundSigma_le_prefixStepSigma ξ S r 0).trans
        (prefixStepSigma_le_roundSamplesSigma ξ S r 0)) le_rfl
  · rw [yzRoundSigma_def, ← measurable_iff_comap_le]
    exact (measurable_yRound_roundSamplesSigma τWorker M ζ hg ξ S η xInit r).prodMk
      (measurable_zRound_roundSamplesSigma τWorker M ζ hg ξ S η xInit r)

end PrefixMeas

section Measurability

variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
variable (τWorker : Fin n → ℕ) (M ζ : ℕ)
variable {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
variable (hg : ∀ i, Measurable (Function.uncurry (g i)))
variable {ξ : ℕ → Fin n → ℕ → Ω → Ξ} (hξ : ∀ r i t, Measurable (ξ r i t))
variable {S : ℕ → Ω → Finset (Fin d)} (hS : ∀ r, Measurable (S r))
variable (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
include hg hξ hS

theorem measurable_xRound (r : ℕ) : Measurable (xRound τWorker M ζ g ξ S η xInit r) :=
  (measurable_xRound_prefixRoundSigma τWorker M ζ hg ξ S η xInit r).mono
    (prefixRoundSigma_le hξ hS r) le_rfl

theorem measurable_wLocal (r : ℕ) (i : Fin n) (t : ℕ) :
    Measurable (wLocal τWorker M ζ g ξ S η xInit r i t) :=
  (measurable_wLocal_prefixStepSigma τWorker M ζ hg ξ S η xInit r i t).mono
    (prefixStepSigma_le hξ hS r t) le_rfl

theorem measurable_yRound (r : ℕ) : Measurable (yRound τWorker M ζ g ξ S η xInit r) :=
  (measurable_yRound_roundSamplesSigma τWorker M ζ hg ξ S η xInit r).mono
    (roundSamplesSigma_le hξ hS r) le_rfl

theorem measurable_zRound (r : ℕ) : Measurable (zRound τWorker M ζ g ξ S η xInit r) :=
  (measurable_zRound_roundSamplesSigma τWorker M ζ hg ξ S η xInit r).mono
    (roundSamplesSigma_le hξ hS r) le_rfl

theorem measurable_xAvg (r : ℕ) : Measurable (xAvg τWorker M ζ g ξ S η xInit r) :=
  measurable_workerAvg_eq mΩ (xAvg_def τWorker M ζ g ξ S η xInit r)
    (measurable_xRound τWorker M ζ hg hξ hS η xInit r)

theorem measurable_yAvg (r : ℕ) : Measurable (yAvg τWorker M ζ g ξ S η xInit r) :=
  measurable_workerAvg_eq mΩ (yAvg_def τWorker M ζ g ξ S η xInit r)
    (measurable_yRound τWorker M ζ hg hξ hS η xInit r)

theorem measurable_zAvg (r : ℕ) : Measurable (zAvg τWorker M ζ g ξ S η xInit r) :=
  measurable_workerAvg_eq mΩ (zAvg_def τWorker M ζ g ξ S η xInit r)
    (measurable_zRound τWorker M ζ hg hξ hS η xInit r)

theorem measurable_uDrift (r : ℕ) : Measurable (uDrift τWorker M ζ g ξ S η xInit r) :=
  measurable_pi_sub mΩ (measurable_yRound τWorker M ζ hg hξ hS η xInit r)
    (measurable_xRound τWorker M ζ hg hξ hS η xInit r)
    fun _ i ↦ uDrift_apply _ _ _ _ _ _ _ _ _ _ i

theorem measurable_vDrift (r : ℕ) : Measurable (vDrift τWorker M ζ g ξ S η xInit r) :=
  measurable_pi_sub mΩ (measurable_zRound τWorker M ζ hg hξ hS η xInit r)
    (measurable_yRound τWorker M ζ hg hξ hS η xInit r)
    fun _ i ↦ vDrift_apply _ _ _ _ _ _ _ _ _ _ i

theorem measurable_disagreementX (r : ℕ) :
    Measurable (disagreementX τWorker M ζ g ξ S η xInit r) :=
  measurable_disagreement_eq mΩ (disagreementX_def τWorker M ζ g ξ S η xInit r)
    (measurable_xRound τWorker M ζ hg hξ hS η xInit r)

theorem measurable_disagreementY (r : ℕ) :
    Measurable (disagreementY τWorker M ζ g ξ S η xInit r) :=
  measurable_disagreement_eq mΩ (disagreementY_def τWorker M ζ g ξ S η xInit r)
    (measurable_yRound τWorker M ζ hg hξ hS η xInit r)

theorem measurable_disagreementZ (r : ℕ) :
    Measurable (disagreementZ τWorker M ζ g ξ S η xInit r) :=
  measurable_disagreement_eq mΩ (disagreementZ_def τWorker M ζ g ξ S η xInit r)
    (measurable_zRound τWorker M ζ hg hξ hS η xInit r)

theorem measurable_disagreementU (r : ℕ) :
    Measurable (disagreementU τWorker M ζ g ξ S η xInit r) :=
  measurable_disagreement_eq mΩ (disagreementU_def τWorker M ζ g ξ S η xInit r)
    (measurable_uDrift τWorker M ζ hg hξ hS η xInit r)

theorem measurable_disagreementV (r : ℕ) :
    Measurable (disagreementV τWorker M ζ g ξ S η xInit r) :=
  measurable_disagreement_eq mΩ (disagreementV_def τWorker M ζ g ξ S η xInit r)
    (measurable_vDrift τWorker M ζ hg hξ hS η xInit r)

theorem measurable_epsNoise (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ) (i : Fin n) (t : ℕ) :
    Measurable (epsNoise τWorker M ζ f g ξ S η xInit r i t) := by
  rw [funext (epsNoise_def τWorker M ζ f g ξ S η xInit r i t)]
  have hw := measurable_wLocal τWorker M ζ hg hξ hS η xInit r i t
  exact ((hg i).comp (hw.prodMk (hξ r i t))).sub ((TauCeti.measurable_gradient f).comp hw)

theorem measurable_avgNoise (f : EuclideanSpace ℝ (Fin d) → ℝ) (r t : ℕ) :
    Measurable (avgNoise τWorker M ζ f g ξ S η xInit r t) := by
  rw [funext (avgNoise_def τWorker M ζ f g ξ S η xInit r t)]
  exact measurable_inv_n_finset_sum mΩ _ fun i _ ↦
    measurable_epsNoise τWorker M ζ hg hξ hS η xInit f r i t

theorem measurable_avgTrueGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) (r t : ℕ) :
    Measurable (avgTrueGrad τWorker M ζ f g ξ S η xInit r t) := by
  rw [funext (avgTrueGrad_def τWorker M ζ f g ξ S η xInit r t)]
  exact measurable_inv_n_finset_sum mΩ _ fun i _ ↦
    (TauCeti.measurable_gradient f).comp (measurable_wLocal τWorker M ζ hg hξ hS η xInit r i t)

theorem measurable_avgStochGrad (r t : ℕ) :
    Measurable (avgStochGrad τWorker M ζ g ξ S η xInit r t) := by
  rw [funext (avgStochGrad_def τWorker M ζ g ξ S η xInit r t)]
  exact measurable_inv_n_finset_sum mΩ _ fun i _ ↦
    (hg i).comp ((measurable_wLocal τWorker M ζ hg hξ hS η xInit r i t).prodMk (hξ r i t))

theorem measurable_roundStochGrad (r : ℕ) :
    Measurable (roundStochGrad τWorker M ζ g ξ S η xInit r) := by
  rw [funext (roundStochGrad_def τWorker M ζ g ξ S η xInit r)]
  exact measurable_finset_sum_eval mΩ _ fun t _ ↦
    measurable_avgStochGrad τWorker M ζ hg hξ hS η xInit r t

theorem xRoundSigma_le (r : ℕ) : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ := by
  rw [xRoundSigma_def, ← measurable_iff_comap_le]
  exact measurable_xRound τWorker M ζ hg hξ hS η xInit r

theorem yzRoundSigma_le (r : ℕ) : yzRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ := by
  rw [yzRoundSigma_def, ← measurable_iff_comap_le]
  exact (measurable_yRound τWorker M ζ hg hξ hS η xInit r).prodMk
    (measurable_zRound τWorker M ζ hg hξ hS η xInit r)

theorem xyzRoundSigma_le (r : ℕ) : xyzRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ := by
  rw [xyzRoundSigma_def]
  exact sup_le (xRoundSigma_le τWorker M ζ hg hξ hS η xInit r)
    (yzRoundSigma_le τWorker M ζ hg hξ hS η xInit r)

theorem filtrationRT_le (r t : ℕ) : filtrationRT τWorker M ζ g ξ S η xInit r t ≤ mΩ := by
  rw [filtrationRT_def]
  refine sup_le (sup_le (xRoundSigma_le τWorker M ζ hg hξ hS η xInit r) ?_) ?_
  · refine iSup₂_le fun s i ↦ sup_le ?_ ?_
    · rw [← measurable_iff_comap_le]
      exact measurable_wLocal τWorker M ζ hg hξ hS η xInit r i.1 s.1
    · rw [← measurable_iff_comap_le]; exact hξ r i.1 s.1
  · refine iSup_le fun i ↦ ?_
    rw [← measurable_iff_comap_le]
    exact measurable_wLocal τWorker M ζ hg hξ hS η xInit r i.1 t

end Measurability

section Adaptedness

section RoundSigma

variable {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
variable (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
variable (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
variable (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))

private lemma measurable_xRound_xRoundSigma (r : ℕ) :
    Measurable[xRoundSigma τWorker M ζ g ξ S η xInit r]
      (xRound τWorker M ζ g ξ S η xInit r) := by
  rw [xRoundSigma_def, measurable_iff_comap_le]

theorem stronglyMeasurable_xAvg_xRoundSigma (r : ℕ) :
    StronglyMeasurable[xRoundSigma τWorker M ζ g ξ S η xInit r]
      (xAvg τWorker M ζ g ξ S η xInit r) :=
  (measurable_workerAvg_eq _ (xAvg_def τWorker M ζ g ξ S η xInit r)
    (measurable_xRound_xRoundSigma τWorker M ζ g ξ S η xInit r)).stronglyMeasurable

theorem stronglyMeasurable_gradient_xAvg_xRoundSigma (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℕ) :
    StronglyMeasurable[xRoundSigma τWorker M ζ g ξ S η xInit r]
      (fun ω ↦ gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)) :=
  ((TauCeti.measurable_gradient f).comp
    (stronglyMeasurable_xAvg_xRoundSigma τWorker M ζ g ξ S η xInit
      r).measurable).stronglyMeasurable

theorem stronglyMeasurable_disagreementX_xRoundSigma (r : ℕ) :
    StronglyMeasurable[xRoundSigma τWorker M ζ g ξ S η xInit r]
      (disagreementX τWorker M ζ g ξ S η xInit r) :=
  (measurable_disagreement_eq _ (disagreementX_def τWorker M ζ g ξ S η xInit r)
    (measurable_xRound_xRoundSigma τWorker M ζ g ξ S η xInit r)).stronglyMeasurable

private lemma measurable_yz_yzRoundSigma (r : ℕ) :
    Measurable[yzRoundSigma τWorker M ζ g ξ S η xInit r]
      (fun ω ↦ (yRound τWorker M ζ g ξ S η xInit r ω, zRound τWorker M ζ g ξ S η xInit r ω)) := by
  rw [yzRoundSigma_def, measurable_iff_comap_le]

theorem stronglyMeasurable_yRound_yzRoundSigma (r : ℕ) :
    StronglyMeasurable[yzRoundSigma τWorker M ζ g ξ S η xInit r]
      (yRound τWorker M ζ g ξ S η xInit r) :=
  (measurable_fst.comp
    (measurable_yz_yzRoundSigma τWorker M ζ g ξ S η xInit r)).stronglyMeasurable

theorem stronglyMeasurable_zRound_yzRoundSigma (r : ℕ) :
    StronglyMeasurable[yzRoundSigma τWorker M ζ g ξ S η xInit r]
      (zRound τWorker M ζ g ξ S η xInit r) :=
  (measurable_snd.comp
    (measurable_yz_yzRoundSigma τWorker M ζ g ξ S η xInit r)).stronglyMeasurable

theorem stronglyMeasurable_yAvg_yzRoundSigma (r : ℕ) :
    StronglyMeasurable[yzRoundSigma τWorker M ζ g ξ S η xInit r]
      (yAvg τWorker M ζ g ξ S η xInit r) :=
  (measurable_workerAvg_eq _ (yAvg_def τWorker M ζ g ξ S η xInit r)
    (stronglyMeasurable_yRound_yzRoundSigma τWorker M ζ g ξ S η xInit
      r).measurable).stronglyMeasurable

theorem stronglyMeasurable_zAvg_yzRoundSigma (r : ℕ) :
    StronglyMeasurable[yzRoundSigma τWorker M ζ g ξ S η xInit r]
      (zAvg τWorker M ζ g ξ S η xInit r) :=
  (measurable_workerAvg_eq _ (zAvg_def τWorker M ζ g ξ S η xInit r)
    (stronglyMeasurable_zRound_yzRoundSigma τWorker M ζ g ξ S η xInit
      r).measurable).stronglyMeasurable

theorem stronglyMeasurable_disagreementY_yzRoundSigma (r : ℕ) :
    StronglyMeasurable[yzRoundSigma τWorker M ζ g ξ S η xInit r]
      (disagreementY τWorker M ζ g ξ S η xInit r) :=
  (measurable_disagreement_eq _ (disagreementY_def τWorker M ζ g ξ S η xInit r)
    (stronglyMeasurable_yRound_yzRoundSigma τWorker M ζ g ξ S η xInit
      r).measurable).stronglyMeasurable

theorem stronglyMeasurable_disagreementZ_yzRoundSigma (r : ℕ) :
    StronglyMeasurable[yzRoundSigma τWorker M ζ g ξ S η xInit r]
      (disagreementZ τWorker M ζ g ξ S η xInit r) :=
  (measurable_disagreement_eq _ (disagreementZ_def τWorker M ζ g ξ S η xInit r)
    (stronglyMeasurable_zRound_yzRoundSigma τWorker M ζ g ξ S η xInit
      r).measurable).stronglyMeasurable

theorem stronglyMeasurable_uDrift_xyzRoundSigma (r : ℕ) :
    StronglyMeasurable[xyzRoundSigma τWorker M ζ g ξ S η xInit r]
      (uDrift τWorker M ζ g ξ S η xInit r) :=
  Measurable.stronglyMeasurable <| measurable_pi_sub _
    ((stronglyMeasurable_yRound_yzRoundSigma τWorker M ζ g ξ S η xInit r).measurable.mono
      (yzRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r) le_rfl)
    ((measurable_xRound_xRoundSigma τWorker M ζ g ξ S η xInit r).mono
      (xRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r) le_rfl)
    fun _ i ↦ uDrift_apply _ _ _ _ _ _ _ _ _ _ i

theorem stronglyMeasurable_vDrift_xyzRoundSigma (r : ℕ) :
    StronglyMeasurable[xyzRoundSigma τWorker M ζ g ξ S η xInit r]
      (vDrift τWorker M ζ g ξ S η xInit r) :=
  Measurable.stronglyMeasurable <| measurable_pi_sub _
    ((stronglyMeasurable_zRound_yzRoundSigma τWorker M ζ g ξ S η xInit r).measurable.mono
      (yzRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r) le_rfl)
    ((stronglyMeasurable_yRound_yzRoundSigma τWorker M ζ g ξ S η xInit r).measurable.mono
      (yzRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r) le_rfl)
    fun _ i ↦ vDrift_apply _ _ _ _ _ _ _ _ _ _ i

theorem stronglyMeasurable_disagreementU_xyzRoundSigma (r : ℕ) :
    StronglyMeasurable[xyzRoundSigma τWorker M ζ g ξ S η xInit r]
      (disagreementU τWorker M ζ g ξ S η xInit r) :=
  (measurable_disagreement_eq _ (disagreementU_def τWorker M ζ g ξ S η xInit r)
    (stronglyMeasurable_uDrift_xyzRoundSigma τWorker M ζ g ξ S η xInit
      r).measurable).stronglyMeasurable

theorem stronglyMeasurable_disagreementV_xyzRoundSigma (r : ℕ) :
    StronglyMeasurable[xyzRoundSigma τWorker M ζ g ξ S η xInit r]
      (disagreementV τWorker M ζ g ξ S η xInit r) :=
  (measurable_disagreement_eq _ (disagreementV_def τWorker M ζ g ξ S η xInit r)
    (stronglyMeasurable_vDrift_xyzRoundSigma τWorker M ζ g ξ S η xInit
      r).measurable).stronglyMeasurable

theorem stronglyMeasurable_disagreementX_xyzRoundSigma (r : ℕ) :
    StronglyMeasurable[xyzRoundSigma τWorker M ζ g ξ S η xInit r]
      (disagreementX τWorker M ζ g ξ S η xInit r) :=
  (stronglyMeasurable_disagreementX_xRoundSigma τWorker M ζ g ξ S η xInit r).mono
    (xRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r)

theorem stronglyMeasurable_disagreementY_xyzRoundSigma (r : ℕ) :
    StronglyMeasurable[xyzRoundSigma τWorker M ζ g ξ S η xInit r]
      (disagreementY τWorker M ζ g ξ S η xInit r) :=
  (stronglyMeasurable_disagreementY_yzRoundSigma τWorker M ζ g ξ S η xInit r).mono
    (yzRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r)

theorem stronglyMeasurable_disagreementZ_xyzRoundSigma (r : ℕ) :
    StronglyMeasurable[xyzRoundSigma τWorker M ζ g ξ S η xInit r]
      (disagreementZ τWorker M ζ g ξ S η xInit r) :=
  (stronglyMeasurable_disagreementZ_yzRoundSigma τWorker M ζ g ξ S η xInit r).mono
    (yzRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r)

end RoundSigma

section FiltrationRT

variable {Ω Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)

section
variable (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
variable (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
variable (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))

theorem stronglyMeasurable_wLocal_filtrationRT (r t : ℕ) {i : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t) :
    StronglyMeasurable[filtrationRT τWorker M ζ g ξ S η xInit r t]
      (wLocal τWorker M ζ g ξ S η xInit r i t) :=
  Measurable.stronglyMeasurable <| by
    rw [filtrationRT_def, measurable_iff_comap_le]
    exact le_sup_of_le_right (le_iSup (fun j : { j : Fin n // j ∈ activeWorkers _ t } ↦
      MeasurableSpace.comap (wLocal τWorker M ζ g ξ S η xInit r j.1 t) inferInstance) ⟨i, hi⟩)

private lemma measurable_wLocal_filtrationRT_of_lt (r : ℕ) {s t : ℕ} (hst : s < t) {i : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) s) :
    Measurable[filtrationRT τWorker M ζ g ξ S η xInit r t]
      (wLocal τWorker M ζ g ξ S η xInit r i s) := by
  rw [filtrationRT_def, measurable_iff_comap_le]
  exact le_sup_of_le_left (le_sup_of_le_right
    (le_iSup_of_le ⟨s, hst⟩ (le_iSup_of_le ⟨i, hi⟩ le_sup_left)))

private lemma measurable_sample_filtrationRT_of_lt (r : ℕ) {s t : ℕ} (hst : s < t) {i : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) s) :
    Measurable[filtrationRT τWorker M ζ g ξ S η xInit r t] (ξ r i s) := by
  rw [filtrationRT_def, measurable_iff_comap_le]
  exact le_sup_of_le_left (le_sup_of_le_right
    (le_iSup_of_le ⟨s, hst⟩ (le_iSup_of_le ⟨i, hi⟩ le_sup_right)))

theorem stronglyMeasurable_avgTrueGrad_filtrationRT (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r t : ℕ) :
    StronglyMeasurable[filtrationRT τWorker M ζ g ξ S η xInit r t]
      (avgTrueGrad τWorker M ζ f g ξ S η xInit r t) :=
  Measurable.stronglyMeasurable <| by
    rw [funext (avgTrueGrad_def τWorker M ζ f g ξ S η xInit r t)]
    exact measurable_inv_n_finset_sum _ _ fun i hi ↦ (TauCeti.measurable_gradient f).comp
      (stronglyMeasurable_wLocal_filtrationRT τWorker M ζ g ξ S η xInit r t hi).measurable

end

section
variable {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
variable (hg : ∀ i, Measurable (Function.uncurry (g i)))
variable (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
variable (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
include hg

theorem stronglyMeasurable_epsNoise_filtrationRT_of_lt (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℕ) {s t : ℕ} (hst : s < t) {i : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) s) :
    StronglyMeasurable[filtrationRT τWorker M ζ g ξ S η xInit r t]
      (epsNoise τWorker M ζ f g ξ S η xInit r i s) :=
  Measurable.stronglyMeasurable <| by
    rw [funext (epsNoise_def τWorker M ζ f g ξ S η xInit r i s)]
    have hw := measurable_wLocal_filtrationRT_of_lt τWorker M ζ g ξ S η xInit r hst hi
    have hξs := measurable_sample_filtrationRT_of_lt τWorker M ζ g ξ S η xInit r hst hi
    exact ((hg i).comp (hw.prodMk hξs)).sub ((TauCeti.measurable_gradient f).comp hw)

theorem stronglyMeasurable_avgNoise_filtrationRT_of_lt (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℕ) {s t : ℕ} (hst : s < t) :
    StronglyMeasurable[filtrationRT τWorker M ζ g ξ S η xInit r t]
      (avgNoise τWorker M ζ f g ξ S η xInit r s) :=
  Measurable.stronglyMeasurable <| by
    rw [funext (avgNoise_def τWorker M ζ f g ξ S η xInit r s)]
    exact measurable_inv_n_finset_sum _ _ fun i hi ↦
      (stronglyMeasurable_epsNoise_filtrationRT_of_lt τWorker M ζ hg ξ S η xInit f r hst
        hi).measurable

theorem stronglyMeasurable_epsNoise_filtrationRT_sup_sample (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r t : ℕ) {i : Fin n} (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t) :
    StronglyMeasurable[filtrationRT τWorker M ζ g ξ S η xInit r t ⊔
        MeasurableSpace.comap (ξ r i t) inferInstance]
      (epsNoise τWorker M ζ f g ξ S η xInit r i t) :=
  Measurable.stronglyMeasurable <| by
    rw [funext (epsNoise_def τWorker M ζ f g ξ S η xInit r i t)]
    have hw : Measurable[filtrationRT τWorker M ζ g ξ S η xInit r t ⊔
        MeasurableSpace.comap (ξ r i t) inferInstance]
        (wLocal τWorker M ζ g ξ S η xInit r i t) :=
      (stronglyMeasurable_wLocal_filtrationRT τWorker M ζ g ξ S η xInit r t
        hi).measurable.mono le_sup_left le_rfl
    have hξt : Measurable[filtrationRT τWorker M ζ g ξ S η xInit r t ⊔
        MeasurableSpace.comap (ξ r i t) inferInstance] (ξ r i t) := by
      rw [measurable_iff_comap_le]; exact le_sup_right
    exact ((hg i).comp (hw.prodMk hξt)).sub ((TauCeti.measurable_gradient f).comp hw)

end

end FiltrationRT

end Adaptedness

/-! ### Independence lemmas from `AreSamplesAndMasksIndep` -/

section Independence

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω}
variable {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
variable {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
variable (hg : ∀ i, Measurable (Function.uncurry (g i)))
variable (hindep : AreSamplesAndMasksIndep P ξ S)
variable (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
include hg hindep

/-- The current sample $\xi_{i,t}^r$ is independent of the history $\mathcal{F}_{r,t}$. -/
theorem indep_sample_filtrationRT (r : ℕ) (i : Fin n) (t : ℕ) :
    Indep (MeasurableSpace.comap (ξ r i t) inferInstance)
      (filtrationRT τWorker M ζ g ξ S η xInit r t) P :=
  indep_of_indep_of_le_right (indep_sample_prefixStepSigma hindep r i t)
    (filtrationRT_le_prefixStepSigma τWorker M ζ hg ξ S η xInit r t)

/-- When $i \ne j$, the sample $\xi_{i,t}^r$ is independent of
$\mathcal{F}_{r,t} \vee \sigma(\xi_{j,t}^r)$. -/
theorem indep_sample_filtrationRT_sup_sample (r t : ℕ) {i j : Fin n} (hij : i ≠ j) :
    Indep (MeasurableSpace.comap (ξ r i t) inferInstance)
      (filtrationRT τWorker M ζ g ξ S η xInit r t ⊔
        MeasurableSpace.comap (ξ r j t) inferInstance) P := by
  let U : Set ((ℕ × Fin n × ℕ) ⊕ ℕ) := prefixStepSet n r t ∪ {Sum.inl (r, j, t)}
  have hfull : Indep (MeasurableSpace.comap (ξ r i t) inferInstance)
      (⨆ p ∈ U, atomSigma ξ S p) P :=
    indep_atom_iSup_of_disjoint (q := Sum.inl (r, i, t)) (U := U) hindep <| by
      rintro ((h | ⟨_, h⟩) | h)
      · exact Nat.lt_irrefl r h
      · exact Nat.lt_irrefl t h
      · exact hij (Prod.ext_iff.mp (Prod.ext_iff.mp (Sum.inl.inj h)).2).1
  refine indep_of_indep_of_le_right hfull (sup_le ?_ ?_)
  · exact (filtrationRT_le_prefixStepSigma τWorker M ζ hg ξ S η xInit r t).trans
      (iSup₂_le fun p hp ↦ le_biSup (atomSigma ξ S) (Set.mem_union_left _ hp))
  · exact le_biSup (atomSigma ξ S) (i := Sum.inl (r, j, t))
      (Set.mem_union_right _ (Set.mem_singleton _))

/-- The round-$r$ sparsification mask $S_r$ is independent of
$\sigma(\{x_i^r, y_i^r, z_i^r\}_{i=1}^n)$. -/
theorem indep_mask_xyzRoundSigma (r : ℕ) :
    Indep (MeasurableSpace.comap (S r) inferInstance)
      (xyzRoundSigma τWorker M ζ g ξ S η xInit r) P :=
  indep_of_indep_of_le_right
    (indep_atom_iSup_of_disjoint (q := Sum.inr r) hindep (Nat.lt_irrefl r))
    (xyzRoundSigma_le_roundSamplesSigma τWorker M ζ hg ξ S η xInit r)

/-- The round-$r$ sparsification mask $S_r$ is independent of
$\sigma(\{y_i^r, z_i^r\}_{i=1}^n)$. -/
theorem indep_mask_yzRoundSigma (r : ℕ) :
    Indep (MeasurableSpace.comap (S r) inferInstance)
      (yzRoundSigma τWorker M ζ g ξ S η xInit r) P :=
  indep_of_indep_of_le_right (indep_mask_xyzRoundSigma hg hindep τWorker M ζ η xInit r)
    (yzRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r)

end Independence

/-! ### Tonelli L² and integrability bounds -/

section MemLpBounds

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω}

private lemma memLp_workerAvg_of_coords {v : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) : MemLp (fun ω ↦ workerAvg (v ω)) 2 P := by
  rw [show (fun ω ↦ workerAvg (v ω)) = fun ω ↦ ((n : ℝ))⁻¹ • ∑ i : Fin n, v ω i from
    funext fun ω ↦ workerAvg_def _]
  exact memLp_inv_n_finset_sum Finset.univ fun i _ ↦ hv i

private lemma memLp_workerAvg_eq {v : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha : ∀ ω, a ω = workerAvg (v ω))
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) : MemLp a 2 P := by
  rw [funext ha]; exact memLp_workerAvg_of_coords hv

private lemma memLp_pi_sub {ι E : Type*} {u v w : Ω → ι → E} [NormedAddCommGroup E]
    (hu : ∀ i, MemLp (fun ω ↦ u ω i) 2 P) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (h : ∀ ω i, w ω i = u ω i - v ω i) (i : ι) : MemLp (fun ω ↦ w ω i) 2 P := by
  rw [show (fun ω ↦ w ω i) = fun ω ↦ u ω i - v ω i from funext fun ω ↦ h ω i]
  exact (hu i).sub (hv i)

private lemma integrable_disagreementVec {v : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) : Integrable (fun ω ↦ disagreementVec (v ω)) P := by
  rw [show (fun ω ↦ disagreementVec (v ω)) =
      fun ω ↦ ∑ i : Fin n, ‖v ω i - workerAvg (v ω)‖ ^ 2 from
    funext fun ω ↦ disagreementVec_def _]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hdiff := (hv i).sub (memLp_workerAvg_of_coords hv)
  exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff

private lemma integrable_disagreement_eq {v : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    {D : Ω → ℝ} (hD : ∀ ω, D ω = disagreementVec (v ω))
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P) : Integrable D P := by
  rw [funext hD]; exact integrable_disagreementVec hv

private lemma memLp_gradient_comp [IsFiniteMeasure P] {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsLSmooth f L) {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ gradient f (X ω)) 2 P := by
  have hae : AEStronglyMeasurable (fun ω ↦ gradient f (X ω)) P :=
    hf.hasLipschitzGrad.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hae]
  have hXsq := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hdom : Integrable (fun ω ↦ 2 * ‖gradient f 0‖ ^ 2 + 2 * L ^ 2 * ‖X ω‖ ^ 2) P :=
    (integrable_const _).add (hXsq.const_mul _)
  refine hdom.mono' (hae.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlip : ‖gradient f (X ω)‖ ≤ ‖gradient f 0‖ + L * ‖X ω‖ := by
    have h := (isLSmooth_iff.mp hf).2.2 (X ω) 0; simp only [sub_zero] at h
    linarith [norm_le_norm_sub_add (gradient f (X ω)) (gradient f 0)]
  have htwo : (‖gradient f 0‖ + L * ‖X ω‖) ^ 2 ≤ 2 * ‖gradient f 0‖ ^ 2 + 2 * L ^ 2 * ‖X ω‖ ^ 2 :=
    by nlinarith [sq_nonneg (‖gradient f 0‖ - L * ‖X ω‖)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans htwo

section
variable [IsProbabilityMeasure P]
variable {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
variable {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
variable (hindep : AreSamplesAndMasksIndep P ξ S)
include hindep

private lemma memLp_localTraj_of_prefix {G : ℝ} (hbdd : HasBoundedSecondMoment P g ξ G)
    (η : ℕ → ℝ) (r : ℕ) (i : Fin n) {xStart : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_meas : Measurable[prefixRoundSigma ξ S r] xStart) (hx_lp : MemLp xStart 2 P) (t : ℕ) :
    MemLp (fun ω ↦ localTraj g ξ η r i (xStart ω) t ω) 2 P := by
  induction t with
  | zero =>
    simp_rw [localTraj_zero]
    exact hx_lp
  | succ t ih =>
    simp_rw [localTraj_succ]
    have hw_meas : Measurable[prefixStepSigma ξ S r t]
        (fun ω ↦ localTraj g ξ η r i (xStart ω) t ω) :=
      measurable_localTraj (hasBoundedSecondMoment_meas hbdd) η r i
        (hx_meas.mono (prefixRoundSigma_le_prefixStepSigma ξ S r t) le_rfl)
        fun s hs ↦ measurable_sample_prefixStepSigma ξ S r i hs
    have hgrad : MemLp (fun ω ↦ g i (localTraj g ξ η r i (xStart ω) t ω) (ξ r i t ω)) 2 P :=
      memLp_two_comp_prodMk_of_indep
        (prefixStepSigma_le (areSamplesAndMasksIndep_meas_sample hindep)
          (areSamplesAndMasksIndep_meas_mask hindep) r t)
        hw_meas (areSamplesAndMasksIndep_meas_sample hindep r i t)
        (indep_sample_prefixStepSigma hindep r i t) (hasBoundedSecondMoment_meas hbdd i)
        (C := G ^ 2) (fun x ↦ ⟨(hasBoundedSecondMoment_iff.mp hbdd).2.2.1 r i t x,
          hasBoundedSecondMoment_le hbdd r i t x⟩)
    exact ih.sub (hgrad.const_smul (η r))

theorem memLp_localTraj {G : ℝ} (hbdd : HasBoundedSecondMoment P g ξ G)
    (η : ℕ → ℝ) (r : ℕ) (i : Fin n) (xStart : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    MemLp (localTraj g ξ η r i xStart t) 2 P :=
  memLp_localTraj_of_prefix hindep hbdd η r i
    (measurable_const_of (prefixRoundSigma ξ S r) xStart) (memLp_const xStart) t

section Variance
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {σ : ℝ} (hvar : HasBoundedVariance P f g ξ σ)
variable (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
include hvar

theorem memLp_epsNoise (r : ℕ) (i : Fin n) (t : ℕ) :
    MemLp (epsNoise τWorker M ζ f g ξ S η xInit r i t) 2 P := by
  have hφ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ g i p.1 p.2 - gradient f p.1) :=
    (hasBoundedVariance_meas hvar i).sub ((TauCeti.measurable_gradient f).comp measurable_fst)
  rw [funext (epsNoise_def τWorker M ζ f g ξ S η xInit r i t)]
  exact memLp_two_comp_prodMk_of_indep
    (prefixStepSigma_le (areSamplesAndMasksIndep_meas_sample hindep)
      (areSamplesAndMasksIndep_meas_mask hindep) r t)
    (measurable_wLocal_prefixStepSigma τWorker M ζ (hasBoundedVariance_meas hvar) ξ S η xInit r i
      t)
    (areSamplesAndMasksIndep_meas_sample hindep r i t)
    (indep_sample_prefixStepSigma hindep r i t) hφ (C := σ ^ 2)
    (fun x ↦ ⟨(hasBoundedVariance_iff.mp hvar).2.1 r i t x, hasBoundedVariance_le hvar r i t x⟩)

theorem memLp_avgNoise (r t : ℕ) : MemLp (avgNoise τWorker M ζ f g ξ S η xInit r t) 2 P := by
  rw [funext (avgNoise_def τWorker M ζ f g ξ S η xInit r t)]
  exact memLp_inv_n_finset_sum _ fun i _ ↦ memLp_epsNoise hindep hvar τWorker M ζ η xInit r i t

end Variance

section SecondMoment
variable {G : ℝ} (hbdd : HasBoundedSecondMoment P g ξ G)
variable (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
include hbdd

theorem memLp_stochGrad_eval (r : ℕ) (i : Fin n) (t : ℕ) :
    MemLp (fun ω ↦ g i (wLocal τWorker M ζ g ξ S η xInit r i t ω) (ξ r i t ω)) 2 P :=
  memLp_two_comp_prodMk_of_indep
    (prefixStepSigma_le (areSamplesAndMasksIndep_meas_sample hindep)
      (areSamplesAndMasksIndep_meas_mask hindep) r t)
    (measurable_wLocal_prefixStepSigma τWorker M ζ (hasBoundedSecondMoment_meas hbdd) ξ S η xInit
      r i t)
    (areSamplesAndMasksIndep_meas_sample hindep r i t)
    (indep_sample_prefixStepSigma hindep r i t)
    (hasBoundedSecondMoment_meas hbdd i) (C := G ^ 2)
    (fun x ↦ ⟨(hasBoundedSecondMoment_iff.mp hbdd).2.2.1 r i t x,
      hasBoundedSecondMoment_le hbdd r i t x⟩)

theorem memLp_xRound (r : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ xRound τWorker M ζ g ξ S η xInit r ω i) 2 P := by
  induction r generalizing i with
  | zero =>
    simp_rw [xRound_zero]
    exact memLp_const (xInit i)
  | succ r ih =>
    have hx_meas := measurable_xRound_prefixRoundSigma τWorker M ζ
      (hasBoundedSecondMoment_meas hbdd) ξ S η xInit r
    have hw_lp (j : Fin n) (t : ℕ) : MemLp (wLocal τWorker M ζ g ξ S η xInit r j t) 2 P := by
      rw [funext (wLocal_def τWorker M ζ g ξ S η xInit r j t)]
      exact memLp_localTraj_of_prefix hindep hbdd η r j
        ((measurable_pi_eval_iff _ _).mp hx_meas j) (ih j) t
    have hy_lp (j : Fin n) : MemLp (fun ω ↦ yRound τWorker M ζ g ξ S η xInit r ω j) 2 P := by
      simp_rw [yRound_apply]; exact hw_lp j _
    have hz_lp : MemLp (fun ω ↦ zRound τWorker M ζ g ξ S η xInit r ω i) 2 P := by
      simp_rw [zRound_apply]; exact hw_lp i _
    have hyAvg_lp : MemLp (yAvg τWorker M ζ g ξ S η xInit r) 2 P :=
      memLp_workerAvg_eq (yAvg_def τWorker M ζ g ξ S η xInit r) hy_lp
    have hg_m := hasBoundedSecondMoment_meas hbdd
    have hξ_m := areSamplesAndMasksIndep_meas_sample hindep
    have hS_m := areSamplesAndMasksIndep_meas_mask hindep
    have hmask_meas : Measurable (fun ω ↦ maskProj (S r ω)
        (yAvg τWorker M ζ g ξ S η xInit r ω - yRound τWorker M ζ g ξ S η xInit r ω i)) :=
      (measurable_uncurry_maskProj d).comp ((hS_m r).prodMk
        ((measurable_yAvg τWorker M ζ hg_m hξ_m hS_m η xInit r).sub
          ((measurable_pi_iff.mp (measurable_yRound τWorker M ζ hg_m hξ_m hS_m η xInit r)) i)))
    have hmask_lp := (hyAvg_lp.sub (hy_lp i)).mono
      hmask_meas.stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ norm_maskProj_le _ _)
    simp_rw [xRound_succ, delayCorrectedMerge_serverMessage_eq, ← yAvg_def]
    exact hz_lp.add hmask_lp

theorem memLp_wLocal (r : ℕ) (i : Fin n) (t : ℕ) :
    MemLp (wLocal τWorker M ζ g ξ S η xInit r i t) 2 P := by
  have hx_meas := measurable_xRound_prefixRoundSigma τWorker M ζ
    (hasBoundedSecondMoment_meas hbdd) ξ S η xInit r
  rw [funext (wLocal_def τWorker M ζ g ξ S η xInit r i t)]
  exact memLp_localTraj_of_prefix hindep hbdd η r i ((measurable_pi_eval_iff _ _).mp hx_meas i)
    (memLp_xRound hindep hbdd τWorker M ζ η xInit r i) t

theorem memLp_yRound (r : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ yRound τWorker M ζ g ξ S η xInit r ω i) 2 P := by
  simp_rw [yRound_apply]; exact memLp_wLocal hindep hbdd τWorker M ζ η xInit r i _

theorem memLp_zRound (r : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ zRound τWorker M ζ g ξ S η xInit r ω i) 2 P := by
  simp_rw [zRound_apply]; exact memLp_wLocal hindep hbdd τWorker M ζ η xInit r i _

theorem memLp_xAvg (r : ℕ) : MemLp (xAvg τWorker M ζ g ξ S η xInit r) 2 P :=
  memLp_workerAvg_eq (xAvg_def τWorker M ζ g ξ S η xInit r)
    (memLp_xRound hindep hbdd τWorker M ζ η xInit r)

theorem memLp_yAvg (r : ℕ) : MemLp (yAvg τWorker M ζ g ξ S η xInit r) 2 P :=
  memLp_workerAvg_eq (yAvg_def τWorker M ζ g ξ S η xInit r)
    (memLp_yRound hindep hbdd τWorker M ζ η xInit r)

theorem memLp_zAvg (r : ℕ) : MemLp (zAvg τWorker M ζ g ξ S η xInit r) 2 P :=
  memLp_workerAvg_eq (zAvg_def τWorker M ζ g ξ S η xInit r)
    (memLp_zRound hindep hbdd τWorker M ζ η xInit r)

theorem memLp_uDrift (r : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ uDrift τWorker M ζ g ξ S η xInit r ω i) 2 P :=
  memLp_pi_sub (memLp_yRound hindep hbdd τWorker M ζ η xInit r)
    (memLp_xRound hindep hbdd τWorker M ζ η xInit r)
    (fun _ j ↦ uDrift_apply _ _ _ _ _ _ _ _ _ _ j) i

theorem memLp_vDrift (r : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ vDrift τWorker M ζ g ξ S η xInit r ω i) 2 P :=
  memLp_pi_sub (memLp_zRound hindep hbdd τWorker M ζ η xInit r)
    (memLp_yRound hindep hbdd τWorker M ζ η xInit r)
    (fun _ j ↦ vDrift_apply _ _ _ _ _ _ _ _ _ _ j) i

theorem memLp_avgStochGrad (r t : ℕ) :
    MemLp (avgStochGrad τWorker M ζ g ξ S η xInit r t) 2 P := by
  rw [funext (avgStochGrad_def τWorker M ζ g ξ S η xInit r t)]
  exact memLp_inv_n_finset_sum _ fun i _ ↦
    memLp_stochGrad_eval hindep hbdd τWorker M ζ η xInit r i t

theorem memLp_roundStochGrad (r : ℕ) :
    MemLp (roundStochGrad τWorker M ζ g ξ S η xInit r) 2 P := by
  rw [funext (roundStochGrad_def τWorker M ζ g ξ S η xInit r)]
  exact memLp_finset_sum_fun _ fun t _ ↦ memLp_avgStochGrad hindep hbdd τWorker M ζ η xInit r t

theorem integrable_disagreementX (r : ℕ) :
    Integrable (disagreementX τWorker M ζ g ξ S η xInit r) P :=
  integrable_disagreement_eq (disagreementX_def τWorker M ζ g ξ S η xInit r)
    (memLp_xRound hindep hbdd τWorker M ζ η xInit r)

theorem integrable_disagreementY (r : ℕ) :
    Integrable (disagreementY τWorker M ζ g ξ S η xInit r) P :=
  integrable_disagreement_eq (disagreementY_def τWorker M ζ g ξ S η xInit r)
    (memLp_yRound hindep hbdd τWorker M ζ η xInit r)

theorem integrable_disagreementZ (r : ℕ) :
    Integrable (disagreementZ τWorker M ζ g ξ S η xInit r) P :=
  integrable_disagreement_eq (disagreementZ_def τWorker M ζ g ξ S η xInit r)
    (memLp_zRound hindep hbdd τWorker M ζ η xInit r)

theorem integrable_disagreementU (r : ℕ) :
    Integrable (disagreementU τWorker M ζ g ξ S η xInit r) P :=
  integrable_disagreement_eq (disagreementU_def τWorker M ζ g ξ S η xInit r)
    (memLp_uDrift hindep hbdd τWorker M ζ η xInit r)

theorem integrable_disagreementV (r : ℕ) :
    Integrable (disagreementV τWorker M ζ g ξ S η xInit r) P :=
  integrable_disagreement_eq (disagreementV_def τWorker M ζ g ξ S η xInit r)
    (memLp_vDrift hindep hbdd τWorker M ζ η xInit r)

section Smoothness
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : IsLSmooth f L)
include hf

theorem memLp_gradient_wLocal (r : ℕ) (i : Fin n) (t : ℕ) :
    MemLp (fun ω ↦ gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)) 2 P :=
  memLp_gradient_comp hf (memLp_wLocal hindep hbdd τWorker M ζ η xInit r i t)

theorem memLp_gradient_xAvg (r : ℕ) :
    MemLp (fun ω ↦ gradient f (xAvg τWorker M ζ g ξ S η xInit r ω)) 2 P :=
  memLp_gradient_comp hf (memLp_xAvg hindep hbdd τWorker M ζ η xInit r)

theorem memLp_avgTrueGrad (r t : ℕ) :
    MemLp (avgTrueGrad τWorker M ζ f g ξ S η xInit r t) 2 P := by
  rw [funext (avgTrueGrad_def τWorker M ζ f g ξ S η xInit r t)]
  exact memLp_inv_n_finset_sum _ fun i _ ↦
    memLp_gradient_wLocal hindep hbdd τWorker M ζ η xInit hf r i t

theorem integrable_f_xAvg (r : ℕ) :
    Integrable (fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit r ω)) P := by
  have hx := memLp_xAvg hindep hbdd τWorker M ζ η xInit r
  have hae : AEStronglyMeasurable (fun ω ↦ f (xAvg τWorker M ζ g ξ S η xInit r ω)) P :=
    hf.hasLipschitzGrad.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable
  have hx1 := (hx.integrable one_le_two).norm
  have hx2 := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
  have hdom := ((integrable_const |f 0|).add (hx1.const_mul ‖gradient f 0‖)).add
    (hx2.const_mul (L / 2))
  refine hdom.mono' hae (Filter.Eventually.of_forall fun ω ↦ ?_)
  set x := xAvg τWorker M ζ g ξ S η xInit r ω
  have hsand := hf.hasLipschitzGrad.abs_sub_sub_inner_le 0 x
  simp only [sub_zero] at hsand
  have hinner := abs_real_inner_le_norm (gradient f 0) x
  rw [Real.norm_eq_abs]
  calc
    |f x| = |(f x - f 0 - ⟪gradient f 0, x⟫) + (f 0 + ⟪gradient f 0, x⟫)| := by ring_nf
    _ ≤ |f x - f 0 - ⟪gradient f 0, x⟫| + |f 0 + ⟪gradient f 0, x⟫| := abs_add_le _ _
    _ ≤ L / 2 * ‖x‖ ^ 2 + (|f 0| + |⟪gradient f 0, x⟫|) := add_le_add hsand (abs_add_le _ _)
    _ ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + L / 2 * ‖x‖ ^ 2 := by linarith

end Smoothness

end SecondMoment

end

end MemLpBounds

/-! ### Conditional expectation identities -/

section CondExpIdentities

private lemma condExp_epsNoise_ae_eq_zero_of_indep {Ω Ξ : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {σ : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (i : Fin n) (t : ℕ)
    (hm : m ≤ mΩ) (hw : Measurable[m] (wLocal τWorker M ζ g ξ S η xInit r i t))
    (hind : Indep (MeasurableSpace.comap (ξ r i t) inferInstance) m P) :
    P[epsNoise τWorker M ζ f g ξ S η xInit r i t | m] =ᵐ[P] 0 := by
  have hφ : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
      g i p.1 p.2 - gradient f p.1) :=
    ((isUnbiasedGrad_meas hunb i).sub
      ((TauCeti.measurable_gradient f).comp measurable_fst)).stronglyMeasurable
  have hint : Integrable (epsNoise τWorker M ζ f g ξ S η xInit r i t) P :=
    (memLp_epsNoise hindep hvar τWorker M ζ η xInit r i t).integrable one_le_two
  rw [funext (epsNoise_def τWorker M ζ f g ξ S η xInit r i t)] at hint ⊢
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hw (areSamplesAndMasksIndep_meas_sample hindep r i t) hind hφ hint
  refine hcond.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsub := integral_sub
    ((isUnbiasedGrad_iff.mp hunb).2.1 r i t (wLocal τWorker M ζ g ξ S η xInit r i t ω))
    (integrable_const (gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)))
  simp only [Pi.zero_apply] at hsub ⊢
  rw [hsub, isUnbiasedGrad_integral hunb r i t _, integral_const, probReal_univ, one_smul,
    sub_self]

private lemma condExp_inv_n_finsetSum {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {ι : Type*} (s : Finset ι)
    {F G : ι → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i ∈ s, Integrable (F i) P) (heq : ∀ i ∈ s, P[F i | m] =ᵐ[P] G i) :
    P[fun ω ↦ ((n : ℝ))⁻¹ • ∑ i ∈ s, F i ω | m] =ᵐ[P]
      fun ω ↦ ((n : ℝ))⁻¹ • ∑ i ∈ s, G i ω := by
  rw [show (fun ω ↦ ((n : ℝ))⁻¹ • ∑ i ∈ s, F i ω) = ((n : ℝ))⁻¹ • ∑ i ∈ s, F i from
    funext fun ω ↦ by simp only [Pi.smul_apply, Finset.sum_apply]]
  have hsmul := condExp_smul (m₀ := mΩ) (μ := P) (((n : ℝ))⁻¹) (∑ i ∈ s, F i) m
  have hsum := condExp_finsetSum hF m
  have hfeq := eventuallyEq_finset_sum s heq
  filter_upwards [hsmul, hsum, hfeq] with ω h1 h2 h3
  simp only [Pi.smul_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

section
variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin d) → ℝ}
variable {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
variable {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {σ G : ℝ}
variable (hindep : AreSamplesAndMasksIndep P ξ S)
include hindep

private lemma condExp_wLocal_filtrationRT_ae_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
    (r t : ℕ) {i : Fin n} (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t)
    {φ : EuclideanSpace ℝ (Fin d) × Ξ → E} (hφ : StronglyMeasurable φ)
    (hint : Integrable (fun ω ↦ φ (wLocal τWorker M ζ g ξ S η xInit r i t ω, ξ r i t ω)) P) :
    P[fun ω ↦ φ (wLocal τWorker M ζ g ξ S η xInit r i t ω, ξ r i t ω) |
        filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P]
      fun ω ↦ ∫ z, φ (wLocal τWorker M ζ g ξ S η xInit r i t ω, z) ∂(P.map (ξ r i t)) :=
  TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (filtrationRT_le τWorker M ζ hg (areSamplesAndMasksIndep_meas_sample hindep)
      (areSamplesAndMasksIndep_meas_mask hindep) η xInit r t)
    (stronglyMeasurable_wLocal_filtrationRT τWorker M ζ g ξ S η xInit r t hi).measurable
    (areSamplesAndMasksIndep_meas_sample hindep r i t)
    (indep_sample_filtrationRT hg hindep τWorker M ζ η xInit r i t) hφ hint

/-- Conditional zero mean of worker noise given $\mathcal{F}_{r,t}$:
$\mathbb{E}[\varepsilon_{i,t}^r \mid \mathcal{F}_{r,t}] = 0$ almost surely for $i \in A_t$. -/
theorem condExp_epsNoise_filtrationRT_ae_eq_zero (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) {i : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t) :
    P[epsNoise τWorker M ζ f g ξ S η xInit r i t |
      filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P] 0 :=
  condExp_epsNoise_ae_eq_zero_of_indep hindep hunb hvar τWorker M ζ η xInit r i t
    (filtrationRT_le τWorker M ζ (isUnbiasedGrad_meas hunb)
      (areSamplesAndMasksIndep_meas_sample hindep) (areSamplesAndMasksIndep_meas_mask hindep)
      η xInit r t)
    (stronglyMeasurable_wLocal_filtrationRT τWorker M ζ g ξ S η xInit r t hi).measurable
    (indep_sample_filtrationRT (isUnbiasedGrad_meas hunb) hindep τWorker M ζ η xInit r i t)

/-- Conditional zero mean of worker noise given $\mathcal{F}_{r,t} \vee \sigma(\xi_{j,t}^r)$
for $i \in A_t$ and $i \ne j$. -/
theorem condExp_epsNoise_filtrationRT_sup_sample_ae_eq_zero (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) {i j : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t) (hij : i ≠ j) :
    P[epsNoise τWorker M ζ f g ξ S η xInit r i t |
      filtrationRT τWorker M ζ g ξ S η xInit r t ⊔
        MeasurableSpace.comap (ξ r j t) inferInstance] =ᵐ[P] 0 :=
  condExp_epsNoise_ae_eq_zero_of_indep hindep hunb hvar τWorker M ζ η xInit r i t
    (sup_le (filtrationRT_le τWorker M ζ (isUnbiasedGrad_meas hunb)
        (areSamplesAndMasksIndep_meas_sample hindep) (areSamplesAndMasksIndep_meas_mask hindep)
        η xInit r t)
      (measurable_iff_comap_le.mp (areSamplesAndMasksIndep_meas_sample hindep r j t)))
    ((stronglyMeasurable_wLocal_filtrationRT τWorker M ζ g ξ S η xInit r t hi).measurable.mono
      le_sup_left le_rfl)
    (indep_sample_filtrationRT_sup_sample (isUnbiasedGrad_meas hunb) hindep τWorker M ζ η xInit
      r t hij)

/-- Conditional zero mean of the averaged noise $\bar\varepsilon_t^r$ given
$\mathcal{F}_{r,t}$. -/
theorem condExp_avgNoise_filtrationRT_ae_eq_zero (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) :
    P[avgNoise τWorker M ζ f g ξ S η xInit r t |
      filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P] 0 := by
  rw [funext (avgNoise_def τWorker M ζ f g ξ S η xInit r t)]
  refine (condExp_inv_n_finsetSum (n := n) _
    (fun i _ ↦ (memLp_epsNoise hindep hvar τWorker M ζ η xInit r i t).integrable one_le_two)
    fun i hi ↦ condExp_epsNoise_filtrationRT_ae_eq_zero hindep hunb hvar τWorker M ζ η xInit r t
      hi).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.zero_apply, Finset.sum_const_zero, smul_zero]

/-- Conditional variance bound given $\mathcal{F}_{r,t}$:
$\mathbb{E}[\|\varepsilon_{i,t}^r\|^2 \mid \mathcal{F}_{r,t}] \le \sigma^2$ almost surely for
$i \in A_t$. -/
theorem condExp_epsNoise_norm_sq_filtrationRT_ae_le (hvar : HasBoundedVariance P f g ξ σ)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) {i : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t) :
    P[fun ω ↦ ‖epsNoise τWorker M ζ f g ξ S η xInit r i t ω‖ ^ 2 |
      filtrationRT τWorker M ζ g ξ S η xInit r t] ≤ᵐ[P] fun _ ↦ σ ^ 2 := by
  have hφ : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
      ‖g i p.1 p.2 - gradient f p.1‖ ^ 2) :=
    (((hasBoundedVariance_meas hvar i).sub
      ((TauCeti.measurable_gradient f).comp measurable_fst)).norm.pow_const 2).stronglyMeasurable
  have hmem := memLp_epsNoise hindep hvar τWorker M ζ η xInit r i t
  have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  simp_rw [epsNoise_def] at hint ⊢
  exact (condExp_wLocal_filtrationRT_ae_eq hindep (hasBoundedVariance_meas hvar) τWorker M ζ η
    xInit r t hi hφ hint).le.trans (Filter.Eventually.of_forall fun ω ↦
      hasBoundedVariance_le hvar r i t (wLocal τWorker M ζ g ξ S η xInit r i t ω))

/-- Conditional second-moment bound given $\mathcal{F}_{r,t}$:
$\mathbb{E}[\|g_i(w_{i,t}^r, \xi_{i,t}^r)\|^2 \mid \mathcal{F}_{r,t}] \le G^2$ almost surely for
$i \in A_t$. -/
theorem condExp_stochGrad_norm_sq_filtrationRT_ae_le (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) {i : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t) :
    P[fun ω ↦ ‖g i (wLocal τWorker M ζ g ξ S η xInit r i t ω) (ξ r i t ω)‖ ^ 2 |
      filtrationRT τWorker M ζ g ξ S η xInit r t] ≤ᵐ[P] fun _ ↦ G ^ 2 := by
  have hφ : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
      ‖g i p.1 p.2‖ ^ 2) :=
    ((hasBoundedSecondMoment_meas hbdd i).norm.pow_const 2).stronglyMeasurable
  have hmem := memLp_stochGrad_eval hindep hbdd τWorker M ζ η xInit r i t
  have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  exact (condExp_wLocal_filtrationRT_ae_eq hindep (hasBoundedSecondMoment_meas hbdd) τWorker M ζ η
    xInit r t hi hφ hint).le.trans (Filter.Eventually.of_forall fun ω ↦
      hasBoundedSecondMoment_le hbdd r i t (wLocal τWorker M ζ g ξ S η xInit r i t ω))

/-- Conditional expectation of an active worker's stochastic gradient given $\mathcal{F}_{r,t}$
equals the true gradient $\nabla f(w_{i,t}^r)$. -/
theorem condExp_stochGrad_filtrationRT_ae_eq (hunb : IsUnbiasedGrad P f g ξ)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) {i : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t) :
    P[fun ω ↦ g i (wLocal τWorker M ζ g ξ S η xInit r i t ω) (ξ r i t ω) |
      filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P]
        fun ω ↦ gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω) :=
  (condExp_wLocal_filtrationRT_ae_eq hindep (isUnbiasedGrad_meas hunb) τWorker M ζ η xInit r t hi
    (isUnbiasedGrad_meas hunb i).stronglyMeasurable
    ((memLp_stochGrad_eval hindep hbdd τWorker M ζ η xInit r i t).integrable one_le_two)).trans
    (Filter.Eventually.of_forall fun ω ↦
      isUnbiasedGrad_integral hunb r i t (wLocal τWorker M ζ g ξ S η xInit r i t ω))

/-- Conditional expectation of the active-worker stochastic gradient average given
$\mathcal{F}_{r,t}$ equals $\bar\nabla_t^r = \frac{1}{n} \sum_{i \in A_t} \nabla f(w_{i,t}^r)$. -/
theorem condExp_avgStochGrad_filtrationRT_ae_eq (hunb : IsUnbiasedGrad P f g ξ)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) :
    P[avgStochGrad τWorker M ζ g ξ S η xInit r t |
      filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P]
        avgTrueGrad τWorker M ζ f g ξ S η xInit r t := by
  rw [funext (avgStochGrad_def τWorker M ζ g ξ S η xInit r t)]
  refine (condExp_inv_n_finsetSum (n := n) _
    (fun i _ ↦ (memLp_stochGrad_eval hindep hbdd τWorker M ζ η xInit r i t).integrable one_le_two)
    fun i hi ↦ condExp_stochGrad_filtrationRT_ae_eq hindep hunb hbdd τWorker M ζ η xInit r t
      hi).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [avgTrueGrad_def]

end

end CondExpIdentities

end Papers.arxiv_2605_20866
