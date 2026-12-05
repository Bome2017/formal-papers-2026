module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18433.Frame
public import Papers.arxiv_2606_18433.PoissonCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Refutation of Theorem 3.1 (`\label{existence_theorem}`) (`arXiv:2606.18433`)

Formalizes standard-Lean-axiom refutations of Theorem 3.1 (`\label{existence_theorem}`) of
Mohammed Elhachemy, *On a class of Reflected Mean-Field Stochastic Differential Equations with
jumps* (`arXiv:2606.18433`), under both continuous `A` (as claimed in Section 5) and general
càdlàg `A`, together with shared helpers and joint non-vacuity witnesses for Section 2 hypotheses.

## Main declarations

* `Papers.«arxiv-2606.18433».no_continuous_A_large_jump_ball`: reusable non-existence witness
  for large constant jumps (`γ ≡ 3 • e₁`) in `Metric.ball 0 1` under continuous `A`.
* `Papers.«arxiv-2606.18433».not_theorem3_1_continuous_A`: refutes Theorem 3.1
  (`\label{existence_theorem}`) for continuous increasing processes `A`.
* `Papers.«arxiv-2606.18433».not_theorem3_1_cadlag_A`: refutes Theorem 3.1
  (`\label{existence_theorem}`) even allowing càdlàg `A`, via a heavy-tailed Lévy measure
  satisfying $(\mathcal{H}.1)$–$(\mathcal{H}.4)$.
* `Papers.«arxiv-2606.18433».exists_nonempty_theorem3_1_witnesses`: joint non-vacuity witness.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 3 (`\label{existence_theorem}`,
  lines 175–177).

## Formalization notes

See `README.md#formalization-notes` for full documentation of the refuted claims.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

/-! ### 1. Shared Building Blocks and Stochastic Integral Helpers -/

section Helpers

/-- First standard basis vector `e₁` in `ℝ²`. -/
def unitVecE1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

@[simp]
lemma norm_unitVecE1 : ‖unitVecE1‖ = 1 := by
  simp [unitVecE1]

theorem unitVecE1_def : unitVecE1 = EuclideanSpace.single 0 1 := by
  unfold unitVecE1
  rfl

lemma unitVecE1_ofLp_zero : unitVecE1.ofLp 0 = 1 := by
  simp [unitVecE1]

lemma unitVecE1_ofLp_one : unitVecE1.ofLp 1 = 0 := by
  simp [unitVecE1]

/-- Standard non-zero mark `e₀ = (1) ∈ ℝ¹ \ {0}`. -/
def unitMarkE0 : NonZeroEuclidean 1 :=
  ⟨EuclideanSpace.single 0 1, by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    simp at h0⟩

/-- Unit Dirac Lévy measure `δ_{e₀}` on `ℝ¹ \ {0}`. -/
def diracLevyMeasure : Measure (NonZeroEuclidean 1) :=
  Measure.dirac unitMarkE0

theorem diracLevyMeasure_def : diracLevyMeasure = Measure.dirac unitMarkE0 := by
  unfold diracLevyMeasure
  rfl

@[simp]
lemma diracLevyMeasure_univ : diracLevyMeasure Set.univ = 1 := by
  simp [diracLevyMeasure]

instance diracLevyMeasure_isFiniteMeasure : IsFiniteMeasure diracLevyMeasure := by
  unfold diracLevyMeasure
  infer_instance

lemma diracLevyMeasure_isLevyIntensity : IsLevyIntensity diracLevyMeasure := by
  refine isLevyIntensity_iff.mpr ⟨inferInstance, ?_⟩
  refine Integrable.of_bound
    ((continuous_const.min ((continuous_subtype_val.norm).pow 2)).measurable.aestronglyMeasurable)
    1 (ae_of_all diracLevyMeasure fun e ↦ ?_)
  rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact min_le_left _ _

lemma diracLevyMeasure_univ_toReal : (diracLevyMeasure Set.univ).toReal = 1 := by
  simp [diracLevyMeasure]

lemma ball2_zero_mem_closure (R : ℝ) (hR : 0 < R) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  rw [closure_ball 0 hR.ne']
  exact mem_closedBall_self hR.le

lemma unitVecE1_mem_frontier_ball1 :
    unitVecE1 ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm,
    norm_unitVecE1]

lemma unitVecE1_mem_closure_ball1 :
    unitVecE1 ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  frontier_subset_closure unitVecE1_mem_frontier_ball1

lemma ae_itoIntegral_eq_zero_of_zero {d k : ℕ} {T : ℝ≥0} {Ω : Type*} {ℱ₀ mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
    {I_W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hIW : ∀ i _ : Fin d, BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (I_W s ω).ofLp i = ∑ l : Fin d,
        ((isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal
          l).itoIntegral (fun _ _ ↦ (0 : ℝ)) s ω) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, I_W s ω = 0 := by
  have hd : 0 < d := (isReflectedMFSDEFrame_iff.mp hF).1
  let j0 : Fin d := ⟨0, hd⟩
  have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (I_W s ω).ofLp i = 0 := by
    intro i
    have hi := (hIW i j0).2
    have hl : ∀ l : Fin d, ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        ((isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal
          l).itoIntegral (fun _ _ ↦ (0 : ℝ)) s ω = 0 := fun l ↦
      ((isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal
        l).itoIntegral_zero_indist (hF.ae_continuous_W l)
    rw [← ae_all_iff] at hl
    filter_upwards [hi, hl] with ω hω h0 s
    rw [hω s]
    exact Finset.sum_eq_zero fun l _ ↦ h0 l s
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with ω hω s
  ext i
  exact hω i s

lemma brownianIntegrable_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [SFinite P] :
    BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
  (TauCeti.brownianIntegrable_const_iff (ξ := fun _ ↦ (0 : ℝ))).mpr
    ⟨stronglyMeasurable_const, MemLp.zero'⟩

lemma zero_itoIntegral_spec {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)}
    (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) :
    ∀ i _ : Fin d, BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) s ω).ofLp i =
        ∑ l : Fin d,
          ((isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal
            l).itoIntegral (fun _ _ ↦ (0 : ℝ)) s ω := by
  have := hF.isProbabilityMeasure
  intro i _
  refine ⟨brownianIntegrable_zero ℱ P, ?_⟩
  have hl : ∀ l : Fin d, ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      ((isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal
        l).itoIntegral (fun _ _ ↦ (0 : ℝ)) s ω = 0 := fun l ↦
    ((isReflectedMFSDEFrame_iff.mp hF).2.2.2.2.2.2.2.2.1.coord_isFilteredPreBrownianReal
      l).itoIntegral_zero_indist (hF.ae_continuous_W l)
  rw [← ae_all_iff] at hl
  filter_upwards [hl] with ω hω s
  simp [hω]

lemma isCompensated_zero_vector_of_frame {d k : ℕ} {T : ℝ≥0} {Ω : Type*}
    {ℱ₀ mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam) :
    IsVecCompensatedPoissonIntegral ℱ N lam P (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) := by
  have := (isLevyIntensity_iff.mp hF.isLevyIntensity).1
  exact isVecCompensatedPoissonIntegral_zero hF.isPoissonRandomMeasure hF.measurable_N_Ioc
    hF.indep_restrict_Ioi

lemma measurable_const_H1 {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (v : EuclideanSpace ℝ (Fin d)) (m : Matrix (Fin d) (Fin d) ℝ)
    (g : NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)) (hg : Measurable g) :
    SatisfiesCoeffH1 T (fun (_ : Ω × Ω) _ _ _ ↦ v) (fun (_ : Ω × Ω) _ _ _ ↦ m)
      (fun (_ : Ω × Ω) _ _ _ e ↦ g e) := by
  refine satisfiesCoeffH1_iff.mpr ⟨measurable_const, measurable_const, ?_, ?_⟩
  · exact hg.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · intro _ _ _ _
    exact ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩

/-- Ambient-measurable half-split event `{ω | ω.1 < 1/2}` on `CanonicalOmega 2 1`. -/
def canonicalHalfEvent : Set (CanonicalOmega 2 1) :=
  {ω | ω.1 < (1 / 2 : ℝ)}

lemma canonicalHalfEvent_eq_preimage :
    canonicalHalfEvent = (Prod.fst : CanonicalOmega 2 1 → ℝ) ⁻¹' Set.Iio (1 / 2 : ℝ) := by
  unfold canonicalHalfEvent
  rfl

lemma measurableSet_ambient_canonicalHalfEvent : MeasurableSet canonicalHalfEvent :=
  measurableSet_Iio.preimage measurable_fst

lemma measurableSet_filtration_canonicalHalfEvent {T : ℝ≥0} (lam : Measure (NonZeroEuclidean 1))
    [SigmaFinite lam] (hF : IsReflectedMFSDEFrame 2 1 T (canonicalInitSigma 2 1 lam)
      (canonicalFiltration 2 1 lam) (canonicalMeasure 2 1 lam) (canonicalBrownian 2 1)
      (canonicalPoisson 2 1) lam) (t : ℝ≥0) :
    MeasurableSet[canonicalFiltration 2 1 lam t] canonicalHalfEvent := by
  rw [canonicalHalfEvent_eq_preimage]
  exact hF.init_le_filtration t _ (measurableSet_canonicalInitSigma_fst 2 1 lam measurableSet_Iio)

lemma canonicalMeasure_canonicalHalfEvent (lam : Measure (NonZeroEuclidean 1))
    [SigmaFinite lam] :
    canonicalMeasure 2 1 lam canonicalHalfEvent = ENNReal.ofReal (1 / 2) := by
  rw [canonicalHalfEvent_eq_preimage, canonicalMeasure_preimage_fst 2 1 lam measurableSet_Iio,
    show Set.Iio (1 / 2 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) by
      ext x
      exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, by linarith⟩⟩,
    Real.volume_Ioo, sub_zero]

lemma canonicalMeasure_canonicalHalfEvent_compl (lam : Measure (NonZeroEuclidean 1))
    [SigmaFinite lam] :
    canonicalMeasure 2 1 lam canonicalHalfEventᶜ = ENNReal.ofReal (1 / 2) := by
  rw [measure_compl measurableSet_ambient_canonicalHalfEvent (measure_ne_top _ _),
    canonicalMeasure_canonicalHalfEvent lam, measure_univ,
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_sub 1 (by norm_num)]
  norm_num

private lemma stieltjes_norm_integral_le {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ : ℝ} (hM₁ : ∀ x, ‖gradient φ x‖ ≤ M₁)
    {A : ℝ≥0 → ℝ} {t T a b : ℝ≥0} (htT : t ≤ T) (hAt : A t = 0)
    (hmono : MonotoneOn A (Set.Icc t T))
    (hrc : ∀ s ∈ Set.Ico t T, ContinuousWithinAt A (Set.Ici s) s)
    (hta : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {X : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal)) (Set.Ioc (t : ℝ) (b : ℝ))
      (stieltjesOfSegment A t T).measure) :
    ‖∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal)
        ∂(stieltjesOfSegment A t T).measure‖ ≤
      M₁ * (A b - A a) := by
  let μA := (stieltjesOfSegment A t T).measure
  have hint_ab : IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal))
      (Set.Ioc (a : ℝ) (b : ℝ)) μA :=
    hint.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_le_coe.mpr hta))
  have hmeas_Ioc : μA (Set.Ioc (a : ℝ) (b : ℝ)) = ENNReal.ofReal (A b - A a) := by
    rw [StieltjesFunction.measure_Ioc,
      stieltjesOfSegment_apply htT hAt hmono hrc (hta.trans hab) hbT,
      stieltjesOfSegment_apply htT hAt hmono hrc hta (hab.trans hbT)]
  have hsub_nn : 0 ≤ A b - A a := sub_nonneg.mpr
    (hmono ⟨hta, hab.trans hbT⟩ ⟨hta.trans hab, hbT⟩ hab)
  have hfin : μA (Set.Ioc (a : ℝ) (b : ℝ)) < ⊤ := by
    rw [hmeas_Ioc]
    exact ENNReal.ofReal_lt_top
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M₁) (Set.Ioc (a : ℝ) (b : ℝ)) μA :=
    integrableOn_const hfin.ne
  have h1 : ‖∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal) ∂μA‖ ≤
      ∫ r in Set.Ioc (a : ℝ) (b : ℝ), ‖gradient φ (X r.toNNReal)‖ ∂μA :=
    norm_integral_le_integral_norm _
  have h2 : ∫ r in Set.Ioc (a : ℝ) (b : ℝ), ‖gradient φ (X r.toNNReal)‖ ∂μA ≤
      ∫ r in Set.Ioc (a : ℝ) (b : ℝ), M₁ ∂μA :=
    setIntegral_mono_on hint_ab.norm hint_const measurableSet_Ioc fun r _ ↦ hM₁ _
  have h3 : ∫ r in Set.Ioc (a : ℝ) (b : ℝ), M₁ ∂μA = M₁ * (A b - A a) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hmeas_Ioc, ENNReal.toReal_ofReal hsub_nn,
      mul_comm]
  exact h1.trans (h2.trans_eq h3)

end Helpers

/-! ### 2. Refutation of Theorem 3.1 (`\label{existence_theorem}`) -/

section Theorem3_1

/-- Shared reusable non-existence witness for continuous-`A` reflected SDEs with jumps in
`Metric.ball 0 1` when `γ ≡ 3 • e₁` exceeds the diameter `2` of the domain. -/
theorem no_continuous_A_large_jump_ball :
    ¬ ∃ (X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2))
        (A : ℝ≥0 → CanonicalOmega 2 1 → ℝ),
        IsContReflectedMFSDEJumpSolution
          (isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
            one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (ballDefiningFn 2 1)
          (fun _ _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
          (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun _ _ _ _ _ ↦ (3 : ℝ) • unitVecE1)
          0 (fun _ ↦ 0) X A := by
  rintro ⟨X, A, hCont⟩
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let N := canonicalPoisson 2 1
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  rcases (isContReflectedMFSDEJumpSolution_iff hF).mp hCont with ⟨hCad, hA_cont⟩
  rcases (isCadlagReflectedMFSDEJumpSolution_iff hF).mp hCad with
    ⟨_, _, _, _, _, _, _, hX_G, _, hA_prop, _, I_W, I_N, hIW_spec, hIN_spec, hSDE⟩
  have hIW_zero : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, I_W s ω = 0 := by
    refine ae_itoIntegral_eq_zero_of_zero hF fun i j ↦ ?_
    simpa [partialExpectation_const_left] using hIW_spec i j
  let v3 : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • unitVecE1
  let I₀ : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun s ω ↦
    (N ω (Set.Ioc (min 0 s) (min 1 s) ×ˢ Set.univ)).toReal • v3 -
      (((min 1 s : ℝ) - (min 0 s : ℝ)) * (diracLevyMeasure Set.univ).toReal) • v3
  have hI₀ : IsVecCompensatedPoissonIntegral ℱ N diracLevyMeasure P
      (fun r _ _ ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then v3 else 0) I₀ :=
    isVecCompensatedPoissonIntegral_const_finite hF.isPoissonRandomMeasure hF.measurable_N_Ioc
      hF.indep_restrict_Ioi (fun t _ hs hP ↦ hF.measurableSet_of_null t hs hP)
      (le_of_lt one_pos) v3
  have hIN_eq_spec : IsVecCompensatedPoissonIntegral ℱ N diracLevyMeasure P
      (fun r _ _ ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then v3 else 0) I_N := by
    simpa [partialExpectation_const_left, v3] using hIN_spec
  let q : ℕ × ℕ → ℝ≥0 := fun p ↦ (p.2 : ℝ≥0) / (2 : ℝ≥0) ^ p.1
  have hIN_dyadic : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, I_N (q p) ω = I₀ (q p) ω := by
    rw [ae_all_iff]
    intro p
    exact hIN_eq_spec.ae_eq_of hF.isPoissonRandomMeasure hF.indep_restrict_Ioi hI₀ (q p)
  have hΛ_fin : ∀ r : ℝ≥0,
      (nnvolume.prod diracLevyMeasure) (Set.Ioc 0 r ×ˢ Set.univ) < ⊤ := fun r ↦ by
    rw [Measure.prod_prod, nnvolume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top diracLevyMeasure _)
  have hN_nat_dyadic : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ,
      ∃ m : ℕ, N ω (Set.Ioc 0 (q p) ×ˢ Set.univ) = (m : ℝ≥0∞) := by
    rw [ae_all_iff]
    intro p
    exact hF.isPoissonRandomMeasure.ae_exists_eq_natCast
      (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin (q p))
  have hN1_nat : ∀ᵐ ω ∂P, (⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℝ≥0∞) =
      N ω (Set.Ioc 0 1 ×ˢ Set.univ) :=
    hF.isPoissonRandomMeasure.ae_natCast_natFloor_eq
      (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin 1)
  have hE1_pos : P {ω | ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ = 1} ≠ 0 := by
    have hlaw := hF.isPoissonRandomMeasure.hasLaw_natFloor
      (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin 1)
    have hΛ1 : ((nnvolume.prod diracLevyMeasure) (Set.Ioc (0 : ℝ≥0) 1 ×ˢ Set.univ)).toNNReal =
        1 := by
      simp [diracLevyMeasure, Measure.prod_prod, nnvolume_Ioc]
    have hpre : {ω | ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ = 1} =
        (fun ω ↦ ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊) ⁻¹' {1} := rfl
    have heq_map : P ((fun ω ↦ ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊) ⁻¹' {1}) =
        (P.map (fun ω ↦ ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊)) {1} :=
      (Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 1)).symm
    rw [hpre, heq_map, hlaw.map_eq, hΛ1]
    exact (poissonMeasure_singleton_ne_zero_iff 1 1).mpr (Or.inl one_ne_zero)
  have hall_good : ∀ᵐ ω ∂P,
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure G) ∧
      (A 0 ω = 0 ∧ MonotoneOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
        IsCadlag (fun s ↦ A s ω)) ∧
      ContinuousOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
      (∀ s : ℝ≥0, I_W s ω = 0) ∧
      (∀ p : ℕ × ℕ, I_N (q p) ω = I₀ (q p) ω) ∧
      (∀ p : ℕ × ℕ, ∃ m : ℕ, N ω (Set.Ioc 0 (q p) ×ˢ Set.univ) = (m : ℝ≥0∞)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        IntegrableOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
          (Set.Ioc (0 : ℝ) (s : ℝ)) volume ∧
        IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
          (Set.Ioc (0 : ℝ) (s : ℝ)) (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure ∧
        X s ω = 0 + (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
          (I_W s ω - I_W 0 ω) + (I_N s ω - I_N 0 ω) +
          ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
            ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure) ∧
      (⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℝ≥0∞) = N ω (Set.Ioc 0 1 ×ˢ Set.univ) := by
    have hSDE' : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        IntegrableOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
          (Set.Ioc (0 : ℝ) (s : ℝ)) volume ∧
        IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
          (Set.Ioc (0 : ℝ) (s : ℝ)) (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure ∧
        X s ω = 0 + (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
          (I_W s ω - I_W 0 ω) + (I_N s ω - I_N 0 ω) +
          ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
            ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure := by
      filter_upwards [hSDE] with ω hω s hs
      simpa [partialExpectation_const_left] using hω s hs
    exact hX_G.and (hA_prop.and (hA_cont.and (hIW_zero.and
      (hIN_dyadic.and (hN_nat_dyadic.and (hSDE'.and hN1_nat))))))
  have hnonempty : ({ω | ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ = 1} ∩
      {ω | (∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure G) ∧
        (A 0 ω = 0 ∧ MonotoneOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
          IsCadlag (fun s ↦ A s ω)) ∧
        ContinuousOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
        (∀ s : ℝ≥0, I_W s ω = 0) ∧
        (∀ p : ℕ × ℕ, I_N (q p) ω = I₀ (q p) ω) ∧
        (∀ p : ℕ × ℕ, ∃ m : ℕ, N ω (Set.Ioc 0 (q p) ×ˢ Set.univ) = (m : ℝ≥0∞)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
          IntegrableOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
            (Set.Ioc (0 : ℝ) (s : ℝ)) volume ∧
          IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
            (Set.Ioc (0 : ℝ) (s : ℝ)) (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure ∧
          X s ω = 0 + (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
            (I_W s ω - I_W 0 ω) + (I_N s ω - I_N 0 ω) +
            ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
              ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure) ∧
        (⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℝ≥0∞) =
          N ω (Set.Ioc 0 1 ×ˢ Set.univ)}).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsub : {ω | ⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ = 1} ⊆
        {ω | ¬ ((∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure G) ∧
          (A 0 ω = 0 ∧ MonotoneOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
            IsCadlag (fun s ↦ A s ω)) ∧
          ContinuousOn (fun s ↦ A s ω) (Set.Icc (0 : ℝ≥0) 1) ∧
          (∀ s : ℝ≥0, I_W s ω = 0) ∧
          (∀ p : ℕ × ℕ, I_N (q p) ω = I₀ (q p) ω) ∧
          (∀ p : ℕ × ℕ, ∃ m : ℕ, N ω (Set.Ioc 0 (q p) ×ˢ Set.univ) = (m : ℝ≥0∞)) ∧
          (∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
            IntegrableOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
              (Set.Ioc (0 : ℝ) (s : ℝ)) volume ∧
            IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
              (Set.Ioc (0 : ℝ) (s : ℝ)) (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure ∧
            X s ω = 0 + (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
              (I_W s ω - I_W 0 ω) + (I_N s ω - I_N 0 ω) +
              ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gradient φ (X r.toNNReal ω)
                ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure) ∧
          (⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℝ≥0∞) =
            N ω (Set.Ioc 0 1 ×ˢ Set.univ))} := fun ω h1 h2 ↦
      (Set.ext_iff.mp h_empty ω).mp ⟨h1, h2⟩ |>.elim
    exact hE1_pos (measure_mono_null hsub (ae_iff.mp hall_good))
  rcases hnonempty with
    ⟨ω, hN1_floor, hX_ball, ⟨hA0, hA_mono, hA_cad⟩, hA_c, hIW, hIN, hN_nat, hSDE_ω, hN1_eq⟩
  have hN1 : N ω (Set.Ioc 0 1 ×ˢ Set.univ) = 1 := by
    rw [← hN1_eq, hN1_floor]
    norm_num
  have hA_rc : ∀ s ∈ Set.Ico (0 : ℝ≥0) 1, ContinuousWithinAt (fun u ↦ A u ω) (Set.Ici s) s :=
    fun s _ ↦ continuousWithinAt_Ioi_iff_Ici.mp (hA_cad.1 s)
  rcases (isSmoothDefiningDomain_iff.mp
    (isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos)).2.2.2.2.2.2.1 with ⟨M₁_raw, hM₁_ub⟩
  let M₁ : ℝ := max 1 M₁_raw
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₁_bound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖gradient φ x‖ ≤ M₁ := fun x ↦ by
    rw [norm_gradient_eq_norm_fderiv]
    exact (hM₁_ub (Set.mem_range_self x)).trans (le_max_right _ _)
  have hA_uc : UniformContinuousOn (fun u : ℝ≥0 ↦ A u ω) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hA_c
  rw [Metric.uniformContinuousOn_iff] at hA_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hA_uc (1 / (4 * M₁)) (by positivity)
  obtain ⟨n, hn_pow⟩ := exists_pow_lt_of_lt_one (lt_min hδ_pos (by norm_num : (0 : ℝ) < 1 / 6))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_lt_δ : (1 / 2 : ℝ) ^ n < δ := hn_pow.trans_le (min_le_left _ _)
  have hpow_lt_6 : (1 / 2 : ℝ) ^ n < 1 / 6 := hn_pow.trans_le (min_le_right _ _)
  classical
  have h2n_mem : ∃ k : ℕ, k ≤ 2 ^ n ∧ N ω (Set.Ioc 0 (q (n, k)) ×ˢ Set.univ) = 1 := by
    refine ⟨2 ^ n, le_rfl, ?_⟩
    have hqn : q (n, 2 ^ n) = 1 := by simp [q]
    rwa [hqn]
  let k₀ : ℕ := Nat.find h2n_mem
  have hk₀_spec : k₀ ≤ 2 ^ n ∧ N ω (Set.Ioc 0 (q (n, k₀)) ×ˢ Set.univ) = 1 := Nat.find_spec h2n_mem
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have hk0_eq : k₀ = 0 := Nat.eq_zero_of_not_pos hk0
    have hN0 : N ω (Set.Ioc 0 (q (n, 0)) ×ˢ Set.univ) = 0 := by simp [q]
    have h10 := hk₀_spec.2
    rw [hk0_eq, hN0] at h10
    exact zero_ne_one h10
  let k : ℕ := k₀ - 1
  have hk_lt : k < k₀ := Nat.sub_lt hk₀_pos one_pos
  have hk_add : k + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
  let a : ℝ≥0 := q (n, k)
  let b : ℝ≥0 := q (n, k + 1)
  have hab : a ≤ b := by
    dsimp [a, b, q]
    gcongr
    exact Nat.le_succ k
  have hb_le1 : b ≤ 1 := by
    dsimp [b, q]
    rw [hk_add, div_le_iff₀ (by positivity)]
    simpa [one_mul] using (Nat.cast_le (α := ℝ≥0)).mpr hk₀_spec.1
  have ha_mem : a ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, hab.trans hb_le1⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, hb_le1⟩
  have hNb : N ω (Set.Ioc 0 b ×ˢ Set.univ) = 1 := by
    dsimp only [b]
    rw [hk_add]
    exact hk₀_spec.2
  have hNa : N ω (Set.Ioc 0 a ×ˢ Set.univ) = 0 := by
    rcases hN_nat (n, k) with ⟨m, hm⟩
    have hm_le1 : (m : ℝ≥0∞) ≤ 1 := by
      rw [← hm, ← hNb]
      exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hab) Subset.rfl)
    have hm_ne1 : N ω (Set.Ioc 0 a ×ˢ Set.univ) ≠ 1 := fun heq ↦
      Nat.find_min h2n_mem hk_lt ⟨(hk_lt.le.trans hk₀_spec.1), heq⟩
    have hm_nat_le1 : m ≤ 1 := by exact_mod_cast hm_le1
    have hm_zero : m = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_nat_le1 with rfl | rfl
      · rfl
      · exact absurd (by simpa using hm) hm_ne1
    rw [hm, hm_zero, Nat.cast_zero]
  have hba_real : (b : ℝ) - (a : ℝ) = (1 / 2 : ℝ) ^ n := by
    dsimp [a, b, q]
    push_cast
    rw [one_div, inv_pow]
    ring
  have hIN_diff : I_N b ω - I_N a ω = (1 - (1 / 2 : ℝ) ^ n) • v3 := by
    rw [hIN (n, k + 1), hIN (n, k)]
    change ((N ω (Set.Ioc (min 0 b) (min 1 b) ×ˢ Set.univ)).toReal • v3 -
        (((min (1 : ℝ) (b : ℝ)) - (min (0 : ℝ) (b : ℝ))) *
          (diracLevyMeasure Set.univ).toReal) • v3) -
      ((N ω (Set.Ioc (min 0 a) (min 1 a) ×ˢ Set.univ)).toReal • v3 -
        (((min (1 : ℝ) (a : ℝ)) - (min (0 : ℝ) (a : ℝ))) *
          (diracLevyMeasure Set.univ).toReal) • v3) = _
    have h0b : (0 : ℝ≥0) ≤ b := zero_le
    have h0a : (0 : ℝ≥0) ≤ a := zero_le
    have hb1_r : (b : ℝ) ≤ 1 := hb_le1
    have ha1_r : (a : ℝ) ≤ 1 := hab.trans hb_le1
    rw [min_eq_left h0b, min_eq_left h0a,
      min_eq_right hb_le1, min_eq_right (hab.trans hb_le1),
      min_eq_left (NNReal.coe_nonneg b), min_eq_left (NNReal.coe_nonneg a),
      min_eq_right hb1_r, min_eq_right ha1_r,
      hNb, hNa, ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero, sub_zero,
      zero_smul, zero_sub, diracLevyMeasure_univ_toReal, mul_one, mul_one]
    rw [show (b : ℝ) = (a : ℝ) + (1 / 2 : ℝ) ^ n by linarith]
    module
  have hSDE_a := hSDE_ω a ha_mem
  have hSDE_b := hSDE_ω b hb_mem
  have hX_eq : X b ω - X a ω = (I_N b ω - I_N a ω) +
      ∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω)
        ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure := by
    let μA := (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure
    have hint_a : IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
        (Set.Ioc (0 : ℝ) (a : ℝ)) μA :=
      hSDE_b.2.1.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab))
    have hint_ab : IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal ω))
        (Set.Ioc (a : ℝ) (b : ℝ)) μA :=
      hSDE_b.2.1.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_le_coe.mpr (bot_le : 0 ≤ a)))
    have hunion : Set.Ioc (0 : ℝ) (b : ℝ) = Set.Ioc 0 (a : ℝ) ∪ Set.Ioc (a : ℝ) (b : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hab)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (a : ℝ)) (Set.Ioc (a : ℝ) (b : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ absurd (hx1.2.trans_lt hx2.1) (lt_irrefl x)
    have hsplit : ∫ r in Set.Ioc (0 : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω) ∂μA =
        (∫ r in Set.Ioc (0 : ℝ) (a : ℝ), gradient φ (X r.toNNReal ω) ∂μA) +
          ∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω) ∂μA := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_a hint_ab]
    rw [hSDE_b.2.2, hSDE_a.2.2, hIW a, hIW b, hIW 0, hsplit]
    simp only [integral_zero, add_zero, sub_self, zero_add]
    abel
  have hA_diff_lt : |A b ω - A a ω| < 1 / (4 * M₁) := by
    have hdist_ab : dist b a < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)),
        hba_real]
      exact hpow_lt_δ
    simpa [Real.dist_eq] using hδ b hb_mem a ha_mem hdist_ab
  have hStieltjes_bound :
      ‖∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω)
          ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure‖ ≤ 1 / 4 := by
    have h1 := stieltjes_norm_integral_le (X := fun u ↦ X u ω) hM₁_bound (le_of_lt one_pos)
      hA0 hA_mono hA_rc bot_le hab hb_le1 hSDE_b.2.1
    have h2 : M₁ * (A b ω - A a ω) ≤ M₁ * (1 / (4 * M₁)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hA_diff_lt.le) hM₁_pos.le
    have h3 : M₁ * (1 / (4 * M₁)) = 1 / 4 := by field_simp [hM₁_pos.ne']
    exact h1.trans (h2.trans_eq h3)
  have hIN_norm : 5 / 2 < ‖I_N b ω - I_N a ω‖ := by
    rw [hIN_diff, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3),
      Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))),
      norm_unitVecE1]
    linarith [hpow_lt_6]
  have hX_norm_gt : 2 < ‖X b ω - X a ω‖ := by
    rw [hX_eq]
    have hrev := norm_sub_norm_le (I_N b ω - I_N a ω)
      (-(∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal ω)
        ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure))
    rw [sub_neg_eq_add, norm_neg] at hrev
    linarith
  have hXa_norm : ‖X a ω‖ ≤ 1 := by
    have ha_cl := hX_ball a ha_mem
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at ha_cl
    exact ha_cl
  have hXb_norm : ‖X b ω‖ ≤ 1 := by
    have hb_cl := hX_ball b hb_mem
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hb_cl
    exact hb_cl
  have hX_norm_le : ‖X b ω - X a ω‖ ≤ 2 :=
    (norm_sub_le (X b ω) (X a ω)).trans (by linarith)
  linarith

/-- **Refutation of Theorem 3.1 (`\label{existence_theorem}`) under continuous `A`**:
even under all standing hypotheses of Section 2 (filtered space, Brownian motion, independent
Poisson random measure, $C_b^2$ domain with `\eqref{boundary_conditions}`, and $(\mathcal{H}.1)$–
$(\mathcal{H}.4)$) and convex domain `Metric.ball 0 1`, no continuous-`A` solution exists when the
constant jump vector has magnitude `3 > diam(closure (ball 0 1)) = 2`. -/
theorem not_theorem3_1_continuous_A :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        (_ : StronglyMeasurable[ℱ t] ζ) (_ : MemLp ζ 2 P) (_ : ∀ᵐ ω ∂P, ζ ω ∈ closure G),
        ∃ X A, IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A) := by
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  have hG : IsSmoothDefiningDomain G φ := isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  let v3 : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • unitVecE1
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ _ _ ↦ 0
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ _ _ ↦ v3
  have hH1 : SatisfiesCoeffH1 1 μ σ γ :=
    measurable_const_H1 1 0 0 (fun _ ↦ v3) measurable_const
  have hH2 : SatisfiesCoeffH2 1 3 μ σ := satisfiesCoeffH2_iff.mpr
    ⟨by norm_num, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      simp only [sub_self, norm_zero, add_zero]
      positivity⟩
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0) γ :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp [γ]⟩
  have hH4 : SatisfiesCoeffH4 1 3 μ σ γ :=
    satisfiesCoeffH4_iff.mpr ⟨by norm_num, fun _ _ _ x x' e ↦ by
      refine ⟨by simp only [μ, σ, norm_zero, add_zero]; positivity, ?_⟩
      dsimp only [γ, v3]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVecE1, mul_one]
      have h0 : 0 ≤ ‖x‖ + ‖x'‖ + ‖e.1‖ := by positivity
      linarith⟩
  have hsol := hall hF hG hc₀ hH1 hH2 hH3 hH4 (bot_le : (0 : ℝ≥0) ≤ 1)
    stronglyMeasurable_const MemLp.zero'
    (ae_of_all _ fun _ ↦ ball2_zero_mem_closure 1 one_pos)
  exact no_continuous_A_large_jump_ball hsol

private def heavyMark (n : ℕ) : NonZeroEuclidean 1 :=
  ⟨EuclideanSpace.single 0 ((n : ℝ) + 1), by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    simp at h0
    linarith⟩

private def heavyLevyMeasure : Measure (NonZeroEuclidean 1) :=
  Measure.sum fun n : ℕ ↦ ((1 : ℝ≥0∞) / ((n + 1 : ℝ≥0∞) ^ 2)) • Measure.dirac (heavyMark n)

private lemma heavyLevyMeasure_isFinite : IsFiniteMeasure heavyLevyMeasure := by
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩
  dsimp [heavyLevyMeasure]
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hs : Summable (fun n : ℕ ↦ ((((n : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ)) := by
    have h := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
    rw [← summable_nat_add_iff 1] at h
    simpa [add_comm] using h
  have heq : (fun n : ℕ ↦ (((1 : ℝ≥0∞) / ((n + 1 : ℝ≥0∞) ^ 2)) •
      Measure.dirac (heavyMark n)) Set.univ) =
      fun n : ℕ ↦ (((((n : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    ext n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, one_div]
    symm
    rw [ENNReal.coe_inv (by positivity)]
    push_cast
    rfl
  rw [heq]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hs

private lemma heavyLevyMeasure_isLevyIntensity : IsLevyIntensity heavyLevyMeasure := by
  have := heavyLevyMeasure_isFinite
  refine isLevyIntensity_iff.mpr ⟨inferInstance, ?_⟩
  refine Integrable.of_bound
    ((continuous_const.min ((continuous_subtype_val.norm).pow 2)).measurable.aestronglyMeasurable)
    1 (ae_of_all heavyLevyMeasure fun e ↦ ?_)
  rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact min_le_left _ _

/-- **Refutation of Theorem 3.1 (`\label{existence_theorem}`) even allowing càdlàg `A`**:
$(\mathcal{H}.4)$ permits linear growth `‖γ‖ ≤ C(1 + ‖x‖ + ‖x'‖ + ‖e‖)` while Lévy intensities
only satisfy $\int_E (1 \wedge |e|^2)\lambda(de) < \infty$, so $\gamma$ need not be
$L^2(\lambda)$-integrable, making the compensated Poisson stochastic integral undefined. -/
theorem not_theorem3_1_cadlag_A :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        (_ : StronglyMeasurable[ℱ t] ζ) (_ : MemLp ζ 2 P) (_ : ∀ᵐ ω ∂P, ζ ω ∈ closure G),
        ∃ X A, IsCadlagReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A) := by
  intro hall
  have := heavyLevyMeasure_isFinite
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos heavyLevyMeasure heavyLevyMeasure_isLevyIntensity
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  have hG : IsSmoothDefiningDomain G φ := isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ _ _ ↦ 0
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ _ e ↦ (e.1.ofLp 0) • unitVecE1
  have hγ_meas : Measurable (fun e : NonZeroEuclidean 1 ↦ (e.1.ofLp 0) • unitVecE1) :=
    (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val).smul
      continuous_const).measurable
  have hH1 : SatisfiesCoeffH1 1 μ σ γ :=
    measurable_const_H1 1 0 0 _ hγ_meas
  have hH2 : SatisfiesCoeffH2 1 1 μ σ := satisfiesCoeffH2_iff.mpr
    ⟨one_pos, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      simp only [sub_self, norm_zero, add_zero]
      positivity⟩
  have hH3 : SatisfiesCoeffH3 1 heavyLevyMeasure (fun _ ↦ 0) γ :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp [γ]⟩
  have hH4 : SatisfiesCoeffH4 1 1 μ σ γ :=
    satisfiesCoeffH4_iff.mpr ⟨one_pos, fun _ _ _ x x' e ↦ by
      refine ⟨by simp only [μ, σ, norm_zero, add_zero]; positivity, ?_⟩
      dsimp only [γ]
      rw [norm_smul, Real.norm_eq_abs, norm_unitVecE1, mul_one, one_mul]
      have hcoord : |e.1.ofLp 0| ≤ ‖e.1‖ := PiLp.norm_apply_le e.1 0
      linarith [norm_nonneg x, norm_nonneg x']⟩
  obtain ⟨X, A, hsol⟩ := hall hF hG hc₀ hH1 hH2 hH3 hH4 (bot_le : (0 : ℝ≥0) ≤ 1)
    stronglyMeasurable_const MemLp.zero'
    (ae_of_all _ fun _ ↦ ball2_zero_mem_closure 1 one_pos)
  rcases (isCadlagReflectedMFSDEJumpSolution_iff hF).mp hsol with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, I_N, _, hIN, _⟩
  let H : ℝ≥0 → NonZeroEuclidean 1 → CanonicalOmega 2 1 → ℝ :=
    fun r e _ ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then e.1.ofLp 0 else 0
  have hIN0 := isVecCompensatedPoissonIntegral_iff.mp hIN 0
  have hIN0' : IsCompensatedPoissonIntegral (canonicalFiltration 2 1 heavyLevyMeasure)
      (canonicalPoisson 2 1) heavyLevyMeasure (canonicalMeasure 2 1 heavyLevyMeasure) H
      (fun t ω ↦ (I_N t ω).ofLp 0) := by
    refine (congr_arg (fun f ↦
      IsCompensatedPoissonIntegral (canonicalFiltration 2 1 heavyLevyMeasure)
        (canonicalPoisson 2 1) heavyLevyMeasure (canonicalMeasure 2 1 heavyLevyMeasure) f
        (fun t ω ↦ (I_N t ω).ofLp 0)) ?_).mp hIN0
    ext r e ω
    dsimp only [γ]
    rw [partialExpectation_const_left]
    by_cases hr : (0 : ℝ≥0) < r ∧ r ≤ 1 <;> simp [H, hr, bot_eq_zero', unitVecE1]
  rcases (isCompensatedPoissonIntegral_iff.mp hIN0').2.2.2.2.1 1 with ⟨terms, hvalid, htend⟩
  let μ₁ := ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) 1)).prod heavyLevyMeasure).prod
    (canonicalMeasure 2 1 heavyLevyMeasure)
  obtain ⟨m, hm⟩ := ENNReal.tendsto_atTop_zero.mp htend 1 one_pos
  have hmem_eval : MemLp (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
      simplePoissonEval (terms m) p.1.1 p.1.2 p.2) 2 μ₁ :=
    memLp_simplePoissonEval 1 (terms m) (hvalid m)
  have hmeas_H : Measurable (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
      H p.1.1 p.1.2 p.2) := by
    have h2 : Measurable (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
        p.1.2.1.ofLp 0) :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val).measurable.comp
        (measurable_snd.comp measurable_fst)
    have heq : (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦ H p.1.1 p.1.2 p.2) =
        fun p ↦ (Set.Ioc (0 : ℝ≥0) 1).indicator (fun _ ↦ p.1.2.1.ofLp 0) p.1.1 := by
      ext ⟨⟨r, e⟩, ω⟩
      by_cases hr : (0 : ℝ≥0) < r ∧ r ≤ 1 <;> simp [H, hr, Set.mem_Ioc]
    rw [heq]
    exact h2.indicator (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
  have hnorm_H_lt : eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
      H p.1.1 p.1.2 p.2) 2 μ₁ < ⊤ := by
    have hsplit : (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦ H p.1.1 p.1.2 p.2) =
        (fun p ↦ simplePoissonEval (terms m) p.1.1 p.1.2 p.2) -
        (fun p ↦ simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2) := by
      ext p; dsimp only [Pi.sub_apply]; ring
    have htri := eLpNorm_sub_le (μ := μ₁) (p := 2)
      (f := fun p ↦ simplePoissonEval (terms m) p.1.1 p.1.2 p.2)
      (g := fun p ↦ simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2)
      one_le_two
    rw [← hsplit] at htri
    exact htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hmem_eval.eLpNorm_lt_top,
      (hm m le_rfl).trans_lt ENNReal.one_lt_top⟩)
  have hmem_H : MemLp (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
      H p.1.1 p.1.2 p.2) 2 μ₁ :=
    hnorm_H_lt
  have hint_sq : Integrable (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
      H p.1.1 p.1.2 p.2 ^ 2) μ₁ :=
    (memLp_two_iff_integrable_sq hmeas_H.aestronglyMeasurable).mp hmem_H
  have hlin_lt : ∫⁻ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1,
      ENNReal.ofReal (H p.1.1 p.1.2 p.2 ^ 2) ∂μ₁ < ⊤ := by
    have hfin := hint_sq.hasFiniteIntegral
    have heq : (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
          ‖H p.1.1 p.1.2 p.2 ^ 2‖ₑ) =
        fun p ↦ ENNReal.ofReal (H p.1.1 p.1.2 p.2 ^ 2) := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rwa [← heq]
  have hlin_eq_top : ∫⁻ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1,
      ENNReal.ofReal (H p.1.1 p.1.2 p.2 ^ 2) ∂μ₁ = ⊤ := by
    let P := canonicalMeasure 2 1 heavyLevyMeasure
    have hlin1 : ∫⁻ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1,
        ENNReal.ofReal (H p.1.1 p.1.2 p.2 ^ 2) ∂μ₁ =
        ∫⁻ q : ℝ≥0 × NonZeroEuclidean 1, ENNReal.ofReal (H q.1 q.2 (0, default) ^ 2)
          ∂((nnvolume.restrict (Set.Ioc 0 1)).prod heavyLevyMeasure) := by
      dsimp only [μ₁]
      rw [lintegral_prod
        (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
          ENNReal.ofReal (H p.1.1 p.1.2 p.2 ^ 2))
        (by exact (ENNReal.measurable_ofReal.comp (hmeas_H.pow_const 2)).aemeasurable)]
      refine lintegral_congr_ae (ae_of_all _ fun q ↦ ?_)
      simp [H]
    have hlin2 : ∫⁻ q : ℝ≥0 × NonZeroEuclidean 1, ENNReal.ofReal (H q.1 q.2 (0, default) ^ 2)
        ∂((nnvolume.restrict (Set.Ioc 0 1)).prod heavyLevyMeasure) =
        ∫⁻ e : NonZeroEuclidean 1, ENNReal.ofReal (e.1.ofLp 0 ^ 2) ∂heavyLevyMeasure := by
      have hm_const : Measurable
          (fun _ : ℝ≥0 × NonZeroEuclidean 1 ↦ ((0, default) : CanonicalOmega 2 1)) :=
        measurable_const
      have hm_q : Measurable (fun q : ℝ≥0 × NonZeroEuclidean 1 ↦
          ENNReal.ofReal (H q.1 q.2 (0, default) ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((hmeas_H.comp (measurable_id.prodMk hm_const)).pow_const 2))
      rw [lintegral_prod_symm _ hm_q.aemeasurable]
      refine lintegral_congr_ae (ae_of_all _ fun e ↦ ?_)
      change ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (H r e (0, default) ^ 2) ∂nnvolume =
        ENNReal.ofReal (e.1.ofLp 0 ^ 2)
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ by
        simp [H, hr.1, hr.2] : Set.EqOn (fun r ↦ ENNReal.ofReal (H r e (0, default) ^ 2))
          (fun _ ↦ ENNReal.ofReal (e.1.ofLp 0 ^ 2)) (Set.Ioc 0 1))]
      rw [setLIntegral_const, nnvolume_Ioc, tsub_zero, ENNReal.coe_one, mul_one]
    have hlin3 : ∫⁻ e : NonZeroEuclidean 1, ENNReal.ofReal (e.1.ofLp 0 ^ 2) ∂heavyLevyMeasure =
        ⊤ := by
      have hm_e : Measurable (fun e : NonZeroEuclidean 1 ↦ ENNReal.ofReal (e.1.ofLp 0 ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val).pow 2).measurable)
      dsimp only [heavyLevyMeasure]
      rw [lintegral_sum_measure]
      have hterm : ∀ n : ℕ, ∫⁻ e : NonZeroEuclidean 1, ENNReal.ofReal (e.1.ofLp 0 ^ 2)
          ∂(((1 : ℝ≥0∞) / ((n + 1 : ℝ≥0∞) ^ 2)) • Measure.dirac (heavyMark n)) = 1 := fun n ↦ by
        rw [lintegral_smul_measure, lintegral_dirac' _ hm_e]
        have hval : (heavyMark n).1.ofLp 0 = (n : ℝ) + 1 := by simp [heavyMark]
        rw [hval]
        have heq_enn : ENNReal.ofReal (((n : ℝ) + 1) ^ 2) = ((n + 1 : ℝ≥0∞) ^ 2) := by
          rw [ENNReal.ofReal_pow (by positivity)]
          congr 1
          norm_cast
        rw [heq_enn]
        have hne0 : ((n + 1 : ℝ≥0∞) ^ 2) ≠ 0 := by positivity
        have hneTop : ((n + 1 : ℝ≥0∞) ^ 2) ≠ ⊤ :=
          ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
        rw [one_div, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hneTop]
      simp_rw [hterm]
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (r : ℝ)
      have h1 : (r : ℝ≥0∞) ≤ M := by exact_mod_cast hM.le
      have h2 : (M : ℝ≥0∞) = ∑ _i ∈ Finset.range M, (1 : ℝ≥0∞) := by simp
      exact h1.trans (h2 ▸ sum_le_tsum (Finset.range M))
    rw [hlin1, hlin2, hlin3]
  exact absurd hlin_eq_top hlin_lt.ne

end Theorem3_1

/-! ### 3. Joint Non-Vacuity for Theorem 3.1 Counterexample Hypotheses -/

section NonVacuity

/-- Joint non-vacuity witness showing that all standing hypotheses of Theorem 3.1
(`IsReflectedMFSDEFrame`, `IsSmoothDefiningDomain`, `SatisfiesBoundaryCond`,
`SatisfiesConvexBoundaryCond`, and `SatisfiesCoeffH1`–`H4`) are simultaneously satisfied by the
nontrivial counterexample setup above. -/
theorem exists_nonempty_theorem3_1_witnesses :
    ∃ (c₀ : ℝ),
      IsReflectedMFSDEFrame 2 1 1 (canonicalInitSigma 2 1 diracLevyMeasure)
        (canonicalFiltration 2 1 diracLevyMeasure) (canonicalMeasure 2 1 diracLevyMeasure)
        (canonicalBrownian 2 1) (canonicalPoisson 2 1) diracLevyMeasure ∧
      IsSmoothDefiningDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (ballDefiningFn 2 1) ∧
      SatisfiesBoundaryCond (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (ballDefiningFn 2 1) c₀ ∧
      SatisfiesConvexBoundaryCond (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (ballDefiningFn 2 1) ∧
      SatisfiesCoeffH1 1
        (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ _ _ _ (_ : NonZeroEuclidean 1) ↦ (3 : ℝ) • unitVecE1) ∧
      SatisfiesCoeffH2 1 3
        (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0)
        (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) _ _ _ (_ : NonZeroEuclidean 1) ↦
          (3 : ℝ) • unitVecE1) ∧
      SatisfiesCoeffH4 1 3
        (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ _ _ _ (_ : NonZeroEuclidean 1) ↦ (3 : ℝ) • unitVecE1) := by
  have hG : IsSmoothDefiningDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (ballDefiningFn 2 1) := isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  refine ⟨c₀,
    isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide) one_pos
      diracLevyMeasure diracLevyMeasure_isLevyIntensity,
    hG, hc₀, satisfiesConvexBoundaryCond_ball (d := 2) (by decide) one_pos,
    measurable_const_H1 1 0 0 _ measurable_const,
    satisfiesCoeffH2_iff.mpr ⟨by norm_num, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      simp only [sub_self, norm_zero, add_zero]
      positivity⟩,
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp⟩,
    satisfiesCoeffH4_iff.mpr ⟨by norm_num, fun _ _ _ x x' e ↦ ⟨by
      simp only [norm_zero, add_zero]
      positivity, by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVecE1, mul_one]
      have h0 : 0 ≤ ‖x‖ + ‖x'‖ + ‖e.1‖ := by positivity
      linarith⟩⟩⟩

end NonVacuity

end Papers.arxiv_2606_18433
