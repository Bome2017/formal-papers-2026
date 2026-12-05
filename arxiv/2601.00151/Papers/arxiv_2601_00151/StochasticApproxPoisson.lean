module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2601_00151.StochasticApproxMatrix

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Non-Markov Poisson Potential Decomposition (`poisson_decomp_core`)

Formalizes the shared non-Markov Poisson equation decomposition of the stopped stochastic
approximation inner-product noise into a square-integrable martingale difference plus
telescoping, iterate-increment, and step-size-difference remainders from Appendices A and B of
`arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Appendices A
  and B.

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

section NonMarkovPoissonDecomp

/-- Core non-Markov Poisson decomposition and uniform $L^2$ bounds powering both Lemma 2 and
Lemma 3 without duplication. -/
theorem poisson_decomp_core
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {π : Measure α} [IsProbabilityMeasure π]
    {A_fn : α → Matrix (Fin d) (Fin d) ℝ} {b_fn : α → EuclideanSpace ℝ (Fin d)}
    {αSeq : ℕ → ℝ} {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → α}
    (hErg : IsPoissonErgodic P ℱ π A_fn b_fn Z)
    (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀)
    (hα_nn : ∀ t : ℕ, 0 ≤ αSeq t) (hα_anti : Antitone αSeq)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    let θ := linearSAIter A_fn b_fn αSeq θ₀ Z
    let M := saNoiseTerm π A_fn b_fn θ Z
    let ϕ := poissonPot P ℱ π A_fn b_fn Z θStar
    let md := fun C t ω ↦ stopInd θ θStar C t ω * (2 * αSeq t) *
      (⟪θ t ω - θStar, M t ω⟫ + ϕ (t + 1) (θ t ω) ω - ϕ t (θ t ω) ω)
    ∃ M_sq : ℝ, 0 ≤ M_sq ∧
      ∀ (C : ℝ), 0 ≤ C →
        IsMartingaleDifference (md C) ℱ P ∧
        (∀ t : ℕ, MemLp (md C t) 2 P) ∧
        (∀ t : ℕ, ∫ ω, (md C t ω) ^ 2 ∂P ≤ M_sq * (1 + C ^ 2) * αSeq t ^ 2) ∧
        (∀ t : ℕ, Measurable (fun ω ↦ stopInd θ θStar C t ω * ϕ t (θ t ω) ω)) ∧
        (∀ t : ℕ, Measurable (fun ω ↦ stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω)) ∧
        (∀ t : ℕ, Measurable (fun ω ↦
          stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω))) ∧
        (∀ t : ℕ, Integrable (fun ω ↦ (stopInd θ θStar C t ω * ϕ t (θ t ω) ω) ^ 2) P) ∧
        (∀ t : ℕ, Integrable (fun ω ↦
          (stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω) ^ 2) P) ∧
        (∀ t : ℕ, Integrable (fun ω ↦
          (stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)) ^ 2) P) ∧
        (∀ t : ℕ, ∫ ω, (stopInd θ θStar C t ω * ϕ t (θ t ω) ω) ^ 2 ∂P ≤ M_sq * (1 + C ^ 2)) ∧
        (∀ t : ℕ, ∫ ω, (stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω) ^ 2 ∂P ≤
          M_sq * (1 + C ^ 2)) ∧
        (∀ t : ℕ, ∫ ω, (stopInd θ θStar C t ω *
          (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)) ^ 2 ∂P ≤
          M_sq * (1 + C ^ 2) * αSeq t ^ 2) := by
  intro θ M ϕ md
  obtain ⟨K₀, hK0, hAK, hbK⟩ := hErg.uniform_bdd
  obtain ⟨BA, hBA0, hBA⟩ := hErg.bdd_l2_A
  obtain ⟨Bb, hBb0, hBb⟩ := hErg.bdd_l2_b
  have hZ_mΩ : ∀ m : ℕ, Measurable (Z m) := fun m ↦ (hZ_meas m).mono (ℱ.le (m + 1)) le_rfl
  have hθ_sm : ∀ t : ℕ, StronglyMeasurable[ℱ t] (θ t) :=
    stronglyMeasurable_linearSAIter hErg.measurable_A hErg.measurable_b hZ_meas hθ₀_meas
  have hA_mean := spectralNorm_statMeanMatrix_le (π := π) hErg.measurable_A hK0 hAK
  have hb_mean := norm_statMeanVec_le (π := π) hErg.measurable_b hbK
  have huA_int : ∀ (i j : Fin d) (m : ℕ), Integrable (uMatCoord π A_fn Z i j m) P := by
    intro i j m
    rw [funext (uMatCoord_apply π A_fn Z i j m)]
    exact (integrable_const _).sub
      (Integrable.of_bound ((hErg.measurable_A i j).comp (hZ_mΩ m)).aestronglyMeasurable K₀
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using (abs_apply_le_spectralNorm _ i j).trans (hAK _)))
  have hub_int : ∀ (i : Fin d) (m : ℕ), Integrable (uVecCoord π b_fn Z i m) P := by
    intro i m
    rw [funext (uVecCoord_apply π b_fn Z i m)]
    exact (Integrable.of_bound ((hErg.measurable_b i).comp (hZ_mΩ m)).aestronglyMeasurable K₀
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (b_fn (Z m ω)) i).trans (hbK _))).sub
      (integrable_const _)
  have huA_Y : ∀ (i j : Fin d) (t : ℕ), ∀ᵐ ω ∂P,
      scalarAbsTail P ℱ (uMatCoord π A_fn Z i j) t ω ≤ ennrealGordinMatrixSum P ℱ π A_fn Z t ω := by
    intro i j t
    have hterm : ∀ m : ℕ, ∀ᵐ ω ∂P, |P[uMatCoord π A_fn Z i j (t + m) | ℱ t] ω| ≤
        spectralNorm (condExpMatrix P (ℱ t) (fun ω' ↦ A_fn (Z (t + m) ω')) ω -
          statMeanMatrix π A_fn) := fun m ↦ by
      have hfZ_int : Integrable (fun ω' ↦ A_fn (Z (t + m) ω') i j) P :=
        Integrable.of_bound ((hErg.measurable_A i j).comp (hZ_mΩ (t + m))).aestronglyMeasurable K₀
          (ae_of_all _ fun ω' ↦ by
            simpa [Real.norm_eq_abs] using (abs_apply_le_spectralNorm _ i j).trans (hAK _))
      have heq_fn : uMatCoord π A_fn Z i j (t + m) =
          (fun _ ↦ statMeanMatrix π A_fn i j) - (fun ω' ↦ A_fn (Z (t + m) ω') i j) := by
        ext ω'; simp [uMatCoord_apply]
      filter_upwards [condExp_sub (integrable_const (statMeanMatrix π A_fn i j)) hfZ_int (ℱ t)]
        with ω hsub
      rw [heq_fn, hsub, Pi.sub_apply, condExp_const (ℱ.le t), abs_sub_comm]
      simpa [condExpMatrix_apply] using abs_apply_le_spectralNorm
        (condExpMatrix P (ℱ t) (fun ω' ↦ A_fn (Z (t + m) ω')) ω - statMeanMatrix π A_fn) i j
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    rw [scalarAbsTail_def, ennrealGordinMatrixSum_def]
    exact tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hω m)
  have hub_Y : ∀ (i : Fin d) (t : ℕ), ∀ᵐ ω ∂P,
      scalarAbsTail P ℱ (uVecCoord π b_fn Z i) t ω ≤ ennrealGordinVecSum P ℱ π b_fn Z t ω := by
    intro i t
    let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hb_int_π : Integrable b_fn π := Integrable.of_bound
      (stronglyMeasurable_euclidean_of_coord hErg.measurable_b).aestronglyMeasurable K₀
      (ae_of_all _ hbK)
    have hterm : ∀ m : ℕ, ∀ᵐ ω ∂P, |P[uVecCoord π b_fn Z i (t + m) | ℱ t] ω| ≤
        ‖P[fun ω' ↦ b_fn (Z (t + m) ω') | ℱ t] ω - statMeanVec π b_fn‖ := fun m ↦ by
      have hbZ_int : Integrable (fun ω' ↦ b_fn (Z (t + m) ω')) P := Integrable.of_bound
        (stronglyMeasurable_euclidean_of_coord fun j ↦
          (hErg.measurable_b j).comp (hZ_mΩ (t + m))).aestronglyMeasurable K₀
        (ae_of_all _ fun ω' ↦ hbK (Z (t + m) ω'))
      have hbZ_i_int : Integrable (fun ω' ↦ (b_fn (Z (t + m) ω')).ofLp i) P :=
        (proj.integrable_comp hbZ_int)
      have heq_fn : uVecCoord π b_fn Z i (t + m) =
          (fun ω' ↦ (b_fn (Z (t + m) ω')).ofLp i) - (fun _ ↦ (statMeanVec π b_fn).ofLp i) := by
        ext ω'; simp [uVecCoord_apply]
      filter_upwards [condExp_sub hbZ_i_int (integrable_const ((statMeanVec π b_fn).ofLp i)) (ℱ t),
        proj.comp_condExp_comm hbZ_int (m := ℱ t)] with ω hsub hcomm
      rw [heq_fn, hsub, Pi.sub_apply, condExp_const (ℱ.le t)]
      rw [Function.comp_apply] at hcomm
      have heq_i : P[fun ω' ↦ (b_fn (Z (t + m) ω')).ofLp i | ℱ t] ω -
          (statMeanVec π b_fn).ofLp i =
          (P[fun ω' ↦ b_fn (Z (t + m) ω') | ℱ t] ω - statMeanVec π b_fn).ofLp i := by
        change P[⇑proj ∘ fun ω' ↦ b_fn (Z (t + m) ω') | ℱ t] ω - (statMeanVec π b_fn).ofLp i = _
        rw [← hcomm]; rfl
      rw [heq_i]
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (P[fun ω' ↦ b_fn (Z (t + m) ω') | ℱ t] ω - statMeanVec π b_fn) i
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    rw [scalarAbsTail_def, ennrealGordinVecSum_def]
    exact tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hω m)
  have hYA_meas : ∀ s : ℕ, Measurable (ennrealGordinMatrixSum P ℱ π A_fn Z s) :=
    fun s ↦ (measurable_ennrealGordinMatrixSum P ℱ π A_fn Z s).mono (ℱ.le s) le_rfl
  have hYb_meas : ∀ s : ℕ, Measurable (ennrealGordinVecSum P ℱ π b_fn Z s) :=
    fun s ↦ (measurable_ennrealGordinVecSum P ℱ π b_fn Z s).mono (ℱ.le s) le_rfl
  have hpA := fun (i j : Fin d) (s : ℕ) ↦
    scalarPoisson_props (huA_int i j) hYA_meas hBA0 hBA (huA_Y i j) s
  have hpb := fun (i : Fin d) (s : ℕ) ↦
    scalarPoisson_props (hub_int i) hYb_meas hBb0 hBb (hub_Y i) s
  let G : ℕ → Ω → ℝ := fun s ω ↦
    1 + gordinMatrixSum P ℱ π A_fn Z s ω + gordinVecSum P ℱ π b_fn Z s ω
  have hG_nn : ∀ s ω, 0 ≤ G s ω := fun s ω ↦ by
    dsimp [G]; rw [gordinMatrixSum_apply, gordinVecSum_apply]; positivity
  have hG_L2 : ∀ s : ℕ, MemLp (G s) 2 P ∧
      ∫ ω, (G s ω) ^ 2 ∂P ≤ 3 * (1 + BA ^ 2 + Bb ^ 2) := fun s ↦ by
    have hgA_L2 : MemLp (gordinMatrixSum P ℱ π A_fn Z s) 2 P ∧
        ∫ ω, (gordinMatrixSum P ℱ π A_fn Z s ω) ^ 2 ∂P ≤ BA ^ 2 := by
      have hm : AEStronglyMeasurable (gordinMatrixSum P ℱ π A_fn Z s) P := by
        rw [funext (gordinMatrixSum_apply P ℱ π A_fn Z s)]
        exact (hYA_meas s).ennreal_toReal.aestronglyMeasurable
      have he : eLpNorm (gordinMatrixSum P ℱ π A_fn Z s) 2 P ≤ ENNReal.ofReal BA := by
        refine ennreal_le_of_sq_le_sq ?_
        rw [← lintegral_ofReal_sq_eq_eLpNorm_sq hm
          (fun ω ↦ by rw [gordinMatrixSum_apply]; exact ENNReal.toReal_nonneg)]
        exact ((lintegral_mono fun ω ↦ by
          rw [gordinMatrixSum_apply]
          exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2).trans
          (hBA s)).trans_eq (ENNReal.ofReal_pow hBA0 2)
      have hml : MemLp (gordinMatrixSum P ℱ π A_fn Z s) 2 P := he.trans_lt ENNReal.ofReal_lt_top
      refine ⟨hml, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg BA)).mp ?_⟩
      rw [ofReal_integral_eq_lintegral_ofReal hml.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact (lintegral_mono fun ω ↦ by
        rw [gordinMatrixSum_apply, ENNReal.ofReal_pow ENNReal.toReal_nonneg 2]
        exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2).trans (hBA s)
    have hgb_L2 : MemLp (gordinVecSum P ℱ π b_fn Z s) 2 P ∧
        ∫ ω, (gordinVecSum P ℱ π b_fn Z s ω) ^ 2 ∂P ≤ Bb ^ 2 := by
      have hm : AEStronglyMeasurable (gordinVecSum P ℱ π b_fn Z s) P := by
        rw [funext (gordinVecSum_apply P ℱ π b_fn Z s)]
        exact (hYb_meas s).ennreal_toReal.aestronglyMeasurable
      have he : eLpNorm (gordinVecSum P ℱ π b_fn Z s) 2 P ≤ ENNReal.ofReal Bb := by
        refine ennreal_le_of_sq_le_sq ?_
        rw [← lintegral_ofReal_sq_eq_eLpNorm_sq hm
          (fun ω ↦ by rw [gordinVecSum_apply]; exact ENNReal.toReal_nonneg)]
        exact ((lintegral_mono fun ω ↦ by
          rw [gordinVecSum_apply]
          exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2).trans
          (hBb s)).trans_eq (ENNReal.ofReal_pow hBb0 2)
      have hml : MemLp (gordinVecSum P ℱ π b_fn Z s) 2 P := he.trans_lt ENNReal.ofReal_lt_top
      refine ⟨hml, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg Bb)).mp ?_⟩
      rw [ofReal_integral_eq_lintegral_ofReal hml.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact (lintegral_mono fun ω ↦ by
        rw [gordinVecSum_apply, ENNReal.ofReal_pow ENNReal.toReal_nonneg 2]
        exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2).trans (hBb s)
    have hG_ml : MemLp (G s) 2 P := ((memLp_const (1 : ℝ)).add hgA_L2.1).add hgb_L2.1
    refine ⟨hG_ml, ?_⟩
    have hpt : ∀ ω, (G s ω) ^ 2 ≤
        3 * (1 + (gordinMatrixSum P ℱ π A_fn Z s ω) ^ 2 + (gordinVecSum P ℱ π b_fn Z s ω) ^ 2) :=
      fun ω ↦ by
        dsimp [G]
        nlinarith [sq_nonneg (gordinMatrixSum P ℱ π A_fn Z s ω - 1),
          sq_nonneg (gordinVecSum P ℱ π b_fn Z s ω - 1),
          sq_nonneg (gordinMatrixSum P ℱ π A_fn Z s ω - gordinVecSum P ℱ π b_fn Z s ω)]
    have h1A_int : Integrable (fun ω ↦ 1 + (gordinMatrixSum P ℱ π A_fn Z s ω) ^ 2) P :=
      (integrable_const (1 : ℝ)).add hgA_L2.1.integrable_sq
    have hsum_int : Integrable (fun ω ↦
        1 + (gordinMatrixSum P ℱ π A_fn Z s ω) ^ 2 + (gordinVecSum P ℱ π b_fn Z s ω) ^ 2) P :=
      h1A_int.add hgb_L2.1.integrable_sq
    refine (integral_mono hG_ml.integrable_sq (hsum_int.const_mul 3) hpt).trans ?_
    rw [integral_const_mul, integral_add h1A_int hgb_L2.1.integrable_sq,
      integral_add (integrable_const _) hgA_L2.1.integrable_sq,
      integral_const, probReal_univ, one_smul]
    linarith [hgA_L2.2, hgb_L2.2]
  have hϕ_meas : ∀ {m : MeasurableSpace Ω} (s : ℕ) {V : Ω → EuclideanSpace ℝ (Fin d)},
      ℱ s ≤ m → StronglyMeasurable[m] V → Measurable[m] (fun ω ↦ ϕ s (V ω) ω) := by
    intro m s V hsm hV
    let : MeasurableSpace Ω := m
    have hVc : ∀ i : Fin d, Measurable fun ω ↦ (V ω).ofLp i := fun i ↦
      ((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hV).measurable
    have hVsub : ∀ i : Fin d, Measurable fun ω ↦ (V ω - θStar).ofLp i := fun i ↦
      (hVc i).sub measurable_const
    simp only [ϕ, poissonPot_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((hVsub i).mul (hVc j)).mul (((hpA i j s).1.mono hsm).measurable)).add
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (hVsub i).mul (((hpb i s).1.mono hsm).measurable))
  have hϕ_ae_bdd : ∀ s : ℕ, ∀ᵐ ω ∂P, ∀ v w : EuclideanSpace ℝ (Fin d),
      |ϕ s v ω| ≤ ((d : ℝ) ^ 2 * ‖v - θStar‖ * ‖v‖ + (d : ℝ) * ‖v - θStar‖) * G s ω ∧
      |ϕ s v ω - ϕ s w ω| ≤
        ((d : ℝ) ^ 2 * ‖v - w‖ * (‖v‖ + ‖w - θStar‖) + (d : ℝ) * ‖v - w‖) * G s ω := by
    intro s
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hpA i j s).2.1,
      ae_all_iff.mpr fun i ↦ (hpb i s).2.1] with ω hAω hbω v w
    have hA_le : ∀ i j : Fin d, |scalarPoisson P ℱ (uMatCoord π A_fn Z i j) s ω| ≤ G s ω :=
      fun i j ↦ (hAω i j).trans (by
        dsimp [G]; rw [gordinMatrixSum_apply, gordinVecSum_apply]
        linarith [ENNReal.toReal_nonneg (a := ennrealGordinVecSum P ℱ π b_fn Z s ω)])
    have hb_le : ∀ i : Fin d, |scalarPoisson P ℱ (uVecCoord π b_fn Z i) s ω| ≤ G s ω :=
      fun i ↦ (hbω i).trans (by
        dsimp [G]; rw [gordinMatrixSum_apply, gordinVecSum_apply]
        linarith [ENNReal.toReal_nonneg (a := ennrealGordinMatrixSum P ℱ π A_fn Z s ω)])
    have hcoord_le : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), |x.ofLp i| ≤ ‖x‖ := fun x i ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    constructor
    · dsimp only [ϕ]; rw [poissonPot_def]
      refine (abs_add_le _ _).trans ?_
      have h1 : |∑ i : Fin d, ∑ j : Fin d,
          (v - θStar).ofLp i * v.ofLp j * scalarPoisson P ℱ (uMatCoord π A_fn Z i j) s ω| ≤
          (d : ℝ) ^ 2 * ‖v - θStar‖ * ‖v‖ * G s ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ : Fin d ↦ (d : ℝ) * ‖v - θStar‖ * ‖v‖ * G s ω)
            fun i _ ↦ ?_).trans_eq (by simp; ring))
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ : Fin d ↦ ‖v - θStar‖ * ‖v‖ * G s ω)
            fun j _ ↦ ?_).trans_eq (by simp; ring))
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hcoord_le (v - θStar) i) (hcoord_le v j)
          (abs_nonneg _) (norm_nonneg _)) (hA_le i j) (abs_nonneg _) (by positivity)
      have h2 : |∑ i : Fin d,
          (v - θStar).ofLp i * scalarPoisson P ℱ (uVecCoord π b_fn Z i) s ω| ≤
          (d : ℝ) * ‖v - θStar‖ * G s ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ : Fin d ↦ ‖v - θStar‖ * G s ω)
            fun i _ ↦ ?_).trans_eq (by simp; ring))
        rw [abs_mul]
        exact mul_le_mul (hcoord_le (v - θStar) i) (hb_le i) (abs_nonneg _) (norm_nonneg _)
      linarith
    · have hsub_eq : ϕ s v ω - ϕ s w ω =
          (∑ i : Fin d, ∑ j : Fin d,
            ((v - w).ofLp i * v.ofLp j + (w - θStar).ofLp i * (v - w).ofLp j) *
              scalarPoisson P ℱ (uMatCoord π A_fn Z i j) s ω) +
          ∑ i : Fin d, (v - w).ofLp i * scalarPoisson P ℱ (uVecCoord π b_fn Z i) s ω := by
        simp only [ϕ, poissonPot_def, add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [PiLp.sub_apply]; ring
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [PiLp.sub_apply]; ring
      rw [hsub_eq]
      refine (abs_add_le _ _).trans ?_
      have h1 : |∑ i : Fin d, ∑ j : Fin d,
          ((v - w).ofLp i * v.ofLp j + (w - θStar).ofLp i * (v - w).ofLp j) *
            scalarPoisson P ℱ (uMatCoord π A_fn Z i j) s ω| ≤
          (d : ℝ) ^ 2 * ‖v - w‖ * (‖v‖ + ‖w - θStar‖) * G s ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ : Fin d ↦
            (d : ℝ) * ‖v - w‖ * (‖v‖ + ‖w - θStar‖) * G s ω)
            fun i _ ↦ ?_).trans_eq (by simp; ring))
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ : Fin d ↦ ‖v - w‖ * (‖v‖ + ‖w - θStar‖) * G s ω)
            fun j _ ↦ ?_).trans_eq (by simp; ring))
        rw [abs_mul]
        have hcoef : |(v - w).ofLp i * v.ofLp j + (w - θStar).ofLp i * (v - w).ofLp j| ≤
            ‖v - w‖ * (‖v‖ + ‖w - θStar‖) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have ha := mul_le_mul (hcoord_le (v - w) i) (hcoord_le v j)
            (abs_nonneg _) (norm_nonneg _)
          have hb := mul_le_mul (hcoord_le (w - θStar) i) (hcoord_le (v - w) j)
            (abs_nonneg _) (norm_nonneg _)
          linarith
        exact mul_le_mul hcoef (hA_le i j) (abs_nonneg _) (by positivity)
      have h2 : |∑ i : Fin d,
          (v - w).ofLp i * scalarPoisson P ℱ (uVecCoord π b_fn Z i) s ω| ≤
          (d : ℝ) * ‖v - w‖ * G s ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ : Fin d ↦ ‖v - w‖ * G s ω)
            fun i _ ↦ ?_).trans_eq (by simp; ring))
        rw [abs_mul]
        exact mul_le_mul (hcoord_le (v - w) i) (hb_le i) (abs_nonneg _) (norm_nonneg _)
      linarith
  have hG_ge1 : ∀ s ω, 1 ≤ G s ω := fun s ω ↦ by
    dsimp [G]; rw [gordinMatrixSum_apply, gordinVecSum_apply]
    linarith [ENNReal.toReal_nonneg (a := ennrealGordinMatrixSum P ℱ π A_fn Z s ω),
      ENNReal.toReal_nonneg (a := ennrealGordinVecSum P ℱ π b_fn Z s ω)]
  clear_value G
  obtain ⟨R₀, hR₀_def⟩ : ∃ x : ℝ, x = 1 + ‖θStar‖ := ⟨_, rfl⟩
  have hR₀_ge1 : 1 ≤ R₀ := by rw [hR₀_def]; linarith [norm_nonneg θStar]
  have hR₀_nn : 0 ≤ R₀ := le_trans zero_le_one hR₀_ge1
  obtain ⟨R₁, hR₁_def⟩ : ∃ x : ℝ, x = 2 * K₀ * R₀ := ⟨_, rfl⟩
  have hR₁_nn : 0 ≤ R₁ := by rw [hR₁_def]; positivity
  obtain ⟨R₂, hR₂_def⟩ : ∃ x : ℝ, x = R₀ + αSeq 0 * R₁ := ⟨_, rfl⟩
  have hR₀_le_R₂ : R₀ ≤ R₂ := by
    rw [hR₂_def]; exact le_add_of_nonneg_right (mul_nonneg (hα_nn 0) hR₁_nn)
  have hR₂_ge1 : 1 ≤ R₂ := hR₀_ge1.trans hR₀_le_R₂
  have hR₂_nn : 0 ≤ R₂ := le_trans zero_le_one hR₂_ge1
  obtain ⟨Cφ, hCφ_def⟩ : ∃ x : ℝ,
      x = 4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (R₂ + 1) * (R₁ + R₂ + 1) := ⟨_, rfl⟩
  have hCφ0 : 0 ≤ Cφ := by rw [hCφ_def]; positivity
  have hCφ_v : (d : ℝ) ^ 2 * (R₂ * (R₂ + R₀) * 2) + (d : ℝ) * (R₂ * 2) ≤ Cφ := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hd2_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
    have hsub : 0 ≤ R₂ - R₀ := sub_nonneg.mpr hR₀_le_R₂
    rw [hCφ_def]
    have hdiff : 0 ≤ 4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (R₂ + 1) * (R₁ + R₂ + 1) -
        ((d : ℝ) ^ 2 * (R₂ * (R₂ + R₀) * 2) + (d : ℝ) * (R₂ * 2)) := by
      have : 4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (R₂ + 1) * (R₁ + R₂ + 1) -
          ((d : ℝ) ^ 2 * (R₂ * (R₂ + R₀) * 2) + (d : ℝ) * (R₂ * 2)) =
          2 * (d : ℝ) ^ 2 * R₂ * (R₂ - R₀) +
          (d : ℝ) ^ 2 * (4 * (R₂ + 1) * R₁ + 8 * R₂ + 4) +
          (d : ℝ) * (4 * (R₂ + 1) * R₁ + 4 * R₂ ^ 2 + 6 * R₂ + 4) +
          4 * (R₂ + 1) * (R₁ + R₂ + 1) := by ring
      rw [this]; positivity
    exact sub_nonneg.mp hdiff
  have hCφ_lip : (d : ℝ) ^ 2 * (R₁ * (R₂ + R₀ + 1) * 2) + (d : ℝ) * (R₁ * 2) ≤ Cφ := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hsub : 0 ≤ R₂ - R₀ := sub_nonneg.mpr hR₀_le_R₂
    rw [hCφ_def]
    have hdiff : 0 ≤ 4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (R₂ + 1) * (R₁ + R₂ + 1) -
        ((d : ℝ) ^ 2 * (R₁ * (R₂ + R₀ + 1) * 2) + (d : ℝ) * (R₁ * 2)) := by
      have : 4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (R₂ + 1) * (R₁ + R₂ + 1) -
          ((d : ℝ) ^ 2 * (R₁ * (R₂ + R₀ + 1) * 2) + (d : ℝ) * (R₁ * 2)) =
          2 * (d : ℝ) ^ 2 * R₁ * (R₂ - R₀) +
          (d : ℝ) ^ 2 * (2 * R₁ + 4 * (R₂ + 1) ^ 2) +
          (d : ℝ) * (4 * R₂ * R₁ + 2 * R₁ + 4 * (R₂ + 1) ^ 2) +
          4 * (R₂ + 1) * (R₁ + R₂ + 1) := by ring
      rw [this]; positivity
    exact sub_nonneg.mp hdiff
  have hCφ_R1 : 4 * R₁ ≤ Cφ := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hCφ_def]
    have hdiff : 0 ≤ 4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (R₂ + 1) * (R₁ + R₂ + 1) - 4 * R₁ := by
      have : 4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (R₂ + 1) * (R₁ + R₂ + 1) - 4 * R₁ =
          4 * ((d : ℝ) ^ 2 + (d : ℝ)) * (R₂ + 1) * (R₁ + R₂ + 1) +
          4 * R₂ * R₁ + 4 * (R₂ + 1) ^ 2 := by ring
      rw [this]; positivity
    exact sub_nonneg.mp hdiff
  obtain ⟨BG, hBG_def⟩ : ∃ x : ℝ, x = 3 * (1 + BA ^ 2 + Bb ^ 2) := ⟨_, rfl⟩
  have hBG0 : 0 ≤ BG := by rw [hBG_def]; positivity
  have hG_L2' : ∀ s : ℕ, MemLp (G s) 2 P ∧ ∫ ω, (G s ω) ^ 2 ∂P ≤ BG := fun s ↦ by
    rw [hBG_def]; exact hG_L2 s
  obtain ⟨M_sq, hM_sq_def⟩ : ∃ x : ℝ, x = 72 * Cφ ^ 2 * BG := ⟨_, rfl⟩
  have hM_sq_nn : 0 ≤ M_sq := by rw [hM_sq_def]; positivity
  refine ⟨M_sq, hM_sq_nn, fun C hC0 ↦ ?_⟩
  have h1C : (1 + √C) ^ 2 ≤ 2 * (1 + C) := by
    have hsq : √C * √C = C := Real.mul_self_sqrt hC0
    have hdiff : 0 ≤ 2 * (1 + C) - (1 + √C) ^ 2 := by
      have : 2 * (1 + C) - (1 + √C) ^ 2 = (√C - 1) ^ 2 + 2 * (C - √C * √C) := by ring
      rw [this, hsq, sub_self, mul_zero, add_zero]
      exact sq_nonneg _
    exact sub_nonneg.mp hdiff
  have h1C_lin : 1 + √C ≤ 2 * (1 + C) := by
    have hle : 1 + √C ≤ (1 + √C) ^ 2 := by
      have h1 : 1 ≤ 1 + √C := le_add_of_nonneg_right (Real.sqrt_nonneg C)
      simpa only [sq] using le_mul_of_one_le_left (by positivity) h1
    exact hle.trans h1C
  have hC_sq2 : (1 + C) ^ 2 ≤ 2 * (1 + C ^ 2) := by
    have hdiff : 0 ≤ 2 * (1 + C ^ 2) - (1 + C) ^ 2 := by
      have : 2 * (1 + C ^ 2) - (1 + C) ^ 2 = (C - 1) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    exact sub_nonneg.mp hdiff
  have hI_sm : ∀ s : ℕ, StronglyMeasurable[ℱ s] (stopInd θ θStar C s) := fun s ↦ by
    let : MeasurableSpace Ω := ℱ s
    rw [funext (stopInd_apply θ θStar C s)]
    exact stronglyMeasurable_const.indicator
      (measurableSet_coe_add_one_le_saStoppingTime hθ_sm θStar C s)
  have hpt_bounds : ∀ t : ℕ, ∀ᵐ ω ∂P,
      |stopInd θ θStar C t ω * ϕ t (θ t ω) ω| ≤ Cφ * (1 + C) * G t ω ∧
      |stopInd θ θStar C t ω * ϕ (t + 1) (θ t ω) ω| ≤ Cφ * (1 + C) * G (t + 1) ω ∧
      |stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω| ≤ Cφ * (1 + C) * G (t + 1) ω ∧
      |stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)| ≤
        αSeq t * Cφ * (1 + C) * G (t + 1) ω ∧
      |stopInd θ θStar C t ω * ⟪θ t ω - θStar, M t ω⟫| ≤ Cφ * (1 + C) * G t ω := by
    intro t
    filter_upwards [hϕ_ae_bdd t, hϕ_ae_bdd (t + 1)] with ω hϕt hϕt1
    by_cases hmem : ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
    · have hI1 : stopInd θ θStar C t ω = 1 := by
        rw [stopInd_apply]; exact Set.indicator_of_mem hmem _
      have hδ_sq : ‖θ t ω - θStar‖ ^ 2 ≤ C :=
        coe_add_one_le_saStoppingTime_iff.mp hmem t le_rfl
      have hδ : ‖θ t ω - θStar‖ ≤ √C :=
        (Real.le_sqrt (norm_nonneg _) hC0).mpr hδ_sq
      have hδ1 : ‖θ t ω - θStar‖ ≤ 1 + √C := by linarith
      have hθt : ‖θ t ω‖ ≤ R₀ * (1 + √C) := by
        have h := norm_add_le (θ t ω - θStar) θStar
        rw [sub_add_cancel] at h
        have hst1 : ‖θStar‖ ≤ R₀ := by rw [hR₀_def]; linarith [norm_nonneg θStar]
        have hst2 : ‖θStar‖ ≤ R₀ * (1 + √C) :=
          hst1.trans (le_mul_of_one_le_right hR₀_nn (le_add_of_nonneg_right (Real.sqrt_nonneg C)))
        have hsub1 : ‖θ t ω - θStar‖ ≤ R₀ * (1 + √C) := by
          have h1 : 1 * (1 + √C) ≤ R₀ * (1 + √C) :=
            mul_le_mul_of_nonneg_right hR₀_ge1 (by positivity)
          exact hδ1.trans (h1.trans' (by rw [one_mul]))
        have hsub2 : ‖θ t ω - θStar‖ ≤ R₀ * √C := by
          have h1 : √C ≤ R₀ * √C := le_mul_of_one_le_left (Real.sqrt_nonneg C) hR₀_ge1
          exact hδ.trans h1
        have h2 : ‖θ t ω - θStar‖ + ‖θStar‖ ≤ R₀ * √C + R₀ := by linarith
        exact h.trans (h2.trans_eq (by ring))
      have hstep : ‖θ (t + 1) ω - θ t ω‖ ≤ αSeq t * R₁ * (1 + √C) := by
        have hinc : θ (t + 1) ω - θ t ω =
            αSeq t • (-(A_fn (Z t ω)).toEuclideanLin (θ t ω) + b_fn (Z t ω)) := by
          dsimp [θ]; rw [linearSAIter_succ, add_sub_cancel_left]
        rw [hinc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn t)]
        have hvec : ‖-(A_fn (Z t ω)).toEuclideanLin (θ t ω) + b_fn (Z t ω)‖ ≤
            R₁ * (1 + √C) := by
          have h1 := (norm_toEuclideanLin_le_spectralNorm (A_fn (Z t ω)) (θ t ω)).trans
            (mul_le_mul_of_nonneg_right (hAK (Z t ω)) (norm_nonneg _))
          have h2 := hbK (Z t ω)
          have htri := (norm_add_le (-(A_fn (Z t ω)).toEuclideanLin (θ t ω))
            (b_fn (Z t ω))).trans_eq (by rw [norm_neg])
          have hKθ : K₀ * ‖θ t ω‖ ≤ K₀ * (R₀ * (1 + √C)) :=
            mul_le_mul_of_nonneg_left hθt hK0
          have hKR : K₀ ≤ K₀ * (R₀ * (1 + √C)) := by
            have h1R : 1 ≤ R₀ * (1 + √C) :=
              one_le_mul_of_one_le_of_one_le hR₀_ge1 (le_add_of_nonneg_right (Real.sqrt_nonneg C))
            exact le_mul_of_one_le_right hK0 h1R
          have hsum := add_le_add (h1.trans hKθ) (h2.trans hKR)
          have hRHS : K₀ * (R₀ * (1 + √C)) + K₀ * (R₀ * (1 + √C)) = R₁ * (1 + √C) := by
            rw [hR₁_def]; ring
          exact htri.trans (hsum.trans_eq hRHS)
        exact (mul_le_mul_of_nonneg_left hvec (hα_nn t)).trans_eq (by ring)
      have hα_le0 : αSeq t ≤ αSeq 0 := hα_anti (Nat.zero_le t)
      have hθt1_sub : ‖θ (t + 1) ω - θStar‖ ≤ R₂ * (1 + √C) := by
        have htri : ‖θ (t + 1) ω - θStar‖ ≤ ‖θ t ω - θStar‖ + ‖θ (t + 1) ω - θ t ω‖ := by
          simpa using norm_add_le (θ t ω - θStar) (θ (t + 1) ω - θ t ω)
        have hstep0 : αSeq t * R₁ * (1 + √C) ≤ αSeq 0 * R₁ * (1 + √C) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le0 hR₁_nn)
            (by positivity)
        have hδ_R0 : ‖θ t ω - θStar‖ ≤ R₀ * (1 + √C) := by
          have h1 : 1 * (1 + √C) ≤ R₀ * (1 + √C) :=
            mul_le_mul_of_nonneg_right hR₀_ge1 (by positivity)
          exact hδ1.trans (h1.trans' (by rw [one_mul]))
        have hsum := add_le_add hδ_R0 (hstep.trans hstep0)
        have hRHS : R₀ * (1 + √C) + αSeq 0 * R₁ * (1 + √C) = R₂ * (1 + √C) := by
          rw [hR₂_def]; ring
        exact htri.trans (hsum.trans_eq hRHS)
      have hθt1 : ‖θ (t + 1) ω‖ ≤ (R₂ + R₀) * (1 + √C) := by
        have h := norm_add_le (θ (t + 1) ω - θStar) θStar
        rw [sub_add_cancel] at h
        have hst1 : ‖θStar‖ ≤ R₀ := by rw [hR₀_def]; linarith [norm_nonneg θStar]
        have hst : ‖θStar‖ ≤ R₀ * (1 + √C) :=
          hst1.trans (le_mul_of_one_le_right hR₀_nn (le_add_of_nonneg_right (Real.sqrt_nonneg C)))
        exact h.trans ((add_le_add hθt1_sub hst).trans_eq (by ring))
      have hcoef_v : ∀ (v : EuclideanSpace ℝ (Fin d)),
          ‖v - θStar‖ ≤ R₂ * (1 + √C) → ‖v‖ ≤ (R₂ + R₀) * (1 + √C) →
          (d : ℝ) ^ 2 * ‖v - θStar‖ * ‖v‖ + (d : ℝ) * ‖v - θStar‖ ≤ Cφ * (1 + C) := by
        intro v hv1 hv2
        have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hprod : ‖v - θStar‖ * ‖v‖ ≤ R₂ * (R₂ + R₀) * (2 * (1 + C)) := by
          have hm := mul_le_mul hv1 hv2 (norm_nonneg _) (by positivity)
          have hr : R₂ * (1 + √C) * ((R₂ + R₀) * (1 + √C)) =
              R₂ * (R₂ + R₀) * (1 + √C) ^ 2 := by ring
          rw [hr] at hm
          exact hm.trans (mul_le_mul_of_nonneg_left h1C
            (mul_nonneg hR₂_nn (add_nonneg hR₂_nn hR₀_nn)))
        have hv1' : ‖v - θStar‖ ≤ R₂ * (2 * (1 + C)) :=
          hv1.trans (mul_le_mul_of_nonneg_left h1C_lin hR₂_nn)
        have h1C_nn : 0 ≤ 1 + C := by positivity
        have hm := mul_le_mul_of_nonneg_right hCφ_v h1C_nn
        have hd1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg (d : ℝ))
        have hd2 := mul_le_mul_of_nonneg_left hv1' hd_nn
        linarith
      have hθt_R2 : ‖θ t ω - θStar‖ ≤ R₂ * (1 + √C) := by
        have h1 : 1 * (1 + √C) ≤ R₂ * (1 + √C) :=
          mul_le_mul_of_nonneg_right hR₂_ge1 (by positivity)
        exact hδ1.trans (h1.trans' (by rw [one_mul]))
      have hθt_R20 : ‖θ t ω‖ ≤ (R₂ + R₀) * (1 + √C) :=
        hθt.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR₂_nn) (by positivity))
      rw [hI1, one_mul, one_mul, one_mul, one_mul, one_mul]
      refine ⟨(hϕt (θ t ω) (θ t ω)).1.trans
        (mul_le_mul_of_nonneg_right (hcoef_v _ hθt_R2 hθt_R20) (hG_nn t ω)),
        (hϕt1 (θ t ω) (θ t ω)).1.trans
        (mul_le_mul_of_nonneg_right (hcoef_v _ hθt_R2 hθt_R20) (hG_nn (t + 1) ω)),
        (hϕt1 (θ (t + 1) ω) (θ t ω)).1.trans
        (mul_le_mul_of_nonneg_right (hcoef_v _ hθt1_sub hθt1) (hG_nn (t + 1) ω)), ?_, ?_⟩
      · refine (hϕt1 (θ (t + 1) ω) (θ t ω)).2.trans
          (mul_le_mul_of_nonneg_right ?_ (hG_nn (t + 1) ω))
        have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hsum_vw : ‖θ (t + 1) ω‖ + ‖θ t ω - θStar‖ ≤ (R₂ + R₀ + 1) * (1 + √C) := by
          have h := add_le_add hθt1 hδ1
          exact h.trans_eq (by ring)
        have hmul1 : ‖θ (t + 1) ω - θ t ω‖ * (‖θ (t + 1) ω‖ + ‖θ t ω - θStar‖) ≤
            αSeq t * (R₁ * (R₂ + R₀ + 1) * (2 * (1 + C))) := by
          have h1 : 0 ≤ αSeq t * R₁ * (1 + √C) :=
            mul_nonneg (mul_nonneg (hα_nn t) hR₁_nn) (by positivity)
          have hm := mul_le_mul hstep hsum_vw (by positivity) h1
          have hr : αSeq t * R₁ * (1 + √C) * ((R₂ + R₀ + 1) * (1 + √C)) =
              αSeq t * R₁ * (R₂ + R₀ + 1) * (1 + √C) ^ 2 := by ring
          rw [hr] at hm
          have hR201 : 0 ≤ R₂ + R₀ + 1 := by positivity
          have h1' := mul_le_mul_of_nonneg_left h1C
            (mul_nonneg (mul_nonneg (hα_nn t) hR₁_nn) hR201)
          exact hm.trans (h1'.trans_eq (by ring))
        have hmul2 : ‖θ (t + 1) ω - θ t ω‖ ≤ αSeq t * (R₁ * (2 * (1 + C))) :=
          hstep.trans (by
            have hm := mul_le_mul_of_nonneg_left h1C_lin (mul_nonneg (hα_nn t) hR₁_nn)
            exact hm.trans_eq (by ring))
        have hm := mul_le_mul_of_nonneg_left hCφ_lip
          (mul_nonneg (hα_nn t) (by positivity : 0 ≤ 1 + C))
        have hd1 := mul_le_mul_of_nonneg_left hmul1 (sq_nonneg (d : ℝ))
        have hd2 := mul_le_mul_of_nonneg_left hmul2 hd_nn
        linarith
      · have hM_le : ‖M t ω‖ ≤ R₁ * (‖θ t ω - θStar‖ + 1) := by
          have hm := norm_saNoiseTerm_le (π := π) hErg.measurable_A hErg.measurable_b hK0 hAK hbK
            θ Z θStar t ω
          rw [hR₁_def, hR₀_def]; exact hm
        have hinner : |⟪θ t ω - θStar, M t ω⟫| ≤
            ‖θ t ω - θStar‖ * (R₁ * (‖θ t ω - θStar‖ + 1)) :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hM_le (norm_nonneg _))
        have hprod : ‖θ t ω - θStar‖ * (R₁ * (‖θ t ω - θStar‖ + 1)) ≤ Cφ * (1 + C) := by
          have hsub1 : ‖θ t ω - θStar‖ + 1 ≤ 2 * (1 + √C) := by linarith [Real.sqrt_nonneg C]
          have hm : ‖θ t ω - θStar‖ * (‖θ t ω - θStar‖ + 1) ≤ 4 * (1 + C) := by
            have h1 := mul_le_mul hδ1 hsub1 (by positivity) (by positivity)
            have h2 : (1 + √C) * (2 * (1 + √C)) = 2 * (1 + √C) ^ 2 := by ring
            have h3 := mul_le_mul_of_nonneg_left h1C zero_le_two
            rw [h2] at h1
            linarith
          have hm1 := mul_le_mul_of_nonneg_left hm hR₁_nn
          have hm2 := mul_le_mul_of_nonneg_right hCφ_R1 (by positivity : 0 ≤ 1 + C)
          linarith
        exact (hinner.trans hprod).trans (le_mul_of_one_le_right (by positivity) (hG_ge1 t ω))
    · have hI0 : stopInd θ θStar C t ω = 0 := by
        rw [stopInd_apply]; exact Set.indicator_of_notMem hmem _
      rw [hI0, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, abs_zero]
      have hnn1 : 0 ≤ Cφ * (1 + C) * G t ω := mul_nonneg (by positivity) (hG_nn t ω)
      have hnn2 : 0 ≤ Cφ * (1 + C) * G (t + 1) ω := mul_nonneg (by positivity) (hG_nn (t + 1) ω)
      have hnn3 : 0 ≤ αSeq t * Cφ * (1 + C) * G (t + 1) ω :=
        mul_nonneg (mul_nonneg (mul_nonneg (hα_nn t) hCφ0) (by positivity)) (hG_nn (t + 1) ω)
      exact ⟨hnn1, hnn2, hnn2, hnn3, hnn1⟩
  have hsq_bound_helper : ∀ {f : Ω → ℝ} {s : ℕ} {c : ℝ},
      Measurable f → 0 ≤ c → (∀ᵐ ω ∂P, |f ω| ≤ c * (1 + C) * G s ω) →
      MemLp f 2 P ∧ ∫ ω, (f ω) ^ 2 ∂P ≤ (2 * c ^ 2 * BG) * (1 + C ^ 2) := by
    intro f s c hf hc hle
    have hml : MemLp f 2 P := ((hG_L2' s).1.const_mul (c * (1 + C))).mono' hf.aestronglyMeasurable
      (hle.mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)
    refine ⟨hml, ?_⟩
    have hae_sq : (fun ω ↦ (f ω) ^ 2) ≤ᵐ[P]
        fun ω ↦ (c * (1 + C)) ^ 2 * (G s ω) ^ 2 := hle.mono fun ω hω ↦ by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hω 2
      rw [sq_abs] at h1; linarith
    refine (integral_mono_ae hml.integrable_sq
      ((hG_L2' s).1.integrable_sq.const_mul _) hae_sq).trans ?_
    rw [integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hG_L2' s).2 (sq_nonneg (c * (1 + C)))
    have h2 : (c * (1 + C)) ^ 2 * BG ≤ (2 * c ^ 2 * BG) * (1 + C ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hC_sq2 (mul_nonneg (sq_nonneg c) hBG0)
      linarith
    exact h1.trans h2
  have hm1 : ∀ t : ℕ, Measurable (fun ω ↦ stopInd θ θStar C t ω * ϕ t (θ t ω) ω) := fun t ↦
    ((hI_sm t).mono (ℱ.le t)).measurable.mul (hϕ_meas t (ℱ.le t) ((hθ_sm t).mono (ℱ.le t)))
  have hm2 : ∀ t : ℕ, Measurable (fun ω ↦ stopInd θ θStar C t ω * ϕ (t + 1) (θ (t + 1) ω) ω) :=
    fun t ↦ ((hI_sm t).mono (ℱ.le t)).measurable.mul
      (hϕ_meas (t + 1) (ℱ.le (t + 1)) ((hθ_sm (t + 1)).mono (ℱ.le (t + 1))))
  have hm3 : ∀ t : ℕ, Measurable (fun ω ↦
      stopInd θ θStar C t ω * (ϕ (t + 1) (θ (t + 1) ω) ω - ϕ (t + 1) (θ t ω) ω)) := fun t ↦
    ((hI_sm t).mono (ℱ.le t)).measurable.mul
      ((hϕ_meas (t + 1) (ℱ.le (t + 1)) ((hθ_sm (t + 1)).mono (ℱ.le (t + 1)))).sub
        (hϕ_meas (t + 1) (ℱ.le (t + 1)) ((hθ_sm t).mono (ℱ.le t))))
  have hb1 := fun t ↦ hsq_bound_helper (hm1 t) hCφ0 ((hpt_bounds t).mono fun _ h ↦ h.1)
  have hb2 := fun t ↦ hsq_bound_helper (hm2 t) hCφ0 ((hpt_bounds t).mono fun _ h ↦ h.2.2.1)
  have hb3 := fun t ↦ hsq_bound_helper (hm3 t) (mul_nonneg (hα_nn t) hCφ0)
    ((hpt_bounds t).mono fun _ h ↦ by simpa [mul_assoc] using h.2.2.2.1)
  have hmd_sm : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (md C t) := fun t ↦ by
    have hθt_s1 : StronglyMeasurable[ℱ (t + 1)] (θ t) := (hθ_sm t).mono (ℱ.mono (Nat.le_succ t))
    have hM_sm : StronglyMeasurable[ℱ (t + 1)] (M t) :=
      stronglyMeasurable_euclidean_of_coord (m := ℱ (t + 1)) fun i ↦ by
        have hZA : ∀ j : Fin d, Measurable[ℱ (t + 1)] fun ω ↦ A_fn (Z t ω) i j := fun j ↦
          (hErg.measurable_A i j).comp (hZ_meas t)
        have hZb : Measurable[ℱ (t + 1)] fun ω ↦ (b_fn (Z t ω)).ofLp i :=
          (hErg.measurable_b i).comp (hZ_meas t)
        let : MeasurableSpace Ω := ℱ (t + 1)
        have hcoord_θ : ∀ j : Fin d, Measurable fun ω ↦ (θ t ω).ofLp j := fun j ↦
          ((EuclideanSpace.proj j).continuous.comp_stronglyMeasurable hθt_s1).measurable
        have hform : (fun ω ↦ (M t ω).ofLp i) = fun ω ↦
            (∑ j : Fin d, (statMeanMatrix π A_fn i j - A_fn (Z t ω) i j) * (θ t ω).ofLp j) +
              ((b_fn (Z t ω)).ofLp i - (statMeanVec π b_fn).ofLp i) := by
          ext ω; dsimp [M]; rw [saNoiseTerm_apply]
          change ((statMeanMatrix π A_fn - A_fn (Z t ω)).mulVec (θ t ω).ofLp) i + _ = _
          simp [Matrix.mulVec, dotProduct]
        rw [hform]
        exact (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_const.sub (hZA j)).mul (hcoord_θ j)).add (hZb.sub measurable_const)
    have hinner_m : Measurable[ℱ (t + 1)] (fun ω ↦ ⟪θ t ω - θStar, M t ω⟫) :=
      ((hθt_s1.sub stronglyMeasurable_const).inner hM_sm).measurable
    let : MeasurableSpace Ω := ℱ (t + 1)
    exact (((hI_sm t).mono (ℱ.mono (Nat.le_succ t))).measurable.mul measurable_const |>.mul
      ((hinner_m.add (hϕ_meas (t + 1) le_rfl hθt_s1)).sub
        (hϕ_meas t (ℱ.mono (Nat.le_succ t)) hθt_s1))).stronglyMeasurable
  have hmd_L2 : ∀ t : ℕ, MemLp (md C t) 2 P ∧
      ∫ ω, (md C t ω) ^ 2 ∂P ≤ M_sq * (1 + C ^ 2) * αSeq t ^ 2 := fun t ↦ by
    have hae_md : ∀ᵐ ω ∂P, |md C t ω| ≤
        (2 * αSeq t * Cφ * (1 + C)) * (2 * G t ω + G (t + 1) ω) :=
      (hpt_bounds t).mono fun ω h ↦ by
        have hdecomp : md C t ω = (2 * αSeq t) *
            (stopInd θ θStar C t ω * ⟪θ t ω - θStar, M t ω⟫ +
              stopInd θ θStar C t ω * ϕ (t + 1) (θ t ω) ω -
              stopInd θ θStar C t ω * ϕ t (θ t ω) ω) := by dsimp [md]; ring
        rw [hdecomp, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hα_nn t))]
        have htri : |stopInd θ θStar C t ω * ⟪θ t ω - θStar, M t ω⟫ +
            stopInd θ θStar C t ω * ϕ (t + 1) (θ t ω) ω -
            stopInd θ θStar C t ω * ϕ t (θ t ω) ω| ≤
            Cφ * (1 + C) * (2 * G t ω + G (t + 1) ω) := by
          have h1 := abs_sub (stopInd θ θStar C t ω * ⟪θ t ω - θStar, M t ω⟫ +
            stopInd θ θStar C t ω * ϕ (t + 1) (θ t ω) ω)
            (stopInd θ θStar C t ω * ϕ t (θ t ω) ω)
          have h2 := abs_add_le (stopInd θ θStar C t ω * ⟪θ t ω - θStar, M t ω⟫)
            (stopInd θ θStar C t ω * ϕ (t + 1) (θ t ω) ω)
          linarith [h.1, h.2.1, h.2.2.2.2]
        exact (mul_le_mul_of_nonneg_left htri (mul_nonneg zero_le_two (hα_nn t))).trans_eq (by ring)
    have hGG_L2 : MemLp (fun ω ↦ 2 * G t ω + G (t + 1) ω) 2 P :=
      ((hG_L2' t).1.const_mul 2).add (hG_L2' (t + 1)).1
    have hml : MemLp (md C t) 2 P :=
      (hGG_L2.const_mul (2 * αSeq t * Cφ * (1 + C))).mono'
        ((hmd_sm t).mono (ℱ.le (t + 1))).aestronglyMeasurable
        (hae_md.mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)
    refine ⟨hml, ?_⟩
    have hae_sq : (fun ω ↦ (md C t ω) ^ 2) ≤ᵐ[P] fun ω ↦
        (2 * αSeq t * Cφ * (1 + C)) ^ 2 * (6 * (G t ω) ^ 2 + 3 * (G (t + 1) ω) ^ 2) :=
      hae_md.mono fun ω hω ↦ by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hω 2
        rw [sq_abs] at h1
        have h2 : (2 * G t ω + G (t + 1) ω) ^ 2 ≤ 6 * (G t ω) ^ 2 + 3 * (G (t + 1) ω) ^ 2 := by
          have hd : 0 ≤ 6 * (G t ω) ^ 2 + 3 * (G (t + 1) ω) ^ 2 -
              (2 * G t ω + G (t + 1) ω) ^ 2 := by
            have : 6 * (G t ω) ^ 2 + 3 * (G (t + 1) ω) ^ 2 - (2 * G t ω + G (t + 1) ω) ^ 2 =
                2 * (G t ω - G (t + 1) ω) ^ 2 := by ring
            rw [this]; positivity
          exact sub_nonneg.mp hd
        exact h1.trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have hint_comb : ∫ a, 6 * G t a ^ 2 + 3 * G (t + 1) a ^ 2 ∂P =
        6 * ∫ ω, (G t ω) ^ 2 ∂P + 3 * ∫ ω, (G (t + 1) ω) ^ 2 ∂P := by
      rw [integral_add ((hG_L2' t).1.integrable_sq.const_mul 6)
        ((hG_L2' (t + 1)).1.integrable_sq.const_mul 3), integral_const_mul, integral_const_mul]
    have hint_rhs : Integrable
        (fun a ↦ (2 * αSeq t * Cφ * (1 + C)) ^ 2 * (6 * G t a ^ 2 + 3 * G (t + 1) a ^ 2)) P :=
      (((hG_L2' t).1.integrable_sq.const_mul 6).add
        ((hG_L2' (t + 1)).1.integrable_sq.const_mul 3)).const_mul _
    refine (integral_mono_ae hml.integrable_sq hint_rhs hae_sq).trans ?_
    rw [integral_const_mul, hint_comb]
    have hsum_BG : 6 * ∫ ω, (G t ω) ^ 2 ∂P + 3 * ∫ ω, (G (t + 1) ω) ^ 2 ∂P ≤ 9 * BG := by
      linarith [(hG_L2' t).2, (hG_L2' (t + 1)).2]
    have hmul := mul_le_mul_of_nonneg_left hsum_BG (sq_nonneg (2 * αSeq t * Cφ * (1 + C)))
    have hC1 : 0 ≤ 36 * Cφ ^ 2 * BG * αSeq t ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hC_sq2 hC1
    have hrhs : 36 * Cφ ^ 2 * BG * αSeq t ^ 2 * (2 * (1 + C ^ 2)) =
        M_sq * (1 + C ^ 2) * αSeq t ^ 2 := by rw [hM_sq_def]; ring
    linarith [show (2 * αSeq t * Cφ * (1 + C)) ^ 2 * (9 * BG) =
        36 * Cφ ^ 2 * BG * αSeq t ^ 2 * (1 + C) ^ 2 by ring]
  have hmd_zero : ∀ t : ℕ, P[md C t | ℱ t] =ᵐ[P] 0 := fun t ↦ by
    let cA : Fin d × Fin d → Ω → ℝ := fun p ω ↦
      stopInd θ θStar C t ω * (2 * αSeq t) * (θ t ω - θStar).ofLp p.1 * (θ t ω).ofLp p.2
    let xA : Fin d × Fin d → Ω → ℝ := fun p ω ↦
      uMatCoord π A_fn Z p.1 p.2 t ω +
        scalarPoisson P ℱ (uMatCoord π A_fn Z p.1 p.2) (t + 1) ω -
        scalarPoisson P ℱ (uMatCoord π A_fn Z p.1 p.2) t ω
    let cb : Fin d → Ω → ℝ := fun i ω ↦
      stopInd θ θStar C t ω * (2 * αSeq t) * (θ t ω - θStar).ofLp i
    let xb : Fin d → Ω → ℝ := fun i ω ↦
      uVecCoord π b_fn Z i t ω +
        scalarPoisson P ℱ (uVecCoord π b_fn Z i) (t + 1) ω -
        scalarPoisson P ℱ (uVecCoord π b_fn Z i) t ω
    have hmd_eq : md C t = (fun ω ↦ ∑ p : Fin d × Fin d, cA p ω * xA p ω) +
        fun ω ↦ ∑ i : Fin d, cb i ω * xb i ω := by
      ext ω
      have hinner : ⟪θ t ω - θStar, M t ω⟫ =
          (∑ i : Fin d, ∑ j : Fin d,
            (θ t ω - θStar).ofLp i * (θ t ω).ofLp j * uMatCoord π A_fn Z i j t ω) +
          ∑ i : Fin d, (θ t ω - θStar).ofLp i * uVecCoord π b_fn Z i t ω := by
        dsimp [M]; rw [saNoiseTerm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp only [dotProduct, PiLp.add_apply, PiLp.sub_apply]
        have hmulV : ∀ i : Fin d, ((statMeanMatrix π A_fn - A_fn (Z t ω)).toEuclideanLin
            (θ t ω)).ofLp i = ∑ j : Fin d, uMatCoord π A_fn Z i j t ω * (θ t ω).ofLp j := fun i ↦ by
          change ((statMeanMatrix π A_fn - A_fn (Z t ω)).mulVec (θ t ω).ofLp) i = _
          simp [Matrix.mulVec, dotProduct, uMatCoord_apply]
        simp_rw [hmulV, uVecCoord_apply]
        have hsum_add : ∑ x : Fin d, ((∑ x_1 : Fin d, uMatCoord π A_fn Z x x_1 t ω *
            (θ t ω).ofLp x_1 + ((b_fn (Z t ω)).ofLp x - (statMeanVec π b_fn).ofLp x)) *
            ((θ t ω).ofLp x - θStar.ofLp x)) =
            (∑ x : Fin d, (∑ x_1 : Fin d, uMatCoord π A_fn Z x x_1 t ω * (θ t ω).ofLp x_1) *
              ((θ t ω).ofLp x - θStar.ofLp x)) +
            ∑ x : Fin d, ((b_fn (Z t ω)).ofLp x - (statMeanVec π b_fn).ofLp x) *
              ((θ t ω).ofLp x - θStar.ofLp x) := by
          simp_rw [add_mul]; exact Finset.sum_add_distrib
        rw [hsum_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [Pi.add_apply, md, hinner, ϕ, poissonPot_def, Fintype.sum_prod_type]
      have hlhs : stopInd θ θStar C t ω * (2 * αSeq t) *
          ((∑ x : Fin d, ∑ x_1 : Fin d,
              (θ t ω - θStar).ofLp x * (θ t ω).ofLp x_1 * uMatCoord π A_fn Z x x_1 t ω) +
            (∑ x : Fin d, (θ t ω - θStar).ofLp x * uVecCoord π b_fn Z x t ω) +
            ((∑ x : Fin d, ∑ x_1 : Fin d, (θ t ω - θStar).ofLp x * (θ t ω).ofLp x_1 *
                scalarPoisson P ℱ (uMatCoord π A_fn Z x x_1) (t + 1) ω) +
              (∑ x : Fin d, (θ t ω - θStar).ofLp x *
                scalarPoisson P ℱ (uVecCoord π b_fn Z x) (t + 1) ω)) -
            ((∑ x : Fin d, ∑ x_1 : Fin d, (θ t ω - θStar).ofLp x * (θ t ω).ofLp x_1 *
                scalarPoisson P ℱ (uMatCoord π A_fn Z x x_1) t ω) +
              (∑ x : Fin d, (θ t ω - θStar).ofLp x *
                scalarPoisson P ℱ (uVecCoord π b_fn Z x) t ω))) =
          (∑ x : Fin d, ∑ y : Fin d, cA (x, y) ω * xA (x, y) ω) +
            ∑ x : Fin d, cb x ω * xb x ω := by
        have hcA_mul : ∀ x y : Fin d, cA (x, y) ω * xA (x, y) ω =
            stopInd θ θStar C t ω * (2 * αSeq t) * ((θ t ω - θStar).ofLp x * (θ t ω).ofLp y *
              uMatCoord π A_fn Z x y t ω) +
            stopInd θ θStar C t ω * (2 * αSeq t) * ((θ t ω - θStar).ofLp x * (θ t ω).ofLp y *
              scalarPoisson P ℱ (uMatCoord π A_fn Z x y) (t + 1) ω) -
            stopInd θ θStar C t ω * (2 * αSeq t) * ((θ t ω - θStar).ofLp x * (θ t ω).ofLp y *
              scalarPoisson P ℱ (uMatCoord π A_fn Z x y) t ω) := fun x y ↦ by
          dsimp [cA, xA]; ring
        have hcb_mul : ∀ x : Fin d, cb x ω * xb x ω =
            stopInd θ θStar C t ω * (2 * αSeq t) * ((θ t ω - θStar).ofLp x *
              uVecCoord π b_fn Z x t ω) +
            stopInd θ θStar C t ω * (2 * αSeq t) * ((θ t ω - θStar).ofLp x *
              scalarPoisson P ℱ (uVecCoord π b_fn Z x) (t + 1) ω) -
            stopInd θ θStar C t ω * (2 * αSeq t) * ((θ t ω - θStar).ofLp x *
              scalarPoisson P ℱ (uVecCoord π b_fn Z x) t ω) := fun x ↦ by
          dsimp [cb, xb]; ring
        simp_rw [hcA_mul, hcb_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
      exact hlhs
    have hpull_zero : ∀ {c x : Ω → ℝ}, StronglyMeasurable[ℱ t] c →
        (∃ Mc : ℝ, ∀ ω, |c ω| ≤ Mc) → MemLp x 2 P → P[x | ℱ t] =ᵐ[P] 0 →
        Integrable (fun ω ↦ c ω * x ω) P ∧ P[fun ω ↦ c ω * x ω | ℱ t] =ᵐ[P] 0 := by
      intro c x hc_sm ⟨Mc, hMc⟩ hx_L2 hx0
      have hc_L2 : MemLp c 2 P := MemLp.of_bound (hc_sm.mono (ℱ.le t)).aestronglyMeasurable Mc
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hMc ω)
      have hcx_int : Integrable (c * x) P := hc_L2.integrable_mul hx_L2
      refine ⟨hcx_int, ?_⟩
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hc_sm hcx_int
        (hx_L2.integrable one_le_two), hx0] with ω hpull h0
      change P[c * x | ℱ t] ω = 0
      rw [hpull, Pi.mul_apply, h0]; simp
    have hc_θ : ∀ j : Fin d, StronglyMeasurable[ℱ t] fun ω ↦ (θ t ω).ofLp j := fun j ↦
      (EuclideanSpace.proj j).continuous.comp_stronglyMeasurable (hθ_sm t)
    have hcA_props : ∀ p : Fin d × Fin d,
        Integrable (fun ω ↦ cA p ω * xA p ω) P ∧ P[fun ω ↦ cA p ω * xA p ω | ℱ t] =ᵐ[P] 0 := by
      intro p
      have hcA_sm : StronglyMeasurable[ℱ t] (cA p) :=
        (((hI_sm t).mul stronglyMeasurable_const).mul
          ((hc_θ p.1).sub stronglyMeasurable_const)).mul (hc_θ p.2)
      have hcA_bdd : ∃ Mc : ℝ, ∀ ω, |cA p ω| ≤ Mc := by
        refine ⟨(2 * αSeq t) * √C * (√C + ‖θStar‖), fun ω ↦ ?_⟩
        by_cases hmem : ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
        · have hI1 : stopInd θ θStar C t ω = 1 := by
            rw [stopInd_apply]; exact Set.indicator_of_mem hmem _
          have hδ : ‖θ t ω - θStar‖ ≤ √C :=
            (Real.le_sqrt (norm_nonneg _) hC0).mpr
              (coe_add_one_le_saStoppingTime_iff.mp hmem t le_rfl)
          have h1 : |(θ t ω - θStar).ofLp p.1| ≤ √C := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ p.1).trans hδ
          have h2 : |(θ t ω).ofLp p.2| ≤ √C + ‖θStar‖ := by
            have hθn : ‖θ t ω‖ ≤ √C + ‖θStar‖ := by
              have h := norm_add_le (θ t ω - θStar) θStar
              rw [sub_add_cancel] at h; linarith
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ p.2).trans hθn
          dsimp [cA]
          rw [hI1, one_mul, abs_mul, abs_mul, abs_of_nonneg (by have := hα_nn t; positivity)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by have := hα_nn t; positivity)) h2
            (abs_nonneg _) (by have := hα_nn t; positivity)
        · have hI0 : stopInd θ θStar C t ω = 0 := by
            rw [stopInd_apply]; exact Set.indicator_of_notMem hmem _
          dsimp [cA]; rw [hI0, zero_mul, zero_mul, zero_mul, abs_zero]
          have := hα_nn t; positivity
      have huA_L2 : MemLp (uMatCoord π A_fn Z p.1 p.2 t) 2 P := by
        rw [funext (uMatCoord_apply π A_fn Z p.1 p.2 t)]
        exact MemLp.of_bound (measurable_const.sub
          ((hErg.measurable_A p.1 p.2).comp (hZ_mΩ t))).aestronglyMeasurable (2 * K₀)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            linarith [abs_sub (statMeanMatrix π A_fn p.1 p.2) (A_fn (Z t ω) p.1 p.2),
              (abs_apply_le_spectralNorm _ p.1 p.2).trans hA_mean,
              (abs_apply_le_spectralNorm _ p.1 p.2).trans (hAK (Z t ω))])
      have hxA_L2 : MemLp (xA p) 2 P :=
        (huA_L2.add (hpA p.1 p.2 (t + 1)).2.2.1).sub (hpA p.1 p.2 t).2.2.1
      have hxA_zero : P[xA p | ℱ t] =ᵐ[P] 0 := by
        have hsum_int := (huA_int p.1 p.2 t).add ((hpA p.1 p.2 (t + 1)).2.2.1.integrable one_le_two)
        have hΦt_int := (hpA p.1 p.2 t).2.2.1.integrable one_le_two
        have hself : P[scalarPoisson P ℱ (uMatCoord π A_fn Z p.1 p.2) t | ℱ t] =ᵐ[P]
            scalarPoisson P ℱ (uMatCoord π A_fn Z p.1 p.2) t :=
          Filter.Eventually.of_forall (fun ω ↦
            congrFun (condExp_of_stronglyMeasurable (ℱ.le t) (hpA p.1 p.2 t).1 hΦt_int) ω)
        have hxA_fn : xA p =
            (uMatCoord π A_fn Z p.1 p.2 t +
              scalarPoisson P ℱ (uMatCoord π A_fn Z p.1 p.2) (t + 1)) -
              scalarPoisson P ℱ (uMatCoord π A_fn Z p.1 p.2) t := rfl
        rw [hxA_fn]
        filter_upwards [condExp_sub hsum_int hΦt_int (ℱ t), (hpA p.1 p.2 t).2.2.2,
          hself] with ω hsub hpoiss hselfω
        rw [hsub, Pi.sub_apply]
        change P[fun ω' ↦ uMatCoord π A_fn Z p.1 p.2 t ω' +
          scalarPoisson P ℱ (uMatCoord π A_fn Z p.1 p.2) (t + 1) ω' | ℱ t] ω -
          P[scalarPoisson P ℱ (uMatCoord π A_fn Z p.1 p.2) t | ℱ t] ω = 0
        rw [hpoiss, hselfω, sub_self]
      exact hpull_zero hcA_sm hcA_bdd hxA_L2 hxA_zero
    have hcb_props : ∀ i : Fin d,
        Integrable (fun ω ↦ cb i ω * xb i ω) P ∧ P[fun ω ↦ cb i ω * xb i ω | ℱ t] =ᵐ[P] 0 := by
      intro i
      have hcb_sm : StronglyMeasurable[ℱ t] (cb i) :=
        ((hI_sm t).mul stronglyMeasurable_const).mul ((hc_θ i).sub stronglyMeasurable_const)
      have hcb_bdd : ∃ Mc : ℝ, ∀ ω, |cb i ω| ≤ Mc := by
        refine ⟨(2 * αSeq t) * √C, fun ω ↦ ?_⟩
        by_cases hmem : ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω
        · have hI1 : stopInd θ θStar C t ω = 1 := by
            rw [stopInd_apply]; exact Set.indicator_of_mem hmem _
          have hδ : ‖θ t ω - θStar‖ ≤ √C :=
            (Real.le_sqrt (norm_nonneg _) hC0).mpr
              (coe_add_one_le_saStoppingTime_iff.mp hmem t le_rfl)
          have h1 : |(θ t ω - θStar).ofLp i| ≤ √C := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ i).trans hδ
          dsimp [cb]; rw [hI1, one_mul, abs_mul, abs_of_nonneg (by have := hα_nn t; positivity)]
          exact mul_le_mul_of_nonneg_left h1 (by have := hα_nn t; positivity)
        · have hI0 : stopInd θ θStar C t ω = 0 := by
            rw [stopInd_apply]; exact Set.indicator_of_notMem hmem _
          dsimp [cb]; rw [hI0, zero_mul, zero_mul, abs_zero]
          have := hα_nn t; positivity
      have hub_L2 : MemLp (uVecCoord π b_fn Z i t) 2 P := by
        rw [funext (uVecCoord_apply π b_fn Z i t)]
        exact MemLp.of_bound (((hErg.measurable_b i).comp (hZ_mΩ t)).sub
          measurable_const).aestronglyMeasurable (2 * K₀)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            have h1 : |(b_fn (Z t ω)).ofLp i| ≤ K₀ := by
              simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ i).trans (hbK (Z t ω))
            have h2 : |(statMeanVec π b_fn).ofLp i| ≤ K₀ := by
              simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ i).trans hb_mean
            linarith [abs_sub ((b_fn (Z t ω)).ofLp i) ((statMeanVec π b_fn).ofLp i)])
      have hxb_L2 : MemLp (xb i) 2 P :=
        (hub_L2.add (hpb i (t + 1)).2.2.1).sub (hpb i t).2.2.1
      have hxb_zero : P[xb i | ℱ t] =ᵐ[P] 0 := by
        have hsum_int := (hub_int i t).add ((hpb i (t + 1)).2.2.1.integrable one_le_two)
        have hΦt_int := (hpb i t).2.2.1.integrable one_le_two
        have hself : P[scalarPoisson P ℱ (uVecCoord π b_fn Z i) t | ℱ t] =ᵐ[P]
            scalarPoisson P ℱ (uVecCoord π b_fn Z i) t :=
          Filter.Eventually.of_forall (fun ω ↦
            congrFun (condExp_of_stronglyMeasurable (ℱ.le t) (hpb i t).1 hΦt_int) ω)
        have hxb_fn : xb i =
            (uVecCoord π b_fn Z i t + scalarPoisson P ℱ (uVecCoord π b_fn Z i) (t + 1)) -
              scalarPoisson P ℱ (uVecCoord π b_fn Z i) t := rfl
        rw [hxb_fn]
        filter_upwards [condExp_sub hsum_int hΦt_int (ℱ t), (hpb i t).2.2.2,
          hself] with ω hsub hpoiss hselfω
        rw [hsub, Pi.sub_apply]
        change P[fun ω' ↦ uVecCoord π b_fn Z i t ω' +
          scalarPoisson P ℱ (uVecCoord π b_fn Z i) (t + 1) ω' | ℱ t] ω -
          P[scalarPoisson P ℱ (uVecCoord π b_fn Z i) t | ℱ t] ω = 0
        rw [hpoiss, hselfω, sub_self]
      exact hpull_zero hcb_sm hcb_bdd hxb_L2 hxb_zero
    rw [hmd_eq]
    have hsumA_int : Integrable (fun ω ↦ ∑ p : Fin d × Fin d, cA p ω * xA p ω) P :=
      integrable_finsetSum Finset.univ fun p _ ↦ (hcA_props p).1
    have hsumB_int : Integrable (fun ω ↦ ∑ i : Fin d, cb i ω * xb i ω) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hcb_props i).1
    filter_upwards [condExp_add hsumA_int hsumB_int (ℱ t),
      condExp_finsetSum_ae_eq_zero Finset.univ (fun p _ ↦ (hcA_props p).1)
        (fun p _ ↦ (hcA_props p).2),
      condExp_finsetSum_ae_eq_zero Finset.univ (fun i _ ↦ (hcb_props i).1)
        (fun i _ ↦ (hcb_props i).2)] with ω hadd h0A h0B
    simp [hadd, h0A, h0B]
  have hM_ge : 2 * Cφ ^ 2 * BG ≤ M_sq := by
    rw [hM_sq_def]
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith [sq_nonneg Cφ] : 2 * Cφ ^ 2 ≤ 72 * Cφ ^ 2) hBG0
    exact h1.trans_eq (by ring)
  refine ⟨isMartingaleDifference_iff.mpr
    ⟨hmd_sm, fun t ↦ (hmd_L2 t).1.integrable one_le_two, hmd_zero⟩,
    fun t ↦ (hmd_L2 t).1, fun t ↦ (hmd_L2 t).2, hm1, hm2, hm3,
    fun t ↦ (hb1 t).1.integrable_sq, fun t ↦ (hb2 t).1.integrable_sq,
    fun t ↦ (hb3 t).1.integrable_sq,
    fun t ↦ (hb1 t).2.trans (mul_le_mul_of_nonneg_right hM_ge (by positivity)),
    fun t ↦ (hb2 t).2.trans (mul_le_mul_of_nonneg_right hM_ge (by positivity)),
    fun t ↦ (hb3 t).2.trans ?_⟩
  have h1 : 2 * (αSeq t * Cφ) ^ 2 ≤ αSeq t ^ 2 * (72 * Cφ ^ 2) := by
    have hle : 2 * Cφ ^ 2 ≤ 72 * Cφ ^ 2 := by linarith [sq_nonneg Cφ]
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg (αSeq t))).trans_eq' (by ring)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hBG0)
    (by positivity : 0 ≤ 1 + C ^ 2)).trans_eq (by rw [hM_sq_def]; ring)

end NonMarkovPoissonDecomp

end Papers.arxiv_2601_00151
