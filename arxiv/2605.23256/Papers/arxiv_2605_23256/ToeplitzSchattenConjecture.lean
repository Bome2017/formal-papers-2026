module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.ToeplitzSchattenRadial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Open Schatten Conjecture, Section 3.3 Counterexample (`L561`), and Domain Witnesses

Formalization of the remaining items from Section 1 (`L102–103`) and Subsection 3.3 (`L561`) of
`Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`):

1. **Open Schatten conjecture (`L102–103`)**:
   - `SchattenToeplitzConjecture α p n` (`Prop` predicate, without axiomatization).
   - Unconditional `p = 1` resolution (`schattenToeplitzConjecture_one`) via Tonelli and
     `memSchatten_one_toeplitzMeasureOp_iff`.
   - Unconditional necessity (`memLp_measureReal_ball_forall_of_memSchatten`), unconditional radial
     equivalence (`memSchatten_toeplitzMeasureOp_iff_of_isOrthogonalInvariantMeasure_forall`), and
     conditional sufficiency assuming `SchattenToeplitzConjecture`.
2. **Section 3.3 `L561` erratum counterexample**:
   - At `n = 1, α = 10, p = 2`, the compactly supported radial indicator
     `ψ = (ball 0 1).indicator 1` gives `2 / (10 * π) * ∫ ψ^2 = 1 / 5`, whereas
     `‖T_ψ‖ ≥ (9 / 10) * π`, so `2 / ((α * π)^n) * ∫ ‖ψ‖^p < a_0(T_ψ)^p ≤ ∑' m, a_m(T_ψ)^p`
     (`exists_compactSupport_toeplitzSymbol_tsum_singularValue_gt`), demonstrating the missing
     `(α * π)^(n * (p - 1))` factor in `L561`.
3. **Intended-domain non-vacuity (`n = 2`, `α = 1`, `p = 2`)**:
   - Non-degenerate radial measure witness `symbolMeasure (fun z ↦ exp (-‖z‖^2))` with
     `IsOrthogonalInvariantMeasure`, `IsCarlesonMeasure`, `T_μ ∈ S_2`, `T_μ ≠ 0`, and
     `μ.real (ball · 1) ∈ L^2`.
   - Non-degenerate non-radial compact-support symbol witness `T_φ ∈ S_2` with `T_φ ≠ 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate InnerProduct

namespace Papers.arxiv_2605_23256

/-! ### 1. Open Schatten Conjecture (`L102–103`) and Conditional / Proved Cases -/

section OpenConjecture

/-- **Open Schatten-class conjecture for pluriharmonic Toeplitz operators (`L102–103`, `1 ≤ p`)**:
for a `2`-Carleson positive Borel measure `μ` on `ℂⁿ`, `T_μ ∈ S_p` if and only if
`a ↦ μ.real (ball a r)` belongs to `L^p(ℂⁿ, dA)` for every `r > 0`. -/
@[expose] def SchattenToeplitzConjecture (α p : ℝ) [Fact (0 < α)] (n : ℕ) : Prop :=
  1 ≤ p → ∀ (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ),
    (toeplitzMeasureOp α n μ hμ).MemSchatten p ↔
      ∀ r : ℝ, 0 < r → MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r))
        (ENNReal.ofReal p) volume

theorem schattenToeplitzConjecture_def (α p : ℝ) [Fact (0 < α)] (n : ℕ) :
    SchattenToeplitzConjecture α p n ↔
      1 ≤ p → ∀ (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ),
        (toeplitzMeasureOp α n μ hμ).MemSchatten p ↔
          ∀ r : ℝ, 0 < r → MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r))
            (ENNReal.ofReal p) volume :=
  Iff.rfl

@[simp] theorem schattenToeplitzConjecture_iff (α p : ℝ) [Fact (0 < α)] (n : ℕ) :
    SchattenToeplitzConjecture α p n ↔
      1 ≤ p → ∀ (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ),
        (toeplitzMeasureOp α n μ hμ).MemSchatten p ↔
          ∀ r : ℝ, 0 < r → MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r))
            (ENNReal.ofReal p) volume :=
  Iff.rfl

/-- Unconditional necessity direction (`L584–597`, `1 ≤ p`): for every `2`-Carleson measure `μ`,
`T_μ ∈ S_p` implies `a ↦ μ.real (ball a r) ∈ L^p(ℂⁿ, dA)` for all `r > 0`. -/
theorem memLp_measureReal_ball_forall_of_memSchatten {α p : ℝ} [Fact (0 < α)] {n : ℕ}
    (hp : 1 ≤ p) {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    (hT : (toeplitzMeasureOp α n μ hμ).MemSchatten p) :
    ∀ r : ℝ, 0 < r →
      MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r)) (ENNReal.ofReal p) volume :=
  fun _ hr ↦ memLp_measureReal_ball_of_memSchatten hp hr hμ hT

/-- Unconditional radial equivalence (`L584–618`, `1 ≤ p`): for an orthogonal-invariant
`2`-Carleson measure `μ`, `T_μ ∈ S_p` iff `a ↦ μ.real (ball a r) ∈ L^p(ℂⁿ, dA)` for all `r > 0`. -/
theorem memSchatten_toeplitzMeasureOp_iff_of_isOrthogonalInvariantMeasure_forall
    {α p : ℝ} [Fact (0 < α)] {n : ℕ} (hp : 1 ≤ p) {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ : IsCarlesonMeasure α 2 n μ) (hμ_orth : IsOrthogonalInvariantMeasure μ) :
    (toeplitzMeasureOp α n μ hμ).MemSchatten p ↔
      ∀ r : ℝ, 0 < r → MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r))
        (ENNReal.ofReal p) volume :=
  ⟨fun hT _ hr ↦ memLp_measureReal_ball_of_memSchatten hp hr hμ hT,
    fun hm ↦ memSchatten_toeplitzMeasureOp_of_isOrthogonalInvariantMeasure hp one_pos hμ hμ_orth
      (hm 1 one_pos)⟩

/-- Unconditional proof of `SchattenToeplitzConjecture α 1 n` for all `α > 0` and `n : ℕ`. -/
theorem schattenToeplitzConjecture_one (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) :
    SchattenToeplitzConjecture α 1 n := by
  intro _ μ hμ
  have : IsFiniteMeasureOnCompacts μ := hμ.isFiniteMeasureOnCompacts hα.out two_pos
  have : IsLocallyFiniteMeasure μ := inferInstance
  refine ⟨fun hT _ hr ↦ memLp_measureReal_ball_of_memSchatten le_rfl hr hμ hT, fun hm ↦ ?_⟩
  rw [memSchatten_one_toeplitzMeasureOp_iff]
  have hm1 := hm 1 one_pos
  have hint1 : Integrable (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a 1)) volume :=
    memLp_one_iff_integrable.mp (by simpa [ENNReal.ofReal_one] using hm1)
  have hlint_lt : ∫⁻ a : EuclideanSpace ℂ (Fin n), μ (ball a 1) < ⊤ := by
    have heq : (fun a : EuclideanSpace ℂ (Fin n) ↦ μ (ball a 1)) =
        fun a ↦ ‖μ.real (ball a 1)‖ₑ := funext fun a ↦ by
      have hfin : μ (ball a 1) ≠ ⊤ :=
        ((measure_mono ball_subset_closedBall).trans_lt
          (isCompact_closedBall a 1).measure_lt_top).ne
      rw [← ofReal_norm, Real.norm_of_nonneg measureReal_nonneg, ofReal_measureReal hfin]
    rw [heq]
    exact hint1.hasFiniteIntegral
  let S : Set (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) := {q | dist q.2 q.1 < 1}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  let F : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    S.indicator (fun _ ↦ 1)
  have hF_meas : Measurable F := measurable_const.indicator hS
  have htonelli : ∫⁻ a : EuclideanSpace ℂ (Fin n), μ (ball a 1) =
      volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) * μ univ := by
    have hlhs : ∫⁻ a : EuclideanSpace ℂ (Fin n), μ (ball a 1) =
        ∫⁻ a, ∫⁻ w, F (a, w) ∂μ := lintegral_congr fun a ↦ by
      have hcol : (fun w ↦ F (a, w)) = (ball a 1).indicator (fun _ ↦ 1) := by
        ext w; by_cases hw : dist w a < 1 <;> simp [F, S, mem_ball, hw]
      rw [hcol, lintegral_indicator measurableSet_ball, lintegral_one, Measure.restrict_apply_univ]
    have hrhs : ∫⁻ w, (∫⁻ a, F (a, w)) ∂μ =
        volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) * μ univ := by
      have hinner : ∀ w : EuclideanSpace ℂ (Fin n),
          ∫⁻ a, F (a, w) = volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun w ↦ by
        have hrow : (fun a ↦ F (a, w)) = (ball w 1).indicator (fun _ ↦ 1) := by
          ext a
          by_cases haw : dist a w < 1
          · have hwa : dist w a < 1 := by rwa [dist_comm]
            simp [F, S, mem_ball, haw, hwa]
          · have hwa : ¬ dist w a < 1 := by rwa [dist_comm]
            simp [F, S, mem_ball, haw, hwa]
        have hvol_w : volume (ball w 1) = volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
          have hpre : (fun z : EuclideanSpace ℂ (Fin n) ↦ w + z) ⁻¹' ball w 1 = ball 0 1 := by
            ext z; simp [mem_ball]
          rw [← hpre, ((measurePreserving_add_left volume w).measure_preimage_emb
            (MeasurableEquiv.addLeft w).measurableEmbedding (ball w 1)).symm]
        rw [hrow, lintegral_indicator measurableSet_ball, lintegral_one,
          Measure.restrict_apply_univ, hvol_w]
      simp_rw [hinner, lintegral_const]
    rw [hlhs, lintegral_lintegral_swap (f := fun a w ↦ F (a, w)) hF_meas.aemeasurable, hrhs]
  rw [htonelli] at hlint_lt
  have hvol_pos : volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 one_pos).ne'
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.mul_top hvol_pos] at hlint_lt
  exact lt_irrefl ⊤ hlint_lt

/-- Conditional Schatten sufficiency from `SchattenToeplitzConjecture α p n` (`L102–103`). -/
theorem memSchatten_toeplitzMeasureOp_of_conjecture {α p : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (hp : 1 ≤ p) (hconj : SchattenToeplitzConjecture α p n)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hm : ∀ r : ℝ, 0 < r → MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r))
      (ENNReal.ofReal p) volume) :
    ∃ hμ : IsCarlesonMeasure α 2 n μ, (toeplitzMeasureOp α n μ hμ).MemSchatten p :=
  let hμ := isCarlesonMeasure_of_memLp_ball hα.out hp one_pos (hm 1 one_pos)
  ⟨hμ, (hconj hp μ hμ).mpr hm⟩

end OpenConjecture

/-! ### 2. Section 3.3 `L561` Counterexample Without the `(α * π)^(n * (p - 1))` Factor -/

section Section33Erratum

private lemma volume_ball_zero_one_fin1 :
    (volume : Measure (EuclideanSpace ℂ (Fin 1)))
      (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) = ENNReal.ofReal Real.pi := by
  have : Nontrivial (EuclideanSpace ℂ (Fin 1)) := ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) h
    simp at h0⟩⟩
  have hk := InnerProductSpace.volume_ball_of_dim_even (k := 1)
    (finrank_real_euclideanSpace_complex 1) (0 : EuclideanSpace ℂ (Fin 1)) 1
  simpa using hk

private lemma volumeReal_ball_zero_one_fin1 :
    (volume : Measure (EuclideanSpace ℂ (Fin 1))).real
      (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) = Real.pi := by
  rw [measureReal_def, volume_ball_zero_one_fin1, ENNReal.toReal_ofReal Real.pi_pos.le]

private lemma normPluriharmonicKernel_zero_apply (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (w : EuclideanSpace ℂ (Fin n)) :
    normPluriharmonicKernel α n (0 : EuclideanSpace ℂ (Fin n)) w = 1 := by
  have h0_norm : ‖pluriharmonicKernel α n (0 : EuclideanSpace ℂ (Fin n))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_pluriharmonicKernel_sq]; norm_num
  rw [normPluriharmonicKernel_def, h0_norm, inv_one, one_smul, pluriharmonicKernel_apply]
  simp

/-- **Counterexample to the unscaled `L561` bound for `p > 1`**: for `n = 1`, `α = 10`, `p = 2`,
the nonnegative compactly supported symbol `ψ = (ball 0 1).indicator 1 ∈ L^2(ℂ, dA)` satisfies
`2 / ((10 * π)^1) * ∫ ‖ψ‖^2 dA < a_0(T_ψ)^2 ≤ ∑' m, a_m(T_ψ)^2`
(whereas the corrected bound `tsum_singularValue_rpow_toeplitzSymbol_le` in `ToeplitzSchatten.lean`
carries the factor `(10 * π)^(1 * (2 - 1)) = 10 * π`). -/
theorem exists_compactSupport_toeplitzSymbol_tsum_singularValue_gt :
    let : Fact (0 < (10 : ℝ)) := ⟨by norm_num⟩
    ∃ (ψ : EuclideanSpace ℂ (Fin 1) → ℝ),
      (∀ w, 0 ≤ ψ w) ∧ HasCompactSupport ψ ∧
      ∃ (hψ : MemLp ψ (ENNReal.ofReal 2) volume),
        2 / ((10 * Real.pi) ^ (1 : ℕ)) * ∫ w, ‖ψ w‖ ^ (2 : ℝ) <
          ((toeplitzMeasureOp 10 1 (symbolMeasure ψ)
            (isCarlesonMeasure_symbolMeasure_of_memLp (by norm_num) (by norm_num) (by norm_num)
              hψ)).singularValue 0 : ℝ) ^ (2 : ℝ) ∧
        2 / ((10 * Real.pi) ^ (1 : ℕ)) * ∫ w, ‖ψ w‖ ^ (2 : ℝ) <
          ∑' m : ℕ, ((toeplitzMeasureOp 10 1 (symbolMeasure ψ)
            (isCarlesonMeasure_symbolMeasure_of_memLp (by norm_num) (by norm_num) (by norm_num)
              hψ)).singularValue m : ℝ) ^ (2 : ℝ) := by
  let : Fact (0 < (10 : ℝ)) := ⟨by norm_num⟩
  let ψ : EuclideanSpace ℂ (Fin 1) → ℝ := (ball (0 : EuclideanSpace ℂ (Fin 1)) 1).indicator 1
  have hψ_nn : ∀ w, 0 ≤ ψ w := fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hψ_meas : Measurable ψ := measurable_const.indicator measurableSet_ball
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw ↦
      ball_subset_closedBall (by_contra fun hnot ↦ hw (Set.indicator_of_notMem hnot 1))
  have hψ_lp : MemLp ψ (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, MemLp,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
        hψ_meas.aestronglyMeasurable]
    have hpt : (fun w : EuclideanSpace ℂ (Fin 1) ↦ ‖ψ w‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        (ball (0 : EuclideanSpace ℂ (Fin 1)) 1).indicator fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun w ↦ by by_cases hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) 1 <;> simp [ψ, hw]
    rw [hpt, lintegral_indicator measurableSet_ball, lintegral_one, Measure.restrict_apply_univ,
      volume_ball_zero_one_fin1]
    exact ENNReal.ofReal_lt_top
  have hψ_int : ∫ w, ‖ψ w‖ ^ (2 : ℝ) = Real.pi := by
    have hpt : (fun w : EuclideanSpace ℂ (Fin 1) ↦ ‖ψ w‖ ^ (2 : ℝ)) =
        (ball (0 : EuclideanSpace ℂ (Fin 1)) 1).indicator fun _ ↦ (1 : ℝ) := funext fun w ↦ by
      by_cases hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) 1 <;> simp [ψ, hw]
    rw [hpt, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      volumeReal_ball_zero_one_fin1]
  have hcar := isCarlesonMeasure_symbolMeasure_of_memLp (α := 10) (q := 2) (p := 2)
    (by norm_num) (by norm_num) (by norm_num) hψ_lp
  set T := toeplitzMeasureOp 10 1 (symbolMeasure ψ) hcar
  have hS := memSchatten_toeplitzSymbol_of_nonneg (α := 10) (by norm_num : (1 : ℝ) ≤ 2)
    hψ_nn hψ_lp
  let u : PluriharmonicFock 10 1 := normPluriharmonicKernel 10 1 0
  have hu_norm : ‖u‖ = 1 := norm_normPluriharmonicKernel 10 1 0
  have hu_val : ∀ w, u w = 1 := normPluriharmonicKernel_zero_apply 10 1
  obtain ⟨hint_exp, hinner_eq⟩ := integral_symbolMeasure_eq hψ_lp hψ_nn
    (integrable_conj_mul_exp_of_isCarleson hcar u u)
  have hinner_real : ⟪u, T u⟫_ℂ =
      ((∫ w, ψ w * Real.exp (-‖w‖ ^ 2 / 10) : ℝ) : ℂ) := by
    rw [inner_toeplitzMeasureOp, hinner_eq, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only; rw [hu_val w, map_one, one_mul, one_mul, Complex.real_smul]; push_cast; ring)
  have hexp_low : (9 / 10 : ℝ) * Real.pi ≤ ∫ w, ψ w * Real.exp (-‖w‖ ^ 2 / 10) := by
    have hpt_int : (fun w : EuclideanSpace ℂ (Fin 1) ↦ ψ w * Real.exp (-‖w‖ ^ 2 / 10)) =
        (ball (0 : EuclideanSpace ℂ (Fin 1)) 1).indicator fun w ↦ Real.exp (-‖w‖ ^ 2 / 10) := by
      ext w; by_cases hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) 1 <;> simp [ψ, hw]
    have hint_ball : IntegrableOn (fun w : EuclideanSpace ℂ (Fin 1) ↦ Real.exp (-‖w‖ ^ 2 / 10))
        (ball 0 1) volume :=
      ((by fun_prop : Continuous fun w : EuclideanSpace ℂ (Fin 1) ↦
        Real.exp (-‖w‖ ^ 2 / 10)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hfin_ball : (volume : Measure (EuclideanSpace ℂ (Fin 1))) (ball 0 1) ≠ ⊤ := by
      rw [volume_ball_zero_one_fin1]; exact ENNReal.ofReal_ne_top
    rw [hpt_int, integral_indicator measurableSet_ball]
    calc (9 / 10 : ℝ) * Real.pi
        = ∫ _ in ball (0 : EuclideanSpace ℂ (Fin 1)) 1, (9 / 10 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, volumeReal_ball_zero_one_fin1, mul_comm]
      _ ≤ ∫ w in ball (0 : EuclideanSpace ℂ (Fin 1)) 1, Real.exp (-‖w‖ ^ 2 / 10) := by
            refine setIntegral_mono_on (integrableOn_const hfin_ball) hint_ball measurableSet_ball
              fun w hw ↦ ?_
            have hw1 : ‖w‖ ^ 2 ≤ 1 := by
              have hw' : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
              nlinarith [norm_nonneg w]
            have hlin : (-1 / 10 : ℝ) + 1 ≤ Real.exp (-1 / 10) := Real.add_one_le_exp (-1 / 10)
            have hexp : Real.exp (-1 / 10 : ℝ) ≤ Real.exp (-‖w‖ ^ 2 / 10) :=
              Real.exp_le_exp.mpr (by linarith)
            linarith
  have hnorm_low : (9 / 10 : ℝ) * Real.pi ≤ (T.singularValue 0 : ℝ) := by
    have hle_op : ‖⟪u, T u⟫_ℂ‖ ≤ ‖T‖ := by
      calc ‖⟪u, T u⟫_ℂ‖ ≤ ‖u‖ * ‖T u‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := by gcongr; exact T.le_opNorm u
        _ = ‖T‖ := by rw [hu_norm]; ring
    have hnorm_inner : ‖⟪u, T u⟫_ℂ‖ = ∫ w, ψ w * Real.exp (-‖w‖ ^ 2 / 10) := by
      rw [hinner_real, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun w ↦ mul_nonneg (hψ_nn w) (Real.exp_nonneg _))]
    have hsv0 : (T.singularValue 0 : ℝ) = ‖T‖ := by
      rw [T.singularValue_zero, coe_nnNorm]
    rw [hsv0]
    exact hexp_low.trans (hnorm_inner ▸ hle_op)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hgap : 2 / ((10 * Real.pi) ^ (1 : ℕ)) * ∫ w, ‖ψ w‖ ^ (2 : ℝ) <
      (T.singularValue 0 : ℝ) ^ (2 : ℝ) := by
    rw [hψ_int, pow_one,
      show 2 / (10 * Real.pi) * Real.pi = 1 / 5 by field_simp [Real.pi_pos.ne']; ring,
      Real.rpow_two]
    have hs1 : (9 / 10 : ℝ) * 3 < (T.singularValue 0 : ℝ) := by linarith
    nlinarith
  refine ⟨ψ, hψ_nn, hψ_supp, hψ_lp, hgap, hgap.trans_le ?_⟩
  exact hS.summable.le_tsum 0 fun m _ ↦ Real.rpow_nonneg (T.singularValue m).coe_nonneg 2

end Section33Erratum

/-! ### 3. Intended-Domain Witnesses (`n = 2`, `α = 1`, `p = 2`) -/

section DomainWitnesses

/-- Positive non-degenerate radial measure witness on `ℂ²` (`n = 2, α = 1, p = 2`):
`μ = exp (-‖z‖²) dA` is orthogonal-invariant, `2`-Carleson, has `μ.real (ball · 1) ∈ L^2(dA)`,
and defines a nonzero Schatten `S_2` Toeplitz operator `T_μ`. -/
theorem exists_nontrivial_radial_memSchatten_dim2 :
    let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    ∃ (μ : Measure (EuclideanSpace ℂ (Fin 2))) (hμ : IsCarlesonMeasure 1 2 2 μ),
      IsOrthogonalInvariantMeasure μ ∧
      MemLp (fun a : EuclideanSpace ℂ (Fin 2) ↦ μ.real (ball a 1)) (ENNReal.ofReal 2) volume ∧
      (toeplitzMeasureOp 1 2 μ hμ).MemSchatten 2 ∧
      toeplitzMeasureOp 1 2 μ hμ ≠ 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let ψ : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2)
  let μ := symbolMeasure ψ
  have hψ_nn : ∀ z, 0 ≤ ψ z := fun z ↦ (Real.exp_pos _).le
  have hψ_lp : MemLp ψ (ENNReal.ofReal 2) volume := by
    have hcont : Continuous ψ := by dsimp [ψ]; fun_prop
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, MemLp,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
        hcont.aestronglyMeasurable]
    have hpt : (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖ψ z‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        fun z ↦ ENNReal.ofReal (Real.exp (-2 * ‖z‖ ^ 2)) := funext fun z ↦ by
      dsimp [ψ]
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
      congr 2; ring
    have hint : Integrable (fun z : EuclideanSpace ℂ (Fin 2) ↦ Real.exp (-2 * ‖z‖ ^ 2)) volume := by
      have : Fact (0 < (1 / 4 : ℝ)) := ⟨by norm_num⟩
      have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
      have hg := (integrable_gaussianMeasure_iff (α := 1 / 4) (by norm_num) one_pos 2
        (f := fun _ : EuclideanSpace ℂ (Fin 2) ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
      refine hg.congr (ae_of_all _ fun z ↦ ?_)
      simp only [smul_eq_mul, mul_one]; congr 1; ring
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hμ_orth : IsOrthogonalInvariantMeasure μ := by
    dsimp only [μ]; rw [symbolMeasure_def]
    exact (isOrthogonalInvariantMeasure_of_isAddHaarMeasure volume).withDensity_norm
      (fun t ↦ ENNReal.ofReal (Real.exp (-t ^ 2)))
  have hμ := isCarlesonMeasure_symbolMeasure_of_memLp (α := 1) (q := 2) (p := 2)
    one_pos (by norm_num) (by norm_num) hψ_lp
  have hS : (toeplitzMeasureOp 1 2 μ hμ).MemSchatten 2 :=
    memSchatten_toeplitzSymbol_of_nonneg (α := 1) (by norm_num : (1 : ℝ) ≤ 2) hψ_nn hψ_lp
  have hm := memLp_measureReal_ball_of_memSchatten (by norm_num : (1 : ℝ) ≤ 2) one_pos hμ hS
  have hne : toeplitzMeasureOp 1 2 μ hμ ≠ 0 := by
    intro h0
    let u := normPluriharmonicKernel 1 2 (0 : EuclideanSpace ℂ (Fin 2))
    have hre := re_inner_self_toeplitzMeasureOp μ hμ u
    rw [h0, zero_apply, inner_zero_right, Complex.zero_re] at hre
    obtain ⟨hint_vol, hint_eq⟩ := integral_symbolMeasure_eq hψ_lp hψ_nn
      (integrable_conj_mul_exp_of_isCarleson hμ u u)
    have hu_val : ∀ w, u w = 1 := normPluriharmonicKernel_zero_apply 1 2
    have hint_pos : 0 < ∫ w, ‖u w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / 1) ∂μ := by
      have hm_r : ∫ w, ‖u w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / 1) ∂μ =
          ∫ w : EuclideanSpace ℂ (Fin 2), Real.exp (-2 * ‖w‖ ^ 2) := by
        have hc_eq : ((∫ w, ‖u w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / 1) ∂μ : ℝ) : ℂ) =
            ((∫ w : EuclideanSpace ℂ (Fin 2), Real.exp (-2 * ‖w‖ ^ 2) : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal, ← integral_complex_ofReal]
          have hc1 := inner_toeplitzMeasureOp μ hμ u u
          have hc2 : ⟪u, toeplitzMeasureOp 1 2 μ hμ u⟫_ℂ =
              ∫ w, ((‖u w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / 1) : ℝ) : ℂ) ∂μ := by
            rw [hc1]; exact integral_congr_ae (ae_of_all _ fun w ↦ by
              dsimp only; rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul])
          rw [← hc2, hc1, hint_eq]
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only [ψ]
          rw [hu_val w, map_one, one_mul, one_mul, Complex.real_smul, ← Complex.ofReal_mul,
            ← Real.exp_add]
          congr 2; ring
        exact Complex.ofReal_injective hc_eq
      rw [hm_r]
      have hint_exp : Integrable (fun w : EuclideanSpace ℂ (Fin 2) ↦ Real.exp (-2 * ‖w‖ ^ 2))
          volume := by
        have : Fact (0 < (1 / 4 : ℝ)) := ⟨by norm_num⟩
        have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
        have hg := (integrable_gaussianMeasure_iff (α := 1 / 4) (by norm_num) one_pos 2
          (f := fun _ : EuclideanSpace ℂ (Fin 2) ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
        refine hg.congr (ae_of_all _ fun z ↦ ?_)
        simp only [smul_eq_mul, mul_one]; congr 1; ring
      exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : EuclideanSpace ℂ (Fin 2)))
        (by fun_prop) hint_exp (fun _ ↦ (Real.exp_pos _).le) (by simp)
    linarith
  exact ⟨μ, hμ, hμ_orth, hm, hS, hne⟩

/-- Positive non-degenerate non-radial compact-support symbol witness on `ℂ²` (`n = 2, α = 1`,
`p = 2`). -/
theorem exists_nontrivial_nonradial_functionSymbol_memSchatten_dim2 :
    let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    ∃ (φ : EuclideanSpace ℂ (Fin 2) → ℂ) (hφ : MemLp φ (ENNReal.ofReal 2) volume),
      (toeplitzFunctionOp 1 2 (by norm_num : (1 : ℝ) ≤ 2) φ hφ).MemSchatten 2 ∧
      toeplitzFunctionOp 1 2 (by norm_num : (1 : ℝ) ≤ 2) φ hφ ≠ 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let center : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let ψ : EuclideanSpace ℂ (Fin 2) → ℝ := (ball center 1).indicator 1
  let φ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ (ψ z : ℂ)
  have hφ_lp : MemLp φ (ENNReal.ofReal 2) volume := by
    have hm : Measurable φ := Complex.continuous_ofReal.measurable.comp
      (measurable_const.indicator measurableSet_ball)
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, MemLp,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
        hm.aestronglyMeasurable]
    have hpt : (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖φ z‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        (ball center 1).indicator fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun z ↦ by by_cases hz : z ∈ ball center 1 <;> simp [φ, ψ, hz]
    have hfin : (volume : Measure (EuclideanSpace ℂ (Fin 2))) (ball center 1) < ⊤ :=
      (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall center 1).measure_lt_top
    rw [hpt, lintegral_indicator measurableSet_ball, lintegral_one, Measure.restrict_apply_univ]
    exact hfin
  have hS := memSchatten_toeplitzFunctionOp 1 (by norm_num : (1 : ℝ) ≤ 2) φ hφ_lp
  have hne : toeplitzFunctionOp 1 2 (by norm_num : (1 : ℝ) ≤ 2) φ hφ_lp ≠ 0 := by
    intro h0
    let u := normPluriharmonicKernel 1 2 (0 : EuclideanSpace ℂ (Fin 2))
    have hinner := congrArg (fun T : PluriharmonicFock 1 2 →L[ℂ] PluriharmonicFock 1 2 ↦
      (⟪u, T u⟫_ℂ).re) h0
    rw [zero_apply, inner_zero_right, Complex.zero_re,
      inner_toeplitzFunctionOp] at hinner
    have hu_val : ∀ w, u w = 1 := normPluriharmonicKernel_zero_apply 1 2
    have hre_int : (∫ w, conj (u w) * u w * φ w * ((Real.exp (-‖w‖ ^ 2 / 1) : ℝ) : ℂ)).re =
        ∫ w in ball center 1, Real.exp (-‖w‖ ^ 2) := by
      have heq_fn : (fun w ↦ conj (u w) * u w * φ w * ((Real.exp (-‖w‖ ^ 2 / 1) : ℝ) : ℂ)) =
          fun w ↦ (((ball center 1).indicator (fun z ↦ Real.exp (-‖z‖ ^ 2)) w : ℝ) : ℂ) := by
        ext w
        rw [hu_val w, map_one, one_mul, one_mul]
        by_cases hw : w ∈ ball center 1 <;> simp [φ, ψ, hw]
      rw [heq_fn, integral_complex_ofReal, Complex.ofReal_re,
        integral_indicator measurableSet_ball]
    rw [hre_int] at hinner
    have hcont : Continuous fun w : EuclideanSpace ℂ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2) := by fun_prop
    have hint_ball : IntegrableOn (fun w : EuclideanSpace ℂ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2))
        (ball center 1) volume :=
      (hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall center 1)).mono_set ball_subset_closedBall
    have hpos : 0 < ∫ w in ball center 1, Real.exp (-‖w‖ ^ 2) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        hint_ball]
      have hsub : ball center 1 ⊆
          Function.support (fun w : EuclideanSpace ℂ (Fin 2) ↦ Real.exp (-‖w‖ ^ 2)) ∩
            ball center 1 := fun w hw ↦ ⟨(Real.exp_pos _).ne', hw⟩
      exact (Metric.measure_ball_pos volume center one_pos).trans_le (measure_mono hsub)
    linarith
  exact ⟨φ, hφ_lp, hS, hne⟩

end DomainWitnesses

end Papers.arxiv_2605_23256
