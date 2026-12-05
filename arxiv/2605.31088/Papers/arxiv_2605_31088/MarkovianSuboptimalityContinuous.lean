module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2605_31088.KineticLangevinSDE.PathLaw
public import Papers.arxiv_2605_31088.KineticLangevinSDE.QProcess
public import Papers.arxiv_2605_31088.KineticLangevinSDE.TransitionSemigroup
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Continuous-Time Markovian Couplings and Suboptimality

Continuous-time co-adapted Markovian couplings (`IsContinuousMarkovianCoupling`) and the
now-equals-forever property (`ContinuousNowEqualsForever`) for the quadratic kinetic Langevin
diffusion, explicit non-vacuity witnesses (independent and diagonal couplings), asymptotic lower
bounds in both the positive-stiffness ($\alpha > 0$) and free-particle ($\alpha = 0$) overdamped
regimes, Theorem 4.3, and the matching counterexample when $z = \tilde{z}$. All results are proved
under standard Lean axioms.

## Main declarations

* `indepStepCouplingKernel`, `syncStepCouplingKernel`: explicit independent and diagonal-sticky
  Markov coupling kernels for `kineticLangevinStepKernel`.
* `IsContinuousMarkovianCoupling`, `ContinuousNowEqualsForever`: Definition 4.1, with non-vacuity
  witnesses `isContinuousMarkovianCoupling_prod`,
  `isContinuousMarkovianCoupling_diagonalCoupling`, and
  `continuousNowEqualsForever_diagonalCoupling`.
* `continuous_markovian_coupling_lower_bound_pos`,
  `continuous_markovian_coupling_lower_bound_zero`: Lemma 4.8 in the $\alpha > 0$ and $\alpha = 0$
  regimes.
* `theorem_4_3_upper_bound`, `theorem_4_3_lower_bound`,
  `counterexample_theorem_4_3_same_initial`: Theorem 4.3 and counterexample for $z = \tilde{z}$.

## Source correspondence

* `Paper_BouRabeeCoxSchieven.tex`
  (`\label{sec: non-optimality Markovian couplings}`,
  `\label{subsec: Markovian suboptimality continuous quadratic}`):
  Definition 4.1, Theorem 4.3 (`\label{thm: Markovian couplings have the wrong asymptotic
  behavior}`), Lemma 4.8 (`\label{lemma: Markovian coupling asymptotic behavior}`).

## Formalization notes

In Theorem 4.3 (`\label{thm: Markovian couplings have the wrong asymptotic behavior}`), the second
sentence omits the hypothesis $z \ne \tilde{z}$; `counterexample_theorem_4_3_same_initial` shows
that the lower bound fails when $z = \tilde{z}$ under the diagonal coupling.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Matrix TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_31088

section SharedHelpers

/-- If $z \ne \tilde{z}$ have equal $Q$-projections ($P_Q z = P_Q \tilde{z}$) with $\gamma > 0$,
then their position difference $\tilde{x} - x$ is nonzero. -/
theorem qProj_eq_imp_posPart_sub_ne_zero {d : ℕ} {α γ : ℝ} (hγ : 0 < γ)
    {z zTilde : PhaseSpace d} (hz : z ≠ zTilde)
    (hq : (qProjMatrix d α γ).toEuclideanLin z = (qProjMatrix d α γ).toEuclideanLin zTilde) :
    posPart zTilde - posPart z ≠ 0 := by
  intro hpos
  have hx : posPart z = posPart zTilde := (sub_eq_zero.mp hpos).symm
  have hμ : lambdaMinus α γ ≠ 0 := (lambdaMinus_neg hγ).ne
  simp only [qProjMatrix_toEuclideanLin, hx] at hq
  have hv_smul : (lambdaMinus α γ)⁻¹ • velPart z = (lambdaMinus α γ)⁻¹ • velPart zTilde :=
    sub_right_inj.mp hq
  have hv : velPart z = velPart zTilde := by
    have h2 := congrArg (lambdaMinus α γ • ·) hv_smul
    simpa [smul_smul, mul_inv_cancel₀ hμ] using h2
  apply hz
  rw [← mkPhase_posPart_velPart z, ← mkPhase_posPart_velPart zTilde, hx, hv]

/-- Independent product coupling kernel of `kineticLangevinStepKernel d α γ r` with itself. -/
def indepStepCouplingKernel (d : ℕ) (α γ r : ℝ) :
    Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d) :=
  ((kineticLangevinStepKernel d α γ r).comap Prod.fst measurable_fst) ×ₖ
    ((kineticLangevinStepKernel d α γ r).comap Prod.snd measurable_snd)

theorem indepStepCouplingKernel_def (d : ℕ) (α γ r : ℝ) :
    indepStepCouplingKernel d α γ r =
      ((kineticLangevinStepKernel d α γ r).comap Prod.fst measurable_fst) ×ₖ
        ((kineticLangevinStepKernel d α γ r).comap Prod.snd measurable_snd) := by rfl

instance instIsMarkovKernelIndepStepCouplingKernel (d : ℕ) (α γ r : ℝ) :
    IsMarkovKernel (indepStepCouplingKernel d α γ r) := by
  rw [indepStepCouplingKernel_def]
  infer_instance

@[simp] theorem indepStepCouplingKernel_apply (d : ℕ) (α γ r : ℝ)
    (p : PhaseSpace d × PhaseSpace d) :
    indepStepCouplingKernel d α γ r p =
      (kineticLangevinStepKernel d α γ r p.1).prod (kineticLangevinStepKernel d α γ r p.2) := by
  rw [indepStepCouplingKernel_def, Kernel.prod_apply]
  simp [Kernel.comap_apply]

theorem isCoupling_indepStepCouplingKernel (d : ℕ) (α γ r : ℝ)
    (p : PhaseSpace d × PhaseSpace d) :
    IsCoupling (indepStepCouplingKernel d α γ r p)
      (kineticLangevinStepKernel d α γ r p.1)
      (kineticLangevinStepKernel d α γ r p.2) := by
  rw [indepStepCouplingKernel_apply]
  exact isCoupling_prod _ _

/-- Diagonal-sticky coupling kernel for `kineticLangevinStepKernel d α γ r`: couples diagonally
when starting from identical states $p_1 = p_2$, and independently when $p_1 \ne p_2$. -/
def syncStepCouplingKernel (d : ℕ) (α γ r : ℝ) :
    Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d) where
  toFun p :=
    if p.1 = p.2 then (kineticLangevinStepKernel d α γ r p.1).diagonalCoupling
    else (kineticLangevinStepKernel d α γ r p.1).prod (kineticLangevinStepKernel d α γ r p.2)
  measurable' := by
    have hdiag_meas : MeasurableSet {p : PhaseSpace d × PhaseSpace d | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have h1 : Measurable (fun p : PhaseSpace d × PhaseSpace d ↦
        (kineticLangevinStepKernel d α γ r p.1).diagonalCoupling) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hs' : MeasurableSet ((fun x : PhaseSpace d ↦ (x, x)) ⁻¹' s) :=
        hs.preimage (measurable_id.prodMk measurable_id)
      have heq : (fun p : PhaseSpace d × PhaseSpace d ↦
          (kineticLangevinStepKernel d α γ r p.1).diagonalCoupling s) =
          fun p ↦ kineticLangevinStepKernel d α γ r p.1 ((fun x ↦ (x, x)) ⁻¹' s) := by
        ext p
        exact Measure.diagonalCoupling_apply _ hs
      rw [heq]
      exact ((kineticLangevinStepKernel d α γ r).measurable_coe hs').comp measurable_fst
    have h2 : Measurable (fun p : PhaseSpace d × PhaseSpace d ↦
        (kineticLangevinStepKernel d α γ r p.1).prod (kineticLangevinStepKernel d α γ r p.2)) := by
      have heq : (fun p : PhaseSpace d × PhaseSpace d ↦
          (kineticLangevinStepKernel d α γ r p.1).prod (kineticLangevinStepKernel d α γ r p.2)) =
          indepStepCouplingKernel d α γ r :=
        funext fun p ↦ (indepStepCouplingKernel_apply d α γ r p).symm
      rw [heq]
      exact (indepStepCouplingKernel d α γ r).measurable
    exact Measurable.ite hdiag_meas h1 h2

theorem syncStepCouplingKernel_apply (d : ℕ) (α γ r : ℝ) (p : PhaseSpace d × PhaseSpace d) :
    syncStepCouplingKernel d α γ r p =
      if p.1 = p.2 then (kineticLangevinStepKernel d α γ r p.1).diagonalCoupling
      else (kineticLangevinStepKernel d α γ r p.1).prod
        (kineticLangevinStepKernel d α γ r p.2) := by rfl

@[simp] theorem syncStepCouplingKernel_diag (d : ℕ) (α γ r : ℝ) (z : PhaseSpace d) :
    syncStepCouplingKernel d α γ r (z, z) =
      (kineticLangevinStepKernel d α γ r z).diagonalCoupling := by
  simp [syncStepCouplingKernel_apply]

instance instIsMarkovKernelSyncStepCouplingKernel (d : ℕ) (α γ r : ℝ) :
    IsMarkovKernel (syncStepCouplingKernel d α γ r) :=
  ⟨fun p ↦ by
    rw [syncStepCouplingKernel_apply]
    split_ifs <;> infer_instance⟩

theorem isCoupling_syncStepCouplingKernel (d : ℕ) (α γ r : ℝ)
    (p : PhaseSpace d × PhaseSpace d) :
    IsCoupling (syncStepCouplingKernel d α γ r p)
      (kineticLangevinStepKernel d α γ r p.1)
      (kineticLangevinStepKernel d α γ r p.2) := by
  rw [syncStepCouplingKernel_apply]
  split_ifs with h
  · rw [← h]
    exact Measure.isCoupling_diagonalCoupling _
  · exact isCoupling_prod _ _

/-- Lower bound on the $Q$-projection disagreement probability under any coupling of two
$r$-step kinetic Langevin kernels in the positive-stiffness regime $0 < \alpha$,
$4\alpha < \gamma^2$. -/
theorem dTV_qProj_stepKernel_lower_bound_pos {d : ℕ} {α γ r : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hdisc : 4 * α < γ ^ 2) (hr : 0 < r)
    (hlarge : √(-α * lambdaMinus α γ / γ) /
      (2 * √(Real.exp (-2 * lambdaPlus α γ * r) - 1)) ≤ 1)
    {p : PhaseSpace d × PhaseSpace d} {ρ : Measure (PhaseSpace d × PhaseSpace d)}
    (hρ : IsCoupling ρ (kineticLangevinStepKernel d α γ r p.1)
      (kineticLangevinStepKernel d α γ r p.2)) :
    √(2 / (π * Real.exp 1)) * (√(-α * lambdaMinus α γ / γ) / 2) *
        Real.exp (lambdaPlus α γ * r) *
        min ‖(qProjMatrix d α γ).toEuclideanLin p.2 -
          (qProjMatrix d α γ).toEuclideanLin p.1‖ 1 ≤
      ρ.real {q : PhaseSpace d × PhaseSpace d |
        (qProjMatrix d α γ).toEuclideanLin q.1 ≠ (qProjMatrix d α γ).toEuclideanLin q.2} := by
  set qProj := (qProjMatrix d α γ).toEuclideanLin
  set κQ := √(-α * lambdaMinus α γ / γ)
  have hq_meas : Measurable qProj := qProj.toContinuousLinearMap.continuous.measurable
  have hρ_prob : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  have hq_coup : IsCoupling (ρ.map (Prod.map qProj qProj))
      ((kineticLangevinStepKernel d α γ r p.1).map qProj)
      ((kineticLangevinStepKernel d α γ r p.2).map qProj) :=
    hρ.map hq_meas hq_meas
  have hdtv_le : dTV ((kineticLangevinStepKernel d α γ r p.1).map qProj)
        ((kineticLangevinStepKernel d α γ r p.2).map qProj) ≤
      ρ.real {q : PhaseSpace d × PhaseSpace d | qProj q.1 ≠ qProj q.2} := by
    have h1 := dTV_le_measureReal_compl_diagonal hq_coup
    have hdiag_meas : MeasurableSet (Set.diagonal (EuclideanSpace ℝ (Fin d)))ᶜ :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [Measure.real_def, Measure.map_apply (hq_meas.prodMap hq_meas) hdiag_meas] at h1
    have hset : (Prod.map qProj qProj) ⁻¹' (Set.diagonal (EuclideanSpace ℝ (Fin d)))ᶜ =
        {q : PhaseSpace d × PhaseSpace d | qProj q.1 ≠ qProj q.2} := by
      ext q; simp [Set.diagonal]
    rwa [hset, ← Measure.real_def] at h1
  have hmap_eq : ∀ z : PhaseSpace d,
      (kineticLangevinStepKernel d α γ r z).map qProj =
        (kineticLangevinPathLaw d α γ z).map (fun η : C(ℝ≥0, PhaseSpace d) ↦
          qProj (η r.toNNReal)) := fun z ↦ by
    rw [kineticLangevinStepKernel_coe_apply,
      Measure.map_map hq_meas (ContinuousMap.measurable_eval r.toNNReal)]
    rfl
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.le
  have hr_nn : 0 < (r.toNNReal : ℝ) := by rwa [hr_coe]
  have hdtv_eq := dTV_qProjMatrix_kineticLangevinPathLaw_of_pos d hr_nn hγ hα hdisc p.1 p.2
  dsimp only at hdtv_eq
  rw [hr_coe] at hdtv_eq
  rw [hmap_eq p.1, hmap_eq p.2, hdtv_eq] at hdtv_le
  have hμ2_neg : lambdaPlus α γ < 0 := lambdaPlus_neg_of_pos hγ hα
  have hden_pos : 0 < Real.exp (-2 * lambdaPlus α γ * r) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))
  have hsqrt_pos : 0 < √(Real.exp (-2 * lambdaPlus α γ * r) - 1) := Real.sqrt_pos.mpr hden_pos
  have hκQ_nn : 0 ≤ κQ := Real.sqrt_nonneg _
  set y := min ‖qProj p.2 - qProj p.1‖ 1
  have hy_nn : 0 ≤ y := le_min (norm_nonneg _) zero_le_one
  have hy_le1 : y ≤ 1 := min_le_right _ _
  have hy_le_norm : y ≤ ‖qProj p.2 - qProj p.1‖ := min_le_left _ _
  set u := κQ * y / (2 * √(Real.exp (-2 * lambdaPlus α γ * r) - 1))
  have hu_nn : 0 ≤ u := by positivity
  have hu_le1 : u ≤ 1 := by
    calc u = (κQ / (2 * √(Real.exp (-2 * lambdaPlus α γ * r) - 1))) * y := by ring
      _ ≤ 1 * 1 := mul_le_mul hlarge hy_le1 hy_nn zero_le_one
      _ = 1 := one_mul 1
  have hmono : 2 * stdNormalCDF u - 1 ≤
      2 * stdNormalCDF (κQ * ‖qProj p.2 - qProj p.1‖ /
        (2 * √(Real.exp (-2 * lambdaPlus α γ * r) - 1))) - 1 := by
    have harg : u ≤ κQ * ‖qProj p.2 - qProj p.1‖ /
        (2 * √(Real.exp (-2 * lambdaPlus α γ * r) - 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le_norm hκQ_nn) (by positivity)
    linarith [monotone_stdNormalCDF harg]
  have hcdf_lb : √(2 / (π * Real.exp 1)) * u ≤ 2 * stdNormalCDF u - 1 := by
    simpa [min_eq_right hu_le1] using le_two_mul_stdNormalCDF_sub_one hu_nn
  have hexp_bound : Real.exp (lambdaPlus α γ * r) ≤
      1 / √(Real.exp (-2 * lambdaPlus α γ * r) - 1) := by
    have hsq_le : √(Real.exp (-2 * lambdaPlus α γ * r) - 1) ≤ Real.exp (-lambdaPlus α γ * r) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le]
      have hsq : Real.exp (-lambdaPlus α γ * r) ^ 2 = Real.exp (-2 * lambdaPlus α γ * r) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith
    rw [le_div_iff₀ hsqrt_pos]
    calc Real.exp (lambdaPlus α γ * r) * √(Real.exp (-2 * lambdaPlus α γ * r) - 1)
        ≤ Real.exp (lambdaPlus α γ * r) * Real.exp (-lambdaPlus α γ * r) :=
          mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hconst_nn : 0 ≤ √(2 / (π * Real.exp 1)) * (κQ / 2) * y := by positivity
  have hfinal : √(2 / (π * Real.exp 1)) * (κQ / 2) * Real.exp (lambdaPlus α γ * r) * y ≤
      √(2 / (π * Real.exp 1)) * u := by
    calc √(2 / (π * Real.exp 1)) * (κQ / 2) * Real.exp (lambdaPlus α γ * r) * y
        = √(2 / (π * Real.exp 1)) * (κQ / 2) * y * Real.exp (lambdaPlus α γ * r) := by ring
      _ ≤ √(2 / (π * Real.exp 1)) * (κQ / 2) * y *
            (1 / √(Real.exp (-2 * lambdaPlus α γ * r) - 1)) :=
          mul_le_mul_of_nonneg_left hexp_bound hconst_nn
      _ = √(2 / (π * Real.exp 1)) * u := by simp only [u]; ring
  exact hfinal.trans (hcdf_lb.trans (hmono.trans hdtv_le))

/-- Lower bound on the $Q$-projection disagreement probability under any coupling of two
$r$-step free kinetic Langevin kernels ($\alpha = 0$, $\gamma > 0$). -/
theorem dTV_qProj_stepKernel_lower_bound_zero {d : ℕ} {γ r : ℝ}
    (hγ : 0 < γ) (hr : 0 < r) (hlarge : 1 ≤ 2 * √(2 * γ⁻¹ * r))
    {p : PhaseSpace d × PhaseSpace d} {ρ : Measure (PhaseSpace d × PhaseSpace d)}
    (hρ : IsCoupling ρ (kineticLangevinStepKernel d 0 γ r p.1)
      (kineticLangevinStepKernel d 0 γ r p.2)) :
    √(2 / (π * Real.exp 1)) / (2 * √(2 * γ⁻¹ * r)) *
        min ‖(qProjMatrix d 0 γ).toEuclideanLin p.2 -
          (qProjMatrix d 0 γ).toEuclideanLin p.1‖ 1 ≤
      ρ.real {q : PhaseSpace d × PhaseSpace d |
        (qProjMatrix d 0 γ).toEuclideanLin q.1 ≠ (qProjMatrix d 0 γ).toEuclideanLin q.2} := by
  set qProj := (qProjMatrix d 0 γ).toEuclideanLin
  have hq_meas : Measurable qProj := qProj.toContinuousLinearMap.continuous.measurable
  have hρ_prob : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  have hq_coup : IsCoupling (ρ.map (Prod.map qProj qProj))
      ((kineticLangevinStepKernel d 0 γ r p.1).map qProj)
      ((kineticLangevinStepKernel d 0 γ r p.2).map qProj) :=
    hρ.map hq_meas hq_meas
  have hdtv_le : dTV ((kineticLangevinStepKernel d 0 γ r p.1).map qProj)
        ((kineticLangevinStepKernel d 0 γ r p.2).map qProj) ≤
      ρ.real {q : PhaseSpace d × PhaseSpace d | qProj q.1 ≠ qProj q.2} := by
    have h1 := dTV_le_measureReal_compl_diagonal hq_coup
    have hdiag_meas : MeasurableSet (Set.diagonal (EuclideanSpace ℝ (Fin d)))ᶜ :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [Measure.real_def, Measure.map_apply (hq_meas.prodMap hq_meas) hdiag_meas] at h1
    have hset : (Prod.map qProj qProj) ⁻¹' (Set.diagonal (EuclideanSpace ℝ (Fin d)))ᶜ =
        {q : PhaseSpace d × PhaseSpace d | qProj q.1 ≠ qProj q.2} := by
      ext q; simp [Set.diagonal]
    rwa [hset, ← Measure.real_def] at h1
  have hmap_eq : ∀ z : PhaseSpace d,
      (kineticLangevinStepKernel d 0 γ r z).map qProj =
        (kineticLangevinPathLaw d 0 γ z).map (fun η : C(ℝ≥0, PhaseSpace d) ↦
          qProj (η r.toNNReal)) := fun z ↦ by
    rw [kineticLangevinStepKernel_coe_apply,
      Measure.map_map hq_meas (ContinuousMap.measurable_eval r.toNNReal)]
    rfl
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.le
  have hr_nn : 0 < (r.toNNReal : ℝ) := by rwa [hr_coe]
  have hdtv_eq := dTV_qProjMatrix_kineticLangevinPathLaw_of_zero d hr_nn hγ p.1 p.2
  dsimp only at hdtv_eq
  rw [hr_coe] at hdtv_eq
  rw [hmap_eq p.1, hmap_eq p.2, hdtv_eq] at hdtv_le
  have hsqrt_pos : 0 < √(2 * γ⁻¹ * r) := Real.sqrt_pos.mpr (by positivity)
  set y := min ‖qProj p.2 - qProj p.1‖ 1
  have hy_nn : 0 ≤ y := le_min (norm_nonneg _) zero_le_one
  have hy_le1 : y ≤ 1 := min_le_right _ _
  have hy_le_norm : y ≤ ‖qProj p.2 - qProj p.1‖ := min_le_left _ _
  set u := y / (2 * √(2 * γ⁻¹ * r))
  have hu_nn : 0 ≤ u := by positivity
  have hu_le1 : u ≤ 1 := (div_le_one (by positivity)).mpr (hy_le1.trans hlarge)
  have hmono : 2 * stdNormalCDF u - 1 ≤
      2 * stdNormalCDF (‖qProj p.2 - qProj p.1‖ / (2 * √(2 * γ⁻¹ * r))) - 1 := by
    have harg : u ≤ ‖qProj p.2 - qProj p.1‖ / (2 * √(2 * γ⁻¹ * r)) :=
      div_le_div_of_nonneg_right hy_le_norm (by positivity)
    linarith [monotone_stdNormalCDF harg]
  have hcdf_lb : √(2 / (π * Real.exp 1)) * u ≤ 2 * stdNormalCDF u - 1 := by
    simpa [min_eq_right hu_le1] using le_two_mul_stdNormalCDF_sub_one hu_nn
  have heq : √(2 / (π * Real.exp 1)) / (2 * √(2 * γ⁻¹ * r)) * y =
      √(2 / (π * Real.exp 1)) * u := by simp only [u]; ring
  rw [heq]
  exact hcdf_lb.trans (hmono.trans hdtv_le)

end SharedHelpers

section Definition41

/-- Definition 4.1 (first part): a coupling $\mu$ of the continuous-time kinetic Langevin path
laws `kineticLangevinPathLaw d α γ z` and `kineticLangevinPathLaw d α γ zTilde` is Markovian
(co-adapted) if it has the prescribed marginals and for every $s < t$ admits a Markov transition
kernel $\kappa$ coupling the $(t - s)$-step transition kernels and satisfying the Markov integral
identity for all bounded measurable test functions. -/
def IsContinuousMarkovianCoupling (d : ℕ) (α γ : ℝ) (z zTilde : PhaseSpace d)
    (μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))) : Prop :=
  IsCoupling μ (kineticLangevinPathLaw d α γ z) (kineticLangevinPathLaw d α γ zTilde) ∧
    ∀ (s t : ℝ≥0), s < t →
      ∃ (κ : Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d)),
        IsMarkovKernel κ ∧
        (∀ p : PhaseSpace d × PhaseSpace d,
          IsCoupling (κ p)
            (kineticLangevinStepKernel d α γ ((t : ℝ) - s) p.1)
            (kineticLangevinStepKernel d α γ ((t : ℝ) - s) p.2)) ∧
        ∀ (G : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) → ℝ)
          (H : PhaseSpace d × PhaseSpace d → ℝ) (M₁ M₂ : ℝ),
          Measurable G → Measurable H → (∀ ω, |G ω| ≤ M₁) → (∀ p, |H p| ≤ M₂) →
          ∫ ω, G (pathStop s ω.1, pathStop s ω.2) * H (ω.1 t, ω.2 t) ∂μ =
            ∫ ω, G (pathStop s ω.1, pathStop s ω.2) * (∫ p, H p ∂κ (ω.1 s, ω.2 s)) ∂μ

theorem isContinuousMarkovianCoupling_def (d : ℕ) (α γ : ℝ) (z zTilde : PhaseSpace d)
    (μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))) :
    IsContinuousMarkovianCoupling d α γ z zTilde μ ↔
      IsCoupling μ (kineticLangevinPathLaw d α γ z) (kineticLangevinPathLaw d α γ zTilde) ∧
      ∀ (s t : ℝ≥0), s < t →
        ∃ (κ : Kernel (PhaseSpace d × PhaseSpace d) (PhaseSpace d × PhaseSpace d)),
          IsMarkovKernel κ ∧
          (∀ p : PhaseSpace d × PhaseSpace d,
            IsCoupling (κ p)
              (kineticLangevinStepKernel d α γ ((t : ℝ) - s) p.1)
              (kineticLangevinStepKernel d α γ ((t : ℝ) - s) p.2)) ∧
          ∀ (G : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) → ℝ)
            (H : PhaseSpace d × PhaseSpace d → ℝ) (M₁ M₂ : ℝ),
            Measurable G → Measurable H → (∀ ω, |G ω| ≤ M₁) → (∀ p, |H p| ≤ M₂) →
            ∫ ω, G (pathStop s ω.1, pathStop s ω.2) * H (ω.1 t, ω.2 t) ∂μ =
              ∫ ω, G (pathStop s ω.1, pathStop s ω.2) * (∫ p, H p ∂κ (ω.1 s, ω.2 s)) ∂μ :=
  Iff.rfl

theorem IsContinuousMarkovianCoupling.isCoupling {d : ℕ} {α γ : ℝ} {z zTilde : PhaseSpace d}
    {μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))}
    (hμ : IsContinuousMarkovianCoupling d α γ z zTilde μ) :
    IsCoupling μ (kineticLangevinPathLaw d α γ z) (kineticLangevinPathLaw d α γ zTilde) :=
  hμ.1

theorem IsContinuousMarkovianCoupling.isProbabilityMeasure {d : ℕ} {α γ : ℝ}
    {z zTilde : PhaseSpace d} {μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))}
    (hμ : IsContinuousMarkovianCoupling d α γ z zTilde μ) :
    IsProbabilityMeasure μ :=
  hμ.1.isProbabilityMeasure

/-- Definition 4.1 (second part): a continuous-time coupling $\mu$ satisfies the
now-equals-forever property if $\mu(\{Z_s = \tilde{Z}_s\} \cap \{Z_t \ne \tilde{Z}_t\}) = 0$
whenever $0 \le s \le t$. -/
def ContinuousNowEqualsForever {d : ℕ}
    (μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → μ {ω | ω.1 s = ω.2 s ∧ ω.1 t ≠ ω.2 t} = 0

theorem continuousNowEqualsForever_def {d : ℕ}
    (μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))) :
    ContinuousNowEqualsForever μ ↔
      ∀ s t : ℝ≥0, s ≤ t → μ {ω | ω.1 s = ω.2 s ∧ ω.1 t ≠ ω.2 t} = 0 :=
  Iff.rfl

theorem ContinuousNowEqualsForever.measureReal_ne_antitone {d : ℕ}
    {μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))} [IsFiniteMeasure μ]
    (h : ContinuousNowEqualsForever μ) {s t : ℝ≥0} (hst : s ≤ t) :
    μ.real {ω | ω.1 t ≠ ω.2 t} ≤ μ.real {ω | ω.1 s ≠ ω.2 s} := by
  have hsub : {ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) | ω.1 t ≠ ω.2 t} ⊆
      {ω | ω.1 s ≠ ω.2 s} ∪ {ω | ω.1 s = ω.2 s ∧ ω.1 t ≠ ω.2 t} := fun ω hω ↦ by
    by_cases hs : ω.1 s = ω.2 s
    · exact Or.inr ⟨hs, hω⟩
    · exact Or.inl hs
  have hle : μ {ω | ω.1 t ≠ ω.2 t} ≤ μ {ω | ω.1 s ≠ ω.2 s} := by
    calc μ {ω | ω.1 t ≠ ω.2 t}
        ≤ μ ({ω | ω.1 s ≠ ω.2 s} ∪ {ω | ω.1 s = ω.2 s ∧ ω.1 t ≠ ω.2 t}) := measure_mono hsub
      _ ≤ μ {ω | ω.1 s ≠ ω.2 s} + μ {ω | ω.1 s = ω.2 s ∧ ω.1 t ≠ ω.2 t} :=
          measure_union_le _ _
      _ = μ {ω | ω.1 s ≠ ω.2 s} := by rw [h s t hst, add_zero]
  exact ENNReal.toReal_mono (measure_ne_top μ _) hle

/-- Non-vacuity of Definition 4.1: the independent product coupling of two kinetic Langevin path
laws is a continuous-time Markovian coupling for all initial states $z, \tilde{z}$. -/
theorem isContinuousMarkovianCoupling_prod (d : ℕ) (α γ : ℝ) (z zTilde : PhaseSpace d) :
    IsContinuousMarkovianCoupling d α γ z zTilde
      ((kineticLangevinPathLaw d α γ z).prod (kineticLangevinPathLaw d α γ zTilde)) := by
  refine ⟨isCoupling_prod _ _, fun s t hst ↦ ?_⟩
  let r : ℝ≥0 := t - s
  have hr_coe : ((t : ℝ) - s) = (r : ℝ) := (NNReal.coe_sub hst.le).symm
  have hr_toNN : ((t : ℝ) - s).toNNReal = r := by rw [hr_coe, Real.toNNReal_coe]
  have hts : r + s = t := tsub_add_cancel_of_le hst.le
  refine ⟨indepStepCouplingKernel d α γ ((t : ℝ) - s), inferInstance,
    isCoupling_indepStepCouplingKernel d α γ ((t : ℝ) - s),
    fun G H M₁ M₂ hG hH hG_bdd hH_bdd ↦ ?_⟩
  set P := kineticLangevinPathLaw d α γ
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hG_bdd (ContinuousMap.const ℝ≥0 0,
    ContinuousMap.const ℝ≥0 0))
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hH_bdd (0, 0))
  have hL_meas : Measurable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
      G (pathStop s ω.1, pathStop s ω.2) * H (ω.1 t, ω.2 t)) :=
    (hG.comp (((measurable_pathStop s).comp measurable_fst).prodMk
      ((measurable_pathStop s).comp measurable_snd))).mul
      (hH.comp (((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
        ((ContinuousMap.measurable_eval t).comp measurable_snd)))
  have hL_int : Integrable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
      G (pathStop s ω.1, pathStop s ω.2) * H (ω.1 t, ω.2 t)) ((P z).prod (P zTilde)) :=
    Integrable.mono' (integrable_const (M₁ * M₂)) hL_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _) hM₁)
  let κ := indepStepCouplingKernel d α γ ((t : ℝ) - s)
  have hR_meas : Measurable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
      G (pathStop s ω.1, pathStop s ω.2) * ∫ p, H p ∂κ (ω.1 s, ω.2 s)) :=
    (hG.comp (((measurable_pathStop s).comp measurable_fst).prodMk
      ((measurable_pathStop s).comp measurable_snd))).mul
      ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
        (((ContinuousMap.measurable_eval s).comp measurable_fst).prodMk
          ((ContinuousMap.measurable_eval s).comp measurable_snd)))
  have hR_int : Integrable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
      G (pathStop s ω.1, pathStop s ω.2) * ∫ p, H p ∂κ (ω.1 s, ω.2 s)) ((P z).prod (P zTilde)) :=
    Integrable.mono' (integrable_const (M₁ * M₂)) hR_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hH_int_le : |∫ p, H p ∂κ (ω.1 s, ω.2 s)| ≤ M₂ :=
          (abs_integral_le_integral_abs).trans
            ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const M₂)
              (.of_forall hH_bdd)).trans (by simp))
        exact mul_le_mul (hG_bdd _) hH_int_le (abs_nonneg _) hM₁)
  rw [integral_prod _ hL_int, integral_prod _ hR_int]
  have hstep1 : ∀ ω₁ : C(ℝ≥0, PhaseSpace d),
      (∫ ω₂, G (pathStop s ω₁, pathStop s ω₂) * H (ω₁ t, ω₂ t) ∂P zTilde) =
        ∫ ω₂, G (pathStop s ω₁, pathStop s ω₂) *
          (∫ η₂, H (ω₁ t, η₂ r) ∂P (ω₂ s)) ∂P zTilde := fun ω₁ ↦ by
    have hm := (isMarkovPathLawFamily_kineticLangevinPathLaw d α γ).markov_integral s zTilde
      (G := fun η₂ ↦ G (pathStop s ω₁, η₂))
      (H := fun η₂ ↦ H (ω₁ t, η₂ r))
      (M₁ := M₁) (M₂ := M₂)
      (hG.comp (measurable_const.prodMk measurable_id))
      (hH.comp (measurable_const.prodMk (ContinuousMap.measurable_eval r)))
      (fun η₂ ↦ hG_bdd _) (fun η₂ ↦ hH_bdd _)
    simpa only [pathShift_apply, hts] using hm
  simp_rw [hstep1]
  let κP : Kernel (PhaseSpace d) C(ℝ≥0, PhaseSpace d) :=
    ⟨P, measurable_kineticLangevinPathLaw d α γ⟩
  have hmid_meas : Measurable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
      G (pathStop s ω.1, pathStop s ω.2) * ∫ η₂, H (ω.1 t, η₂ r) ∂P (ω.2 s)) := by
    have hinner : Measurable (fun q : PhaseSpace d × PhaseSpace d ↦
        ∫ η₂, H (q.1, η₂ r) ∂P q.2) := by
      have hF : Measurable (fun a : PhaseSpace d × PhaseSpace d × C(ℝ≥0, PhaseSpace d) ↦
          H (a.1, a.2.2 r)) :=
        hH.comp (measurable_fst.prodMk ((ContinuousMap.measurable_eval r).comp
          (measurable_snd.comp measurable_snd)))
      exact measurable_integral_pathLaw (isMarkovPathLawFamily_kineticLangevinPathLaw d α γ) hF
    exact (hG.comp (((measurable_pathStop s).comp measurable_fst).prodMk
      ((measurable_pathStop s).comp measurable_snd))).mul
      (hinner.comp (((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
        ((ContinuousMap.measurable_eval s).comp measurable_snd)))
  have hmid_int : Integrable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
      G (pathStop s ω.1, pathStop s ω.2) * ∫ η₂, H (ω.1 t, η₂ r) ∂P (ω.2 s))
      ((P z).prod (P zTilde)) :=
    Integrable.mono' (integrable_const (M₁ * M₂)) hmid_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hle : |∫ η₂, H (ω.1 t, η₂ r) ∂P (ω.2 s)| ≤ M₂ :=
          (abs_integral_le_integral_abs).trans
            ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const M₂)
              (.of_forall fun _ ↦ hH_bdd _)).trans (by simp))
        exact mul_le_mul (hG_bdd _) hle (abs_nonneg _) hM₁)
  rw [integral_integral_swap hmid_int]
  have hstep2 : ∀ ω₂ : C(ℝ≥0, PhaseSpace d),
      (∫ ω₁, G (pathStop s ω₁, pathStop s ω₂) *
          (∫ η₂, H (ω₁ t, η₂ r) ∂P (ω₂ s)) ∂P z) =
        ∫ ω₁, G (pathStop s ω₁, pathStop s ω₂) *
          (∫ p, H p ∂κ (ω₁ s, ω₂ s)) ∂P z := fun ω₂ ↦ by
    have hH1_meas : Measurable (fun η₁ : C(ℝ≥0, PhaseSpace d) ↦
        ∫ η₂, H (η₁ r, η₂ r) ∂P (ω₂ s)) := by
      have hF : Measurable (fun a : C(ℝ≥0, PhaseSpace d) × PhaseSpace d × C(ℝ≥0, PhaseSpace d) ↦
          H (a.1 r, a.2.2 r)) :=
        hH.comp (((ContinuousMap.measurable_eval r).comp measurable_fst).prodMk
          ((ContinuousMap.measurable_eval r).comp (measurable_snd.comp measurable_snd)))
      exact (measurable_integral_pathLaw (isMarkovPathLawFamily_kineticLangevinPathLaw d α γ)
        hF).comp (measurable_id.prodMk measurable_const)
    have hH1_bdd : ∀ η₁ : C(ℝ≥0, PhaseSpace d), |∫ η₂, H (η₁ r, η₂ r) ∂P (ω₂ s)| ≤ M₂ := fun η₁ ↦
      (abs_integral_le_integral_abs).trans
        ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const M₂)
          (.of_forall fun _ ↦ hH_bdd _)).trans (by simp))
    have hm := (isMarkovPathLawFamily_kineticLangevinPathLaw d α γ).markov_integral s z
      (G := fun η₁ : C(ℝ≥0, PhaseSpace d) ↦ G (η₁, pathStop s ω₂))
      (H := fun η₁ : C(ℝ≥0, PhaseSpace d) ↦ ∫ η₂, H (η₁ r, η₂ r) ∂P (ω₂ s))
      (M₁ := M₁) (M₂ := M₂)
      (hG.comp (measurable_id.prodMk measurable_const))
      hH1_meas (fun _ ↦ hG_bdd _) hH1_bdd
    simp only [pathShift_apply, hts] at hm
    rw [hm]
    refine integral_congr_ae (.of_forall fun ω₁ ↦ ?_)
    dsimp only
    congr 1
    have hκ_eq : κ (ω₁ s, ω₂ s) =
        ((P (ω₁ s)).map (fun η ↦ η r)).prod ((P (ω₂ s)).map (fun η ↦ η r)) := by
      simp only [κ, indepStepCouplingKernel_apply, kineticLangevinStepKernel_coe_apply, hr_toNN, P]
    rw [hκ_eq]
    have hH_int_prod : Integrable H
        (((P (ω₁ s)).map (fun η ↦ η r)).prod ((P (ω₂ s)).map (fun η ↦ η r))) :=
      Integrable.mono' (integrable_const M₂) hH.aestronglyMeasurable (.of_forall hH_bdd)
    rw [integral_prod H hH_int_prod,
      integral_map (ContinuousMap.measurable_eval r).aemeasurable
        ((hH.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)]
    refine integral_congr_ae (.of_forall fun η₁ ↦ ?_)
    exact (integral_map (ContinuousMap.measurable_eval r).aemeasurable
      (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  simp_rw [hstep2]
  exact integral_integral_swap hR_int.swap

/-- Non-vacuity of Definition 4.1 for identical initial states $z = \tilde{z}$: the diagonal
(synchronous) coupling of `kineticLangevinPathLaw d α γ z` is a continuous-time Markovian
coupling. -/
theorem isContinuousMarkovianCoupling_diagonalCoupling (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    IsContinuousMarkovianCoupling d α γ z z
      (kineticLangevinPathLaw d α γ z).diagonalCoupling := by
  refine ⟨Measure.isCoupling_diagonalCoupling _, fun s t hst ↦ ?_⟩
  let r : ℝ≥0 := t - s
  have hr_coe : ((t : ℝ) - s) = (r : ℝ) := (NNReal.coe_sub hst.le).symm
  have hr_toNN : ((t : ℝ) - s).toNNReal = r := by rw [hr_coe, Real.toNNReal_coe]
  have hts : r + s = t := tsub_add_cancel_of_le hst.le
  refine ⟨syncStepCouplingKernel d α γ ((t : ℝ) - s), inferInstance,
    isCoupling_syncStepCouplingKernel d α γ ((t : ℝ) - s),
    fun G H M₁ M₂ hG hH hG_bdd hH_bdd ↦ ?_⟩
  set P := kineticLangevinPathLaw d α γ
  let κ := syncStepCouplingKernel d α γ ((t : ℝ) - s)
  have hdiag_meas : Measurable (fun η : C(ℝ≥0, PhaseSpace d) ↦ (η, η)) :=
    measurable_id.prodMk measurable_id
  have hL_meas : Measurable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
      G (pathStop s ω.1, pathStop s ω.2) * H (ω.1 t, ω.2 t)) :=
    (hG.comp (((measurable_pathStop s).comp measurable_fst).prodMk
      ((measurable_pathStop s).comp measurable_snd))).mul
      (hH.comp (((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
        ((ContinuousMap.measurable_eval t).comp measurable_snd)))
  have hR_meas : Measurable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
      G (pathStop s ω.1, pathStop s ω.2) * ∫ p, H p ∂κ (ω.1 s, ω.2 s)) :=
    (hG.comp (((measurable_pathStop s).comp measurable_fst).prodMk
      ((measurable_pathStop s).comp measurable_snd))).mul
      ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
        (((ContinuousMap.measurable_eval s).comp measurable_fst).prodMk
          ((ContinuousMap.measurable_eval s).comp measurable_snd)))
  have hdiag_def : (P z).diagonalCoupling = (P z).map (fun η ↦ (η, η)) :=
    Measure.ext fun A hA ↦ by
      rw [Measure.diagonalCoupling_apply _ hA, Measure.map_apply hdiag_meas hA]; rfl
  rw [hdiag_def, integral_map hdiag_meas.aemeasurable hL_meas.aestronglyMeasurable,
    integral_map hdiag_meas.aemeasurable hR_meas.aestronglyMeasurable]
  have hm := (isMarkovPathLawFamily_kineticLangevinPathLaw d α γ).markov_integral s z
    (G := fun η ↦ G (η, η)) (H := fun η ↦ H (η r, η r)) (M₁ := M₁) (M₂ := M₂)
    (hG.comp hdiag_meas)
    (hH.comp ((ContinuousMap.measurable_eval r).prodMk (ContinuousMap.measurable_eval r)))
    (fun η ↦ hG_bdd (η, η)) (fun η ↦ hH_bdd (η r, η r))
  simp only [pathShift_apply, hts] at hm
  rw [hm]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  congr 1
  dsimp only [κ]
  rw [syncStepCouplingKernel_diag]
  have hdx : Measurable (fun x : PhaseSpace d ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hstep_diag : (kineticLangevinStepKernel d α γ ((t : ℝ) - s) (η s)).diagonalCoupling =
      (P (η s)).map (fun η' ↦ (η' r, η' r)) := by
    have hdiag_x : (kineticLangevinStepKernel d α γ ((t : ℝ) - s) (η s)).diagonalCoupling =
        (kineticLangevinStepKernel d α γ ((t : ℝ) - s) (η s)).map (fun x ↦ (x, x)) :=
      Measure.ext fun A hA ↦ by
        rw [Measure.diagonalCoupling_apply _ hA, Measure.map_apply hdx hA]; rfl
    rw [hdiag_x, kineticLangevinStepKernel_coe_apply, hr_toNN,
      Measure.map_map hdx (ContinuousMap.measurable_eval r)]
    rfl
  rw [hstep_diag, integral_map
    ((ContinuousMap.measurable_eval r).prodMk (ContinuousMap.measurable_eval r)).aemeasurable
    hH.aestronglyMeasurable]

/-- The diagonal coupling of `kineticLangevinPathLaw d α γ z` satisfies the now-equals-forever
property. -/
theorem continuousNowEqualsForever_diagonalCoupling (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    ContinuousNowEqualsForever (kineticLangevinPathLaw d α γ z).diagonalCoupling := by
  intro s t _
  have hmeas : MeasurableSet {ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) |
      ω.1 s = ω.2 s ∧ ω.1 t ≠ ω.2 t} :=
    (measurableSet_eq_fun ((ContinuousMap.measurable_eval s).comp measurable_fst)
      ((ContinuousMap.measurable_eval s).comp measurable_snd)).inter
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp measurable_fst)
        ((ContinuousMap.measurable_eval t).comp measurable_snd)).compl
  rw [Measure.diagonalCoupling_apply _ hmeas]
  simp

end Definition41

section Lemma48AndTheorem43

private lemma continuous_markovian_coupling_sync_q_ae_ne {d : ℕ} {α γ : ℝ} (hγ : 0 < γ)
    {z zTilde : PhaseSpace d} (hz : z ≠ zTilde)
    {μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))}
    (hμ : IsContinuousMarkovianCoupling d α γ z zTilde μ)
    (hQ_zero : ∀ t : ℝ≥0, μ.real {ω |
      (qProjMatrix d α γ).toEuclideanLin (ω.1 t) ≠
        (qProjMatrix d α γ).toEuclideanLin (ω.2 t)} = 0) :
    ∀ t : ℝ≥0, μ.real {ω | ω.1 t ≠ ω.2 t} = 1 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set qProj := (qProjMatrix d α γ).toEuclideanLin
  have hq_cont : Continuous qProj := qProj.toContinuousLinearMap.continuous
  have hQ_rat : ∀ q : ℚ, ∀ᵐ ω ∂μ,
      qProj (ω.1 (q : ℝ).toNNReal) = qProj (ω.2 (q : ℝ).toNNReal) := fun q ↦ by
    have h0 := hQ_zero (q : ℝ).toNNReal
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at h0
    have hnull : μ {ω | qProj (ω.1 (q : ℝ).toNNReal) ≠ qProj (ω.2 (q : ℝ).toNNReal)} = 0 :=
      h0.resolve_right (measure_ne_top μ _)
    exact ae_iff.mpr (by simpa using hnull)
  have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
    DenseRange.comp (g := Real.toNNReal) (f := ((↑) : ℚ → ℝ))
      (Function.Surjective.denseRange fun r : ℝ≥0 ↦ ⟨(r : ℝ), Real.toNNReal_coe⟩)
      Rat.denseRange_cast continuous_real_toNNReal
  have hQ_all : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, qProj (ω.1 t) = qProj (ω.2 t) := by
    filter_upwards [ae_all_iff.mpr hQ_rat] with ω hω
    exact fun t ↦ congrFun (hdense.equalizer (hq_cont.comp ω.1.continuous)
      (hq_cont.comp ω.2.continuous) (funext hω)) t
  have h1 := hμ.1.measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_eval_zero_and_posPart_eq_kineticLangevinPathLaw d α γ z)
  have h2 := hμ.1.measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_eval_zero_and_posPart_eq_kineticLangevinPathLaw d α γ zTilde)
  intro t
  have hae_ne : ∀ᵐ ω ∂μ, ω.1 t ≠ ω.2 t := by
    filter_upwards [hQ_all, h1, h2] with ω hQ ⟨h01, hpos1⟩ ⟨h02, hpos2⟩
    have hq0 : qProj z = qProj zTilde := by
      have := hQ 0
      rwa [h01, h02] at this
    have hx_ne : posPart zTilde - posPart z ≠ 0 := qProj_eq_imp_posPart_sub_ne_zero hγ hz hq0
    have hflow := pos_sub_eq_of_qProcess_eq hγ (fun s ↦ ω.1 s) (fun s ↦ ω.2 s)
      ω.1.continuous ω.2.continuous hpos1 hpos2 hQ t
    rw [h01, h02] at hflow
    intro heq
    have hzero : posPart (ω.2 t) - posPart (ω.1 t) = 0 := by rw [heq, sub_self]
    rw [hzero] at hflow
    have := smul_eq_zero.mp hflow.symm
    exact hx_ne (this.resolve_left (Real.exp_pos _).ne')
  have hcompl : μ {ω | ω.1 t ≠ ω.2 t}ᶜ = 0 := by
    have hset : ({ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) | ω.1 t ≠ ω.2 t})ᶜ =
        {ω | ¬ ω.1 t ≠ ω.2 t} := rfl
    rw [hset]
    exact ae_iff.mp hae_ne
  have hmeas : MeasurableSet {ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) | ω.1 t ≠ ω.2 t} :=
    (measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp measurable_fst)
      ((ContinuousMap.measurable_eval t).comp measurable_snd)).compl
  have hone : μ {ω | ω.1 t ≠ ω.2 t} = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) hmeas
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  rw [Measure.real_def, hone, ENNReal.toReal_one]

private lemma integral_min_norm_qProj_pos {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {α γ : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f₁ f₂ : Ω → PhaseSpace d}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hpos : 0 < μ.real {ω |
      (qProjMatrix d α γ).toEuclideanLin (f₁ ω) ≠ (qProjMatrix d α γ).toEuclideanLin (f₂ ω)}) :
    0 < ∫ ω, min ‖(qProjMatrix d α γ).toEuclideanLin (f₂ ω) -
      (qProjMatrix d α γ).toEuclideanLin (f₁ ω)‖ 1 ∂μ := by
  set qProj := (qProjMatrix d α γ).toEuclideanLin
  have hq_meas : Measurable qProj := qProj.toContinuousLinearMap.continuous.measurable
  let Y : Ω → ℝ := fun ω ↦ min ‖qProj (f₂ ω) - qProj (f₁ ω)‖ 1
  have hY_meas : Measurable Y :=
    (((hq_meas.comp hf₂).sub (hq_meas.comp hf₁)).norm).min measurable_const
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ le_min (norm_nonneg _) zero_le_one
  have hY_int : Integrable Y μ :=
    Integrable.mono' (integrable_const 1) hY_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY_nn ω)]
        exact min_le_right _ _)
  refine lt_of_le_of_ne (integral_nonneg hY_nn) fun h0 ↦ ?_
  have hae0 : Y =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hY_nn hY_int).mp h0.symm
  have hsub : {ω | qProj (f₁ ω) ≠ qProj (f₂ ω)} ⊆ {ω | Y ω ≠ 0} := fun ω hω ↦ by
    have hnorm_pos : 0 < ‖qProj (f₂ ω) - qProj (f₁ ω)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hω))
    exact (lt_min hnorm_pos zero_lt_one).ne'
  have hnull : μ {ω | qProj (f₁ ω) ≠ qProj (f₂ ω)} = 0 :=
    measure_mono_null hsub (ae_iff.mp hae0)
  rw [Measure.real_def, hnull, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Lemma 4.8 ($\alpha > 0$): for $0 < \alpha$, $4\alpha < \gamma^2$, $\gamma > 0$, and
$z \ne \tilde{z}$, every continuous-time Markovian coupling satisfies
$\mu(Z_t \ne \tilde{Z}_t) \ge c_\mu e^{\lambda_+ t}$ for all $t \ge t_\mu$ (and for all
$t \ge 0$ when $\mu$ satisfies the now-equals-forever property). -/
theorem continuous_markovian_coupling_lower_bound_pos {d : ℕ} {α γ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hdisc : 4 * α < γ ^ 2)
    {z zTilde : PhaseSpace d} (hz : z ≠ zTilde)
    {μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))}
    (hμ : IsContinuousMarkovianCoupling d α γ z zTilde μ) :
    (∃ tμ : ℝ, 0 ≤ tμ ∧ ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0, tμ ≤ (t : ℝ) →
      cμ * Real.exp (lambdaPlus α γ * (t : ℝ)) ≤ μ.real {ω | ω.1 t ≠ ω.2 t}) ∧
    (ContinuousNowEqualsForever μ → ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0,
      cμ * Real.exp (lambdaPlus α γ * (t : ℝ)) ≤ μ.real {ω | ω.1 t ≠ ω.2 t}) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set qProj := (qProjMatrix d α γ).toEuclideanLin
  have hq_meas : Measurable qProj := qProj.toContinuousLinearMap.continuous.measurable
  have hbase : ∃ tμ : ℝ, 0 ≤ tμ ∧ ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0, tμ ≤ (t : ℝ) →
      cμ * Real.exp (lambdaPlus α γ * (t : ℝ)) ≤ μ.real {ω | ω.1 t ≠ ω.2 t} := by
    by_cases hQ : ∀ t : ℝ≥0, μ.real {ω | qProj (ω.1 t) ≠ qProj (ω.2 t)} = 0
    · refine ⟨0, le_rfl, 1, zero_lt_one, fun t _ ↦ ?_⟩
      rw [continuous_markovian_coupling_sync_q_ae_ne hγ hz hμ hQ t, one_mul]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (lambdaPlus_nonpos hγ.le hα.le) (NNReal.coe_nonneg t))
    · push Not at hQ
      obtain ⟨t₀, ht₀_ne⟩ := hQ
      have ht₀_pos : 0 < μ.real {ω | qProj (ω.1 t₀) ≠ qProj (ω.2 t₀)} :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ht₀_ne)
      set κQ := √(-α * lambdaMinus α γ / γ)
      have hμ1_neg : lambdaMinus α γ < 0 := lambdaMinus_neg hγ
      have hμ2_neg : lambdaPlus α γ < 0 := lambdaPlus_neg_of_pos hγ hα
      have hκQ_pos : 0 < κQ := Real.sqrt_pos.mpr
        (div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hα) hμ1_neg) hγ)
      let Δt : ℝ := Real.log (1 + κQ ^ 2 / 4) / (-2 * lambdaPlus α γ) + 1
      have hlog_nn : 0 ≤ Real.log (1 + κQ ^ 2 / 4) :=
        Real.log_nonneg (by linarith [sq_nonneg κQ])
      have hΔt_pos : 0 < Δt := by
        have h1 : 0 ≤ Real.log (1 + κQ ^ 2 / 4) / (-2 * lambdaPlus α γ) :=
          div_nonneg hlog_nn (by linarith)
        dsimp only [Δt]; linarith
      let tμ : ℝ := (t₀ : ℝ) + Δt
      let Y : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) → ℝ :=
        fun ω ↦ min ‖qProj (ω.2 t₀) - qProj (ω.1 t₀)‖ 1
      have hY_pos : 0 < ∫ ω, Y ω ∂μ :=
        integral_min_norm_qProj_pos ((ContinuousMap.measurable_eval t₀).comp measurable_fst)
          ((ContinuousMap.measurable_eval t₀).comp measurable_snd) ht₀_pos
      have hY_meas : Measurable Y :=
        (((hq_meas.comp ((ContinuousMap.measurable_eval t₀).comp measurable_snd)).sub
          (hq_meas.comp ((ContinuousMap.measurable_eval t₀).comp measurable_fst))).norm).min
          measurable_const
      have hY_int : Integrable Y μ :=
        Integrable.mono' (integrable_const 1) hY_meas.aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
            exact min_le_right _ _)
      set cμ : ℝ := √(2 / (π * Real.exp 1)) * (κQ / 2) * ∫ ω, Y ω ∂μ
      have hcμ_pos : 0 < cμ := by positivity
      refine ⟨tμ, by dsimp only [tμ]; linarith [NNReal.coe_nonneg t₀], cμ, hcμ_pos, fun t ht ↦ ?_⟩
      have ht0_lt : t₀ < t := by
        exact_mod_cast (show (t₀ : ℝ) < (t : ℝ) by dsimp only [tμ] at ht; linarith)
      obtain ⟨κ, hκ_markov, hκ_coup, hκ_int⟩ := hμ.2 t₀ t ht0_lt
      let S : Set (PhaseSpace d × PhaseSpace d) := {p | qProj p.1 ≠ qProj p.2}
      have hS_meas : MeasurableSet S :=
        (measurableSet_eq_fun (hq_meas.comp measurable_fst) (hq_meas.comp measurable_snd)).compl
      have hmk := hκ_int (fun _ ↦ 1) (S.indicator 1) 1 1 measurable_const
        (measurable_const.indicator hS_meas) (fun _ ↦ by norm_num)
        (fun p ↦ by by_cases hp : p ∈ S <;> simp [hp])
      simp only [one_mul] at hmk
      have hLHS_eq : ∫ ω, S.indicator 1 (ω.1 t, ω.2 t) ∂μ =
          μ.real {ω | qProj (ω.1 t) ≠ qProj (ω.2 t)} := by
        have hind : (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
            S.indicator (1 : PhaseSpace d × PhaseSpace d → ℝ) (ω.1 t, ω.2 t)) =
            ({ω | qProj (ω.1 t) ≠ qProj (ω.2 t)}).indicator 1 := by
          ext ω; by_cases h : qProj (ω.1 t) ≠ qProj (ω.2 t) <;> simp [S, h]
        have hpre_meas : MeasurableSet
            {ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) |
              qProj (ω.1 t) ≠ qProj (ω.2 t)} :=
          (measurableSet_eq_fun
            (hq_meas.comp ((ContinuousMap.measurable_eval t).comp measurable_fst))
            (hq_meas.comp ((ContinuousMap.measurable_eval t).comp measurable_snd))).compl
        rw [hind, integral_indicator_one hpre_meas]
      have hRHS_eq : ∀ p, ∫ q, S.indicator 1 q ∂κ p = (κ p).real S := fun p ↦
        integral_indicator_one hS_meas
      simp_rw [hRHS_eq] at hmk
      rw [hLHS_eq] at hmk
      have hsub_ne : μ.real {ω | qProj (ω.1 t) ≠ qProj (ω.2 t)} ≤
          μ.real {ω | ω.1 t ≠ ω.2 t} :=
        ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono fun ω hω heq ↦ hω (congrArg qProj heq))
      have hr_pos : 0 < (t : ℝ) - (t₀ : ℝ) := by dsimp only [tμ] at ht; linarith
      have hlarge : κQ / (2 * √(Real.exp (-2 * lambdaPlus α γ * ((t : ℝ) - t₀)) - 1)) ≤ 1 := by
        have hexp_ge : 1 + κQ ^ 2 / 4 ≤ Real.exp (-2 * lambdaPlus α γ * ((t : ℝ) - t₀)) := by
          rw [← Real.exp_log (by positivity : 0 < 1 + κQ ^ 2 / 4)]
          apply Real.exp_le_exp.mpr
          have h1 : Real.log (1 + κQ ^ 2 / 4) / (-2 * lambdaPlus α γ) ≤ (t : ℝ) - t₀ := by
            dsimp only [tμ, Δt] at ht; linarith
          have h2 := (div_le_iff₀ (show 0 < -2 * lambdaPlus α γ by linarith)).mp h1
          linarith
        have hden_pos : 0 < Real.exp (-2 * lambdaPlus α γ * ((t : ℝ) - t₀)) - 1 := by
          nlinarith [sq_pos_of_pos hκQ_pos]
        have hsqrt_ge : κQ / 2 ≤ √(Real.exp (-2 * lambdaPlus α γ * ((t : ℝ) - t₀)) - 1) := by
          rw [Real.le_sqrt (by positivity) hden_pos.le]
          nlinarith
        have h2s_pos : 0 < 2 * √(Real.exp (-2 * lambdaPlus α γ * ((t : ℝ) - t₀)) - 1) :=
          mul_pos zero_lt_two (Real.sqrt_pos.mpr hden_pos)
        rw [div_le_one h2s_pos]
        linarith
      have hpt : ∀ ω, √(2 / (π * Real.exp 1)) * (κQ / 2) *
            Real.exp (lambdaPlus α γ * ((t : ℝ) - t₀)) * Y ω ≤
          (κ (ω.1 t₀, ω.2 t₀)).real S := fun ω ↦ by
        dsimp only [Y, S, qProj, κQ]
        exact dTV_qProj_stepKernel_lower_bound_pos (p := (ω.1 t₀, ω.2 t₀))
          hγ hα hdisc hr_pos hlarge (hκ_coup (ω.1 t₀, ω.2 t₀))
      have hκ_int_meas : Measurable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
          (κ (ω.1 t₀, ω.2 t₀)).real S) := by
        have hm1 : Measurable (fun p : PhaseSpace d × PhaseSpace d ↦
            ∫ q, S.indicator (1 : PhaseSpace d × PhaseSpace d → ℝ) q ∂κ p) :=
          ((measurable_const.indicator hS_meas).stronglyMeasurable.integral_kernel
            (κ := κ)).measurable
        simp_rw [hRHS_eq] at hm1
        exact hm1.comp (((ContinuousMap.measurable_eval t₀).comp measurable_fst).prodMk
          ((ContinuousMap.measurable_eval t₀).comp measurable_snd))
      have hκ_int_int : Integrable (fun ω ↦ (κ (ω.1 t₀, ω.2 t₀)).real S) μ :=
        Integrable.mono' (integrable_const 1) hκ_int_meas.aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
            rw [Measure.real_def]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
      have hint_mono : ∫ ω, √(2 / (π * Real.exp 1)) * (κQ / 2) *
            Real.exp (lambdaPlus α γ * ((t : ℝ) - t₀)) * Y ω ∂μ ≤
          ∫ ω, (κ (ω.1 t₀, ω.2 t₀)).real S ∂μ :=
        integral_mono (hY_int.const_mul _) hκ_int_int hpt
      rw [integral_const_mul, ← hmk] at hint_mono
      have hexp_mono : Real.exp (lambdaPlus α γ * (t : ℝ)) ≤
          Real.exp (lambdaPlus α γ * ((t : ℝ) - t₀)) :=
        Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_nonneg t₀])
      calc cμ * Real.exp (lambdaPlus α γ * (t : ℝ))
          ≤ cμ * Real.exp (lambdaPlus α γ * ((t : ℝ) - t₀)) :=
            mul_le_mul_of_nonneg_left hexp_mono hcμ_pos.le
        _ = √(2 / (π * Real.exp 1)) * (κQ / 2) *
              Real.exp (lambdaPlus α γ * ((t : ℝ) - t₀)) * ∫ ω, Y ω ∂μ := by
            simp only [cμ]; ring
        _ ≤ μ.real {ω | qProj (ω.1 t) ≠ qProj (ω.2 t)} := hint_mono
        _ ≤ μ.real {ω | ω.1 t ≠ ω.2 t} := hsub_ne
  refine ⟨hbase, fun hnef ↦ ?_⟩
  obtain ⟨tμ, htμ_nn, cμ, hcμ_pos, hbound⟩ := hbase
  refine ⟨cμ * Real.exp (lambdaPlus α γ * tμ), by positivity, fun t ↦ ?_⟩
  rcases le_or_gt tμ (t : ℝ) with hle | hlt
  · have hscale : cμ * Real.exp (lambdaPlus α γ * tμ) ≤ cμ := by
      have hexp1 : Real.exp (lambdaPlus α γ * tμ) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (lambdaPlus_nonpos hγ.le hα.le) htμ_nn)
      nlinarith
    exact (mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le).trans (hbound t hle)
  · have ht_le : t ≤ tμ.toNNReal := by
      exact_mod_cast (show (t : ℝ) ≤ (tμ.toNNReal : ℝ) by
        rw [Real.coe_toNNReal tμ htμ_nn]; exact hlt.le)
    have h1 := hnef.measureReal_ne_antitone ht_le
    have h2 := hbound tμ.toNNReal (by rw [Real.coe_toNNReal tμ htμ_nn])
    rw [Real.coe_toNNReal tμ htμ_nn] at h2
    have hexp1 : Real.exp (lambdaPlus α γ * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (lambdaPlus_nonpos hγ.le hα.le) (NNReal.coe_nonneg t))
    calc cμ * Real.exp (lambdaPlus α γ * tμ) * Real.exp (lambdaPlus α γ * (t : ℝ))
        ≤ cμ * Real.exp (lambdaPlus α γ * tμ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = cμ * Real.exp (lambdaPlus α γ * tμ) := mul_one _
      _ ≤ μ.real {ω | ω.1 tμ.toNNReal ≠ ω.2 tμ.toNNReal} := h2
      _ ≤ μ.real {ω | ω.1 t ≠ ω.2 t} := h1

/-- Lemma 4.8 ($\alpha = 0$, free-particle regime): for $\gamma > 0$ and $z \ne \tilde{z}$,
every continuous-time Markovian coupling satisfies $\mu(Z_t \ne \tilde{Z}_t) \ge c_\mu t^{-1/2}$
for all $t \ge t_\mu$ (and $\mu(Z_t \ne \tilde{Z}_t) \ge c_\mu \min(t^{-1/2}, 1)$ for all
$t > 0$ when $\mu$ satisfies the now-equals-forever property). -/
theorem continuous_markovian_coupling_lower_bound_zero {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {z zTilde : PhaseSpace d} (hz : z ≠ zTilde)
    {μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))}
    (hμ : IsContinuousMarkovianCoupling d 0 γ z zTilde μ) :
    (∃ tμ : ℝ, 0 < tμ ∧ ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0, tμ ≤ (t : ℝ) →
      cμ * (t : ℝ) ^ (-(1 / 2 : ℝ)) ≤ μ.real {ω | ω.1 t ≠ ω.2 t}) ∧
    (ContinuousNowEqualsForever μ → ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0, 0 < (t : ℝ) →
      cμ * min ((t : ℝ) ^ (-(1 / 2 : ℝ))) 1 ≤ μ.real {ω | ω.1 t ≠ ω.2 t}) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set qProj := (qProjMatrix d 0 γ).toEuclideanLin
  have hq_meas : Measurable qProj := qProj.toContinuousLinearMap.continuous.measurable
  have hbase : ∃ tμ : ℝ, 0 < tμ ∧ ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0, tμ ≤ (t : ℝ) →
      cμ * (t : ℝ) ^ (-(1 / 2 : ℝ)) ≤ μ.real {ω | ω.1 t ≠ ω.2 t} := by
    by_cases hQ : ∀ t : ℝ≥0, μ.real {ω | qProj (ω.1 t) ≠ qProj (ω.2 t)} = 0
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩
      rw [continuous_markovian_coupling_sync_q_ae_ne hγ hz hμ hQ t, one_mul]
      exact Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
    · push Not at hQ
      obtain ⟨t₀, ht₀_ne⟩ := hQ
      have ht₀_pos : 0 < μ.real {ω | qProj (ω.1 t₀) ≠ qProj (ω.2 t₀)} :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ht₀_ne)
      let tμ : ℝ := (t₀ : ℝ) + γ / 8 + 1
      have htμ_pos : 0 < tμ := by dsimp only [tμ]; linarith [NNReal.coe_nonneg t₀]
      let Y : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) → ℝ :=
        fun ω ↦ min ‖qProj (ω.2 t₀) - qProj (ω.1 t₀)‖ 1
      have hY_pos : 0 < ∫ ω, Y ω ∂μ :=
        integral_min_norm_qProj_pos ((ContinuousMap.measurable_eval t₀).comp measurable_fst)
          ((ContinuousMap.measurable_eval t₀).comp measurable_snd) ht₀_pos
      have hY_meas : Measurable Y :=
        (((hq_meas.comp ((ContinuousMap.measurable_eval t₀).comp measurable_snd)).sub
          (hq_meas.comp ((ContinuousMap.measurable_eval t₀).comp measurable_fst))).norm).min
          measurable_const
      have hY_int : Integrable Y μ :=
        Integrable.mono' (integrable_const 1) hY_meas.aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
            exact min_le_right _ _)
      set cμ : ℝ := √(2 / (π * Real.exp 1)) / (2 * √(2 * γ⁻¹)) * ∫ ω, Y ω ∂μ
      have hcμ_pos : 0 < cμ := by positivity
      refine ⟨tμ, htμ_pos, cμ, hcμ_pos, fun t ht ↦ ?_⟩
      have ht0_lt : t₀ < t := by
        exact_mod_cast (show (t₀ : ℝ) < (t : ℝ) by dsimp only [tμ] at ht; linarith)
      obtain ⟨κ, hκ_markov, hκ_coup, hκ_int⟩ := hμ.2 t₀ t ht0_lt
      let S : Set (PhaseSpace d × PhaseSpace d) := {p | qProj p.1 ≠ qProj p.2}
      have hS_meas : MeasurableSet S :=
        (measurableSet_eq_fun (hq_meas.comp measurable_fst) (hq_meas.comp measurable_snd)).compl
      have hmk := hκ_int (fun _ ↦ 1) (S.indicator 1) 1 1 measurable_const
        (measurable_const.indicator hS_meas) (fun _ ↦ by norm_num)
        (fun p ↦ by by_cases hp : p ∈ S <;> simp [hp])
      simp only [one_mul] at hmk
      have hLHS_eq : ∫ ω, S.indicator 1 (ω.1 t, ω.2 t) ∂μ =
          μ.real {ω | qProj (ω.1 t) ≠ qProj (ω.2 t)} := by
        have hind : (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
            S.indicator (1 : PhaseSpace d × PhaseSpace d → ℝ) (ω.1 t, ω.2 t)) =
            ({ω | qProj (ω.1 t) ≠ qProj (ω.2 t)}).indicator 1 := by
          ext ω; by_cases h : qProj (ω.1 t) ≠ qProj (ω.2 t) <;> simp [S, h]
        have hpre_meas : MeasurableSet
            {ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) |
              qProj (ω.1 t) ≠ qProj (ω.2 t)} :=
          (measurableSet_eq_fun
            (hq_meas.comp ((ContinuousMap.measurable_eval t).comp measurable_fst))
            (hq_meas.comp ((ContinuousMap.measurable_eval t).comp measurable_snd))).compl
        rw [hind, integral_indicator_one hpre_meas]
      have hRHS_eq : ∀ p, ∫ q, S.indicator 1 q ∂κ p = (κ p).real S := fun p ↦
        integral_indicator_one hS_meas
      simp_rw [hRHS_eq] at hmk
      rw [hLHS_eq] at hmk
      have hsub_ne : μ.real {ω | qProj (ω.1 t) ≠ qProj (ω.2 t)} ≤
          μ.real {ω | ω.1 t ≠ ω.2 t} :=
        ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono fun ω hω heq ↦ hω (congrArg qProj heq))
      have hr_pos : 0 < (t : ℝ) - (t₀ : ℝ) := by dsimp only [tμ] at ht; linarith
      have hlarge : 1 ≤ 2 * √(2 * γ⁻¹ * ((t : ℝ) - t₀)) := by
        have h1 : 1 / 4 ≤ 2 * γ⁻¹ * ((t : ℝ) - t₀) := by
          have hge : γ / 8 ≤ (t : ℝ) - t₀ := by dsimp only [tμ] at ht; linarith
          calc (1 / 4 : ℝ) = 2 * γ⁻¹ * (γ / 8) := by field_simp [hγ.ne']; ring
            _ ≤ 2 * γ⁻¹ * ((t : ℝ) - t₀) := mul_le_mul_of_nonneg_left hge (by positivity)
        have h2 : (1 / 2 : ℝ) ≤ √(2 * γ⁻¹ * ((t : ℝ) - t₀)) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
        linarith
      have hpt : ∀ ω, √(2 / (π * Real.exp 1)) / (2 * √(2 * γ⁻¹ * ((t : ℝ) - t₀))) * Y ω ≤
          (κ (ω.1 t₀, ω.2 t₀)).real S := fun ω ↦ by
        dsimp only [Y, S, qProj]
        exact dTV_qProj_stepKernel_lower_bound_zero (p := (ω.1 t₀, ω.2 t₀))
          hγ hr_pos hlarge (hκ_coup (ω.1 t₀, ω.2 t₀))
      have hκ_int_meas : Measurable (fun ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) ↦
          (κ (ω.1 t₀, ω.2 t₀)).real S) := by
        have hm1 : Measurable (fun p : PhaseSpace d × PhaseSpace d ↦
            ∫ q, S.indicator (1 : PhaseSpace d × PhaseSpace d → ℝ) q ∂κ p) :=
          ((measurable_const.indicator hS_meas).stronglyMeasurable.integral_kernel
            (κ := κ)).measurable
        simp_rw [hRHS_eq] at hm1
        exact hm1.comp (((ContinuousMap.measurable_eval t₀).comp measurable_fst).prodMk
          ((ContinuousMap.measurable_eval t₀).comp measurable_snd))
      have hκ_int_int : Integrable (fun ω ↦ (κ (ω.1 t₀, ω.2 t₀)).real S) μ :=
        Integrable.mono' (integrable_const 1) hκ_int_meas.aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
            rw [Measure.real_def]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
      have hint_mono : ∫ ω, √(2 / (π * Real.exp 1)) /
            (2 * √(2 * γ⁻¹ * ((t : ℝ) - t₀))) * Y ω ∂μ ≤
          ∫ ω, (κ (ω.1 t₀, ω.2 t₀)).real S ∂μ :=
        integral_mono (hY_int.const_mul _) hκ_int_int hpt
      rw [integral_const_mul, ← hmk] at hint_mono
      have ht_pos : 0 < (t : ℝ) := lt_of_lt_of_le htμ_pos ht
      have hrpow : (t : ℝ) ^ (-(1 / 2 : ℝ)) = (√(t : ℝ))⁻¹ := by
        rw [Real.rpow_neg ht_pos.le, Real.sqrt_eq_rpow]
      have hsqrt_le : √((t : ℝ) - t₀) ≤ √(t : ℝ) :=
        Real.sqrt_le_sqrt (by linarith [NNReal.coe_nonneg t₀])
      have hinv_le : (√(t : ℝ))⁻¹ ≤ (√((t : ℝ) - t₀))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hr_pos) hsqrt_le
      calc cμ * (t : ℝ) ^ (-(1 / 2 : ℝ))
          = cμ * (√(t : ℝ))⁻¹ := by rw [hrpow]
        _ ≤ cμ * (√((t : ℝ) - t₀))⁻¹ := mul_le_mul_of_nonneg_left hinv_le hcμ_pos.le
        _ = √(2 / (π * Real.exp 1)) / (2 * √(2 * γ⁻¹ * ((t : ℝ) - t₀))) * ∫ ω, Y ω ∂μ := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * γ⁻¹)]
            simp only [cμ]; ring
        _ ≤ μ.real {ω | qProj (ω.1 t) ≠ qProj (ω.2 t)} := hint_mono
        _ ≤ μ.real {ω | ω.1 t ≠ ω.2 t} := hsub_ne
  refine ⟨hbase, fun hnef ↦ ?_⟩
  obtain ⟨tμ, htμ_pos, cμ, hcμ_pos, hbound⟩ := hbase
  set cμ' : ℝ := min cμ (cμ * tμ ^ (-(1 / 2 : ℝ)))
  have hcμ'_pos : 0 < cμ' := lt_min hcμ_pos (mul_pos hcμ_pos (Real.rpow_pos_of_pos htμ_pos _))
  refine ⟨cμ', hcμ'_pos, fun t _ ↦ ?_⟩
  rcases le_or_gt tμ (t : ℝ) with hle | hlt
  · calc cμ' * min ((t : ℝ) ^ (-(1 / 2 : ℝ))) 1
        ≤ cμ * (t : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul (min_le_left _ _) (min_le_left _ _)
            (le_min (Real.rpow_nonneg (NNReal.coe_nonneg t) _) zero_le_one) hcμ_pos.le
      _ ≤ μ.real {ω | ω.1 t ≠ ω.2 t} := hbound t hle
  · have ht_le : t ≤ tμ.toNNReal := by
      exact_mod_cast (show (t : ℝ) ≤ (tμ.toNNReal : ℝ) by
        rw [Real.coe_toNNReal tμ htμ_pos.le]; exact hlt.le)
    have h1 := hnef.measureReal_ne_antitone ht_le
    have h2 := hbound tμ.toNNReal (by rw [Real.coe_toNNReal tμ htμ_pos.le])
    rw [Real.coe_toNNReal tμ htμ_pos.le] at h2
    calc cμ' * min ((t : ℝ) ^ (-(1 / 2 : ℝ))) 1
        ≤ cμ' * 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) hcμ'_pos.le
      _ = cμ' := mul_one _
      _ ≤ cμ * tμ ^ (-(1 / 2 : ℝ)) := min_le_right _ _
      _ ≤ μ.real {ω | ω.1 tμ.toNNReal ≠ ω.2 tμ.toNNReal} := h2
      _ ≤ μ.real {ω | ω.1 t ≠ ω.2 t} := h1

/-- Theorem 4.3 (upper bound): in the overdamped regime $4\alpha < \gamma^2$, $\gamma > 0$,
$\alpha \ge 0$, if $\Delta z = \tilde{z} - z$ lies in the $\lambda_-$-eigenspace with
$\Delta x \ne 0$, then $d_{\mathrm{TV}}(\mathcal{L}(Z_t), \mathcal{L}(\tilde{Z}_t))
\le C e^{\lambda_- t} \|\tilde{z} - z\|$ for all $t > 0$. -/
theorem theorem_4_3_upper_bound (d : ℕ) {α γ : ℝ} (hγ : 0 < γ)
    (hdisc : 4 * α < γ ^ 2) (z zTilde : PhaseSpace d)
    (heig : lambdaMinus α γ • (posPart zTilde - posPart z) -
      (velPart zTilde - velPart z) = 0)
    (hx_ne : posPart zTilde - posPart z ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      dTV (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
            (kineticCovMatrix d α γ t))
          (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin zTilde)
            (kineticCovMatrix d α γ t)) ≤
        C * Real.exp (lambdaMinus α γ * t) * ‖zTilde - z‖ :=
  dTV_kineticLangevin_le d hγ hdisc z zTilde heig hx_ne

/-- Theorem 4.3 (lower bound): in the overdamped regime $4\alpha < \gamma^2$, $\gamma > 0$,
$\alpha \ge 0$, for every $z \ne \tilde{z}$ and every continuous-time Markovian coupling $\mu$,
there exist $t_\mu, c_\mu > 0$ such that
$\mu(Z_t \ne \tilde{Z}_t) \ge c_\mu \min(t^{-1/2}, e^{\lambda_+ t})$ for all $t \ge t_\mu$
(and for all $t > 0$ if $\mu$ satisfies the now-equals-forever property). -/
theorem theorem_4_3_lower_bound {d : ℕ} {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α)
    (hdisc : 4 * α < γ ^ 2) {z zTilde : PhaseSpace d} (hz : z ≠ zTilde)
    {μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d))}
    (hμ : IsContinuousMarkovianCoupling d α γ z zTilde μ) :
    (∃ tμ : ℝ, 0 < tμ ∧ ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0, tμ ≤ (t : ℝ) →
      cμ * min ((t : ℝ) ^ (-(1 / 2 : ℝ))) (Real.exp (lambdaPlus α γ * (t : ℝ))) ≤
        μ.real {ω | ω.1 t ≠ ω.2 t}) ∧
    (ContinuousNowEqualsForever μ → ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0, 0 < (t : ℝ) →
      cμ * min ((t : ℝ) ^ (-(1 / 2 : ℝ))) (Real.exp (lambdaPlus α γ * (t : ℝ))) ≤
        μ.real {ω | ω.1 t ≠ ω.2 t}) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · obtain ⟨⟨tμ, htμ, cμ, hcμ, h1⟩, h2⟩ :=
      continuous_markovian_coupling_lower_bound_zero hγ hz hμ
    have hlam : lambdaPlus 0 γ = 0 := lambdaPlus_zero_left hγ.le
    refine ⟨⟨tμ, htμ, cμ, hcμ, fun t ht ↦ ?_⟩, fun hnef ↦ ?_⟩
    · rw [hlam, zero_mul, Real.exp_zero]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hcμ.le).trans (h1 t ht)
    · obtain ⟨cμ', hcμ', hbound⟩ := h2 hnef
      refine ⟨cμ', hcμ', fun t ht ↦ ?_⟩
      rw [hlam, zero_mul, Real.exp_zero]
      exact hbound t ht
  · obtain ⟨⟨tμ, htμ, cμ, hcμ, h1⟩, h2⟩ :=
      continuous_markovian_coupling_lower_bound_pos hγ hα_pos hdisc hz hμ
    refine ⟨⟨max tμ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), cμ, hcμ, fun t ht ↦ ?_⟩,
      fun hnef ↦ ?_⟩
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hcμ.le).trans
        (h1 t ((le_max_left _ _).trans ht))
    · obtain ⟨cμ', hcμ', hbound⟩ := h2 hnef
      exact ⟨cμ', hcμ', fun t _ ↦
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hcμ'.le).trans (hbound t)⟩

/-- Counterexample for the literal omission of $z \ne \tilde{z}$ in Theorem 4.3: when
$z = \tilde{z}$, the diagonal coupling is a continuous-time Markovian coupling satisfying the
now-equals-forever property with $\mu(Z_t \ne \tilde{Z}_t) = 0$ for all $t \ge 0$, refuting any
strictly positive lower bound of the form $c_\mu \min(t^{-1/2}, e^{\lambda_+ t})$. -/
theorem counterexample_theorem_4_3_same_initial (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    ∃ μ : Measure (C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d)),
      IsContinuousMarkovianCoupling d α γ z z μ ∧
      ContinuousNowEqualsForever μ ∧
      (∀ t : ℝ≥0, μ.real {ω | ω.1 t ≠ ω.2 t} = 0) ∧
      ¬ (∃ tμ : ℝ, 0 < tμ ∧ ∃ cμ : ℝ, 0 < cμ ∧ ∀ t : ℝ≥0, tμ ≤ (t : ℝ) →
        cμ * min ((t : ℝ) ^ (-(1 / 2 : ℝ))) (Real.exp (lambdaPlus α γ * (t : ℝ))) ≤
          μ.real {ω | ω.1 t ≠ ω.2 t}) := by
  have hzero : ∀ t : ℝ≥0,
      (kineticLangevinPathLaw d α γ z).diagonalCoupling.real {ω | ω.1 t ≠ ω.2 t} = 0 := fun t ↦ by
    have hmeas : MeasurableSet {ω : C(ℝ≥0, PhaseSpace d) × C(ℝ≥0, PhaseSpace d) |
        ω.1 t ≠ ω.2 t} :=
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp measurable_fst)
        ((ContinuousMap.measurable_eval t).comp measurable_snd)).compl
    rw [Measure.real_def, Measure.diagonalCoupling_apply _ hmeas]
    simp
  refine ⟨(kineticLangevinPathLaw d α γ z).diagonalCoupling,
    isContinuousMarkovianCoupling_diagonalCoupling d α γ z,
    continuousNowEqualsForever_diagonalCoupling d α γ z, hzero, ?_⟩
  rintro ⟨tμ, htμ, cμ, hcμ, hbound⟩
  have h0 := hbound tμ.toNNReal (by rw [Real.coe_toNNReal tμ htμ.le])
  rw [hzero tμ.toNNReal, Real.coe_toNNReal tμ htμ.le] at h0
  have hpos : 0 < cμ * min (tμ ^ (-(1 / 2 : ℝ))) (Real.exp (lambdaPlus α γ * tμ)) :=
    mul_pos hcμ (lt_min (Real.rpow_pos_of_pos htμ _) (Real.exp_pos _))
  linarith

end Lemma48AndTheorem43

end Papers.arxiv_2605_31088
