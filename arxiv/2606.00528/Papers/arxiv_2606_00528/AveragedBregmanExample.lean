module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markjoe O. Uba, "Perturbation-resilient
   inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings",
   arXiv:2606.00528, https://arxiv.org/abs/2606.00528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00528.InertialBregmanHybrid
public import Papers.arxiv_2606_00528.PowerGenerator

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Averaged Bregman Projection Operator on Finite-Dimensional $\ell^r$ Spaces

This module formalizes Section 5.3 of Markjoe O. Uba's *Perturbation-resilient inertial
Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings*
(`arXiv:2606.00528v3`) under standard Lean axioms.

## Main declarations

- Power-generator derivative bridges:
  `fderiv_powerGenerator_eq`, `bregmanDualGrad_powerGenerator_eq`.
- Averaged Bregman projection operator (Section 5.3):
  `averagedBregmanOp`, `averagedBregmanOp_def`, `averagedBregmanOp_apply`,
  `averagedBregmanOp_eq_bregmanDualGrad`.
- Continuity via uniform left-sublevel coercivity and finite-dimensional compactness:
  `le_bregmanDivergence_powerGenerator_left`, `continuous_bregmanProj_powerGenerator`,
  `continuous_averagedBregmanOp`.
- Strict Bregman-Fejér inequality, fixed-point characterization, and convergence
  (Equation (5.2), Proposition 5.3):
  `bregmanDivergence_averagedBregmanOp_le`, `fixedPoints_averagedBregmanOp`,
  `averagedBregmanOp_main`.
- Concrete non-Hilbert $\ell^r_2$ and $\ell^4_2$ feasibility witnesses:
  `averagedBregmanOp_piLp_fin_two_feasible`, `exists_averagedBregmanOp_l4_fin_two_witness`.

## Source correspondence

- `Inertial_Bregman-Fejer__Arxiv_v3.tex` (`arXiv:2606.00528v3`),
  Section 5.3 (Proposition 5.3, Equation (5.2)).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_00528

/-! ### Power-Generator Derivative Bridges -/

section GradientBridges

/-- For `1 < r`, the Fréchet derivative of `powerGenerator r` at `x` equals `powerGradCLM r x`. -/
theorem fderiv_powerGenerator_eq {r : ℝ} (hr : 1 < r) {d : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    fderiv ℝ (powerGenerator r) x = powerGradCLM r x :=
  (hasFDerivAt_powerGenerator hr x).fderiv

/-- For `1 < r`, the inverse gradient `bregmanDualGrad (powerGenerator r)` agrees everywhere with
`powerDualGrad r`. -/
theorem bregmanDualGrad_powerGenerator_eq {r : ℝ} (hr : 1 < r) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (xStar : StrongDual ℝ (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) :
    bregmanDualGrad (powerGenerator r (d := d)) xStar = powerDualGrad r xStar := by
  have h := bregmanDualGrad_fderiv (isAdmissibleBregmanGenerator_powerGenerator hr d)
    (powerDualGrad r xStar)
  rwa [fderiv_powerGenerator_eq hr, powerGradCLM_powerDualGrad hr] at h

end GradientBridges

/-! ### Averaged Bregman Projection Operator -/

section AveragedOperator

/-- The averaged Bregman projection operator:
`T x = ∇f_r^* (∑ i : Fin m, λ_i • ∇f_r (P_{C_i}^{f_r} x))` on
`PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def averagedBregmanOp (r : ℝ) {d m : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    (C : Fin m → Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) (lam : Fin m → ℝ)
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) :=
  powerDualGrad r (∑ i : Fin m, lam i • powerGradCLM r (bregmanProj (powerGenerator r) (C i) x))

/-- Definitional unfolding of `averagedBregmanOp`. -/
theorem averagedBregmanOp_def (r : ℝ) {d m : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    (C : Fin m → Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) (lam : Fin m → ℝ) :
    averagedBregmanOp r C lam = fun x ↦
      powerDualGrad r
        (∑ i : Fin m, lam i • powerGradCLM r (bregmanProj (powerGenerator r) (C i) x)) := by
  rfl

/-- Pointwise evaluation formula for `averagedBregmanOp`. -/
@[simp, grind =]
theorem averagedBregmanOp_apply (r : ℝ) {d m : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    (C : Fin m → Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) (lam : Fin m → ℝ)
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    averagedBregmanOp r C lam x =
      powerDualGrad r
        (∑ i : Fin m, lam i • powerGradCLM r (bregmanProj (powerGenerator r) (C i) x)) := by
  rfl

/-- Expression of `averagedBregmanOp` in terms of `bregmanDualGrad` and `fderiv`. -/
theorem averagedBregmanOp_eq_bregmanDualGrad {r : ℝ} (hr : 1 < r) {d m : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    (C : Fin m → Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))) (lam : Fin m → ℝ)
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    averagedBregmanOp r C lam x =
      bregmanDualGrad (powerGenerator r)
        (∑ i : Fin m,
          lam i • fderiv ℝ (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x)) := by
  have hsum :
      (∑ i : Fin m, lam i • powerGradCLM r (bregmanProj (powerGenerator r) (C i) x)) =
        ∑ i : Fin m,
          lam i • fderiv ℝ (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_powerGenerator_eq hr]
  rw [averagedBregmanOp_apply, bregmanDualGrad_powerGenerator_eq hr, hsum]

end AveragedOperator

/-! ### Continuity of Bregman Projections and `averagedBregmanOp` -/

section Continuity

/-- Left-sublevel coercivity lower bound for `powerGenerator r`:
`(1 / r) * ‖z‖ ^ r - ‖powerGradCLM r y‖ * ‖z‖ ≤ bregmanDivergence (powerGenerator r) z y`. -/
theorem le_bregmanDivergence_powerGenerator_left {r : ℝ} (hr : 1 < r) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)] (z y : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    (1 / r) * ‖z‖ ^ r - ‖powerGradCLM r y‖ * ‖z‖ ≤ bregmanDivergence (powerGenerator r) z y := by
  have hge := bregmanDivergence_powerGenerator_ge hr z y
  have hs_nn : 0 ≤ (1 / (r / (r - 1))) * ‖y‖ ^ r := by
    have hs0 : 0 < r / (r - 1) := div_pos (by linarith) (sub_pos.mpr hr)
    exact mul_nonneg (one_div_nonneg.mpr hs0.le) (Real.rpow_nonneg (norm_nonneg y) r)
  rw [norm_powerGradCLM hr y]
  linarith

private lemma norm_le_of_rpow_div_sub_mul_le {E : Type*} [SeminormedAddCommGroup E]
    {r : ℝ} (hr : 1 < r) (M A : ℝ) {z : E}
    (hz : (1 / r) * ‖z‖ ^ r - M * ‖z‖ ≤ A) :
    ‖z‖ ≤ max 1 ((r * (max M 0 + max A 0 + 1)) ^ (1 / (r - 1))) := by
  set K : ℝ := max M 0 + max A 0 + 1
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hK_pos : 0 < K := by positivity
  by_contra! hgt
  have hz_ge1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hgt.le
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_ge1
  have hpow : r * K ≤ ‖z‖ ^ (r - 1) := by
    have hle : (r * K) ^ (1 / (r - 1)) ≤ ‖z‖ := (le_max_right _ _).trans hgt.le
    calc
      r * K = ((r * K) ^ (1 / (r - 1))) ^ (r - 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1.ne', Real.rpow_one]
      _ ≤ ‖z‖ ^ (r - 1) := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hle hr1.le
  have hmul : r * K * ‖z‖ ≤ ‖z‖ ^ r := by
    have hsplit := Real.rpow_add_one hz_pos.ne' (r - 1)
    rw [sub_add_cancel] at hsplit
    exact (mul_le_mul_of_nonneg_right hpow hz_pos.le).trans_eq hsplit.symm
  have hdiv : K * ‖z‖ ≤ (1 / r) * ‖z‖ ^ r := by
    rw [one_div_mul_eq_div, le_div_iff₀ hr0]; linarith
  have hM : M * ‖z‖ ≤ max M 0 * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left M 0) hz_pos.le
  have hA : max A 0 + 1 ≤ (max A 0 + 1) * ‖z‖ := le_mul_of_one_le_right (by positivity) hz_ge1
  linarith [le_max_left A 0,
    show K * ‖z‖ - max M 0 * ‖z‖ = (max A 0 + 1) * ‖z‖ by dsimp only [K]; ring]

private lemma continuous_bregmanDivergence_powerGenerator {r : ℝ} (hr : 1 < r) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)] :
    Continuous
      (fun p : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) ×
          PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) ↦
        bregmanDivergence (powerGenerator r) p.1 p.2) := by
  have hf_cont : Continuous (powerGenerator r (d := d)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_powerGenerator hr x).differentiableAt.continuousAt
  have heq : (fun p : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) ×
        PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ) ↦
      bregmanDivergence (powerGenerator r) p.1 p.2) = fun p ↦
        powerGenerator r p.1 - powerGenerator r p.2 - powerGradCLM r p.2 (p.1 - p.2) := by
    ext p
    rw [(hasFDerivAt_powerGenerator hr p.2).bregmanDivergence_eq p.1]
  rw [heq]
  refine ((hf_cont.comp continuous_fst).sub (hf_cont.comp continuous_snd)).sub ?_
  exact ((continuous_powerGradCLM hr).comp continuous_snd).clm_apply
    (continuous_fst.sub continuous_snd)

/-- Continuity of `bregmanProj (powerGenerator r) D` for any nonempty closed convex subset `D`
of `PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)` when `1 < r`. -/
theorem continuous_bregmanProj_powerGenerator {r : ℝ} (hr : 1 < r) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    {D : Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) :
    Continuous (bregmanProj (powerGenerator r) D) := by
  let E := PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)
  have hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    piLp_surjective_inclusionInDoubleDual hr d
  have hf : IsAdmissibleBregmanGenerator (powerGenerator r (d := d)) :=
    isAdmissibleBregmanGenerator_powerGenerator hr d
  have hbreg_cont : Continuous (fun p : E × E ↦ bregmanDivergence (powerGenerator r) p.1 p.2) :=
    continuous_bregmanDivergence_powerGenerator hr
  have : FiniteDimensional ℝ E :=
    (WithLp.linearEquiv (ENNReal.ofReal r) ℝ (Fin d → ℝ)).symm.finiteDimensional
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  let z : ℕ → E := fun n ↦ bregmanProj (powerGenerator r) D (x n)
  have ⟨a, ha⟩ := hD_ne
  have ha_tend : Tendsto (fun n ↦ bregmanDivergence (powerGenerator r) a (x n)) atTop
      (𝓝 (bregmanDivergence (powerGenerator r) a x₀)) :=
    (hbreg_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hx
  obtain ⟨A, hA⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    ha_tend.cauchySeq.isBounded_range
  have hgrad_tend : Tendsto (fun n ↦ powerGradCLM r (x n)) atTop (𝓝 (powerGradCLM r x₀)) :=
    (continuous_powerGradCLM hr).continuousAt.tendsto.comp hx
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).mp
    hgrad_tend.cauchySeq.isBounded_range
  let R : ℝ := max 1 ((r * (max M 0 + max A 0 + 1)) ^ (1 / (r - 1)))
  have hz_ball : ∀ n : ℕ, z n ∈ Metric.closedBall (0 : E) R := fun n ↦ by
    have hmin_n : bregmanDivergence (powerGenerator r) (z n) (x n) ≤
        bregmanDivergence (powerGenerator r) a (x n) :=
      isMinOn_bregmanProj hRefl hf hD_ne hD_closed hD_conv (x n) ha
    have ha_le : bregmanDivergence (powerGenerator r) a (x n) ≤ A :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (mem_closedBall_zero_iff.mp (hA ⟨n, rfl⟩)))
    have hM_le : ‖powerGradCLM r (x n)‖ ≤ M := mem_closedBall_zero_iff.mp (hM ⟨n, rfl⟩)
    have hsub_le : (1 / r) * ‖z n‖ ^ r - M * ‖z n‖ ≤ A := by
      linarith [le_bregmanDivergence_powerGenerator_left hr (z n) (x n),
        mul_le_mul_of_nonneg_right hM_le (norm_nonneg (z n))]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_rpow_div_sub_mul_le hr M A hsub_le
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨zStar, -, ψ, hψ_mono, hz_sub⟩ :=
    (isCompact_closedBall (0 : E) R).isSeqCompact (fun n ↦ hz_ball (φ n))
  have hz_mem : zStar ∈ D := hD_closed.mem_of_tendsto hz_sub
    (Eventually.of_forall fun n ↦ bregmanProj_mem hRefl hf hD_ne hD_closed hD_conv (x (φ (ψ n))))
  have hx_sub : Tendsto (fun n ↦ x (φ (ψ n))) atTop (𝓝 x₀) :=
    hx.comp (hφ.comp hψ_mono.tendsto_atTop)
  have hz_min : IsMinOn (fun w ↦ bregmanDivergence (powerGenerator r) w x₀) D zStar := by
    rw [isMinOn_iff]
    intro y hy
    have hLHS : Tendsto (fun n ↦ bregmanDivergence (powerGenerator r) (z (φ (ψ n)))
        (x (φ (ψ n)))) atTop (𝓝 (bregmanDivergence (powerGenerator r) zStar x₀)) :=
      hbreg_cont.continuousAt.tendsto.comp (hz_sub.prodMk_nhds hx_sub)
    have hRHS : Tendsto (fun n ↦ bregmanDivergence (powerGenerator r) y (x (φ (ψ n)))) atTop
        (𝓝 (bregmanDivergence (powerGenerator r) y x₀)) :=
      (hbreg_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hx_sub
    refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n ↦ ?_)
    exact isMinOn_bregmanProj hRefl hf hD_ne hD_closed hD_conv (x (φ (ψ n))) hy
  have hz_eq : zStar = bregmanProj (powerGenerator r) D x₀ :=
    eq_bregmanProj_of_isMinOn hRefl hf hD_ne hD_closed hD_conv hz_mem hz_min
  exact ⟨ψ, hz_eq ▸ hz_sub⟩

/-- Continuity of `averagedBregmanOp r C lam` when every `C i` is nonempty, closed, and convex. -/
theorem continuous_averagedBregmanOp {r : ℝ} (hr : 1 < r) {d m : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    {C : Fin m → Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))}
    (hC_ne : ∀ i : Fin m, (C i).Nonempty) (hC_closed : ∀ i : Fin m, IsClosed (C i))
    (hC_conv : ∀ i : Fin m, Convex ℝ (C i)) (lam : Fin m → ℝ) :
    Continuous (averagedBregmanOp r C lam) := by
  rw [averagedBregmanOp_def]
  refine (continuous_powerDualGrad hr).comp (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (continuous_const (y := lam i)).smul ((continuous_powerGradCLM hr).comp
    (continuous_bregmanProj_powerGenerator hr (hC_ne i) (hC_closed i) (hC_conv i)))

end Continuity

/-! ### Strict Bregman-Fejér Inequality and Proposition `prop:averaged-bregman` -/

section MainProposition

/-- **Strict Bregman-Fejér inequality**: for every
`p ∈ ⋂ i, C i` and every `x`,
`D_{f_r}(p, T x) ≤ D_{f_r}(p, x) - ∑ i, λ_i * D_{f_r}(P_{C_i}^{f_r} x, x)`. -/
theorem bregmanDivergence_averagedBregmanOp_le {r : ℝ} (hr : 1 < r) {d m : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    {C : Fin m → Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))}
    (hC_closed : ∀ i : Fin m, IsClosed (C i)) (hC_conv : ∀ i : Fin m, Convex ℝ (C i))
    {lam : Fin m → ℝ} (hlam_nonneg : ∀ i : Fin m, 0 ≤ lam i) (hlam_sum : ∑ i : Fin m, lam i = 1)
    (x : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))
    {p : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)} (hp : p ∈ ⋂ i : Fin m, C i) :
    bregmanDivergence (powerGenerator r) p (averagedBregmanOp r C lam x) ≤
      bregmanDivergence (powerGenerator r) p x -
        ∑ i : Fin m, lam i *
          bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x := by
  have hRefl := piLp_surjective_inclusionInDoubleDual hr d
  have hf := isAdmissibleBregmanGenerator_powerGenerator hr d
  have hC_ne : ∀ i : Fin m, (C i).Nonempty := fun i ↦ ⟨p, Set.mem_iInter.mp hp i⟩
  rw [averagedBregmanOp_eq_bregmanDualGrad hr C lam x,
    ← bregmanV_eq_bregmanDivergence hRefl hf p]
  have hconv := (convexOn_bregmanV_right hRefl hf p).map_sum_le (t := Finset.univ)
    (w := lam)
    (p := fun i : Fin m ↦ fderiv ℝ (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x))
    (fun i _ ↦ hlam_nonneg i) hlam_sum (fun i _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hconv
  have hterm : ∀ i : Fin m,
      lam i * bregmanV (powerGenerator r) p
          (fderiv ℝ (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x)) ≤
        lam i * (bregmanDivergence (powerGenerator r) p x -
          bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x) := by
    intro i
    rw [bregmanV_eq_bregmanDivergence hRefl hf, bregmanDualGrad_fderiv hf]
    have hpyth := bregmanDivergence_pythagorean hRefl hf (hC_ne i) (hC_closed i) (hC_conv i) x
      (Set.mem_iInter.mp hp i)
    exact mul_le_mul_of_nonneg_left (by linarith) (hlam_nonneg i)
  calc
    bregmanV (powerGenerator r) p
        (∑ i : Fin m,
          lam i • fderiv ℝ (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x))
        ≤ ∑ i : Fin m, lam i * bregmanV (powerGenerator r) p
            (fderiv ℝ (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x)) := hconv
    _ ≤ ∑ i : Fin m, lam i * (bregmanDivergence (powerGenerator r) p x -
          bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin m, lam i) * bregmanDivergence (powerGenerator r) p x -
          ∑ i : Fin m, lam i *
            bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = bregmanDivergence (powerGenerator r) p x -
          ∑ i : Fin m, lam i *
            bregmanDivergence (powerGenerator r)
              (bregmanProj (powerGenerator r) (C i) x) x := by
        rw [hlam_sum, one_mul]

/-- Fixed-point characterization: when `⋂ i, C i` is nonempty
and every `λ_i > 0` with `∑ i, λ_i = 1`,
`Function.fixedPoints (averagedBregmanOp r C lam) = ⋂ i, C i`. -/
theorem fixedPoints_averagedBregmanOp {r : ℝ} (hr : 1 < r) {d m : ℕ}
    [Fact (1 ≤ ENNReal.ofReal r)]
    {C : Fin m → Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))}
    (hC_inter : (⋂ i : Fin m, C i).Nonempty)
    (hC_closed : ∀ i : Fin m, IsClosed (C i)) (hC_conv : ∀ i : Fin m, Convex ℝ (C i))
    {lam : Fin m → ℝ} (hlam_pos : ∀ i : Fin m, 0 < lam i) (hlam_sum : ∑ i : Fin m, lam i = 1) :
    Function.fixedPoints (averagedBregmanOp r C lam) = ⋂ i : Fin m, C i := by
  have hRefl := piLp_surjective_inclusionInDoubleDual hr d
  have hf := isAdmissibleBregmanGenerator_powerGenerator hr d
  ext x
  rw [Function.mem_fixedPoints_iff, Set.mem_iInter]
  constructor
  · intro hx i
    have ⟨p, hp⟩ := hC_inter
    have hC_ne : ∀ j : Fin m, (C j).Nonempty := fun j ↦ ⟨p, Set.mem_iInter.mp hp j⟩
    have hle := bregmanDivergence_averagedBregmanOp_le hr hC_closed hC_conv
      (fun j ↦ (hlam_pos j).le) hlam_sum x hp
    rw [hx] at hle
    have hsum_nonpos : ∑ j : Fin m, lam j *
        bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C j) x) x ≤ 0 := by
      linarith
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ lam j *
        bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C j) x) x :=
      fun j _ ↦ mul_nonneg (hlam_pos j).le (bregmanDivergence_nonneg_of_isAdmissible hf _ _)
    have hsum_zero : ∑ j : Fin m, lam j *
        bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C j) x) x = 0 :=
      le_antisymm hsum_nonpos (Finset.sum_nonneg hterm_nn)
    have hi_mul_zero : lam i *
        bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero i (Finset.mem_univ i)
    have hi_zero : bregmanDivergence (powerGenerator r)
        (bregmanProj (powerGenerator r) (C i) x) x = 0 :=
      (mul_eq_zero.mp hi_mul_zero).resolve_left (hlam_pos i).ne'
    have hproj_eq : bregmanProj (powerGenerator r) (C i) x = x :=
      (bregmanDivergence_eq_zero_iff_of_isAdmissible hf).mp hi_zero
    rw [← hproj_eq]
    exact bregmanProj_mem hRefl hf (hC_ne i) (hC_closed i) (hC_conv i) x
  · intro hx
    have hproj : ∀ i : Fin m, bregmanProj (powerGenerator r) (C i) x = x := fun i ↦ by
      have hmin : IsMinOn (fun w ↦ bregmanDivergence (powerGenerator r) w x) (C i) x := by
        rw [isMinOn_iff]
        intro w _
        rw [bregmanDivergence_self]
        exact bregmanDivergence_nonneg_of_isAdmissible hf w x
      exact (eq_bregmanProj_of_isMinOn hRefl hf ⟨x, hx i⟩ (hC_closed i) (hC_conv i)
        (hx i) hmin).symm
    rw [averagedBregmanOp_apply]
    simp only [hproj, ← Finset.sum_smul, hlam_sum, one_smul]
    exact powerDualGrad_powerGradCLM hr x

/-- **Proposition**: for nonempty closed convex sets
`C_1, …, C_m` in `PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)` (`1 < r`) with nonempty
intersection and positive weights `λ_i > 0` summing to `1`, the averaged Bregman operator `T`
is continuous, has `Fix(T) = ⋂ i, C_i`, satisfies the strict Bregman-Fejér inequality
`\label{eq:strict-bregman-fejer}`, fulfills all hypotheses of `bregmanHybrid_main` with
`f = powerGenerator r`, `T_k = T`, `Γ = {T}`, and `ε_k = 0`, and its inertial Bregman hybrid
iterates converge strongly to `bregmanProj (powerGenerator r) (⋂ i, C_i) v_0`. -/
theorem averagedBregmanOp_main {r : ℝ} (hr : 1 < r) {d m : ℕ} [Fact (1 ≤ ENNReal.ofReal r)]
    {C : Fin m → Set (PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ))}
    (hC_inter : (⋂ i : Fin m, C i).Nonempty)
    (hC_closed : ∀ i : Fin m, IsClosed (C i)) (hC_conv : ∀ i : Fin m, Convex ℝ (C i))
    {lam : Fin m → ℝ} (hlam_pos : ∀ i : Fin m, 0 < lam i) (hlam_sum : ∑ i : Fin m, lam i = 1) :
    let T := averagedBregmanOp r C lam
    Continuous T ∧
      Function.fixedPoints T = ⋂ i : Fin m, C i ∧
      (∀ x, ∀ p ∈ ⋂ i : Fin m, C i,
        bregmanDivergence (powerGenerator r) p (T x) ≤
          bregmanDivergence (powerGenerator r) p x -
            ∑ i : Fin m, lam i *
              bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x) ∧
      ((∀ T₀ ∈ ({T} : Set _), HasClosedGraph T₀) ∧
        IsClosed (commonFixedPoints {T}) ∧
        Convex ℝ (commonFixedPoints {T}) ∧
        SatisfiesNSTCondition (fun _ ↦ T) {T} ∧
        HasVanishingBregmanFejerError (powerGenerator r) (fun _ ↦ T)
          (commonFixedPoints {T}) (fun _ ↦ 0)) ∧
      (∀ {α : ℕ → ℝ} {αBar : ℝ}, αBar < 1 → (∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar) →
        ∀ {β : ℕ → ℝ}, Bornology.IsBounded (β '' Set.Ici 1) →
        ∀ v₀ : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ),
          (∀ k : ℕ, 1 ≤ k →
            (bregmanHybridC (powerGenerator r) (fun _ ↦ T) (fun _ ↦ 0) α β v₀ k).Nonempty ∧
            IsClosed (bregmanHybridC (powerGenerator r) (fun _ ↦ T) (fun _ ↦ 0) α β v₀ k) ∧
            Convex ℝ (bregmanHybridC (powerGenerator r) (fun _ ↦ T) (fun _ ↦ 0) α β v₀ k)) ∧
          (∀ k : ℕ, 1 ≤ k →
            ∃! z,
              z ∈ bregmanHybridC (powerGenerator r) (fun _ ↦ T) (fun _ ↦ 0) α β v₀ (k + 1) ∧
              IsMinOn (fun w ↦ bregmanDivergence (powerGenerator r) w v₀)
                (bregmanHybridC (powerGenerator r) (fun _ ↦ T) (fun _ ↦ 0) α β v₀ (k + 1)) z) ∧
          Tendsto (bregmanHybridV (powerGenerator r) (fun _ ↦ T) (fun _ ↦ 0) α β v₀) atTop
            (𝓝 (bregmanProj (powerGenerator r) (⋂ i : Fin m, C i) v₀))) := by
  intro T
  have hRefl := piLp_surjective_inclusionInDoubleDual hr d
  have hf := isAdmissibleBregmanGenerator_powerGenerator hr d
  have ⟨p₀, hp₀⟩ := hC_inter
  have hC_ne : ∀ i : Fin m, (C i).Nonempty := fun i ↦ ⟨p₀, Set.mem_iInter.mp hp₀ i⟩
  have hT_cont : Continuous T := continuous_averagedBregmanOp hr hC_ne hC_closed hC_conv lam
  have hFix : Function.fixedPoints T = ⋂ i : Fin m, C i :=
    fixedPoints_averagedBregmanOp hr hC_inter hC_closed hC_conv hlam_pos hlam_sum
  have hStrict : ∀ x, ∀ p ∈ ⋂ i : Fin m, C i,
      bregmanDivergence (powerGenerator r) p (T x) ≤
        bregmanDivergence (powerGenerator r) p x -
          ∑ i : Fin m, lam i *
            bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x :=
    fun x p hp ↦ bregmanDivergence_averagedBregmanOp_le hr hC_closed hC_conv
      (fun i ↦ (hlam_pos i).le) hlam_sum x hp
  have hCommon : commonFixedPoints {T} = ⋂ i : Fin m, C i := by
    rw [commonFixedPoints_def]
    ext z
    simp only [Set.mem_iInter, Set.mem_singleton_iff, forall_eq]
    rw [← Set.mem_iInter, ← hFix, Function.mem_fixedPoints_iff]
  have hΓ_closed : ∀ T₀ ∈ ({T} : Set _), HasClosedGraph T₀ := by
    rintro T₀ rfl
    exact HasClosedGraph.of_continuous hT_cont
  have hF_closed : IsClosed (commonFixedPoints {T}) := by
    rw [hCommon]
    exact isClosed_iInter hC_closed
  have hF_conv : Convex ℝ (commonFixedPoints {T}) := by
    rw [hCommon]
    exact convex_iInter hC_conv
  have hF_ne : (commonFixedPoints {T}).Nonempty := by
    rwa [hCommon]
  have hNST : SatisfiesNSTCondition (fun _ ↦ T) {T} := by
    rw [satisfiesNSTCondition_iff]
    refine ⟨?_, hF_ne, ?_⟩
    · rw [hCommon, ← hFix]
      ext x
      simp only [Set.mem_iInter, Function.mem_fixedPoints_iff]
      exact ⟨fun h ↦ h 1 le_rfl, fun h _ _ ↦ h⟩
    · intro x _ hres T₀ hT₀
      rw [Set.mem_singleton_iff] at hT₀
      subst hT₀
      exact hres
  have hErr : HasVanishingBregmanFejerError (powerGenerator r) (fun _ ↦ T)
      (commonFixedPoints {T}) (fun _ ↦ 0) := by
    rw [hasVanishingBregmanFejerError_iff]
    refine ⟨hF_ne, fun _ _ ↦ le_rfl, tendsto_const_nhds, fun _ _ x p hp ↦ ?_⟩
    rw [hCommon] at hp
    have hsum_nn : 0 ≤ ∑ i : Fin m, lam i *
        bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam_pos i).le (bregmanDivergence_nonneg_of_isAdmissible hf _ _)
    linarith [hStrict x p hp]
  refine ⟨hT_cont, hFix, hStrict, ⟨hΓ_closed, hF_closed, hF_conv, hNST, hErr⟩, ?_⟩
  intro α αBar hαBar hα β hβ v₀
  have hmain := bregmanHybrid_main hRefl hf hΓ_closed hF_closed hF_conv hNST hErr hαBar hα hβ v₀
  rwa [hCommon] at hmain

end MainProposition

/-! ### Concrete Non-Hilbert $\ell^r_2$ and $\ell^4_2$ Feasibility Witnesses -/

section ConcreteWitness

private lemma closed_and_convex_nonneg_coord {r : ℝ} (j : Fin 2) :
    let E := PiLp (ENNReal.ofReal r) (fun _ : Fin 2 ↦ ℝ)
    IsClosed {x : E | 0 ≤ x j} ∧ Convex ℝ {x : E | 0 ≤ x j} := by
  refine ⟨isClosed_Ici.preimage (PiLp.continuous_apply (ENNReal.ofReal r) _ j), ?_⟩
  exact (convex_Ici (0 : ℝ)).linear_preimage
    (PiLp.proj (ENNReal.ofReal r) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).toLinearMap

private lemma isBounded_inv_succ :
    Bornology.IsBounded ((fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) '' Set.Ici 1) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨1, ?_⟩
  rintro _ ⟨k, -, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_one,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

/-- Parametric non-vacuous feasibility witness on `PiLp (ENNReal.ofReal r) (fun _ : Fin 2 ↦ ℝ)`
for any `1 < r`, with two distinct closed convex halfspaces `C_0 = {x | 0 ≤ x 0}`,
`C_1 = {x | 0 ≤ x 1}`, uniform weights `![1 / 2, 1 / 2]`, and nontrivial initial point
`v₀ = (-1, -1)` outside `C_0 ∩ C_1`. -/
theorem averagedBregmanOp_piLp_fin_two_feasible {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    let E := PiLp (ENNReal.ofReal r) (fun _ : Fin 2 ↦ ℝ)
    let C : Fin 2 → Set E := ![{x : E | 0 ≤ x 0}, {x : E | 0 ≤ x 1}]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let T := averagedBregmanOp r C lam
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let v₀ : E := WithLp.toLp (ENNReal.ofReal r) ![-1, -1]
    C 0 ≠ C 1 ∧ (⋂ i : Fin 2, C i).Nonempty ∧ v₀ ∉ ⋂ i : Fin 2, C i ∧
      Continuous T ∧ Function.fixedPoints T = ⋂ i : Fin 2, C i ∧
      (∀ x : E, ∀ p ∈ ⋂ i : Fin 2, C i,
        bregmanDivergence (powerGenerator r) p (T x) ≤
          bregmanDivergence (powerGenerator r) p x -
            ∑ i : Fin 2, lam i *
              bregmanDivergence (powerGenerator r) (bregmanProj (powerGenerator r) (C i) x) x) ∧
      Tendsto (bregmanHybridV (powerGenerator r) (fun _ ↦ T) (fun _ ↦ 0) α β v₀) atTop
        (𝓝 (bregmanProj (powerGenerator r) (⋂ i : Fin 2, C i) v₀)) := by
  intro E C lam T α β v₀
  have hC_ne_sets : C 0 ≠ C 1 := by
    intro heq
    let w : E := WithLp.toLp (ENNReal.ofReal r) ![1, -1]
    have hw1 : w ∈ C 1 := heq ▸ (by simp [C, w] : w ∈ C 0)
    simp [C, w] at hw1
    linarith
  have hC_inter : (⋂ i : Fin 2, C i).Nonempty :=
    ⟨0, Set.mem_iInter.mpr (Fin.forall_fin_two.mpr ⟨by simp [C], by simp [C]⟩)⟩
  have hv₀_not : v₀ ∉ ⋂ i : Fin 2, C i := fun hv ↦ by
    have hv0 := Set.mem_iInter.mp hv 0
    simp [C, v₀] at hv0
    linarith
  have hC_closed : ∀ i : Fin 2, IsClosed (C i) := Fin.forall_fin_two.mpr
    ⟨(closed_and_convex_nonneg_coord 0).1, (closed_and_convex_nonneg_coord 1).1⟩
  have hC_conv : ∀ i : Fin 2, Convex ℝ (C i) := Fin.forall_fin_two.mpr
    ⟨(closed_and_convex_nonneg_coord 0).2, (closed_and_convex_nonneg_coord 1).2⟩
  have hlam_pos : ∀ i : Fin 2, 0 < lam i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [lam], by norm_num [lam]⟩
  have hlam_sum : ∑ i : Fin 2, lam i = 1 := by rw [Fin.sum_univ_two]; norm_num [lam]
  obtain ⟨hCont, hFix, hStrict, -, hHybrid⟩ :=
    averagedBregmanOp_main hr hC_inter hC_closed hC_conv hlam_pos hlam_sum
  have hconv := (hHybrid (α := α) (αBar := 1 / 2) (by norm_num)
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) isBounded_inv_succ v₀).2.2
  exact ⟨hC_ne_sets, hC_inter, hv₀_not, hCont, hFix, hStrict, hconv⟩

/-- Concrete non-Hilbert $\ell^4_2$ (`r = 4, d = 2, m = 2`) feasibility witness: exhibits
`E = PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)` failing the parallelogram law, together with
distinct closed convex halfspaces `C_0, C_1`, weights `![1 / 2, 1 / 2]`, and nontrivial inertial
parameters jointly satisfying all hypotheses and conclusions of `bregmanHybrid_main` and
`averagedBregmanOp_main`. -/
theorem exists_averagedBregmanOp_l4_fin_two_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (f : E → ℝ) (T : E → E) (C : Fin 2 → Set E) (lam : Fin 2 → ℝ)
      (α : ℕ → ℝ) (αBar : ℝ) (β : ℕ → ℝ) (v₀ : E),
      (∃ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ∧
      C 0 ≠ C 1 ∧ (⋂ i : Fin 2, C i).Nonempty ∧ (∀ i : Fin 2, IsClosed (C i)) ∧
      (∀ i : Fin 2, Convex ℝ (C i)) ∧ v₀ ∉ ⋂ i : Fin 2, C i ∧
      (∀ i : Fin 2, 0 < lam i) ∧ (∑ i : Fin 2, lam i = 1) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
      IsAdmissibleBregmanGenerator f ∧
      (∀ T₀ ∈ ({T} : Set (E → E)), HasClosedGraph T₀) ∧
      IsClosed (commonFixedPoints {T}) ∧ Convex ℝ (commonFixedPoints {T}) ∧
      SatisfiesNSTCondition (fun _ ↦ T) {T} ∧
      HasVanishingBregmanFejerError f (fun _ ↦ T) (commonFixedPoints {T}) (fun _ ↦ 0) ∧
      αBar < 1 ∧ (∀ k : ℕ, 1 ≤ k → 0 ≤ α k ∧ α k ≤ αBar) ∧
      Bornology.IsBounded (β '' Set.Ici 1) ∧
      Continuous T ∧ Function.fixedPoints T = ⋂ i : Fin 2, C i ∧
      (∀ x : E, ∀ p ∈ ⋂ i : Fin 2, C i,
        bregmanDivergence f p (T x) ≤
          bregmanDivergence f p x -
            ∑ i : Fin 2, lam i * bregmanDivergence f (bregmanProj f (C i) x) x) ∧
      Tendsto (bregmanHybridV f (fun _ ↦ T) (fun _ ↦ 0) α β v₀) atTop
        (𝓝 (bregmanProj f (⋂ i : Fin 2, C i) v₀)) := by
  have : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) := fact_one_le_ofReal (by norm_num : (1 : ℝ) < 4)
  let E := PiLp (ENNReal.ofReal (4 : ℝ)) (fun _ : Fin 2 ↦ ℝ)
  let C : Fin 2 → Set E := ![{x : E | 0 ≤ x 0}, {x : E | 0 ≤ x 1}]
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let T := averagedBregmanOp (4 : ℝ) C lam
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let v₀ : E := WithLp.toLp (ENNReal.ofReal (4 : ℝ)) ![-1, -1]
  have hr : (1 : ℝ) < 4 := by norm_num
  have hnonHilb : ∃ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    let e₀ : E := WithLp.toLp (ENNReal.ofReal (4 : ℝ)) ![1, 0]
    let e₁ : E := WithLp.toLp (ENNReal.ofReal (4 : ℝ)) ![0, 1]
    have hnorm4 : ∀ (z : E) (a b : ℝ), z 0 = a → z 1 = b → (‖z‖ ^ 2) ^ 2 = a ^ 4 + b ^ 4 := by
      intro z a b h0 h1
      have h := piLp_norm_rpow_eq_sum hr z
      rw [Fin.sum_univ_two] at h
      have h' : ‖z‖ ^ 4 = |z 0| ^ 4 + |z 1| ^ 4 := by
        simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using h
      rw [h0, h1] at h'
      have hsq : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [hsq a, hsq b] at h'
      linarith [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring]
    have hsq_one : ∀ (t : ℝ), 0 ≤ t → t ^ 2 = 1 → t = 1 := fun t ht hsq ↦
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (t - 1) * (t + 1) = 0)).resolve_right
        (by positivity))
    have he₀ : ‖e₀‖ ^ 2 = 1 := hsq_one (‖e₀‖ ^ 2) (sq_nonneg _)
      (by simpa using hnorm4 e₀ 1 0 (by simp [e₀]) (by simp [e₀]))
    have he₁ : ‖e₁‖ ^ 2 = 1 := hsq_one (‖e₁‖ ^ 2) (sq_nonneg _)
      (by simpa using hnorm4 e₁ 0 1 (by simp [e₁]) (by simp [e₁]))
    have hadd : (‖e₀ + e₁‖ ^ 2) ^ 2 = 2 := by
      have h := hnorm4 (e₀ + e₁) 1 1
        (by rw [WithLp.ofLp_add]; simp [e₀, e₁]) (by rw [WithLp.ofLp_add]; simp [e₀, e₁])
      norm_num at h
      exact h
    have hsub : (‖e₀ - e₁‖ ^ 2) ^ 2 = 2 := by
      have h := hnorm4 (e₀ - e₁) 1 (-1)
        (by rw [WithLp.ofLp_sub]; simp [e₀, e₁]) (by rw [WithLp.ofLp_sub]; simp [e₀, e₁])
      norm_num at h
      exact h
    refine ⟨e₀, e₁, fun hpar ↦ ?_⟩
    rw [he₀, he₁] at hpar
    have hsq_eq : ‖e₀ + e₁‖ ^ 2 = ‖e₀ - e₁‖ ^ 2 := by nlinarith
    have hval : ‖e₀ + e₁‖ ^ 2 = 2 := by linarith
    rw [hval] at hadd
    norm_num at hadd
  have hC_closed : ∀ i : Fin 2, IsClosed (C i) := Fin.forall_fin_two.mpr
    ⟨(closed_and_convex_nonneg_coord 0).1, (closed_and_convex_nonneg_coord 1).1⟩
  have hC_conv : ∀ i : Fin 2, Convex ℝ (C i) := Fin.forall_fin_two.mpr
    ⟨(closed_and_convex_nonneg_coord 0).2, (closed_and_convex_nonneg_coord 1).2⟩
  have hlam_pos : ∀ i : Fin 2, 0 < lam i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [lam], by norm_num [lam]⟩
  have hlam_sum : ∑ i : Fin 2, lam i = 1 := by rw [Fin.sum_univ_two]; norm_num [lam]
  have hC_inter : (⋂ i : Fin 2, C i).Nonempty :=
    ⟨0, Set.mem_iInter.mpr (Fin.forall_fin_two.mpr ⟨by simp [C], by simp [C]⟩)⟩
  obtain ⟨hCont, hFix, hStrict, hMainHyps, -⟩ :=
    averagedBregmanOp_main hr hC_inter hC_closed hC_conv hlam_pos hlam_sum
  have hfeas := averagedBregmanOp_piLp_fin_two_feasible hr
  refine ⟨E, inferInstance, inferInstance, powerGenerator (4 : ℝ), T, C, lam,
    α, (1 / 2 : ℝ), β, v₀, hnonHilb, hfeas.1, hC_inter, hC_closed, hC_conv, hfeas.2.2.1,
    hlam_pos, hlam_sum, piLp_surjective_inclusionInDoubleDual hr 2,
    isAdmissibleBregmanGenerator_powerGenerator hr 2, hMainHyps.1, hMainHyps.2.1,
    hMainHyps.2.2.1, hMainHyps.2.2.2.1, hMainHyps.2.2.2.2, by norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, isBounded_inv_succ, hCont, hFix, hStrict,
    hfeas.2.2.2.2.2.2⟩

end ConcreteWitness

end Papers.arxiv_2606_00528
