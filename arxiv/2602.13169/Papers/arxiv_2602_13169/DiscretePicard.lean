module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.RegularityAndDiscretization
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Implicit Discrete MFG System and Damped Picard Iteration

This module formalizes Eq. (D.1) and Algorithm 2 from `arXiv:2602.13169v1` on top of
`discreteTimeGrid` and
`discreteStepSize` in `Papers.arxiv_2602_13169.RegularityAndDiscretization`.

In Eq. (D.1), the backward HJB equation is implicit in the earlier grid value `u_i`:
`u_{i+1}(x) - u_i(x) = -Δt * H̄(x, μ_{i+1}, Δ_x u_i)`. We solve this nonlinear step
unconditionally for all `0 ≤ Δt` (without any CFL smallness constraint) via a shifted Banach
contraction on `(Fin d → ℝ, ‖·‖_∞)` and show that fixed points of both `picardMuMap` and
`picardUMap` yield exact solutions to `IsDiscreteMFGSolution`. We also formalize damped Picard
convergence (`dampedPicardIter`) and verify the literal `alg:picard` line-8 indexing stall
erratum.

## Main declarations

- `Papers.arxiv_2602_13169.FiniteStateMFG.existsUnique_implicitBackwardHJBStep`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.implicitBackwardHJBStep`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.implicitBackwardHJBStep_spec`:
  unconditional existence and uniqueness of the implicit Eq. (D.1) backward HJB step.
- `Papers.arxiv_2602_13169.FiniteStateMFG.backwardHJBSweep`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.forwardKFPSweep`,
  `Papers.arxiv_2602_13169.IsDiscreteMFGSolution`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.picardMuMap`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.picardUMap`:
  discrete sweeps, Eq. (D.1) solution predicate, and Picard operators on `μ` and `u`.
- `Papers.arxiv_2602_13169.FiniteStateMFG.isDiscreteMFGSolution_of_isFixedPt`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.isDiscreteMFGSolution_of_isFixedPt_u`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.forwardKFPSweep_mem_probSimplexSet`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.contractingWith_picardMuMap`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.contractingWith_picardUMap`:
  fixed-point correspondence, CFL simplex preservation, and Banach contraction convergence.
- `Papers.arxiv_2602_13169.dampedMu`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.dampedPicardIter`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.tendsto_dampedPicardIter_of_contractingWith`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.tendsto_dampedPicardU_of_contractingWith`,
  `Papers.arxiv_2602_13169.literalAlgPicardState`,
  `Papers.arxiv_2602_13169.literal_alg_picard_stalls_at_zero_damping`,
  `Papers.arxiv_2602_13169.literal_alg_picard_nonzero_residual_counterexample`:
  damped Picard convergence and compiling counterexample for the `alg:picard` line-8 typo.

## Source correspondence

- Appendix D, Eq. (D.1) and
  Algorithm 2: all declarations above.

## Formalization Notes

- Appendix D (`main.tex:809`, `822–825`, `838`): `main.tex:809` writes `Δt := 1 / M` instead of
  `T / M`, and `alg:picard` line 8 writes `μ^{(k)}` instead of `μ^{(k+1)}`, stalling after one
  iteration at `δ = 0`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2602_13169

private noncomputable def hjbStepOp {d : ℕ} (M : FiniteStateMFG d) (dt lam : ℝ)
    (w ν : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun x ↦ (w.ofLp x + dt * M.runningMeanFieldCost x ν +
    dt * (M.hamiltonian x (discreteGrad (WithLp.toLp 2 v) x) + lam * v x)) / (1 + dt * lam)

private theorem hjbStepOp_eq_self_iff {d : ℕ} (M : FiniteStateMFG d) {dt lam : ℝ}
    (hdt : 0 ≤ dt) (hlam : 0 ≤ lam) (w ν : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    hjbStepOp M dt lam w ν v = v ↔
      ∀ x : Fin d, w.ofLp x - v x =
        -dt * M.extHamiltonian x ν (discreteGrad (WithLp.toLp 2 v) x) := by
  have hden : 0 < 1 + dt * lam := by nlinarith
  constructor
  · intro h x
    have hx := congrFun h x
    dsimp only [hjbStepOp] at hx
    rw [div_eq_iff hden.ne'] at hx
    rw [FiniteStateMFG.extHamiltonian_def]
    linarith
  · intro h
    ext x
    have hx := h x
    rw [FiniteStateMFG.extHamiltonian_def] at hx
    dsimp only [hjbStepOp]
    rw [div_eq_iff hden.ne']
    linarith

private theorem shifted_hamiltonian_lipschitz_pi {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {a_u : ℝ} (ha_u : ∀ a ∈ M.rateSet, a ≤ a_u) (x : Fin d) (v₁ v₂ : Fin d → ℝ) :
    let lam : ℝ := (d : ℝ) * max a_u 0
    |(M.hamiltonian x (discreteGrad (WithLp.toLp 2 v₁) x) + lam * v₁ x) -
        (M.hamiltonian x (discreteGrad (WithLp.toLp 2 v₂) x) + lam * v₂ x)| ≤
      lam * dist v₁ v₂ := by
  intro lam
  have ha0 : 0 ≤ max a_u 0 := le_max_right a_u 0
  have hhalf : ∀ u₁ u₂ : Fin d → ℝ,
      (M.hamiltonian x (discreteGrad (WithLp.toLp 2 u₁) x) + lam * u₁ x) -
        (M.hamiltonian x (discreteGrad (WithLp.toLp 2 u₂) x) + lam * u₂ x) ≤
        lam * dist u₁ u₂ := by
    intro u₁ u₂
    obtain ⟨a, ha_mem, ha_eq, _⟩ := M.exists_mem_admissibleRateVec_hamiltonian_eq
      hA_ne hA_comp x (hf_cont x) (discreteGrad (WithLp.toLp 2 u₂) x)
    have hle := M.hamiltonian_le hA_comp x (hf_cont x) (discreteGrad (WithLp.toLp 2 u₁) x) ha_mem
    have hsum_le : ∑ y ∈ Finset.univ.erase x, a.ofLp y ≤ lam := by
      calc ∑ y ∈ Finset.univ.erase x, a.ofLp y
        _ ≤ ∑ _y ∈ Finset.univ.erase x, max a_u 0 := Finset.sum_le_sum fun y hy ↦
            (ha_u (a.ofLp y) (ha_mem.1 y (Finset.ne_of_mem_erase hy))).trans (le_max_left a_u 0)
        _ = ((Finset.univ.erase x).card : ℝ) * max a_u 0 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * max a_u 0 := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))) ha0
    have hdiff_sum : (∑ y ∈ Finset.univ.erase x, a.ofLp y * (u₁ y - u₁ x)) -
        (∑ y ∈ Finset.univ.erase x, a.ofLp y * (u₂ y - u₂ x)) =
        (∑ y ∈ Finset.univ.erase x, a.ofLp y * (u₁ y - u₂ y)) -
          (∑ y ∈ Finset.univ.erase x, a.ofLp y) * (u₁ x - u₂ x) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hD : ∀ z : Fin d, u₁ z - u₂ z ≤ dist u₁ u₂ := fun z ↦
      (le_abs_self _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist u₁ u₂ z)
    have h1 : ∑ y ∈ Finset.univ.erase x, a.ofLp y * (u₁ y - u₂ y) ≤
        (∑ y ∈ Finset.univ.erase x, a.ofLp y) * dist u₁ u₂ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hD y)
        (hA_nonneg (ha_mem.1 y (Finset.ne_of_mem_erase hy)))
    have h2 : (lam - ∑ y ∈ Finset.univ.erase x, a.ofLp y) * (u₁ x - u₂ x) ≤
        (lam - ∑ y ∈ Finset.univ.erase x, a.ofLp y) * dist u₁ u₂ :=
      mul_le_mul_of_nonneg_left (hD x) (sub_nonneg.mpr hsum_le)
    simp only [discreteGrad_ofLp] at ha_eq hle
    linarith
  have h1 := hhalf v₁ v₂
  have h2 := hhalf v₂ v₁
  rw [dist_comm] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem contractingWith_hjbStepOp {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {dt a_u : ℝ} (hdt : 0 ≤ dt) (ha_u : ∀ a ∈ M.rateSet, a ≤ a_u)
    (w ν : EuclideanSpace ℝ (Fin d)) :
    let lam : ℝ := (d : ℝ) * max a_u 0
    ContractingWith ((dt * lam / (1 + dt * lam)).toNNReal) (hjbStepOp M dt lam w ν) := by
  intro lam
  have hlam : 0 ≤ lam := mul_nonneg (Nat.cast_nonneg d) (le_max_right a_u 0)
  have hdt_lam : 0 ≤ dt * lam := mul_nonneg hdt hlam
  have hden : 0 < 1 + dt * lam := by linarith
  have hK_lt : (dt * lam / (1 + dt * lam)).toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg hdt_lam hden.le), NNReal.coe_one,
      div_lt_one hden]
    linarith
  refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (div_nonneg hdt_lam hden.le),
    dist_pi_le_iff (mul_nonneg (div_nonneg hdt_lam hden.le) dist_nonneg)]
  intro x
  rw [Real.dist_eq]
  have hdiff : hjbStepOp M dt lam w ν v₁ x - hjbStepOp M dt lam w ν v₂ x =
      dt * ((M.hamiltonian x (discreteGrad (WithLp.toLp 2 v₁) x) + lam * v₁ x) -
        (M.hamiltonian x (discreteGrad (WithLp.toLp 2 v₂) x) + lam * v₂ x)) /
        (1 + dt * lam) := by
    dsimp only [hjbStepOp]; ring
  rw [hdiff, abs_div, abs_of_pos hden, abs_mul, abs_of_nonneg hdt]
  have hsh := shifted_hamiltonian_lipschitz_pi M hA_ne hA_comp hA_nonneg hf_cont ha_u x v₁ v₂
  calc dt * |(M.hamiltonian x (discreteGrad (WithLp.toLp 2 v₁) x) + lam * v₁ x) -
          (M.hamiltonian x (discreteGrad (WithLp.toLp 2 v₂) x) + lam * v₂ x)| / (1 + dt * lam)
    _ ≤ dt * (lam * dist v₁ v₂) / (1 + dt * lam) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsh hdt) hden.le
    _ = dt * lam / (1 + dt * lam) * dist v₁ v₂ := by ring

/-- **Unconditional existence and uniqueness for the implicit backward HJB step** of
`\eqref{eqn:time-disc-mfg}`: for any `dt ≥ 0` (with no CFL bound), nonempty compact
`M.rateSet ⊆ Ici 0`, continuous `M.runningActionCost`, and vectors `w, ν`, there exists a
unique `v : EuclideanSpace ℝ (Fin d)` solving `w_x - v_x = -dt * H̄(x, ν, Δ_x v)`. -/
theorem FiniteStateMFG.existsUnique_implicitBackwardHJBStep {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {dt : ℝ} (hdt : 0 ≤ dt) (w ν : EuclideanSpace ℝ (Fin d)) :
    ∃! v : EuclideanSpace ℝ (Fin d),
      ∀ x : Fin d, w.ofLp x - v.ofLp x = -dt * M.extHamiltonian x ν (discreteGrad v x) := by
  obtain ⟨a_u, ha_u⟩ := hA_comp.bddAbove
  let lam : ℝ := (d : ℝ) * max a_u 0
  have hlam : 0 ≤ lam := mul_nonneg (Nat.cast_nonneg d) (le_max_right a_u 0)
  have hcontr := contractingWith_hjbStepOp M hA_ne hA_comp hA_nonneg hf_cont hdt ha_u w ν
  let v_pi := hcontr.fixedPoint (hjbStepOp M dt lam w ν)
  have hfix : IsFixedPt (hjbStepOp M dt lam w ν) v_pi := hcontr.fixedPoint_isFixedPt
  refine ⟨WithLp.toLp 2 v_pi, ?_, fun v' hv' ↦ ?_⟩
  · exact (hjbStepOp_eq_self_iff M hdt hlam w ν v_pi).mp hfix.eq
  · have hfix' : IsFixedPt (hjbStepOp M dt lam w ν) (fun x ↦ v'.ofLp x) :=
      (hjbStepOp_eq_self_iff M hdt hlam w ν (fun x ↦ v'.ofLp x)).mpr fun x ↦ by
        simpa [WithLp.toLp] using hv' x
    have heq := hcontr.fixedPoint_unique hfix'
    ext x
    exact congrFun heq x

/-- Unconditional implicit backward HJB time step solving Eq. (D.1) for `u_i` given `w = u_{i+1}`
and `ν = μ_{i+1}`. -/
noncomputable def FiniteStateMFG.implicitBackwardHJBStep {d : ℕ} (M : FiniteStateMFG d)
    (dt : ℝ) (w ν : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ v : EuclideanSpace ℝ (Fin d),
      ∀ x : Fin d, w.ofLp x - v.ofLp x = -dt * M.extHamiltonian x ν (discreteGrad v x)
    then Classical.choose h else w

/-- Specification of `FiniteStateMFG.implicitBackwardHJBStep`: whenever `0 ≤ dt`, `M.rateSet` is
nonempty compact nonnegative, and `M.runningActionCost` is continuous,
`v := M.implicitBackwardHJBStep dt w ν` satisfies `w_x - v_x = -dt * H̄(x, ν, Δ_x v)` for every
`x : Fin d`. -/
theorem FiniteStateMFG.implicitBackwardHJBStep_spec {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {dt : ℝ} (hdt : 0 ≤ dt) (w ν : EuclideanSpace ℝ (Fin d)) :
    ∀ x : Fin d,
      w.ofLp x - (M.implicitBackwardHJBStep dt w ν).ofLp x =
        -dt * M.extHamiltonian x ν (discreteGrad (M.implicitBackwardHJBStep dt w ν) x) := by
  classical
  obtain ⟨v, hv, _⟩ :=
    M.existsUnique_implicitBackwardHJBStep hA_ne hA_comp hA_nonneg hf_cont hdt w ν
  have hex : ∃ u : EuclideanSpace ℝ (Fin d),
      ∀ x : Fin d, w.ofLp x - u.ofLp x = -dt * M.extHamiltonian x ν (discreteGrad u x) := ⟨v, hv⟩
  unfold FiniteStateMFG.implicitBackwardHJBStep
  split_ifs
  exact Classical.choose_spec hex

/-- Continuity of `M.implicitBackwardHJBStep dt w ν` at `(w, ν)` whenever `M.runningMeanFieldCost x`
is continuous at `ν` for all `x`. -/
theorem FiniteStateMFG.continuousAt_implicitBackwardHJBStep {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {dt : ℝ} (hdt : 0 ≤ dt) {ν₀ : EuclideanSpace ℝ (Fin d)}
    (hF_cont : ∀ x : Fin d, ContinuousAt (M.runningMeanFieldCost x) ν₀)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      M.implicitBackwardHJBStep dt p.1 p.2) (w₀, ν₀) := by
  obtain ⟨a_u, ha_u⟩ := hA_comp.bddAbove
  let lam : ℝ := (d : ℝ) * max a_u 0
  have hlam : 0 ≤ lam := mul_nonneg (Nat.cast_nonneg d) (le_max_right a_u 0)
  have hden : 0 < 1 + dt * lam := by nlinarith
  have hcontr₀ := contractingWith_hjbStepOp M hA_ne hA_comp hA_nonneg hf_cont hdt ha_u w₀ ν₀
  let K_step : ℝ := dt * lam / (1 + dt * lam)
  have hK_lt : K_step < 1 := by
    rw [div_lt_one hden]; linarith
  have hone_sub : 1 - K_step = 1 / (1 + dt * lam) := by
    dsimp only [K_step]; field_simp [hden.ne']; ring
  let modF : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖p.1 - w₀‖ + dt * ∑ x : Fin d, |M.runningMeanFieldCost x p.2 - M.runningMeanFieldCost x ν₀|
  have hmodF_nn : ∀ p, 0 ≤ modF p := fun p ↦
    add_nonneg (norm_nonneg _)
      (mul_nonneg hdt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hLip_step : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      dist (M.implicitBackwardHJBStep dt p.1 p.2) (M.implicitBackwardHJBStep dt w₀ ν₀) ≤
        Real.sqrt (d : ℝ) * (1 + dt * lam) * modF p := by
    intro p
    let v : Fin d → ℝ := fun x ↦ (M.implicitBackwardHJBStep dt p.1 p.2).ofLp x
    let v₀ : Fin d → ℝ := fun x ↦ (M.implicitBackwardHJBStep dt w₀ ν₀).ofLp x
    have hv : IsFixedPt (hjbStepOp M dt lam p.1 p.2) v :=
      (hjbStepOp_eq_self_iff M hdt hlam p.1 p.2 v).mpr fun x ↦ by
        simpa [v] using M.implicitBackwardHJBStep_spec hA_ne hA_comp hA_nonneg hf_cont hdt p.1 p.2 x
    have hv₀ : IsFixedPt (hjbStepOp M dt lam w₀ ν₀) v₀ :=
      (hjbStepOp_eq_self_iff M hdt hlam w₀ ν₀ v₀).mpr fun x ↦ by
        simpa [v₀] using
          M.implicitBackwardHJBStep_spec hA_ne hA_comp hA_nonneg hf_cont hdt w₀ ν₀ x
    have hcontr_p := contractingWith_hjbStepOp M hA_ne hA_comp hA_nonneg hf_cont hdt ha_u p.1 p.2
    have h1 : dist (hjbStepOp M dt lam p.1 p.2 v) (hjbStepOp M dt lam p.1 p.2 v₀) ≤
        K_step * dist v v₀ := by
      have h := hcontr_p.2.dist_le_mul v v₀
      rwa [Real.coe_toNNReal _ (div_nonneg (mul_nonneg hdt hlam) hden.le)] at h
    have h2 : dist (hjbStepOp M dt lam p.1 p.2 v₀) (hjbStepOp M dt lam w₀ ν₀ v₀) ≤ modF p := by
      rw [dist_pi_le_iff (hmodF_nn p)]
      intro x
      rw [Real.dist_eq]
      have hdiff : hjbStepOp M dt lam p.1 p.2 v₀ x - hjbStepOp M dt lam w₀ ν₀ v₀ x =
          ((p.1.ofLp x - w₀.ofLp x) +
            dt * (M.runningMeanFieldCost x p.2 - M.runningMeanFieldCost x ν₀)) /
            (1 + dt * lam) := by
        dsimp only [hjbStepOp]; ring
      rw [hdiff, abs_div, abs_of_pos hden]
      have hnum : |(p.1.ofLp x - w₀.ofLp x) +
            dt * (M.runningMeanFieldCost x p.2 - M.runningMeanFieldCost x ν₀)| ≤ modF p := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p.1 - w₀) x
        · rw [abs_mul, abs_of_nonneg hdt]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum
              (f := fun y : Fin d ↦ |M.runningMeanFieldCost y p.2 - M.runningMeanFieldCost y ν₀|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))
            hdt
      exact (div_le_self (abs_nonneg _) (by linarith [mul_nonneg hdt hlam])).trans hnum
    have htri : dist v v₀ ≤ K_step * dist v v₀ + modF p := by
      calc dist v v₀
        _ = dist (hjbStepOp M dt lam p.1 p.2 v) (hjbStepOp M dt lam w₀ ν₀ v₀) := by
            rw [hv.eq, hv₀.eq]
        _ ≤ dist (hjbStepOp M dt lam p.1 p.2 v) (hjbStepOp M dt lam p.1 p.2 v₀) +
              dist (hjbStepOp M dt lam p.1 p.2 v₀) (hjbStepOp M dt lam w₀ ν₀ v₀) :=
            dist_triangle _ _ _
        _ ≤ K_step * dist v v₀ + modF p := add_le_add h1 h2
    have hpi_le : dist v v₀ ≤ (1 + dt * lam) * modF p := by
      have hsub : (1 - K_step) * dist v v₀ ≤ modF p := by linarith
      rw [hone_sub, one_div, inv_mul_le_iff₀ hden] at hsub
      simpa [mul_comm] using hsub
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) hden.le) (hmodF_nn p)),
      EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ x : Fin d, ((M.implicitBackwardHJBStep dt p.1 p.2 -
            M.implicitBackwardHJBStep dt w₀ ν₀).ofLp x) ^ 2
      _ ≤ ∑ _x : Fin d, (dist v v₀) ^ 2 := Finset.sum_le_sum fun x _ ↦ by
          rw [← sq_abs]
          exact sq_le_sq₀ (abs_nonneg _) dist_nonneg |>.mpr (by
            simpa [v, v₀, PiLp.sub_apply, Real.dist_eq] using dist_le_pi_dist v v₀ x)
      _ = (d : ℝ) * (dist v v₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ((1 + dt * lam) * modF p) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hpi_le 2) (Nat.cast_nonneg d)
      _ = (d : ℝ) * (1 + dt * lam) ^ 2 * (modF p) ^ 2 := by ring
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hRHS_tend : Tendsto (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (d : ℝ) * (1 + dt * lam) * modF p) (𝓝 (w₀, ν₀)) (𝓝 0) := by
    have ht1 : Tendsto (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1 - w₀‖) (𝓝 (w₀, ν₀)) (𝓝 0) := by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖p.1 - w₀‖) := (continuous_fst.sub continuous_const).norm
      simpa using (hc.continuousAt (x := (w₀, ν₀))).tendsto
    have ht2 : ∀ x : Fin d, Tendsto
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |M.runningMeanFieldCost x p.2 - M.runningMeanFieldCost x ν₀|) (𝓝 (w₀, ν₀)) (𝓝 0) :=
      fun x ↦ by
        have hcomp : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            M.runningMeanFieldCost x p.2) (w₀, ν₀) :=
          (hF_cont x).comp (continuous_snd.continuousAt (x := (w₀, ν₀)))
        have hsub : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            |M.runningMeanFieldCost x p.2 - M.runningMeanFieldCost x ν₀|) (w₀, ν₀) :=
          (hcomp.sub (continuousAt_const (y := M.runningMeanFieldCost x ν₀))).abs
        simpa using hsub.tendsto
    have hsum : Tendsto (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ x : Fin d, |M.runningMeanFieldCost x p.2 - M.runningMeanFieldCost x ν₀|)
        (𝓝 (w₀, ν₀)) (𝓝 0) := by
      have hfin : ∀ s : Finset (Fin d), Tendsto
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ∑ x ∈ s, |M.runningMeanFieldCost x p.2 - M.runningMeanFieldCost x ν₀|)
          (𝓝 (w₀, ν₀)) (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa using (ht2 a).add ih
      exact hfin Finset.univ
    have hmod_tend : Tendsto modF (𝓝 (w₀, ν₀)) (𝓝 0) := by
      simpa [modF] using ht1.add (tendsto_const_nhds.mul hsum)
    simpa using tendsto_const_nhds.mul hmod_tend
  have hev := hRHS_tend.eventually (gt_mem_nhds hε)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  exact ⟨δ, hδ, fun {p} hp ↦ (hLip_step p).trans_lt (hball hp)⟩

/-- Implicit backward time-discretized HJB sweep of Eq. (D.1) (`\eqref{eqn:time-disc-mfg}`) from
a discrete measure trajectory `μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)`: sets
`u_N(x) = g(x, μ_N)` and solves `u_{i+1}(x) - u_i(x) = -Δt * H̄(x, μ_{i+1}, Δ_x u_i)` backward
for `i = N-1, ..., 0`. -/
noncomputable def FiniteStateMFG.backwardHJBSweep {d : ℕ} (M : FiniteStateMFG d) (N : ℕ)
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  let dt := discreteStepSize M.horizon N
  Fin.reverseInduction
    (WithLp.toLp 2 (fun x : Fin d ↦ M.terminalCost x (μ (Fin.last N))))
    (fun i u_next ↦ M.implicitBackwardHJBStep dt u_next (μ i.succ))

/-- Explicit forward Euler KFP sweep of Eq. (D.1) (`\eqref{eqn:time-disc-mfg}`) from initial
distribution `η : ProbSimplex d` using a discrete value trajectory `u`: sets `μ_0 = η` and
`μ_{i+1}(x) = μ_i(x) + Δt * ∑_y μ_i(y) γ*_x(y, Δ_y u_{i+1})`. -/
noncomputable def FiniteStateMFG.forwardKFPSweep {d : ℕ} (M : FiniteStateMFG d) (N : ℕ)
    (η : ProbSimplex d) (u : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  let dt := discreteStepSize M.horizon N
  Fin.induction
    (η : EuclideanSpace ℝ (Fin d))
    (fun i μ_cur ↦ WithLp.toLp 2 (fun x : Fin d ↦
      μ_cur.ofLp x +
        dt * ∑ y : Fin d, μ_cur.ofLp y * (M.rateSelector y (discreteGrad (u i.succ) y)).ofLp x))

/-- Damped measure update `δ • μ̃ + (1 - δ) • μ` for Picard iteration (`alg:picard`). -/
def dampedMu {d N : ℕ} (δ : ℝ) (μ_tilde μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ δ • μ_tilde i + (1 - δ) • μ i

/-- Predicate characterizing an exact solution `(u, μ)` to the literal time-discretized MFG system
`\eqref{eqn:time-disc-mfg}` on `N` steps starting from `η : ProbSimplex d`. -/
def IsDiscreteMFGSolution {d : ℕ} (M : FiniteStateMFG d) (N : ℕ) (η : ProbSimplex d)
    (u μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  let dt := discreteStepSize M.horizon N
  μ 0 = (η : EuclideanSpace ℝ (Fin d)) ∧
    (∀ x : Fin d, (u (Fin.last N)).ofLp x = M.terminalCost x (μ (Fin.last N))) ∧
    (∀ i : Fin N, ∀ x : Fin d,
      (u i.succ).ofLp x - (u i.castSucc).ofLp x =
        -dt * M.extHamiltonian x (μ i.succ) (discreteGrad (u i.castSucc) x)) ∧
    ∀ i : Fin N, ∀ x : Fin d,
      (μ i.succ).ofLp x - (μ i.castSucc).ofLp x =
        dt * ∑ y : Fin d, (μ i.castSucc).ofLp y *
          (M.rateSelector y (discreteGrad (u i.succ) y)).ofLp x

/-- Defining equality for `IsDiscreteMFGSolution`. -/
theorem isDiscreteMFGSolution_def {d : ℕ} (M : FiniteStateMFG d) (N : ℕ) (η : ProbSimplex d)
    (u μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    IsDiscreteMFGSolution M N η u μ =
      (μ 0 = (η : EuclideanSpace ℝ (Fin d)) ∧
        (∀ x : Fin d, (u (Fin.last N)).ofLp x = M.terminalCost x (μ (Fin.last N))) ∧
        (∀ i : Fin N, ∀ x : Fin d,
          (u i.succ).ofLp x - (u i.castSucc).ofLp x =
            -(discreteStepSize M.horizon N) *
              M.extHamiltonian x (μ i.succ) (discreteGrad (u i.castSucc) x)) ∧
        ∀ i : Fin N, ∀ x : Fin d,
          (μ i.succ).ofLp x - (μ i.castSucc).ofLp x =
            discreteStepSize M.horizon N *
              ∑ y : Fin d, (μ i.castSucc).ofLp y *
                (M.rateSelector y (discreteGrad (u i.succ) y)).ofLp x) := rfl

/-- Undamped discrete Picard operator on discrete measure trajectories:
`picardMuMap M N η μ = M.forwardKFPSweep N η (M.backwardHJBSweep N μ)`. -/
noncomputable def FiniteStateMFG.picardMuMap {d : ℕ} (M : FiniteStateMFG d) (N : ℕ)
    (η : ProbSimplex d) (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  M.forwardKFPSweep N η (M.backwardHJBSweep N μ)

/-- Undamped discrete Picard operator on discrete value trajectories (`main.tex:820`,
`u^{(i)} ↦ u^{(i+1)}`): `picardUMap M N η u = M.backwardHJBSweep N (M.forwardKFPSweep N η u)`. -/
noncomputable def FiniteStateMFG.picardUMap {d : ℕ} (M : FiniteStateMFG d) (N : ℕ)
    (η : ProbSimplex d) (u : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  M.backwardHJBSweep N (M.forwardKFPSweep N η u)

private theorem backwardHJBSweep_satisfies_hjb {d : ℕ} (M : FiniteStateMFG d) (N : ℕ)
    (hT : 0 ≤ M.horizon) (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    let u := M.backwardHJBSweep N μ
    (∀ x : Fin d, (u (Fin.last N)).ofLp x = M.terminalCost x (μ (Fin.last N))) ∧
    (∀ i : Fin N, ∀ x : Fin d,
      (u i.succ).ofLp x - (u i.castSucc).ofLp x =
        -(discreteStepSize M.horizon N) *
          M.extHamiltonian x (μ i.succ) (discreteGrad (u i.castSucc) x)) := by
  have hdt : 0 ≤ discreteStepSize M.horizon N := div_nonneg hT (Nat.cast_nonneg N)
  refine ⟨fun x ↦ by simp [FiniteStateMFG.backwardHJBSweep], fun i x ↦ ?_⟩
  have hrec : M.backwardHJBSweep N μ i.castSucc =
      M.implicitBackwardHJBStep (discreteStepSize M.horizon N)
        (M.backwardHJBSweep N μ i.succ) (μ i.succ) :=
    Fin.reverseInduction_castSucc i
  rw [hrec]
  exact M.implicitBackwardHJBStep_spec hA_ne hA_comp hA_nonneg hf_cont hdt
    (M.backwardHJBSweep N μ i.succ) (μ i.succ) x

/-- Every fixed point `μ` of `M.picardMuMap N η` yields a solution `(M.backwardHJBSweep N μ, μ)`
to `IsDiscreteMFGSolution M N η`. -/
theorem FiniteStateMFG.isDiscreteMFGSolution_of_isFixedPt {d : ℕ} (M : FiniteStateMFG d)
    (hT : 0 ≤ M.horizon) (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {N : ℕ} {η : ProbSimplex d} {μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    (hfix : IsFixedPt (M.picardMuMap N η) μ) :
    IsDiscreteMFGSolution M N η (M.backwardHJBSweep N μ) μ := by
  let u := M.backwardHJBSweep N μ
  have hμ_eq : M.forwardKFPSweep N η u = μ := hfix.eq
  obtain ⟨huT, huhjb⟩ := backwardHJBSweep_satisfies_hjb M N hT hA_ne hA_comp hA_nonneg hf_cont μ
  refine ⟨?_, huT, huhjb, fun i x ↦ ?_⟩
  · rw [← hμ_eq]; rfl
  · have hrec : M.forwardKFPSweep N η u i.succ = WithLp.toLp 2 (fun z : Fin d ↦
        (M.forwardKFPSweep N η u i.castSucc).ofLp z +
          discreteStepSize M.horizon N *
            ∑ y : Fin d, (M.forwardKFPSweep N η u i.castSucc).ofLp y *
              (M.rateSelector y (discreteGrad (u i.succ) y)).ofLp z) := rfl
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp x) hrec
    change (M.forwardKFPSweep N η u i.succ).ofLp x =
      (M.forwardKFPSweep N η u i.castSucc).ofLp x +
        discreteStepSize M.horizon N *
          ∑ y : Fin d, (M.forwardKFPSweep N η u i.castSucc).ofLp y *
            (M.rateSelector y (discreteGrad (u i.succ) y)).ofLp x at hcoord
    rw [hμ_eq] at hcoord
    linarith

/-- Every fixed point `u` of `M.picardUMap N η` yields a solution `(u, M.forwardKFPSweep N η u)`
to `IsDiscreteMFGSolution M N η`. -/
theorem FiniteStateMFG.isDiscreteMFGSolution_of_isFixedPt_u {d : ℕ} (M : FiniteStateMFG d)
    (hT : 0 ≤ M.horizon) (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {N : ℕ} {η : ProbSimplex d} {u : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    (hfix : IsFixedPt (M.picardUMap N η) u) :
    IsDiscreteMFGSolution M N η u (M.forwardKFPSweep N η u) := by
  let μ := M.forwardKFPSweep N η u
  have hu_eq : M.backwardHJBSweep N μ = u := hfix.eq
  obtain ⟨huT, huhjb⟩ := backwardHJBSweep_satisfies_hjb M N hT hA_ne hA_comp hA_nonneg hf_cont μ
  rw [hu_eq] at huT huhjb
  refine ⟨rfl, huT, huhjb, fun i x ↦ ?_⟩
  have hrec : μ i.succ = WithLp.toLp 2 (fun z : Fin d ↦
      (μ i.castSucc).ofLp z +
        discreteStepSize M.horizon N *
          ∑ y : Fin d, (μ i.castSucc).ofLp y *
            (M.rateSelector y (discreteGrad (u i.succ) y)).ofLp z) := rfl
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp x) hrec
  change (μ i.succ).ofLp x = (μ i.castSucc).ofLp x +
    discreteStepSize M.horizon N *
      ∑ y : Fin d, (μ i.castSucc).ofLp y *
        (M.rateSelector y (discreteGrad (u i.succ) y)).ofLp x at hcoord
  linarith

/-- Discrete CFL simplex preservation: if `0 ≤ M.horizon`, `M.rateSet ⊆ Icc 0 a_u`,
`(M.horizon / N) * ((d : ℝ) - 1) * a_u ≤ 1`, and `M.rateSelector` takes values in
`AdmissibleRateVec M.rateSet y`, then `M.forwardKFPSweep N η u i ∈ probSimplexSet d` for all
`i : Fin (N + 1)`. -/
theorem FiniteStateMFG.forwardKFPSweep_mem_probSimplexSet {d : ℕ} (M : FiniteStateMFG d)
    {N : ℕ} {η : ProbSimplex d} {u : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    {a_u : ℝ} (hT : 0 ≤ M.horizon) (hA : M.rateSet ⊆ Icc 0 a_u)
    (hcfl : discreteStepSize M.horizon N * ((d : ℝ) - 1) * a_u ≤ 1)
    (hγ : ∀ y p, M.rateSelector y p ∈ AdmissibleRateVec M.rateSet y)
    (i : Fin (N + 1)) :
    M.forwardKFPSweep N η u i ∈ probSimplexSet d := by
  have hdt : 0 ≤ discreteStepSize M.horizon N := div_nonneg hT (Nat.cast_nonneg N)
  induction i using Fin.induction with
  | zero => exact η.2
  | succ j ih =>
    have hrec : M.forwardKFPSweep N η u j.succ = WithLp.toLp 2 (fun x : Fin d ↦
        (M.forwardKFPSweep N η u j.castSucc).ofLp x +
          discreteStepSize M.horizon N *
            ∑ y : Fin d, (M.forwardKFPSweep N η u j.castSucc).ofLp y *
              (M.rateSelector y (discreteGrad (u j.succ) y)).ofLp x) := rfl
    rw [hrec, mem_probSimplexSet_iff]
    let ν := M.forwardKFPSweep N η u j.castSucc
    have hν : ν ∈ probSimplexSet d := ih
    constructor
    · intro x
      change 0 ≤ ν.ofLp x + discreteStepSize M.horizon N *
        ∑ y : Fin d, ν.ofLp y * (M.rateSelector y (discreteGrad (u j.succ) y)).ofLp x
      have hsplit : ∑ y : Fin d, ν.ofLp y * (M.rateSelector y (discreteGrad (u j.succ) y)).ofLp x =
          ν.ofLp x * (M.rateSelector x (discreteGrad (u j.succ) x)).ofLp x +
            ∑ y ∈ Finset.univ.erase x,
              ν.ofLp y * (M.rateSelector y (discreteGrad (u j.succ) y)).ofLp x :=
        (Finset.add_sum_erase Finset.univ (fun y ↦ ν.ofLp y *
          (M.rateSelector y (discreteGrad (u j.succ) y)).ofLp x) (Finset.mem_univ x)).symm
      have hoff_nonneg : 0 ≤ ∑ y ∈ Finset.univ.erase x,
          ν.ofLp y * (M.rateSelector y (discreteGrad (u j.succ) y)).ofLp x :=
        Finset.sum_nonneg fun y hy ↦ mul_nonneg (hν.1 y)
          (hA ((hγ y _).1 x (Finset.ne_of_mem_erase hy).symm)).1
      have hdiag_ge : -(((d : ℝ) - 1) * a_u) ≤
          (M.rateSelector x (discreteGrad (u j.succ) x)).ofLp x := by
        have hdiag := (hγ x (discreteGrad (u j.succ) x)).2
        have hcard : ((Finset.univ.erase x).card : ℝ) = (d : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos x)), Nat.cast_one]
        have hsum_le : ∑ z ∈ Finset.univ.erase x,
            (M.rateSelector x (discreteGrad (u j.succ) x)).ofLp z ≤ ((d : ℝ) - 1) * a_u := by
          calc ∑ z ∈ Finset.univ.erase x,
              (M.rateSelector x (discreteGrad (u j.succ) x)).ofLp z
            _ ≤ ∑ _z ∈ Finset.univ.erase x, a_u := Finset.sum_le_sum fun z hz ↦
                (hA ((hγ x _).1 z (Finset.ne_of_mem_erase hz))).2
            _ = ((d : ℝ) - 1) * a_u := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
        linarith
      have hself : 0 ≤ ν.ofLp x *
          (1 + discreteStepSize M.horizon N *
            (M.rateSelector x (discreteGrad (u j.succ) x)).ofLp x) := by
        refine mul_nonneg (hν.1 x) ?_
        have hdt_diag : -1 ≤ discreteStepSize M.horizon N *
            (M.rateSelector x (discreteGrad (u j.succ) x)).ofLp x := by
          nlinarith [mul_le_mul_of_nonneg_left hdiag_ge hdt]
        linarith
      rw [hsplit]
      nlinarith [mul_nonneg hdt hoff_nonneg]
    · change ∑ x : Fin d, (ν.ofLp x + discreteStepSize M.horizon N *
          ∑ y : Fin d, ν.ofLp y * (M.rateSelector y (discreteGrad (u j.succ) y)).ofLp x) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hν.2]
      have hzero : ∑ x : Fin d, ∑ y : Fin d,
          ν.ofLp y * (M.rateSelector y (discreteGrad (u j.succ) y)).ofLp x = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [← Finset.mul_sum, sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ y _), mul_zero]
      rw [hzero, mul_zero, add_zero]

/-- Banach contraction convergence of the undamped discrete Picard operator `M.picardMuMap N η`
whenever `K < 1` and `M.picardMuMap N η` is `K`-Lipschitz (producing the unique fixed point
solving `IsDiscreteMFGSolution M N η`). -/
theorem FiniteStateMFG.contractingWith_picardMuMap {d N : ℕ} (M : FiniteStateMFG d)
    (hT : 0 ≤ M.horizon) (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (η : ProbSimplex d) {K : ℝ≥0} (hK : K < 1)
    (hlip : LipschitzWith K (M.picardMuMap N η)) :
    ContractingWith K (M.picardMuMap N η) ∧
      ∃! μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d),
        IsFixedPt (M.picardMuMap N η) μ ∧
        IsDiscreteMFGSolution M N η (M.backwardHJBSweep N μ) μ ∧
        ∀ μ₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d),
          Tendsto (fun n ↦ (M.picardMuMap N η)^[n] μ₀) atTop (𝓝 μ) := by
  have hcontr : ContractingWith K (M.picardMuMap N η) := ⟨hK, hlip⟩
  let μstar := hcontr.fixedPoint (M.picardMuMap N η)
  have hfix : IsFixedPt (M.picardMuMap N η) μstar := hcontr.fixedPoint_isFixedPt
  refine ⟨hcontr, μstar, ⟨hfix,
    M.isDiscreteMFGSolution_of_isFixedPt hT hA_ne hA_comp hA_nonneg hf_cont hfix,
    fun μ₀ ↦ hcontr.tendsto_iterate_fixedPoint μ₀⟩, fun μ' ⟨hfix', _, _⟩ ↦ ?_⟩
  exact hcontr.fixedPoint_unique hfix'

/-- Banach contraction convergence of the discrete value Picard operator `M.picardUMap N η`
(`main.tex:820`, `u^{(i)} ↦ u^{(i+1)}`) whenever `K < 1` and `M.picardUMap N η` is `K`-Lipschitz. -/
theorem FiniteStateMFG.contractingWith_picardUMap {d N : ℕ} (M : FiniteStateMFG d)
    (hT : 0 ≤ M.horizon) (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (η : ProbSimplex d) {K : ℝ≥0} (hK : K < 1)
    (hlip : LipschitzWith K (M.picardUMap N η)) :
    ContractingWith K (M.picardUMap N η) ∧
      ∃! u : Fin (N + 1) → EuclideanSpace ℝ (Fin d),
        IsFixedPt (M.picardUMap N η) u ∧
        IsDiscreteMFGSolution M N η u (M.forwardKFPSweep N η u) ∧
        ∀ u₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d),
          Tendsto (fun n ↦ (M.picardUMap N η)^[n] u₀) atTop (𝓝 u) := by
  have hcontr : ContractingWith K (M.picardUMap N η) := ⟨hK, hlip⟩
  let ustar := hcontr.fixedPoint (M.picardUMap N η)
  have hfix : IsFixedPt (M.picardUMap N η) ustar := hcontr.fixedPoint_isFixedPt
  refine ⟨hcontr, ustar, ⟨hfix,
    M.isDiscreteMFGSolution_of_isFixedPt_u hT hA_ne hA_comp hA_nonneg hf_cont hfix,
    fun u₀ ↦ hcontr.tendsto_iterate_fixedPoint u₀⟩, fun u' ⟨hfix', _, _⟩ ↦ ?_⟩
  exact hcontr.fixedPoint_unique hfix'

/-- Single damped Picard measure step combining `μ_tilde` with the fresh forward-backward iterate
`M.picardMuMap N η μ_tilde`: `dampedMu δ μ_tilde (M.picardMuMap N η μ_tilde)`. -/
noncomputable def FiniteStateMFG.dampedPicardStep {d N : ℕ} (M : FiniteStateMFG d)
    (η : ProbSimplex d) (δ : ℝ) (μ_tilde : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  dampedMu δ μ_tilde (M.picardMuMap N η μ_tilde)

/-- Recursive damped Picard sequence `{μ̃^{(k)}}` (`\label{alg:picard}`, using fresh `μ^{(k+1)}` in
line 8): `μ̃^{(k+1)} = δ_k • μ̃^{(k)} + (1 - δ_k) • M.picardMuMap N η μ̃^{(k)}`. -/
noncomputable def FiniteStateMFG.dampedPicardIter {d N : ℕ} (M : FiniteStateMFG d)
    (η : ProbSimplex d) (δ : ℕ → ℝ) (μ₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)
  | 0 => μ₀
  | k + 1 => M.dampedPicardStep η (δ k) (M.dampedPicardIter η δ μ₀ k)

/-- Associated value iterate `u^{(k+1)} := M.backwardHJBSweep N (μ̃^{(k)})` of damped Picard
iteration. -/
noncomputable def FiniteStateMFG.dampedPicardU {d N : ℕ} (M : FiniteStateMFG d)
    (η : ProbSimplex d) (δ : ℕ → ℝ) (μ₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
  M.backwardHJBSweep N (M.dampedPicardIter η δ μ₀ k)

/-- Global geometric convergence of the damped Picard iteration `M.dampedPicardIter η δ μ₀` to the
unique fixed point `μstar` solving `IsDiscreteMFGSolution M N η` for every bounded damping
schedule `0 ≤ δ k ≤ δ_max < 1` whenever `M.picardMuMap N η` is a `K`-contraction (`K < 1`). -/
theorem FiniteStateMFG.tendsto_dampedPicardIter_of_contractingWith {d N : ℕ}
    (M : FiniteStateMFG d) (hT : 0 ≤ M.horizon) (hA_ne : M.rateSet.Nonempty)
    (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (η : ProbSimplex d) {K : ℝ≥0} (hK : K < 1) (hlip : LipschitzWith K (M.picardMuMap N η))
    {δ : ℕ → ℝ} {δ_max : ℝ} (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_max : ∀ k, δ k ≤ δ_max)
    (hδ_lt : δ_max < 1) (μ₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    let hcontr : ContractingWith K (M.picardMuMap N η) := ⟨hK, hlip⟩
    let μstar := hcontr.fixedPoint (M.picardMuMap N η)
    let ρ : ℝ := δ_max + (1 - δ_max) * (K : ℝ)
    0 ≤ ρ ∧ ρ < 1 ∧
      IsDiscreteMFGSolution M N η (M.backwardHJBSweep N μstar) μstar ∧
      (∀ k : ℕ, dist (M.dampedPicardIter η δ μ₀ k) μstar ≤ ρ ^ k * dist μ₀ μstar) ∧
      Tendsto (M.dampedPicardIter η δ μ₀) atTop (𝓝 μstar) := by
  intro hcontr μstar ρ
  have hK_lt : (K : ℝ) < 1 := NNReal.coe_lt_coe.mpr hK
  have hδ0 : 0 ≤ δ_max := (hδ_nn 0).trans (hδ_max 0)
  have hρ_nn : 0 ≤ ρ := add_nonneg hδ0 (mul_nonneg (sub_nonneg.mpr hδ_lt.le) K.2)
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; nlinarith
  have hfix : IsFixedPt (M.picardMuMap N η) μstar := hcontr.fixedPoint_isFixedPt
  have hdist_step : ∀ k : ℕ,
      dist (M.dampedPicardIter η δ μ₀ (k + 1)) μstar ≤
        ρ * dist (M.dampedPicardIter η δ μ₀ k) μstar := by
    intro k
    let μk := M.dampedPicardIter η δ μ₀ k
    rw [dist_pi_le_iff (mul_nonneg hρ_nn dist_nonneg)]
    intro i
    have hsplit : M.dampedPicardIter η δ μ₀ (k + 1) i - μstar i =
        δ k • (μk i - μstar i) + (1 - δ k) • (M.picardMuMap N η μk i - μstar i) := by
      change (δ k • μk i + (1 - δ k) • M.picardMuMap N η μk i) - μstar i = _
      module
    have h1 : ‖μk i - μstar i‖ ≤ dist μk μstar := by
      rw [← dist_eq_norm]; exact dist_le_pi_dist μk μstar i
    have h2 : ‖M.picardMuMap N η μk i - μstar i‖ ≤ (K : ℝ) * dist μk μstar := by
      rw [← dist_eq_norm, show μstar i = M.picardMuMap N η μstar i from congrFun hfix.eq.symm i]
      exact (dist_le_pi_dist _ _ i).trans (hlip.dist_le_mul μk μstar)
    have hδk1 : δ k ≤ 1 := (hδ_max k).trans hδ_lt.le
    have hcomb : δ k + (1 - δ k) * (K : ℝ) ≤ ρ := by
      dsimp only [ρ]; nlinarith [hδ_max k]
    rw [dist_eq_norm, hsplit]
    calc ‖δ k • (μk i - μstar i) + (1 - δ k) • (M.picardMuMap N η μk i - μstar i)‖
      _ ≤ ‖δ k • (μk i - μstar i)‖ + ‖(1 - δ k) • (M.picardMuMap N η μk i - μstar i)‖ :=
          norm_add_le _ _
      _ = δ k * ‖μk i - μstar i‖ + (1 - δ k) * ‖M.picardMuMap N η μk i - μstar i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hδ_nn k),
            Real.norm_of_nonneg (sub_nonneg.mpr hδk1)]
      _ ≤ δ k * dist μk μstar + (1 - δ k) * ((K : ℝ) * dist μk μstar) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (hδ_nn k))
            (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hδk1))
      _ = (δ k + (1 - δ k) * (K : ℝ)) * dist μk μstar := by ring
      _ ≤ ρ * dist μk μstar := mul_le_mul_of_nonneg_right hcomb dist_nonneg
  have hbound : ∀ k : ℕ,
      dist (M.dampedPicardIter η δ μ₀ k) μstar ≤ ρ ^ k * dist μ₀ μstar := by
    intro k
    induction k with
    | zero => simp [FiniteStateMFG.dampedPicardIter]
    | succ k ih =>
      calc dist (M.dampedPicardIter η δ μ₀ (k + 1)) μstar
        _ ≤ ρ * dist (M.dampedPicardIter η δ μ₀ k) μstar := hdist_step k
        _ ≤ ρ * (ρ ^ k * dist μ₀ μstar) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (k + 1) * dist μ₀ μstar := by rw [pow_succ']; ring
  have htend : Tendsto (M.dampedPicardIter η δ μ₀) atTop (𝓝 μstar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const (dist μ₀ μstar)
  exact ⟨hρ_nn, hρ_lt,
    M.isDiscreteMFGSolution_of_isFixedPt hT hA_ne hA_comp hA_nonneg hf_cont hfix, hbound, htend⟩

/-- Continuity of `M.backwardHJBSweep N` at `μ₀` whenever `M.runningMeanFieldCost x` and
`M.terminalCost x` are continuous at the entries of `μ₀`. -/
theorem FiniteStateMFG.continuousAt_backwardHJBSweep {d N : ℕ} (M : FiniteStateMFG d)
    (hT : 0 ≤ M.horizon) (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    {μ₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    (hF_cont : ∀ i : Fin (N + 1), ∀ x : Fin d, ContinuousAt (M.runningMeanFieldCost x) (μ₀ i))
    (hg_cont : ∀ x : Fin d, ContinuousAt (M.terminalCost x) (μ₀ (Fin.last N))) :
    ContinuousAt (M.backwardHJBSweep N) μ₀ := by
  have hdt : 0 ≤ discreteStepSize M.horizon N := div_nonneg hT (Nat.cast_nonneg N)
  rw [continuousAt_pi]
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    have hfun : (fun μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
          M.backwardHJBSweep N μ (Fin.last N)) =
        fun μ ↦ WithLp.toLp 2 (fun x : Fin d ↦ M.terminalCost x (μ (Fin.last N))) := by
      ext μ x; simp [FiniteStateMFG.backwardHJBSweep]
    rw [hfun]
    have hpi : ContinuousAt (fun μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
        fun x : Fin d ↦ M.terminalCost x (μ (Fin.last N))) μ₀ :=
      continuousAt_pi.mpr fun x ↦
        ContinuousAt.comp (f := fun μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦ μ (Fin.last N))
          (hg_cont x) (continuous_apply (Fin.last N)).continuousAt
    exact ContinuousAt.comp
      (g := WithLp.toLp 2)
      (f := fun μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
        fun x : Fin d ↦ M.terminalCost x (μ (Fin.last N)))
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt hpi
  | cast j ih =>
    have hfun : (fun μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
          M.backwardHJBSweep N μ j.castSucc) =
        fun μ ↦ M.implicitBackwardHJBStep (discreteStepSize M.horizon N)
          (M.backwardHJBSweep N μ j.succ) (μ j.succ) := by
      ext μ x
      have hrec : M.backwardHJBSweep N μ j.castSucc =
          M.implicitBackwardHJBStep (discreteStepSize M.horizon N)
            (M.backwardHJBSweep N μ j.succ) (μ j.succ) :=
        Fin.reverseInduction_castSucc j
      rw [hrec]
    rw [hfun]
    have hstep := M.continuousAt_implicitBackwardHJBStep hA_ne hA_comp hA_nonneg hf_cont hdt
      (hF_cont j.succ) (M.backwardHJBSweep N μ₀ j.succ)
    exact ContinuousAt.comp
      (f := fun μ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
        (M.backwardHJBSweep N μ j.succ, μ j.succ))
      hstep (ih.prodMk (continuous_apply j.succ).continuousAt)

/-- Convergence of the value iterates `M.dampedPicardU η δ μ₀` to `M.backwardHJBSweep N μstar`
under the hypotheses of `tendsto_dampedPicardIter_of_contractingWith`. -/
theorem FiniteStateMFG.tendsto_dampedPicardU_of_contractingWith {d N : ℕ}
    (M : FiniteStateMFG d) (hT : 0 ≤ M.horizon) (hA_ne : M.rateSet.Nonempty)
    (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (η : ProbSimplex d) {K : ℝ≥0} (hK : K < 1) (hlip : LipschitzWith K (M.picardMuMap N η))
    {δ : ℕ → ℝ} {δ_max : ℝ} (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_max : ∀ k, δ k ≤ δ_max)
    (hδ_lt : δ_max < 1) (μ₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (hF_cont : ∀ i : Fin (N + 1), ∀ x : Fin d,
      ContinuousAt (M.runningMeanFieldCost x)
        (ContractingWith.fixedPoint (M.picardMuMap N η)
          (⟨hK, hlip⟩ : ContractingWith K (M.picardMuMap N η)) i))
    (hg_cont : ∀ x : Fin d, ContinuousAt (M.terminalCost x)
      (ContractingWith.fixedPoint (M.picardMuMap N η)
        (⟨hK, hlip⟩ : ContractingWith K (M.picardMuMap N η)) (Fin.last N))) :
    let hcontr : ContractingWith K (M.picardMuMap N η) := ⟨hK, hlip⟩
    let μstar := hcontr.fixedPoint (M.picardMuMap N η)
    Tendsto (M.dampedPicardU η δ μ₀) atTop (𝓝 (M.backwardHJBSweep N μstar)) := by
  intro hcontr μstar
  have hiter := M.tendsto_dampedPicardIter_of_contractingWith hT hA_ne hA_comp hA_nonneg hf_cont η
    hK hlip hδ_nn hδ_max hδ_lt μ₀
  have hcont := M.continuousAt_backwardHJBSweep hT hA_ne hA_comp hA_nonneg hf_cont hF_cont hg_cont
  exact hcont.tendsto.comp hiter.2.2.2.2

/-- Single step of literal Algorithm 2 (`alg:picard`, `main.tex:836–838`) tracking `(u, μ, μ̃)`
where line 8 uses the previous iterate `μ^{(k)}` instead of `μ^{(k+1)}`. -/
noncomputable def literalAlgPicardStep {d N : ℕ} (M : FiniteStateMFG d) (η : ProbSimplex d)
    (δ : ℝ)
    (st : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (N + 1) → EuclideanSpace ℝ (Fin d))) :
    (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :=
  let u_next := M.backwardHJBSweep N st.2.2
  let μ_next := M.forwardKFPSweep N η u_next
  let μtilde_next := dampedMu δ st.2.2 st.2.1
  (u_next, μ_next, μtilde_next)

/-- Sequence of `(u^{(k)}, μ^{(k)}, μ̃^{(k)})` states produced by literal Algorithm 2
(`alg:picard`, `main.tex:831–840`) initialized with `u^{(0)} = u₀` and `μ^{(0)} = μ̃^{(0)} = μ₀`. -/
noncomputable def literalAlgPicardState {d N : ℕ} (M : FiniteStateMFG d) (η : ProbSimplex d)
    (δ : ℕ → ℝ) (u₀ μ₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (N + 1) → EuclideanSpace ℝ (Fin d))
  | 0 => (u₀, μ₀, μ₀)
  | k + 1 => literalAlgPicardStep M η (δ k) (literalAlgPicardState M η δ u₀ μ₀ k)

/-- **Erratum verification on `alg:picard` (`main.tex:838`)**: when `δ k = 0` (`main.tex:826`),
the literal line-8 assignment `μ̃^{(k+1)} ← δ_k μ̃^{(k)} + (1 - δ_k) μ^{(k)}` sets `μ̃^{(1)} = μ₀`,
so step `k = 1` repeats step `k = 0` verbatim (`u^{(2)} = u^{(1)}`, `μ^{(2)} = μ^{(1)}`) and the
`while` loop (`main.tex:835`) terminates prematurely after a single iteration even when
`μ₀ ≠ M.picardMuMap N η μ₀`. -/
theorem literal_alg_picard_stalls_at_zero_damping {d N : ℕ} (M : FiniteStateMFG d)
    (η : ProbSimplex d) (u₀ μ₀ : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    let st := literalAlgPicardState M η (fun _ ↦ 0) u₀ μ₀
    (st 1).1 = M.backwardHJBSweep N μ₀ ∧
      (st 1).2.1 = M.picardMuMap N η μ₀ ∧
      (st 1).2.2 = μ₀ ∧
      (st 2).1 = (st 1).1 ∧
      (st 2).2.1 = (st 1).2.1 := by
  intro st
  have h1 : st 1 = (M.backwardHJBSweep N μ₀, M.picardMuMap N η μ₀, μ₀) := by
    simp only [st, literalAlgPicardState, literalAlgPicardStep, FiniteStateMFG.picardMuMap]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i; simp [dampedMu]
  have h2 : st 2 = (M.backwardHJBSweep N μ₀, M.picardMuMap N η μ₀, M.picardMuMap N η μ₀) := by
    change literalAlgPicardStep M η 0 (st 1) = _
    rw [h1]
    simp only [literalAlgPicardStep, FiniteStateMFG.picardMuMap]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i; simp [dampedMu]
  rw [h1, h2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete 2-state counterexample where literal `alg:picard` at `δ ≡ 0` stalls at `k = 1`
with `(st 2).1 = (st 1).1` and `(st 2).2.1 = (st 1).2.1`, yet the returned pair fails
`IsDiscreteMFGSolution`. -/
theorem literal_alg_picard_nonzero_residual_counterexample :
    ∃ (M : FiniteStateMFG 2) (η : ProbSimplex 2)
      (u₀ μ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let st := literalAlgPicardState M η (fun _ ↦ 0) u₀ μ₀
      (st 2).1 = (st 1).1 ∧
        (st 2).2.1 = (st 1).2.1 ∧
        ¬ IsDiscreteMFGSolution M 1 η (st 1).1 (st 1).2.1 := by
  let M : FiniteStateMFG 2 :=
    { horizon := 1
      rateSet := Icc 1 3
      runningActionCost := fun x a ↦ ∑ y ∈ Finset.univ.erase x, (a.ofLp y - 2) ^ 2
      runningMeanFieldCost := fun _ _ ↦ 0
      terminalCost := fun x η ↦ η.ofLp x
      rateSelector := fun x p ↦ WithLp.toLp 2 (fun y : Fin 2 ↦
        if y = x then -∑ z ∈ Finset.univ.erase x, max 1 (min 3 (2 - (p.ofLp z - p.ofLp x) / 2))
        else max 1 (min 3 (2 - (p.ofLp y - p.ofLp x) / 2))) }
  let η : ProbSimplex 2 := basisSimplex (0 : Fin 2)
  let μ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ((basisSimplex (0 : Fin 2) : ProbSimplex 2) : EuclideanSpace ℝ (Fin 2))
  refine ⟨M, η, 0, μ₀, ?_⟩
  have hstall := literal_alg_picard_stalls_at_zero_damping M η 0 μ₀
  dsimp only at hstall
  refine ⟨hstall.2.2.2.1, hstall.2.2.2.2, ?_⟩
  rw [hstall.1, hstall.2.1]
  intro hsol
  obtain ⟨_, huT, _, _⟩ := hsol
  have hT0 := huT 0
  have hterm0 : (M.backwardHJBSweep 1 μ₀ (Fin.last 1)).ofLp 0 = 1 := by
    dsimp only [FiniteStateMFG.backwardHJBSweep]
    rw [Fin.reverseInduction_last]
    simp [M, μ₀, basisSimplex_ofLp]
  have hμ1_0 : (M.picardMuMap 1 η μ₀ (Fin.last 1)).ofLp 0 = -3 / 2 := by
    let u1 := M.backwardHJBSweep 1 μ₀
    have hrec : M.picardMuMap 1 η μ₀ (Fin.last 1) = WithLp.toLp 2 (fun x : Fin 2 ↦
        (η : EuclideanSpace ℝ (Fin 2)).ofLp x + 1 *
          ∑ y : Fin 2, (η : EuclideanSpace ℝ (Fin 2)).ofLp y *
            (M.rateSelector y (discreteGrad (u1 1) y)).ofLp x) := by
      change M.forwardKFPSweep 1 η u1 (0 : Fin 1).succ = _
      have hdt : discreteStepSize M.horizon 1 = 1 := by
        rw [discreteStepSize_def]; norm_num [M]
      simp only [FiniteStateMFG.forwardKFPSweep, hdt]
      rfl
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hrec
    change (M.picardMuMap 1 η μ₀ (Fin.last 1)).ofLp 0 = _ at hcoord
    rw [hcoord]
    dsimp only
    rw [Fin.sum_univ_two]
    have hη0 : (η : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 1 := by simp [η, basisSimplex_ofLp]
    have hη1 : (η : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := by simp [η, basisSimplex_ofLp]
    have hu1_1 : u1 1 = WithLp.toLp 2 (fun x : Fin 2 ↦ M.terminalCost x (μ₀ (Fin.last 1))) := by
      change M.backwardHJBSweep 1 μ₀ (Fin.last 1) = _
      dsimp only [FiniteStateMFG.backwardHJBSweep]
      rw [Fin.reverseInduction_last]
    have hu1_grad : discreteGrad (u1 1) 0 = WithLp.toLp 2 ![0, -1] := by
      ext z; rw [discreteGrad_ofLp, hu1_1]
      fin_cases z <;> simp [M, μ₀, basisSimplex_ofLp]
    have hrate00 : (M.rateSelector 0 (discreteGrad (u1 1) 0)).ofLp 0 = -5 / 2 := by
      rw [hu1_grad]
      change -∑ z ∈ Finset.univ.erase (0 : Fin 2), max (1 : ℝ) (min 3 (2 - _)) = -5 / 2
      have h1 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [h1, Finset.sum_singleton]
      simp [Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
    rw [hη0, hη1, hrate00]
    norm_num
  have hright : M.terminalCost 0 (M.picardMuMap 1 η μ₀ (Fin.last 1)) = -3 / 2 := by
    simpa [M] using hμ1_0
  linarith

end Papers.arxiv_2602_13169
