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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_13169.RegularityAndDiscretization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Existence and Equilibrium Characterization for Regular Finite-State Mean-Field Games

This module establishes global existence of classical solutions to the forward–backward
finite-state mean-field game ODE system on `[t₀, M.horizon]` under `IsRegularMFG M`, via
Grönwall stability of the backward HJB equation, forward KFP Lipschitz invariance, and Schauder's
fixed-point theorem (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`) combined with
Arzelà–Ascoli compactness. It also proves the Bellman verification identity and both directions of
the equivalence between `IsMFGEquilibrium` over all measurable admissible controls and
`IsMFGSystemSolution`.

## Main declarations

- `Papers.arxiv_2602_13169.hasDerivAt_of_coord_hasDerivWithinAt`,
  `Papers.arxiv_2602_13169.hasDerivWithinAt_of_coord_hasDerivWithinAt`,
  `Papers.arxiv_2602_13169.gronwallBound_le_mul_exp`,
  `Papers.arxiv_2602_13169.exists_lipschitzWith_hamiltonian_max`,
  `Papers.arxiv_2602_13169.exists_norm_bound_admissibleRateVec`,
  `Papers.arxiv_2602_13169.exists_lipschitzOnWith_of_fderiv_compact_convex`,
  `Papers.arxiv_2602_13169.norm_le_sqrt_mul_of_abs_ofLp_le`,
  `Papers.arxiv_2602_13169.norm_kfpField_sub_le`,
  `Papers.arxiv_2602_13169.norm_kfpField_rate_sub_le`:
  analytical, Grönwall, KFP comparison, and norm-conversion helpers.
- `Papers.arxiv_2602_13169.hjbFieldOfMeasure`,
  `Papers.arxiv_2602_13169.hjbFieldOfMeasure_lipschitzWith`,
  `Papers.arxiv_2602_13169.hjb_backward_gronwall_bound`:
  backward HJB vector field, uniform Lipschitz regularity, and backward Grönwall comparison bound.
- `Papers.arxiv_2602_13169.FiniteStateMFG.exists_mfgSystemSolutionOn`:
  global existence of a classical solution `(u, μ)` to `IsMFGSystemSolutionOn M t₀ η u μ` for any
  regular MFG `M`, `t₀ ∈ [0, M.horizon]`, and `η : ProbSimplex d`.
- `Papers.arxiv_2602_13169.FiniteStateMFG.costFunctional_sub_inner_eq_integral`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.isMFGEquilibrium_of_solution`,
  `Papers.arxiv_2602_13169.FiniteStateMFG.isMFGSystemSolution_of_isMFGEquilibrium`:
  dynamic-programming cost identity, verification sufficiency over measurable admissible controls,
  and equilibrium necessity (with `a.e.` equilibrium-feedback equality on the support of `μ`).

## Source correspondence

- Section 2.1 (`\label{sec:mfg-background}`, Eq. `eqn:mfg`, `def:mfg-equilibrium`) &
  Appendix C, Proposition C.1:
  `FiniteStateMFG.exists_mfgSystemSolutionOn`, `FiniteStateMFG.isMFGEquilibrium_of_solution`,
  `FiniteStateMFG.isMFGSystemSolution_of_isMFGEquilibrium`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global scope notes.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped BoundedContinuousFunction NNReal Topology RealInnerProductSpace intervalIntegral

namespace Papers.arxiv_2602_13169

/-! ## 1. Analytical, Grönwall, Comparison, and Arzelà–Ascoli Preliminaries -/

/-- Lift coordinatewise `HasDerivWithinAt` on `Icc a b` to a vector `HasDerivAt` at an interior
point `t ∈ Ioo a b`. -/
theorem hasDerivAt_of_coord_hasDerivWithinAt {d : ℕ} {a b t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (v_t : EuclideanSpace ℝ (Fin d)) (ht : t ∈ Ioo a b)
    (hf : ∀ x : Fin d, HasDerivWithinAt (fun s ↦ (f s).ofLp x) (v_t.ofLp x) (Icc a b) t) :
    HasDerivAt f v_t t := by
  have hpi : HasDerivAt (fun s x ↦ (f s).ofLp x) (fun x ↦ v_t.ofLp x) t :=
    hasDerivAt_pi.2 fun x ↦ (hf x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- Lift coordinatewise `HasDerivWithinAt` on a set `s` to a vector `HasDerivWithinAt` on `s`. -/
theorem hasDerivWithinAt_of_coord_hasDerivWithinAt {d : ℕ} {s : Set ℝ} {t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (v_t : EuclideanSpace ℝ (Fin d))
    (hf : ∀ x : Fin d, HasDerivWithinAt (fun r ↦ (f r).ofLp x) (v_t.ofLp x) s t) :
    HasDerivWithinAt f v_t s t := by
  have hpi : HasDerivWithinAt (fun r x ↦ (f r).ofLp x) (fun x ↦ v_t.ofLp x) s t :=
    hasDerivWithinAt_pi.2 hf
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t hpi

/-- Uniform exponential envelope `gronwallBound δ K ε x ≤ (δ + ε / K) * Real.exp (K * T)`
for `0 ≤ δ`, `0 < K`, `0 ≤ ε`, and `x ≤ T`. -/
theorem gronwallBound_le_mul_exp {δ K ε x T : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) (hε : 0 ≤ ε)
    (hxT : x ≤ T) :
    gronwallBound δ K ε x ≤ (δ + ε / K) * Real.exp (K * T) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have hexp_mono : Real.exp (K * x) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxT hK.le)
  have hexp_sub : Real.exp (K * x) - 1 ≤ Real.exp (K * T) := by linarith
  linarith [mul_le_mul_of_nonneg_left hexp_mono hδ,
    mul_le_mul_of_nonneg_left hexp_sub (div_nonneg hε hK.le)]

/-- Extract a single strictly positive global Lipschitz constant for `M.hamiltonian x` across all
states `x : Fin d`. -/
theorem exists_lipschitzWith_hamiltonian_max {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x)) :
    ∃ L_H : ℝ≥0, 0 < (L_H : ℝ) ∧ ∀ x : Fin d, LipschitzWith L_H (M.hamiltonian x) := by
  choose Lx hLx using fun x : Fin d ↦ M.exists_lipschitzWith_hamiltonian hA_ne hA_comp x (hf_cont x)
  let L_H : ℝ≥0 := max (Finset.univ.sup Lx) 1
  exact ⟨L_H, by positivity, fun x ↦
    (hLx x).weaken ((Finset.le_sup (Finset.mem_univ x)).trans (le_max_left _ _))⟩

/-- Uniform Euclidean norm bound over `AdmissibleRateVec A x` when `A` is nonempty and compact. -/
theorem exists_norm_bound_admissibleRateVec {d : ℕ} [NeZero d] (A : Set ℝ)
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Fin d, ∀ a ∈ AdmissibleRateVec A x, ‖a‖ ≤ R := by
  have hbound : ∀ x : Fin d, ∃ R_x : ℝ, 0 ≤ R_x ∧ ∀ a ∈ AdmissibleRateVec A x, ‖a‖ ≤ R_x := by
    intro x
    obtain ⟨R_x, hR_x⟩ := (isCompact_admissibleRateVec hA_comp x).isBounded.subset_closedBall 0
    obtain ⟨a₀, ha₀⟩ := admissibleRateVec_nonempty hA_ne x
    exact ⟨R_x, (norm_nonneg a₀).trans (by simpa using hR_x ha₀), fun a ha ↦ by simpa using hR_x ha⟩
  choose Rx hRx0 hRx using hbound
  exact ⟨Finset.univ.sup' Finset.univ_nonempty Rx,
    le_trans (hRx0 0) (Finset.le_sup' Rx (Finset.mem_univ 0)),
    fun x a ha ↦ (hRx x a ha).trans (Finset.le_sup' Rx (Finset.mem_univ x))⟩

/-- Extract a uniform Lipschitz constant on `probSimplexSet d` for a state-indexed function
differentiable on `probSimplexSet d` whose Fréchet derivative is Lipschitz on `probSimplexSet d`. -/
theorem exists_lipschitzOnWith_of_fderiv_compact_convex {d : ℕ} [NeZero d]
    {φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_diff : ∀ x : Fin d, ∀ η ∈ probSimplexSet d, DifferentiableAt ℝ (φ x) η)
    (hφ_lip : ∃ L : ℝ≥0, ∀ x : Fin d, LipschitzOnWith L (fderiv ℝ (φ x)) (probSimplexSet d)) :
    ∃ C : ℝ≥0, ∀ x : Fin d, LipschitzOnWith C (φ x) (probSimplexSet d) := by
  obtain ⟨L, hL⟩ := hφ_lip
  have hbound : ∀ x : Fin d, ∃ C_x : ℝ, ∀ η ∈ probSimplexSet d, ‖fderiv ℝ (φ x) η‖ ≤ C_x :=
    fun x ↦ (isCompact_probSimplexSet d).exists_bound_of_continuousOn (hL x).continuousOn
  choose Cx hCx using hbound
  let C : ℝ≥0 := (Finset.univ.sup' Finset.univ_nonempty (fun x ↦ max (Cx x) 0)).toNNReal
  refine ⟨C, fun x ↦ (convex_probSimplexSet d).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun η hη ↦ hφ_diff x η hη) fun η hη ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _
    (le_trans (le_max_right (Cx 0) 0)
      (Finset.le_sup' (fun y ↦ max (Cx y) 0) (Finset.mem_univ 0)))]
  exact ((hCx x η hη).trans (le_max_left _ _)).trans
    (Finset.le_sup' (fun y ↦ max (Cx y) 0) (Finset.mem_univ x))

/-- Compactness of `C`-Lipschitz probability-simplex trajectories in `C(Icc t₀ T, ·)`. -/
theorem isCompact_simplexLipTraj {d : ℕ} {t₀ T : ℝ} [CompactSpace (Icc t₀ T)] (C : ℝ≥0) :
    IsCompact {f : C(Icc t₀ T, EuclideanSpace ℝ (Fin d)) |
      (∀ t : Icc t₀ T, f t ∈ probSimplexSet d) ∧ LipschitzWith C f} := by
  let K : Set C(Icc t₀ T, EuclideanSpace ℝ (Fin d)) :=
    {f | (∀ t : Icc t₀ T, f t ∈ probSimplexSet d) ∧ LipschitzWith C f}
  have hK_closed : IsClosed K := by
    rw [show K = (⋂ t : Icc t₀ T, (fun f : C(Icc t₀ T, EuclideanSpace ℝ (Fin d)) ↦ f t) ⁻¹'
          probSimplexSet d) ∩ (⋂ t₁ : Icc t₀ T, ⋂ t₂ : Icc t₀ T,
          (fun f : C(Icc t₀ T, EuclideanSpace ℝ (Fin d)) ↦
            dist (f t₁) (f t₂) - (C : ℝ) * dist t₁ t₂) ⁻¹' Iic 0) by
      ext f
      simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, sub_nonpos,
        lipschitzWith_iff_dist_le_mul, Set.mem_ofPred_eq]]
    exact IsClosed.inter
      (isClosed_iInter fun t ↦ (isClosed_probSimplexSet d).preimage (continuous_eval_const t))
      (isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ isClosed_Iic.preimage
        (((continuous_eval_const t₁).dist (continuous_eval_const t₂)).sub continuous_const))
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc t₀ T) (EuclideanSpace ℝ (Fin d))
  have hA_eq : Equicontinuous ((↑) : ↥(e '' K) → Icc t₀ T → EuclideanSpace ℝ (Fin d)) :=
    Metric.equicontinuous_of_continuity_modulus (fun r ↦ (C : ℝ) * r)
      (by simpa only [mul_zero] using (continuous_const_mul (C : ℝ)).continuousAt (x := 0).tendsto)
      _ (by rintro t₁ t₂ ⟨_, g, hg, rfl⟩; exact hg.2.dist_le_mul t₁ t₂)
  exact e.toHomeomorph.isCompact_image.mp (BoundedContinuousFunction.arzela_ascoli₂
    (probSimplexSet d) (isCompact_probSimplexSet d) (e '' K)
    (e.toHomeomorph.isClosed_image.mpr hK_closed) (by rintro _ t ⟨g, hg, rfl⟩; exact hg.1 t) hA_eq)

/-- Convexity of `C`-Lipschitz probability-simplex trajectories in `C(Icc t₀ T, ·)`. -/
theorem convex_simplexLipTraj {d : ℕ} {t₀ T : ℝ} (C : ℝ≥0) :
    Convex ℝ {f : C(Icc t₀ T, EuclideanSpace ℝ (Fin d)) |
      (∀ t : Icc t₀ T, f t ∈ probSimplexSet d) ∧ LipschitzWith C f} := fun f hf g hg a b ha hb hab ↦
  ⟨fun t ↦ convex_probSimplexSet d (hf.1 t) (hg.1 t) ha hb hab,
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [dist_eq_norm, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        show (a • f t₁ + b • g t₁) - (a • f t₂ + b • g t₂) =
          a • (f t₁ - f t₂) + b • (g t₁ - g t₂) by module]
      calc ‖a • (f t₁ - f t₂) + b • (g t₁ - g t₂)‖
        _ ≤ a * dist (f t₁) (f t₂) + b * dist (g t₁) (g t₂) := (norm_add_le _ _).trans_eq
            (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
              dist_eq_norm, dist_eq_norm])
        _ ≤ a * ((C : ℝ) * dist t₁ t₂) + b * ((C : ℝ) * dist t₁ t₂) :=
            add_le_add (mul_le_mul_of_nonneg_left (hf.2.dist_le_mul t₁ t₂) ha)
              (mul_le_mul_of_nonneg_left (hg.2.dist_le_mul t₁ t₂) hb)
        _ = (C : ℝ) * dist t₁ t₂ := by rw [← add_mul, ← mul_assoc, hab, one_mul]⟩

/-- Bound Euclidean norm `‖v‖ ≤ Real.sqrt d * B` from coordinatewise `|v.ofLp x| ≤ B`. -/
theorem norm_le_sqrt_mul_of_abs_ofLp_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ x : Fin d, |v.ofLp x| ≤ B) :
    ‖v‖ ≤ Real.sqrt (d : ℝ) * B := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun x _ ↦ ?_).trans_eq ?_
  · rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (hv x)
  · simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- State-vector Lipschitz bound for `kfpField α s` when all matrix entries of `α s` are bounded
by `R_A`. -/
theorem norm_kfpField_sub_le {d : ℕ} {α : ℝ → Matrix (Fin d) (Fin d) ℝ} {s R_A : ℝ}
    (hRA_nn : 0 ≤ R_A) (hα : ∀ y x : Fin d, |α s y x| ≤ R_A) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ‖kfpField α s u₁ - kfpField α s u₂‖ ≤ (d : ℝ) * R_A * ‖u₁ - u₂‖ := by
  refine (norm_le_sqrt_mul_of_abs_ofLp_le (B := Real.sqrt (d : ℝ) * R_A * ‖u₁ - u₂‖)
    (by positivity) fun x ↦ ?_).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)])
  rw [show (kfpField α s u₁ - kfpField α s u₂).ofLp x = ∑ y : Fin d, (u₁ - u₂).ofLp y * α s y x by
    simp only [PiLp.sub_apply, kfpField_ofLp, ← Finset.sum_sub_distrib, sub_mul],
    ← Real.sqrt_sq (abs_nonneg _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun y ↦ (u₁ - u₂).ofLp y) (fun y ↦ α s y x)
  have hα_sq : ∑ y : Fin d, (α s y x) ^ 2 ≤ (d : ℝ) * R_A ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ R_A ^ 2) fun y _ ↦ ?_).trans_eq (by simp)
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hRA_nn).mpr (hα y x)
  rw [← EuclideanSpace.real_norm_sq_eq] at hcs
  exact (Real.sqrt_le_sqrt (by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    nlinarith [sq_nonneg ‖u₁ - u₂‖])).trans_eq (Real.sqrt_sq (by positivity))

/-- Control-perturbation bound for `kfpField` evaluated on a probability simplex element `μ`. -/
theorem norm_kfpField_rate_sub_le {d : ℕ}
    {α₁ α₂ : ℝ → Matrix (Fin d) (Fin d) ℝ} {s : ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ probSimplexSet d) {B : ℝ} (hB : 0 ≤ B)
    (hdiff_bd : ∀ y x : Fin d, |α₁ s y x - α₂ s y x| ≤ B) :
    ‖kfpField α₁ s μ - kfpField α₂ s μ‖ ≤ Real.sqrt (d : ℝ) * B := by
  refine norm_le_sqrt_mul_of_abs_ofLp_le hB fun x ↦ ?_
  rw [show (kfpField α₁ s μ - kfpField α₂ s μ).ofLp x =
      ∑ y : Fin d, μ.ofLp y * (α₁ s y x - α₂ s y x) by
    simp only [PiLp.sub_apply, kfpField_ofLp, ← Finset.sum_sub_distrib, mul_sub]]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ by
    rw [abs_mul, abs_of_nonneg (hμ.1 y)])).trans
    ((Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hdiff_bd y x) (hμ.1 y)).trans_eq
      (by rw [← Finset.sum_mul, hμ.2, one_mul]))

/-! ## 2. Existence of Classical Solutions under `IsRegularMFG` -/

/-- Backward HJB right-hand side `u ↦ (-M.extHamiltonian x (μ s) (discreteGrad u x))_x`. -/
noncomputable def hjbFieldOfMeasure {d : ℕ} (M : FiniteStateMFG d)
    (μ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun x : Fin d ↦ -M.extHamiltonian x (μ s) (discreteGrad u x))

/-- Global Lipschitz bound for `hjbFieldOfMeasure M μ s`, uniform in `μ` and `s`. -/
theorem hjbFieldOfMeasure_lipschitzWith {d : ℕ} (M : FiniteStateMFG d)
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x)) :
    ∃ L_hjb : ℝ≥0, 0 < (L_hjb : ℝ) ∧ ∀ μ : ℝ → EuclideanSpace ℝ (Fin d),
      ∀ s : ℝ, LipschitzWith L_hjb (hjbFieldOfMeasure M μ s) := by
  obtain ⟨L_H, _, hLH⟩ := exists_lipschitzWith_hamiltonian_max M hA_ne hA_comp hf_cont
  let L_hjb : ℝ≥0 := ((2 : ℝ) * (d : ℝ) * (L_H : ℝ) + 1).toNNReal
  refine ⟨L_hjb, by rw [Real.coe_toNNReal _ (by positivity)]; positivity,
    fun μ s ↦ LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 : ‖hjbFieldOfMeasure M μ s u₁ - hjbFieldOfMeasure M μ s u₂‖ ≤
      Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ) * (L_H : ℝ) * ‖u₁ - u₂‖) := by
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    have hdiff : (hjbFieldOfMeasure M μ s u₁ - hjbFieldOfMeasure M μ s u₂).ofLp x =
        M.hamiltonian x (discreteGrad u₂ x) - M.hamiltonian x (discreteGrad u₁ x) := by
      change -M.extHamiltonian x (μ s) (discreteGrad u₁ x) -
        (-M.extHamiltonian x (μ s) (discreteGrad u₂ x)) = _
      rw [FiniteStateMFG.extHamiltonian_def, FiniteStateMFG.extHamiltonian_def]; ring
    rw [hdiff]
    have hlip_g : |M.hamiltonian x (discreteGrad u₂ x) - M.hamiltonian x (discreteGrad u₁ x)| ≤
        (L_H : ℝ) * ‖discreteGrad u₂ x - discreteGrad u₁ x‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using
        (hLH x).dist_le_mul (discreteGrad u₂ x) (discreteGrad u₁ x)
    have hgrad_bd :
        ‖discreteGrad u₂ x - discreteGrad u₁ x‖ ≤ 2 * Real.sqrt (d : ℝ) * ‖u₁ - u₂‖ := by
      rw [← discreteGrad_sub, ← norm_sub_rev u₂ u₁]
      exact norm_discreteGrad_le (M := ‖u₂ - u₁‖) (norm_nonneg _)
        (fun y ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u₂ - u₁) y) x
    exact (hlip_g.trans (mul_le_mul_of_nonneg_left hgrad_bd L_H.2)).trans_eq (by ring)
  exact (h1.trans_eq (by
    calc Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ) * (L_H : ℝ) * ‖u₁ - u₂‖)
      _ = 2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (L_H : ℝ) * ‖u₁ - u₂‖ := by ring
      _ = 2 * (d : ℝ) * (L_H : ℝ) * ‖u₁ - u₂‖ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg d)])).trans
    (by nlinarith [norm_nonneg (u₁ - u₂)])

/-- Backward-in-time Grönwall comparison bound for two solutions of the HJB ODE with shared
action/mean-field costs and possibly different terminal values and measure flows. -/
theorem hjb_backward_gronwall_bound {d : ℕ} {M₁ M₂ : FiniteStateMFG d}
    (hrate : M₁.rateSet = M₂.rateSet) (hact : M₁.runningActionCost = M₂.runningActionCost)
    (hF : M₁.runningMeanFieldCost = M₂.runningMeanFieldCost)
    {L_hjb : ℝ≥0} (hLhjb_pos : 0 < (L_hjb : ℝ))
    (hL_hjb : ∀ μ : ℝ → EuclideanSpace ℝ (Fin d), ∀ s : ℝ,
      LipschitzWith L_hjb (hjbFieldOfMeasure M₁ μ s))
    {C_F : ℝ≥0}
    (hCF : ∀ x : Fin d, LipschitzOnWith C_F (M₁.runningMeanFieldCost x) (probSimplexSet d))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu₁_cont : ContinuousOn u₁ (Icc t₀ M₁.horizon))
    (hμ₁_simp : ∀ t ∈ Icc t₀ M₁.horizon, μ₁ t ∈ probSimplexSet d)
    (hu₁_deriv : ∀ t ∈ Icc t₀ M₁.horizon, ∀ x : Fin d,
      HasDerivWithinAt (fun s ↦ (u₁ s).ofLp x)
        (-M₁.extHamiltonian x (μ₁ t) (discreteGrad (u₁ t) x)) (Icc t₀ M₁.horizon) t)
    (hu₂_cont : ContinuousOn u₂ (Icc t₀ M₁.horizon))
    (hμ₂_simp : ∀ t ∈ Icc t₀ M₁.horizon, μ₂ t ∈ probSimplexSet d)
    (hu₂_deriv : ∀ t ∈ Icc t₀ M₁.horizon, ∀ x : Fin d,
      HasDerivWithinAt (fun s ↦ (u₂ s).ofLp x)
        (-M₂.extHamiltonian x (μ₂ t) (discreteGrad (u₂ t) x)) (Icc t₀ M₁.horizon) t)
    {δ_T M_μ : ℝ} (hδT : 0 ≤ δ_T) (hMμ : 0 ≤ M_μ)
    (huT : ‖u₁ M₁.horizon - u₂ M₁.horizon‖ ≤ δ_T)
    (hμ_bd : ∀ s ∈ Icc t₀ M₁.horizon, ‖μ₁ s - μ₂ s‖ ≤ M_μ) :
    ∀ t ∈ Icc t₀ M₁.horizon,
      ‖u₁ t - u₂ t‖ ≤
        (δ_T + Real.sqrt (d : ℝ) * (C_F : ℝ) * M_μ / (L_hjb : ℝ)) *
          Real.exp ((L_hjb : ℝ) * M₁.horizon) := by
  have hext_eq : M₁.extHamiltonian = M₂.extHamiltonian := by
    ext x η p
    rw [FiniteStateMFG.extHamiltonian_def, FiniteStateMFG.extHamiltonian_def,
      FiniteStateMFG.hamiltonian_def, FiniteStateMFG.hamiltonian_def, hrate, hact, hF]
  have hu₁_d : ∀ s ∈ Ioo t₀ M₁.horizon, HasDerivAt u₁ (hjbFieldOfMeasure M₁ μ₁ s (u₁ s)) s :=
    fun s hs ↦ hasDerivAt_of_coord_hasDerivWithinAt _ hs
      fun x ↦ hu₁_deriv s (Ioo_subset_Icc_self hs) x
  have hu₂_d : ∀ s ∈ Ioo t₀ M₁.horizon, HasDerivAt u₂ (hjbFieldOfMeasure M₁ μ₂ s (u₂ s)) s :=
    fun s hs ↦ hasDerivAt_of_coord_hasDerivWithinAt _ hs fun x ↦ by
      simpa only [hjbFieldOfMeasure, hext_eq] using hu₂_deriv s (Ioo_subset_Icc_self hs) x
  have hpert : ∀ s ∈ Ioo t₀ M₁.horizon,
      ‖hjbFieldOfMeasure M₁ μ₁ s (u₂ s) - hjbFieldOfMeasure M₁ μ₂ s (u₂ s)‖ ≤
        Real.sqrt (d : ℝ) * (C_F : ℝ) * M_μ := fun s hs ↦ by
    have hs_m := Ioo_subset_Icc_self hs; rw [mul_assoc]
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    rw [show (hjbFieldOfMeasure M₁ μ₁ s (u₂ s) - hjbFieldOfMeasure M₁ μ₂ s (u₂ s)).ofLp x =
        M₁.runningMeanFieldCost x (μ₂ s) - M₁.runningMeanFieldCost x (μ₁ s) by
      change -M₁.extHamiltonian x (μ₁ s) (discreteGrad (u₂ s) x) -
        (-M₁.extHamiltonian x (μ₂ s) (discreteGrad (u₂ s) x)) = _
      rw [FiniteStateMFG.extHamiltonian_def, FiniteStateMFG.extHamiltonian_def]; ring,
      ← Real.dist_eq]
    exact ((hCF x).dist_le_mul _ (hμ₂_simp s hs_m) _ (hμ₁_simp s hs_m)).trans
      (by rw [dist_comm, dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hμ_bd s hs_m) C_F.2)
  intro t ht
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right
    hu₁_cont hu₁_d (fun _ _ ↦ mem_univ _) hu₂_cont hu₂_d (fun _ _ ↦ mem_univ _)
    (fun s _ z₁ _ z₂ _ ↦ by simpa [dist_eq_norm] using (hL_hjb μ₁ s).dist_le_mul z₁ z₂)
    hpert t ht
  have hgb_delta : gronwallBound ‖u₁ M₁.horizon - u₂ M₁.horizon‖ (L_hjb : ℝ)
      (Real.sqrt (d : ℝ) * (C_F : ℝ) * M_μ) (M₁.horizon - t) ≤
      gronwallBound δ_T (L_hjb : ℝ) (Real.sqrt (d : ℝ) * (C_F : ℝ) * M_μ) (M₁.horizon - t) := by
    rw [gronwallBound_of_K_ne_0 hLhjb_pos.ne', gronwallBound_of_K_ne_0 hLhjb_pos.ne']
    exact add_le_add (mul_le_mul_of_nonneg_right huT (Real.exp_nonneg _)) le_rfl
  exact (hgr.trans hgb_delta).trans (gronwallBound_le_mul_exp (T := M₁.horizon) hδT hLhjb_pos
    (by positivity) (by linarith [ht.1, ht₀]))

private theorem hjbFieldOfMeasure_lipschitzWith_aux {d : ℕ} (M : FiniteStateMFG d)
    (hLH : ∃ L_H : ℝ≥0, 0 < (L_H : ℝ) ∧ ∀ x : Fin d, LipschitzWith L_H (M.hamiltonian x)) :
    ∃ L_hjb : ℝ≥0, 0 < (L_hjb : ℝ) ∧ ∀ μ : ℝ → EuclideanSpace ℝ (Fin d),
      ∀ s : ℝ, LipschitzWith L_hjb (hjbFieldOfMeasure M μ s) := by
  obtain ⟨L_H, _, hLH⟩ := hLH
  let L_hjb : ℝ≥0 := ((2 : ℝ) * (d : ℝ) * (L_H : ℝ) + 1).toNNReal
  refine ⟨L_hjb, by rw [Real.coe_toNNReal _ (by positivity)]; positivity,
    fun μ s ↦ LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 : ‖hjbFieldOfMeasure M μ s u₁ - hjbFieldOfMeasure M μ s u₂‖ ≤
      Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ) * (L_H : ℝ) * ‖u₁ - u₂‖) := by
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    have hdiff : (hjbFieldOfMeasure M μ s u₁ - hjbFieldOfMeasure M μ s u₂).ofLp x =
        M.hamiltonian x (discreteGrad u₂ x) - M.hamiltonian x (discreteGrad u₁ x) := by
      change -M.extHamiltonian x (μ s) (discreteGrad u₁ x) -
        (-M.extHamiltonian x (μ s) (discreteGrad u₂ x)) = _
      rw [FiniteStateMFG.extHamiltonian_def, FiniteStateMFG.extHamiltonian_def]; ring
    rw [hdiff]
    have hlip_g : |M.hamiltonian x (discreteGrad u₂ x) - M.hamiltonian x (discreteGrad u₁ x)| ≤
        (L_H : ℝ) * ‖discreteGrad u₂ x - discreteGrad u₁ x‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using
        (hLH x).dist_le_mul (discreteGrad u₂ x) (discreteGrad u₁ x)
    have hgrad_bd :
        ‖discreteGrad u₂ x - discreteGrad u₁ x‖ ≤ 2 * Real.sqrt (d : ℝ) * ‖u₁ - u₂‖ := by
      rw [← discreteGrad_sub, ← norm_sub_rev u₂ u₁]
      exact norm_discreteGrad_le (M := ‖u₂ - u₁‖) (norm_nonneg _)
        (fun y ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u₂ - u₁) y) x
    exact (hlip_g.trans (mul_le_mul_of_nonneg_left hgrad_bd L_H.2)).trans_eq (by ring)
  exact (h1.trans_eq (by
    calc Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ) * (L_H : ℝ) * ‖u₁ - u₂‖)
      _ = 2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (L_H : ℝ) * ‖u₁ - u₂‖ := by ring
      _ = 2 * (d : ℝ) * (L_H : ℝ) * ‖u₁ - u₂‖ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg d)])).trans
    (by nlinarith [norm_nonneg (u₁ - u₂)])

private theorem exists_hjbSolOfMeasure_of_lip {d : ℕ} {M : FiniteStateMFG d}
    (hLH : ∃ L_H : ℝ≥0, 0 < (L_H : ℝ) ∧ ∀ x : Fin d, LipschitzWith L_H (M.hamiltonian x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon)
    {μ : ℝ → EuclideanSpace ℝ (Fin d)} (hμ_cont : ContinuousOn μ (Icc t₀ M.horizon))
    (hμ_simp : ∀ t ∈ Icc t₀ M.horizon, μ t ∈ probSimplexSet d) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn u (Icc t₀ M.horizon) ∧
      (∀ x : Fin d, (u M.horizon).ofLp x = M.terminalCost x (μ M.horizon)) ∧
      (∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d,
        HasDerivWithinAt (fun s ↦ (u s).ofLp x)
          (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) (Icc t₀ M.horizon) t) := by
  obtain ⟨L_hjb, _, hL_hjb⟩ := hjbFieldOfMeasure_lipschitzWith_aux M hLH
  let T := M.horizon
  let μExt : ℝ → EuclideanSpace ℝ (Fin d) := IccExtend ht₀.2 (fun t : Icc t₀ T ↦ μ t.1)
  have hμExt_cont : Continuous μExt :=
    (continuousOn_iff_continuous_domRestrict.mp hμ_cont).Icc_extend'
  have hμExt_simp : ∀ r : ℝ, μExt r ∈ probSimplexSet d :=
    fun r ↦ hμ_simp _ (projIcc t₀ T ht₀.2 r).2
  let vRev : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun s z ↦ -hjbFieldOfMeasure M μExt (T - s) z
  have hvRev_cont : ∀ z, ContinuousOn (fun s ↦ vRev s z) (Icc 0 (T - t₀)) := fun z ↦
    (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun x ↦ by
      change Continuous (fun s ↦ -(M.hamiltonian x (discreteGrad z x) +
        M.runningMeanFieldCost x (μExt (T - s))))
      exact (continuous_const.add ((hF_cont x).comp_continuous
        (hμExt_cont.comp (continuous_const.sub continuous_id))
        (fun s ↦ hμExt_simp (T - s)))).neg)).neg).continuousOn
  have hvRev_lip : ∀ s ∈ Icc 0 (T - t₀), LipschitzWith L_hjb (vRev s) := fun s _ ↦
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖-hjbFieldOfMeasure M μExt (T - s) z₁ - (-hjbFieldOfMeasure M μExt (T - s) z₂)‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev]
      simpa [dist_eq_norm] using (hL_hjb μExt (T - s)).dist_le_mul z₁ z₂
  obtain ⟨q, hq_cont, hq_0, hq_dIcc, -, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (sub_nonneg.mpr ht₀.2) hvRev_cont hvRev_lip
      (WithLp.toLp 2 (fun x : Fin d ↦ M.terminalCost x (μ T)))
  have hmap_fwd : MapsTo (fun t : ℝ ↦ T - t) (Icc t₀ T) (Icc 0 (T - t₀)) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t ↦ q (T - t),
    hq_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_fwd,
    fun x ↦ by dsimp only [T]; rw [sub_self, hq_0], fun t ht x ↦ ?_⟩
  have hsub_d : HasDerivWithinAt (fun r : ℝ ↦ T - r) (-1 : ℝ) (Icc t₀ T) t :=
    (by simpa only [zero_sub] using (hasDerivAt_id' t).const_sub T :
      HasDerivAt (fun r : ℝ ↦ T - r) (-1 : ℝ) t).hasDerivWithinAt
  have hdq := (hq_dIcc (T - t) (hmap_fwd ht)).scomp t hsub_d hmap_fwd
  have hv_eq : vRev (T - t) (q (T - t)) = -hjbFieldOfMeasure M μ t (q (T - t)) := by
    dsimp only [vRev, hjbFieldOfMeasure, μExt]
    rw [sub_sub_cancel, IccExtend_of_mem ht₀.2 (fun t : Icc t₀ T ↦ μ t.1) ht]
  rw [hv_eq] at hdq
  exact (EuclideanSpace.proj x).hasFDerivAt.comp_hasDerivWithinAt t
    (by simpa only [Function.comp_def, neg_one_smul, neg_neg] using hdq)

private theorem exists_hjbSolOfMeasure {d : ℕ} {M : FiniteStateMFG d}
    (hA_ne : M.rateSet.Nonempty) (hA_comp : IsCompact M.rateSet)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon)
    {μ : ℝ → EuclideanSpace ℝ (Fin d)} (hμ_cont : ContinuousOn μ (Icc t₀ M.horizon))
    (hμ_simp : ∀ t ∈ Icc t₀ M.horizon, μ t ∈ probSimplexSet d) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn u (Icc t₀ M.horizon) ∧
      (∀ x : Fin d, (u M.horizon).ofLp x = M.terminalCost x (μ M.horizon)) ∧
      (∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d,
        HasDerivWithinAt (fun s ↦ (u s).ofLp x)
          (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) (Icc t₀ M.horizon) t) :=
  exists_hjbSolOfMeasure_of_lip (exists_lipschitzWith_hamiltonian_max M hA_ne hA_comp hf_cont)
    hF_cont ht₀ hμ_cont hμ_simp

/-- **Existence of classical solutions to the finite-state MFG ODE system** on `[t₀, M.horizon]`
for any regular MFG `M` (`IsRegularMFG M`), `t₀ ∈ [0, M.horizon]`, and `η : ProbSimplex d`. -/
theorem FiniteStateMFG.exists_mfgSystemSolutionOn {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d) :
    ∃ u μ : ℝ → EuclideanSpace ℝ (Fin d), IsMFGSystemSolutionOn M t₀ η u μ := by
  rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀_lt
  · have hbot : ∀ {f : ℝ → ℝ} {d_val t : ℝ}, t ∈ Icc M.horizon M.horizon →
        HasDerivWithinAt f d_val (Icc M.horizon M.horizon) t := fun ht ↦ by
      rw [hasDerivWithinAt_iff_tendsto_slope, show Icc M.horizon M.horizon \ {_} = ∅ by
        ext s; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ hne (le_antisymm (h2.trans ht.1) (ht.2.trans h1)), by simp⟩,
        nhdsWithin_empty]
      exact tendsto_bot
    exact ⟨fun _ ↦ WithLp.toLp 2 (fun x : Fin d ↦ M.terminalCost x (η : EuclideanSpace ℝ (Fin d))),
      fun _ ↦ (η : EuclideanSpace ℝ (Fin d)), le_rfl, continuousOn_const, continuousOn_const,
      fun _ _ ↦ η.2, rfl, fun _ ↦ rfl, fun _ ht _ ↦ hbot ht, fun _ ht _ ↦ hbot ht⟩
  · have ht₀_le : t₀ ≤ M.horizon := ht₀_lt.le
    have hreg_c := hreg
    obtain ⟨_, hA_ne, hA_comp, hA_nonneg, hf_cont, hγ, hF_diff, hg_diff, hF_lip, hg_lip, _, _, _⟩ :=
      hreg_c
    have hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d) :=
      fun x η hη ↦ (hF_diff x η hη).continuousAt.continuousWithinAt
    obtain ⟨C_F, hCF⟩ := exists_lipschitzOnWith_of_fderiv_compact_convex hF_diff hF_lip
    obtain ⟨C_g, hCg⟩ := exists_lipschitzOnWith_of_fderiv_compact_convex hg_diff hg_lip
    obtain ⟨L_hjb, hLhjb_pos, hL_hjb⟩ := hjbFieldOfMeasure_lipschitzWith M hA_ne hA_comp hf_cont
    obtain ⟨R_A, hRA_nn, hRA⟩ :=
      exists_norm_bound_admissibleRateVec (d := d) M.rateSet hA_ne hA_comp
    have hγ_cont : ∀ x : Fin d, Continuous (M.rateSelector x) :=
      fun x ↦ continuous_of_isOptimalRateSelector hA_comp (hf_cont x) (hγ x)
    let C_KFP : ℝ≥0 := (Real.sqrt (d : ℝ) * R_A).toNNReal
    have hcomp_dom : CompactSpace (Icc t₀ M.horizon) := isCompact_iff_compactSpace.mp isCompact_Icc
    let K_μ : Set C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) :=
      {f | (∀ t : Icc t₀ M.horizon, f t ∈ probSimplexSet d) ∧ LipschitzWith C_KFP f}
    have hK_comp : IsCompact K_μ := isCompact_simplexLipTraj C_KFP
    have hK_conv : Convex ℝ K_μ := convex_simplexLipTraj C_KFP
    let f₀ : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) :=
      ContinuousMap.const _ (η : EuclideanSpace ℝ (Fin d))
    have hf₀_mem : f₀ ∈ K_μ := ⟨fun _ ↦ η.2, (LipschitzWith.const _).weaken C_KFP.2⟩
    have hK_ne : K_μ.Nonempty := ⟨f₀, hf₀_mem⟩
    classical
    choose uOf_raw huOf_raw_spec using
      fun f : {g : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) //
          ∀ t : Icc t₀ M.horizon, g t ∈ probSimplexSet d} ↦
        exists_hjbSolOfMeasure hA_ne hA_comp hf_cont hF_cont ht₀
          ((f.1.continuous.Icc_extend' : Continuous (IccExtend ht₀_le f.1)).continuousOn)
          (fun t ht ↦ by rw [IccExtend_of_mem ht₀_le f.1 ht]; exact f.2 ⟨t, ht⟩)
    let uOf : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) →
        ℝ → EuclideanSpace ℝ (Fin d) := fun f ↦
      if hf : ∀ t : Icc t₀ M.horizon, f t ∈ probSimplexSet d then uOf_raw ⟨f, hf⟩ else 0
    have huOf_cont : ∀ f, ContinuousOn (uOf f) (Icc t₀ M.horizon) := fun f ↦ by
      dsimp only [uOf]
      split_ifs with hf
      · exact (huOf_raw_spec ⟨f, hf⟩).1
      · exact continuousOn_const
    have huOf_spec : ∀ f ∈ K_μ,
        ContinuousOn (uOf f) (Icc t₀ M.horizon) ∧
        (∀ x : Fin d, (uOf f M.horizon).ofLp x =
          M.terminalCost x (IccExtend ht₀_le f M.horizon)) ∧
        (∀ t ∈ Icc t₀ M.horizon, ∀ x : Fin d,
          HasDerivWithinAt (fun s ↦ (uOf f s).ofLp x)
            (-M.extHamiltonian x (IccExtend ht₀_le f t) (discreteGrad (uOf f t) x))
            (Icc t₀ M.horizon) t) := fun f hf ↦ by
      dsimp only [uOf]
      split_ifs with hf'
      · exact huOf_raw_spec ⟨f, hf'⟩
      · exact absurd hf.1 hf'
    let αOf : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun f t y x ↦ (M.rateSelector y (discreteGrad (uOf f t) y)).ofLp x
    have hαOf_cont : ∀ f, ContinuousOn (αOf f) (Icc t₀ M.horizon) := fun f ↦
      continuousOn_pi.2 fun y ↦ continuousOn_pi.2 fun x ↦
        (EuclideanSpace.proj x).continuous.comp_continuousOn <|
          (hγ_cont y).comp_continuousOn ((continuous_discreteGrad y).comp_continuousOn
            (huOf_cont f))
    have hαOf_mem : ∀ f, ∀ t ∈ Icc t₀ M.horizon, αOf f t ∈ TransitionRateMatrix M.rateSet :=
      fun f t _ y ↦ (hγ y (discreteGrad (uOf f t) y)).1
    let νOf := fun f ↦ stateLawFrom t₀ M.horizon η (αOf f)
    have hνOf_law : ∀ f, IsStateLawFrom t₀ M.horizon η (αOf f) (νOf f) := fun f ↦
      isStateLawFrom_stateLawFrom_of_continuousOn ht₀_le hA_nonneg η (hαOf_cont f) (hαOf_mem f)
    have hkfp_norm_le : ∀ f, ∀ t ∈ Icc t₀ M.horizon, ‖kfpField (αOf f) t (νOf f t)‖ ≤ (C_KFP : ℝ) :=
      fun f t ht ↦ by
        rw [Real.coe_toNNReal _ (by positivity)]
        refine norm_le_sqrt_mul_of_abs_ofLp_le hRA_nn fun x ↦ ?_
        rw [kfpField_ofLp]
        have hν_sim := (hνOf_law f).2.2.1 t ht
        calc |∑ y : Fin d, (νOf f t).ofLp y * αOf f t y x|
          _ ≤ ∑ y : Fin d, |(νOf f t).ofLp y * αOf f t y x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y : Fin d, (νOf f t).ofLp y * R_A := Finset.sum_le_sum fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (hν_sim.1 y)]
              refine mul_le_mul_of_nonneg_left ?_ (hν_sim.1 y)
              have h1 : |αOf f t y x| ≤ ‖M.rateSelector y (discreteGrad (uOf f t) y)‖ := by
                simpa [αOf, Real.norm_eq_abs] using
                  PiLp.norm_apply_le (M.rateSelector y (discreteGrad (uOf f t) y)) x
              exact h1.trans (hRA y _ (hγ y (discreteGrad (uOf f t) y)).1)
          _ = R_A := by rw [← Finset.sum_mul, hν_sim.2, one_mul]
    have hνOf_lip : ∀ f, LipschitzOnWith C_KFP (νOf f) (Icc t₀ M.horizon) := fun f ↦
      (convex_Icc t₀ M.horizon).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t ↦ kfpField (αOf f) t (νOf f t))
        (fun t ht ↦ hasDerivWithinAt_of_coord_hasDerivWithinAt _
          fun x ↦ by
            simpa only [kfpField_ofLp] using
              stateLawFrom_hasDerivWithinAt ht₀_le hA_nonneg η (hαOf_cont f) (hαOf_mem f) ht x)
        fun t ht ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hkfp_norm_le f t ht
    let Φ_fp : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) →
        C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) := fun f ↦
      { toFun := fun t ↦ νOf f t.1
        continuous_toFun := continuousOn_iff_continuous_domRestrict.mp (hνOf_law f).1 }
    have hΦ_maps : MapsTo Φ_fp K_μ K_μ := fun f _ ↦
      ⟨fun t ↦ (hνOf_law f).2.2.1 t.1 t.2, LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦
        (hνOf_lip f).dist_le_mul t₁.1 t₁.2 t₂.1 t₂.2⟩
    let C_u : ℝ := (Real.sqrt (d : ℝ) * (C_g : ℝ) +
        Real.sqrt (d : ℝ) * (C_F : ℝ) / (L_hjb : ℝ)) * Real.exp ((L_hjb : ℝ) * M.horizon)
    have hCu_nn : 0 ≤ C_u := by positivity
    have hCu : ∀ f₁ ∈ K_μ, ∀ f₂ ∈ K_μ,
        ∀ t ∈ Icc t₀ M.horizon, ‖uOf f₁ t - uOf f₂ t‖ ≤ C_u * dist f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂ t ht
      have hsimp : ∀ f ∈ K_μ, ∀ s ∈ Icc t₀ M.horizon,
          IccExtend ht₀_le f s ∈ probSimplexSet d := fun f hf s hs ↦ by
        rw [IccExtend_of_mem ht₀_le f hs]; exact hf.1 ⟨s, hs⟩
      have hu_T : ‖uOf f₁ M.horizon - uOf f₂ M.horizon‖ ≤
          Real.sqrt (d : ℝ) * (C_g : ℝ) * dist f₁ f₂ := by
        rw [mul_assoc]; refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
        have hT_mem : M.horizon ∈ Icc t₀ M.horizon := ⟨ht₀_le, le_rfl⟩
        rw [PiLp.sub_apply, (huOf_spec f₁ hf₁).2.1 x, (huOf_spec f₂ hf₂).2.1 x,
          IccExtend_of_mem ht₀_le f₁ hT_mem, IccExtend_of_mem ht₀_le f₂ hT_mem]
        exact (show dist _ _ ≤ (C_g : ℝ) * dist (f₁ ⟨M.horizon, hT_mem⟩)
          (f₂ ⟨M.horizon, hT_mem⟩) from (hCg x).dist_le_mul _ (hf₁.1 ⟨M.horizon, hT_mem⟩) _
          (hf₂.1 ⟨M.horizon, hT_mem⟩)).trans (mul_le_mul_of_nonneg_left
          (ContinuousMap.dist_apply_le_dist (⟨M.horizon, hT_mem⟩ : Icc t₀ M.horizon)) C_g.2)
      have hμ_bd : ∀ s ∈ Icc t₀ M.horizon,
          ‖IccExtend ht₀_le f₁ s - IccExtend ht₀_le f₂ s‖ ≤ dist f₁ f₂ := fun s hs ↦ by
        rw [IccExtend_of_mem ht₀_le f₁ hs, IccExtend_of_mem ht₀_le f₂ hs, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (⟨s, hs⟩ : Icc t₀ M.horizon)
      exact (hjb_backward_gronwall_bound rfl rfl rfl hLhjb_pos hL_hjb hCF ht₀.1
        (huOf_spec f₁ hf₁).1 (hsimp f₁ hf₁) (huOf_spec f₁ hf₁).2.2
        (huOf_spec f₂ hf₂).1 (hsimp f₂ hf₂) (huOf_spec f₂ hf₂).2.2
        (by positivity) dist_nonneg hu_T hμ_bd t ht).trans_eq (by dsimp only [C_u]; ring)
    have hΦ_cont : ContinuousOn Φ_fp K_μ := by
      obtain ⟨R_K, hRK⟩ := hK_comp.isBounded.subset_closedBall f₀
      obtain ⟨R_0, hR0⟩ := isCompact_Icc.exists_bound_of_continuousOn (huOf_spec f₀ hf₀_mem).1
      let R_u : ℝ := 2 * Real.sqrt (d : ℝ) * (max R_0 0 + C_u * max R_K 0)
      have hu_ball : ∀ f ∈ K_μ, ∀ s ∈ Icc t₀ M.horizon, ∀ y : Fin d,
          discreteGrad (uOf f s) y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_u :=
        fun f hf s hs y ↦ by
          rw [mem_closedBall_zero_iff]
          have hfn : ‖uOf f s‖ ≤ max R_0 0 + C_u * max R_K 0 := by
            have h1 := hCu f hf f₀ hf₀_mem s hs
            have h2 := (hR0 s hs).trans (le_max_left R_0 0)
            have h3 := (mem_closedBall.mp (hRK hf)).trans (le_max_left R_K 0)
            have htri := norm_sub_le_norm_sub_add_norm_sub (uOf f s) (uOf f₀ s) 0
            rw [sub_zero, sub_zero] at htri
            exact htri.trans (by nlinarith [mul_le_mul_of_nonneg_left h3 hCu_nn])
          exact (norm_discreteGrad_le (M := ‖uOf f s‖) (norm_nonneg _)
            (fun z ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (uOf f s) z) y).trans
            (by dsimp only [R_u]; gcongr)
      rw [Metric.continuousOn_iff]; intro f₁ hf₁ ε hε
      let L_kfp : ℝ := (d : ℝ) * R_A + 1
      have hLkfp_pos : 0 < L_kfp := by positivity
      let M_exp : ℝ := Real.sqrt (d : ℝ) * Real.exp (L_kfp * M.horizon) / L_kfp + 1
      let ε_γ : ℝ := ε / (2 * M_exp)
      have hεγ : 0 < ε_γ := by positivity
      choose δ_y hδy_pos hδy using fun y : Fin d ↦ Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
          R_u).uniformContinuousOn_of_continuous (hγ_cont y).continuousOn) ε_γ hεγ
      let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_y
      have hδ_min : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun y _ ↦ hδy_pos y
      refine ⟨δ_min / (2 * Real.sqrt (d : ℝ) * C_u + 1), by positivity, fun f₂ hf₂ hdf ↦ ?_⟩
      have hle_half : dist (Φ_fp f₂) (Φ_fp f₁) ≤ ε / 2 := by
        rw [ContinuousMap.dist_le (by positivity)]
        intro ⟨t, ht⟩; rw [dist_eq_norm]; change ‖νOf f₂ t - νOf f₁ t‖ ≤ ε / 2
        have hν_d : ∀ f, ∀ s ∈ Ioo t₀ M.horizon,
            HasDerivAt (νOf f) (kfpField (αOf f) s (νOf f s)) s := fun f s hs ↦
          hasDerivAt_of_coord_hasDerivWithinAt _ hs fun x ↦ by
            simpa only [kfpField_ofLp] using
              stateLawFrom_hasDerivWithinAt ht₀_le hA_nonneg η (hαOf_cont f) (hαOf_mem f)
                (Ioo_subset_Icc_self hs) x
        have hkfp_lip : ∀ s ∈ Ioo t₀ M.horizon, ∀ u₁ u₂ : EuclideanSpace ℝ (Fin d),
            ‖kfpField (αOf f₂) s u₁ - kfpField (αOf f₂) s u₂‖ ≤ L_kfp * ‖u₁ - u₂‖ :=
          fun s _ u₁ u₂ ↦ (norm_kfpField_sub_le hRA_nn (fun y x ↦
            (show |αOf f₂ s y x| ≤ ‖M.rateSelector y (discreteGrad (uOf f₂ s) y)‖ from by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (M.rateSelector y (discreteGrad (uOf f₂ s) y)) x).trans
              (hRA y _ (hγ y (discreteGrad (uOf f₂ s) y)).1)) u₁ u₂).trans
            (by dsimp only [L_kfp]; nlinarith [norm_nonneg (u₁ - u₂)])
        have hkfp_pert : ∀ s ∈ Ioo t₀ M.horizon,
            ‖kfpField (αOf f₂) s (νOf f₁ s) - kfpField (αOf f₁) s (νOf f₁ s)‖ ≤
              Real.sqrt (d : ℝ) * ε_γ := fun s hs ↦ by
          have hs_m := Ioo_subset_Icc_self hs
          refine norm_kfpField_rate_sub_le ((hνOf_law f₁).2.2.1 s hs_m) hεγ.le fun y x ↦ ?_
          have hgd : dist (discreteGrad (uOf f₂ s) y) (discreteGrad (uOf f₁ s) y) < δ_y y := by
            rw [dist_eq_norm, ← discreteGrad_sub]
            have h1 := (norm_discreteGrad_le (u := uOf f₂ s - uOf f₁ s)
              (M := ‖uOf f₂ s - uOf f₁ s‖) (norm_nonneg _)
              (fun z ↦ by simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (uOf f₂ s - uOf f₁ s) z) y).trans
              (mul_le_mul_of_nonneg_left (hCu f₂ hf₂ f₁ hf₁ s hs_m) (by positivity))
            have h2 : (2 * Real.sqrt (d : ℝ)) * (C_u * dist f₂ f₁) < δ_min := by
              rw [lt_div_iff₀ (by positivity)] at hdf; nlinarith [dist_nonneg (x := f₂) (y := f₁)]
            exact (h1.trans_lt h2).trans_le (Finset.inf'_le δ_y (Finset.mem_univ y))
          have hsel : |αOf f₂ s y x - αOf f₁ s y x| ≤
              ‖M.rateSelector y (discreteGrad (uOf f₂ s) y) -
                M.rateSelector y (discreteGrad (uOf f₁ s) y)‖ := by
            simpa [αOf, Real.norm_eq_abs] using PiLp.norm_apply_le
              (M.rateSelector y (discreteGrad (uOf f₂ s) y) -
                M.rateSelector y (discreteGrad (uOf f₁ s) y)) x
          exact hsel.trans (by simpa [dist_eq_norm] using (hδy y _ (hu_ball f₂ hf₂ s hs_m y) _
            (hu_ball f₁ hf₁ s hs_m y) hgd).le)
        have hgr := ODE.norm_sol_sub_le_of_perturbed
          (hνOf_law f₂).1 (hν_d f₂) (fun _ _ ↦ mem_univ _)
          (hνOf_law f₁).1 (hν_d f₁) (fun _ _ ↦ mem_univ _)
          (fun s hs u₁ _ u₂ _ ↦ hkfp_lip s hs u₁ u₂) hkfp_pert t ht
        rw [(hνOf_law f₂).2.1, (hνOf_law f₁).2.1, sub_self, norm_zero] at hgr
        have hgb := hgr.trans (gronwallBound_le_mul_exp (T := M.horizon) le_rfl hLkfp_pos
          (by positivity) (by linarith [ht.2, ht₀.1]))
        have hrew : (0 + Real.sqrt (d : ℝ) * ε_γ / L_kfp) * Real.exp (L_kfp * M.horizon) ≤
            ε_γ * M_exp := by
          dsimp only [M_exp]
          linarith [hεγ, show (0 + Real.sqrt (d : ℝ) * ε_γ / L_kfp) * Real.exp (L_kfp * M.horizon) =
            ε_γ * (Real.sqrt (d : ℝ) * Real.exp (L_kfp * M.horizon) / L_kfp) by ring]
        have hMexp_pos : 0 < M_exp := by dsimp only [M_exp]; positivity
        have hε_eq : ε_γ * M_exp = ε / 2 := by dsimp only [ε_γ]; field_simp [hMexp_pos.ne']
        linarith
      linarith
    obtain ⟨fstar, hfstar_mem, hfstar_fix⟩ :=
      TauCeti.schauderFixedPoint_closedConvex_continuousOn hK_comp.isClosed hK_conv hK_ne hΦ_cont
        hΦ_maps (hK_comp.of_isClosed_subset isClosed_closure
          (closure_minimal (image_subset_iff.mpr hΦ_maps) hK_comp.isClosed))
    have hμstar_eq : ∀ t ∈ Icc t₀ M.horizon, IccExtend ht₀_le fstar t = νOf fstar t :=
      fun t ht ↦ (IccExtend_of_mem ht₀_le fstar ht).trans
        (congrArg (fun g : C(Icc t₀ M.horizon, EuclideanSpace ℝ (Fin d)) ↦ g ⟨t, ht⟩)
          hfstar_fix.eq).symm
    have hlaw := hνOf_law fstar; have huspec := huOf_spec fstar hfstar_mem
    exact ⟨uOf fstar, νOf fstar, ht₀_le, huspec.1, hlaw.1, hlaw.2.2.1, hlaw.2.1,
      fun x ↦ (huspec.2.1 x).trans (by rw [hμstar_eq M.horizon ⟨ht₀_le, le_rfl⟩]),
      fun t ht x ↦ by simpa only [hμstar_eq t ht] using huspec.2.2 t ht x,
      fun t ht x ↦ by
        simpa only [αOf] using
          stateLawFrom_hasDerivWithinAt ht₀_le hA_nonneg η (hαOf_cont fstar) (hαOf_mem fstar)
            ht x⟩

/-! ## 3. Equilibrium Verification and Necessity -/

private theorem intervalIntegral_sum_eq_aux {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ((∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t) ∧
      IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hfx := hf x (Finset.mem_insert_self x s)
    obtain ⟨ih1, ih2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t :=
      funext fun t ↦ Finset.sum_insert hx
    refine ⟨?_, heq ▸ hfx.add ih2⟩
    rw [heq, intervalIntegral.integral_add hfx ih2, ih1, Finset.sum_insert hx]

private theorem intervalIntegral_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  exact (intervalIntegral_sum_eq_aux s f a b hf).1

private theorem sum_ofLp_mul_eq_inner_discreteGrad {d : ℕ} {A : Set ℝ} {x : Fin d}
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ AdmissibleRateVec A x)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∑ y : Fin d, a.ofLp y * w.ofLp y = ⟪a, discreteGrad w x⟫ := by
  rw [PiLp.inner_apply]
  have hsum0 := sum_ofLp_eq_zero_of_mem_admissibleRateVec ha
  calc ∑ y : Fin d, a.ofLp y * w.ofLp y
    _ = ∑ y : Fin d, a.ofLp y * (w.ofLp y - w.ofLp x) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul, sub_zero]
    _ = ∑ y : Fin d, ⟪a.ofLp y, (discreteGrad w x).ofLp y⟫ :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [discreteGrad_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem exists_lipschitzWith_hamiltonian_of_selector {d : ℕ} (M : FiniteStateMFG d)
    (hA_comp : IsCompact M.rateSet)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hγ : ∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p) :
    ∃ L_H : ℝ≥0, 0 < (L_H : ℝ) ∧ ∀ x : Fin d, LipschitzWith L_H (M.hamiltonian x) := by
  have hLip : ∀ x : Fin d, ∃ Lx : ℝ≥0, LipschitzWith Lx (M.hamiltonian x) := by
    intro x
    obtain ⟨R, hR⟩ := (isCompact_admissibleRateVec hA_comp x).isBounded.subset_closedBall 0
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (by simpa using hR (hγ x 0).1)
    refine ⟨R.toNNReal, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
    rw [Real.coe_toNNReal R hR0, Real.dist_eq, dist_eq_norm]
    have hhalf : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d),
        M.hamiltonian x q₁ - M.hamiltonian x q₂ ≤ R * ‖q₁ - q₂‖ := fun q₁ q₂ ↦ by
      let p₂ : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun y : Fin d ↦ if y = x then 0 else q₂.ofLp y)
      have hp₂_sub : p₂ ∈ gradSubspace x := by simp [p₂]
      let a := M.rateSelector x p₂
      have ha_mem : a ∈ AdmissibleRateVec M.rateSet x := (hγ x p₂).1
      have hq₂ : M.hamiltonian x q₂ =
          M.runningActionCost x a + ∑ y ∈ Finset.univ.erase x, a.ofLp y * q₂.ofLp y := by
        rw [M.hamiltonian_congr_offDiag x (p₂ := p₂) (fun y hy ↦ by simp [p₂, hy]),
          M.hamiltonian_eq_of_isOptimalRateSelector hp₂_sub (hγ x p₂),
          ← sum_erase_mul_eq_inner a hp₂_sub]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun y hy ↦ ?_)
        simp [p₂, Finset.ne_of_mem_erase hy]
      have hle := M.hamiltonian_le hA_comp x (hf_cont x) q₁ ha_mem
      have ha_norm : ‖a‖ ≤ R := by simpa using hR ha_mem
      have hsum_sub : (∑ y ∈ Finset.univ.erase x, a.ofLp y * q₁.ofLp y) -
          ∑ y ∈ Finset.univ.erase x, a.ofLp y * q₂.ofLp y =
          ∑ y ∈ Finset.univ.erase x, a.ofLp y * (q₁.ofLp y - q₂.ofLp y) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hdiff : M.hamiltonian x q₁ - M.hamiltonian x q₂ ≤
          ∑ y ∈ Finset.univ.erase x, a.ofLp y * (q₁.ofLp y - q₂.ofLp y) := by
        linarith [hle, hq₂, hsum_sub]
      let w : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun y ↦ if y = x then 0 else q₁.ofLp y - q₂.ofLp y)
      have hw_mem : w ∈ gradSubspace x := by simp [w]
      have hw_norm : ‖w‖ ≤ ‖q₁ - q₂‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        dsimp only [w]
        split_ifs
        · simpa using sq_nonneg (q₁.ofLp y - q₂.ofLp y)
        · exact le_rfl
      have hinner : ∑ y ∈ Finset.univ.erase x, a.ofLp y * (q₁.ofLp y - q₂.ofLp y) = ⟪a, w⟫ := by
        rw [← sum_erase_mul_eq_inner a hw_mem]
        exact Finset.sum_congr rfl fun y hy ↦ by simp [w, Finset.ne_of_mem_erase hy]
      calc M.hamiltonian x q₁ - M.hamiltonian x q₂
        _ ≤ ⟪a, w⟫ := hinner ▸ hdiff
        _ ≤ ‖a‖ * ‖w‖ := real_inner_le_norm a w
        _ ≤ R * ‖q₁ - q₂‖ := mul_le_mul ha_norm hw_norm (norm_nonneg _) hR0
    have h1 := hhalf p₁ p₂
    have h2 := hhalf p₂ p₁
    rw [norm_sub_rev] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  choose Lx hLx using hLip
  let L_H : ℝ≥0 := max (Finset.univ.sup Lx) 1
  exact ⟨L_H, by positivity, fun x ↦
    (hLx x).weaken ((Finset.le_sup (Finset.mem_univ x)).trans (le_max_left _ _))⟩

/-- **Dynamic-programming Bellman identity** for any measurable admissible control `α` against a
value trajectory `u` solving the backward HJB equation along `μ` on `[0, M.horizon]`. -/
theorem FiniteStateMFG.costFunctional_sub_inner_eq_integral {d : ℕ} (M : FiniteStateMFG d)
    (hT : 0 ≤ M.horizon) (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    (hγ : ∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p)
    {η : ProbSimplex d} {α : ℝ → Matrix (Fin d) (Fin d) ℝ} {μ u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hα : IsAdmissibleControl M.rateSet 0 M.horizon α)
    (hu_cont : ContinuousOn u (Icc 0 M.horizon))
    (hμ_cont : ContinuousOn μ (Icc 0 M.horizon))
    (hμ_simp : ∀ t ∈ Icc 0 M.horizon, μ t ∈ probSimplexSet d)
    (hu_T : ∀ x : Fin d, (u M.horizon).ofLp x = M.terminalCost x (μ M.horizon))
    (hu_deriv : ∀ t ∈ Icc 0 M.horizon, ∀ x : Fin d,
      HasDerivWithinAt (fun s ↦ (u s).ofLp x)
        (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) (Icc 0 M.horizon) t) :
    let ν := stateLawFrom 0 M.horizon η α
    let ψ : ℝ → ℝ := fun t ↦ ∑ x : Fin d, (ν t).ofLp x *
      (M.runningActionCost x (WithLp.toLp 2 (α t x)) +
        ⟪WithLp.toLp 2 (α t x), discreteGrad (u t) x⟫ - M.hamiltonian x (discreteGrad (u t) x))
    IntegrableOn ψ (Icc 0 M.horizon) ∧
      M.costFunctional η α μ - ∑ x : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp x * (u 0).ofLp x =
        ∫ t in (0 : ℝ)..M.horizon, ψ t := by
  intro ν ψ
  have hν := isStateLawFrom_stateLawFrom hT hA_nonneg hA_comp.bddAbove η hα
  have hγ_cont : ∀ x : Fin d, Continuous (M.rateSelector x) :=
    fun x ↦ continuous_of_isOptimalRateSelector hA_comp (hf_cont x) (hγ x)
  have hH_cont : ∀ x : Fin d,
      ContinuousOn (fun t ↦ M.hamiltonian x (discreteGrad (u t) x)) (Icc 0 M.horizon) := fun x ↦ by
    have hcont : ContinuousOn (fun t ↦ M.runningActionCost x (M.rateSelector x
          (discreteGrad (u t) x)) +
        ⟪M.rateSelector x (discreteGrad (u t) x), discreteGrad (u t) x⟫) (Icc 0 M.horizon) := by
      have hg_cont : ContinuousOn (fun t ↦ discreteGrad (u t) x) (Icc 0 M.horizon) :=
        (continuous_discreteGrad x).comp_continuousOn hu_cont
      have hsel_cont : ContinuousOn (fun t ↦ M.rateSelector x (discreteGrad (u t) x))
          (Icc 0 M.horizon) := (hγ_cont x).comp_continuousOn hg_cont
      exact ((hf_cont x).comp hsel_cont (fun t _ ↦ (hγ x _).1)).add (hsel_cont.inner hg_cont)
    exact hcont.congr fun t _ ↦ M.hamiltonian_eq_of_isOptimalRateSelector
      (discreteGrad_mem_gradSubspace (u t) x) (hγ x _)
  have hF_mu_cont : ∀ x : Fin d,
      ContinuousOn (fun t ↦ M.runningMeanFieldCost x (μ t)) (Icc 0 M.horizon) := fun x ↦
    (hF_cont x).comp hμ_cont hμ_simp
  have hExtH_cont : ∀ x : Fin d, ContinuousOn (fun t ↦
      -M.extHamiltonian x (μ t) (discreteGrad (u t) x)) (Icc 0 M.horizon) := fun x ↦
    ((hH_cont x).add (hF_mu_cont x)).neg.congr fun t _ ↦ by
      simp [FiniteStateMFG.extHamiltonian_def]
  choose Rx hRx using fun x : Fin d ↦
    (isCompact_admissibleRateVec hA_comp x).isBounded.subset_closedBall 0
  let M_α : ℝ := ∑ x : Fin d, max (Rx x) 0
  have hMα_nn : 0 ≤ M_α := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hα_norm_le : ∀ t ∈ Icc 0 M.horizon, ∀ x : Fin d, ‖WithLp.toLp 2 (α t x)‖ ≤ M_α :=
    fun t ht x ↦ by
      have h1 : ‖WithLp.toLp 2 (α t x)‖ ≤ max (Rx x) 0 :=
        (mem_closedBall_zero_iff.mp (hRx x (hα.2 t ht x))).trans (le_max_left _ _)
      exact h1.trans (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ x))
  have hα_entry_le : ∀ t ∈ Icc 0 M.horizon, ∀ y x : Fin d, |α t y x| ≤ M_α := fun t ht y x ↦
    le_trans (by simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 (α t y)) x) (hα_norm_le t ht y)
  have hkfp_intOn : ∀ x : Fin d,
      IntegrableOn (fun t ↦ ∑ y : Fin d, (ν t).ofLp y * α t y x) (Icc 0 M.horizon) := by
    intro x
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun y _ ↦
        (((EuclideanSpace.proj y).continuous.comp_continuousOn hν.1).aestronglyMeasurable
          measurableSet_Icc).mul
          (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
            (hα.1 y x)).aestronglyMeasurable) M_α ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ y : Fin d, (ν t).ofLp y * α t y x|
      _ ≤ ∑ y : Fin d, |(ν t).ofLp y * α t y x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Fin d, (ν t).ofLp y * M_α := Finset.sum_le_sum fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg ((hν.2.2.1 t ht).1 y)]
          exact mul_le_mul_of_nonneg_left (hα_entry_le t ht y x) ((hν.2.2.1 t ht).1 y)
      _ = M_α := by rw [← Finset.sum_mul, (hν.2.2.1 t ht).2, one_mul]
  have hf_intOn : ∀ x : Fin d,
      IntegrableOn (fun t ↦ M.runningActionCost x (WithLp.toLp 2 (α t x))) (Icc 0 M.horizon) := by
    intro x
    let S : Set (Fin d → ℝ) := {v | WithLp.toLp 2 v ∈ AdmissibleRateVec M.rateSet x}
    let toAd : Icc 0 M.horizon → S := fun t ↦ ⟨α t.1 x, hα.2 t.1 t.2 x⟩
    have htoAd_meas : Measurable toAd :=
      (Measurable.of_eval fun y ↦ hα.1 x y).subtype_mk
    have hfx_cont : Continuous (fun v : S ↦ M.runningActionCost x (WithLp.toLp 2 v.1)) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((hf_cont x).comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousOn
          fun _ hv ↦ hv)
    have hfx_meas : AEStronglyMeasurable
        (fun t ↦ M.runningActionCost x (WithLp.toLp 2 (α t x)))
        (volume.restrict (Icc 0 M.horizon)) :=
      (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
        (hfx_cont.measurable.comp htoAd_meas)).aestronglyMeasurable
    obtain ⟨Cfx, hCfx⟩ := (isCompact_admissibleRateVec hA_comp x).exists_bound_of_continuousOn
      (hf_cont x)
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top hfx_meas (max Cfx 0) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    exact (hCfx _ (hα.2 t ht x)).trans (le_max_left _ _)
  have hg_intOn : ∀ x : Fin d,
      IntegrableOn (fun t ↦ ⟪WithLp.toLp 2 (α t x), discreteGrad (u t) x⟫)
        (Icc 0 M.horizon) := by
    intro x
    have hsum_eq : (fun t ↦ ⟪WithLp.toLp 2 (α t x), discreteGrad (u t) x⟫) =
        fun t ↦ ∑ y : Fin d, α t x y * (discreteGrad (u t) x).ofLp y := by
      ext t; rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hgrad_cont : ContinuousOn (fun t ↦ discreteGrad (u t) x) (Icc 0 M.horizon) :=
      (continuous_discreteGrad x).comp_continuousOn hu_cont
    have hg_meas : AEStronglyMeasurable
        (fun t ↦ ⟪WithLp.toLp 2 (α t x), discreteGrad (u t) x⟫)
        (volume.restrict (Icc 0 M.horizon)) := by
      rw [hsum_eq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun y _ ↦ ?_
      have hgy_cont : ContinuousOn (fun t ↦ (discreteGrad (u t) x).ofLp y) (Icc 0 M.horizon) :=
        (EuclideanSpace.proj y).continuous.comp_continuousOn hgrad_cont
      exact (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
        (hα.1 x y)).aestronglyMeasurable.mul (hgy_cont.aestronglyMeasurable measurableSet_Icc)
    obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hgrad_cont
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top hg_meas (M_α * max Cu 0) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hα_norm_le t ht x)
      ((hCu t ht).trans (le_max_left _ _)) (norm_nonneg _) hMα_nn)
  have hν_bdd_mul : ∀ {x : Fin d} {φ : ℝ → ℝ}, IntegrableOn φ (Icc 0 M.horizon) →
      IntegrableOn (fun t ↦ (ν t).ofLp x * φ t) (Icc 0 M.horizon) := fun {x φ} hφ ↦ by
    have hνx_cont : ContinuousOn (fun t ↦ (ν t).ofLp x) (Icc 0 M.horizon) :=
      (EuclideanSpace.proj x).continuous.comp_continuousOn hν.1
    exact hφ.bdd_mul (hνx_cont.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_of_nonneg ((hν.2.2.1 t ht).1 x)]
        exact ODE.coord_le_of_mem_massSimplex (hν.2.2.1 t ht) x))
  have hψ_intOn : IntegrableOn ψ (Icc 0 M.horizon) := by
    refine integrable_finsetSum Finset.univ fun x _ ↦ hν_bdd_mul ?_
    exact ((hf_intOn x).add (hg_intOn x)).sub (hH_cont x).integrableOn_Icc
  have hii_of_intOn : ∀ {φ : ℝ → ℝ}, IntegrableOn φ (Icc 0 M.horizon) →
      IntervalIntegrable φ volume 0 M.horizon := fun hφ ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hφ.mono_set Ioc_subset_Icc_self)
  have hcost_intOn : ∀ x : Fin d, IntegrableOn (fun t ↦ (ν t).ofLp x *
      (M.runningActionCost x (WithLp.toLp 2 (α t x)) + M.runningMeanFieldCost x (μ t)))
      (Icc 0 M.horizon) := fun x ↦
    hν_bdd_mul ((hf_intOn x).add (hF_mu_cont x).integrableOn_Icc)
  have hkfp_u_intOn : ∀ x : Fin d, IntegrableOn
      (fun t ↦ (∑ y : Fin d, (ν t).ofLp y * α t y x) * (u t).ofLp x) (Icc 0 M.horizon) := by
    intro x
    have hux_cont : ContinuousOn (fun t ↦ (u t).ofLp x) (Icc 0 M.horizon) :=
      (EuclideanSpace.proj x).continuous.comp_continuousOn hu_cont
    obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hux_cont
    have hcongr :
        (fun t ↦ (∑ y : Fin d, (ν t).ofLp y * α t y x) * (u t).ofLp x) =
          fun t ↦ (u t).ofLp x * ∑ y : Fin d, (ν t).ofLp y * α t y x :=
      funext fun t ↦ mul_comm _ _
    rw [hcongr]
    exact (hkfp_intOn x).bdd_mul (hux_cont.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hCu))
  have hibp : ∀ x : Fin d,
      (∫ t in (0 : ℝ)..M.horizon,
        (ν t).ofLp x * (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) +
        (∑ y : Fin d, (ν t).ofLp y * α t y x) * (u t).ofLp x) =
      (ν M.horizon).ofLp x * M.terminalCost x (μ M.horizon) -
        (η : EuclideanSpace ℝ (Fin d)).ofLp x * (u 0).ofLp x := by
    intro x
    let f_x : ℝ → ℝ := fun t ↦ (ν t).ofLp x
    let g_x : ℝ → ℝ := fun t ↦ (u t).ofLp x
    let kfp_x : ℝ → ℝ := fun t ↦ ∑ y : Fin d, (ν t).ofLp y * α t y x
    let g'_x : ℝ → ℝ := fun t ↦ -M.extHamiltonian x (μ t) (discreteGrad (u t) x)
    have hkfp_ii : IntervalIntegrable kfp_x volume 0 M.horizon := hii_of_intOn (hkfp_intOn x)
    have hg'_ii : IntervalIntegrable g'_x volume 0 M.horizon :=
      hii_of_intOn (hExtH_cont x).integrableOn_Icc
    have hf_ac : AbsolutelyContinuousOnInterval f_x 0 M.horizon := by
      have hconst : AbsolutelyContinuousOnInterval
          (fun _ : ℝ ↦ (η : EuclideanSpace ℝ (Fin d)).ofLp x) 0 M.horizon :=
        (contDiffOn_const : ContDiffOn ℝ 1
          (fun _ : ℝ ↦ (η : EuclideanSpace ℝ (Fin d)).ofLp x)
          (uIcc 0 M.horizon)).absolutelyContinuousOnInterval
      have hint_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, kfp_x s)
          0 M.horizon :=
        hkfp_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
      exact (hconst.add hint_ac).congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht; exact (hν.2.2.2 t ht x).symm
    have hnot_end : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ M.horizon := by
      simp only [ae_iff, not_and_or, not_not]
      have hset : {t : ℝ | t = 0 ∨ t = M.horizon} = {0, M.horizon} := by ext t; simp
      rw [hset]
      exact Set.Finite.measure_zero (Set.toFinite ({0, M.horizon} : Set ℝ)) volume
    have hff' : ∀ᵐ t : ℝ, t ∈ uIoc 0 M.horizon → HasDerivAt f_x (kfp_x t) t := by
      filter_upwards [hkfp_ii.ae_hasDerivAt_integral, hnot_end] with t ht_int ⟨_, hneT⟩ ht_ioc
      have ht_oo : t ∈ Ioo 0 M.horizon := by
        rw [uIoc_of_le hT] at ht_ioc
        exact ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 hneT⟩
      have hd_int : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, kfp_x s) (kfp_x t) t :=
        ht_int (uIcc_of_le hT ▸ Ioo_subset_Icc_self ht_oo) 0 left_mem_uIcc
      have hd_add : HasDerivAt (fun r ↦ (η : EuclideanSpace ℝ (Fin d)).ofLp x +
          ∫ s in (0 : ℝ)..r, kfp_x s) (kfp_x t) t :=
        hd_int.const_add ((η : EuclideanSpace ℝ (Fin d)).ofLp x)
      exact hd_add.congr_of_eventuallyEq
        (Eventually.mono (Icc_mem_nhds ht_oo.1 ht_oo.2) fun r hr ↦ hν.2.2.2 r hr x)
    have hg_ac : AbsolutelyContinuousOnInterval g_x 0 M.horizon := by
      refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        (uIcc_of_le hT ▸ (EuclideanSpace.proj x).continuous.comp_continuousOn hu_cont)
        countable_empty ?_ hg'_ii
      intro t ht
      rw [min_eq_left hT, max_eq_right hT, sdiff_empty] at ht
      exact (hu_deriv t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hgg' : ∀ᵐ t : ℝ, t ∈ uIoc 0 M.horizon → HasDerivAt g_x (g'_x t) t := by
      filter_upwards [hnot_end] with t ⟨_, hneT⟩ ht_ioc
      have ht_oo : t ∈ Ioo 0 M.horizon := by
        rw [uIoc_of_le hT] at ht_ioc
        exact ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 hneT⟩
      exact (hu_deriv t (Ioo_subset_Icc_self ht_oo) x).hasDerivAt
        (Icc_mem_nhds ht_oo.1 ht_oo.2)
    have h_eq := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac hff' hgg'
    have hfg'_ii : IntervalIntegrable (fun t ↦ f_x t * g'_x t) volume 0 M.horizon :=
      hii_of_intOn (hν_bdd_mul (hExtH_cont x).integrableOn_Icc)
    have hkfpg_ii : IntervalIntegrable (fun t ↦ kfp_x t * g_x t) volume 0 M.horizon :=
      hii_of_intOn (hkfp_u_intOn x)
    rw [intervalIntegral.integral_add hfg'_ii hkfpg_ii]
    have hf0 : f_x 0 = (η : EuclideanSpace ℝ (Fin d)).ofLp x :=
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp x) hν.2.1
    have hgT : g_x M.horizon = M.terminalCost x (μ M.horizon) := hu_T x
    dsimp only [f_x, g_x] at h_eq hf0 hgT ⊢
    rw [hf0, hgT] at h_eq
    linarith [h_eq]
  have hsum_ibp :
      (∫ t in (0 : ℝ)..M.horizon, ∑ x : Fin d,
        ((ν t).ofLp x * (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) +
          (∑ y : Fin d, (ν t).ofLp y * α t y x) * (u t).ofLp x)) =
      (∑ x : Fin d, (ν M.horizon).ofLp x * M.terminalCost x (μ M.horizon)) -
        ∑ x : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp x * (u 0).ofLp x := by
    rw [intervalIntegral_sum_eq Finset.univ _ 0 M.horizon fun x _ ↦
      (hii_of_intOn (hν_bdd_mul (hExtH_cont x).integrableOn_Icc)).add
        (hii_of_intOn (hkfp_u_intOn x))]
    rw [Finset.sum_congr rfl fun x _ ↦ hibp x, Finset.sum_sub_distrib]
  have hsum_congr :
      EqOn (fun t ↦ (∑ x : Fin d, (ν t).ofLp x *
          (M.runningActionCost x (WithLp.toLp 2 (α t x)) + M.runningMeanFieldCost x (μ t))) +
        ∑ x : Fin d, ((ν t).ofLp x * (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) +
          (∑ y : Fin d, (ν t).ofLp y * α t y x) * (u t).ofLp x))
        ψ (Icc 0 M.horizon) := by
    intro t ht
    dsimp only [ψ]
    have hkfp_swap : ∑ x : Fin d, (∑ y : Fin d, (ν t).ofLp y * α t y x) * (u t).ofLp x =
        ∑ y : Fin d, (ν t).ofLp y * ⟪WithLp.toLp 2 (α t y), discreteGrad (u t) y⟫ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact congrArg ((ν t).ofLp y * ·)
        (sum_ofLp_mul_eq_inner_discreteGrad (hα.2 t ht y) (u t))
    rw [Finset.sum_add_distrib, hkfp_swap]
    simp only [FiniteStateMFG.extHamiltonian_def]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hcost_ii : IntervalIntegrable (fun t ↦ ∑ x : Fin d, (ν t).ofLp x *
      (M.runningActionCost x (WithLp.toLp 2 (α t x)) + M.runningMeanFieldCost x (μ t)))
      volume 0 M.horizon := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (show IntegrableOn _ (Icc 0 M.horizon) volume from
      integrable_finsetSum Finset.univ fun x _ ↦ hcost_intOn x).mono_set Ioc_subset_Icc_self
  have hibp_ii : IntervalIntegrable (fun t ↦ ∑ x : Fin d,
      ((ν t).ofLp x * (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) +
        (∑ y : Fin d, (ν t).ofLp y * α t y x) * (u t).ofLp x)) volume 0 M.horizon := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.mono_set (t := Icc 0 M.horizon) ?_ Ioc_subset_Icc_self
    refine integrable_finsetSum Finset.univ fun x _ ↦ ?_
    exact ((hν_bdd_mul (x := x) (hExtH_cont x).integrableOn_Icc).add (hkfp_u_intOn x)).congr
      (Eventually.of_forall fun t ↦ Pi.add_apply _ _ t)
  have hint_eq :
      (∫ t in (0 : ℝ)..M.horizon, ∑ x : Fin d, (ν t).ofLp x *
        (M.runningActionCost x (WithLp.toLp 2 (α t x)) + M.runningMeanFieldCost x (μ t))) +
      (∫ t in (0 : ℝ)..M.horizon, ∑ x : Fin d,
        ((ν t).ofLp x * (-M.extHamiltonian x (μ t) (discreteGrad (u t) x)) +
          (∑ y : Fin d, (ν t).ofLp y * α t y x) * (u t).ofLp x)) =
      ∫ t in (0 : ℝ)..M.horizon, ψ t := by
    rw [← intervalIntegral.integral_add hcost_ii hibp_ii]
    refine intervalIntegral.integral_congr fun t ht ↦ hsum_congr (uIcc_of_le hT ▸ ht)
  refine ⟨hψ_intOn, ?_⟩
  rw [FiniteStateMFG.costFunctional_def]
  change (∫ t in (0 : ℝ)..M.horizon, ∑ x : Fin d, (ν t).ofLp x *
      (M.runningActionCost x (WithLp.toLp 2 (α t x)) + M.runningMeanFieldCost x (μ t))) +
    ∑ x : Fin d, (ν M.horizon).ofLp x * M.terminalCost x (μ M.horizon) -
      ∑ x : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp x * (u 0).ofLp x =
    ∫ t in (0 : ℝ)..M.horizon, ψ t
  linarith [hsum_ibp, hint_eq]

/-- **MFG Verification Theorem**: if `(u, μ)` solves `IsMFGSystemSolution M η u μ` (under
compact nonnegative `M.rateSet`, continuous costs, and optimal rate selector `M.rateSelector`),
then `(M.equilibriumControl u, μ)` is an `IsMFGEquilibrium` over all measurable admissible controls
with optimal expected cost `∑ x, η_x * (u 0)_x`. -/
theorem FiniteStateMFG.isMFGEquilibrium_of_solution {d : ℕ} (M : FiniteStateMFG d)
    (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    (hγ : ∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p)
    {η : ProbSimplex d} {u μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsMFGSystemSolution M η u μ) :
    IsMFGEquilibrium M η (M.equilibriumControl u) μ ∧
      M.costFunctional η (M.equilibriumControl u) μ =
        ∑ x : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp x * (u 0).ofLp x := by
  obtain ⟨hT, hu_cont, hμ_cont, hμ_simp, hμ_0, hu_T, hu_deriv, hμ_deriv⟩ := hsol
  have hγ_cont : ∀ x : Fin d, Continuous (M.rateSelector x) :=
    fun x ↦ continuous_of_isOptimalRateSelector hA_comp (hf_cont x) (hγ x)
  let α_eq := M.equilibriumControl u
  have hα_cont : ContinuousOn α_eq (Icc 0 M.horizon) :=
    continuousOn_pi.2 fun x ↦ continuousOn_pi.2 fun y ↦
      (EuclideanSpace.proj y).continuous.comp_continuousOn
        ((hγ_cont x).comp_continuousOn ((continuous_discreteGrad x).comp_continuousOn hu_cont))
  have hα_mem : ∀ t ∈ Icc 0 M.horizon, α_eq t ∈ TransitionRateMatrix M.rateSet :=
    fun t _ x ↦ (hγ x _).1
  have hα_eq : IsAdmissibleControl M.rateSet 0 M.horizon α_eq :=
    isAdmissibleControl_of_continuousOn hα_cont hα_mem
  have hμ_law : IsStateLawFrom 0 M.horizon η α_eq μ := by
    refine ⟨hμ_cont, hμ_0, hμ_simp, fun t ht x ↦ ?_⟩
    let kfp_x : ℝ → ℝ := fun s ↦ ∑ y : Fin d, (μ s).ofLp y * α_eq s y x
    have hkfp_cont : ContinuousOn kfp_x (Icc 0 M.horizon) :=
      continuousOn_finsetSum Finset.univ fun y _ ↦
        ((EuclideanSpace.proj y).continuous.comp_continuousOn hμ_cont).mul
          ((EuclideanSpace.proj x).continuous.comp_continuousOn
            ((hγ_cont y).comp_continuousOn ((continuous_discreteGrad y).comp_continuousOn
              hu_cont)))
    have hderiv : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r ↦ (μ r).ofLp x) (kfp_x s) (Icc 0 t) s :=
      fun s hs ↦ (show HasDerivWithinAt (fun r ↦ (μ r).ofLp x) (kfp_x s) (Icc 0 M.horizon) s from
        hμ_deriv s ⟨hs.1, hs.2.trans ht.2⟩ x).mono (Icc_subset_Icc_right ht.2)
    have hint : IntervalIntegrable kfp_x volume 0 t :=
      (hkfp_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ ((EuclideanSpace.proj x).continuous.comp_continuousOn
        (hμ_cont.mono (Icc_subset_Icc_right ht.2))) s hs)
      (fun s hs ↦ (hderiv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint
    have h0x : (μ 0).ofLp x = (η : EuclideanSpace ℝ (Fin d)).ofLp x := by rw [hμ_0]
    change ∫ s in (0 : ℝ)..t, kfp_x s = (μ t).ofLp x - (μ 0).ofLp x at hftc
    linarith [hftc, h0x]
  have hμ_eqOn : EqOn μ (stateLawFrom 0 M.horizon η α_eq) (Icc 0 M.horizon) :=
    eqOn_stateLawFrom_of_isStateLawFrom hT hA_nonneg hA_comp.bddAbove η hα_eq hμ_law
  have hbell_eq := (M.costFunctional_sub_inner_eq_integral (η := η) hT hA_comp hA_nonneg hf_cont
    hF_cont hγ hα_eq hu_cont hμ_cont hμ_simp hu_T hu_deriv).2
  have hψ_eq0 : EqOn (fun t ↦ ∑ x : Fin d, (stateLawFrom 0 M.horizon η α_eq t).ofLp x *
      (M.runningActionCost x (WithLp.toLp 2 (α_eq t x)) +
        ⟪WithLp.toLp 2 (α_eq t x), discreteGrad (u t) x⟫ - M.hamiltonian x (discreteGrad (u t) x)))
      (fun _ ↦ 0) (Icc 0 M.horizon) := by
    intro t _
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [M.toLp_equilibriumControl_row u t x,
      M.hamiltonian_eq_of_isOptimalRateSelector (discreteGrad_mem_gradSubspace (u t) x) (hγ x _),
      sub_self, mul_zero]
  rw [intervalIntegral.integral_congr (fun t ht ↦ hψ_eq0 (uIcc_of_le hT ▸ ht)),
    intervalIntegral.integral_zero, sub_eq_zero] at hbell_eq
  refine ⟨⟨hα_eq, fun α' hα' ↦ ?_, fun t ht ↦ hμ_eqOn ht⟩, hbell_eq⟩
  have hbell' := (M.costFunctional_sub_inner_eq_integral (η := η) hT hA_comp hA_nonneg hf_cont
    hF_cont hγ hα' hu_cont hμ_cont hμ_simp hu_T hu_deriv).2
  have hν' := isStateLawFrom_stateLawFrom hT hA_nonneg hA_comp.bddAbove η hα'
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..M.horizon, ∑ x : Fin d, (stateLawFrom 0 M.horizon η α' t).ofLp x *
      (M.runningActionCost x (WithLp.toLp 2 (α' t x)) +
        ⟪WithLp.toLp 2 (α' t x), discreteGrad (u t) x⟫ -
        M.hamiltonian x (discreteGrad (u t) x)) := by
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg ((hν'.2.2.1 t ht).1 x) ?_
    rw [M.hamiltonian_eq_of_isOptimalRateSelector (discreteGrad_mem_gradSubspace (u t) x) (hγ x _),
      sub_nonneg]
    exact (hγ x _).le (hα'.2 t ht x)
  linarith [hbell_eq, hbell', hnn]

/-- **MFG Equilibrium Necessity**: under compact nonnegative `M.rateSet`, continuous costs,
and optimal rate selector `M.rateSelector`, any measurable Nash equilibrium `(α, μ)` on
`[0, M.horizon]` is realized by a classical solution `(u, μ)` of `IsMFGSystemSolution M η u μ`
with `α t x y = M.equilibriumControl u t x y` a.e. on `{t ∈ [0, M.horizon] | 0 < (μ t)_x}`. -/
theorem FiniteStateMFG.isMFGSystemSolution_of_isMFGEquilibrium {d : ℕ} (M : FiniteStateMFG d)
    (hT : 0 ≤ M.horizon) (hA_comp : IsCompact M.rateSet) (hA_nonneg : M.rateSet ⊆ Ici 0)
    (hf_cont : ∀ x : Fin d, ContinuousOn (M.runningActionCost x) (AdmissibleRateVec M.rateSet x))
    (hF_cont : ∀ x : Fin d, ContinuousOn (M.runningMeanFieldCost x) (probSimplexSet d))
    (hγ : ∀ x : Fin d, ∀ p : EuclideanSpace ℝ (Fin d),
      IsOptimalRateSelector M.rateSet M.runningActionCost M.rateSelector x p)
    {η : ProbSimplex d} {α : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {μ : ℝ → EuclideanSpace ℝ (Fin d)} (heq : IsMFGEquilibrium M η α μ) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d), IsMFGSystemSolution M η u μ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), ∀ x y : Fin d,
        0 < (μ t).ofLp x → α t x y = M.equilibriumControl u t x y := by
  obtain ⟨hα, hopt, hμ_eq⟩ := heq
  have hν := isStateLawFrom_stateLawFrom hT hA_nonneg hA_comp.bddAbove η hα
  have hμ_cont : ContinuousOn μ (Icc 0 M.horizon) := hν.1.congr fun t ht ↦ hμ_eq t ht
  have hμ_simp : ∀ t ∈ Icc 0 M.horizon, μ t ∈ probSimplexSet d := fun t ht ↦ by
    rw [hμ_eq t ht]; exact hν.2.2.1 t ht
  have hμ_0 : μ 0 = (η : EuclideanSpace ℝ (Fin d)) := by
    rw [hμ_eq 0 ⟨le_rfl, hT⟩, hν.2.1]
  have hμ_int : ∀ t ∈ Icc 0 M.horizon, ∀ x : Fin d,
      (μ t).ofLp x = (η : EuclideanSpace ℝ (Fin d)).ofLp x +
        ∫ s in (0 : ℝ)..t, ∑ y : Fin d, (μ s).ofLp y * α s y x := by
    intro t ht x
    rw [hμ_eq t ht, hν.2.2.2 t ht x]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_m : s ∈ Icc 0 M.horizon := ⟨hs.1, hs.2.trans ht.2⟩
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hμ_eq s hs_m]
  obtain ⟨u, hu_cont, hu_T, hu_deriv⟩ := exists_hjbSolOfMeasure_of_lip
    (exists_lipschitzWith_hamiltonian_of_selector M hA_comp hf_cont hγ)
    hF_cont ⟨le_rfl, hT⟩ hμ_cont hμ_simp
  have hγ_cont : ∀ x : Fin d, Continuous (M.rateSelector x) :=
    fun x ↦ continuous_of_isOptimalRateSelector hA_comp (hf_cont x) (hγ x)
  let α_eq := M.equilibriumControl u
  have hαeq_cont : ContinuousOn α_eq (Icc 0 M.horizon) :=
    continuousOn_pi.2 fun x ↦ continuousOn_pi.2 fun y ↦
      (EuclideanSpace.proj y).continuous.comp_continuousOn
        ((hγ_cont x).comp_continuousOn ((continuous_discreteGrad x).comp_continuousOn hu_cont))
  have hαeq_mem : ∀ t ∈ Icc 0 M.horizon, α_eq t ∈ TransitionRateMatrix M.rateSet :=
    fun t _ x ↦ (hγ x _).1
  have hα_eq : IsAdmissibleControl M.rateSet 0 M.horizon α_eq :=
    isAdmissibleControl_of_continuousOn hαeq_cont hαeq_mem
  have hbell_eq := (M.costFunctional_sub_inner_eq_integral (η := η) hT hA_comp hA_nonneg hf_cont
    hF_cont hγ hα_eq hu_cont hμ_cont hμ_simp hu_T hu_deriv).2
  have hψeq_0 : EqOn (fun t ↦ ∑ x : Fin d, (stateLawFrom 0 M.horizon η α_eq t).ofLp x *
      (M.runningActionCost x (WithLp.toLp 2 (α_eq t x)) +
        ⟪WithLp.toLp 2 (α_eq t x), discreteGrad (u t) x⟫ - M.hamiltonian x (discreteGrad (u t) x)))
      (fun _ ↦ 0) (Icc 0 M.horizon) := by
    intro t _
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [M.toLp_equilibriumControl_row u t x,
      M.hamiltonian_eq_of_isOptimalRateSelector (discreteGrad_mem_gradSubspace (u t) x) (hγ x _),
      sub_self, mul_zero]
  rw [intervalIntegral.integral_congr (fun t ht ↦ hψeq_0 (uIcc_of_le hT ▸ ht)),
    intervalIntegral.integral_zero, sub_eq_zero] at hbell_eq
  obtain ⟨hψ_intOn, hbell⟩ := M.costFunctional_sub_inner_eq_integral (η := η) hT hA_comp hA_nonneg
    hf_cont hF_cont hγ hα hu_cont hμ_cont hμ_simp hu_T hu_deriv
  let ψ : ℝ → ℝ := fun t ↦ ∑ x : Fin d, (stateLawFrom 0 M.horizon η α t).ofLp x *
    (M.runningActionCost x (WithLp.toLp 2 (α t x)) +
      ⟪WithLp.toLp 2 (α t x), discreteGrad (u t) x⟫ - M.hamiltonian x (discreteGrad (u t) x))
  have hψ_nn : ∀ t ∈ Icc 0 M.horizon, 0 ≤ ψ t := fun t ht ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ((hν.2.2.1 t ht).1 x) (by
      rw [M.hamiltonian_eq_of_isOptimalRateSelector (discreteGrad_mem_gradSubspace (u t) x)
        (hγ x _), sub_nonneg]
      exact (hγ x _).le (hα.2 t ht x))
  have hint_le : ∫ t in (0 : ℝ)..M.horizon, ψ t ≤ 0 := by
    linarith [hopt α_eq hα_eq, hbell_eq, hbell]
  have hint_ge : 0 ≤ ∫ t in (0 : ℝ)..M.horizon, ψ t :=
    intervalIntegral.integral_nonneg hT hψ_nn
  have hint_0 : ∫ t in (0 : ℝ)..M.horizon, ψ t = 0 := le_antisymm hint_le hint_ge
  have hψ_ae_Icc : ∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), t ∈ Icc 0 M.horizon ∧ ψ t = 0 := by
    have hmem_ae : ∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), t ∈ Icc 0 M.horizon :=
      ae_restrict_mem measurableSet_Icc
    have hioc_ae : ∀ᵐ t ∂volume.restrict (Ioc 0 M.horizon), ψ t = 0 := by
      have hii : IntervalIntegrable ψ volume 0 M.horizon :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
          (hψ_intOn.mono_set Ioc_subset_Icc_self)
      have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 M.horizon ∪ Ioc M.horizon 0)] ψ := by
        rw [Ioc_eq_empty (not_lt.mpr hT), union_empty]
        exact (ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun t ht ↦ hψ_nn t (Ioc_subset_Icc_self ht))
      have h0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hii).mp hint_0
      rw [Ioc_eq_empty (not_lt.mpr hT), union_empty] at h0
      exact h0
    have hnot0 : ∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), t ≠ (0 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ (0 : ℝ)} = 0)] with t ht _
      exact ht
    have hioc_lift : ∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), t ∈ Ioc 0 M.horizon → ψ t = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Ioc] at hioc_ae
      filter_upwards [hioc_ae] with t ht _ htioc
      exact ht htioc
    filter_upwards [hmem_ae, hnot0, hioc_lift] with t ht_m ht0 htioc
    exact ⟨ht_m, htioc ⟨lt_of_le_of_ne ht_m.1 ht0.symm, ht_m.2⟩⟩
  have hpoint : ∀ᵐ t ∂volume.restrict (Icc 0 M.horizon),
      (∀ x y : Fin d, 0 < (μ t).ofLp x → α t x y = α_eq t x y) ∧
      (∀ x y : Fin d, (μ t).ofLp x * α t x y = (μ t).ofLp x * α_eq t x y) := by
    filter_upwards [hψ_ae_Icc] with t ⟨ht_m, hψ0⟩
    have hterm0 : ∀ x ∈ Finset.univ, (stateLawFrom 0 M.horizon η α t).ofLp x *
        (M.runningActionCost x (WithLp.toLp 2 (α t x)) +
          ⟪WithLp.toLp 2 (α t x), discreteGrad (u t) x⟫ -
          M.hamiltonian x (discreteGrad (u t) x)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg ((hν.2.2.1 t ht_m).1 x) (by
        rw [M.hamiltonian_eq_of_isOptimalRateSelector (discreteGrad_mem_gradSubspace (u t) x)
          (hγ x _), sub_nonneg]
        exact (hγ x _).le (hα.2 t ht_m x))).mp hψ0
    have hrow : ∀ x : Fin d, 0 < (μ t).ofLp x → α t x = α_eq t x := by
      intro x hx_pos
      have hμ_pos_ν : 0 < (stateLawFrom 0 M.horizon η α t).ofLp x := by
        rw [← hμ_eq t ht_m]; exact hx_pos
      have hterm_x := hterm0 x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hterm_x with hzero | hex0
      · linarith
      · have h_eq_min : M.runningActionCost x (WithLp.toLp 2 (α t x)) +
            ⟪WithLp.toLp 2 (α t x), discreteGrad (u t) x⟫ =
            M.runningActionCost x (M.rateSelector x (discreteGrad (u t) x)) +
            ⟪M.rateSelector x (discreteGrad (u t) x), discreteGrad (u t) x⟫ := by
          rw [← M.hamiltonian_eq_of_isOptimalRateSelector (discreteGrad_mem_gradSubspace (u t) x)
            (hγ x _)]
          linarith
        have ha_eq : WithLp.toLp 2 (α t x) = M.rateSelector x (discreteGrad (u t) x) := by
          by_contra hne
          have hlt := (hγ x (discreteGrad (u t) x)).2 _ (hα.2 t ht_m x) hne
          linarith
        ext y
        exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp y) ha_eq
    refine ⟨fun x y hx ↦ congrFun (hrow x hx) y, fun x y ↦ ?_⟩
    rcases eq_or_lt_of_le ((hμ_simp t ht_m).1 x) with hx0 | hx_pos
    · rw [← hx0, zero_mul, zero_mul]
    · rw [congrFun (hrow x hx_pos) y]
  have hμ_eq_int : ∀ t ∈ Icc 0 M.horizon, ∀ x : Fin d,
      (μ t).ofLp x = (η : EuclideanSpace ℝ (Fin d)).ofLp x +
        ∫ s in (0 : ℝ)..t, ∑ y : Fin d, (μ s).ofLp y * α_eq s y x := by
    intro t ht x
    rw [hμ_int t ht x]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hpt_sub : ∀ᵐ s ∂volume.restrict (Icc 0 M.horizon),
        ∑ y : Fin d, (μ s).ofLp y * α s y x = ∑ y : Fin d, (μ s).ofLp y * α_eq s y x := by
      filter_upwards [hpoint] with s hs
      exact Finset.sum_congr rfl fun y _ ↦ hs.2 y x
    rw [ae_restrict_iff' measurableSet_Icc] at hpt_sub
    filter_upwards [hpt_sub] with s hs hs_ioc
    rw [uIoc_of_le ht.1] at hs_ioc
    exact hs ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩
  have hμ_deriv_eq : ∀ t ∈ Icc 0 M.horizon, ∀ x : Fin d,
      HasDerivWithinAt (fun s ↦ (μ s).ofLp x) (∑ y : Fin d, (μ t).ofLp y * α_eq t y x)
        (Icc 0 M.horizon) t := by
    intro t ht x
    let g : ℝ → ℝ := fun s ↦ ∑ y : Fin d, (μ s).ofLp y * α_eq s y x
    have hg_cont : ContinuousOn g (Icc 0 M.horizon) :=
      continuousOn_finsetSum Finset.univ fun y _ ↦
        ((EuclideanSpace.proj y).continuous.comp_continuousOn hμ_cont).mul
          ((EuclideanSpace.proj x).continuous.comp_continuousOn
            ((hγ_cont y).comp_continuousOn ((continuous_discreteGrad y).comp_continuousOn
              hu_cont)))
    let gExt : ℝ → ℝ := IccExtend hT (fun s : Icc 0 M.horizon ↦ g s.1)
    have hgExt_cont : Continuous gExt :=
      (continuousOn_iff_continuous_domRestrict.mp hg_cont).Icc_extend'
    have hgExt_eq : EqOn gExt g (Icc 0 M.horizon) := fun s hs ↦ IccExtend_of_mem hT _ hs
    have hd : HasDerivAt (fun s ↦ (η : EuclideanSpace ℝ (Fin d)).ofLp x + ∫ r in (0 : ℝ)..s, gExt r)
        (gExt t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
        (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt).const_add _
    rw [hgExt_eq ht] at hd
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_) ?_
    · dsimp only
      rw [hμ_eq_int s hs x]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs.1] at hr
      exact (hgExt_eq ⟨hr.1, hr.2.trans hs.2⟩).symm
    · dsimp only
      rw [hμ_eq_int t ht x]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht.1] at hr
      exact (hgExt_eq ⟨hr.1, hr.2.trans ht.2⟩).symm
  refine ⟨u, ⟨hT, hu_cont, hμ_cont, hμ_simp, hμ_0, hu_T, hu_deriv, hμ_deriv_eq⟩, ?_⟩
  filter_upwards [hpoint] with t ht
  exact ht.1

end Papers.arxiv_2602_13169
