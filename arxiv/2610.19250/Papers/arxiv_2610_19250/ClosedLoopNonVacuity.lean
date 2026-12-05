module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19250.ClosedLoopConvergence

/-!
# Intended-Domain Non-Vacuity Verification for CoRE-MPC

Constructs a coupled 2-state full-order model reduced to a 1-state reduced-order model along a
non-invariant linear lifting with nonzero transverse residual, nonzero disturbance norm
$\|d(t)\| = \bar{d} > 0$, strictly positive Metzler–Hurwitz coupling rates, and a Hurwitz product
terminal set, verifying joint satisfiability of all hypotheses and closed-loop conclusions of
`core_mpc_closed_loop_guarantees` and `core_mpc_nominal_state_tendsto_zero` from Section IV of
Luis Pabon, Johannes Köhler, Revant Kasichainula, and Marco Pavone,
*Full-Order Safety for Nonlinear Reduced-Order MPC* (`arXiv:2610.19250v1`).

## Main declarations

* `Papers.arxiv_2610_19250.exists_intended_domain_core_mpc_witness`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section IV
  `\label{sec:core_mpc}`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250
open Matrix Set MeasureTheory
open scoped InnerProductSpace

/-! ### 6. Concrete Intended-Domain Non-Vacuity Verification -/
section NonVacuity
private abbrev FOMSpace := EuclideanSpace ℝ (Fin 2)
private abbrev ROMSpace := EuclideanSpace ℝ (Fin 1)
private noncomputable def witnessProj : FOMSpace →L[ℝ] ROMSpace :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
private noncomputable def witnessLift : ROMSpace →L[ℝ] FOMSpace :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
private lemma witnessLift_coord (z : ROMSpace) :
    witnessLift z 0 = z 0 ∧ witnessLift z 1 = 0 := by
  simp [witnessLift, EuclideanSpace.proj, EuclideanSpace.single]
private noncomputable def witnessFOM (x : FOMSpace) (u : ℝ) : FOMSpace :=
  (-2 * x 0 + (1 / 2) * x 1 + u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
  ((1 / 2) * x 0 - 2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private noncomputable def witnessROM (z : ROMSpace) (u : ℝ) : ROMSpace :=
  (-2 : ℝ) • z + u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
private def witnessConstraint (_ : Unit) (x : FOMSpace) : ℝ := x 0 + x 1 - 1
private lemma witness_leftInverse : IsLeftInverseLifting witnessProj witnessLift := by
  intro z; ext i; fin_cases i; simp [witnessProj, witnessLift]
private lemma norm_witnessProj_le_one : ‖witnessProj‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, PiLp.norm_eq_of_L2]
  simpa [witnessProj, Real.sqrt_sq_eq_abs] using PiLp.norm_apply_le x 0
private lemma norm_obliqueProj_witness_le_one (ζ : ROMSpace) :
    ‖obliqueProj witnessProj witnessLift ζ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, obliqueProj_of_linear, PiLp.norm_eq_of_L2]
  simpa [Fin.sum_univ_two, witnessProj, witnessLift, Real.sqrt_sq_eq_abs] using
    PiLp.norm_apply_le x 1
private lemma norm_euclideanSingle {n : Type*} [Fintype n] [DecidableEq n] (i : n) (c : ℝ) :
    ‖EuclideanSpace.single i c‖ = |c| := by
  rw [PiLp.norm_eq_of_L2]
  simp [EuclideanSpace.single, Real.sqrt_sq_eq_abs]
private lemma inner_euclideanSingle_right {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) (i : n) (c : ℝ) :
    ⟪x, EuclideanSpace.single i c⟫_ℝ = x i * c := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single, mul_comm]
  · intro j _ hji
    simp [EuclideanSpace.single, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
private lemma witness_tangentialDrift (z : ROMSpace) (u : ℝ) (ePar : ROMSpace) (ePerp : FOMSpace) :
    tangentialDrift witnessProj witnessLift witnessFOM witnessROM z u ePar ePerp =
      (-2 * ePar 0 - 2 * ePerp 0 + (1 / 2) * ePerp 1) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i
  simp [witnessProj, witnessLift, witnessFOM, witnessROM, EuclideanSpace.proj,
    EuclideanSpace.single]
  ring
private lemma witness_transverseDrift (z : ROMSpace) (u : ℝ) (ePar : ROMSpace) (ePerp : FOMSpace) :
    transverseDrift witnessProj witnessLift witnessFOM z u ePar ePerp =
      ((1 / 2) * (z 0 + ePar 0 + ePerp 0) - 2 * ePerp 1) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i
  · simp [obliqueProj_of_linear, witnessProj, witnessLift, witnessFOM, EuclideanSpace.proj,
      EuclideanSpace.single]
  · simp [obliqueProj_of_linear, witnessProj, witnessLift, witnessFOM, EuclideanSpace.proj,
      EuclideanSpace.single]

private noncomputable def witnessRhoSol (r0 r1 τ : ℝ) (i : Fin 2) : ℝ :=
  (if i = 0 then 2 / 25 else 3 / 25) +
  ((r0 + r1 - 1 / 5) / 2) * Real.exp (-(3 / 2) * τ) +
  (if i = 0 then (r0 - r1 + 1 / 25) / 2 else (r1 - r0 - 1 / 25) / 2) *
    Real.exp (-(5 / 2) * τ)

private lemma witnessRhoSol_zero (r0 r1 : ℝ) : witnessRhoSol r0 r1 0 = ![r0, r1] := by
  ext i; fin_cases i <;> simp [witnessRhoSol] <;> ring

private lemma witnessRhoSol_traj (r0 r1 δ : ℝ) :
    IsComparisonTrajectory
      (rateMatrix (fun _ _ ↦ -2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ -2))
      (forcingVec (fun _ _ ↦ 1 / 10) (fun _ _ ↦ 1 / 5))
      (fun _ : ℝ ↦ (0 : ROMSpace)) (fun _ : ℝ ↦ (0 : ℝ)) 0 δ (witnessRhoSol r0 r1) := by
  refine ⟨fun i ↦ ?_, fun τ _ i ↦ ?_⟩
  · dsimp [witnessRhoSol]; fun_prop
  · have hexp1 : HasDerivAt (fun s ↦ Real.exp (-(3 / 2) * s))
        (Real.exp (-(3 / 2) * τ) * -(3 / 2)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-(3 / 2))).exp
    have hexp2 : HasDerivAt (fun s ↦ Real.exp (-(5 / 2) * s))
        (Real.exp (-(5 / 2) * τ) * -(5 / 2)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-(5 / 2))).exp
    fin_cases i
    · have hd0 : HasDerivAt (fun s ↦ (2 / 25 : ℝ) +
          ((r0 + r1 - 1 / 5) / 2) * Real.exp (-(3 / 2) * s) +
          ((r0 - r1 + 1 / 25) / 2) * Real.exp (-(5 / 2) * s))
          (0 + ((r0 + r1 - 1 / 5) / 2) * (Real.exp (-(3 / 2) * τ) * -(3 / 2)) +
            ((r0 - r1 + 1 / 25) / 2) * (Real.exp (-(5 / 2) * τ) * -(5 / 2))) τ :=
        ((hasDerivAt_const τ (2 / 25 : ℝ)).fun_add
          (hexp1.const_mul ((r0 + r1 - 1 / 5) / 2))).fun_add
          (hexp2.const_mul ((r0 - r1 + 1 / 25) / 2))
      change HasDerivWithinAt (fun s ↦ witnessRhoSol r0 r1 s 0)
        (comparisonRHS _ _ _ _ _ 0) (Ici τ) τ
      refine (hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
        ).hasDerivWithinAt.congr_deriv ?_
      · simp [witnessRhoSol]
      · simp [witnessRhoSol]; ring
    · have hd1 : HasDerivAt (fun s ↦ (3 / 25 : ℝ) +
          ((r0 + r1 - 1 / 5) / 2) * Real.exp (-(3 / 2) * s) +
          ((r1 - r0 - 1 / 25) / 2) * Real.exp (-(5 / 2) * s))
          (0 + ((r0 + r1 - 1 / 5) / 2) * (Real.exp (-(3 / 2) * τ) * -(3 / 2)) +
            ((r1 - r0 - 1 / 25) / 2) * (Real.exp (-(5 / 2) * τ) * -(5 / 2))) τ :=
        ((hasDerivAt_const τ (3 / 25 : ℝ)).fun_add
          (hexp1.const_mul ((r0 + r1 - 1 / 5) / 2))).fun_add
          (hexp2.const_mul ((r1 - r0 - 1 / 25) / 2))
      change HasDerivWithinAt (fun s ↦ witnessRhoSol r0 r1 s 1)
        (comparisonRHS _ _ _ _ _ 1) (Ici τ) τ
      refine (hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
        ).hasDerivWithinAt.congr_deriv ?_
      · simp [witnessRhoSol]
      · simp [witnessRhoSol]; ring

private lemma witnessRhoSol_box_invariant {r0 r1 T τ : ℝ} (hτ : τ ∈ Icc 0 T) (hr0_nn : 0 ≤ r0)
    (hr0_le : r0 ≤ 1 / 4) (hr1_nn : 0 ≤ r1) (hr1_le : r1 ≤ 1 / 4) :
    (∀ i, 0 ≤ witnessRhoSol r0 r1 τ i ∧ witnessRhoSol r0 r1 τ i ≤ 1 / 4) ∧
    (∀ i, 0 ≤ witnessRhoSol r0 r1 τ i ∧ witnessRhoSol r0 r1 τ i < 1 / 2) := by
  let M : ROMSpace → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    rateMatrix (fun _ _ ↦ -2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ -2)
  let b : ROMSpace → ℝ → (Fin 2 → ℝ) := forcingVec (fun _ _ ↦ 1 / 10) (fun _ _ ↦ 1 / 5)
  have hbox := terminalRadiusBox_invariant_of_hurwitz (M := M) (b := b) (K := 2)
    (ρf := fun _ ↦ (1 / 4 : ℝ)) (ρBar := ![1 / 2, 1 / 2]) (MBar := M 0 0) (bBar := b 0 0)
    (by norm_num) (witnessRhoSol_traj r0 r1 T)
    (fun _ _ ↦ isMetzler_rateMatrix (by norm_num) (by norm_num))
    (fun _ _ i j ↦ by
      fin_cases i <;> fin_cases j <;>
        norm_num [M, rateMatrix_zero_zero, rateMatrix_zero_one, rateMatrix_one_zero,
          rateMatrix_one_one])
    (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ i ↦ by fin_cases i <;> simp [b])
    (fun _ _ _ ↦ le_rfl)
    (fun i ↦ by
      change comparisonRHS M b (0 : ROMSpace) (0 : ℝ) (fun _ ↦ (1 / 4 : ℝ)) i ≤ 0
      fin_cases i <;> (simp [M, b]; norm_num))
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by rw [witnessRhoSol_zero]; fin_cases i <;> assumption)
    (fun i ↦ by rw [witnessRhoSol_zero]; fin_cases i <;> assumption)
    τ hτ
  exact ⟨fun i ↦ ⟨(hbox.1.1 i), (hbox.1.2 i)⟩, fun i ↦ by fin_cases i <;> exact hbox.2 _⟩

/-- **Concrete intended-domain non-vacuity verification for CoRE-MPC**: on the coupled 2-state FOM
$\dot{x} = (-2x_0 + \tfrac{1}{2}x_1 + u,\, \tfrac{1}{2}x_0 - 2x_1) + d$ reduced to the 1-state ROM
$\dot{z} = -2z_0 + u$ on compact $\mathcal{Z} = [-1/5, 1/5]$ and $\mathcal{U} = [-1, 1]$ under
$P x = (x_0)$, $\Phi(z) = (z_0, 0)$ (non-invariant manifold with nonzero transverse residual
$\tfrac{1}{2} z_0$), nonzero constant disturbance $d(t) = (3/50, 4/50)$ with $\|d(t)\| =
\bar{d} = 1/10 > 0$, evolving closed-loop state $x(t)$ from $x(0) = (1/10, 1/20) \ne 0$,
coupled Metzler–Hurwitz rates $\gamma_{\parallel\perp} = \gamma_{\perp\parallel} = 1/2 > 0$,
$\bar{\rho} = (1/2, 1/2)$, Hurwitz product terminal set
$\mathcal{X}_f = \{\|z\| \le 1/10\} \times [0, 1/4]^2$ with $\kappa_f = 0$, quadratic stage cost
$\ell(z, u) = \|z\|^2 + u^2$, and terminal Lyapunov function $V_f(z) = \tfrac{1}{4}\|z\|^2$, all
hypotheses and closed-loop conclusions of `core_mpc_closed_loop_guarantees` and
`core_mpc_nominal_state_tendsto_zero` hold jointly. -/
theorem exists_intended_domain_core_mpc_witness :
    ∃ (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (Φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (R : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (ZSet : Set (EuclideanSpace ℝ (Fin 1))) (USet : Set ℝ) (dBar T δ : ℝ) (ρBar : Fin 2 → ℝ)
      (μPar γParPerp γPerpPar μPerp bPar bPerp : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (h : Unit → EuclideanSpace ℝ (Fin 2) → ℝ) (cPar cPerp : Unit → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Xf : Set (EuclideanSpace ℝ (Fin 1) × (Fin 2 → ℝ)))
      (κf : EuclideanSpace ℝ (Fin 1) × (Fin 2 → ℝ) → ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (Vf : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x d : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℕ → ℝ)
      (zPlan : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)) (ρPlan : ℕ → ℝ → (Fin 2 → ℝ))
      (uPlan : ℕ → ℝ → ℝ),
      0 < dBar ∧ 0 < δ ∧ δ ≤ T ∧ (∀ z' u', 0 < γParPerp z' u' ∧ 0 < γPerpPar z' u') ∧
      x 0 ≠ 0 ∧ (∀ t ≥ 0, ‖d t‖ = dBar ∧ tangentialError P (x t) 0 ≠ 0 ∧
        transverseError P Φ (x t) ≠ 0) ∧
      IsCompact ZSet ∧ IsCompact USet ∧ IsLeftInverseLifting P Φ ∧
      SatisfiesErrorBoundsOn P Φ F R ZSet USet dBar ρBar
        μPar γParPerp γPerpPar μPerp bPar bPerp ∧
      SatisfiesTighteningConstants P Φ ZSet ρBar h cPar cPerp ∧
      SatisfiesTerminalIngredients Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
        (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf κf ∧
      (∀ k : ℕ, IsOptimalCoREPlan Φ R (rateMatrix μPar γParPerp γPerpPar μPerp)
        (forcingVec bPar bPerp) ZSet USet ρBar h cPar cPerp Xf ℓ Vf T
        (P (x (k * δ))) (σ k) (zPlan k) (ρPlan k) (uPlan k)) ∧
      (∀ t₁ ≥ 0, IsFOMTrajectory F (closedLoopInput δ uPlan) d dBar 0 t₁ x) ∧
      (∀ t ≥ 0, SatisfiesFOMConstraints USet h (x t) (closedLoopInput δ uPlan t)) ∧
      Filter.Tendsto (fun k ↦ zPlan k 0) Filter.atTop (nhds 0) := by
  let ZSet : Set ROMSpace := {z | |z 0| ≤ 1 / 5}
  let USet : Set ℝ := {u | |u| ≤ 1}
  let ρBar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Zf : Set ROMSpace := {z | ‖z‖ ≤ 1 / 10}
  let Xf : Set (ROMSpace × (Fin 2 → ℝ)) := Zf ×ˢ {ρ : Fin 2 → ℝ | 0 ≤ ρ ∧ ρ ≤ fun _ ↦ 1 / 4}
  let ℓ : ROMSpace → ℝ → ℝ := fun z u ↦ ‖z‖ ^ 2 + u ^ 2
  let Vf : ROMSpace → ℝ := fun z ↦ (1 / 4) * ‖z‖ ^ 2
  let e₀ : FOMSpace := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : FOMSpace := EuclideanSpace.single (1 : Fin 2) 1
  let d : ℝ → FOMSpace := fun _ ↦ (3 / 50 : ℝ) • e₀ + (4 / 50 : ℝ) • e₁
  let x0 : ℝ → ℝ := fun t ↦
    16 / 375 + (17 / 600) * Real.exp (-(3 / 2) * t) + (29 / 1000) * Real.exp (-(5 / 2) * t)
  let x1 : ℝ → ℝ := fun t ↦
    19 / 375 + (17 / 600) * Real.exp (-(3 / 2) * t) - (29 / 1000) * Real.exp (-(5 / 2) * t)
  let x : ℝ → FOMSpace := fun t ↦ x0 t • e₀ + x1 t • e₁
  let σ : ℕ → ℝ := Nat.rec (1 / 20) (fun _ s ↦ witnessRhoSol (1 / 10) s (1 / 2) 1)
  let zPlan : ℕ → ℝ → ROMSpace := fun _ _ ↦ 0
  let ρPlan : ℕ → ℝ → (Fin 2 → ℝ) := fun k τ ↦ witnessRhoSol (1 / 10) (σ k) τ
  let uPlan : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  have hx_coord (t : ℝ) : x t 0 = x0 t ∧ x t 1 = x1 t := by
    simp [x, e₀, e₁, EuclideanSpace.single]
  have hx0_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < x0 t ∧ x0 t ≤ 1 / 10 := by
    have h1p : 0 < Real.exp (-(3 / 2) * t) := Real.exp_pos _
    have h2p : 0 < Real.exp (-(5 / 2) * t) := Real.exp_pos _
    have h1l : Real.exp (-(3 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2l : Real.exp (-(5 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [x0]; constructor <;> linarith
  have hx1_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < x1 t ∧ x1 t ≤ 1 / 10 := by
    have h1p : 0 < Real.exp (-(3 / 2) * t) := Real.exp_pos _
    have h2p : 0 < Real.exp (-(5 / 2) * t) := Real.exp_pos _
    have h1l : Real.exp (-(3 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2l : Real.exp (-(5 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [x1]; constructor <;> linarith
  have hd_norm (t : ℝ) : ‖d t‖ = 1 / 10 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have h0 : d t 0 = 3 / 50 := by simp [d, e₀, e₁, EuclideanSpace.single]
    have h1 : d t 1 = 4 / 50 := by simp [d, e₀, e₁, EuclideanSpace.single]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [show ((3 / 50 : ℝ) ^ 2 + (4 / 50) ^ 2) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hP_x (t : ℝ) : witnessProj (x t) = x0 t • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext i; fin_cases i; simp [witnessProj, (hx_coord t).1]
  have hePerp_x (t : ℝ) : transverseError witnessProj witnessLift (x t) = x1 t • e₁ := by
    ext i; fin_cases i
    · simp [witnessProj, witnessLift, e₁, (hx_coord t).1]
    · simp [witnessProj, witnessLift, e₁, (hx_coord t).2]
  have hZ_eq : ZSet = Metric.closedBall (0 : ROMSpace) (1 / 5) := by
    ext z; simp [ZSet, Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2,
      Real.sqrt_sq_eq_abs]
  have hU_eq : USet = Metric.closedBall (0 : ℝ) 1 := by
    ext u; simp [USet, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hZ_comp : IsCompact ZSet := hZ_eq ▸ isCompact_closedBall (0 : ROMSpace) (1 / 5)
  have hU_comp : IsCompact USet := hU_eq ▸ isCompact_closedBall (0 : ℝ) 1
  have hBounds : SatisfiesErrorBoundsOn witnessProj witnessLift witnessFOM witnessROM
      ZSet USet (1 / 10) ρBar (fun _ _ ↦ -2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
      (fun _ _ ↦ -2) (fun _ _ ↦ 1 / 10) (fun _ _ ↦ 1 / 5) := by
    intro z hz u _; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rintro ⟨ePar, ePerp⟩ ⟨hPe, _, _⟩
      have he0 : ePerp 0 = 0 := by simpa [witnessProj] using congrFun (congrArg WithLp.ofLp hPe) 0
      have hPar_norm : ‖ePar‖ = |ePar 0| := by
        rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
      have hPerp_norm : ‖ePerp‖ = |ePerp 1| := by
        rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two, he0, Real.sqrt_sq_eq_abs]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [witness_tangentialDrift, witness_tangentialDrift, ← sub_smul]
        have hcoeff : (-2 * ePar 0 - 2 * (0 : FOMSpace) 0 + (1 / 2) * (0 : FOMSpace) 1) -
            (-2 * (0 : ROMSpace) 0 - 2 * (0 : FOMSpace) 0 + (1 / 2) * (0 : FOMSpace) 1) =
            -2 * ePar 0 := by simp
        rw [hcoeff, inner_smul_right, inner_euclideanSingle_right, hPar_norm, sq]
        nlinarith [sq_abs (ePar 0)]
      · rw [witness_transverseDrift, witness_transverseDrift, ← sub_smul]
        have hcoeff : ((1 / 2) * (z 0 + ePar 0 + (0 : FOMSpace) 0) - 2 * (0 : FOMSpace) 1) -
            ((1 / 2) * (z 0 + (0 : ROMSpace) 0 + (0 : FOMSpace) 0) - 2 * (0 : FOMSpace) 1) =
            (1 / 2) * ePar 0 := by simp; ring
        rw [hcoeff, norm_smul, norm_euclideanSingle, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hPar_norm]
        ring_nf; rfl
      · rw [witness_tangentialDrift, witness_tangentialDrift, ← sub_smul]
        have hcoeff : (-2 * ePar 0 - 2 * ePerp 0 + (1 / 2) * ePerp 1) -
            (-2 * ePar 0 - 2 * (0 : FOMSpace) 0 + (1 / 2) * (0 : FOMSpace) 1) =
            (1 / 2) * ePerp 1 := by simp [he0]
        rw [hcoeff, norm_smul, norm_euclideanSingle, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hPerp_norm]
        ring_nf; rfl
      · rw [witness_transverseDrift, witness_transverseDrift, ← sub_smul]
        have hcoeff : ((1 / 2) * (z 0 + ePar 0 + ePerp 0) - 2 * ePerp 1) -
            ((1 / 2) * (z 0 + ePar 0 + (0 : FOMSpace) 0) - 2 * (0 : FOMSpace) 1) =
            -2 * ePerp 1 := by simp [he0]
        rw [hcoeff, inner_smul_right, inner_euclideanSingle_right, hPerp_norm, sq]
        nlinarith [sq_abs (ePerp 1)]
    · intro ePar _
      rw [witness_tangentialDrift, witness_transverseDrift]
      have h0 : (-2 * (0 : ROMSpace) 0 - 2 * (0 : FOMSpace) 0 + (1 / 2) * (0 : FOMSpace) 1) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := by simp
      have h1 : ‖((1 / 2) * (z 0 + (0 : ROMSpace) 0 + (0 : FOMSpace) 0) - 2 * (0 : FOMSpace) 1) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ≤ 1 / 10 := by
        rw [norm_smul, norm_euclideanSingle, Real.norm_eq_abs]
        simp only [PiLp.zero_apply, add_zero, mul_zero, sub_zero, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have : |z 0| ≤ 1 / 5 := hz
        linarith
      rw [h0, norm_zero]
      exact ⟨by nlinarith [norm_witnessProj_le_one],
        by nlinarith [norm_obliqueProj_witness_le_one (z + ePar)]⟩
  have hTight : SatisfiesTighteningConstants witnessProj witnessLift ZSet ρBar
      witnessConstraint (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
    intro _ z _; refine ⟨⟨zero_le_one, zero_le_one⟩, fun e he ↦ ⟨?_, ?_⟩⟩
    · simpa [witnessConstraint, witnessLift] using (le_abs_self _).trans (PiLp.norm_apply_le e.1 0)
    · have he0 : e.2 0 = 0 := by simpa [witnessProj] using congrFun (congrArg WithLp.ofLp he.1) 0
      simpa [witnessConstraint, witnessLift, he0] using
        (le_abs_self _).trans (PiLp.norm_apply_le e.2 1)
  have hTerm : SatisfiesTerminalIngredients witnessLift witnessROM
      (rateMatrix (fun _ _ ↦ -2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ -2))
      (forcingVec (fun _ _ ↦ 1 / 10) (fun _ _ ↦ 1 / 5))
      ZSet USet ρBar witnessConstraint (fun _ _ ↦ 1) (fun _ _ ↦ 1) Xf (fun _ ↦ 0) := by
    let M := rateMatrix (fun (_ : ROMSpace) (_ : ℝ) ↦ (-2 : ℝ))
      (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ -2)
    let b := forcingVec (fun (_ : ROMSpace) (_ : ℝ) ↦ (1 / 10 : ℝ)) (fun _ _ ↦ 1 / 5)
    refine satisfiesTerminalIngredients_prod_of_hurwitz (Zf := Zf) (K := 2)
      (MBar := M 0 0) (bBar := b 0 0) (ρf := fun _ ↦ (1 / 4 : ℝ)) (by norm_num)
      (isClosed_le continuous_norm continuous_const)
      (fun z hz ↦ (PiLp.norm_apply_le z 0).trans (hz.trans (by norm_num)))
      (fun i ↦ by fin_cases i <;> norm_num [ρBar])
      continuousOn_const
      (fun _ _ _ ↦ by change |(0 : ℝ)| ≤ 1; norm_num)
      (fun ⟨z, ρ⟩ ⟨hz, hρ0, hρf⟩ _ ↦ by
        simp only [tightenedConstraint_apply, witnessConstraint,
          (witnessLift_coord z).1, (witnessLift_coord z).2]
        have hz0 : z 0 ≤ 1 / 10 := (le_abs_self _).trans ((PiLp.norm_apply_le z 0).trans hz)
        have h0 : ρ 0 ≤ 1 / 4 := hρf 0
        have h1 : ρ 1 ≤ 1 / 4 := hρf 1
        linarith)
      (fun _ _ _ _ ↦ isMetzler_rateMatrix (by norm_num) (by norm_num))
      (fun _ _ _ _ i j ↦ by
        fin_cases i <;> fin_cases j <;>
          norm_num [M, rateMatrix_zero_zero, rateMatrix_zero_one, rateMatrix_one_zero,
            rateMatrix_one_one])
      (fun _ _ _ _ _ _ ↦ le_rfl)
      (fun _ _ _ _ i ↦ by fin_cases i <;> simp)
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun i ↦ by
        change comparisonRHS M b (0 : ROMSpace) (0 : ℝ) (fun _ ↦ (1 / 4 : ℝ)) i ≤ 0
        fin_cases i <;> (simp [M, b]; norm_num))
      ?_
    rintro ⟨z₀, ρ₀⟩ ⟨hz₀, hρ₀_nn, hρ₀_le⟩
    let zTerm : ℝ → ROMSpace := fun τ ↦ Real.exp (-2 * τ) • z₀
    let ρTerm : ℝ → (Fin 2 → ℝ) := witnessRhoSol (ρ₀ 0) (ρ₀ 1)
    have hzTerm0 : zTerm 0 = z₀ := by simp [zTerm]
    have hρTerm0 : ρTerm 0 = ρ₀ := by
      rw [show ρTerm 0 = witnessRhoSol (ρ₀ 0) (ρ₀ 1) 0 from rfl, witnessRhoSol_zero]
      ext i; fin_cases i <;> rfl
    refine ⟨zTerm, ρTerm, Prod.ext hzTerm0 hρTerm0, fun t₁ ht₁ ↦ ⟨⟨?_, fun τ _ ↦ ?_⟩, ?_⟩,
      fun τ hτ ↦ ?_⟩
    · dsimp [zTerm]; fun_prop
    · have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (Real.exp (-2 * τ) * -2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-2)).exp
      refine (hexp.smul_const z₀).hasDerivWithinAt.congr_deriv ?_
      simp [witnessROM, zTerm, smul_smul]; ring_nf
    · exact witnessRhoSol_traj (ρ₀ 0) (ρ₀ 1) t₁
    · change ‖Real.exp (-2 * τ) • z₀‖ ≤ 1 / 10
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-2 * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hz₀' : ‖z₀‖ ≤ 1 / 10 := hz₀
      nlinarith [norm_nonneg z₀]
  have hσ_bounds : ∀ k : ℕ, 0 ≤ σ k ∧ σ k ≤ 1 / 4 := by
    intro k; induction k with
    | zero => dsimp only [σ]; norm_num
    | succ k ih =>
      exact (witnessRhoSol_box_invariant (T := 1) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) ih.1 ih.2).1 1
  have hx_traj : ∀ t₁ ≥ 0,
      IsFOMTrajectory witnessFOM (closedLoopInput (1 / 2) uPlan) d (1 / 10) 0 t₁ x := by
    intro t₁ _
    refine ⟨?_, fun t _ ↦ ?_, fun t _ ↦ (hd_norm t).le⟩
    · dsimp only [x, x0, x1]; fun_prop
    · have he1 : HasDerivAt (fun s ↦ Real.exp (-(3 / 2) * s))
          (Real.exp (-(3 / 2) * t) * -(3 / 2)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(3 / 2))).exp
      have he2 : HasDerivAt (fun s ↦ Real.exp (-(5 / 2) * s))
          (Real.exp (-(5 / 2) * t) * -(5 / 2)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(5 / 2))).exp
      have hx0_d : HasDerivAt x0
          ((17 / 600) * (Real.exp (-(3 / 2) * t) * -(3 / 2)) +
            (29 / 1000) * (Real.exp (-(5 / 2) * t) * -(5 / 2))) t := by
        simpa only [zero_add] using ((hasDerivAt_const t (16 / 375 : ℝ)).fun_add
          (he1.const_mul (17 / 600))).fun_add (he2.const_mul (29 / 1000))
      have hx1_d : HasDerivAt x1
          ((17 / 600) * (Real.exp (-(3 / 2) * t) * -(3 / 2)) -
            (29 / 1000) * (Real.exp (-(5 / 2) * t) * -(5 / 2))) t := by
        simpa only [zero_add] using ((hasDerivAt_const t (19 / 375 : ℝ)).fun_add
          (he1.const_mul (17 / 600))).fun_sub (he2.const_mul (29 / 1000))
      refine ((hx0_d.smul_const e₀).add (hx1_d.smul_const e₁)).hasDerivWithinAt.congr_deriv ?_
      change _ = fomRHS witnessFOM (x t) (closedLoopInput (1 / 2) uPlan t) (d t)
      rw [fomRHS_def, show closedLoopInput (1 / 2) uPlan t = 0 by simp [closedLoopInput_def, uPlan]]
      ext i; fin_cases i
      · simp [witnessFOM, d, e₀, e₁, (hx_coord t).1, (hx_coord t).2, x0, x1]; ring
      · simp [witnessFOM, d, e₀, e₁, (hx_coord t).1, (hx_coord t).2, x0, x1]; ring
  have hOpt : ∀ k : ℕ, IsOptimalCoREPlan witnessLift witnessROM
      (rateMatrix (fun _ _ ↦ -2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ -2))
      (forcingVec (fun _ _ ↦ 1 / 10) (fun _ _ ↦ 1 / 5))
      ZSet USet ρBar witnessConstraint (fun _ _ ↦ 1) (fun _ _ ↦ 1) Xf ℓ Vf 1
      (witnessProj (x (k * (1 / 2)))) (σ k) (zPlan k) (ρPlan k) (uPlan k) := by
    intro k
    have hk_nn : 0 ≤ (k : ℝ) * (1 / 2) := by positivity
    have hx0_le := (hx0_bounds hk_nn).2
    have hx0_nn := (hx0_bounds hk_nn).1.le
    have hBox : ∀ τ ∈ Icc (0 : ℝ) 1,
        (∀ i, 0 ≤ ρPlan k τ i ∧ ρPlan k τ i ≤ 1 / 4) ∧
        (∀ i, 0 ≤ ρPlan k τ i ∧ ρPlan k τ i < ρBar i) := fun τ hτ ↦ by
      have hb := witnessRhoSol_box_invariant (r0 := 1 / 10) (T := 1) hτ
        (by norm_num) (by norm_num) (hσ_bounds k).1 (hσ_bounds k).2
      refine ⟨hb.1, fun i ↦ ?_⟩
      fin_cases i <;> exact hb.2 _
    refine ⟨⟨⟨continuousOn_const, fun τ _ ↦ by
          rw [show witnessROM 0 0 = 0 by simp [witnessROM]]
          exact hasDerivWithinAt_const τ (Ici τ) 0⟩,
        witnessRhoSol_traj (1 / 10) (σ k) 1,
        ⟨by
            rw [hP_x, sub_zero, norm_smul, norm_euclideanSingle, Real.norm_eq_abs,
              abs_of_nonneg hx0_nn, abs_one, mul_one, show ρPlan k 0 0 = 1 / 10 by
                rw [show ρPlan k 0 = witnessRhoSol (1 / 10) (σ k) 0 from rfl,
                  witnessRhoSol_zero]; simp]
            exact hx0_le,
          by rw [show ρPlan k 0 1 = σ k by
              rw [show ρPlan k 0 = witnessRhoSol (1 / 10) (σ k) 0 from rfl,
                witnessRhoSol_zero]; simp]⟩,
        fun τ hτ _ ↦ by
          simp only [tightenedConstraint_apply, witnessConstraint]
          rw [(witnessLift_coord _).1, (witnessLift_coord _).2]
          simp only [zPlan, PiLp.zero_apply]
          linarith [(hBox τ hτ).1 0, (hBox τ hτ).1 1],
        fun τ hτ ↦ ⟨by change |(0 : ROMSpace) 0| ≤ 1 / 5; simp,
          by change |(0 : ℝ)| ≤ 1; norm_num, (hBox τ hτ).2⟩,
        ⟨by change ‖(0 : ROMSpace)‖ ≤ 1 / 10; simp,
          fun i ↦ (hBox 1 ⟨zero_le_one, le_rfl⟩).1 i |>.1,
          fun i ↦ (hBox 1 ⟨zero_le_one, le_rfl⟩).1 i |>.2⟩⟩,
      by simp [ℓ, zPlan, uPlan], fun z' ρ' u' hF _ ↦ ?_⟩
    have h0 : coreMPCCost ℓ Vf 1 (zPlan k) (uPlan k) = 0 := by
      simp [coreMPCCost_def, ℓ, Vf, zPlan, uPlan]
    rw [h0]
    exact coreMPCCost_nonneg zero_le_one (fun _ _ _ _ ↦ by positivity)
      (fun _ _ ↦ by dsimp only [Vf]; positivity) hF
  have hInit_σ : ‖transverseError witnessProj witnessLift (x 0)‖ ≤ σ 0 := by
    rw [hePerp_x 0, norm_smul, norm_euclideanSingle, Real.norm_eq_abs]
    have hx1_0 : x1 0 = 1 / 20 := by simp [x1]; norm_num
    rw [hx1_0]; dsimp only [σ]; norm_num
  have hAlg_σ : ∀ k : ℕ, σ (k + 1) = ρPlan k (1 / 2) 1 := fun _ ↦ rfl
  have hcl := core_mpc_closed_loop_guarantees witness_leftInverse (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hZ_comp hU_comp continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const hBounds hTight hTerm hInit_σ
    ⟨_, _, _, by simpa using (hOpt 0).1⟩ (fun k _ ↦ (hOpt k).1) hAlg_σ hx_traj
    (fun _ _ ↦ witnessLift.differentiableAt)
  have hR_cont : ContinuousOn (Function.uncurry witnessROM) (ZSet ×ˢ USet) := by
    rw [show Function.uncurry witnessROM = fun p : ROMSpace × ℝ ↦ witnessROM p.1 p.2 from
      funext fun ⟨_, _⟩ ↦ rfl]
    exact Continuous.continuousOn (by dsimp only [witnessROM]; fun_prop)
  have hℓ_cont : ContinuousOn (Function.uncurry ℓ) (ZSet ×ˢ USet) := by
    rw [show Function.uncurry ℓ = fun p : ROMSpace × ℝ ↦ ‖p.1‖ ^ 2 + p.2 ^ 2 from
      funext fun ⟨_, _⟩ ↦ rfl]
    exact Continuous.continuousOn (by fun_prop)
  have hconv := core_mpc_nominal_state_tendsto_zero witness_leftInverse
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hZ_comp hU_comp
    hR_cont continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    hBounds hTight hTerm hℓ_cont
    (fun _ _ _ _ ↦ by positivity)
    (fun z _ u _ h0 ↦ by
      have hz0 : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg u]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz0))
    (fun _ _ ↦ by dsimp only [Vf]; positivity)
    (fun χ _ ↦ by
      have hVf_eq : Vf = fun z : ROMSpace ↦ (1 / 4 : ℝ) * (z 0) ^ 2 := by
        ext z; dsimp only [Vf]; rw [PiLp.norm_eq_of_L2]; simp [Real.sq_sqrt (sq_nonneg (z 0))]
      rw [hVf_eq]
      exact (((EuclideanSpace.proj (0 : Fin 1) : ROMSpace →L[ℝ] ℝ).hasFDerivAt.pow 2).const_mul
        (1 / 4 : ℝ)).differentiableAt)
    (fun χ _ ↦ by
      have hVf_eq : Vf = fun z : ROMSpace ↦ (1 / 4 : ℝ) * (z 0) ^ 2 := by
        ext z; dsimp only [Vf]; rw [PiLp.norm_eq_of_L2]; simp [Real.sq_sqrt (sq_nonneg (z 0))]
      have hd : HasFDerivAt Vf
          (((1 / 4 : ℝ) * (2 * (χ.1 0) ^ (2 - 1))) •
            (EuclideanSpace.proj (0 : Fin 1) : ROMSpace →L[ℝ] ℝ)) χ.1 := by
        rw [hVf_eq]
        simpa [smul_smul, nsmul_eq_mul] using
          (((EuclideanSpace.proj (0 : Fin 1) : ROMSpace →L[ℝ] ℝ).hasFDerivAt.pow 2).const_mul
            (1 / 4 : ℝ))
      rw [hd.fderiv]
      simp only [one_div, Fin.isValue, Nat.add_one_sub_one, pow_one, EuclideanSpace.proj,
        witnessROM, neg_smul, EuclideanSpace.single, zero_smul, add_zero, smul_apply,
        PiLp.proj_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mul_neg, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_le_neg_iff, ge_iff_le, ℓ]
      rw [PiLp.norm_eq_of_L2]
      simp [Real.sq_sqrt (sq_nonneg (χ.1 0))]
      ring_nf; exact le_rfl)
    hInit_σ hOpt hAlg_σ hx_traj (fun _ _ ↦ witnessLift.differentiableAt)
  refine ⟨witnessProj, witnessLift, witnessFOM, witnessROM, ZSet, USet, 1 / 10, 1, 1 / 2, ρBar,
    (fun _ _ ↦ -2), (fun _ _ ↦ 1 / 2), (fun _ _ ↦ 1 / 2), (fun _ _ ↦ -2),
    (fun _ _ ↦ 1 / 10), (fun _ _ ↦ 1 / 5), witnessConstraint, (fun _ _ ↦ 1), (fun _ _ ↦ 1), Xf,
    (fun _ ↦ 0), ℓ, Vf, x, d, σ, zPlan, ρPlan, uPlan,
    by norm_num, by norm_num, by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun hx0 ↦ ?_, fun t ht ↦ ⟨hd_norm t, fun htan ↦ ?_, fun hperp ↦ ?_⟩,
    hZ_comp, hU_comp, witness_leftInverse, hBounds, hTight, hTerm, hOpt, hx_traj,
    hcl.2, hconv.2.1⟩
  · have h0 := congrFun (congrArg WithLp.ofLp hx0) 0
    have hx0_0 : x 0 0 = 1 / 10 := by rw [(hx_coord 0).1]; simp [x0]; norm_num
    simp [hx0_0] at h0
  · rw [tangentialError_def, sub_zero, hP_x] at htan
    have h0 := congrFun (congrArg WithLp.ofLp htan) 0
    simp [EuclideanSpace.single] at h0
    linarith [(hx0_bounds ht).1]
  · rw [hePerp_x] at hperp
    have h1 := congrFun (congrArg WithLp.ofLp hperp) 1
    simp [e₁, EuclideanSpace.single] at h1
    linarith [(hx1_bounds ht).1]
end NonVacuity

end Papers.arxiv_2610_19250
