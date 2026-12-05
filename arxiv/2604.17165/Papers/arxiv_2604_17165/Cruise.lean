module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxfield Parson-Scherban, Kasra Fallah,
   Navid Rahbariasr, Bernard Steyaert, James Anderson, Matthias Preindl, "On the Unification of
   Optimal Current Reference Theory for Wound Rotor Synchronous Machines", arXiv:2604.17165
   (v1), https://arxiv.org/abs/2604.17165. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17165.Defs
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Torque-Only Regime (Cruise) and Degree-6 Polynomial Reduction

Formalization of Section 3.1 (Torque-Only Regime: Cruise) and Appendix A (Polynomial
Coefficients for Torque-Only Regime: Cruise) of Parson-Scherban et al., *On the Unification of
Optimal Current Reference Theory for Wound Rotor Synchronous Machines* (`arXiv:2604.17165v1`).

## Main declarations

- `IsCruiseFeasible`, `IsCruiseOptimal`, `A_cruise`, `b_cruise`, `IsCruiseKKT`: unconstrained-box
  torque-only cruise problem (Eq. (4)) and its KKT stationarity system $A(\mu) i = -b(\mu)$.
- `cruise_isCruiseKKT_of_isLocalMin`, `cruise_isCruiseKKT_of_isCruiseOptimal`: KKT necessity via
  Lagrange multipliers under constraint-gradient regularity.
- `CruiseDiagParams`, `A_cruise_diag`, `b_cruise_diag`, `det_A_cruise_diag`, `i_cruise_cand`:
  diagonal-resistance $3 \times 3$ system, determinant identity, and Cramer's-rule inverse.
- `cruisePolyExact`, `cruisePolyAppA`, `cruise_cand_torque_eq_iff_poly_eval_zero`,
  `cruisePolyAppA_coeff_eq`, `appA_a4_counterexample`: exact degree-6 polynomial reduction,
  exact comparison with Appendix A ($k = 0, \dots, 6$), and verified counterexample to the
  missing $\psi_q$ terms in Appendix A's $a_4$ when $\psi_q \neq 0$.
-/

public section
noncomputable section
open Matrix Polynomial

namespace Papers.arxiv_2604_17165

/-! ### 3.1 Torque-Only Regime: Cruise — Problem Formulation & KKT Stationarity -/

/-- Current-space feasibility for the torque-only cruise regime, where all inequality constraints
are slack and only the quadratic torque equality $i^\top Q_\tau i + q_\tau^\top i = T_p$ remains
active (Section 3.1). -/
def IsCruiseFeasible (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  torqueQuad P.toWRSMInductanceModel i = P.T_p

@[simp]
theorem isCruiseFeasible_iff (P : WRSMParameters) (i : Fin 3 → ℝ) :
    IsCruiseFeasible P i ↔ torqueQuad P.toWRSMInductanceModel i = P.T_p := by
  unfold IsCruiseFeasible; rfl

/-- Global optimality for the torque-only cruise regime (Section 3.1). -/
def IsCruiseOptimal (P : WRSMParameters) (istar : Fin 3 → ℝ) : Prop :=
  IsCruiseFeasible P istar ∧
  ∀ i : Fin 3 → ℝ, IsCruiseFeasible P i → reducedLoss P istar ≤ reducedLoss P i

/-- Equivalence between `IsCruiseOptimal` (using `reducedLoss`) and minimizing the pure quadratic
plus linear form $i^\top R_{\mathrm{eff}} i + r_{\mathrm{eff}}^\top i$ (Section 3.1). -/
theorem isCruiseOptimal_iff_quadLoss (P : WRSMParameters) (istar : Fin 3 → ℝ) :
    IsCruiseOptimal P istar ↔
      IsCruiseFeasible P istar ∧
      ∀ i : Fin 3 → ℝ, IsCruiseFeasible P i →
        dotProduct istar (R_eff P *ᵥ istar) + dotProduct (r_eff P) istar ≤
          dotProduct i (R_eff P *ᵥ i) + dotProduct (r_eff P) i := by
  simp only [IsCruiseOptimal, reducedLoss_def, add_le_add_iff_right]

/-- Affine matrix pencil $A(\mu) := 2(R_{\mathrm{eff}} + \mu Q_\tau)$ from the cruise KKT
stationarity system (Section 3.1). -/
def A_cruise (P : WRSMParameters) (μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • (R_eff P + μ • Q_τ P.toWRSMInductanceModel)

theorem A_cruise_def (P : WRSMParameters) (μ : ℝ) :
    A_cruise P μ = (2 : ℝ) • (R_eff P + μ • Q_τ P.toWRSMInductanceModel) := by
  unfold A_cruise; rfl

@[simp]
theorem A_cruise_apply (P : WRSMParameters) (μ : ℝ) (a b : Fin 3) :
    A_cruise P μ a b = 2 * (R_eff P a b + μ * Q_τ P.toWRSMInductanceModel a b) := by
  unfold A_cruise; rfl

/-- Affine right-hand-side vector $b(\mu) := r_{\mathrm{eff}} + \mu q_\tau$ from the cruise KKT
stationarity system (Section 3.1). -/
def b_cruise (P : WRSMParameters) (μ : ℝ) : Fin 3 → ℝ :=
  r_eff P + μ • q_τ P.toWRSMInductanceModel

theorem b_cruise_def (P : WRSMParameters) (μ : ℝ) :
    b_cruise P μ = r_eff P + μ • q_τ P.toWRSMInductanceModel := by
  unfold b_cruise; rfl

@[simp]
theorem b_cruise_apply (P : WRSMParameters) (μ : ℝ) (a : Fin 3) :
    b_cruise P μ a = r_eff P a + μ * q_τ P.toWRSMInductanceModel a := by
  unfold b_cruise; rfl

/-- First-order Karush–Kuhn–Tucker (KKT) stationarity and primal feasibility for the cruise
problem: $i^\top Q_\tau i + q_\tau^\top i = T_p$ and $A(\mu) i = -b(\mu)$ for some Lagrange
multiplier $\mu \in \mathbb{R}$ (Section 3.1). -/
def IsCruiseKKT (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  IsCruiseFeasible P i ∧ ∃ μ : ℝ, A_cruise P μ *ᵥ i = -(b_cruise P μ)

@[simp]
theorem isCruiseKKT_iff (P : WRSMParameters) (i : Fin 3 → ℝ) :
    IsCruiseKKT P i ↔ IsCruiseFeasible P i ∧ ∃ μ : ℝ, A_cruise P μ *ᵥ i = -(b_cruise P μ) := by
  unfold IsCruiseKKT; rfl

/-- Continuous linear functional $dx \mapsto (2 M x_0 + v)^\top dx$ representing the Fréchet
derivative of $x \mapsto x^\top M x + v^\top x + c$ at $x_0$ for symmetric $M$. -/
private def quadFormDual (M : Matrix (Fin 3) (Fin 3) ℝ) (v x₀ : Fin 3 → ℝ) :
    StrongDual ℝ (Fin 3 → ℝ) :=
  ∑ a : Fin 3, ((2 : ℝ) • (M *ᵥ x₀) + v) a • ContinuousLinearMap.proj (R := ℝ) a

private lemma quadFormDual_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v x₀ dx : Fin 3 → ℝ) :
    quadFormDual M v x₀ dx = dotProduct ((2 : ℝ) • (M *ᵥ x₀) + v) dx := by
  simp [quadFormDual, Fin.sum_univ_three, dotProduct, mul_comm]

private lemma hasStrictFDerivAt_quadForm (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm)
    (v : Fin 3 → ℝ) (c : ℝ) (x₀ : Fin 3 → ℝ) :
    HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ dotProduct x (M *ᵥ x) + dotProduct v x + c)
      (quadFormDual M v x₀) x₀ := by
  let p : Fin 3 → StrongDual ℝ (Fin 3 → ℝ) := fun a ↦ ContinuousLinearMap.proj (R := ℝ) a
  have hp : ∀ a : Fin 3, HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ x a) (p a) x₀ :=
    fun a ↦ (p a).hasStrictFDerivAt
  have hmul : ∀ a b : Fin 3,
      HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ M a b * (x a * x b))
        (M a b • (x₀ a • p b + x₀ b • p a)) x₀ := by
    intro a b
    simpa [smul_eq_mul, mul_comm] using ((hp a).mul (hp b)).const_mul (M a b)
  have hlin : ∀ a : Fin 3,
      HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ v a * x a) (v a • p a) x₀ :=
    fun a ↦ (hp a).const_mul (v a)
  have hrow : ∀ a : Fin 3,
      HasStrictFDerivAt
        (fun x : Fin 3 → ℝ ↦
          M a 0 * (x a * x 0) + M a 1 * (x a * x 1) + M a 2 * (x a * x 2))
        (M a 0 • (x₀ a • p 0 + x₀ 0 • p a) + M a 1 • (x₀ a • p 1 + x₀ 1 • p a) +
          M a 2 • (x₀ a • p 2 + x₀ 2 • p a)) x₀ :=
    fun a ↦ ((hmul a 0).add (hmul a 1)).add (hmul a 2)
  have hq := ((((hrow 0).add (hrow 1)).add (hrow 2)).add
    (((hlin 0).add (hlin 1)).add (hlin 2))).add_const c
  have hfn :
      (fun x : Fin 3 → ℝ ↦
        (((fun x : Fin 3 → ℝ ↦
            M 0 0 * (x 0 * x 0) + M 0 1 * (x 0 * x 1) + M 0 2 * (x 0 * x 2)) +
           (fun x : Fin 3 → ℝ ↦
            M 1 0 * (x 1 * x 0) + M 1 1 * (x 1 * x 1) + M 1 2 * (x 1 * x 2))) +
          (fun x : Fin 3 → ℝ ↦
            M 2 0 * (x 2 * x 0) + M 2 1 * (x 2 * x 1) + M 2 2 * (x 2 * x 2)) +
         (((fun x : Fin 3 → ℝ ↦ v 0 * x 0) + (fun x : Fin 3 → ℝ ↦ v 1 * x 1)) +
          (fun x : Fin 3 → ℝ ↦ v 2 * x 2))) x + c) =
      (fun x : Fin 3 → ℝ ↦ dotProduct x (M *ᵥ x) + dotProduct v x + c) := by
    ext x
    simp [Fin.sum_univ_three, dotProduct, Matrix.mulVec]
    ring
  rw [hfn] at hq
  refine hq.congr_fderiv ?_
  ext dx
  have h01 : M 0 1 = M 1 0 := hM.apply 1 0
  have h02 : M 0 2 = M 2 0 := hM.apply 2 0
  have h12 : M 1 2 = M 2 1 := hM.apply 2 1
  simp only [quadFormDual_apply, p, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.proj_apply, Fin.sum_univ_three, dotProduct, Matrix.mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h01, h02, h12]
  ring

private lemma hasStrictFDerivAt_torqueQuad (M : WRSMInductanceModel) (x₀ : Fin 3 → ℝ) :
    HasStrictFDerivAt (torqueQuad M) (quadFormDual (Q_τ M) (q_τ M) x₀) x₀ := by
  have hfn : torqueQuad M =
      fun x : Fin 3 → ℝ ↦ dotProduct x (Q_τ M *ᵥ x) + dotProduct (q_τ M) x + 0 := by
    ext x; simp [torqueQuad_def]
  rw [hfn]
  exact hasStrictFDerivAt_quadForm (Q_τ M) (Q_τ_isSymm M) (q_τ M) 0 x₀

private lemma hasStrictFDerivAt_reducedLoss (P : WRSMParameters)
    (hR : P.R.IsSymm) (hG : P.G.IsSymm) (x₀ : Fin 3 → ℝ) :
    HasStrictFDerivAt (reducedLoss P) (quadFormDual (R_eff P) (r_eff P) x₀) x₀ :=
  hasStrictFDerivAt_quadForm (R_eff P) (R_eff_isSymm P hR hG) (r_eff P) (c_loss P) x₀

/-- Necessity of the cruise KKT stationarity condition $A(\mu) i^\star = -b(\mu)$ for any local
(hence any global) minimizer $i^\star$ of `reducedLoss P` on the torque manifold
$\{i \in \mathbb{R}^3 : i^\top Q_\tau i + q_\tau^\top i = T_p\}$ whenever $R, G$ are symmetric and
the constraint gradient $2 Q_\tau i^\star + q_\tau \neq 0$ (Section 3.1). -/
theorem cruise_isCruiseKKT_of_isLocalMin (P : WRSMParameters)
    (hR : P.R.IsSymm) (hG : P.G.IsSymm) {istar : Fin 3 → ℝ}
    (hfeas : IsCruiseFeasible P istar)
    (hmin : IsLocalMinOn (reducedLoss P)
      {i : Fin 3 → ℝ | torqueQuad P.toWRSMInductanceModel i = P.T_p} istar)
    (hgrad : (2 : ℝ) • (Q_τ P.toWRSMInductanceModel *ᵥ istar) +
      q_τ P.toWRSMInductanceModel ≠ 0) :
    IsCruiseKKT P istar := by
  let M := P.toWRSMInductanceModel
  have hfeas_eq : torqueQuad M istar = P.T_p := hfeas
  have hset : {i : Fin 3 → ℝ | torqueQuad M i = P.T_p} =
      {i : Fin 3 → ℝ | torqueQuad M i = torqueQuad M istar} := by
    ext i; simp [hfeas_eq]
  have hextr : IsLocalExtrOn (reducedLoss P)
      {i : Fin 3 → ℝ | torqueQuad M i = torqueQuad M istar} istar := by
    rw [← hset]; exact Or.inl hmin
  obtain ⟨a, b, hab, hcomb⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d
    (hasStrictFDerivAt_torqueQuad M istar) (hasStrictFDerivAt_reducedLoss P hR hG istar)
  have hcoord : ∀ k : Fin 3,
      a * ((2 : ℝ) • (Q_τ M *ᵥ istar) + q_τ M) k +
        b * ((2 : ℝ) • (R_eff P *ᵥ istar) + r_eff P) k = 0 := by
    intro k
    have hk := congrArg (fun L : StrongDual ℝ (Fin 3 → ℝ) ↦ L (Pi.single k 1)) hcomb
    simp only [FunLike.coe_add, FunLike.coe_smul, zero_apply, Pi.add_apply, Pi.smul_apply,
      quadFormDual_apply, smul_eq_mul] at hk
    have hdot : ∀ w : Fin 3 → ℝ, dotProduct w (Pi.single k 1) = w k := by
      intro w; fin_cases k <;> simp [dotProduct, Fin.sum_univ_three]
    rwa [hdot, hdot] at hk
  have hb : b ≠ 0 := by
    intro hb0
    have ha : a ≠ 0 := fun ha0 ↦ hab (Prod.ext ha0 hb0)
    apply hgrad; ext k
    have hk := hcoord k
    rw [hb0, zero_mul, add_zero, mul_eq_zero] at hk
    exact hk.resolve_left ha
  refine ⟨hfeas, a / b, ?_⟩
  ext k
  have hk := hcoord k
  simp only [A_cruise_def, b_cruise_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
  have hdiv : (a * (2 * (Q_τ M *ᵥ istar) k + q_τ M k) +
      b * (2 * (R_eff P *ᵥ istar) k + r_eff P k)) / b = 0 := by rw [hk, zero_div]
  calc
    2 * ((R_eff P *ᵥ istar) k + a / b * (Q_τ M *ᵥ istar) k)
      = -(r_eff P k + a / b * q_τ M k) +
          (a * (2 * (Q_τ M *ᵥ istar) k + q_τ M k) +
            b * (2 * (R_eff P *ᵥ istar) k + r_eff P k)) / b := by field_simp; ring
    _ = -(r_eff P k + a / b * q_τ M k) := by rw [hdiv, add_zero]

/-- Any global cruise minimizer satisfying constraint-gradient regularity is a cruise KKT point
(Section 3.1). -/
theorem cruise_isCruiseKKT_of_isCruiseOptimal (P : WRSMParameters)
    (hR : P.R.IsSymm) (hG : P.G.IsSymm) {istar : Fin 3 → ℝ}
    (hopt : IsCruiseOptimal P istar)
    (hgrad : (2 : ℝ) • (Q_τ P.toWRSMInductanceModel *ᵥ istar) +
      q_τ P.toWRSMInductanceModel ≠ 0) :
    IsCruiseKKT P istar :=
  cruise_isCruiseKKT_of_isLocalMin P hR hG hopt.1
    (Filter.eventually_of_mem self_mem_nhdsWithin fun i hi ↦ hopt.2 i hi) hgrad

/-- **Cruise-to-full-problem global optimality bridge**: whenever a cruise global minimizer
`istar` also satisfies the inactive current and voltage constraints (`IsCurrentFeasible P istar`)
and $G$ is symmetric, `(istar, P.fluxMap istar)` is globally optimal (`IsOptimal`) for the full
WRSM reference generation problem $(\mathcal{P})$ (Section 3.1). -/
theorem isOptimal_of_isCruiseOptimal (P : WRSMParameters) (hG : P.G.IsSymm)
    {istar : Fin 3 → ℝ} (hfeas : IsCurrentFeasible P istar) (hcruise : IsCruiseOptimal P istar) :
    IsOptimal P istar (P.toWRSMInductanceModel.fluxMap istar) := by
  refine ⟨(isFeasible_iff_isCurrentFeasible P istar _).mpr ⟨rfl, hfeas⟩, ?_⟩
  intro i lam hi
  obtain ⟨rfl, _, _, _, _, htorq⟩ := (isFeasible_iff_isCurrentFeasible P i lam).mp hi
  rw [totalLoss_eq_reducedLoss P hG, totalLoss_eq_reducedLoss P hG]
  exact hcruise.2 i htorq

/-! ### Diagonal-Resistance Cruise System & Cramer's Rule (Appendix A) -/

/-- Reduced diagonal-resistance parameters $(L_{rd}, L_{dq}, L_\delta, \psi_d, \psi_q, R_r, R_s,
b_r, b_d, b_q, T_p)$ for the closed-form polynomial reduction in Appendix A, corresponding to
$R_{\mathrm{eff}} = \mathrm{diag}(R_r, R_s, R_s)$ and $r_{\mathrm{eff}} =
[b_r, b_d, b_q]^\top$. -/
structure CruiseDiagParams where
  /-- Rotor-to-$d$-axis mutual inductance $L_{rd}$. -/
  L_rd : ℝ
  /-- Stator $d$-$q$ cross-coupling inductance $L_{dq}$. -/
  L_dq : ℝ
  /-- Saliency difference $L_\delta := L_d - L_q$. -/
  L_δ : ℝ
  /-- Stator $d$-axis flux offset $\psi_d$. -/
  ψ_d : ℝ
  /-- Stator $q$-axis flux offset $\psi_q$. -/
  ψ_q : ℝ
  /-- Effective rotor resistance $(R_{\mathrm{eff}})_{0,0}$. -/
  R_r : ℝ
  /-- Effective stator resistance $(R_{\mathrm{eff}})_{1,1} = (R_{\mathrm{eff}})_{2,2}$. -/
  R_s : ℝ
  /-- Linear rotor loss coefficient $b_r = (r_{\mathrm{eff}})_0$. -/
  b_r : ℝ
  /-- Linear $d$-axis loss coefficient $b_d = (r_{\mathrm{eff}})_1$. -/
  b_d : ℝ
  /-- Linear $q$-axis loss coefficient $b_q = (r_{\mathrm{eff}})_2$. -/
  b_q : ℝ
  /-- Requested electromagnetic torque per pole pair $T_p$. -/
  T_p : ℝ

/-- Inductance model realizing `CruiseDiagParams` (with $L_d = L_\delta$, $L_q = L_r = 0$,
$\psi_r = 0$). -/
def CruiseDiagParams.toWRSMInductanceModel (D : CruiseDiagParams) : WRSMInductanceModel where
  L_r := 0; L_d := D.L_δ; L_q := 0; L_rd := D.L_rd; L_dq := D.L_dq
  ψ_r := 0; ψ_d := D.ψ_d; ψ_q := D.ψ_q

/-- Quadratic torque function $i^\top Q_\tau i + q_\tau^\top i$ for diagonal-resistance cruise
parameters `D` (Appendix A). -/
def torqueQuad_diag (D : CruiseDiagParams) (i : Fin 3 → ℝ) : ℝ :=
  torqueQuad D.toWRSMInductanceModel i

theorem torqueQuad_diag_def (D : CruiseDiagParams) (i : Fin 3 → ℝ) :
    torqueQuad_diag D i = torqueQuad D.toWRSMInductanceModel i := by unfold torqueQuad_diag; rfl

/-- Agreement of `torqueQuad_diag D i` with `torqueQuad M i` for any `WRSMInductanceModel` `M`
sharing $(L_{rd}, L_{dq}, L_\delta, \psi_d, \psi_q)$. -/
theorem torqueQuad_diag_eq_torqueQuad (M : WRSMInductanceModel) (D : CruiseDiagParams)
    (h1 : D.L_rd = M.L_rd) (h2 : D.L_dq = M.L_dq) (h3 : D.L_δ = M.L_δ)
    (h4 : D.ψ_d = M.ψ_d) (h5 : D.ψ_q = M.ψ_q) (i : Fin 3 → ℝ) :
    torqueQuad_diag D i = torqueQuad M i := by
  have h3' : D.L_δ = M.L_d - M.L_q := h3.trans (WRSMInductanceModel.L_δ_def M)
  simp [torqueQuad_diag_def, torqueQuad_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    CruiseDiagParams.toWRSMInductanceModel, WRSMInductanceModel.L_δ_def, h1, h2, h3', h4, h5]

/-- Explicit $3 \times 3$ matrix $A(\mu) = 2(R_{\mathrm{eff}} + \mu Q_\tau)$ in the
diagonal-resistance case $R_{\mathrm{eff}} = \mathrm{diag}(R_r, R_s, R_s)$ (Appendix A). -/
def A_cruise_diag (D : CruiseDiagParams) (μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * D.R_r, 0, μ * D.L_rd;
     0, 2 * D.R_s - 2 * μ * D.L_dq, μ * D.L_δ;
     μ * D.L_rd, μ * D.L_δ, 2 * D.R_s + 2 * μ * D.L_dq]

theorem A_cruise_diag_def (D : CruiseDiagParams) (μ : ℝ) :
    A_cruise_diag D μ =
      !![2 * D.R_r, 0, μ * D.L_rd;
         0, 2 * D.R_s - 2 * μ * D.L_dq, μ * D.L_δ;
         μ * D.L_rd, μ * D.L_δ, 2 * D.R_s + 2 * μ * D.L_dq] := by unfold A_cruise_diag; rfl

@[simp]
theorem A_cruise_diag_apply (D : CruiseDiagParams) (μ : ℝ) (a b : Fin 3) :
    A_cruise_diag D μ a b =
      (!![2 * D.R_r, 0, μ * D.L_rd; 0, 2 * D.R_s - 2 * μ * D.L_dq, μ * D.L_δ;
          μ * D.L_rd, μ * D.L_δ, 2 * D.R_s + 2 * μ * D.L_dq] :
        Matrix (Fin 3) (Fin 3) ℝ) a b := by unfold A_cruise_diag; rfl

/-- Explicit affine vector $b(\mu) = [b_r,\; b_d - \mu\psi_q,\; b_q + \mu\psi_d]^\top$
(Appendix A). -/
def b_cruise_diag (D : CruiseDiagParams) (μ : ℝ) : Fin 3 → ℝ :=
  ![D.b_r, D.b_d - μ * D.ψ_q, D.b_q + μ * D.ψ_d]

theorem b_cruise_diag_def (D : CruiseDiagParams) (μ : ℝ) :
    b_cruise_diag D μ = ![D.b_r, D.b_d - μ * D.ψ_q, D.b_q + μ * D.ψ_d] := by
  unfold b_cruise_diag; rfl

@[simp]
theorem b_cruise_diag_apply (D : CruiseDiagParams) (μ : ℝ) (a : Fin 3) :
    b_cruise_diag D μ a = (![D.b_r, D.b_d - μ * D.ψ_q, D.b_q + μ * D.ψ_d] : Fin 3 → ℝ) a := by
  unfold b_cruise_diag; rfl

/-- Combined inductance-resistance parameter $\kappa := R_r(L_\delta^2 + 4 L_{dq}^2) +
L_{rd}^2 R_s$ (Appendix A). -/
def κ_cruise (D : CruiseDiagParams) : ℝ :=
  D.R_r * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) + D.L_rd ^ 2 * D.R_s

theorem κ_cruise_def (D : CruiseDiagParams) :
    κ_cruise D = D.R_r * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) + D.L_rd ^ 2 * D.R_s := by
  unfold κ_cruise; rfl

/-- Cubic determinant polynomial $\det A(\mu) = 2 L_{dq} L_{rd}^2 \mu^3 - 2 \kappa \mu^2 +
8 R_r R_s^2$ (Appendix A). -/
def det_A_cruise_diag (D : CruiseDiagParams) (μ : ℝ) : ℝ :=
  2 * D.L_dq * D.L_rd ^ 2 * μ ^ 3 - 2 * κ_cruise D * μ ^ 2 + 8 * D.R_r * D.R_s ^ 2

theorem det_A_cruise_diag_def (D : CruiseDiagParams) (μ : ℝ) :
    det_A_cruise_diag D μ =
      2 * D.L_dq * D.L_rd ^ 2 * μ ^ 3 - 2 * κ_cruise D * μ ^ 2 + 8 * D.R_r * D.R_s ^ 2 := by
  unfold det_A_cruise_diag; rfl

/-- Exact determinant identity $\det A(\mu) = 2 L_{dq} L_{rd}^2 \mu^3 - 2 \kappa \mu^2 +
8 R_r R_s^2$ for the $3 \times 3$ diagonal-resistance cruise matrix. -/
theorem A_cruise_diag_det (D : CruiseDiagParams) (μ : ℝ) :
    (A_cruise_diag D μ).det = det_A_cruise_diag D μ := by
  rw [Matrix.det_fin_three]
  simp [A_cruise_diag_apply, det_A_cruise_diag_def, κ_cruise_def]
  ring

/-- Adjugate numerator vector $-\mathrm{adj}(A(\mu)) b(\mu)$ in Cramer's rule
$i(\mu) = -A(\mu)^{-1} b(\mu) = \frac{1}{\det A(\mu)} (-\mathrm{adj}(A(\mu)) b(\mu))$. -/
def i_cruise_num (D : CruiseDiagParams) (μ : ℝ) : Fin 3 → ℝ :=
  ![(D.L_δ ^ 2 + 4 * D.L_dq ^ 2) * D.b_r * μ ^ 2 -
      D.L_δ * D.L_rd * (D.b_d - μ * D.ψ_q) * μ ^ 2 -
      2 * D.L_dq * D.L_rd * (D.b_q + μ * D.ψ_d) * μ ^ 2 +
      2 * D.L_rd * D.R_s * (D.b_q + μ * D.ψ_d) * μ - 4 * D.R_s ^ 2 * D.b_r,
    -D.L_δ * D.L_rd * D.b_r * μ ^ 2 + 2 * D.L_δ * D.R_r * (D.b_q + μ * D.ψ_d) * μ -
      4 * D.L_dq * D.R_r * (D.b_d - μ * D.ψ_q) * μ +
      D.L_rd ^ 2 * (D.b_d - μ * D.ψ_q) * μ ^ 2 - 4 * D.R_r * D.R_s * (D.b_d - μ * D.ψ_q),
    2 * D.L_δ * D.R_r * (D.b_d - μ * D.ψ_q) * μ - 2 * D.L_dq * D.L_rd * D.b_r * μ ^ 2 +
      4 * D.L_dq * D.R_r * (D.b_q + μ * D.ψ_d) * μ +
      2 * D.L_rd * D.R_s * D.b_r * μ - 4 * D.R_r * D.R_s * (D.b_q + μ * D.ψ_d)]

theorem i_cruise_num_def (D : CruiseDiagParams) (μ : ℝ) :
    i_cruise_num D μ =
      ![(D.L_δ ^ 2 + 4 * D.L_dq ^ 2) * D.b_r * μ ^ 2 -
          D.L_δ * D.L_rd * (D.b_d - μ * D.ψ_q) * μ ^ 2 -
          2 * D.L_dq * D.L_rd * (D.b_q + μ * D.ψ_d) * μ ^ 2 +
          2 * D.L_rd * D.R_s * (D.b_q + μ * D.ψ_d) * μ - 4 * D.R_s ^ 2 * D.b_r,
        -D.L_δ * D.L_rd * D.b_r * μ ^ 2 + 2 * D.L_δ * D.R_r * (D.b_q + μ * D.ψ_d) * μ -
          4 * D.L_dq * D.R_r * (D.b_d - μ * D.ψ_q) * μ +
          D.L_rd ^ 2 * (D.b_d - μ * D.ψ_q) * μ ^ 2 - 4 * D.R_r * D.R_s * (D.b_d - μ * D.ψ_q),
        2 * D.L_δ * D.R_r * (D.b_d - μ * D.ψ_q) * μ - 2 * D.L_dq * D.L_rd * D.b_r * μ ^ 2 +
          4 * D.L_dq * D.R_r * (D.b_q + μ * D.ψ_d) * μ +
          2 * D.L_rd * D.R_s * D.b_r * μ - 4 * D.R_r * D.R_s * (D.b_q + μ * D.ψ_d)] := by
  unfold i_cruise_num; rfl

/-- Cramer's-rule candidate current $i(\mu) = -A(\mu)^{-1} b(\mu) =
(\det A(\mu))^{-1} \cdot \mathrm{num}_i(\mu)$ (Section 3.1, Appendix A). -/
def i_cruise_cand (D : CruiseDiagParams) (μ : ℝ) : Fin 3 → ℝ :=
  (det_A_cruise_diag D μ)⁻¹ • i_cruise_num D μ

theorem i_cruise_cand_def (D : CruiseDiagParams) (μ : ℝ) :
    i_cruise_cand D μ = (det_A_cruise_diag D μ)⁻¹ • i_cruise_num D μ := by
  unfold i_cruise_cand; rfl

/-- Polynomial Cramer identity $A(\mu) \mathrm{num}_i(\mu) = -(\det A(\mu)) b(\mu)$, valid
unconditionally for all $\mu \in \mathbb{R}$. -/
theorem A_cruise_diag_mulVec_num (D : CruiseDiagParams) (μ : ℝ) :
    A_cruise_diag D μ *ᵥ i_cruise_num D μ = -(det_A_cruise_diag D μ • b_cruise_diag D μ) := by
  ext a
  fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A_cruise_diag_apply,
      b_cruise_diag_apply, i_cruise_num_def, det_A_cruise_diag_def, κ_cruise_def] <;>
    ring

/-- Cramer's-rule solution verification: whenever $\det A(\mu) \neq 0$, the candidate current
$i(\mu) = -A(\mu)^{-1} b(\mu)$ satisfies $A(\mu) i(\mu) = -b(\mu)$ (Section 3.1). -/
theorem A_cruise_diag_mulVec_cand (D : CruiseDiagParams) (μ : ℝ)
    (hdet : det_A_cruise_diag D μ ≠ 0) :
    A_cruise_diag D μ *ᵥ i_cruise_cand D μ = -(b_cruise_diag D μ) := by
  rw [i_cruise_cand_def, Matrix.mulVec_smul, A_cruise_diag_mulVec_num, smul_neg,
    inv_smul_smul₀ hdet]

/-- Uniqueness of the cruise KKT current when $\det A(\mu) \neq 0$: $A(\mu) i = -b(\mu)$ holds if
and only if $i = i(\mu)$ (Section 3.1). -/
theorem cruise_cand_eq_iff (D : CruiseDiagParams) (μ : ℝ)
    (hdet : det_A_cruise_diag D μ ≠ 0) (i : Fin 3 → ℝ) :
    A_cruise_diag D μ *ᵥ i = -(b_cruise_diag D μ) ↔ i = i_cruise_cand D μ := by
  constructor
  · intro hi
    have hunit : IsUnit (A_cruise_diag D μ).det := by
      rw [A_cruise_diag_det]
      exact Ne.isUnit hdet
    have hmul : A_cruise_diag D μ *ᵥ i = A_cruise_diag D μ *ᵥ i_cruise_cand D μ := by
      rw [hi, A_cruise_diag_mulVec_cand D μ hdet]
    have hcancel := congrArg ((A_cruise_diag D μ)⁻¹ *ᵥ ·) hmul
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hcancel
  · rintro rfl
    exact A_cruise_diag_mulVec_cand D μ hdet

/-! ### Degree-6 Univariate Polynomial Reduction & Appendix A Coefficients -/

/-- Auxiliary parameter $\zeta := 4 L_{dq} T_p - \psi_q^2$ from Appendix A. -/
def ζ_cruise (D : CruiseDiagParams) : ℝ := 4 * D.L_dq * D.T_p - D.ψ_q ^ 2

/-- Stator linear loss vector $b_{dq} := [b_d, b_q]^\top$ in Appendix A. -/
def b2_cruise (D : CruiseDiagParams) : Fin 2 → ℝ := ![D.b_d, D.b_q]

/-- Stator flux-offset vector $\psi_{dq} := [\psi_d, \psi_q]^\top$ in Appendix A. -/
def ψ2_cruise (D : CruiseDiagParams) : Fin 2 → ℝ := ![D.ψ_d, D.ψ_q]

/-- Auxiliary vector $\alpha$ from Appendix A (`app:caseA`). -/
def α_appA (D : CruiseDiagParams) : Fin 2 → ℝ :=
  D.R_r • ![2 * D.L_δ ^ 2 * D.L_dq + 8 * D.L_dq ^ 3, -(D.L_δ ^ 3 + 4 * D.L_δ * D.L_dq ^ 2)] +
    D.R_s • ![0, -D.L_δ * D.L_rd ^ 2]

/-- Auxiliary vector $\beta$ from Appendix A. -/
def β_appA (D : CruiseDiagParams) : Fin 2 → ℝ :=
  ![D.L_δ * D.L_dq * D.L_rd ^ 2, 2 * D.L_dq ^ 2 * D.L_rd ^ 2]

/-- Diagonal reflection matrix $D = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$ from
Appendix A. -/
def D_appA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Planar $90^\circ$ rotation matrix $J = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ from
Appendix A. -/
def J_appA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Auxiliary $2 \times 2$ matrix $M_1$ from Appendix A. -/
def M1_appA (D : CruiseDiagParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  (D.L_rd ^ 2) •
    (D.R_r • !![-4 * D.L_δ * D.L_dq, 2 * D.L_δ ^ 2; -8 * D.L_dq ^ 2, 4 * D.L_δ * D.L_dq] +
     D.R_s • !![0, 2; 0, 0])

/-- Auxiliary $2 \times 2$ matrix $M_2$ from Appendix A. -/
def M2_appA (D : CruiseDiagParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-D.L_dq * D.L_rd ^ 4) • !![1, 0; 0, 0]

/-- Auxiliary $2 \times 2$ matrix $M_3$ from Appendix A. -/
def M3_appA (D : CruiseDiagParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 * D.R_s * D.R_r * D.L_rd ^ 2) • !![0, D.L_δ; 0, 2 * D.L_dq]

/-- Auxiliary $2 \times 2$ matrix $M_4$ from Appendix A. -/
def M4_appA (D : CruiseDiagParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 * D.R_r * D.R_s * D.L_rd ^ 2) • !![2 * D.L_dq, D.L_δ / 2; D.L_δ / 2, 4 * D.L_dq]

/-- Auxiliary $2 \times 2$ matrix $M_5$ from Appendix A. -/
def M5_appA (D : CruiseDiagParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-8 * D.R_r * D.R_s ^ 2 * D.L_rd ^ 2) • !![0, 2; 1, 0]

/-- Auxiliary $2 \times 2$ matrix $M_6$ from Appendix A. -/
def M6_appA (D : CruiseDiagParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  (48 * D.R_r ^ 2 * D.R_s ^ 2) • !![D.L_dq, -D.L_δ; 0, -D.L_dq]

/-- Printed coefficient $a_0$ from Appendix A. -/
def appACoeff0 (D : CruiseDiagParams) : ℝ :=
  16 * D.R_r * D.R_s ^ 2 *
    (-D.L_dq * D.R_r * dotProduct (b2_cruise D) (D_appA *ᵥ b2_cruise D) +
     D.L_δ * D.R_r * D.b_d * D.b_q + D.L_rd * D.R_s * D.b_q * D.b_r -
     4 * D.R_r * D.R_s ^ 2 * D.T_p +
     2 * D.R_r * D.R_s * dotProduct (b2_cruise D) (J_appA *ᵥ ψ2_cruise D))

/-- Printed coefficient $a_1$ from Appendix A. -/
def appACoeff1 (D : CruiseDiagParams) : ℝ :=
  -8 * D.R_s *
    ((D.L_δ ^ 2 + 4 * D.L_dq ^ 2) * D.R_r ^ 2 * (D.b_d ^ 2 + D.b_q ^ 2) +
     D.L_rd ^ 2 * D.R_s * (D.R_s * D.b_r ^ 2 + D.R_r * D.b_q ^ 2) +
     4 * D.R_r ^ 2 * D.R_s ^ 2 * (D.ψ_d ^ 2 + D.ψ_q ^ 2) -
     4 * D.R_r ^ 2 * D.R_s * (D.L_δ * dotProduct (ψ2_cruise D) (D_appA *ᵥ b2_cruise D) +
       2 * D.L_dq * (D.b_d * D.ψ_q + D.b_q * D.ψ_d)) +
     D.L_rd * D.R_r * D.R_s * D.b_r * (2 * D.L_δ * D.b_d + 4 * D.L_dq * D.b_q - 4 * D.R_s * D.ψ_d))

/-- Printed coefficient $a_2$ from Appendix A. -/
def appACoeff2 (D : CruiseDiagParams) : ℝ :=
  32 * D.R_r * D.R_s ^ 2 * κ_cruise D * D.T_p + 12 * D.L_dq * D.L_rd ^ 2 * D.R_s ^ 2 * D.b_r ^ 2 +
  ((4 * D.R_r * D.R_s * D.L_rd * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) +
    4 * D.R_s ^ 2 * D.L_rd ^ 3) * D.b_q +
   24 * D.R_r * D.R_s ^ 2 * D.L_rd * (D.L_δ * D.ψ_q - 2 * D.L_dq * D.ψ_d)) * D.b_r +
  4 * D.R_r ^ 2 * D.L_δ * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) * D.b_d * D.b_q -
  4 * D.R_r ^ 2 * D.L_dq * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) *
    dotProduct (b2_cruise D) (D_appA *ᵥ b2_cruise D) +
  8 * D.R_r ^ 2 * D.R_s * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) *
    dotProduct (b2_cruise D) (J_appA *ᵥ ψ2_cruise D) +
  dotProduct (b2_cruise D) (M4_appA D *ᵥ b2_cruise D) +
  dotProduct (b2_cruise D) (M5_appA D *ᵥ ψ2_cruise D) +
  dotProduct (ψ2_cruise D) (M6_appA D *ᵥ ψ2_cruise D)

/-- Printed coefficient $a_3$ from Appendix A. -/
def appACoeff3 (D : CruiseDiagParams) : ℝ :=
  -8 * D.L_rd ^ 2 *
    (-D.L_dq ^ 2 * D.R_r * dotProduct (b2_cruise D) (D_appA *ᵥ b2_cruise D) +
     D.L_δ * D.L_dq * D.R_r * D.b_d * D.b_q + D.L_dq * D.L_rd * D.R_s * D.b_q * D.b_r +
     4 * D.L_dq * D.R_r * D.R_s ^ 2 * D.T_p +
     2 * D.L_dq * D.R_r * D.R_s * dotProduct (b2_cruise D) (J_appA *ᵥ ψ2_cruise D) -
     2 * D.R_r * D.R_s ^ 2 * D.ψ_q ^ 2)

/-- Printed coefficient $a_4$ from Appendix A. -/
def appACoeff4 (D : CruiseDiagParams) : ℝ :=
  -4 * (κ_cruise D) ^ 2 * D.T_p - D.L_dq * D.L_rd ^ 2 * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) * D.b_r ^ 2 +
  2 * D.L_rd * (dotProduct (α_appA D) (ψ2_cruise D) + dotProduct (β_appA D) (b2_cruise D)) * D.b_r -
  4 * D.R_r ^ 2 * D.L_dq * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) *
    dotProduct (ψ2_cruise D) (D_appA *ᵥ ψ2_cruise D) +
  dotProduct (b2_cruise D) (M1_appA D *ᵥ ψ2_cruise D) +
  dotProduct (b2_cruise D) (M2_appA D *ᵥ b2_cruise D) +
  dotProduct (ψ2_cruise D) (M3_appA D *ᵥ ψ2_cruise D)

/-- Printed coefficient $a_5$ from Appendix A. -/
def appACoeff5 (D : CruiseDiagParams) : ℝ := 2 * D.L_rd ^ 2 * κ_cruise D * ζ_cruise D

/-- Printed coefficient $a_6$ from Appendix A. -/
def appACoeff6 (D : CruiseDiagParams) : ℝ := -D.L_dq * D.L_rd ^ 4 * ζ_cruise D

/-- Exact degree-4 coefficient $a_4^{\mathrm{exact}}$ obtained by clearing $(\det A(\mu))^2$ in
$i(\mu)^\top Q_\tau i(\mu) + q_\tau^\top i(\mu) - T_p = 0$. -/
def exactCruiseCoeff4 (D : CruiseDiagParams) : ℝ :=
  appACoeff4 D +
    2 * D.ψ_q * (2 * D.L_δ * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) * D.R_r ^ 2 * D.ψ_d +
      D.L_rd ^ 2 * (D.L_rd ^ 2 - 1) * D.R_s * D.b_d)

/-- Printed degree-6 univariate polynomial $\sum_{k=0}^{6} a_k \mu^k$ from Appendix A. -/
def cruisePolyAppA (D : CruiseDiagParams) : Polynomial ℝ :=
  Polynomial.C (appACoeff0 D) + Polynomial.C (appACoeff1 D) * Polynomial.X +
  Polynomial.C (appACoeff2 D) * Polynomial.X ^ 2 + Polynomial.C (appACoeff3 D) * Polynomial.X ^ 3 +
  Polynomial.C (appACoeff4 D) * Polynomial.X ^ 4 + Polynomial.C (appACoeff5 D) * Polynomial.X ^ 5 +
  Polynomial.C (appACoeff6 D) * Polynomial.X ^ 6

/-- Exact degree-6 univariate polynomial $\sum_{k=0}^{6} a_k^{\mathrm{exact}} \mu^k$ obtained by
clearing $(\det A(\mu))^2$ in the cruise torque constraint (Section 3.1, Appendix A). -/
def cruisePolyExact (D : CruiseDiagParams) : Polynomial ℝ :=
  Polynomial.C (appACoeff0 D) + Polynomial.C (appACoeff1 D) * Polynomial.X +
  Polynomial.C (appACoeff2 D) * Polynomial.X ^ 2 + Polynomial.C (appACoeff3 D) * Polynomial.X ^ 3 +
  Polynomial.C (exactCruiseCoeff4 D) * Polynomial.X ^ 4 +
  Polynomial.C (appACoeff5 D) * Polynomial.X ^ 5 + Polynomial.C (appACoeff6 D) * Polynomial.X ^ 6

private lemma dotProduct_DJ_aux (D : CruiseDiagParams) :
    dotProduct (b2_cruise D) (D_appA *ᵥ b2_cruise D) = D.b_d ^ 2 - D.b_q ^ 2 ∧
    dotProduct (b2_cruise D) (J_appA *ᵥ ψ2_cruise D) = D.b_d * D.ψ_q - D.b_q * D.ψ_d ∧
    dotProduct (ψ2_cruise D) (D_appA *ᵥ b2_cruise D) = D.ψ_d * D.b_d - D.ψ_q * D.b_q ∧
    dotProduct (ψ2_cruise D) (D_appA *ᵥ ψ2_cruise D) = D.ψ_d ^ 2 - D.ψ_q ^ 2 ∧
    dotProduct (α_appA D) (ψ2_cruise D) + dotProduct (β_appA D) (b2_cruise D) =
      (D.R_r * (2 * D.L_δ ^ 2 * D.L_dq + 8 * D.L_dq ^ 3)) * D.ψ_d +
      (-D.R_r * (D.L_δ ^ 3 + 4 * D.L_δ * D.L_dq ^ 2) - D.R_s * D.L_δ * D.L_rd ^ 2) * D.ψ_q +
      (D.L_δ * D.L_dq * D.L_rd ^ 2) * D.b_d + (2 * D.L_dq ^ 2 * D.L_rd ^ 2) * D.b_q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [α_appA, β_appA, b2_cruise, ψ2_cruise, D_appA, J_appA, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two] <;> ring

private lemma dotProduct_M_aux (D : CruiseDiagParams) :
    dotProduct (b2_cruise D) (M1_appA D *ᵥ ψ2_cruise D) =
      D.L_rd ^ 2 * ((-4 * D.R_r * D.L_δ * D.L_dq) * D.b_d * D.ψ_d +
        (2 * D.R_r * D.L_δ ^ 2 + 2 * D.R_s) * D.b_d * D.ψ_q +
        (-8 * D.R_r * D.L_dq ^ 2) * D.b_q * D.ψ_d +
        (4 * D.R_r * D.L_δ * D.L_dq) * D.b_q * D.ψ_q) ∧
    dotProduct (b2_cruise D) (M2_appA D *ᵥ b2_cruise D) = (-D.L_dq * D.L_rd ^ 4) * D.b_d ^ 2 ∧
    dotProduct (ψ2_cruise D) (M3_appA D *ᵥ ψ2_cruise D) =
      (4 * D.R_s * D.R_r * D.L_rd ^ 2) * (D.L_δ * D.ψ_d * D.ψ_q + 2 * D.L_dq * D.ψ_q ^ 2) ∧
    dotProduct (b2_cruise D) (M4_appA D *ᵥ b2_cruise D) =
      (4 * D.R_r * D.R_s * D.L_rd ^ 2) *
        (2 * D.L_dq * D.b_d ^ 2 + D.L_δ * D.b_d * D.b_q + 4 * D.L_dq * D.b_q ^ 2) ∧
    dotProduct (b2_cruise D) (M5_appA D *ᵥ ψ2_cruise D) =
      (-8 * D.R_r * D.R_s ^ 2 * D.L_rd ^ 2) * (2 * D.b_d * D.ψ_q + D.b_q * D.ψ_d) ∧
    dotProduct (ψ2_cruise D) (M6_appA D *ᵥ ψ2_cruise D) =
      (48 * D.R_r ^ 2 * D.R_s ^ 2) *
        (D.L_dq * D.ψ_d ^ 2 - D.L_δ * D.ψ_d * D.ψ_q - D.L_dq * D.ψ_q ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [b2_cruise, ψ2_cruise, M1_appA, M2_appA, M3_appA, M4_appA, M5_appA, M6_appA,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> ring

private lemma i_cruise_num_coord (D : CruiseDiagParams) (μ : ℝ) :
    i_cruise_num D μ 0 =
      (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) * D.b_r * μ ^ 2 -
      D.L_δ * D.L_rd * (D.b_d - μ * D.ψ_q) * μ ^ 2 -
      2 * D.L_dq * D.L_rd * (D.b_q + μ * D.ψ_d) * μ ^ 2 +
      2 * D.L_rd * D.R_s * (D.b_q + μ * D.ψ_d) * μ - 4 * D.R_s ^ 2 * D.b_r ∧
    i_cruise_num D μ 1 =
      -D.L_δ * D.L_rd * D.b_r * μ ^ 2 + 2 * D.L_δ * D.R_r * (D.b_q + μ * D.ψ_d) * μ -
      4 * D.L_dq * D.R_r * (D.b_d - μ * D.ψ_q) * μ +
      D.L_rd ^ 2 * (D.b_d - μ * D.ψ_q) * μ ^ 2 - 4 * D.R_r * D.R_s * (D.b_d - μ * D.ψ_q) ∧
    i_cruise_num D μ 2 =
      2 * D.L_δ * D.R_r * (D.b_d - μ * D.ψ_q) * μ - 2 * D.L_dq * D.L_rd * D.b_r * μ ^ 2 +
      4 * D.L_dq * D.R_r * (D.b_q + μ * D.ψ_d) * μ +
      2 * D.L_rd * D.R_s * D.b_r * μ - 4 * D.R_r * D.R_s * (D.b_q + μ * D.ψ_d) :=
  ⟨rfl, rfl, rfl⟩

private lemma torque_num_eq (D : CruiseDiagParams) (μ : ℝ) :
    dotProduct (i_cruise_num D μ) (Q_τ D.toWRSMInductanceModel *ᵥ i_cruise_num D μ) +
      det_A_cruise_diag D μ * dotProduct (q_τ D.toWRSMInductanceModel) (i_cruise_num D μ) -
      D.T_p * (det_A_cruise_diag D μ) ^ 2 =
      i_cruise_num D μ 0 * (D.L_rd / 2 * i_cruise_num D μ 2) +
      i_cruise_num D μ 1 * (-D.L_dq * i_cruise_num D μ 1 + D.L_δ / 2 * i_cruise_num D μ 2) +
      i_cruise_num D μ 2 * (D.L_rd / 2 * i_cruise_num D μ 0 + D.L_δ / 2 * i_cruise_num D μ 1 +
        D.L_dq * i_cruise_num D μ 2) +
      det_A_cruise_diag D μ * (-D.ψ_q * i_cruise_num D μ 1 + D.ψ_d * i_cruise_num D μ 2) -
      D.T_p * (det_A_cruise_diag D μ) ^ 2 := by
  simp [CruiseDiagParams.toWRSMInductanceModel, WRSMInductanceModel.L_δ_def, Q_τ_apply,
    q_τ_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

/-- Polynomial numerator identity: evaluating `cruisePolyExact D` at $\mu$ equals the cleared
torque residual $\mathrm{num}_i(\mu)^\top Q_\tau \mathrm{num}_i(\mu) + (\det A(\mu))
q_\tau^\top \mathrm{num}_i(\mu) - T_p (\det A(\mu))^2$ for all $\mu \in \mathbb{R}$. -/
theorem cruisePolyExact_eval_eq (D : CruiseDiagParams) (μ : ℝ) :
    (cruisePolyExact D).eval μ =
      dotProduct (i_cruise_num D μ) (Q_τ D.toWRSMInductanceModel *ᵥ i_cruise_num D μ) +
        det_A_cruise_diag D μ * dotProduct (q_τ D.toWRSMInductanceModel) (i_cruise_num D μ) -
        D.T_p * (det_A_cruise_diag D μ) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dotProduct_DJ_aux D
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := dotProduct_M_aux D
  obtain ⟨hi0, hi1, hi2⟩ := i_cruise_num_coord D μ
  have hlhs : (cruisePolyExact D).eval μ =
      appACoeff0 D + appACoeff1 D * μ + appACoeff2 D * μ ^ 2 + appACoeff3 D * μ ^ 3 +
      exactCruiseCoeff4 D * μ ^ 4 + appACoeff5 D * μ ^ 5 + appACoeff6 D * μ ^ 6 := by
    simp [cruisePolyExact]
  rw [hlhs, torque_num_eq, exactCruiseCoeff4, appACoeff0, appACoeff1, appACoeff2, appACoeff3,
    appACoeff4, appACoeff5, appACoeff6, h1, h2, h3, h4, h5, hm1, hm2, hm3, hm4, hm5, hm6,
    ζ_cruise, det_A_cruise_diag_def, κ_cruise_def, hi0, hi1, hi2]
  ring

/-- Equivalence between the cruise torque constraint $i(\mu)^\top Q_\tau i(\mu) + q_\tau^\top i(\mu)
= T_p$ and the univariate degree-6 polynomial equation $\sum_{k=0}^{6} a_k \mu^k = 0$ whenever
$\det A(\mu) \neq 0$ (Section 3.1, Appendix A). -/
theorem cruise_cand_torque_eq_iff_poly_eval_zero (D : CruiseDiagParams) (μ : ℝ)
    (hdet : det_A_cruise_diag D μ ≠ 0) :
    torqueQuad_diag D (i_cruise_cand D μ) = D.T_p ↔ (cruisePolyExact D).eval μ = 0 := by
  have hquad : torqueQuad_diag D (i_cruise_cand D μ) - D.T_p =
      (cruisePolyExact D).eval μ / (det_A_cruise_diag D μ) ^ 2 := by
    rw [cruisePolyExact_eval_eq]
    simp only [torqueQuad_diag_def, torqueQuad_def, i_cruise_cand_def, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hdet_sq : (det_A_cruise_diag D μ) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  rw [← sub_eq_zero, hquad, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hdet_sq, fun h ↦ Or.inl h⟩

/-- Diagonal-resistance cruise parameter view induced by `P : WRSMParameters` when
$R_{\mathrm{eff}} = \mathrm{diag}(R_r, R_s, R_s)$ and $r_{\mathrm{eff}} = [b_r, b_d, b_q]^\top$
(Section 3.1, Appendix A). -/
def CruiseDiagParams.ofWRSM (P : WRSMParameters) : CruiseDiagParams where
  L_rd := P.L_rd
  L_dq := P.L_dq
  L_δ := P.toWRSMInductanceModel.L_δ
  ψ_d := P.ψ_d
  ψ_q := P.ψ_q
  R_r := R_eff P 0 0
  R_s := R_eff P 1 1
  b_r := r_eff P 0
  b_d := r_eff P 1
  b_q := r_eff P 2
  T_p := P.T_p

/-- Under isotropic diagonal effective resistance
$R_{\mathrm{eff}} = \mathrm{diag}((R_{\mathrm{eff}})_{0,0}, (R_{\mathrm{eff}})_{1,1},
(R_{\mathrm{eff}})_{1,1})$, `A_cruise P μ` agrees identically with `A_cruise_diag`
(Section 3.1, Appendix A). -/
theorem A_cruise_eq_diag (P : WRSMParameters) (R_r R_s : ℝ)
    (hReff : R_eff P = Matrix.diagonal ![R_r, R_s, R_s]) (μ : ℝ) :
    A_cruise P μ = A_cruise_diag
      { CruiseDiagParams.ofWRSM P with R_r := R_r, R_s := R_s } μ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [A_cruise_apply, A_cruise_diag_apply, CruiseDiagParams.ofWRSM, hReff, Q_τ_apply] <;> ring

/-- Exact agreement between `b_cruise P μ` and `b_cruise_diag` (Section 3.1, Appendix A). -/
theorem b_cruise_eq_diag (P : WRSMParameters) (R_r R_s : ℝ) (μ : ℝ) :
    b_cruise P μ = b_cruise_diag
      { CruiseDiagParams.ofWRSM P with R_r := R_r, R_s := R_s } μ := by
  ext a
  fin_cases a <;>
    simp [b_cruise_apply, b_cruise_diag_apply, CruiseDiagParams.ofWRSM, q_τ_apply]; ring

/-- **General WRSM-to-Appendix-A bridge**: whenever $R_{\mathrm{eff}} = \mathrm{diag}(R_r, R_s,
R_s)$ and $\det A(\mu) \neq 0$, a current vector $i \in \mathbb{R}^3$ satisfies cruise
feasibility and KKT stationarity $A(\mu) i = -b(\mu)$ for `P : WRSMParameters` if and only if
$i = i(\mu)$ and $\mu$ is a real root of `cruisePolyExact` (Section 3.1, Appendix A). -/
theorem wrsm_cruise_kkt_iff_poly_root (P : WRSMParameters) (R_r R_s : ℝ)
    (hReff : R_eff P = Matrix.diagonal ![R_r, R_s, R_s]) (μ : ℝ)
    (hdet : det_A_cruise_diag { CruiseDiagParams.ofWRSM P with R_r := R_r, R_s := R_s } μ ≠ 0)
    (i : Fin 3 → ℝ) :
    (IsCruiseFeasible P i ∧ A_cruise P μ *ᵥ i = -(b_cruise P μ)) ↔
      (i = i_cruise_cand { CruiseDiagParams.ofWRSM P with R_r := R_r, R_s := R_s } μ ∧
        (cruisePolyExact { CruiseDiagParams.ofWRSM P with R_r := R_r, R_s := R_s }).eval μ =
          0) := by
  let D : CruiseDiagParams := { CruiseDiagParams.ofWRSM P with R_r := R_r, R_s := R_s }
  rw [A_cruise_eq_diag P R_r R_s hReff μ, b_cruise_eq_diag P R_r R_s μ,
    cruise_cand_eq_iff D μ hdet i]
  constructor
  · rintro ⟨hfeas, rfl⟩
    refine ⟨rfl, (cruise_cand_torque_eq_iff_poly_eval_zero D μ hdet).mp ?_⟩
    rw [torqueQuad_diag_eq_torqueQuad P.toWRSMInductanceModel D rfl rfl rfl rfl rfl]
    exact hfeas
  · rintro ⟨rfl, hroot⟩
    refine ⟨?_, rfl⟩
    rw [isCruiseFeasible_iff,
      ← torqueQuad_diag_eq_torqueQuad P.toWRSMInductanceModel D rfl rfl rfl rfl rfl]
    exact (cruise_cand_torque_eq_iff_poly_eval_zero D μ hdet).mpr hroot

/-- **Cruise optimality root extraction**: for any global cruise minimizer `istar` of
`P : WRSMParameters` with isotropic diagonal $R_{\mathrm{eff}} = \mathrm{diag}(R_r, R_s, R_s)$,
symmetric $R, G$, and nondegenerate torque gradient, any KKT multiplier $\mu$ with
$\det A(\mu) \neq 0$ recovers `istar = i_cruise_cand D μ` as a root of `cruisePolyExact`
(Section 3.1, Appendix A). -/
theorem wrsm_cruise_optimal_poly_root (P : WRSMParameters) (R_r R_s : ℝ)
    (hR : P.R.IsSymm) (hG : P.G.IsSymm)
    (hReff : R_eff P = Matrix.diagonal ![R_r, R_s, R_s])
    {istar : Fin 3 → ℝ} (hopt : IsCruiseOptimal P istar)
    (hgrad : (2 : ℝ) • (Q_τ P.toWRSMInductanceModel *ᵥ istar) +
      q_τ P.toWRSMInductanceModel ≠ 0) :
    let D : CruiseDiagParams := { CruiseDiagParams.ofWRSM P with R_r := R_r, R_s := R_s }
    ∃ μ : ℝ, A_cruise P μ *ᵥ istar = -(b_cruise P μ) ∧
      (det_A_cruise_diag D μ ≠ 0 →
        istar = i_cruise_cand D μ ∧ (cruisePolyExact D).eval μ = 0) := by
  dsimp only
  obtain ⟨hfeas, μ, hkkt⟩ := cruise_isCruiseKKT_of_isCruiseOptimal P hR hG hopt hgrad
  refine ⟨μ, hkkt, fun hdet ↦ ?_⟩
  exact (wrsm_cruise_kkt_iff_poly_root P R_r R_s hReff μ hdet istar).mp ⟨hfeas, hkkt⟩

/-- Coefficient-by-coefficient comparison between `cruisePolyExact D` and Appendix A's printed
formula `cruisePolyAppA D`: exact equality for $k \in \{0, 1, 2, 3, 5, 6\}$ unconditionally, exact
equality for $k = 4$ when $\psi_q = 0$, and exact discrepancy at $k = 4$. -/
theorem cruisePolyAppA_coeff_eq (D : CruiseDiagParams) :
    ((cruisePolyExact D).coeff 0 = (cruisePolyAppA D).coeff 0 ∧
     (cruisePolyExact D).coeff 1 = (cruisePolyAppA D).coeff 1 ∧
     (cruisePolyExact D).coeff 2 = (cruisePolyAppA D).coeff 2 ∧
     (cruisePolyExact D).coeff 3 = (cruisePolyAppA D).coeff 3 ∧
     (cruisePolyExact D).coeff 5 = (cruisePolyAppA D).coeff 5 ∧
     (cruisePolyExact D).coeff 6 = (cruisePolyAppA D).coeff 6) ∧
    (D.ψ_q = 0 → (cruisePolyExact D).coeff 4 = (cruisePolyAppA D).coeff 4) ∧
    ((cruisePolyExact D).coeff 4 - (cruisePolyAppA D).coeff 4 =
      2 * D.ψ_q * (2 * D.L_δ * (D.L_δ ^ 2 + 4 * D.L_dq ^ 2) * D.R_r ^ 2 * D.ψ_d +
        D.L_rd ^ 2 * (D.L_rd ^ 2 - 1) * D.R_s * D.b_d)) := by
  have hc4e : (cruisePolyExact D).coeff 4 = exactCruiseCoeff4 D := by simp [cruisePolyExact]
  have hc4a : (cruisePolyAppA D).coeff 4 = appACoeff4 D := by simp [cruisePolyAppA]
  refine ⟨⟨by simp [cruisePolyExact, cruisePolyAppA], by simp [cruisePolyExact, cruisePolyAppA],
    by simp [cruisePolyExact, cruisePolyAppA], by simp [cruisePolyExact, cruisePolyAppA],
    by simp [cruisePolyExact, cruisePolyAppA], by simp [cruisePolyExact, cruisePolyAppA]⟩,
    fun hψq ↦ by rw [hc4e, hc4a, exactCruiseCoeff4, hψq]; ring,
    by rw [hc4e, hc4a, exactCruiseCoeff4]; ring⟩

/-! ### Verified Counterexample for Appendix A $a_4$ when $\psi_q \neq 0$ -/

/-- Concrete diagonal-resistance parameters with $\psi_q = 14 \neq 0$, $L_{rd} = 2$, $L_{dq} = 0$,
$L_\delta = 1$, $\psi_d = 9$, $R_r = R_s = 2$, $b_r = b_d = b_q = 0$, $T_p = 58 > 0$, for which
$\mu^\star = -1$ gives global Cruise optimal KKT current $i(-1) = [1, -3, 2]^\top$ with
$\det A(-1) = 44$. -/
def appACounterexampleDiag : CruiseDiagParams where
  L_rd := 2; L_dq := 0; L_δ := 1; ψ_d := 9; ψ_q := 14
  R_r := 2; R_s := 2; b_r := 0; b_d := 0; b_q := 0; T_p := 58

/-- Physical `WRSMParameters` instance ($R = 2 I_3 \succ 0$, $G = 0 \succeq 0$, $\omega = 1$,
$L_r = 3$, $L_d = 2$, $L_q = 1$, $L_{rd} = 2$, $\psi_d = 9$, $\psi_q = 14$, $T_p = 58 > 0$)
realizing `appACounterexampleDiag`. -/
def appACounterexampleWRSM : WRSMParameters where
  L_r := 3; L_d := 2; L_q := 1; L_rd := 2; L_dq := 0
  ψ_r := 0; ψ_d := 9; ψ_q := 14
  R := Matrix.diagonal ![2, 2, 2]; G := 0; ω := 1
  i_r_rated := 10; i_s_rated := 10; v_max := 20; T_p := 58

/-- Concrete counterexample showing that when $\psi_q \neq 0$, Appendix A's printed polynomial
`cruisePolyAppA` fails to vanish at the globally optimal cruise KKT multiplier $\mu^\star = -1$
where `cruisePolyExact` vanishes: at $\mu^\star = -1$, $i(-1) = [1, -3, 2]^\top$ is the global
minimizer of the cruise problem on `appACounterexampleWRSM` (with $T_p = 58 > 0$, $i_r = 1 > 0$,
and $\det A(-1) = 44 \neq 0$), `cruisePolyExact` evaluates to $0$, and `cruisePolyAppA` evaluates
to $-2016 \neq 0$. -/
theorem appA_a4_counterexample :
    appACounterexampleDiag.ψ_q ≠ 0 ∧
    0 < appACounterexampleDiag.T_p ∧
    det_A_cruise_diag appACounterexampleDiag (-1) ≠ 0 ∧
    IsCruiseOptimal appACounterexampleWRSM (i_cruise_cand appACounterexampleDiag (-1)) ∧
    IsCruiseKKT appACounterexampleWRSM (i_cruise_cand appACounterexampleDiag (-1)) ∧
    torqueQuad_diag appACounterexampleDiag (i_cruise_cand appACounterexampleDiag (-1)) =
      appACounterexampleDiag.T_p ∧
    (cruisePolyExact appACounterexampleDiag).eval (-1) = 0 ∧
    (cruisePolyAppA appACounterexampleDiag).eval (-1) ≠ 0 := by
  have hdet : det_A_cruise_diag appACounterexampleDiag (-1) = 44 := by
    norm_num [det_A_cruise_diag_def, κ_cruise_def, appACounterexampleDiag]
  have hcand : i_cruise_cand appACounterexampleDiag (-1) = ![1, -3, 2] := by
    ext a; rw [i_cruise_cand_def, hdet]
    fin_cases a <;> norm_num [i_cruise_num_def, appACounterexampleDiag]
  have hfeas :
      IsCruiseFeasible appACounterexampleWRSM (i_cruise_cand appACounterexampleDiag (-1)) := by
    rw [isCruiseFeasible_iff, hcand]
    norm_num [torqueQuad_def, appACounterexampleWRSM, WRSMInductanceModel.L_δ_def,
      dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hopt :
      IsCruiseOptimal appACounterexampleWRSM (i_cruise_cand appACounterexampleDiag (-1)) := by
    rw [isCruiseOptimal_iff_quadLoss]
    refine ⟨hfeas, fun x hx ↦ ?_⟩
    rw [isCruiseFeasible_iff] at hx
    rw [hcand]
    have hx_t : 2 * x 0 * x 2 + x 1 * x 2 - 14 * x 1 + 9 * x 2 = 58 := by
      simp only [torqueQuad_def, appACounterexampleWRSM, WRSMInductanceModel.L_δ_def,
        dotProduct, Matrix.mulVec, Fin.sum_univ_three, Q_τ_apply, q_τ_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hx
      linarith
    have hloss_eval : ∀ v : Fin 3 → ℝ,
        dotProduct v (R_eff appACounterexampleWRSM *ᵥ v) +
          dotProduct (r_eff appACounterexampleWRSM) v =
        2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 := by
      intro v
      simp [R_eff_def, r_eff_def, appACounterexampleWRSM, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three]
      ring
    rw [hloss_eval x, hloss_eval ![1, -3, 2]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hsos :
        0 ≤ (x 0 - 1 - (x 2 - 2)) ^ 2 + (x 0 - 1) ^ 2 +
          2 * (x 1 + 3 - (x 2 - 2) / 4) ^ 2 + 7 / 8 * (x 2 - 2) ^ 2 := by positivity
    linarith [hx_t, hsos]
  have hkkt : IsCruiseKKT appACounterexampleWRSM (i_cruise_cand appACounterexampleDiag (-1)) := by
    refine ⟨hfeas, -1, ?_⟩; rw [hcand]; ext a
    fin_cases a <;>
      norm_num [A_cruise_def, b_cruise_def, R_eff_def, r_eff_def, appACounterexampleWRSM,
        WRSMInductanceModel.L_δ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have htorq : torqueQuad_diag appACounterexampleDiag (i_cruise_cand appACounterexampleDiag (-1)) =
      appACounterexampleDiag.T_p := by
    rw [hcand]
    norm_num [torqueQuad_diag_def, torqueQuad_def, appACounterexampleDiag,
      CruiseDiagParams.toWRSMInductanceModel, WRSMInductanceModel.L_δ_def,
      dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hexact : (cruisePolyExact appACounterexampleDiag).eval (-1) = 0 :=
    (cruise_cand_torque_eq_iff_poly_eval_zero appACounterexampleDiag (-1)
      (by rw [hdet]; norm_num)).mp htorq
  have happA : (cruisePolyAppA appACounterexampleDiag).eval (-1) = -2016 := by
    have hdiff : (cruisePolyExact appACounterexampleDiag).eval (-1) -
        (cruisePolyAppA appACounterexampleDiag).eval (-1) = 2016 := by
      simp only [cruisePolyExact, cruisePolyAppA, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      norm_num [exactCruiseCoeff4, appACounterexampleDiag]
    linarith
  refine ⟨by norm_num [appACounterexampleDiag], by norm_num [appACounterexampleDiag],
    by rw [hdet]; norm_num, hopt, hkkt, htorq, hexact, ?_⟩
  rw [happA]; norm_num

end Papers.arxiv_2604_17165
