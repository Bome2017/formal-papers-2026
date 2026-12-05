module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, Nejib Brahmia, Tarek
   Fajraoui, Fehmi Mabrouk, "Operator-Norm Transfer and Cohomological Rigidity for Quaternionic
   Quasi-Lie Structures with Application to Sliding Mode $\beta$-Exponential Stability",
   arXiv:2605.28385, https://arxiv.org/abs/2605.28385. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28385.StabilityAndErrata
public import Papers.arxiv_2605_28385.TestBracketWitness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reduced-State Projection, Forward Invariance, and Worked Test-System Assembly

This module formalizes Section 3.5 (`def:reduced_state`, `lem:xr_at_Tstar`, `prop:forward_inv`,
`eq:R_general`–`eq:Lambda_def`), the formal counterexample and sharp repair for Source Erratum 5,
and the end-to-end worked test-system assembly (`sec:sim`) of Athmouni, Brahmia, Fajraoui, and
Mabrouk (`arXiv:2605.28385`) under standard Lean axioms:

- **Reduced-state projection (`def:reduced_state`)**: `reducedState`, `C_mulVec_reducedState`,
  `reducedState_add_proj`, and `reducedState_eq_self_of_C_mulVec_eq_zero`.
- **Erratum 5 & switching-instant bound (`lem:xr_at_Tstar`)**: `not_forall_xr_at_Tstar_le_M0`
  (explicit counterexample showing $\|x_r(T^*)\| > M_0$ is possible when $C x(0) \neq 0$ even
  with $s(0) = 0$) and `xr_at_Tstar_sharp_bound` (sharp reaching-instant bound recovering
  $\|x_r(T^*)\| \le M_0$ when $C x(0) = 0$ and $(1 + c_B c_G c_C) T^* \Lambda \le \epsilon_0$).
- **Forward invariance (`prop:forward_inv`)**: `LambdaVal`, `closedLoop_state_rhs_le_LambdaVal`
  (connecting `LambdaVal` directly to the closed-loop state derivative under `slidingControlLaw`),
  `condNumber`, `forwardInvRadius`, `phase1_reaching_invariance` (first-exit-time MVT proof),
  `phase2_forward_inv_general`, `phase2_forward_inv_identity`, `forwardInvRadius_le_M0_iff`, and
  the trajectory ODE forward-invariance theorems `phase2_ode_forward_inv_general` and
  `phase2_ode_forward_inv_identity` (proved via first-exit-time contradiction on $[T^*, T]$).
- **Joint intended-domain test-system theorems (`sec:sim`)**: `testSystem_sliding_reaching`
  (verifying `IsAlignedGain`, `IsPosDefGain testK`, and `sliding_mode_control_reaching` on the
  worked test system), `testSystem_end_to_end_stability` (deducing both the KYB Lyapunov decay
  bound and $\|x_r(t)\| < \sqrt{2} M_0 \le \varepsilon^*$ on $[0, T]$ from $\|x_r(0)\| \le M_0$
  and the admissibility-ball ODE on $\overline{B}_{5/16}(0)$ with $M_0 = \tfrac{1}{10}$,
  $\varepsilon^* = \tfrac{5}{16}$, $\rho_\delta^{\mathrm{eff}} = \tfrac{1}{16}$,
  $\mu_Y = \tfrac{1}{32}$, $\beta^* = \tfrac{9}{5}$, and $C_\infty = \tfrac{125}{8192}$), and
  `testSystem_end_to_end_stability_witness` (instantiating it on a nonzero decaying trajectory).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2605_28385

/-! ### Section 3.5: Reduced State on the Sliding Surface (`def:reduced_state`) -/

section ReducedStateProjection

/-- Reduced state $x_r := x - B G^{-1} (C x)$ (`def:reduced_state`, `eq:xr_def`), projecting
$x \in \mathbb{H}^n$ onto $\ker(C)$ along $\mathrm{Im}(B)$. -/
noncomputable def reducedState {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (G : Matrix m m ℍ) (hG : IsUnit G)
    (x : QuatVec n) : QuatVec n :=
  x - WithLp.toLp 2 (B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (C *ᵥ x.ofLp)))

theorem reducedState_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (G : Matrix m m ℍ) (hG : IsUnit G)
    (x : QuatVec n) :
    reducedState B C G hG x =
      x - WithLp.toLp 2 (B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (C *ᵥ x.ofLp))) :=
  rfl

/-- Exact kernel property $C x_r = 0$ for $G = C B$ (`def:reduced_state`). -/
theorem C_mulVec_reducedState {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hG : IsUnit (C * B)) (x : QuatVec n) :
    C *ᵥ (reducedState B C (C * B) hG x).ofLp = 0 := by
  have hCB_inv : (C * B) * (↑hG.unit⁻¹ : Matrix m m ℍ) = 1 := by
    have hmul : (↑hG.unit : Matrix m m ℍ) * (↑hG.unit⁻¹ : Matrix m m ℍ) = 1 := by
      exact_mod_cast hG.unit.mul_inv
    rw [hG.unit_spec] at hmul
    exact hmul
  rw [reducedState_def]
  have hsub : (x - WithLp.toLp 2
      (B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (C *ᵥ x.ofLp)))).ofLp =
      x.ofLp - B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (C *ᵥ x.ofLp)) := rfl
  rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCB_inv,
    Matrix.one_mulVec, sub_self]

/-- Direct-sum decomposition $x = x_r + B G^{-1} C x$ (`eq:xr_def`). -/
theorem reducedState_add_proj {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (G : Matrix m m ℍ) (hG : IsUnit G)
    (x : QuatVec n) :
    reducedState B C G hG x +
        WithLp.toLp 2 (B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (C *ᵥ x.ofLp))) = x := by
  rw [reducedState_def]
  abel

/-- On $\ker(C)$ ($C x = 0$), the reduced state satisfies $x_r = x$. -/
theorem reducedState_eq_self_of_C_mulVec_eq_zero {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (G : Matrix m m ℍ) (hG : IsUnit G)
    {x : QuatVec n} (hx : C *ᵥ x.ofLp = 0) :
    reducedState B C G hG x = x := by
  rw [reducedState_def, hx, Matrix.mulVec_zero, Matrix.mulVec_zero]
  simp [sub_zero]

/-- On $x \in \ker(C)$, the sliding variable identity $s(t) = 0$ with $s(0) = 0$ yields
$C x(t) = C x(0) + I(t)$ and hence $x(t) - x_r(t) = B G^{-1} (C x(0) + I(t))$. -/
theorem state_sub_reducedState_of_sliding_zero {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (G : Matrix m m ℍ) (hG : IsUnit G)
    {x0 xt : QuatVec n} {It : QuatVec m}
    (hs : WithLp.toLp 2 (C *ᵥ xt.ofLp) - WithLp.toLp 2 (C *ᵥ x0.ofLp) - It = 0) :
    xt - reducedState B C G hG xt =
      WithLp.toLp 2 (B *ᵥ ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ
        (C *ᵥ x0.ofLp + It.ofLp))) := by
  have hCx : C *ᵥ xt.ofLp = C *ᵥ x0.ofLp + It.ofLp := by
    have hs1 : WithLp.toLp 2 (C *ᵥ xt.ofLp) = WithLp.toLp 2 (C *ᵥ x0.ofLp) + It := by
      rw [← sub_eq_zero]
      simpa only [sub_add_eq_sub_sub_swap, add_comm] using hs
    exact congrArg WithLp.ofLp hs1
  rw [reducedState_def, sub_sub_cancel, hCx]

end ReducedStateProjection

/-! ### Source Erratum 5 & Switching-Instant Bound (`lem:xr_at_Tstar`) -/

section SwitchingInstantBound

/-- **Source Erratum 5 Counterexample** (`lem:xr_at_Tstar`):
When $C x(0) \neq 0$, the integral sliding condition $s(0) = 0$ leaves $C x(0)$ uncancelled in
$\sigma(x(T^*)) = C x(T^*) = C x(0) + \int_0^{T^*} C(\mathcal{L} + D w)\,d\tau$, even when
$s(t) = 0$ identically, $T^* = 0$, and $\mathcal{L} \equiv 0$, $D = 0$.
On $\mathbb{H}^2$ with $m = 1$, $B = \begin{pmatrix} 1 \\ 2 \end{pmatrix}$,
$C = \begin{pmatrix} 1 & 0 \end{pmatrix}$ ($G = C B = 1$), $x(0) = (1, 0)$, $\epsilon_0 = 1/2$,
$M_0 = \|x(0)\| + \epsilon_0 = 3/2$, we have $\|x(0)\| \le M_0 - \epsilon_0$ and $s(0) = 0$,
yet $x_r(0) = (0, -2)$ has $\|x_r(0)\| = 2 > 3/2 = M_0$. -/
theorem not_forall_xr_at_Tstar_le_M0 :
    ¬ (∀ (B : Matrix (Fin 2) (Fin 1) ℍ) (C : Matrix (Fin 1) (Fin 2) ℍ)
        (hG : IsUnit (C * B)) (x0 : QuatVec (Fin 2)) (ε₀ M₀ : ℝ),
        HasFullColumnRank B → HasFullRowRank C → IsAlignedGain (C * B) (1 / 2) →
        0 < ε₀ → ‖x0‖ + ε₀ ≤ M₀ → ‖reducedState B C (C * B) hG x0‖ ≤ M₀) := by
  intro hall
  let B : Matrix (Fin 2) (Fin 1) ℍ := Matrix.of ![![1], ![2]]
  let C : Matrix (Fin 1) (Fin 2) ℍ := Matrix.of ![![1, 0]]
  have hCB : C * B = (1 : Matrix (Fin 1) (Fin 1) ℍ) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    fin_cases j
    simp [B, C, Matrix.mul_apply]
  have hB_rank : HasFullColumnRank B := by
    rw [hasFullColumnRank_def]
    intro u₁ u₂ hu
    have h1 : C *ᵥ (B *ᵥ u₁) = C *ᵥ (B *ᵥ u₂) := congrArg C.mulVec hu
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
  have hC_rank : HasFullRowRank C := by
    rw [hasFullRowRank_def]
    intro y
    refine ⟨B *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
  have hAlign : IsAlignedGain (C * B) (1 / 2) := by
    rw [isAlignedGain_def, hCB, Matrix.conjTranspose_one, Matrix.mul_one]
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    rw [Matrix.one_mulVec]
    have hinner : (star x ⬝ᵥ x).re = ‖(WithLp.toLp 2 x : QuatVec (Fin 1))‖ ^ 2 := by
      rw [← quatInner_eq_re_star_dotProduct (WithLp.toLp 2 x) (WithLp.toLp 2 x), quatInner_self]
    have hne : (WithLp.toLp 2 x : QuatVec (Fin 1)) ≠ 0 := fun h0 ↦
      hx (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)
    have hpos : 0 < ‖(WithLp.toLp 2 x : QuatVec (Fin 1))‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  have hG : IsUnit (C * B) := hCB ▸ isUnit_one
  have hGinv : (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) = 1 := by
    have hmul : (↑hG.unit : Matrix (Fin 1) (Fin 1) ℍ) *
        (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) = 1 := by
      exact_mod_cast hG.unit.mul_inv
    rw [hG.unit_spec] at hmul
    exact (one_mul _).symm.trans ((congrFun (congrArg HMul.hMul hCB) _).symm.trans hmul)
  let x0 : QuatVec (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx0_norm : ‖x0‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [x0]
  have hle := hall B C hG x0 (1 / 2) (3 / 2) hB_rank hC_rank hAlign
    (by norm_num) (by rw [hx0_norm]; norm_num)
  have hxr : reducedState B C (C * B) hG x0 = WithLp.toLp 2 ![(0 : ℍ), (-2 : ℍ)] := by
    ext i : 1
    fin_cases i
    · rw [reducedState_def, hGinv]
      simp [x0, B, C, dotProduct]
    · rw [reducedState_def, hGinv]
      simp [x0, B, C, dotProduct]
  rw [hxr, PiLp.norm_eq_of_L2] at hle
  have hnorm_xr : √(∑ i : Fin 2, ‖(![(0 : ℍ), (-2 : ℍ)] : Fin 2 → ℍ) i‖ ^ 2) = 2 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have h2 : (‖(-2 : ℍ)‖ : ℝ) = 2 := by
      rw [norm_neg]
      have h1 : (2 : ℍ) = ((2 : ℝ) : ℍ) := by norm_cast
      rw [h1, Quaternion.norm_coe]
      norm_num
    rw [h2]
    exact Real.sqrt_sq (by norm_num)
  have hle' : √(∑ i : Fin 2, ‖(![(0 : ℍ), (-2 : ℍ)] : Fin 2 → ℍ) i‖ ^ 2) ≤ 3 / 2 := hle
  rw [hnorm_xr] at hle'
  norm_num at hle'

/-- Sharp switching-instant bound (`lem:xr_at_Tstar`):
at the reaching instant $T^*$ where $s(T^*) = 0$, the reduced state satisfies
$\|x_r(T^*)\| \le \|x(T^*)\| + c_B c_G \|C x(0) + I(T^*)\|$.
In particular, when $C x(0) = 0$, $\|I(T^*)\| \le c_C T^* \Lambda$,
$\|x(T^*)\| \le M_0 - \epsilon_0$, and $c_B c_G c_C T^* \Lambda \le \epsilon_0$, we obtain
$\|x_r(T^*)\| \le M_0$. -/
theorem xr_at_Tstar_sharp_bound {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hG : IsUnit (C * B))
    {cB cG : ℝ} (hcB : opNormPhi B ≤ cB)
    (hcG : opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) ≤ cG)
    {x0 xt : QuatVec n} {It : QuatVec m}
    (hs : WithLp.toLp 2 (C *ᵥ xt.ofLp) - WithLp.toLp 2 (C *ᵥ x0.ofLp) - It = 0) :
    ‖reducedState B C (C * B) hG xt‖ ≤
      ‖xt‖ + cB * cG * ‖WithLp.toLp 2 (C *ᵥ x0.ofLp) + It‖ := by
  have hcB_nn : 0 ≤ cB := (opNormPhi_nonneg B).trans hcB
  have hsub := state_sub_reducedState_of_sliding_zero B C (C * B) hG hs
  let v : QuatVec m := WithLp.toLp 2
    ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (C *ᵥ x0.ofLp + It.ofLp))
  have hxr_eq : reducedState B C (C * B) hG xt = xt - WithLp.toLp 2 (B *ᵥ v.ofLp) := by
    calc reducedState B C (C * B) hG xt
        = xt - (xt - reducedState B C (C * B) hG xt) := by abel
      _ = xt - WithLp.toLp 2 (B *ᵥ v.ofLp) := by rw [hsub]
  have hproj_norm : ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ≤
      cB * cG * ‖WithLp.toLp 2 (C *ᵥ x0.ofLp) + It‖ := by
    have h1 : ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ≤ cB * ‖v‖ :=
      (norm_mulVec_le_opNormPhi B v).trans (mul_le_mul_of_nonneg_right hcB (norm_nonneg v))
    have h2 : ‖v‖ ≤ cG * ‖WithLp.toLp 2 (C *ᵥ x0.ofLp) + It‖ := by
      have hv_eq : v = WithLp.toLp 2
          ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (WithLp.toLp 2 (C *ᵥ x0.ofLp) + It).ofLp) := rfl
      rw [hv_eq]
      exact (norm_mulVec_le_opNormPhi _ _).trans (mul_le_mul_of_nonneg_right hcG (norm_nonneg _))
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hcB_nn)).trans_eq (by ring)
  rw [hxr_eq]
  exact (norm_sub_le _ _).trans (add_le_add_right hproj_norm ‖xt‖)

/-- Repaired Lemma `lem:xr_at_Tstar`: under $C x(0) = 0$ and the peaking / integral margin
bounds $\|x(T^*)\| \le M_0 - \epsilon_0$ and $c_B c_G \|I(T^*)\| \le \epsilon_0$,
the reduced state at the reaching instant satisfies $\|x_r(T^*)\| \le M_0$. -/
theorem norm_xr_at_Tstar_le_of_kerC {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hG : IsUnit (C * B))
    {cB cG M₀ ε₀ : ℝ} (hcB : opNormPhi B ≤ cB)
    (hcG : opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) ≤ cG)
    {x0 xt : QuatVec n} {It : QuatVec m}
    (hx0 : C *ᵥ x0.ofLp = 0)
    (hs : WithLp.toLp 2 (C *ᵥ xt.ofLp) - WithLp.toLp 2 (C *ᵥ x0.ofLp) - It = 0)
    (hxt : ‖xt‖ ≤ M₀ - ε₀) (hI : cB * cG * ‖It‖ ≤ ε₀) :
    ‖reducedState B C (C * B) hG xt‖ ≤ M₀ := by
  have h1 := xr_at_Tstar_sharp_bound B C hG hcB hcG hs
  have hsum : WithLp.toLp 2 (C *ᵥ x0.ofLp) + It = It := by
    rw [hx0]
    ext i : 1
    simp
  rw [hsum] at h1
  linarith

end SwitchingInstantBound

/-! ### Section 3.5: Forward Invariance (`prop:forward_inv`) -/

section ForwardInvariance

/-- Reaching-phase trajectory derivative bound $\Lambda(M_0)$ (`eq:Lambda_def`):
$\Lambda(M_0) := L_{\mathcal{L}} M_0 + \bar\delta_{\max}(M_0) +
c_B [c_{B^+}(\bar\delta_{\max}(M_0) + R_{\max}(M_0)) + c_G(\eta + \|K\|_{\mathrm{op}} M_0)] +
c_D w_{\max}$. -/
def LambdaVal (L_L deltabarMaxVal cB cBp RmaxVal cG η cK M₀ cD wmax : ℝ) : ℝ :=
  L_L * M₀ + deltabarMaxVal +
    cB * (cBp * (deltabarMaxVal + RmaxVal) + cG * (η + cK * M₀)) + cD * wmax

theorem LambdaVal_def (L_L deltabarMaxVal cB cBp RmaxVal cG η cK M₀ cD wmax : ℝ) :
    LambdaVal L_L deltabarMaxVal cB cBp RmaxVal cG η cK M₀ cD wmax =
      L_L * M₀ + deltabarMaxVal +
        cB * (cBp * (deltabarMaxVal + RmaxVal) + cG * (η + cK * M₀)) + cD * wmax :=
  rfl

/-- Closed-loop state derivative bound (`prop:forward_inv` Phase 1, `eq:Lambda_def`):
on $\overline{B}_{M_0}$, the closed-loop system right-hand side
$\mathcal{L}_{\mathrm{nom}}(x, t) + \delta(x, t) + B u(x, s, t) + D w(t)$ under the
cohomological sliding-mode control law `slidingControlLaw` satisfies
$\|\dot{x}\| \le \Lambda(M_0)$ whenever $\|\mathcal{L}_{\mathrm{nom}}\| \le L_{\mathcal{L}} M_0$,
$\|\delta\| \le \bar{\delta}_{\max}$, $\|R_0\| \le R_{\max}$, $\|s\| \le M_0$, and
$\|w\| \le w_{\max}$. -/
theorem closedLoop_state_rhs_le_LambdaVal {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (D : Matrix n p ℍ) (K : Matrix m m ℍ)
    (hG : IsUnit (C * B))
    (L : QuatVec n → QuatVec n → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    {L_L deltabarMaxVal cB RmaxVal cG η cK M₀ cD wmax : ℝ}
    (hcB : opNormPhi B ≤ cB)
    (hcG : opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) ≤ cG)
    (hcK : opNormPhi K ≤ cK) (hcD : opNormPhi D ≤ cD)
    (hη : 0 ≤ η)
    {Lnom x : QuatVec n} {s : QuatVec m} {w : QuatVec p} {t : ℝ}
    (hLnom : ‖Lnom‖ ≤ L_L * M₀)
    (hδ : ‖deltaProj B (fun a b _ ↦ L a b) ξStar x t‖ ≤ deltabarMaxVal)
    (hR0 : ‖quatProj B (let ξ := ξStar (x, t);
        jacobiator L x (x + ξ.1) (x + ξ.2) - dω₀ x (x + ξ.1) (x + ξ.2))‖ ≤ RmaxVal)
    (hs : ‖s‖ ≤ M₀) (hw : ‖w‖ ≤ wmax) :
    let δ := deltaProj B (fun a b _ ↦ L a b) ξStar x t
    let u := slidingControlLaw B C hG dω₀ ξStar K η x s t
    ‖Lnom + δ + WithLp.toLp 2 (B *ᵥ u.ofLp) + WithLp.toLp 2 (D *ᵥ w.ofLp)‖ ≤
      LambdaVal L_L deltabarMaxVal cB (cBplus B) RmaxVal cG η cK M₀ cD wmax := by
  classical
  dsimp only
  let δ := deltaProj B (fun a b _ ↦ L a b) ξStar x t
  let u := slidingControlLaw B C hG dω₀ ξStar K η x s t
  let R₀ := fun a b c ↦ jacobiator L a b c - dω₀ a b c
  have hcB_nn : 0 ≤ cB := (opNormPhi_nonneg B).trans hcB
  have hcG_nn : 0 ≤ cG := (opNormPhi_nonneg _).trans hcG
  have hcK_nn : 0 ≤ cK := (opNormPhi_nonneg K).trans hcK
  have hcD_nn : 0 ≤ cD := (opNormPhi_nonneg D).trans hcD
  have hcBp_nn : 0 ≤ cBplus B := norm_nonneg _
  have hcohom : ‖cohomFeedforward B dω₀ ξStar x t‖ ≤ cBplus B * (deltabarMaxVal + RmaxVal) := by
    have hsplit : quatProj B (dω₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)) =
        δ - quatProj B (R₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)) := by
      have hdecomp := deltaProj_eq_proj_domega_add_proj_R0 B L dω₀ ξStar x t
      dsimp only at hdecomp
      exact eq_sub_of_add_eq hdecomp.symm
    have hproj_le : ‖quatProj B (dω₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2))‖ ≤
        deltabarMaxVal + RmaxVal := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add hδ hR0)
    rw [cohomFeedforward_def, (phiVec m).symm.norm_map]
    let Lpinv : EuclideanSpace ℝ (Fin 4 × n) →L[ℝ] EuclideanSpace ℝ (Fin 4 × m) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (realPseudoInv B)
    have hcBp_eq : cBplus B = ‖Lpinv‖ := rfl
    have hnorm : ‖WithLp.toLp 2 (realPseudoInv B *ᵥ
        (phiVec n (quatProj B (dω₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)))).ofLp)‖ ≤
        cBplus B *
          ‖phiVec n (quatProj B (dω₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)))‖ := by
      rw [hcBp_eq]
      exact Lpinv.le_opNorm
        (phiVec n (quatProj B (dω₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2))))
    rw [(phiVec n).norm_map] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left hproj_le hcBp_nn)
  have hu_le : ‖u‖ ≤ cBplus B * (deltabarMaxVal + RmaxVal) + cG * (η + cK * M₀) := by
    change ‖slidingControlLaw B C hG dω₀ ξStar K η x s t‖ ≤ _
    rw [slidingControlLaw_def]
    have hterm2 : ‖WithLp.toLp 2 ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ
        (η • (quatSgn s).ofLp + K *ᵥ s.ofLp))‖ ≤ cG * (η + cK * M₀) := by
      have hvec : ‖(WithLp.toLp 2 (η • (quatSgn s).ofLp + K *ᵥ s.ofLp) : QuatVec m)‖ ≤
          η + cK * M₀ := by
        have hsplit : (WithLp.toLp 2 (η • (quatSgn s).ofLp + K *ᵥ s.ofLp) : QuatVec m) =
            η • quatSgn s + WithLp.toLp 2 (K *ᵥ s.ofLp) := rfl
        rw [hsplit]
        have h1 : ‖η • quatSgn s‖ ≤ η := by
          rw [norm_smul, Real.norm_of_nonneg hη]
          exact (mul_le_mul_of_nonneg_left (norm_quatSgn_le_one s) hη).trans_eq (mul_one η)
        have h2 : ‖WithLp.toLp 2 (K *ᵥ s.ofLp)‖ ≤ cK * M₀ :=
          (norm_mulVec_le_opNormPhi K s).trans (mul_le_mul hcK hs (norm_nonneg s) hcK_nn)
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      exact (norm_mulVec_le_opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ)
          (WithLp.toLp 2 (η • (quatSgn s).ofLp + K *ᵥ s.ofLp))).trans
        (mul_le_mul hcG hvec (norm_nonneg _) hcG_nn)
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hcohom hterm2)
  have hBu : ‖WithLp.toLp 2 (B *ᵥ u.ofLp)‖ ≤
      cB * (cBplus B * (deltabarMaxVal + RmaxVal) + cG * (η + cK * M₀)) :=
    (norm_mulVec_le_opNormPhi B u).trans (mul_le_mul hcB hu_le (norm_nonneg u) hcB_nn)
  have hDw : ‖WithLp.toLp 2 (D *ᵥ w.ofLp)‖ ≤ cD * wmax :=
    (norm_mulVec_le_opNormPhi D w).trans (mul_le_mul hcD hw (norm_nonneg w) hcD_nn)
  rw [LambdaVal_def]
  have h1 := norm_add_le (Lnom + δ + WithLp.toLp 2 (B *ᵥ u.ofLp)) (WithLp.toLp 2 (D *ᵥ w.ofLp))
  have h2 := norm_add_le (Lnom + δ) (WithLp.toLp 2 (B *ᵥ u.ofLp))
  have h3 := norm_add_le Lnom δ
  linarith

/-- Condition number $\kappa(P) := \lambda_{\max}(P) / \lambda_{\min}(P)$
(`eq:R_general`). -/
noncomputable def condNumber (lmax lmin : ℝ) : ℝ :=
  lmax / lmin

theorem condNumber_def (lmax lmin : ℝ) : condNumber lmax lmin = lmax / lmin :=
  rfl

/-- General Phase 2 forward-invariance radius (`eq:R_general`):
$R := \sqrt{\kappa(P^*) M_0^2 + C_\infty(\mu^*) / (\lambda_{\min}(P^*) \beta^*)}$. -/
noncomputable def forwardInvRadius (lmax lmin M₀ Cinf βStar : ℝ) : ℝ :=
  Real.sqrt (condNumber lmax lmin * M₀ ^ 2 + Cinf / (lmin * βStar))

theorem forwardInvRadius_def (lmax lmin M₀ Cinf βStar : ℝ) :
    forwardInvRadius lmax lmin M₀ Cinf βStar =
      Real.sqrt (condNumber lmax lmin * M₀ ^ 2 + Cinf / (lmin * βStar)) :=
  rfl

/-- Phase 1 reaching-phase invariance (`prop:forward_inv` Phase 1):
if $\|x(0)\| \le M_0 - \epsilon_0$ with $\epsilon_0 > 0$, $T^*_{\max} \Lambda < \epsilon_0$,
and $\|\dot{x}(t)\| \le \Lambda$ while $\|x(t)\| \le M_0$ on $[0, T^*_{\max}]$, then
$\|x(t)\| < M_0$ for all $t \in [0, T^*_{\max}]$. Proved by a first-exit-time contradiction
using the mean-value inequality on the continuous norm $t \mapsto \|x(t)\|$. -/
theorem phase1_reaching_invariance {n : Type*} [Fintype n]
    (x : ℝ → QuatVec n) {M₀ ε₀ Tmax Λ : ℝ}
    (hε₀ : 0 < ε₀) (hΛ : 0 ≤ Λ)
    (hx0 : ‖x 0‖ ≤ M₀ - ε₀)
    (hpeak : Tmax * Λ < ε₀)
    (hcont : ContinuousOn x (Set.Icc 0 Tmax))
    (hderiv : ∀ t ∈ Set.Icc 0 Tmax, (∀ s ∈ Set.Icc 0 t, ‖x s‖ ≤ M₀) →
      ∃ xdot : QuatVec n, HasDerivAt x xdot t ∧ ‖xdot‖ ≤ Λ) :
    ∀ t ∈ Set.Icc 0 Tmax, ‖x t‖ < M₀ := by
  by_contra hfail
  push Not at hfail
  let S : Set ℝ := {t ∈ Set.Icc 0 Tmax | M₀ ≤ ‖x t‖}
  have hS_ne : S.Nonempty := by
    obtain ⟨t₀, ht₀, hge⟩ := hfail
    exact ⟨t₀, ht₀, hge⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let τ : ℝ := sInf S
  have hτ_ge0 : 0 ≤ τ := le_csInf hS_ne fun t ht ↦ ht.1.1
  have hτ_leT : τ ≤ Tmax := csInf_le hS_bdd hS_ne.some_mem |>.trans hS_ne.some_mem.1.2
  have hτ_mem : τ ∈ S := by
    have hcl : ContinuousOn (fun t ↦ ‖x t‖) (Set.Icc 0 Tmax) :=
      continuous_norm.comp_continuousOn hcont
    have hex : IsClosed S := by
      have hpre := hcl.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := M₀))
      have hset : S = Set.Icc 0 Tmax ∩ (fun t ↦ ‖x t‖) ⁻¹' Set.Ici M₀ := by
        ext t; simp [S]
      rwa [hset]
    exact hex.csInf_mem hS_ne hS_bdd
  have hτ_norm : M₀ ≤ ‖x τ‖ := hτ_mem.2
  have hτ_pos : 0 < τ := by
    rcases eq_or_lt_of_le hτ_ge0 with h0 | hpos
    · rw [← h0] at hτ_norm
      linarith
    · exact hpos
  have hlt_before : ∀ s ∈ Set.Ico 0 τ, ‖x s‖ < M₀ := by
    intro s hs
    by_contra hge
    push Not at hge
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτ_leT⟩, hge⟩
    have hle := csInf_le hS_bdd hs_mem
    linarith [hs.2]
  have hle_on : ∀ s ∈ Set.Icc 0 τ, ‖x s‖ ≤ M₀ := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hcont_τ : ContinuousWithinAt (fun t ↦ ‖x t‖) (Set.Ico 0 τ) τ := by
        have hc := (continuous_norm.comp_continuousOn hcont).continuousWithinAt ⟨hτ_ge0, hτ_leT⟩
        exact hc.mono (fun u hu ↦ ⟨hu.1, hu.2.le.trans hτ_leT⟩)
      have hnb : (nhdsWithin τ (Set.Ico 0 τ)).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hτ_pos]
        infer_instance
      have hmem : ∀ᶠ t in nhdsWithin τ (Set.Ico 0 τ), ‖x t‖ ≤ M₀ :=
        eventually_nhdsWithin_of_forall fun t ht ↦ (hlt_before t ht).le
      exact le_of_tendsto hcont_τ hmem
    · exact (hlt_before s ⟨hs.1, hlt⟩).le
  have hcont_τ : ContinuousOn x (Set.Icc 0 τ) :=
    hcont.mono (Set.Icc_subset_Icc_right hτ_leT)
  have hderiv_right : ∀ s ∈ Set.Ico 0 τ,
      HasDerivWithinAt x (deriv x s) (Set.Ici s) s := by
    intro s hs
    obtain ⟨xdot, hxd, _⟩ := hderiv s ⟨hs.1, hs.2.le.trans hτ_leT⟩ fun u hu ↦
      hle_on u ⟨hu.1, hu.2.trans hs.2.le⟩
    rw [hxd.deriv]
    exact hxd.hasDerivWithinAt
  have hnorm_deriv_le : ∀ s ∈ Set.Ico 0 τ, ‖deriv x s‖ ≤ Λ := by
    intro s hs
    obtain ⟨xdot, hxd, hle⟩ := hderiv s ⟨hs.1, hs.2.le.trans hτ_leT⟩ fun u hu ↦
      hle_on u ⟨hu.1, hu.2.trans hs.2.le⟩
    rwa [hxd.deriv]
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
    hcont_τ hderiv_right hnorm_deriv_le τ (Set.right_mem_Icc.mpr hτ_ge0)
  have hnorm_τ : ‖x τ‖ ≤ ‖x 0‖ + Λ * τ := by
    have hsub := norm_sub_norm_le (x τ) (x 0)
    rw [sub_zero] at hmvt
    linarith
  have hΛτ : Λ * τ ≤ Tmax * Λ := by
    rw [mul_comm Λ τ]
    exact mul_le_mul_of_nonneg_right hτ_leT hΛ
  linarith

/-- General Phase 2 forward-invariance bound (`prop:forward_inv` (ii)):
for any matrix $P^*$ with Rayleigh bounds $\lambda_{\min} \|x\|^2 \le
\mathrm{Re}(x^* P^* x) \le \lambda_{\max} \|x\|^2$, if
$V_r(t) \le e^{-\beta^*(t - T^*)} V_r(T^*) + C_\infty / \beta^*$ with $\|x_r(T^*)\| \le M_0$,
then $\|x_r(t)\| \le R$ where $R := \sqrt{\kappa(P^*) M_0^2 + C_\infty / (\lambda_{\min} \beta^*)}$.
-/
theorem phase2_forward_inv_general {n : Type*} [Fintype n]
    {P : Matrix n n ℍ} {lmin lmax M₀ Cinf βStar t Tstar : ℝ}
    (hlmin : 0 < lmin) (hlmax : 0 < lmax) (hβ : 0 < βStar)
    (ht : Tstar ≤ t)
    (hray_lo : ∀ y : QuatVec n, lmin * ‖y‖ ^ 2 ≤ (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re)
    (hray_hi : ∀ y : QuatVec n, (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re ≤ lmax * ‖y‖ ^ 2)
    {xrT xrt : QuatVec n} (hxrT : ‖xrT‖ ≤ M₀) (hM₀ : 0 ≤ M₀)
    (hV : (star xrt.ofLp ⬝ᵥ (P *ᵥ xrt.ofLp)).re ≤
      Real.exp (-βStar * (t - Tstar)) * (star xrT.ofLp ⬝ᵥ (P *ᵥ xrT.ofLp)).re +
        Cinf / βStar) :
    ‖xrt‖ ≤ forwardInvRadius lmax lmin M₀ Cinf βStar := by
  have hexp_le : Real.exp (-βStar * (t - Tstar)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sub_nonneg.mpr ht]
  have hVT : (star xrT.ofLp ⬝ᵥ (P *ᵥ xrT.ofLp)).re ≤ lmax * M₀ ^ 2 :=
    (hray_hi xrT).trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg xrT]) hxrT)
      hlmax.le)
  have hVT_nn : 0 ≤ (star xrT.ofLp ⬝ᵥ (P *ᵥ xrT.ofLp)).re :=
    (mul_nonneg hlmin.le (sq_nonneg _)).trans (hray_lo xrT)
  have hVt : lmin * ‖xrt‖ ^ 2 ≤ lmax * M₀ ^ 2 + Cinf / βStar := by
    have h1 := (hray_lo xrt).trans hV
    have h2 := mul_le_mul_of_nonneg_right hexp_le hVT_nn
    linarith
  have hsq_le : ‖xrt‖ ^ 2 ≤ condNumber lmax lmin * M₀ ^ 2 + Cinf / (lmin * βStar) := by
    rw [condNumber_def]
    have hdiv := div_le_div_of_nonneg_right hVt hlmin.le
    rw [mul_div_cancel_left₀ _ hlmin.ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [hlmin.ne', hβ.ne']
  rw [forwardInvRadius_def]
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Degenerate $P^* = I$ Phase 2 forward-invariance bound (`prop:forward_inv` (i)):
when $\kappa(P^*) = 1$, $\lambda_{\min}(P^*) = 1$, $\beta^* > \kappa_{\mathrm{exact}}(M_0)$
(equivalently $C_\infty / \beta^* < M_0^2$), and $\sqrt{2} M_0 \le \varepsilon^*$,
every trajectory satisfies $\|x_r(t)\| < \sqrt{2} M_0 \le \varepsilon^*$ for all $t \ge T^*$. -/
theorem phase2_forward_inv_identity {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ Cinf βStar εStar t Tstar : ℝ}
    (hM₀ : 0 < M₀) (hβ : 0 < βStar) (hCinf : 0 ≤ Cinf) (hsqrt2 : Real.sqrt 2 * M₀ ≤ εStar)
    (ht : Tstar ≤ t) (hstrict : Cinf / βStar < M₀ ^ 2)
    {xrT xrt : QuatVec n} (hxrT : ‖xrT‖ ≤ M₀)
    (hV : (star xrt.ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ xrt.ofLp)).re ≤
      Real.exp (-βStar * (t - Tstar)) *
        (star xrT.ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ xrT.ofLp)).re + Cinf / βStar) :
    ‖xrt‖ < Real.sqrt 2 * M₀ ∧ ‖xrt‖ ≤ εStar := by
  have hray : ∀ y : QuatVec n, 1 * ‖y‖ ^ 2 ≤ (star y.ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ y.ofLp)).re ∧
      (star y.ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ y.ofLp)).re ≤ 1 * ‖y‖ ^ 2 := by
    intro y
    have hdot : (star y.ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ y.ofLp)).re = ‖y‖ ^ 2 := by
      rw [Matrix.one_mulVec, ← quatInner_eq_re_star_dotProduct, quatInner_self]
    rw [hdot, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hrad := phase2_forward_inv_general (P := (1 : Matrix n n ℍ)) one_pos one_pos hβ ht
    (fun y ↦ (hray y).1) (fun y ↦ (hray y).2) hxrT hM₀.le hV
  have hR_lt : forwardInvRadius 1 1 M₀ Cinf βStar < Real.sqrt 2 * M₀ := by
    rw [forwardInvRadius_def, condNumber_def, div_one, one_mul, one_mul]
    have hsum_lt : M₀ ^ 2 + Cinf / βStar < 2 * M₀ ^ 2 := by linarith
    have hsq_eq : Real.sqrt 2 * M₀ = Real.sqrt (2 * M₀ ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM₀.le]
    rw [hsq_eq]
    exact Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg M₀) (div_nonneg hCinf hβ.le)) hsum_lt
  have hlt : ‖xrt‖ < Real.sqrt 2 * M₀ := hrad.trans_lt hR_lt
  exact ⟨hlt, hlt.le.trans hsqrt2⟩

/-- Equivalence of strict absorbing invariance $R \le M_0$ (`eq:R_leq_M0_cond`):
for $\lambda_{\min} > 0$, $\lambda_{\max} \ge \lambda_{\min}$, $M_0 > 0$, $C_\infty \ge 0$,
and $\beta^* > 0$, we have $R \le M_0$ iff
$(\kappa(P^*) - 1) M_0^2 + C_\infty / (\lambda_{\min} \beta^*) \le 0$, which holds iff
$\kappa(P^*) = 1$ and $C_\infty = 0$. -/
theorem forwardInvRadius_le_M0_iff {lmin lmax M₀ Cinf βStar : ℝ}
    (hlmin : 0 < lmin) (hl : lmin ≤ lmax) (hM₀ : 0 < M₀)
    (hCinf : 0 ≤ Cinf) (hβ : 0 < βStar) :
    forwardInvRadius lmax lmin M₀ Cinf βStar ≤ M₀ ↔
      condNumber lmax lmin = 1 ∧ Cinf = 0 := by
  have hκ_ge : 1 ≤ condNumber lmax lmin := by
    rw [condNumber_def, one_le_div hlmin]
    exact hl
  have hnn : 0 ≤ condNumber lmax lmin * M₀ ^ 2 + Cinf / (lmin * βStar) :=
    add_nonneg (mul_nonneg (zero_le_one.trans hκ_ge) (sq_nonneg M₀))
      (div_nonneg hCinf (mul_pos hlmin hβ).le)
  rw [forwardInvRadius_def, Real.sqrt_le_iff]
  constructor
  · rintro ⟨_, hsq⟩
    have h1 : (condNumber lmax lmin - 1) * M₀ ^ 2 + Cinf / (lmin * βStar) ≤ 0 := by linarith
    have ha : 0 ≤ (condNumber lmax lmin - 1) * M₀ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hκ_ge) (sq_nonneg M₀)
    have hb : 0 ≤ Cinf / (lmin * βStar) := div_nonneg hCinf (mul_pos hlmin hβ).le
    have ha0 : (condNumber lmax lmin - 1) * M₀ ^ 2 = 0 := by linarith
    have hb0 : Cinf / (lmin * βStar) = 0 := by linarith
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.mp ha0 with hk | hm
      · linarith
      · exact absurd hm (pow_ne_zero 2 hM₀.ne')
    · exact (div_eq_zero_iff.mp hb0).resolve_right (mul_pos hlmin hβ).ne'
  · rintro ⟨hκ, hC⟩
    rw [hκ, hC, one_mul, zero_div, add_zero]
    exact ⟨hM₀.le, le_rfl⟩

/-- Phase 2 ODE trajectory forward invariance for general Hermitian $P^*$ (`prop:forward_inv` (ii)):
if $\|x_r(T^*)\| \le M_0$, the general invariance radius $R$ satisfies $R < M_{\mathcal{X}}$, and
the closed-loop reduced-manifold ODE, LMI, and GOSL/residual hypotheses hold whenever $t \in
(T^*, T)$ and $x_r(t) \in \overline{B}_{M_{\mathcal{X}}}(0)$, then by a first-exit-time
contradiction argument on $[T^*, T]$, every trajectory remains strictly inside
$\overline{B}_{M_{\mathcal{X}}}(0)$, satisfies the KYB $\beta^*$-exponential decay bound on
$[T^*, T]$, and obeys $\|x_r(t)\| \le R < M_{\mathcal{X}}$ for all $t \in [T^*, T]$. -/
theorem phase2_ode_forward_inv_general
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hB : Function.Injective B.mulVec) (hG : IsUnit (C * B))
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → ℝ → QuatVec n)
    (Anom : QuatVec n → Matrix n n ℍ) (As P : Matrix n n ℍ) (hP : P.IsHermitian)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (xr : ℝ → QuatVec n)
    {C₂ Cnc M₀ MX εStar Lr cB cC cG βStar lmin lmax μY Tstar T : ℝ}
    (hC₂ : 0 ≤ C₂) (hCnc : 0 ≤ Cnc) (hM₀ : 0 ≤ M₀) (hMX : 0 ≤ MX) (hε : 0 ≤ εStar) (hLr : 0 ≤ Lr)
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC)
    (hcG : opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) ≤ cG)
    (hβ : 0 < βStar) (hlmin : 0 < lmin) (hlmax : 0 < lmax) (hμY : 0 < μY)
    (hρ : μY < effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX) (hT : Tstar ≤ T)
    (hray_lo : ∀ y : QuatVec n, lmin * ‖y‖ ^ 2 ≤ (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re)
    (hray_hi : ∀ y : QuatVec n, (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re ≤ lmax * ‖y‖ ^ 2)
    (hLMI : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 ((P.quatToReal * phiMat As + (phiMat As)ᵀ * P.quatToReal +
        (lmax * (2 * effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX + μY) +
          (effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX - μY)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
        -βStar * @inner ℝ _ _ v (WithLp.toLp 2 (P.quatToReal *ᵥ v.ofLp)))
    (hjac : ∀ a b c t, ‖quatJacobi (fun u v ↦ L u v t) a b c‖ ≤ 6 * C₂ * ‖a‖ * ‖b‖ * ‖c‖)
    (hR₀ : ∀ t, ∀ a b c : QuatVec n,
      ‖quatJacobi (fun u v ↦ L u v t) a b c - dω₀ a b c t‖ ≤ Cnc * ‖a‖ * ‖b‖ * ‖c‖)
    (hAnom : ∀ y : QuatVec n, ‖WithLp.toLp 2 ((Anom y - As) *ᵥ y.ofLp)‖ ≤ Lr * ‖y‖ ^ 2)
    (hxrT : ‖xr Tstar‖ ≤ M₀)
    (hR_lt :
      let ρEff := effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX
      let wmax := cB ^ 2 * cG * cC * cBplus B * Rmax Cnc MX εStar
      let Cinf := GammaVal lmax wmax (ellDeltaTight C₂ MX εStar) ρEff μY
      forwardInvRadius lmax lmin M₀ Cinf βStar < MX)
    (hxr_cont : ContinuousOn xr (Set.Icc Tstar T))
    (hξ_in : ∀ t ∈ Set.Ioo Tstar T, ∀ y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar)
    (hxr_deriv : ∀ t ∈ Set.Ioo Tstar T, xr t ∈ Metric.closedBall (0 : QuatVec n) MX →
      let R₀ := fun a b c ↦ quatJacobi (fun u v ↦ L u v t) a b c - dω₀ a b c t
      let wr := reducedDisturbance B (C * B) hG
        (WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar (xr t) t).ofLp))
      HasDerivAt xr (WithLp.toLp 2 (As *ᵥ (xr t).ofLp) +
        (deltaProj B L ξStar (xr t) t + reducedNonlinearTerm Anom As (xr t)) + wr) t) :
    let ρEff := effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX
    let wmax := cB ^ 2 * cG * cC * cBplus B * Rmax Cnc MX εStar
    let Cinf := GammaVal lmax wmax (ellDeltaTight C₂ MX εStar) ρEff μY
    (∀ t ∈ Set.Icc Tstar T,
      (star (xr t).ofLp ⬝ᵥ (P *ᵥ (xr t).ofLp)).re ≤
        Real.exp (-βStar * (t - Tstar)) * (star (xr Tstar).ofLp ⬝ᵥ (P *ᵥ (xr Tstar).ofLp)).re +
          Cinf / βStar) ∧
    (∀ t ∈ Set.Icc Tstar T, ‖xr t‖ ≤ forwardInvRadius lmax lmin M₀ Cinf βStar ∧ ‖xr t‖ < MX) := by
  dsimp only
  let ρEff := effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX
  let wmax := cB ^ 2 * cG * cC * cBplus B * Rmax Cnc MX εStar
  let Cinf := GammaVal lmax wmax (ellDeltaTight C₂ MX εStar) ρEff μY
  have hCinf_nn : 0 ≤ Cinf := GammaVal_nonneg hlmax.le hμY (sub_pos.mpr hρ)
  have hMX_pos : 0 < MX := lt_of_le_of_lt (Real.sqrt_nonneg _) hR_lt
  have hP_lo : ∀ y : QuatVec n, 0 ≤ (star y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)).re := fun y ↦
    (mul_nonneg hlmin.le (sq_nonneg ‖y‖)).trans (hray_lo y)
  have hshift : ∀ t₁ ∈ Set.Icc Tstar T,
      (∀ s ∈ Set.Ioo Tstar t₁, xr s ∈ Metric.closedBall (0 : QuatVec n) MX) →
      ∀ t ∈ Set.Icc Tstar t₁,
        (star (xr t).ofLp ⬝ᵥ (P *ᵥ (xr t).ofLp)).re ≤
          Real.exp (-βStar * (t - Tstar)) *
            (star (xr Tstar).ofLp ⬝ᵥ (P *ᵥ (xr Tstar).ofLp)).re + Cinf / βStar := by
    intro t₁ ht₁ hball t ht
    let T₁ : ℝ := t₁ - Tstar
    have hT₁ : 0 ≤ T₁ := sub_nonneg.mpr ht₁.1
    let y : ℝ → QuatVec n := fun s ↦ xr (Tstar + s)
    let L_s : QuatVec n → QuatVec n → ℝ → QuatVec n := fun a b s ↦ L a b (Tstar + s)
    let dω₀_s : QuatVec n → QuatVec n → QuatVec n → ℝ → QuatVec n :=
      fun a b c s ↦ dω₀ a b c (Tstar + s)
    let ξ_s : QuatVec n × ℝ → QuatVec n × QuatVec n := fun p ↦ ξStar (p.1, Tstar + p.2)
    have hy_cont : ContinuousOn y (Set.Icc 0 T₁) :=
      hxr_cont.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, ht₁.2]⟩
    have hy_in : ∀ s ∈ Set.Ioo 0 T₁, y s ∈ Metric.closedBall (0 : QuatVec n) MX :=
      fun s hs ↦ hball (Tstar + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hξ_s : ∀ s ∈ Set.Ioo 0 T₁, ∀ z, ξ_s (z, s) ∈
        Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar :=
      fun s hs z ↦ hξ_in (Tstar + s) ⟨by linarith [hs.1], by linarith [hs.2, ht₁.2]⟩ z
    have hy_deriv : ∀ s ∈ Set.Ioo 0 T₁,
        let R₀ := fun a b c ↦ quatJacobi (fun u v ↦ L_s u v s) a b c - dω₀_s a b c s
        let wr := reducedDisturbance B (C * B) hG
          (WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξ_s (y s) s).ofLp))
        HasDerivAt y (WithLp.toLp 2 (As *ᵥ (y s).ofLp) +
          (deltaProj B L_s ξ_s (y s) s + reducedNonlinearTerm Anom As (y s)) + wr) s := by
      intro s hs
      have hts : Tstar + s ∈ Set.Ioo Tstar T := ⟨by linarith [hs.1], by linarith [hs.2, ht₁.2]⟩
      have hball_ts := hball (Tstar + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd := hxr_deriv (Tstar + s) hts hball_ts
      dsimp only at hd
      have hadd : HasDerivAt (fun u : ℝ ↦ Tstar + u) 1 s := (hasDerivAt_id s).const_add Tstar
      have hcomp := hd.scomp s hadd
      rw [one_smul] at hcomp
      exact hcomp
    have hstab := reduced_beta_stability B C hB hG L_s dω₀_s Anom As P hP ξ_s y
      hC₂ hCnc hMX hε hLr hcB hcC hcG hβ hlmax hμY hρ hT₁ hP_lo hray_hi hLMI
      (fun a b c s ↦ hjac a b c (Tstar + s)) (fun s ↦ hR₀ (Tstar + s)) hAnom
      hy_cont hy_in hξ_s hy_deriv
    have hs_mem : t - Tstar ∈ Set.Icc 0 T₁ := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 Tstar⟩
    have hres := hstab (t - Tstar) hs_mem
    have hyt : y (t - Tstar) = xr t := by simp [y]
    have hy0 : y 0 = xr Tstar := by simp [y]
    rw [hyt, hy0] at hres
    exact hres
  have h_all_lt : ∀ t ∈ Set.Icc Tstar T, ‖xr t‖ < MX := by
    by_contra hfail
    push Not at hfail
    let S : Set ℝ := {t ∈ Set.Icc Tstar T | MX ≤ ‖xr t‖}
    have hS_ne : S.Nonempty := by
      obtain ⟨t₀, ht₀, hge⟩ := hfail
      exact ⟨t₀, ht₀, hge⟩
    have hS_bdd : BddBelow S := ⟨Tstar, fun t ht ↦ ht.1.1⟩
    let τ : ℝ := sInf S
    have hτ_ge : Tstar ≤ τ := le_csInf hS_ne fun t ht ↦ ht.1.1
    have hτ_le : τ ≤ T := (csInf_le hS_bdd hS_ne.some_mem).trans hS_ne.some_mem.1.2
    have hτ_mem : τ ∈ S := by
      have hcl : ContinuousOn (fun t ↦ ‖xr t‖) (Set.Icc Tstar T) :=
        continuous_norm.comp_continuousOn hxr_cont
      have hex : IsClosed S := by
        have hpre := hcl.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := MX))
        have hset : S = Set.Icc Tstar T ∩ (fun t ↦ ‖xr t‖) ⁻¹' Set.Ici MX := by
          ext t; simp [S]
        rwa [hset]
      exact hex.csInf_mem hS_ne hS_bdd
    have hτ_norm : MX ≤ ‖xr τ‖ := hτ_mem.2
    have hτ_gt : Tstar < τ := by
      rcases eq_or_lt_of_le hτ_ge with h0 | hlt
      · exfalso
        rw [← h0] at hτ_norm
        rcases isEmpty_or_nonempty n with h_emp | ⟨⟨i₀⟩⟩
        · have hzero : ‖xr Tstar‖ = 0 := by
            rw [PiLp.norm_eq_of_L2]
            simp
          linarith
        · let e : QuatVec n := WithLp.toLp 2 (Pi.single i₀ (1 : ℍ))
          have he : ‖e‖ = 1 := by
            rw [PiLp.norm_eq_of_L2]
            have hsum : ∑ i : n, ‖(Pi.single i₀ (1 : ℍ) : n → ℍ) i‖ ^ 2 = 1 := by
              rw [Finset.sum_eq_single i₀]
              · simp
              · intro i _ hi
                simp [Pi.single_eq_of_ne hi]
              · intro hi
                exact (hi (Finset.mem_univ i₀)).elim
            simpa [e] using hsum
          have hl_le : lmin ≤ lmax := by
            have h1 := hray_lo e
            have h2 := hray_hi e
            rw [he, one_pow, mul_one] at h1 h2
            exact h1.trans h2
          have hM₀_le_R : M₀ ≤ forwardInvRadius lmax lmin M₀ Cinf βStar := by
            rw [forwardInvRadius_def]
            refine Real.le_sqrt_of_sq_le ?_
            have hκ : 1 ≤ condNumber lmax lmin := by
              rw [condNumber_def, one_le_div hlmin]
              exact hl_le
            have hC_nn : 0 ≤ Cinf / (lmin * βStar) := div_nonneg hCinf_nn (mul_pos hlmin hβ).le
            nlinarith [sq_nonneg M₀]
          linarith
      · exact hlt
    have hball_τ : ∀ s ∈ Set.Ioo Tstar τ, xr s ∈ Metric.closedBall (0 : QuatVec n) MX := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hge
      push Not at hge
      have hs_mem : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans hτ_le⟩, hge.le⟩
      have hle := csInf_le hS_bdd hs_mem
      linarith [hs.2]
    have hV_τ := hshift τ ⟨hτ_ge, hτ_le⟩ hball_τ τ ⟨hτ_ge, le_rfl⟩
    have hrad_τ := phase2_forward_inv_general hlmin hlmax hβ hτ_ge hray_lo hray_hi hxrT hM₀ hV_τ
    linarith
  have hV_all := hshift T ⟨hT, le_rfl⟩
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (h_all_lt t ⟨ht.1.le, ht.2.le⟩).le)
  refine ⟨hV_all, fun t ht ↦ ?_⟩
  exact ⟨phase2_forward_inv_general hlmin hlmax hβ ht.1 hray_lo hray_hi hxrT hM₀ (hV_all t ht),
    h_all_lt t ht⟩

/-- Phase 2 ODE trajectory forward invariance for $P^* = I$ (`prop:forward_inv` (i)):
when $M_0 > 0$, $\sqrt{2} M_0 \le \varepsilon^*$, $C_\infty(\varepsilon^*) / \beta^* < M_0^2$,
and the closed-loop reduced-manifold ODE, LMI, and GOSL hypotheses hold on the admissibility ball
$\overline{B}_{\varepsilon^*}(0)$, every trajectory starting with $\|x_r(T^*)\| \le M_0$ satisfies
both the KYB Lyapunov decay bound and $\|x_r(t)\| < \sqrt{2} M_0 \le \varepsilon^*$ for all
$t \in [T^*, T]$. -/
theorem phase2_ode_forward_inv_identity
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hB : Function.Injective B.mulVec) (hG : IsUnit (C * B))
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → ℝ → QuatVec n)
    (Anom : QuatVec n → Matrix n n ℍ) (As : Matrix n n ℍ)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (xr : ℝ → QuatVec n)
    {C₂ Cnc M₀ εStar Lr cB cC cG βStar μY Tstar T : ℝ}
    (hC₂ : 0 ≤ C₂) (hCnc : 0 ≤ Cnc) (hM₀ : 0 < M₀) (hε : 0 ≤ εStar) (hLr : 0 ≤ Lr)
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC)
    (hcG : opNormPhi (↑hG.unit⁻¹ : Matrix m m ℍ) ≤ cG)
    (hβ : 0 < βStar) (hμY : 0 < μY)
    (hρ : μY < effectiveRho (rhoDeltaTight C₂ εStar εStar) Lr εStar) (hT : Tstar ≤ T)
    (hLMI : ∀ v : EuclideanSpace ℝ (Fin 4 × n),
      @inner ℝ _ _ v (WithLp.toLp 2 (((1 : Matrix n n ℍ).quatToReal * phiMat As +
        (phiMat As)ᵀ * (1 : Matrix n n ℍ).quatToReal +
        (1 * (2 * effectiveRho (rhoDeltaTight C₂ εStar εStar) Lr εStar + μY) +
          (effectiveRho (rhoDeltaTight C₂ εStar εStar) Lr εStar - μY)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
        -βStar * @inner ℝ _ _ v (WithLp.toLp 2 ((1 : Matrix n n ℍ).quatToReal *ᵥ v.ofLp)))
    (hjac : ∀ a b c t, ‖quatJacobi (fun u v ↦ L u v t) a b c‖ ≤ 6 * C₂ * ‖a‖ * ‖b‖ * ‖c‖)
    (hR₀ : ∀ t, ∀ a b c : QuatVec n,
      ‖quatJacobi (fun u v ↦ L u v t) a b c - dω₀ a b c t‖ ≤ Cnc * ‖a‖ * ‖b‖ * ‖c‖)
    (hAnom : ∀ y : QuatVec n, ‖WithLp.toLp 2 ((Anom y - As) *ᵥ y.ofLp)‖ ≤ Lr * ‖y‖ ^ 2)
    (hxrT : ‖xr Tstar‖ ≤ M₀)
    (hsqrt2 : Real.sqrt 2 * M₀ ≤ εStar)
    (hstrict :
      let ρEff := effectiveRho (rhoDeltaTight C₂ εStar εStar) Lr εStar
      let wmax := cB ^ 2 * cG * cC * cBplus B * Rmax Cnc εStar εStar
      let Cinf := GammaVal 1 wmax (ellDeltaTight C₂ εStar εStar) ρEff μY
      Cinf / βStar < M₀ ^ 2)
    (hxr_cont : ContinuousOn xr (Set.Icc Tstar T))
    (hξ_in : ∀ t ∈ Set.Ioo Tstar T, ∀ y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar)
    (hxr_deriv : ∀ t ∈ Set.Ioo Tstar T, xr t ∈ Metric.closedBall (0 : QuatVec n) εStar →
      let R₀ := fun a b c ↦ quatJacobi (fun u v ↦ L u v t) a b c - dω₀ a b c t
      let wr := reducedDisturbance B (C * B) hG
        (WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar (xr t) t).ofLp))
      HasDerivAt xr (WithLp.toLp 2 (As *ᵥ (xr t).ofLp) +
        (deltaProj B L ξStar (xr t) t + reducedNonlinearTerm Anom As (xr t)) + wr) t) :
    let ρEff := effectiveRho (rhoDeltaTight C₂ εStar εStar) Lr εStar
    let wmax := cB ^ 2 * cG * cC * cBplus B * Rmax Cnc εStar εStar
    let Cinf := GammaVal 1 wmax (ellDeltaTight C₂ εStar εStar) ρEff μY
    (∀ t ∈ Set.Icc Tstar T,
      (star (xr t).ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ (xr t).ofLp)).re ≤
        Real.exp (-βStar * (t - Tstar)) *
          (star (xr Tstar).ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ (xr Tstar).ofLp)).re +
          Cinf / βStar) ∧
    (∀ t ∈ Set.Icc Tstar T, ‖xr t‖ < Real.sqrt 2 * M₀ ∧ ‖xr t‖ ≤ εStar) := by
  dsimp only
  let ρEff := effectiveRho (rhoDeltaTight C₂ εStar εStar) Lr εStar
  let wmax := cB ^ 2 * cG * cC * cBplus B * Rmax Cnc εStar εStar
  let Cinf := GammaVal 1 wmax (ellDeltaTight C₂ εStar εStar) ρEff μY
  have hCinf_nn : 0 ≤ Cinf := GammaVal_nonneg zero_le_one hμY (sub_pos.mpr hρ)
  have hray : ∀ y : QuatVec n, 1 * ‖y‖ ^ 2 ≤ (star y.ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ y.ofLp)).re ∧
      (star y.ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ y.ofLp)).re ≤ 1 * ‖y‖ ^ 2 := fun y ↦ by
    have hdot : (star y.ofLp ⬝ᵥ ((1 : Matrix n n ℍ) *ᵥ y.ofLp)).re = ‖y‖ ^ 2 := by
      rw [Matrix.one_mulVec, ← quatInner_eq_re_star_dotProduct, quatInner_self]
    rw [hdot, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hR_lt_sqrt2 : forwardInvRadius 1 1 M₀ Cinf βStar < Real.sqrt 2 * M₀ := by
    rw [forwardInvRadius_def, condNumber_def, div_one, one_mul, one_mul]
    have hsum_lt : M₀ ^ 2 + Cinf / βStar < 2 * M₀ ^ 2 := by linarith
    have hsq_eq : Real.sqrt 2 * M₀ = Real.sqrt (2 * M₀ ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM₀.le]
    rw [hsq_eq]
    exact Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg M₀) (div_nonneg hCinf_nn hβ.le)) hsum_lt
  have hR_lt : forwardInvRadius 1 1 M₀ Cinf βStar < εStar := hR_lt_sqrt2.trans_le hsqrt2
  obtain ⟨hV, hrad⟩ := phase2_ode_forward_inv_general B C hB hG L dω₀ Anom As (1 : Matrix n n ℍ)
    Matrix.isHermitian_one ξStar xr hC₂ hCnc hM₀.le hε hε hLr hcB hcC hcG hβ one_pos one_pos
    hμY hρ hT (fun y ↦ (hray y).1) (fun y ↦ (hray y).2) hLMI hjac hR₀ hAnom hxrT hR_lt
    hxr_cont hξ_in hxr_deriv
  refine ⟨hV, fun t ht ↦ ?_⟩
  have hlt : ‖xr t‖ < Real.sqrt 2 * M₀ := (hrad t ht).1.trans_lt hR_lt_sqrt2
  exact ⟨hlt, hlt.le.trans hsqrt2⟩

end ForwardInvariance

/-! ### Section 7: Joint Intended-Domain End-to-End Test-System Theorem (`sec:sim`) -/

section TestSystemEndToEnd

private theorem opNormPhi_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    opNormPhi (1 : Matrix n n ℍ) ≤ 1 := by
  classical
  let L := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
    (phiMat (1 : Matrix n n ℍ))
  change ‖L‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v ↦ ?_
  have hLv : L v = v := by
    change WithLp.toLp 2 (phiMat (1 : Matrix n n ℍ) *ᵥ v.ofLp) = v
    rw [phiMat_one, Matrix.one_mulVec]
  rw [hLv, one_mul]

/-- **Joint Intended-Domain Non-Vacuity & End-to-End Assembly (`sec:sim`, `prop:forward_inv`)**:
verifies simultaneously on the worked test system (`TestBracketWitness`) —
$\mathcal{L}(x, y) = \frac{1}{10}(\bar{x} y - \bar{y} x)$, $B = C = G = P^* = 1$,
$A_s = -1$, $K = \frac{1}{10}$, $M_0 = \frac{1}{10}$, $\varepsilon^* = \frac{5}{16}$ — that on the
admissibility ball $\overline{B}_{5/16}(0)$ (with $\rho_\delta^{\mathrm{eff}} = \tfrac{1}{16}$,
$\mu_Y = \tfrac{1}{32}$, $\beta^* = \tfrac{9}{5}$, $C_\infty = \tfrac{125}{8192}$ and
$C_\infty / \beta^* < (1/10)^2$), assuming only $\|x_r(0)\| \le \tfrac{1}{10}$ and the closed-loop
reduced dynamics whenever $x_r(t) \in \overline{B}_{5/16}(0)$, `phase2_ode_forward_inv_identity`
genuinely deduces both the KYB $\beta^*$-exponential decay bound and forward invariance
$\|x_r(t)\| < \sqrt{2}\,(\tfrac{1}{10}) \le \tfrac{5}{16}$ for all $t \in [0, T]$. -/
theorem testSystem_end_to_end_stability
    (ξStar : QuatVec (Fin 1) × ℝ → QuatVec (Fin 1) × QuatVec (Fin 1))
    (hξ : ∀ t y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16) ×ˢ
        Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16))
    (xr : ℝ → QuatVec (Fin 1)) {T : ℝ} (hT : 0 ≤ T)
    (hxr_cont : ContinuousOn xr (Set.Icc 0 T))
    (hxr0 : ‖xr 0‖ ≤ 1 / 10)
    (hxr_deriv : ∀ t ∈ Set.Ioo 0 T, xr t ∈ Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16) →
      let dω₀ := ceDiff₂ testBracket (fun _ _ ↦ 0)
      let R₀ := fun a b c ↦ jacobiator testBracket a b c - dω₀ a b c
      let wr := reducedDisturbance testB (testB * testB)
        (show IsUnit (testB * testB) by rw [testB_def, mul_one]; exact isUnit_one)
        (WithLp.toLp 2 ((testB * testB) *ᵥ (RncB testB R₀ ξStar (xr t) t).ofLp))
      HasDerivAt xr (WithLp.toLp 2 (testAs *ᵥ (xr t).ofLp) +
        deltaProj testB (fun a b _ ↦ testBracket a b) ξStar (xr t) t + wr) t) :
    let ρEff : ℝ := 1 / 16
    let μY : ℝ := ρEff / 2
    let βStar : ℝ := 9 / 5
    let Cinf : ℝ := CinftyVal 1 μY 1 1 1 (Rmax (2 / 25) (5 / 16) (5 / 16))
      (ellDeltaTight (1 / 150) (5 / 16) (5 / 16)) ρEff
    (∀ t ∈ Set.Icc 0 T,
      (star (xr t).ofLp ⬝ᵥ (testP *ᵥ (xr t).ofLp)).re ≤
        Real.exp (-βStar * t) * (star (xr 0).ofLp ⬝ᵥ (testP *ᵥ (xr 0).ofLp)).re +
          Cinf / βStar) ∧
    (∀ t ∈ Set.Icc 0 T, ‖xr t‖ < Real.sqrt 2 * (1 / 10) ∧ ‖xr t‖ ≤ 5 / 16) := by
  dsimp only
  let ρEff : ℝ := 1 / 16
  let μY : ℝ := ρEff / 2
  let βStar : ℝ := 9 / 5
  let Cinf : ℝ := CinftyVal 1 μY 1 1 1 (Rmax (2 / 25) (5 / 16) (5 / 16))
    (ellDeltaTight (1 / 150) (5 / 16) (5 / 16)) ρEff
  have hB : testB = 1 := testB_def
  have hCB : testB * testB = 1 := by rw [hB, mul_one]
  have hG : IsUnit (testB * testB) := by rw [hCB]; exact isUnit_one
  have hcB : opNormPhi testB ≤ 1 := by
    rw [hB]
    exact opNormPhi_one_le
  have hcG : opNormPhi (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) ≤ 1 := by
    have hinv : (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) = 1 := by
      have hmul : (↑hG.unit : Matrix (Fin 1) (Fin 1) ℍ) *
          (↑hG.unit⁻¹ : Matrix (Fin 1) (Fin 1) ℍ) = 1 := by
        exact_mod_cast hG.unit.mul_inv
      rw [hG.unit_spec] at hmul
      exact (one_mul _).symm.trans ((congrFun (congrArg HMul.hMul hCB) _).symm.trans hmul)
    rw [hinv]
    exact opNormPhi_one_le
  have hcBp : cBplus testB = 1 := by
    have hphi : phiMat testB = 1 := by rw [hB, phiMat_one]
    have hpInv : realPseudoInv testB = 1 := by
      rw [realPseudoInv_def, hphi]
      simp
    let L := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (realPseudoInv testB)
    change ‖L‖ = 1
    have hL_eq : ∀ v : EuclideanSpace ℝ (Fin 4 × Fin 1), L v = v := fun v ↦ by
      change WithLp.toLp 2 (realPseudoInv testB *ᵥ v.ofLp) = v
      rw [hpInv, Matrix.one_mulVec]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v ↦ ?_
      rw [hL_eq v, one_mul]
    · let e : EuclideanSpace ℝ (Fin 4 × Fin 1) :=
        WithLp.toLp 2 (fun q : Fin 4 × Fin 1 ↦ if q = (0, 0) then (1 : ℝ) else 0)
      have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e]
      have hle := L.le_opNorm e
      rw [hL_eq e, he, mul_one] at hle
      exact hle
  have hrho_adm : rhoDeltaTight (1 / 150) (5 / 16) (5 / 16) = 1 / 16 := by
    rw [rhoDeltaTight_def, rhoDelta_def]
    norm_num
  have hnorm_As : (phiMat testAs)ᵀ * phiMat testAs = phiMat testAs * (phiMat testAs)ᵀ := by
    have hphi : phiMat testAs = (-1 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
      rw [testAs_def, phiMat_smul, phiMat_one]
    rw [hphi, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul]
  have hspec_As : ∀ lam : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' ((phiMat testAs).map Complex.ofReal)) lam →
        lam.re ≤ -1 := by
    intro lam hlam
    have hphi : (phiMat testAs).map Complex.ofReal =
        (-1 : ℂ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℂ) := by
      have hr : phiMat testAs = (-1 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
        rw [testAs_def, phiMat_smul, phiMat_one]
      rw [hr]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    obtain ⟨v, hv_eig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hlam
    have hv_eq : Matrix.toLin' ((phiMat testAs).map Complex.ofReal) v = lam • v :=
      hv_eig.apply_eq_smul
    have hv_app : Matrix.toLin' ((phiMat testAs).map Complex.ofReal) v = (-1 : ℂ) • v := by
      rw [hphi]
      ext i
      simp
    have hsmul : lam • v = (-1 : ℂ) • v := hv_eq.symm.trans hv_app
    have hlam_eq : lam = (-1 : ℂ) := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_eig.2
      have hk_eq := congr_fun hsmul k
      simp only [Pi.smul_apply, smul_eq_mul] at hk_eq
      exact mul_right_cancel₀ hk hk_eq
    rw [hlam_eq]
    norm_num
  have hLMI : ∀ v : EuclideanSpace ℝ (Fin 4 × Fin 1),
      @inner ℝ _ _ v (WithLp.toLp 2 (((1 : Matrix (Fin 1) (Fin 1) ℍ).quatToReal * phiMat testAs +
        (phiMat testAs)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℍ).quatToReal +
        (1 * (2 * effectiveRho (rhoDeltaTight (1 / 150) (5 / 16) (5 / 16)) 0 (5 / 16) + μY) +
          (effectiveRho (rhoDeltaTight (1 / 150) (5 / 16) (5 / 16)) 0 (5 / 16) - μY)) •
          (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) *ᵥ v.ofLp)) ≤
        -βStar * @inner ℝ _ _ v
          (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℍ).quatToReal *ᵥ v.ofLp)) := by
    have heff : effectiveRho (rhoDeltaTight (1 / 150) (5 / 16) (5 / 16)) 0 (5 / 16) = ρEff := by
      rw [effectiveRho_def, hrho_adm]
      norm_num [ρEff]
    rw [heff]
    have hβ_le : 1 * βStar ≤ 2 * 1 * 1 - (1 * (2 * ρEff + μY) + (ρEff - μY)) := by
      norm_num [ρEff, μY, βStar]
    simpa only [one_smul] using
      normal_As_closed_form_rigorous hnorm_As one_pos hspec_As hβ_le
  have hjac : ∀ (a b c : QuatVec (Fin 1)) (_t : ℝ),
      ‖quatJacobi (fun u v ↦ testBracket u v) a b c‖ ≤
        6 * (1 / 150 : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ := fun a b c _ ↦ by
    rw [quatJacobi_eq_jacobiator]
    exact testBracket_jacobiator_bound a b c
  have hR₀ : ∀ (_t : ℝ) (a b c : QuatVec (Fin 1)),
      ‖quatJacobi (fun u v ↦ testBracket u v) a b c -
          ceDiff₂ testBracket (fun _ _ ↦ 0) a b c‖ ≤
        (2 / 25 : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ := fun _ a b c ↦ by
    rw [quatJacobi_eq_jacobiator]
    have hsub : jacobiator testBracket a b c - ceDiff₂ testBracket (fun _ _ ↦ 0) a b c =
        noncommResidual testBracket (fun _ _ ↦ 0) a b c := rfl
    rw [hsub]
    have h0 : ∀ u v : QuatVec (Fin 1), ‖(0 : QuatVec (Fin 1))‖ ≤ (0 : ℝ) * ‖u‖ * ‖v‖ := by
      intro u v; simp
    have hle := noncommResidual_bound_triangle (L := testBracket) (ω₀ := fun _ _ ↦ 0)
      (A := 1 / 5) (M := 0) (C₂ := 1 / 150) (by norm_num) le_rfl
      testBracket_bilinear_bound h0 testBracket_jacobiator_bound a b c
    have hcoeff : (6 * (1 / 5 : ℝ) * 0 + 6 * (1 / 150 : ℝ)) = 1 / 25 := by norm_num
    rw [hcoeff] at hle
    have hnn : 0 ≤ ‖a‖ * ‖b‖ * ‖c‖ := by positivity
    have hcmp : (1 / 25 : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ ≤ (2 / 25 : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ := by
      nlinarith
    exact hle.trans hcmp
  have hAnom : ∀ y : QuatVec (Fin 1),
      ‖WithLp.toLp 2 (((fun _ : QuatVec (Fin 1) ↦ testAs) y - testAs) *ᵥ y.ofLp)‖ ≤
        0 * ‖y‖ ^ 2 := fun y ↦ by
    simp
  have hderiv' : ∀ t ∈ Set.Ioo 0 T, xr t ∈ Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16) →
      let R₀ := fun a b c ↦
        quatJacobi (fun u v ↦ testBracket u v) a b c - ceDiff₂ testBracket (fun _ _ ↦ 0) a b c
      let wr := reducedDisturbance testB (testB * testB) hG
        (WithLp.toLp 2 ((testB * testB) *ᵥ (RncB testB R₀ ξStar (xr t) t).ofLp))
      HasDerivAt xr (WithLp.toLp 2 (testAs *ᵥ (xr t).ofLp) +
        (deltaProj testB (fun a b _ ↦ testBracket a b) ξStar (xr t) t +
          reducedNonlinearTerm (fun _ ↦ testAs) testAs (xr t)) + wr) t := by
    intro t ht hx_ball
    have hred : reducedNonlinearTerm (fun _ ↦ testAs) testAs (xr t) = 0 := by
      rw [reducedNonlinearTerm_def, sub_self, Matrix.zero_mulVec]
      rfl
    rw [hred, add_zero]
    exact hxr_deriv t ht hx_ball
  have hsqrt2 : Real.sqrt 2 * (1 / 10 : ℝ) ≤ 5 / 16 := by
    have h2 : Real.sqrt 2 ≤ 25 / 8 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hCinf_eq :
      GammaVal 1 (1 ^ 2 * 1 * 1 * cBplus testB * Rmax (2 / 25) (5 / 16) (5 / 16))
        (ellDeltaTight (1 / 150) (5 / 16) (5 / 16))
        (effectiveRho (rhoDeltaTight (1 / 150) (5 / 16) (5 / 16)) 0 (5 / 16)) μY = Cinf := by
    dsimp only [Cinf]
    rw [CinftyVal_def, GammaVal_def, hcBp, effectiveRho_def, hrho_adm]
    norm_num [μY, ρEff]
  have hstrict :
      GammaVal 1 (1 ^ 2 * 1 * 1 * cBplus testB * Rmax (2 / 25) (5 / 16) (5 / 16))
        (ellDeltaTight (1 / 150) (5 / 16) (5 / 16))
        (effectiveRho (rhoDeltaTight (1 / 150) (5 / 16) (5 / 16)) 0 (5 / 16)) μY / βStar <
        (1 / 10 : ℝ) ^ 2 := by
    rw [hCinf_eq]
    dsimp only [Cinf, βStar, μY, ρEff]
    rw [CinftyVal_def, Rmax_def, ellDeltaTight_def, deltaBarMax_def]
    norm_num
  obtain ⟨hV, hrad⟩ := phase2_ode_forward_inv_identity testB testB testB_injective_mulVec hG
    (fun a b _ ↦ testBracket a b) (fun a b c _ ↦ ceDiff₂ testBracket (fun _ _ ↦ 0) a b c)
    (fun _ ↦ testAs) testAs ξStar xr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl hcB hcB hcG (by norm_num : 0 < βStar) (by norm_num : 0 < μY)
    (by rw [effectiveRho_def, hrho_adm]; norm_num [μY, ρEff])
    hT hLMI hjac hR₀ hAnom hxr0 hsqrt2 hstrict hxr_cont (fun t _ y ↦ hξ t y) hderiv'
  refine ⟨fun t ht ↦ ?_, hrad⟩
  simpa only [testP_def, sub_zero, hCinf_eq] using hV t ht

/-- **Nonzero Trajectory Witness for `testSystem_end_to_end_stability`**:
instantiates `testSystem_end_to_end_stability` on the explicit nonzero decaying reduced trajectory
$x_r(t) = e^{-t}\,\tfrac{1}{10}\,\mathbf{1}$ over $t \in [0, 1]$ with $\xi^* \equiv (0, 0)$ (where
skew-symmetry gives $\mathcal{J}(x, x, x) = 0$ so $\delta = w_r = 0$ along the trajectory). -/
theorem testSystem_end_to_end_stability_witness :
    let xr : ℝ → QuatVec (Fin 1) := fun t ↦ Real.exp (-t) • ((1 / 10 : ℝ) • testE1)
    let ρEff : ℝ := 1 / 16
    let μY : ℝ := ρEff / 2
    let βStar : ℝ := 9 / 5
    let Cinf : ℝ := CinftyVal 1 μY 1 1 1 (Rmax (2 / 25) (5 / 16) (5 / 16))
      (ellDeltaTight (1 / 150) (5 / 16) (5 / 16)) ρEff
    xr 0 ≠ 0 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (star (xr t).ofLp ⬝ᵥ (testP *ᵥ (xr t).ofLp)).re ≤
        Real.exp (-βStar * t) * (star (xr 0).ofLp ⬝ᵥ (testP *ᵥ (xr 0).ofLp)).re +
          Cinf / βStar) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖xr t‖ < Real.sqrt 2 * (1 / 10) ∧ ‖xr t‖ ≤ 5 / 16) := by
  dsimp only
  let ξStar : QuatVec (Fin 1) × ℝ → QuatVec (Fin 1) × QuatVec (Fin 1) := fun _ ↦ (0, 0)
  let xr : ℝ → QuatVec (Fin 1) := fun t ↦ Real.exp (-t) • ((1 / 10 : ℝ) • testE1)
  have hξ : ∀ t y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16) ×ˢ
        Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16) := fun _ _ ↦ by
    dsimp only [ξStar]
    exact ⟨Metric.mem_closedBall_self (by norm_num), Metric.mem_closedBall_self (by norm_num)⟩
  have hxr_cont : ContinuousOn xr (Set.Icc (0 : ℝ) 1) :=
    ((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn
  have hxr0_norm : ‖xr 0‖ = 1 / 10 := by
    simp [xr, norm_smul, norm_testE1]
  have hxr0_ne : xr 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hxr0_norm
    norm_num at hxr0_norm
  have hself : ∀ x : QuatVec (Fin 1), testBracket x x = 0 := fun x ↦ by
    have h2 : (2 : ℝ) • testBracket x x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (testBracket_skew x x)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hx0 : ∀ x : QuatVec (Fin 1), testBracket x 0 = 0 := fun x ↦ by
    simpa using testBracket_bilinear.smul_right (0 : ℝ) x 0
  have hjac_self : ∀ x : QuatVec (Fin 1), jacobiator testBracket x x x = 0 := fun x ↦ by
    rw [jacobiator_apply, hself, hx0, zero_add, add_zero]
  have hxr_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      xr t ∈ Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16) →
      let dω₀ := ceDiff₂ testBracket (fun _ _ ↦ 0)
      let R₀ := fun a b c ↦ jacobiator testBracket a b c - dω₀ a b c
      let wr := reducedDisturbance testB (testB * testB)
        (show IsUnit (testB * testB) by rw [testB_def, mul_one]; exact isUnit_one)
        (WithLp.toLp 2 ((testB * testB) *ᵥ (RncB testB R₀ ξStar (xr t) t).ofLp))
      HasDerivAt xr (WithLp.toLp 2 (testAs *ᵥ (xr t).ofLp) +
        deltaProj testB (fun a b _ ↦ testBracket a b) ξStar (xr t) t + wr) t := by
    intro t _ _
    dsimp only
    have hδ0 : deltaProj testB (fun a b _ ↦ testBracket a b) ξStar (xr t) t = 0 := by
      rw [deltaProj_def, quatJacobi_eq_jacobiator]
      dsimp only [ξStar]
      rw [add_zero, hjac_self, map_zero]
    have hR0 : ∀ a : QuatVec (Fin 1),
        jacobiator testBracket a a a - ceDiff₂ testBracket (fun _ _ ↦ 0) a a a = 0 := fun a ↦ by
      rw [hjac_self, ceDiff₂_apply]
      simp [hx0]
    have hwr0 : reducedDisturbance testB (testB * testB)
        (show IsUnit (testB * testB) by rw [testB_def, mul_one]; exact isUnit_one)
        (WithLp.toLp 2 ((testB * testB) *ᵥ
          (RncB testB (fun a b c ↦ jacobiator testBracket a b c -
            ceDiff₂ testBracket (fun _ _ ↦ 0) a b c) ξStar (xr t) t).ofLp)) = 0 := by
      rw [reducedDisturbance_def, RncB_def]
      simp only [ξStar, add_zero, hR0, map_zero, WithLp.ofLp_zero, Matrix.mulVec_zero]
      simp
    have hAs : WithLp.toLp 2 (testAs *ᵥ (xr t).ofLp) =
        (-Real.exp (-t)) • ((1 / 10 : ℝ) • testE1) := by
      rw [testAs_def, Matrix.smul_mulVec, Matrix.one_mulVec]
      change (-1 : ℝ) • xr t = (-Real.exp (-t)) • ((1 / 10 : ℝ) • testE1)
      dsimp only [xr]
      rw [smul_smul, neg_one_mul]
    rw [hδ0, hwr0, add_zero, add_zero, hAs]
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact hexp.smul_const ((1 / 10 : ℝ) • testE1)
  obtain ⟨hV, hrad⟩ := testSystem_end_to_end_stability ξStar hξ xr zero_le_one
    hxr_cont hxr0_norm.le hxr_deriv
  exact ⟨hxr0_ne, hV, hrad⟩

/-- **Joint Reaching-Phase Verification on the Worked Test System (`sec:sim`, `thm:control`)**:
verifies `IsAlignedGain (testB * testB) (1 / 2)`, `IsPosDefGain testK`, and
`sliding_mode_control_reaching` on the worked test system with $B = C = G = 1$,
$K = \frac{1}{10}$, $M_0 = \frac{1}{10}$, $\varepsilon^* = \frac{5}{16}$, and $C_{\mathrm{nc}} =
\frac{2}{25}$. -/
theorem testSystem_sliding_reaching
    (ξStar : QuatVec (Fin 1) × ℝ → QuatVec (Fin 1) × QuatVec (Fin 1))
    (hξ : ∀ t y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16) ×ˢ
        Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16))
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (Lnom : QuatVec (Fin 1) → ℝ → QuatVec (Fin 1))
    (x : ℝ → QuatVec (Fin 1)) (w : ℝ → QuatVec (Fin 1)) (I : ℝ → QuatVec (Fin 1))
    (hcont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2 (testB *ᵥ (x τ).ofLp) -
        WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I τ)
      (Set.Icc 0 (‖WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) -
        WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I 0‖ / η₀)))
    (hx_in : ∀ t ∈ Set.Ioo 0
        (‖WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) -
          WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I 0‖ / η₀),
      x t ∈ Metric.closedBall (0 : QuatVec (Fin 1)) (1 / 10))
    (hx : ∀ t ∈ Set.Ioo 0
        (‖WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) -
          WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I 0‖ / η₀),
      (WithLp.toLp 2 (testB *ᵥ (x t).ofLp) -
        WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I t) ≠ 0 →
      let η := 1 * 1 * cBplus testB * Rmax (2 / 25) (1 / 10) (5 / 16) +
        (1 / 10) * 1 * (1 / 10) + η₀
      let s_t := WithLp.toLp 2 (testB *ᵥ (x t).ofLp) -
        WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I t
      let u_t := slidingControlLaw testB testB
        (show IsUnit (testB * testB) by rw [testB_def, mul_one]; exact isUnit_one)
        (fun _ _ _ ↦ 0) ξStar testK η (x t) s_t t
      HasDerivAt x (Lnom (x t) t +
        deltaProj testB (fun a b _ ↦ testBracket a b) ξStar (x t) t +
        WithLp.toLp 2 (testB *ᵥ u_t.ofLp) +
        WithLp.toLp 2 ((0 : Matrix (Fin 1) (Fin 1) ℍ) *ᵥ (w t).ofLp)) t)
    (hI : ∀ t ∈ Set.Ioo 0
        (‖WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) -
          WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I 0‖ / η₀),
      (WithLp.toLp 2 (testB *ᵥ (x t).ofLp) -
        WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I t) ≠ 0 →
      HasDerivAt I
        (WithLp.toLp 2 (testB *ᵥ (Lnom (x t) t +
          WithLp.toLp 2 ((0 : Matrix (Fin 1) (Fin 1) ℍ) *ᵥ (w t).ofLp)).ofLp)) t) :
    let η := 1 * 1 * cBplus testB * Rmax (2 / 25) (1 / 10) (5 / 16) +
      (1 / 10) * 1 * (1 / 10) + η₀
    let R₀ := fun a b c ↦ jacobiator testBracket a b c - (0 : QuatVec (Fin 1))
    let s : ℝ → QuatVec (Fin 1) :=
      fun τ ↦ WithLp.toLp 2 (testB *ᵥ (x τ).ofLp) -
        WithLp.toLp 2 (testB *ᵥ (x 0).ofLp) - I τ
    IsAlignedGain (testB * testB) (1 / 2) ∧ IsPosDefGain testK ∧
      (∀ t ∈ Set.Ioo 0 (‖s 0‖ / η₀), s t ≠ 0 →
        let sdot := -(η • quatSgn (s t)) - WithLp.toLp 2 (testK *ᵥ (s t).ofLp) +
          WithLp.toLp 2 ((testB * testB) *ᵥ (RncB testB R₀ ξStar (x t) t).ofLp)
        HasDerivAt s sdot t ∧
          HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖s τ‖ ^ 2) (quatInner (s t) sdot) t ∧
          quatInner (s t) sdot ≤ -η₀ * ‖s t‖) ∧
      (∃ Tstar ∈ Set.Icc 0 (‖s 0‖ / η₀), s Tstar = 0) := by
  dsimp only
  have hG : IsUnit (testB * testB) := by rw [testB_def, mul_one]; exact isUnit_one
  have hAlign : IsAlignedGain (testB * testB) (1 / 2) := by
    rw [isAlignedGain_def]
    refine ⟨by norm_num, fun v hv ↦ ?_⟩
    have hmul : (testB * testB)ᴴ * (testB * testB) = 1 := by
      rw [testB_def, mul_one, Matrix.conjTranspose_one, mul_one]
    rw [hmul, Matrix.one_mulVec]
    have hinner : (star v ⬝ᵥ v).re = ‖(WithLp.toLp 2 v : QuatVec (Fin 1))‖ ^ 2 := by
      rw [← quatInner_eq_re_star_dotProduct (WithLp.toLp 2 v) (WithLp.toLp 2 v), quatInner_self]
    have hne : (WithLp.toLp 2 v : QuatVec (Fin 1)) ≠ 0 := fun h0 ↦
      hv (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)
    have hpos : 0 < ‖(WithLp.toLp 2 v : QuatVec (Fin 1))‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  have hK : IsPosDefGain testK := by
    rw [isPosDefGain_def]
    intro v hv
    have hphi : phiMat testK = (1 / 10 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
      rw [testK_def, phiMat_smul, phiMat_one]
    have hsum : phiMat testK + (phiMat testK)ᵀ =
        (1 / 5 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) := by
      rw [hphi, Matrix.transpose_smul, Matrix.transpose_one, ← add_smul]
      norm_num
    rw [hsum, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul, inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hcB : opNormPhi testB ≤ 1 := by rw [testB_def]; exact opNormPhi_one_le
  have hR₀ : ∀ a b c : QuatVec (Fin 1),
      ‖jacobiator testBracket a b c - (0 : QuatVec (Fin 1))‖ ≤
        (2 / 25 : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ := fun a b c ↦ by
    rw [sub_zero]
    have hle := testBracket_jacobiator_bound a b c
    have hnn : 0 ≤ ‖a‖ * ‖b‖ * ‖c‖ := by positivity
    linarith
  have hreach := sliding_mode_control_reaching testB testB
    (0 : Matrix (Fin 1) (Fin 1) ℍ) testK testB_injective_mulVec hG hK
    testBracket (fun _ _ _ ↦ 0) ξStar Lnom x w I
    hcB hcB (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη₀
    hR₀ hcont hx_in (fun t _ ↦ hξ t (x t)) hx hI
  exact ⟨hAlign, hK, hreach⟩

end TestSystemEndToEnd

end Papers.arxiv_2605_28385
