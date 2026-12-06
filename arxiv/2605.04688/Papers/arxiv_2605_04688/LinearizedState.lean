module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.AdjointSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linearized Interface State System $(\delta X, \delta a)$, Linearity, and Joint Continuity

Linearized Carathéodory state system $(\delta X, \delta a)$ solving (`eq:linearized_X`)--
(`eq:linearized_ic`), uniqueness, linearity in the control perturbation $\delta u \in L^2(0, T;
\mathbb{R}^N)$, uniform $O(\|\delta u\|_{L^2})$ estimates, spatial Lipschitz regularity in
$s \in [0, 1]$, and joint continuity $(\delta X, \delta a) \in C([0, T] \times [0, 1];
\mathbb{R}^2 \times \mathbb{R}^2)$ (Proposition `prop:adjoint`, Step 1).

## Main declarations

* `Papers.arxiv_2605_04688.linStatePos`, `Papers.arxiv_2605_04688.linStateTan`,
  `Papers.arxiv_2605_04688.linState_unique`: unique Carathéodory solution $(\delta X, \delta a)$
  of (`eq:linearized_X`)--(`eq:linearized_ic`), together with integral and almost-everywhere
  differential equations.
* `Papers.arxiv_2605_04688.linStatePos_add`, `Papers.arxiv_2605_04688.linStatePos_smul`,
  `Papers.arxiv_2605_04688.linStateTan_add`, `Papers.arxiv_2605_04688.linStateTan_smul`:
  linearity of $(\delta X, \delta a)$ with respect to $\delta u$.
* `Papers.arxiv_2605_04688.linStatePosBoundU`, `Papers.arxiv_2605_04688.linStateTanBoundU`,
  `Papers.arxiv_2605_04688.norm_linStatePos_le`, `Papers.arxiv_2605_04688.norm_linStateTan_le`:
  uniform $O(\|\delta u\|_{L^2})$ bounds on $[0, T] \times [0, 1]$.
* `Papers.arxiv_2605_04688.exists_linState_space_lipschitz`,
  `Papers.arxiv_2605_04688.continuousOn_linStatePos`,
  `Papers.arxiv_2605_04688.continuousOn_linStateTan`,
  `Papers.arxiv_2605_04688.continuousOn_linStatePair`: spatial Lipschitz continuity and joint
  continuity on $[0, T] \times [0, 1]$.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 3.2 (Proposition 3.8 (`prop:adjoint`) Step 1, lines 570--583).

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

section Helpers

private lemma add_sub_add_eq {G : Type*} [AddCommGroup G] (a b c d : G) :
    (a + b) - (c + d) = (a - c) + (b - d) := by abel

private lemma add_add_add_comm_eq {G : Type*} [AddCommGroup G] (a b c d : G) :
    (a + b) + (c + d) = (a + c) + (b + d) := by abel

private lemma add_three_comm_eq {G : Type*} [AddCommGroup G] (a₁ a₂ b₁ b₂ c₁ c₂ : G) :
    (a₁ + a₂) + ((b₁ + b₂) + (c₁ + c₂)) = (a₁ + (b₁ + c₁)) + (a₂ + (b₂ + c₂)) := by abel

private lemma clm_sub_split {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L₁ L₂ : E →L[ℝ] F) (v₁ v₂ : E) :
    L₁ v₁ - L₂ v₂ = L₁ (v₁ - v₂) + (L₁ - L₂) v₂ := by
  rw [map_sub, sub_apply]; abel

private lemma sub_add_of_add_eq_fwd {G : Type*} [AddCommGroup G] (x y z : G) (h : x + y = z) :
    z - x = y := by
  rw [← h]; abel

private lemma integrableOn_clm_apply_continuousOn {T : ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL_meas : AEStronglyMeasurable L (volume.restrict (Icc 0 T)))
    (hL_int : IntegrableOn (fun t ↦ ‖L t‖) (Icc 0 T))
    (hy : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun t ↦ L t (y t)) (Icc 0 T) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ L t (y t)) (volume.restrict (Icc 0 T)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hL_meas.prodMk (hy.aestronglyMeasurable measurableSet_Icc))
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  refine Integrable.mono' (hL_int.mul_const (max My 0)) hmeas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun t ht ↦ ?_
  exact ((L t).le_opNorm (y t)).trans
    (mul_le_mul_of_nonneg_left ((hMy t ht).trans (le_max_left My 0)) (norm_nonneg (L t)))

private lemma exp_integral_velJacobian_ext_fwd_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    Real.exp (∫ τ in (0 : ℝ)..t,
      ‖velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)‖) ≤
      adjointQBoundU Ω h u := by
  rw [adjointQBoundU_def]
  refine Real.exp_le_exp.mpr ?_
  obtain ⟨_, hk_int⟩ := aestronglyMeasurable_and_integrableOn_velJacobian_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hk_int.mono_set hsub)
  have hu_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (((integrableOn_norm_control u).mono_set hsub).const_mul (Real.sqrt N * basisConst Ω h 2))
  have h1 : (∫ τ in (0 : ℝ)..t,
      ‖velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)‖) ≤
      ∫ τ in (0 : ℝ)..t, Real.sqrt N * basisConst Ω h 2 * ‖u τ‖ := by
    refine intervalIntegral.integral_mono_on ht.1 hk_i hu_i fun τ hτ ↦ ?_
    have hcl := statePos_mem_closure hΩ hb hT u hγ (hsub hτ) hs
    rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl]
    exact norm_velJacobian_le hΩ hb (u τ) hcl
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u)))
    (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))

private lemma eqOn_forwardSol_of_ae_eq {T : ℝ} (hT : 0 ≤ T)
    {f₁ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {k : ℝ → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (x₂ g₂ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hf₁ : ODE.IsCaratheodoryLipschitzOn f₁ 0 T k)
    (hx₂_cont : ContinuousOn x₂ (Icc 0 T)) (hg₂_int : IntegrableOn g₂ (Icc 0 T))
    (hx₂_sol : ∀ r ∈ Icc 0 T, x₂ r = x₀ + ∫ τ in (0 : ℝ)..r, g₂ τ)
    (hae : ∀ᵐ τ ∂volume.restrict (Icc 0 T), f₁ τ (x₂ τ) = g₂ τ) :
    EqOn (hf₁.forwardSol x₀) x₂ (Icc 0 T) := by
  intro t ht
  have hx₂0 : x₂ 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx₂_sol 0 ⟨le_rfl, hT⟩
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun τ _ ↦ g₂ τ) hf₁
    (hf₁.continuousOn_forwardSol x₀) hx₂_cont hg₂_int
    (fun r hr ↦ by
      rw [hf₁.forwardSol_initial]
      exact hf₁.forwardSol_eq_add_intervalIntegral x₀ r hr)
    (fun r hr ↦ by rw [hx₂0]; exact hx₂_sol r hr) t ht
  rw [hf₁.forwardSol_initial, hx₂0, sub_self, norm_zero, zero_add] at hgr
  have h0 : ∫ τ in (0 : ℝ)..t, ‖f₁ τ (x₂ τ) - g₂ τ‖ = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine integral_eq_zero_of_ae ?_
    have hsub : Ioc 0 t ⊆ Icc 0 T := (Ioc_subset_Icc_self).trans (Icc_subset_Icc_right ht.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with τ hτ
    rw [hτ, sub_self, norm_zero]
    rfl
  rw [h0, zero_mul] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Quantitative forward $L^1$-Grönwall comparison along `statePos` for Carathéodory ODEs with
Lipschitz weight $\|J\nabla_x^2 \psi(t, X(t, s))\|_{\mathrm{op}}$. -/
theorem norm_linState_forwardSol_sub_le_of_ae {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1)
    (f₁ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (x₂ g₂ : ℝ → EuclideanSpace ℝ (Fin 2))
    (C₀ A B : ℝ) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf₁ : ODE.IsCaratheodoryLipschitzOn f₁ 0 T
      (fun τ ↦ ‖velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)‖))
    (hx₂_cont : ContinuousOn x₂ (Icc 0 T)) (hg₂_int : IntegrableOn g₂ (Icc 0 T))
    (hx₂_sol : ∀ r ∈ Icc 0 T, x₂ r = x₂ 0 + ∫ τ in (0 : ℝ)..r, g₂ τ)
    (hinit : ‖x₀ - x₂ 0‖ ≤ C₀)
    (hle : ∀ᵐ τ ∂volume.restrict (Icc 0 T),
      ‖f₁ τ (x₂ τ) - g₂ τ‖ ≤ A * ‖u τ‖ + B * ‖δu τ‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖hf₁.forwardSol x₀ t - x₂ t‖ ≤
      (C₀ + A * Real.sqrt T * ‖u‖ + B * Real.sqrt T * ‖δu‖) * adjointQBoundU Ω h u := by
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun τ _ ↦ g₂ τ) hf₁
    (hf₁.continuousOn_forwardSol x₀) hx₂_cont hg₂_int
    (fun r hr ↦ by
      rw [hf₁.forwardSol_initial]
      exact hf₁.forwardSol_eq_add_intervalIntegral x₀ r hr)
    hx₂_sol t ht
  rw [hf₁.forwardSol_initial] at hgr
  have hdiff_int : IntegrableOn (fun τ ↦ ‖f₁ τ (x₂ τ) - g₂ τ‖) (Icc 0 T) :=
    ((hf₁.integrableOn_comp hx₂_cont).sub hg₂_int).norm
  have hdom_u : IntegrableOn (fun τ ↦ A * ‖u τ‖) (Icc 0 T) :=
    (integrableOn_norm_control u).const_mul A
  have hdom_du : IntegrableOn (fun τ ↦ B * ‖δu τ‖) (Icc 0 T) :=
    (integrableOn_norm_control δu).const_mul B
  have hint_t : (∫ τ in (0 : ℝ)..t, ‖f₁ τ (x₂ τ) - g₂ τ‖) ≤
      ∫ τ in (0 : ℝ)..T, ‖f₁ τ (x₂ τ) - g₂ τ‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdiff_int)
  have hint_T : (∫ τ in (0 : ℝ)..T, ‖f₁ τ (x₂ τ) - g₂ τ‖) ≤
      A * Real.sqrt T * ‖u‖ + B * Real.sqrt T * ‖δu‖ := by
    have hmono : (∫ x in Icc 0 T, ‖f₁ x (x₂ x) - g₂ x‖) ≤
        ∫ x in Icc 0 T, (A * ‖u x‖ + B * ‖δu x‖) :=
      integral_mono_ae hdiff_int (Integrable.add hdom_u hdom_du) hle
    rw [integral_add hdom_u hdom_du, integral_const_mul, integral_const_mul,
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
      ← intervalIntegral.integral_of_le hT] at hmono
    have hu_cs := mul_le_mul_of_nonneg_left (integral_norm_control_le hT u) hA
    have hdu_cs := mul_le_mul_of_nonneg_left (integral_norm_control_le hT δu) hB
    linarith
  have hsum_le : ‖x₀ - x₂ 0‖ + (∫ τ in (0 : ℝ)..t, ‖f₁ τ (x₂ τ) - g₂ τ‖) ≤
      C₀ + A * Real.sqrt T * ‖u‖ + B * Real.sqrt T * ‖δu‖ := by
    linarith [hint_t.trans hint_T]
  refine hgr.trans (mul_le_mul hsum_le
    (exp_integral_velJacobian_ext_fwd_le hΩ hb hT u hγ ht hs) (Real.exp_nonneg _) ?_)
  exact add_nonneg
    (add_nonneg hC₀ (mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) (norm_nonneg _)))
    (mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (norm_nonneg _))

private lemma norm_sum_streamVelocity_le_cl {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖∑ k : Fin N, v k • streamVelocity (h k) x‖ ≤ Real.sqrt N * basisConst Ω h 1 * ‖v‖ := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hvel_eq : ∑ k : Fin N, v k • streamVelocity (h k) x =
      symplecticJ (gradient (fun y ↦ ∑ k : Fin N, v k * h k y) x) := by
    have hfd : HasFDerivAt (fun y ↦ ∑ k : Fin N, v k * h k y)
        (InnerProductSpace.toDual ℝ _ (∑ k : Fin N, v k • gradient (h k) x)) x := by
      rw [map_sum]
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      rw [map_smul]
      exact (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).differentiableAt
        (by simp)).hasGradientAt.hasFDerivAt.const_mul (v k)
    have hgrad : gradient (fun y ↦ ∑ k : Fin N, v k * h k y) x =
        ∑ k : Fin N, v k • gradient (h k) x := by
      simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient
    rw [hgrad, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [streamVelocity_def, map_smul]
  rw [hvel_eq, norm_symplecticJ]
  exact norm_gradient_streamFun_le hΩ hb v hx

end Helpers

/-! ### Linearized state system $(\delta X, \delta a)$, linearity, bounds, and continuity -/

section LinearizedState

/-- Forward $L^1$-Carathéodory-Lipschitz property for the linearized position ODE
(`eq:linearized_X`). -/
theorem isCaratheodoryLipschitzOn_linStatePos {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t z ↦ velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s) z +
        extVelocityField hΩ hb δu t (statePos hΩ hb hT u γ₀ t s))
      0 T (fun t ↦ ‖velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)‖) := by
  obtain ⟨hmeas, hint⟩ := aestronglyMeasurable_and_integrableOn_velJacobian_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  have hf_du := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT δu).choose_spec.2
  exact ODE.isCaratheodoryLipschitzOn_linear hT hmeas hint
    (hf_du.integrableOn_comp (continuousOn_statePos_time hΩ hb hT u γ₀ s))

/-- Linearized interface position $\delta X(t, s)$ solving
$\partial_t \delta X = J\nabla_x^2 \psi(t, X)\,\delta X + \sum_{k=1}^N \delta u_k(t) J\nabla h_k(X)$
with $\delta X(0, s) = 0$ (`eq:linearized_X`, `eq:linearized_ic`). -/
@[nolint defsWithUnderscore]
noncomputable def linStatePos {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s).forwardSol 0 t

/-- Definitional unfolding of `linStatePos`. -/
lemma linStatePos_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    linStatePos hΩ hb hT u δu γ₀ t s =
      (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s).forwardSol 0 t := by
  rw [linStatePos]

@[simp]
theorem linStatePos_zero {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    linStatePos hΩ hb hT u δu γ₀ 0 s = 0 :=
  (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s).forwardSol_initial 0

/-- Time continuity of $t \mapsto \delta X(t, s)$ on $[0, T]$. -/
theorem continuousOn_linStatePos_time {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ContinuousOn (fun t ↦ linStatePos hΩ hb hT u δu γ₀ t s) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s).continuousOn_forwardSol 0

/-- Absolute continuity of $t \mapsto \delta X(t, s)$ on $[0, T]$. -/
theorem absolutelyContinuousOnInterval_linStatePos {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ linStatePos hΩ hb hT u δu γ₀ t s) 0 T := by
  let hf := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s
  exact hf.absolutelyContinuousOnInterval_forwardSol 0

/-- Extended integral equation for `linStatePos` on $[0, T]$. -/
theorem linStatePos_eq_intervalIntegral_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    linStatePos hΩ hb hT u δu γ₀ t s =
      ∫ τ in (0 : ℝ)..t,
        (velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (linStatePos hΩ hb hT u δu γ₀ τ s) +
        extVelocityField hΩ hb δu τ (statePos hΩ hb hT u γ₀ τ s)) := by
  let hf := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s
  have h1 := hf.forwardSol_eq_add_intervalIntegral 0 t ht
  rw [linStatePos_def, h1, zero_add]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [← linStatePos_def]

/-- Integral equation for `linStatePos` on $[0, T] \times [0, 1]$ (`eq:linearized_X`,
`eq:linearized_ic`). -/
theorem linStatePos_eq_intervalIntegral {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    linStatePos hΩ hb hT u δu γ₀ t s =
      ∫ τ in (0 : ℝ)..t,
        (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (linStatePos hΩ hb hT u δu γ₀ τ s) +
        ∑ k : Fin N, δu τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s)) := by
  rw [linStatePos_eq_intervalIntegral_ext hΩ hb hT u δu γ₀ s ht]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  have hcl := statePos_mem_closure hΩ hb hT u hγ ⟨hτ.1, hτ.2.trans ht.2⟩ hs
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
    extVelocityField_eq_on_closure hΩ hb δu τ hcl]

/-- Almost-everywhere differential equation for `linStatePos` (`eq:linearized_X`). -/
theorem ae_hasDerivAt_linStatePos {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun τ ↦ linStatePos hΩ hb hT u δu γ₀ τ s)
        (velJacobian h (u t) (statePos hΩ hb hT u γ₀ t s)
          (linStatePos hΩ hb hT u δu γ₀ t s) +
        ∑ k : Fin N, δu t k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)) t := by
  let hf := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s
  have hderiv := hf.ae_hasDerivAt_forwardSol 0
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with t ht hmem
  have hcl := statePos_mem_closure hΩ hb hT u hγ hmem hs
  have ht' := ht hmem
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u t) hcl,
    extVelocityField_eq_on_closure hΩ hb δu t hcl] at ht'
  exact ht'

/-- Bochner integrability on $[0, T]$ of the extended forcing term in the linearized tangent ODE
(`eq:linearized_a`). -/
theorem integrableOn_linStateTan_forcing_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IntegrableOn (fun t ↦
      velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
        (stateTan hΩ hb hT u γ₀ t s) (linStatePos hΩ hb hT u δu γ₀ t s) +
      velJacobian (extBasis hΩ hb) (δu t) (statePos hΩ hb hT u γ₀ t s)
        (stateTan hΩ hb hT u γ₀ t s)) (Icc 0 T) := by
  obtain ⟨hB_meas, hB_int⟩ := aestronglyMeasurable_and_integrableOn_velThirdOrder_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s) (continuousOn_stateTan_time hΩ hb hT u γ₀ s)
  obtain ⟨hJ_meas, hJ_int⟩ := aestronglyMeasurable_and_integrableOn_velJacobian_ext hΩ hb δu
    (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  exact (integrableOn_clm_apply_continuousOn hB_meas hB_int
    (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s)).add
    (integrableOn_clm_apply_continuousOn hJ_meas hJ_int
      (continuousOn_stateTan_time hΩ hb hT u γ₀ s))

/-- Forward $L^1$-Carathéodory-Lipschitz property for the linearized tangent ODE
(`eq:linearized_a`). -/
theorem isCaratheodoryLipschitzOn_linStateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t w ↦ velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s) w +
        (velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
          (stateTan hΩ hb hT u γ₀ t s) (linStatePos hΩ hb hT u δu γ₀ t s) +
        velJacobian (extBasis hΩ hb) (δu t) (statePos hΩ hb hT u γ₀ t s)
          (stateTan hΩ hb hT u γ₀ t s)))
      0 T (fun t ↦ ‖velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)‖) := by
  obtain ⟨hmeas, hint⟩ := aestronglyMeasurable_and_integrableOn_velJacobian_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  exact ODE.isCaratheodoryLipschitzOn_linear hT hmeas hint
    (integrableOn_linStateTan_forcing_ext hΩ hb hT u δu γ₀ s)

/-- Linearized interface tangent $\delta a(t, s)$ solving
$\partial_t \delta a = J\nabla_x^2 \psi(t, X)\,\delta a + J\nabla_x^3 \psi(t, X)[\delta X, a] +
\sum_{k=1}^N \delta u_k(t) J\nabla_x^2 h_k(X)\,a$ with $\delta a(0, s) = 0$ (`eq:linearized_a`,
`eq:linearized_ic`). -/
@[nolint defsWithUnderscore]
noncomputable def linStateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s).forwardSol 0 t

/-- Definitional unfolding of `linStateTan`. -/
lemma linStateTan_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    linStateTan hΩ hb hT u δu γ₀ t s =
      (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s).forwardSol 0 t := by
  rw [linStateTan]

@[simp]
theorem linStateTan_zero {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    linStateTan hΩ hb hT u δu γ₀ 0 s = 0 :=
  (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s).forwardSol_initial 0

/-- Time continuity of $t \mapsto \delta a(t, s)$ on $[0, T]$. -/
theorem continuousOn_linStateTan_time {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ContinuousOn (fun t ↦ linStateTan hΩ hb hT u δu γ₀ t s) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s).continuousOn_forwardSol 0

/-- Absolute continuity of $t \mapsto \delta a(t, s)$ on $[0, T]$. -/
theorem absolutelyContinuousOnInterval_linStateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ linStateTan hΩ hb hT u δu γ₀ t s) 0 T := by
  let hf := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s
  exact hf.absolutelyContinuousOnInterval_forwardSol 0

/-- Extended integral equation for `linStateTan` on $[0, T]$. -/
theorem linStateTan_eq_intervalIntegral_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    linStateTan hΩ hb hT u δu γ₀ t s =
      ∫ τ in (0 : ℝ)..t,
        (velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (linStateTan hΩ hb hT u δu γ₀ τ s) +
        (velThirdOrder (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s) (linStatePos hΩ hb hT u δu γ₀ τ s) +
        velJacobian (extBasis hΩ hb) (δu τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s))) := by
  let hf := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s
  have h1 := hf.forwardSol_eq_add_intervalIntegral 0 t ht
  rw [linStateTan_def, h1, zero_add]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [← linStateTan_def]

/-- Integral equation for `linStateTan` on $[0, T] \times [0, 1]$ (`eq:linearized_a`,
`eq:linearized_ic`). -/
theorem linStateTan_eq_intervalIntegral {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    linStateTan hΩ hb hT u δu γ₀ t s =
      ∫ τ in (0 : ℝ)..t,
        (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (linStateTan hΩ hb hT u δu γ₀ τ s) +
        (velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s) (linStatePos hΩ hb hT u δu γ₀ τ s) +
        velJacobian h (δu τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s))) := by
  rw [linStateTan_eq_intervalIntegral_ext hΩ hb hT u δu γ₀ s ht]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  have hcl := statePos_mem_closure hΩ hb hT u hγ ⟨hτ.1, hτ.2.trans ht.2⟩ hs
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
    velThirdOrder_extBasis_eq_on_closure hΩ hb (u τ) hcl,
    velJacobian_extBasis_eq_on_closure hΩ hb (δu τ) hcl]

/-- Almost-everywhere differential equation for `linStateTan` (`eq:linearized_a`). -/
theorem ae_hasDerivAt_linStateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun τ ↦ linStateTan hΩ hb hT u δu γ₀ τ s)
        (velJacobian h (u t) (statePos hΩ hb hT u γ₀ t s)
          (linStateTan hΩ hb hT u δu γ₀ t s) +
        (velThirdOrder h (u t) (statePos hΩ hb hT u γ₀ t s)
          (stateTan hΩ hb hT u γ₀ t s) (linStatePos hΩ hb hT u δu γ₀ t s) +
        velJacobian h (δu t) (statePos hΩ hb hT u γ₀ t s)
          (stateTan hΩ hb hT u γ₀ t s))) t := by
  let hf := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s
  have hderiv := hf.ae_hasDerivAt_forwardSol 0
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with t ht hmem
  have hcl := statePos_mem_closure hΩ hb hT u hγ hmem hs
  have ht' := ht hmem
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u t) hcl,
    velThirdOrder_extBasis_eq_on_closure hΩ hb (u t) hcl,
    velJacobian_extBasis_eq_on_closure hΩ hb (δu t) hcl] at ht'
  exact ht'

/-- Uniqueness of the linearized Carathéodory state system (`eq:linearized_X`)--
(`eq:linearized_ic`). -/
theorem linState_unique {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1)
    {dX da : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdX_cont : ContinuousOn dX (Icc 0 T)) (hda_cont : ContinuousOn da (Icc 0 T))
    (hdX_sol : ∀ t ∈ Icc 0 T,
      dX t = ∫ τ in (0 : ℝ)..t,
        (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (dX τ) +
        ∑ k : Fin N, δu τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s)))
    (hda_sol : ∀ t ∈ Icc 0 T,
      da t = ∫ τ in (0 : ℝ)..t,
        (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (da τ) +
        (velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s) (dX τ) +
        velJacobian h (δu τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s)))) :
    EqOn dX (fun t ↦ linStatePos hΩ hb hT u δu γ₀ t s) (Icc 0 T) ∧
      EqOn da (fun t ↦ linStateTan hΩ hb hT u δu γ₀ t s) (Icc 0 T) := by
  let hfX := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s
  let hfa := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s
  have hdX_eq : EqOn dX (fun t ↦ linStatePos hΩ hb hT u δu γ₀ t s) (Icc 0 T) := by
    refine hfX.eqOn_forwardSol_of_eq_add_intervalIntegral hdX_cont fun t ht ↦ ?_
    rw [zero_add, hdX_sol t ht]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    have hcl := statePos_mem_closure hΩ hb hT u hγ ⟨hτ.1, hτ.2.trans ht.2⟩ hs
    rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
      extVelocityField_eq_on_closure hΩ hb δu τ hcl]
  refine ⟨hdX_eq, hfa.eqOn_forwardSol_of_eq_add_intervalIntegral hda_cont fun t ht ↦ ?_⟩
  rw [zero_add, hda_sol t ht]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
  have hcl := statePos_mem_closure hΩ hb hT u hγ hτT hs
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
    velThirdOrder_extBasis_eq_on_closure hΩ hb (u τ) hcl,
    velJacobian_extBasis_eq_on_closure hΩ hb (δu τ) hcl, hdX_eq hτT]

/-- Additivity of `linStatePos` in the control perturbation $\delta u$ on $[0, T]$. -/
theorem linStatePos_add {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu₁ δu₂ : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    linStatePos hΩ hb hT u (δu₁ + δu₂) γ₀ t s =
      linStatePos hΩ hb hT u δu₁ γ₀ t s + linStatePos hΩ hb hT u δu₂ γ₀ t s := by
  let hf₁ := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu₁ γ₀ s
  let hf₂ := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu₂ γ₀ s
  let g₁ := fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
    (linStatePos hΩ hb hT u δu₁ γ₀ τ s) + extVelocityField hΩ hb δu₁ τ (statePos hΩ hb hT u γ₀ τ s)
  let g₂ := fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
    (linStatePos hΩ hb hT u δu₂ γ₀ τ s) + extVelocityField hΩ hb δu₂ τ (statePos hΩ hb hT u γ₀ τ s)
  have hg₁_int := hf₁.integrableOn_comp (continuousOn_linStatePos_time hΩ hb hT u δu₁ γ₀ s)
  have hg₂_int := hf₂.integrableOn_comp (continuousOn_linStatePos_time hΩ hb hT u δu₂ γ₀ s)
  rw [linStatePos_def hΩ hb hT u (δu₁ + δu₂)]
  refine eqOn_forwardSol_of_ae_eq hT 0
    (fun r ↦ linStatePos hΩ hb hT u δu₁ γ₀ r s + linStatePos hΩ hb hT u δu₂ γ₀ r s)
    (fun τ ↦ g₁ τ + g₂ τ)
    (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u (δu₁ + δu₂) γ₀ s)
    ((continuousOn_linStatePos_time hΩ hb hT u δu₁ γ₀ s).add
      (continuousOn_linStatePos_time hΩ hb hT u δu₂ γ₀ s))
    (hg₁_int.add hg₂_int)
    (fun r hr ↦ by
      have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
      have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hg₁_int.mono_set hsub)
      have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hg₂_int.mono_set hsub)
      rw [zero_add, linStatePos_eq_intervalIntegral_ext hΩ hb hT u δu₁ γ₀ s hr,
        linStatePos_eq_intervalIntegral_ext hΩ hb hT u δu₂ γ₀ s hr,
        ← intervalIntegral.integral_add hi₁ hi₂])
    ?_ ht
  filter_upwards [Lp.coeFn_add δu₁ δu₂] with τ hτ
  dsimp only [g₁, g₂]
  have hv : extVelocityField hΩ hb (δu₁ + δu₂) τ (statePos hΩ hb hT u γ₀ τ s) =
      extVelocityField hΩ hb δu₁ τ (statePos hΩ hb hT u γ₀ τ s) +
      extVelocityField hΩ hb δu₂ τ (statePos hΩ hb hT u γ₀ τ s) := by
    rw [extVelocityField_def, extVelocityField_def, extVelocityField_def, hτ, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.add_apply, add_smul]
  rw [map_add, hv]
  exact add_add_add_comm_eq _ _ _ _

/-- Scalar homogeneity of `linStatePos` in the control perturbation $\delta u$ on $[0, T]$. -/
theorem linStatePos_smul {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (c : ℝ) (δu : ControlSpace N T)
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    linStatePos hΩ hb hT u (c • δu) γ₀ t s = c • linStatePos hΩ hb hT u δu γ₀ t s := by
  let hf := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s
  let g := fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
    (linStatePos hΩ hb hT u δu γ₀ τ s) + extVelocityField hΩ hb δu τ (statePos hΩ hb hT u γ₀ τ s)
  have hg_int := hf.integrableOn_comp (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s)
  rw [linStatePos_def hΩ hb hT u (c • δu)]
  refine eqOn_forwardSol_of_ae_eq hT 0
    (fun r ↦ c • linStatePos hΩ hb hT u δu γ₀ r s) (fun τ ↦ c • g τ)
    (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u (c • δu) γ₀ s)
    ((continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s).const_smul c) (hg_int.smul c)
    (fun r hr ↦ by
      rw [zero_add, linStatePos_eq_intervalIntegral_ext hΩ hb hT u δu γ₀ s hr,
        ← intervalIntegral.integral_smul])
    ?_ ht
  filter_upwards [Lp.coeFn_smul c δu] with τ hτ
  dsimp only [g]
  have hv : extVelocityField hΩ hb (c • δu) τ (statePos hΩ hb hT u γ₀ τ s) =
      c • extVelocityField hΩ hb δu τ (statePos hΩ hb hT u γ₀ τ s) := by
    rw [extVelocityField_def, extVelocityField_def, hτ, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
  rw [map_smul, smul_add, hv]

/-- Zero-perturbation vanishing of `linStatePos` on $[0, T]$. -/
theorem linStatePos_zero_control {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    linStatePos hΩ hb hT u 0 γ₀ t s = 0 := by
  simpa using linStatePos_smul hΩ hb hT u 0 0 γ₀ s ht

/-- Additivity of `linStateTan` in the control perturbation $\delta u$ on $[0, T]$. -/
theorem linStateTan_add {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu₁ δu₂ : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    linStateTan hΩ hb hT u (δu₁ + δu₂) γ₀ t s =
      linStateTan hΩ hb hT u δu₁ γ₀ t s + linStateTan hΩ hb hT u δu₂ γ₀ t s := by
  let hf₁ := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu₁ γ₀ s
  let hf₂ := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu₂ γ₀ s
  let g₁ := fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
      (linStateTan hΩ hb hT u δu₁ γ₀ τ s) +
    (velThirdOrder (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
      (stateTan hΩ hb hT u γ₀ τ s) (linStatePos hΩ hb hT u δu₁ γ₀ τ s) +
    velJacobian (extBasis hΩ hb) (δu₁ τ) (statePos hΩ hb hT u γ₀ τ s)
      (stateTan hΩ hb hT u γ₀ τ s))
  let g₂ := fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
      (linStateTan hΩ hb hT u δu₂ γ₀ τ s) +
    (velThirdOrder (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
      (stateTan hΩ hb hT u γ₀ τ s) (linStatePos hΩ hb hT u δu₂ γ₀ τ s) +
    velJacobian (extBasis hΩ hb) (δu₂ τ) (statePos hΩ hb hT u γ₀ τ s)
      (stateTan hΩ hb hT u γ₀ τ s))
  have hg₁_int := hf₁.integrableOn_comp (continuousOn_linStateTan_time hΩ hb hT u δu₁ γ₀ s)
  have hg₂_int := hf₂.integrableOn_comp (continuousOn_linStateTan_time hΩ hb hT u δu₂ γ₀ s)
  rw [linStateTan_def hΩ hb hT u (δu₁ + δu₂)]
  refine eqOn_forwardSol_of_ae_eq hT 0
    (fun r ↦ linStateTan hΩ hb hT u δu₁ γ₀ r s + linStateTan hΩ hb hT u δu₂ γ₀ r s)
    (fun τ ↦ g₁ τ + g₂ τ)
    (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u (δu₁ + δu₂) γ₀ s)
    ((continuousOn_linStateTan_time hΩ hb hT u δu₁ γ₀ s).add
      (continuousOn_linStateTan_time hΩ hb hT u δu₂ γ₀ s))
    (hg₁_int.add hg₂_int)
    (fun r hr ↦ by
      have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
      have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hg₁_int.mono_set hsub)
      have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hg₂_int.mono_set hsub)
      rw [zero_add, linStateTan_eq_intervalIntegral_ext hΩ hb hT u δu₁ γ₀ s hr,
        linStateTan_eq_intervalIntegral_ext hΩ hb hT u δu₂ γ₀ s hr,
        ← intervalIntegral.integral_add hi₁ hi₂])
    ?_ ht
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add δu₁ δu₂)] with τ hτ hτT
  dsimp only [g₁, g₂]
  have hjac : velJacobian (extBasis hΩ hb) ((δu₁ + δu₂) τ) (statePos hΩ hb hT u γ₀ τ s) =
      velJacobian (extBasis hΩ hb) (δu₁ τ) (statePos hΩ hb hT u γ₀ τ s) +
      velJacobian (extBasis hΩ hb) (δu₂ τ) (statePos hΩ hb hT u γ₀ τ s) := by
    rw [hτ hτT, Pi.add_apply, velJacobian_def, velJacobian_def, velJacobian_def,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.add_apply, add_smul]
  rw [linStatePos_add hΩ hb hT u δu₁ δu₂ γ₀ s hτT, map_add, map_add, hjac, add_apply]
  exact add_three_comm_eq _ _ _ _ _ _

/-- Scalar homogeneity of `linStateTan` in the control perturbation $\delta u$ on $[0, T]$. -/
theorem linStateTan_smul {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (c : ℝ) (δu : ControlSpace N T)
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    linStateTan hΩ hb hT u (c • δu) γ₀ t s = c • linStateTan hΩ hb hT u δu γ₀ t s := by
  let hf := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s
  let g := fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
      (linStateTan hΩ hb hT u δu γ₀ τ s) +
    (velThirdOrder (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
      (stateTan hΩ hb hT u γ₀ τ s) (linStatePos hΩ hb hT u δu γ₀ τ s) +
    velJacobian (extBasis hΩ hb) (δu τ) (statePos hΩ hb hT u γ₀ τ s)
      (stateTan hΩ hb hT u γ₀ τ s))
  have hg_int := hf.integrableOn_comp (continuousOn_linStateTan_time hΩ hb hT u δu γ₀ s)
  rw [linStateTan_def hΩ hb hT u (c • δu)]
  refine eqOn_forwardSol_of_ae_eq hT 0
    (fun r ↦ c • linStateTan hΩ hb hT u δu γ₀ r s) (fun τ ↦ c • g τ)
    (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u (c • δu) γ₀ s)
    ((continuousOn_linStateTan_time hΩ hb hT u δu γ₀ s).const_smul c) (hg_int.smul c)
    (fun r hr ↦ by
      rw [zero_add, linStateTan_eq_intervalIntegral_ext hΩ hb hT u δu γ₀ s hr,
        ← intervalIntegral.integral_smul])
    ?_ ht
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c δu)] with τ hτ hτT
  dsimp only [g]
  have hjac : velJacobian (extBasis hΩ hb) ((c • δu) τ) (statePos hΩ hb hT u γ₀ τ s) =
      c • velJacobian (extBasis hΩ hb) (δu τ) (statePos hΩ hb hT u γ₀ τ s) := by
    rw [hτ hτT, Pi.smul_apply, velJacobian_def, velJacobian_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
  rw [linStatePos_smul hΩ hb hT u c δu γ₀ s hτT, map_smul, map_smul, hjac, smul_apply,
    smul_add, smul_add]

/-- Zero-perturbation vanishing of `linStateTan` on $[0, T]$. -/
theorem linStateTan_zero_control {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    linStateTan hΩ hb hT u 0 γ₀ t s = 0 := by
  simpa using linStateTan_smul hΩ hb hT u 0 0 γ₀ s ht

/-- Uniform $u$-dependent operator factor for `linStatePos`:
$L_{\delta X}(u) = \sqrt{N}\,B^{(1)}\,\sqrt{T}\,M_q(u)$. -/
@[nolint defsWithUnderscore]
noncomputable def linStatePosBoundU (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (u : ControlSpace N T) : ℝ :=
  Real.sqrt N * basisConst Ω h 1 * Real.sqrt T * adjointQBoundU Ω h u

/-- Definitional unfolding of `linStatePosBoundU`. -/
lemma linStatePosBoundU_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (u : ControlSpace N T) :
    linStatePosBoundU Ω h u =
      Real.sqrt N * basisConst Ω h 1 * Real.sqrt T * adjointQBoundU Ω h u := by
  rw [linStatePosBoundU]

/-- Uniform $u$-dependent operator factor for `linStateTan`. -/
@[nolint defsWithUnderscore]
noncomputable def linStateTanBoundU (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (u : ControlSpace N T) : ℝ :=
  (Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * linStatePosBoundU Ω h u *
      Real.sqrt T * ‖u‖ +
    Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * Real.sqrt T) *
    adjointQBoundU Ω h u

/-- Definitional unfolding of `linStateTanBoundU`. -/
lemma linStateTanBoundU_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (u : ControlSpace N T) :
    linStateTanBoundU Ω h γ₀ u =
      (Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * linStatePosBoundU Ω h u *
          Real.sqrt T * ‖u‖ +
        Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * Real.sqrt T) *
        adjointQBoundU Ω h u := by
  rw [linStateTanBoundU]

/-- **Uniform $O(\|\delta u\|_{L^2})$ bound on `linStatePos`**:
$|\delta X(t, s)| \le L_{\delta X}(u)\,\|\delta u\|_{L^2}$ on $[0, T] \times [0, 1]$. -/
theorem norm_linStatePos_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖linStatePos hΩ hb hT u δu γ₀ t s‖ ≤ linStatePosBoundU Ω h u * ‖δu‖ := by
  rw [linStatePos_def]
  have hbd := norm_linState_forwardSol_sub_le_of_ae hΩ hb hT u δu hγ hs _ 0 (fun _ ↦ 0) (fun _ ↦ 0)
    0 0 (Real.sqrt N * basisConst Ω h 1) le_rfl le_rfl
    (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 1))
    (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s)
    continuousOn_const integrableOn_zero (fun _ _ ↦ by simp) (by simp)
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun τ hτ ↦ ?_
      have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
      simp only [map_zero, zero_add, sub_zero, zero_mul]
      rw [extVelocityField_eq_on_closure hΩ hb δu τ hcl]
      exact norm_sum_streamVelocity_le_cl hΩ hb (δu τ) hcl)
    ht
  rw [sub_zero] at hbd
  exact hbd.trans (le_of_eq (by rw [linStatePosBoundU_def]; ring))

/-- **Uniform $O(\|\delta u\|_{L^2})$ bound on `linStateTan`**:
$|\delta a(t, s)| \le L_{\delta a}(u)\,\|\delta u\|_{L^2}$ on $[0, T] \times [0, 1]$. -/
theorem norm_linStateTan_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖linStateTan hΩ hb hT u δu γ₀ t s‖ ≤ linStateTanBoundU Ω h γ₀ u * ‖δu‖ := by
  rw [linStateTan_def]
  have hMa_nn : 0 ≤ tangentBoundU Ω h γ₀ u := by
    rw [tangentBoundU_def]; exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  have hLdX_nn : 0 ≤ linStatePosBoundU Ω h u := by
    rw [linStatePosBoundU_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 1))
      (Real.sqrt_nonneg _)) (by rw [adjointQBoundU_def]; exact Real.exp_nonneg _)
  let A := Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * linStatePosBoundU Ω h u * ‖δu‖
  let B := Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u
  have hbd := norm_linState_forwardSol_sub_le_of_ae hΩ hb hT u δu hγ hs _ 0 (fun _ ↦ 0) (fun _ ↦ 0)
    0 A B le_rfl
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (basisConst_nonneg Ω h 3)) hMa_nn) hLdX_nn) (norm_nonneg δu))
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) hMa_nn)
    (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s)
    continuousOn_const integrableOn_zero (fun _ _ ↦ by simp) (by simp)
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun τ hτ ↦ ?_
      have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
      simp only [map_zero, zero_add, sub_zero]
      rw [velThirdOrder_extBasis_eq_on_closure hΩ hb (u τ) hcl,
        velJacobian_extBasis_eq_on_closure hΩ hb (δu τ) hcl]
      let T₃ := velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)
      let Jdu := velJacobian h (δu τ) (statePos hΩ hb hT u γ₀ τ s)
      have hT₃ : ‖T₃‖ ≤ Real.sqrt N * basisConst Ω h 3 * ‖u τ‖ * tangentBoundU Ω h γ₀ u :=
        (norm_velThirdOrder_le hΩ hb (u τ) hcl _).trans
          (mul_le_mul_of_nonneg_left (norm_stateTan_le hΩ hb hT u hγ hτ hs)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3))
              (norm_nonneg _)))
      have h1 : ‖T₃ (linStatePos hΩ hb hT u δu γ₀ τ s)‖ ≤ A * ‖u τ‖ := by
        calc ‖T₃ (linStatePos hΩ hb hT u δu γ₀ τ s)‖
          _ ≤ ‖T₃‖ * ‖linStatePos hΩ hb hT u δu γ₀ τ s‖ := T₃.le_opNorm _
          _ ≤ (Real.sqrt N * basisConst Ω h 3 * ‖u τ‖ * tangentBoundU Ω h γ₀ u) *
                (linStatePosBoundU Ω h u * ‖δu‖) :=
              mul_le_mul hT₃ (norm_linStatePos_le hΩ hb hT u δu hγ hτ hs) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
                  (basisConst_nonneg Ω h 3)) (norm_nonneg _)) hMa_nn)
          _ = A * ‖u τ‖ := by dsimp only [A]; ring
      have h2 : ‖Jdu (stateTan hΩ hb hT u γ₀ τ s)‖ ≤ B * ‖δu τ‖ := by
        calc ‖Jdu (stateTan hΩ hb hT u γ₀ τ s)‖
          _ ≤ ‖Jdu‖ * ‖stateTan hΩ hb hT u γ₀ τ s‖ := Jdu.le_opNorm _
          _ ≤ (Real.sqrt N * basisConst Ω h 2 * ‖δu τ‖) * tangentBoundU Ω h γ₀ u :=
              mul_le_mul (norm_velJacobian_le hΩ hb (δu τ) hcl)
                (norm_stateTan_le hΩ hb hT u hγ hτ hs) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
                  (norm_nonneg _))
          _ = B * ‖δu τ‖ := by dsimp only [B]; ring
      exact (norm_add_le _ _).trans (add_le_add h1 h2))
    ht
  rw [sub_zero] at hbd
  exact hbd.trans (le_of_eq (by rw [linStateTanBoundU_def]; dsimp only [A, B]; ring))

private lemma norm_sub_time_of_forward_integral {N : ℕ} {T : ℝ}
    (u δu : ControlSpace N T) (y F : ℝ → EuclideanSpace ℝ (Fin 2))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hF_int : IntegrableOn F (Icc 0 T))
    (hy_sol : ∀ t ∈ Icc 0 T, y t = ∫ τ in (0 : ℝ)..t, F τ)
    (hF_le : ∀ τ ∈ Icc 0 T, ‖F τ‖ ≤ A * ‖u τ‖ + B * ‖δu τ‖)
    {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) :
    ‖y t - y t'‖ ≤ (A * ‖u‖ + B * ‖δu‖) * Real.sqrt |t - t'| := by
  have hle : ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      ‖y b - y a‖ ≤ (A * ‖u‖ + B * ‖δu‖) * Real.sqrt (b - a) := by
    intro a b ha hb_mem hab
    have hi_0a := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      (hF_int.mono_set (Icc_subset_Icc_right ha.2))
    have hi_ab := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hF_int.mono_set (Icc_subset_Icc ha.1 hb_mem.2))
    have hdiff : y b - y a = ∫ τ in a..b, F τ := by
      rw [hy_sol b hb_mem, hy_sol a ha]
      exact sub_add_of_add_eq_fwd _ _ _
        (intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab)
    rw [hdiff]
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb_mem.2
    have hu_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((integrableOn_norm_control u).mono_set hsub).const_mul A)
    have hdu_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((integrableOn_norm_control δu).mono_set hsub).const_mul B)
    calc ‖∫ τ in a..b, F τ‖
      _ ≤ ∫ τ in a..b, (A * ‖u τ‖ + B * ‖δu τ‖) :=
          intervalIntegral.norm_integral_le_of_norm_le hab
            (Eventually.of_forall fun τ hτ ↦ hF_le τ ⟨ha.1.trans hτ.1.le, hτ.2.trans hb_mem.2⟩)
            (hu_i.add hdu_i)
      _ = A * (∫ τ in a..b, ‖u τ‖) + B * (∫ τ in a..b, ‖δu τ‖) := by
          rw [intervalIntegral.integral_add hu_i hdu_i, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
      _ ≤ A * (Real.sqrt (b - a) * ‖u‖) + B * (Real.sqrt (b - a) * ‖δu‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (integral_norm_control_le_sub ha.1 hab hb_mem.2 u) hA)
            (mul_le_mul_of_nonneg_left (integral_norm_control_le_sub ha.1 hab hb_mem.2 δu) hB)
      _ = (A * ‖u‖ + B * ‖δu‖) * Real.sqrt (b - a) := by ring
  rcases le_total t' t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t' t ht' ht h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t t' ht ht' h

/-- Spatial Lipschitz regularity of `linStatePos` and `linStateTan` in $s \in [0, 1]$. -/
theorem exists_linState_space_lipschitz {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ∃ (LdX Lda : ℝ), 0 ≤ LdX ∧ 0 ≤ Lda ∧
      (∀ t ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 1, ∀ s₂ ∈ Icc 0 1,
        ‖linStatePos hΩ hb hT u δu γ₀ t s₁ - linStatePos hΩ hb hT u δu γ₀ t s₂‖ ≤
          LdX * |s₁ - s₂|) ∧
      (∀ t ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 1, ∀ s₂ ∈ Icc 0 1,
        ‖linStateTan hΩ hb hT u δu γ₀ t s₁ - linStateTan hΩ hb hT u δu γ₀ t s₂‖ ≤
          Lda * |s₁ - s₂|) := by
  obtain ⟨C₁, hC₁_nn, hC₁_le⟩ := exists_extVelocityField_lip hΩ hb
  obtain ⟨CJ, hCJ_nn, hCJ_le⟩ := exists_velJacobian_extBasis_bound hΩ hb
  obtain ⟨C₃, hC₃_nn, hC₃_le⟩ := exists_velJacobian_extBasis_lip hΩ hb
  obtain ⟨M₃, L₃, hM₃_nn, hL₃_nn, hM₃_le, hL₃_le⟩ :=
    exists_fderiv_velJacobian_extBasis_bound_lip hΩ hb
  let Ma := tangentBoundU Ω h γ₀ u
  let Map := tangentDerivBoundU Ω h γ₀ u
  let Mq := adjointQBoundU Ω h u
  let MdX := linStatePosBoundU Ω h u * ‖δu‖
  let Mda := linStateTanBoundU Ω h γ₀ u * ‖δu‖
  have hMa_nn : 0 ≤ Ma := by
    dsimp only [Ma]; rw [tangentBoundU_def]
    exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  have hMap_nn : 0 ≤ Map := by
    have h0 := norm_stateTan_sub_space_le hΩ hb hT u hγ ⟨le_rfl, hT⟩
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
    rw [h1, mul_one] at h0; exact (norm_nonneg _).trans h0
  have hMq_nn : 0 ≤ Mq := by dsimp only [Mq]; rw [adjointQBoundU_def]; exact Real.exp_nonneg _
  have hMdX_nn : 0 ≤ MdX := by
    dsimp only [MdX]; rw [linStatePosBoundU_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (basisConst_nonneg Ω h 1)) (Real.sqrt_nonneg _)) hMq_nn) (norm_nonneg _)
  have hMda_nn : 0 ≤ Mda := by
    have h0 := norm_linStateTan_le hΩ hb hT u δu hγ ⟨le_rfl, hT⟩ ⟨le_rfl, zero_le_one⟩
    exact (norm_nonneg _).trans h0
  let LdX := (C₃ * Ma * MdX * Real.sqrt T * ‖u‖ + C₁ * Ma * Real.sqrt T * ‖δu‖) * Mq
  have hLdX_nn : 0 ≤ LdX := mul_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hMdX_nn) (Real.sqrt_nonneg _))
      (norm_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg hC₁_nn hMa_nn) (Real.sqrt_nonneg _)) (norm_nonneg _)))
    hMq_nn
  have hdX_lip : ∀ t ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 1, ∀ s₂ ∈ Icc 0 1,
      ‖linStatePos hΩ hb hT u δu γ₀ t s₁ - linStatePos hΩ hb hT u δu γ₀ t s₂‖ ≤
        LdX * |s₁ - s₂| := by
    intro t ht s₁ hs₁ s₂ hs₂
    let hf₂ := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s₂
    rw [linStatePos_def hΩ hb hT u δu γ₀ t s₁]
    have hbd := norm_linState_forwardSol_sub_le_of_ae hΩ hb hT u δu hγ hs₁ _ 0
      (fun r ↦ linStatePos hΩ hb hT u δu γ₀ r s₂)
      (fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s₂)
        (linStatePos hΩ hb hT u δu γ₀ τ s₂) +
        extVelocityField hΩ hb δu τ (statePos hΩ hb hT u γ₀ τ s₂))
      0 (C₃ * Ma * MdX * |s₁ - s₂|) (C₁ * Ma * |s₁ - s₂|) le_rfl
      (mul_nonneg (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hMdX_nn) (abs_nonneg _))
      (mul_nonneg (mul_nonneg hC₁_nn hMa_nn) (abs_nonneg _))
      (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s₁)
      (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s₂)
      (hf₂.integrableOn_comp (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s₂))
      (fun r hr ↦ by
        rw [linStatePos_zero, zero_add]
        exact linStatePos_eq_intervalIntegral_ext hΩ hb hT u δu γ₀ s₂ hr)
      (by simp)
      (by
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun τ hτ ↦ ?_
        let X₁ := statePos hΩ hb hT u γ₀ τ s₁
        let X₂ := statePos hΩ hb hT u γ₀ τ s₂
        let dX₂ := linStatePos hΩ hb hT u δu γ₀ τ s₂
        let A₁ := velJacobian (extBasis hΩ hb) (u τ) X₁
        let A₂ := velJacobian (extBasis hΩ hb) (u τ) X₂
        change ‖(A₁ dX₂ + extVelocityField hΩ hb δu τ X₁) -
          (A₂ dX₂ + extVelocityField hΩ hb δu τ X₂)‖ ≤ _
        rw [add_sub_add_eq, ← sub_apply]
        have hX_lip := norm_statePos_sub_space_le hΩ hb hT u hγ hτ hs₁ hs₂
        have hp1 : ‖(A₁ - A₂) dX₂‖ ≤ C₃ * Ma * MdX * |s₁ - s₂| * ‖u τ‖ := by
          have hA : ‖A₁ - A₂‖ ≤ C₃ * ‖u τ‖ * (Ma * |s₁ - s₂|) :=
            (hC₃_le (u τ) X₁ X₂).trans
              (mul_le_mul_of_nonneg_left hX_lip (mul_nonneg hC₃_nn (norm_nonneg _)))
          calc ‖(A₁ - A₂) dX₂‖
            _ ≤ ‖A₁ - A₂‖ * ‖dX₂‖ := (A₁ - A₂).le_opNorm dX₂
            _ ≤ (C₃ * ‖u τ‖ * (Ma * |s₁ - s₂|)) * MdX :=
                mul_le_mul hA (norm_linStatePos_le hΩ hb hT u δu hγ hτ hs₂) (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hC₃_nn (norm_nonneg _))
                    (mul_nonneg hMa_nn (abs_nonneg _)))
            _ = C₃ * Ma * MdX * |s₁ - s₂| * ‖u τ‖ := by ring
        have hp2 : ‖extVelocityField hΩ hb δu τ X₁ - extVelocityField hΩ hb δu τ X₂‖ ≤
            C₁ * Ma * |s₁ - s₂| * ‖δu τ‖ :=
          ((hC₁_le δu τ X₁ X₂).trans
            (mul_le_mul_of_nonneg_left hX_lip (mul_nonneg hC₁_nn (norm_nonneg _)))).trans
            (le_of_eq (by ring))
        exact (norm_add_le _ _).trans (add_le_add hp1 hp2))
      ht
    exact hbd.trans (le_of_eq (by dsimp only [LdX, Mq]; ring))
  let Ka := C₃ * Ma * Mda + M₃ * Ma * LdX + M₃ * Map * MdX + L₃ * Ma ^ 2 * MdX
  let Kb := CJ * Map + C₃ * Ma ^ 2
  have hKa_nn : 0 ≤ Ka := add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hMda_nn)
    (mul_nonneg (mul_nonneg hM₃_nn hMa_nn) hLdX_nn))
    (mul_nonneg (mul_nonneg hM₃_nn hMap_nn) hMdX_nn))
    (mul_nonneg (mul_nonneg hL₃_nn (sq_nonneg Ma)) hMdX_nn)
  have hKb_nn : 0 ≤ Kb := add_nonneg (mul_nonneg hCJ_nn hMap_nn) (mul_nonneg hC₃_nn (sq_nonneg Ma))
  let Lda := (Ka * Real.sqrt T * ‖u‖ + Kb * Real.sqrt T * ‖δu‖) * Mq
  have hLda_nn : 0 ≤ Lda := mul_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hKa_nn (Real.sqrt_nonneg _)) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hKb_nn (Real.sqrt_nonneg _)) (norm_nonneg _))) hMq_nn
  refine ⟨LdX, Lda, hLdX_nn, hLda_nn, hdX_lip, fun t ht s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  let hf₂ := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s₂
  rw [linStateTan_def hΩ hb hT u δu γ₀ t s₁]
  have hbd := norm_linState_forwardSol_sub_le_of_ae hΩ hb hT u δu hγ hs₁ _ 0
    (fun r ↦ linStateTan hΩ hb hT u δu γ₀ r s₂)
    (fun τ ↦ velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s₂)
        (linStateTan hΩ hb hT u δu γ₀ τ s₂) +
      (velThirdOrder (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s₂)
        (stateTan hΩ hb hT u γ₀ τ s₂) (linStatePos hΩ hb hT u δu γ₀ τ s₂) +
      velJacobian (extBasis hΩ hb) (δu τ) (statePos hΩ hb hT u γ₀ τ s₂)
        (stateTan hΩ hb hT u γ₀ τ s₂)))
    0 (Ka * |s₁ - s₂|) (Kb * |s₁ - s₂|) le_rfl
    (mul_nonneg hKa_nn (abs_nonneg _)) (mul_nonneg hKb_nn (abs_nonneg _))
    (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s₁)
    (continuousOn_linStateTan_time hΩ hb hT u δu γ₀ s₂)
    (hf₂.integrableOn_comp (continuousOn_linStateTan_time hΩ hb hT u δu γ₀ s₂))
    (fun r hr ↦ by
      rw [linStateTan_zero, zero_add]
      exact linStateTan_eq_intervalIntegral_ext hΩ hb hT u δu γ₀ s₂ hr)
    (by simp)
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun τ hτ ↦ ?_
      let X₁ := statePos hΩ hb hT u γ₀ τ s₁
      let X₂ := statePos hΩ hb hT u γ₀ τ s₂
      let a₁ := stateTan hΩ hb hT u γ₀ τ s₁
      let a₂ := stateTan hΩ hb hT u γ₀ τ s₂
      let dX₁ := linStatePos hΩ hb hT u δu γ₀ τ s₁
      let dX₂ := linStatePos hΩ hb hT u δu γ₀ τ s₂
      let da₂ := linStateTan hΩ hb hT u δu γ₀ τ s₂
      let A₁ := velJacobian (extBasis hΩ hb) (u τ) X₁
      let A₂ := velJacobian (extBasis hΩ hb) (u τ) X₂
      let B₁ := velThirdOrder (extBasis hΩ hb) (u τ) X₁ a₁
      let B₂ := velThirdOrder (extBasis hΩ hb) (u τ) X₂ a₂
      let J₁ := velJacobian (extBasis hΩ hb) (δu τ) X₁
      let J₂ := velJacobian (extBasis hΩ hb) (δu τ) X₂
      change ‖(A₁ da₂ + (B₁ dX₁ + J₁ a₁)) - (A₂ da₂ + (B₂ dX₂ + J₂ a₂))‖ ≤ _
      rw [add_sub_add_eq, add_sub_add_eq, ← sub_apply, clm_sub_split B₁ B₂ dX₁ dX₂,
        clm_sub_split J₁ J₂ a₁ a₂]
      have hX_lip := norm_statePos_sub_space_le hΩ hb hT u hγ hτ hs₁ hs₂
      have ha_lip := norm_stateTan_sub_space_le hΩ hb hT u hγ hτ hs₁ hs₂
      have ht1 : ‖(A₁ - A₂) da₂‖ ≤ C₃ * Ma * Mda * |s₁ - s₂| * ‖u τ‖ := by
        have hA := (hC₃_le (u τ) X₁ X₂).trans
          (mul_le_mul_of_nonneg_left hX_lip (mul_nonneg hC₃_nn (norm_nonneg _)))
        calc ‖(A₁ - A₂) da₂‖
          _ ≤ ‖A₁ - A₂‖ * ‖da₂‖ := (A₁ - A₂).le_opNorm da₂
          _ ≤ (C₃ * ‖u τ‖ * (Ma * |s₁ - s₂|)) * Mda :=
              mul_le_mul hA (norm_linStateTan_le hΩ hb hT u δu hγ hτ hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hC₃_nn (norm_nonneg _))
                  (mul_nonneg hMa_nn (abs_nonneg _)))
          _ = C₃ * Ma * Mda * |s₁ - s₂| * ‖u τ‖ := by ring
      have hB₁_norm : ‖B₁‖ ≤ M₃ * ‖u τ‖ * Ma := by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _)) hMa_nn) fun w ↦ ?_
        dsimp only [B₁]; rw [velThirdOrder_apply]
        calc ‖fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁ w a₁‖
          _ ≤ (‖fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁‖ * ‖w‖) * ‖a₁‖ :=
              ((fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁ w).le_opNorm a₁).trans
                (mul_le_mul_of_nonneg_right
                  ((fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁).le_opNorm w)
                  (norm_nonneg a₁))
          _ ≤ (M₃ * ‖u τ‖ * ‖w‖) * Ma :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hM₃_le (u τ) X₁) (norm_nonneg w))
                (norm_stateTan_le hΩ hb hT u hγ hτ hs₁) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _)) (norm_nonneg w))
          _ = (M₃ * ‖u τ‖ * Ma) * ‖w‖ := by ring
      have ht2 : ‖B₁ (dX₁ - dX₂)‖ ≤ M₃ * Ma * LdX * |s₁ - s₂| * ‖u τ‖ := by
        calc ‖B₁ (dX₁ - dX₂)‖
          _ ≤ ‖B₁‖ * ‖dX₁ - dX₂‖ := B₁.le_opNorm _
          _ ≤ (M₃ * ‖u τ‖ * Ma) * (LdX * |s₁ - s₂|) :=
              mul_le_mul hB₁_norm (hdX_lip τ hτ s₁ hs₁ s₂ hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _)) hMa_nn)
          _ = M₃ * Ma * LdX * |s₁ - s₂| * ‖u τ‖ := by ring
      have hB_diff : ‖B₁ - B₂‖ ≤ (M₃ * Map + L₃ * Ma ^ 2) * |s₁ - s₂| * ‖u τ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hM₃_nn hMap_nn)
            (mul_nonneg hL₃_nn (sq_nonneg Ma))) (abs_nonneg _)) (norm_nonneg _)) fun w ↦ ?_
        dsimp only [B₁, B₂]
        rw [sub_apply, velThirdOrder_apply, velThirdOrder_apply]
        let D₁ := fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁
        let D₂ := fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₂
        change ‖(D₁ w) a₁ - (D₂ w) a₂‖ ≤ _
        rw [clm_sub_split (D₁ w) (D₂ w) a₁ a₂, ← sub_apply]
        have hp1 : ‖D₁ w (a₁ - a₂)‖ ≤ M₃ * Map * |s₁ - s₂| * ‖u τ‖ * ‖w‖ := by
          calc ‖D₁ w (a₁ - a₂)‖
            _ ≤ (‖D₁‖ * ‖w‖) * ‖a₁ - a₂‖ :=
                ((D₁ w).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (D₁.le_opNorm w) (norm_nonneg _))
            _ ≤ (M₃ * ‖u τ‖ * ‖w‖) * (Map * |s₁ - s₂|) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hM₃_le (u τ) X₁) (norm_nonneg w))
                  ha_lip (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _)) (norm_nonneg w))
            _ = M₃ * Map * |s₁ - s₂| * ‖u τ‖ * ‖w‖ := by ring
        have hp2 : ‖(D₁ - D₂) w a₂‖ ≤ L₃ * Ma ^ 2 * |s₁ - s₂| * ‖u τ‖ * ‖w‖ := by
          have hD_lip := (hL₃_le (u τ) X₁ X₂).trans
            (mul_le_mul_of_nonneg_left hX_lip (mul_nonneg hL₃_nn (norm_nonneg _)))
          calc ‖(D₁ - D₂) w a₂‖
            _ ≤ (‖D₁ - D₂‖ * ‖w‖) * ‖a₂‖ :=
                (((D₁ - D₂) w).le_opNorm a₂).trans
                  (mul_le_mul_of_nonneg_right ((D₁ - D₂).le_opNorm w) (norm_nonneg a₂))
            _ ≤ (L₃ * ‖u τ‖ * (Ma * |s₁ - s₂|) * ‖w‖) * Ma :=
                mul_le_mul (mul_le_mul_of_nonneg_right hD_lip (norm_nonneg w))
                  (norm_stateTan_le hΩ hb hT u hγ hτ hs₂) (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg hL₃_nn (norm_nonneg _))
                    (mul_nonneg hMa_nn (abs_nonneg _))) (norm_nonneg w))
            _ = L₃ * Ma ^ 2 * |s₁ - s₂| * ‖u τ‖ * ‖w‖ := by ring
        exact (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans (le_of_eq (by ring)))
      have ht3 : ‖(B₁ - B₂) dX₂‖ ≤ (M₃ * Map * MdX + L₃ * Ma ^ 2 * MdX) * |s₁ - s₂| * ‖u τ‖ := by
        calc ‖(B₁ - B₂) dX₂‖
          _ ≤ ‖B₁ - B₂‖ * ‖dX₂‖ := (B₁ - B₂).le_opNorm dX₂
          _ ≤ ((M₃ * Map + L₃ * Ma ^ 2) * |s₁ - s₂| * ‖u τ‖) * MdX :=
              mul_le_mul hB_diff (norm_linStatePos_le hΩ hb hT u δu hγ hτ hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hM₃_nn hMap_nn)
                  (mul_nonneg hL₃_nn (sq_nonneg Ma))) (abs_nonneg _)) (norm_nonneg _))
          _ = (M₃ * Map * MdX + L₃ * Ma ^ 2 * MdX) * |s₁ - s₂| * ‖u τ‖ := by ring
      have ht4 : ‖J₁ (a₁ - a₂)‖ ≤ CJ * Map * |s₁ - s₂| * ‖δu τ‖ := by
        calc ‖J₁ (a₁ - a₂)‖
          _ ≤ ‖J₁‖ * ‖a₁ - a₂‖ := J₁.le_opNorm _
          _ ≤ (CJ * ‖δu τ‖) * (Map * |s₁ - s₂|) :=
              mul_le_mul (hCJ_le (δu τ) X₁) ha_lip (norm_nonneg _)
                (mul_nonneg hCJ_nn (norm_nonneg _))
          _ = CJ * Map * |s₁ - s₂| * ‖δu τ‖ := by ring
      have ht5 : ‖(J₁ - J₂) a₂‖ ≤ C₃ * Ma ^ 2 * |s₁ - s₂| * ‖δu τ‖ := by
        have hJ := (hC₃_le (δu τ) X₁ X₂).trans
          (mul_le_mul_of_nonneg_left hX_lip (mul_nonneg hC₃_nn (norm_nonneg _)))
        calc ‖(J₁ - J₂) a₂‖
          _ ≤ ‖J₁ - J₂‖ * ‖a₂‖ := (J₁ - J₂).le_opNorm a₂
          _ ≤ (C₃ * ‖δu τ‖ * (Ma * |s₁ - s₂|)) * Ma :=
              mul_le_mul hJ (norm_stateTan_le hΩ hb hT u hγ hτ hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hC₃_nn (norm_nonneg _))
                  (mul_nonneg hMa_nn (abs_nonneg _)))
          _ = C₃ * Ma ^ 2 * |s₁ - s₂| * ‖δu τ‖ := by ring
      refine (norm_add_le _ _).trans ((add_le_add ht1
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht2 ht3))
          ((norm_add_le _ _).trans (add_le_add ht4 ht5))))).trans (le_of_eq ?_))
      dsimp only [Ka, Kb]; ring)
    ht
  exact hbd.trans (le_of_eq (by dsimp only [Lda, Mq]; ring))

private lemma continuousOn_of_holder_lip {T : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {At As : ℝ} (hAt : 0 ≤ At) (hAs : 0 ≤ As)
    (htime : ∀ {t t' s}, t ∈ Icc 0 T → t' ∈ Icc 0 T → s ∈ Icc 0 1 →
      ‖f t s - f t' s‖ ≤ At * Real.sqrt |t - t'|)
    (hspace : ∀ {t s₁ s₂}, t ∈ Icc 0 T → s₁ ∈ Icc 0 1 → s₂ ∈ Icc 0 1 →
      ‖f t s₁ - f t s₂‖ ≤ As * |s₁ - s₂|) :
    ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Icc 0 T ×ˢ Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, s⟩ ⟨ht, hs⟩ δ hδ
  let Ct := At + 1
  let Cs := As + 1
  have hCt_pos : 0 < Ct := by dsimp only [Ct]; linarith
  have hCs_pos : 0 < Cs := by dsimp only [Cs]; linarith
  let η := min ((δ / (2 * Ct)) ^ 2) (δ / (2 * Cs))
  refine ⟨η, lt_min (sq_pos_of_pos (div_pos hδ (by positivity))) (div_pos hδ (by positivity)), ?_⟩
  rintro ⟨t', s'⟩ ⟨ht', hs'⟩ hdist
  have hdt : |t' - t| < η := by
    simpa [Real.dist_eq] using (le_max_left (dist t' t) (dist s' s)).trans_lt hdist
  have hds : |s' - s| < η := by
    simpa [Real.dist_eq] using (le_max_right (dist t' t) (dist s' s)).trans_lt hdist
  have hsq : Real.sqrt |t' - t| < δ / (2 * Ct) :=
    (Real.sqrt_lt' (div_pos hδ (by positivity))).mpr (hdt.trans_le (min_le_left _ _))
  have ht_lt : ‖f t' s' - f t s'‖ < δ / 2 :=
    ((htime ht' ht hs').trans (mul_le_mul_of_nonneg_right (by dsimp only [Ct]; linarith)
      (Real.sqrt_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hsq hCt_pos).trans_eq (by field_simp [hCt_pos.ne']))
  have hs_lt : ‖f t s' - f t s‖ < δ / 2 :=
    ((hspace ht hs' hs).trans (mul_le_mul_of_nonneg_right (by dsimp only [Cs]; linarith)
      (abs_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left (hds.trans_le (min_le_right _ _))
      hCs_pos).trans_eq (by field_simp [hCs_pos.ne']))
  rw [dist_eq_norm, ← sub_add_sub_cancel (f t' s') (f t s') (f t s)]
  exact (norm_add_le _ _).trans_lt ((add_lt_add ht_lt hs_lt).trans_eq (add_halves δ))

/-- Joint continuity of $(t, s) \mapsto \delta X(t, s)$ on $[0, T] \times [0, 1]$. -/
theorem continuousOn_linStatePos {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn (fun z : ℝ × ℝ ↦ linStatePos hΩ hb hT u δu γ₀ z.1 z.2) (Icc 0 T ×ˢ Icc 0 1) := by
  obtain ⟨LdX, _, hLdX_nn, _, hdX_lip, _⟩ := exists_linState_space_lipschitz hΩ hb hT u δu hγ
  have hMdX_nn : 0 ≤ linStatePosBoundU Ω h u * ‖δu‖ := by
    rw [linStatePosBoundU_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (basisConst_nonneg Ω h 1)) (Real.sqrt_nonneg _))
      (by rw [adjointQBoundU_def]; exact Real.exp_nonneg _)) (norm_nonneg _)
  let A := Real.sqrt N * basisConst Ω h 2 * (linStatePosBoundU Ω h u * ‖δu‖)
  let B := Real.sqrt N * basisConst Ω h 1
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
    hMdX_nn
  have hB_nn : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 1)
  refine continuousOn_of_holder_lip
    (add_nonneg (mul_nonneg hA_nn (norm_nonneg u)) (mul_nonneg hB_nn (norm_nonneg δu))) hLdX_nn
    (fun {t t' s} ht ht' hs ↦ ?_) (fun ht hs₁ hs₂ ↦ hdX_lip _ ht _ hs₁ _ hs₂)
  let hf := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
    velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (linStatePos hΩ hb hT u δu γ₀ τ s) +
      ∑ k : Fin N, δu τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s)
  have hF_int : IntegrableOn F (Icc 0 T) := by
    refine (hf.integrableOn_comp (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s)).congr_fun ?_
      measurableSet_Icc
    intro τ hτ
    have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
    dsimp only [F]
    rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
      extVelocityField_eq_on_closure hΩ hb δu τ hcl]
  refine norm_sub_time_of_forward_integral u δu (fun r ↦ linStatePos hΩ hb hT u δu γ₀ r s) F
    A B hA_nn hB_nn hF_int (fun r hr ↦ linStatePos_eq_intervalIntegral hΩ hb hT u δu hγ hr hs)
    (fun τ hτ ↦ ?_) ht ht'
  have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
  let J := velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)
  have h1 : ‖J (linStatePos hΩ hb hT u δu γ₀ τ s)‖ ≤ A * ‖u τ‖ := by
    calc ‖J (linStatePos hΩ hb hT u δu γ₀ τ s)‖
      _ ≤ ‖J‖ * ‖linStatePos hΩ hb hT u δu γ₀ τ s‖ := J.le_opNorm _
      _ ≤ (Real.sqrt N * basisConst Ω h 2 * ‖u τ‖) * (linStatePosBoundU Ω h u * ‖δu‖) :=
          mul_le_mul (norm_velJacobian_le hΩ hb (u τ) hcl)
            (norm_linStatePos_le hΩ hb hT u δu hγ hτ hs) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _))
      _ = A * ‖u τ‖ := by dsimp only [A]; ring
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_sum_streamVelocity_le_cl hΩ hb (δu τ) hcl))

/-- Joint continuity of $(t, s) \mapsto \delta a(t, s)$ on $[0, T] \times [0, 1]$. -/
theorem continuousOn_linStateTan {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn (fun z : ℝ × ℝ ↦ linStateTan hΩ hb hT u δu γ₀ z.1 z.2) (Icc 0 T ×ˢ Icc 0 1) := by
  obtain ⟨_, Lda, _, hLda_nn, _, hda_lip⟩ := exists_linState_space_lipschitz hΩ hb hT u δu hγ
  have hMa_nn : 0 ≤ tangentBoundU Ω h γ₀ u := by
    rw [tangentBoundU_def]; exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  have hMdX_nn : 0 ≤ linStatePosBoundU Ω h u * ‖δu‖ := by
    have h0 := norm_linStatePos_le hΩ hb hT u δu hγ ⟨le_rfl, hT⟩ ⟨le_rfl, zero_le_one⟩
    exact (norm_nonneg _).trans h0
  have hMda_nn : 0 ≤ linStateTanBoundU Ω h γ₀ u * ‖δu‖ := by
    have h0 := norm_linStateTan_le hΩ hb hT u δu hγ ⟨le_rfl, hT⟩ ⟨le_rfl, zero_le_one⟩
    exact (norm_nonneg _).trans h0
  let A := Real.sqrt N * basisConst Ω h 2 * (linStateTanBoundU Ω h γ₀ u * ‖δu‖) +
    Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * (linStatePosBoundU Ω h u * ‖δu‖)
  let B := Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u
  have hA_nn : 0 ≤ A := add_nonneg
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) hMda_nn)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3)) hMa_nn)
      hMdX_nn)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
    hMa_nn
  refine continuousOn_of_holder_lip
    (add_nonneg (mul_nonneg hA_nn (norm_nonneg u)) (mul_nonneg hB_nn (norm_nonneg δu))) hLda_nn
    (fun {t t' s} ht ht' hs ↦ ?_) (fun ht hs₁ hs₂ ↦ hda_lip _ ht _ hs₁ _ hs₂)
  let hf := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
    velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (linStateTan hΩ hb hT u δu γ₀ τ s) +
      (velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s)
        (stateTan hΩ hb hT u γ₀ τ s) (linStatePos hΩ hb hT u δu γ₀ τ s) +
      velJacobian h (δu τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s))
  have hF_int : IntegrableOn F (Icc 0 T) := by
    refine (hf.integrableOn_comp (continuousOn_linStateTan_time hΩ hb hT u δu γ₀ s)).congr_fun ?_
      measurableSet_Icc
    intro τ hτ
    have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
    dsimp only [F]
    rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
      velThirdOrder_extBasis_eq_on_closure hΩ hb (u τ) hcl,
      velJacobian_extBasis_eq_on_closure hΩ hb (δu τ) hcl]
  refine norm_sub_time_of_forward_integral u δu (fun r ↦ linStateTan hΩ hb hT u δu γ₀ r s) F
    A B hA_nn hB_nn hF_int (fun r hr ↦ linStateTan_eq_intervalIntegral hΩ hb hT u δu hγ hr hs)
    (fun τ hτ ↦ ?_) ht ht'
  have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
  let Ju := velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)
  let T₃ := velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)
  let Jdu := velJacobian h (δu τ) (statePos hΩ hb hT u γ₀ τ s)
  have h1 : ‖Ju (linStateTan hΩ hb hT u δu γ₀ τ s)‖ ≤
      Real.sqrt N * basisConst Ω h 2 * (linStateTanBoundU Ω h γ₀ u * ‖δu‖) * ‖u τ‖ := by
    calc ‖Ju (linStateTan hΩ hb hT u δu γ₀ τ s)‖
      _ ≤ ‖Ju‖ * ‖linStateTan hΩ hb hT u δu γ₀ τ s‖ := Ju.le_opNorm _
      _ ≤ (Real.sqrt N * basisConst Ω h 2 * ‖u τ‖) * (linStateTanBoundU Ω h γ₀ u * ‖δu‖) :=
          mul_le_mul (norm_velJacobian_le hΩ hb (u τ) hcl)
            (norm_linStateTan_le hΩ hb hT u δu hγ hτ hs) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _))
      _ = Real.sqrt N * basisConst Ω h 2 * (linStateTanBoundU Ω h γ₀ u * ‖δu‖) * ‖u τ‖ := by ring
  have hT₃ : ‖T₃‖ ≤ Real.sqrt N * basisConst Ω h 3 * ‖u τ‖ * tangentBoundU Ω h γ₀ u :=
    (norm_velThirdOrder_le hΩ hb (u τ) hcl _).trans
      (mul_le_mul_of_nonneg_left (norm_stateTan_le hΩ hb hT u hγ hτ hs)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3)) (norm_nonneg _)))
  have h2 : ‖T₃ (linStatePos hΩ hb hT u δu γ₀ τ s)‖ ≤
      Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u *
        (linStatePosBoundU Ω h u * ‖δu‖) * ‖u τ‖ := by
    calc ‖T₃ (linStatePos hΩ hb hT u δu γ₀ τ s)‖
      _ ≤ ‖T₃‖ * ‖linStatePos hΩ hb hT u δu γ₀ τ s‖ := T₃.le_opNorm _
      _ ≤ (Real.sqrt N * basisConst Ω h 3 * ‖u τ‖ * tangentBoundU Ω h γ₀ u) *
            (linStatePosBoundU Ω h u * ‖δu‖) :=
          mul_le_mul hT₃ (norm_linStatePos_le hΩ hb hT u δu hγ hτ hs) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (basisConst_nonneg Ω h 3)) (norm_nonneg _)) hMa_nn)
      _ = Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u *
            (linStatePosBoundU Ω h u * ‖δu‖) * ‖u τ‖ := by ring
  have h3 : ‖Jdu (stateTan hΩ hb hT u γ₀ τ s)‖ ≤ B * ‖δu τ‖ := by
    calc ‖Jdu (stateTan hΩ hb hT u γ₀ τ s)‖
      _ ≤ ‖Jdu‖ * ‖stateTan hΩ hb hT u γ₀ τ s‖ := Jdu.le_opNorm _
      _ ≤ (Real.sqrt N * basisConst Ω h 2 * ‖δu τ‖) * tangentBoundU Ω h γ₀ u :=
          mul_le_mul (norm_velJacobian_le hΩ hb (δu τ) hcl)
            (norm_stateTan_le hΩ hb hT u hγ hτ hs) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _))
      _ = B * ‖δu τ‖ := by dsimp only [B]; ring
  refine (norm_add_le _ _).trans ((add_le_add h1
    ((norm_add_le _ _).trans (add_le_add h2 h3))).trans (le_of_eq ?_))
  dsimp only [A]; ring

/-- Joint continuity $(\delta X, \delta a) \in C([0, T] \times [0, 1];
\mathbb{R}^2 \times \mathbb{R}^2)$ of the linearized state trajectory. -/
theorem continuousOn_linStatePair {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn
      (fun z : ℝ × ℝ ↦ (linStatePos hΩ hb hT u δu γ₀ z.1 z.2, linStateTan hΩ hb hT u δu γ₀ z.1 z.2))
      (Icc 0 T ×ˢ Icc 0 1) :=
  (continuousOn_linStatePos hΩ hb hT u δu hγ).prodMk (continuousOn_linStateTan hΩ hb hT u δu hγ)

end LinearizedState

end Papers.arxiv_2605_04688
