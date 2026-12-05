module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabadwip Sarkar, Pradip Das, "Hankel,
   Toeplitz, Hermitian--Toeplitz Determinants and the Zalcman Functional for a Class of
   Biholomorphic Mappings on Complex Banach Spaces", arXiv:2607.12511,
   https://arxiv.org/abs/2607.12511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12511.Defs

import PaperLib.Analysis.BanachHolomorphic.Analyticity
import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Banach-Space Extension and Coefficient Lemmas for Ozaki Mappings

This module formalizes Section 2 of Sarkar and Das (`arXiv:2607.12511`) under standard Lean axioms:
the Roper--Suffridge radial extension `radialLift`, invariance of the Ozaki type B class
$\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ under radial lifting (Lemma 2.2), directional slice
reductions and a 2-dimensional counterexample to the single-direction converse (Lemma 2.3),
explicit Carathéodory coefficient representations for scalar-multiplied mappings $F(x) = g(x) x$
(Lemma 2.4), and explicit Carathéodory coefficient representations under the homogeneous radial
Taylor condition (Lemma 2.5).

## Main declarations

* `radialLift`, `dirCoeff_radialLift`: Roper--Suffridge radial extension
  $F(x) = \mathrm{dslope}(f, 0)(T_u x) \cdot x$ and invariance of directional coefficients.
* `lemma_L1_radialLift_mem_ozakiTypeB`: Lemma 2.2, showing `radialLift f T_u`
  belongs to $\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ whenever $f \in \mathcal{S} \cap
  \mathcal{F}_O(\lambda)$.
* `lemma_L2_slice_of_mem_ozakiTypeB`, `lemma_L2_iff_forall_slice`,
  `lemma_L2_fixed_dir_converse_counterexample`: Lemma 2.3, establishing the
  directional slice reduction, the universalized all-directions equivalence on $\partial\mathbb{B}$,
  and an explicit counterexample on $\mathbb{C}^2$ when only a single direction $x_0$ is assumed.
* `lemma_L3_dirCoeff_of_scalar_mul`: Lemma 2.4, expressing $A_2, A_3, A_4$ for
  $F(x) = g(x) x \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$ in terms of Carathéodory
  coefficients.
* `HasHomogRadialTaylor`, `lemma_L4_dirCoeff_of_homogRadialTaylor`: homogeneous radial Taylor
  condition `\eqref{cc1}` and Lemma 2.5, expressing $A_2, A_3, A_4$ for general
  $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$ satisfying `\eqref{cc1}`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2607_12511

/-! ### Complex smoothness in Banach spaces and 1D slice calculus -/

section BanachHolomorphicCalculus

private lemma contDiffAt_1d_iteratedDeriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (k m : ℕ) :
    ContDiffAt ℂ m (iteratedDeriv k f) 0 := by
  have hdiff : ∀ j : ℕ, DifferentiableOn ℂ (iteratedDeriv j f) (Metric.ball (0 : ℂ) 1) := fun j ↦ by
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      rw [iteratedDeriv_succ]; exact (ih.analyticOnNhd isOpen_ball).deriv.differentiableOn
  exact ((hdiff k).contDiffOn isOpen_ball).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))

private lemma differentiableOn_fderiv_of_open {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set X} (hU : IsOpen U) {F : X → E} (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (fderiv ℂ F) U :=
  ContDiffOn.differentiableOn (fun _ hx ↦ (((hF.contDiffOn_of_completeSpace (n := 2) hU).contDiffAt
    (hU.mem_nhds hx)).fderiv_right le_rfl).contDiffWithinAt) one_ne_zero

private lemma iteratedDeriv_comp_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (m n : ℕ) (f : ℂ → E) (x : ℂ) :
    iteratedDeriv m (iteratedDeriv n f) x = iteratedDeriv (m + n) f x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, funext ih, ← iteratedDeriv_succ, Nat.add_right_comm]

private lemma contDiffAt_of_differentiableOn_open {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (n : ℕ) {U : Set X} (hU : IsOpen U) {F : X → E} (hF : DifferentiableOn ℂ F U)
    {x : X} (hx : x ∈ U) : ContDiffAt ℂ n F x :=
  (hF.contDiffOn_of_completeSpace (n := n) hU).contDiffAt (hU.mem_nhds hx)

private lemma iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {g : ℂ → E}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv n (fun ξ : ℂ ↦ L (g ξ)) 0 = L (iteratedDeriv n g 0) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hev : deriv (fun ξ : ℂ ↦ L (g ξ)) =ᶠ[𝓝 (0 : ℂ)] fun ξ : ℂ ↦ L (deriv g ξ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ξ hξ
      exact (L.hasFDerivAt.comp_hasDerivAt ξ
        (hg.differentiableAt (isOpen_ball.mem_nhds hξ)).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq,
      ih (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn, ← iteratedDeriv_succ']

private lemma iteratedDeriv_slice_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {F : X → X} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (T : StrongDual ℂ X) {x₀ : X} (hx₀ : ‖x₀‖ = 1) (n : ℕ) :
    iteratedDeriv n (fun ξ : ℂ ↦ T (F (ξ • x₀))) 0 =
      T (iteratedFDeriv ℂ n F 0 (fun _ : Fin n ↦ x₀)) := by
  have hg_diff : DifferentiableOn ℂ (fun ξ : ℂ ↦ F (ξ • x₀)) (Metric.ball (0 : ℂ) 1) :=
    hF_diff.comp (differentiable_id.smul_const x₀).differentiableOn fun ξ hξ ↦ by
      rw [mem_ball_zero_iff, norm_smul, hx₀, mul_one] at *; exact hξ
  rw [iteratedDeriv_clm_comp T hg_diff n,
    hF_diff.iteratedDeriv_smul_eq_iteratedFDeriv x₀ (by simp) n, zero_smul]

end BanachHolomorphicCalculus

/-! ### Roper--Suffridge radial extension and Lemma 2.2 -/

section RadialLift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The Roper--Suffridge radial extension $F(x) = \mathrm{dslope}(f, 0)(T_u(x)) \cdot x$
lifting a normalized holomorphic function $f$ on $\mathbb{U}$ along a supporting functional
$T_u \in T(u)$ to the open unit ball $\mathbb{B} \subset X$ (Lemma 2.2). -/
noncomputable def radialLift (f : ℂ → ℂ) (T : StrongDual ℂ X) (x : X) : X :=
  dslope f 0 (T x) • x

/-- Definitional unfolding of `radialLift`. -/
theorem radialLift_def (f : ℂ → ℂ) (T : StrongDual ℂ X) (x : X) :
    radialLift f T x = dslope f 0 (T x) • x := rfl

/-- Pointwise evaluation of `radialLift`. -/
@[simp, grind =]
theorem radialLift_apply (f : ℂ → ℂ) (T : StrongDual ℂ X) (x : X) :
    radialLift f T x = dslope f 0 (T x) • x := rfl

/-- `radialLift` fixes the origin. -/
theorem radialLift_zero (f : ℂ → ℂ) (T : StrongDual ℂ X) :
    radialLift f T 0 = 0 := by simp [radialLift]

/-- Directional Taylor coefficients of `radialLift f T` along `(T, u)` agree with `taylorCoeff f n`
for every `n ≠ 1` when `‖u‖ = 1`, `T ∈ supportFunctionals u`, `f` is holomorphic on $\mathbb{U}$,
and `f 0 = 0`. -/
theorem dirCoeff_radialLift_of_ne_one [CompleteSpace X] {f : ℂ → ℂ} {u : X} (hu : ‖u‖ = 1)
    {T : StrongDual ℂ X} (hT : T ∈ supportFunctionals u)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {n : ℕ} (hn : n ≠ 1) :
    dirCoeff (radialLift f T) T u n = taylorCoeff f n := by
  have hTu : T u = 1 := by simp [hT.1, hu]
  have hψ_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf
  have hF_diff : DifferentiableOn ℂ (radialLift f T) (Metric.ball (0 : X) 1) := by
    refine (hψ_diff.comp T.differentiable.differentiableOn fun x hx ↦ ?_).smul differentiableOn_id
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ < 1 := by rw [hT.2]; linarith
  have hslice : (fun ξ : ℂ ↦ T (radialLift f T (ξ • u))) = f := by
    ext ξ; simp only [radialLift, map_smul, smul_eq_mul, hTu, mul_one]
    rw [mul_comm]; simpa [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hf0 ξ
  rw [dirCoeff_of_ne_one _ _ _ hn, taylorCoeff_def, ← iteratedDeriv_slice_zero hF_diff T hu n,
    hslice]

/-- Directional Taylor coefficients of `radialLift f T` along `(T, u)` agree with `taylorCoeff f n`
for all `n ≥ 1` when `‖u‖ = 1`, `T ∈ supportFunctionals u`, `f` is holomorphic on $\mathbb{U}$,
`f 0 = 0`, and `deriv f 0 = 1`. -/
theorem dirCoeff_radialLift [CompleteSpace X] {f : ℂ → ℂ} {u : X} (hu : ‖u‖ = 1)
    {T : StrongDual ℂ X} (hT : T ∈ supportFunctionals u)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    dirCoeff (radialLift f T) T u n = taylorCoeff f n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [dirCoeff_one, taylorCoeff_def, iteratedDeriv_one, hf'0]; simp
  · exact dirCoeff_radialLift_of_ne_one hu hT hf hf0 hn1

private noncomputable def smulIdEquiv {c : ℂ} (hc : c ≠ 0) (L : StrongDual ℂ X) (x : X)
    (hcL : c + L x ≠ 0) : X ≃L[ℂ] X := ContinuousLinearEquiv.equivOfInverse'
    (c • ContinuousLinearMap.id ℂ X + L.smulRight x)
    (c⁻¹ • (ContinuousLinearMap.id ℂ X - (((c + L x)⁻¹ : ℂ) • L).smulRight x))
    (by
      ext v; simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_sub,
        map_smul, smul_eq_mul, smul_sub, smul_add, smul_smul]
      rw [show (c⁻¹ * c) • v + (c⁻¹ * L v) • x -
            ((c⁻¹ * ((c + L x)⁻¹ * L v) * c) • x + (c⁻¹ * ((c + L x)⁻¹ * L v) * L x) • x) =
            (c⁻¹ * c) • v + (c⁻¹ * L v - c⁻¹ * ((c + L x)⁻¹ * L v) * c -
              c⁻¹ * ((c + L x)⁻¹ * L v) * L x) • x by module,
        inv_mul_cancel₀ hc, one_smul,
        show c⁻¹ * L v - c⁻¹ * ((c + L x)⁻¹ * L v) * c -
          c⁻¹ * ((c + L x)⁻¹ * L v) * L x = 0 by field_simp [hc, hcL]; ring,
        zero_smul, add_zero])
    (by
      ext η; simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add,
        map_smul, smul_eq_mul, smul_sub, smul_smul]
      rw [show (c * c⁻¹) • η - (c * (c⁻¹ * ((c + L x)⁻¹ * L η))) • x +
            ((L η * c⁻¹) • x - (L η * (c⁻¹ * ((c + L x)⁻¹ * L x))) • x) =
            (c * c⁻¹) • η + (L η * c⁻¹ - c * (c⁻¹ * ((c + L x)⁻¹ * L η)) -
              L η * (c⁻¹ * ((c + L x)⁻¹ * L x))) • x by module,
        mul_inv_cancel₀ hc, one_smul,
        show L η * c⁻¹ - c * (c⁻¹ * ((c + L x)⁻¹ * L η)) -
          L η * (c⁻¹ * ((c + L x)⁻¹ * L x)) = 0 by field_simp [hc, hcL]; ring,
        zero_smul, add_zero])

private lemma hasFDerivAt_smul_id {h : X → ℂ} {x : X} (hh : DifferentiableAt ℂ h x) :
    HasFDerivAt (fun y ↦ h y • y)
      (h x • ContinuousLinearMap.id ℂ X + (fderiv ℂ h x).smulRight x) x :=
  (hh.hasFDerivAt.smul (hasFDerivAt_id x)).congr_fderiv (by ext v; simp [add_comm])

private lemma ozakiAuxMap_smul_id_slice [CompleteSpace X] {h : X → ℂ}
    (hF_loc : IsLocallyBiholomorphicOnBall (fun y ↦ h y • y))
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) (hx0 : x ≠ 0)
    {T : StrongDual ℂ X} (hT : T ∈ supportFunctionals x) :
    T (ozakiAuxMap (fun y ↦ h y • y) x) / (‖x‖ : ℂ) =
      1 + iteratedDeriv 2 (fun t : ℂ ↦ t * h (t • x)) 1 /
        deriv (fun t : ℂ ↦ t * h (t • x)) 1 := by
  let F : X → X := fun y ↦ h y • y
  let L : ℂ →L[ℂ] X := ContinuousLinearMap.toSpanSingleton ℂ x
  let φ : ℂ → ℂ := fun t ↦ t * h (t • x)
  have hFL : F ∘ L = fun t : ℂ ↦ φ t • x := by
    ext t; simp [F, L, φ, smul_smul, mul_comm]
  have hL1 : L 1 = x := by simp [L]
  have hnorm_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0)
  have hφ_c2 : ContDiffAt ℂ 2 φ 1 := by
    refine (((T.contDiff.contDiffAt (x := F (L 1))).comp 1
      ((hL1 ▸ contDiffAt_of_differentiableOn_open 2 isOpen_ball hF_loc.1 hx).comp 1
        (L.contDiff.contDiffAt (x := 1)))).div_const (‖x‖ : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)
    simp only [Function.comp_def, L, φ, ContinuousLinearMap.toSpanSingleton_apply,
      map_smul, smul_eq_mul, hT.1]
    rw [← mul_assoc, mul_div_cancel_right₀ _ hnorm_ne, mul_comm]
  have hd1 : fderiv ℂ F x x = deriv φ 1 • x := by
    have h1 : HasDerivAt (F ∘ L) (fderiv ℂ F x x) 1 := by
      have hAt : HasFDerivAt F (fderiv ℂ F x) (L 1) := by
        rw [hL1]; exact (hF_loc.1.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt
      simpa [L] using hAt.comp_hasDerivAt 1 L.hasDerivAt
    rw [hFL] at h1
    exact h1.unique ((hφ_c2.differentiableAt (by decide)).hasDerivAt.smul_const x)
  have hd2 : iteratedFDeriv ℂ 2 F x ![x, x] = iteratedDeriv 2 φ 1 • x := by
    have hfl_deriv : deriv (F ∘ L) =ᶠ[𝓝 (1 : ℂ)] fun t : ℂ ↦ fderiv ℂ F (t • x) x := by
      filter_upwards [(isOpen_ball.preimage (continuous_id.smul continuous_const)).mem_nhds
        (by change (1 : ℂ) • x ∈ Metric.ball (0 : X) 1; rwa [one_smul])] with t ht
      have hAt : HasFDerivAt F (fderiv ℂ F (t • x)) (L t) := by
        simpa [L] using (hF_loc.1.differentiableAt (isOpen_ball.mem_nhds ht)).hasFDerivAt
      simpa [L] using (hAt.comp_hasDerivAt t L.hasDerivAt).deriv
    have h1 : iteratedDeriv 2 (F ∘ L) 1 = iteratedFDeriv ℂ 2 F x ![x, x] := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hfl_deriv.deriv_eq, iteratedFDeriv_two_apply]
      have hAt : HasFDerivAt (fderiv ℂ F) (fderiv ℂ (fderiv ℂ F) x) ((1 : ℂ) • x) := by
        rw [one_smul]
        exact ((differentiableOn_fderiv_of_open isOpen_ball hF_loc.1).differentiableAt
          (isOpen_ball.mem_nhds hx)).hasFDerivAt
      simpa [Function.comp_def] using ((hAt.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℂ)).smul_const x)
        ).clm_apply (hasDerivAt_const 1 x)).deriv
    have h2 : iteratedDeriv 2 (fun t : ℂ ↦ φ t • x) 1 = iteratedDeriv 2 φ 1 • x := by
      have hderiv_eq : deriv (fun t : ℂ ↦ φ t • x) =ᶠ[𝓝 (1 : ℂ)] fun t ↦ deriv φ t • x := by
        filter_upwards [hφ_c2.eventually (by decide)] with t ht
        exact ((ht.differentiableAt (by decide)).hasDerivAt.smul_const x).deriv
      have hdφ_c1 : ContDiffAt ℂ 1 (deriv φ) 1 := by
        rw [show deriv φ = fun t ↦ fderiv ℂ φ t 1 by ext t; rw [fderiv_eq_smul_deriv, one_smul]]
        exact (hφ_c2.fderiv_right (by decide)).clm_apply contDiff_const.contDiffAt
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        hderiv_eq.deriv_eq]
      exact ((hdφ_c1.differentiableAt (by decide)).hasDerivAt.smul_const x).deriv
    rw [← h1, hFL, h2]
  have hdφ_ne : deriv φ 1 ≠ 0 := fun h0 ↦ by
    have h1 := fderivInv_apply_fderiv hF_loc hx x
    rw [hd1, h0, zero_smul, map_zero] at h1; exact hx0 h1.symm
  have hsum : iteratedFDeriv ℂ 2 F x ![x, x] + fderiv ℂ F x x =
      ((iteratedDeriv 2 φ 1 + deriv φ 1) / deriv φ 1) • fderiv ℂ F x x := by
    rw [hd2, hd1, ← add_smul, smul_smul, div_mul_cancel₀ _ hdφ_ne]
  rw [ozakiAuxMap_def, hsum, map_smul, fderivInv_apply_fderiv hF_loc hx x, map_smul,
    smul_eq_mul, hT.1, mul_div_cancel_right₀ _ hnorm_ne, add_div, div_self hdφ_ne, add_comm]

private lemma slice_deriv_one_two {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) (hξ0 : ξ ≠ 0) :
    deriv (fun t : ℂ ↦ ξ⁻¹ * f (t * ξ)) 1 = deriv f ξ ∧
      iteratedDeriv 2 (fun t : ℂ ↦ ξ⁻¹ * f (t * ξ)) 1 = ξ * iteratedDeriv 2 f ξ := by
  have hm : ∀ t : ℂ, HasDerivAt (fun s : ℂ ↦ s * ξ) ξ t := fun t ↦ by
    simpa using (hasDerivAt_id t).mul_const ξ
  refine ⟨?_, ?_⟩
  · have h2 : HasDerivAt f (deriv f (1 * ξ)) (1 * ξ) := by
      rw [one_mul]; exact (hf.differentiableAt (isOpen_ball.mem_nhds hξ)).hasDerivAt
    have hd1 := (h2.comp 1 (hm 1)).const_mul ξ⁻¹
    change deriv (fun y ↦ ξ⁻¹ * (f ∘ fun s ↦ s * ξ) y) 1 = deriv f ξ
    rw [hd1.deriv, one_mul]; field_simp [hξ0]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun t : ℂ ↦ ξ⁻¹ * f (t * ξ)) =ᶠ[𝓝 (1 : ℂ)] fun t ↦ deriv f (t * ξ) := by
      filter_upwards [(isOpen_ball.preimage (continuous_id.mul continuous_const)).mem_nhds
        (show (1 : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 by rwa [one_mul])] with t ht
      have hdt := (((hf.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt.comp t
        (hm t)).const_mul ξ⁻¹)
      change deriv (fun y ↦ ξ⁻¹ * (f ∘ (id * fun x ↦ ξ)) y) t = deriv f (t * ξ)
      rw [hdt.deriv]; change ξ⁻¹ * (deriv f (t * ξ) * ξ) = deriv f (t * ξ); field_simp [hξ0]
    rw [hev.deriv_eq]
    have h2 : HasDerivAt (deriv f) (deriv (deriv f) (1 * ξ)) (1 * ξ) := by
      rw [one_mul]
      exact ((hf.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hξ)).hasDerivAt
    have hd2 := h2.comp 1 (hm 1)
    change deriv (deriv f ∘ fun s ↦ s * ξ) 1 = ξ * deriv (deriv f) ξ
    rw [hd2.deriv, one_mul]; ring

/-- **Lemma 2.2**: If $u \in X$ has $\|u\| = 1$, $T_u \in T(u)$, $f \in \mathcal{S}$
is schlicht on $\mathbb{U}$, and $f \in \mathcal{F}_O(\lambda)$, then the Roper--Suffridge
extension $F(x) = \frac{f(T_u x)}{T_u x} x$ belongs to $\widehat{\mathcal{F}}_\lambda(\mathbb{B})$.
-/
theorem lemma_L1_radialLift_mem_ozakiTypeB [CompleteSpace X] {f : ℂ → ℂ} {u : X} (hu : ‖u‖ = 1)
    {T_u : StrongDual ℂ X} (hTu : T_u ∈ supportFunctionals u)
    (hf_schlicht : Complex.IsSchlicht f) {lam : ℝ} (hf_ozaki : IsOzakiCloseToConvex lam f) :
    IsOzakiTypeB lam (radialLift f T_u) := by
  obtain ⟨hlam1, hlam2, hf_diff, hf0, hf'0, hdf_ne, hre⟩ := hf_ozaki
  let ψ : ℂ → ℂ := dslope f 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf_diff
  have hmul_f : ∀ z : ℂ, z * ψ z = f z := fun z ↦ by
    simpa [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hf0 z
  have hψ_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [ψ, dslope_same, hf'0]
    · intro h0; have hmul := hmul_f z; rw [h0, mul_zero] at hmul
      exact hz0 (hf_schlicht.injOn hz (mem_ball_self zero_lt_one) (hmul.symm.trans hf0.symm))
  have hψ_add_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ z + z * deriv ψ z = deriv f z := fun z hz ↦ by
    have hprod := (hasDerivAt_id z).mul
      ((hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
    change HasDerivAt (fun w : ℂ ↦ w * ψ w) (1 * ψ z + z * deriv ψ z) z at hprod
    rw [show (fun w : ℂ ↦ w * ψ w) = f from funext hmul_f] at hprod
    simpa [one_mul] using hprod.deriv.symm
  have hTu_ball : ∀ x ∈ Metric.ball (0 : X) 1, T_u x ∈ Metric.ball (0 : ℂ) 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖T_u x‖ ≤ ‖T_u‖ * ‖x‖ := T_u.le_opNorm x
      _ < 1 * ‖u‖ := by rw [hTu.2, hu]; linarith
      _ = 1 := by rw [hu, mul_one]
  let h : X → ℂ := fun x ↦ ψ (T_u x)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : X) 1) :=
    hψ_diff.comp T_u.differentiable.differentiableOn hTu_ball
  have hF_eq : radialLift f T_u = fun y ↦ h y • y := rfl
  have hF_loc : IsLocallyBiholomorphicOnBall (radialLift f T_u) := by
    rw [hF_eq]; refine ⟨fun x hx ↦ (hasFDerivAt_smul_id
      (hh_diff.differentiableAt (isOpen_ball.mem_nhds hx))).differentiableAt.differentiableWithinAt,
      fun x hx ↦ ?_⟩
    have hzx := hTu_ball x hx
    have hh_fd : fderiv ℂ h x = deriv ψ (T_u x) • T_u :=
      ((hψ_diff.differentiableAt (isOpen_ball.mem_nhds hzx)).hasDerivAt.comp_hasFDerivAt
        x T_u.hasFDerivAt).fderiv
    have hcL : h x + fderiv ℂ h x x ≠ 0 := by
      rw [hh_fd, smul_apply, smul_eq_mul, mul_comm]; dsimp [h]; rw [hψ_add_deriv _ hzx]
      exact hdf_ne _ hzx
    exact ⟨smulIdEquiv (hψ_ne _ hzx) (fderiv ℂ h x) x hcL,
      hasFDerivAt_smul_id (hh_diff.differentiableAt (isOpen_ball.mem_nhds hx))⟩
  have hF_norm : IsNormalizedOnBall (radialLift f T_u) := ⟨radialLift_zero f T_u, by
    simpa [hF_eq, show h 0 = 1 by simp [h, ψ, dslope_same, hf'0]] using (hasFDerivAt_smul_id
      (hh_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))).fderiv⟩
  refine ⟨hlam1, hlam2, hF_norm, hF_loc, fun x hx hx0 T hT ↦ ?_⟩
  rw [hF_eq, ozakiAuxMap_smul_id_slice (hF_eq ▸ hF_loc) hx hx0 hT]
  set z : ℂ := T_u x; have hz : z ∈ Metric.ball (0 : ℂ) 1 := hTu_ball x hx
  by_cases hz0 : z = 0
  · rw [show (fun t : ℂ ↦ t * h (t • x)) = id by
        ext t; simp [h, ψ, map_smul, z, hz0, dslope_same, hf'0],
      deriv_id, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext deriv_id, deriv_const]
    simp only [zero_div, add_zero, one_re]; linarith
  · have hφ_eq : (fun t : ℂ ↦ t * h (t • x)) = fun t : ℂ ↦ z⁻¹ * f (t * z) := by
      ext t; simp only [h, map_smul, smul_eq_mul]
      calc t * ψ (t * z) = z⁻¹ * ((t * z) * ψ (t * z)) := by field_simp [hz0]
        _ = z⁻¹ * f (t * z) := by rw [hmul_f]
    obtain ⟨hd1, hd2⟩ := slice_deriv_one_two hf_diff hz hz0
    rw [hφ_eq, hd1, hd2]; exact (hre z hz).le

end RadialLift

/-! ### Directional slices, single-direction counterexample, and scalar-product coefficients -/

section ScalarProductLemmas

private lemma isNormalizedCaratheodory_shift {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1)) (hφ0 : φ 0 = 1)
    (hφ_re : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, 1 / 2 - lam ≤ (φ ξ).re) :
    Complex.IsNormalizedCaratheodory
      (fun ξ ↦ (φ ξ - ((1 / 2 - lam : ℝ) : ℂ)) / ((1 / 2 + lam : ℝ) : ℂ)) := by
  have hc_pos : (0 : ℝ) < 1 / 2 + lam := by linarith
  have hc_ne : ((1 / 2 + lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨(hφ_diff.sub (differentiableOn_const ((1 / 2 - lam : ℝ) : ℂ))).div_const _,
    fun ξ hξ ↦ ?_⟩, ?_⟩
  · simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    exact div_nonneg (sub_nonneg.mpr (hφ_re ξ hξ)) hc_pos.le
  · have hnum : (1 : ℂ) - ((1 / 2 - lam : ℝ) : ℂ) = ((1 / 2 + lam : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; ring
    simp only [hφ0, hnum, div_self hc_ne]

private lemma ozaki_caratheodory_coeffs {lam : ℝ} {f p : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hf'0 : deriv f 0 = 1)
    (hp : Complex.IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z * iteratedDeriv 2 f z / deriv f z =
        ((1 / 2 + lam : ℝ) : ℂ) * p z + ((1 / 2 - lam : ℝ) : ℂ)) :
    taylorCoeff f 2 = (1 / 4 : ℂ) * taylorCoeff p 1 * ((1 + 2 * lam : ℝ) : ℂ) ∧
      taylorCoeff f 3 = (1 / 12 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
        (taylorCoeff p 2 + (1 / 2 : ℂ) * taylorCoeff p 1 ^ 2 * ((1 + 2 * lam : ℝ) : ℂ)) ∧
      taylorCoeff f 4 = (1 / 24 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
        (taylorCoeff p 3 + (3 / 4 : ℂ) * taylorCoeff p 1 * taylorCoeff p 2 *
            ((1 + 2 * lam : ℝ) : ℂ) +
          (1 / 8 : ℂ) * taylorCoeff p 1 ^ 3 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2) := by
  have hp_diff : DifferentiableOn ℂ p (Metric.ball (0 : ℂ) 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (Complex.isNormalizedCaratheodory_iff.mp hp).2
  set c : ℂ := ((1 / 2 + lam : ℝ) : ℂ)
  have hc_eq : c = ((1 + 2 * lam : ℝ) : ℂ) / 2 := by dsimp [c]; push_cast; ring
  have hev_ne : ∀ᶠ z in 𝓝 (0 : ℂ), deriv f z ≠ 0 :=
    ((hf.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt.eventually_ne
      (by simp [hf'0])
  have hev_rel : (fun z : ℂ ↦ z * iteratedDeriv 2 f z) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ c * ((p z - 1) * deriv f z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hev_ne] with z hz hdz
    have hdiv : z * iteratedDeriv 2 f z / deriv f z = c * (p z - 1) := by
      rw [eq_sub_iff_add_eq'.mpr (heq z hz)]
      dsimp [c]; push_cast; ring
    rw [← mul_assoc]; exact (div_eq_iff hdz).mp hdiv
  have hf_c := contDiffAt_1d_iteratedDeriv hf; have hp_c := contDiffAt_1d_iteratedDeriv hp_diff
  have hlhs_deriv : ∀ n : ℕ, iteratedDeriv (n + 1) (fun z : ℂ ↦ z * iteratedDeriv 2 f z) 0 =
      ((n + 1 : ℕ) : ℂ) * iteratedDeriv (n + 2) f 0 := fun n ↦ by
    rw [show (fun z : ℂ ↦ z * iteratedDeriv 2 f z) = id * iteratedDeriv 2 f from rfl,
      iteratedDeriv_mul (n := n + 1) (x := (0 : ℂ)) contDiff_id.contDiffAt (hf_c 2 (n + 1)),
      Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, iteratedDeriv_one, deriv_id,
        Nat.add_sub_cancel, mul_one]
      rw [iteratedDeriv_comp_iteratedDeriv]
    · intro i _ hi1; rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
        rw [show 2 + k = k + 1 + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']; simp
    · intro hnot; simp at hnot
  have hrhs_deriv : ∀ n : ℕ, iteratedDeriv n (fun z : ℂ ↦ c * ((p z - 1) * deriv f z)) 0 =
      c * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i (fun z ↦ p z - 1) 0 *
        iteratedDeriv (n - i) (deriv f) 0 := fun n ↦ by
    have hp0_c : ContDiffAt ℂ n (fun z ↦ p z - 1) 0 :=
      (by simpa [iteratedDeriv_zero] using hp_c 0 n : ContDiffAt ℂ n p 0).sub
        contDiff_const.contDiffAt
    rw [show (fun z : ℂ ↦ c * ((p z - 1) * deriv f z)) = c • ((fun z ↦ p z - 1) * deriv f) from rfl,
      iteratedDeriv_const_smul_field, smul_eq_mul, iteratedDeriv_mul
      hp0_c (by simpa [iteratedDeriv_one] using hf_c 1 n)]
  have hq_0 : iteratedDeriv 0 (fun z ↦ p z - 1) 0 = 0 := by simp [hp0]
  have hq_succ : ∀ k : ℕ,
      iteratedDeriv (k + 1) (fun z ↦ p z - 1) 0 = iteratedDeriv (k + 1) p 0 := fun k ↦ by
    have hp_k : ContDiffAt ℂ (k + 1) p 0 := by simpa [iteratedDeriv_zero] using hp_c 0 (k + 1)
    rw [show (fun z : ℂ ↦ p z - 1) = p - fun _ ↦ (1 : ℂ) from rfl,
      iteratedDeriv_sub hp_k contDiff_const.contDiffAt, iteratedDeriv_const]; simp
  have heq1 := hev_rel.iteratedDeriv_eq 1
  have heq2 := hev_rel.iteratedDeriv_eq 2
  have heq3 := hev_rel.iteratedDeriv_eq 3
  rw [hlhs_deriv 0, hrhs_deriv 1] at heq1; rw [hlhs_deriv 1, hrhs_deriv 2] at heq2
  rw [hlhs_deriv 2, hrhs_deriv 3] at heq3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, Nat.sub_self, Nat.sub_zero, hq_0, hq_succ]
    at heq1 heq2 heq3
  norm_num at heq1 heq2 heq3
  simp only [← iteratedDeriv_succ', hf'0] at heq1 heq2 heq3
  norm_num at heq1 heq2 heq3
  have hd2_eq : deriv (deriv f) 0 = iteratedDeriv 2 f 0 := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
  rw [hd2_eq] at heq2 heq3
  have ha2_raw : iteratedDeriv 2 f 0 = c * deriv p 0 := by linear_combination heq1
  have ha3_raw : iteratedDeriv 3 f 0 =
      (2 : ℂ)⁻¹ * c * (iteratedDeriv 2 p 0 + 2 * c * deriv p 0 ^ 2) := by
    linear_combination (2 : ℂ)⁻¹ * heq2 + c * deriv p 0 * ha2_raw
  have ha4_raw : iteratedDeriv 4 f 0 =
      (3 : ℂ)⁻¹ * c * (iteratedDeriv 3 p 0 + 3 * c * deriv p 0 * iteratedDeriv 2 p 0 +
        (3 / 2 : ℂ) * c * (iteratedDeriv 2 p 0 + 2 * c * deriv p 0 ^ 2) * deriv p 0) := by
    linear_combination (3 : ℂ)⁻¹ * heq3 + c * iteratedDeriv 2 p 0 * ha2_raw +
      c * deriv p 0 * ha3_raw
  refine ⟨?_, ?_, ?_⟩ <;> simp only [taylorCoeff_def, Nat.factorial, iteratedDeriv_one,
    ha2_raw, ha3_raw, ha4_raw, hc_eq] <;> push_cast <;> ring

private lemma hasDerivAt_normSq_comp {g : ℝ → ℂ} {g' : ℂ} {t₀ : ℝ} (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t : ℝ ↦ Complex.normSq (g t))
      (2 * (starRingEnd ℂ (g t₀) * g').re) t₀ := by
  have hre : HasDerivAt (fun t : ℝ ↦ (g t).re) g'.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hg
  have him : HasDerivAt (fun t : ℝ ↦ (g t).im) g'.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hg
  rw [show (fun t : ℝ ↦ Complex.normSq (g t)) = fun t ↦ (g t).re ^ 2 + (g t).im ^ 2 by
    ext t; simp [Complex.normSq_apply, sq]]
  refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_; simp [Complex.mul_re]; ring

private lemma isOzakiCloseToConvex_isSchlicht {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) : Complex.IsSchlicht f := by
  obtain ⟨hlam1, hlam2, hf_diff, hf0, hf'0, hdf_ne, p, hp, heq⟩ :=
    isOzakiCloseToConvex_iff_exists_caratheodory.mp hf
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hf1_diff : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) 1) :=
    (hf_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hf2_diff : DifferentiableOn ℂ (iteratedDeriv 2 f) (Metric.ball (0 : ℂ) 1) := by
    rw [show iteratedDeriv 2 f = deriv (deriv f) by
      ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hf1_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  obtain ⟨L₀, hL₀⟩ := (hf2_diff.div hf1_diff hdf_ne).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ L₀ z - L₀ 0
  have hL_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt L (iteratedDeriv 2 f z / deriv f z) z := fun z hz ↦ (hL₀ z hz).sub_const (L₀ 0)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hL0 : L 0 = 0 := sub_self _
  have hdf_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = Complex.exp (L z) := fun z hz ↦ by
    have hk_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun u ↦ deriv f u * Complex.exp (-L u)) 0 w := fun w hw ↦ by
      have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f w) w := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hf1_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      refine (hd1.mul ((hL_deriv w hw).neg).cexp).congr_deriv ?_
      have hne := hdf_ne w hw; field_simp [hne]; ring
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hk_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hk_deriv w hw).deriv) hz h0
    rw [show deriv f 0 * Complex.exp (-L 0) = 1 by simp [hf'0, hL0]] at hconst
    rw [← one_mul (Complex.exp (L z)), ← hconst, mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, mul_one]
  have hc_pos : (0 : ℝ) < 1 + 2 * lam := by linarith
  have hc_ne : (1 + 2 * (lam : ℂ)) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hmul_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * (iteratedDeriv 2 f z / deriv f z) = ((1 / 2 + lam : ℝ) : ℂ) * (p z - 1) := fun z hz ↦ by
    rw [← mul_div_assoc, eq_sub_iff_add_eq'.mpr (heq z hz)]; push_cast; ring
  set α : ℝ := 1 / (1 + 2 * lam); set β : ℝ := 2 * lam / (1 + 2 * lam)
  let H : ℂ → ℂ := fun z ↦ Complex.exp ((α : ℂ) * L z); let w : ℂ → ℂ := fun z ↦ 1 - (H z)⁻¹
  have hw0 : w 0 = 0 := by simp [w, H, hL0]
  have hw_diff : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) := (differentiableOn_const 1).sub
    ((differentiableOn_const (α : ℂ) |>.mul hL_diff).cexp.inv fun _ _ ↦ Complex.exp_ne_zero _)
  have hw_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv w z / (1 - w z) = (1 / 2 : ℂ) * (p z - 1) := fun z hz ↦ by
    have hH_ne : H z ≠ 0 := Complex.exp_ne_zero _
    have hdw := (((hL_deriv z hz).const_mul (α : ℂ)).cexp.inv hH_ne).const_sub (1 : ℂ)
    change z * deriv (fun x ↦ 1 - (fun x ↦ Complex.exp ((α : ℂ) * L x))⁻¹ x) z / (1 - w z) = _
    rw [hdw.deriv, show 1 - w z = (H z)⁻¹ by simp [w],
      show z * -(-(Complex.exp ((α : ℂ) * L z) * ((α : ℂ) * (iteratedDeriv 2 f z / deriv f z))) /
          Complex.exp ((α : ℂ) * L z) ^ 2) / (H z)⁻¹ =
        (α : ℂ) * (z * (iteratedDeriv 2 f z / deriv f z)) by
        dsimp only [H]; field_simp [hH_ne],
      hmul_eq z hz, show ((1 / 2 + lam : ℝ) : ℂ) = ((1 + 2 * lam : ℝ) : ℂ) / 2 by push_cast; ring]
    dsimp [α]; push_cast; field_simp [hc_ne]
  have hw_lt_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ < 1 := by
    by_contra hnot; push Not at hnot; obtain ⟨z₁, hz₁, hz₁_ge⟩ := hnot
    set R : ℝ := ‖z₁‖; have hR_lt : R < 1 := mem_ball_zero_iff.mp hz₁
    have hK_comp : CompactSpace (Metric.closedBall (0 : ℂ) R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
    obtain ⟨⟨z₀, hz₀_ball_R⟩, hz₀_ge, hz₀_min⟩ :=
      (isClosed_Ici.preimage ((hw_diff.mono
        (Metric.closedBall_subset_ball hR_lt)).continuousOn.domRestrict.norm)).isCompact
        |>.exists_isMinOn ⟨⟨z₁, mem_closedBall_zero_iff.mpr le_rfl⟩, hz₁_ge⟩
        continuous_subtype_val.norm.continuousOn
    set r₀ : ℝ := ‖z₀‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr fun h0 ↦ by
      have hge : 1 ≤ ‖w z₀‖ := hz₀_ge; rw [h0, hw0, norm_zero] at hge; linarith
    have hr₀_lt : r₀ < 1 := (mem_closedBall_zero_iff.mp hz₀_ball_R).trans_lt hR_lt
    have hw_lt_r₀ : ∀ z : ℂ, ‖z‖ < r₀ → ‖w z‖ < 1 := fun z hz ↦ by
      by_contra hge; push Not at hge
      have hz_R : z ∈ Metric.closedBall (0 : ℂ) R :=
        mem_closedBall_zero_iff.mpr (hz.le.trans (mem_closedBall_zero_iff.mp hz₀_ball_R))
      exact not_lt.mpr (hz₀_min (show (⟨z, hz_R⟩ : Metric.closedBall (0 : ℂ) R) ∈ _ from hge)) hz
    have hw_sph_le : ∀ w₀ : ℂ, ‖w₀‖ = r₀ → ‖w w₀‖ ≤ 1 := fun w₀ hw₀ ↦ by
      have ht_tend : Tendsto (fun n : ℕ ↦ ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * w₀) atTop (𝓝 w₀) := by
        have ht_real : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))))
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_real).mul_const w₀
      refine le_of_tendsto ((hw_diff.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (hw₀ ▸ hr₀_lt)))).continuousAt.norm.tendsto.comp ht_tend)
        (Eventually.of_forall fun n ↦ (hw_lt_r₀ _ ?_).le)
      rw [norm_mul, hw₀, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))]
      have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      nlinarith
    have hz₀_one : ‖w z₀‖ = 1 := le_antisymm (hw_sph_le z₀ rfl) hz₀_ge
    have hschwarz : ∀ t : ℝ, 0 ≤ t → t < 1 → ‖w ((t : ℂ) * z₀)‖ ≤ t := fun t ht0 ht1 ↦ by
      let φ : ℂ → ℂ := fun ζ ↦ w (ζ * z₀)
      have hφ_maps : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
        rw [mem_ball_zero_iff] at hζ ⊢
        refine hw_lt_r₀ (ζ * z₀) ?_
        rw [norm_mul]; exact mul_lt_of_lt_one_left hr₀_pos hζ
      have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
        hw_diff.comp (differentiable_id.mul_const z₀).differentiableOn fun ζ hζ ↦
          Metric.ball_subset_ball hr₀_lt.le (by
            rw [mem_ball_zero_iff, norm_mul] at *; exact mul_lt_of_lt_one_left hr₀_pos hζ)
      have hle := Complex.norm_le_norm_of_mapsTo_ball hφ_diff
        (fun ζ hζ ↦ Metric.ball_subset_closedBall (hφ_maps hζ)) (by simp [φ, hw0])
        (mem_ball_zero_iff.mpr
          (by rw [norm_neg (a := (t : ℂ)), Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht1))
      simpa [φ, hw0, Real.norm_of_nonneg ht0] using hle
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr₀_lt
    have hdw_at := (hw_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
    have hdw_at1 : HasDerivAt w (deriv w z₀) (((1 : ℝ) : ℂ) * z₀) := by simpa using hdw_at
    have hrad_c : HasDerivAt (fun t : ℝ ↦ w ((t : ℂ) * z₀)) (z₀ * deriv w z₀) 1 := by
      simpa [Function.comp_def, mul_comm] using hdw_at1.comp (1 : ℝ)
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) (hasDerivAt_id 1)).mul_const z₀)
    have hrad : HasDerivAt (fun t : ℝ ↦ Complex.normSq (w ((t : ℂ) * z₀)))
        (2 * (starRingEnd ℂ (w z₀) * (z₀ * deriv w z₀)).re) 1 := by
      simpa using hasDerivAt_normSq_comp hrad_c
    have hrad_ge : 2 ≤ 2 * (starRingEnd ℂ (w z₀) * (z₀ * deriv w z₀)).re := by
      have htend2 : Tendsto (fun h : ℝ ↦ (2 : ℝ) + h) (𝓝[<] 0) (𝓝 2) := by
        have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[<] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add h0
      refine le_of_tendsto_of_tendsto htend2 hrad.tendsto_slope_zero_left ?_
      filter_upwards [Ioo_mem_nhdsLT (a := (-1 : ℝ)) (b := 0) (by norm_num)] with h hh
      set t : ℝ := 1 + h
      have ht0 : 0 < t := by linarith [hh.1]
      have ht1 : t < 1 := by linarith [hh.2]
      have hnsq_t : Complex.normSq (w ((t : ℂ) * z₀)) ≤ t ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        exact sq_le_sq' (by linarith [norm_nonneg (w ((t : ℂ) * z₀))]) (hschwarz t ht0.le ht1)
      rw [smul_eq_mul, inv_mul_eq_div,
        show Complex.normSq (w (((1 : ℝ) : ℂ) * z₀)) = 1 by
          simp [Complex.normSq_eq_norm_sq, hz₀_one],
        le_div_iff_of_neg hh.2]
      have ht_sq : t ^ 2 - 1 = (2 + h) * h := by dsimp [t]; ring
      linarith
    have hdw_at0 : HasDerivAt w (deriv w z₀) (Complex.exp (((0 : ℝ) : ℂ) * I) * z₀) := by
      simpa using hdw_at
    have hang_c : HasDerivAt (fun θ : ℝ ↦ w (Complex.exp ((θ : ℂ) * I) * z₀))
        (I * z₀ * deriv w z₀) 0 := by
      simpa [Function.comp_def, mul_comm, mul_assoc] using hdw_at0.comp (0 : ℝ)
        (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_id 0)).mul_const I).cexp.mul_const z₀)
    have hang : HasDerivAt (fun θ : ℝ ↦ Complex.normSq (w (Complex.exp ((θ : ℂ) * I) * z₀)))
        (2 * (starRingEnd ℂ (w z₀) * (I * z₀ * deriv w z₀)).re) 0 := by
      simpa using hasDerivAt_normSq_comp hang_c
    have hang_eq : 2 * (starRingEnd ℂ (w z₀) * (I * z₀ * deriv w z₀)).re = 0 := by
      refine (IsMaxOn.isLocalMax (s := univ) (fun θ _ ↦ ?_) univ_mem).hasDerivAt_eq_zero hang
      simp only [Complex.normSq_eq_norm_sq, ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        hz₀_one, one_pow]
      exact (sq_le_one_iff₀ (norm_nonneg _)).mpr (hw_sph_le _ (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
    set ζ : ℂ := starRingEnd ℂ (w z₀) * (z₀ * deriv w z₀)
    have hζ_im : ζ.im = 0 := by
      have hI : (I * ζ).re = 0 := by
        rw [show I * ζ = starRingEnd ℂ (w z₀) * (I * z₀ * deriv w z₀) by dsimp [ζ]; ring]; linarith
      simpa using hI
    have hw_conj : w z₀ * starRingEnd ℂ (w z₀) = 1 := by rw [Complex.mul_conj', hz₀_one]; norm_num
    have hzw_eq : z₀ * deriv w z₀ = w z₀ * ζ := by
      simp [ζ, ← mul_assoc, hw_conj]
    have hH_ne0 : H z₀ ≠ 0 := Complex.exp_ne_zero _
    have hw_ne1 : 1 - w z₀ ≠ 0 := by simp [w, hH_ne0]
    have hre_mob : (w z₀ / (1 - w z₀)).re = -1 / 2 := by
      have hden_pos : 0 < Complex.normSq (1 - w z₀) := Complex.normSq_pos.mpr hw_ne1
      have hsum_half : w z₀ / (1 - w z₀) + 1 / 2 =
          ((1 + w z₀) * starRingEnd ℂ (1 - w z₀)) /
            (2 * ((Complex.normSq (1 - w z₀) : ℝ) : ℂ)) := by
        rw [div_add_div _ _ hw_ne1 two_ne_zero, div_eq_div_iff (mul_ne_zero hw_ne1 two_ne_zero)
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hden_pos.ne'))]
        have hmc : (1 - w z₀) * starRingEnd ℂ (1 - w z₀) =
            ((Complex.normSq (1 - w z₀) : ℝ) : ℂ) := Complex.mul_conj (1 - w z₀)
        calc (w z₀ * 2 + (1 - w z₀) * 1) * (2 * ((Complex.normSq (1 - w z₀) : ℝ) : ℂ))
            = (w z₀ * 2 + (1 - w z₀) * 1) * (2 * ((1 - w z₀) * starRingEnd ℂ (1 - w z₀))) := by
              rw [hmc]
          _ = (1 + w z₀) * starRingEnd ℂ (1 - w z₀) * ((1 - w z₀) * 2) := by ring
      have hre0 := congrArg Complex.re hsum_half
      rw [Complex.add_re, show 2 * ((Complex.normSq (1 - w z₀) : ℝ) : ℂ) =
        ((2 * Complex.normSq (1 - w z₀) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
        show ((1 + w z₀) * starRingEnd ℂ (1 - w z₀)).re = 0 by
          rw [show (1 + w z₀) * starRingEnd ℂ (1 - w z₀) = w z₀ - starRingEnd ℂ (w z₀) by
            simp only [map_sub, map_one]; linear_combination -hw_conj]; simp, zero_div] at hre0
      norm_num at hre0; linarith
    have hcontra := congrArg Complex.re (hw_ode z₀ hz₀_ball)
    rw [hzw_eq, mul_comm (w z₀) ζ, mul_div_assoc] at hcontra
    simp only [Complex.mul_re, hζ_im, zero_mul, sub_zero, hre_mob, one_re, sub_re] at hcontra
    norm_num at hcontra; have hp_pos := hp.re_pos hz₀_ball; nlinarith
  have hH_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (H z).re := fun z hz ↦ by
    have hinv_re : 0 < ((H z)⁻¹).re := Complex.re_pos_of_norm_sub_one_lt_one (by
      simpa [w, norm_sub_rev] using hw_lt_one z hz)
    rw [Complex.inv_re] at hinv_re
    exact pos_of_mul_pos_left hinv_re (inv_nonneg.mpr (Complex.normSq_nonneg _))
  obtain ⟨g₀, hg₀⟩ := ((differentiableOn_const (β : ℂ) |>.mul hL_diff).cexp).isExactOn_ball
  let g : ℂ → ℂ := fun z ↦ g₀ z - g₀ 0
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g (Complex.exp ((β : ℂ) * L z)) z :=
    fun z hz ↦ (hg₀ z hz).sub_const (g₀ 0)
  have hg_conv : Complex.IsConvexAnalytic g := by
    rw [Complex.isConvexAnalytic_iff, Complex.isNormalizedAnalytic_iff]
    refine ⟨⟨fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt, sub_self _,
      by simp [(hg_deriv 0 h0).deriv, hL0]⟩,
      fun z hz ↦ by rw [(hg_deriv z hz).deriv]; exact Complex.exp_ne_zero _, fun z hz ↦ ?_⟩
    have hdg_eq : deriv g =ᶠ[𝓝 z] fun u ↦ Complex.exp ((β : ℂ) * L u) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun u hu ↦ (hg_deriv u hu).deriv
    have hexp_ne : Complex.exp ((β : ℂ) * L z) ≠ 0 := Complex.exp_ne_zero _
    rw [hdg_eq.deriv_eq, (hg_deriv z hz).deriv, (((hL_deriv z hz).const_mul (β : ℂ)).cexp).deriv,
      show 1 + z * (Complex.exp ((β : ℂ) * L z) * ((β : ℂ) *
        (iteratedDeriv 2 f z / deriv f z))) / Complex.exp ((β : ℂ) * L z) =
        1 + (β : ℂ) * (z * (iteratedDeriv 2 f z / deriv f z)) by field_simp [hexp_ne],
      hmul_eq z hz, show 1 + (β : ℂ) * (((1 / 2 + lam : ℝ) : ℂ) * (p z - 1)) =
        ((1 - lam : ℝ) : ℂ) + (lam : ℂ) * p z by dsimp [β]; push_cast; field_simp [hc_ne]; ring]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; have hp_pos := hp.re_pos hz; nlinarith
  refine (Complex.isCloseToConvex_iff.mpr ⟨Complex.isNormalizedAnalytic_iff.mpr
    ⟨hf_diff, hf0, hf'0⟩, g, hg_conv, fun z hz ↦ ?_⟩).isSchlicht
  rw [hdf_exp z hz, (hg_deriv z hz).deriv, ← Complex.exp_sub,
    show L z - (β : ℂ) * L z = (α : ℂ) * L z by dsimp [α, β]; push_cast; field_simp [hc_ne]; ring]
  exact hH_re z hz

/-- **Lemma 2.3 (forward slice reduction)**: If $g : \mathbb{B} \to \mathbb{C}$ is
holomorphic with $g(0) = 1$ and $F(x) = g(x) x \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$,
then for every unit vector $x_0 \in \partial\mathbb{B}$, the one-variable slice
$f(\xi) = g(\xi x_0) \xi$ belongs to $\mathcal{F}_O(\lambda)$, and for every
$T_{x_0} \in T(x_0)$ and $n \ge 1$, the directional coefficients of $F$ along $(T_{x_0}, x_0)$
coincide with `taylorCoeff f n`. -/
theorem lemma_L2_slice_of_mem_ozakiTypeB {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {lam : ℝ} {g : X → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : X) 1))
    (hg0 : g 0 = 1) (hF : IsOzakiTypeB lam (fun x ↦ g x • x)) {x₀ : X} (hx₀ : ‖x₀‖ = 1) :
    IsOzakiCloseToConvex lam (fun ξ : ℂ ↦ g (ξ • x₀) * ξ) ∧
      ∀ {T_x₀ : StrongDual ℂ X}, T_x₀ ∈ supportFunctionals x₀ → ∀ {n : ℕ}, 1 ≤ n →
        dirCoeff (fun x ↦ g x • x) T_x₀ x₀ n = taylorCoeff (fun ξ : ℂ ↦ g (ξ • x₀) * ξ) n := by
  obtain ⟨hlam1, hlam2, _, hF_loc, hF_re⟩ := hF
  let F : X → X := fun x ↦ g x • x; let f : ℂ → ℂ := fun ξ ↦ g (ξ • x₀) * ξ
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀
  have hslice_mem : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, ξ • x₀ ∈ Metric.ball (0 : X) 1 := fun ξ hξ ↦ by
    rw [mem_ball_zero_iff, norm_smul, hx₀, mul_one] at *; exact hξ
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (hg.comp (differentiable_id.smul_const x₀).differentiableOn hslice_mem).mul differentiableOn_id
  have hf0 : f 0 = 0 := by simp [f]
  have hf'0 : deriv f 0 = 1 := by
    have hg0_at : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • x₀) := by
      rw [zero_smul]
      exact (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasFDerivAt
    have h0_at : HasDerivAt f 1 0 := by
      have hm := (hg0_at.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℂ)).smul_const x₀)).mul
        (hasDerivAt_id (0 : ℂ))
      exact hm.congr_deriv (by simp [hg0])
    exact h0_at.deriv
  have hdf_eq_fderiv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
      fderiv ℂ F (ξ • x₀) x₀ = deriv f ξ • x₀ := fun ξ hξ ↦ by
    have h1 : HasDerivAt (fun t : ℂ ↦ F (t • x₀)) (fderiv ℂ F (ξ • x₀) x₀) ξ := by
      simpa [Function.comp_def] using ((hF_loc.1.differentiableAt
        (isOpen_ball.mem_nhds (hslice_mem ξ hξ))).hasFDerivAt.comp_hasDerivAt
        ξ ((hasDerivAt_id ξ).smul_const x₀))
    rw [show (fun t : ℂ ↦ F (t • x₀)) = fun t : ℂ ↦ f t • x₀ by
      ext t; simp only [F, f]; rw [smul_smul, mul_comm]] at h1
    exact h1.unique
      (((hf_diff.differentiableAt (isOpen_ball.mem_nhds hξ)).hasDerivAt).smul_const x₀)
  have hdf_ne : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, deriv f ξ ≠ 0 := fun ξ hξ h0 ↦ by
    have h1 := fderivInv_apply_fderiv hF_loc (hslice_mem ξ hξ) x₀
    rw [hdf_eq_fderiv ξ hξ, h0, zero_smul, map_zero] at h1; exact hx₀_ne h1.symm
  have hre_le : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
      1 / 2 - lam ≤ (1 + ξ * iteratedDeriv 2 f ξ / deriv f ξ).re := fun ξ hξ ↦ by
    by_cases hξ0 : ξ = 0
    · subst hξ0; simp only [zero_mul, zero_div, add_zero, one_re]; linarith
    · have hξx_ne : ξ • x₀ ≠ 0 := smul_ne_zero hξ0 hx₀_ne
      obtain ⟨T, hT⟩ := nonempty_supportFunctionals hξx_ne
      have haux := ozakiAuxMap_smul_id_slice hF_loc (hslice_mem ξ hξ) hξx_ne hT
      obtain ⟨hd1, hd2⟩ := slice_deriv_one_two hf_diff hξ hξ0
      rw [show (fun t : ℂ ↦ t * g (t • (ξ • x₀))) = fun t : ℂ ↦ ξ⁻¹ * f (t * ξ) by
        ext t; simp only [f, smul_smul]; field_simp [hξ0], hd1, hd2] at haux
      have hle := hF_re (ξ • x₀) (hslice_mem ξ hξ) hξx_ne T hT; rwa [haux] at hle
  have hre_lt : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
      1 / 2 - lam < (1 + ξ * iteratedDeriv 2 f ξ / deriv f ξ).re := by
    have hc_pos : (0 : ℝ) < 1 / 2 + lam := by linarith
    have hf1_diff := (hf_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have hf2_diff : DifferentiableOn ℂ (iteratedDeriv 2 f) (Metric.ball (0 : ℂ) 1) := by
      rw [show iteratedDeriv 2 f = deriv (deriv f) by
        ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hf1_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have hq_car := isNormalizedCaratheodory_shift hlam1 ((differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_id.mul hf2_diff).div hf1_diff hdf_ne)) (by simp) hre_le
    intro ξ hξ; have hpos := hq_car.re_pos hξ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Complex.div_ofReal_re,
      Complex.sub_re, Complex.ofReal_re, div_pos_iff_of_pos_right hc_pos] at hpos; linarith
  refine ⟨⟨hlam1, hlam2, hf_diff, hf0, hf'0, hdf_ne, hre_lt⟩, @fun T_x₀ hT n hn ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [dirCoeff_one, taylorCoeff_def, iteratedDeriv_one, hf'0]; simp
  · have hslice : (fun ξ : ℂ ↦ T_x₀ (F (ξ • x₀))) = f := by
      ext ξ; simp [F, f, map_smul, smul_eq_mul, hT.1, hx₀]
    rw [dirCoeff_of_ne_one _ _ _ hn1, taylorCoeff_def,
      ← iteratedDeriv_slice_zero hF_loc.1 T_x₀ hx₀ n, hslice]

/-- **Lemma 2.3 (universalized equivalence)**: For $1/2 \le \lambda \le 1$ and
holomorphic $g : \mathbb{B} \to \mathbb{C}$ with $g(0) = 1$, $F(x) = g(x) x$ belongs to
$\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ if and only if every directional slice
$\xi \mapsto g(\xi x_0) \xi$ ($x_0 \in \partial\mathbb{B}$) belongs to $\mathcal{F}_O(\lambda)$.
-/
theorem lemma_L2_iff_forall_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {g : X → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : X) 1)) (hg0 : g 0 = 1) :
    IsOzakiTypeB lam (fun x ↦ g x • x) ↔
      ∀ x₀ : X, ‖x₀‖ = 1 → IsOzakiCloseToConvex lam (fun ξ : ℂ ↦ g (ξ • x₀) * ξ) := by
  refine ⟨fun hF x₀ hx₀ ↦ (lemma_L2_slice_of_mem_ozakiTypeB hg hg0 hF hx₀).1, fun hall ↦ ?_⟩
  let F : X → X := fun x ↦ g x • x
  have hpolar : ∀ x ∈ Metric.ball (0 : X) 1, x ≠ 0 →
      ∃ (x₀ : X) (ξ : ℂ), ‖x₀‖ = 1 ∧ ξ ≠ 0 ∧ ξ ∈ Metric.ball (0 : ℂ) 1 ∧ ξ • x₀ = x :=
    fun x hx hx0 ↦ ⟨‖x‖⁻¹ • x, (‖x‖ : ℂ),
      by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)],
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0),
      by simpa [mem_ball_zero_iff, Real.norm_of_nonneg (norm_nonneg x)] using hx,
      by simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
  have hF_norm : IsNormalizedOnBall F := ⟨by simp [F], by
    have hd0 := (hasFDerivAt_smul_id
      (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))).fderiv
    change fderiv ℂ (fun y ↦ g y • y) 0 = ContinuousLinearMap.id ℂ X
    rw [hd0, hg0, one_smul]; ext v; simp⟩
  have hF_loc : IsLocallyBiholomorphicOnBall F := by
    refine ⟨fun x hx ↦ (hasFDerivAt_smul_id
      (hg.differentiableAt (isOpen_ball.mem_nhds hx))).differentiableAt.differentiableWithinAt,
      fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨smulIdEquiv (by simp [hg0]) (fderiv ℂ g 0) 0 (by simp [hg0]),
        hasFDerivAt_smul_id
          (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))⟩
    · obtain ⟨x₀, ξ, hx₀_norm, hξ_ne, hξ_ball, hξx₀⟩ := hpolar x hx hx0
      have hf_oz := hall x₀ hx₀_norm
      have hgx_ne : g x ≠ 0 := fun h0 ↦ hξ_ne ((isOzakiCloseToConvex_isSchlicht hf_oz).injOn
        hξ_ball (mem_ball_self zero_lt_one) (by simp [hξx₀, h0]))
      have hcL : g x + fderiv ℂ g x x ≠ 0 := by
        have hg_t : HasDerivAt (fun t : ℂ ↦ g (t • x₀)) (fderiv ℂ g (ξ • x₀) x₀) ξ := by
          simpa [Function.comp_def] using
            ((hg.differentiableAt (isOpen_ball.mem_nhds (hξx₀ ▸ hx))).hasFDerivAt.comp_hasDerivAt
              ξ ((hasDerivAt_id ξ).smul_const x₀))
        have hd_slice_at : HasDerivAt (fun t : ℂ ↦ g (t • x₀) * t) (g x + fderiv ℂ g x x) ξ := by
          refine (hg_t.mul (hasDerivAt_id ξ)).congr_deriv ?_
          simp only [id_eq]
          rw [mul_comm _ ξ, ← smul_eq_mul, ← map_smul, hξx₀, mul_one, add_comm]
        rw [← hd_slice_at.deriv]; exact hf_oz.2.2.2.2.2.1 ξ hξ_ball
      exact ⟨smulIdEquiv hgx_ne (fderiv ℂ g x) x hcL,
        hasFDerivAt_smul_id (hg.differentiableAt (isOpen_ball.mem_nhds hx))⟩
  refine ⟨hlam1, hlam2, hF_norm, hF_loc, fun x hx hx0 T hT ↦ ?_⟩
  rw [ozakiAuxMap_smul_id_slice hF_loc hx hx0 hT]
  obtain ⟨x₀, ξ, hx₀_norm, hξ_ne, hξ_ball, hξx₀⟩ := hpolar x hx hx0
  obtain ⟨_, _, hf_diff, _, _, _, hre⟩ := hall x₀ hx₀_norm
  let f : ℂ → ℂ := fun ζ ↦ g (ζ • x₀) * ζ
  obtain ⟨hd1, hd2⟩ := slice_deriv_one_two hf_diff hξ_ball hξ_ne
  rw [show (fun t : ℂ ↦ t * g (t • x)) = fun t : ℂ ↦ ξ⁻¹ * f (t * ξ) by
    ext t; simp only [f, ← hξx₀, smul_smul]; field_simp [hξ_ne], hd1, hd2]
  exact (hre ξ hξ_ball).le

/-- **Counterexample to the fixed-direction converse in Lemma 2.3**: On $X = \mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`), for $g(z_0, z_1) = 1 + 2 z_1$ and
$x_0 = (1, 0) \in \partial\mathbb{B}$, the single slice $\xi \mapsto g(\xi x_0)\xi = \xi$ belongs
to $\mathcal{F}_O(\lambda)$, yet $F(x) = g(x) x \notin \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
because $g(0, -1/2) = 0$ inside $\mathbb{B}$ so $DF(0, -1/2)$ is not invertible. -/
theorem lemma_L2_fixed_dir_converse_counterexample {lam : ℝ}
    (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1) :
    ∃ (g : EuclideanSpace ℂ (Fin 2) → ℂ) (x₀ : EuclideanSpace ℂ (Fin 2)),
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 1 ∧ ‖x₀‖ = 1 ∧
        IsOzakiCloseToConvex lam (fun ξ : ℂ ↦ g (ξ • x₀) * ξ) ∧
        ¬ IsOzakiTypeB lam (fun x ↦ g x • x) := by
  let g : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 1 + 2 * z.ofLp 1
  let x₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨g, x₀, ((differentiable_const (1 : ℂ)).add ((differentiable_const (2 : ℂ)).mul
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable)).differentiableOn,
    by simp [g], by simp [x₀, PiLp.norm_single], ?_, fun hF ↦ ?_⟩
  · rw [show (fun ξ : ℂ ↦ g (ξ • x₀) * ξ) = id by ext ξ; simp [g, x₀]]
    refine ⟨hlam1, hlam2, differentiableOn_id, rfl, deriv_id _, fun _ _ ↦ by simp [deriv_id],
      fun z _ ↦ ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from
      funext deriv_id, deriv_const]; simp only [mul_zero, zero_div, add_zero, one_re]; linarith
  · let y : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (-(1 / 2 : ℂ))
    obtain ⟨L, hL⟩ := hF.2.2.2.1.2 y
      (by rw [mem_ball_zero_iff]; simp [y, PiLp.norm_single]; norm_num)
    have hline : HasDerivAt (fun t : ℂ ↦ y + t • x₀) x₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const x₀).const_add y
    have hg_at : HasDerivAt (fun t : ℂ ↦ g (y + t • x₀)) 0 0 := by
      rw [show (fun t : ℂ ↦ g (y + t • x₀)) = fun _ ↦ 0 by ext t; simp [g, y, x₀]]
      exact hasDerivAt_const 0 0
    have hLx₀ : L x₀ = 0 := by
      have hgy : g y = 0 := by simp [g, y]
      have hL' : HasFDerivAt (fun x ↦ g x • x)
          (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (y + (0 : ℂ) • x₀) := by
        simpa using hL
      have h1 : HasDerivAt (fun t : ℂ ↦ g (y + t • x₀) • (y + t • x₀)) (L x₀) 0 := by
        simpa [Function.comp_def] using hL'.comp_hasDerivAt 0 hline
      have h2 : HasDerivAt (fun t : ℂ ↦ g (y + t • x₀) • (y + t • x₀)) 0 0 :=
        (hg_at.smul hline).congr_deriv (by simp [hgy])
      exact h1.unique h2
    exact (fun (h0 : x₀ = 0) ↦ by
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
      simp [x₀] at this) (L.injective (by simp [hLx₀]))

/-- **Lemma 2.4**: If $g : \mathbb{B} \to \mathbb{C}$ is holomorphic with
$g(0) = 1$ and $F(x) = g(x) x \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$, then for every
$x_0 \in \partial\mathbb{B}$ and $T_{x_0} \in T(x_0)$, there exists $p \in \mathcal{P}$
(`Complex.IsNormalizedCaratheodory p`) such that the directional coefficients $A_2, A_3, A_4$ of
$F$ satisfy `\eqref{A234}`. -/
theorem lemma_L3_dirCoeff_of_scalar_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {lam : ℝ} {g : X → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : X) 1))
    (hg0 : g 0 = 1) (hF : IsOzakiTypeB lam (fun x ↦ g x • x))
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      dirCoeff (fun x ↦ g x • x) T_x₀ x₀ 2 =
        (1 / 4 : ℂ) * taylorCoeff p 1 * ((1 + 2 * lam : ℝ) : ℂ) ∧
      dirCoeff (fun x ↦ g x • x) T_x₀ x₀ 3 =
        (1 / 12 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
          (taylorCoeff p 2 + (1 / 2 : ℂ) * taylorCoeff p 1 ^ 2 * ((1 + 2 * lam : ℝ) : ℂ)) ∧
      dirCoeff (fun x ↦ g x • x) T_x₀ x₀ 4 =
        (1 / 24 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
          (taylorCoeff p 3 + (3 / 4 : ℂ) * taylorCoeff p 1 * taylorCoeff p 2 *
              ((1 + 2 * lam : ℝ) : ℂ) +
            (1 / 8 : ℂ) * taylorCoeff p 1 ^ 3 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2) := by
  obtain ⟨hf_oz, hcoeff⟩ := lemma_L2_slice_of_mem_ozakiTypeB hg hg0 hF hx₀
  obtain ⟨_, _, hf_diff, _, hf'0, _, p, hp, heq⟩ :=
    isOzakiCloseToConvex_iff_exists_caratheodory.mp hf_oz
  obtain ⟨ha2, ha3, ha4⟩ := ozaki_caratheodory_coeffs hf_diff hf'0 hp heq
  exact ⟨p, hp, by rw [hcoeff hT (by decide), ha2], by rw [hcoeff hT (by decide), ha3],
    by rw [hcoeff hT (by decide), ha4]⟩

end ScalarProductLemmas

/-! ### Homogeneous radial Taylor condition and Lemma 2.5 -/

section HomogRadialTaylor

/-- The homogeneous radial Taylor condition `\eqref{cc1}` for $k \in \{1, 2, 3\}$: for each
$k \in \{1, 2, 3\}$, there exists a $k$-homogeneous scalar map $H : X \to \mathbb{C}$ such that
$\frac{1}{(k+1)!} D^{k+1} F(0)(x^{k+1}) = H(x) \cdot x$ for all $x \in X$. -/
def HasHomogRadialTaylor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → X) : Prop := ∀ k ∈ ({1, 2, 3} : Set ℕ), ∃ H : X → ℂ,
    (∀ (c : ℂ) (x : X), H (c • x) = c ^ k * H x) ∧
      ∀ x : X, (((k + 1).factorial : ℕ) : ℂ)⁻¹ • iteratedFDeriv ℂ (k + 1) F 0 (fun _ ↦ x) =
        H x • x

/-- Definitional characterization of `HasHomogRadialTaylor`. -/
@[simp, grind =]
theorem hasHomogRadialTaylor_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} :
    HasHomogRadialTaylor F ↔
      ∀ k ∈ ({1, 2, 3} : Set ℕ), ∃ H : X → ℂ, (∀ (c : ℂ) (x : X), H (c • x) = c ^ k * H x) ∧
          ∀ x : X, (((k + 1).factorial : ℕ) : ℂ)⁻¹ • iteratedFDeriv ℂ (k + 1) F 0 (fun _ ↦ x) =
            H x • x := Iff.rfl

private lemma differentiableOn_fderivInv_of_open {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {F : X → X} (hF : IsLocallyBiholomorphicOnBall F) :
    DifferentiableOn ℂ (fderivInv F) (Metric.ball (0 : X) 1) := by
  intro x₀ hx₀
  let A : X → (X →L[ℂ] X) := fderiv ℂ F; let B : X → (X →L[ℂ] X) := fderivInv F
  have hA_diff := differentiableOn_fderiv_of_open isOpen_ball hF.1
  have hA_at := (hA_diff.differentiableAt (isOpen_ball.mem_nhds hx₀)).hasFDerivAt
  have hB_pos : 0 < ‖B x₀‖ + 1 := by positivity
  have hB_bdd : ∀ᶠ y in 𝓝 x₀, y ∈ Metric.ball (0 : X) 1 ∧ ‖B y‖ ≤ 2 * ‖B x₀‖ := by
    have hA_sub : Tendsto (fun y : X ↦ ‖A y - A x₀‖) (𝓝 x₀) (𝓝 0) := by
      have h1 : Tendsto (fun y : X ↦ A y - A x₀) (𝓝 x₀) (𝓝 (A x₀ - A x₀)) :=
        hA_at.continuousAt.tendsto.sub tendsto_const_nhds
      simpa using h1.norm
    filter_upwards [isOpen_ball.mem_nhds hx₀,
      hA_sub.eventually (gt_mem_nhds (show (0 : ℝ) < (2 * (‖B x₀‖ + 1))⁻¹ by positivity))]
      with y hy hAy
    refine ⟨hy, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
    have hid : B y v = B x₀ v - B x₀ ((A y - A x₀) (B y v)) := by
      have h1 := congrArg (B x₀) (fderiv_apply_fderivInv hF hy v)
      dsimp only [A, B] at h1 ⊢
      rw [show fderiv ℂ F y (fderivInv F y v) =
          fderiv ℂ F x₀ (fderivInv F y v) + (fderiv ℂ F y - fderiv ℂ F x₀) (fderivInv F y v) by
          simp, map_add, fderivInv_apply_fderiv hF hx₀] at h1
      exact eq_sub_of_add_eq h1
    have hmul : ‖B x₀‖ * ‖A y - A x₀‖ ≤ 1 / 2 := by
      set b : ℝ := ‖B x₀‖
      have hb_pos : 0 < b + 1 := by positivity
      calc b * ‖A y - A x₀‖ ≤ (b + 1) * (2 * (b + 1))⁻¹ :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hAy.le (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) := by field_simp [hb_pos.ne']
    have hstep : ‖B y v‖ ≤ ‖B x₀‖ * ‖v‖ + ‖B x₀‖ * (‖A y - A x₀‖ * ‖B y v‖) := by
      calc ‖B y v‖ = ‖B x₀ v - B x₀ ((A y - A x₀) (B y v))‖ := congrArg norm hid
        _ ≤ ‖B x₀ v‖ + ‖B x₀ ((A y - A x₀) (B y v))‖ := norm_sub_le _ _
        _ ≤ ‖B x₀‖ * ‖v‖ + ‖B x₀‖ * (‖A y - A x₀‖ * ‖B y v‖) :=
          add_le_add ((B x₀).le_opNorm v) ((B x₀).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_left ((A y - A x₀).le_opNorm _) (norm_nonneg _)))
    nlinarith [norm_nonneg (B y v)]
  let L₀ : X →L[ℂ] (X →L[ℂ] X) :=
    { toFun := fun h ↦ -((B x₀).comp ((fderiv ℂ A x₀ h).comp (B x₀)))
      map_add' := fun _ _ ↦ by ext v; simp [map_add, add_comm]
      map_smul' := fun _ _ ↦ by ext v; simp [map_smul]
      cont := Continuous.neg ((ContinuousLinearMap.compL ℂ X X X (B x₀)).continuous.comp
        (((ContinuousLinearMap.compL ℂ X X X).flip (B x₀)).continuous.comp
          (fderiv ℂ A x₀).continuous)) }
  have hB_fderiv : HasFDerivAt B L₀ x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    set c' : ℝ := min (c / 2) 1; have hc' : 0 < c' := lt_min (half_pos hc) zero_lt_one
    set b : ℝ := ‖B x₀‖; set d : ℝ := ‖fderiv ℂ A x₀‖
    set M_B : ℝ := (b + 1) ^ 3 * (d + 1) + 1
    have hb0 : 0 ≤ b := norm_nonneg (B x₀); have hd0 : 0 ≤ d := norm_nonneg (fderiv ℂ A x₀)
    have hMB_pos : 0 < M_B := by positivity
    have hMB_ge1 : 1 ≤ M_B := by
      have hnonneg : (0 : ℝ) ≤ (b + 1) ^ 3 * (d + 1) := by positivity
      dsimp only [M_B]; linarith
    have hcM : 0 < c' / (2 * M_B) := by positivity
    have hcM_le1 : c' / (2 * M_B) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [min_le_right (c / 2) 1]
    let addx₀ : X → X := fun h ↦ x₀ + h
    have hadd0 : addx₀ 0 = x₀ := add_zero x₀
    have hadd_cont : ContinuousAt addx₀ 0 :=
      ((continuous_const (y := x₀)).add continuous_id).continuousAt
    have hA_at0 : ContinuousAt A (addx₀ 0) := hadd0.symm ▸ hA_at.continuousAt
    have hdiff_tend : Tendsto (fun h : X ↦ ‖A (x₀ + h) - A x₀‖) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : X ↦ A (addx₀ h) - A x₀) (𝓝 0) (𝓝 (A (addx₀ 0) - A x₀)) :=
        (hA_at0.comp hadd_cont).tendsto.sub tendsto_const_nhds
      simpa [addx₀] using h1.norm
    filter_upwards [hadd_cont.tendsto.eventually (hadd0.symm ▸ hB_bdd),
      Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hA_at) hcM,
      hdiff_tend.eventually (gt_mem_nhds hcM)] with h hh hrem hdiff
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hy_ball : x₀ + h ∈ Metric.ball (0 : X) 1 := by simpa [addx₀] using hh.1
    have hy_norm : ‖B (x₀ + h)‖ ≤ 2 * b := by simpa [addx₀, b] using hh.2
    have hB_diff_id : ∀ w : X, (B (x₀ + h) - B x₀) w =
        -B (x₀ + h) ((A (x₀ + h) - A x₀) (B x₀ w)) := fun w ↦ by
      have h1 := fderivInv_apply_fderiv hF hy_ball (B x₀ w)
      have hA_split : A (x₀ + h) (B x₀ w) = w + (A (x₀ + h) - A x₀) (B x₀ w) := by
        dsimp only [A, B]
        rw [sub_apply, fderiv_apply_fderivInv hF hx₀ w, add_sub_cancel]
      rw [hA_split, map_add] at h1
      dsimp only [B] at h1 ⊢
      rw [sub_apply]
      exact (congrArg (fun z ↦ fderivInv F (x₀ + h) w - z) h1.symm).trans (by abel)
    have hid_alg : (B (x₀ + h) - B x₀ - L₀ h) v =
        -B (x₀ + h) ((A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h) (B x₀ v)) -
          (B (x₀ + h) - B x₀) (fderiv ℂ A x₀ h (B x₀ v)) := by
      have h1 := hB_diff_id v
      have hA_sub_split : (A (x₀ + h) - A x₀) (B x₀ v) =
          (A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h) (B x₀ v) + fderiv ℂ A x₀ h (B x₀ v) := by
        simp [sub_apply]
      rw [hA_sub_split, map_add] at h1
      have hL₀ : L₀ h v = -B x₀ (fderiv ℂ A x₀ h (B x₀ v)) := rfl
      have hBsub : (B (x₀ + h) - B x₀) (fderiv ℂ A x₀ h (B x₀ v)) =
          B (x₀ + h) (fderiv ℂ A x₀ h (B x₀ v)) - B x₀ (fderiv ℂ A x₀ h (B x₀ v)) := rfl
      rw [sub_apply, hL₀, h1, hBsub]
      abel
    have hB_lip : ∀ w : X, ‖(B (x₀ + h) - B x₀) w‖ ≤
        2 * (b + 1) ^ 2 * ‖A (x₀ + h) - A x₀‖ * ‖w‖ := fun w ↦ by
      rw [hB_diff_id w, norm_neg]
      calc ‖B (x₀ + h) ((A (x₀ + h) - A x₀) (B x₀ w))‖ ≤
            ‖B (x₀ + h)‖ * (‖A (x₀ + h) - A x₀‖ * (‖B x₀‖ * ‖w‖)) :=
          ((B (x₀ + h)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (((A (x₀ + h) - A x₀).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((B x₀).le_opNorm w) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ (2 * (b + 1)) * (‖A (x₀ + h) - A x₀‖ * ((b + 1) * ‖w‖)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by change b ≤ b + 1; linarith) (norm_nonneg w))
            (norm_nonneg _)) (by positivity) (by positivity)
        _ = 2 * (b + 1) ^ 2 * ‖A (x₀ + h) - A x₀‖ * ‖w‖ := by ring
    have hsq_le_MB : (b + 1) ^ 2 ≤ M_B := by
      have h1 : (b + 1) ^ 2 ≤ (b + 1) ^ 3 := by nlinarith [sq_nonneg (b + 1)]
      have h2 : (b + 1) ^ 3 ≤ (b + 1) ^ 3 * (d + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      dsimp only [M_B]; linarith
    have hcube_le_MB : (b + 1) ^ 3 * (d + 1) ≤ M_B := by dsimp only [M_B]; linarith
    have hc'_le_c2 : c' ≤ c / 2 := min_le_left (c / 2) 1
    have h1 : ‖B (x₀ + h) ((A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h) (B x₀ v))‖ ≤
        (c / 2) * ‖h‖ * ‖v‖ := by
      have h1a : ‖B (x₀ + h) ((A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h) (B x₀ v))‖ ≤
          (2 * (b + 1)) * ((c' / (2 * M_B)) * ‖h‖ * ((b + 1) * ‖v‖)) :=
        ((B (x₀ + h)).le_opNorm _).trans (mul_le_mul (by linarith)
          (((A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h).le_opNorm _).trans (mul_le_mul hrem
            (((B x₀).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (by change b ≤ b + 1; linarith) (norm_nonneg v)))
            (norm_nonneg _) (by positivity)))
          (norm_nonneg _) (by positivity))
      have h1b : (2 * (b + 1)) * ((c' / (2 * M_B)) * ‖h‖ * ((b + 1) * ‖v‖)) =
          c' * ((b + 1) ^ 2 / M_B) * ‖h‖ * ‖v‖ := by field_simp [hMB_pos.ne']
      have h1c : c' * ((b + 1) ^ 2 / M_B) ≤ c / 2 := by
        have hdiv1 : (b + 1) ^ 2 / M_B ≤ 1 := (div_le_one hMB_pos).mpr hsq_le_MB
        calc c' * ((b + 1) ^ 2 / M_B) ≤ c' * 1 := mul_le_mul_of_nonneg_left hdiv1 hc'.le
          _ = c' := mul_one _
          _ ≤ c / 2 := hc'_le_c2
      calc ‖B (x₀ + h) ((A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h) (B x₀ v))‖
          ≤ c' * ((b + 1) ^ 2 / M_B) * ‖h‖ * ‖v‖ := h1b ▸ h1a
        _ ≤ (c / 2) * ‖h‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1c (norm_nonneg h)) (norm_nonneg v)
    have h2 : ‖(B (x₀ + h) - B x₀) (fderiv ℂ A x₀ h (B x₀ v))‖ ≤ (c / 2) * ‖h‖ * ‖v‖ := by
      have h2a : ‖(B (x₀ + h) - B x₀) (fderiv ℂ A x₀ h (B x₀ v))‖ ≤
          2 * (b + 1) ^ 2 * ‖A (x₀ + h) - A x₀‖ * ((d + 1) * ‖h‖ * ((b + 1) * ‖v‖)) :=
        (hB_lip _).trans (mul_le_mul_of_nonneg_left
          (((fderiv ℂ A x₀ h).le_opNorm _).trans (mul_le_mul
            (((fderiv ℂ A x₀).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right (by change d ≤ d + 1; linarith) (norm_nonneg h)))
            (((B x₀).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (by change b ≤ b + 1; linarith) (norm_nonneg v)))
            (norm_nonneg _) (by positivity))) (by positivity))
      have h2b : 2 * (b + 1) ^ 2 * ‖A (x₀ + h) - A x₀‖ * ((d + 1) * ‖h‖ * ((b + 1) * ‖v‖)) ≤
          2 * (b + 1) ^ 2 * (c' / (2 * M_B)) * ((d + 1) * ‖h‖ * ((b + 1) * ‖v‖)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff.le (by positivity))
          (by positivity)
      have h2c : 2 * (b + 1) ^ 2 * (c' / (2 * M_B)) * ((d + 1) * ‖h‖ * ((b + 1) * ‖v‖)) =
          c' * (((b + 1) ^ 3 * (d + 1)) / M_B) * ‖h‖ * ‖v‖ := by
        field_simp [hMB_pos.ne']
      have h2d : c' * (((b + 1) ^ 3 * (d + 1)) / M_B) ≤ c / 2 := by
        have hdiv1 : ((b + 1) ^ 3 * (d + 1)) / M_B ≤ 1 := (div_le_one hMB_pos).mpr hcube_le_MB
        calc c' * (((b + 1) ^ 3 * (d + 1)) / M_B) ≤ c' * 1 := mul_le_mul_of_nonneg_left hdiv1 hc'.le
          _ = c' := mul_one _
          _ ≤ c / 2 := hc'_le_c2
      calc ‖(B (x₀ + h) - B x₀) (fderiv ℂ A x₀ h (B x₀ v))‖
          ≤ c' * (((b + 1) ^ 3 * (d + 1)) / M_B) * ‖h‖ * ‖v‖ := h2c ▸ (h2a.trans h2b)
        _ ≤ (c / 2) * ‖h‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2d (norm_nonneg h)) (norm_nonneg v)
    rw [hid_alg]
    calc ‖-B (x₀ + h) ((A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h) (B x₀ v)) -
            (B (x₀ + h) - B x₀) (fderiv ℂ A x₀ h (B x₀ v))‖
        ≤ ‖-B (x₀ + h) ((A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h) (B x₀ v))‖ +
            ‖(B (x₀ + h) - B x₀) (fderiv ℂ A x₀ h (B x₀ v))‖ := norm_sub_le _ _
      _ = ‖B (x₀ + h) ((A (x₀ + h) - A x₀ - fderiv ℂ A x₀ h) (B x₀ v))‖ +
            ‖(B (x₀ + h) - B x₀) (fderiv ℂ A x₀ h (B x₀ v))‖ := by rw [norm_neg]
      _ ≤ (c / 2) * ‖h‖ * ‖v‖ + (c / 2) * ‖h‖ * ‖v‖ := add_le_add h1 h2
      _ = c * ‖h‖ * ‖v‖ := by ring
  exact hB_fderiv.differentiableAt.differentiableWithinAt

private lemma contDiffAt_deriv_of_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : ℂ → E} (hf : ContDiffAt ℂ (n + 1) f 0) : ContDiffAt ℂ n (deriv f) 0 := by
  have heq : deriv f = fun ξ ↦ fderiv ℂ f ξ 1 := by ext ξ; rw [fderiv_eq_smul_deriv, one_smul]
  rw [heq]; exact (hf.fderiv_right le_rfl).clm_apply contDiff_const.contDiffAt

private lemma iteratedDeriv_clm_apply_leibniz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) {A : ℂ → (E →L[ℂ] F)} {u : ℂ → E}
    (hA : ContDiffAt ℂ n A 0) (hu : ContDiffAt ℂ n u 0) :
    iteratedDeriv n (fun ξ : ℂ ↦ A ξ (u ξ)) 0 =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) • (iteratedDeriv i A 0) (iteratedDeriv (n - i) u 0) := by
  induction n generalizing A u with
  | zero => simp
  | succ n ih =>
    have hderiv_eq : deriv (fun ξ : ℂ ↦ A ξ (u ξ)) =ᶠ[𝓝 (0 : ℂ)]
        fun ξ : ℂ ↦ deriv A ξ (u ξ) + A ξ (deriv u ξ) := by
      filter_upwards [hA.eventually (by simp), hu.eventually (by simp)] with ξ hAξ huξ
      exact ((hAξ.differentiableAt (by simp)).hasDerivAt.clm_apply
        (huξ.differentiableAt (by simp)).hasDerivAt).deriv
    have hle_n : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (Nat.le_succ n)
    have hAn := hA.of_le hle_n
    have hun := hu.of_le hle_n
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq,
      iteratedDeriv_fun_add ((contDiffAt_deriv_of_succ hA).clm_apply hun)
        (hAn.clm_apply (contDiffAt_deriv_of_succ hu)),
      ih (contDiffAt_deriv_of_succ hA) hun, ih hAn (contDiffAt_deriv_of_succ hu)]
    simp only [← iteratedDeriv_succ']
    have hLHS :
        ∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℂ) • (iteratedDeriv i A 0) (iteratedDeriv (n + 1 - i) u 0) =
        (∑ i ∈ Finset.range n,
          (n.choose i : ℂ) • (iteratedDeriv (i + 1) A 0) (iteratedDeriv (n - i) u 0)) +
        (∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℂ) • (iteratedDeriv (i + 1) A 0) (iteratedDeriv (n - i) u 0)) +
        ((1 : ℕ) : ℂ) • (iteratedDeriv (n + 1) A 0) (iteratedDeriv 0 u 0) +
        ((1 : ℕ) : ℂ) • (iteratedDeriv 0 A 0) (iteratedDeriv (n + 1) u 0) := by
      rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
        Nat.choose_succ_succ, Nat.succ_sub_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    have hRHS1 :
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) • (iteratedDeriv (i + 1) A 0) (iteratedDeriv (n - i) u 0) =
        (∑ i ∈ Finset.range n,
          (n.choose i : ℂ) • (iteratedDeriv (i + 1) A 0) (iteratedDeriv (n - i) u 0)) +
        ((1 : ℕ) : ℂ) • (iteratedDeriv (n + 1) A 0) (iteratedDeriv 0 u 0) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.sub_self]
    have hRHS2 :
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) • (iteratedDeriv i A 0) (iteratedDeriv (n - i + 1) u 0) =
        (∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℂ) • (iteratedDeriv (i + 1) A 0) (iteratedDeriv (n - i) u 0)) +
        ((1 : ℕ) : ℂ) • (iteratedDeriv 0 A 0) (iteratedDeriv (n + 1) u 0) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hidx : n - (i + 1) + 1 = n - i := by omega
      rw [hidx]
    rw [hLHS, hRHS1, hRHS2]
    abel

private lemma iteratedDeriv_id_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) {g : ℂ → E} (hg : ContDiffAt ℂ (n + 1) g 0) :
    iteratedDeriv (n + 1) (fun ξ : ℂ ↦ ξ • g ξ) 0 =
      ((n + 1 : ℕ) : ℂ) • iteratedDeriv n g 0 := by
  let A : ℂ → (E →L[ℂ] E) := fun ξ ↦ ξ • ContinuousLinearMap.id ℂ E
  have hderivA : deriv A = fun _ ↦ ContinuousLinearMap.id ℂ E := funext fun ξ ↦ by
    simpa [A] using ((hasDerivAt_id ξ).smul_const (ContinuousLinearMap.id ℂ E)).deriv
  have hAc : ContDiffAt ℂ (n + 1) A 0 :=
    (contDiff_id.smul (contDiff_const (c := ContinuousLinearMap.id ℂ E))).contDiffAt
  have hderivA0 : iteratedDeriv 1 A 0 = ContinuousLinearMap.id ℂ E := by
    rw [iteratedDeriv_one]; exact congrFun hderivA 0
  rw [show (fun ξ : ℂ ↦ ξ • g ξ) = fun ξ : ℂ ↦ A ξ (g ξ) by ext ξ; simp [A],
    iteratedDeriv_clm_apply_leibniz (n + 1) hAc hg, Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, Nat.add_sub_cancel_right, hderivA0,
      ContinuousLinearMap.id_apply]
  · intro i _ hi1; rcases eq_or_ne i 0 with rfl | hi0
    · simp [A]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
      rw [show 2 + k = k + 1 + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ', hderivA,
        deriv_const']; simp
  · intro hnot; simp at hnot

private lemma iteratedDeriv_sq_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) {g : ℂ → E} (hg : ContDiffAt ℂ (n + 2) g 0) :
    iteratedDeriv (n + 2) (fun ξ : ℂ ↦ ξ ^ 2 • g ξ) 0 =
      ((n + 2 : ℕ) : ℂ) • (((n + 1 : ℕ) : ℂ) • iteratedDeriv n g 0) := by
  have hsq : (fun ξ : ℂ ↦ ξ ^ 2 • g ξ) = fun ξ : ℂ ↦ ξ • (ξ • g ξ) :=
    funext fun ξ ↦ by rw [sq, mul_smul]
  have hle_n1 : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) :=
    Nat.cast_le.mpr (Nat.le_succ _)
  rw [hsq]
  exact (iteratedDeriv_id_smul_zero (n + 1) (contDiff_id.contDiffAt.smul hg)).trans
    (by
      change ((n + 2 : ℕ) : ℂ) • iteratedDeriv (n + 1) (fun ξ : ℂ ↦ ξ • g ξ) 0 = _
      rw [iteratedDeriv_id_smul_zero n (hg.of_le hle_n1)])

/-- **Lemma 2.5**: Let $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$ on a
complex Banach space $X$ satisfy the homogeneous radial Taylor condition `\eqref{cc1}`
(`HasHomogRadialTaylor F`). Then for every unit vector $x_0 \in \partial\mathbb{B}$ and
supporting functional $T_{x_0} \in T(x_0)$, there exists $p \in \mathcal{P}$
(`Complex.IsNormalizedCaratheodory p`) such that the directional coefficients $A_2, A_3, A_4$ of
$F$ along $(T_{x_0}, x_0)$ are given by `\eqref{A234}`. -/
theorem lemma_L4_dirCoeff_of_homogRadialTaylor {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {lam : ℝ} {F : X → X}
    (hF : IsOzakiTypeB lam F) (hcc : HasHomogRadialTaylor F)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      dirCoeff F T_x₀ x₀ 2 =
        (1 / 4 : ℂ) * taylorCoeff p 1 * ((1 + 2 * lam : ℝ) : ℂ) ∧
      dirCoeff F T_x₀ x₀ 3 =
        (1 / 12 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
          (taylorCoeff p 2 + (1 / 2 : ℂ) * taylorCoeff p 1 ^ 2 * ((1 + 2 * lam : ℝ) : ℂ)) ∧
      dirCoeff F T_x₀ x₀ 4 =
        (1 / 24 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
          (taylorCoeff p 3 + (3 / 4 : ℂ) * taylorCoeff p 1 * taylorCoeff p 2 *
              ((1 + 2 * lam : ℝ) : ℂ) +
            (1 / 8 : ℂ) * taylorCoeff p 1 ^ 3 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2) := by
  obtain ⟨hlam1, hlam2, hF_norm, hF_loc, hF_re⟩ := hF
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀
  have hTx₀ : T_x₀ x₀ = 1 := by simp [hT.1, hx₀]
  have hslice_mem : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, ξ • x₀ ∈ Metric.ball (0 : X) 1 := fun ξ hξ ↦ by
    rw [mem_ball_zero_iff, norm_smul, hx₀, mul_one] at *; exact hξ
  let L : ℂ →L[ℂ] X := ContinuousLinearMap.toSpanSingleton ℂ x₀
  have hA_diff := differentiableOn_fderiv_of_open isOpen_ball hF_loc.1
  have hA_c : ∀ x ∈ Metric.ball (0 : X) 1, ∀ m : ℕ, ContDiffAt ℂ m (fderiv ℂ F) x :=
    fun x hx m ↦ contDiffAt_of_differentiableOn_open m isOpen_ball hA_diff hx
  let A₁ : ℂ → (X →L[ℂ] X) := fun ξ ↦ fderiv ℂ F (ξ • x₀)
  let u₁ : ℂ → X := fun ξ ↦ fderiv ℂ F (ξ • x₀) x₀
  let u₂ : ℂ → X := fun ξ ↦ iteratedFDeriv ℂ 2 F (ξ • x₀) ![x₀, x₀]
  let ψ : ℂ → X := fun ξ ↦ ozakiAuxMap F (ξ • x₀)
  have hA₁_c : ∀ m : ℕ, ContDiffAt ℂ m A₁ 0 := fun m ↦ by
    simpa [A₁, L, Function.comp_def] using
      (hA_c (L 0) (by simp [L]) m).comp 0 (L.contDiff.contDiffAt (x := 0))
  have hu₁_c : ∀ m : ℕ, ContDiffAt ℂ m u₁ 0 := fun m ↦ (hA₁_c m).clm_apply contDiff_const.contDiffAt
  have hu₂_c : ∀ m : ℕ, ContDiffAt ℂ m u₂ 0 := fun m ↦ by
    rw [show u₂ = fun ξ ↦ fderiv ℂ (fderiv ℂ F) (L ξ) x₀ x₀ by
      ext ξ; simp [u₂, L, iteratedFDeriv_two_apply]]
    exact (((hA_c (L 0) (by simp [L]) (m + 1)).fderiv_right (by norm_cast)).comp 0
      (L.contDiff.contDiffAt (x := 0)) |>.clm_apply contDiff_const.contDiffAt).clm_apply
      contDiff_const.contDiffAt
  have haux_diff : DifferentiableOn ℂ (ozakiAuxMap F) (Metric.ball (0 : X) 1) := fun y hy ↦ by
    have hD2_y : DifferentiableAt ℂ (fun z ↦ iteratedFDeriv ℂ 2 F z ![z, z]) y := by
      rw [show (fun z ↦ iteratedFDeriv ℂ 2 F z ![z, z]) =
          fun z ↦ fderiv ℂ (fderiv ℂ F) z z z by ext z; simp [iteratedFDeriv_two_apply]]
      have hDf2 : ContDiffAt ℂ 1 (fderiv ℂ (fderiv ℂ F)) y :=
        (hA_c y hy 2).fderiv_right (le_rfl : (1 + 1 : WithTop ℕ∞) ≤ 2)
      exact ((hDf2.differentiableAt one_ne_zero).clm_apply differentiableAt_id).clm_apply
        differentiableAt_id
    exact (((differentiableOn_fderivInv_of_open hF_loc).differentiableAt
      (isOpen_ball.mem_nhds hy)).clm_apply (hD2_y.add
      ((hA_diff.differentiableAt (isOpen_ball.mem_nhds hy)).clm_apply
        differentiableAt_id))).differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    haux_diff.comp (differentiable_id.smul_const x₀).differentiableOn hslice_mem
  have hψ_c : ∀ m : ℕ, ContDiffAt ℂ m ψ 0 := fun m ↦ by
    simpa [ψ, L, Function.comp_def] using
      (contDiffAt_of_differentiableOn_open m isOpen_ball haux_diff (by simp [L])).comp 0
        (L.contDiff.contDiffAt (x := 0))
  have hψ0 : ψ 0 = 0 := by
    have h0 : (![(0 : X), 0] : Fin 2 → X) = 0 := by ext i; fin_cases i <;> rfl
    simp [ψ, ozakiAuxMap_def, h0]
  have hev_ode : (fun ξ : ℂ ↦ A₁ ξ (ψ ξ)) =ᶠ[𝓝 (0 : ℂ)] fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ + ξ • u₁ ξ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ξ hξ
    dsimp only [A₁, ψ, ozakiAuxMap_def, u₂, u₁]
    rw [fderiv_apply_fderivInv hF_loc (hslice_mem ξ hξ),
      show (![ξ • x₀, ξ • x₀] : Fin 2 → X) = fun i ↦ ξ • (![x₀, x₀] : Fin 2 → X) i by
        ext i; fin_cases i <;> rfl,
      (iteratedFDeriv ℂ 2 F (ξ • x₀)).map_smul_univ, map_smul]; simp [sq, mul_smul]
  set A₂ : ℂ := dirCoeff F T_x₀ x₀ 2; set A₃ : ℂ := dirCoeff F T_x₀ x₀ 3
  set A₄ : ℂ := dirCoeff F T_x₀ x₀ 4
  have hhom : ∀ k ∈ ({1, 2, 3} : Set ℕ),
      iteratedFDeriv ℂ (k + 1) F 0 (fun _ : Fin (k + 1) ↦ x₀) =
        ((((k + 1).factorial : ℕ) : ℂ) * dirCoeff F T_x₀ x₀ (k + 1)) • x₀ := by
    intro k hk; obtain ⟨H, _, hHx⟩ := hcc k hk
    have hk_ne : k + 1 ≠ 1 := by rcases hk with rfl | rfl | rfl <;> decide
    have hfac : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hvec : iteratedFDeriv ℂ (k + 1) F 0 (fun _ : Fin (k + 1) ↦ x₀) =
        ((((k + 1).factorial : ℕ) : ℂ) * H x₀) • x₀ := by
      rw [mul_smul, ← hHx x₀, smul_inv_smul₀ hfac]
    rw [dirCoeff_of_ne_one _ _ _ hk_ne, hvec, map_smul, hTx₀, smul_eq_mul,
      mul_one, mul_div_cancel_left₀ _ hfac]
  have hd2_0 : iteratedFDeriv ℂ 2 F 0 (fun _ : Fin 2 ↦ x₀) = (2 * A₂) • x₀ := by
    simpa [A₂, Nat.factorial] using hhom 1 (by simp)
  have hd3_0 : iteratedFDeriv ℂ 3 F 0 (fun _ : Fin 3 ↦ x₀) = (6 * A₃) • x₀ := by
    simpa [A₃, Nat.factorial] using hhom 2 (by simp)
  have hd4_0 : iteratedFDeriv ℂ 4 F 0 (fun _ : Fin 4 ↦ x₀) = (24 * A₄) • x₀ := by
    simpa [A₄, Nat.factorial] using hhom 3 (by simp)
  have hu₁_eq : u₁ =ᶠ[𝓝 (0 : ℂ)] deriv (fun t : ℂ ↦ F (t • x₀)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ξ hξ
    rw [← iteratedDeriv_one, hF_loc.1.iteratedDeriv_smul_eq_iteratedFDeriv x₀
      (by simpa [hx₀] using hξ) 1, iteratedFDeriv_one_apply]
  have hu₁_deriv : ∀ j : ℕ,
      iteratedDeriv j u₁ 0 = iteratedFDeriv ℂ (j + 1) F 0 (fun _ : Fin (j + 1) ↦ x₀) := fun j ↦ by
    rw [hu₁_eq.iteratedDeriv_eq, ← iteratedDeriv_succ',
      hF_loc.1.iteratedDeriv_smul_eq_iteratedFDeriv x₀ (by simp) (j + 1), zero_smul]
  have hu₂_eq : u₂ =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 2 (fun t : ℂ ↦ F (t • x₀)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ξ hξ
    rw [hF_loc.1.iteratedDeriv_smul_eq_iteratedFDeriv x₀ (by simpa [hx₀] using hξ) 2]
    dsimp only [u₂]; congr 1; ext i; fin_cases i <;> rfl
  have hu₂_deriv : ∀ j : ℕ,
      iteratedDeriv j u₂ 0 = iteratedFDeriv ℂ (j + 2) F 0 (fun _ : Fin (j + 2) ↦ x₀) := fun j ↦ by
    rw [hu₂_eq.iteratedDeriv_eq, iteratedDeriv_comp_iteratedDeriv,
      hF_loc.1.iteratedDeriv_smul_eq_iteratedFDeriv x₀ (by simp) (j + 2), zero_smul]
  have hA₁_eval : ∀ j : ℕ, (iteratedDeriv j A₁ 0) x₀ = iteratedDeriv j u₁ 0 := by
    have hgen : ∀ (k : ℕ) (B : ℂ → (X →L[ℂ] X)), ContDiffAt ℂ k B 0 →
        (iteratedDeriv k B 0) x₀ = iteratedDeriv k (fun ξ ↦ B ξ x₀) 0 := by
      intro k; induction k with
      | zero => intro B _; simp
      | succ k ih =>
        intro B hB
        have hev : deriv (fun ξ ↦ B ξ x₀) =ᶠ[𝓝 (0 : ℂ)] fun ξ ↦ deriv B ξ x₀ := by
          filter_upwards [hB.eventually (by simp)] with ξ hBξ
          exact by
            simp [((hBξ.differentiableAt (by simp)).hasDerivAt.clm_apply
              (hasDerivAt_const ξ x₀)).deriv]
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hev.iteratedDeriv_eq,
          ih (deriv B) (contDiffAt_deriv_of_succ hB)]
    exact fun j ↦ hgen j A₁ (hA₁_c j)
  have hA₁_0 : ∀ y : X, A₁ 0 y = y := fun y ↦ by simp [A₁, hF_norm.2]
  have hu₁_0 : u₁ 0 = x₀ := by simp [u₁, hF_norm.2]
  have hu₁_1 : iteratedDeriv 1 u₁ 0 = (2 * A₂) • x₀ := (hu₁_deriv 1).trans hd2_0
  have hu₁_2 : iteratedDeriv 2 u₁ 0 = (6 * A₃) • x₀ := (hu₁_deriv 2).trans hd3_0
  have hu₁_3 : iteratedDeriv 3 u₁ 0 = (24 * A₄) • x₀ := (hu₁_deriv 3).trans hd4_0
  have hu₂_0 : u₂ 0 = (2 * A₂) • x₀ := by simpa using (hu₂_deriv 0).trans hd2_0
  have hu₂_1 : iteratedDeriv 1 u₂ 0 = (6 * A₃) • x₀ := (hu₂_deriv 1).trans hd3_0
  have hu₂_2 : iteratedDeriv 2 u₂ 0 = (24 * A₄) • x₀ := (hu₂_deriv 2).trans hd4_0
  have hrhs_deriv : ∀ k : ℕ, iteratedDeriv (k + 2) (fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ + ξ • u₁ ξ) 0 =
        ((k + 2 : ℕ) : ℂ) • (((k + 1 : ℕ) : ℂ) • iteratedDeriv k u₂ 0) +
          ((k + 2 : ℕ) : ℂ) • iteratedDeriv (k + 1) u₁ 0 := fun k ↦ by
    have hadd : (fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ + ξ • u₁ ξ) =
        (fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ) + (fun ξ : ℂ ↦ ξ • u₁ ξ) := rfl
    rw [hadd, iteratedDeriv_add (f := fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ) (g := fun ξ : ℂ ↦ ξ • u₁ ξ)
        (contDiff_id.pow 2 |>.contDiffAt.smul (hu₂_c (k + 2)))
        (contDiff_id.contDiffAt.smul (hu₁_c (k + 2))),
      iteratedDeriv_sq_smul_zero k (hu₂_c (k + 2)),
      iteratedDeriv_id_smul_zero (k + 1) (hu₁_c (k + 2))]
  have hsub_solve : ∀ {u : X} {α β : ℂ}, u + α • x₀ = β • x₀ → u = (β - α) • x₀ :=
    fun h ↦ by rw [sub_smul, ← h]; module
  have hψ_1 : iteratedDeriv 1 ψ 0 = x₀ := by
    have heq1 := hev_ode.iteratedDeriv_eq 1
    rw [iteratedDeriv_clm_apply_leibniz 1 (hA₁_c 1) (hψ_c 1)] at heq1
    have hrhs1 : iteratedDeriv 1 (fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ + ξ • u₁ ξ) 0 = x₀ := by
      have hadd : (fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ + ξ • u₁ ξ) =
          (fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ) + (fun ξ : ℂ ↦ ξ • u₁ ξ) := rfl
      rw [hadd, iteratedDeriv_add (f := fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ) (g := fun ξ : ℂ ↦ ξ • u₁ ξ)
          (contDiff_id.pow 2 |>.contDiffAt.smul (hu₂_c 1))
          (contDiff_id.contDiffAt.smul (hu₁_c 1)),
        show iteratedDeriv 1 (fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ) 0 = 0 by
          rw [show (fun ξ : ℂ ↦ ξ ^ 2 • u₂ ξ) = fun ξ ↦ ξ • (ξ • u₂ ξ) by ext ξ; rw [sq, mul_smul],
            iteratedDeriv_id_smul_zero 0 (g := fun ξ : ℂ ↦ ξ • u₂ ξ)
              (contDiff_id.contDiffAt.smul (hu₂_c 1))]; simp,
        zero_add, iteratedDeriv_id_smul_zero 0 (hu₁_c 1)]; simp [hu₁_0]
    rw [hrhs1] at heq1
    simpa [Finset.sum_range_succ, hψ0, hA₁_0] using heq1
  have hderivA₁_0 : deriv A₁ 0 x₀ = (2 * A₂) • x₀ := by
    rw [← iteratedDeriv_one, hA₁_eval 1, hu₁_1]
  have hψ_2 : iteratedDeriv 2 ψ 0 = (4 * A₂) • x₀ := by
    suffices heq2' : iteratedDeriv 2 ψ 0 + (4 * A₂) • x₀ = (8 * A₂) • x₀ by
      simpa [show (8 * A₂ - 4 * A₂ : ℂ) = 4 * A₂ by ring] using hsub_solve heq2'
    have heq2 := hev_ode.iteratedDeriv_eq 2
    rw [iteratedDeriv_clm_apply_leibniz 2 (hA₁_c 2) (hψ_c 2), hrhs_deriv 0] at heq2
    simp [Finset.sum_range_succ, hψ0, hA₁_0, hψ_1, -iteratedDeriv_one, hA₁_eval 1, hu₁_1,
      hu₂_0, smul_smul, ← add_smul] at heq2
    exact (congrArg (fun z ↦ iteratedDeriv 2 ψ 0 + z) (by congr 1; ring)).trans
      (heq2.trans (by congr 1; ring))
  have hψ_3 : iteratedDeriv 3 ψ 0 = (36 * A₃ - 24 * A₂ ^ 2) • x₀ := by
    suffices heq3' : iteratedDeriv 3 ψ 0 + (24 * A₂ ^ 2) • x₀ = (36 * A₃) • x₀ from
      hsub_solve heq3'
    have heq3 := hev_ode.iteratedDeriv_eq 3
    rw [iteratedDeriv_clm_apply_leibniz 3 (hA₁_c 3) (hψ_c 3), hrhs_deriv 1] at heq3
    simp [Finset.sum_range_succ, hψ0, hA₁_0, hψ_1, hψ_2, map_smul, hderivA₁_0, hA₁_eval 2,
      hu₁_2, hu₂_1, smul_smul] at heq3
    exact (congrArg (fun z ↦ iteratedDeriv 3 ψ 0 + z) (by congr 1; ring)).trans
      (heq3.trans (by congr 1; ring))
  have hψ_4 : iteratedDeriv 4 ψ 0 = (288 * A₄ - 432 * A₂ * A₃ + 192 * A₂ ^ 3) • x₀ := by
    suffices heq4' : iteratedDeriv 4 ψ 0 + (432 * A₂ * A₃ - 192 * A₂ ^ 3 + 96 * A₄) • x₀ =
        (384 * A₄) • x₀ by
      simpa [show (384 * A₄ - (432 * A₂ * A₃ - 192 * A₂ ^ 3 + 96 * A₄) : ℂ) =
          288 * A₄ - 432 * A₂ * A₃ + 192 * A₂ ^ 3 by ring] using
        hsub_solve heq4'
    have heq4 := hev_ode.iteratedDeriv_eq 4
    rw [iteratedDeriv_clm_apply_leibniz 4 (hA₁_c 4) (hψ_c 4), hrhs_deriv 2] at heq4
    have hch : (Nat.choose 4 2 : ℂ) = 6 := by simp [Nat.choose]
    simp [Finset.sum_range_succ, hψ0, hA₁_0, hψ_1, hψ_2, hψ_3, map_smul, hderivA₁_0, hA₁_eval 2,
      hA₁_eval 3, hu₁_2, hu₁_3, hu₂_2, smul_smul, hch, add_assoc] at heq4
    exact (congrArg (fun z ↦ iteratedDeriv 4 ψ 0 + z)
      (by rw [← add_smul, ← add_smul]; congr 1; ring)).trans
      (heq4.trans (by rw [← add_smul]; congr 1; ring))
  let h : ℂ → ℂ := fun ξ ↦ T_x₀ (ψ ξ); let φ : ℂ → ℂ := dslope h 0
  have hh0 : h 0 = 0 := by simp [h, hψ0]
  have hh_iter := iteratedDeriv_clm_comp T_x₀ hψ_diff
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
      (T_x₀.differentiable.comp_differentiableOn hψ_diff)
  have hφ0 : φ 0 = 1 := by
    simp [φ, dslope_same, show deriv h 0 = 1 by rw [← iteratedDeriv_one, hh_iter 1, hψ_1, hTx₀]]
  have hφ_re : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, 1 / 2 - lam ≤ (φ ξ).re := fun ξ hξ ↦ by
    by_cases hξ0 : ξ = 0
    · subst hξ0; rw [hφ0, one_re]; linarith
    · have hξx_ne : ξ • x₀ ≠ 0 := smul_ne_zero hξ0 hx₀_ne
      have hre := hF_re (ξ • x₀) (hslice_mem ξ hξ) hξx_ne _
        (scaleSupportFunctional_mem hξ0 hT)
      have hnorm_ne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ0)
      rwa [show φ ξ = (scaleSupportFunctional ξ T_x₀) (ψ ξ) / (‖ξ • x₀‖ : ℂ) by
        change dslope h 0 ξ = (((‖ξ‖ : ℂ) / ξ) • T_x₀) (ψ ξ) / (‖ξ • x₀‖ : ℂ)
        rw [dslope_of_ne _ hξ0, slope_def_field, sub_zero, hh0, sub_zero,
          smul_apply, smul_eq_mul, norm_smul, hx₀, mul_one]
        dsimp [h]; field_simp [hξ0, hnorm_ne]]
  set c : ℂ := ((1 / 2 + lam : ℝ) : ℂ); have hc_pos : (0 : ℝ) < 1 / 2 + lam := by linarith
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let p : ℂ → ℂ := fun ξ ↦ (φ ξ - ((1 / 2 - lam : ℝ) : ℂ)) / c
  have hφ_c : ∀ m : ℕ, ContDiffAt ℂ m φ 0 := fun m ↦
    ((hφ_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
  have hφ_coeff : ∀ k : ℕ, 1 ≤ k → taylorCoeff φ k = c * taylorCoeff p k := fun k hk ↦ by
    rw [taylorCoeff_def, taylorCoeff_def, show φ = c • p + fun _ ↦ ((1 / 2 - lam : ℝ) : ℂ) by
        ext ξ; simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hc_ne]
        ring,
      iteratedDeriv_add (f := c • p) (g := fun _ ↦ ((1 / 2 - lam : ℝ) : ℂ))
        (contDiff_const.contDiffAt.smul (((hφ_c k).sub contDiff_const.contDiffAt).div_const _))
        contDiff_const.contDiffAt,
      iteratedDeriv_const_smul_field, iteratedDeriv_const]
    simp [smul_eq_mul, Nat.one_le_iff_ne_zero.mp hk, mul_div_assoc]
  have hφ_ψ : ∀ k : ℕ,
      taylorCoeff φ (k + 1) = T_x₀ (iteratedDeriv (k + 2) ψ 0) / (((k + 2).factorial : ℕ) : ℂ) :=
    fun k ↦ by
      have hid_φ : iteratedDeriv (k + 2) (fun ξ : ℂ ↦ ξ * φ ξ) 0 =
          ((k + 2 : ℕ) : ℂ) * iteratedDeriv (k + 1) φ 0 := by
        convert iteratedDeriv_id_smul_zero (k + 1) (hφ_c (k + 2)) using 2
      rw [taylorCoeff_def, ← hh_iter (k + 2), show (fun ξ ↦ T_x₀ (ψ ξ)) = h from rfl,
        show h = fun ξ : ℂ ↦ ξ * φ ξ by
          ext ξ; simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hh0 ξ).symm,
        hid_φ, Nat.factorial_succ (k + 1), Nat.cast_mul,
        mul_div_mul_left (iteratedDeriv (k + 1) φ 0) ((k + 1).factorial : ℂ)
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1)))]
  have hc_eq : c = ((1 + 2 * lam : ℝ) : ℂ) / 2 := by dsimp [c]; push_cast; ring
  have hc1 := hφ_coeff 1 le_rfl; rw [hφ_ψ 0, hψ_2, map_smul, hTx₀, smul_eq_mul, mul_one,
    show (((2 : ℕ).factorial : ℕ) : ℂ) = 2 by simp [Nat.factorial]] at hc1
  have hc2 := hφ_coeff 2 (by decide); rw [hφ_ψ 1, hψ_3, map_smul, hTx₀, smul_eq_mul, mul_one,
    show (((3 : ℕ).factorial : ℕ) : ℂ) = 6 by simp [Nat.factorial]] at hc2
  have hc3 := hφ_coeff 3 (by decide); rw [hφ_ψ 2, hψ_4, map_smul, hTx₀, smul_eq_mul, mul_one,
    show (((4 : ℕ).factorial : ℕ) : ℂ) = 24 by simp [Nat.factorial]] at hc3
  have hA2_c : A₂ = (1 / 2 : ℂ) * c * taylorCoeff p 1 := by linear_combination (1 / 2 : ℂ) * hc1
  have hA3_c : A₃ = (1 / 6 : ℂ) * c * (taylorCoeff p 2 + c * taylorCoeff p 1 ^ 2) := by
    linear_combination (1 / 6 : ℂ) * hc2 +
      (2 / 3 : ℂ) * (A₂ + (1 / 2 : ℂ) * c * taylorCoeff p 1) * hA2_c
  have hA4_c : A₄ = (1 / 12 : ℂ) * c * (taylorCoeff p 3 +
      (3 / 2 : ℂ) * c * taylorCoeff p 1 * taylorCoeff p 2 +
      (1 / 2 : ℂ) * c ^ 2 * taylorCoeff p 1 ^ 3) := by
    have h23 : A₂ * A₃ = (1 / 12 : ℂ) * c ^ 2 * taylorCoeff p 1 *
        (taylorCoeff p 2 + c * taylorCoeff p 1 ^ 2) := by rw [hA2_c, hA3_c]; ring
    have h23_cube : A₂ ^ 3 = (1 / 8 : ℂ) * c ^ 3 * taylorCoeff p 1 ^ 3 := by rw [hA2_c]; ring
    linear_combination (1 / 12 : ℂ) * hc3 + (3 / 2 : ℂ) * h23 - (2 / 3 : ℂ) * h23_cube
  refine ⟨p, isNormalizedCaratheodory_shift hlam1 hφ_diff hφ0 hφ_re, ?_, ?_, ?_⟩
  · rw [hA2_c, hc_eq]; ring
  · rw [hA3_c, hc_eq]; ring
  · rw [hA4_c, hc_eq]; ring

end HomogRadialTaylor

end Papers.arxiv_2607_12511
