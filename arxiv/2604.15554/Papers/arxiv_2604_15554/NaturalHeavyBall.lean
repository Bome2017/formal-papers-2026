module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Nouy, Agustín Somacal, "Natural
   gradient descent with momentum", arXiv:2604.15554 (v1), https://arxiv.org/abs/2604.15554.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2604_15554.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Natural Heavy-Ball Momentum Methods and Curvature Error Estimates

Classical Heavy-Ball ODE/discretization identities, projected functional Heavy-Ball dynamics,
Natural Heavy-Ball (NHB), Quasi-Natural Heavy-Ball (QNHB), and Natural Heavy-Ball with Functional
Difference (NHB-FD) for `arXiv:2604.15554v1` (Sections 4.1–4.2, Section 5.1 least-squares note,
and Appendices A–B), proved under standard Lean axioms.

## Main declarations

- **Classical & projected Heavy-Ball**: `heavyBall_coupled_iff_secondOrder`,
  `heavyBall_secondOrder_iff_coupled`, `heavyBall_discrete_momentum_eq`,
  `heavyBall_discrete_param_eq`, `heavyBall_discrete_eq_heavyBallStep`,
  `starProjection_functional_momentum_eq`, `starProjection_eq_iff_innerVec_eq`,
  `starProjection_manifold_momentum_eq`.
- **NHB**: `nhbNormalRHS`, `nhbMomentum`, `nhbParamStep`, `nhbFuncStep`,
  `gram_mulVec_nhbMomentum`, `tangentCombine_nhbMomentum_eq`,
  `tangentCombine_eq_of_gram_mulVec_eq_nhbNormalRHS`,
  `nhbMomentum_eq_covariancePseudoInverse_nhbNormalRHS`, `norm_nhbMomentum_le_of_normalEq`,
  `norm_nhbMomentum_eq_iff_of_normalEq`, `nhb_step_from_nhbMomentum`,
  `nhbFuncStep_eq_apply_nhbParamStep`, `nhb_leastSquares_iff`, `nhb_leastSquares_minNorm`.
- **QNHB**: `qnhbMomentum`, `qnhbParamStep`, `qnhbFuncStep`, `qnhb_step_from_qnhbMomentum`,
  `qnhbFuncStep_eq_apply_qnhbParamStep`, `norm_tangentCombine_qnhbMomentum_sub_nhbMomentum`,
  `tangentCombine_qnhb_sub_nhb_inner_eq_starProjection`, `qnhb_approx_le_of_step_small`,
  `qnhb_approx_isLittleO`, `qnhb_eq_nhb_of_affine`.
- **NHB-FD & curved witness**: `nhbFdVec`, `nhbFdMomentum`, `nhbFdParamStep`, `nhbFdFuncStep`,
  `gram_mulVec_nhbFdMomentum`, `tangentCombine_nhbFdMomentum_eq`, `nhbFd_step_from_nhbFdMomentum`,
  `nhbFdFuncStep_eq_apply_nhbFdParamStep`, `tangentCombine_nhbFdMomentum_sub_nhbMomentum`,
  `nhbFd_approx_le_of_step_small`, `nhbFd_approx_isLittleO`, `nhbFd_eq_nhb_of_affine`,
  `curved_parabola_nhb_witness`.

## Source correspondence & errata

`main.tex` (`arXiv:2604.15554v1`): `\label{sec:classical-momentum}`, `\label{sec:nhb-fd}`.
Source discrepancies: none in this module.
-/

public section

namespace Papers.arxiv_2604_15554

open Filter Matrix Metric Optimization Set Submodule
open scoped InnerProductSpace Topology

/-! ### Classical Heavy-Ball ODE and Two-Step Discretization -/

section ClassicalHeavyBall

/-- Equivalence between the coupled first-order Heavy-Ball system and the second-order ODE. -/
theorem heavyBall_coupled_iff_secondOrder {d : ℕ} {V : Type*} (L : V → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → V) (b : ℝ → ℝ) (θ p : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hθp : ∀ᶠ s in 𝓝 t, HasDerivAt θ (p s) s) (hp : DifferentiableAt ℝ p t) :
    (HasDerivAt θ (p t) t ∧ HasDerivAt p (-b t • p t - paramGrad L D (θ t)) t) ↔
      deriv (deriv θ) t + b t • deriv θ t = -paramGrad L D (θ t) := by
  have hθt : HasDerivAt θ (p t) t := hθp.self_of_nhds
  have heq : deriv θ =ᶠ[𝓝 t] p := hθp.mono fun s hs ↦ hs.deriv
  rw [hθt.deriv, heq.deriv_eq]
  refine ⟨fun ⟨_, hpt⟩ ↦ by rw [hpt.deriv]; simp only [neg_smul]; abel, fun hsec ↦ ⟨hθt, ?_⟩⟩
  have hpt : deriv p t = -b t • p t - paramGrad L D (θ t) := by
    rw [← add_sub_cancel_right (deriv p t) (b t • p t), hsec]; simp only [neg_smul]; abel
  exact hpt ▸ hp.hasDerivAt

/-- Direct second-order Heavy-Ball ODE characterization in terms of `deriv θ`. -/
theorem heavyBall_secondOrder_iff_coupled {d : ℕ} {V : Type*} (L : V → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → V) (b : ℝ → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hθ : DifferentiableAt ℝ θ t) (hθ2 : DifferentiableAt ℝ (deriv θ) t) :
    deriv (deriv θ) t + b t • deriv θ t = -paramGrad L D (θ t) ↔
      HasDerivAt θ (deriv θ t) t ∧
        HasDerivAt (deriv θ) (-b t • deriv θ t - paramGrad L D (θ t)) t := by
  refine ⟨fun hsec ↦ ⟨hθ.hasDerivAt, ?_⟩, fun ⟨_, h2⟩ ↦ by rw [h2.deriv, neg_smul]; abel⟩
  have hd : deriv (deriv θ) t = -b t • deriv θ t - paramGrad L D (θ t) := by
    rw [← add_sub_cancel_right (deriv (deriv θ) t) (b t • deriv θ t), hsec, neg_smul]; abel
  exact hd ▸ hθ2.hasDerivAt

/-- Momentum-form discrete Heavy-Ball update identity for `βk = 1 - hk * bk` and `αk = hk ^ 2`. -/
theorem heavyBall_discrete_momentum_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {hk bk αk βk : ℝ} (hβk : βk = 1 - hk * bk) (hαk : αk = hk ^ 2) (θk pkm g : E) :
    θk + hk • ((1 - bk * hk) • pkm - hk • g) = θk + (hk * βk) • pkm - αk • g := by
  rw [smul_sub, smul_smul, smul_smul, show hk * (1 - bk * hk) = hk * βk by rw [hβk]; ring,
    show hk * hk = αk by rw [hαk]; ring, add_sub_assoc]

/-- Two-step parameter-form discrete Heavy-Ball identity when `pkm = hkm⁻¹ • (θk - θkm)`. -/
theorem heavyBall_discrete_param_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {hk hkm bk αk βk : ℝ} (hβk : βk = 1 - hk * bk) (hαk : αk = hk ^ 2)
    {θk θkm pkm : E} (hpkm : pkm = hkm⁻¹ • (θk - θkm)) (g : E) :
    θk + hk • ((1 - bk * hk) • pkm - hk • g) =
      θk + (βk * (hk / hkm)) • (θk - θkm) - αk • g := by
  rw [heavyBall_discrete_momentum_eq hβk hαk, hpkm, smul_smul,
    show (hk * βk) * hkm⁻¹ = βk * (hk / hkm) by rw [div_eq_mul_inv]; ring]

/-- For `hk = hkm ≠ 0`, the Heavy-Ball update matches `(heavyBallStep (paramGrad L D) ...).1`. -/
theorem heavyBall_discrete_eq_heavyBallStep {d : ℕ} {V : Type*} (L : V → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → V) {hk hkm αk βk : ℝ} (hhk : hk = hkm) (hhkm : hkm ≠ 0)
    (θk θkm : EuclideanSpace ℝ (Fin d)) :
    θk + (βk * (hk / hkm)) • (θk - θkm) - αk • paramGrad L D θk =
      (Optimization.heavyBallStep (paramGrad L D) αk βk (θk, θkm)).1 := by
  rw [hhk, div_self hhkm, mul_one, Optimization.heavyBallStep_fst]; abel

end ClassicalHeavyBall

/-! ### Continuous Projected Functional Heavy-Ball System -/

section FunctionalHeavyBall

variable {d : ℕ} {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

local notation "Param" => EuclideanSpace ℝ (Fin d)

private lemma tangentSpace_eq_tangentSpan (D : Param → X) (θ : Param) :
    tangentSpace D θ = tangentSpan (tangentGen D θ) := by rw [tangentSpace_def, tangentSpan_def]

private lemma starProjection_tangentSpan_norm_le (ψ : Fin d → X) (w : X) :
    ‖(tangentSpan ψ).starProjection w‖ ≤ ‖w‖ := by
  have h1 := Submodule.starProjection_norm_le (K := tangentSpan ψ)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right h1 (norm_nonneg w)).trans_eq (one_mul ‖w‖))

/-- Orthogonal projection of `dP_dt = -b • P - g + N` onto `tangentSpan ψ` eliminates `N`. -/
theorem starProjection_functional_momentum_eq (ψ : Fin d → X) {b : ℝ} {P g N dP_dt : X}
    (hP : P ∈ tangentSpan ψ) (hg : g ∈ tangentSpan ψ)
    (hN : ∀ w ∈ tangentSpan ψ, ⟪N, w⟫_ℝ = 0) (hdP : dP_dt = -b • P - g + N) :
    (tangentSpan ψ).starProjection dP_dt = -b • P - g := by
  have hmem : -b • P - g ∈ tangentSpan ψ :=
    (tangentSpan ψ).sub_mem ((tangentSpan ψ).smul_mem (-b) hP) hg
  have hN_proj : (tangentSpan ψ).starProjection N = 0 :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (tangentSpan ψ).zero_mem
      fun w hw ↦ by rw [sub_zero]; exact hN w hw
  rw [hdP, map_add, Submodule.starProjection_eq_self_iff.mpr hmem, hN_proj, add_zero]

/-- Equivalence between projected functional Heavy-Ball dynamics and the Galerkin inner-product
equation on `tangentSpan ψ`. -/
theorem starProjection_eq_iff_innerVec_eq (ψ : Fin d → X) {b : ℝ} {P g dP_dt : X}
    (hP : P ∈ tangentSpan ψ) (hg : g ∈ tangentSpan ψ) :
    (tangentSpan ψ).starProjection dP_dt = -b • P - g ↔
      innerVec ψ dP_dt = -innerVec ψ (b • P + g) := by
  set u : X := -b • P - g
  have hu : u ∈ tangentSpan ψ := (tangentSpan ψ).sub_mem ((tangentSpan ψ).smul_mem (-b) hP) hg
  have hinner_u : innerVec ψ u = -innerVec ψ (b • P + g) := by
    ext i; rw [show u = -(b • P + g) by simp [u]; abel, Pi.neg_apply, innerVec_apply,
      innerVec_apply, inner_neg_right]
  rw [← hinner_u]
  refine ⟨fun hproj ↦ ?_, fun hvec ↦ ?_⟩
  · ext i
    have hψi : ψ i ∈ tangentSpan ψ := by
      rw [tangentSpan_def]; exact Submodule.subset_span (Set.mem_range_self i)
    have horth := Submodule.starProjection_inner_eq_zero dP_dt (ψ i) hψi
    rw [hproj, inner_sub_left, sub_eq_zero] at horth
    rw [innerVec_apply, innerVec_apply, real_inner_comm, horth, real_inner_comm]
  · have hcomb := congrArg (fun v ↦ tangentCombine ψ
      (WithLp.toLp 2 ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ v))) hvec
    rwa [tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection,
      tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection,
      Submodule.starProjection_eq_self_iff.mpr hu] at hcomb

/-- Projected continuous Heavy-Ball momentum along `θ t` with `manifoldGrad L D ψW (θ t)`. -/
theorem starProjection_manifold_momentum_eq (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (θ : ℝ → Param) (b : ℝ → ℝ) (P N dP_dt : ℝ → X) (t : ℝ)
    (hP : P t ∈ tangentSpan (tangentGen D (θ t)))
    (hN : ∀ w ∈ tangentSpan (tangentGen D (θ t)), ⟪N t, w⟫_ℝ = 0)
    (hdP : dP_dt t = -b t • P t - manifoldGrad L D ψW (θ t) + N t) :
    (tangentSpan (tangentGen D (θ t))).starProjection (dP_dt t) =
      -b t • P t - manifoldGrad L D ψW (θ t) ∧
      innerVec (tangentGen D (θ t)) (dP_dt t) =
        -innerVec (tangentGen D (θ t)) (b t • P t + manifoldGrad L D ψW (θ t)) := by
  have hg : manifoldGrad L D ψW (θ t) ∈ tangentSpan (tangentGen D (θ t)) := by
    rw [← tangentSpace_eq_tangentSpan]; exact manifoldGrad_mem_tangentSpace L D ψW (θ t)
  have hproj := starProjection_functional_momentum_eq (tangentGen D (θ t)) hP hg hN hdP
  exact ⟨hproj, (starProjection_eq_iff_innerVec_eq (tangentGen D (θ t)) hP hg).mp hproj⟩

/-! ### Natural Heavy-Ball (NHB) -/

private lemma dotProduct_covariancePseudoInverse_mulVec_eq_zero {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (ψ : Fin d → Y) {c : Param}
    (hc : tangentCombine ψ c = 0) (v : Fin d → ℝ) :
    c.ofLp ⬝ᵥ ((Matrix.gram ℝ ψ).covariancePseudoInverse *ᵥ v) = 0 := by
  set G := Matrix.gram ℝ ψ
  have hpen : G.covariancePseudoInverse =
      (G.covariancePseudoInverse * G.covariancePseudoInverse) * G := by
    rw [Matrix.mul_assoc, ← (Matrix.commute_covariancePseudoInverse G).eq, ← Matrix.mul_assoc,
      Matrix.covariancePseudoInverse_mul_self_mul]
  have hGdag_c : G.covariancePseudoInverse *ᵥ c.ofLp = 0 := by
    conv_lhs => rw [hpen]
    rw [← mulVec_mulVec, (gram_mulVec_eq_zero_iff ψ c).mpr hc, mulVec_zero]
  rw [dotProduct_mulVec, ← mulVec_transpose,
    (Matrix.posSemidef_covariancePseudoInverse G).isHermitian.isSymm.eq, hGdag_c, zero_dotProduct]

private lemma manifoldGrad_eq_tangentCombine (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (θ : Param) : manifoldGrad L D ψW θ =
      tangentCombine (tangentGen D θ) (natGradDir ψW (paramGrad L D θ)) := by
  rw [manifoldGrad_def, tangentCombine_def]

private lemma tangentRetraction_step_eq_apply (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (s αk : ℝ) (θk m : Param) (M : X) (hM : tangentCombine (tangentGen D θk) m = M)
    (hm : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 → c.ofLp ⬝ᵥ m.ofLp = 0)
    (hker : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψW c = 0) :
    tangentRetraction D θk (s • M - αk • manifoldGrad L D ψW θk) =
      D (θk + s • m - αk • natGradDir ψW (paramGrad L D θk)) := by
  set δ : Param := s • m - αk • natGradDir ψW (paramGrad L D θk)
  have hcomb : tangentCombine (tangentGen D θk) δ = s • M - αk • manifoldGrad L D ψW θk := by
    dsimp only [δ]; rw [tangentCombine_sub, tangentCombine_smul, tangentCombine_smul, hM,
      manifoldGrad_eq_tangentCombine]
  have hδ : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 → c.ofLp ⬝ᵥ δ.ofLp = 0 :=
    fun c hc ↦ by
      have h2 := dotProduct_covariancePseudoInverse_mulVec_eq_zero ψW ((hker c).mp hc)
        (paramGrad L D θk).ofLp
      change c.ofLp ⬝ᵥ (s • m.ofLp - αk • (natGradDir ψW (paramGrad L D θk)).ofLp) = 0
      rw [natGradDir_ofLp, dotProduct_sub, dotProduct_smul, dotProduct_smul, hm c hc, h2,
        smul_zero, smul_zero, sub_self]
  rw [← hcomb, tangentRetraction_tangentCombine_eq_of_ortho_ker D θk δ hδ, ← add_sub_assoc]

/-- Right-hand side vector of the Natural Heavy-Ball normal equation in parameter coordinates. -/
noncomputable def nhbNormalRHS (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk : ℝ)
    (θk θkm pkm : Param) : Fin d → ℝ :=
  βk • (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp) -
    hk • (Matrix.gram ℝ (tangentGen D θk) *ᵥ (natGradDir ψW (paramGrad L D θk)).ofLp)
/-- Unapplied definitional unfolding of `nhbNormalRHS`. -/
theorem nhbNormalRHS_def (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk : ℝ)
    (θk θkm pkm : Param) : nhbNormalRHS L D ψW βk hk θk θkm pkm =
      βk • (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp) -
        hk • (Matrix.gram ℝ (tangentGen D θk) *ᵥ (natGradDir ψW (paramGrad L D θk)).ofLp) := by
  rfl
/-- Coordinatewise evaluation of `nhbNormalRHS`. -/
@[simp, grind =] theorem nhbNormalRHS_apply (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (βk hk : ℝ) (θk θkm pkm : Param) (i : Fin d) : nhbNormalRHS L D ψW βk hk θk θkm pkm i =
      βk * (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp) i -
        hk * (Matrix.gram ℝ (tangentGen D θk) *ᵥ (natGradDir ψW (paramGrad L D θk)).ofLp) i := by
  rfl

/-- Natural Heavy-Ball parameter momentum direction. -/
noncomputable def nhbMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk : ℝ)
    (θk θkm pkm : Param) : Param :=
  WithLp.toLp 2 (βk • ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
    (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp)) -
      hk • (natGradDir ψW (paramGrad L D θk)).ofLp)
/-- Definitional unfolding of `nhbMomentum`. -/
theorem nhbMomentum_def (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk : ℝ)
    (θk θkm pkm : Param) : nhbMomentum L D ψW βk hk θk θkm pkm =
      WithLp.toLp 2 (βk • ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp)) -
          hk • (natGradDir ψW (paramGrad L D θk)).ofLp) := by rfl
/-- Underlying coordinate vector of `nhbMomentum`. -/
@[simp, grind =] theorem nhbMomentum_ofLp (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk : ℝ)
    (θk θkm pkm : Param) : (nhbMomentum L D ψW βk hk θk θkm pkm).ofLp =
      βk • ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp)) -
          hk • (natGradDir ψW (paramGrad L D θk)).ofLp := by rfl

/-- Natural Heavy-Ball two-step parameter update rule. -/
noncomputable def nhbParamStep (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : Param :=
  θk + ((hk / hkm) * βk) • WithLp.toLp 2
    ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
      (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ (θk - θkm).ofLp)) -
    αk • natGradDir ψW (paramGrad L D θk)
/-- Definitional unfolding of `nhbParamStep`. -/
theorem nhbParamStep_def (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : nhbParamStep L D ψW αk βk hk hkm θk θkm =
      θk + ((hk / hkm) * βk) • WithLp.toLp 2
        ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
          (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ (θk - θkm).ofLp)) -
        αk • natGradDir ψW (paramGrad L D θk) := by rfl

/-- Coordinate-free Natural Heavy-Ball update in function space `X` via `tangentRetraction`. -/
noncomputable def nhbFuncStep (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : X :=
  tangentRetraction D θk (((hk / hkm) * βk) • (tangentSpan (tangentGen D θk)).starProjection
    (tangentCombine (tangentGen D θkm) (θk - θkm)) - αk • manifoldGrad L D ψW θk)
/-- Definitional unfolding of `nhbFuncStep`. -/
theorem nhbFuncStep_def (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : nhbFuncStep L D ψW αk βk hk hkm θk θkm =
      tangentRetraction D θk (((hk / hkm) * βk) • (tangentSpan (tangentGen D θk)).starProjection
        (tangentCombine (tangentGen D θkm) (θk - θkm)) - αk • manifoldGrad L D ψW θk) := by rfl

/-- `nhbMomentum` unconditionally solves the Natural Heavy-Ball Gram normal equation. -/
theorem gram_mulVec_nhbMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk : ℝ)
    (θk θkm pkm : Param) :
    Matrix.gram ℝ (tangentGen D θk) *ᵥ (nhbMomentum L D ψW βk hk θk θkm pkm).ofLp =
      nhbNormalRHS L D ψW βk hk θk θkm pkm := by
  have horth : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 →
      c.ofLp ⬝ᵥ (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp) = 0 := fun c hc ↦ by
    rw [← innerVec_tangentCombine, ← inner_tangentCombine_left, hc, inner_zero_left]
  rw [nhbMomentum_ofLp, nhbNormalRHS_def, mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker (tangentGen D θk) horth]

/-- Synthesizing `nhbMomentum` yields projected previous tangent momentum minus `manifoldGrad`. -/
theorem tangentCombine_nhbMomentum_eq (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk : ℝ)
    (θk θkm pkm : Param) :
    tangentCombine (tangentGen D θk) (nhbMomentum L D ψW βk hk θk θkm pkm) =
      βk • (tangentSpan (tangentGen D θk)).starProjection
        (tangentCombine (tangentGen D θkm) pkm) - hk • manifoldGrad L D ψW θk := by
  have hsplit : nhbMomentum L D ψW βk hk θk θkm pkm =
      βk • WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp)) -
          hk • natGradDir ψW (paramGrad L D θk) := WithLp.ofLp_injective 2 rfl
  rw [hsplit, tangentCombine_sub, tangentCombine_smul, tangentCombine_smul,
    tangentCombine_covariancePseudoInverse_crossGram_eq_starProjection,
    manifoldGrad_eq_tangentCombine]

/-- Every solution `pk` of the NHB normal equation synthesizes the same tangent momentum. -/
theorem tangentCombine_eq_of_gram_mulVec_eq_nhbNormalRHS (L : X → ℝ) (D : Param → X)
    (ψW : Fin d → W) (βk hk : ℝ) (θk θkm pkm pk : Param)
    (hpk : Matrix.gram ℝ (tangentGen D θk) *ᵥ pk.ofLp = nhbNormalRHS L D ψW βk hk θk θkm pkm) :
    tangentCombine (tangentGen D θk) pk =
      tangentCombine (tangentGen D θk) (nhbMomentum L D ψW βk hk θk θkm pkm) := by
  have hzero : Matrix.gram ℝ (tangentGen D θk) *ᵥ
      (pk - nhbMomentum L D ψW βk hk θk θkm pkm).ofLp = 0 := by
    change Matrix.gram ℝ (tangentGen D θk) *ᵥ
      (pk.ofLp - (nhbMomentum L D ψW βk hk θk θkm pkm).ofLp) = 0
    rw [mulVec_sub, hpk, gram_mulVec_nhbMomentum, sub_self]
  have hcomb := (gram_mulVec_eq_zero_iff (tangentGen D θk)
    (pk - nhbMomentum L D ψW βk hk θk θkm pkm)).mp hzero
  rwa [tangentCombine_sub, sub_eq_zero] at hcomb

/-- Under dual-metric kernel compatibility, `nhbMomentum` equals `G_X^{(k)†} *ᵥ nhbNormalRHS`. -/
theorem nhbMomentum_eq_covariancePseudoInverse_nhbNormalRHS (L : X → ℝ) (D : Param → X)
    (ψW : Fin d → W) (βk hk : ℝ) (θk θkm pkm : Param)
    (hker : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψW c = 0) :
    nhbMomentum L D ψW βk hk θk θkm pkm =
      WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        nhbNormalRHS L D ψW βk hk θk θkm pkm) := by
  apply WithLp.ofLp_injective 2
  rw [nhbMomentum_ofLp, WithLp.ofLp_toLp, nhbNormalRHS_def, mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_smul, natGradDir_ofLp]
  congr 2
  rw [mulVec_mulVec, mulVec_mulVec,
    covariancePseudoInverse_gram_mul_gram_mul_covariancePseudoInverse (tangentGen D θk) ψW hker]

private lemma innerVec_tangentCombine_nhbMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (βk hk : ℝ) (θk θkm pkm : Param) :
    innerVec (tangentGen D θk) (tangentCombine (tangentGen D θk)
      (nhbMomentum L D ψW βk hk θk θkm pkm)) = nhbNormalRHS L D ψW βk hk θk θkm pkm := by
  rw [innerVec_tangentCombine, crossGram_self_eq_gram, gram_mulVec_nhbMomentum]

/-- Under kernel compatibility, `nhbMomentum` has minimal norm among normal solutions. -/
theorem norm_nhbMomentum_le_of_normalEq (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk : ℝ)
    (θk θkm pkm pk : Param)
    (hker : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψW c = 0)
    (hpk : Matrix.gram ℝ (tangentGen D θk) *ᵥ pk.ofLp = nhbNormalRHS L D ψW βk hk θk θkm pkm) :
    ‖nhbMomentum L D ψW βk hk θk θkm pkm‖ ≤ ‖pk‖ := by
  have hinner := innerVec_tangentCombine_nhbMomentum L D ψW βk hk θk θkm pkm
  rw [nhbMomentum_eq_covariancePseudoInverse_nhbNormalRHS L D ψW βk hk θk θkm pkm hker, ← hinner]
  exact norm_covariancePseudoInverse_innerVec_le (tangentGen D θk) _ pk (hinner.symm ▸ hpk)

/-- Uniqueness of `nhbMomentum` as the minimal-norm solution of the NHB normal equation. -/
theorem norm_nhbMomentum_eq_iff_of_normalEq (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (βk hk : ℝ) (θk θkm pkm pk : Param)
    (hker : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψW c = 0)
    (hpk : Matrix.gram ℝ (tangentGen D θk) *ᵥ pk.ofLp = nhbNormalRHS L D ψW βk hk θk θkm pkm) :
    ‖nhbMomentum L D ψW βk hk θk θkm pkm‖ = ‖pk‖ ↔ pk = nhbMomentum L D ψW βk hk θk θkm pkm := by
  have hinner := innerVec_tangentCombine_nhbMomentum L D ψW βk hk θk θkm pkm
  rw [nhbMomentum_eq_covariancePseudoInverse_nhbNormalRHS L D ψW βk hk θk θkm pkm hker, ← hinner]
  exact norm_covariancePseudoInverse_innerVec_eq_iff (tangentGen D θk) _ pk (hinner.symm ▸ hpk)

/-- Substituting `pkm = hkm⁻¹ • (θk - θkm)` and `αk = hk ^ 2` recovers `nhbParamStep`. -/
theorem nhb_step_from_nhbMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    {αk βk hk hkm : ℝ} {θk θkm pkm : Param}
    (hpkm : pkm = hkm⁻¹ • (θk - θkm)) (hαk : αk = hk ^ 2) :
    θk + hk • nhbMomentum L D ψW βk hk θk θkm pkm =
      nhbParamStep L D ψW αk βk hk hkm θk θkm := by
  apply WithLp.ofLp_injective 2; ext i; rw [nhbParamStep_def, hpkm, hαk]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, nhbMomentum_ofLp, WithLp.ofLp_smul,
    Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

/-- Under kernel compatibility, `nhbFuncStep` equals `D (nhbParamStep ...)` at any rank. -/
theorem nhbFuncStep_eq_apply_nhbParamStep (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (αk βk hk hkm : ℝ) (θk θkm : Param)
    (hker : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψW c = 0) :
    nhbFuncStep L D ψW αk βk hk hkm θk θkm = D (nhbParamStep L D ψW αk βk hk hkm θk θkm) := by
  rw [nhbFuncStep_def, nhbParamStep_def]
  exact tangentRetraction_step_eq_apply L D ψW ((hk / hkm) * βk) αk θk _ _
    (tangentCombine_covariancePseudoInverse_crossGram_eq_starProjection _ _ _)
    (fun c hc ↦ dotProduct_covariancePseudoInverse_mulVec_eq_zero (tangentGen D θk) hc _) hker

/-- Least-squares characterization of tangent momentum projection via the Gram normal equation. -/
theorem nhb_leastSquares_iff (D : Param → X) (θk : Param) (Pkm : X) (c : Param) :
    IsMinOn (fun c' ↦ ‖Pkm - tangentCombine (tangentGen D θk) c'‖ ^ 2) Set.univ c ↔
      Matrix.gram ℝ (tangentGen D θk) *ᵥ c.ofLp = innerVec (tangentGen D θk) Pkm :=
  isMinOn_norm_sub_tangentCombine_iff (tangentGen D θk) Pkm c

/-- `G_X^{(k)†} *ᵥ innerVec (tangentGen D θk) Pkm` is the unique minimal-norm least-squares
minimizer and synthesizes `(tangentSpan (tangentGen D θk)).starProjection Pkm`. -/
theorem nhb_leastSquares_minNorm (D : Param → X) (θk : Param) (Pkm : X) :
    let p₀ : Param := WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
      innerVec (tangentGen D θk) Pkm)
    IsMinOn (fun c' ↦ ‖Pkm - tangentCombine (tangentGen D θk) c'‖ ^ 2) Set.univ p₀ ∧
      tangentCombine (tangentGen D θk) p₀ = (tangentSpan (tangentGen D θk)).starProjection Pkm ∧
      ∀ c : Param, IsMinOn (fun c' ↦ ‖Pkm - tangentCombine (tangentGen D θk) c'‖ ^ 2) Set.univ c →
        ‖p₀‖ ≤ ‖c‖ ∧ (‖p₀‖ = ‖c‖ ↔ c = p₀) := by
  intro p₀
  have horth : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 →
      c.ofLp ⬝ᵥ innerVec (tangentGen D θk) Pkm = 0 := fun c hc ↦ by
    rw [← inner_tangentCombine_left, hc, inner_zero_left]
  refine ⟨(nhb_leastSquares_iff D θk Pkm p₀).mpr
    (gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker (tangentGen D θk) horth),
    tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection (tangentGen D θk) Pkm,
    fun c hc ↦ ?_⟩
  have hc_eq := (nhb_leastSquares_iff D θk Pkm c).mp hc
  exact ⟨norm_covariancePseudoInverse_innerVec_le (tangentGen D θk) Pkm c hc_eq,
    norm_covariancePseudoInverse_innerVec_eq_iff (tangentGen D θk) Pkm c hc_eq⟩

/-! ### Quasi-Natural Heavy-Ball (QNHB) -/

private lemma exists_isLittleO_step_bound {diffNorm : ℝ → ℝ} {βk K : ℝ} {pkm : Param}
    (hβk : 0 ≤ βk) (hzero : pkm = 0 ∨ βk = 0 → ∀ h, diffNorm h = 0)
    (hsmall : ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, 0 < h → h * ‖pkm‖ ≤ η →
      diffNorm h ≤ h * βk * (K + ε) * ‖pkm‖ ^ 2) :
    ∃ r : ℝ → ℝ, r =o[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h * ‖pkm‖ ^ 2) ∧
      ∀ h > 0, diffNorm h ≤ h * βk * K * ‖pkm‖ ^ 2 + r h := by
  let r : ℝ → ℝ := fun h ↦ max 0 (diffNorm h - h * βk * K * ‖pkm‖ ^ 2)
  refine ⟨r, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_,
    fun h _ ↦ by linarith [le_max_right 0 (diffNorm h - h * βk * K * ‖pkm‖ ^ 2)]⟩
  by_cases h0 : pkm = 0 ∨ βk = 0
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    have hterm : h * βk * K * ‖pkm‖ ^ 2 = 0 := by rcases h0 with rfl | rfl <;> simp
    rw [show r h = 0 by simp [r, hzero h0 h, hterm], norm_zero]
    exact mul_nonneg hc.le (norm_nonneg _)
  · push Not at h0
    have hβ_pos : 0 < βk := lt_of_le_of_ne hβk h0.2.symm
    have hp_pos : 0 < ‖pkm‖ := norm_pos_iff.mpr h0.1
    obtain ⟨η, hη_pos, hη⟩ := hsmall (c / βk) (div_pos hc hβ_pos)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hη_pos hp_pos))] with h hh hh_lt
    have hh_pos : 0 < h := hh
    have hbd := hη h hh_pos (((lt_div_iff₀ hp_pos).mp hh_lt).le)
    rw [Real.norm_of_nonneg (le_max_left _ _),
      Real.norm_of_nonneg (mul_nonneg hh_pos.le (sq_nonneg _))]
    refine max_le (mul_nonneg hc.le (mul_nonneg hh_pos.le (sq_nonneg _))) ?_
    have hexp : h * βk * (K + c / βk) * ‖pkm‖ ^ 2 =
        h * βk * K * ‖pkm‖ ^ 2 + (βk * (c / βk)) * (h * ‖pkm‖ ^ 2) := by ring
    rw [mul_div_cancel₀ c hβ_pos.ne'] at hexp; linarith

/-- Quasi-Natural Heavy-Ball parameter momentum `βk • pkm - hk • G_W^{(k)†} ∇L(θk)`. -/
noncomputable def qnhbMomentum {V : Type*} (L : V → ℝ) (D : Param → V) (ψW : Fin d → W)
    (βk hk : ℝ) (pkm θk : Param) : Param :=
  βk • pkm - hk • natGradDir ψW (paramGrad L D θk)
/-- Definitional unfolding of `qnhbMomentum`. -/
theorem qnhbMomentum_def {V : Type*} (L : V → ℝ) (D : Param → V) (ψW : Fin d → W)
    (βk hk : ℝ) (pkm θk : Param) :
    qnhbMomentum L D ψW βk hk pkm θk = βk • pkm - hk • natGradDir ψW (paramGrad L D θk) := by rfl
/-- Underlying coordinate vector of `qnhbMomentum`. -/
@[simp, grind =] theorem qnhbMomentum_ofLp {V : Type*} (L : V → ℝ) (D : Param → V)
    (ψW : Fin d → W) (βk hk : ℝ) (pkm θk : Param) :
    (qnhbMomentum L D ψW βk hk pkm θk).ofLp =
      βk • pkm.ofLp - hk • (natGradDir ψW (paramGrad L D θk)).ofLp := by rfl

/-- Quasi-Natural Heavy-Ball two-step parameter update rule. -/
noncomputable def qnhbParamStep {V : Type*} (L : V → ℝ) (D : Param → V) (ψW : Fin d → W)
    (αk βk hk hkm : ℝ) (θk θkm : Param) : Param :=
  θk + ((hk / hkm) * βk) • (θk - θkm) - αk • natGradDir ψW (paramGrad L D θk)
/-- Definitional unfolding of `qnhbParamStep`. -/
theorem qnhbParamStep_def {V : Type*} (L : V → ℝ) (D : Param → V) (ψW : Fin d → W)
    (αk βk hk hkm : ℝ) (θk θkm : Param) : qnhbParamStep L D ψW αk βk hk hkm θk θkm =
      θk + ((hk / hkm) * βk) • (θk - θkm) - αk • natGradDir ψW (paramGrad L D θk) := by rfl

/-- Quasi-Natural Heavy-Ball functional update interpreting `θk - θkm` along `tangentGen D θk`. -/
noncomputable def qnhbFuncStep (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : X :=
  tangentRetraction D θk (((hk / hkm) * βk) • (tangentSpan (tangentGen D θk)).starProjection
    (tangentCombine (tangentGen D θk) (θk - θkm)) - αk • manifoldGrad L D ψW θk)
/-- Definitional unfolding of `qnhbFuncStep`. -/
theorem qnhbFuncStep_def (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : qnhbFuncStep L D ψW αk βk hk hkm θk θkm =
      tangentRetraction D θk (((hk / hkm) * βk) • (tangentSpan (tangentGen D θk)).starProjection
        (tangentCombine (tangentGen D θk) (θk - θkm)) - αk • manifoldGrad L D ψW θk) := by rfl

/-- Step identity and `paramRetraction` compatibility for `qnhbMomentum` and `qnhbParamStep`. -/
theorem qnhb_step_from_qnhbMomentum {V : Type*} (L : V → ℝ) (D : Param → V) (ψW : Fin d → W)
    {αk βk hk hkm : ℝ} {θk θkm pkm : Param}
    (hpkm : pkm = hkm⁻¹ • (θk - θkm)) (hαk : αk = hk ^ 2) :
    θk + hk • qnhbMomentum L D ψW βk hk pkm θk = qnhbParamStep L D ψW αk βk hk hkm θk θkm ∧
    paramRetraction D θk (qnhbParamStep L D ψW αk βk hk hkm θk θkm - θk) =
      D (qnhbParamStep L D ψW αk βk hk hkm θk θkm) := by
  refine ⟨?_, by simp [paramRetraction_apply]⟩
  rw [qnhbMomentum_def, qnhbParamStep_def, hpkm, hαk, smul_sub, smul_smul, smul_smul, smul_smul,
    add_sub_assoc, show hk * βk * hkm⁻¹ = (hk / hkm) * βk by rw [div_eq_mul_inv]; ring, ← sq]

/-- Compatibility of `qnhbFuncStep` with `D (qnhbParamStep ...)` when dual-metric kernels agree
and `θk - θkm` is orthogonal to `ker (tangentCombine (tangentGen D θk))`. -/
theorem qnhbFuncStep_eq_apply_qnhbParamStep (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (αk βk hk hkm : ℝ) (θk θkm : Param)
    (hker : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψW c = 0)
    (horth : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 →
      c.ofLp ⬝ᵥ (θk - θkm).ofLp = 0) :
    qnhbFuncStep L D ψW αk βk hk hkm θk θkm = D (qnhbParamStep L D ψW αk βk hk hkm θk θkm) := by
  rw [qnhbFuncStep_def, qnhbParamStep_def]
  exact tangentRetraction_step_eq_apply L D ψW ((hk / hkm) * βk) αk θk (θk - θkm) _
    (Submodule.starProjection_eq_self_iff.mpr
      (tangentCombine_mem_tangentSpan (tangentGen D θk) (θk - θkm))).symm horth hker

private lemma qnhbMomentum_sub_nhbMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (βk hk : ℝ) (θk θkm pkm : Param) :
    qnhbMomentum L D ψW βk hk pkm θk - nhbMomentum L D ψW βk hk θk θkm pkm =
      βk • (pkm - WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp))) := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, qnhbMomentum_ofLp, nhbMomentum_ofLp,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Natural-gradient cancellation between QNHB and NHB in `tangentSpan (tangentGen D θk)`. -/
theorem norm_tangentCombine_qnhbMomentum_sub_nhbMomentum (L : X → ℝ) (D : Param → X)
    (ψW : Fin d → W) (βk hk : ℝ) (θk θkm pkm : Param) :
    ‖tangentCombine (tangentGen D θk)
        (qnhbMomentum L D ψW βk hk pkm θk - nhbMomentum L D ψW βk hk θk θkm pkm)‖ =
      |βk| * ‖tangentCombine (tangentGen D θk)
        (pkm - WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
          (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp)))‖ := by
  rw [qnhbMomentum_sub_nhbMomentum, tangentCombine_smul, norm_smul, Real.norm_eq_abs]

/-- Orthogonal-projection representation of the QNHB vs NHB transport defect. -/
theorem tangentCombine_qnhb_sub_nhb_inner_eq_starProjection (D : Param → X) (θk θkm pkm : Param) :
    tangentCombine (tangentGen D θk)
        (pkm - WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
          (crossGram (tangentGen D θk) (tangentGen D θkm) *ᵥ pkm.ofLp))) =
      (tangentSpan (tangentGen D θk)).starProjection
        (tangentCombine (tangentGen D θk) pkm - tangentCombine (tangentGen D θkm) pkm) := by
  have hself := (Submodule.starProjection_eq_self_iff.mpr
    (tangentCombine_mem_tangentSpan (tangentGen D θk) pkm)).symm
  rw [tangentCombine_sub, tangentCombine_covariancePseudoInverse_crossGram_eq_starProjection,
    map_sub, ← hself]

/-- Quantitative `(ε, η)` curvature bound for the QNHB vs NHB functional momentum discrepancy,
uniform over all `W`-Gram generator families `ψW` and step sizes `hk`. -/
theorem qnhb_approx_le_of_step_small (L : X → ℝ) (D : Param → X)
    {θk : Param} (hD : ContDiffAt ℝ 2 D θk) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (ψW : Fin d → W) (hkm βk hk : ℝ) (pkm : Param),
      0 ≤ hkm → 0 ≤ βk → hkm * ‖pkm‖ ≤ η →
      ‖tangentCombine (tangentGen D θk) (qnhbMomentum L D ψW βk hk pkm θk) -
          tangentCombine (tangentGen D θk)
            (nhbMomentum L D ψW βk hk θk (θk - hkm • pkm) pkm)‖ ≤
        hkm * βk * (maximalCurvature D θk + ε) * ‖pkm‖ ^ 2 := by
  obtain ⟨r_diff, hr_pos, hr_diff⟩ := Metric.eventually_nhds_iff_ball.mp <|
    (hD.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := norm_fderiv_sub_step_le
    ((hD.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) hε
  refine ⟨min η₁ (r_diff / 2), lt_min hη₁_pos (half_pos hr_pos),
    fun ψW hkm βk hk pkm hhkm hβk hstep ↦ ?_⟩
  have hd_θkm : DifferentiableAt ℝ D (θk - hkm • pkm) := hr_diff (θk - hkm • pkm) <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hhkm]; linarith [hstep.trans (min_le_right _ _)]
  set err : X := (fderiv ℝ D (θk - hkm • pkm) - fderiv ℝ D θk + hkm • hessianOp D θk pkm) pkm
  set Δ : X := tangentCombine (tangentGen D θk) pkm -
    tangentCombine (tangentGen D (θk - hkm • pkm)) pkm
  have hgen_diff : Δ = hkm • hessianOp D θk pkm pkm - err := by
    dsimp only [Δ]; rw [tangentCombine_def, ← fderiv_eq_sum_tangentGen
      (hD.differentiableAt (by norm_num)) pkm, tangentCombine_def,
      ← fderiv_eq_sum_tangentGen hd_θkm pkm]
    simp only [err, add_apply, sub_apply, smul_apply, hessianOp_def]; abel
  have hnorm_proj : ‖(tangentSpan (tangentGen D θk)).starProjection Δ‖ ≤
      hkm * (maximalCurvature D θk * ‖pkm‖ ^ 2) + ε * (hkm * ‖pkm‖ ^ 2) := by
    refine (starProjection_tangentSpan_norm_le _ Δ).trans ((hgen_diff ▸ norm_sub_le _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg hhkm]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (norm_hessianOp_self_le_maximalCurvature D θk pkm) hhkm)
      (hη₁ hkm pkm hhkm (hstep.trans (min_le_left _ _)))
  rw [← tangentCombine_sub, norm_tangentCombine_qnhbMomentum_sub_nhbMomentum,
    abs_of_nonneg hβk, tangentCombine_qnhb_sub_nhb_inner_eq_starProjection]
  exact (mul_le_mul_of_nonneg_left hnorm_proj hβk).trans_eq (by ring)

/-- Asymptotic Peano curvature bound for Quasi-Natural Heavy-Ball as `h → 0⁺`, uniform over all
`h`-dependent `W`-Gram generator families `ψW` and step sizes `hk`. -/
theorem qnhb_approx_isLittleO (L : X → ℝ) (D : Param → X)
    {βk : ℝ} {θk : Param} (pkm : Param) (hD : ContDiffAt ℝ 2 D θk) (hβk : 0 ≤ βk) :
    ∃ r : ℝ → ℝ, r =o[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h * ‖pkm‖ ^ 2) ∧
      ∀ h > 0, ∀ (ψW : Fin d → W) (hk : ℝ),
        ‖tangentCombine (tangentGen D θk) (qnhbMomentum L D ψW βk hk pkm θk) -
            tangentCombine (tangentGen D θk)
              (nhbMomentum L D ψW βk hk θk (θk - h • pkm) pkm)‖ ≤
          h * βk * maximalCurvature D θk * ‖pkm‖ ^ 2 + r h := by
  let diffNorm : ℝ → ℝ := fun h ↦
    |βk| * ‖tangentCombine (tangentGen D θk)
      (pkm - WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        (crossGram (tangentGen D θk) (tangentGen D (θk - h • pkm)) *ᵥ pkm.ofLp)))‖
  have hdiff_eq (h : ℝ) (ψW : Fin d → W) (hk : ℝ) :
      ‖tangentCombine (tangentGen D θk) (qnhbMomentum L D ψW βk hk pkm θk) -
          tangentCombine (tangentGen D θk)
            (nhbMomentum L D ψW βk hk θk (θk - h • pkm) pkm)‖ = diffNorm h := by
    rw [← tangentCombine_sub, norm_tangentCombine_qnhbMomentum_sub_nhbMomentum]
  obtain ⟨r, hr_o, hr_bd⟩ :=
    exists_isLittleO_step_bound (diffNorm := diffNorm) (K := maximalCurvature D θk) (pkm := pkm)
      hβk (fun h0 h ↦ by rcases h0 with rfl | rfl <;> simp [diffNorm])
      (fun ε hε ↦ by
        obtain ⟨η, hη_pos, hη⟩ := qnhb_approx_le_of_step_small (W := W) L D hD hε
        refine ⟨η, hη_pos, fun h hh hstep ↦ ?_⟩
        rw [← hdiff_eq h (fun _ ↦ (0 : W)) 0]
        exact hη (fun _ ↦ (0 : W)) h βk 0 pkm hh.le hβk hstep)
  exact ⟨r, hr_o, fun h hh ψW hk ↦ (hdiff_eq h ψW hk).le.trans (hr_bd h hh)⟩

/-- Exactness on flat/affine manifolds: for `D = fun θ ↦ v₀ + A θ`, QNHB and NHB agree. -/
theorem qnhb_eq_nhb_of_affine (L : X → ℝ) (v₀ : X) (A : Param →L[ℝ] X) (ψW : Fin d → W)
    (βk hk : ℝ) (θk θkm pkm : Param) :
    let D := fun θ ↦ v₀ + A θ
    tangentCombine (tangentGen D θk) (qnhbMomentum L D ψW βk hk pkm θk) =
      tangentCombine (tangentGen D θk) (nhbMomentum L D ψW βk hk θk θkm pkm) := by
  intro D
  have hgen : tangentGen D θkm = tangentGen D θk := by
    ext1 i; dsimp only [D]; rw [tangentGen_affine, tangentGen_affine]
  apply sub_eq_zero.mp
  rw [← tangentCombine_sub, qnhbMomentum_sub_nhbMomentum, tangentCombine_smul, tangentCombine_sub,
    hgen, crossGram_self_eq_gram, tangentCombine_covariancePseudoInverse_mulVec, sub_self,
    smul_zero]

/-! ### Natural Heavy-Ball with Functional Difference (NHB-FD) -/

/-- Functional-difference inner-product vector `z^{(k-1)} := (ψ(θk), D θk - D θkm)_X`. -/
noncomputable def nhbFdVec (D : Param → X) (θk θkm : Param) : Fin d → ℝ :=
  innerVec (tangentGen D θk) (D θk - D θkm)
/-- Unapplied definitional unfolding of `nhbFdVec`. -/
theorem nhbFdVec_def (D : Param → X) (θk θkm : Param) :
    nhbFdVec D θk θkm = innerVec (tangentGen D θk) (D θk - D θkm) := by rfl
/-- Coordinatewise evaluation of `nhbFdVec`. -/
@[simp, grind =] theorem nhbFdVec_apply (D : Param → X) (θk θkm : Param) (i : Fin d) :
    nhbFdVec D θk θkm i = ⟪tangentGen D θk i, D θk - D θkm⟫_ℝ := by
  rw [nhbFdVec_def, innerVec_apply]

/-- NHB-FD parameter momentum direction `(βk / hkm) • (G_X^{(k)†} *ᵥ z) - hk • G_W^{(k)†} ∇L`. -/
noncomputable def nhbFdMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk hkm : ℝ)
    (θk θkm : Param) : Param :=
  WithLp.toLp 2 ((βk / hkm) • ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
    nhbFdVec D θk θkm) - hk • (natGradDir ψW (paramGrad L D θk)).ofLp)
/-- Definitional unfolding of `nhbFdMomentum`. -/
theorem nhbFdMomentum_def (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk hkm : ℝ)
    (θk θkm : Param) : nhbFdMomentum L D ψW βk hk hkm θk θkm =
      WithLp.toLp 2 ((βk / hkm) • ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        nhbFdVec D θk θkm) - hk • (natGradDir ψW (paramGrad L D θk)).ofLp) := by rfl
/-- Underlying coordinate vector of `nhbFdMomentum`. -/
@[simp, grind =] theorem nhbFdMomentum_ofLp (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (βk hk hkm : ℝ) (θk θkm : Param) : (nhbFdMomentum L D ψW βk hk hkm θk θkm).ofLp =
      (βk / hkm) • ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        nhbFdVec D θk θkm) - hk • (natGradDir ψW (paramGrad L D θk)).ofLp := by rfl

/-- NHB-FD two-step parameter update rule using `G_X^{(k)†} *ᵥ nhbFdVec D θk θkm`. -/
noncomputable def nhbFdParamStep (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (αk βk hk hkm : ℝ) (θk θkm : Param) : Param :=
  θk + ((hk / hkm) * βk) • WithLp.toLp 2
    ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ nhbFdVec D θk θkm) -
    αk • natGradDir ψW (paramGrad L D θk)
/-- Definitional unfolding of `nhbFdParamStep`. -/
theorem nhbFdParamStep_def (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : nhbFdParamStep L D ψW αk βk hk hkm θk θkm =
      θk + ((hk / hkm) * βk) • WithLp.toLp 2
        ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ nhbFdVec D θk θkm) -
        αk • natGradDir ψW (paramGrad L D θk) := by rfl

/-- Coordinate-free NHB-FD functional update in `X` via `tangentRetraction`. -/
noncomputable def nhbFdFuncStep (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : X :=
  tangentRetraction D θk (((hk / hkm) * βk) •
    (tangentSpan (tangentGen D θk)).starProjection (D θk - D θkm) - αk • manifoldGrad L D ψW θk)
/-- Definitional unfolding of `nhbFdFuncStep`. -/
theorem nhbFdFuncStep_def (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (αk βk hk hkm : ℝ)
    (θk θkm : Param) : nhbFdFuncStep L D ψW αk βk hk hkm θk θkm =
      tangentRetraction D θk (((hk / hkm) * βk) •
        (tangentSpan (tangentGen D θk)).starProjection (D θk - D θkm) -
          αk • manifoldGrad L D ψW θk) := by rfl

/-- `nhbFdMomentum` unconditionally satisfies the NHB-FD Gram normal equation. -/
theorem gram_mulVec_nhbFdMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W) (βk hk hkm : ℝ)
    (θk θkm : Param) :
    Matrix.gram ℝ (tangentGen D θk) *ᵥ (nhbFdMomentum L D ψW βk hk hkm θk θkm).ofLp =
      (βk / hkm) • nhbFdVec D θk θkm -
        hk • (Matrix.gram ℝ (tangentGen D θk) *ᵥ (natGradDir ψW (paramGrad L D θk)).ofLp) := by
  have horth : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 →
      c.ofLp ⬝ᵥ nhbFdVec D θk θkm = 0 := fun c hc ↦ by
    rw [nhbFdVec_def, ← inner_tangentCombine_left, hc, inner_zero_left]
  rw [nhbFdMomentum_ofLp, mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    gram_mulVec_covariancePseudoInverse_mulVec_of_ortho_ker (tangentGen D θk) horth]

/-- Synthesizing `nhbFdMomentum` yields `(βk / hkm)` times projected `D θk - D θkm` minus
`hk • manifoldGrad`. -/
theorem tangentCombine_nhbFdMomentum_eq (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (βk hk hkm : ℝ) (θk θkm : Param) :
    tangentCombine (tangentGen D θk) (nhbFdMomentum L D ψW βk hk hkm θk θkm) =
      (βk / hkm) • (tangentSpan (tangentGen D θk)).starProjection (D θk - D θkm) -
        hk • manifoldGrad L D ψW θk := by
  have hsplit : nhbFdMomentum L D ψW βk hk hkm θk θkm =
      (βk / hkm) • WithLp.toLp 2 ((Matrix.gram ℝ (tangentGen D θk)).covariancePseudoInverse *ᵥ
        nhbFdVec D θk θkm) - hk • natGradDir ψW (paramGrad L D θk) := WithLp.ofLp_injective 2 rfl
  rw [hsplit, tangentCombine_sub, tangentCombine_smul, tangentCombine_smul, nhbFdVec_def,
    tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection,
    manifoldGrad_eq_tangentCombine]

/-- Stepping `θk + hk • nhbFdMomentum` with `αk = hk ^ 2` yields `nhbFdParamStep`. -/
theorem nhbFd_step_from_nhbFdMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    {αk βk hk hkm : ℝ} (θk θkm : Param) (hαk : αk = hk ^ 2) :
    θk + hk • nhbFdMomentum L D ψW βk hk hkm θk θkm =
      nhbFdParamStep L D ψW αk βk hk hkm θk θkm := by
  apply WithLp.ofLp_injective 2; ext i; rw [nhbFdParamStep_def, hαk]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, nhbFdMomentum_ofLp,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

/-- Under kernel compatibility, `nhbFdFuncStep` equals `D (nhbFdParamStep ...)` at any rank. -/
theorem nhbFdFuncStep_eq_apply_nhbFdParamStep (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (αk βk hk hkm : ℝ) (θk θkm : Param)
    (hker : ∀ c : Param, tangentCombine (tangentGen D θk) c = 0 ↔ tangentCombine ψW c = 0) :
    nhbFdFuncStep L D ψW αk βk hk hkm θk θkm = D (nhbFdParamStep L D ψW αk βk hk hkm θk θkm) := by
  rw [nhbFdFuncStep_def, nhbFdParamStep_def]
  exact tangentRetraction_step_eq_apply L D ψW ((hk / hkm) * βk) αk θk _ _
    (by rw [nhbFdVec_def, tangentCombine_covariancePseudoInverse_innerVec_eq_starProjection])
    (fun c hc ↦ dotProduct_covariancePseudoInverse_mulVec_eq_zero (tangentGen D θk) hc _) hker

/-- Projection representation of the NHB-FD vs NHB functional momentum difference. -/
theorem tangentCombine_nhbFdMomentum_sub_nhbMomentum (L : X → ℝ) (D : Param → X) (ψW : Fin d → W)
    (βk hk hkm : ℝ) (θk θkm pkm : Param) :
    tangentCombine (tangentGen D θk)
        (nhbFdMomentum L D ψW βk hk hkm θk θkm - nhbMomentum L D ψW βk hk θk θkm pkm) =
      βk • (tangentSpan (tangentGen D θk)).starProjection
        (hkm⁻¹ • (D θk - D θkm) - tangentCombine (tangentGen D θkm) pkm) := by
  rw [tangentCombine_sub, tangentCombine_nhbFdMomentum_eq, tangentCombine_nhbMomentum_eq]
  set P1 := (tangentSpan (tangentGen D θk)).starProjection (D θk - D θkm)
  set P2 := (tangentSpan (tangentGen D θk)).starProjection (tangentCombine (tangentGen D θkm) pkm)
  have hsub : ((βk / hkm) • P1 - hk • manifoldGrad L D ψW θk) -
      (βk • P2 - hk • manifoldGrad L D ψW θk) = βk • (hkm⁻¹ • P1) - βk • P2 := by
    rw [div_eq_mul_inv, ← smul_smul]; abel
  rw [hsub, ← map_smul, ← smul_sub, ← map_sub]

/-- Quantitative `(ε, η)` curvature bound for the NHB-FD vs NHB functional momentum error,
uniform over all `W`-Gram generator families `ψW` and step sizes `hk`. -/
theorem nhbFd_approx_le_of_step_small (L : X → ℝ) (D : Param → X)
    {θkm : Param} (hD : ContDiffAt ℝ 2 D θkm) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (ψW : Fin d → W) (hkm βk hk : ℝ) (pkm : Param),
      0 < hkm → 0 ≤ βk → hkm * ‖pkm‖ ≤ η →
      ‖tangentCombine (tangentGen D (θkm + hkm • pkm))
          (nhbFdMomentum L D ψW βk hk hkm (θkm + hkm • pkm) θkm) -
        tangentCombine (tangentGen D (θkm + hkm • pkm))
          (nhbMomentum L D ψW βk hk (θkm + hkm • pkm) θkm pkm)‖ ≤
        hkm * βk * (maximalCurvature D θkm / 2 + ε) * ‖pkm‖ ^ 2 := by
  obtain ⟨η, hη_pos, hη⟩ := norm_sub_taylor2_le hD hε
  refine ⟨η, hη_pos, fun ψW hkm βk hk pkm hhkm hβk hstep ↦ ?_⟩
  have htaylor := hη (hkm • pkm) (by rwa [norm_smul, Real.norm_of_nonneg hhkm.le])
  have hquad : (1 / 2 : ℝ) • hessianOp D θkm (hkm • pkm) (hkm • pkm) =
      (hkm ^ 2 / 2 : ℝ) • hessianOp D θkm pkm pkm := by
    simp only [map_smul, smul_apply, smul_smul]; congr 1; ring
  rw [map_smul, hquad, norm_smul, Real.norm_of_nonneg hhkm.le] at htaylor
  set θk := θkm + hkm • pkm
  set rem : X := D θk - D θkm - hkm • fderiv ℝ D θkm pkm -
    (hkm ^ 2 / 2 : ℝ) • hessianOp D θkm pkm pkm
  set Δ : X := hkm⁻¹ • (D θk - D θkm) - tangentCombine (tangentGen D θkm) pkm
  have hfd_split : Δ = (hkm / 2 : ℝ) • hessianOp D θkm pkm pkm + hkm⁻¹ • rem := by
    dsimp only [Δ]
    rw [tangentCombine_def, ← fderiv_eq_sum_tangentGen (hD.differentiableAt (by norm_num)) pkm]
    apply smul_right_injective X hhkm.ne'; dsimp only
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hhkm.ne', one_smul,
      one_smul, show hkm * (hkm / 2) = hkm ^ 2 / 2 by ring]; dsimp only [rem]; abel
  have hrem_div : ‖hkm⁻¹ • rem‖ ≤ ε * (hkm * ‖pkm‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhkm.le), inv_mul_eq_div, div_le_iff₀ hhkm]
    exact htaylor.trans_eq (by ring)
  have hproj_le : ‖(tangentSpan (tangentGen D θk)).starProjection Δ‖ ≤
      (hkm / 2) * (maximalCurvature D θkm * ‖pkm‖ ^ 2) + ε * (hkm * ‖pkm‖ ^ 2) := by
    refine (starProjection_tangentSpan_norm_le _ Δ).trans ((hfd_split ▸ norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (half_pos hhkm).le]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (norm_hessianOp_self_le_maximalCurvature D θkm pkm) (half_pos hhkm).le) hrem_div
  rw [← tangentCombine_sub, tangentCombine_nhbFdMomentum_sub_nhbMomentum, norm_smul,
    Real.norm_of_nonneg hβk]
  exact (mul_le_mul_of_nonneg_left hproj_le hβk).trans_eq (by ring)

/-- Asymptotic Peano curvature bound for NHB-FD as `h → 0⁺`, uniform over all `h`-dependent
`W`-Gram generator families `ψW` (in particular `tangentGen D (θkm + h • pkm)`) and step sizes
`hk`. -/
theorem nhbFd_approx_isLittleO (L : X → ℝ) (D : Param → X) {βk : ℝ}
    {θkm : Param} (pkm : Param) (hD : ContDiffAt ℝ 2 D θkm) (hβk : 0 ≤ βk) :
    ∃ r : ℝ → ℝ, r =o[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h * ‖pkm‖ ^ 2) ∧
      ∀ h > 0, ∀ (ψW : Fin d → W) (hk : ℝ),
        ‖tangentCombine (tangentGen D (θkm + h • pkm))
            (nhbFdMomentum L D ψW βk hk h (θkm + h • pkm) θkm) -
          tangentCombine (tangentGen D (θkm + h • pkm))
            (nhbMomentum L D ψW βk hk (θkm + h • pkm) θkm pkm)‖ ≤
          (h / 2) * βk * maximalCurvature D θkm * ‖pkm‖ ^ 2 + r h := by
  let diffNorm : ℝ → ℝ := fun h ↦
    ‖βk • (tangentSpan (tangentGen D (θkm + h • pkm))).starProjection
      (h⁻¹ • (D (θkm + h • pkm) - D θkm) - tangentCombine (tangentGen D θkm) pkm)‖
  have hdiff_eq (h : ℝ) (ψW : Fin d → W) (hk : ℝ) :
      ‖tangentCombine (tangentGen D (θkm + h • pkm))
          (nhbFdMomentum L D ψW βk hk h (θkm + h • pkm) θkm) -
        tangentCombine (tangentGen D (θkm + h • pkm))
          (nhbMomentum L D ψW βk hk (θkm + h • pkm) θkm pkm)‖ = diffNorm h := by
    rw [← tangentCombine_sub, tangentCombine_nhbFdMomentum_sub_nhbMomentum]
  simp_rw [show ∀ h : ℝ, (h / 2) * βk * maximalCurvature D θkm =
    h * βk * (maximalCurvature D θkm / 2) from fun h ↦ by ring]
  obtain ⟨r, hr_o, hr_bd⟩ :=
    exists_isLittleO_step_bound (diffNorm := diffNorm) (K := maximalCurvature D θkm / 2)
      (pkm := pkm) hβk (fun h0 h ↦ by rcases h0 with rfl | rfl <;> simp [diffNorm])
      (fun ε hε ↦ by
        obtain ⟨η, hη_pos, hη⟩ := nhbFd_approx_le_of_step_small (W := W) L D hD hε
        refine ⟨η, hη_pos, fun h hh hstep ↦ ?_⟩
        rw [← hdiff_eq h (fun _ ↦ (0 : W)) 0]
        exact hη (fun _ ↦ (0 : W)) h βk 0 pkm hh hβk hstep)
  exact ⟨r, hr_o, fun h hh ψW hk ↦ (hdiff_eq h ψW hk).le.trans (hr_bd h hh)⟩

/-- Exactness on flat/affine manifolds: for `D = fun θ ↦ v₀ + A θ` and `hkm ≠ 0` with
`θk = θkm + hkm • pkm`, `nhbFdMomentum` coincides identically with `nhbMomentum`. -/
theorem nhbFd_eq_nhb_of_affine (L : X → ℝ) (v₀ : X) (A : Param →L[ℝ] X) (ψW : Fin d → W)
    (βk hk : ℝ) {hkm : ℝ} (hhkm : hkm ≠ 0) {θk θkm pkm : Param} (hθk : θk = θkm + hkm • pkm) :
    let D := fun θ ↦ v₀ + A θ
    nhbFdMomentum L D ψW βk hk hkm θk θkm = nhbMomentum L D ψW βk hk θk θkm pkm := by
  intro D
  have hd : DifferentiableAt ℝ D θkm := (A.hasFDerivAt.const_add v₀).differentiableAt
  have hdiff_D : D θk - D θkm = hkm • tangentCombine (tangentGen D θkm) pkm := by
    rw [tangentCombine_def, ← fderiv_eq_sum_tangentGen hd pkm,
      (A.hasFDerivAt.const_add v₀).fderiv, hθk]
    dsimp only [D]; rw [map_add, map_smul]; abel
  apply WithLp.ofLp_injective 2
  rw [nhbFdMomentum_ofLp, nhbMomentum_ofLp, nhbFdVec_def, hdiff_D, innerVec_smul,
    innerVec_tangentCombine, Matrix.mulVec_smul, smul_smul, div_mul_cancel₀ βk hhkm]

end FunctionalHeavyBall

/-! ### Non-Vacuity Witness on a Curved Manifold -/

/-- Joint non-vacuity witness on the curved parabola `D(θ) = !₂[θ₀, θ₀²]` into
`EuclideanSpace ℝ (Fin 2)` with quadratic Hilbert loss `L(v) = (1 / 2) * ‖v - u‖ ^ 2`, inertial
factor `βk = 1 / 2`, and velocity `pkm = EuclideanSpace.single 0 1`: establishes `C²` smoothness,
strictly positive curvature `maximalCurvature D 0 = 2`, and both QNHB and NHB-FD error bounds with
constant step size `hk = h` and `θ^{(k)}`-evaluated generators `tangentGen D (0 + h • pkm)`. -/
theorem curved_parabola_nhb_witness (u : EuclideanSpace ℝ (Fin 2)) :
    let D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun θ ↦ WithLp.toLp 2 ![θ.ofLp 0, (θ.ofLp 0) ^ 2]
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2
    let pkm : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let βk : ℝ := 1 / 2
    ContDiff ℝ 2 D ∧ ContDiff ℝ 2 L ∧ pkm ≠ 0 ∧ maximalCurvature D 0 = 2 ∧
      (∃ r₁ : ℝ → ℝ, r₁ =o[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h * ‖pkm‖ ^ 2) ∧ ∀ h > 0,
        ‖tangentCombine (tangentGen D 0) (qnhbMomentum L D (tangentGen D 0) βk h pkm 0) -
          tangentCombine (tangentGen D 0)
            (nhbMomentum L D (tangentGen D 0) βk h 0 (0 - h • pkm) pkm)‖ ≤
          h * βk * maximalCurvature D 0 * ‖pkm‖ ^ 2 + r₁ h) ∧
      (∃ r₂ : ℝ → ℝ, r₂ =o[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h * ‖pkm‖ ^ 2) ∧ ∀ h > 0,
        ‖tangentCombine (tangentGen D (0 + h • pkm))
            (nhbFdMomentum L D (tangentGen D (0 + h • pkm)) βk h h (0 + h • pkm) 0) -
          tangentCombine (tangentGen D (0 + h • pkm))
            (nhbMomentum L D (tangentGen D (0 + h • pkm)) βk h (0 + h • pkm) 0 pkm)‖ ≤
          (h / 2) * βk * maximalCurvature D 0 * ‖pkm‖ ^ 2 + r₂ h) := by
  intro D L pkm βk
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hD_eq : D = fun θ ↦ (π θ) • v₁ + ((π θ) ^ 2) • v₂ := by
    ext θ i; fin_cases i <;> simp [D, π, v₁, v₂]
  have hD_cd : ContDiff ℝ 2 D := hD_eq ▸
    (π.contDiff.smul contDiff_const).add ((π.contDiff.pow 2).smul contDiff_const)
  have hL_cd : ContDiff ℝ 2 L := (gaussNewtonMatrix_hilbert_half_norm_sq u D 0).1
  have hpkm_norm : ‖pkm‖ = 1 := by simp [pkm]
  have hpkm_ne : pkm ≠ 0 := norm_pos_iff.mp (by rw [hpkm_norm]; exact one_pos)
  have hfD : fderiv ℝ D = fun x ↦ π.smulRight v₁ + ((2 * π x) • π).smulRight v₂ := by
    ext1 x; rw [hD_eq]
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (π y) ^ 2) ((2 * π x) • π) x := by
      refine ((π.hasFDerivAt (x := x)).mul (π.hasFDerivAt (x := x))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ sq (π y)) |>.congr_fderiv ?_
      ext y; simp [π, two_mul]; ring
    exact ((π.hasFDerivAt (x := x) |>.smul_const v₁).add (hsq.smul_const v₂)).fderiv
  have hhessD : hessianOp D 0 = ((2 : ℝ) • π).smulRight (π.smulRight v₂) := by
    rw [hessianOp_def, hfD]
    let Lquad := ((2 : ℝ) • π).smulRight (π.smulRight v₂)
    have hlin : (fun x ↦ π.smulRight v₁ + ((2 * π x) • π).smulRight v₂) =
        fun x ↦ π.smulRight v₁ + Lquad x := by
      ext x y i; simp [Lquad, ContinuousLinearMap.smulRight_apply, mul_comm, mul_left_comm]
    rw [hlin, ((Lquad.hasFDerivAt (x := 0)).const_add (π.smulRight v₁)).fderiv]
  have hnorm_hess (q : EuclideanSpace ℝ (Fin 1)) : ‖hessianOp D 0 q q‖ = 2 * ‖q‖ ^ 2 := by
    have hq_sq : ‖q‖ ^ 2 = (π q) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [π]
    rw [hhessD]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_smul, smul_eq_mul]
    rw [show (2 * π q) * π q = 2 * (π q) ^ 2 by ring, norm_smul, show ‖v₂‖ = 1 by simp [v₂],
      mul_one, Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _)), hq_sq]
  have hcurv : maximalCurvature D 0 = 2 := le_antisymm
    (by rw [maximalCurvature_def]; refine Real.sSup_le ?_ (by norm_num)
        rintro r ⟨q, hq, rfl⟩; rw [hnorm_hess, hq, one_pow, mul_one])
    (by have hle := norm_hessianOp_self_le_maximalCurvature D 0 pkm
        rwa [hnorm_hess, hpkm_norm, one_pow, mul_one, mul_one] at hle)
  have hβk : (0 : ℝ) ≤ βk := by norm_num [βk]
  obtain ⟨r₁, hr₁_o, hr₁_bd⟩ :=
    qnhb_approx_isLittleO (W := EuclideanSpace ℝ (Fin 2)) L D pkm hD_cd.contDiffAt hβk
  obtain ⟨r₂, hr₂_o, hr₂_bd⟩ :=
    nhbFd_approx_isLittleO (W := EuclideanSpace ℝ (Fin 2)) L D pkm hD_cd.contDiffAt hβk
  exact ⟨hD_cd, hL_cd, hpkm_ne, hcurv,
    ⟨r₁, hr₁_o, fun h hh ↦ hr₁_bd h hh (tangentGen D 0) h⟩,
    ⟨r₂, hr₂_o, fun h hh ↦ hr₂_bd h hh (tangentGen D (0 + h • pkm)) h⟩⟩

end Papers.arxiv_2604_15554
