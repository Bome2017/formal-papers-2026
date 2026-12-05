module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Cao, Lihua Xie, "Element-based
   Formation Control: a Unified Perspective from Continuum Mechanics", arXiv:2604.04027 (v1),
   https://arxiv.org/abs/2604.04027v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2604_04027.Calculus
public import Papers.arxiv_2604_04027.Defs
public import Papers.arxiv_2604_04027.EquilibriaAndInvariance
public import Papers.arxiv_2604_04027.GlobalConvergence

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Geometry.Euclidean.CayleyTransform
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Local Exponential Convergence for Rotation- and Similarity-Invariant Controllers

Tangent subspaces of `ℳ_TR` and `ℳ_TRS`, transverse Hessian coercivity across connected dual
simplicial graphs, Cayley nearest-point decompositions, local PL bounds, and Theorem 1(2),(4)
under standard Lean axioms.

## Main declarations

- `tangentTRSubmodule`, `tangentTRSSubmodule`, `sum_infinitesimalStrain_sq_eq_zero_iff`,
  `sum_deviatoric_infinitesimalStrain_sq_eq_zero_iff`,
  `exists_coercive_tangentTRSubmodule_orthog`, `exists_coercive_tangentTRSSubmodule_orthog`.
- `exists_local_pl_psiTR`, `exists_local_pl_psiTRS`.
- `exists_local_convergence_psiTR`, `tendsto_manifoldTR_of_mem_nhds`,
  `exists_local_convergence_psiTR_volumeWeight`, `tendsto_manifoldTR_volumeWeight_of_mem_nhds`.
- `exists_local_convergence_psiTRS`, `tendsto_manifoldTRS_of_mem_nhds`,
  `exists_local_convergence_psiTRS_volumeWeight`, `tendsto_manifoldTRS_volumeWeight_of_mem_nhds`,
  `twoTri_local_convergence_nonvacuous`.

## Source correspondence

- `main.tex` (`arXiv:2604.04027v1`), Section IV-A, Theorem 1
  Parts (2) and (4), and Appendix C-2 & C-4.

## Formalization Notes

- For `Ψ_TRS`, collapsed configurations `p_i = t` have zero energy while lying outside `ℳ_TRS`
  (`README.md#formalization-notes`); local convergence in `tendsto_manifoldTRS_of_mem_nhds`
  holds on an open neighborhood of `ℳ_TRS` where `0 < det(F_e)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_04027

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius InnerProductSpace Gradient Topology Asymptotics NNReal

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ
local notation "SO(" d ")" => specialOrthogonalGroup (Fin d) ℝ

/-! ### 1. Tangent Subspaces and Linearized Hessian Coercivity -/

section TangentCoercivity
variable {V E : Type*} {d : ℕ}

/-- Linearized rotation-translation tangent space `{u | ∃ Ω, Ωᵀ = -Ω ∧ ∃ t, u_i = Ω q_i + t}`. -/
def tangentTRSubmodule (q : V → Euc(d)) : Submodule ℝ (Config V d) where
  carrier :=
    {u | ∃ Ω : Mat(d), Ωᵀ = -Ω ∧ ∃ t : Euc(d), ∀ i, u.ofLp i = Ω.toEuclideanLin (q i) + t}
  zero_mem' := ⟨0, by simp, 0, fun _ ↦ by simp⟩
  add_mem' := fun ⟨Ω₁, h₁, t₁, e₁⟩ ⟨Ω₂, h₂, t₂, e₂⟩ ↦ ⟨Ω₁ + Ω₂, by
    rw [transpose_add, h₁, h₂, neg_add], t₁ + t₂, fun i ↦ by simp [e₁ i, e₂ i]; abel⟩
  smul_mem' := fun c _ ⟨Ω, h, t, e⟩ ↦ ⟨c • Ω, by rw [transpose_smul, h, smul_neg], c • t,
    fun i ↦ by simp [e i, smul_add]⟩

theorem tangentTRSubmodule_def (q : V → Euc(d)) : (tangentTRSubmodule q : Set (Config V d)) =
    {u | ∃ Ω : Mat(d), Ωᵀ = -Ω ∧ ∃ t : Euc(d), ∀ i, u.ofLp i = Ω.toEuclideanLin (q i) + t} := by
  rfl

@[simp, grind =] theorem mem_tangentTRSubmodule_iff {q : V → Euc(d)} {u : Config V d} :
    u ∈ tangentTRSubmodule q ↔
      ∃ Ω : Mat(d), Ωᵀ = -Ω ∧ ∃ t : Euc(d), ∀ i, u.ofLp i = Ω.toEuclideanLin (q i) + t := by
  exact Iff.rfl

/-- Linearized similarity tangent space `{u | ∃ s Ω, Ωᵀ = -Ω ∧ ∃ t, u_i = (s I + Ω) q_i + t}`. -/
def tangentTRSSubmodule (q : V → Euc(d)) : Submodule ℝ (Config V d) where
  carrier := {u | ∃ s : ℝ, ∃ Ω : Mat(d), Ωᵀ = -Ω ∧
    ∃ t : Euc(d), ∀ i, u.ofLp i = (s • (1 : Mat(d)) + Ω).toEuclideanLin (q i) + t}
  zero_mem' := ⟨0, 0, by simp, 0, fun _ ↦ by simp⟩
  add_mem' := fun ⟨s₁, Ω₁, h₁, t₁, e₁⟩ ⟨s₂, Ω₂, h₂, t₂, e₂⟩ ↦ ⟨s₁ + s₂, Ω₁ + Ω₂, by
    rw [transpose_add, h₁, h₂, neg_add], t₁ + t₂, fun i ↦ by
      have hM : (s₁ + s₂) • (1 : Mat(d)) + (Ω₁ + Ω₂) = (s₁ • 1 + Ω₁) + (s₂ • 1 + Ω₂) := by
        rw [add_smul]; abel
      simp only [PiLp.add_apply, e₁ i, e₂ i, hM, map_add, LinearMap.add_apply]; abel⟩
  smul_mem' := fun c _ ⟨s, Ω, h, t, e⟩ ↦ ⟨c * s, c • Ω, by rw [transpose_smul, h, smul_neg],
    c • t, fun i ↦ by
      rw [PiLp.smul_apply, e i, smul_add, ← LinearMap.smul_apply,
        ← map_smul Matrix.toEuclideanLin, smul_add, mul_smul]⟩

theorem tangentTRSSubmodule_def (q : V → Euc(d)) :
    (tangentTRSSubmodule q : Set (Config V d)) = {u | ∃ s : ℝ, ∃ Ω : Mat(d), Ωᵀ = -Ω ∧
      ∃ t : Euc(d), ∀ i, u.ofLp i = (s • (1 : Mat(d)) + Ω).toEuclideanLin (q i) + t} := by
  rfl

@[simp, grind =] theorem mem_tangentTRSSubmodule_iff {q : V → Euc(d)} {u : Config V d} :
    u ∈ tangentTRSSubmodule q ↔ ∃ s : ℝ, ∃ Ω : Mat(d), Ωᵀ = -Ω ∧
      ∃ t : Euc(d), ∀ i, u.ofLp i = (s • (1 : Mat(d)) + Ω).toEuclideanLin (q i) + t := by
  exact Iff.rfl

/-- Kernel characterization of the linearized `Ψ_TR` Hessian quadratic form. -/
theorem sum_infinitesimalStrain_sq_eq_zero_iff [DecidableEq V] [Fintype E] [NeZero d]
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {w : E → ℝ} (hw : ∀ e : E, 0 < w e) {u : Config V d} :
    ∑ e : E, w e * ‖Matrix.infinitesimalStrain (deformationGrad F q u.ofLp e)‖ ^ 2 = 0 ↔
      u ∈ tangentTRSubmodule q := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_nonneg (hw e).le (sq_nonneg _)]
  refine ⟨fun hsum ↦ ?_, fun ⟨Ω, hΩ, t, ht⟩ e _ ↦ by
    rw [deformationGrad_affine hq fun i _ ↦ ht i,
      Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hΩ]; simp⟩
  have hskew (e : E) : (deformationGrad F q u.ofLp e)ᵀ = -deformationGrad F q u.ofLp e := by
    have h0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (mul_eq_zero.mp (hsum e (Finset.mem_univ e))).resolve_left (hw e).ne'
    rw [Matrix.infinitesimalStrain_def, smul_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_right (h0.resolve_left (by norm_num))
  have hloc (e : E) (i : V) (hi : i ∈ range (F.verts e)) :=
    eq_deformationGrad_affine_on_elem hq u.ofLp e hi
  obtain ⟨e₀, hall⟩ := exists_global_affine_of_local_affine hconn hloc fun e₁ e₂ hadj ↦
    let ⟨_, hP, heq⟩ := exists_hyperplane_eq_of_adj hq hloc hadj
    eq_of_skewSymm_of_eq_on_hyperplane hP (hskew e₁) (hskew e₂) heq
  exact ⟨_, hskew e₀, _, hall⟩

/-- Kernel characterization of the linearized `Ψ_TRS` Hessian quadratic form for `2 ≤ d`. -/
theorem sum_deviatoric_infinitesimalStrain_sq_eq_zero_iff [DecidableEq V] [Fintype E]
    (hd : 2 ≤ d) {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) {u : Config V d} :
    ∑ e : E, w e *
      ‖Elasticity.deviatoric (Matrix.infinitesimalStrain (deformationGrad F q u.ofLp e))‖ ^ 2 = 0 ↔
      u ∈ tangentTRSSubmodule q := by
  have : NeZero d := ⟨by omega⟩; have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_nonneg (hw e).le (sq_nonneg _)]
  refine ⟨fun hsum ↦ ?_, fun ⟨s, Ω, hΩ, t, ht⟩ e _ ↦ by
    rw [deformationGrad_affine hq fun i _ ↦ ht i, Matrix.infinitesimalStrain_add,
      Matrix.infinitesimalStrain_eq_self_of_isSymm (Matrix.isSymm_one.smul s),
      Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hΩ, add_zero,
      Elasticity.deviatoric_smul, Elasticity.deviatoric_one]; simp⟩
  let s (e : E) := (Fintype.card (Fin d) : ℝ)⁻¹ *
    (Matrix.infinitesimalStrain (deformationGrad F q u.ofLp e)).trace
  let Ω (e : E) := Matrix.infinitesimalRotation (deformationGrad F q u.ofLp e)
  have hΩ (e : E) : (Ω e)ᵀ = -Ω e := Matrix.transpose_infinitesimalRotation _
  have hH (e : E) : deformationGrad F q u.ofLp e = s e • (1 : Mat(d)) + Ω e := by
    have h0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (mul_eq_zero.mp (hsum e (Finset.mem_univ e))).resolve_left (hw e).ne'
    rw [Elasticity.deviatoric_def, sub_eq_zero, smul_smul] at h0
    exact (Matrix.infinitesimalStrain_add_infinitesimalRotation _).symm.trans (by rw [h0])
  have hloc (e : E) (i : V) (hi : i ∈ range (F.verts e)) :=
    eq_deformationGrad_affine_on_elem hq u.ofLp e hi
  obtain ⟨e₀, hall⟩ := exists_global_affine_of_local_affine hconn hloc fun e₁ e₂ hadj ↦ by
    obtain ⟨_, hP, heq⟩ := exists_hyperplane_eq_of_adj hq hloc hadj
    obtain ⟨hs_eq, hΩ_eq⟩ := eq_of_smul_one_add_skewSymm_of_eq_on_hyperplane hd hP (hΩ e₁) (hΩ e₂)
      fun x hx ↦ by have h1 := heq x hx; rwa [hH e₁, hH e₂] at h1
    rw [hH e₁, hH e₂, hs_eq, hΩ_eq]
  exact ⟨s e₀, Ω e₀, hΩ e₀, _, fun i ↦ hH e₀ ▸ hall i⟩

private lemma exists_coercive_on_orthog [Fintype V] [Fintype E]
    {F : SimplicialFormation V E d} {q : V → Euc(d)} {w : E → ℝ} (hw : ∀ e : E, 0 < w e)
    (L : Mat(d) →L[ℝ] Mat(d)) (K : Submodule ℝ (Config V d))
    (hker : ∀ u, (∑ e : E, w e * ‖L (deformationGrad F q u.ofLp e)‖ ^ 2 = 0) ↔ u ∈ K) :
    ∃ μ > 0, ∀ u ∈ Kᗮ, μ * ‖u‖ ^ 2 ≤ ∑ e : E, w e * ‖L (deformationGrad F q u.ofLp e)‖ ^ 2 := by
  let Q (u : Config V d) := ∑ e : E, w e * ‖L (deformationGradCLM F q e u)‖ ^ 2
  have hQ_nn (u : Config V d) : 0 ≤ Q u := Finset.sum_nonneg fun e _ ↦ by positivity [hw e]
  by_cases hne : ∃ v ∈ Kᗮ, v ≠ 0
  · obtain ⟨v₀, hv₀K, hv₀⟩ := hne
    obtain ⟨u₀, hu₀, hmin⟩ := ((isCompact_sphere (0 : Config V d) 1).inter_right
      Kᗮ.isClosed_of_finiteDimensional).exists_isMinOn ⟨‖v₀‖⁻¹ • v₀,
        by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)], Kᗮ.smul_mem _ hv₀K⟩
      (show Continuous Q by dsimp only [Q]; fun_prop).continuousOn
    refine ⟨Q u₀, lt_of_le_of_ne (hQ_nn u₀) fun h0 ↦ ?_, fun u huK ↦ ?_⟩
    · have hu0 : u₀ = 0 := Submodule.mem_bot ℝ |>.mp <| K.inf_orthogonal_eq_bot ▸
        ⟨(hker u₀).mp (by simpa [Q, deformationGradCLM_apply] using h0.symm), hu₀.2⟩
      have h1 : ‖u₀‖ = 1 := by simpa using hu₀.1
      rw [hu0, norm_zero] at h1; norm_num at h1
    · rcases eq_or_ne u 0 with rfl | hu0
      · simpa [Q, deformationGradCLM_apply] using hQ_nn 0
      · have hsm : Q (‖u‖⁻¹ • u) = ‖u‖⁻¹ ^ 2 * Q u := by
          simp only [Q, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hmul := mul_le_mul_of_nonneg_right (hsm ▸ isMinOn_iff.mp hmin (‖u‖⁻¹ • u)
          ⟨by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)],
            Kᗮ.smul_mem _ huK⟩) (sq_nonneg ‖u‖)
        rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0), one_pow,
          one_mul] at hmul
        simpa only [Q, deformationGradCLM_apply] using hmul
  · push Not at hne; exact ⟨1, zero_lt_one, fun u huK ↦ by
      rw [hne u huK]; simpa [Q, deformationGradCLM_apply] using hQ_nn 0⟩

/-- Coercivity of the linearized `Ψ_TR` quadratic form on `(tangentTRSubmodule q)ᗮ`. -/
theorem exists_coercive_tangentTRSubmodule_orthog [Fintype V] [DecidableEq V] [Fintype E]
    [NeZero d] {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) :
    ∃ μ > 0, ∀ u ∈ (tangentTRSubmodule q)ᗮ, μ * ‖u‖ ^ 2 ≤
      ∑ e : E, w e * ‖Matrix.infinitesimalStrain (deformationGrad F q u.ofLp e)‖ ^ 2 := by
  simpa only [infinitesimalStrainCLM_apply] using
    exists_coercive_on_orthog hw (infinitesimalStrainCLM d) (tangentTRSubmodule q) fun u ↦ by
      simpa only [infinitesimalStrainCLM_apply] using
        sum_infinitesimalStrain_sq_eq_zero_iff hq hconn hw (u := u)

/-- Coercivity of the linearized `Ψ_TRS` quadratic form on `(tangentTRSSubmodule q)ᗮ`. -/
theorem exists_coercive_tangentTRSSubmodule_orthog [Fintype V] [DecidableEq V] [Fintype E]
    (hd : 2 ≤ d) {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) :
    ∃ μ > 0, ∀ u ∈ (tangentTRSSubmodule q)ᗮ, μ * ‖u‖ ^ 2 ≤ ∑ e : E, w e *
      ‖Elasticity.deviatoric (Matrix.infinitesimalStrain (deformationGrad F q u.ofLp e))‖ ^ 2 := by
  simpa only [ContinuousLinearMap.comp_apply, deviatoricCLM_apply, infinitesimalStrainCLM_apply]
    using exists_coercive_on_orthog hw ((deviatoricCLM d).comp (infinitesimalStrainCLM d))
      (tangentTRSSubmodule q) fun u ↦ by
        simpa only [ContinuousLinearMap.comp_apply, deviatoricCLM_apply,
          infinitesimalStrainCLM_apply] using
          sum_deviatoric_infinitesimalStrain_sq_eq_zero_iff hd hq hconn hw (u := u)

end TangentCoercivity

/-! ### 2. Nearest-Point Normal Decomposition and Local Polyak--Łojasiewicz Bounds -/

section LocalPL
variable {V E : Type*} {d : ℕ}

private lemma frob_norm_SO {R : Mat(d)} (hR : R ∈ SO(d)) : ‖R‖ = Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg R), ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hR).1,
    trace_one, Fintype.card_fin]

private lemma isCompact_SO : IsCompact (SO(d) : Set Mat(d)) :=
  Metric.isCompact_of_isClosed_isBounded (by
    rw [show (SO(d) : Set Mat(d)) = {R : Mat(d) | Rᵀ * R = 1 ∧ R.det = 1} from Set.ext fun _ ↦ by
      rw [SetLike.mem_coe, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']; rfl]
    exact (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d, fun _ hR ↦ (frob_norm_SO hR).le⟩)

private lemma inner_lin_left (A : Mat(d)) (x y : Euc(d)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin,
    toLpLin_apply, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma lin_mul_apply (A B : Mat(d)) (x : Euc(d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) A B]

private lemma norm_lin_orthog {Q : Mat(d)} (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (x : Euc(d)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_lin_left,
    ← lin_mul_apply, (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ]
  simp [toEuclideanLin, Matrix.toLpLin_one]

private def affineCfg (q : V → Euc(d)) (A : Mat(d)) (t : Euc(d)) : Config V d :=
  WithLp.toLp 2 fun i ↦ A.toEuclideanLin (q i) + t

private def optTrans [Fintype V] (q : V → Euc(d)) (p : Config V d) (A : Mat(d)) : Euc(d) :=
  formationCentroid p - A.toEuclideanLin (formationCentroid (WithLp.toLp 2 q))

private lemma sum_sub_optTrans [Fintype V] [Nonempty V] (q : V → Euc(d)) (p : Config V d)
    (A : Mat(d)) : ∑ i : V, (p.ofLp i - (affineCfg q A (optTrans q p A)).ofLp i) = 0 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [affineCfg, optTrans, formationCentroid_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [← map_sum A.toEuclideanLin, map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hN,
    one_smul, one_smul]; abel

private lemma norm_sub_optTrans_le [Fintype V] [Nonempty V] (q : V → Euc(d)) (p : Config V d)
    (A : Mat(d)) (t : Euc(d)) :
    ‖p - affineCfg q A (optTrans q p A)‖ ^ 2 ≤ ‖p - affineCfg q A t‖ ^ 2 := by
  set t₀ := optTrans q p A; let δ : Config V d := WithLp.toLp 2 fun _ : V ↦ t - t₀
  have horth : ⟪p - affineCfg q A t₀, δ⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, show (∑ i : V, ⟪(p - affineCfg q A t₀).ofLp i, t - t₀⟫_ℝ) =
      ⟪∑ i : V, (p.ofLp i - (affineCfg q A t₀).ofLp i), t - t₀⟫_ℝ by rw [sum_inner]; rfl,
      sum_sub_optTrans, inner_zero_left]
  rw [show p - affineCfg q A t = (p - affineCfg q A t₀) - δ from PiLp.ext fun _ ↦ by
    simp only [affineCfg, δ, PiLp.sub_apply]; abel, norm_sub_sq_real _ δ, horth]
  linarith [sq_nonneg ‖δ‖]

private lemma hasDerivAt_norm_sub_affineCfg [Fintype V] (q : V → Euc(d)) (p : Config V d)
    (t₀ : Euc(d)) {γ : ℝ → Mat(d)} {γ' : Mat(d)}
    (hγ : ∀ x : Euc(d), HasDerivAt (fun ε ↦ (γ ε).toEuclideanLin x) (γ'.toEuclideanLin x) 0) :
    HasDerivAt (fun ε : ℝ ↦ ‖p - affineCfg q (γ ε) t₀‖ ^ 2)
      (-2 * ∑ i : V, ⟪p.ofLp i - (affineCfg q (γ 0) t₀).ofLp i, γ'.toEuclideanLin (q i)⟫_ℝ) 0 := by
  rw [show (fun ε : ℝ ↦ ‖p - affineCfg q (γ ε) t₀‖ ^ 2) = fun ε ↦ ∑ i : V,
      ‖(p.ofLp i - t₀) - (γ ε).toEuclideanLin (q i)‖ ^ 2 from funext fun ε ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) <|
      congrArg norm (by simp only [affineCfg, PiLp.sub_apply]; abel)]
  refine (HasDerivAt.fun_sum fun i _ ↦ ?_).congr_deriv (Finset.mul_sum _ _ _).symm
  have hlin := (hγ (q i)).const_sub (p.ofLp i - t₀)
  refine (by simpa only [real_inner_self_eq_norm_sq] using HasDerivAt.inner ℝ hlin hlin :
    HasDerivAt (fun ε ↦ ‖(p.ofLp i - t₀) - (γ ε).toEuclideanLin (q i)‖ ^ 2) _ 0).congr_deriv ?_
  rw [show (p.ofLp i - t₀) - (γ 0).toEuclideanLin (q i) = p.ofLp i - (affineCfg q (γ 0) t₀).ofLp i
    by simp only [affineCfg]; abel, inner_neg_right, inner_neg_left,
    real_inner_comm (γ'.toEuclideanLin (q i))]; ring

private lemma cont_affine_optTrans [Fintype V] (q : V → Euc(d)) (p : Config V d) :
    Continuous (fun A : Mat(d) ↦ affineCfg q A (optTrans q p A)) :=
  let ev (v : Euc(d)) := (Matrix.toEuclideanLin.toLinearMap.flip v).toContinuousLinearMap
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (ev (q i)).continuous.add (continuous_const.sub (ev _).continuous)

private def normalPerturb [Fintype V] (q : V → Euc(d)) (p : Config V d) (s : ℝ) (R : Mat(d)) :
    Config V d := WithLp.toLp 2 fun i ↦
  s⁻¹ • Rᵀ.toEuclideanLin (p.ofLp i - (affineCfg q (s • R) (optTrans q p (s • R))).ofLp i)

private lemma norm_normalPerturb [Fintype V] (q : V → Euc(d)) (p : Config V d)
    {s : ℝ} (hs : 0 < s) {R : Mat(d)} (hR : R ∈ SO(d)) :
    ‖normalPerturb q p s R‖ = s⁻¹ * ‖p - affineCfg q (s • R) (optTrans q p (s • R))‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    have hRt : Rᵀ ∈ orthogonalGroup (Fin d) ℝ := (mem_orthogonalGroup_iff' (Fin d) ℝ).mpr
      ((mem_orthogonalGroup_iff (Fin d) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hR).1)
    simp only [normalPerturb, PiLp.norm_sq_eq_of_L2, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le), norm_lin_orthog hRt,
      mul_pow, ← Finset.mul_sum, PiLp.sub_apply]

private lemma inner_normalPerturb_skew_add_const [Fintype V] [Nonempty V] {q : V → Euc(d)}
    {p : Config V d} {s : ℝ} (hs : 0 < s) {R Ω : Mat(d)} (hΩ : Ωᵀ = -Ω) (τ : Euc(d))
    (hmin : ∀ ε : ℝ, ‖p - affineCfg q (s • R) (optTrans q p (s • R))‖ ^ 2 ≤
      ‖p - affineCfg q (s • (R * Matrix.orthCayley (ε • Ω)))
        (optTrans q p (s • (R * Matrix.orthCayley (ε • Ω))))‖ ^ 2) :
    ∑ i : V, ⟪(normalPerturb q p s R).ofLp i, Ω.toEuclideanLin (q i) + τ⟫_ℝ = 0 := by
  set t₀ := optTrans q p (s • R); set u := normalPerturb q p s R
  let γ (ε : ℝ) : Mat(d) := (s • R) * Matrix.orthCayley (ε • Ω)
  have hloc : IsLocalMin (fun ε : ℝ ↦ ‖p - affineCfg q (γ ε) t₀‖ ^ 2) 0 :=
    Filter.Eventually.of_forall fun ε ↦ by
      change ‖p - affineCfg q (γ 0) t₀‖ ^ 2 ≤ ‖p - affineCfg q (γ ε) t₀‖ ^ 2
      rw [show γ 0 = s • R by simp [γ]]
      exact (hmin ε).trans (by rw [← smul_mul_assoc]; exact norm_sub_optTrans_le q p (γ ε) t₀)
  have hderiv (x : Euc(d)) : HasDerivAt (fun ε : ℝ ↦ (γ ε).toEuclideanLin x)
      (((-2 : ℝ) • ((s • R) * Ω)).toEuclideanLin x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun ε : ℝ ↦ (1 : Mat(d)) + ε • Ω) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hinv : Tendsto (fun ε : ℝ ↦ (1 + ε • Ω)⁻¹) (𝓝 0) (𝓝 (1 : Mat(d))) := by
      simpa [Matrix.inv_def, Ring.inverse_eq_inv] using
        (((Continuous.matrix_det hc).tendsto' 0 1 (by simp)).inv₀ one_ne_zero).smul
          ((Continuous.matrix_adjugate hc).tendsto' 0 1 (by simp))
    have hm : Tendsto (fun ε : ℝ ↦ (-2 : ℝ) • (((s • R) * Ω) * (1 + ε • Ω)⁻¹)) (𝓝 0)
        (𝓝 ((-2 : ℝ) • ((s • R) * Ω))) := by
      simpa only [mul_one] using (tendsto_const_nhds.mul hinv).const_smul (-2 : ℝ)
    let hlin : Mat(d) →L[ℝ] Euc(d) :=
      (Matrix.toEuclideanLin.toLinearMap.flip x).toContinuousLinearMap
    refine ((hlin.continuous.continuousAt.tendsto.comp hm).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    have hu : IsUnit (1 + ε • Ω).det := (Matrix.isUnit_iff_isUnit_det _).mp <|
      Matrix.isUnit_one_add_of_mem_skewAdjoint <|
        Matrix.mem_skewAdjoint_matrix_iff.mpr (by rw [transpose_smul, hΩ, smul_neg])
    have h1 : Matrix.orthCayley (ε • Ω) - 1 = ((-2 * ε) • Ω) * (1 + ε • Ω)⁻¹ := by
      rw [Matrix.orthCayley_def]; conv_lhs => rhs; rw [← Matrix.mul_nonsing_inv (1 + ε • Ω) hu]
      rw [← Matrix.sub_mul]; congr 1; ext; simp; ring
    have hγ0 : γ 0 = s • R := by simp [γ]
    have hγ_diff : γ ε - s • R = ε • ((-2 : ℝ) • (((s • R) * Ω) * (1 + ε • Ω)⁻¹)) := by
      dsimp only [γ]
      rw [← mul_sub_one, h1, ← mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
      congr 1; ring
    rw [Function.comp_def, zero_add, hγ0, ← LinearMap.sub_apply, ← map_sub Matrix.toEuclideanLin,
      hγ_diff, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, inv_smul_smul₀ hε]
    rfl
  have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_norm_sub_affineCfg q p t₀ hderiv)
  rw [show γ 0 = s • R by simp [γ]] at h0
  have h0' : (4 * s ^ 2) * ∑ i : V, ⟪u.ofLp i, Ω.toEuclideanLin (q i)⟫_ℝ = 0 := by
    rw [Finset.mul_sum]; refine Eq.trans ?_ h0; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change 4 * s ^ 2 * ⟪s⁻¹ • Rᵀ.toEuclideanLin (p.ofLp i - (affineCfg q (s • R) t₀).ofLp i),
      Ω.toEuclideanLin (q i)⟫_ℝ = _
    rw [smul_mul_assoc, smul_comm (-2 : ℝ) s, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      lin_mul_apply, inner_lin_left Rᵀ, transpose_transpose]; field_simp [hs.ne']; ring
  have hsum_u : ∑ i : V, u.ofLp i = 0 := by
    change ∑ i : V, s⁻¹ • Rᵀ.toEuclideanLin (p.ofLp i - (affineCfg q (s • R) t₀).ofLp i) = 0
    rw [← Finset.smul_sum, ← map_sum Rᵀ.toEuclideanLin, sum_sub_optTrans, map_zero, smul_zero]
  simp_rw [inner_add_right]
  rw [Finset.sum_add_distrib, (mul_eq_zero.mp h0').resolve_left (by positivity),
    show ∑ i : V, ⟪u.ofLp i, τ⟫_ℝ = 0 by rw [← sum_inner, hsum_u, inner_zero_left], add_zero]

private def elemForceCLM [Fintype V] [DecidableEq V] (F : SimplicialFormation V E d)
    (q : V → Euc(d)) (e : E) : Mat(d) →L[ℝ] Config V d := LinearMap.toContinuousLinearMap
  { toFun := elemForce F q e
    map_add' := fun _ _ ↦ sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
      simp only [inner_sub_left, inner_add_left, inner_elemForce_eq, sub_self]
    map_smul' := fun _ _ ↦ sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
      simp only [RingHom.id_apply, inner_sub_left, real_inner_smul_left, inner_elemForce_eq,
        Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, sub_self] }

private lemma exists_orthog_pl_bounds [Fintype V] [DecidableEq V] [Fintype E]
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) {Ψ : Mat(d) → ℝ} {P_fn : Mat(d) → Mat(d)}
    {L : Mat(d) →L[ℝ] Mat(d)} {K : Submodule ℝ (Config V d)} (hP1 : P_fn 1 = 0)
    (hP_fd : HasFDerivAt P_fn ((2 : ℝ) • L) 1)
    (hΨ_o : (fun H : Mat(d) ↦ Ψ (1 + H) - ‖L H‖ ^ 2) =o[nhds 0] (fun H ↦ ‖H‖ ^ 2))
    (hL_proj : ∀ H : Mat(d), ⟪L H, H⟫_ℝ = ‖L H‖ ^ 2)
    (hcoerc : ∃ μ > 0, ∀ u ∈ Kᗮ,
      μ * ‖u‖ ^ 2 ≤ ∑ e : E, w e * ‖L (deformationGrad F q u.ofLp e)‖ ^ 2) :
    ∃ ρ > 0, ∃ c_PL > 0, ∃ C_hi > 0, ∀ u ∈ Kᗮ, ‖u‖ < ρ →
      (∀ e : E, 0 < (1 + deformationGrad F q u.ofLp e).det) ∧
      2 * c_PL * totalEnergy F q w Ψ (WithLp.toLp 2 q + u) ≤
        ‖controlField F q w P_fn (WithLp.toLp 2 q + u)‖ ^ 2 ∧
      ‖controlField F q w P_fn (WithLp.toLp 2 q + u)‖ ^ 2 ≤
        C_hi * totalEnergy F q w Ψ (WithLp.toLp 2 q + u) := by
  obtain ⟨μ, hμ, hμ_le⟩ := hcoerc; let q_cfg : Config V d := WithLp.toLp 2 q
  let f := controlField F q w P_fn; let V_fn := totalEnergy F q w Ψ
  let A : Config V d →L[ℝ] Config V d :=
    -∑ e : E, w e • (elemForceCLM F q e).comp (((2 : ℝ) • L).comp (deformationGradCLM F q e))
  have hf_fd : HasFDerivAt f A q_cfg := by
    rw [show f = fun x ↦ -∑ e : E, w e • elemForceCLM F q e (P_fn (deformationGradCLM F q e x))
      from funext fun x ↦ by simp [f, controlField_def, elemForceCLM, deformationGradCLM_apply]]
    refine (HasFDerivAt.fun_sum fun e _ ↦ ((elemForceCLM F q e).hasFDerivAt.comp q_cfg
      (((by rw [deformationGradCLM_apply]; exact deformationGrad_self hq e :
        deformationGradCLM F q e q_cfg = 1) ▸ hP_fd).comp q_cfg
        (deformationGradCLM F q e).hasFDerivAt)).const_smul (w e)).neg
  have hf_q : f q_cfg = 0 := by
    have h0 (e : E) : elemForce F q e 0 = 0 := map_zero (elemForceCLM F q e)
    simp [f, q_cfg, controlField_def, deformationGrad_self hq, hP1, h0]
  have hA_coerc (u : Config V d) (huK : u ∈ Kᗮ) : 2 * μ * ‖u‖ ≤ ‖A u‖ := by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hinner : ⟪-A u, u⟫_ℝ = 2 * ∑ e : E, w e * ‖L (deformationGrad F q u.ofLp e)‖ ^ 2 := by
        simp only [A, neg_apply, neg_neg, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          deformationGradCLM_apply, sum_inner, real_inner_smul_left, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by
          change w e * ⟪elemForce F q e (2 • L (deformationGrad F q u.ofLp e)), u⟫_ℝ = _
          rw [inner_elemForce_eq, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, hL_proj]
          ring
      have hcs : 2 * μ * ‖u‖ ^ 2 ≤ ‖A u‖ * ‖u‖ := by
        linarith [hμ_le u huK, hinner,
          show ⟪-A u, u⟫_ℝ ≤ ‖A u‖ * ‖u‖ by simpa only [norm_neg] using real_inner_le_norm (-A u) u]
      nlinarith [norm_pos_iff.mpr hu0]
  let Q_q (u : Config V d) := ∑ e : E, w e * ‖L (deformationGrad F q u.ofLp e)‖ ^ 2
  have hV_o : (fun u ↦ V_fn (q_cfg + u) - Q_q u) =o[nhds 0] (fun u ↦ ‖u‖ ^ 2) := by
    rw [show (fun u ↦ V_fn (q_cfg + u) - Q_q u) = ∑ e : E, fun u ↦
        w e * (Ψ (1 + deformationGradCLM F q e u) - ‖L (deformationGradCLM F q e u)‖ ^ 2) from
      funext fun u ↦ by simp only [V_fn, Q_q, q_cfg, totalEnergy_def, WithLp.ofLp_add,
        deformationGrad_add, deformationGrad_self hq, deformationGradCLM_apply,
        Finset.sum_apply, ← Finset.sum_sub_distrib, mul_sub]]
    refine Asymptotics.IsLittleO.sum fun e _ ↦ ?_
    have ht0 : Tendsto (deformationGradCLM F q e) (nhds 0) (nhds 0) := by
      simpa only [map_zero] using (deformationGradCLM F q e).continuous.tendsto 0
    exact ((hΨ_o.comp_tendsto ht0).trans_isBigO
      ((((deformationGradCLM F q e).isBigO_id (nhds 0)).norm_norm).pow 2)).const_mul_left (w e)
  have hdet_ev :
      ∀ᶠ u : Config V d in nhds 0, ∀ e : E, 0 < (1 + deformationGrad F q u.ofLp e).det := by
    rw [eventually_all]; intro e
    have hc : Continuous (fun u : Config V d ↦ (1 + deformationGradCLM F q e u).det) :=
      Continuous.matrix_det (continuous_const.add (deformationGradCLM F q e).continuous)
    have h0 : 0 < (1 + deformationGrad F q (0 : Config V d).ofLp e).det := by
      rw [← deformationGradCLM_apply, map_zero, add_zero, det_one]; norm_num
    have hc' : Continuous (fun u : Config V d ↦ (1 + deformationGrad F q u.ofLp e).det) := by
      simpa only [deformationGradCLM_apply] using hc
    exact (isOpen_lt continuous_const hc').mem_nhds h0
  have hf_o : (fun u ↦ f (q_cfg + u) - A u) =o[nhds 0] (fun u ↦ u) := by
    simpa [hf_q] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hf_fd
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hdet_ev.and ((hf_o.def hμ).and (hV_o.def (half_pos hμ))))
  choose C_e _ hCe_le using fun e : E ↦
    (L.comp (deformationGradCLM F q e)).isBoundedLinearMap.bound
  let M_Q := ∑ e : E, w e * (C_e e) ^ 2
  have hMQ_nn : 0 ≤ M_Q := Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e).le (sq_nonneg _)
  obtain ⟨M_A, _, hMA_le⟩ := A.isBoundedLinearMap.bound
  refine ⟨ρ, hρ, μ ^ 2 / (2 * (M_Q + μ / 2)), div_pos (sq_pos_of_pos hμ) (by positivity),
    (M_A + μ) ^ 2 / (μ / 2), div_pos (sq_pos_of_pos (by positivity)) (half_pos hμ),
    fun u huK hu_lt ↦ ?_⟩
  obtain ⟨hdet, hf_err, hV_err⟩ := hball u (by simpa using hu_lt)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖u‖)] at hV_err
  have hQ_up : Q_q u ≤ M_Q * ‖u‖ ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← deformationGradCLM_apply, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCe_le e u) 2) (hw e).le
  have hV_lo : (μ / 2) * ‖u‖ ^ 2 ≤ V_fn (q_cfg + u) := by
    linarith [hμ_le u huK, (abs_le.mp hV_err).1]
  have hV_hi : V_fn (q_cfg + u) ≤ (M_Q + μ / 2) * ‖u‖ ^ 2 := by
    linarith [hQ_up, (abs_le.mp hV_err).2]
  have hf_lo : μ * ‖u‖ ≤ ‖f (q_cfg + u)‖ := by
    have := norm_sub_le (f (q_cfg + u)) (f (q_cfg + u) - A u)
    rw [sub_sub_cancel] at this; linarith [hA_coerc u huK]
  have hf_hi : ‖f (q_cfg + u)‖ ≤ (M_A + μ) * ‖u‖ := by
    have := norm_add_le (A u) (f (q_cfg + u) - A u)
    rw [add_sub_cancel] at this; linarith [hMA_le u]
  refine ⟨hdet, ?_, ?_⟩
  · have hle :=
      mul_le_mul_of_nonneg_left hV_hi (by positivity : 0 ≤ 2 * (μ ^ 2 / (2 * (M_Q + μ / 2))))
    rw [← mul_assoc, show 2 * (μ ^ 2 / (2 * (M_Q + μ / 2))) * (M_Q + μ / 2) = μ ^ 2 by
      field_simp [show M_Q + μ / 2 ≠ 0 by linarith], ← mul_pow] at hle
    exact hle.trans (pow_le_pow_left₀ (by positivity) hf_lo 2)
  · have hle : ‖f (q_cfg + u)‖ ^ 2 ≤ ((M_A + μ) ^ 2 / (μ / 2)) * ((μ / 2) * ‖u‖ ^ 2) := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hf_hi 2
      rwa [mul_pow, ← div_mul_cancel₀ ((M_A + μ) ^ 2) (half_pos hμ).ne', mul_assoc] at hp
    exact hle.trans (mul_le_mul_of_nonneg_left hV_lo (by positivity))

private lemma pl_at_normalPerturb [Fintype V] [DecidableEq V] [Fintype E]
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    {w : E → ℝ} {Ψ : Mat(d) → ℝ} {P_fn : Mat(d) → Mat(d)} {c_PL C_hi s : ℝ} (hs : 0 < s)
    {R : Mat(d)} (hR : R ∈ SO(d)) {p : Config V d}
    (hu_pl : (∀ e : E, 0 < (1 + deformationGrad F q (normalPerturb q p s R).ofLp e).det) ∧
      2 * c_PL * totalEnergy F q w Ψ (WithLp.toLp 2 q + normalPerturb q p s R) ≤
        ‖controlField F q w P_fn (WithLp.toLp 2 q + normalPerturb q p s R)‖ ^ 2 ∧
      ‖controlField F q w P_fn (WithLp.toLp 2 q + normalPerturb q p s R)‖ ^ 2 ≤
        C_hi * totalEnergy F q w Ψ (WithLp.toLp 2 q + normalPerturb q p s R))
    (hΨ_cov : ∀ M : Mat(d), Ψ ((s • R) * M) = s ^ 2 * Ψ M)
    (hP_cov : ∀ M : Mat(d), 0 < M.det → P_fn ((s • R) * M) = (s • R) * P_fn M) :
    (∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) ∧
      2 * c_PL * totalEnergy F q w Ψ p ≤ ‖controlField F q w P_fn p‖ ^ 2 ∧
      ‖controlField F q w P_fn p‖ ^ 2 ≤ C_hi * totalEnergy F q w Ψ p := by
  set p' := WithLp.toLp 2 q + normalPerturb q p s R; obtain ⟨hdet_u, _, _⟩ := hu_pl
  have hp_eq (i : V) : p.ofLp i = (s • R).toEuclideanLin (p'.ofLp i) + optTrans q p (s • R) := by
    have hRRt := (mem_orthogonalGroup_iff (Fin d) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hR).1
    have h1 : (s • R).toEuclideanLin ((normalPerturb q p s R).ofLp i) =
        p.ofLp i - (affineCfg q (s • R) (optTrans q p (s • R))).ofLp i := by
      change (s • R).toEuclideanLin (s⁻¹ • Rᵀ.toEuclideanLin
        (p.ofLp i - (affineCfg q (s • R) (optTrans q p (s • R))).ofLp i)) = _
      rw [LinearMap.map_smul ((s • R).toEuclideanLin), map_smul Matrix.toEuclideanLin,
        LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, ← lin_mul_apply, hRRt]
      simp [toEuclideanLin, Matrix.toLpLin_one]
    simp only [p', PiLp.add_apply, WithLp.ofLp_toLp, map_add, h1, affineCfg]; abel
  have hp'_F (e : E) : deformationGrad F q p'.ofLp e =
      1 + deformationGrad F q (normalPerturb q p s R).ofLp e := by
    rw [WithLp.ofLp_add, WithLp.ofLp_toLp, deformationGrad_add, deformationGrad_self hq]
  have hp_F (e : E) : deformationGrad F q p.ofLp e = (s • R) * deformationGrad F q p'.ofLp e := by
    rw [funext hp_eq, deformationGrad_left_mul]
  have hcf_i (i : V) : (controlField F q w P_fn p).ofLp i =
      (s • R).toEuclideanLin ((controlField F q w P_fn p').ofLp i) := by
    refine Eq.trans ?_ (localAgentControl_eq_of_covariant F q w P_fn (fun _ ↦ s • R) p' i fun e ↦
      hP_cov _ (by rw [hp'_F e]; exact hdet_u e))
    rw [controlField_def, localAgentControl_def, show (-(∑ e : E, w e • elemForce F q e
        (P_fn (deformationGrad F q p.ofLp e)))).ofLp i = -∑ e : E, w e • (elemForce F q e
        (P_fn (deformationGrad F q p.ofLp e))).ofLp i by ext; simp [Finset.sum_apply]]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ by rw [localDeformationGrad_eq, hp_F e]
  have hV_eq : totalEnergy F q w Ψ p = s ^ 2 * totalEnergy F q w Ψ p' := by
    simp only [totalEnergy_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hp_F e, hΨ_cov]; ring
  have hf_eq : ‖controlField F q w P_fn p‖ ^ 2 = s ^ 2 * ‖controlField F q w P_fn p'‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, hcf_i, map_smul, LinearMap.smul_apply, norm_smul,
      Real.norm_of_nonneg hs.le, norm_lin_orthog (mem_specialOrthogonalGroup_iff.mp hR).1,
      mul_pow, ← Finset.mul_sum]
  refine ⟨fun e ↦ ?_, by rw [hV_eq, hf_eq]; exact ⟨by nlinarith [sq_pos_of_pos hs],
    by nlinarith [sq_pos_of_pos hs]⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | _
  · simp
  · rw [hp_F e, hp'_F e, det_mul, det_smul, Fintype.card_fin,
      (mem_specialOrthogonalGroup_iff.mp hR).2, mul_one]; exact mul_pos (pow_pos hs d) (hdet_u e)

private lemma inner_symm_skew_zero {S A : Mat(d)} (hS : S.IsSymm) (hA : Aᵀ = -A) :
    ⟪S, A⟫_ℝ = 0 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, hS.eq]
  have h : (S * A).trace = -(S * A).trace := (trace_transpose (S * A)).symm.trans
    (by rw [transpose_mul, hA, hS.eq, neg_mul, trace_neg, trace_mul_comm])
  linarith

/-- Local orientation preservation and two-sided Polyak--Łojasiewicz bounds around any
`pStar ∈ manifoldTR q`. -/
theorem exists_local_pl_psiTR [Fintype V] [DecidableEq V] [Fintype E] [NeZero d]
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {w : E → ℝ} (hw : ∀ e : E, 0 < w e)
    {pStar : Config V d} (hpStar : pStar ∈ manifoldTR q) :
    ∃ r > 0, ∃ c_PL > 0, ∃ C_hi > 0,
      (∀ p ∈ Metric.ball pStar r, ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) ∧
      ∀ p ∈ Metric.ball pStar r,
        2 * c_PL * totalEnergy F q w psiTR p ≤ ‖controlField F q w stressTR p‖ ^ 2 ∧
        ‖controlField F q w stressTR p‖ ^ 2 ≤ C_hi * totalEnergy F q w psiTR p := by
  obtain ⟨e₀⟩ := (dualGraphConnected_iff.mp hconn).nonempty; have : Nonempty V := ⟨F.verts e₀ 0⟩
  have hL_proj (H : Mat(d)) :
      ⟪infinitesimalStrainCLM d H, H⟫_ℝ = ‖infinitesimalStrainCLM d H‖ ^ 2 := by
    rw [infinitesimalStrainCLM_apply]
    conv_lhs => rhs; rw [← Matrix.infinitesimalStrain_add_infinitesimalRotation H]
    rw [inner_add_right, inner_symm_skew_zero (Matrix.isSymm_infinitesimalStrain H)
      (Matrix.transpose_infinitesimalRotation H), add_zero, real_inner_self_eq_norm_sq]
  obtain ⟨ρ, hρ, c_PL, hc_PL, C_hi, hC_hi, horth_pl⟩ := exists_orthog_pl_bounds hq hw
    stressTR_one hasFDerivAt_stressTR_one (by simpa only [infinitesimalStrainCLM_apply] using
      psiTR_one_add_sub_infinitesimalStrain_isLittleO) hL_proj
    (by simpa only [infinitesimalStrainCLM_apply] using
      exists_coercive_tangentTRSubmodule_orthog hq hconn hw)
  obtain ⟨RStar, hRStar, tStar, hpStar_eq⟩ := mem_manifoldTR_iff.mp hpStar
  suffices h : ∀ p ∈ Metric.ball pStar ρ, (∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) ∧
      2 * c_PL * totalEnergy F q w psiTR p ≤ ‖controlField F q w stressTR p‖ ^ 2 ∧
      ‖controlField F q w stressTR p‖ ^ 2 ≤ C_hi * totalEnergy F q w psiTR p from
    ⟨ρ, hρ, c_PL, hc_PL, C_hi, hC_hi, fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩
  intro p hp
  obtain ⟨R, hR, hR_min⟩ := isCompact_SO.exists_isMinOn ⟨1, (SO(d)).one_mem⟩
    (((continuous_const.sub (cont_affine_optTrans q p)).norm).pow 2).continuousOn
  have hu_le : ‖normalPerturb q p 1 R‖ ≤ ‖p - pStar‖ := by
    rw [norm_normalPerturb q p zero_lt_one hR, inv_one, one_mul, one_smul]
    exact le_of_sq_le_sq ((isMinOn_iff.mp hR_min RStar hRStar).trans
      ((PiLp.ext hpStar_eq : pStar = affineCfg q RStar tStar) ▸
        norm_sub_optTrans_le q p RStar tStar)) (norm_nonneg _)
  have hu_orth : normalPerturb q p 1 R ∈ (tangentTRSubmodule q)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro v ⟨Ω, hΩ, τ, hv⟩
    rw [real_inner_comm, PiLp.inner_apply, show (∑ i : V, ⟪_, v.ofLp i⟫_ℝ) =
      ∑ i : V, ⟪_, Ω.toEuclideanLin (q i) + τ⟫_ℝ from Finset.sum_congr rfl fun i _ ↦ by rw [hv i]]
    exact inner_normalPerturb_skew_add_const zero_lt_one hΩ τ fun ε ↦ by
      simp only [one_smul]; exact isMinOn_iff.mp hR_min _ <| Submonoid.mul_mem _ hR <|
        Matrix.orthCayley_mem_specialOrthogonalGroup <|
          Matrix.mem_skewAdjoint_matrix_iff.mpr (by rw [transpose_smul, hΩ, smul_neg])
  exact pl_at_normalPerturb hq zero_lt_one hR
    (horth_pl _ hu_orth (hu_le.trans_lt (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hp)))
    (fun M ↦ by simp [psiTR_mul_left_of_mem_specialOrthogonalGroup hR])
    (fun M hM ↦ by simp [stressTR_mul_left_of_det_pos hR hM])

/-- Local orientation preservation and two-sided Polyak--Łojasiewicz bounds around any
`pStar ∈ manifoldTRS q` when `2 ≤ d`. -/
theorem exists_local_pl_psiTRS [Fintype V] [DecidableEq V] [Fintype E] (hd : 2 ≤ d)
    {F : SimplicialFormation V E d} {q : V → Euc(d)} (hq : NonDegenerateReference F q)
    (hconn : DualGraphConnected F) {w : E → ℝ} (hw : ∀ e : E, 0 < w e)
    {pStar : Config V d} (hpStar : pStar ∈ manifoldTRS q) :
    ∃ r > 0, ∃ c_PL > 0, ∃ C_hi > 0,
      (∀ p ∈ Metric.ball pStar r, ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) ∧
      ∀ p ∈ Metric.ball pStar r,
        2 * c_PL * totalEnergy F q w psiTRS p ≤ ‖controlField F q w stressTRS p‖ ^ 2 ∧
        ‖controlField F q w stressTRS p‖ ^ 2 ≤ C_hi * totalEnergy F q w psiTRS p := by
  have : NeZero d := ⟨by omega⟩; have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨e₀⟩ := (dualGraphConnected_iff.mp hconn).nonempty; have : Nonempty V := ⟨F.verts e₀ 0⟩
  let L_TRS := (deviatoricCLM d).comp (infinitesimalStrainCLM d)
  have hL_proj (H : Mat(d)) : ⟪L_TRS H, H⟫_ℝ = ‖L_TRS H‖ ^ 2 := by
    simp only [L_TRS, ContinuousLinearMap.comp_apply, deviatoricCLM_apply,
      infinitesimalStrainCLM_apply]
    conv_lhs => rhs; rw [← Matrix.infinitesimalStrain_add_infinitesimalRotation H]
    rw [inner_add_right, inner_symm_skew_zero
      (Elasticity.isSymm_deviatoric (Matrix.isSymm_infinitesimalStrain H))
      (Matrix.transpose_infinitesimalRotation H), add_zero,
      Elasticity.frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq]
  obtain ⟨ρ, hρ, c_PL, hc_PL, C_hi, hC_hi, horth_pl⟩ := exists_orthog_pl_bounds hq hw
    stressTRS_one hasFDerivAt_stressTRS_one
    (by simpa only [L_TRS, ContinuousLinearMap.comp_apply, deviatoricCLM_apply,
      infinitesimalStrainCLM_apply] using
      psiTRS_one_add_sub_deviatoric_infinitesimalStrain_isLittleO)
    hL_proj (by simpa only [L_TRS, ContinuousLinearMap.comp_apply, deviatoricCLM_apply,
      infinitesimalStrainCLM_apply] using exists_coercive_tangentTRSSubmodule_orthog hd hq hconn hw)
  obtain ⟨sStar, hsStar, RStar, hRStar, tStar, hpStar_eq⟩ := mem_manifoldTRS_iff.mp hpStar
  obtain ⟨M₀, hM₀_pos, hM₀_le⟩ := (deformationGradCLM F q e₀).isBoundedLinearMap.bound
  have hsqrt_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let r₁ := (sStar * Real.sqrt d) / (4 * M₀); let r := min ((sStar / 2) * ρ) r₁
  suffices h : ∀ p ∈ Metric.ball pStar r, (∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) ∧
      2 * c_PL * totalEnergy F q w psiTRS p ≤ ‖controlField F q w stressTRS p‖ ^ 2 ∧
      ‖controlField F q w stressTRS p‖ ^ 2 ≤ C_hi * totalEnergy F q w psiTRS p from
    ⟨r, lt_min (mul_pos (half_pos hsStar) hρ)
      (div_pos (mul_pos hsStar hsqrt_d) (by positivity)), c_PL, hc_PL, C_hi, hC_hi,
      fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩
  intro p hp
  have hp_norm : ‖p - pStar‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hp
  let K_set : Set (ℝ × Mat(d)) := Icc (sStar / 2) (3 * sStar / 2) ×ˢ (SO(d) : Set Mat(d))
  have hK_mem : (sStar, RStar) ∈ K_set := ⟨⟨by linarith, by linarith⟩, hRStar⟩
  obtain ⟨⟨s, R⟩, ⟨hs_Icc, hR⟩, hSR_min⟩ := (isCompact_Icc.prod isCompact_SO).exists_isMinOn
    ⟨_, hK_mem⟩ ((((continuous_const.sub ((cont_affine_optTrans q p).comp
      (continuous_fst.smul continuous_snd))).norm).pow 2)).continuousOn
  have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hsStar) hs_Icc.1
  set t₀ := optTrans q p (s • R); set pHat := affineCfg q (s • R) t₀
  have hdist_le : ‖p - pHat‖ ≤ ‖p - pStar‖ := le_of_sq_le_sq
    ((isMinOn_iff.mp hSR_min (sStar, RStar) hK_mem).trans
      ((PiLp.ext hpStar_eq : pStar = affineCfg q (sStar • RStar) tStar) ▸
        norm_sub_optTrans_le q p (sStar • RStar) tStar)) (norm_nonneg _)
  have hs_Ioo : s ∈ Ioo (sStar / 2) (3 * sStar / 2) := by
    have hn_hat : ‖deformationGradCLM F q e₀ pHat‖ = s * Real.sqrt d := by
      rw [deformationGradCLM_apply, deformationGrad_affine hq (p := pHat.ofLp) (A := s • R)
        (t := t₀) (fun _ _ ↦ rfl), norm_smul, Real.norm_of_nonneg hs_pos.le, frob_norm_SO hR]
    have hn_star : ‖deformationGradCLM F q e₀ pStar‖ = sStar * Real.sqrt d := by
      rw [deformationGradCLM_apply, deformationGrad_affine hq (p := pStar.ofLp)
        (A := sStar • RStar) (t := tStar) (fun i _ ↦ hpStar_eq i),
        norm_smul, Real.norm_of_nonneg hsStar.le, frob_norm_SO hRStar]
    have htri := norm_sub_le (p - pStar) (p - pHat); rw [sub_sub_sub_cancel_left] at htri
    have habs_mul : |s - sStar| * Real.sqrt d < (sStar / 2) * Real.sqrt d := calc
      |s - sStar| * Real.sqrt d =
          |‖deformationGradCLM F q e₀ pHat‖ - ‖deformationGradCLM F q e₀ pStar‖| := by
            rw [hn_hat, hn_star, ← sub_mul, abs_mul, abs_of_pos hsqrt_d]
      _ ≤ ‖deformationGradCLM F q e₀ (pHat - pStar)‖ := by
            rw [map_sub]; exact abs_norm_sub_norm_le _ _
      _ ≤ M₀ * ‖pHat - pStar‖ := hM₀_le _
      _ < 2 * M₀ * r₁ := by nlinarith [lt_of_lt_of_le hp_norm (min_le_right _ _)]
      _ = (sStar / 2) * Real.sqrt d := by dsimp [r₁]; field_simp [hM₀_pos.ne']; ring
    have habs := abs_lt.mp (lt_of_mul_lt_mul_right habs_mul hsqrt_d.le)
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  set u := normalPerturb q p s R
  have hu_lt : ‖u‖ < ρ := calc
    ‖u‖ = s⁻¹ * ‖p - pHat‖ := norm_normalPerturb q p hs_pos hR
    _ ≤ (sStar / 2)⁻¹ * ‖p - pStar‖ := mul_le_mul (inv_anti₀ (half_pos hsStar) hs_Ioo.1.le)
        hdist_le (norm_nonneg _) (by positivity)
    _ < ρ := by
        simpa only [inv_mul_cancel_left₀ (half_pos hsStar).ne' ρ] using
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hp_norm (min_le_left _ _))
            (inv_pos.mpr (half_pos hsStar))
  have hu_orth : u ∈ (tangentTRSSubmodule q)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro v ⟨σ, Ω, hΩ, τ, hv⟩
    have hΩτ : ∑ i : V, ⟪u.ofLp i, Ω.toEuclideanLin (q i) + τ⟫_ℝ = 0 :=
      inner_normalPerturb_skew_add_const hs_pos hΩ τ fun ε ↦
        isMinOn_iff.mp hSR_min (s, R * Matrix.orthCayley (ε • Ω))
          ⟨hs_Icc, Submonoid.mul_mem _ hR <| Matrix.orthCayley_mem_specialOrthogonalGroup <|
            Matrix.mem_skewAdjoint_matrix_iff.mpr (by rw [transpose_smul, hΩ, smul_neg])⟩
    have hσ_orth : ∑ i : V, ⟪u.ofLp i, q i⟫_ℝ = 0 := by
      let γs (ε : ℝ) : Mat(d) := (s + ε) • R
      have hmin_s : IsLocalMin (fun ε : ℝ ↦ ‖p - affineCfg q (γs ε) t₀‖ ^ 2) 0 := by
        filter_upwards [(isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds
          (by simpa using hs_Ioo)] with ε hε
        rw [show γs 0 = s • R by simp [γs]]
        exact (isMinOn_iff.mp hSR_min (s + ε, R) ⟨Ioo_subset_Icc_self hε, hR⟩).trans
          (norm_sub_optTrans_le q p (γs ε) t₀)
      have h0 := hmin_s.hasDerivAt_eq_zero <| hasDerivAt_norm_sub_affineCfg q p t₀ fun x ↦ by
        simpa [γs, map_smul, one_smul] using ((hasDerivAt_id (0 : ℝ)).const_add s).smul_const
          (R.toEuclideanLin x)
      rw [show γs 0 = s • R by simp [γs]] at h0
      have h0' : (-2 * s) * ∑ i : V, ⟪u.ofLp i, q i⟫_ℝ = 0 := by
        rw [Finset.mul_sum]; refine Eq.trans ?_ h0; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (-2 * s) * ⟪s⁻¹ • Rᵀ.toEuclideanLin (p.ofLp i - pHat.ofLp i), q i⟫_ℝ = _
        rw [real_inner_smul_left, ← mul_assoc, mul_assoc (-2 : ℝ) s s⁻¹,
          mul_inv_cancel₀ hs_pos.ne', mul_one, inner_lin_left, transpose_transpose]
      exact (mul_eq_zero.mp h0').resolve_left (by linarith)
    rw [real_inner_comm, PiLp.inner_apply, show (∑ i : V, ⟪u.ofLp i, v.ofLp i⟫_ℝ) =
        σ * (∑ i : V, ⟪u.ofLp i, q i⟫_ℝ) + ∑ i : V, ⟪u.ofLp i, Ω.toEuclideanLin (q i) + τ⟫_ℝ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hv i, map_add, LinearMap.add_apply, add_assoc, map_smul, LinearMap.smul_apply,
        toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_add_right, real_inner_smul_right],
      hσ_orth, hΩτ]; ring
  exact pl_at_normalPerturb hq hs_pos hR (horth_pl u hu_orth hu_lt)
    (fun M ↦ by rw [smul_mul_assoc, psiTRS_smul_of_pos hs_pos,
      psiTRS_mul_left_of_mem_specialOrthogonalGroup hR])
    (fun M hM ↦ by
      have hRM : 0 < (R * M).det := by
        rw [det_mul, (mem_specialOrthogonalGroup_iff.mp hR).2, one_mul]; exact hM
      rw [smul_mul_assoc, stressTRS_smul_of_pos_of_det_pos hs_pos hRM,
        stressTRS_mul_left_of_det_pos hR hM, smul_mul_assoc])

end LocalPL

/-! ### 3. Local Polyak--Łojasiewicz Gradient-Flow Engine -/

section PLGradientFlow

private lemma pl_decay_arclength {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {pStar : H} {r c C_hi : ℝ} (hc : 0 < c) (hC_hi : 0 < C_hi)
    {V_fn : H → ℝ} {f : H → H} (hV_nn : ∀ x ∈ Metric.ball pStar r, 0 ≤ V_fn x)
    (hgrad : ∀ x ∈ Metric.ball pStar r, HasGradientAt V_fn (-f x) x ∧
      2 * c * V_fn x ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ C_hi * V_fn x)
    {p : ℝ → H} {T : ℝ} (hp_in : ∀ t ∈ Icc 0 T, p t ∈ Metric.ball pStar r)
    (hp_d : ∀ t ∈ Icc 0 T, HasDerivAt p (f (p t)) t) :
    (∀ t ∈ Icc 0 T, V_fn (p t) ≤ V_fn (p 0) * Real.exp (-2 * c * t)) ∧
      ∀ s ∈ Icc 0 T, ‖p T - p s‖ ≤ (2 / Real.sqrt c) * Real.sqrt (V_fn (p s)) := by
  have hVp (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun τ ↦ V_fn (p τ)) (-‖f (p t)‖ ^ 2) t :=
    ((hgrad (p t) (hp_in t ht)).1.hasFDerivAt.comp_hasDerivAt t
      (hp_d t ht)).congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])
  refine ⟨fun t ht ↦ by
    simpa only [sub_zero, neg_mul] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun τ ↦ V_fn (p τ)) (V' := fun τ ↦ -‖f (p τ)‖ ^ 2) (a := 0) (b := T) (lam := 2 * c)
      (fun τ hτ ↦ (hVp τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hVp τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt)
      (fun τ hτ ↦ by linarith [(hgrad (p τ) (hp_in τ ⟨hτ.1, hτ.2.le⟩)).2.1]) ht, fun s hs ↦ ?_⟩
  have hsqrt_c : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have heps (ε : ℝ) (hε : 0 < ε) : ‖p T - p s‖ ≤
      (2 / Real.sqrt c) * Real.sqrt (V_fn (p s) + ε ^ 2) + Real.sqrt C_hi * ε * (T - s) := by
    let W (τ : ℝ) := Real.sqrt (V_fn (p τ) + ε ^ 2)
    have hW_pos (τ : ℝ) (hτ : τ ∈ Icc 0 T) : 0 < V_fn (p τ) + ε ^ 2 :=
      add_pos_of_nonneg_of_pos (hV_nn (p τ) (hp_in τ hτ)) (sq_pos_of_pos hε)
    let g (τ : ℝ) := -(2 / Real.sqrt c) * (W τ - W s) + Real.sqrt C_hi * ε * (τ - s)
    let g' (τ : ℝ) := ‖f (p τ)‖ ^ 2 / (Real.sqrt c * W τ) + Real.sqrt C_hi * ε
    have hg_d (τ : ℝ) (hτ : τ ∈ Icc s T) : HasDerivAt g (g' τ) τ := by
      have hτ0 : τ ∈ Icc 0 T := ⟨hs.1.trans hτ.1, hτ.2⟩
      refine ((((((hVp τ hτ0).add_const (ε ^ 2)).sqrt (hW_pos τ hτ0).ne').sub_const
        (W s)).const_mul (-(2 / Real.sqrt c))).add
        (((hasDerivAt_id τ).sub_const s).const_mul (Real.sqrt C_hi * ε))).congr_deriv ?_
      have hWsqrt : 0 < W τ := Real.sqrt_pos.mpr (hW_pos τ hτ0)
      dsimp only [g', W]; field_simp [hsqrt_c.ne', hWsqrt.ne']
    have hf_le (τ : ℝ) (hτ : τ ∈ Icc s T) : ‖f (p τ)‖ ≤ g' τ := by
      have hτ0 : τ ∈ Icc 0 T := ⟨hs.1.trans hτ.1, hτ.2⟩
      have hWsqrt : 0 < W τ := Real.sqrt_pos.mpr (hW_pos τ hτ0)
      by_cases hlg : ε ^ 2 ≤ V_fn (p τ)
      · have h1 : Real.sqrt c * W τ ≤ ‖f (p τ)‖ := le_of_sq_le_sq
          (by rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (hW_pos τ hτ0).le]
              nlinarith [(hgrad (p τ) (hp_in τ hτ0)).2.1]) (norm_nonneg _)
        have h2 : ‖f (p τ)‖ ≤ ‖f (p τ)‖ ^ 2 / (Real.sqrt c * W τ) := by
          rw [le_div_iff₀ (mul_pos hsqrt_c hWsqrt), sq ‖f (p τ)‖]
          exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        dsimp only [g']; linarith [mul_nonneg (Real.sqrt_nonneg C_hi) hε.le]
      · have h1 : ‖f (p τ)‖ ≤ Real.sqrt C_hi * ε := le_of_sq_le_sq
          (by rw [mul_pow, Real.sq_sqrt hC_hi.le]
              nlinarith [(hgrad (p τ) (hp_in τ hτ0)).2.2, not_le.mp hlg]) (by positivity)
        dsimp only [g']; linarith [div_nonneg (sq_nonneg ‖f (p τ)‖) (mul_pos hsqrt_c hWsqrt).le]
    have hDT : ‖p T - p s‖ - g T ≤ 0 := by
      simpa [g] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        (fun τ hτ ↦ ((((hp_d τ ⟨hs.1.trans hτ.1, hτ.2⟩).continuousAt.sub
          continuousAt_const).norm).sub (hg_d τ hτ).continuousAt).continuousWithinAt)
        (fun τ hτ ↦ (ODE.hasDerivWithinAt_norm
          (((hp_d τ ⟨hs.1.trans hτ.1, hτ.2.le⟩).sub_const (p s)).hasDerivWithinAt)).sub
          (hg_d τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt)
        (fun τ hτ ↦ by simp only [neg_zero, zero_mul]; linarith [
          NormedSpace.normTangentPos_le_norm (p τ - p s) (f (p τ)), hf_le τ ⟨hτ.1, hτ.2.le⟩])
        ⟨hs.2, le_rfl⟩
    dsimp only [g, W] at hDT
    nlinarith [div_pos zero_lt_two hsqrt_c, Real.sqrt_nonneg (V_fn (p T) + ε ^ 2)]
  have hcont : Continuous (fun ε : ℝ ↦ (2 / Real.sqrt c) * Real.sqrt (V_fn (p s) + ε ^ 2) +
      Real.sqrt C_hi * ε * (T - s)) := by fun_prop
  have htend : Tendsto (fun ε : ℝ ↦ (2 / Real.sqrt c) * Real.sqrt (V_fn (p s) + ε ^ 2) +
      Real.sqrt C_hi * ε * (T - s)) (𝓝[>] 0) (𝓝 ((2 / Real.sqrt c) * Real.sqrt (V_fn (p s)))) :=
    by simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall heps)

private lemma exists_lipschitz_cutoff_extension {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] {pStar : H} {r : ℝ} (hr : 0 < r) {f : H → H}
    (hf : ContDiffOn ℝ 1 f (Metric.ball pStar r)) :
    ∃ (g : H → H) (K : ℝ≥0), LipschitzWith K g ∧
      ∀ x ∈ Metric.closedBall pStar (r / 2), g x = f x := by
  let φ (x : H) := 3 - (4 / r) * ‖x - pStar‖; let χ (x : H) := max 0 (min 1 (φ x))
  let B' := Metric.closedBall pStar (3 * r / 4)
  have hχ1 (x : H) (hx : x ∈ Metric.closedBall pStar (r / 2)) : χ x = 1 := by
    have h1 : 1 ≤ φ x := by
      have := mul_le_mul_of_nonneg_left (show ‖x - pStar‖ ≤ r / 2 by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx) (by positivity : 0 ≤ 4 / r)
      rw [show (4 / r) * (r / 2) = 2 by field_simp [hr.ne']; ring] at this
      dsimp only [φ]; linarith
    simp [χ, min_eq_left h1]
  have hχ0 (x : H) (hx : x ∉ B') : χ x = 0 := by
    have h0 : φ x ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (show 3 * r / 4 ≤ ‖x - pStar‖ from le_of_lt (by
        simpa [B', Metric.mem_closedBall, dist_eq_norm] using hx)) (by positivity : 0 ≤ 4 / r)
      rw [show (4 / r) * (3 * r / 4) = 3 by field_simp [hr.ne']] at this
      dsimp only [φ]; linarith
    simp [χ, min_eq_right (h0.trans zero_le_one), max_eq_left h0]
  have hχ_lip (x y : H) : |χ x - χ y| ≤ (4 / r) * ‖x - y‖ := by
    refine (show |χ x - χ y| ≤ |φ x - φ y| by simpa [Real.dist_eq] using
      ((LipschitzWith.id.const_min (1 : ℝ)).const_max 0).dist_le_mul _ _).trans ?_
    rw [show φ x - φ y = -(4 / r) * (‖x - pStar‖ - ‖y - pStar‖) by dsimp only [φ]; ring,
      abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - pStar) (y - pStar))
      (by positivity)
  have hB' : B' ⊆ Metric.ball pStar r := fun x hx ↦ by
    rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith
  obtain ⟨K_df, hK_df⟩ := (isCompact_closedBall pStar (3 * r / 4)).bddAbove_image
    (((hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono hB').nnNorm)
  have hf_lip : LipschitzOnWith K_df f B' := Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hB' hx))).differentiableAt one_ne_zero)
    (fun x hx ↦ hK_df (mem_image_of_mem _ hx)) (convex_closedBall pStar (3 * r / 4))
  obtain ⟨M_f, hM_f⟩ := (isCompact_closedBall pStar (3 * r / 4)).bddAbove_image
    ((hf.continuousOn.mono hB').norm)
  let M := max 0 M_f
  have hf_M (x : H) (hx : x ∈ B') : ‖f x‖ ≤ M :=
    (hM_f (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  let L_c := (4 / r) * M + (K_df : ℝ); let g (x : H) := χ x • f x
  have hcross (x y : H) (hx : x ∈ B') (hy : y ∉ B') : ‖g x - g y‖ ≤ L_c * ‖x - y‖ := by
    have hle := mul_le_mul (hχ_lip x y) (hf_M x hx) (norm_nonneg _) (by positivity)
    rw [show |χ x - χ y| * ‖f x‖ = ‖g x - g y‖ by simp [g, hχ0 y hy, norm_smul]] at hle
    exact hle.trans (by dsimp only [L_c]; nlinarith [NNReal.coe_nonneg K_df, norm_nonneg (x - y)])
  refine ⟨g, L_c.toNNReal, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_,
    fun x hx ↦ by simp [g, hχ1 x hx]⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L_c (by positivity)]
  by_cases hxB : x ∈ B' <;> by_cases hyB : y ∈ B'
  · rw [show g x - g y = (χ x - χ y) • f x + χ y • (f x - f y) by
      dsimp [g]; rw [sub_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs]
    have hχy : |χ y| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
    exact (add_le_add (mul_le_mul (hχ_lip x y) (hf_M x hxB) (norm_nonneg _) (by positivity))
      (mul_le_mul hχy (by simpa [dist_eq_norm] using hf_lip.dist_le_mul x hxB y hyB)
        (norm_nonneg _) zero_le_one)).trans_eq (by dsimp only [L_c]; ring)
  · exact hcross x y hxB hyB
  · rw [norm_sub_rev (g x) (g y), norm_sub_rev x y]; exact hcross y x hyB hxB
  · simp only [g, hχ0 x hxB, hχ0 y hyB, zero_smul, sub_self, norm_zero]; positivity

private lemma exists_local_pl_gradient_flow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [ProperSpace H]
    {pStar : H} {r c C_hi : ℝ} (hr : 0 < r) (hc : 0 < c) (hC_hi : 0 < C_hi)
    {V_fn : H → ℝ} {f : H → H} (hV_nn : ∀ x ∈ Metric.ball pStar r, 0 ≤ V_fn x)
    (hV_star : V_fn pStar = 0) (hV_cont : ContinuousOn V_fn (Metric.ball pStar r))
    (hf_smooth : ContDiffOn ℝ 1 f (Metric.ball pStar r))
    (hgrad : ∀ x ∈ Metric.ball pStar r, HasGradientAt V_fn (-f x) x ∧
      2 * c * V_fn x ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ C_hi * V_fn x) :
    ∃ δ > 0, (∀ p₀ ∈ Metric.ball pStar δ, ∃ p : ℝ → H,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (f (p t)) t) ∧
      ∀ (p : ℝ → H), p 0 ∈ Metric.ball pStar δ → (∀ t ≥ 0, HasDerivAt p (f (p t)) t) →
        ∃ pInf ∈ Metric.closedBall pStar (r / 2), V_fn pInf = 0 ∧
          (∀ t ≥ 0, ‖p t - pInf‖ ≤ (2 / Real.sqrt c) * Real.sqrt (V_fn (p 0)) * Real.exp (-c * t)) ∧
          Tendsto p atTop (𝓝 pInf) := by
  have hsqrt_c : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (hV_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    (((r / 8) * Real.sqrt c) ^ 2) (sq_pos_of_pos (by positivity))
  let δ := min (r / 4) (min δ₁ r)
  have htrap {p : ℝ → H} {T : ℝ} (hT : 0 ≤ T) (hp0 : p 0 ∈ Metric.ball pStar δ)
      (hp_in : ∀ t ∈ Icc 0 T, p t ∈ Metric.ball pStar r)
      (hp_d : ∀ t ∈ Icc 0 T, HasDerivAt p (f (p t)) t) : ‖p T - pStar‖ < r / 2 := by
    have hV0 : V_fn (p 0) < ((r / 8) * Real.sqrt c) ^ 2 := by
      have hd := hδ₁ (lt_of_lt_of_le (Metric.mem_ball.mp hp0)
        ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [hV_star, Real.dist_eq, sub_zero,
        abs_of_nonneg (hV_nn (p 0) (hp_in 0 ⟨le_rfl, hT⟩))] at hd
    have hs : Real.sqrt (V_fn (p 0)) < (r / 8) * Real.sqrt c := (sq_lt_sq₀ (Real.sqrt_nonneg _)
      (by positivity)).mp (by rwa [Real.sq_sqrt (hV_nn (p 0) (hp_in 0 ⟨le_rfl, hT⟩))])
    have hsqrt_lt : (2 / Real.sqrt c) * Real.sqrt (V_fn (p 0)) < r / 4 := by
      have heq : (2 / Real.sqrt c) * ((r / 8) * Real.sqrt c) = r / 4 := by
        field_simp [hsqrt_c.ne']; ring
      simpa [heq] using mul_lt_mul_of_pos_left hs (div_pos zero_lt_two hsqrt_c)
    have hp0_r4 : ‖p 0 - pStar‖ < r / 4 :=
      lt_of_lt_of_le (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hp0) (min_le_left _ _)
    have htri := norm_add_le (p T - p 0) (p 0 - pStar); rw [sub_add_sub_cancel] at htri
    linarith [(pl_decay_arclength hc hC_hi hV_nn hgrad hp_in hp_d).2 0 ⟨le_rfl, hT⟩]
  have hstay {p : ℝ → H} (hp0 : p 0 ∈ Metric.ball pStar δ) (hp_cont : ContinuousOn p (Ici 0))
      (hp_d : ∀ t ≥ 0, p t ∈ Metric.closedBall pStar (r / 2) → HasDerivAt p (f (p t)) t)
      (t : ℝ) (ht : 0 ≤ t) : p t ∈ Metric.ball pStar (r / 2) := by
    by_contra hout
    have hge : r / 2 ≤ ‖p t - pStar‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hout
    let S := {s ∈ Icc 0 t | r / 2 ≤ ‖p s - pStar‖}
    have ht_mem : sInf S ∈ S := (((hp_cont.mono Icc_subset_Ici_self).sub
      continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨t, ⟨ht, le_rfl⟩, hge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    set tStar := sInf S
    have hlt_b (s : ℝ) (hs : s ∈ Ico 0 tStar) : ‖p s - pStar‖ < r / 2 := by
      by_contra hnot; exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht_mem.1.2⟩, not_lt.mp hnot⟩)
    have ht_pos : 0 < tStar := lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ by
      have hn : ‖p 0 - pStar‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hp0
      linarith [min_le_left (r / 4) (min δ₁ r), h0 ▸ ht_mem.2]
    have ht_le : ‖p tStar - pStar‖ ≤ r / 2 := by
      have : (𝓝[Ico 0 tStar] tStar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]; infer_instance
      exact le_of_tendsto ((((hp_cont tStar ht_mem.1.1).sub continuousWithinAt_const).norm).mono
        Ico_subset_Ici_self) (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_b s hs).le)
    have hIcc_c (s : ℝ) (hs : s ∈ Icc 0 tStar) : p s ∈ Metric.closedBall pStar (r / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hs.2.eq_or_lt.elim (fun h ↦ h ▸ ht_le) fun hlt ↦ (hlt_b s ⟨hs.1, hlt⟩).le
    linarith [ht_mem.2, htrap ht_mem.1.1 hp0 (fun s hs ↦ by
      have hc_s := hIcc_c s hs; rw [Metric.mem_closedBall] at hc_s; rw [Metric.mem_ball]; linarith)
      (fun s hs ↦ hp_d s hs.1 (hIcc_c s hs))]
  obtain ⟨g, _, hg_lip, hg_eq⟩ := exists_lipschitz_cutoff_extension hr hf_smooth
  refine ⟨δ, lt_min (by positivity) (lt_min hδ₁_pos hr), fun p₀ hp₀ ↦ ?_, fun p hp0 hp_d ↦ ?_⟩
  · let p (t : ℝ) := TauCeti.flowOfLipschitz g hg_lip t p₀
    have hp_g (t : ℝ) : HasDerivAt p (g (p t)) t := TauCeti.hasDerivAt_flowOfLipschitz hg_lip p₀ t
    have hp_stay := hstay (by simpa [p] using hp₀)
      (fun t _ ↦ (hp_g t).continuousAt.continuousWithinAt)
      (fun t _ hmem ↦ by rw [← hg_eq (p t) hmem]; exact hp_g t)
    exact ⟨p, by simp [p], fun t ht ↦ by
      rw [← hg_eq (p t) (Metric.ball_subset_closedBall (hp_stay t ht))]; exact hp_g t⟩
  · have hp_stay := hstay hp0 (fun t ht ↦ (hp_d t ht).continuousAt.continuousWithinAt)
      (fun t ht _ ↦ hp_d t ht)
    have hp_in_r (t : ℝ) (ht : 0 ≤ t) : p t ∈ Metric.ball pStar r := by
      have hb := hp_stay t ht; rw [Metric.mem_ball] at hb ⊢; linarith
    let B := (2 / Real.sqrt c) * Real.sqrt (V_fn (p 0))
    have hV_exp (t : ℝ) (ht : 0 ≤ t) : V_fn (p t) ≤ V_fn (p 0) * Real.exp (-2 * c * t) :=
      (pl_decay_arclength hc hC_hi hV_nn hgrad
        (fun τ hτ ↦ hp_in_r τ hτ.1) (fun τ hτ ↦ hp_d τ hτ.1)).1 t ⟨ht, le_rfl⟩
    have hdist {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) : ‖p T - p s‖ ≤ B * Real.exp (-c * s) := by
      have harc := (pl_decay_arclength hc hC_hi hV_nn hgrad
        (fun τ hτ ↦ hp_in_r τ hτ.1) (fun τ hτ ↦ hp_d τ hτ.1)).2 s ⟨hs, hsT⟩
      have hVs : Real.sqrt (V_fn (p s)) ≤ Real.sqrt (V_fn (p 0)) * Real.exp (-c * s) :=
        le_of_sq_le_sq (by
          rw [mul_pow, Real.sq_sqrt (hV_nn _ (hp_in_r _ hs)),
            Real.sq_sqrt (hV_nn _ (hp_in_r 0 le_rfl)), ← Real.exp_nat_mul]
          exact (hV_exp s hs).trans_eq (by congr 2; ring)) (by positivity)
      exact harc.trans
        ((mul_le_mul_of_nonneg_left hVs (by positivity)).trans_eq (mul_assoc _ _ _).symm)
    have hexp0 : Tendsto (fun t : ℝ ↦ B * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul B)
    obtain ⟨pInf, hp_nat⟩ := cauchySeq_tendsto_of_complete <|
      cauchySeq_of_le_tendsto_0' (fun k : ℕ ↦ B * Real.exp (-c * (k : ℝ)))
        (fun n m hnm ↦ by
          rw [dist_comm (p n) (p m), dist_eq_norm]
          exact hdist (Nat.cast_nonneg n) (Nat.cast_le.mpr hnm))
        (hexp0.comp tendsto_natCast_atTop_atTop)
    have hrate (t : ℝ) (ht : 0 ≤ t) : ‖p t - pInf‖ ≤ B * Real.exp (-c * t) := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge t; rw [norm_sub_rev]
      exact le_of_tendsto ((hp_nat.sub_const (p t)).norm)
        ((eventually_ge_atTop k₀).mono fun k hk ↦ hdist ht (hk₀.trans (Nat.cast_le.mpr hk)))
    have hp_lim : Tendsto p atTop (𝓝 pInf) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun _ _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono hrate) hexp0
    have hp_closed : pInf ∈ Metric.closedBall pStar (r / 2) :=
      IsClosed.mem_of_tendsto Metric.isClosed_closedBall hp_lim
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ Metric.ball_subset_closedBall (hp_stay t ht))
    refine ⟨pInf, hp_closed, tendsto_nhds_unique ((hV_cont.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by
        linarith [Metric.mem_closedBall.mp hp_closed])))).tendsto.comp hp_lim) ?_, hrate, hp_lim⟩
    exact squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hV_nn (p t) (hp_in_r t ht))
      ((eventually_ge_atTop (0 : ℝ)).mono hV_exp) <| by
        simpa using ((Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * c < 0))).const_mul _)

end PLGradientFlow

/-! ### 4. Theorem 1 Parts (2) & (4): Local Exponential Convergence to `ℳ_TR` and `ℳ_TRS` -/

section MainLocalConvergence
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {d : ℕ}

private lemma exists_local_conv_of_pl {F : SimplicialFormation V E d} {q : V → Euc(d)}
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) {Ψ : Mat(d) → ℝ} {P_fn : Mat(d) → Mat(d)}
    (hΨ_nn : ∀ M, 0 ≤ Ψ M) (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ {M : Mat(d) | 0 < M.det})
    (hP_sm : ContDiffOn ℝ (⊤ : ℕ∞) P_fn {M : Mat(d) | 0 < M.det})
    (hgrad : ∀ x : Config V d, (∀ e, 0 < (deformationGrad F q x.ofLp e).det) →
      HasGradientAt (totalEnergy F q w Ψ) (-controlField F q w P_fn x) x)
    {M : Set (Config V d)} {pStar : Config V d} (hV_star : totalEnergy F q w Ψ pStar = 0)
    {r c_PL C_hi : ℝ} (hr : 0 < r) (hc_PL : 0 < c_PL) (hC_hi : 0 < C_hi)
    (hdet : ∀ p ∈ Metric.ball pStar r, ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det)
    (hpl_b : ∀ p ∈ Metric.ball pStar r,
      2 * c_PL * totalEnergy F q w Ψ p ≤ ‖controlField F q w P_fn p‖ ^ 2 ∧
      ‖controlField F q w P_fn p‖ ^ 2 ≤ C_hi * totalEnergy F q w Ψ p)
    (hmem : ∀ pInf ∈ Metric.ball pStar r, totalEnergy F q w Ψ pInf = 0 → pInf ∈ M) :
    ∃ δ > 0, ∃ c > 0,
      (∀ p₀ ∈ Metric.ball pStar δ, ∃ p : ℝ → Config V d,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (controlField F q w P_fn (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ Metric.ball pStar δ →
        (∀ t ≥ 0, HasDerivAt p (controlField F q w P_fn (p t)) t) →
        ∃ pInf ∈ M,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤ (2 / Real.sqrt c) *
            Real.sqrt (totalEnergy F q w Ψ (p 0)) * Real.exp (-c * t)) ∧
          Tendsto p atTop (𝓝 pInf) ∧ Tendsto (fun t ↦ Metric.infDist (p t) M) atTop (𝓝 0) := by
  have hdet' (e : E) : MapsTo (deformationGradCLM F q e) (Metric.ball pStar r)
      {M : Mat(d) | 0 < M.det} := fun x hx ↦ by
    change 0 < (deformationGradCLM F q e x).det; rw [deformationGradCLM_apply]; exact hdet x hx e
  have hcont_V : ContinuousOn (totalEnergy F q w Ψ) (Metric.ball pStar r) := by
    rw [show totalEnergy F q w Ψ = fun x : Config V d ↦
        ∑ e : E, w e * Ψ (deformationGradCLM F q e x) from
      funext fun x ↦ by simp only [totalEnergy_def, deformationGradCLM_apply]]
    exact (ContDiffOn.sum (n := 1) fun e _ ↦ contDiffOn_const.mul <| (hΨ_sm.of_le (by simp)).comp
      (deformationGradCLM F q e).contDiff.contDiffOn (hdet' e)).continuousOn
  have hsmooth_f : ContDiffOn ℝ 1 (controlField F q w P_fn) (Metric.ball pStar r) := by
    rw [show controlField F q w P_fn = fun x : Config V d ↦
        -∑ e : E, w e • elemForceCLM F q e (P_fn (deformationGradCLM F q e x)) from
      funext fun x ↦ by simp only [controlField_def, elemForceCLM, deformationGradCLM_apply]; rfl]
    exact (ContDiffOn.sum fun e _ ↦ ((elemForceCLM F q e).contDiff.contDiffOn.comp
      ((hP_sm.of_le (by simp)).comp (deformationGradCLM F q e).contDiff.contDiffOn (hdet' e))
      (mapsTo_univ _ _)).const_smul _).neg
  obtain ⟨δ, hδ_pos, hexist, hconv⟩ := exists_local_pl_gradient_flow hr hc_PL hC_hi
    (fun x _ ↦ totalEnergy_nonneg F q (fun e ↦ (hw e).le) hΨ_nn x) hV_star hcont_V hsmooth_f
    fun x hx ↦ ⟨hgrad x (hdet x hx), (hpl_b x hx).1, (hpl_b x hx).2⟩
  refine ⟨δ, hδ_pos, c_PL, hc_PL, hexist, fun p hp0 hp_d ↦ ?_⟩
  obtain ⟨pInf, hp_closed, hV0, hrate, hp_lim⟩ := hconv p hp0 hp_d
  have hp_mem := hmem pInf
    (Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hp_closed])) hV0
  exact ⟨pInf, hp_mem, hrate, hp_lim, squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun _ ↦ Metric.infDist_le_dist_of_mem hp_mem) (tendsto_iff_dist_tendsto_zero.mp hp_lim)⟩

omit [DecidableEq V] [Fintype E] in
private lemma exists_nhds_of_pointwise {M : Set (Config V d)} {f : Config V d → Config V d}
    {V_fn : Config V d → ℝ} (hV_nn : ∀ x, 0 ≤ V_fn x)
    (hpt : ∀ pStar ∈ M, ∃ δ > 0, ∃ c > 0,
      (∀ p₀ ∈ Metric.ball pStar δ, ∃ p : ℝ → Config V d,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (f (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ Metric.ball pStar δ → (∀ t ≥ 0, HasDerivAt p (f (p t)) t) →
        ∃ pInf ∈ M, (∀ t ≥ 0, ‖p t - pInf‖ ≤
            (2 / Real.sqrt c) * Real.sqrt (V_fn (p 0)) * Real.exp (-c * t)) ∧
          Tendsto p atTop (𝓝 pInf) ∧ Tendsto (fun t ↦ Metric.infDist (p t) M) atTop (𝓝 0)) :
    ∃ U : Set (Config V d), IsOpen U ∧ M ⊆ U ∧
      (∀ p₀ ∈ U, ∃ p : ℝ → Config V d, p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (f (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ U → (∀ t ≥ 0, HasDerivAt p (f (p t)) t) →
        ∃ pInf ∈ M, ∃ C ≥ 0, ∃ c > 0, (∀ t ≥ 0, ‖p t - pInf‖ ≤ C * Real.exp (-c * t)) ∧
          Tendsto p atTop (𝓝 pInf) ∧ Tendsto (fun t ↦ Metric.infDist (p t) M) atTop (𝓝 0) := by
  choose δ hδ c hc hexist hconv using fun pStar : M ↦ hpt pStar.1 pStar.2
  refine ⟨⋃ pStar : M, Metric.ball pStar.1 (δ pStar), isOpen_iUnion fun _ ↦ Metric.isOpen_ball,
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ ⟨x, hx⟩)⟩,
    fun p₀ hp₀ ↦ let ⟨pStar, h⟩ := mem_iUnion.mp hp₀; hexist pStar p₀ h, fun p hp0 hp_d ↦ by
      obtain ⟨pStar, hp0_b⟩ := mem_iUnion.mp hp0
      obtain ⟨pInf, hp_m, hrate, hp_l, hd⟩ := hconv pStar p hp0_b hp_d; have _ := hV_nn (p 0)
      exact ⟨pInf, hp_m, _, by positivity, c pStar, hc pStar, hrate, hp_l, hd⟩⟩

/-- **Theorem 1(2) (Pointwise Local Exponential Convergence for `Ψ_TR`)**. -/
theorem exists_local_convergence_psiTR [NeZero d] {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) {pStar : Config V d} (hpStar : pStar ∈ manifoldTR q) :
    ∃ δ > 0, ∃ c > 0,
      (∀ p₀ ∈ Metric.ball pStar δ, ∃ p : ℝ → Config V d,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (controlField F q w stressTR (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ Metric.ball pStar δ →
        (∀ t ≥ 0, HasDerivAt p (controlField F q w stressTR (p t)) t) →
        ∃ pInf ∈ manifoldTR q,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤
            (2 / Real.sqrt c) * Real.sqrt (totalEnergy F q w psiTR (p 0)) * Real.exp (-c * t)) ∧
          Tendsto p atTop (𝓝 pInf) ∧
          Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTR q)) atTop (𝓝 0) := by
  obtain ⟨r, hr, c_PL, hc_PL, C_hi, hC_hi, hdet, hpl⟩ := exists_local_pl_psiTR hq hconn hw hpStar
  exact exists_local_conv_of_pl hw psiTR_nonneg contDiffOn_psiTR_det_pos
    contDiffOn_stressTR_det_pos (fun _ hx ↦ hasGradientAt_totalEnergy_psiTR_of_det_pos F q w hx)
    ((totalEnergy_eq_zero_iff_forall F q hw psiTR_nonneg pStar).mpr
      ((mem_manifoldTR_iff_forall_psiTR_eq_zero hq hconn).mp hpStar))
    hr hc_PL hC_hi hdet hpl fun pInf _ hV0 ↦ mem_manifoldTR_of_forall_psiTR_eq_zero hq hconn
      ((totalEnergy_eq_zero_iff_forall F q hw psiTR_nonneg pInf).mp hV0)

/-- **Theorem 1(2) (Neighborhood Local Convergence to `ℳ_TR`)**. -/
theorem tendsto_manifoldTR_of_mem_nhds [NeZero d] {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) :
    ∃ U : Set (Config V d), IsOpen U ∧ manifoldTR q ⊆ U ∧
      (∀ p₀ ∈ U, ∃ p : ℝ → Config V d,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (controlField F q w stressTR (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ U →
        (∀ t ≥ 0, HasDerivAt p (controlField F q w stressTR (p t)) t) →
        ∃ pInf ∈ manifoldTR q, ∃ C ≥ 0, ∃ c > 0,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤ C * Real.exp (-c * t)) ∧ Tendsto p atTop (𝓝 pInf) ∧
          Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTR q)) atTop (𝓝 0) :=
  exists_nhds_of_pointwise (totalEnergy_nonneg F q (fun e ↦ (hw e).le) psiTR_nonneg)
    fun _ hpStar ↦ exists_local_convergence_psiTR hq hconn hw hpStar

/-- Specialization of `exists_local_convergence_psiTR` to `volumeWeight F q`. -/
theorem exists_local_convergence_psiTR_volumeWeight [NeZero d] {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {pStar : Config V d} (hpStar : pStar ∈ manifoldTR q) :
    ∃ δ > 0, ∃ c > 0,
      (∀ p₀ ∈ Metric.ball pStar δ, ∃ p : ℝ → Config V d,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTR (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ Metric.ball pStar δ →
        (∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTR (p t)) t) →
        ∃ pInf ∈ manifoldTR q,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤ (2 / Real.sqrt c) *
            Real.sqrt (totalEnergy F q (volumeWeight F q) psiTR (p 0)) * Real.exp (-c * t)) ∧
          Tendsto p atTop (𝓝 pInf) ∧
          Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTR q)) atTop (𝓝 0) :=
  exists_local_convergence_psiTR hq hconn (fun e ↦ volumeWeight_pos hq e) hpStar

/-- **Theorem 1(4) (Pointwise Local Exponential Convergence for `Ψ_TRS`, `2 ≤ d`)**. -/
theorem exists_local_convergence_psiTRS (hd : 2 ≤ d) {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) {pStar : Config V d} (hpStar : pStar ∈ manifoldTRS q) :
    ∃ δ > 0, ∃ c > 0,
      (∀ p₀ ∈ Metric.ball pStar δ, ∃ p : ℝ → Config V d,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (controlField F q w stressTRS (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ Metric.ball pStar δ →
        (∀ t ≥ 0, HasDerivAt p (controlField F q w stressTRS (p t)) t) →
        ∃ pInf ∈ manifoldTRS q,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤
            (2 / Real.sqrt c) * Real.sqrt (totalEnergy F q w psiTRS (p 0)) * Real.exp (-c * t)) ∧
          Tendsto p atTop (𝓝 pInf) ∧
          Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTRS q)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩; obtain ⟨e₀⟩ := (dualGraphConnected_iff.mp hconn).nonempty
  obtain ⟨r, hr, c_PL, hc_PL, C_hi, hC_hi, hdet, hpl⟩ :=
    exists_local_pl_psiTRS hd hq hconn hw hpStar
  exact exists_local_conv_of_pl hw psiTRS_nonneg contDiffOn_psiTRS_det_pos
    contDiffOn_stressTRS_det_pos (fun _ hx ↦ hasGradientAt_totalEnergy_psiTRS_of_det_pos F q w hx)
    ((totalEnergy_eq_zero_iff_forall F q hw psiTRS_nonneg pStar).mpr
      ((mem_manifoldTRS_or_const_iff_forall_psiTRS_eq_zero hd hq hconn).mpr (Or.inl hpStar)))
    hr hc_PL hC_hi hdet hpl fun pInf hp_r hV0 ↦
      mem_manifoldTRS_of_forall_psiTRS_eq_zero_of_exists_det_pos hd hq hconn ⟨e₀, hdet pInf hp_r e₀⟩
        ((totalEnergy_eq_zero_iff_forall F q hw psiTRS_nonneg pInf).mp hV0)

/-- **Theorem 1(4) (Neighborhood Local Convergence to `ℳ_TRS`, `2 ≤ d`)**. -/
theorem tendsto_manifoldTRS_of_mem_nhds (hd : 2 ≤ d) {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {w : E → ℝ} (hw : ∀ e : E, 0 < w e) :
    ∃ U : Set (Config V d), IsOpen U ∧ manifoldTRS q ⊆ U ∧
      (∀ p₀ ∈ U, ∃ p : ℝ → Config V d,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (controlField F q w stressTRS (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ U →
        (∀ t ≥ 0, HasDerivAt p (controlField F q w stressTRS (p t)) t) →
        ∃ pInf ∈ manifoldTRS q, ∃ C ≥ 0, ∃ c > 0,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤ C * Real.exp (-c * t)) ∧ Tendsto p atTop (𝓝 pInf) ∧
          Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTRS q)) atTop (𝓝 0) :=
  exists_nhds_of_pointwise (totalEnergy_nonneg F q (fun e ↦ (hw e).le) psiTRS_nonneg)
    fun _ hpStar ↦ exists_local_convergence_psiTRS hd hq hconn hw hpStar

/-- Specialization of `exists_local_convergence_psiTRS` to `volumeWeight F q`. -/
theorem exists_local_convergence_psiTRS_volumeWeight (hd : 2 ≤ d) {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    {pStar : Config V d} (hpStar : pStar ∈ manifoldTRS q) :
    ∃ δ > 0, ∃ c > 0,
      (∀ p₀ ∈ Metric.ball pStar δ, ∃ p : ℝ → Config V d,
        p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTRS (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ Metric.ball pStar δ →
        (∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTRS (p t)) t) →
        ∃ pInf ∈ manifoldTRS q,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤ (2 / Real.sqrt c) *
            Real.sqrt (totalEnergy F q (volumeWeight F q) psiTRS (p 0)) * Real.exp (-c * t)) ∧
          Tendsto p atTop (𝓝 pInf) ∧
          Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTRS q)) atTop (𝓝 0) :=
  exists_local_convergence_psiTRS hd hq hconn (fun e ↦ volumeWeight_pos hq e) hpStar

/-- Neighborhood specialization of `tendsto_manifoldTR_of_mem_nhds` to `volumeWeight F q`. -/
theorem tendsto_manifoldTR_volumeWeight_of_mem_nhds [NeZero d] {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) :
    ∃ U : Set (Config V d), IsOpen U ∧ manifoldTR q ⊆ U ∧
      (∀ p₀ ∈ U, ∃ p : ℝ → Config V d, p 0 = p₀ ∧
        ∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTR (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ U →
        (∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTR (p t)) t) →
        ∃ pInf ∈ manifoldTR q, ∃ C ≥ 0, ∃ c > 0,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤ C * Real.exp (-c * t)) ∧ Tendsto p atTop (𝓝 pInf) ∧
          Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTR q)) atTop (𝓝 0) :=
  tendsto_manifoldTR_of_mem_nhds hq hconn (fun e ↦ volumeWeight_pos hq e)

/-- Neighborhood specialization of `tendsto_manifoldTRS_of_mem_nhds` to `volumeWeight F q`. -/
theorem tendsto_manifoldTRS_volumeWeight_of_mem_nhds (hd : 2 ≤ d) {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) :
    ∃ U : Set (Config V d), IsOpen U ∧ manifoldTRS q ⊆ U ∧
      (∀ p₀ ∈ U, ∃ p : ℝ → Config V d, p 0 = p₀ ∧
        ∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTRS (p t)) t) ∧
      ∀ (p : ℝ → Config V d), p 0 ∈ U →
        (∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTRS (p t)) t) →
        ∃ pInf ∈ manifoldTRS q, ∃ C ≥ 0, ∃ c > 0,
          (∀ t ≥ 0, ‖p t - pInf‖ ≤ C * Real.exp (-c * t)) ∧ Tendsto p atTop (𝓝 pInf) ∧
          Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTRS q)) atTop (𝓝 0) :=
  tendsto_manifoldTRS_of_mem_nhds hd hq hconn (fun e ↦ volumeWeight_pos hq e)

end MainLocalConvergence

section LocalPlanarWitness

/-- Joint non-vacuity of Theorem 1 parts (2) and (4) on `(twoTriFormation, twoTriRef)` with an
off-equilibrium initial configuration inside the convergence neighborhoods of `manifoldTR` and
`manifoldTRS`. -/
theorem twoTri_local_convergence_nonvacuous :
    NonDegenerateReference twoTriFormation twoTriRef ∧
      DualGraphConnected twoTriFormation ∧
      ∃ p₀ : Config (Fin 4) 2,
        p₀ ∉ manifoldTR twoTriRef ∧ p₀ ∉ manifoldTRS twoTriRef ∧
        (∃ pTR : ℝ → Config (Fin 4) 2, pTR 0 = p₀ ∧
          (∀ t ≥ 0, HasDerivAt pTR (controlField twoTriFormation twoTriRef
            (volumeWeight twoTriFormation twoTriRef) stressTR (pTR t)) t) ∧
          ∃ pInf ∈ manifoldTR twoTriRef, Tendsto pTR atTop (𝓝 pInf) ∧
            Tendsto (fun t ↦ Metric.infDist (pTR t) (manifoldTR twoTriRef)) atTop (𝓝 0)) ∧
        (∃ pTRS : ℝ → Config (Fin 4) 2, pTRS 0 = p₀ ∧
          (∀ t ≥ 0, HasDerivAt pTRS (controlField twoTriFormation twoTriRef
            (volumeWeight twoTriFormation twoTriRef) stressTRS (pTRS t)) t) ∧
          ∃ pInf ∈ manifoldTRS twoTriRef, Tendsto pTRS atTop (𝓝 pInf) ∧
            Tendsto (fun t ↦ Metric.infDist (pTRS t) (manifoldTRS twoTriRef)) atTop (𝓝 0)) := by
  have hq := nonDegenerateReference_twoTri
  have hconn := dualGraphConnected_twoTri
  let qCfg : Config (Fin 4) 2 := WithLp.toLp 2 twoTriRef
  obtain ⟨U_TR, hU_TR_open, hU_TR_sub, hexTR, hconvTR⟩ :=
    tendsto_manifoldTR_volumeWeight_of_mem_nhds hq hconn
  obtain ⟨U_TRS, hU_TRS_open, hU_TRS_sub, hexTRS, hconvTRS⟩ :=
    tendsto_manifoldTRS_volumeWeight_of_mem_nhds (by decide : 2 ≤ 2) hq hconn
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU_TR_open qCfg
    (hU_TR_sub (toLp_mem_manifoldTR_self twoTriRef))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hU_TRS_open qCfg
    (hU_TRS_sub (toLp_mem_manifoldTRS_self twoTriRef))
  let vPert : Config (Fin 4) 2 := WithLp.toLp 2
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 0]]
  have hv_pos : 0 < ‖vPert‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h10 := congrArg (fun x : Config (Fin 4) 2 ↦ (x.ofLp 1).ofLp 0) h0
    norm_num [vPert] at h10
  let ε : ℝ := min r₁ r₂ / (2 * ‖vPert‖)
  have hε_pos : 0 < ε := div_pos (lt_min hr₁ hr₂) (by positivity)
  let p₀ : Config (Fin 4) 2 := qCfg + ε • vPert
  have hdist : dist p₀ qCfg < min r₁ r₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
    calc ε * ‖vPert‖ = min r₁ r₂ / 2 := by dsimp [ε]; field_simp [hv_pos.ne']
      _ < min r₁ r₂ := half_lt_self (lt_min hr₁ hr₂)
  have hp₀_TR : p₀ ∈ U_TR := hball₁ (lt_of_lt_of_le hdist (min_le_left _ _))
  have hp₀_TRS : p₀ ∈ U_TRS := hball₂ (lt_of_lt_of_le hdist (min_le_right _ _))
  have hp₀_not_TRS : p₀ ∉ manifoldTRS twoTriRef := by
    rw [mem_manifoldTRS_iff]; rintro ⟨s, hs_pos, R, hR, t, ht⟩
    have hdiff (i j : Fin 4) :
        ‖p₀.ofLp i - p₀.ofLp j‖ ^ 2 = s ^ 2 * ‖twoTriRef i - twoTriRef j‖ ^ 2 := by
      rw [ht i, ht j, add_sub_add_right_eq_sub, ← map_sub, map_smul, LinearMap.smul_apply,
        norm_smul, Real.norm_of_nonneg hs_pos.le,
        norm_lin_orthog (mem_specialOrthogonalGroup_iff.mp hR).1, mul_pow]
    have h10 := hdiff 1 0; have h20 := hdiff 2 0
    have hl10 : ‖p₀.ofLp 1 - p₀.ofLp 0‖ ^ 2 = (1 + ε) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [p₀, qCfg, vPert, twoTriRef_apply]
    have hl20 : ‖p₀.ofLp 2 - p₀.ofLp 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [p₀, qCfg, vPert, twoTriRef_apply]
    have hq10 : ‖twoTriRef 1 - twoTriRef 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [twoTriRef_apply]
    have hq20 : ‖twoTriRef 2 - twoTriRef 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [twoTriRef_apply]
    rw [hl10, hq10, mul_one] at h10; rw [hl20, hq20, mul_one] at h20
    nlinarith [hε_pos]
  have hp₀_not_TR : p₀ ∉ manifoldTR twoTriRef := fun h ↦ hp₀_not_TRS <| by
    obtain ⟨R, hR, t, ht⟩ := mem_manifoldTR_iff.mp h
    exact mem_manifoldTRS_iff.mpr ⟨1, zero_lt_one, R, hR, t, fun i ↦ by simpa using ht i⟩
  obtain ⟨pTR, hpTR0, hpTR_d⟩ := hexTR p₀ hp₀_TR
  obtain ⟨pInfTR, hpInfTR_mem, _, _, _, _, _, hpTR_lim, hdTR_lim⟩ :=
    hconvTR pTR (hpTR0.symm ▸ hp₀_TR) hpTR_d
  obtain ⟨pTRS, hpTRS0, hpTRS_d⟩ := hexTRS p₀ hp₀_TRS
  obtain ⟨pInfTRS, hpInfTRS_mem, _, _, _, _, _, hpTRS_lim, hdTRS_lim⟩ :=
    hconvTRS pTRS (hpTRS0.symm ▸ hp₀_TRS) hpTRS_d
  exact ⟨hq, hconn, p₀, hp₀_not_TR, hp₀_not_TRS,
    ⟨pTR, hpTR0, hpTR_d, pInfTR, hpInfTR_mem, hpTR_lim, hdTR_lim⟩,
    ⟨pTRS, hpTRS0, hpTRS_d, pInfTRS, hpInfTRS_mem, hpTRS_lim, hdTRS_lim⟩⟩

end LocalPlanarWitness

end Papers.arxiv_2604_04027

end
