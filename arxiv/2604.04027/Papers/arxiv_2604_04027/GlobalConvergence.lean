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

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2604_04027.Calculus
public import Papers.arxiv_2604_04027.Defs
public import Papers.arxiv_2604_04027.EquilibriaAndInvariance

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Global Exponential Formation Convergence (`arXiv:2604.04027v1`)

Global Lipschitz flow existence, Hessian kernel and orthogonal-complement coercivity, and global
exponential convergence of single-integrator multi-agent trajectories under translation-invariant
(`psiT`) and scaling-invariant (`psiTS`) element-based continuum-mechanics controllers, together
with a concrete two-triangle planar non-vacuity witness, proved under standard Lean axioms.

## Main declarations

- **Translation-invariant global convergence**: `translationSubmodule`,
  `sum_norm_deformationGrad_sq_eq_zero_iff`, `mem_translationSubmodule_orthogonal_iff`,
  `exists_coercive_translationSubmodule_orthog`, `exists_lipschitzWith_controlField_stressT`,
  `exists_global_trajectory_psiT`, `tendsto_manifoldT_of_hasDerivAt_stressT`,
  `tendsto_manifoldT_volumeWeight`.
- **Scaling-invariant global convergence**: `scalingSubmodule`,
  `inner_controlField_stressTS_eq_zero_of_mem_scalingSubmodule`,
  `totalEnergy_psiTS_eq_zero_iff_mem_scalingSubmodule`,
  `exists_coercive_scalingSubmodule_orthog`, `exists_lipschitzWith_controlField_stressTS`,
  `exists_global_trajectory_psiTS`, `tendsto_manifoldTS_of_hasDerivAt_stressTS`,
  `tendsto_manifoldTS_volumeWeight`.
- **Planar two-simplex witness**: `twoTriFormation`, `twoTriRef`, `twoTriInit`,
  `nonDegenerateReference_twoTri`, `dualGraphConnected_twoTri`,
  `twoTri_global_convergence_nonvacuous`.

## Source correspondence

- `main.tex` (`arXiv:2604.04027v1`), Section IV-A, Theorem 1
  parts (1) and (3), and Appendix C,
  subsections `Case \Psi = \Psi_{\mathrm{T}}` and `Case \Psi = \Psi_{\mathrm{TS}}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_04027

open Matrix Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology NNReal

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ

/-! ### 0. Internal Coercivity, Linear Control-Field, and Gradient-Flow Helpers -/

section InternalHelpers

private lemma exists_coercive_orthog_of_homog {V : Type*} [Fintype V] {d : ℕ}
    (K : Submodule ℝ (Config V d)) {Φ : Config V d → ℝ}
    (hcont : Continuous Φ) (hnn : ∀ u, 0 ≤ Φ u)
    (hhom : ∀ (c : ℝ) (u : Config V d), Φ (c • u) = c ^ 2 * Φ u)
    (hker : ∀ u, Φ u = 0 → u ∈ K) :
    ∃ μ > 0, ∀ u ∈ Kᗮ, μ * ‖u‖ ^ 2 ≤ Φ u := by
  let S : Set Kᗮ := Metric.sphere (0 : Kᗮ) 1
  have hmemS {u : Config V d} (hu : u ∈ Kᗮ) (hu0 : u ≠ 0) :
      (⟨‖u‖⁻¹ • u, Kᗮ.smul_mem _ hu⟩ : Kᗮ) ∈ S := by
    rw [mem_sphere_zero_iff_norm]; change ‖‖u‖⁻¹ • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  by_cases hSne : S.Nonempty
  · obtain ⟨x₀, hx₀S, hx₀_min⟩ := (isCompact_sphere (0 : Kᗮ) 1).exists_isMinOn hSne
      (hcont.comp continuous_subtype_val).continuousOn
    have hx₀_norm : ‖(x₀ : Config V d)‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀S
    have hx₀_ne : (x₀ : Config V d) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hx₀_norm; norm_num at hx₀_norm
    have hx₀_not_K : (x₀ : Config V d) ∉ K := fun hK ↦ hx₀_ne
      ((inner_self_eq_zero (𝕜 := ℝ)).mp ((Submodule.mem_orthogonal K x₀.1).mp x₀.2 x₀.1 hK))
    have hμ_pos : 0 < Φ x₀.1 :=
      lt_of_le_of_ne (hnn x₀.1) (fun h0 ↦ hx₀_not_K (hker x₀.1 h0.symm))
    refine ⟨Φ x₀.1, hμ_pos, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; rw [norm_zero, zero_pow two_ne_zero, mul_zero]; exact hnn 0
    · have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      have hmin : Φ x₀.1 ≤ Φ (‖u‖⁻¹ • u) := hx₀_min (hmemS hu hu0)
      rw [hhom] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖u‖)
      have hid : ‖u‖⁻¹ ^ 2 * Φ u * ‖u‖ ^ 2 = Φ u := by field_simp [hun]
      rwa [hid] at hmul
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; rw [norm_zero, zero_pow two_ne_zero, mul_zero]; exact hnn 0
    · exact (hSne ⟨_, hmemS hu hu0⟩).elim

private lemma elemForce_add {V E : Type*} [DecidableEq V] {d : ℕ}
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (e : E) (P₁ P₂ : Mat(d)) :
    elemForce F q e (P₁ + P₂) = elemForce F q e P₁ + elemForce F q e P₂ := by
  ext i r; simp only [PiLp.add_apply, elemForce_apply, Matrix.add_mul, Matrix.add_apply]
  have h1 : (∑ k : Fin d, if F.verts e k.succ = i then
      (P₁ * (shapeMatrix F q e)⁻¹ᵀ) r k + (P₂ * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) =
      (∑ k : Fin d, if F.verts e k.succ = i then (P₁ * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) +
        ∑ k : Fin d, if F.verts e k.succ = i then (P₂ * (shapeMatrix F q e)⁻¹ᵀ) r k else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  have h2 : (if F.verts e 0 = i then
      ∑ k : Fin d, ((P₁ * (shapeMatrix F q e)⁻¹ᵀ) r k + (P₂ * (shapeMatrix F q e)⁻¹ᵀ) r k)
      else 0) =
      (if F.verts e 0 = i then ∑ k : Fin d, (P₁ * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) +
        (if F.verts e 0 = i then ∑ k : Fin d, (P₂ * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) := by
    rw [Finset.sum_add_distrib]; split_ifs <;> ring
  rw [h1, h2]; ring

private lemma elemForce_smul {V E : Type*} [DecidableEq V] {d : ℕ}
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (e : E) (c : ℝ) (P : Mat(d)) :
    elemForce F q e (c • P) = c • elemForce F q e P := by
  ext i r
  simp only [PiLp.smul_apply, smul_eq_mul, elemForce_apply, Matrix.smul_mul, Matrix.smul_apply]
  have h1 : (∑ k : Fin d,
      if F.verts e k.succ = i then c * (P * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) =
      c * ∑ k : Fin d, if F.verts e k.succ = i then (P * (shapeMatrix F q e)⁻¹ᵀ) r k else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  have h2 : (if F.verts e 0 = i then ∑ k : Fin d, c * (P * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) =
      c * (if F.verts e 0 = i then ∑ k : Fin d, (P * (shapeMatrix F q e)⁻¹ᵀ) r k else 0) := by
    rw [← Finset.mul_sum]; split_ifs <;> ring
  rw [h1, h2]; ring

private def linearControlMap {V E : Type*} [DecidableEq V] [Fintype E] {d : ℕ}
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (L : Mat(d) →ₗ[ℝ] Mat(d)) :
    Config V d →ₗ[ℝ] Config V d where
  toFun p := -∑ e : E, w e • elemForce F q e (L (deformationGrad F q p.ofLp e))
  map_add' p₁ p₂ := by
    have hsum : ∀ e : E, w e • elemForce F q e (L (deformationGrad F q (p₁ + p₂).ofLp e)) =
        w e • elemForce F q e (L (deformationGrad F q p₁.ofLp e)) +
          w e • elemForce F q e (L (deformationGrad F q p₂.ofLp e)) := fun e ↦ by
      rw [show (p₁ + p₂).ofLp = p₁.ofLp + p₂.ofLp from rfl, deformationGrad_add, map_add,
        elemForce_add, smul_add]
    simp_rw [hsum, Finset.sum_add_distrib, neg_add_rev]; abel
  map_smul' c p := by
    have hsmul : ∀ e : E, w e • elemForce F q e (L (deformationGrad F q (c • p).ofLp e)) =
        c • (w e • elemForce F q e (L (deformationGrad F q p.ofLp e))) := fun e ↦ by
      rw [show (c • p).ofLp = c • p.ofLp from rfl, deformationGrad_smul, map_smul,
        elemForce_smul, smul_comm]
    simp_rw [hsmul, ← Finset.smul_sum, RingHom.id_apply, smul_neg]

private lemma inner_controlField_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {d : ℕ}
    (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (P_fn : Mat(d) → Mat(d))
    (p u : Config V d) :
    ⟪controlField F q w P_fn p, u⟫_ℝ =
      -∑ e : E, w e * ⟪P_fn (deformationGrad F q p.ofLp e), deformationGrad F q u.ofLp e⟫_ℝ := by
  rw [controlField_def, inner_neg_left, sum_inner]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun e _ ↦ by
    rw [real_inner_smul_left, inner_elemForce_eq])

private lemma formationCentroid_eq_all_time {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {d : ℕ} {F : SimplicialFormation V E d} {q : V → Euc(d)} {w : E → ℝ} {P_fn : Mat(d) → Mat(d)}
    {p : ℝ → Config V d} (hp : ∀ t : ℝ, HasDerivAt p (controlField F q w P_fn (p t)) t) (t : ℝ) :
    formationCentroid (p t) = formationCentroid (p 0) := by
  have hd := fun r : ℝ ↦ hasDerivAt_formationCentroid_eq_zero (hp r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t 0

private lemma exp_decay_and_tendsto_of_coercive {V : Type*} [Fintype V] {d : ℕ}
    {M : Set (Config V d)} {V_fn : Config V d → ℝ} {vf : Config V d → Config V d}
    {p : ℝ → Config V d} {pStar : Config V d} {μ : ℝ}
    (hpStar : pStar ∈ M) (hμ_pos : 0 < μ) (hV_nn : ∀ x, 0 ≤ V_fn x)
    (hV_fderiv : ∀ x, HasFDerivAt V_fn (innerSL ℝ (-vf x)) x)
    (hinner : ∀ x, ⟪x - pStar, vf x⟫_ℝ = -2 * V_fn x)
    (hp : ∀ t ≥ 0, HasDerivAt p (vf (p t)) t)
    (hcoerc : ∀ t ≥ 0, μ * ‖p t - pStar‖ ^ 2 ≤ V_fn (p t)) :
    (∀ t ≥ 0, ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ * Real.exp (-2 * μ * t) ∧
        V_fn (p t) ≤ V_fn (p 0) * Real.exp (-4 * μ * t)) ∧
      Tendsto p atTop (𝓝 pStar) ∧ Tendsto (fun t ↦ Metric.infDist (p t) M) atTop (𝓝 0) := by
  have hp_cont : ContinuousOn p (Set.Ici 0) :=
    fun s hs ↦ (hp s hs).continuousAt.continuousWithinAt
  have hV_cont : Continuous V_fn :=
    Differentiable.continuous fun x ↦ (hV_fderiv x).differentiableAt
  let g : ℝ → ℝ := fun s ↦ ‖p s - pStar‖ ^ 2
  have hg_cont : ContinuousOn g (Set.Ici 0) := ((hp_cont.sub continuousOn_const).norm).pow 2
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt g (2 * ⟪p s - pStar, vf (p s)⟫_ℝ) (Set.Ici s) s :=
    fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (((hp s hs).sub_const pStar).hasDerivWithinAt)
  have hg_le : ∀ s ∈ Set.Ici (0 : ℝ), 2 * ⟪p s - pStar, vf (p s)⟫_ℝ ≤ -(4 * μ) * g s := by
    intro s hs; have hc := hcoerc s hs; rw [hinner (p s)]; dsimp [g]; linarith
  let v : ℝ → ℝ := fun s ↦ V_fn (p s)
  have hv_cont : ContinuousOn v (Set.Ici 0) := hV_cont.comp_continuousOn hp_cont
  have hv_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt v (-‖vf (p s)‖ ^ 2) (Set.Ici s) s := fun s hs ↦
    (((hV_fderiv (p s)).comp_hasDerivAt s (hp s hs)).hasDerivWithinAt).congr_deriv <| by
      rw [innerSL_apply_apply, inner_neg_left, real_inner_self_eq_norm_sq]
  have hv_le : ∀ s ∈ Set.Ici (0 : ℝ), -‖vf (p s)‖ ^ 2 ≤ -(4 * μ) * v s := fun s hs ↦ by
    set u := p s - pStar; set f := vf (p s); set vs := V_fn (p s)
    have hcs : 2 * vs ≤ ‖u‖ * ‖f‖ := by
      have h1 : 2 * vs = ⟪u, -f⟫_ℝ := by
        rw [inner_neg_right, show ⟪u, f⟫_ℝ = -2 * vs from hinner (p s)]; ring
      rw [h1]; exact (real_inner_le_norm u (-f)).trans_eq (by rw [norm_neg])
    have hnn : 0 ≤ vs := hV_nn (p s)
    have hsq : 4 * vs ^ 2 ≤ ‖u‖ ^ 2 * ‖f‖ ^ 2 := by
      have hmul := mul_self_le_mul_self (by positivity : 0 ≤ 2 * vs) hcs; nlinarith
    have hpl : 4 * μ * vs ^ 2 ≤ vs * ‖f‖ ^ 2 :=
      calc 4 * μ * vs ^ 2 = μ * (4 * vs ^ 2) := by ring
        _ ≤ μ * (‖u‖ ^ 2 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hμ_pos.le
        _ = (μ * ‖u‖ ^ 2) * ‖f‖ ^ 2 := by ring
        _ ≤ vs * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (hcoerc s hs) (sq_nonneg _)
    change -‖f‖ ^ 2 ≤ -(4 * μ) * vs
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0]; nlinarith [sq_nonneg ‖f‖]
    · nlinarith
  have hdecay : ∀ t ≥ 0, ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ * Real.exp (-2 * μ * t) ∧
      V_fn (p t) ≤ V_fn (p 0) * Real.exp (-4 * μ * t) := fun t ht ↦ by
    have hgsq := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hg_cont hg_deriv hg_le ht
    have hv_bd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hv_cont hv_deriv hv_le ht
    have hexp_sq : ‖p 0 - pStar‖ ^ 2 * Real.exp (-(4 * μ) * (t - 0)) =
        (‖p 0 - pStar‖ * Real.exp (-2 * μ * t)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    refine ⟨le_of_sq_le_sq (by dsimp [g] at hgsq; linarith) (by positivity), ?_⟩
    simpa only [v, sub_zero, neg_mul] using hv_bd
  have hexp0 : Tendsto (fun t : ℝ ↦ ‖p 0 - pStar‖ * Real.exp (-2 * μ * t)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℝ ↦ -2 * μ * t) atTop atBot := by
      simpa only [Function.comp_def, neg_mul, id_eq] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * μ))
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hbot).const_mul ‖p 0 - pStar‖
  have hnorm_lim : Tendsto (fun t ↦ ‖p t - pStar‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hdecay t ht).1) hexp0
  exact ⟨hdecay, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim,
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun t ↦ (Metric.infDist_le_dist_of_mem hpStar).trans_eq (dist_eq_norm _ _)) hnorm_lim⟩

end InternalHelpers

/-! ### 1. Translation-Invariant Controller (`Ψ_T`): Global Exponential Convergence -/

section TranslationConvergence

/-- Subspace of spatially uniform translations `{u | ∃ t, ∀ i, u_i = t}` in `Config V d`. -/
def translationSubmodule (V : Type*) (d : ℕ) : Submodule ℝ (Config V d) where
  carrier := {u | ∃ t : Euc(d), ∀ i : V, u.ofLp i = t}
  add_mem' := fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ ↦ ⟨t₁ + t₂, fun i ↦ by simp [h₁ i, h₂ i]⟩
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  smul_mem' := fun c _ ⟨t, h⟩ ↦ ⟨c • t, fun i ↦ by simp [h i]⟩

theorem translationSubmodule_def (V : Type*) (d : ℕ) :
    (translationSubmodule V d : Set (Config V d)) = {u | ∃ t : Euc(d), ∀ i : V, u.ofLp i = t} :=
  by rfl

@[simp, grind =]
theorem mem_translationSubmodule_iff {V : Type*} {d : ℕ} {u : Config V d} :
    u ∈ translationSubmodule V d ↔ ∃ t : Euc(d), ∀ i : V, u.ofLp i = t := by exact Iff.rfl

/-- Hessian kernel characterization for the translation-invariant distortion energy: the weighted
sum of squared element deformation-gradient norms vanishes iff `u` is a uniform translation. -/
theorem sum_norm_deformationGrad_sq_eq_zero_iff {V E : Type*} [DecidableEq V] [Fintype E] {d : ℕ}
    [NeZero d] {F : SimplicialFormation V E d} {q : V → Euc(d)} {w : E → ℝ}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) (hw : ∀ e : E, 0 < w e)
    {u : Config V d} :
    ∑ e : E, w e * ‖deformationGrad F q u.ofLp e‖ ^ 2 = 0 ↔ u ∈ translationSubmodule V d := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_nonneg (hw e).le (sq_nonneg _),
    mem_translationSubmodule_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨t, ht⟩ e _ ↦ ?_⟩
  · have hF (e : E) : deformationGrad F q u.ofLp e = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (mul_eq_zero.mp (h0 e (Finset.mem_univ e))).resolve_left (hw e).ne'
    obtain ⟨e₀, hall⟩ := exists_global_affine_of_local_affine hconn
      (fun e i hi ↦ eq_deformationGrad_affine_on_elem hq u.ofLp e hi)
      (fun e₁ e₂ _ ↦ by rw [hF e₁, hF e₂])
    refine ⟨u.ofLp (F.verts e₀ 0) -
      (deformationGrad F q u.ofLp e₀).toEuclideanLin (q (F.verts e₀ 0)), fun i ↦ ?_⟩
    have hi := hall i; rw [hF e₀] at hi ⊢; simpa using hi
  · rw [deformationGrad_affine hq (A := 0) (t := t) fun i _ ↦ by simpa using ht i,
      norm_zero, zero_pow two_ne_zero, mul_zero]

theorem mem_translationSubmodule_orthogonal_iff_sum_eq_zero {V : Type*} [Fintype V] {d : ℕ}
    {u : Config V d} :
    u ∈ (translationSubmodule V d)ᗮ ↔ ∑ i : V, u.ofLp i = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun horth ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp ?_, fun hsum v ⟨t, ht⟩ ↦ ?_⟩
  · set s := ∑ i : V, u.ofLp i
    have hv := horth (WithLp.toLp 2 fun _ : V ↦ s) ⟨s, fun _ ↦ rfl⟩
    rwa [PiLp.inner_apply, ← inner_sum] at hv
  · rw [PiLp.inner_apply, show (∑ i : V, ⟪v.ofLp i, u.ofLp i⟫_ℝ) = ∑ i : V, ⟪t, u.ofLp i⟫_ℝ from
      Finset.sum_congr rfl fun i _ ↦ by rw [ht i], ← inner_sum, hsum, inner_zero_right]

/-- A configuration lies in `(translationSubmodule V d)ᗮ` iff its formation centroid vanishes. -/
theorem mem_translationSubmodule_orthogonal_iff {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {u : Config V d} :
    u ∈ (translationSubmodule V d)ᗮ ↔ formationCentroid u = 0 := by
  rw [mem_translationSubmodule_orthogonal_iff_sum_eq_zero, formationCentroid_apply,
    smul_eq_zero_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

/-- Coercivity of the deformation-gradient quadratic form on `(translationSubmodule V d)ᗮ`. -/
theorem exists_coercive_translationSubmodule_orthog {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {d : ℕ} [NeZero d] {F : SimplicialFormation V E d} {q : V → Euc(d)} {w : E → ℝ}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) (hw : ∀ e : E, 0 < w e) :
    ∃ μ > 0, ∀ u ∈ (translationSubmodule V d)ᗮ,
      μ * ‖u‖ ^ 2 ≤ ∑ e : E, w e * ‖deformationGrad F q u.ofLp e‖ ^ 2 := by
  refine exists_coercive_orthog_of_homog (translationSubmodule V d) ?_
    (fun _ ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e).le (sq_nonneg _)) ?_
    (fun u hu ↦ (sum_norm_deformationGrad_sq_eq_zero_iff hq hconn hw).mp hu)
  · rw [show (fun u : Config V d ↦ ∑ e : E, w e * ‖deformationGrad F q u.ofLp e‖ ^ 2) =
        fun u ↦ ∑ e : E, w e * ‖deformationGradCLM F q e u‖ ^ 2 from by
      ext u; simp only [deformationGradCLM_apply]]
    fun_prop
  · intro c u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [show (c • u).ofLp = c • u.ofLp from rfl, deformationGrad_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- The translation-invariant control field `controlField F q w stressT` is globally Lipschitz. -/
theorem exists_lipschitzWith_controlField_stressT {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {d : ℕ} (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (controlField F q w stressT) := by
  let L := (linearControlMap F q w ((2 : ℝ) • LinearMap.id)).toContinuousLinearMap
  have hdecomp : ∀ p : Config V d,
      controlField F q w stressT p = L p + controlField F q w stressT 0 := fun p ↦ by
    have h0 (e : E) : deformationGrad F q (0 : Config V d).ofLp e = 0 := by
      simpa using deformationGrad_smul F q 0 (0 : V → Euc(d)) e
    have helem (e : E) : w e • elemForce F q e (stressT (deformationGrad F q p.ofLp e)) =
        w e • elemForce F q e ((2 : ℝ) • deformationGrad F q p.ofLp e) +
          w e • elemForce F q e (stressT (deformationGrad F q (0 : Config V d).ofLp e)) := by
      have hs : stressT (deformationGrad F q p.ofLp e) = (2 : ℝ) • deformationGrad F q p.ofLp e +
          stressT (deformationGrad F q (0 : Config V d).ofLp e) := by
        rw [stressT_def, stressT_def, projT_def, projT_def, h0 e, zero_sub, smul_sub, smul_neg]
        abel
      rw [hs, elemForce_add, smul_add]
    change controlField F q w stressT p =
      (-∑ e : E, w e • elemForce F q e ((2 : ℝ) • deformationGrad F q p.ofLp e)) +
        controlField F q w stressT 0
    rw [controlField_def, controlField_def]
    simp_rw [helem, Finset.sum_add_distrib, neg_add_rev]; abel
  refine ⟨‖L‖₊, fun p₁ p₂ ↦ ?_⟩
  rw [edist_dist, hdecomp p₁, hdecomp p₂, dist_add_right, ← edist_dist]
  exact L.lipschitzWith p₁ p₂

/-- Existence of a global centroid-preserving trajectory on `ℝ` for the translation-invariant
control law. -/
theorem exists_global_trajectory_psiT {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {d : ℕ} (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (p₀ : Config V d) :
    ∃ p : ℝ → Config V d, p 0 = p₀ ∧
      (∀ t : ℝ, HasDerivAt p (controlField F q w stressT (p t)) t) ∧
      ∀ t : ℝ, formationCentroid (p t) = formationCentroid p₀ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_controlField_stressT F q w
  let p : ℝ → Config V d := fun t ↦ TauCeti.flowOfLipschitz _ hK t p₀
  have hp0 : p 0 = p₀ := Flow.map_zero_apply _ p₀
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (controlField F q w stressT (p t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz hK p₀
  exact ⟨p, hp0, hp_deriv,
    fun t ↦ (formationCentroid_eq_all_time hp_deriv t).trans (congrArg formationCentroid hp0)⟩

/-- Global exponential convergence to the centroid-matched configuration in `manifoldT q` for any
forward solution of the translation-invariant controller with positive weights. -/
theorem tendsto_manifoldT_of_hasDerivAt_stressT {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {d : ℕ} [NeZero d] {F : SimplicialFormation V E d} {q : V → Euc(d)} {w : E → ℝ}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) (hw : ∀ e : E, 0 < w e)
    {p : ℝ → Config V d} (hp : ∀ t ≥ 0, HasDerivAt p (controlField F q w stressT (p t)) t) :
    let pStar : Config V d :=
      WithLp.toLp 2 fun i ↦ q i + (formationCentroid (p 0) - formationCentroid (WithLp.toLp 2 q))
    pStar ∈ manifoldT q ∧ (∀ t ≥ 0, p t - pStar ∈ (translationSubmodule V d)ᗮ) ∧
      (∃ μ > 0, ∀ t ≥ 0, ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ * Real.exp (-2 * μ * t) ∧
        totalEnergy F q w psiT (p t) ≤ totalEnergy F q w psiT (p 0) * Real.exp (-4 * μ * t)) ∧
      Tendsto p atTop (𝓝 pStar) ∧
      Tendsto (fun t ↦ Metric.infDist (p t) (manifoldT q)) atTop (𝓝 0) := by
  obtain ⟨e₀⟩ := (dualGraphConnected_iff.mp hconn).nonempty
  have : Nonempty V := ⟨F.verts e₀ 0⟩
  set c := formationCentroid (p 0) - formationCentroid (WithLp.toLp 2 q)
  set pStar : Config V d := WithLp.toLp 2 fun i ↦ q i + c
  have hpStar_mem : pStar ∈ manifoldT q := mem_manifoldT_iff.mpr ⟨c, fun _ ↦ rfl⟩
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_star : formationCentroid pStar = formationCentroid (p 0) := by
    rw [formationCentroid_apply]
    change (Fintype.card V : ℝ)⁻¹ • ∑ i : V, ((WithLp.toLp 2 q).ofLp i + c) =
      formationCentroid (p 0)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_add,
      ← formationCentroid_apply (WithLp.toLp 2 q),
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    dsimp [c]; abel
  have horth : ∀ t ≥ 0, p t - pStar ∈ (translationSubmodule V d)ᗮ := fun t ht ↦ by
    rw [mem_translationSubmodule_orthogonal_iff, formationCentroid_apply]
    have hsub : (∑ i : V, (p t - pStar).ofLp i) = ∑ i : V, p t i - ∑ i : V, pStar.ofLp i := by
      simp [Finset.sum_sub_distrib]
    have hct := formationCentroid_eq_of_hasDerivWithinAt_controlField
      (fun r hr ↦ (hp r hr).hasDerivWithinAt) ht
    rw [hsub, smul_sub, ← formationCentroid_apply, ← formationCentroid_apply, hct, hc_star,
      sub_self]
  have hdef_sub (x : Config V d) (e : E) :
      deformationGrad F q (x - pStar).ofLp e = deformationGrad F q x.ofLp e - 1 := by
    have hpStar_e : deformationGrad F q pStar.ofLp e = 1 := by
      change deformationGrad F q (fun i ↦ q i + c) e = 1
      rw [deformationGrad_translation, deformationGrad_self hq]
    rw [show (x - pStar).ofLp = x.ofLp - pStar.ofLp from rfl, deformationGrad_sub, hpStar_e]
  have hV_eq (x : Config V d) : totalEnergy F q w psiT x =
      ∑ e : E, w e * ‖deformationGrad F q (x - pStar).ofLp e‖ ^ 2 := by
    rw [totalEnergy_def]; exact Finset.sum_congr rfl fun e _ ↦ by rw [psiT_def, hdef_sub]
  have hinner (x : Config V d) :
      ⟪x - pStar, controlField F q w stressT x⟫_ℝ = -2 * totalEnergy F q w psiT x := by
    rw [real_inner_comm, inner_controlField_eq, totalEnergy_def, Finset.mul_sum]
    have hsum : (∑ e : E, w e *
        ⟪stressT (deformationGrad F q x.ofLp e), deformationGrad F q (x - pStar).ofLp e⟫_ℝ) =
        ∑ e : E, 2 * (w e * psiT (deformationGrad F q x.ofLp e)) :=
      Finset.sum_congr rfl fun e _ ↦ by
        rw [stressT_def, projT_def, hdef_sub, Matrix.frobenius_inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, psiT_def]; ring
    rw [hsum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨μ, hμ_pos, hμ_coerc⟩ := exists_coercive_translationSubmodule_orthog hq hconn hw
  obtain ⟨hdecay, hp_lim, hd_lim⟩ := exp_decay_and_tendsto_of_coercive hpStar_mem hμ_pos
    (totalEnergy_nonneg F q (fun e ↦ (hw e).le) psiT_nonneg)
    (hasFDerivAt_totalEnergy_psiT F q w) hinner hp
    (fun t ht ↦ by rw [hV_eq]; exact hμ_coerc _ (horth t ht))
  exact ⟨hpStar_mem, horth, ⟨μ, hμ_pos, hdecay⟩, hp_lim, hd_lim⟩

/-- Global exponential convergence to `manifoldT q` under reference simplex volume weights. -/
theorem tendsto_manifoldT_volumeWeight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {d : ℕ} [NeZero d] {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) {p : ℝ → Config V d}
    (hp : ∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressT (p t)) t) :
    let pStar : Config V d :=
      WithLp.toLp 2 fun i ↦ q i + (formationCentroid (p 0) - formationCentroid (WithLp.toLp 2 q))
    pStar ∈ manifoldT q ∧ (∀ t ≥ 0, p t - pStar ∈ (translationSubmodule V d)ᗮ) ∧
      (∃ μ > 0, ∀ t ≥ 0, ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ * Real.exp (-2 * μ * t) ∧
        totalEnergy F q (volumeWeight F q) psiT (p t) ≤
          totalEnergy F q (volumeWeight F q) psiT (p 0) * Real.exp (-4 * μ * t)) ∧
      Tendsto p atTop (𝓝 pStar) ∧
      Tendsto (fun t ↦ Metric.infDist (p t) (manifoldT q)) atTop (𝓝 0) :=
  tendsto_manifoldT_of_hasDerivAt_stressT hq hconn (volumeWeight_pos hq) hp

end TranslationConvergence

/-! ### 2. Scaling-Invariant Controller (`Ψ_TS`, `2 ≤ d`): Global Exponential Convergence -/

section ScalingConvergence

/-- Linear subspace `ℳ_TS = {p | ∃ s ∈ ℝ, ∃ t, ∀ i, p_i = s • q_i + t}` of scaled and translated
configurations in `Config V d`. -/
def scalingSubmodule {V : Type*} {d : ℕ} (q : V → Euc(d)) : Submodule ℝ (Config V d) where
  carrier := manifoldTS q
  add_mem' hp₁ hp₂ := by
    obtain ⟨s₁, t₁, h₁⟩ := mem_manifoldTS_iff.mp hp₁
    obtain ⟨s₂, t₂, h₂⟩ := mem_manifoldTS_iff.mp hp₂
    exact mem_manifoldTS_iff.mpr ⟨s₁ + s₂, t₁ + t₂, fun i ↦ by
      simp only [PiLp.add_apply, h₁ i, h₂ i, add_smul]; abel⟩
  zero_mem' := mem_manifoldTS_iff.mpr ⟨0, 0, fun i ↦ by simp⟩
  smul_mem' c _ hp := by
    obtain ⟨s, t, h⟩ := mem_manifoldTS_iff.mp hp
    exact mem_manifoldTS_iff.mpr ⟨c * s, c • t, fun i ↦ by
      simp only [PiLp.smul_apply, h i, smul_add, mul_smul]⟩

theorem scalingSubmodule_def {V : Type*} {d : ℕ} (q : V → Euc(d)) :
    (scalingSubmodule q : Set (Config V d)) = manifoldTS q := by rfl

@[simp, grind =]
theorem mem_scalingSubmodule_iff {V : Type*} {d : ℕ} {q : V → Euc(d)} {p : Config V d} :
    p ∈ scalingSubmodule q ↔ p ∈ manifoldTS q := by exact Iff.rfl

/-- Orthogonality of the scaling-invariant control field to `scalingSubmodule q`. -/
theorem inner_controlField_stressTS_eq_zero_of_mem_scalingSubmodule {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] {d : ℕ} [NeZero d] {F : SimplicialFormation V E d}
    {q : V → Euc(d)} (hq : NonDegenerateReference F q) (w : E → ℝ) (p : Config V d)
    {m : Config V d} (hm : m ∈ scalingSubmodule q) :
    ⟪controlField F q w stressTS p, m⟫_ℝ = 0 := by
  obtain ⟨s, t, hmt⟩ := mem_manifoldTS_iff.mp (mem_scalingSubmodule_iff.mp hm)
  rw [inner_controlField_eq, neg_eq_zero]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hm_def : deformationGrad F q m.ofLp e = s • (1 : Mat(d)) :=
    deformationGrad_affine hq fun i _ ↦ by simpa [toEuclideanLin, Matrix.toLpLin_one] using hmt i
  have hs_proj : projTS (s • (1 : Mat(d))) = s • 1 := by
    have h0 : psiTS (s • (1 : Mat(d))) = 0 := (psiTS_eq_zero_iff _).mpr ⟨s, rfl⟩
    rw [psiTS_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0; exact h0.symm
  rw [hm_def, ← hs_proj, stressTS_def, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
    inner_sub_projTS_fderiv_eq_zero, mul_zero, mul_zero]

/-- Hessian kernel characterization for `psiTS`: in dimension `2 ≤ d`, the total `psiTS` energy
vanishes iff the configuration lies in `scalingSubmodule q`. -/
theorem totalEnergy_psiTS_eq_zero_iff_mem_scalingSubmodule {V E : Type*} [DecidableEq V]
    [Fintype E] {d : ℕ} (hd : 2 ≤ d) {F : SimplicialFormation V E d} {q : V → Euc(d)}
    {w : E → ℝ} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    (hw : ∀ e : E, 0 < w e) {u : Config V d} :
    totalEnergy F q w psiTS u = 0 ↔ u ∈ scalingSubmodule q := by
  rw [totalEnergy_eq_zero_iff_forall F q hw psiTS_nonneg u, mem_scalingSubmodule_iff,
    mem_manifoldTS_iff_forall_psiTS_eq_zero hd hq hconn]

/-- Coercivity of `totalEnergy F q w psiTS` on `(scalingSubmodule q)ᗮ` in dimension `2 ≤ d`. -/
theorem exists_coercive_scalingSubmodule_orthog {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {d : ℕ} (hd : 2 ≤ d) {F : SimplicialFormation V E d} {q : V → Euc(d)}
    {w : E → ℝ} (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F)
    (hw : ∀ e : E, 0 < w e) :
    ∃ μ > 0, ∀ u ∈ (scalingSubmodule q)ᗮ, μ * ‖u‖ ^ 2 ≤ totalEnergy F q w psiTS u := by
  refine exists_coercive_orthog_of_homog (scalingSubmodule q) ?_
    (totalEnergy_nonneg F q (fun e ↦ (hw e).le) psiTS_nonneg) ?_
    (fun u hu ↦ (totalEnergy_psiTS_eq_zero_iff_mem_scalingSubmodule hd hq hconn hw).mp hu)
  · have hpsi : Continuous (psiTS : Mat(d) → ℝ) := contDiff_psiTS.continuous
    rw [show totalEnergy F q w psiTS =
        fun u ↦ ∑ e : E, w e * psiTS (deformationGradCLM F q e u) from by
      ext u; rw [totalEnergy_def]; simp only [deformationGradCLM_apply]]
    fun_prop
  · intro c u; rw [totalEnergy_def, totalEnergy_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [psiTS_eq_frobenius_deviatoric, psiTS_eq_frobenius_deviatoric,
      show (c • u).ofLp = c • u.ofLp from rfl, deformationGrad_smul, Elasticity.deviatoric_smul,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private def stressTSLinearMap (d : ℕ) : Mat(d) →ₗ[ℝ] Mat(d) where
  toFun := stressTS
  map_add' A B := by
    rw [stressTS_def, stressTS_def, stressTS_def, projTS_def, projTS_def, projTS_def,
      scaleTS_def, scaleTS_def, scaleTS_def, Matrix.trace_add, add_div, add_smul]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
  map_smul' c A := by
    rw [stressTS_def, stressTS_def, projTS_def, projTS_def, scaleTS_def, scaleTS_def,
      Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- The scaling-invariant control field `controlField F q w stressTS` is globally Lipschitz. -/
theorem exists_lipschitzWith_controlField_stressTS {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {d : ℕ} (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (controlField F q w stressTS) := by
  let L := (linearControlMap F q w (stressTSLinearMap d)).toContinuousLinearMap
  have heq : controlField F q w stressTS = ⇑L := by ext p i r; rw [controlField_def]; rfl
  exact ⟨‖L‖₊, heq ▸ L.lipschitzWith⟩

/-- Existence of a global centroid-preserving trajectory on `ℝ` for the scaling-invariant
control law. -/
theorem exists_global_trajectory_psiTS {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {d : ℕ} (F : SimplicialFormation V E d) (q : V → Euc(d)) (w : E → ℝ) (p₀ : Config V d) :
    ∃ p : ℝ → Config V d, p 0 = p₀ ∧
      (∀ t : ℝ, HasDerivAt p (controlField F q w stressTS (p t)) t) ∧
      ∀ t : ℝ, formationCentroid (p t) = formationCentroid p₀ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_controlField_stressTS F q w
  let p : ℝ → Config V d := fun t ↦ TauCeti.flowOfLipschitz _ hK t p₀
  have hp0 : p 0 = p₀ := Flow.map_zero_apply _ p₀
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (controlField F q w stressTS (p t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz hK p₀
  exact ⟨p, hp0, hp_deriv,
    fun t ↦ (formationCentroid_eq_all_time hp_deriv t).trans (congrArg formationCentroid hp0)⟩

/-- Global exponential convergence to the orthogonal projection onto `manifoldTS q` in dimension
`2 ≤ d` for any forward solution of the scaling-invariant controller with positive weights. -/
theorem tendsto_manifoldTS_of_hasDerivAt_stressTS {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {d : ℕ} (hd : 2 ≤ d) {F : SimplicialFormation V E d} {q : V → Euc(d)} {w : E → ℝ}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) (hw : ∀ e : E, 0 < w e)
    {p : ℝ → Config V d} (hp : ∀ t ≥ 0, HasDerivAt p (controlField F q w stressTS (p t)) t) :
    let pStar : Config V d := (scalingSubmodule q).starProjection (p 0)
    pStar ∈ manifoldTS q ∧ (∀ t ≥ 0, p t - pStar ∈ (scalingSubmodule q)ᗮ) ∧
      (∃ μ > 0, ∀ t ≥ 0, ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ * Real.exp (-2 * μ * t) ∧
        totalEnergy F q w psiTS (p t) ≤ totalEnergy F q w psiTS (p 0) * Real.exp (-4 * μ * t)) ∧
      Tendsto p atTop (𝓝 pStar) ∧
      Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTS q)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  set P_K : Config V d →L[ℝ] Config V d := (scalingSubmodule q).starProjection
  set pStar : Config V d := P_K (p 0)
  have hpStar_sub : pStar ∈ scalingSubmodule q :=
    Submodule.starProjection_apply_mem (scalingSubmodule q) (p 0)
  have hpStar_mem : pStar ∈ manifoldTS q := mem_scalingSubmodule_iff.mp hpStar_sub
  have hPK_vf (x : Config V d) : P_K (controlField F q w stressTS x) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact fun m hm ↦ (real_inner_comm _ _).trans
      (inner_controlField_stressTS_eq_zero_of_mem_scalingSubmodule hq w x hm)
  have hPK_const : ∀ t ≥ 0, P_K (p t) = pStar := fun t ht ↦ by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ P_K (p r)) (f' := fun _ ↦ 0) (C := 0)
      (fun r hr ↦ by
        have hd0 :=
          (P_K.hasFDerivAt.comp_hasDerivAt r (hp r hr)).hasDerivWithinAt (s := Set.Ici 0)
        simpa [Function.comp_def, hPK_vf (p r)] using hd0)
      (fun _ _ ↦ by simp) (convex_Ici 0) (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
  have horth : ∀ t ≥ 0, p t - pStar ∈ (scalingSubmodule q)ᗮ := fun t ht ↦ by
    rw [← Submodule.starProjection_apply_eq_zero_iff]; change P_K (p t - pStar) = 0
    rw [map_sub, hPK_const t ht, Submodule.starProjection_eq_self_iff.mpr hpStar_sub, sub_self]
  obtain ⟨s₀, t₀, hpStar_eq⟩ := mem_manifoldTS_iff.mp hpStar_mem
  have hpStar_def (e : E) : deformationGrad F q pStar.ofLp e = s₀ • (1 : Mat(d)) :=
    deformationGrad_affine hq fun i _ ↦
      by simpa [toEuclideanLin, Matrix.toLpLin_one] using hpStar_eq i
  have hV_shift (x : Config V d) :
      totalEnergy F q w psiTS (x - pStar) = totalEnergy F q w psiTS x := by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
    rw [totalEnergy_def, totalEnergy_def]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [psiTS_eq_frobenius_deviatoric, psiTS_eq_frobenius_deviatoric,
      show (x - pStar).ofLp = x.ofLp - pStar.ofLp from rfl, deformationGrad_sub, hpStar_def e,
      Elasticity.deviatoric_sub, Elasticity.deviatoric_smul, Elasticity.deviatoric_one,
      smul_zero, sub_zero]
  have hinner (x : Config V d) :
      ⟪x - pStar, controlField F q w stressTS x⟫_ℝ = -2 * totalEnergy F q w psiTS x := by
    rw [inner_sub_left, real_inner_comm (controlField F q w stressTS x) pStar,
      inner_controlField_stressTS_eq_zero_of_mem_scalingSubmodule hq w x hpStar_sub, sub_zero,
      real_inner_comm, inner_controlField_eq, totalEnergy_def, Finset.mul_sum]
    have hsum : (∑ e : E, w e *
        ⟪stressTS (deformationGrad F q x.ofLp e), deformationGrad F q x.ofLp e⟫_ℝ) =
        ∑ e : E, 2 * (w e * psiTS (deformationGrad F q x.ofLp e)) :=
      Finset.sum_congr rfl fun e _ ↦ by
        set M := deformationGrad F q x.ofLp e
        have h1 : ⟪M - projTS M, M⟫_ℝ = psiTS M :=
          calc ⟪M - projTS M, M⟫_ℝ
              = ⟪M - projTS M, (M - projTS M) + projTS M⟫_ℝ := by rw [sub_add_cancel]
            _ = ⟪M - projTS M, M - projTS M⟫_ℝ + ⟪M - projTS M, projTS M⟫_ℝ :=
                inner_add_right _ _ _
            _ = psiTS M := by rw [inner_sub_projTS_fderiv_eq_zero M M, add_zero,
                real_inner_self_eq_norm_sq, psiTS_def]
        rw [stressTS_def, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, h1]; ring
    rw [hsum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨μ, hμ_pos, hμ_coerc⟩ := exists_coercive_scalingSubmodule_orthog hd hq hconn hw
  obtain ⟨hdecay, hp_lim, hd_lim⟩ := exp_decay_and_tendsto_of_coercive hpStar_mem hμ_pos
    (totalEnergy_nonneg F q (fun e ↦ (hw e).le) psiTS_nonneg)
    (hasFDerivAt_totalEnergy_psiTS F q w) hinner hp
    (fun t ht ↦ by rw [← hV_shift]; exact hμ_coerc _ (horth t ht))
  exact ⟨hpStar_mem, horth, ⟨μ, hμ_pos, hdecay⟩, hp_lim, hd_lim⟩

/-- Global exponential convergence to `manifoldTS q` under reference simplex volume weights. -/
theorem tendsto_manifoldTS_volumeWeight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {d : ℕ} (hd : 2 ≤ d) {F : SimplicialFormation V E d} {q : V → Euc(d)}
    (hq : NonDegenerateReference F q) (hconn : DualGraphConnected F) {p : ℝ → Config V d}
    (hp : ∀ t ≥ 0, HasDerivAt p (controlField F q (volumeWeight F q) stressTS (p t)) t) :
    let pStar : Config V d := (scalingSubmodule q).starProjection (p 0)
    pStar ∈ manifoldTS q ∧ (∀ t ≥ 0, p t - pStar ∈ (scalingSubmodule q)ᗮ) ∧
      (∃ μ > 0, ∀ t ≥ 0, ‖p t - pStar‖ ≤ ‖p 0 - pStar‖ * Real.exp (-2 * μ * t) ∧
        totalEnergy F q (volumeWeight F q) psiTS (p t) ≤
          totalEnergy F q (volumeWeight F q) psiTS (p 0) * Real.exp (-4 * μ * t)) ∧
      Tendsto p atTop (𝓝 pStar) ∧
      Tendsto (fun t ↦ Metric.infDist (p t) (manifoldTS q)) atTop (𝓝 0) :=
  tendsto_manifoldTS_of_hasDerivAt_stressTS hd hq hconn (volumeWeight_pos hq) hp

end ScalingConvergence

/-! ### 3. Concrete Planar Two-Simplex Non-Vacuity Witness -/

section PlanarWitness

/-- Four-agent, two-triangle planar simplicial formation sharing edge `{1, 2}`. -/
def twoTriFormation : SimplicialFormation (Fin 4) (Fin 2) 2 where
  verts := ![![0, 1, 2], ![1, 2, 3]]
  covers v := by
    fin_cases v
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨1, 2, rfl⟩

theorem twoTriFormation_def :
    twoTriFormation.verts = ![![(0 : Fin 4), 1, 2], ![1, 2, 3]] := by rfl

@[simp, grind =]
theorem twoTriFormation_verts (e : Fin 2) (k : Fin 3) :
    twoTriFormation.verts e k =
      (![![(0 : Fin 4), 1, 2], ![1, 2, 3]] : Fin 2 → Fin 3 → Fin 4) e k := by rfl

/-- Unit-square planar reference configuration `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`,
`3 ↦ (1, 1)`. -/
def twoTriRef : Fin 4 → Euc(2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

theorem twoTriRef_def : twoTriRef = ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] := by rfl

@[simp, grind =]
theorem twoTriRef_apply (i : Fin 4) (r : Fin 2) : (twoTriRef i).ofLp r =
    (![![(0 : ℝ), 0], ![1, 0], ![0, 1], ![1, 1]] : Fin 4 → Fin 2 → ℝ) i r := by
  fin_cases i <;> rfl

/-- Horizontally stretched non-equilibrium planar initial configuration `0 ↦ (0, 0)`,
`1 ↦ (2, 0)`, `2 ↦ (0, 1)`, `3 ↦ (1, 1)`. -/
def twoTriInit : Config (Fin 4) 2 :=
  WithLp.toLp 2
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

theorem twoTriInit_def : twoTriInit = WithLp.toLp 2 ![WithLp.toLp 2 ![(0 : ℝ), 0],
    WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]] := by rfl

@[simp, grind =]
theorem twoTriInit_apply (i : Fin 4) (r : Fin 2) : (twoTriInit.ofLp i).ofLp r =
    (![![(0 : ℝ), 0], ![2, 0], ![0, 1], ![1, 1]] : Fin 4 → Fin 2 → ℝ) i r := by
  fin_cases i <;> rfl

private lemma affineIndependent_of_det_shapeMatrix_ne_zero {V E : Type*} {d : ℕ}
    {F : SimplicialFormation V E d} {q : V → Euc(d)} {e : E}
    (hdet : (shapeMatrix F q e).det ≠ 0) :
    AffineIndependent ℝ (fun k : Fin (d + 1) ↦ q (F.verts e k)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro c hc x; let v : Fin d → ℝ := fun k ↦ c ⟨k.succ, Fin.succ_ne_zero k⟩
  have hmul : (shapeMatrix F q e).mulVec v = 0 := by
    ext r; have hr := congrArg (fun u : Euc(d) ↦ u.ofLp r) hc; simp only [PiLp.zero_apply] at hr
    have hsum : (∑ y : {k : Fin (d + 1) // k ≠ 0},
        c y * ((q (F.verts e y.1)).ofLp r - (q (F.verts e 0)).ofLp r)) = 0 := by
      simpa [Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using hr
    let equiv : Fin d ≃ {k : Fin (d + 1) // k ≠ 0} :=
      { toFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
        invFun := fun y ↦ y.1.pred y.2
        left_inv := fun k ↦ Fin.pred_succ k
        right_inv := fun y ↦ Subtype.ext (Fin.succ_pred y.1 y.2) }
    rw [← equiv.sum_comp] at hsum
    simpa [equiv, v, Matrix.mulVec, dotProduct, shapeMatrix_apply, mul_comm] using hsum
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  rw [show x = ⟨(x.1.pred x.2).succ, Fin.succ_ne_zero _⟩ from
    Subtype.ext (Fin.succ_pred x.1 x.2).symm]
  exact congrFun hv0 (x.1.pred x.2)

/-- Both simplices of `(twoTriFormation, twoTriRef)` are affinely independent in `ℝ^2`. -/
theorem nonDegenerateReference_twoTri : NonDegenerateReference twoTriFormation twoTriRef := by
  rw [nonDegenerateReference_iff]; intro e; apply affineIndependent_of_det_shapeMatrix_ne_zero
  fin_cases e <;> norm_num [Matrix.det_fin_two, shapeMatrix_apply]

/-- The dual graph of `twoTriFormation` is connected across shared edge `{1, 2}`. -/
theorem dualGraphConnected_twoTri : DualGraphConnected twoTriFormation := by
  rw [dualGraphConnected_iff]
  have hadj : twoTriFormation.dualGraph.Adj 0 1 := by
    rw [SimplicialFormation.dualGraph_adj_iff]
    exact ⟨by decide, Finset.one_lt_card_iff.mpr ⟨1, 2,
      Finset.mem_inter.mpr ⟨twoTriFormation.mem_vertexSet_iff.mpr ⟨1, rfl⟩,
        twoTriFormation.mem_vertexSet_iff.mpr ⟨0, rfl⟩⟩,
      Finset.mem_inter.mpr ⟨twoTriFormation.mem_vertexSet_iff.mpr ⟨2, rfl⟩,
        twoTriFormation.mem_vertexSet_iff.mpr ⟨1, rfl⟩⟩, by decide⟩⟩
  refine ⟨fun a b ↦ ?_⟩; fin_cases a <;> fin_cases b
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- Joint intended-domain non-vacuity of global trajectory existence and exponential convergence
for both `psiT` and `psiTS` on `(twoTriFormation, twoTriRef)` starting strictly outside both
target manifolds. -/
theorem twoTri_global_convergence_nonvacuous :
    NonDegenerateReference twoTriFormation twoTriRef ∧
      DualGraphConnected twoTriFormation ∧
      twoTriInit ∉ manifoldT twoTriRef ∧ twoTriInit ∉ manifoldTS twoTriRef ∧
      (∃ pT : ℝ → Config (Fin 4) 2, pT 0 = twoTriInit ∧
        (∀ t : ℝ, HasDerivAt pT (controlField twoTriFormation twoTriRef
          (volumeWeight twoTriFormation twoTriRef) stressT (pT t)) t) ∧
        ∃ pStar ∈ manifoldT twoTriRef, Tendsto pT atTop (𝓝 pStar) ∧
          Tendsto (fun t ↦ Metric.infDist (pT t) (manifoldT twoTriRef)) atTop (𝓝 0)) ∧
      (∃ pTS : ℝ → Config (Fin 4) 2, pTS 0 = twoTriInit ∧
        (∀ t : ℝ, HasDerivAt pTS (controlField twoTriFormation twoTriRef
          (volumeWeight twoTriFormation twoTriRef) stressTS (pTS t)) t) ∧
        ∃ pStar ∈ manifoldTS twoTriRef, Tendsto pTS atTop (𝓝 pStar) ∧
          Tendsto (fun t ↦ Metric.infDist (pTS t) (manifoldTS twoTriRef)) atTop (𝓝 0)) := by
  have hq := nonDegenerateReference_twoTri
  have hconn := dualGraphConnected_twoTri
  have hnotT : twoTriInit ∉ manifoldT twoTriRef := by
    rw [mem_manifoldT_iff]; rintro ⟨t, ht⟩
    have h0 := congrArg (fun u : Euc(2) ↦ u.ofLp 0) (ht 0)
    have h1 := congrArg (fun u : Euc(2) ↦ u.ofLp 0) (ht 1)
    norm_num [PiLp.add_apply, twoTriInit_apply, twoTriRef_apply] at h0 h1; linarith
  have hnotTS : twoTriInit ∉ manifoldTS twoTriRef := by
    rw [mem_manifoldTS_iff]; rintro ⟨s, t, ht⟩
    have h00 := congrArg (fun u : Euc(2) ↦ u.ofLp 0) (ht 0)
    have h10 := congrArg (fun u : Euc(2) ↦ u.ofLp 0) (ht 1)
    have h01 := congrArg (fun u : Euc(2) ↦ u.ofLp 1) (ht 0)
    have h21 := congrArg (fun u : Euc(2) ↦ u.ofLp 1) (ht 2)
    norm_num [PiLp.add_apply, PiLp.smul_apply, twoTriInit_apply, twoTriRef_apply]
      at h00 h10 h01 h21
    linarith
  obtain ⟨pT, hpT0, hpT_deriv, _⟩ := exists_global_trajectory_psiT twoTriFormation twoTriRef
    (volumeWeight twoTriFormation twoTriRef) twoTriInit
  have hT := tendsto_manifoldT_volumeWeight hq hconn (fun t _ ↦ hpT_deriv t)
  obtain ⟨pTS, hpTS0, hpTS_deriv, _⟩ := exists_global_trajectory_psiTS twoTriFormation twoTriRef
    (volumeWeight twoTriFormation twoTriRef) twoTriInit
  have hTS :=
    tendsto_manifoldTS_volumeWeight (by decide : 2 ≤ 2) hq hconn (fun t _ ↦ hpTS_deriv t)
  exact ⟨hq, hconn, hnotT, hnotTS,
    ⟨pT, hpT0, hpT_deriv, _, hT.1, hT.2.2.2.1, hT.2.2.2.2⟩,
    ⟨pTS, hpTS0, hpTS_deriv, _, hTS.1, hTS.2.2.2.1, hTS.2.2.2.2⟩⟩

end PlanarWitness

end Papers.arxiv_2604_04027

end
