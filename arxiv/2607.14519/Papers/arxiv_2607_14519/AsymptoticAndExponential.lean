module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani,
"State-Dependent Metric Projection Neural Network for Variational Inequalities",
arXiv:2607.14519, https://arxiv.org/abs/2607.14519.
Original paper copyright (c) 2026 Mohammed Alshahrani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_14519.LyapunovStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Sequences

/-!
# Sections 5 and 6: Asymptotic Stability and Exponential Convergence for SD-SPNN

This module formalizes Sections 5 and 6 of
Mohammed Alshahrani, *State-Dependent Metric Projection Neural Network for Variational
Inequalities* (`arXiv:2607.14519`): monotonicity, convexity of
`SOL(F, S)`, characterization of `dV/dt = 0`, asymptotic convergence
to `SOL(F, S)`, strong monotonicity,
local weighted contraction, and local exponential stability.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.14519`):
- `\label{sec:stabII}`, `\label{ass:monotone}`: `IsMonotoneOperatorOn`,
  `convex_setOf_isVariationalInequalitySol`, `isClosed_setOf_isVariationalInequalitySol`.
- `\label{lem:Vdot_zero}`: `inner_sdspnnStep_sub_eq_zero_iff`,
  `deriv_euclidLyapunov_eq_zero_iff`,
  `deriv_euclidLyapunov_eq_zero_iff_isVariationalInequalitySol`.
- `\label{thm:asymptotic}`: `tendsto_infDist_sol_of_isLocallyNonexpansiveOn`.
- `\label{sec:stabIII}`, `\label{ass:strong_monotone}`: `IsStronglyMonotoneOperatorOn`,
  `unique_isVariationalInequalitySol_of_isStronglyMonotoneOperatorOn`.
- `\label{lem:T_contraction}`: `exists_weighted_contraction_of_isStronglyMonotoneOperatorOn`.
- `\label{thm:exponential}`: `exponential_stability_of_isStronglyMonotoneOperatorOn`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2607_14519

/-! ### Section 5: Monotonicity, Equilibrium Invariance, and Asymptotic Stability -/

section AsymptoticStability

variable {n : ℕ}

/-- Assumption 5.1: `F` is monotone on `S`, i.e.,
$\langle F(x) - F(y), x - y \rangle \ge 0$ for all $x, y \in S$. -/
@[expose] def IsMonotoneOperatorOn (S : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪F x - F y, x - y⟫_ℝ

theorem isMonotoneOperatorOn_def (S : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsMonotoneOperatorOn S F = (∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪F x - F y, x - y⟫_ℝ) := rfl
@[simp, grind =]
theorem isMonotoneOperatorOn_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsMonotoneOperatorOn S F ↔ ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪F x - F y, x - y⟫_ℝ := Iff.rfl
theorem IsMonotoneOperatorOn.inner_sub_nonneg {S : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : IsMonotoneOperatorOn S F) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ ⟪F x - F y, x - y⟫_ℝ := hF x hx y hy

/-- Convexity of the variational inequality solution set `SOL(F, S)` under convexity of `S`,
continuity of `F` on `S`, and monotonicity of `F` on `S` (`main.tex:861`). -/
theorem convex_setOf_isVariationalInequalitySol
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conv : Convex ℝ S)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : ContinuousOn F S) (hF_mono : IsMonotoneOperatorOn S F) :
    Convex ℝ {x ∈ S | GameTheory.IsVariationalInequalitySol S F x} := by
  have hmono' : GameTheory.IsMonotoneOperatorOn S F := hF_mono
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hx_mem : a • x₁ + b • x₂ ∈ S := hS_conv hx₁.1 hx₂.1 ha hb hab
  refine ⟨hx_mem, (GameTheory.isVariationalInequalitySol_iff_minty hS_conv hmono' hF_cont).mpr
    ⟨hx_mem, fun w hw ↦ ?_⟩⟩
  have hm₁ : 0 ≤ ⟪F w, w - x₁⟫_ℝ :=
    ((GameTheory.isVariationalInequalitySol_iff_minty hS_conv hmono' hF_cont).mp hx₁.2).2 w hw
  have hm₂ : 0 ≤ ⟪F w, w - x₂⟫_ℝ :=
    ((GameTheory.isVariationalInequalitySol_iff_minty hS_conv hmono' hF_cont).mp hx₂.2).2 w hw
  have hsplit : w - (a • x₁ + b • x₂) = a • (w - x₁) + b • (w - x₂) := by
    calc w - (a • x₁ + b • x₂) = (a + b) • w - (a • x₁ + b • x₂) := by rw [hab, one_smul]
      _ = a • (w - x₁) + b • (w - x₂) := by module
  rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

/-- Closedness of the variational inequality solution set `SOL(F, S)` when `S` is closed and `F`
is continuous on `S`. -/
theorem isClosed_setOf_isVariationalInequalitySol
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_closed : IsClosed S)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : ContinuousOn F S) :
    IsClosed {x ∈ S | GameTheory.IsVariationalInequalitySol S F x} := by
  have heq : {x ∈ S | GameTheory.IsVariationalInequalitySol S F x} =
      S ∩ ⋂ w ∈ S, {x ∈ S | 0 ≤ ⟪F x, w - x⟫_ℝ} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, GameTheory.isVariationalInequalitySol_iff]
    exact ⟨fun ⟨hxS, _, h⟩ ↦ ⟨hxS, fun w hw ↦ ⟨hxS, h w hw⟩⟩,
      fun ⟨hxS, h⟩ ↦ ⟨hxS, hxS, fun w hw ↦ (h w hw).2⟩⟩
  rw [heq]
  refine hS_closed.inter (isClosed_biInter fun w _ ↦ ?_)
  have hcont_sub : Continuous (fun p : ↥S ↦ ⟪F p.1, w - p.1⟫_ℝ) :=
    hF_cont.domRestrict.inner (continuous_const.sub continuous_subtype_val)
  have hcl_sub : IsClosed {p : ↥S | 0 ≤ ⟪F p.1, w - p.1⟫_ℝ} :=
    isClosed_le continuous_const hcont_sub
  have himg : ((↑) : ↥S → EuclideanSpace ℝ (Fin n)) '' {p : ↥S | 0 ≤ ⟪F p.1, w - p.1⟫_ℝ} =
      {x ∈ S | 0 ≤ ⟪F x, w - x⟫_ℝ} := by
    ext x; simp [and_comm]
  rw [← himg]
  exact hS_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcl_sub

/-- Lemma 5.2 (`\label{lem:Vdot_zero}`, geometric characterization): under local nonexpansiveness
of `T := sdspnnStep S α M F` around `xbar` on `U`, for `z ∈ U`,
$\langle z - \bar{x}, T(z) - z \rangle = 0$ if and only if $T(z) = z$. -/
theorem inner_sdspnnStep_sub_eq_zero_iff
    {S : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsLocallyNonexpansiveOn S α M F xbar U) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    ⟪z - xbar, sdspnnStep S α M F z - z⟫_ℝ = 0 ↔ sdspnnStep S α M F z = z := by
  refine ⟨fun hinner ↦ ?_, fun hfix ↦ by rw [hfix, sub_self, inner_zero_right]⟩
  set T := sdspnnStep S α M F
  have hsq_exp : ‖T z - xbar‖ ^ 2 =
      ‖T z - z‖ ^ 2 + 2 * ⟪T z - z, z - xbar⟫_ℝ + ‖z - xbar‖ ^ 2 := by
    rw [show T z - xbar = (T z - z) + (z - xbar) by abel, norm_add_sq_real]
  have hnonexp : ‖T z - xbar‖ ^ 2 ≤ ‖z - xbar‖ ^ 2 := by
    have h1 := hU.2.2.2.2 z hz xbar hU.mem_nhds_self
    rw [hU.2.2.2.1] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hinner' : ⟪T z - z, z - xbar⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hdiff_sq : ‖T z - z‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T z - z)]))

/-- Lemma 5.2 (`\label{lem:Vdot_zero}`, trajectory derivative characterization): along any
forward trajectory `x` on `[0, ∞)` with `0 < lam` and `x t ∈ U` (`0 < t`),
$\frac{d}{dt} V(x(t)) = 0$ if and only if $T(x(t)) = x(t)$. -/
theorem deriv_euclidLyapunov_eq_zero_iff
    {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsLocallyNonexpansiveOn S α M F xbar U) (hlam : 0 < lam)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x (Set.Ici 0))
    {t : ℝ} (ht_pos : 0 < t) (hxtU : x t ∈ U) :
    deriv (fun s ↦ euclidLyapunov xbar (x s)) t = 0 ↔ sdspnnStep S α M F (x t) = x t := by
  have hd_at : HasDerivAt (fun s ↦ euclidLyapunov xbar (x s))
      (lam * ⟪x t - xbar, sdspnnStep S α M F (x t) - x t⟫_ℝ) t :=
    (hasDerivWithinAt_euclidLyapunov hx xbar ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
  rw [hd_at.deriv, mul_eq_zero, or_iff_right hlam.ne']
  exact inner_sdspnnStep_sub_eq_zero_iff hU hxtU

/-- Lemma 5.2 (`\label{lem:Vdot_zero}`, VI equilibrium characterization): along any forward
trajectory `x` on `[0, ∞)` with `0 < lam`, `0 < α`, `(M (x t)).PosDef`, and `x t ∈ U` (`0 < t`),
$\frac{d}{dt} V(x(t)) = 0$ if and only if $x(t)$ solves $\mathrm{VI}(F, S)$. -/
theorem deriv_euclidLyapunov_eq_zero_iff_isVariationalInequalitySol
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {lam α : ℝ} {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsLocallyNonexpansiveOn S α M F xbar U) (hlam : 0 < lam) (hα : 0 < α)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x (Set.Ici 0))
    {t : ℝ} (ht_pos : 0 < t) (hxtU : x t ∈ U) (hMxt : (M (x t)).PosDef) :
    deriv (fun s ↦ euclidLyapunov xbar (x s)) t = 0 ↔
      GameTheory.IsVariationalInequalitySol S F (x t) :=
  (deriv_euclidLyapunov_eq_zero_iff hU hlam hx ht_pos hxtU).trans
    (sdspnnStep_eq_self_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα
      (hx.mem ht_pos.le) hMxt)

private noncomputable def toEuclideanCLMLinearAux (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  map_add' A B := map_add _ A B
  map_smul' c A := map_smul _ c A

private lemma continuousOn_inv_aux {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L) (hM_cont : ContinuousOn M S) :
    ContinuousOn (fun x ↦ (M x)⁻¹) S := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hB.pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hM_cont x hx (ε / L ^ 2) (div_pos hε hL2_pos)
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  have hMy : ‖M y - M x‖ < ε / L ^ 2 := by simpa [dist_eq_norm] using hδ y hy hdist
  rw [dist_eq_norm]
  calc ‖(M y)⁻¹ - (M x)⁻¹‖ ≤ L ^ 2 * ‖M y - M x‖ := hB.norm_inv_sub_inv_le hM hy hx
    _ < L ^ 2 * (ε / L ^ 2) := mul_lt_mul_of_pos_left hMy hL2_pos
    _ = ε := mul_div_cancel₀ ε hL2_pos.ne'

private lemma continuousOn_sdspnnStep_aux {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_cont : ContinuousOn M S) (hF_cont : ContinuousOn F S) (α : ℝ) :
    ContinuousOn (sdspnnStep S α M F) S := by
  have hfwd : ContinuousOn (sdspnnForwardStep α M F) S :=
    continuousOn_id.sub ((continuousOn_const (c := α)).smul
      (((toEuclideanCLMLinearAux n).continuous_of_finiteDimensional.comp_continuousOn
        hM_cont).clm_apply hF_cont))
  have hcomp := (continuousOn_uncurry_sdMetricProj hS_ne hS_closed hS_conv
    (isCompact_setOf_isMetricOperator n L⁻¹ L) (fun _ hQ ↦ posDef_of_isMetricOperator hQ)).comp
    ((continuousOn_inv_aux hM hB hM_cont).prodMk hfwd)
    (fun x hx ↦ ⟨hB.isMetricOperator_inv hM hx, trivial⟩)
  exact hcomp

private lemma tendsto_atTop_sInf_of_antitoneOn {f : ℝ → ℝ}
    (hant : AntitoneOn f (Set.Ici 0)) (hbdd : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ f t) :
    Filter.Tendsto f Filter.atTop (nhds (sInf (f '' Set.Ici 0))) := by
  let L : ℝ := sInf (f '' Set.Ici 0)
  have hne : (f '' Set.Ici (0 : ℝ)).Nonempty := ⟨f 0, 0, le_rfl, rfl⟩
  have hlow : BddBelow (f '' Set.Ici (0 : ℝ)) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := le_trans ht₀ ht
  have hL_le : L ≤ f t := csInf_le hlow ⟨t, ht_nonneg, rfl⟩
  have hft_le : f t ≤ f t₀ := hant ht₀ ht_nonneg ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hL_le)]; linarith

private lemma image_sub_le_mul_of_hasDerivWithinAt_le {f f' : ℝ → ℝ} {C a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hbound : ∀ t ∈ Set.Icc a b, f' t ≤ C) :
    f b ≤ f a + C * (b - a) := by
  let h : ℝ → ℝ := fun t ↦ f t - C * t
  have hh_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt h (f' t - C) (Set.Icc a b) t := fun t ht ↦
    (hf t ht).sub (by simpa using ((hasDerivAt_id t).const_mul C).hasDerivWithinAt)
  have hh_at : ∀ t ∈ interior (Set.Icc a b), HasDerivAt h (f' t - C) t := fun t ht ↦
    (hh_deriv t (interior_subset ht)).hasDerivAt
      (mem_nhds_iff.mpr ⟨interior (Set.Icc a b), interior_subset, isOpen_interior, ht⟩)
  have hant : AntitoneOn h (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (hh_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hh_at t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hh_at t ht).deriv]
        exact sub_nonpos.mpr (hbound t (interior_subset ht))
  have hle : h b ≤ h a := hant ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [h] at hle; linarith

/-- Theorem 5.3: under standing metric regularity, continuity of `F`,
and local nonexpansiveness of `T` around `xbar`, `xbar` is asymptotically stable and every
global forward trajectory starting sufficiently close to `xbar` converges to `SOL(F, S)` in
Euclidean distance. -/
theorem tendsto_infDist_sol_of_isLocallyNonexpansiveOn
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L lam α : ℝ} (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_cont : ContinuousOn F S)
    (hlam : 0 < lam) (hα : 0 < α)
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsLocallyNonexpansiveOn S α M F xbar U) :
    ∃ δ > 0, ∀ {x : ℝ → EuclideanSpace ℝ (Fin n)},
      IsSDSPNNTrajectoryOn S lam α M F x (Set.Ici 0) →
      ‖x 0 - xbar‖ < δ →
      (∀ t ∈ Set.Ici (0 : ℝ), x t ∈ U ∧ ‖x t - xbar‖ ≤ ‖x 0 - xbar‖) ∧
      Filter.Tendsto
        (fun t ↦ Metric.infDist (x t) {z ∈ S | GameTheory.IsVariationalInequalitySol S F z})
        Filter.atTop (nhds 0) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub, hstab⟩ :=
    lyapunov_stability_Ici_of_isLocallyNonexpansiveOn hU hlam
  refine ⟨r₀, hr₀_pos, fun {x} hx hx0 ↦ ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := S ∩ Metric.closedBall xbar r₀
  have hK_comp : IsCompact K := (ProperSpace.isCompact_closedBall xbar r₀).inter_left hS_closed
  have hK_ne : K.Nonempty := ⟨xbar, hU.1, Metric.mem_closedBall_self hr₀_pos.le⟩
  have hxK : ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ K := fun t ht ↦ by
    have hst := hstab hr₀_pos hx (by simpa using hx0) t ht
    exact ⟨hx.mem ht, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hst.2.2.le⟩
  have hxU : ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ U := fun t ht ↦ hr₀_sub (hxK t ht)
  refine ⟨fun t ht ↦ ⟨hxU t ht, (hstab hr₀_pos hx (by simpa using hx0) t ht).2.1⟩, ?_⟩
  let SOL : Set (EuclideanSpace ℝ (Fin n)) :=
    {z ∈ S | GameTheory.IsVariationalInequalitySol S F z}
  let V : ℝ → ℝ := fun t ↦ euclidLyapunov xbar (x t)
  have hV_ant : AntitoneOn V (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦
    antitoneOn_euclidLyapunov_of_isLocallyNonexpansiveOn hU hlam hx
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₁))
      (by rintro _ ⟨s, hs, rfl⟩; exact hxU s (le_trans ht₁ hs.1))
      ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
  have hV_tendsto : Filter.Tendsto V Filter.atTop (nhds (sInf (V '' Set.Ici 0))) :=
    tendsto_atTop_sInf_of_antitoneOn hV_ant fun t _ ↦ euclidLyapunov_nonneg xbar (x t)
  have hT_cont : ContinuousOn (sdspnnStep S α M F) S :=
    continuousOn_sdspnnStep_aux hS_ne hS_closed hS_conv hM hB hM_lip.continuousOn hF_cont α
  let rhs := sdspnnRHS S lam α M F
  have hrhs_cont : ContinuousOn rhs S :=
    (continuousOn_const (c := lam)).smul (hT_cont.sub continuousOn_id)
  obtain ⟨zMax, _, hzMax⟩ := hK_comp.exists_isMaxOn hK_ne
    (continuous_norm.comp_continuousOn (hrhs_cont.mono inter_subset_left))
  let M_rhs : ℝ := max 1 ‖rhs zMax‖
  have hMrhs_pos : 0 < M_rhs := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrhs_bound : ∀ z ∈ K, ‖rhs z‖ ≤ M_rhs := fun z hz ↦ (hzMax hz).trans (le_max_right _ _)
  have hx_lip : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), ‖x s - x t‖ ≤ M_rhs * |s - t| := by
    have hle_of_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ‖x b - x a‖ ≤ M_rhs * (b - a) := by
      intro a b ha hab
      by_cases heq : x b = x a
      · rw [heq, sub_self, norm_zero]; exact mul_nonneg hMrhs_pos.le (sub_nonneg.mpr hab)
      · have hnorm_pos : 0 < ‖x b - x a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        let u : EuclideanSpace ℝ (Fin n) := ‖x b - x a‖⁻¹ • (x b - x a)
        have hu_norm : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hI : Set.Icc a b ⊆ Set.Ici 0 :=
          Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha)
        have hsc := image_sub_le_mul_of_hasDerivWithinAt_le (f := fun t ↦ ⟪u, x t⟫_ℝ)
          (f' := fun t ↦ ⟪u, rhs (x t)⟫_ℝ) (C := M_rhs) hab
          (fun t ht ↦ by
            convert (hasDerivWithinAt_const t (Set.Icc a b) u).inner (𝕜 := ℝ)
              ((hx.hasDerivWithinAt (hI ht)).mono hI) using 1
            simp [rhs])
          (fun t ht ↦ (real_inner_le_norm _ _).trans <| by
            rw [hu_norm, one_mul]; exact hrhs_bound (x t) (hxK t (hI ht)))
        have hinner_eq : ⟪u, x b⟫_ℝ - ⟪u, x a⟫_ℝ = ‖x b - x a‖ := by
          rw [← inner_sub_right]; dsimp only [u]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hnorm_pos.ne', one_mul]
        linarith
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; exact hle_of_le hs hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hle_of_le ht hts
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  have hex_step : ∀ N : ℝ, ∃ t : ℝ, N ≤ t ∧ ε ≤ Metric.infDist (x t) SOL := fun N ↦ by
    obtain ⟨t, htN, hdt⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdt
    exact ⟨t, htN, hdt⟩
  let seq : ℕ → ℝ := Nat.rec (Classical.choose (hex_step 0))
    (fun k prev ↦ Classical.choose (hex_step (max (prev + 1) (k + 1 : ℝ))))
  have hseq_prop : ∀ k : ℕ, (k : ℝ) ≤ seq k ∧ ε ≤ Metric.infDist (x (seq k)) SOL := by
    intro k; induction k with
    | zero => simpa [seq] using Classical.choose_spec (hex_step 0)
    | succ k _ =>
      have hk := Classical.choose_spec (hex_step (max (seq k + 1) (k + 1 : ℝ)))
      have hmax := le_trans (le_max_right (seq k + 1) (k + 1 : ℝ)) hk.1
      refine ⟨by push_cast; linarith, hk.2⟩
  have hseq_nonneg : ∀ k : ℕ, 0 ≤ seq k := fun k ↦ le_trans (Nat.cast_nonneg k) (hseq_prop k).1
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun k ↦ (hseq_prop k).1) tendsto_natCast_atTop_atTop
  obtain ⟨xstar, hxstar_K, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.tendsto_subseq fun k ↦ hxK (seq k) (hseq_nonneg k)
  have hxstar_U : xstar ∈ U := hr₀_sub hxstar_K
  have hxstar_dist : ε ≤ Metric.infDist xstar SOL :=
    ge_of_tendsto' (((Metric.continuous_infDist_pt SOL).tendsto xstar).comp hφ_lim)
      fun j ↦ (hseq_prop (φ j)).2
  have hxstar_not_fix : sdspnnStep S α M F xstar ≠ xstar := fun hfix ↦ by
    have hmem : xstar ∈ SOL := ⟨hxstar_K.1,
      (sdspnnStep_eq_self_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα hxstar_K.1
        (hM xstar hxstar_K.1)).mp hfix⟩
    rw [Metric.infDist_zero_of_mem hmem] at hxstar_dist; linarith
  have hinner_neg : ⟪xstar - xbar, sdspnnStep S α M F xstar - xstar⟫_ℝ < 0 :=
    lt_of_le_of_ne (inner_sdspnnStep_sub_nonpos_of_isLocallyNonexpansiveOn hU hxstar_U)
      fun heq ↦ hxstar_not_fix ((inner_sdspnnStep_sub_eq_zero_iff hU hxstar_U).mp heq)
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ lam * ⟪z - xbar, sdspnnStep S α M F z - z⟫_ℝ
  have hg_neg : g xstar < 0 := mul_neg_of_pos_of_neg hlam hinner_neg
  let η : ℝ := -g xstar / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hg_cont : ContinuousOn g K :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inner
      ((hT_cont.mono inter_subset_left).sub continuousOn_id))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hg_cont xstar hxstar_K (Iio_mem_nhds (by dsimp only [η]; linarith : g xstar < -η)))
  let τ : ℝ := δ₁ / (2 * M_rhs)
  have hτ_pos : 0 < τ := div_pos hδ₁_pos (by positivity)
  rw [Metric.tendsto_atTop] at hφ_lim
  obtain ⟨J, hJ⟩ := hφ_lim (δ₁ / 2) (half_pos hδ₁_pos)
  have hdrop : ∀ j ≥ J, V (seq (φ j) + τ) ≤ V (seq (φ j)) - η * τ := by
    intro j hj
    let t₀ := seq (φ j)
    have ht₀_nonneg : 0 ≤ t₀ := hseq_nonneg (φ j)
    have hI : Set.Icc t₀ (t₀ + τ) ⊆ Set.Ici 0 :=
      Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₀_nonneg)
    have hstep := image_sub_le_mul_of_hasDerivWithinAt_le (f := V)
      (f' := fun s ↦ g (x s)) (C := -η) (a := t₀) (b := t₀ + τ) (by linarith)
      (fun s hs ↦ (hasDerivWithinAt_euclidLyapunov hx xbar (hI hs)).mono hI)
      (fun s hs ↦ ?_)
    · rw [show (t₀ + τ) - t₀ = τ by ring] at hstep; linarith
    · have hs_ball : x s ∈ Metric.ball xstar δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ‖x s - x t₀‖ ≤ M_rhs * |s - t₀| := hx_lip s (hI hs) t₀ ht₀_nonneg
        have h2 : |s - t₀| ≤ τ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
        have h3 : ‖x t₀ - xstar‖ < δ₁ / 2 := by simpa [dist_eq_norm, t₀] using hJ j hj
        have h4 : M_rhs * τ = δ₁ / 2 := by dsimp only [τ]; field_simp [hMrhs_pos.ne']
        have htri : ‖x s - xstar‖ ≤ ‖x s - x t₀‖ + ‖x t₀ - xstar‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x s - x t₀) (x t₀ - xstar)
        nlinarith
      exact (hδ₁_sub ⟨hs_ball, hxK s (hI hs)⟩).le
  have hlim_le : sInf (V '' Set.Ici 0) ≤ sInf (V '' Set.Ici 0) - η * τ :=
    le_of_tendsto_of_tendsto
      (hV_tendsto.comp (tendsto_atTop_add_const_right Filter.atTop τ
        (hseq_tendsto.comp hφ_mono.tendsto_atTop)))
      ((hV_tendsto.comp (hseq_tendsto.comp hφ_mono.tendsto_atTop)).sub_const (η * τ))
      (Filter.eventually_atTop.mpr ⟨J, hdrop⟩)
  nlinarith [mul_pos hη_pos hτ_pos]

end AsymptoticStability

/-! ### Section 6: Strong Monotonicity, Local Contraction, and Exponential Stability -/

section ExponentialStability

variable {n : ℕ}

/-- Assumption 6.1: `F` is strongly monotone on `S` with modulus
$\mu > 0$, i.e., $\langle F(x) - F(y), x - y \rangle \ge \mu \|x - y\|^2$ for all
$x, y \in S$. -/
@[expose] def IsStronglyMonotoneOperatorOn (S : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x ∈ S, ∀ y ∈ S, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ

theorem isStronglyMonotoneOperatorOn_def (S : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    IsStronglyMonotoneOperatorOn S F μ =
      (0 < μ ∧ ∀ x ∈ S, ∀ y ∈ S, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ) := rfl
@[simp, grind =]
theorem isStronglyMonotoneOperatorOn_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ : ℝ} :
    IsStronglyMonotoneOperatorOn S F μ ↔
      0 < μ ∧ ∀ x ∈ S, ∀ y ∈ S, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := Iff.rfl
theorem IsStronglyMonotoneOperatorOn.pos {S : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hF : IsStronglyMonotoneOperatorOn S F μ) : 0 < μ := hF.1
theorem IsStronglyMonotoneOperatorOn.isMonotoneOperatorOn {S : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hF : IsStronglyMonotoneOperatorOn S F μ) : IsMonotoneOperatorOn S F :=
  fun x hx y hy ↦ le_trans (mul_nonneg hF.1.le (sq_nonneg _)) (hF.2 x hx y hy)

/-- Uniqueness of the variational inequality solution under strong monotonicity of `F` on `S`
(`main.tex:978-980`). -/
theorem unique_isVariationalInequalitySol_of_isStronglyMonotoneOperatorOn
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hF_sm : IsStronglyMonotoneOperatorOn S F μ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : GameTheory.IsVariationalInequalitySol S F x₁)
    (hx₂ : GameTheory.IsVariationalInequalitySol S F x₂) : x₁ = x₂ :=
  GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    (GameTheory.IsStronglyMonotoneOperatorOn.isStrictlyMonotoneOperatorOn hF_sm.2 hF_sm.1) hx₁ hx₂

/-- Lemma 6.2: under uniform metric boundedness, Lipschitz
continuity of `F` and `M`, strong monotonicity of `F` with modulus `μ > 0`, and
`0 < α < 2 * μ / (L * K ^ 2)`, the projected step map `T := sdspnnStep S α M F` is a local
strict contraction around `xbar` in the `M(xbar)⁻¹`-weighted norm. -/
theorem exists_weighted_contraction_of_isStronglyMonotoneOperatorOn
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L K K_M μ α : ℝ} (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hF_lip : IsLipschitzOn S F K) (hM_lip : IsLipschitzOn S M K_M)
    (hF_sm : IsStronglyMonotoneOperatorOn S F μ)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : GameTheory.IsVariationalInequalitySol S F xbar)
    (hα_pos : 0 < α) (hα_lt : α < 2 * μ / (L * K ^ 2)) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ₀ > 0,
      ∀ x ∈ S, ‖x - xbar‖ < δ₀ →
        sdMetricNorm (M xbar)⁻¹ (sdspnnStep S α M F x - xbar) ≤
          ρ * sdMetricNorm (M xbar)⁻¹ (x - xbar) := by
  by_cases hS_sub : ∀ y ∈ S, y = xbar
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, fun x hx _ ↦ ?_⟩
    rw [hS_sub x hx, sub_self, sdMetricNorm_zero, mul_zero,
      (sdspnnStep_eq_self_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα_pos hxbar.mem
        (hM xbar hxbar.mem)).mpr hxbar, sub_self, sdMetricNorm_zero]
  · push Not at hS_sub
    obtain ⟨y₀, hy₀S, hy₀_ne⟩ := hS_sub
    have hy₀_norm_pos : 0 < ‖y₀ - xbar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy₀_ne)
    have hμ_le_K : μ ≤ K := by
      have hsm := hF_sm.2 y₀ hy₀S xbar hxbar.mem
      have hcs : ⟪F y₀ - F xbar, y₀ - xbar⟫_ℝ ≤ K * ‖y₀ - xbar‖ ^ 2 :=
        (real_inner_le_norm _ _).trans <| by
          simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right
            (hF_lip.2 y₀ hy₀S xbar hxbar.mem) (norm_nonneg (y₀ - xbar))
      nlinarith [sq_pos_of_pos hy₀_norm_pos]
    have hL_pos : 0 < L := hB.pos
    have hK_pos : 0 < K := hF_lip.1
    have hLK2_pos : 0 < L * K ^ 2 := by positivity
    let c₀ : ℝ := 2 * α * μ - α ^ 2 * L * K ^ 2
    have hc₀_pos : 0 < c₀ := by
      have hmul : α * (L * K ^ 2) < 2 * μ := (lt_div_iff₀ hLK2_pos).mp hα_lt
      dsimp only [c₀]; nlinarith
    have hc₀_lt_L : c₀ < L := by
      have hquad : c₀ ≤ μ ^ 2 / (L * K ^ 2) := by
        have hsq : 0 ≤ L * K ^ 2 * (α - μ / (L * K ^ 2)) ^ 2 := by positivity
        have hid : μ ^ 2 / (L * K ^ 2) - L * K ^ 2 * (α - μ / (L * K ^ 2)) ^ 2 = c₀ := by
          dsimp only [c₀]; field_simp [hLK2_pos.ne']; ring
        linarith
      have hμ2 : μ ^ 2 / (L * K ^ 2) ≤ 1 / L := by
        have h1 : μ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hF_sm.1.le hμ_le_K 2
        have h2 : μ ^ 2 / (L * K ^ 2) ≤ K ^ 2 / (L * K ^ 2) :=
          div_le_div_of_nonneg_right h1 hLK2_pos.le
        have h3 : K ^ 2 / (L * K ^ 2) = 1 / L := by field_simp [hL_pos.ne', hK_pos.ne']
        linarith
      have h1L : 1 / L < L := by rw [div_lt_iff₀ hL_pos]; nlinarith [hB.one_lt]
      linarith
    let q₀ : ℝ := 1 - c₀ / L
    have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; rw [sub_pos, div_lt_one hL_pos]; exact hc₀_lt_L
    have hq₀_lt_one : q₀ < 1 := by dsimp only [q₀]; have := div_pos hc₀_pos hL_pos; linarith
    have hsq_step : ∀ x ∈ S,
        sdMetricNorm (M x)⁻¹ (sdspnnStep S α M F x - xbar) ^ 2 ≤
          q₀ * sdMetricNorm (M x)⁻¹ (x - xbar) ^ 2 := by
      intro x hx
      have hdiss := sdMetricNorm_sdspnnStep_sub_sol_sq_le hS_ne hS_closed hS_conv hα_pos
        (hM x hx) hxbar
      have hsm := hF_sm.2 x hx xbar hxbar.mem
      have hFx_sq : sdMetricNorm (M x) (F x - F xbar) ^ 2 ≤ L * K ^ 2 * ‖x - xbar‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (sdMetricNorm_nonneg _ _)
          (hB.sdMetricNorm_le_sqrt_mul_norm hM hx (F x - F xbar)) 2
        rw [mul_pow, Real.sq_sqrt hL_pos.le] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hF_lip.2 x hx xbar hxbar.mem) 2
        rw [mul_pow] at h2; nlinarith
      have hsub_c₀ : sdMetricNorm (M x)⁻¹ (sdspnnStep S α M F x - xbar) ^ 2 ≤
          sdMetricNorm (M x)⁻¹ (x - xbar) ^ 2 - c₀ * ‖x - xbar‖ ^ 2 := by
        dsimp only [c₀]; nlinarith [sq_nonneg α]
      have hx_inv_sq : sdMetricNorm (M x)⁻¹ (x - xbar) ^ 2 ≤ L * ‖x - xbar‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (sdMetricNorm_nonneg _ _)
          (hB.sdMetricNorm_inv_le_sqrt_mul_norm hM hx (x - xbar)) 2
        rwa [mul_pow, Real.sq_sqrt hL_pos.le] at h1
      have hc₀_div : (c₀ / L) * sdMetricNorm (M x)⁻¹ (x - xbar) ^ 2 ≤ c₀ * ‖x - xbar‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hx_inv_sq (div_nonneg hc₀_pos.le hL_pos.le)
        have h2 : c₀ / L * (L * ‖x - xbar‖ ^ 2) = c₀ * ‖x - xbar‖ ^ 2 := by field_simp [hL_pos.ne']
        linarith
      dsimp only [q₀]; linarith
    let sq_q₀ : ℝ := Real.sqrt q₀
    have hsq_q₀_pos : 0 < sq_q₀ := Real.sqrt_pos.mpr hq₀_pos
    have hsq_q₀_lt_one : sq_q₀ < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq₀_pos.le hq₀_lt_one
    let ρ : ℝ := (1 + sq_q₀) / 2
    let δ₀ : ℝ := (1 - sq_q₀) / (2 * L ^ 3 * K_M * sq_q₀)
    have hKM_pos : 0 < K_M := hM_lip.1
    refine ⟨ρ, ⟨by dsimp only [ρ]; linarith, by dsimp only [ρ]; linarith⟩,
      δ₀, div_pos (by linarith) (by positivity), fun x hx hx_ball ↦ ?_⟩
    let d : ℝ := 1 + L ^ 3 * K_M * ‖x - xbar‖
    have hd_pos : 0 < d := by dsimp only [d]; have := norm_nonneg (x - xbar); positivity
    have hdist1 := hB.sdMetricNorm_inv_base_sq_le hM hx hxbar.mem hKM_pos.le
      (hM_lip.2 x hx xbar hxbar.mem) (sdspnnStep S α M F x - xbar)
    have hdist2 := hB.sdMetricNorm_inv_sq_le hM hx hxbar.mem hKM_pos.le
      (hM_lip.2 x hx xbar hxbar.mem) (x - xbar)
    have hsq_comb : sdMetricNorm (M xbar)⁻¹ (sdspnnStep S α M F x - xbar) ^ 2 ≤
        (d * sq_q₀ * sdMetricNorm (M xbar)⁻¹ (x - xbar)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq₀_pos.le]
      have hmul := hdist1.trans (mul_le_mul_of_nonneg_left
        ((hsq_step x hx).trans (mul_le_mul_of_nonneg_left hdist2 hq₀_pos.le)) hd_pos.le)
      linarith [show d * (q₀ * (d * sdMetricNorm (M xbar)⁻¹ (x - xbar) ^ 2)) =
        d ^ 2 * sq_q₀ ^ 2 * sdMetricNorm (M xbar)⁻¹ (x - xbar) ^ 2 by
        rw [Real.sq_sqrt hq₀_pos.le]; ring]
    have hnorm_comb : sdMetricNorm (M xbar)⁻¹ (sdspnnStep S α M F x - xbar) ≤
        d * sq_q₀ * sdMetricNorm (M xbar)⁻¹ (x - xbar) := by
      have hrhs_nn : 0 ≤ d * sq_q₀ * sdMetricNorm (M xbar)⁻¹ (x - xbar) :=
        mul_nonneg (mul_nonneg hd_pos.le hsq_q₀_pos.le) (sdMetricNorm_nonneg _ _)
      nlinarith [sdMetricNorm_nonneg (M xbar)⁻¹ (sdspnnStep S α M F x - xbar)]
    have hd_le : d * sq_q₀ ≤ ρ := by
      have h1 : d < 1 + L ^ 3 * K_M * δ₀ := by
        have hm := mul_lt_mul_of_pos_left hx_ball (mul_pos (pow_pos hL_pos 3) hKM_pos)
        dsimp only [d]; linarith
      have h2 : (1 + L ^ 3 * K_M * δ₀) * sq_q₀ = ρ := by
        dsimp only [δ₀, ρ]; field_simp [hL_pos.ne', hKM_pos.ne', hsq_q₀_pos.ne']; ring
      nlinarith
    exact hnorm_comb.trans (mul_le_mul_of_nonneg_right hd_le (sdMetricNorm_nonneg _ _))

private lemma hasDerivWithinAt_weightedLyapunov {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x I) (xbar : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ weightedLyapunov Q xbar (x s))
      (lam * sdMetricInner Q (x t - xbar) (sdspnnStep S α M F (x t) - x t)) I t := by
  let Qclm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q
  have hu : HasDerivWithinAt (fun s ↦ x s - xbar) (sdspnnRHS S lam α M F (x t)) I t :=
    (hx.hasDerivWithinAt ht).sub_const xbar
  have hQu : HasDerivWithinAt (fun s ↦ Qclm (x s - xbar))
      (Qclm (sdspnnRHS S lam α M F (x t))) I t :=
    Qclm.hasFDerivAt.comp_hasDerivWithinAt t hu
  have hinner : HasDerivWithinAt (fun s ↦ sdMetricInner Q (x s - xbar) (x s - xbar))
      (⟪x t - xbar, Qclm (sdspnnRHS S lam α M F (x t))⟫_ℝ +
        ⟪sdspnnRHS S lam α M F (x t), Qclm (x t - xbar)⟫_ℝ) I t := hu.inner (𝕜 := ℝ) hQu
  have hsym : ⟪sdspnnRHS S lam α M F (x t), Qclm (x t - xbar)⟫_ℝ =
      ⟪x t - xbar, Qclm (sdspnnRHS S lam α M F (x t))⟫_ℝ := sdMetricInner_symm_of_posDef hQ _ _
  have hmul := hinner.const_mul (1 / 2 : ℝ)
  have heq_fn : (fun s ↦ (1 / 2 : ℝ) * sdMetricInner Q (x s - xbar) (x s - xbar)) =
      (fun s ↦ weightedLyapunov Q xbar (x s)) := by
    ext s; rw [weightedLyapunov_apply, sdMetricNorm_sq hQ]
  have heq_der : (1 / 2 : ℝ) * (⟪x t - xbar, Qclm (sdspnnRHS S lam α M F (x t))⟫_ℝ +
      ⟪sdspnnRHS S lam α M F (x t), Qclm (x t - xbar)⟫_ℝ) =
      lam * sdMetricInner Q (x t - xbar) (sdspnnStep S α M F (x t) - x t) := by
    dsimp only [Qclm]
    rw [hsym, sdspnnRHS_apply, sdspnnField_apply, map_smul, real_inner_smul_right,
      ← sdMetricInner_def]; ring
  rwa [heq_fn, heq_der] at hmul

/-- Theorem 6.3: under uniform metric boundedness, Lipschitz
continuity of `F` and `M`, strong monotonicity of `F` with modulus `μ > 0`, and
`0 < α < 2 * μ / (L * K ^ 2)`, the unique equilibrium `xbar` is locally exponentially stable
in both the `M(xbar)⁻¹`-weighted norm and the Euclidean norm. -/
theorem exponential_stability_of_isStronglyMonotoneOperatorOn
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L K K_M μ lam α : ℝ} (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hF_lip : IsLipschitzOn S F K) (hM_lip : IsLipschitzOn S M K_M)
    (hF_sm : IsStronglyMonotoneOperatorOn S F μ)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : GameTheory.IsVariationalInequalitySol S F xbar)
    (hlam : 0 < lam) (hα_pos : 0 < α) (hα_lt : α < 2 * μ / (L * K ^ 2)) :
    ∃ γ > 0, ∃ δ > 0,
      ∀ {x : ℝ → EuclideanSpace ℝ (Fin n)},
        IsSDSPNNTrajectoryOn S lam α M F x (Set.Ici 0) →
        ‖x 0 - xbar‖ < δ →
        ∀ t ∈ Set.Ici (0 : ℝ),
          sdMetricNorm (M xbar)⁻¹ (x t - xbar) ≤
            sdMetricNorm (M xbar)⁻¹ (x 0 - xbar) * Real.exp (-γ * t) ∧
          ‖x t - xbar‖ ≤ L * ‖x 0 - xbar‖ * Real.exp (-γ * t) := by
  obtain ⟨ρ, hρ, δ₀, hδ₀_pos, hcontr⟩ :=
    exists_weighted_contraction_of_isStronglyMonotoneOperatorOn hS_ne hS_closed hS_conv hM hB
      hF_lip hM_lip hF_sm hxbar hα_pos hα_lt
  let Q : Matrix (Fin n) (Fin n) ℝ := (M xbar)⁻¹
  have hQ : Q.PosDef := (hM xbar hxbar.mem).inv
  have hL_pos : 0 < L := hB.pos
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hnorm_le_Q : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖z - xbar‖ ≤ Real.sqrt L * sdMetricNorm Q (z - xbar) := fun z ↦ by
    have h1 := hB.one_div_sqrt_mul_norm_le_sdMetricNorm_inv hM hxbar.mem (z - xbar)
    have h2 := mul_le_mul_of_nonneg_left h1 hsqL_pos.le
    have h3 : Real.sqrt L * (1 / Real.sqrt L * ‖z - xbar‖) = ‖z - xbar‖ := by
      field_simp [hsqL_pos.ne']
    linarith
  have hQ_le_norm : ∀ z : EuclideanSpace ℝ (Fin n),
      sdMetricNorm Q (z - xbar) ≤ Real.sqrt L * ‖z - xbar‖ :=
    fun z ↦ hB.sdMetricNorm_inv_le_sqrt_mul_norm hM hxbar.mem (z - xbar)
  let W : EuclideanSpace ℝ (Fin n) → ℝ := weightedLyapunov Q xbar
  have hdiss_pt : ∀ z ∈ S, ‖z - xbar‖ < δ₀ →
      sdMetricInner Q (z - xbar) (sdspnnStep S α M F z - z) ≤ -2 * (1 - ρ) * W z := by
    intro z hz hz_ball
    have hcs : sdMetricInner Q (z - xbar) (sdspnnStep S α M F z - xbar) ≤
        ρ * sdMetricNorm Q (z - xbar) ^ 2 := by
      calc sdMetricInner Q (z - xbar) (sdspnnStep S α M F z - xbar)
          ≤ |sdMetricInner Q (z - xbar) (sdspnnStep S α M F z - xbar)| := le_abs_self _
        _ ≤ sdMetricNorm Q (z - xbar) * sdMetricNorm Q (sdspnnStep S α M F z - xbar) :=
            abs_sdMetricInner_le hQ _ _
        _ ≤ sdMetricNorm Q (z - xbar) * (ρ * sdMetricNorm Q (z - xbar)) :=
            mul_le_mul_of_nonneg_left (hcontr z hz hz_ball) (sdMetricNorm_nonneg _ _)
        _ = ρ * sdMetricNorm Q (z - xbar) ^ 2 := by ring
    dsimp only [W]
    rw [show sdspnnStep S α M F z - z = (sdspnnStep S α M F z - xbar) - (z - xbar) by abel,
      sdMetricInner_sub_right, ← sdMetricNorm_sq hQ, weightedLyapunov_apply]
    linarith
  let γ : ℝ := lam * (1 - ρ)
  let δ : ℝ := δ₀ / (L + 1)
  have hγ_pos : 0 < γ := mul_pos hlam (sub_pos.mpr hρ.2)
  have hδ_pos : 0 < δ := div_pos hδ₀_pos (by linarith)
  refine ⟨γ, hγ_pos, δ, hδ_pos, fun {x} hx hx0 ↦ ?_⟩
  let rW : ℝ := W (x 0)
  have hW_to_ball : ∀ z : EuclideanSpace ℝ (Fin n), W z ≤ rW → ‖z - xbar‖ < δ₀ := by
    intro z hzW
    have hnorm_sq : ‖z - xbar‖ ^ 2 ≤ 2 * L * W z := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_Q z) 2
      rw [mul_pow, Real.sq_sqrt hL_pos.le] at h1
      dsimp only [W]; rw [weightedLyapunov_apply]; linarith
    have hrW_lt : 2 * L * rW < δ₀ ^ 2 := by
      have h1 : rW ≤ (1 / 2 : ℝ) * L * ‖x 0 - xbar‖ ^ 2 := by
        have h2 := pow_le_pow_left₀ (sdMetricNorm_nonneg _ _) (hQ_le_norm (x 0)) 2
        rw [mul_pow, Real.sq_sqrt hL_pos.le] at h2
        dsimp only [rW, W]; rw [weightedLyapunov_apply]; linarith
      have h2 : L * δ < δ₀ := by
        dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      have h3 : (L * ‖x 0 - xbar‖) ^ 2 < δ₀ ^ 2 :=
        pow_lt_pow_left₀ (by nlinarith) (by positivity) (by decide)
      nlinarith
    have hsq_lt : ‖z - xbar‖ ^ 2 < δ₀ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (z - xbar)]
  have hstay_W : ∀ t ∈ Set.Ici (0 : ℝ), W (x t) ≤ rW := by
    intro T hT; by_contra! hbad
    let E : Set ℝ := {t ∈ Set.Icc 0 T | rW < W (x t)}
    have hE_ne : E.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hbad⟩
    have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_star : ℝ := sInf E
    have ht_star_nonneg : 0 ≤ t_star := le_csInf hE_ne fun t ht ↦ ht.1.1
    have ht_star_le_T : t_star ≤ T := (csInf_le hE_bdd ⟨⟨hT, le_rfl⟩, hbad⟩).trans le_rfl
    have ht_star_mem : t_star ∈ Set.Icc 0 T := ⟨ht_star_nonneg, ht_star_le_T⟩
    have hbefore : ∀ s ∈ Set.Ico 0 t_star, W (x s) ≤ rW := fun s hs ↦ by
      by_contra! hgt
      exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hs.1, hs.2.le.trans ht_star_le_T⟩, hgt⟩) hs.2
    have hW_le_rW : W (x t_star) ≤ rW := by
      by_cases ht₀ : t_star = 0
      · simp [ht₀, rW]
      · have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_nonneg (Ne.symm ht₀)
        have hcont_at : ContinuousAt (fun s ↦ W (x s)) t_star :=
          ((hasDerivWithinAt_weightedLyapunov hQ hx xbar ht_star_nonneg).hasDerivAt
            (Ici_mem_nhds ht_star_pos)).continuousAt
        refine le_of_tendsto (hcont_at.continuousWithinAt (s := Set.Iio t_star)) ?_
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds ht_star_pos))
          self_mem_nhdsWithin] with s hs
        exact hbefore s hs
    have hW_star_lt : ‖x t_star - xbar‖ < δ₀ := hW_to_ball _ hW_le_rW
    have hnorm_cont : ContinuousOn (fun t ↦ ‖x t - xbar‖) (Set.Icc 0 T) :=
      ((hx.continuousOn.mono Set.Icc_subset_Ici_self).sub continuousOn_const).norm
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hnorm_cont t_star ht_star_mem (Iio_mem_nhds hW_star_lt))
    obtain ⟨t₁, ht₁E, _⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right t_star hδ₂_pos)
    have hI₁ : Set.Icc 0 t₁ ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have hW_ant : AntitoneOn (fun t ↦ W (x t)) (Set.Icc 0 t₁) := by
      have hd_at : ∀ t ∈ interior (Set.Icc 0 t₁),
          HasDerivAt (fun s ↦ W (x s))
            (lam * sdMetricInner Q (x t - xbar) (sdspnnStep S α M F (x t) - x t)) t := by
        intro t ht
        have hd0 := (hasDerivWithinAt_weightedLyapunov hQ hx xbar (hI₁ (interior_subset ht))).mono
          hI₁
        exact hd0.hasDerivAt
          (mem_nhds_iff.mpr ⟨interior (Set.Icc 0 t₁), interior_subset, isOpen_interior, ht⟩)
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
        (fun t ht ↦ ((hasDerivWithinAt_weightedLyapunov hQ hx xbar (hI₁ ht)).mono
          hI₁).continuousWithinAt)
        (fun t ht ↦ (hd_at t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hd_at t ht).deriv]
      have hs_mem : t ∈ Set.Icc 0 t₁ := interior_subset ht
      have hx_ball : ‖x t - xbar‖ < δ₀ := by
        by_cases hst : t < t_star
        · exact hW_to_ball _ (hbefore t ⟨hs_mem.1, hst⟩)
        · push Not at hst
          have hs_ball : t ∈ Metric.ball t_star δ₂ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
            linarith [hs_mem.2]
          exact hδ₂_sub ⟨hs_ball, hs_mem.1, hs_mem.2.trans ht₁E.1.2⟩
      have hdiss := hdiss_pt (x t) (hx.mem (hI₁ hs_mem)) hx_ball
      have hW_nonneg : 0 ≤ W (x t) := weightedLyapunov_nonneg Q xbar (x t)
      exact mul_nonpos_of_nonneg_of_nonpos hlam.le (hdiss.trans (by nlinarith [hρ.2]))
    exact not_lt_of_ge (hW_ant ⟨le_rfl, ht₁E.1.1⟩ ⟨ht₁E.1.1, le_rfl⟩ ht₁E.1.1) ht₁E.2
  have hstay_ball : ∀ t ∈ Set.Ici (0 : ℝ), ‖x t - xbar‖ < δ₀ := fun t ht ↦
    hW_to_ball _ (hstay_W t ht)
  intro t ht
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (f := fun s ↦ W (x s))
    (f' := fun s ↦ lam * sdMetricInner Q (x s - xbar) (sdspnnStep S α M F (x s) - x s))
    (δ := W (x 0)) (K := -2 * γ) (ε := 0) (a := 0) (b := t)
    (fun s hs ↦ ((hasDerivWithinAt_weightedLyapunov hQ hx xbar hs.1).mono
      Set.Icc_subset_Ici_self).continuousWithinAt)
    (fun s hs r hr ↦ by
      have hd : HasDerivWithinAt (fun u ↦ W (x u))
          (lam * sdMetricInner Q (x s - xbar) (sdspnnStep S α M F (x s) - x s))
          (Set.Ioi s) s :=
        (hasDerivWithinAt_weightedLyapunov hQ hx xbar hs.1).mono
          (fun u hu ↦ le_trans hs.1 (le_of_lt hu))
      have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono s fun u hu ↦ ⟨hu, ne_of_gt hu⟩)
      refine ((hslope.eventually (Iio_mem_nhds hr)).and self_mem_nhdsWithin).frequently.mono
        fun u ⟨hu1, _⟩ ↦ by simpa [slope_def_field, div_eq_inv_mul, mul_comm] using hu1)
    le_rfl
    (fun s hs ↦ by
      have hdiss := hdiss_pt (x s) (hx.mem hs.1) (hstay_ball s hs.1)
      have hmul := mul_le_mul_of_nonneg_left hdiss hlam.le
      have hcoeff : lam * (-2 * (1 - ρ) * W (x s)) = (-2 * γ) * W (x s) + 0 := by
        dsimp only [γ]; ring
      linarith)
    t ⟨ht, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at hgron
  have hQ_exp : sdMetricNorm Q (x t - xbar) ≤
      sdMetricNorm Q (x 0 - xbar) * Real.exp (-γ * t) := by
    dsimp only [W] at hgron; rw [weightedLyapunov_apply, weightedLyapunov_apply] at hgron
    have hexp : Real.exp (-2 * γ * t) = Real.exp (-γ * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsq : sdMetricNorm Q (x t - xbar) ^ 2 ≤
        (sdMetricNorm Q (x 0 - xbar) * Real.exp (-γ * t)) ^ 2 := by rw [mul_pow, ← hexp]; linarith
    have hrhs_nn : 0 ≤ sdMetricNorm Q (x 0 - xbar) * Real.exp (-γ * t) :=
      mul_nonneg (sdMetricNorm_nonneg _ _) (Real.exp_pos _).le
    nlinarith [sdMetricNorm_nonneg Q (x t - xbar)]
  refine ⟨hQ_exp, ?_⟩
  calc ‖x t - xbar‖ ≤ Real.sqrt L * sdMetricNorm Q (x t - xbar) := hnorm_le_Q (x t)
    _ ≤ Real.sqrt L * (sdMetricNorm Q (x 0 - xbar) * Real.exp (-γ * t)) :=
        mul_le_mul_of_nonneg_left hQ_exp hsqL_pos.le
    _ ≤ Real.sqrt L * ((Real.sqrt L * ‖x 0 - xbar‖) * Real.exp (-γ * t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hQ_le_norm (x 0)) (Real.exp_pos _).le) hsqL_pos.le
    _ = (Real.sqrt L * Real.sqrt L) * ‖x 0 - xbar‖ * Real.exp (-γ * t) := by ring
    _ = L * ‖x 0 - xbar‖ * Real.exp (-γ * t) := by rw [Real.mul_self_sqrt hL_pos.le]

end ExponentialStability

end Papers.arxiv_2607_14519
