module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiseok Chae, Donghwan Kim, "Understanding
   Schedule-Free Methods in Nonconvex Optimization: Rate Guarantees and Escaping Saddles",
   arXiv:2607.09167 (v1), https://arxiv.org/abs/2607.09167. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.PseudoHyperbolicSaddle
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_09167.Defs
public import Papers.arxiv_2607_09167.NonautoDynamics
public import Papers.arxiv_2607_09167.ScheduleAndLyapunov
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Example

import PaperLib.Dynamics.NonautonomousDichotomy.CenterStableAvoidance
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Strict Saddle Avoidance for Schedule-Free Gradient Descent (`SF-GD`)

Formalization of Section 5 (`Schedule-Free Methods Avoid Strict Saddle Points`) and Appendix G
(`SF-GD as a Nonautonomous Dynamical System`) of Chae and Kim (`arXiv:2607.09167v1`), building on
`Papers.arxiv_2607_09167.NonautoDynamics`, proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using the nonautonomous center-stable avoidance theorem from
`PaperLib.Dynamics.NonautonomousDichotomy.CenterStableAvoidance`.

## Main declarations

* Spectral characterization and intended-domain non-vacuity of strict saddles:
  `isStrictSaddle_iff_exists_neg_eigenvalue` and `cosAddHalfSq_joint_nonvacuity`.
* Non-uniform pseudo-hyperbolicity of strict saddles:
  `isNPHUnstableFixedPoint_conj_linearIsometryEquiv`, `strictSaddle_isNPHUnstableFixedPoint`, and
  `strictSaddle_isNPHUnstableFixedPoint_euc`.
* Schedule decay and Defazio specialization: `tendsto_avgRate_warmupLr_zero` and
  `inactivePhaseEnd_defazio_one` (building on `inactiveThreshold` and `inactivePhaseEnd` from
  `Papers.arxiv_2607_09167.ScheduleAndLyapunov`).
* Almost-sure strict-saddle avoidance for one-time perturbed `SF-GD`: `gdStep`, `gdIter`,
  `perturbedSfgd_eq_gdIter_of_le`, `perturbedSfgd_post_kick_orbit`,
  `one_time_perturbed_sfgd_avoids_strict_saddles`,
  `one_time_perturbed_sfgd_avoids_strict_saddles_warmup`,
  `one_time_perturbed_sfgd_avoids_strict_saddles_no_warmup`, and
  `one_time_perturbed_sfgd_avoids_strict_saddles_warmup_one`.

## Source correspondence

From `main.tex` and `appx.tex`:
* `\eqref{eqn:fixed-pts}`: `isStrictSaddle_iff_exists_neg_eigenvalue`,
  `cosAddHalfSq_joint_nonvacuity`.
* `\Cref{lem:saddles-are-NPH}` (`\eqref{eqn:tmp-theta}`, `\eqref{eqn:unstable-expansion}`,
  `\eqref{eqn:center-stable-nonexpansion}`, `\eqref{eqn:grad-FTC}`, `\eqref{eqn:PH-part1}`,
  `\eqref{eqn:PH-part2}`, `\eqref{eqn:PH-part3}`): `strictSaddle_isNPHUnstableFixedPoint`,
  `strictSaddle_isNPHUnstableFixedPoint_euc`.
* `\Cref{thm:one-time-perturb}` (Section 5) and the general-`k_0` avoidance theorem (Appendix G):
  `one_time_perturbed_sfgd_avoids_strict_saddles`,
  `one_time_perturbed_sfgd_avoids_strict_saddles_warmup`,
  `one_time_perturbed_sfgd_avoids_strict_saddles_no_warmup`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2607_09167

private lemma withLp_prod_ext {E : Type*} {p q : WithLp 2 (E × E)}
    (h1 : p.ofLp.1 = q.ofLp.1) (h2 : p.ofLp.2 = q.ofLp.2) : p = q :=
  (WithLp.equiv 2 (E × E)).injective (Prod.ext h1 h2)

private lemma withLp_prod_norm_sq {E : Type*} [NormedAddCommGroup E] (p : WithLp 2 (E × E)) :
    ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p


/-! ### 3. Spectral Characterization and Intended-Domain Non-Vacuity of Strict Saddles -/

section StrictSaddleCharacterization

/-- For a `C²` function on a finite-dimensional real inner product space, `IsStrictSaddle f xStar`
is equivalent to `gradient f xStar = 0` and the existence of a strictly negative eigenvalue of
`TauCeti.hessianOperator f xStar` (`λ_min(∇²f(xStar)) < 0`). -/
theorem isStrictSaddle_iff_exists_neg_eigenvalue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f)
    (xStar : E) :
    IsStrictSaddle f xStar ↔
      gradient f xStar = 0 ∧
        ∃ μ : ℝ, μ < 0 ∧
          Module.End.HasEigenvalue (TauCeti.hessianOperator f xStar).toLinearMap μ := by
  rw [isStrictSaddle_iff]
  refine and_congr_right fun _ ↦ ?_
  let H : E →L[ℝ] E := TauCeti.hessianOperator f xStar
  have hsym : H.toLinearMap.IsSymmetric :=
    ((hf2.contDiffAt (n := 2) (x := xStar)).isSelfAdjoint_hessianOperator).isSymmetric
  constructor
  · rintro ⟨v, _, hv_neg⟩
    let n : ℕ := Module.finrank ℝ E
    have hn : Module.finrank ℝ E = n := rfl
    let ev : Fin n → ℝ := hsym.eigenvalues hn
    let b : OrthonormalBasis (Fin n) ℝ E := hsym.eigenvectorBasis hn
    have hquad_H : ⟪H v, v⟫ = ∑ i : Fin n, ev i * (b.repr v i) ^ 2 := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have happ := hsym.eigenvectorBasis_apply_self_apply hn v i
      change b.repr (H v) i = ev i * b.repr v i at happ
      rw [RCLike.inner_apply, conj_trivial, happ]; ring
    by_contra! hall_nonneg
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ev i * (b.repr v i) ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
      by_contra hlt
      exact hall_nonneg (ev i) (lt_of_not_ge hlt) (hsym.hasEigenvalue_eigenvalues hn i)
    linarith
  · rintro ⟨μ, hμ_lt, heig⟩
    obtain ⟨w, hw_mem, hw_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.1 heig)
    have hw_eig : H w = μ • w := Module.End.mem_eigenspace_iff.1 hw_mem
    let v : E := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hw_ne
    refine ⟨v, hv_norm, ?_⟩
    have hHv : H v = μ • v := by
      change H (‖w‖⁻¹ • w) = μ • (‖w‖⁻¹ • w)
      rw [map_smul, hw_eig, smul_comm]
    rw [hHv, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_norm]
    linarith

/-- Intended-domain joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the nonconvex
Morse–Smale potential `TauCeti.cosAddHalfSq` (`w ↦ cos (w 0) + (w 1)² / 2`) simultaneously
satisfies `ContDiff ℝ 2`, global `1`-smoothness (`TauCeti.HasLipschitzGrad 1`), the global lower
bound `∀ w, -1 ≤ f w`, and `IsStrictSaddle` at `0` (while `f (π, 0) = -1` is a global minimum). -/
theorem cosAddHalfSq_joint_nonvacuity :
    ContDiff ℝ 2 TauCeti.cosAddHalfSq ∧
      TauCeti.HasLipschitzGrad 1 TauCeti.cosAddHalfSq (gradient TauCeti.cosAddHalfSq) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), (-1 : ℝ) ≤ TauCeti.cosAddHalfSq w) ∧
      IsStrictSaddle TauCeti.cosAddHalfSq 0 := by
  refine ⟨TauCeti.contDiff_cosAddHalfSq, ?_, ?_, ?_⟩
  · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hdiff : DifferentiableAt ℝ TauCeti.cosAddHalfSq x :=
        ((TauCeti.contDiff_cosAddHalfSq (n := (2 : WithTop ℕ∞))).differentiable (by decide)) x
      exact hasGradientAt_iff_hasFDerivAt.1 hdiff.hasGradientAt
    · have hlip := TauCeti.lipschitzWith_gradient_cosAddHalfSq.dist_le_mul x y
      rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one] at hlip
  · intro w
    rw [TauCeti.cosAddHalfSq_apply]
    linarith [Real.neg_one_le_cos (w 0), sq_nonneg (w 1)]
  · refine ⟨?_, EuclideanSpace.single 0 1, by simp, ?_⟩
    · ext i
      fin_cases i <;> simp
    · have hq := TauCeti.hessianQuadraticForm_cosAddHalfSq 0 (EuclideanSpace.single 0 1)
      rw [TauCeti.hessianQuadraticForm_apply, ← TauCeti.inner_hessianOperator_left] at hq
      rw [hq]
      simp

end StrictSaddleCharacterization

/-! ### 4. Non-Uniform Pseudo-Hyperbolicity of Strict Saddle Fixed Points -/

section StrictSaddleNPH

/-- Conjugating a nonautonomous dynamical system by a linear isometric equivalence preserves
NPH unstable fixed points. -/
theorem isNPHUnstableFixedPoint_conj_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {h : ℕ → E → E} {wStar : E}
    (hNPH : Dynamics.IsNPHUnstableFixedPoint h wStar) :
    Dynamics.IsNPHUnstableFixedPoint (fun k y ↦ e (h k (e.symm y))) (e wStar) := by
  rw [Dynamics.isNPHUnstableFixedPoint_iff] at hNPH ⊢
  rcases hNPH with ⟨hfix, hOrig⟩
  refine ⟨fun k ↦ by simp [hfix k], ?_⟩
  rw [Dynamics.isNPHUnstableOrigin_iff] at hOrig ⊢
  rcases hOrig with ⟨_, Ecs, Eu, hcomp, normCs, normU, T, μ, lam, eps, r, K₀,
    hfin, hr, hpos, hPH, heps, hdiv⟩
  let Ecs' : Submodule ℝ F := Ecs.map e.toLinearEquiv.toLinearMap
  let Eu' : Submodule ℝ F := Eu.map e.toLinearEquiv.toLinearMap
  have hcomp' : IsCompl Ecs' Eu' := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro y hy1 hy2
      rcases Submodule.mem_map.1 hy1 with ⟨x1, hx1, hx1_eq⟩
      rcases Submodule.mem_map.1 hy2 with ⟨x2, hx2, hx2_eq⟩
      have hx12 : x2 = x1 := e.injective (hx2_eq.trans hx1_eq.symm)
      rw [hx12] at hx2
      have hx0 : x1 = 0 := Submodule.disjoint_def.1 hcomp.disjoint x1 hx1 hx2
      simp [← hx1_eq, hx0]
    · rw [codisjoint_iff, eq_top_iff]
      intro y _
      have hy_decomp : e.symm y ∈ Ecs ⊔ Eu := by
        rw [hcomp.codisjoint.eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.1 hy_decomp with ⟨u, hu, v, hv, huv⟩
      rw [← e.apply_symm_apply y, ← huv, map_add]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  let eCs : Ecs ≃ₗ[ℝ] Ecs' :=
    { toFun := fun u ↦ ⟨e u.1, Submodule.mem_map_of_mem u.2⟩
      invFun := fun u' ↦ ⟨e.symm u'.1, by
        rcases Submodule.mem_map.1 u'.2 with ⟨u, hu, hu_eq⟩; simpa [← hu_eq] using hu⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun u' ↦ Subtype.ext (e.apply_symm_apply u'.1)
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add e u₁.1 u₂.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul e c u.1) }
  let eU : Eu ≃ₗ[ℝ] Eu' :=
    { toFun := fun v ↦ ⟨e v.1, Submodule.mem_map_of_mem v.2⟩
      invFun := fun v' ↦ ⟨e.symm v'.1, by
        rcases Submodule.mem_map.1 v'.2 with ⟨v, hv, hv_eq⟩; simpa [← hv_eq] using hv⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun v' ↦ Subtype.ext (e.apply_symm_apply v'.1)
      map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add e v₁.1 v₂.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul e c v.1) }
  let normCs' : Seminorm ℝ Ecs' := normCs.comp eCs.symm.toLinearMap
  let normU' : Seminorm ℝ Eu' := normU.comp eU.symm.toLinearMap
  let T' : ℕ → F →ₗ[ℝ] F := fun k ↦ e.toLinearEquiv.conj (T k)
  have hproj_eq : ∀ w : E,
      Dynamics.complProjCs hcomp' (e w) = eCs (Dynamics.complProjCs hcomp w) ∧
      Dynamics.complProjU hcomp' (e w) = eU (Dynamics.complProjU hcomp w) := by
    intro w
    apply Dynamics.complProj_unique hcomp'
    change e (Dynamics.complProjCs hcomp w : E) + e (Dynamics.complProjU hcomp w : E) = e w
    rw [← map_add, Dynamics.complProjCs_add_complProjU]
  have hmax_eq : ∀ w : E,
      Dynamics.splitMaxNorm hcomp' normCs' normU' (e w) =
        Dynamics.splitMaxNorm hcomp normCs normU w := by
    intro w
    rw [Dynamics.splitMaxNorm_def, Dynamics.splitMaxNorm_def, (hproj_eq w).1, (hproj_eq w).2]
    simp [normCs', normU']
  refine ⟨fun k ↦ by simp [Dynamics.shiftDynSystem_apply, hfix k],
    Ecs', Eu', hcomp', normCs', normU', T', μ, lam, eps, r, K₀,
    by simpa [eU.finrank_eq] using hfin, hr, hpos, ?_, heps, hdiv⟩
  intro k hk
  have hPHk := hPH k hk
  rw [Dynamics.isPseudoHyperbolicOn_iff] at hPHk ⊢
  rcases hPHk with ⟨h1, h2, h3, _, _, h6, h7, _, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun u' hu' ↦ h6 (eCs.symm u') (fun h0 ↦ hu' (by simpa using congrArg eCs h0)),
    fun v' hv' ↦ h7 (eU.symm v') (fun h0 ↦ hv' (by simpa using congrArg eU h0)),
    by simp [Dynamics.shiftDynSystem_apply, hfix k], ?_, ?_, h11, ?_⟩
  · intro u'
    obtain ⟨hTu, hTu_le⟩ := h9 (eCs.symm u')
    have hT'u : T' k u' ∈ Ecs' := by
      have : T' k u' = e (T k (eCs.symm u')) := by simp [T', eCs]
      rw [this]; exact Submodule.mem_map_of_mem hTu
    refine ⟨hT'u, ?_⟩
    have heq_sub : (⟨T' k u', hT'u⟩ : Ecs') = eCs ⟨T k (eCs.symm u'), hTu⟩ :=
      Subtype.ext (by simp [T', eCs])
    simpa only [normCs', Seminorm.comp_apply, LinearEquiv.coe_coe, heq_sub,
      LinearEquiv.symm_apply_apply] using hTu_le
  · intro v'
    obtain ⟨hTv, hTv_ge⟩ := h10 (eU.symm v')
    have hT'v : T' k v' ∈ Eu' := by
      have : T' k v' = e (T k (eU.symm v')) := by simp [T', eU]
      rw [this]; exact Submodule.mem_map_of_mem hTv
    refine ⟨hT'v, ?_⟩
    have heq_sub : (⟨T' k v', hT'v⟩ : Eu') = eU ⟨T k (eU.symm v'), hTv⟩ :=
      Subtype.ext (by simp [T', eU])
    simpa only [normU', Seminorm.comp_apply, LinearEquiv.coe_coe, heq_sub,
      LinearEquiv.symm_apply_apply] using hTv_ge
  · intro y₁ hy₁ y₂ hy₂
    have hy₁' : e.symm y₁ ∈ Metric.ball 0 r := by simpa using hy₁
    have hy₂' : e.symm y₂ ∈ Metric.ball 0 r := by simpa using hy₂
    have hshift_eq : ∀ y : F,
        Dynamics.shiftDynSystem (fun j z ↦ e (h j (e.symm z))) (e wStar) k y - T' k y =
          e (Dynamics.shiftDynSystem h wStar k (e.symm y) - T k (e.symm y)) := fun y ↦ by
      simp [Dynamics.shiftDynSystem_apply, T', map_add, map_sub]
    have hdiff_y : y₁ - y₂ = e (e.symm y₁ - e.symm y₂) := by simp
    rw [hshift_eq y₁, hshift_eq y₂, ← map_sub e, hmax_eq, hdiff_y, hmax_eq]
    exact h12 (e.symm y₁) hy₁' (e.symm y₂) hy₂'

private lemma sfgd_nonlin_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {L : ℝ} (hL_pos : 0 < L)
    (hL : TauCeti.HasLipschitzGrad L f (gradient f)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {xStar : E}
    {Ecs Eu : Submodule ℝ (WithLp 2 (E × E))} (hcomp : IsCompl Ecs Eu)
    (horth : ∀ u ∈ Ecs, ∀ v ∈ Eu, ⟪u, v⟫ = 0)
    {γ_min γ_max : ℝ} (hγ_min : 0 < γ_min) (hγ_max : γ_max < 1 / L)
    {γ c : ℕ → ℝ} (hγ : ∀ k : ℕ, γ_min ≤ γ k ∧ γ k ≤ γ_max)
    {μ η δ : ℝ} (hμ_gt : 1 < μ) (hδ_pos : 0 < δ)
    (hη_eq : η = (μ - 1) / (140 * γ_max * (1 - β)))
    (hrem_lip : LipschitzOnWith ⟨η, by
        rw [hη_eq]; have := sub_pos.2 hβ₁
        have := hγ_min.trans_le ((hγ 0).1.trans (hγ 0).2); positivity⟩
      (TauCeti.negativeGradientRemainder f xStar) (Metric.closedBall xStar δ))
    {k : ℕ} (hck_le : |c k| ≤ (μ - 1) * (1 - β) / 140)
    {p₁ p₂ : WithLp 2 (E × E)}
    (hp₁ : p₁ ∈ Metric.ball 0 (δ / Real.sqrt 2))
    (hp₂ : p₂ ∈ Metric.ball 0 (δ / Real.sqrt 2)) :
    let H := TauCeti.hessianOperator f xStar
    let wStar : WithLp 2 (E × E) := WithLp.toLp 2 (xStar, xStar)
    let T_k : WithLp 2 (E × E) →ₗ[ℝ] WithLp 2 (E × E) :=
      { toFun := fun p ↦ WithLp.toLp 2 (p.ofLp.1 - (γ k * (1 - β)) • H p.ofLp.1, p.ofLp.2)
        map_add' := fun p q ↦ by apply withLp_prod_ext <;> simp [map_add, smul_add]; abel
        map_smul' := fun r p ↦ by
          apply withLp_prod_ext <;> simp [map_smul, smul_sub, smul_smul, mul_comm] }
    Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm
        (Dynamics.shiftDynSystem (sfgdNonautoMapLp f β γ c) wStar k p₁ - T_k p₁ -
          (Dynamics.shiftDynSystem (sfgdNonautoMapLp f β γ c) wStar k p₂ - T_k p₂)) ≤
      (μ - 1) / 5 / 4 *
        Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm (p₁ - p₂) := by
  intro H wStar T_k
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  have hγ_nn : 0 ≤ γ k := hγ_min.le.trans (hγ k).1
  have hγ_le : γ k ≤ γ_max := (hγ k).2
  have hγ_max_pos : 0 < γ_max := hγ_min.trans_le ((hγ 0).1.trans (hγ 0).2)
  have hγL_le : γ k * L ≤ 1 := by
    have : γ k * L ≤ γ_max * L := mul_le_mul_of_nonneg_right hγ_le hL.1
    have : γ_max * L < 1 := (lt_div_iff₀ hL_pos).1 hγ_max
    linarith
  have hsqrt2_ge_one : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hβ_sqrt : (1 - β) * Real.sqrt (β ^ 2 + 1) ≤ 1 := by
    have hsq : Real.sqrt (β ^ 2 + 1) ≤ 1 + β := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    calc (1 - β) * Real.sqrt (β ^ 2 + 1)
        ≤ (1 - β) * (1 + β) := mul_le_mul_of_nonneg_left hsq h1β.le
      _ = 1 - β ^ 2 := by ring
      _ ≤ 1 := by nlinarith [sq_nonneg β]
  have hsqrt_β_le : Real.sqrt (β ^ 2 + 1) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith)
  have hmem_ball : ∀ p ∈ Metric.ball (0 : WithLp 2 (E × E)) (δ / Real.sqrt 2),
      p.ofLp.1 + xStar ∈ Metric.closedBall xStar δ := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    have hfst_le : ‖p.ofLp.1‖ ≤ ‖p‖ := by
      have hsq : ‖p.ofLp.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [withLp_prod_norm_sq]; linarith [sq_nonneg ‖p.ofLp.2‖]
      nlinarith [norm_nonneg p.ofLp.1, norm_nonneg p]
    calc ‖p.ofLp.1‖ ≤ ‖p‖ := hfst_le
      _ ≤ δ / Real.sqrt 2 := hp.le
      _ ≤ δ / 1 := div_le_div_of_nonneg_left hδ_pos.le zero_lt_one hsqrt2_ge_one
      _ = δ := div_one δ
  let dy₁ := p₁.ofLp.1; let dx₁ := p₁.ofLp.2
  let dy₂ := p₂.ofLp.1; let dx₂ := p₂.ofLp.2
  let term1 : WithLp 2 (E × E) → WithLp 2 (E × E) := fun p ↦
    WithLp.toLp 2 ((γ k * (1 - β)) • (H p.ofLp.1 - gradient f (p.ofLp.1 + xStar)), 0)
  let term2 : WithLp 2 (E × E) → WithLp 2 (E × E) := fun p ↦
    WithLp.toLp 2 ((c k / (1 - β)) • (β • (p.ofLp.1 - p.ofLp.2)),
      (c k / (1 - β)) • (p.ofLp.1 - p.ofLp.2))
  let term3 : WithLp 2 (E × E) → WithLp 2 (E × E) := fun p ↦
    WithLp.toLp 2 ((γ k * c k) • (β • gradient f (p.ofLp.1 + xStar)),
      (γ k * c k) • gradient f (p.ofLp.1 + xStar))
  have hdecomp_diff : ∀ p : WithLp 2 (E × E),
      Dynamics.shiftDynSystem (sfgdNonautoMapLp f β γ c) wStar k p - T_k p =
        term1 p + term2 p - term3 p := by
    intro p
    apply withLp_prod_ext
    · change (p.ofLp.1 + xStar + (β * c k / (1 - β)) • ((p.ofLp.1 + xStar) - (p.ofLp.2 + xStar)) -
          (γ k * (1 - β + β * c k)) • gradient f (p.ofLp.1 + xStar) - xStar) -
          (p.ofLp.1 - (γ k * (1 - β)) • H p.ofLp.1) =
          (γ k * (1 - β)) • (H p.ofLp.1 - gradient f (p.ofLp.1 + xStar)) +
            (c k / (1 - β)) • (β • (p.ofLp.1 - p.ofLp.2)) -
            (γ k * c k) • (β • gradient f (p.ofLp.1 + xStar))
      rw [add_sub_add_right_eq_sub]; simp only [div_eq_mul_inv]; module
    · change (p.ofLp.2 + xStar + (c k / (1 - β)) • ((p.ofLp.1 + xStar) - (p.ofLp.2 + xStar)) -
          (γ k * c k) • gradient f (p.ofLp.1 + xStar) - xStar) - p.ofLp.2 =
          0 + (c k / (1 - β)) • (p.ofLp.1 - p.ofLp.2) -
            (γ k * c k) • gradient f (p.ofLp.1 + xStar)
      rw [add_sub_add_right_eq_sub]; simp only [div_eq_mul_inv]; module
  have hbound1 : ‖term1 p₁ - term1 p₂‖ ≤ ((μ - 1) / 140) * ‖dy₁ - dy₂‖ := by
    have hlip_val := hrem_lip.dist_le_mul (dy₁ + xStar) (hmem_ball p₁ hp₁)
      (dy₂ + xStar) (hmem_ball p₂ hp₂)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
      TauCeti.negativeGradientRemainder_apply, TauCeti.negativeGradientRemainder_apply,
      add_sub_cancel_right, add_sub_cancel_right] at hlip_val
    have hrem_eq : ((-gradient f) (dy₁ + xStar) + H dy₁) -
        ((-gradient f) (dy₂ + xStar) + H dy₂) =
        (H dy₁ - gradient f (dy₁ + xStar)) - (H dy₂ - gradient f (dy₂ + xStar)) := by
      simp only [Pi.neg_apply]; abel
    rw [hrem_eq] at hlip_val
    have hnorm1 : ‖term1 p₁ - term1 p₂‖ =
        (γ k * (1 - β)) *
          ‖(H dy₁ - gradient f (dy₁ + xStar)) - (H dy₂ - gradient f (dy₂ + xStar))‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), withLp_prod_norm_sq]
      have h1 : (term1 p₁ - term1 p₂).ofLp.1 =
          (γ k * (1 - β)) •
            ((H dy₁ - gradient f (dy₁ + xStar)) - (H dy₂ - gradient f (dy₂ + xStar))) := by
        change (γ k * (1 - β)) • (H dy₁ - gradient f (dy₁ + xStar)) -
          (γ k * (1 - β)) • (H dy₂ - gradient f (dy₂ + xStar)) = _
        rw [← smul_sub]
      have h2 : (term1 p₁ - term1 p₂).ofLp.2 = 0 := sub_zero 0
      rw [h1, h2, norm_zero, norm_smul, Real.norm_of_nonneg (mul_nonneg hγ_nn h1β.le), mul_pow]
      ring
    rw [hnorm1]
    calc (γ k * (1 - β)) *
          ‖(H dy₁ - gradient f (dy₁ + xStar)) - (H dy₂ - gradient f (dy₂ + xStar))‖
        ≤ (γ k * (1 - β)) * (η * ‖dy₁ - dy₂‖) :=
          mul_le_mul_of_nonneg_left hlip_val (mul_nonneg hγ_nn h1β.le)
      _ = (γ k / γ_max) * ((μ - 1) / 140) * ‖dy₁ - dy₂‖ := by
          rw [hη_eq]; field_simp [hγ_max_pos.ne', h1β.ne']
      _ ≤ 1 * ((μ - 1) / 140) * ‖dy₁ - dy₂‖ := by
          gcongr; exact (div_le_one hγ_max_pos).2 hγ_le
      _ = ((μ - 1) / 140) * ‖dy₁ - dy₂‖ := by ring
  have hsq_β : Real.sqrt (β ^ 2 + 1) ^ 2 = β ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hbound3 : ‖term3 p₁ - term3 p₂‖ ≤ ((μ - 1) / 140) * ‖dy₁ - dy₂‖ := by
    let dg := gradient f (dy₁ + xStar) - gradient f (dy₂ + xStar)
    have hdg_le : ‖dg‖ ≤ L * ‖dy₁ - dy₂‖ := by
      have h := hL.2.2 (dy₁ + xStar) (dy₂ + xStar)
      rwa [add_sub_add_right_eq_sub] at h
    have hnorm3 : ‖term3 p₁ - term3 p₂‖ =
        (γ k * |c k|) * Real.sqrt (β ^ 2 + 1) * ‖dg‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), withLp_prod_norm_sq]
      have h1 : (term3 p₁ - term3 p₂).ofLp.1 = (γ k * c k * β) • dg := by
        change (γ k * c k) • (β • gradient f (dy₁ + xStar)) -
          (γ k * c k) • (β • gradient f (dy₂ + xStar)) = _
        rw [← smul_sub, ← smul_sub, smul_smul]
      have h2 : (term3 p₁ - term3 p₂).ofLp.2 = (γ k * c k) • dg := by
        change (γ k * c k) • gradient f (dy₁ + xStar) -
          (γ k * c k) • gradient f (dy₂ + xStar) = _
        rw [← smul_sub]
      rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hγ_nn, abs_of_nonneg hβ₀]
      linear_combination -(γ k * |c k| * ‖dg‖) ^ 2 * hsq_β
    rw [hnorm3]
    calc (γ k * |c k|) * Real.sqrt (β ^ 2 + 1) * ‖dg‖
        ≤ (γ k * ((μ - 1) * (1 - β) / 140)) * Real.sqrt (β ^ 2 + 1) * (L * ‖dy₁ - dy₂‖) := by
          gcongr
      _ = (γ k * L) * ((1 - β) * Real.sqrt (β ^ 2 + 1)) * (((μ - 1) / 140) * ‖dy₁ - dy₂‖) := by
          ring
      _ ≤ 1 * 1 * (((μ - 1) / 140) * ‖dy₁ - dy₂‖) := by gcongr
      _ = ((μ - 1) / 140) * ‖dy₁ - dy₂‖ := by ring
  have hbound2 : ‖term2 p₁ - term2 p₂‖ ≤
      ((μ - 1) * Real.sqrt 2 / 140) * (‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖) := by
    let du := (dy₁ - dx₁) - (dy₂ - dx₂)
    have hdu_le : ‖du‖ ≤ ‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖ := by
      have hrew : du = (dy₁ - dy₂) - (dx₁ - dx₂) := by dsimp only [du]; abel
      rw [hrew]; exact norm_sub_le _ _
    have hnorm2 : ‖term2 p₁ - term2 p₂‖ =
        (|c k| / (1 - β)) * Real.sqrt (β ^ 2 + 1) * ‖du‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), withLp_prod_norm_sq]
      have h1 : (term2 p₁ - term2 p₂).ofLp.1 = ((c k / (1 - β)) * β) • du := by
        change (c k / (1 - β)) • (β • (dy₁ - dx₁)) - (c k / (1 - β)) • (β • (dy₂ - dx₂)) = _
        rw [← smul_sub, ← smul_sub, smul_smul]
      have h2 : (term2 p₁ - term2 p₂).ofLp.2 = (c k / (1 - β)) • du := by
        change (c k / (1 - β)) • (dy₁ - dx₁) - (c k / (1 - β)) • (dy₂ - dx₂) = _
        rw [← smul_sub]
      rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos h1β, abs_of_nonneg hβ₀]
      linear_combination -((|c k| / (1 - β)) * ‖du‖) ^ 2 * hsq_β
    rw [hnorm2]
    have hck_div : |c k| / (1 - β) ≤ (μ - 1) / 140 := by rw [div_le_iff₀ h1β]; linarith
    calc (|c k| / (1 - β)) * Real.sqrt (β ^ 2 + 1) * ‖du‖
        ≤ ((μ - 1) / 140) * Real.sqrt 2 * (‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖) := by gcongr
      _ = ((μ - 1) * Real.sqrt 2 / 140) * (‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖) := by ring
  have hsum_norm : ‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖ ≤ Real.sqrt 2 * ‖p₁ - p₂‖ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), withLp_prod_norm_sq]
    change (‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖) ^ 2 ≤ 2 * (‖dy₁ - dy₂‖ ^ 2 + ‖dx₁ - dx₂‖ ^ 2)
    nlinarith [sq_nonneg (‖dy₁ - dy₂‖ - ‖dx₁ - dx₂‖)]
  have hnorm_max : ‖p₁ - p₂‖ ≤ Real.sqrt 2 *
      Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm (p₁ - p₂) :=
    Dynamics.norm_le_sqrt_two_mul_splitMaxNorm hcomp horth (p₁ - p₂)
  have htot_norm : ‖(term1 p₁ + term2 p₁ - term3 p₁) - (term1 p₂ + term2 p₂ - term3 p₂)‖ ≤
      ((μ - 1) / 20) *
        Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm Eu.subtypeNormSeminorm (p₁ - p₂) := by
    have htri : ‖(term1 p₁ + term2 p₁ - term3 p₁) - (term1 p₂ + term2 p₂ - term3 p₂)‖ ≤
        ‖term1 p₁ - term1 p₂‖ + ‖term2 p₁ - term2 p₂‖ + ‖term3 p₁ - term3 p₂‖ := by
      have hrew : (term1 p₁ + term2 p₁ - term3 p₁) - (term1 p₂ + term2 p₂ - term3 p₂) =
          (term1 p₁ - term1 p₂) + (term2 p₁ - term2 p₂) - (term3 p₁ - term3 p₂) := by abel
      rw [hrew]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hcomb : ‖term1 p₁ - term1 p₂‖ + ‖term2 p₁ - term2 p₂‖ + ‖term3 p₁ - term3 p₂‖ ≤
        ((μ - 1) * (2 + Real.sqrt 2) / 140) * (‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖) := by
      have hdy_le : ((μ - 1) / 140) * ‖dy₁ - dy₂‖ ≤
          ((μ - 1) / 140) * (‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
      linarith
    have hmax_chain : ‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖ ≤
        2 * Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm
          Eu.subtypeNormSeminorm (p₁ - p₂) := by
      calc ‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖
          ≤ Real.sqrt 2 * ‖p₁ - p₂‖ := hsum_norm
        _ ≤ Real.sqrt 2 * (Real.sqrt 2 *
              Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm
                Eu.subtypeNormSeminorm (p₁ - p₂)) :=
            mul_le_mul_of_nonneg_left hnorm_max (Real.sqrt_nonneg 2)
        _ = 2 * Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm
              Eu.subtypeNormSeminorm (p₁ - p₂) := by
            rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hconst_le : ((μ - 1) * (2 + Real.sqrt 2) / 140) * 2 ≤ (μ - 1) / 20 := by
      nlinarith [sub_pos.2 hμ_gt]
    calc ‖(term1 p₁ + term2 p₁ - term3 p₁) - (term1 p₂ + term2 p₂ - term3 p₂)‖
        ≤ ((μ - 1) * (2 + Real.sqrt 2) / 140) * (‖dy₁ - dy₂‖ + ‖dx₁ - dx₂‖) :=
          htri.trans hcomb
      _ ≤ ((μ - 1) * (2 + Real.sqrt 2) / 140) *
            (2 * Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm
              Eu.subtypeNormSeminorm (p₁ - p₂)) :=
          mul_le_mul_of_nonneg_left hmax_chain (by positivity)
      _ = (((μ - 1) * (2 + Real.sqrt 2) / 140) * 2) *
            Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm
              Eu.subtypeNormSeminorm (p₁ - p₂) := by ring
      _ ≤ ((μ - 1) / 20) *
            Dynamics.splitMaxNorm hcomp Ecs.subtypeNormSeminorm
              Eu.subtypeNormSeminorm (p₁ - p₂) :=
          mul_le_mul_of_nonneg_right hconst_le
            (Dynamics.splitMaxNorm_nonneg hcomp Ecs.subtypeNormSeminorm
              Eu.subtypeNormSeminorm (p₁ - p₂))
  rw [hdecomp_diff p₁, hdecomp_diff p₂]
  have hsub_eq : (μ - 1) / 5 / 4 = (μ - 1) / 20 := by ring
  rw [hsub_eq]
  exact (Dynamics.splitMaxNorm_le_norm hcomp horth _).trans htot_norm

/-- Every strict saddle point `(xStar, xStar)` of `f` is an NPH unstable fixed point of the
nonautonomous `SF-GD` dynamical system `sfgdNonautoMapLp f β γ c` whenever `f` is `C²` and
`L`-smooth, `0 ≤ β < 1`, `0 < γ_min ≤ γ_k ≤ γ_max < 1 / L`, and `c_k → 0`. -/
theorem strictSaddle_isNPHUnstableFixedPoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f)
    {L : ℝ} (hL_pos : 0 < L) (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {xStar : E} (hsaddle : IsStrictSaddle f xStar)
    {γ_min γ_max : ℝ} (hγ_min : 0 < γ_min) (hγ_max : γ_max < 1 / L) {γ c : ℕ → ℝ}
    (hγ : ∀ k : ℕ, γ_min ≤ γ k ∧ γ k ≤ γ_max)
    (hc_tendsto : Filter.Tendsto c Filter.atTop (nhds 0)) :
    Dynamics.IsNPHUnstableFixedPoint (sfgdNonautoMapLp f β γ c)
      (WithLp.toLp 2 (xStar, xStar)) := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  let wStar : WithLp 2 (E × E) := WithLp.toLp 2 (xStar, xStar)
  have hfix : ∀ k : ℕ, sfgdNonautoMapLp f β γ c k wStar = wStar := fun k ↦ by
    simp only [wStar, sfgdNonautoMapLp_apply]
    rw [sfgdNonautoMap_fixed_of_gradient_eq_zero f β γ c k hsaddle.gradient_eq_zero]
  rw [Dynamics.isNPHUnstableFixedPoint_iff]
  refine ⟨hfix, ?_⟩
  rw [Dynamics.isNPHUnstableOrigin_iff]
  let H : E →L[ℝ] E := TauCeti.hessianOperator f xStar
  have hsym : (H : E →ₗ[ℝ] E).IsSymmetric :=
    ((hf2.contDiffAt (n := 2) (x := xStar)).isSelfAdjoint_hessianOperator).isSymmetric
  let n : ℕ := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  let ev : Fin n → ℝ := hsym.eigenvalues hn
  let b : OrthonormalBasis (Fin n) ℝ E := hsym.eigenvectorBasis hn
  have hquad_H : ∀ u : E, ⟪H u, u⟫ = ∑ i : Fin n, ev i * (b.repr u i) ^ 2 := by
    intro u; rw [← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happ := hsym.eigenvectorBasis_apply_self_apply hn u i
    change b.repr (H u) i = ev i * b.repr u i at happ
    rw [RCLike.inner_apply, conj_trivial, happ]; ring
  have hnorm_b : ∀ u : E, ‖u‖ ^ 2 = ∑ i : Fin n, (b.repr u i) ^ 2 := by
    intro u; rw [← b.repr.norm_map u, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hev_abs_le : ∀ i : Fin n, |ev i| ≤ L := by
    intro i
    have heig : H (b i) = ev i • b i := hsym.apply_eigenvectorBasis hn i
    have h1 : |ev i| = ‖H (b i)‖ := by
      rw [heig, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
    rw [h1]
    exact (H.le_opNorm (b i)).trans
      (by rw [b.orthonormal.1 i, mul_one]; exact norm_hessianOperator_le_of_contDiff hf2 hL xStar)
  let V : Submodule ℝ E :=
    { carrier := {v : E | ∀ i : Fin n, 0 ≤ ev i → b.repr v i = 0}
      zero_mem' := fun i _ ↦ by simp
      add_mem' := fun {u v} hu hv i hi ↦ by simp [hu i hi, hv i hi]
      smul_mem' := fun r {v} hv i hi ↦ by simp [hv i hi] }
  let W : Submodule ℝ E :=
    { carrier := {w : E | ∀ i : Fin n, ev i < 0 → b.repr w i = 0}
      zero_mem' := fun i _ ↦ by simp
      add_mem' := fun {u v} hu hv i hi ↦ by simp [hu i hi, hv i hi]
      smul_mem' := fun r {v} hv i hi ↦ by simp [hv i hi] }
  have hWV_compl : IsCompl W V := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro u huW huV; apply b.repr.injective; ext i
      rcases lt_or_ge (ev i) 0 with hlt | hge
      · simpa using huW i hlt
      · simpa using huV i hge
    · rw [codisjoint_iff, eq_top_iff]
      intro u _
      let w : E := ∑ i : Fin n, (if 0 ≤ ev i then b.repr u i else 0) • b i
      let v : E := ∑ i : Fin n, (if ev i < 0 then b.repr u i else 0) • b i
      have hcoord : ∀ (p : Fin n → ℝ) (i : Fin n), b.repr (∑ j : Fin n, p j • b j) i = p i := by
        intro p i
        rw [b.repr_apply_apply, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
        · intro j _ hji
          rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hw : w ∈ W := fun i hi ↦ by
        rw [hcoord]; exact ite_eq_right_iff.2 fun hge ↦ absurd hi (not_lt.2 hge)
      have hv : v ∈ V := fun i hi ↦ by
        rw [hcoord]; exact ite_eq_right_iff.2 fun hlt ↦ absurd hlt (not_lt.2 hi)
      have hwv : w + v = u := by
        calc w + v
            = ∑ i : Fin n, ((if 0 ≤ ev i then b.repr u i else 0) • b i +
                (if ev i < 0 then b.repr u i else 0) • b i) := by rw [← Finset.sum_add_distrib]
          _ = ∑ i : Fin n, b.repr u i • b i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hge : 0 ≤ ev i
              · simp [hge, not_lt.2 hge]
              · have hlt : ev i < 0 := lt_of_not_ge hge
                simp [hge, hlt]
          _ = u := b.sum_repr u
      rw [← hwv]; exact Submodule.add_mem_sup hw hv
  have hWV_orth : ∀ w ∈ W, ∀ v ∈ V, ⟪w, v⟫ = 0 := by
    intro w hw v hv; rw [← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases lt_or_ge (ev i) 0 with hlt | hge
    · simp [hw i hlt]
    · simp [hv i hge]
  have hH_V : ∀ v ∈ V, H v ∈ V := fun v hv i hi ↦ by
    have happ := hsym.eigenvectorBasis_apply_self_apply hn v i
    change b.repr (H v) i = ev i * b.repr v i at happ
    rw [happ, hv i hi, mul_zero]
  have hH_W : ∀ w ∈ W, H w ∈ W := fun w hw i hi ↦ by
    have happ := hsym.eigenvectorBasis_apply_self_apply hn w i
    change b.repr (H w) i = ev i * b.repr w i at happ
    rw [happ, hw i hi, mul_zero]
  let S_neg : Finset (Fin n) := Finset.univ.filter (fun i ↦ ev i < 0)
  have hS_neg : S_neg.Nonempty := by
    obtain ⟨u₀, _, hu₀⟩ := hsaddle.exists_neg_curvature
    rw [hquad_H] at hu₀
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnonneg : 0 ≤ ∑ i : Fin n, ev i * (b.repr u₀ i) ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hi : ev i ≥ 0 := by
        by_contra hlt; push Not at hlt
        have : i ∈ S_neg := Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      exact mul_nonneg hi (sq_nonneg _)
    linarith
  let θ : ℝ := S_neg.inf' hS_neg (fun i ↦ -ev i)
  have hθ_pos : 0 < θ := by
    rw [Finset.lt_inf'_iff]; intro i hi; linarith [(Finset.mem_filter.1 hi).2]
  let Ecs : Submodule ℝ (WithLp 2 (E × E)) :=
    { carrier := {p | p.ofLp.1 ∈ W}
      zero_mem' := W.zero_mem
      add_mem' := fun {p q} hp hq ↦ W.add_mem hp hq
      smul_mem' := fun r {p} hp ↦ W.smul_mem r hp }
  let Eu : Submodule ℝ (WithLp 2 (E × E)) :=
    { carrier := {p | p.ofLp.1 ∈ V ∧ p.ofLp.2 = 0}
      zero_mem' := ⟨V.zero_mem, rfl⟩
      add_mem' := fun {p q} hp hq ↦ ⟨V.add_mem hp.1 hq.1, by
        change p.ofLp.2 + q.ofLp.2 = 0; rw [hp.2, hq.2, add_zero]⟩
      smul_mem' := fun r {p} hp ↦ ⟨V.smul_mem r hp.1, by
        change r • p.ofLp.2 = 0; rw [hp.2, smul_zero]⟩ }
  have hcomp : IsCompl Ecs Eu := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro p hp1 hp2
      exact withLp_prod_ext (Submodule.disjoint_def.1 hWV_compl.disjoint _ hp1 hp2.1) hp2.2
    · rw [codisjoint_iff, eq_top_iff]
      intro p _
      have hdecomp : p.ofLp.1 ∈ W ⊔ V := by
        rw [hWV_compl.codisjoint.eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.1 hdecomp with ⟨w, hw, v, hv, hwv⟩
      have hp_eq : WithLp.toLp 2 (w, p.ofLp.2) + WithLp.toLp 2 (v, (0 : E)) = p := by
        apply withLp_prod_ext <;> simp [hwv]
      rw [← hp_eq]; exact Submodule.add_mem_sup hw ⟨hv, rfl⟩
  have horth : ∀ u ∈ Ecs, ∀ v ∈ Eu, ⟪u, v⟫ = 0 := fun u hu v hv ↦ by
    rw [WithLp.prod_inner_apply, hWV_orth u.ofLp.1 hu v.ofLp.1 hv.1, hv.2, inner_zero_right,
      add_zero]
  have hfin_Eu : 1 ≤ Module.finrank ℝ Eu := by
    obtain ⟨i₀, hi₀⟩ := hS_neg
    have hi₀_lt : ev i₀ < 0 := (Finset.mem_filter.1 hi₀).2
    have hb_V : b i₀ ∈ V := by
      intro j hj; rw [b.repr_self]
      by_cases hji : j = i₀
      · subst hji; linarith
      · simp [EuclideanSpace.single, hji]
    let p₀ : WithLp 2 (E × E) := WithLp.toLp 2 (b i₀, 0)
    have hp₀_ne : p₀ ≠ 0 := by
      intro h0
      have hb0 : b i₀ = 0 := congrArg (fun q : WithLp 2 (E × E) ↦ q.ofLp.1) h0
      have hnorm := b.orthonormal.1 i₀; rw [hb0, norm_zero] at hnorm; linarith
    have hle := Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem p₀ Eu).2 ⟨hb_V, rfl⟩)
    rwa [finrank_span_singleton hp₀_ne] at hle
  let T : ℕ → WithLp 2 (E × E) →ₗ[ℝ] WithLp 2 (E × E) := fun k ↦
    { toFun := fun p ↦ WithLp.toLp 2 (p.ofLp.1 - (γ k * (1 - β)) • H p.ofLp.1, p.ofLp.2)
      map_add' := fun p q ↦ by apply withLp_prod_ext <;> simp [map_add, smul_add]; abel
      map_smul' := fun r p ↦ by
        apply withLp_prod_ext <;> simp [map_smul, smul_sub, smul_smul, mul_comm] }
  let μ : ℝ := 1 + γ_min * (1 - β) * θ
  have hμ_gt : 1 < μ := by
    have : 0 < γ_min * (1 - β) * θ := mul_pos (mul_pos hγ_min h1β) hθ_pos; linarith
  have hμ_pos : 0 < μ := by linarith
  have hrepr_sub : ∀ (u v : E) (c : ℝ) (i : Fin n),
      (b.repr (u - c • v)).ofLp i = (b.repr u).ofLp i - c * (b.repr v).ofLp i := by
    intro u v c i; simp
  have hγ_max_pos : 0 < γ_max := hγ_min.trans_le ((hγ 0).1.trans (hγ 0).2)
  have hT_cs : ∀ (k : ℕ) (u : Ecs), ∃ hTu : T k u ∈ Ecs,
      Ecs.subtypeNormSeminorm ⟨T k u, hTu⟩ ≤ 1 * Ecs.subtypeNormSeminorm u := by
    intro k u
    refine ⟨W.sub_mem u.2 (W.smul_mem _ (hH_W _ u.2)), ?_⟩
    rw [one_mul, Submodule.subtypeNormSeminorm_apply, Submodule.subtypeNormSeminorm_apply,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), withLp_prod_norm_sq, withLp_prod_norm_sq]
    refine add_le_add ?_ le_rfl
    change ‖u.1.ofLp.1 - (γ k * (1 - β)) • H u.1.ofLp.1‖ ^ 2 ≤ ‖u.1.ofLp.1‖ ^ 2
    rw [hnorm_b, hnorm_b]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ := hsym.eigenvectorBasis_apply_self_apply hn u.1.ofLp.1 i
    change (b.repr (H u.1.ofLp.1)).ofLp i = ev i * (b.repr u.1.ofLp.1).ofLp i at happ
    rw [hrepr_sub, happ]
    rcases lt_or_ge (ev i) 0 with hlt | hge
    · have hu0 : (b.repr u.1.ofLp.1).ofLp i = 0 := u.2 i hlt
      rw [hu0]; ring_nf; exact le_rfl
    · have hev_le : ev i ≤ L := (le_abs_self (ev i)).trans (hev_abs_le i)
      have hγ_nn : 0 ≤ γ k := hγ_min.le.trans (hγ k).1
      have hprod_le : γ k * (1 - β) * ev i ≤ 1 := by
        have h1 : γ k * (1 - β) * ev i ≤ γ_max * 1 * L :=
          mul_le_mul (mul_le_mul (hγ k).2 (by linarith) h1β.le hγ_max_pos.le)
            hev_le hge (mul_nonneg hγ_max_pos.le zero_le_one)
        have h2 : γ_max * 1 * L < 1 := by rw [mul_one]; exact (lt_div_iff₀ hL_pos).1 hγ_max
        linarith
      have hprod_nn : 0 ≤ γ k * (1 - β) * ev i := mul_nonneg (mul_nonneg hγ_nn h1β.le) hge
      have hfac : (1 - γ k * (1 - β) * ev i) ^ 2 ≤ 1 := by nlinarith
      have hrew : (b.repr u.1.ofLp.1).ofLp i - γ k * (1 - β) * (ev i * (b.repr u.1.ofLp.1).ofLp i) =
          (1 - γ k * (1 - β) * ev i) * (b.repr u.1.ofLp.1).ofLp i := by ring
      rw [hrew, mul_pow]
      nlinarith [sq_nonneg ((b.repr u.1.ofLp.1).ofLp i)]
  have hT_u : ∀ (k : ℕ) (v : Eu), ∃ hTv : T k v ∈ Eu,
      μ * Eu.subtypeNormSeminorm v ≤ Eu.subtypeNormSeminorm ⟨T k v, hTv⟩ := by
    intro k v
    refine ⟨⟨V.sub_mem v.2.1 (V.smul_mem _ (hH_V _ v.2.1)), v.2.2⟩, ?_⟩
    rw [Submodule.subtypeNormSeminorm_apply, Submodule.subtypeNormSeminorm_apply,
      ← sq_le_sq₀ (mul_nonneg hμ_pos.le (norm_nonneg _)) (norm_nonneg _), mul_pow,
      withLp_prod_norm_sq, withLp_prod_norm_sq]
    have hv2 : v.1.ofLp.2 = 0 := v.2.2
    change μ ^ 2 * (‖v.1.ofLp.1‖ ^ 2 + ‖v.1.ofLp.2‖ ^ 2) ≤
      ‖v.1.ofLp.1 - (γ k * (1 - β)) • H v.1.ofLp.1‖ ^ 2 + ‖v.1.ofLp.2‖ ^ 2
    rw [hv2, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [hnorm_b, hnorm_b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ := hsym.eigenvectorBasis_apply_self_apply hn v.1.ofLp.1 i
    change (b.repr (H v.1.ofLp.1)).ofLp i = ev i * (b.repr v.1.ofLp.1).ofLp i at happ
    rw [hrepr_sub, happ]
    rcases lt_or_ge (ev i) 0 with hlt | hge
    · have hθ_le : θ ≤ -ev i :=
        Finset.inf'_le (f := fun j ↦ -ev j) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
      have hfac_ge : μ ≤ 1 - γ k * (1 - β) * ev i := by
        dsimp only [μ]
        have h1 : γ_min * θ ≤ γ k * (-ev i) :=
          mul_le_mul (hγ k).1 hθ_le hθ_pos.le (hγ_min.le.trans (hγ k).1)
        linarith [mul_le_mul_of_nonneg_right h1 h1β.le]
      have hrew : (b.repr v.1.ofLp.1).ofLp i - γ k * (1 - β) * (ev i * (b.repr v.1.ofLp.1).ofLp i) =
          (1 - γ k * (1 - β) * ev i) * (b.repr v.1.ofLp.1).ofLp i := by ring
      rw [hrew, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ_pos.le hfac_ge 2) (sq_nonneg _)
    · have hv0 : (b.repr v.1.ofLp.1).ofLp i = 0 := v.2.1 i hge
      rw [hv0]; ring_nf; exact le_rfl
  let η : ℝ := (μ - 1) / (140 * γ_max * (1 - β))
  have hη_pos : 0 < η := div_pos (sub_pos.2 hμ_gt) (by positivity)
  have hf2_at : ContDiffAt ℝ 2 f xStar := hf2.contDiffAt
  obtain ⟨δ, hδ_pos, hrem_lip⟩ :=
    hf2_at.exists_lipschitzOnWith_negativeGradientRemainder ⟨η, hη_pos.le⟩ hη_pos
  let r : ℝ := δ / Real.sqrt 2
  have hr_pos : 0 < r := div_pos hδ_pos (Real.sqrt_pos.2 zero_lt_two)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hc_tendsto ((μ - 1) * (1 - β) / 140) (by positivity)
  have hshift_zero : ∀ k : ℕ, Dynamics.shiftDynSystem (sfgdNonautoMapLp f β γ c) wStar k 0 = 0 :=
    fun k ↦ by rw [Dynamics.shiftDynSystem_apply, zero_add, hfix k, sub_self]
  refine ⟨hshift_zero, Ecs, Eu, hcomp, Ecs.subtypeNormSeminorm, Eu.subtypeNormSeminorm, T,
    fun _ ↦ μ, fun _ ↦ 1, fun _ ↦ (μ - 1) / 5, r, K₀,
    hfin_Eu, hr_pos, fun _ ↦ ⟨hμ_pos, zero_lt_one, by linarith⟩, ?_,
    fun _ _ ↦ by linarith, ?_⟩
  · intro k hk
    have hck_le : |c k| ≤ (μ - 1) * (1 - β) / 140 := by
      have := hK₀ k hk; rw [Real.dist_eq, sub_zero] at this; exact this.le
    refine ⟨le_rfl, hμ_gt, by linarith, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
      fun u hu ↦ Ecs.subtypeNormSeminorm_pos_of_ne_zero hu,
      fun v hv ↦ Eu.subtypeNormSeminorm_pos_of_ne_zero hv,
      hshift_zero k, hT_cs k, hT_u k, by linarith, ?_⟩
    intro p₁ hp₁ p₂ hp₂
    exact sfgd_nonlin_bound hL_pos hL hβ₀ hβ₁ hcomp horth
      hγ_min hγ_max hγ hμ_gt hδ_pos rfl hrem_lip hck_le hp₁ hp₂
  · intro hsum
    let C₀ : ℝ := ((μ - 1) / 5) / (μ - 2 * ((μ - 1) / 5))
    have hC₀_ne : C₀ ≠ 0 := div_ne_zero (by linarith) (by linarith)
    have hconst : (fun k : ℕ ↦ ((μ - 1) / 5) / (μ - 2 * ((μ - 1) / 5))) = fun _ : ℕ ↦ C₀ := rfl
    rw [hconst] at hsum
    exact hC₀_ne (tendsto_const_nhds_iff.1 hsum.tendsto_atTop_zero)

/-- Every strict saddle point of `f` induces an NPH unstable fixed point of the conjugated
Euclidean transition system `sfgdNonautoMapEuc f β γ c`. -/
theorem strictSaddle_isNPHUnstableFixedPoint_euc {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : ContDiff ℝ 2 f) {L : ℝ} (hL_pos : 0 < L)
    (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {xStar : EuclideanSpace ℝ (Fin d)}
    (hsaddle : IsStrictSaddle f xStar) {γ_min γ_max : ℝ} (hγ_min : 0 < γ_min)
    (hγ_max : γ_max < 1 / L) {γ c : ℕ → ℝ} (hγ : ∀ k : ℕ, γ_min ≤ γ k ∧ γ k ≤ γ_max)
    (hc_tendsto : Filter.Tendsto c Filter.atTop (nhds 0)) :
    Dynamics.IsNPHUnstableFixedPoint (sfgdNonautoMapEuc f β γ c)
      (prodLp2EuclideanEquiv d (WithLp.toLp 2 (xStar, xStar))) :=
  isNPHUnstableFixedPoint_conj_linearIsometryEquiv (prodLp2EuclideanEquiv d)
    (strictSaddle_isNPHUnstableFixedPoint hf2 hL_pos hL hβ₀ hβ₁ hsaddle hγ_min hγ_max hγ
      hc_tendsto)

end StrictSaddleNPH

/-! ### 5. Schedule Decay and Defazio Specialization -/

section ScheduleCorollaries

/-- Decay to zero of the clipped Schedule-Free averaging rates `avgRate (warmupLr γ Tw) β C k`. -/
theorem tendsto_avgRate_warmupLr_zero {γ β C : ℝ} (hγ : 0 < γ) {Tw : ℕ} (hTw : 1 ≤ Tw)
    (hβ : β < 1) (hC : 0 < C) :
    Tendsto (avgRate (warmupLr γ Tw) β C) atTop (nhds 0) := by
  have hdom : Tendsto (fun k : ℕ ↦ 3 * (1 - β) * C * (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 * (1 - β) * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
    (fun k ↦ avgRate_nonneg _ hβ hC k) (fun k ↦ (avgRate_warmupLr_le hγ hTw hβ hC k).trans ?_)
  have h1βC : 0 ≤ (1 - β) * C := mul_nonneg (sub_pos.2 hβ).le hC.le
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac : 6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) ≤
      3 * (1 / ((k : ℝ) + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hk1]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc 6 * (1 - β) * C * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))
      = ((1 - β) * C) * (6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) := by ring
    _ ≤ ((1 - β) * C) * (3 * (1 / ((k : ℝ) + 1))) := mul_le_mul_of_nonneg_left hfrac h1βC
    _ = 3 * (1 - β) * C * (1 / ((k : ℝ) + 1)) := by ring

/-- Specialization of `inactivePhaseEnd` to Defazio's schedule without warmup (`Tw = 1`,
`C = (1 - β)⁻¹`): `inactivePhaseEnd β (1 - β)⁻¹ 1 = 1`. -/
theorem inactivePhaseEnd_defazio_one {β : ℝ} (hβ : β < 1) :
    inactivePhaseEnd β (1 - β)⁻¹ 1 = 1 := by
  have hC_pos : 0 < (1 - β)⁻¹ := inv_pos.2 (sub_pos.2 hβ)
  have h0 : avgRate (warmupLr 1 1) β (1 - β)⁻¹ 0 = 1 := by
    rw [avgRate_warmup_one_defazio one_ne_zero hβ]; norm_num
  have h1 : avgRate (warmupLr 1 1) β (1 - β)⁻¹ 1 = 1 / 2 := by
    rw [avgRate_warmup_one_defazio one_ne_zero hβ]; norm_num
  have hgt : 0 < inactivePhaseEnd β (1 - β)⁻¹ 1 :=
    (lt_inactivePhaseEnd_iff hβ le_rfl 0).2
      ((avgRate_warmupLr_eq_one_iff zero_lt_one le_rfl hβ hC_pos 0).1 h0)
  have hle : ¬ (1 < inactivePhaseEnd β (1 - β)⁻¹ 1) := by
    intro hlt
    have := avgRate_warmupLr_eq_one_of_lt_inactivePhaseEnd zero_lt_one le_rfl hβ hC_pos hlt
    linarith
  omega

end ScheduleCorollaries

/-! ### 6. Almost-Sure Strict-Saddle Avoidance for One-Time Perturbed `SF-GD` -/

section OneTimePerturbedAvoidance

/-- One step of vanilla gradient descent `z ↦ z - γ_k • ∇f(z)`. -/
def gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (γ_k : ℝ) (z : E) : E :=
  z - γ_k • gradient f z

/-- Iterated gradient descent map `φ_{n-1} ∘ ⋯ ∘ φ_0` over the first `n` steps. -/
def gdIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (γ : ℕ → ℝ) : ℕ → E → E
  | 0, z => z
  | n + 1, z => gdStep f (γ n) (gdIter f γ n z)

@[simp]
private lemma gdIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (γ : ℕ → ℝ) (z : E) : gdIter f γ 0 z = z := rfl

@[simp]
private lemma gdIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (γ : ℕ → ℝ) (n : ℕ) (z : E) :
    gdIter f γ (n + 1) z = gdStep f (γ n) (gdIter f γ n z) := rfl

private lemma contDiff_gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) (γ_k : ℝ) :
    ContDiff ℝ 1 (gdStep f γ_k) :=
  contDiff_id.sub ((contDiff_const (c := γ_k)).smul (hf2.gradient_right (m := 1) le_rfl))

private lemma hasFDerivAt_gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) (γ_k : ℝ) (z : E) :
    HasFDerivAt (gdStep f γ_k)
      (ContinuousLinearMap.id ℝ E - γ_k • TauCeti.hessianOperator f z) z :=
  (hasFDerivAt_id z).sub ((hf2.contDiffAt (n := 2) (x := z)).hasFDerivAt_gradient.const_smul γ_k)

private lemma bijective_fderiv_gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f)
    {L : ℝ} (hL_pos : 0 < L) (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {γ_k : ℝ} (hγ₀ : 0 ≤ γ_k) (hγ_ub : γ_k < 1 / L) (z : E) :
    Function.Bijective (fderiv ℝ (gdStep f γ_k) z) := by
  rw [(hasFDerivAt_gdStep hf2 γ_k z).fderiv]
  let A : E →ₗ[ℝ] E := (ContinuousLinearMap.id ℝ E - γ_k • TauCeti.hessianOperator f z).toLinearMap
  have hA_inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; rw [LinearMap.mem_ker] at hv
    have hv_eq : v = γ_k • TauCeti.hessianOperator f z v := sub_eq_zero.1 hv
    by_contra hne
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hne
    have hH_le := norm_hessianOperator_le_of_contDiff hf2 hL z
    have hmul_lt : γ_k * L < 1 := (lt_div_iff₀ hL_pos).1 hγ_ub
    have hnorm_le : ‖v‖ ≤ (γ_k * L) * ‖v‖ := by
      calc ‖v‖ = ‖γ_k • TauCeti.hessianOperator f z v‖ := by conv_lhs => rw [hv_eq]
        _ = γ_k * ‖TauCeti.hessianOperator f z v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hγ₀]
        _ ≤ γ_k * (‖TauCeti.hessianOperator f z‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hγ₀
        _ ≤ γ_k * (L * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_le hv_pos.le) hγ₀
        _ = (γ_k * L) * ‖v‖ := by ring
    linarith [mul_lt_mul_of_pos_right hmul_lt hv_pos]
  exact ⟨hA_inj, LinearMap.injective_iff_surjective.1 hA_inj⟩

private lemma contDiff_gdIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) (γ : ℕ → ℝ) (n : ℕ) :
    ContDiff ℝ 1 (gdIter f γ n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact (contDiff_gdStep hf2 (γ n)).comp ih

private lemma bijective_fderiv_gdIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f)
    {L : ℝ} (hL_pos : 0 < L) (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {γ : ℕ → ℝ} {n : ℕ} (hγ : ∀ j < n, 0 ≤ γ j ∧ γ j < 1 / L) (z : E) :
    Function.Bijective (fderiv ℝ (gdIter f γ n) z) := by
  induction n generalizing z with
  | zero =>
    have hid : gdIter f γ 0 = id := rfl
    rw [hid, fderiv_id]; exact Function.bijective_id
  | succ n ih =>
    have h1 : DifferentiableAt ℝ (gdStep f (γ n)) (gdIter f γ n z) :=
      (hasFDerivAt_gdStep hf2 (γ n) (gdIter f γ n z)).differentiableAt
    have h2 : DifferentiableAt ℝ (gdIter f γ n) z :=
      ((contDiff_gdIter hf2 γ n).differentiable one_ne_zero) z
    have hcomp : gdIter f γ (n + 1) = gdStep f (γ n) ∘ gdIter f γ n := rfl
    rw [hcomp, fderiv_comp z h1 h2]
    exact (bijective_fderiv_gdStep hf2 hL_pos hL (hγ n (Nat.lt_succ_self n)).1
      (hγ n (Nat.lt_succ_self n)).2 (gdIter f γ n z)).comp
      (ih (fun j hj ↦ hγ j (Nat.lt_succ_of_lt hj)) z)

/-- Before and at the perturbation step `m₀`, when `c k = 1` for all `k < m₀`, the one-time
perturbed `SF-GD` iterates satisfy `x_k = z_k = gdIter f γ k x₀`. -/
theorem perturbedSfgd_eq_gdIter_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k m₀ : ℕ} (hk : k ≤ m₀) {c : ℕ → ℝ} (hc : ∀ j < m₀, c j = 1)
    (f : E → ℝ) (x₀ : E) (β : ℝ) (γ : ℕ → ℝ) (ξ : E) :
    perturbedSfgdX f x₀ β γ c m₀ ξ k = gdIter f γ k x₀ ∧
      perturbedSfgdZ f x₀ β γ c m₀ ξ k = gdIter f γ k x₀ := by
  rw [perturbedSfgdX_eq_sfgdX_of_le hk, perturbedSfgdZ_eq_sfgdZ_of_le hk]
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihx, ihz⟩ := ih (Nat.le_of_succ_le hk)
    have hck : c k = 1 := hc k (Nat.lt_of_succ_le hk)
    have hyk : sfgdY f x₀ β γ c k = gdIter f γ k x₀ := by
      rw [sfgdY_apply, ihz, ihx, ← add_smul, sub_add_cancel, one_smul]
    have hzk : sfgdZ f x₀ β γ c (k + 1) = gdIter f γ (k + 1) x₀ := by
      rw [sfgdZ_succ, ihz, hyk]; rfl
    have hxk : sfgdX f x₀ β γ c (k + 1) = gdIter f γ (k + 1) x₀ := by
      rw [sfgdX_succ, hck, sub_self, zero_smul, zero_add, one_smul, hzk]
    exact ⟨hxk, hzk⟩

/-- After the one-time perturbation `ξ` at step `m₀`, when `β ≠ 1` and `c i = 1` for all `i < m₀`,
the post-kick `(y_{m₀ + j}, x_{m₀ + j})` trajectory evolves as a nonautonomous orbit of
`fun i ↦ sfgdNonautoMap f β γ c (i + m₀)` starting from
`(gdIter f γ m₀ x₀ + (1 - β) • ξ, gdIter f γ m₀ x₀)`. -/
theorem perturbedSfgd_post_kick_orbit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {β : ℝ} (hβ : β ≠ 1) {m₀ : ℕ} {c : ℕ → ℝ} (hc : ∀ i < m₀, c i = 1)
    (f : E → ℝ) (x₀ : E) (γ : ℕ → ℝ) (ξ : E) (j : ℕ) :
    (perturbedSfgdY f x₀ β γ c m₀ ξ (m₀ + j),
      perturbedSfgdX f x₀ β γ c m₀ ξ (m₀ + j)) =
      Dynamics.nonautOrbit (fun i ↦ sfgdNonautoMap f β γ c (i + m₀))
        (gdIter f γ m₀ x₀ + (1 - β) • ξ, gdIter f γ m₀ x₀) j := by
  induction j with
  | zero =>
    obtain ⟨hx_m, hz_m⟩ := perturbedSfgd_eq_gdIter_of_le le_rfl hc f x₀ β γ ξ
    rw [Nat.add_zero, Dynamics.nonautOrbit_zero, Prod.mk.injEq]
    refine ⟨?_, hx_m⟩
    rw [perturbedSfgdY_at_kick, hz_m, hx_m]; module
  | succ j ih =>
    rw [← Nat.add_assoc, Dynamics.nonautOrbit_succ, ← ih,
      perturbedSfgd_two_seq_step_of_ge hβ (Nat.le_add_right m₀ j) f x₀ γ c ξ,
      Nat.add_comm m₀ j]

/-- General `k₀` (`m₀ = k₀ + 1`) strict-saddle avoidance theorem for one-time perturbed `SF-GD`:
if `x₀` and `ξ` are independent random vectors in `ℝ^d` whose distributions are absolutely
continuous with respect to Lebesgue measure, `c_k = 1` for `k < m₀`, `c_k < 1` for `k ≥ m₀`,
`c_k → 0`, `0 < γ_min ≤ γ_k ≤ γ_max < 1 / L`, and `0 ≤ β < 1`, then the perturbed `SF-GD`
trajectory almost surely does not converge to `(xStar, xStar)` for any strict saddle point `xStar`
of `f`. -/
theorem one_time_perturbed_sfgd_avoids_strict_saddles {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : ContDiff ℝ 2 f)
    {L : ℝ} (hL_pos : 0 < L) (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {γ_min γ_max : ℝ} (hγ_min : 0 < γ_min) (hγ_max : γ_max < 1 / L)
    {γ c : ℕ → ℝ} (hγ : ∀ k : ℕ, γ_min ≤ γ k ∧ γ k ≤ γ_max)
    (m₀ : ℕ) (hc_pre : ∀ k < m₀, c k = 1) (hc_post : ∀ k ≥ m₀, c k < 1)
    (hc_tendsto : Filter.Tendsto c Filter.atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (x₀_rv ξ_rv : Ω → EuclideanSpace ℝ (Fin d))
    (hx₀_meas : Measurable x₀_rv) (hξ_meas : Measurable ξ_rv)
    (hindep : IndepFun x₀_rv ξ_rv ℙ)
    (hx₀_ac : ℙ.map x₀_rv ≪ volume) (hξ_ac : ℙ.map ξ_rv ≪ volume) :
    ∀ᵐ ω ∂ℙ, ∀ xStar : EuclideanSpace ℝ (Fin d), IsStrictSaddle f xStar →
      ¬ Tendsto
          (fun k ↦ (perturbedSfgdY f (x₀_rv ω) β γ c m₀ (ξ_rv ω) k,
            perturbedSfgdX f (x₀_rv ω) β γ c m₀ (ξ_rv ω) k))
          atTop (nhds (xStar, xStar)) := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  let e := prodLp2EuclideanEquiv d
  let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin (d + d)) := fun p ↦ e (WithLp.toLp 2 p)
  have hΨ_cont : Continuous Ψ := e.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)
  let h_euc : ℕ → EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin (d + d)) :=
    sfgdNonautoMapEuc f β γ c
  let S_euc : Set (EuclideanSpace ℝ (Fin (d + d))) :=
    {wStar | ∃ xStar : EuclideanSpace ℝ (Fin d), IsStrictSaddle f xStar ∧ wStar = Ψ (xStar, xStar)}
  have hC1 : ∀ j : ℕ, ContDiff ℝ 1 (h_euc (j + m₀)) :=
    fun j ↦ contDiff_sfgdNonautoMapEuc hf2 β γ c (j + m₀)
  have hγ_ub_β : ∀ k : ℕ, γ k < 1 / ((1 - β) * L) := fun k ↦
    (hγ k).2.trans_lt (hγ_max.trans_le
      (one_div_le_one_div_of_le (mul_pos h1β hL_pos)
        (mul_le_of_le_one_left hL_pos.le (by linarith))))
  have hBij : ∀ j : ℕ,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + d)))),
        Function.Bijective (fderiv ℝ (h_euc (j + m₀)) x) := fun j ↦
    Eventually.of_forall fun x ↦
      bijective_fderiv_sfgdNonautoMapEuc hf2 hL_pos hL hβ₁
        (hc_post (j + m₀) (Nat.le_add_left m₀ j))
        (hγ_min.le.trans (hγ (j + m₀)).1) (hγ_ub_β (j + m₀)) x
  have hS_NPH : ∀ wStar ∈ S_euc,
      Dynamics.IsNPHUnstableFixedPoint (fun j ↦ h_euc (j + m₀)) wStar := by
    rintro wStar ⟨xStar, hsaddle, rfl⟩
    exact (strictSaddle_isNPHUnstableFixedPoint_euc hf2 hL_pos hL hβ₀ hβ₁ hsaddle
      hγ_min hγ_max hγ hc_tendsto).shiftTime m₀
  let W_euc : Set (EuclideanSpace ℝ (Fin (d + d))) :=
    {q₀ | ∃ wStar ∈ S_euc,
      Tendsto (Dynamics.nonautOrbit (fun j ↦ h_euc (j + m₀)) q₀) atTop (nhds wStar)}
  have hW_null : volume W_euc = 0 := Dynamics.musat_avoidance_set_eq_zero volume hC1 hBij hS_NPH
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := gdIter f γ m₀
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_gdIter hf2 γ m₀
  have hφ_bij : ∀ z : EuclideanSpace ℝ (Fin d), Function.Bijective (fderiv ℝ φ z) :=
    bijective_fderiv_gdIter hf2 hL_pos hL
      (fun j _ ↦ ⟨hγ_min.le.trans (hγ j).1, (hγ j).2.trans_lt hγ_max⟩)
  let Z_rv : Ω → EuclideanSpace ℝ (Fin d) := φ ∘ x₀_rv
  have hZ_meas : Measurable Z_rv := hφ_c1.continuous.measurable.comp hx₀_meas
  have hZ_ac : ℙ.map Z_rv ≪ volume := by
    rw [← Measure.map_map hφ_c1.continuous.measurable hx₀_meas]
    exact absolutelyContinuous_map_of_contDiff_bijective_fderiv hx₀_ac hφ_c1 hφ_bij
  have hZξ_ac : ℙ.map (fun ω ↦ (Z_rv ω, ξ_rv ω)) ≪ volume.prod volume := by
    rw [(hindep.comp hφ_c1.continuous.measurable measurable_id).map_prod_eq_prod_map_map
      hZ_meas.aemeasurable hξ_meas.aemeasurable]
    exact hZ_ac.prod hξ_ac
  let pair_rv : Ω → EuclideanSpace ℝ (Fin (d + d)) := fun ω ↦ Ψ (Z_rv ω, ξ_rv ω)
  have hpair_meas : Measurable pair_rv := hΨ_cont.measurable.comp (hZ_meas.prodMk hξ_meas)
  have hpair_ac : ℙ.map pair_rv ≪ volume := by
    have hcomp_eq : pair_rv = Ψ ∘ (fun ω ↦ (Z_rv ω, ξ_rv ω)) := rfl
    rw [hcomp_eq, ← Measure.map_map hΨ_cont.measurable (hZ_meas.prodMk hξ_meas),
      ← (measurePreserving_prodLp2EuclideanEquiv_toLp d).map_eq]
    exact hZξ_ac.map hΨ_cont.measurable
  let T_lin : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun p ↦ (p.1 + (1 - β) • p.2, p.1)
      invFun := fun q ↦ (q.2, (1 - β)⁻¹ • (q.1 - q.2))
      left_inv := fun ⟨u, v⟩ ↦ by ext <;> simp [smul_smul, inv_mul_cancel₀ h1β.ne']
      right_inv := fun ⟨p, q⟩ ↦ by ext <;> simp [smul_smul, mul_inv_cancel₀ h1β.ne']
      map_add' := fun p₁ p₂ ↦ by ext <;> simp [smul_add]; abel
      map_smul' := fun r p ↦ by ext <;> simp [smul_add, smul_smul, mul_comm] }
  let e_prod : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  let T_euc : EuclideanSpace ℝ (Fin (d + d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
    (e.symm.toLinearEquiv ≪≫ₗ e_prod ≪≫ₗ T_lin ≪≫ₗ e_prod.symm ≪≫ₗ
      e.toLinearEquiv).toContinuousLinearEquiv
  have hT_c1 : ContDiff ℝ 1 T_euc := T_euc.toContinuousLinearMap.contDiff
  have hT_bij : ∀ q : EuclideanSpace ℝ (Fin (d + d)), Function.Bijective (fderiv ℝ T_euc q) := by
    intro q; rw [T_euc.fderiv]; exact T_euc.bijective
  let q₀_rv : Ω → EuclideanSpace ℝ (Fin (d + d)) := T_euc ∘ pair_rv
  have hq₀_meas : Measurable q₀_rv := T_euc.continuous.measurable.comp hpair_meas
  have hq₀_ac : ℙ.map q₀_rv ≪ volume := by
    rw [← Measure.map_map T_euc.continuous.measurable hpair_meas]
    exact absolutelyContinuous_map_of_contDiff_bijective_fderiv hpair_ac hT_c1 hT_bij
  have hq₀_W : ℙ (q₀_rv ⁻¹' W_euc) = 0 :=
    Measure.preimage_null_of_map_null hq₀_meas.aemeasurable (hq₀_ac hW_null)
  have hsub : {ω : Ω | ∃ xStar : EuclideanSpace ℝ (Fin d), IsStrictSaddle f xStar ∧
      Tendsto (fun k ↦ (perturbedSfgdY f (x₀_rv ω) β γ c m₀ (ξ_rv ω) k,
        perturbedSfgdX f (x₀_rv ω) β γ c m₀ (ξ_rv ω) k)) atTop (nhds (xStar, xStar))} ⊆
      q₀_rv ⁻¹' W_euc := by
    rintro ω ⟨xStar, hsaddle, htend⟩
    refine ⟨Ψ (xStar, xStar), ⟨xStar, hsaddle, rfl⟩, ?_⟩
    have htend_shift : Tendsto
        (fun j ↦ (perturbedSfgdY f (x₀_rv ω) β γ c m₀ (ξ_rv ω) (m₀ + j),
          perturbedSfgdX f (x₀_rv ω) β γ c m₀ (ξ_rv ω) (m₀ + j)))
        atTop (nhds (xStar, xStar)) := by
      have := (tendsto_add_atTop_iff_nat m₀).2 htend
      simpa only [Nat.add_comm] using this
    have horbit_eq : ∀ j : ℕ,
        Dynamics.nonautOrbit (fun i ↦ h_euc (i + m₀)) (q₀_rv ω) j =
          Ψ (perturbedSfgdY f (x₀_rv ω) β γ c m₀ (ξ_rv ω) (m₀ + j),
            perturbedSfgdX f (x₀_rv ω) β γ c m₀ (ξ_rv ω) (m₀ + j)) := by
      intro j
      have hq₀_eq : q₀_rv ω =
          Ψ (gdIter f γ m₀ (x₀_rv ω) + (1 - β) • ξ_rv ω, gdIter f γ m₀ (x₀_rv ω)) := by
        change e (e_prod.symm (T_lin (e_prod (e.symm (e (WithLp.toLp 2 (Z_rv ω, ξ_rv ω))))))) =
          e (WithLp.toLp 2 (φ (x₀_rv ω) + (1 - β) • ξ_rv ω, φ (x₀_rv ω)))
        rw [e.symm_apply_apply]
        rfl
      rw [hq₀_eq, perturbedSfgd_post_kick_orbit hβ₁.ne hc_pre]
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Dynamics.nonautOrbit_succ, Dynamics.nonautOrbit_succ, ih]
        dsimp only [h_euc, sfgdNonautoMapEuc_apply, Ψ]
        rw [e.symm_apply_apply, sfgdNonautoMapLp_apply, WithLp.ofLp_toLp]
    rw [funext horbit_eq]
    exact hΨ_cont.continuousAt.tendsto.comp htend_shift
  have hbad_null := measure_mono_null hsub hq₀_W
  rw [ae_iff]
  convert hbad_null using 2
  ext ω
  simp only [mem_ofPred_eq, not_forall, not_not, exists_prop]

/-- Almost-sure strict-saddle avoidance for one-time perturbed `SF-GD` under linear warmup
`γ_k = warmupLr γ Tw k` and clipped averaging rates `c_k = avgRate (warmupLr γ Tw) β C k`, with
the one-time kick applied at `inactivePhaseEnd β C Tw = (inactiveThreshold β C Tw + 1).toNat`. -/
theorem one_time_perturbed_sfgd_avoids_strict_saddles_warmup {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : ContDiff ℝ 2 f)
    {L : ℝ} (hL_pos : 0 < L) (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {β γ C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / L)
    {Tw : ℕ} (hTw : 1 ≤ Tw) (hC_pos : 0 < C)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (x₀_rv ξ_rv : Ω → EuclideanSpace ℝ (Fin d))
    (hx₀_meas : Measurable x₀_rv) (hξ_meas : Measurable ξ_rv)
    (hindep : IndepFun x₀_rv ξ_rv ℙ)
    (hx₀_ac : ℙ.map x₀_rv ≪ volume) (hξ_ac : ℙ.map ξ_rv ≪ volume) :
    ∀ᵐ ω ∂ℙ, ∀ xStar : EuclideanSpace ℝ (Fin d), IsStrictSaddle f xStar →
      ¬ Tendsto
          (fun k ↦ (perturbedSfgdY f (x₀_rv ω) β (warmupLr γ Tw)
              (avgRate (warmupLr γ Tw) β C) (inactivePhaseEnd β C Tw)
              (ξ_rv ω) k,
            perturbedSfgdX f (x₀_rv ω) β (warmupLr γ Tw)
              (avgRate (warmupLr γ Tw) β C) (inactivePhaseEnd β C Tw)
              (ξ_rv ω) k))
          atTop (nhds (xStar, xStar)) := by
  have hTw_pos : (0 : ℝ) < Tw := Nat.cast_pos.2 (by omega)
  have hTw_ge_one : (1 : ℝ) ≤ Tw := by exact_mod_cast hTw
  let γ_min : ℝ := γ / (Tw : ℝ)
  have hγ_min : 0 < γ_min := div_pos hγ_pos hTw_pos
  have hγ_bounds : ∀ k : ℕ, γ_min ≤ warmupLr γ Tw k ∧ warmupLr γ Tw k ≤ γ := by
    intro k
    refine ⟨?_, warmupLr_le hγ_pos.le Tw k⟩
    change γ / (Tw : ℝ) ≤ γ * min 1 ((k + 1 : ℝ) / (Tw : ℝ))
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hγ_pos.le
    · simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hTw_ge_one
    · exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hTw_pos.le
  exact one_time_perturbed_sfgd_avoids_strict_saddles hf2 hL_pos hL hβ₀ hβ₁
    hγ_min hγ_lt hγ_bounds (inactivePhaseEnd β C Tw)
    (fun k hk ↦ avgRate_warmupLr_eq_one_of_lt_inactivePhaseEnd hγ_pos hTw hβ₁ hC_pos hk)
    (fun k hk ↦ avgRate_warmupLr_lt_one_of_inactivePhaseEnd_le hγ_pos hTw hβ₁ hC_pos hk)
    (tendsto_avgRate_warmupLr_zero hγ_pos hTw hβ₁ hC_pos)
    ℙ x₀_rv ξ_rv hx₀_meas hξ_meas hindep hx₀_ac hξ_ac

/-- Almost-sure strict-saddle avoidance for one-time perturbed `SF-GD` without warmup (`T_w = 1`,
constant learning rate `γ_k = γ`, standard averaging weights `c_{k+1} = 1 / (k + 1)`), with the
one-time perturbation `ξ` applied after `z_1` and `x_1` are computed (`m₀ = 1`). -/
theorem one_time_perturbed_sfgd_avoids_strict_saddles_no_warmup {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : ContDiff ℝ 2 f)
    {L : ℝ} (hL_pos : 0 < L) (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {β γ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / L)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (x₀_rv ξ_rv : Ω → EuclideanSpace ℝ (Fin d))
    (hx₀_meas : Measurable x₀_rv) (hξ_meas : Measurable ξ_rv)
    (hindep : IndepFun x₀_rv ξ_rv ℙ)
    (hx₀_ac : ℙ.map x₀_rv ≪ volume) (hξ_ac : ℙ.map ξ_rv ≪ volume) :
    ∀ᵐ ω ∂ℙ, ∀ xStar : EuclideanSpace ℝ (Fin d), IsStrictSaddle f xStar →
      ¬ Tendsto
          (fun k ↦ (perturbedSfgdY f (x₀_rv ω) β (fun _ ↦ γ)
              (fun j ↦ 1 / ((j : ℝ) + 1)) 1 (ξ_rv ω) k,
            perturbedSfgdX f (x₀_rv ω) β (fun _ ↦ γ)
              (fun j ↦ 1 / ((j : ℝ) + 1)) 1 (ξ_rv ω) k))
          atTop (nhds (xStar, xStar)) := by
  have hC_pos : 0 < (1 - β)⁻¹ := inv_pos.2 (sub_pos.2 hβ₁)
  have hm₀ : inactivePhaseEnd β (1 - β)⁻¹ 1 = 1 := inactivePhaseEnd_defazio_one hβ₁
  have hc_eq : avgRate (warmupLr γ 1) β (1 - β)⁻¹ = fun j : ℕ ↦ 1 / ((j : ℝ) + 1) :=
    funext (avgRate_warmup_one_defazio hγ_pos.ne' hβ₁)
  have hγ_eq : warmupLr γ 1 = fun _ ↦ γ := funext (warmupLr_one γ)
  have h := one_time_perturbed_sfgd_avoids_strict_saddles_warmup hf2 hL_pos hL hβ₀ hβ₁
    hγ_pos hγ_lt le_rfl hC_pos ℙ x₀_rv ξ_rv hx₀_meas hξ_meas hindep hx₀_ac hξ_ac
  rw [hm₀, hc_eq, hγ_eq] at h
  exact h

/-- Schedule-form specialization of `one_time_perturbed_sfgd_avoids_strict_saddles_no_warmup`
using `warmupLr γ 1` and `avgRate (warmupLr γ 1) β (1 - β)⁻¹`. -/
theorem one_time_perturbed_sfgd_avoids_strict_saddles_warmup_one {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : ContDiff ℝ 2 f)
    {L : ℝ} (hL_pos : 0 < L) (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {β γ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / L)
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (x₀_rv ξ_rv : Ω → EuclideanSpace ℝ (Fin d))
    (hx₀_meas : Measurable x₀_rv) (hξ_meas : Measurable ξ_rv)
    (hindep : IndepFun x₀_rv ξ_rv ℙ)
    (hx₀_ac : ℙ.map x₀_rv ≪ volume) (hξ_ac : ℙ.map ξ_rv ≪ volume) :
    ∀ᵐ ω ∂ℙ, ∀ xStar : EuclideanSpace ℝ (Fin d), IsStrictSaddle f xStar →
      ¬ Tendsto
          (fun k ↦ (perturbedSfgdY f (x₀_rv ω) β (warmupLr γ 1)
              (avgRate (warmupLr γ 1) β (1 - β)⁻¹) 1 (ξ_rv ω) k,
            perturbedSfgdX f (x₀_rv ω) β (warmupLr γ 1)
              (avgRate (warmupLr γ 1) β (1 - β)⁻¹) 1 (ξ_rv ω) k))
          atTop (nhds (xStar, xStar)) := by
  have hC_pos : 0 < (1 - β)⁻¹ := inv_pos.2 (sub_pos.2 hβ₁)
  have hm₀ : inactivePhaseEnd β (1 - β)⁻¹ 1 = 1 := inactivePhaseEnd_defazio_one hβ₁
  have h := one_time_perturbed_sfgd_avoids_strict_saddles_warmup hf2 hL_pos hL hβ₀ hβ₁
    hγ_pos hγ_lt le_rfl hC_pos ℙ x₀_rv ξ_rv hx₀_meas hξ_meas hindep hx₀_ac hξ_ac
  rw [hm₀] at h
  exact h

end OneTimePerturbedAvoidance

end Papers.arxiv_2607_09167

end
