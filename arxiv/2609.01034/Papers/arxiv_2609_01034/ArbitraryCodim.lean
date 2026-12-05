module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, "The Multiple Timescales
   of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow",
   arXiv:2609.01034 (v1), https://arxiv.org/abs/2609.01034. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SymmetricFrobenius
public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_01034.Defs
public import Papers.arxiv_2609_01034.SecularLemmas

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Module
import Papers.arxiv_2609_01034.MultiscaleTaylor
import TauCeti.Analysis.Calculus.Gradient

/-!
# Arbitrary-Codimension Self-Stabilization, Persistence, and Loss Expansion (`arXiv:2609.01034v1`)

This module formalizes Section 6 and Appendices C--D of Raphaël Berthier, *"The Multiple
Timescales of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central
Flow"* (`arXiv:2609.01034v1`), together with the Figure 2 multi-eigenvalue persistence analysis
and a globally valid sharp-valley non-vacuity witness on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)`, under standard Lean axioms.

## Main results

* `Papers.arxiv_2609_01034.result_general`: Result 6.1, establishing
  the $C \oplus^\perp C^\perp$ spectral split of $x_1$, the arbitrary-codimension
  self-stabilization system `\eqref{eq:self-stab-general}` for $(a_1, U_1)$, unconditional
  existence of a multiplier curve $\Sigma(t_3) \in \mathrm{Sym}_+ X$, and ergodic identification
  $\Sigma = \iota_C \langle a_1 a_1^\top \rangle_{t_2} P_C$.
* `Papers.arxiv_2609_01034.comp_adjoint_eq_smul_id_of_finrank_eq_one`,
  `Papers.arxiv_2609_01034.range_comp_adjoint_eq_range`,
  `Papers.arxiv_2609_01034.exists_criticalCompression_comp_adjoint_eq_neg_two_smul`:
  codimension-one reduction ($\Psi \Psi^* = c\,\mathrm{Id}$) and general Hilbert-space image
  identity $\mathrm{im}(\Psi \Psi^*) = \mathrm{im}(\Psi)$ proving solvability of
  $\Psi \Psi^*[\widetilde{\Sigma}] = -2\,\Psi[\nabla_y h(0, y_0)]$.
* `Papers.arxiv_2609_01034.coro_general`: Corollary 6.2, establishing
  $f_\varepsilon = \min g + \varepsilon f_2 + o(\varepsilon)$, fast-time convergence
  $f_2 \to h(0, y_0) + \|a_1\|^2 / \eta$, and $\langle f_2 \rangle_{t_2} \to h(0, y_0) +
  \mathrm{Tr}(\Sigma) / \eta$.
* `Papers.arxiv_2609_01034.fig2_two_eigenvalues_persistence` and
  `Papers.arxiv_2609_01034.witness_joint_nonvacuity`: Figure 2 rank-one obstruction and
  rank-two PSD solvability on $\mathbb{R}^2 \times \mathbb{R}^3$, plus a globally valid
  non-vacuity witness satisfying every hypothesis of Result 6.1 and Corollary 6.2 simultaneously.

## Source correspondence (`arXiv:2609.01034v1`)

* `notes.tex`, Section 2 (`fig:general`, lines 154--165).
* `notes.tex`, Section 6 (`sec:general`, `result:general`,
  `eq:self-stab-general`, `coro:general`, lines 488--547).
* `notes.tex`, Appendices C--D (lines 833--998).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-! ### 1. Analytical, Smoothness, and Cone-Geometry Helpers -/

section Helpers

private theorem tendsto_sqrt_Ioi_zero' : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private theorem orthogonalProjectionOnto_eq_subtypeL_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E) :
    U.orthogonalProjectionOnto = U.subtypeL.adjoint := by
  rw [← U.adjoint_orthogonalProjection_eq_subtypeL, ContinuousLinearMap.adjoint_adjoint]

private theorem contDiff_valleyX {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞} :
    ContDiff ℝ n (valleyX : ValleySpace X Y → X) :=
  (funext fun z ↦ (valleyFst_apply X Y z).symm) ▸ (valleyFst X Y).contDiff

private theorem contDiff_valleyY {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞} :
    ContDiff ℝ n (valleyY : ValleySpace X Y → Y) :=
  (funext fun z ↦ (valleySnd_apply X Y z).symm) ▸ (valleySnd X Y).contDiff

private theorem isClosed_isPositive (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] : IsClosed {M : SymmetricFrobenius A | M.IsPositive} := by
  rw [show {M : SymmetricFrobenius A | M.IsPositive} =
      ⋂ x : A, {M | 0 ≤ ⟪M, SymmetricFrobenius.rankOneSelf x⟫_ℝ} from Set.ext fun M ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, SymmetricFrobenius.inner_rankOneSelf]
    exact SymmetricFrobenius.isPositive_iff_forall_inner_nonneg M]
  exact isClosed_iInter fun x ↦ isClosed_Ici.preimage
    ((innerSL ℝ (SymmetricFrobenius.rankOneSelf x)).continuous.congr fun _ ↦ real_inner_comm _ _)

private theorem contDiff_valleyQuad {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞}
    {H : Y → SymmetricFrobenius X} (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun z : ValleySpace X Y ↦ (2⁻¹ : ℝ) * ⟪valleyX z, (H (valleyY z)).toCLM
      (valleyX z)⟫_ℝ) :=
  contDiff_const.mul (contDiff_valleyX.inner ℝ (by
    simpa only [Function.comp_apply, SymmetricFrobenius.toCLMCLM_apply] using
      (SymmetricFrobenius.toCLMCLM.contDiff.comp (hH.comp contDiff_valleyY)).clm_apply
        contDiff_valleyX))

end Helpers

/-! ### 2. Result 6.1: Arbitrary-Codimension Self-Stabilization and Central Flow -/

section ResultGeneral

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem differentiable_valley_z₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ValleySpace X Y →L[ℝ] E) {Q : ValleySpace X Y → E} (hPQ : ∀ z, P z = Q z)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (t₁ : ℕ) (t₃ : ℝ) :
    Differentiable ℝ (fun s ↦ Q (z₁ t₁ s t₃)) := by
  simpa only [Function.comp_def, id_eq, hPQ] using (P.contDiff.comp ((he.contDiff_z₁ t₁).comp
    (contDiff_id.prodMk (contDiff_const (c := t₃))))).differentiable one_ne_zero

private theorem clm_partialT2_of_differentiable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {φ : ℝ → ℝ → E} {t₂ t₃ : ℝ} (hφ : DifferentiableAt ℝ (fun s ↦ φ s t₃) t₂) :
    L (partialT2 φ t₂ t₃) = partialT2 (fun u v ↦ L (φ u v)) t₂ t₃ := by
  rw [partialT2_def, partialT2_def]
  exact ((L.hasFDerivAt (x := φ t₂ t₃)).comp_hasDerivAt t₂ hφ.hasDerivAt).deriv.symm

private theorem isBounded_range_map {ι Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Z →L[ℝ] E) {φ : ι → Z}
    (hbdd : Bornology.IsBounded (Set.range φ)) :
    Bornology.IsBounded (Set.range fun k : ι ↦ L (φ k)) :=
  (L.lipschitzWith.isBounded_image hbdd).subset fun _ ⟨k, hk⟩ ↦ ⟨φ k, Set.mem_range_self k, hk⟩

/-- Fast-timescale spectral split of $x_1$ into alternating critical amplitude
$P_C x_1 = (-1)^{t_1} a_1$ and summably decaying orthogonal transient $P_{C^\perp} x_1 \to 0$
(`notes.tex`, Result 6.1(ii), line 502 and line 865). -/
theorem arbitraryCodim_x₁_split {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    (∀ t₁ : ℕ, C.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)) = (-1 : ℝ) ^ t₁ • a₁) ∧
      Tendsto (fun t₁ : ℕ ↦ Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃))) atTop (𝓝 0) ∧
      Summable (fun t₁ : ℕ ↦ ‖Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃))‖) :=
  let hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  let hs := fun t₁ ↦ order_half_sharp_eq hg hh hV he hx₀ t₁ t₂ t₃
  let hle := ((mem_stableValley_iff g η _).mp (hstable 0 0 t₃)).2
  ⟨fun t₁ ↦ orthogonalProjection_criticalSubspace_eq_alternating hg2 hs t₁,
    tendsto_orthogonalProjection_criticalSubspace_orthogonal hg2 hη (hsp t₃) hle hs,
    summable_norm_orthogonalProjection_criticalSubspace_orthogonal hg2 hη (hsp t₃) hle hs⟩

/-- First self-stabilization ODE $\partial_{t_2} a_1 = \eta U_1 a_1$ (`notes.tex`,
`\eqref{eq:self-stab-general}`, line 511). -/
theorem arbitraryCodim_selfStab_a₁ {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    let U₁ := criticalCompression g η y₀ (valleyY (z₁ 0 t₂ t₃))
    HasDerivAt a₁ (η • U₁.toCLM (a₁ t₂)) t₂ := by
  intro y₀ C a₁ U₁
  let P_C := C.orthogonalProjectionOnto; let φ : ℕ → C := fun k ↦ P_C (valleyX (z₂ k t₂ t₃))
  have hS_proj (x : X) : η • P_C (sharpHessianOp g (valleyPoint 0 y₀) x) = (2 : ℝ) • P_C x := by
    refine ext_inner_right ℝ fun u ↦ ?_; simp only [P_C, real_inner_smul_left]
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← ContinuousLinearMap.coe_coe,
      isSymmetric_sharpHessianOp (hg.of_le (by norm_num)) (valleyPoint 0 y₀) x u,
      ContinuousLinearMap.coe_coe, ← real_inner_smul_right,
      (mem_criticalSubspace_iff g η y₀ u).mp u.2, real_inner_smul_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hsplit := fun s ↦ arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable s t₃
  let v₁ : X := C.subtypeL (a₁ t₂)
  let w : ℕ → X := fun t₁ ↦ Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)))
  have hw_summ : Summable (fun t₁ ↦ ‖w t₁‖) :=
    (hsplit t₂).2.2.congr fun _ ↦ (Submodule.norm_coe _).symm
  obtain ⟨M, hM⟩ := hw_summ.tendsto_atTop_zero.cauchySeq.isBounded_range.exists_pos_norm_le
  have hx₁_decomp (t₁ : ℕ) : valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ • v₁ + w t₁ :=
    (eq_subtypeL_orthogonalProjection_add_orthogonal C _).trans (by rw [(hsplit t₂).1 t₁]; rfl)
  have hdx₁ (t₁ : ℕ) := differentiable_valley_z₁ (valleyFst X Y) (valleyFst_apply X Y) he t₁ t₃
  have hda₁ : Differentiable ℝ a₁ := fun s ↦ P_C.differentiableAt.comp s (hdx₁ 0 s)
  let Dₓ := sharpHessianDerivX g 0 y₀
  let D_y₁ := (sharpHessianDerivY g 0 y₀ (valleyY (z₁ 0 t₂ t₃))).toCLM
  let α : C := -η • P_C (gradX h 0 y₀) - (η * 2⁻¹) • P_C ((Dₓ v₁).toCLM v₁)
  let β : C := deriv a₁ t₂ - η • U₁.toCLM (a₁ t₂)
  let γ : ℕ → C := fun t₁ ↦ -((η * 2⁻¹) • P_C ((-1 : ℝ) ^ t₁ • ((Dₓ v₁).toCLM (w t₁) +
    (Dₓ (w t₁)).toCLM v₁) + (Dₓ (w t₁)).toCLM (w t₁)) + η • P_C (D_y₁ (w t₁)))
  have hγ_summ : Summable (fun t₁ ↦ ‖γ t₁‖) := by
    let B := SymmetricFrobenius.toCLMCLM.comp Dₓ
    have hDx (u₁ u₂ : X) : ‖(Dₓ u₁).toCLM u₂‖ ≤ ‖B‖ * ‖u₁‖ * ‖u₂‖ :=
      SymmetricFrobenius.toCLMCLM_apply (Dₓ u₁) ▸ ((B u₁).le_opNorm u₂).trans
        (mul_le_mul_of_nonneg_right (B.le_opNorm u₁) (norm_nonneg _))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t₁ ↦ ?_)
      (hw_summ.mul_left (|η * 2⁻¹| * (2 * ‖B‖ * ‖v₁‖ + ‖B‖ * M) + |η| * ‖D_y₁‖))
    have h1 : ‖P_C ((-1 : ℝ) ^ t₁ • ((Dₓ v₁).toCLM (w t₁) + (Dₓ (w t₁)).toCLM v₁) +
        (Dₓ (w t₁)).toCLM (w t₁))‖ ≤ (2 * ‖B‖ * ‖v₁‖ + ‖B‖ * M) * ‖w t₁‖ := by
      refine (Submodule.norm_orthogonalProjectionOnto_apply_le C _).trans
        ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      linarith [(norm_add_le _ _).trans (add_le_add (hDx v₁ (w t₁)) (hDx (w t₁) v₁)),
        (hDx (w t₁) (w t₁)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [abs_of_nonneg (norm_nonneg _)] using hM.2 ‖w t₁‖ ⟨t₁, rfl⟩)
          (norm_nonneg B)) (norm_nonneg _))]
    have h2 :=
      (Submodule.norm_orthogonalProjectionOnto_apply_le C _).trans (D_y₁.le_opNorm (w t₁))
    rw [norm_neg]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (η * 2⁻¹), abs_nonneg η]
  have hsecular (t₁ : ℕ) : discreteDiff φ t₁ + (2 : ℝ) • φ t₁ = α + (-1 : ℝ) ^ t₁ • β + γ t₁ := by
    have hone := congrArg P_C (order_one_sharp_eq hg hh hV he hx₀ t₁ t₂ t₃)
    have hp2_x1 :
        P_C (partialT2 (fun u v ↦ valleyX (z₁ t₁ u v)) t₂ t₃) = (-1 : ℝ) ^ t₁ • deriv a₁ t₂ := by
      rw [clm_partialT2_of_differentiable P_C (hdx₁ t₁ t₂), partialT2_def,
        funext fun s ↦ (hsplit s).1 t₁]
      exact ((hda₁ t₂).hasDerivAt.const_smul ((-1 : ℝ) ^ t₁)).deriv
    have hp2_dx1 : P_C (partialT2 (fun u v ↦ discreteDiff (fun k ↦ valleyX (z₁ k u v)) t₁)
        t₂ t₃) = (-2 * (-1 : ℝ) ^ t₁) • deriv a₁ t₂ := by
      rw [clm_partialT2_of_differentiable P_C ((funext fun s ↦
          (discreteDiff_apply (fun k ↦ valleyX (z₁ k s t₃)) t₁).symm) ▸
          (hdx₁ (t₁ + 1) t₂).sub (hdx₁ t₁ t₂)), partialT2_def,
        show (fun s ↦ P_C (discreteDiff (fun k ↦ valleyX (z₁ k s t₃)) t₁)) =
          fun s ↦ (-2 * (-1 : ℝ) ^ t₁) • a₁ s from funext fun s ↦ by
          simp only [discreteDiff_apply, map_sub]
          rw [(hsplit s).1 (t₁ + 1), (hsplit s).1 t₁, pow_succ, ← sub_smul]; congr 1; ring]
      exact ((hda₁ t₂).hasDerivAt.const_smul (-2 * (-1 : ℝ) ^ t₁)).deriv
    have hU₁a₁ : P_C (D_y₁ v₁) = U₁.toCLM (a₁ t₂) := by
      simp [U₁, D_y₁, v₁, P_C, C, a₁, y₀, toCLM_criticalCompression_apply]
    have hDx_expand : (Dₓ (valleyX (z₁ t₁ t₂ t₃))).toCLM (valleyX (z₁ t₁ t₂ t₃)) =
        (Dₓ v₁).toCLM v₁ + (-1 : ℝ) ^ t₁ • ((Dₓ v₁).toCLM (w t₁) + (Dₓ (w t₁)).toCLM v₁) +
          (Dₓ (w t₁)).toCLM (w t₁) := by
      rw [hx₁_decomp t₁, Dₓ.map_add, Dₓ.map_smul, SymmetricFrobenius.toCLM_add,
        SymmetricFrobenius.toCLM_smul, add_apply, smul_apply]
      simp only [map_add, map_smul, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_smul]; abel
    rw [hDx_expand, hx₁_decomp t₁, map_add D_y₁, map_smul D_y₁] at hone
    simp only [map_add, map_smul, smul_add, hp2_x1, hp2_dx1, hU₁a₁] at hone
    simp only [neg_smul, discreteDiff_apply, map_sub] at hone ⊢; rw [hS_proj] at hone
    rw [show φ (t₁ + 1) - φ t₁ + (2 : ℝ) • φ t₁ = (P_C (valleyX (z₂ (t₁ + 1) t₂ t₃)) -
        P_C (valleyX (z₂ t₁ t₂ t₃)) + (-1 : ℝ) ^ t₁ • deriv a₁ t₂ +
          (-2 * (-1 : ℝ) ^ t₁) • deriv a₁ t₂) - ((-1 : ℝ) ^ t₁ • deriv a₁ t₂ +
        (-2 * (-1 : ℝ) ^ t₁) • deriv a₁ t₂) + (2 : ℝ) • φ t₁ from by module, hone]
    simp only [α, β, γ, Dₓ, D_y₁, y₀, map_add, map_smul, neg_smul, smul_add, smul_neg,
      smul_smul, sub_eq_add_neg, neg_mul]; module
  exact (sub_eq_zero.mp (beta_eq_zero_of_isBounded_secular_euclidean hγ_summ hsecular <| by
    simpa [φ, P_C, valleyFst_apply] using
      isBounded_range_map (P_C.comp (valleyFst X Y)) (he.isBounded_t₁_z₂ t₂ t₃))) ▸
    (hda₁ t₂).hasDerivAt

/-- Auxiliary $Y$-direction equation (`notes.tex`, Eq. `\eqref{eq:aux-3}`, line 937):
$\partial_{t_2} y_1 + \partial_{t_3} y_0 = -\eta(\nabla_y h(0, y_0) +
\tfrac{1}{2}\Psi^*[a_1 a_1^\top])$. -/
theorem arbitraryCodim_y₁_aux {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s); let C := criticalSubspace g η (y₀ t₃)
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let Ψ := criticalCompression g η (y₀ t₃)
    deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ + deriv y₀ t₃ =
      -η • (gradY h 0 (y₀ t₃) + (2⁻¹ : ℝ) • Ψ.adjoint (SymmetricFrobenius.rankOneSelf a₁)) := by
  intro y₀ C a₁ Ψ; let φ : ℕ → Y := fun k ↦ valleyY (z₂ k t₂ t₃)
  let L : Y := -(deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ + deriv y₀ t₃ +
      η • (gradY h 0 (y₀ t₃) + (2⁻¹ : ℝ) • Ψ.adjoint (SymmetricFrobenius.rankOneSelf a₁)))
  have hrank_lim : Tendsto (fun t₁ : ℕ ↦ SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃)))
      atTop (𝓝 (SymmetricFrobenius.rankOneSelf (C.subtypeL a₁))) := by
    have hsplit := arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable t₂ t₃; dsimp at hsplit
    let w : ℕ → X := fun t₁ ↦ Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)))
    have hlim : Tendsto (fun t₁ : ℕ ↦ SymmetricFrobenius.rankOneSelf (C.subtypeL a₁ +
        (-1 : ℝ) ^ t₁ • w t₁)) atTop (𝓝 (SymmetricFrobenius.rankOneSelf (C.subtypeL a₁))) := by
      have hw0 : Tendsto (fun t₁ : ℕ ↦ (-1 : ℝ) ^ t₁ • w t₁) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <| hsplit.2.2.tendsto_atTop_zero.congr fun t₁ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rfl
      exact ((SymmetricFrobenius.contDiff_rankOneSelf (n := ⊤)).continuous.tendsto _).comp
        (by simpa only [add_zero] using (tendsto_const_nhds (x := C.subtypeL a₁)).add hw0)
    refine hlim.congr fun t₁ ↦
      SymmetricFrobenius.toCLM_inj.mp (ContinuousLinearMap.ext fun x ↦ ?_)
    have hx₁ : valleyX (z₁ t₁ t₂ t₃) =
        (-1 : ℝ) ^ t₁ • (C.subtypeL a₁ + (-1 : ℝ) ^ t₁ • w t₁) := by
      rw [smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      exact (eq_subtypeL_orthogonalProjection_add_orthogonal C _).trans (by rw [hsplit.1 t₁]; rfl)
    rw [hx₁]; simp only [SymmetricFrobenius.toCLM_rankOneSelf, InnerProductSpace.rankOne_apply,
      inner_smul_left, RCLike.conj_to_real, smul_smul]; congr 1
    rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hdiff_lim : Tendsto (discreteDiff φ) atTop (𝓝 L) := by
    rw [show discreteDiff φ = fun t₁ : ℕ ↦ L - (η * 2⁻¹) •
        (sharpHessianDerivY g 0 (y₀ t₃)).adjoint
          (SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃)) -
            SymmetricFrobenius.rankOneSelf (C.subtypeL a₁)) from funext fun t₁ ↦ by
      have ho := order_one_valley_eq hg hh hV he hx₀ t₁ t₂ t₃; rw [partialT2_def] at ho
      rw [eq_sub_of_add_eq (by dsimp only [φ, y₀]; rw [← add_assoc]; exact ho :
        discreteDiff φ t₁ + (deriv (fun s ↦ valleyY (z₁ 0 s t₃)) t₂ + deriv y₀ t₃) =
          -η • ((2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint
            (SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃))) + gradY h 0 (y₀ t₃))),
        map_sub, ← SymmetricFrobenius.conjCLM_adjoint_rankOneSelf,
        ← orthogonalProjectionOnto_eq_subtypeL_adjoint C, ← adjoint_criticalCompression_apply]
      simp only [L]; module]
    have h1 := ((sharpHessianDerivY g 0 (y₀ t₃)).adjoint.continuous.tendsto _).comp
      (hrank_lim.sub (tendsto_const_nhds (x := SymmetricFrobenius.rankOneSelf (C.subtypeL a₁))))
    rw [sub_self, map_zero] at h1
    simpa using (tendsto_const_nhds (x := L)).sub (h1.const_smul (η * 2⁻¹))
  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left <| by
    simpa [L] using neg_eq_zero.mp (eq_zero_of_tendsto_discreteDiff_of_isBounded hdiff_lim <| by
      simpa [φ, valleySnd_apply] using isBounded_range_map (valleySnd X Y)
        (he.isBounded_t₁_z₂ t₂ t₃))

/-- Second self-stabilization ODE
$\partial_{t_2} U_1 = -\eta(\Psi[\nabla_y h(0, y_0)] + \tfrac{1}{2}\Psi \Psi^*[a_1 a_1^\top])$
(`notes.tex`, `\eqref{eq:self-stab-general}`, line 512). -/
theorem arbitraryCodim_selfStab_U₁ {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let Ψ := criticalCompression g η y₀; let U₁ := fun s ↦ Ψ (valleyY (z₁ 0 s t₃))
    HasDerivAt U₁ (-η • (Ψ (gradY h 0 y₀) +
      (2⁻¹ : ℝ) • Ψ (Ψ.adjoint (SymmetricFrobenius.rankOneSelf a₁)))) t₂ := by
  intro y₀ C a₁ Ψ U₁
  have hΨ_y₀ : Ψ (deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃) = 0 :=
    criticalCompression_deriv_eq_zero hg ((contDiff_valleyY.comp ((he.contDiff_z₀ 0).comp
      (contDiff_const.prodMk contDiff_id))).differentiable (by norm_num) t₃)
      fun s₃ ↦ hstable 0 0 s₃
  have haux := congrArg Ψ (arbitraryCodim_y₁_aux hg hh hV hη hsp he hx₀ hstable t₂ t₃)
  simp only [map_add, map_smul, hΨ_y₀, add_zero] at haux
  exact haux ▸ (Ψ.hasFDerivAt.comp_hasDerivAt t₂
    ((differentiable_valley_z₁ (valleySnd X Y) (valleySnd_apply X Y)
      he 0 t₃ t₂).hasDerivAt)).congr_deriv rfl

private theorem cont_rankOneSelf_a₁ {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (t₃ : ℝ) :
    let C := criticalSubspace g η (valleyY (z₀ 0 0 t₃))
    let a₁ : ℝ → C := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    Continuous a₁ ∧ Continuous (fun s ↦ SymmetricFrobenius.rankOneSelf (a₁ s)) :=
  let C := criticalSubspace g η (valleyY (z₀ 0 0 t₃))
  let ha₁ : Continuous (fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))) := by
    simpa [Function.comp_def, valleyFst_apply] using
      (C.orthogonalProjectionOnto.comp (valleyFst X Y)).continuous.comp
        ((he.contDiff_z₁ 0).continuous.comp (continuous_id.prodMk continuous_const))
  ⟨ha₁, (SymmetricFrobenius.contDiff_rankOneSelf (n := ⊤)).continuous.comp ha₁⟩

private theorem arbitraryCodim_cesaro_average_eq {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₃ : ℝ) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s); let C := criticalSubspace g η (y₀ t₃)
    let a₁ : ℝ → C := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    let Ψ := criticalCompression g η (y₀ t₃)
    HasErgodicAverage (fun s ↦ ((η * 2⁻¹) • Ψ.adjoint) (SymmetricFrobenius.rankOneSelf (a₁ s)))
      (-(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃))) := by
  intro y₀ C a₁ Ψ; let c₀ : Y := -(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃))
  let L : SymmetricFrobenius C →L[ℝ] Y := (η * 2⁻¹) • Ψ.adjoint
  let ψ : ℝ → Y := fun s ↦ c₀ - L (SymmetricFrobenius.rankOneSelf (a₁ s))
  have hF_deriv (s : ℝ) : HasDerivAt (fun r ↦ valleyY (z₁ 0 r t₃)) (ψ s) s :=
    (show deriv (fun r ↦ valleyY (z₁ 0 r t₃)) s = ψ s from by
      have haux := arbitraryCodim_y₁_aux hg hh hV hη hsp he hx₀ hstable s t₃
      dsimp only [ψ, c₀, L, a₁, Ψ, C, y₀]; rw [smul_apply, eq_sub_of_add_eq haux]; module) ▸
      (differentiable_valley_z₁ (valleySnd X Y) (valleySnd_apply X Y) he 0 t₃ s).hasDerivAt
  have hψ_cont : Continuous ψ :=
    continuous_const.sub (L.continuous.comp (cont_rankOneSelf_a₁ he t₃).2)
  have hsub := (hasErgodicAverage_const c₀).sub continuous_const hψ_cont
    (hasErgodicAverage_deriv_zero_of_isBounded hF_deriv hψ_cont <| by
      simpa [valleySnd_apply] using isBounded_range_map (valleySnd X Y) (he.isBounded_t₂_z₁ 0 t₃))
  rw [hasErgodicAverage_iff] at hsub ⊢; simpa [ψ, c₀, L] using hsub

private theorem arbitraryCodim_centralFlow_of_mem_isPositive {g : ValleySpace X Y → ℝ} {η : ℝ}
    {h : ValleySpace X Y → ℝ} {z₀ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (t₃ : ℝ)
    {SigmaTilde : SymmetricFrobenius (criticalSubspace g η (valleyY (z₀ 0 0 t₃)))}
    (hpos : SigmaTilde.IsPositive)
    (heq : -(deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ + η • gradY h 0 (valleyY (z₀ 0 0 t₃))) =
      ((η * 2⁻¹) • (criticalCompression g η (valleyY (z₀ 0 0 t₃))).adjoint) SigmaTilde) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s); let C := criticalSubspace g η (y₀ t₃)
    let Sigmam := SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto SigmaTilde
    Sigmam.IsPositive ∧
      ⟪Sigmam, (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ =
        0 ∧ deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint Sigmam) := by
  intro y₀ C Sigmam
  refine ⟨hpos.conjCLM _, SymmetricFrobenius.inner_conjCLM_orthogonalProjection_eq_zero_of_le_ker
    (fun x hx ↦ by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, SymmetricFrobenius.toCLM_sub,
        SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply,
        toCLM_sharpHessian_eq_sharpHessianOp (hg.of_le (by norm_num))]
      exact sub_eq_zero.mpr ((mem_criticalSubspace_iff g η (y₀ t₃) x).mp hx).symm) SigmaTilde, ?_⟩
  rw [smul_apply, adjoint_criticalCompression_apply] at heq
  rw [show deriv y₀ t₃ = -(-(deriv y₀ t₃ + η • gradY h 0 (y₀ t₃)) + η • gradY h 0 (y₀ t₃)) from by
    module, heq]; module

/-- Part (i) of Result 6.1 (`\label{it:general-1}`, `notes.tex:497-501`): unconditional existence
of a positive semidefinite Lagrange multiplier curve $\Sigma(t_3) \in \mathrm{Sym}_+ X$ satisfying
complementarity slackness and the constrained central-flow ODE. -/
theorem arbitraryCodim_centralFlow_exists {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s)
    ∃ Sigmaf : ℝ → SymmetricFrobenius X, ∀ t₃ : ℝ,
      (Sigmaf t₃).IsPositive ∧
        ⟪Sigmaf t₃,
          (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
        deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint (Sigmaf t₃)) := by
  intro y₀
  refine Classical.skolem.mp (fun t₃ ↦ ?_ : ∀ t₃ : ℝ, ∃ M : SymmetricFrobenius X, M.IsPositive ∧
    ⟪M, (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
    deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
      (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint M))
  let C := criticalSubspace g η (y₀ t₃)
  let a₁ : ℝ → C := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
  obtain ⟨M, hM⟩ := (show Bornology.IsBounded (Set.range a₁) from by
    simpa [a₁, valleyFst_apply] using isBounded_range_map
      (C.orthogonalProjectionOnto.comp (valleyFst X Y))
      (he.isBounded_t₂_z₁ 0 t₃)).exists_pos_norm_le
  have hφ_bdd : Bornology.IsBounded
      ((fun s ↦ SymmetricFrobenius.rankOneSelf (a₁ s)) '' Set.Ici 0) :=
    (Metric.isBounded_iff_subset_closedBall (0 : SymmetricFrobenius C)).mpr ⟨M ^ 2, by
      rintro _ ⟨s, _, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, SymmetricFrobenius.norm_rankOneSelf]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM.2 (a₁ s) ⟨s, rfl⟩) 2⟩
  obtain ⟨_, _, hpos, hu_top, _, hu_lim⟩ := exists_seq_tendsto_cesaro_integral_mem_of_isBounded
    (fun _ hM _ hN _ _ ha hb _ ↦ (hM.smul_of_nonneg ha).add (hN.smul_of_nonneg hb))
    (isClosed_isPositive C) (cont_rankOneSelf_a₁ he t₃).2 hφ_bdd
    fun s _ ↦ SymmetricFrobenius.isPositive_rankOneSelf _
  exact ⟨_, arbitraryCodim_centralFlow_of_mem_isPositive hg t₃ hpos
    ((arbitraryCodim_cesaro_average_eq hg hh hV hη hsp he hx₀ hstable
      t₃).eq_map_of_tendsto_cesaro_subseq (cont_rankOneSelf_a₁ he t₃).2 hu_top hu_lim)⟩

/-- Ergodic-average identification (`notes.tex`, Result 6.1(ii), line 515): when
$\langle a_1 a_1^\top \rangle_{t_2} = \overline{\Sigma}$, taking
$\Sigma = \iota_C \overline{\Sigma} P_C$ yields positivity, complementarity slackness, and the
constrained central-flow equation. -/
theorem arbitraryCodim_centralFlow_of_hasErgodicAverage {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₃ : ℝ)
    {SigmaBar : SymmetricFrobenius (criticalSubspace g η (valleyY (z₀ 0 0 t₃)))}
    (herg : HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf
      ((criticalSubspace g η (valleyY (z₀ 0 0 t₃))).orthogonalProjectionOnto
        (valleyX (z₁ 0 s t₃)))) SigmaBar) :
    let y₀ := fun s ↦ valleyY (z₀ 0 0 s); let C := criticalSubspace g η (y₀ t₃)
    let Sigmam := SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto SigmaBar
    Sigmam.IsPositive ∧
      ⟪Sigmam, (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ =
        0 ∧
      deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
        (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint Sigmam) := by
  intro y₀ C
  exact arbitraryCodim_centralFlow_of_mem_isPositive hg t₃
    ((isClosed_isPositive C).mem_of_tendsto ((hasErgodicAverage_iff _ _).mp herg) <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simpa [periodAverage_apply] using periodAverage_mem_of_convex
        (fun _ hM _ hN _ _ ha hb _ ↦ (hM.smul_of_nonneg ha).add (hN.smul_of_nonneg hb))
        (isClosed_isPositive C) hT (cont_rankOneSelf_a₁ he t₃).2.continuousOn fun s _ ↦
        SymmetricFrobenius.isPositive_rankOneSelf _)
    (tendsto_nhds_unique ((hasErgodicAverage_iff _ _).mp
        (arbitraryCodim_cesaro_average_eq hg hh hV hη hsp he hx₀ hstable t₃))
      ((hasErgodicAverage_iff _ _).mp (ContinuousLinearMap.hasErgodicAverage_comp
        ((η * 2⁻¹) • (criticalCompression g η (y₀ t₃)).adjoint)
        (cont_rankOneSelf_a₁ he t₃).2 herg)))

/-- **Result 6.1** (`\label{result:general}`, `notes.tex:493-517`): complete characterization of
the multiscale hierarchy along the stable valley in arbitrary codimension, including timescale
decoupling of $y_0(t_3)$ and $y_1(t_2, t_3)$, unconditional constrained central flow with a
complementary $\Sigma(t_3) \in \mathrm{Sym}_+ X$, spectral decomposition on
$C \oplus^\perp C^\perp$, the self-stabilization ODE system `\eqref{eq:self-stab-general}`, and
the ergodic identification of $\Sigma$. -/
theorem result_general {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃); let y₁ := fun t₂ t₃ ↦ valleyY (z₁ 0 t₂ t₃)
    let C := fun t₃ ↦ criticalSubspace g η (y₀ t₃)
    let a₁ := fun t₂ t₃ ↦ (C t₃).orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let x₁perp := fun t₁ t₂ t₃ ↦ (C t₃)ᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃))
    let Ψ := fun t₃ ↦ criticalCompression g η (y₀ t₃)
    let U₁ := fun t₂ t₃ ↦ Ψ t₃ (y₁ t₂ t₃)
    (∀ t₁ t₂ t₃, valleyY (z₀ t₁ t₂ t₃) = y₀ t₃) ∧
      (∀ t₁ t₂ t₃, valleyY (z₁ t₁ t₂ t₃) = y₁ t₂ t₃) ∧
      (∃ Sigmaf : ℝ → SymmetricFrobenius X, ∀ t₃ : ℝ, (Sigmaf t₃).IsPositive ∧
        ⟪Sigmaf t₃, (2 : ℝ) • SymmetricFrobenius.id X -
          η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
        deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint (Sigmaf t₃))) ∧
      (∀ t₂ t₃,
        (∀ t₁ : ℕ, (C t₃).orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)) =
          (-1 : ℝ) ^ t₁ • a₁ t₂ t₃) ∧
        Tendsto (fun t₁ : ℕ ↦ x₁perp t₁ t₂ t₃) atTop (𝓝 0) ∧
        Summable (fun t₁ : ℕ ↦ ‖x₁perp t₁ t₂ t₃‖)) ∧
      (∀ t₂ t₃, HasDerivAt (fun s ↦ a₁ s t₃) (η • (U₁ t₂ t₃).toCLM (a₁ t₂ t₃)) t₂ ∧
        HasDerivAt (fun s ↦ U₁ s t₃) (-η • (Ψ t₃ (gradY h 0 (y₀ t₃)) +
          (2⁻¹ : ℝ) • Ψ t₃ ((Ψ t₃).adjoint (SymmetricFrobenius.rankOneSelf (a₁ t₂ t₃))))) t₂) ∧
      (∀ t₃ SigmaBar, HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf (a₁ s t₃))
        SigmaBar →
        let Sigmam := SymmetricFrobenius.conjCLM (C t₃).orthogonalProjectionOnto SigmaBar
        Sigmam.IsPositive ∧ ⟪Sigmam, (2 : ℝ) • SymmetricFrobenius.id X -
          η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
          deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
            (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint Sigmam)) :=
  ⟨valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀,
    valleyY_z₁_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀,
    arbitraryCodim_centralFlow_exists hg hh hV hη hsp he hx₀ hstable,
    arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable,
    fun t₂ t₃ ↦ ⟨arbitraryCodim_selfStab_a₁ hg hh hV hη hsp he hx₀ hstable t₂ t₃,
      arbitraryCodim_selfStab_U₁ hg hh hV hη hsp he hx₀ hstable t₂ t₃⟩,
    fun t₃ _ ↦ arbitraryCodim_centralFlow_of_hasErgodicAverage hg hh hV hη hsp he hx₀ hstable t₃⟩

end ResultGeneral

/-! ### 3. One-Dimensional Critical Subspace Reduction & Persistence (`notes.tex:521-526`) -/

section CriticalReductionAndPersistence

/-- When $\dim_{\mathbb{R}} W = 1$, for any continuous linear map $\Psi : Y \to_L \mathrm{Sym}\,W$
from a Hilbert space $Y$, the composite $\Psi \Psi^*$ acts as scalar multiplication by
$c = \|\Psi^*[\mathrm{Id}_W]\|^2 \ge 0$ (`notes.tex`, line 521). -/
theorem comp_adjoint_eq_smul_id_of_finrank_eq_one {W Y : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hdim : Module.finrank ℝ W = 1) (Ψ : Y →L[ℝ] SymmetricFrobenius W) :
    let c := ‖Ψ.adjoint (SymmetricFrobenius.id W)‖ ^ 2
    0 ≤ c ∧ Ψ.comp Ψ.adjoint = c • ContinuousLinearMap.id ℝ (SymmetricFrobenius W) := by
  refine ⟨sq_nonneg _, ContinuousLinearMap.ext fun M ↦ ?_⟩
  have hid : Ψ (Ψ.adjoint (SymmetricFrobenius.id W)) =
      ‖Ψ.adjoint (SymmetricFrobenius.id W)‖ ^ 2 • SymmetricFrobenius.id W := by
    rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim (Ψ (Ψ.adjoint (SymmetricFrobenius.id W))),
      SymmetricFrobenius.traceCLM_def, innerSL_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  conv_lhs => rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim M]
  conv_rhs => rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim M]
  rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, hid, smul_comm]; rfl

/-- Specialization of `comp_adjoint_eq_smul_id_of_finrank_eq_one` to `criticalCompression g η y₀`
when $\dim_{\mathbb{R}} C(y_0) = 1$ (`notes.tex`, line 521). -/
theorem criticalCompression_comp_adjoint_eq_smul_id_of_finrank_eq_one {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y)
    (hdim : Module.finrank ℝ (criticalSubspace g η y₀) = 1) :
    let Ψ := criticalCompression g η y₀
    ∃ c : ℝ, 0 ≤ c ∧ Ψ.comp Ψ.adjoint =
      c • ContinuousLinearMap.id ℝ (SymmetricFrobenius (criticalSubspace g η y₀)) :=
  let ⟨h0, heq⟩ := comp_adjoint_eq_smul_id_of_finrank_eq_one hdim (criticalCompression g η y₀)
  ⟨_, h0, heq⟩

/-- For any continuous linear map $T : Y \to_L W$ from a complete inner product space $Y$ into a
finite-dimensional inner product space $W$, $\mathrm{im}(T T^*) = \mathrm{im}(T)$ (`notes.tex`,
line 525). -/
theorem range_comp_adjoint_eq_range {W Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : Y →L[ℝ] W) :
    LinearMap.range (T.comp T.adjoint).toLinearMap = LinearMap.range T.toLinearMap := by
  refine le_antisymm (by rintro _ ⟨w, rfl⟩; exact ⟨T.adjoint w, rfl⟩) ?_
  rintro _ ⟨y, rfl⟩; let R := LinearMap.range (T.comp T.adjoint).toLinearMap
  let p := R.orthogonalProjectionOnto (T y); let q := Rᗮ.orthogonalProjectionOnto (T y)
  have hsplit : T y = (p : W) + (q : W) := eq_subtypeL_orthogonalProjection_add_orthogonal R (T y)
  have hTadj_q : T.adjoint (q : W) = 0 := inner_self_eq_zero.mp <| by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal (⟨(q : W), rfl⟩ : T (T.adjoint q) ∈ R) q.2
  have hq : (q : W) = 0 := inner_self_eq_zero.mp <| by
    rw [show ⟪(q : W), (q : W)⟫_ℝ = ⟪T y - (p : W), q⟫_ℝ from
        congrArg (⟪·, (q : W)⟫_ℝ) (eq_sub_of_add_eq' hsplit.symm), inner_sub_left,
      ← ContinuousLinearMap.adjoint_inner_right, hTadj_q, inner_zero_right,
      Submodule.inner_right_of_mem_orthogonal p.2 q.2, sub_zero]
  change T y ∈ R; rw [hsplit, hq, add_zero]; exact p.2

/-- Image equality $\mathrm{im}(\Psi) = \mathrm{im}(\Psi \Psi^*)$ for `Ψ = criticalCompression g η
y₀` (`notes.tex`, line 525). -/
theorem range_criticalCompression_eq_range_comp_adjoint {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y) :
    LinearMap.range (criticalCompression g η y₀).toLinearMap =
      LinearMap.range
        ((criticalCompression g η y₀).comp (criticalCompression g η y₀).adjoint).toLinearMap :=
  (range_comp_adjoint_eq_range (criticalCompression g η y₀)).symm

/-- **Persistence solvability** (`notes.tex`, line 525): for any $g, h, \eta, y_0$, there always
exists $\widetilde{\Sigma} \in \mathrm{Sym}\,C$ satisfying the fixed-point balance equation
$\Psi \Psi^*[\widetilde{\Sigma}] = -2\,\Psi[\nabla_y h(0, y_0)]$. -/
theorem exists_criticalCompression_comp_adjoint_eq_neg_two_smul {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g h : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y) :
    ∃ SigmaTilde : SymmetricFrobenius (criticalSubspace g η y₀),
      criticalCompression g η y₀ ((criticalCompression g η y₀).adjoint SigmaTilde) =
        (-2 : ℝ) • criticalCompression g η y₀ (gradY h 0 y₀) := by
  change (-2 : ℝ) • criticalCompression g η y₀ (gradY h 0 y₀) ∈ LinearMap.range
    ((criticalCompression g η y₀).comp (criticalCompression g η y₀).adjoint).toLinearMap
  rw [← range_criticalCompression_eq_range_comp_adjoint]; exact ⟨_, map_smul _ (-2 : ℝ) _⟩

end CriticalReductionAndPersistence

/-! ### 4. Corollary 6.2: Perturbed-Loss Asymptotic Expansion and Ergodic Average -/

section CorollaryGeneralDef

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Leading $O(\varepsilon)$ loss coefficient $f_2 = h(0, y_0) + \tfrac{1}{2} \langle x_1,
S(0, y_0) x_1 \rangle$ in Corollary 6.2 (`notes.tex`, line 993). -/
noncomputable def orderOneLossTerm (g h : ValleySpace X Y → ℝ)
    (z₀ z₁ : ℕ → ℝ → ℝ → ValleySpace X Y) (t₁ : ℕ) (t₂ t₃ : ℝ) : ℝ :=
  h (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) + (2⁻¹ : ℝ) *
    ⟪valleyX (z₁ t₁ t₂ t₃), sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))
      (valleyX (z₁ t₁ t₂ t₃))⟫_ℝ

theorem orderOneLossTerm_def (g h : ValleySpace X Y → ℝ) (z₀ z₁ : ℕ → ℝ → ℝ → ValleySpace X Y) :
    orderOneLossTerm g h z₀ z₁ = fun t₁ t₂ t₃ ↦ h (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) +
      (2⁻¹ : ℝ) * ⟪valleyX (z₁ t₁ t₂ t₃), sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))
        (valleyX (z₁ t₁ t₂ t₃))⟫_ℝ := by rfl

@[simp] theorem orderOneLossTerm_apply (g h : ValleySpace X Y → ℝ)
    (z₀ z₁ : ℕ → ℝ → ℝ → ValleySpace X Y) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃ = h (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) +
      (2⁻¹ : ℝ) * ⟪valleyX (z₁ t₁ t₂ t₃), sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))
        (valleyX (z₁ t₁ t₂ t₃))⟫_ℝ := by rfl

end CorollaryGeneralDef

section CorollaryGeneralHilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem gradient_valleyPoint_zero_eq_zero' {g : ValleySpace X Y → ℝ}
    (hd_g : Differentiable ℝ g) (hV : minimizerValley g = zeroSharpSubspace X Y) (y : Y) :
    gradient g (valleyPoint 0 y) = 0 := by
  have h0 : (0 : ValleySpace X Y) = gradient (-g) (valleyPoint 0 y) :=
    TauCeti.eq_gradient_of_forall_le Filter.univ_mem (hd_g _).neg fun w _ ↦ by
      simp [(apply_valleyPoint_zero_eq hV y).trans_le (le_apply_of_minimizerValley_eq hV w)]
  rw [TauCeti.gradient_neg] at h0; exact neg_eq_zero.mp h0.symm

private theorem fderiv_gradient_valleyPoint_zero_inner_self {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) (hV : minimizerValley g = zeroSharpSubspace X Y)
    (y₀ : Y) (z : ValleySpace X Y) :
    ⟪fderiv ℝ (gradient g) (valleyPoint 0 y₀) z, z⟫_ℝ =
      ⟪valleyX z, sharpHessianOp g (valleyPoint 0 y₀) (valleyX z)⟫_ℝ := by
  have hd_g := hg.differentiable (by norm_num)
  have hd_grad := (hg.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall hd_g) (hd_grad (valleyPoint 0 y₀)).hasFDerivAt
  have hinr_zero (dy : Y) : fderiv ℝ (gradient g) (valleyPoint 0 y₀) (valleyInr X Y dy) = 0 := by
    have hconst : HasFDerivAt (gradient g ∘ valleyInr X Y)
        ((fderiv ℝ (gradient g) (valleyPoint 0 y₀)).comp (valleyInr X Y)) y₀ := by
      simpa only [valleyInr_apply] using (hd_grad (valleyInr X Y y₀)).hasFDerivAt.comp y₀
        ((valleyInr X Y).hasFDerivAt (x := y₀))
    exact DFunLike.congr_fun (hconst.unique
      ((show gradient g ∘ valleyInr X Y = fun _ ↦ 0 from funext fun y ↦ by
        simp [gradient_valleyPoint_zero_eq_zero' hd_g hV y]) ▸ hasFDerivAt_const 0 y₀)) dy
  have hfst : valleyX (fderiv ℝ (gradient g) (valleyPoint 0 y₀) (valleyInl X Y (valleyX z))) =
      sharpHessianOp g (valleyPoint 0 y₀) (valleyX z) := by
    have h2 : HasFDerivAt (fun x' : X ↦ valleyPoint x' y₀) (valleyInl X Y) 0 := by
      convert (valleyInl X Y).hasFDerivAt.add (hasFDerivAt_const (valleyPoint (0 : X) y₀) 0)
        using 1 <;> [ext x'; skip] <;> simp
    have hder := (((valleyFst X Y).hasFDerivAt.comp (valleyPoint 0 y₀)
      (hd_grad _).hasFDerivAt).comp 0 h2).fderiv
    rw [← show (fun x' : X ↦ gradX g x' y₀) = ((valleyFst X Y) ∘ gradient g) ∘
        (fun x' : X ↦ valleyPoint x' y₀) from
      funext fun _ ↦ by simp [gradient_valleyPoint (hd_g _)]] at hder
    rw [sharpHessianOp_def]
    simpa [valleyY_valleyPoint, valleyX_valleyPoint] using (DFunLike.congr_fun hder _).symm
  have hz_split : z = valleyInl X Y (valleyX z) + valleyInr X Y (valleyY z) :=
    ValleySpace.ext (by simp) (by simp)
  nth_rw 1 [hz_split]; rw [map_add, hinr_zero, add_zero]; nth_rw 2 [hz_split]
  rw [inner_add_right, show ⟪fderiv ℝ (gradient g) (valleyPoint 0 y₀)
      (valleyInl X Y (valleyX z)), valleyInr X Y (valleyY z)⟫_ℝ = 0 by
    rw [← ContinuousLinearMap.coe_coe, hsymm _ _, ContinuousLinearMap.coe_coe, hinr_zero,
      inner_zero_right], add_zero, ← valleyPoint_valleyX_valleyY
    (fderiv ℝ (gradient g) (valleyPoint 0 y₀) (valleyInl X Y (valleyX z))), hfst,
    valleyInl_apply, inner_valleyPoint, inner_zero_right, add_zero, real_inner_comm]

/-- Asymptotic perturbed-loss expansion $f_\varepsilon(Z_\varepsilon) = \min g + \varepsilon f_2
+ o(\varepsilon)$ (`notes.tex`, Corollary 6.2, line 535 and Appendix D, lines 982--994). -/
theorem perturbedLoss_multiscaleApprox2_isLittleO {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ perturbedLoss g h ε (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) -
      (g 0 + ε * orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃)) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  let y₀ := valleyY (z₀ 0 0 t₃); let w₀ := valleyPoint (0 : X) y₀
  let w₁ := z₁ t₁ t₂ t₃; let w₂ := z₂ t₁ t₂ t₃
  have hz₀_eq : z₀ t₁ t₂ t₃ = w₀ := ValleySpace.ext (by simp [hx₀, w₀]) <|
    (valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ t₁ t₂ t₃).trans
      (valleyY_valleyPoint 0 y₀).symm
  let γ : ℝ → ValleySpace X Y := fun s ↦ w₀ + s • w₁ + (s ^ 2) • w₂; let φ : ℝ → ℝ := g ∘ γ
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hd_g := hg2.differentiable (by norm_num)
  have hd_grad := (hg2.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hγ_deriv (s : ℝ) : HasDerivAt γ (w₁ + (2 * s) • w₂) s :=
    (by simpa using ((hasDerivAt_id' s).smul_const w₁).const_add w₀ :
      HasDerivAt (fun r : ℝ ↦ w₀ + r • w₁) w₁ s).add
      (by simpa using ((hasDerivAt_id' s).pow 2).smul_const w₂)
  have hφ_deriv : deriv φ = fun s ↦ ⟪gradient g (γ s), w₁ + (2 * s) • w₂⟫_ℝ := funext fun s ↦ by
    simpa [φ, Function.comp_def, toDual_apply_apply, real_inner_comm] using
      ((hd_g (γ s)).hasGradientAt.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).deriv
  have hgrad_w0 : gradient g w₀ = 0 := gradient_valleyPoint_zero_eq_zero' hd_g hV y₀
  have hd2_at0 : HasDerivAt (deriv φ) ⟪fderiv ℝ (gradient g) w₀ w₁, w₁⟫_ℝ 0 := by
    rw [hφ_deriv]
    have hl : HasDerivAt (fun s ↦ gradient g (γ s)) (fderiv ℝ (gradient g) w₀ w₁) 0 :=
      ((hd_grad (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0)).congr_deriv (by simp [γ])
    have hr : HasDerivAt (fun s : ℝ ↦ w₁ + (2 * s) • w₂) ((2 : ℝ) • w₂) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).smul_const w₂).const_add w₁).congr_deriv (by simp)
    exact (hl.inner ℝ hr).congr_deriv (by simp [γ, hgrad_w0])
  have hiter1 : iteratedDeriv 1 φ 0 = 0 := by rw [iteratedDeriv_one, hφ_deriv]; simp [γ, hgrad_w0]
  have hiter2 : iteratedDeriv 2 φ 0 = ⟪valleyX w₁, sharpHessianOp g w₀ (valleyX w₁)⟫_ℝ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_at0.deriv]
    exact fderiv_gradient_valleyPoint_zero_inner_self hg2 hV y₀ w₁
  have hg_o : (fun ε : ℝ ↦ g (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) -
      (g 0 + ε * ((2⁻¹ : ℝ) * ⟪valleyX w₁, sharpHessianOp g w₀ (valleyX w₁)⟫_ℝ)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hφ : ContDiff ℝ 2 φ := hg2.comp ((contDiff_const.add
      (contDiff_id.smul contDiff_const)).add ((contDiff_id.pow 2).smul contDiff_const))
    refine ((taylor_isLittleO_univ (x₀ := 0) (n := 2) hφ).comp_tendsto
      tendsto_sqrt_Ioi_zero').congr' ?_
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using by simp [Real.sq_sqrt hε.le])
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, taylorWithinEval_succ, taylor_within_zero_eval,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, zero_add, mul_one, sub_zero, pow_one,
      iteratedDerivWithin_univ, hiter1, hiter2, φ, γ, Real.sq_sqrt hε.le, multiscaleApprox2_apply,
      hz₀_eq, w₀, w₁, w₂, y₀, zero_pow (by decide : 2 ≠ 0), zero_smul, smul_zero, add_zero]
    rw [apply_valleyPoint_zero_eq hV y₀]; norm_num; ring
  have hh_o : (fun ε : ℝ ↦ ε * (h (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) - h w₀))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hlim : Tendsto (fun ε ↦ multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) (𝓝[>] 0) (𝓝 w₀) := by
      rw [← hz₀_eq]; simpa [multiscaleApprox2_apply, w₁, w₂] using
        (tendsto_const_nhds.add (tendsto_sqrt_Ioi_zero'.smul_const w₁)).add
          ((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const w₂)
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [(tendsto_sub_nhds_zero_iff.mpr
      (hh.continuous.continuousAt.tendsto.comp hlim)).eventually (Metric.ball_mem_nhds 0 hc)]
      with ε hε
    rw [dist_zero_right] at hε; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hε.le (norm_nonneg ε)).trans_eq (mul_comm _ _)
  refine (hg_o.add hh_o).congr' ?_ EventuallyEq.rfl
  filter_upwards with ε; simp only [perturbedLoss_apply, orderOneLossTerm_apply, w₀, w₁, y₀]; ring

/-- Fast-timescale convergence $f_2(t_1, t_2, t_3) \to h(0, y_0) + \|a_1\|^2 / \eta$ as
$t_1 \to +\infty$ (`notes.tex`, Corollary 6.2, line 539 and Appendix D, lines 995--998). -/
theorem tendsto_orderOneLossTerm {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) (t₂ t₃ : ℝ) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := C.orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    Tendsto (fun t₁ : ℕ ↦ orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃) atTop
      (𝓝 (h (valleyPoint 0 y₀) + ‖a₁‖ ^ 2 / η)) := by
  intro y₀ C a₁; let S := sharpHessianOp g (valleyPoint 0 y₀); let u : X := C.subtypeL a₁
  have hSu : S u = (2 / η) • u := by
    rw [div_eq_inv_mul, mul_smul, ← (mem_criticalSubspace_iff g η y₀ u).mp a₁.2, smul_smul,
      inv_mul_cancel₀ hη.ne', one_smul]
  have hsplit := arbitraryCodim_x₁_split hg hh hV hη hsp he hx₀ hstable t₂ t₃
  dsimp only at hsplit
  let w : ℕ → X := fun t₁ ↦ Cᗮ.subtypeL (Cᗮ.orthogonalProjectionOnto (valleyX (z₁ t₁ t₂ t₃)))
  have hquad (t₁ : ℕ) : (2⁻¹ : ℝ) * ⟪valleyX (z₁ t₁ t₂ t₃), S (valleyX (z₁ t₁ t₂ t₃))⟫_ℝ =
      ‖a₁‖ ^ 2 / η + (2⁻¹ : ℝ) * ⟪w t₁, S (w t₁)⟫_ℝ := by
    have hx₁ : valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ • u + w t₁ :=
      (eq_subtypeL_orthogonalProjection_add_orthogonal C _).trans (by rw [hsplit.1 t₁]; rfl)
    have huw : ⟪u, w t₁⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal a₁.2 (Submodule.coe_mem _)
    have hSw_u : ⟪w t₁, S u⟫_ℝ = 0 := by
      rw [hSu, inner_smul_right, (real_inner_comm _ _).trans huw, mul_zero]
    have hSu_w : ⟪u, S (w t₁)⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.coe_coe,
        ← isSymmetric_sharpHessianOp (hg.of_le (by norm_num)) (valleyPoint 0 y₀) u (w t₁),
        ContinuousLinearMap.coe_coe, real_inner_comm]; exact hSw_u
    rw [hx₁, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hSu_w, hSw_u, hSu, inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖u‖ = ‖a₁‖ from Submodule.norm_coe a₁,
      show (-1 : ℝ) ^ t₁ * ((-1 : ℝ) ^ t₁ * (2 / η * ‖a₁‖ ^ 2)) = 2 / η * ‖a₁‖ ^ 2 from by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num]
    ring
  rw [show (fun t₁ : ℕ ↦ orderOneLossTerm g h z₀ z₁ t₁ t₂ t₃) = fun t₁ ↦ (h (valleyPoint 0 y₀) +
      ‖a₁‖ ^ 2 / η) + (2⁻¹ : ℝ) * ⟪w t₁, S (w t₁)⟫_ℝ from funext fun t₁ ↦ by
    simp only [orderOneLossTerm_apply, y₀, S]; rw [hquad t₁]; ring]
  simpa [w, Function.comp_def] using tendsto_const_nhds.add
    (((continuous_const (y := (2⁻¹ : ℝ)).mul (continuous_id.inner S.continuous)).tendsto 0).comp
      ((Cᗮ.subtypeL.continuous.tendsto 0).comp hsplit.2.1))

/-- Ergodic average of the fast-time limiting excess loss (`notes.tex`, line 545):
$\langle h(0, y_0) + \|a_1\|^2 / \eta \rangle_{t_2} = h(0, y_0) + \mathrm{Tr}(\Sigma) / \eta$. -/
theorem hasErgodicAverage_orderOneLossLimit {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (t₃ : ℝ) {SigmaBar : SymmetricFrobenius (criticalSubspace g η (valleyY (z₀ 0 0 t₃)))}
    (herg : HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf
      ((criticalSubspace g η (valleyY (z₀ 0 0 t₃))).orthogonalProjectionOnto
        (valleyX (z₁ 0 s t₃)))) SigmaBar) :
    let y₀ := valleyY (z₀ 0 0 t₃); let C := criticalSubspace g η y₀
    let a₁ := fun s ↦ C.orthogonalProjectionOnto (valleyX (z₁ 0 s t₃))
    let Sigmam := SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto SigmaBar
    HasErgodicAverage (fun s ↦ h (valleyPoint 0 y₀) + ‖a₁ s‖ ^ 2 / η)
      (h (valleyPoint 0 y₀) + SymmetricFrobenius.traceCLM Sigmam / η) := by
  intro y₀ C a₁ Sigmam
  have hL := ContinuousLinearMap.hasErgodicAverage_comp (η⁻¹ • SymmetricFrobenius.traceCLM)
    (cont_rankOneSelf_a₁ he t₃).2 herg
  simp only [Function.comp_def, smul_apply, smul_eq_mul, SymmetricFrobenius.traceCLM_rankOneSelf,
    ← div_eq_inv_mul] at hL
  rw [SymmetricFrobenius.traceCLM_conjCLM_orthogonalProjection C SigmaBar]
  exact (hasErgodicAverage_const (h (valleyPoint 0 y₀))).add continuous_const
    ((continuous_norm.comp (cont_rankOneSelf_a₁ he t₃).1).pow 2 |>.div_const η) hL

/-- **Corollary 6.2** (`\label{coro:general}`, `notes.tex:531-547`): $O(\varepsilon)$ expansion
of the perturbed loss, fast-time limit $f_2 \to h(0, y_0) + \|a_1\|^2 / \eta$, and ergodic average
$\langle f_2 \rangle_{t_2} \to h(0, y_0) + \mathrm{Tr}(\Sigma) / \eta$. -/
theorem coro_general {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃); let C := fun t₃ ↦ criticalSubspace g η (y₀ t₃)
    let a₁ := fun t₂ t₃ ↦ (C t₃).orthogonalProjectionOnto (valleyX (z₁ 0 t₂ t₃))
    let f₂ := orderOneLossTerm g h z₀ z₁
    (∀ (t₁ : ℕ) (t₂ t₃ : ℝ), (fun ε : ℝ ↦
      perturbedLoss g h ε (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) - (g 0 + ε * f₂ t₁ t₂ t₃))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) ∧
      (∀ t₂ t₃ : ℝ, Tendsto (fun t₁ : ℕ ↦ f₂ t₁ t₂ t₃) atTop
        (𝓝 (h (valleyPoint 0 (y₀ t₃)) + ‖a₁ t₂ t₃‖ ^ 2 / η))) ∧
      (∀ (t₃ : ℝ) (SigmaBar : SymmetricFrobenius (C t₃)),
        HasErgodicAverage (fun s ↦ SymmetricFrobenius.rankOneSelf (a₁ s t₃)) SigmaBar →
        let Sigmam := SymmetricFrobenius.conjCLM (C t₃).orthogonalProjectionOnto SigmaBar
        HasErgodicAverage (fun s ↦ h (valleyPoint 0 (y₀ t₃)) + ‖a₁ s t₃‖ ^ 2 / η)
          (h (valleyPoint 0 (y₀ t₃)) + SymmetricFrobenius.traceCLM Sigmam / η)) :=
  ⟨fun t₁ t₂ t₃ ↦ perturbedLoss_multiscaleApprox2_isLittleO hg hh hV he hx₀ t₁ t₂ t₃,
    fun t₂ t₃ ↦ tendsto_orderOneLossTerm hg hh hV hη hsp he hx₀ hstable t₂ t₃,
    fun t₃ _ herg ↦ hasErgodicAverage_orderOneLossLimit he t₃ herg⟩

end CorollaryGeneralHilbert

/-! ### 5. Figure 2 Example and Joint Multi-Eigenvalue Non-Vacuity Witness on `ℝ² × ℝ³` -/

section Figure2AndWitness

private noncomputable def e2_0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def e2_1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private theorem contDiff_eucCoord {k : ℕ} (i : Fin k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) := contDiff_piLp_apply 2

private theorem toCLM_symm {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (M : SymmetricFrobenius A) (u v : A) : ⟪M.toCLM u, v⟫_ℝ = ⟪M.toCLM v, u⟫_ℝ := by
  rw [← ContinuousLinearMap.coe_coe, M.isSymmetric_toCLM, ContinuousLinearMap.coe_coe,
    real_inner_comm]

private theorem hasGradientAt_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v x : E) : HasGradientAt (fun x' : E ↦ ⟪v, x'⟫_ℝ) v x := by
  rw [hasGradientAt_iff_hasFDerivAt, show toDual ℝ E v = innerSL ℝ v by ext y; simp]
  exact (innerSL ℝ v).hasFDerivAt

private theorem hasGradientAt_eucCoord {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun x' : EuclideanSpace ℝ (Fin k) ↦ x' i)
      (EuclideanSpace.single i (1 : ℝ)) x :=
  (hasGradientAt_inner _ x).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun _ ↦ by simp [EuclideanSpace.inner_single_left]

private theorem hasGradientAt_quadratic_symmetric {A : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [CompleteSpace A] (M : SymmetricFrobenius A) (x : A) :
    HasGradientAt (fun x' : A ↦ (2⁻¹ : ℝ) * ⟪x', M.toCLM x'⟫_ℝ) (M.toCLM x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((((ContinuousLinearMap.id ℝ A).hasFDerivAt (x := x)).inner ℝ
    (M.toCLM.hasFDerivAt (x := x))).const_smul (2⁻¹ : ℝ)).congr_fderiv <|
      ContinuousLinearMap.ext fun dx ↦ by
    simp only [smul_apply, smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, toDual_apply_apply]
    rw [real_inner_comm (M.toCLM dx) x, toCLM_symm M dx x, real_inner_comm dx (M.toCLM x)]; ring

private theorem gradY_eq_of_eq_inner {X Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : ValleySpace X Y → ℝ}
    {x : X} {y v : Y} (h : ∀ y' : Y, f (valleyPoint x y') = ⟪v, y'⟫_ℝ) : gradY f x y = v := by
  rw [gradY_def, funext h, (hasGradientAt_inner v y).gradient]

/-- Symmetric $2 \times 2$ Hessian map
$y \mapsto \begin{pmatrix} y_0 & y_2/\sqrt{2} \\ y_2/\sqrt{2} & y_1 \end{pmatrix}$ from Figure 2
(`notes.tex:158-160`). -/
noncomputable def fig2H :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] SymmetricFrobenius (EuclideanSpace ℝ (Fin 2)) :=
  (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).smulRight
      (SymmetricFrobenius.rankOneSelf e2_0) +
    (innerSL ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).smulRight
      (SymmetricFrobenius.rankOneSelf e2_1) +
    (innerSL ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).smulRight
      (Real.sqrt 2 • SymmetricFrobenius.symmPartCLM (InnerProductSpace.rankOne ℝ e2_0 e2_1))

private theorem fig2H_toCLM_apply_coord (y : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (fig2H y).toCLM x 0 = y 0 * x 0 + (y 2 / Real.sqrt 2) * x 1 ∧
      (fig2H y).toCLM x 1 = (y 2 / Real.sqrt 2) * x 0 + y 1 * x 1 := by
  have hrt : Real.sqrt 2 * (2⁻¹ : ℝ) = (Real.sqrt 2)⁻¹ := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  simp only [fig2H, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    SymmetricFrobenius.toCLM_add, SymmetricFrobenius.toCLM_smul, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, SymmetricFrobenius.toCLM_rankOneSelf,
    SymmetricFrobenius.toCLM_symmPartCLM_apply, InnerProductSpace.adjoint_rankOne,
    InnerProductSpace.rankOne_apply, e2_0, e2_1, PiLp.single_apply,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  constructor <;> simp [div_eq_mul_inv, ← hrt] <;> ring

@[simp] theorem fig2H_inner_apply (y : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (fig2H y).toCLM x⟫_ℝ =
      y 0 * (x 0) ^ 2 + 2 * (y 2 / Real.sqrt 2) * x 0 * x 1 + y 1 * (x 1) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, (fig2H_toCLM_apply_coord y x).1,
    (fig2H_toCLM_apply_coord y x).2]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Figure 2 base loss $g(x, y) = \tfrac{1}{2} \langle x, H[y] x \rangle +
\tfrac{1}{2} (x_0^3 + x_1^3)$ on $\mathbb{R}^2 \times \mathbb{R}^3$ (`notes.tex:157`). -/
noncomputable def fig2G
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (2⁻¹ : ℝ) * ⟪valleyX z, (fig2H (valleyY z)).toCLM (valleyX z)⟫_ℝ +
    (2⁻¹ : ℝ) * ((valleyX z) 0 ^ 3 + (valleyX z) 1 ^ 3)

theorem fig2G_def : fig2G = fun z ↦ (2⁻¹ : ℝ) *
    ⟪valleyX z, (fig2H (valleyY z)).toCLM (valleyX z)⟫_ℝ +
    (2⁻¹ : ℝ) * ((valleyX z) 0 ^ 3 + (valleyX z) 1 ^ 3) := by rfl

@[simp] theorem fig2G_apply
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) :
    fig2G z = (2⁻¹ : ℝ) * ⟪valleyX z, (fig2H (valleyY z)).toCLM (valleyX z)⟫_ℝ +
      (2⁻¹ : ℝ) * ((valleyX z) 0 ^ 3 + (valleyX z) 1 ^ 3) := by rfl

/-- Figure 2 perturbation loss $h(x, y) = -x_0 - 2 y_0 - y_1 - y_2$ on
$\mathbb{R}^2 \times \mathbb{R}^3$ (`notes.tex:161`). -/
noncomputable def fig2H_pert
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  -(valleyX z) 0 - 2 * (valleyY z) 0 - (valleyY z) 1 - (valleyY z) 2

theorem fig2H_pert_def : fig2H_pert =
    fun z ↦ -(valleyX z) 0 - 2 * (valleyY z) 0 - (valleyY z) 1 - (valleyY z) 2 := by rfl

@[simp] theorem fig2H_pert_apply
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) :
    fig2H_pert z = -(valleyX z) 0 - 2 * (valleyY z) 0 - (valleyY z) 1 - (valleyY z) 2 := by rfl

/-- Smoothness ($C^\infty$) of `fig2G`. -/
theorem contDiff_fig2G {n : WithTop ℕ∞} : ContDiff ℝ n fig2G :=
  fig2G_def ▸ (contDiff_valleyQuad fig2H.contDiff).add (contDiff_const.mul
    (((contDiff_eucCoord 0).comp contDiff_valleyX).pow 3 |>.add
      (((contDiff_eucCoord 1).comp contDiff_valleyX).pow 3)))

/-- Smoothness ($C^\infty$) of `fig2H_pert`. -/
theorem contDiff_fig2H_pert {n : WithTop ℕ∞} : ContDiff ℝ n fig2H_pert := by
  have cy (i : Fin 3) := (contDiff_eucCoord i).comp (contDiff_valleyY
    (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 3)) (n := n))
  exact fig2H_pert_def ▸ ((((contDiff_eucCoord 0).comp contDiff_valleyX).neg.sub
    (contDiff_const.mul (cy 0))).sub (cy 1)).sub (cy 2)

private theorem gradX_fig2G (y : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    gradX fig2G x y = (fig2H y).toCLM x +
      ((3 * 2⁻¹ : ℝ) * x 0 ^ 2) • e2_0 + ((3 * 2⁻¹ : ℝ) * x 1 ^ 2) • e2_1 := by
  have hc (i : Fin 2) : HasGradientAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) * (x' i) ^ 3)
      (((3 * 2⁻¹ : ℝ) * x i ^ 2) • EuclideanSpace.single i (1 : ℝ)) x :=
    (by convert (hasDerivAt_pow 3 (x i)).const_mul (2⁻¹ : ℝ) using 1; ring :
      HasDerivAt (fun t : ℝ ↦ (2⁻¹ : ℝ) * t ^ 3) ((3 * 2⁻¹ : ℝ) * x i ^ 2) (x i))
      |>.comp_hasGradientAt (f := fun t : ℝ ↦ (2⁻¹ : ℝ) * t ^ 3)
        (g := fun x' : EuclideanSpace ℝ (Fin 2) ↦ x' i) (hasGradientAt_eucCoord i x)
  have hsum : HasGradientAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) *
      ⟪x', (fig2H y).toCLM x'⟫_ℝ + ((2⁻¹ : ℝ) * x' 0 ^ 3 + (2⁻¹ : ℝ) * x' 1 ^ 3))
      ((fig2H y).toCLM x + (((3 * 2⁻¹ : ℝ) * x 0 ^ 2) • e2_0 +
        ((3 * 2⁻¹ : ℝ) * x 1 ^ 2) • e2_1)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add]
    exact (hasGradientAt_quadratic_symmetric (fig2H y) x).hasFDerivAt.add
      ((hc 0).hasFDerivAt.add (hc 1).hasFDerivAt)
  rw [gradX_def, show (fun x' : EuclideanSpace ℝ (Fin 2) ↦ fig2G (valleyPoint x' y)) = fun x' ↦
      (2⁻¹ : ℝ) * ⟪x', (fig2H y).toCLM x'⟫_ℝ + ((2⁻¹ : ℝ) * x' 0 ^ 3 + (2⁻¹ : ℝ) * x' 1 ^ 3) from
      funext fun _ ↦ by simp [fig2G_apply]; ring, hsum.gradient, add_assoc]

/-- Along $x = 0$, the sharp Hessian of `fig2G` equals `fig2H y` (`notes.tex:163`). -/
theorem sharpHessian_fig2G_valleyPoint_zero (y : EuclideanSpace ℝ (Fin 3)) :
    sharpHessian fig2G (valleyPoint 0 y) = fig2H y := by
  have hfd_term (i : Fin 2) (ei : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ ((3 * 2⁻¹ : ℝ) * x' i ^ 2) • ei)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    simpa [Function.comp_def] using ((by
      convert ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * 2⁻¹ : ℝ)) using 1; norm_num :
      HasDerivAt (fun t : ℝ ↦ (3 * 2⁻¹ : ℝ) * t ^ 2) 0 0).comp_hasFDerivAt 0
      ((contDiff_eucCoord i (n := 1)).differentiable one_ne_zero 0).hasFDerivAt).smul_const ei
  have hfd : HasFDerivAt (fun x' ↦ gradX fig2G x' y) (fig2H y).toCLM 0 := by
    have hsum := ((fig2H y).toCLM.hasFDerivAt (x := 0)).add
      ((hfd_term 0 e2_0).add (hfd_term 1 e2_1))
    rw [add_zero, add_zero] at hsum; convert hsum using 1; ext x' i; simp [gradX_fig2G, add_assoc]
  rw [← SymmetricFrobenius.toCLM_inj,
    toCLM_sharpHessian_eq_sharpHessianOp (contDiff_fig2G (n := 2)), sharpHessianOp_def,
    valleyX_valleyPoint, valleyY_valleyPoint, hfd.fderiv]

/-- Along $x = 0$, the gradient of `fig2G` vanishes identically. -/
theorem gradient_fig2G_valleyPoint_zero (y : EuclideanSpace ℝ (Fin 3)) :
    gradient fig2G (valleyPoint 0 y) = 0 := by
  rw [gradient_valleyPoint ((contDiff_fig2G (n := 1)).differentiable one_ne_zero _),
    show gradX fig2G 0 y = 0 by simp [gradX_fig2G], show gradY fig2G 0 y = 0 by
    rw [gradY_def, show (fun y' ↦ fig2G (valleyPoint 0 y')) = fun _ ↦ 0 from
      funext fun _ ↦ by simp [fig2G_apply], gradient_fun_const], valleyPoint_zero_zero]

private theorem fig2H_adjoint_apply (M : SymmetricFrobenius (EuclideanSpace ℝ (Fin 2))) :
    fig2H.adjoint M = !₂[⟪M.toCLM e2_0, e2_0⟫_ℝ, ⟪M.toCLM e2_1, e2_1⟫_ℝ,
      Real.sqrt 2 * ⟪M.toCLM e2_0, e2_1⟫_ℝ] := by
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    SymmetricFrobenius.inner_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ),
    Fin.sum_univ_two, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  have ⟨h00, h01⟩ := fig2H_toCLM_apply_coord y e2_0
  have ⟨h10, h11⟩ := fig2H_toCLM_apply_coord y e2_1
  change ⟪(fig2H y).toCLM e2_0, M.toCLM e2_0⟫_ℝ + ⟪(fig2H y).toCLM e2_1, M.toCLM e2_1⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two, h00, h01, h10, h11]
  have hm (u : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
      u j = ⟪u, EuclideanSpace.single j 1⟫_ℝ := by simp [EuclideanSpace.inner_single_right]
  conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, e2_0, e2_1, PiLp.single_apply, Fin.isValue,
    ite_true, Fin.reduceEq, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hm _ 0, hm _ 1, hm (M.toCLM (EuclideanSpace.single 1 1)) 0,
    hm (M.toCLM (EuclideanSpace.single 1 1)) 1, show ⟪M.toCLM (EuclideanSpace.single 1 1),
      EuclideanSpace.single 0 1⟫_ℝ = ⟪M.toCLM (EuclideanSpace.single 0 1),
      EuclideanSpace.single 1 1⟫_ℝ from toCLM_symm M e2_1 e2_0]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

private theorem fig2H_comp_adjoint (M : SymmetricFrobenius (EuclideanSpace ℝ (Fin 2))) :
    fig2H (fig2H.adjoint M) = M := by
  apply SymmetricFrobenius.toCLM_inj.mp; ext x i
  have hx : x = x 0 • e2_0 + x 1 • e2_1 := by ext j; fin_cases j <;> simp [e2_0, e2_1]
  have ⟨c0, c1⟩ := fig2H_toCLM_apply_coord (fig2H.adjoint M) x
  fin_cases i <;> [change (fig2H (fig2H.adjoint M)).toCLM x 0 = M.toCLM x 0;
      change (fig2H (fig2H.adjoint M)).toCLM x 1 = M.toCLM x 1] <;>
    [rw [c0]; rw [c1]] <;> rw [fig2H_adjoint_apply] <;>
    [rw [show M.toCLM x 0 = ⟪M.toCLM x, e2_0⟫_ℝ by
      simp [e2_0, EuclideanSpace.inner_single_right]];
     rw [show M.toCLM x 1 = ⟪M.toCLM x, e2_1⟫_ℝ by
      simp [e2_1, EuclideanSpace.inner_single_right]]] <;>
    (conv_rhs => rw [hx]) <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0), map_add, map_smul,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, toCLM_symm M e2_1 e2_0] <;> ring

private theorem fig2H_adjoint_comp (y : EuclideanSpace ℝ (Fin 3)) :
    fig2H.adjoint (fig2H y) = y := by
  have hc (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      ⟪x, EuclideanSpace.single i 1⟫_ℝ = x i := by simp [EuclideanSpace.inner_single_right]
  rw [fig2H_adjoint_apply]; change !₂[⟪_, EuclideanSpace.single 0 1⟫_ℝ,
    ⟪_, EuclideanSpace.single 1 1⟫_ℝ, Real.sqrt 2 * ⟪_, EuclideanSpace.single 1 1⟫_ℝ] = y
  rw [hc _ 0, hc _ 1, hc _ 1, (fig2H_toCLM_apply_coord _ _).1,
    (fig2H_toCLM_apply_coord _ _).2, (fig2H_toCLM_apply_coord _ _).2]
  ext i; fin_cases i <;> simp [e2_0, e2_1, mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]

/-- **Figure 2 multi-eigenvalue persistence** (`notes.tex:154-165, 525`): at
$y_0 = (2/\eta, 2/\eta, 0)$ ($\eta > 0$), the critical subspace is the full space
$\mathbb{R}^2$ ($\dim C = 2$), no rank-one matrix $a_1 a_1^\top$ solves the self-stabilization
fixed-point equation $\Psi \Psi^*[M] = -2\,\Psi[\nabla_y h(0, y_0)]$, whereas a rank-two positive
semidefinite matrix $\widetilde{\Sigma} \in \mathrm{Sym}_+ C$ solves it. -/
theorem fig2_two_eigenvalues_persistence {η : ℝ} (hη : 0 < η) :
    let y₀ : EuclideanSpace ℝ (Fin 3) := !₂[2 / η, 2 / η, 0]
    let C := criticalSubspace fig2G η y₀
    let Ψ := criticalCompression fig2G η y₀
    C = ⊤ ∧
      Module.finrank ℝ C = 2 ∧
      (¬ ∃ a₁ : C, Ψ (Ψ.adjoint (SymmetricFrobenius.rankOneSelf a₁)) =
        (-2 : ℝ) • Ψ (gradY fig2H_pert 0 y₀)) ∧
      (∃ SigmaTilde : SymmetricFrobenius C, SigmaTilde.IsPositive ∧
        Ψ (Ψ.adjoint SigmaTilde) = (-2 : ℝ) • Ψ (gradY fig2H_pert 0 y₀)) := by
  intro y₀ C Ψ
  have hS_y0 : sharpHessianOp fig2G (valleyPoint 0 y₀) =
      (2 / η) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← toCLM_sharpHessian_eq_sharpHessianOp (contDiff_fig2G (n := 2)),
      sharpHessian_fig2G_valleyPoint_zero]
    ext x i; have ⟨c0, c1⟩ := fig2H_toCLM_apply_coord y₀ x
    fin_cases i <;> [change (fig2H y₀).toCLM x 0 = _; change (fig2H y₀).toCLM x 1 = _] <;>
      simp [c0, c1, y₀]
  have hC_top : C = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [mem_criticalSubspace_iff, hS_y0, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_div_cancel₀ _ hη.ne']
  have hDy : sharpHessianDerivY fig2G 0 y₀ = fig2H := by
    rw [sharpHessianDerivY_def, show (fun y' ↦ sharpHessian fig2G (valleyPoint 0 y')) = fig2H from
      funext sharpHessian_fig2G_valleyPoint_zero]; exact fig2H.fderiv
  have hΨ_adj_id (M : SymmetricFrobenius C) : Ψ (Ψ.adjoint M) = M := by
    rw [show Ψ (Ψ.adjoint M) = SymmetricFrobenius.conjCLM C.subtypeL
        (fig2H (fig2H.adjoint (SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto M))) from by
      dsimp only [Ψ]; rw [adjoint_criticalCompression_apply, hDy, criticalCompression_def, hDy]
      rfl, fig2H_comp_adjoint, ← ContinuousLinearMap.comp_apply,
      ← SymmetricFrobenius.conjCLM_comp, show C.orthogonalProjectionOnto.comp C.subtypeL =
        ContinuousLinearMap.id ℝ C from ContinuousLinearMap.ext fun _ ↦ by
          simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]]
    exact SymmetricFrobenius.toCLM_inj.mp <| by ext u; simp [ContinuousLinearMap.adjoint_id]
  have hgradY : gradY fig2H_pert 0 y₀ = !₂[-2, -1, -1] :=
    gradY_eq_of_eq_inner fun _ ↦ by
      simp [fig2H_pert_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hEq : (-2 : ℝ) • Ψ (gradY fig2H_pert 0 y₀) =
      SymmetricFrobenius.conjCLM C.subtypeL (fig2H (!₂[4, 2, 2])) := by
    dsimp only [Ψ]; rw [criticalCompression_def, ContinuousLinearMap.comp_apply, hDy, ← map_smul,
      show (-2 : ℝ) • fig2H (gradY fig2H_pert 0 y₀) = fig2H (!₂[4, 2, 2]) from by
        rw [hgradY, ← map_smul]; congr 1; ext i; fin_cases i <;> norm_num]
  have hposX : (fig2H (!₂[4, 2, 2])).IsPositive := by
    rw [SymmetricFrobenius.isPositive_iff_forall_inner_nonneg]; intro x
    rw [real_inner_comm, fig2H_inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
    rw [show 4 * x 0 ^ 2 + 2 * (2 / Real.sqrt 2) * x 0 * x 1 + 2 * x 1 ^ 2 =
        (2 * x 0 + (Real.sqrt 2)⁻¹ * x 1) ^ 2 + (3 * 2⁻¹) * x 1 ^ 2 by
      rw [div_eq_mul_inv]; linear_combination -(x 1 ^ 2) * hsq]; positivity
  refine ⟨hC_top, by rw [hC_top, finrank_top, finrank_euclideanSpace_fin], ?_,
    ⟨(-2 : ℝ) • Ψ (gradY fig2H_pert 0 y₀), hEq ▸ hposX.conjCLM _, hΨ_adj_id _⟩⟩
  rintro ⟨a₁, ha₁⟩; rw [hΨ_adj_id] at ha₁
  have hvec :=
    congrArg (fig2H.adjoint ∘ SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto) ha₁
  rw [Function.comp_apply, Function.comp_apply, orthogonalProjectionOnto_eq_subtypeL_adjoint C,
    SymmetricFrobenius.conjCLM_adjoint_rankOneSelf,
    ← orthogonalProjectionOnto_eq_subtypeL_adjoint C, hEq,
    show SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto
        (SymmetricFrobenius.conjCLM C.subtypeL (fig2H !₂[4, 2, 2])) = fig2H !₂[4, 2, 2] from by
      rw [← ContinuousLinearMap.comp_apply, ← SymmetricFrobenius.conjCLM_comp,
        show C.subtypeL.comp C.orthogonalProjectionOnto =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) from ContinuousLinearMap.ext fun _ ↦
            by simp [Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
              hC_top, Submodule.starProjection_top]]
      exact SymmetricFrobenius.toCLM_inj.mp <| by ext u; simp [ContinuousLinearMap.adjoint_id],
    fig2H_adjoint_comp, fig2H_adjoint_apply] at hvec
  have hc0 : (C.subtypeL a₁) 0 ^ 2 = 4 := by
    simpa [SymmetricFrobenius.toCLM_rankOneSelf, InnerProductSpace.rankOne_apply, e2_0,
      inner_smul_left, EuclideanSpace.inner_single_right, sq] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hvec
  have hc1 : (C.subtypeL a₁) 1 ^ 2 = 2 := by
    simpa [SymmetricFrobenius.toCLM_rankOneSelf, InnerProductSpace.rankOne_apply, e2_1,
      inner_smul_left, EuclideanSpace.inner_single_right, sq] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hvec
  have hsq : (Real.sqrt 2 * ((C.subtypeL a₁) 0 * (C.subtypeL a₁) 1)) ^ 2 = 2 ^ 2 := by
    simpa [SymmetricFrobenius.toCLM_rankOneSelf, InnerProductSpace.rankOne_apply, e2_0, e2_1,
      inner_smul_left, EuclideanSpace.inner_single_right] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2 ^ 2) hvec
  rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, hc0, hc1] at hsq; linarith

/-! #### Globally Valid Sharp-Valley Non-Vacuity Witness on `ℝ² × ℝ³` -/

/-- Globally uniformly strictly positive $2 \times 2$ sharp-Hessian family
$H_w(y) = 4 I_2 + H_{\mathrm{fig2}}(y / (1 + y^2))$ for the globally valid non-vacuity witness on
$\mathbb{R}^2 \times \mathbb{R}^3$. -/
noncomputable def witnessH_mat (y : EuclideanSpace ℝ (Fin 3)) :
    SymmetricFrobenius (EuclideanSpace ℝ (Fin 2)) :=
  (4 : ℝ) • SymmetricFrobenius.id _ + fig2H (WithLp.toLp 2 fun i ↦ y i / (1 + y i ^ 2))

theorem witnessH_mat_def : witnessH_mat = fun y ↦ (4 : ℝ) • SymmetricFrobenius.id _ +
    fig2H (WithLp.toLp 2 fun i ↦ y i / (1 + y i ^ 2)) := by rfl

@[simp] theorem witnessH_mat_apply (y : EuclideanSpace ℝ (Fin 3)) : witnessH_mat y =
    (4 : ℝ) • SymmetricFrobenius.id _ +
      fig2H (WithLp.toLp 2 fun i ↦ y i / (1 + y i ^ 2)) := by rfl

private theorem witnessH_mat_inner_lower (y : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : 3 * ‖x‖ ^ 2 ≤ ⟪x, (witnessH_mat y).toCLM x⟫_ℝ := by
  have hb (i : Fin 3) : |y i / (1 + y i ^ 2)| ≤ 2⁻¹ := by
    have hd : 0 < 1 + y i ^ 2 := by positivity
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; nlinarith [sq_nonneg (1 - |y i|), sq_abs (y i)]
  have hb2 : |(y 2 / (1 + y 2 ^ 2)) / Real.sqrt 2| ≤ 2⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2)]
    exact (div_le_div₀ (by norm_num) (hb 2) (by norm_num)
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num))).trans_eq (div_one _)
  have h1 : |2 * ((y 2 / (1 + y 2 ^ 2)) / Real.sqrt 2) * x 0 * x 1| ≤ |x 0| * |x 1| := by
    rw [mul_assoc _ (x 0), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (one_mul _)
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
  rw [witnessH_mat_apply, SymmetricFrobenius.toCLM_add, SymmetricFrobenius.toCLM_smul,
    SymmetricFrobenius.toCLM_id, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, fig2H_inner_apply, hnorm]
  change _ ≤ 4 * (x 0 ^ 2 + x 1 ^ 2) + ((y 0 / (1 + y 0 ^ 2)) * x 0 ^ 2 +
    2 * ((y 2 / (1 + y 2 ^ 2)) / Real.sqrt 2) * x 0 * x 1 + (y 1 / (1 + y 1 ^ 2)) * x 1 ^ 2)
  nlinarith [(abs_le.mp (hb 0)).1, (abs_le.mp (hb 1)).1,
    neg_abs_le (2 * ((y 2 / (1 + y 2 ^ 2)) / Real.sqrt 2) * x 0 * x 1),
    sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]

/-- Base loss $g_w(x, y) = \tfrac{1}{2} \langle x, H_w(y) x \rangle$ for the globally valid
arbitrary-codimension witness on $\mathbb{R}^2 \times \mathbb{R}^3$. -/
noncomputable def witnessG
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (2⁻¹ : ℝ) * ⟪valleyX z, (witnessH_mat (valleyY z)).toCLM (valleyX z)⟫_ℝ

theorem witnessG_def : witnessG =
    fun z ↦ (2⁻¹ : ℝ) * ⟪valleyX z, (witnessH_mat (valleyY z)).toCLM (valleyX z)⟫_ℝ := by rfl

@[simp] theorem witnessG_apply
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) :
    witnessG z = (2⁻¹ : ℝ) * ⟪valleyX z, (witnessH_mat (valleyY z)).toCLM (valleyX z)⟫_ℝ := by rfl

/-- Perturbation loss $h_w(x, y) = -\tfrac{1}{2} y_0 - \tfrac{1}{2} y_1 - \frac{1}{\sqrt{2}} y_2$
for the globally valid arbitrary-codimension witness on $\mathbb{R}^2 \times \mathbb{R}^3$. -/
noncomputable def witnessH
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  -(2⁻¹ : ℝ) * (valleyY z) 0 - (2⁻¹ : ℝ) * (valleyY z) 1 - (Real.sqrt 2)⁻¹ * (valleyY z) 2

theorem witnessH_def : witnessH = fun z ↦ -(2⁻¹ : ℝ) * (valleyY z) 0 -
    (2⁻¹ : ℝ) * (valleyY z) 1 - (Real.sqrt 2)⁻¹ * (valleyY z) 2 := by rfl

@[simp] theorem witnessH_apply
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) :
    witnessH z = -(2⁻¹ : ℝ) * (valleyY z) 0 - (2⁻¹ : ℝ) * (valleyY z) 1 -
      (Real.sqrt 2)⁻¹ * (valleyY z) 2 := by rfl

/-- Leading-order witness trajectory $z_0 \equiv 0$. -/
noncomputable def witnessZ₀ (_ : ℕ) (_ _ : ℝ) :
    ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) := 0

/-- First-order witness oscillation profile $z_1(t_1, t_2, t_3) = ((-1)^{t_1} (1, 1), 0)$. -/
noncomputable def witnessZ₁ (t₁ : ℕ) (_ _ : ℝ) :
    ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) :=
  valleyPoint ((-1 : ℝ) ^ t₁ • !₂[(1 : ℝ), 1]) 0

/-- Second-order witness profile $z_2 \equiv 0$. -/
noncomputable def witnessZ₂ (_ : ℕ) (_ _ : ℝ) :
    ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) := 0

theorem witnessZ₀_def : witnessZ₀ = fun (_ : ℕ) (_ _ : ℝ) ↦
    (0 : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) := by rfl
theorem witnessZ₁_def : witnessZ₁ = fun (t₁ : ℕ) (_ _ : ℝ) ↦
    valleyPoint ((-1 : ℝ) ^ t₁ • !₂[(1 : ℝ), 1]) 0 := by rfl
theorem witnessZ₂_def : witnessZ₂ = fun (_ : ℕ) (_ _ : ℝ) ↦
    (0 : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) := by rfl
@[simp] theorem witnessZ₀_apply (t₁ : ℕ) (t₂ t₃ : ℝ) : witnessZ₀ t₁ t₂ t₃ = 0 := by rfl
@[simp] theorem witnessZ₁_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    witnessZ₁ t₁ t₂ t₃ = valleyPoint ((-1 : ℝ) ^ t₁ • !₂[(1 : ℝ), 1]) 0 := by rfl
@[simp] theorem witnessZ₂_apply (t₁ : ℕ) (t₂ t₃ : ℝ) : witnessZ₂ t₁ t₂ t₃ = 0 := by rfl

private theorem contDiff_witnessG {n : WithTop ℕ∞} : ContDiff ℝ n witnessG :=
  witnessG_def ▸ contDiff_valleyQuad (witnessH_mat_def ▸ contDiff_const.add (fig2H.contDiff.comp
    (contDiff_piLp' 2 fun i ↦ (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
      fun _ ↦ by positivity).comp (contDiff_eucCoord i))))

private theorem contDiff_witnessH {n : WithTop ℕ∞} : ContDiff ℝ n witnessH := by
  have cy (i : Fin 3) := (contDiff_eucCoord i).comp (contDiff_valleyY
    (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 3)) (n := n))
  exact witnessH_def ▸ ((contDiff_const.mul (cy 0)).sub (contDiff_const.mul (cy 1))).sub
    (contDiff_const.mul (cy 2))

private theorem gradX_witnessG_at (y : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    gradX witnessG x y = (witnessH_mat y).toCLM x := by
  rw [gradX_def, show (fun x' ↦ witnessG (valleyPoint x' y)) =
      fun x' ↦ (2⁻¹ : ℝ) * ⟪x', (witnessH_mat y).toCLM x'⟫_ℝ from
    funext fun _ ↦ by simp [witnessG_apply]]
  exact (hasGradientAt_quadratic_symmetric (witnessH_mat y) x).gradient

private theorem sharpHessian_witnessG_valleyPoint_zero (y : EuclideanSpace ℝ (Fin 3)) :
    sharpHessian witnessG (valleyPoint 0 y) = witnessH_mat y := by
  rw [← SymmetricFrobenius.toCLM_inj,
    toCLM_sharpHessian_eq_sharpHessianOp (contDiff_witnessG (n := 2)), sharpHessianOp_def,
    valleyX_valleyPoint, valleyY_valleyPoint, funext (gradX_witnessG_at y),
    (witnessH_mat y).toCLM.fderiv]

private theorem witness_residual_isLittleO (t₁ : ℕ) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ (multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε (t₁ + 1)
        (t₂ + Real.sqrt ε) (t₃ + ε) -
      multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε t₁ t₂ t₃) - (-(2⁻¹ : ℝ) • gradient
        (perturbedLoss witnessG witnessH ε)
        (multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε t₁ t₂ t₃)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let xε : EuclideanSpace ℝ (Fin 2) := (Real.sqrt ε * (-1 : ℝ) ^ t₁) • !₂[(1 : ℝ), 1]
  have hz_eq : multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε t₁ t₂ t₃ = valleyPoint xε 0 := by
    simp [xε, ← valleyPoint_smul, smul_smul]
  have hz_next : multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε (t₁ + 1)
      (t₂ + Real.sqrt ε) (t₃ + ε) = valleyPoint (-xε) 0 := by
    simp only [multiscaleApprox2_apply, witnessZ₀_apply, witnessZ₁_apply, witnessZ₂_apply,
      zero_add, smul_zero, add_zero, pow_succ, ← valleyPoint_smul, smul_smul, xε]
    congr 1; ext i; simp
  have hgx_G : gradX witnessG xε 0 = (4 : ℝ) • xε := by
    rw [gradX_witnessG_at, witnessH_mat_apply, show (WithLp.toLp 2 fun i : Fin 3 ↦
        (0 : EuclideanSpace ℝ (Fin 3)) i / (1 + (0 : EuclideanSpace ℝ (Fin 3)) i ^ 2)) = 0 by
      ext i; simp, map_zero, add_zero, SymmetricFrobenius.toCLM_smul,
      SymmetricFrobenius.toCLM_id, smul_apply, ContinuousLinearMap.id_apply]
  have hgy_G : gradY witnessG xε 0 = ε • !₂[(2⁻¹ : ℝ), (2⁻¹ : ℝ), (Real.sqrt 2)⁻¹] := by
    have hxsq (i : Fin 2) : xε i ^ 2 = ε := by
      fin_cases i <;> simp [xε, mul_pow, Real.sq_sqrt hε.le, ← pow_mul, mul_comm t₁ 2]
    have hnorm : ‖xε‖ ^ 2 = 2 * ε := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, ← sq, hxsq]; ring
    have hfun : (fun y' : EuclideanSpace ℝ (Fin 3) ↦ witnessG (valleyPoint xε y')) = fun y' ↦
        4 * ε + ((2⁻¹ * ε) * (y' 0 / (1 + y' 0 ^ 2)) + (2⁻¹ * ε) * (y' 1 / (1 + y' 1 ^ 2)) +
          (ε * (Real.sqrt 2)⁻¹) * (y' 2 / (1 + y' 2 ^ 2))) := funext fun y' ↦ by
      rw [witnessG_apply, valleyX_valleyPoint, valleyY_valleyPoint, witnessH_mat_apply,
        SymmetricFrobenius.toCLM_add, SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id,
        add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hnorm, fig2H_inner_apply, hxsq 0, hxsq 1,
        mul_assoc _ (xε 0) (xε 1), show xε 0 * xε 1 = ε from
          (by rw [show xε 1 = xε 0 by simp [xε], ← sq, hxsq 0]), div_eq_mul_inv]; ring
    have hd_bump : HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2)) 1 0 := by
      convert (hasDerivAt_id' (0 : ℝ)).div ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
        (by norm_num) using 1; norm_num
    have hterm (i : Fin 3) (c : ℝ) : HasGradientAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦
        c * (y' i / (1 + y' i ^ 2))) (c • EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa only [Function.comp_def, PiLp.zero_apply, mul_one] using
        (hd_bump.const_mul c).comp_hasGradientAt (f := fun t ↦ c * (t / (1 + t ^ 2)))
          (g := fun y' : EuclideanSpace ℝ (Fin 3) ↦ y' i) (hasGradientAt_eucCoord i 0)
    have hsum : HasGradientAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦ 4 * ε + ((2⁻¹ * ε) *
        (y' 0 / (1 + y' 0 ^ 2)) + (2⁻¹ * ε) * (y' 1 / (1 + y' 1 ^ 2)) +
        (ε * (Real.sqrt 2)⁻¹) * (y' 2 / (1 + y' 2 ^ 2))))
        (0 + (((2⁻¹ * ε) • EuclideanSpace.single 0 (1 : ℝ) +
          (2⁻¹ * ε) • EuclideanSpace.single 1 (1 : ℝ)) +
          (ε * (Real.sqrt 2)⁻¹) • EuclideanSpace.single 2 (1 : ℝ))) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_add, map_zero]
      exact (hasFDerivAt_const (4 * ε) 0).add
        (((hterm 0 (2⁻¹ * ε)).hasFDerivAt.add (hterm 1 (2⁻¹ * ε)).hasFDerivAt).add
          (hterm 2 (ε * (Real.sqrt 2)⁻¹)).hasFDerivAt)
    rw [gradY_def, hfun, hsum.gradient]; ext i; fin_cases i <;> simp [mul_comm]
  have hgy_H : gradY witnessH xε 0 = !₂[-(2⁻¹ : ℝ), -(2⁻¹ : ℝ), -(Real.sqrt 2)⁻¹] :=
    gradY_eq_of_eq_inner fun _ ↦ by
      simp [witnessH_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hdg := (contDiff_witnessG (n := 1)).differentiable one_ne_zero
  have hdh := (contDiff_witnessH (n := 1)).differentiable one_ne_zero
  symm; rw [hz_eq, hz_next, show perturbedLoss witnessG witnessH ε = witnessG + ε • witnessH from
      funext fun _ ↦ by simp [perturbedLoss_apply],
    TauCeti.gradient_add (hdg _) ((hdh _).const_smul ε), TauCeti.gradient_const_smul,
    RCLike.conj_to_real, gradient_valleyPoint (hdg _), gradient_valleyPoint (hdh _),
    hgx_G, hgy_G, hgy_H, show gradX witnessH xε 0 = 0 from by
      rw [gradX_def, show (fun x' : EuclideanSpace ℝ (Fin 2) ↦ witnessH (valleyPoint x' 0)) =
        fun _ ↦ 0 from funext fun _ ↦ by simp [witnessH_apply], gradient_fun_const]]
  refine ValleySpace.ext ?_ (by ext i; fin_cases i <;> simp)
  simp only [valleyX_sub, valleyX_smul, valleyX_add, valleyX_valleyPoint, valleyX_zero,
    smul_zero, add_zero]; module

private theorem minimizerValley_witnessG :
    minimizerValley witnessG = zeroSharpSubspace (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 3)) := by
  ext z; simp only [mem_minimizerValley_iff, mem_zeroSharpSubspace_iff, isMinOn_univ_iff]
  refine ⟨fun hz ↦ ?_, fun hx w ↦ ?_⟩
  · have hz0 : witnessG z ≤ 0 := (hz 0).trans_eq (by simp [witnessG_apply])
    have hle := witnessG_apply z ▸
      mul_le_mul_of_nonneg_left (witnessH_mat_inner_lower (valleyY z) (valleyX z)) (by norm_num)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  · simp only [witnessG_apply, hx, inner_zero_left, mul_zero]
    exact mul_nonneg (by norm_num) ((by positivity : 0 ≤ 3 * ‖valleyX w‖ ^ 2).trans
      (witnessH_mat_inner_lower (valleyY w) (valleyX w)))

private theorem isStrictlyPositive_witnessG (y : EuclideanSpace ℝ (Fin 3)) :
    IsStrictlyPositive (sharpHessianOp witnessG (valleyPoint 0 y)) := by
  rw [isStrictlyPositive_sharpHessianOp_iff_forall_inner_pos (contDiff_witnessG (n := 2)),
    ← toCLM_sharpHessian_eq_sharpHessianOp (contDiff_witnessG (n := 2)),
    sharpHessian_witnessG_valleyPoint_zero]
  exact fun x _ ↦ (by positivity : 0 < 3 * ‖x‖ ^ 2).trans_le
    ((witnessH_mat_inner_lower y x).trans_eq (real_inner_comm _ _))

private theorem sharpHessianOp_witnessG_zero :
    sharpHessianOp witnessG (valleyPoint 0 0) =
      (4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← toCLM_sharpHessian_eq_sharpHessianOp (contDiff_witnessG (n := 2)),
    sharpHessian_witnessG_valleyPoint_zero, witnessH_mat_apply,
    show (WithLp.toLp 2 fun i : Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 3)) i /
        (1 + (0 : EuclideanSpace ℝ (Fin 3)) i ^ 2)) = 0 by ext i; simp,
    map_zero, add_zero, SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id]

private theorem norm_vec11 : ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem isMultiscaleExpansion2_witness :
    IsMultiscaleExpansion2 witnessG witnessH 2⁻¹ witnessZ₀ witnessZ₁ witnessZ₂ :=
  ⟨fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun _ ↦ continuous_const,
    witness_residual_isLittleO, fun _ _ ↦ (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨Real.sqrt 2, by
        rintro _ ⟨t₁, rfl⟩; dsimp only
        rw [Metric.mem_closedBall, dist_zero_right, witnessZ₁_apply, norm_valleyPoint_zero_right,
          norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          ← Real.sqrt_sq (norm_nonneg _), norm_vec11]⟩,
    fun _ _ ↦ (Bornology.isBounded_singleton (x := 0)).subset fun _ ⟨_, h⟩ ↦ h ▸ rfl,
    fun t₁ t₃ ↦ (Bornology.isBounded_singleton (x := witnessZ₁ t₁ 0 t₃)).subset
      fun _ ⟨_, h⟩ ↦ h ▸ rfl⟩

/-- **Globally valid joint non-vacuity witness** (`notes.tex:493-547`): on
$\mathbb{R}^2 \times \mathbb{R}^3$, `(witnessG, witnessH, 2⁻¹, witnessZ₀, witnessZ₁, witnessZ₂)`
jointly satisfies EVERY hypothesis of Result 6.1 and Corollary 6.2 with global minimizer valley
$V = \{0\} \times \mathbb{R}^3$, globally strictly positive sharpness $S(0, y) \succ 0$
everywhere, two critical eigenvalues ($\dim C = 2$), nonzero amplitude $\|a_1\|^2 = 2 > 0$,
and nonzero Lagrange multiplier $\Sigma(t_3) = (1, 1)(1, 1)^\top \ne 0$. -/
theorem witness_joint_nonvacuity :
    let η : ℝ := 2⁻¹
    ContDiff ℝ 3 witnessG ∧
      ContDiff ℝ 1 witnessH ∧
      minimizerValley witnessG = zeroSharpSubspace (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        IsStrictlyPositive (sharpHessianOp witnessG (valleyPoint 0 y))) ∧
      IsMultiscaleExpansion2 witnessG witnessH η witnessZ₀ witnessZ₁ witnessZ₂ ∧
      (∀ t₁ t₂ t₃, valleyX (witnessZ₀ t₁ t₂ t₃) = 0) ∧
      (∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (witnessZ₀ t₁ t₂ t₃)) ∈ stableValley witnessG η) ∧
      Module.finrank ℝ (criticalSubspace witnessG η 0) = 2 ∧
      ‖(criticalSubspace witnessG η 0).orthogonalProjectionOnto
        (valleyX (witnessZ₁ 0 0 0))‖ ^ 2 = 2 ∧
      ∃ Sigmaf : ℝ → SymmetricFrobenius (EuclideanSpace ℝ (Fin 2)), ∀ t₃ : ℝ,
        (Sigmaf t₃).IsPositive ∧
          ⟪Sigmaf t₃, (2 : ℝ) • SymmetricFrobenius.id _ -
            η • sharpHessian witnessG (valleyPoint 0 (valleyY (witnessZ₀ 0 0 t₃)))⟫_ℝ = 0 ∧
          deriv (fun s ↦ valleyY (witnessZ₀ 0 0 s)) t₃ = -η • (gradY witnessH 0
            (valleyY (witnessZ₀ 0 0 t₃)) + (2⁻¹ : ℝ) • (sharpHessianDerivY witnessG 0
              (valleyY (witnessZ₀ 0 0 t₃))).adjoint (Sigmaf t₃)) ∧
          Sigmaf t₃ ≠ 0 := by
  intro η
  have hC0 : criticalSubspace witnessG η 0 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [mem_criticalSubspace_iff, sharpHessianOp_witnessG_zero, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]; norm_num [η]
  have hstable (t₁ : ℕ) (t₂ t₃ : ℝ) :
      valleyPoint 0 (valleyY (witnessZ₀ t₁ t₂ t₃)) ∈ stableValley witnessG η := by
    rw [mem_stableValley_iff, minimizerValley_witnessG, valleyPoint_mem_zeroSharpSubspace_iff]
    refine ⟨rfl, ?_⟩
    simp only [witnessZ₀_apply, valleyY_zero, sharpHessianOp_witnessG_zero, smul_smul]
    norm_num [η]
  have ha₁_norm : ‖(criticalSubspace witnessG η 0).orthogonalProjectionOnto
      (valleyX (witnessZ₁ 0 0 0))‖ ^ 2 = 2 := by
    rw [Submodule.norm_orthogonalProjectionOnto_apply _ (hC0 ▸ Submodule.mem_top),
      witnessZ₁_apply, valleyX_valleyPoint, pow_zero, one_smul, norm_vec11]
  have hCF (t₃ : ℝ) := arbitraryCodim_centralFlow_of_hasErgodicAverage
    (contDiff_witnessG (n := 3)) (contDiff_witnessH (n := 1)) minimizerValley_witnessG
    (by norm_num [η]) (fun s₃ ↦ isStrictlyPositive_witnessG (valleyY (witnessZ₀ 0 0 s₃)))
    isMultiscaleExpansion2_witness (fun _ _ _ ↦ by simp [witnessZ₀_apply]) hstable t₃
    (by simpa only [witnessZ₁_apply, valleyX_valleyPoint, pow_zero, one_smul] using
      hasErgodicAverage_const (SymmetricFrobenius.rankOneSelf
        ((criticalSubspace witnessG η (valleyY (witnessZ₀ 0 0 t₃))).orthogonalProjectionOnto
          !₂[(1 : ℝ), 1])))
  let SigmaConst := SymmetricFrobenius.rankOneSelf !₂[(1 : ℝ), 1]
  have hSigmaNe : SigmaConst ≠ 0 := fun h0 ↦ by
    have htr := congrArg SymmetricFrobenius.traceCLM h0
    rw [map_zero, SymmetricFrobenius.traceCLM_rankOneSelf, norm_vec11] at htr; norm_num at htr
  refine ⟨contDiff_witnessG, contDiff_witnessH, minimizerValley_witnessG,
    isStrictlyPositive_witnessG, isMultiscaleExpansion2_witness,
    fun _ _ _ ↦ by simp [witnessZ₀_apply], hstable,
    by rw [hC0, finrank_top, finrank_euclideanSpace_fin], ha₁_norm,
    ⟨fun _ ↦ SigmaConst, fun t₃ ↦ ?_⟩⟩
  have ht₃ := hCF t₃; dsimp only at ht₃
  rw [orthogonalProjectionOnto_eq_subtypeL_adjoint _,
    SymmetricFrobenius.conjCLM_adjoint_rankOneSelf,
    ← orthogonalProjectionOnto_eq_subtypeL_adjoint _, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr
      ((by simpa [η, witnessZ₀_apply, valleyY_zero] using hC0 :
        criticalSubspace witnessG 2⁻¹ (valleyY (witnessZ₀ 0 0 t₃)) = ⊤) ▸
        Submodule.mem_top)] at ht₃
  exact ⟨ht₃.1, ht₃.2.1, ht₃.2.2, hSigmaNe⟩

end Figure2AndWitness

end Papers.arxiv_2609_01034
