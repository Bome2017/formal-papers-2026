module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Laurent Condat, Peter
   Richtárik, "A Unified Primal-Dual Recipe for Accelerating Three-Operator Splitting Methods",
   arXiv:2605.26985 (arXiv:2605.26985v1), https://arxiv.org/abs/2605.26985v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2605_26985.NonsmoothComplexity
public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Linearly Constrained Specialization (`h = ι_{b}`) and Corollary 4

Formalizes Section 5.3 (`\label{eq:main_opt_prob_lc}`,
the simplified `y`-updates, `K.range` invariance, orthogonal projection onto `ran(K)`, and
Corollary 4) of `arXiv:2605.26985v1`,
together with a rank-1 non-surjective witness on `(Fin 3 → Fin 2)` where `λ_min(K K*) = 0` yet
`λ_min^+(K K*) > 0`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_26985.proxReal_conjugate_erealIndicator_singleton`: proximal step
  `prox_{η (ι_{b})*}(v) = v - η • b`.
- `Papers.arxiv_2605_26985.acvIStep_snd_erealIndicator`,
  `Papers.arxiv_2605_26985.acvIIStep_snd_erealIndicator`,
  `Papers.arxiv_2605_26985.apdtrIStep_snd_erealIndicator`,
  `Papers.arxiv_2605_26985.apdtrIIStep_snd_erealIndicator`,
  `Papers.arxiv_2605_26985.splittingIter_snd_mem_range_of_erealIndicator`: simplified dual
  updates and `K.range` invariance when `y^0, b ∈ K.range`.
- `Papers.arxiv_2605_26985.IsLinearConstrainedSaddleSolution`,
  `Papers.arxiv_2605_26985.IsLinearConstrainedSolution`,
  `Papers.arxiv_2605_26985.isLinearConstrainedSolution_iff_primalDualSolution_and_mem_range`,
  `Papers.arxiv_2605_26985.isMinOn_of_isLinearConstrainedSolution`,
  `Papers.arxiv_2605_26985.linearConstrained_project_solution`: linearly constrained optimality
  conditions and projection invariance onto `K.range`.
- `Papers.arxiv_2605_26985.acv_apdtr_convergence_linear_constrained`,
  `Papers.arxiv_2605_26985.acv_apdtr_unique_linear_constrained`,
  `Papers.arxiv_2605_26985.acv_apdtr_complexity_linear_constrained`,
  `Papers.arxiv_2605_26985.acv_apdtr_complexity_linear_constrained_exists`: linear Lyapunov
  convergence, uniqueness, and complexity (`Corollary 4`).
- `Papers.arxiv_2605_26985.linear_constrained_finThree_finTwo_witness`: non-surjective rank-1
  witness with `λ_min(K K*) = 0` and `0 < λ_min^+(K K*)`.

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Section 5.3 (`lines 1007–1068`):
  - Problem `\label{eq:main_opt_prob_lc}` & simplified `y`-updates (`lines 1013–1026`):
    `fenchelConjugate_erealIndicator_singleton_inner`,
    `proxReal_conjugate_erealIndicator_singleton`, `acvIStep_snd_erealIndicator`,
    `acvIIStep_snd_erealIndicator`, `apdtrIStep_snd_erealIndicator`,
    `apdtrIIStep_snd_erealIndicator`, `splittingIter_snd_mem_range_of_erealIndicator`.
  - Optimality `\label{eq:main_optimality_condition_lc}` & projection remark (`lines 1034–1053`):
    `IsLinearConstrainedSaddleSolution`, `IsLinearConstrainedSolution`,
    `isLinearConstrainedSaddle_iff_solution_and_eq`, `isMinOn_of_isLinearConstrainedSolution`,
    `linearConstrained_project_solution`.
  - Corollary 4:
    `acv_apdtr_convergence_linear_constrained`, `acv_apdtr_unique_linear_constrained`,
    `acv_apdtr_complexity_linear_constrained`, `acv_apdtr_complexity_linear_constrained_exists`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

/-! ### Conjugate, proximal operator, and simplified dual updates for `h = ι_{b}` -/

section LinearConstrainedUpdates

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma erealIndicator_singleton_regular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : H) :
    TauCeti.IsProper (TauCeti.erealIndicator ({b} : Set H)) ∧
      Convex ℝ {p : H × ℝ | TauCeti.erealIndicator ({b} : Set H) p.1 ≤ p.2} ∧
      LowerSemicontinuous (TauCeti.erealIndicator ({b} : Set H)) :=
  ⟨TauCeti.isProper_erealIndicator_iff.mpr (singleton_nonempty b),
    TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_singleton b),
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr isClosed_singleton⟩

omit [CompleteSpace H₂] in
/-- Fenchel conjugate of the singleton indicator `ι_{b}` equals `y ↦ ⟪y, b⟫_ℝ`
(`main.tex:1014`). -/
theorem fenchelConjugate_erealIndicator_singleton_inner (b y : H₂) :
    TauCeti.fenchelConjugate (innerₗ H₂) (TauCeti.erealIndicator ({b} : Set H₂)) y =
      (⟪y, b⟫_ℝ : EReal) := by
  rw [TauCeti.fenchelConjugate_erealIndicator_singleton (innerₗ H₂) b y, innerₗ_apply_apply,
    real_inner_comm]

/-- Proximal operator of `(ι_{b})*` evaluates to translation `v ↦ v - η • b`. -/
theorem proxReal_conjugate_erealIndicator_singleton (b : H₂) {η : ℝ} (hη : 0 < η) (v : H₂) :
    proxReal (TauCeti.fenchelConjugate (innerₗ H₂) (TauCeti.erealIndicator ({b} : Set H₂))) η v =
      v - η • b := by
  obtain ⟨hh_prop, hh_conv, hh_lsc⟩ := erealIndicator_singleton_regular b
  have hc_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  have hc_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂)
    (TauCeti.erealIndicator ({b} : Set H₂))
  have hc_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ
    (TauCeti.erealIndicator ({b} : Set H₂))
  rw [eq_comm, eq_proxReal_iff_mem_subdifferential hc_prop hc_conv hc_lsc hη,
    TauCeti.mem_subdifferential_iff, fenchelConjugate_erealIndicator_singleton_inner]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y' ↦ ?_⟩
  rw [fenchelConjugate_erealIndicator_singleton_inner, innerₗ_apply_apply]
  have hw : η⁻¹ • (v - (v - η • b)) = b := by
    rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
  rw [hw, ← EReal.coe_add, EReal.coe_le_coe_iff, ← inner_add_left]
  exact le_of_eq (by congr 1; abel)

/-- Simplified dual update for `ACV-I` when `h = ι_{b}` (`main.tex:1024`). -/
theorem acvIStep_snd_erealIndicator (gradf : H₁ → H₁) (g : H₁ → EReal) (b : H₂)
    (K : H₁ →L[ℝ] H₂) (η_x : ℝ) {η_y : ℝ} (hη_y : 0 < η_y) (η_z : ℝ) (s : H₁ × H₂ × H₁) :
    let sNext := acvIStep gradf g (TauCeti.erealIndicator ({b} : Set H₂)) K η_x η_y η_z s
    sNext.2.1 = s.2.1 + η_y • (K ((2 : ℝ) • sNext.1 - s.1) - b) := by
  intro sNext
  rw [acvIStep_y, proxReal_conjugate_erealIndicator_singleton b hη_y, smul_sub]
  abel

/-- Simplified dual update for `APDTR-I` when `h = ι_{b}` (`main.tex:1024`). -/
theorem apdtrIStep_snd_erealIndicator (gradf : H₁ → H₁) (g : H₁ → EReal) (b : H₂)
    (K : H₁ →L[ℝ] H₂) (η_x : ℝ) {η_y : ℝ} (hη_y : 0 < η_y) (η_z : ℝ) (s : H₁ × H₂ × H₁) :
    let sNext := apdtrIStep gradf g (TauCeti.erealIndicator ({b} : Set H₂)) K η_x η_y η_z s
    sNext.2.1 = s.2.1 + η_y • (K ((2 : ℝ) • sNext.1 - s.1) - b) := by
  intro sNext
  rw [apdtrIStep_y, proxReal_conjugate_erealIndicator_singleton b hη_y, smul_sub]
  abel

/-- Simplified dual update for `ACV-II` when `h = ι_{b}` (`main.tex:1025`). -/
theorem acvIIStep_snd_erealIndicator (gradf : H₁ → H₁) (g : H₁ → EReal) (b : H₂)
    (K : H₁ →L[ℝ] H₂) (η_x : ℝ) {η_y : ℝ} (hη_y : 0 < η_y) (η_z : ℝ) (s : H₁ × H₂ × H₁) :
    (acvIIStep gradf g (TauCeti.erealIndicator ({b} : Set H₂)) K η_x η_y η_z s).2.1 =
      s.2.1 + η_y • (K s.1 - b) := by
  rw [acvIIStep_y, proxReal_conjugate_erealIndicator_singleton b hη_y, smul_sub]
  abel

/-- Simplified dual update for `APDTR-II` when `h = ι_{b}` (`main.tex:1025`). -/
theorem apdtrIIStep_snd_erealIndicator (gradf : H₁ → H₁) (g : H₁ → EReal) (b : H₂)
    (K : H₁ →L[ℝ] H₂) (η_x : ℝ) {η_y : ℝ} (hη_y : 0 < η_y) (η_z : ℝ) (s : H₁ × H₂ × H₁) :
    (apdtrIIStep gradf g (TauCeti.erealIndicator ({b} : Set H₂)) K η_x η_y η_z s).2.1 =
      s.2.1 + η_y • (K s.1 - b) := by
  rw [apdtrIIStep_y, proxReal_conjugate_erealIndicator_singleton b hη_y, smul_sub]
  abel

/-- Range invariance (`main.tex:1022`): when `h = ι_{b}` with `b ∈ K.range` and `s₀.2.1 ∈ K.range`,
every dual iterate `y^k` generated by `ACV-I/II` or `APDTR-I/II` remains in `K.range`. -/
theorem splittingIter_snd_mem_range_of_erealIndicator (m : SplittingMethod) (gradf : H₁ → H₁)
    (g : H₁ → EReal) {b : H₂} {K : H₁ →L[ℝ] H₂} (hb : b ∈ K.range) (η_x : ℝ)
    {η_y : ℝ} (hη_y : 0 < η_y) (η_z : ℝ) {s₀ : H₁ × H₂ × H₁} (hy₀ : s₀.2.1 ∈ K.range) :
    ∀ k : ℕ,
      (splittingIter m gradf g (TauCeti.erealIndicator ({b} : Set H₂)) K η_x η_y η_z s₀ k).2.1 ∈
        K.range := by
  intro k
  induction k with
  | zero => exact hy₀
  | succ k ih =>
    rw [splittingIter_succ]
    cases m <;> simp only [splittingStep_acvI, splittingStep_acvII,
      splittingStep_apdtrI, splittingStep_apdtrII]
    · rw [acvIStep_snd_erealIndicator gradf g b K η_x hη_y η_z]
      exact K.range.add_mem ih (K.range.smul_mem η_y (K.range.sub_mem ⟨_, rfl⟩ hb))
    · rw [acvIIStep_snd_erealIndicator gradf g b K η_x hη_y η_z]
      exact K.range.add_mem ih (K.range.smul_mem η_y (K.range.sub_mem ⟨_, rfl⟩ hb))
    · rw [apdtrIStep_snd_erealIndicator gradf g b K η_x hη_y η_z]
      exact K.range.add_mem ih (K.range.smul_mem η_y (K.range.sub_mem ⟨_, rfl⟩ hb))
    · rw [apdtrIIStep_snd_erealIndicator gradf g b K η_x hη_y η_z]
      exact K.range.add_mem ih (K.range.smul_mem η_y (K.range.sub_mem ⟨_, rfl⟩ hb))

end LinearConstrainedUpdates

/-! ### Linearly constrained optimality conditions and orthogonal projection -/

section LinearConstrainedOptimality

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Saddle-point optimality condition for `\label{eq:main_opt_prob_lc}`
(left-hand side of `\label{eq:main_optimality_condition_lc}`). -/
@[expose] def IsLinearConstrainedSaddleSolution (f : H₁ → ℝ) (g : H₁ → EReal)
    (K : H₁ →L[ℝ] H₂) (b : H₂) (xStar uStar : H₁) (yStar : H₂) : Prop :=
  -(ContinuousLinearMap.adjoint K yStar + uStar) ∈ TauCeti.subdifferential (innerₗ H₁) g xStar ∧
    yStar ∈ K.range ∧
    K xStar = b ∧
    xStar ∈ TauCeti.subdifferential (innerₗ H₁)
      (TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal))) uStar

@[simp]
theorem isLinearConstrainedSaddleSolution_iff (f : H₁ → ℝ) (g : H₁ → EReal)
    (K : H₁ →L[ℝ] H₂) (b : H₂) (xStar uStar : H₁) (yStar : H₂) :
    IsLinearConstrainedSaddleSolution f g K b xStar uStar yStar ↔
      -(ContinuousLinearMap.adjoint K yStar + uStar) ∈
          TauCeti.subdifferential (innerₗ H₁) g xStar ∧
        yStar ∈ K.range ∧
        K xStar = b ∧
        xStar ∈ TauCeti.subdifferential (innerₗ H₁)
          (TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal))) uStar := Iff.rfl

/-- Primal-dual optimality condition in `(x★, y★, z★)` for `\label{eq:main_opt_prob_lc}`
(right-hand side of `\label{eq:main_optimality_condition_lc}`). -/
@[expose] def IsLinearConstrainedSolution (gradf : H₁ → H₁) (g : H₁ → EReal)
    (K : H₁ →L[ℝ] H₂) (b : H₂) (xStar : H₁) (yStar : H₂) (zStar : H₁) : Prop :=
  -(ContinuousLinearMap.adjoint K yStar + gradf zStar) ∈
      TauCeti.subdifferential (innerₗ H₁) g xStar ∧
    yStar ∈ K.range ∧
    K xStar = b ∧
    xStar = zStar

@[simp]
theorem isLinearConstrainedSolution_iff (gradf : H₁ → H₁) (g : H₁ → EReal)
    (K : H₁ →L[ℝ] H₂) (b : H₂) (xStar : H₁) (yStar : H₂) (zStar : H₁) :
    IsLinearConstrainedSolution gradf g K b xStar yStar zStar ↔
      -(ContinuousLinearMap.adjoint K yStar + gradf zStar) ∈
          TauCeti.subdifferential (innerₗ H₁) g xStar ∧
        yStar ∈ K.range ∧
        K xStar = b ∧
        xStar = zStar := Iff.rfl

/-- Equivalence of the two forms of `\label{eq:main_optimality_condition_lc}`. -/
theorem isLinearConstrainedSaddle_iff_solution_and_eq {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (g : H₁ → EReal) (K : H₁ →L[ℝ] H₂) (b : H₂) (xStar uStar : H₁) (yStar : H₂) :
    IsLinearConstrainedSaddleSolution f g K b xStar uStar yStar ↔
      uStar = gradf xStar ∧ IsLinearConstrainedSolution gradf g K b xStar yStar xStar := by
  simp only [isLinearConstrainedSaddleSolution_iff, isLinearConstrainedSolution_iff,
    TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hf_conv (hf_diff xStar), eq_comm]
  constructor
  · rintro ⟨hg, hy, hKx, rfl⟩; exact ⟨rfl, hg, hy, hKx, trivial⟩
  · rintro ⟨rfl, hg, hy, hKx, _⟩; exact ⟨hg, hy, hKx, rfl⟩

/-- Subdifferential characterization of `(ι_{b})*`: `w ∈ ∂(ι_{b})*(y) ↔ w = b`. -/
theorem mem_subdifferential_conjugate_erealIndicator_singleton_iff (b w y : H₂) :
    w ∈ TauCeti.subdifferential (innerₗ H₂)
        (TauCeti.fenchelConjugate (innerₗ H₂) (TauCeti.erealIndicator ({b} : Set H₂))) y ↔
      w = b := by
  obtain ⟨hh_prop, hh_conv, hh_lsc⟩ := erealIndicator_singleton_regular b
  rw [← TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hh_prop hh_conv hh_lsc]
  constructor
  · intro hw
    by_contra hne
    have htop : TauCeti.erealIndicator ({b} : Set H₂) w = ⊤ :=
      TauCeti.erealIndicator_of_notMem (by simpa using hne)
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H₂) htop] at hw
    exact hw
  · rintro rfl
    rw [TauCeti.mem_subdifferential_iff, TauCeti.erealIndicator_of_mem (mem_singleton _)]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    by_cases hz : z = w
    · subst hz; simp
    · rw [TauCeti.erealIndicator_of_notMem (by simpa using hz)]
      exact le_top

/-- Bridge between `\label{eq:main_optimality_condition_lc}` and general primal-dual optimality
for `h = ι_{b}`. -/
theorem isLinearConstrainedSolution_iff_primalDualSolution_and_mem_range (gradf : H₁ → H₁)
    (g : H₁ → EReal) (K : H₁ →L[ℝ] H₂) (b : H₂) (xStar : H₁) (yStar : H₂) (zStar : H₁) :
    IsLinearConstrainedSolution gradf g K b xStar yStar zStar ↔
      IsPrimalDualSolution gradf g (TauCeti.erealIndicator ({b} : Set H₂)) K xStar yStar zStar ∧
        yStar ∈ K.range := by
  simp only [isLinearConstrainedSolution_iff, isPrimalDualSolution_iff,
    mem_subdifferential_conjugate_erealIndicator_singleton_iff]
  tauto

/-- Every solution of `\label{eq:main_optimality_condition_lc}` solves the constrained minimization
problem `\label{eq:main_opt_prob_lc}`. -/
theorem isMinOn_of_isLinearConstrainedSolution {f : H₁ → ℝ} {gradf : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    {g : H₁ → EReal} {K : H₁ →L[ℝ] H₂} {b : H₂} {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsLinearConstrainedSolution gradf g K b xStar yStar zStar) :
    IsMinOn (fun x : H₁ ↦ (f x : EReal) + g x) {x : H₁ | K x = b} xStar := by
  obtain ⟨hh_prop, hh_conv, hh_lsc⟩ := erealIndicator_singleton_regular b
  have hpd := (isLinearConstrainedSolution_iff_primalDualSolution_and_mem_range gradf g K b xStar
    yStar zStar).mp hsol
  intro x hx
  have hm := isMinOn_of_isPrimalDualSolution hf_conv hf_diff hh_prop hh_conv hh_lsc hpd.1
    (mem_univ x)
  have hKxStar : K xStar = b := hsol.2.2.1
  have hKx : K x = b := hx
  change (f xStar : EReal) + g xStar + TauCeti.erealIndicator ({b} : Set H₂) (K xStar) ≤
    (f x : EReal) + g x + TauCeti.erealIndicator ({b} : Set H₂) (K x) at hm
  change (f xStar : EReal) + g xStar ≤ (f x : EReal) + g x
  rw [hKxStar, hKx, TauCeti.erealIndicator_of_mem (mem_singleton b), add_zero, add_zero] at hm
  exact hm

/-- Orthogonal projection remark (`main.tex:1051-1052`): assuming
`[K.range.HasOrthogonalProjection]` and `b ∈ K.range`, projecting any solution `y★` of
`\label{eq:main_optimality_condition}` for `h = ι_{b}` onto `K.range` yields a solution of
`\label{eq:main_optimality_condition_lc}` while preserving both `K† y★` and `⟪y★, b⟫_ℝ`. -/
theorem linearConstrained_project_solution {gradf : H₁ → H₁} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} [K.range.HasOrthogonalProjection] {b : H₂} (hb : b ∈ K.range)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g (TauCeti.erealIndicator ({b} : Set H₂)) K xStar yStar
      zStar) :
    let yProj := K.range.starProjection yStar
    IsLinearConstrainedSolution gradf g K b xStar yProj zStar ∧
      ContinuousLinearMap.adjoint K yProj = ContinuousLinearMap.adjoint K yStar ∧
      ⟪yProj, b⟫_ℝ = ⟪yStar, b⟫_ℝ := by
  intro yProj
  have horth : yStar - yProj ∈ K.rangeᗮ := Submodule.sub_starProjection_mem_orthogonal yStar
  have hadj : ContinuousLinearMap.adjoint K yProj = ContinuousLinearMap.adjoint K yStar := by
    apply ext_inner_right ℝ
    intro x
    rw [eq_comm, ← sub_eq_zero, ← inner_sub_left, ← map_sub,
      ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal' _ _).mp horth (K x) ⟨x, rfl⟩
  have hinner : ⟪yProj, b⟫_ℝ = ⟪yStar, b⟫_ℝ := by
    rw [eq_comm, ← sub_eq_zero, ← inner_sub_left]
    exact (Submodule.mem_orthogonal' _ _).mp horth b hb
  have hKx : K xStar = b :=
    (mem_subdifferential_conjugate_erealIndicator_singleton_iff b (K xStar) yStar).mp hsol.2.1
  refine ⟨⟨?_, Submodule.starProjection_apply_mem K.range yStar, hKx, hsol.2.2⟩, hadj, hinner⟩
  simpa only [hadj] using hsol.1

end LinearConstrainedOptimality

/-! ### Corollary 4: Convergence, uniqueness, and complexity for `h = ι_{b}` -/

section LinearConstrainedComplexity

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Linearly constrained Lyapunov convergence (`Theorem 3` on `K.range`, `main.tex:1053`)**:
when `h = ι_{b}` with `b ∈ K.range`, `y⁰ ∈ K.range`, `λ_min^+(K K*) > 0`, `g` is `L_g`-smooth
and `μ_g`-strongly convex (`L_g > 0`, `μ_g ≥ 0`), and stepsizes satisfy `8 ‖K‖² η_x η_y ≤ 1`
and `8 L_f η_x η_z ≤ 1`, then `Ψ_{k+1} ≤ θ * Ψ_k` and `Ψ_k ≤ θ ^ k * Ψ_0` with
`lambdaMinPlus K`. -/
theorem acv_apdtr_convergence_linear_constrained (m : SplittingMethod)
    {L_f L_g μ_g η_x η_y η_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {b : H₂} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : 0 < L_g) (hμ_g : 0 ≤ μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (K : H₁ →L[ℝ] H₂) (hb : b ∈ K.range) (hlam : 0 < lambdaMinPlus K)
    (hη_x : 0 < η_x) (hη_y : 0 < η_y) (hη_z : 0 < η_z)
    (hstep_y : 8 * ‖K‖ ^ 2 * η_x * η_y ≤ 1) (hstep_z : 8 * L_f * η_x * η_z ≤ 1)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsLinearConstrainedSolution gradf (fun x ↦ (g x : EReal)) K b xStar yStar zStar)
    {s₀ : H₁ × H₂ × H₁} (hy₀ : s₀.2.1 ∈ K.range) :
    let h := TauCeti.erealIndicator ({b} : Set H₂)
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    let θ := max (2 / (2 + μ_g * η_x))
      (max (40 / (40 + lambdaMinPlus K * η_x * η_y))
        (max (20 / (20 + (lambdaMinPlus K / (L_g + L_f)) * η_y)) (2 / (2 + η_z))))
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2 ≤
        θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
          (s k).2.2) ∧
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
        θ ^ k * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1
          (s 0).2.2) := by
  obtain ⟨hh_prop, hh_conv, hh_lsc⟩ := erealIndicator_singleton_regular b
  have hpd := (isLinearConstrainedSolution_iff_primalDualSolution_and_mem_range gradf
    (fun x ↦ (g x : EReal)) K b xStar yStar zStar).mp hsol
  have hy_mem : ∀ k : ℕ,
      (splittingIter m gradf (fun x ↦ (g x : EReal)) (TauCeti.erealIndicator ({b} : Set H₂))
        K η_x η_y η_z s₀ (k + 1)).2.1 - yStar ∈ K.range := fun k ↦
    K.range.sub_mem
      (splittingIter_snd_mem_range_of_erealIndicator m gradf (fun x ↦ (g x : EReal)) hb
        η_x hη_y η_z hy₀ (k + 1))
      hpd.2
  exact acv_apdtr_convergence_nonsmooth_on m hL_f hf_conv hf_smooth hL_g hμ_g hg_sc hg_smooth
    hh_prop hh_conv hh_lsc K hη_x hη_y hη_z hstep_y hstep_z K.range hlam
    (fun u hu ↦ lambdaMinPlus_mul_norm_sq_le hu) hpd.1 s₀ hy_mem

/-- **Linearly constrained uniqueness (`Corollary 4`, part 1)**:
when `λ_min^+(K K*) > 0`, `0 < μ_g`, and `g` is differentiable and `μ_g`-strongly convex,
the solution of `\label{eq:main_optimality_condition_lc}` is unique. -/
theorem acv_apdtr_unique_linear_constrained {μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    {g : H₁ → ℝ} {gradg : H₁ → H₁} {b : H₂}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hμ_g : 0 < μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    (K : H₁ →L[ℝ] H₂) (hlam : 0 < lambdaMinPlus K)
    {x₁ x₂ z₁ z₂ : H₁} {y₁ y₂ : H₂}
    (h₁ : IsLinearConstrainedSolution gradf (fun x ↦ (g x : EReal)) K b x₁ y₁ z₁)
    (h₂ : IsLinearConstrainedSolution gradf (fun x ↦ (g x : EReal)) K b x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  obtain ⟨hh_prop, hh_conv, hh_lsc⟩ := erealIndicator_singleton_regular b
  have hpd₁ := (isLinearConstrainedSolution_iff_primalDualSolution_and_mem_range gradf
    (fun x ↦ (g x : EReal)) K b x₁ y₁ z₁).mp h₁
  have hpd₂ := (isLinearConstrainedSolution_iff_primalDualSolution_and_mem_range gradf
    (fun x ↦ (g x : EReal)) K b x₂ y₂ z₂).mp h₂
  exact acv_apdtr_unique_nonsmooth_on hf_conv hf_diff hμ_g hg_sc hg_diff hh_prop hh_conv hh_lsc
    K K.range hlam (fun u hu ↦ lambdaMinPlus_mul_norm_sq_le hu) hpd₁.1 hpd₂.1
    (K.range.sub_mem hpd₁.2 hpd₂.2)

/-- **Linearly constrained iteration complexity (`Corollary 4`, part 2)**:
for `h = ι_{b}` (`b ∈ K.range`), `y⁰ ∈ K.range`, `λ_min^+(K K*) > 0`, and `L_g ≥ μ_g > 0`,
every `k : ℕ` satisfying
`321 * (√((L_f + L_g) / μ_g) * (‖K‖ / √(λ_min^+(K K*))) + ‖K‖² / λ_min^+(K K*)) * log (1 / ε) ≤ k`
yields `Ψ_k ≤ ε * Ψ_0`. -/
theorem acv_apdtr_complexity_linear_constrained (m : SplittingMethod)
    {L_f L_g μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {b : H₂} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : μ_g ≤ L_g) (hμ_g : 0 < μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (K : H₁ →L[ℝ] H₂) (hb : b ∈ K.range) (hlam : 0 < lambdaMinPlus K)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsLinearConstrainedSolution gradf (fun x ↦ (g x : EReal)) K b xStar yStar zStar)
    {s₀ : H₁ × H₂ × H₁} (hy₀ : s₀.2.1 ∈ K.range)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : 321 * (Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt (lambdaMinPlus K)) +
      ‖K‖ ^ 2 / lambdaMinPlus K) * Real.log (1 / ε) ≤ (k : ℝ)) :
    let h := TauCeti.erealIndicator ({b} : Set H₂)
    let η_x := min (1 / Real.sqrt (L_f * μ_g))
      (Real.sqrt (lambdaMinPlus K / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))
    let η_y := 1 / (8 * ‖K‖ ^ 2 * η_x)
    let η_z := 1 / (8 * L_f * η_x)
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
      ε * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1 (s 0).2.2 := by
  obtain ⟨hh_prop, hh_conv, hh_lsc⟩ := erealIndicator_singleton_regular b
  have hK_ne : K ≠ 0 := ne_zero_of_lambdaMinPlus_pos hlam
  have hKn : 0 < ‖K‖ := norm_pos_iff.mpr hK_ne
  have hL_g_pos : 0 < L_g := lt_of_lt_of_le hμ_g hL_g
  set η_x := min (1 / Real.sqrt (L_f * μ_g))
    (Real.sqrt (lambdaMinPlus K / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))
  have hη_x : 0 < η_x := lt_min (by positivity) (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (by positivity))
  have hη_y : 0 < 1 / (8 * ‖K‖ ^ 2 * η_x) := by positivity
  have hpd := (isLinearConstrainedSolution_iff_primalDualSolution_and_mem_range gradf
    (fun x ↦ (g x : EReal)) K b xStar yStar zStar).mp hsol
  have hy_mem : ∀ j : ℕ,
      (splittingIter m gradf (fun x ↦ (g x : EReal)) (TauCeti.erealIndicator ({b} : Set H₂))
        K η_x (1 / (8 * ‖K‖ ^ 2 * η_x)) (1 / (8 * L_f * η_x)) s₀ (j + 1)).2.1 -
        yStar ∈ K.range := fun j ↦
    K.range.sub_mem
      (splittingIter_snd_mem_range_of_erealIndicator m gradf (fun x ↦ (g x : EReal)) hb
        η_x hη_y (1 / (8 * L_f * η_x)) hy₀ (j + 1))
      hpd.2
  exact acv_apdtr_complexity_nonsmooth_on m hL_f hf_conv hf_smooth hL_g hμ_g hg_sc hg_smooth hh_prop
    hh_conv hh_lsc K K.range hlam (lambdaMinPlus_le_opNorm_sq hK_ne)
    (fun u hu ↦ lambdaMinPlus_mul_norm_sq_le hu) hpd.1 s₀ hy_mem hε k hk

/-- Existence form of `Corollary 4`: for `0 < ε ≤ 1`, there exists `N : ℕ` within the
`Corollary 4` iteration bound such that `Ψ_k ≤ ε * Ψ_0` for all `k ≥ N`. -/
theorem acv_apdtr_complexity_linear_constrained_exists (m : SplittingMethod)
    {L_f L_g μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {b : H₂} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : μ_g ≤ L_g) (hμ_g : 0 < μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (K : H₁ →L[ℝ] H₂) (hb : b ∈ K.range) (hlam : 0 < lambdaMinPlus K)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsLinearConstrainedSolution gradf (fun x ↦ (g x : EReal)) K b xStar yStar zStar)
    {s₀ : H₁ × H₂ × H₁} (hy₀ : s₀.2.1 ∈ K.range)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let h := TauCeti.erealIndicator ({b} : Set H₂)
    let η_x := min (1 / Real.sqrt (L_f * μ_g))
      (Real.sqrt (lambdaMinPlus K / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))
    let η_y := 1 / (8 * ‖K‖ ^ 2 * η_x)
    let η_z := 1 / (8 * L_f * η_x)
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    ∃ N : ℕ,
      (N : ℝ) ≤ 321 * (Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt (lambdaMinPlus K)) +
        ‖K‖ ^ 2 / lambdaMinPlus K) * Real.log (1 / ε) + 1 ∧
      ∀ k : ℕ, N ≤ k →
        lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
          ε * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1
            (s 0).2.2 := by
  intro h η_x η_y η_z s
  set B := 321 * (Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt (lambdaMinPlus K)) +
    ‖K‖ ^ 2 / lambdaMinPlus K) * Real.log (1 / ε)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hε_pos).mpr hε_le))
  refine ⟨⌈B⌉₊, (Nat.ceil_lt_add_one hB_nonneg).le, fun k hk ↦ ?_⟩
  exact acv_apdtr_complexity_linear_constrained m hL_f hf_conv hf_smooth hL_g hμ_g hg_sc hg_smooth
    K hb hlam hsol hy₀ hε_pos k ((Nat.le_ceil B).trans (Nat.cast_le.mpr hk))

end LinearConstrainedComplexity

/-! ### Non-surjective rank-1 non-vacuity witness on `(Fin 3 → Fin 2)` -/

section LinearConstrainedWitness

private noncomputable def lcWitnessF (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2 + (x 2) ^ 2 / 2

private noncomputable def lcWitnessGradF (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, 4 * x 1, x 2]

private noncomputable def lcWitnessG (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 / 2 + (x 2) ^ 2 - (4 * x 0 + 6 * x 1 + 3 * x 2)

private noncomputable def lcWitnessGradG (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * x 0 - 4, x 1 - 6, 2 * x 2 - 3]

private noncomputable def lcWitnessK :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }

private lemma lcWitness_quad_strongConvex {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : 1 / 2 ≤ a₀) (ha₁ : 1 / 2 ≤ a₁) (ha₂ : 1 / 2 ≤ a₂) :
    StrongConvexOn univ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
      a₀ * (x 0) ^ 2 + a₁ * (x 1) ^ 2 + a₂ * (x 2) ^ 2 -
        (b₀ * x 0 + b₁ * x 1 + b₂ * x 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hb' : b = 1 - a := by linarith
  have h0 : (a * x 0 + b * y 0) ^ 2 = a * x 0 ^ 2 + b * y 0 ^ 2 - a * b * (x 0 - y 0) ^ 2 := by
    rw [hb']; ring
  have h1 : (a * x 1 + b * y 1) ^ 2 = a * x 1 ^ 2 + b * y 1 ^ 2 - a * b * (x 1 - y 1) ^ 2 := by
    rw [hb']; ring
  have h2 : (a * x 2 + b * y 2) ^ 2 = a * x 2 ^ 2 + b * y 2 ^ 2 - a * b * (x 2 - y 2) ^ 2 := by
    rw [hb']; ring
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  have hlin : b₀ * (a * x 0 + b * y 0) + b₁ * (a * x 1 + b * y 1) + b₂ * (a * x 2 + b * y 2) =
      a * (b₀ * x 0 + b₁ * x 1 + b₂ * x 2) + b * (b₀ * y 0 + b₁ * y 1 + b₂ * y 2) := by ring
  nlinarith [mul_le_mul_of_nonneg_left ha₀ (mul_nonneg hab_nn (sq_nonneg (x 0 - y 0))),
    mul_le_mul_of_nonneg_left ha₁ (mul_nonneg hab_nn (sq_nonneg (x 1 - y 1))),
    mul_le_mul_of_nonneg_left ha₂ (mul_nonneg hab_nn (sq_nonneg (x 2 - y 2)))]

private lemma lcWitness_hasFDeriv_quad {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 3) ↦
        a₀ * (z 0) ^ 2 + a₁ * (z 1) ^ 2 + a₂ * (z 2) ^ 2 -
          (b₀ * z 0 + b₁ * z 1 + b₂ * z 2))
      (innerSL ℝ (WithLp.toLp 2 ![2 * a₀ * x 0 - b₀, 2 * a₁ * x 1 - b₁, 2 * a₂ * x 2 - b₂]))
      x := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ a₀ * (z 0) ^ 2)
      ((2 * a₀ * x 0) • p0) x := by
    refine (((p0.hasFDerivAt (x := x)).pow 2).const_mul a₀).congr_fderiv ?_
    ext v; simp [p0, smul_eq_mul]; ring
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ a₁ * (z 1) ^ 2)
      ((2 * a₁ * x 1) • p1) x := by
    refine (((p1.hasFDerivAt (x := x)).pow 2).const_mul a₁).congr_fderiv ?_
    ext v; simp [p1, smul_eq_mul]; ring
  have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ a₂ * (z 2) ^ 2)
      ((2 * a₂ * x 2) • p2) x := by
    refine (((p2.hasFDerivAt (x := x)).pow 2).const_mul a₂).congr_fderiv ?_
    ext v; simp [p2, smul_eq_mul]; ring
  have hdlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ b₀ * z 0 + b₁ * z 1 + b₂ * z 2)
      (b₀ • p0 + b₁ • p1 + b₂ • p2) x :=
    ((p0.hasFDerivAt.const_mul b₀).add (p1.hasFDerivAt.const_mul b₁)).add
      (p2.hasFDerivAt.const_mul b₂)
  refine (((hd0.add hd1).add hd2).sub hdlin).congr_fderiv ?_
  ext v
  simp [p0, p1, p2, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring

/-- **Non-vacuity witness for Corollary 4 (`Fin 3 → Fin 2` rank-1 `K`)**: there exist
anisotropic objectives `f, g` (`L_f = 4`, `μ_g = 1 ≤ L_g = 2`), a non-surjective rank-1 operator
`K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)` with `lambdaMinAdj K = 0` yet
`0 < lambdaMinPlus K`, right-hand side `b ∈ K.range`, nonzero primal-dual solution
`(x★, y★, z★)` with `y★ ∈ K.range`, and initial point `s₀` with `s₀.2.1 ∈ K.range` satisfying
all hypotheses of Corollary 4 with `Ψ_0 > 0` for all four methods. -/
theorem linear_constrained_finThree_finTwo_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (g : EuclideanSpace ℝ (Fin 3) → ℝ)
      (gradg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2))
      (L_f L_g μ_g : ℝ) (xStar zStar : EuclideanSpace ℝ (Fin 3)) (yStar : EuclideanSpace ℝ (Fin 2))
      (s₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)),
      0 < L_f ∧ μ_g ≤ L_g ∧ 0 < μ_g ∧
      b ∈ K.range ∧ s₀.2.1 ∈ K.range ∧
      lambdaMinAdj K = 0 ∧ 0 < lambdaMinPlus K ∧
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f gradf ∧
      StrongConvexOn univ μ_g g ∧ TauCeti.HasLipschitzGrad L_g g gradg ∧
      IsLinearConstrainedSolution gradf (fun x ↦ (g x : EReal)) K b xStar yStar zStar ∧
      ∀ m : SplittingMethod,
        let η_x := min (1 / Real.sqrt (L_f * μ_g))
          (Real.sqrt (lambdaMinPlus K / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))
        let η_y := 1 / (8 * ‖K‖ ^ 2 * η_x)
        let η_z := 1 / (8 * L_f * η_x)
        0 < lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar s₀.1 s₀.2.1 s₀.2.2 := by
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := lcWitnessK xStar
  have hb_mem : b ∈ lcWitnessK.range := ⟨xStar, rfl⟩
  have hyStar_mem : yStar ∈ lcWitnessK.range :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by ext i; fin_cases i <;> simp [lcWitnessK, yStar]⟩
  have hf_sc : StrongConvexOn univ 1 lcWitnessF := by
    have heq : lcWitnessF = fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 + (1 / 2 : ℝ) * (x 2) ^ 2 -
          (0 * x 0 + 0 * x 1 + 0 * x 2) := by
      ext x; simp [lcWitnessF]; ring
    rw [heq]; exact lcWitness_quad_strongConvex (by norm_num) (by norm_num) (by norm_num)
  have hf_smooth : TauCeti.HasLipschitzGrad 4 lcWitnessF lcWitnessGradF := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasFDerivAt lcWitnessF
          (innerSL ℝ (WithLp.toLp 2 ![2 * (1 / 2) * x 0 - 0, 2 * 2 * x 1 - 0,
            2 * (1 / 2) * x 2 - 0])) x :=
        (lcWitness_hasFDeriv_quad (a₀ := 1 / 2) (a₁ := 2) (a₂ := 1 / 2)
          (b₀ := 0) (b₁ := 0) (b₂ := 0) x).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by dsimp [lcWitnessF]; ring)
      refine hd.congr_fderiv ?_
      ext v
      simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, star_trivial, lcWitnessGradF, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow]
      simp only [lcWitnessGradF, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, Fin.sum_univ_three, Matrix.cons_val]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have hg_sc : StrongConvexOn univ 1 lcWitnessG := by
    have heq : lcWitnessG = fun x : EuclideanSpace ℝ (Fin 3) ↦
        1 * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 + 1 * (x 2) ^ 2 -
          (4 * x 0 + 6 * x 1 + 3 * x 2) := by
      ext x; simp [lcWitnessG]; ring
    rw [heq]; exact lcWitness_quad_strongConvex (by norm_num) (by norm_num) (by norm_num)
  have hg_smooth : TauCeti.HasLipschitzGrad 2 lcWitnessG lcWitnessGradG := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasFDerivAt lcWitnessG
          (innerSL ℝ (WithLp.toLp 2 ![2 * 1 * x 0 - 4, 2 * (1 / 2) * x 1 - 6,
            2 * 1 * x 2 - 3])) x :=
        (lcWitness_hasFDeriv_quad (a₀ := 1) (a₁ := 1 / 2) (a₂ := 1)
          (b₀ := 4) (b₁ := 6) (b₂ := 3) x).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by dsimp [lcWitnessG]; ring)
      refine hd.congr_fderiv ?_
      ext v
      simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, star_trivial, lcWitnessGradG, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow]
      simp only [lcWitnessGradG, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, Fin.sum_univ_three, Matrix.cons_val]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have hadj_val (u : EuclideanSpace ℝ (Fin 2)) :
      ContinuousLinearMap.adjoint lcWitnessK u = WithLp.toLp 2 ![u 0, u 0, 0] := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [lcWitnessK, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three]
    ring
  have hlamAdj_zero : lambdaMinAdj lcWitnessK = 0 := by
    refine le_antisymm ?_ (lambdaMinAdj_nonneg lcWitnessK)
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
      have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
      simp [e₁] at hi
    have hb : BddBelow
        {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
          r = ‖ContinuousLinearMap.adjoint lcWitnessK v‖ ^ 2 / ‖v‖ ^ 2} :=
      ⟨0, by rintro _ ⟨v, -, rfl⟩; positivity⟩
    have hle : lambdaMinAdj lcWitnessK ≤
        ‖ContinuousLinearMap.adjoint lcWitnessK e₁‖ ^ 2 / ‖e₁‖ ^ 2 :=
      csInf_le hb ⟨e₁, he₁_ne, rfl⟩
    have hadj_e₁ : ContinuousLinearMap.adjoint lcWitnessK e₁ = 0 := by
      rw [hadj_val]
      ext i; fin_cases i <;> simp [e₁]
    rwa [hadj_e₁, norm_zero, zero_pow two_ne_zero, zero_div] at hle
  have hK_ne : lcWitnessK ≠ 0 := ContinuousLinearMap.ext_iff.not.mpr (by
    push Not; refine ⟨xStar, fun h ↦ ?_⟩
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [lcWitnessK, xStar] at h0)
  have hlamPlus_pos : 0 < lambdaMinPlus lcWitnessK := lambdaMinPlus_pos_of_ne_zero hK_ne
  have hsol : IsLinearConstrainedSolution lcWitnessGradF (fun x ↦ (lcWitnessG x : EReal))
      lcWitnessK b xStar yStar xStar := by
    refine ⟨?_, hyStar_mem, rfl, rfl⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    rw [innerₗ_apply_apply, hadj_val]
    simp only [lcWitnessG, lcWitnessGradF, xStar, yStar,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.add_apply, star_trivial, Matrix.cons_val]
    nlinarith [sq_nonneg (x' 0 - 1), sq_nonneg (x' 1 - 1), sq_nonneg (x' 2 - 1)]
  refine ⟨lcWitnessF, lcWitnessGradF, lcWitnessG, lcWitnessGradG, lcWitnessK, b,
    4, 2, 1, xStar, xStar, yStar, (xStar, 0, xStar),
    by norm_num, by norm_num, by norm_num, hb_mem, Submodule.zero_mem _,
    hlamAdj_zero, hlamPlus_pos, strongConvexOn_zero.mp (hf_sc.mono zero_le_one), hf_smooth,
    hg_sc, hg_smooth, hsol, ?_⟩
  intro m η_x η_y η_z
  have hKn : 0 < ‖lcWitnessK‖ := norm_pos_iff.mpr hK_ne
  have hη_x : 0 < η_x := lt_min (by positivity) (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (by positivity))
  have hη_y : 0 < η_y := by positivity
  have hy_norm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - yStar‖ ^ 2 = 1 := by
    simp [yStar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hDf0 : bregmanDivergence lcWitnessF xStar xStar = 0 := by
    rw [bregmanDivergence_eq_inner (hf_smooth.hasFDerivAt xStar) xStar, sub_self, sub_self,
      inner_zero_right, sub_zero]
  dsimp only
  simp only [lyapunovPsi_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add, hDf0, add_zero, map_zero, inner_zero_right, hy_norm, mul_one]
  positivity

end LinearConstrainedWitness

end Papers.arxiv_2605_26985
