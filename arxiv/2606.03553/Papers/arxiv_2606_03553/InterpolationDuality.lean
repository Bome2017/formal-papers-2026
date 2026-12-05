module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2606_03553.Subgradient

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum $\ell_1$-Norm Interpolation and Lagrange Duality (`arXiv:2606.03553v1`)

This module formalizes the primal minimum-$\ell_1$-norm interpolation problem
$\min_{X\alpha = X\beta} \|\beta\|_1$, its explicit Lagrangian and Lagrange dual derivation via
the Fenchel conjugate `TauCeti.fenchelConjugate` of `l1VecNorm`, weak and strong duality,
unconditional primal and dual attainment, the Karush--Kuhn--Tucker optimality biconditionals,
and a genuine-carrier counterexample demonstrating that primal feasibility
$X\widehat{\beta} = X\alpha$ cannot be omitted from KKT sufficiency.

## Main declarations

* `IsMinL1Interpolator`, `isMinL1Interpolator_def`, `isMinL1Interpolator_iff_isMinOn`:
  primal optimality predicate for $\min_{X\alpha = X\beta} \|\beta\|_1$.
* `IsDualOpt`, `isDualOpt_def`, `isDualOpt_iff_isMaxOn`:
  dual optimality predicate for $\max_{\|X^\top \nu\|_\infty \le 1} \nu^\top X\alpha$.
* `l1InterpLagrangian`, `l1InterpDualFun`, `l1InterpDualFun_eq_sub_fenchelConjugate`,
  `l1InterpDualFun_eq_ite`, `iSup_l1InterpDualFun_eq`,
  `zero_mem_subdiff_l1InterpLagrangian_iff`, `isMinOn_l1InterpLagrangian_iff`:
  Lagrangian $L(\beta, \nu)$, Lagrange dual function $g(\nu)$ via `TauCeti.fenchelConjugate`,
  implicit dual constraint $\|X^\top \nu\|_\infty \le 1$, and Lagrangian stationarity.
* `weak_duality_l1Interpolator`, `exists_isMinL1Interpolator`, `strong_duality_l1Interpolator`,
  `sInf_l1Interpolator_eq_sSup_dual`, `dotProduct_mulVec_eq_of_isDualOpt`:
  weak duality, primal-dual attainment, and unconditional equality of primal minimum and dual
  maximum values.
* `isMinL1Interpolator_and_isDualOpt_of_subdiff`, `isMinL1Interpolator_and_isDualOpt_iff`,
  `isMinL1Interpolator_and_isDualOpt_iff_subdifferential`,
  `isMinL1Interpolator_and_isDualOpt_iff_of_feas`,
  `app_lemma_dual_prob_converse_counterexample`:
  repaired KKT optimality biconditionals and full-row-rank counterexample to unguarded KKT
  sufficiency.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`):
* Appendix B.4 Lemma 1 (L1020--1074):
  `IsMinL1Interpolator`, `IsDualOpt`, `l1InterpLagrangian`, `l1InterpDualFun`,
  `l1InterpDualFun_eq_sub_fenchelConjugate`, `l1InterpDualFun_eq_ite`, `iSup_l1InterpDualFun_eq`,
  `zero_mem_subdiff_l1InterpLagrangian_iff`, `weak_duality_l1Interpolator`,
  `exists_isMinL1Interpolator`, `strong_duality_l1Interpolator`,
  `sInf_l1Interpolator_eq_sSup_dual`, `isMinL1Interpolator_and_isDualOpt_iff`,
  `isMinL1Interpolator_and_isDualOpt_iff_subdifferential`,
  `isMinL1Interpolator_and_isDualOpt_iff_of_feas`.

## Formalization notes

See `README.md#formalization-notes`:
* Appendix B.4 Lemma 1 (L1025): for unconstrained pairs
  $(\widehat{\beta}, \hat{\nu})$, the subgradient inclusion
  $X^\top \hat{\nu} \in \partial \|\widehat{\beta}\|_1$ alone does not imply primal optimality of
  $\widehat{\beta}$ without primal feasibility $X\widehat{\beta} = X\alpha$, even when
  $1 \le n < d$, $X$ has full row rank, $\|\alpha\|_2 = 1$, $X\alpha \ne 0$,
  $\widehat{\beta} \ne 0$, $\hat{\nu} \ne 0$, and $\hat{\nu}$ is dual optimal
  (`app_lemma_dual_prob_converse_counterexample`). Including $X\widehat{\beta} = X\alpha$ yields
  the exact biconditional (`isMinL1Interpolator_and_isDualOpt_iff`,
  `isMinL1Interpolator_and_isDualOpt_iff_of_feas`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03553

/-! ### 1. Primal-dual predicates, Lagrangian, and Fenchel conjugate dual derivation -/

/-- Predicate asserting that `βHat` is a minimum $\ell_1$-norm interpolator of `X *ᵥ α`:
`X *ᵥ βHat = X *ᵥ α` and `l1VecNorm βHat ≤ l1VecNorm β` for every `β` with `X *ᵥ β = X *ᵥ α`. -/
def IsMinL1Interpolator {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) : Prop :=
  X *ᵥ βHat = X *ᵥ α ∧ ∀ β : Fin d → ℝ, X *ᵥ β = X *ᵥ α → l1VecNorm βHat ≤ l1VecNorm β

/-- Definitional equality for `IsMinL1Interpolator`. -/
lemma isMinL1Interpolator_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) :
    IsMinL1Interpolator X α βHat ↔
      X *ᵥ βHat = X *ᵥ α ∧ ∀ β : Fin d → ℝ, X *ᵥ β = X *ᵥ α → l1VecNorm βHat ≤ l1VecNorm β :=
  Iff.rfl

/-- Characterization of `IsMinL1Interpolator` via `IsMinOn`. -/
@[simp, grind =]
lemma isMinL1Interpolator_iff_isMinOn {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) :
    IsMinL1Interpolator X α βHat ↔
      X *ᵥ βHat = X *ᵥ α ∧ IsMinOn l1VecNorm {β | X *ᵥ β = X *ᵥ α} βHat := by
  simp [IsMinL1Interpolator, isMinOn_iff]

/-- Predicate asserting that `νHat` solves the dual problem
$\max_{\|X^\top \nu\|_\infty \le 1} \nu^\top X\alpha$. -/
def IsDualOpt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (νHat : Fin n → ℝ) : Prop :=
  lInfVecNorm (Xᵀ *ᵥ νHat) ≤ 1 ∧
    ∀ ν : Fin n → ℝ, lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1 → ν ⬝ᵥ (X *ᵥ α) ≤ νHat ⬝ᵥ (X *ᵥ α)

/-- Definitional equality for `IsDualOpt`. -/
lemma isDualOpt_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (νHat : Fin n → ℝ) :
    IsDualOpt X α νHat ↔
      lInfVecNorm (Xᵀ *ᵥ νHat) ≤ 1 ∧
        ∀ ν : Fin n → ℝ, lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1 → ν ⬝ᵥ (X *ᵥ α) ≤ νHat ⬝ᵥ (X *ᵥ α) :=
  Iff.rfl

/-- Characterization of `IsDualOpt` via `IsMaxOn`. -/
@[simp, grind =]
lemma isDualOpt_iff_isMaxOn {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (νHat : Fin n → ℝ) :
    IsDualOpt X α νHat ↔
      lInfVecNorm (Xᵀ *ᵥ νHat) ≤ 1 ∧
        IsMaxOn (fun ν ↦ ν ⬝ᵥ (X *ᵥ α)) {ν | lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1} νHat := by
  simp [IsDualOpt, isMaxOn_iff]

/-- Lagrangian $L(\beta, \nu) = \|\beta\|_1 + \nu^\top (X\alpha - X\beta)$ of the minimum
$\ell_1$-norm interpolation problem. -/
def l1InterpLagrangian {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α β : Fin d → ℝ)
    (ν : Fin n → ℝ) : ℝ :=
  l1VecNorm β + ν ⬝ᵥ (X *ᵥ α - X *ᵥ β)

/-- Definitional equality for `l1InterpLagrangian`. -/
lemma l1InterpLagrangian_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α β : Fin d → ℝ)
    (ν : Fin n → ℝ) :
    l1InterpLagrangian X α β ν = l1VecNorm β + ν ⬝ᵥ (X *ᵥ α - X *ᵥ β) := rfl

/-- Extended-real Lagrange dual function $g(\nu) = \inf_{\beta \in \mathbb{R}^d} L(\beta, \nu)$ of
the minimum $\ell_1$-norm interpolation problem. -/
def l1InterpDualFun {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (ν : Fin n → ℝ) : EReal :=
  ⨅ β : Fin d → ℝ, (l1InterpLagrangian X α β ν : EReal)

/-- Definitional equality for `l1InterpDualFun`. -/
lemma l1InterpDualFun_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (ν : Fin n → ℝ) :
    l1InterpDualFun X α ν = ⨅ β : Fin d → ℝ, (l1InterpLagrangian X α β ν : EReal) := rfl

private lemma ereal_coe_sub_coe_sub (c : ℝ) (x : EReal) :
    (c : EReal) - ((c : EReal) - x) = x := by
  induction x using EReal.rec with
  | bot => simp
  | coe r => rw [← EReal.coe_sub, ← EReal.coe_sub]; simp
  | top => simp

private lemma ereal_iInf_coe_sub {ι : Sort*} (c : ℝ) (g : ι → EReal) :
    (⨅ i, ((c : EReal) - g i)) = (c : EReal) - (⨆ i, g i) := by
  set m : EReal := ⨅ i, ((c : EReal) - g i)
  refine le_antisymm ?_ (le_iInf fun i ↦ EReal.coe_sub_le_comm.mp ?_)
  · conv_lhs => rw [← ereal_coe_sub_coe_sub c m]
    rw [EReal.coe_sub_le_comm, ereal_coe_sub_coe_sub]
    refine iSup_le fun i ↦ ?_
    conv_lhs => rw [← ereal_coe_sub_coe_sub c (g i)]
    rw [EReal.coe_sub_le_comm, ereal_coe_sub_coe_sub]
    exact iInf_le (fun j ↦ (c : EReal) - g j) i
  · rw [ereal_coe_sub_coe_sub]
    exact le_iSup g i

/-- Identification of the Lagrange dual function `l1InterpDualFun` with
$\nu^\top X\alpha - \|\cdot\|_1^*(X^\top \nu)$ via `TauCeti.fenchelConjugate`. -/
theorem l1InterpDualFun_eq_sub_fenchelConjugate {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (ν : Fin n → ℝ) :
    l1InterpDualFun X α ν =
      ((ν ⬝ᵥ (X *ᵥ α) : ℝ) : EReal) -
        TauCeti.fenchelConjugate (dotPairing d) (fun β ↦ (l1VecNorm β : EReal)) (Xᵀ *ᵥ ν) := by
  rw [l1InterpDualFun_def, TauCeti.fenchelConjugate_apply]
  have hterm : ∀ β : Fin d → ℝ,
      (l1InterpLagrangian X α β ν : EReal) =
        ((ν ⬝ᵥ (X *ᵥ α) : ℝ) : EReal) -
          ((dotPairing d β (Xᵀ *ᵥ ν) : EReal) - (l1VecNorm β : EReal)) := fun β ↦ by
    rw [l1InterpLagrangian_def, dotPairing_apply, dotProduct_sub, Matrix.dotProduct_mulVec ν X β,
      ← Matrix.mulVec_transpose, dotProduct_comm (Xᵀ *ᵥ ν) β, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; ring
  simp_rw [hterm]
  exact ereal_iInf_coe_sub _ _

/-- Explicit piecewise formula for `l1InterpDualFun`: equal to $\nu^\top X\alpha$ when
$\|X^\top \nu\|_\infty \le 1$ and $\bot$ otherwise. -/
theorem l1InterpDualFun_eq_ite {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (ν : Fin n → ℝ) :
    l1InterpDualFun X α ν =
      if lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1 then ((ν ⬝ᵥ (X *ᵥ α) : ℝ) : EReal) else ⊥ := by
  rw [l1InterpDualFun_eq_sub_fenchelConjugate, fenchelConjugate_l1VecNorm_eq]
  split_ifs <;> simp

/-- Equivalence between maximizing the unconstrained Lagrange dual function `l1InterpDualFun` and
maximizing $\nu^\top X\alpha$ subject to $\|X^\top \nu\|_\infty \le 1$. -/
theorem iSup_l1InterpDualFun_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) :
    ⨆ ν : Fin n → ℝ, l1InterpDualFun X α ν =
      ⨆ (ν : Fin n → ℝ) (_ : lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1), ((ν ⬝ᵥ (X *ᵥ α) : ℝ) : EReal) := by
  refine iSup_congr fun ν ↦ ?_
  rw [l1InterpDualFun_eq_ite]
  split_ifs with h <;> simp [h]

/-- Zero belongs to the primal subdifferential of `β ↦ l1InterpLagrangian X α β ν` at `βHat` if
and only if `Xᵀ *ᵥ ν ∈ l1Subdiff βHat`. -/
theorem zero_mem_subdiff_l1InterpLagrangian_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) (ν : Fin n → ℝ) :
    (0 : Fin d → ℝ) ∈ subdiff (fun β ↦ l1InterpLagrangian X α β ν) βHat ↔
      Xᵀ *ᵥ ν ∈ l1Subdiff βHat := by
  rw [← subdiff_l1VecNorm_eq, mem_subdiff_iff, mem_subdiff_iff]
  have htr : ∀ β : Fin d → ℝ, ν ⬝ᵥ (X *ᵥ β) = (Xᵀ *ᵥ ν) ⬝ᵥ β := fun β ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine forall_congr' fun β' ↦ ?_
  have hdot : ν ⬝ᵥ (X *ᵥ α - X *ᵥ β') - ν ⬝ᵥ (X *ᵥ α - X *ᵥ βHat) =
      -((Xᵀ *ᵥ ν) ⬝ᵥ (β' - βHat)) := by
    rw [dotProduct_sub, dotProduct_sub, htr β', htr βHat, dotProduct_sub]; ring
  simp only [l1InterpLagrangian_def, zero_dotProduct, add_zero, ge_iff_le]
  constructor <;> intro h <;> linarith

/-- Global primal optimality of `βHat` for `β ↦ l1InterpLagrangian X α β ν` is equivalent to
`Xᵀ *ᵥ ν ∈ l1Subdiff βHat`. -/
theorem isMinOn_l1InterpLagrangian_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) (ν : Fin n → ℝ) :
    IsMinOn (fun β ↦ l1InterpLagrangian X α β ν) Set.univ βHat ↔
      Xᵀ *ᵥ ν ∈ l1Subdiff βHat :=
  (zero_mem_subdiff_iff_isMinOn _ _).symm.trans
    (zero_mem_subdiff_l1InterpLagrangian_iff X α βHat ν)

/-! ### 2. Weak duality, primal-dual attainment, and strong duality -/

/-- **Weak duality for minimum $\ell_1$-norm interpolation.** For any primal feasible `β`
(`X *ᵥ β = X *ᵥ α`) and dual feasible `ν` (`lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1`),
`ν ⬝ᵥ (X *ᵥ α) ≤ l1VecNorm β`. -/
theorem weak_duality_l1Interpolator {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α β : Fin d → ℝ) (ν : Fin n → ℝ)
    (hfeas : X *ᵥ β = X *ᵥ α) (hdual : lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1) :
    ν ⬝ᵥ (X *ᵥ α) ≤ l1VecNorm β := by
  rw [← hfeas, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  calc
    (Xᵀ *ᵥ ν) ⬝ᵥ β ≤ lInfVecNorm (Xᵀ *ᵥ ν) * l1VecNorm β :=
      dotProduct_le_lInfVecNorm_mul_l1VecNorm _ _
    _ ≤ 1 * l1VecNorm β := mul_le_mul_of_nonneg_right hdual (l1VecNorm_nonneg β)
    _ = l1VecNorm β := one_mul _

/-- **KKT sufficiency under primal feasibility.** If `X *ᵥ βHat = X *ᵥ α` and
`Xᵀ *ᵥ νHat ∈ l1Subdiff βHat`, then `βHat` is primal optimal (`IsMinL1Interpolator X α βHat`),
`νHat` is dual optimal (`IsDualOpt X α νHat`), and strong duality holds
(`νHat ⬝ᵥ (X *ᵥ α) = l1VecNorm βHat`). -/
theorem isMinL1Interpolator_and_isDualOpt_of_subdiff {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (α βHat : Fin d → ℝ) (νHat : Fin n → ℝ)
    (hfeas : X *ᵥ βHat = X *ᵥ α) (hkkt : Xᵀ *ᵥ νHat ∈ l1Subdiff βHat) :
    IsMinL1Interpolator X α βHat ∧ IsDualOpt X α νHat ∧
      νHat ⬝ᵥ (X *ᵥ α) = l1VecNorm βHat := by
  obtain ⟨hnorm, hdot⟩ := (mem_l1Subdiff_iff_dotProduct_eq βHat (Xᵀ *ᵥ νHat)).mp hkkt
  have hgap : νHat ⬝ᵥ (X *ᵥ α) = l1VecNorm βHat := by
    rw [← hfeas, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdot]
  refine ⟨⟨hfeas, fun β hβ ↦ hgap ▸ weak_duality_l1Interpolator X α β νHat hβ hnorm⟩,
    ⟨hnorm, fun ν hν ↦ hgap.symm ▸ weak_duality_l1Interpolator X α βHat ν hfeas hν⟩, hgap⟩

private lemma continuous_l1VecNorm {m : ℕ} : Continuous (l1VecNorm (m := m)) :=
  (continuous_norm.comp (PiLp.continuous_toLp 1 (fun _ : Fin m ↦ ℝ))).congr
    (fun v ↦ (l1VecNorm_eq_norm_toLp v).symm)

private lemma hahn_banach_fin_closed_point {m : ℕ} (K : Set (Fin m → ℝ))
    (hconv : Convex ℝ K) (hclosed : IsClosed K) {x : Fin m → ℝ} (hx : x ∉ K) :
    ∃ (h : Fin m → ℝ) (c : ℝ), (∀ w ∈ K, w ⬝ᵥ h < c) ∧ c < x ⬝ᵥ h := by
  obtain ⟨f, c, hK, hfx⟩ := geometric_hahn_banach_closed_point hconv hclosed hx
  let h : Fin m → ℝ := fun j ↦ f (Pi.single j 1)
  have hf_eq : ∀ v : Fin m → ℝ, f v = v ⬝ᵥ h := fun v ↦ by
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [h, dotProduct, smul_eq_mul]
  exact ⟨h, c, fun w hw ↦ hf_eq w ▸ hK w hw, hf_eq x ▸ hfx⟩

/-- Unconditional existence of a minimum $\ell_1$-norm interpolator `IsMinL1Interpolator` for any
matrix `X : Matrix (Fin n) (Fin d) ℝ` and target vector `α : Fin d → ℝ`. -/
theorem exists_isMinL1Interpolator {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) :
    ∃ βHat : Fin d → ℝ, IsMinL1Interpolator X α βHat := by
  let F : Set (Fin d → ℝ) := {β | X *ᵥ β = X *ᵥ α ∧ l1VecNorm β ≤ l1VecNorm α}
  have hF_ne : F.Nonempty := ⟨α, rfl, le_rfl⟩
  have hF_closed : IsClosed F :=
    IsClosed.inter
      (isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_id) continuous_const)
      (isClosed_le continuous_l1VecNorm continuous_const)
  have hF_sub : F ⊆ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-l1VecNorm α) (l1VecNorm α) := by
    intro β hβ j _
    exact abs_le.mp (le_trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (β i))
      (Finset.mem_univ j)) hβ.2)
  have hF_comp : IsCompact F :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  obtain ⟨βHat, hβHat_mem, hβHat_min⟩ :=
    hF_comp.exists_isMinOn hF_ne continuous_l1VecNorm.continuousOn
  refine ⟨βHat, hβHat_mem.1, fun β hβ ↦ ?_⟩
  by_cases hle : l1VecNorm β ≤ l1VecNorm α
  · exact hβHat_min ⟨hβ, hle⟩
  · exact le_trans hβHat_mem.2 (le_of_not_ge hle)

/-- **Strong duality and dual attainment.** For any matrix `X : Matrix (Fin n) (Fin d) ℝ`, vector
`α : Fin d → ℝ`, and minimum $\ell_1$-norm interpolator `βHat`, there exists a dual optimizer
`νHat` with `IsDualOpt X α νHat` and `νHat ⬝ᵥ (X *ᵥ α) = l1VecNorm βHat`. -/
theorem strong_duality_l1Interpolator {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) (hmin : IsMinL1Interpolator X α βHat) :
    ∃ νHat : Fin n → ℝ, IsDualOpt X α νHat ∧ νHat ⬝ᵥ (X *ᵥ α) = l1VecNorm βHat := by
  set pStar : ℝ := l1VecNorm βHat
  rcases eq_or_lt_of_le (l1VecNorm_nonneg βHat) with hp0 | hp_pos
  · have hβ0 : βHat = 0 := by
      ext j
      rw [Pi.zero_apply, ← abs_eq_zero]
      exact le_antisymm
        (le_trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (βHat i))
          (Finset.mem_univ j)) hp0.symm.le) (abs_nonneg _)
    have hXα0 : X *ᵥ α = 0 := by rw [← hmin.1, hβ0, Matrix.mulVec_zero]
    refine ⟨0, ⟨?_, fun ν _ ↦ ?_⟩, ?_⟩
    · rw [lInfVecNorm_le_iff zero_le_one]; simp
    · rw [hXα0, dotProduct_zero, dotProduct_zero]
    · dsimp only [pStar]; rw [hXα0, dotProduct_zero, ← hp0]
  · let B1 : Set (Fin d → ℝ) := {β | l1VecNorm β ≤ 1}
    have hB1_closed : IsClosed B1 := isClosed_le continuous_l1VecNorm continuous_const
    have hB1_sub : B1 ⊆ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1 := by
      intro β hβ j _
      exact abs_le.mp (le_trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (β i))
        (Finset.mem_univ j)) hβ)
    have hB1_comp : IsCompact B1 :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hB1_closed hB1_sub
    have hB1_conv : Convex ℝ B1 := by simpa [B1] using convexOn_l1VecNorm.convex_le 1
    let mulX : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin X
    have hmulX_cont : Continuous mulX := Continuous.matrix_mulVec continuous_const continuous_id
    let K : Set (Fin n → ℝ) := mulX '' B1
    have hK_comp : IsCompact K := hB1_comp.image hmulX_cont
    have hK_conv : Convex ℝ K := hB1_conv.linear_image mulX
    have hseq_sep : ∀ m : ℕ, ∃ ν : Fin n → ℝ,
        lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1 ∧ pStar / (1 + ((m : ℝ) + 1)⁻¹) < ν ⬝ᵥ (X *ᵥ α) := by
      intro m
      set eps : ℝ := ((m : ℝ) + 1)⁻¹
      have heps_pos : 0 < eps := inv_pos.mpr (by positivity)
      set scale : ℝ := (1 + eps) / pStar
      have hscale_pos : 0 < scale := div_pos (by linarith) hp_pos
      let ym : Fin n → ℝ := scale • (X *ᵥ α)
      have hym_not_mem : ym ∉ K := by
        rintro ⟨β, hβ_ball, hβ_eq⟩
        have hβ_feas : X *ᵥ (scale⁻¹ • β) = X *ᵥ α := by
          change mulX (scale⁻¹ • β) = X *ᵥ α
          rw [map_smul, hβ_eq, smul_smul, inv_mul_cancel₀ hscale_pos.ne', one_smul]
        have hl1_smul : l1VecNorm (scale⁻¹ • β) = scale⁻¹ * l1VecNorm β := by
          simp only [l1VecNorm_def, Pi.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hscale_pos), ← Finset.mul_sum]
        have hle_min := hmin.2 _ hβ_feas
        rw [hl1_smul] at hle_min
        have hle1 : scale⁻¹ * l1VecNorm β ≤ scale⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hβ_ball (inv_pos.mpr hscale_pos).le
        have hlt_pStar : scale⁻¹ < pStar := by
          rw [inv_div]
          exact (div_lt_iff₀ (by linarith : 0 < 1 + eps)).mpr (by nlinarith)
        linarith
      obtain ⟨um, cm, hK_lt, hcm_lt⟩ :=
        hahn_banach_fin_closed_point K hK_conv hK_comp.isClosed hym_not_mem
      have h0K : (0 : Fin n → ℝ) ∈ K := ⟨0, by simp [B1], map_zero mulX⟩
      have hcm_pos : 0 < cm := by simpa using hK_lt 0 h0K
      let νm : Fin n → ℝ := cm⁻¹ • um
      refine ⟨νm, ?_, ?_⟩
      · rw [lInfVecNorm_le_iff zero_le_one]; intro j
        have hcol : ∀ u : Fin n → ℝ, mulX (Pi.single j 1) ⬝ᵥ u = (Xᵀ *ᵥ u) j := fun u ↦ by
          rw [dotProduct_comm, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, dotProduct_single, mul_one]
        have hepK : mulX (Pi.single j (1 : ℝ)) ∈ K := ⟨Pi.single j 1, by simp [B1], rfl⟩
        have henK : mulX (-Pi.single j (1 : ℝ)) ∈ K := ⟨-Pi.single j 1, by simp [B1], rfl⟩
        have hpos_j : (Xᵀ *ᵥ νm) j < 1 := by
          rw [← hcol νm, dotProduct_smul, smul_eq_mul]
          exact (inv_mul_lt_one₀ hcm_pos).mpr (hK_lt _ hepK)
        have hneg_j : -((Xᵀ *ᵥ νm) j) < 1 := by
          rw [← hcol νm, dotProduct_smul, smul_eq_mul,
            show -(cm⁻¹ * (mulX (Pi.single j 1) ⬝ᵥ um)) = cm⁻¹ * (mulX (-Pi.single j 1) ⬝ᵥ um) by
              rw [map_neg, neg_dotProduct]; ring]
          exact (inv_mul_lt_one₀ hcm_pos).mpr (hK_lt _ henK)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h1 : 1 < ((1 + eps) / pStar) * (νm ⬝ᵥ (X *ᵥ α)) := by
          have hdot3 : ym ⬝ᵥ νm = cm⁻¹ * (ym ⬝ᵥ um) := by simp [νm, dotProduct_smul, smul_eq_mul]
          have hdot4 : ym ⬝ᵥ νm = ((1 + eps) / pStar) * (νm ⬝ᵥ (X *ᵥ α)) := by
            simp [ym, scale, dotProduct_smul, smul_eq_mul, dotProduct_comm]
          exact hdot4 ▸ hdot3 ▸ (one_lt_inv_mul₀ hcm_pos).mpr hcm_lt
        have h1pos : 0 < 1 + eps := by linarith
        have h1' : (pStar / (1 + eps)) * (((1 + eps) / pStar) * (νm ⬝ᵥ (X *ᵥ α))) =
            νm ⬝ᵥ (X *ᵥ α) := by
          field_simp [hp_pos.ne', h1pos.ne']; exact mul_div_cancel_left₀ _ hp_pos.ne'
        have hlt2 := mul_lt_mul_of_pos_left h1 (div_pos hp_pos h1pos)
        rwa [mul_one, h1'] at hlt2
    choose νraw hνraw_norm hνraw_dot using hseq_sep
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      LinearMap.range (Matrix.toEuclideanLin X)
    let projW := W.starProjection
    let νproj : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ projW (WithLp.toLp 2 (νraw m))
    have hproj_trans : ∀ m : ℕ, Xᵀ *ᵥ (νproj m).ofLp = Xᵀ *ᵥ νraw m := by
      intro m; ext j
      have horth := Submodule.sub_starProjection_mem_orthogonal
        (K := W) (WithLp.toLp 2 (νraw m))
      have hcol_mem : Matrix.toEuclideanLin X (WithLp.toLp 2 (Pi.single j (1 : ℝ))) ∈ W :=
        LinearMap.mem_range_self _ _
      have hinner0 :
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _
            (Matrix.toEuclideanLin X (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
            (WithLp.toLp 2 (νraw m) - νproj m) = 0 :=
        (Submodule.mem_orthogonal W _).mp horth _ hcol_mem
      have hinner_eq :
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _
            (Matrix.toEuclideanLin X (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
            (WithLp.toLp 2 (νraw m) - νproj m) =
            (Xᵀ *ᵥ νraw m) j - (Xᵀ *ᵥ (νproj m).ofLp) j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change (WithLp.toLp 2 (νraw m) - νproj m).ofLp ⬝ᵥ (X *ᵥ Pi.single j (1 : ℝ)) =
          (Xᵀ *ᵥ νraw m) j - (Xᵀ *ᵥ (νproj m).ofLp) j
        simp only [WithLp.ofLp_sub, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Pi.sub_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
          (fun hk ↦ absurd (Finset.mem_univ j) hk)]
        simp only [Pi.single_eq_same, mul_one]; ring
      linarith [hinner0, hinner_eq]
    let T : W →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun w ↦ Xᵀ *ᵥ (w : EuclideanSpace ℝ (Fin n)).ofLp
        map_add' := fun w₁ w₂ ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun r w ↦ by simp [Matrix.mulVec_smul] }
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨w, hw_mem⟩ hw0
      ext1; change w = 0
      rcases hw_mem with ⟨β, rfl⟩
      have hnorm0 : ‖Matrix.toEuclideanLin X β‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        change (X *ᵥ β.ofLp) ⬝ᵥ (X *ᵥ β.ofLp) = 0
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hTw : Xᵀ *ᵥ (X *ᵥ β.ofLp) = 0 := hw0
        rw [hTw, zero_dotProduct]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    let eT := LinearEquiv.ofInjective T hT_inj
    let C_bound : ℝ := ‖eT.symm.toContinuousLinearMap‖
    have hproj_bdd : ∀ m : ℕ, ‖νproj m‖ ≤ C_bound * 1 := by
      intro m
      let w : W := ⟨νproj m, Submodule.starProjection_apply_mem W (WithLp.toLp 2 (νraw m))⟩
      have hw_norm : ‖νproj m‖ = ‖w‖ := rfl
      rw [hw_norm]
      have he_eq : w = eT.symm ⟨T w, LinearMap.mem_range_self T w⟩ := (eT.symm_apply_apply w).symm
      conv_lhs => rw [he_eq]
      have hop := eT.symm.toContinuousLinearMap.le_opNorm ⟨T w, LinearMap.mem_range_self T w⟩
      have hnorm_Tw : ‖(⟨T w, LinearMap.mem_range_self T w⟩ : LinearMap.range T)‖ ≤ 1 := by
        change ‖T w‖ ≤ 1
        have hTw' : T w = Xᵀ *ᵥ νraw m := hproj_trans m
        rw [hTw']
        simpa [lInfVecNorm_def, PiLp.norm_toLp] using hνraw_norm m
      exact hop.trans
        (mul_le_mul_of_nonneg_left hnorm_Tw
          (ContinuousLinearMap.opNorm_nonneg eT.symm.toContinuousLinearMap))
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      {w | lInfVecNorm (Xᵀ *ᵥ w.ofLp) ≤ 1 ∧ ‖w‖ ≤ C_bound}
    have hS_closed : IsClosed S := by
      have hcont1 : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ Xᵀ *ᵥ w.ofLp) :=
        (Continuous.matrix_mulVec continuous_const continuous_id).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
      have hS_eq : S = {w | lInfVecNorm (Xᵀ *ᵥ w.ofLp) ≤ 1} ∩ {w | ‖w‖ ≤ C_bound} := rfl
      rw [hS_eq]
      refine IsClosed.inter ?_ (isClosed_le continuous_norm continuous_const)
      simp_rw [lInfVecNorm_le_iff zero_le_one, Set.ofPred_forall]
      exact isClosed_iInter fun j ↦
        isClosed_le ((continuous_apply j).comp hcont1).abs continuous_const
    have hS_bdd : Bornology.IsBounded S :=
      isBounded_iff_forall_norm_le.mpr ⟨C_bound, fun _ hw ↦ hw.2⟩
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hνproj_mem : ∀ m : ℕ, νproj m ∈ S := fun m ↦
      ⟨by rw [hproj_trans m]; exact hνraw_norm m, by simpa using hproj_bdd m⟩
    obtain ⟨wHat, hwHat_mem, φ, hφ_mono, hφ_lim⟩ :=
      hS_comp.tendsto_subseq hνproj_mem
    let νHat : Fin n → ℝ := wHat.ofLp
    have hνHat_dot_ge : pStar ≤ νHat ⬝ᵥ (X *ᵥ α) := by
      have hlim_lhs : Filter.Tendsto (fun m : ℕ ↦ (νproj (φ m)).ofLp ⬝ᵥ (X *ᵥ α))
          Filter.atTop (nhds (νHat ⬝ᵥ (X *ᵥ α))) := by
        have hcont_dot : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp ⬝ᵥ (X *ᵥ α)) := by
          have hinner_eq : (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp ⬝ᵥ (X *ᵥ α)) =
              fun w ↦ @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 (X *ᵥ α)) w := by
            ext w; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rw [hinner_eq]
          exact continuous_const.inner continuous_id
        exact (hcont_dot.tendsto wHat).comp hφ_lim
      have hlim_rhs : Filter.Tendsto (fun m : ℕ ↦ pStar / (1 + (((φ m : ℕ) : ℝ) + 1)⁻¹))
          Filter.atTop (nhds pStar) := by
        have hcast : Filter.Tendsto (fun m : ℕ ↦ ((φ m : ℕ) : ℝ))
            Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
        have hinv : Filter.Tendsto (fun m : ℕ ↦ (((φ m : ℕ) : ℝ) + 1)⁻¹)
            Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (hcast.atTop_add tendsto_const_nhds)
        have hdiv : Filter.Tendsto (fun m : ℕ ↦ pStar / (1 + (((φ m : ℕ) : ℝ) + 1)⁻¹))
            Filter.atTop (nhds (pStar / (1 + 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by norm_num)
        simpa using hdiv
      refine le_of_tendsto_of_tendsto hlim_rhs hlim_lhs (Filter.Eventually.of_forall fun m ↦ ?_)
      have hdot_eq : (νproj (φ m)).ofLp ⬝ᵥ (X *ᵥ α) = νraw (φ m) ⬝ᵥ (X *ᵥ α) := by
        calc
          (νproj (φ m)).ofLp ⬝ᵥ (X *ᵥ α)
              = (νproj (φ m)).ofLp ⬝ᵥ (X *ᵥ βHat) := by rw [hmin.1]
          _ = (Xᵀ *ᵥ (νproj (φ m)).ofLp) ⬝ᵥ βHat := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = (Xᵀ *ᵥ νraw (φ m)) ⬝ᵥ βHat := by rw [hproj_trans (φ m)]
          _ = νraw (φ m) ⬝ᵥ (X *ᵥ βHat) := by
              rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
          _ = νraw (φ m) ⬝ᵥ (X *ᵥ α) := by rw [hmin.1]
      change pStar / (1 + (((φ m : ℕ) : ℝ) + 1)⁻¹) ≤ (νproj (φ m)).ofLp ⬝ᵥ (X *ᵥ α)
      rw [hdot_eq]
      exact (hνraw_dot (φ m)).le
    have hνHat_dot_eq : νHat ⬝ᵥ (X *ᵥ α) = pStar :=
      le_antisymm (weak_duality_l1Interpolator X α βHat νHat hmin.1 hwHat_mem.1) hνHat_dot_ge
    exact ⟨νHat, ⟨hwHat_mem.1, fun ν hν ↦
      hνHat_dot_eq.symm ▸ weak_duality_l1Interpolator X α βHat ν hmin.1 hν⟩, hνHat_dot_eq⟩

/-- **Exact primal-minimum equals dual-maximum value equality.** For every matrix
`X : Matrix (Fin n) (Fin d) ℝ` and target vector `α : Fin d → ℝ`,
$\min_{X\beta = X\alpha} \|\beta\|_1 = \max_{\|X^\top \nu\|_\infty \le 1} \nu^\top X\alpha$. -/
theorem sInf_l1Interpolator_eq_sSup_dual {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) :
    sInf (l1VecNorm '' {β : Fin d → ℝ | X *ᵥ β = X *ᵥ α}) =
      sSup ((fun ν : Fin n → ℝ ↦ ν ⬝ᵥ (X *ᵥ α)) '' {ν | lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1}) := by
  obtain ⟨βHat, hβHat⟩ := exists_isMinL1Interpolator X α
  obtain ⟨νHat, hνHat, hval⟩ := strong_duality_l1Interpolator X α βHat hβHat
  have hleast : IsLeast (l1VecNorm '' {β : Fin d → ℝ | X *ᵥ β = X *ᵥ α}) (l1VecNorm βHat) :=
    ⟨⟨βHat, hβHat.1, rfl⟩, by rintro _ ⟨β, hβ, rfl⟩; exact hβHat.2 β hβ⟩
  have hgreatest :
      IsGreatest ((fun ν : Fin n → ℝ ↦ ν ⬝ᵥ (X *ᵥ α)) '' {ν | lInfVecNorm (Xᵀ *ᵥ ν) ≤ 1})
        (νHat ⬝ᵥ (X *ᵥ α)) :=
    ⟨⟨νHat, hνHat.1, rfl⟩, by rintro _ ⟨ν, hν, rfl⟩; exact hνHat.2 ν hν⟩
  rw [hleast.csInf_eq, hgreatest.csSup_eq, hval]

/-- Every dual optimizer `ν` (`IsDualOpt X α ν`) achieves objective value equal to
`l1VecNorm βHat` for any minimum $\ell_1$-norm interpolator `βHat`. -/
theorem dotProduct_mulVec_eq_of_isDualOpt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α βHat : Fin d → ℝ) (ν : Fin n → ℝ)
    (hmin : IsMinL1Interpolator X α βHat) (hdual : IsDualOpt X α ν) :
    ν ⬝ᵥ (X *ᵥ α) = l1VecNorm βHat := by
  obtain ⟨ν₀, hν₀_opt, hν₀_eq⟩ := strong_duality_l1Interpolator X α βHat hmin
  rw [← hν₀_eq]
  exact le_antisymm (hν₀_opt.2 ν hdual.1) (hdual.2 ν₀ hν₀_opt.1)

/-! ### 3. KKT optimality biconditionals and genuine-carrier counterexample -/

/-- **Karush--Kuhn--Tucker optimality biconditional.** For any matrix
`X : Matrix (Fin n) (Fin d) ℝ`, `α βHat : Fin d → ℝ`, and `νHat : Fin n → ℝ`,
`(βHat, νHat)` are primal and dual optimal if and only if `X *ᵥ βHat = X *ᵥ α` and
`Xᵀ *ᵥ νHat ∈ l1Subdiff βHat`. -/
theorem isMinL1Interpolator_and_isDualOpt_iff {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (α βHat : Fin d → ℝ) (νHat : Fin n → ℝ) :
    IsMinL1Interpolator X α βHat ∧ IsDualOpt X α νHat ↔
      X *ᵥ βHat = X *ᵥ α ∧ Xᵀ *ᵥ νHat ∈ l1Subdiff βHat := by
  constructor
  · rintro ⟨hprimal, hdual⟩
    have hgap := dotProduct_mulVec_eq_of_isDualOpt X α βHat νHat hprimal hdual
    refine ⟨hprimal.1, (mem_l1Subdiff_iff_dotProduct_eq βHat (Xᵀ *ᵥ νHat)).mpr ⟨hdual.1, ?_⟩⟩
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hprimal.1, hgap]
  · exact fun ⟨hfeas, hkkt⟩ ↦
      let h := isMinL1Interpolator_and_isDualOpt_of_subdiff X α βHat νHat hfeas hkkt; ⟨h.1, h.2.1⟩

/-- **Karush--Kuhn--Tucker optimality biconditional via `TauCeti.subdifferential`.** For any
matrix `X`, `α βHat : Fin d → ℝ`, and `νHat : Fin n → ℝ`, `(βHat, νHat)` are primal and dual
optimal if and only if `X *ᵥ βHat = X *ᵥ α` and `Xᵀ *ᵥ νHat` lies in
`TauCeti.subdifferential (dotPairing d) (fun x ↦ (l1VecNorm x : EReal)) βHat`. -/
theorem isMinL1Interpolator_and_isDualOpt_iff_subdifferential {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (α βHat : Fin d → ℝ) (νHat : Fin n → ℝ) :
    IsMinL1Interpolator X α βHat ∧ IsDualOpt X α νHat ↔
      X *ᵥ βHat = X *ᵥ α ∧ Xᵀ *ᵥ νHat ∈
        TauCeti.subdifferential (dotPairing d) (fun x ↦ (l1VecNorm x : EReal)) βHat := by
  rw [isMinL1Interpolator_and_isDualOpt_iff, subdifferential_l1VecNorm_eq]

/-- **Primal-feasible KKT optimality biconditional.** Assuming primal feasibility
`X *ᵥ βHat = X *ᵥ α`, `(βHat, νHat)` are primal and dual optimal if and only if
`Xᵀ *ᵥ νHat ∈ l1Subdiff βHat`. -/
theorem isMinL1Interpolator_and_isDualOpt_iff_of_feas {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (α βHat : Fin d → ℝ) (νHat : Fin n → ℝ)
    (hfeas : X *ᵥ βHat = X *ᵥ α) :
    IsMinL1Interpolator X α βHat ∧ IsDualOpt X α νHat ↔
      Xᵀ *ᵥ νHat ∈ l1Subdiff βHat := by
  rw [isMinL1Interpolator_and_isDualOpt_iff, and_iff_right hfeas]

/-- **Genuine-carrier counterexample to unguarded KKT sufficiency.** Exhibits a full-row-rank
matrix `X : Matrix (Fin 2) (Fin 3) ℝ` (`X.rank = 2`), unit target `α = ![1, 0, 0]` with
`X *ᵥ α ≠ 0`, nonzero dual optimizer `νHat = ![1, 0]`, and nonzero vector `βHat = ![2, 0, 0]`
such that `IsDualOpt X α νHat` and `Xᵀ *ᵥ νHat ∈ l1Subdiff βHat` both hold, yet
`X *ᵥ βHat ≠ X *ᵥ α`, `l1VecNorm α < l1VecNorm βHat`, and `¬ IsMinL1Interpolator X α βHat`. -/
theorem app_lemma_dual_prob_converse_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (α βHat : Fin 3 → ℝ) (νHat : Fin 2 → ℝ),
      X.rank = 2 ∧ l2VecNormSq α = 1 ∧ X *ᵥ α ≠ 0 ∧ βHat ≠ 0 ∧ νHat ≠ 0 ∧
      IsDualOpt X α νHat ∧ Xᵀ *ᵥ νHat ∈ l1Subdiff βHat ∧
      X *ᵥ βHat ≠ X *ᵥ α ∧ l1VecNorm α < l1VecNorm βHat ∧ ¬ IsMinL1Interpolator X α βHat := by
  let X : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 1, 0], ![0, 1, 0]]
  let α : Fin 3 → ℝ := ![1, 0, 0]
  let βHat : Fin 3 → ℝ := ![2, 0, 0]
  let νHat : Fin 2 → ℝ := ![1, 0]
  have hrank : X.rank = 2 := by
    rw [← Matrix.rank_transpose]
    have hinj : Function.Injective (Matrix.mulVecLin Xᵀ) := by
      rw [injective_iff_map_eq_zero]; intro ν hν
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hν
      have h0 := congrFun hν 0; have h1 := congrFun hν 1
      simp [X, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    have hker : LinearMap.ker (Matrix.mulVecLin Xᵀ) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Xᵀ)
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hnull
    simpa [Matrix.rank, Matrix.mulVecBilin] using hnull
  have hα_norm : l2VecNormSq α = 1 := by rw [l2VecNormSq_def, Fin.sum_univ_three]; simp [α]
  have hXα : X *ᵥ α ≠ 0 := fun h0 ↦
    by simpa [X, α, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h0 0
  have hβ_ne : βHat ≠ 0 := fun h0 ↦ by simpa [βHat] using congrFun h0 0
  have hν_ne : νHat ≠ 0 := fun h0 ↦ by simpa [νHat] using congrFun h0 0
  have hXtν_norm : lInfVecNorm (Xᵀ *ᵥ νHat) ≤ 1 := by
    refine (lInfVecNorm_le_iff zero_le_one).mpr fun j ↦ ?_
    rw [Matrix.mulVec_transpose]
    fin_cases j <;> simp [X, νHat, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hdual : IsDualOpt X α νHat := by
    refine ⟨hXtν_norm, fun ν hν ↦ ?_⟩
    have h0' := (lInfVecNorm_le_iff zero_le_one).mp hν 0
    rw [Matrix.mulVec_transpose] at h0'
    have h0 : |ν 0| ≤ 1 := by simpa [X, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h0'
    have hXa : X *ᵥ α = ![1, 0] := by
      ext i; fin_cases i <;> simp [X, α, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hXa, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simpa [νHat] using (le_abs_self (ν 0)).trans h0
  have hkkt : Xᵀ *ᵥ νHat ∈ l1Subdiff βHat := by
    rw [mem_l1Subdiff_iff_dotProduct_eq]; refine ⟨hXtν_norm, ?_⟩
    rw [Matrix.mulVec_transpose, dotProduct, l1VecNorm_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [X, νHat, βHat, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hXβ_ne : X *ᵥ βHat ≠ X *ᵥ α := fun heq ↦
    by simpa [X, α, βHat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun heq 0
  have hl1_lt : l1VecNorm α < l1VecNorm βHat := by
    rw [l1VecNorm_def, l1VecNorm_def, Fin.sum_univ_three, Fin.sum_univ_three]; simp [α, βHat]
  exact ⟨X, α, βHat, νHat, hrank, hα_norm, hXα, hβ_ne, hν_ne, hdual, hkkt, hXβ_ne, hl1_lt,
    fun h ↦ hXβ_ne h.1⟩

end Papers.arxiv_2606_03553

end
