module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Minh Thuan Tran, Thi Thanh
   Tien Pham, Kim Thuong Vo, "Reducing the Lipschitz Constant in Tseng Algorithm and the
   Convergence Analysis", arXiv:2609.29552, https://arxiv.org/abs/2609.29552v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Papers.arxiv_2609_29552.Preliminaries

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak and Linear Convergence of Tseng's Splitting Algorithm Under Sum Monotonicity

Weak and linear convergence analysis for Tseng's forward-backward-forward operator-splitting
algorithm applied to the zero-of-sum inclusion $0 \in (A + B)(x)$ in a real Hilbert space $H$,
requiring monotonicity or strong monotonicity only of the sum $A + B$ rather than of $A$ and $B$
individually, for `arXiv:2609.29552v1` (Ba Khiet Le, Minh Thuan Tran, Thi Thanh Tien Pham, and
Kim Thuong Vo, *Reducing the Lipschitz Constant in Tseng Algorithm and the Convergence Analysis*,
`LTTT_2026.tex`, Section 3).

## Main declarations

- Iteration & stationarity: `tsengSplitMid`, `tsengSplitStep`, `tsengSplitSeq`, `tsengSplitMidSeq`,
  `tsengSplitMid_eq_self_of_mem_zeroSet`, `tsengSplitMid_eq_self_iff_mem_zeroSet`,
  `tsengSplitStep_eq_self_of_mem_zeroSet`, `tsengSplitSeq_eq_self_of_mem_zeroSet`,
  `tsengSplitMidSeq_eq_self_of_mem_zeroSet`.
- Inclusions & Fejér-type descent: `neg_mem_of_mem_setResolvent_sub_smul`, `tsengSplitMid_mem`,
  `neg_residual_mem_opAdd`, `inv_smul_sub_mem_opAdd`, `tsengSplitMid_residual_mem_opAdd`,
  `inner_residual_sub_nonpos`, `inner_step_sub_nonpos`, `inner_step_sub_le`,
  `norm_sub_sq_le_of_mem_setResolvent`, `norm_sub_sq_le_sub_mul_of_mem_setResolvent`,
  `tsengSplitStep_norm_sub_sq_le`, `tsengSplitSeq_norm_sub_sq_le`.
- Weak, set-valued, variable-step & finite-dimensional convergence:
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep`,
  `exists_step_interval_of_lipschitzWith`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_mem_step_interval`,
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent`,
  `exists_seq_of_setResolvent_nonempty_and_tendsto_toWeakSpace`,
  `tendsto_norm_tsengSplitSeq_sub_tsengSplitMidSeq_zero`,
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq`,
  `exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional`.
- Strong sum monotonicity & linear convergence:
  `existsUnique_mem_zeroSet_of_isSetStronglyMonotone`,
  `inner_residual_sub_le_neg_mul_norm_sq`, `inner_step_sub_le_neg_mul_norm_sq`,
  `norm_sub_sq_le_of_isSetStronglyMonotone_of_mem_setResolvent`,
  `tsengSplitStep_norm_sub_sq_le_of_isSetStronglyMonotone`, `tsengSplit_linear_rate_bounds`,
  `tsengSplitSeq_norm_sub_sq_le_pow_of_isSetStronglyMonotone`,
  `tsengSplitSeq_norm_sub_le_pow_sqrt_of_isSetStronglyMonotone`,
  `tendsto_tsengSplitSeq_of_isSetStronglyMonotone`,
  `existsUnique_zeroSet_and_linear_convergence_tsengSplitSeq`,
  `exists_nonmonotone_summand_tsengSplitSeq_convergence`.

## Source correspondence

Anchored to `LTTT_2026.tex` (`\label{sec3}`, lines 400–520):
- `\label{det}` (lines 318–323 and 412–417): `tsengSplitMid`, `tsengSplitStep`, `tsengSplitSeq`,
  `tsengSplitMidSeq`, and fixed-point stationarity lemmas.
- `\eqref{discr}`, `\eqref{rewr}`, `\eqref{eq0}`, and lines 422–465:
  `neg_mem_of_mem_setResolvent_sub_smul`, `tsengSplitMid_mem`, `neg_residual_mem_opAdd`,
  `inv_smul_sub_mem_opAdd`, `tsengSplitMid_residual_mem_opAdd`, `inner_residual_sub_nonpos`,
  `inner_step_sub_nonpos`, `inner_step_sub_le`, `norm_sub_sq_le_of_mem_setResolvent`,
  `norm_sub_sq_le_sub_mul_of_mem_setResolvent`, `tsengSplitStep_norm_sub_sq_le`,
  `tsengSplitSeq_norm_sub_sq_le`.
- `\label{weakc}` (lines 418–471): `tendsto_norm_tsengSplitSeq_sub_tsengSplitMidSeq_zero`,
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq`,
  `exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional`.
- Remark 2(i)–(ii) (lines 472–480):
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent`,
  `exists_seq_of_setResolvent_nonempty_and_tendsto_toWeakSpace`,
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep`, `exists_step_interval_of_lipschitzWith`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_mem_step_interval`.
- Subsection 3.2 (lines 481–518): `existsUnique_mem_zeroSet_of_isSetStronglyMonotone`,
  `inner_residual_sub_le_neg_mul_norm_sq`, `inner_step_sub_le_neg_mul_norm_sq`,
  `norm_sub_sq_le_of_isSetStronglyMonotone_of_mem_setResolvent`,
  `tsengSplitStep_norm_sub_sq_le_of_isSetStronglyMonotone`, `tsengSplit_linear_rate_bounds`,
  `tsengSplitSeq_norm_sub_sq_le_pow_of_isSetStronglyMonotone`,
  `tsengSplitSeq_norm_sub_le_pow_sqrt_of_isSetStronglyMonotone`,
  `tendsto_tsengSplitSeq_of_isSetStronglyMonotone`,
  `existsUnique_zeroSet_and_linear_convergence_tsengSplitSeq`,
  `exists_nonmonotone_summand_tsengSplitSeq_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_29552

open MonotoneOperator

/-! ### Tseng Operator-Splitting Iteration and Fixed-Point Stationarity -/

section IterationDefs
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Midpoint forward-backward evaluation $y = J_{\gamma A}(x - \gamma B(x))$ in Tseng's
operator-splitting iteration for $A : H \to \mathcal{P}(H)$, $B : H \to H$, and
$\gamma \in \mathbb{R}$. -/
noncomputable def tsengSplitMid (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) : H :=
  resolvent A γ (x - γ • B x)
/-- Definitional unfolding of `tsengSplitMid`. -/
theorem tsengSplitMid_def (A : H → Set H) (B : H → H) (γ : ℝ) :
    tsengSplitMid A B γ = fun x ↦ resolvent A γ (x - γ • B x) := rfl
@[simp, grind =] theorem tsengSplitMid_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) :
    tsengSplitMid A B γ x = resolvent A γ (x - γ • B x) := rfl

/-- Single forward-backward-forward update $x^+ = y + \gamma (B(x) - B(y))$ with
$y = \mathrm{tsengSplitMid}(A, B, \gamma, x)$ in Tseng's operator-splitting method. -/
noncomputable def tsengSplitStep (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) : H :=
  tsengSplitMid A B γ x + γ • (B x - B (tsengSplitMid A B γ x))
/-- Definitional unfolding of `tsengSplitStep`. -/
theorem tsengSplitStep_def (A : H → Set H) (B : H → H) (γ : ℝ) :
    tsengSplitStep A B γ =
      fun x ↦ tsengSplitMid A B γ x + γ • (B x - B (tsengSplitMid A B γ x)) := rfl
@[simp, grind =] theorem tsengSplitStep_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) :
    tsengSplitStep A B γ x =
      tsengSplitMid A B γ x + γ • (B x - B (tsengSplitMid A B γ x)) := rfl

/-- Primary iterate sequence $(x_k)_{k \in \mathbb{N}}$ generated by Tseng's operator-splitting
step `tsengSplitStep A B γ` starting from $x_0 \in H$. -/
noncomputable def tsengSplitSeq (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => tsengSplitStep A B γ (tsengSplitSeq A B γ x₀ k)
/-- Definitional unfolding of `tsengSplitSeq`. -/
theorem tsengSplitSeq_def (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) :
    ∀ k : ℕ, tsengSplitSeq A B γ x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => tsengSplitStep A B γ (tsengSplitSeq A B γ x₀ m)
  | 0 => rfl
  | _ + 1 => rfl
@[simp, grind =] theorem tsengSplitSeq_zero (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) :
    tsengSplitSeq A B γ x₀ 0 = x₀ := rfl
@[simp, grind =] theorem tsengSplitSeq_succ (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    tsengSplitSeq A B γ x₀ (k + 1) = tsengSplitStep A B γ (tsengSplitSeq A B γ x₀ k) := rfl

/-- Midpoint sequence $y_k = J_{\gamma A}(x_k - \gamma B(x_k))$ accompanying
`tsengSplitSeq A B γ x₀`. -/
noncomputable def tsengSplitMidSeq (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) : H :=
  tsengSplitMid A B γ (tsengSplitSeq A B γ x₀ k)
/-- Definitional unfolding of `tsengSplitMidSeq`. -/
theorem tsengSplitMidSeq_def (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) :
    tsengSplitMidSeq A B γ x₀ = fun k ↦ tsengSplitMid A B γ (tsengSplitSeq A B γ x₀ k) := rfl
@[simp, grind =] theorem tsengSplitMidSeq_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H)
    (k : ℕ) : tsengSplitMidSeq A B γ x₀ k = tsengSplitMid A B γ (tsengSplitSeq A B γ x₀ k) := rfl

private lemma resolvent_mem_setResolvent_of_nonempty {A : H → Set H} {γ : ℝ} {z : H}
    (hz : (setResolvent A γ z).Nonempty) : resolvent A γ z ∈ setResolvent A γ z := by
  obtain ⟨y, hy⟩ := hz
  exact mem_setResolvent_iff.mpr (resolvent_spec_of_exists ⟨y, mem_setResolvent_iff.mp hy⟩)

private lemma tsengSplitMid_mem_setResolvent_of_nonempty {A : H → Set H} {B : H → H} {γ : ℝ}
    {x : H} (hz : (setResolvent A γ (x - γ • B x)).Nonempty) :
    tsengSplitMid A B γ x ∈ setResolvent A γ (x - γ • B x) :=
  resolvent_mem_setResolvent_of_nonempty hz

/-- Whenever `setResolvent A γ` is single-valued on $H$, every zero $x^* \in (A + B)^{-1}(0)$ is a
fixed point of `tsengSplitMid A B γ`. -/
theorem tsengSplitMid_eq_self_of_mem_zeroSet {A : H → Set H} {B : H → H} {γ : ℝ} {xStar : H}
    (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hx : xStar ∈ zeroSet (opAdd A (ofFun B))) : tsengSplitMid A B γ xStar = xStar := by
  rw [mem_zeroSet_iff, mem_opAdd_iff] at hx
  obtain ⟨u, huA, _, hvB, huv⟩ := hx
  rw [mem_ofFun_iff] at hvB; subst hvB
  have hu_eq : u = -B xStar := eq_neg_of_add_eq_zero_left huv
  have hx_mem : xStar ∈ setResolvent A γ (xStar - γ • B xStar) :=
    mem_setResolvent_iff.mpr ⟨u, huA, by rw [hu_eq, smul_neg, ← sub_eq_add_neg]⟩
  exact (hRes (xStar - γ • B xStar)).unique
    (tsengSplitMid_mem_setResolvent_of_nonempty ⟨xStar, hx_mem⟩) hx_mem
/-- For $\gamma \neq 0$ and single-valued `setResolvent A γ`, fixed points of
`tsengSplitMid A B γ` coincide with zeros of $A + B$. -/
theorem tsengSplitMid_eq_self_iff_mem_zeroSet {A : H → Set H} {B : H → H} {γ : ℝ} {xStar : H}
    (hγ : γ ≠ 0) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z) :
    tsengSplitMid A B γ xStar = xStar ↔ xStar ∈ zeroSet (opAdd A (ofFun B)) := by
  refine ⟨fun hfix ↦ ?_, tsengSplitMid_eq_self_of_mem_zeroSet hRes⟩
  have hmem := tsengSplitMid_mem_setResolvent_of_nonempty (hRes (xStar - γ • B xStar)).exists
  rw [hfix] at hmem
  have hA : -B xStar ∈ A xStar := by
    have h := (mem_setResolvent_iff_mem hγ).mp hmem
    rwa [show (xStar - γ • B xStar) - xStar = -(γ • B xStar) by abel, smul_neg,
      inv_smul_smul₀ hγ] at h
  exact mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨-B xStar, hA, B xStar, rfl, neg_add_cancel _⟩)
/-- Whenever `setResolvent A γ` is single-valued on $H$, every zero $x^* \in (A + B)^{-1}(0)$ is a
fixed point of `tsengSplitStep A B γ`. -/
theorem tsengSplitStep_eq_self_of_mem_zeroSet {A : H → Set H} {B : H → H} {γ : ℝ} {xStar : H}
    (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hx : xStar ∈ zeroSet (opAdd A (ofFun B))) : tsengSplitStep A B γ xStar = xStar := by
  rw [tsengSplitStep_apply, tsengSplitMid_eq_self_of_mem_zeroSet hRes hx, sub_self, smul_zero,
    add_zero]
/-- Whenever `setResolvent A γ` is single-valued on $H$, starting from any zero
$x^* \in (A + B)^{-1}(0)$ yields the constant sequence `tsengSplitSeq A B γ xStar k = xStar`. -/
theorem tsengSplitSeq_eq_self_of_mem_zeroSet {A : H → Set H} {B : H → H} {γ : ℝ} {xStar : H}
    (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hx : xStar ∈ zeroSet (opAdd A (ofFun B))) (k : ℕ) :
    tsengSplitSeq A B γ xStar k = xStar := by
  induction k with
  | zero => rfl
  | succ m ih => rw [tsengSplitSeq_succ, ih, tsengSplitStep_eq_self_of_mem_zeroSet hRes hx]
/-- Whenever `setResolvent A γ` is single-valued on $H$, starting from any zero
$x^* \in (A + B)^{-1}(0)$ yields the constant midpoint sequence
`tsengSplitMidSeq A B γ xStar k = xStar`. -/
theorem tsengSplitMidSeq_eq_self_of_mem_zeroSet {A : H → Set H} {B : H → H} {γ : ℝ} {xStar : H}
    (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hx : xStar ∈ zeroSet (opAdd A (ofFun B))) (k : ℕ) :
    tsengSplitMidSeq A B γ xStar k = xStar := by
  rw [tsengSplitMidSeq_apply, tsengSplitSeq_eq_self_of_mem_zeroSet hRes hx,
    tsengSplitMid_eq_self_of_mem_zeroSet hRes hx]

/-! ### Intermediate Inclusion Identities -/

/-- Resolvent inclusion identity: if $y \in J_{\gamma A}(x - \gamma B(x))$ with $\gamma \neq 0$,
then $-(\gamma^{-1}(y - x) + B(x)) \in A(y)$. -/
theorem neg_mem_of_mem_setResolvent_sub_smul {A : H → Set H} {B : H → H} {γ : ℝ}
    (hγ : γ ≠ 0) {x y : H} (hy : y ∈ setResolvent A γ (x - γ • B x)) :
    -(γ⁻¹ • (y - x) + B x) ∈ A y := by
  have hA := (mem_setResolvent_iff_mem hγ).mp hy
  have heq : γ⁻¹ • ((x - γ • B x) - y) = -(γ⁻¹ • (y - x) + B x) := by
    rw [show (x - γ • B x) - y = -(y - x) - γ • B x by abel, smul_sub, smul_neg,
      inv_smul_smul₀ hγ]; abel
  rwa [← heq]
/-- Resolvent inclusion for `tsengSplitMid`: if $\gamma \neq 0$ and
`setResolvent A γ (x - γ • B x)` is nonempty, then
$-(\gamma^{-1}(y - x) + B(x)) \in A(y)$ for $y = \mathrm{tsengSplitMid}(A, B, \gamma, x)$. -/
theorem tsengSplitMid_mem {A : H → Set H} {B : H → H} {γ : ℝ} (hγ : γ ≠ 0) {x : H}
    (hRes : (setResolvent A γ (x - γ • B x)).Nonempty) :
    -(γ⁻¹ • (tsengSplitMid A B γ x - x) + B x) ∈ A (tsengSplitMid A B γ x) :=
  neg_mem_of_mem_setResolvent_sub_smul hγ (tsengSplitMid_mem_setResolvent_of_nonempty hRes)
/-- Sum-operator residual inclusion: if $y \in J_{\gamma A}(x - \gamma B(x))$ with $\gamma \neq 0$,
then $-(\gamma^{-1}(y - x) + B(x) - B(y)) \in (A + B)(y)$. -/
theorem neg_residual_mem_opAdd {A : H → Set H} {B : H → H} {γ : ℝ}
    (hγ : γ ≠ 0) {x y : H} (hy : y ∈ setResolvent A γ (x - γ • B x)) :
    -(γ⁻¹ • (y - x) + B x - B y) ∈ opAdd A (ofFun B) y :=
  mem_opAdd_iff.mpr
    ⟨-(γ⁻¹ • (y - x) + B x), neg_mem_of_mem_setResolvent_sub_smul hγ hy, B y, rfl, by abel⟩
/-- Extragradient step-displacement inclusion: if $y \in J_{\gamma A}(x - \gamma B(x))$ and
$x^+ = y + \gamma (B(x) - B(y))$ with $\gamma \neq 0$, then
$\gamma^{-1}(x - x^+) \in (A + B)(y)$. -/
theorem inv_smul_sub_mem_opAdd {A : H → Set H} {B : H → H} {γ : ℝ}
    (hγ : γ ≠ 0) {x y xNext : H} (hy : y ∈ setResolvent A γ (x - γ • B x))
    (hxNext : xNext = y + γ • (B x - B y)) :
    γ⁻¹ • (x - xNext) ∈ opAdd A (ofFun B) y := by
  have hmem := neg_residual_mem_opAdd hγ hy
  have heq : γ⁻¹ • (x - xNext) = -(γ⁻¹ • (y - x) + B x - B y) := by
    rw [hxNext, show x - (y + γ • (B x - B y)) = -(y - x) - γ • (B x - B y) by abel, smul_sub,
      smul_neg, inv_smul_smul₀ hγ]; abel
  rwa [heq]
/-- Sum-operator residual and step-displacement inclusions for `tsengSplitMid` and
`tsengSplitStep` when $\gamma \neq 0$ and `setResolvent A γ (x - γ • B x)` is nonempty. -/
theorem tsengSplitMid_residual_mem_opAdd {A : H → Set H} {B : H → H} {γ : ℝ} (hγ : γ ≠ 0) {x : H}
    (hRes : (setResolvent A γ (x - γ • B x)).Nonempty) :
    -(γ⁻¹ • (tsengSplitMid A B γ x - x) + B x - B (tsengSplitMid A B γ x)) ∈
        opAdd A (ofFun B) (tsengSplitMid A B γ x) ∧
      γ⁻¹ • (x - tsengSplitStep A B γ x) ∈ opAdd A (ofFun B) (tsengSplitMid A B γ x) := by
  have hy := tsengSplitMid_mem_setResolvent_of_nonempty hRes
  exact ⟨neg_residual_mem_opAdd hγ hy, inv_smul_sub_mem_opAdd hγ hy (tsengSplitStep_apply A B γ x)⟩

end IterationDefs

/-! ### Monotone Inner-Product Inequalities and Three-Point Descent -/

private lemma lipschitz_norm_sub_sq_le {G : Type*} [SeminormedAddCommGroup G]
    {B : G → G} {L : NNReal} (hB : LipschitzWith L B) (u v : G) :
    ‖B u - B v‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖u - v‖ ^ 2 := by
  have hle : ‖B u - B v‖ ≤ (L : ℝ) * ‖u - v‖ := by
    simpa only [dist_eq_norm] using hB.dist_le_mul u v
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)

section MonotoneDescent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotone residual inner-product inequality: if $A + B$ is monotone, $x^* \in (A + B)^{-1}(0)$,
$\gamma \neq 0$, and $y \in J_{\gamma A}(x - \gamma B(x))$, then
$\langle \gamma^{-1}(y - x) + B(x) - B(y),\, y - x^* \rangle \le 0$. -/
theorem inner_residual_sub_nonpos {A : H → Set H} {B : H → H} {γ : ℝ}
    (hmono : IsSetMonotone (opAdd A (ofFun B))) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (hγ : γ ≠ 0) {x y : H}
    (hy : y ∈ setResolvent A γ (x - γ • B x)) :
    ⟪γ⁻¹ • (y - x) + B x - B y, y - xStar⟫_ℝ ≤ 0 := by
  have h := hmono (neg_residual_mem_opAdd hγ hy) (mem_zeroSet_iff.mp hxStar)
  rw [sub_zero, inner_neg_right, real_inner_comm] at h; linarith
/-- Monotone step-displacement inner-product inequality: if $A + B$ is monotone,
$x^* \in (A + B)^{-1}(0)$, $\gamma > 0$, $y \in J_{\gamma A}(x - \gamma B(x))$, and
$x^+ = y + \gamma (B(x) - B(y))$, then $\langle x^+ - x,\, y - x^* \rangle \le 0$. -/
theorem inner_step_sub_nonpos {A : H → Set H} {B : H → H} {γ : ℝ}
    (hmono : IsSetMonotone (opAdd A (ofFun B))) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (hγ : 0 < γ) {x y xNext : H}
    (hy : y ∈ setResolvent A γ (x - γ • B x)) (hxNext : xNext = y + γ • (B x - B y)) :
    ⟪xNext - x, y - xStar⟫_ℝ ≤ 0 := by
  have hres := inner_residual_sub_nonpos hmono hxStar hγ.ne' hy
  have hstep : xNext - x = γ • (γ⁻¹ • (y - x) + B x - B y) := by
    rw [hxNext, show γ⁻¹ • (y - x) + B x - B y = γ⁻¹ • (y - x) + (B x - B y) by abel, smul_add,
      smul_inv_smul₀ hγ.ne']; abel
  rw [hstep, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hγ.le hres
/-- Anchor inner-product comparison: under monotonicity of $A + B$, $x^* \in (A + B)^{-1}(0)$,
and $\gamma > 0$, any Tseng step $(x, y, x^+)$ satisfies
$\langle x^+ - x^*,\, y - x^* \rangle \le \langle x - x^*,\, y - x^* \rangle$. -/
theorem inner_step_sub_le {A : H → Set H} {B : H → H} {γ : ℝ}
    (hmono : IsSetMonotone (opAdd A (ofFun B))) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (hγ : 0 < γ) {x y xNext : H}
    (hy : y ∈ setResolvent A γ (x - γ • B x)) (hxNext : xNext = y + γ • (B x - B y)) :
    ⟪xNext - xStar, y - xStar⟫_ℝ ≤ ⟪x - xStar, y - xStar⟫_ℝ := by
  have h := inner_step_sub_nonpos hmono hxStar hγ hy hxNext
  have hsub : ⟪xNext - xStar, y - xStar⟫_ℝ - ⟪x - xStar, y - xStar⟫_ℝ = ⟪xNext - x, y - xStar⟫_ℝ :=
    by rw [← inner_sub_left, sub_sub_sub_cancel_right]
  linarith

private lemma two_mul_inner_sub_eq (u v w : H) :
    2 * ⟪u - w, v - w⟫_ℝ = ‖u - w‖ ^ 2 + ‖v - w‖ ^ 2 - ‖u - v‖ ^ 2 := by
  have h := norm_sub_sq_real (u - w) (v - w)
  rw [sub_sub_sub_cancel_right] at h; linarith

/-- **Three-point squared-norm descent inequality**: if $A + B$ is monotone,
$x^* \in (A + B)^{-1}(0)$, $\gamma > 0$, $y \in J_{\gamma A}(x - \gamma B(x))$, and
$x^+ = y + \gamma (B(x) - B(y))$, then
$\|x^+ - x^*\|^2 \le \|x - x^*\|^2 + \gamma^2 \|B(x) - B(y)\|^2 - \|x - y\|^2$. -/
theorem norm_sub_sq_le_of_mem_setResolvent {A : H → Set H} {B : H → H} {γ : ℝ}
    (hmono : IsSetMonotone (opAdd A (ofFun B))) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (hγ : 0 < γ) {x y xNext : H}
    (hy : y ∈ setResolvent A γ (x - γ • B x)) (hxNext : xNext = y + γ • (B x - B y)) :
    ‖xNext - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 + γ ^ 2 * ‖B x - B y‖ ^ 2 - ‖x - y‖ ^ 2 := by
  have hin := inner_step_sub_le hmono hxStar hγ hy hxNext
  have h1 := two_mul_inner_sub_eq xNext y xStar
  have h2 := two_mul_inner_sub_eq x y xStar
  have hxy : ‖xNext - y‖ ^ 2 = γ ^ 2 * ‖B x - B y‖ ^ 2 := by
    rw [hxNext, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  linarith
/-- Lipschitz one-step descent for a set-valued resolvent step: if $B$ is $L$-Lipschitz,
$A + B$ is monotone, $x^* \in (A + B)^{-1}(0)$, $\gamma > 0$, $\gamma^2 L^2 \le 1 - \varepsilon$,
$y \in J_{\gamma A}(x - \gamma B(x))$, and $x^+ = y + \gamma (B(x) - B(y))$, then
$\|x^+ - x^*\|^2 \le \|x - x^*\|^2 - \varepsilon \|x - y\|^2$. -/
theorem norm_sub_sq_le_sub_mul_of_mem_setResolvent {A : H → Set H} {B : H → H} {L : NNReal}
    {γ ε : ℝ} (hB : LipschitzWith L B) (hmono : IsSetMonotone (opAdd A (ofFun B))) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (hγ : 0 < γ)
    (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) {x y xNext : H}
    (hy : y ∈ setResolvent A γ (x - γ • B x)) (hxNext : xNext = y + γ • (B x - B y)) :
    ‖xNext - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - ε * ‖x - y‖ ^ 2 := by
  have hbase := norm_sub_sq_le_of_mem_setResolvent hmono hxStar hγ hy hxNext
  have hlip := mul_le_mul_of_nonneg_left (lipschitz_norm_sub_sq_le hB x y) (sq_nonneg γ)
  have hstep_mul := mul_le_mul_of_nonneg_right hstep (sq_nonneg ‖x - y‖)
  linarith
/-- One-step Fejér-type descent for `tsengSplitStep`: if $B$ is $L$-Lipschitz,
`setResolvent A γ` is single-valued on $H$, $A + B$ is monotone, $x^* \in (A + B)^{-1}(0)$,
$\gamma > 0$, and $\gamma^2 L^2 \le 1 - \varepsilon$, then
$\|\mathrm{tsengSplitStep}(A, B, \gamma, x) - x^*\|^2
\le \|x - x^*\|^2 - \varepsilon \|x - \mathrm{tsengSplitMid}(A, B, \gamma, x)\|^2$. -/
theorem tsengSplitStep_norm_sub_sq_le {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hmono : IsSetMonotone (opAdd A (ofFun B))) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (hγ : 0 < γ)
    (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) (x : H) :
    ‖tsengSplitStep A B γ x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - ε * ‖x - tsengSplitMid A B γ x‖ ^ 2 :=
  norm_sub_sq_le_sub_mul_of_mem_setResolvent hB hmono hxStar hγ hstep
    (tsengSplitMid_mem_setResolvent_of_nonempty (hRes (x - γ • B x)).exists)
    (tsengSplitStep_apply A B γ x)
/-- Along `tsengSplitSeq`, for every $x^* \in (A + B)^{-1}(0)$ and $k \in \mathbb{N}$,
$\|x_{k+1} - x^*\|^2 \le \|x_k - x^*\|^2 - \varepsilon \|x_k - y_k\|^2$. -/
theorem tsengSplitSeq_norm_sub_sq_le {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hmono : IsSetMonotone (opAdd A (ofFun B))) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (hγ : 0 < γ)
    (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) (x₀ : H) (k : ℕ) :
    ‖tsengSplitSeq A B γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      ‖tsengSplitSeq A B γ x₀ k - xStar‖ ^ 2 -
        ε * ‖tsengSplitSeq A B γ x₀ k - tsengSplitMidSeq A B γ x₀ k‖ ^ 2 := by
  rw [tsengSplitSeq_succ, tsengSplitMidSeq_apply]
  exact tsengSplitStep_norm_sub_sq_le hB hRes hmono hxStar hγ hstep (tsengSplitSeq A B γ x₀ k)

end MonotoneDescent

/-! ### Subsection 3.1: Weak Convergence, Set-Valued Resolvents, and Variable Step Sizes -/

section WeakConvergence

private lemma exists_tendsto_norm_and_tendsto_disp_zero {G : Type*} [SeminormedAddCommGroup G]
    {x y : ℕ → G} {xStar : G} {ε : ℝ} (hε : 0 < ε)
    (hdesc : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ε * ‖x k - y k‖ ^ 2) :
    (∃ l : ℝ, Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 l)) ∧
      Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
  have hant : Antitone (fun k : ℕ ↦ ‖x k - xStar‖) := antitone_nat_of_succ_le fun k ↦ by
    nlinarith [hdesc k, mul_nonneg hε.le (sq_nonneg ‖x k - y k‖),
      norm_nonneg (x (k + 1) - xStar), norm_nonneg (x k - xStar)]
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ ‖x k - xStar‖) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  let l : ℝ := ⨅ k : ℕ, ‖x k - xStar‖
  have hl : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 l) := tendsto_atTop_ciInf hant hbdd
  have hsq : Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 (l ^ 2)) := hl.pow 2
  have hdiff : Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) atTop (𝓝 0) := by
    simpa using hsq.sub ((tendsto_add_atTop_iff_nat 1).mpr hsq)
  have hdisp_sq : Tendsto (fun k ↦ ‖x k - y k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (by simpa using hdiff.const_mul ε⁻¹)
    have hle : ε * ‖x k - y k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2 := by
      linarith [hdesc k]
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at hmul
  have hdisp : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hdisp_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨⟨l, hl⟩, hdisp⟩

private lemma tendsto_toWeakSpace_of_tendsto_norm_sub_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℕ → E} {z : E}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E z)))
    (hxy : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (y k)) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  have hsub_zero : Tendsto (fun k ↦ x k - y k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hxy
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
  intro f
  have hf0 : Tendsto (fun k ↦ f (x k) - f (y k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (f.continuous.tendsto 0).comp hsub_zero
  simpa only [sub_zero, sub_sub_cancel] using (hx f).sub hf0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Variable step-size Tseng weak convergence (unique limit form)**: if $A + B$ is maximally
monotone on a real Hilbert space $H$ with nonempty zero set, $(\gamma_k)_{k \in \mathbb{N}}$ is
bounded below by some $\gamma_{\min} > 0$, $\varepsilon > 0$,
$y_k \in J_{\gamma_k A}(x_k - \gamma_k B(x_k))$,
$x_{k+1} = y_k + \gamma_k (B(x_k) - B(y_k))$, and the line-search bound
$\gamma_k^2 \|B(x_k) - B(y_k)\|^2 \le (1 - \varepsilon) \|x_k - y_k\|^2$ holds for all $k$, then
$\|x_k - y_k\| \to 0$ and $(x_k)$ and $(y_k)$ both converge weakly to a unique solution
$\tilde{x} \in (A + B)^{-1}(0)$. -/
theorem existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep
    {A : H → Set H} {B : H → H} {γ : ℕ → ℝ} {ε : ℝ} {x y : ℕ → H}
    (hAB : IsMaximalMonotone (opAdd A (ofFun B))) (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ_lb : ∃ γMin > 0, ∀ k, γMin ≤ γ k) (hε : 0 < ε)
    (hy : ∀ k, y k ∈ setResolvent A (γ k) (x k - γ k • B (x k)))
    (hx : ∀ k, x (k + 1) = y k + γ k • (B (x k) - B (y k)))
    (hline : ∀ k, (γ k) ^ 2 * ‖B (x k) - B (y k)‖ ^ 2 ≤ (1 - ε) * ‖x k - y k‖ ^ 2) :
    Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) ∧
      ∃! xTilde : H, xTilde ∈ zeroSet (opAdd A (ofFun B)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xTilde)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xTilde)) := by
  obtain ⟨γMin, hγMin_pos, hγMin_le⟩ := hγ_lb
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ hγMin_pos.trans_le (hγMin_le k)
  have hdesc : ∀ xStar ∈ zeroSet (opAdd A (ofFun B)), ∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ε * ‖x k - y k‖ ^ 2 := fun xStar hxStar k ↦ by
    linarith [norm_sub_sq_le_of_mem_setResolvent hAB.isSetMonotone hxStar (hγ_pos k) (hy k) (hx k),
      hline k]
  have ⟨xStar₀, hxStar₀⟩ := hS
  have hdisp : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) :=
    (exists_tendsto_norm_and_tendsto_disp_zero hε (hdesc xStar₀ hxStar₀)).2
  have hlim : ∀ xStar ∈ zeroSet (opAdd A (ofFun B)),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 l) :=
    fun xStar hxStar ↦ (exists_tendsto_norm_and_tendsto_disp_zero hε (hdesc xStar hxStar)).1
  have hB_diff_zero : Tendsto (fun k ↦ ‖B (x k) - B (y k)‖) atTop (𝓝 0) := by
    let c : ℝ := Real.sqrt (max 0 (1 - ε)) / γMin
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hdisp.const_mul c)
    have hsq_bound : (γMin * ‖B (x k) - B (y k)‖) ^ 2 ≤
        (Real.sqrt (max 0 (1 - ε)) * ‖x k - y k‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_left 0 (1 - ε))]
      calc γMin ^ 2 * ‖B (x k) - B (y k)‖ ^ 2
          ≤ (γ k) ^ 2 * ‖B (x k) - B (y k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγMin_pos.le (hγMin_le k) 2) (sq_nonneg _)
        _ ≤ (1 - ε) * ‖x k - y k‖ ^ 2 := hline k
        _ ≤ max 0 (1 - ε) * ‖x k - y k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right 0 (1 - ε)) (sq_nonneg _)
    have habs := sq_le_sq.mp hsq_bound
    rw [abs_of_nonneg (mul_nonneg hγMin_pos.le (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at habs
    dsimp only [c]; rw [div_mul_eq_mul_div, le_div_iff₀' hγMin_pos]; exact habs
  have hres_zero : Tendsto (fun k ↦ -((γ k)⁻¹ • (y k - x k) + B (x k) - B (y k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (hdisp.const_mul γMin⁻¹).add hB_diff_zero)
    rw [norm_neg, show (γ k)⁻¹ • (y k - x k) + B (x k) - B (y k) =
      (γ k)⁻¹ • (y k - x k) + (B (x k) - B (y k)) by abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ_pos k).le), norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hγMin_pos (hγMin_le k)) (norm_nonneg _)
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
        z ∈ zeroSet (opAdd A (ofFun B)) := fun φ hφ z hweak_x ↦
    mem_zeroSet_iff.mpr <| hAB.mem_of_tendsto_toWeakSpace_of_tendsto
      (tendsto_toWeakSpace_of_tendsto_norm_sub_zero hweak_x (hdisp.comp hφ.tendsto_atTop))
      (hres_zero.comp hφ.tendsto_atTop) fun k ↦ neg_residual_mem_opAdd (hγ_pos (φ k)).ne' (hy (φ k))
  obtain ⟨xTilde, ⟨hxTilde_mem, hxTilde_weak⟩, hxTilde_uniq⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_opial hS hlim hcluster
  exact ⟨hdisp, xTilde, ⟨hxTilde_mem, hxTilde_weak,
    tendsto_toWeakSpace_of_tendsto_norm_sub_zero hxTilde_weak hdisp⟩,
    fun z ⟨hz_mem, hz_weak, _⟩ ↦ hxTilde_uniq z ⟨hz_mem, hz_weak⟩⟩

/-- **Variable step-size Tseng weak convergence**: under maximal monotonicity of $A + B$,
nonemptiness of $(A + B)^{-1}(0)$, a uniform positive step lower bound
$\gamma_k \ge \gamma_{\min} > 0$, and the line-search bound
$\gamma_k^2 \|B(x_k) - B(y_k)\|^2 \le (1 - \varepsilon)\|x_k - y_k\|^2$ with $\varepsilon > 0$,
the iterate sequence $(x_k)$ converges weakly to a zero of $A + B$. -/
theorem exists_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep
    {A : H → Set H} {B : H → H} {γ : ℕ → ℝ} {ε : ℝ} {x y : ℕ → H}
    (hAB : IsMaximalMonotone (opAdd A (ofFun B))) (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ_lb : ∃ γMin > 0, ∀ k, γMin ≤ γ k) (hε : 0 < ε)
    (hy : ∀ k, y k ∈ setResolvent A (γ k) (x k - γ k • B (x k)))
    (hx : ∀ k, x (k + 1) = y k + γ k • (B (x k) - B (y k)))
    (hline : ∀ k, (γ k) ^ 2 * ‖B (x k) - B (y k)‖ ^ 2 ≤ (1 - ε) * ‖x k - y k‖ ^ 2) :
    ∃ xTilde ∈ zeroSet (opAdd A (ofFun B)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xTilde)) := by
  obtain ⟨-, xTilde, ⟨hmem, hweak, -⟩, -⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep hAB hS hγ_lb hε hy hx hline
  exact ⟨xTilde, hmem, hweak⟩

/-- **Uniform positive step-size interval under Lipschitz continuity**: if $B : G \to G$ is
$L$-Lipschitz with $L > 0$ and $\varepsilon < 1$, then
$\gamma_{\min} = \sqrt{1 - \varepsilon} / (2 L) > 0$ satisfies
$\gamma_{\min} \le \sqrt{1 - \varepsilon} / L$ and every step size
$\gamma_k \in [\gamma_{\min},\, \sqrt{1 - \varepsilon} / L]$ obeys $\gamma_{\min} \le \gamma_k$
and $\gamma_k^2 \|B(u) - B(v)\|^2 \le (1 - \varepsilon)\|u - v\|^2$ for all $u, v \in G$. -/
theorem exists_step_interval_of_lipschitzWith {G : Type*} [SeminormedAddCommGroup G]
    {B : G → G} {L : NNReal} {ε : ℝ} (hL : 0 < L) (hB : LipschitzWith L B) (hε₁ : ε < 1) :
    let γMin := Real.sqrt (1 - ε) / (2 * (L : ℝ))
    let γMax := Real.sqrt (1 - ε) / (L : ℝ)
    0 < γMin ∧ γMin ≤ γMax ∧
      ∀ γk ∈ Set.Icc γMin γMax, γMin ≤ γk ∧
        ∀ u v : G, γk ^ 2 * ‖B u - B v‖ ^ 2 ≤ (1 - ε) * ‖u - v‖ ^ 2 := by
  intro γMin γMax
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hsqrt : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1ε
  have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hγMin_pos : 0 < γMin := div_pos hsqrt (mul_pos two_pos hL_pos)
  have hle_max : γMin ≤ γMax := div_le_div_of_nonneg_left hsqrt.le hL_pos (by linarith)
  refine ⟨hγMin_pos, hle_max, fun γk hγk ↦ ⟨hγk.1, fun u v ↦ ?_⟩⟩
  have hγk_sq : γk ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε := by
    calc γk ^ 2 * (L : ℝ) ^ 2
        ≤ γMax ^ 2 * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hγMin_pos.le.trans hγk.1) hγk.2 2)
            (sq_nonneg _)
      _ = (Real.sqrt (1 - ε)) ^ 2 := by dsimp only [γMax]; field_simp [hL_pos.ne']
      _ = 1 - ε := Real.sq_sqrt h1ε.le
  calc γk ^ 2 * ‖B u - B v‖ ^ 2
      ≤ γk ^ 2 * ((L : ℝ) ^ 2 * ‖u - v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (lipschitz_norm_sub_sq_le hB u v) (sq_nonneg γk)
    _ = (γk ^ 2 * (L : ℝ) ^ 2) * ‖u - v‖ ^ 2 := by ring
    _ ≤ (1 - ε) * ‖u - v‖ ^ 2 := mul_le_mul_of_nonneg_right hγk_sq (sq_nonneg _)

/-- Variable step-size weak convergence when $B$ is $L$-Lipschitz ($L > 0$), $0 < \varepsilon < 1$,
and each step size satisfies
$\gamma_k \in [\sqrt{1 - \varepsilon} / (2 L),\, \sqrt{1 - \varepsilon} / L]$. -/
theorem exists_mem_zeroSet_and_tendsto_toWeakSpace_of_mem_step_interval
    {A : H → Set H} {B : H → H} {L : NNReal} {γ : ℕ → ℝ} {ε : ℝ} {x y : ℕ → H}
    (hL : 0 < L) (hB : LipschitzWith L B) (hAB : IsMaximalMonotone (opAdd A (ofFun B)))
    (hS : (zeroSet (opAdd A (ofFun B))).Nonempty) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hγ_mem : ∀ k, γ k ∈ Set.Icc (Real.sqrt (1 - ε) / (2 * (L : ℝ))) (Real.sqrt (1 - ε) / (L : ℝ)))
    (hy : ∀ k, y k ∈ setResolvent A (γ k) (x k - γ k • B (x k)))
    (hx : ∀ k, x (k + 1) = y k + γ k • (B (x k) - B (y k))) :
    ∃ xTilde ∈ zeroSet (opAdd A (ofFun B)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xTilde)) := by
  obtain ⟨hγMin_pos, -, hint⟩ := exists_step_interval_of_lipschitzWith hL hB hε₁
  exact exists_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep hAB hS
    ⟨Real.sqrt (1 - ε) / (2 * (L : ℝ)), hγMin_pos, fun k ↦ (hint (γ k) (hγ_mem k)).1⟩ hε₀ hy hx
    fun k ↦ (hint (γ k) (hγ_mem k)).2 (x k) (y k)
/-- **Set-valued resolvent Tseng weak convergence (unique limit form)**: if $B$ is $L$-Lipschitz,
$A + B$ is maximally monotone with $(A + B)^{-1}(0) \neq \varnothing$, $\gamma > 0$,
$\varepsilon > 0$, $\gamma^2 L^2 \le 1 - \varepsilon$, $y_k \in J_{\gamma A}(x_k - \gamma B(x_k))$,
and $x_{k+1} = y_k + \gamma (B(x_k) - B(y_k))$ for all $k \in \mathbb{N}$, then
$\|x_k - y_k\| \to 0$ and $(x_k)$ and $(y_k)$ converge weakly to a unique
$\tilde{x} \in (A + B)^{-1}(0)$. -/
theorem existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent
    {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ} {x y : ℕ → H}
    (hB : LipschitzWith L B) (hAB : IsMaximalMonotone (opAdd A (ofFun B)))
    (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ : 0 < γ) (hε : 0 < ε) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε)
    (hy : ∀ k, y k ∈ setResolvent A γ (x k - γ • B (x k)))
    (hx : ∀ k, x (k + 1) = y k + γ • (B (x k) - B (y k))) :
    Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) ∧
      ∃! xTilde : H, xTilde ∈ zeroSet (opAdd A (ofFun B)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xTilde)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xTilde)) := by
  refine existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_varStep (γ := fun _ ↦ γ)
    hAB hS ⟨γ, hγ, fun _ ↦ le_rfl⟩ hε hy hx fun k ↦ ?_
  calc γ ^ 2 * ‖B (x k) - B (y k)‖ ^ 2
      ≤ γ ^ 2 * ((L : ℝ) ^ 2 * ‖x k - y k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (lipschitz_norm_sub_sq_le hB (x k) (y k)) (sq_nonneg γ)
    _ = (γ ^ 2 * (L : ℝ) ^ 2) * ‖x k - y k‖ ^ 2 := by ring
    _ ≤ (1 - ε) * ‖x k - y k‖ ^ 2 := mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
/-- **Set-valued resolvent Tseng weak convergence**: if $B$ is $L$-Lipschitz, $A + B$ is maximally
monotone with $(A + B)^{-1}(0) \neq \varnothing$, $\gamma > 0$, $\varepsilon > 0$,
$\gamma^2 L^2 \le 1 - \varepsilon$, $y_k \in J_{\gamma A}(x_k - \gamma B(x_k))$, and
$x_{k+1} = y_k + \gamma (B(x_k) - B(y_k))$ for all $k \in \mathbb{N}$, then $(x_k)$ converges
weakly to a zero of $A + B$. -/
theorem exists_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent
    {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ} {x y : ℕ → H}
    (hB : LipschitzWith L B) (hAB : IsMaximalMonotone (opAdd A (ofFun B)))
    (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ : 0 < γ) (hε : 0 < ε) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε)
    (hy : ∀ k, y k ∈ setResolvent A γ (x k - γ • B (x k)))
    (hx : ∀ k, x (k + 1) = y k + γ • (B (x k) - B (y k))) :
    ∃ xTilde ∈ zeroSet (opAdd A (ofFun B)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xTilde)) := by
  obtain ⟨-, xTilde, ⟨hmem, hweak, -⟩, -⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent hB hAB hS hγ hε hstep hy hx
  exact ⟨xTilde, hmem, hweak⟩
/-- **Trajectory existence and weak convergence for nonempty set-valued resolvents**: if
`setResolvent A γ z` is nonempty for every $z \in H$, $B$ is $L$-Lipschitz, $A + B$ is maximally
monotone with $(A + B)^{-1}(0) \neq \varnothing$, $\gamma > 0$, $\varepsilon > 0$, and
$\gamma^2 L^2 \le 1 - \varepsilon$, then from any initial point $x_0 \in H$ there exist sequences
$(x_k), (y_k)$ satisfying the set-valued Tseng recursion that converge weakly to a zero of
$A + B$. -/
theorem exists_seq_of_setResolvent_nonempty_and_tendsto_toWeakSpace
    {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ}
    (hB : LipschitzWith L B) (hRes_ne : ∀ z : H, (setResolvent A γ z).Nonempty)
    (hAB : IsMaximalMonotone (opAdd A (ofFun B))) (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ : 0 < γ) (hε : 0 < ε) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) (x₀ : H) :
    ∃ x y : ℕ → H, x 0 = x₀ ∧ (∀ k, y k ∈ setResolvent A γ (x k - γ • B (x k))) ∧
      (∀ k, x (k + 1) = y k + γ • (B (x k) - B (y k))) ∧
      ∃ xTilde ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xTilde)) := by
  let x : ℕ → H := tsengSplitSeq A B γ x₀
  let y : ℕ → H := tsengSplitMidSeq A B γ x₀
  have hy : ∀ k, y k ∈ setResolvent A γ (x k - γ • B (x k)) := fun k ↦
    tsengSplitMid_mem_setResolvent_of_nonempty (hRes_ne (x k - γ • B (x k)))
  have hx : ∀ k, x (k + 1) = y k + γ • (B (x k) - B (y k)) := fun _ ↦ rfl
  exact ⟨x, y, rfl, hy, hx,
    exists_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent hB hAB hS hγ hε hstep hy hx⟩
/-- **Unique weak-limit and vanishing-displacement theorem for `tsengSplitSeq`**: if $B$ is
$L$-Lipschitz, `setResolvent A γ` is single-valued on $H$, $A + B$ is maximally monotone with
$(A + B)^{-1}(0) \neq \varnothing$, $\gamma > 0$, $\varepsilon > 0$, and
$\gamma^2 L^2 \le 1 - \varepsilon$, then for every $x_0 \in H$:
`‖tsengSplitSeq A B γ x₀ k - tsengSplitMidSeq A B γ x₀ k‖ → 0` and both `tsengSplitSeq` and
`tsengSplitMidSeq` converge weakly to a unique $\tilde{x} \in (A + B)^{-1}(0)$. -/
theorem existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq
    {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hAB : IsMaximalMonotone (opAdd A (ofFun B))) (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ : 0 < γ) (hε : 0 < ε) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) (x₀ : H) :
    Tendsto (fun k ↦ ‖tsengSplitSeq A B γ x₀ k - tsengSplitMidSeq A B γ x₀ k‖) atTop (𝓝 0) ∧
      ∃! xTilde : H, xTilde ∈ zeroSet (opAdd A (ofFun B)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (tsengSplitSeq A B γ x₀ k))
          atTop (𝓝 (toWeakSpace ℝ H xTilde)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (tsengSplitMidSeq A B γ x₀ k))
          atTop (𝓝 (toWeakSpace ℝ H xTilde)) :=
  existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_of_setResolvent hB hAB hS hγ hε hstep
    (fun k ↦ tsengSplitMid_mem_setResolvent_of_nonempty
      (hRes (tsengSplitSeq A B γ x₀ k - γ • B (tsengSplitSeq A B γ x₀ k))).exists)
    (fun _ ↦ rfl)
/-- Asymptotic regularity of Tseng's splitting iterates under sum monotonicity:
$\|x_k - y_k\| \to 0$ as $k \to \infty$. -/
theorem tendsto_norm_tsengSplitSeq_sub_tsengSplitMidSeq_zero
    {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hAB : IsMaximalMonotone (opAdd A (ofFun B))) (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ : 0 < γ) (hε : 0 < ε) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) (x₀ : H) :
    Tendsto (fun k ↦ ‖tsengSplitSeq A B γ x₀ k - tsengSplitMidSeq A B γ x₀ k‖) atTop (𝓝 0) :=
  (existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq hB hRes hAB hS hγ hε hstep x₀).1
/-- **Weak convergence of Tseng's operator-splitting algorithm under sum maximal monotonicity**:
if $B : H \to H$ is $L$-Lipschitz, $J_{\gamma A}$ is well-defined and single-valued on $H$,
$A + B$ is maximally monotone with $(A + B)^{-1}(0) \neq \varnothing$, $\gamma > 0$,
$\varepsilon > 0$, and $\gamma^2 L^2 \le 1 - \varepsilon$, then for every initial point
$x_0 \in H$, the Tseng iterate sequence `tsengSplitSeq A B γ x₀` converges weakly to a zero
$\tilde{x} \in (A + B)^{-1}(0)$. -/
theorem exists_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq
    {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hAB : IsMaximalMonotone (opAdd A (ofFun B))) (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ : 0 < γ) (hε : 0 < ε) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) (x₀ : H) :
    ∃ xTilde ∈ zeroSet (opAdd A (ofFun B)),
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (tsengSplitSeq A B γ x₀ k))
        Filter.atTop (nhds (toWeakSpace ℝ H xTilde)) := by
  obtain ⟨-, xTilde, ⟨hmem, hweak, -⟩, -⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq hB hRes hAB hS hγ hε hstep x₀
  exact ⟨xTilde, hmem, hweak⟩
end WeakConvergence

section FiniteDimensionalStrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Strong convergence of Tseng's operator-splitting algorithm in finite dimensions**: on any
finite-dimensional real inner product space $H$, under Lipschitz continuity of $B$, single-valued
solvability of `setResolvent A γ`, maximal monotonicity of $A + B$, nonemptiness of
$(A + B)^{-1}(0)$, $\gamma > 0$, $\varepsilon > 0$, and $\gamma^2 L^2 \le 1 - \varepsilon$,
both `tsengSplitSeq A B γ x₀` and `tsengSplitMidSeq A B γ x₀` converge in norm to a unique zero
$\tilde{x} \in (A + B)^{-1}(0)$. -/
theorem exists_mem_zeroSet_and_tendsto_tsengSplitSeq_of_finiteDimensional
    {A : H → Set H} {B : H → H} {L : NNReal} {γ ε : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hAB : IsMaximalMonotone (opAdd A (ofFun B))) (hS : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (hγ : 0 < γ) (hε : 0 < ε) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - ε) (x₀ : H) :
    ∃! xTilde : H, xTilde ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (tsengSplitSeq A B γ x₀) atTop (𝓝 xTilde) ∧
      Tendsto (tsengSplitMidSeq A B γ x₀) atTop (𝓝 xTilde) := by
  obtain ⟨-, xTilde, ⟨hmem, hweak_x, hweak_y⟩, huniq⟩ :=
    existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_tsengSplitSeq hB hRes hAB hS hγ hε hstep x₀
  refine ⟨xTilde, ⟨hmem, tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hweak_x,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hweak_y⟩,
    fun z ⟨hz_mem, hz_x, hz_y⟩ ↦ ?_⟩
  exact huniq z ⟨hz_mem, ((toWeakSpaceCLM ℝ H).continuous.tendsto z).comp hz_x,
    ((toWeakSpaceCLM ℝ H).continuous.tendsto z).comp hz_y⟩

end FiniteDimensionalStrongConvergence

/-! ### Subsection 3.2: Strong Sum Monotonicity and Global Linear Convergence -/

section LinearConvergence

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strongly monotone residual inner-product inequality: if $A + B$ is $\alpha$-strongly monotone,
$\tilde{x} \in (A + B)^{-1}(0)$, $\gamma \neq 0$, and $y \in J_{\gamma A}(x - \gamma B(x))$, then
$\langle \gamma^{-1}(y - x) + B(x) - B(y),\, y - \tilde{x} \rangle \le -\alpha \|y - \tilde{x}\|^2$.
-/
theorem inner_residual_sub_le_neg_mul_norm_sq {A : H → Set H} {B : H → H} {γ α : ℝ}
    (hstrong : IsSetStronglyMonotone α (opAdd A (ofFun B))) {xTilde : H}
    (hxTilde : xTilde ∈ zeroSet (opAdd A (ofFun B))) (hγ : γ ≠ 0) {x y : H}
    (hy : y ∈ setResolvent A γ (x - γ • B x)) :
    ⟪γ⁻¹ • (y - x) + B x - B y, y - xTilde⟫_ℝ ≤ -α * ‖y - xTilde‖ ^ 2 := by
  have h := hstrong (neg_residual_mem_opAdd hγ hy) (mem_zeroSet_iff.mp hxTilde)
  rw [sub_zero, inner_neg_right, real_inner_comm] at h; linarith

/-- Strongly monotone step-displacement inner-product inequalities: if $A + B$ is $\alpha$-strongly
monotone, $\tilde{x} \in (A + B)^{-1}(0)$, $\gamma > 0$, $y \in J_{\gamma A}(x - \gamma B(x))$, and
$x^+ = y + \gamma (B(x) - B(y))$, then
$\langle x^+ - x,\, y - \tilde{x} \rangle \le -\gamma \alpha \|y - \tilde{x}\|^2$ and
$\langle x^+ - \tilde{x},\, y - \tilde{x} \rangle \le
\langle x - \tilde{x},\, y - \tilde{x} \rangle - \gamma \alpha \|y - \tilde{x}\|^2$. -/
theorem inner_step_sub_le_neg_mul_norm_sq {A : H → Set H} {B : H → H} {γ α : ℝ}
    (hstrong : IsSetStronglyMonotone α (opAdd A (ofFun B))) {xTilde : H}
    (hxTilde : xTilde ∈ zeroSet (opAdd A (ofFun B))) (hγ : 0 < γ) {x y xNext : H}
    (hy : y ∈ setResolvent A γ (x - γ • B x)) (hxNext : xNext = y + γ • (B x - B y)) :
    ⟪xNext - x, y - xTilde⟫_ℝ ≤ -γ * α * ‖y - xTilde‖ ^ 2 ∧
      ⟪xNext - xTilde, y - xTilde⟫_ℝ ≤
        ⟪x - xTilde, y - xTilde⟫_ℝ - γ * α * ‖y - xTilde‖ ^ 2 := by
  have hres := inner_residual_sub_le_neg_mul_norm_sq hstrong hxTilde hγ.ne' hy
  have hstep : xNext - x = γ • (γ⁻¹ • (y - x) + B x - B y) := by
    rw [hxNext, show γ⁻¹ • (y - x) + B x - B y = γ⁻¹ • (y - x) + (B x - B y) by abel, smul_add,
      smul_inv_smul₀ hγ.ne']; abel
  have h1 : ⟪xNext - x, y - xTilde⟫_ℝ ≤ -γ * α * ‖y - xTilde‖ ^ 2 := by
    rw [hstep, real_inner_smul_left]; linarith [mul_le_mul_of_nonneg_left hres hγ.le]
  have hsub :
      ⟪xNext - xTilde, y - xTilde⟫_ℝ - ⟪x - xTilde, y - xTilde⟫_ℝ = ⟪xNext - x, y - xTilde⟫_ℝ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  exact ⟨h1, by linarith⟩
/-- General strongly monotone one-step squared-norm contraction for a set-valued resolvent step:
if $B$ is $L$-Lipschitz, $A + B$ is $\alpha$-strongly monotone ($\alpha > 0$),
$\tilde{x} \in (A + B)^{-1}(0)$, $\gamma > 0$, $\gamma^2 L^2 \le 1 - 2 \gamma \alpha$,
$y \in J_{\gamma A}(x - \gamma B(x))$, and $x^+ = y + \gamma (B(x) - B(y))$, then
$\|x^+ - \tilde{x}\|^2 \le \|x - \tilde{x}\|^2 -
2 \gamma \alpha (\|x - y\|^2 + \|y - \tilde{x}\|^2)$ and
$\|x^+ - \tilde{x}\|^2 \le (1 - \gamma \alpha) \|x - \tilde{x}\|^2$. -/
theorem norm_sub_sq_le_of_isSetStronglyMonotone_of_mem_setResolvent
    {A : H → Set H} {B : H → H} {L : NNReal} {γ α : ℝ}
    (hB : LipschitzWith L B) (hstrong : IsSetStronglyMonotone α (opAdd A (ofFun B)))
    {xTilde : H} (hxTilde : xTilde ∈ zeroSet (opAdd A (ofFun B)))
    (hγ : 0 < γ) (hα : 0 < α) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - 2 * γ * α)
    {x y xNext : H} (hy : y ∈ setResolvent A γ (x - γ • B x))
    (hxNext : xNext = y + γ • (B x - B y)) :
    ‖xNext - xTilde‖ ^ 2 ≤
        ‖x - xTilde‖ ^ 2 - 2 * γ * α * (‖x - y‖ ^ 2 + ‖y - xTilde‖ ^ 2) ∧
      ‖xNext - xTilde‖ ^ 2 ≤ (1 - γ * α) * ‖x - xTilde‖ ^ 2 := by
  have hin := (inner_step_sub_le_neg_mul_norm_sq hstrong hxTilde hγ hy hxNext).2
  have h1 := two_mul_inner_sub_eq xNext y xTilde
  have h2 := two_mul_inner_sub_eq x y xTilde
  have hxy : ‖xNext - y‖ ^ 2 = γ ^ 2 * ‖B x - B y‖ ^ 2 := by
    rw [hxNext, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have hlip := mul_le_mul_of_nonneg_left (lipschitz_norm_sub_sq_le hB x y) (sq_nonneg γ)
  have hstep_mul := mul_le_mul_of_nonneg_right hstep (sq_nonneg ‖x - y‖)
  have hineq1 : ‖xNext - xTilde‖ ^ 2 ≤
      ‖x - xTilde‖ ^ 2 - 2 * γ * α * (‖x - y‖ ^ 2 + ‖y - xTilde‖ ^ 2) := by linarith
  have htri : ‖x - xTilde‖ ≤ ‖x - y‖ + ‖y - xTilde‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - xTilde)
  have htri_sq : ‖x - xTilde‖ ^ 2 ≤ (‖x - y‖ + ‖y - xTilde‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hpara : ‖x - xTilde‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖y - xTilde‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x - y‖ - ‖y - xTilde‖)]
  exact ⟨hineq1, by linarith [mul_le_mul_of_nonneg_left hpara (mul_nonneg hγ.le hα.le)]⟩
/-- **Strongly monotone one-step contraction for `tsengSplitStep`**: if $B$ is $L$-Lipschitz,
`setResolvent A γ` is single-valued on $H$, $A + B$ is $\alpha$-strongly monotone ($\alpha > 0$),
$\tilde{x} \in (A + B)^{-1}(0)$, $\gamma > 0$, and $\gamma^2 L^2 \le 1 - 2 \gamma \alpha$, then
$\|\mathrm{tsengSplitStep}(A, B, \gamma, x) - \tilde{x}\|^2 \le
\|x - \tilde{x}\|^2 - 2 \gamma \alpha (\|x - y\|^2 + \|y - \tilde{x}\|^2)
\le (1 - \gamma \alpha)\|x - \tilde{x}\|^2$ where
$y = \mathrm{tsengSplitMid}(A, B, \gamma, x)$. -/
theorem tsengSplitStep_norm_sub_sq_le_of_isSetStronglyMonotone
    {A : H → Set H} {B : H → H} {L : NNReal} {γ α : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hstrong : IsSetStronglyMonotone α (opAdd A (ofFun B)))
    {xTilde : H} (hxTilde : xTilde ∈ zeroSet (opAdd A (ofFun B)))
    (hγ : 0 < γ) (hα : 0 < α) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - 2 * γ * α) (x : H) :
    ‖tsengSplitStep A B γ x - xTilde‖ ^ 2 ≤
        ‖x - xTilde‖ ^ 2 -
          2 * γ * α * (‖x - tsengSplitMid A B γ x‖ ^ 2 + ‖tsengSplitMid A B γ x - xTilde‖ ^ 2) ∧
      ‖tsengSplitStep A B γ x - xTilde‖ ^ 2 ≤ (1 - γ * α) * ‖x - xTilde‖ ^ 2 :=
  norm_sub_sq_le_of_isSetStronglyMonotone_of_mem_setResolvent hB hstrong hxTilde hγ hα hstep
    (tsengSplitMid_mem_setResolvent_of_nonempty (hRes (x - γ • B x)).exists)
    (tsengSplitStep_apply A B γ x)
/-- **Contraction-factor bounds**: whenever $\gamma > 0$, $\alpha > 0$, and
$\gamma^2 L^2 \le 1 - 2 \gamma \alpha$, the squared-norm factor $1 - \gamma \alpha$ satisfies
$1 / 2 \le 1 - \gamma \alpha < 1$ (hence $0 < 1 - \gamma \alpha$) and the norm factor
$\sqrt{1 - \gamma \alpha}$ satisfies $0 < \sqrt{1 - \gamma \alpha} < 1$. -/
theorem tsengSplit_linear_rate_bounds {γ α L : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hstep : γ ^ 2 * L ^ 2 ≤ 1 - 2 * γ * α) :
    1 / 2 ≤ 1 - γ * α ∧ 0 < 1 - γ * α ∧ 1 - γ * α < 1 ∧
      0 < Real.sqrt (1 - γ * α) ∧ Real.sqrt (1 - γ * α) < 1 := by
  have hnn : 0 ≤ γ ^ 2 * L ^ 2 := mul_nonneg (sq_nonneg γ) (sq_nonneg L)
  have hhalf : 1 / 2 ≤ 1 - γ * α := by linarith
  have hpos : 0 < 1 - γ * α := by linarith
  have hlt : 1 - γ * α < 1 := by nlinarith
  exact ⟨hhalf, hpos, hlt, Real.sqrt_pos.mpr hpos,
    lt_of_lt_of_eq (Real.sqrt_lt_sqrt hpos.le hlt) Real.sqrt_one⟩
/-- Geometric squared-norm decay of `tsengSplitSeq` toward a zero $\tilde{x} \in (A + B)^{-1}(0)$:
$\|x_k - \tilde{x}\|^2 \le (1 - \gamma \alpha)^k \|x_0 - \tilde{x}\|^2$ for all
$k \in \mathbb{N}$. -/
theorem tsengSplitSeq_norm_sub_sq_le_pow_of_isSetStronglyMonotone
    {A : H → Set H} {B : H → H} {L : NNReal} {γ α : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hstrong : IsSetStronglyMonotone α (opAdd A (ofFun B)))
    {xTilde : H} (hxTilde : xTilde ∈ zeroSet (opAdd A (ofFun B)))
    (hγ : 0 < γ) (hα : 0 < α) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - 2 * γ * α)
    (x₀ : H) (k : ℕ) :
    ‖tsengSplitSeq A B γ x₀ k - xTilde‖ ^ 2 ≤ (1 - γ * α) ^ k * ‖x₀ - xTilde‖ ^ 2 := by
  have hq_nn : 0 ≤ 1 - γ * α := (tsengSplit_linear_rate_bounds hγ hα hstep).2.1.le
  induction k with
  | zero => simp
  | succ m ih =>
    rw [tsengSplitSeq_succ]
    calc ‖tsengSplitStep A B γ (tsengSplitSeq A B γ x₀ m) - xTilde‖ ^ 2
        ≤ (1 - γ * α) * ‖tsengSplitSeq A B γ x₀ m - xTilde‖ ^ 2 :=
          (tsengSplitStep_norm_sub_sq_le_of_isSetStronglyMonotone hB hRes hstrong hxTilde hγ hα
            hstep _).2
      _ ≤ (1 - γ * α) * ((1 - γ * α) ^ m * ‖x₀ - xTilde‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hq_nn
      _ = (1 - γ * α) ^ (m + 1) * ‖x₀ - xTilde‖ ^ 2 := by rw [pow_succ']; ring
/-- Geometric norm decay of `tsengSplitSeq` toward a zero $\tilde{x} \in (A + B)^{-1}(0)$:
$\|x_k - \tilde{x}\| \le (\sqrt{1 - \gamma \alpha})^k \|x_0 - \tilde{x}\|$ for all
$k \in \mathbb{N}$. -/
theorem tsengSplitSeq_norm_sub_le_pow_sqrt_of_isSetStronglyMonotone
    {A : H → Set H} {B : H → H} {L : NNReal} {γ α : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hstrong : IsSetStronglyMonotone α (opAdd A (ofFun B)))
    {xTilde : H} (hxTilde : xTilde ∈ zeroSet (opAdd A (ofFun B)))
    (hγ : 0 < γ) (hα : 0 < α) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - 2 * γ * α)
    (x₀ : H) (k : ℕ) :
    ‖tsengSplitSeq A B γ x₀ k - xTilde‖ ≤ (Real.sqrt (1 - γ * α)) ^ k * ‖x₀ - xTilde‖ := by
  have hrate := tsengSplit_linear_rate_bounds hγ hα hstep
  have hsq := tsengSplitSeq_norm_sub_sq_le_pow_of_isSetStronglyMonotone hB hRes hstrong hxTilde hγ
    hα hstep x₀ k
  have hrhs_nn : 0 ≤ (Real.sqrt (1 - γ * α)) ^ k * ‖x₀ - xTilde‖ :=
    mul_nonneg (pow_nonneg hrate.2.2.2.1.le k) (norm_nonneg _)
  have hsq_eq : ((Real.sqrt (1 - γ * α)) ^ k * ‖x₀ - xTilde‖) ^ 2 =
      (1 - γ * α) ^ k * ‖x₀ - xTilde‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hrate.2.1.le]
  rw [← hsq_eq] at hsq
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs_nn] at habs
/-- Strong norm convergence of both `tsengSplitSeq` and `tsengSplitMidSeq` to a zero
$\tilde{x} \in (A + B)^{-1}(0)$ under $\alpha$-strong monotonicity of $A + B$ ($\alpha > 0$) and
$\gamma^2 L^2 \le 1 - 2 \gamma \alpha$. -/
theorem tendsto_tsengSplitSeq_of_isSetStronglyMonotone
    {A : H → Set H} {B : H → H} {L : NNReal} {γ α : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hstrong : IsSetStronglyMonotone α (opAdd A (ofFun B)))
    {xTilde : H} (hxTilde : xTilde ∈ zeroSet (opAdd A (ofFun B)))
    (hγ : 0 < γ) (hα : 0 < α) (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - 2 * γ * α) (x₀ : H) :
    Tendsto (tsengSplitSeq A B γ x₀) atTop (𝓝 xTilde) ∧
      Tendsto (tsengSplitMidSeq A B γ x₀) atTop (𝓝 xTilde) := by
  have hrate := tsengSplit_linear_rate_bounds hγ hα hstep
  have hpow : Tendsto (fun k : ℕ ↦ (Real.sqrt (1 - γ * α)) ^ k * ‖x₀ - xTilde‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate.2.2.2.1.le hrate.2.2.2.2).mul_const
      ‖x₀ - xTilde‖
  have hx_norm : Tendsto (fun k ↦ ‖tsengSplitSeq A B γ x₀ k - xTilde‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (tsengSplitSeq_norm_sub_le_pow_sqrt_of_isSetStronglyMonotone hB hRes hstrong hxTilde hγ hα
        hstep x₀) hpow
  have hy_sq : Tendsto (fun k ↦ ‖tsengSplitMidSeq A B γ x₀ k - xTilde‖ ^ 2) atTop (𝓝 0) := by
    have hx_sq : Tendsto (fun k ↦ (2 * γ * α)⁻¹ * ‖tsengSplitSeq A B γ x₀ k - xTilde‖ ^ 2)
        atTop (𝓝 0) := by simpa using (hx_norm.pow 2).const_mul (2 * γ * α)⁻¹
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hx_sq
    have hone := (tsengSplitStep_norm_sub_sq_le_of_isSetStronglyMonotone hB hRes hstrong hxTilde
      hγ hα hstep (tsengSplitSeq A B γ x₀ k)).1
    rw [← tsengSplitMidSeq_apply] at hone
    have hpos : 0 < 2 * γ * α := by positivity
    have hle : 2 * γ * α * ‖tsengSplitMidSeq A B γ x₀ k - xTilde‖ ^ 2 ≤
        ‖tsengSplitSeq A B γ x₀ k - xTilde‖ ^ 2 := by
      nlinarith [sq_nonneg ‖tsengSplitStep A B γ (tsengSplitSeq A B γ x₀ k) - xTilde‖,
        sq_nonneg ‖tsengSplitSeq A B γ x₀ k - tsengSplitMidSeq A B γ x₀ k‖]
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
  have hy_norm : Tendsto (fun k ↦ ‖tsengSplitMidSeq A B γ x₀ k - xTilde‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hy_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hx_norm,
    tendsto_iff_norm_sub_tendsto_zero.mpr hy_norm⟩

end InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence and uniqueness of a zero for maximally strongly monotone operators**: if
$M : H \to \mathcal{P}(H)$ is maximally monotone and $\alpha$-strongly monotone ($\alpha > 0$) on a
real Hilbert space $H$, then $0 \in M(\tilde{x})$ admits a unique solution $\tilde{x} \in H$. -/
theorem existsUnique_mem_zeroSet_of_isSetStronglyMonotone {M : H → Set H} {α : ℝ}
    (hM : IsMaximalMonotone M) (hα : 0 < α) (hstrong : IsSetStronglyMonotone α M) :
    ∃! xTilde : H, xTilde ∈ zeroSet M := by
  have hcontract := hM.contractingWith_resolvent_of_isSetStronglyMonotone zero_lt_one hα hstrong
  obtain ⟨xTilde, hfix, -, -⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top 0 (resolvent M 1 0))
  refine ⟨xTilde, (hM.isFixedPt_resolvent_iff zero_lt_one).mp hfix, fun y hy ↦ ?_⟩
  exact hcontract.fixedPoint_unique' ((hM.isFixedPt_resolvent_iff zero_lt_one).mpr hy) hfix
/-- **Global linear convergence of Tseng's operator-splitting algorithm under strong sum
monotonicity**: if $B : H \to H$ is $L$-Lipschitz, $J_{\gamma A}$ is well-defined and single-valued
on $H$, $A + B$ is maximally monotone and $\alpha$-strongly monotone for some $\alpha > 0$,
$\gamma > 0$, and $\gamma^2 L^2 \le 1 - 2 \gamma \alpha$, then for every initial point
$x_0 \in H$ there exists a unique zero $\tilde{x} \in (A + B)^{-1}(0)$, and the Tseng iterates
satisfy $\|x_k - \tilde{x}\|^2 \le (1 - \gamma \alpha)^k \|x_0 - \tilde{x}\|^2$,
$\|x_k - \tilde{x}\| \le (\sqrt{1 - \gamma \alpha})^k \|x_0 - \tilde{x}\|$, and converge strongly
to $\tilde{x}$. -/
theorem existsUnique_zeroSet_and_linear_convergence_tsengSplitSeq
    {A : H → Set H} {B : H → H} {L : NNReal} {γ α : ℝ}
    (hB : LipschitzWith L B) (hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A γ z)
    (hAB : IsMaximalMonotone (opAdd A (ofFun B))) (hα : 0 < α)
    (hstrong : IsSetStronglyMonotone α (opAdd A (ofFun B))) (hγ : 0 < γ)
    (hstep : γ ^ 2 * (L : ℝ) ^ 2 ≤ 1 - 2 * γ * α) (x₀ : H) :
    ∃! xTilde : H, xTilde ∈ zeroSet (opAdd A (ofFun B)) ∧
      (∀ k : ℕ, ‖tsengSplitSeq A B γ x₀ k - xTilde‖ ^ 2 ≤ (1 - γ * α) ^ k * ‖x₀ - xTilde‖ ^ 2) ∧
      (∀ k : ℕ, ‖tsengSplitSeq A B γ x₀ k - xTilde‖ ≤
        (Real.sqrt (1 - γ * α)) ^ k * ‖x₀ - xTilde‖) ∧
      Filter.Tendsto (tsengSplitSeq A B γ x₀) Filter.atTop (nhds xTilde) := by
  obtain ⟨xTilde, hxTilde, huniq⟩ :=
    existsUnique_mem_zeroSet_of_isSetStronglyMonotone hAB hα hstrong
  refine ⟨xTilde, ⟨hxTilde,
    tsengSplitSeq_norm_sub_sq_le_pow_of_isSetStronglyMonotone hB hRes hstrong hxTilde hγ hα
      hstep x₀,
    tsengSplitSeq_norm_sub_le_pow_sqrt_of_isSetStronglyMonotone hB hRes hstrong hxTilde hγ hα
      hstep x₀,
    (tendsto_tsengSplitSeq_of_isSetStronglyMonotone hB hRes hstrong hxTilde hγ hα hstep x₀).1⟩,
    fun z hz ↦ huniq z hz.1⟩

/-- **Intended-domain non-vacuity witness with a strictly non-monotone summand**: on every
nontrivial real Hilbert space $H$, there exist $A : H \to \mathcal{P}(H)$, $B : H \to H$, and
$x_0 \neq 0$ such that $A$ is **not** monotone, yet `setResolvent A (1/4)` is single-valued on $H$,
$B$ is $2$-Lipschitz, $A + B$ is maximally monotone and $1$-strongly monotone, and both weak and
global linear convergence of `tsengSplitSeq A B (1/4) x₀` apply. -/
theorem exists_nonmonotone_summand_tsengSplitSeq_convergence [Nontrivial H] :
    ∃ (A : H → Set H) (B : H → H) (x₀ : H),
      x₀ ≠ 0 ∧ ¬ IsSetMonotone A ∧ LipschitzWith 2 B ∧
      (∀ z : H, ∃! y : H, y ∈ setResolvent A (1 / 4 : ℝ) z) ∧
      IsMaximalMonotone (opAdd A (ofFun B)) ∧
      IsSetStronglyMonotone 1 (opAdd A (ofFun B)) ∧
      (∀ k : ℕ, ‖tsengSplitSeq A B (1 / 4 : ℝ) x₀ k‖ ≤
        (Real.sqrt (3 / 4 : ℝ)) ^ k * ‖x₀‖) ∧
      Tendsto (tsengSplitSeq A B (1 / 4 : ℝ) x₀) atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let A : H → Set H := ofFun (fun x : H ↦ -x)
  let B : H → H := fun x : H ↦ (2 : ℝ) • x
  have hB : LipschitzWith 2 B := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [B, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_ofNat, NNReal.coe_ofNat, le_rfl]
  have hRes : ∀ z : H, ∃! y : H, y ∈ setResolvent A (1 / 4 : ℝ) z := fun z ↦ by
    refine ⟨(4 / 3 : ℝ) • z, ?_, fun y hy ↦ ?_⟩
    · dsimp only; rw [mem_setResolvent_iff]
      refine ⟨-((4 / 3 : ℝ) • z), rfl, ?_⟩
      rw [smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]; norm_num
    · dsimp only at hy; rw [mem_setResolvent_iff] at hy
      obtain ⟨u, hu, hyz⟩ := hy
      rw [mem_ofFun_iff] at hu; subst hu
      have h34 : (3 / 4 : ℝ) • y = z := by
        calc (3 / 4 : ℝ) • y = (1 - 1 / 4 : ℝ) • y := by norm_num
          _ = y + (1 / 4 : ℝ) • (-y) := by rw [sub_smul, one_smul, smul_neg, sub_eq_add_neg]
          _ = z := hyz
      rw [← h34, smul_smul]; norm_num
  have hsum_eq : opAdd A (ofFun B) = ofFun (id : H → H) := by
    rw [opAdd_ofFun]; congr 1; funext x; simp [B, two_smul]
  have hAB : IsMaximalMonotone (opAdd A (ofFun B)) := hsum_eq ▸ isMaximalMonotone_ofFun_id
  have hstrong : IsSetStronglyMonotone 1 (opAdd A (ofFun B)) := by
    rw [hsum_eq, isSetStronglyMonotone_ofFun_iff]; intro u v; simp
  have h0 : (0 : H) ∈ zeroSet (opAdd A (ofFun B)) := by simp [hsum_eq]
  have hstep : (1 / 4 : ℝ) ^ 2 * ((2 : NNReal) : ℝ) ^ 2 ≤ 1 - 2 * (1 / 4 : ℝ) * 1 := by norm_num
  obtain ⟨xTilde, ⟨hxTilde, -, hdecay, htend⟩, -⟩ :=
    existsUnique_zeroSet_and_linear_convergence_tsengSplitSeq hB hRes hAB zero_lt_one hstrong
      (by positivity) hstep x₀
  have hx0 : xTilde = 0 :=
    (existsUnique_mem_zeroSet_of_isSetStronglyMonotone hAB zero_lt_one hstrong).unique hxTilde h0
  subst hx0
  refine ⟨A, B, x₀, hx₀, not_isSetMonotone_ofFun_neg, hB, hRes, hAB, hstrong, fun k ↦ ?_, htend⟩
  have hk := hdecay k
  rwa [sub_zero, sub_zero, show 1 - (1 / 4 : ℝ) * 1 = (3 / 4 : ℝ) by norm_num] at hk
end LinearConvergence

end Papers.arxiv_2609_29552
