module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Liang and Luo Luo,
   "On the Complexity of Finding Stationary Points in Stochastic (L_0, L_1)-Smooth Nonconvex
   Optimization", arXiv:2610.21692 (v1), https://arxiv.org/abs/2610.21692.
   Original paper copyright (c) 2026 Yanpeng Liang, Luo Luo (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode (Sec. 5 disclaimer of warranties;
   provided without warranties). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import PaperLib.Optimization.FirstOrder.ZeroChainExt
public import Papers.arxiv_2610_21692.Components

import PaperLib.Optimization.FirstOrder.SmoothedNormalizedDescent
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Deterministic Hard Zero-Chain Objective and Relaxed-Smoothness Properties

Construction and analysis of the $T$-dimensional deterministic hard zero-chain objective
$\bar f_T : \mathbb{R}^T \to \mathbb{R}$ (`EuclideanSpace ℝ (Fin T) → ℝ`) from Section 3
(`\label{sec:L0-L1-smooth}`) and Appendix A.3 of Yanpeng Liang and Luo Luo, *On the Complexity of
Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization*
(`arXiv:2610.21692v1`):

1. **Component terms `hardChainTerm` ($A_i(y)$)**: $C^2$ regularity, explicit coordinate
   gradient, vanishing and prefix-truncation invariance under coordinate bounds, and uniform
   value and gradient-norm bounds (`|A_i(y)| < 2`, `‖∇ A_1(y)‖ ≤ 1`, `‖∇ A_i(y)‖ ≤ 9`).
2. **Hard zero-chain objective `hardChain` ($\bar f_T(y) = \sum_{i=1}^T A_i(y)$)**: $C^2$
   regularity, explicit coordinate gradient, diagonal Hessian in the saturated regime
   `∀ i, 1 < |y_i|`, and negative directional derivative certificate when `∃ i, |y_i| ≤ 1`.
3. **Structural properties of $\bar f_T$ (`\label{lem:hard-chain-properties}`,
   `\label{remark:fT}`)**: optimality gap `2T - 1`, uniform bounds `‖∇ f̄_T(y)‖ ≤ 9√T` and
   `‖∇² f̄_T(y)‖ ≤ 58`, gradient lower bound `> 2 / 5` on `∃ i, |y_i| ≤ 1`, self-bounding Hessian
   `‖∇² f̄_T(y)‖ ≤ 160 ‖∇ f̄_T(y)‖`, zero-chain progress `prog_0(∇ f̄_T(y)) ≤ prog_{1/4}(y) + 1`,
   and `IsLocalL0L1Smooth 0 320 (hardChain T)`.

## Main declarations

- **Component terms (`A_i`)**: `hardChainTerm`, `hardChainTerm_def`, `hardChainTerm_zero`,
  `hardChainTerm_of_pos`, `contDiff_hardChainTerm`, `differentiable_hardChainTerm`,
  `gradient_hardChainTerm_apply`, `hardChainTerm_eq_zero_of_abs_le_half`,
  `gradient_hardChainTerm_eq_zero_of_abs_le_half`, `hardChainTerm_coordTrunc_eq`,
  `gradient_hardChainTerm_coordTrunc_eq`, `abs_hardChainTerm_zero_lt_two`,
  `norm_gradient_hardChainTerm_zero_le_one`, `abs_hardChainTerm_le_two`,
  `neg_two_lt_hardChainTerm`, `norm_gradient_hardChainTerm_le_nine`.
- **Hard zero-chain (`f̄_T`)**: `hardChain`, `hardChain_def`, `contDiff_hardChain`,
  `differentiable_hardChain`, `contDiff_one_gradient_hardChain`, `gradient_hardChain_apply`,
  `gradient_hardChain_apply_of_forall_one_lt_abs`,
  `norm_fderiv_gradient_hardChain_le_two_mul_sup_of_forall_one_lt_abs`,
  `exists_index_abs_le_one_and_gradient_hardChain_lt`.
- **Lemma 3.2 & Remark 2**: `hardChain_zero`, `bddBelow_range_hardChain`,
  `sInf_range_hardChain`, `hardChain_zero_sub_sInf`, `norm_gradient_hardChain_le`,
  `norm_fderiv_gradient_hardChain_le`, `two_fifths_lt_norm_gradient_hardChain`,
  `two_fifths_le_norm_gradient_hardChain`, `norm_fderiv_gradient_hardChain_le_mul_norm_gradient`,
  `coordProg_gradient_hardChain_le`, `hardChain_properties`, `isLocalL0L1Smooth_hardChain`.

## Source correspondence

- `\eqref{eq:hard-zero-chain}`, `\eqref{eq:hard-zero-chain1}`: `hardChainTerm`, `hardChain`.
- `\eqref{eq:hard-chain-origin}`, `\eqref{eq:hard-chain-infimum}`: `hardChain_zero`,
  `bddBelow_range_hardChain`, `sInf_range_hardChain`, `hardChain_zero_sub_sInf`.
- `\eqref{eq:hard-chain-gradient-coordinate}`, `\eqref{eq:hard-chain-hessian-bound}`:
  `gradient_hardChain_apply`, `norm_gradient_hardChain_le`, `norm_fderiv_gradient_hardChain_le`.
- `\eqref{eq:hard-chain-certificate}`, `\eqref{eq:global-unfinished-gradient}`:
  `exists_index_abs_le_one_and_gradient_hardChain_lt`, `two_fifths_lt_norm_gradient_hardChain`,
  `two_fifths_le_norm_gradient_hardChain`.
- `\eqref{eq:hard-chain-saturated-gradient}`, `\eqref{eq:global-completed-hessian-bound}`:
  `gradient_hardChain_apply_of_forall_one_lt_abs`,
  `norm_fderiv_gradient_hardChain_le_two_mul_sup_of_forall_one_lt_abs`.
- `\label{lem:hard-chain-properties}`, `\label{item:zero-chain-progress}`, `\label{remark:fT}`:
  `norm_fderiv_gradient_hardChain_le_mul_norm_gradient`, `coordProg_gradient_hardChain_le`,
  `hardChain_properties`, `isLocalL0L1Smooth_hardChain`.
- `\eqref{eq:Bi-right-zero}`, `\eqref{eq:Aj-bound}`, `\eqref{eq:grad-Aj-bound}`:
  `hardChainTerm_eq_zero_of_abs_le_half`, `gradient_hardChainTerm_eq_zero_of_abs_le_half`,
  `hardChainTerm_coordTrunc_eq`, `gradient_hardChainTerm_coordTrunc_eq`,
  `abs_hardChainTerm_le_two`, `norm_gradient_hardChainTerm_le_nine`.
-/

public section

open Filter Finset Optimization Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2610_21692

/-! ### 1. Coordinate calculus helpers -/

private lemma hasFDerivAt_comp_proj {T : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin T)
    (y : EuclideanSpace ℝ (Fin T)) (hg : HasDerivAt g g' (y k)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin T) ↦ g (z k))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) k) y :=
  hg.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

private lemma hasFDerivAt_comp_neg_proj {T : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin T)
    (y : EuclideanSpace ℝ (Fin T)) (hg : HasDerivAt g g' (-y k)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin T) ↦ g (-z k))
      ((-g') • EuclideanSpace.proj (𝕜 := ℝ) k) y :=
  (hg.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fun_neg).congr_fderiv
    (by rw [smul_neg, neg_smul])

private lemma gradient_apply_of_hasFDerivAt {T : ℕ} {f : EuclideanSpace ℝ (Fin T) → ℝ}
    {L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ} {y : EuclideanSpace ℝ (Fin T)}
    (hf : HasFDerivAt f L y) (j : Fin T) :
    gradient f y j = L (EuclideanSpace.single j (1 : ℝ)) := by
  have heq : L = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) (gradient f y) :=
    hf.unique hf.differentiableAt.hasGradientAt.hasFDerivAt
  rw [heq, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp

private lemma euclideanSpace_sum_apply {T : ℕ} {α : Type*} (s : Finset α)
    (v : α → EuclideanSpace ℝ (Fin T)) (j : Fin T) :
    (∑ a ∈ s, v a) j = ∑ a ∈ s, v a j :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) v s

/-! ### 2. Component terms `hardChainTerm` ($A_i(y)$) -/

/-- **Hard zero-chain component term** $A_i(y)$ on `EuclideanSpace ℝ (Fin T)`:
for `i.val = 0` ($i = 1$), $A_1(y) = -\phi(y_1)$; for `0 < i.val` ($i \ge 2$),
$A_i(y) = \psi(-y_{i-1})\phi(-y_i) - \psi(y_{i-1})\phi(y_i)$. -/
noncomputable def hardChainTerm {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  if i.val = 0 then -gatePhi (y i)
  else
    let prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
    gatePsi (-y prev) * gatePhi (-y i) - gatePsi (y prev) * gatePhi (y i)

/-- Definitional unfolding of `hardChainTerm`. -/
theorem hardChainTerm_def {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    hardChainTerm i y =
      if i.val = 0 then -gatePhi (y i)
      else
        let prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
        gatePsi (-y prev) * gatePhi (-y i) - gatePsi (y prev) * gatePhi (y i) := by rfl

/-- Evaluation of `hardChainTerm` at the initial coordinate `i.val = 0` ($i = 1$). -/
@[simp, grind =]
theorem hardChainTerm_zero {T : ℕ} {i : Fin T} (hi : i.val = 0)
    (y : EuclideanSpace ℝ (Fin T)) :
    hardChainTerm i y = -gatePhi (y i) := by simp [hardChainTerm_def, hi]

/-- Evaluation of `hardChainTerm` at successor coordinates `0 < i.val` ($i \ge 2$). -/
@[simp, grind =]
theorem hardChainTerm_of_pos {T : ℕ} {i : Fin T} (hi : 0 < i.val)
    (y : EuclideanSpace ℝ (Fin T)) :
    hardChainTerm i y =
      gatePsi (-y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩) * gatePhi (-y i) -
        gatePsi (y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩) * gatePhi (y i) := by
  simp [hardChainTerm_def, hi.ne']

/-- Evaluation of `hardChainTerm i` at the origin `0`: `-1` when `i.val = 0` and `0` otherwise. -/
@[simp, grind =]
theorem hardChainTerm_zero_vec {T : ℕ} (i : Fin T) :
    hardChainTerm i (0 : EuclideanSpace ℝ (Fin T)) = if i.val = 0 then -1 else 0 := by
  by_cases hi : i.val = 0 <;> simp [hardChainTerm_def, hi]

/-- Twice continuous differentiability ($C^2$) of `hardChainTerm i`. -/
theorem contDiff_hardChainTerm {T : ℕ} (i : Fin T) : ContDiff ℝ 2 (hardChainTerm i) := by
  by_cases hi : i.val = 0
  · rw [show hardChainTerm i = fun y ↦ -gatePhi (EuclideanSpace.proj (𝕜 := ℝ) i y) from
      funext (hardChainTerm_zero hi)]
    exact (contDiff_gatePhi.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).neg
  · set prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
    rw [show hardChainTerm i = fun y : EuclideanSpace ℝ (Fin T) ↦
        gatePsi (-EuclideanSpace.proj (𝕜 := ℝ) prev y) *
          gatePhi (-EuclideanSpace.proj (𝕜 := ℝ) i y) -
        gatePsi (EuclideanSpace.proj (𝕜 := ℝ) prev y) *
          gatePhi (EuclideanSpace.proj (𝕜 := ℝ) i y) from
      funext (hardChainTerm_of_pos (Nat.pos_of_ne_zero hi))]
    exact ((contDiff_gatePsi.comp (EuclideanSpace.proj (𝕜 := ℝ) prev).contDiff.neg).mul
      (contDiff_gatePhi.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.neg)).sub
      ((contDiff_gatePsi.comp (EuclideanSpace.proj (𝕜 := ℝ) prev).contDiff).mul
        (contDiff_gatePhi.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))

/-- Continuous differentiability ($C^1$) of `hardChainTerm i`. -/
theorem contDiff_one_hardChainTerm {T : ℕ} (i : Fin T) : ContDiff ℝ 1 (hardChainTerm i) :=
  (contDiff_hardChainTerm i).of_le (by norm_num)

/-- Everywhere differentiability of `hardChainTerm i`. -/
theorem differentiable_hardChainTerm {T : ℕ} (i : Fin T) : Differentiable ℝ (hardChainTerm i) :=
  (contDiff_one_hardChainTerm i).differentiable one_ne_zero

/-- Explicit Fréchet derivative of `hardChainTerm i` at `y`. -/
theorem hasFDerivAt_hardChainTerm {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (hardChainTerm i)
      (if i.val = 0 then (-deriv gatePhi (y i)) • EuclideanSpace.proj (𝕜 := ℝ) i
      else
        let prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
        (-(deriv gatePsi (-y prev) * gatePhi (-y i) +
            deriv gatePsi (y prev) * gatePhi (y i))) • EuclideanSpace.proj (𝕜 := ℝ) prev +
        (-(gatePsi (-y prev) + gatePsi (y prev)) * deriv gatePhi (y i)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) y := by
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]; rw [funext (hardChainTerm_zero hi)]
    simpa only [neg_smul] using
      (hasFDerivAt_comp_proj i y (hasDerivAt_gatePhi (y i)).differentiableAt.hasDerivAt).fun_neg
  · simp only [hi, ↓reduceIte]
    set prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
    rw [funext (hardChainTerm_of_pos (Nat.pos_of_ne_zero hi))]
    have hψn := hasFDerivAt_comp_neg_proj prev y
      (hasDerivAt_gatePsi (-y prev)).differentiableAt.hasDerivAt
    have hϕn := hasFDerivAt_comp_neg_proj i y
      (hasDerivAt_gatePhi (-y i)).differentiableAt.hasDerivAt
    have hψp := hasFDerivAt_comp_proj prev y
      (hasDerivAt_gatePsi (y prev)).differentiableAt.hasDerivAt
    have hϕp := hasFDerivAt_comp_proj i y
      (hasDerivAt_gatePhi (y i)).differentiableAt.hasDerivAt
    refine ((hψn.fun_mul hϕn).fun_sub (hψp.fun_mul hϕp)).congr_fderiv ?_
    ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    rw [deriv_gatePhi_neg]; ring

/-- Explicit coordinate formula for `gradient (hardChainTerm i) y` at index `j : Fin T`. -/
theorem gradient_hardChainTerm_apply {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T))
    (j : Fin T) :
    gradient (hardChainTerm i) y j =
      if i.val = 0 then
        if j = i then -deriv gatePhi (y i) else 0
      else
        let prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
        if j = prev then
          -(deriv gatePsi (-y prev) * gatePhi (-y i) +
            deriv gatePsi (y prev) * gatePhi (y i))
        else if j = i then
          -(gatePsi (-y prev) + gatePsi (y prev)) * deriv gatePhi (y i)
        else 0 := by
  rw [gradient_apply_of_hasFDerivAt (hasFDerivAt_hardChainTerm i y)]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      PiLp.single_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  · have hprev_ne : (⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩ : Fin T) ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simp only [hi, ↓reduceIte, add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      PiLp.single_apply, smul_eq_mul]
    by_cases hjp : j = ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
    · rw [hjp]; simp [hprev_ne.symm]
    · by_cases hji : j = i
      · rw [hji]; simp [hprev_ne, hprev_ne.symm]
      · simp [hjp, Ne.symm hjp, hji, Ne.symm hji]

/-- For `i.val < j.val`, the `j`-th coordinate of `gradient (hardChainTerm i) y` vanishes. -/
theorem gradient_hardChainTerm_apply_eq_zero_of_lt {T : ℕ} {i j : Fin T} (hij : i.val < j.val)
    (y : EuclideanSpace ℝ (Fin T)) :
    gradient (hardChainTerm i) y j = 0 := by
  rw [gradient_hardChainTerm_apply]
  have hji : j ≠ i := fun h ↦ by omega
  by_cases hi : i.val = 0
  · simp [hi, hji]
  · have hjp : j ≠ ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [hi, hjp, hji]

/-- If `0 < i.val` and `|y_{i-1}| ≤ 1 / 2`, then `hardChainTerm i y = 0`. -/
theorem hardChainTerm_eq_zero_of_abs_le_half {T : ℕ} {i : Fin T} (hi : 0 < i.val)
    {y : EuclideanSpace ℝ (Fin T)}
    (hy : |y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| ≤ 1 / 2) :
    hardChainTerm i y = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  rw [hardChainTerm_of_pos hi, gatePsi_eq_zero_of_le_half (by linarith),
    gatePsi_eq_zero_of_le_half h2]; ring

/-- If `0 < i.val` and `|y_{i-1}| ≤ 1 / 2`, then `gradient (hardChainTerm i) y = 0`. -/
theorem gradient_hardChainTerm_eq_zero_of_abs_le_half {T : ℕ} {i : Fin T} (hi : 0 < i.val)
    {y : EuclideanSpace ℝ (Fin T)}
    (hy : |y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| ≤ 1 / 2) :
    gradient (hardChainTerm i) y = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  ext j; rw [gradient_hardChainTerm_apply]; simp only [hi.ne', ↓reduceIte, PiLp.zero_apply]
  rw [gatePsi_eq_zero_of_le_half (by linarith), gatePsi_eq_zero_of_le_half h2,
    deriv_gatePsi_eq_zero_of_le_half (by linarith), deriv_gatePsi_eq_zero_of_le_half h2]
  split_ifs <;> ring

/-- Prefix-truncation invariance of `hardChainTerm i`: when `i.val < m`,
`hardChainTerm i (coordTrunc m y) = hardChainTerm i y`. -/
theorem hardChainTerm_coordTrunc_eq {T m : ℕ} {i : Fin T} (hm : i.val < m)
    (y : EuclideanSpace ℝ (Fin T)) :
    hardChainTerm i (coordTrunc m y) = hardChainTerm i y := by
  have hprev : (⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩ : Fin T).val < m := by
    dsimp; omega
  simp only [hardChainTerm_def, coordTrunc_apply, hm, hprev, ↓reduceIte]

/-- Prefix-truncation invariance of `gradient (hardChainTerm i)`: when `i.val < m`,
`gradient (hardChainTerm i) (coordTrunc m y) = gradient (hardChainTerm i) y`. -/
theorem gradient_hardChainTerm_coordTrunc_eq {T m : ℕ} {i : Fin T} (hm : i.val < m)
    (y : EuclideanSpace ℝ (Fin T)) :
    gradient (hardChainTerm i) (coordTrunc m y) = gradient (hardChainTerm i) y := by
  have hprev : (⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩ : Fin T).val < m := by
    dsimp; omega
  ext j; simp only [gradient_hardChainTerm_apply, coordTrunc_apply, hm, hprev, ↓reduceIte]

/-- Strict magnitude bound `|A_1(y)| < 2` for `i.val = 0`. -/
theorem abs_hardChainTerm_zero_lt_two {T : ℕ} {i : Fin T} (hi : i.val = 0)
    (y : EuclideanSpace ℝ (Fin T)) :
    |hardChainTerm i y| < 2 := by
  obtain ⟨h0, h2⟩ := gatePhi_mem_Ioo (y i)
  rw [hardChainTerm_zero hi, abs_neg, abs_of_pos h0]; exact h2

/-- Gradient norm bound `‖∇ A_1(y)‖ ≤ 1` for `i.val = 0`. -/
theorem norm_gradient_hardChainTerm_zero_le_one {T : ℕ} {i : Fin T} (hi : i.val = 0)
    (y : EuclideanSpace ℝ (Fin T)) :
    ‖gradient (hardChainTerm i) y‖ ≤ 1 := by
  obtain ⟨hd0, hd1⟩ := deriv_gatePhi_pos_and_le_one (y i)
  have hsq : ‖gradient (hardChainTerm i) y‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp only [gradient_hardChainTerm_apply, hi, ↓reduceIte, Real.norm_eq_abs, abs_neg,
        abs_of_pos hd0]; nlinarith
    · intro j _ hji; simp [gradient_hardChainTerm_apply, hi, hji]
    · intro him; exact absurd (Finset.mem_univ i) him
  exact (abs_le_of_sq_le_sq' hsq zero_le_one).2

/-- Strict magnitude bound `|A_i(y)| < 2` for all `i : Fin T`. -/
theorem abs_hardChainTerm_lt_two {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    |hardChainTerm i y| < 2 := by
  by_cases hi : i.val = 0
  · exact abs_hardChainTerm_zero_lt_two hi y
  · set prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
    obtain ⟨hψn0, hψn1⟩ := gatePsi_mem_Icc (-y prev)
    obtain ⟨hψp0, hψp1⟩ := gatePsi_mem_Icc (y prev)
    obtain ⟨hϕn0, hϕn2⟩ := gatePhi_mem_Ioo (-y i)
    obtain ⟨hϕp0, hϕp2⟩ := gatePhi_mem_Ioo (y i)
    rw [hardChainTerm_of_pos (Nat.pos_of_ne_zero hi), abs_lt]
    exact ⟨by nlinarith [mul_nonneg hψn0 hϕn0.le], by nlinarith [mul_nonneg hψp0 hϕp0.le]⟩

/-- Strict lower bound `-2 < A_i(y)` for all `i : Fin T`. -/
theorem neg_two_lt_hardChainTerm {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    -2 < hardChainTerm i y :=
  (abs_lt.mp (abs_hardChainTerm_lt_two i y)).1

/-- Uniform magnitude bound `|A_i(y)| ≤ 2` for all `i : Fin T`. -/
theorem abs_hardChainTerm_le_two {T : ℕ} (i : Fin T) (y : EuclideanSpace ℝ (Fin T)) :
    |hardChainTerm i y| ≤ 2 :=
  (abs_hardChainTerm_lt_two i y).le

/-- Uniform component gradient bound `‖∇ A_i(y)‖ ≤ 9` for all `i : Fin T` (via `√(8² + 1²) < 9`
when `0 < i.val` and `‖∇ A_1(y)‖ ≤ 1` when `i.val = 0`). -/
theorem norm_gradient_hardChainTerm_le_nine {T : ℕ} (i : Fin T)
    (y : EuclideanSpace ℝ (Fin T)) :
    ‖gradient (hardChainTerm i) y‖ ≤ 9 := by
  by_cases hi : i.val = 0
  · linarith [norm_gradient_hardChainTerm_zero_le_one hi y]
  · let prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
    have hprev_ne : prev ≠ i := fun h ↦ by have hv := congrArg Fin.val h; dsimp [prev] at hv; omega
    have hsq : ‖gradient (hardChainTerm i) y‖ ^ 2 ≤ 9 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ prev),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hprev_ne.symm, Finset.mem_univ i⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase prev).erase i,
          ‖gradient (hardChainTerm i) y j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjp : j ≠ prev := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [gradient_hardChainTerm_apply]; simp [hi, hjp, hji, prev]
      rw [hrest, add_zero]
      have hprev_bd : ‖gradient (hardChainTerm i) y prev‖ ≤ 8 := by
        rw [gradient_hardChainTerm_apply]
        simp only [hi, ↓reduceIte, Real.norm_eq_abs, abs_neg, prev]
        obtain ⟨hdn0, _⟩ := deriv_gatePsi_mem_Icc (-y prev)
        obtain ⟨hdp0, _⟩ := deriv_gatePsi_mem_Icc (y prev)
        obtain ⟨hϕn0, hϕn2⟩ := gatePhi_mem_Ioo (-y i)
        obtain ⟨hϕp0, hϕp2⟩ := gatePhi_mem_Ioo (y i)
        rw [abs_of_nonneg (by positivity)]; nlinarith [deriv_gatePsi_add_neg_le_four (y prev)]
      have hi_bd : ‖gradient (hardChainTerm i) y i‖ ≤ 1 := by
        rw [gradient_hardChainTerm_apply]
        simp only [hi, hprev_ne.symm, ↓reduceIte, Real.norm_eq_abs, prev]
        rw [show -(gatePsi (-y prev) + gatePsi (y prev)) * deriv gatePhi (y i) =
            -((gatePsi (-y prev) + gatePsi (y prev)) * deriv gatePhi (y i)) by ring, abs_neg]
        obtain ⟨hψn0, _⟩ := gatePsi_mem_Icc (-y prev)
        obtain ⟨hψp0, _⟩ := gatePsi_mem_Icc (y prev)
        obtain ⟨hd0, hd1⟩ := deriv_gatePhi_pos_and_le_one (y i)
        rw [abs_of_nonneg (by positivity)]; nlinarith [gatePsi_add_neg_le_one (y prev)]
      nlinarith [norm_nonneg (gradient (hardChainTerm i) y prev),
        norm_nonneg (gradient (hardChainTerm i) y i)]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

/-! ### 3. Deterministic hard zero-chain objective `hardChain` ($\bar f_T(y)$) -/

/-- **Deterministic hard zero-chain objective** $\bar f_T(y) = \sum_{i : \mathrm{Fin}\,T} A_i(y)$
on `EuclideanSpace ℝ (Fin T)`. -/
noncomputable def hardChain (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ i : Fin T, hardChainTerm i y

/-- Definitional unfolding of `hardChain`. -/
theorem hardChain_def (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    hardChain T y = ∑ i : Fin T, hardChainTerm i y := by rfl

@[simp, grind =]
theorem hardChain_zero_dim (y : EuclideanSpace ℝ (Fin 0)) : hardChain 0 y = 0 := by
  simp [hardChain_def]

/-- Twice continuous differentiability ($C^2$) of `hardChain T`. -/
theorem contDiff_hardChain (T : ℕ) : ContDiff ℝ 2 (hardChain T) :=
  ContDiff.sum fun i _ ↦ contDiff_hardChainTerm i

/-- Continuous differentiability ($C^1$) of `hardChain T`. -/
theorem contDiff_one_hardChain (T : ℕ) : ContDiff ℝ 1 (hardChain T) :=
  (contDiff_hardChain T).of_le (by norm_num)

/-- Everywhere differentiability of `hardChain T`. -/
theorem differentiable_hardChain (T : ℕ) : Differentiable ℝ (hardChain T) :=
  (contDiff_one_hardChain T).differentiable one_ne_zero

/-- Continuous differentiability ($C^1$) of `gradient (hardChain T)`. -/
theorem contDiff_one_gradient_hardChain (T : ℕ) : ContDiff ℝ 1 (gradient (hardChain T)) :=
  (contDiff_hardChain T).gradient_right (by norm_num)

/-- Everywhere differentiability of `gradient (hardChain T)`. -/
theorem differentiable_gradient_hardChain (T : ℕ) : Differentiable ℝ (gradient (hardChain T)) :=
  (contDiff_one_gradient_hardChain T).differentiable one_ne_zero

/-- Decomposition of `gradient (hardChain T) y` as the sum of component gradients. -/
theorem gradient_hardChain_eq_sum (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    gradient (hardChain T) y = ∑ i : Fin T, gradient (hardChainTerm i) y := by
  have hfderiv : HasFDerivAt (hardChain T) (∑ k : Fin T, fderiv ℝ (hardChainTerm k) y) y :=
    HasFDerivAt.fun_sum fun k _ ↦ (differentiable_hardChainTerm k y).hasFDerivAt
  ext j; rw [gradient_apply_of_hasFDerivAt hfderiv, euclideanSpace_sum_apply, FunLike.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦
    (gradient_apply_of_hasFDerivAt (differentiable_hardChainTerm k y).hasFDerivAt j).symm

/-- Explicit coordinate formula for `gradient (hardChain T) y` at index `i : Fin T`. -/
theorem gradient_hardChain_apply {T : ℕ} (y : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    gradient (hardChain T) y i =
      -(if i.val = 0 then 1
        else gatePsi (-y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩) +
          gatePsi (y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩)) *
        deriv gatePhi (y i) -
      (if h' : i.val + 1 < T then
        deriv gatePsi (-y i) * gatePhi (-y ⟨i.val + 1, h'⟩) +
          deriv gatePsi (y i) * gatePhi (y ⟨i.val + 1, h'⟩)
      else 0) := by
  rw [gradient_hardChain_eq_sum, euclideanSpace_sum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hself : gradient (hardChainTerm i) y i =
      -(if i.val = 0 then 1
        else gatePsi (-y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩) +
          gatePsi (y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩)) *
        deriv gatePhi (y i) := by
    rw [gradient_hardChainTerm_apply]
    by_cases hi : i.val = 0
    · simp [hi]
    · have hne : i ≠ ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [hi, hne]
  have hzero_off : ∀ k : Fin T, i ≠ k → k.val ≠ i.val + 1 →
      gradient (hardChainTerm k) y i = 0 := fun k hki hk_ne ↦ by
    rw [gradient_hardChainTerm_apply]
    by_cases hk0 : k.val = 0
    · simp [hk0, hki]
    · have hp : i ≠ ⟨k.val - 1, (Nat.sub_le k.val 1).trans_lt k.isLt⟩ := fun h ↦
        hk_ne (by have hv := congrArg Fin.val h; dsimp at hv; omega)
      simp [hk0, hp, hki]
  have hrest : ∑ k ∈ Finset.univ.erase i, gradient (hardChainTerm k) y i =
      -(if h' : i.val + 1 < T then
        deriv gatePsi (-y i) * gatePhi (-y ⟨i.val + 1, h'⟩) +
          deriv gatePsi (y i) * gatePhi (y ⟨i.val + 1, h'⟩)
      else 0) := by
    by_cases h' : i.val + 1 < T
    · simp only [h', ↓reduceDIte]
      set next : Fin T := ⟨i.val + 1, h'⟩
      have hmem : next ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [next] at hv; omega,
          Finset.mem_univ next⟩
      rw [Finset.sum_eq_single next]
      · rw [gradient_hardChainTerm_apply]
        have hnext_ne : next.val ≠ 0 := by dsimp [next]; omega
        have hprev_eq : (⟨next.val - 1, (Nat.sub_le next.val 1).trans_lt next.isLt⟩ : Fin T) =
            i := rfl
        simp [hnext_ne, hprev_eq]
      · exact fun k hk hkn ↦ hzero_off k (Finset.mem_erase.mp hk).1.symm
          (fun hv ↦ hkn (Fin.ext hv))
      · exact fun hn ↦ absurd hmem hn
    · simp only [h', ↓reduceDIte, neg_zero]
      exact Finset.sum_eq_zero fun k hk ↦ hzero_off k (Finset.mem_erase.mp hk).1.symm
        (fun hv ↦ h' (hv ▸ k.isLt))
  rw [hself, hrest, sub_eq_add_neg]

/-! ### 4. Hessian coordinate action, saturated regime, and unfinished-coordinate certificate -/

private lemma fderiv_gradient_hardChain_apply {T : ℕ} (y v : EuclideanSpace ℝ (Fin T))
    (i : Fin T) :
    fderiv ℝ (gradient (hardChain T)) y v i =
      (if i.val = 0 then (-deriv (deriv gatePhi) (y i)) * v i
      else
        let prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
        ((deriv gatePsi (-y prev) - deriv gatePsi (y prev)) * deriv gatePhi (y i)) * v prev +
          (-(gatePsi (-y prev) + gatePsi (y prev)) * deriv (deriv gatePhi) (y i)) * v i) +
      (if h' : i.val + 1 < T then
        let next : Fin T := ⟨i.val + 1, h'⟩
        (deriv (deriv gatePsi) (-y i) * gatePhi (-y next) -
          deriv (deriv gatePsi) (y i) * gatePhi (y next)) * v i +
          ((deriv gatePsi (-y i) - deriv gatePsi (y i)) * deriv gatePhi (y next)) * v next
      else 0) := by
  rw [← (differentiable_gradient_hardChain T y).fderiv_piLp_apply i v,
    funext fun z ↦ gradient_hardChain_apply z i]
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin T) ↦
      -(if i.val = 0 then 1
        else gatePsi (-z ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩) +
          gatePsi (z ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩)) *
        deriv gatePhi (z i))
      (if i.val = 0 then (-deriv (deriv gatePhi) (y i)) • EuclideanSpace.proj (𝕜 := ℝ) i
      else
        let prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
        ((deriv gatePsi (-y prev) - deriv gatePsi (y prev)) * deriv gatePhi (y i)) •
          EuclideanSpace.proj (𝕜 := ℝ) prev +
        (-(gatePsi (-y prev) + gatePsi (y prev)) * deriv (deriv gatePhi) (y i)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) y := by
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, neg_one_mul]
      simpa only [neg_smul] using (hasFDerivAt_comp_proj i y
        (hasDerivAt_deriv_gatePhi (y i)).differentiableAt.hasDerivAt).fun_neg
    · simp only [hi, ↓reduceIte]
      set prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
      have hψn := hasFDerivAt_comp_neg_proj prev y
        (hasDerivAt_gatePsi (-y prev)).differentiableAt.hasDerivAt
      have hψp := hasFDerivAt_comp_proj prev y
        (hasDerivAt_gatePsi (y prev)).differentiableAt.hasDerivAt
      have hϕ' := hasFDerivAt_comp_proj i y
        (hasDerivAt_deriv_gatePhi (y i)).differentiableAt.hasDerivAt
      refine (((hψn.fun_add hψp).fun_neg).fun_mul hϕ').congr_fderiv ?_
      ext w; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin T) ↦
      if h' : i.val + 1 < T then
        deriv gatePsi (-z i) * gatePhi (-z ⟨i.val + 1, h'⟩) +
          deriv gatePsi (z i) * gatePhi (z ⟨i.val + 1, h'⟩)
      else 0)
      (if h' : i.val + 1 < T then
        let next : Fin T := ⟨i.val + 1, h'⟩
        (-(deriv (deriv gatePsi) (-y i) * gatePhi (-y next) -
          deriv (deriv gatePsi) (y i) * gatePhi (y next))) • EuclideanSpace.proj (𝕜 := ℝ) i +
        (-((deriv gatePsi (-y i) - deriv gatePsi (y i)) * deriv gatePhi (y next))) •
          EuclideanSpace.proj (𝕜 := ℝ) next
      else 0) y := by
    by_cases h' : i.val + 1 < T
    · simp only [h', ↓reduceDIte]
      set next : Fin T := ⟨i.val + 1, h'⟩
      have hψ'n := hasFDerivAt_comp_neg_proj i y
        (hasDerivAt_deriv_gatePsi (-y i)).differentiableAt.hasDerivAt
      have hϕn := hasFDerivAt_comp_neg_proj next y
        (hasDerivAt_gatePhi (-y next)).differentiableAt.hasDerivAt
      have hψ'p := hasFDerivAt_comp_proj i y
        (hasDerivAt_deriv_gatePsi (y i)).differentiableAt.hasDerivAt
      have hϕp := hasFDerivAt_comp_proj next y
        (hasDerivAt_gatePhi (y next)).differentiableAt.hasDerivAt
      refine ((hψ'n.fun_mul hϕn).fun_add (hψ'p.fun_mul hϕp)).congr_fderiv ?_
      ext w; simp only [add_apply, smul_apply, smul_eq_mul]; rw [deriv_gatePhi_neg]; ring
    · simp only [h', ↓reduceDIte]; exact hasFDerivAt_const 0 y
  rw [(hd1.fun_sub hd2).fderiv]; simp only [sub_apply]
  split_ifs <;>
    simp only [add_apply, zero_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      smul_eq_mul] <;> ring

private lemma saturated_gatePsi_identities {t : ℝ} (ht : 1 ≤ |t|) :
    deriv gatePsi t = 0 ∧ deriv gatePsi (-t) = 0 ∧
      deriv (deriv gatePsi) t = 0 ∧ deriv (deriv gatePsi) (-t) = 0 ∧
      gatePsi (-t) + gatePsi t = 1 := by
  have h1 : deriv gatePsi t = 0 := by
    rcases le_abs.mp ht with h | h
    · exact deriv_gatePsi_eq_zero_of_one_le h
    · exact deriv_gatePsi_eq_zero_of_le_half (by linarith)
  have h2 : deriv gatePsi (-t) = 0 := by
    rcases le_abs.mp ht with h | h
    · exact deriv_gatePsi_eq_zero_of_le_half (by linarith)
    · exact deriv_gatePsi_eq_zero_of_one_le h
  have h3 : deriv (deriv gatePsi) t = 0 := by
    rcases le_abs.mp ht with h | h
    · exact deriv_deriv_gatePsi_eq_zero_of_one_le h
    · exact deriv_deriv_gatePsi_eq_zero_of_le_half (by linarith)
  have h4 : deriv (deriv gatePsi) (-t) = 0 := by
    rcases le_abs.mp ht with h | h
    · exact deriv_deriv_gatePsi_eq_zero_of_le_half (by linarith)
    · exact deriv_deriv_gatePsi_eq_zero_of_one_le h
  exact ⟨h1, h2, h3, h4, by rw [add_comm]; exact gatePsi_add_neg_eq_one_of_one_le_abs ht⟩

/-- In the saturated regime `∀ i : Fin T, 1 < |y i|`, the gradient of `hardChain T` decouples to
`gradient (hardChain T) y i = -deriv gatePhi (y i)`. -/
theorem gradient_hardChain_apply_of_forall_one_lt_abs {T : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∀ i : Fin T, 1 < |y i|) (i : Fin T) :
    gradient (hardChain T) y i = -deriv gatePhi (y i) := by
  have hi := saturated_gatePsi_identities (hy i).le
  have hp := saturated_gatePsi_identities
    (hy ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩).le
  rw [gradient_hardChain_apply]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    split_ifs
    · rw [hi.1, hi.2.1]; ring
    · ring
  · simp only [h0, ↓reduceIte, hp.2.2.2.2]
    split_ifs
    · rw [hi.1, hi.2.1]; ring
    · ring

/-- In the saturated regime `∀ i : Fin T, 1 < |y i|`, the Hessian of `hardChain T` is diagonal
with entries `-deriv (deriv gatePhi) (y i)`. -/
theorem fderiv_gradient_hardChain_apply_of_forall_one_lt_abs {T : ℕ}
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ i : Fin T, 1 < |y i|)
    (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    fderiv ℝ (gradient (hardChain T)) y v i = -deriv (deriv gatePhi) (y i) * v i := by
  have hi := saturated_gatePsi_identities (hy i).le
  have hp := saturated_gatePsi_identities
    (hy ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩).le
  rw [fderiv_gradient_hardChain_apply]
  dsimp only []
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    split_ifs
    · rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1]; ring
    · ring
  · simp only [h0, ↓reduceIte, hp.1, hp.2.1, hp.2.2.2.2]
    split_ifs
    · rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1]; ring
    · ring

/-- In the saturated regime `∀ i : Fin T, 1 < |y i|`, if `deriv gatePhi (y i) ≤ M` for all `i`
(`0 ≤ M`), then `‖fderiv ℝ (gradient (hardChain T)) y‖ ≤ 2 * M`. -/
theorem norm_fderiv_gradient_hardChain_le_two_mul_sup_of_forall_one_lt_abs
    {T : ℕ} {y : EuclideanSpace ℝ (Fin T)} (hy : ∀ i : Fin T, 1 < |y i|)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ i : Fin T, deriv gatePhi (y i) ≤ M) :
    ‖fderiv ℝ (gradient (hardChain T)) y‖ ≤ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsq : ‖fderiv ℝ (gradient (hardChain T)) y v‖ ^ 2 ≤ (2 * M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [fderiv_gradient_hardChain_apply_of_forall_one_lt_abs hy v i,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, mul_pow]
    have hcurv : |deriv (deriv gatePhi) (y i)| ≤ 2 * M :=
      (abs_deriv_deriv_gatePhi_le (y i)).trans (by linarith [hM i])
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcurv 2) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- When `∃ i : Fin T, |y i| ≤ 1`, the first unfinished coordinate `iStar` satisfies
`|y iStar| ≤ 1`, `gradient (hardChain T) y iStar ≤ -deriv gatePhi (y iStar)`, and
`gradient (hardChain T) y iStar < -2 / 5`. -/
theorem exists_index_abs_le_one_and_gradient_hardChain_lt {T : ℕ}
    {y : EuclideanSpace ℝ (Fin T)} (hy : ∃ i : Fin T, |y i| ≤ 1) :
    ∃ iStar : Fin T, |y iStar| ≤ 1 ∧
      gradient (hardChain T) y iStar ≤ -deriv gatePhi (y iStar) ∧
      gradient (hardChain T) y iStar < -2 / 5 := by
  obtain ⟨i₀, hi₀⟩ := hy
  set S : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ |y i| ≤ 1
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  set iStar : Fin T := S.min' hS_ne
  have hiStar_le : |y iStar| ≤ 1 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hprefix : (if iStar.val = 0 then 1
      else gatePsi (-y ⟨iStar.val - 1, (Nat.sub_le iStar.val 1).trans_lt iStar.isLt⟩) +
        gatePsi (y ⟨iStar.val - 1, (Nat.sub_le iStar.val 1).trans_lt iStar.isLt⟩)) = 1 := by
    by_cases h0 : iStar.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, add_comm]
      set prev : Fin T := ⟨iStar.val - 1, (Nat.sub_le iStar.val 1).trans_lt iStar.isLt⟩
      have hprev_lt : prev < iStar := Fin.mk_lt_of_lt_val (by omega)
      have hprev_gt : 1 < |y prev| := not_le.mp fun hle ↦
        (Finset.min'_le S prev (Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hle⟩)).not_gt
          hprev_lt
      exact gatePsi_add_neg_eq_one_of_one_le_abs hprev_gt.le
  have htail_nn : 0 ≤ (if h' : iStar.val + 1 < T then
      deriv gatePsi (-y iStar) * gatePhi (-y ⟨iStar.val + 1, h'⟩) +
        deriv gatePsi (y iStar) * gatePhi (y ⟨iStar.val + 1, h'⟩)
    else 0) := by
    split_ifs with h'
    · obtain ⟨hdn0, _⟩ := deriv_gatePsi_mem_Icc (-y iStar)
      obtain ⟨hdp0, _⟩ := deriv_gatePsi_mem_Icc (y iStar)
      obtain ⟨hϕn0, _⟩ := gatePhi_mem_Ioo (-y ⟨iStar.val + 1, h'⟩)
      obtain ⟨hϕp0, _⟩ := gatePhi_mem_Ioo (y ⟨iStar.val + 1, h'⟩)
      positivity
    · exact le_rfl
  have hgrad_le : gradient (hardChain T) y iStar ≤ -deriv gatePhi (y iStar) := by
    rw [gradient_hardChain_apply, hprefix]; linarith
  exact ⟨iStar, hiStar_le, hgrad_le,
    by linarith [two_fifths_lt_deriv_gatePhi (abs_le.mp hiStar_le)]⟩

/-! ### 5. Structural properties of `hardChain` -/

/-- At the origin `0`, `hardChain T 0 = -1` for every `1 ≤ T`. -/
theorem hardChain_zero {T : ℕ} (hT : 1 ≤ T) :
    hardChain T (0 : EuclideanSpace ℝ (Fin T)) = -1 := by
  rw [hardChain_def, Finset.sum_eq_single ⟨0, hT⟩]
  · simp
  · intro i _ hi0; simp [show i.val ≠ 0 from fun hv ↦ hi0 (Fin.ext hv)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Pointwise lower bound `-2 * T ≤ hardChain T y` for all `T : ℕ` and `y`. -/
theorem neg_two_mul_le_hardChain (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    -2 * (T : ℝ) ≤ hardChain T y := by
  calc -2 * (T : ℝ) = ∑ _i : Fin T, (-2 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ i : Fin T, hardChainTerm i y :=
        Finset.sum_le_sum fun i _ ↦ (neg_two_lt_hardChainTerm i y).le
    _ = hardChain T y := (hardChain_def T y).symm

/-- `Set.range (hardChain T)` is bounded below for every `T : ℕ`. -/
theorem bddBelow_range_hardChain (T : ℕ) : BddBelow (Set.range (hardChain T)) :=
  ⟨-2 * (T : ℝ), by rintro _ ⟨y, rfl⟩; exact neg_two_mul_le_hardChain T y⟩

/-- Exact infimum `sInf (Set.range (hardChain T)) = -2 * T` for every `T : ℕ`. -/
theorem sInf_range_hardChain (T : ℕ) :
    sInf (Set.range (hardChain T)) = -2 * (T : ℝ) := by
  refine le_antisymm ?_
    (le_csInf ⟨hardChain T 0, 0, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact neg_two_mul_le_hardChain T y))
  set yRay : ℝ → EuclideanSpace ℝ (Fin T) := fun r ↦ WithLp.toLp 2 (fun _ : Fin T ↦ r)
  have hlim : Tendsto (fun r : ℝ ↦ -(T : ℝ) * gatePhi r) atTop (𝓝 (-2 * (T : ℝ))) := by
    have hphi : Tendsto gatePhi atTop (𝓝 2) := by
      rw [funext gatePhi_def, show (2 : ℝ) = 1 + 1 by norm_num]
      exact tendsto_const_nhds.add Real.tendsto_tanh_atTop
    simpa [mul_comm] using hphi.const_mul (-(T : ℝ))
  have hev : ∀ᶠ r : ℝ in atTop, sInf (Set.range (hardChain T)) ≤ -(T : ℝ) * gatePhi r := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hval : hardChain T (yRay r) = -(T : ℝ) * gatePhi r := by
      rw [hardChain_def]
      have hterm : ∀ i : Fin T, hardChainTerm i (yRay r) = -gatePhi r := fun i ↦ by
        by_cases hi : i.val = 0
        · simp [hi, yRay]
        · rw [hardChainTerm_of_pos (Nat.pos_of_ne_zero hi)]; simp only [yRay]
          rw [gatePsi_eq_zero_of_le_half (by linarith), gatePsi_eq_one_of_one_le hr]; ring
      simp [hterm]
    rw [← hval]; exact csInf_le (bddBelow_range_hardChain T) ⟨yRay r, rfl⟩
  exact ge_of_tendsto hlim hev

/-- Exact optimality gap `hardChain T 0 - sInf (Set.range (hardChain T)) = 2 * T - 1`
for `1 ≤ T`. -/
theorem hardChain_zero_sub_sInf {T : ℕ} (hT : 1 ≤ T) :
    hardChain T 0 - sInf (Set.range (hardChain T)) = 2 * (T : ℝ) - 1 := by
  rw [hardChain_zero hT, sInf_range_hardChain]; ring

/-- Uniform coordinate gradient bound `|gradient (hardChain T) y i| ≤ 9`. -/
theorem abs_gradient_hardChain_apply_le_nine {T : ℕ} (y : EuclideanSpace ℝ (Fin T))
    (i : Fin T) :
    |gradient (hardChain T) y i| ≤ 9 := by
  rw [gradient_hardChain_apply]
  set a : ℝ := (if i.val = 0 then 1
      else gatePsi (-y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩) +
        gatePsi (y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩)) * deriv gatePhi (y i)
  set b : ℝ := if h' : i.val + 1 < T then
      deriv gatePsi (-y i) * gatePhi (-y ⟨i.val + 1, h'⟩) +
        deriv gatePsi (y i) * gatePhi (y ⟨i.val + 1, h'⟩) else 0
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    dsimp only [a]; obtain ⟨hd0, hd1⟩ := deriv_gatePhi_pos_and_le_one (y i)
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, one_mul]; exact ⟨hd0.le, hd1⟩
    · simp only [hi, ↓reduceIte]
      set prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
      obtain ⟨hψn0, _⟩ := gatePsi_mem_Icc (-y prev)
      obtain ⟨hψp0, _⟩ := gatePsi_mem_Icc (y prev)
      exact ⟨by positivity, by nlinarith [gatePsi_add_neg_le_one (y prev)]⟩
  have hb : 0 ≤ b ∧ b ≤ 8 := by
    dsimp only [b]; split_ifs with h'
    · obtain ⟨hdn0, _⟩ := deriv_gatePsi_mem_Icc (-y i)
      obtain ⟨hdp0, _⟩ := deriv_gatePsi_mem_Icc (y i)
      obtain ⟨hϕn0, hϕn2⟩ := gatePhi_mem_Ioo (-y ⟨i.val + 1, h'⟩)
      obtain ⟨hϕp0, hϕp2⟩ := gatePhi_mem_Ioo (y ⟨i.val + 1, h'⟩)
      exact ⟨by positivity, by nlinarith [deriv_gatePsi_add_neg_le_four (y i)]⟩
    · norm_num
  rw [show -((if i.val = 0 then 1
      else gatePsi (-y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩) +
        gatePsi (y ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩))) *
      deriv gatePhi (y i) - b = -(a + b) by dsimp only [a]; ring,
    abs_neg, abs_of_nonneg (by linarith)]
  linarith

/-- Uniform gradient norm bound `‖gradient (hardChain T) y‖ ≤ 9 * √T`. -/
theorem norm_gradient_hardChain_le (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    ‖gradient (hardChain T) y‖ ≤ 9 * Real.sqrt (T : ℝ) := by
  have hsq : ‖gradient (hardChain T) y‖ ^ 2 ≤ (9 * Real.sqrt (T : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
    calc ∑ i : Fin T, ‖gradient (hardChain T) y i‖ ^ 2
        ≤ ∑ _i : Fin T, (9 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_gradient_hardChain_apply_le_nine y i) 2
      _ = 9 ^ 2 * (T : ℝ) := by simp [mul_comm]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma sum_pred_sq_le {T : ℕ} (v : EuclideanSpace ℝ (Fin T)) :
    ∑ i : Fin T,
      (if 0 < i.val then |v ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| else 0) ^ 2 ≤
      ∑ j : Fin T, |v j| ^ 2 := by
  set f : Fin T → Fin T := fun i ↦ ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
  set s : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ 0 < i.val
  have hfilter : (∑ i : Fin T, (if 0 < i.val then |v (f i)| else 0) ^ 2) =
      ∑ i ∈ s, |v (f i)| ^ 2 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hinj : Set.InjOn f s := fun a ha b hb hab ↦ by
    have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2
    have hv := congrArg Fin.val hab; dsimp [f] at hv; ext; omega
  rw [hfilter, ← Finset.sum_image (f := fun j ↦ |v j| ^ 2) hinj]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg |v j|

private lemma sum_succ_sq_le {T : ℕ} (v : EuclideanSpace ℝ (Fin T)) :
    ∑ i : Fin T, (if h' : i.val + 1 < T then |v ⟨i.val + 1, h'⟩| else 0) ^ 2 ≤
      ∑ j : Fin T, |v j| ^ 2 := by
  set g : Fin T → Fin T := fun i ↦ if h' : i.val + 1 < T then ⟨i.val + 1, h'⟩ else i
  set s : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ i.val + 1 < T
  have hfilter : (∑ i : Fin T, (if h' : i.val + 1 < T then |v ⟨i.val + 1, h'⟩| else 0) ^ 2) =
      ∑ i ∈ s, |v (g i)| ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h' : i.val + 1 < T <;> simp [g, h']
  have hinj : Set.InjOn g s := fun a ha b hb hab ↦ by
    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
    have hv := congrArg Fin.val hab; simp [g, ha', hb'] at hv; ext; omega
  rw [hfilter, ← Finset.sum_image (f := fun j ↦ |v j| ^ 2) hinj]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg |v j|

private lemma abs_offDiag_hessian_le (t s : ℝ) :
    |(deriv gatePsi (-t) - deriv gatePsi t) * deriv gatePhi s| ≤ 4 := by
  obtain ⟨hdn0, _⟩ := deriv_gatePsi_mem_Icc (-t)
  obtain ⟨hdp0, _⟩ := deriv_gatePsi_mem_Icc t
  obtain ⟨hdϕ0, hdϕ1⟩ := deriv_gatePhi_pos_and_le_one s
  have hsub : |deriv gatePsi (-t) - deriv gatePsi t| ≤ 4 :=
    abs_le.mpr ⟨by linarith [deriv_gatePsi_add_neg_le_four t],
      by linarith [deriv_gatePsi_add_neg_le_four t]⟩
  rw [abs_mul, abs_of_pos hdϕ0]; nlinarith

private lemma abs_diagPhi_hessian_le (t s : ℝ) :
    |-(gatePsi (-t) + gatePsi t) * deriv (deriv gatePhi) s| ≤ 2 := by
  obtain ⟨hψn0, _⟩ := gatePsi_mem_Icc (-t)
  obtain ⟨hψp0, _⟩ := gatePsi_mem_Icc t
  have hcurv : |deriv (deriv gatePhi) s| ≤ 2 :=
    (abs_deriv_deriv_gatePhi_le s).trans (by linarith [(deriv_gatePhi_pos_and_le_one s).2])
  rw [show -(gatePsi (-t) + gatePsi t) * deriv (deriv gatePhi) s =
      -((gatePsi (-t) + gatePsi t) * deriv (deriv gatePhi) s) by ring,
    abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [gatePsi_add_neg_le_one t, abs_nonneg (deriv (deriv gatePhi) s)]

private lemma abs_diagPsi_hessian_le (t s₁ s₂ : ℝ) :
    |deriv (deriv gatePsi) (-t) * gatePhi s₁ - deriv (deriv gatePsi) t * gatePhi s₂| ≤ 48 := by
  obtain ⟨hϕ10, hϕ12⟩ := gatePhi_mem_Ioo s₁
  obtain ⟨hϕ20, hϕ22⟩ := gatePhi_mem_Ioo s₂
  have htri : |deriv (deriv gatePsi) (-t) * gatePhi s₁ - deriv (deriv gatePsi) t * gatePhi s₂| ≤
      |deriv (deriv gatePsi) (-t)| * gatePhi s₁ + |deriv (deriv gatePsi) t| * gatePhi s₂ :=
    (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hϕ10, abs_of_pos hϕ20])
  nlinarith [abs_deriv_deriv_gatePsi_add_neg_le t, abs_nonneg (deriv (deriv gatePsi) (-t)),
    abs_nonneg (deriv (deriv gatePsi) t)]

/-- Uniform Hessian operator-norm bound `‖fderiv ℝ (gradient (hardChain T)) y‖ ≤ 58` via the
tridiagonal Schur row/column sum `50 + 4 + 4 = 58`. -/
theorem norm_fderiv_gradient_hardChain_le (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    ‖fderiv ℝ (gradient (hardChain T)) y‖ ≤ 58 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hcoord : ∀ i : Fin T,
      |fderiv ℝ (gradient (hardChain T)) y v i| ≤
        50 * |v i| +
          4 * (if 0 < i.val then |v ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| else 0) +
          4 * (if h' : i.val + 1 < T then |v ⟨i.val + 1, h'⟩| else 0) := fun i ↦ by
    rw [fderiv_gradient_hardChain_apply]
    set prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
    have hp1 : |(if i.val = 0 then (-deriv (deriv gatePhi) (y i)) * v i
        else ((deriv gatePsi (-y prev) - deriv gatePsi (y prev)) * deriv gatePhi (y i)) * v prev +
          (-(gatePsi (-y prev) + gatePsi (y prev)) * deriv (deriv gatePhi) (y i)) * v i)| ≤
        2 * |v i| + 4 * (if 0 < i.val then |v prev| else 0) := by
      by_cases hi : i.val = 0
      · simp only [hi, lt_irrefl, ↓reduceIte, mul_zero, add_zero, abs_mul, abs_neg]
        have hc : |deriv (deriv gatePhi) (y i)| ≤ 2 :=
          (abs_deriv_deriv_gatePhi_le (y i)).trans
            (by linarith [(deriv_gatePhi_pos_and_le_one (y i)).2])
        exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      · simp only [hi, Nat.pos_of_ne_zero hi, ↓reduceIte]
        have htri := (abs_add_le
          (((deriv gatePsi (-y prev) - deriv gatePsi (y prev)) * deriv gatePhi (y i)) * v prev)
          ((-(gatePsi (-y prev) + gatePsi (y prev)) * deriv (deriv gatePhi) (y i)) * v i)).trans_eq
          (by rw [abs_mul _ (v prev), abs_mul _ (v i)])
        nlinarith [abs_offDiag_hessian_le (y prev) (y i), abs_diagPhi_hessian_le (y prev) (y i),
          abs_nonneg (v prev), abs_nonneg (v i)]
    have hp2 : |(if h' : i.val + 1 < T then
        let next : Fin T := ⟨i.val + 1, h'⟩
        (deriv (deriv gatePsi) (-y i) * gatePhi (-y next) -
          deriv (deriv gatePsi) (y i) * gatePhi (y next)) * v i +
          ((deriv gatePsi (-y i) - deriv gatePsi (y i)) * deriv gatePhi (y next)) * v next
      else 0)| ≤
        48 * |v i| + 4 * (if h' : i.val + 1 < T then |v ⟨i.val + 1, h'⟩| else 0) := by
      split_ifs with h'
      · set next : Fin T := ⟨i.val + 1, h'⟩
        have htri := (abs_add_le
          ((deriv (deriv gatePsi) (-y i) * gatePhi (-y next) -
            deriv (deriv gatePsi) (y i) * gatePhi (y next)) * v i)
          (((deriv gatePsi (-y i) - deriv gatePsi (y i)) * deriv gatePhi (y next)) *
            v next)).trans_eq (by rw [abs_mul _ (v i), abs_mul _ (v next)])
        nlinarith [abs_diagPsi_hessian_le (y i) (-y next) (y next),
          abs_offDiag_hessian_le (y i) (y next), abs_nonneg (v i), abs_nonneg (v next)]
      · simp [abs_nonneg]
    exact (abs_add_le _ _).trans (by linarith)
  have hsq : ‖fderiv ℝ (gradient (hardChain T)) y v‖ ^ 2 ≤ (58 * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs]
    have hstep1 : ∑ i : Fin T, |fderiv ℝ (gradient (hardChain T)) y v i| ^ 2 ≤
        ∑ i : Fin T, 58 * (50 * |v i| ^ 2 +
          4 * (if 0 < i.val then |v ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩|
            else 0) ^ 2 +
          4 * (if h' : i.val + 1 < T then |v ⟨i.val + 1, h'⟩| else 0) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set x : ℝ := |v i|
      set ym : ℝ := if 0 < i.val then |v ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| else 0
      set yp : ℝ := if h' : i.val + 1 < T then |v ⟨i.val + 1, h'⟩| else 0
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2,
        sq_nonneg (x - ym), sq_nonneg (x - yp), sq_nonneg (ym - yp)]
    have hdist : (∑ i : Fin T, 58 * (50 * |v i| ^ 2 +
          4 * (if 0 < i.val then |v ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩|
            else 0) ^ 2 +
          4 * (if h' : i.val + 1 < T then |v ⟨i.val + 1, h'⟩| else 0) ^ 2)) =
        2900 * (∑ i : Fin T, |v i| ^ 2) +
        232 * (∑ i : Fin T,
          (if 0 < i.val then |v ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩| else 0) ^ 2) +
        232 * (∑ i : Fin T, (if h' : i.val + 1 < T then |v ⟨i.val + 1, h'⟩| else 0) ^ 2) := by
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [sum_pred_sq_le v, sum_succ_sq_le v]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Strict gradient lower bound `(2 / 5 : ℝ) < ‖gradient (hardChain T) y‖` whenever
`∃ i : Fin T, |y i| ≤ 1`. -/
theorem two_fifths_lt_norm_gradient_hardChain {T : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∃ i : Fin T, |y i| ≤ 1) :
    (2 / 5 : ℝ) < ‖gradient (hardChain T) y‖ := by
  obtain ⟨iStar, _, _, hlt⟩ := exists_index_abs_le_one_and_gradient_hardChain_lt hy
  have hle : |gradient (hardChain T) y iStar| ≤ ‖gradient (hardChain T) y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (hardChain T) y) iStar
  linarith [neg_le_abs (gradient (hardChain T) y iStar)]

/-- Gradient lower bound `(2 / 5 : ℝ) ≤ ‖gradient (hardChain T) y‖` whenever
`∃ i : Fin T, |y i| ≤ 1`. -/
theorem two_fifths_le_norm_gradient_hardChain {T : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (hy : ∃ i : Fin T, |y i| ≤ 1) :
    (2 / 5 : ℝ) ≤ ‖gradient (hardChain T) y‖ :=
  (two_fifths_lt_norm_gradient_hardChain hy).le

/-- Self-bounding Hessian inequality
`‖fderiv ℝ (gradient (hardChain T)) y‖ ≤ 160 * ‖gradient (hardChain T) y‖` for all `T : ℕ` and
`y : EuclideanSpace ℝ (Fin T)`. -/
theorem norm_fderiv_gradient_hardChain_le_mul_norm_gradient (T : ℕ)
    (y : EuclideanSpace ℝ (Fin T)) :
    ‖fderiv ℝ (gradient (hardChain T)) y‖ ≤ 160 * ‖gradient (hardChain T) y‖ := by
  by_cases hy : ∃ i : Fin T, |y i| ≤ 1
  · linarith [norm_fderiv_gradient_hardChain_le T y, two_fifths_le_norm_gradient_hardChain hy]
  · push Not at hy
    have hsat := norm_fderiv_gradient_hardChain_le_two_mul_sup_of_forall_one_lt_abs hy
      (norm_nonneg (gradient (hardChain T) y)) fun i ↦ by
        have hcoord := gradient_hardChain_apply_of_forall_one_lt_abs hy i
        have hle : |gradient (hardChain T) y i| ≤ ‖gradient (hardChain T) y‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (hardChain T) y) i
        rw [hcoord, abs_neg, abs_of_pos (deriv_gatePhi_pos_and_le_one (y i)).1] at hle
        exact hle
    linarith [norm_nonneg (gradient (hardChain T) y)]

/-- Vanishing of `gradient (hardChain T) y i` beyond one coordinate past `coordProg (1 / 4) y`:
if `coordProg (1 / 4) y + 1 ≤ i.val`, then `gradient (hardChain T) y i = 0`. -/
theorem gradient_hardChain_apply_eq_zero_of_coordProg_lt {T : ℕ}
    (y : EuclideanSpace ℝ (Fin T)) {i : Fin T} (hi : coordProg (1 / 4) y + 1 ≤ i.val) :
    gradient (hardChain T) y i = 0 := by
  have hi0 : i.val ≠ 0 := by omega
  let prev : Fin T := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
  have hp_le : |y prev| ≤ 1 / 4 := abs_le_of_coordProg_le
    (le_refl (coordProg (1 / 4) y)) (i := prev) (by change _ ≤ i.val - 1; omega)
  have hi_le : |y i| ≤ 1 / 4 := abs_le_of_coordProg_le
    (le_refl (coordProg (1 / 4) y)) (i := i) (by omega)
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp_le
  obtain ⟨hi1, hi2⟩ := abs_le.mp hi_le
  rw [gradient_hardChain_apply]; simp only [hi0, ↓reduceIte]
  rw [gatePsi_eq_zero_of_le_half (by linarith), gatePsi_eq_zero_of_le_half (by linarith)]
  split_ifs
  · rw [deriv_gatePsi_eq_zero_of_le_half (by linarith),
      deriv_gatePsi_eq_zero_of_le_half (by linarith)]; ring
  · ring

/-- Deterministic zero-chain progress bound
`coordProg 0 (gradient (hardChain T) y) ≤ coordProg (1 / 4) y + 1`. -/
theorem coordProg_gradient_hardChain_le (T : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    coordProg 0 (gradient (hardChain T) y) ≤ coordProg (1 / 4) y + 1 := by
  rw [coordProg_le_iff]; intro i hi
  rw [gradient_hardChain_apply_eq_zero_of_coordProg_lt y hi, abs_zero]

/-- Combined statement of the optimality gap, uniform gradient/Hessian bounds, unfinished-coordinate
gradient certificate, self-bounding Hessian inequality, and zero-chain progress bound of
`hardChain T` for `1 ≤ T`. -/
theorem hardChain_properties {T : ℕ} (hT : 1 ≤ T) :
    hardChain T 0 - sInf (Set.range (hardChain T)) = 2 * (T : ℝ) - 1 ∧
    (∀ y : EuclideanSpace ℝ (Fin T),
      ‖gradient (hardChain T) y‖ ≤ 9 * Real.sqrt (T : ℝ) ∧
      ‖fderiv ℝ (gradient (hardChain T)) y‖ ≤ 58) ∧
    (∀ y : EuclideanSpace ℝ (Fin T), (∃ i : Fin T, |y i| ≤ 1) →
      (2 / 5 : ℝ) ≤ ‖gradient (hardChain T) y‖) ∧
    (∀ y : EuclideanSpace ℝ (Fin T),
      ‖fderiv ℝ (gradient (hardChain T)) y‖ ≤ 160 * ‖gradient (hardChain T) y‖) ∧
    (∀ y : EuclideanSpace ℝ (Fin T),
      coordProg 0 (gradient (hardChain T) y) ≤ coordProg (1 / 4) y + 1) :=
  ⟨hardChain_zero_sub_sInf hT,
   fun y ↦ ⟨norm_gradient_hardChain_le T y, norm_fderiv_gradient_hardChain_le T y⟩,
   fun _ hy ↦ two_fifths_le_norm_gradient_hardChain hy,
   norm_fderiv_gradient_hardChain_le_mul_norm_gradient T,
   coordProg_gradient_hardChain_le T⟩

/-- The deterministic hard zero-chain `hardChain T` is locally $(0, 320)$-smooth for every
dimension `T : ℕ`. -/
theorem isLocalL0L1Smooth_hardChain (T : ℕ) : IsLocalL0L1Smooth 0 320 (hardChain T) :=
  isLocalL0L1Smooth_of_norm_fderiv_gradient_le le_rfl (by norm_num) (differentiable_hardChain T)
    (contDiff_one_gradient_hardChain T) fun y ↦ by
      linarith [norm_fderiv_gradient_hardChain_le_mul_norm_gradient T y]

end Papers.arxiv_2610_21692
