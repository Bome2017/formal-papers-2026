/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12009.Variance

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonconvex Convergence Analysis: Bregman Gradient Mapping and Theorem 3

Formalizes the Bregman proximal gradient mapping $\mathcal{G}_\eta$, the full-gradient proximal
point $\widetilde{x}_{k+1}$, the normalized residual $\mathcal{R}_k$, the table-distance Lyapunov
term $S_k$, the stability constant $\Gamma_b$, and the $O(1/K)$ nonconvex convergence guarantee
(Theorem `theo3`) for *Adaptive Bregman Proximal Stochastic Gradient with a Stabilized
Barzilai--Borwein Step Size* (`arXiv:2608.12009`).

## Main declarations

- Bregman proximal gradient mapping and normalized residual: `bregmanGradMap`,
  `fullGradProxNext`, `fullGradProxNext_eq_bregmanProx_fderiv`, `fullGradProxNext_mem_diff_and_dom`,
  `bregmanProxResidual`, `bregmanProxResidual_eq_smul_bregmanGradMap`,
  `bregmanProxResidual_eq_zero_iff`.
- Stability constant and table-distance Lyapunov: `gammaB`, `tableSqDist`, `tableSqDist_zero`,
  `tableSqDist_nonneg`, `norm_add_sq_le_one_add_inv_mul_sq`, `tableSqDist_condExp_le`.
- One-step Lyapunov descent and Theorem 3: `one_step_compositeObjReal_le`,
  `condExp_compositeObjReal_le`, `nonconvex_lyapunov_condExp_le`, `uniformFinMeasure`,
  `isProbabilityMeasure_uniformFinMeasure`, `integral_uniformFinMeasure_eq_avg`,
  `theorem_3_nonconvex_residual_avg`, `theorem_3_nonconvex_residual`.

## Source correspondence

- `sections/03_theory.tex` (lines 186–206): Definition of the Bregman proximal gradient mapping
  $\mathcal{G}_\eta(x)$, the full-gradient proximal point $\widetilde{x}_{k+1}$, and the
  normalized residual $\mathcal{R}_k$.
- `sections/03_theory.tex` (, lines 220–238) and `sections/10_appendix.tex`
  (lines 327–509, `\eqref{eq:table-distance-recursion}`): Table-distance recursion, one-step
  conditional Lyapunov descent, and the $O(1/K)$ nonconvex convergence bound.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_12009

/-! ### Bregman proximal gradient mapping and normalized residual -/

section BregmanGradientMapping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bregman proximal gradient mapping** (`sections/03_theory.tex:188-195`):
`\mathcal{G}_η(x) = η⁻¹ • (x - Prox^ψ_{h,η}(x, ∇f(x)))`. -/
def bregmanGradMap (f : E → ℝ) (h : E → EReal) (ψ : E → ℝ) (η : ℝ) (x : E) : E :=
  η⁻¹ • (x - bregmanProx ψ h (fderiv ℝ f x) η x)

/-- Definitional unfolding of `bregmanGradMap`. -/
theorem bregmanGradMap_def (f : E → ℝ) (h : E → EReal) (ψ : E → ℝ) (η : ℝ) (x : E) :
    bregmanGradMap f h ψ η x = η⁻¹ • (x - bregmanProx ψ h (fderiv ℝ f x) η x) :=
  (rfl)

/-- Full-gradient Bregman proximal point `\widetilde{x}_{k+1}(ω)`
(`sections/03_theory.tex:197-201`):
`bregmanProx ψ h (finiteSumGrad f x_k(ω)) (η_k(ω)) (x_k(ω))`. -/
def fullGradProxNext {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b)
    (k : ℕ) : E :=
  let xk := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x
  let ηk := adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k
  bregmanProx ψ h (finiteSumGrad f xk) ηk xk

/-- Definitional unfolding of `fullGradProxNext`. -/
theorem fullGradProxNext_def {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      bregmanProx ψ h
        (finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x)
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x :=
  (rfl)

/-- Under `IsAdaBpsgCommon`, for `k ≤ K`, `fullGradProxNext` coincides with the Bregman proximal
step driven by `fderiv ℝ (finiteSumObj f)` at `x_k(ω)`. -/
theorem fullGradProxNext_eq_bregmanProx_fderiv {K n b : ℕ} {hbn : b ≤ n}
    {X D Ωsc Ωdiff : Set E} {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (ω : BatchSeq K n b) {k : ℕ} (hk : k ≤ K) :
    fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      bregmanProx ψ h
        (fderiv ℝ (finiteSumObj f) (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x)
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x := by
  have hx_D : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ∈ D :=
    (hcom.hrun_mem_D ω k hk).1
  have hf_diff : ∀ i : Fin n, DifferentiableAt ℝ (f i)
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x :=
    fun i ↦ hcom.hf_diff i _ (hcom.hDX hx_D)
  rw [fullGradProxNext_def, fderiv_finiteSumObj hf_diff]

/-- Full-gradient Bregman proximal optimality, differentiability-core membership, and finiteness of
`h` at `\widetilde{x}_{k+1}(ω)` under `IsAdaBpsgCommon`. -/
theorem fullGradProxNext_spec {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (ω : BatchSeq K n b) {k : ℕ} (hk : k ≤ K) :
    IsBregmanProxMin ψ h
        (finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x)
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x
        (fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k) ∧
      fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k ∈ Ωdiff ∧
      h (fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k) ≠ ⊤ := by
  rw [fullGradProxNext_def]
  exact hcom.bregmanProx_spec (hcom.hrun_mem_D ω k hk).1 _
    (adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k)

/-- Membership of the full-gradient proximal point `\widetilde{x}_{k+1}(ω)` in `Ωdiff` and
`dom h` under `IsAdaBpsgCommon` (`k ≤ K`). -/
theorem fullGradProxNext_mem_diff_and_dom {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (ω : BatchSeq K n b) {k : ℕ} (hk : k ≤ K) :
    fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k ∈ Ωdiff ∧
      h (fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k) ≠ ⊤ :=
  (fullGradProxNext_spec hcom ω hk).2

/-- Prefix invariance of `fullGradProxNext` at step `k`: depends only on coordinates `j < k`. -/
theorem fullGradProxNext_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m k : ℕ) {ω₁ ω₂ : BatchSeq K n b}
    (hpref : ∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) :
    fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k =
      fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k := by
  rw [fullGradProxNext_def, fullGradProxNext_def,
    adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hpref,
    adaBpsgStepSizeRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hpref]

/-- **Normalized Bregman proximal residual** `\mathcal{R}_k(ω)` (`sections/03_theory.tex:203-206`):
`ηMax⁻¹ • (x_k(ω) - \widetilde{x}_{k+1}(ω))`. -/
def bregmanProxResidual {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b)
    (k : ℕ) : E :=
  ηMax⁻¹ •
    ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x -
      fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)

/-- Definitional unfolding of `bregmanProxResidual`. -/
theorem bregmanProxResidual_def {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      ηMax⁻¹ •
        ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x -
          fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k) :=
  (rfl)

/-- Scaling identity connecting the normalized residual `\mathcal{R}_k(ω)` to the Bregman
proximal gradient mapping `\mathcal{G}_{η_k}(x_k)` (`sections/03_theory.tex:191-206`). -/
theorem bregmanProxResidual_eq_smul_bregmanGradMap {K n b : ℕ} {hbn : b ≤ n}
    {X D Ωsc Ωdiff : Set E} {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (ω : BatchSeq K n b) {k : ℕ} (hk : k ≤ K) :
    bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k / ηMax) •
        bregmanGradMap (finiteSumObj f) h ψ
          (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x := by
  have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k
  have hη_pos : 0 < adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k :=
    lt_of_lt_of_le hcom.hηMin hη_mem.1
  rw [bregmanProxResidual_def, bregmanGradMap_def,
    fullGradProxNext_eq_bregmanProx_fderiv hcom ω hk, smul_smul, div_eq_mul_inv,
    mul_right_comm, mul_inv_cancel₀ hη_pos.ne', one_mul]

/-- Vanishing of `bregmanProxResidual` is equivalent to `fullGradProxNext` fixing `x_k`,
provided `0 < ηMax`. -/
theorem bregmanProxResidual_eq_zero_iff_fullGradProxNext {K n b : ℕ} (hbn : b ≤ n)
    (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E) {η₀ ηMin ηMax α θ : ℝ}
    (hηMax : 0 < ηMax) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k = 0 ↔
      fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x := by
  rw [bregmanProxResidual_def, smul_eq_zero, inv_eq_zero, sub_eq_zero]
  simp [hηMax.ne', eq_comm]

/-- Zero-residual equivalences (`sections/03_theory.tex:206`): for `k ≤ K` under
`IsAdaBpsgCommon` (`0 < ηMin ≤ ηMax`), `\mathcal{R}_k(ω) = 0` iff `\widetilde{x}_{k+1}(ω) = x_k(ω)`
and iff `\mathcal{G}_{η_k(ω)}(x_k(ω)) = 0`. -/
theorem bregmanProxResidual_eq_zero_iff {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (ω : BatchSeq K n b) {k : ℕ} (hk : k ≤ K) :
    (bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k = 0 ↔
      fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x) ∧
    (bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k = 0 ↔
      bregmanGradMap (finiteSumObj f) h ψ
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x = 0) := by
  have hηMax : 0 < ηMax := lt_of_lt_of_le hcom.hηMin hcom.hηMinMax
  have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k
  have hη_pos : 0 < adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k :=
    lt_of_lt_of_le hcom.hηMin hη_mem.1
  have hdiv_ne : adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k / ηMax ≠ 0 :=
    div_ne_zero hη_pos.ne' hηMax.ne'
  refine ⟨bregmanProxResidual_eq_zero_iff_fullGradProxNext hbn f h ψ x₀ hηMax m ω k, ?_⟩
  rw [bregmanProxResidual_eq_smul_bregmanGradMap hcom ω hk, smul_eq_zero]
  simp [hdiv_ne]

end BregmanGradientMapping

/-! ### Stability constant and table-distance Lyapunov recursion -/

section TableDistanceLyapunov

/-- Stability constant `\Gamma_b = 8 σ_b M^2 n (2 n - b) / b^3` in Theorem 3
(`sections/03_theory.tex:222-225`). -/
def gammaB (σb M : ℝ) (n b : ℕ) : ℝ :=
  (8 * σb * M ^ 2 * (n : ℝ) * (2 * (n : ℝ) - (b : ℝ))) / (b : ℝ) ^ 3

/-- Definitional unfolding of `gammaB`. -/
theorem gammaB_def (σb M : ℝ) (n b : ℕ) :
    gammaB σb M n b =
      (8 * σb * M ^ 2 * (n : ℝ) * (2 * (n : ℝ) - (b : ℝ))) / (b : ℝ) ^ 3 :=
  (rfl)

/-- Nonnegativity of `gammaB` whenever `0 ≤ σb` and `b ≤ n`. -/
theorem gammaB_nonneg {σb : ℝ} (M : ℝ) {n b : ℕ} (hσb : 0 ≤ σb) (hbn : b ≤ n) :
    0 ≤ gammaB σb M n b := by
  rw [gammaB_def]
  have hbnr : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have h2n : 0 ≤ 2 * (n : ℝ) - (b : ℝ) := by linarith
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Table-distance Lyapunov term `S_k(ω) = n⁻¹ ∑_{i=1}^n ‖x_k(ω) - φ_i^k(ω)‖^2`
(`sections/10_appendix.tex:388`). -/
def tableSqDist {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b)
    (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖(adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x -
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i‖ ^ 2

/-- Definitional unfolding of `tableSqDist`. -/
theorem tableSqDist_def {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x -
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i‖ ^ 2 :=
  (rfl)

/-- At initialization `k = 0`, `tableSqDist` vanishes because `φ_i^0 = x_0`. -/
@[simp]
theorem tableSqDist_zero {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) :
    tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω 0 = 0 := by
  simp [tableSqDist_def, adaBpsgRun_def]

/-- Nonnegativity of `tableSqDist` at every iteration `k`. -/
theorem tableSqDist_nonneg {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    0 ≤ tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k := by
  rw [tableSqDist_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Prefix invariance of `tableSqDist` at step `k`: depends only on coordinates `j < k`. -/
theorem tableSqDist_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m k : ℕ) {ω₁ ω₂ : BatchSeq K n b}
    (hpref : ∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) :
    tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k =
      tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k := by
  rw [tableSqDist_def, tableSqDist_def, adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hpref]

omit [NormedSpace ℝ E] in
/-- Young-type squared-norm inequality (`sections/10_appendix.tex:405-411`): for any `d, r : E`
and `0 < γ`, `‖d + r‖ ^ 2 ≤ (1 + γ⁻¹) * ‖d‖ ^ 2 + (1 + γ) * ‖r‖ ^ 2`. -/
theorem norm_add_sq_le_one_add_inv_mul_sq (d r : E) {γ : ℝ} (hγ : 0 < γ) :
    ‖d + r‖ ^ 2 ≤ (1 + γ⁻¹) * ‖d‖ ^ 2 + (1 + γ) * ‖r‖ ^ 2 := by
  have htri : ‖d + r‖ ^ 2 ≤ (‖d‖ + ‖r‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le d r) 2
  have hid : (1 + γ⁻¹) * ‖d‖ ^ 2 + (1 + γ) * ‖r‖ ^ 2 - (‖d‖ + ‖r‖) ^ 2 =
      (‖d‖ - γ * ‖r‖) ^ 2 / γ := by
    field_simp [hγ.ne']
    ring
  have hsq : 0 ≤ (‖d‖ - γ * ‖r‖) ^ 2 / γ := div_nonneg (sq_nonneg _) hγ.le
  linarith

private lemma tableSqDist_step_le_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (k : Fin K)
    (ω₁ ω₂ : BatchSeq K n b) (hp : ∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) :
    tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ (k.val + 1) =
      tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ (k.val + 1) :=
  tableSqDist_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m (k.val + 1)
    fun j hj ↦ hp j (Nat.lt_succ_iff.mp hj)

private lemma bregmanDivergence_step_le_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (k : Fin K)
    (ω₁ ω₂ : BatchSeq K n b) (hp : ∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) :
    bregmanDivergence ψ
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ (k.val + 1)).x
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k.val).x =
    bregmanDivergence ψ
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ (k.val + 1)).x
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k.val).x := by
  rw [adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m fun j hj ↦ hp j (Nat.lt_succ_iff.mp hj),
    adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m fun j hj ↦ hp j hj.le]

private lemma compositeObjReal_step_le_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (k : Fin K)
    (ω₁ ω₂ : BatchSeq K n b) (hp : ∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) :
    compositeObjReal (finiteSumObj f) h
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ (k.val + 1)).x =
    compositeObjReal (finiteSumObj f) h
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ (k.val + 1)).x := by
  rw [adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m fun j hj ↦ hp j (Nat.lt_succ_iff.mp hj)]

/-- **Table-distance conditional recursion** (`\eqref{eq:table-distance-recursion}`,
`sections/10_appendix.tex:426-432`): for `γ > 0` and `p = b / n`,
`𝔼_k[S_{k+1}](ω) ≤ 2 * (1 + (1 - p) / γ) * 𝔼_k[D_ψ(x_{k+1}, x_k)](ω) +`
`(1 + γ) * (1 - p) * S_k(ω)`. -/
theorem tableSqDist_condExp_le {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (k : Fin K) {γ : ℝ} (hγ : 0 < γ) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1) |
        batchFiltration K n b k.val] ω ≤
      2 * (1 + (1 - (b : ℝ) / n) / γ) *
        (batchSeqMeasure K n b)[
          fun ω' ↦ bregmanDivergence ψ
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x |
          batchFiltration K n b k.val] ω +
      (1 + γ) * (1 - (b : ℝ) / n) *
        tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val := by
  rw [condExp_batchSeqMeasure_apply hbn k
      (tableSqDist_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k) ω,
    condExp_batchSeqMeasure_apply hbn k
      (bregmanDivergence_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k) ω]
  simp only [smul_eq_mul]
  set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  let r : Fin n → E := fun i ↦ st.x - st.phi i
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hcom.hn
  have hcoef_nn : 0 ≤ 1 + (1 - (b : ℝ) / n) / γ := by
    have hbn_le : (b : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hbn)
    have h1 : 0 ≤ 1 - (b : ℝ) / n := sub_nonneg.mpr hbn_le
    positivity
  have hbatch : ∀ B : BatchIdx n b,
      tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) (k.val + 1) ≤
        2 * (1 + (1 - (b : ℝ) / n) / γ) *
          bregmanDivergence ψ
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) (k.val + 1)).x
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val).x +
        (1 + γ) * (n : ℝ)⁻¹ * ((∑ i : Fin n, ‖r i‖ ^ 2) - ∑ i ∈ B.val, ‖r i‖ ^ 2) := by
    intro B
    set stNext := adaBpsgStep f h ψ ηMin ηMax α θ m k.val B st
    have hupd_lt : adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val =
        st :=
      adaBpsgRun_update_lt hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k B
    have hupd_succ :
        adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) (k.val + 1) =
          stNext :=
      adaBpsgRun_update_succ hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k B
    let d : E := stNext.x - st.x
    have hterm : ∀ i : Fin n,
        ‖stNext.x - stNext.phi i‖ ^ 2 ≤
          ((1 + γ⁻¹) - if i ∈ B.val then γ⁻¹ else 0) * ‖d‖ ^ 2 +
            (1 + γ) * (‖r i‖ ^ 2 - if i ∈ B.val then ‖r i‖ ^ 2 else 0) := by
      intro i
      rw [show stNext.phi i = if i ∈ B.val then st.x else st.phi i from
        adaBpsgStep_phi f h ψ ηMin ηMax α θ m k.val B st i]
      by_cases hi : i ∈ B.val
      · simp only [hi, ↓reduceIte, add_sub_cancel_right, sub_self, mul_zero, add_zero, one_mul, d]
        exact le_rfl
      · simp only [hi, ↓reduceIte, sub_zero]
        rw [show stNext.x - st.phi i = d + r i by simp only [d, r]; abel]
        exact norm_add_sq_le_one_add_inv_mul_sq d (r i) hγ
    have hsum_coef :
        (∑ i : Fin n, ((1 + γ⁻¹) - if i ∈ B.val then γ⁻¹ else 0)) =
          (n : ℝ) + ((n : ℝ) - (b : ℝ)) * γ⁻¹ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : Finset.univ.filter (fun i : Fin n ↦ i ∈ B.val) = B.val := by ext i; simp
      rw [hflt, B.card_eq]
      ring
    have hsum_r :
        (∑ i : Fin n, (‖r i‖ ^ 2 - if i ∈ B.val then ‖r i‖ ^ 2 else 0)) =
          (∑ i : Fin n, ‖r i‖ ^ 2) - ∑ i ∈ B.val, ‖r i‖ ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
      congr 2
      ext i
      simp
    have hsum_le :
        ∑ i : Fin n, ‖stNext.x - stNext.phi i‖ ^ 2 ≤
          ((n : ℝ) + ((n : ℝ) - (b : ℝ)) * γ⁻¹) * ‖d‖ ^ 2 +
            (1 + γ) * ((∑ i : Fin n, ‖r i‖ ^ 2) - ∑ i ∈ B.val, ‖r i‖ ^ 2) := by
      calc ∑ i : Fin n, ‖stNext.x - stNext.phi i‖ ^ 2
          ≤ ∑ i : Fin n, (((1 + γ⁻¹) - if i ∈ B.val then γ⁻¹ else 0) * ‖d‖ ^ 2 +
              (1 + γ) * (‖r i‖ ^ 2 - if i ∈ B.val then ‖r i‖ ^ 2 else 0)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin n, ((1 + γ⁻¹) - if i ∈ B.val then γ⁻¹ else 0)) * ‖d‖ ^ 2 +
              (1 + γ) * ∑ i : Fin n, (‖r i‖ ^ 2 - if i ∈ B.val then ‖r i‖ ^ 2 else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = ((n : ℝ) + ((n : ℝ) - (b : ℝ)) * γ⁻¹) * ‖d‖ ^ 2 +
              (1 + γ) * ((∑ i : Fin n, ‖r i‖ ^ 2) - ∑ i ∈ B.val, ‖r i‖ ^ 2) := by
            rw [hsum_coef, hsum_r]
    have hS_eq :
        tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) (k.val + 1) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖stNext.x - stNext.phi i‖ ^ 2 := by
      rw [tableSqDist_def, hupd_succ]
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnpos.le)
    have hcoef_eq :
        (n : ℝ)⁻¹ * ((n : ℝ) + ((n : ℝ) - (b : ℝ)) * γ⁻¹) = 1 + (1 - (b : ℝ) / n) / γ := by
      field_simp [hnpos.ne', hγ.ne']
    have hnext_sc : stNext.x ∈ Ωsc :=
      hcom.hDΩsc (hupd_succ ▸ (hcom.hrun_mem_D (Function.update ω k B) (k.val + 1) k.isLt).1)
    have hst_diff : st.x ∈ Ωdiff :=
      (hcom.adaBpsgRun_mem_diff_and_dom ω k.val k.isLt.le).1
    have hbreg : ‖d‖ ^ 2 ≤ 2 * bregmanDivergence ψ stNext.x st.x := by
      have hge := hcom.hdgf.bregmanDivergence_ge_half_norm_sq hnext_sc hst_diff
      dsimp only [d]
      linarith
    have hbreg_mul : (1 + (1 - (b : ℝ) / n) / γ) * ‖d‖ ^ 2 ≤
        2 * (1 + (1 - (b : ℝ) / n) / γ) * bregmanDivergence ψ stNext.x st.x := by
      have h1 := mul_le_mul_of_nonneg_left hbreg hcoef_nn
      linarith
    rw [hS_eq, hupd_succ, hupd_lt]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖stNext.x - stNext.phi i‖ ^ 2
        ≤ (n : ℝ)⁻¹ * (((n : ℝ) + ((n : ℝ) - (b : ℝ)) * γ⁻¹) * ‖d‖ ^ 2 +
            (1 + γ) * ((∑ i : Fin n, ‖r i‖ ^ 2) - ∑ i ∈ B.val, ‖r i‖ ^ 2)) := hmul_le
      _ = (1 + (1 - (b : ℝ) / n) / γ) * ‖d‖ ^ 2 +
            (1 + γ) * (n : ℝ)⁻¹ * ((∑ i : Fin n, ‖r i‖ ^ 2) - ∑ i ∈ B.val, ‖r i‖ ^ 2) := by
          rw [mul_add, ← mul_assoc, hcoef_eq]; ring
      _ ≤ 2 * (1 + (1 - (b : ℝ) / n) / γ) * bregmanDivergence ψ stNext.x st.x +
            (1 + γ) * (n : ℝ)⁻¹ * ((∑ i : Fin n, ‖r i‖ ^ 2) - ∑ i ∈ B.val, ‖r i‖ ^ 2) := by
          linarith
  have hcard_pos : (0 : ℝ) < Fintype.card (BatchIdx n b) := by
    rw [fintype_card_batchIdx]
    exact Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hsum_batches := Finset.sum_le_sum fun B (_ : B ∈ Finset.univ) ↦ hbatch B
  have havg_le := mul_le_mul_of_nonneg_left hsum_batches (inv_nonneg.mpr hcard_pos.le)
  have havg_r :
      ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
          ∑ B : BatchIdx n b, ((∑ i : Fin n, ‖r i‖ ^ 2) - ∑ i ∈ B.val, ‖r i‖ ^ 2) =
        (1 - (b : ℝ) / n) * ∑ i : Fin n, ‖r i‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    have hbatch_avg := uniform_batch_sum_avg hcom.hn hbn (fun i ↦ ‖r i‖ ^ 2)
    simp only [smul_eq_mul] at hbatch_avg
    rw [hbatch_avg]
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
    mul_left_comm ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ (2 * (1 + (1 - (b : ℝ) / n) / γ)) _,
    mul_left_comm ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ ((1 + γ) * (n : ℝ)⁻¹) _,
    havg_r] at havg_le
  refine havg_le.trans_eq ?_
  rw [tableSqDist_def]
  change 2 * (1 + (1 - (b : ℝ) / n) / γ) * _ +
      (1 + γ) * (n : ℝ)⁻¹ * ((1 - (b : ℝ) / n) * ∑ i : Fin n, ‖r i‖ ^ 2) =
    2 * (1 + (1 - (b : ℝ) / n) / γ) * _ +
      (1 + γ) * (1 - (b : ℝ) / n) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖r i‖ ^ 2)
  ring

end TableDistanceLyapunov

/-! ### Theorem 3: One-step Lyapunov descent and $O(1/K)$ convergence rate -/

section TheoremThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Deterministic one-step composite objective inequality** (`sections/10_appendix.tex:334-372`):
for every trajectory `ω` and step `k : Fin K`,
`F(x_{k+1}) ≤ F(x_k) - η_k⁻¹ D_ψ(x_k, \widetilde{x}_{k+1}) + (Lbar - η_k⁻¹) D_ψ(x_{k+1}, x_k)
  + (η_k / 2) ‖e_k‖_*^2`. -/
theorem one_step_compositeObjReal_le {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (k : Fin K) (ω : BatchSeq K n b) :
    compositeObjReal (finiteSumObj f) h
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x ≤
      compositeObjReal (finiteSumObj f) h
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          bregmanDivergence ψ
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x
            (fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val) +
        (Lbar - (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹) *
          bregmanDivergence ψ
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x +
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val / 2) *
          ‖finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2 := by
  set xk := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x
  set xNext := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x
  set xTilde := fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  set ηk := adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  set gEst := adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k
  have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k.val
  have hη_pos : 0 < ηk := lt_of_lt_of_le hcom.hηMin hη_mem.1
  have hxk_D : xk ∈ D := (hcom.hrun_mem_D ω k.val k.isLt.le).1
  have hxNext_D : xNext ∈ D := (hcom.hrun_mem_D ω (k.val + 1) k.isLt).1
  have hxk_dom := hcom.adaBpsgRun_mem_diff_and_dom ω k.val k.isLt.le
  have hxNext_dom := hcom.adaBpsgRun_mem_diff_and_dom ω (k.val + 1) k.isLt
  have hxTilde_spec := fullGradProxNext_spec hcom ω k.isLt.le
  have hdgf' := isDGFOn_iff.mp hcom.hdgf
  have hψ_next : DifferentiableAt ℝ ψ xNext := hdgf'.2.2.2.1 xNext hxNext_dom.1
  have hψ_tilde : DifferentiableAt ℝ ψ xTilde := hdgf'.2.2.2.1 xTilde hxTilde_spec.2.1
  have hxNext_eq : xNext = bregmanProx ψ h gEst ηk xk := by
    change (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x = _
    rw [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_x, extendBatchSeq_of_lt hbn ω k.isLt,
      ← adaBpsgRun_def, ← adaBpsgStepSizeRun_def, ← adaBpsgGradEstRun_def]
  have hxNext_min : IsBregmanProxMin ψ h gEst ηk xk xNext :=
    hxNext_eq ▸ (hcom.bregmanProx_spec hxk_D gEst hη_mem).1
  have hsmooth : finiteSumObj f xNext - finiteSumObj f xk -
      finiteSumGrad f xk (xNext - xk) ≤ Lbar * bregmanDivergence ψ xNext xk := by
    have hsm := hcom.hrel_smooth xNext ⟨hxNext_D, hxNext_dom.1⟩ xk ⟨hxk_D, hxk_dom.1⟩
    rwa [fderiv_finiteSumObj fun i ↦ hcom.hf_diff i _ (hcom.hDX hxk_D)] at hsm
  have hprox_stoch := three_point_prox_ineq_real hcom.hprop hcom.hepi hxNext_min hψ_next
    hxTilde_spec.2.2
  have hprox_full := three_point_prox_ineq_real hcom.hprop hcom.hepi hxTilde_spec.1 hψ_tilde
    hxk_dom.2.1
  rw [bregmanDivergence_self] at hprox_full
  have hek_lin : (finiteSumGrad f xk - gEst) (xNext - xTilde) =
      finiteSumGrad f xk (xNext - xk) - finiteSumGrad f xk (xTilde - xk) -
        gEst (xNext - xTilde) := by
    have hvec : xNext - xTilde = (xNext - xk) - (xTilde - xk) := by abel
    rw [sub_apply, hvec, map_sub]
  have hyoung : (finiteSumGrad f xk - gEst) (xNext - xTilde) ≤
      (ηk / 2) * ‖finiteSumGrad f xk - gEst‖ ^ 2 +
        (2 * ηk)⁻¹ * ‖xNext - xTilde‖ ^ 2 :=
    strongDual_apply_le_half_mul_add_half_div (finiteSumGrad f xk - gEst) (xNext - xTilde) hη_pos
  have hbreg_ge : (2 * ηk)⁻¹ * ‖xNext - xTilde‖ ^ 2 ≤
      ηk⁻¹ * bregmanDivergence ψ xTilde xNext := by
    have hxTilde_sc : xTilde ∈ Ωsc := hcom.hdom_sc hxTilde_spec.2.2
    have hge := hcom.hdgf.bregmanDivergence_ge_half_norm_sq hxTilde_sc hxNext_dom.1
    rw [norm_sub_rev xTilde xNext] at hge
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hη_pos.le)
    refine le_trans ?_ hmul
    rw [show (2 * ηk)⁻¹ * ‖xNext - xTilde‖ ^ 2 = ηk⁻¹ * ((1 / 2 : ℝ) * ‖xNext - xTilde‖ ^ 2) by
      field_simp [hη_pos.ne']]
  rw [compositeObjReal_def, compositeObjReal_def]
  linarith

/-- **Conditional one-step composite objective inequality** (`sections/10_appendix.tex:373-385`):
for every `k : Fin K` and `ω : BatchSeq K n b`,
`𝔼_k[F(x_{k+1})](ω) ≤ F(x_k) - η_k⁻¹ D_ψ(x_k, \widetilde{x}_{k+1})
  + (Lbar - η_k⁻¹) 𝔼_k[D_ψ(x_{k+1}, x_k)](ω) + (2 σ_b η_k M^2 / b) S_k(ω)`. -/
theorem condExp_compositeObjReal_le {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ compositeObjReal (finiteSumObj f) h
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x |
        batchFiltration K n b k.val] ω ≤
      compositeObjReal (finiteSumObj f) h
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          bregmanDivergence ψ
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x
            (fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val) +
        (Lbar - (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹) *
          (batchSeqMeasure K n b)[
            fun ω' ↦ bregmanDivergence ψ
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x |
            batchFiltration K n b k.val] ω +
        (2 * σb * adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val * M ^ 2 / b) *
          tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val := by
  have hpref_e : ∀ ω₁ ω₂ : BatchSeq K n b, (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) →
      ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k -
        finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k.val).x‖ ^ 2 =
      ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k -
        finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k.val).x‖ ^ 2 := by
    intro ω₁ ω₂ hp
    rw [adaBpsgGradEstRun_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp,
      adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m fun j hj ↦ hp j hj.le]
  rw [condExp_batchSeqMeasure_apply hbn k
      (compositeObjReal_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k) ω,
    condExp_batchSeqMeasure_apply hbn k
      (bregmanDivergence_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k) ω]
  simp only [smul_eq_mul]
  set xk := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x
  set ηk := adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  set xTilde := fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k.val
  have hη_pos : 0 < ηk := lt_of_lt_of_le hcom.hηMin hη_mem.1
  have hbatch : ∀ B : BatchIdx n b,
      compositeObjReal (finiteSumObj f) h
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) (k.val + 1)).x ≤
        compositeObjReal (finiteSumObj f) h xk - ηk⁻¹ * bregmanDivergence ψ xk xTilde +
          (Lbar - ηk⁻¹) *
            bregmanDivergence ψ
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) (k.val + 1)).x
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val).x +
          (ηk / 2) *
            ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k -
              finiteSumGrad f
                (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val).x‖ ^
                2 := by
    intro B
    have h1 := one_step_compositeObjReal_le hcom k (Function.update ω k B)
    have hlt : ∀ j : Fin K, j.val < k.val → Function.update ω k B j = ω j := fun j hj ↦
      Function.update_of_ne (Fin.ne_of_lt hj) B ω
    have hrun_eq :
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val).x = xk :=
      congrArg AdaBpsgIterate.x (adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hlt)
    have hstep_eq :
        adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val = ηk :=
      adaBpsgStepSizeRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hlt
    have htilde_eq :
        fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val = xTilde :=
      fullGradProxNext_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k.val hlt
    rw [norm_sub_rev (finiteSumGrad f _)] at h1
    simpa only [hrun_eq, hstep_eq, htilde_eq] using h1
  have hcard_pos : (0 : ℝ) < Fintype.card (BatchIdx n b) := by
    rw [fintype_card_batchIdx]
    exact Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have havg_step := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun B (_ : B ∈ Finset.univ) ↦ hbatch B) (inv_nonneg.mpr hcard_pos.le)
  have hsum_const :
      ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
          ∑ _B : BatchIdx n b,
            (compositeObjReal (finiteSumObj f) h xk - ηk⁻¹ * bregmanDivergence ψ xk xTilde) =
        compositeObjReal (finiteSumObj f) h xk - ηk⁻¹ * bregmanDivergence ψ xk xTilde := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard_pos.ne', one_mul]
  have hvar := nonconvex_saga_variance_bound_apply hcom k ω
  rw [condExp_batchSeqMeasure_apply hbn k hpref_e ω, smul_eq_mul] at hvar
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hcom.hn
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hcom.hb
  have hvar_eta :
      (ηk / 2) *
          (((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
            ∑ B : BatchIdx n b,
              ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k -
                finiteSumGrad f
                  (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B)
                    k.val).x‖ ^ 2) ≤
        (2 * σb * ηk * M ^ 2 / b) * tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val := by
    have hmul := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ ηk / 2)
    refine hmul.trans_eq ?_
    rw [tableSqDist_def]
    field_simp [hnpos.ne', hbpos.ne']
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_add, mul_add, hsum_const, mul_left_comm ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ _ _,
    mul_left_comm ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ _ _] at havg_step
  linarith

/-- **One-step conditional objective-plus-table Lyapunov descent inequality**
(`sections/10_appendix.tex:433-486`): with Lyapunov coefficient
`c = 4 σ_b ηMax M^2 n / b^2`, under `gammaB σb M n b * ηMax + Lbar ≤ ηMax⁻¹`,
`𝔼_k[F(x_{k+1}) + c S_{k+1}](ω) ≤ F(x_k) + c S_k(ω) - η_k⁻¹ D_ψ(x_k, \widetilde{x}_{k+1})`. -/
theorem nonconvex_lyapunov_condExp_le {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hstab : gammaB σb M n b * ηMax + Lbar ≤ ηMax⁻¹) (k : Fin K) (ω : BatchSeq K n b) :
    let c : ℝ := 4 * σb * ηMax * M ^ 2 * (n : ℝ) / (b : ℝ) ^ 2
    (batchSeqMeasure K n b)[
        fun ω' ↦ compositeObjReal (finiteSumObj f) h
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x +
          c * tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1) |
        batchFiltration K n b k.val] ω ≤
      compositeObjReal (finiteSumObj f) h
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x +
        c * tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val -
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          bregmanDivergence ψ
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x
            (fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val) := by
  dsimp only
  set c : ℝ := 4 * σb * ηMax * M ^ 2 * (n : ℝ) / (b : ℝ) ^ 2
  have hσb_nn : 0 ≤ σb := zero_le_one.trans hcom.hσb
  have hηMax_pos : 0 < ηMax := lt_of_lt_of_le hcom.hηMin hcom.hηMinMax
  have hc_nn : 0 ≤ c := by positivity
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hcom.hn
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hcom.hb
  have hpref_Lya : ∀ ω₁ ω₂ : BatchSeq K n b, (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) →
      compositeObjReal (finiteSumObj f) h
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ (k.val + 1)).x +
        c * tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ (k.val + 1) =
      compositeObjReal (finiteSumObj f) h
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ (k.val + 1)).x +
        c * tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ (k.val + 1) := by
    intro ω₁ ω₂ hp
    rw [compositeObjReal_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k ω₁ ω₂ hp,
      tableSqDist_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k ω₁ ω₂ hp]
  have hsplit :
      (batchSeqMeasure K n b)[
          fun ω' ↦ compositeObjReal (finiteSumObj f) h
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x +
            c * tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1) |
          batchFiltration K n b k.val] ω =
        (batchSeqMeasure K n b)[
            fun ω' ↦ compositeObjReal (finiteSumObj f) h
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x |
            batchFiltration K n b k.val] ω +
          c * (batchSeqMeasure K n b)[
            fun ω' ↦ tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1) |
            batchFiltration K n b k.val] ω := by
    rw [condExp_batchSeqMeasure_apply hbn k hpref_Lya ω,
      condExp_batchSeqMeasure_apply hbn k
        (compositeObjReal_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k) ω,
      condExp_batchSeqMeasure_apply hbn k
        (tableSqDist_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k) ω]
    simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit]
  set γ : ℝ := (b : ℝ) / (2 * (n : ℝ))
  have hγ : 0 < γ := by positivity
  have hF := condExp_compositeObjReal_le hcom k ω
  have hS := mul_le_mul_of_nonneg_left (tableSqDist_condExp_le hcom k hγ ω) hc_nn
  set ηk := adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k.val
  have hη_pos : 0 < ηk := lt_of_lt_of_le hcom.hηMin hη_mem.1
  have hD_nn :
      0 ≤ (batchSeqMeasure K n b)[
        fun ω' ↦ bregmanDivergence ψ
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x |
        batchFiltration K n b k.val] ω := by
    rw [condExp_batchSeqMeasure_apply hbn k
      (bregmanDivergence_step_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m k) ω, smul_eq_mul]
    have hcard_pos : (0 : ℝ) < Fintype.card (BatchIdx n b) := by
      rw [fintype_card_batchIdx]
      exact Nat.cast_pos.mpr (Nat.choose_pos hbn)
    refine mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun B _ ↦ ?_)
    exact hcom.hdgf.bregmanDivergence_nonneg
      (hcom.hDΩsc (hcom.hrun_mem_D (Function.update ω k B) (k.val + 1) k.isLt).1)
      (hcom.adaBpsgRun_mem_diff_and_dom (Function.update ω k B) k.val k.isLt.le).1
  have hD_coef : (Lbar - ηk⁻¹) + c * (2 * (1 + (1 - (b : ℝ) / n) / γ)) ≤ 0 := by
    have heq : c * (2 * (1 + (1 - (b : ℝ) / n) / γ)) = gammaB σb M n b * ηMax := by
      rw [gammaB_def]
      dsimp only [c, γ]
      field_simp [hnpos.ne', hbpos.ne']
      ring
    have hinv : ηMax⁻¹ ≤ ηk⁻¹ := inv_anti₀ hη_pos hη_mem.2
    linarith
  have hD_term :
      ((Lbar - ηk⁻¹) + c * (2 * (1 + (1 - (b : ℝ) / n) / γ))) *
          (batchSeqMeasure K n b)[
            fun ω' ↦ bregmanDivergence ψ
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x |
            batchFiltration K n b k.val] ω ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hD_coef hD_nn
  have hS_coef :
      c * ((1 + γ) * (1 - (b : ℝ) / n)) + (2 * σb * ηk * M ^ 2 / b) ≤ c := by
    have hdiff :
        c - (c * ((1 + γ) * (1 - (b : ℝ) / n)) + (2 * σb * ηk * M ^ 2 / b)) =
          2 * σb * M ^ 2 * (ηMax - ηk) / b + 2 * σb * ηMax * M ^ 2 / n := by
      dsimp only [c, γ]
      field_simp [hnpos.ne', hbpos.ne']
      ring
    have hη_diff : 0 ≤ ηMax - ηk := sub_nonneg.mpr hη_mem.2
    have hnonneg : 0 ≤ 2 * σb * M ^ 2 * (ηMax - ηk) / b + 2 * σb * ηMax * M ^ 2 / n := by
      positivity
    linarith
  have hS_term :
      (c * ((1 + γ) * (1 - (b : ℝ) / n)) + (2 * σb * ηk * M ^ 2 / b)) *
          tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val ≤
        c * tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val :=
    mul_le_mul_of_nonneg_right hS_coef (tableSqDist_nonneg hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)
  linarith

/-- Independent uniform probability measure on the finite iteration index set `Fin K`. -/
def uniformFinMeasure (K : ℕ) : Measure (Fin K) :=
  ((K : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (K : ℕ) :
    uniformFinMeasure K = ((K : ℝ≥0∞))⁻¹ • Measure.count :=
  (rfl)

/-- Whenever `0 < K`, `uniformFinMeasure K` is a probability measure on `Fin K`. -/
theorem isProbabilityMeasure_uniformFinMeasure {K : ℕ} (hK : 0 < K) :
    IsProbabilityMeasure (uniformFinMeasure K) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hK.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral against `uniformFinMeasure K` equals the uniform finite average over
`Fin K`. -/
theorem integral_uniformFinMeasure_eq_avg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (K : ℕ) (φ : Fin K → V) :
    ∫ k : Fin K, φ k ∂uniformFinMeasure K = ((K : ℝ))⁻¹ • ∑ k : Fin K, φ k := by
  rw [uniformFinMeasure_def, integral_smul_measure, integral_fintype Integrable.of_finite,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Measure.real_def]

/-- **Theorem 3 (, averaged expectation form)** (`sections/03_theory.tex:220-238`,
`sections/10_appendix.tex:487-508`): under common Assumption 1, `0 < K`, finite lower bound
`F(x) ≥ F_inf`, and stability condition `Γ_b ηMax + Lbar ≤ ηMax⁻¹`,
`K⁻¹ ∑_{k=0}^{K-1} 𝔼[‖\mathcal{R}_k‖^2] ≤ 2 (F(x₀) - F_inf) / (K ηMax)`. -/
theorem theorem_3_nonconvex_residual_avg {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hK : 0 < K) {F_inf : ℝ}
    (hF_inf : ∀ x : E, (F_inf : EReal) ≤ compositeObj (finiteSumObj f) h x)
    (hstab : gammaB σb M n b * ηMax + Lbar ≤ ηMax⁻¹) :
    (K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω : BatchSeq K n b,
          ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2
          ∂batchSeqMeasure K n b ≤
      2 * (compositeObjReal (finiteSumObj f) h x₀ - F_inf) / ((K : ℝ) * ηMax) := by
  set μ := batchSeqMeasure K n b
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_batchSeqMeasure K hbn
  set c : ℝ := 4 * σb * ηMax * M ^ 2 * (n : ℝ) / (b : ℝ) ^ 2
  have hσb_nn : 0 ≤ σb := zero_le_one.trans hcom.hσb
  have hηMax_pos : 0 < ηMax := lt_of_lt_of_le hcom.hηMin hcom.hηMinMax
  have hc_nn : 0 ≤ c := by positivity
  let Φ : ℕ → BatchSeq K n b → ℝ := fun k ω ↦
    compositeObjReal (finiteSumObj f) h
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x +
      c * tableSqDist hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k
  have hstep : ∀ k : Fin K,
      (ηMax / 2) * ∫ ω, ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2 ∂μ ≤
        (∫ ω, Φ k.val ω ∂μ) - (∫ ω, Φ (k.val + 1) ω ∂μ) := by
    intro k
    have hpoint : ∀ ω : BatchSeq K n b,
        (ηMax / 2) * ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2 ≤
          Φ k.val ω - μ[Φ (k.val + 1) | batchFiltration K n b k.val] ω := by
      intro ω
      have hdesc := nonconvex_lyapunov_condExp_le hcom hstab k ω
      set xk := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x
      set xTilde := fullGradProxNext hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
      set ηk := adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
      have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k.val
      have hη_pos : 0 < ηk := lt_of_lt_of_le hcom.hηMin hη_mem.1
      have hxk_sc : xk ∈ Ωsc := hcom.hDΩsc (hcom.hrun_mem_D ω k.val k.isLt.le).1
      have hxTilde_diff : xTilde ∈ Ωdiff := (fullGradProxNext_mem_diff_and_dom hcom ω k.isLt.le).1
      have hbreg_ge := hcom.hdgf.bregmanDivergence_ge_half_norm_sq hxk_sc hxTilde_diff
      have hinv : ηMax⁻¹ ≤ ηk⁻¹ := inv_anti₀ hη_pos hη_mem.2
      have hnorm_res :
          (ηMax / 2) * ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2 =
            ηMax⁻¹ * ((1 / 2 : ℝ) * ‖xk - xTilde‖ ^ 2) := by
        rw [bregmanProxResidual_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hηMax_pos.le),
          mul_pow]
        field_simp [hηMax_pos.ne']
        rfl
      have hbreg_eta :
          ηMax⁻¹ * ((1 / 2 : ℝ) * ‖xk - xTilde‖ ^ 2) ≤ ηk⁻¹ * bregmanDivergence ψ xk xTilde := by
        calc ηMax⁻¹ * ((1 / 2 : ℝ) * ‖xk - xTilde‖ ^ 2)
            ≤ ηk⁻¹ * ((1 / 2 : ℝ) * ‖xk - xTilde‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
          _ ≤ ηk⁻¹ * bregmanDivergence ψ xk xTilde :=
              mul_le_mul_of_nonneg_left hbreg_ge (inv_nonneg.mpr hη_pos.le)
      linarith
    have hint := MeasureTheory.integral_mono (Integrable.of_finite (μ := μ))
      (Integrable.of_finite (μ := μ) :
        Integrable (fun ω ↦ Φ k.val ω - μ[Φ (k.val + 1) | batchFiltration K n b k.val] ω) μ)
      hpoint
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)),
      MeasureTheory.integral_condExp ((batchFiltration K n b).le k.val)] at hint
    exact hint
  have hsum_fin :
      (∑ k : Fin K, (ηMax / 2) *
          ∫ ω, ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2 ∂μ) ≤
        (∫ ω, Φ 0 ω ∂μ) - (∫ ω, Φ K ω ∂μ) := by
    calc (∑ k : Fin K, (ηMax / 2) *
            ∫ ω, ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2 ∂μ)
        ≤ ∑ k : Fin K, ((∫ ω, Φ k.val ω ∂μ) - (∫ ω, Φ (k.val + 1) ω ∂μ)) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∑ k ∈ Finset.range K, ((∫ ω, Φ k ω ∂μ) - (∫ ω, Φ (k + 1) ω ∂μ)) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ (∫ ω, Φ k ω ∂μ) - (∫ ω, Φ (k + 1) ω ∂μ)) K
      _ = (∫ ω, Φ 0 ω ∂μ) - (∫ ω, Φ K ω ∂μ) :=
          Finset.sum_range_sub' (fun k ↦ ∫ ω, Φ k ω ∂μ) K
  have hPhi0 : ∫ ω, Φ 0 ω ∂μ = compositeObjReal (finiteSumObj f) h x₀ := by
    have hfun : Φ 0 = fun _ ↦ compositeObjReal (finiteSumObj f) h x₀ := by
      ext ω
      simp only [Φ, tableSqDist_zero, mul_zero, add_zero, adaBpsgRun_def, adaBpsgSeq_zero,
        adaBpsgInit_x]
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hPhiK : F_inf ≤ ∫ ω, Φ K ω ∂μ := by
    have hpointK : ∀ ω : BatchSeq K n b, F_inf ≤ Φ K ω := by
      intro ω
      have hxK_dom := (hcom.adaBpsgRun_mem_diff_and_dom ω K le_rfl).2.1
      have hxK_bot := hcom.hprop.ne_bot (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω K).x
      have hF_le : F_inf ≤
          compositeObjReal (finiteSumObj f) h
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω K).x := by
        have hE := hF_inf (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω K).x
        rwa [← coe_compositeObjReal hxK_dom hxK_bot, EReal.coe_le_coe_iff] at hE
      have hSK := tableSqDist_nonneg hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω K
      dsimp only [Φ]
      linarith [mul_nonneg hc_nn hSK]
    have hintK := MeasureTheory.integral_mono (Integrable.of_finite (μ := μ))
      (Integrable.of_finite (μ := μ)) hpointK
    simpa [integral_const, probReal_univ] using hintK
  have htotal :
      (ηMax / 2) * ∑ k : Fin K,
          ∫ ω, ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2 ∂μ ≤
        compositeObjReal (finiteSumObj f) h x₀ - F_inf := by
    rw [Finset.mul_sum]
    linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdiv :
      ∑ k : Fin K, ∫ ω, ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k‖ ^ 2 ∂μ ≤
        (compositeObjReal (finiteSumObj f) h x₀ - F_inf) / (ηMax / 2) :=
    (le_div_iff₀' (by positivity : 0 < ηMax / 2)).mpr htotal
  have havg := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hKpos.le)
  refine havg.trans_eq ?_
  field_simp [hKpos.ne', hηMax_pos.ne']

/-- **Theorem 3 (, randomized index `R ~ Unif(Fin K)`)**
(`sections/03_theory.tex:220-238`, `sections/10_appendix.tex:503-508`): under common
Assumption 1, `0 < K`, finite lower bound `F(x) ≥ F_inf`, and stability condition
`Γ_b ηMax + Lbar ≤ ηMax⁻¹`, for `R` drawn independently and uniformly from `Fin K`,
`𝔼[‖\mathcal{R}_R‖^2] ≤ 2 (F(x₀) - F_inf) / (K ηMax)`. -/
theorem theorem_3_nonconvex_residual {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hK : 0 < K) {F_inf : ℝ}
    (hF_inf : ∀ x : E, (F_inf : EReal) ≤ compositeObj (finiteSumObj f) h x)
    (hstab : gammaB σb M n b * ηMax + Lbar ≤ ηMax⁻¹) :
    ∫ p : BatchSeq K n b × Fin K,
        ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m p.1 p.2‖ ^ 2
        ∂((batchSeqMeasure K n b).prod (uniformFinMeasure K)) ≤
      2 * (compositeObjReal (finiteSumObj f) h x₀ - F_inf) / ((K : ℝ) * ηMax) := by
  have hprob_seq : IsProbabilityMeasure (batchSeqMeasure K n b) :=
    isProbabilityMeasure_batchSeqMeasure K hbn
  have hprob_fin : IsProbabilityMeasure (uniformFinMeasure K) :=
    isProbabilityMeasure_uniformFinMeasure hK
  have hint_prod :
      Integrable (fun p : BatchSeq K n b × Fin K ↦
          ‖bregmanProxResidual hbn f h ψ x₀ η₀ ηMin ηMax α θ m p.1 p.2‖ ^ 2)
        ((batchSeqMeasure K n b).prod (uniformFinMeasure K)) :=
    Integrable.of_finite
  rw [MeasureTheory.integral_prod_symm _ hint_prod,
    integral_uniformFinMeasure_eq_avg, smul_eq_mul]
  exact theorem_3_nonconvex_residual_avg hcom hK hF_inf hstab

end TheoremThree

end Papers.arxiv_2608_12009
