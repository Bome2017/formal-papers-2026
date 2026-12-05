module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import Papers.arxiv_2601_12738.InertialRecurrence
public import Papers.arxiv_2601_12738.WarpedResolvent

/-!
# Generalized Inertial Proximal Point Algorithm (GIPPA): Scheme, Control Lemma, and Boundedness

This module formalizes the algorithmic definition, stopping criterion, warped-kernel assumptions,
second-order control inequality, boundedness/summability corollaries, and non-inertial nonlinear
kernel specialization of the Generalized Inertial Proximal Point Algorithm (`GIPPA`) from Section 1
(lines 211–252) and Section 4 (`\label{sec4}`, lines 804–942 and 1383–1390) of `arXiv:2601.12738v1`:

1. **Inertial extrapolation and algorithmic trajectory**: the inertial extrapolation map
   `gippaExtrap`, the recursively generated iterate sequence `gippaSeq`, reduction to the
   non-inertial generalized proximal point iteration (`GPPA`) when $\alpha_n = 0$, and reduction of
   the identity-kernel warped resolvent to the classical resolvent (`PPA`) for maximally monotone
   operators.
2. **Warped-kernel assumptions and stopping criterion**: `IsMonotoneWarpedKernel`,
   `IsStronglyMonotoneWarpedKernel`, the implication from strong to monotone warped-kernel
   assumptions, and exact zero-set membership when $x_{n+1} = y_n$.
3. **Control inequality, boundedness, summability, and norm convergence**: the warped-resolvent
   descent estimate, the inertial extrapolation squared-norm identities, the second-order inertial
   difference inequality, boundedness of $(\|v(x_n) - v(x^*)\|^2)$, summability of
   $\sum_n \|v(x_{n+1}) - v(x_n)\|^2$, and convergence of $(\|v(x_n) - v(x^*)\|)$ for nondecreasing
   $\alpha_n \in [0, \bar{\alpha}]$ with $\bar{\alpha} \in [0, 1/3)$.
4. **Non-inertial `GPPA` with nonlinear kernels**: when $\alpha_n = 0$ for all $n$, asymptotic
   warped regularity $\|v(x_n) - v(x_{n+1})\| \to 0$, weak cluster-point optimality, and
   $\mathrm{dist}(x_n, \mathrm{zer}(F)) \to 0$ hold for arbitrary (not necessarily linear) maps
   $v : H \to H$.

The main weak, strong, and $R$-linear convergence theorems for `GIPPA` are proved in
`Papers.arxiv_2601_12738.InertialConvergence`.

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- GIPPA extrapolation and sequence: `gippaSeq`, `gippaExtrap`, `gippaExtrap_def`,
  `gippaExtrap_zero`, `gippaExtrap_of_one_le`, `gippaExtrap_succ`, `gippaExtrap_zero_alpha`,
  `gippaSeq_zero`, `gippaSeq_one`, `gippaSeq_add_two`, `gippaSeq_succ_of_one_le`,
  `gippaSeq_zero_alpha_succ_of_one_le`.
- Warped-kernel assumptions, classical PPA reduction, and stopping criterion:
  `IsMonotoneWarpedKernel`, `isMonotoneWarpedKernel_def`, `isMonotoneWarpedKernel_iff`,
  `IsStronglyMonotoneWarpedKernel`, `isStronglyMonotoneWarpedKernel_def`,
  `isStronglyMonotoneWarpedKernel_iff`, `IsStronglyMonotoneWarpedKernel.isMonotoneWarpedKernel`,
  `gippaSeq_mem_zeroSet_of_eq_gippaExtrap`, `isMonotoneWarpedKernel_id_of_isMaximalMonotone`,
  `warpedResolvent_id_eq_resolvent_of_isMaximalMonotone`.
- Control inequality and boundedness / summability: `gippa_residual_mem`,
  `gippa_norm_extrap_sub_sq_eq`, `gippa_norm_sub_extrap_sq_ge`,
  `gippa_norm_sub_sq_le_extrap_sub`, `gippa_norm_sub_sq_step_le`, `gippaLyapunov`,
  `gippaLyapunov_def`, `gippaLyapunov_lower_le`, `gippa_isBounded_norm_sub_sq`,
  `gippa_summable_norm_sub_sq`, `gippa_isBounded_and_summable_norm_sub_sq`,
  `gippa_exists_tendsto_norm_sub`.
- Non-inertial nonlinear-kernel `GPPA`: `gppa_nonlinear_tendsto_norm_sub_zero`,
  `gppa_nonlinear_weakSeqClusterPt_mem_zeroSet`, `gppa_nonlinear_tendsto_infDist_zeroSet_zero`.

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 1 lines
211–252 and Section 4 `\label{sec4}`, lines 804–942 and 1383–1390):
- Algorithm `GIPPA`, stopping criterion, and GPPA / PPA specializations (lines 211–252, 959–962):
  `gippaSeq`, `gippaExtrap`, `gippaSeq_succ_of_one_le`, `gippaSeq_mem_zeroSet_of_eq_gippaExtrap`,
  `gippaExtrap_zero_alpha`, `gippaSeq_zero_alpha_succ_of_one_le`,
  `isMonotoneWarpedKernel_id_of_isMaximalMonotone`,
  `warpedResolvent_id_eq_resolvent_of_isMaximalMonotone`.
- Warped-kernel assumptions (lines 809–812, 1204–1208): `IsMonotoneWarpedKernel`,
  `IsStronglyMonotoneWarpedKernel`, `IsStronglyMonotoneWarpedKernel.isMonotoneWarpedKernel`.
- Control inequality and intermediate identities (`\label{lem5}`, lines 815–880):
  `gippa_residual_mem`, `gippa_norm_sub_sq_le_extrap_sub`, `gippa_norm_extrap_sub_sq_eq`,
  `gippa_norm_sub_extrap_sq_ge`, `gippa_norm_sub_sq_step_le` (making explicit the standing
  initialization bound $\alpha_n \ge 0$ from line 215 used at inequality `\label{8b}`).
- Boundedness, summability, and warped norm limit (`\label{coro-disc}`, lines 883–941 and
  1125–1156): `gippa_isBounded_norm_sub_sq`, `gippa_summable_norm_sub_sq`,
  `gippa_isBounded_and_summable_norm_sub_sq`, `gippa_exists_tendsto_norm_sub`.
- Non-inertial `GPPA` properties without linearity of $v$ (lines 1383–1390):
  `gppa_nonlinear_tendsto_norm_sub_zero`, `gppa_nonlinear_weakSeqClusterPt_mem_zeroSet`,
  `gppa_nonlinear_tendsto_infDist_zeroSet_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_12738

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### GIPPA Extrapolation and Iterate Sequence -/

section Sequence

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Iterate sequence $(x_n)_{n \in \mathbb{N}}$ of the Generalized Inertial Proximal Point Algorithm
(`GIPPA`) with operator $F : H \to \mathcal{P}(H)$, kernel $v : H \to H$, stepsizes
$\gamma : \mathbb{N} \to \mathbb{R}$, inertial parameters $\alpha : \mathbb{N} \to \mathbb{R}$, and
initial points $x_0, x_1 \in H$: $x_0, x_1$ at indices $0, 1$, and
$x_{n+1} = J_{\gamma_n F}^v(x_n + \alpha_n (x_n - x_{n-1}))$ for $n \ge 1$. -/
noncomputable def gippaSeq (F : H → Set H) (v : H → H) (γ α : ℕ → ℝ) (x₀ x₁ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₁
  | n + 2 =>
    warpedResolvent (opSmul (γ (n + 1)) F) v
      (gippaSeq F v γ α x₀ x₁ (n + 1) +
        α (n + 1) • (gippaSeq F v γ α x₀ x₁ (n + 1) - gippaSeq F v γ α x₀ x₁ n))

/-- Inertial extrapolation sequence $y_n = x_n + \alpha_n (x_n - x_{n-1})$ for $n \ge 1$, anchored
by $y_0 = x_0$ at $n = 0$. -/
def gippaExtrap (x : ℕ → H) (α : ℕ → ℝ) (n : ℕ) : H :=
  if n = 0 then x 0 else x n + α n • (x n - x (n - 1))

/-- Definitional unfolding of `gippaExtrap`. -/
theorem gippaExtrap_def (x : ℕ → H) (α : ℕ → ℝ) (n : ℕ) :
    gippaExtrap x α n = if n = 0 then x 0 else x n + α n • (x n - x (n - 1)) :=
  rfl

@[simp, grind =]
theorem gippaExtrap_zero (x : ℕ → H) (α : ℕ → ℝ) :
    gippaExtrap x α 0 = x 0 :=
  rfl

/-- For $n \ge 1$, `gippaExtrap x α n` unfolds to $x_n + \alpha_n (x_n - x_{n-1})$. -/
theorem gippaExtrap_of_one_le (x : ℕ → H) (α : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gippaExtrap x α n = x n + α n • (x n - x (n - 1)) := by
  cases n with
  | zero => omega
  | succ _ => rfl

@[simp, grind =]
theorem gippaExtrap_succ (x : ℕ → H) (α : ℕ → ℝ) (n : ℕ) :
    gippaExtrap x α (n + 1) = x (n + 1) + α (n + 1) • (x (n + 1) - x n) :=
  rfl

/-- With zero inertial parameters $\alpha_n = 0$, the extrapolated point coincides with $x_n$. -/
@[simp]
theorem gippaExtrap_zero_alpha (x : ℕ → H) (n : ℕ) :
    gippaExtrap x (fun _ ↦ 0) n = x n := by
  cases n <;> simp

@[simp, grind =]
theorem gippaSeq_zero (F : H → Set H) (v : H → H) (γ α : ℕ → ℝ) (x₀ x₁ : H) :
    gippaSeq F v γ α x₀ x₁ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem gippaSeq_one (F : H → Set H) (v : H → H) (γ α : ℕ → ℝ) (x₀ x₁ : H) :
    gippaSeq F v γ α x₀ x₁ 1 = x₁ :=
  rfl

@[simp, grind =]
theorem gippaSeq_add_two (F : H → Set H) (v : H → H) (γ α : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    gippaSeq F v γ α x₀ x₁ (n + 2) =
      warpedResolvent (opSmul (γ (n + 1)) F) v
        (gippaSeq F v γ α x₀ x₁ (n + 1) +
          α (n + 1) • (gippaSeq F v γ α x₀ x₁ (n + 1) - gippaSeq F v γ α x₀ x₁ n)) :=
  rfl

/-- For every $n \ge 1$, the `GIPPA` update satisfies $x_{n+1} = J_{\gamma_n F}^v(y_n)$ where
$y_n = x_n + \alpha_n (x_n - x_{n-1})$. -/
theorem gippaSeq_succ_of_one_le (F : H → Set H) (v : H → H) (γ α : ℕ → ℝ) (x₀ x₁ : H)
    {n : ℕ} (hn : 1 ≤ n) :
    gippaSeq F v γ α x₀ x₁ (n + 1) =
      warpedResolvent (opSmul (γ n) F) v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) := by
  cases n with
  | zero => omega
  | succ _ => rfl

/-- When $\alpha_n = 0$ for all $n$, `gippaSeq` reduces for $n \ge 1$ to the non-inertial
generalized proximal point update $x_{n+1} = J_{\gamma_n F}^v(x_n)$. -/
theorem gippaSeq_zero_alpha_succ_of_one_le (F : H → Set H) (v : H → H) (γ : ℕ → ℝ) (x₀ x₁ : H)
    {n : ℕ} (hn : 1 ≤ n) :
    gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ (n + 1) =
      warpedResolvent (opSmul (γ n) F) v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ n) := by
  rw [gippaSeq_succ_of_one_le F v γ (fun _ ↦ 0) x₀ x₁ hn, gippaExtrap_zero_alpha]

end Sequence

/-! ### Warped-Kernel Assumptions, Classical PPA Reduction, and Stopping Criterion -/

section AssumptionsAndStopping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotone warped-kernel condition for `GIPPA`: positive stepsizes $\gamma_n > 0$, pair
monotonicity of $(F, v)$ for a continuous linear kernel $v : H \to_L H$, and well-definedness of the
warped resolvent $J_{\gamma_n F}^v$ (disjoint injectivity of $\gamma_n F + v$ and
$\mathrm{ran}(v) \subseteq \mathrm{ran}(\gamma_n F + v)$) for every $n \in \mathbb{N}$. -/
def IsMonotoneWarpedKernel (F : H → Set H) (v : H →L[ℝ] H) (γ : ℕ → ℝ) : Prop :=
  (∀ n, 0 < γ n) ∧ IsMonotonePair F (ofFun v) ∧
    ∀ n, IsWellDefinedWarpedResolvent (opSmul (γ n) F) v

/-- Definitional unfolding of `IsMonotoneWarpedKernel`. -/
theorem isMonotoneWarpedKernel_def (F : H → Set H) (v : H →L[ℝ] H) (γ : ℕ → ℝ) :
    IsMonotoneWarpedKernel F v γ =
      ((∀ n, 0 < γ n) ∧ IsMonotonePair F (ofFun v) ∧
        ∀ n, IsWellDefinedWarpedResolvent (opSmul (γ n) F) v) :=
  rfl

@[simp, grind =]
theorem isMonotoneWarpedKernel_iff {F : H → Set H} {v : H →L[ℝ] H} {γ : ℕ → ℝ} :
    IsMonotoneWarpedKernel F v γ ↔
      (∀ n, 0 < γ n) ∧ IsMonotonePair F (ofFun v) ∧
        ∀ n, IsWellDefinedWarpedResolvent (opSmul (γ n) F) v :=
  Iff.rfl

/-- Strongly monotone warped-kernel condition with modulus $\beta \in \mathbb{R}$ for `GIPPA`:
positive stepsizes $\gamma_n > 0$, $\beta$-strong pair monotonicity of $(F, v)$ for a continuous
linear kernel $v : H \to_L H$, and $\mathrm{ran}(v) \subseteq \mathrm{ran}(\gamma_n F + v)$ for
every $n \in \mathbb{N}$. -/
def IsStronglyMonotoneWarpedKernel (β : ℝ) (F : H → Set H) (v : H →L[ℝ] H) (γ : ℕ → ℝ) : Prop :=
  (∀ n, 0 < γ n) ∧ IsStronglyMonotonePair β F (ofFun v) ∧
    ∀ n, Set.range v ⊆ operatorRange (opAdd (opSmul (γ n) F) (ofFun v))

/-- Definitional unfolding of `IsStronglyMonotoneWarpedKernel`. -/
theorem isStronglyMonotoneWarpedKernel_def (β : ℝ) (F : H → Set H) (v : H →L[ℝ] H) (γ : ℕ → ℝ) :
    IsStronglyMonotoneWarpedKernel β F v γ =
      ((∀ n, 0 < γ n) ∧ IsStronglyMonotonePair β F (ofFun v) ∧
        ∀ n, Set.range v ⊆ operatorRange (opAdd (opSmul (γ n) F) (ofFun v))) :=
  rfl

@[simp, grind =]
theorem isStronglyMonotoneWarpedKernel_iff {β : ℝ} {F : H → Set H} {v : H →L[ℝ] H} {γ : ℕ → ℝ} :
    IsStronglyMonotoneWarpedKernel β F v γ ↔
      (∀ n, 0 < γ n) ∧ IsStronglyMonotonePair β F (ofFun v) ∧
        ∀ n, Set.range v ⊆ operatorRange (opAdd (opSmul (γ n) F) (ofFun v)) :=
  Iff.rfl

/-- Every strongly monotone warped kernel satisfies `IsMonotoneWarpedKernel`, since $\beta$-strong
pair monotonicity implies pair monotonicity and disjoint injectivity of $\gamma_n F + v$ for
$\gamma_n > 0$. -/
theorem IsStronglyMonotoneWarpedKernel.isMonotoneWarpedKernel {β : ℝ} {F : H → Set H}
    {v : H →L[ℝ] H} {γ : ℕ → ℝ} (h : IsStronglyMonotoneWarpedKernel β F v γ) :
    IsMonotoneWarpedKernel F v γ :=
  ⟨h.1, h.2.1.isMonotonePair, fun n ↦ isWellDefinedWarpedResolvent_iff.mpr
    ⟨h.2.1.isDisjointlyInjective_opAdd_opSmul (h.1 n), h.2.2 n⟩⟩

/-- Stopping criterion of `GIPPA`: under `IsMonotoneWarpedKernel F v γ`, if at step $n \ge 1$ the
next iterate $x_{n+1}$ coincides with the extrapolated point $y_n$, then
$x_{n+1} \in \mathrm{zer}(F)$. -/
theorem gippaSeq_mem_zeroSet_of_eq_gippaExtrap {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {x₀ x₁ : H} (hK : IsMonotoneWarpedKernel F v γ) {n : ℕ} (hn : 1 ≤ n)
    (heq : gippaSeq F v γ α x₀ x₁ (n + 1) = gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) :
    gippaSeq F v γ α x₀ x₁ (n + 1) ∈ zeroSet F := by
  have hstep := gippaSeq_succ_of_one_le F v γ α x₀ x₁ hn
  rw [← heq] at hstep
  have hmem : gippaSeq F v γ α x₀ x₁ (n + 1) ∈ zeroSet (opSmul (γ n) F) :=
    ((hK.2.2 n).warpedResolvent_eq_self_iff_mem_zeroSet).mp hstep.symm
  rwa [zeroSet_opSmul (hK.1 n).ne' F] at hmem

/-- On a real Hilbert space, every maximally monotone operator $F$ with positive stepsizes
$\gamma_n > 0$ satisfies `IsMonotoneWarpedKernel` with the identity kernel
`ContinuousLinearMap.id ℝ H`. -/
theorem isMonotoneWarpedKernel_id_of_isMaximalMonotone [CompleteSpace H] {F : H → Set H}
    (hF : IsMaximalMonotone F) {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) :
    IsMonotoneWarpedKernel F (ContinuousLinearMap.id ℝ H) γ := by
  have hpair : IsMonotonePair F (ofFun (ContinuousLinearMap.id ℝ H)) :=
    isMonotonePair_ofFun_id_iff.mpr hF.isSetMonotone
  refine ⟨hγ, hpair, fun n ↦ isWellDefinedWarpedResolvent_iff.mpr ⟨?_, ?_⟩⟩
  · exact hpair.isDisjointlyInjective_opAdd_opSmul_of_norm_sub_le zero_lt_one
      (fun _ _ ↦ by simp) (hγ n).le
  · rintro _ ⟨y, rfl⟩
    rw [mem_operatorRange_iff]
    refine ⟨resolvent F (γ n) y, mem_opAdd_iff.mpr ?_⟩
    refine ⟨y - resolvent F (γ n) y, mem_opSmul_iff.mpr
      ⟨(γ n)⁻¹ • (y - resolvent F (γ n) y), hF.sub_resolvent_mem (hγ n) y,
        smul_inv_smul₀ (hγ n).ne' _⟩,
      resolvent F (γ n) y, mem_ofFun_iff.mpr rfl, sub_add_cancel y _⟩

/-- For a maximally monotone operator $F$ on a real Hilbert space and $\gamma > 0$, the warped
resolvent of $\gamma F$ with respect to the identity kernel coincides with the classical resolvent
`resolvent F γ`. -/
theorem warpedResolvent_id_eq_resolvent_of_isMaximalMonotone [CompleteSpace H] {F : H → Set H}
    (hF : IsMaximalMonotone F) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    warpedResolvent (opSmul γ F) (ContinuousLinearMap.id ℝ H) y = resolvent F γ y := by
  have hwd : IsWellDefinedWarpedResolvent (opSmul γ F) (ContinuousLinearMap.id ℝ H) :=
    (isMonotoneWarpedKernel_id_of_isMaximalMonotone hF (fun _ ↦ hγ)).2.2 0
  symm
  rw [hwd.eq_warpedResolvent_iff, mem_opSmul_iff]
  exact ⟨γ⁻¹ • (y - resolvent F γ y), hF.sub_resolvent_mem hγ y,
    smul_inv_smul₀ hγ.ne' (y - resolvent F γ y)⟩

end AssumptionsAndStopping

/-! ### Control Inequality, Boundedness, Summability, and Limit of Warped Distances -/

section ControlAndBoundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scaled graph residual inclusion for `GIPPA`: under `IsMonotoneWarpedKernel F v γ`, for every
$n \ge 1$ the vector $\gamma_n^{-1}(v(y_n) - v(x_{n+1}))$ belongs to $F(x_{n+1})$. -/
theorem gippa_residual_mem {F : H → Set H} {v : H →L[ℝ] H} {γ : ℕ → ℝ} (α : ℕ → ℝ)
    (x₀ x₁ : H) (hK : IsMonotoneWarpedKernel F v γ) {n : ℕ} (hn : 1 ≤ n) :
    (γ n)⁻¹ • (v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) -
      v (gippaSeq F v γ α x₀ x₁ (n + 1))) ∈ F (gippaSeq F v γ α x₀ x₁ (n + 1)) := by
  have hmem := (hK.2.2 n).sub_warpedResolvent_mem (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n)
  rw [← gippaSeq_succ_of_one_le F v γ α x₀ x₁ hn, mem_opSmul_iff] at hmem
  rcases hmem with ⟨u, hu, heq⟩
  rwa [← heq, inv_smul_smul₀ (hK.1 n).ne']

/-- Squared-norm expansion of the warped inertial extrapolation difference $v(y_n) - v(x^*)$ for a
linear kernel $v$ and $n \ge 1$. -/
theorem gippa_norm_extrap_sub_sq_eq (v : H →L[ℝ] H) (x : ℕ → H) (α : ℕ → ℝ) (xStar : H)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖v (gippaExtrap x α n) - v xStar‖ ^ 2 =
      (1 + α n) * ‖v (x n) - v xStar‖ ^ 2 - α n * ‖v (x (n - 1)) - v xStar‖ ^ 2 +
        α n * (1 + α n) * ‖v (x n) - v (x (n - 1))‖ ^ 2 := by
  have hlin : v (gippaExtrap x α n) - v xStar =
      (1 + α n) • (v (x n) - v xStar) + (1 - (1 + α n)) • (v (x (n - 1)) - v xStar) := by
    rw [gippaExtrap_of_one_le x α hn, map_add, map_smul, map_sub,
      show (1 : ℝ) - (1 + α n) = -α n by ring]
    simp only [add_smul, one_smul, neg_smul, smul_sub]
    abel
  have hdiff : (v (x n) - v xStar) - (v (x (n - 1)) - v xStar) = v (x n) - v (x (n - 1)) := by
    abel
  rw [hlin, norm_smul_add_one_sub_smul_sq, hdiff]
  ring

/-- Lower bound on $\|v(y_n) - v(x_{n+1})\|^2$ for a linear kernel $v$ and nonnegative inertial
parameter $\alpha_n \ge 0$ ($n \ge 1$). -/
theorem gippa_norm_sub_extrap_sq_ge (v : H →L[ℝ] H) (x : ℕ → H) {α : ℕ → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hαn : 0 ≤ α n) :
    (1 - α n) * ‖v (x (n + 1)) - v (x n)‖ ^ 2 +
        (α n ^ 2 - α n) * ‖v (x n) - v (x (n - 1))‖ ^ 2 ≤
      ‖v (gippaExtrap x α n) - v (x (n + 1))‖ ^ 2 := by
  let p : H := v (x (n + 1)) - v (x n)
  let q : H := v (x n) - v (x (n - 1))
  have hrew : v (x (n + 1)) - v (gippaExtrap x α n) = p - α n • q := by
    rw [gippaExtrap_of_one_le x α hn, map_add, map_smul, map_sub]
    dsimp only [p, q]
    abel
  have h2pq : 2 * ⟪p, q⟫_ℝ ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    have hnn : 0 ≤ ‖p - q‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hnn
    linarith
  have hmul : 2 * α n * ⟪p, q⟫_ℝ ≤ α n * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left h2pq hαn
    linarith
  rw [norm_sub_rev (v (gippaExtrap x α n)) (v (x (n + 1))), hrew, norm_sub_sq_real p (α n • q),
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

/-- Warped-resolvent squared-distance descent inequality for `GIPPA`: under
`IsMonotoneWarpedKernel F v γ`, for every $x^* \in \mathrm{zer}(F)$ and $n \ge 1$,
$\|v(x_{n+1}) - v(x^*)\|^2 \le \|v(y_n) - v(x^*)\|^2 - \|v(y_n) - v(x_{n+1})\|^2$. -/
theorem gippa_norm_sub_sq_le_extrap_sub {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {x₀ x₁ xStar : H} (hK : IsMonotoneWarpedKernel F v γ) (hxStar : xStar ∈ zeroSet F)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖v (gippaSeq F v γ α x₀ x₁ (n + 1)) - v xStar‖ ^ 2 ≤
      ‖v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) - v xStar‖ ^ 2 -
        ‖v (gippaExtrap (gippaSeq F v γ α x₀ x₁) α n) -
          v (gippaSeq F v γ α x₀ x₁ (n + 1))‖ ^ 2 := by
  let x := gippaSeq F v γ α x₀ x₁
  let y := gippaExtrap x α
  have hu : (γ n)⁻¹ • (v (y n) - v (x (n + 1))) ∈ F (x (n + 1)) :=
    gippa_residual_mem α x₀ x₁ hK hn
  have hx0 : (0 : H) ∈ F xStar := mem_zeroSet_iff.mp hxStar
  have hmono : 0 ≤ ⟪(γ n)⁻¹ • (v (y n) - v (x (n + 1))) - 0, v (x (n + 1)) - v xStar⟫_ℝ :=
    hK.2.1 hu hx0 (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
  rw [sub_zero, real_inner_smul_left] at hmono
  have hinner : 0 ≤ ⟪v (y n) - v (x (n + 1)), v (x (n + 1)) - v xStar⟫_ℝ := by
    have hmul := mul_nonneg (hK.1 n).le hmono
    rwa [← mul_assoc, mul_inv_cancel₀ (hK.1 n).ne', one_mul] at hmul
  have hsplit : v (y n) - v xStar = (v (y n) - v (x (n + 1))) + (v (x (n + 1)) - v xStar) := by
    abel
  have hexp : ‖v (y n) - v xStar‖ ^ 2 =
      ‖v (y n) - v (x (n + 1))‖ ^ 2 +
        2 * ⟪v (y n) - v (x (n + 1)), v (x (n + 1)) - v xStar⟫_ℝ +
        ‖v (x (n + 1)) - v xStar‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  linarith

/-- Second-order inertial difference inequality for `GIPPA`: under `IsMonotoneWarpedKernel F v γ`
and nonnegative inertial parameters $\alpha_k \ge 0$, for every $x^* \in \mathrm{zer}(F)$ and
$n \ge 1$, setting $a_k = \|v(x_k) - v(x^*)\|^2$, one has
$a_{n+1} - a_n - \alpha_n (a_n - a_{n-1}) \le
(\alpha_n - 1) \|v(x_{n+1}) - v(x_n)\|^2 + 2 \alpha_n \|v(x_n) - v(x_{n-1})\|^2$. -/
theorem gippa_norm_sub_sq_step_le {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ}
    {x₀ x₁ xStar : H} (hK : IsMonotoneWarpedKernel F v γ) (hα : ∀ k, 0 ≤ α k)
    (hxStar : xStar ∈ zeroSet F) {n : ℕ} (hn : 1 ≤ n) :
    ‖v (gippaSeq F v γ α x₀ x₁ (n + 1)) - v xStar‖ ^ 2 -
        ‖v (gippaSeq F v γ α x₀ x₁ n) - v xStar‖ ^ 2 -
        α n * (‖v (gippaSeq F v γ α x₀ x₁ n) - v xStar‖ ^ 2 -
          ‖v (gippaSeq F v γ α x₀ x₁ (n - 1)) - v xStar‖ ^ 2) ≤
      (α n - 1) * ‖v (gippaSeq F v γ α x₀ x₁ (n + 1)) - v (gippaSeq F v γ α x₀ x₁ n)‖ ^ 2 +
        2 * α n * ‖v (gippaSeq F v γ α x₀ x₁ n) - v (gippaSeq F v γ α x₀ x₁ (n - 1))‖ ^ 2 := by
  have h1 := gippa_norm_sub_sq_le_extrap_sub (α := α) (x₀ := x₀) (x₁ := x₁) hK hxStar hn
  have h2 := gippa_norm_extrap_sub_sq_eq v (gippaSeq F v γ α x₀ x₁) α xStar hn
  have h3 := gippa_norm_sub_extrap_sq_ge v (gippaSeq F v γ α x₀ x₁) hn (hα n)
  linarith

/-- Discrete Lyapunov energy
$E_m = \|v(x_{m+1}) - v(x^*)\|^2 - \alpha_m \|v(x_m) - v(x^*)\|^2 +
(1 - \alpha_m) \|v(x_{m+1}) - v(x_m)\|^2$ associated with `GIPPA`. -/
def gippaLyapunov (v : H →L[ℝ] H) (x : ℕ → H) (α : ℕ → ℝ) (xStar : H) (m : ℕ) : ℝ :=
  ‖v (x (m + 1)) - v xStar‖ ^ 2 - α m * ‖v (x m) - v xStar‖ ^ 2 +
    (1 - α m) * ‖v (x (m + 1)) - v (x m)‖ ^ 2

/-- Definitional unfolding of `gippaLyapunov`. -/
theorem gippaLyapunov_def (v : H →L[ℝ] H) (x : ℕ → H) (α : ℕ → ℝ) (xStar : H) (m : ℕ) :
    gippaLyapunov v x α xStar m =
      ‖v (x (m + 1)) - v xStar‖ ^ 2 - α m * ‖v (x m) - v xStar‖ ^ 2 +
        (1 - α m) * ‖v (x (m + 1)) - v (x m)‖ ^ 2 :=
  rfl

/-- Coercive lower bound on `gippaLyapunov` when $\alpha_n \in [0, \bar{\alpha}]$:
$(1 - 2 \bar{\alpha}) \|v(x_{m+1}) - v(x^*)\|^2 +
(1 - 3 \bar{\alpha}) \|v(x_{m+1}) - v(x_m)\|^2 \le E_m$. -/
theorem gippaLyapunov_lower_le (v : H →L[ℝ] H) (x : ℕ → H) {α : ℕ → ℝ} {αBar : ℝ}
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (xStar : H) (m : ℕ) :
    (1 - 2 * αBar) * ‖v (x (m + 1)) - v xStar‖ ^ 2 +
        (1 - 3 * αBar) * ‖v (x (m + 1)) - v (x m)‖ ^ 2 ≤
      gippaLyapunov v x α xStar m := by
  let p : H := v (x (m + 1)) - v xStar
  let q : H := v (x (m + 1)) - v (x m)
  have hsub : v (x m) - v xStar = p - q := by dsimp only [p, q]; abel
  have hpq : ‖v (x m) - v xStar‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
    have hnn : 0 ≤ ‖p + q‖ ^ 2 := sq_nonneg _
    rw [hsub, norm_sub_sq_real]
    rw [norm_add_sq_real] at hnn
    linarith
  have hα0 : 0 ≤ α m := (hα_mem m).1
  have hαB : α m ≤ αBar := (hα_mem m).2
  have hmul1 : α m * ‖v (x m) - v xStar‖ ^ 2 ≤ α m * (2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hpq hα0
  have hmul2 : α m * ‖p‖ ^ 2 ≤ αBar * ‖p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hαB (sq_nonneg _)
  have hmul3 : α m * ‖q‖ ^ 2 ≤ αBar * ‖q‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hαB (sq_nonneg _)
  dsimp only [gippaLyapunov, p, q] at *
  linarith

private lemma gippaLyapunov_step_le {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ} {αBar : ℝ}
    {x₀ x₁ xStar : H} (hK : IsMonotoneWarpedKernel F v γ) (hxStar : xStar ∈ zeroSet F)
    (hα_mono : Monotone α) (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) (m : ℕ) :
    gippaLyapunov v (gippaSeq F v γ α x₀ x₁) α xStar (m + 1) +
        (1 - 3 * αBar) *
          ‖v (gippaSeq F v γ α x₀ x₁ (m + 1)) - v (gippaSeq F v γ α x₀ x₁ m)‖ ^ 2 ≤
      gippaLyapunov v (gippaSeq F v γ α x₀ x₁) α xStar m := by
  let x := gippaSeq F v γ α x₀ x₁
  have hstep := gippa_norm_sub_sq_step_le (x₀ := x₀) (x₁ := x₁) hK (fun k ↦ (hα_mem k).1)
    hxStar (n := m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at hstep
  have hmono_a : 0 ≤ (α (m + 1) - α m) * ‖v (x m) - v xStar‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hα_mono (Nat.le_succ m))) (sq_nonneg _)
  have hmono_d : 0 ≤ (α (m + 1) - α m) * ‖v (x (m + 1)) - v (x m)‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hα_mono (Nat.le_succ m))) (sq_nonneg _)
  have hαB_d : (1 - 3 * αBar) * ‖v (x (m + 1)) - v (x m)‖ ^ 2 ≤
      (1 - 3 * α (m + 1)) * ‖v (x (m + 1)) - v (x m)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [(hα_mem (m + 1)).2]) (sq_nonneg _)
  dsimp only [gippaLyapunov, x] at *
  linarith

/-- Boundedness of $(\|v(x_n) - v(x^*)\|^2)_{n \in \mathbb{N}}$ for `GIPPA` when
$\alpha : \mathbb{N} \to \mathbb{R}$ is nondecreasing with $\alpha_n \in [0, \bar{\alpha}]$ and
$\bar{\alpha} \in [0, 1/3)$. -/
theorem gippa_isBounded_norm_sub_sq {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ} {αBar : ℝ}
    {x₀ x₁ xStar : H} (hK : IsMonotoneWarpedKernel F v γ) (hxStar : xStar ∈ zeroSet F)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) :
    Bornology.IsBounded (Set.range fun n ↦ ‖v (gippaSeq F v γ α x₀ x₁ n) - v xStar‖ ^ 2) := by
  let x := gippaSeq F v γ α x₀ x₁
  let E := gippaLyapunov v x α xStar
  have h13 : 0 < 1 - 3 * αBar := by linarith [hαBar.2]
  have h12 : 0 < 1 - 2 * αBar := by linarith [hαBar.2]
  have hE_le : ∀ m, E m ≤ E 0 := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hstep := gippaLyapunov_step_le (x₀ := x₀) (x₁ := x₁) hK hxStar hα_mono hα_mem m
      have hd_nn : 0 ≤ (1 - 3 * αBar) * ‖v (x (m + 1)) - v (x m)‖ ^ 2 :=
        mul_nonneg h13.le (sq_nonneg _)
      linarith
  refine isBounded_iff_forall_norm_le.mpr
    ⟨max (‖v x₀ - v xStar‖ ^ 2) (E 0 / (1 - 2 * αBar)), ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  cases n with
  | zero => exact le_max_left _ _
  | succ m =>
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ h12, mul_comm]
    have hlow := gippaLyapunov_lower_le v x hα_mem xStar m
    have hd_nn : 0 ≤ (1 - 3 * αBar) * ‖v (x (m + 1)) - v (x m)‖ ^ 2 :=
      mul_nonneg h13.le (sq_nonneg _)
    linarith [hE_le m]

/-- Summability of $\sum_{n=0}^\infty \|v(x_{n+1}) - v(x_n)\|^2$ for `GIPPA` when
$\alpha : \mathbb{N} \to \mathbb{R}$ is nondecreasing with $\alpha_n \in [0, \bar{\alpha}]$ and
$\bar{\alpha} \in [0, 1/3)$. -/
theorem gippa_summable_norm_sub_sq {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ} {αBar : ℝ}
    {x₀ x₁ xStar : H} (hK : IsMonotoneWarpedKernel F v γ) (hxStar : xStar ∈ zeroSet F)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) :
    Summable (fun n ↦ ‖v (gippaSeq F v γ α x₀ x₁ (n + 1)) - v (gippaSeq F v γ α x₀ x₁ n)‖ ^ 2) := by
  let x := gippaSeq F v γ α x₀ x₁
  let E := gippaLyapunov v x α xStar
  let d : ℕ → ℝ := fun m ↦ ‖v (x (m + 1)) - v (x m)‖ ^ 2
  have h13 : 0 < 1 - 3 * αBar := by linarith [hαBar.2]
  have h12 : 0 < 1 - 2 * αBar := by linarith [hαBar.2]
  have hE_nn : ∀ m, 0 ≤ E m := fun m ↦ by
    have hlow := gippaLyapunov_lower_le v x hα_mem xStar m
    have ha_nn : 0 ≤ (1 - 2 * αBar) * ‖v (x (m + 1)) - v xStar‖ ^ 2 :=
      mul_nonneg h12.le (sq_nonneg _)
    have hd_nn : 0 ≤ (1 - 3 * αBar) * d m := mul_nonneg h13.le (sq_nonneg _)
    linarith
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := E 0 / (1 - 3 * αBar)) fun N ↦ ?_
  rw [le_div_iff₀ h13, mul_comm, Finset.mul_sum]
  have hstep : ∀ m ∈ Finset.range N, (1 - 3 * αBar) * d m ≤ E m - E (m + 1) := fun m _ ↦ by
    have h := gippaLyapunov_step_le (x₀ := x₀) (x₁ := x₁) hK hxStar hα_mono hα_mem m
    linarith
  calc ∑ m ∈ Finset.range N, (1 - 3 * αBar) * d m
      ≤ ∑ m ∈ Finset.range N, (E m - E (m + 1)) := Finset.sum_le_sum hstep
    _ = E 0 - E N := Finset.sum_range_sub' E N
    _ ≤ E 0 := by linarith [hE_nn N]

/-- Combined boundedness of $(\|v(x_n) - v(x^*)\|^2)$ and summability of
$\sum_{n=0}^\infty \|v(x_{n+1}) - v(x_n)\|^2$ for `GIPPA` when $\alpha$ is nondecreasing in
$[0, \bar{\alpha}]$ with $\bar{\alpha} \in [0, 1/3)$. -/
theorem gippa_isBounded_and_summable_norm_sub_sq {F : H → Set H} {v : H →L[ℝ] H}
    {γ α : ℕ → ℝ} {αBar : ℝ} {x₀ x₁ xStar : H} (hK : IsMonotoneWarpedKernel F v γ)
    (hxStar : xStar ∈ zeroSet F) (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) :
    Bornology.IsBounded (Set.range fun n ↦ ‖v (gippaSeq F v γ α x₀ x₁ n) - v xStar‖ ^ 2) ∧
      Summable
        (fun n ↦ ‖v (gippaSeq F v γ α x₀ x₁ (n + 1)) - v (gippaSeq F v γ α x₀ x₁ n)‖ ^ 2) :=
  ⟨gippa_isBounded_norm_sub_sq hK hxStar hα_mono hαBar hα_mem,
    gippa_summable_norm_sub_sq hK hxStar hα_mono hαBar hα_mem⟩

/-- Under `IsMonotoneWarpedKernel F v γ` and nondecreasing $\alpha_n \in [0, \bar{\alpha}]$ with
$\bar{\alpha} \in [0, 1/3)$, for every $x^* \in \mathrm{zer}(F)$ the warped distance sequence
$(\|v(x_n) - v(x^*)\|)_{n \in \mathbb{N}}$ converges to a finite nonnegative limit. -/
theorem gippa_exists_tendsto_norm_sub {F : H → Set H} {v : H →L[ℝ] H} {γ α : ℕ → ℝ} {αBar : ℝ}
    {x₀ x₁ xStar : H} (hK : IsMonotoneWarpedKernel F v γ) (hxStar : xStar ∈ zeroSet F)
    (hα_mono : Monotone α) (hαBar : αBar ∈ Set.Ico (0 : ℝ) (1 / 3))
    (hα_mem : ∀ n, α n ∈ Set.Icc 0 αBar) :
    ∃ l ≥ 0, Tendsto (fun n ↦ ‖v (gippaSeq F v γ α x₀ x₁ n) - v xStar‖) atTop (𝓝 l) := by
  let x := gippaSeq F v γ α x₀ x₁
  let a : ℕ → ℝ := fun n ↦ ‖v (x n) - v xStar‖ ^ 2
  let d : ℕ → ℝ := fun n ↦ ‖v (x (n + 1)) - v (x n)‖ ^ 2
  let b : ℕ → ℝ := fun k ↦ max (a (k + 1) - a k) 0
  let w : ℕ → ℝ := fun k ↦ 2 * αBar * d k
  have hd_sum : Summable d := gippa_summable_norm_sub_sq hK hxStar hα_mono hαBar hα_mem
  have hb_nn : ∀ k, 0 ≤ b k := fun _ ↦ le_max_right _ _
  have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ mul_nonneg (by linarith [hαBar.1]) (sq_nonneg _)
  have hb_rec : ∀ k, b (k + 1) ≤ αBar * b k + w k := by
    intro k
    have hstep := gippa_norm_sub_sq_step_le (x₀ := x₀) (x₁ := x₁) hK (fun j ↦ (hα_mem j).1)
      hxStar (n := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hstep
    have h1 : α (k + 1) * (a (k + 1) - a k) ≤ αBar * b k := calc
      α (k + 1) * (a (k + 1) - a k) ≤ α (k + 1) * b k :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hα_mem (k + 1)).1
      _ ≤ αBar * b k := mul_le_mul_of_nonneg_right (hα_mem (k + 1)).2 (hb_nn k)
    have h2 : (α (k + 1) - 1) * d (k + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [(hα_mem (k + 1)).2, hαBar.2]) (sq_nonneg _)
    have h3 : 2 * α (k + 1) * d k ≤ w k :=
      mul_le_mul_of_nonneg_right (by linarith [(hα_mem (k + 1)).2]) (sq_nonneg _)
    exact max_le (by linarith) (add_nonneg (mul_nonneg hαBar.1 (hb_nn k)) (hw_nn k))
  have hb_sum : Summable b :=
    summable_of_le_mul_add_summable_of_lt_one (b := b) (w := w) (θSeq := fun _ ↦ αBar)
      hb_nn hw_nn (fun _ ↦ hαBar.1) (fun _ ↦ le_rfl) (by linarith [hαBar.2]) hb_rec
      (hd_sum.mul_left (2 * αBar))
  obtain ⟨la, -, hla⟩ :=
    exists_tendsto_of_nonneg_of_summable_posPart_sub (a := a) (fun _ ↦ sq_nonneg _) hb_sum
  refine ⟨Real.sqrt la, Real.sqrt_nonneg la, ?_⟩
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (a n)) atTop (𝓝 (Real.sqrt la)) :=
    (Real.continuous_sqrt.tendsto la).comp hla
  refine hsqrt.congr fun n ↦ ?_
  exact Real.sqrt_sq (norm_nonneg (v (x n) - v xStar))

end ControlAndBoundedness

/-! ### Non-Inertial GPPA Properties Without Linearity of the Kernel -/

section NonlinearGPPA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- When $\alpha_n = 0$ for all $n$ (`GPPA`), pair monotonicity of $(F, v)$ and well-definedness of
$J_{\gamma_n F}^v$ for $\gamma_n > 0$ yield $\|v(x_n) - v(x_{n+1})\| \to 0$ for an arbitrary (not
necessarily linear) map $v : H \to H$ whenever $\mathrm{zer}(F) \ne \varnothing$. -/
theorem gppa_nonlinear_tendsto_norm_sub_zero {F : H → Set H} {v : H → H} {γ : ℕ → ℝ}
    {x₀ x₁ : H} (hγ : ∀ n, 0 < γ n) (hFv : IsMonotonePair F (ofFun v))
    (hwd : ∀ n, IsWellDefinedWarpedResolvent (opSmul (γ n) F) v) (hS : (zeroSet F).Nonempty) :
    Tendsto (fun n ↦ ‖v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ n) -
      v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ (n + 1))‖) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hS
  let x := gippaSeq F v γ (fun _ ↦ 0) x₀ x₁
  have hx0 : (0 : H) ∈ F xStar := mem_zeroSet_iff.mp hxStar
  have hdesc : ∀ m : ℕ, ‖v (x (m + 1)) - v (x (m + 2))‖ ^ 2 ≤
      ‖v (x (m + 1)) - v xStar‖ ^ 2 - ‖v (x (m + 2)) - v xStar‖ ^ 2 := by
    intro m
    have hmem := (hwd (m + 1)).sub_warpedResolvent_mem (x (m + 1))
    rw [← gippaSeq_zero_alpha_succ_of_one_le F v γ x₀ x₁ (Nat.succ_pos m), mem_opSmul_iff] at hmem
    rcases hmem with ⟨u, hu, heq⟩
    have hu_mem : (γ (m + 1))⁻¹ • (v (x (m + 1)) - v (x (m + 2))) ∈ F (x (m + 2)) := by
      dsimp only [x]
      rwa [← heq, inv_smul_smul₀ (hγ (m + 1)).ne']
    have hmono : 0 ≤ ⟪(γ (m + 1))⁻¹ • (v (x (m + 1)) - v (x (m + 2))) - 0,
        v (x (m + 2)) - v xStar⟫_ℝ :=
      hFv hu_mem hx0 (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
    rw [sub_zero, real_inner_smul_left] at hmono
    have hinner : 0 ≤ ⟪v (x (m + 1)) - v (x (m + 2)), v (x (m + 2)) - v xStar⟫_ℝ := by
      have hmul := mul_nonneg (hγ (m + 1)).le hmono
      rwa [← mul_assoc, mul_inv_cancel₀ (hγ (m + 1)).ne', one_mul] at hmul
    have hsplit : v (x (m + 1)) - v xStar =
        (v (x (m + 1)) - v (x (m + 2))) + (v (x (m + 2)) - v xStar) := by abel
    have hexp : ‖v (x (m + 1)) - v xStar‖ ^ 2 =
        ‖v (x (m + 1)) - v (x (m + 2))‖ ^ 2 +
          2 * ⟪v (x (m + 1)) - v (x (m + 2)), v (x (m + 2)) - v xStar⟫_ℝ +
          ‖v (x (m + 2)) - v xStar‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]
    linarith
  have hsum_shift : Summable (fun m ↦ ‖v (x (m + 1)) - v (x (m + 2))‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖v (x 1) - v xStar‖ ^ 2) fun N ↦ ?_
    calc ∑ m ∈ Finset.range N, ‖v (x (m + 1)) - v (x (m + 2))‖ ^ 2
        ≤ ∑ m ∈ Finset.range N,
            (‖v (x (m + 1)) - v xStar‖ ^ 2 - ‖v (x (m + 2)) - v xStar‖ ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ hdesc m
      _ = ‖v (x 1) - v xStar‖ ^ 2 - ‖v (x (N + 1)) - v xStar‖ ^ 2 :=
          Finset.sum_range_sub' (fun m ↦ ‖v (x (m + 1)) - v xStar‖ ^ 2) N
      _ ≤ ‖v (x 1) - v xStar‖ ^ 2 := by linarith [sq_nonneg ‖v (x (N + 1)) - v xStar‖]
  have hsum : Summable (fun n ↦ ‖v (x n) - v (x (n + 1))‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hsum_shift
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private lemma gppa_nonlinear_residual_tendsto_zero {F : H → Set H} {v : H → H} {γ : ℕ → ℝ}
    {x₀ x₁ : H} (hγ : ∀ n, 0 < γ n) (hFv : IsMonotonePair F (ofFun v))
    (hwd : ∀ n, IsWellDefinedWarpedResolvent (opSmul (γ n) F) v) (hS : (zeroSet F).Nonempty)
    (hγ_inf : 0 < ⨅ n, γ n) :
    Tendsto (fun n ↦ (γ n)⁻¹ • (v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ n) -
        v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ (n + 1)))) atTop (𝓝 0) ∧
      ∀ n ≥ 1, (γ n)⁻¹ • (v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ n) -
        v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ (n + 1))) ∈
          F (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ (n + 1)) := by
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_, fun n hn ↦ ?_⟩
  · have hlim := gppa_nonlinear_tendsto_norm_sub_zero (x₀ := x₀) (x₁ := x₁) hγ hFv hwd hS
    have hub : Tendsto (fun n ↦ (⨅ k, γ k)⁻¹ *
        ‖v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ n) -
          v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ (n + 1))‖) atTop (𝓝 0) := by
      simpa using hlim.const_mul (⨅ k, γ k)⁻¹
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hub
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ n).le)]
    have hle : (⨅ k, γ k) ≤ γ n := ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (hγ k).le⟩ n
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hγ_inf hle) (norm_nonneg _)
  · have hmem := (hwd n).sub_warpedResolvent_mem (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ n)
    rw [← gippaSeq_zero_alpha_succ_of_one_le F v γ x₀ x₁ hn, mem_opSmul_iff] at hmem
    rcases hmem with ⟨u, hu, heq⟩
    rwa [← heq, inv_smul_smul₀ (hγ n).ne']

/-- For non-inertial `GPPA` ($\alpha_n = 0$) with an arbitrary (not necessarily linear) kernel
$v : H \to H$, if $(F, v)$ is a monotone pair, $J_{\gamma_n F}^v$ is well-defined,
$\mathrm{zer}(F)$ is nonempty, $\inf_n \gamma_n > 0$, and $F$ has a strongly-weakly closed graph,
then every sequential weak cluster point of $(x_n)$ belongs to $\mathrm{zer}(F)$. -/
theorem gppa_nonlinear_weakSeqClusterPt_mem_zeroSet {F : H → Set H} {v : H → H} {γ : ℕ → ℝ}
    {x₀ x₁ : H} (hγ : ∀ n, 0 < γ n) (hFv : IsMonotonePair F (ofFun v))
    (hwd : ∀ n, IsWellDefinedWarpedResolvent (opSmul (γ n) F) v) (hS : (zeroSet F).Nonempty)
    (hγ_inf : 0 < ⨅ n, γ n) (hF : HasStronglyWeaklyClosedGraph F) {xStar : H}
    (hx : IsWeakSeqClusterPt (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁) xStar) :
    xStar ∈ zeroSet F := by
  obtain ⟨φ, hφ, hweak⟩ := isWeakSeqClusterPt_iff.mp hx
  obtain ⟨hu_lim, hu_mem⟩ :=
    gppa_nonlinear_residual_tendsto_zero (x₀ := x₀) (x₁ := x₁) hγ hFv hwd hS hγ_inf
  let x := gippaSeq F v γ (fun _ ↦ 0) x₀ x₁
  let u : ℕ → H := fun n ↦ (γ n)⁻¹ • (v (x n) - v (x (n + 1)))
  let ψ : ℕ → ℕ := fun m ↦ φ (m + 2) - 1
  have hφ_ge : ∀ m, m + 2 ≤ φ (m + 2) := fun m ↦ hφ.id_le (m + 2)
  have hψ_mono : StrictMono ψ := fun m₁ m₂ hm ↦ by
    have hlt : φ (m₁ + 2) < φ (m₂ + 2) := hφ (by omega)
    have hge1 := hφ_ge m₁
    dsimp only [ψ]
    omega
  have hψ_mem : ∀ m, u (ψ m) ∈ F (x (φ (m + 2))) := fun m ↦ by
    have hge := hφ_ge m
    have h1 : 1 ≤ ψ m := by dsimp only [ψ]; omega
    have heq : ψ m + 1 = φ (m + 2) := by dsimp only [ψ]; omega
    rw [← heq]
    exact hu_mem (ψ m) h1
  rw [mem_zeroSet_iff]
  exact (hasStronglyWeaklyClosedGraph_iff.mp hF) (fun m ↦ x (φ (m + 2))) (fun m ↦ u (ψ m))
    xStar 0 hψ_mem (hweak.comp (tendsto_add_atTop_nat 2)) (hu_lim.comp hψ_mono.tendsto_atTop)

/-- For non-inertial `GPPA` ($\alpha_n = 0$) with an arbitrary (not necessarily linear) kernel
$v : H \to H$, if $(F, v)$ is a monotone pair, $J_{\gamma_n F}^v$ is well-defined,
$\mathrm{zer}(F)$ is nonempty, $\inf_n \gamma_n > 0$, and $F^{-1}$ is $R$-continuous at $0$, then
$\mathrm{dist}(x_n, \mathrm{zer}(F)) \to 0$ as $n \to \infty$. -/
theorem gppa_nonlinear_tendsto_infDist_zeroSet_zero {F : H → Set H} {v : H → H} {γ : ℕ → ℝ}
    {x₀ x₁ : H} (hγ : ∀ n, 0 < γ n) (hFv : IsMonotonePair F (ofFun v))
    (hwd : ∀ n, IsWellDefinedWarpedResolvent (opSmul (γ n) F) v) (hS : (zeroSet F).Nonempty)
    (hγ_inf : 0 < ⨅ n, γ n) (hFinv : IsRContinuousAt (opInv F) 0) :
    Tendsto
      (fun n ↦ Metric.infDist (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ n) (zeroSet F)) atTop (𝓝 0) := by
  have hop0 : opInv F 0 = zeroSet F := by
    ext z
    rw [mem_opInv_iff, mem_zeroSet_iff]
  obtain ⟨hu_lim, hu_mem⟩ :=
    gppa_nonlinear_residual_tendsto_zero (x₀ := x₀) (x₁ := x₁) hγ hFv hwd hS hγ_inf
  have hev : ∀ᶠ n in atTop, gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ (n + 1) ∈ opInv F
      ((γ n)⁻¹ • (v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ n) -
        v (gippaSeq F v γ (fun _ ↦ 0) x₀ x₁ (n + 1)))) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ mem_opInv_iff.mpr (hu_mem n hn)⟩
  have hshift := hFinv.tendsto_infDist_zero_of_mem (hop0.symm ▸ hS) hev hu_lim
  rw [hop0] at hshift
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

end NonlinearGPPA

end Papers.arxiv_2601_12738
