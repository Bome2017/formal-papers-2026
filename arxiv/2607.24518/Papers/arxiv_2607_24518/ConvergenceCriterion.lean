module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import PaperLib.Optimization.Complementarity.Basic
public import Papers.arxiv_2607_24518.AlgorithmFamilies

/-!
# SymNMF First-Order KKT Optimality, Projected Gradient, and Unified Stopping Rule

This module formalizes the first-order Karush–Kuhn–Tucker (KKT) stationarity conditions, their
necessity at local minimizers over the non-negative orthant, the nonlinear complementarity and
projected-gradient fixed-point bridges, the projected gradient operator and its parameter-space
distortion under softplus (`LogSpace`), and the three-criterion unified convergence predicate from
Section 4.1 of Lavinia Ghita, Dhruv Desai, Jake Goldberg, and Roman Yokunda Enzmann, *"Low-Rank
Dependence Decomposition via Accelerated Symmetric Non-negative Matrix Factorization"*
(`arXiv:2607.24518v1`), under standard Lean axioms.

## Main declarations

* `IsSymnmfKKT`, `isSymnmfKKT_iff_isNCPSolution`, `isSymnmfKKT_iff_pgdStep_eq_self`,
  `isSymnmfKKT_of_isLocalMinOn`, `isSymnmfKKT_of_isMinOn`: KKT stationarity, complementarity
  equivalence (`Complementarity.IsNCPSolution`), projected-gradient fixed-point equivalence, and
  first-order necessity on $\{X \ge 0\}$.
* `projGrad`, `projGrad_eq_zero_iff_isSymnmfKKT`, `norm_projGrad_eq_zero_iff_isSymnmfKKT`,
  `projGrad_softplusMatrix`, `norm_logspaceGrad_lt_norm_projGrad`: Lin's projected gradient, exact
  KKT vanishing characterization, interior identity on `softplusMatrix Θ`, and strict norm
  shrinkage of `logspaceGrad` whenever $\nabla_H f(\mathrm{softplus}(\Theta)) \ne 0$.
* `normReconError`, `perElementKKTResidual`, `scaledKKTThreshold`, `stagnationRatio`,
  `SymnmfConverged`: the unified three-gate stopping rule, $H = 0$ anti-degeneracy
  (`not_symnmfConverged_zero`), exact factorization convergence
  (`symnmfConverged_of_exact_factorization`), and `Fin 2` witnesses showing each criterion alone is
  insufficient.

## Source correspondence

* Section 4.1 (`\label{snmf:convergence}`, `\label{eq:kkt}`, lines 446–452): `IsSymnmfKKT`,
  `isSymnmfKKT_iff_isNCPSolution`, `isSymnmfKKT_iff_pgdStep_eq_self`,
  `isSymnmfKKT_of_isLocalMinOn`, `isSymnmfKKT_of_isMinOn`.
* Section 4.1 (`\label{eq:proj_grad}`, lines 453–460, 497–500): `projGrad`,
  `projGrad_apply_eq_zero_iff`, `projGrad_eq_zero_iff_isSymnmfKKT`,
  `norm_projGrad_eq_zero_iff_isSymnmfKKT`, `projGrad_eq_symnmfGrad_of_isStrictlyPositive`,
  `projGrad_softplusMatrix`, `norm_logspaceGrad_le_norm_projGrad`,
  `norm_logspaceGrad_lt_norm_projGrad`.
* Section 4.1 (`\label{eq:loss_gate}`–`\label{eq:conv_and}`, lines 462–496): `normReconError`,
  `perElementKKTResidual`, `scaledKKTThreshold`, `stagnationRatio`, `SymnmfConverged`,
  `isSymnmfKKT_zero`, `normReconError_zero`, `not_symnmfConverged_zero`,
  `symnmfConverged_of_exact_factorization`,
  `exists_kkt_and_stagnation_not_loss_gate_fin_two`,
  `exists_loss_gate_and_stagnation_not_kkt_fin_two`,
  `exists_loss_gate_and_kkt_not_stagnation_fin_two`.
-/

public section

namespace Papers.arxiv_2607_24518

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ## 1. First-Order KKT Stationarity, Necessity, and Complementarity Bridge -/

/-- First-order Karush–Kuhn–Tucker (KKT) stationarity conditions for $\min_{H \ge 0} f(H)$:
$\nabla_H f(H) \ge 0$, $H_{ij}[\nabla_H f(H)]_{ij} = 0$ for all $(i, j)$, and $H \ge 0$. -/
def IsSymnmfKKT {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : Prop :=
  (symnmfGrad S H).IsEntrywiseNonneg ∧ (∀ i j, H i j * symnmfGrad S H i j = 0) ∧
    H.IsEntrywiseNonneg
theorem isSymnmfKKT_def {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : IsSymnmfKKT S H =
      ((symnmfGrad S H).IsEntrywiseNonneg ∧ (∀ i j, H i j * symnmfGrad S H i j = 0) ∧
        H.IsEntrywiseNonneg) :=
  by rfl
@[simp, grind =] theorem isSymnmfKKT_iff {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : IsSymnmfKKT S H ↔
      (symnmfGrad S H).IsEntrywiseNonneg ∧ (∀ i j, H i j * symnmfGrad S H i j = 0) ∧
        H.IsEntrywiseNonneg :=
  by rfl

/-- Exact equivalence between `IsSymnmfKKT S H` and the canonical nonlinear complementarity problem
`Complementarity.IsNCPSolution` indexed over $n \times k$. -/
theorem isSymnmfKKT_iff_isNCPSolution {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) :
    IsSymnmfKKT S H ↔ Complementarity.IsNCPSolution
      (fun (x : n × k → ℝ) (p : n × k) ↦ symnmfGrad S (Matrix.of fun i j ↦ x (i, j)) p.1 p.2)
      (fun p ↦ H p.1 p.2) := by
  have hof : (Matrix.of fun i j ↦ H i j) = H := by ext i j; rfl
  rw [isSymnmfKKT_iff, Complementarity.isNCPSolution_iff, Matrix.isEntrywiseNonneg_iff,
    Matrix.isEntrywiseNonneg_iff, Prod.forall, Prod.forall, Prod.forall]
  simp only [hof]
  exact ⟨fun ⟨hg, hc, hH⟩ ↦ ⟨hH, hg, hc⟩, fun ⟨hH, hg, hc⟩ ↦ ⟨hg, hc, hH⟩⟩

/-- For any positive step size $\eta > 0$, $H$ satisfies the KKT conditions if and only if it is a
fixed point of Projected Gradient Descent (`pgdStep S H η = H`). -/
theorem isSymnmfKKT_iff_pgdStep_eq_self {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) {η : ℝ} (hη : 0 < η) :
    IsSymnmfKKT S H ↔ pgdStep S H η = H := by
  have hof : (Matrix.of fun i j ↦ H i j) = H := by ext i j; rfl
  rw [isSymnmfKKT_iff_isNCPSolution, Complementarity.isNCPSolution_iff_max_smul_eq hη,
    Prod.forall, ← Matrix.ext_iff]
  simp only [hof, pgdStep_apply]

/-- **First-order KKT necessity for SymNMF**: if $S$ is symmetric, $H \ge 0$, and $H$ is a local
minimizer of `symnmfLoss S` on the non-negative orthant $\{X \mid X \ge 0\}$, then `IsSymnmfKKT S H`
holds. -/
theorem isSymnmfKKT_of_isLocalMinOn {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} (hS : S.IsSymm) {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg)
    (hmin : IsLocalMinOn (symnmfLoss S) {X : Matrix n k ℝ | X.IsEntrywiseNonneg} H) :
    IsSymnmfKKT S H := by
  classical
  rw [isSymnmfKKT_iff, Matrix.isEntrywiseNonneg_iff]
  have hcoord : ∀ (i : n) (j : k),
      0 ≤ symnmfGrad S H i j ∧ H i j * symnmfGrad S H i j = 0 := fun i j ↦ by
    let γ : ℝ → Matrix n k ℝ := fun t ↦ H + t • Matrix.single i j 1
    have hγ0 : γ 0 = H := by simp [γ]
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦
      (((hasDerivAt_id t).smul_const (Matrix.single i j (1 : ℝ))).const_add H).continuousAt
    let g : ℝ → ℝ := symnmfLoss S ∘ γ
    have hg_deriv : HasDerivAt g (symnmfGrad S H i j) 0 := hasDerivAt_symnmfLoss_coord hS H i j
    have hsub_Ici :
        Set.Ici (0 : ℝ) ⊆ γ ⁻¹' {X : Matrix n k ℝ | X.IsEntrywiseNonneg} := fun t ht ↦ by
      change (H + t • Matrix.single i j 1).IsEntrywiseNonneg
      refine hH.add ((Matrix.isEntrywiseNonneg_iff.mpr fun i' j' ↦ ?_).smul ht)
      rw [Matrix.single_apply]
      split_ifs <;> norm_num
    have hmin_g : IsLocalMinOn g (Set.Ici (0 : ℝ)) 0 := by
      have hmin' :
          IsLocalMinOn (symnmfLoss S) {X : Matrix n k ℝ | X.IsEntrywiseNonneg} (γ 0) :=
        hγ0.symm ▸ hmin
      exact hmin'.comp_continuousOn hsub_Ici hγ_cont.continuousOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    have h1_cone : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
      rw [one_mem_posTangentConeAt_iff_frequently]
      exact (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ le_of_lt hx).frequently
    have hgrad_nn : 0 ≤ symnmfGrad S H i j := by
      have hfd := hmin_g.hasFDerivWithinAt_nonneg
        (hasDerivAt_iff_hasFDerivAt.mp hg_deriv).hasFDerivWithinAt h1_cone
      simpa using hfd
    refine ⟨hgrad_nn, ?_⟩
    rcases lt_or_eq_of_le (Matrix.isEntrywiseNonneg_iff.mp hH i j) with hpos | hzero
    · have hsub_ball : Metric.ball (0 : ℝ) (H i j) ⊆
          γ ⁻¹' {X : Matrix n k ℝ | X.IsEntrywiseNonneg} := fun t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        change (H + t • Matrix.single i j 1).IsEntrywiseNonneg
        rw [Matrix.isEntrywiseNonneg_iff]
        intro i' j'
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        by_cases hij : i = i' ∧ j = j'
        · rcases hij with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, mul_one]
          linarith [(abs_lt.mp ht).1]
        · simp only [hij, ↓reduceIte, mul_zero, add_zero]
          exact Matrix.isEntrywiseNonneg_iff.mp hH i' j'
      have hmin_ball : IsLocalMinOn g (Metric.ball (0 : ℝ) (H i j)) 0 := by
        have hmin' :
            IsLocalMinOn (symnmfLoss S) {X : Matrix n k ℝ | X.IsEntrywiseNonneg} (γ 0) :=
          hγ0.symm ▸ hmin
        exact hmin'.comp_continuousOn hsub_ball hγ_cont.continuousOn
          (Metric.mem_ball_self hpos)
      have hloc : IsLocalMin g 0 := hmin_ball.isLocalMin (Metric.ball_mem_nhds 0 hpos)
      rw [hloc.hasDerivAt_eq_zero hg_deriv, mul_zero]
    · rw [← hzero, zero_mul]
  exact ⟨fun i j ↦ (hcoord i j).1, fun i j ↦ (hcoord i j).2, hH⟩

/-- Every global minimizer of `symnmfLoss S` over $\{X \mid X \ge 0\}$ (with symmetric $S$)
satisfies `IsSymnmfKKT S H`. -/
theorem isSymnmfKKT_of_isMinOn {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} (hS : S.IsSymm) {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg)
    (hmin : IsMinOn (symnmfLoss S) {X : Matrix n k ℝ | X.IsEntrywiseNonneg} H) :
    IsSymnmfKKT S H := by
  exact isSymnmfKKT_of_isLocalMinOn hS hH hmin.isLocalMinOn

/-! ## 2. Projected Gradient and LogSpace Parameter-Space Distortion -/

/-- Lin's projected gradient operator $\nabla_{\mathrm{proj}} f(H)$, retaining full gradient entries
on the positive interior ($H_{ij} > 0$) and $\min(0, [\nabla_H f(H)]_{ij})$ otherwise. -/
noncomputable def projGrad {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : Matrix n k ℝ :=
  Matrix.of fun i j ↦ if 0 < H i j then symnmfGrad S H i j else min 0 (symnmfGrad S H i j)
theorem projGrad_def {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : projGrad S H = Matrix.of fun i j ↦
      if 0 < H i j then symnmfGrad S H i j else min 0 (symnmfGrad S H i j) := by rfl
@[simp, grind =] theorem projGrad_apply {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (i : n) (j : k) : projGrad S H i j =
      if 0 < H i j then symnmfGrad S H i j else min 0 (symnmfGrad S H i j) := by rfl

/-- Entrywise vanishing characterization of `projGrad` on a coordinate $H_{ij} \ge 0$. -/
theorem projGrad_apply_eq_zero_iff {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) {H : Matrix n k ℝ} {i : n} {j : k} (hH : 0 ≤ H i j) :
    projGrad S H i j = 0 ↔ 0 ≤ symnmfGrad S H i j ∧ H i j * symnmfGrad S H i j = 0 := by
  rw [projGrad_apply]
  split_ifs with hpos
  · refine ⟨fun hg ↦ ⟨by linarith, by rw [hg, mul_zero]⟩, fun ⟨_, hc⟩ ↦ ?_⟩
    exact (mul_eq_zero.mp hc).resolve_left (ne_of_gt hpos)
  · have hzero : H i j = 0 := le_antisymm (not_lt.mp hpos) hH
    rw [hzero, zero_mul]
    refine ⟨fun hmin ↦ ⟨?_, rfl⟩, fun ⟨hg, _⟩ ↦ min_eq_left hg⟩
    by_contra hlt
    push Not at hlt
    have := min_eq_right (le_of_lt hlt)
    linarith

/-- For $H \ge 0$, the projected gradient matrix vanishes if and only if `IsSymnmfKKT S H` holds. -/
theorem projGrad_eq_zero_iff_isSymnmfKKT {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg) :
    projGrad S H = 0 ↔ IsSymnmfKKT S H := by
  rw [isSymnmfKKT_iff, Matrix.isEntrywiseNonneg_iff, ← Matrix.ext_iff]
  refine ⟨fun h0 ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_, hH⟩, fun ⟨hg, hc, _⟩ i j ↦ ?_⟩
  · exact ((projGrad_apply_eq_zero_iff S
      (Matrix.isEntrywiseNonneg_iff.mp hH i j)).mp (h0 i j)).1
  · exact ((projGrad_apply_eq_zero_iff S
      (Matrix.isEntrywiseNonneg_iff.mp hH i j)).mp (h0 i j)).2
  · exact (projGrad_apply_eq_zero_iff S (Matrix.isEntrywiseNonneg_iff.mp hH i j)).mpr
      ⟨hg i j, hc i j⟩

/-- For $H \ge 0$, $\|\nabla_{\mathrm{proj}} f(H)\|_F = 0$ iff `IsSymnmfKKT S H` holds. -/
theorem norm_projGrad_eq_zero_iff_isSymnmfKKT {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg) :
    ‖projGrad S H‖ = 0 ↔ IsSymnmfKKT S H := by
  exact norm_eq_zero.trans (projGrad_eq_zero_iff_isSymnmfKKT hH)

/-- On the strictly positive interior ($H > 0$), `projGrad` coincides with `symnmfGrad`. -/
theorem projGrad_eq_symnmfGrad_of_isStrictlyPositive {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) {H : Matrix n k ℝ} (hH : H.IsStrictlyPositive) :
    projGrad S H = symnmfGrad S H := by
  ext i j
  simp [projGrad_apply, Matrix.isStrictlyPositive_iff.mp hH i j]

/-- Under the softplus reparameterization $H = \mathrm{softplus}(\Theta) > 0$, no boundary masking
occurs: `projGrad S (softplusMatrix Θ) = symnmfGrad S (softplusMatrix Θ)`. -/
@[simp, grind =] theorem projGrad_softplusMatrix {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (Θ : Matrix n k ℝ) :
    projGrad S (softplusMatrix Θ) = symnmfGrad S (softplusMatrix Θ) := by
  exact projGrad_eq_symnmfGrad_of_isStrictlyPositive S (isStrictlyPositive_softplusMatrix Θ)

/-- The $\Theta$-space gradient norm is always bounded above by the $H$-space projected gradient
norm on `softplusMatrix Θ`. -/
theorem norm_logspaceGrad_le_norm_projGrad {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (Θ : Matrix n k ℝ) :
    ‖logspaceGrad S Θ‖ ≤ ‖projGrad S (softplusMatrix Θ)‖ := by
  rw [projGrad_softplusMatrix]
  have hsq : ‖logspaceGrad S Θ‖ ^ 2 ≤ ‖symnmfGrad S (softplusMatrix Θ)‖ ^ 2 := by
    rw [frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [logspaceGrad_apply, mul_pow]
    have hsig0 := le_of_lt (Real.sigmoid_pos (Θ i j))
    have hsig1 := le_of_lt (Real.sigmoid_lt_one (Θ i j))
    have hsq1 : (Real.sigmoid (Θ i j)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (symnmfGrad S (softplusMatrix Θ) i j)]
  nlinarith [norm_nonneg (logspaceGrad S Θ), norm_nonneg (symnmfGrad S (softplusMatrix Θ))]

/-- Strict norm distortion of the $\Theta$-space gradient: whenever
$\nabla_H f(\mathrm{softplus}(\Theta)) \ne 0$, multiplication by $\sigma(\Theta_{ij}) \in (0, 1)$
strictly shrinks the Frobenius norm compared to the $H$-space projected gradient. -/
theorem norm_logspaceGrad_lt_norm_projGrad {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {Θ : Matrix n k ℝ} (hg : symnmfGrad S (softplusMatrix Θ) ≠ 0) :
    ‖logspaceGrad S Θ‖ < ‖projGrad S (softplusMatrix Θ)‖ := by
  rw [projGrad_softplusMatrix]
  have hex : ∃ i j, symnmfGrad S (softplusMatrix Θ) i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hg (Matrix.ext fun i j ↦ hall i j)
  rcases hex with ⟨i₀, j₀, hij₀⟩
  have hsq : ‖logspaceGrad S Θ‖ ^ 2 < ‖symnmfGrad S (softplusMatrix Θ)‖ ^ 2 := by
    rw [frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq]
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [logspaceGrad_apply, mul_pow]
      have hsig0 := le_of_lt (Real.sigmoid_pos (Θ i j))
      have hsig1 := le_of_lt (Real.sigmoid_lt_one (Θ i j))
      have hsq1 : (Real.sigmoid (Θ i j)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (symnmfGrad S (softplusMatrix Θ) i j)]
    · refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · rw [logspaceGrad_apply, mul_pow]
        have hsig0 := le_of_lt (Real.sigmoid_pos (Θ i₀ j))
        have hsig1 := le_of_lt (Real.sigmoid_lt_one (Θ i₀ j))
        have hsq1 : (Real.sigmoid (Θ i₀ j)) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (symnmfGrad S (softplusMatrix Θ) i₀ j)]
      · rw [logspaceGrad_apply, mul_pow]
        have hsig0 := Real.sigmoid_pos (Θ i₀ j₀)
        have hsig1 := Real.sigmoid_lt_one (Θ i₀ j₀)
        have hsq_lt1 : (Real.sigmoid (Θ i₀ j₀)) ^ 2 < 1 := by nlinarith
        exact (mul_lt_iff_lt_one_right (sq_pos_of_ne_zero hij₀)).mpr hsq_lt1
  nlinarith [norm_nonneg (logspaceGrad S Θ), norm_nonneg (symnmfGrad S (softplusMatrix Θ))]

/-! ## 3. Three-Criterion Stopping Rule, Zero Anti-Degeneracy, and Independence Witnesses -/

/-- Normalized squared reconstruction error $E_t = \|S - H H^\top\|_F^2 / \|S\|_F^2$. -/
noncomputable def normReconError {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : ℝ := symnmfLoss S H / ‖S‖ ^ 2
theorem normReconError_def {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : normReconError S H = symnmfLoss S H / ‖S‖ ^ 2 := by rfl

/-- Normalized reconstruction error is always non-negative. -/
theorem normReconError_nonneg {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : 0 ≤ normReconError S H := by
  rw [normReconError_def]
  exact div_nonneg (symnmfLoss_nonneg S H) (sq_nonneg ‖S‖)

/-- Entry-normalized projected-gradient KKT residual $\|\nabla_{\mathrm{proj}} f(H)\|_F / (n k)$. -/
noncomputable def perElementKKTResidual {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : ℝ :=
  ‖projGrad S H‖ / ((Fintype.card n : ℝ) * (Fintype.card k : ℝ))
theorem perElementKKTResidual_def {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) :
    perElementKKTResidual S H = ‖projGrad S H‖ / ((Fintype.card n : ℝ) * (Fintype.card k : ℝ)) :=
  by rfl

/-- The entry-normalized KKT residual is always non-negative. -/
theorem perElementKKTResidual_nonneg {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) : 0 ≤ perElementKKTResidual S H := by
  rw [perElementKKTResidual_def]
  exact div_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Over non-empty index types, `perElementKKTResidual S H = 0` for $H \ge 0$ if and only if
`IsSymnmfKKT S H` holds. -/
theorem perElementKKTResidual_eq_zero_iff_isSymnmfKKT {n k : Type*} [Fintype n] [Fintype k]
    [Nonempty n] [Nonempty k] {S : Matrix n n ℝ} {H : Matrix n k ℝ}
    (hH : H.IsEntrywiseNonneg) :
    perElementKKTResidual S H = 0 ↔ IsSymnmfKKT S H := by
  have hcard : ((Fintype.card n : ℝ) * (Fintype.card k : ℝ)) ≠ 0 :=
    ne_of_gt (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))
  rw [perElementKKTResidual_def, div_eq_zero_iff, or_iff_left hcard]
  exact norm_projGrad_eq_zero_iff_isSymnmfKKT hH

/-- Small-scale relaxed KKT threshold $\tau_g(n) = \tau_g^\infty \max(1, n_{\mathrm{ref}}/n)$. -/
noncomputable def scaledKKTThreshold (τ_inf : ℝ) (n_ref n : ℕ) : ℝ :=
  τ_inf * max 1 ((n_ref : ℝ) / (n : ℝ))
theorem scaledKKTThreshold_def (τ_inf : ℝ) (n_ref n : ℕ) :
    scaledKKTThreshold τ_inf n_ref n = τ_inf * max 1 ((n_ref : ℝ) / (n : ℝ)) := by rfl

/-- At $n = 100$ with $\tau_g^\infty = 10^{-4}$ and $n_{\mathrm{ref}} = 10^4$,
$\tau_g(100) = 10^{-2}$. -/
theorem scaledKKTThreshold_hundred :
    scaledKKTThreshold ((10 : ℝ) ^ (-4 : ℤ)) 10000 100 = (10 : ℝ) ^ (-2 : ℤ) := by
  rw [scaledKKTThreshold_def]; norm_num

/-- At $n = 1000$ with $\tau_g^\infty = 10^{-4}$ and $n_{\mathrm{ref}} = 10^4$,
$\tau_g(1000) = 10^{-3}$. -/
theorem scaledKKTThreshold_thousand :
    scaledKKTThreshold ((10 : ℝ) ^ (-4 : ℤ)) 10000 1000 = (10 : ℝ) ^ (-3 : ℤ) := by
  rw [scaledKKTThreshold_def]; norm_num

/-- For $n \ge n_{\mathrm{ref}}$ with $n \ge 1$, the scaled KKT threshold equals $\tau_g^\infty$. -/
theorem scaledKKTThreshold_eq_of_ge (τ_inf : ℝ) {n_ref n : ℕ} (hn : 1 ≤ n) (href : n_ref ≤ n) :
    scaledKKTThreshold τ_inf n_ref n = τ_inf := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [scaledKKTThreshold_def, max_eq_left ((div_le_one hn_pos).mpr (Nat.cast_le.mpr href)), mul_one]

/-- For $n \ge 10^4$, the benchmark scaled KKT threshold equals $10^{-4}$. -/
theorem scaledKKTThreshold_of_ge_ten_thousand {n : ℕ} (hn : 10000 ≤ n) :
    scaledKKTThreshold ((10 : ℝ) ^ (-4 : ℤ)) 10000 n = (10 : ℝ) ^ (-4 : ℤ) := by
  exact scaledKKTThreshold_eq_of_ge _ (by omega) hn

/-- Initial-error-normalized stagnation ratio $(E_{t-\delta} - E_t) / E_0$. -/
noncomputable def stagnationRatio (E_prev E_curr E_init : ℝ) : ℝ := (E_prev - E_curr) / E_init
theorem stagnationRatio_def (E_prev E_curr E_init : ℝ) :
    stagnationRatio E_prev E_curr E_init = (E_prev - E_curr) / E_init := by rfl

/-- Unified three-gate SymNMF convergence predicate requiring simultaneous loss gate, per-element
KKT stationarity, and objective stagnation. -/
def SymnmfConverged {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (E_prev E_init τ_E τ_g τ : ℝ) : Prop :=
  normReconError S H < τ_E ∧ perElementKKTResidual S H < τ_g ∧
    stagnationRatio E_prev (normReconError S H) E_init < τ
theorem symnmfConverged_def {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (E_prev E_init τ_E τ_g τ : ℝ) :
    SymnmfConverged S H E_prev E_init τ_E τ_g τ =
      (normReconError S H < τ_E ∧ perElementKKTResidual S H < τ_g ∧
        stagnationRatio E_prev (normReconError S H) E_init < τ) := by rfl
@[simp, grind =] theorem symnmfConverged_iff {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (E_prev E_init τ_E τ_g τ : ℝ) :
    SymnmfConverged S H E_prev E_init τ_E τ_g τ ↔
      normReconError S H < τ_E ∧ perElementKKTResidual S H < τ_g ∧
        stagnationRatio E_prev (normReconError S H) E_init < τ := by rfl

/-- The zero factor $H = 0$ is always an exact KKT stationary point of `symnmfLoss`. -/
theorem isSymnmfKKT_zero {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ) :
    IsSymnmfKKT S (0 : Matrix n k ℝ) := by
  rw [isSymnmfKKT_iff, symnmfGrad_zero_right]
  exact ⟨Matrix.isEntrywiseNonneg_zero, fun _ _ ↦ by simp, Matrix.isEntrywiseNonneg_zero⟩

/-- The projected gradient vanishes identically at $H = 0$. -/
@[simp, grind =] theorem projGrad_zero {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ) :
    projGrad S (0 : Matrix n k ℝ) = 0 := by
  exact (projGrad_eq_zero_iff_isSymnmfKKT Matrix.isEntrywiseNonneg_zero).mpr
    (isSymnmfKKT_zero S)

/-- The per-element KKT residual vanishes identically at $H = 0$. -/
@[simp, grind =] theorem perElementKKTResidual_zero {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) : perElementKKTResidual S (0 : Matrix n k ℝ) = 0 := by
  simp [perElementKKTResidual_def]

/-- For any nonzero matrix $S \ne 0$, the zero factor $H = 0$ has normalized reconstruction error
$E_t = 1$. -/
theorem normReconError_zero {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} (hS : S ≠ 0) : normReconError S (0 : Matrix n k ℝ) = 1 := by
  rw [normReconError_def, symnmfLoss_zero_right]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hS))

/-- Anti-degeneracy of the loss gate: for $S \ne 0$ and $\tau_E \le 1$ (e.g. $\tau_E = 0.1$), the
trivial KKT point $H = 0$ never satisfies `SymnmfConverged`. -/
theorem not_symnmfConverged_zero {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} (hS : S ≠ 0) {τ_E : ℝ} (hτE : τ_E ≤ 1)
    (E_prev E_init τ_g τ : ℝ) : ¬ SymnmfConverged S (0 : Matrix n k ℝ) E_prev E_init τ_E τ_g τ := by
  rw [symnmfConverged_iff, normReconError_zero hS]
  rintro ⟨hlt, _, _⟩
  linarith

/-- Any exact factorization $S = H H^\top$ has zero gradient $\nabla_H f(H) = 0$. -/
theorem symnmfGrad_of_exact_factorization {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {H : Matrix n k ℝ} (hfac : S = H * Hᵀ) : symnmfGrad S H = 0 := by
  rw [symnmfGrad_assoc, hfac, sub_self, smul_zero]

/-- Any non-negative exact factorization $S = H H^\top$ ($H \ge 0$) is a KKT stationary point. -/
theorem isSymnmfKKT_of_exact_factorization {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {H : Matrix n k ℝ} (hfac : S = H * Hᵀ) (hH : H.IsEntrywiseNonneg) :
    IsSymnmfKKT S H := by
  rw [isSymnmfKKT_iff, symnmfGrad_of_exact_factorization hfac]
  exact ⟨Matrix.isEntrywiseNonneg_zero, fun _ _ ↦ by simp, hH⟩

/-- Any exact factorization $S = H H^\top$ has zero normalized reconstruction error. -/
theorem normReconError_of_exact_factorization {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {H : Matrix n k ℝ} (hfac : S = H * Hᵀ) : normReconError S H = 0 := by
  rw [normReconError_def, (symnmfLoss_eq_zero_iff S H).mpr hfac, zero_div]

/-- Any non-negative exact factorization $S = H H^\top$ ($H \ge 0$) has zero per-element KKT
residual. -/
theorem perElementKKTResidual_of_exact_factorization {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {H : Matrix n k ℝ} (hfac : S = H * Hᵀ) (hH : H.IsEntrywiseNonneg) :
    perElementKKTResidual S H = 0 := by
  rw [perElementKKTResidual_def,
    (norm_projGrad_eq_zero_iff_isSymnmfKKT hH).mpr (isSymnmfKKT_of_exact_factorization hfac hH),
    zero_div]

/-- Any non-negative exact factorization $S = H H^\top$ of a nonzero matrix $S \ne 0$ satisfies all
three stopping gates whenever $E_{t-\delta} \le 0$, $E_0 > 0$, and $\tau_E, \tau_g, \tau > 0$
(with strictly positive denominators $\|S\|_F^2 > 0$, $n k > 0$, and $E_0 > 0$). -/
theorem symnmfConverged_of_exact_factorization {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {H : Matrix n k ℝ} (hfac : S = H * Hᵀ) (hH : H.IsEntrywiseNonneg)
    (hS : S ≠ 0) {E_prev E_init τ_E τ_g τ : ℝ} (hprev : E_prev ≤ 0) (hinit : 0 < E_init)
    (hτE : 0 < τ_E) (hτg : 0 < τ_g) (hτ : 0 < τ) :
    SymnmfConverged S H E_prev E_init τ_E τ_g τ := by
  have hn : Nonempty n := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    exact hS (Matrix.ext fun i ↦ isEmptyElim i)
  have hk : Nonempty k := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    refine hS (hfac.trans (Matrix.ext fun i j ↦ ?_))
    simp [Matrix.mul_apply]
  have hSpos : 0 < ‖S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hS)
  have hcard : 0 < (Fintype.card n : ℝ) * (Fintype.card k : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [symnmfConverged_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [normReconError_def, div_lt_iff₀ hSpos, (symnmfLoss_eq_zero_iff S H).mpr hfac]
    exact mul_pos hτE hSpos
  · rw [perElementKKTResidual_def, div_lt_iff₀ hcard,
      (norm_projGrad_eq_zero_iff_isSymnmfKKT hH).mpr (isSymnmfKKT_of_exact_factorization hfac hH)]
    exact mul_pos hτg hcard
  · rw [normReconError_of_exact_factorization hfac, stagnationRatio_def, sub_zero,
      div_lt_iff₀ hinit]
    exact lt_of_le_of_lt hprev (mul_pos hτ hinit)

/-- Concrete `Fin 2` witness under the paper's thresholds ($\tau_E = 0.1$, $\tau_g = 10^{-4}$,
$\tau = 10^{-5}$) where KKT stationarity and objective stagnation hold, yet the loss gate fails. -/
theorem exists_kkt_and_stagnation_not_loss_gate_fin_two :
    ∃ (S H : Matrix (Fin 2) (Fin 2) ℝ) (E_prev E_init : ℝ),
      S.IsSymm ∧ S ≠ 0 ∧ H.IsEntrywiseNonneg ∧ 0 < E_init ∧
        perElementKKTResidual S H < (1 / 10000 : ℝ) ∧
        stagnationRatio E_prev (normReconError S H) E_init < (1 / 100000 : ℝ) ∧
        ¬ normReconError S H < (1 / 10 : ℝ) := by
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), 0, 1, 1, Matrix.isSymm_one, ?_,
    Matrix.isEntrywiseNonneg_zero, one_pos, ?_, ?_, ?_⟩
  · intro h10
    have := congrFun (congrFun h10 0) 0
    norm_num at this
  · rw [perElementKKTResidual_zero]; norm_num
  · have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h10 ↦ by
      have := congrFun (congrFun h10 0) 0; norm_num at this
    rw [normReconError_zero hS, stagnationRatio_def]; norm_num
  · have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h10 ↦ by
      have := congrFun (congrFun h10 0) 0; norm_num at this
    rw [normReconError_zero hS]; norm_num

/-- Concrete `Fin 2` witness under the paper's thresholds ($\tau_E = 0.1$, $\tau_g = 10^{-4}$,
$\tau = 10^{-5}$) where the loss gate and objective stagnation hold, yet the KKT gate fails. -/
theorem exists_loss_gate_and_stagnation_not_kkt_fin_two :
    ∃ (S H : Matrix (Fin 2) (Fin 2) ℝ) (E_prev E_init : ℝ),
      S.IsSymm ∧ S ≠ 0 ∧ H.IsEntrywiseNonneg ∧ 0 < E_init ∧
        normReconError S H < (1 / 10 : ℝ) ∧
        stagnationRatio E_prev (normReconError S H) E_init < (1 / 100000 : ℝ) ∧
        ¬ perElementKKTResidual S H < (1 / 10000 : ℝ) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 2) ℝ := (31 / 32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨S, H, normReconError S H, 1, Matrix.isSymm_one, ?_, ?_, one_pos, ?_, ?_, ?_⟩
  · intro h10; have := congrFun (congrFun h10 0) 0; norm_num [S] at this
  · rw [Matrix.isEntrywiseNonneg_iff]; intro i j
    by_cases hij : i = j
    · subst hij; simp [H]; norm_num
    · simp [H, hij]
  · have hS2 : ‖S‖ ^ 2 = 2 := by
      rw [frobeniusNormSq_eq_sum_sq, Fin.sum_univ_two]
      simp [Fin.sum_univ_two, S]
      norm_num
    have hloss : symnmfLoss S H = 2 * (63 / 1024 : ℝ) ^ 2 := by
      have hHH : H * Hᵀ = (961 / 1024 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [H]; simp [Matrix.transpose_one, smul_smul]; norm_num
      rw [symnmfLoss_def, hHH, frobeniusNormSq_eq_sum_sq, Fin.sum_univ_two]
      simp [Fin.sum_univ_two, S]; norm_num
    rw [normReconError_def, hS2, hloss]; norm_num
  · rw [stagnationRatio_def, sub_self, zero_div]; norm_num
  · have hg00 : projGrad S H 0 0 = -1953 / 8192 := by
      have hH00 : 0 < H 0 0 := by simp [H]
      simp only [projGrad_apply, hH00, ↓reduceIte, symnmfGrad_apply]
      have h1 : (H * (Hᵀ * H)) 0 0 = (31 / 32 : ℝ) ^ 3 := by
        dsimp [H]; simp [Matrix.transpose_one, smul_smul]; norm_num
      have h2 : (S * H) 0 0 = 31 / 32 := by dsimp [S, H]; simp
      rw [h1, h2]; norm_num
    have hsq := entry_sq_le_frobeniusNormSq (projGrad S H) 0 0
    rw [hg00] at hsq
    have hnorm : (1953 / 8192 : ℝ) ≤ ‖projGrad S H‖ := by
      nlinarith [norm_nonneg (projGrad S H)]
    rw [perElementKKTResidual_def, Fintype.card_fin]
    intro hlt; linarith

/-- Concrete `Fin 2` witness under the paper's thresholds ($\tau_E = 0.1$, $\tau_g = 10^{-4}$,
$\tau = 10^{-5}$) where the loss gate and KKT gate hold, yet the stagnation gate fails. -/
theorem exists_loss_gate_and_kkt_not_stagnation_fin_two :
    ∃ (S H : Matrix (Fin 2) (Fin 2) ℝ) (E_prev E_init : ℝ),
      S.IsSymm ∧ S ≠ 0 ∧ H.IsEntrywiseNonneg ∧ 0 < E_init ∧
        normReconError S H < (1 / 10 : ℝ) ∧
        perElementKKTResidual S H < (1 / 10000 : ℝ) ∧
        ¬ stagnationRatio E_prev (normReconError S H) E_init < (1 / 100000 : ℝ) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hfac : S = S * Sᵀ := by simp [S]
  have hS_nn : S.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j; by_cases hij : i = j <;> simp [S, hij]
  refine ⟨S, S, 1, 1, Matrix.isSymm_one, ?_, hS_nn, one_pos, ?_, ?_, ?_⟩
  · intro h10; have := congrFun (congrFun h10 0) 0; norm_num [S] at this
  · rw [normReconError_of_exact_factorization hfac]; norm_num
  · rw [perElementKKTResidual_of_exact_factorization hfac hS_nn]; norm_num
  · rw [normReconError_of_exact_factorization hfac, stagnationRatio_def]; norm_num

end Papers.arxiv_2607_24518
