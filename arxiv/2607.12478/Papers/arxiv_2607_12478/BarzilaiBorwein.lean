module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saneatsu Kagawa, Nobuo Yamashita,
   "Extension of the safeguarding stepsize interval in Adaptive Gradient Descent",
   arXiv:2607.12478v1, https://arxiv.org/abs/2607.12478. Copyright © 2026 Saneatsu Kagawa,
   Nobuo Yamashita, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12478.ExtendedAdGD1
public import Papers.arxiv_2607_12478.ExtendedAdGD2

/-!
# Barzilai–Borwein Safeguarding Methods and Global Convergence (Section 4)

Formalization of Section 4 of Saneatsu Kagawa and Nobuo Yamashita, *Extension of the safeguarding
stepsize interval in Adaptive Gradient Descent* (`arXiv:2607.12478v1`):

* Barzilai–Borwein curvature estimates $\lambda_k^{(1)}$ (`bbLambda1`) and
  $t_{\mathrm{BB}} = \lambda_k^{(2)}$ (`bbStep`, Eq. (26)).
* Median projection $\mathrm{mid}\{t_{\mathrm{BB}}, l_k, u_k\}$ (`median3`) and the three-case
  interval projection classification (lines 533–539).
* **Extended BB\_AdGD-1** (`extBBAdGD1Step`, `IsExtBBAdGD1`, Eq. (27)) and
  unextended **BB\_AdGD-1** (`IsBBAdGD1`, $\gamma_k = 0$), with interval membership
  $t_k \in [l_k^{(1)}, u_k^{(1)}]$ and global convergence theorems
  (`extBBAdGD1_isBounded_and_isMinOn_of_mapClusterPt`, `extBBAdGD1_exists_isMinOn_tendsto`,
  `bbAdGD1_exists_isMinOn_tendsto`, lines 539–540).
* **Extended BB\_AdGD-2** (`extBBAdGD2Step`, `IsExtBBAdGD2`, Eq. (28)) and
  unextended **BB\_AdGD-2** (`IsBBAdGD2`, $\gamma_k = 0$), with interval membership
  $t_k \in [l_k^{(2)}, u_k^{(2)}]$ and global convergence theorems
  (`extBBAdGD2_isBounded_and_isMinOn_of_mapClusterPt`, `extBBAdGD2_exists_isMinOn_tendsto`,
  `bbAdGD2_exists_isMinOn_tendsto`, lines 552–553).
* Constructive trajectory existence for AdGD-0, AdGD-1, AdGD-2, Extended BB\_AdGD-1, and
  Extended BB\_AdGD-2 from arbitrary initial conditions.
-/

public section

noncomputable section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped Gradient RealInnerProductSpace NNReal

namespace Papers.arxiv_2607_12478

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Section 4: Barzilai–Borwein Stepsizes and Median Projection (Eqs. (26)–(28)) -/

/-- First Barzilai–Borwein curvature quantity $\lambda_k^{(1)}$ (Section 4, line 508). -/
def bbLambda1 (f : E → ℝ) (x : ℕ → E) (k : ℕ) : ℝ :=
  ⟪x k - x (k - 1), gradient f (x k) - gradient f (x (k - 1))⟫ / ‖x k - x (k - 1)‖ ^ 2

theorem bbLambda1_def (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    bbLambda1 f x k =
      ⟪x k - x (k - 1), gradient f (x k) - gradient f (x (k - 1))⟫ / ‖x k - x (k - 1)‖ ^ 2 := by
  rfl

/-- Barzilai–Borwein stepsize $t_{\mathrm{BB}} = \lambda_k^{(2)}$ (Section 4, Eq. (26)). -/
def bbStep (f : E → ℝ) (x : ℕ → E) (k : ℕ) : ℝ :=
  ⟪x k - x (k - 1), gradient f (x k) - gradient f (x (k - 1))⟫ /
    ‖gradient f (x k) - gradient f (x (k - 1))‖ ^ 2

theorem bbStep_def (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    bbStep f x k = ⟪x k - x (k - 1), gradient f (x k) - gradient f (x (k - 1))⟫ /
      ‖gradient f (x k) - gradient f (x (k - 1))‖ ^ 2 := by rfl

private theorem inner_sub_gradient_nonneg {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (u v : E) : 0 ≤ ⟪u - v, gradient f u - gradient f v⟫ := by
  rw [real_inner_comm]
  exact (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun z _ ↦ (hdiff z).hasGradientAt)).mp hconv v (mem_univ v) u (mem_univ u)

/-- For a differentiable convex function $f$, $\lambda_k^{(1)} \geq 0$ by gradient monotonicity. -/
theorem bbLambda1_nonneg {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (x : ℕ → E) (k : ℕ) : 0 ≤ bbLambda1 f x k :=
  div_nonneg (inner_sub_gradient_nonneg hconv hdiff (x k) (x (k - 1))) (sq_nonneg _)

/-- For a differentiable convex function $f$, $t_{\mathrm{BB}} \geq 0$ by gradient monotonicity. -/
theorem bbStep_nonneg {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (x : ℕ → E) (k : ℕ) : 0 ≤ bbStep f x k :=
  div_nonneg (inner_sub_gradient_nonneg hconv hdiff (x k) (x (k - 1))) (sq_nonneg _)

/-- Median $\mathrm{mid}\{a, l, u\}$ of three real numbers (Section 4, lines 525, 528). -/
def median3 (a l u : ℝ) : ℝ := max (min a l) (min (max a l) u)

theorem median3_def (a l u : ℝ) : median3 a l u = max (min a l) (min (max a l) u) := by rfl

/-- When $l \leq u$, $\mathrm{mid}\{a, l, u\} = \max(l, \min(a, u))$. -/
theorem median3_eq_max_min {l u : ℝ} (hlu : l ≤ u) (a : ℝ) :
    median3 a l u = max l (min a u) := by
  dsimp [median3]; rcases le_total a l with hal | hla
  · rw [min_eq_left hal, max_eq_right hal, min_eq_left hlu, max_eq_right hal,
      min_eq_left (hal.trans hlu), max_eq_left hal]
  · rw [min_eq_right hla, max_eq_left hla]

/-- **Case 1 of the Section 4 median classification (line 534):**
If $t_{\mathrm{BB}} \leq l \leq u$, then $\mathrm{mid}\{t_{\mathrm{BB}}, l, u\} = l$. -/
theorem median3_of_le_left {t_BB l u : ℝ} (h1 : t_BB ≤ l) (h2 : l ≤ u) :
    median3 t_BB l u = l := by
  rw [median3_eq_max_min h2, min_eq_left (h1.trans h2), max_eq_left h1]

/-- **Case 2 of the Section 4 median classification (line 535):**
If $l \leq t_{\mathrm{BB}} \leq u$, then
$\mathrm{mid}\{t_{\mathrm{BB}}, l, u\} = t_{\mathrm{BB}}$. -/
theorem median3_of_mem_Icc {t_BB l u : ℝ} (h1 : l ≤ t_BB) (h2 : t_BB ≤ u) :
    median3 t_BB l u = t_BB := by
  rw [median3_eq_max_min (h1.trans h2), min_eq_left h2, max_eq_right h1]

/-- **Case 3 of the Section 4 median classification (line 536):**
If $l \leq u \leq t_{\mathrm{BB}}$, then $\mathrm{mid}\{t_{\mathrm{BB}}, l, u\} = u$. -/
theorem median3_of_right_le {t_BB l u : ℝ} (h1 : l ≤ u) (h2 : u ≤ t_BB) :
    median3 t_BB l u = u := by
  rw [median3_eq_max_min h1, min_eq_right h2, max_eq_right h1]

/-- Whenever $l \leq u$, $\mathrm{mid}\{t_{\mathrm{BB}}, l, u\} \in [l, u]$ (Section 4,
line 539). -/
theorem median3_mem_Icc {l u : ℝ} (hlu : l ≤ u) (t_BB : ℝ) : median3 t_BB l u ∈ Icc l u := by
  rw [median3_eq_max_min hlu]
  exact ⟨le_max_left l (min t_BB u), max_le hlu (min_le_right t_BB u)⟩

/-- Stepsize update formula for **Extended BB\_AdGD-1** (Section 4, Eq. (27)):
$t_k = \mathrm{mid}\{t_{\mathrm{BB}}, l_k^{(1)}, u_k^{(1)}\}$. -/
def extBBAdGD1Step (f : E → ℝ) (x : ℕ → E) (δ t_prev θ_prev γ_k : ℝ) (k : ℕ) : ℝ :=
  median3 (bbStep f x k) (lowerBound1 δ t_prev θ_prev (localLip f x k))
    (upperBound1 t_prev θ_prev (localLip f x k) γ_k ‖x k - x (k - 1)‖)

theorem extBBAdGD1Step_def (f : E → ℝ) (x : ℕ → E) (δ t_prev θ_prev γ_k : ℝ) (k : ℕ) :
    extBBAdGD1Step f x δ t_prev θ_prev γ_k k =
      median3 (bbStep f x k) (lowerBound1 δ t_prev θ_prev (localLip f x k))
        (upperBound1 t_prev θ_prev (localLip f x k) γ_k ‖x k - x (k - 1)‖) := by rfl

/-- The Extended BB\_AdGD-1 stepsize lies in $[l_k^{(1)}, u_k^{(1)}]$ whenever $\delta \leq 1$ and
$\gamma_k \geq 0$ (Section 4, line 539). -/
theorem extBBAdGD1Step_mem_Icc (f : E → ℝ) (x : ℕ → E) {δ : ℝ} (hδ : δ ≤ 1)
    (t_prev θ_prev : ℝ) {γ_k : ℝ} (hγ : 0 ≤ γ_k) (k : ℕ) :
    extBBAdGD1Step f x δ t_prev θ_prev γ_k k ∈
      Icc (lowerBound1 δ t_prev θ_prev (localLip f x k))
        (upperBound1 t_prev θ_prev (localLip f x k) γ_k ‖x k - x (k - 1)‖) :=
  median3_mem_Icc (lowerBound1_le_upperBound1 hδ t_prev θ_prev (localLip f x k) hγ _) _

/-- Trajectory predicate for **Extended BB\_AdGD-1** (Section 4, Eqs. (26)–(27)). -/
def IsExtBBAdGD1 (f : E → ℝ) (x : ℕ → E) (t θ γ : ℕ → ℝ) (δ : ℝ) : Prop :=
  IsGDStep f x t ∧ IsStepRatio t θ ∧
    ∀ k : ℕ, 1 ≤ k → t k = extBBAdGD1Step f x δ (t (k - 1)) (θ (k - 1)) (γ k) k

theorem isExtBBAdGD1_def (f : E → ℝ) (x : ℕ → E) (t θ γ : ℕ → ℝ) (δ : ℝ) :
    IsExtBBAdGD1 f x t θ γ δ = (IsGDStep f x t ∧ IsStepRatio t θ ∧
      ∀ k : ℕ, 1 ≤ k → t k = extBBAdGD1Step f x δ (t (k - 1)) (θ (k - 1)) (γ k) k) := by rfl

@[simp, grind =]
theorem isExtBBAdGD1_iff {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} :
    IsExtBBAdGD1 f x t θ γ δ ↔ IsGDStep f x t ∧ IsStepRatio t θ ∧
      ∀ k : ℕ, 1 ≤ k → t k = extBBAdGD1Step f x δ (t (k - 1)) (θ (k - 1)) (γ k) k := by rfl

/-- Trajectory predicate for **BB\_AdGD-1** ($\gamma_k = 0$, Section 5, line 564). -/
def IsBBAdGD1 (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) (δ : ℝ) : Prop :=
  IsExtBBAdGD1 f x t θ (fun _ ↦ 0) δ

theorem isBBAdGD1_def (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) (δ : ℝ) :
    IsBBAdGD1 f x t θ δ = IsExtBBAdGD1 f x t θ (fun _ ↦ 0) δ := by rfl

@[simp, grind =]
theorem isBBAdGD1_iff {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} {δ : ℝ} :
    IsBBAdGD1 f x t θ δ ↔ IsExtBBAdGD1 f x t θ (fun _ ↦ 0) δ := by rfl

/-- Every **Extended BB\_AdGD-1** trajectory with $\delta \leq 1$ and $\gamma_k \geq 0$ satisfies
`IsExtAdGD1` (Section 4, line 539). -/
theorem IsExtBBAdGD1.isExtAdGD1 {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtBBAdGD1 f x t θ γ δ) (hδ : δ ≤ 1) (hγ : ∀ k, 0 ≤ γ k) : IsExtAdGD1 f x t θ γ δ := by
  rw [isExtAdGD1_iff]; refine ⟨h.1, h.2.1, fun k hk ↦ ?_⟩; rw [h.2.2 k hk]
  exact extBBAdGD1Step_mem_Icc f x hδ (t (k - 1)) (θ (k - 1)) (hγ k) k

/-- Every **BB\_AdGD-1** trajectory with $\delta \leq 1$ satisfies `IsExtAdGD1` with
$\gamma_k = 0$. -/
theorem IsBBAdGD1.isExtAdGD1 {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} {δ : ℝ}
    (h : IsBBAdGD1 f x t θ δ) (hδ : δ ≤ 1) : IsExtAdGD1 f x t θ (fun _ ↦ 0) δ :=
  IsExtBBAdGD1.isExtAdGD1 h hδ (fun _ ↦ le_rfl)

/-- Stepsize update formula for **Extended BB\_AdGD-2** (Section 4, Eq. (28)):
$t_k = \mathrm{mid}\{t_{\mathrm{BB}}, l_k^{(2)}, u_k^{(2)}\}$. -/
def extBBAdGD2Step (f : E → ℝ) (x : ℕ → E) (δ t_prev θ_prev γ_k : ℝ) (k : ℕ) : ℝ :=
  median3 (bbStep f x k) (lowerBound2 δ t_prev θ_prev (localLip f x k))
    (upperBound2 t_prev θ_prev (localLip f x k) γ_k ‖x k - x (k - 1)‖)

theorem extBBAdGD2Step_def (f : E → ℝ) (x : ℕ → E) (δ t_prev θ_prev γ_k : ℝ) (k : ℕ) :
    extBBAdGD2Step f x δ t_prev θ_prev γ_k k =
      median3 (bbStep f x k) (lowerBound2 δ t_prev θ_prev (localLip f x k))
        (upperBound2 t_prev θ_prev (localLip f x k) γ_k ‖x k - x (k - 1)‖) := by rfl

/-- The Extended BB\_AdGD-2 stepsize lies in $[l_k^{(2)}, u_k^{(2)}]$ whenever $\delta \leq 1$,
$t_{k-1} > 0$, and $\gamma_k \geq 0$ (Section 4, line 552). -/
theorem extBBAdGD2Step_mem_Icc (f : E → ℝ) (x : ℕ → E) {δ t_prev : ℝ} (hδ : δ ≤ 1)
    (ht : 0 < t_prev) (θ_prev : ℝ) {γ_k : ℝ} (hγ : 0 ≤ γ_k) (k : ℕ) :
    extBBAdGD2Step f x δ t_prev θ_prev γ_k k ∈
      Icc (lowerBound2 δ t_prev θ_prev (localLip f x k))
        (upperBound2 t_prev θ_prev (localLip f x k) γ_k ‖x k - x (k - 1)‖) :=
  median3_mem_Icc (lowerBound2_le_upperBound2 hδ ht θ_prev (localLip_nonneg f x k) hγ _) _

/-- Trajectory predicate for **Extended BB\_AdGD-2** (Section 4, Eq. (28)). -/
def IsExtBBAdGD2 (f : E → ℝ) (x : ℕ → E) (t θ γ : ℕ → ℝ) (δ : ℝ) : Prop :=
  IsGDStep f x t ∧ IsStepRatio t θ ∧
    ∀ k : ℕ, 1 ≤ k → t k = extBBAdGD2Step f x δ (t (k - 1)) (θ (k - 1)) (γ k) k

theorem isExtBBAdGD2_def (f : E → ℝ) (x : ℕ → E) (t θ γ : ℕ → ℝ) (δ : ℝ) :
    IsExtBBAdGD2 f x t θ γ δ = (IsGDStep f x t ∧ IsStepRatio t θ ∧
      ∀ k : ℕ, 1 ≤ k → t k = extBBAdGD2Step f x δ (t (k - 1)) (θ (k - 1)) (γ k) k) := by rfl

@[simp, grind =]
theorem isExtBBAdGD2_iff {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} :
    IsExtBBAdGD2 f x t θ γ δ ↔ IsGDStep f x t ∧ IsStepRatio t θ ∧
      ∀ k : ℕ, 1 ≤ k → t k = extBBAdGD2Step f x δ (t (k - 1)) (θ (k - 1)) (γ k) k := by rfl

/-- Trajectory predicate for **BB\_AdGD-2** ($\gamma_k = 0$, Section 5, line 565). -/
def IsBBAdGD2 (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) (δ : ℝ) : Prop :=
  IsExtBBAdGD2 f x t θ (fun _ ↦ 0) δ

theorem isBBAdGD2_def (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) (δ : ℝ) :
    IsBBAdGD2 f x t θ δ = IsExtBBAdGD2 f x t θ (fun _ ↦ 0) δ := by rfl

@[simp, grind =]
theorem isBBAdGD2_iff {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} {δ : ℝ} :
    IsBBAdGD2 f x t θ δ ↔ IsExtBBAdGD2 f x t θ (fun _ ↦ 0) δ := by rfl

private theorem lowerBound2_pos {δ t_prev θ_prev : ℝ} (hδ : 0 < δ) (ht : 0 < t_prev)
    (hθ : 0 ≤ θ_prev) (L_k : ℝ) : 0 < lowerBound2 δ t_prev θ_prev L_k := by
  rw [lowerBound2_def]; split_ifs with hL
  · exact mul_pos (Real.sqrt_pos.mpr (by linarith)) ht
  · push Not at hL; exact lt_min (mul_pos (Real.sqrt_pos.mpr (by linarith)) ht) (by positivity)

private theorem upperBound2_pos {t_prev θ_prev γ_k : ℝ} (ht : 0 < t_prev) (hθ : 0 ≤ θ_prev)
    (hγ : 0 ≤ γ_k) (L_k dx_norm : ℝ) : 0 < upperBound2 t_prev θ_prev L_k γ_k dx_norm := by
  rw [upperBound2_def]; split_ifs with hpos
  · exact mul_pos (Real.sqrt_pos.mpr (by linarith)) ht
  · push Not at hpos
    refine lt_min (mul_pos (Real.sqrt_pos.mpr (by linarith)) ht) ?_
    have h1 : 0 < 1 + γ_k / dx_norm ^ 2 := by
      have : 0 ≤ γ_k / dx_norm ^ 2 := div_nonneg hγ (sq_nonneg _); linarith
    exact mul_pos (Real.sqrt_pos.mpr (div_pos h1 (posPart_pos_iff.mpr hpos))) ht

private theorem median3_pos (a : ℝ) {l u : ℝ} (hl : 0 < l) (hu : 0 < u) : 0 < median3 a l u :=
  lt_of_lt_of_le (lt_min (lt_of_lt_of_le hl (le_max_right a l)) hu)
    (le_max_right (min a l) (min (max a l) u))

/-- Every **Extended BB\_AdGD-2** trajectory initialized with $t_0 > 0$, $\theta_0 \geq 0$,
$\delta > 0$, and $\gamma_k \geq 0$ maintains $t_k > 0$ for all $k \in \mathbb{N}$. -/
theorem IsExtBBAdGD2.step_pos {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtBBAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : 0 < δ)
    (hγ : ∀ k, 0 ≤ γ k) (k : ℕ) : 0 < t k := by
  suffices hpair : ∀ n : ℕ, 0 < t n ∧ 0 ≤ θ n from (hpair k).1
  intro n; induction n with
  | zero => exact ⟨ht0, hθ0⟩
  | succ m ih =>
    have htm1 : 0 < t (m + 1) := by
      rw [h.2.2 (m + 1) (Nat.le_add_left 1 m), Nat.add_sub_cancel]
      exact median3_pos _ (lowerBound2_pos hδ ih.1 ih.2 _)
        (upperBound2_pos ih.1 ih.2 (hγ (m + 1)) _ _)
    refine ⟨htm1, ?_⟩
    rw [h.2.1.apply (Nat.le_add_left 1 m), Nat.add_sub_cancel]
    exact div_nonneg htm1.le ih.1.le

/-- Every **Extended BB\_AdGD-2** trajectory with $t_0 > 0$, $\theta_0 \geq 0$,
$\delta \in (0, 1]$, and $\gamma_k \geq 0$ satisfies `IsExtAdGD2` (Section 4, line 552). -/
theorem IsExtBBAdGD2.isExtAdGD2 {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtBBAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioc 0 1)
    (hγ : ∀ k, 0 ≤ γ k) : IsExtAdGD2 f x t θ γ δ := by
  rw [isExtAdGD2_iff]; refine ⟨h.1, h.2.1, fun k hk ↦ ?_⟩; rw [h.2.2 k hk]
  exact extBBAdGD2Step_mem_Icc f x hδ.2 (h.step_pos ht0 hθ0 hδ.1 hγ (k - 1)) (θ (k - 1)) (hγ k) k

/-- Every **BB\_AdGD-2** trajectory with $t_0 > 0$, $\theta_0 \geq 0$, and $\delta \in (0, 1]$
satisfies `IsExtAdGD2` with $\gamma_k = 0$. -/
theorem IsBBAdGD2.isExtAdGD2 {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} {δ : ℝ}
    (h : IsBBAdGD2 f x t θ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioc 0 1) :
    IsExtAdGD2 f x t θ (fun _ ↦ 0) δ :=
  IsExtBBAdGD2.isExtAdGD2 h ht0 hθ0 hδ (fun _ ↦ le_rfl)

/-! ### Global Convergence of Extended BB\_AdGD-1 and Extended BB\_AdGD-2 (Section 4) -/

/-- **Global convergence of Extended BB\_AdGD-1 (Section 4, lines 539–540):**
By combining median projection with Theorem 3, for any differentiable convex
function $f$ with locally Lipschitz gradient on a finite-dimensional real inner product space $E$
admitting a minimizer $x^*$, any sequence $\{x^k\}$ generated by **Extended BB\_AdGD-1** is
bounded, every accumulation point $\bar{x}$ is an optimal solution, and at least one optimal
accumulation point exists. -/
theorem extBBAdGD1_isBounded_and_isMinOn_of_mapClusterPt [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtBBAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) :
    Bornology.IsBounded (Set.range x) ∧
      (∀ xBar : E, MapClusterPt xBar atTop x → IsMinOn f univ xBar) ∧
      ∃ xBar : E, MapClusterPt xBar atTop x ∧ IsMinOn f univ xBar :=
  extAdGD1_isBounded_and_isMinOn_of_mapClusterPt hconv hdiff hlip
    (h.isExtAdGD1 hδ.2.le hγ_nonneg) ht0 hθ0 hδ hmin hγ_nonneg hγ_sum

/-- **Full iterate convergence of Extended BB\_AdGD-1 (Section 4, lines 539–540):**
Under the hypotheses of `extBBAdGD1_isBounded_and_isMinOn_of_mapClusterPt`, the sequence $\{x^k\}$
generated by **Extended BB\_AdGD-1** converges to an optimal solution $\bar{x}$. -/
theorem extBBAdGD1_exists_isMinOn_tendsto [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtBBAdGD1 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) :=
  extAdGD1_exists_isMinOn_tendsto hconv hdiff hlip
    (h.isExtAdGD1 hδ.2.le hγ_nonneg) ht0 hθ0 hδ hmin hγ_nonneg hγ_sum

/-- **Global convergence of unextended BB\_AdGD-1 ($\gamma_k = 0$, Section 5, line 564).** -/
theorem bbAdGD1_exists_isMinOn_tendsto [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ : ℕ → ℝ} {δ : ℝ}
    (h : IsBBAdGD1 f x t θ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) :=
  extBBAdGD1_exists_isMinOn_tendsto hconv hdiff hlip h ht0 hθ0 hδ hmin
    (fun _ ↦ le_rfl) summable_zero

/-- **Global convergence of Extended BB\_AdGD-2 (Section 4, lines 552–553):**
By combining median projection with Theorem 4, for any differentiable convex
function $f$ with locally Lipschitz gradient on a finite-dimensional real inner product space $E$
admitting a minimizer $x^*$, any sequence $\{x^k\}$ generated by **Extended BB\_AdGD-2** is
bounded, every accumulation point $\bar{x}$ is an optimal solution, and at least one optimal
accumulation point exists. -/
theorem extBBAdGD2_isBounded_and_isMinOn_of_mapClusterPt [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtBBAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) :
    Bornology.IsBounded (Set.range x) ∧
      (∀ xBar : E, MapClusterPt xBar atTop x → IsMinOn f univ xBar) ∧
      ∃ xBar : E, MapClusterPt xBar atTop x ∧ IsMinOn f univ xBar :=
  extAdGD2_isBounded_and_isMinOn_of_mapClusterPt hconv hdiff hlip
    (h.isExtAdGD2 ht0 hθ0 ⟨hδ.1, hδ.2.le⟩ hγ_nonneg) ht0 hθ0 hδ hmin hγ_nonneg hγ_sum

/-- **Full iterate convergence of Extended BB\_AdGD-2 (Section 4, lines 552–553):**
Under the hypotheses of `extBBAdGD2_isBounded_and_isMinOn_of_mapClusterPt`, the sequence $\{x^k\}$
generated by **Extended BB\_AdGD-2** converges to an optimal solution $\bar{x}$. -/
theorem extBBAdGD2_exists_isMinOn_tendsto [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ}
    (h : IsExtBBAdGD2 f x t θ γ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) (hγ_nonneg : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) :=
  extAdGD2_exists_isMinOn_tendsto hconv hdiff hlip
    (h.isExtAdGD2 ht0 hθ0 ⟨hδ.1, hδ.2.le⟩ hγ_nonneg) ht0 hθ0 hδ hmin hγ_nonneg hγ_sum

/-- **Global convergence of unextended BB\_AdGD-2 ($\gamma_k = 0$, Section 5, line 565).** -/
theorem bbAdGD2_exists_isMinOn_tendsto [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hlip : LocallyLipschitz (gradient f)) {x : ℕ → E} {t θ : ℕ → ℝ} {δ : ℝ}
    (h : IsBBAdGD2 f x t θ δ) (ht0 : 0 < t 0) (hθ0 : 0 ≤ θ 0) (hδ : δ ∈ Ioo 0 1)
    {xStar : E} (hmin : IsMinOn f univ xStar) :
    ∃ xBar : E, IsMinOn f univ xBar ∧ Tendsto x atTop (𝓝 xBar) :=
  extBBAdGD2_exists_isMinOn_tendsto hconv hdiff hlip h ht0 hθ0 hδ hmin
    (fun _ ↦ le_rfl) summable_zero

/-! ### Constructive Existence of Adaptive Gradient Descent Trajectories -/

private def gdRecState (f : E → ℝ) (stepRule : ℕ → E → E → ℝ → ℝ → ℝ)
    (x₀ : E) (t₀ θ₀ : ℝ) : ℕ → E × ℝ × ℝ
  | 0 => (x₀, t₀, θ₀)
  | k + 1 =>
    let s := gdRecState f stepRule x₀ t₀ θ₀ k
    let x_next := s.1 - s.2.1 • gradient f s.1
    let t_next := stepRule (k + 1) x_next s.1 s.2.1 s.2.2
    (x_next, t_next, t_next / s.2.1)

private theorem exists_gd_trajectory_of_stepRule (f : E → ℝ)
    (stepRule : ℕ → E → E → ℝ → ℝ → ℝ) (x₀ : E) (t₀ θ₀ : ℝ) :
    ∃ (x : ℕ → E) (t θ : ℕ → ℝ),
      x 0 = x₀ ∧ t 0 = t₀ ∧ θ 0 = θ₀ ∧ IsGDStep f x t ∧ IsStepRatio t θ ∧
      ∀ k : ℕ, 1 ≤ k → t k = stepRule k (x k) (x (k - 1)) (t (k - 1)) (θ (k - 1)) := by
  let x : ℕ → E := fun k ↦ (gdRecState f stepRule x₀ t₀ θ₀ k).1
  let t : ℕ → ℝ := fun k ↦ (gdRecState f stepRule x₀ t₀ θ₀ k).2.1
  let θ : ℕ → ℝ := fun k ↦ (gdRecState f stepRule x₀ t₀ θ₀ k).2.2
  refine ⟨x, t, θ, rfl, rfl, rfl, isGDStep_iff.mpr fun k ↦ rfl,
    isStepRatio_iff.mpr fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Constructive existence of an **AdGD-0** trajectory from arbitrary initial data. -/
theorem exists_isAdGD0_trajectory (f : E → ℝ) (x₀ : E) (t₀ θ₀ : ℝ) :
    ∃ (x : ℕ → E) (t θ : ℕ → ℝ), x 0 = x₀ ∧ t 0 = t₀ ∧ θ 0 = θ₀ ∧ IsAdGD0 f x t θ := by
  obtain ⟨x, t, θ, hx0, ht0, hθ0, hgd, hrat, hstep⟩ := exists_gd_trajectory_of_stepRule f
    (fun _ xk xprev tp θp ↦ adgd0Step tp θp (‖gradient f xk - gradient f xprev‖ / ‖xk - xprev‖))
    x₀ t₀ θ₀
  refine ⟨x, t, θ, hx0, ht0, hθ0, isAdGD0_iff.mpr ⟨hgd, hrat, fun k hk ↦ ?_⟩⟩
  rw [hstep k hk, ← localLip_def]

/-- Constructive existence of an **AdGD-1** trajectory from arbitrary initial data. -/
theorem exists_isAdGD1_trajectory (f : E → ℝ) (x₀ : E) (t₀ θ₀ : ℝ) :
    ∃ (x : ℕ → E) (t θ : ℕ → ℝ), x 0 = x₀ ∧ t 0 = t₀ ∧ θ 0 = θ₀ ∧ IsAdGD1 f x t θ := by
  obtain ⟨x, t, θ, hx0, ht0, hθ0, hgd, hrat, hstep⟩ := exists_gd_trajectory_of_stepRule f
    (fun _ xk xprev tp θp ↦ adgd1Step tp θp (‖gradient f xk - gradient f xprev‖ / ‖xk - xprev‖))
    x₀ t₀ θ₀
  refine ⟨x, t, θ, hx0, ht0, hθ0, isAdGD1_iff.mpr ⟨hgd, hrat, fun k hk ↦ ?_⟩⟩
  rw [hstep k hk, ← localLip_def]

/-- Constructive existence of an **AdGD-2** trajectory from arbitrary initial data. -/
theorem exists_isAdGD2_trajectory (f : E → ℝ) (x₀ : E) (t₀ θ₀ : ℝ) :
    ∃ (x : ℕ → E) (t θ : ℕ → ℝ), x 0 = x₀ ∧ t 0 = t₀ ∧ θ 0 = θ₀ ∧ IsAdGD2 f x t θ := by
  obtain ⟨x, t, θ, hx0, ht0, hθ0, hgd, hrat, hstep⟩ := exists_gd_trajectory_of_stepRule f
    (fun _ xk xprev tp θp ↦ adgd2Step tp θp (‖gradient f xk - gradient f xprev‖ / ‖xk - xprev‖))
    x₀ t₀ θ₀
  refine ⟨x, t, θ, hx0, ht0, hθ0, isAdGD2_iff.mpr ⟨hgd, hrat, fun k hk ↦ ?_⟩⟩
  rw [hstep k hk, ← localLip_def]

/-- Constructive existence of an **Extended BB\_AdGD-1** trajectory from arbitrary initial data. -/
theorem exists_isExtBBAdGD1_trajectory (f : E → ℝ) (x₀ : E) (t₀ θ₀ : ℝ) (γ : ℕ → ℝ) (δ : ℝ) :
    ∃ (x : ℕ → E) (t θ : ℕ → ℝ), x 0 = x₀ ∧ t 0 = t₀ ∧ θ 0 = θ₀ ∧ IsExtBBAdGD1 f x t θ γ δ := by
  obtain ⟨x, t, θ, hx0, ht0, hθ0, hgd, hrat, hstep⟩ := exists_gd_trajectory_of_stepRule f
    (fun k xk xprev tp θp ↦
      let Lk := ‖gradient f xk - gradient f xprev‖ / ‖xk - xprev‖
      let tBB := ⟪xk - xprev, gradient f xk - gradient f xprev⟫ /
        ‖gradient f xk - gradient f xprev‖ ^ 2
      median3 tBB (lowerBound1 δ tp θp Lk) (upperBound1 tp θp Lk (γ k) ‖xk - xprev‖)) x₀ t₀ θ₀
  refine ⟨x, t, θ, hx0, ht0, hθ0, ⟨hgd, hrat, fun k hk ↦ ?_⟩⟩
  rw [hstep k hk, extBBAdGD1Step_def, bbStep_def, localLip_def]

/-- Constructive existence of an **Extended BB\_AdGD-2** trajectory from arbitrary initial data. -/
theorem exists_isExtBBAdGD2_trajectory (f : E → ℝ) (x₀ : E) (t₀ θ₀ : ℝ) (γ : ℕ → ℝ) (δ : ℝ) :
    ∃ (x : ℕ → E) (t θ : ℕ → ℝ), x 0 = x₀ ∧ t 0 = t₀ ∧ θ 0 = θ₀ ∧ IsExtBBAdGD2 f x t θ γ δ := by
  obtain ⟨x, t, θ, hx0, ht0, hθ0, hgd, hrat, hstep⟩ := exists_gd_trajectory_of_stepRule f
    (fun k xk xprev tp θp ↦
      let Lk := ‖gradient f xk - gradient f xprev‖ / ‖xk - xprev‖
      let tBB := ⟪xk - xprev, gradient f xk - gradient f xprev⟫ /
        ‖gradient f xk - gradient f xprev‖ ^ 2
      median3 tBB (lowerBound2 δ tp θp Lk) (upperBound2 tp θp Lk (γ k) ‖xk - xprev‖)) x₀ t₀ θ₀
  refine ⟨x, t, θ, hx0, ht0, hθ0, ⟨hgd, hrat, fun k hk ↦ ?_⟩⟩
  rw [hstep k hk, extBBAdGD2Step_def, bbStep_def, localLip_def]

end Papers.arxiv_2607_12478
