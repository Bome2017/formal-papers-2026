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

public import Papers.arxiv_2607_12478.Defs

/-!
# Adaptive Gradient Descent Stepsize Rules and Safeguarding Intervals

Stepsize update formulas for AdGD-0, AdGD-1, and AdGD-2 (Section 2, Eqs. (6)–(8)), their magnitude
comparisons, and the safeguarding stepsize intervals $[l_k^{(1)}, u_k^{(1)}]$ and
$[l_k^{(2)}, u_k^{(2)}]$ with extended upper bounds (Sections 3.1 and 3.2, Eqs. (9)–(11) and
(23)–(25)) from Saneatsu Kagawa and Nobuo Yamashita, *Extension of the safeguarding stepsize
interval in Adaptive Gradient Descent* (`arXiv:2607.12478v1`).

## Main declarations

* **Adaptive Gradient Descent methods (Section 2)**:
  - `adgd0Step`, `IsAdGD0`: AdGD-0 stepsize rule (Eq. (6)).
  - `adgd1Step`, `IsAdGD1`: AdGD-1 stepsize rule (Eq. (7)).
  - `adgd2Step`, `IsAdGD2`: AdGD-2 stepsize rule (Eq. (8)).
  - `adgd0Step_le_adgd1Step`, `adgd1_second_branch_lt_adgd2_second_branch`,
    `adgd2_first_branch_lt_adgd1_first_branch`: stepsize magnitude comparisons in Section 2.
* **Safeguarding stepsize intervals (Sections 3.1–3.2)**:
  - `lowerBound1`, `upperBound1`, `IsExtAdGD1`: extended AdGD-1 interval $[l_k^{(1)}, u_k^{(1)}]$
    (Eqs. (9)–(11)).
  - `lowerBound2`, `upperBound2`, `IsExtAdGD2`: extended AdGD-2 interval $[l_k^{(2)}, u_k^{(2)}]$
    (Eqs. (23)–(25)).
  - `lowerBound1_le_upperBound1`, `lowerBound2_le_upperBound2`,
    `IsAdGD0.isExtAdGD1`, `IsAdGD1.isExtAdGD1`, `IsAdGD2.isExtAdGD2`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Gradient RealInnerProductSpace NNReal

namespace Papers.arxiv_2607_12478

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Section 2 Stepsize Rules: AdGD-0, AdGD-1, and AdGD-2 (Eqs. (6), (7), (8)) -/

/-- Stepsize update formula for **AdGD-0** (Eq. (6)):
$t_k = \min\{\sqrt{1 + \theta_{k-1}} t_{k-1}, \frac{1}{2 L_k}\}$ (taking the first branch when
$L_k \leq 0$, corresponding to $1 / (2 \cdot 0) = +\infty$). -/
def adgd0Step (t_prev θ_prev L_k : ℝ) : ℝ :=
  if L_k ≤ 0 then Real.sqrt (1 + θ_prev) * t_prev
  else min (Real.sqrt (1 + θ_prev) * t_prev) (1 / (2 * L_k))

theorem adgd0Step_def (t_prev θ_prev L_k : ℝ) :
    adgd0Step t_prev θ_prev L_k =
      if L_k ≤ 0 then Real.sqrt (1 + θ_prev) * t_prev
      else min (Real.sqrt (1 + θ_prev) * t_prev) (1 / (2 * L_k)) := by rfl

@[simp]
theorem adgd0Step_of_pos (t_prev θ_prev : ℝ) {L_k : ℝ} (hL : 0 < L_k) :
    adgd0Step t_prev θ_prev L_k = min (Real.sqrt (1 + θ_prev) * t_prev) (1 / (2 * L_k)) := by
  simp [adgd0Step, hL.not_ge]

@[simp]
theorem adgd0Step_of_nonpos (t_prev θ_prev : ℝ) {L_k : ℝ} (hL : L_k ≤ 0) :
    adgd0Step t_prev θ_prev L_k = Real.sqrt (1 + θ_prev) * t_prev := by
  simp [adgd0Step, hL]

/-- Stepsize update formula for **AdGD-1** (Eq. (7)):
$t_k = \min\{\sqrt{1 + \theta_{k-1}} t_{k-1}, \frac{1}{\sqrt{2} L_k}\}$. -/
def adgd1Step (t_prev θ_prev L_k : ℝ) : ℝ :=
  if L_k ≤ 0 then Real.sqrt (1 + θ_prev) * t_prev
  else min (Real.sqrt (1 + θ_prev) * t_prev) (1 / (Real.sqrt 2 * L_k))

theorem adgd1Step_def (t_prev θ_prev L_k : ℝ) :
    adgd1Step t_prev θ_prev L_k =
      if L_k ≤ 0 then Real.sqrt (1 + θ_prev) * t_prev
      else min (Real.sqrt (1 + θ_prev) * t_prev) (1 / (Real.sqrt 2 * L_k)) := by rfl

@[simp]
theorem adgd1Step_of_pos (t_prev θ_prev : ℝ) {L_k : ℝ} (hL : 0 < L_k) :
    adgd1Step t_prev θ_prev L_k =
      min (Real.sqrt (1 + θ_prev) * t_prev) (1 / (Real.sqrt 2 * L_k)) := by
  simp [adgd1Step, hL.not_ge]

@[simp]
theorem adgd1Step_of_nonpos (t_prev θ_prev : ℝ) {L_k : ℝ} (hL : L_k ≤ 0) :
    adgd1Step t_prev θ_prev L_k = Real.sqrt (1 + θ_prev) * t_prev := by
  simp [adgd1Step, hL]

/-- Stepsize update formula for **AdGD-2** (Eq. (8)):
$t_k = \min\{\sqrt{\frac{2}{3} + \theta_{k-1}} t_{k-1},
\frac{t_{k-1}}{\sqrt{[2 t_{k-1}^2 L_k^2 - 1]_+}}\}$ (taking the first branch when
$[2 t_{k-1}^2 L_k^2 - 1]_+ = 0$). -/
def adgd2Step (t_prev θ_prev L_k : ℝ) : ℝ :=
  if 2 * t_prev ^ 2 * L_k ^ 2 - 1 ≤ 0 then Real.sqrt (2 / 3 + θ_prev) * t_prev
  else min (Real.sqrt (2 / 3 + θ_prev) * t_prev)
    (t_prev / Real.sqrt (posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)))

theorem adgd2Step_def (t_prev θ_prev L_k : ℝ) :
    adgd2Step t_prev θ_prev L_k =
      if 2 * t_prev ^ 2 * L_k ^ 2 - 1 ≤ 0 then Real.sqrt (2 / 3 + θ_prev) * t_prev
      else min (Real.sqrt (2 / 3 + θ_prev) * t_prev)
        (t_prev / Real.sqrt (posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1))) := by rfl

@[simp]
theorem adgd2Step_of_pos {t_prev θ_prev L_k : ℝ} (h : 0 < 2 * t_prev ^ 2 * L_k ^ 2 - 1) :
    adgd2Step t_prev θ_prev L_k =
      min (Real.sqrt (2 / 3 + θ_prev) * t_prev)
        (t_prev / Real.sqrt (posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1))) := by
  simp [adgd2Step, h.not_ge]

@[simp]
theorem adgd2Step_of_nonpos {t_prev θ_prev L_k : ℝ} (h : 2 * t_prev ^ 2 * L_k ^ 2 - 1 ≤ 0) :
    adgd2Step t_prev θ_prev L_k = Real.sqrt (2 / 3 + θ_prev) * t_prev := by
  simp [adgd2Step, h]

/-- Section 2 comparison (line 177): the stepsize of AdGD-1 is always at least that of AdGD-0. -/
theorem adgd0Step_le_adgd1Step (t_prev θ_prev L_k : ℝ) :
    adgd0Step t_prev θ_prev L_k ≤ adgd1Step t_prev θ_prev L_k := by
  dsimp [adgd0Step, adgd1Step]
  split_ifs with hL
  · exact le_rfl
  · push Not at hL
    refine min_le_min_left _ ?_
    rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right hsqrt2 hL.le

/-- Section 2 comparison of second terms (lines 197–199): for $t_{k-1} > 0$, $L_k > 0$, and
$2 t_{k-1}^2 L_k^2 - 1 > 0$,
$\frac{1}{\sqrt{2} L_k} = \frac{t_{k-1}}{\sqrt{[2 t_{k-1}^2 L_k^2]_+}} <
\frac{t_{k-1}}{\sqrt{[2 t_{k-1}^2 L_k^2 - 1]_+}}$. -/
theorem adgd1_second_branch_lt_adgd2_second_branch {t_prev L_k : ℝ} (ht : 0 < t_prev)
    (hL : 0 < L_k) (hpos : 0 < 2 * t_prev ^ 2 * L_k ^ 2 - 1) :
    1 / (Real.sqrt 2 * L_k) <
      t_prev / Real.sqrt (posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) := by
  have heq : 1 / (Real.sqrt 2 * L_k) = t_prev / Real.sqrt (2 * t_prev ^ 2 * L_k ^ 2) := by
    rw [show 2 * t_prev ^ 2 * L_k ^ 2 = 2 * (t_prev * L_k) ^ 2 by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq (mul_nonneg ht.le hL.le)]
    have ht0 : t_prev ≠ 0 := ht.ne'
    have hL0 : L_k ≠ 0 := hL.ne'
    field_simp
  rw [heq, posPart_of_nonneg hpos.le]
  refine div_lt_div_of_pos_left ht (Real.sqrt_pos.mpr hpos) ?_
  exact (Real.sqrt_lt_sqrt_iff hpos.le).mpr (by linarith)

/-- Section 2 comparison of first terms (line 200): for $t_{k-1} > 0$ and $\theta_{k-1} \geq 0$,
$\sqrt{\frac{2}{3} + \theta_{k-1}} t_{k-1} < \sqrt{1 + \theta_{k-1}} t_{k-1}$. -/
theorem adgd2_first_branch_lt_adgd1_first_branch {t_prev θ_prev : ℝ} (ht : 0 < t_prev)
    (hθ : 0 ≤ θ_prev) :
    Real.sqrt (2 / 3 + θ_prev) * t_prev < Real.sqrt (1 + θ_prev) * t_prev := by
  refine mul_lt_mul_of_pos_right ?_ ht
  exact (Real.sqrt_lt_sqrt_iff (by positivity)).mpr (by linarith)

/-- Trajectory predicate for **AdGD-0** (Section 2, Eqs. (2), (4)–(6)). -/
def IsAdGD0 (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) : Prop :=
  IsGDStep f x t ∧ IsStepRatio t θ ∧
    ∀ k : ℕ, 1 ≤ k → t k = adgd0Step (t (k - 1)) (θ (k - 1)) (localLip f x k)

theorem isAdGD0_def (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) :
    IsAdGD0 f x t θ =
      (IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k → t k = adgd0Step (t (k - 1)) (θ (k - 1)) (localLip f x k)) := by rfl

@[simp, grind =]
theorem isAdGD0_iff {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} :
    IsAdGD0 f x t θ ↔
      IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k → t k = adgd0Step (t (k - 1)) (θ (k - 1)) (localLip f x k) := by rfl

/-- Trajectory predicate for **AdGD-1** (Section 2, Eqs. (2), (4), (5), (7)). -/
def IsAdGD1 (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) : Prop :=
  IsGDStep f x t ∧ IsStepRatio t θ ∧
    ∀ k : ℕ, 1 ≤ k → t k = adgd1Step (t (k - 1)) (θ (k - 1)) (localLip f x k)

theorem isAdGD1_def (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) :
    IsAdGD1 f x t θ =
      (IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k → t k = adgd1Step (t (k - 1)) (θ (k - 1)) (localLip f x k)) := by rfl

@[simp, grind =]
theorem isAdGD1_iff {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} :
    IsAdGD1 f x t θ ↔
      IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k → t k = adgd1Step (t (k - 1)) (θ (k - 1)) (localLip f x k) := by rfl

/-- Trajectory predicate for **AdGD-2** (Section 2, Eqs. (2), (4), (5), (8)). -/
def IsAdGD2 (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) : Prop :=
  IsGDStep f x t ∧ IsStepRatio t θ ∧
    ∀ k : ℕ, 1 ≤ k → t k = adgd2Step (t (k - 1)) (θ (k - 1)) (localLip f x k)

theorem isAdGD2_def (f : E → ℝ) (x : ℕ → E) (t θ : ℕ → ℝ) :
    IsAdGD2 f x t θ =
      (IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k → t k = adgd2Step (t (k - 1)) (θ (k - 1)) (localLip f x k)) := by rfl

@[simp, grind =]
theorem isAdGD2_iff {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} :
    IsAdGD2 f x t θ ↔
      IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k → t k = adgd2Step (t (k - 1)) (θ (k - 1)) (localLip f x k) := by rfl

/-! ### Safeguarding stepsize intervals and extended upper bounds (Sections 3.1–3.2) -/

/-- Lower bound $l_k^{(1)} = \min\{\sqrt{1 + \theta_{k-1}} t_{k-1}, \frac{\delta}{\sqrt{2} L_k}\}$
for AdGD-1 (Eq. (9)). -/
def lowerBound1 (δ t_prev θ_prev L_k : ℝ) : ℝ :=
  if L_k ≤ 0 then Real.sqrt (1 + θ_prev) * t_prev
  else min (Real.sqrt (1 + θ_prev) * t_prev) (δ / (Real.sqrt 2 * L_k))

theorem lowerBound1_def (δ t_prev θ_prev L_k : ℝ) :
    lowerBound1 δ t_prev θ_prev L_k =
      if L_k ≤ 0 then Real.sqrt (1 + θ_prev) * t_prev
      else min (Real.sqrt (1 + θ_prev) * t_prev) (δ / (Real.sqrt 2 * L_k)) := by rfl

@[simp]
theorem lowerBound1_of_pos (δ t_prev θ_prev : ℝ) {L_k : ℝ} (hL : 0 < L_k) :
    lowerBound1 δ t_prev θ_prev L_k =
      min (Real.sqrt (1 + θ_prev) * t_prev) (δ / (Real.sqrt 2 * L_k)) := by
  simp [lowerBound1, hL.not_ge]

@[simp]
theorem lowerBound1_of_nonpos (δ t_prev θ_prev : ℝ) {L_k : ℝ} (hL : L_k ≤ 0) :
    lowerBound1 δ t_prev θ_prev L_k = Real.sqrt (1 + θ_prev) * t_prev := by
  simp [lowerBound1, hL]

/-- Extended upper bound
$u_k^{(1)} = \min\{\sqrt{1 + \theta_{k-1}} t_{k-1},
\frac{1}{L_k} \sqrt{\frac{1}{2}(1 + \frac{\gamma_k}{\|x^k - x^{k-1}\|^2})}\}$
for AdGD-1 (Eq. (10)). -/
def upperBound1 (t_prev θ_prev L_k γ_k dx_norm : ℝ) : ℝ :=
  if L_k ≤ 0 then Real.sqrt (1 + θ_prev) * t_prev
  else min (Real.sqrt (1 + θ_prev) * t_prev)
    ((1 / L_k) * Real.sqrt ((1 / 2) * (1 + γ_k / dx_norm ^ 2)))

theorem upperBound1_def (t_prev θ_prev L_k γ_k dx_norm : ℝ) :
    upperBound1 t_prev θ_prev L_k γ_k dx_norm =
      if L_k ≤ 0 then Real.sqrt (1 + θ_prev) * t_prev
      else min (Real.sqrt (1 + θ_prev) * t_prev)
        ((1 / L_k) * Real.sqrt ((1 / 2) * (1 + γ_k / dx_norm ^ 2))) := by rfl

@[simp]
theorem upperBound1_of_pos (t_prev θ_prev : ℝ) {L_k : ℝ} (hL : 0 < L_k) (γ_k dx_norm : ℝ) :
    upperBound1 t_prev θ_prev L_k γ_k dx_norm =
      min (Real.sqrt (1 + θ_prev) * t_prev)
        ((1 / L_k) * Real.sqrt ((1 / 2) * (1 + γ_k / dx_norm ^ 2))) := by
  simp [upperBound1, hL.not_ge]

@[simp]
theorem upperBound1_of_nonpos (t_prev θ_prev : ℝ) {L_k : ℝ} (hL : L_k ≤ 0) (γ_k dx_norm : ℝ) :
    upperBound1 t_prev θ_prev L_k γ_k dx_norm = Real.sqrt (1 + θ_prev) * t_prev := by
  simp [upperBound1, hL]

/-- Lower bound
$l_k^{(2)} = \min\{\sqrt{\frac{2}{3} + \theta_{k-1}} t_{k-1}, \frac{\delta}{\sqrt{2} L_k}\}$
for AdGD-2 (Eq. (23)). -/
def lowerBound2 (δ t_prev θ_prev L_k : ℝ) : ℝ :=
  if L_k ≤ 0 then Real.sqrt (2 / 3 + θ_prev) * t_prev
  else min (Real.sqrt (2 / 3 + θ_prev) * t_prev) (δ / (Real.sqrt 2 * L_k))

theorem lowerBound2_def (δ t_prev θ_prev L_k : ℝ) :
    lowerBound2 δ t_prev θ_prev L_k =
      if L_k ≤ 0 then Real.sqrt (2 / 3 + θ_prev) * t_prev
      else min (Real.sqrt (2 / 3 + θ_prev) * t_prev) (δ / (Real.sqrt 2 * L_k)) := by rfl

@[simp]
theorem lowerBound2_of_pos (δ t_prev θ_prev : ℝ) {L_k : ℝ} (hL : 0 < L_k) :
    lowerBound2 δ t_prev θ_prev L_k =
      min (Real.sqrt (2 / 3 + θ_prev) * t_prev) (δ / (Real.sqrt 2 * L_k)) := by
  simp [lowerBound2, hL.not_ge]

@[simp]
theorem lowerBound2_of_nonpos (δ t_prev θ_prev : ℝ) {L_k : ℝ} (hL : L_k ≤ 0) :
    lowerBound2 δ t_prev θ_prev L_k = Real.sqrt (2 / 3 + θ_prev) * t_prev := by
  simp [lowerBound2, hL]

/-- Extended upper bound
$u_k^{(2)} = \min\{\sqrt{\frac{2}{3} + \theta_{k-1}} t_{k-1},
\sqrt{\frac{1 + \gamma_k / \|x^k - x^{k-1}\|^2}{[2 t_{k-1}^2 L_k^2 - 1]_+}} t_{k-1}\}$
for AdGD-2 (Eq. (24)). -/
def upperBound2 (t_prev θ_prev L_k γ_k dx_norm : ℝ) : ℝ :=
  if 2 * t_prev ^ 2 * L_k ^ 2 - 1 ≤ 0 then Real.sqrt (2 / 3 + θ_prev) * t_prev
  else min (Real.sqrt (2 / 3 + θ_prev) * t_prev)
    (Real.sqrt ((1 + γ_k / dx_norm ^ 2) / posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) * t_prev)

theorem upperBound2_def (t_prev θ_prev L_k γ_k dx_norm : ℝ) :
    upperBound2 t_prev θ_prev L_k γ_k dx_norm =
      if 2 * t_prev ^ 2 * L_k ^ 2 - 1 ≤ 0 then Real.sqrt (2 / 3 + θ_prev) * t_prev
      else min (Real.sqrt (2 / 3 + θ_prev) * t_prev)
        (Real.sqrt ((1 + γ_k / dx_norm ^ 2) /
          posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) * t_prev) := by
  rfl

@[simp]
theorem upperBound2_of_pos {t_prev θ_prev L_k : ℝ} (h : 0 < 2 * t_prev ^ 2 * L_k ^ 2 - 1)
    (γ_k dx_norm : ℝ) :
    upperBound2 t_prev θ_prev L_k γ_k dx_norm =
      min (Real.sqrt (2 / 3 + θ_prev) * t_prev)
        (Real.sqrt ((1 + γ_k / dx_norm ^ 2) /
          posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) * t_prev) := by
  simp [upperBound2, h.not_ge]

@[simp]
theorem upperBound2_of_nonpos {t_prev θ_prev L_k : ℝ} (h : 2 * t_prev ^ 2 * L_k ^ 2 - 1 ≤ 0)
    (γ_k dx_norm : ℝ) :
    upperBound2 t_prev θ_prev L_k γ_k dx_norm = Real.sqrt (2 / 3 + θ_prev) * t_prev := by
  simp [upperBound2, h]

/-- When $\gamma_k = 0$, the extended AdGD-1 upper bound $u_k^{(1)}$ reduces to the unextended
AdGD-1 stepsize `adgd1Step` (Section 3.1, line 229). -/
@[simp]
theorem upperBound1_zero_gamma (t_prev θ_prev L_k dx_norm : ℝ) :
    upperBound1 t_prev θ_prev L_k 0 dx_norm = adgd1Step t_prev θ_prev L_k := by
  dsimp [upperBound1, adgd1Step]
  split_ifs with hL
  · rfl
  · congr 1
    rw [zero_div, add_zero, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring

/-- When $\gamma_k = 0$, the extended AdGD-2 upper bound $u_k^{(2)}$ reduces to the unextended
AdGD-2 stepsize `adgd2Step` (Section 3.1, line 230). -/
@[simp]
theorem upperBound2_zero_gamma (t_prev θ_prev L_k dx_norm : ℝ) :
    upperBound2 t_prev θ_prev L_k 0 dx_norm = adgd2Step t_prev θ_prev L_k := by
  dsimp [upperBound2, adgd2Step]
  split_ifs with hL
  · rfl
  · congr 1
    rw [zero_div, add_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring

/-- The extended AdGD-1 upper bound $u_k^{(1)}$ is at least the unextended AdGD-1 upper bound when
$\gamma_k \geq 0$ (Section 3.2, line 260). -/
theorem adgd1Step_le_upperBound1 (t_prev θ_prev L_k : ℝ) {γ_k : ℝ} (hγ : 0 ≤ γ_k) (dx_norm : ℝ) :
    adgd1Step t_prev θ_prev L_k ≤ upperBound1 t_prev θ_prev L_k γ_k dx_norm := by
  rw [← upperBound1_zero_gamma t_prev θ_prev L_k dx_norm]
  dsimp [upperBound1]
  split_ifs with hL
  · exact le_rfl
  · push Not at hL
    refine min_le_min_left _ ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    simp only [zero_div, add_zero, mul_one]
    have : 0 ≤ γ_k / dx_norm ^ 2 := div_nonneg hγ (sq_nonneg _)
    linarith

/-- The extended AdGD-2 upper bound $u_k^{(2)}$ is at least the unextended AdGD-2 upper bound when
$\gamma_k \geq 0$ and $t_{k-1} \geq 0$. -/
theorem adgd2Step_le_upperBound2 {t_prev : ℝ} (ht : 0 ≤ t_prev) (θ_prev L_k : ℝ)
    {γ_k : ℝ} (hγ : 0 ≤ γ_k) (dx_norm : ℝ) :
    adgd2Step t_prev θ_prev L_k ≤ upperBound2 t_prev θ_prev L_k γ_k dx_norm := by
  rw [← upperBound2_zero_gamma t_prev θ_prev L_k dx_norm]
  dsimp [upperBound2]
  split_ifs with hL
  · exact le_rfl
  · refine min_le_min_left _ ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) ht
    refine div_le_div_of_nonneg_right ?_ (posPart_nonneg _)
    simp only [zero_div, add_zero]
    have : 0 ≤ γ_k / dx_norm ^ 2 := div_nonneg hγ (sq_nonneg _)
    linarith

/-- Key inequality comparing the second terms of $l_k^{(1)}$ and $u_k^{(1)}$ (lines 395–397):
for $\delta \leq 1$, $L_k > 0$, and $\gamma_k \geq 0$,
$\frac{\delta}{\sqrt{2} L_k} \leq \frac{1}{\sqrt{2} L_k} \leq
\frac{1}{L_k}\sqrt{\frac{1}{2}(1 + \frac{\gamma_k}{\|x^k - x^{k-1}\|^2})}$. -/
theorem div_sqrt_two_le_upperBound1_second_branch {δ L_k γ_k : ℝ} (hδ : δ ≤ 1) (hL : 0 < L_k)
    (hγ : 0 ≤ γ_k) (dx_norm : ℝ) :
    δ / (Real.sqrt 2 * L_k) ≤
      (1 / L_k) * Real.sqrt ((1 / 2) * (1 + γ_k / dx_norm ^ 2)) := by
  have h1 : δ / (Real.sqrt 2 * L_k) ≤ 1 / (Real.sqrt 2 * L_k) :=
    div_le_div_of_nonneg_right hδ (by positivity)
  have h2 : 1 / (Real.sqrt 2 * L_k) = (1 / L_k) * Real.sqrt ((1 / 2) * 1) := by
    rw [mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  refine h1.trans (h2.trans_le ?_)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have : 0 ≤ γ_k / dx_norm ^ 2 := div_nonneg hγ (sq_nonneg _)
  linarith

/-- Strict form of `div_sqrt_two_le_upperBound1_second_branch` when $\delta < 1$
(lines 396, 406). -/
theorem div_sqrt_two_lt_upperBound1_second_branch {δ L_k γ_k : ℝ} (hδ : δ < 1) (hL : 0 < L_k)
    (hγ : 0 ≤ γ_k) (dx_norm : ℝ) :
    δ / (Real.sqrt 2 * L_k) <
      (1 / L_k) * Real.sqrt ((1 / 2) * (1 + γ_k / dx_norm ^ 2)) := by
  have h1 : δ / (Real.sqrt 2 * L_k) < 1 / (Real.sqrt 2 * L_k) :=
    div_lt_div_of_pos_right hδ (by positivity)
  exact h1.trans_le (div_sqrt_two_le_upperBound1_second_branch le_rfl hL hγ dx_norm)

/-- Nonemptiness of the extended AdGD-1 stepsize interval: $l_k^{(1)} \leq u_k^{(1)}$ whenever
$\delta \leq 1$ and $\gamma_k \geq 0$ (Section 3.1, line 243). -/
theorem lowerBound1_le_upperBound1 {δ : ℝ} (hδ : δ ≤ 1) (t_prev θ_prev L_k : ℝ)
    {γ_k : ℝ} (hγ : 0 ≤ γ_k) (dx_norm : ℝ) :
    lowerBound1 δ t_prev θ_prev L_k ≤ upperBound1 t_prev θ_prev L_k γ_k dx_norm := by
  dsimp [lowerBound1, upperBound1]
  split_ifs with hL
  · exact le_rfl
  · push Not at hL
    exact min_le_min_left _ (div_sqrt_two_le_upperBound1_second_branch hδ hL hγ dx_norm)

/-- Key inequality comparing the second terms of $l_k^{(2)}$ and $u_k^{(2)}$ (lines 877, 887):
for $\delta < 1$, $t_{k-1} > 0$, $L_k > 0$, $2 t_{k-1}^2 L_k^2 - 1 > 0$, and $\gamma_k \geq 0$,
$\frac{\delta}{\sqrt{2} L_k} < \sqrt{\frac{1 + \gamma_k / \|x^k - x^{k-1}\|^2}
{[2 t_{k-1}^2 L_k^2 - 1]_+}} t_{k-1}$. -/
theorem div_sqrt_two_lt_upperBound2_second_branch {δ t_prev L_k γ_k : ℝ} (hδ : δ < 1)
    (ht : 0 < t_prev) (hL : 0 < L_k) (hpos : 0 < 2 * t_prev ^ 2 * L_k ^ 2 - 1)
    (hγ : 0 ≤ γ_k) (dx_norm : ℝ) :
    δ / (Real.sqrt 2 * L_k) <
      Real.sqrt ((1 + γ_k / dx_norm ^ 2) / posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) * t_prev := by
  have h1 : δ / (Real.sqrt 2 * L_k) < 1 / (Real.sqrt 2 * L_k) :=
    div_lt_div_of_pos_right hδ (by positivity)
  have h2 := adgd1_second_branch_lt_adgd2_second_branch ht hL hpos
  have h3 : t_prev / Real.sqrt (posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) ≤
      Real.sqrt ((1 + γ_k / dx_norm ^ 2) / posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) * t_prev := by
    rw [Real.sqrt_div (by positivity : 0 ≤ 1 + γ_k / dx_norm ^ 2)]
    rw [div_mul_eq_mul_div, mul_comm _ t_prev]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (1 + γ_k / dx_norm ^ 2) := by
      have : 0 ≤ γ_k / dx_norm ^ 2 := div_nonneg hγ (sq_nonneg _)
      exact Real.one_le_sqrt.mpr (by linarith)
    exact le_mul_of_one_le_right ht.le hsqrt1
  exact (h1.trans h2).trans_le h3

/-- Nonemptiness of the extended AdGD-2 stepsize interval: $l_k^{(2)} \leq u_k^{(2)}$ whenever
$\delta \leq 1$, $t_{k-1} > 0$, $L_k \geq 0$, and $\gamma_k \geq 0$ (Section 3.1, line 243). -/
theorem lowerBound2_le_upperBound2 {δ t_prev : ℝ} (hδ : δ ≤ 1) (ht : 0 < t_prev)
    (θ_prev : ℝ) {L_k : ℝ} (hL_nonneg : 0 ≤ L_k) {γ_k : ℝ} (hγ : 0 ≤ γ_k) (dx_norm : ℝ) :
    lowerBound2 δ t_prev θ_prev L_k ≤ upperBound2 t_prev θ_prev L_k γ_k dx_norm := by
  dsimp [lowerBound2, upperBound2]
  split_ifs with hL hpos hpos2
  · exact le_rfl
  · exfalso
    have hL0 : L_k = 0 := le_antisymm hL hL_nonneg
    rw [hL0] at hpos
    norm_num at hpos
  · exact min_le_left _ _
  · push Not at hL hpos2
    refine min_le_min_left _ ?_
    have h1 : δ / (Real.sqrt 2 * L_k) ≤ 1 / (Real.sqrt 2 * L_k) :=
      div_le_div_of_nonneg_right hδ (by positivity)
    have h2 := (adgd1_second_branch_lt_adgd2_second_branch ht hL hpos2).le
    have h3 : t_prev / Real.sqrt (posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) ≤
        Real.sqrt ((1 + γ_k / dx_norm ^ 2) / posPart (2 * t_prev ^ 2 * L_k ^ 2 - 1)) * t_prev := by
      rw [Real.sqrt_div (by positivity : 0 ≤ 1 + γ_k / dx_norm ^ 2)]
      rw [div_mul_eq_mul_div, mul_comm _ t_prev]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (1 + γ_k / dx_norm ^ 2) := by
        have : 0 ≤ γ_k / dx_norm ^ 2 := div_nonneg hγ (sq_nonneg _)
        exact Real.one_le_sqrt.mpr (by linarith)
      exact le_mul_of_one_le_right ht.le hsqrt1
    exact (h1.trans h2).trans h3

/-- Trajectory predicate for **Extended AdGD-1** (Section 3.2, Eqs. (9)–(11)):
gradient descent with $\theta_k = t_k / t_{k-1}$ and $t_k \in [l_k^{(1)}, u_k^{(1)}]$ for all
$k \geq 1$. -/
def IsExtAdGD1 (f : E → ℝ) (x : ℕ → E) (t θ γ : ℕ → ℝ) (δ : ℝ) : Prop :=
  IsGDStep f x t ∧ IsStepRatio t θ ∧
    ∀ k : ℕ, 1 ≤ k →
      t k ∈ Icc (lowerBound1 δ (t (k - 1)) (θ (k - 1)) (localLip f x k))
        (upperBound1 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖)

theorem isExtAdGD1_def (f : E → ℝ) (x : ℕ → E) (t θ γ : ℕ → ℝ) (δ : ℝ) :
    IsExtAdGD1 f x t θ γ δ =
      (IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k →
          t k ∈ Icc (lowerBound1 δ (t (k - 1)) (θ (k - 1)) (localLip f x k))
            (upperBound1 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖)) := by
  rfl

@[simp, grind =]
theorem isExtAdGD1_iff {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} :
    IsExtAdGD1 f x t θ γ δ ↔
      IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k →
          t k ∈ Icc (lowerBound1 δ (t (k - 1)) (θ (k - 1)) (localLip f x k))
            (upperBound1 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖) := by
  rfl

/-- Trajectory predicate for **Extended AdGD-2** (Section 3.2, Eqs. (23)–(25)):
gradient descent with $\theta_k = t_k / t_{k-1}$ and $t_k \in [l_k^{(2)}, u_k^{(2)}]$ for all
$k \geq 1$. -/
def IsExtAdGD2 (f : E → ℝ) (x : ℕ → E) (t θ γ : ℕ → ℝ) (δ : ℝ) : Prop :=
  IsGDStep f x t ∧ IsStepRatio t θ ∧
    ∀ k : ℕ, 1 ≤ k →
      t k ∈ Icc (lowerBound2 δ (t (k - 1)) (θ (k - 1)) (localLip f x k))
        (upperBound2 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖)

theorem isExtAdGD2_def (f : E → ℝ) (x : ℕ → E) (t θ γ : ℕ → ℝ) (δ : ℝ) :
    IsExtAdGD2 f x t θ γ δ =
      (IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k →
          t k ∈ Icc (lowerBound2 δ (t (k - 1)) (θ (k - 1)) (localLip f x k))
            (upperBound2 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖)) := by
  rfl

@[simp, grind =]
theorem isExtAdGD2_iff {f : E → ℝ} {x : ℕ → E} {t θ γ : ℕ → ℝ} {δ : ℝ} :
    IsExtAdGD2 f x t θ γ δ ↔
      IsGDStep f x t ∧ IsStepRatio t θ ∧
        ∀ k : ℕ, 1 ≤ k →
          t k ∈ Icc (lowerBound2 δ (t (k - 1)) (θ (k - 1)) (localLip f x k))
            (upperBound2 (t (k - 1)) (θ (k - 1)) (localLip f x k) (γ k) ‖x k - x (k - 1)‖) := by
  rfl

/-- Every **AdGD-0** trajectory is an `IsExtAdGD1` trajectory with
$\delta = 1 / \sqrt{2} \in (0, 1)$ and $\gamma_k = 0$ (since $t_k = l_k^{(1)}$ at
$\delta = 1 / \sqrt{2}$). -/
theorem IsAdGD0.isExtAdGD1 {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} (h : IsAdGD0 f x t θ) :
    IsExtAdGD1 f x t θ (fun _ ↦ 0) (1 / Real.sqrt 2) := by
  refine ⟨h.1, h.2.1, fun k hk ↦ ?_⟩
  have htk := h.2.2 k hk
  have heq : lowerBound1 (1 / Real.sqrt 2) (t (k - 1)) (θ (k - 1)) (localLip f x k) =
      adgd0Step (t (k - 1)) (θ (k - 1)) (localLip f x k) := by
    dsimp [lowerBound1, adgd0Step]
    split_ifs with hL
    · rfl
    · congr 1
      rw [div_div, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
  have hle : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos), one_mul]
    exact Real.one_le_sqrt.mpr (by norm_num)
  rw [htk, ← heq]
  exact ⟨le_rfl, lowerBound1_le_upperBound1 hle _ _ _ le_rfl _⟩

/-- Every **AdGD-1** trajectory is an `IsExtAdGD1` trajectory with $\gamma_k = 0$ for any
$\delta \leq 1$ (since $t_k = u_k^{(1)}$ when $\gamma_k = 0$). -/
theorem IsAdGD1.isExtAdGD1 {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} (h : IsAdGD1 f x t θ)
    {δ : ℝ} (hδ : δ ≤ 1) :
    IsExtAdGD1 f x t θ (fun _ ↦ 0) δ := by
  refine ⟨h.1, h.2.1, fun k hk ↦ ?_⟩
  have htk := h.2.2 k hk
  rw [htk, ← upperBound1_zero_gamma (t (k - 1)) (θ (k - 1)) (localLip f x k) ‖x k - x (k - 1)‖]
  exact ⟨lowerBound1_le_upperBound1 hδ _ _ _ le_rfl _, le_rfl⟩

/-- Every **AdGD-2** trajectory with positive stepsizes is an `IsExtAdGD2` trajectory with
$\gamma_k = 0$ for any $\delta \leq 1$ (since $t_k = u_k^{(2)}$ when $\gamma_k = 0$). -/
theorem IsAdGD2.isExtAdGD2 {f : E → ℝ} {x : ℕ → E} {t θ : ℕ → ℝ} (h : IsAdGD2 f x t θ)
    (ht : ∀ k, 0 < t k) {δ : ℝ} (hδ : δ ≤ 1) :
    IsExtAdGD2 f x t θ (fun _ ↦ 0) δ := by
  refine ⟨h.1, h.2.1, fun k hk ↦ ?_⟩
  have htk := h.2.2 k hk
  rw [htk, ← upperBound2_zero_gamma (t (k - 1)) (θ (k - 1)) (localLip f x k) ‖x k - x (k - 1)‖]
  exact ⟨lowerBound2_le_upperBound2 hδ (ht (k - 1)) _ (localLip_nonneg f x k) le_rfl _, le_rfl⟩

end Papers.arxiv_2607_12478
