module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_14157.TridiagEigenvalueBounds

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Positive Definiteness of $\mathcal{P}_D^t$ and Spectral Polynomials

Foundations for the Schur-complement block-diagonal preconditioner $\mathcal{P}_D^t$ of
Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`, Section 5.2.1), verified under standard Lean
axioms:

1. **Positivity & invertibility of $\mathcal{P}_D^t$**: `posDef_tridiagDiagPrecond_of_isUnit`,
   `posDef_tridiagDiagPrecond`, and `posDef_tridiagDiagPrecond_of_hasFullRowRank`.
2. **Heptagon and golden-ratio polynomials**: `heptagonCubic`, `heptagonCubic_roots_strict_order`,
   `heptagonCubic_roots_eq`, `heptagonCubic_eq_prod`, and `golden_poly_eq_prod`.
3. **Deformed preconditioned cubic (Theorem 12)**: `tridiagPrecondCubic` and localization of all
   three real roots in `tridiagPrecondI₁` (`tridiagPrecondI₁_def`, `mem_tridiagPrecondI₁_iff`),
   `tridiagPrecondI₂` (`tridiagPrecondI₂_def`, `mem_tridiagPrecondI₂_iff`), and
   `tridiagPrecondI₃` (`tridiagPrecondI₃_def`, `mem_tridiagPrecondI₃_iff`) for $\mu \in (0, 1]$
   (`tridiagPrecondCubic_roots_in_intervals`).

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 5.2.1
  (`\label{eq:pre_blockdi_kt}`, Theorem 11, Theorem 12 `\label{thm:bounds_prec_c10}`, lines
  1893–1934).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped MatrixOrder

/-! ### 1. Positive Definiteness of $\mathcal{P}_D^t$ -/

section TridiagDiagPrecondPosDef

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
  [DecidableEq n₁] [DecidableEq n₂]
  {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}

/-- Positive definiteness of $\mathcal{P}_D^t = \mathrm{diag}(A_1, S_{t,1}, S_{t,2})$ when
$A_1 \succ 0$, $A_2, A_3 \succeq 0$, $S_{t,1}$ is invertible, and $\mathcal{T}$ is invertible. -/
theorem posDef_tridiagDiagPrecond_of_isUnit [Fintype n₃] [DecidableEq n₃] (hA₁ : A₁.PosDef)
    (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁))
    (hT : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂)) :
    (tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂).PosDef := by
  have hS₁_pd : (tridiagSchur₁ A₁ A₂ B₁).PosDef :=
    (posSemidef_tridiagSchur₁ B₁ hA₁ hA₂).posDef_iff_isUnit.mpr hS₁
  have hS₂_pd : (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef :=
    (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix_of_posDef_tridiagSchur₁
      hA₁ hA₂ hA₃ hS₁_pd).mpr hT
  rw [tridiagDiagPrecond_def]; exact posDef_blockDiag₃ hA₁ hS₁_pd hS₂_pd

/-- Positive definiteness of $\mathcal{P}_D^t$ when $A_1 \succ 0$, $A_2, A_3 \succeq 0$, $B_1$
has full row rank, and $\mathcal{T}$ is invertible. -/
theorem posDef_tridiagDiagPrecond [Fintype n₃] [DecidableEq n₃] (hA₁ : A₁.PosDef)
    (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank)
    (hT : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂)) :
    (tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂).PosDef :=
  posDef_tridiagDiagPrecond_of_isUnit hA₁ hA₂ hA₃ (posDef_tridiagSchur₁ hA₁ hA₂ hB₁).isUnit hT

/-- Positive definiteness of $\mathcal{P}_D^t$ when $A_1 \succ 0$, $A_2, A_3 \succeq 0$, and
both $B_1$ and $B_2$ have full row rank. -/
theorem posDef_tridiagDiagPrecond_of_hasFullRowRank [Finite n₃] (hA₁ : A₁.PosDef)
    (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank)
    (hB₂ : B₂.HasFullRowRank) :
    (tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂).PosDef := by
  have := Fintype.ofFinite n₃
  classical
  exact posDef_tridiagDiagPrecond hA₁ hA₂ hA₃ hB₁
    (isUnit_tridiagMatrix_of_hasFullRowRank hA₁ hA₂ hA₃ hB₁ hB₂)

end TridiagDiagPrecondPosDef

/-! ### 2. Heptagon Cubic, Golden-Ratio Polynomial, and Deformed Preconditioned Cubic -/

section HeptagonAndPrecondCubics

/-- The heptagon cubic polynomial $\lambda^3 - \lambda^2 - 2\lambda + 1$. -/
noncomputable def heptagonCubic : ℝ[X] :=
  X ^ 3 - X ^ 2 - 2 * X + 1

theorem heptagonCubic_def : heptagonCubic = X ^ 3 - X ^ 2 - 2 * X + 1 := by rfl

@[simp]
theorem eval_heptagonCubic (x : ℝ) :
    heptagonCubic.eval x = x ^ 3 - x ^ 2 - 2 * x + 1 := by
  rw [heptagonCubic_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]

private lemma heptagonCubic_eq_canon :
    heptagonCubic = X ^ 3 + C (-1 : ℝ) * X ^ 2 + C (-2) * X + C 1 := by
  apply Polynomial.funext; intro x; simp; ring

theorem heptagonCubic_monic : heptagonCubic.Monic :=
  heptagonCubic_eq_canon ▸ (cubic_monic_and_natDegree (-1) (-2) 1).1

theorem heptagonCubic_natDegree : heptagonCubic.natDegree = 3 :=
  heptagonCubic_eq_canon ▸ (cubic_monic_and_natDegree (-1) (-2) 1).2

/-- Factorization of the golden-ratio quadratic $X^2 - X - 1$. -/
theorem golden_poly_eq_prod :
    (X ^ 2 - X - 1 : ℝ[X]) =
      (X - C ((1 - Real.sqrt 5) / 2)) * (X - C ((1 + Real.sqrt 5) / 2)) := by
  apply Polynomial.funext; intro x
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_C]; linear_combination hsq5 / 4

/-- Deformed cubic $p_\mu(X) = X^3 + (\mu - 2) X^2 - 2\mu X + 1$ arising in the diagonalized
$3 \times 3$ blocks of $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ when $A_2 = 0$ and $A_3 \succeq 0$. -/
noncomputable def tridiagPrecondCubic (μ : ℝ) : ℝ[X] :=
  X ^ 3 + C (μ - 2) * X ^ 2 - C (2 * μ) * X + 1

theorem tridiagPrecondCubic_def (μ : ℝ) :
    tridiagPrecondCubic μ = X ^ 3 + C (μ - 2) * X ^ 2 - C (2 * μ) * X + 1 := by rfl

@[simp]
theorem eval_tridiagPrecondCubic (μ x : ℝ) :
    (tridiagPrecondCubic μ).eval x = x ^ 3 + (μ - 2) * x ^ 2 - (2 * μ) * x + 1 := by
  rw [tridiagPrecondCubic_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]

@[simp]
theorem tridiagPrecondCubic_one : tridiagPrecondCubic 1 = heptagonCubic := by
  apply Polynomial.funext; intro x; simp; ring

private lemma tridiagPrecondCubic_eq_canon (μ : ℝ) :
    tridiagPrecondCubic μ = X ^ 3 + C (μ - 2) * X ^ 2 + C (-(2 * μ)) * X + C 1 := by
  apply Polynomial.funext; intro x; simp; ring

theorem tridiagPrecondCubic_monic (μ : ℝ) : (tridiagPrecondCubic μ).Monic :=
  tridiagPrecondCubic_eq_canon μ ▸ (cubic_monic_and_natDegree (μ - 2) (-(2 * μ)) 1).1

theorem tridiagPrecondCubic_natDegree (μ : ℝ) : (tridiagPrecondCubic μ).natDegree = 3 :=
  tridiagPrecondCubic_eq_canon μ ▸ (cubic_monic_and_natDegree (μ - 2) (-(2 * μ)) 1).2

private lemma real_cos_three_mul (θ : ℝ) :
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ :=
  Complex.ofReal_injective (by
    simpa [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub] using
      Complex.cos_three_mul (θ : ℂ))

private lemma real_cos_two_mul (θ : ℝ) : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 :=
  Complex.ofReal_injective (by
    simpa [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub] using
      Complex.cos_two_mul (θ : ℂ))

/-- Trigonometric factorization identity for the heptagon cubic:
$(2\cos\theta + 2)(8\cos^3\theta - 4\cos^2\theta - 4\cos\theta + 1) = 2(\cos(3\theta) +
\cos(4\theta))$. -/
theorem heptagonCubic_trig_factor (θ : ℝ) :
    (2 * Real.cos θ + 2) *
        (8 * Real.cos θ ^ 3 - 4 * Real.cos θ ^ 2 - 4 * Real.cos θ + 1) =
      2 * (Real.cos (3 * θ) + Real.cos (4 * θ)) := by
  have h3 := real_cos_three_mul θ
  have h4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, real_cos_two_mul, real_cos_two_mul]; ring
  rw [h3, h4]; ring

private lemma heptagonCubic_eval_two_mul_cos_odd_pi_div_seven {k : ℕ} (hk_odd : Odd k)
    (hk_pos : 0 < k) (hk_lt : k < 7) :
    heptagonCubic.eval (2 * Real.cos ((k : ℝ) * Real.pi / 7)) = 0 := by
  set θ : ℝ := (k : ℝ) * Real.pi / 7
  have hθ_gt : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi := by
    have hk_r : (k : ℝ) < 7 := by exact_mod_cast hk_lt
    dsimp [θ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 7)]; nlinarith [Real.pi_pos]
  have hcos_gt : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ_gt.le, hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
  have hsum : Real.cos (3 * θ) + Real.cos (4 * θ) = 0 := by
    rw [show 4 * θ = -(3 * θ) + (k : ℤ) * Real.pi by dsimp [θ]; push_cast; ring,
      Real.cos_add_int_mul_pi, Real.cos_neg, zpow_natCast, hk_odd.neg_one_pow]
    ring
  have hprod := heptagonCubic_trig_factor θ
  rw [hsum, mul_zero] at hprod
  have hroot := (mul_eq_zero.mp hprod).resolve_left (by linarith)
  rw [eval_heptagonCubic]; linarith

theorem heptagonCubic_isRoot_five_pi_div_seven :
    heptagonCubic.IsRoot (2 * Real.cos (5 * Real.pi / 7)) := by
  rw [Polynomial.IsRoot]
  convert heptagonCubic_eval_two_mul_cos_odd_pi_div_seven (k := 5) (by decide) (by decide)
    (by decide) using 3

theorem heptagonCubic_isRoot_three_pi_div_seven :
    heptagonCubic.IsRoot (2 * Real.cos (3 * Real.pi / 7)) := by
  rw [Polynomial.IsRoot]
  convert heptagonCubic_eval_two_mul_cos_odd_pi_div_seven (k := 3) (by decide) (by decide)
    (by decide) using 3

theorem heptagonCubic_isRoot_pi_div_seven :
    heptagonCubic.IsRoot (2 * Real.cos (Real.pi / 7)) := by
  rw [Polynomial.IsRoot]
  convert heptagonCubic_eval_two_mul_cos_odd_pi_div_seven (k := 1) (by decide) (by decide)
    (by decide) using 3
  norm_num

/-- Strict ordering of the heptagon roots and golden-ratio endpoints:
$-2 < 2\cos(\frac{5\pi}{7}) < \frac{1-\sqrt{5}}{2} < 0 < 2\cos(\frac{3\pi}{7}) < 1 <
\frac{1+\sqrt{5}}{2} < 2\cos(\frac{\pi}{7}) < 2$. -/
theorem heptagonCubic_roots_strict_order :
    (-2 : ℝ) < 2 * Real.cos (5 * Real.pi / 7) ∧
      2 * Real.cos (5 * Real.pi / 7) < (1 - Real.sqrt 5) / 2 ∧
      (1 - Real.sqrt 5) / 2 < 0 ∧
      0 < 2 * Real.cos (3 * Real.pi / 7) ∧
      2 * Real.cos (3 * Real.pi / 7) < 1 ∧
      1 < (1 + Real.sqrt 5) / 2 ∧
      (1 + Real.sqrt 5) / 2 < 2 * Real.cos (Real.pi / 7) ∧
      2 * Real.cos (Real.pi / 7) < 2 := by
  have hpi := Real.pi_pos
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcos5_lo : -1 < Real.cos (5 * Real.pi / 7) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨hpi.le, le_rfl⟩ (by linarith)
  have hcos5_hi : Real.cos (5 * Real.pi / 7) < -1 / 2 := by
    have h23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    rw [← h23]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  have hcos3_lo : 0 < Real.cos (3 * Real.pi / 7) := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  have hcos3_hi : Real.cos (3 * Real.pi / 7) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  have hcos1_lo : (1 + Real.sqrt 5) / 4 < Real.cos (Real.pi / 7) := by
    rw [← Real.cos_pi_div_five]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  have hcos1_hi : Real.cos (Real.pi / 7) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨by positivity, by linarith⟩ (by positivity)
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

theorem heptagonCubic_roots_eq :
    heptagonCubic.roots =
      {2 * Real.cos (5 * Real.pi / 7), 2 * Real.cos (3 * Real.pi / 7),
        2 * Real.cos (Real.pi / 7)} := by
  have hord := heptagonCubic_roots_strict_order
  exact roots_eq_of_three_distinct_lt heptagonCubic_natDegree heptagonCubic_monic.ne_zero
    (by linarith) (by linarith) heptagonCubic_isRoot_five_pi_div_seven
    heptagonCubic_isRoot_three_pi_div_seven heptagonCubic_isRoot_pi_div_seven

theorem heptagonCubic_eq_prod :
    heptagonCubic =
      (X - C (2 * Real.cos (5 * Real.pi / 7))) *
        (X - C (2 * Real.cos (3 * Real.pi / 7))) *
        (X - C (2 * Real.cos (Real.pi / 7))) := by
  have hsp : heptagonCubic.Splits := by
    rw [Polynomial.splits_iff_card_roots, heptagonCubic_roots_eq, heptagonCubic_natDegree]; simp
  have heq := hsp.eq_prod_roots_of_monic heptagonCubic_monic
  rw [heptagonCubic_roots_eq] at heq; simpa [Multiset.insert_eq_cons, mul_assoc] using heq

/-- First interior spectral interval $I_1 = [2\cos(5\pi/7), (1-\sqrt{5})/2)$ in Theorem 12. -/
noncomputable def tridiagPrecondI₁ : Set ℝ :=
  Set.Ico (2 * Real.cos (5 * Real.pi / 7)) ((1 - Real.sqrt 5) / 2)

theorem tridiagPrecondI₁_def :
    tridiagPrecondI₁ = Set.Ico (2 * Real.cos (5 * Real.pi / 7)) ((1 - Real.sqrt 5) / 2) := by
  rfl

@[simp]
theorem mem_tridiagPrecondI₁_iff (x : ℝ) :
    x ∈ tridiagPrecondI₁ ↔ 2 * Real.cos (5 * Real.pi / 7) ≤ x ∧ x < (1 - Real.sqrt 5) / 2 :=
  Iff.rfl

/-- Second interior spectral interval $I_2 = [2\cos(3\pi/7), 1)$ in Theorem 12. -/
noncomputable def tridiagPrecondI₂ : Set ℝ :=
  Set.Ico (2 * Real.cos (3 * Real.pi / 7)) 1

theorem tridiagPrecondI₂_def :
    tridiagPrecondI₂ = Set.Ico (2 * Real.cos (3 * Real.pi / 7)) 1 := by
  rfl

@[simp]
theorem mem_tridiagPrecondI₂_iff (x : ℝ) :
    x ∈ tridiagPrecondI₂ ↔ 2 * Real.cos (3 * Real.pi / 7) ≤ x ∧ x < 1 :=
  Iff.rfl

/-- Third interior spectral interval $I_3 = ((1+\sqrt{5})/2, 2\cos(\pi/7)]$ in Theorem 12. -/
noncomputable def tridiagPrecondI₃ : Set ℝ :=
  Set.Ioc ((1 + Real.sqrt 5) / 2) (2 * Real.cos (Real.pi / 7))

theorem tridiagPrecondI₃_def :
    tridiagPrecondI₃ = Set.Ioc ((1 + Real.sqrt 5) / 2) (2 * Real.cos (Real.pi / 7)) := by
  rfl

@[simp]
theorem mem_tridiagPrecondI₃_iff (x : ℝ) :
    x ∈ tridiagPrecondI₃ ↔ (1 + Real.sqrt 5) / 2 < x ∧ x ≤ 2 * Real.cos (Real.pi / 7) :=
  Iff.rfl

/-- For every $\mu \in (0, 1]$, the deformed cubic $p_\mu(X)$ has exactly three distinct real
roots: one in $I_1$, one in $I_2$, and one in $I_3$. -/
theorem tridiagPrecondCubic_roots_in_intervals {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ ∈ tridiagPrecondI₁ ∧ r₂ ∈ tridiagPrecondI₂ ∧ r₃ ∈ tridiagPrecondI₃ ∧
      (tridiagPrecondCubic μ).roots = {r₁, r₂, r₃} ∧
      (∀ [DecidablePred (· ∈ tridiagPrecondI₁)],
        (tridiagPrecondCubic μ).roots.countP (· ∈ tridiagPrecondI₁) = 1) ∧
      (∀ [DecidablePred (· ∈ tridiagPrecondI₂)],
        (tridiagPrecondCubic μ).roots.countP (· ∈ tridiagPrecondI₂) = 1) ∧
      (∀ [DecidablePred (· ∈ tridiagPrecondI₃)],
        (tridiagPrecondCubic μ).roots.countP (· ∈ tridiagPrecondI₃) = 1) ∧
      ∀ x ∈ (tridiagPrecondCubic μ).roots,
        x ∈ tridiagPrecondI₁ ∪ tridiagPrecondI₂ ∪ tridiagPrecondI₃ := by
  have hord := heptagonCubic_roots_strict_order
  set a₁ := 2 * Real.cos (5 * Real.pi / 7)
  set a₂ := 2 * Real.cos (3 * Real.pi / 7)
  set a₃ := 2 * Real.cos (Real.pi / 7)
  set φ₁ := (1 - Real.sqrt 5) / 2
  set φ₂ := (1 + Real.sqrt 5) / 2
  set p := tridiagPrecondCubic μ
  have hp_split : ∀ x : ℝ, p.eval x = heptagonCubic.eval x + (μ - 1) * x * (x - 2) := fun x ↦ by
    dsimp [p]; simp only [eval_tridiagPrecondCubic, eval_heptagonCubic]; ring
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ₁_sq : φ₁ ^ 2 = φ₁ + 1 := by dsimp [φ₁]; linear_combination hsq5 / 4
  have hφ₂_sq : φ₂ ^ 2 = φ₂ + 1 := by dsimp [φ₂]; linear_combination hsq5 / 4
  have hp_a₁ : p.eval a₁ ≤ 0 := by
    rw [hp_split, show heptagonCubic.eval a₁ = 0 from heptagonCubic_isRoot_five_pi_div_seven,
      zero_add]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : a₁ ≤ 0) (by linarith : a₁ - 2 ≤ 0)]
  have hp_φ₁ : 0 < p.eval φ₁ := by
    have hval : p.eval φ₁ = μ * φ₂ := by
      dsimp [p]; rw [eval_tridiagPrecondCubic]
      calc φ₁ ^ 3 + (μ - 2) * φ₁ ^ 2 - 2 * μ * φ₁ + 1
          = (φ₁ - 2) * (φ₁ + 1) + 1 + μ * ((φ₁ + 1) - 2 * φ₁) := by
            linear_combination (φ₁ + μ - 2) * hφ₁_sq
        _ = μ * φ₂ := by dsimp [φ₁, φ₂]; linear_combination hφ₁_sq
    rw [hval]; exact mul_pos hμ₀ (by linarith)
  have hp_a₂ : 0 ≤ p.eval a₂ := by
    rw [hp_split, show heptagonCubic.eval a₂ = 0 from heptagonCubic_isRoot_three_pi_div_seven,
      zero_add]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a₂) (by linarith : a₂ - 2 ≤ 0)]
  have hp_1 : p.eval 1 < 0 := by dsimp [p]; rw [eval_tridiagPrecondCubic]; linarith
  have hp_φ₂ : p.eval φ₂ < 0 := by
    have hval : p.eval φ₂ = μ * φ₁ := by
      dsimp [p]; rw [eval_tridiagPrecondCubic]
      calc φ₂ ^ 3 + (μ - 2) * φ₂ ^ 2 - 2 * μ * φ₂ + 1
          = (φ₂ - 2) * (φ₂ + 1) + 1 + μ * ((φ₂ + 1) - 2 * φ₂) := by
            linear_combination (φ₂ + μ - 2) * hφ₂_sq
        _ = μ * φ₁ := by dsimp [φ₁, φ₂]; linear_combination hφ₂_sq
    rw [hval]; exact mul_neg_of_pos_of_neg hμ₀ (by linarith)
  have hp_a₃ : 0 ≤ p.eval a₃ := by
    rw [hp_split, show heptagonCubic.eval a₃ = 0 from heptagonCubic_isRoot_pi_div_seven, zero_add]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a₃) (by linarith : a₃ - 2 ≤ 0)]
  obtain ⟨r₁, hr₁_Icc, hr₁_eval⟩ := polynomial_exists_root_Icc_of_mul_nonpos p
    hord.2.1.le (mul_nonpos_of_nonpos_of_nonneg hp_a₁ hp_φ₁.le)
  have hr₁_mem : r₁ ∈ tridiagPrecondI₁ := mem_tridiagPrecondI₁_iff _ |>.mpr
    ⟨hr₁_Icc.1, lt_of_le_of_ne hr₁_Icc.2 fun h0 ↦ by rw [h0] at hr₁_eval; linarith⟩
  obtain ⟨r₂, hr₂_Icc, hr₂_eval⟩ := polynomial_exists_root_Icc_of_mul_nonpos p
    hord.2.2.2.2.1.le (mul_nonpos_of_nonneg_of_nonpos hp_a₂ hp_1.le)
  have hr₂_mem : r₂ ∈ tridiagPrecondI₂ := mem_tridiagPrecondI₂_iff _ |>.mpr
    ⟨hr₂_Icc.1, lt_of_le_of_ne hr₂_Icc.2 fun h0 ↦ by rw [h0] at hr₂_eval; linarith⟩
  obtain ⟨r₃, hr₃_Icc, hr₃_eval⟩ := polynomial_exists_root_Icc_of_mul_nonpos p
    hord.2.2.2.2.2.2.1.le (mul_nonpos_of_nonpos_of_nonneg hp_φ₂.le hp_a₃)
  have hr₃_mem : r₃ ∈ tridiagPrecondI₃ := mem_tridiagPrecondI₃_iff _ |>.mpr
    ⟨lt_of_le_of_ne hr₃_Icc.1 fun h0 ↦ by rw [← h0] at hr₃_eval; linarith, hr₃_Icc.2⟩
  have hroots := roots_eq_of_three_distinct_lt (tridiagPrecondCubic_natDegree μ)
    (tridiagPrecondCubic_monic μ).ne_zero
    (by linarith [hr₁_Icc.2, hr₂_Icc.1])
    (by linarith [hr₂_Icc.2, hr₃_Icc.1])
    hr₁_eval hr₂_eval hr₃_eval
  have hr₁_bd := (mem_tridiagPrecondI₁_iff r₁).mp hr₁_mem
  have hr₂_bd := (mem_tridiagPrecondI₂_iff r₂).mp hr₂_mem
  have hr₃_bd := (mem_tridiagPrecondI₃_iff r₃).mp hr₃_mem
  dsimp only [a₁, a₂, a₃, φ₁, φ₂] at hord
  refine ⟨r₁, r₂, r₃, hr₁_mem, hr₂_mem, hr₃_mem, hroots, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons, ← Multiset.cons_zero,
      Multiset.countP_cons_of_pos _ hr₁_mem,
      Multiset.countP_cons_of_neg _ (by rw [mem_tridiagPrecondI₁_iff]; rintro ⟨_, h⟩; linarith),
      Multiset.countP_cons_of_neg _ (by rw [mem_tridiagPrecondI₁_iff]; rintro ⟨_, h⟩; linarith),
      Multiset.countP_zero]
  · intro _
    rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons, ← Multiset.cons_zero,
      Multiset.countP_cons_of_neg _ (by rw [mem_tridiagPrecondI₂_iff]; rintro ⟨h, _⟩; linarith),
      Multiset.countP_cons_of_pos _ hr₂_mem,
      Multiset.countP_cons_of_neg _ (by rw [mem_tridiagPrecondI₂_iff]; rintro ⟨_, h⟩; linarith),
      Multiset.countP_zero]
  · intro _
    rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons, ← Multiset.cons_zero,
      Multiset.countP_cons_of_neg _ (by rw [mem_tridiagPrecondI₃_iff]; rintro ⟨h, _⟩; linarith),
      Multiset.countP_cons_of_neg _ (by rw [mem_tridiagPrecondI₃_iff]; rintro ⟨h, _⟩; linarith),
      Multiset.countP_cons_of_pos _ hr₃_mem, Multiset.countP_zero]
  · intro x hx
    rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [Or.inl (Or.inl hr₁_mem), Or.inl (Or.inr hr₂_mem), Or.inr hr₃_mem]

end HeptagonAndPrecondCubics

end Papers.arxiv_2605_14157
