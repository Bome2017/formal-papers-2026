module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A fixed-point iteration
   method for the number Pi with arbitrary odd order of convergence based on the sine function",
   arXiv:2603.15680 (v1), https://arxiv.org/abs/2603.15680. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Calculus.IteratedDifferentiable
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sine-Based Fixed-Point Function for $\pi$ and Higher Derivatives

Formalizes the family of sine-based fixed-point iteration functions
$$S_P(x) = x + \sum_{k=1}^{P} \left(\prod_{\ell=1}^{k-1} \frac{2\ell - 1}{2\ell}\right)
  \frac{\sin(x)^{2k-1}}{2k-1}$$
for $P \ge 1$ and evaluates $S_P$ and its derivatives up to order $2P+1$ at the fixed point
$x = \pi$.

## Main declarations

- `Papers.arxiv_2603_15680.oddEvenProd`: the partial Wallis-type rational product
  $\prod_{\ell=1}^{m} \frac{2\ell - 1}{2\ell}$.
- `Papers.arxiv_2603_15680.coeff`: the truncated $\arcsin$ series coefficient
  $c_k = \frac{1}{2k-1}\prod_{\ell=1}^{k-1} \frac{2\ell - 1}{2\ell}$.
- `Papers.arxiv_2603_15680.fixedPointFun`: the fixed-point map $S_P : \mathbb{R} \to \mathbb{R}$.
- `Papers.arxiv_2603_15680.oddProd`: the odd double-factorial product
  $\prod_{\ell=1}^{P} (2\ell - 1)$.
- `Papers.arxiv_2603_15680.asymptoticErrorConst`: the asymptotic error constant
  $\frac{1}{(2P+1)!}\left(\prod_{\ell=1}^{P} (2\ell - 1)\right)^2$.
- `Papers.arxiv_2603_15680.fixedPointFun_pi`: $S_P(\pi) = \pi$.
- `Papers.arxiv_2603_15680.deriv_fixedPointFun_pi`: $S_P'(\pi) = 0$.
- `Papers.arxiv_2603_15680.iteratedDeriv_two_fixedPointFun`: closed-form second derivative
  $S_P''(x) = -(2P-1)\left(\prod_{\ell=1}^{P-1} \frac{2\ell - 1}{2\ell}\right)\sin(x)^{2P-1}$.
- `Papers.arxiv_2603_15680.iteratedDeriv_fixedPointFun_pi_of_le`: $S_P^{(k)}(\pi) = 0$ for
  $1 \le k \le 2P$.
- `Papers.arxiv_2603_15680.iteratedDeriv_fixedPointFun_pi_top`:
  $S_P^{(2P+1)}(\pi) = \left(\prod_{\ell=1}^{P} (2\ell - 1)\right)^2$.

## Source correspondence

Formalizes Section 1 (definition of $S(x)$ and parts (a) and (b) of the main theorem) and
Sections 2.1–2.2 (fixed-point evaluation, first derivative, second-derivative telescoping
identity via $s_1 - s_2$, and higher derivatives at $\pi$ via the smooth factorization
$\sin(x) = (x - \pi)\,\mathrm{dslope}(\sin, \pi)(x)$ and the general Leibniz rule) of Alois
Schiessl, *A fixed-point iteration method for the number Pi with arbitrary odd order of
convergence based on the sine function* (`arXiv:2603.15680v1`).
-/

@[expose] public section

namespace Papers.arxiv_2603_15680

open Finset Real

/-- Partial rational product $\prod_{\ell=1}^{m} \frac{2\ell - 1}{2\ell}$. -/
noncomputable def oddEvenProd (m : ℕ) : ℝ :=
  ∏ l ∈ Finset.Icc 1 m, ((2 * (l : ℝ) - 1) / (2 * (l : ℝ)))

/-- Truncated $\arcsin$ power series coefficient
$c_k = \left(\prod_{\ell=1}^{k-1} \frac{2\ell - 1}{2\ell}\right) \frac{1}{2k - 1}$. -/
noncomputable def coeff (k : ℕ) : ℝ :=
  oddEvenProd (k - 1) / (2 * (k : ℝ) - 1)

/-- Sine-based fixed-point iteration function
$S_P(x) = x + \sum_{k=1}^{P} c_k \sin(x)^{2k-1}$. -/
noncomputable def fixedPointFun (P : ℕ) (x : ℝ) : ℝ :=
  x + ∑ k ∈ Finset.Icc 1 P, coeff k * Real.sin x ^ (2 * k - 1)

/-- Product of the first $P$ positive odd integers $\prod_{\ell=1}^{P} (2\ell - 1)$. -/
noncomputable def oddProd (P : ℕ) : ℝ :=
  ∏ l ∈ Finset.Icc 1 P, (2 * (l : ℝ) - 1)

/-- Asymptotic error constant $\frac{1}{(2P+1)!} \left(\prod_{\ell=1}^{P} (2\ell - 1)\right)^2$
for the order-$(2P+1)$ fixed-point iteration. -/
noncomputable def asymptoticErrorConst (P : ℕ) : ℝ :=
  (oddProd P) ^ 2 / (((2 * P + 1).factorial : ℝ))

theorem fixedPointFun_def (P : ℕ) (x : ℝ) :
    fixedPointFun P x = x + ∑ k ∈ Finset.Icc 1 P, coeff k * Real.sin x ^ (2 * k - 1) :=
  rfl

theorem oddProd_def (P : ℕ) :
    oddProd P = ∏ l ∈ Finset.Icc 1 P, (2 * (l : ℝ) - 1) :=
  rfl

theorem asymptoticErrorConst_def (P : ℕ) :
    asymptoticErrorConst P = (oddProd P) ^ 2 / (((2 * P + 1).factorial : ℝ)) :=
  rfl

@[simp]
theorem oddEvenProd_zero : oddEvenProd 0 = 1 := by
  simp [oddEvenProd]

theorem oddEvenProd_succ (m : ℕ) :
    oddEvenProd (m + 1) =
      oddEvenProd m * ((2 * ((m + 1 : ℕ) : ℝ) - 1) / (2 * ((m + 1 : ℕ) : ℝ))) := by
  simp only [oddEvenProd]
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (Nat.le_add_left 1 m)]
  rw [Finset.prod_insert (by simp)]
  ring

theorem oddEvenProd_pos (m : ℕ) : 0 < oddEvenProd m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [oddEvenProd_succ]
    refine mul_pos ih (div_pos ?_ ?_)
    · push_cast; linarith
    · push_cast; linarith

theorem oddEvenProd_mul_two_mul {j : ℕ} (hj : 1 ≤ j) :
    oddEvenProd j * (2 * (j : ℝ)) = oddEvenProd (j - 1) * (2 * (j : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_sub_one, oddEvenProd_succ]
  have hne : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  calc
    oddEvenProd m * ((2 * ((m + 1 : ℕ) : ℝ) - 1) / (2 * ((m + 1 : ℕ) : ℝ))) *
        (2 * ((m + 1 : ℕ) : ℝ))
      = oddEvenProd m * ((2 * ((m + 1 : ℕ) : ℝ) - 1) *
          ((2 * ((m + 1 : ℕ) : ℝ)) / (2 * ((m + 1 : ℕ) : ℝ)))) := by ring
    _ = oddEvenProd m * (2 * ((m + 1 : ℕ) : ℝ) - 1) := by rw [div_self hne, mul_one]

@[simp]
theorem oddProd_zero : oddProd 0 = 1 := by
  simp [oddProd]

theorem oddProd_succ (m : ℕ) :
    oddProd (m + 1) = oddProd m * (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
  simp only [oddProd]
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (Nat.le_add_left 1 m)]
  rw [Finset.prod_insert (by simp)]
  ring

theorem oddProd_pos (P : ℕ) : 0 < oddProd P := by
  induction P with
  | zero => simp
  | succ m ih =>
    rw [oddProd_succ]
    refine mul_pos ih ?_
    push_cast; linarith

theorem asymptoticErrorConst_pos (P : ℕ) : 0 < asymptoticErrorConst P := by
  unfold asymptoticErrorConst
  exact div_pos (sq_pos_of_pos (oddProd_pos P)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

@[simp]
theorem coeff_one : coeff 1 = 1 := by
  unfold coeff
  norm_num

private lemma oddEvenProd_one : oddEvenProd 1 = 1 / 2 := by
  have h := oddEvenProd_succ 0
  simp only [oddEvenProd_zero, Nat.zero_add, Nat.cast_one, one_mul] at h
  norm_num at h
  exact h

private lemma oddEvenProd_two : oddEvenProd 2 = 3 / 8 := by
  have h := oddEvenProd_succ 1
  rw [oddEvenProd_one] at h
  norm_num at h
  exact h

private lemma oddEvenProd_three : oddEvenProd 3 = 5 / 16 := by
  have h := oddEvenProd_succ 2
  rw [oddEvenProd_two] at h
  norm_num at h
  exact h

theorem coeff_two : coeff 2 = 1 / 6 := by
  unfold coeff
  rw [show (2 - 1 : ℕ) = 1 from rfl, oddEvenProd_one]
  norm_num

theorem coeff_three : coeff 3 = 3 / 40 := by
  unfold coeff
  rw [show (3 - 1 : ℕ) = 2 from rfl, oddEvenProd_two]
  norm_num

theorem coeff_four : coeff 4 = 5 / 112 := by
  unfold coeff
  rw [show (4 - 1 : ℕ) = 3 from rfl, oddEvenProd_three]
  norm_num

theorem coeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < coeff k := by
  unfold coeff
  refine div_pos (oddEvenProd_pos _) ?_
  have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  linarith

/-- Smoothness of the fixed-point function $S_P$ on $\mathbb{R}$. -/
theorem contDiff_fixedPointFun (P : ℕ) : ContDiff ℝ ⊤ (fixedPointFun P) := by
  unfold fixedPointFun
  refine contDiff_id.add (ContDiff.sum fun k _ => ?_)
  exact contDiff_const.mul (Real.contDiff_sin.pow _)

/-- Part (a) of the main theorem: $\pi$ is a fixed point of $S_P$, i.e., $S_P(\pi) = \pi$. -/
@[simp]
theorem fixedPointFun_pi (P : ℕ) : fixedPointFun P Real.pi = Real.pi := by
  unfold fixedPointFun
  suffices h : ∑ k ∈ Finset.Icc 1 P, coeff k * Real.sin Real.pi ^ (2 * k - 1) = 0 by
    rw [h, add_zero]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hpow : 2 * k - 1 ≠ 0 := by omega
  rw [Real.sin_pi, zero_pow hpow, mul_zero]

/-- Explicit formula for the first derivative $S_P'(x)$ for all $x \in \mathbb{R}$. -/
theorem deriv_fixedPointFun (P : ℕ) (x : ℝ) :
    deriv (fixedPointFun P) x =
      1 + ∑ k ∈ Finset.Icc 1 P,
        oddEvenProd (k - 1) * (Real.sin x ^ (2 * k - 2) * Real.cos x) := by
  have hterm : ∀ k ∈ Finset.Icc 1 P,
      HasDerivAt (fun y : ℝ => coeff k * Real.sin y ^ (2 * k - 1))
        (oddEvenProd (k - 1) * (Real.sin x ^ (2 * k - 2) * Real.cos x)) x := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hpow_eq : (2 * k - 1 - 1) = 2 * k - 2 := by omega
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      have : 1 ≤ 2 * k := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    have hne : (2 * (k : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
      linarith
    have hsin_pow : HasDerivAt (fun y : ℝ => Real.sin y ^ (2 * k - 1))
        (((2 * k - 1 : ℕ) : ℝ) * Real.sin x ^ (2 * k - 1 - 1) * Real.cos x) x :=
      (Real.hasDerivAt_sin x).pow (2 * k - 1)
    convert hsin_pow.const_mul (coeff k) using 1
    rw [hpow_eq, hcast]
    unfold coeff
    symm
    calc
      oddEvenProd (k - 1) / (2 * (k : ℝ) - 1) *
          ((2 * (k : ℝ) - 1) * Real.sin x ^ (2 * k - 2) * Real.cos x)
        = oddEvenProd (k - 1) * ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 1)) *
            (Real.sin x ^ (2 * k - 2) * Real.cos x) := by ring
      _ = oddEvenProd (k - 1) * (Real.sin x ^ (2 * k - 2) * Real.cos x) := by
          rw [div_self hne, mul_one]
  have hsum : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.Icc 1 P, coeff k * Real.sin y ^ (2 * k - 1))
      (∑ k ∈ Finset.Icc 1 P,
        oddEvenProd (k - 1) * (Real.sin x ^ (2 * k - 2) * Real.cos x)) x := by
    convert HasDerivAt.sum hterm using 1
    ext y
    simp
  exact ((hasDerivAt_id x).fun_add hsum).deriv

/-- The first derivative of $S_P$ vanishes at $\pi$ for every $P \ge 1$. -/
@[simp]
theorem deriv_fixedPointFun_pi {P : ℕ} (hP : 1 ≤ P) :
    deriv (fixedPointFun P) Real.pi = 0 := by
  rw [deriv_fixedPointFun, ← Finset.insert_Icc_add_one_left_eq_Icc hP,
    Finset.sum_insert (by simp)]
  have htail : ∑ k ∈ Finset.Icc 2 P,
      oddEvenProd (k - 1) * (Real.sin Real.pi ^ (2 * k - 2) * Real.cos Real.pi) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hpow : 2 * k - 2 ≠ 0 := by omega
    rw [Real.sin_pi, zero_pow hpow, zero_mul, mul_zero]
  rw [show (1 + 1 : ℕ) = 2 by decide, htail]
  simp

/-- First auxiliary sum $s_1(x)$ in the second-derivative decomposition of $S_P''(x)$. -/
noncomputable def secondDerivSum₁ (P : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 P,
    oddEvenProd (k - 1) * ((2 * (k : ℝ) - 2) * Real.sin x ^ (2 * k - 3))

/-- Second auxiliary sum $s_2(x)$ in the second-derivative decomposition of $S_P''(x)$. -/
noncomputable def secondDerivSum₂ (P : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 P,
    oddEvenProd (k - 1) * ((2 * (k : ℝ) - 1) * Real.sin x ^ (2 * k - 1))

private lemma deriv_oddEven_sin_cos (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (fun y : ℝ => oddEvenProd (k - 1) * (Real.sin y ^ (2 * k - 2) * Real.cos y))
      (oddEvenProd (k - 1) * ((2 * (k : ℝ) - 2) * Real.sin x ^ (2 * k - 3)) -
       oddEvenProd (k - 1) * ((2 * (k : ℝ) - 1) * Real.sin x ^ (2 * k - 1))) x := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h1 : (fun y : ℝ => oddEvenProd (1 - 1) * (Real.sin y ^ (2 * 1 - 2) * Real.cos y)) =
        fun y : ℝ => Real.cos y := by
      ext y; simp
    rw [h1]
    convert Real.hasDerivAt_cos x using 1
    simp; ring
  · have hk_ge2 : 2 ≤ k := hk2
    have hsub3 : 2 * k - 2 - 1 = 2 * k - 3 := by omega
    have hexp_split : 2 * k - 1 = (2 * k - 3) + 2 := by omega
    have hcast : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
      have : 2 ≤ 2 * k := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hpow : HasDerivAt (fun y : ℝ => Real.sin y ^ (2 * k - 2))
        (((2 * k - 2 : ℕ) : ℝ) * Real.sin x ^ (2 * k - 2 - 1) * Real.cos x) x :=
      (Real.hasDerivAt_sin x).pow (2 * k - 2)
    have hprod := (hpow.mul (Real.hasDerivAt_cos x)).const_mul (oddEvenProd (k - 1))
    convert hprod using 1
    rw [hsub3, hcast, hexp_split, pow_add]
    have hcos2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
    calc
      oddEvenProd (k - 1) * ((2 * (k : ℝ) - 2) * Real.sin x ^ (2 * k - 3)) -
          oddEvenProd (k - 1) * ((2 * (k : ℝ) - 1) * (Real.sin x ^ (2 * k - 3) * Real.sin x ^ 2))
        = oddEvenProd (k - 1) * ((2 * (k : ℝ) - 2) * Real.sin x ^ (2 * k - 3) *
            (1 - Real.sin x ^ 2) - Real.sin x ^ (2 * k - 3) * Real.sin x ^ 2) := by ring
      _ = oddEvenProd (k - 1) *
            (((2 * (k : ℝ) - 2) * Real.sin x ^ (2 * k - 3) * Real.cos x) * Real.cos x +
              Real.sin x ^ (2 * k - 2) * (-Real.sin x)) := by
          rw [← hcos2, show 2 * k - 2 = (2 * k - 3) + 1 by omega, pow_succ]
          ring

/-- Decomposition $S_P''(x) = s_1(x) - s_2(x)$ of the second derivative. -/
theorem iteratedDeriv_two_fixedPointFun_eq_sub (P : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fixedPointFun P) x = secondDerivSum₁ P x - secondDerivSum₂ P x := by
  have hfn : deriv (fixedPointFun P) = fun y : ℝ =>
      1 + ∑ k ∈ Finset.Icc 1 P,
        oddEvenProd (k - 1) * (Real.sin y ^ (2 * k - 2) * Real.cos y) := by
    ext y; exact deriv_fixedPointFun P y
  rw [iteratedDeriv_succ', hfn, iteratedDeriv_one]
  have hsum : HasDerivAt
      (fun y : ℝ => ∑ k ∈ Finset.Icc 1 P,
        oddEvenProd (k - 1) * (Real.sin y ^ (2 * k - 2) * Real.cos y))
      (∑ k ∈ Finset.Icc 1 P,
        (oddEvenProd (k - 1) * ((2 * (k : ℝ) - 2) * Real.sin x ^ (2 * k - 3)) -
         oddEvenProd (k - 1) * ((2 * (k : ℝ) - 1) * Real.sin x ^ (2 * k - 1)))) x := by
    convert HasDerivAt.sum fun k hk => deriv_oddEven_sin_cos k (Finset.mem_Icc.mp hk).1 x using 1
    ext y
    simp
  rw [((hasDerivAt_const x (1 : ℝ)).fun_add hsum).deriv, zero_add, Finset.sum_sub_distrib]
  rfl

private lemma secondDerivSum₁_eq {P : ℕ} (hP : 1 ≤ P) (x : ℝ) :
    secondDerivSum₁ P x =
      ∑ j ∈ Finset.Icc 1 (P - 1),
        oddEvenProd (j - 1) * ((2 * (j : ℝ) - 1) * Real.sin x ^ (2 * j - 1)) := by
  unfold secondDerivSum₁
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hP, Finset.sum_insert (by simp)]
  have h0 : oddEvenProd (1 - 1) * ((2 * ((1 : ℕ) : ℝ) - 2) * Real.sin x ^ (2 * 1 - 3)) = 0 := by
    norm_num
  rw [h0, zero_add]
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k - 1 := by omega
    have hexp : 2 * k - 3 = 2 * (k - 1) - 1 := by omega
    have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    have hcast2 : (2 * (k : ℝ) - 2) = 2 * ((k - 1 : ℕ) : ℝ) := by
      rw [hcast1]; ring
    rw [hexp, hcast2, ← mul_assoc, oddEvenProd_mul_two_mul hk1, mul_assoc]

private lemma secondDerivSum₂_eq {P : ℕ} (hP : 1 ≤ P) (x : ℝ) :
    secondDerivSum₂ P x =
      (∑ j ∈ Finset.Icc 1 (P - 1),
        oddEvenProd (j - 1) * ((2 * (j : ℝ) - 1) * Real.sin x ^ (2 * j - 1))) +
      (2 * (P : ℝ) - 1) * oddEvenProd (P - 1) * Real.sin x ^ (2 * P - 1) := by
  unfold secondDerivSum₂
  have hIcc : Finset.Icc 1 P = insert P (Finset.Icc 1 (P - 1)) := by
    have h := Finset.insert_Icc_right_eq_Icc_add_one (Nat.le_add_left 1 (P - 1))
    rw [Nat.sub_add_cancel hP] at h
    exact h.symm
  rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
  congr 1
  ring

/-- Closed-form second derivative formula
$S_P''(x) = -(2P - 1)\left(\prod_{\ell=1}^{P-1} \frac{2\ell - 1}{2\ell}\right)\sin(x)^{2P-1}$
for all $P \ge 1$ and $x \in \mathbb{R}$. -/
theorem iteratedDeriv_two_fixedPointFun {P : ℕ} (hP : 1 ≤ P) (x : ℝ) :
    iteratedDeriv 2 (fixedPointFun P) x =
      -(2 * (P : ℝ) - 1) * oddEvenProd (P - 1) * Real.sin x ^ (2 * P - 1) := by
  rw [iteratedDeriv_two_fixedPointFun_eq_sub, secondDerivSum₁_eq hP, secondDerivSum₂_eq hP]
  ring

/-- The second derivative of $S_P$ vanishes at $\pi$ for every $P \ge 1$. -/
@[simp]
theorem iteratedDeriv_two_fixedPointFun_pi {P : ℕ} (hP : 1 ≤ P) :
    iteratedDeriv 2 (fixedPointFun P) Real.pi = 0 := by
  rw [iteratedDeriv_two_fixedPointFun hP, Real.sin_pi, zero_pow (by omega : 2 * P - 1 ≠ 0),
    mul_zero]

private lemma iteratedDeriv_sub_pow_self (a : ℝ) (n k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (x - a) ^ n) a = if k = n then (n.factorial : ℝ) else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    have hderiv : deriv (fun x : ℝ => (x - a) ^ n) =
        fun x : ℝ => (n : ℝ) * (x - a) ^ (n - 1) := by
      ext x
      simp
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih (n - 1)]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.succ_inj]
      split_ifs with h
      · subst h
        rw [Nat.factorial_succ, Nat.cast_mul]
      · simp

private lemma iteratedDeriv_sub_pow_mul_at {n m : ℕ} (hm : m ≤ n) (a : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ⊤ v) :
    iteratedDeriv m (fun x : ℝ => (x - a) ^ n * v x) a =
      if m = n then (n.factorial : ℝ) * v a else 0 := by
  have hu : IteratedDifferentiableAt ℝ m (fun x : ℝ => (x - a) ^ n) a :=
    ((contDiff_id.sub contDiff_const).pow n).contDiffAt.iteratedDifferentiableAt
  have hv' : IteratedDifferentiableAt ℝ m v a :=
    (hv.contDiffAt.of_le le_top).iteratedDifferentiableAt
  rw [iteratedDeriv_mul_of_iteratedDifferentiableAt hu hv']
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single m]
    · simp [iteratedDeriv_sub_pow_self]
    · intro k hk hne
      rw [iteratedDeriv_sub_pow_self, ite_eq_right hne]
      simp
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkn : k ≠ n := by omega
    rw [iteratedDeriv_sub_pow_self, ite_eq_right hkn]
    simp

private noncomputable def sinSlopePi : ℝ → ℝ := dslope Real.sin Real.pi

private lemma contDiff_sinSlopePi : ContDiff ℝ ⊤ sinSlopePi := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((Real.analyticAt_sin (x := x)).dslope Real.pi).contDiffAt

private lemma sin_eq_sub_pi_mul_sinSlopePi (x : ℝ) :
    Real.sin x = (x - Real.pi) * sinSlopePi x := by
  have h := sub_smul_dslope Real.sin Real.pi x
  rw [smul_eq_mul, Real.sin_pi, sub_zero] at h
  exact h.symm

private lemma sinSlopePi_pi : sinSlopePi Real.pi = -1 := by
  unfold sinSlopePi
  rw [dslope_same, Real.deriv_sin, Real.cos_pi]

private lemma iteratedDeriv_sin_pow_pi {N m : ℕ} (hm : m ≤ N) :
    iteratedDeriv m (fun x : ℝ => Real.sin x ^ N) Real.pi =
      if m = N then (N.factorial : ℝ) * (-1 : ℝ) ^ N else 0 := by
  have hfn : (fun x : ℝ => Real.sin x ^ N) =
      fun x : ℝ => (x - Real.pi) ^ N * (sinSlopePi x ^ N) := by
    ext x
    rw [sin_eq_sub_pi_mul_sinSlopePi x, mul_pow]
  rw [hfn, iteratedDeriv_sub_pow_mul_at hm Real.pi (contDiff_sinSlopePi.pow N), sinSlopePi_pi]

/-- Odd double-factorial identity
$\left(\prod_{\ell=1}^{P-1} \frac{2\ell - 1}{2\ell}\right) \cdot (2P - 1)! =
  \left(\prod_{\ell=1}^{P-1} (2\ell - 1)\right) \cdot \left(\prod_{\ell=1}^{P} (2\ell - 1)\right)$
for every $P \ge 1$. -/
theorem oddEvenProd_mul_factorial {P : ℕ} (hP : 1 ≤ P) :
    oddEvenProd (P - 1) * (((2 * P - 1).factorial : ℝ)) = oddProd (P - 1) * oddProd P := by
  obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => norm_num [oddProd_succ]
  | succ m ih =>
    have hsplit : 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 := by omega
    rw [oddEvenProd_succ, oddProd_succ (m + 1), hsplit, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul]
    have hne : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hcast : (((2 * (m + 1) - 1) + 1 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * (m + 1) := by omega
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub this]
      push_cast; ring
    have hcast2 : (((2 * (m + 1) - 1) + 1 + 1 : ℕ) : ℝ) = 2 * ((m + 2 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_one, hcast]
      push_cast; ring
    rw [hcast2, hcast]
    calc
      oddEvenProd m * ((2 * ((m + 1 : ℕ) : ℝ) - 1) / (2 * ((m + 1 : ℕ) : ℝ))) *
          ((2 * ((m + 2 : ℕ) : ℝ) - 1) * (2 * ((m + 1 : ℕ) : ℝ) *
            (((2 * (m + 1) - 1).factorial : ℝ))))
        = (oddEvenProd m * (((2 * (m + 1) - 1).factorial : ℝ))) *
            (2 * ((m + 1 : ℕ) : ℝ) - 1) * (2 * ((m + 2 : ℕ) : ℝ) - 1) *
            ((2 * ((m + 1 : ℕ) : ℝ)) / (2 * ((m + 1 : ℕ) : ℝ))) := by ring
      _ = (oddProd m * oddProd (m + 1)) * (2 * ((m + 1 : ℕ) : ℝ) - 1) *
            (2 * ((m + 2 : ℕ) : ℝ) - 1) * 1 := by
          rw [ih (by omega), div_self hne]
      _ = oddProd (m + 1) * (oddProd (m + 1) * (2 * ((m + 2 : ℕ) : ℝ) - 1)) := by
          rw [oddProd_succ m]; push_cast; ring

private lemma iteratedDeriv_add_nat (m n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv (m + n) f x = iteratedDeriv m (iteratedDeriv n f) x := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- Part (b) of the main theorem, lower-order branch:
$S_P^{(k)}(\pi) = 0$ for all $1 \le k \le 2P$. -/
theorem iteratedDeriv_fixedPointFun_pi_of_le {P k : ℕ} (hP : 1 ≤ P) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 * P) :
    iteratedDeriv k (fixedPointFun P) Real.pi = 0 := by
  rcases eq_or_lt_of_le hk1 with rfl | hk_ge2
  · rw [iteratedDeriv_one]
    exact deriv_fixedPointFun_pi hP
  · have hk_shift : k = (k - 2) + 2 := by omega
    have h2 : iteratedDeriv 2 (fixedPointFun P) = fun x : ℝ =>
        -(2 * (P : ℝ) - 1) * oddEvenProd (P - 1) * Real.sin x ^ (2 * P - 1) := by
      ext x
      exact iteratedDeriv_two_fixedPointFun hP x
    rw [hk_shift, iteratedDeriv_add_nat, h2, iteratedDeriv_const_mul_field,
      iteratedDeriv_sin_pow_pi (by omega : k - 2 ≤ 2 * P - 1),
      ite_eq_right (by omega : k - 2 ≠ 2 * P - 1), mul_zero]

/-- Part (b) of the main theorem, leading-order branch:
$S_P^{(2P+1)}(\pi) = \left(\prod_{\ell=1}^{P} (2\ell - 1)\right)^2$ for every $P \ge 1$. -/
theorem iteratedDeriv_fixedPointFun_pi_top {P : ℕ} (hP : 1 ≤ P) :
    iteratedDeriv (2 * P + 1) (fixedPointFun P) Real.pi = (oddProd P) ^ 2 := by
  have hk_shift : 2 * P + 1 = (2 * P - 1) + 2 := by omega
  have h2 : iteratedDeriv 2 (fixedPointFun P) = fun x : ℝ =>
      -(2 * (P : ℝ) - 1) * oddEvenProd (P - 1) * Real.sin x ^ (2 * P - 1) := by
    ext x
    exact iteratedDeriv_two_fixedPointFun hP x
  have hodd_pow : (-1 : ℝ) ^ (2 * P - 1) = -1 :=
    Odd.neg_one_pow ⟨P - 1, by omega⟩
  have hcast : ((2 * P - 1 : ℕ) : ℝ) = 2 * (P : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * P)]; push_cast; ring
  rw [hk_shift, iteratedDeriv_add_nat, h2, iteratedDeriv_const_mul_field,
    iteratedDeriv_sin_pow_pi le_rfl, ite_eq_left rfl, hodd_pow]
  calc
    -(2 * (P : ℝ) - 1) * oddEvenProd (P - 1) * ((((2 * P - 1).factorial : ℝ)) * -1)
      = (2 * (P : ℝ) - 1) * (oddEvenProd (P - 1) * (((2 * P - 1).factorial : ℝ))) := by ring
    _ = ((2 * P - 1 : ℕ) : ℝ) * (oddProd (P - 1) * oddProd P) := by
        rw [hcast, oddEvenProd_mul_factorial hP]
    _ = (oddProd P) ^ 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
        rw [Nat.add_sub_cancel, hcast, oddProd_succ]
        push_cast
        ring

/-- Ratio $S_P^{(2P+1)}(\pi) / (2P + 1)!$ equals the asymptotic error constant. -/
theorem iteratedDeriv_fixedPointFun_pi_top_div_factorial {P : ℕ} (hP : 1 ≤ P) :
    iteratedDeriv (2 * P + 1) (fixedPointFun P) Real.pi / (((2 * P + 1).factorial : ℝ)) =
      asymptoticErrorConst P := by
  rw [iteratedDeriv_fixedPointFun_pi_top hP]
  rfl

end Papers.arxiv_2603_15680

end
