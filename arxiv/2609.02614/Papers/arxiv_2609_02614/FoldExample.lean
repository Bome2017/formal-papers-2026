module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# 1D Metastable Fold Potential, Normal Form, and Tipping Scaling Exponents

Section 7 (`\label{sec:1D_fold_example}`) of Chekroun & Lucarini (`arXiv:2609.02614v1`):
potential geometry (`foldDrift`, `foldPotential`, `leftWell`, `saddlePoint`, `rightWell`),
normal form around `xCrit` with $\delta \to 0^+$ root asymptotics (`alphaDelta`), Eyring--Kramers
prefactor (`ekPrefactor`) and barrier (`quasipotentialBarrier`) scalings, and local EWS scalings.
-/

public section
noncomputable section
open Asymptotics Filter Set Topology

namespace Papers.arxiv_2609_02614

/-! ### 1. Potential, Drift, Derivatives, and Critical Point -/

/-- One-dimensional metastable fold drift $b_\epsilon(x) = \epsilon + x - x^3$. -/
@[expose] def foldDrift (ε x : ℝ) : ℝ := ε + x - x ^ 3
/-- Definitional equality for `foldDrift`. -/
lemma foldDrift_def (ε : ℝ) : foldDrift ε = fun x ↦ ε + x - x ^ 3 := rfl
/-- Pointwise evaluation of `foldDrift`. -/
@[simp, grind =] lemma foldDrift_apply (ε x : ℝ) : foldDrift ε x = ε + x - x ^ 3 := rfl
/-- Continuity of `foldDrift ε`. -/
lemma continuous_foldDrift (ε : ℝ) : Continuous (foldDrift ε) := by rw [foldDrift_def]; fun_prop
/-- Smoothness of `foldDrift ε`. -/
lemma contDiff_foldDrift (ε : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (foldDrift ε) :=
  foldDrift_def ε ▸ (contDiff_const.add contDiff_id).sub (contDiff_id.pow 3)
/-- Quartic potential $U_\epsilon(x) = \frac{1}{4} x^4 - \frac{1}{2} x^2 - \epsilon x$. -/
@[expose] def foldPotential (ε x : ℝ) : ℝ := x ^ 4 / 4 - x ^ 2 / 2 - ε * x
/-- Definitional equality for `foldPotential`. -/
lemma foldPotential_def (ε : ℝ) : foldPotential ε = fun x ↦ x ^ 4 / 4 - x ^ 2 / 2 - ε * x := rfl
/-- Pointwise evaluation of `foldPotential`. -/
@[simp, grind =] lemma foldPotential_apply (ε x : ℝ) :
    foldPotential ε x = x ^ 4 / 4 - x ^ 2 / 2 - ε * x := rfl
/-- Continuity of `foldPotential ε`. -/
lemma continuous_foldPotential (ε : ℝ) : Continuous (foldPotential ε) := by
  rw [foldPotential_def]; fun_prop
/-- Smoothness of `foldPotential ε`. -/
lemma contDiff_foldPotential (ε : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (foldPotential ε) :=
  foldPotential_def ε ▸ (((contDiff_id.pow 4).div_const 4).sub
    ((contDiff_id.pow 2).div_const 2)).sub (contDiff_const.mul contDiff_id)
/-- Pointwise derivative $U_\epsilon'(x) = x^3 - x - \epsilon$. -/
theorem hasDerivAt_foldPotential (ε x : ℝ) : HasDerivAt (foldPotential ε) (x ^ 3 - x - ε) x :=
  foldPotential_def ε ▸ ((((hasDerivAt_pow 4 x).div_const 4).sub
    ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_id x).const_mul ε)).congr_deriv (by ring)
/-- First derivative $U_\epsilon'(x) = -b_\epsilon(x)$. -/
theorem deriv_foldPotential (ε x : ℝ) : deriv (foldPotential ε) x = -foldDrift ε x := by
  rw [(hasDerivAt_foldPotential ε x).deriv, foldDrift_apply]; ring
/-- Polynomial form $U_\epsilon'(x) = x^3 - x - \epsilon$. -/
theorem deriv_foldPotential_eq_sub (ε x : ℝ) : deriv (foldPotential ε) x = x ^ 3 - x - ε :=
  (hasDerivAt_foldPotential ε x).deriv
/-- Second derivative $U_\epsilon''(x) = 3 x^2 - 1$. -/
theorem deriv_deriv_foldPotential (ε x : ℝ) :
    deriv (deriv (foldPotential ε)) x = 3 * x ^ 2 - 1 := by
  rw [show deriv (foldPotential ε) = fun y ↦ y ^ 3 - y - ε from
    funext (deriv_foldPotential_eq_sub ε)]
  exact (((hasDerivAt_pow 3 x).sub (hasDerivAt_id x)).sub_const ε).congr_deriv (by ring) |>.deriv
/-- Iterated second derivative `iteratedDeriv 2 (foldPotential ε) x = 3 * x ^ 2 - 1`. -/
theorem iteratedDeriv_two_foldPotential (ε x : ℝ) :
    iteratedDeriv 2 (foldPotential ε) x = 3 * x ^ 2 - 1 := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_deriv_foldPotential]
/-- Derivative of the fold drift $b_\epsilon'(x) = 1 - 3 x^2$. -/
theorem deriv_foldDrift (ε x : ℝ) : deriv (foldDrift ε) x = 1 - 3 * x ^ 2 :=
  foldDrift_def ε ▸ (((hasDerivAt_const x ε).add (hasDerivAt_id x)).sub
    (hasDerivAt_pow 3 x)).deriv.trans (by ring)
/-- Critical fold parameter $\epsilon_c = \frac{2}{3\sqrt{3}}$. -/
@[expose] def epsCrit : ℝ := 2 / (3 * Real.sqrt 3)
/-- Definitional equality for `epsCrit`. -/
lemma epsCrit_def : epsCrit = 2 / (3 * Real.sqrt 3) := rfl
/-- Positivity $0 < \epsilon_c$. -/
theorem epsCrit_pos : 0 < epsCrit := by rw [epsCrit_def]; positivity
/-- Upper bound $\epsilon_c < 1$. -/
theorem epsCrit_lt_one : epsCrit < 1 := by
  rw [epsCrit_def, div_lt_one (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
/-- Critical fold collision point $x_c = -\frac{1}{\sqrt{3}}$. -/
@[expose] def xCrit : ℝ := -(1 / Real.sqrt 3)
/-- Definitional equality for `xCrit`. -/
lemma xCrit_def : xCrit = -(1 / Real.sqrt 3) := rfl
/-- Negativity $x_c < 0$. -/
theorem xCrit_neg : xCrit < 0 := by rw [xCrit_def]; exact neg_neg_of_pos (by positivity)
/-- Square $x_c^2 = 1/3$. -/
theorem xCrit_sq : xCrit ^ 2 = 1 / 3 := by
  rw [xCrit_def, neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
/-- Strict separation $x_c < 1/\sqrt{3}$. -/
theorem xCrit_lt_inv_sqrt_three : xCrit < 1 / Real.sqrt 3 := lt_trans xCrit_neg (by positivity)
/-- Double root at $(\epsilon_c, x_c)$: $b_{\epsilon_c}=U_{\epsilon_c}'=U_{\epsilon_c}''=0$. -/
theorem foldPotential_deriv_xCrit :
    foldDrift epsCrit xCrit = 0 ∧ deriv (foldPotential epsCrit) xCrit = 0 ∧
      deriv (deriv (foldPotential epsCrit)) xCrit = 0 := by
  have hd : foldDrift epsCrit xCrit = 0 := by
    rw [foldDrift_apply, show xCrit ^ 3 = xCrit ^ 2 * xCrit by ring, xCrit_sq, epsCrit_def,
      xCrit_def]; ring
  exact ⟨hd, by rw [deriv_foldPotential, hd, neg_zero],
    by rw [deriv_deriv_foldPotential, xCrit_sq]; ring⟩

private lemma xCrit_ids : (1 / Real.sqrt 3) ^ 2 = 1 / 3 ∧ xCrit ^ 3 - xCrit - epsCrit = 0 ∧
    3 * xCrit ^ 2 - 1 = 0 ∧ 3 * xCrit + Real.sqrt 3 = 0 := by
  refine ⟨by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)],
    by linarith [foldPotential_deriv_xCrit.2.1, deriv_foldPotential_eq_sub epsCrit xCrit],
    by linarith [foldPotential_deriv_xCrit.2.2, deriv_deriv_foldPotential epsCrit xCrit], ?_⟩
  rw [xCrit_def]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! ### 2. Equilibria, Ordering, Cubic Factorization, and Well Geometry -/

private lemma exists_root_Ioo {ε a b : ℝ} (hab : a < b)
    (h0 : (a ^ 3 - a - ε < 0 ∧ 0 < b ^ 3 - b - ε) ∨
      (0 < a ^ 3 - a - ε ∧ b ^ 3 - b - ε < 0)) :
    ∃ x ∈ Ioo a b, foldDrift ε x = 0 := by
  have hc : Continuous (fun x : ℝ ↦ x ^ 3 - x - ε) := by fun_prop
  rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    [obtain ⟨x, hx, h⟩ := intermediate_value_Icc hab.le hc.continuousOn ⟨ha.le, hb.le⟩;
     obtain ⟨x, hx, h⟩ := intermediate_value_Icc' hab.le hc.continuousOn ⟨hb.le, ha.le⟩] <;>
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun e ↦ by subst e; linarith,
      lt_of_le_of_ne hx.2 fun e ↦ by subst e; linarith⟩, by rw [foldDrift_apply]; linarith⟩

private lemma inv_sqrt_three_lt_one : 1 / Real.sqrt 3 < 1 :=
  (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr <|
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
private lemma exists_leftWell {ε : ℝ} (hε : |ε| < epsCrit) :
    ∃ x ∈ Ioo (-2) xCrit, foldDrift ε x = 0 :=
  exists_root_Ioo (by rw [xCrit_def]; linarith [inv_sqrt_three_lt_one]) <| Or.inl
    ⟨by linarith [(abs_lt.mp hε).1, epsCrit_lt_one],
     by linarith [xCrit_ids.2.1, (abs_lt.mp hε).2]⟩
private lemma exists_saddlePoint {ε : ℝ} (hε : |ε| < epsCrit) :
    ∃ x ∈ Ioo xCrit (1 / Real.sqrt 3), foldDrift ε x = 0 :=
  exists_root_Ioo xCrit_lt_inv_sqrt_three <| Or.inr
    ⟨by linarith [xCrit_ids.2.1, (abs_lt.mp hε).2],
     by have := xCrit_ids.2.1; rw [xCrit_def] at this; linarith [(abs_lt.mp hε).1]⟩
private lemma exists_rightWell {ε : ℝ} (hε : |ε| < epsCrit) :
    ∃ x ∈ Ioo (1 / Real.sqrt 3) 2, foldDrift ε x = 0 :=
  exists_root_Ioo (by linarith [inv_sqrt_three_lt_one]) <| Or.inl
    ⟨by have := xCrit_ids.2.1; rw [xCrit_def] at this; linarith [(abs_lt.mp hε).1],
     by linarith [(abs_lt.mp hε).2, epsCrit_lt_one]⟩

/-- Left stable equilibrium $x_-^\epsilon \in (-2, x_c)$ for $|\epsilon| < \epsilon_c$. -/
def leftWell (ε : ℝ) : ℝ := if h : |ε| < epsCrit then Classical.choose (exists_leftWell h) else -1
/-- Intermediate saddle $x_s^\epsilon \in (x_c, 1/\sqrt{3})$ for $|\epsilon| < \epsilon_c$. -/
def saddlePoint (ε : ℝ) : ℝ :=
  if h : |ε| < epsCrit then Classical.choose (exists_saddlePoint h) else 0
/-- Right stable equilibrium $x_+^\epsilon \in (1/\sqrt{3}, 2)$ for $|\epsilon| < \epsilon_c$. -/
def rightWell (ε : ℝ) : ℝ := if h : |ε| < epsCrit then Classical.choose (exists_rightWell h) else 1
/-- Location $x_-^\epsilon \in (-2, x_c)$ and root property $b_\epsilon(x_-^\epsilon) = 0$. -/
theorem leftWell_spec {ε : ℝ} (hε : |ε| < epsCrit) :
    leftWell ε ∈ Ioo (-2) xCrit ∧ foldDrift ε (leftWell ε) = 0 := by
  dsimp only [leftWell]; split_ifs; exact Classical.choose_spec (exists_leftWell hε)
/-- Location $x_s^\epsilon \in (x_c, 1/\sqrt{3})$ and root $b_\epsilon(x_s^\epsilon) = 0$. -/
theorem saddlePoint_spec {ε : ℝ} (hε : |ε| < epsCrit) :
    saddlePoint ε ∈ Ioo xCrit (1 / Real.sqrt 3) ∧ foldDrift ε (saddlePoint ε) = 0 := by
  dsimp only [saddlePoint]; split_ifs; exact Classical.choose_spec (exists_saddlePoint hε)
/-- Location $x_+^\epsilon \in (1/\sqrt{3}, 2)$ and root $b_\epsilon(x_+^\epsilon) = 0$. -/
theorem rightWell_spec {ε : ℝ} (hε : |ε| < epsCrit) :
    rightWell ε ∈ Ioo (1 / Real.sqrt 3) 2 ∧ foldDrift ε (rightWell ε) = 0 := by
  dsimp only [rightWell]; split_ifs; exact Classical.choose_spec (exists_rightWell hε)
/-- Strict ordering $x_-^\epsilon < x_c < x_s^\epsilon < 1/\sqrt{3} < x_+^\epsilon$. -/
theorem leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell {ε : ℝ} (hε : |ε| < epsCrit) :
    leftWell ε < xCrit ∧ xCrit < saddlePoint ε ∧
      saddlePoint ε < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < rightWell ε :=
  ⟨(leftWell_spec hε).1.2, (saddlePoint_spec hε).1.1,
    (saddlePoint_spec hε).1.2, (rightWell_spec hε).1.1⟩

private lemma foldDeriv_inj_helpers (ε : ℝ) :
    StrictMonoOn (deriv (foldPotential ε)) (Iic xCrit) ∧
      StrictAntiOn (deriv (foldPotential ε)) (Icc xCrit (1 / Real.sqrt 3)) ∧
      StrictMonoOn (deriv (foldPotential ε)) (Ici (1 / Real.sqrt 3)) := by
  have hc := (contDiff_foldPotential ε 2).continuous_deriv one_le_two; have := xCrit_ids.1
  refine ⟨strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn fun x hx ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn fun x hx ↦ ?_⟩ <;>
    rw [deriv_deriv_foldPotential]
  · rw [interior_Iic] at hx; nlinarith [xCrit_neg, xCrit_sq, show x < xCrit from hx]
  · rw [interior_Icc] at hx
    linarith [sq_lt_sq' (xCrit_def ▸ hx.1 : -(1 / Real.sqrt 3) < x) hx.2]
  · rw [interior_Ici] at hx
    nlinarith [(by positivity : 0 < 1 / Real.sqrt 3), show 1 / Real.sqrt 3 < x from hx]

/-- Uniqueness of the equilibrium in $(-\infty, x_c]$. -/
theorem leftWell_eq_of_le_xCrit {ε x : ℝ} (hε : |ε| < epsCrit) (hx : x ≤ xCrit)
    (hroot : foldDrift ε x = 0) : x = leftWell ε :=
  (foldDeriv_inj_helpers ε).1.injOn hx (leftWell_spec hε).1.2.le
    (by rw [deriv_foldPotential, deriv_foldPotential, hroot, (leftWell_spec hε).2])
/-- Uniqueness of the equilibrium in $[x_c, 1/\sqrt{3}]$. -/
theorem saddlePoint_eq_of_mem_Icc {ε x : ℝ} (hε : |ε| < epsCrit)
    (hx : x ∈ Icc xCrit (1 / Real.sqrt 3)) (hroot : foldDrift ε x = 0) : x = saddlePoint ε :=
  (foldDeriv_inj_helpers ε).2.1.injOn hx
    ⟨(saddlePoint_spec hε).1.1.le, (saddlePoint_spec hε).1.2.le⟩
    (by rw [deriv_foldPotential, deriv_foldPotential, hroot, (saddlePoint_spec hε).2])
/-- Uniqueness of the equilibrium in $[1/\sqrt{3}, \infty)$. -/
theorem rightWell_eq_of_ge {ε x : ℝ} (hε : |ε| < epsCrit) (hx : 1 / Real.sqrt 3 ≤ x)
    (hroot : foldDrift ε x = 0) : x = rightWell ε :=
  (foldDeriv_inj_helpers ε).2.2.injOn hx (rightWell_spec hε).1.1.le
    (by rw [deriv_foldPotential, deriv_foldPotential, hroot, (rightWell_spec hε).2])

/-- Positive curvature $U_\epsilon''(x_-^\epsilon) > 0$ at the left well. -/
theorem deriv_deriv_foldPotential_leftWell_pos {ε : ℝ} (hε : |ε| < epsCrit) :
    0 < deriv (deriv (foldPotential ε)) (leftWell ε) := by
  rw [deriv_deriv_foldPotential]; nlinarith [(leftWell_spec hε).1.2, xCrit_neg, xCrit_sq]
/-- Negative curvature $U_\epsilon''(x_s^\epsilon) < 0$ at the intermediate saddle. -/
theorem deriv_deriv_foldPotential_saddlePoint_neg {ε : ℝ} (hε : |ε| < epsCrit) :
    deriv (deriv (foldPotential ε)) (saddlePoint ε) < 0 := by
  have hs := (saddlePoint_spec hε).1; have := xCrit_ids.1
  rw [deriv_deriv_foldPotential]
  linarith [sq_lt_sq' (xCrit_def ▸ hs.1 : -(1 / Real.sqrt 3) < saddlePoint ε) hs.2]
/-- Positive curvature $U_\epsilon''(x_+^\epsilon) > 0$ at the right well. -/
theorem deriv_deriv_foldPotential_rightWell_pos {ε : ℝ} (hε : |ε| < epsCrit) :
    0 < deriv (deriv (foldPotential ε)) (rightWell ε) := by
  rw [deriv_deriv_foldPotential]; have := xCrit_ids.1
  nlinarith [(by positivity : 0 < 1 / Real.sqrt 3), (rightWell_spec hε).1.1]

/-- Cubic factorization of $U_\epsilon'(x)$ across the three equilibria. -/
theorem foldPotential_deriv_factor {ε : ℝ} (hε : |ε| < epsCrit) (x : ℝ) :
    deriv (foldPotential ε) x = (x - leftWell ε) * (x - saddlePoint ε) * (x - rightWell ε) := by
  set r₁ := leftWell ε; set r₂ := saddlePoint ε; set r₃ := rightWell ε
  have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  have hsq : ∀ a b, foldDrift ε a = 0 → foldDrift ε b = 0 → a ≠ b → a ^ 2 + a * b + b ^ 2 = 1 :=
    fun a b ha hb hne ↦ by
      rw [foldDrift_apply] at ha hb
      have hmul : (a - b) * (a ^ 2 + a * b + b ^ 2 - 1) = 0 := by linear_combination hb - ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))
  have h12 := hsq r₁ r₂ (leftWell_spec hε).2 (saddlePoint_spec hε).2 (by linarith)
  have h23 := hsq r₂ r₃ (saddlePoint_spec hε).2 (rightWell_spec hε).2 (by linarith)
  have hsum : r₁ + r₂ + r₃ = 0 := (mul_eq_zero.mp (by
    linear_combination h12 - h23 : (r₁ - r₃) * (r₁ + r₂ + r₃) = 0)).resolve_left (by linarith)
  have hpair : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = -1 := by linear_combination (r₁ + r₂) * hsum - h12
  have hr₁ : r₁ ^ 3 - r₁ - ε = 0 := by linarith [(leftWell_spec hε).2, foldDrift_apply ε r₁]
  have hprod : r₁ * r₂ * r₃ = ε := by linear_combination hr₁ - r₁ * h12 + r₁ * r₂ * hsum
  rw [deriv_foldPotential_eq_sub]; linear_combination x ^ 2 * hsum - x * hpair + hprod

/-- Strict monotonicity of $U_\epsilon$ on $[x_-^\epsilon, x_s^\epsilon]$. -/
theorem foldPotential_strictMonoOn_left_saddle {ε : ℝ} (hε : |ε| < epsCrit) :
    StrictMonoOn (foldPotential ε) (Icc (leftWell ε) (saddlePoint ε)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_foldPotential ε).continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx; rw [foldPotential_deriv_factor hε]
    have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2))
      (sub_neg.mpr (by linarith [hx.2]))
/-- Strict antitonicity of $U_\epsilon$ on $(-\infty, x_-^\epsilon]$. -/
theorem foldPotential_strictAntiOn_Iic_left {ε : ℝ} (hε : |ε| < epsCrit) :
    StrictAntiOn (foldPotential ε) (Iic (leftWell ε)) :=
  strictAntiOn_of_deriv_neg (convex_Iic _) (continuous_foldPotential ε).continuousOn fun x hx ↦ by
    rw [interior_Iic] at hx; rw [foldPotential_deriv_factor hε]
    have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε; have hxlt : x < leftWell ε := hx
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr hxlt)
      (sub_neg.mpr (by linarith))) (sub_neg.mpr (by linarith))
/-- Strict antitonicity of $U_\epsilon$ on $[x_s^\epsilon, x_+^\epsilon]$. -/
theorem foldPotential_strictAntiOn_saddle_right {ε : ℝ} (hε : |ε| < epsCrit) :
    StrictAntiOn (foldPotential ε) (Icc (saddlePoint ε) (rightWell ε)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_foldPotential ε).continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx; rw [foldPotential_deriv_factor hε]
    have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (by linarith [hx.1])) (sub_pos.mpr hx.1))
      (sub_neg.mpr hx.2)
/-- Strict global minimum of $U_\epsilon$ at $x_-^\epsilon$ on $(-\infty, x_s^\epsilon]$. -/
theorem foldPotential_strictMin_on_Iic_saddle {ε x : ℝ} (hε : |ε| < epsCrit)
    (hx : x ≤ saddlePoint ε) (hne : x ≠ leftWell ε) :
    foldPotential ε (leftWell ε) < foldPotential ε x := by
  have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ foldPotential_strictAntiOn_Iic_left hε h.le le_rfl h)
    fun h ↦ foldPotential_strictMonoOn_left_saddle hε ⟨le_rfl, by linarith⟩ ⟨h.le, hx⟩ h
/-- Strict global maximum of $U_\epsilon$ at $x_s^\epsilon$ on $[x_-^\epsilon, x_+^\epsilon]$. -/
theorem foldPotential_strictMax_on_Icc_wells {ε x : ℝ} (hε : |ε| < epsCrit)
    (hx : x ∈ Icc (leftWell ε) (rightWell ε)) (hne : x ≠ saddlePoint ε) :
    foldPotential ε x < foldPotential ε (saddlePoint ε) := by
  have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  exact (lt_or_gt_of_ne hne).elim
    (fun h ↦ foldPotential_strictMonoOn_left_saddle hε ⟨hx.1, h.le⟩ ⟨by linarith, le_rfl⟩ h)
    fun h ↦ foldPotential_strictAntiOn_saddle_right hε ⟨le_rfl, by linarith⟩ ⟨h.le, hx.2⟩ h

/-! ### 3. Normal Form Around $x_c$ and Fold Root Asymptotics -/

/-- Exact fold normal-form identity around $x_c$. -/
theorem foldPotential_normalForm (δ y : ℝ) :
    foldPotential (epsCrit - δ) (xCrit + y) =
      foldPotential (epsCrit - δ) xCrit + δ * y - (Real.sqrt 3 / 3) * y ^ 3 + y ^ 4 / 4 := by
  have h3 : xCrit + Real.sqrt 3 / 3 = 0 := by linarith [xCrit_ids.2.2.2]
  simp only [foldPotential_apply]
  linear_combination y * xCrit_ids.2.1 + (1 / 2 : ℝ) * y ^ 2 * xCrit_ids.2.2.1 + y ^ 3 * h3
/-- Shifted derivative $U_{\epsilon_c - \delta}'(x_c + y) = \delta - \sqrt{3} y^2 + y^3$. -/
theorem foldPotential_deriv_shifted (δ y : ℝ) :
    deriv (foldPotential (epsCrit - δ)) (xCrit + y) = δ - Real.sqrt 3 * y ^ 2 + y ^ 3 := by
  rw [deriv_foldPotential_eq_sub]
  linear_combination xCrit_ids.2.1 + y * xCrit_ids.2.2.1 + y ^ 2 * xCrit_ids.2.2.2
/-- Leading fold root displacement $\alpha_\delta = \sqrt{\delta / \sqrt{3}}$. -/
@[expose] def alphaDelta (δ : ℝ) : ℝ := Real.sqrt (δ / Real.sqrt 3)
/-- Definitional equality for `alphaDelta`. -/
lemma alphaDelta_def (δ : ℝ) : alphaDelta δ = Real.sqrt (δ / Real.sqrt 3) := rfl
/-- Pointwise evaluation of `alphaDelta`. -/
@[simp, grind =] lemma alphaDelta_apply (δ : ℝ) :
    alphaDelta δ = Real.sqrt (δ / Real.sqrt 3) := rfl
/-- Positivity of `alphaDelta δ` for $\delta > 0$. -/
theorem alphaDelta_pos {δ : ℝ} (hδ : 0 < δ) : 0 < alphaDelta δ := by
  rw [alphaDelta_apply]; positivity
/-- Square identity $\alpha_\delta^2 = \delta / \sqrt{3}$ for $\delta \ge 0$. -/
theorem alphaDelta_sq {δ : ℝ} (hδ : 0 ≤ δ) : alphaDelta δ ^ 2 = δ / Real.sqrt 3 := by
  rw [alphaDelta_apply, Real.sq_sqrt (by positivity)]

private lemma mem_epsCrit_of_delta_mem {δ : ℝ} (hδ : δ ∈ Ioo 0 (2 * epsCrit)) :
    |epsCrit - δ| < epsCrit := abs_lt.mpr ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
private lemma rpow_one_fourth_sq : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
private lemma alphaDelta_eq_div (δ : ℝ) : alphaDelta δ = Real.sqrt δ / (3 : ℝ) ^ ((1 : ℝ) / 4) := by
  rw [alphaDelta_apply, Real.sqrt_div' _ (by positivity), ← rpow_one_fourth_sq,
    Real.sqrt_sq (by positivity)]
private lemma tendsto_sqrt_nhdsGT_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by rw [Real.sqrt_zero])

private lemma root_sub_alphaDelta_isLittleO {r : ℝ → ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (hr : ∀ δ ∈ Ioo 0 (2 * epsCrit),
      foldDrift (epsCrit - δ) (r δ) = 0 ∧ 0 < s * (r δ - xCrit) ∧ r δ - xCrit < 2 / Real.sqrt 3) :
    (fun δ ↦ (r δ - xCrit) - s * alphaDelta δ) =o[𝓝[>] 0] Real.sqrt := by
  have hid : (fun δ : ℝ ↦ δ) =o[𝓝[>] 0] Real.sqrt :=
    isLittleO_of_tendsto' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) h0 ↦
      absurd h0 (Real.sqrt_pos.mpr hδ).ne') <| tendsto_sqrt_nhdsGT_zero.congr'
      (eventually_mem_nhdsWithin.mono fun δ _ ↦ (Real.div_sqrt (x := δ)).symm)
  refine (isBigO_iff.mpr ⟨1, eventually_of_mem (Ioo_mem_nhdsGT (mul_pos two_pos epsCrit_pos))
    fun δ hδ ↦ ?_⟩).trans_isLittleO hid
  obtain ⟨hdr, hu_pos, hy_ub⟩ := hr δ hδ
  set y := r δ - xCrit; set u := s * y; set α := alphaDelta δ
  have h3 : 0 < Real.sqrt 3 := by positivity
  have ha : 0 < α := alphaDelta_pos hδ.1
  have hu2 : u ^ 2 = y ^ 2 := by dsimp [u]; rw [mul_pow, hs, one_mul]
  have hfac1 : y ^ 2 * (Real.sqrt 3 - y) = δ := by
    have h := foldPotential_deriv_shifted δ y
    rw [show xCrit + y = r δ by ring, deriv_foldPotential, hdr, neg_zero] at h; linarith
  have husq : u ^ 2 / Real.sqrt 3 < δ := by
    have hgap : 1 / Real.sqrt 3 < Real.sqrt 3 - y := by
      linarith [show 1 / Real.sqrt 3 + 2 / Real.sqrt 3 = Real.sqrt 3 by
        field_simp [h3.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
    rw [hu2, ← mul_one_div]; exact hfac1 ▸ mul_lt_mul_of_pos_left hgap (hu2 ▸ sq_pos_of_pos hu_pos)
  have hsq3 : Real.sqrt 3 * (u + α) * |u - α| = u ^ 3 := by
    have hm : Real.sqrt 3 * α ^ 2 = δ := by rw [alphaDelta_sq hδ.1.le]; field_simp [h3.ne']
    have h := congrArg abs (show Real.sqrt 3 * ((u + α) * (u - α)) = y ^ 3 by
      rw [show (u + α) * (u - α) = u ^ 2 - α ^ 2 by ring, hu2]; linear_combination hfac1 - hm)
    rwa [abs_mul, abs_mul, abs_of_pos h3, abs_of_pos (by linarith), abs_pow,
      show |y| = u by rw [← Real.sqrt_sq hu_pos.le, hu2, Real.sqrt_sq_eq_abs], ← mul_assoc] at h
  have hmu : u * |u - α| ≤ u * (u ^ 2 / Real.sqrt 3) := by
    have hle : Real.sqrt 3 * (u * |u - α|) ≤ u ^ 3 := by
      have h1 : Real.sqrt 3 * u ≤ Real.sqrt 3 * (u + α) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha.le) h3.le
      nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (u - α)), hsq3]
    calc u * |u - α| ≤ u ^ 3 / Real.sqrt 3 := (le_div_iff₀ h3).mpr (by linarith)
      _ = u * (u ^ 2 / Real.sqrt 3) := by ring
  have habs_s : |s| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hδ.1.le, one_mul,
    show y - s * α = s * (u - α) by dsimp [u]; linear_combination -y * hs, abs_mul, habs_s, one_mul]
  exact ((le_of_mul_le_mul_left hmu hu_pos).trans_lt husq).le

private lemma isEquivalent_of_sub_isLittleO_sqrt {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : (fun δ ↦ f δ - c * alphaDelta δ) =o[𝓝[>] 0] Real.sqrt) :
    f ~[𝓝[>] 0] (fun δ ↦ c * alphaDelta δ) :=
  (IsEquivalent.refl.add_isLittleO
    ((hf.const_mul_right (c := c / (3 : ℝ) ^ ((1 : ℝ) / 4))
      (div_ne_zero hc (by positivity))).congr_right fun δ ↦ by
        rw [alphaDelta_eq_div]; ring)).congr_left
    (Eventually.of_forall fun δ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Asymptotic expansion $x_-^{\epsilon_c - \delta} - x_c = -\alpha_\delta + o(\sqrt{\delta})$. -/
theorem leftWell_sub_xCrit_sub_neg_alphaDelta_isLittleO :
    (fun δ ↦ (leftWell (epsCrit - δ) - xCrit) - (-alphaDelta δ)) =o[𝓝[>] 0] Real.sqrt := by
  simpa using root_sub_alphaDelta_isLittleO (r := fun δ ↦ leftWell (epsCrit - δ)) (s := -1)
    (by norm_num) fun δ hδ ↦ by
      have hs := leftWell_spec (mem_epsCrit_of_delta_mem hδ)
      exact ⟨hs.2, by linarith [hs.1.2], (sub_lt_zero.mpr hs.1.2).trans (by positivity)⟩
/-- Asymptotic equivalence $x_-^{\epsilon_c - \delta} - x_c \sim -\sqrt{\delta / \sqrt{3}}$. -/
theorem leftWell_sub_xCrit_isEquivalent :
    (fun δ ↦ leftWell (epsCrit - δ) - xCrit) ~[𝓝[>] 0] (fun δ ↦ -alphaDelta δ) :=
  (isEquivalent_of_sub_isLittleO_sqrt (c := -1) (by norm_num)
    (by simpa using leftWell_sub_xCrit_sub_neg_alphaDelta_isLittleO)).congr_right
    (Eventually.of_forall fun _ ↦ by ring)
/-- Asymptotic expansion $x_s^{\epsilon_c - \delta} - x_c = \alpha_\delta + o(\sqrt{\delta})$. -/
theorem saddlePoint_sub_xCrit_sub_alphaDelta_isLittleO :
    (fun δ ↦ (saddlePoint (epsCrit - δ) - xCrit) - alphaDelta δ) =o[𝓝[>] 0] Real.sqrt := by
  simpa using root_sub_alphaDelta_isLittleO (r := fun δ ↦ saddlePoint (epsCrit - δ)) (s := 1)
    (one_pow 2) fun δ hδ ↦ by
      have hs := saddlePoint_spec (mem_epsCrit_of_delta_mem hδ)
      exact ⟨hs.2, by linarith [hs.1.1], by
        have := hs.1.2; rw [xCrit_def]
        linarith [show 2 / Real.sqrt 3 = 1 / Real.sqrt 3 + 1 / Real.sqrt 3 by ring]⟩
/-- Asymptotic equivalence $x_s^{\epsilon_c - \delta} - x_c \sim \sqrt{\delta / \sqrt{3}}$. -/
theorem saddlePoint_sub_xCrit_isEquivalent :
    (fun δ ↦ saddlePoint (epsCrit - δ) - xCrit) ~[𝓝[>] 0] alphaDelta :=
  (isEquivalent_of_sub_isLittleO_sqrt (c := 1) one_ne_zero
    (by simpa using saddlePoint_sub_xCrit_sub_alphaDelta_isLittleO)).congr_right
    (Eventually.of_forall fun _ ↦ by ring)

private lemma tendsto_root_div_sqrt {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : f ~[𝓝[>] 0] (fun δ ↦ c * alphaDelta δ)) :
    Tendsto (fun δ ↦ f δ / Real.sqrt δ) (𝓝[>] 0) (𝓝 (c * (3 : ℝ) ^ (-((1 : ℝ) / 4)))) := by
  have hm := ((isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
    mul_ne_zero hc (alphaDelta_pos hδ).ne')).mp hf).const_mul (c * (3 : ℝ) ^ (-((1 : ℝ) / 4)))
  rw [mul_one] at hm
  refine hm.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_)
  dsimp only [Pi.div_apply]; rw [alphaDelta_eq_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp [hc, (by positivity : (3 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0), (Real.sqrt_pos.mpr hδ).ne']

/-! ### 4. Curvature, Eyring--Kramers Prefactor, Barrier, and EWS Scalings -/

/-- Local linearized relaxation rate
$\lambda_{\mathrm{loc}}^{(-)}(\epsilon) = 1 - 3(x_-^\epsilon)^2$. -/
@[expose] def localLinearRate (ε : ℝ) : ℝ := 1 - 3 * (leftWell ε) ^ 2
/-- Definitional equality for `localLinearRate`. -/
lemma localLinearRate_def (ε : ℝ) : localLinearRate ε = 1 - 3 * (leftWell ε) ^ 2 := rfl
/-- Local linearized RP gap $\Delta_{\mathrm{loc}}^{(-)} = -\lambda_{\mathrm{loc}}^{(-)}$. -/
@[expose] def localLinearGap (ε : ℝ) : ℝ := -(localLinearRate ε)
/-- Definitional equality for `localLinearGap`. -/
lemma localLinearGap_def (ε : ℝ) : localLinearGap ε = -(localLinearRate ε) := rfl
/-- Equality $\Delta_{\mathrm{loc}}^{(-)}(\epsilon) = U_\epsilon''(x_-^\epsilon)$. -/
theorem localLinearGap_eq_deriv_deriv (ε : ℝ) :
    localLinearGap ε = deriv (deriv (foldPotential ε)) (leftWell ε) := by
  rw [localLinearGap_def, localLinearRate_def, deriv_deriv_foldPotential]; ring
/-- Positivity $\Delta_{\mathrm{loc}}^{(-)}(\epsilon) > 0$ for $|\epsilon| < \epsilon_c$. -/
theorem localLinearGap_pos {ε : ℝ} (hε : |ε| < epsCrit) : 0 < localLinearGap ε :=
  localLinearGap_eq_deriv_deriv ε ▸ deriv_deriv_foldPotential_leftWell_pos hε
/-- Negativity $\lambda_{\mathrm{loc}}^{(-)}(\epsilon) < 0$ for $|\epsilon| < \epsilon_c$. -/
theorem localLinearRate_neg {ε : ℝ} (hε : |ε| < epsCrit) : localLinearRate ε < 0 := by
  have := localLinearGap_pos hε; rw [localLinearGap_def] at this; linarith

private lemma curvature_shifted_identity (x : ℝ) :
    3 * x ^ 2 - 1 = -2 * Real.sqrt 3 * (x - xCrit) + 3 * (x - xCrit) ^ 2 := by
  linear_combination xCrit_ids.2.2.1 + 2 * (x - xCrit) * xCrit_ids.2.2.2

private lemma curvature_isEquivalent_of_div_sqrt {y : ℝ → ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (hy : Tendsto (fun δ ↦ y δ / Real.sqrt δ) (𝓝[>] 0) (𝓝 (s * (3 : ℝ) ^ (-((1 : ℝ) / 4))))) :
    (fun δ ↦ s * (2 * Real.sqrt 3 * y δ - 3 * y δ ^ 2)) ~[𝓝[>] 0]
      (fun δ ↦ 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
  refine (isEquivalent_iff_tendsto_one
    (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ by positivity)).mpr ?_
  have hp : (3 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  have hlim := (((hy.const_mul (2 * Real.sqrt 3)).sub
    ((tendsto_sqrt_nhdsGT_zero.const_mul 3).mul (hy.pow 2))).const_mul s).div_const
    (2 * (3 : ℝ) ^ ((1 : ℝ) / 4))
  rw [show s * (2 * Real.sqrt 3 * (s * (3 : ℝ) ^ (-((1 : ℝ) / 4))) -
      3 * 0 * (s * (3 : ℝ) ^ (-((1 : ℝ) / 4))) ^ 2) / (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) = 1 by
    rw [mul_zero, zero_mul, sub_zero, Real.rpow_neg (by norm_num), ← rpow_one_fourth_sq]
    field_simp [hp]; linear_combination hs] at hlim
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ by
    dsimp only [Pi.div_apply]; field_simp [hp, (Real.sqrt_pos.mpr hδ).ne'])

/-- Critical slowing down:
$\Delta_{\mathrm{loc}}^{(-)}(\epsilon_c-\delta) \sim 2\cdot 3^{1/4}\sqrt{\delta}$. -/
theorem localLinearGap_isEquivalent :
    (fun δ ↦ localLinearGap (epsCrit - δ)) ~[𝓝[>] 0]
      (fun δ ↦ 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt δ) :=
  (curvature_isEquivalent_of_div_sqrt (s := -1) (by norm_num) <| tendsto_root_div_sqrt (c := -1)
    (by norm_num) (leftWell_sub_xCrit_isEquivalent.congr_right
      (Eventually.of_forall fun _ ↦ by ring))).congr_left (Eventually.of_forall fun δ ↦ by
        dsimp; rw [localLinearGap_eq_deriv_deriv, deriv_deriv_foldPotential,
          curvature_shifted_identity]; ring)

/-- Saddle curvature scaling $|U_{\epsilon_c-\delta}''(x_s)| \sim 2\cdot 3^{1/4}\sqrt{\delta}$. -/
theorem abs_deriv_deriv_foldPotential_saddlePoint_isEquivalent :
    (fun δ ↦ |deriv (deriv (foldPotential (epsCrit - δ))) (saddlePoint (epsCrit - δ))|) ~[𝓝[>] 0]
      (fun δ ↦ 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt δ) :=
  (curvature_isEquivalent_of_div_sqrt (s := 1) (by norm_num) <| tendsto_root_div_sqrt (c := 1)
    one_ne_zero (saddlePoint_sub_xCrit_isEquivalent.congr_right
      (Eventually.of_forall fun _ ↦ by ring))).congr_left
    (eventually_of_mem (Ioo_mem_nhdsGT (mul_pos two_pos epsCrit_pos)) fun δ hδ ↦ by
      dsimp
      rw [abs_of_neg (deriv_deriv_foldPotential_saddlePoint_neg (mem_epsCrit_of_delta_mem hδ)),
        deriv_deriv_foldPotential, curvature_shifted_identity]
      ring)

/-- Quasipotential barrier $\Delta\mathcal{V}_\pm = 2(U_\epsilon(x_s) - U_\epsilon(x_-))$. -/
@[expose] def quasipotentialBarrier (ε : ℝ) : ℝ :=
  2 * (foldPotential ε (saddlePoint ε) - foldPotential ε (leftWell ε))
/-- Definitional equality for `quasipotentialBarrier`. -/
lemma quasipotentialBarrier_def (ε : ℝ) : quasipotentialBarrier ε =
    2 * (foldPotential ε (saddlePoint ε) - foldPotential ε (leftWell ε)) := rfl
/-- Positivity of the quasipotential barrier for $|\epsilon| < \epsilon_c$. -/
theorem quasipotentialBarrier_pos {ε : ℝ} (hε : |ε| < epsCrit) : 0 < quasipotentialBarrier ε := by
  rw [quasipotentialBarrier_def]; have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  linarith [foldPotential_strictMonoOn_left_saddle hε ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith)]

/-- Barrier collapse scaling
$\Delta\mathcal{V}_\pm(\epsilon_c-\delta) \sim \frac{8}{3^{5/4}}\delta^{3/2}$. -/
theorem quasipotentialBarrier_isEquivalent :
    (fun δ ↦ quasipotentialBarrier (epsCrit - δ)) ~[𝓝[>] 0]
      (fun δ ↦ (8 / (3 : ℝ) ^ ((5 : ℝ) / 4)) * δ ^ ((3 : ℝ) / 2)) := by
  have hc_pos : 0 < (3 : ℝ) ^ ((5 : ℝ) / 4) := by positivity
  refine (isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
    mul_ne_zero (div_ne_zero (by norm_num) hc_pos.ne') (Real.rpow_pos_of_pos hδ _).ne')).mpr ?_
  have hus := tendsto_root_div_sqrt (c := 1) one_ne_zero
    (saddlePoint_sub_xCrit_isEquivalent.congr_right (Eventually.of_forall fun _ ↦ by ring))
  have hum := tendsto_root_div_sqrt (c := -1) (by norm_num)
    (leftWell_sub_xCrit_isEquivalent.congr_right (Eventually.of_forall fun _ ↦ by ring))
  have h4 : Tendsto (fun δ ↦ (Real.sqrt δ / 4) * (((saddlePoint (epsCrit - δ) - xCrit) /
      Real.sqrt δ) ^ 4 - ((leftWell (epsCrit - δ) - xCrit) / Real.sqrt δ) ^ 4))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_sqrt_nhdsGT_zero.div_const 4).mul ((hus.pow 4).sub (hum.pow 4))
  have hlim := ((((hus.sub hum).sub (((hus.pow 3).sub (hum.pow 3)).const_mul
    (Real.sqrt 3 / 3))).add ((tendsto_sqrt_nhdsGT_zero.div_const 4).mul
    ((hus.pow 4).sub (hum.pow 4)))).const_mul 2).div_const (8 / (3 : ℝ) ^ ((5 : ℝ) / 4))
  set a : ℝ := (3 : ℝ) ^ (-((1 : ℝ) / 4))
  rw [show 2 * ((1 * a - -1 * a) - (Real.sqrt 3 / 3) * ((1 * a) ^ 3 - (-1 * a) ^ 3) +
      (0 / 4) * ((1 * a) ^ 4 - (-1 * a) ^ 4)) / (8 / (3 : ℝ) ^ ((5 : ℝ) / 4)) = 1 by
    have h5 : (3 : ℝ) ^ ((5 : ℝ) / 4) = 3 * (3 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    dsimp [a]; rw [Real.rpow_neg (by norm_num), h5, ← rpow_one_fourth_sq]
    field_simp [(by positivity : (3 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0)]; ring] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_)
  dsimp only [Pi.div_apply]
  set ys := saddlePoint (epsCrit - δ) - xCrit; set ym := leftWell (epsCrit - δ) - xCrit
  have h32 : δ ^ ((3 : ℝ) / 2) = δ * Real.sqrt δ := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hδ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hnum : quasipotentialBarrier (epsCrit - δ) =
      2 * (δ * (ys - ym) - (Real.sqrt 3 / 3) * (ys ^ 3 - ym ^ 3) + (ys ^ 4 - ym ^ 4) / 4) := by
    rw [quasipotentialBarrier_def, show saddlePoint (epsCrit - δ) = xCrit + ys by ring,
      show leftWell (epsCrit - δ) = xCrit + ym by ring, foldPotential_normalForm,
      foldPotential_normalForm]; ring
  rw [hnum, h32]; field_simp [hc_pos.ne', hδ.ne', (Real.sqrt_pos.mpr hδ).ne']
  rw [Real.sq_sqrt hδ.le]; ring

/-- Eyring--Kramers prefactor $\Gamma_\pm(\epsilon)$ (Eq. 128). -/
@[expose] def ekPrefactor (ε : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.sqrt (deriv (deriv (foldPotential ε)) (leftWell ε) *
    |deriv (deriv (foldPotential ε)) (saddlePoint ε)|)
/-- Definitional equality for `ekPrefactor`. -/
lemma ekPrefactor_def (ε : ℝ) : ekPrefactor ε = (1 / (2 * Real.pi)) * Real.sqrt
    (deriv (deriv (foldPotential ε)) (leftWell ε) *
      |deriv (deriv (foldPotential ε)) (saddlePoint ε)|) := rfl
/-- Positivity of the Eyring--Kramers prefactor for $|\epsilon| < \epsilon_c$. -/
theorem ekPrefactor_pos {ε : ℝ} (hε : |ε| < epsCrit) : 0 < ekPrefactor ε := by
  rw [ekPrefactor_def]; have := deriv_deriv_foldPotential_leftWell_pos hε
  have := abs_pos.mpr (deriv_deriv_foldPotential_saddlePoint_neg hε).ne; positivity

/-- Prefactor scaling $\Gamma_\pm(\epsilon_c-\delta) \sim \frac{3^{1/4}}{\pi}\sqrt{\delta}$. -/
theorem ekPrefactor_isEquivalent :
    (fun δ ↦ ekPrefactor (epsCrit - δ)) ~[𝓝[>] 0]
      (fun δ ↦ ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.pi) * Real.sqrt δ) := by
  have hmul := (localLinearGap_isEquivalent.congr_left
    (Eventually.of_forall fun δ ↦ localLinearGap_eq_deriv_deriv (epsCrit - δ))).mul
    abs_deriv_deriv_foldPotential_saddlePoint_isEquivalent
  have hsqrt : (fun δ ↦ Real.sqrt (deriv (deriv (foldPotential (epsCrit - δ)))
      (leftWell (epsCrit - δ)) * |deriv (deriv (foldPotential (epsCrit - δ)))
        (saddlePoint (epsCrit - δ))|)) ~[𝓝[>] 0]
      (fun δ ↦ 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt δ) := by
    refine (isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
      by positivity)).mpr ?_
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
        by dsimp; positivity)).mp hmul)
    rw [Real.sqrt_one] at hs
    refine hs.congr' ((eventually_of_mem (Ioo_mem_nhdsGT (mul_pos two_pos epsCrit_pos)) fun δ hδ ↦
      mul_nonneg (deriv_deriv_foldPotential_leftWell_pos (mem_epsCrit_of_delta_mem hδ)).le
        (abs_nonneg _)).mono fun δ hnn ↦ by
      dsimp; rw [Real.sqrt_div hnn, ← sq, Real.sqrt_sq (mul_nonneg (by positivity)
        (Real.sqrt_nonneg δ))])
  exact IsEquivalent.congr_right (IsEquivalent.congr_left (IsEquivalent.refl.mul hsqrt)
    (Eventually.of_forall fun δ ↦ (ekPrefactor_def _).symm))
    (Eventually.of_forall fun δ ↦ by dsimp only [Pi.mul_apply]; ring)

/-- Local correlation time $\tau_{\mathrm{loc},-} = 1 / \Delta_{\mathrm{loc}}^{(-)}$ (Eq. 137). -/
@[expose] def localCorrelationTime (ε : ℝ) : ℝ := 1 / localLinearGap ε
/-- Definitional equality for `localCorrelationTime`. -/
lemma localCorrelationTime_def (ε : ℝ) : localCorrelationTime ε = 1 / localLinearGap ε := rfl
/-- Critical slowing down of the local correlation time ($\propto \delta^{-1/2}$). -/
theorem localCorrelationTime_isEquivalent :
    (fun δ ↦ localCorrelationTime (epsCrit - δ)) ~[𝓝[>] 0]
      (fun δ ↦ (2 * (3 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ * δ ^ (-(1 / 2 : ℝ))) :=
  IsEquivalent.congr_right (IsEquivalent.congr_left localLinearGap_isEquivalent.inv
    (Eventually.of_forall fun δ ↦ by dsimp; rw [localCorrelationTime_def, one_div]))
    (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ by
      dsimp only [Pi.inv_apply]; rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hδ.le])

/-- Harmonic-well variance $\sigma^2 / (2\Delta_{\mathrm{loc}}^{(-)}(\epsilon))$ (Eq. 138). -/
@[expose] def harmonicWellVariance (ε σ : ℝ) : ℝ := σ ^ 2 / (2 * localLinearGap ε)
/-- Definitional equality for `harmonicWellVariance`. -/
lemma harmonicWellVariance_def (ε σ : ℝ) :
    harmonicWellVariance ε σ = σ ^ 2 / (2 * localLinearGap ε) := rfl
/-- Divergence of the harmonic-well variance with exponent $-1/2$. -/
theorem harmonicWellVariance_isEquivalent (σ : ℝ) :
    (fun δ ↦ harmonicWellVariance (epsCrit - δ) σ) ~[𝓝[>] 0]
      (fun δ ↦ (σ ^ 2 / (4 * (3 : ℝ) ^ ((1 : ℝ) / 4))) * δ ^ (-(1 / 2 : ℝ))) :=
  IsEquivalent.congr_right (IsEquivalent.congr_left
    ((IsEquivalent.refl (u := fun _ : ℝ ↦ σ ^ 2 / 2) (l := 𝓝[>] 0)).mul
      localCorrelationTime_isEquivalent)
    (Eventually.of_forall fun δ ↦ by
      dsimp; rw [harmonicWellVariance_def, localCorrelationTime_def]; ring))
    (Eventually.of_forall fun δ ↦ by dsimp; ring)

/-- Local conditioned Lorentzian PSD $A \cdot 2\Delta / (\Delta^2 + \omega^2)$ (Eq. 136). -/
@[expose] def localLorentzianPSD (A Δ ω : ℝ) : ℝ := A * (2 * Δ / (Δ ^ 2 + ω ^ 2))
/-- Definitional equality for `localLorentzianPSD`. -/
lemma localLorentzianPSD_def (A Δ ω : ℝ) :
    localLorentzianPSD A Δ ω = A * (2 * Δ / (Δ ^ 2 + ω ^ 2)) := rfl
/-- Zero-frequency evaluation $S_{\mathrm{loc}}(0) = 2\mathcal{A}/\Delta$ for $\Delta \ne 0$. -/
theorem localLorentzianPSD_zero (A : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    localLorentzianPSD A Δ 0 = 2 * A / Δ := by
  rw [localLorentzianPSD_def, zero_pow two_ne_zero, add_zero]; field_simp [hΔ]
/-- Peak dominance at $\omega = 0$: $S_{\mathrm{loc}}(\omega) \le S_{\mathrm{loc}}(0)$. -/
theorem localLorentzianPSD_le_zero {A Δ : ℝ} (hA : 0 ≤ A) (hΔ : 0 < Δ) (ω : ℝ) :
    localLorentzianPSD A Δ ω ≤ localLorentzianPSD A Δ 0 := by
  rw [localLorentzianPSD_def, localLorentzianPSD_zero A hΔ.ne']
  have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Δ) (sq_pos_of_pos hΔ)
    (le_add_of_nonneg_right (sq_nonneg ω))
  exact (mul_le_mul_of_nonneg_left h1 hA).trans_eq (by field_simp [hΔ.ne'])
/-- Half-width at half-maximum of `localLorentzianPSD` occurs at $\omega = \Delta$. -/
theorem localLorentzianPSD_half_max (A : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    localLorentzianPSD A Δ Δ = (1 / 2 : ℝ) * localLorentzianPSD A Δ 0 := by
  rw [localLorentzianPSD_def, localLorentzianPSD_zero A hΔ]; field_simp [hΔ]; ring

/-- Harmonic zero-frequency local power $S_{\mathrm{loc}}(0) = \sigma^2 / \Delta^2$. -/
theorem harmonicZeroFreqPower_eq {ε : ℝ} (hε : |ε| < epsCrit) (σ : ℝ) :
    localLorentzianPSD (harmonicWellVariance ε σ) (localLinearGap ε) 0 =
      σ ^ 2 / localLinearGap ε ^ 2 := by
  have hgap := (localLinearGap_pos hε).ne'
  rw [localLorentzianPSD_zero _ hgap, harmonicWellVariance_def]; field_simp [hgap]

/-- Zero-frequency local power diverges one order faster ($\propto \delta^{-1}$). -/
theorem harmonicZeroFreqPower_isEquivalent (σ : ℝ) :
    (fun δ ↦ localLorentzianPSD (harmonicWellVariance (epsCrit - δ) σ)
        (localLinearGap (epsCrit - δ)) 0) ~[𝓝[>] 0]
      (fun δ ↦ (σ ^ 2 / (4 * Real.sqrt 3)) * δ⁻¹) := by
  refine IsEquivalent.congr_right (IsEquivalent.congr_left
    ((IsEquivalent.refl (u := fun _ : ℝ ↦ σ ^ 2) (l := 𝓝[>] 0)).mul
      (localLinearGap_isEquivalent.pow 2).inv)
    (eventually_of_mem (Ioo_mem_nhdsGT (mul_pos two_pos epsCrit_pos)) fun δ hδ ↦ by
      dsimp; rw [harmonicZeroFreqPower_eq (mem_epsCrit_of_delta_mem hδ), div_eq_mul_inv]))
    (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_)
  dsimp; rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le, rpow_one_fourth_sq]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', hδ.ne']; ring

/-- Peak narrowing: $S_{\mathrm{loc}}(\omega) / S_{\mathrm{loc}}(0) \to 0$ for $\omega \ne 0$. -/
theorem localLorentzianPSD_ratio_tendsto_zero (A : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun δ ↦ localLorentzianPSD A (localLinearGap (epsCrit - δ)) ω /
        localLorentzianPSD A (localLinearGap (epsCrit - δ)) 0) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp [localLorentzianPSD_def]
  · have hgap0 : Tendsto (fun δ ↦ localLinearGap (epsCrit - δ)) (𝓝[>] 0) (𝓝 0) :=
      localLinearGap_isEquivalent.isBigO.trans_tendsto
        (by simpa using tendsto_sqrt_nhdsGT_zero.const_mul (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)))
    have hc : ContinuousAt (fun Δ : ℝ ↦ Δ ^ 2 / (Δ ^ 2 + ω ^ 2)) 0 :=
      (continuousAt_id.pow 2).div ((continuousAt_id.pow 2).add continuousAt_const) (by simp [hω])
    refine ((by simpa using hc.tendsto : Tendsto (fun Δ : ℝ ↦ Δ ^ 2 / (Δ ^ 2 + ω ^ 2)) (𝓝 0)
      (𝓝 0)).comp hgap0).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos epsCrit_pos)] with δ hδ
    have hgap := (localLinearGap_pos (mem_epsCrit_of_delta_mem hδ)).ne'
    have hpos : localLinearGap (epsCrit - δ) ^ 2 + ω ^ 2 ≠ 0 := by positivity
    dsimp; rw [localLorentzianPSD_def, localLorentzianPSD_zero A hgap]; field_simp [hA, hgap, hpos]

/-- Finite-window escape hazard $H(T, q) = 1 - \mathrm{e}^{-T q}$ (Eq. 141). -/
@[expose] def escapeHazard (T q : ℝ) : ℝ := 1 - Real.exp (-T * q)
/-- Definitional equality for `escapeHazard`. -/
lemma escapeHazard_def (T q : ℝ) : escapeHazard T q = 1 - Real.exp (-T * q) := rfl
/-- Bounds $0 \le H(T, q) < 1$ on the escape hazard for $T \ge 0$ and $q \ge 0$. -/
theorem escapeHazard_mem_Ico {T q : ℝ} (hT : 0 ≤ T) (hq : 0 ≤ q) : escapeHazard T q ∈ Ico 0 1 := by
  rw [escapeHazard_def]
  exact ⟨by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -T * q ≤ 0)],
    by linarith [Real.exp_pos (-T * q)]⟩

/-! ### 5. Stochastic Fold-Layer Crossover $\epsilon_c - \epsilon \sim \sigma^{4/3}$ -/

/-- Characteristic stochastic fold-layer parameter width $\sigma^{4/3}$ (TeX lines 2269, 2305). -/
@[expose] def foldLayerScale (σ : ℝ) : ℝ := σ ^ ((4 : ℝ) / 3)
/-- Definitional equality for `foldLayerScale`. -/
lemma foldLayerScale_def (σ : ℝ) : foldLayerScale σ = σ ^ ((4 : ℝ) / 3) := rfl
/-- Positivity `0 < foldLayerScale σ` for `0 < σ`. -/
theorem foldLayerScale_pos {σ : ℝ} (hσ : 0 < σ) : 0 < foldLayerScale σ :=
  Real.rpow_pos_of_pos hσ _

private lemma tendsto_foldLayerScale_mul (c : ℝ) (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ c * foldLayerScale σ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦
    mul_pos hc (foldLayerScale_pos hσ)⟩
  have h0 : Tendsto (fun σ : ℝ ↦ σ ^ ((4 : ℝ) / 3)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0)] using
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (4 : ℝ) / 3)).tendsto 0
  simpa [foldLayerScale_def] using (h0.mono_left nhdsWithin_le_nhds).const_mul c

/-- Inside the stochastic fold layer $\delta = c\,\sigma^{4/3}$, the Kramers exponent ratio
$\Delta\mathcal V_\pm(\epsilon_c - c\sigma^{4/3}) / \sigma^2$ converges to a finite $O(1)$
constant $\frac{8}{3^{5/4}} c^{3/2}$ (TeX lines 2269, 2305). -/
theorem quasipotentialBarrier_fold_layer_ratio (c : ℝ) (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ quasipotentialBarrier (epsCrit - c * foldLayerScale σ) / σ ^ 2)
      (𝓝[>] 0) (𝓝 ((8 / (3 : ℝ) ^ ((5 : ℝ) / 4)) * c ^ ((3 : ℝ) / 2))) := by
  have heq := quasipotentialBarrier_isEquivalent.comp_tendsto (tendsto_foldLayerScale_mul c hc)
  have hlim := (isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦
    mul_ne_zero (by positivity) (Real.rpow_pos_of_pos (mul_pos hc (foldLayerScale_pos hσ))
      _).ne')).mp heq
  have hcm := hlim.const_mul ((8 / (3 : ℝ) ^ ((5 : ℝ) / 4)) * c ^ ((3 : ℝ) / 2))
  rw [mul_one] at hcm
  refine hcm.congr' (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
  have hrp : (c * foldLayerScale σ) ^ ((3 : ℝ) / 2) = c ^ ((3 : ℝ) / 2) * σ ^ 2 := by
    rw [foldLayerScale_def, Real.mul_rpow hc.le (Real.rpow_nonneg hσ.le _),
      ← Real.rpow_mul hσ.le, show ((4 : ℝ) / 3) * ((3 : ℝ) / 2) = (2 : ℝ) by norm_num,
      Real.rpow_two]
  dsimp only [Function.comp_def, Pi.div_apply]
  rw [hrp]
  have h35 : (3 : ℝ) ^ ((5 : ℝ) / 4) ≠ 0 := by positivity
  have hc32 : c ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  field_simp [h35, hc32, hσ.ne']

/-- Inside the fold layer $\delta = c\,\sigma^{4/3}$, the local gap saturates at
$\Delta_{\mathrm{loc}}^{(-)} \sim 2 \cdot 3^{1/4} \sqrt{c}\, \sigma^{2/3}$ (TeX line 2305). -/
theorem localLinearGap_fold_layer_isEquivalent (c : ℝ) (hc : 0 < c) :
    (fun σ : ℝ ↦ localLinearGap (epsCrit - c * foldLayerScale σ)) ~[𝓝[>] 0]
      (fun σ ↦ 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt c * σ ^ ((2 : ℝ) / 3)) := by
  refine (localLinearGap_isEquivalent.comp_tendsto (tendsto_foldLayerScale_mul c hc)).congr_right
    (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
  dsimp only [Function.comp_def]
  rw [foldLayerScale_def, Real.sqrt_mul hc.le, Real.sqrt_eq_rpow (σ ^ ((4 : ℝ) / 3)),
    ← Real.rpow_mul hσ.le, show ((4 : ℝ) / 3) * ((1 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num]
  ring

/-- Cutoff scaling of `localCorrelationTime` inside the fold layer $\delta = c\,\sigma^{4/3}$:
$\tau_{\mathrm{loc},-} \sim (2\cdot 3^{1/4}\sqrt{c})^{-1}\sigma^{-2/3}$. -/
theorem localCorrelationTime_fold_layer_isEquivalent (c : ℝ) (hc : 0 < c) :
    (fun σ : ℝ ↦ localCorrelationTime (epsCrit - c * foldLayerScale σ)) ~[𝓝[>] 0]
      (fun σ ↦ (2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt c)⁻¹ * σ ^ (-(2 / 3 : ℝ))) :=
  ((localLinearGap_fold_layer_isEquivalent c hc).inv.congr_left
    (Eventually.of_forall fun σ ↦ by dsimp only [Pi.inv_apply]; rw [localCorrelationTime_def,
      one_div])).congr_right (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ by
      dsimp only [Pi.inv_apply]; rw [mul_inv, Real.rpow_neg hσ.le])

/-- Cutoff scaling of `harmonicWellVariance` inside the fold layer $\delta = c\,\sigma^{4/3}$:
$\mathrm{Var} \sim (4\cdot 3^{1/4}\sqrt{c})^{-1} \sigma^{4/3} \to 0$. -/
theorem harmonicWellVariance_fold_layer_isEquivalent (c : ℝ) (hc : 0 < c) :
    (fun σ : ℝ ↦ harmonicWellVariance (epsCrit - c * foldLayerScale σ) σ) ~[𝓝[>] 0]
      (fun σ ↦ (4 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt c)⁻¹ * σ ^ ((4 : ℝ) / 3)) := by
  refine (((IsEquivalent.refl (u := fun σ : ℝ ↦ σ ^ 2 / 2) (l := 𝓝[>] 0)).mul
    (localCorrelationTime_fold_layer_isEquivalent c hc)).congr_left
    (Eventually.of_forall fun σ ↦ by
      dsimp only [Pi.mul_apply]; rw [harmonicWellVariance_def, localCorrelationTime_def]; ring)
    ).congr_right (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ by
      dsimp only [Pi.mul_apply]
      rw [← Real.rpow_two σ, div_mul_eq_mul_div,
        mul_comm (σ ^ (2 : ℝ)) ((2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt c)⁻¹ *
          σ ^ (-(2 / 3 : ℝ))),
        mul_assoc ((2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt c)⁻¹), ← Real.rpow_add hσ,
        show -(2 / 3 : ℝ) + 2 = (4 : ℝ) / 3 by norm_num]
      field_simp [(by positivity : (3 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0), hc.ne']; ring)

/-- Cutoff scaling of the zero-frequency power `harmonicZeroFreqPower` in the fold layer:
$S_{\mathrm{loc}}(0) = \sigma^2/\Delta^2 \sim (4\sqrt{3}\,c)^{-1}\sigma^{2/3} \to 0$. -/
theorem harmonicZeroFreqPower_fold_layer_isEquivalent (c : ℝ) (hc : 0 < c) :
    (fun σ : ℝ ↦ localLorentzianPSD (harmonicWellVariance (epsCrit - c * foldLayerScale σ) σ)
        (localLinearGap (epsCrit - c * foldLayerScale σ)) 0) ~[𝓝[>] 0]
      (fun σ ↦ (4 * Real.sqrt 3 * c)⁻¹ * σ ^ ((2 : ℝ) / 3)) := by
  refine (((IsEquivalent.refl (u := fun σ : ℝ ↦ σ ^ 2) (l := 𝓝[>] 0)).mul
    ((localLinearGap_fold_layer_isEquivalent c hc).pow 2).inv).congr_left
    (((tendsto_foldLayerScale_mul c hc).eventually
        (Ioo_mem_nhdsGT (mul_pos two_pos epsCrit_pos))).mono fun σ hσ_mem ↦ by
      dsimp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
      rw [harmonicZeroFreqPower_eq (mem_epsCrit_of_delta_mem hσ_mem), div_eq_mul_inv])
    ).congr_right (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ by
      dsimp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le, rpow_one_fourth_sq,
        ← Real.rpow_natCast (σ ^ ((2 : ℝ) / 3)), ← Real.rpow_mul hσ.le,
        show ((2 : ℝ) / 3) * (2 : ℕ) = (4 : ℝ) / 3 by norm_num,
        mul_inv, ← Real.rpow_neg hσ.le, ← Real.rpow_two σ,
        mul_left_comm (σ ^ (2 : ℝ)) ((2 ^ 2 * Real.sqrt 3 * c)⁻¹) (σ ^ (-(4 / 3 : ℝ))),
        ← Real.rpow_add hσ, show (2 : ℝ) + -(4 / 3 : ℝ) = (2 : ℝ) / 3 by norm_num]
      norm_num)

/-- Outside the fold layer (`σ^{4/3} = o(δ(σ))` with `δ(σ) → 0⁺`), the Kramers exponent
$\Delta\mathcal V_\pm(\epsilon_c - \delta(\sigma)) / \sigma^2 \to +\infty$
(TeX lines 2264--2268) and the saddle committor correction
$\sigma / |U_{\epsilon_c-\delta(\sigma)}''(x_s)|^{3/2} \to 0$ (TeX line 2187). -/
theorem quasipotentialBarrier_div_sq_tendsto_atTop_of_kramers {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < δ σ)
    (hδ_0 : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hkram : foldLayerScale =o[𝓝[>] (0 : ℝ)] δ) :
    Tendsto (fun σ : ℝ ↦ quasipotentialBarrier (epsCrit - δ σ) / σ ^ 2) (𝓝[>] 0) atTop ∧
    Tendsto (fun σ : ℝ ↦
      σ / |deriv (deriv (foldPotential (epsCrit - δ σ)))
        (saddlePoint (epsCrit - δ σ))| ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
  have hδ_gt : Tendsto δ (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hδ_0, hδ_pos⟩
  have hdiv_0 : Tendsto (fun σ : ℝ ↦ foldLayerScale σ / δ σ) (𝓝[>] 0) (𝓝 0) :=
    hkram.tendsto_div_nhds_zero
  have hdiv_gt : Tendsto (fun σ : ℝ ↦ foldLayerScale σ / δ σ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdiv_0, eventually_mem_nhdsWithin.mp <| hδ_pos.mono fun σ hd hσ ↦
      div_pos (foldLayerScale_pos hσ) hd⟩
  have hinv_top : Tendsto (fun σ : ℝ ↦ δ σ / foldLayerScale σ) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hdiv_gt).congr fun σ ↦ inv_div _ _
  have hpow32 : Tendsto (fun σ : ℝ ↦ δ σ ^ ((3 : ℝ) / 2) / σ ^ 2) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hinv_top).congr'
      (eventually_mem_nhdsWithin.mp <| hδ_pos.mono fun σ hδs (hσ : 0 < σ) ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.div_rpow hδs.le (foldLayerScale_pos hσ).le, foldLayerScale_def,
      ← Real.rpow_mul hσ.le, show ((4 : ℝ) / 3) * ((3 : ℝ) / 2) = (2 : ℝ) by norm_num,
      Real.rpow_two]
  have hbar_lim : Tendsto (fun σ : ℝ ↦
      quasipotentialBarrier (epsCrit - δ σ) / ((8 / (3 : ℝ) ^ ((5 : ℝ) / 4)) *
        δ σ ^ ((3 : ℝ) / 2))) (𝓝[>] 0) (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hδ_pos.mono fun σ hd ↦ mul_ne_zero (by positivity)
      (Real.rpow_pos_of_pos hd _).ne')).mp (quasipotentialBarrier_isEquivalent.comp_tendsto hδ_gt)
  have hbar_top : Tendsto (fun σ : ℝ ↦ quasipotentialBarrier (epsCrit - δ σ) / σ ^ 2)
      (𝓝[>] 0) atTop := by
    have hcpos : (0 : ℝ) < 8 / (3 : ℝ) ^ ((5 : ℝ) / 4) := by positivity
    have hmul := (hbar_lim.pos_mul_atTop zero_lt_one hpow32).const_mul_atTop hcpos
    refine hmul.congr' (eventually_mem_nhdsWithin.mp <| hδ_pos.mono fun σ hδs (hσ : 0 < σ) ↦ ?_)
    dsimp only [Function.comp_def]
    have hne : δ σ ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hδs _).ne'
    have hc : 8 / (3 : ℝ) ^ ((5 : ℝ) / 4) ≠ 0 := by positivity
    field_simp [hne, hc, hσ.ne']
  have hpow34 : Tendsto (fun σ : ℝ ↦ σ / δ σ ^ ((3 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t ^ ((3 : ℝ) / 4)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 4)).tendsto 0
    refine (ht0.comp hdiv_0).congr'
      (eventually_mem_nhdsWithin.mp <| hδ_pos.mono fun σ hδs (hσ : 0 < σ) ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.div_rpow (foldLayerScale_pos hσ).le hδs.le, foldLayerScale_def,
      ← Real.rpow_mul hσ.le, show ((4 : ℝ) / 3) * ((3 : ℝ) / 4) = (1 : ℝ) by norm_num,
      Real.rpow_one]
  have hcurv_lim : Tendsto (fun σ : ℝ ↦
      |deriv (deriv (foldPotential (epsCrit - δ σ))) (saddlePoint (epsCrit - δ σ))| /
        (2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ))) (𝓝[>] 0) (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hδ_pos.mono fun σ hd ↦ by positivity)).mp
      (abs_deriv_deriv_foldPotential_saddlePoint_isEquivalent.comp_tendsto hδ_gt)
  have hcurv32 : Tendsto (fun σ : ℝ ↦
      (|deriv (deriv (foldPotential (epsCrit - δ σ))) (saddlePoint (epsCrit - δ σ))| /
        (2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ))) ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.one_rpow] using hcurv_lim.rpow_const (Or.inl one_ne_zero)
  have hquot : Tendsto (fun σ : ℝ ↦
      ((σ / δ σ ^ ((3 : ℝ) / 4)) / (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)) /
        ((|deriv (deriv (foldPotential (epsCrit - δ σ))) (saddlePoint (epsCrit - δ σ))| /
          (2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ))) ^ ((3 : ℝ) / 2))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hpow34.div_const ((2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2))
    rw [zero_div] at h1
    have h2 := h1.div hcurv32 one_ne_zero
    rw [zero_div] at h2
    exact h2
  refine ⟨hbar_top, hquot.congr'
    (eventually_mem_nhdsWithin.mp <| hδ_pos.mono fun σ hδs (hσ : 0 < σ) ↦ ?_)⟩
  have hpos_curv : 0 ≤ |deriv (deriv (foldPotential (epsCrit - δ σ)))
      (saddlePoint (epsCrit - δ σ))| := abs_nonneg _
  have hrp_den : (2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ)) ^ ((3 : ℝ) / 2) =
      (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) * δ σ ^ ((3 : ℝ) / 4) := by
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (δ σ),
      ← Real.rpow_mul hδs.le, show ((1 : ℝ) / 2) * ((3 : ℝ) / 2) = (3 : ℝ) / 4 by norm_num]
  rw [Real.div_rpow hpos_curv (by positivity), hrp_den]
  have hne1 : (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  have hne2 : δ σ ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hδs _).ne'
  field_simp [hne1, hne2]

end Papers.arxiv_2609_02614
end
end
