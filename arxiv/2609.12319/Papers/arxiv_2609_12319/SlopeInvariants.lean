module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grieve, "Seshadri slope
   $\K$-semistability for the blow-up of projective space along a linear subspace",
   arXiv:2609.12319, https://arxiv.org/abs/2609.12319. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12319.ChowRing
public import PaperLib.Geometry.ComplexGeometricAnalysis.ChowMumford
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seshadri Slope Invariants, Beta Integrals, and Deformation to the Normal Cone

This module formalizes the Section 2 Seshadri slope $\mathrm{K}$-stability invariants
$\alpha_0(t)$, $\alpha_0'(t)$, $\alpha_1(t)$, $\mu(L_\epsilon)$, and $\mu_c(L_\epsilon; E)$
on $\mathbb{P}(\mathcal{O}_{\mathbb{P}^s}^{\oplus r} \oplus \mathcal{O}_{\mathbb{P}^s}(a))$,
their explicit binomial sum formulas, continuity, integrability, positivity, the Beta integral
and $\epsilon = 0$ closed-form integrals, and the compactified deformation to the normal cone
Chow ring $A^\bullet_{\mathbb{R}}(\overline{\mathcal{X}})$ bridging the slope difference
$\mu(L_\epsilon) - \mu_c(L_\epsilon; E)$ directly to `AlgebraicGeometry.paulTianCmDegree` and
`AlgebraicGeometry.donaldsonFutakiInvariant`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_12319

open MeasureTheory

/-! ### Private Algebraic Differentiation & Continuity Helpers -/

private lemma continuous_lin_mul_sub_smul_pow {A : Type*} [CommRing A] [Algebra ℝ A]
    (deg : A →ₗ[ℝ] ℝ) (m : ℕ) (x L E : A) :
    Continuous (fun t : ℝ ↦ deg (x * (L - t • E) ^ m)) := by
  induction m generalizing x with
  | zero => simpa only [pow_zero, mul_one] using continuous_const
  | succ m ih =>
    have hfun : (fun t : ℝ ↦ deg (x * (L - t • E) ^ (m + 1))) =
        fun t : ℝ ↦ deg ((x * L) * (L - t • E) ^ m) - t * deg ((x * E) * (L - t • E) ^ m) := by
      ext t
      have hmul : x * (L - t • E) ^ (m + 1) =
          (x * L) * (L - t • E) ^ m - t • ((x * E) * (L - t • E) ^ m) := by
        rw [pow_succ', ← mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      rw [hmul, map_sub, map_smul, smul_eq_mul]
    rw [hfun]; exact (ih (x * L)).sub (continuous_id.mul (ih (x * E)))

private lemma hasDerivAt_lin_mul_sub_smul_pow {A : Type*} [CommRing A] [Algebra ℝ A]
    (deg : A →ₗ[ℝ] ℝ) (m : ℕ) (x L E : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deg (x * (L - s • E) ^ (m + 1)))
      (-(((m + 1 : ℕ) : ℝ) * deg (x * E * (L - t • E) ^ m))) t := by
  induction m generalizing x with
  | zero =>
    have hfun : (fun s : ℝ ↦ deg (x * (L - s • E) ^ 1)) =
        fun s : ℝ ↦ deg (x * L) - s * deg (x * E) := by
      ext s; rw [pow_one, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul]
    rw [hfun]
    have hd := (hasDerivAt_const t (deg (x * L))).fun_sub
      ((hasDerivAt_id' t).fun_mul (hasDerivAt_const t (deg (x * E))))
    convert hd using 1; ring
  | succ m ih =>
    have hfun : (fun s : ℝ ↦ deg (x * (L - s • E) ^ (m + 2))) =
        fun s : ℝ ↦
          deg ((x * L) * (L - s • E) ^ (m + 1)) - s * deg ((x * E) * (L - s • E) ^ (m + 1)) := by
      ext s
      have hmul : x * (L - s • E) ^ (m + 2) =
          (x * L) * (L - s • E) ^ (m + 1) - s • ((x * E) * (L - s • E) ^ (m + 1)) := by
        rw [pow_succ', ← mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      rw [hmul, map_sub, map_smul, smul_eq_mul]
    rw [hfun]
    have hd := (ih (x * L)).fun_sub ((hasDerivAt_id' t).fun_mul (ih (x * E)))
    convert hd using 1
    have hsplit : deg (x * E * (L - t • E) ^ (m + 1)) =
        deg (x * L * E * (L - t • E) ^ m) - t * deg (x * E * E * (L - t • E) ^ m) := by
      have hmul : x * E * (L - t • E) ^ (m + 1) =
          x * L * E * (L - t • E) ^ m - t • (x * E * E * (L - t • E) ^ m) := by
        rw [pow_succ', ← mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
          show x * E * L = x * L * E by ring]
      rw [hmul, map_sub, map_smul, smul_eq_mul]
    rw [hsplit]; push_cast; ring

/-! ## Part 1: Section 2 Slope Invariants -/

/-- Leading volume coefficient `α₀(t) = (1 / (r + s)!) ∫ (L_ε - t E)^(r + s)`. -/
noncomputable def alpha0 (r s : ℕ) (a : ℤ) (ε t : ℝ) : ℝ :=
  (1 / ((r + s).factorial : ℝ)) *
    topDegree ℝ r s a ((classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s))

/-- Definitional unfolding of `alpha0`. -/
theorem alpha0_def (r s : ℕ) (a : ℤ) (ε t : ℝ) :
    alpha0 r s a ε t = (1 / ((r + s).factorial : ℝ)) *
      topDegree ℝ r s a ((classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s)) := by rfl

/-- Subleading canonical coefficient
`α₁(t) = - (∫ K · (L_ε - t E)^(r + s - 1)) / (2 (r + s - 1)!)`. -/
noncomputable def alpha1 (r s : ℕ) (a : ℤ) (ε t : ℝ) : ℝ :=
  -(topDegree ℝ r s a (classK ℝ r s a * (classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s - 1))) /
    (2 * ((r + s - 1).factorial : ℝ))

/-- Definitional unfolding of `alpha1`. -/
theorem alpha1_def (r s : ℕ) (a : ℤ) (ε t : ℝ) :
    alpha1 r s a ε t =
      -(topDegree ℝ r s a
          (classK ℝ r s a * (classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s - 1))) /
        (2 * ((r + s - 1).factorial : ℝ)) := by rfl

/-- The total slope `μ(L_ε) = α₁(0) / α₀(0)`. -/
noncomputable def slopeMu (r s : ℕ) (a : ℤ) (ε : ℝ) : ℝ :=
  alpha1 r s a ε 0 / alpha0 r s a ε 0

/-- Definitional unfolding of `slopeMu`. -/
theorem slopeMu_def (r s : ℕ) (a : ℤ) (ε : ℝ) :
    slopeMu r s a ε = alpha1 r s a ε 0 / alpha0 r s a ε 0 := by rfl

/-- Slope along `E` up to threshold `c`:
`μ_c(L_ε; E) = (∫₀^c (α₁(t) + α₀'(t)/2) dt) / (∫₀^c α₀(t) dt)`. -/
noncomputable def slopeMuAlong (r s : ℕ) (a : ℤ) (ε c : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..c, (alpha1 r s a ε t + deriv (alpha0 r s a ε) t / 2)) /
    (∫ t in (0 : ℝ)..c, alpha0 r s a ε t)

/-- Definitional unfolding of `slopeMuAlong`. -/
theorem slopeMuAlong_def (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    slopeMuAlong r s a ε c =
      (∫ t in (0 : ℝ)..c, (alpha1 r s a ε t + deriv (alpha0 r s a ε) t / 2)) /
        (∫ t in (0 : ℝ)..c, alpha0 r s a ε t) := by rfl

/-- Seshadri slope `K`-semistability of `(ℙ(ℰ), L_ε)` along `E` at threshold `c`. -/
def IsSeshadriSlopeKSemistable (r s : ℕ) (a : ℤ) (ε c : ℝ) : Prop :=
  slopeMuAlong r s a ε c ≤ slopeMu r s a ε

/-- Characterization of `IsSeshadriSlopeKSemistable`. -/
@[simp]
theorem isSeshadriSlopeKSemistable_iff (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    IsSeshadriSlopeKSemistable r s a ε c ↔ slopeMuAlong r s a ε c ≤ slopeMu r s a ε := by rfl

/-- Seshadri slope `K`-stability of `(ℙ(ℰ), L_ε)` along `E` at threshold `c`. -/
def IsSeshadriSlopeKStable (r s : ℕ) (a : ℤ) (ε c : ℝ) : Prop :=
  slopeMuAlong r s a ε c < slopeMu r s a ε

/-- Characterization of `IsSeshadriSlopeKStable`. -/
@[simp]
theorem isSeshadriSlopeKStable_iff (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    IsSeshadriSlopeKStable r s a ε c ↔ slopeMuAlong r s a ε c < slopeMu r s a ε := by rfl

/-- Seshadri slope `K`-stability implies Seshadri slope `K`-semistability. -/
theorem IsSeshadriSlopeKStable.isSeshadriSlopeKSemistable {r s : ℕ} {a : ℤ} {ε c : ℝ}
    (h : IsSeshadriSlopeKStable r s a ε c) : IsSeshadriSlopeKSemistable r s a ε c :=
  le_of_lt h

/-- Closed-form binomial sum for `α₀(t)`. -/
theorem alpha0_eq_sum (r s : ℕ) (a : ℤ) (ε t : ℝ) :
    alpha0 r s a ε t = (1 / ((r + s).factorial : ℝ)) *
      ∑ i ∈ Finset.Icc r (r + s),
        ((r + s).choose i : ℝ) * (1 - ε - t) ^ i * (ε + t) ^ (r + s - i) * (a : ℝ) ^ (i - r) := by
  rw [alpha0_def, classL_sub_smul_classE, topDegree_linComb_pow]

/-- Exact derivative of `α₀(t)` via the top intersection with `E`. -/
theorem hasDerivAt_alpha0 {r s : ℕ} (hrs : 1 ≤ r + s) (a : ℤ) (ε t : ℝ) :
    HasDerivAt (alpha0 r s a ε)
      (-(1 / ((r + s - 1).factorial : ℝ)) *
        topDegree ℝ r s a
          (classE ℝ r s a * (classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s - 1))) t := by
  have hfun : alpha0 r s a ε =
      fun u : ℝ ↦ (1 / ((r + s).factorial : ℝ)) *
        topDegree ℝ r s a (1 * (classL ℝ r s a ε - u • classE ℝ r s a) ^ (r + s - 1 + 1)) := by
    ext u; rw [alpha0_def, one_mul, Nat.sub_add_cancel hrs]
  rw [hfun]
  have hd := (hasDerivAt_lin_mul_sub_smul_pow (topDegree ℝ r s a) (r + s - 1) 1
    (classL ℝ r s a ε) (classE ℝ r s a) t).const_mul (1 / ((r + s).factorial : ℝ))
  convert hd using 1
  have hfac_nat : (r + s).factorial = (r + s) * (r + s - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hrs, Nat.factorial_succ, Nat.sub_add_cancel hrs]
  have hfac : ((r + s).factorial : ℝ) = ((r + s : ℕ) : ℝ) * ((r + s - 1).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hfac_ne : ((r + s - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hhrs_ne : ((r + s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r + s ≠ 0 by omega)
  rw [one_mul, hfac, Nat.sub_add_cancel hrs]; field_simp [hfac_ne, hhrs_ne]

/-- Formula for `deriv (alpha0 r s a ε) t` in terms of `topDegree`. -/
theorem deriv_alpha0_eq_topDegree {r s : ℕ} (hrs : 1 ≤ r + s) (a : ℤ) (ε t : ℝ) :
    deriv (alpha0 r s a ε) t = -(1 / ((r + s - 1).factorial : ℝ)) *
      topDegree ℝ r s a
        (classE ℝ r s a * (classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s - 1)) :=
  (hasDerivAt_alpha0 hrs a ε t).deriv

/-- Closed-form binomial sum for `α₀'(t)` when `1 ≤ r`. -/
theorem deriv_alpha0_eq_sum {r s : ℕ} (hr : 1 ≤ r) (a : ℤ) (ε t : ℝ) :
    deriv (alpha0 r s a ε) t = -(1 / ((r + s - 1).factorial : ℝ)) *
      (∑ i ∈ Finset.Icc (r - 1) (r + s - 1),
          ((r + s - 1).choose i : ℝ) * (1 - ε - t) ^ i * (ε + t) ^ (r + s - 1 - i) *
            (a : ℝ) ^ (i + 1 - r) -
        ∑ i ∈ Finset.Icc r (r + s - 1),
          ((r + s - 1).choose i : ℝ) * (1 - ε - t) ^ i * (ε + t) ^ (r + s - 1 - i) *
            (a : ℝ) ^ (i - r)) := by
  have hrs : 1 ≤ r + s := by omega
  rw [deriv_alpha0_eq_topDegree hrs, classL_sub_smul_classE, classE_def, sub_mul, map_sub,
    topDegree_classM_mul_linComb_pow ℝ hr, topDegree_classN_mul_linComb_pow ℝ hrs]

/-- Closed-form binomial sum for `α₁(t)` when `1 ≤ r`. -/
theorem alpha1_eq_sum {r s : ℕ} (hr : 1 ≤ r) (a : ℤ) (ε t : ℝ) :
    alpha1 r s a ε t = -(1 / (2 * ((r + s - 1).factorial : ℝ))) *
      (-((r + 1 : ℕ) : ℝ) *
          ∑ i ∈ Finset.Icc (r - 1) (r + s - 1),
            ((r + s - 1).choose i : ℝ) * (1 - ε - t) ^ i * (ε + t) ^ (r + s - 1 - i) *
              (a : ℝ) ^ (i + 1 - r) -
        (((s + 1 : ℤ) - a : ℤ) : ℝ) *
          ∑ i ∈ Finset.Icc r (r + s - 1),
            ((r + s - 1).choose i : ℝ) * (1 - ε - t) ^ i * (ε + t) ^ (r + s - 1 - i) *
              (a : ℝ) ^ (i - r)) := by
  have hrs : 1 ≤ r + s := by omega
  rw [alpha1_def, classK_def, classL_sub_smul_classE, sub_mul, neg_mul, smul_mul_assoc,
    smul_mul_assoc, map_sub, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    topDegree_classM_mul_linComb_pow ℝ hr, topDegree_classN_mul_linComb_pow ℝ hrs]
  ring

/-- Continuity of `t ↦ alpha0 r s a ε t`. -/
theorem continuous_alpha0 (r s : ℕ) (a : ℤ) (ε : ℝ) : Continuous (alpha0 r s a ε) := by
  have hfun : alpha0 r s a ε = fun t : ℝ ↦ (1 / ((r + s).factorial : ℝ)) *
      topDegree ℝ r s a (1 * (classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s)) := by
    ext t; rw [alpha0_def, one_mul]
  rw [hfun]
  exact continuous_const.mul (continuous_lin_mul_sub_smul_pow (topDegree ℝ r s a) (r + s) 1 _ _)

/-- Continuity of `t ↦ alpha1 r s a ε t`. -/
theorem continuous_alpha1 (r s : ℕ) (a : ℤ) (ε : ℝ) : Continuous (alpha1 r s a ε) := by
  have hfun : alpha1 r s a ε = fun t : ℝ ↦ -(topDegree ℝ r s a
      (classK ℝ r s a * (classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s - 1))) /
      (2 * ((r + s - 1).factorial : ℝ)) := by ext t; rw [alpha1_def]
  rw [hfun]
  exact (continuous_lin_mul_sub_smul_pow (topDegree ℝ r s a) (r + s - 1)
    (classK ℝ r s a) _ _).neg.div_const _

/-- Continuity of `t ↦ deriv (alpha0 r s a ε) t` when `1 ≤ r + s`. -/
theorem continuous_deriv_alpha0 {r s : ℕ} (hrs : 1 ≤ r + s) (a : ℤ) (ε : ℝ) :
    Continuous (deriv (alpha0 r s a ε)) := by
  have hfun : deriv (alpha0 r s a ε) = fun t : ℝ ↦ -(1 / ((r + s - 1).factorial : ℝ)) *
      topDegree ℝ r s a
        (classE ℝ r s a * (classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s - 1)) := by
    ext t; exact deriv_alpha0_eq_topDegree hrs a ε t
  rw [hfun]
  exact continuous_const.mul
    (continuous_lin_mul_sub_smul_pow (topDegree ℝ r s a) (r + s - 1) (classE ℝ r s a) _ _)

/-- Interval integrability of `alpha0 r s a ε`. -/
theorem intervalIntegrable_alpha0 (r s : ℕ) (a : ℤ) (ε u v : ℝ) :
    IntervalIntegrable (alpha0 r s a ε) volume u v :=
  (continuous_alpha0 r s a ε).intervalIntegrable u v

/-- Interval integrability of `alpha1 r s a ε`. -/
theorem intervalIntegrable_alpha1 (r s : ℕ) (a : ℤ) (ε u v : ℝ) :
    IntervalIntegrable (alpha1 r s a ε) volume u v :=
  (continuous_alpha1 r s a ε).intervalIntegrable u v

/-- Interval integrability of `deriv (alpha0 r s a ε)` when `1 ≤ r + s`. -/
theorem intervalIntegrable_deriv_alpha0 {r s : ℕ} (hrs : 1 ≤ r + s) (a : ℤ) (ε u v : ℝ) :
    IntervalIntegrable (deriv (alpha0 r s a ε)) volume u v :=
  (continuous_deriv_alpha0 hrs a ε).intervalIntegrable u v

/-- Positivity of `α₀(0)` for `a ≥ 1` and `ε ∈ [0, 1)`. -/
theorem alpha0_zero_pos {r s : ℕ} {a : ℤ} {ε : ℝ} (ha : 1 ≤ a) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < alpha0 r s a ε 0 := by
  rw [alpha0_def, zero_smul, sub_zero]
  have hfac : (0 : ℝ) < ((r + s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact mul_pos (one_div_pos.mpr hfac) (topDegree_classL_pow_pos ha hε0 hε1)

/-- Positivity of `∫₀^(1 - ε) α₀(t) dt` for `a ≥ 1` and `ε ∈ [0, 1)`. -/
theorem integral_alpha0_pos {r s : ℕ} {a : ℤ} {ε : ℝ} (ha : 1 ≤ a) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < ∫ t in (0 : ℝ)..(1 - ε), alpha0 r s a ε t := by
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a by omega)
  have hfac : (0 : ℝ) < ((r + s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine intervalIntegral.integral_pos h1ε (continuous_alpha0 r s a ε).continuousOn ?_
    ⟨0, ⟨le_rfl, h1ε.le⟩, alpha0_zero_pos ha hε0 hε1⟩
  intro t ht; rw [alpha0_eq_sum]
  refine mul_nonneg (one_div_nonneg.mpr hfac.le) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (by linarith [ht.2]) _)) (pow_nonneg (by linarith [ht.1]) _))
    (pow_nonneg ha_nonneg _)

/-! ## Part 2: Beta Integral and Section 2 $\epsilon = 0$ Closed-Form Integrals -/

/-- The Beta integral identity `∫₀¹ (1 - t)^k t^l dt = k! l! / (k + l + 1)!`. -/
theorem integral_one_sub_pow_mul_pow (k l : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ l) =
      (k.factorial : ℝ) * (l.factorial : ℝ) / ((k + l + 1).factorial : ℝ) := by
  induction k generalizing l with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero l), sub_zero, Nat.factorial_succ]
    have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hl1 : ((l : ℝ) + 1) ≠ 0 := (Nat.cast_add_one_pos l).ne'
    push_cast; field_simp [hfac, hl1]
  | succ k ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (k + 1)
    let u' : ℝ → ℝ := fun t ↦ -(((k + 1 : ℕ) : ℝ) * (1 - t) ^ k)
    let v : ℝ → ℝ := fun t ↦ t ^ (l + 1) / ((l + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ l
    have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      convert (hasDerivAt_pow (k + 1) (1 - t)).comp t h1 using 1
      · rfl
      · change -(((k + 1 : ℕ) : ℝ) * (1 - t) ^ k) =
          ((k + 1 : ℕ) : ℝ) * (1 - t) ^ (k + 1 - 1) * (-1)
        rw [Nat.add_sub_cancel]; ring
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
      intro t _
      convert (hasDerivAt_pow (l + 1) t).div_const ((l + 1 : ℕ) : ℝ) using 1
      change t ^ l = ((l + 1 : ℕ) : ℝ) * t ^ (l + 1 - 1) / ((l + 1 : ℕ) : ℝ)
      rw [Nat.add_sub_cancel]; field_simp [hl1]
    have hu' : IntervalIntegrable u' volume 0 1 :=
      (continuous_const.mul
        ((continuous_const.sub continuous_id).pow k)).neg.intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' volume 0 1 :=
      (continuous_id.pow l).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by simp [u, v]
    rw [hbdry, zero_sub] at hibp
    have hrew : (∫ t in (0 : ℝ)..1, u' t * v t) =
        -(((k + 1 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) *
          (∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ (l + 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp only [u', v]; ring
    change (∫ t in (0 : ℝ)..1, u t * v' t) = _
    rw [hibp, hrew, ih (l + 1)]
    have hidx : k + 1 + l + 1 = k + (l + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ k, Nat.factorial_succ l]
    have hfac_tot : ((k + (l + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hl1, hfac_tot]

private lemma choose_mul_beta_integral {n i : ℕ} (hi : i ≤ n) :
    ((n.choose i : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ i * t ^ (n - i)) =
      (n.factorial : ℝ) / ((n + 1).factorial : ℝ) := by
  rw [integral_one_sub_pow_mul_pow, Nat.add_sub_of_le hi]
  have hchooseR : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  rw [← mul_div_assoc, ← mul_assoc, hchooseR]

private lemma continuous_weighted_binomial_sum (n : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    Continuous (fun t : ℝ ↦ ∑ i ∈ S, (n.choose i : ℝ) * (1 - t) ^ i * t ^ (n - i) * w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((((continuous_const.mul ((continuous_const.sub continuous_id).pow a)).mul
      (continuous_id.pow _)).mul continuous_const)).add ih

private lemma integral_weighted_binomial_sum (n : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ n)
    (w : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1,
        ∑ i ∈ S, (n.choose i : ℝ) * (1 - t) ^ i * t ^ (n - i) * w i) =
      ((n.factorial : ℝ) / ((n + 1).factorial : ℝ)) * ∑ i ∈ S, w i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hcont_a : Continuous (fun t : ℝ ↦
        (n.choose a : ℝ) * (1 - t) ^ a * t ^ (n - a) * w a) :=
      (((continuous_const.mul ((continuous_const.sub continuous_id).pow a)).mul
        (continuous_id.pow _)).mul continuous_const)
    rw [intervalIntegral.integral_add (hcont_a.intervalIntegrable 0 1)
      ((continuous_weighted_binomial_sum n s w).intervalIntegrable 0 1)]
    have ha_int : (∫ t in (0 : ℝ)..1,
        (n.choose a : ℝ) * (1 - t) ^ a * t ^ (n - a) * w a) =
        ((n.factorial : ℝ) / ((n + 1).factorial : ℝ)) * w a := by
      have hterm : (fun t : ℝ ↦ (n.choose a : ℝ) * (1 - t) ^ a * t ^ (n - a) * w a) =
          fun t : ℝ ↦ ((n.choose a : ℝ) * w a) * ((1 - t) ^ a * t ^ (n - a)) := by
        ext t; ring
      rw [hterm, intervalIntegral.integral_const_mul]
      calc (n.choose a : ℝ) * w a * (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ (n - a))
          = ((n.choose a : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ (n - a))) * w a := by ring
        _ = ((n.factorial : ℝ) / ((n + 1).factorial : ℝ)) * w a := by
              rw [choose_mul_beta_integral (hS a (Finset.mem_insert_self a s))]
    rw [ha_int, ih (fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)), mul_add]

/-- Closed-form integral `∫₀¹ α₀(L₀; E, t) dt = (1 / (r + s + 1)!) ∑_{i=r}^{r+s} a^(i - r)`. -/
theorem integral_alpha0_zero (r s : ℕ) (a : ℤ) :
    (∫ t in (0 : ℝ)..1, alpha0 r s a 0 t) =
      (1 / ((r + s + 1).factorial : ℝ)) * ∑ i ∈ Finset.Icc r (r + s), (a : ℝ) ^ (i - r) := by
  have hfun : ∀ t : ℝ, alpha0 r s a 0 t = (1 / ((r + s).factorial : ℝ)) *
      ∑ i ∈ Finset.Icc r (r + s),
        ((r + s).choose i : ℝ) * (1 - t) ^ i * t ^ (r + s - i) * (a : ℝ) ^ (i - r) := by
    intro t; rw [alpha0_eq_sum]; simp only [sub_zero, zero_add]
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul,
    integral_weighted_binomial_sum (r + s) _ (fun i hi ↦ (Finset.mem_Icc.mp hi).2)]
  have hfac : ((r + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac1 : ((r + s + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac, hfac1]

/-- Closed-form integral `∫₀¹ α₁(L₀; E, t) dt` for `1 ≤ r`. -/
theorem integral_alpha1_zero {r s : ℕ} (hr : 1 ≤ r) (a : ℤ) :
    (∫ t in (0 : ℝ)..1, alpha1 r s a 0 t) =
      (1 / (2 * ((r + s).factorial : ℝ))) *
        (((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Icc (r - 1) (r + s - 1), (a : ℝ) ^ (i + 1 - r) +
          (((s + 1 : ℤ) - a : ℤ) : ℝ) * ∑ i ∈ Finset.Icc r (r + s - 1), (a : ℝ) ^ (i - r)) := by
  have hfun : ∀ t : ℝ, alpha1 r s a 0 t = (1 / (2 * ((r + s - 1).factorial : ℝ))) *
      (((r + 1 : ℕ) : ℝ) *
          ∑ i ∈ Finset.Icc (r - 1) (r + s - 1),
            ((r + s - 1).choose i : ℝ) * (1 - t) ^ i * t ^ (r + s - 1 - i) *
              (a : ℝ) ^ (i + 1 - r) +
        (((s + 1 : ℤ) - a : ℤ) : ℝ) *
          ∑ i ∈ Finset.Icc r (r + s - 1),
            ((r + s - 1).choose i : ℝ) * (1 - t) ^ i * t ^ (r + s - 1 - i) *
              (a : ℝ) ^ (i - r)) := by
    intro t; rw [alpha1_eq_sum hr]; simp only [sub_zero, zero_add]; ring
  simp_rw [hfun]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ((r + 1 : ℕ) : ℝ) *
      ∑ i ∈ Finset.Icc (r - 1) (r + s - 1),
        ((r + s - 1).choose i : ℝ) * (1 - t) ^ i * t ^ (r + s - 1 - i) *
          (a : ℝ) ^ (i + 1 - r)) volume 0 1 :=
    (continuous_const.mul (continuous_weighted_binomial_sum _ _ _)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (((s + 1 : ℤ) - a : ℤ) : ℝ) *
      ∑ i ∈ Finset.Icc r (r + s - 1),
        ((r + s - 1).choose i : ℝ) * (1 - t) ^ i * t ^ (r + s - 1 - i) *
          (a : ℝ) ^ (i - r)) volume 0 1 :=
    (continuous_const.mul (continuous_weighted_binomial_sum _ _ _)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_weighted_binomial_sum (r + s - 1) _ (fun i hi ↦ (Finset.mem_Icc.mp hi).2),
    integral_weighted_binomial_sum (r + s - 1) _ (fun i hi ↦ (Finset.mem_Icc.mp hi).2)]
  have hrs : r + s - 1 + 1 = r + s := by omega
  have hfac : ((r + s - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac0 : ((r + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hrs]; field_simp [hfac, hfac0]

/-- Closed-form integral `∫₀¹ (α₀'(L₀; E, t) / 2) dt` for `1 ≤ r`. -/
theorem integral_half_deriv_alpha0_zero {r s : ℕ} (hr : 1 ≤ r) (a : ℤ) :
    (∫ t in (0 : ℝ)..1, deriv (alpha0 r s a 0) t / 2) =
      (-1 / (2 * ((r + s).factorial : ℝ))) *
        (∑ i ∈ Finset.Icc (r - 1) (r + s - 1), (a : ℝ) ^ (i + 1 - r) -
          ∑ i ∈ Finset.Icc r (r + s - 1), (a : ℝ) ^ (i - r)) := by
  have hfun : ∀ t : ℝ, deriv (alpha0 r s a 0) t / 2 =
      (-1 / (2 * ((r + s - 1).factorial : ℝ))) *
        (∑ i ∈ Finset.Icc (r - 1) (r + s - 1),
            ((r + s - 1).choose i : ℝ) * (1 - t) ^ i * t ^ (r + s - 1 - i) *
              (a : ℝ) ^ (i + 1 - r) -
          ∑ i ∈ Finset.Icc r (r + s - 1),
            ((r + s - 1).choose i : ℝ) * (1 - t) ^ i * t ^ (r + s - 1 - i) *
              (a : ℝ) ^ (i - r)) := by
    intro t; rw [deriv_alpha0_eq_sum hr]; simp only [sub_zero, zero_add]; ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((continuous_weighted_binomial_sum _ _ _).intervalIntegrable 0 1)
      ((continuous_weighted_binomial_sum _ _ _).intervalIntegrable 0 1),
    integral_weighted_binomial_sum (r + s - 1) _ (fun i hi ↦ (Finset.mem_Icc.mp hi).2),
    integral_weighted_binomial_sum (r + s - 1) _ (fun i hi ↦ (Finset.mem_Icc.mp hi).2)]
  have hrs : r + s - 1 + 1 = r + s := by omega
  have hfac : ((r + s - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac0 : ((r + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hrs]; field_simp [hfac, hfac0]

/-! ## Part 3: Compactified Deformation to the Normal Cone, Paul–Tian CM Degree & DF Invariant -/

/-- The Chow ring `A^•(Bl_{E × {0}}(X × ℙ¹))` of the compactified deformation to the normal cone
along a divisor class `E ∈ A`, modeled as the free `A`-module `A ⊕ A · H ⊕ A · ℰ` with Fulton
blow-up relations `H² = 0`, `ℰ H = 0`, and `ℰ² = E ℰ - E H`. -/
@[ext]
structure DncChowRing {A : Type*} (E : A) where
  /-- Component pulled back from the base variety `X`. -/
  base : A
  /-- Coefficient of the fiber hyperplane class `H = π^*[pt]`. -/
  fiber : A
  /-- Coefficient of the exceptional divisor class `ℰ`. -/
  exc : A

namespace DncChowRing

section RingStructure

variable {A : Type*} [CommRing A] {E : A}

/-- Commutative ring structure on `DncChowRing E` with `H² = 0`, `ℰ H = 0`, `ℰ² = E ℰ - E H`. -/
instance instCommRing : CommRing (DncChowRing E) where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add x y := ⟨x.base + y.base, x.fiber + y.fiber, x.exc + y.exc⟩
  neg x := ⟨-x.base, -x.fiber, -x.exc⟩
  sub x y := ⟨x.base - y.base, x.fiber - y.fiber, x.exc - y.exc⟩
  nsmul n x := ⟨n • x.base, n • x.fiber, n • x.exc⟩
  zsmul n x := ⟨n • x.base, n • x.fiber, n • x.exc⟩
  natCast n := ⟨n, 0, 0⟩
  intCast n := ⟨n, 0, 0⟩
  mul x y :=
    ⟨x.base * y.base,
      x.base * y.fiber + x.fiber * y.base - E * x.exc * y.exc,
      x.base * y.exc + x.exc * y.base + E * x.exc * y.exc⟩
  add_assoc _ _ _ := by apply DncChowRing.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply DncChowRing.ext <;> exact zero_add _
  add_zero _ := by apply DncChowRing.ext <;> exact add_zero _
  add_comm _ _ := by apply DncChowRing.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply DncChowRing.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply DncChowRing.ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply DncChowRing.ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by apply DncChowRing.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply DncChowRing.ext <;> exact zero_zsmul _
  zsmul_succ' n x := by
    apply DncChowRing.ext
    · change ((n + 1 : ℕ) : ℤ) • x.base = (n : ℤ) • x.base + x.base
      push_cast; rw [add_zsmul, one_zsmul]
    · change ((n + 1 : ℕ) : ℤ) • x.fiber = (n : ℤ) • x.fiber + x.fiber
      push_cast; rw [add_zsmul, one_zsmul]
    · change ((n + 1 : ℕ) : ℤ) • x.exc = (n : ℤ) • x.exc + x.exc
      push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    apply DncChowRing.ext
    · change Int.negSucc n • x.base = -((n.succ : ℤ) • x.base)
      rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • x.fiber = -((n.succ : ℤ) • x.fiber)
      rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • x.exc = -((n.succ : ℤ) • x.exc)
      rw [negSucc_zsmul, natCast_zsmul]
  natCast_zero := by
    apply DncChowRing.ext
    · exact Nat.cast_zero
    · rfl
    · rfl
  natCast_succ n := by
    apply DncChowRing.ext
    · exact Nat.cast_succ n
    · exact (add_zero (0 : A)).symm
    · exact (add_zero (0 : A)).symm
  intCast_ofNat n := by
    apply DncChowRing.ext
    · exact Int.cast_natCast n
    · rfl
    · rfl
  intCast_negSucc n := by
    apply DncChowRing.ext
    · exact Int.cast_negSucc n
    · exact neg_zero.symm
    · exact neg_zero.symm
  mul_assoc x y z := by
    apply DncChowRing.ext
    · exact mul_assoc _ _ _
    · change (x.base * y.base) * z.fiber +
          (x.base * y.fiber + x.fiber * y.base - E * x.exc * y.exc) * z.base -
          E * (x.base * y.exc + x.exc * y.base + E * x.exc * y.exc) * z.exc =
        x.base * (y.base * z.fiber + y.fiber * z.base - E * y.exc * z.exc) +
          x.fiber * (y.base * z.base) -
          E * x.exc * (y.base * z.exc + y.exc * z.base + E * y.exc * z.exc)
      ring
    · change (x.base * y.base) * z.exc +
          (x.base * y.exc + x.exc * y.base + E * x.exc * y.exc) * z.base +
          E * (x.base * y.exc + x.exc * y.base + E * x.exc * y.exc) * z.exc =
        x.base * (y.base * z.exc + y.exc * z.base + E * y.exc * z.exc) +
          x.exc * (y.base * z.base) +
          E * x.exc * (y.base * z.exc + y.exc * z.base + E * y.exc * z.exc)
      ring
  one_mul x := by
    apply DncChowRing.ext
    · exact one_mul _
    · change 1 * x.fiber + 0 * x.base - E * 0 * x.exc = x.fiber; ring
    · change 1 * x.exc + 0 * x.base + E * 0 * x.exc = x.exc; ring
  mul_one x := by
    apply DncChowRing.ext
    · exact mul_one _
    · change x.base * 0 + x.fiber * 1 - E * x.exc * 0 = x.fiber; ring
    · change x.base * 0 + x.exc * 1 + E * x.exc * 0 = x.exc; ring
  zero_mul x := by
    apply DncChowRing.ext
    · exact zero_mul _
    · change 0 * x.fiber + 0 * x.base - E * 0 * x.exc = 0; ring
    · change 0 * x.exc + 0 * x.base + E * 0 * x.exc = 0; ring
  mul_zero x := by
    apply DncChowRing.ext
    · exact mul_zero _
    · change x.base * 0 + x.fiber * 0 - E * x.exc * 0 = 0; ring
    · change x.base * 0 + x.exc * 0 + E * x.exc * 0 = 0; ring
  left_distrib x y z := by
    apply DncChowRing.ext
    · exact left_distrib _ _ _
    · change x.base * (y.fiber + z.fiber) + x.fiber * (y.base + z.base) -
          E * x.exc * (y.exc + z.exc) =
        (x.base * y.fiber + x.fiber * y.base - E * x.exc * y.exc) +
          (x.base * z.fiber + x.fiber * z.base - E * x.exc * z.exc)
      ring
    · change x.base * (y.exc + z.exc) + x.exc * (y.base + z.base) +
          E * x.exc * (y.exc + z.exc) =
        (x.base * y.exc + x.exc * y.base + E * x.exc * y.exc) +
          (x.base * z.exc + x.exc * z.base + E * x.exc * z.exc)
      ring
  right_distrib x y z := by
    apply DncChowRing.ext
    · exact right_distrib _ _ _
    · change (x.base + y.base) * z.fiber + (x.fiber + y.fiber) * z.base -
          E * (x.exc + y.exc) * z.exc =
        (x.base * z.fiber + x.fiber * z.base - E * x.exc * z.exc) +
          (y.base * z.fiber + y.fiber * z.base - E * y.exc * z.exc)
      ring
    · change (x.base + y.base) * z.exc + (x.exc + y.exc) * z.base +
          E * (x.exc + y.exc) * z.exc =
        (x.base * z.exc + x.exc * z.base + E * x.exc * z.exc) +
          (y.base * z.exc + y.exc * z.base + E * y.exc * z.exc)
      ring
  mul_comm x y := by
    apply DncChowRing.ext
    · exact mul_comm _ _
    · change x.base * y.fiber + x.fiber * y.base - E * x.exc * y.exc =
        y.base * x.fiber + y.fiber * x.base - E * y.exc * x.exc
      ring
    · change x.base * y.exc + x.exc * y.base + E * x.exc * y.exc =
        y.base * x.exc + y.exc * x.base + E * y.exc * x.exc
      ring

@[simp] theorem zero_base : (0 : DncChowRing E).base = 0 := by rfl
@[simp] theorem zero_fiber : (0 : DncChowRing E).fiber = 0 := by rfl
@[simp] theorem zero_exc : (0 : DncChowRing E).exc = 0 := by rfl
@[simp] theorem one_base : (1 : DncChowRing E).base = 1 := by rfl
@[simp] theorem one_fiber : (1 : DncChowRing E).fiber = 0 := by rfl
@[simp] theorem one_exc : (1 : DncChowRing E).exc = 0 := by rfl
@[simp] theorem add_base (x y : DncChowRing E) : (x + y).base = x.base + y.base := by rfl
@[simp] theorem add_fiber (x y : DncChowRing E) : (x + y).fiber = x.fiber + y.fiber := by rfl
@[simp] theorem add_exc (x y : DncChowRing E) : (x + y).exc = x.exc + y.exc := by rfl
@[simp] theorem neg_base (x : DncChowRing E) : (-x).base = -x.base := by rfl
@[simp] theorem neg_fiber (x : DncChowRing E) : (-x).fiber = -x.fiber := by rfl
@[simp] theorem neg_exc (x : DncChowRing E) : (-x).exc = -x.exc := by rfl
@[simp] theorem sub_base (x y : DncChowRing E) : (x - y).base = x.base - y.base := by rfl
@[simp] theorem sub_fiber (x y : DncChowRing E) : (x - y).fiber = x.fiber - y.fiber := by rfl
@[simp] theorem sub_exc (x y : DncChowRing E) : (x - y).exc = x.exc - y.exc := by rfl
@[simp] theorem mul_base (x y : DncChowRing E) : (x * y).base = x.base * y.base := by rfl
@[simp] theorem mul_fiber (x y : DncChowRing E) :
    (x * y).fiber = x.base * y.fiber + x.fiber * y.base - E * x.exc * y.exc := by rfl
@[simp] theorem mul_exc (x y : DncChowRing E) :
    (x * y).exc = x.base * y.exc + x.exc * y.base + E * x.exc * y.exc := by rfl

/-- `R`-algebra structure on `DncChowRing E` induced by any `[Algebra R A]` (including `R = A`). -/
instance instAlgebra {R : Type*} [CommSemiring R] [Algebra R A] : Algebra R (DncChowRing E) where
  smul r x := ⟨r • x.base, r • x.fiber, r • x.exc⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R A r, 0, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    apply DncChowRing.ext
    · change r • x.base = algebraMap R A r * x.base; exact Algebra.smul_def r x.base
    · change r • x.fiber = algebraMap R A r * x.fiber + 0 * x.base - E * 0 * x.exc
      rw [zero_mul, add_zero, mul_zero, zero_mul, sub_zero]; exact Algebra.smul_def r x.fiber
    · change r • x.exc = algebraMap R A r * x.exc + 0 * x.base + E * 0 * x.exc
      rw [zero_mul, add_zero, mul_zero, zero_mul, add_zero]; exact Algebra.smul_def r x.exc

/-- Scalar tower `R → A → DncChowRing E`. -/
instance instIsScalarTower {R : Type*} [CommSemiring R] [Algebra R A] :
    IsScalarTower R A (DncChowRing E) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

@[simp] theorem smul_base {R : Type*} [CommSemiring R] [Algebra R A] (r : R) (x : DncChowRing E) :
    (r • x).base = r • x.base := by rfl
@[simp] theorem smul_fiber {R : Type*} [CommSemiring R] [Algebra R A] (r : R) (x : DncChowRing E) :
    (r • x).fiber = r • x.fiber := by rfl
@[simp] theorem smul_exc {R : Type*} [CommSemiring R] [Algebra R A] (r : R) (x : DncChowRing E) :
    (r • x).exc = r • x.exc := by rfl

end RingStructure

end DncChowRing

/-- Pullback of a class `x ∈ A` from the base variety to `DncChowRing E`. -/
def dncPullback {A : Type*} [CommRing A] {E : A} (x : A) : DncChowRing E := ⟨x, 0, 0⟩

/-- Definitional unfolding of `dncPullback`. -/
theorem dncPullback_def {A : Type*} [CommRing A] {E : A} (x : A) :
    dncPullback (E := E) x = ⟨x, 0, 0⟩ := by rfl

/-- The fiber hyperplane class `H` in `DncChowRing E`. -/
def dncH {A : Type*} [CommRing A] {E : A} : DncChowRing E := ⟨0, 1, 0⟩

/-- Definitional unfolding of `dncH`. -/
theorem dncH_def {A : Type*} [CommRing A] {E : A} : dncH (E := E) = ⟨0, 1, 0⟩ := by rfl

/-- The exceptional divisor class `ℰ` in `DncChowRing E`. -/
def dncExc {A : Type*} [CommRing A] {E : A} : DncChowRing E := ⟨0, 0, 1⟩

/-- Definitional unfolding of `dncExc`. -/
theorem dncExc_def {A : Type*} [CommRing A] {E : A} : dncExc (E := E) = ⟨0, 0, 1⟩ := by rfl

/-- Top intersection degree on `DncChowRing E` induced by `deg : A →ₗ[R] R` via fiber projection. -/
def dncTopDegree {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {E : A}
    (deg : A →ₗ[R] R) : DncChowRing E →ₗ[R] R :=
  deg.comp
    ({ toFun := fun x ↦ x.fiber
       map_add' := fun x y ↦ DncChowRing.add_fiber x y
       map_smul' := fun r x ↦ DncChowRing.smul_fiber r x } : DncChowRing E →ₗ[R] A)

/-- Evaluation of `dncTopDegree` on an element of `DncChowRing E`. -/
@[simp]
theorem dncTopDegree_apply {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {E : A}
    (deg : A →ₗ[R] R) (x : DncChowRing E) : dncTopDegree deg x = deg x.fiber := by rfl

/-- Fulton blow-up relation `H² = 0` in `DncChowRing E`. -/
@[simp]
theorem dncH_sq {A : Type*} [CommRing A] {E : A} : (dncH (E := E)) ^ 2 = 0 := by
  ext <;> simp [sq, dncH_def]

/-- Fulton blow-up relation `ℰ · H = 0` in `DncChowRing E`. -/
@[simp]
theorem dncExc_mul_dncH {A : Type*} [CommRing A] {E : A} : dncExc (E := E) * dncH = 0 := by
  ext <;> simp [dncExc_def, dncH_def]

/-- Fulton blow-up relation `ℰ² = E · ℰ - E · H` in `DncChowRing E`. -/
theorem dncExc_sq {A : Type*} [CommRing A] {E : A} :
    (dncExc (E := E)) ^ 2 = dncPullback E * dncExc - dncPullback E * dncH := by
  ext <;> simp [sq, dncExc_def, dncPullback_def, dncH_def]

/-- Higher powers of the exceptional class: `ℰ^(k + 2) = E^(k + 1) · ℰ - E^(k + 1) · H`. -/
theorem dncExc_pow_succ_succ {A : Type*} [CommRing A] {E : A} (k : ℕ) :
    (dncExc (E := E)) ^ (k + 2) =
      dncPullback (E ^ (k + 1)) * dncExc - dncPullback (E ^ (k + 1)) * dncH := by
  induction k with
  | zero => simpa using dncExc_sq (E := E)
  | succ k ih =>
    rw [pow_succ, ih]; ext <;> simp [dncPullback_def, dncExc_def, dncH_def, pow_succ] <;> ring

private lemma dnc_sub_smul_base {A : Type*} [CommRing A] [Algebra ℝ A] {E : A} (L : A) (c : ℝ) :
    (dncPullback (E := E) L - c • dncExc).base = L := by
  simp [dncPullback_def, dncExc_def]

private lemma dnc_sub_smul_fiber {A : Type*} [CommRing A] [Algebra ℝ A] {E : A} (L : A) (c : ℝ) :
    (dncPullback (E := E) L - c • dncExc).fiber = 0 := by
  simp [dncPullback_def, dncExc_def]

private lemma dnc_sub_smul_exc {A : Type*} [CommRing A] [Algebra ℝ A] {E : A} (L : A) (c : ℝ) :
    (dncPullback (E := E) L - c • dncExc).exc = -(c • (1 : A)) := by
  simp [dncPullback_def, dncExc_def]

private lemma dnc_sub_smul_pow_base {A : Type*} [CommRing A] [Algebra ℝ A] {E : A}
    (L : A) (c : ℝ) (m : ℕ) :
    ((dncPullback (E := E) L - c • dncExc) ^ m).base = L ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, DncChowRing.mul_base, ih, dnc_sub_smul_base, pow_succ]

private lemma dnc_sub_smul_pow_eval {A : Type*} [CommRing A] [Algebra ℝ A] {E : A}
    (L : A) (c : ℝ) (m : ℕ) :
    ((dncPullback (E := E) L - c • dncExc) ^ m).base +
      E * ((dncPullback (E := E) L - c • dncExc) ^ m).exc = (L - c • E) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let z : DncChowRing E := dncPullback (E := E) L - c • dncExc
    change (z ^ (m + 1)).base + E * (z ^ (m + 1)).exc = (L - c • E) ^ (m + 1)
    change (z ^ m).base + E * (z ^ m).exc = (L - c • E) ^ m at ih
    have hzb : z.base = L := dnc_sub_smul_base L c
    have hze : z.exc = -(algebraMap ℝ A c) := by
      rw [dnc_sub_smul_exc, Algebra.smul_def, mul_one]
    rw [pow_succ, DncChowRing.mul_base, DncChowRing.mul_exc, hzb, hze, pow_succ, ← ih,
      Algebra.smul_def]
    ring

private lemma dnc_exc_mul_sub_smul_pow_fiber {A : Type*} [CommRing A] [Algebra ℝ A] {E : A}
    (L : A) (c : ℝ) (m : ℕ) :
    (dncExc * (dncPullback (E := E) L - c • dncExc) ^ m).fiber = L ^ m - (L - c • E) ^ m := by
  let z : DncChowRing E := dncPullback (E := E) L - c • dncExc
  have heval : L ^ m + E * (z ^ m).exc = (L - c • E) ^ m := by
    have h := dnc_sub_smul_pow_eval (E := E) L c m
    rw [dnc_sub_smul_pow_base] at h
    exact h
  have hexc : E * (z ^ m).exc = (L - c • E) ^ m - L ^ m := eq_sub_of_add_eq' heval
  change (dncExc * z ^ m).fiber = L ^ m - (L - c • E) ^ m
  rw [DncChowRing.mul_fiber]
  have hb : (dncExc (E := E)).base = 0 := rfl
  have hf : (dncExc (E := E)).fiber = 0 := rfl
  have he : (dncExc (E := E)).exc = 1 := rfl
  rw [hb, hf, he, zero_mul, zero_mul, add_zero, zero_sub, mul_one, hexc]; ring

private lemma hasDerivAt_dnc_fiber {A : Type*} [CommRing A] [Algebra ℝ A] {E : A}
    (deg : A →ₗ[ℝ] ℝ) (m : ℕ) (x L : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deg (x * ((dncPullback (E := E) L - s • dncExc) ^ (m + 1)).fiber))
      (((m + 1 : ℕ) : ℝ) * (deg (x * (L - t • E) ^ m) - deg (x * L ^ m))) t := by
  induction m generalizing x with
  | zero =>
    have hfun : (fun s : ℝ ↦ deg (x * ((dncPullback (E := E) L - s • dncExc) ^ 1).fiber)) =
        fun _ ↦ 0 := by ext s; rw [pow_one, dnc_sub_smul_fiber, mul_zero, map_zero]
    rw [hfun]; simpa using hasDerivAt_const t (0 : ℝ)
  | succ m ih =>
    have hfun : (fun s : ℝ ↦ deg (x * ((dncPullback (E := E) L - s • dncExc) ^ (m + 2)).fiber)) =
        fun s : ℝ ↦
          deg ((x * L) * ((dncPullback (E := E) L - s • dncExc) ^ (m + 1)).fiber) +
            s * (deg (x * (L - s • E) ^ (m + 1)) - deg (x * L ^ (m + 1))) := by
      ext s
      let z : DncChowRing E := dncPullback (E := E) L - s • dncExc
      have hzb : z.base = L := dnc_sub_smul_base L s
      have hzf : z.fiber = 0 := dnc_sub_smul_fiber L s
      have hze : z.exc = -(algebraMap ℝ A s) := by
        rw [dnc_sub_smul_exc, Algebra.smul_def, mul_one]
      have heval : L ^ (m + 1) + E * (z ^ (m + 1)).exc = (L - s • E) ^ (m + 1) := by
        have h := dnc_sub_smul_pow_eval (E := E) L s (m + 1)
        rw [dnc_sub_smul_pow_base] at h
        exact h
      have hexc : E * (z ^ (m + 1)).exc = (L - s • E) ^ (m + 1) - L ^ (m + 1) :=
        eq_sub_of_add_eq' heval
      have hfib : (z ^ (m + 2)).fiber =
          L * (z ^ (m + 1)).fiber + s • ((L - s • E) ^ (m + 1) - L ^ (m + 1)) := by
        rw [pow_succ, DncChowRing.mul_fiber, hzb, hzf, hze, mul_zero, zero_add,
          Algebra.smul_def]
        calc (z ^ (m + 1)).fiber * L - E * (z ^ (m + 1)).exc * -algebraMap ℝ A s
            = L * (z ^ (m + 1)).fiber + algebraMap ℝ A s * (E * (z ^ (m + 1)).exc) := by ring
          _ = L * (z ^ (m + 1)).fiber +
                algebraMap ℝ A s * ((L - s • E) ^ (m + 1) - L ^ (m + 1)) := by rw [hexc]
      change deg (x * (z ^ (m + 2)).fiber) =
        deg (x * L * (z ^ (m + 1)).fiber) +
          s * (deg (x * (L - s • E) ^ (m + 1)) - deg (x * L ^ (m + 1)))
      rw [hfib, mul_add, ← mul_assoc, mul_smul_comm, mul_sub, map_add, map_smul, map_sub,
        smul_eq_mul]
    rw [hfun]
    have hd := (ih (x * L)).fun_add ((hasDerivAt_id' t).fun_mul
      ((hasDerivAt_lin_mul_sub_smul_pow deg m x L E t).fun_sub
        (hasDerivAt_const t (deg (x * L ^ (m + 1))))))
    convert hd using 1
    have hsplit : deg (x * (L - t • E) ^ (m + 1)) =
        deg (x * L * (L - t • E) ^ m) - t * deg (x * E * (L - t • E) ^ m) := by
      have hmul : x * (L - t • E) ^ (m + 1) =
          x * L * (L - t • E) ^ m - t • (x * E * (L - t • E) ^ m) := by
        rw [pow_succ', ← mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      rw [hmul, map_sub, map_smul, smul_eq_mul]
    rw [hsplit, show x * L * L ^ m = x * L ^ (m + 1) by rw [pow_succ', ← mul_assoc]]
    push_cast; ring

private lemma dnc_fiber_eq_integral {A : Type*} [CommRing A] [Algebra ℝ A] {E : A}
    (deg : A →ₗ[ℝ] ℝ) (m : ℕ) (x L : A) (c : ℝ) :
    deg (x * ((dncPullback (E := E) L - c • dncExc) ^ (m + 1)).fiber) =
      ((m + 1 : ℕ) : ℝ) *
        ((∫ t in (0 : ℝ)..c, deg (x * (L - t • E) ^ m)) - c * deg (x * L ^ m)) := by
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (deg (x * (L - t • E) ^ m) - deg (x * L ^ m)))
      volume 0 c :=
    (continuous_const.mul
      ((continuous_lin_mul_sub_smul_pow deg m x L E).sub continuous_const)).intervalIntegrable 0 c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_dnc_fiber (E := E) deg m x L t) hint
  have hzero : deg (x * ((dncPullback (E := E) L - (0 : ℝ) • dncExc) ^ (m + 1)).fiber) = 0 := by
    have hfib : ∀ k : ℕ, ((dncPullback (E := E) L) ^ k).fiber = 0 ∧
        ((dncPullback (E := E) L) ^ k).exc = 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, DncChowRing.mul_fiber, DncChowRing.mul_exc, ih.1, ih.2, dncPullback_def]
        simp
    rw [zero_smul, sub_zero, (hfib (m + 1)).1, mul_zero, map_zero]
  rw [hzero, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((continuous_lin_mul_sub_smul_pow deg m x L E).intervalIntegrable 0 c)
      intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The deformation-to-the-normal-cone polarization `ℒ_c = π^* L_ε - c ℰ`. -/
noncomputable def dncPolarization (r s : ℕ) (a : ℤ) (ε c : ℝ) : DncChowRing (classE ℝ r s a) :=
  dncPullback (classL ℝ r s a ε) - c • dncExc

/-- Definitional unfolding of `dncPolarization`. -/
theorem dncPolarization_def (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    dncPolarization r s a ε c = dncPullback (classL ℝ r s a ε) - c • dncExc := by rfl

/-- The relative canonical class `K_{𝒳/ℙ¹} = π^* K + ℰ`. -/
noncomputable def dncRelCanonical (r s : ℕ) (a : ℤ) : DncChowRing (classE ℝ r s a) :=
  dncPullback (classK ℝ r s a) + dncExc

/-- Definitional unfolding of `dncRelCanonical`. -/
theorem dncRelCanonical_def (r s : ℕ) (a : ℤ) :
    dncRelCanonical r s a = dncPullback (classK ℝ r s a) + dncExc := by rfl

/-- Top self-intersection `(ℒ_c)^(n + 1)` on the compactified deformation to the normal cone. -/
noncomputable def dncTopSelfIntersection (r s : ℕ) (a : ℤ) (ε c : ℝ) : ℝ :=
  dncTopDegree (topDegree ℝ r s a) (dncPolarization r s a ε c ^ (r + s + 1))

/-- Definitional unfolding of `dncTopSelfIntersection`. -/
theorem dncTopSelfIntersection_def (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    dncTopSelfIntersection r s a ε c =
      dncTopDegree (topDegree ℝ r s a) (dncPolarization r s a ε c ^ (r + s + 1)) := by rfl

/-- Canonical intersection `K_{𝒳/ℙ¹} · (ℒ_c)^n` on the deformation to the normal cone. -/
noncomputable def dncCanonicalIntersection (r s : ℕ) (a : ℤ) (ε c : ℝ) : ℝ :=
  dncTopDegree (topDegree ℝ r s a)
    (dncRelCanonical r s a * dncPolarization r s a ε c ^ (r + s))

/-- Definitional unfolding of `dncCanonicalIntersection`. -/
theorem dncCanonicalIntersection_def (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    dncCanonicalIntersection r s a ε c =
      dncTopDegree (topDegree ℝ r s a)
        (dncRelCanonical r s a * dncPolarization r s a ε c ^ (r + s)) := by rfl

/-- Integral formula `(ℒ_c)^(n + 1) = (n + 1)! (∫₀^c α₀(t) dt - c α₀(0))`. -/
theorem dncTopSelfIntersection_eq (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    dncTopSelfIntersection r s a ε c =
      ((r + s + 1).factorial : ℝ) *
        ((∫ t in (0 : ℝ)..c, alpha0 r s a ε t) - c * alpha0 r s a ε 0) := by
  rw [dncTopSelfIntersection_def, dncTopDegree_apply, dncPolarization_def]
  have h := dnc_fiber_eq_integral (E := classE ℝ r s a) (topDegree ℝ r s a) (r + s) 1
    (classL ℝ r s a ε) c
  simp only [one_mul] at h; rw [h]
  have halpha : (fun t : ℝ ↦
      topDegree ℝ r s a ((classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s))) =
      fun t : ℝ ↦ ((r + s).factorial : ℝ) * alpha0 r s a ε t := by
    ext t; rw [alpha0_def]
    have hfac : ((r + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
  have hzero : topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)) =
      ((r + s).factorial : ℝ) * alpha0 r s a ε 0 := by simpa using congrFun halpha 0
  rw [halpha, hzero, intervalIntegral.integral_const_mul, Nat.factorial_succ]; push_cast; ring

/-- Integral formula `K_{𝒳/ℙ¹} · (ℒ_c)^n = 2 n! (c α₁(0) - ∫₀^c (α₁(t) + α₀'(t)/2) dt)`. -/
theorem dncCanonicalIntersection_eq {r s : ℕ} (hrs : 1 ≤ r + s) (a : ℤ) (ε c : ℝ) :
    dncCanonicalIntersection r s a ε c =
      2 * ((r + s).factorial : ℝ) *
        (c * alpha1 r s a ε 0 -
          ∫ t in (0 : ℝ)..c, (alpha1 r s a ε t + deriv (alpha0 r s a ε) t / 2)) := by
  rw [dncCanonicalIntersection_def, dncTopDegree_apply, dncRelCanonical_def, dncPolarization_def,
    add_mul, DncChowRing.add_fiber, map_add]
  have hK_fib : (dncPullback (E := classE ℝ r s a) (classK ℝ r s a) *
      (dncPullback (E := classE ℝ r s a) (classL ℝ r s a ε) - c • dncExc) ^ (r + s)).fiber =
      classK ℝ r s a *
        ((dncPullback (E := classE ℝ r s a) (classL ℝ r s a ε) - c • dncExc) ^ (r + s)).fiber := by
    rw [DncChowRing.mul_fiber]
    have hb : (dncPullback (E := classE ℝ r s a) (classK ℝ r s a)).base = classK ℝ r s a := rfl
    have hf : (dncPullback (E := classE ℝ r s a) (classK ℝ r s a)).fiber = 0 := rfl
    have he : (dncPullback (E := classE ℝ r s a) (classK ℝ r s a)).exc = 0 := rfl
    rw [hb, hf, he]; simp
  rw [hK_fib, dnc_exc_mul_sub_smul_pow_fiber, map_sub]
  have hK_int : topDegree ℝ r s a
      (classK ℝ r s a *
        ((dncPullback (E := classE ℝ r s a) (classL ℝ r s a ε) - c • dncExc) ^ (r + s)).fiber) =
      2 * ((r + s).factorial : ℝ) *
        (c * alpha1 r s a ε 0 - ∫ t in (0 : ℝ)..c, alpha1 r s a ε t) := by
    have h := dnc_fiber_eq_integral (E := classE ℝ r s a) (topDegree ℝ r s a) (r + s - 1)
      (classK ℝ r s a) (classL ℝ r s a ε) c
    rw [Nat.sub_add_cancel hrs] at h; rw [h]
    have halpha1 : (fun t : ℝ ↦ topDegree ℝ r s a
        (classK ℝ r s a * (classL ℝ r s a ε - t • classE ℝ r s a) ^ (r + s - 1))) =
        fun t : ℝ ↦ -(2 * ((r + s - 1).factorial : ℝ)) * alpha1 r s a ε t := by
      ext t; rw [alpha1_def]
      have hfac : ((r + s - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac]
    have hzero1 : topDegree ℝ r s a (classK ℝ r s a * classL ℝ r s a ε ^ (r + s - 1)) =
        -(2 * ((r + s - 1).factorial : ℝ)) * alpha1 r s a ε 0 := by simpa using congrFun halpha1 0
    have hfac_nat : (r + s).factorial = (r + s) * (r + s - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hrs, Nat.factorial_succ, Nat.sub_add_cancel hrs]
    have hfac : ((r + s).factorial : ℝ) = ((r + s : ℕ) : ℝ) * ((r + s - 1).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    rw [halpha1, hzero1, intervalIntegral.integral_const_mul, hfac]; ring
  have hE_int :
      topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)) -
        topDegree ℝ r s a ((classL ℝ r s a ε - c • classE ℝ r s a) ^ (r + s)) =
      -(2 * ((r + s).factorial : ℝ)) * (∫ t in (0 : ℝ)..c, deriv (alpha0 r s a ε) t / 2) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) c,
        HasDerivAt (alpha0 r s a ε) (deriv (alpha0 r s a ε) t) t := by
      intro t _
      rw [deriv_alpha0_eq_topDegree hrs a ε t]
      exact hasDerivAt_alpha0 hrs a ε t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_deriv_alpha0 hrs a ε 0 c)
    rw [intervalIntegral.integral_div, hftc, alpha0_def, alpha0_def, zero_smul, sub_zero]
    have hfac : ((r + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]; ring
  rw [hK_int, hE_int,
    intervalIntegral.integral_add (intervalIntegrable_alpha1 r s a ε 0 c)
      ((intervalIntegrable_deriv_alpha0 hrs a ε 0 c).div_const 2)]
  ring

/-- The Paul–Tian CM degree of the compactified deformation to the normal cone. -/
noncomputable def dncCmDegree (r s : ℕ) (a : ℤ) (ε c : ℝ) : ℝ :=
  PaperLib.AlgebraicGeometry.paulTianCmDegree (r + s)
    (dncTopSelfIntersection r s a ε c) (dncCanonicalIntersection r s a ε c)
    (topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)))
    (topDegree ℝ r s a (classK ℝ r s a * classL ℝ r s a ε ^ (r + s - 1)))

/-- Definitional unfolding of `dncCmDegree`. -/
theorem dncCmDegree_def (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    dncCmDegree r s a ε c = PaperLib.AlgebraicGeometry.paulTianCmDegree (r + s)
      (dncTopSelfIntersection r s a ε c) (dncCanonicalIntersection r s a ε c)
      (topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)))
      (topDegree ℝ r s a (classK ℝ r s a * classL ℝ r s a ε ^ (r + s - 1))) := by rfl

/-- The Donaldson–Futaki invariant of the compactified deformation to the normal cone. -/
noncomputable def dncDonaldsonFutaki (r s : ℕ) (a : ℤ) (ε c : ℝ) : ℝ :=
  PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant (alpha0 r s a ε 0) (alpha1 r s a ε 0)
    (-dncTopSelfIntersection r s a ε c / ((r + s + 1).factorial : ℝ))
    (dncCanonicalIntersection r s a ε c / (2 * ((r + s).factorial : ℝ)))

/-- Definitional unfolding of `dncDonaldsonFutaki`. -/
theorem dncDonaldsonFutaki_def (r s : ℕ) (a : ℤ) (ε c : ℝ) :
    dncDonaldsonFutaki r s a ε c =
      PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant (alpha0 r s a ε 0) (alpha1 r s a ε 0)
        (-dncTopSelfIntersection r s a ε c / ((r + s + 1).factorial : ℝ))
        (dncCanonicalIntersection r s a ε c / (2 * ((r + s).factorial : ℝ))) := by rfl

/-- Exact bridge between `dncDonaldsonFutaki` and `dncCmDegree` via
`AlgebraicGeometry.donaldsonFutakiInvariant_eq_paulTianCmDegree`. -/
theorem dncDonaldsonFutaki_eq_cmDegree {r s : ℕ} (hrs : 1 ≤ r + s) (a : ℤ) (ε c : ℝ)
    (hα0 : alpha0 r s a ε 0 ≠ 0) :
    dncDonaldsonFutaki r s a ε c =
      dncCmDegree r s a ε c /
        ((((r + s : ℕ) : ℝ) + 1) * topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s))) := by
  have hL_ne : topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)) ≠ 0 := fun h0 ↦
    hα0 (by rw [alpha0_def, zero_smul, sub_zero, h0, mul_zero])
  have ha0 : alpha0 r s a ε 0 =
      topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)) / ((r + s).factorial : ℝ) := by
    rw [alpha0_def, zero_smul, sub_zero, one_div_mul_eq_div]
  have ha1 : alpha1 r s a ε 0 =
      -(((r + s : ℕ) : ℝ) * topDegree ℝ r s a (classK ℝ r s a * classL ℝ r s a ε ^ (r + s - 1))) /
        (2 * ((r + s).factorial : ℝ)) := by
    rw [alpha1_def, zero_smul, sub_zero]
    have hfac_nat : (r + s).factorial = (r + s) * (r + s - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hrs, Nat.factorial_succ, Nat.sub_add_cancel hrs]
    have hfac : ((r + s).factorial : ℝ) = ((r + s : ℕ) : ℝ) * ((r + s - 1).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    have hfac_ne : ((r + s - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hhrs_ne : ((r + s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r + s ≠ 0 by omega)
    rw [hfac]; field_simp [hfac_ne, hhrs_ne]
  rw [dncDonaldsonFutaki_def, dncCmDegree_def, ha0, ha1]
  exact PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant_eq_paulTianCmDegree
    hL_ne (r + s) _ _ _

/-- Exact identity relating `dncDonaldsonFutaki` to `μ(L_ε) - μ_c(L_ε; E)`. -/
theorem dncDonaldsonFutaki_eq_slope_diff {r s : ℕ} (hrs : 1 ≤ r + s) (a : ℤ) (ε c : ℝ)
    (hα0 : alpha0 r s a ε 0 ≠ 0) (hI0 : (∫ t in (0 : ℝ)..c, alpha0 r s a ε t) ≠ 0) :
    dncDonaldsonFutaki r s a ε c =
      (2 * (∫ t in (0 : ℝ)..c, alpha0 r s a ε t) / alpha0 r s a ε 0) *
        (slopeMu r s a ε - slopeMuAlong r s a ε c) := by
  rw [dncDonaldsonFutaki_def, PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant_def,
    dncTopSelfIntersection_eq, dncCanonicalIntersection_eq hrs, slopeMu_def, slopeMuAlong_def]
  have hfac0 : ((r + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac1 : ((r + s + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hα0, hI0, hfac0, hfac1]; ring

private lemma dncCmDen_pos {r s : ℕ} {a : ℤ} {ε : ℝ} (hα0 : 0 < alpha0 r s a ε 0) :
    0 < (((r + s : ℕ) : ℝ) + 1) * topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)) := by
  have hfac : (0 : ℝ) < ((r + s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hL : 0 < topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)) := by
    rw [alpha0_def, zero_smul, sub_zero, one_div_mul_eq_div, div_pos_iff_of_pos_right hfac] at hα0
    exact hα0
  exact mul_pos (Nat.cast_add_one_pos (r + s)) hL

/-- Vanishing equivalence between `dncDonaldsonFutaki` and `μ_c(L_ε; E) - μ(L_ε) = 0`. -/
theorem dncDonaldsonFutaki_eq_zero_iff {r s : ℕ} (hrs : 1 ≤ r + s) {a : ℤ} {ε c : ℝ}
    (hα0 : 0 < alpha0 r s a ε 0) (hI0 : 0 < ∫ t in (0 : ℝ)..c, alpha0 r s a ε t) :
    dncDonaldsonFutaki r s a ε c = 0 ↔ slopeMuAlong r s a ε c - slopeMu r s a ε = 0 := by
  rw [dncDonaldsonFutaki_eq_slope_diff hrs a ε c hα0.ne' hI0.ne']
  have hpos : 0 < 2 * (∫ t in (0 : ℝ)..c, alpha0 r s a ε t) / alpha0 r s a ε 0 :=
    div_pos (mul_pos zero_lt_two hI0) hα0
  constructor
  · intro h; rcases mul_eq_zero.mp h with h0 | hdiff
    · exact absurd h0 hpos.ne'
    · linarith
  · intro h; rw [show slopeMu r s a ε - slopeMuAlong r s a ε c = 0 by linarith, mul_zero]

/-- Nonnegativity equivalence: `DF ≥ 0 ↔ IsSeshadriSlopeKSemistable`. -/
theorem dncDonaldsonFutaki_nonneg_iff {r s : ℕ} (hrs : 1 ≤ r + s) {a : ℤ} {ε c : ℝ}
    (hα0 : 0 < alpha0 r s a ε 0) (hI0 : 0 < ∫ t in (0 : ℝ)..c, alpha0 r s a ε t) :
    0 ≤ dncDonaldsonFutaki r s a ε c ↔ IsSeshadriSlopeKSemistable r s a ε c := by
  rw [dncDonaldsonFutaki_eq_slope_diff hrs a ε c hα0.ne' hI0.ne', isSeshadriSlopeKSemistable_iff]
  have hpos : 0 < 2 * (∫ t in (0 : ℝ)..c, alpha0 r s a ε t) / alpha0 r s a ε 0 :=
    div_pos (mul_pos zero_lt_two hI0) hα0
  rw [mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

/-- Positivity equivalence: `DF > 0 ↔ IsSeshadriSlopeKStable`. -/
theorem dncDonaldsonFutaki_pos_iff {r s : ℕ} (hrs : 1 ≤ r + s) {a : ℤ} {ε c : ℝ}
    (hα0 : 0 < alpha0 r s a ε 0) (hI0 : 0 < ∫ t in (0 : ℝ)..c, alpha0 r s a ε t) :
    0 < dncDonaldsonFutaki r s a ε c ↔ IsSeshadriSlopeKStable r s a ε c := by
  rw [dncDonaldsonFutaki_eq_slope_diff hrs a ε c hα0.ne' hI0.ne', isSeshadriSlopeKStable_iff]
  have hpos : 0 < 2 * (∫ t in (0 : ℝ)..c, alpha0 r s a ε t) / alpha0 r s a ε 0 :=
    div_pos (mul_pos zero_lt_two hI0) hα0
  rw [mul_pos_iff_of_pos_left hpos, sub_pos]

/-- Vanishing equivalence between `dncCmDegree` and `μ_c(L_ε; E) - μ(L_ε) = 0`. -/
theorem dncCmDegree_eq_zero_iff {r s : ℕ} (hrs : 1 ≤ r + s) {a : ℤ} {ε c : ℝ}
    (hα0 : 0 < alpha0 r s a ε 0) (hI0 : 0 < ∫ t in (0 : ℝ)..c, alpha0 r s a ε t) :
    dncCmDegree r s a ε c = 0 ↔ slopeMuAlong r s a ε c - slopeMu r s a ε = 0 := by
  rw [← dncDonaldsonFutaki_eq_zero_iff hrs hα0 hI0,
    dncDonaldsonFutaki_eq_cmDegree hrs a ε c hα0.ne', div_eq_zero_iff]
  exact (or_iff_left (dncCmDen_pos hα0).ne').symm

/-- Nonnegativity equivalence: `deg λ_CM ≥ 0 ↔ IsSeshadriSlopeKSemistable`. -/
theorem dncCmDegree_nonneg_iff {r s : ℕ} (hrs : 1 ≤ r + s) {a : ℤ} {ε c : ℝ}
    (hα0 : 0 < alpha0 r s a ε 0) (hI0 : 0 < ∫ t in (0 : ℝ)..c, alpha0 r s a ε t) :
    0 ≤ dncCmDegree r s a ε c ↔ IsSeshadriSlopeKSemistable r s a ε c := by
  rw [← dncDonaldsonFutaki_nonneg_iff hrs hα0 hI0,
    dncDonaldsonFutaki_eq_cmDegree hrs a ε c hα0.ne']
  have hden : 0 < (((r + s : ℕ) : ℝ) + 1) * topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)) :=
    dncCmDen_pos hα0
  exact ⟨fun h ↦ div_nonneg h hden.le, fun h ↦ by
    have hmul := mul_nonneg h hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at hmul⟩

/-- Positivity equivalence: `deg λ_CM > 0 ↔ IsSeshadriSlopeKStable`. -/
theorem dncCmDegree_pos_iff {r s : ℕ} (hrs : 1 ≤ r + s) {a : ℤ} {ε c : ℝ}
    (hα0 : 0 < alpha0 r s a ε 0) (hI0 : 0 < ∫ t in (0 : ℝ)..c, alpha0 r s a ε t) :
    0 < dncCmDegree r s a ε c ↔ IsSeshadriSlopeKStable r s a ε c := by
  rw [← dncDonaldsonFutaki_pos_iff hrs hα0 hI0,
    dncDonaldsonFutaki_eq_cmDegree hrs a ε c hα0.ne']
  exact (div_pos_iff_of_pos_right (dncCmDen_pos hα0)).symm

end Papers.arxiv_2609_12319
