module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Poisson Limit Covariances, Improper Integrals, and Positive Definiteness

Defines the Poisson tail, two-sided, and exact witness probabilities $H_k(a)$, $H_\cap(a)$,
$P_r(a)$, the local Poisson covariances $\mathrm{Cov}(f_i, f_j)$ under independent
$\mathrm{Poisson}(a)$ variables, proves the Gamma/IBP and Frullani exponential-sum improper
integrals, evaluates the center leading integrals ($1$, $2\log 2$, $1/(r(r-1))$) and every entry
integral $\int_0^\infty \mathrm{Cov}(f_i, f_j)\,da/a^2 = (\Sigma_K)_{i,j}$, and proves
strict positive definiteness of `ArithmeticFunction.sylowLimitCovarianceMatrix K` for `2 ≤ K`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Poisson limit probabilities -/

/-- Poisson tail probability $H_k(a) = 1 - e^{-a} \sum_{j=0}^{k-1} a^j / j!$. -/
noncomputable def poissonTailProb (k : ℕ) (a : ℝ) : ℝ :=
  1 - Real.exp (-a) * ∑ j ∈ Finset.range k, a ^ j / (j.factorial : ℝ)

lemma poissonTailProb_def (k : ℕ) (a : ℝ) :
    poissonTailProb k a =
      1 - Real.exp (-a) * ∑ j ∈ Finset.range k, a ^ j / (j.factorial : ℝ) := rfl

/-- Poisson two-sided probability $H_\cap(a) = (1 - e^{-a})^2$. -/
noncomputable def poissonTwoSidedProb (a : ℝ) : ℝ :=
  (1 - Real.exp (-a)) ^ 2

lemma poissonTwoSidedProb_def (a : ℝ) :
    poissonTwoSidedProb a = (1 - Real.exp (-a)) ^ 2 := rfl

/-- Poisson exact-count probability $P_r(a) = e^{-a} a^r / r!$. -/
noncomputable def poissonExactProb (r : ℕ) (a : ℝ) : ℝ :=
  Real.exp (-a) * (a ^ r / (r.factorial : ℝ))

lemma poissonExactProb_def (r : ℕ) (a : ℝ) :
    poissonExactProb r a = Real.exp (-a) * (a ^ r / (r.factorial : ℝ)) := rfl

/-- Poisson occupancy probability $H_h(a)$ indexed by $h \in \mathcal{H}$. -/
noncomputable def poissonOccProb {K : ℕ} (h : Fin K ⊕ Unit) (a : ℝ) : ℝ :=
  match h with
  | Sum.inl i => poissonTailProb (i.1 + 2) a
  | Sum.inr () => poissonTwoSidedProb a

@[simp] lemma poissonOccProb_inl {K : ℕ} (i : Fin K) (a : ℝ) :
    poissonOccProb (Sum.inl i) a = poissonTailProb (i.1 + 2) a := rfl

@[simp] lemma poissonOccProb_inr {K : ℕ} (a : ℝ) :
    poissonOccProb (Sum.inr () : Fin K ⊕ Unit) a = poissonTwoSidedProb a := rfl

@[simp] lemma poissonTailProb_zero (a : ℝ) : poissonTailProb 0 a = 1 := by
  simp [poissonTailProb]

lemma poissonTailProb_one (a : ℝ) : poissonTailProb 1 a = 1 - Real.exp (-a) := by
  simp [poissonTailProb]

lemma poissonTailProb_two (a : ℝ) :
    poissonTailProb 2 a = 1 - (1 + a) * Real.exp (-a) := by
  simp [poissonTailProb, Finset.sum_range_succ]; ring

/-- Difference identity `eq:centerdifference`: $H_r(a) - H_{r+1}(a) = P_r(a)$. -/
lemma poissonTailProb_sub_succ (r : ℕ) (a : ℝ) :
    poissonTailProb r a - poissonTailProb (r + 1) a = poissonExactProb r a := by
  rw [poissonTailProb_def, poissonTailProb_def, Finset.sum_range_succ, mul_add]
  simp only [poissonExactProb]; ring

lemma continuous_poissonTailProb (k : ℕ) : Continuous (poissonTailProb k) := by
  unfold poissonTailProb; fun_prop

lemma continuous_poissonTwoSidedProb : Continuous poissonTwoSidedProb := by
  unfold poissonTwoSidedProb; fun_prop

lemma continuous_poissonExactProb (r : ℕ) : Continuous (poissonExactProb r) := by
  unfold poissonExactProb; fun_prop

lemma hasDerivAt_poissonTailProb {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    HasDerivAt (poissonTailProb k) (poissonExactProb (k - 1) a) a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1), x ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range m, a ^ j / (j.factorial : ℝ)) a := by
    induction m with
    | zero => simpa using hasDerivAt_const a (1 : ℝ)
    | succ m ih =>
      have hterm : HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / ((m + 1).factorial : ℝ))
          (a ^ m / (m.factorial : ℝ)) a := by
        convert (hasDerivAt_pow (m + 1) a).div_const (((m + 1).factorial : ℕ) : ℝ) using 1
        rw [Nat.factorial_succ]; push_cast
        have hm : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      convert ih.add hterm using 1 <;> [ext x; skip] <;> simp [Finset.sum_range_succ]
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-a)) a := by
    convert (Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_neg a) using 1 <;> first | rfl | ring
  convert (hasDerivAt_const a (1 : ℝ)).sub (hexp.mul hsum) using 1
  · ext x; simp [poissonTailProb]
  · simp [poissonExactProb, Finset.sum_range_succ]; ring

lemma poissonExactProb_nonneg {r : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ poissonExactProb r a := by unfold poissonExactProb; positivity

lemma poissonTailProb_nonneg {k : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ poissonTailProb k a := by
  rw [poissonTailProb_def, sub_nonneg, ← le_div_iff₀' (Real.exp_pos (-a))]
  simpa [Real.exp_neg, div_eq_mul_inv] using Real.sum_le_exp_of_nonneg ha k

lemma poissonTailProb_le_one {k : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    poissonTailProb k a ≤ 1 := by
  rw [poissonTailProb_def, sub_le_self_iff]
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ by positivity)

lemma poissonExactProb_le_one {r : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    poissonExactProb r a ≤ 1 := by
  rw [← poissonTailProb_sub_succ r a]
  linarith [poissonTailProb_le_one (k := r) ha, poissonTailProb_nonneg (k := r + 1) ha]

lemma poissonTwoSidedProb_nonneg (a : ℝ) : 0 ≤ poissonTwoSidedProb a := sq_nonneg _

lemma poissonTwoSidedProb_le_one {a : ℝ} (ha : 0 ≤ a) : poissonTwoSidedProb a ≤ 1 := by
  rw [poissonTwoSidedProb_def]
  nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha), Real.exp_pos (-a)]

lemma poissonTailProb_two_le_sq_div_two {a : ℝ} (ha : 0 ≤ a) :
    poissonTailProb 2 a ≤ a ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - poissonTailProb 2 x
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ x * (1 - Real.exp (-x))) (convex_Ici 0)
      (fun x _ ↦ (continuous_pow 2 |>.div_const 2 |>.sub
        (continuous_poissonTailProb 2)).continuousWithinAt)
      (fun x _ ↦ by
        convert ((by convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring :
          HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x).sub
          (hasDerivAt_poissonTailProb (k := 2) (by decide) x)).hasDerivWithinAt using 1
        simp [poissonExactProb]; ring)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact mul_nonneg hx.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))))
  linarith [hmono Set.self_mem_Ici ha ha,
    show g 0 = 0 by simp [g, poissonTailProb, Finset.sum_range_succ],
    show g a = a ^ 2 / 2 - poissonTailProb 2 a from rfl]

lemma poissonTailProb_antitone_nat {k m : ℕ} (hkm : k ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    poissonTailProb m a ≤ poissonTailProb k a := by
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih =>
    linarith [poissonTailProb_sub_succ m a, poissonExactProb_nonneg (r := m) ha, ih]

lemma poissonTailProb_le_sq {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    poissonTailProb k a ≤ a ^ 2 := by
  linarith [poissonTailProb_antitone_nat hk ha, poissonTailProb_two_le_sq_div_two ha, sq_nonneg a]

lemma poissonTwoSidedProb_le_sq {a : ℝ} (ha : 0 ≤ a) : poissonTwoSidedProb a ≤ a ^ 2 := by
  rw [poissonTwoSidedProb_def]
  exact pow_le_pow_left₀ (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)])
    (by linarith [Real.add_one_le_exp (-a)]) 2

lemma poissonExactProb_le_sq {r : ℕ} (hr : 2 ≤ r) {a : ℝ} (ha : 0 ≤ a) :
    poissonExactProb r a ≤ a ^ 2 := by
  rw [← poissonTailProb_sub_succ]
  linarith [poissonTailProb_le_sq hr ha, poissonTailProb_nonneg (k := r + 1) ha]

lemma abs_poissonTailProb_sub_le {k : ℕ} (hk : 1 ≤ k) {s a : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) :
    |poissonTailProb k s - poissonTailProb k a| ≤ |s - a| := by
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := poissonTailProb k) (f' := fun x ↦ poissonExactProb (k - 1) x) (C := 1)
      (fun x _ ↦ (hasDerivAt_poissonTailProb hk x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (poissonExactProb_nonneg hx)]
        exact poissonExactProb_le_one hx) ha hs

private lemma abs_one_sub_exp_sub_le {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    |(1 - Real.exp (-s)) - (1 - Real.exp (-a))| ≤ |s - a| := by
  simpa only [poissonTailProb_one] using abs_poissonTailProb_sub_le (k := 1) le_rfl hs ha

lemma abs_one_sub_exp_mul_sub_sq_le {s t a : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    |(1 - Real.exp (-s)) * (1 - Real.exp (-t)) - (1 - Real.exp (-a)) ^ 2| ≤
      |s - a| + |t - a| := by
  have hs0 : |1 - Real.exp (-s)| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)],
      by linarith [Real.exp_pos (-s)]⟩
  have ha0 : |1 - Real.exp (-a)| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)],
      by linarith [Real.exp_pos (-a)]⟩
  calc |(1 - Real.exp (-s)) * (1 - Real.exp (-t)) - (1 - Real.exp (-a)) ^ 2|
      = |(1 - Real.exp (-s)) * ((1 - Real.exp (-t)) - (1 - Real.exp (-a))) +
          ((1 - Real.exp (-s)) - (1 - Real.exp (-a))) * (1 - Real.exp (-a))| := by
        congr 1; ring
    _ ≤ |1 - Real.exp (-s)| * |(1 - Real.exp (-t)) - (1 - Real.exp (-a))| +
          |(1 - Real.exp (-s)) - (1 - Real.exp (-a))| * |1 - Real.exp (-a)| := by
        grw [abs_add_le, abs_mul, abs_mul]
    _ ≤ 1 * |t - a| + |s - a| * 1 := add_le_add
        (mul_le_mul hs0 (abs_one_sub_exp_sub_le ht ha) (abs_nonneg _) zero_le_one)
        (mul_le_mul (abs_one_sub_exp_sub_le hs ha) ha0 (abs_nonneg _) (abs_nonneg _))
    _ = |s - a| + |t - a| := by ring

lemma abs_poissonExactProb_sub_le (r : ℕ) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    |poissonExactProb r s - poissonExactProb r a| ≤ 2 * |s - a| := by
  rcases r with _ | r
  · simp only [poissonExactProb, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [show Real.exp (-s) - Real.exp (-a) =
        -((1 - Real.exp (-s)) - (1 - Real.exp (-a))) by ring, abs_neg]
    linarith [abs_one_sub_exp_sub_le hs ha, abs_nonneg (s - a)]
  · rw [← poissonTailProb_sub_succ (r + 1) s, ← poissonTailProb_sub_succ (r + 1) a,
      show (poissonTailProb (r + 1) s - poissonTailProb (r + 2) s) -
          (poissonTailProb (r + 1) a - poissonTailProb (r + 2) a) =
        (poissonTailProb (r + 1) s - poissonTailProb (r + 1) a) -
          (poissonTailProb (r + 2) s - poissonTailProb (r + 2) a) by ring]
    linarith [abs_sub (poissonTailProb (r + 1) s - poissonTailProb (r + 1) a)
        (poissonTailProb (r + 2) s - poissonTailProb (r + 2) a),
      abs_poissonTailProb_sub_le (k := r + 1) (by omega) hs ha,
      abs_poissonTailProb_sub_le (k := r + 2) (by omega) hs ha]

end ProbabilityTheory

namespace MeasureTheory

/-! ### Gamma/IBP integrals, Frullani identities, and improper integral convergence -/

private lemma pow_mul_exp_neg_bound (m : ℕ) {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ a ^ m * Real.exp (-c * a) ∧
      a ^ m * Real.exp (-c * a) ≤
        ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * a) := by
  have hc2 : 0 < c / 2 := half_pos hc
  refine ⟨by positivity, ?_⟩
  have hterm : (c / 2 * a) ^ m / (m.factorial : ℝ) ≤ Real.exp (c / 2 * a) :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ (c / 2 * a) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg hc2.le ha) (m + 1))
  have hpow : a ^ m ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (c / 2 * a) := by
    calc a ^ m = ((m.factorial : ℝ) / (c / 2) ^ m) *
          ((c / 2 * a) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; field_simp
      _ ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (c / 2 * a) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
  calc a ^ m * Real.exp (-c * a)
      ≤ ((m.factorial : ℝ) / (c / 2) ^ m * Real.exp (c / 2 * a)) * Real.exp (-c * a) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (m.factorial : ℝ) / (c / 2) ^ m * Real.exp (-(c / 2) * a) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun a : ℝ ↦ a ^ m * Real.exp (-c * a)) (Set.Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 0).const_mul
    ((m.factorial : ℝ) / (c / 2) ^ m)).mono' (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ by
      have hb := pow_mul_exp_neg_bound m hc ha.le; rw [Real.norm_of_nonneg hb.1]; exact hb.2)

private lemma tendsto_pow_mul_exp_neg_atTop (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ ↦ a ^ m * Real.exp (-c * a)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ ↦ ((m.factorial : ℝ) / (c / 2) ^ m) *
      Real.exp (-(c / 2) * a)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x := -(c / 2))).neg_mul_atTop (by linarith) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_ge_atTop 0 |>.mono fun a ha ↦ (pow_mul_exp_neg_bound m hc ha).1)
    (eventually_ge_atTop 0 |>.mono fun a ha ↦ (pow_mul_exp_neg_bound m hc ha).2)

/-- Gamma/IBP integral: $\int_0^\infty a^m e^{-ca}\,da = m! / c^{m+1}$ for $c > 0$. -/
theorem integral_pow_mul_exp_neg_Ioi (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ a in Set.Ioi (0 : ℝ), a ^ m * Real.exp (-c * a) =
      (m.factorial : ℝ) / c ^ (m + 1) := by
  induction m with
  | zero =>
    simpa [Nat.factorial_zero, neg_div_neg_eq] using
      integral_exp_mul_Ioi (a := -c) (neg_lt_zero.mpr hc) 0
  | succ m ih =>
    let u : ℝ → ℝ := fun a ↦ a ^ (m + 1)
    let u' : ℝ → ℝ := fun a ↦ ((m + 1 : ℕ) : ℝ) * a ^ m
    let v : ℝ → ℝ := fun a ↦ -Real.exp (-c * a) / c
    let v' : ℝ → ℝ := fun a ↦ Real.exp (-c * a)
    have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' x) x :=
      fun x _ ↦ by simpa [u, u'] using hasDerivAt_pow (m + 1) x
    have hv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x := fun x _ ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (Real.exp (-c * x) * (-c)) x := by
        convert (Real.hasDerivAt_exp (-c * x)).comp x ((hasDerivAt_id x).const_mul (-c))
          using 1 <;> first | rfl | ring
      convert h.neg.div_const c using 1; simp only [v']; field_simp
    have huv' : IntegrableOn (u * v') (Set.Ioi 0) := integrableOn_pow_mul_exp_neg_Ioi (m + 1) hc
    have hu'v : IntegrableOn (u' * v) (Set.Ioi 0) :=
      ((integrableOn_pow_mul_exp_neg_Ioi m hc).const_mul (-((m + 1 : ℕ) : ℝ) / c)).congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ by
          simp only [u', v, Pi.mul_apply]; ring)
    have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (u * v) := by unfold u v; fun_prop
      have h0 : (u * v) 0 = 0 := by simp [u, v]
      simpa only [h0] using (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (u * v) (𝓝[>] 0) (𝓝 ((u * v) 0)))
    have hinf : Tendsto (u * v) atTop (𝓝 0) := by
      rw [show (u * v) = fun a ↦ (-1 / c) * (a ^ (m + 1) * Real.exp (-c * a)) by
        ext a; simp only [u, v, Pi.mul_apply]; ring]
      simpa using tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop (m + 1) hc)
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
    have heq2 : ∫ x in Set.Ioi (0 : ℝ), u' x * v x =
        (-((m + 1 : ℕ) : ℝ) / c) * ∫ a in Set.Ioi (0 : ℝ), a ^ m * Real.exp (-c * a) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp only [u', v]; ring
    change (∫ a in Set.Ioi (0 : ℝ), u a * v' a) = _ at hibp
    rw [heq2, ih] at hibp
    rw [show ∫ a in Set.Ioi (0 : ℝ), a ^ (m + 1) * Real.exp (-c * a) =
        ∫ a in Set.Ioi (0 : ℝ), u a * v' a from rfl, hibp, Nat.factorial_succ]
    push_cast; rw [pow_succ]; field_simp; ring

private lemma tendsto_mul_inv_nhdsGT {f : ℝ → ℝ} (C : ℝ)
    (hf : ∀ a > 0, |f a| ≤ C * a ^ 2) :
    Tendsto (fun a : ℝ ↦ f a * -a⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ ↦ max C 0 * a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := max C 0)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos ha]
  calc |f a| * a⁻¹ ≤ (max C 0 * a ^ 2) * a⁻¹ :=
        mul_le_mul_of_nonneg_right ((hf a ha).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg a))) (inv_nonneg.mpr ha.le)
    _ = max C 0 * a := by field_simp

private lemma tendsto_mul_inv_atTop {f : ℝ → ℝ} (C : ℝ) (hf : ∀ a ≥ 1, |f a| ≤ C) :
    Tendsto (fun a : ℝ ↦ f a * -a⁻¹) atTop (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ ↦ max C 0 * a⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := max C 0)).mul tendsto_inv_atTop_zero
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop 1] with a ha1
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos ha0]
  exact mul_le_mul_of_nonneg_right ((hf a ha1).trans (le_max_left _ _)) (inv_nonneg.mpr ha0.le)

private lemma integral_div_sq_ibp {u u' : ℝ → ℝ}
    (hu : ∀ a ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' a) a)
    (huv : IntegrableOn (fun a : ℝ ↦ u a / a ^ 2) (Set.Ioi 0))
    (hu'v : IntegrableOn (fun a : ℝ ↦ u' a / a) (Set.Ioi 0))
    (C₀ C₁ : ℝ)
    (h0 : ∀ a > 0, |u a| ≤ C₀ * a ^ 2) (h1 : ∀ a ≥ 1, |u a| ≤ C₁) :
    ∫ a in Set.Ioi (0 : ℝ), u a / a ^ 2 = ∫ a in Set.Ioi (0 : ℝ), u' a / a := by
  let v : ℝ → ℝ := fun a ↦ -a⁻¹
  let v' : ℝ → ℝ := fun a ↦ (a ^ 2)⁻¹
  have hv : ∀ a ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' a) a := fun a ha ↦ by
    convert (hasDerivAt_inv (ne_of_gt ha)).neg using 1; simp [v']
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
    (by simpa only [Pi.mul_def, v', div_eq_mul_inv] using huv)
    (hu'v.neg.congr ((ae_restrict_mem measurableSet_Ioi).mono fun a _ ↦ by
      simp only [v, Pi.mul_apply, Pi.neg_apply, div_eq_mul_inv]; ring))
    (tendsto_mul_inv_nhdsGT C₀ h0) (tendsto_mul_inv_atTop C₁ h1)
  have heq1 : ∫ x in Set.Ioi (0 : ℝ), u x * v' x = ∫ a in Set.Ioi (0 : ℝ), u a / a ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by simp [v', div_eq_mul_inv]
  have heq2 : ∫ x in Set.Ioi (0 : ℝ), u' x * v x = -∫ a in Set.Ioi (0 : ℝ), u' a / a := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by
      simp only [v, div_eq_mul_inv]; ring
  rw [heq1, heq2] at hibp; linarith

private lemma abs_exp_neg_sub_exp_neg_le {b₁ b₂ a : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (ha : 0 ≤ a) :
    |Real.exp (-b₁ * a) - Real.exp (-b₂ * a)| ≤ |b₁ - b₂| * a := by
  have hmvt :=
    (convex_Icc (min b₁ b₂) (max b₁ b₂)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun b : ℝ ↦ Real.exp (-b * a)) (f' := fun t : ℝ ↦ -a * Real.exp (-t * a))
      (C := a)
      (fun t _ ↦ by
        have h := (Real.hasDerivAt_exp (-t * a)).comp t (((hasDerivAt_id t).neg).mul_const a)
        convert h.hasDerivWithinAt using 1
        · ext b; simp [neg_mul]
        · ring)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := (le_min hb₁.le hb₂.le).trans ht.1
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (by nlinarith)))
      (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
      (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
  simpa only [Real.norm_eq_abs, mul_comm a] using hmvt

private lemma integrableOn_exp_neg_sub_exp_neg_div_Ioi {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun a : ℝ ↦ a⁻¹ * (Real.exp (-b * a) - Real.exp (-1 * a)))
      (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun a : ℝ ↦ a⁻¹ * (Real.exp (-b * a) - Real.exp (-1 * a)))
      (Set.Ioc 0 1) := by
    refine Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) (by fun_prop) (M := |b - 1|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have ha0 : a ≠ 0 := ne_of_gt ha.1
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ha.1]
    calc a⁻¹ * |Real.exp (-b * a) - Real.exp (-1 * a)|
        ≤ a⁻¹ * (|b - 1| * a) :=
          mul_le_mul_of_nonneg_left (abs_exp_neg_sub_exp_neg_le hb zero_lt_one ha.1.le)
            (inv_nonneg.mpr ha.1.le)
      _ = |b - 1| := by field_simp
  have h2 : IntegrableOn (fun a : ℝ ↦ a⁻¹ * (Real.exp (-b * a) - Real.exp (-1 * a)))
      (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun a : ℝ ↦ Real.exp (-b * a) + Real.exp (-1 * a))
        (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 1).add
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) 1)
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (zero_lt_one.trans ha)]
    refine (mul_le_mul (inv_le_one_of_one_le₀ ha.le)
      ((abs_sub _ _).trans_eq (by rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using h1.union h2

private lemma sum_mul_exp_neg_div_eq {ι : Type*} (s : Finset ι) (c b : ι → ℝ)
    (hsum : ∑ ν ∈ s, c ν = 0) :
    (fun a : ℝ ↦ (∑ ν ∈ s, c ν * Real.exp (-b ν * a)) / a) =
      fun a : ℝ ↦
        ∑ ν ∈ s, c ν * (a⁻¹ * (Real.exp (-b ν * a) - Real.exp (-1 * a))) := by
  ext a
  calc (∑ ν ∈ s, c ν * Real.exp (-b ν * a)) / a
      = (∑ ν ∈ s, c ν * Real.exp (-b ν * a) -
          (∑ ν ∈ s, c ν) * Real.exp (-1 * a)) / a := by rw [hsum, zero_mul, sub_zero]
    _ = (∑ ν ∈ s, c ν * (Real.exp (-b ν * a) - Real.exp (-1 * a))) / a := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun ν _ ↦ by ring
    _ = ∑ ν ∈ s, c ν * (a⁻¹ * (Real.exp (-b ν * a) - Real.exp (-1 * a))) := by
        rw [div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun ν _ ↦ by ring

lemma integrableOn_sum_mul_exp_neg_div_Ioi {ι : Type*} (s : Finset ι) (c b : ι → ℝ)
    (hb : ∀ ν ∈ s, 0 < b ν) (hsum : ∑ ν ∈ s, c ν = 0) :
    IntegrableOn (fun a : ℝ ↦ (∑ ν ∈ s, c ν * Real.exp (-b ν * a)) / a)
      (Set.Ioi 0) := by
  rw [sum_mul_exp_neg_div_eq s c b hsum]
  exact integrable_finsetSum s fun ν hν ↦
    (integrableOn_exp_neg_sub_exp_neg_div_Ioi (hb ν hν)).const_mul (c ν)

/-- Frullani exponential-sum identity (order $1/a$): if $\sum_\nu c_\nu = 0$ and $b_\nu > 0$,
then $\int_0^\infty (\sum_\nu c_\nu e^{-b_\nu a}) / a\,da = -\sum_\nu c_\nu \log b_\nu$. -/
theorem integral_sum_mul_exp_neg_div_Ioi {ι : Type*} (s : Finset ι) (c b : ι → ℝ)
    (hb : ∀ ν ∈ s, 0 < b ν) (hsum : ∑ ν ∈ s, c ν = 0) :
    ∫ a in Set.Ioi (0 : ℝ), (∑ ν ∈ s, c ν * Real.exp (-b ν * a)) / a =
      -∑ ν ∈ s, c ν * Real.log (b ν) := by
  rw [sum_mul_exp_neg_div_eq s c b hsum,
    integral_finsetSum s fun ν hν ↦
      (integrableOn_exp_neg_sub_exp_neg_div_Ioi (hb ν hν)).const_mul (c ν),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [integral_const_mul]
  have hL : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    convert (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) using 1
    · rfl
    · simp
  have hfrull := Frullani.integral_Ioi_eq (f := fun x : ℝ ↦ Real.exp (-x))
    ((Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (hb ν hν) zero_lt_one hL (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    (by simpa only [smul_eq_mul, neg_mul, one_mul] using
      integrableOn_exp_neg_sub_exp_neg_div_Ioi (hb ν hν))
  have hterm : ∫ x in Set.Ioi (0 : ℝ), x⁻¹ * (Real.exp (-b ν * x) - Real.exp (-1 * x)) =
      -Real.log (b ν) := by
    convert hfrull using 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [smul_eq_mul, neg_mul]
    · simp
  rw [hterm]; ring

private lemma abs_exp_neg_sub_linear_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - (1 - x)| ≤ x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t)
  let h : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - g t
  have hdg : ∀ t : ℝ, HasDerivAt g (-Real.exp (-t) + 1) t := fun t ↦ by
    convert ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).sub
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) using 1 <;> first | rfl | ring
  have hg_nonneg : 0 ≤ g x := by
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ -Real.exp (-t) + 1) (convex_Ici 0)
        (fun t _ ↦ (by unfold g; fun_prop : Continuous g).continuousWithinAt)
        (fun t _ ↦ (hdg t).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)])
    linarith [hmono Set.self_mem_Ici hx hx, show g 0 = 0 by simp [g]]
  have hh_nonneg : 0 ≤ h x := by
    have hmono : MonotoneOn h (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ t - (-Real.exp (-t) + 1))
        (convex_Ici 0) (fun t _ ↦ (by unfold h g; fun_prop : Continuous h).continuousWithinAt)
        (fun t _ ↦ (((by convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring :
          HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t)).sub (hdg t)).hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Ici] at ht; linarith [Real.add_one_le_exp (-t)])
    linarith [hmono Set.self_mem_Ici hx hx, show h 0 = 0 by simp [h, g]]
  rw [abs_of_nonneg hg_nonneg]; linarith [show h x = x ^ 2 / 2 - g x from rfl]

private lemma sum_mul_exp_neg_bound_near_zero {ι : Type*} (s : Finset ι) (c b : ι → ℝ)
    (hb : ∀ ν ∈ s, 0 < b ν) (hsum : ∑ ν ∈ s, c ν = 0)
    (hsum1 : ∑ ν ∈ s, c ν * b ν = 0) {a : ℝ} (ha : 0 ≤ a) :
    |∑ ν ∈ s, c ν * Real.exp (-b ν * a)| ≤
      (∑ ν ∈ s, |c ν| * (b ν ^ 2 / 2)) * a ^ 2 := by
  have hrew : ∑ ν ∈ s, c ν * Real.exp (-b ν * a) =
      ∑ ν ∈ s, c ν * (Real.exp (-b ν * a) - (1 - b ν * a)) := by
    calc ∑ ν ∈ s, c ν * Real.exp (-b ν * a)
        = ∑ ν ∈ s, c ν * Real.exp (-b ν * a) - (∑ ν ∈ s, c ν) * 1 +
            (∑ ν ∈ s, c ν * b ν) * a := by rw [hsum, hsum1]; ring
      _ = ∑ ν ∈ s, c ν * (Real.exp (-b ν * a) - (1 - b ν * a)) := by
        rw [Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hrew]
  calc |∑ ν ∈ s, c ν * (Real.exp (-b ν * a) - (1 - b ν * a))|
      ≤ ∑ ν ∈ s, |c ν| * |Real.exp (-(b ν * a)) - (1 - b ν * a)| := by
        grw [Finset.abs_sum_le_sum_abs]
        exact le_of_eq (Finset.sum_congr rfl fun ν _ ↦ by rw [abs_mul, neg_mul])
    _ ≤ ∑ ν ∈ s, |c ν| * ((b ν * a) ^ 2 / 2) := Finset.sum_le_sum fun ν hν ↦
        mul_le_mul_of_nonneg_left
          (abs_exp_neg_sub_linear_le (mul_nonneg (hb ν hν).le ha)) (abs_nonneg _)
    _ = (∑ ν ∈ s, |c ν| * (b ν ^ 2 / 2)) * a ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ν _ ↦ by ring

lemma integrableOn_sum_mul_exp_neg_div_sq_Ioi {ι : Type*} (s : Finset ι) (c b : ι → ℝ)
    (hb : ∀ ν ∈ s, 0 < b ν) (hsum : ∑ ν ∈ s, c ν = 0)
    (hsum1 : ∑ ν ∈ s, c ν * b ν = 0) :
    IntegrableOn (fun a : ℝ ↦ (∑ ν ∈ s, c ν * Real.exp (-b ν * a)) / a ^ 2)
      (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun a ↦ ∑ ν ∈ s, c ν * Real.exp (-b ν * a)
  have hfmeas : Measurable (fun a : ℝ ↦ f a / a ^ 2) :=
    (Continuous.measurable (by unfold f; continuity)).div (continuous_pow 2).measurable
  have h1 : IntegrableOn (fun a : ℝ ↦ f a / a ^ 2) (Set.Ioc 0 1) := by
    refine Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne)
      hfmeas.aestronglyMeasurable (M := ∑ ν ∈ s, |c ν| * (b ν ^ 2 / 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ha.1),
      div_le_iff₀ (sq_pos_of_pos ha.1)]
    exact sum_mul_exp_neg_bound_near_zero s c b hb hsum hsum1 ha.1.le
  have h2 : IntegrableOn (fun a : ℝ ↦ f a / a ^ 2) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun a : ℝ ↦ (∑ ν ∈ s, |c ν|) * a ^ (-2 : ℝ))
        (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hdom.mono' hfmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : 0 < a := zero_lt_one.trans ha
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ha0), Real.rpow_neg ha0.le,
      Real.rpow_two, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sq_nonneg a))
    calc |f a| ≤ ∑ ν ∈ s, |c ν * Real.exp (-b ν * a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ν ∈ s, |c ν| := Finset.sum_le_sum fun ν hν ↦ by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [hb ν hν]))
  simpa only [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using h1.union h2

/-- Frullani exponential-sum identity (order $1/a^2$): if $\sum_\nu c_\nu = \sum_\nu c_\nu
b_\nu = 0$ and $b_\nu > 0$, then
$\int_0^\infty (\sum_\nu c_\nu e^{-b_\nu a}) / a^2\,da = \sum_\nu c_\nu b_\nu \log b_\nu$. -/
theorem integral_sum_mul_exp_neg_div_sq_Ioi {ι : Type*} (s : Finset ι) (c b : ι → ℝ)
    (hb : ∀ ν ∈ s, 0 < b ν) (hsum : ∑ ν ∈ s, c ν = 0)
    (hsum1 : ∑ ν ∈ s, c ν * b ν = 0) :
    ∫ a in Set.Ioi (0 : ℝ), (∑ ν ∈ s, c ν * Real.exp (-b ν * a)) / a ^ 2 =
      ∑ ν ∈ s, c ν * b ν * Real.log (b ν) := by
  have hfrull := integral_sum_mul_exp_neg_div_Ioi s (fun ν ↦ c ν * b ν) b hb hsum1
  let u : ℝ → ℝ := fun a ↦ ∑ ν ∈ s, c ν * Real.exp (-b ν * a)
  let u' : ℝ → ℝ := fun a ↦ -∑ ν ∈ s, (c ν * b ν) * Real.exp (-b ν * a)
  have hu : ∀ a ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' a) a := fun a _ ↦ by
    have h := HasDerivAt.fun_sum (u := s) (fun ν _ ↦
      ((Real.hasDerivAt_exp (-b ν * a)).comp a
        ((hasDerivAt_id a).const_mul (-b ν))).const_mul (c ν))
    convert h using 1
    · rfl
    · rw [show u' a = ∑ ν ∈ s, -(c ν * b ν * Real.exp (-b ν * a)) from
        (Finset.sum_neg_distrib (s := s)
          (f := fun ν ↦ c ν * b ν * Real.exp (-b ν * a))).symm]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have hu'v : IntegrableOn (fun a : ℝ ↦ u' a / a) (Set.Ioi 0) :=
    (integrableOn_sum_mul_exp_neg_div_Ioi s (fun ν ↦ c ν * b ν) b hb hsum1).neg.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun a _ ↦ by
        simp only [u', Pi.neg_apply, neg_div])
  have hibp := integral_div_sq_ibp hu
    (integrableOn_sum_mul_exp_neg_div_sq_Ioi s c b hb hsum hsum1) hu'v
    (∑ ν ∈ s, |c ν| * (b ν ^ 2 / 2)) (∑ ν ∈ s, |c ν|)
    (fun a ha ↦ sum_mul_exp_neg_bound_near_zero s c b hb hsum hsum1 ha.le)
    (fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν hν ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hb ν hν]))))
  have heq : ∫ a in Set.Ioi (0 : ℝ), u' a / a =
      -∫ a in Set.Ioi (0 : ℝ), (∑ ν ∈ s, (c ν * b ν) * Real.exp (-b ν * a)) / a := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by simp [u', neg_div]
  rw [hibp, heq, hfrull]; ring

/-- For any function integrable on `(0, ∞)`, `∫ a in p.1..p.2, g a` converges to
`∫ a in Set.Ioi 0, g a` along `(𝓝[>] 0) ×ˢ atTop`. -/
theorem tendsto_intervalIntegral_Ioi_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ a in p.1..p.2, g a) ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (∫ a in Set.Ioi 0, g a)) := by
  have hg01 : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hg.mono_set Set.Ioc_subset_Ioi_self)
  have hg1inf : IntegrableOn g (Set.Ioi 1) := hg.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hleft : Tendsto (fun u : ℝ ↦ ∫ a in u..1, g a) (𝓝[>] 0)
      (𝓝 (∫ a in Set.Ioc 0 1, g a)) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ ∫ a in (0 : ℝ)..u, g a) (Set.Icc 0 1) := by
      simpa only [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hg01 Set.left_mem_uIcc
    have ht0 : Tendsto (fun u : ℝ ↦ ∫ a in (0 : ℝ)..u, g a) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hcont 0 (Set.left_mem_Icc.mpr zero_le_one)).mono_left
        (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at h0; simpa using h0
    refine ((by simpa [intervalIntegral.integral_of_le zero_le_one] using
        tendsto_const_nhds.sub ht0 : Tendsto (fun u : ℝ ↦ (∫ a in (0 : ℝ)..1, g a) -
          ∫ a in (0 : ℝ)..u, g a) (𝓝[>] 0) (𝓝 (∫ a in Set.Ioc 0 1, g a)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with u hu0 hu1
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg01.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hu0.le hu1.le)))
      (hg01.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hu0.le hu1.le)))]
  have hunion : (∫ a in Set.Ioc (0 : ℝ) 1, g a) + ∫ a in Set.Ioi 1, g a =
      ∫ a in Set.Ioi (0 : ℝ), g a := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hg.mono_set Set.Ioc_subset_Ioi_self) hg1inf]
  have hsum := (hleft.comp tendsto_fst).add
    ((intervalIntegral_tendsto_integral_Ioi 1 hg1inf tendsto_id).comp tendsto_snd)
  rw [hunion] at hsum
  refine hsum.congr' ?_
  filter_upwards [prod_mem_prod (nhdsWithin_mono 0 (fun _ h ↦ h) (Ioo_mem_nhdsGT zero_lt_one))
    (eventually_ge_atTop 1)] with ⟨u, v⟩ ⟨⟨hu0, hu1⟩, hv1⟩
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu1.le).mpr
      (hg.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hu0.le))))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv1).mpr
      (hg.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one))))

/-- Reciprocal-endpoint form of `tendsto_intervalIntegral_Ioi_of_integrableOn`:
`∫ a in (1/β)..(1/α), g a → ∫ a in Set.Ioi 0, g a`
as `(α, β) → (𝓝[>] 0) ×ˢ atTop`. -/
theorem tendsto_intervalIntegral_inv_Ioi_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ a in (1 / p.2)..(1 / p.1), g a) ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (∫ a in Set.Ioi 0, g a)) := by
  have h1 : Tendsto (fun β : ℝ ↦ 1 / β) atTop (𝓝[>] 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_nhdsGT_zero
  have h2 : Tendsto (fun α : ℝ ↦ 1 / α) (𝓝[>] 0) atTop := by
    simp_rw [one_div]; exact tendsto_inv_nhdsGT_zero
  exact (tendsto_intervalIntegral_Ioi_of_integrableOn hg).comp
    ((h1.comp tendsto_snd).prodMk (h2.comp tendsto_fst))

end MeasureTheory

namespace ProbabilityTheory

/-! ### Local Poisson covariances and quadratic forms -/

private lemma nat_cases_two (n : ℕ) : n = 0 ∨ n = 1 ∨ ∃ r, n = r + 2 := by
  rcases n with _ | _ | r <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr ⟨r, rfl⟩)]

/-- Local Poisson indicators $f_i(u, v)$ for independent $U, V \sim \mathrm{Poisson}(a)$.
Index `0` is $\mathbf{1}_{\{U \ge 2\}}$, `1` is $\mathbf{1}_{\{U \ge 1, V \ge 1\}}$, and
`r + 2` is $\mathbf{1}_{\{U = r + 2\}}$. -/
def poissonIndicator (i : ℕ) (ω : ℕ × ℕ) : ℝ :=
  match i with
  | 0 => if 2 ≤ ω.1 then 1 else 0
  | 1 => if 1 ≤ ω.1 ∧ 1 ≤ ω.2 then 1 else 0
  | r + 2 => if ω.1 = r + 2 then 1 else 0

@[simp] lemma poissonIndicator_zero (ω : ℕ × ℕ) :
    poissonIndicator 0 ω = if 2 ≤ ω.1 then 1 else 0 := rfl

@[simp] lemma poissonIndicator_one (ω : ℕ × ℕ) :
    poissonIndicator 1 ω = if 1 ≤ ω.1 ∧ 1 ≤ ω.2 then 1 else 0 := rfl

@[simp] lemma poissonIndicator_add_two (r : ℕ) (ω : ℕ × ℕ) :
    poissonIndicator (r + 2) ω = if ω.1 = r + 2 then 1 else 0 := rfl

lemma poissonIndicator_of_two_le {r : ℕ} (hr : 2 ≤ r) (ω : ℕ × ℕ) :
    poissonIndicator r ω = if ω.1 = r then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr; rfl

/-- Local Poisson covariance $\mathrm{Cov}(f_i, f_j)$ at rate `a : ℝ`. -/
noncomputable def poissonLocalCov (i j : ℕ) (a : ℝ) : ℝ :=
  match i, j with
  | 0, 0 => poissonTailProb 2 a * (1 - poissonTailProb 2 a)
  | 1, 1 => poissonTwoSidedProb a * (1 - poissonTwoSidedProb a)
  | 0, 1 | 1, 0 => poissonTailProb 2 a * Real.exp (-a) * (1 - Real.exp (-a))
  | 0, j + 2 => poissonExactProb (j + 2) a * (1 + a) * Real.exp (-a)
  | i + 2, 0 => poissonExactProb (i + 2) a * (1 + a) * Real.exp (-a)
  | 1, j + 2 => poissonExactProb (j + 2) a * (Real.exp (-a) - Real.exp (-2 * a))
  | i + 2, 1 => poissonExactProb (i + 2) a * (Real.exp (-a) - Real.exp (-2 * a))
  | i + 2, j + 2 =>
      (if i + 2 = j + 2 then poissonExactProb (i + 2) a else 0) -
        poissonExactProb (i + 2) a * poissonExactProb (j + 2) a

lemma poissonLocalCov_symm (i j : ℕ) (a : ℝ) :
    poissonLocalCov i j a = poissonLocalCov j i a := by
  rcases nat_cases_two i with rfl | rfl | ⟨r, rfl⟩ <;>
    rcases nat_cases_two j with rfl | rfl | ⟨s, rfl⟩
  all_goals try rfl
  by_cases hrs : r = s <;> [subst hrs; simp [poissonLocalCov, hrs, Ne.symm hrs, mul_comm]]
  rfl

private lemma poissonIndicator_bound (i : ℕ) (ω : ℕ × ℕ) :
    ‖poissonIndicator i ω‖ ≤ 1 := by
  rcases nat_cases_two i with rfl | rfl | ⟨r, rfl⟩ <;> simp <;> split_ifs <;> norm_num

private lemma memLp_poissonIndicator (i : ℕ) (a : ℝ≥0) :
    MemLp (poissonIndicator i) 2 ((poissonMeasure a).prod (poissonMeasure a)) :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ poissonIndicator_bound i ω)

private lemma integral_poisson_ite_eq (r : ℕ) (a : ℝ≥0) :
    ∫ u, (if u = r then (1 : ℝ) else 0) ∂poissonMeasure a =
      poissonExactProb r (a : ℝ) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  simp [poissonExactProb, mul_div_assoc]

private lemma integral_poisson_tail (k : ℕ) (a : ℝ≥0) :
    ∫ u, (if k ≤ u then (1 : ℝ) else 0) ∂poissonMeasure a =
      poissonTailProb k (a : ℝ) := by
  rw [integral_poissonMeasure]
  let p : ℕ → ℝ := fun n ↦ Real.exp (-(a : ℝ)) * (a : ℝ) ^ n / (n.factorial : ℝ)
  have hsum : HasSum p 1 := hasSum_one_poissonMeasure a
  have hind : (fun n ↦ p n • (if k ≤ n then (1 : ℝ) else 0)) =
      fun n ↦ p n - (if n < k then p n else 0) := by
    ext n; by_cases hn : k ≤ n <;> simp [hn, Nat.not_lt.mpr, Nat.lt_of_not_le]
  have hfin : Summable fun n ↦ if n < k then p n else 0 :=
    summable_of_ne_finset_zero (s := Finset.range k) fun n hn ↦ by
      simp [Finset.mem_range.not.mp hn]
  rw [hind, Summable.tsum_sub hsum.summable hfin, hsum.tsum_eq,
    tsum_eq_sum (s := Finset.range k) (fun n hn ↦ by simp [Finset.mem_range.not.mp hn])]
  simp only [poissonTailProb, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj, p]; ring

private lemma integral_poissonIndicator (i : ℕ) (a : ℝ≥0) :
    ∫ ω : ℕ × ℕ, poissonIndicator i ω ∂((poissonMeasure a).prod (poissonMeasure a)) =
      match i with
      | 0 => poissonTailProb 2 (a : ℝ)
      | 1 => poissonTwoSidedProb (a : ℝ)
      | r + 2 => poissonExactProb (r + 2) (a : ℝ) := by
  rcases nat_cases_two i with rfl | rfl | ⟨r, rfl⟩
  · rw [show (fun ω : ℕ × ℕ ↦ poissonIndicator 0 ω) =
        fun ω ↦ (if 2 ≤ ω.1 then (1 : ℝ) else 0) * (1 : ℝ) by ext ω; simp,
      integral_prod_mul (fun u : ℕ ↦ if 2 ≤ u then (1 : ℝ) else 0)
        (fun _ : ℕ ↦ (1 : ℝ))]
    simp [integral_poisson_tail]
  · rw [show (fun ω : ℕ × ℕ ↦ poissonIndicator 1 ω) = fun ω ↦
        (if 1 ≤ ω.1 then (1 : ℝ) else 0) * (if 1 ≤ ω.2 then (1 : ℝ) else 0) by
        ext ω; simp only [poissonIndicator_one]; split_ifs <;> simp_all,
      integral_prod_mul (fun u : ℕ ↦ if 1 ≤ u then (1 : ℝ) else 0)
        (fun v : ℕ ↦ if 1 ≤ v then (1 : ℝ) else 0)]
    simp [integral_poisson_tail, poissonTailProb_one, poissonTwoSidedProb, sq]
  · rw [show (fun ω : ℕ × ℕ ↦ poissonIndicator (r + 2) ω) =
        fun ω ↦ (if ω.1 = r + 2 then (1 : ℝ) else 0) * (1 : ℝ) by ext ω; simp,
      integral_prod_mul (fun u : ℕ ↦ if u = r + 2 then (1 : ℝ) else 0)
        (fun _ : ℕ ↦ (1 : ℝ))]
    simp [integral_poisson_ite_eq]

private lemma integral_poissonIndicator_mul (i j : ℕ) (a : ℝ≥0) :
    ∫ ω : ℕ × ℕ, poissonIndicator i ω * poissonIndicator j ω
        ∂((poissonMeasure a).prod (poissonMeasure a)) =
      match i, j with
      | 0, 0 => poissonTailProb 2 (a : ℝ)
      | 1, 1 => poissonTwoSidedProb (a : ℝ)
      | 0, 1 | 1, 0 => poissonTailProb 2 (a : ℝ) * (1 - Real.exp (-(a : ℝ)))
      | 0, j + 2 => poissonExactProb (j + 2) (a : ℝ)
      | i + 2, 0 => poissonExactProb (i + 2) (a : ℝ)
      | 1, j + 2 => poissonExactProb (j + 2) (a : ℝ) * (1 - Real.exp (-(a : ℝ)))
      | i + 2, 1 => poissonExactProb (i + 2) (a : ℝ) * (1 - Real.exp (-(a : ℝ)))
      | i + 2, j + 2 => if i + 2 = j + 2 then poissonExactProb (i + 2) (a : ℝ) else 0 := by
  have h01 : ∫ ω : ℕ × ℕ, poissonIndicator 0 ω * poissonIndicator 1 ω
      ∂((poissonMeasure a).prod (poissonMeasure a)) =
      poissonTailProb 2 (a : ℝ) * (1 - Real.exp (-(a : ℝ))) := by
    rw [show (fun ω : ℕ × ℕ ↦ poissonIndicator 0 ω * poissonIndicator 1 ω) = fun ω ↦
        (if 2 ≤ ω.1 then (1 : ℝ) else 0) * (if 1 ≤ ω.2 then (1 : ℝ) else 0) by
        ext ω; simp only [poissonIndicator_zero, poissonIndicator_one]; split_ifs <;> simp_all,
      integral_prod_mul (fun u : ℕ ↦ if 2 ≤ u then (1 : ℝ) else 0)
        (fun v : ℕ ↦ if 1 ≤ v then (1 : ℝ) else 0),
      integral_poisson_tail, integral_poisson_tail, poissonTailProb_one]
  have h0r : ∀ r : ℕ, ∫ ω : ℕ × ℕ, poissonIndicator 0 ω * poissonIndicator (r + 2) ω
      ∂((poissonMeasure a).prod (poissonMeasure a)) =
      poissonExactProb (r + 2) (a : ℝ) := fun r ↦ by
    rw [show (fun ω : ℕ × ℕ ↦ poissonIndicator 0 ω * poissonIndicator (r + 2) ω) =
        poissonIndicator (r + 2) by
        ext ω; simp only [poissonIndicator_zero, poissonIndicator_add_two]
        split_ifs <;> simp_all,
      integral_poissonIndicator]
  have h1r : ∀ r : ℕ, ∫ ω : ℕ × ℕ, poissonIndicator 1 ω * poissonIndicator (r + 2) ω
      ∂((poissonMeasure a).prod (poissonMeasure a)) =
      poissonExactProb (r + 2) (a : ℝ) * (1 - Real.exp (-(a : ℝ))) := fun r ↦ by
    rw [show (fun ω : ℕ × ℕ ↦ poissonIndicator 1 ω * poissonIndicator (r + 2) ω) =
        fun ω ↦
          (if ω.1 = r + 2 then (1 : ℝ) else 0) * (if 1 ≤ ω.2 then (1 : ℝ) else 0) by
        ext ω; simp only [poissonIndicator_one, poissonIndicator_add_two]
        split_ifs <;> simp_all,
      integral_prod_mul (fun u : ℕ ↦ if u = r + 2 then (1 : ℝ) else 0)
        (fun v : ℕ ↦ if 1 ≤ v then (1 : ℝ) else 0),
      integral_poisson_ite_eq, integral_poisson_tail, poissonTailProb_one]
  rcases nat_cases_two i with rfl | rfl | ⟨r, rfl⟩ <;>
    rcases nat_cases_two j with rfl | rfl | ⟨s, rfl⟩
  · rw [show (fun ω : ℕ × ℕ ↦ poissonIndicator 0 ω * poissonIndicator 0 ω) =
        poissonIndicator 0 by ext ω; simp, integral_poissonIndicator]
  · exact h01
  · exact h0r s
  · simpa [mul_comm] using h01
  · rw [show (fun ω : ℕ × ℕ ↦ poissonIndicator 1 ω * poissonIndicator 1 ω) =
        poissonIndicator 1 by ext ω; simp, integral_poissonIndicator]
  · exact h1r s
  · simpa [mul_comm] using h0r r
  · simpa [mul_comm] using h1r r
  · by_cases hrs : r = s
    · subst hrs
      rw [show (fun ω : ℕ × ℕ ↦
          poissonIndicator (r + 2) ω * poissonIndicator (r + 2) ω) =
          poissonIndicator (r + 2) by ext ω; simp, integral_poissonIndicator]; simp
    · rw [show (fun ω : ℕ × ℕ ↦
          poissonIndicator (r + 2) ω * poissonIndicator (s + 2) ω) = 0 by
          ext ω; simp only [poissonIndicator_add_two, Pi.zero_apply]
          split_ifs with h1 h2
          · exact absurd (by omega) hrs
          all_goals simp]
      simp [hrs]

/-- Exact match between `poissonLocalCov i j a` and `cov[f_i, f_j; Po(a) × Po(a)]`. -/
theorem poissonLocalCov_eq_covariance (i j : ℕ) (a : ℝ≥0) :
    poissonLocalCov i j (a : ℝ) =
      cov[poissonIndicator i, poissonIndicator j;
        (poissonMeasure a).prod (poissonMeasure a)] := by
  rw [covariance_eq_sub (memLp_poissonIndicator i a) (memLp_poissonIndicator j a)]
  change poissonLocalCov i j (a : ℝ) =
    (∫ ω, poissonIndicator i ω * poissonIndicator j ω
      ∂((poissonMeasure a).prod (poissonMeasure a))) -
    (∫ ω, poissonIndicator i ω ∂((poissonMeasure a).prod (poissonMeasure a))) *
      (∫ ω, poissonIndicator j ω ∂((poissonMeasure a).prod (poissonMeasure a)))
  rw [integral_poissonIndicator_mul, integral_poissonIndicator, integral_poissonIndicator]
  have hexp2' : ∀ x : ℝ, Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := fun x ↦ by
    rw [show -2 * x = -x + -x by ring, Real.exp_add]
  rcases nat_cases_two i with rfl | rfl | ⟨r, rfl⟩ <;>
    rcases nat_cases_two j with rfl | rfl | ⟨s, rfl⟩ <;>
    simp only [poissonLocalCov, poissonTwoSidedProb, poissonTailProb_two]
  all_goals try rw [hexp2']
  all_goals ring

/-- Variance identity for linear combinations:
`∑ i, ∑ j, b i * b j * poissonLocalCov i.1 j.1 a` equals the variance of `∑ i, b i * f_i`
under `Po(a) × Po(a)`. -/
theorem poissonLocalCov_eq_integral_sq {K : ℕ} (a : ℝ≥0) (b : Fin (K + 1) → ℝ) :
    ∑ i : Fin (K + 1), ∑ j : Fin (K + 1), b i * b j * poissonLocalCov i.1 j.1 (a : ℝ) =
      ∫ ω, (∑ i : Fin (K + 1), b i * poissonIndicator i.1 ω -
        ∫ η, ∑ i : Fin (K + 1), b i * poissonIndicator i.1 η
          ∂((poissonMeasure a).prod (poissonMeasure a))) ^ 2
        ∂((poissonMeasure a).prod (poissonMeasure a)) := by
  let μ := (poissonMeasure a).prod (poissonMeasure a)
  have hint : ∀ i : Fin (K + 1), Integrable (poissonIndicator i.1) μ :=
    fun i ↦ (memLp_poissonIndicator i.1 a).integrable (by norm_num)
  have hmean : ∫ η, ∑ i : Fin (K + 1), b i * poissonIndicator i.1 η ∂μ =
      ∑ i : Fin (K + 1), b i * ∫ η, poissonIndicator i.1 η ∂μ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hint i).const_mul (b i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hprod_int : ∀ i j : Fin (K + 1),
      Integrable (fun ω ↦ (b i * (poissonIndicator i.1 ω - μ[poissonIndicator i.1])) *
        (b j * (poissonIndicator j.1 ω - μ[poissonIndicator j.1]))) μ := fun i j ↦
    (((memLp_poissonIndicator i.1 a).sub (memLp_const _)).const_mul (b i)).integrable_mul
      (((memLp_poissonIndicator j.1 a).sub (memLp_const _)).const_mul (b j))
  have hrew : (fun ω : ℕ × ℕ ↦ (∑ i : Fin (K + 1), b i * poissonIndicator i.1 ω -
        ∫ η, ∑ i : Fin (K + 1), b i * poissonIndicator i.1 η ∂μ) ^ 2) =
      fun ω ↦ ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        (b i * (poissonIndicator i.1 ω - μ[poissonIndicator i.1])) *
          (b j * (poissonIndicator j.1 ω - μ[poissonIndicator j.1])) := by
    ext ω; rw [hmean, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, sq, Finset.sum_mul_sum]
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [poissonLocalCov_eq_covariance i.1 j.1 a, covariance]
  have hterm : (fun ω : ℕ × ℕ ↦
        (b i * (poissonIndicator i.1 ω - μ[poissonIndicator i.1])) *
          (b j * (poissonIndicator j.1 ω - μ[poissonIndicator j.1]))) =
      fun ω ↦ (b i * b j) * ((poissonIndicator i.1 ω - μ[poissonIndicator i.1]) *
        (poissonIndicator j.1 ω - μ[poissonIndicator j.1])) := by ext ω; ring
  change b i * b j * ∫ ω, _ ∂μ = ∫ ω, _ ∂μ; rw [hterm, integral_const_mul]

/-- Strict positivity of the local covariance quadratic form for `2 ≤ K`, `0 < a`,
and `b ≠ 0`. -/
lemma poissonLocalCov_quadForm_pos {K : ℕ} (hK : 2 ≤ K) {a : ℝ≥0} (ha : 0 < a)
    {b : Fin (K + 1) → ℝ} (hb : b ≠ 0) :
    0 < ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
      b i * b j * poissonLocalCov i.1 j.1 (a : ℝ) := by
  rw [poissonLocalCov_eq_integral_sq a b]
  let μ := (poissonMeasure a).prod (poissonMeasure a)
  let F : ℕ × ℕ → ℝ := fun ω ↦ ∑ i : Fin (K + 1), b i * poissonIndicator i.1 ω
  let m : ℝ := ∫ η, F η ∂μ
  have hnonneg : ∀ ω, 0 ≤ (F ω - m) ^ 2 := fun ω ↦ sq_nonneg _
  have hint : Integrable (fun ω ↦ (F ω - m) ^ 2) μ := by
    have hF : MemLp F 2 μ :=
      memLp_finsetSum Finset.univ fun i _ ↦ (memLp_poissonIndicator i.1 a).const_mul (b i)
    exact ((hF.sub (memLp_const m)).integrable_mul (hF.sub (memLp_const m))).congr
      (ae_of_all _ fun ω ↦ (sq (F ω - m)).symm)
  refine lt_of_le_of_ne (integral_nonneg hnonneg) fun hzero ↦ hb ?_
  have hae : (fun ω ↦ (F ω - m) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzero.symm
  have hpoint : ∀ u v : ℕ, F (u, v) = m := fun u v ↦ by
    have hmem : μ.real {(u, v)} > 0 := by
      rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
      exact mul_pos (poissonMeasure_real_singleton_pos u ha)
        (poissonMeasure_real_singleton_pos v ha)
    have hne : μ {(u, v)} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hmem
    by_contra h
    exact hne (measure_mono_null (Set.singleton_subset_iff.mpr (by simp [sub_ne_zero.mpr h]))
      (ae_iff.mp hae))
  have hm0 : m = 0 := by
    have h00 := hpoint 0 0
    have hF00 : F (0, 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases nat_cases_two i.1 with hi | hi | ⟨r, hi⟩ <;> simp [hi]
    linarith
  have hF0 : ∀ u v : ℕ, F (u, v) = 0 := fun u v ↦ (hpoint u v).trans hm0
  let i₀ : Fin (K + 1) := ⟨0, by omega⟩
  let i₁ : Fin (K + 1) := ⟨1, by omega⟩
  have hb1 : b i₁ = 0 := by
    have hF11 : F (1, 1) = b i₁ := by
      dsimp only [F]; rw [Finset.sum_eq_single i₁ (fun i _ hi ↦ by
        rcases nat_cases_two i.1 with hi' | hi' | ⟨r, hi'⟩ <;>
          [simp [hi']; exact absurd (Fin.ext hi') hi; simp [hi']])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [i₁]
    linarith [hF0 1 1]
  have hb0 : b i₀ = 0 := by
    have hF00 : F (K + 1, 0) = b i₀ := by
      dsimp only [F]; rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        have hilt := i.isLt
        rcases nat_cases_two i.1 with hi' | hi' | ⟨r, hi'⟩
        · exact absurd (Fin.ext hi') hi
        · simp [hi']
        · simp [hi', show K ≠ r + 1 by omega]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [i₀, show 2 ≤ K + 1 by omega]
    linarith [hF0 (K + 1) 0]
  ext i; simp only [Pi.zero_apply]
  rcases nat_cases_two i.1 with hi | hi | ⟨r, hi⟩
  · exact (congrArg b (Fin.ext hi)).trans hb0
  · exact (congrArg b (Fin.ext hi)).trans hb1
  · have hi2 : 2 ≤ i.1 := by omega
    have hr0 := hF0 i.1 0
    have hFr0 : F (i.1, 0) = b i₀ + b i := by
      dsimp only [F]; rw [(Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm]
      have h0ind : poissonIndicator i₀.1 (i.1, 0) = 1 := by simp [i₀, hi2]
      have hrest :
          ∑ j ∈ Finset.univ.erase i₀, b j * poissonIndicator j.1 (i.1, 0) = b i := by
        rw [Finset.sum_eq_single i]
        · simp [poissonIndicator_of_two_le hi2]
        · intro j hj hji
          have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hjne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
          rcases nat_cases_two j.1 with hj' | hj' | ⟨s, hj'⟩
          · exact absurd hj' hj0
          · simp [hj']
          · simp [hj', show i.1 ≠ s + 2 by omega]
        · exact fun h ↦ absurd (Finset.mem_erase.mpr
            ⟨fun h0 ↦ by have hval : i.1 = 0 := congrArg Fin.val h0; omega,
              Finset.mem_univ i⟩) h
      rw [h0ind, mul_one, hrest]
    linarith

lemma continuous_poissonLocalCov (i j : ℕ) : Continuous (poissonLocalCov i j) := by
  have _ := continuous_poissonTailProb 2
  have _ := continuous_poissonTwoSidedProb
  have _ (r : ℕ) := continuous_poissonExactProb r
  rcases nat_cases_two i with rfl | rfl | ⟨r, rfl⟩ <;>
    rcases nat_cases_two j with rfl | rfl | ⟨s, rfl⟩ <;> unfold poissonLocalCov
  all_goals try fun_prop
  by_cases hrs : r + 2 = s + 2 <;> simp only [hrs, ↓reduceIte] <;> fun_prop

private lemma integrableOn_div_sq_of_bound {g : ℝ → ℝ} (C₁ C₂ : ℝ)
    (hmeas : Continuous g)
    (h0 : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ‖g a‖ ≤ C₁ * a ^ 2)
    (h1 : ∀ a ∈ Set.Ioi (1 : ℝ), ‖g a‖ ≤ C₂) :
    IntegrableOn (fun a : ℝ ↦ g a / a ^ 2) (Set.Ioi 0) := by
  have hm : Measurable (fun a : ℝ ↦ g a / a ^ 2) :=
    hmeas.measurable.div (continuous_pow 2).measurable
  have hloc : IntegrableOn (fun a : ℝ ↦ g a / a ^ 2) (Set.Ioc 0 1) := by
    refine Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne)
      hm.aestronglyMeasurable (M := max C₁ 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ha.1),
      div_le_iff₀ (sq_pos_of_pos ha.1)]
    exact (h0 a ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg a))
  have hinf : IntegrableOn (fun a : ℝ ↦ g a / a ^ 2) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun a : ℝ ↦ max C₂ 0 * a ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : 0 < a := zero_lt_one.trans ha
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ha0),
      Real.rpow_neg ha0.le, Real.rpow_two, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((h1 a ha).trans (le_max_left _ _))
      (inv_nonneg.mpr (sq_nonneg a))
  simpa only [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using hloc.union hinf

lemma abs_poissonLocalCov_le (i j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    |poissonLocalCov i j a| ≤ 2 * a ^ 2 ∧ |poissonLocalCov i j a| ≤ 2 := by
  have hexp0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hexp2 : Real.exp (-2 * a) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h1a : 0 ≤ (1 + a) * Real.exp (-a) := mul_nonneg (by linarith) hexp0
  have h1a1 : (1 + a) * Real.exp (-a) ≤ 1 := by
    have h := poissonTailProb_nonneg (k := 2) ha; rw [poissonTailProb_two] at h; linarith
  have h01 : |poissonLocalCov 0 1 a| ≤ 2 * a ^ 2 ∧ |poissonLocalCov 0 1 a| ≤ 2 := by
    simp only [poissonLocalCov]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (poissonTailProb_nonneg ha) hexp0)
      (sub_nonneg.mpr hexp1))]
    have hp : Real.exp (-a) * (1 - Real.exp (-a)) ≤ 1 := by nlinarith
    exact ⟨by nlinarith [poissonTailProb_nonneg (k := 2) ha, poissonTailProb_le_sq le_rfl ha,
        sq_nonneg a],
      by nlinarith [poissonTailProb_nonneg (k := 2) ha, poissonTailProb_le_one (k := 2) ha]⟩
  have h0r : ∀ r : ℕ,
      |poissonLocalCov 0 (r + 2) a| ≤ 2 * a ^ 2 ∧ |poissonLocalCov 0 (r + 2) a| ≤ 2 := by
    intro r; simp only [poissonLocalCov]
    have hlo := poissonExactProb_nonneg (r := r + 2) ha
    rw [abs_of_nonneg (by rw [mul_assoc]; exact mul_nonneg hlo h1a)]
    have hm : poissonExactProb (r + 2) a * (1 + a) * Real.exp (-a) ≤
        poissonExactProb (r + 2) a := by rw [mul_assoc]; exact mul_le_of_le_one_right hlo h1a1
    exact ⟨by linarith [poissonExactProb_le_sq (by omega : 2 ≤ r + 2) ha, sq_nonneg a],
      by linarith [poissonExactProb_le_one (r := r + 2) ha]⟩
  have h1r : ∀ r : ℕ,
      |poissonLocalCov 1 (r + 2) a| ≤ 2 * a ^ 2 ∧ |poissonLocalCov 1 (r + 2) a| ≤ 2 := by
    intro r; simp only [poissonLocalCov]
    have hlo := poissonExactProb_nonneg (r := r + 2) ha
    rw [abs_of_nonneg (mul_nonneg hlo (sub_nonneg.mpr hexp2))]
    have hm := mul_le_of_le_one_right hlo (by linarith [Real.exp_pos (-2 * a)] :
      Real.exp (-a) - Real.exp (-2 * a) ≤ 1)
    exact ⟨by linarith [poissonExactProb_le_sq (by omega : 2 ≤ r + 2) ha, sq_nonneg a],
      by linarith [poissonExactProb_le_one (r := r + 2) ha]⟩
  rcases nat_cases_two i with rfl | rfl | ⟨r, rfl⟩ <;>
    rcases nat_cases_two j with rfl | rfl | ⟨s, rfl⟩
  · simp only [poissonLocalCov]
    rw [abs_of_nonneg (mul_nonneg (poissonTailProb_nonneg ha)
      (sub_nonneg.mpr (poissonTailProb_le_one ha)))]
    exact ⟨by nlinarith [poissonTailProb_nonneg (k := 2) ha, poissonTailProb_le_one (k := 2) ha,
        poissonTailProb_le_sq le_rfl ha, sq_nonneg a],
      by nlinarith [poissonTailProb_nonneg (k := 2) ha, poissonTailProb_le_one (k := 2) ha]⟩
  · exact h01
  · exact h0r s
  · rw [poissonLocalCov_symm]; exact h01
  · simp only [poissonLocalCov]
    rw [abs_of_nonneg (mul_nonneg (poissonTwoSidedProb_nonneg a)
      (sub_nonneg.mpr (poissonTwoSidedProb_le_one ha)))]
    exact ⟨by nlinarith [poissonTwoSidedProb_nonneg a, poissonTwoSidedProb_le_one ha,
        poissonTwoSidedProb_le_sq ha, sq_nonneg a],
      by nlinarith [poissonTwoSidedProb_nonneg a, poissonTwoSidedProb_le_one ha]⟩
  · exact h1r s
  · rw [poissonLocalCov_symm]; exact h0r r
  · rw [poissonLocalCov_symm]; exact h1r r
  · simp only [poissonLocalCov]
    have hloi := poissonExactProb_nonneg (r := r + 2) ha
    have hhii := poissonExactProb_le_one (r := r + 2) ha
    have hsqi := poissonExactProb_le_sq (by omega : 2 ≤ r + 2) ha
    have hloj := poissonExactProb_nonneg (r := s + 2) ha
    have hhij := poissonExactProb_le_one (r := s + 2) ha
    have h1 : |if r + 2 = s + 2 then poissonExactProb (r + 2) a else 0| ≤
        poissonExactProb (r + 2) a := by split_ifs <;> simp [abs_of_nonneg hloi, hloi]
    have h2 : |poissonExactProb (r + 2) a * poissonExactProb (s + 2) a| ≤
        poissonExactProb (r + 2) a := by
      rw [abs_of_nonneg (mul_nonneg hloi hloj)]; exact mul_le_of_le_one_right hloi hhij
    have htri := abs_sub (if r + 2 = s + 2 then poissonExactProb (r + 2) a else 0)
      (poissonExactProb (r + 2) a * poissonExactProb (s + 2) a)
    exact ⟨by linarith, by linarith⟩

lemma integrableOn_poissonLocalCov_div_sq (i j : ℕ) :
    IntegrableOn (fun a : ℝ ↦ poissonLocalCov i j a / a ^ 2) (Set.Ioi 0) :=
  integrableOn_div_sq_of_bound 2 2 (continuous_poissonLocalCov i j)
    (fun a ha ↦ by simpa only [Real.norm_eq_abs] using (abs_poissonLocalCov_le i j ha.1.le).1)
    (fun a ha ↦ by
      simpa only [Real.norm_eq_abs] using
        (abs_poissonLocalCov_le i j (zero_lt_one.trans ha).le).2)

/-! ### Center leading integrals and matrix entry integrals -/

lemma integrableOn_poissonTailProb_two_div_sq :
    IntegrableOn (fun a : ℝ ↦ poissonTailProb 2 a / a ^ 2) (Set.Ioi 0) :=
  integrableOn_div_sq_of_bound 1 1 (continuous_poissonTailProb 2)
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonTailProb_nonneg ha.1.le)]
      simpa only [one_mul] using poissonTailProb_le_sq le_rfl ha.1.le)
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonTailProb_nonneg (zero_lt_one.trans ha).le)]
      exact poissonTailProb_le_one (zero_lt_one.trans ha).le)

/-- Center leading integral for $H_2$: $\int_0^\infty H_2(a)/a^2\,da = 1$. -/
theorem integral_poissonTailProb_two_div_sq :
    ∫ a in Set.Ioi (0 : ℝ), poissonTailProb 2 a / a ^ 2 = 1 := by
  let u' : ℝ → ℝ := fun a ↦ Real.exp (-a) * a
  have hu : ∀ a ∈ Set.Ioi (0 : ℝ), HasDerivAt (poissonTailProb 2) (u' a) a := fun a _ ↦ by
    simpa [u', poissonExactProb] using hasDerivAt_poissonTailProb (k := 2) (by decide) a
  have hu'v : IntegrableOn (fun a : ℝ ↦ u' a / a) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ by
        have ha0 : a ≠ 0 := ne_of_gt ha; simp only [u', neg_one_mul]; field_simp)
  have hibp := integral_div_sq_ibp hu integrableOn_poissonTailProb_two_div_sq hu'v 1 1
    (fun a ha ↦ by
      rw [abs_of_nonneg (poissonTailProb_nonneg ha.le)]
      exact (poissonTailProb_le_sq le_rfl ha.le).trans_eq (by ring))
    (fun a ha ↦ by
      rw [abs_of_nonneg (poissonTailProb_nonneg (zero_le_one.trans ha))]
      exact poissonTailProb_le_one (zero_le_one.trans ha))
  have heq : ∫ a in Set.Ioi (0 : ℝ), u' a / a = ∫ a in Set.Ioi (0 : ℝ), Real.exp (-a) :=
    setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by
      have ha0 : a ≠ 0 := ne_of_gt ha; simp only [u']; field_simp
  rw [hibp, heq, integral_exp_neg_Ioi_zero]

lemma integrableOn_poissonTwoSidedProb_div_sq :
    IntegrableOn (fun a : ℝ ↦ poissonTwoSidedProb a / a ^ 2) (Set.Ioi 0) :=
  integrableOn_div_sq_of_bound 1 1 continuous_poissonTwoSidedProb
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonTwoSidedProb_nonneg a)]
      simpa only [one_mul] using poissonTwoSidedProb_le_sq ha.1.le)
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonTwoSidedProb_nonneg a)]
      exact poissonTwoSidedProb_le_one (zero_lt_one.trans ha).le)

/-- Center leading integral for $H_\cap$: $\int_0^\infty H_\cap(a)/a^2\,da = 2\log 2$. -/
theorem integral_poissonTwoSidedProb_div_sq :
    ∫ a in Set.Ioi (0 : ℝ), poissonTwoSidedProb a / a ^ 2 = 2 * Real.log 2 := by
  let u' : ℝ → ℝ := fun a ↦ 2 * (Real.exp (-a) - Real.exp (-2 * a))
  have hu : ∀ a ∈ Set.Ioi (0 : ℝ), HasDerivAt poissonTwoSidedProb (u' a) a := fun a _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-a)) a := by
      convert (hasDerivAt_const a (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_neg a)) using 1 <;> first | rfl | ring
    convert h1.pow 2 using 1
    · rfl
    · simp only [u', Nat.cast_ofNat]
      rw [show -2 * a = -a + -a by ring, Real.exp_add]; ring
  have hu'v : IntegrableOn (fun a : ℝ ↦ u' a / a) (Set.Ioi 0) :=
    ((integrableOn_sum_mul_exp_neg_div_Ioi Finset.univ ![1, -1] ![1, 2]
      (fun ν _ ↦ by fin_cases ν <;> norm_num) (by simp [Fin.sum_univ_two])).const_mul
      (2 : ℝ)).congr ((ae_restrict_mem measurableSet_Ioi).mono fun a _ ↦ by
        simp only [u', Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have hibp := integral_div_sq_ibp hu integrableOn_poissonTwoSidedProb_div_sq hu'v 1 1
    (fun a ha ↦ by
      rw [abs_of_nonneg (poissonTwoSidedProb_nonneg a)]
      exact (poissonTwoSidedProb_le_sq ha.le).trans_eq (by ring))
    (fun a ha ↦ by
      rw [abs_of_nonneg (poissonTwoSidedProb_nonneg a)]
      exact poissonTwoSidedProb_le_one (zero_le_one.trans ha))
  rw [hibp, show ∫ a in Set.Ioi (0 : ℝ), u' a / a = 2 * ∫ a in Set.Ioi (0 : ℝ),
        (∑ ν : Fin 2, (![1, -1] ν) * Real.exp (-![1, 2] ν * a)) / a by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by
        simp only [u', Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
    integral_sum_mul_exp_neg_div_Ioi Finset.univ ![1, -1] ![1, 2]
      (fun ν _ ↦ by fin_cases ν <;> norm_num) (by simp [Fin.sum_univ_two])]
  simp [Fin.sum_univ_two]

lemma integrableOn_poissonExactProb_div_sq {r : ℕ} (hr : 2 ≤ r) :
    IntegrableOn (fun a : ℝ ↦ poissonExactProb r a / a ^ 2) (Set.Ioi 0) :=
  integrableOn_div_sq_of_bound 1 1 (continuous_poissonExactProb r)
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonExactProb_nonneg ha.1.le)]
      simpa only [one_mul] using poissonExactProb_le_sq hr ha.1.le)
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonExactProb_nonneg (zero_lt_one.trans ha).le)]
      exact poissonExactProb_le_one (zero_lt_one.trans ha).le)

private lemma factorial_mul_sub_two_eq {r : ℕ} (hr : 2 ≤ r) :
    (r.factorial : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r - 2).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring

/-- Center leading integral for $P_r$:
$\int_0^\infty P_r(a)/a^2\,da = 1 / (r(r - 1))$ ($r \ge 2$). -/
theorem integral_poissonExactProb_div_sq {r : ℕ} (hr : 2 ≤ r) :
    ∫ a in Set.Ioi (0 : ℝ), poissonExactProb r a / a ^ 2 =
      1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
  have heq : Set.EqOn (fun a : ℝ ↦ poissonExactProb r a / a ^ 2)
      (fun a : ℝ ↦ (r.factorial : ℝ)⁻¹ * (a ^ (r - 2) * Real.exp (-1 * a)))
      (Set.Ioi 0) := by
    intro a ha; have ha0 : a ≠ 0 := ne_of_gt ha
    have hpow : a ^ r / a ^ 2 = a ^ (r - 2) := by
      conv_lhs => rw [show r = r - 2 + 2 from (Nat.sub_add_cancel hr).symm, pow_add]
      field_simp
    simp only [poissonExactProb, neg_one_mul]
    rw [show Real.exp (-a) * (a ^ r / (r.factorial : ℝ)) / a ^ 2 =
        (r.factorial : ℝ)⁻¹ * ((a ^ r / a ^ 2) * Real.exp (-a)) by ring, hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi (r - 2) one_pos, one_pow, div_one, factorial_mul_sub_two_eq hr]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hfac : ((r - 2).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma integrableOn_poissonTailProb_two_sq_div_sq :
    IntegrableOn (fun a : ℝ ↦ (poissonTailProb 2 a) ^ 2 / a ^ 2) (Set.Ioi 0) :=
  integrableOn_div_sq_of_bound 1 1 ((continuous_poissonTailProb 2).pow 2)
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [poissonTailProb_le_sq le_rfl ha.1.le, poissonTailProb_le_one (k := 2) ha.1.le,
        poissonTailProb_nonneg (k := 2) ha.1.le, sq_nonneg a])
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [poissonTailProb_le_one (k := 2) (zero_lt_one.trans ha).le,
        poissonTailProb_nonneg (k := 2) (zero_lt_one.trans ha).le])

private lemma exp_neg_two_mul (a : ℝ) : Real.exp (-2 * a) = Real.exp (-a) * Real.exp (-a) := by
  rw [show -2 * a = -a + -a by ring, Real.exp_add]

private lemma exp_neg_three_mul (a : ℝ) :
    Real.exp (-3 * a) = Real.exp (-a) * Real.exp (-a) * Real.exp (-a) := by
  rw [show -3 * a = -a + (-a + -a) by ring, Real.exp_add, Real.exp_add]; ring

private lemma exp_neg_four_mul (a : ℝ) :
    Real.exp (-4 * a) = Real.exp (-a) * Real.exp (-a) * (Real.exp (-a) * Real.exp (-a)) := by
  rw [show -4 * a = -a + -a + (-a + -a) by ring, Real.exp_add, Real.exp_add]

private lemma integral_poissonTailProb_two_sq_div_sq :
    ∫ a in Set.Ioi (0 : ℝ), (poissonTailProb 2 a) ^ 2 / a ^ 2 = 1 / 2 := by
  let u : ℝ → ℝ := fun a ↦ (poissonTailProb 2 a) ^ 2
  let u' : ℝ → ℝ := fun a ↦ 2 * poissonTailProb 2 a * (a * Real.exp (-a))
  have hu : ∀ a ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' a) a := fun a _ ↦ by
    convert ((hasDerivAt_poissonTailProb (k := 2) (by decide) a).pow 2) using 1
    simp only [u', poissonExactProb]; ring
  have hu'v : IntegrableOn (fun a : ℝ ↦ u' a / a) (Set.Ioi 0) :=
    (((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).mono'
      (((continuous_poissonTailProb 2).mul
        (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ by
        change |poissonTailProb 2 a * Real.exp (-a)| ≤ Real.exp (-1 * a)
        rw [abs_mul, abs_of_nonneg (poissonTailProb_nonneg ha.le),
          abs_of_pos (Real.exp_pos _), neg_one_mul]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (poissonTailProb_le_one ha.le))).const_mul
      (2 : ℝ)).congr ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ by
        have ha0 : a ≠ 0 := ne_of_gt ha
        change 2 * (poissonTailProb 2 a * Real.exp (-a)) = u' a / a
        simp only [u']; field_simp)
  have hibp := integral_div_sq_ibp hu integrableOn_poissonTailProb_two_sq_div_sq hu'v 1 1
    (fun a ha ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [poissonTailProb_le_sq le_rfl ha.le, poissonTailProb_le_one (k := 2) ha.le,
        poissonTailProb_nonneg (k := 2) ha.le, sq_nonneg a])
    (fun a ha ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [poissonTailProb_le_one (k := 2) (zero_le_one.trans ha),
        poissonTailProb_nonneg (k := 2) (zero_le_one.trans ha)])
  have i01 := integrableOn_pow_mul_exp_neg_Ioi 0 one_pos
  have i02 := integrableOn_pow_mul_exp_neg_Ioi 0 two_pos
  have i12 := integrableOn_pow_mul_exp_neg_Ioi 1 two_pos
  have hrew : (fun a : ℝ ↦ u' a / a) =ᵐ[volume.restrict (Set.Ioi 0)] fun a ↦
      (2 : ℝ) * (a ^ 0 * Real.exp (-1 * a) - a ^ 0 * Real.exp (-2 * a) -
        a ^ 1 * Real.exp (-2 * a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    simp only [u', poissonTailProb_two, pow_zero, one_mul, pow_one, neg_one_mul]
    rw [exp_neg_two_mul]; field_simp; ring
  have hsplit : ∫ a in Set.Ioi (0 : ℝ), (a ^ 0 * Real.exp (-1 * a) -
      a ^ 0 * Real.exp (-2 * a) - a ^ 1 * Real.exp (-2 * a)) =
      (∫ a in Set.Ioi (0 : ℝ), a ^ 0 * Real.exp (-1 * a) - a ^ 0 * Real.exp (-2 * a)) -
        ∫ a in Set.Ioi (0 : ℝ), a ^ 1 * Real.exp (-2 * a) :=
    integral_sub (i01.sub i02) i12
  rw [hibp, integral_congr_ae hrew, integral_const_mul, hsplit,
    integral_sub i01 i02, integral_pow_mul_exp_neg_Ioi 0 one_pos,
    integral_pow_mul_exp_neg_Ioi 0 two_pos, integral_pow_mul_exp_neg_Ioi 1 two_pos]
  norm_num

private lemma integral_poissonLocalCov_zero_one :
    ∫ a in Set.Ioi (0 : ℝ), poissonLocalCov 0 1 a / a ^ 2 = Real.log (9 / 8) := by
  simp only [poissonLocalCov]
  have heq : (fun a : ℝ ↦ poissonTailProb 2 a * Real.exp (-a) * (1 - Real.exp (-a)) / a ^ 2)
      =ᵐ[volume.restrict (Set.Ioi 0)]
      fun a ↦ (∑ ν : Fin 3, ![1, -2, 1] ν * Real.exp (-![1, 2, 3] ν * a)) / a ^ 2 +
        (∑ ν : Fin 2, ![-1, 1] ν * Real.exp (-![2, 3] ν * a)) / a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    simp only [poissonTailProb_two, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [exp_neg_two_mul, exp_neg_three_mul]; field_simp; ring
  rw [integral_congr_ae heq,
    integral_add
      (integrableOn_sum_mul_exp_neg_div_sq_Ioi Finset.univ ![1, -2, 1] ![1, 2, 3]
        (fun ν _ ↦ by fin_cases ν <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
        (by simp [Fin.sum_univ_three]; norm_num))
      (integrableOn_sum_mul_exp_neg_div_Ioi Finset.univ ![-1, 1] ![2, 3]
        (fun ν _ ↦ by fin_cases ν <;> norm_num) (by simp [Fin.sum_univ_two])),
    integral_sum_mul_exp_neg_div_sq_Ioi Finset.univ ![1, -2, 1] ![1, 2, 3]
      (fun ν _ ↦ by fin_cases ν <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
      (by simp [Fin.sum_univ_three]; norm_num),
    integral_sum_mul_exp_neg_div_Ioi Finset.univ ![-1, 1] ![2, 3]
      (fun ν _ ↦ by fin_cases ν <;> norm_num) (by simp [Fin.sum_univ_two])]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.log_one]
  rw [show (9 : ℝ) / 8 = 3 ^ 2 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; push_cast; ring

private lemma integral_poissonLocalCov_zero_add_two (r : ℕ) :
    ∫ a in Set.Ioi (0 : ℝ), poissonLocalCov 0 (r + 2) a / a ^ 2 =
      ((r + 2 : ℝ) + 1) / (2 ^ (r + 2) * (r + 2 : ℝ) * ((r + 2 : ℝ) - 1)) := by
  simp only [poissonLocalCov]
  have heq : Set.EqOn
      (fun a : ℝ ↦ poissonExactProb (r + 2) a * (1 + a) * Real.exp (-a) / a ^ 2)
      (fun a : ℝ ↦ ((r + 2).factorial : ℝ)⁻¹ * (a ^ r * Real.exp (-2 * a) +
        a ^ (r + 1) * Real.exp (-2 * a))) (Set.Ioi 0) := by
    intro a ha; have ha0 : a ≠ 0 := ne_of_gt ha
    simp only [poissonExactProb]; rw [exp_neg_two_mul]; field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_add (integrableOn_pow_mul_exp_neg_Ioi r two_pos)
      (integrableOn_pow_mul_exp_neg_Ioi (r + 1) two_pos),
    integral_pow_mul_exp_neg_Ioi r two_pos, integral_pow_mul_exp_neg_Ioi (r + 1) two_pos,
    show (r + 2).factorial = (r + 2) * (r + 1) * r.factorial by
      simp [Nat.factorial_succ]; ring,
    show (r + 1).factorial = (r + 1) * r.factorial from Nat.factorial_succ r]
  push_cast
  have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  rw [show r + 1 + 1 = r + 2 by ring, pow_succ (2 : ℝ) (r + 1),
    show ((r : ℝ) + 2 - 1) = (r : ℝ) + 1 by ring]; field_simp; ring

private lemma integral_poissonLocalCov_one_add_two (r : ℕ) :
    ∫ a in Set.Ioi (0 : ℝ), poissonLocalCov 1 (r + 2) a / a ^ 2 =
      ((2 : ℝ) ^ (1 - ((r + 2 : ℕ) : ℤ)) - (3 : ℝ) ^ (1 - ((r + 2 : ℕ) : ℤ))) /
        ((r + 2 : ℝ) * ((r + 2 : ℝ) - 1)) := by
  simp only [poissonLocalCov]
  have heq : Set.EqOn
      (fun a : ℝ ↦ poissonExactProb (r + 2) a * (Real.exp (-a) - Real.exp (-2 * a)) / a ^ 2)
      (fun a : ℝ ↦ ((r + 2).factorial : ℝ)⁻¹ * (a ^ r * Real.exp (-2 * a) -
        a ^ r * Real.exp (-3 * a))) (Set.Ioi 0) := by
    intro a ha; have ha0 : a ≠ 0 := ne_of_gt ha
    simp only [poissonExactProb]; rw [exp_neg_two_mul, exp_neg_three_mul]; field_simp; ring
  have hpow (c : ℝ) (hc : 0 < c) : c ^ (1 - ((r + 2 : ℕ) : ℤ)) = (c ^ (r + 1))⁻¹ := by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_neg hc.le]
    congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_sub (integrableOn_pow_mul_exp_neg_Ioi r two_pos)
      (integrableOn_pow_mul_exp_neg_Ioi r three_pos),
    integral_pow_mul_exp_neg_Ioi r two_pos, integral_pow_mul_exp_neg_Ioi r three_pos,
    show (r + 2).factorial = (r + 2) * (r + 1) * r.factorial by
      simp [Nat.factorial_succ]; ring,
    hpow 2 two_pos, hpow 3 three_pos]
  push_cast
  have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  rw [show ((r : ℝ) + 2 - 1) = (r : ℝ) + 1 by ring]; field_simp

/-- Matrix entry integral identity: for `2 ≤ K` and `i j : Fin (K + 1)`,
$\int_0^\infty \mathrm{Cov}(f_i, f_j) / a^2\,da = (\Sigma_K)_{i,j}$. -/
theorem integral_poissonLocalCov_div_sq {K : ℕ} (_hK : 2 ≤ K) (i j : Fin (K + 1)) :
    ∫ a in Set.Ioi (0 : ℝ), poissonLocalCov i.1 j.1 a / a ^ 2 =
      ArithmeticFunction.sylowLimitCovarianceMatrix K i j := by
  rw [ArithmeticFunction.sylowLimitCovarianceMatrix_def]; simp only [Matrix.of_apply]
  rcases nat_cases_two i.1 with hi | hi | ⟨r, hi⟩ <;>
    rcases nat_cases_two j.1 with hj | hj | ⟨s, hj⟩ <;> rw [hi, hj]
  · simp only [poissonLocalCov, and_self, ↓reduceIte]
    rw [show (fun a : ℝ ↦ poissonTailProb 2 a * (1 - poissonTailProb 2 a) / a ^ 2) =
        fun a ↦ poissonTailProb 2 a / a ^ 2 - (poissonTailProb 2 a) ^ 2 / a ^ 2 by ext a; ring,
      integral_sub integrableOn_poissonTailProb_two_div_sq
        integrableOn_poissonTailProb_two_sq_div_sq,
      integral_poissonTailProb_two_div_sq, integral_poissonTailProb_two_sq_div_sq]; norm_num
  · simpa using integral_poissonLocalCov_zero_one
  · simpa [show 2 ≤ s + 2 by omega] using integral_poissonLocalCov_zero_add_two s
  · simpa [poissonLocalCov_symm 1 0] using integral_poissonLocalCov_zero_one
  · simp only [poissonLocalCov, one_ne_zero, and_self, ↓reduceIte]
    rw [show (fun a : ℝ ↦ poissonTwoSidedProb a * (1 - poissonTwoSidedProb a) / a ^ 2) =
        fun a ↦
          (∑ ν : Fin 4, ![2, -5, 4, -1] ν * Real.exp (-![1, 2, 3, 4] ν * a)) / a ^ 2 by
        ext a; simp only [poissonTwoSidedProb, Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        rw [exp_neg_two_mul, exp_neg_three_mul, exp_neg_four_mul]; ring,
      integral_sum_mul_exp_neg_div_sq_Ioi Finset.univ ![2, -5, 4, -1] ![1, 2, 3, 4]
        (fun ν _ ↦ by fin_cases ν <;> norm_num)
        (by simp [Fin.sum_univ_four]; norm_num) (by simp [Fin.sum_univ_four]; norm_num)]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.log_one]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (9 : ℝ) / 8 = 3 ^ 2 / 2 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  · simpa [show 2 ≤ s + 2 by omega] using integral_poissonLocalCov_one_add_two s
  · simpa [poissonLocalCov_symm (r + 2) 0, show 2 ≤ r + 2 by omega] using
      integral_poissonLocalCov_zero_add_two r
  · simpa [poissonLocalCov_symm (r + 2) 1, show 2 ≤ r + 2 by omega] using
      integral_poissonLocalCov_one_add_two r
  · simp only [poissonLocalCov, show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega,
      show s + 2 ≠ 0 by omega, show s + 2 ≠ 1 by omega,
      false_and, and_false, or_self, ↓reduceIte]
    have hprod_eq : Set.EqOn
        (fun a : ℝ ↦ poissonExactProb (r + 2) a * poissonExactProb (s + 2) a / a ^ 2)
        (fun a : ℝ ↦ (((r + 2).factorial : ℝ) * ((s + 2).factorial : ℝ))⁻¹ *
          (a ^ (r + s + 2) * Real.exp (-2 * a))) (Set.Ioi 0) := by
      intro a ha; have ha0 : a ≠ 0 := ne_of_gt ha
      simp only [poissonExactProb]; rw [exp_neg_two_mul]; field_simp; ring
    have hprod_int : IntegrableOn
        (fun a : ℝ ↦ poissonExactProb (r + 2) a * poissonExactProb (s + 2) a / a ^ 2)
        (Set.Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_Ioi (r + s + 2) two_pos |>.const_mul
        ((((r + 2).factorial : ℝ) * ((s + 2).factorial : ℝ))⁻¹)).congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ (hprod_eq ha).symm)
    have hdiag_int : IntegrableOn
        (fun a : ℝ ↦ (if r + 2 = s + 2 then poissonExactProb (r + 2) a else 0) / a ^ 2)
        (Set.Ioi 0) := by
      by_cases hrs : r + 2 = s + 2
      · simp only [hrs, ↓reduceIte]; exact integrableOn_poissonExactProb_div_sq (by omega)
      · simp only [hrs, ↓reduceIte, zero_div]; exact integrableOn_zero
    rw [show (fun a : ℝ ↦
        ((if r + 2 = s + 2 then poissonExactProb (r + 2) a else 0) -
          poissonExactProb (r + 2) a * poissonExactProb (s + 2) a) / a ^ 2) =
        fun a ↦ (if r + 2 = s + 2 then poissonExactProb (r + 2) a else 0) / a ^ 2 -
          poissonExactProb (r + 2) a * poissonExactProb (s + 2) a / a ^ 2 by ext a; ring,
      integral_sub hdiag_int hprod_int, setIntegral_congr_fun measurableSet_Ioi hprod_eq,
      integral_const_mul, integral_pow_mul_exp_neg_Ioi (r + s + 2) two_pos,
      show r + 2 + (s + 2) - 2 = r + s + 2 by omega,
      show r + 2 + (s + 2) - 1 = r + s + 3 by omega]
    by_cases hrs : r = s <;>
      simp [hrs, integral_poissonExactProb_div_sq (by omega : 2 ≤ s + 2)] <;> ring

/-- Convergence of the truncated covariance integrals along $(1/\beta, 1/\alpha)$ as
`(α, β) → (𝓝[>] 0) ×ˢ atTop` to `sylowLimitCovarianceMatrix K i j`. -/
theorem tendsto_integral_poissonLocalCov_div_sq {K : ℕ} (hK : 2 ≤ K) (i j : Fin (K + 1)) :
    Tendsto
      (fun p : ℝ × ℝ ↦ ∫ a in (1 / p.2)..(1 / p.1), poissonLocalCov i.1 j.1 a / a ^ 2)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (ArithmeticFunction.sylowLimitCovarianceMatrix K i j)) := by
  rw [← integral_poissonLocalCov_div_sq hK i j]
  exact tendsto_intervalIntegral_inv_Ioi_of_integrableOn (integrableOn_poissonLocalCov_div_sq i j)

end ProbabilityTheory

namespace ArithmeticFunction

/-! ### Strict positive definiteness of `sylowLimitCovarianceMatrix K` -/

/-- The limiting covariance matrix $\Sigma_K$ is strictly positive definite for all $K \ge 2$. -/
theorem sylowLimitCovarianceMatrix_posDef {K : ℕ} (hK : 2 ≤ K) :
    (sylowLimitCovarianceMatrix K).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (sylowLimitCovarianceMatrix_isSymm K)) ?_
  intro b hb
  have hterm_int : ∀ i j : Fin (K + 1),
      IntegrableOn (fun a : ℝ ↦ b i * b j * (poissonLocalCov i.1 j.1 a / a ^ 2))
        (Set.Ioi 0) :=
    fun i j ↦ (integrableOn_poissonLocalCov_div_sq i j).const_mul _
  have hint_tot : IntegrableOn (fun a : ℝ ↦
      (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        b i * b j * poissonLocalCov i.1 j.1 a) / a ^ 2) (Set.Ioi 0) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun a _ ↦ by
        simp_rw [div_eq_mul_inv, Finset.sum_mul, mul_assoc])
  have hsum_eq : star b ⬝ᵥ Matrix.mulVec (sylowLimitCovarianceMatrix K) b =
      ∫ a in Set.Ioi (0 : ℝ),
        (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          b i * b j * poissonLocalCov i.1 j.1 a) / a ^ 2 := by
    rw [show star b ⬝ᵥ Matrix.mulVec (sylowLimitCovarianceMatrix K) b =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1), b i * b j * sylowLimitCovarianceMatrix K i j by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    simp_rw [← integral_poissonLocalCov_div_sq hK, ← integral_const_mul,
      ← integral_finsetSum Finset.univ fun j _ ↦ hterm_int _ j,
      ← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by
      simp_rw [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [hsum_eq]
  have hpos_ae : ∀ a ∈ Set.Ioi (0 : ℝ),
      0 < (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        b i * b j * poissonLocalCov i.1 j.1 a) / a ^ 2 := fun a ha ↦
    div_pos (poissonLocalCov_quadForm_pos hK (a := ⟨a, ha.le⟩) (Subtype.mk_lt_mk.mpr ha) hb)
      (sq_pos_of_pos ha)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ (hpos_ae a ha).le) hint_tot]
  exact lt_of_lt_of_le (by simp) (measure_mono fun a ha ↦
    ⟨Function.mem_support.mpr (hpos_ae a ha).ne', ha⟩)

end ArithmeticFunction

end
