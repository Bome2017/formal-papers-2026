module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang,
   Mu-Xuan Li, "The infimum values of three probability functions for the Laplace distribution
   and the student's $t$ distribution", arXiv:2602.06758v1, https://arxiv.org/abs/2602.06758v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06758.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Taylor Expansions and Remainder Bounds for Student's $t$ Kernel (Lemmas 3.1–3.3)

Formalizes the Lagrange-remainder Taylor expansions and Lemmas 3.1–3.3 from Sections 3 and 4 of
`arXiv:2602.06758v1`:
- Exact Lagrange-remainder Taylor expansions for `phi1`, `phi2`, and `Real.exp`.
- Cutoff geometry bounds on `studentTU v` and `studentTL v`.
- **Lemma 3.1** (`\label{lemma1}`): expansion and `cZero / v ^ 3` remainder bound for `L(v)`.
- **Lemma 3.2** (`\label{lemma2}`): expansion and `cOne y` remainder bound for `ln f(v, x)`.
- **Lemma 3.3** (`\label{lemma3}`): expansion and `cTwo y` remainder bound for `f(v, x)`.

## Main declarations

- `Papers.arxiv_2602_06758.phi1_taylor_two`, `Papers.arxiv_2602_06758.phi1_taylor_three`,
  `Papers.arxiv_2602_06758.phi2_taylor_two`, `Papers.arxiv_2602_06758.exp_taylor_zero`,
  `Papers.arxiv_2602_06758.exp_taylor_one`, `Papers.arxiv_2602_06758.exp_taylor_two`:
  Lagrange-remainder Taylor expansions.
- `Papers.arxiv_2602_06758.lemma3_1`, `Papers.arxiv_2602_06758.lemma3_2`,
  `Papers.arxiv_2602_06758.lemma3_3`: Lemmas 3.1–3.3.

## Source correspondence

- Lemma 3.1 (`Hu-Hu-Huang-Li-2026-2-6.tex:488-493, 652-666`, `\label{lemma1}`): `lemma3_1`.
- Lemma 3.2 (`Hu-Hu-Huang-Li-2026-2-6.tex:501-512, 670-701`, `\label{lemma2}`): `lemma3_2`.
- Lemma 3.3 (`Hu-Hu-Huang-Li-2026-2-6.tex:515-526, 705-773`, `\label{lemma3}`): `lemma3_3`.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2602_06758

/-! ### Iterated Derivative and Lagrange Taylor Remainder Helpers -/

private lemma iteratedDeriv_eq_of_isOpen {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {k : ℕ}
    (d : ℕ → ℝ → ℝ) (h0 : ∀ x ∈ U, d 0 x = f x)
    (hstep : ∀ j < k, ∀ x ∈ U, HasDerivAt (d j) (d (j + 1) x) x) :
    ∀ j ≤ k, ∀ x ∈ U, iteratedDeriv j f x = d j x := by
  intro j hj
  induction j with
  | zero =>
    intro x hx
    rw [iteratedDeriv_zero]
    exact (h0 x hx).symm
  | succ j ih =>
    intro x hx
    have hEq : iteratedDeriv j f =ᶠ[𝓝 x] d j :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ ih (Nat.le_of_succ_le hj) y hy
    rw [iteratedDeriv_succ, hEq.deriv_eq]
    exact (hstep j (Nat.lt_of_succ_le hj) x hx).deriv

private lemma iteratedDerivWithin_Icc_zero_eq {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U)
    {t : ℝ} (ht : 0 < t) {n k : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (hk : k ≤ n) :
    iteratedDerivWithin k f (uIcc 0 t) 0 = iteratedDeriv k f 0 := by
  rw [uIcc_of_le ht.le]
  have hfAt : ContDiffAt ℝ k f 0 :=
    (hf.contDiffAt (hU.mem_nhds h0)).of_le (by exact_mod_cast Nat.le_succ_of_le hk)
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) hfAt (left_mem_Icc.mpr ht.le)

private def phi1Deriv : ℕ → ℝ → ℝ
  | 0, t => (1 - 2 * t) ^ (-(1 / 2 : ℝ))
  | 1, t => (1 - 2 * t) ^ (-(3 / 2 : ℝ))
  | 2, t => 3 * (1 - 2 * t) ^ (-(5 / 2 : ℝ))
  | 3, t => 15 * (1 - 2 * t) ^ (-(7 / 2 : ℝ))
  | _ + 4, t => 105 * (1 - 2 * t) ^ (-(9 / 2 : ℝ))

private lemma hasDerivAt_one_sub_two_mul_rpow (p t : ℝ) (ht : t < 1 / 2) :
    HasDerivAt (fun s : ℝ ↦ (1 - 2 * s) ^ p) ((-2 * p) * (1 - 2 * t) ^ (p - 1)) t := by
  have hne : 1 - 2 * t ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
  exact (hlin.rpow_const (Or.inl hne)).congr_deriv (by ring)

private lemma phi1_contDiffOn : ContDiffOn ℝ (4 : ℕ) phi1 (Iio (1 / 2 : ℝ)) := by
  have hphi : phi1 = fun t ↦ (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := funext phi1_def
  rw [hphi]
  exact (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).rpow_const_of_ne
    fun t ht ↦ by dsimp; linarith [mem_Iio.mp ht]

private lemma iteratedDeriv_phi1 {k : ℕ} (hk : k ≤ 4) {t : ℝ} (ht : t < 1 / 2) :
    iteratedDeriv k phi1 t = phi1Deriv k t := by
  refine iteratedDeriv_eq_of_isOpen isOpen_Iio phi1Deriv ?_ ?_ k hk t ht
  · intro x _
    exact (phi1_def x).symm
  · intro j hj x hx
    have hxlt : x < 1 / 2 := mem_Iio.mp hx
    rcases j with _ | _ | _ | _ | j
    · dsimp only [phi1Deriv]
      exact (hasDerivAt_one_sub_two_mul_rpow (-(1 / 2)) x hxlt).congr_deriv (by norm_num)
    · dsimp only [phi1Deriv]
      exact (hasDerivAt_one_sub_two_mul_rpow (-(3 / 2)) x hxlt).congr_deriv (by norm_num)
    · dsimp only [phi1Deriv]
      exact ((hasDerivAt_one_sub_two_mul_rpow (-(5 / 2)) x hxlt).const_mul 3).congr_deriv
        (by norm_num; ring)
    · dsimp only [phi1Deriv]
      exact ((hasDerivAt_one_sub_two_mul_rpow (-(7 / 2)) x hxlt).const_mul 15).congr_deriv
        (by norm_num; ring)
    · omega

/-- Second-order Lagrange Taylor expansion of `phi1 t = (1 - 2 * t) ^ (-1 / 2)` around `0`
for `0 < t < 1 / 2`. -/
theorem phi1_taylor_two {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    ∃ ξ ∈ Ioo 0 t,
      phi1 t = 1 + t + 3 / 2 * t ^ 2 + 15 * (1 - 2 * ξ) ^ (-(7 / 2 : ℝ)) / 6 * t ^ 3 := by
  have hsub : uIcc (0 : ℝ) t ⊆ Iio (1 / 2 : ℝ) := by
    rw [uIcc_of_le ht0.le]
    exact fun x hx ↦ hx.2.trans_lt ht1
  have hc : ContDiffOn ℝ (2 + 1 : ℕ) phi1 (Iio (1 / 2 : ℝ)) :=
    phi1_contDiffOn.of_le (by norm_num)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht0.ne (hc.mono hsub)
  have htay : taylorWithinEval phi1 2 (uIcc (0 : ℝ) t) 0 t = 1 + t + 3 / 2 * t ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0mem : (0 : ℝ) ∈ Iio (1 / 2 : ℝ) := by norm_num
    have h0 := iteratedDerivWithin_Icc_zero_eq isOpen_Iio h0mem ht0 hc (by norm_num : 0 ≤ 2)
    have h1 := iteratedDerivWithin_Icc_zero_eq isOpen_Iio h0mem ht0 hc (by norm_num : 1 ≤ 2)
    have h2 := iteratedDerivWithin_Icc_zero_eq isOpen_Iio h0mem ht0 hc (by norm_num : 2 ≤ 2)
    rw [h0, h1, h2, iteratedDeriv_phi1 (by norm_num) h0mem,
      iteratedDeriv_phi1 (by norm_num) h0mem, iteratedDeriv_phi1 (by norm_num) h0mem]
    simp [phi1Deriv]
    ring
  rw [uIoo_of_le ht0.le] at hξ
  have h3 : iteratedDeriv (2 + 1) phi1 ξ = 15 * (1 - 2 * ξ) ^ (-(7 / 2 : ℝ)) := by
    rw [iteratedDeriv_phi1 (by norm_num) (hξ.2.trans ht1)]
    rfl
  rw [htay, h3] at hrem
  refine ⟨ξ, hξ, ?_⟩
  have heq : phi1 t = (1 + t + 3 / 2 * t ^ 2) +
      15 * (1 - 2 * ξ) ^ (-(7 / 2 : ℝ)) * (t - 0) ^ (2 + 1) / ((2 + 1).factorial : ℝ) := by
    linarith
  rw [heq]
  norm_num [Nat.factorial]
  ring

/-- Third-order Lagrange Taylor expansion of `phi1 t = (1 - 2 * t) ^ (-1 / 2)` around `0`
for `0 < t < 1 / 2`. -/
theorem phi1_taylor_three {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    ∃ ξ ∈ Ioo 0 t,
      phi1 t = 1 + t + 3 / 2 * t ^ 2 + 5 / 2 * t ^ 3 +
        105 * (1 - 2 * ξ) ^ (-(9 / 2 : ℝ)) / 24 * t ^ 4 := by
  have hsub : uIcc (0 : ℝ) t ⊆ Iio (1 / 2 : ℝ) := by
    rw [uIcc_of_le ht0.le]
    exact fun x hx ↦ hx.2.trans_lt ht1
  have hc : ContDiffOn ℝ (3 + 1 : ℕ) phi1 (Iio (1 / 2 : ℝ)) := phi1_contDiffOn
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht0.ne (hc.mono hsub)
  have htay : taylorWithinEval phi1 3 (uIcc (0 : ℝ) t) 0 t =
      1 + t + 3 / 2 * t ^ 2 + 5 / 2 * t ^ 3 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0mem : (0 : ℝ) ∈ Iio (1 / 2 : ℝ) := by norm_num
    have h0 := iteratedDerivWithin_Icc_zero_eq isOpen_Iio h0mem ht0 hc (by norm_num : 0 ≤ 3)
    have h1 := iteratedDerivWithin_Icc_zero_eq isOpen_Iio h0mem ht0 hc (by norm_num : 1 ≤ 3)
    have h2 := iteratedDerivWithin_Icc_zero_eq isOpen_Iio h0mem ht0 hc (by norm_num : 2 ≤ 3)
    have h3 := iteratedDerivWithin_Icc_zero_eq isOpen_Iio h0mem ht0 hc (by norm_num : 3 ≤ 3)
    rw [h0, h1, h2, h3, iteratedDeriv_phi1 (by norm_num) h0mem,
      iteratedDeriv_phi1 (by norm_num) h0mem, iteratedDeriv_phi1 (by norm_num) h0mem,
      iteratedDeriv_phi1 (by norm_num) h0mem]
    simp [phi1Deriv]
    norm_num [Nat.factorial]
    ring
  rw [uIoo_of_le ht0.le] at hξ
  have h4 : iteratedDeriv (3 + 1) phi1 ξ = 105 * (1 - 2 * ξ) ^ (-(9 / 2 : ℝ)) := by
    rw [iteratedDeriv_phi1 (by norm_num) (hξ.2.trans ht1)]
    rfl
  rw [htay, h4] at hrem
  refine ⟨ξ, hξ, ?_⟩
  have heq : phi1 t = (1 + t + 3 / 2 * t ^ 2 + 5 / 2 * t ^ 3) +
      105 * (1 - 2 * ξ) ^ (-(9 / 2 : ℝ)) * (t - 0) ^ (3 + 1) / ((3 + 1).factorial : ℝ) := by
    linarith
  rw [heq]
  norm_num [Nat.factorial]
  ring

private def phi2Deriv : ℕ → ℝ → ℝ
  | 0, t => Real.log (1 + t)
  | 1, t => (1 + t)⁻¹
  | 2, t => -((1 + t) ^ 2)⁻¹
  | _ + 3, t => 2 * ((1 + t) ^ 3)⁻¹

private lemma phi2_contDiffOn : ContDiffOn ℝ (3 : ℕ) phi2 (Ioi (-1 : ℝ)) := by
  have hphi : phi2 = fun t ↦ Real.log (1 + t) := funext phi2_def
  rw [hphi]
  exact (contDiffOn_const.add contDiffOn_id).log fun t ht ↦ by dsimp; linarith [mem_Ioi.mp ht]

private lemma iteratedDeriv_phi2 {k : ℕ} (hk : k ≤ 3) {t : ℝ} (ht : -1 < t) :
    iteratedDeriv k phi2 t = phi2Deriv k t := by
  refine iteratedDeriv_eq_of_isOpen isOpen_Ioi phi2Deriv ?_ ?_ k hk t ht
  · intro x _
    exact (phi2_def x).symm
  · intro j hj x hx
    have hxpos : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
    have hadd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
    rcases j with _ | _ | _ | j
    · dsimp only [phi2Deriv]
      exact (hadd.log hxpos.ne').congr_deriv (by ring)
    · dsimp only [phi2Deriv]
      exact (hadd.inv hxpos.ne').congr_deriv (by ring)
    · dsimp only [phi2Deriv]
      have hsq : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + x)) x :=
        (hadd.pow 2).congr_deriv (by norm_num)
      exact (hsq.inv (pow_ne_zero 2 hxpos.ne')).neg.congr_deriv (by field_simp [hxpos.ne'])
    · omega

/-- Second-order Lagrange Taylor expansion of `phi2 t = Real.log (1 + t)` around `0`
for `0 < t`. -/
theorem phi2_taylor_two {t : ℝ} (ht0 : 0 < t) :
    ∃ ξ ∈ Ioo 0 t, phi2 t = t - t ^ 2 / 2 + 2 / (1 + ξ) ^ 3 / 6 * t ^ 3 := by
  have hsub : uIcc (0 : ℝ) t ⊆ Ioi (-1 : ℝ) := by
    rw [uIcc_of_le ht0.le]
    exact fun x hx ↦ mem_Ioi.mpr (by linarith [(mem_Icc.mp hx).1])
  have hc : ContDiffOn ℝ (2 + 1 : ℕ) phi2 (Ioi (-1 : ℝ)) := phi2_contDiffOn
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht0.ne (hc.mono hsub)
  have htay : taylorWithinEval phi2 2 (uIcc (0 : ℝ) t) 0 t = t - t ^ 2 / 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0mem : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
    have h0 := iteratedDerivWithin_Icc_zero_eq isOpen_Ioi h0mem ht0 hc (by norm_num : 0 ≤ 2)
    have h1 := iteratedDerivWithin_Icc_zero_eq isOpen_Ioi h0mem ht0 hc (by norm_num : 1 ≤ 2)
    have h2 := iteratedDerivWithin_Icc_zero_eq isOpen_Ioi h0mem ht0 hc (by norm_num : 2 ≤ 2)
    rw [h0, h1, h2, iteratedDeriv_phi2 (by norm_num) h0mem,
      iteratedDeriv_phi2 (by norm_num) h0mem, iteratedDeriv_phi2 (by norm_num) h0mem]
    simp [phi2Deriv]
    ring
  rw [uIoo_of_le ht0.le] at hξ
  have h3 : iteratedDeriv (2 + 1) phi2 ξ = 2 / (1 + ξ) ^ 3 := by
    rw [iteratedDeriv_phi2 (by norm_num) (by linarith [hξ.1])]
    simp [phi2Deriv, div_eq_mul_inv]
  rw [htay, h3] at hrem
  refine ⟨ξ, hξ, ?_⟩
  have heq : phi2 t = (t - t ^ 2 / 2) +
      2 / (1 + ξ) ^ 3 * (t - 0) ^ (2 + 1) / ((2 + 1).factorial : ℝ) := by
    linarith
  rw [heq]
  norm_num [Nat.factorial]
  ring

private lemma iteratedDeriv_exp_eq (k : ℕ) : iteratedDeriv k Real.exp = Real.exp := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

private lemma taylorWithinEval_exp_zero (n : ℕ) (x : ℝ) (hx : (0 : ℝ) ≠ x) :
    taylorWithinEval Real.exp n (uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hud : UniqueDiffOn ℝ (uIcc (0 : ℝ) x) := uniqueDiffOn_uIcc hx
  have hmem : (0 : ℝ) ∈ uIcc 0 x := left_mem_uIcc
  have hc : ContDiffAt ℝ k Real.exp 0 := Real.contDiff_exp.contDiffAt.of_le le_top
  rw [iteratedDerivWithin_eq_iteratedDeriv hud hc hmem, iteratedDeriv_exp_eq, Real.exp_zero,
    smul_eq_mul, mul_one, sub_zero, inv_mul_eq_div]

/-- Zeroth-order Lagrange Taylor expansion of `Real.exp x` around `0`. -/
theorem exp_taylor_zero (x : ℝ) : ∃ ξ ∈ uIcc 0 x, Real.exp x = 1 + Real.exp ξ * x := by
  rcases eq_or_ne (0 : ℝ) x with rfl | hx
  · exact ⟨0, left_mem_uIcc, by norm_num⟩
  · have hc : ContDiffOn ℝ (0 + 1 : ℕ) Real.exp (uIcc 0 x) :=
      Real.contDiff_exp.contDiffOn.of_le le_top
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hc
    rw [taylorWithinEval_exp_zero 0 x hx, iteratedDeriv_exp_eq] at hrem
    refine ⟨ξ, uIoo_subset_uIcc_self hξ, ?_⟩
    norm_num [Finset.sum_range_one, Nat.factorial] at hrem
    linarith

/-- First-order Lagrange Taylor expansion of `Real.exp x` around `0`. -/
theorem exp_taylor_one (x : ℝ) : ∃ ξ ∈ uIcc 0 x, Real.exp x = 1 + x + Real.exp ξ / 2 * x ^ 2 := by
  rcases eq_or_ne (0 : ℝ) x with rfl | hx
  · exact ⟨0, left_mem_uIcc, by norm_num⟩
  · have hc : ContDiffOn ℝ (1 + 1 : ℕ) Real.exp (uIcc 0 x) :=
      Real.contDiff_exp.contDiffOn.of_le le_top
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hc
    rw [taylorWithinEval_exp_zero 1 x hx, iteratedDeriv_exp_eq] at hrem
    refine ⟨ξ, uIoo_subset_uIcc_self hξ, ?_⟩
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, Nat.factorial] at hrem
    linarith

/-- Second-order Lagrange Taylor expansion of `Real.exp x` around `0`. -/
theorem exp_taylor_two (x : ℝ) :
    ∃ ξ ∈ uIcc 0 x, Real.exp x = 1 + x + x ^ 2 / 2 + Real.exp ξ / 6 * x ^ 3 := by
  rcases eq_or_ne (0 : ℝ) x with rfl | hx
  · exact ⟨0, left_mem_uIcc, by norm_num⟩
  · have hc : ContDiffOn ℝ (2 + 1 : ℕ) Real.exp (uIcc 0 x) :=
      Real.contDiff_exp.contDiffOn.of_le le_top
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hc
    rw [taylorWithinEval_exp_zero 2 x hx, iteratedDeriv_exp_eq] at hrem
    refine ⟨ξ, uIoo_subset_uIcc_self hξ, ?_⟩
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, Nat.factorial] at hrem
    linarith

/-! ### Cutoff Geometry Bounds on `studentTU` and `studentTL` -/

/-- For `2 < v`, `1 < studentTU v`. -/
theorem studentTU_gt_one {v : ℝ} (hv : 2 < v) : 1 < studentTU v := by
  rw [studentTU_def, Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ (by linarith)]
  linarith

/-- For `2 < v`, `0 < studentTL v`. -/
theorem studentTL_pos {v : ℝ} (hv : 2 < v) : 0 < studentTL v := by
  rw [studentTL_def, sub_pos]
  exact studentTU_gt_one hv

/-- For `100 ≤ v`, `studentTU v ^ 2 ≤ 100 / 98`, `studentTU v < √2`, and `studentTL v < 1`. -/
theorem studentTU_sq_le_of_hundred_le {v : ℝ} (hv : 100 ≤ v) :
    studentTU v ^ 2 ≤ 100 / 98 ∧ studentTU v < √2 ∧ studentTL v < 1 := by
  have hv2 : 0 < v - 2 := by linarith
  have hsq : studentTU v ^ 2 = v / (v - 2) := by
    rw [studentTU_def]
    exact Real.sq_sqrt (div_nonneg (by linarith) hv2.le)
  have hle : v / (v - 2) ≤ 100 / 98 := by
    rw [div_le_div_iff₀ hv2 (by norm_num)]
    linarith
  have hlt2 : studentTU v ^ 2 < 2 := by linarith
  have hult : studentTU v < √2 := by
    rw [← @Real.sqrt_sq (studentTU v) (by rw [studentTU_def]; exact Real.sqrt_nonneg _)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt2
  have hs2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hL : studentTL v < 1 := by
    rw [studentTL_def]
    linarith
  exact ⟨hsq ▸ hle, hult, hL⟩

/-- For `0 < y` and `vThree y ≤ v`, `y * studentTL v ≤ 1` and `y ^ 2 * studentTL v ≤ 1`. -/
theorem studentTL_mul_le_one {y v : ℝ} (hy : 0 < y) (hv : vThree y ≤ v) :
    y * studentTL v ≤ 1 ∧ y ^ 2 * studentTL v ≤ 1 := by
  have hv3' := vThree_def y ▸ hv
  have hv2' : vTwo y ≤ v := le_trans (le_max_left _ _) hv3'
  have hv1' : vOne y ≤ v := le_trans (le_max_left _ _) (vTwo_def y ▸ hv2')
  have hv100 : 100 ≤ v := le_trans (le_max_left _ _) (vOne_def y ▸ hv1')
  have hv2pos : 0 < v - 2 := by linarith
  have h1 : 2 + 2 * y ^ 2 / (1 + 2 * y) ≤ v :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hv3')
  have h2 : 2 + 2 * y ^ 4 / (1 + 2 * y ^ 2) ≤ v :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hv3')
  have hy_bound : studentTL v ≤ 1 / y := by
    have hdiv : 2 / (v - 2) ≤ (1 + 2 * y) / y ^ 2 := by
      have hden1 : 0 < 1 + 2 * y := by positivity
      have hden2 : 0 < y ^ 2 := by positivity
      have ha : 2 * y ^ 2 ≤ (v - 2) * (1 + 2 * y) := by
        have := (div_le_iff₀ hden1).mp (by linarith : 2 * y ^ 2 / (1 + 2 * y) ≤ v - 2)
        linarith
      rw [div_le_div_iff₀ hv2pos hden2]
      linarith
    have hrat : v / (v - 2) ≤ (1 + 1 / y) ^ 2 := by
      have heq1 : v / (v - 2) = 1 + 2 / (v - 2) := by
        field_simp [hv2pos.ne']
        ring
      have heq2 : (1 + 1 / y) ^ 2 = 1 + (1 + 2 * y) / y ^ 2 := by
        field_simp [hy.ne']
        ring
      linarith
    have hu : studentTU v ≤ 1 + 1 / y := by
      rw [studentTU_def, Real.sqrt_le_left (by positivity)]
      exact hrat
    rw [studentTL_def]
    linarith
  have hy2_bound : studentTL v ≤ 1 / y ^ 2 := by
    have hdiv : 2 / (v - 2) ≤ (1 + 2 * y ^ 2) / y ^ 4 := by
      have hden1 : 0 < 1 + 2 * y ^ 2 := by positivity
      have hden2 : 0 < y ^ 4 := by positivity
      have ha : 2 * y ^ 4 ≤ (v - 2) * (1 + 2 * y ^ 2) := by
        have := (div_le_iff₀ hden1).mp (by linarith : 2 * y ^ 4 / (1 + 2 * y ^ 2) ≤ v - 2)
        linarith
      rw [div_le_div_iff₀ hv2pos hden2]
      linarith
    have hrat : v / (v - 2) ≤ (1 + 1 / y ^ 2) ^ 2 := by
      have heq1 : v / (v - 2) = 1 + 2 / (v - 2) := by
        field_simp [hv2pos.ne']
        ring
      have heq2 : (1 + 1 / y ^ 2) ^ 2 = 1 + (1 + 2 * y ^ 2) / y ^ 4 := by
        field_simp [hy.ne']
        ring
      linarith
    have hu : studentTU v ≤ 1 + 1 / y ^ 2 := by
      rw [studentTU_def, Real.sqrt_le_left (by positivity)]
      exact hrat
    rw [studentTL_def]
    linarith
  exact ⟨(le_div_iff₀' hy).mp hy_bound,
    (le_div_iff₀' (sq_pos_of_pos hy)).mp (by simpa [mul_comm] using hy2_bound)⟩

/-- **Lemma 3.1** (`\label{lemma1}`, `Hu-Hu-Huang-Li-2026-2-6.tex:488-493, 652-666`):
for `v ≥ vZeroConst`, `studentTL v = 1 / v + 3 / (2 * v ^ 2) + remainderR0 v` and
`|remainderR0 v| < cZero / v ^ 3`. -/
theorem lemma3_1 {v : ℝ} (hv : vZeroConst ≤ v) :
    studentTL v = 1 / v + 3 / (2 * v ^ 2) + remainderR0 v ∧
      |remainderR0 v| < cZero / v ^ 3 := by
  rw [vZeroConst_def] at hv
  have hv0 : 0 < v := by linarith
  have hv2 : 0 < v - 2 := by linarith
  have heq_r0 : studentTL v = 1 / v + 3 / (2 * v ^ 2) + remainderR0 v := by
    rw [remainderR0_def]
    ring
  refine ⟨heq_r0, ?_⟩
  have hLphi : studentTL v = phi1 (1 / v) - 1 := by
    rw [studentTL_def, studentTU_def, phi1_def]
    congr 1
    have h12 : 1 - 2 * (1 / v) = (v - 2) / v := by
      field_simp [hv0.ne']
    have hpos : 0 < (v - 2) / v := div_pos hv2 hv0
    rw [h12, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div, ← Real.sqrt_eq_rpow]
  have ht0 : 0 < 1 / v := one_div_pos.mpr hv0
  have ht1 : 1 / v < 1 / 2 := by
    rw [div_lt_div_iff₀ hv0 (by norm_num)]
    linarith
  obtain ⟨ξ₁, hξ₁, hphi⟩ := phi1_taylor_two ht0 ht1
  have hr0_eq : remainderR0 v = 15 * (1 - 2 * ξ₁) ^ (-(7 / 2 : ℝ)) / 6 / v ^ 3 := by
    rw [remainderR0_def, hLphi, hphi]
    ring
  have h12ξ : 49 / 50 ≤ 1 - 2 * ξ₁ := by
    have hξ_lt : ξ₁ < 1 / 100 :=
      hξ₁.2.trans_le ((div_le_div_iff₀ hv0 (by norm_num)).mpr (by linarith))
    linarith
  have h12ξ_pos : 0 < 1 - 2 * ξ₁ := by linarith
  have hrpow_le : (1 - 2 * ξ₁) ^ (-(7 / 2 : ℝ)) ≤ (50 / 49 : ℝ) ^ (7 / 2 : ℝ) := by
    rw [Real.rpow_neg h12ξ_pos.le, ← Real.inv_rpow h12ξ_pos.le]
    refine Real.rpow_le_rpow (inv_nonneg.mpr h12ξ_pos.le) ?_ (by norm_num)
    rw [inv_le_iff_one_le_mul₀ h12ξ_pos]
    linarith
  have hnum_lt : 15 * (50 / 49 : ℝ) ^ (7 / 2 : ℝ) / 6 < 3 := by
    have hpow2 : (((50 / 49 : ℝ) ^ (7 / 2 : ℝ)) ^ 2) = (50 / 49 : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast ((50 / 49 : ℝ) ^ (7 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50 / 49),
        show (7 / 2 : ℝ) * (2 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
    have hsq : (15 * (50 / 49 : ℝ) ^ (7 / 2 : ℝ) / 6) ^ 2 < 3 ^ 2 := by
      rw [div_pow, mul_pow, hpow2]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hpos_r0 : 0 < remainderR0 v := by
    rw [hr0_eq]
    have h1 : 0 < (1 - 2 * ξ₁) ^ (-(7 / 2 : ℝ)) := Real.rpow_pos_of_pos h12ξ_pos _
    positivity
  rw [abs_of_pos hpos_r0, hr0_eq, cZero_def]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) (by norm_num)) (by positivity)).trans_lt ?_
  exact div_lt_div_of_pos_right hnum_lt (by positivity)

/-- **Lemma 3.2** (`\label{lemma2}`, `Hu-Hu-Huang-Li-2026-2-6.tex:501-512, 670-701`):
for `0 < y`, `vOne y ≤ v`, and `1 ≤ x ≤ studentTU v`,
`Real.log (studentTKer (y ^ 2) v x) =`
`termE0 (y ^ 2) x + termE1 (y ^ 2) x / v + remainderR1 (y ^ 2) v x / v ^ 2`
and `|remainderR1 (y ^ 2) v x| < cOne y`. -/
theorem lemma3_2 {y v x : ℝ} (hy : 0 < y) (hv : vOne y ≤ v) (hx1 : 1 ≤ x)
    (hx2 : x ≤ studentTU v) :
    Real.log (studentTKer (y ^ 2) v x) =
        termE0 (y ^ 2) x + termE1 (y ^ 2) x / v + remainderR1 (y ^ 2) v x / v ^ 2 ∧
      |remainderR1 (y ^ 2) v x| < cOne y := by
  have hv100 : 100 ≤ v := le_trans (le_max_left _ _) (vOne_def y ▸ hv)
  have hv8a : 8 * y ^ 2 ≤ v := le_trans (le_max_right _ _) (vOne_def y ▸ hv)
  have hv0 : 0 < v := by linarith
  have heq : Real.log (studentTKer (y ^ 2) v x) =
      termE0 (y ^ 2) x + termE1 (y ^ 2) x / v + remainderR1 (y ^ 2) v x / v ^ 2 := by
    rw [remainderR1_def]
    field_simp [hv0.ne']
    ring
  refine ⟨heq, ?_⟩
  let a : ℝ := y ^ 2
  have ha : 0 < a := sq_pos_of_pos hy
  have hlog :
      Real.log (studentTKer a v x) = ((v + 1) / 2) * (phi2 (a / v) - phi2 (a * x ^ 2 / v)) := by
    rw [studentTKer_def, Real.log_rpow (by positivity)]
    have hq : (v + a) / (v + a * x ^ 2) = (1 + a / v) / (1 + a * x ^ 2 / v) := by
      field_simp [hv0.ne']
    rw [hq, Real.log_div (by positivity) (by positivity), phi2_def, phi2_def]
  obtain ⟨ξ₂, hξ₂, hphi2₁⟩ := phi2_taylor_two (t := a / v) (div_pos ha hv0)
  obtain ⟨ξ₃, hξ₃, hphi2₂⟩ := phi2_taylor_two (t := a * x ^ 2 / v) (by positivity)
  have hr1_eq : remainderR1 a v x =
      a ^ 2 / 4 * (x ^ 4 - 1) +
        (v + 1) / 2 * (2 / (1 + ξ₂) ^ 3 / 6 * (a ^ 3 / v) -
          2 / (1 + ξ₃) ^ 3 / 6 * (a ^ 3 * x ^ 6 / v)) := by
    rw [remainderR1_def, hlog, hphi2₁, hphi2₂, termE0_def, termE1_def]
    field_simp [hv0.ne']
    ring
  have hx_lt_s2 : x < √2 := hx2.trans_lt (studentTU_sq_le_of_hundred_le hv100).2.1
  have hx2_le : x ^ 2 ≤ 100 / 98 := by
    have h1 := pow_le_pow_left₀ (by linarith) hx2 2
    exact h1.trans (studentTU_sq_le_of_hundred_le hv100).1
  have hx4_lt : x ^ 4 < 4 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    nlinarith
  have hx6_lt : x ^ 6 < 8 := by
    have : x ^ 6 = (x ^ 2) ^ 3 := by ring
    have h2 : x ^ 2 ≤ 100 / 98 := hx2_le
    have h3 : (100 / 98 : ℝ) ^ 3 < 8 := by norm_num
    nlinarith
  have hx4_ge : 1 ≤ x ^ 4 := by
    have : 1 ≤ x ^ 2 := by nlinarith
    nlinarith
  have hphi2_ξ₂ : |2 / (1 + ξ₂) ^ 3| < 2 := by
    have hpos : 0 < 2 / (1 + ξ₂) ^ 3 := div_pos zero_lt_two (pow_pos (by linarith [hξ₂.1]) 3)
    rw [abs_of_pos hpos, div_lt_iff₀ (pow_pos (by linarith [hξ₂.1]) 3)]
    have h1lt : 1 < (1 + ξ₂) ^ 3 := one_lt_pow₀ (by linarith [hξ₂.1]) (by norm_num)
    linarith
  have hphi2_ξ₃ : |2 / (1 + ξ₃) ^ 3| < 2 := by
    have hpos : 0 < 2 / (1 + ξ₃) ^ 3 := div_pos zero_lt_two (pow_pos (by linarith [hξ₃.1]) 3)
    rw [abs_of_pos hpos, div_lt_iff₀ (pow_pos (by linarith [hξ₃.1]) 3)]
    have h1lt : 1 < (1 + ξ₃) ^ 3 := one_lt_pow₀ (by linarith [hξ₃.1]) (by norm_num)
    linarith
  have htr : |remainderR1 a v x| ≤
      a ^ 2 / 4 * (x ^ 4 - 1) +
        (v + 1) / 2 * (|2 / (1 + ξ₂) ^ 3| / 6 * (a ^ 3 / v) +
          |2 / (1 + ξ₃) ^ 3| / 6 * (a ^ 3 * x ^ 6 / v)) := by
    rw [hr1_eq]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx4_ge))]
    · rw [abs_mul, abs_of_pos (by positivity : 0 < (v + 1) / 2)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      refine add_le_add ?_ ?_
      · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (by positivity : 0 < a ^ 3 / v)]
      · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (by positivity : 0 < a ^ 3 * x ^ 6 / v)]
  have h1 : a ^ 2 / 4 * (x ^ 4 - 1) < 3 / 4 * a ^ 2 := by
    nlinarith only [hx4_lt, show 0 < a ^ 2 by positivity]
  have h2 : (v + 1) / 2 * (|2 / (1 + ξ₂) ^ 3| / 6 * (a ^ 3 / v) +
      |2 / (1 + ξ₃) ^ 3| / 6 * (a ^ 3 * x ^ 6 / v)) < 2 * a ^ 3 := by
    have hv1v : (v + 1) / v < 4 / 3 := by
      rw [div_lt_iff₀ hv0]
      linarith only [hv100]
    have hbr : |2 / (1 + ξ₂) ^ 3| / 6 * (a ^ 3 / v) +
        |2 / (1 + ξ₃) ^ 3| / 6 * (a ^ 3 * x ^ 6 / v) < 3 * a ^ 3 / v := by
      have ht1 : |2 / (1 + ξ₂) ^ 3| / 6 * (a ^ 3 / v) < 2 / 6 * (a ^ 3 / v) :=
        mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hphi2_ξ₂ (by norm_num)) (by positivity)
      have ht2 : |2 / (1 + ξ₃) ^ 3| / 6 * (a ^ 3 * x ^ 6 / v) < 2 / 6 * (a ^ 3 * 8 / v) := by
        have hp1 : |2 / (1 + ξ₃) ^ 3| / 6 < 2 / 6 := div_lt_div_of_pos_right hphi2_ξ₃ (by norm_num)
        have hp2 : a ^ 3 * x ^ 6 / v < a ^ 3 * 8 / v :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hx6_lt (by positivity)) hv0
        have hn1 : 0 ≤ |2 / (1 + ξ₃) ^ 3| / 6 := by positivity
        have hn2 : 0 ≤ a ^ 3 * x ^ 6 / v := by positivity
        nlinarith only [hp1, hp2, hn1, hn2]
      linarith only [ht1, ht2,
        show 2 / 6 * (a ^ 3 / v) + 2 / 6 * (a ^ 3 * 8 / v) = 3 * a ^ 3 / v by ring]
    have hprod : (v + 1) / 2 * (3 * a ^ 3 / v) < 2 * a ^ 3 := by
      have heq' : (v + 1) / 2 * (3 * a ^ 3 / v) = 3 / 2 * a ^ 3 * ((v + 1) / v) := by ring
      rw [heq']
      nlinarith only [hv1v, show 0 < a ^ 3 by positivity]
    exact (mul_lt_mul_of_pos_left hbr (by positivity)).trans hprod
  rw [cOne_def]
  have ha2 : a ^ 2 = y ^ 4 := by dsimp only [a]; ring
  have ha3 : a ^ 3 = y ^ 6 := by dsimp only [a]; ring
  have hsum : a ^ 2 / 4 * (x ^ 4 - 1) +
      (v + 1) / 2 * (|2 / (1 + ξ₂) ^ 3| / 6 * (a ^ 3 / v) +
        |2 / (1 + ξ₃) ^ 3| / 6 * (a ^ 3 * x ^ 6 / v)) < 2 * y ^ 6 + 3 / 4 * y ^ 4 := by
    calc a ^ 2 / 4 * (x ^ 4 - 1) +
          (v + 1) / 2 * (|2 / (1 + ξ₂) ^ 3| / 6 * (a ^ 3 / v) +
            |2 / (1 + ξ₃) ^ 3| / 6 * (a ^ 3 * x ^ 6 / v))
        < 3 / 4 * a ^ 2 + 2 * a ^ 3 := add_lt_add h1 h2
      _ = 2 * y ^ 6 + 3 / 4 * y ^ 4 := by rw [ha2, ha3]; ring
  exact htr.trans_lt hsum

/-- **Lemma 3.3** (`\label{lemma3}`, `Hu-Hu-Huang-Li-2026-2-6.tex:515-526, 705-773`):
for `1 ≤ y`, `vTwo y ≤ v`, and `1 ≤ x ≤ studentTU v`,
`studentTKer (y ^ 2) v x =`
`Real.exp (termE0 (y ^ 2) x) * (1 + termE1 (y ^ 2) x / v + remainderR2 (y ^ 2) v x / v ^ 2)`
and `|remainderR2 (y ^ 2) v x| < cTwo y`. -/
theorem lemma3_3 {y v x : ℝ} (hy : 1 ≤ y) (hv : vTwo y ≤ v) (hx1 : 1 ≤ x)
    (hx2 : x ≤ studentTU v) :
    studentTKer (y ^ 2) v x =
        Real.exp (termE0 (y ^ 2) x) *
          (1 + termE1 (y ^ 2) x / v + remainderR2 (y ^ 2) v x / v ^ 2) ∧
      |remainderR2 (y ^ 2) v x| < cTwo y := by
  have hy0 : 0 < y := by linarith
  have hv1 : vOne y ≤ v := le_trans (le_max_left _ _) (vTwo_def y ▸ hv)
  have hv100 : 100 ≤ v := le_trans (le_max_left _ _) (vOne_def y ▸ hv1)
  have hv0 : 0 < v := by linarith
  let a : ℝ := y ^ 2
  have ha : 1 ≤ a := by dsimp only [a]; nlinarith
  let z : ℝ := termE1 a x / v + remainderR1 a v x / v ^ 2
  obtain ⟨hlog, hr1⟩ := lemma3_2 hy0 hv1 hx1 hx2
  have hker_pos : 0 < studentTKer a v x := by
    rw [studentTKer_def]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hker_eq : studentTKer a v x = Real.exp (termE0 a x) * Real.exp z := by
    rw [← Real.exp_add, show termE0 a x + z = Real.log (studentTKer a v x) by
      dsimp only [a, z]; rw [← add_assoc]; exact hlog.symm, Real.exp_log hker_pos]
  have hmain_eq : studentTKer a v x =
      Real.exp (termE0 a x) * (1 + termE1 a x / v + remainderR2 a v x / v ^ 2) := by
    rw [hker_eq, remainderR2_def]
    congr 1
    dsimp only [z]
    field_simp [hv0.ne']
    ring
  refine ⟨hmain_eq, ?_⟩
  obtain ⟨ξ₄, hξ₄, hexp⟩ := exp_taylor_two z
  have hr2_eq : remainderR2 a v x =
      remainderR1 a v x + termE1 a x ^ 2 / 2 + remainderR1 a v x * termE1 a x / v +
        remainderR1 a v x ^ 2 / (2 * v ^ 2) + Real.exp ξ₄ / 6 * (v ^ 2 * z ^ 3) := by
    rw [remainderR2_def]
    change v ^ 2 * (Real.exp z - 1 - termE1 a x / v) = _
    rw [hexp]
    dsimp only [z]
    field_simp [hv0.ne']
    ring
  have hx2_le : x ^ 2 ≤ 100 / 98 := by
    have h1 := pow_le_pow_left₀ (by linarith) hx2 2
    exact h1.trans (studentTU_sq_le_of_hundred_le hv100).1
  have hE1_nonneg : 0 ≤ termE1 a x := by
    rw [termE1_def]
    have hfac : a ^ 2 / 4 * (x ^ 4 - 1) - a / 2 * (x ^ 2 - 1) =
        (x ^ 2 - 1) * (a ^ 2 * (x ^ 2 + 1) - 2 * a) / 4 := by ring
    rw [hfac]
    have hx2_1 : 0 ≤ x ^ 2 - 1 := by nlinarith
    have ha_fac : 0 ≤ a ^ 2 * (x ^ 2 + 1) - 2 * a := by
      have : a * (x ^ 2 + 1) ≥ 2 := by nlinarith
      nlinarith
    exact div_nonneg (mul_nonneg hx2_1 ha_fac) (by norm_num)
  have hE1_lt : termE1 a x < 3 / 4 * a ^ 2 := by
    rw [termE1_def]
    have hx4 : x ^ 4 - 1 < 3 := by
      have : x ^ 4 = (x ^ 2) ^ 2 := by ring
      nlinarith
    have hx2_pos : 1 ≤ x ^ 2 := by nlinarith
    have hx2_1 : 0 ≤ a / 2 * (x ^ 2 - 1) := mul_nonneg (by positivity) (by linarith)
    have hmul : a ^ 2 / 4 * (x ^ 4 - 1) < a ^ 2 / 4 * 3 :=
      mul_lt_mul_of_pos_left hx4 (by positivity)
    linarith only [hmul, hx2_1]
  have hc1_pos : 0 < cOne y := by rw [cOne_def]; positivity
  have hva2 : 3 / 2 * a ^ 2 ≤ v := by
    have hv' := (le_max_left (3 * y ^ 4 / 2) (√(2 * cOne y))).trans
      ((le_max_right (vOne y) _).trans (vTwo_def y ▸ hv))
    nlinarith only [hv', show a ^ 2 = y ^ 4 by dsimp only [a]; ring]
  have hvc1 : 2 * cOne y ≤ v ^ 2 := by
    have hv' := (le_max_right (3 * y ^ 4 / 2) (√(2 * cOne y))).trans
      ((le_max_right (vOne y) _).trans (vTwo_def y ▸ hv))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv' 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hz_lt : |z| < 1 := by
    dsimp only [z]
    have h1 : |termE1 a x / v| < 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg hE1_nonneg hv0.le), div_lt_iff₀ hv0]
      linarith only [hE1_lt, hva2]
    have h2 : |remainderR1 a v x / v ^ 2| < 1 / 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hv0), div_lt_iff₀ (sq_pos_of_pos hv0)]
      have hr1' : |remainderR1 a v x| < cOne y := hr1
      linarith only [hr1', hvc1]
    linarith only [abs_add_le (termE1 a x / v) (remainderR1 a v x / v ^ 2), h1, h2]
  have hξ₄_lt : ξ₄ < 1 := by
    have hmax : ξ₄ ≤ max 0 z := (mem_uIcc.mp hξ₄).elim (fun h ↦ h.2.trans (le_max_right 0 z))
      (fun h ↦ h.2.trans (le_max_left 0 z))
    exact hmax.trans_lt (max_lt one_pos (abs_lt.mp hz_lt).2)
  have hexpξ : Real.exp ξ₄ / 6 ≤ 1 / 2 := by
    have h := (Real.exp_le_exp.mpr hξ₄_lt.le).trans Real.exp_one_lt_three.le
    linarith
  have ht1 : termE1 a x ^ 2 / 2 ≤ 9 / 32 * a ^ 4 := by nlinarith only [hE1_nonneg, hE1_lt]
  have ht2 : |remainderR1 a v x * termE1 a x / v| ≤ 1 / 2 * cOne y := by
    rw [abs_div, abs_mul, abs_of_pos hv0, abs_of_nonneg hE1_nonneg, div_le_iff₀ hv0]
    have hE1_v : termE1 a x < v / 2 := by linarith only [hE1_lt, hva2]
    have hr1' : |remainderR1 a v x| < cOne y := hr1
    have hprod : |remainderR1 a v x| * termE1 a x ≤ cOne y * (v / 2) :=
      mul_le_mul hr1'.le hE1_v.le hE1_nonneg hc1_pos.le
    linarith only [hprod]
  have ht3 : remainderR1 a v x ^ 2 / (2 * v ^ 2) ≤ 1 / 4 * cOne y := by
    rw [div_le_iff₀ (by positivity)]
    have hr1' : |remainderR1 a v x| < cOne y := hr1
    have hsq : remainderR1 a v x ^ 2 ≤ cOne y ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hr1'.le 2
    nlinarith only [hsq, hvc1, hc1_pos]
  have ht4 : |Real.exp ξ₄ / 6 * (v ^ 2 * z ^ 3)| ≤
      1 / 2 * (y ^ ((8 : ℝ) / 3) + (cOne y) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp ξ₄ / 6)]
    refine mul_le_mul hexpξ ?_ (abs_nonneg _) (by positivity)
    let r : ℝ := v ^ ((1 : ℝ) / 3)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hv0 _
    have hr3 : r ^ 3 = v := by
      dsimp only [r]
      rw [← Real.rpow_natCast (v ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hv0.le,
        show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hv43 : v ^ ((4 : ℝ) / 3) = v * r := by
      dsimp only [r]
      rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hv0, Real.rpow_one]
    have hcube : v ^ 2 * z ^ 3 = (termE1 a x / r + remainderR1 a v x / v ^ ((4 : ℝ) / 3)) ^ 3 := by
      rw [hv43]
      dsimp only [z]
      have hv_eq : v = r ^ 3 := hr3.symm
      rw [hv_eq]
      field_simp [hr_pos.ne']
    rw [hcube, abs_pow]
    have hterm_a : termE1 a x / r ≤ y ^ ((8 : ℝ) / 3) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
      rw [div_pow, hr3]
      have hLHS : termE1 a x ^ 3 / v ≤ (3 / 4 * a ^ 2) ^ 3 / (3 / 2 * a ^ 2) := by
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hE1_nonneg hE1_lt.le 3)
          (by positivity) hva2
      have hpow_y : (y ^ ((8 : ℝ) / 3)) ^ 3 = y ^ 8 := by
        rw [← Real.rpow_natCast (y ^ ((8 : ℝ) / 3)) 3, ← Real.rpow_mul hy0.le,
          show ((8 : ℝ) / 3) * (3 : ℕ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hpow_y]
      have ha4 : (3 / 4 * a ^ 2) ^ 3 / (3 / 2 * a ^ 2) = 9 / 32 * y ^ 8 := by
        dsimp only [a]
        field_simp [hy0.ne']
        ring
      linarith only [hLHS, ha4, show (0 : ℝ) ≤ y ^ 8 by positivity]
    have hterm_c : |remainderR1 a v x| / v ^ ((4 : ℝ) / 3) ≤ (cOne y) ^ ((1 : ℝ) / 3) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
      have hv4 : (v ^ ((4 : ℝ) / 3)) ^ 3 = v ^ 4 := by
        rw [← Real.rpow_natCast (v ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hv0.le,
          show ((4 : ℝ) / 3) * (3 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      have hc1_3 : ((cOne y) ^ ((1 : ℝ) / 3)) ^ 3 = cOne y := by
        rw [← Real.rpow_natCast ((cOne y) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hc1_pos.le,
          show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
      rw [div_pow, hv4, hc1_3]
      have hv4_ge : 4 * cOne y ^ 2 ≤ v ^ 4 := by
        have hsq := pow_le_pow_left₀ (by positivity) hvc1 2
        linarith only [hsq, show (2 * cOne y) ^ 2 = 4 * cOne y ^ 2 by ring,
          show (v ^ 2) ^ 2 = v ^ 4 by ring]
      have hnum_le : |remainderR1 a v x| ^ 3 ≤ cOne y ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hr1.le 3
      calc |remainderR1 a v x| ^ 3 / v ^ 4
          ≤ cOne y ^ 3 / (4 * cOne y ^ 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hv4_ge
        _ = cOne y / 4 := by field_simp [hc1_pos.ne']
        _ ≤ cOne y := by linarith only [hc1_pos]
    have hsum_abs : |termE1 a x / r + remainderR1 a v x / v ^ ((4 : ℝ) / 3)| ≤
        y ^ ((8 : ℝ) / 3) + (cOne y) ^ ((1 : ℝ) / 3) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hr_pos, abs_div, abs_of_pos (Real.rpow_pos_of_pos hv0 _),
        abs_of_nonneg hE1_nonneg]
      exact add_le_add hterm_a hterm_c
    exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 3
  have hexpand : 1 / 2 * (y ^ ((8 : ℝ) / 3) + (cOne y) ^ ((1 : ℝ) / 3)) ^ 3 =
      1 / 2 * y ^ 8 + 1 / 2 * cOne y +
        3 / 2 * ((cOne y) ^ ((2 : ℝ) / 3) * y ^ ((8 : ℝ) / 3) +
          (cOne y) ^ ((1 : ℝ) / 3) * y ^ ((16 : ℝ) / 3)) := by
    have hy8 : (y ^ ((8 : ℝ) / 3)) ^ 3 = y ^ 8 := by
      rw [← Real.rpow_natCast (y ^ ((8 : ℝ) / 3)) 3, ← Real.rpow_mul hy0.le,
        show ((8 : ℝ) / 3) * (3 : ℕ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
    have hy16 : (y ^ ((8 : ℝ) / 3)) ^ 2 = y ^ ((16 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (y ^ ((8 : ℝ) / 3)) 2, ← Real.rpow_mul hy0.le,
        show ((8 : ℝ) / 3) * (2 : ℕ) = 16 / 3 by norm_num]
    have hc1 : ((cOne y) ^ ((1 : ℝ) / 3)) ^ 3 = cOne y := by
      rw [← Real.rpow_natCast ((cOne y) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hc1_pos.le,
        show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hc2 : ((cOne y) ^ ((1 : ℝ) / 3)) ^ 2 = (cOne y) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((cOne y) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hc1_pos.le,
        show ((1 : ℝ) / 3) * (2 : ℕ) = 2 / 3 by norm_num]
    calc 1 / 2 * (y ^ ((8 : ℝ) / 3) + (cOne y) ^ ((1 : ℝ) / 3)) ^ 3
        = 1 / 2 * (y ^ ((8 : ℝ) / 3)) ^ 3 + 1 / 2 * ((cOne y) ^ ((1 : ℝ) / 3)) ^ 3 +
            3 / 2 * (((cOne y) ^ ((1 : ℝ) / 3)) ^ 2 * y ^ ((8 : ℝ) / 3) +
              (cOne y) ^ ((1 : ℝ) / 3) * (y ^ ((8 : ℝ) / 3)) ^ 2) := by ring
      _ = _ := by rw [hy8, hy16, hc1, hc2]
  have htr2 : |remainderR2 a v x| ≤
      |remainderR1 a v x| + termE1 a x ^ 2 / 2 + |remainderR1 a v x * termE1 a x / v| +
        remainderR1 a v x ^ 2 / (2 * v ^ 2) + |Real.exp ξ₄ / 6 * (v ^ 2 * z ^ 3)| := by
    rw [hr2_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_
      (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ remainderR1 a v x ^ 2 / (2 * v ^ 2)))))
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ termE1 a x ^ 2 / 2))))
  have ha4 : a ^ 4 = y ^ 8 := by dsimp only [a]; ring
  have hr1' : |remainderR1 a v x| < cOne y := hr1
  have hsum_lt :
      |remainderR1 a v x| + termE1 a x ^ 2 / 2 + |remainderR1 a v x * termE1 a x / v| +
          remainderR1 a v x ^ 2 / (2 * v ^ 2) + |Real.exp ξ₄ / 6 * (v ^ 2 * z ^ 3)| <
        cOne y + 9 / 32 * a ^ 4 + 1 / 2 * cOne y + 1 / 4 * cOne y +
          1 / 2 * (y ^ ((8 : ℝ) / 3) + (cOne y) ^ ((1 : ℝ) / 3)) ^ 3 :=
    add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le
        (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hr1' ht1) ht2) ht3) ht4
  rw [cTwo_def]
  calc |remainderR2 a v x|
      ≤ _ := htr2
    _ < cOne y + 9 / 32 * a ^ 4 + 1 / 2 * cOne y + 1 / 4 * cOne y +
          1 / 2 * (y ^ ((8 : ℝ) / 3) + (cOne y) ^ ((1 : ℝ) / 3)) ^ 3 := hsum_lt
    _ = 9 / 4 * cOne y + 25 / 32 * y ^ 8 +
          3 / 2 * ((cOne y) ^ ((2 : ℝ) / 3) * y ^ ((8 : ℝ) / 3) +
            (cOne y) ^ ((1 : ℝ) / 3) * y ^ ((16 : ℝ) / 3)) := by
        rw [hexpand, ha4]; ring

end Papers.arxiv_2602_06758
