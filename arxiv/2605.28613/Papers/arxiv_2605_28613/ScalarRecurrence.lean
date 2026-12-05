module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Scalar DMF Recurrence, Invariant Intervals, and Asymptotic Convergence (`arXiv:2605.28613`)

Formalizes the decoupled scalar eigenvalue recurrence `d(k + 1) = d(k) - η d(k)^{N - 1}(d(k)^N - μ)`
(`main.tex` eq. (27)), hitting-time comparison lemmas, the `N = 1` closed form, invariant intervals
across all spectral regimes (`μ > α^N`, `0 ≤ μ ≤ α^N`, `μ = 0`, `μ < 0`; Chou et al. 2024,
Lemma 2.2), and asymptotic convergence `d(k) → max(μ, 0)^{1/N}`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2605_28613

/-! ### 1. Basic Recurrence API, Hitting-Time Lemmas, and `N = 1` Closed Form -/

/-- Exact closed-form error decay for depth `N = 1`: `d(k) - μ = (1 - η)^k (α - μ)`. -/
theorem scalarRec_N1_eq (α η μ : ℝ) (k : ℕ) :
    scalarRec 1 α η μ k - μ = (1 - η) ^ k * (α - μ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [scalarRec_succ, Nat.sub_self, pow_zero, pow_one, mul_one]
      calc
        scalarRec 1 α η μ k - η * (scalarRec 1 α η μ k - μ) - μ
            = (1 - η) * (scalarRec 1 α η μ k - μ) := by ring
        _ = (1 - η) ^ (k + 1) * (α - μ) := by rw [ih]; ring

/-- If `|d(k) - target| ≤ tol`, then `minHitTime d target tol ≤ k`. -/
theorem minHitTime_le_of_le {d : ℕ → ℝ} {target tol : ℝ} {k : ℕ}
    (hk : |d k - target| ≤ tol) : minHitTime d target tol ≤ k :=
  Nat.sInf_le hk

/-- If some iterate hits the `tol`-neighborhood of `target` and every such iterate satisfies
`c ≤ k`, then `c ≤ minHitTime d target tol`. -/
theorem le_minHitTime_of_forall {d : ℕ → ℝ} {target tol c : ℝ}
    (hne : ∃ k : ℕ, |d k - target| ≤ tol)
    (hbound : ∀ k : ℕ, |d k - target| ≤ tol → c ≤ (k : ℝ)) :
    c ≤ (minHitTime d target tol : ℝ) :=
  hbound (minHitTime d target tol)
    (Nat.sInf_mem (show {k : ℕ | |d k - target| ≤ tol}.Nonempty from hne))

/-- Under a target perturbation `|target₁ - target₂| ≤ β`, hitting `target₁` within `eps + β`
requires at least as many steps as hitting `target₂` within `eps + 2 * β`. -/
theorem minHitTime_perturbed_ge {d : ℕ → ℝ} {target₁ target₂ eps β : ℝ}
    (hβ : |target₁ - target₂| ≤ β)
    (hne : ∃ k : ℕ, |d k - target₁| ≤ eps + β) :
    minHitTime d target₂ (eps + 2 * β) ≤ minHitTime d target₁ (eps + β) := by
  refine le_csInf (show {k : ℕ | |d k - target₁| ≤ eps + β}.Nonempty from hne) fun k hk ↦ ?_
  have hk' : |d k - target₁| ≤ eps + β := hk
  have hk₂ : |d k - target₂| ≤ eps + 2 * β := by
    have : d k - target₂ = (d k - target₁) + (target₁ - target₂) := by ring
    rw [this]; linarith [abs_add_le (d k - target₁) (target₁ - target₂)]
  exact minHitTime_le_of_le hk₂

/-! ### 2. Algebraic Helpers and Invariant Intervals for `N ≥ 2` (Chou et al. 2024, Lemma 2.2) -/

theorem geom_sum_pow_sub (x y : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    x ^ N - y ^ N = (x - y) * ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * y ^ j := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hshift : ∑ j ∈ Finset.range k, x ^ (k - j) * y ^ j =
        x * ∑ j ∈ Finset.range k, x ^ (k - 1 - j) * y ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
      rw [← mul_assoc, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
    rw [hshift, mul_add, ← mul_assoc, mul_comm (x - y) x, mul_assoc, ← ih]
    ring

theorem geom_sum_le_of_le {x y M : ℝ} {N : ℕ} (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
    (hxM : x ≤ M) (hyM : y ≤ M) :
    ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * y ^ j ≤ (N : ℝ) * M ^ (N - 1) := by
  refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hjN : j ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  calc
    x ^ (N - 1 - j) * y ^ j ≤ M ^ (N - 1 - j) * M ^ j :=
      mul_le_mul (pow_le_pow_left₀ hx₀ hxM _) (pow_le_pow_left₀ hy₀ hyM _)
        (pow_nonneg hy₀ _) (pow_nonneg (hx₀.trans hxM) _)
    _ = M ^ (N - 1) := by rw [← pow_add, Nat.sub_add_cancel hjN]

theorem geom_sum_ge_of_ge {x y m : ℝ} {N : ℕ} (hm₀ : 0 ≤ m) (hxm : m ≤ x) (hym : m ≤ y) :
    (N : ℝ) * m ^ (N - 1) ≤ ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * y ^ j := by
  refine le_trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjN : j ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  calc
    m ^ (N - 1) = m ^ (N - 1 - j) * m ^ j := by rw [← pow_add, Nat.sub_add_cancel hjN]
    _ ≤ x ^ (N - 1 - j) * y ^ j :=
      mul_le_mul (pow_le_pow_left₀ hm₀ hxm _) (pow_le_pow_left₀ hm₀ hym _)
        (pow_nonneg hm₀ _) (pow_nonneg (hm₀.trans hxm) _)

theorem rpow_one_div_pow_nat {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    (x ^ ((1 : ℝ) / (N : ℝ))) ^ N = x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hN0, Real.rpow_one]

theorem rpow_one_div_pow_two_sub {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 2 ≤ N) :
    (x ^ ((1 : ℝ) / (N : ℝ))) ^ (2 * N - 2) = x ^ (2 - 2 / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hcast]; congr 1; field_simp [hN0]

theorem rpow_one_div_pow_sub_one {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    (x ^ ((1 : ℝ) / (N : ℝ))) ^ (N - 1) = x ^ (1 - 1 / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN]; push_cast; ring
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hcast]; congr 1; field_simp [hN0]

private theorem step_lt_of_gt {N : ℕ} {α η μ x : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hμ : α ^ N < μ)
    (hη₀ : 0 < η) (hη₁ : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))))
    (hxα : α ≤ x) (hxM : x < μ ^ ((1 : ℝ) / (N : ℝ))) :
    x < x - η * x ^ (N - 1) * (x ^ N - μ) ∧
      x - η * x ^ (N - 1) * (x ^ N - μ) < μ ^ ((1 : ℝ) / (N : ℝ)) := by
  have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hμ
  set M := μ ^ ((1 : ℝ) / (N : ℝ))
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀.le (by omega)
  have hx₀ : 0 < x := lt_of_lt_of_le hα hxα
  have hxN_lt : x ^ N < μ := by rw [← hMN]; exact pow_lt_pow_left₀ hxM hx₀.le (by omega)
  refine ⟨by nlinarith [mul_pos (mul_pos hη₀ (pow_pos hx₀ (N - 1))) (sub_pos.mpr hxN_lt)], ?_⟩
  have hsub : μ - x ^ N = (M - x) * ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * x ^ j := by
    rw [← hMN]; exact geom_sum_pow_sub M x (by omega : 1 ≤ N)
  have hfac : M - (x - η * x ^ (N - 1) * (x ^ N - μ)) =
      (M - x) * (1 - η * x ^ (N - 1) * ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * x ^ j) := by
    linear_combination -(η * x ^ (N - 1) * hsub)
  have hp : M ^ (N - 1) * M ^ (N - 1) = M ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
  have hsum : x ^ (N - 1) * ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * x ^ j ≤
      (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)) := by
    calc
      x ^ (N - 1) * ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * x ^ j
          ≤ M ^ (N - 1) * ((N : ℝ) * M ^ (N - 1)) :=
        mul_le_mul (pow_le_pow_left₀ hx₀.le hxM.le _)
          (geom_sum_le_of_le hM₀.le hx₀.le le_rfl hxM.le)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (pow_nonneg hM₀.le _)
      _ = (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)) := by
        rw [← rpow_one_div_pow_two_sub hμ₀.le hN, ← hp]; ring
  have hden : 0 < (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)) := by positivity
  have hη_prod : η * (x ^ (N - 1) * ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * x ^ j) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum hη₀.le) ((lt_div_iff₀ hden).mp hη₁)
  linarith [mul_pos (sub_pos.mpr hxM) (show 0 < 1 - η * x ^ (N - 1) *
    ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * x ^ j by linarith)]

/-- Strict invariant-interval version of Chou et al. (2024) Lemma 2.2 when `μ > α^N`. -/
theorem scalarRec_lt_of_gt {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hμ : α ^ N < μ)
    (hη₀ : 0 < η) (hη₁ : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ)))) (k : ℕ) :
    α ≤ scalarRec N α η μ k ∧ scalarRec N α η μ k < scalarRec N α η μ (k + 1) ∧
      scalarRec N α η μ k < μ ^ ((1 : ℝ) / (N : ℝ)) := by
  have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hμ
  have hαM : α < μ ^ ((1 : ℝ) / (N : ℝ)) := by
    by_contra hle; push Not at hle
    have : (μ ^ ((1 : ℝ) / (N : ℝ))) ^ N ≤ α ^ N :=
      pow_le_pow_left₀ (Real.rpow_nonneg hμ₀.le _) hle N
    rw [rpow_one_div_pow_nat hμ₀.le (by omega)] at this; linarith
  induction k with
  | zero =>
      simp only [scalarRec_zero, scalarRec_succ]
      exact ⟨le_rfl, (step_lt_of_gt hN hα hμ hη₀ hη₁ le_rfl hαM).1, hαM⟩
  | succ k ih =>
      obtain ⟨hkα, hkst, hkM⟩ := ih
      have hk1M : scalarRec N α η μ (k + 1) < μ ^ ((1 : ℝ) / (N : ℝ)) := by
        simpa [scalarRec_succ] using (step_lt_of_gt hN hα hμ hη₀ hη₁ hkα hkM).2
      exact ⟨le_trans hkα hkst.le,
        (step_lt_of_gt hN hα hμ hη₀ hη₁ (le_trans hkα hkst.le) hk1M).1, hk1M⟩

/-- Chou et al. (2024) Lemma 2.2 (growing positive case `μ > α^N`): `d(k)` increases
monotonically inside `[α, μ^{1/N}]`. -/
theorem scalarRec_mem_Icc_of_gt {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hμ : α ^ N < μ)
    (hη₀ : 0 < η) (hη₁ : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ)))) (k : ℕ) :
    α ≤ scalarRec N α η μ k ∧ scalarRec N α η μ k ≤ scalarRec N α η μ (k + 1) ∧
      scalarRec N α η μ k ≤ μ ^ ((1 : ℝ) / (N : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := scalarRec_lt_of_gt hN hα hμ hη₀ hη₁ k
  exact ⟨h1, h2.le, h3.le⟩

private theorem step_mem_of_nonneg_le {N : ℕ} {α η μ x : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hμ₀ : 0 ≤ μ) (hη₀ : 0 < η) (hη₁ : η < 1 / ((N : ℝ) * α ^ (2 * N - 2)))
    (hxM : μ ^ ((1 : ℝ) / (N : ℝ)) ≤ x) (hxα : x ≤ α) :
    μ ^ ((1 : ℝ) / (N : ℝ)) ≤ x - η * x ^ (N - 1) * (x ^ N - μ) ∧
      x - η * x ^ (N - 1) * (x ^ N - μ) ≤ x := by
  set M := μ ^ ((1 : ℝ) / (N : ℝ))
  have hM₀ : 0 ≤ M := Real.rpow_nonneg hμ₀ _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀ (by omega)
  rcases eq_or_lt_of_le hxM with rfl | hMx
  · simp [hMN]
  · have hx₀ : 0 < x := lt_of_le_of_lt hM₀ hMx
    have hμ_lt : μ < x ^ N := by rw [← hMN]; exact pow_lt_pow_left₀ hMx hM₀ (by omega)
    refine ⟨?_, by nlinarith [mul_pos (mul_pos hη₀ (pow_pos hx₀ (N - 1))) (sub_pos.mpr hμ_lt)]⟩
    have hsub : x ^ N - μ = (x - M) * ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * M ^ j := by
      rw [← hMN]; exact geom_sum_pow_sub x M (by omega : 1 ≤ N)
    have hfac : (x - η * x ^ (N - 1) * (x ^ N - μ)) - M =
        (x - M) * (1 - η * x ^ (N - 1) * ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * M ^ j) := by
      linear_combination -(η * x ^ (N - 1) * hsub)
    have hp : α ^ (N - 1) * α ^ (N - 1) = α ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
    have hsum : x ^ (N - 1) * ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * M ^ j ≤
        (N : ℝ) * α ^ (2 * N - 2) := by
      calc
        x ^ (N - 1) * ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * M ^ j
            ≤ α ^ (N - 1) * ((N : ℝ) * α ^ (N - 1)) :=
          mul_le_mul (pow_le_pow_left₀ hx₀.le hxα _)
            (geom_sum_le_of_le hx₀.le hM₀ hxα (le_trans hxM hxα))
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (pow_nonneg hα.le _)
        _ = (N : ℝ) * α ^ (2 * N - 2) := by rw [← hp]; ring
    have hden : 0 < (N : ℝ) * α ^ (2 * N - 2) := by positivity
    have hη_prod : η * (x ^ (N - 1) * ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * M ^ j) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum hη₀.le) ((lt_div_iff₀ hden).mp hη₁)
    linarith [mul_pos (sub_pos.mpr hMx) (show 0 < 1 - η * x ^ (N - 1) *
      ∑ j ∈ Finset.range N, x ^ (N - 1 - j) * M ^ j by linarith)]

/-- Chou et al. (2024) Lemma 2.2 (decaying nonnegative case `0 ≤ μ ≤ α^N`): `d(k)` decreases
monotonically inside `[μ^{1/N}, α]`. -/
theorem scalarRec_mem_Icc_of_nonneg_le {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hμ₀ : 0 ≤ μ) (hμ : μ ≤ α ^ N) (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((N : ℝ) * α ^ (2 * N - 2))) (k : ℕ) :
    μ ^ ((1 : ℝ) / (N : ℝ)) ≤ scalarRec N α η μ k ∧
      scalarRec N α η μ (k + 1) ≤ scalarRec N α η μ k ∧
      scalarRec N α η μ k ≤ α := by
  have hMα : μ ^ ((1 : ℝ) / (N : ℝ)) ≤ α := by
    by_contra hlt; push Not at hlt
    have : α ^ N < (μ ^ ((1 : ℝ) / (N : ℝ))) ^ N := pow_lt_pow_left₀ hlt hα.le (by omega)
    rw [rpow_one_div_pow_nat hμ₀ (by omega)] at this; linarith
  induction k with
  | zero =>
      simp only [scalarRec_zero, scalarRec_succ]
      exact ⟨hMα, (step_mem_of_nonneg_le hN hα hμ₀ hη₀ hη₁ hMα le_rfl).2, le_rfl⟩
  | succ k ih =>
      obtain ⟨hkM, hkdec, hkα⟩ := ih
      have hk1M : μ ^ ((1 : ℝ) / (N : ℝ)) ≤ scalarRec N α η μ (k + 1) := by
        simpa [scalarRec_succ] using (step_mem_of_nonneg_le hN hα hμ₀ hη₀ hη₁ hkM hkα).1
      exact ⟨hk1M, (step_mem_of_nonneg_le hN hα hμ₀ hη₀ hη₁ hk1M (le_trans hkdec hkα)).2,
        le_trans hkdec hkα⟩

/-- Sharp `μ = 0` invariant-interval bound under `0 < η < 1 / α^{2N - 2}` (`main.tex:549`). -/
theorem scalarRec_mem_Ioc_of_zero {N : ℕ} {α η : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hη₀ : 0 < η) (hη₁ : η < 1 / α ^ (2 * N - 2)) (k : ℕ) :
    0 < scalarRec N α η 0 k ∧ scalarRec N α η 0 (k + 1) < scalarRec N α η 0 k ∧
      scalarRec N α η 0 k ≤ α := by
  have hstep : ∀ x : ℝ, 0 < x → x ≤ α →
      0 < x - η * x ^ (N - 1) * (x ^ N - 0) ∧ x - η * x ^ (N - 1) * (x ^ N - 0) < x := by
    intro x hx₀ hxα
    have hp : x ^ (N - 1) * x ^ N = x * x ^ (2 * N - 2) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have h1 : x - η * x ^ (N - 1) * (x ^ N - 0) = x * (1 - η * x ^ (2 * N - 2)) := by
      linear_combination -(η * hp)
    have hηx : η * x ^ (2 * N - 2) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hxα _) hη₀.le)
        ((lt_div_iff₀ (pow_pos hα _)).mp hη₁)
    refine ⟨by rw [h1]; exact mul_pos hx₀ (by linarith), ?_⟩
    have : 0 < η * x ^ (N - 1) * x ^ N := by positivity
    linarith
  induction k with
  | zero => simp only [scalarRec_zero, scalarRec_succ]; exact ⟨hα, (hstep α hα le_rfl).2, le_rfl⟩
  | succ k ih =>
      obtain ⟨hk₀, hkdec, hkα⟩ := ih
      have hk1₀ : 0 < scalarRec N α η 0 (k + 1) := by
        simpa [scalarRec_succ] using (hstep _ hk₀ hkα).1
      exact ⟨hk1₀, (hstep _ hk1₀ (le_trans hkdec.le hkα)).2, le_trans hkdec.le hkα⟩

/-- Chou et al. (2024) Lemma 2.2 (negative case `μ < 0`): `d(k)` decreases strictly inside
`(0, α]`. -/
theorem scalarRec_mem_Ioc_of_neg {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hμ : μ < 0)
    (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) * (max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    (k : ℕ) :
    0 < scalarRec N α η μ k ∧ scalarRec N α η μ (k + 1) < scalarRec N α η μ k ∧
      scalarRec N α η μ k ≤ α := by
  set r := |μ| ^ ((1 : ℝ) / (N : ℝ))
  set M := max α r
  have hr₀ : 0 < r := Real.rpow_pos_of_pos (abs_pos.mpr hμ.ne) _
  have hrN : r ^ N = |μ| := rpow_one_div_pow_nat (abs_nonneg μ) (by omega)
  have hM₀ : 0 < M := lt_of_lt_of_le hα (le_max_left α r)
  have hstep : ∀ x : ℝ, 0 < x → x ≤ α →
      0 < x - η * x ^ (N - 1) * (x ^ N - μ) ∧ x - η * x ^ (N - 1) * (x ^ N - μ) < x := by
    intro x hx₀ hxα
    have hμ_abs : -μ = r ^ N := by rw [hrN, abs_of_neg hμ]
    have hp1 : x ^ (N - 1) * x ^ N = x * x ^ (2 * N - 2) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hp2 : x ^ (N - 1) = x * x ^ (N - 2) := by rw [← pow_succ']; congr 1; omega
    have h1 : x - η * x ^ (N - 1) * (x ^ N - μ) =
        x * (1 - η * (x ^ (2 * N - 2) + x ^ (N - 2) * r ^ N)) := by
      linear_combination -(η * hp1) - η * r ^ N * hp2 - η * x ^ (N - 1) * hμ_abs
    have hb2 : x ^ (N - 2) * r ^ N ≤ M ^ (2 * N - 2) := by
      calc
        x ^ (N - 2) * r ^ N ≤ M ^ (N - 2) * M ^ N :=
          mul_le_mul (pow_le_pow_left₀ hx₀.le (le_trans hxα (le_max_left α r)) _)
            (pow_le_pow_left₀ hr₀.le (le_max_right α r) _)
            (pow_nonneg hr₀.le _) (pow_nonneg hM₀.le _)
        _ = M ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
    have hN_ge2 : (2 : ℝ) ≤ 3 * (N : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hbound : x ^ (2 * N - 2) + x ^ (N - 2) * r ^ N ≤ (3 * (N : ℝ) - 2) * M ^ (2 * N - 2) := by
      have hb1 := pow_le_pow_left₀ hx₀.le (le_trans hxα (le_max_left α r)) (2 * N - 2)
      nlinarith [pow_nonneg hM₀.le (2 * N - 2)]
    have hden : 0 < (3 * (N : ℝ) - 2) * M ^ (2 * N - 2) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : (0 : ℝ) < 3 * (N : ℝ) - 2 := by linarith
      positivity
    have hη_prod : η * (x ^ (2 * N - 2) + x ^ (N - 2) * r ^ N) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound hη₀.le) ((lt_div_iff₀ hden).mp hη₁)
    refine ⟨by rw [h1]; exact mul_pos hx₀ (by linarith), ?_⟩
    have : 0 < η * x ^ (N - 1) * (x ^ N - μ) := by
      have : 0 < x ^ N - μ := by have := pow_pos hx₀ N; linarith
      positivity
    linarith
  induction k with
  | zero => simp only [scalarRec_zero, scalarRec_succ]; exact ⟨hα, (hstep α hα le_rfl).2, le_rfl⟩
  | succ k ih =>
      obtain ⟨hk₀, hkdec, hkα⟩ := ih
      have hk1₀ : 0 < scalarRec N α η μ (k + 1) := by
        simpa [scalarRec_succ] using (hstep _ hk₀ hkα).1
      exact ⟨hk1₀, (hstep _ hk1₀ (le_trans hkdec.le hkα)).2, le_trans hkdec.le hkα⟩

/-! ### 3. Step-Size Conditions and Asymptotic Convergence (`Tendsto`) -/

/-- Step-size condition of `main.tex` eq. (29) (`eq:cond:stepsize`). -/
def chouStepCond (N : ℕ) (α η μ : ℝ) : Prop :=
  0 < η ∧
    if 0 ≤ μ then
      η < 1 / (2 * (N : ℝ) * (max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2))
    else
      η < 1 / ((3 * (N : ℝ) - 2) * (max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2))

/-- Regime-specific step-size condition sufficient for Lemma 2.2 across all `μ ∈ ℝ`. -/
def regimeStepCond (N : ℕ) (α η μ : ℝ) : Prop :=
  0 < η ∧
    if 0 < μ then
      η < 1 / ((N : ℝ) * (max α (μ ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2))
    else if μ = 0 then
      η < 1 / α ^ (2 * N - 2)
    else
      η < 1 / ((3 * (N : ℝ) - 2) * (max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2))

theorem chouStepCond_imp_regimeStepCond {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (h : chouStepCond N α η μ) : regimeStepCond N α η μ := by
  refine ⟨h.1, ?_⟩
  rcases h with ⟨_, hη⟩
  by_cases hμ_pos : 0 < μ
  · rw [ite_eq_left hμ_pos.le] at hη
    rw [ite_eq_left hμ_pos]
    rw [abs_of_pos hμ_pos] at hη
    have hM : 0 < (max α (μ ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) := by
      have : 0 < max α (μ ^ ((1 : ℝ) / (N : ℝ))) := lt_of_lt_of_le hα (le_max_left _ _)
      positivity
    refine lt_of_lt_of_le hη ?_; gcongr; linarith [show (0 : ℝ) < (N : ℝ) by positivity]
  · rw [ite_eq_right hμ_pos]
    by_cases hμ_zero : μ = 0
    · subst hμ_zero; rw [ite_eq_left le_rfl] at hη; rw [ite_eq_left rfl]
      simp only [abs_zero, Real.zero_rpow (by positivity : (1 : ℝ) / (N : ℝ) ≠ 0),
        max_eq_left hα.le] at hη
      have hαpow : 0 < α ^ (2 * N - 2) := pow_pos hα _
      have hN2 : (1 : ℝ) ≤ 2 * (N : ℝ) := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      refine lt_of_lt_of_le hη ?_; gcongr; nlinarith
    · have hμ_neg : μ < 0 := lt_of_le_of_ne (not_lt.mp hμ_pos) hμ_zero
      rw [ite_eq_right (not_le.mpr hμ_neg)] at hη; rw [ite_eq_right hμ_zero]; exact hη

private theorem limit_fixed_point_eq {N : ℕ} {α η μ L : ℝ} (hη₀ : 0 < η)
    (hL : Tendsto (scalarRec N α η μ) atTop (nhds L)) : L ^ (N - 1) * (L ^ N - μ) = 0 := by
  have hL1 : Tendsto (fun k ↦ scalarRec N α η μ (k + 1)) atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL
  have hrhs := hL.sub (((hL.pow (N - 1)).const_mul η).mul ((hL.pow N).sub_const μ))
  have hfix : η * (L ^ (N - 1) * (L ^ N - μ)) = 0 := by linarith [tendsto_nhds_unique hL1 hrhs]
  exact (mul_eq_zero.mp hfix).resolve_left hη₀.ne'

private theorem eq_rpow_of_pow_eq {L μ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 ≤ L)
    (hLN : L ^ N = μ) : L = μ ^ ((1 : ℝ) / (N : ℝ)) := by
  rw [← hLN, ← Real.rpow_natCast, ← Real.rpow_mul hL, mul_one_div_cancel (by positivity),
    Real.rpow_one]

/-- Convergence of the scalar DMF recurrence (`N ≥ 2`, `α > 0`): `d(k) → max(μ, 0)^{1/N}` as
`k → ∞`. -/
theorem tendsto_scalarRec_of_regimeStepCond {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hη : regimeStepCond N α η μ) :
    Tendsto (scalarRec N α η μ) atTop (nhds ((max μ 0) ^ ((1 : ℝ) / (N : ℝ)))) := by
  obtain ⟨hη₀, hη_bound⟩ := hη
  by_cases hgt : α ^ N < μ
  · have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hgt
    rw [ite_eq_left hμ₀] at hη_bound
    have hαM : α ≤ μ ^ ((1 : ℝ) / (N : ℝ)) := by
      by_contra hlt; push Not at hlt
      have : (μ ^ ((1 : ℝ) / (N : ℝ))) ^ N < α ^ N :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hμ₀.le _) (by omega)
      rw [rpow_one_div_pow_nat hμ₀.le (by omega)] at this; linarith
    rw [max_eq_right hαM, rpow_one_div_pow_two_sub hμ₀.le hN] at hη_bound
    have hinv := scalarRec_mem_Icc_of_gt hN hα hgt hη₀ hη_bound
    have hbdd : BddAbove (Set.range (scalarRec N α η μ)) :=
      ⟨μ ^ ((1 : ℝ) / (N : ℝ)), by rintro _ ⟨k, rfl⟩; exact (hinv k).2.2⟩
    set L := ⨆ k, scalarRec N α η μ k
    have hL := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ (hinv k).2.1) hbdd
    have hL_pos : 0 < L := lt_of_lt_of_le hα (le_trans (hinv 0).1 (le_ciSup hbdd 0))
    have hLN : L ^ N = μ := by
      have := (mul_eq_zero.mp (limit_fixed_point_eq hη₀ hL)).resolve_left (pow_pos hL_pos _).ne'
      linarith
    rw [max_eq_left hμ₀.le, ← eq_rpow_of_pow_eq (by omega) hL_pos.le hLN]; exact hL
  · push Not at hgt
    by_cases hμ_pos : 0 < μ
    · rw [ite_eq_left hμ_pos] at hη_bound
      have hMα : μ ^ ((1 : ℝ) / (N : ℝ)) ≤ α := by
        by_contra hlt; push Not at hlt
        have : α ^ N < (μ ^ ((1 : ℝ) / (N : ℝ))) ^ N := pow_lt_pow_left₀ hlt hα.le (by omega)
        rw [rpow_one_div_pow_nat hμ_pos.le (by omega)] at this; linarith
      rw [max_eq_left hMα] at hη_bound
      have hinv := scalarRec_mem_Icc_of_nonneg_le hN hα hμ_pos.le hgt hη₀ hη_bound
      have hbdd : BddBelow (Set.range (scalarRec N α η μ)) :=
        ⟨μ ^ ((1 : ℝ) / (N : ℝ)), by rintro _ ⟨k, rfl⟩; exact (hinv k).1⟩
      set L := ⨅ k, scalarRec N α η μ k
      have hL := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (hinv k).2.1) hbdd
      have hL_pos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hμ_pos _) (le_ciInf fun k ↦
        (hinv k).1)
      have hLN : L ^ N = μ := by
        have := (mul_eq_zero.mp (limit_fixed_point_eq hη₀ hL)).resolve_left (pow_pos hL_pos _).ne'
        linarith
      rw [max_eq_left hμ_pos.le, ← eq_rpow_of_pow_eq (by omega) hL_pos.le hLN]; exact hL
    · push Not at hμ_pos
      rw [ite_eq_right (not_lt_of_ge hμ_pos)] at hη_bound
      rcases eq_or_lt_of_le hμ_pos with rfl | hμ_neg
      · rw [ite_eq_left rfl] at hη_bound
        have hinv := scalarRec_mem_Ioc_of_zero hN hα hη₀ hη_bound
        have hbdd : BddBelow (Set.range (scalarRec N α η 0)) :=
          ⟨0, by rintro _ ⟨k, rfl⟩; exact (hinv k).1.le⟩
        set L := ⨅ k, scalarRec N α η 0 k with hL_def
        have hL := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (hinv k).2.1.le) hbdd
        rw [← hL_def] at hL
        have hfix : L ^ (N - 1) * (L ^ N - (0 : ℝ)) = 0 := limit_fixed_point_eq hη₀ hL
        have hL0 : L = 0 := by
          rcases mul_eq_zero.mp hfix with h1 | h2
          · by_contra h; exact pow_ne_zero _ h h1
          · rw [sub_zero] at h2; by_contra h; exact pow_ne_zero _ h h2
        have hgoal : (max (0 : ℝ) 0) ^ ((1 : ℝ) / (N : ℝ)) = L := by
          rw [max_self, Real.zero_rpow (by positivity), hL0]
        rwa [hgoal]
      · rw [ite_eq_right hμ_neg.ne] at hη_bound
        have hinv := scalarRec_mem_Ioc_of_neg hN hα hμ_neg hη₀ hη_bound
        have hbdd : BddBelow (Set.range (scalarRec N α η μ)) :=
          ⟨0, by rintro _ ⟨k, rfl⟩; exact (hinv k).1.le⟩
        set L := ⨅ k, scalarRec N α η μ k
        have hL := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (hinv k).2.1.le) hbdd
        have hL_ge : 0 ≤ L := le_ciInf fun k ↦ (hinv k).1.le
        have hL0 : L = 0 := by
          rcases mul_eq_zero.mp (limit_fixed_point_eq hη₀ hL) with h1 | h2
          · by_contra h; exact pow_ne_zero _ h h1
          · exfalso; have := pow_nonneg hL_ge N; linarith
        rw [max_eq_right hμ_neg.le, Real.zero_rpow (by positivity), ← hL0]; exact hL

/-- Convergence of the scalar DMF recurrence under `eq:cond:stepsize` (`chouStepCond`). -/
theorem tendsto_scalarRec {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hη : chouStepCond N α η μ) :
    Tendsto (scalarRec N α η μ) atTop (nhds ((max μ 0) ^ ((1 : ℝ) / (N : ℝ)))) :=
  tendsto_scalarRec_of_regimeStepCond hN hα (chouStepCond_imp_regimeStepCond hN hα hη)


end Papers.arxiv_2605_28613
