module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.Defs
public import Papers.arxiv_2606_06916.StationaryFlexibility

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Binomial
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Stationary Absolute Fourier Summability Estimates for Periodic gKdV

Provides the stationary absolute Fourier summability machinery needed for Theorem
`\label{thm:stat-gkdv-flex}` (`gkdv.tex`, L3491–3525):
the auxiliary sums `statAF` and `statZF`, the binomial Taylor expansion of `statAmp` and
`statIncrement`, the pure-increment error coefficient bound `statPureErrorCoeff ≤ 1`, and the
stationary analogues of Lemmas `\label{lem:horrible1}` and `\label{lem:horrible2}`
(`statAF_increment_k_le`, `statAF_increment_le`, `statZF_increment_le`).

## Main declarations

* `Papers.arxiv_2606_06916.statAF`, `Papers.arxiv_2606_06916.statZF`:
  stationary nonzero-sum and zero-sum $j$-fold Fourier product quantities.
* `Papers.arxiv_2606_06916.statAF_increment_k_le`,
  `Papers.arxiv_2606_06916.statAF_increment_le`,
  `Papers.arxiv_2606_06916.statZF_increment_le`:
  stationary $AF$ and $ZF$ bounds for `statIncrement`.

## Source correspondence

* `gkdv.tex` (`arXiv:2606.06916`):
  * Stationary analogue of Section 5.5 (`\label{lem:horrible1}`,
    `\eqref{eq:E-coeff-bound}`) used in Theorem `\label{thm:stat-gkdv-flex}` (L3491–3525).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology TauCeti PeriodicGKdV
open scoped ContDiff ENNReal

namespace Papers.arxiv_2606_06916

/-! ### 1. Stationary Auxiliary Sums (`statAF`, `statZF`) and Finite-Support Helpers -/

/-- Stationary nonzero-sum $j$-fold Fourier product quantity
$\sum_{\xi_1 + \cdots + \xi_j \neq 0} \prod_{i=1}^j |\hat{f}(\xi_i)|
|\xi_1 + \cdots + \xi_j|^{-s}$. -/
def statAF (s : ℝ) (j : ℕ) (f : ℤ → ℂ) : ℝ :=
  ∑' ξ : Fin j → ℤ,
    if (∑ i, ξ i) = 0 then (0 : ℝ)
    else (∏ i, ‖f (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)

/-- Stationary zero-sum $j$-fold Fourier product quantity
$\sum_{\xi_1 + \cdots + \xi_j = 0} \prod_{i=1}^j |\hat{f}(\xi_i)|$. -/
def statZF (j : ℕ) (f : ℤ → ℂ) : ℝ :=
  ∑' ξ : Fin j → ℤ, if (∑ i, ξ i) = 0 then ∏ i, ‖f (ξ i)‖ else (0 : ℝ)

theorem statAF_def (s : ℝ) (j : ℕ) (f : ℤ → ℂ) :
    statAF s j f = ∑' ξ : Fin j → ℤ,
      if (∑ i, ξ i) = 0 then (0 : ℝ) else (∏ i, ‖f (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s) := by
  rfl

theorem statZF_def (j : ℕ) (f : ℤ → ℂ) :
    statZF j f = ∑' ξ : Fin j → ℤ, if (∑ i, ξ i) = 0 then ∏ i, ‖f (ξ i)‖ else (0 : ℝ) := by
  rfl

theorem statAF_nonneg (s : ℝ) (j : ℕ) (f : ℤ → ℂ) : 0 ≤ statAF s j f :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

theorem statZF_nonneg (j : ℕ) (f : ℤ → ℂ) : 0 ≤ statZF j f :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- Any Fourier sequence supported in a finite set gives `IsAbsSummableStationaryProduct`. -/
theorem isAbsSummableStationaryProduct_of_finite_support {k : ℕ} {s : ℝ} {f : ℤ → ℂ}
    {S : Finset ℤ} (hS : ∀ ξ ∉ S, f ξ = 0) :
    IsAbsSummableStationaryProduct k s (fun _ ↦ f) := by
  rw [isAbsSummableStationaryProduct_def]
  refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ : Fin k ↦ S) fun ξ hξ ↦ ?_
  rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
  have h0 : ∏ i : Fin k, ‖f (ξ i)‖ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hS (ξ i₀) hi₀])
  simp [h0]

/-- Symmetric frequency box `[-⌈2 max(R, 0)⌉, ⌈2 max(R, 0)⌉]`. -/
def statFreqBox (R : ℝ) : Finset ℤ := Finset.Icc (-⌈2 * max R 0⌉) ⌈2 * max R 0⌉

theorem statFreqBox_def (R : ℝ) :
    statFreqBox R = Finset.Icc (-⌈2 * max R 0⌉) ⌈2 * max R 0⌉ := by
  rfl

private theorem two_mul_lt_abs_of_notMem_statFreqBox {R : ℝ} (hR : 0 < R) {ξ : ℤ}
    (hξ : ξ ∉ statFreqBox R) : 2 * R < |(ξ : ℝ)| := by
  simp only [statFreqBox, Finset.mem_Icc, not_and_or, not_le] at hξ
  have hceil : 2 * R ≤ (⌈2 * max R 0⌉ : ℝ) := by rw [max_eq_left hR.le]; exact Int.le_ceil _
  rcases hξ with h | h
  · have h1 : (⌈2 * max R 0⌉ : ℝ) < -(ξ : ℝ) := by exact_mod_cast (by omega : ⌈2 * max R 0⌉ < -ξ)
    linarith [neg_le_abs (ξ : ℝ)]
  · have h1 : (⌈2 * max R 0⌉ : ℝ) < (ξ : ℝ) := by exact_mod_cast h
    linarith [le_abs_self (ξ : ℝ)]

theorem statIncrement_coeff_eq_zero_of_notMem_box (k m N : ℕ) (hm : 1 ≤ m)
    (c : SmoothPeriodicFun) {ζ : ℤ}
    (hζ : ζ ∉ statFreqBox (sNu m N + (sMuSqrt N : ℝ))) :
    realFourierCoeff (statIncrement k m N hm c).eval ζ = 0 := by
  by_contra hne
  have h1 := (statIncrement_freq_support k m N hm c hne).2
  have h2 := two_mul_lt_abs_of_notMem_statFreqBox (add_pos (sNu_pos m N) (sMuSqrt_pos N)) hζ
  linarith

private theorem zero_mem_statFreqBox (R : ℝ) : (0 : ℤ) ∈ statFreqBox R := by
  simp only [statFreqBox, Finset.mem_Icc]
  have h : (0 : ℤ) ≤ ⌈2 * max R 0⌉ := Int.ceil_nonneg (by positivity); exact ⟨by omega, h⟩

private theorem lpCutoffMult_eq_zero_of_notMem_statFreqBox {R : ℝ} (hR : 0 < R) {ξ : ℤ}
    (hξ : ξ ∉ statFreqBox R) : lpCutoffMult R ξ = 0 :=
  lpCutoffMult_eq_zero hR (two_mul_lt_abs_of_notMem_statFreqBox hR hξ).le

private theorem fin_prod_tsum_indexed' {α : Type*} {m : ℕ} {g : Fin m → α → ℝ}
    (hg0 : ∀ i a, 0 ≤ g i a) (hg : ∀ i, Summable (g i)) :
    Summable (fun v : Fin m → α ↦ ∏ i : Fin m, g i (v i)) ∧
      ∑' v : Fin m → α, ∏ i : Fin m, g i (v i) = ∏ i : Fin m, ∑' a : α, g i a := by
  induction m with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ m ih =>
    rcases ih (g := fun i ↦ g i.succ) (fun i a ↦ hg0 i.succ a) (fun i ↦ hg i.succ) with ⟨hs_m, ht_m⟩
    let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun v ↦ (v 0, fun i ↦ v i.succ),
        fun ⟨_, _⟩ ↦ by ext <;> simp, fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp⟩
    have hmul := (hg 0).mul_of_nonneg hs_m (hg0 0)
      (fun v ↦ Finset.prod_nonneg fun i _ ↦ hg0 i.succ (v i))
    have heq : ∀ p : α × (Fin m → α),
        ∏ i : Fin (m + 1), g i (e p i) = g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i) := fun p ↦ by
      rw [Fin.prod_univ_succ]; simp [e]
    refine ⟨e.summable_iff.1 (hmul.congr fun p ↦ (heq p).symm), ?_⟩
    rw [← e.tsum_eq, tsum_congr heq, hmul.tsum_prod' (fun a ↦ hs_m.mul_left (g 0 a))]
    simp_rw [tsum_mul_left]; rw [tsum_mul_right, ht_m, Fin.prod_univ_succ]

private theorem fin_prod_tsum_nonneg' {α : Type*} {m : ℕ} {g : α → ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hg : Summable g) :
    Summable (fun v : Fin m → α ↦ ∏ i : Fin m, g (v i)) ∧
      ∑' v : Fin m → α, ∏ i : Fin m, g (v i) = (∑' a : α, g a) ^ m := by
  simpa [Finset.prod_const] using fin_prod_tsum_indexed' (g := fun _ : Fin m ↦ g)
    (fun _ ↦ hg0) (fun _ ↦ hg)

private theorem abs_ringChoose_le_one' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    |Ring.choose r n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : Ring.choose r (n + 1) = Ring.choose r n * ((r - (n : ℝ)) / ((n : ℝ) + 1)) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
        descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, nsmul_eq_mul, pow_one, pow_zero, mul_one,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hfac, hn1]
    rw [hrec, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact (mul_le_mul ih (div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity))
      (by positivity) zero_le_one).trans_eq (mul_one 1)

private theorem realFourierCoeff_spPow_all (f : SmoothPeriodicFun) (n : ℕ) (ζ : ℤ) :
    realFourierCoeff (spPow f n).eval ζ =
      ∑' ξ : {ξ : Fin n → ℤ // ∑ i, ξ i = ζ}, ∏ i, realFourierCoeff f.eval (ξ.1 i) := by
  have hf := summable_norm_coeff f
  induction n generalizing ζ with
  | zero =>
    rw [show (spPow f 0).eval = fun _ ↦ (1 : ℝ) from funext fun x ↦ by simp [spPow_eval],
      realFourierCoeff_const]
    by_cases hζ : ζ = 0
    · subst hζ
      have : Unique {ξ : Fin 0 → ℤ // ∑ i, ξ i = (0 : ℤ)} :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
      rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), tsum_fintype]; simp
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hζ)]
      have : IsEmpty {ξ : Fin 0 → ℤ // ∑ i, ξ i = ζ} :=
        ⟨fun ⟨_, h⟩ ↦ hζ (by simpa using h.symm)⟩
      exact tsum_empty.symm
  | succ r ihr =>
    rw [show (spPow f (r + 1)).eval = fun x ↦ f.eval x * (spPow f r).eval x from
      funext fun x ↦ by simp [spPow_eval, _root_.pow_succ'], realFourierCoeff_mul, fourierConv_def]
    simp_rw [ihr]
    have hps : ∀ m : ℕ, Summable fun ξ : Fin m → ℤ ↦ ∏ i, ‖realFourierCoeff f.eval (ξ i)‖ :=
      fun m ↦ (fin_prod_tsum_nonneg' (fun _ ↦ norm_nonneg _) hf).1
    have hfib_sum : ∀ α : ℤ, Summable fun ξ : {ξ : Fin r → ℤ // ∑ i, ξ i = α} ↦
        ∏ i, realFourierCoeff f.eval (ξ.1 i) := fun α ↦
      Summable.of_norm (((hps r).subtype _).congr fun ξ ↦ by simp [norm_prod])
    simp_rw [← (hfib_sum _).tsum_mul_left]
    let e : (Σ α : ℤ, {ξ : Fin r → ℤ // ∑ i, ξ i = α}) ≃
        {ξ : Fin (r + 1) → ℤ // ∑ i, ξ i = ζ} :=
      ⟨fun p ↦ ⟨Fin.cons (ζ - p.1) p.2.1, by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp [p.2.2]⟩,
        fun ξ ↦ ⟨∑ i : Fin r, ξ.1 i.succ, ⟨fun i ↦ ξ.1 i.succ, rfl⟩⟩,
        fun ⟨_, ⟨_, hv⟩⟩ ↦ by cases hv; ext <;> simp,
        fun ⟨_, hv⟩ ↦ Subtype.ext (funext fun i ↦ Fin.cases (by
          simp only [Fin.cons_zero]; rw [Fin.sum_univ_succ] at hv; linarith) (fun _ ↦ by simp) i)⟩
    have htot : Summable fun ξ : {ξ : Fin (r + 1) → ℤ // ∑ i, ξ i = ζ} ↦
        ∏ i, realFourierCoeff f.eval (ξ.1 i) :=
      Summable.of_norm (((hps (r + 1)).subtype _).congr fun ξ ↦ by simp [norm_prod])
    have hsig : Summable fun p : (Σ α : ℤ, {ξ : Fin r → ℤ // ∑ i, ξ i = α}) ↦
        realFourierCoeff f.eval (ζ - p.1) * ∏ i, realFourierCoeff f.eval (p.2.1 i) :=
      (e.summable_iff.2 htot).congr fun p ↦ by simp [e, Fin.prod_univ_succ]
    rw [← hsig.tsum_sigma' fun α ↦ (hfib_sum α).mul_left (realFourierCoeff f.eval (ζ - α)),
      ← e.tsum_eq (fun ξ : {ξ : Fin (r + 1) → ℤ // ∑ i, ξ i = ζ} ↦
        ∏ i, realFourierCoeff f.eval (ξ.1 i))]
    exact tsum_congr fun p ↦ by simp [e, Fin.prod_univ_succ]

/-! ### 2. Binomial Expansion of `statAmp` and `statIncrement`, and `K_{q+1} ≤ 1` -/

private def statATerm (N : ℕ) (E : SmoothPeriodicFun) (n : ℕ) (m₀ : ℤ) : ℝ :=
  lpCutoffMult (sMuSqrt N : ℝ) m₀ *
    if n = 0 then (if m₀ = 0 then 1 else 0) else ‖realFourierCoeff (spPow E n).eval m₀‖

private def statRhoTerm (k m N : ℕ) (ξ : ℤ) : ℝ :=
  lpCutoffMult (sNu m N) ((sMu N : ℤ) * ξ) *
    (sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1)) *
      slabProfileHat k (sLam m N ^ (sDelta m - 1) * (ξ : ℝ)))

private theorem statATerm_nonneg (N : ℕ) (E : SmoothPeriodicFun) (n : ℕ) (m₀ : ℤ) :
    0 ≤ statATerm N E n m₀ := by
  unfold statATerm; exact mul_nonneg (lpCutoffMult_nonneg _ _) (by split_ifs <;> positivity)

private theorem statRhoTerm_nonneg (k m N : ℕ) (ξ : ℤ) : 0 ≤ statRhoTerm k m N ξ :=
  mul_nonneg (lpCutoffMult_nonneg _ _)
    (mul_nonneg (Real.rpow_nonneg (sLam_pos m N).le _) (slabProfileHat_nonneg k _))

private theorem prod_statATerm_nonneg {j : ℕ} (N : ℕ) (E : SmoothPeriodicFun)
    (n : Fin j → ℕ) (m₀ : Fin j → ℤ) : 0 ≤ ∏ i : Fin j, statATerm N E (n i) (m₀ i) :=
  Finset.prod_nonneg fun _ _ ↦ statATerm_nonneg _ _ _ _

private theorem prod_statRhoTerm_nonneg {j : ℕ} (k m N : ℕ) (ξ : Fin j → ℤ) :
    0 ≤ ∏ i : Fin j, statRhoTerm k m N (ξ i) :=
  Finset.prod_nonneg fun _ _ ↦ statRhoTerm_nonneg _ _ _ _

private theorem statATerm_eq_zero_of_notMem (N : ℕ) (E : SmoothPeriodicFun) (n : ℕ) {m₀ : ℤ}
    (hm : m₀ ∉ statFreqBox (sMuSqrt N : ℝ)) : statATerm N E n m₀ = 0 := by
  unfold statATerm; rw [lpCutoffMult_eq_zero_of_notMem_statFreqBox (sMuSqrt_pos N) hm, zero_mul]

private theorem statATerm_eq_zero_of_ge (N : ℕ) (E : SmoothPeriodicFun) (n : ℕ) {m₀ : ℤ}
    (hm : 2 * (sMuSqrt N : ℝ) ≤ |(m₀ : ℝ)|) : statATerm N E n m₀ = 0 := by
  unfold statATerm; rw [lpCutoffMult_eq_zero (sMuSqrt_pos N) hm, zero_mul]

private theorem lpCutoffMult_sNu_mul_eq_zero (m N : ℕ) {ξ : ℤ}
    (hξ : ξ ∉ statFreqBox (sNu m N)) : lpCutoffMult (sNu m N) ((sMu N : ℤ) * ξ) = 0 := by
  refine lpCutoffMult_eq_zero (sNu_pos m N) ?_
  have hle := (two_mul_lt_abs_of_notMem_statFreqBox (sNu_pos m N) hξ).le
  have hmu1 : (1 : ℝ) ≤ (sMu N : ℝ) := by exact_mod_cast one_le_sMu N
  calc 2 * sNu m N ≤ |(ξ : ℝ)| := hle
    _ ≤ (sMu N : ℝ) * |(ξ : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hmu1
    _ = |(((sMu N : ℤ) * ξ : ℤ) : ℝ)| := by
        rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (sMu_pos N)]

private theorem sum_statATerm_le (N : ℕ) (E : SmoothPeriodicFun) (n : ℕ) :
    ∑ m₀ ∈ statFreqBox (sMuSqrt N : ℝ), statATerm N E n m₀ ≤
      wienerNorm 0 (realFourierCoeff E.eval) ^ n := by
  cases n with
  | zero =>
    rw [Finset.sum_eq_single (0 : ℤ) (fun m₀ _ hm ↦ by simp [statATerm, hm])
      (fun h ↦ absurd (zero_mem_statFreqBox _) h)]
    simp [statATerm]
  | succ n =>
    have hmem := summable_norm_coeff (spPow E (n + 1))
    calc ∑ m₀ ∈ statFreqBox (sMuSqrt N : ℝ), statATerm N E (n + 1) m₀
        ≤ ∑ m₀ ∈ statFreqBox (sMuSqrt N : ℝ), ‖realFourierCoeff (spPow E (n + 1)).eval m₀‖ :=
          Finset.sum_le_sum fun m₀ _ ↦ by
            simp only [statATerm, Nat.succ_ne_zero, ↓reduceIte]
            exact mul_le_of_le_one_left (norm_nonneg _) (lpCutoffMult_le_one _ _)
      _ ≤ ∑' m₀ : ℤ, ‖realFourierCoeff (spPow E (n + 1)).eval m₀‖ :=
          hmem.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      _ = wienerNorm 0 (realFourierCoeff (spPow E (n + 1)).eval) := (wienerNorm_zero_eq _).symm
      _ ≤ wienerNorm 0 (realFourierCoeff E.eval) ^ (n + 1) := wienerNorm_zero_pow_le E (n + 1)

private theorem sum_prod_statATerm_le {j : ℕ} (N : ℕ) (E : SmoothPeriodicFun) (n : Fin j → ℕ) :
    ∑ m₀ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sMuSqrt N : ℝ)),
      ∏ i : Fin j, statATerm N E (n i) (m₀ i) ≤
        wienerNorm 0 (realFourierCoeff E.eval) ^ (∑ i, n i) := by
  rw [Finset.sum_prod_piFinset, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ statATerm_nonneg _ _ _ _)
    fun i _ ↦ sum_statATerm_le N E (n i)

private def statPureErrorCoeff (k m N : ℕ) : ℝ :=
  ∑ ξ ∈ Fintype.piFinset (fun _ : Fin k ↦ statFreqBox (sNu m N)),
    if (∑ i, ξ i) = 0 then ∏ i : Fin k, statRhoTerm k m N (ξ i) else 0

private theorem statPureErrorCoeff_le_one {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (N : ℕ) :
    statPureErrorCoeff k m N ≤ 1 := by
  set ρ := intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N) (one_le_sMu N)
  have hmu_ne : ((sMu N : ℕ) : ℤ) ≠ 0 := by have := one_le_sMu N; omega
  have hlam_pos : 0 < sLam m N := sLam_pos m N
  have hρ_nn : ∀ ζ : ℤ, (realFourierCoeff ρ.eval ζ).im = 0 ∧ 0 ≤ (realFourierCoeff ρ.eval ζ).re :=
    fun ζ ↦ realFourierCoeff_intermittentSlab_nonneg k (sMu_le_sLam hm N) (one_le_sMu N) ζ
  have hρ_ofReal : ∀ ζ : ℤ, realFourierCoeff ρ.eval ζ = ((realFourierCoeff ρ.eval ζ).re : ℂ) :=
    fun ζ ↦ Complex.ext rfl (by simp [(hρ_nn ζ).1])
  have hcoeff_mul : ∀ ξ : ℤ,
      statRhoTerm k m N ξ ≤ (realFourierCoeff ρ.eval ((sMu N : ℤ) * ξ)).re := fun ξ ↦ by
    have hre : (realFourierCoeff ρ.eval ((sMu N : ℤ) * ξ)).re =
        sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1)) *
          slabProfileHat k (sLam m N ^ (sDelta m - 1) * (ξ : ℝ)) := by
      rw [realFourierCoeff_intermittentSlab_mul k (sMu_le_sLam hm N) (one_le_sMu N) ξ,
        Complex.ofReal_re, sLam_div_sMu m N, ← Real.rpow_mul hlam_pos.le,
        Real.rpow_sub hlam_pos, sLam_rpow_sDelta m N, Real.rpow_one,
        show (ξ : ℝ) * (sMu N : ℝ) / sLam m N = (sMu N : ℝ) / sLam m N * (ξ : ℝ) by ring]
    rw [statRhoTerm, ← hre]; exact mul_le_of_le_one_left (hρ_nn _).2 (lpCutoffMult_le_one _ _)
  have hρ_sum : Summable fun ξ : Fin k → ℤ ↦ ∏ i : Fin k, (realFourierCoeff ρ.eval (ξ i)).re :=
    (fin_prod_tsum_nonneg' (fun ζ ↦ (hρ_nn ζ).2) ((summable_norm_coeff ρ).congr fun ζ ↦ by
      rw [hρ_ofReal ζ, Complex.norm_real, Real.norm_of_nonneg (hρ_nn ζ).2]; simp)).1
  have hconv := realFourierCoeff_spPow_all ρ k 0
  rw [realFourierCoeff_zero_freq,
    show (spPow ρ k).eval = fun x ↦ (ρ.eval x) ^ k from funext (spPow_eval ρ k),
    intermittentSlab_pow_integral_one hk (sMu_le_sLam hm N) (one_le_sMu N),
    Complex.ofReal_one] at hconv
  have hre_one : (∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = 0},
      ∏ i : Fin k, (realFourierCoeff ρ.eval (ξ.1 i)).re) = 1 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_tsum]
    exact (tsum_congr fun ξ ↦ by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ (hρ_ofReal _).symm).trans
      hconv.symm
  let S := Fintype.piFinset fun _ : Fin k ↦ statFreqBox (sNu m N)
  let φ : (Fin k → ℤ) → (Fin k → ℤ) := fun ξ i ↦ (sMu N : ℤ) * ξ i
  have hφ_inj : Function.Injective φ := fun _ _ hab ↦ funext fun i ↦
    mul_left_cancel₀ hmu_ne (congrFun hab i)
  have hind_sum : Summable (Set.indicator {ζ : Fin k → ℤ | ∑ i, ζ i = 0}
      (fun ζ ↦ ∏ i : Fin k, (realFourierCoeff ρ.eval (ζ i)).re)) :=
    summable_subtype_iff_indicator.1 (hρ_sum.subtype _)
  calc statPureErrorCoeff k m N
      ≤ ∑ ξ ∈ S, Set.indicator {ζ : Fin k → ℤ | ∑ i, ζ i = 0}
          (fun ζ ↦ ∏ i : Fin k, (realFourierCoeff ρ.eval (ζ i)).re) (φ ξ) :=
        Finset.sum_le_sum fun ξ _ ↦ by
          by_cases h0 : ∑ i, ξ i = 0
          · have hφ0 : ∑ i, φ ξ i = 0 := by dsimp [φ]; rw [← Finset.mul_sum, h0, mul_zero]
            simp only [h0, ↓reduceIte,
              Set.indicator_of_mem (show φ ξ ∈ {ζ | ∑ i, ζ i = 0} from hφ0)]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ statRhoTerm_nonneg _ _ _ _)
              fun i _ ↦ hcoeff_mul (ξ i)
          · simp only [h0, ↓reduceIte]
            exact Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hρ_nn _).2) _
    _ = ∑ ζ ∈ S.image φ, Set.indicator {ζ : Fin k → ℤ | ∑ i, ζ i = 0}
          (fun ζ ↦ ∏ i : Fin k, (realFourierCoeff ρ.eval (ζ i)).re) ζ :=
        (Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h).symm
    _ ≤ ∑' ζ : Fin k → ℤ, Set.indicator {ζ : Fin k → ℤ | ∑ i, ζ i = 0}
          (fun ζ ↦ ∏ i : Fin k, (realFourierCoeff ρ.eval (ζ i)).re) ζ :=
        hind_sum.sum_le_tsum _ fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hρ_nn _).2) _
    _ = 1 := by rw [← tsum_subtype {ζ : Fin k → ℤ | ∑ i, ζ i = 0}]; exact hre_one

private theorem statAmp_eval_hasSum (k : ℕ) {b A : ℝ} {E : SmoothPeriodicFun}
    (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x)
    (hA_lt : wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval) < A) (x : UnitCircle) :
    HasSum (fun n : ℕ ↦ Ring.choose ((1 : ℝ) / (k : ℝ)) n *
        A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) * (-1) ^ n * ((spSmul b⁻¹ E).eval x) ^ n)
      ((statAmp k b A E hpos).eval x) := by
  let E' := spSmul b⁻¹ E
  have hA_pos : 0 < A := lt_of_le_of_lt (wienerNorm_nonneg 0 _) hA_lt
  let y : ℝ := -E'.eval x / A
  have hy_lt : |y| < 1 := by
    dsimp only [y]; rw [abs_div, abs_neg, abs_of_pos hA_pos, div_lt_one hA_pos]
    exact (abs_eval_le_wienerNorm_zero E' x).trans_lt hA_lt
  have hmem : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hy_lt
  have hser := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 : ℝ) / (k : ℝ))).hasSum hmem
  simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hser
  have hmul := hser.mul_left (A ^ ((1 : ℝ) / (k : ℝ)))
  have hlhs : A ^ ((1 : ℝ) / (k : ℝ)) * (1 + y) ^ ((1 : ℝ) / (k : ℝ)) =
      (statAmp k b A E hpos).eval x := by
    rw [← Real.mul_rpow hA_pos.le (by linarith [(abs_lt.1 hy_lt).1])]
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [SmoothPeriodicFun.eval_coe, statAmp_liftFun, one_div]
      congr 1; dsimp only [y, E']; rw [spSmul_eval, SmoothPeriodicFun.eval_coe]
      field_simp [hA_pos.ne']; ring
  rw [hlhs] at hmul
  refine hmul.congr_fun fun n ↦ ?_; dsimp only [y, E']
  rw [show -((spSmul b⁻¹ E).eval x) = (-1) * (spSmul b⁻¹ E).eval x by ring,
    div_pow, mul_pow, Real.rpow_sub hA_pos, Real.rpow_natCast]; ring

private theorem realFourierCoeff_statAmp_hasSum {k : ℕ} (hk : 1 ≤ k) {b A : ℝ}
    {E : SmoothPeriodicFun} (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x)
    (hA_lt : wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval) < A) (m₀ : ℤ) :
    HasSum (fun n : ℕ ↦ ((Ring.choose ((1 : ℝ) / (k : ℝ)) n *
        A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) * (-1) ^ n : ℝ) : ℂ) *
        realFourierCoeff (spPow (spSmul b⁻¹ E) n).eval m₀)
      (realFourierCoeff (statAmp k b A E hpos).eval m₀) := by
  let E' := spSmul b⁻¹ E
  have hA_pos : 0 < A := lt_of_le_of_lt (wienerNorm_nonneg 0 _) hA_lt
  have hr1 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  let c : ℕ → ℝ := fun n ↦
    Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) * (-1) ^ n
  let F : ℕ → UnitCircle → ℂ := fun n x ↦ fourier (-m₀) x • ((c n * (E'.eval x) ^ n : ℝ) : ℂ)
  have hF_int : ∀ n : ℕ, Integrable (F n) circleMeasure := fun n ↦
    ((fourier (-m₀)).continuous.smul (Complex.continuous_ofReal.comp
      (continuous_const.mul (E'.continuous_eval.pow n)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hF_dom : Summable fun n : ℕ ↦ ∫ x : UnitCircle, ‖F n x‖ ∂circleMeasure := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg (wienerNorm_nonneg 0 _) hA_pos.le)
        ((div_lt_one hA_pos).2 hA_lt)).mul_left (A ^ ((1 : ℝ) / (k : ℝ))))
    have hpt : ∀ x : UnitCircle, ‖F n x‖ ≤
        A ^ ((1 : ℝ) / (k : ℝ)) * (wienerNorm 0 (realFourierCoeff E'.eval) / A) ^ n := fun x ↦ by
      dsimp only [F, c]
      rw [smul_eq_mul, norm_mul, show ‖fourier (-m₀) x‖ = 1 by simp [fourier_apply], one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, mul_one, abs_of_pos (Real.rpow_pos_of_pos hA_pos _), abs_pow,
        Real.rpow_sub hA_pos, Real.rpow_natCast, div_pow]
      have hch := abs_ringChoose_le_one' (by positivity) hr1 n
      have hEx : |E'.eval x| ^ n ≤ wienerNorm 0 (realFourierCoeff E'.eval) ^ n :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_eval_le_wienerNorm_zero E' x) n
      calc _ ≤ 1 * (A ^ ((1 : ℝ) / (k : ℝ)) / A ^ n) *
              wienerNorm 0 (realFourierCoeff E'.eval) ^ n := by gcongr
        _ = _ := by ring
    exact (integral_mono (hF_int n).norm (integrable_const _) hpt).trans_eq <| by
      rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul]
  have hsum_eq : (∑' n : ℕ, ∫ x : UnitCircle, F n x ∂circleMeasure) =
      realFourierCoeff (statAmp k b A E hpos).eval m₀ := by
    rw [integral_tsum_of_summable_integral_norm hF_int hF_dom, realFourierCoeff_apply, fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun x ↦
      (((statAmp_eval_hasSum k hpos hA_lt x).map Complex.ofRealCLM
        Complex.ofRealCLM.continuous).mul_left (fourier (-m₀) x : ℂ)).tsum_eq)
  have hterm : ∀ n : ℕ, ∫ x : UnitCircle, F n x ∂circleMeasure =
      ((c n : ℝ) : ℂ) * realFourierCoeff (spPow E' n).eval m₀ := fun n ↦ by
    dsimp only [F]; rw [realFourierCoeff_apply, fourierCoeff, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, spPow_eval, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [← hsum_eq]
  exact (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_integral_le_integral_norm (F n)) hF_dom)).hasSum.congr_fun fun n ↦
    (hterm n).symm

private theorem statIncrement_coeff_hasSum {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (N : ℕ) {b A : ℝ}
    {E : SmoothPeriodicFun} (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x)
    (hA_lt : wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval) < A) (η : ℤ) :
    HasSum (fun n : ℕ ↦ ∑' ξ : ℤ,
        ((Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) * (-1) ^ n : ℝ) :
          ℂ) *
        ((sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1)) *
          slabProfileHat k (sLam m N ^ (sDelta m - 1) * (ξ : ℝ)) : ℝ) : ℂ) *
        ((lpCutoffMult (sNu m N) ((sMu N : ℤ) * ξ) : ℂ) *
          (lpCutoffMult (sMuSqrt N : ℝ) (η - (sMu N : ℤ) * ξ) : ℂ)) *
        realFourierCoeff (spPow (spSmul b⁻¹ E) n).eval (η - (sMu N : ℤ) * ξ))
      (realFourierCoeff (statIncrement k m N hm (statAmp k b A E hpos)).eval η) := by
  let ρ := intermittentSlab k (sLam m N) (sMu N) (sMu_le_sLam hm N) (one_le_sMu N)
  let c := statAmp k b A E hpos
  have hconv : realFourierCoeff (statIncrement k m N hm c).eval η =
      ∑ m₀ ∈ lpCutoffSupport (sMuSqrt N : ℝ),
        ((lpCutoffMult (sMuSqrt N : ℝ) m₀ : ℂ) * realFourierCoeff c.eval m₀) *
          ((lpCutoffMult (sNu m N) (η - m₀) : ℂ) * realFourierCoeff ρ.eval (η - m₀)) := by
    rw [statIncrement_def, show ((lpProjSmooth (sMuSqrt N : ℝ) c.eval).mul
        (lpProjSmooth (sNu m N) ρ.eval)).eval =
        fun x ↦ (lpProjSmooth (sMuSqrt N : ℝ) c.eval).eval x *
          (lpProjSmooth (sNu m N) ρ.eval).eval x from funext (SmoothPeriodicFun.mul_eval _ _),
      realFourierCoeff_mul, fourierConv_def, ← (Equiv.subLeft η).tsum_eq,
      tsum_eq_sum (s := lpCutoffSupport (sMuSqrt N : ℝ))]
    · exact Finset.sum_congr rfl fun m₀ _ ↦ by
        simp only [Equiv.subLeft_apply, sub_sub_cancel, lpProjSmooth_eval, realFourierCoeff_lpProj]
    · intro m₀ hm₀
      simp only [Equiv.subLeft_apply, sub_sub_cancel, lpProjSmooth_eval, realFourierCoeff_lpProj,
        lpCutoffMult_eq_zero_of_notMem_support hm₀, Complex.ofReal_zero, zero_mul]
  rw [hconv]
  have hsum_m : ∀ m₀ ∈ lpCutoffSupport (sMuSqrt N : ℝ),
      HasSum (fun n : ℕ ↦ (lpCutoffMult (sMuSqrt N : ℝ) m₀ : ℂ) *
          (((Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) *
              (-1) ^ n : ℝ) : ℂ) * realFourierCoeff (spPow (spSmul b⁻¹ E) n).eval m₀) *
          ((lpCutoffMult (sNu m N) (η - m₀) : ℂ) * realFourierCoeff ρ.eval (η - m₀)))
        ((lpCutoffMult (sMuSqrt N : ℝ) m₀ : ℂ) * realFourierCoeff c.eval m₀ *
          ((lpCutoffMult (sNu m N) (η - m₀) : ℂ) * realFourierCoeff ρ.eval (η - m₀))) :=
    fun m₀ _ ↦ ((realFourierCoeff_statAmp_hasSum hk hpos hA_lt m₀).mul_left _).mul_right _
  refine (hasSum_sum hsum_m).congr_fun fun n ↦ ?_
  have hmu_ne : ((sMu N : ℕ) : ℤ) ≠ 0 := by have := one_le_sMu N; omega
  have hlam_pos : 0 < sLam m N := sLam_pos m N
  have hlam_exp : sLam m N ^ (sDelta m - 1) = (sMu N : ℝ) / sLam m N := by
    rw [Real.rpow_sub hlam_pos, sLam_rpow_sDelta m N, Real.rpow_one]
  have hlam_div : (sLam m N / (sMu N : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) =
      sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1)) := by
    rw [sLam_div_sMu m N, ← Real.rpow_mul hlam_pos.le]
  let g : ℤ → ℂ := fun m₀ ↦ (lpCutoffMult (sMuSqrt N : ℝ) m₀ : ℂ) *
      (((Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) *
          (-1) ^ n : ℝ) : ℂ) * realFourierCoeff (spPow (spSmul b⁻¹ E) n).eval m₀) *
      ((lpCutoffMult (sNu m N) (η - m₀) : ℂ) * realFourierCoeff ρ.eval (η - m₀))
  have hfin : ∑ m₀ ∈ lpCutoffSupport (sMuSqrt N : ℝ), g m₀ = ∑' m₀ : ℤ, g m₀ :=
    (tsum_eq_sum fun m₀ hm₀ ↦ by
      dsimp only [g]; rw [lpCutoffMult_eq_zero_of_notMem_support hm₀]; simp).symm
  rw [hfin, ← (Equiv.subLeft η).tsum_eq g,
    ← (mul_right_injective₀ hmu_ne).tsum_eq (f := fun ζ ↦ g (Equiv.subLeft η ζ)) fun ζ hζ ↦ by
      by_contra hnot
      have hndvd : ¬ (((sMu N : ℕ) : ℤ) ∣ ζ) := fun ⟨ξ, hξ⟩ ↦ hnot ⟨ξ, hξ.symm⟩
      apply hζ; dsimp only [g]; rw [Equiv.subLeft_apply, sub_sub_cancel,
        realFourierCoeff_intermittentSlab_eq_zero_of_not_dvd k (sMu_le_sLam hm N)
          (one_le_sMu N) hndvd]; simp]
  refine tsum_congr fun ξ ↦ ?_; dsimp only [g, ρ]
  rw [Equiv.subLeft_apply, sub_sub_cancel,
    realFourierCoeff_intermittentSlab_mul k (sMu_le_sLam hm N) (one_le_sMu N) ξ,
    hlam_div, hlam_exp,
    show (ξ : ℝ) * (sMu N : ℝ) / sLam m N = (sMu N : ℝ) / sLam m N * (ξ : ℝ) by ring]; ring

/-! ### 3. Stationary `lem:horrible1` and `lem:horrible2` (`statAF`, `statZF`) -/

private theorem norm_statIncrement_prod_le {k j m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (N : ℕ)
    {b A : ℝ} {E : SmoothPeriodicFun} (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x)
    (hA_lt : wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval) < A) (η : Fin j → ℤ) :
    let w := statIncrement k m N hm (statAmp k b A E hpos)
    ∏ i : Fin j, ‖realFourierCoeff w.eval (η i)‖ ≤
      ∑' n : Fin j → ℕ,
        (∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
          A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ)) *
          ∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
            (∏ i : Fin j, statATerm N (spSmul b⁻¹ E) (n i) (η i - (sMu N : ℤ) * ξ i)) *
            (∏ i : Fin j, statRhoTerm k m N (ξ i)) := by
  intro w; let E' := spSmul b⁻¹ E
  have hA_pos : 0 < A := lt_of_le_of_lt (wienerNorm_nonneg 0 _) hA_lt
  have hr1 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  let Sξ : Finset ℤ := statFreqBox (sNu m N)
  let B : ℤ → ℕ → ℝ := fun η₀ n ↦
    |Ring.choose ((1 : ℝ) / (k : ℝ)) n| * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) *
      ∑ ξ ∈ Sξ, statATerm N E' n (η₀ - (sMu N : ℤ) * ξ) * statRhoTerm k m N ξ
  have hB_nn : ∀ η₀ n, 0 ≤ B η₀ n := fun _ _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hA_pos.le _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (statATerm_nonneg _ _ _ _)
        (statRhoTerm_nonneg _ _ _ _))
  have hB_sum : ∀ η₀ : ℤ, Summable (B η₀) := fun η₀ ↦ by
    let Mρ : ℝ := ∑ ξ ∈ Sξ, statRhoTerm k m N ξ
    refine Summable.of_nonneg_of_le (hB_nn η₀) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg (wienerNorm_nonneg 0 _) hA_pos.le)
        ((div_lt_one hA_pos).2 hA_lt)).mul_left (A ^ ((1 : ℝ) / (k : ℝ)) * Mρ))
    have ha_le : ∀ m₀ : ℤ, statATerm N E' n m₀ ≤ wienerNorm 0 (realFourierCoeff E'.eval) ^ n :=
      fun m₀ ↦ by
        by_cases hmem : m₀ ∈ statFreqBox (sMuSqrt N : ℝ)
        · exact (Finset.single_le_sum (fun x _ ↦ statATerm_nonneg N E' n x) hmem).trans
            (sum_statATerm_le N E' n)
        · rw [statATerm_eq_zero_of_notMem N E' n hmem]; exact pow_nonneg (wienerNorm_nonneg 0 _) n
    have hsum_le : ∑ ξ ∈ Sξ, statATerm N E' n (η₀ - (sMu N : ℤ) * ξ) * statRhoTerm k m N ξ ≤
        wienerNorm 0 (realFourierCoeff E'.eval) ^ n * Mρ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ξ _ ↦
        mul_le_mul_of_nonneg_right (ha_le _) (statRhoTerm_nonneg k m N ξ)
    have hsum_nn : 0 ≤ ∑ ξ ∈ Sξ, statATerm N E' n (η₀ - (sMu N : ℤ) * ξ) * statRhoTerm k m N ξ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (statATerm_nonneg _ _ _ _) (statRhoTerm_nonneg _ _ _ _)
    dsimp only [B]; rw [Real.rpow_sub hA_pos, Real.rpow_natCast, div_pow]
    have hch := abs_ringChoose_le_one' (by positivity) hr1 n
    calc _ ≤ 1 * (A ^ ((1 : ℝ) / (k : ℝ)) / A ^ n) *
            (wienerNorm 0 (realFourierCoeff E'.eval) ^ n * Mρ) := by gcongr
      _ = _ := by ring
  have hsingle : ∀ η₀ : ℤ, ‖realFourierCoeff w.eval η₀‖ ≤ ∑' n : ℕ, B η₀ n := fun η₀ ↦ by
    have hhs := statIncrement_coeff_hasSum hk hm N hpos hA_lt η₀
    set F : ℕ → ℂ := fun n ↦ ∑' ξ : ℤ,
      ((Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) * (-1) ^ n : ℝ) : ℂ) *
      ((sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1)) *
        slabProfileHat k (sLam m N ^ (sDelta m - 1) * (ξ : ℝ)) : ℝ) : ℂ) *
      ((lpCutoffMult (sNu m N) ((sMu N : ℤ) * ξ) : ℂ) *
        (lpCutoffMult (sMuSqrt N : ℝ) (η₀ - (sMu N : ℤ) * ξ) : ℂ)) *
      realFourierCoeff (spPow E' n).eval (η₀ - (sMu N : ℤ) * ξ)
    have hterm_le : ∀ n : ℕ, ‖F n‖ ≤ B η₀ n := fun n ↦ by
      dsimp only [F]
      rw [tsum_eq_sum (s := Sξ) fun ξ hξ ↦ by rw [lpCutoffMult_sNu_mul_eq_zero m N hξ]; simp]
      refine (norm_sum_le Sξ _).trans ?_; dsimp only [B]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, mul_one, abs_of_pos (Real.rpow_pos_of_pos hA_pos _),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sLam_pos m N).le _)
          (slabProfileHat_nonneg k _)),
        Real.norm_of_nonneg (lpCutoffMult_nonneg _ _),
        Real.norm_of_nonneg (lpCutoffMult_nonneg _ _)]
      have hEn : ‖realFourierCoeff (spPow E' n).eval (η₀ - (sMu N : ℤ) * ξ)‖ ≤
          if n = 0 then (if η₀ - (sMu N : ℤ) * ξ = 0 then 1 else 0)
          else ‖realFourierCoeff (spPow E' n).eval (η₀ - (sMu N : ℤ) * ξ)‖ := by
        cases n with
        | zero =>
          simp only [↓reduceIte]
          rw [show (spPow E' 0).eval = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [spPow_eval],
            realFourierCoeff_const]; split_ifs <;> simp
        | succ _ => simp
      exact (mul_le_mul_of_nonneg_left hEn (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg hA_pos.le _)) (mul_nonneg (Real.rpow_nonneg (sLam_pos m N).le _)
          (slabProfileHat_nonneg k _)))
        (mul_nonneg (lpCutoffMult_nonneg _ _) (lpCutoffMult_nonneg _ _)))).trans_eq (by
        unfold statATerm statRhoTerm; ring)
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hB_sum η₀)
    rw [← hhs.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_le (hB_sum η₀))
  obtain ⟨_, hprod_tsum⟩ := fin_prod_tsum_indexed' (g := fun i : Fin j ↦ B (η i))
    (fun i n ↦ hB_nn (η i) n) (fun i ↦ hB_sum (η i))
  calc ∏ i : Fin j, ‖realFourierCoeff w.eval (η i)‖
      ≤ ∏ i : Fin j, ∑' n : ℕ, B (η i) n :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hsingle (η i)
    _ = ∑' n : Fin j → ℕ, ∏ i : Fin j, B (η i) (n i) := hprod_tsum.symm
    _ = _ := by
        refine tsum_congr fun n ↦ ?_; simp only [B, Finset.prod_mul_distrib]
        have hA_prod : ∏ i : Fin j, A ^ ((1 : ℝ) / (k : ℝ) - (n i : ℝ)) =
            A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ)) := by
          rw [← Real.rpow_sum_of_pos hA_pos]; congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sum]; ring
        rw [hA_prod, ← Finset.sum_prod_piFinset Sξ
          (fun i ξ ↦ statATerm N E' (n i) (η i - (sMu N : ℤ) * ξ) * statRhoTerm k m N ξ)]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib

private theorem statRhoTerm_fiber_le {k j : ℕ} (hj : 1 ≤ j) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ) (Ξ : ℤ),
      ∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
        (if (∑ i, ξ i) = Ξ then ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0) ≤
        C * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) := by
  obtain ⟨C, hCpos, hconv⟩ := slabProfileHat_discrete_conv_le k hj
  refine ⟨C, hCpos, fun {m} hm N Ξ ↦ ?_⟩
  have hlam_pos : 0 < sLam m N := sLam_pos m N
  let h : ℝ := sLam m N ^ (sDelta m - 1); have hh0 : 0 < h := Real.rpow_pos_of_pos hlam_pos _
  have hh1 : h ≤ 1 := by
    dsimp only [h]; rw [Real.rpow_sub hlam_pos, sLam_rpow_sDelta m N, Real.rpow_one]
    exact (div_le_one hlam_pos).2 (sMu_le_sLam hm N)
  let Lfac : ℝ := sLam m N ^ ((1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1))
  have hLfac_nn : 0 ≤ Lfac := Real.rpow_nonneg hlam_pos.le _
  have hsum_ind : Summable (Set.indicator {ξ : Fin j → ℤ | ∑ i, ξ i = Ξ}
      (fun ξ : Fin j → ℤ ↦ Lfac ^ j * ∏ i : Fin j, slabProfileHat k (h * (ξ i : ℝ)))) :=
    summable_subtype_iff_indicator.1
      ((slabProfileHat_discrete_conv_summable k hj hh0 Ξ).mul_left (Lfac ^ j))
  calc _ ≤ ∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
          Set.indicator {ξ : Fin j → ℤ | ∑ i, ξ i = Ξ}
            (fun ξ ↦ Lfac ^ j * ∏ i : Fin j, slabProfileHat k (h * (ξ i : ℝ))) ξ :=
        Finset.sum_le_sum fun ξ _ ↦ by
          by_cases hsum : ∑ i, ξ i = Ξ
          · simp only [hsum, ↓reduceIte,
              Set.indicator_of_mem (show ξ ∈ {ξ | ∑ i, ξ i = Ξ} from hsum)]
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ statRhoTerm_nonneg _ _ _ _) fun _ _ ↦ by
              unfold statRhoTerm
              exact mul_le_of_le_one_left (mul_nonneg hLfac_nn (slabProfileHat_nonneg k _))
                (lpCutoffMult_le_one _ _)).trans_eq (by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
          · simp [hsum]
    _ ≤ ∑' ξ : Fin j → ℤ, Set.indicator {ξ : Fin j → ℤ | ∑ i, ξ i = Ξ}
          (fun ξ ↦ Lfac ^ j * ∏ i : Fin j, slabProfileHat k (h * (ξ i : ℝ))) ξ :=
        hsum_ind.sum_le_tsum _ fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦
          mul_nonneg (pow_nonneg hLfac_nn j)
            (Finset.prod_nonneg fun _ _ ↦ slabProfileHat_nonneg k _)) _
    _ = Lfac ^ j * ∑' ξ : {ξ : Fin j → ℤ // ∑ i, ξ i = Ξ},
          ∏ i : Fin j, slabProfileHat k (h * (ξ.1 i : ℝ)) := by
        rw [← tsum_subtype {ξ : Fin j → ℤ | ∑ i, ξ i = Ξ}, tsum_mul_left]; rfl
    _ ≤ Lfac ^ j * (C * h ^ (-((j - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hconv hh0 hh1 Ξ) (pow_nonneg hLfac_nn j)
    _ = C * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) := by
        dsimp only [Lfac, h]
        rw [← Real.rpow_natCast (sLam m N ^ _), ← Real.rpow_mul hlam_pos.le,
          ← Real.rpow_mul hlam_pos.le, mul_left_comm, ← Real.rpow_add hlam_pos]
        congr 2; rw [Nat.cast_sub hj, Nat.cast_one]; ring

private theorem statRhoTerm_ne_zero_sum_le {k j : ℕ} (hj : 1 ≤ j) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ),
      ∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
        (if (∑ i, ξ i) = 0 then (0 : ℝ)
         else (∏ i : Fin j, statRhoTerm k m N (ξ i)) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) ≤
        C * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) := by
  obtain ⟨C₀, hC₀, hfib⟩ := statRhoTerm_fiber_le (k := k) hj
  let Z : ℝ := ∑' Ξ : ℤ, if Ξ = 0 then (0 : ℝ) else |(Ξ : ℝ)| ^ (-4 : ℝ)
  have hZ_sum := summable_abs_int_rpow_neg (by norm_num : (1 : ℝ) < 4)
  have hZ_pos : 0 < Z := by
    have h1 := hZ_sum.le_tsum (1 : ℤ) (fun _ _ ↦ by split_ifs <;> positivity)
    simp only [one_ne_zero, ↓reduceIte, Int.cast_one, abs_one, Real.one_rpow] at h1
    change (1 : ℝ) ≤ Z at h1; linarith
  refine ⟨C₀ * Z, mul_pos hC₀ hZ_pos, fun {m} hm N ↦ ?_⟩
  let S := Fintype.piFinset fun _ : Fin j ↦ statFreqBox (sNu m N)
  let Img : Finset ℤ := S.image fun ξ ↦ ∑ i, ξ i
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ξ : Fin j → ℤ ↦ ∑ i, ξ i) (t := Img)
    (fun ξ hξ ↦ Finset.mem_image_of_mem _ hξ)]
  have hfib_b : ∀ Ξ ∈ Img,
      (∑ ξ ∈ S with (∑ i, ξ i) = Ξ,
        if (∑ i, ξ i) = 0 then (0 : ℝ)
        else (∏ i : Fin j, statRhoTerm k m N (ξ i)) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) ≤
      (if Ξ = 0 then (0 : ℝ) else |(Ξ : ℝ)| ^ (-4 : ℝ)) *
        (C₀ * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1))) := fun Ξ _ ↦ by
    by_cases hΞ : Ξ = 0
    · subst hΞ; simp only [↓reduceIte, zero_mul]
      exact le_of_eq (Finset.sum_eq_zero fun ξ hξ ↦ by simp [(Finset.mem_filter.1 hξ).2])
    · simp only [hΞ, ↓reduceIte]
      have hrew : (∑ ξ ∈ S with (∑ i, ξ i) = Ξ,
            if (∑ i, ξ i) = 0 then (0 : ℝ)
            else (∏ i : Fin j, statRhoTerm k m N (ξ i)) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) =
          |(Ξ : ℝ)| ^ (-4 : ℝ) * ∑ ξ ∈ S,
            if (∑ i, ξ i) = Ξ then ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0 := by
        rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun ξ _ ↦ by
          by_cases h : ∑ i, ξ i = Ξ <;> simp [h, hΞ, mul_comm]
      rw [hrew]; exact mul_le_mul_of_nonneg_left (hfib hm N Ξ) (by positivity)
  calc _ ≤ (∑ Ξ ∈ Img, if Ξ = 0 then (0 : ℝ) else |(Ξ : ℝ)| ^ (-4 : ℝ)) *
          (C₀ * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1))) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hfib_b
    _ ≤ Z * (C₀ * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_right
          (hZ_sum.sum_le_tsum Img fun _ _ ↦ by split_ifs <;> positivity)
          (mul_nonneg hC₀.le (Real.rpow_nonneg (sLam_pos m N).le _))
    _ = C₀ * Z * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) := by ring

private theorem stat_shift_weight_le {j m N : ℕ} (hN : 4 * j ≤ 2 ^ N)
    {m₀ ξ : Fin j → ℤ} (hm₀ : ∀ i, |(m₀ i : ℝ)| ≤ 2 * (sMuSqrt N : ℝ)) (hξ : (∑ i, ξ i) ≠ 0) :
    (if (∑ i, (m₀ i + (sMu N : ℤ) * ξ i)) = 0 then (0 : ℝ)
     else |((∑ i, (m₀ i + (sMu N : ℤ) * ξ i) : ℤ) : ℝ)| ^ (-4 : ℝ)) ≤
      (2 : ℝ) ^ (4 : ℝ) * sLam m N ^ (-4 * sDelta m) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) := by
  split_ifs with hzero
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (sLam_pos m N).le _))
      (by positivity)
  · have hΞ1 : (1 : ℝ) ≤ |((∑ i, ξ i : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
    have hsum_m : |((∑ i, m₀ i : ℤ) : ℝ)| ≤ 2 * (j : ℝ) * (sMuSqrt N : ℝ) := by
      rw [Int.cast_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hm₀ i).trans_eq (by simp; ring))
    have hsq : (sMuSqrt N : ℝ) ^ 2 = (sMu N : ℝ) := by
      rw [sMuSqrt_def, sMu_def, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
    have hgap : 2 * (j : ℝ) * (sMuSqrt N : ℝ) ≤ (sMu N : ℝ) / 2 := by
      rw [← hsq, sMuSqrt_def, Nat.cast_pow, Nat.cast_ofNat]
      have h4j : 4 * (j : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hN
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity]
    have hlb : ((sMu N : ℝ) / 2) * |((∑ i, ξ i : ℤ) : ℝ)| ≤
        |((∑ i, (m₀ i + (sMu N : ℤ) * ξ i) : ℤ) : ℝ)| := by
      rw [show ((∑ i, (m₀ i + (sMu N : ℤ) * ξ i) : ℤ) : ℝ) =
        ((sMu N : ℝ) * ((∑ i, ξ i : ℤ) : ℝ)) + ((∑ i, m₀ i : ℤ) : ℝ) by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; ring]
      have htri := abs_sub_abs_le_abs_sub ((sMu N : ℝ) * ((∑ i, ξ i : ℤ) : ℝ))
        (-((∑ i, m₀ i : ℤ) : ℝ))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos (sMu_pos N)] at htri
      linarith [le_mul_of_one_le_right (show (0 : ℝ) ≤ (sMu N : ℝ) / 2 by positivity) hΞ1]
    have hmu_pow : (sMu N : ℝ) ^ (-4 : ℝ) = sLam m N ^ (-4 * sDelta m) := by
      rw [← sLam_rpow_sDelta m N, ← Real.rpow_mul (sLam_pos m N).le, mul_comm]
    refine (Real.rpow_le_rpow_of_nonpos
      (mul_pos (div_pos (sMu_pos N) zero_lt_two) (abs_pos.2 (Int.cast_ne_zero.2 hξ)))
      hlb (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.div_rpow (sMu_pos N).le (by norm_num),
      hmu_pow, Real.rpow_neg zero_le_two, div_inv_eq_mul]; ring

private theorem tsum_fin_half_pow' (j : ℕ) :
    Summable (fun n : Fin j → ℕ ↦ (1 / 2 : ℝ) ^ (∑ i, n i)) ∧
      (∑' n : Fin j → ℕ, (1 / 2 : ℝ) ^ (∑ i, n i)) = (2 : ℝ) ^ j := by
  obtain ⟨hp, ht⟩ := fin_prod_tsum_nonneg' (m := j) (fun _ ↦ by positivity)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at ht
  exact ⟨hp.congr fun n ↦ Finset.prod_pow_eq_pow_sum Finset.univ n _,
    (tsum_congr fun n ↦ (Finset.prod_pow_eq_pow_sum Finset.univ n _).symm).trans ht⟩

private theorem tsum_fin_pow_ge_two_le' (j : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    Summable (fun n : Fin j → ℕ ↦ r ^ (∑ i, n i)) ∧
      (∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then r ^ (∑ i, n i) else 0) ≤
        4 * (2 : ℝ) ^ j * r ^ 2 := by
  obtain ⟨hhs, hht⟩ := tsum_fin_half_pow' j
  refine ⟨(fin_prod_tsum_nonneg' (m := j) (fun _ ↦ pow_nonneg hr0 _)
      (summable_geometric_of_lt_one hr0 (by linarith))).1.congr fun n ↦
        Finset.prod_pow_eq_pow_sum Finset.univ n r, ?_⟩
  have hle : ∀ n : Fin j → ℕ, (if 2 ≤ ∑ i, n i then r ^ (∑ i, n i) else 0) ≤
      (4 * r ^ 2) * (1 / 2 : ℝ) ^ (∑ i, n i) := fun n ↦ by
    split_ifs with h2
    · rw [show r ^ (∑ i, n i) = (2 * r) ^ (∑ i, n i) * (1 / 2 : ℝ) ^ (∑ i, n i) by
        rw [← mul_pow]; congr 1; ring]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) (by linarith) h2) (by positivity)).trans_eq (by ring)
    · positivity
  exact ((Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle
    (hhs.mul_left _)).tsum_le_tsum hle (hhs.mul_left _)).trans_eq (by rw [tsum_mul_left, hht]; ring)

private theorem tsum_fin_split_zero_one_ge_two' {j : ℕ} {f : (Fin j → ℕ) → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f) :
    ∑' n : Fin j → ℕ, f n = f 0 + (∑ i₀ : Fin j, f (Pi.single i₀ 1)) +
      ∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then f n else 0 := by
  have hpart : ∀ n : Fin j → ℕ, f n = (if n = 0 then f n else 0) +
      (∑ i₀ : Fin j, if n = Pi.single i₀ 1 then f n else 0) +
      (if 2 ≤ ∑ i, n i then f n else 0) := fun n ↦ by
    by_cases h0 : ∑ i, n i = 0
    · have hn0 : n = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
      have hne1 : ∀ i₀ : Fin j, (0 : Fin j → ℕ) ≠ Pi.single i₀ 1 := fun i₀ heq ↦ by
        have := congrFun heq i₀; simp at this
      simp [hn0, hne1]
    · by_cases h1 : ∑ i, n i = 1
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin j, n i₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (Finset.sum_eq_zero fun i _ ↦ hall i)
        have hle1 : n i₀ ≤ 1 :=
          h1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have hn_eq : n = Pi.single i₀ 1 := funext fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp; omega
          · have hpair := Finset.sum_le_univ_sum_of_nonneg (f := n) (fun _ ↦ Nat.zero_le _)
              (s := {i, i₀})
            rw [Finset.sum_pair hi] at hpair; simp [Pi.single_eq_of_ne hi]; omega
        have hsum_s : (∑ i : Fin j, if n = Pi.single i 1 then f n else 0) = f n := by
          rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
            have hne : n ≠ Pi.single i 1 := fun heq ↦ by
              have := congrFun heq i₀; rw [Pi.single_eq_of_ne (Ne.symm hi)] at this; omega
            simp [hne]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [hn_eq]
        simp [show n ≠ 0 from fun h ↦ hi₀ (by simp [h]), hsum_s, h1]
      · simp [show n ≠ 0 from fun h ↦ h0 (by simp [h]),
          show ∀ i₀ : Fin j, n ≠ Pi.single i₀ 1 from fun _ heq ↦ h1 (by simp [heq]),
          show 2 ≤ ∑ i, n i by omega]
  have hs0 : Summable fun n : Fin j → ℕ ↦ if n = 0 then f n else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.notMem_singleton.1 hn]
  have hs1 : ∀ i₀ : Fin j, Summable fun n : Fin j → ℕ ↦ if n = Pi.single i₀ 1 then f n else 0 :=
    fun i₀ ↦ summable_of_ne_finset_zero (s := {Pi.single i₀ 1}) fun n hn ↦ by
      simp [Finset.notMem_singleton.1 hn]
  have hs2 : Summable fun n : Fin j → ℕ ↦ if 2 ≤ ∑ i, n i then f n else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact hf0 _; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact hf0 _]) hf
  rw [tsum_congr hpart, (hs0.add (summable_sum fun i₀ _ ↦ hs1 i₀)).tsum_add hs2,
    hs0.tsum_add (summable_sum fun i₀ _ ↦ hs1 i₀),
    tsum_eq_single (0 : Fin j → ℕ) (fun n hn ↦ by simp [hn]),
    Summable.tsum_finsetSum (fun i₀ _ ↦ hs1 i₀)]
  simp only [↓reduceIte]; congr 2; exact Finset.sum_congr rfl fun i₀ _ ↦ by
    rw [tsum_eq_single (Pi.single i₀ 1) (fun n hn ↦ by simp [hn])]; simp

private theorem statIncrement_weighted_sum_le {k j m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (N : ℕ)
    {b A : ℝ} {E : SmoothPeriodicFun} (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x)
    (hA_lt : wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval) < A)
    {W : (Fin j → ℤ) → ℝ} (hW : ∀ η, 0 ≤ W η)
    (hG_sum : Summable fun n : Fin j → ℕ ↦
      (∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
        A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ)) *
        ∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
          ∑ m₀ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sMuSqrt N : ℝ)),
            (∏ i : Fin j, statATerm N (spSmul b⁻¹ E) (n i) (m₀ i)) *
              (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
              W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)) :
    let w := statIncrement k m N hm (statAmp k b A E hpos)
    ∑' η : Fin j → ℤ, (∏ i : Fin j, ‖realFourierCoeff w.eval (η i)‖) * W η ≤
      ∑' n : Fin j → ℕ,
        (∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
          A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ)) *
          ∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
            ∑ m₀ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sMuSqrt N : ℝ)),
              (∏ i : Fin j, statATerm N (spSmul b⁻¹ E) (n i) (m₀ i)) *
                (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i) := by
  intro w; let E' := spSmul b⁻¹ E
  have hA_pos : 0 < A := lt_of_le_of_lt (wienerNorm_nonneg 0 _) hA_lt
  let Sw : Finset ℤ := statFreqBox (sNu m N + (sMuSqrt N : ℝ))
  have hw_supp : ∀ ζ ∉ Sw, realFourierCoeff w.eval ζ = 0 :=
    fun ζ hζ ↦ statIncrement_coeff_eq_zero_of_notMem_box k m N hm _ hζ
  let Sη := Fintype.piFinset fun _ : Fin j ↦ Sw
  let Sξ := Fintype.piFinset fun _ : Fin j ↦ statFreqBox (sNu m N)
  let Sm := Fintype.piFinset fun _ : Fin j ↦ statFreqBox (sMuSqrt N : ℝ)
  let T : (Fin j → ℤ) → (Fin j → ℕ) → ℝ := fun η n ↦
    ((∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
      A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ)) *
      ∑ ξ ∈ Sξ, (∏ i : Fin j, statATerm N E' (n i) (η i - (sMu N : ℤ) * ξ i)) *
        (∏ i : Fin j, statRhoTerm k m N (ξ i))) * W η
  have hT_nn : ∀ η n, 0 ≤ T η n := fun η n ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (Real.rpow_nonneg hA_pos.le _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (prod_statATerm_nonneg ..)
        (prod_statRhoTerm_nonneg ..))) (hW η)
  have hf_nn : ∀ (n : Fin j → ℕ) (ξ m₁ : Fin j → ℤ),
      0 ≤ (∏ i : Fin j, statATerm N E' (n i) (m₁ i)) *
        (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W (fun i ↦ m₁ i + (sMu N : ℤ) * ξ i) :=
    fun _ _ _ ↦ mul_nonneg (mul_nonneg (prod_statATerm_nonneg ..) (prod_statRhoTerm_nonneg ..))
      (hW _)
  have hT_sum : ∀ η ∈ Sη, Summable (T η) := fun η _ ↦ by
    refine Summable.of_nonneg_of_le (hT_nn η) (fun n ↦ ?_) hG_sum
    dsimp only [T]; rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.rpow_nonneg hA_pos.le _))
    let m₀ : Fin j → ℤ := fun i ↦ η i - (sMu N : ℤ) * ξ i
    by_cases hm₀ : m₀ ∈ Sm
    · have hm_eq : (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i) = η := funext fun i ↦ by dsimp [m₀]; ring
      exact (le_of_eq (by rw [hm_eq])).trans (Finset.single_le_sum (f := fun m₁ ↦
        (∏ i : Fin j, statATerm N E' (n i) (m₁ i)) * (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
          W (fun i ↦ m₁ i + (sMu N : ℤ) * ξ i)) (fun m₁ _ ↦ hf_nn n ξ m₁) hm₀)
    · rw [Fintype.mem_piFinset] at hm₀; push Not at hm₀; obtain ⟨i₀, hi₀⟩ := hm₀
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (statATerm_eq_zero_of_notMem N E' (n i₀) hi₀),
        zero_mul, zero_mul]
      exact Finset.sum_nonneg fun m₁ _ ↦ hf_nn n ξ m₁
  rw [tsum_eq_sum (s := Sη) fun η hη ↦ by
    rw [Fintype.mem_piFinset] at hη; push Not at hη; obtain ⟨i₀, hi₀⟩ := hη
    have h0 : ∏ i : Fin j, ‖realFourierCoeff w.eval (η i)‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hw_supp _ hi₀])
    simp [h0]]
  calc ∑ η ∈ Sη, (∏ i : Fin j, ‖realFourierCoeff w.eval (η i)‖) * W η
      ≤ ∑ η ∈ Sη, ∑' n : Fin j → ℕ, T η n := Finset.sum_le_sum fun η _ ↦ by
        dsimp only [T]; rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (norm_statIncrement_prod_le hk hm N hpos hA_lt η) (hW η)
    _ = ∑' n : Fin j → ℕ, ∑ η ∈ Sη, T η n := (Summable.tsum_finsetSum hT_sum).symm
    _ ≤ _ := by
        refine (summable_sum hT_sum).tsum_le_tsum (fun n ↦ ?_) hG_sum
        have hswap : ∑ η ∈ Sη, T η n =
            (∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
              A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ)) *
              ∑ ξ ∈ Sξ, ∑ η ∈ Sη,
                (∏ i : Fin j, statATerm N E' (n i) (η i - (sMu N : ℤ) * ξ i)) *
                  (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W η := by
          dsimp only [T]
          calc ∑ η ∈ Sη, _ = ∑ η ∈ Sη, ∑ ξ ∈ Sξ,
                  ((∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
                    A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ))) *
                  ((∏ i : Fin j, statATerm N E' (n i) (η i - (sMu N : ℤ) * ξ i)) *
                    (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W η) :=
                Finset.sum_congr rfl fun _ _ ↦ by
                  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = ∑ ξ ∈ Sξ, ∑ η ∈ Sη, _ := Finset.sum_comm
            _ = _ := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
        rw [hswap]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_)
          (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.rpow_nonneg hA_pos.le _))
        let φ : (Fin j → ℤ) → (Fin j → ℤ) := fun η i ↦ η i - (sMu N : ℤ) * ξ i
        have hφ_inj : Function.Injective φ := fun _ _ heq ↦ funext fun i ↦ by
          have := congrFun heq i; dsimp [φ] at this; omega
        let fM : (Fin j → ℤ) → ℝ := fun m₀ ↦
          (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) * (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
            W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)
        have hfilt : ∑ η ∈ Sη, fM (φ η) = ∑ η ∈ Sη.filter (fun η ↦ φ η ∈ Sm), fM (φ η) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          by_cases hm₀ : φ η ∈ Sm
          · simp [hm₀]
          · simp only [hm₀, ↓reduceIte]
            rw [Fintype.mem_piFinset] at hm₀; push Not at hm₀; obtain ⟨i₀, hi₀⟩ := hm₀
            have ha0 : ∏ i : Fin j, statATerm N E' (n i) (φ η i) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀)
                (statATerm_eq_zero_of_notMem N E' (n i₀) hi₀)
            simp [fM, ha0]
        calc ∑ η ∈ Sη, _ = ∑ η ∈ Sη.filter (fun η ↦ φ η ∈ Sm), fM (φ η) := by
              rw [← hfilt]; exact Finset.sum_congr rfl fun η _ ↦ by
                dsimp only [fM, φ]; congr 2; ext i; ring
          _ = ∑ m₀ ∈ (Sη.filter (fun η ↦ φ η ∈ Sm)).image φ, fM m₀ :=
              (Finset.sum_image fun _ _ _ _ heq ↦ hφ_inj heq).symm
          _ ≤ ∑ m₀ ∈ Sm, fM m₀ := Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hm₀ ↦ by
                rcases Finset.mem_image.1 hm₀ with ⟨η, hη, rfl⟩; exact (Finset.mem_filter.1 hη).2)
              fun m₀ _ _ ↦ hf_nn n ξ m₀

private theorem statAF_increment_master_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (b : ℝ) (E : SmoothPeriodicFun) :
    ∃ C1 > 0, ∃ C3 > 0, ∃ C4 > 0,
      ∀ {m : ℕ} (hm : 1 ≤ m) (N : ℕ), 4 * j ≤ 2 ^ N →
        ∀ {A : ℝ}, 0 < A → 2 * wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval) ≤ A →
          ∀ (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x),
            let w := statIncrement k m N hm (statAmp k b A E hpos)
            let K_j := ∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
              if (∑ i, ξ i) = 0 then ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0
            statAF 4 j (realFourierCoeff w.eval) ≤
              C1 * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) *
                A ^ ((j : ℝ) / (k : ℝ)) +
              ((j : ℝ) / (k : ℝ)) * K_j * A ^ ((j : ℝ) / (k : ℝ) - 1) *
                dotWienerNorm (-4) (realFourierCoeff (spSmul b⁻¹ E).eval) +
              C3 * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) *
                A ^ ((j : ℝ) / (k : ℝ) - 1) +
              C4 * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
                A ^ ((j : ℝ) / (k : ℝ) - 2) := by
  let E' := spSmul b⁻¹ E
  obtain ⟨Cfib, hCfib, hfib⟩ := statRhoTerm_fiber_le (k := k) hj
  obtain ⟨Cnz, hCnz, hnz⟩ := statRhoTerm_ne_zero_sum_le (k := k) hj
  let CE : ℝ := wienerNorm 0 (realFourierCoeff E'.eval)
  have hCE0 : 0 ≤ CE := wienerNorm_nonneg 0 _
  let C1 : ℝ := Cnz
  let C3 : ℝ := ((j : ℝ) / (k : ℝ)) * (2 : ℝ) ^ (4 : ℝ) * Cnz * (CE + 1)
  let C4 : ℝ := 4 * (2 : ℝ) ^ j * (Cfib + (2 : ℝ) ^ (4 : ℝ) * Cnz) * (CE + 1) ^ 2
  refine ⟨C1, hCnz, C3, by positivity, C4, by positivity,
    fun {m} hm N hN A hA_pos hA_ge hpos ↦ ?_⟩
  intro w K_j
  have hA_lt : CE < A := by linarith
  have hlam_pos : 0 < sLam m N := sLam_pos m N
  have hmu_pos : (0 : ℝ) < (sMu N : ℝ) := sMu_pos N
  have hmu_pow : (sMu N : ℝ) ^ (-4 : ℝ) = sLam m N ^ (-4 * sDelta m) := by
    rw [← sLam_rpow_sDelta m N, ← Real.rpow_mul hlam_pos.le, mul_comm]
  have hlam_sub : sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) =
      sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) * sLam m N ^ (-4 * sDelta m) := by
    rw [sub_eq_add_neg, Real.rpow_add hlam_pos, show -(4 * sDelta m) = -4 * sDelta m by ring]
  have hr1 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  let Sξ := Fintype.piFinset fun _ : Fin j ↦ statFreqBox (sNu m N)
  let Sm := Fintype.piFinset fun _ : Fin j ↦ statFreqBox (sMuSqrt N : ℝ)
  let W : (Fin j → ℤ) → ℝ := fun η ↦
    if (∑ i, η i) = 0 then (0 : ℝ) else |((∑ i, η i : ℤ) : ℝ)| ^ (-4 : ℝ)
  have hW_nn : ∀ η, 0 ≤ W η := fun _ ↦ by dsimp [W]; split_ifs <;> positivity
  let G : (Fin j → ℕ) → ℝ := fun n ↦
    (∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
      A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ)) *
      ∑ ξ ∈ Sξ, ∑ m₀ ∈ Sm,
        (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) * (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
          W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)
  have hsum_nn : ∀ n : Fin j → ℕ, 0 ≤ ∑ ξ ∈ Sξ, ∑ m₀ ∈ Sm,
      (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) * (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
        W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i) := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (prod_statATerm_nonneg ..) (prod_statRhoTerm_nonneg ..)) (hW_nn _)
  have hG_nn : ∀ n, 0 ≤ G n := fun n ↦ mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.rpow_nonneg hA_pos.le _))
    (hsum_nn n)
  have hG_raw : ∀ n : Fin j → ℕ, G n ≤ (Cfib + (2 : ℝ) ^ (4 : ℝ) * Cnz) *
      sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
      A ^ ((j : ℝ) / (k : ℝ)) * (CE / A) ^ (∑ i, n i) := fun n ↦ by
    have hch : ∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        (fun i _ ↦ abs_ringChoose_le_one' (by positivity) hr1 _)
    have hm_sum := sum_prod_statATerm_le N E' n
    have hlam_neg1 : sLam m N ^ (-4 * sDelta m) ≤ 1 := by
      rw [← Real.one_rpow (-4 * sDelta m)]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_sLam m N)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sDelta_pos m).le)
    have hinner : ∑ ξ ∈ Sξ, ∑ m₀ ∈ Sm,
          (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) * (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
            W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i) ≤
        (Cfib + (2 : ℝ) ^ (4 : ℝ) * Cnz) *
          sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) * CE ^ (∑ i, n i) := by
      have hξ_le : ∀ ξ ∈ Sξ, (∑ m₀ ∈ Sm, (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) *
            (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)) ≤
          CE ^ (∑ i, n i) * ((if (∑ i, ξ i) = 0 then ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0) +
            (2 : ℝ) ^ (4 : ℝ) * (if (∑ i, ξ i) = 0 then (0 : ℝ)
              else (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ))) := fun ξ _ ↦ by
        by_cases hξ0 : ∑ i, ξ i = 0
        · simp only [hξ0, ↓reduceIte, mul_zero, add_zero]
          calc _ ≤ (∑ m₀ ∈ Sm, ∏ i : Fin j, statATerm N E' (n i) (m₀ i)) *
                    (∏ i : Fin j, statRhoTerm k m N (ξ i)) := by
                  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m₀ _ ↦ mul_le_of_le_one_right
                    (mul_nonneg (prod_statATerm_nonneg ..) (prod_statRhoTerm_nonneg ..)) ?_
                  dsimp only [W]; split_ifs with hz
                  · exact zero_le_one
                  · rw [← Real.one_rpow (-4 : ℝ)]
                    exact Real.rpow_le_rpow_of_nonpos zero_lt_one
                      (by exact_mod_cast Int.one_le_abs hz) (by norm_num)
            _ ≤ _ := mul_le_mul_of_nonneg_right hm_sum (prod_statRhoTerm_nonneg ..)
        · simp only [hξ0, ↓reduceIte, zero_add]
          calc _ ≤ (∑ m₀ ∈ Sm, ∏ i : Fin j, statATerm N E' (n i) (m₀ i)) *
                    ((2 : ℝ) ^ (4 : ℝ) * ((∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                      |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ))) := by
                  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m₀ _ ↦ ?_
                  by_cases hm_big : ∃ i, 2 * (sMuSqrt N : ℝ) ≤ |(m₀ i : ℝ)|
                  · obtain ⟨i₀, hi₀⟩ := hm_big
                    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
                      (statATerm_eq_zero_of_ge N E' (n i₀) hi₀)]; simp
                  · push Not at hm_big
                    have hW_le : W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i) ≤
                        (2 : ℝ) ^ (4 : ℝ) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) :=
                      (stat_shift_weight_le (m := m) hN (fun i ↦ (hm_big i).le) hξ0).trans (by
                        calc _ ≤ (2 : ℝ) ^ (4 : ℝ) * 1 * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) := by
                              gcongr
                          _ = _ := by ring)
                    exact (mul_le_mul_of_nonneg_left hW_le (mul_nonneg (prod_statATerm_nonneg ..)
                      (prod_statRhoTerm_nonneg ..))).trans_eq (by ring)
            _ ≤ _ := mul_le_mul_of_nonneg_right hm_sum (mul_nonneg (by positivity)
                (mul_nonneg (prod_statRhoTerm_nonneg ..) (by positivity)))
      calc _ ≤ ∑ ξ ∈ Sξ, CE ^ (∑ i, n i) * _ := Finset.sum_le_sum hξ_le
        _ = CE ^ (∑ i, n i) * ((∑ ξ ∈ Sξ,
              if (∑ i, ξ i) = 0 then ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0) +
              (2 : ℝ) ^ (4 : ℝ) * ∑ ξ ∈ Sξ, if (∑ i, ξ i) = 0 then (0 : ℝ)
                else (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                  |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ CE ^ (∑ i, n i) * (Cfib * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) +
              (2 : ℝ) ^ (4 : ℝ) *
                (Cnz * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)))) := by
            gcongr; exacts [hfib hm N 0, hnz hm N]
        _ = _ := by ring
    dsimp only [G]; rw [Real.rpow_sub hA_pos, Real.rpow_natCast, div_pow]
    have hsnn := hsum_nn n
    calc _ ≤ 1 * (A ^ ((j : ℝ) / (k : ℝ)) / A ^ (∑ i, n i)) *
            ((Cfib + (2 : ℝ) ^ (4 : ℝ) * Cnz) *
              sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) * CE ^ (∑ i, n i)) := by gcongr
      _ = _ := by ring
  obtain ⟨hr_sum, hr_ge2⟩ := tsum_fin_pow_ge_two_le' j (div_nonneg hCE0 hA_pos.le)
    ((div_le_iff₀ hA_pos).2 (by linarith))
  have hG_sum : Summable G := Summable.of_nonneg_of_le hG_nn hG_raw (hr_sum.mul_left _)
  have haf_le_G : statAF 4 j (realFourierCoeff w.eval) ≤
      G 0 + (∑ i₀ : Fin j, G (Pi.single i₀ 1)) +
        ∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then G n else 0 := by
    rw [← tsum_fin_split_zero_one_ge_two' hG_nn hG_sum,
      show statAF 4 j (realFourierCoeff w.eval) =
          ∑' η : Fin j → ℤ, (∏ i : Fin j, ‖realFourierCoeff w.eval (η i)‖) * W η by
        rw [statAF_def]; exact tsum_congr fun _ ↦ by dsimp only [W]; split_ifs <;> simp]
    exact statIncrement_weighted_sum_le hk hm N hpos hA_lt hW_nn hG_sum
  have hCase1 : G 0 ≤ C1 * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) *
      A ^ ((j : ℝ) / (k : ℝ)) := by
    dsimp only [G, C1]
    simp only [Pi.zero_apply, Ring.choose_zero_right, abs_one, Finset.prod_const_one,
      Finset.sum_const_zero, Nat.cast_zero, sub_zero, one_mul]
    have hinner0 : (∑ ξ ∈ Sξ, ∑ m₀ ∈ Sm, (∏ i : Fin j, statATerm N E' 0 (m₀ i)) *
          (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)) =
        sLam m N ^ (-4 * sDelta m) * ∑ ξ ∈ Sξ,
          if (∑ i, ξ i) = 0 then (0 : ℝ)
          else (∏ i : Fin j, statRhoTerm k m N (ξ i)) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [Finset.sum_eq_single (0 : Fin j → ℤ)
        (fun m₀ _ hm₀ ↦ by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hm₀; simp only [Pi.zero_apply] at hi₀
          have ha0 : ∏ i : Fin j, statATerm N E' 0 (m₀ i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [statATerm, hi₀])
          simp [ha0])
        (fun h ↦ absurd (Fintype.mem_piFinset.2 fun _ ↦ zero_mem_statFreqBox _) h)]
      have hmu_ne : ((sMu N : ℕ) : ℤ) ≠ 0 := by have := one_le_sMu N; omega
      have ha1 : ∏ _i : Fin j, statATerm N E' 0 0 = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by simp [statATerm]
      dsimp only [W]
      simp only [Pi.zero_apply, zero_add, ← Finset.mul_sum, mul_eq_zero, hmu_ne, false_or]
      rw [ha1, one_mul]; split_ifs with hξ0
      · simp
      · rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hmu_pos,
          Real.mul_rpow hmu_pos.le (abs_nonneg _), hmu_pow]; ring
    rw [hinner0]
    calc A ^ ((j : ℝ) / (k : ℝ)) * (sLam m N ^ (-4 * sDelta m) * ∑ ξ ∈ Sξ, _)
        ≤ A ^ ((j : ℝ) / (k : ℝ)) * (sLam m N ^ (-4 * sDelta m) *
            (Cnz * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)))) := by
          gcongr; exact hnz hm N
      _ = _ := by rw [hlam_sub]; ring
  have hCase23 : (∑ i₀ : Fin j, G (Pi.single i₀ 1)) ≤
      ((j : ℝ) / (k : ℝ)) * K_j * A ^ ((j : ℝ) / (k : ℝ) - 1) *
        dotWienerNorm (-4) (realFourierCoeff E'.eval) +
      C3 * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) *
        A ^ ((j : ℝ) / (k : ℝ) - 1) := by
    have hi₀_le : ∀ i₀ : Fin j, G (Pi.single i₀ 1) ≤
        (1 / (k : ℝ)) * K_j * A ^ ((j : ℝ) / (k : ℝ) - 1) *
          dotWienerNorm (-4) (realFourierCoeff E'.eval) +
        (1 / (k : ℝ)) * (2 : ℝ) ^ (4 : ℝ) * Cnz * (CE + 1) *
          sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) *
          A ^ ((j : ℝ) / (k : ℝ) - 1) := fun i₀ ↦ by
      dsimp only [G]
      have hch1 : ∏ i : Fin j,
            |Ring.choose ((1 : ℝ) / (k : ℝ)) ((Pi.single i₀ 1 : Fin j → ℕ) i)| = 1 / (k : ℝ) := by
        rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp
      rw [hch1, show ∑ i : Fin j, (Pi.single i₀ 1 : Fin j → ℕ) i = 1 by simp, Nat.cast_one]
      have hξ_split : ∀ ξ ∈ Sξ,
          (∑ m₀ ∈ Sm, (∏ i : Fin j, statATerm N E' ((Pi.single i₀ 1 : Fin j → ℕ) i) (m₀ i)) *
            (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)) ≤
          (if (∑ i, ξ i) = 0 then (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
            dotWienerNorm (-4) (realFourierCoeff E'.eval) else 0) +
          (if (∑ i, ξ i) = 0 then (0 : ℝ) else (2 : ℝ) ^ (4 : ℝ) * sLam m N ^ (-4 * sDelta m) *
            (CE + 1) * ((∏ i : Fin j, statRhoTerm k m N (ξ i)) *
              |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ))) := fun ξ _ ↦ by
        have hm_red : (∑ m₀ ∈ Sm,
              (∏ i : Fin j, statATerm N E' ((Pi.single i₀ 1 : Fin j → ℕ) i) (m₀ i)) *
              (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)) =
            ∑ m₁ ∈ statFreqBox (sMuSqrt N : ℝ),
              if m₁ + (sMu N : ℤ) * (∑ i, ξ i) = 0 then (0 : ℝ)
              else statATerm N E' 1 m₁ * (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                |((m₁ + (sMu N : ℤ) * (∑ i, ξ i) : ℤ) : ℝ)| ^ (-4 : ℝ) := by
          let img := (statFreqBox (sMuSqrt N : ℝ)).image
            (fun m₁ : ℤ ↦ (Pi.single i₀ m₁ : Fin j → ℤ))
          have hsub : img ⊆ Sm := fun m₀ hm₀ ↦ by
            rcases Finset.mem_image.1 hm₀ with ⟨m₁, hm₁, rfl⟩
            exact Fintype.mem_piFinset.2 fun i ↦ by
              by_cases hi : i = i₀
              · subst hi; simpa using hm₁
              · simpa [Pi.single_eq_of_ne hi] using zero_mem_statFreqBox _
          rw [← Finset.sum_subset hsub (fun m₀ hm₀Sm hm_not ↦ by
            have hex : ∃ i₁ ≠ i₀, m₀ i₁ ≠ 0 := by
              by_contra hall; push Not at hall; apply hm_not
              refine Finset.mem_image.2 ⟨m₀ i₀, (Fintype.mem_piFinset.1 hm₀Sm) i₀, ?_⟩
              ext i; by_cases hi : i = i₀
              · subst hi; simp
              · rw [Pi.single_eq_of_ne hi, hall i hi]
            obtain ⟨i₁, hi₁, hnz₁⟩ := hex
            have ha0 : ∏ i : Fin j, statATerm N E' ((Pi.single i₀ 1 : Fin j → ℕ) i) (m₀ i) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₁)
                (by simp [Pi.single_eq_of_ne hi₁, statATerm, hnz₁])
            simp [ha0])]
          rw [Finset.sum_image (fun _ _ _ _ heq ↦ by simpa using congrFun heq i₀)]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi, statATerm])
            (fun h ↦ absurd (Finset.mem_univ i₀) h)]
          dsimp only [W]
          rw [show ∑ i : Fin j, ((Pi.single i₀ m₁ : Fin j → ℤ) i + (sMu N : ℤ) * ξ i) =
            m₁ + (sMu N : ℤ) * ∑ i, ξ i by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp]
          simp only [Pi.single_eq_same]; split_ifs <;> simp
        rw [hm_red]
        by_cases hξ0 : ∑ i, ξ i = 0
        · simp only [hξ0, ↓reduceIte, mul_zero, add_zero]
          have hE_dot := (memDotWiener_def (-4) (realFourierCoeff E'.eval)).1 (E'.memDotWiener (-4))
          calc _ ≤ (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                    ∑ m₁ ∈ statFreqBox (sMuSqrt N : ℝ),
                      if m₁ = 0 then (0 : ℝ)
                      else |(m₁ : ℝ)| ^ (-4 : ℝ) * ‖realFourierCoeff E'.eval m₁‖ := by
                rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m₁ _ ↦ ?_
                split_ifs with hm1
                · simp
                · have hE1 : statATerm N E' 1 m₁ ≤ ‖realFourierCoeff E'.eval m₁‖ := by
                    simp only [statATerm, one_ne_zero, ↓reduceIte]
                    rw [show (spPow E' 1).eval = E'.eval from funext fun _ ↦ by simp [spPow_eval]]
                    exact mul_le_of_le_one_left (norm_nonneg _) (lpCutoffMult_le_one _ _)
                  have hρ_nn := prod_statRhoTerm_nonneg k m N ξ
                  calc _ ≤ ‖realFourierCoeff E'.eval m₁‖ * (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                          |(m₁ : ℝ)| ^ (-4 : ℝ) := by gcongr
                    _ = _ := by ring
            _ ≤ _ := by
                rw [dotWienerNorm_def]
                exact mul_le_mul_of_nonneg_left
                  (hE_dot.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity)
                  (prod_statRhoTerm_nonneg ..)
        · simp only [hξ0, ↓reduceIte, zero_add]
          calc _ ≤ (∑ m₁ ∈ statFreqBox (sMuSqrt N : ℝ), statATerm N E' 1 m₁) *
                    ((2 : ℝ) ^ (4 : ℝ) * sLam m N ^ (-4 * sDelta m) *
                      ((∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                        |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ))) := by
                rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m₁ _ ↦ ?_
                by_cases hm_big : 2 * (sMuSqrt N : ℝ) ≤ |(m₁ : ℝ)|
                · rw [statATerm_eq_zero_of_ge N E' 1 hm_big]; simp
                · push Not at hm_big
                  have hsw := stat_shift_weight_le (m := m) (m₀ := Pi.single i₀ m₁) hN (fun i ↦ by
                    by_cases hi : i = i₀
                    · subst hi; simpa using hm_big.le
                    · simp [Pi.single_eq_of_ne hi]) hξ0
                  rw [show ∑ i : Fin j, ((Pi.single i₀ m₁ : Fin j → ℤ) i + (sMu N : ℤ) * ξ i) =
                    m₁ + (sMu N : ℤ) * ∑ i, ξ i by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp] at hsw
                  split_ifs with hz
                  · exact mul_nonneg (statATerm_nonneg _ _ _ _) (mul_nonneg (mul_nonneg
                      (by positivity) (Real.rpow_nonneg hlam_pos.le _))
                      (mul_nonneg (prod_statRhoTerm_nonneg ..) (by positivity)))
                  · simp only [hz, ↓reduceIte] at hsw
                    exact (mul_le_mul_of_nonneg_left hsw (mul_nonneg (statATerm_nonneg _ _ _ _)
                      (prod_statRhoTerm_nonneg ..))).trans_eq (by ring)
            _ ≤ (CE + 1) * ((2 : ℝ) ^ (4 : ℝ) * sLam m N ^ (-4 * sDelta m) *
                  ((∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                    |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ))) := by
                have h1 : ∑ m₁ ∈ statFreqBox (sMuSqrt N : ℝ), statATerm N E' 1 m₁ ≤ CE + 1 := by
                  have h := sum_statATerm_le N E' 1; rw [pow_one] at h; linarith
                exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg (by positivity)
                  (Real.rpow_nonneg hlam_pos.le _))
                  (mul_nonneg (prod_statRhoTerm_nonneg ..) (by positivity)))
            _ = _ := by ring
      calc (1 / (k : ℝ)) * A ^ ((j : ℝ) / (k : ℝ) - 1) * ∑ ξ ∈ Sξ, _
          ≤ (1 / (k : ℝ)) * A ^ ((j : ℝ) / (k : ℝ) - 1) *
              (K_j * dotWienerNorm (-4) (realFourierCoeff E'.eval) +
               (2 : ℝ) ^ (4 : ℝ) * sLam m N ^ (-4 * sDelta m) * (CE + 1) *
                 ∑ ξ ∈ Sξ, if (∑ i, ξ i) = 0 then (0 : ℝ)
                   else (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
                     |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hξ_split).trans_eq ?_)
              (by positivity)
            rw [Finset.sum_add_distrib]; congr 1
            · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        _ ≤ (1 / (k : ℝ)) * A ^ ((j : ℝ) / (k : ℝ) - 1) *
              (K_j * dotWienerNorm (-4) (realFourierCoeff E'.eval) +
               (2 : ℝ) ^ (4 : ℝ) * sLam m N ^ (-4 * sDelta m) * (CE + 1) *
                 (Cnz * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)))) := by
            gcongr; exact hnz hm N
        _ = _ := by rw [hlam_sub]; ring
    exact (Finset.sum_le_sum fun i₀ _ ↦ hi₀_le i₀).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [C3]; ring)
  have hCase4 : (∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then G n else 0) ≤
      C4 * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) * A ^ ((j : ℝ) / (k : ℝ) - 2) := by
    let P : ℝ := (Cfib + (2 : ℝ) ^ (4 : ℝ) * Cnz) *
      sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) * A ^ ((j : ℝ) / (k : ℝ))
    have hsum_lhs : Summable fun n : Fin j → ℕ ↦ if 2 ≤ ∑ i, n i then G n else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact hG_nn _; exact le_rfl])
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact hG_nn _]) hG_sum
    have hsum_rhs :
        Summable fun n : Fin j → ℕ ↦ if 2 ≤ ∑ i, n i then (CE / A) ^ (∑ i, n i) else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hr_sum
    calc _ ≤ P * ∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then (CE / A) ^ (∑ i, n i) else 0 := by
          rw [← tsum_mul_left]
          exact hsum_lhs.tsum_le_tsum (fun n ↦ by split_ifs <;> [exact hG_raw n; simp])
            (hsum_rhs.mul_left P)
      _ ≤ P * (4 * (2 : ℝ) ^ j * (CE / A) ^ 2) := mul_le_mul_of_nonneg_left hr_ge2 (by positivity)
      _ ≤ P * (4 * (2 : ℝ) ^ j * ((CE + 1) / A) ^ 2) := by gcongr; linarith
      _ = _ := by
          dsimp only [P, C4]
          rw [Real.rpow_sub hA_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            div_pow]; ring
  linarith

/-- Sharp stationary pure-increment $AF$ bound at $j = k$ (`\label{lem:horrible1}`,
`\eqref{eq:E-coeff-bound}`). -/
theorem statAF_increment_k_le {k : ℕ} (hk : 2 ≤ k) (b : ℝ) (E : SmoothPeriodicFun) :
    ∃ C > 0, ∀ {m : ℕ} (hm : 1 ≤ m) (N : ℕ), 4 * k ≤ 2 ^ N →
      ∀ {A : ℝ}, 0 < A → 2 * wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval) ≤ A →
        ∀ (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x),
          statAF 4 k (realFourierCoeff (statIncrement k m N hm (statAmp k b A E hpos)).eval) ≤
            dotWienerNorm (-4) (realFourierCoeff (spSmul b⁻¹ E).eval) +
              C * (sLam m N ^ (-4 * sDelta m) * A + sLam m N ^ (-4 * sDelta m) + A⁻¹) := by
  obtain ⟨C1, hC1, C3, _, C4, _, hmaster⟩ :=
    statAF_increment_master_le (k := k) (j := k) (by omega) (by omega) b E
  let C : ℝ := max C1 (max C3 C4)
  refine ⟨C, lt_of_lt_of_le hC1 (le_max_left _ _), fun {m} hm N hN A hA_pos hA_ge hpos ↦ ?_⟩
  have hmain := hmaster hm N hN hA_pos hA_ge hpos; dsimp only at hmain
  rw [div_self (Nat.cast_ne_zero.2 (by omega : k ≠ 0)), sub_self, mul_zero, zero_sub,
    Real.rpow_one, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
    show -(4 * sDelta m) = -4 * sDelta m by ring] at hmain
  simp only [Real.rpow_zero, one_mul, mul_one] at hmain
  have hK_term : statPureErrorCoeff k m N *
      dotWienerNorm (-4) (realFourierCoeff (spSmul b⁻¹ E).eval) ≤
      dotWienerNorm (-4) (realFourierCoeff (spSmul b⁻¹ E).eval) :=
    mul_le_of_le_one_left (dotWienerNorm_nonneg _ _) (statPureErrorCoeff_le_one hk hm N)
  have hlam_nn : 0 ≤ sLam m N ^ (-4 * sDelta m) := Real.rpow_nonneg (sLam_pos m N).le _
  have h1 := mul_le_mul_of_nonneg_right (le_max_left C1 (max C3 C4))
    (mul_nonneg hlam_nn hA_pos.le)
  have h3 := mul_le_mul_of_nonneg_right ((le_max_left C3 C4).trans (le_max_right C1 _)) hlam_nn
  have h4 := mul_le_mul_of_nonneg_right ((le_max_right C3 C4).trans (le_max_right C1 _))
    (inv_nonneg.2 hA_pos.le)
  unfold statPureErrorCoeff at hK_term; dsimp only [C] at *; linarith

/-- Simplified stationary $AF$ bound for $1 \le j \le k$. -/
theorem statAF_increment_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (b : ℝ)
    (E : SmoothPeriodicFun) :
    ∃ C > 0, ∀ {m : ℕ} (hm : 1 ≤ m) (N : ℕ), 4 * j ≤ 2 ^ N →
      ∀ {A : ℝ}, max (2 * wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval)) 1 ≤ A →
        ∀ (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x),
          statAF 4 j (realFourierCoeff (statIncrement k m N hm (statAmp k b A E hpos)).eval) ≤
            C * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
              A ^ ((j : ℝ) / (k : ℝ)) := by
  obtain ⟨C1, hC1, C3, hC3, C4, hC4, hmaster⟩ := statAF_increment_master_le hk hj b E
  obtain ⟨Cfib, hCfib, hfib⟩ := statRhoTerm_fiber_le (k := k) hj
  let dE := dotWienerNorm (-4) (realFourierCoeff (spSmul b⁻¹ E).eval)
  have hdE : 0 ≤ dE := dotWienerNorm_nonneg _ _
  refine ⟨C1 + ((j : ℝ) / (k : ℝ)) * Cfib * dE + C3 + C4, by positivity,
    fun {m} hm N hN A hA_max hpos ↦ ?_⟩
  have hA1 : 1 ≤ A := (le_max_right _ _).trans hA_max
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hmain := hmaster hm N hN hA_pos ((le_max_left _ _).trans hA_max) hpos; dsimp only at hmain
  have hlam_pos : 0 < sLam m N := sLam_pos m N
  set L : ℝ := sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1))
  set Aj : ℝ := A ^ ((j : ℝ) / (k : ℝ))
  have hlam_sub : sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) ≤ L := by
    rw [sub_eq_add_neg, Real.rpow_add hlam_pos]
    refine mul_le_of_le_one_right (Real.rpow_nonneg hlam_pos.le _) ?_
    rw [← Real.one_rpow (-(4 * sDelta m))]
    exact Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_sLam m N)
      (neg_nonpos.2 (mul_nonneg (by norm_num) (sDelta_pos m).le))
  have hA_m1 : A ^ ((j : ℝ) / k - 1) ≤ Aj := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  have hA_m2 : A ^ ((j : ℝ) / k - 2) ≤ Aj := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  have hK_le := hfib hm N 0
  have hK_nn : 0 ≤ ∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
      if (∑ i, ξ i) = 0 then ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact prod_statRhoTerm_nonneg ..; exact le_rfl]
  have h1 : C1 * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) * Aj ≤
      C1 * L * Aj := by gcongr
  have h2 : ((j : ℝ) / (k : ℝ)) *
      (∑ ξ ∈ Fintype.piFinset (fun _ : Fin j ↦ statFreqBox (sNu m N)),
        if (∑ i, ξ i) = 0 then ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0) *
      A ^ ((j : ℝ) / (k : ℝ) - 1) * dE ≤ ((j : ℝ) / (k : ℝ)) * Cfib * dE * L * Aj :=
    (show _ ≤ ((j : ℝ) / (k : ℝ)) * (Cfib * L) * Aj * dE by gcongr).trans_eq (by ring)
  have h3 : C3 * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1) - 4 * sDelta m) *
      A ^ ((j : ℝ) / (k : ℝ) - 1) ≤ C3 * L * Aj := by gcongr
  have h4 : C4 * L * A ^ ((j : ℝ) / (k : ℝ) - 2) ≤ C4 * L * Aj := by gcongr
  dsimp only [dE] at *; linarith

/-- Stationary $ZF$ bound for $1 \le j \le k$. -/
theorem statZF_increment_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (b : ℝ)
    (E : SmoothPeriodicFun) :
    ∃ C > 0, ∀ {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {A : ℝ}, 0 < A →
      2 * wienerNorm 0 (realFourierCoeff (spSmul b⁻¹ E).eval) ≤ A →
      ∀ (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x),
        statZF j (realFourierCoeff (statIncrement k m N hm (statAmp k b A E hpos)).eval) ≤
          C * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) * A ^ ((j : ℝ) / (k : ℝ)) := by
  let E' := spSmul b⁻¹ E
  obtain ⟨Cfib, hCfib, hfib⟩ := statRhoTerm_fiber_le (k := k) hj
  refine ⟨(2 : ℝ) ^ j * Cfib, by positivity, fun {m} hm N A hA_pos hA_ge hpos ↦ ?_⟩
  let w := statIncrement k m N hm (statAmp k b A E hpos)
  have hA_lt : wienerNorm 0 (realFourierCoeff E'.eval) < A := by
    linarith [wienerNorm_nonneg 0 (realFourierCoeff E'.eval)]
  have hr1 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  let Sξ := Fintype.piFinset fun _ : Fin j ↦ statFreqBox (sNu m N)
  let Sm := Fintype.piFinset fun _ : Fin j ↦ statFreqBox (sMuSqrt N : ℝ)
  let W : (Fin j → ℤ) → ℝ := fun η ↦ if (∑ i, η i) = 0 then (1 : ℝ) else 0
  have hW_nn : ∀ η, 0 ≤ W η := fun _ ↦ by dsimp [W]; split_ifs <;> positivity
  let H : (Fin j → ℕ) → ℝ := fun n ↦
    (∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
      A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ)) *
      ∑ ξ ∈ Sξ, ∑ m₀ ∈ Sm, (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) *
        (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)
  have hsum_nn : ∀ n : Fin j → ℕ, 0 ≤ ∑ ξ ∈ Sξ, ∑ m₀ ∈ Sm,
      (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) * (∏ i : Fin j, statRhoTerm k m N (ξ i)) *
        W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i) := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (prod_statATerm_nonneg ..) (prod_statRhoTerm_nonneg ..)) (hW_nn _)
  have hH_nn : ∀ n, 0 ≤ H n := fun n ↦ mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.rpow_nonneg hA_pos.le _))
    (hsum_nn n)
  have hH_le : ∀ n : Fin j → ℕ,
      H n ≤ Cfib * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
        A ^ ((j : ℝ) / (k : ℝ)) * (1 / 2 : ℝ) ^ (∑ i, n i) := fun n ↦ by
    have hch : ∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        (fun i _ ↦ abs_ringChoose_le_one' (by positivity) hr1 _)
    have hmu_ne : ((sMu N : ℕ) : ℤ) ≠ 0 := by have := one_le_sMu N; omega
    have hξ_fib : ∀ m₀ : Fin j → ℤ,
        (∑ ξ ∈ Sξ, if (∑ i, (m₀ i + (sMu N : ℤ) * ξ i)) = 0 then
            ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0) ≤
          Cfib * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) := fun m₀ ↦ by
      by_cases hdvd : ((sMu N : ℕ) : ℤ) ∣ (∑ i, m₀ i)
      · let Ξ : ℤ := -((∑ i, m₀ i) / (sMu N : ℤ))
        have hcond : ∀ ξ : Fin j → ℤ,
            (∑ i, (m₀ i + (sMu N : ℤ) * ξ i) = 0) ↔ (∑ i, ξ i = Ξ) := fun ξ ↦ by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; have hdiv := Int.mul_ediv_cancel' hdvd
          exact ⟨fun h0 ↦ mul_left_cancel₀ hmu_ne (by dsimp [Ξ]; rw [mul_neg, hdiv]; linarith),
            fun hΞ ↦ by rw [hΞ]; dsimp [Ξ]; rw [mul_neg, hdiv]; ring⟩
        exact (Finset.sum_congr rfl fun ξ _ ↦ by rw [if_congr (hcond ξ) rfl rfl]).trans_le
          (hfib hm N Ξ)
      · rw [Finset.sum_eq_zero fun ξ _ ↦ ite_eq_right_iff.2 fun hz ↦ by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hz
          exact absurd ⟨-(∑ i, ξ i), by linarith⟩ hdvd]
        exact mul_nonneg hCfib.le (Real.rpow_nonneg (sLam_pos m N).le _)
    have hinner : (∑ ξ ∈ Sξ, ∑ m₀ ∈ Sm, (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) *
          (∏ i : Fin j, statRhoTerm k m N (ξ i)) * W (fun i ↦ m₀ i + (sMu N : ℤ) * ξ i)) ≤
        wienerNorm 0 (realFourierCoeff E'.eval) ^ (∑ i, n i) *
          (Cfib * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1))) := by
      rw [Finset.sum_comm]
      calc _ = ∑ m₀ ∈ Sm, (∏ i : Fin j, statATerm N E' (n i) (m₀ i)) *
                (∑ ξ ∈ Sξ, if (∑ i, (m₀ i + (sMu N : ℤ) * ξ i)) = 0 then
                  ∏ i : Fin j, statRhoTerm k m N (ξ i) else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [W]; split_ifs <;> simp
        _ ≤ (∑ m₀ ∈ Sm, ∏ i : Fin j, statATerm N E' (n i) (m₀ i)) *
              (Cfib * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1))) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun m₀ _ ↦
              mul_le_mul_of_nonneg_left (hξ_fib m₀) (prod_statATerm_nonneg ..)
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_prod_statATerm_le N E' n)
            (mul_nonneg hCfib.le (Real.rpow_nonneg (sLam_pos m N).le _))
    dsimp only [H]; rw [Real.rpow_sub hA_pos, Real.rpow_natCast]
    have hsnn := hsum_nn n
    have hCE_div : (wienerNorm 0 (realFourierCoeff E'.eval) / A) ^ (∑ i, n i) ≤
        (1 / 2 : ℝ) ^ (∑ i, n i) :=
      pow_le_pow_left₀ (div_nonneg (wienerNorm_nonneg 0 _) hA_pos.le)
        ((div_le_iff₀ hA_pos).2 (by linarith)) _
    calc _ ≤ 1 * (A ^ ((j : ℝ) / (k : ℝ)) / A ^ (∑ i, n i)) *
            (wienerNorm 0 (realFourierCoeff E'.eval) ^ (∑ i, n i) *
              (Cfib * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)))) := by gcongr
      _ = Cfib * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
            A ^ ((j : ℝ) / (k : ℝ)) *
            (wienerNorm 0 (realFourierCoeff E'.eval) / A) ^ (∑ i, n i) := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCE_div
            (mul_nonneg (mul_nonneg hCfib.le (Real.rpow_nonneg (sLam_pos m N).le _))
              (Real.rpow_nonneg hA_pos.le _))
  obtain ⟨hhalf_s, hhalf_t⟩ := tsum_fin_half_pow' j
  have hH_sum := Summable.of_nonneg_of_le hH_nn hH_le (hhalf_s.mul_left _)
  calc statZF j (realFourierCoeff w.eval)
      = ∑' η : Fin j → ℤ, (∏ i : Fin j, ‖realFourierCoeff w.eval (η i)‖) * W η := by
        rw [statZF_def]; exact tsum_congr fun _ ↦ by dsimp only [W]; split_ifs <;> simp
    _ ≤ ∑' n : Fin j → ℕ, H n := statIncrement_weighted_sum_le hk hm N hpos hA_lt hW_nn hH_sum
    _ ≤ ∑' n : Fin j → ℕ, (Cfib * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
          A ^ ((j : ℝ) / (k : ℝ))) * (1 / 2 : ℝ) ^ (∑ i, n i) :=
        hH_sum.tsum_le_tsum hH_le (hhalf_s.mul_left _)
    _ = _ := by rw [tsum_mul_left, hhalf_t]; ring

end Papers.arxiv_2606_06916
