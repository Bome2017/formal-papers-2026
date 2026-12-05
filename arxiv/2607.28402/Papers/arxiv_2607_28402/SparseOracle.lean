module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.Separators
public import Papers.arxiv_2607_28402.SparseToffoli
public import Papers.arxiv_2607_28402.SparseMembership
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Boolean Oracle Tradeoff (`arXiv:2607.28402`, §1.1 & §6.1)

This module formalizes `thm_sparse_tradeoff` (`thm:sparse_tradeoff`, `main.tex:86-88, 501-512`)
together with shared batching and logarithmic helpers reused in `SparseOracleImproved`:

* `thm_sparse_tradeoff` — size `O(n² log d + nd / log(log d + m / n))` and depth
  `O(n² log n log d / (n + m) + log n + nd / m)` with `Θ(log n + log d) ≤ m ≤ Θ(nd / log d)`
  clean ancillas
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

/-! ### Elementary logarithmic and batching helpers -/

/-- Upper bound `⌈log₂ k⌉ ≤ log₂ k + 1` for `k ≥ 2`. -/
theorem nat_clog_le_logb_add_one_so {k : ℕ} (hk : 2 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  have hgt : 0 < Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
  have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
    have hnot : ¬ k ≤ 2 ^ (Nat.clog 2 k - 1) :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp (by omega)
    omega
  have hR : ((2 : ℝ) ^ (Nat.clog 2 k - 1)) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hlt
  have hlog : ((Nat.clog 2 k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
    exact_mod_cast hR
  have hcast : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
    rw [Nat.cast_sub hgt, Nat.cast_one]
  linarith

/-- Lower bound `2 ≤ ⌈log₂ d⌉` for `d ≥ 4`. -/
theorem two_le_clog_of_four_le {d : ℕ} (hd : 4 ≤ d) : 2 ≤ Nat.clog 2 d := by
  by_contra hlt
  have hle1 : Nat.clog 2 d ≤ 1 := by omega
  have hd2 : d ≤ 2 ^ 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp hle1
  omega

/-- Elementary bound `(log₂ x)² ≤ 16 x` for `x ≥ 1`. -/
theorem logb_sq_le_16_mul {x : ℝ} (hx : 1 ≤ x) :
    (Real.logb 2 x) ^ 2 ≤ 16 * x := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.logb 2 x ≤ 2 * Real.log x := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hexp : Real.log x / 2 ≤ Real.exp (Real.log x / 2) := by
    linarith [Real.add_one_le_exp (Real.log x / 2)]
  have hsq : (Real.log x / 2) ^ 2 ≤ x := by
    calc (Real.log x / 2) ^ 2
        ≤ (Real.exp (Real.log x / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hexp 2
      _ = Real.exp (2 * (Real.log x / 2)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (Real.log x) := by ring_nf
      _ = x := Real.exp_log hx_pos
  have hlogb_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hpow : (Real.logb 2 x) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
    pow_le_pow_left₀ hlogb_nn hlog2_le 2
  linarith [show (2 * Real.log x) ^ 2 = 16 * (Real.log x / 2) ^ 2 by ring]

/-- Elementary bound `(log₂ x)³ ≤ 216 x` for `x ≥ 1`. -/
theorem logb_cube_le_mul {x : ℝ} (hx : 1 ≤ x) :
    (Real.logb 2 x) ^ 3 ≤ 216 * x := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.logb 2 x ≤ 2 * Real.log x := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hexp : Real.log x / 3 ≤ Real.exp (Real.log x / 3) := by
    linarith [Real.add_one_le_exp (Real.log x / 3)]
  have hcube : (Real.log x / 3) ^ 3 ≤ x := by
    calc (Real.log x / 3) ^ 3
        ≤ (Real.exp (Real.log x / 3)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hexp 3
      _ = Real.exp (3 * (Real.log x / 3)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (Real.log x) := by ring_nf
      _ = x := Real.exp_log hx_pos
  have hlogb_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hpow : (Real.logb 2 x) ^ 3 ≤ (2 * Real.log x) ^ 3 :=
    pow_le_pow_left₀ hlogb_nn hlog2_le 3
  linarith [show (2 * Real.log x) ^ 3 = 216 * (Real.log x / 3) ^ 3 by ring]

private lemma r_sq_le_four_mul_two_pow (r : ℕ) : r ^ 2 ≤ 4 * 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    by_cases hr : r ≤ 3
    · interval_cases r <;> norm_num
    · have h1 : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
      calc (r + 1) ^ 2 ≤ 2 * r ^ 2 := h1
        _ ≤ 2 * (4 * 2 ^ r) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (r + 1) := by ring

/-- For a sparse Boolean function on `X`, `f x = decide (x ∈ X)`. -/
theorem sparse_eq_decide {n : ℕ} {X : Finset (Fin n → Bool)} {f : (Fin n → Bool) → Bool}
    (hf : IsSparseBooleanFun X f) (x : Fin n → Bool) : f x = decide (x ∈ X) := by
  rw [isSparseBooleanFun_iff] at hf
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← hf, Finset.mem_filter]
  simp

/-- Ceiling division satisfies `⌈κ / μ⌉ ≤ κ` for `κ, μ ≥ 1`. -/
theorem ceil_div_le_self {κ μ : ℕ} (hκ : 1 ≤ κ) (hμ : 1 ≤ μ) :
    (κ + μ - 1) / μ ≤ κ := by
  have hprod : κ + μ - 1 ≤ κ * μ := by
    have h1 : (κ - 1) * 1 ≤ (κ - 1) * μ := Nat.mul_le_mul_left (κ - 1) hμ
    have h2 : κ * μ = (κ - 1) * μ + μ := by
      calc κ * μ = ((κ - 1) + 1) * μ := by rw [Nat.sub_add_cancel hκ]
        _ = (κ - 1) * μ + μ := by ring
    omega
  exact (Nat.div_le_div_right (c := μ) hprod).trans_eq (Nat.mul_div_cancel κ (by omega))

/-- Shared logarithmic denominator comparison for sparse-oracle batching. -/
theorem sparse_log_ratio_bounds {n d m m_o r μ : ℕ}
    (hn : 2 ≤ n) (hd : 4 ≤ d) (hr : 2 ≤ r) (hμ : 1 ≤ μ) (hμ_le : μ ≤ n + 1)
    (hmo_ge_34 : 3 * m ≤ 4 * m_o) (hμ_mul_r2 : μ * (r + 2) ≤ m_o)
    (hr_lb : Real.logb 2 (d : ℝ) ≤ (r : ℝ)) :
    (1 : ℝ) ≤ Real.logb 2 ((m_o : ℝ) / (μ : ℝ)) ∧
    Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) ≤
      4 * Real.logb 2 ((m_o : ℝ) / (μ : ℝ)) ∧
    0 < Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hmo_ge2μ : 2 * μ ≤ m_o := by
    have : 2 * μ ≤ μ * (r + 2) := by
      have : 2 ≤ r + 2 := by omega
      calc 2 * μ = μ * 2 := by ring
        _ ≤ μ * (r + 2) := Nat.mul_le_mul_left μ this
    omega
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hd
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((m_o : ℝ) / (μ : ℝ)) := by
    have hmo_pos : (0 : ℝ) < (m_o : ℝ) := by exact_mod_cast (by omega : 0 < m_o)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
    rw [le_div_iff₀ hμ_pos]; exact_mod_cast hmo_ge2μ
  have h1 : Real.logb 2 (d : ℝ) ≤ (m_o : ℝ) / (μ : ℝ) := by
    rw [le_div_iff₀ hμ_pos]
    have hμr_le : μ * r ≤ m_o := (Nat.mul_le_mul_left μ (by omega : r ≤ r + 2)).trans hμ_mul_r2
    have hμr_R : (μ : ℝ) * (r : ℝ) ≤ (m_o : ℝ) := by exact_mod_cast hμr_le
    have hmul : Real.logb 2 (d : ℝ) * (μ : ℝ) ≤ (r : ℝ) * (μ : ℝ) :=
      mul_le_mul_of_nonneg_right hr_lb (le_of_lt hμ_pos)
    linarith only [hmul, hμr_R]
  have h2 : (m : ℝ) / (n : ℝ) ≤ 4 * ((m_o : ℝ) / (μ : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hn_pos hμ_pos]
    have hμ2n : (μ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : μ ≤ 2 * n)
    have hm34 : 3 * (m : ℝ) ≤ 4 * (m_o : ℝ) := by exact_mod_cast hmo_ge_34
    have hstep1 : (m : ℝ) * (μ : ℝ) ≤ (m : ℝ) * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hμ2n (by positivity)
    have hstep2 : 3 * ((m : ℝ) * (2 * (n : ℝ))) ≤ 3 * (4 * (m_o : ℝ) * (n : ℝ)) := by
      have : 3 * (m : ℝ) * (2 * (n : ℝ)) ≤ 4 * (m_o : ℝ) * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hm34 (by positivity)
      have hmo_nn : (0 : ℝ) ≤ (m_o : ℝ) * (n : ℝ) := by positivity
      linarith only [this, hmo_nn]
    linarith only [hstep1, hstep2]
  have hsum : Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ) ≤ 8 * ((m_o : ℝ) / (μ : ℝ)) := by
    have hnn : 0 ≤ (m_o : ℝ) / (μ : ℝ) := by positivity
    linarith only [h1, h2, hnn]
  have hlog_cmp : Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) ≤
      4 * Real.logb 2 ((m_o : ℝ) / (μ : ℝ)) := by
    have hpos_lhs : 0 < Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ) := by positivity
    have hpos_rat : 0 < (m_o : ℝ) / (μ : ℝ) := by
      have : (0 : ℝ) < (m_o : ℝ) := by exact_mod_cast (by omega : 0 < m_o)
      positivity
    calc Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))
        ≤ Real.logb 2 (8 * ((m_o : ℝ) / (μ : ℝ))) :=
          Real.logb_le_logb_of_le (by norm_num) hpos_lhs hsum
      _ = Real.logb 2 8 + Real.logb 2 ((m_o : ℝ) / (μ : ℝ)) :=
          Real.logb_mul (by norm_num) (ne_of_gt hpos_rat)
      _ = 3 + Real.logb 2 ((m_o : ℝ) / (μ : ℝ)) := by
          have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ 4 * Real.logb 2 ((m_o : ℝ) / (μ : ℝ)) := by linarith only [hlog_ge1]
  have hlog_pos : 0 < Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by
    have hge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ) := by
      have : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
      linarith only [hlogd_ge2, this]
    have h1' : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hge2])]
      norm_num; exact hge2
    linarith only [h1']
  exact ⟨hlog_ge1, hlog_cmp, hlog_pos⟩

/-- Helper: group `κ` hash functions into `ν = ⌈κ / μ⌉` batches of size `μ` (padding the tail with
`H 0`), preserving exact conjunction of `[H_k(x) ∈ Y_k]`. -/
def batchHash {κ μ r l : ℕ} (hκ : 0 < κ) (H : Fin κ → Fin r → Fin l → Bool)
    (j : Fin ((κ + μ - 1) / μ)) (s : Fin μ) : Fin r → Fin l → Bool :=
  if h : j.val * μ + s.val < κ then H ⟨j.val * μ + s.val, h⟩ else H ⟨0, hκ⟩

/-- Row-weight bound transfers to `batchHash`. -/
theorem rowWeight_batchHash {κ μ r l w : ℕ} (hκ : 0 < κ) (H : Fin κ → Fin r → Fin l → Bool)
    (hrow : ∀ j p, rowWeight (H j p) ≤ w) (j : Fin ((κ + μ - 1) / μ)) (s : Fin μ) (p : Fin r) :
    rowWeight (batchHash hκ H j s p) ≤ w := by
  dsimp only [batchHash]
  split_ifs <;> exact hrow _ p

/-- Batch target sets paired with `batchHash`. -/
def batchSet {κ μ r : ℕ} (hκ : 0 < κ) (Y : Fin κ → Finset (Fin r → Bool))
    (j : Fin ((κ + μ - 1) / μ)) (s : Fin μ) : Finset (Fin r → Bool) :=
  if h : j.val * μ + s.val < κ then Y ⟨j.val * μ + s.val, h⟩ else Y ⟨0, hκ⟩

/-- Batched membership conjunction equals full conjunction over `Fin κ`. -/
theorem finAll_batch_iff {κ μ r l : ℕ} (hκ : 0 < κ) (hμ : 1 ≤ μ)
    (H : Fin κ → Fin r → Fin l → Bool) (Y : Fin κ → Finset (Fin r → Bool)) (x : Fin l → Bool) :
    (finAll fun j : Fin ((κ + μ - 1) / μ) =>
        finAll fun s : Fin μ => decide (linearHash (batchHash hκ H j s) x ∈ batchSet hκ Y j s)) =
      decide (∀ k : Fin κ, linearHash (H k) x ∈ Y k) := by
  apply Bool.eq_iff_iff.mpr
  rw [finAll_eq_true_iff, decide_eq_true_eq]
  constructor
  · intro hall k
    have hdiv_lt : k.val / μ < (κ + μ - 1) / μ := by
      have hle : k.val + μ ≤ κ + μ - 1 := by have := k.isLt; omega
      have h1 : k.val / μ + 1 = (k.val + μ) / μ := (Nat.add_div_right k.val (by omega)).symm
      have h2 := Nat.div_le_div_right (c := μ) hle
      omega
    have hmod_lt : k.val % μ < μ := Nat.mod_lt k.val (by omega)
    have hjs := (finAll_eq_true_iff _).mp (hall ⟨k.val / μ, hdiv_lt⟩) ⟨k.val % μ, hmod_lt⟩
    have hidx : (k.val / μ) * μ + k.val % μ = k.val := by
      rw [mul_comm]; exact Nat.div_add_mod k.val μ
    have hlt : (k.val / μ) * μ + k.val % μ < κ := by have := k.isLt; omega
    have hkf : (⟨(k.val / μ) * μ + k.val % μ, hlt⟩ : Fin κ) = k := Fin.ext hidx
    simp only [batchHash, batchSet, hlt, ↓reduceDIte, decide_eq_true_eq] at hjs
    rwa [hkf] at hjs
  · intro hall j
    rw [finAll_eq_true_iff]; intro s
    simp only [batchHash, batchSet]
    split_ifs with h
    · exact decide_eq_true (hall ⟨j.val * μ + s.val, h⟩)
    · exact decide_eq_true (hall ⟨0, hκ⟩)

/-! ### Factored arithmetic helpers for `thm_sparse_tradeoff` -/

/-- Upper bound on per-batch ancilla budget `m_o` for `lem_sparse_membership_rich_anc*`. -/
theorem sparse_mo_ub_helper {n d m m_o r : ℕ} {c_max : ℝ}
    (hn : 2 ≤ n) (hd : 4 ≤ d) (hr : 2 ≤ r) (hc : 0 < c_max) (hmo_le_m : m_o ≤ m)
    (hmo_ge_r2 : 2 * (r + 2) ≤ m_o)
    (hm_ub : (m : ℝ) ≤ c_max * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (d : ℝ)))
    (K : ℝ) (hr_ub : (r : ℝ) ≤ K * Real.logb 2 (d : ℝ))
    (h2r_ge : K * (d : ℝ) ≤ 2 * (2 : ℝ) ^ r) :
    let κ := n + 1
    let μ := min κ (m_o / (r + 2))
    (m_o : ℝ) ≤ max 16 (2 * c_max) * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) := by
  intro κ μ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hd
  have hμ_ge1 : 1 ≤ μ := le_min (by omega) (Nat.div_pos (by omega) (by omega))
  by_cases hcase : m_o / (r + 2) ≤ κ
  · have hμeq : μ = m_o / (r + 2) := min_eq_right hcase
    have hdm : m_o < (μ + 1) * (r + 2) := by
      have := Nat.lt_div_mul_add (a := m_o) (b := r + 2) (by omega)
      rw [← hμeq] at this; nlinarith
    have hmo_4 : m_o ≤ 4 * μ * r := by nlinarith
    have h4r : (4 * (r : ℝ)) ≤ 16 * ((2 : ℝ) ^ r / (r : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hr_pos]
      have hsq : (r : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ r := by exact_mod_cast r_sq_le_four_mul_two_pow r
      nlinarith [sq (r : ℝ)]
    have hmo_R : (m_o : ℝ) ≤ (μ : ℝ) * (4 * (r : ℝ)) := by
      have : (m_o : ℝ) ≤ 4 * (μ : ℝ) * (r : ℝ) := by exact_mod_cast hmo_4
      linarith only [this]
    calc (m_o : ℝ) ≤ (μ : ℝ) * (16 * ((2 : ℝ) ^ r / (r : ℝ))) :=
          hmo_R.trans (mul_le_mul_of_nonneg_left h4r (by positivity))
      _ = 16 * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) := by ring
      _ ≤ max 16 (2 * c_max) * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hμeq : μ = κ := min_eq_left (by omega)
    have hmo_m : (m_o : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmo_le_m
    have hn_le_μ : (n : ℝ) ≤ (μ : ℝ) := by
      rw [hμeq]; exact_mod_cast (by omega : n ≤ n + 1)
    have hfrac : ((n : ℝ) * (d : ℝ)) / Real.logb 2 (d : ℝ) ≤
        2 * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith only [hlogd_ge2]) hr_pos]
      have h1 : (n : ℝ) * (d : ℝ) * (r : ℝ) ≤
          (μ : ℝ) * (d : ℝ) * (K * Real.logb 2 (d : ℝ)) := by
        have hnd : (n : ℝ) * (d : ℝ) ≤ (μ : ℝ) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hn_le_μ (le_of_lt hd_pos)
        exact mul_le_mul hnd hr_ub (by positivity) (by positivity)
      have h2 : (μ : ℝ) * (d : ℝ) * (K * Real.logb 2 (d : ℝ)) ≤
          2 * ((μ : ℝ) * (2 : ℝ) ^ r) * Real.logb 2 (d : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h2r_ge
          (by positivity : 0 ≤ (μ : ℝ) * Real.logb 2 (d : ℝ))
        linarith only [hmul]
      exact h1.trans h2
    calc (m_o : ℝ) ≤ (m : ℝ) := hmo_m
      _ ≤ c_max * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (d : ℝ)) := hm_ub
      _ ≤ c_max * (2 * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hfrac (le_of_lt hc)
      _ = (2 * c_max) * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) := by ring
      _ ≤ max 16 (2 * c_max) * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem sparse_base_size_bound {n d m m_o r μ ν C_len : ℕ} {C_ms : ℝ}
    (hn : 2 ≤ n) (hd : 4 ≤ d) (hr : 2 ≤ r) (hμ : 1 ≤ μ) (hν : 1 ≤ ν)
    (hμ_le : μ ≤ n + 1) (hν_le : ν ≤ n + 1) (hνμ_le : ν * μ ≤ 4 * n)
    (hmo_ge_34 : 3 * m ≤ 4 * m_o) (hμ_mul_r2 : μ * (r + 2) ≤ m_o)
    (hCms : 0 < C_ms)
    (hr_ub : (r : ℝ) ≤ 3 * Real.logb 2 (d : ℝ)) (hr_lb : Real.logb 2 (d : ℝ) ≤ (r : ℝ))
    (h2r_le : (2 : ℝ) ^ r ≤ 4 * (d : ℝ))
    (hLen : (C_len : ℝ) ≤
      4 * ((ν : ℝ) * (C_ms * ((μ : ℝ) * (n : ℝ) * (r : ℝ) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))))) +
      (ν : ℝ) * (326 * (Nat.clog 2 ν : ℝ) + 460) + 3) :
    (C_len : ℝ) ≤ (256 * C_ms + 3000) *
      ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ) +
        ((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hd
  obtain ⟨hlog_ge1, hlog_cmp, hlog_tgt_pos⟩ :=
    sparse_log_ratio_bounds hn hd hr hμ hμ_le hmo_ge_34 hμ_mul_r2 hr_lb
  have hνμ_R : (ν : ℝ) * (μ : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hνμ_le
  have hT1 : (ν : ℝ) * ((μ : ℝ) * (n : ℝ) * (r : ℝ)) ≤
      12 * ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) := by
    have hmul := mul_le_mul hνμ_R hr_ub (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hn_pos)
    linarith only [hmul2]
  have hT2 : (ν : ℝ) * (((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))) ≤
      64 * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))) := by
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith only [hlog_ge1]) hlog_tgt_pos]
    have hnum : (ν : ℝ) * ((μ : ℝ) * (2 : ℝ) ^ r) ≤ 16 * ((n : ℝ) * (d : ℝ)) := by
      have hmul := mul_le_mul hνμ_R h2r_le (by positivity) (by positivity)
      linarith only [hmul]
    have hmul := mul_le_mul hnum hlog_cmp (le_of_lt hlog_tgt_pos) (by positivity)
    linarith only [hmul]
  have hTof : (ν : ℝ) * (326 * (Nat.clog 2 ν : ℝ) + 460) + 3 ≤
      3000 * ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) := by
    have hν2n : (ν : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : ν ≤ 2 * n)
    have hclog_le : (Nat.clog 2 ν : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : Nat.clog 2 ν ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 hν_le
      have h2 : Nat.clog 2 (n + 1) ≤ n + 1 :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
      exact_mod_cast (by omega : Nat.clog 2 ν ≤ 2 * n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (ν : ℝ) * (326 * (Nat.clog 2 ν : ℝ) + 460) ≤
        (2 * (n : ℝ)) * (326 * (2 * (n : ℝ)) + 460) :=
      mul_le_mul hν2n (by linarith only [hclog_le]) (by positivity) (by positivity)
    have h2 : (2 * (n : ℝ)) * (326 * (2 * (n : ℝ)) + 460) + 3 ≤ 3000 * ((n : ℝ) ^ 2 * 2) := by
      nlinarith only [hn2]
    have h3 : 3000 * ((n : ℝ) ^ 2 * 2) ≤ 3000 * ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlogd_ge2 (by positivity : 0 ≤ 3000 * (n : ℝ) ^ 2)
      linarith only [this]
    linarith only [h1, h2, h3]
  have hnn1 : 0 ≤ (n : ℝ) ^ 2 * Real.logb 2 (d : ℝ) := by positivity
  have hnn2 : 0 ≤ ((n : ℝ) * (d : ℝ)) /
      Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)) := by positivity
  have hStep : 4 * ((ν : ℝ) * (C_ms * ((μ : ℝ) * (n : ℝ) * (r : ℝ) +
      ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))))) ≤
      4 * C_ms * (12 * ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) +
        64 * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)))) := by
    have hsum : (ν : ℝ) * ((μ : ℝ) * (n : ℝ) * (r : ℝ) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))) ≤
        12 * ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) +
        64 * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))) := by
      linarith only [hT1, hT2]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4 * C_ms)
    linarith only [hmul]
  have hExpand : 4 * C_ms * (12 * ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) +
      64 * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ)))) ≤
      256 * C_ms * ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ) +
        ((n : ℝ) * (d : ℝ)) / Real.logb 2 (Real.logb 2 (d : ℝ) + (m : ℝ) / (n : ℝ))) := by
    have : 0 ≤ C_ms * ((n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) := by positivity
    linarith only [this]
  linarith only [hLen, hStep, hExpand, hTof, hnn2]

private theorem sparse_base_depth_bound {n d m m_o r C_dep : ℕ} {c_max C_md : ℝ}
    (hn : 2 ≤ n) (hd : 4 ≤ d) (hr : 2 ≤ r) (hc : 0 < c_max) (hCmd : 0 < C_md)
    (hm_pos_nat : 0 < m) (hmo_ge_34 : 3 * m ≤ 4 * m_o) (hmo_ge_r2 : 2 * (r + 2) ≤ m_o)
    (hm_ub : (m : ℝ) ≤ c_max * (((n : ℝ) * (d : ℝ)) / Real.logb 2 (d : ℝ)))
    (hr_ub : (r : ℝ) ≤ 3 * Real.logb 2 (d : ℝ)) (h2r_le : (2 : ℝ) ^ r ≤ 4 * (d : ℝ))
    (hDep : let κ := n + 1; let μ := min κ (m_o / (r + 2)); let ν := (κ + μ - 1) / μ
      (C_dep : ℝ) ≤
        4 * ((ν : ℝ) * (C_md * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
            ((n : ℝ) + (m_o : ℝ)) +
          ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
          Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))))) +
        (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3) :
    (C_dep : ℝ) ≤ (6000 * C_md * (1 + c_max) + 250000) *
      (((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) / ((n : ℝ) + (m : ℝ)) +
        Real.logb 2 (n : ℝ) + ((n : ℝ) * (d : ℝ)) / (m : ℝ)) := by
  let κ := n + 1
  let μ := min κ (m_o / (r + 2))
  let ν := (κ + μ - 1) / μ
  have hDep' : (C_dep : ℝ) ≤
      4 * ((ν : ℝ) * (C_md * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
          ((n : ℝ) + (m_o : ℝ)) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
        Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))))) +
      (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3 := hDep
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hmo_pos : (0 : ℝ) < (m_o : ℝ) := by exact_mod_cast (by omega : 0 < m_o)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]; norm_num; exact_mod_cast hn
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hd
  have hμ_ge1 : 1 ≤ μ := le_min (by omega) (Nat.div_pos (by omega) (by omega))
  have hμ_le_κ : μ ≤ κ := min_le_left _ _
  have hν_ge1 : 1 ≤ ν := Nat.div_pos (by omega) (by omega)
  have hν_le_κ : ν ≤ κ := ceil_div_le_self (by omega) hμ_ge1
  have hνμ_le : ν * μ ≤ 4 * n := by
    have h1 : ν * μ ≤ κ + μ - 1 := Nat.div_mul_le_self _ _
    dsimp only [κ] at h1; omega
  have hνμ_R : (ν : ℝ) * (μ : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hνμ_le
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hm34 : 3 * (m : ℝ) ≤ 4 * (m_o : ℝ) := by exact_mod_cast hmo_ge_34
  let A : ℝ := ((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) / ((n : ℝ) + (m : ℝ))
  let B : ℝ := ((n : ℝ) * (d : ℝ)) / (m : ℝ)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hD1 : (ν : ℝ) * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
        ((n : ℝ) + (m_o : ℝ))) ≤ 16 * A := by
    dsimp only [A]
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hdenom : (n : ℝ) + (m : ℝ) ≤ (4 / 3) * ((n : ℝ) + (m_o : ℝ)) := by
      linarith only [hm34, hn_pos]
    have hnum : (ν : ℝ) * ((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) ≤
        12 * ((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ)) := by
      have hmul1 := mul_le_mul hνμ_R hr_ub (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul1
        (by positivity : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ))
      linarith only [hmul2]
    have hmul := mul_le_mul hnum hdenom (by positivity) (by positivity)
    linarith only [hmul]
  have hD2 : (ν : ℝ) * (((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ)) ≤ 22 * B := by
    dsimp only [B]
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hmo_pos hm_pos]
    have hnum : (ν : ℝ) * ((μ : ℝ) * (2 : ℝ) ^ r) ≤ 16 * ((n : ℝ) * (d : ℝ)) := by
      have hmul := mul_le_mul hνμ_R h2r_le (by positivity) (by positivity)
      linarith only [hmul]
    have hmul := mul_le_mul hnum (by linarith only [hm34] : (m : ℝ) ≤ (4 / 3) * (m_o : ℝ))
      (le_of_lt hm_pos) (by positivity)
    have hnn : 0 ≤ (n : ℝ) * (d : ℝ) * (m_o : ℝ) := by positivity
    linarith only [hmul, hnn]
  have hlog_μnr : Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ)) ≤
      5 * Real.logb 2 (n : ℝ) + Real.logb 2 (d : ℝ) := by
    have hμ2n : (μ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : μ ≤ 2 * n)
    have hle : (μ : ℝ) * (n : ℝ) * (r : ℝ) ≤ 6 * (n : ℝ) ^ 2 * Real.logb 2 (d : ℝ) := by
      have h1 := mul_le_mul hμ2n hr_ub (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
      linarith only [h2]
    have hlog6 : Real.logb 2 (6 : ℝ) ≤ 3 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    have hlog_logd : Real.logb 2 (Real.logb 2 (d : ℝ)) ≤ Real.logb 2 (d : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith only [hlogd_ge2])]
      have : Real.logb 2 (d : ℝ) ≤ (d : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos]
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := d))
      rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos]; exact this
    calc Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))
        ≤ Real.logb 2 (6 * (n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = Real.logb 2 (6 * (n : ℝ) ^ 2) + Real.logb 2 (Real.logb 2 (d : ℝ)) :=
          Real.logb_mul (by positivity) (by linarith only [hlogd_ge2])
      _ = Real.logb 2 6 + Real.logb 2 ((n : ℝ) ^ 2) + Real.logb 2 (Real.logb 2 (d : ℝ)) := by
          rw [Real.logb_mul (by norm_num) (by positivity)]
      _ = Real.logb 2 6 + 2 * Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (d : ℝ)) := by
          rw [Real.logb_pow]; norm_num
      _ ≤ 5 * Real.logb 2 (n : ℝ) + Real.logb 2 (d : ℝ) := by
          linarith only [hlog6, hlogn_ge1, hlog_logd]
  have hν_m_or_1 : ν = 1 ∨ (ν : ℝ) * (m : ℝ) ≤ 48 * ((n : ℝ) * Real.logb 2 (d : ℝ)) := by
    by_cases hν1 : ν = 1
    · exact Or.inl hν1
    · right
      have hμ_lt_κ : μ < κ := by
        by_contra hge
        have hμeq : μ = κ := by omega
        have : ν = 1 := by
          dsimp only [ν]; rw [hμeq]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
        exact hν1 this
      have hμeq : μ = m_o / (r + 2) := by
        dsimp only [μ] at hμ_lt_κ ⊢
        by_cases h : κ ≤ m_o / (r + 2)
        · rw [min_eq_left h] at hμ_lt_κ; omega
        · exact min_eq_right (by omega)
      have hdm : m_o < (μ + 1) * (r + 2) := by
        have := Nat.lt_div_mul_add (a := m_o) (b := r + 2) (by omega)
        rw [← hμeq] at this; nlinarith
      have hmo_4 : m_o ≤ 4 * μ * r := by nlinarith
      have hνμ_3n : (ν : ℝ) * (μ : ℝ) ≤ 3 * (n : ℝ) := by
        have h1' : ν * μ ≤ κ + μ - 1 := Nat.div_mul_le_self _ _
        have : ν * μ ≤ 3 * n := by dsimp only [κ] at h1' hμ_lt_κ; omega
        exact_mod_cast this
      have h1 : (ν : ℝ) * (m_o : ℝ) ≤ 4 * ((ν : ℝ) * (μ : ℝ)) * (r : ℝ) := by
        have : ν * m_o ≤ 4 * (ν * μ) * r := by
          have := Nat.mul_le_mul_left ν hmo_4
          linarith only [this]
        exact_mod_cast this
      have h2 : 4 * ((ν : ℝ) * (μ : ℝ)) * (r : ℝ) ≤ 36 * ((n : ℝ) * Real.logb 2 (d : ℝ)) := by
        have hmul := mul_le_mul hνμ_3n hr_ub (by positivity) (by positivity)
        linarith only [hmul]
      have h3 : 3 * ((ν : ℝ) * (m : ℝ)) ≤ 4 * ((ν : ℝ) * (m_o : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hm34 (le_of_lt hν_pos)
        linarith only [this]
      linarith only [h1, h2, h3]
  have hν_logn : (ν : ℝ) * Real.logb 2 (n : ℝ) ≤ 100 * A + Real.logb 2 (n : ℝ) := by
    rcases hν_m_or_1 with hν1 | hνm
    · rw [hν1, Nat.cast_one, one_mul]; linarith only [hA_nn]
    · by_cases hmn : m ≤ n
      · have hν2n : (ν : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : ν ≤ 2 * n)
        have hnm : (n : ℝ) + (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * n)
        have hbound : (ν : ℝ) * Real.logb 2 (n : ℝ) ≤ 4 * A := by
          dsimp only [A]
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have h1 := mul_le_mul hν2n hnm (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.logb 2 (n : ℝ))
          have heq : 2 * (n : ℝ) * (2 * (n : ℝ)) * Real.logb 2 (n : ℝ) =
              4 * ((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) := by ring
          have h3 : (n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * 1 ≤
              (n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith only [hlogd_ge2]) (by positivity)
          linarith only [h2, heq, h3]
        linarith only [hbound, hA_nn, hlogn_ge1]
      · have hnm : (n : ℝ) + (m : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * m)
        have hbound : (ν : ℝ) * Real.logb 2 (n : ℝ) ≤ 96 * A := by
          dsimp only [A]
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have h1 : (ν : ℝ) * ((n : ℝ) + (m : ℝ)) ≤ 96 * ((n : ℝ) * Real.logb 2 (d : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hnm (le_of_lt hν_pos)
            linarith only [this, hνm]
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.logb 2 (n : ℝ))
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have h3 : (n : ℝ) * Real.logb 2 (d : ℝ) * Real.logb 2 (n : ℝ) ≤
              (n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ) := by
            have := mul_le_mul_of_nonneg_left hn1
              (by positivity : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) * Real.logb 2 (d : ℝ))
            linarith only [this]
          linarith only [h2, h3]
        linarith only [hbound, hA_nn, hlogn_ge1]
  have hν_logd : (ν : ℝ) * Real.logb 2 (d : ℝ) ≤ (c_max + 768) * B := by
    dsimp only [B]
    rcases hν_m_or_1 with hν1 | hνm
    · rw [hν1, Nat.cast_one, one_mul]
      have h1 : Real.logb 2 (d : ℝ) ≤ c_max * (((n : ℝ) * (d : ℝ)) / (m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hm_pos]
        have hm_ub' : (m : ℝ) ≤ c_max * ((n : ℝ) * (d : ℝ)) / Real.logb 2 (d : ℝ) := by
          rw [← mul_div_assoc']; exact hm_ub
        have hmul : (m : ℝ) * Real.logb 2 (d : ℝ) ≤ c_max * ((n : ℝ) * (d : ℝ)) :=
          (le_div_iff₀ (by linarith only [hlogd_ge2] : 0 < Real.logb 2 (d : ℝ))).mp hm_ub'
        linarith only [hmul]
      have hnn : 0 ≤ ((n : ℝ) * (d : ℝ)) / (m : ℝ) := by positivity
      linarith only [h1, hnn]
    · rw [mul_div_assoc', le_div_iff₀ hm_pos]
      have hsq : (Real.logb 2 (d : ℝ)) ^ 2 ≤ 16 * (d : ℝ) :=
        logb_sq_le_16_mul (by exact_mod_cast (by omega : 1 ≤ d))
      have h1 : (ν : ℝ) * (m : ℝ) * Real.logb 2 (d : ℝ) ≤
          48 * (n : ℝ) * (Real.logb 2 (d : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hνm (by linarith only [hlogd_ge2])
        linarith only [this]
      have h2 : 48 * (n : ℝ) * (Real.logb 2 (d : ℝ)) ^ 2 ≤ 768 * ((n : ℝ) * (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 48 * (n : ℝ))
        linarith only [this]
      have hnn : 0 ≤ c_max * ((n : ℝ) * (d : ℝ)) := by positivity
      linarith only [h1, h2, hnn]
  have hD3 : (ν : ℝ) * Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ)) ≤
      500 * A + 5 * Real.logb 2 (n : ℝ) + (c_max + 768) * B := by
    have hmul := mul_le_mul_of_nonneg_left hlog_μnr (le_of_lt hν_pos)
    linarith only [hmul, hν_logn, hν_logd]
  have hclog_ν : (Nat.clog 2 ν : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 1 := by
    have h1 : (Nat.clog 2 ν : ℝ) ≤ (Nat.clog 2 κ : ℝ) := by
      exact_mod_cast Nat.clog_mono_right 2 hν_le_κ
    have h3 := nat_clog_le_logb_add_one_so (k := κ) (by dsimp only [κ]; omega)
    have hκ2n : (κ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by dsimp only [κ]; omega : κ ≤ 2 * n)
    have hlogκ : Real.logb 2 (κ : ℝ) ≤ 1 + Real.logb 2 (n : ℝ) := by
      calc Real.logb 2 (κ : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < κ)) hκ2n
        _ = 1 + Real.logb 2 (n : ℝ) := by
            rw [Real.logb_mul (by norm_num) (ne_of_gt hn_pos), Real.logb_self_eq_one (by norm_num)]
    linarith only [h1, h3, hlogκ, hlogn_ge1]
  have hTof : (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3 ≤
      250000 * (A + Real.logb 2 (n : ℝ) + B) := by
    have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge1
    have h1 : 322 * (Nat.clog 2 ν : ℝ) + 1100 ≤ 2100 * Real.logb 2 (n : ℝ) := by
      linarith only [hclog_ν, hlogn_ge1]
    have h2 : (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) ≤
        2100 * ((ν : ℝ) * Real.logb 2 (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hν_pos)
      linarith only [this]
    have h3 : (3 : ℝ) ≤ 3 * ((ν : ℝ) * Real.logb 2 (n : ℝ)) := by
      have := mul_le_mul hν1 hlogn_ge1 (by norm_num) (by positivity)
      linarith only [this]
    linarith only [h2, h3, hν_logn, hA_nn, hB_nn, hlogn_ge1]
  have hMain : 4 * ((ν : ℝ) * (C_md * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
        ((n : ℝ) + (m_o : ℝ)) +
      ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
      Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))))) ≤
      6000 * C_md * (1 + c_max) * (A + Real.logb 2 (n : ℝ) + B) := by
    have hsum : (ν : ℝ) * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
          ((n : ℝ) + (m_o : ℝ)) +
        ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
        Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))) ≤
        1500 * (1 + c_max) * (A + Real.logb 2 (n : ℝ) + B) := by
      have h1 : 516 * A + 5 * Real.logb 2 (n : ℝ) + (c_max + 790) * B ≤
          1500 * (1 + c_max) * (A + Real.logb 2 (n : ℝ) + B) := by
        have hA' : 0 ≤ c_max * A := by positivity
        have hL' : 0 ≤ c_max * Real.logb 2 (n : ℝ) := by positivity
        have hB' : 0 ≤ c_max * B := by positivity
        linarith only [hA_nn, hB_nn, hlogn_ge1, hA', hL', hB']
      linarith only [hD1, hD2, hD3, h1]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4 * C_md)
    linarith only [hmul]
  linarith only [hDep', hMain, hTof]

/-! ### Theorem `thm:sparse_tradeoff` (`main.tex:86-88, 501-512`) -/

/-- **Theorem (`thm:sparse_tradeoff`, `main.tex:86-88, 501-512`)**:
For any upper-bound constant `c_max > 0`, there exist constants `c_min, C_s, C_d > 0` such that any
sparse total Boolean function `f : {0, 1}^n → {0, 1}` (`n ≥ 2`) with true-input set `X = f⁻¹(1)`
of size `d = X.card ≥ 4` and `c_min · (log₂ n + log₂ d) ≤ m ≤ c_max · (nd / log₂ d)` clean
ancillas can be implemented over `nctGateSet` in `O(n² log₂ d + nd / log₂(log₂ d + m / n))` size
and `O(n² log₂ n log₂ d / (n + m) + log₂ n + nd / m)` depth. -/
theorem thm_sparse_tradeoff (c_max : ℝ) (hc : 0 < c_max) :
    ∃ c_min C_s C_d : ℝ, 0 < c_min ∧ 0 < C_s ∧ 0 < C_d ∧
      ∀ (n m : ℕ), 2 ≤ n →
        ∀ (X : Finset (Fin n → Bool)), 4 ≤ X.card →
          c_min * (Real.logb 2 (n : ℝ) + Real.logb 2 (X.card : ℝ)) ≤ (m : ℝ) →
          (m : ℝ) ≤ c_max * (((n : ℝ) * (X.card : ℝ)) / Real.logb 2 (X.card : ℝ)) →
          ∀ f : (Fin n → Bool) → Bool, IsSparseBooleanFun X f →
            ∃ C : Circuit (n + 1 + m),
              Circuit.IsOver nctGateSet C ∧
              ImplementsSparseBooleanOracle f C ∧
              (C.length : ℝ) ≤
                C_s * ((n : ℝ) ^ 2 * Real.logb 2 (X.card : ℝ) +
                  ((n : ℝ) * (X.card : ℝ)) /
                    Real.logb 2 (Real.logb 2 (X.card : ℝ) + (m : ℝ) / (n : ℝ))) ∧
              (circuitDepth C : ℝ) ≤
                C_d * (((n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) * Real.logb 2 (X.card : ℝ)) /
                    ((n : ℝ) + (m : ℝ)) +
                  Real.logb 2 (n : ℝ) + ((n : ℝ) * (X.card : ℝ)) / (m : ℝ)) := by
  let c_max' : ℝ := max 16 (2 * c_max)
  obtain ⟨C_ms, C_md, hCms, hCmd, hMem⟩ := lem_sparse_membership_rich_anc c_max' (by positivity)
  let C_s : ℝ := 256 * C_ms + 3000
  let C_d : ℝ := 6000 * C_md * (1 + c_max) + 250000
  refine ⟨24, C_s, C_d, by norm_num, by positivity, by positivity,
    fun n m hn X hX hm_lb hm_ub f hf => ?_⟩
  let d := X.card
  let κ := n + 1
  let r := Nat.clog 2 d + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]; norm_num; exact_mod_cast hn
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]; norm_num; exact_mod_cast hX
  have hr_ge3 : 3 ≤ r := by
    have := two_le_clog_of_four_le (d := d) hX; dsimp only [r]; omega
  have hr_ub : (r : ℝ) ≤ 3 * Real.logb 2 (d : ℝ) := by
    have h1 := nat_clog_le_logb_add_one_so (k := d) (by omega)
    have h2 : (r : ℝ) = (Nat.clog 2 d : ℝ) + 1 := by dsimp only [r]; push_cast; ring
    linarith only [h1, h2, hlogd_ge2]
  have hr_lb : Real.logb 2 (d : ℝ) ≤ (r : ℝ) := by
    have h1 : d ≤ 2 ^ r := (Nat.le_pow_clog (by omega) d).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp only [r]; omega))
    rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos]; exact_mod_cast h1
  have h2r_le : (2 : ℝ) ^ r ≤ 4 * (d : ℝ) := by
    have hpos : 0 < Nat.clog 2 d := Nat.clog_pos (by omega) (by omega)
    have hlt : 2 ^ (Nat.clog 2 d - 1) < d := by
      have hnot : ¬ d ≤ 2 ^ (Nat.clog 2 d - 1) :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp (by omega)
      omega
    have hpow : 2 ^ r = 4 * 2 ^ (Nat.clog 2 d - 1) := by
      dsimp only [r]
      have : Nat.clog 2 d + 1 = (Nat.clog 2 d - 1) + 2 := by omega
      rw [this, pow_add]; ring
    exact_mod_cast (by omega : 2 ^ r ≤ 4 * d)
  have h2r_ge : 2 * (d : ℝ) ≤ (2 : ℝ) ^ r := by
    have h1 : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by omega) d
    have h2 : 2 * d ≤ 2 ^ r := by dsimp only [r]; rw [pow_succ]; omega
    exact_mod_cast h2
  -- Reserve `k_tof = ⌈log₂ κ⌉ + 3` ancillas for `exists_sparse_toffoli_oracle`.
  let k_tof := Nat.clog 2 κ + 3
  have hk_tof_le : (k_tof : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) := by
    have h1 := nat_clog_le_logb_add_one_so (k := κ) (by dsimp only [κ]; omega)
    have hκ2n : (κ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by dsimp only [κ]; omega : κ ≤ 2 * n)
    have hlogκ : Real.logb 2 (κ : ℝ) ≤ 1 + Real.logb 2 (n : ℝ) := by
      calc Real.logb 2 (κ : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < κ)) hκ2n
        _ = 1 + Real.logb 2 (n : ℝ) := by
            rw [Real.logb_mul (by norm_num) (ne_of_gt hn_pos), Real.logb_self_eq_one (by norm_num)]
    have hkcast : (k_tof : ℝ) = (Nat.clog 2 κ : ℝ) + 3 := by dsimp only [k_tof]; push_cast; ring
    linarith only [h1, hlogκ, hkcast, hlogn_ge1]
  have hm_ge_4k : 4 * k_tof ≤ m := by
    have hR : ((4 * k_tof : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast; linarith only [hk_tof_le, hm_lb, hlogd_ge2]
    exact_mod_cast hR
  let m_o := m - k_tof
  have hm_pos_nat : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith only [hm_lb, hlogn_ge1, hlogd_ge2]
    exact_mod_cast this
  have hmo_ge_34 : 3 * m ≤ 4 * m_o := by dsimp only [m_o]; omega
  have hmo_ge_r2 : 2 * (r + 2) ≤ m_o := by
    have hR : ((2 * (r + 2) : ℕ) : ℝ) ≤ (m_o : ℝ) := by
      have hm_oR : (m_o : ℝ) = (m : ℝ) - (k_tof : ℝ) := by rw [Nat.cast_sub (by omega)]
      push_cast; linarith only [hm_oR, hr_ub, hk_tof_le, hm_lb, hlogn_ge1, hlogd_ge2]
    exact_mod_cast hR
  let μ := min κ (m_o / (r + 2))
  have hμ_ge1 : 1 ≤ μ := le_min (by dsimp only [κ]; omega) (Nat.div_pos (by omega) (by omega))
  have hμ_le_κ : μ ≤ κ := min_le_left _ _
  have hμ_mul_r2 : μ * (r + 2) ≤ m_o :=
    (Nat.mul_le_mul_right (r + 2) (min_le_right _ _)).trans (Nat.div_mul_le_self m_o (r + 2))
  have hμ_lt_mo : μ * (r + 1) < m_o := by
    have : μ * (r + 1) + μ = μ * (r + 2) := by ring
    omega
  have hmo_ub : (m_o : ℝ) ≤ c_max' * ((μ : ℝ) * ((2 : ℝ) ^ r / (r : ℝ))) :=
    sparse_mo_ub_helper hn hX (by omega) hc (by dsimp only [m_o]; omega) hmo_ge_r2 hm_ub
      3 hr_ub (by linarith only [h2r_ge, hd_pos])
  let ν := (κ + μ - 1) / μ
  have hν_ge1 : 1 ≤ ν := Nat.div_pos (by omega) (by omega)
  have hν_le_κ : ν ≤ κ := ceil_div_le_self (by dsimp only [κ]; omega) hμ_ge1
  have hνμ_le : ν * μ ≤ 4 * n := by
    have h1 : ν * μ ≤ κ + μ - 1 := Nat.div_mul_le_self _ _
    dsimp only [κ] at h1; omega
  -- Pick `X`-separating linear hashes from `lem_hash_separator` and build batch oracles.
  obtain ⟨H, hSep⟩ := lem_hash_separator X
  let Y : Fin κ → Finset (Fin r → Bool) := fun j => X.image (linearHash (H j))
  have hSepY : ∀ x : Fin n → Bool, (∀ j : Fin κ, linearHash (H j) x ∈ Y j) ↔ x ∈ X := fun x => by
    have h := hSep x
    constructor
    · intro hall; exact h.mp fun j => by
        rcases Finset.mem_image.mp (hall j) with ⟨y, hy, hyx⟩
        exact ⟨y, hy, hyx.symm⟩
    · intro hx j; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hκ_pos : 0 < κ := by dsimp only [κ]; omega
  have hBatch : ∀ j : Fin ν,
      ∃ Oj : Circuit (n + 1 + m_o),
        Circuit.IsOver nctGateSet Oj ∧
        ImplementsBooleanOracle
          (fun x (_ : Fin 1) =>
            finAll fun s : Fin μ =>
              decide (linearHash (batchHash hκ_pos H j s) x ∈ batchSet hκ_pos Y j s)) Oj ∧
        (Oj.length : ℝ) ≤
          C_ms * ((μ : ℝ) * (n : ℝ) * (r : ℝ) +
            ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ))) ∧
        (circuitDepth Oj : ℝ) ≤
          C_md * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
              ((n : ℝ) + (m_o : ℝ)) +
            ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
            Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ))) := fun j =>
    hMem μ n r m_o hμ_ge1 hn (by omega) hμ_lt_mo hmo_ub
      (batchHash hκ_pos H j) (batchSet hκ_pos Y j)
  choose Os hOverO hImplO hLenO hDepO using hBatch
  obtain ⟨C0, hOverC0, hImplC0, hLenC0, hDepC0⟩ :=
    exists_sparse_toffoli_oracle
      (fun j x => finAll fun s : Fin μ =>
        decide (linearHash (batchHash hκ_pos H j s) x ∈ batchSet hκ_pos Y j s))
      Os hOverO hImplO
  have hAnc_le : Nat.clog 2 ν + 3 + m_o ≤ m := by
    have : Nat.clog 2 ν ≤ Nat.clog 2 κ := Nat.clog_mono_right 2 hν_le_κ
    dsimp only [m_o, k_tof]; omega
  obtain ⟨C, hOverC, hImplC_raw, hLenC_eq, hDepC_eq⟩ :=
    implementsBooleanOracle_padAncilla hAnc_le hOverC0 hImplC0
  have hImplC : ImplementsSparseBooleanOracle f C := by
    rw [implementsSparseBooleanOracle_iff, implementsBooleanOracle_iff]
    intro x t
    have hsub := ((implementsBooleanOracle_iff _ _).mp hImplC_raw) x t
    have hfx : (finAll fun j : Fin ν =>
        finAll fun s : Fin μ =>
          decide (linearHash (batchHash hκ_pos H j s) x ∈ batchSet hκ_pos Y j s)) = f x := by
      rw [finAll_batch_iff hκ_pos hμ_ge1 H Y x, sparse_eq_decide hf x]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hSepY x]
    have hfun : (fun j : Fin 1 => xor (t j)
        (finAll fun j : Fin ν => finAll fun s : Fin μ =>
          decide (linearHash (batchHash hκ_pos H j s) x ∈ batchSet hκ_pos Y j s))) =
        (fun j : Fin 1 => xor (t j) (f x)) := by
      funext j; rw [hfx]
    rwa [hfun] at hsub
  refine ⟨C, hOverC, hImplC, ?_, ?_⟩
  · rw [hLenC_eq]
    have hLenR : (C0.length : ℝ) ≤
        4 * (∑ j : Fin ν, ((Os j).length : ℝ)) +
          (ν : ℝ) * (326 * (Nat.clog 2 ν : ℝ) + 460) + 3 := by exact_mod_cast hLenC0
    have hSumO : ∑ j : Fin ν, ((Os j).length : ℝ) ≤
        (ν : ℝ) * (C_ms * ((μ : ℝ) * (n : ℝ) * (r : ℝ) +
          ((μ : ℝ) * (2 : ℝ) ^ r) / Real.logb 2 ((m_o : ℝ) / (μ : ℝ)))) := by
      calc ∑ j : Fin ν, ((Os j).length : ℝ)
          ≤ ∑ _j : Fin ν, _ := Finset.sum_le_sum fun j _ => hLenO j
        _ = (ν : ℝ) * _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact sparse_base_size_bound hn hX (by omega) hμ_ge1 hν_ge1 hμ_le_κ hν_le_κ hνμ_le
      hmo_ge_34 hμ_mul_r2 hCms hr_ub hr_lb h2r_le (by linarith only [hLenR, hSumO])
  · rw [hDepC_eq]
    have hDepR : (circuitDepth C0 : ℝ) ≤
        4 * (∑ j : Fin ν, (circuitDepth (Os j) : ℝ)) +
          (ν : ℝ) * (322 * (Nat.clog 2 ν : ℝ) + 1100) + 3 := by exact_mod_cast hDepC0
    have hSumO : ∑ j : Fin ν, (circuitDepth (Os j) : ℝ) ≤
        (ν : ℝ) * (C_md * (((μ : ℝ) * (n : ℝ) * (r : ℝ) * Real.logb 2 (n : ℝ)) /
            ((n : ℝ) + (m_o : ℝ)) +
          ((μ : ℝ) * (2 : ℝ) ^ r) / (m_o : ℝ) +
          Real.logb 2 ((μ : ℝ) * (n : ℝ) * (r : ℝ)))) := by
      calc ∑ j : Fin ν, (circuitDepth (Os j) : ℝ)
          ≤ ∑ _j : Fin ν, _ := Finset.sum_le_sum fun j _ => hDepO j
        _ = (ν : ℝ) * _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact sparse_base_depth_bound hn hX (by omega) hc hCmd hm_pos_nat hmo_ge_34 hmo_ge_r2 hm_ub
      hr_ub h2r_le (by linarith only [hDepR, hSumO])


end Papers.arxiv_2607_28402
