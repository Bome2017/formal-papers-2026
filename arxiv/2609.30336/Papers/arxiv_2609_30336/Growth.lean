module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2609_30336.Recurrence

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite Tuple Extensions and Second-Order Coefficient Growth

This module formalizes Lemma 4.1 from Section 4 of
Yiyan Zhan, Mei Lu, and Xiamiao Zhao, *The second-order term for the largest $r$-fork-free
families* (`arXiv:2609.30336v1`).

Starting from the empty tuple $\boldsymbol{m}^{(0)} = \emptyset$ (where $v = 1$, $\beta = 0$, and
$c_{r, \tau}(\emptyset) = r - 1$), each multi-block step chooses a large block size $k \ge r$ and
multiplicity $s = \lfloor \eta / (2^{-k} D_k) \rfloor \ge 1$ so that appending $s$ copies of $k$
shrinks $v$ by at least $e^{-\eta / 2}$ while maintaining
$\rho_{r, \tau}(k, \beta_j) \ge (r - 1)(1 - 16\eta) > 0$ across all intermediate steps for both
parities $\tau \in \{0, 1\}$. Iterating $T = \lceil \frac{2}{\eta}\log\frac{1}{\eta} \rceil$ times
produces a nonempty finite tuple $\boldsymbol{m}$ (depending only on $r$ and $\varepsilon$) with
$c_{r, \tau}(\boldsymbol{m}) > 2(r - 1) - \varepsilon$ for both $\tau \in \{0, 1\}$.

## Main declarations

- `Papers.arxiv_2609_30336.exists_append_replicate_step`: single multi-block extension step.
- `Papers.arxiv_2609_30336.exists_tuple_growth_steps`: $T$-step iteration from $\emptyset$
  controlling $v^{(T)}$ and $c_{r, \tau}(\boldsymbol{m}^{(T)})$.
- `Papers.arxiv_2609_30336.exists_tuple_forkTupleCoeff_gt`: Lemma 4.1,
  producing a nonempty finite tuple $\boldsymbol{m}$ with $m_i \ge r$ and
  $c_{r, \tau}(\boldsymbol{m}) > 2(r - 1) - \varepsilon$ for both $\tau \in \{0, 1\}$.
- `Papers.arxiv_2609_30336.forkTupleCoeff_two_four_gt_one`: concrete numerical sanity check
  verifying $c_{2, 0}([4]) = 17 / 16 > 1$ and $c_{2, 1}([4]) = 19 / 16 > 1$.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- `\label{lem:growth}`, `\label{eq:step-gain}` (lines 636–745):
  `Papers.arxiv_2609_30336.exists_append_replicate_step`,
  `Papers.arxiv_2609_30336.exists_tuple_growth_steps`,
  `Papers.arxiv_2609_30336.exists_tuple_forkTupleCoeff_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Filter

section TupleGrowth

private lemma eventually_choice_block {r : ℕ} (hr : 2 ≤ r) {η : ℝ} (hη_pos : 0 < η) (B : ℝ) :
    ∃ k : ℕ,
      r ≤ k ∧
      |B| ≤ η * (k : ℝ) ∧
      (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) ≤ η / 2 ∧
      (forkH r k : ℝ) / (forkD r k : ℝ) ≤ 2 * ((r : ℝ) - 1) / (k : ℝ) ∧
      (r : ℝ) / (k : ℝ) ≤ η := by
  have h1 : ∀ᶠ k : ℕ in atTop, r ≤ k := eventually_ge_atTop r
  have h2 : ∀ᶠ k : ℕ in atTop, |B| ≤ η * (k : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (|B| / η)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hlt : |B| / η < (k : ℝ) := hN.trans_le hkN
    have hmul := (div_lt_iff₀ hη_pos).mp hlt
    linarith
  have h3 : ∀ᶠ k : ℕ in atTop, (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) ≤ η / 2 := by
    have htend := tendsto_two_inv_pow_mul_forkD r
    have hmem : Set.Iio (η / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds (half_pos hη_pos)
    filter_upwards [htend.eventually hmem] with k hk
    exact hk.le
  have h4 : ∀ᶠ k : ℕ in atTop,
      (forkH r k : ℝ) / (forkD r k : ℝ) ≤ 2 * ((r : ℝ) - 1) / (k : ℝ) :=
    eventually_forkH_div_forkD_le hr
  have h5 : ∀ᶠ k : ℕ in atTop, (r : ℝ) / (k : ℝ) ≤ η := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((r : ℝ) / η))
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one
      ((le_max_left 1 ((r : ℝ) / η)).trans (hN.le.trans hkN))
    have hlt : (r : ℝ) / η < (k : ℝ) := (le_max_right 1 ((r : ℝ) / η)).trans_lt (hN.trans_le hkN)
    rw [div_le_iff₀ hk_pos]
    have hmul := (div_lt_iff₀ hη_pos).mp hlt
    linarith
  exact (h1.and (h2.and (h3.and (h4.and h5)))).exists

/-- Single multi-block extension step: given $r \ge 2$, $0 < \eta < 1 / 32$, and a finite tuple
$\boldsymbol{m}_0$ with entries at least $r$, there exist $k \ge r$ and $s \ge 1$ such that
$\boldsymbol{m}_1 = \boldsymbol{m}_0 \mathbin{+\!+} k^s$ shrinks $v$ by at least $e^{-\eta / 2}$
and increases $c_{r, \tau}$ by at least
$(v(\boldsymbol{m}_0) - v(\boldsymbol{m}_1))((r - 1) - 16(r - 1)\eta)$ for every
$\tau \in \mathbb{N}$. -/
theorem exists_append_replicate_step {r : ℕ} (hr : 2 ≤ r) {η : ℝ} (hη_pos : 0 < η)
    (hη_lt : η < 1 / 32) {m₀ : List ℕ} (hm₀ : ∀ x ∈ m₀, r ≤ x) :
    ∃ (k s : ℕ),
      r ≤ k ∧
      1 ≤ s ∧
      forkTupleV r (m₀ ++ List.replicate s k) ≤ forkTupleV r m₀ * Real.exp (-η / 2) ∧
      ∀ τ : ℕ,
        (forkTupleV r m₀ - forkTupleV r (m₀ ++ List.replicate s k)) *
            ((r : ℝ) - 1 - 16 * ((r : ℝ) - 1) * η) ≤
          forkTupleCoeff r τ (m₀ ++ List.replicate s k) - forkTupleCoeff r τ m₀ := by
  obtain ⟨k, hk_r, hβ₀, hD_eta, hHD_le, hrk_eta⟩ :=
    eventually_choice_block hr hη_pos (forkTupleBeta r m₀)
  set q : ℝ := (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ)
  have hq_pos : 0 < q := mul_pos (by positivity) (Nat.cast_pos.mpr (forkD_pos (by omega) k))
  have hq_half : q ≤ 1 / 2 := hD_eta.trans (by linarith)
  let s : ℕ := Nat.floor (η / q)
  have h2_le_div : 2 ≤ η / q := by
    rw [le_div_iff₀ hq_pos]
    linarith
  have hs_pos : 1 ≤ s := by
    have h2s : 2 ≤ s := (Nat.le_floor_iff (by positivity)).mpr h2_le_div
    omega
  have hsq_le : (s : ℝ) * q ≤ η := by
    have hfl : (s : ℝ) ≤ η / q := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hq_pos).mp hfl
  have hsq_ge : η / 2 ≤ (s : ℝ) * q := by
    have hlt : η / q - 1 < (s : ℝ) := Nat.sub_one_lt_floor (η / q)
    have hmul := mul_lt_mul_of_pos_right hlt hq_pos
    have hsimp : (η / q - 1) * q = η - q := by
      field_simp [hq_pos.ne']
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv₀_pos : 0 < forkTupleV r m₀ := forkTupleV_pos hm₀
  have hv_decay : forkTupleV r (m₀ ++ List.replicate s k) ≤
      forkTupleV r m₀ * Real.exp (-η / 2) := by
    rw [forkTupleV_append_replicate]
    have h1_nonneg : 0 ≤ 1 - q := by linarith
    have h1_exp : 1 - q ≤ Real.exp (-q) := Real.one_sub_le_exp_neg q
    have hpow : (1 - q) ^ s ≤ (Real.exp (-q)) ^ s := pow_le_pow_left₀ h1_nonneg h1_exp s
    have hexp_eq : (Real.exp (-q)) ^ s = Real.exp (-(s : ℝ) * q) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have hexp_le : Real.exp (-(s : ℝ) * q) ≤ Real.exp (-η / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (hpow.trans (hexp_eq.le.trans hexp_le)) hv₀_pos.le
  refine ⟨k, s, hk_r, hs_pos, hv_decay, fun τ ↦ ?_⟩
  refine forkTupleCoeff_append_replicate_sub_ge (by omega) τ hm₀ s hk_r fun j hj ↦ ?_
  have hj_le : (j : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hj.le
  have hjq_le : (j : ℝ) * q ≤ η :=
    (mul_le_mul_of_nonneg_right hj_le hq_pos.le).trans hsq_le
  have hdrift := abs_forkTupleBeta_append_replicate_sub_le (by omega) hk_r hq_half m₀ j
  have hβj_abs : |forkTupleBeta r (m₀ ++ List.replicate j k)| ≤ 3 * η * (k : ℝ) := by
    have htri : |forkTupleBeta r (m₀ ++ List.replicate j k)| ≤
        |forkTupleBeta r m₀| +
          |forkTupleBeta r (m₀ ++ List.replicate j k) - forkTupleBeta r m₀| := by
      simpa using abs_add_le (forkTupleBeta r m₀)
        (forkTupleBeta r (m₀ ++ List.replicate j k) - forkTupleBeta r m₀)
    have h2jk : 2 * (j : ℝ) * (k : ℝ) * (2 : ℝ)⁻¹ ^ k * (forkD r k : ℝ) =
        2 * ((j : ℝ) * q) * (k : ℝ) := by
      dsimp [q]
      ring
    rw [h2jk] at hdrift
    have h2eta : 2 * ((j : ℝ) * q) * (k : ℝ) ≤ 2 * η * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    linarith
  have hβj_ge : -(3 * η * (k : ℝ)) ≤ forkTupleBeta r (m₀ ++ List.replicate j k) :=
    neg_le_of_abs_le hβj_abs
  have hHD_nonneg : 0 ≤ (forkH r k : ℝ) / (forkD r k : ℝ) := by positivity
  have hr1_nonneg : 0 ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hτ_nonneg : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
  have hρ_rewrite : forkRho r τ k (forkTupleBeta r (m₀ ++ List.replicate j k)) =
      (r : ℝ) - 1 + 2 * (forkTupleBeta r (m₀ ++ List.replicate j k) + (τ : ℝ) - (r : ℝ)) *
        ((forkH r k : ℝ) / (forkD r k : ℝ)) := by
    rw [forkRho_def, mul_div_assoc]
  rw [hρ_rewrite]
  have hstep1 : 2 * (-(3 * η * (k : ℝ)) - (r : ℝ)) * ((forkH r k : ℝ) / (forkD r k : ℝ)) ≤
      2 * (forkTupleBeta r (m₀ ++ List.replicate j k) + (τ : ℝ) - (r : ℝ)) *
        ((forkH r k : ℝ) / (forkD r k : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hHD_nonneg
  have hneg_coeff : 2 * (-(3 * η * (k : ℝ)) - (r : ℝ)) ≤ 0 := by
    have : 0 ≤ 3 * η * (k : ℝ) := by positivity
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hstep2 : 2 * (-(3 * η * (k : ℝ)) - (r : ℝ)) * (2 * ((r : ℝ) - 1) / (k : ℝ)) ≤
      2 * (-(3 * η * (k : ℝ)) - (r : ℝ)) * ((forkH r k : ℝ) / (forkD r k : ℝ)) :=
    mul_le_mul_of_nonpos_left hHD_le hneg_coeff
  have halg : 2 * (-(3 * η * (k : ℝ)) - (r : ℝ)) * (2 * ((r : ℝ) - 1) / (k : ℝ)) =
      -4 * ((r : ℝ) - 1) * (3 * η + (r : ℝ) / (k : ℝ)) := by
    field_simp [hk_pos.ne']
    ring
  have h4eta : 3 * η + (r : ℝ) / (k : ℝ) ≤ 4 * η := by linarith
  have hstep3 : -16 * ((r : ℝ) - 1) * η ≤
      -4 * ((r : ℝ) - 1) * (3 * η + (r : ℝ) / (k : ℝ)) := by
    nlinarith
  linarith

/-- $T$-fold iteration of the multi-block extension step starting from $\emptyset$. -/
theorem exists_tuple_growth_steps {r : ℕ} (hr : 2 ≤ r) {η : ℝ} (hη_pos : 0 < η)
    (hη_lt : η < 1 / 32) (T : ℕ) :
    ∃ m : List ℕ,
      (∀ x ∈ m, r ≤ x) ∧
      T ≤ m.length ∧
      forkTupleV r m ≤ (Real.exp (-η / 2)) ^ T ∧
      ∀ τ : ℕ,
        (1 - forkTupleV r m) * ((r : ℝ) - 1 - 16 * ((r : ℝ) - 1) * η) ≤
          forkTupleCoeff r τ m - ((r : ℝ) - 1) := by
  induction T with
  | zero =>
    refine ⟨[], by simp, by simp, by simp, fun τ ↦ ?_⟩
    simp
  | succ t ih =>
    obtain ⟨m₀, hm₀, hlen₀, hv₀, hc₀⟩ := ih
    obtain ⟨k, s, hk_r, hs_pos, hv_step, hc_step⟩ :=
      exists_append_replicate_step hr hη_pos hη_lt hm₀
    refine ⟨m₀ ++ List.replicate s k, ?_, ?_, ?_, fun τ ↦ ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hxm | hxr
      · exact hm₀ x hxm
      · exact (List.mem_replicate.mp hxr).2 ▸ hk_r
    · rw [List.length_append, List.length_replicate]
      omega
    · calc forkTupleV r (m₀ ++ List.replicate s k)
          ≤ forkTupleV r m₀ * Real.exp (-η / 2) := hv_step
        _ ≤ (Real.exp (-η / 2)) ^ t * Real.exp (-η / 2) :=
            mul_le_mul_of_nonneg_right hv₀ (Real.exp_pos _).le
        _ = (Real.exp (-η / 2)) ^ (t + 1) := (pow_succ _ t).symm
    · have hc₀τ := hc₀ τ
      have hc1τ := hc_step τ
      linarith

/-- For every integer $r \ge 2$ and every $\varepsilon > 0$, there exists a nonempty finite tuple
$\boldsymbol{m}$ with entries at least $r$ such that
$c_{r, \tau}(\boldsymbol{m}) > 2(r - 1) - \varepsilon$ for every $\tau \in \mathbb{N}$ (in
particular for both parities $\tau \in \{0, 1\}$). -/
theorem exists_tuple_forkTupleCoeff_gt {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : List ℕ,
      1 ≤ m.length ∧
      (∀ k ∈ m, r ≤ k) ∧
      ∀ τ : ℕ, 2 * ((r : ℝ) - 1) - ε < forkTupleCoeff r τ m := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  let η : ℝ := min (1 / 64) (ε / (34 * ((r : ℝ) - 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_lt : η < 1 / 32 := (min_le_left _ _).trans_lt (by norm_num)
  have h17_lt : 17 * ((r : ℝ) - 1) * η < ε := by
    have hle : η ≤ ε / (34 * ((r : ℝ) - 1)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 17 * ((r : ℝ) - 1) by positivity)
    have hsimp : 17 * ((r : ℝ) - 1) * (ε / (34 * ((r : ℝ) - 1))) = ε / 2 := by
      field_simp [hr1_pos.ne']
      ring
    linarith
  have hinv_gt : (1 : ℝ) < 1 / η := by
    rw [lt_div_iff₀ hη_pos, one_mul]
    linarith
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos hinv_gt
  let T : ℕ := max 1 (Nat.ceil (2 / η * Real.log (1 / η)))
  have hT_pos : 1 ≤ T := le_max_left _ _
  have hT_ge : 2 / η * Real.log (1 / η) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨m, hm, hlen, hv_le, hc_ge⟩ := exists_tuple_growth_steps hr hη_pos hη_lt T
  have hv_eta : forkTupleV r m ≤ η := by
    have hexp_pow : (Real.exp (-η / 2)) ^ T = Real.exp (-(T : ℝ) * (η / 2)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have hmul_ge : Real.log (1 / η) ≤ (T : ℝ) * (η / 2) := by
      have h := mul_le_mul_of_nonneg_right hT_ge (half_pos hη_pos).le
      have hsimp : 2 / η * Real.log (1 / η) * (η / 2) = Real.log (1 / η) := by
        field_simp [hη_pos.ne']
      linarith
    have hexp_eta : Real.exp (-Real.log (1 / η)) = η := by
      rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hη_pos), one_div, inv_inv]
    calc forkTupleV r m
        ≤ (Real.exp (-η / 2)) ^ T := hv_le
      _ = Real.exp (-(T : ℝ) * (η / 2)) := hexp_pow
      _ ≤ Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr (by linarith)
      _ = η := hexp_eta
  refine ⟨m, hT_pos.trans hlen, hm, fun τ ↦ ?_⟩
  have hfac_pos : 0 < (r : ℝ) - 1 - 16 * ((r : ℝ) - 1) * η := by nlinarith
  have h1_sub : 1 - η ≤ 1 - forkTupleV r m := by linarith
  have hcτ := hc_ge τ
  have hprod : (1 - η) * ((r : ℝ) - 1 - 16 * ((r : ℝ) - 1) * η) ≤
      (1 - forkTupleV r m) * ((r : ℝ) - 1 - 16 * ((r : ℝ) - 1) * η) :=
    mul_le_mul_of_nonneg_right h1_sub hfac_pos.le
  have hexpand : (r : ℝ) - 1 + (1 - η) * ((r : ℝ) - 1 - 16 * ((r : ℝ) - 1) * η) =
      2 * ((r : ℝ) - 1) - 17 * ((r : ℝ) - 1) * η + 16 * ((r : ℝ) - 1) * η ^ 2 := by
    ring
  have hsq_nonneg : 0 ≤ 16 * ((r : ℝ) - 1) * η ^ 2 := by positivity
  linarith

/-- Concrete single-block benchmark for $r = 2$ and $\boldsymbol{m} = [4]$:
$c_{2, 0}([4]) = 17 / 16 > 1$ and $c_{2, 1}([4]) = 19 / 16 > 1$, strictly exceeding the single-layer
baseline $c_{2, \tau}(\emptyset) = 1$. -/
theorem forkTupleCoeff_two_four_gt_one :
    forkTupleCoeff 2 0 [4] = 17 / 16 ∧
      forkTupleCoeff 2 1 [4] = 19 / 16 ∧
      1 < forkTupleCoeff 2 0 [4] ∧
      1 < forkTupleCoeff 2 1 [4] := by
  have hD : forkD 2 4 = 5 := by rw [forkD_def]; decide
  have hH : forkH 2 4 = 1 := by rw [forkH_def]; decide
  have hE : forkE 2 4 = 4 := by rw [forkE_def]; decide
  have hc0 : forkTupleCoeff 2 0 ([] ++ [4]) = 17 / 16 := by
    rw [forkTupleCoeff_def, forkTupleAlpha_append_singleton, forkTupleU_append_singleton,
      forkTupleV_append_singleton]
    simp only [forkTupleAlpha_nil, forkTupleU_nil, forkTupleV_nil, forkTupleBeta_nil, hD, hH, hE]
    norm_num
  have hc1 : forkTupleCoeff 2 1 ([] ++ [4]) = 19 / 16 := by
    rw [forkTupleCoeff_def, forkTupleAlpha_append_singleton, forkTupleU_append_singleton,
      forkTupleV_append_singleton]
    simp only [forkTupleAlpha_nil, forkTupleU_nil, forkTupleV_nil, forkTupleBeta_nil, hD, hH, hE]
    norm_num
  simp only [List.nil_append] at hc0 hc1
  exact ⟨hc0, hc1, by linarith, by linarith⟩

end TupleGrowth

end Papers.arxiv_2609_30336
