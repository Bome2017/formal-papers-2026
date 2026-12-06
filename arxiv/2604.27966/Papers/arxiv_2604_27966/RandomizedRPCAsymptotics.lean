module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27966.RandomizedRPC
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Bounds for Randomized RPCs (`arXiv:2604.27966`, Theorem 5)

This module instantiates `lemma_correctness_capped` and `lemma_correctness_vertex_capped`
(`RandomizedRPC.lean`) to prove both asymptotic regimes of **Theorem 5**
(`thm:rand-trees`, `main.tex:373-388`) for both edge failures and vertex failures:

- `theorem_rand_trees_small_f` and `theorem_rand_trees_small_f_vertex` (`f = o(log L)`):
  with high probability (`≥ 1 - n^(-γ)`), covering value `Õ(f e^f (L / f)^{f + o(1)})`,
  query time `Õ(f^{5/2} e^f (L / f)^{o(1)})`, and deterministic subfamily size
  `|𝒢_F| = Õ(f e^f)`.
- `theorem_rand_trees_large_f` and `theorem_rand_trees_large_f_vertex` (`f = o(log n)`):
  with high probability (`≥ 1 - n^(-γ)`), covering value `max ((L / f)^f) 1 * n^{o(1)}`
  unconditionally (hence `(L / f)^f * n^{o(1)}` whenever `f ≤ L`, matching the counterexample
  `counterexample_theorem3_second_clause_small_L` when `L < f`), query time `n^{o(1)}`, and
  subfamily size `|𝒢_F| = n^{o(1)}`.

## Main results

* `Papers.arxiv_2604_27966.theorem_rand_trees_small_f`: Theorem 5 (`f = o(log L)`, edges).
* `Papers.arxiv_2604_27966.theorem_rand_trees_small_f_vertex`: Theorem 5 (`f = o(log L)`,
  vertex failures).
* `Papers.arxiv_2604_27966.theorem_rand_trees_large_f`: Theorem 5 (`f = o(log n)`, edges).
* `Papers.arxiv_2604_27966.theorem_rand_trees_large_f_vertex`: Theorem 5 (`f = o(log n)`,
  vertex failures).
-/

public section

namespace Papers.arxiv_2604_27966

open scoped NNReal
open Filter Topology
open Cslib.Probability

private theorem nat_ceil_le_two_mul_sec4 {x : ℝ} (hx : 1 ≤ x) :
    (Nat.ceil x : ℝ) ≤ 2 * x := by
  have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

private theorem rpow_le_rpow_of_log_bound_sec4 {B X E : ℝ} (hB : 1 < B) (hX : 0 < X)
    (h : Real.log X ≤ E * Real.log B) : X ≤ B ^ E := by
  rw [← Real.exp_log hX, Real.rpow_def_of_pos (by linarith)]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem tendsto_log_mul_div_self_asymp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log (c * x) / x) atTop (𝓝 0) := by
  have hsub := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hcomp : Tendsto (fun x : ℝ ↦ c * (Real.log (c * x) ^ 1 / (1 * (c * x) + 0)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (hsub.comp (tendsto_id.const_mul_atTop hc)).const_mul c
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [pow_one, one_mul, add_zero]
  field_simp

private theorem exp_three_lt_25_sec4 : Real.exp 3 < 25 := by
  have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : (Real.exp 1) ^ 2 < 2.72 ^ 2 := by nlinarith
  have h3 : Real.exp 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by
    rw [← pow_succ, ← Real.exp_nat_mul]; norm_num
  rw [h3]; nlinarith

private theorem three_le_log_of_25_le_sec4 {x : ℝ} (hx : 25 ≤ x) : (3 : ℝ) ≤ Real.log x := by
  have hlog := Real.log_lt_log (Real.exp_pos 3) (lt_of_lt_of_le exp_three_lt_25_sec4 hx)
  rw [Real.log_exp] at hlog; linarith

private theorem half_le_log_of_two_le_sec4 {x : ℝ} (hx : 2 ≤ x) : (1 / 2 : ℝ) ≤ Real.log x := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_le_log (Real.exp_pos _) (hexp.trans hx)
  rwa [Real.log_exp] at hlog

/-! ### Shared Algebraic Bounds for `f = o(log L)` -/

private theorem rand_small_f_bounds {n f L L₁ : ℕ} {γ : ℝ}
    (hn : 2 ≤ n) (hf : 1 ≤ f) (hL_le : L ≤ L₁) (hL₁_le : L₁ ≤ L + 1)
    (hB25 : (25 : ℝ) ≤ (L : ℝ) / (f : ℝ))
    (hffL : (f : ℝ) * ((f : ℝ) + 1) ≤ (L : ℝ)) (hγ : 0 ≤ γ) :
    let B : ℝ := (L : ℝ) / (f : ℝ)
    let r : ℝ := (f : ℝ) / Real.log B
    let h : ℕ := max 1 (Nat.floor (Real.sqrt ((f : ℝ) * Real.log B)))
    let α : ℕ := Nat.ceil ((((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
    let K : ℕ := Nat.ceil (Real.exp (f : ℝ) * sec4ConstC ^ h *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))
    let M : ℕ := Nat.ceil (Real.exp (f : ℝ) *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))
    let ε : ℝ := (4 + 2 * Real.log 2) * Real.sqrt r + Real.log (2 * Real.log B) / Real.log B
    let c : ℝ := 6 * (7 + γ)
    1 ≤ h ∧
    ((K * α ^ h : ℕ) : ℝ) ≤ c * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * B ^ ((f : ℝ) + ε) ∧
    ((f * α * h * K : ℕ) : ℝ) ≤
      c * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (f : ℝ) * Real.log (n : ℝ) * B ^ ε ∧
    ((min M K : ℕ) : ℝ) ≤ c * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) := by
  intro B r h α K M ε c
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hf_pos : (0 : ℝ) < (f : ℝ) := by linarith
  have hB_pos : 0 < B := by linarith
  have hlogB_ge3 : (3 : ℝ) ≤ Real.log B := three_le_log_of_25_le_sec4 hB25
  have hlogB_pos : 0 < Real.log B := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 25 * (f : ℝ) ≤ (L : ℝ) := (le_div_iff₀ hf_pos).mp hB25
    linarith
  have hr_nn : 0 ≤ r := div_nonneg (le_of_lt hf_pos) (le_of_lt hlogB_pos)
  have hf_eq : (f : ℝ) = r * Real.log B := by simp only [r]; field_simp [ne_of_gt hlogB_pos]
  have hh1 : 1 ≤ h := le_max_left _ _
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log B) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith only [hf_ge1, hlogB_ge3]
  have hh_eq : h = Nat.floor (Real.sqrt ((f : ℝ) * Real.log B)) := by
    simp only [h, max_eq_right_iff]
    exact Nat.le_floor (by simpa using hsqrt_ge1)
  have hh_le : (h : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log B) := by
    rw [hh_eq]; exact Nat.floor_le (by positivity)
  have hh_ge : (1 / 2 : ℝ) * Real.sqrt ((f : ℝ) * Real.log B) ≤ (h : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt ((f : ℝ) * Real.log B))
    rw [← hh_eq] at hlt
    have hge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    linarith
  have hsqrt_eq : Real.sqrt ((f : ℝ) * Real.log B) = Real.sqrt r * Real.log B := by
    rw [hf_eq, show r * Real.log B * Real.log B = r * (Real.log B) ^ 2 by ring,
      Real.sqrt_mul hr_nn, Real.sqrt_sq (le_of_lt hlogB_pos)]
  have hh_r : (h : ℝ) ≤ Real.sqrt r * Real.log B := by linarith only [hh_le, hsqrt_eq]
  have hfh_le : (f : ℝ) / (h : ℝ) ≤ 2 * Real.sqrt r := by
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    rw [div_le_iff₀ hhpos]
    have h1 : (1 / 2 : ℝ) * (Real.sqrt r * Real.log B) ≤ (h : ℝ) := by
      linarith only [hh_ge, hsqrt_eq]
    have h2 : 2 * Real.sqrt r * ((1 / 2 : ℝ) * (Real.sqrt r * Real.log B)) = (f : ℝ) := by
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_nn
      calc 2 * Real.sqrt r * ((1 / 2 : ℝ) * (Real.sqrt r * Real.log B))
          = (Real.sqrt r * Real.sqrt r) * Real.log B := by ring
        _ = r * Real.log B := by rw [hsq]
        _ = (f : ℝ) := hf_eq.symm
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.sqrt r by positivity)
    linarith only [h2, h3]
  have hL₁_le_r : (L₁ : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hL₁_le
  have hL_le_L₁ : (L : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL_le
  have hbase_ge1 : (1 : ℝ) ≤ ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) := by
    rw [one_le_div hf_pos]; linarith
  have hbase_le2B : ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) ≤ 2 * B := by
    have hf1_le_L : (f : ℝ) + 1 ≤ (L : ℝ) := by nlinarith only [hf_ge1, hffL]
    have hnum : (L₁ : ℝ) + (f : ℝ) ≤ 2 * (L : ℝ) := by linarith only [hL₁_le_r, hf1_le_L]
    have := div_le_div_of_nonneg_right hnum (le_of_lt hf_pos)
    calc ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) ≤ (2 * (L : ℝ)) / (f : ℝ) := this
      _ = 2 * B := by simp only [B]; ring
  have hbase_pow_f : (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ f ≤ 3 * B ^ f := by
    have hstep : ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) ≤ B * (1 + ((f : ℝ) + 1) / (L : ℝ)) := by
      have hnum : (L₁ : ℝ) + (f : ℝ) ≤ (L : ℝ) + ((f : ℝ) + 1) := by linarith only [hL₁_le_r]
      calc ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)
          ≤ ((L : ℝ) + ((f : ℝ) + 1)) / (f : ℝ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hf_pos)
        _ = B * (1 + ((f : ℝ) + 1) / (L : ℝ)) := by
            simp only [B]; field_simp [ne_of_gt hf_pos, ne_of_gt hL_pos]
    have hexp_le : (1 + ((f : ℝ) + 1) / (L : ℝ)) ^ f ≤ 3 := by
      have h1 : 1 + ((f : ℝ) + 1) / (L : ℝ) ≤ Real.exp (((f : ℝ) + 1) / (L : ℝ)) := by
        linarith [Real.add_one_le_exp (((f : ℝ) + 1) / (L : ℝ))]
      have h2 : (f : ℝ) * (((f : ℝ) + 1) / (L : ℝ)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hL_pos]; exact hffL
      have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 + ((f : ℝ) + 1) / (L : ℝ)) ^ f
          ≤ (Real.exp (((f : ℝ) + 1) / (L : ℝ))) ^ f := pow_le_pow_left₀ (by positivity) h1 f
        _ = Real.exp ((f : ℝ) * (((f : ℝ) + 1) / (L : ℝ))) := (Real.exp_nat_mul _ f).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h2
        _ ≤ 3 := hexp1
    calc (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ f
        ≤ (B * (1 + ((f : ℝ) + 1) / (L : ℝ))) ^ f := pow_le_pow_left₀ (by positivity) hstep f
      _ = B ^ f * (1 + ((f : ℝ) + 1) / (L : ℝ)) ^ f := mul_pow _ _ _
      _ ≤ B ^ f * 3 := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (le_of_lt hB_pos) f)
      _ = 3 * B ^ f := mul_comm _ _
  have hα_le : (α : ℝ) ≤ 2 * (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)) :=
    nat_ceil_le_two_mul_sec4 (Real.one_le_rpow hbase_ge1 (by positivity))
  have hα_rpow : (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)) ≤
      B ^ (4 * Real.sqrt r) := by
    apply rpow_le_rpow_of_log_bound_sec4 (by linarith only [hB25]) (by positivity)
    rw [Real.log_rpow (by positivity)]
    have hlog_base : Real.log (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ≤ 2 * Real.log B := by
      have h2B_le : 2 * B ≤ B ^ 2 := by nlinarith only [hB25]
      calc Real.log (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ))
          ≤ Real.log (2 * B) := Real.log_le_log (by positivity) hbase_le2B
        _ ≤ Real.log (B ^ 2) := Real.log_le_log (by positivity) h2B_le
        _ = 2 * Real.log B := by rw [Real.log_pow]; norm_num
    calc (f : ℝ) / (h : ℝ) * Real.log (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ))
        ≤ (2 * Real.sqrt r) * (2 * Real.log B) :=
          mul_le_mul hfh_le hlog_base (Real.log_nonneg hbase_ge1) (by positivity)
      _ = 4 * Real.sqrt r * Real.log B := by ring
  have h2h : (2 : ℝ) ^ h ≤ B ^ (Real.log 2 * Real.sqrt r) := by
    apply rpow_le_rpow_of_log_bound_sec4 (by linarith only [hB25]) (by positivity)
    rw [Real.log_pow]
    calc (h : ℝ) * Real.log 2
        ≤ (Real.sqrt r * Real.log B) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hh_r (Real.log_nonneg (by norm_num))
      _ = Real.log 2 * Real.sqrt r * Real.log B := by ring
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le_sec4 hn_ge2
  have hlin_le : (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2 ≤
      (7 + γ) * (f : ℝ) * Real.log (n : ℝ) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2_le : Real.log 2 ≤ 2 * (f : ℝ) * Real.log (n : ℝ) := by
      nlinarith only [hlog2_le1, hf_ge1, hlogn_ge]
    have hγf : γ * Real.log (n : ℝ) ≤ γ * (f : ℝ) * Real.log (n : ℝ) := by
      have : γ ≤ γ * (f : ℝ) := by nlinarith only [hf_ge1, hγ]
      nlinarith only [this, hlogn_ge]
    nlinarith only [hf_ge1, hlogn_ge, hlog2_le, hγf]
  have hlin_ge1 : (1 : ℝ) ≤ (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2 := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [hf_ge1, hlogn_ge, hγ, hlog2_nn]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (f : ℝ) := Real.one_le_exp (Nat.cast_nonneg f)
  have hC_ge1 : (1 : ℝ) ≤ sec4ConstC ^ h := one_le_pow₀ one_le_sec4ConstC
  have hM_le : (M : ℝ) ≤ 2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) := by
    have hbase : 1 ≤ Real.exp (f : ℝ) * ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2) :=
      by nlinarith only [hexp_ge1, hlin_ge1]
    have hceil := nat_ceil_le_two_mul_sec4 hbase
    have hmul := mul_le_mul_of_nonneg_left hlin_le (le_of_lt (Real.exp_pos (f : ℝ)))
    linarith only [hceil, hmul]
  have hK_le : (K : ℝ) ≤
      2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ h := by
    have h1 : 1 ≤ Real.exp (f : ℝ) * sec4ConstC ^ h := by nlinarith only [hexp_ge1, hC_ge1]
    have hbase : 1 ≤ Real.exp (f : ℝ) * sec4ConstC ^ h *
        ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2) := by
      nlinarith only [h1, hlin_ge1]
    have hceil := nat_ceil_le_two_mul_sec4 hbase
    have hCh : sec4ConstC ^ h ≤ (2 : ℝ) ^ h :=
      pow_le_pow_left₀ (le_of_lt sec4ConstC_pos) sec4ConstC_le_two h
    have hmul1 : Real.exp (f : ℝ) * sec4ConstC ^ h ≤ Real.exp (f : ℝ) * (2 : ℝ) ^ h :=
      mul_le_mul_of_nonneg_left hCh (le_of_lt (Real.exp_pos (f : ℝ)))
    have hmul2 := mul_le_mul hmul1 hlin_le (by linarith only [hlin_ge1]) (by positivity)
    calc (K : ℝ) ≤ 2 * (Real.exp (f : ℝ) * sec4ConstC ^ h *
            ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2)) := hceil
      _ ≤ 2 * ((Real.exp (f : ℝ) * (2 : ℝ) ^ h) * ((7 + γ) * (f : ℝ) * Real.log (n : ℝ))) := by
          linarith only [hmul2]
      _ = 2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ h := by ring
  have hε_tail_nn : 0 ≤ Real.log (2 * Real.log B) / Real.log B :=
    div_nonneg (Real.log_nonneg (by linarith only [hlogB_ge3])) (le_of_lt hlogB_pos)
  refine ⟨hh1, ?_, ?_, ?_⟩
  · push_cast
    have hαh : (α : ℝ) ^ h ≤ (2 : ℝ) ^ h * (3 * B ^ f) := by
      calc (α : ℝ) ^ h
          ≤ (2 * (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ))) ^ h :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hα_le h
        _ = (2 : ℝ) ^ h * ((((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ))) ^ h :=
            mul_pow _ _ _
        _ = (2 : ℝ) ^ h * (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ f := by
            congr 1
            rw [← Real.rpow_natCast _ h, ← Real.rpow_mul (by positivity)]
            have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [show (f : ℝ) / (h : ℝ) * (h : ℝ) = (f : ℝ) by field_simp, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ h * (3 * B ^ f) := mul_le_mul_of_nonneg_left hbase_pow_f (by positivity)
    have hpow_comb : (2 : ℝ) ^ h * (2 : ℝ) ^ h * B ^ f ≤ B ^ ((f : ℝ) + ε) := by
      have hm1 := mul_le_mul h2h h2h (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (pow_nonneg (le_of_lt hB_pos) f)
      refine hm2.trans ?_
      rw [← Real.rpow_natCast B f, ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hB25])
      simp only [ε]
      nlinarith only [hε_tail_nn, Real.sqrt_nonneg r]
    calc (K : ℝ) * (α : ℝ) ^ h
        ≤ (2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ h) *
            ((2 : ℝ) ^ h * (3 * B ^ f)) := mul_le_mul hK_le hαh (by positivity) (by positivity)
      _ = c * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * ((2 : ℝ) ^ h * (2 : ℝ) ^ h * B ^ f) :=
          by simp only [c]; ring
      _ ≤ c * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * B ^ ((f : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
  · push_cast
    have hh_f_log : (h : ℝ) ≤ Real.sqrt (f : ℝ) * (2 * Real.log B) := by
      calc (h : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log B) := hh_le
        _ = Real.sqrt (f : ℝ) * Real.sqrt (Real.log B) := Real.sqrt_mul (Nat.cast_nonneg _) _
        _ ≤ Real.sqrt (f : ℝ) * (2 * Real.log B) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            rw [Real.sqrt_le_iff]
            exact ⟨by linarith only [hlogB_ge3], by nlinarith only [hlogB_ge3]⟩
    have h2logB_rpow : 2 * Real.log B ≤ B ^ (Real.log (2 * Real.log B) / Real.log B) := by
      apply rpow_le_rpow_of_log_bound_sec4 (by linarith only [hB25]) (by linarith only [hlogB_ge3])
      rw [div_mul_cancel₀ _ (ne_of_gt hlogB_pos)]
    have hf52 : (f : ℝ) * Real.sqrt (f : ℝ) * (f : ℝ) = (f : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      calc (f : ℝ) * (f : ℝ) ^ ((1 : ℝ) / 2) * (f : ℝ)
          = (f : ℝ) ^ (1 : ℝ) * (f : ℝ) ^ ((1 : ℝ) / 2) * (f : ℝ) ^ (1 : ℝ) := by
            simp [Real.rpow_one]
        _ = (f : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2 + 1) := by
            rw [← Real.rpow_add hf_pos, ← Real.rpow_add hf_pos]
        _ = (f : ℝ) ^ ((5 : ℝ) / 2) := by congr 1; norm_num
    have hpow_comb : B ^ (4 * Real.sqrt r) * B ^ (Real.log (2 * Real.log B) / Real.log B) *
        B ^ (Real.log 2 * Real.sqrt r) ≤ B ^ ε := by
      rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hB25])
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      simp only [ε]; nlinarith only [hlog2_nn, Real.sqrt_nonneg r]
    have hα_b : (α : ℝ) ≤ 2 * B ^ (4 * Real.sqrt r) :=
      hα_le.trans (mul_le_mul_of_nonneg_left hα_rpow (by norm_num))
    have hh_b : (h : ℝ) ≤ Real.sqrt (f : ℝ) * B ^ (Real.log (2 * Real.log B) / Real.log B) :=
      hh_f_log.trans (mul_le_mul_of_nonneg_left h2logB_rpow (Real.sqrt_nonneg _))
    have hK_b : (K : ℝ) ≤
        2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) *
          B ^ (Real.log 2 * Real.sqrt r) :=
      hK_le.trans (mul_le_mul_of_nonneg_left h2h (by positivity))
    have hm1 := mul_le_mul_of_nonneg_left hα_b (Nat.cast_nonneg f)
    have hm2 := mul_le_mul hm1 hh_b (Nat.cast_nonneg h) (by positivity)
    have hm3 := mul_le_mul hm2 hK_b (Nat.cast_nonneg K) (by positivity)
    have hrearr : (f : ℝ) * (2 * B ^ (4 * Real.sqrt r)) *
          (Real.sqrt (f : ℝ) * B ^ (Real.log (2 * Real.log B) / Real.log B)) *
          (2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) *
            B ^ (Real.log 2 * Real.sqrt r)) =
        4 * (7 + γ) * ((f : ℝ) * Real.sqrt (f : ℝ) * (f : ℝ)) * Real.exp (f : ℝ) *
          Real.log (n : ℝ) * (B ^ (4 * Real.sqrt r) *
            B ^ (Real.log (2 * Real.log B) / Real.log B) * B ^ (Real.log 2 * Real.sqrt r)) := by
      ring
    rw [hrearr, hf52] at hm3
    calc (f : ℝ) * (α : ℝ) * (h : ℝ) * (K : ℝ)
        ≤ 4 * (7 + γ) * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (f : ℝ) * Real.log (n : ℝ) *
            (B ^ (4 * Real.sqrt r) * B ^ (Real.log (2 * Real.log B) / Real.log B) *
              B ^ (Real.log 2 * Real.sqrt r)) := hm3
      _ ≤ 4 * (7 + γ) * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (f : ℝ) * Real.log (n : ℝ) * B ^ ε :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
      _ ≤ c * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (f : ℝ) * Real.log (n : ℝ) * B ^ ε := by
          have hnn : 0 ≤ (7 + γ) * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (f : ℝ) *
              Real.log (n : ℝ) * B ^ ε := by positivity
          simp only [c]; nlinarith only [hnn]
  · have hmin_le : ((min M K : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.min_le_left M K
    have hnn : 0 ≤ (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) := by positivity
    simp only [c]; linarith only [hmin_le, hM_le, hnn]

private theorem small_f_ratio_limits {f L : ℕ → ℕ} (hf : ∀ k, 1 ≤ f k)
    (hL_top : Tendsto (fun k ↦ (L k : ℝ)) atTop atTop)
    (hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (L k)) atTop (𝓝 0)) :
    let B : ℕ → ℝ := fun k ↦ (L k : ℝ) / (f k : ℝ)
    let r : ℕ → ℝ := fun k ↦ (f k : ℝ) / Real.log (B k)
    Tendsto B atTop atTop ∧
    Tendsto (fun k ↦ Real.log (B k)) atTop atTop ∧
    Tendsto r atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, (f k : ℝ) * ((f k : ℝ) + 1) ≤ (L k : ℝ)) := by
  intro B r
  have hlogL_top : Tendsto (fun k ↦ Real.log (L k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hlogB_ge : ∀ᶠ k in atTop, (1 / 2 : ℝ) * Real.log (L k) ≤ Real.log (B k) := by
    filter_upwards [hL_top.eventually (eventually_ge_atTop (4 : ℝ)),
      hfo.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hLk hfk
    have hlogL_pos : 0 < Real.log (L k) := Real.log_pos (by linarith)
    have hf_le : (f k : ℝ) ≤ (1 / 2 : ℝ) * Real.log (L k) := by
      have := (div_le_iff₀ hlogL_pos).mp hfk; linarith
    have hlogf_le : Real.log (f k) ≤ (f k : ℝ) := by
      have hfpos : (0 : ℝ) < (f k : ℝ) := by exact_mod_cast hf k
      linarith [Real.log_le_sub_one_of_pos hfpos]
    have hlog_div : Real.log (B k) = Real.log (L k) - Real.log (f k) :=
      Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by exact_mod_cast hf k))
    linarith
  have hlogB_top : Tendsto (fun k ↦ Real.log (B k)) atTop atTop := by
    have hhalf : Tendsto (fun k ↦ (1 / 2 : ℝ) * Real.log (L k)) atTop atTop :=
      hlogL_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    exact tendsto_atTop_mono' atTop hlogB_ge hhalf
  have hB_top : Tendsto B atTop atTop := by
    have hexp := Real.tendsto_exp_atTop.comp hlogB_top
    refine hexp.congr' ?_
    filter_upwards [hL_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hLk
    have hBpos : 0 < B k := div_pos hLk (by exact_mod_cast hf k)
    exact Real.exp_log hBpos
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have h2fo : Tendsto (fun k ↦ 2 * ((f k : ℝ) / Real.log (L k))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hfo.const_mul 2
    refine squeeze_zero' ?_ ?_ h2fo
    · filter_upwards [hlogB_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hBk
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hBk)
    · filter_upwards [hlogL_top.eventually (eventually_gt_atTop (0 : ℝ)), hlogB_ge]
        with k hlogLk hge
      have hlogBk_pos : 0 < Real.log (B k) := by linarith
      calc (f k : ℝ) / Real.log (B k)
          ≤ (f k : ℝ) / ((1 / 2 : ℝ) * Real.log (L k)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hge
        _ = 2 * ((f k : ℝ) / Real.log (L k)) := by ring
  have hffL : ∀ᶠ k in atTop, (f k : ℝ) * ((f k : ℝ) + 1) ≤ (L k : ℝ) := by
    have hlog2_div : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa [one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
    have hcomp := hlog2_div.comp hL_top
    filter_upwards [hL_top.eventually (eventually_ge_atTop (4 : ℝ)),
      hfo.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hcomp.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with k hLk hfk hlog2
    have hlogL_pos : 0 < Real.log (L k) := Real.log_pos (by linarith)
    have hf_le : (f k : ℝ) ≤ (1 / 2 : ℝ) * Real.log (L k) := by
      have := (div_le_iff₀ hlogL_pos).mp hfk; linarith
    have hlogL_sq : (Real.log (L k)) ^ 2 ≤ (L k : ℝ) := by
      have := (div_le_iff₀ (show (0 : ℝ) < (L k : ℝ) by linarith)).mp hlog2; linarith
    have hf_ge1 : (1 : ℝ) ≤ (f k : ℝ) := by exact_mod_cast hf k
    have hff2 : (f k : ℝ) * ((f k : ℝ) + 1) ≤ 2 * (f k : ℝ) ^ 2 := by nlinarith only [hf_ge1]
    have hsq : 2 * (f k : ℝ) ^ 2 ≤ (Real.log (L k)) ^ 2 := by
      nlinarith only [hf_le, hf_ge1, hlogL_pos]
    linarith only [hff2, hsq, hlogL_sq]
  exact ⟨hB_top, hlogB_top, hr0, hffL⟩

private noncomputable abbrev sec4CapM (n f : ℕ) (γ : ℝ) : ℕ :=
  Nat.ceil (Real.exp (f : ℝ) * ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))

/-- **Theorem 5, Part 1 (Edge failures)** (`thm:rand-trees`, `main.tex:373-381`, `f = o(log L)`):
For any sequences `n, f, L : ℕ → ℕ` with `n k ≥ 2`, `f k ≥ 1`, `L k → ∞`, and
`f k / log (L k) → 0`, and any high-probability exponent `γ ≥ 0`, there exist `c > 0` and
`ε k → 0` such that eventually, for every `n k`-vertex positively weighted digraph `W`, the
early-stopping randomized sampling-tree forest succeeds with probability at least `1 - (n k)^(-γ)`
in producing an `(L k, f k)`-replacement path covering with:
- covering value `≤ c * f k * exp (f k) * log (n k) * (L k / f k)^(f k + ε k)`,
- query time `≤ c * (f k)^(5/2) * exp (f k) * log (n k) * (L k / f k)^(ε k)`,
- deterministic subfamily size `|𝒢_F| ≤ c * f k * exp (f k) * log (n k)`. -/
theorem theorem_rand_trees_small_f {n f L : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ n k) (hf : ∀ k, 1 ≤ f k)
    (hL_top : Tendsto (fun k ↦ (L k : ℝ)) atTop atTop)
    (hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (L k)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ (c : ℝ) (ε : ℕ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
        Fintype.card V = n k →
        ∀ (W : WeightedDigraph V),
          ∃ (α h K M : ℕ) (p : ℝ≥0) (hp : p ≤ 1),
            1 - (n k : ℝ) ^ (-γ) ≤
              ((samplingForestPMF K α h (V × V) p hp).toOuterMeasure
                {Ω | ∃ hcov,
                  let C := DetSamplingTree.toReplacementPathCoveringCapped W (L := L k) (f := f k)
                    M (toDetSamplingForest Ω) hcov
                  (C.coveringValue : ℝ) ≤
                    c * (f k : ℝ) * Real.exp (f k) * Real.log (n k) *
                      ((L k : ℝ) / (f k : ℝ)) ^ ((f k : ℝ) + ε k) ∧
                  (∀ F : Finset (V × V), F.card ≤ f k →
                    (DetSamplingTree.queryForestSteps (toDetSamplingForest Ω) F : ℝ) ≤
                      c * (f k : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (f k) * Real.log (n k) *
                        ((L k : ℝ) / (f k : ℝ)) ^ (ε k)) ∧
                  (∀ F : Finset (V × V),
                    ((C.query F).card : ℝ) ≤
                      c * (f k : ℝ) * Real.exp (f k) * Real.log (n k))}).toReal := by
  let B : ℕ → ℝ := fun k ↦ (L k : ℝ) / (f k : ℝ)
  let r : ℕ → ℝ := fun k ↦ (f k : ℝ) / Real.log (B k)
  let ε : ℕ → ℝ := fun k ↦
    (4 + 2 * Real.log 2) * Real.sqrt (r k) + Real.log (2 * Real.log (B k)) / Real.log (B k)
  obtain ⟨hB_top, hlogB_top, hr0, hffL⟩ := small_f_ratio_limits hf hL_top hfo
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have hsqrt0 : Tendsto (fun k ↦ Real.sqrt (r k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr0
    have h1 : Tendsto (fun k ↦ (4 + 2 * Real.log 2) * Real.sqrt (r k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsqrt0.const_mul (4 + 2 * Real.log 2)
    have h2 : Tendsto (fun k ↦ Real.log (2 * Real.log (B k)) / Real.log (B k)) atTop (𝓝 0) :=
      (tendsto_log_mul_div_self_asymp (by norm_num : (0 : ℝ) < 2)).comp hlogB_top
    simpa only [add_zero] using h1.add h2
  refine ⟨6 * (7 + γ), ε, by linarith, hε0, ?_⟩
  filter_upwards [hB_top.eventually (eventually_ge_atTop (25 : ℝ)), hffL] with k hBk hffk
  intro V _ _ hcardV W
  obtain ⟨hh1, hcov_b, hstep_b, hq_b⟩ :=
    rand_small_f_bounds (n := n k) (f := f k) (L := L k) (L₁ := L k) (hn k) (hf k) le_rfl
      (Nat.le_succ _) hBk hffk hγ
  let h : ℕ := max 1 (Nat.floor (Real.sqrt ((f k : ℝ) * Real.log (B k))))
  have hLk_ge1 : 1 ≤ L k := by
    have h1 : 25 * (f k : ℝ) ≤ (L k : ℝ) := (le_div_iff₀ (by exact_mod_cast hf k)).mp hBk
    have h2 : (1 : ℝ) ≤ (f k : ℝ) := by exact_mod_cast hf k
    have h3 : (1 : ℝ) ≤ (L k : ℝ) := by linarith
    exact_mod_cast h3
  have hprob := lemma_correctness_capped W (L := L k) (f := f k) (L₀ := L k) (h := h) (γ := γ)
    (hcardV.symm ▸ hn k) (hf k) hLk_ge1 (Nat.min_le_left _ _) hh1
  dsimp only at hprob
  rw [hcardV] at hprob
  refine ⟨_, h, _, sec4CapM (n k) (f k) γ, _, _, hprob.trans (PMF.toOuterMeasure_toReal_mono _ ?_)⟩
  rintro Ω ⟨hcov, hcv, hqc, hqs⟩
  exact ⟨hcov, ((Nat.cast_le (α := ℝ)).mpr hcv).trans hcov_b,
    fun F hF ↦ ((Nat.cast_le (α := ℝ)).mpr (hqs F hF)).trans hstep_b,
    fun F ↦ ((Nat.cast_le (α := ℝ)).mpr (hqc F)).trans hq_b⟩

/-- **Theorem 5, Part 1 (Vertex failures)** (`thm:rand-trees`, `main.tex:382`, `f = o(log L)`):
The same randomized sampling-tree construction over vertex subsets achieves identical asymptotic
bounds w.h.p. for vertex-failure `(L, f)`-replacement path coverings. -/
theorem theorem_rand_trees_small_f_vertex {n f L : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ n k) (hf : ∀ k, 1 ≤ f k)
    (hL_top : Tendsto (fun k ↦ (L k : ℝ)) atTop atTop)
    (hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (L k)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ (c : ℝ) (ε : ℕ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
        Fintype.card V = n k →
        ∀ (W : WeightedDigraph V),
          ∃ (α h K M : ℕ) (p : ℝ≥0) (hp : p ≤ 1),
            1 - (n k : ℝ) ^ (-γ) ≤
              ((samplingForestPMF K α h V p hp).toOuterMeasure
                {Ω | ∃ hcov,
                  let C := DetSamplingTree.toVertexReplacementPathCoveringCapped W (L := L k)
                    (f := f k) M (toDetSamplingForest Ω) hcov
                  (C.coveringValue : ℝ) ≤
                    c * (f k : ℝ) * Real.exp (f k) * Real.log (n k) *
                      ((L k : ℝ) / (f k : ℝ)) ^ ((f k : ℝ) + ε k) ∧
                  (∀ F : Finset V, F.card ≤ f k →
                    (DetSamplingTree.queryForestSteps (toDetSamplingForest Ω) F : ℝ) ≤
                      c * (f k : ℝ) ^ ((5 : ℝ) / 2) * Real.exp (f k) * Real.log (n k) *
                        ((L k : ℝ) / (f k : ℝ)) ^ (ε k)) ∧
                  (∀ F : Finset V,
                    ((C.query F).card : ℝ) ≤
                      c * (f k : ℝ) * Real.exp (f k) * Real.log (n k))}).toReal := by
  let B : ℕ → ℝ := fun k ↦ (L k : ℝ) / (f k : ℝ)
  let r : ℕ → ℝ := fun k ↦ (f k : ℝ) / Real.log (B k)
  let ε : ℕ → ℝ := fun k ↦
    (4 + 2 * Real.log 2) * Real.sqrt (r k) + Real.log (2 * Real.log (B k)) / Real.log (B k)
  obtain ⟨hB_top, hlogB_top, hr0, hffL⟩ := small_f_ratio_limits hf hL_top hfo
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have hsqrt0 : Tendsto (fun k ↦ Real.sqrt (r k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr0
    have h1 : Tendsto (fun k ↦ (4 + 2 * Real.log 2) * Real.sqrt (r k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsqrt0.const_mul (4 + 2 * Real.log 2)
    have h2 : Tendsto (fun k ↦ Real.log (2 * Real.log (B k)) / Real.log (B k)) atTop (𝓝 0) :=
      (tendsto_log_mul_div_self_asymp (by norm_num : (0 : ℝ) < 2)).comp hlogB_top
    simpa only [add_zero] using h1.add h2
  refine ⟨6 * (7 + γ), ε, by linarith, hε0, ?_⟩
  filter_upwards [hB_top.eventually (eventually_ge_atTop (25 : ℝ)), hffL] with k hBk hffk
  intro V _ _ hcardV W
  obtain ⟨hh1, hcov_b, hstep_b, hq_b⟩ :=
    rand_small_f_bounds (n := n k) (f := f k) (L := L k) (L₁ := L k + 1) (hn k) (hf k)
      (Nat.le_succ _) le_rfl hBk hffk hγ
  let h : ℕ := max 1 (Nat.floor (Real.sqrt ((f k : ℝ) * Real.log (B k))))
  have hprob := lemma_correctness_vertex_capped W (L := L k) (f := f k) (L₁ := L k + 1) (h := h)
    (γ := γ) (hcardV.symm ▸ hn k) (hf k) (Nat.succ_pos _)
    (Nat.add_le_add_right (Nat.min_le_left _ _) 1) hh1
  dsimp only at hprob
  rw [hcardV] at hprob
  refine ⟨_, h, _, sec4CapM (n k) (f k) γ, _, _, hprob.trans (PMF.toOuterMeasure_toReal_mono _ ?_)⟩
  rintro Ω ⟨hcov, hcv, hqc, hqs⟩
  exact ⟨hcov, ((Nat.cast_le (α := ℝ)).mpr hcv).trans hcov_b,
    fun F hF ↦ ((Nat.cast_le (α := ℝ)).mpr (hqs F hF)).trans hstep_b,
    fun F ↦ ((Nat.cast_le (α := ℝ)).mpr (hqc F)).trans hq_b⟩

/-! ### Shared Algebraic Bounds for `f = o(log n)` -/

private theorem rand_large_f_bounds {n f L L₁ : ℕ} {γ : ℝ}
    (hf : 1 ≤ f) (hL : 1 ≤ L) (hL₁_ge1 : 1 ≤ L₁) (hL₁_le_n : L₁ ≤ n) (hL₁_le_L : L₁ ≤ L + 1)
    (hn25 : (25 : ℝ) ≤ (n : ℝ)) (hr : (f : ℝ) / Real.log (n : ℝ) ≤ 1) (hγ : 0 ≤ γ) :
    let r : ℝ := (f : ℝ) / Real.log (n : ℝ)
    let h : ℕ := max 1 (Nat.floor (Real.sqrt ((f : ℝ) * Real.log (n : ℝ))))
    let α : ℕ := Nat.ceil ((((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
    let K : ℕ := Nat.ceil (Real.exp (f : ℝ) * sec4ConstC ^ h *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))
    let M : ℕ := Nat.ceil (Real.exp (f : ℝ) *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))
    let ε : ℝ := (4 + 2 * Real.log 2) * Real.sqrt r + (1 + Real.log 3) * r +
      4 * Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
      Real.log (4 * (7 + γ)) / Real.log (n : ℝ)
    1 ≤ h ∧
    ((K * α ^ h : ℕ) : ℝ) ≤ max (((L : ℝ) / (f : ℝ)) ^ f) 1 * (n : ℝ) ^ ε ∧
    ((f * α * h * K : ℕ) : ℝ) ≤ (n : ℝ) ^ ε ∧
    ((min M K : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
  intro r h α K M ε
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge3 : (3 : ℝ) ≤ Real.log (n : ℝ) := three_le_log_of_25_le_sec4 hn25
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hf_pos : (0 : ℝ) < (f : ℝ) := by linarith
  have hr_nn : 0 ≤ r := div_nonneg (le_of_lt hf_pos) (le_of_lt hlogn_pos)
  have hf_eq : (f : ℝ) = r * Real.log (n : ℝ) := by simp only [r]; field_simp [ne_of_gt hlogn_pos]
  have hf_le_logn : (f : ℝ) ≤ Real.log (n : ℝ) := by rw [hf_eq]; nlinarith only [hr, hlogn_pos]
  have hh1 : 1 ≤ h := le_max_left _ _
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith only [hf_ge1, hlogn_ge3]
  have hh_eq : h = Nat.floor (Real.sqrt ((f : ℝ) * Real.log (n : ℝ))) := by
    simp only [h, max_eq_right_iff]
    exact Nat.le_floor (by simpa using hsqrt_ge1)
  have hh_le : (h : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log (n : ℝ)) := by
    rw [hh_eq]; exact Nat.floor_le (by positivity)
  have hh_ge : (1 / 2 : ℝ) * Real.sqrt ((f : ℝ) * Real.log (n : ℝ)) ≤ (h : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt ((f : ℝ) * Real.log (n : ℝ)))
    rw [← hh_eq] at hlt
    have hge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    linarith
  have hsqrt_eq : Real.sqrt ((f : ℝ) * Real.log (n : ℝ)) = Real.sqrt r * Real.log (n : ℝ) := by
    rw [hf_eq, show r * Real.log (n : ℝ) * Real.log (n : ℝ) = r * (Real.log (n : ℝ)) ^ 2 by ring,
      Real.sqrt_mul hr_nn, Real.sqrt_sq (le_of_lt hlogn_pos)]
  have hh_r : (h : ℝ) ≤ Real.sqrt r * Real.log (n : ℝ) := by linarith only [hh_le, hsqrt_eq]
  have hh_le_logn : (h : ℝ) ≤ Real.log (n : ℝ) := by
    have hsr : Real.sqrt r ≤ 1 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [hr]⟩
    exact hh_r.trans (by nlinarith only [hsr, hlogn_pos])
  have hfh_le : (f : ℝ) / (h : ℝ) ≤ 2 * Real.sqrt r := by
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    rw [div_le_iff₀ hhpos]
    have h1 : (1 / 2 : ℝ) * (Real.sqrt r * Real.log (n : ℝ)) ≤ (h : ℝ) := by
      linarith only [hh_ge, hsqrt_eq]
    have h2 : 2 * Real.sqrt r * ((1 / 2 : ℝ) * (Real.sqrt r * Real.log (n : ℝ))) = (f : ℝ) := by
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_nn
      calc 2 * Real.sqrt r * ((1 / 2 : ℝ) * (Real.sqrt r * Real.log (n : ℝ)))
          = (Real.sqrt r * Real.sqrt r) * Real.log (n : ℝ) := by ring
        _ = r * Real.log (n : ℝ) := by rw [hsq]
        _ = (f : ℝ) := hf_eq.symm
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.sqrt r by positivity)
    linarith only [h2, h3]
  have hL₁_le_nr : (L₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL₁_le_n
  have hbase_ge1 : (1 : ℝ) ≤ ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) := by
    rw [one_le_div hf_pos]; linarith [show (0 : ℝ) ≤ (L₁ : ℝ) by positivity]
  have hbase_le_n2 : ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hnum : (L₁ : ℝ) + (f : ℝ) ≤ 2 * (n : ℝ) := by
      linarith only [hL₁_le_nr, hf_le_logn, hlog_le_n]
    have hdiv : ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) ≤ (L₁ : ℝ) + (f : ℝ) :=
      div_le_self (by positivity) hf_ge1
    nlinarith only [hdiv, hnum, hn25]
  have hbase_pow_f : (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ f ≤
      (3 : ℝ) ^ f * max (((L : ℝ) / (f : ℝ)) ^ f) 1 := by
    by_cases hfl : f ≤ L
    · have hL₁_le_2L : (L₁ : ℝ) ≤ 2 * (L : ℝ) := by
        have : L₁ ≤ 2 * L := by omega
        exact_mod_cast this
      have hf_le_L : (f : ℝ) ≤ (L : ℝ) := by exact_mod_cast hfl
      have hdiv : ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) ≤ 3 * ((L : ℝ) / (f : ℝ)) := by
        have hnum : (L₁ : ℝ) + (f : ℝ) ≤ 3 * (L : ℝ) := by linarith only [hL₁_le_2L, hf_le_L]
        calc ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) ≤ (3 * (L : ℝ)) / (f : ℝ) :=
              div_le_div_of_nonneg_right hnum (le_of_lt hf_pos)
          _ = 3 * ((L : ℝ) / (f : ℝ)) := by ring
      calc (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ f
          ≤ (3 * ((L : ℝ) / (f : ℝ))) ^ f := pow_le_pow_left₀ (by positivity) hdiv f
        _ = (3 : ℝ) ^ f * ((L : ℝ) / (f : ℝ)) ^ f := mul_pow _ _ _
        _ ≤ (3 : ℝ) ^ f * max (((L : ℝ) / (f : ℝ)) ^ f) 1 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have hL₁_le_f : (L₁ : ℝ) ≤ (f : ℝ) := by
        have : L₁ ≤ f := by omega
        exact_mod_cast this
      have hdiv : ((L₁ : ℝ) + (f : ℝ)) / (f : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hf_pos]; linarith only [hL₁_le_f, hf_ge1]
      calc (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ f
          ≤ (3 : ℝ) ^ f := pow_le_pow_left₀ (by positivity) hdiv f
        _ = (3 : ℝ) ^ f * 1 := (mul_one _).symm
        _ ≤ (3 : ℝ) ^ f * max (((L : ℝ) / (f : ℝ)) ^ f) 1 :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hα_le : (α : ℝ) ≤ 2 * (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)) :=
    nat_ceil_le_two_mul_sec4 (Real.one_le_rpow hbase_ge1 (by positivity))
  have hα_rpow : (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)) ≤
      (n : ℝ) ^ (4 * Real.sqrt r) := by
    apply rpow_le_rpow_of_log_bound_sec4 (by linarith only [hn25]) (by positivity)
    rw [Real.log_rpow (by positivity)]
    have hlog_base : Real.log (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ))
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hbase_le_n2
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    calc (f : ℝ) / (h : ℝ) * Real.log (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ))
        ≤ (2 * Real.sqrt r) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul hfh_le hlog_base (Real.log_nonneg hbase_ge1) (by positivity)
      _ = 4 * Real.sqrt r * Real.log (n : ℝ) := by ring
  have h2h : (2 : ℝ) ^ h ≤ (n : ℝ) ^ (Real.log 2 * Real.sqrt r) := by
    apply rpow_le_rpow_of_log_bound_sec4 (by linarith only [hn25]) (by positivity)
    rw [Real.log_pow]
    calc (h : ℝ) * Real.log 2
        ≤ (Real.sqrt r * Real.log (n : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hh_r (Real.log_nonneg (by norm_num))
      _ = Real.log 2 * Real.sqrt r * Real.log (n : ℝ) := by ring
  have hexpf : Real.exp (f : ℝ) ≤ (n : ℝ) ^ r := by
    apply rpow_le_rpow_of_log_bound_sec4 (by linarith only [hn25]) (Real.exp_pos _)
    rw [Real.log_exp, hf_eq]
  have h3f : (3 : ℝ) ^ f ≤ (n : ℝ) ^ (Real.log 3 * r) := by
    apply rpow_le_rpow_of_log_bound_sec4 (by linarith only [hn25]) (by positivity)
    rw [Real.log_pow, hf_eq]; ring_nf; exact le_rfl
  have hlin_le : (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2 ≤
      (7 + γ) * (f : ℝ) * Real.log (n : ℝ) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2_le : Real.log 2 ≤ 2 * (f : ℝ) * Real.log (n : ℝ) := by
      nlinarith only [hlog2_le1, hf_ge1, hlogn_ge3]
    have hγf : γ * Real.log (n : ℝ) ≤ γ * (f : ℝ) * Real.log (n : ℝ) := by
      have : γ ≤ γ * (f : ℝ) := by nlinarith only [hf_ge1, hγ]
      nlinarith only [this, hlogn_ge3]
    nlinarith only [hf_ge1, hlogn_ge3, hlog2_le, hγf]
  have hlin_ge1 : (1 : ℝ) ≤ (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2 := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [hf_ge1, hlogn_ge3, hγ, hlog2_nn]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (f : ℝ) := Real.one_le_exp (Nat.cast_nonneg f)
  have hC_ge1 : (1 : ℝ) ≤ sec4ConstC ^ h := one_le_pow₀ one_le_sec4ConstC
  have hM_le : (M : ℝ) ≤ 2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) := by
    have hbase : 1 ≤ Real.exp (f : ℝ) * ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2) :=
      by nlinarith only [hexp_ge1, hlin_ge1]
    have hceil := nat_ceil_le_two_mul_sec4 hbase
    have hmul := mul_le_mul_of_nonneg_left hlin_le (le_of_lt (Real.exp_pos (f : ℝ)))
    linarith only [hceil, hmul]
  have hK_le : (K : ℝ) ≤
      2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ h := by
    have h1 : 1 ≤ Real.exp (f : ℝ) * sec4ConstC ^ h := by nlinarith only [hexp_ge1, hC_ge1]
    have hbase : 1 ≤ Real.exp (f : ℝ) * sec4ConstC ^ h *
        ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2) := by
      nlinarith only [h1, hlin_ge1]
    have hceil := nat_ceil_le_two_mul_sec4 hbase
    have hCh : sec4ConstC ^ h ≤ (2 : ℝ) ^ h :=
      pow_le_pow_left₀ (le_of_lt sec4ConstC_pos) sec4ConstC_le_two h
    have hmul1 : Real.exp (f : ℝ) * sec4ConstC ^ h ≤ Real.exp (f : ℝ) * (2 : ℝ) ^ h :=
      mul_le_mul_of_nonneg_left hCh (le_of_lt (Real.exp_pos (f : ℝ)))
    have hmul2 := mul_le_mul hmul1 hlin_le (by linarith only [hlin_ge1]) (by positivity)
    calc (K : ℝ) ≤ 2 * (Real.exp (f : ℝ) * sec4ConstC ^ h *
            ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2)) := hceil
      _ ≤ 2 * ((Real.exp (f : ℝ) * (2 : ℝ) ^ h) * ((7 + γ) * (f : ℝ) * Real.log (n : ℝ))) := by
          linarith only [hmul2]
      _ = 2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ h := by ring
  have hpoly_rpow : 4 * (7 + γ) * (2 * Real.log (n : ℝ)) ^ 4 ≤
      (n : ℝ) ^ (4 * Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
        Real.log (4 * (7 + γ)) / Real.log (n : ℝ)) := by
    apply rpow_le_rpow_of_log_bound_sec4 (by linarith only [hn25]) (by positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
    have : (4 * Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
          Real.log (4 * (7 + γ)) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log (4 * (7 + γ)) + 4 * Real.log (2 * Real.log (n : ℝ)) := by
      field_simp [hne]; ring
    linarith
  have hpref_small : 2 * (7 + γ) * (f : ℝ) * Real.log (n : ℝ) ≤
      4 * (7 + γ) * (2 * Real.log (n : ℝ)) ^ 4 := by
    have h1 : (f : ℝ) * Real.log (n : ℝ) ≤ (2 * Real.log (n : ℝ)) ^ 2 := by
      nlinarith only [hf_le_logn, hlogn_ge3]
    have hge1 : (1 : ℝ) ≤ (2 * Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge3]
    have h2 : (2 * Real.log (n : ℝ)) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 4 := by
      have : (2 * Real.log (n : ℝ)) ^ 4 = (2 * Real.log (n : ℝ)) ^ 2 * (2 * Real.log (n : ℝ)) ^ 2 :=
        by ring
      nlinarith only [this, hge1]
    have hle : (f : ℝ) * Real.log (n : ℝ) ≤ (2 * Real.log (n : ℝ)) ^ 4 := h1.trans h2
    have h4nn : 0 ≤ (2 * Real.log (n : ℝ)) ^ 4 := by positivity
    nlinarith only [hle, hγ, h4nn]
  refine ⟨hh1, ?_, ?_, ?_⟩
  · push_cast
    have hαh : (α : ℝ) ^ h ≤ (2 : ℝ) ^ h * ((3 : ℝ) ^ f * max (((L : ℝ) / (f : ℝ)) ^ f) 1) := by
      calc (α : ℝ) ^ h
          ≤ (2 * (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ))) ^ h :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hα_le h
        _ = (2 : ℝ) ^ h * ((((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ))) ^ h :=
            mul_pow _ _ _
        _ = (2 : ℝ) ^ h * (((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ f := by
            congr 1
            rw [← Real.rpow_natCast _ h, ← Real.rpow_mul (by positivity)]
            have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [show (f : ℝ) / (h : ℝ) * (h : ℝ) = (f : ℝ) by field_simp, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ h * ((3 : ℝ) ^ f * max (((L : ℝ) / (f : ℝ)) ^ f) 1) :=
            mul_le_mul_of_nonneg_left hbase_pow_f (by positivity)
    have hcomb : (n : ℝ) ^ (4 * Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
          Real.log (4 * (7 + γ)) / Real.log (n : ℝ)) *
        (n : ℝ) ^ r * (n : ℝ) ^ (Real.log 2 * Real.sqrt r) *
        (n : ℝ) ^ (Real.log 2 * Real.sqrt r) * (n : ℝ) ^ (Real.log 3 * r) ≤ (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        ← Real.rpow_add hn_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn25])
      simp only [ε]; nlinarith only [Real.sqrt_nonneg r]
    have hm1 := mul_le_mul (hpref_small.trans hpoly_rpow) hexpf (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 h2h (by positivity) (by positivity)
    have hm3 := mul_le_mul hm2 h2h (by positivity) (by positivity)
    have hm4 := mul_le_mul hm3 h3f (by positivity) (by positivity)
    calc (K : ℝ) * (α : ℝ) ^ h
        ≤ (2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ h) *
            ((2 : ℝ) ^ h * ((3 : ℝ) ^ f * max (((L : ℝ) / (f : ℝ)) ^ f) 1)) :=
          mul_le_mul hK_le hαh (by positivity) (by positivity)
      _ = max (((L : ℝ) / (f : ℝ)) ^ f) 1 *
            ((2 * (7 + γ) * (f : ℝ) * Real.log (n : ℝ)) * Real.exp (f : ℝ) *
              (2 : ℝ) ^ h * (2 : ℝ) ^ h * (3 : ℝ) ^ f) := by ring
      _ ≤ max (((L : ℝ) / (f : ℝ)) ^ f) 1 * (n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left (hm4.trans hcomb) (le_trans (by norm_num) (le_max_right _ _))
  · push_cast
    have hpoly : 4 * (7 + γ) * (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ) ≤
        4 * (7 + γ) * (2 * Real.log (n : ℝ)) ^ 4 := by
      have hf1 : (f : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hf_le_logn, hlogn_pos]
      have hh1' : (h : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hh_le_logn, hlogn_pos]
      have hl1 : Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith only [hlogn_pos]
      have p1 : (f : ℝ) * (h : ℝ) ≤ (2 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul hf1 hh1' (Nat.cast_nonneg _) (by positivity)
      have p2 : (f : ℝ) * Real.log (n : ℝ) ≤ (2 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul hf1 hl1 (le_of_lt hlogn_pos) (by positivity)
      have p3 := mul_le_mul p1 p2 (by positivity) (by positivity)
      have hprod : (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ) ≤ (2 * Real.log (n : ℝ)) ^ 4 := by
        calc (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ)
            = ((f : ℝ) * (h : ℝ)) * ((f : ℝ) * Real.log (n : ℝ)) := by ring
          _ ≤ ((2 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ))) *
              ((2 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ))) := p3
          _ = (2 * Real.log (n : ℝ)) ^ 4 := by ring
      nlinarith only [hprod, hγ]
    have hcomb : (n : ℝ) ^ (4 * Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
          Real.log (4 * (7 + γ)) / Real.log (n : ℝ)) *
        (n : ℝ) ^ (4 * Real.sqrt r) * (n : ℝ) ^ r * (n : ℝ) ^ (Real.log 2 * Real.sqrt r) ≤
        (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn25])
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      simp only [ε]; nlinarith only [hlog2_nn, hlog3_nn, hr_nn, Real.sqrt_nonneg r]
    have hα_b : (α : ℝ) ≤ 2 * (n : ℝ) ^ (4 * Real.sqrt r) :=
      hα_le.trans (mul_le_mul_of_nonneg_left hα_rpow (by norm_num))
    have hm1 := mul_le_mul_of_nonneg_left hα_b (Nat.cast_nonneg f)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg h)
    have hm3 := mul_le_mul hm2 hK_le (Nat.cast_nonneg K) (by positivity)
    have hrearr : (f : ℝ) * (2 * (n : ℝ) ^ (4 * Real.sqrt r)) * (h : ℝ) *
          (2 * (7 + γ) * (f : ℝ) * Real.exp (f : ℝ) * Real.log (n : ℝ) * (2 : ℝ) ^ h) =
        (4 * (7 + γ) * (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ)) *
          (n : ℝ) ^ (4 * Real.sqrt r) * Real.exp (f : ℝ) * (2 : ℝ) ^ h := by ring
    rw [hrearr] at hm3
    have ha := mul_le_mul_of_nonneg_right (hpoly.trans hpoly_rpow)
      (show 0 ≤ (n : ℝ) ^ (4 * Real.sqrt r) by positivity)
    have hb := mul_le_mul ha hexpf (by positivity) (by positivity)
    have hc := mul_le_mul hb h2h (by positivity) (by positivity)
    exact hm3.trans (hc.trans hcomb)
  · have hmin_le : ((min M K : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.min_le_left M K
    have hcomb : (n : ℝ) ^ (4 * Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
          Real.log (4 * (7 + γ)) / Real.log (n : ℝ)) * (n : ℝ) ^ r ≤ (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn25])
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      simp only [ε]; nlinarith only [hlog2_nn, hlog3_nn, hr_nn, Real.sqrt_nonneg r]
    have hm := mul_le_mul (hpref_small.trans hpoly_rpow) hexpf (by positivity) (by positivity)
    calc ((min M K : ℕ) : ℝ) ≤ (M : ℝ) := hmin_le
      _ ≤ (2 * (7 + γ) * (f : ℝ) * Real.log (n : ℝ)) * Real.exp (f : ℝ) := by linarith only [hM_le]
      _ ≤ (n : ℝ) ^ ε := hm.trans hcomb

private theorem large_f_eps_tendsto {n f : ℕ → ℕ}
    (hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (n k)) atTop (𝓝 0))
    (γ : ℝ) :
    let r : ℕ → ℝ := fun k ↦ (f k : ℝ) / Real.log (n k)
    Tendsto (fun k ↦ (4 + 2 * Real.log 2) * Real.sqrt (r k) + (1 + Real.log 3) * r k +
      4 * Real.log (2 * Real.log (n k)) / Real.log (n k) +
      Real.log (4 * (7 + γ)) / Real.log (n k)) atTop (𝓝 0) := by
  intro r
  have hlogn_top : Tendsto (fun k ↦ Real.log (n k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn_top
  have hsqrt0 : Tendsto (fun k ↦ Real.sqrt (r k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hfo
  have h1 : Tendsto (fun k ↦ (4 + 2 * Real.log 2) * Real.sqrt (r k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsqrt0.const_mul (4 + 2 * Real.log 2)
  have h2 : Tendsto (fun k ↦ (1 + Real.log 3) * r k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hfo.const_mul (1 + Real.log 3)
  have hloglog0 : Tendsto (fun k ↦ Real.log (2 * Real.log (n k)) / Real.log (n k)) atTop (𝓝 0) :=
    (tendsto_log_mul_div_self_asymp (by norm_num : (0 : ℝ) < 2)).comp hlogn_top
  have h3 : Tendsto (fun k ↦ 4 * Real.log (2 * Real.log (n k)) / Real.log (n k)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hloglog0.const_mul 4
  have h4 : Tendsto (fun k ↦ Real.log (4 * (7 + γ)) / Real.log (n k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogn_top
  simpa only [add_zero] using ((h1.add h2).add h3).add h4

/-- **Theorem 5, Part 2 (Edge failures)** (`thm:rand-trees`, `main.tex:386-387`, `f = o(log n)`):
For any sequences `n, f, L : ℕ → ℕ` with `f k ≥ 1`, `L k ≥ 1`, `n k → ∞`, and
`f k / log (n k) → 0`, and any `γ ≥ 0`, there exists `ε k → 0` such that eventually, for every
`n k`-vertex positively weighted digraph `W`, the randomized sampling-tree forest succeeds with
probability at least `1 - (n k)^(-γ)` in producing an `(L k, f k)`-RPC with:
- covering value `≤ max ((L k / f k)^(f k)) 1 * (n k)^(ε k)` (hence
  `(L k / f k)^(f k) * (n k)^(ε k)` whenever `f k ≤ L k`; see
  `counterexample_theorem3_second_clause_small_L` when `L k < f k`),
- query time `≤ (n k)^(ε k)`,
- deterministic subfamily size `|𝒢_F| ≤ (n k)^(ε k)`. -/
theorem theorem_rand_trees_large_f {n f L : ℕ → ℕ}
    (hf : ∀ k, 1 ≤ f k) (hL : ∀ k, 1 ≤ L k)
    (hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (n k)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
        Fintype.card V = n k →
        ∀ (W : WeightedDigraph V),
          ∃ (α h K M : ℕ) (p : ℝ≥0) (hp : p ≤ 1),
            1 - (n k : ℝ) ^ (-γ) ≤
              ((samplingForestPMF K α h (V × V) p hp).toOuterMeasure
                {Ω | ∃ hcov,
                  let C := DetSamplingTree.toReplacementPathCoveringCapped W (L := L k) (f := f k)
                    M (toDetSamplingForest Ω) hcov
                  (C.coveringValue : ℝ) ≤
                    max (((L k : ℝ) / (f k : ℝ)) ^ (f k)) 1 * (n k : ℝ) ^ (ε k) ∧
                  (f k ≤ L k → (C.coveringValue : ℝ) ≤
                    ((L k : ℝ) / (f k : ℝ)) ^ (f k) * (n k : ℝ) ^ (ε k)) ∧
                  (∀ F : Finset (V × V), F.card ≤ f k →
                    (DetSamplingTree.queryForestSteps (toDetSamplingForest Ω) F : ℝ) ≤
                      (n k : ℝ) ^ (ε k)) ∧
                  (∀ F : Finset (V × V),
                    ((C.query F).card : ℝ) ≤ (n k : ℝ) ^ (ε k))}).toReal := by
  let r : ℕ → ℝ := fun k ↦ (f k : ℝ) / Real.log (n k)
  let ε : ℕ → ℝ := fun k ↦
    (4 + 2 * Real.log 2) * Real.sqrt (r k) + (1 + Real.log 3) * r k +
      4 * Real.log (2 * Real.log (n k)) / Real.log (n k) +
      Real.log (4 * (7 + γ)) / Real.log (n k)
  refine ⟨ε, large_f_eps_tendsto hn_top hfo γ, ?_⟩
  filter_upwards [hn_top.eventually (eventually_ge_atTop (25 : ℝ)),
    hfo.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with k hnk hrk
  intro V _ _ hcardV W
  have hnk_nat : 25 ≤ n k := by exact_mod_cast hnk
  let L₀ : ℕ := min (L k) (n k - 1)
  have hL₀_ge1 : 1 ≤ L₀ := le_min (hL k) (by omega)
  have hL₀_le_n : L₀ ≤ n k := (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
  have hL₀_le_L1 : L₀ ≤ L k + 1 := (Nat.min_le_left _ _).trans (Nat.le_succ _)
  obtain ⟨hh1, hcov_b, hstep_b, hq_b⟩ :=
    rand_large_f_bounds (n := n k) (f := f k) (L := L k) (L₁ := L₀) (hf k) (hL k)
      hL₀_ge1 hL₀_le_n hL₀_le_L1 hnk hrk hγ
  let h : ℕ := max 1 (Nat.floor (Real.sqrt ((f k : ℝ) * Real.log (n k))))
  have hprob := lemma_correctness_capped W (L := L k) (f := f k) (L₀ := L₀) (h := h) (γ := γ)
    (by omega) (hf k) hL₀_ge1 (by simp [L₀, hcardV]) hh1
  dsimp only at hprob
  rw [hcardV] at hprob
  refine ⟨_, h, _, sec4CapM (n k) (f k) γ, _, _, hprob.trans (PMF.toOuterMeasure_toReal_mono _ ?_)⟩
  rintro Ω ⟨hcov, hcv, hqc, hqs⟩
  have hcv_le :
      ((DetSamplingTree.toReplacementPathCoveringCapped W (L := L k) (f := f k)
        (sec4CapM (n k) (f k) γ) (toDetSamplingForest Ω) hcov).coveringValue : ℝ) ≤
      max (((L k : ℝ) / (f k : ℝ)) ^ (f k)) 1 * (n k : ℝ) ^ (ε k) :=
    ((Nat.cast_le (α := ℝ)).mpr hcv).trans hcov_b
  refine ⟨hcov, hcv_le, fun hfl ↦ ?_, fun F hF ↦ ?_, fun F ↦ ?_⟩
  · have hge1 : (1 : ℝ) ≤ ((L k : ℝ) / (f k : ℝ)) ^ (f k) := by
      have hratio : (1 : ℝ) ≤ (L k : ℝ) / (f k : ℝ) :=
        (one_le_div (by exact_mod_cast hf k)).mpr (by exact_mod_cast hfl)
      exact one_le_pow₀ hratio
    rwa [max_eq_left hge1] at hcv_le
  · exact ((Nat.cast_le (α := ℝ)).mpr (hqs F hF)).trans hstep_b
  · exact ((Nat.cast_le (α := ℝ)).mpr (hqc F)).trans hq_b

/-- **Theorem 5, Part 2 (Vertex failures)** (`thm:rand-trees`, `main.tex:382, 386-387`,
`f = o(log n)`): vertex-failure counterpart of `theorem_rand_trees_large_f`. -/
theorem theorem_rand_trees_large_f_vertex {n f L : ℕ → ℕ}
    (hf : ∀ k, 1 ≤ f k) (hL : ∀ k, 1 ≤ L k)
    (hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (n k)) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
        Fintype.card V = n k →
        ∀ (W : WeightedDigraph V),
          ∃ (α h K M : ℕ) (p : ℝ≥0) (hp : p ≤ 1),
            1 - (n k : ℝ) ^ (-γ) ≤
              ((samplingForestPMF K α h V p hp).toOuterMeasure
                {Ω | ∃ hcov,
                  let C := DetSamplingTree.toVertexReplacementPathCoveringCapped W (L := L k)
                    (f := f k) M (toDetSamplingForest Ω) hcov
                  (C.coveringValue : ℝ) ≤
                    max (((L k : ℝ) / (f k : ℝ)) ^ (f k)) 1 * (n k : ℝ) ^ (ε k) ∧
                  (f k ≤ L k → (C.coveringValue : ℝ) ≤
                    ((L k : ℝ) / (f k : ℝ)) ^ (f k) * (n k : ℝ) ^ (ε k)) ∧
                  (∀ F : Finset V, F.card ≤ f k →
                    (DetSamplingTree.queryForestSteps (toDetSamplingForest Ω) F : ℝ) ≤
                      (n k : ℝ) ^ (ε k)) ∧
                  (∀ F : Finset V,
                    ((C.query F).card : ℝ) ≤ (n k : ℝ) ^ (ε k))}).toReal := by
  let r : ℕ → ℝ := fun k ↦ (f k : ℝ) / Real.log (n k)
  let ε : ℕ → ℝ := fun k ↦
    (4 + 2 * Real.log 2) * Real.sqrt (r k) + (1 + Real.log 3) * r k +
      4 * Real.log (2 * Real.log (n k)) / Real.log (n k) +
      Real.log (4 * (7 + γ)) / Real.log (n k)
  refine ⟨ε, large_f_eps_tendsto hn_top hfo γ, ?_⟩
  filter_upwards [hn_top.eventually (eventually_ge_atTop (25 : ℝ)),
    hfo.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with k hnk hrk
  intro V _ _ hcardV W
  have hnk_nat : 25 ≤ n k := by exact_mod_cast hnk
  let L₁ : ℕ := min (L k) (n k - 1) + 1
  have hL₁_ge1 : 1 ≤ L₁ := Nat.succ_pos _
  have hL₁_le_n : L₁ ≤ n k := by
    have : min (L k) (n k - 1) ≤ n k - 1 := Nat.min_le_right _ _
    omega
  have hL₁_le_L1 : L₁ ≤ L k + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1
  obtain ⟨hh1, hcov_b, hstep_b, hq_b⟩ :=
    rand_large_f_bounds (n := n k) (f := f k) (L := L k) (L₁ := L₁) (hf k) (hL k)
      hL₁_ge1 hL₁_le_n hL₁_le_L1 hnk hrk hγ
  let h : ℕ := max 1 (Nat.floor (Real.sqrt ((f k : ℝ) * Real.log (n k))))
  have hprob := lemma_correctness_vertex_capped W (L := L k) (f := f k) (L₁ := L₁) (h := h)
    (γ := γ) (by omega) (hf k) hL₁_ge1 (by simp [L₁, hcardV]) hh1
  dsimp only at hprob
  rw [hcardV] at hprob
  refine ⟨_, h, _, sec4CapM (n k) (f k) γ, _, _, hprob.trans (PMF.toOuterMeasure_toReal_mono _ ?_)⟩
  rintro Ω ⟨hcov, hcv, hqc, hqs⟩
  have hcv_le :
      ((DetSamplingTree.toVertexReplacementPathCoveringCapped W (L := L k) (f := f k)
        (sec4CapM (n k) (f k) γ) (toDetSamplingForest Ω) hcov).coveringValue : ℝ) ≤
      max (((L k : ℝ) / (f k : ℝ)) ^ (f k)) 1 * (n k : ℝ) ^ (ε k) :=
    ((Nat.cast_le (α := ℝ)).mpr hcv).trans hcov_b
  refine ⟨hcov, hcv_le, fun hfl ↦ ?_, fun F hF ↦ ?_, fun F ↦ ?_⟩
  · have hge1 : (1 : ℝ) ≤ ((L k : ℝ) / (f k : ℝ)) ^ (f k) := by
      have hratio : (1 : ℝ) ≤ (L k : ℝ) / (f k : ℝ) :=
        (one_le_div (by exact_mod_cast hf k)).mpr (by exact_mod_cast hfl)
      exact one_le_pow₀ hratio
    rwa [max_eq_left hge1] at hcv_le
  · exact ((Nat.cast_le (α := ℝ)).mpr (hqs F hF)).trans hstep_b
  · exact ((Nat.cast_le (α := ℝ)).mpr (hqc F)).trans hq_b

end Papers.arxiv_2604_27966
