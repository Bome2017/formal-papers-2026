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

public import Papers.arxiv_2604_27966.DeterministicRPC
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Bounds for Deterministic RPCs (`arXiv:2604.27966`, Theorem 2)

This module instantiates `deterministic_rpc_explicit` (`DeterministicRPC.lean`) to prove both
asymptotic regimes of **Theorem 2** (`thm:det-trees`, `main.tex:294-308`):
- `theorem_det_trees_small_f`: `f = o(log L)` gives covering value `Õ(f L^{f + o(1)})`,
  query time `Õ(f^{5/2} L^{o(1)})`, and subfamily size `|𝒢_F| = Õ(f L^{o(1)})`;
- `theorem_det_trees_large_f`: `f = o(log n)` gives covering value `L^f n^{o(1)}`,
  query time `n^{o(1)}`, and subfamily size `|𝒢_F| = n^{o(1)}`.

## Main results

* `Papers.arxiv_2604_27966.theorem_det_trees_small_f`: Theorem 2 (`f = o(log L)`).
* `Papers.arxiv_2604_27966.theorem_det_trees_large_f`: Theorem 2 (`f = o(log n)`).
-/

public section

namespace Papers.arxiv_2604_27966

open Filter Topology

private theorem nat_ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) :
    (Nat.ceil x : ℝ) ≤ 2 * x := by
  have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

private theorem rpow_le_rpow_of_log_bound {B X E : ℝ} (hB : 1 < B) (hX : 0 < X)
    (h : Real.log X ≤ E * Real.log B) : X ≤ B ^ E := by
  rw [← Real.exp_log hX, Real.rpow_def_of_pos (by linarith)]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem tendsto_log_mul_div_self {c : ℝ} (hc : 0 < c) :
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

private theorem exp_three_lt_25 : Real.exp 3 < 25 := by
  have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : (Real.exp 1) ^ 2 < 2.72 ^ 2 := by nlinarith
  have h3 : Real.exp 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by
    rw [← pow_succ, ← Real.exp_nat_mul]; norm_num
  rw [h3]; nlinarith

private theorem three_le_log_of_25_le {x : ℝ} (hx : 25 ≤ x) : (3 : ℝ) ≤ Real.log x := by
  have hlog := Real.log_lt_log (Real.exp_pos 3) (lt_of_lt_of_le exp_three_lt_25 hx)
  rw [Real.log_exp] at hlog; linarith

private theorem half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : (1 / 2 : ℝ) ≤ Real.log x := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_le_log (Real.exp_pos _) (hexp.trans hx)
  rwa [Real.log_exp] at hlog

private theorem one_le_log_of_25_le {x : ℝ} (hx : 25 ≤ x) : (1 : ℝ) ≤ Real.log x := by
  have := three_le_log_of_25_le hx; linarith

private theorem det_small_f_at {n f L : ℕ} (hn : 2 ≤ n) (hf : 1 ≤ f)
    (hL25 : (25 : ℝ) ≤ (L : ℝ))
    (hr : (f : ℝ) / Real.log (L : ℝ) ≤ 1 / (8 * (Real.log 4) ^ 2 + 8))
    (V : Type) [Fintype V] [DecidableEq V] (hcardV : Fintype.card V = n)
    (W : WeightedDigraph V) :
    let r := (f : ℝ) / Real.log (L : ℝ)
    let ε := (Real.log 11 + 2) * Real.sqrt (2 * r) +
      Real.log 25 * r + Real.log (2 * Real.log (L : ℝ)) / Real.log (L : ℝ)
    ∃ (α h K : ℕ) (forest : Fin K → DetSamplingTree (V × V) α h), ∃ hcov,
      let C := DetSamplingTree.toReplacementPathCovering W (L := L) (f := f) forest hcov
      (C.coveringValue : ℝ) ≤ 32 * (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ ((f : ℝ) + ε) ∧
      (∀ F : Finset (V × V), F.card ≤ f →
        (DetSamplingTree.queryForestSteps forest F : ℝ) ≤
          32 * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.log (n : ℝ) * (L : ℝ) ^ ε) ∧
      (∀ F : Finset (V × V),
        ((C.query F).card : ℝ) ≤ 32 * (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ ε) := by
  intro r ε
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlogL_ge1 : (1 : ℝ) ≤ Real.log (L : ℝ) := one_le_log_of_25_le hL25
  have hlogL_pos : 0 < Real.log (L : ℝ) := by linarith
  have hlog25_le : Real.log 25 ≤ Real.log (L : ℝ) := Real.log_le_log (by norm_num) hL25
  have hlog25L : Real.log (25 * (L : ℝ)) ≤ 2 * Real.log (L : ℝ) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hL_pos)]; linarith
  have hlog25L_ge : Real.log (L : ℝ) ≤ Real.log (25 * (L : ℝ)) :=
    Real.log_le_log hL_pos (by linarith)
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hr_nn : 0 ≤ r := div_nonneg (Nat.cast_nonneg f) (le_of_lt hlogL_pos)
  have hf_eq : (f : ℝ) = r * Real.log (L : ℝ) := by simp only [r]; field_simp
  let h : ℕ := max 1 (Nat.floor (Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ)))))
  have hh1 : 1 ≤ h := le_max_left _ _
  have hlog25L_ge3 : (3 : ℝ) ≤ Real.log (25 * (L : ℝ)) :=
    three_le_log_of_25_le (by linarith)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith only [hf_ge1, hlog25L_ge3]
  have hh_eq : h = Nat.floor (Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ)))) := by
    simp only [h, max_eq_right_iff]
    exact Nat.le_floor (by simpa using hsqrt_ge1)
  have hh_le : (h : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))) := by
    rw [hh_eq]; exact Nat.floor_le (by positivity)
  have hh_ge : (1 / 2 : ℝ) * Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))) ≤ (h : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))))
    rw [← hh_eq] at hlt
    have hge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    linarith
  have h4 : (4 : ℝ) ≤ (25 * (L : ℝ)) ^ ((1 : ℝ) / (h : ℝ)) := by
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hr' : (f : ℝ) * (Real.log 4) ^ 2 ≤ (1 / 2 : ℝ) * Real.log (L : ℝ) := by
      have hden : 0 < 8 * (Real.log 4) ^ 2 + 8 := by positivity
      have h1 : r * (8 * (Real.log 4) ^ 2 + 8) ≤ 1 := (le_div_iff₀ hden).mp hr
      have h2 : r * (Real.log 4) ^ 2 ≤ 1 / 8 := by nlinarith only [h1, hr_nn]
      rw [hf_eq]
      nlinarith only [h2, hlogL_pos]
    have hh_sq : (h : ℝ) ^ 2 ≤ (f : ℝ) * Real.log (25 * (L : ℝ)) := by
      calc (h : ℝ) ^ 2 ≤ (Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg h) hh_le 2
        _ = (f : ℝ) * Real.log (25 * (L : ℝ)) := Real.sq_sqrt (by positivity)
    have hsq : (Real.log 4 * (h : ℝ)) ^ 2 ≤ (Real.log (25 * (L : ℝ))) ^ 2 := by
      calc (Real.log 4 * (h : ℝ)) ^ 2
          = (Real.log 4) ^ 2 * (h : ℝ) ^ 2 := by ring
        _ ≤ (Real.log 4) ^ 2 * ((f : ℝ) * Real.log (25 * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hh_sq (sq_nonneg _)
        _ = ((f : ℝ) * (Real.log 4) ^ 2) * Real.log (25 * (L : ℝ)) := by ring
        _ ≤ ((1 / 2 : ℝ) * Real.log (L : ℝ)) * Real.log (25 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hr' (by linarith)
        _ ≤ Real.log (25 * (L : ℝ)) * Real.log (25 * (L : ℝ)) := by
            nlinarith only [hlog25L_ge, hlogL_pos]
        _ = (Real.log (25 * (L : ℝ))) ^ 2 := (sq _).symm
    have hlog4_le : Real.log 4 * (h : ℝ) ≤ Real.log (25 * (L : ℝ)) := by
      nlinarith only [hsq, hlog4_pos, hlog25L_ge3, Nat.cast_nonneg (α := ℝ) h]
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hdiv : Real.log 4 ≤ Real.log (25 * (L : ℝ)) * (1 / (h : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hhpos]; linarith
    rw [Real.rpow_def_of_pos (by positivity)]
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (25 * (L : ℝ)) * (1 / (h : ℝ))) := Real.exp_le_exp.mpr hdiv
  have hL_nat : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  let α : ℕ := Nat.ceil ((25 * (L : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
  let K : ℕ := Nat.ceil ((11 / 2 : ℝ) ^ h *
    ((3 * (f : ℝ) + 3) * Real.log (Fintype.card V))) + 1
  obtain ⟨forest, hcov, hcov_val, hquery_card, hquery_steps⟩ :=
    deterministic_rpc_explicit W (L := L) (f := f) (L₀ := L) (h := h)
      (hcardV.symm ▸ hn) hf hL_nat (Nat.min_le_left _ _) hh1 h4
  let C := DetSamplingTree.toReplacementPathCovering W (L := L) (f := f) forest hcov
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn_ge2
  have hK_le : (K : ℝ) ≤ 14 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h := by
    have hK_eq : (K : ℝ) =
        (Nat.ceil ((11 / 2 : ℝ) ^ h * ((3 * (f : ℝ) + 3) * Real.log (n : ℝ))) : ℝ) + 1 := by
      simp [K, hcardV]
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ (11 / 2 : ℝ) ^ h *
      ((3 * (f : ℝ) + 3) * Real.log (n : ℝ)) by positivity)
    have h11 : (1 : ℝ) ≤ (11 / 2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    have hfl : (1 / 2 : ℝ) ≤ (f : ℝ) * Real.log (n : ℝ) := by nlinarith only [hf_ge1, hlogn_ge]
    have h3f : (3 * (f : ℝ) + 3) * Real.log (n : ℝ) ≤ 6 * (f : ℝ) * Real.log (n : ℝ) := by
      nlinarith only [hf_ge1, hlogn_ge]
    have hprod : (11 / 2 : ℝ) ^ h * ((3 * (f : ℝ) + 3) * Real.log (n : ℝ)) ≤
        6 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h := by
      have := mul_le_mul_of_nonneg_left h3f (show (0 : ℝ) ≤ (11 / 2 : ℝ) ^ h by positivity)
      linarith
    have h2 : (2 : ℝ) ≤ 4 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h := by
      nlinarith only [hfl, h11]
    linarith only [hK_eq, hceil_lt, hprod, h2]
  have hα_base_ge1 : (1 : ℝ) ≤ (25 * (L : ℝ)) ^ ((f : ℝ) / (h : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hα_le : (α : ℝ) ≤ 2 * (25 * (L : ℝ)) ^ ((f : ℝ) / (h : ℝ)) :=
    nat_ceil_le_two_mul hα_base_ge1
  have hsqrt_r : Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))) ≤
      Real.sqrt (2 * r) * Real.log (L : ℝ) := by
    have h1 : (f : ℝ) * Real.log (25 * (L : ℝ)) ≤ (2 * r) * (Real.log (L : ℝ)) ^ 2 := by
      have hrl : 0 ≤ r * Real.log (L : ℝ) := mul_nonneg hr_nn (le_of_lt hlogL_pos)
      calc (f : ℝ) * Real.log (25 * (L : ℝ))
          = (r * Real.log (L : ℝ)) * Real.log (25 * (L : ℝ)) := by rw [hf_eq]
        _ ≤ (r * Real.log (L : ℝ)) * (2 * Real.log (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog25L hrl
        _ = (2 * r) * (Real.log (L : ℝ)) ^ 2 := by ring
    calc Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ)))
        ≤ Real.sqrt ((2 * r) * (Real.log (L : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (2 * r) * Real.sqrt ((Real.log (L : ℝ)) ^ 2) :=
          Real.sqrt_mul (by linarith) _
      _ = Real.sqrt (2 * r) * Real.log (L : ℝ) := by rw [Real.sqrt_sq (le_of_lt hlogL_pos)]
  have hh_r : (h : ℝ) ≤ Real.sqrt (2 * r) * Real.log (L : ℝ) := hh_le.trans hsqrt_r
  have hfh_le : (f : ℝ) / (h : ℝ) * Real.log (25 * (L : ℝ)) ≤
      2 * Real.sqrt (2 * r) * Real.log (L : ℝ) := by
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have h1 : (f : ℝ) / (h : ℝ) * Real.log (25 * (L : ℝ)) ≤
        2 * Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hhpos]
      have hsq : Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))) *
          Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))) =
          (f : ℝ) * Real.log (25 * (L : ℝ)) := Real.mul_self_sqrt (by positivity)
      nlinarith only [hh_ge, hsq, Real.sqrt_nonneg ((f : ℝ) * Real.log (25 * (L : ℝ)))]
    linarith only [h1, hsqrt_r]
  have h11h : (11 / 2 : ℝ) ^ h ≤ (L : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r)) := by
    apply rpow_le_rpow_of_log_bound (by linarith only [hL25]) (by positivity)
    rw [Real.log_pow]
    have hlog_11_2 : Real.log (11 / 2 : ℝ) ≤ Real.log 11 :=
      Real.log_le_log (by norm_num) (by norm_num)
    calc (h : ℝ) * Real.log (11 / 2 : ℝ)
        ≤ (h : ℝ) * Real.log 11 := mul_le_mul_of_nonneg_left hlog_11_2 (Nat.cast_nonneg _)
      _ ≤ (Real.sqrt (2 * r) * Real.log (L : ℝ)) * Real.log 11 :=
          mul_le_mul_of_nonneg_right hh_r (Real.log_nonneg (by norm_num))
      _ = Real.log 11 * Real.sqrt (2 * r) * Real.log (L : ℝ) := by ring
  have h2h : (2 : ℝ) ^ h ≤ (L : ℝ) ^ (Real.log 2 * Real.sqrt (2 * r)) := by
    apply rpow_le_rpow_of_log_bound (by linarith only [hL25]) (by positivity)
    rw [Real.log_pow]
    calc (h : ℝ) * Real.log 2
        ≤ (Real.sqrt (2 * r) * Real.log (L : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hh_r (Real.log_nonneg (by norm_num))
      _ = Real.log 2 * Real.sqrt (2 * r) * Real.log (L : ℝ) := by ring
  have h25f : (25 : ℝ) ^ f ≤ (L : ℝ) ^ (Real.log 25 * r) := by
    apply rpow_le_rpow_of_log_bound (by linarith only [hL25]) (by positivity)
    rw [Real.log_pow, hf_eq]; ring_nf; exact le_rfl
  have hε_tail_nn : 0 ≤ Real.log (2 * Real.log (L : ℝ)) / Real.log (L : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith only [hlogL_ge1])) (le_of_lt hlogL_pos)
  refine ⟨α, h, K, forest, hcov, ?_, ?_, ?_⟩
  · have hαh : (α : ℝ) ^ h ≤ (2 : ℝ) ^ h * (25 : ℝ) ^ f * (L : ℝ) ^ f := by
      calc (α : ℝ) ^ h
          ≤ (2 * (25 * (L : ℝ)) ^ ((f : ℝ) / (h : ℝ))) ^ h :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hα_le h
        _ = (2 : ℝ) ^ h * ((25 * (L : ℝ)) ^ ((f : ℝ) / (h : ℝ))) ^ h := mul_pow _ _ _
        _ = (2 : ℝ) ^ h * (25 * (L : ℝ)) ^ f := by
            congr 1
            rw [← Real.rpow_natCast _ h, ← Real.rpow_mul (by positivity)]
            have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [show (f : ℝ) / (h : ℝ) * (h : ℝ) = (f : ℝ) by field_simp, Real.rpow_natCast]
        _ = (2 : ℝ) ^ h * (25 : ℝ) ^ f * (L : ℝ) ^ f := by rw [mul_pow]; ring
    have hcov_r : (C.coveringValue : ℝ) ≤ (K : ℝ) * (α : ℝ) ^ h := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hcov_val
    have hpow_comb : (11 / 2 : ℝ) ^ h * (2 : ℝ) ^ h * (25 : ℝ) ^ f * (L : ℝ) ^ f ≤
        (L : ℝ) ^ ((f : ℝ) + ε) := by
      have hm1 := mul_le_mul h11h h2h (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 h25f (by positivity) (by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ (L : ℝ) ^ f by positivity)
      refine hm3.trans ?_
      rw [← Real.rpow_natCast (L : ℝ) f, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos,
        ← Real.rpow_add hL_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hL25])
      have hlog2_le2 : Real.log 2 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [ε]
      nlinarith only [hlog2_le2, hε_tail_nn, Real.sqrt_nonneg (2 * r)]
    calc (C.coveringValue : ℝ)
        ≤ (K : ℝ) * (α : ℝ) ^ h := hcov_r
      _ ≤ (14 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h) *
            ((2 : ℝ) ^ h * (25 : ℝ) ^ f * (L : ℝ) ^ f) :=
          mul_le_mul hK_le hαh (by positivity) (by positivity)
      _ = 14 * (f : ℝ) * Real.log (n : ℝ) *
            ((11 / 2 : ℝ) ^ h * (2 : ℝ) ^ h * (25 : ℝ) ^ f * (L : ℝ) ^ f) := by ring
      _ ≤ 14 * (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ ((f : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
      _ ≤ 32 * (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ ((f : ℝ) + ε) := by
          have : 0 ≤ (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ ((f : ℝ) + ε) := by positivity
          linarith only [this]
  · intro F hF
    have hst_r : (DetSamplingTree.queryForestSteps forest F : ℝ) ≤
        (f : ℝ) * (α : ℝ) * (h : ℝ) * (K : ℝ) := by
      simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (hquery_steps F hF)
    have hα_rpow : (25 * (L : ℝ)) ^ ((f : ℝ) / (h : ℝ)) ≤ (L : ℝ) ^ (2 * Real.sqrt (2 * r)) := by
      apply rpow_le_rpow_of_log_bound (by linarith only [hL25]) (by positivity)
      rw [Real.log_rpow (by positivity)]
      exact hfh_le
    have hh_f_log : (h : ℝ) ≤ Real.sqrt (f : ℝ) * (2 * Real.log (L : ℝ)) := by
      calc (h : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log (25 * (L : ℝ))) := hh_le
        _ ≤ Real.sqrt ((f : ℝ) * (2 * Real.log (L : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog25L (Nat.cast_nonneg _))
        _ = Real.sqrt (f : ℝ) * Real.sqrt (2 * Real.log (L : ℝ)) :=
            Real.sqrt_mul (Nat.cast_nonneg _) _
        _ ≤ Real.sqrt (f : ℝ) * (2 * Real.log (L : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            rw [Real.sqrt_le_iff]
            exact ⟨by linarith only [hlogL_ge1], by nlinarith only [hlogL_ge1]⟩
    have h2logL_rpow : 2 * Real.log (L : ℝ) ≤
        (L : ℝ) ^ (Real.log (2 * Real.log (L : ℝ)) / Real.log (L : ℝ)) := by
      apply rpow_le_rpow_of_log_bound (by linarith only [hL25]) (by linarith only [hlogL_ge1])
      rw [div_mul_cancel₀ _ (ne_of_gt hlogL_pos)]
    have hf52 : (f : ℝ) * Real.sqrt (f : ℝ) * (f : ℝ) = (f : ℝ) ^ ((5 : ℝ) / 2) := by
      have hfpos : (0 : ℝ) < (f : ℝ) := by linarith only [hf_ge1]
      rw [Real.sqrt_eq_rpow]
      calc (f : ℝ) * (f : ℝ) ^ ((1 : ℝ) / 2) * (f : ℝ)
          = (f : ℝ) ^ (1 : ℝ) * (f : ℝ) ^ ((1 : ℝ) / 2) * (f : ℝ) ^ (1 : ℝ) := by
            simp [Real.rpow_one]
        _ = (f : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2 + 1) := by
            rw [← Real.rpow_add hfpos, ← Real.rpow_add hfpos]
        _ = (f : ℝ) ^ ((5 : ℝ) / 2) := by congr 1; norm_num
    have hpow_comb : (L : ℝ) ^ (2 * Real.sqrt (2 * r)) *
          (L : ℝ) ^ (Real.log (2 * Real.log (L : ℝ)) / Real.log (L : ℝ)) *
          (L : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r)) ≤ (L : ℝ) ^ ε := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hL25])
      have hlog25_nn : 0 ≤ Real.log 25 := Real.log_nonneg (by norm_num)
      simp only [ε]; nlinarith only [hlog25_nn, hr_nn]
    have hα_b : (α : ℝ) ≤ 2 * (L : ℝ) ^ (2 * Real.sqrt (2 * r)) :=
      hα_le.trans (mul_le_mul_of_nonneg_left hα_rpow (by norm_num))
    have hh_b : (h : ℝ) ≤
        Real.sqrt (f : ℝ) * (L : ℝ) ^ (Real.log (2 * Real.log (L : ℝ)) / Real.log (L : ℝ)) :=
      hh_f_log.trans (mul_le_mul_of_nonneg_left h2logL_rpow (Real.sqrt_nonneg _))
    have hK_b : (K : ℝ) ≤
        14 * (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r)) :=
      hK_le.trans (mul_le_mul_of_nonneg_left h11h (by positivity))
    have hm1 := mul_le_mul_of_nonneg_left hα_b (Nat.cast_nonneg f)
    have hm2 := mul_le_mul hm1 hh_b (Nat.cast_nonneg h) (by positivity)
    have hm3 := mul_le_mul hm2 hK_b (Nat.cast_nonneg K) (by positivity)
    have hrearr : (f : ℝ) * (2 * (L : ℝ) ^ (2 * Real.sqrt (2 * r))) *
          (Real.sqrt (f : ℝ) * (L : ℝ) ^ (Real.log (2 * Real.log (L : ℝ)) / Real.log (L : ℝ))) *
          (14 * (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r))) =
        28 * ((f : ℝ) * Real.sqrt (f : ℝ) * (f : ℝ)) * Real.log (n : ℝ) *
          ((L : ℝ) ^ (2 * Real.sqrt (2 * r)) *
           (L : ℝ) ^ (Real.log (2 * Real.log (L : ℝ)) / Real.log (L : ℝ)) *
           (L : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r))) := by ring
    rw [hrearr, hf52] at hm3
    calc (DetSamplingTree.queryForestSteps forest F : ℝ)
        ≤ (f : ℝ) * (α : ℝ) * (h : ℝ) * (K : ℝ) := hst_r
      _ ≤ 28 * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.log (n : ℝ) *
            ((L : ℝ) ^ (2 * Real.sqrt (2 * r)) *
             (L : ℝ) ^ (Real.log (2 * Real.log (L : ℝ)) / Real.log (L : ℝ)) *
             (L : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r))) := hm3
      _ ≤ 28 * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.log (n : ℝ) * (L : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
      _ ≤ 32 * (f : ℝ) ^ ((5 : ℝ) / 2) * Real.log (n : ℝ) * (L : ℝ) ^ ε := by
          have : 0 ≤ (f : ℝ) ^ ((5 : ℝ) / 2) * Real.log (n : ℝ) * (L : ℝ) ^ ε := by positivity
          linarith only [this]
  · intro F
    have hq_r : ((C.query F).card : ℝ) ≤ (K : ℝ) := (Nat.cast_le (α := ℝ)).mpr (hquery_card F)
    have hpow : (11 / 2 : ℝ) ^ h ≤ (L : ℝ) ^ ε := by
      refine h11h.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL25]) ?_)
      have hlog25_nn : 0 ≤ Real.log 25 := Real.log_nonneg (by norm_num)
      simp only [ε]
      nlinarith only [hlog25_nn, hr_nn, hε_tail_nn, Real.sqrt_nonneg (2 * r)]
    calc ((C.query F).card : ℝ)
        ≤ (K : ℝ) := hq_r
      _ ≤ 14 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h := hK_le
      _ ≤ 14 * (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 32 * (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ ε := by
          have : 0 ≤ (f : ℝ) * Real.log (n : ℝ) * (L : ℝ) ^ ε := by positivity
          linarith only [this]

/-- **Theorem 2, Part 1** (`thm:det-trees`, `main.tex:294-302`, `f = o(log L)`):
For any sequences `n, f, L : ℕ → ℕ` with `n k ≥ 2`, `f k ≥ 1`, `L k → ∞`, and
`f k / log (L k) → 0`, there exist a universal constant `c > 0` and an exponent `ε k → 0`
such that for all sufficiently large `k` and every `n k`-vertex positively weighted digraph `W`,
there exists a deterministic `(L k, f k)`-replacement path covering with:
- covering value `≤ c * f k * log (n k) * (L k)^(f k + ε k)` (`Õ(f L^{f + o(1)})`),
- query time `≤ c * (f k)^(5/2) * log (n k) * (L k)^(ε k)` (`Õ(f^{5/2} L^{o(1)})`),
- subfamily size `|𝒢_F| ≤ c * f k * log (n k) * (L k)^(ε k)` (`Õ(f L^{o(1)})`). -/
theorem theorem_det_trees_small_f {n f L : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ n k) (hf : ∀ k, 1 ≤ f k)
    (hL_top : Tendsto (fun k ↦ (L k : ℝ)) atTop atTop)
    (hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (L k)) atTop (𝓝 0)) :
    ∃ (c : ℝ) (ε : ℕ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
        Fintype.card V = n k →
        ∀ (W : WeightedDigraph V),
          ∃ (α h K : ℕ) (forest : Fin K → DetSamplingTree (V × V) α h), ∃ hcov,
            let C := DetSamplingTree.toReplacementPathCovering W (L := L k) (f := f k) forest hcov
            (C.coveringValue : ℝ) ≤
              c * (f k : ℝ) * Real.log (n k) * (L k : ℝ) ^ ((f k : ℝ) + ε k) ∧
            (∀ F : Finset (V × V), F.card ≤ f k →
              (DetSamplingTree.queryForestSteps forest F : ℝ) ≤
                c * (f k : ℝ) ^ ((5 : ℝ) / 2) * Real.log (n k) * (L k : ℝ) ^ (ε k)) ∧
            (∀ F : Finset (V × V),
              ((C.query F).card : ℝ) ≤
                c * (f k : ℝ) * Real.log (n k) * (L k : ℝ) ^ (ε k)) := by
  let r : ℕ → ℝ := fun k ↦ (f k : ℝ) / Real.log (L k)
  let ε : ℕ → ℝ := fun k ↦
    (Real.log 11 + 2) * Real.sqrt (2 * r k) +
      Real.log 25 * r k + Real.log (2 * Real.log (L k)) / Real.log (L k)
  have hlogL_top : Tendsto (fun k ↦ Real.log (L k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hsqrt0 : Tendsto (fun k ↦ Real.sqrt (2 * r k)) atTop (𝓝 0) := by
    have h2r : Tendsto (fun k ↦ 2 * r k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hfo.const_mul 2
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h2r
  have hloglog0 : Tendsto (fun k ↦ Real.log (2 * Real.log (L k)) / Real.log (L k)) atTop (𝓝 0) :=
    (tendsto_log_mul_div_self (by norm_num : (0 : ℝ) < 2)).comp hlogL_top
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (Real.log 11 + 2) * Real.sqrt (2 * r k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsqrt0.const_mul (Real.log 11 + 2)
    have h2 : Tendsto (fun k ↦ Real.log 25 * r k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hfo.const_mul (Real.log 25)
    simpa only [add_zero] using (h1.add h2).add hloglog0
  refine ⟨32, ε, by norm_num, hε0, ?_⟩
  have hev_L : ∀ᶠ k in atTop, (25 : ℝ) ≤ (L k : ℝ) := hL_top.eventually (eventually_ge_atTop 25)
  have hev_r : ∀ᶠ k in atTop, r k ≤ 1 / (8 * (Real.log 4) ^ 2 + 8) :=
    hfo.eventually (eventually_le_nhds (by positivity))
  filter_upwards [hev_L, hev_r] with k hLk hrk
  intro V _ _ hcardV W
  exact det_small_f_at (hn k) (hf k) hLk hrk V hcardV W

private theorem det_large_f_at {n f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L)
    (hn25 : (25 : ℝ) ≤ (n : ℝ)) (hr : (f : ℝ) / Real.log (n : ℝ) ≤ 1)
    (V : Type) [Fintype V] [DecidableEq V] (hcardV : Fintype.card V = n)
    (W : WeightedDigraph V) :
    let r := (f : ℝ) / Real.log (n : ℝ)
    let ε := (Real.log 11 + 2) * Real.sqrt (2 * r) +
      (Real.log 25 + Real.log 16) * r +
      4 * Real.log (4 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
      Real.log 28 / Real.log (n : ℝ)
    ∃ (α h K : ℕ) (forest : Fin K → DetSamplingTree (V × V) α h), ∃ hcov,
      let C := DetSamplingTree.toReplacementPathCovering W (L := L) (f := f) forest hcov
      (C.coveringValue : ℝ) ≤ (L : ℝ) ^ f * (n : ℝ) ^ ε ∧
      (∀ F : Finset (V × V), F.card ≤ f →
        (DetSamplingTree.queryForestSteps forest F : ℝ) ≤ (n : ℝ) ^ ε) ∧
      (∀ F : Finset (V × V),
        ((C.query F).card : ℝ) ≤ (n : ℝ) ^ ε) := by
  intro r ε
  have hn_nat : 25 ≤ n := by exact_mod_cast hn25
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_25_le hn25
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog25_le : Real.log 25 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn25
  set L₀ : ℕ := min L (n - 1)
  have hL₀_ge1 : 1 ≤ L₀ := le_min hL (by omega)
  have hL₀_ge1_r : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_ge1
  have hL₀_le_n : (L₀ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
  have hL₀_le_L : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.min_le_left _ _
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by linarith
  have hlog25L₀_le : Real.log (25 * (L₀ : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log (25 * (L₀ : ℝ))
        ≤ Real.log (25 * (n : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 25 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hn_pos)
      _ ≤ 2 * Real.log (n : ℝ) := by linarith
  have hlog25L₀_ge3 : (3 : ℝ) ≤ Real.log (25 * (L₀ : ℝ)) :=
    three_le_log_of_25_le (by linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let h1_cap : ℕ := Nat.floor (Real.log (25 * (L₀ : ℝ)) / Real.log 4)
  let h2_cap : ℕ := Nat.floor (Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))))
  let h : ℕ := min h1_cap h2_cap
  have hh1_ge2 : 2 ≤ h1_cap := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, le_div_iff₀ hlog4_pos]
    have hlog16 : 2 * Real.log 4 = Real.log 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog16]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hh2_ge1 : 1 ≤ h2_cap := by
    apply Nat.le_floor
    rw [Nat.cast_one, Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [hf_ge1, hlog25L₀_ge3]
  have hh1 : 1 ≤ h := le_min (by omega) hh2_ge1
  have h4 : (4 : ℝ) ≤ (25 * (L₀ : ℝ)) ^ ((1 : ℝ) / (h : ℝ)) := by
    have hh_le_cap : (h : ℝ) ≤ Real.log (25 * (L₀ : ℝ)) / Real.log 4 := by
      calc (h : ℝ) ≤ (h1_cap : ℝ) := by exact_mod_cast Nat.min_le_left _ _
        _ ≤ Real.log (25 * (L₀ : ℝ)) / Real.log 4 := Nat.floor_le (by positivity)
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hdiv : Real.log 4 ≤ Real.log (25 * (L₀ : ℝ)) * (1 / (h : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hhpos]
      have := (le_div_iff₀ hlog4_pos).mp hh_le_cap
      linarith
    rw [Real.rpow_def_of_pos (by positivity)]
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (25 * (L₀ : ℝ)) * (1 / (h : ℝ))) := Real.exp_le_exp.mpr hdiv
  let α : ℕ := Nat.ceil ((25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
  let K : ℕ := Nat.ceil ((11 / 2 : ℝ) ^ h *
    ((3 * (f : ℝ) + 3) * Real.log (Fintype.card V))) + 1
  obtain ⟨forest, hcov, hcov_val, hquery_card, hquery_steps⟩ :=
    deterministic_rpc_explicit W (L := L) (f := f) (L₀ := L₀) (h := h)
      (by omega) hf hL₀_ge1 (by simp [L₀, hcardV]) hh1 h4
  let C := DetSamplingTree.toReplacementPathCovering W (L := L) (f := f) forest hcov
  have hr_nn : 0 ≤ r := div_nonneg (Nat.cast_nonneg f) (le_of_lt hlogn_pos)
  have hf_eq : (f : ℝ) = r * Real.log (n : ℝ) := by simp only [r]; field_simp
  have hf_le_logn : (f : ℝ) ≤ Real.log (n : ℝ) := by rw [hf_eq]; nlinarith only [hr, hlogn_pos]
  have hh_le_sqrt : (h : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))) := by
    calc (h : ℝ) ≤ (h2_cap : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      _ ≤ Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))) := Nat.floor_le (by positivity)
  have hsqrt_r : Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))) ≤
      Real.sqrt (2 * r) * Real.log (n : ℝ) := by
    have h1 : (f : ℝ) * Real.log (25 * (L₀ : ℝ)) ≤ (2 * r) * (Real.log (n : ℝ)) ^ 2 := by
      have hrl : 0 ≤ r * Real.log (n : ℝ) := mul_nonneg hr_nn (le_of_lt hlogn_pos)
      calc (f : ℝ) * Real.log (25 * (L₀ : ℝ))
          = (r * Real.log (n : ℝ)) * Real.log (25 * (L₀ : ℝ)) := by rw [hf_eq]
        _ ≤ (r * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog25L₀_le hrl
        _ = (2 * r) * (Real.log (n : ℝ)) ^ 2 := by ring
    calc Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ)))
        ≤ Real.sqrt ((2 * r) * (Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (2 * r) * Real.log (n : ℝ) := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (le_of_lt hlogn_pos)]
  have hh_r : (h : ℝ) ≤ Real.sqrt (2 * r) * Real.log (n : ℝ) := hh_le_sqrt.trans hsqrt_r
  have hK_le : (K : ℝ) ≤ 14 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h := by
    have h11 : (1 : ℝ) ≤ (11 / 2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    have hK_eq : (K : ℝ) =
        (Nat.ceil ((11 / 2 : ℝ) ^ h * ((3 * (f : ℝ) + 3) * Real.log (n : ℝ))) : ℝ) + 1 := by
      simp [K, hcardV]
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ (11 / 2 : ℝ) ^ h *
      ((3 * (f : ℝ) + 3) * Real.log (n : ℝ)) by positivity)
    have hfl : (1 : ℝ) ≤ (f : ℝ) * Real.log (n : ℝ) := by nlinarith only [hf_ge1, hlogn_ge1]
    have h3f : (3 * (f : ℝ) + 3) * Real.log (n : ℝ) ≤ 6 * (f : ℝ) * Real.log (n : ℝ) := by
      nlinarith only [hf_ge1, hlogn_ge1]
    have hprod : (11 / 2 : ℝ) ^ h * ((3 * (f : ℝ) + 3) * Real.log (n : ℝ)) ≤
        6 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h := by
      have := mul_le_mul_of_nonneg_left h3f (show (0 : ℝ) ≤ (11 / 2 : ℝ) ^ h by positivity)
      linarith
    have h2 : (2 : ℝ) ≤ 2 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h := by
      nlinarith only [hfl, h11]
    linarith only [hK_eq, hceil_lt, hprod, h2]
  have hα_le : (α : ℝ) ≤ 2 * (25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ)) :=
    nat_ceil_le_two_mul (Real.one_le_rpow (by linarith) (by positivity))
  have h11h : (11 / 2 : ℝ) ^ h ≤ (n : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r)) := by
    apply rpow_le_rpow_of_log_bound (by linarith only [hn25]) (by positivity)
    rw [Real.log_pow]
    have hlog_11_2 : Real.log (11 / 2 : ℝ) ≤ Real.log 11 :=
      Real.log_le_log (by norm_num) (by norm_num)
    calc (h : ℝ) * Real.log (11 / 2 : ℝ)
        ≤ (h : ℝ) * Real.log 11 := mul_le_mul_of_nonneg_left hlog_11_2 (Nat.cast_nonneg _)
      _ ≤ (Real.sqrt (2 * r) * Real.log (n : ℝ)) * Real.log 11 :=
          mul_le_mul_of_nonneg_right hh_r (Real.log_nonneg (by norm_num))
      _ = Real.log 11 * Real.sqrt (2 * r) * Real.log (n : ℝ) := by ring
  have h2h : (2 : ℝ) ^ h ≤ (n : ℝ) ^ (Real.log 2 * Real.sqrt (2 * r)) := by
    apply rpow_le_rpow_of_log_bound (by linarith only [hn25]) (by positivity)
    rw [Real.log_pow]
    calc (h : ℝ) * Real.log 2
        ≤ (Real.sqrt (2 * r) * Real.log (n : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hh_r (Real.log_nonneg (by norm_num))
      _ = Real.log 2 * Real.sqrt (2 * r) * Real.log (n : ℝ) := by ring
  have h25f : (25 : ℝ) ^ f ≤ (n : ℝ) ^ (Real.log 25 * r) := by
    apply rpow_le_rpow_of_log_bound (by linarith only [hn25]) (by positivity)
    rw [Real.log_pow, hf_eq]; ring_nf; exact le_rfl
  have hpoly_rpow : 28 * (4 * Real.log (n : ℝ)) ^ 4 ≤
      (n : ℝ) ^ (4 * Real.log (4 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
        Real.log 28 / Real.log (n : ℝ)) := by
    apply rpow_le_rpow_of_log_bound (by linarith only [hn25]) (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
    have : (4 * Real.log (4 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
          Real.log 28 / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log 28 + 4 * Real.log (4 * Real.log (n : ℝ)) := by
      field_simp [hlogn_ne]; ring
    linarith
  have hpref : 14 * (f : ℝ) * Real.log (n : ℝ) ≤ 28 * (4 * Real.log (n : ℝ)) ^ 4 := by
    have h1 : (f : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      nlinarith only [hf_le_logn, hlogn_pos]
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (4 * Real.log (n : ℝ)) ^ 2 := by
      nlinarith only [hlogn_ge1]
    have hge1 : (1 : ℝ) ≤ (4 * Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_ge1]
    have hpow4 : (4 * Real.log (n : ℝ)) ^ 2 ≤ (4 * Real.log (n : ℝ)) ^ 4 := by
      have : (4 * Real.log (n : ℝ)) ^ 4 = (4 * Real.log (n : ℝ)) ^ 2 * (4 * Real.log (n : ℝ)) ^ 2 :=
        by ring
      nlinarith only [this, hge1]
    linarith only [h1, hsq, hpow4]
  refine ⟨α, h, K, forest, hcov, ?_, ?_, ?_⟩
  · have hαh : (α : ℝ) ^ h ≤ (2 : ℝ) ^ h * (25 : ℝ) ^ f * (L : ℝ) ^ f := by
      calc (α : ℝ) ^ h
          ≤ (2 * (25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ))) ^ h :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hα_le h
        _ = (2 : ℝ) ^ h * ((25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ))) ^ h := mul_pow _ _ _
        _ = (2 : ℝ) ^ h * (25 * (L₀ : ℝ)) ^ f := by
            congr 1
            rw [← Real.rpow_natCast _ h, ← Real.rpow_mul (by positivity)]
            have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [show (f : ℝ) / (h : ℝ) * (h : ℝ) = (f : ℝ) by field_simp, Real.rpow_natCast]
        _ = (2 : ℝ) ^ h * (25 : ℝ) ^ f * (L₀ : ℝ) ^ f := by rw [mul_pow]; ring
        _ ≤ (2 : ℝ) ^ h * (25 : ℝ) ^ f * (L : ℝ) ^ f :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_of_lt hL₀_pos) hL₀_le_L _) (by positivity)
    have hcov_r : (C.coveringValue : ℝ) ≤ (K : ℝ) * (α : ℝ) ^ h := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hcov_val
    have hcomb : (n : ℝ) ^ (4 * Real.log (4 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
          Real.log 28 / Real.log (n : ℝ)) *
        (n : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r)) *
        (n : ℝ) ^ (Real.log 2 * Real.sqrt (2 * r)) *
        (n : ℝ) ^ (Real.log 25 * r) ≤ (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn25])
      have hlog2_le2 : Real.log 2 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      simp only [ε]
      nlinarith only [hlog2_le2, hlog16_nn, hr_nn, Real.sqrt_nonneg (2 * r)]
    have hm1 := mul_le_mul (hpref.trans hpoly_rpow) h11h (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 h2h (by positivity) (by positivity)
    have hm3 := mul_le_mul hm2 h25f (by positivity) (by positivity)
    calc (C.coveringValue : ℝ)
        ≤ (K : ℝ) * (α : ℝ) ^ h := hcov_r
      _ ≤ (14 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h) *
            ((2 : ℝ) ^ h * (25 : ℝ) ^ f * (L : ℝ) ^ f) :=
          mul_le_mul hK_le hαh (by positivity) (by positivity)
      _ = (L : ℝ) ^ f *
            ((14 * (f : ℝ) * Real.log (n : ℝ)) * (11 / 2 : ℝ) ^ h * (2 : ℝ) ^ h *
              (25 : ℝ) ^ f) := by ring
      _ ≤ (L : ℝ) ^ f * (n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left (hm3.trans hcomb) (by positivity)
  · intro F hF
    have hst_r : (DetSamplingTree.queryForestSteps forest F : ℝ) ≤
        (f : ℝ) * (α : ℝ) * (h : ℝ) * (K : ℝ) := by
      simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (hquery_steps F hF)
    have hα_rpow : (25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ)) ≤
        (n : ℝ) ^ (2 * Real.sqrt (2 * r) + Real.log 16 * r) := by
      apply rpow_le_rpow_of_log_bound (by linarith only [hn25]) (by positivity)
      rw [Real.log_rpow (by positivity)]
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      by_cases hbranch : h1_cap ≤ h2_cap
      · have hheq : h = h1_cap := min_eq_left hbranch
        have hlt : Real.log (25 * (L₀ : ℝ)) / Real.log 4 < (h1_cap : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [← hheq] at hlt
        have hh_ge : (1 / 2 : ℝ) * (Real.log (25 * (L₀ : ℝ)) / Real.log 4) ≤ (h : ℝ) := by
          have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
          linarith
        have hdiv : (f : ℝ) / (h : ℝ) * Real.log (25 * (L₀ : ℝ)) ≤
            2 * (f : ℝ) * Real.log 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hhpos]
          have h1 : (f : ℝ) * Real.log (25 * (L₀ : ℝ)) ≤
              (2 * (f : ℝ) * Real.log 4) *
                ((1 / 2 : ℝ) * (Real.log (25 * (L₀ : ℝ)) / Real.log 4)) := by
            field_simp [ne_of_gt hlog4_pos]; exact le_rfl
          exact h1.trans (mul_le_mul_of_nonneg_left hh_ge (by positivity))
        have hlog16 : 2 * Real.log 4 = Real.log 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
        have h16eq : 2 * (f : ℝ) * Real.log 4 = Real.log 16 * r * Real.log (n : ℝ) := by
          rw [hf_eq, ← hlog16]; ring
        have hnn : 0 ≤ 2 * Real.sqrt (2 * r) * Real.log (n : ℝ) := by positivity
        linarith only [hdiv, h16eq, hnn]
      · have hheq : h = h2_cap := min_eq_right (le_of_not_ge hbranch)
        have hlt : Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))) < (h2_cap : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [← hheq] at hlt
        have hh_ge : (1 / 2 : ℝ) * Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))) ≤ (h : ℝ) := by
          have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
          linarith
        have hdiv : (f : ℝ) / (h : ℝ) * Real.log (25 * (L₀ : ℝ)) ≤
            2 * Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hhpos]
          have hsq : Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))) *
              Real.sqrt ((f : ℝ) * Real.log (25 * (L₀ : ℝ))) =
              (f : ℝ) * Real.log (25 * (L₀ : ℝ)) := Real.mul_self_sqrt (by positivity)
          nlinarith only [hh_ge, hsq, Real.sqrt_nonneg ((f : ℝ) * Real.log (25 * (L₀ : ℝ)))]
        have hnn : 0 ≤ Real.log 16 * r * Real.log (n : ℝ) :=
          mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) hr_nn) (le_of_lt hlogn_pos)
        linarith only [hdiv, hsqrt_r, hnn]
    have hh_le_2logn : (h : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hsr : Real.sqrt (2 * r) ≤ 2 := by
        rw [Real.sqrt_le_iff]; constructor <;> linarith only [hr]
      exact hh_r.trans (mul_le_mul_of_nonneg_right hsr (le_of_lt hlogn_pos))
    have hpoly : 28 * (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ) ≤
        28 * (4 * Real.log (n : ℝ)) ^ 4 := by
      have hf1 : (f : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith only [hf_le_logn, hlogn_pos]
      have hh1' : (h : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith only [hh_le_2logn, hlogn_pos]
      have hl1 : Real.log (n : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith only [hlogn_pos]
      have p1 : (f : ℝ) * (h : ℝ) ≤ (4 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
        mul_le_mul hf1 hh1' (Nat.cast_nonneg _) (by positivity)
      have p2 : (f : ℝ) * Real.log (n : ℝ) ≤ (4 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
        mul_le_mul hf1 hl1 (le_of_lt hlogn_pos) (by positivity)
      have p3 := mul_le_mul p1 p2 (by positivity) (by positivity)
      have hprod : (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ) ≤ (4 * Real.log (n : ℝ)) ^ 4 := by
        calc (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ)
            = ((f : ℝ) * (h : ℝ)) * ((f : ℝ) * Real.log (n : ℝ)) := by ring
          _ ≤ ((4 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ))) *
              ((4 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ))) := p3
          _ = (4 * Real.log (n : ℝ)) ^ 4 := by ring
      linarith only [hprod]
    have hcomb : (n : ℝ) ^ (4 * Real.log (4 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
          Real.log 28 / Real.log (n : ℝ)) *
        (n : ℝ) ^ (2 * Real.sqrt (2 * r) + Real.log 16 * r) *
        (n : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r)) ≤ (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn25])
      have hlog25_nn : 0 ≤ Real.log 25 := Real.log_nonneg (by norm_num)
      simp only [ε]; nlinarith only [hlog25_nn, hr_nn]
    have hα_b : (α : ℝ) ≤ 2 * (n : ℝ) ^ (2 * Real.sqrt (2 * r) + Real.log 16 * r) :=
      hα_le.trans (mul_le_mul_of_nonneg_left hα_rpow (by norm_num))
    have hstep1 : (f : ℝ) * (α : ℝ) * (h : ℝ) * (K : ℝ) ≤
        (28 * (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ)) *
          (n : ℝ) ^ (2 * Real.sqrt (2 * r) + Real.log 16 * r) *
          (11 / 2 : ℝ) ^ h := by
      have hm1 := mul_le_mul_of_nonneg_left hα_b (Nat.cast_nonneg f)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg h)
      have hm3 := mul_le_mul hm2 hK_le (Nat.cast_nonneg K) (by positivity)
      calc (f : ℝ) * (α : ℝ) * (h : ℝ) * (K : ℝ)
          ≤ (f : ℝ) * (2 * (n : ℝ) ^ (2 * Real.sqrt (2 * r) + Real.log 16 * r)) *
              (h : ℝ) * (14 * (f : ℝ) * Real.log (n : ℝ) * (11 / 2 : ℝ) ^ h) := hm3
        _ = (28 * (f : ℝ) * (h : ℝ) * (f : ℝ) * Real.log (n : ℝ)) *
              (n : ℝ) ^ (2 * Real.sqrt (2 * r) + Real.log 16 * r) *
              (11 / 2 : ℝ) ^ h := by ring
    have hm_a := mul_le_mul_of_nonneg_right (hpoly.trans hpoly_rpow)
      (show 0 ≤ (n : ℝ) ^ (2 * Real.sqrt (2 * r) + Real.log 16 * r) by positivity)
    have hm_b := mul_le_mul hm_a h11h (by positivity) (by positivity)
    exact (hst_r.trans hstep1).trans (hm_b.trans hcomb)
  · intro F
    have hq_r : ((C.query F).card : ℝ) ≤ (K : ℝ) := (Nat.cast_le (α := ℝ)).mpr (hquery_card F)
    have hcomb : (n : ℝ) ^ (4 * Real.log (4 * Real.log (n : ℝ)) / Real.log (n : ℝ) +
          Real.log 28 / Real.log (n : ℝ)) *
        (n : ℝ) ^ (Real.log 11 * Real.sqrt (2 * r)) ≤ (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn25])
      have hlog25_nn : 0 ≤ Real.log 25 := Real.log_nonneg (by norm_num)
      have hlog16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      simp only [ε]
      nlinarith only [hlog25_nn, hlog16_nn, hr_nn, Real.sqrt_nonneg (2 * r)]
    have hm := mul_le_mul (hpref.trans hpoly_rpow) h11h (by positivity) (by positivity)
    exact (hq_r.trans hK_le).trans (hm.trans hcomb)

/-- **Theorem 2, Part 2** (`thm:det-trees`, `main.tex:306-308`, `f = o(log n)`):
For any sequences `n, f, L : ℕ → ℕ` with `f k ≥ 1`, `L k ≥ 1`, `n k → ∞`, and
`f k / log (n k) → 0`, there exists `ε k → 0` such that for all sufficiently large `k` and every
`n k`-vertex positively weighted digraph `W`, there exists a deterministic `(L k, f k)`-RPC with:
- covering value `≤ (L k)^(f k) * (n k)^(ε k)` (`L^f n^{o(1)}`),
- query time `≤ (n k)^(ε k)` (`n^{o(1)}`),
- subfamily size `|𝒢_F| ≤ (n k)^(ε k)` (`n^{o(1)}`). -/
theorem theorem_det_trees_large_f {n f L : ℕ → ℕ}
    (hf : ∀ k, 1 ≤ f k) (hL : ∀ k, 1 ≤ L k)
    (hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (n k)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
        Fintype.card V = n k →
        ∀ (W : WeightedDigraph V),
          ∃ (α h K : ℕ) (forest : Fin K → DetSamplingTree (V × V) α h), ∃ hcov,
            let C := DetSamplingTree.toReplacementPathCovering W (L := L k) (f := f k) forest hcov
            (C.coveringValue : ℝ) ≤ (L k : ℝ) ^ (f k) * (n k : ℝ) ^ (ε k) ∧
            (∀ F : Finset (V × V), F.card ≤ f k →
              (DetSamplingTree.queryForestSteps forest F : ℝ) ≤ (n k : ℝ) ^ (ε k)) ∧
            (∀ F : Finset (V × V),
              ((C.query F).card : ℝ) ≤ (n k : ℝ) ^ (ε k)) := by
  let r : ℕ → ℝ := fun k ↦ (f k : ℝ) / Real.log (n k)
  let ε : ℕ → ℝ := fun k ↦
    (Real.log 11 + 2) * Real.sqrt (2 * r k) +
      (Real.log 25 + Real.log 16) * r k +
      4 * Real.log (4 * Real.log (n k)) / Real.log (n k) +
      Real.log 28 / Real.log (n k)
  have hlogn_top : Tendsto (fun k ↦ Real.log (n k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn_top
  have hsqrt0 : Tendsto (fun k ↦ Real.sqrt (2 * r k)) atTop (𝓝 0) := by
    have h2r : Tendsto (fun k ↦ 2 * r k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hfo.const_mul 2
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h2r
  have hloglog0 : Tendsto (fun k ↦ Real.log (4 * Real.log (n k)) / Real.log (n k)) atTop (𝓝 0) :=
    (tendsto_log_mul_div_self (by norm_num : (0 : ℝ) < 4)).comp hlogn_top
  have hinvlog0 : Tendsto (fun k ↦ Real.log 28 / Real.log (n k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogn_top
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (Real.log 11 + 2) * Real.sqrt (2 * r k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsqrt0.const_mul (Real.log 11 + 2)
    have h2 : Tendsto (fun k ↦ (Real.log 25 + Real.log 16) * r k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hfo.const_mul (Real.log 25 + Real.log 16)
    have h3 : Tendsto (fun k ↦ 4 * Real.log (4 * Real.log (n k)) / Real.log (n k)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_div_assoc] using hloglog0.const_mul 4
    simpa only [add_zero] using ((h1.add h2).add h3).add hinvlog0
  refine ⟨ε, hε0, ?_⟩
  have hev_n : ∀ᶠ k in atTop, (25 : ℝ) ≤ (n k : ℝ) := hn_top.eventually (eventually_ge_atTop 25)
  have hev_r : ∀ᶠ k in atTop, r k ≤ 1 := hfo.eventually (eventually_le_nhds (by norm_num))
  filter_upwards [hev_n, hev_r] with k hnk hrk
  intro V _ _ hcardV W
  exact det_large_f_at (hf k) (hL k) hnk hrk V hcardV W

end Papers.arxiv_2604_27966
