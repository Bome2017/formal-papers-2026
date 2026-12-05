module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_22488.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense-Box or Separator Lemma in $\ell_\infty^d$ (Section 2.2)

Formalization of Remark (`main.tex:720-725`) and Lemma 2.5 (`lem:dense-ball-sep`,
`main.tex:709-718`, restating Indyk, JCSS 2001, Lemma 1) under standard Lean axioms.

## Main definitions

- `SeparatorOrDenseBox`: output carrier for Lemma 2.5 (either an axis-aligned hyperplane
  separator $H_i(t)$ or a dense-box center $x^* \in T$).
- `indykSteps`, `indykRadius`: explicit step count $K = \lceil \ln(\ln(4d)/\ln 2)/\rho \rceil + 1$
  and dense-box radius $r = 4K + 6 = O(\rho^{-1} \log\log d)$.
- `ballCard`: cardinality of $B_T(x, r) = \{y \in T \mid \|x - y\|_\infty \le r\}$.
- `denseBallOrSeparator`: deterministic $O(d|T|)$-time real-RAM algorithm returning either a
  balanced separator or a dense box.

## Main results

- `indyk_log_ineq_iff`, `indyk_log_ineq_implies_rpow_sum`: Remark (`main.tex:720-725`) relating
  Indyk's logarithmic inequality to $\alpha^{1-\rho} + \gamma^{1-\rho} \ge 1$.
- `lem_dense_ball_sep`: full correctness and $O(d|T|)$ running-time bound for Lemma 2.5
  (`lem:dense-ball-sep`, `main.tex:709-718`).
-/

public section

namespace Papers.arxiv_2608_22488

/-! ### Remark (`main.tex:720-725`) -/

/-- Equivalence of Indyk's logarithmic separator inequality and
$\beta \le \gamma^{1/(1+\rho)} - \gamma$ (Remark, `main.tex:720-725`). -/
theorem indyk_log_ineq_iff {β γ ρ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hbg : β + γ < 1)
    (hρ : 0 < ρ) :
    Real.logb (1 / (β + γ)) ((β + γ) / γ) ≤ ρ ↔ β ≤ γ ^ (1 / (1 + ρ)) - γ := by
  have hbg_pos : 0 < β + γ := by linarith
  have hlog_neg : Real.log (β + γ) < 0 := Real.log_neg hbg_pos hbg
  have hlog_inv_pos : 0 < Real.log (1 / (β + γ)) := by
    rw [one_div, Real.log_inv]
    linarith
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  rw [Real.logb, div_le_iff₀ hlog_inv_pos, one_div, Real.log_inv, Real.log_div hbg_pos.ne' hγ.ne']
  constructor
  · intro h
    have h1 : (1 + ρ) * Real.log (β + γ) ≤ Real.log γ := by linarith
    have h2 : Real.log (β + γ) ≤ (1 / (1 + ρ)) * Real.log γ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h1ρ_pos]
      linarith
    have h3 : Real.log (β + γ) ≤ Real.log (γ ^ (1 / (1 + ρ))) := by
      rw [Real.log_rpow hγ]
      linarith
    have h4 : β + γ ≤ γ ^ (1 / (1 + ρ)) :=
      (Real.log_le_log_iff hbg_pos (Real.rpow_pos_of_pos hγ _)).1 h3
    linarith
  · intro h
    have h4 : β + γ ≤ γ ^ (1 / (1 + ρ)) := by linarith
    have h3 : Real.log (β + γ) ≤ Real.log (γ ^ (1 / (1 + ρ))) :=
      Real.log_le_log hbg_pos h4
    rw [Real.log_rpow hγ] at h3
    have h2 : (1 + ρ) * Real.log (β + γ) ≤ Real.log γ := by
      have hmul := mul_le_mul_of_nonneg_left h3 h1ρ_pos.le
      rw [← mul_assoc, mul_one_div_cancel h1ρ_pos.ne', one_mul] at hmul
      exact hmul
    linarith

/-- Indyk's separator inequality implies $\alpha^{1-\rho} + \gamma^{1-\rho} \ge 1$
(Remark, `main.tex:720-725`). -/
theorem indyk_log_ineq_implies_rpow_sum {α β γ ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hγ : 0 < γ) (hsum : α + β + γ = 1)
    (hbg : β + γ < 1) (hρ0 : 0 < ρ)
    (hlog : Real.logb (1 / (β + γ)) ((β + γ) / γ) ≤ ρ) :
    1 ≤ α ^ (1 - ρ) + γ ^ (1 - ρ) := by
  have hβle : β ≤ γ ^ (1 / (1 + ρ)) - γ :=
    (indyk_log_ineq_iff hβ hγ hbg hρ0).1 hlog
  have hγ1 : γ ≤ 1 := by linarith
  have hexp : 1 - ρ ≤ 1 / (1 + ρ) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ρ)]
    nlinarith
  have hγ_rpow : γ ^ (1 / (1 + ρ)) ≤ γ ^ (1 - ρ) :=
    Real.rpow_le_rpow_of_exponent_ge hγ hγ1 hexp
  have hα_rpow : α ≤ α ^ (1 - ρ) := by
    by_cases hαz : α = 0
    · subst hαz; exact Real.rpow_nonneg le_rfl _
    · have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      simpa using Real.rpow_le_rpow_of_exponent_ge hαpos hα1 (by linarith : 1 - ρ ≤ 1)
  linarith

/-! ### Output carrier and explicit radius parameters -/

/-- Output of the dense-box or separator algorithm (Lemma 2.5, `main.tex:709-718`). -/
inductive SeparatorOrDenseBox (d : ℕ) where
  /-- An axis-aligned hyperplane separator $H_i(t) = \{x \mid x_i = t\}$. -/
  | separator (i : Fin d) (t : ℝ)
  /-- A dense-box center $x^* \in T$. -/
  | denseBox (center : LInfty d)

/-- Number of width-2 doubling steps $K(d, \rho) = \lceil \ln(\ln(4d)/\ln 2)/\rho \rceil + 1$. -/
noncomputable def indykSteps (d : ℕ) (ρ : ℝ) : ℕ :=
  Nat.ceil (Real.log (Real.log (4 * (d : ℝ)) / Real.log 2) / ρ) + 1

/-- Explicit dense-box radius $r(d, \rho) = 4 K(d, \rho) + 6 = O(\rho^{-1} \log\log d)$. -/
noncomputable def indykRadius (d : ℕ) (ρ : ℝ) : ℝ :=
  4 * (indykSteps d ρ : ℝ) + 6

/-- The closed ball $B_T(x, r) = \{y \in T \mid \|x - y\|_\infty \le r\}$ inside `T`. -/
noncomputable def ballFinset {d : ℕ} (T : Finset (LInfty d)) (x : LInfty d) (r : ℝ) :
    Finset (LInfty d) := by
  classical
  exact T.filter (fun y => dist x y ≤ r)

theorem mem_ballFinset {d : ℕ} {T : Finset (LInfty d)} {x y : LInfty d} {r : ℝ} :
    y ∈ ballFinset T x r ↔ y ∈ T ∧ dist x y ≤ r := by
  classical simp [ballFinset]

theorem ballFinset_subset {d : ℕ} (T : Finset (LInfty d)) (x : LInfty d) (r : ℝ) :
    ballFinset T x r ⊆ T := fun _ hy => (mem_ballFinset.1 hy).1

theorem indykSteps_pos (d : ℕ) (ρ : ℝ) : 0 < indykSteps d ρ :=
  Nat.succ_pos _

theorem indykRadius_pos (d : ℕ) (ρ : ℝ) : 0 < indykRadius d ρ := by
  unfold indykRadius
  positivity

/-- Core doubling threshold: $(1 / (4d))^{(1 - \rho)^{K(d,\rho)}} \ge 1 / 2$ for all $d \ge 1$
and $0 < \rho \le 1$. -/
theorem one_half_le_inv_four_mul_rpow_indykSteps {d : ℕ} (hd : 0 < d) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (1 / 2 : ℝ) ≤ (1 / (4 * (d : ℝ))) ^ ((1 - ρ) ^ indykSteps d ρ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h4d_pos : (0 : ℝ) < 4 * (d : ℝ) := by linarith
  have h4d_ge : (4 : ℝ) ≤ 4 * (d : ℝ) := by linarith
  by_cases hρeq : ρ = 1
  · subst hρeq
    have hKpos : indykSteps d 1 ≠ 0 := (indykSteps_pos d 1).ne'
    simp only [sub_self, zero_pow hKpos, Real.rpow_zero]
    norm_num
  · have hρlt : ρ < 1 := lt_of_le_of_ne hρ1 hρeq
    have h1mρ_pos : 0 < 1 - ρ := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4d_ge : 2 * Real.log 2 ≤ Real.log (4 * (d : ℝ)) := by
      calc 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; ring
        _ = Real.log 4 := by norm_num
        _ ≤ Real.log (4 * (d : ℝ)) := Real.log_le_log (by norm_num) h4d_ge
    have hratio_ge : (2 : ℝ) ≤ Real.log (4 * (d : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    have hK_ge : Real.log (Real.log (4 * (d : ℝ)) / Real.log 2) / ρ ≤ (indykSteps d ρ : ℝ) := by
      unfold indykSteps
      push_cast
      have hceil := Nat.le_ceil (Real.log (Real.log (4 * (d : ℝ)) / Real.log 2) / ρ)
      linarith
    have hρK : Real.log (Real.log (4 * (d : ℝ)) / Real.log 2) ≤ ρ * (indykSteps d ρ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hK_ge hρ0.le
      rwa [mul_div_cancel₀ _ hρ0.ne'] at h
    have hexp_le : (1 - ρ) ^ indykSteps d ρ ≤ Real.exp (-(ρ * (indykSteps d ρ : ℝ))) := by
      have hbase : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
      calc (1 - ρ) ^ indykSteps d ρ ≤ (Real.exp (-ρ)) ^ indykSteps d ρ :=
            pow_le_pow_left₀ h1mρ_pos.le hbase _
        _ = Real.exp ((indykSteps d ρ : ℝ) * (-ρ)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(ρ * (indykSteps d ρ : ℝ))) := by ring_nf
    have hpow_le : (1 - ρ) ^ indykSteps d ρ ≤ Real.log 2 / Real.log (4 * (d : ℝ)) := by
      refine hexp_le.trans ?_
      have hneg : -(ρ * (indykSteps d ρ : ℝ)) ≤
          -Real.log (Real.log (4 * (d : ℝ)) / Real.log 2) := neg_le_neg hρK
      calc Real.exp (-(ρ * (indykSteps d ρ : ℝ)))
          ≤ Real.exp (-Real.log (Real.log (4 * (d : ℝ)) / Real.log 2)) :=
            Real.exp_le_exp.2 hneg
        _ = (Real.log (4 * (d : ℝ)) / Real.log 2)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by linarith)]
        _ = Real.log 2 / Real.log (4 * (d : ℝ)) := inv_div _ _
    have hlog4d_pos : 0 < Real.log (4 * (d : ℝ)) := by linarith
    have hexp_mul : ((1 - ρ) ^ indykSteps d ρ) * Real.log (4 * (d : ℝ)) ≤ Real.log 2 := by
      have h := mul_le_mul_of_nonneg_right hpow_le hlog4d_pos.le
      rwa [div_mul_cancel₀ _ hlog4d_pos.ne'] at h
    have hrhs : (1 / (4 * (d : ℝ))) ^ ((1 - ρ) ^ indykSteps d ρ) =
        1 / (4 * (d : ℝ)) ^ ((1 - ρ) ^ indykSteps d ρ) := by
      rw [one_div, Real.inv_rpow h4d_pos.le, one_div]
    rw [hrhs, one_div_le_one_div (by norm_num) (Real.rpow_pos_of_pos h4d_pos _),
      Real.rpow_def_of_pos h4d_pos]
    calc Real.exp (Real.log (4 * (d : ℝ)) * (1 - ρ) ^ indykSteps d ρ)
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log (by norm_num)

/-- Explicit asymptotic upper bound `indykRadius d ρ ≤ 300 * (log (log d) / ρ)` for $d \ge 3$
and $0 < \rho \le 1$. -/
theorem indykRadius_le_asymptotic {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    indykRadius d ρ ≤ 300 * (Real.log (Real.log d) / ρ) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog3_gt : (1 : ℝ) < Real.log 3 := by
    have h := Real.exp_one_lt_d9
    have hlt : Real.exp 1 < 3 := by linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hlt
  have hlogd_ge : Real.log 3 ≤ Real.log d := Real.log_le_log (by norm_num) hd3
  have hlogd_gt1 : 1 < Real.log d := hlog3_gt.trans_le hlogd_ge
  have hloglog3_pos : (0.08 : ℝ) ≤ Real.log (Real.log 3) := by
    have h1 : Real.exp 1.094 ≤ 3 := by
      have he : Real.exp (1.094 : ℝ) = Real.exp 1 * Real.exp 0.094 := by
        rw [← Real.exp_add]; norm_num
      have h_e1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h_e2 : Real.exp (0.094 : ℝ) ≤ 1.102 := by
        have h := Real.exp_bound (x := (0.094 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
        rw [abs_le] at h
        norm_num at h
        linarith
      nlinarith [Real.exp_pos (0.094 : ℝ)]
    have hlog3_ge : (1.094 : ℝ) ≤ Real.log 3 := by
      rw [← Real.log_exp 1.094]
      exact Real.log_le_log (Real.exp_pos _) h1
    have h2 : Real.exp (0.08 : ℝ) ≤ 1.094 := by
      have h := Real.exp_bound (x := (0.08 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat] at h
      rw [abs_le] at h
      norm_num at h
      linarith
    calc (0.08 : ℝ) = Real.log (Real.exp 0.08) := (Real.log_exp _).symm
      _ ≤ Real.log 1.094 := Real.log_le_log (Real.exp_pos _) h2
      _ ≤ Real.log (Real.log 3) := Real.log_le_log (by norm_num) hlog3_ge
  have hloglogd_ge : (0.08 : ℝ) ≤ Real.log (Real.log d) :=
    hloglog3_pos.trans (Real.log_le_log (by linarith) hlogd_ge)
  have hlog4_le : Real.log 4 ≤ 2 * Real.log d := by
    have h4 : (4 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by nlinarith
    calc Real.log 4 ≤ Real.log ((d : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by norm_num) h4
      _ = 2 * Real.log d := by rw [Real.log_pow]; ring
  have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hratio_le : Real.log (4 * (d : ℝ)) / Real.log 2 ≤ 5 * Real.log d := by
    rw [div_le_iff₀ (by linarith), Real.log_mul (by norm_num) (by linarith)]
    nlinarith
  have hlog5_le : Real.log 5 ≤ 2 := by
    have h5 : (5 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h5
      _ = 2 := Real.log_exp 2
  have hlog_ratio_le :
      Real.log (Real.log (4 * (d : ℝ)) / Real.log 2) ≤ 2 + Real.log (Real.log d) := by
    have hpos : 0 < Real.log (4 * (d : ℝ)) / Real.log 2 :=
      div_pos (Real.log_pos (by linarith)) (by linarith)
    calc Real.log (Real.log (4 * (d : ℝ)) / Real.log 2)
        ≤ Real.log (5 * Real.log d) := Real.log_le_log hpos hratio_le
      _ = Real.log 5 + Real.log (Real.log d) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 + Real.log (Real.log d) := by linarith
  have hK_le : (indykSteps d ρ : ℝ) ≤ (2 + Real.log (Real.log d)) / ρ + 2 := by
    unfold indykSteps
    push_cast
    have hceil := Nat.ceil_lt_add_one (a := Real.log (Real.log (4 * (d : ℝ)) / Real.log 2) / ρ)
      (by
        apply div_nonneg _ hρ0.le
        apply Real.log_nonneg
        rw [one_le_div (by linarith)]
        exact Real.log_le_log (by norm_num) (by linarith))
    have hdiv : Real.log (Real.log (4 * (d : ℝ)) / Real.log 2) / ρ ≤
        (2 + Real.log (Real.log d)) / ρ :=
      div_le_div_of_nonneg_right hlog_ratio_le hρ0.le
    linarith
  have h14_le : (14 : ℝ) ≤ 14 / ρ := by
    rw [le_div_iff₀ hρ0]; linarith
  have h22_le : 22 / ρ ≤ 296 * (Real.log (Real.log d) / ρ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hρ0]
    linarith
  unfold indykRadius
  calc 4 * (indykSteps d ρ : ℝ) + 6
      ≤ 4 * ((2 + Real.log (Real.log d)) / ρ + 2) + 6 := by linarith
    _ = 4 * (Real.log (Real.log d) / ρ) + 8 / ρ + 14 := by ring
    _ ≤ 4 * (Real.log (Real.log d) / ρ) + 8 / ρ + 14 / ρ := by linarith
    _ = 4 * (Real.log (Real.log d) / ρ) + 22 / ρ := by ring
    _ ≤ 300 * (Real.log (Real.log d) / ρ) := by linarith

/-! ### Exact order-statistic quantiles on finite point sets -/

private noncomputable def countPred {d : ℕ} (T : Finset (LInfty d)) (p : LInfty d → Prop) : ℕ := by
  classical
  exact (T.filter p).card

private theorem countPred_mono {d : ℕ} (T : Finset (LInfty d)) {p q : LInfty d → Prop}
    (hpq : ∀ x ∈ T, p x → q x) : countPred T p ≤ countPred T q := by
  classical
  refine Finset.card_le_card (fun x hx => ?_)
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hpq x hx.1 hx.2⟩

private noncomputable def lowerQuantile {d : ℕ} (T : Finset (LInfty d)) (hT : T.Nonempty)
    (i : Fin d) (q : ℝ) (hq : q ≤ (T.card : ℝ)) : ℝ := by
  classical
  let imgs : Finset ℝ := T.image (fun x => x i)
  let S : Finset ℝ := imgs.filter (fun v => q ≤ (countPred T (fun x => x i ≤ v) : ℝ))
  have hS : S.Nonempty := by
    let vmax := imgs.max' (hT.image _)
    refine ⟨vmax, Finset.mem_filter.2 ⟨Finset.max'_mem _ _, ?_⟩⟩
    have hfilt : T.filter (fun x => x i ≤ vmax) = T := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      exact Finset.le_max' imgs (x i) (Finset.mem_image_of_mem (fun y => y i) hx)
    have hcnt : countPred T (fun x => x i ≤ vmax) = T.card := by
      simp [countPred, hfilt]
    rw [hcnt]
    exact hq
  exact S.min' hS

private theorem le_countPred_le_lowerQuantile {d : ℕ} {T : Finset (LInfty d)} (hT : T.Nonempty)
    (i : Fin d) {q : ℝ} (hq : q ≤ (T.card : ℝ)) :
    q ≤ (countPred T (fun x => x i ≤ lowerQuantile T hT i q hq) : ℝ) := by
  classical
  dsimp only [lowerQuantile]
  have hmem := Finset.min'_mem
    ((T.image (fun x => x i)).filter (fun v => q ≤ (countPred T (fun x => x i ≤ v) : ℝ)))
    (by
      let imgs : Finset ℝ := T.image (fun x => x i)
      let vmax := imgs.max' (hT.image _)
      refine ⟨vmax, Finset.mem_filter.2 ⟨Finset.max'_mem _ _, ?_⟩⟩
      have hfilt : T.filter (fun x => x i ≤ vmax) = T := by
        ext x
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx
        exact Finset.le_max' imgs (x i) (Finset.mem_image_of_mem (fun y => y i) hx)
      have hcnt : countPred T (fun x => x i ≤ vmax) = T.card := by simp [countPred, hfilt]
      rw [hcnt]; exact hq)
  exact (Finset.mem_filter.1 hmem).2

private theorem countPred_lt_lowerQuantile_lt {d : ℕ} {T : Finset (LInfty d)} (hT : T.Nonempty)
    (i : Fin d) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ (T.card : ℝ)) :
    (countPred T (fun x => x i < lowerQuantile T hT i q hq) : ℝ) < q := by
  classical
  set l := lowerQuantile T hT i q hq
  set F := T.filter (fun x => x i < l)
  have hcnt : countPred T (fun x => x i < l) = F.card := by simp [countPred, F]
  rw [hcnt]
  by_cases hF : F.Nonempty
  · let Fimg : Finset ℝ := F.image (fun x => x i)
    let v := Fimg.max' (hF.image _)
    have hv_mem_F : v ∈ Fimg := Finset.max'_mem _ _
    obtain ⟨x0, hx0F, hx0eq⟩ := Finset.mem_image.1 hv_mem_F
    have hv_lt : v < l := by rw [← hx0eq]; exact (Finset.mem_filter.1 hx0F).2
    have hv_img : v ∈ T.image (fun x => x i) :=
      Finset.mem_image.2 ⟨x0, (Finset.mem_filter.1 hx0F).1, hx0eq⟩
    have hFeq : T.filter (fun x => x i ≤ v) = F := by
      ext x
      simp only [F, Finset.mem_filter]
      constructor
      · exact fun ⟨hxT, hxv⟩ => ⟨hxT, lt_of_le_of_lt hxv hv_lt⟩
      · exact fun ⟨hxT, hxl⟩ => ⟨hxT, Finset.le_max' Fimg (x i)
          (Finset.mem_image_of_mem (fun y => y i) (Finset.mem_filter.2 ⟨hxT, hxl⟩))⟩
    by_contra hge
    push Not at hge
    have hcnt_v : countPred T (fun x => x i ≤ v) = F.card := by simp [countPred, hFeq]
    have hmem_S : v ∈ (T.image (fun x => x i)).filter
        (fun w => q ≤ (countPred T (fun x => x i ≤ w) : ℝ)) :=
      Finset.mem_filter.2 ⟨hv_img, by rw [hcnt_v]; exact hge⟩
    have hl_le : l ≤ v := Finset.min'_le _ v hmem_S
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hF]
    simpa using hq0

private noncomputable def upperQuantile {d : ℕ} (T : Finset (LInfty d)) (hT : T.Nonempty)
    (i : Fin d) (q : ℝ) (hq : q ≤ (T.card : ℝ)) : ℝ := by
  classical
  let imgs : Finset ℝ := T.image (fun x => x i)
  let S : Finset ℝ := imgs.filter (fun v => q ≤ (countPred T (fun x => v ≤ x i) : ℝ))
  have hS : S.Nonempty := by
    let vmin := imgs.min' (hT.image _)
    refine ⟨vmin, Finset.mem_filter.2 ⟨Finset.min'_mem _ _, ?_⟩⟩
    have hfilt : T.filter (fun x => vmin ≤ x i) = T := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      exact Finset.min'_le imgs (x i) (Finset.mem_image_of_mem (fun y => y i) hx)
    have hcnt : countPred T (fun x => vmin ≤ x i) = T.card := by
      simp [countPred, hfilt]
    rw [hcnt]
    exact hq
  exact S.max' hS

private theorem le_countPred_ge_upperQuantile {d : ℕ} {T : Finset (LInfty d)} (hT : T.Nonempty)
    (i : Fin d) {q : ℝ} (hq : q ≤ (T.card : ℝ)) :
    q ≤ (countPred T (fun x => upperQuantile T hT i q hq ≤ x i) : ℝ) := by
  classical
  dsimp only [upperQuantile]
  have hmem := Finset.max'_mem
    ((T.image (fun x => x i)).filter (fun v => q ≤ (countPred T (fun x => v ≤ x i) : ℝ)))
    (by
      let imgs : Finset ℝ := T.image (fun x => x i)
      let vmin := imgs.min' (hT.image _)
      refine ⟨vmin, Finset.mem_filter.2 ⟨Finset.min'_mem _ _, ?_⟩⟩
      have hfilt : T.filter (fun x => vmin ≤ x i) = T := by
        ext x
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx
        exact Finset.min'_le imgs (x i) (Finset.mem_image_of_mem (fun y => y i) hx)
      have hcnt : countPred T (fun x => vmin ≤ x i) = T.card := by simp [countPred, hfilt]
      rw [hcnt]; exact hq)
  exact (Finset.mem_filter.1 hmem).2

private theorem countPred_gt_upperQuantile_lt {d : ℕ} {T : Finset (LInfty d)} (hT : T.Nonempty)
    (i : Fin d) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ (T.card : ℝ)) :
    (countPred T (fun x => upperQuantile T hT i q hq < x i) : ℝ) < q := by
  classical
  set u := upperQuantile T hT i q hq
  set F := T.filter (fun x => u < x i)
  have hcnt : countPred T (fun x => u < x i) = F.card := by simp [countPred, F]
  rw [hcnt]
  by_cases hF : F.Nonempty
  · let Fimg : Finset ℝ := F.image (fun x => x i)
    let v := Fimg.min' (hF.image _)
    have hv_mem_F : v ∈ Fimg := Finset.min'_mem _ _
    obtain ⟨x0, hx0F, hx0eq⟩ := Finset.mem_image.1 hv_mem_F
    have hu_lt : u < v := by rw [← hx0eq]; exact (Finset.mem_filter.1 hx0F).2
    have hv_img : v ∈ T.image (fun x => x i) :=
      Finset.mem_image.2 ⟨x0, (Finset.mem_filter.1 hx0F).1, hx0eq⟩
    have hFeq : T.filter (fun x => v ≤ x i) = F := by
      ext x
      simp only [F, Finset.mem_filter]
      constructor
      · exact fun ⟨hxT, hxv⟩ => ⟨hxT, lt_of_lt_of_le hu_lt hxv⟩
      · exact fun ⟨hxT, hxu⟩ => ⟨hxT, Finset.min'_le Fimg (x i)
          (Finset.mem_image_of_mem (fun y => y i) (Finset.mem_filter.2 ⟨hxT, hxu⟩))⟩
    by_contra hge
    push Not at hge
    have hcnt_v : countPred T (fun x => v ≤ x i) = F.card := by simp [countPred, hFeq]
    have hmem_S : v ∈ (T.image (fun x => x i)).filter
        (fun w => q ≤ (countPred T (fun x => w ≤ x i) : ℝ)) :=
      Finset.mem_filter.2 ⟨hv_img, by rw [hcnt_v]; exact hge⟩
    have hv_le : v ≤ u := Finset.le_max' _ v hmem_S
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hF]
    simpa using hq0

/-! ### Shared doubling-step separator finder -/

private theorem exists_good_step {d : ℕ} (hd : 0 < d) {T : Finset (LInfty d)} (hT : T.Nonempty)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (f : LInfty d → ℝ) (a : ℝ)
    (hN0 : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (countPred T (fun x => f x ≤ a) : ℝ))
    (hNK : (countPred T (fun x => f x ≤ a + 2 * (indykSteps d ρ : ℝ)) : ℝ) < (T.card : ℝ) / 2) :
    ∃ k < min (indykSteps d ρ) (T.card + 1),
      (countPred T (fun x => f x ≤ a + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) / (T.card : ℝ) ≤
      ((countPred T (fun x => f x ≤ a + 2 * (k : ℝ)) : ℝ) / (T.card : ℝ)) ^ (1 - ρ) := by
  set K := indykSteps d ρ
  set N : ℕ → ℕ := fun k => countPred T (fun x => f x ≤ a + 2 * (k : ℝ))
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hNle : ∀ k, N k ≤ T.card := fun k => by classical exact Finset.card_filter_le _ _
  by_cases hbig : T.card + 1 ≤ K
  · -- Pigeonhole: among T.card + 1 monotone steps bounded by T.card, some step is flat.
    have hex : ∃ k < T.card + 1, N (k + 1) ≤ N k := by
      by_contra hall
      push Not at hall
      have hgrow : ∀ k ≤ T.card + 1, k ≤ N k := by
        intro k hk
        induction k with
        | zero => exact Nat.zero_le _
        | succ m ih =>
          have hm : m < T.card + 1 := Nat.lt_of_succ_le hk
          have hstep := hall m hm
          have ih' := ih hm.le
          omega
      have hcontra := hgrow (T.card + 1) le_rfl
      have hle := hNle (T.card + 1)
      omega
    obtain ⟨k, hk, hflat⟩ := hex
    refine ⟨k, lt_min (lt_of_lt_of_le hk hbig) hk, ?_⟩
    have hp0 : 0 ≤ (N k : ℝ) / (T.card : ℝ) := by positivity
    have hp1 : (N k : ℝ) / (T.card : ℝ) ≤ 1 := by
      rw [div_le_one hTpos]
      exact_mod_cast hNle k
    have hle_p : (N (k + 1) : ℝ) / (T.card : ℝ) ≤ (N k : ℝ) / (T.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ hTpos.le
      exact_mod_cast hflat
    have hp_rpow : (N k : ℝ) / (T.card : ℝ) ≤ ((N k : ℝ) / (T.card : ℝ)) ^ (1 - ρ) := by
      by_cases hpz : (N k : ℝ) / (T.card : ℝ) = 0
      · rw [hpz]; exact Real.rpow_nonneg le_rfl _
      · have hppos : 0 < (N k : ℝ) / (T.card : ℝ) := lt_of_le_of_ne hp0 (Ne.symm hpz)
        simpa using Real.rpow_le_rpow_of_exponent_ge hppos hp1 (by linarith : 1 - ρ ≤ 1)
    exact hle_p.trans hp_rpow
  · -- Doubling argument over K < T.card + 1 steps.
    push Not at hbig
    by_contra hall
    push Not at hall
    have hstep : ∀ k < K,
        (((N k : ℝ) / (T.card : ℝ)) ^ (1 - ρ)) < (N (k + 1) : ℝ) / (T.card : ℝ) :=
      fun k hk => hall k (lt_min hk (hk.trans hbig))
    have hpow : ∀ k ≤ K,
        ((N 0 : ℝ) / (T.card : ℝ)) ^ ((1 - ρ) ^ k) ≤ (N k : ℝ) / (T.card : ℝ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        have hm : m < K := Nat.lt_of_succ_le hk
        have ihm := ih hm.le
        have h1 : (((N 0 : ℝ) / (T.card : ℝ)) ^ ((1 - ρ) ^ m)) ^ (1 - ρ) ≤
            ((N m : ℝ) / (T.card : ℝ)) ^ (1 - ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) ihm (by linarith)
        rw [← Real.rpow_mul (by positivity), ← pow_succ] at h1
        exact h1.trans (hstep m hm).le
    have hN0_eq : N 0 = countPred T (fun x => f x ≤ a) := by simp [N]
    have h0_ge : 1 / (4 * (d : ℝ)) ≤ (N 0 : ℝ) / (T.card : ℝ) := by
      rw [hN0_eq, div_le_div_iff₀ (by positivity) hTpos, one_mul]
      rw [div_le_iff₀ (by positivity)] at hN0
      linarith
    have h1 : (1 / (4 * (d : ℝ))) ^ ((1 - ρ) ^ K) ≤
        ((N 0 : ℝ) / (T.card : ℝ)) ^ ((1 - ρ) ^ K) :=
      Real.rpow_le_rpow (by positivity) h0_ge (pow_nonneg (by linarith) _)
    have h2 : (1 / 2 : ℝ) ≤ (1 / (4 * (d : ℝ))) ^ ((1 - ρ) ^ K) :=
      one_half_le_inv_four_mul_rpow_indykSteps hd hρ0 hρ1
    have h3 : (N K : ℝ) / (T.card : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ hTpos]
      linarith
    linarith [h2.trans (h1.trans (hpow K le_rfl))]

/-- Positive gaps above `a + 2k` and `a + 2(k + 1)` among points of `T`. -/
private noncomputable def safeGapSet {d : ℕ} (T : Finset (LInfty d)) (f : LInfty d → ℝ)
    (a : ℝ) (k : ℕ) : Finset ℝ := by
  classical
  exact (T.filter (fun x => a + 2 * (k : ℝ) < f x)).image (fun x => f x - (a + 2 * (k : ℝ))) ∪
    (T.filter (fun x => a + 2 * ((k + 1 : ℕ) : ℝ) < f x)).image
      (fun x => f x - (a + 2 * ((k + 1 : ℕ) : ℝ)))

/-- Small positive shift strictly below the gap to the next point of `T` above `a + 2k` and
`a + 2(k + 1)`. -/
private noncomputable def safeShift {d : ℕ} (T : Finset (LInfty d)) (f : LInfty d → ℝ)
    (a : ℝ) (k : ℕ) : ℝ :=
  if hG : (safeGapSet T f a k).Nonempty then
    min (1 / 2) ((safeGapSet T f a k).min' hG / 2)
  else 1 / 2

private theorem safeGapSet_pos {d : ℕ} (T : Finset (LInfty d)) (f : LInfty d → ℝ)
    (a : ℝ) (k : ℕ) {g : ℝ} (hg : g ∈ safeGapSet T f a k) : 0 < g := by
  classical
  simp only [safeGapSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hg
  rcases hg with ⟨x, ⟨_, hgt⟩, rfl⟩ | ⟨x, ⟨_, hgt⟩, rfl⟩ <;> linarith

private theorem safeShift_pos {d : ℕ} (T : Finset (LInfty d)) (f : LInfty d → ℝ)
    (a : ℝ) (k : ℕ) : 0 < safeShift T f a k := by
  unfold safeShift
  split_ifs with hG
  · exact lt_min (by norm_num) (half_pos (safeGapSet_pos T f a k (Finset.min'_mem _ hG)))
  · norm_num

private theorem safeShift_le_half_of_mem {d : ℕ} (T : Finset (LInfty d)) (f : LInfty d → ℝ)
    (a : ℝ) (k : ℕ) {g : ℝ} (hg : g ∈ safeGapSet T f a k) : safeShift T f a k ≤ g / 2 := by
  have hne : (safeGapSet T f a k).Nonempty := ⟨g, hg⟩
  unfold safeShift
  simp only [hne, ↓reduceDIte]
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.min'_le _ g hg) (by norm_num))

private theorem safeShift_filter_left {d : ℕ} (T : Finset (LInfty d)) (f : LInfty d → ℝ)
    (a : ℝ) (k : ℕ) {x : LInfty d} (hx : x ∈ T) :
    f x < a + 2 * (k : ℝ) + safeShift T f a k ↔ f x ≤ a + 2 * (k : ℝ) := by
  classical
  have hpos := safeShift_pos T f a k
  constructor
  · intro hlt
    by_contra hgt
    push Not at hgt
    have hmem : f x - (a + 2 * (k : ℝ)) ∈ safeGapSet T f a k := by
      simp only [safeGapSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inl ⟨x, ⟨hx, hgt⟩, rfl⟩
    have hs := safeShift_le_half_of_mem T f a k hmem
    linarith
  · intro hle; linarith

private theorem safeShift_filter_right {d : ℕ} (T : Finset (LInfty d)) (f : LInfty d → ℝ)
    (a : ℝ) (k : ℕ) {x : LInfty d} (hx : x ∈ T) :
    f x ≤ a + 2 * ((k + 1 : ℕ) : ℝ) + safeShift T f a k ↔ f x ≤ a + 2 * ((k + 1 : ℕ) : ℝ) := by
  classical
  have hpos := safeShift_pos T f a k
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hmem : f x - (a + 2 * ((k + 1 : ℕ) : ℝ)) ∈ safeGapSet T f a k := by
      simp only [safeGapSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨x, ⟨hx, hgt⟩, rfl⟩
    have hs := safeShift_le_half_of_mem T f a k hmem
    linarith
  · intro hle; linarith

private theorem build_separator_from_counts {d : ℕ} (hd : 0 < d) {T : Finset (LInfty d)}
    (hT : T.Nonempty) {ρ : ℝ} (i : Fin d) (t : ℝ)
    (hL : (T.card : ℝ) / (4 * (d : ℝ)) ≤ ((sepLeft T i t).card : ℝ))
    (hR : (T.card : ℝ) / (4 * (d : ℝ)) ≤ ((sepRight T i t).card : ℝ))
    (hsum_rpow : 1 ≤ (((sepLeft T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) +
      (((sepRight T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ)) :
    ∃ α β γ : ℝ, IsSeparator T α β γ i t ∧
      1 / (4 * (d : ℝ)) ≤ α ∧ 1 / (4 * (d : ℝ)) ≤ γ ∧
      1 ≤ α ^ (1 - ρ) + γ ^ (1 - ρ) := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  set α : ℝ := ((sepLeft T i t).card : ℝ) / (T.card : ℝ)
  set β : ℝ := ((sepMid T i t).card : ℝ) / (T.card : ℝ)
  set γ : ℝ := ((sepRight T i t).card : ℝ) / (T.card : ℝ)
  have hcard_sum : ((sepLeft T i t).card : ℝ) + ((sepMid T i t).card : ℝ) +
      ((sepRight T i t).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast card_sepLeft_add_sepMid_add_sepRight T i t
  refine ⟨α, β, γ, ?_, ?_, ?_, hsum_rpow⟩
  · refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [div_le_one hTpos]; exact_mod_cast Finset.card_le_card (sepLeft_subset T i t)
    · rw [div_le_one hTpos]; exact_mod_cast Finset.card_le_card (sepMid_subset T i t)
    · rw [div_le_one hTpos]; exact_mod_cast Finset.card_le_card (sepRight_subset T i t)
    · simp only [α, β, γ]
      rw [← add_div, ← add_div, hcard_sum, div_self hTpos.ne']
    · exact (div_mul_cancel₀ _ hTpos.ne').symm
    · exact (div_mul_cancel₀ _ hTpos.ne').symm
    · exact (div_mul_cancel₀ _ hTpos.ne').symm
  · rw [div_le_div_iff₀ (by positivity) hTpos, one_mul]
    rw [div_le_iff₀ (by positivity)] at hL
    linarith
  · rw [div_le_div_iff₀ (by positivity) hTpos, one_mul]
    rw [div_le_iff₀ (by positivity)] at hR
    linarith

/-! ### Deterministic $O(d|T|)$-time algorithm and proof of Lemma 2.5 -/

/-- Deterministic $O(d|T|)$-time algorithm for Lemma 2.5 (`lem:dense-ball-sep`,
`main.tex:709-718`, restating Indyk, JCSS 2001, Lemma 1). -/
noncomputable def denseBallOrSeparator {d : ℕ} (hd : 0 < d) (T : Finset (LInfty d))
    (hT : T.Nonempty) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Timed (SeparatorOrDenseBox d) := by
  classical
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hq4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq2 : (T.card : ℝ) / 2 ≤ (T.card : ℝ) := by linarith
  let l : Fin d → ℝ := fun i => lowerQuantile T hT i ((T.card : ℝ) / (4 * (d : ℝ))) hq4d
  let m : Fin d → ℝ := fun i => lowerQuantile T hT i ((T.card : ℝ) / 2) hq2
  let m' : Fin d → ℝ := fun i => upperQuantile T hT i ((T.card : ℝ) / 2) hq2
  let u : Fin d → ℝ := fun i => upperQuantile T hT i ((T.card : ℝ) / (4 * (d : ℝ))) hq4d
  let K : ℕ := indykSteps d ρ
  let qSteps : ℕ := 20 * d * T.card
  let trig : Finset (Fin d) := Finset.univ.filter (fun i =>
    2 < m' i - m i ∨ 2 * (K : ℝ) + 2 < m i - l i ∨ 2 * (K : ℝ) + 2 < u i - m' i)
  exact if htrig : trig.Nonempty then
    let i := trig.min' htrig
    let hi_cond := (Finset.mem_filter.1 (Finset.min'_mem trig htrig)).2
    if hgap : 2 < m' i - m i then
      Timed.tick (qSteps + d + 1) (.separator i ((m i + m' i) / 2))
    else if hleft : 2 * (K : ℝ) + 2 < m i - l i then
      let f : LInfty d → ℝ := fun x => x i
      let hN0 : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (countPred T (fun x => f x ≤ l i) : ℝ) :=
        le_countPred_le_lowerQuantile hT i hq4d
      let hNK : (countPred T (fun x => f x ≤ l i + 2 * (K : ℝ)) : ℝ) < (T.card : ℝ) / 2 := by
        have hle : countPred T (fun x => f x ≤ l i + 2 * (K : ℝ)) ≤
            countPred T (fun x => x i < m i) :=
          countPred_mono T (fun x _ hx => by dsimp only [f] at hx; linarith)
        exact lt_of_le_of_lt (by exact_mod_cast hle)
          (countPred_lt_lowerQuantile_lt hT i (by positivity) hq2)
      let k := Nat.find (exists_good_step hd hT hρ0 hρ1 f (l i) hN0 hNK)
      let δ := safeShift T f (l i) k
      Timed.tick (qSteps + d + 2 * T.card + 2) (.separator i (l i + 2 * (k : ℝ) + 1 + δ))
    else
      let f : LInfty d → ℝ := fun x => -(x i)
      let hright : 2 * (K : ℝ) + 2 < u i - m' i := by
        rcases hi_cond with h1 | h2 | h3
        · exact absurd h1 hgap
        · exact absurd h2 hleft
        · exact h3
      let hN0 : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (countPred T (fun x => f x ≤ -(u i)) : ℝ) := by
        have heq : countPred T (fun x => f x ≤ -(u i)) = countPred T (fun x => u i ≤ x i) := by
          unfold countPred; congr 1; ext x; simp only [Finset.mem_filter, f, neg_le_neg_iff]
        rw [heq]
        exact le_countPred_ge_upperQuantile hT i hq4d
      let hNK : (countPred T (fun x => f x ≤ -(u i) + 2 * (K : ℝ)) : ℝ) < (T.card : ℝ) / 2 := by
        have hle : countPred T (fun x => f x ≤ -(u i) + 2 * (K : ℝ)) ≤
            countPred T (fun x => m' i < x i) :=
          countPred_mono T (fun x _ hx => by dsimp only [f] at hx; linarith)
        exact lt_of_le_of_lt (by exact_mod_cast hle)
          (countPred_gt_upperQuantile_lt hT i (by positivity) hq2)
      let k := Nat.find (exists_good_step hd hT hρ0 hρ1 f (-(u i)) hN0 hNK)
      let δ := safeShift T f (-(u i)) k
      Timed.tick (qSteps + d + 2 * T.card + 2) (.separator i (u i - 2 * (k : ℝ) - 1 - δ))
  else
    let core : Finset (LInfty d) := T.filter (fun x => ∀ i : Fin d, l i ≤ x i ∧ x i ≤ u i)
    have hcore_ne : core.Nonempty := by
      have hsub : T \ core ⊆ Finset.univ.biUnion (fun i : Fin d =>
          T.filter (fun x => x i < l i) ∪ T.filter (fun x => u i < x i)) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hnot : ¬ ∀ i : Fin d, l i ≤ x i ∧ x i ≤ u i := fun hall =>
          hx.2 (Finset.mem_filter.2 ⟨hx.1, hall⟩)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
        by_cases hxl : x i < l i
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx.1, hxl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx.1, hi (not_lt.1 hxl)⟩)
      have hbad : ((T \ core).card : ℝ) < (T.card : ℝ) / 2 := by
        have h1 : (T \ core).card ≤ ∑ i : Fin d,
            (countPred T (fun x => x i < l i) + countPred T (fun x => u i < x i)) := by
          calc (T \ core).card
              ≤ (Finset.univ.biUnion (fun i : Fin d =>
                  T.filter (fun x => x i < l i) ∪ T.filter (fun x => u i < x i))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ i : Fin d,
                (T.filter (fun x => x i < l i) ∪ T.filter (fun x => u i < x i)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ i : Fin d,
                (countPred T (fun x => x i < l i) + countPred T (fun x => u i < x i)) :=
                Finset.sum_le_sum (fun i _ => by
                  simpa [countPred] using Finset.card_union_le
                    (T.filter (fun x => x i < l i)) (T.filter (fun x => u i < x i)))
        have h1r : ((T \ core).card : ℝ) ≤ ∑ i : Fin d,
            ((countPred T (fun x => x i < l i) : ℝ) + (countPred T (fun x => u i < x i) : ℝ)) := by
          exact_mod_cast h1
        have hsum_lt : ∑ i : Fin d,
            ((countPred T (fun x => x i < l i) : ℝ) +
              (countPred T (fun x => u i < x i) : ℝ)) <
            ∑ _i : Fin d, ((T.card : ℝ) / (4 * (d : ℝ)) + (T.card : ℝ) / (4 * (d : ℝ))) := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩) ?_
          intro i _
          exact add_lt_add (countPred_lt_lowerQuantile_lt hT i (by positivity) hq4d)
            (countPred_gt_upperQuantile_lt hT i (by positivity) hq4d)
        have hsum_eq : ∑ _i : Fin d,
            ((T.card : ℝ) / (4 * (d : ℝ)) + (T.card : ℝ) / (4 * (d : ℝ))) = (T.card : ℝ) / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring
        linarith
      have hcore_card : (T.card : ℝ) / 2 < (core.card : ℝ) := by
        have hs : (T \ core).card + core.card = T.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hsr : ((T \ core).card : ℝ) + (core.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hs
        linarith
      exact Finset.card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < (core.card : ℝ)))
    Timed.tick (qSteps + d + d * T.card) (.denseBox (Classical.choose hcore_ne))

/-- Lemma 2.5 (`lem:dense-ball-sep`, `main.tex:709-718`, restating Indyk, JCSS 2001, Lemma 1):
given finite nonempty $T \subseteq \ell_\infty^d$ ($d \ge 1$) and $0 < \rho \le 1$,
`denseBallOrSeparator` runs in deterministic time $\le 25 d |T|$ and outputs either:
1. an $(\alpha, \beta, \gamma)$-separator of $T$ with $\alpha, \gamma \ge \frac{1}{4d}$ and
   $\alpha^{1-\rho} + \gamma^{1-\rho} \ge 1$, or
2. a point $x^* \in T$ with $|B_T(x^*, r(d, \rho))| \ge |T| / 2$, where
   $r(d, \rho) = O(\rho^{-1} \log\log d)$. -/
theorem lem_dense_ball_sep {d : ℕ} (hd : 0 < d) (T : Finset (LInfty d)) (hT : T.Nonempty)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let res := denseBallOrSeparator hd T hT ρ hρ0 hρ1
    res.steps ≤ 25 * d * T.card ∧
    match res.val with
    | .separator i t =>
      ∃ α β γ : ℝ, IsSeparator T α β γ i t ∧
        1 / (4 * (d : ℝ)) ≤ α ∧ 1 / (4 * (d : ℝ)) ≤ γ ∧
        1 ≤ α ^ (1 - ρ) + γ ^ (1 - ρ)
    | .denseBox x =>
      x ∈ T ∧ (T.card : ℝ) / 2 ≤ ((ballFinset T x (indykRadius d ρ)).card : ℝ) := by
  classical
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hT1 : 1 ≤ T.card := hT.card_pos
  have hd1n : 1 ≤ d := hd
  have hq4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq2 : (T.card : ℝ) / 2 ≤ (T.card : ℝ) := by linarith
  dsimp only [denseBallOrSeparator]
  set l : Fin d → ℝ := fun i => lowerQuantile T hT i ((T.card : ℝ) / (4 * (d : ℝ))) hq4d
  set m : Fin d → ℝ := fun i => lowerQuantile T hT i ((T.card : ℝ) / 2) hq2
  set m' : Fin d → ℝ := fun i => upperQuantile T hT i ((T.card : ℝ) / 2) hq2
  set u : Fin d → ℝ := fun i => upperQuantile T hT i ((T.card : ℝ) / (4 * (d : ℝ))) hq4d
  set K : ℕ := indykSteps d ρ
  set trig : Finset (Fin d) := Finset.univ.filter (fun i =>
    2 < m' i - m i ∨ 2 * (K : ℝ) + 2 < m i - l i ∨ 2 * (K : ℝ) + 2 < u i - m' i)
  split_ifs with htrig hgap hleft
  · -- Case 1a: empty gap between lower and upper medians.
    set i := trig.min' htrig
    change 2 < m' i - m i at hgap
    refine ⟨?_, ?_⟩
    · simp only [Timed.tick_steps]
      have h1 : d ≤ d * T.card := Nat.le_mul_of_pos_right d hT1
      have h2 : 1 ≤ d * T.card := Nat.mul_pos hd hT1
      nlinarith
    · simp only [Timed.tick_val]
      set t := (m i + m' i) / 2
      have hLsub : T.filter (fun x => x i ≤ m i) ⊆ sepLeft T i t := by
        intro x hx
        rw [mem_sepLeft]
        exact ⟨(Finset.mem_filter.1 hx).1, by dsimp only [t]; linarith [(Finset.mem_filter.1 hx).2]⟩
      have hRsub : T.filter (fun x => m' i ≤ x i) ⊆ sepRight T i t := by
        intro x hx
        rw [mem_sepRight]
        exact ⟨(Finset.mem_filter.1 hx).1, by dsimp only [t]; linarith [(Finset.mem_filter.1 hx).2]⟩
      have hLge : (T.card : ℝ) / 2 ≤ ((sepLeft T i t).card : ℝ) := by
        have h1 : (T.card : ℝ) / 2 ≤ ((T.filter (fun x => x i ≤ m i)).card : ℝ) := by
          simpa [countPred] using le_countPred_le_lowerQuantile hT i hq2
        exact h1.trans (by exact_mod_cast Finset.card_le_card hLsub)
      have hRge : (T.card : ℝ) / 2 ≤ ((sepRight T i t).card : ℝ) := by
        have h1 : (T.card : ℝ) / 2 ≤ ((T.filter (fun x => m' i ≤ x i)).card : ℝ) := by
          simpa [countPred] using le_countPred_ge_upperQuantile hT i hq2
        exact h1.trans (by exact_mod_cast Finset.card_le_card hRsub)
      have hL4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ ((sepLeft T i t).card : ℝ) := by
        have h : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (T.card : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        exact h.trans hLge
      have hR4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ ((sepRight T i t).card : ℝ) := by
        have h : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (T.card : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        exact h.trans hRge
      have hsum_rpow : 1 ≤ (((sepLeft T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) +
          (((sepRight T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) := by
        have hα1 : ((sepLeft T i t).card : ℝ) / (T.card : ℝ) ≤ 1 := by
          rw [div_le_one hTpos]; exact_mod_cast Finset.card_le_card (sepLeft_subset T i t)
        have hγ1 : ((sepRight T i t).card : ℝ) / (T.card : ℝ) ≤ 1 := by
          rw [div_le_one hTpos]; exact_mod_cast Finset.card_le_card (sepRight_subset T i t)
        have hαhalf : (1 / 2 : ℝ) ≤ ((sepLeft T i t).card : ℝ) / (T.card : ℝ) := by
          rw [le_div_iff₀ hTpos]; linarith
        have hγhalf : (1 / 2 : ℝ) ≤ ((sepRight T i t).card : ℝ) / (T.card : ℝ) := by
          rw [le_div_iff₀ hTpos]; linarith
        have hαp := Real.rpow_le_rpow_of_exponent_ge (by linarith) hα1 (by linarith : 1 - ρ ≤ 1)
        have hγp := Real.rpow_le_rpow_of_exponent_ge (by linarith) hγ1 (by linarith : 1 - ρ ≤ 1)
        simp only [Real.rpow_one] at hαp hγp
        linarith
      exact build_separator_from_counts hd hT i t hL4d hR4d hsum_rpow
  · -- Case 1b: left doubling scan.
    set i := trig.min' htrig
    change 2 * (K : ℝ) + 2 < m i - l i at hleft
    refine ⟨?_, ?_⟩
    · simp only [Timed.tick_steps]
      have h1 : d ≤ d * T.card := Nat.le_mul_of_pos_right d hT1
      have h2 : T.card ≤ d * T.card := Nat.le_mul_of_pos_left T.card hd1n
      have h3 : 1 ≤ d * T.card := Nat.mul_pos hd hT1
      nlinarith
    · simp only [Timed.tick_val]
      let f : LInfty d → ℝ := fun x => x i
      have hN0 : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (countPred T (fun x => f x ≤ l i) : ℝ) :=
        le_countPred_le_lowerQuantile hT i hq4d
      have hNK : (countPred T (fun x => f x ≤ l i + 2 * (K : ℝ)) : ℝ) < (T.card : ℝ) / 2 := by
        have hle : countPred T (fun x => f x ≤ l i + 2 * (K : ℝ)) ≤
            countPred T (fun x => x i < m i) :=
          countPred_mono T (fun x _ hx => by dsimp only [f] at hx; linarith)
        exact lt_of_le_of_lt (by exact_mod_cast hle)
          (countPred_lt_lowerQuantile_lt hT i (by positivity) hq2)
      set hex := exists_good_step hd hT hρ0 hρ1 f (l i) hN0 hNK
      set k := Nat.find hex
      have hk_spec := Nat.find_spec hex
      have hk_lt_K : k < K := (lt_min_iff.1 hk_spec.1).1
      set δ := safeShift T f (l i) k
      set t := l i + 2 * (k : ℝ) + 1 + δ
      have hL_eq : sepLeft T i t = T.filter (fun x => f x ≤ l i + 2 * (k : ℝ)) := by
        ext x
        rw [mem_sepLeft, Finset.mem_filter]
        refine and_congr_right (fun hx => ?_)
        have h1 : t - 1 = l i + 2 * (k : ℝ) + δ := by dsimp only [t]; ring
        rw [h1]
        exact safeShift_filter_left T f (l i) k hx
      have hLM_eq : sepLeft T i t ∪ sepMid T i t =
          T.filter (fun x => f x ≤ l i + 2 * ((k + 1 : ℕ) : ℝ)) := by
        ext x
        simp only [Finset.mem_union, mem_sepLeft, mem_sepMid, Finset.mem_filter]
        constructor
        · rintro (⟨hx, hlt⟩ | ⟨hx, _, hle⟩)
          · refine ⟨hx, (safeShift_filter_right T f (l i) k hx).1 ?_⟩
            have : t + 1 = l i + 2 * ((k + 1 : ℕ) : ℝ) + δ := by
              dsimp only [t]; push_cast; ring
            dsimp only [f]; linarith
          · refine ⟨hx, (safeShift_filter_right T f (l i) k hx).1 ?_⟩
            have : t + 1 = l i + 2 * ((k + 1 : ℕ) : ℝ) + δ := by
              dsimp only [t]; push_cast; ring
            dsimp only [f]; linarith
        · rintro ⟨hx, hle⟩
          have hle' : x i ≤ t + 1 := by
            have h1 := (safeShift_filter_right T f (l i) k hx).2 hle
            have : t + 1 = l i + 2 * ((k + 1 : ℕ) : ℝ) + δ := by
              dsimp only [t]; push_cast; ring
            dsimp only [f] at h1; linarith
          rcases lt_or_ge (x i) (t - 1) with hlt | hge
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr ⟨hx, hge, hle'⟩
      have hL_cnt : (sepLeft T i t).card = countPred T (fun x => f x ≤ l i + 2 * (k : ℝ)) := by
        rw [hL_eq]; simp [countPred]
      have hL4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ ((sepLeft T i t).card : ℝ) := by
        rw [hL_cnt]
        refine hN0.trans ?_
        have hmono : countPred T (fun x => f x ≤ l i) ≤
            countPred T (fun x => f x ≤ l i + 2 * (k : ℝ)) :=
          countPred_mono T (fun x _ hx => by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith)
        exact_mod_cast hmono
      have hLM_card : (sepLeft T i t).card + (sepMid T i t).card =
          countPred T (fun x => f x ≤ l i + 2 * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Finset.card_union_of_disjoint (disjoint_sepLeft_sepMid T i t), hLM_eq]
        simp [countPred]
      have hLM_lt : (countPred T (fun x => f x ≤ l i + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) <
          (T.card : ℝ) / 2 := by
        have hmono : countPred T (fun x => f x ≤ l i + 2 * ((k + 1 : ℕ) : ℝ)) ≤
            countPred T (fun x => f x ≤ l i + 2 * (K : ℝ)) :=
          countPred_mono T (fun x _ hx => by
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt_K
            linarith)
        exact lt_of_le_of_lt (by exact_mod_cast hmono) hNK
      have hR_eq : ((sepRight T i t).card : ℝ) =
          (T.card : ℝ) - (countPred T (fun x => f x ≤ l i + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) := by
        have htot : (sepLeft T i t).card + (sepMid T i t).card + (sepRight T i t).card = T.card :=
          card_sepLeft_add_sepMid_add_sepRight T i t
        rw [hLM_card] at htot
        have htotr : (countPred T (fun x => f x ≤ l i + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) +
            ((sepRight T i t).card : ℝ) = (T.card : ℝ) := by exact_mod_cast htot
        linarith
      have hR4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ ((sepRight T i t).card : ℝ) := by
        have h : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (T.card : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have hsum_rpow : 1 ≤ (((sepLeft T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) +
          (((sepRight T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) := by
        have hstep := hk_spec.2
        rw [← hL_cnt] at hstep
        have hγ_le : ((sepRight T i t).card : ℝ) / (T.card : ℝ) ≤
            (((sepRight T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) := by
          have hγpos : 0 < ((sepRight T i t).card : ℝ) / (T.card : ℝ) := by
            apply div_pos _ hTpos; linarith
          have hγ1 : ((sepRight T i t).card : ℝ) / (T.card : ℝ) ≤ 1 := by
            rw [div_le_one hTpos]; exact_mod_cast Finset.card_le_card (sepRight_subset T i t)
          simpa using Real.rpow_le_rpow_of_exponent_ge hγpos hγ1 (by linarith : 1 - ρ ≤ 1)
        have h1m : 1 - ((sepRight T i t).card : ℝ) / (T.card : ℝ) =
            (countPred T (fun x => f x ≤ l i + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) / (T.card : ℝ) := by
          rw [hR_eq, sub_div, div_self hTpos.ne']
          ring
        linarith
      exact build_separator_from_counts hd hT i t hL4d hR4d hsum_rpow
  · -- Case 1c: right doubling scan (symmetric via f x = -x i).
    set i := trig.min' htrig
    change ¬ 2 < m' i - m i at hgap
    change ¬ 2 * (K : ℝ) + 2 < m i - l i at hleft
    refine ⟨?_, ?_⟩
    · simp only [Timed.tick_steps]
      have h1 : d ≤ d * T.card := Nat.le_mul_of_pos_right d hT1
      have h2 : T.card ≤ d * T.card := Nat.le_mul_of_pos_left T.card hd1n
      have h3 : 1 ≤ d * T.card := Nat.mul_pos hd hT1
      nlinarith
    · simp only [Timed.tick_val]
      let f : LInfty d → ℝ := fun x => -(x i)
      have hright : 2 * (K : ℝ) + 2 < u i - m' i := by
        have hi_cond := (Finset.mem_filter.1 (Finset.min'_mem trig htrig)).2
        rcases hi_cond with h1 | h2 | h3
        · exact absurd h1 hgap
        · exact absurd h2 hleft
        · exact h3
      have hN0 : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (countPred T (fun x => f x ≤ -(u i)) : ℝ) := by
        have heq : countPred T (fun x => f x ≤ -(u i)) = countPred T (fun x => u i ≤ x i) := by
          unfold countPred; congr 1; ext x; simp only [Finset.mem_filter, f, neg_le_neg_iff]
        rw [heq]
        exact le_countPred_ge_upperQuantile hT i hq4d
      have hNK : (countPred T (fun x => f x ≤ -(u i) + 2 * (K : ℝ)) : ℝ) < (T.card : ℝ) / 2 := by
        have hle : countPred T (fun x => f x ≤ -(u i) + 2 * (K : ℝ)) ≤
            countPred T (fun x => m' i < x i) :=
          countPred_mono T (fun x _ hx => by dsimp only [f] at hx; linarith)
        exact lt_of_le_of_lt (by exact_mod_cast hle)
          (countPred_gt_upperQuantile_lt hT i (by positivity) hq2)
      set hex := exists_good_step hd hT hρ0 hρ1 f (-(u i)) hN0 hNK
      set k := Nat.find hex
      have hk_spec := Nat.find_spec hex
      have hk_lt_K : k < K := (lt_min_iff.1 hk_spec.1).1
      set δ := safeShift T f (-(u i)) k
      set t := u i - 2 * (k : ℝ) - 1 - δ
      have hR_eq : sepRight T i t = T.filter (fun x => f x ≤ -(u i) + 2 * (k : ℝ)) := by
        ext x
        rw [mem_sepRight, Finset.mem_filter]
        refine and_congr_right (fun hx => ?_)
        have h1 : t + 1 < x i ↔ f x < -(u i) + 2 * (k : ℝ) + δ := by
          dsimp only [t, f]; constructor <;> intro h <;> linarith
        rw [h1]
        exact safeShift_filter_left T f (-(u i)) k hx
      have hRM_eq : sepMid T i t ∪ sepRight T i t =
          T.filter (fun x => f x ≤ -(u i) + 2 * ((k + 1 : ℕ) : ℝ)) := by
        ext x
        simp only [Finset.mem_union, mem_sepMid, mem_sepRight, Finset.mem_filter]
        constructor
        · rintro (⟨hx, hge, _⟩ | ⟨hx, hgt⟩)
          · refine ⟨hx, (safeShift_filter_right T f (-(u i)) k hx).1 ?_⟩
            dsimp only [t, f]; push_cast; linarith
          · refine ⟨hx, (safeShift_filter_right T f (-(u i)) k hx).1 ?_⟩
            dsimp only [t, f]; push_cast; linarith
        · rintro ⟨hx, hle⟩
          have hge' : t - 1 ≤ x i := by
            have h1 := (safeShift_filter_right T f (-(u i)) k hx).2 hle
            dsimp only [t, f] at h1 ⊢; push_cast at h1; linarith
          rcases le_or_gt (x i) (t + 1) with hle1 | hgt1
          · exact Or.inl ⟨hx, hge', hle1⟩
          · exact Or.inr ⟨hx, hgt1⟩
      have hR_cnt : (sepRight T i t).card =
          countPred T (fun x => f x ≤ -(u i) + 2 * (k : ℝ)) := by
        rw [hR_eq]; simp [countPred]
      have hR4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ ((sepRight T i t).card : ℝ) := by
        rw [hR_cnt]
        refine hN0.trans ?_
        have hmono : countPred T (fun x => f x ≤ -(u i)) ≤
            countPred T (fun x => f x ≤ -(u i) + 2 * (k : ℝ)) :=
          countPred_mono T (fun x _ hx => by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith)
        exact_mod_cast hmono
      have hRM_card : (sepMid T i t).card + (sepRight T i t).card =
          countPred T (fun x => f x ≤ -(u i) + 2 * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Finset.card_union_of_disjoint (disjoint_sepMid_sepRight T i t), hRM_eq]
        simp [countPred]
      have hRM_lt : (countPred T (fun x => f x ≤ -(u i) + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) <
          (T.card : ℝ) / 2 := by
        have hmono : countPred T (fun x => f x ≤ -(u i) + 2 * ((k + 1 : ℕ) : ℝ)) ≤
            countPred T (fun x => f x ≤ -(u i) + 2 * (K : ℝ)) :=
          countPred_mono T (fun x _ hx => by
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt_K
            linarith)
        exact lt_of_le_of_lt (by exact_mod_cast hmono) hNK
      have hL_eq : ((sepLeft T i t).card : ℝ) =
          (T.card : ℝ) - (countPred T (fun x => f x ≤ -(u i) + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) := by
        have htot : (sepLeft T i t).card + (sepMid T i t).card + (sepRight T i t).card = T.card :=
          card_sepLeft_add_sepMid_add_sepRight T i t
        have htot2 : (sepLeft T i t).card + ((sepMid T i t).card + (sepRight T i t).card) =
            T.card := by omega
        rw [hRM_card] at htot2
        have htotr : ((sepLeft T i t).card : ℝ) +
            (countPred T (fun x => f x ≤ -(u i) + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) =
            (T.card : ℝ) := by exact_mod_cast htot2
        linarith
      have hL4d : (T.card : ℝ) / (4 * (d : ℝ)) ≤ ((sepLeft T i t).card : ℝ) := by
        have h : (T.card : ℝ) / (4 * (d : ℝ)) ≤ (T.card : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have hsum_rpow : 1 ≤ (((sepLeft T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) +
          (((sepRight T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) := by
        have hstep := hk_spec.2
        rw [← hR_cnt] at hstep
        have hα_le : ((sepLeft T i t).card : ℝ) / (T.card : ℝ) ≤
            (((sepLeft T i t).card : ℝ) / (T.card : ℝ)) ^ (1 - ρ) := by
          have hαpos : 0 < ((sepLeft T i t).card : ℝ) / (T.card : ℝ) := by
            apply div_pos _ hTpos; linarith
          have hα1 : ((sepLeft T i t).card : ℝ) / (T.card : ℝ) ≤ 1 := by
            rw [div_le_one hTpos]; exact_mod_cast Finset.card_le_card (sepLeft_subset T i t)
          simpa using Real.rpow_le_rpow_of_exponent_ge hαpos hα1 (by linarith : 1 - ρ ≤ 1)
        have h1m : 1 - ((sepLeft T i t).card : ℝ) / (T.card : ℝ) =
            (countPred T (fun x => f x ≤ -(u i) + 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) /
              (T.card : ℝ) := by
          rw [hL_eq, sub_div, div_self hTpos.ne']
          ring
        linarith
      exact build_separator_from_counts hd hT i t hL4d hR4d hsum_rpow
  · -- Case 2: dense box.
    refine ⟨?_, ?_⟩
    · simp only [Timed.tick_steps]
      have h1 : d ≤ d * T.card := Nat.le_mul_of_pos_right d hT1
      nlinarith
    · simp only [Timed.tick_val]
      set core : Finset (LInfty d) := T.filter (fun x => ∀ i : Fin d, l i ≤ x i ∧ x i ≤ u i)
      have hsub_bad : T \ core ⊆ Finset.univ.biUnion (fun i : Fin d =>
          T.filter (fun x => x i < l i) ∪ T.filter (fun x => u i < x i)) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hnot : ¬ ∀ i : Fin d, l i ≤ x i ∧ x i ≤ u i := fun hall =>
          hx.2 (Finset.mem_filter.2 ⟨hx.1, hall⟩)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
        by_cases hxl : x i < l i
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx.1, hxl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx.1, hi (not_lt.1 hxl)⟩)
      have hcore_card : (T.card : ℝ) / 2 < (core.card : ℝ) := by
        have h1 : (T \ core).card ≤ ∑ i : Fin d,
            (countPred T (fun x => x i < l i) + countPred T (fun x => u i < x i)) := by
          calc (T \ core).card
              ≤ (Finset.univ.biUnion (fun i : Fin d =>
                  T.filter (fun x => x i < l i) ∪ T.filter (fun x => u i < x i))).card :=
                Finset.card_le_card hsub_bad
            _ ≤ ∑ i : Fin d,
                (T.filter (fun x => x i < l i) ∪ T.filter (fun x => u i < x i)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ i : Fin d,
                (countPred T (fun x => x i < l i) + countPred T (fun x => u i < x i)) :=
                Finset.sum_le_sum (fun i _ => by
                  simpa [countPred] using Finset.card_union_le
                    (T.filter (fun x => x i < l i)) (T.filter (fun x => u i < x i)))
        have h1r : ((T \ core).card : ℝ) ≤ ∑ i : Fin d,
            ((countPred T (fun x => x i < l i) : ℝ) + (countPred T (fun x => u i < x i) : ℝ)) := by
          exact_mod_cast h1
        have hsum_lt : ∑ i : Fin d,
            ((countPred T (fun x => x i < l i) : ℝ) +
              (countPred T (fun x => u i < x i) : ℝ)) <
            ∑ _i : Fin d, ((T.card : ℝ) / (4 * (d : ℝ)) + (T.card : ℝ) / (4 * (d : ℝ))) := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩) ?_
          intro i _
          exact add_lt_add (countPred_lt_lowerQuantile_lt hT i (by positivity) hq4d)
            (countPred_gt_upperQuantile_lt hT i (by positivity) hq4d)
        have hsum_eq : ∑ _i : Fin d,
            ((T.card : ℝ) / (4 * (d : ℝ)) + (T.card : ℝ) / (4 * (d : ℝ))) = (T.card : ℝ) / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring
        have hs : (T \ core).card + core.card = T.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hsr : ((T \ core).card : ℝ) + (core.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hs
        linarith
      have hcore_ne : core.Nonempty :=
        Finset.card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < (core.card : ℝ)))
      set xstar := Classical.choose hcore_ne
      have hxstar : xstar ∈ core := Classical.choose_spec hcore_ne
      have hxstar_T : xstar ∈ T := (Finset.mem_filter.1 hxstar).1
      have hxstar_box : ∀ i : Fin d, l i ≤ xstar i ∧ xstar i ≤ u i := (Finset.mem_filter.1 hxstar).2
      have hbox_width : ∀ i : Fin d, u i - l i ≤ indykRadius d ρ := by
        intro i
        have hni : i ∉ trig := fun h => htrig ⟨i, h⟩
        simp only [trig, Finset.mem_filter, Finset.mem_univ, true_and] at hni
        push Not at hni
        rcases hni with ⟨h1, h2, h3⟩
        unfold indykRadius
        linarith
      have hcore_sub : core ⊆ ballFinset T xstar (indykRadius d ρ) := by
        intro y hy
        rw [mem_ballFinset]
        refine ⟨(Finset.mem_filter.1 hy).1, ?_⟩
        rw [dist_linfty_le_iff (indykRadius_pos d ρ).le]
        intro i
        have hyb := (Finset.mem_filter.1 hy).2 i
        have hxb := hxstar_box i
        have hw := hbox_width i
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      refine ⟨hxstar_T, hcore_card.le.trans ?_⟩
      exact_mod_cast Finset.card_le_card hcore_sub

end Papers.arxiv_2608_22488
