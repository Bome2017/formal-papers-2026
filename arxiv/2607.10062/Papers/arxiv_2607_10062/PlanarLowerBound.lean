module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling
public import Papers.arxiv_2607_10062.PlanarLowerBoundLemmas

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar `(3 + ε)`-Spanner Lower Bound: Level Decomposition and Main Theorems

This module completes Section 3.1 (`lem:manym`, `lem:Ei`, `cor:basic`, and `thm:LB`) of
"Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`):

* **Slope-level thresholds and depth bound (`lem:manym`)**: `lbH`, `lbT`, `lbTau`, `lbMaxLevel`,
  `lbMaxLevel_exp_bound`, and `lbMaxLevel_omega`.
* **Slope-level edge partition and per-level lower bounds (`lem:Ei`)**: `edgeSlopeAbs`,
  `lbEdgeLevel`, `sum_card_lbEdgeLevel_le`, `card_lbEdgeLevel_zero_ge`, and
  `card_lbEdgeLevel_ge`.
* **Basic and general planar `(3 + ε)`-spanner lower bounds (`cor:basic`, `thm:LB`)**:
  `planar_lb_basic` and `exists_planar_bichromatic_three_add_eps_spanner_lower_bound`.

## Main declarations

* `Papers.arxiv_2607_10062.lbH`, `Papers.arxiv_2607_10062.lbT`,
  `Papers.arxiv_2607_10062.lbTau`, `Papers.arxiv_2607_10062.lbMaxLevel`
* `Papers.arxiv_2607_10062.lbMaxLevel_exp_bound`,
  `Papers.arxiv_2607_10062.lbMaxLevel_omega`
* `Papers.arxiv_2607_10062.edgeSlopeAbs`, `Papers.arxiv_2607_10062.lbEdgeLevel`
* `Papers.arxiv_2607_10062.sum_card_lbEdgeLevel_le`,
  `Papers.arxiv_2607_10062.card_lbEdgeLevel_zero_ge`,
  `Papers.arxiv_2607_10062.card_lbEdgeLevel_ge`
* `Papers.arxiv_2607_10062.planar_lb_basic`
* `Papers.arxiv_2607_10062.exists_planar_bichromatic_three_add_eps_spanner_lower_bound`

## Source correspondence

* Section 3.1 (`ssec:LB`): `lbH`, `lbT`, `lbTau`, `lbMaxLevel`, `edgeSlopeAbs`, `lbEdgeLevel`,
  `lbMaxLevel_omega` (`lem:manym`), `card_lbEdgeLevel_ge` (`lem:Ei`), `planar_lb_basic`
  (`cor:basic`), and `exists_planar_bichromatic_three_add_eps_spanner_lower_bound` (`thm:LB`).
-/

public section

namespace Papers.arxiv_2607_10062

open scoped Papers.arxiv_2607_10062

section SlopeThresholds

/-- Recursive slope-level thresholds `h_i` in Section 3.1 (`h_0 = 0`, `h_1 = 3 √ε`,
`h_{i+2} = 7 (2 t_{i+1} + 4) h_{i+1}`). -/
@[expose]
noncomputable def lbH (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 3 * Real.sqrt ε
  | i + 2 => 7 * (2 * (2 * lbH ε (i + 1) / (3 * Real.sqrt ε)) + 4) * lbH ε (i + 1)

/-- Normalized slope threshold `t_i = 2 h_i / (3 √ε)`. -/
@[expose]
noncomputable def lbT (ε : ℝ) (i : ℕ) : ℝ :=
  2 * lbH ε i / (3 * Real.sqrt ε)

/-- Middle-strip height parameter `τ_i = (2 t_i + 4) h_i`. -/
@[expose]
noncomputable def lbTau (ε : ℝ) (i : ℕ) : ℝ :=
  (2 * lbT ε i + 4) * lbH ε i

@[simp]
theorem lbH_zero (ε : ℝ) : lbH ε 0 = 0 := rfl

@[simp]
theorem lbH_one (ε : ℝ) : lbH ε 1 = 3 * Real.sqrt ε := rfl

theorem lbH_succ_succ (ε : ℝ) (i : ℕ) :
    lbH ε (i + 2) = 7 * (2 * lbT ε (i + 1) + 4) * lbH ε (i + 1) := rfl

theorem lbT_def (ε : ℝ) (i : ℕ) :
    lbT ε i = 2 * lbH ε i / (3 * Real.sqrt ε) := rfl

theorem lbTau_def (ε : ℝ) (i : ℕ) :
    lbTau ε i = (2 * lbT ε i + 4) * lbH ε i := rfl

theorem lbH_succ_succ_tau (ε : ℝ) (i : ℕ) :
    lbH ε (i + 2) = 7 * lbTau ε (i + 1) := by
  rw [lbH_succ_succ, lbTau_def, mul_assoc]

theorem lbH_nonneg (ε : ℝ) (i : ℕ) : 0 ≤ lbH ε i := by
  induction i with
  | zero => simp
  | succ i ih =>
    cases i with
    | zero => rw [lbH_one]; positivity
    | succ j =>
      rw [lbH_succ_succ, lbT_def]
      have h1 : 0 ≤ 2 * lbH ε (j + 1) / (3 * Real.sqrt ε) := by positivity
      nlinarith

theorem lbT_nonneg (ε : ℝ) (i : ℕ) : 0 ≤ lbT ε i :=
  div_nonneg (mul_nonneg (by norm_num) (lbH_nonneg ε i)) (by positivity)

theorem lbTau_nonneg (ε : ℝ) (i : ℕ) : 0 ≤ lbTau ε i :=
  mul_nonneg (by linarith [lbT_nonneg ε i]) (lbH_nonneg ε i)

theorem lbH_mono (ε : ℝ) : Monotone (lbH ε) := by
  refine monotone_nat_of_le_succ fun i => ?_
  cases i with
  | zero => exact lbH_nonneg ε 1
  | succ i =>
    rw [lbH_succ_succ]
    have hT := lbT_nonneg ε (i + 1)
    have hH := lbH_nonneg ε (i + 1)
    nlinarith

theorem lbH_pos {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : 1 ≤ i) : 0 < lbH ε i :=
  lt_of_lt_of_le (by rw [lbH_one]; positivity) (lbH_mono ε hi)

theorem lbT_one {ε : ℝ} (hε : 0 < ε) : lbT ε 1 = 2 := by
  rw [lbT_def, lbH_one]
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  field_simp

theorem lbT_succ {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : 1 ≤ i) :
    lbT ε (i + 1) = 14 * lbT ε i ^ 2 + 28 * lbT ε i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [lbT_def, lbH_succ_succ, lbT_def]
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  field_simp; ring

theorem lbT_ge_two {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : 1 ≤ i) : 2 ≤ lbT ε i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction k with
  | zero => simp [lbT_one hε]
  | succ k ih =>
    have hk : 1 ≤ k + 1 := by omega
    have ih' := ih hk
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, lbT_succ hε hk]
    nlinarith

theorem lbT_succ_le {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : 1 ≤ i) :
    lbT ε (i + 1) ≤ 28 * lbT ε i ^ 2 := by
  rw [lbT_succ hε hi]; nlinarith [lbT_ge_two hε hi]

theorem lbT_bound {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : 1 ≤ i) :
    28 * lbT ε i ≤ (56 : ℝ) ^ (2 ^ (i - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction k with
  | zero => simp [lbT_one hε]; norm_num
  | succ k ih =>
    have hk : 1 ≤ k + 1 := by omega
    have hsq : 28 * lbT ε (k + 1 + 1) ≤ (28 * lbT ε (k + 1)) ^ 2 := by
      have := lbT_succ_le hε hk; nlinarith
    have hpow : (28 * lbT ε (k + 1)) ^ 2 ≤ ((56 : ℝ) ^ (2 ^ (k + 1 - 1))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (lbT_nonneg ε _)) (ih hk) 2
    rw [← pow_mul] at hpow
    have hexp : 2 ^ (k + 1 - 1) * 2 = 2 ^ (k + 1 + 1 - 1) := by
      change 2 ^ k * 2 = 2 ^ (k + 1); ring
    rw [hexp] at hpow
    exact hsq.trans hpow

private theorem lbH_ge_pow_two {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (2 : ℝ) ^ k * (3 * Real.sqrt ε) ≤ lbH ε (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := lbT_ge_two hε (by omega : 1 ≤ k + 1)
    have hH := lbH_nonneg ε (k + 1)
    have hmul : 2 * lbH ε (k + 1) ≤ lbH ε (k + 1 + 1) := by rw [lbH_succ_succ]; nlinarith
    calc (2 : ℝ) ^ (k + 1) * (3 * Real.sqrt ε)
        = 2 * ((2 : ℝ) ^ k * (3 * Real.sqrt ε)) := by ring
      _ ≤ lbH ε (k + 1 + 1) := by linarith

private theorem exists_lbH_gt_one_third {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 / 3 < lbH ε (m + 1) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (9 * Real.sqrt ε)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, lt_of_lt_of_le ?_ (lbH_ge_pow_two hε k)⟩
  have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 9 * Real.sqrt ε)).mp hk
  linarith

/-- Largest slope-level index `m` such that `lbH ε m ≤ 1 / 3 < lbH ε (m + 1)` (for `0 < ε`). -/
noncomputable def lbMaxLevel (ε : ℝ) : ℕ := by
  classical
  exact if hε : 0 < ε then Nat.find (exists_lbH_gt_one_third hε) else 0

theorem lbH_le_one_third {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : i ≤ lbMaxLevel ε) :
    lbH ε i ≤ 1 / 3 := by
  classical
  have hm : lbMaxLevel ε = Nat.find (exists_lbH_gt_one_third hε) := by simp [lbMaxLevel, hε]
  rw [hm] at hi
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
    have hnot := Nat.find_min (exists_lbH_gt_one_third hε) (by omega : k < Nat.find _)
    linarith

theorem one_third_lt_lbH_succ {ε : ℝ} (hε : 0 < ε) :
    1 / 3 < lbH ε (lbMaxLevel ε + 1) := by
  classical
  simpa [lbMaxLevel, hε] using Nat.find_spec (exists_lbH_gt_one_third hε)

/-- Exponential upper bound on `2 / (9 √ε)` in terms of `lbMaxLevel ε` (`lem:manym`). -/
theorem lbMaxLevel_exp_bound {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1 / 9) :
    2 / (9 * Real.sqrt ε) < (56 : ℝ) ^ (2 ^ (lbMaxLevel ε)) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have h1 : 1 / 3 < lbH ε (lbMaxLevel ε + 1) := one_third_lt_lbH_succ hε0
  have h2 : 2 / (9 * Real.sqrt ε) < lbT ε (lbMaxLevel ε + 1) := by
    rw [lbT_def]
    calc 2 / (9 * Real.sqrt ε) = 2 * (1 / 3) / (3 * Real.sqrt ε) := by ring
      _ < 2 * lbH ε (lbMaxLevel ε + 1) / (3 * Real.sqrt ε) := by gcongr
  have ht2 : 2 ≤ lbT ε (lbMaxLevel ε + 1) := lbT_ge_two hε0 (by omega)
  have h4 : 28 * lbT ε (lbMaxLevel ε + 1) ≤ (56 : ℝ) ^ (2 ^ (lbMaxLevel ε)) := by
    simpa using lbT_bound hε0 (i := lbMaxLevel ε + 1) (by omega)
  linarith

/-- Doubly logarithmic lower bound `lbMaxLevel ε ≥ Ω(log log (1 / ε))` (`lem:manym`). -/
theorem lbMaxLevel_omega :
    ∃ c > 0, ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      c * Real.log (Real.log (1 / ε)) ≤ (lbMaxLevel ε : ℝ) := by
  have hlog56 : 0 < Real.log 56 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := max 10 (2 * Real.log (4 * Real.log 56))
  let B : ℝ := max 4 (max (2 * Real.log (81 / 4)) (Real.exp A))
  let ε₀ : ℝ := Real.exp (-B)
  refine ⟨1 / (2 * Real.log 2), by positivity, ε₀, Real.exp_pos (-B), fun {ε} hε0 hε_lt => ?_⟩
  have hB4 : 4 ≤ B := le_max_left _ _
  have hB81 : 2 * Real.log (81 / 4) ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBexp : Real.exp A ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA_log : 2 * Real.log (4 * Real.log 56) ≤ A := le_max_right _ _
  have hε1 : ε < 1 / 9 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have he2 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have he4 : (9 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
      nlinarith
    have hexp_le : ε₀ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    have heinv : Real.exp (-4) < 1 / 9 := by
      rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 4)).mpr (by linarith)
    linarith
  have hsq : 4 / 81 * (1 / ε) < (56 : ℝ) ^ (2 * 2 ^ lbMaxLevel ε) := by
    have hpow := pow_lt_pow_left₀ (lbMaxLevel_exp_bound hε0 hε1) (by positivity) (by norm_num : 2 ≠
      0)
    rw [div_pow, mul_pow, Real.sq_sqrt hε0.le, ← pow_mul, mul_comm (2 ^ _)] at hpow
    linarith [show (2 : ℝ) ^ 2 / (9 ^ 2 * ε) = 4 / 81 * (1 / ε) by ring]
  have hlog_inv : B < Real.log (1 / ε) := by
    have hinv : Real.exp B < 1 / ε := by
      have : ε < (Real.exp B)⁻¹ := by simpa [ε₀, Real.exp_neg] using hε_lt
      exact (lt_one_div (Real.exp_pos B) hε0).mpr (by simpa [one_div] using this)
    rw [← Real.log_exp B]
    exact Real.log_lt_log (Real.exp_pos B) hinv
  have hlog1 := Real.log_lt_log (by positivity) hsq
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
  have hlog_4_81 : Real.log (4 / 81) = -Real.log (81 / 4) := by rw [← Real.log_inv]; norm_num
  have hhalf_log : (1 / 2) * Real.log (1 / ε) < (2 : ℝ) ^ lbMaxLevel ε * (2 * Real.log 56) := by
    push_cast at hlog1; linarith
  have hlog_ineq2 := Real.log_lt_log (by linarith) hhalf_log
  rw [Real.log_mul (by norm_num) (by linarith),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_ineq2
  have hlog_half : Real.log (1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
  have hlog_four : Real.log (4 * Real.log 56) = Real.log 2 + Real.log (2 * Real.log 56) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have hlog_log_gt : A < Real.log (Real.log (1 / ε)) := by
    rw [← Real.log_exp A]; exact Real.log_lt_log (Real.exp_pos A) (lt_of_le_of_lt hBexp hlog_inv)
  have hgoal : (1 / 2) * Real.log (Real.log (1 / ε)) < (lbMaxLevel ε : ℝ) * Real.log 2 := by
    linarith
  calc 1 / (2 * Real.log 2) * Real.log (Real.log (1 / ε))
      = ((1 / 2) * Real.log (Real.log (1 / ε))) / Real.log 2 := by ring
    _ ≤ ((lbMaxLevel ε : ℝ) * Real.log 2) / Real.log 2 :=
        div_le_div_of_nonneg_right hgoal.le hlog2.le
    _ = (lbMaxLevel ε : ℝ) := mul_div_cancel_right₀ _ hlog2.ne'

end SlopeThresholds

section SlopeEdgeLevels

/-- Absolute slope `|u 1 - v 1| / |u 0 - v 0|` of an unordered pair `s(u, v)` in `ℝ²`. -/
@[expose]
noncomputable def edgeSlopeAbs (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Sym2.lift ⟨fun (u v : EuclideanSpace ℝ (Fin 2)) => |u 1 - v 1| / |u 0 - v 0|,
    fun u v => by dsimp only; rw [abs_sub_comm (u 1), abs_sub_comm (u 0)]⟩ e

@[simp]
theorem edgeSlopeAbs_mk (u v : EuclideanSpace ℝ (Fin 2)) :
    edgeSlopeAbs s(u, v) = |u 1 - v 1| / |u 0 - v 0| := rfl

private theorem edgeSlopeAbs_of_oppositeSides {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hRB : IsUnitSquareOppositeSides R B) {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ R) (hb : b ∈ B) :
    edgeSlopeAbs s(r, b) = |r 1 - b 1| := by
  rw [edgeSlopeAbs_mk, (hRB.1 r hr).1, (hRB.2 b hb).1]
  norm_num

/-- Edges of `H` whose absolute slope lies in `[lbH ε i, lbH ε (i + 1))`. -/
noncomputable def lbEdgeLevel (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) [Fintype H.edgeSet]
    (ε : ℝ) (i : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact H.edgeFinset.filter fun e => lbH ε i ≤ edgeSlopeAbs e ∧ edgeSlopeAbs e < lbH ε (i + 1)

theorem mem_lbEdgeLevel_iff {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} [Fintype H.edgeSet]
    {ε : ℝ} {i : ℕ} {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ lbEdgeLevel H ε i ↔
      e ∈ H.edgeFinset ∧ lbH ε i ≤ edgeSlopeAbs e ∧ edgeSlopeAbs e < lbH ε (i + 1) := by
  classical
  simp [lbEdgeLevel]

/-- Disjointness across levels yields `∑ i < lbMaxLevel ε, |E_i| ≤ |E(H)|`. -/
theorem sum_card_lbEdgeLevel_le (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) [Fintype H.edgeSet]
    (ε : ℝ) :
    ∑ i ∈ Finset.range (lbMaxLevel ε), (lbEdgeLevel H ε i).card ≤ H.edgeFinset.card := by
  classical
  have hdisj : (Finset.range (lbMaxLevel ε) : Set ℕ).PairwiseDisjoint (lbEdgeLevel H ε) := by
    intro i _ j _ hij
    change Disjoint (lbEdgeLevel H ε i) (lbEdgeLevel H ε j)
    rw [Finset.disjoint_left]
    intro e hei hej
    rw [mem_lbEdgeLevel_iff] at hei hej
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [lbH_mono ε hlt]
    · linarith [lbH_mono ε hgt]
  calc ∑ i ∈ Finset.range (lbMaxLevel ε), (lbEdgeLevel H ε i).card
      = ((Finset.range (lbMaxLevel ε)).biUnion (lbEdgeLevel H ε)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ H.edgeFinset.card := Finset.card_le_card fun e he => by
        obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
        exact (mem_lbEdgeLevel_iff.mp hei).1

private theorem eps_lt_five_div_sqrt_two_sub_three {ε : ℝ} (hε1 : ε < 1 / 9) :
    ε < 5 / Real.sqrt 2 - 3 := by
  have hlt : (28 : ℝ) * Real.sqrt 2 < 45 := by
    have hsq : ((28 : ℝ) * Real.sqrt 2) ^ 2 < (45 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : (28 : ℝ) / 9 < 5 / Real.sqrt 2 := (lt_div_iff₀ hsqrt2).mpr (by linarith)
  linarith

private theorem lbBasicBlue_y_sep {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 9)
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hb₁ : b₁ ∈ lbBasicBlue ε) (hb₂ : b₂ ∈ lbBasicBlue ε)
    (hne : b₁ ≠ b₂) :
    3 * Real.sqrt ε ≤ |b₁ 1 - b₂ 1| := by
  obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hb₁
  obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hb₂
  have hpne : p₁ ≠ p₂ := fun h => hne (by subst h; rfl)
  have hm_pos : (0 : ℝ) < (lbCount ε : ℝ) := Nat.cast_pos.mpr (lbCount_pos hε0 hε1)
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hdiff : mkR2 1 (((p₁ : ℝ) + 1 / 2) / (lbCount ε : ℝ)) 1 -
      mkR2 1 (((p₂ : ℝ) + 1 / 2) / (lbCount ε : ℝ)) 1 =
      ((p₁ : ℝ) - p₂) / (lbCount ε : ℝ) := by simp only [mkR2_apply_one]; ring
  rw [hdiff, abs_div, abs_of_pos hm_pos]
  have h1_le_abs : (1 : ℝ) ≤ |(p₁ : ℝ) - p₂| := by
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · have hle : (p₁ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : (p₂ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hm_le := lbCount_le_inv ε
  have hinv : 3 * Real.sqrt ε ≤ 1 / (lbCount ε : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.sqrt ε)).mp hm_le
    linarith
  exact le_trans hinv (div_le_div_of_nonneg_right h1_le_abs hm_pos.le)

private theorem walk_adj_of_same_y {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 9)
    {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε))
    {r b : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ lbBasicRed ε) (hb : b ∈ lbBasicBlue ε)
    (hrb1 : r 1 = b 1) (w : H.Walk r b) (hw : walkWeight dist w ≤ (3 + ε) * dist r b) :
    H.Adj r b := by
  have hRB := lbBasic_oppositeSides ε
  have hlen := bipartite_walk_length_one_or_three hRB hH hε0.le
    (eps_lt_five_div_sqrt_two_sub_three hε1) hr hb w hw
  revert hw hlen
  match w with
  | .nil => intro _ h1; simp at h1
  | .cons hadj' .nil => intro _ _; exact hadj'
  | .cons _ (.cons _ .nil) => intro _ h3; simp at h3
  | .cons (v := b') h₁ (.cons (v := r') h₂ (.cons h₃' .nil)) =>
    intro hw _
    by_cases hbb' : b' = b
    · exact hbb' ▸ h₁
    · have hb'_mem : b' ∈ lbBasicBlue ε := by
        have hdisj := disjoint_of_isUnitSquareOppositeSides hRB
        rcases ((bipartitePointGraph_adj _ _ r b').mp (hH h₁)).2 with ⟨_, hb'⟩ | ⟨hrB, _⟩
        · exact hb'
        · exact absurd hr (Finset.disjoint_right.mp hdisj hrB)
      have hsep := lbBasicBlue_y_sep hε0 hε1 hb'_mem hb hbb'
      have hs_le : Real.sqrt ε ≤ 1 / 3 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      have hry : |r 1 - b 1| < Real.sqrt ε := by
        rw [hrb1, sub_self, abs_zero]; exact Real.sqrt_pos.mpr hε0
      have hsup : b' ∈ (SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃' .nil))).support := by
        simp [SimpleGraph.Walk.support_cons]
      have hmin := walk_vert_y_dist_lt_three_mul hRB hH hε0 le_rfl hs_le hr hb hry
        (.cons h₁ (.cons h₂ (.cons h₃' .nil))) hw hsup
      rw [hrb1, min_self] at hmin; linarith
  | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    intro _ h3; simp [SimpleGraph.Walk.length_cons] at h3

/-- Base slope level lower bound: at least `lbCount ε` horizontal edges belong to `E_0`. -/
theorem card_lbEdgeLevel_zero_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 9)
    (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) [Fintype H.edgeSet]
    (hsp : IsEuclideanSpanner (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε)) H (3 + ε)) :
    lbCount ε ≤ (lbEdgeLevel H ε 0).card := by
  classical
  let m := lbCount ε
  let f : ℕ → Sym2 (EuclideanSpace ℝ (Fin 2)) := fun p =>
    s(mkR2 0 (((p : ℝ) + 1 / 2) / (m : ℝ)), mkR2 1 (((p : ℝ) + 1 / 2) / (m : ℝ)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lbCount_pos hε0 hε1)
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    rcases Sym2.eq_iff.mp h with ⟨hL, _⟩ | ⟨hL, _⟩
    · have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hL
      simp only [mkR2_apply_one] at h1
      have hcast : (p₁ : ℝ) = (p₂ : ℝ) := by field_simp at h1; linarith
      exact Nat.cast_injective hcast
    · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hL
      simp only [mkR2_apply_zero] at h0; norm_num at h0
  have hsub : (Finset.range m).image f ⊆ lbEdgeLevel H ε 0 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    let r := mkR2 0 (((p : ℝ) + 1 / 2) / (m : ℝ))
    let b := mkR2 1 (((p : ℝ) + 1 / 2) / (m : ℝ))
    have hr : r ∈ lbBasicRed ε := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hb : b ∈ lbBasicBlue ε := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hRB := lbBasic_oppositeSides ε
    have hadjG : (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε)).Adj r b := by
      rw [bipartitePointGraph_adj]
      refine ⟨fun h => ?_, Or.inl ⟨hr, hb⟩⟩
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h; simp [r, b] at h0
    obtain ⟨w, hw⟩ := hsp.2 hadjG
    have hadjH := walk_adj_of_same_y hε0 hε1 hsp.1 hr hb (by simp [r, b]) w hw
    rw [mem_lbEdgeLevel_iff]
    refine ⟨SimpleGraph.mem_edgeFinset.mpr hadjH, ?_, ?_⟩
    · rw [edgeSlopeAbs_of_oppositeSides hRB hr hb, lbH_zero]; exact abs_nonneg _
    · rw [edgeSlopeAbs_of_oppositeSides hRB hr hb, lbH_one, show r 1 = b 1 by simp [r, b],
        sub_self, abs_zero]
      positivity
  calc m = (Finset.range m).card := (Finset.card_range m).symm
    _ = ((Finset.range m).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (lbEdgeLevel H ε 0).card := Finset.card_le_card hsub

private noncomputable def greedySep (d : ℝ) :
    List (EuclideanSpace ℝ (Fin 2)) → List (EuclideanSpace ℝ (Fin 2))
  | [] => []
  | x :: xs =>
    let rest := greedySep d xs
    if ∀ y ∈ rest, d ≤ |x 1 - y 1| then x :: rest else rest

private theorem greedySep_subset (d : ℝ) (L : List (EuclideanSpace ℝ (Fin 2))) :
    ∀ x ∈ greedySep d L, x ∈ L := by
  induction L with
  | nil => simp [greedySep]
  | cons a xs ih =>
    intro x hx; dsimp only [greedySep] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih x hx')
    · exact List.mem_cons_of_mem a (ih x hx)

private theorem greedySep_sep (d : ℝ) (L : List (EuclideanSpace ℝ (Fin 2))) :
    ∀ x ∈ greedySep d L, ∀ y ∈ greedySep d L, x ≠ y → d ≤ |x 1 - y 1| := by
  induction L with
  | nil => simp [greedySep]
  | cons a xs ih =>
    intro x hx y hy hne; dsimp only [greedySep] at hx hy
    split_ifs at hx hy with hcond
    · rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact hcond y hy'
      · rw [abs_sub_comm]; exact hcond x hx'
      · exact ih x hx' y hy' hne
    · exact ih x hx y hy hne

private theorem greedySep_cover {d : ℝ} (hd : 0 < d) (L : List (EuclideanSpace ℝ (Fin 2))) :
    ∀ z ∈ L, ∃ y ∈ greedySep d L, |z 1 - y 1| < d := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    intro z hz; dsimp only [greedySep]
    rcases List.mem_cons.mp hz with rfl | hz'
    · split_ifs with hcond
      · exact ⟨z, List.mem_cons_self, by simpa using hd⟩
      · push Not at hcond; exact hcond
    · obtain ⟨y, hy, hlt⟩ := ih z hz'
      split_ifs <;> [exact ⟨y, List.mem_cons_of_mem a hy, hlt⟩; exact ⟨y, hy, hlt⟩]

private theorem greedySep_finset_props {ε d : ℝ} (hd : 0 < d)
    {U S : Finset (EuclideanSpace ℝ (Fin 2))} (hSU : S ⊆ U)
    (hcover : ∀ a b : ℝ, (U.filter fun z => a ≤ z 1 ∧ z 1 ≤ b).card ≤
      Nat.floor ((lbCount ε : ℝ) * (b - a)) + 1) :
    let G := (greedySep d S.toList).toFinset
    G ⊆ S ∧ (∀ x ∈ G, ∀ y ∈ G, x ≠ y → d ≤ |x 1 - y 1|) ∧
      (S.card : ℝ) ≤ (G.card : ℝ) * ((lbCount ε : ℝ) * (2 * d) + 1) := by
  classical
  let G := (greedySep d S.toList).toFinset
  have hGS : G ⊆ S := fun x hx =>
    Finset.mem_toList.mp (greedySep_subset d S.toList x (List.mem_toFinset.mp hx))
  have hsep : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → d ≤ |x 1 - y 1| := fun x hx y hy hne =>
    greedySep_sep d S.toList x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hne
  have hS_sub : S ⊆ G.biUnion fun y => U.filter fun z => y 1 - d ≤ z 1 ∧ z 1 ≤ y 1 + d := by
    intro z hz
    obtain ⟨y, hyL, hy_lt⟩ := greedySep_cover hd S.toList z (Finset.mem_toList.mpr hz)
    refine Finset.mem_biUnion.mpr ⟨y, List.mem_toFinset.mpr hyL, Finset.mem_filter.mpr ⟨hSU hz, ?_⟩⟩
    have := abs_lt.mp hy_lt; exact ⟨by linarith, by linarith⟩
  have hcard_le : (S.card : ℝ) ≤ (G.card : ℝ) * ((lbCount ε : ℝ) * (2 * d) + 1) := by
    have h1 : (S.card : ℝ) ≤
        ∑ y ∈ G, ((U.filter fun z => y 1 - d ≤ z 1 ∧ z 1 ≤ y 1 + d).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le
    refine le_trans h1 ?_
    calc ∑ y ∈ G, ((U.filter fun z => y 1 - d ≤ z 1 ∧ z 1 ≤ y 1 + d).card : ℝ)
        ≤ ∑ _ ∈ G, ((lbCount ε : ℝ) * (2 * d) + 1) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hcovR : ((U.filter fun z => y 1 - d ≤ z 1 ∧ z 1 ≤ y 1 + d).card : ℝ) ≤
              (Nat.floor ((lbCount ε : ℝ) * (y 1 + d - (y 1 - d))) : ℝ) + 1 := by
            exact_mod_cast hcover (y 1 - d) (y 1 + d)
          have hfl := Nat.floor_le (show 0 ≤ (lbCount ε : ℝ) * (y 1 + d - (y 1 - d)) by
            rw [show y 1 + d - (y 1 - d) = 2 * d by ring]; positivity)
          rw [show y 1 + d - (y 1 - d) = 2 * d by ring] at hfl hcovR; linarith
      _ = (G.card : ℝ) * ((lbCount ε : ℝ) * (2 * d) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨hGS, hsep, hcard_le⟩

end SlopeEdgeLevels

section LevelEiLowerBound

private noncomputable def ehatSet (H : SimpleGraph (EuclideanSpace ℝ (Fin 2)))
    [Fintype H.edgeSet] (ε : ℝ) (i j : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (lbEdgeLevel H ε i).filter fun e =>
    ∃ v ∈ e, (j : ℝ) * lbH ε (i + 1) ≤ v 1 ∧ v 1 < ((j : ℝ) + 1) * lbH ε (i + 1)

private theorem mem_ehatSet_iff {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} [Fintype H.edgeSet]
    {ε : ℝ} {i j : ℕ} {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ ehatSet H ε i j ↔ e ∈ lbEdgeLevel H ε i ∧
      ∃ v ∈ e, (j : ℝ) * lbH ε (i + 1) ≤ v 1 ∧ v 1 < ((j : ℝ) + 1) * lbH ε (i + 1) := by
  classical
  simp [ehatSet]

private theorem sum_ehat_card_le (H : SimpleGraph (EuclideanSpace ℝ (Fin 2)))
    [Fintype H.edgeSet] {ε : ℝ} (hε : 0 < ε) (i J : ℕ) :
    ∑ j ∈ Finset.range J, (ehatSet H ε i j).card ≤ 2 * (lbEdgeLevel H ε i).card := by
  classical
  let h := lbH ε (i + 1)
  have hh_pos : 0 < h := lbH_pos hε (by omega)
  have hswap : ∑ j ∈ Finset.range J, (ehatSet H ε i j).card =
      ∑ e ∈ lbEdgeLevel H ε i, ((Finset.range J).filter fun j : ℕ =>
        ∃ v ∈ e, (j : ℝ) * h ≤ v 1 ∧ v 1 < ((j : ℝ) + 1) * h).card := by
    simp only [ehatSet, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ e ∈ lbEdgeLevel H ε i, ((Finset.range J).filter fun j : ℕ =>
        ∃ v ∈ e, (j : ℝ) * h ≤ v 1 ∧ v 1 < ((j : ℝ) + 1) * h).card
      ≤ ∑ _ ∈ lbEdgeLevel H ε i, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        induction e with
        | h u v =>
          have hsub : ((Finset.range J).filter fun j : ℕ =>
              ∃ w ∈ s(u, v), (j : ℝ) * h ≤ w 1 ∧ w 1 < ((j : ℝ) + 1) * h) ⊆
              ({Nat.floor (u 1 / h), Nat.floor (v 1 / h)} : Finset ℕ) := by
            intro j hj
            obtain ⟨w, hw, hlo, hhi⟩ := (Finset.mem_filter.mp hj).2
            have hw0 : 0 ≤ w 1 := le_trans (mul_nonneg (Nat.cast_nonneg j) hh_pos.le) hlo
            have hj_eq : j = Nat.floor (w 1 / h) := by
              rw [eq_comm, Nat.floor_eq_iff (div_nonneg hw0 hh_pos.le)]
              exact ⟨(le_div_iff₀ hh_pos).mpr hlo, (div_lt_iff₀ hh_pos).mpr hhi⟩
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> simp [hj_eq]
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    _ = 2 * (lbEdgeLevel H ε i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem bipartitePointGraph_symm {V : Type*} (R B : Finset V) :
    bipartitePointGraph R B = bipartitePointGraph B R := by
  ext u v; simp only [bipartitePointGraph_adj]; tauto

private theorem card_inc_le_of_side {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} [Fintype H.edgeSet]
    (hH : H ≤ bipartitePointGraph R B) {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hSR : S ⊆ R) {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hEH : E ⊆ H.edgeFinset) (hinc : ∀ r ∈ S, ∃ e ∈ E, r ∈ e) :
    S.card ≤ E.card := by
  classical
  let φ : EuclideanSpace ℝ (Fin 2) → Sym2 (EuclideanSpace ℝ (Fin 2)) := fun r =>
    if hr : r ∈ S then Classical.choose (hinc r hr) else s(r, r)
  have hmaps : ∀ r ∈ S, φ r ∈ E := fun r hr => by
    dsimp only [φ]
    split_ifs
    exact (Classical.choose_spec (hinc r hr)).1
  have hinj : Set.InjOn φ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe] at hr₁ hr₂
    by_contra hne
    dsimp only [φ] at heq
    split_ifs at heq
    have hm₁ := (Classical.choose_spec (hinc r₁ hr₁)).2
    have hm₂ := heq ▸ (Classical.choose_spec (hinc r₂ hr₂)).2
    have heH : Classical.choose (hinc r₁ hr₁) ∈ H.edgeFinset :=
      hEH (Classical.choose_spec (hinc r₁ hr₁)).1
    set e := Classical.choose (hinc r₁ hr₁)
    revert hm₁ hm₂ heH
    induction e with
    | h u v =>
      intro hm₁ hm₂ heH
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heH
      simp only [Sym2.mem_iff] at hm₁ hm₂
      have hadj12 : H.Adj r₁ r₂ := by
        rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
        · exact absurd rfl hne
        · exact heH
        · exact heH.symm
        · exact absurd rfl hne
      rcases ((bipartitePointGraph_adj R B r₁ r₂).mp (hH hadj12)).2 with
        ⟨_, hr₂B⟩ | ⟨hr₁B, _⟩
      · exact Finset.disjoint_left.mp hdisj (hSR hr₂) hr₂B
      · exact Finset.disjoint_left.mp hdisj (hSR hr₁) hr₁B
  exact Finset.card_le_card_of_injOn φ hmaps hinj

private theorem lbT_ge_112_of_two_le {ε : ℝ} (hε0 : 0 < ε) {i : ℕ} (hi : 2 ≤ i) :
    112 ≤ lbT ε i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction k with
  | zero => rw [show 0 + 2 = 1 + 1 by rfl, lbT_succ hε0 le_rfl, lbT_one hε0]; norm_num
  | succ k ih =>
    have hk : 2 ≤ k + 2 := by omega
    have ih' := ih hk
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, lbT_succ hε0 (by omega)]
    nlinarith

private theorem lbCount_ge_168 {ε : ℝ} (hε0 : 0 < ε) {i : ℕ} (hi : 1 ≤ i)
    (hi_max : i < lbMaxLevel ε) :
    168 ≤ lbCount ε ∧ (168 : ℝ) / 169 * (1 / (3 * Real.sqrt ε)) ≤ (lbCount ε : ℝ) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have h2_le_one_third : lbH ε 2 ≤ 1 / 3 := lbH_le_one_third hε0 (by omega)
  have h2_eq : lbH ε 2 = 56 * (3 * Real.sqrt ε) := by
    have heq := lbH_succ_succ ε 0
    rw [lbT_one hε0, lbH_one] at heq
    change lbH ε 2 = 7 * (2 * 2 + 4) * (3 * Real.sqrt ε) at heq
    rw [heq]; ring
  have hinv_ge : 168 ≤ 1 / (3 * Real.sqrt ε) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hm_ge : 168 ≤ lbCount ε := Nat.le_floor hinv_ge
  have hm_real : (168 : ℝ) ≤ (lbCount ε : ℝ) := by exact_mod_cast hm_ge
  have hlt := inv_lt_lbCount_add_one ε
  exact ⟨hm_ge, by linarith⟩

private theorem strip_card_ge {ε : ℝ} (hε0 : 0 < ε) {i : ℕ} (hi : 1 ≤ i)
    (hi_max : i < lbMaxLevel ε) {U : Finset (EuclideanSpace ℝ (Fin 2))} (a b : ℝ)
    (hlen : b - a = lbT ε i * lbH ε i)
    (hcard_floor : Nat.floor ((lbCount ε : ℝ) * (b - a)) ≤
      (U.filter fun p => a ≤ p 1 ∧ p 1 < b).card) :
    1 ≤ (U.filter fun p => a ≤ p 1 ∧ p 1 < b).card ∧
      lbT ε i ^ 2 / 4 ≤ ((U.filter fun p => a ≤ p 1 ∧ p 1 < b).card : ℝ) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have ⟨_, hm_frac⟩ := lbCount_ge_168 hε0 hi hi_max
  have ht2 : 2 ≤ lbT ε i := lbT_ge_two hε0 hi
  have hH_pos : 0 < lbH ε i := lbH_pos hε0 hi
  have hprod_eq : (1 / (3 * Real.sqrt ε)) * (lbT ε i * lbH ε i) = lbT ε i ^ 2 / 2 := by
    rw [lbT_def]; field_simp
  have hm_mul : (168 : ℝ) / 169 * (lbT ε i ^ 2 / 2) ≤ (lbCount ε : ℝ) * (b - a) := by
    rw [hlen]
    calc (168 : ℝ) / 169 * (lbT ε i ^ 2 / 2)
        = (168 / 169 * (1 / (3 * Real.sqrt ε))) * (lbT ε i * lbH ε i) := by
          rw [← hprod_eq]; ring
      _ ≤ (lbCount ε : ℝ) * (lbT ε i * lbH ε i) :=
          mul_le_mul_of_nonneg_right hm_frac (mul_nonneg (by linarith) hH_pos.le)
  have h1_le : (1 : ℝ) < (lbCount ε : ℝ) * (b - a) := by
    nlinarith [show 4 ≤ lbT ε i ^ 2 by nlinarith]
  have hfl_ge1 : 1 ≤ Nat.floor ((lbCount ε : ℝ) * (b - a)) :=
    Nat.le_floor (by norm_cast; exact h1_le.le)
  have hcard_ge1 : 1 ≤ (U.filter fun p => a ≤ p 1 ∧ p 1 < b).card := le_trans hfl_ge1 hcard_floor
  refine ⟨hcard_ge1, ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl | hi2
  · rw [lbT_one hε0]
    have hcard_real : (1 : ℝ) ≤ ((U.filter fun p => a ≤ p 1 ∧ p 1 < b).card : ℝ) := by
      exact_mod_cast hcard_ge1
    linarith
  · have ht112 : 112 ≤ lbT ε i := lbT_ge_112_of_two_le hε0 hi2
    have hfl_lt := Nat.lt_floor_add_one ((lbCount ε : ℝ) * (b - a))
    have hfl_real : (Nat.floor ((lbCount ε : ℝ) * (b - a)) : ℝ) ≤
        ((U.filter fun p => a ≤ p 1 ∧ p 1 < b).card : ℝ) := by exact_mod_cast hcard_floor
    have hsq_big : (1 : ℝ) ≤ (168 / 338 - 1 / 4) * lbT ε i ^ 2 := by nlinarith
    linarith

private theorem case2_intermediate_edge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 9)
    {i j : ℕ} (hi : 1 ≤ i) (hi_max : i < lbMaxLevel ε)
    {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} [Fintype H.edgeSet]
    (hsp : IsEuclideanSpanner (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε)) H (3 + ε))
    {r b : EuclideanSpace ℝ (Fin 2)}
    (hr_mem : r ∈ lbBasicRed ε) (hb_mem : b ∈ lbBasicBlue ε)
    (hr_strip : (j : ℝ) * lbH ε (i + 1) + 3 * lbTau ε i + (lbT ε i + 4) * lbH ε i ≤ r 1 ∧
      r 1 < (j : ℝ) * lbH ε (i + 1) + 4 * lbTau ε i)
    (hb_strip : (j : ℝ) * lbH ε (i + 1) + 3 * lbTau ε i ≤ b 1 ∧
      b 1 < (j : ℝ) * lbH ε (i + 1) + 3 * lbTau ε i + lbT ε i * lbH ε i)
    (hr_free : ¬ ∃ e ∈ lbEdgeLevel H ε i, r ∈ e)
    (hb_free : ¬ ∃ e ∈ lbEdgeLevel H ε i, b ∈ e) :
    ∃ b' ∈ lbBasicBlue ε, ∃ r' ∈ lbBasicRed ε,
      s(b', r') ∈ ehatSet H ε i j ∧ |b' 1 - r 1| < lbH ε i ∧ |r' 1 - b 1| < lbH ε i := by
  have hRB := lbBasic_oppositeSides ε
  have hdisj := disjoint_of_isUnitSquareOppositeSides hRB
  have hH_pos : 0 < lbH ε i := lbH_pos hε0 hi
  have ht2 : 2 ≤ lbT ε i := lbT_ge_two hε0 hi
  have htau_def := lbTau_def ε i
  have hh1_eq : lbH ε (i + 1) = 7 * lbTau ε i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact lbH_succ_succ_tau ε k
  have hh1_le : lbH ε (i + 1) ≤ 1 / 3 := lbH_le_one_third hε0 (by omega)
  have htau_pos : 0 < lbTau ε i := by rw [htau_def]; positivity
  have htau_le : lbTau ε i ≤ 1 / 3 := by linarith
  have hsqrt_le_tau : Real.sqrt ε ≤ lbTau ε i := by
    have h1 : 3 * Real.sqrt ε ≤ lbH ε i := by rw [← lbH_one]; exact lbH_mono ε hi
    have h2 : 8 * lbH ε i ≤ lbTau ε i := by rw [htau_def]; nlinarith
    linarith [Real.sqrt_nonneg ε]
  have hrb_gap : 4 * lbH ε i < r 1 - b 1 := by linarith
  have hrb_lt_tau : |r 1 - b 1| < lbTau ε i := by rw [abs_of_pos (by linarith)]; linarith
  have hnot_adj : ¬ H.Adj r b := by
    intro hadj
    apply hr_free
    refine ⟨s(r, b), mem_lbEdgeLevel_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_, ?_⟩,
      Sym2.mem_mk_left r b⟩
    · rw [edgeSlopeAbs_of_oppositeSides hRB hr_mem hb_mem, abs_of_pos (by linarith)]; linarith
    · rw [edgeSlopeAbs_of_oppositeSides hRB hr_mem hb_mem]; linarith
  have hadjG : (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε)).Adj r b := by
    rw [bipartitePointGraph_adj]
    exact ⟨fun h => Finset.disjoint_left.mp hdisj hr_mem (h ▸ hb_mem), Or.inl ⟨hr_mem, hb_mem⟩⟩
  obtain ⟨w, hw⟩ := hsp.2 hadjG
  have hlen := bipartite_walk_length_one_or_three hRB hsp.1 hε0.le
    (eps_lt_five_div_sqrt_two_sub_three hε1) hr_mem hb_mem w hw
  revert hw hlen
  match w with
  | .nil => intro _ h1; simp at h1
  | .cons hadj' .nil => intro _ _; exact absurd hadj' hnot_adj
  | .cons _ (.cons _ .nil) => intro _ h3; simp at h3
  | .cons (v := b') h₁ (.cons (v := r') h₂ (.cons h₃' .nil)) =>
    intro hw _
    have hb' : b' ∈ lbBasicBlue ε := by
      rcases ((bipartitePointGraph_adj _ _ r b').mp (hsp.1 h₁)).2 with ⟨_, hb'⟩ | ⟨hrB, _⟩
      · exact hb'
      · exact absurd hr_mem (Finset.disjoint_right.mp hdisj hrB)
    have hr' : r' ∈ lbBasicRed ε := by
      rcases ((bipartitePointGraph_adj _ _ r' b).mp (hsp.1 h₃')).2 with ⟨hr', _⟩ | ⟨_, hbR⟩
      · exact hr'
      · exact absurd hbR (Finset.disjoint_right.mp hdisj hb_mem)
    have hsup_b' : b' ∈ (SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃' .nil))).support := by
      simp [SimpleGraph.Walk.support_cons]
    have hsup_r' : r' ∈ (SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃' .nil))).support := by
      simp [SimpleGraph.Walk.support_cons]
    have hmin_b' := walk_vert_y_dist_lt_three_mul hRB hsp.1 hε0 hsqrt_le_tau htau_le
      hr_mem hb_mem hrb_lt_tau (.cons h₁ (.cons h₂ (.cons h₃' .nil))) hw hsup_b'
    have hmin_r' := walk_vert_y_dist_lt_three_mul hRB hsp.1 hε0 hsqrt_le_tau htau_le
      hr_mem hb_mem hrb_lt_tau (.cons h₁ (.cons h₂ (.cons h₃' .nil))) hw hsup_r'
    have hb'_box : (j : ℝ) * lbH ε (i + 1) ≤ b' 1 ∧ b' 1 < ((j : ℝ) + 1) * lbH ε (i + 1) := by
      rcases min_lt_iff.mp hmin_b' with hbr | hbb
      · constructor <;> linarith [(abs_lt.mp hbr).1, (abs_lt.mp hbr).2]
      · constructor <;> linarith [(abs_lt.mp hbb).1, (abs_lt.mp hbb).2]
    have hb'_lt_4tau : |b' 1 - r 1| < 4 * lbTau ε i := by
      rcases min_lt_iff.mp hmin_b' with hbr | hbb
      · linarith
      · have htri := abs_sub_le (b' 1) (b 1) (r 1)
        rw [abs_sub_comm (b 1) (r 1)] at htri; linarith
    have hr'_lt_4tau : |r' 1 - b 1| < 4 * lbTau ε i := by
      rcases min_lt_iff.mp hmin_r' with hrr | hrb_lt
      · have htri := abs_sub_le (r' 1) (r 1) (b 1); linarith
      · linarith
    have hb'r_lt_h : |b' 1 - r 1| < lbH ε i := by
      by_contra hge; push Not at hge; apply hr_free
      refine ⟨s(r, b'), mem_lbEdgeLevel_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr h₁, ?_, ?_⟩,
        Sym2.mem_mk_left r b'⟩
      · rw [edgeSlopeAbs_of_oppositeSides hRB hr_mem hb', abs_sub_comm]; exact hge
      · rw [edgeSlopeAbs_of_oppositeSides hRB hr_mem hb', abs_sub_comm]; linarith
    have hr'b_lt_h : |r' 1 - b 1| < lbH ε i := by
      by_contra hge; push Not at hge; apply hb_free
      refine ⟨s(r', b), mem_lbEdgeLevel_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr h₃', ?_, ?_⟩,
        Sym2.mem_mk_right r' b⟩
      · rw [edgeSlopeAbs_of_oppositeSides hRB hr' hb_mem]; exact hge
      · rw [edgeSlopeAbs_of_oppositeSides hRB hr' hb_mem]; linarith
    have hb'r'_gt : 2 * lbH ε i < b' 1 - r' 1 := by
      linarith [(abs_lt.mp hb'r_lt_h).1, (abs_lt.mp hr'b_lt_h).2]
    have hb'r'_lt : |b' 1 - r' 1| < lbH ε (i + 1) := by
      have htri : |b' 1 - r' 1| ≤ |b' 1 - r 1| + |r 1 - b 1| + |b 1 - r' 1| := by
        have h1 := abs_sub_le (b' 1) (r 1) (r' 1)
        have h2 := abs_sub_le (r 1) (b 1) (r' 1)
        linarith
      rw [abs_sub_comm (b 1) (r' 1)] at htri
      have htau_gt : 2 * lbH ε i + lbTau ε i < lbH ε (i + 1) := by rw [hh1_eq, htau_def]; nlinarith
      linarith
    have hedge : s(b', r') ∈ ehatSet H ε i j := by
      rw [mem_ehatSet_iff, mem_lbEdgeLevel_iff]
      refine ⟨⟨SimpleGraph.mem_edgeFinset.mpr h₂, ?_, ?_⟩, b', Sym2.mem_mk_left b' r', hb'_box⟩
      · rw [edgeSlopeAbs_mk, (hRB.2 b' hb').1, (hRB.1 r' hr').1]
        norm_num; exact le_trans (by linarith) (le_abs_self _)
      · rw [edgeSlopeAbs_mk, (hRB.2 b' hb').1, (hRB.1 r' hr').1]
        norm_num; exact hb'r'_lt
    exact ⟨b', hb', r', hr', hedge, hb'r_lt_h, hr'b_lt_h⟩
  | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    intro _ h3; simp [SimpleGraph.Walk.length_cons] at h3

private theorem case2_card_ehat_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 9)
    {i j : ℕ} (hi : 1 ≤ i) (hi_max : i < lbMaxLevel ε)
    {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} [Fintype H.edgeSet]
    (hsp : IsEuclideanSpanner (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε)) H (3 + ε))
    {Rfree Bfree : Finset (EuclideanSpace ℝ (Fin 2))}
    (hR_sub : Rfree ⊆ lbBasicRed ε) (hB_sub : Bfree ⊆ lbBasicBlue ε)
    (hR_card_lb : lbT ε i ^ 2 / 8 ≤ (Rfree.card : ℝ))
    (hB_card_lb : lbT ε i ^ 2 / 8 ≤ (Bfree.card : ℝ))
    (hR_free : ∀ r ∈ Rfree, (j : ℝ) * lbH ε (i + 1) + 3 * lbTau ε i + (lbT ε i + 4) * lbH ε i ≤
        r 1 ∧ r 1 < (j : ℝ) * lbH ε (i + 1) + 4 * lbTau ε i ∧
        ¬ ∃ e ∈ lbEdgeLevel H ε i, r ∈ e)
    (hB_free : ∀ b ∈ Bfree, (j : ℝ) * lbH ε (i + 1) + 3 * lbTau ε i ≤ b 1 ∧
        b 1 < (j : ℝ) * lbH ε (i + 1) + 3 * lbTau ε i + lbT ε i * lbH ε i ∧
        ¬ ∃ e ∈ lbEdgeLevel H ε i, b ∈ e) :
    lbT ε i ^ 2 / 576 ≤ ((ehatSet H ε i j).card : ℝ) := by
  classical
  have hdisj := disjoint_of_isUnitSquareOppositeSides (lbBasic_oppositeSides ε)
  have hH_pos : 0 < lbH ε i := lbH_pos hε0 hi
  have ht2 : 2 ≤ lbT ε i := lbT_ge_two hε0 hi
  have hd_pos : 0 < 2 * lbH ε i := by positivity
  let Rstar := (greedySep (2 * lbH ε i) Rfree.toList).toFinset
  let Bstar := (greedySep (2 * lbH ε i) Bfree.toList).toFinset
  have hRs := greedySep_finset_props hd_pos hR_sub (card_lbBasicRed_Icc_le ε)
  have hBs := greedySep_finset_props hd_pos hB_sub (card_lbBasicBlue_Icc_le ε)
  have hRs_sub : Rstar ⊆ Rfree := hRs.1
  have hRs_sep : ∀ x ∈ Rstar, ∀ y ∈ Rstar, x ≠ y → 2 * lbH ε i ≤ |x 1 - y 1| := hRs.2.1
  have hRs_card : (Rfree.card : ℝ) ≤
    (Rstar.card : ℝ) * ((lbCount ε : ℝ) * (2 * (2 * lbH ε i)) + 1) := hRs.2.2
  have hBs_sub : Bstar ⊆ Bfree := hBs.1
  have hBs_sep : ∀ x ∈ Bstar, ∀ y ∈ Bstar, x ≠ y → 2 * lbH ε i ≤ |x 1 - y 1| := hBs.2.1
  have hBs_card : (Bfree.card : ℝ) ≤
    (Bstar.card : ℝ) * ((lbCount ε : ℝ) * (2 * (2 * lbH ε i)) + 1) := hBs.2.2
  have hex : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      p ∈ Rstar ×ˢ Bstar → ∃ b' ∈ lbBasicBlue ε, ∃ r' ∈ lbBasicRed ε,
        s(b', r') ∈ ehatSet H ε i j ∧ |b' 1 - p.1 1| < lbH ε i ∧ |r' 1 - p.2 1| < lbH ε i := by
    intro ⟨r, b⟩ hp; rw [Finset.mem_product] at hp
    have hrr := hR_free r (hRs_sub hp.1); have hbb := hB_free b (hBs_sub hp.2)
    exact case2_intermediate_edge hε0 hε1 hi hi_max hsp (hR_sub (hRs_sub hp.1))
      (hB_sub (hBs_sub hp.2)) ⟨hrr.1, hrr.2.1⟩ ⟨hbb.1, hbb.2.1⟩ hrr.2.2 hbb.2.2
  let ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      Sym2 (EuclideanSpace ℝ (Fin 2)) := fun p =>
    if hp : p ∈ Rstar ×ˢ Bstar then
      s(Classical.choose (hex p hp), Classical.choose (Classical.choose_spec (hex p hp)).2)
    else s(p.1, p.2)
  have hmaps : ∀ p ∈ Rstar ×ˢ Bstar, ψ p ∈ ehatSet H ε i j := fun p hp => by
    dsimp only [ψ]; split_ifs
    exact (Classical.choose_spec (Classical.choose_spec (hex p hp)).2).2.1
  have hinj : Set.InjOn ψ ((Rstar ×ˢ Bstar : Finset _) : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe] at hp₁ hp₂
    dsimp only [ψ] at heq
    split_ifs at heq
    have hb₁_s := Classical.choose_spec (hex p₁ hp₁)
    have hr₁_s := Classical.choose_spec hb₁_s.2
    have hb₂_s := Classical.choose_spec (hex p₂ hp₂)
    have hr₂_s := Classical.choose_spec hb₂_s.2
    have h_eq : Classical.choose (hex p₁ hp₁) = Classical.choose (hex p₂ hp₂) ∧
        Classical.choose hb₁_s.2 = Classical.choose hb₂_s.2 := by
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, _⟩
      · exact ⟨ha, hb⟩
      · exact absurd (ha ▸ hb₁_s.1) (Finset.disjoint_left.mp hdisj hr₂_s.1)
    have hr12 : |p₁.1 1 - p₂.1 1| < 2 * lbH ε i := by
      have h1 : |p₁.1 1 - (Classical.choose (hex p₁ hp₁)) 1| < lbH ε i := by
        rw [abs_sub_comm]; exact hr₁_s.2.2.1
      have h2 : |(Classical.choose (hex p₁ hp₁)) 1 - p₂.1 1| < lbH ε i := by
        rw [h_eq.1]; exact hr₂_s.2.2.1
      linarith [abs_sub_le (p₁.1 1) ((Classical.choose (hex p₁ hp₁)) 1) (p₂.1 1)]
    have hb12 : |p₁.2 1 - p₂.2 1| < 2 * lbH ε i := by
      have h1 : |p₁.2 1 - (Classical.choose hb₁_s.2) 1| < lbH ε i := by
        rw [abs_sub_comm]; exact hr₁_s.2.2.2
      have h2 : |(Classical.choose hb₁_s.2) 1 - p₂.2 1| < lbH ε i := by
        rw [h_eq.2]; exact hr₂_s.2.2.2
      linarith [abs_sub_le (p₁.2 1) ((Classical.choose hb₁_s.2) 1) (p₂.2 1)]
    rw [Finset.mem_product] at hp₁ hp₂
    exact Prod.ext
      (by by_contra hne; linarith [hRs_sep p₁.1 hp₁.1 p₂.1 hp₂.1 hne])
      (by by_contra hne; linarith [hBs_sep p₁.2 hp₁.2 p₂.2 hp₂.2 hne])
  have hmul_real : (Rstar.card : ℝ) * (Bstar.card : ℝ) ≤ ((ehatSet H ε i j).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_product Rstar Bstar).symm.le
      (Finset.card_le_card_of_injOn ψ hmaps hinj)
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hcount_mul : (lbCount ε : ℝ) * (2 * (2 * lbH ε i)) + 1 ≤ 3 * lbT ε i := by
    have hprod : (1 / (3 * Real.sqrt ε)) * (2 * (2 * lbH ε i)) = 2 * lbT ε i := by
      rw [lbT_def]; field_simp
    have hmul := mul_le_mul_of_nonneg_right (lbCount_le_inv ε)
      (by positivity : 0 ≤ 2 * (2 * lbH ε i))
    linarith
  have hR_24 : lbT ε i ^ 2 / 8 ≤ (Rstar.card : ℝ) * (3 * lbT ε i) :=
    le_trans hR_card_lb (le_trans hRs_card
      (mul_le_mul_of_nonneg_left hcount_mul (Nat.cast_nonneg _)))
  have hB_24 : lbT ε i ^ 2 / 8 ≤ (Bstar.card : ℝ) * (3 * lbT ε i) :=
    le_trans hB_card_lb (le_trans hBs_card
      (mul_le_mul_of_nonneg_left hcount_mul (Nat.cast_nonneg _)))
  have ht_pos : 0 < lbT ε i := by linarith
  have hR_ge : lbT ε i / 24 ≤ (Rstar.card : ℝ) := by
    have : lbT ε i / 24 * (3 * lbT ε i) ≤ (Rstar.card : ℝ) * (3 * lbT ε i) := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hB_ge : lbT ε i / 24 ≤ (Bstar.card : ℝ) := by
    have : lbT ε i / 24 * (3 * lbT ε i) ≤ (Bstar.card : ℝ) * (3 * lbT ε i) := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hprod_ge : lbT ε i ^ 2 / 576 ≤ (Rstar.card : ℝ) * (Bstar.card : ℝ) := by
    calc lbT ε i ^ 2 / 576 = (lbT ε i / 24) * (lbT ε i / 24) := by ring
      _ ≤ (Rstar.card : ℝ) * (Bstar.card : ℝ) :=
          mul_le_mul hR_ge hB_ge (by positivity) (Nat.cast_nonneg _)
  linarith

private theorem card_ehat_j_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 9)
    {i j : ℕ} (hi : 1 ≤ i) (hi_max : i < lbMaxLevel ε)
    (hj : j < Nat.floor (1 / lbH ε (i + 1)))
    (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) [Fintype H.edgeSet]
    (hsp : IsEuclideanSpanner (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε)) H (3 + ε)) :
    lbT ε i ^ 2 / 576 ≤ ((ehatSet H ε i j).card : ℝ) := by
  classical
  have hdisj := disjoint_of_isUnitSquareOppositeSides (lbBasic_oppositeSides ε)
  have hH_pos : 0 < lbH ε i := lbH_pos hε0 hi
  have hh1_pos : 0 < lbH ε (i + 1) := lbH_pos hε0 (by omega)
  have ht2 : 2 ≤ lbT ε i := lbT_ge_two hε0 hi
  have htau_def := lbTau_def ε i
  have hh1_eq : lbH ε (i + 1) = 7 * lbTau ε i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact lbH_succ_succ_tau ε k
  have htau_pos : 0 < lbTau ε i := by rw [htau_def]; positivity
  have hj1_le : ((j : ℝ) + 1) * lbH ε (i + 1) ≤ 1 := by
    have hj_real : ((j : ℝ) + 1) ≤ (Nat.floor (1 / lbH ε (i + 1)) : ℝ) := by
      exact_mod_cast (hj : j + 1 ≤ Nat.floor (1 / lbH ε (i + 1)))
    exact (le_div_iff₀ hh1_pos).mp (le_trans hj_real (Nat.floor_le (by positivity)))
  let aL : ℝ := (j : ℝ) * lbH ε (i + 1) + 3 * lbTau ε i
  let bL : ℝ := aL + lbT ε i * lbH ε i
  let aU : ℝ := aL + (lbT ε i + 4) * lbH ε i
  let bU : ℝ := aU + lbT ε i * lbH ε i
  have haL0 : 0 ≤ aL := by dsimp [aL]; positivity
  have haU0 : 0 ≤ aU := by dsimp [aU, aL]; positivity
  have hbU_eq : bU = (j : ℝ) * lbH ε (i + 1) + 4 * lbTau ε i := by
    dsimp [bU, aU, aL]; rw [htau_def]; ring
  have hbL_le : bL ≤ 1 := by
    have : bL ≤ (j : ℝ) * lbH ε (i + 1) + 4 * lbTau ε i := by
      dsimp [aL, bL]; rw [htau_def]; nlinarith
    linarith
  have hbU_le : bU ≤ 1 := by linarith
  let Rj := (lbBasicRed ε).filter fun r => aU ≤ r 1 ∧ r 1 < bU
  let Bj := (lbBasicBlue ε).filter fun b => aL ≤ b 1 ∧ b 1 < bL
  have hRj_ge := strip_card_ge hε0 hi hi_max aU bU (by dsimp [bU]; ring)
    (card_lbBasicRed_Ico_ge ε haU0 (by dsimp [bU]; nlinarith) hbU_le)
  have hBj_ge := strip_card_ge hε0 hi hi_max aL bL (by dsimp [bL]; ring)
    (card_lbBasicBlue_Ico_ge ε haL0 (by dsimp [bL]; nlinarith) hbL_le)
  let Rinc := Rj.filter fun r => ∃ e ∈ lbEdgeLevel H ε i, r ∈ e
  let Rfree := Rj.filter fun r => ¬ ∃ e ∈ lbEdgeLevel H ε i, r ∈ e
  let Binc := Bj.filter fun b => ∃ e ∈ lbEdgeLevel H ε i, b ∈ e
  let Bfree := Bj.filter fun b => ¬ ∃ e ∈ lbEdgeLevel H ε i, b ∈ e
  have hR_split : Rj.card = Rinc.card + Rfree.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx => by by_cases h : ∃ e ∈ lbEdgeLevel H ε i, x ∈ e <;> simp [hx, h],
      fun h => h.elim And.left And.left⟩
  have hB_split : Bj.card = Binc.card + Bfree.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx => by by_cases h : ∃ e ∈ lbEdgeLevel H ε i, x ∈ e <;> simp [hx, h],
      fun h => h.elim And.left And.left⟩
  have hE_H : ehatSet H ε i j ⊆ H.edgeFinset := fun _ he =>
    (mem_lbEdgeLevel_iff.mp (mem_ehatSet_iff.mp he).1).1
  have hRinc_le : Rinc.card ≤ (ehatSet H ε i j).card := by
    refine card_inc_le_of_side hdisj hsp.1 (fun r hr =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1) hE_H fun r hr => ?_
    obtain ⟨hrRj, e, he_lvl, hre⟩ := Finset.mem_filter.mp hr
    obtain ⟨_, hr1, hr2⟩ := Finset.mem_filter.mp hrRj
    exact ⟨e, mem_ehatSet_iff.mpr ⟨he_lvl, r, hre,
      by dsimp [aU, aL] at hr1; linarith, by linarith⟩, hre⟩
  have hBinc_le : Binc.card ≤ (ehatSet H ε i j).card := by
    refine card_inc_le_of_side hdisj.symm (by rw [bipartitePointGraph_symm]; exact hsp.1)
      (fun b hb => (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1) hE_H fun b hb => ?_
    obtain ⟨hbBj, e, he_lvl, hbe⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hbBj
    exact ⟨e, mem_ehatSet_iff.mpr ⟨he_lvl, b, hbe,
      by dsimp [aL] at hb1; linarith, by linarith⟩, hbe⟩
  by_cases hcase1 : Rj.card ≤ 2 * Rinc.card ∨ Bj.card ≤ 2 * Binc.card
  · rcases hcase1 with hR1 | hB1
    · have h1 : (Rj.card : ℝ) ≤ 2 * (Rinc.card : ℝ) := by exact_mod_cast hR1
      have h2 : (Rinc.card : ℝ) ≤ ((ehatSet H ε i j).card : ℝ) := by exact_mod_cast hRinc_le
      nlinarith [hRj_ge.2]
    · have h1 : (Bj.card : ℝ) ≤ 2 * (Binc.card : ℝ) := by exact_mod_cast hB1
      have h2 : (Binc.card : ℝ) ≤ ((ehatSet H ε i j).card : ℝ) := by exact_mod_cast hBinc_le
      nlinarith [hBj_ge.2]
  · push Not at hcase1
    have hRf_ge : (Rj.card : ℝ) ≤ 2 * (Rfree.card : ℝ) := by
      exact_mod_cast (by omega : Rj.card ≤ 2 * Rfree.card)
    have hBf_ge : (Bj.card : ℝ) ≤ 2 * (Bfree.card : ℝ) := by
      exact_mod_cast (by omega : Bj.card ≤ 2 * Bfree.card)
    exact case2_card_ehat_ge hε0 hε1 hi hi_max hsp (Rfree := Rfree) (Bfree := Bfree)
      (fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
      (fun b hb => (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
      (by linarith [hRj_ge.2])
      (by linarith [hBj_ge.2])
      (fun r hr => by
        obtain ⟨hrRj, hfree⟩ := Finset.mem_filter.mp hr
        obtain ⟨_, hr1, hr2⟩ := Finset.mem_filter.mp hrRj
        exact ⟨hr1, by linarith, hfree⟩)
      (fun b hb => by
        obtain ⟨hbBj, hfree⟩ := Finset.mem_filter.mp hb
        obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hbBj
        exact ⟨hb1, hb2, hfree⟩)

/-- Per-level lower bound (`lem:Ei`): each intermediate slope level `1 ≤ i < lbMaxLevel ε`
contains at least `c * lbCount ε` edges for an absolute constant `c > 0`. -/
theorem card_lbEdgeLevel_ge :
    ∃ c > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 9 → ∀ {i : ℕ}, 1 ≤ i → i < lbMaxLevel ε →
      ∀ (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) [Fintype H.edgeSet],
        IsEuclideanSpanner (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε)) H (3 + ε) →
          c * (lbCount ε : ℝ) ≤ ((lbEdgeLevel H ε i).card : ℝ) := by
  refine ⟨1 / 21504, by norm_num, fun {ε} hε0 hε1 {i} hi hi_max H _ hsp => ?_⟩
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hH_pos : 0 < lbH ε i := lbH_pos hε0 hi
  have hh1_pos : 0 < lbH ε (i + 1) := lbH_pos hε0 (by omega)
  have hh1_le : lbH ε (i + 1) ≤ 1 / 3 := lbH_le_one_third hε0 (by omega)
  have ht2 : 2 ≤ lbT ε i := lbT_ge_two hε0 hi
  let J := Nat.floor (1 / lbH ε (i + 1))
  have hJ_ge3 : 3 ≤ J := Nat.le_floor (by push_cast; exact (le_div_iff₀ hh1_pos).mpr (by linarith))
  have hJ_real : (3 : ℝ) / 4 * (1 / lbH ε (i + 1)) ≤ (J : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / lbH ε (i + 1))
    have hJ3 : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge3
    linarith
  have hh1_ub : lbH ε (i + 1) ≤ 28 * lbT ε i * lbH ε i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [show k + 1 + 1 = k + 2 by rfl, lbH_succ_succ]; nlinarith
  have hratio : 1 / 14 * (lbCount ε : ℝ) ≤ lbT ε i ^ 2 / lbH ε (i + 1) := by
    have hm_le := lbCount_le_inv ε
    have hinv_eq : lbT ε i / (28 * lbH ε i) = 1 / 14 * (1 / (3 * Real.sqrt ε)) := by
      rw [lbT_def]; field_simp; ring
    have hdiv_le : lbT ε i / (28 * lbH ε i) ≤ lbT ε i ^ 2 / lbH ε (i + 1) := by
      rw [div_le_div_iff₀ (by positivity) hh1_pos]
      calc lbT ε i * lbH ε (i + 1)
          ≤ lbT ε i * (28 * lbT ε i * lbH ε i) := mul_le_mul_of_nonneg_left hh1_ub (by linarith)
        _ = lbT ε i ^ 2 * (28 * lbH ε i) := by ring
    linarith
  have hsum_ge : (J : ℝ) * (lbT ε i ^ 2 / 576) ≤
      ∑ j ∈ Finset.range J, ((ehatSet H ε i j).card : ℝ) := by
    conv_lhs => rw [← nsmul_eq_mul, ← Finset.card_range J, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj =>
      card_ehat_j_ge hε0 hε1 hi hi_max (Finset.mem_range.mp hj) H hsp
  have hsum_le : (∑ j ∈ Finset.range J, ((ehatSet H ε i j).card : ℝ)) ≤
      2 * ((lbEdgeLevel H ε i).card : ℝ) := by exact_mod_cast sum_ehat_card_le H hε0 i J
  have h1 : 3 / 4 * (lbT ε i ^ 2 / lbH ε (i + 1)) ≤ (J : ℝ) * lbT ε i ^ 2 := by
    have := mul_le_mul_of_nonneg_right hJ_real (sq_nonneg (lbT ε i))
    linarith [show 3 / 4 * (1 / lbH ε (i + 1)) * lbT ε i ^ 2 =
      3 / 4 * (lbT ε i ^ 2 / lbH ε (i + 1)) by ring]
  have h2 : 3 / 4 * (1 / 14 * (lbCount ε : ℝ)) ≤ (J : ℝ) * lbT ε i ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hratio (by norm_num)) h1
  linarith

end LevelEiLowerBound

section LowerBoundTheorems

private theorem exp_one_lt_nine : Real.exp 1 < 9 := by
  have hhalf : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hp := Real.exp_pos (1 / 2)
    have h1 := (mul_le_mul_iff_right₀ hp).mpr hhalf
    rw [mul_inv_cancel₀ hp.ne'] at h1; linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

private theorem log_log_one_div_pos {x : ℝ} (hx0 : 0 < x) (hx9 : x ≤ 1 / 9) :
    0 < Real.log (Real.log (1 / x)) := by
  have hx_inv : Real.exp 1 < 1 / x := by
    have : 9 ≤ 1 / x := (le_div_iff₀ hx0).mpr (by linarith)
    linarith [exp_one_lt_nine]
  have hlog1 : 1 < Real.log (1 / x) := by
    nth_rw 1 [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx_inv
  exact Real.log_pos hlog1

/-- Basic lower bound (`cor:basic`): for `0 < ε < 1 / 9`, every bichromatic `(3 + ε)`-spanner of
`(lbBasicRed ε, lbBasicBlue ε)` has `Ω(log log (1 / ε) · |R ∪ B|)` edges. -/
theorem planar_lb_basic :
    ∃ c > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 9 →
      ∀ (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) [Fintype H.edgeSet],
        IsEuclideanSpanner (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε)) H (3 + ε) →
          c * Real.log (Real.log (1 / ε)) * ((lbBasicRed ε ∪ lbBasicBlue ε).card : ℝ) ≤
            (H.edgeFinset.card : ℝ) := by
  obtain ⟨c₁, hc₁, ε₀, hε₀_pos, homega⟩ := lbMaxLevel_omega
  obtain ⟨c₂, hc₂, hEi⟩ := card_lbEdgeLevel_ge
  let ε₁ : ℝ := min ε₀ (1 / 9)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (by norm_num)
  let M : ℝ := Real.log (Real.log (1 / ε₁))
  have hM_pos : 0 < M := log_log_one_div_pos hε₁_pos (min_le_right _ _)
  let c₃ : ℝ := min 1 c₂
  have hc₃_pos : 0 < c₃ := lt_min one_pos hc₂
  let c : ℝ := min (c₃ * c₁ / 2) (1 / (2 * M))
  refine ⟨c, by positivity, fun {ε} hε0 hε1 H _ hsp => ?_⟩
  have hunion : ((lbBasicRed ε ∪ lbBasicBlue ε).card : ℝ) = 2 * (lbCount ε : ℝ) := by
    exact_mod_cast card_lbBasic_union ε
  have hll_pos : 0 < Real.log (Real.log (1 / ε)) := log_log_one_div_pos hε0 hε1.le
  rw [hunion]
  by_cases hlt : ε < ε₁
  · have hm_lb := homega hε0 (lt_of_lt_of_le hlt (min_le_left _ _))
    have hm_pos : 1 ≤ lbMaxLevel ε := by
      by_contra h0; have hm0 : lbMaxLevel ε = 0 := by omega
      rw [hm0, Nat.cast_zero] at hm_lb; linarith [mul_pos hc₁ hll_pos]
    have hlevel_sum : (lbMaxLevel ε : ℝ) * (c₃ * (lbCount ε : ℝ)) ≤
        ∑ i ∈ Finset.range (lbMaxLevel ε), ((lbEdgeLevel H ε i).card : ℝ) := by
      conv_lhs => rw [← nsmul_eq_mul, ← Finset.card_range (lbMaxLevel ε), ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have h0 : (lbCount ε : ℝ) ≤ ((lbEdgeLevel H ε 0).card : ℝ) := by
          exact_mod_cast card_lbEdgeLevel_zero_ge hε0 hε1 H hsp
        have hle : c₃ * (lbCount ε : ℝ) ≤ (lbCount ε : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left _ _)
        linarith
      · have hi_ge := hEi hε0 hε1 hi_pos hi H hsp
        have hle : c₃ * (lbCount ε : ℝ) ≤ c₂ * (lbCount ε : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
        linarith
    have hsum_le : (∑ i ∈ Finset.range (lbMaxLevel ε), ((lbEdgeLevel H ε i).card : ℝ)) ≤
        (H.edgeFinset.card : ℝ) := by exact_mod_cast sum_card_lbEdgeLevel_le H ε
    have hmul_le : c * Real.log (Real.log (1 / ε)) * (2 * (lbCount ε : ℝ)) ≤
        (c₃ * c₁ / 2) * Real.log (Real.log (1 / ε)) * (2 * (lbCount ε : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hll_pos.le)
        (by positivity)
    have hprod_le : (c₃ * c₁ / 2) * Real.log (Real.log (1 / ε)) * (2 * (lbCount ε : ℝ)) ≤
        (lbMaxLevel ε : ℝ) * (c₃ * (lbCount ε : ℝ)) := by
      calc (c₃ * c₁ / 2) * Real.log (Real.log (1 / ε)) * (2 * (lbCount ε : ℝ))
          = (c₁ * Real.log (Real.log (1 / ε))) * (c₃ * (lbCount ε : ℝ)) := by ring
        _ ≤ (lbMaxLevel ε : ℝ) * (c₃ * (lbCount ε : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_lb (mul_nonneg hc₃_pos.le (Nat.cast_nonneg _))
    linarith
  · push Not at hlt
    have hlog1_pos : 0 < Real.log (1 / ε) := by
      rw [← Real.log_one]; exact Real.log_lt_log one_pos (by rw [one_lt_div hε0]; linarith)
    have hlog_le : Real.log (Real.log (1 / ε)) ≤ M := Real.log_le_log hlog1_pos
      (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hε₁_pos hlt))
    have hcnt_le : (lbCount ε : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
      exact_mod_cast le_trans (card_lbEdgeLevel_zero_ge hε0 hε1 H hsp)
        (Finset.card_le_card fun _ he => (mem_lbEdgeLevel_iff.mp he).1)
    have hc_bound : c * Real.log (Real.log (1 / ε)) * (2 * (lbCount ε : ℝ)) ≤
        (1 / (2 * M)) * M * (2 * (lbCount ε : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (min_le_right _ _) hlog_le hll_pos.le (by positivity)) (by positivity)
    have hsimpl : (1 / (2 * M)) * M * (2 * (lbCount ε : ℝ)) = (lbCount ε : ℝ) := by field_simp
    linarith

private noncomputable def shiftPt (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkR2 (12 * (k : ℝ)) 0 + p

private theorem shiftPt_apply_zero (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    shiftPt k p 0 = 12 * (k : ℝ) + p 0 := by simp [shiftPt]

private theorem dist_shiftPt (k : ℕ) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (shiftPt k p) (shiftPt k q) = dist p q :=
  dist_add_left _ _ _

private theorem dist_start_le_walkWeight {u v : EuclideanSpace ℝ (Fin 2)}
    {G : SimpleGraph (EuclideanSpace ℝ (Fin 2))} (p : G.Walk u v) :
    ∀ w ∈ p.support, dist u w ≤ walkWeight dist p := by
  induction p with
  | nil =>
    intro w hw; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    rw [hw, dist_self]; simp
  | @cons u m v hadj q ih =>
    intro w hw; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw; rw [walkWeight_cons]
    rcases hw with rfl | hw'
    · rw [dist_self]
      exact add_nonneg dist_nonneg (walkWeight_nonneg _ (fun _ _ => dist_nonneg) q)
    · linarith [dist_triangle u m w, ih w hw']

private theorem abs_coord_zero_le_dist (x y : EuclideanSpace ℝ (Fin 2)) :
    |x 0 - y 0| ≤ dist x y := by
  have h : |x 0 - y 0| = Real.sqrt ((x 0 - y 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.dist_eq, sq_abs]
  linarith [sq_nonneg (x 1 - y 1)]

private def pullbackShiftWalk {H K : SimpleGraph (EuclideanSpace ℝ (Fin 2))}
    (t : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hK : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
      x ∈ S → y ∈ S → H.Adj (t + x) (t + y) → K.Adj x y) :
    ∀ {a b : EuclideanSpace ℝ (Fin 2)} (p : H.Walk a b),
      (∀ w ∈ p.support, w - t ∈ S) → K.Walk (a - t) (b - t)
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    have ha : _ ∈ S := hp _ (SimpleGraph.Walk.start_mem_support _)
    have hm : _ ∈ S := hp _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q))
    have hadj' : H.Adj (t + (_ - t)) (t + (_ - t)) := by simpa [add_sub_cancel] using hadj
    .cons (hK ha hm hadj') (pullbackShiftWalk t S hK q fun w hw => hp w (List.mem_cons_of_mem _ hw))

private theorem walkWeight_pullbackShiftWalk {H K : SimpleGraph (EuclideanSpace ℝ (Fin 2))}
    (t : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hK : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
      x ∈ S → y ∈ S → H.Adj (t + x) (t + y) → K.Adj x y)
    {a b : EuclideanSpace ℝ (Fin 2)} (p : H.Walk a b)
    (hp : ∀ w ∈ p.support, w - t ∈ S) :
    walkWeight dist (pullbackShiftWalk t S hK p hp) = walkWeight dist p := by
  induction p with
  | nil => simp [pullbackShiftWalk]
  | cons hadj q ih => simp only [pullbackShiftWalk, walkWeight_cons, dist_sub_right]; rw [ih]

private theorem walkWeight_copy {V : Type*} (d : V → V → ℝ) {G : SimpleGraph V} {a b a' b' : V}
    (p : G.Walk a b) (ha : a = a') (hb : b = b') :
    walkWeight d (p.copy ha hb) = walkWeight d p := by subst ha hb; rfl

private def blockSubgraph (H : SimpleGraph (EuclideanSpace ℝ (Fin 2)))
    (S₀ : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    SimpleGraph (EuclideanSpace ℝ (Fin 2)) where
  Adj u v := u ∈ S₀ ∧ v ∈ S₀ ∧ H.Adj (shiftPt k u) (shiftPt k v)
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => H.ne_of_adj h.2.2 rfl⟩

private theorem walk_mem_union_of_le {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {H : SimpleGraph (EuclideanSpace ℝ (Fin 2))} (hH : H ≤ bipartitePointGraph R B)
    {a b : EuclideanSpace ℝ (Fin 2)} (p : H.Walk a b) (ha : a ∈ R ∪ B) :
    ∀ w ∈ p.support, w ∈ R ∪ B := by
  induction p with
  | nil => intro w hw; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
           exact hw ▸ ha
  | @cons u m v hadj q ih =>
    intro w hw; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwm
    · exact ha
    · have hm : m ∈ R ∪ B := by
        rcases ((bipartitePointGraph_adj R B u m).mp (hH hadj)).2 with ⟨_, hm⟩ | ⟨_, hm⟩
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ hm
      exact ih hm w hwm

private theorem shiftPt_image_disjoint {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {x₀ : ℝ} (hx₀ : ∀ z ∈ U, z 0 = x₀) (m : ℕ) :
    (Finset.range m : Set ℕ).PairwiseDisjoint (fun k => U.image (shiftPt k)) := by
  intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q hq₁ hq₂
  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hq₁
  obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp hq₂
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) heq
  rw [shiftPt_apply_zero, shiftPt_apply_zero, hx₀ z₁ hz₁, hx₀ z₂ hz₂] at h0
  exact hne (Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ)))

/-- General planar `(3 + ε)`-spanner lower bound (`thm:LB`): for `0 < ε < 1 / 9` and
`n ≥ C₀ √(1 / ε)`, there exists an `n`-point bichromatic configuration in `ℝ²` such that every
bichromatic `(3 + ε)`-spanner has at least `c · log log (1 / ε) · n` edges. -/
theorem exists_planar_bichromatic_three_add_eps_spanner_lower_bound :
    ∃ c > 0, ∃ C₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 9 → ∀ {n : ℕ},
      C₀ * Real.sqrt (1 / ε) ≤ (n : ℝ) →
      ∃ R B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint R B ∧ (R ∪ B).card = n ∧
        ∀ (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) [Fintype H.edgeSet],
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 + ε) →
            c * Real.log (Real.log (1 / ε)) * (n : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
  classical
  obtain ⟨c₁, hc₁, hbasic⟩ := planar_lb_basic
  refine ⟨c₁ / 2, by linarith, 2, by norm_num, fun {ε} hε0 hε1 {n} hn => ?_⟩
  let n₀ := 2 * lbCount ε
  have hn₀_pos : 0 < n₀ := by dsimp [n₀]; have := lbCount_pos hε0 hε1; omega
  have hn₀_le_n : n₀ ≤ n := by
    have hcnt := lbCount_le_inv ε
    have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hsqrt_inv : 1 / Real.sqrt ε = Real.sqrt (1 / ε) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hle : (n₀ : ℝ) ≤ 2 * (1 / (3 * Real.sqrt ε)) := by dsimp [n₀]; push_cast; linarith
    have hle2 : 2 * (1 / (3 * Real.sqrt ε)) = 2 / 3 * Real.sqrt (1 / ε) := by rw [← hsqrt_inv]; ring
    exact_mod_cast (by linarith [Real.sqrt_nonneg (1 / ε)] : (n₀ : ℝ) ≤ (n : ℝ))
  let m := n / n₀
  have hm_pos : 1 ≤ m := Nat.div_pos hn₀_le_n hn₀_pos
  have hn_le_2mn : n ≤ 2 * (m * n₀) := by
    have hdiv := Nat.div_add_mod n n₀; have hmod := Nat.mod_lt n hn₀_pos
    change n₀ * m + n % n₀ = n at hdiv; nlinarith
  let Rmain := (Finset.range m).biUnion fun k => (lbBasicRed ε).image (shiftPt k)
  let Rrem := (Finset.range (n % n₀)).image fun t : ℕ => mkR2 (12 * (m : ℝ)) (t : ℝ)
  let R := Rmain ∪ Rrem
  let B := (Finset.range m).biUnion fun k => (lbBasicBlue ε).image (shiftPt k)
  have hRB := lbBasic_oppositeSides ε
  have hR_x : ∀ r ∈ R, ∃ k : ℕ, r 0 = 12 * (k : ℝ) := fun r hr => by
    rcases Finset.mem_union.mp hr with hr_main | hr_rem
    · obtain ⟨k, _, hrk⟩ := Finset.mem_biUnion.mp hr_main
      obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hrk
      exact ⟨k, by rw [shiftPt_apply_zero, (hRB.1 r₀ hr₀).1, add_zero]⟩
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr_rem; exact ⟨m, mkR2_apply_zero _ _⟩
  have hB_x : ∀ b ∈ B, ∃ k < m, b 0 = 12 * (k : ℝ) + 1 := fun b hb => by
    obtain ⟨k, hk, hbk⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hbk
    exact ⟨k, Finset.mem_range.mp hk, by rw [shiftPt_apply_zero, (hRB.2 b₀ hb₀).1]⟩
  have hdisj : Disjoint R B := by
    rw [Finset.disjoint_left]; intro q hqR hqB
    obtain ⟨k₁, hk₁⟩ := hR_x q hqR; obtain ⟨k₂, _, hk₂⟩ := hB_x q hqB
    have hnat : 12 * k₁ = 12 * k₂ + 1 :=
      Nat.cast_injective (by push_cast; linarith : ((12 * k₁ : ℕ) : ℝ) = ((12 * k₂ + 1 : ℕ) : ℝ))
    omega
  have hshift_inj : ∀ k : ℕ, Function.Injective (shiftPt k) := fun k => add_right_injective _
  have hR_disj_rem : Disjoint Rmain Rrem := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    obtain ⟨k, hk, hqk⟩ := Finset.mem_biUnion.mp hq1
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hqk
    obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hq2
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) heq
    rw [mkR2_apply_zero, shiftPt_apply_zero, (hRB.1 r₀ hr₀).1, add_zero] at h0
    have hm_eq : m = k := Nat.cast_injective (by linarith : (m : ℝ) = (k : ℝ))
    have := Finset.mem_range.mp hk; omega
  have hRrem_inj : Function.Injective (fun t : ℕ => mkR2 (12 * (m : ℝ)) (t : ℝ)) :=
    fun t₁ t₂ h => by
      simpa [mkR2_apply_one] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  have hcard_union : (R ∪ B).card = n := by
    have hRm : Rmain.card = m * lbCount ε := by
      rw [Finset.card_biUnion (shiftPt_image_disjoint (fun r hr => (hRB.1 r hr).1) m)]
      simp [Finset.card_image_of_injective _ (hshift_inj _), card_lbBasicRed]
    have hRr : Rrem.card = n % n₀ := by
      rw [Finset.card_image_of_injective _ hRrem_inj, Finset.card_range]
    have hBc : B.card = m * lbCount ε := by
      rw [Finset.card_biUnion (shiftPt_image_disjoint (fun b hb => (hRB.2 b hb).1) m)]
      simp [Finset.card_image_of_injective _ (hshift_inj _), card_lbBasicBlue]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hR_disj_rem, hRm, hRr,
      hBc]
    rw [show m * lbCount ε + n % n₀ + m * lbCount ε = n₀ * m + n % n₀ by dsimp [n₀]; ring]
    exact Nat.div_add_mod n n₀
  refine ⟨R, B, hdisj, hcard_union, fun H _ hsp => ?_⟩
  let S₀ := lbBasicRed ε ∪ lbBasicBlue ε
  let Ek (k : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
    H.edgeFinset.filter fun e => ∀ v ∈ e, 12 * (k : ℝ) ≤ v 0 ∧ v 0 ≤ 12 * (k : ℝ) + 1
  have hEk_disj : (Finset.range m : Set ℕ).PairwiseDisjoint Ek := by
    intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro e he₁ he₂; rw [Finset.mem_filter] at he₁ he₂
    induction e with
    | h u v =>
      have hu₁ := he₁.2 u (Sym2.mem_mk_left u v); have hu₂ := he₂.2 u (Sym2.mem_mk_left u v)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith
  have hsum_Ek : ∑ k ∈ Finset.range m, (Ek k).card ≤ H.edgeFinset.card := by
    rw [← Finset.card_biUnion hEk_disj]
    exact Finset.card_le_card fun e he => by
      obtain ⟨k, _, hek⟩ := Finset.mem_biUnion.mp he; exact (Finset.mem_filter.mp hek).1
  have hblock_lb : ∀ k ∈ Finset.range m,
      c₁ * Real.log (Real.log (1 / ε)) * (n₀ : ℝ) ≤ ((Ek k).card : ℝ) := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    let Hk := blockSubgraph H S₀ k
    have hshift_mem : ∀ z, (z ∈ lbBasicRed ε → z ∈ S₀ ∧ shiftPt k z ∈ R) ∧
        (z ∈ lbBasicBlue ε → z ∈ S₀ ∧ shiftPt k z ∈ B) := fun z =>
      ⟨fun hz => ⟨Finset.mem_union_left _ hz, Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ hz⟩)⟩,
       fun hz => ⟨Finset.mem_union_right _ hz,
        Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ hz⟩⟩⟩
    have hle_k : Hk ≤ bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε) := by
      intro u v ⟨huS, hvS, hadj⟩
      have hadjRB := (bipartitePointGraph_adj R B _ _).mp (hsp.1 hadj)
      have hdisj0 := disjoint_of_isUnitSquareOppositeSides hRB
      have hmem_iff : ∀ z ∈ S₀, (shiftPt k z ∈ R ↔ z ∈ lbBasicRed ε) ∧
          (shiftPt k z ∈ B ↔ z ∈ lbBasicBlue ε) := fun z hz => by
        rcases Finset.mem_union.mp hz with hzR | hzB
        · have hR' := (hshift_mem z).1 hzR |>.2
          exact ⟨⟨fun _ => hzR, fun _ => hR'⟩,
            ⟨fun h => absurd h (Finset.disjoint_left.mp hdisj hR'),
             fun h => absurd h (Finset.disjoint_left.mp hdisj0 hzR)⟩⟩
        · have hB' := (hshift_mem z).2 hzB |>.2
          exact ⟨⟨fun h => absurd h (Finset.disjoint_right.mp hdisj hB'),
             fun h => absurd h (Finset.disjoint_right.mp hdisj0 hzB)⟩,
            ⟨fun _ => hzB, fun _ => hB'⟩⟩
      rw [bipartitePointGraph_adj]; refine ⟨fun h => hadjRB.1 (by subst h; rfl), ?_⟩
      rcases hadjRB.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
      · exact Or.inl ⟨(hmem_iff u huS).1.mp huR, (hmem_iff v hvS).2.mp hvB⟩
      · exact Or.inr ⟨(hmem_iff u huS).2.mp huB, (hmem_iff v hvS).1.mp hvR⟩
    have hsp_k : IsEuclideanSpanner (bipartitePointGraph (lbBasicRed ε) (lbBasicBlue ε))
        Hk (3 + ε) := by
      refine ⟨hle_k, fun u v huv => ?_⟩
      have huv' := (bipartitePointGraph_adj _ _ u v).mp huv
      have huS : u ∈ S₀ ∧ shiftPt k u ∈ R ∪ B := by
        rcases huv'.2 with ⟨hu, _⟩ | ⟨hu, _⟩
        · exact ⟨(hshift_mem u).1 hu |>.1, Finset.mem_union_left _ ((hshift_mem u).1 hu |>.2)⟩
        · exact ⟨(hshift_mem u).2 hu |>.1, Finset.mem_union_right _ ((hshift_mem u).2 hu |>.2)⟩
      have huv_RB : (bipartitePointGraph R B).Adj (shiftPt k u) (shiftPt k v) := by
        rw [bipartitePointGraph_adj]; refine ⟨fun h => huv'.1 (hshift_inj k h), ?_⟩
        rcases huv'.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨(hshift_mem u).1 hu |>.2, (hshift_mem v).2 hv |>.2⟩
        · exact Or.inr ⟨(hshift_mem u).2 hu |>.2, (hshift_mem v).1 hv |>.2⟩
      obtain ⟨p, hp⟩ := hsp.2 huv_RB
      have hdist_le : dist u v ≤ Real.sqrt 2 := by
        rcases huv'.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact dist_le_sqrt_two_of_oppositeSides hRB hu hv
        · rw [dist_comm]; exact dist_le_sqrt_two_of_oppositeSides hRB hv hu
      have hwalk_lt5 : walkWeight dist p < 5 := by
        have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hlt5 : (3 + ε) * Real.sqrt 2 < 5 := by
          have h1 : (3 + ε) * Real.sqrt 2 < (5 / Real.sqrt 2) * Real.sqrt 2 :=
            mul_lt_mul_of_pos_right (by linarith [eps_lt_five_div_sqrt_two_sub_three hε1]) hsqrt2
          rwa [div_mul_cancel₀ 5 hsqrt2.ne'] at h1
        have h1 : (3 + ε) * dist (shiftPt k u) (shiftPt k v) ≤ (3 + ε) * Real.sqrt 2 := by
          rw [dist_shiftPt]; exact mul_le_mul_of_nonneg_left hdist_le (by linarith)
        linarith
      have hu0 : 0 ≤ u 0 ∧ u 0 ≤ 1 := by
        rcases huv'.2 with ⟨hu, _⟩ | ⟨hu, _⟩
        · rw [(hRB.1 u hu).1]; norm_num
        · rw [(hRB.2 u hu).1]; norm_num
      have hsupp : ∀ w ∈ p.support, w - mkR2 (12 * (k : ℝ)) 0 ∈ (S₀ : Set _) := fun w hw => by
        have hw_dx : |(shiftPt k u) 0 - w 0| < 5 := lt_of_le_of_lt (abs_coord_zero_le_dist _ _)
          (lt_of_le_of_lt (dist_start_le_walkWeight p w hw) hwalk_lt5)
        have hsep12 : ∀ k' : ℕ, k' ≠ k → ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ ≤ 1 →
            w 0 = 12 * (k' : ℝ) + c₀ → False := fun k' hkk' c₀ hc0 hc1 hw0 => by
          rw [shiftPt_apply_zero, hw0, abs_lt] at hw_dx
          rcases lt_or_gt_of_ne hkk' with hlt | hgt
          · have : (k' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            linarith [hu0.1, hu0.2]
          · have : (k : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast hgt
            linarith [hu0.1, hu0.2]
        have hw_case : ∃ z ∈ S₀, w = shiftPt k z := by
          rcases Finset.mem_union.mp (walk_mem_union_of_le hsp.1 p huS.2 w hw) with hwR | hwB
          · rcases Finset.mem_union.mp hwR with hw_main | hw_rem
            · obtain ⟨k', _, hwk'⟩ := Finset.mem_biUnion.mp hw_main
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwk'
              by_cases hkk' : k' = k
              · exact ⟨z, Finset.mem_union_left _ hz, by subst hkk'; rfl⟩
              · exact absurd (shiftPt_apply_zero k' z) (fun h0 =>
                  hsep12 k' hkk' (z 0) (by rw [(hRB.1 z hz).1])
                    (by rw [(hRB.1 z hz).1]; norm_num) h0)
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw_rem
              exfalso; rw [shiftPt_apply_zero, mkR2_apply_zero, abs_lt] at hw_dx
              have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk_lt
              linarith [hu0.1]
          · obtain ⟨k', _, hwk'⟩ := Finset.mem_biUnion.mp hwB
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwk'
            by_cases hkk' : k' = k
            · exact ⟨z, Finset.mem_union_right _ hz, by subst hkk'; rfl⟩
            · exact absurd (shiftPt_apply_zero k' z) (fun h0 =>
                hsep12 k' hkk' (z 0) (by rw [(hRB.2 z hz).1]; norm_num) (by rw [(hRB.2 z hz).1]) h0)
        obtain ⟨z, hz, rfl⟩ := hw_case; simpa [shiftPt] using hz
      let q := pullbackShiftWalk (K := Hk) (mkR2 (12 * (k : ℝ)) 0) (S₀ : Set _)
        (fun hx hy hadj => ⟨hx, hy, hadj⟩) p hsupp
      have hq_u : shiftPt k u - mkR2 (12 * (k : ℝ)) 0 = u := add_sub_cancel_left _ _
      have hq_v : shiftPt k v - mkR2 (12 * (k : ℝ)) 0 = v := add_sub_cancel_left _ _
      refine ⟨q.copy hq_u hq_v, ?_⟩
      rw [walkWeight_copy]
      exact (walkWeight_pullbackShiftWalk (K := Hk) (mkR2 (12 * (k : ℝ)) 0) (S₀ : Set _)
        (fun hx hy hadj => ⟨hx, hy, hadj⟩) p hsupp).trans_le (by simpa [dist_shiftPt] using hp)
    let hfin : Fintype Hk.edgeSet :=
      (((S₀ ×ˢ S₀).image fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        s(p.1, p.2)).finite_toSet.subset (by
        rintro ⟨u, v⟩ huv; rw [SimpleGraph.mem_edgeSet] at huv
        simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
          Finset.mem_coe, Prod.exists]; exact ⟨u, v, ⟨huv.1, huv.2.1⟩, rfl⟩)).fintype
    have hHk_card : ((@SimpleGraph.edgeFinset _ Hk hfin).card : ℝ) ≤ ((Ek k).card : ℝ) := by
      refine Nat.cast_le.mpr <| Finset.card_le_card_of_injOn (Sym2.map (shiftPt k))
        (fun e he => ?_) ((Sym2.map.injective (hshift_inj k)).injOn)
      rw [Finset.mem_coe, @SimpleGraph.mem_edgeFinset _ Hk e hfin] at he
      induction e with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        dsimp only [Ek]
        simp only [Sym2.map_mk, Finset.mem_coe, Finset.mem_filter,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        refine ⟨he.2.2, fun w hw => ?_⟩
        have hcoord : ∀ z ∈ S₀, 12 * (k : ℝ) ≤ (shiftPt k z) 0 ∧
            (shiftPt k z) 0 ≤ 12 * (k : ℝ) + 1 := fun z hz => by
          rw [shiftPt_apply_zero]
          rcases Finset.mem_union.mp hz with hzR | hzB
          · rw [(hRB.1 z hzR).1]; constructor <;> linarith
          · rw [(hRB.2 z hzB).1]; constructor <;> linarith
        rcases (by simpa using hw : w = shiftPt k u ∨ w = shiftPt k v) with rfl | rfl
        · exact hcoord u he.1
        · exact hcoord v he.2.1
    have hbasic_k := @hbasic ε hε0 hε1 Hk hfin hsp_k
    have hn₀_union : ((lbBasicRed ε ∪ lbBasicBlue ε).card : ℝ) = (n₀ : ℝ) := by
      exact_mod_cast card_lbBasic_union ε
    exact le_trans (hn₀_union ▸ hbasic_k) hHk_card
  have hsum_ge : c₁ * Real.log (Real.log (1 / ε)) * ((m : ℝ) * (n₀ : ℝ)) ≤
      (H.edgeFinset.card : ℝ) := by
    have hsum1 := Finset.sum_le_sum fun k hk => hblock_lb k hk
    have hsum2 : (∑ k ∈ Finset.range m, ((Ek k).card : ℝ)) ≤ (H.edgeFinset.card : ℝ) := by
      exact_mod_cast hsum_Ek
    have hconst : ∑ _ ∈ Finset.range m, c₁ * Real.log (Real.log (1 / ε)) * (n₀ : ℝ) =
        c₁ * Real.log (Real.log (1 / ε)) * ((m : ℝ) * (n₀ : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  have hll_pos : 0 < Real.log (Real.log (1 / ε)) := log_log_one_div_pos hε0 hε1.le
  have hn_real : (n : ℝ) ≤ 2 * ((m : ℝ) * (n₀ : ℝ)) := by exact_mod_cast hn_le_2mn
  have hfinal := mul_le_mul_of_nonneg_left hn_real
    (show 0 ≤ c₁ / 2 * Real.log (Real.log (1 / ε)) by positivity)
  linarith [show c₁ / 2 * Real.log (Real.log (1 / ε)) * (2 * ((m : ℝ) * (n₀ : ℝ))) =
      c₁ * Real.log (Real.log (1 / ε)) * ((m : ℝ) * (n₀ : ℝ)) by ring]

end LowerBoundTheorems

end Papers.arxiv_2607_10062

end
