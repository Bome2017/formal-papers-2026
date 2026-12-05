module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_15833.KruskalPolyTime
public import Papers.arxiv_2605_15833.MultiEpoch

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Exploration Bounds for $k$-Edge-Deficient and Always-Connected Temporal Graphs

This module formalizes combinatorial exploration bounds for $\Delta$-temporally connected
$k$-edge-deficient temporal graphs and their $O(n k \log k)$ specialization to always-connected
temporal graphs from Ivan Lahtin and Viktor Zamaraev, *"Exploration of $k$-edge-deficient temporal
graphs in linear time"* (`arXiv:2605.15833v1`), proved under standard Lean axioms.

## Main declarations

* `TemporalGraph.IsKEdgeDeficient.min_card_sub_one`, `TemporalGraph.IsKEdgeDeficient.min_card`,
  `canExploreInSteps_of_isKEdgeDeficient`, and `canExploreFrom_of_isKEdgeDeficient`.
* `halvingSteps`, `computableInPolyTime_halvingSteps`, `alwaysConnectedStepThreshold`,
  `alwaysConnectedAlgThreshold`, `computableInPolyTime_alwaysConnectedAlgThreshold`,
  `alwaysConnectedStepThreshold_isBigO`, `alwaysConnectedAlgThreshold_isBigO`, and
  `canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient`.
* `alternatingTriangleSnap`, `alternatingTriangleGraph`, and
  `exists_joint_nonvacuous_temporalGraph_witness`: genuine `Fin 3` joint non-vacuity witness.

## Source correspondence

* `main.tex`, Section 1.1 and Section 3:
  - `\label{th:k-def-exploration-alg}` (combinatorial part): `canExploreFrom_of_isKEdgeDeficient`,
    `canExploreInSteps_of_isKEdgeDeficient`, and `canExploreInSteps_of_isKEdgeDeficient_nat`.
  - `\label{cor:k-deficient-always-connected}` (combinatorial $O(n k \log k)$ and fixed-$k$ $O(n)$
    bounds): `alwaysConnectedStepThreshold_isBigO`, `alwaysConnectedAlgThreshold_isBigO`,
    `alwaysConnectedAlgThreshold_fixed_k_isBigO`, and
    `canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient`.
  - Joint non-vacuity for `\label{th:k-def-exploration}`, and
    `\label{cor:k-deficient-always-connected}`:
    `exists_joint_nonvacuous_temporalGraph_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing Asymptotics

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

/-! ### Edge-Deficiency Cap and Combinatorial Exploration Without a Known Tree -/

/-- Any `k`-edge-deficient temporal graph on `V` is `min k (Fintype.card V - 1)`-edge-deficient. -/
theorem TemporalGraph.IsKEdgeDeficient.min_card_sub_one {V : Type*} [Fintype V]
    {k : ℕ} {G : TemporalGraph V} (h : G.IsKEdgeDeficient k) :
    G.IsKEdgeDeficient (min k (Fintype.card V - 1)) := by
  classical
  rw [TemporalGraph.isKEdgeDeficient_iff] at h ⊢; rcases h with ⟨T₀, hT₀⟩
  let _ : Fintype T₀.toSimpleGraph.edgeSet := Fintype.ofFinite _
  have hcard := SimpleGraph.card_edgeFinset_spanningTree T₀
  refine ⟨T₀, fun t ↦ (isKEdgeDeficientSnapshot_iff _ _ _).mpr (le_min
    ((isKEdgeDeficientSnapshot_iff _ _ _).mp (hT₀ t)) ?_)⟩
  have hsub : T₀.toSimpleGraph.edgeSet \ (G.snapshot t).edgeSet ⊆
      (T₀.toSimpleGraph.edgeFinset : Set (Sym2 V)) := by rw [coe_edgeFinset]; exact Set.sdiff_subset
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle; omega

/-- Any `k`-edge-deficient temporal graph on `V` is `min k (Fintype.card V)`-edge-deficient. -/
theorem TemporalGraph.IsKEdgeDeficient.min_card {V : Type*} [Fintype V]
    {k : ℕ} {G : TemporalGraph V} (h : G.IsKEdgeDeficient k) :
    G.IsKEdgeDeficient (min k (Fintype.card V)) :=
  h.min_card_sub_one.mono (min_le_min_left k (Nat.sub_le (Fintype.card V) 1))

/-- Integer-threshold exploration guarantee for `Δ`-temporally connected `k`-edge-deficient
temporal graphs on `V`. -/
theorem canExploreInSteps_of_isKEdgeDeficient_nat {V : Type*} [Fintype V]
    {Δ k : ℕ} (hk : 0 < k) {G : TemporalGraph V}
    (hconn : G.IsDeltaTemporallyConnected Δ) (hdef : G.IsKEdgeDeficient k)
    (hL : 2 * (numEpochs (2 * k) * (Δ + (Fintype.card V - 1) / (2 * k))) ≤ G.lifetime) (v : V) :
    G.CanExploreInSteps v (2 * (numEpochs (2 * k) * (Δ + (Fintype.card V - 1) / (2 * k)))) := by
  let n := Fintype.card V; let q := numEpochs (2 * k) * (Δ + (n - 1) / (2 * k))
  have hq : 2 * q ≤ G.lifetime := hL
  by_cases hn : 2 ≤ Fintype.card V
  · obtain ⟨T, hcount⟩ := exists_spanningTree_prefix_two_mul_deficient hdef hq
    have h2k : 0 < 2 * k := by omega
    let t := roundaboutSteps (2 * (n - 1)) (2 * k); let ρ := numEpochs (2 * k)
    have hcount_part : ρ * (Δ + t) ≤
        (G.prefixGraph (2 * q) hq).kDeficientSnapshotCount (2 * k) T.toSimpleGraph := by
      simpa [ρ, t, roundaboutSteps_two_mul (n - 1) (2 * k), q] using hcount
    obtain ⟨tour⟩ := exists_dfsTour T.toSimpleGraph T.isTree hn v
    obtain ⟨E, hE_def⟩ := exists_multiEpochPartition_of_kDeficientSnapshotCount hcount_part
    obtain ⟨tup, htup_mem⟩ := coveringTuples_nonempty E tour h2k rfl (le_refl ρ) hE_def
    rcases (mem_coveringTuples_iff E tour tup).mp htup_mem with ⟨htup_all, htup_cov⟩
    exact (TemporalGraph.CanExploreFrom.of_prefixGraph hq
      (canExploreFrom_of_isIntervalCoveringTuple E tour (numEpochs_pos h2k)
        (hconn.prefixGraph (2 * q) hq) htup_all htup_cov v)).1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [TemporalGraph.canExploreInSteps_iff]
    exact ⟨v, TemporalGraph.TemporalWalk.nil G v, Nat.zero_le _,
      Set.ext fun x ↦ by simp [hsub.elim x v]⟩

private lemma two_mul_epoch_steps_le_two_mul_tauBound (n k Δ : ℕ) (hk : 0 < k) :
    ((2 * (numEpochs (2 * k) * (Δ + (n - 1) / (2 * k))) : ℕ) : ℝ) ≤
      2 * tauBound n (2 * k) Δ := by
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hdiv_le : (((n - 1) / (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) / ((2 * k : ℕ) : ℝ) := by
    rw [le_div_iff₀ h2k_pos]
    exact_mod_cast (Nat.div_mul_le_self (n - 1) (2 * k)).trans (Nat.sub_le n 1)
  rw [tauBound_def]; push_cast at hdiv_le ⊢
  calc 2 * ((numEpochs (2 * k) : ℝ) * ((Δ : ℝ) + (((n - 1) / (2 * k) : ℕ) : ℝ)))
      = (2 * (numEpochs (2 * k) : ℝ)) * ((Δ : ℝ) + (((n - 1) / (2 * k) : ℕ) : ℝ)) := by ring
    _ ≤ (2 * (numEpochs (2 * k) : ℝ)) * ((Δ : ℝ) + (n : ℝ) / (2 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * ((numEpochs (2 * k) : ℝ) * ((Δ : ℝ) + (n : ℝ) / (2 * (k : ℝ)))) := by ring

/-- Step-bounded exploration of any `Δ`-temporally connected `k`-edge-deficient temporal graph `G`
on `n = Fintype.card V` vertices (`k > 0`) with lifetime at least `2 * tauBound n (2 * k) Δ`. -/
theorem canExploreInSteps_of_isKEdgeDeficient {V : Type*} [Fintype V]
    {Δ k : ℕ} (hk : 0 < k) {G : TemporalGraph V}
    (hconn : G.IsDeltaTemporallyConnected Δ) (hdef : G.IsKEdgeDeficient k)
    (hL : 2 * tauBound (Fintype.card V) (2 * k) Δ ≤ (G.lifetime : ℝ)) (v : V) :
    G.CanExploreInSteps v (2 * (numEpochs (2 * k) * (Δ + (Fintype.card V - 1) / (2 * k)))) := by
  have hq : 2 * (numEpochs (2 * k) * (Δ + (Fintype.card V - 1) / (2 * k))) ≤ G.lifetime := by
    exact_mod_cast (two_mul_epoch_steps_le_two_mul_tauBound (Fintype.card V) k Δ hk).trans hL
  exact canExploreInSteps_of_isKEdgeDeficient_nat hk hconn hdef hq v

/-- Any `Δ`-temporally connected `k`-edge-deficient temporal graph `G` on `n = Fintype.card V`
vertices (`k > 0`) with lifetime at least `2 * tauBound n (2 * k) Δ` can be explored from `v`. -/
theorem canExploreFrom_of_isKEdgeDeficient {V : Type*} [Fintype V]
    {Δ k : ℕ} (hk : 0 < k) {G : TemporalGraph V}
    (hconn : G.IsDeltaTemporallyConnected Δ) (hdef : G.IsKEdgeDeficient k)
    (hL : 2 * tauBound (Fintype.card V) (2 * k) Δ ≤ (G.lifetime : ℝ)) (v : V) :
    G.CanExploreFrom v := by
  have hq : 2 * (numEpochs (2 * k) * (Δ + (Fintype.card V - 1) / (2 * k))) ≤ G.lifetime := by
    exact_mod_cast (two_mul_epoch_steps_le_two_mul_tauBound (Fintype.card V) k Δ hk).trans hL
  rw [TemporalGraph.canExploreFrom_def]
  exact TemporalGraph.canExploreInSteps_mono hq
    (canExploreInSteps_of_isKEdgeDeficient hk hconn hdef hL v)

/-! ### Polynomial-Time `halvingSteps` and Logarithmic / `IsBigO` Thresholds -/

/-- Number of repeated halving steps required to reduce `x : ℕ` to `0` (binary bit-length). -/
def halvingSteps (x : ℕ) : ℕ :=
  if 0 < x then halvingSteps (x / 2) + 1 else 0
termination_by x

theorem halvingSteps_def (x : ℕ) :
    halvingSteps x = if 0 < x then halvingSteps (x / 2) + 1 else 0 := by rw [halvingSteps]

@[simp] theorem halvingSteps_zero : halvingSteps 0 = 0 := by rw [halvingSteps_def]; simp

theorem halvingSteps_of_pos {x : ℕ} (hx : 0 < x) : halvingSteps x = halvingSteps (x / 2) + 1 := by
  rw [halvingSteps_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem halvingSteps_pos {x : ℕ} (hx : 0 < x) : 0 < halvingSteps x := by
  rw [halvingSteps_of_pos hx]; omega

/-- For every `x : ℕ`, `halvingSteps x ≤ x`. -/
theorem halvingSteps_le (x : ℕ) : halvingSteps x ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : 0 < x
    · have := ih (x / 2) (Nat.div_lt_self hx (by omega)); rw [halvingSteps_of_pos hx]; omega
    · rw [show x = 0 by omega]; simp

/-- Every `x : ℕ` satisfies `x < 2 ^ halvingSteps x`. -/
theorem lt_two_pow_halvingSteps (x : ℕ) : x < 2 ^ halvingSteps x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : 0 < x
    · have := ih (x / 2) (Nat.div_lt_self hx (by omega))
      rw [halvingSteps_of_pos hx, pow_succ]; omega
    · rw [show x = 0 by omega]; simp

/-- Every positive `x : ℕ` satisfies `2 ^ (halvingSteps x - 1) ≤ x`. -/
theorem two_pow_pred_halvingSteps_le {x : ℕ} (hx : 0 < x) : 2 ^ (halvingSteps x - 1) ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [halvingSteps_of_pos hx, Nat.add_sub_cancel]
    by_cases hdiv : 0 < x / 2
    · have hsub := ih (x / 2) (Nat.div_lt_self hx (by omega)) hdiv
      have hpow : 2 ^ halvingSteps (x / 2) = 2 * 2 ^ (halvingSteps (x / 2) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (halvingSteps_pos hdiv), pow_succ, mul_comm]
      omega
    · rw [show x / 2 = 0 by omega, halvingSteps_zero, pow_zero]; exact hx

private def halvingArrInit (x : ℕ) : List Bool :=
  natArrayWrite (List.replicate (2 * x) false) 2 x 0 x

private def halvingArrStep (st : (ℕ × ℕ) × List Bool) : List Bool :=
  let x := st.1.1; let curr := st.2
  let rem := natArrayRead curr x 0; let cnt := natArrayRead curr x 1
  if decide (0 < rem) then
    natArrayWrite (natArrayWrite curr 2 x 0 (rem / 2)) 2 x 1 (cnt + 1)
  else curr

private lemma halvingArr_length (x s : ℕ) :
    (iterUnary halvingArrStep halvingArrInit x s).length = 2 * x := by
  induction s with
  | zero => simp [halvingArrInit]
  | succ s ih => rw [iterUnary_succ]; dsimp only [halvingArrStep]; split_ifs <;> simp [ih]

private lemma halvingArr_inv (x s : ℕ) :
    natArrayRead (iterUnary halvingArrStep halvingArrInit x s) x 0 ≤ x - s ∧
      natArrayRead (iterUnary halvingArrStep halvingArrInit x s) x 1 ≤ x ∧
      halvingSteps (natArrayRead (iterUnary halvingArrStep halvingArrInit x s) x 0) +
        natArrayRead (iterUnary halvingArrStep halvingArrInit x s) x 1 = halvingSteps x := by
  induction s with
  | zero => simp [iterUnary_zero, halvingArrInit]
  | succ s ih =>
    rcases ih with ⟨hrem_le, hcnt_le, hsum⟩
    rw [iterUnary_succ]; dsimp only [halvingArrStep]
    set arr := iterUnary halvingArrStep halvingArrInit x s
    by_cases hpos : 0 < natArrayRead arr x 0
    · simp only [hpos, decide_true, ↓reduceIte]
      have hcnt_lt : natArrayRead arr x 1 < x := by
        have := halvingSteps_pos hpos; have := halvingSteps_le x; omega
      have hdiv_lt := Nat.div_lt_self hpos (by omega : 1 < 2)
      have hr0 : natArrayRead (natArrayWrite (natArrayWrite arr 2 x 0 (natArrayRead arr x 0 / 2))
          2 x 1 (natArrayRead arr x 1 + 1)) x 0 = natArrayRead arr x 0 / 2 := by
        rw [natArrayRead_natArrayWrite _ 2 x 1 _ 0 (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          natArrayRead_natArrayWrite _ 2 x 0 _ 0 (by omega)]; simp; omega
      have hr1 : natArrayRead (natArrayWrite (natArrayWrite arr 2 x 0 (natArrayRead arr x 0 / 2))
          2 x 1 (natArrayRead arr x 1 + 1)) x 1 = natArrayRead arr x 1 + 1 := by
        rw [natArrayRead_natArrayWrite _ 2 x 1 _ 1 (by omega)]; simp; omega
      rw [hr0, hr1]; have hstep := halvingSteps_of_pos hpos; exact ⟨by omega, by omega, by omega⟩
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, hcnt_le, hsum⟩

/-- `halvingSteps` is computable in polynomial time on unary encodings. -/
theorem computableInPolyTime_halvingSteps :
    ComputableInPolyTime unaryUnit unaryUnit halvingSteps := by
  have hid := computableInPolyTime_id unaryUnit
  have hc0 := computableInPolyTime_const unaryUnit unaryUnit 0
  have hc1 := computableInPolyTime_const unaryUnit unaryUnit 1
  have hc2 := computableInPolyTime_const unaryUnit unaryUnit 2
  have hrep := (((hc2.prodMk hid).comp computableInPolyTime_mul_unary).prodMk
    (computableInPolyTime_const unaryUnit encodeBool false)).comp
      computableInPolyTime_list_replicate
  have hinit : ComputableInPolyTime unaryUnit (id : List Bool → List Bool) halvingArrInit :=
    computableInPolyTime_natArrayWrite_of hrep hc2 hid hc0 hid
  let encS := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  have hxS : ComputableInPolyTime encS unaryUnit (fun st ↦ st.1.1) := pfst.comp pfst
  have hcurrS : ComputableInPolyTime encS (id : List Bool → List Bool) Prod.snd := psnd
  have hc0S := computableInPolyTime_const encS unaryUnit 0
  have hc1S := computableInPolyTime_const encS unaryUnit 1
  have hc2S := computableInPolyTime_const encS unaryUnit 2
  have hremS := computableInPolyTime_natArrayRead_of hcurrS hxS hc0S
  have hcntS := computableInPolyTime_natArrayRead_of hcurrS hxS hc1S
  have hw0 := computableInPolyTime_natArrayWrite_of hcurrS hc2S hxS hc0S
    ((hremS.prodMk hc2S).comp computableInPolyTime_div_unary)
  have hw1 := computableInPolyTime_natArrayWrite_of hw0 hc2S hxS hc1S
    (hcntS.comp computableInPolyTime_succ_unary)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) halvingArrStep :=
    ComputableInPolyTime.ite ((hc0S.prodMk hremS).comp computableInPolyTime_lt_unary) hw1 hcurrS
  have hiter := hid.iterate_unary hinit hstep (2 * Polynomial.X) fun x _ _ ↦ by
    rw [halvingArr_length]; simp [Polynomial.eval_mul, Polynomial.eval_X, length_unaryUnit]
  refine (computableInPolyTime_natArrayRead_of hiter hid hc1).of_eq fun x ↦ ?_
  obtain ⟨hrem0, _, hsum⟩ := halvingArr_inv x x
  rw [show natArrayRead (iterUnary halvingArrStep halvingArrInit x x) x 0 = 0 by omega,
    halvingSteps_zero, zero_add] at hsum; exact hsum

/-- Upper bound `numEpochs m ≤ 18 * m * halvingSteps (6 * m)` for all positive `m : ℕ`. -/
theorem numEpochs_le_mul_halvingSteps {m : ℕ} (hm : 0 < m) :
    numEpochs m ≤ 18 * m * halvingSteps (6 * m) := by
  rw [numEpochs_def, Nat.ceil_le]; let b := halvingSteps (6 * m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlt_pow : 6 * (m : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast Nat.le_of_lt (lt_two_pow_halvingSteps (6 * m))
  have hpow_le_exp : (2 : ℝ) ^ b ≤ Real.exp (b : ℝ) := by
    calc (2 : ℝ) ^ b ≤ (Real.exp 1) ^ b :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) b
      _ = Real.exp ((b : ℝ) * 1) := (Real.exp_nat_mul 1 b).symm
      _ = Real.exp (b : ℝ) := by ring_nf
  have hlog_le := (Real.log_le_iff_le_exp (by positivity)).mpr (hlt_pow.trans hpow_le_exp)
  have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 18 * (m : ℝ))
  push_cast; exact hmul

/-- For every `k ≥ 2`, `(halvingSteps (12 * k) : ℝ) ≤ 10 * Real.log (k : ℝ)`. -/
theorem halvingSteps_twelve_mul_le_log {k : ℕ} (hk : 2 ≤ k) :
    (halvingSteps (12 * k) : ℝ) ≤ 10 * Real.log (k : ℝ) := by
  let b := halvingSteps (12 * k); have h12k_pos : 0 < 12 * k := by omega
  have hb_pos : 1 ≤ b := halvingSteps_pos h12k_pos
  have hk4 : 16 ≤ k ^ 4 := (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_left hk 4
  have hpow_le_nat : 2 ^ (b - 1) ≤ k ^ 5 := (two_pow_pred_halvingSteps_le h12k_pos).trans
    (calc 12 * k ≤ 16 * k := by omega
      _ ≤ k ^ 4 * k := Nat.mul_le_mul_right k hk4
      _ = k ^ 5 := by ring)
  have hpow_real : (2 : ℝ) ^ (b - 1) ≤ (k : ℝ) ^ 5 := by exact_mod_cast hpow_le_nat
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pow := Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub hb_pos, Nat.cast_one] at hlog_pow
  push_cast at hlog_pow
  have hlog2_le_logk : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
  have h35 : (3 / 5 : ℝ) * (b : ℝ) ≤ Real.log 2 * (b : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg b)
  change (b : ℝ) ≤ 10 * Real.log (k : ℝ); linarith

/-- Combinatorial step threshold for always-connected `k`-edge-deficient temporal graphs. -/
noncomputable def alwaysConnectedStepThreshold (n k : ℕ) : ℕ :=
  2 * numEpochs (2 * k) * ((n - 1) + (n - 1) / (2 * k))

theorem alwaysConnectedStepThreshold_def (n k : ℕ) :
    alwaysConnectedStepThreshold n k =
      2 * numEpochs (2 * k) * ((n - 1) + (n - 1) / (2 * k)) := by rfl

/-- Polynomial-time integer threshold for always-connected `k`-edge-deficient temporal graphs. -/
def alwaysConnectedAlgThreshold (n k : ℕ) : ℕ :=
  2 * (18 * (2 * k) * halvingSteps (12 * k)) * ((n - 1) + (n - 1) / (2 * k))

theorem alwaysConnectedAlgThreshold_def (n k : ℕ) :
    alwaysConnectedAlgThreshold n k =
      2 * (18 * (2 * k) * halvingSteps (12 * k)) * ((n - 1) + (n - 1) / (2 * k)) := by rfl

/-- For every `k > 0`, `alwaysConnectedStepThreshold n k ≤ alwaysConnectedAlgThreshold n k`. -/
theorem alwaysConnectedStepThreshold_le_algThreshold {n k : ℕ} (hk : 0 < k) :
    alwaysConnectedStepThreshold n k ≤ alwaysConnectedAlgThreshold n k := by
  rw [alwaysConnectedStepThreshold_def, alwaysConnectedAlgThreshold_def]
  have h12 : 6 * (2 * k) = 12 * k := by omega
  have hepoch : numEpochs (2 * k) ≤ 18 * (2 * k) * halvingSteps (12 * k) := by
    rw [← h12]; exact numEpochs_le_mul_halvingSteps (by omega)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hepoch)

/-- `(n, k) ↦ alwaysConnectedAlgThreshold n k` is computable in polynomial time in unary. -/
theorem computableInPolyTime_alwaysConnectedAlgThreshold :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ alwaysConnectedAlgThreshold p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit Prod.fst := pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hc1 := computableInPolyTime_const enc unaryUnit 1
  have hc2 := computableInPolyTime_const enc unaryUnit 2
  have h2k := (hc2.prodMk hk).comp computableInPolyTime_mul_unary
  have hb := (((computableInPolyTime_const enc unaryUnit 12).prodMk hk).comp
    computableInPolyTime_mul_unary).comp computableInPolyTime_halvingSteps
  have hepoch := ((((computableInPolyTime_const enc unaryUnit 18).prodMk h2k).comp
    computableInPolyTime_mul_unary).prodMk hb).comp computableInPolyTime_mul_unary
  have hn1 := (hn.prodMk hc1).comp computableInPolyTime_sub_unary
  have hsum := (hn1.prodMk ((hn1.prodMk h2k).comp computableInPolyTime_div_unary)).comp
    computableInPolyTime_add_unary
  exact (((hc2.prodMk hepoch).comp computableInPolyTime_mul_unary).prodMk hsum).comp
    computableInPolyTime_mul_unary

private lemma sub_add_div_le_two_mul (n k : ℕ) : (n - 1) + (n - 1) / (2 * k) ≤ 2 * n := by
  have := Nat.sub_le n 1; have := Nat.div_le_self (n - 1) (2 * k); omega

private lemma algThreshold_le_1440_mul {n k : ℕ} (hk : 2 ≤ k) :
    (alwaysConnectedAlgThreshold n k : ℝ) ≤
      1440 * ((n : ℝ) * (k : ℝ) * Real.log (k : ℝ)) := by
  have hsub_real : (((n - 1) + (n - 1) / (2 * k) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast sub_add_div_le_two_mul n k
  have hb_log := halvingSteps_twelve_mul_le_log hk
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) :=
    (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2))).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  rw [alwaysConnectedAlgThreshold_def]; push_cast
  calc 2 * (18 * (2 * (k : ℝ)) * (halvingSteps (12 * k) : ℝ)) *
        (((n - 1 : ℕ) : ℝ) + (((n - 1) / (2 * k) : ℕ) : ℝ))
      ≤ 2 * (18 * (2 * (k : ℝ)) * (10 * Real.log (k : ℝ))) * (2 * (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb_log (by positivity)) (by norm_num))
          (by simpa using hsub_real) (by positivity) (by positivity)
    _ = 1440 * ((n : ℝ) * (k : ℝ) * Real.log (k : ℝ)) := by ring

/-- `alwaysConnectedAlgThreshold n k = O(n k log k)` jointly as `(n, k) → ∞`. -/
theorem alwaysConnectedAlgThreshold_isBigO :
    (fun p : ℕ × ℕ ↦ (alwaysConnectedAlgThreshold p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) * Real.log (p.2 : ℝ)) := by
  refine IsBigO.of_bound 1440 (Filter.eventually_atTop.mpr ⟨(2, 2), fun p hp ↦ ?_⟩)
  have hk : 2 ≤ p.2 := (Prod.mk_le_mk.mp hp).2
  have hlog_nonneg : 0 ≤ Real.log (p.2 : ℝ) :=
    (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2))).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact algThreshold_le_1440_mul hk

/-- `alwaysConnectedStepThreshold n k = O(n k log k)` jointly as `(n, k) → ∞`. -/
theorem alwaysConnectedStepThreshold_isBigO :
    (fun p : ℕ × ℕ ↦ (alwaysConnectedStepThreshold p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) * Real.log (p.2 : ℝ)) := by
  refine (IsBigO.of_bound' (Filter.eventually_atTop.mpr ⟨(2, 2), fun p hp ↦ ?_⟩)).trans
    alwaysConnectedAlgThreshold_isBigO
  have hk : 2 ≤ p.2 := (Prod.mk_le_mk.mp hp).2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast alwaysConnectedStepThreshold_le_algThreshold (by omega : 0 < p.2)

/-- For every fixed `k : ℕ`, `alwaysConnectedAlgThreshold n k = O(n)` as `n → ∞`. -/
theorem alwaysConnectedAlgThreshold_fixed_k_isBigO (k : ℕ) :
    (fun n : ℕ ↦ (alwaysConnectedAlgThreshold n k : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine IsBigO.of_bound (4 * (18 * (2 * (k : ℝ)) * (halvingSteps (12 * k) : ℝ)))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hreal : (alwaysConnectedAlgThreshold n k : ℝ) ≤
      ((2 * (18 * (2 * k) * halvingSteps (12 * k)) * (2 * n) : ℕ) : ℝ) := by
    rw [alwaysConnectedAlgThreshold_def]
    exact_mod_cast Nat.mul_le_mul_left _ (sub_add_div_le_two_mul n k)
  push_cast at hreal; linarith

/-- For every fixed `k : ℕ`, `alwaysConnectedStepThreshold n k = O(n)` as `n → ∞`. -/
theorem alwaysConnectedStepThreshold_fixed_k_isBigO (k : ℕ) :
    (fun n : ℕ ↦ (alwaysConnectedStepThreshold n k : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine IsBigO.of_bound (4 * (numEpochs (2 * k) : ℝ)) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hreal : (alwaysConnectedStepThreshold n k : ℝ) ≤
      ((2 * numEpochs (2 * k) * (2 * n) : ℕ) : ℝ) := by
    rw [alwaysConnectedStepThreshold_def]
    exact_mod_cast Nat.mul_le_mul_left _ (sub_add_div_le_two_mul n k)
  push_cast at hreal; linarith

/-- Combinatorial exploration bound for always-connected `k`-edge-deficient temporal graphs. -/
theorem canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient {V : Type*} [Fintype V]
    {k : ℕ} (hk : 0 < k) {G : TemporalGraph V} (hconn : G.IsAlwaysConnected)
    (hdef : G.IsKEdgeDeficient k)
    (hL : alwaysConnectedStepThreshold (Fintype.card V) k ≤ G.lifetime) (v : V) :
    G.CanExploreInSteps v (alwaysConnectedStepThreshold (Fintype.card V) k) := by
  have hL' : 2 * (numEpochs (2 * k) *
      ((Fintype.card V - 1) + (Fintype.card V - 1) / (2 * k))) ≤ G.lifetime := by
    rwa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] at hL
  simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using
    canExploreInSteps_of_isKEdgeDeficient_nat hk hconn.isDeltaTemporallyConnected hdef hL' v

/-- Real-threshold specialization for always-connected `k`-edge-deficient temporal graphs. -/
theorem canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient_of_tauBound
    {V : Type*} [Fintype V] {k : ℕ} (hk : 0 < k) {G : TemporalGraph V}
    (hconn : G.IsAlwaysConnected) (hdef : G.IsKEdgeDeficient k)
    (hL : 2 * tauBound (Fintype.card V) (2 * k) (Fintype.card V - 1) ≤ (G.lifetime : ℝ)) (v : V) :
    G.CanExploreInSteps v (alwaysConnectedStepThreshold (Fintype.card V) k) := by
  simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using
    canExploreInSteps_of_isKEdgeDeficient hk hconn.isDeltaTemporallyConnected hdef hL v

/-- Algorithmic-threshold specialization for always-connected `k`-edge-deficient graphs. -/
theorem canExploreInSteps_algThreshold_of_isAlwaysConnected_isKEdgeDeficient
    {V : Type*} [Fintype V] {k : ℕ} (hk : 0 < k) {G : TemporalGraph V}
    (hconn : G.IsAlwaysConnected) (hdef : G.IsKEdgeDeficient k)
    (hL : alwaysConnectedAlgThreshold (Fintype.card V) k ≤ G.lifetime) (v : V) :
    G.CanExploreInSteps v (alwaysConnectedAlgThreshold (Fintype.card V) k) :=
  TemporalGraph.canExploreInSteps_mono
    (alwaysConnectedStepThreshold_le_algThreshold (n := Fintype.card V) hk)
    (canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient hk hconn hdef
      ((alwaysConnectedStepThreshold_le_algThreshold hk).trans hL) v)

/-! ### Genuine `Fin 3` Joint Non-Vacuity Witness (`alternatingTriangleGraph`) -/

/-- The 3-vertex path graph on `Fin 3` obtained by deleting the single rotating edge
`{r % 3, (r + 1) % 3}` from `K_3`. -/
def alternatingTriangleSnap (r : ℕ) : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v ∧
    s(u, v) ≠ s(⟨r % 3, Nat.mod_lt r (by omega)⟩, ⟨(r + 1) % 3, Nat.mod_lt (r + 1) (by omega)⟩)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem alternatingTriangleSnap_adj (r : ℕ) (u v : Fin 3) :
    (alternatingTriangleSnap r).Adj u v ↔ u ≠ v ∧ s(u, v) ≠
      s(⟨r % 3, Nat.mod_lt r (by omega)⟩, ⟨(r + 1) % 3, Nat.mod_lt (r + 1) (by omega)⟩) := by rfl

private lemma alternatingTriangleSnap_mod (r : ℕ) :
    alternatingTriangleSnap (r % 3) = alternatingTriangleSnap r := by
  ext u v; simp [alternatingTriangleSnap_adj]

private lemma connected_of_star_fin3 {H : SimpleGraph (Fin 3)} (c : Fin 3)
    (hstar : ∀ u : Fin 3, u ≠ c → H.Adj c u) : H.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hcu : H.Reachable c u :=
    if huc : u = c then huc ▸ Reachable.rfl else (hstar u huc).reachable
  have hcv : H.Reachable c v :=
    if hvc : v = c then hvc ▸ Reachable.rfl else (hstar v hvc).reachable
  exact hcu.symm.trans hcv

/-- Every snapshot `alternatingTriangleSnap r` is a connected 3-vertex path. -/
theorem alternatingTriangleSnap_connected (r : ℕ) : (alternatingTriangleSnap r).Connected := by
  rw [← alternatingTriangleSnap_mod r]
  rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h | h | h <;> rw [h]
  · exact connected_of_star_fin3 2 fun u hu ↦ by fin_cases u <;> simp_all
  · exact connected_of_star_fin3 0 fun u hu ↦ by fin_cases u <;> simp_all
  · exact connected_of_star_fin3 1 fun u hu ↦ by fin_cases u <;> simp_all

/-- Rotating 3-vertex path temporal graph on `Fin 3` with lifetime `L`, whose `t`-th snapshot
deletes edge `{t % 3, (t + 1) % 3}` from `K_3`. -/
@[expose]
def alternatingTriangleGraph (L : ℕ) : TemporalGraph (Fin 3) where
  lifetime := L
  snapshot t := alternatingTriangleSnap t.1

theorem alternatingTriangleGraph_def (L : ℕ) :
    alternatingTriangleGraph L = ⟨L, fun t ↦ alternatingTriangleSnap t.1⟩ := by rfl

@[simp] theorem alternatingTriangleGraph_lifetime (L : ℕ) :
    (alternatingTriangleGraph L).lifetime = L := by rfl

@[simp] theorem alternatingTriangleGraph_snapshot (L : ℕ) (t : Fin L) :
    (alternatingTriangleGraph L).snapshot t = alternatingTriangleSnap t.1 := by rfl

/-- `alternatingTriangleGraph L` is always-connected for every lifetime `L`. -/
theorem isAlwaysConnected_alternatingTriangleGraph (L : ℕ) :
    (alternatingTriangleGraph L).IsAlwaysConnected :=
  (TemporalGraph.isAlwaysConnected_iff _).mpr fun t ↦ alternatingTriangleSnap_connected t.1

/-- `alternatingTriangleGraph L` is `2`-temporally connected for every lifetime `L`. -/
theorem isDeltaTemporallyConnected_alternatingTriangleGraph (L : ℕ) :
    (alternatingTriangleGraph L).IsDeltaTemporallyConnected 2 :=
  (isAlwaysConnected_alternatingTriangleGraph L).isDeltaTemporallyConnected

/-- Every snapshot of `alternatingTriangleGraph L` is strictly sparser than `⊤` on `Fin 3`. -/
theorem alternatingTriangleGraph_snapshot_ne_top {L : ℕ} (t : Fin L) :
    (alternatingTriangleGraph L).snapshot t ≠ ⊤ := by
  intro htop
  let u : Fin 3 := ⟨t.1 % 3, Nat.mod_lt t.1 (by omega)⟩
  let v : Fin 3 := ⟨(t.1 + 1) % 3, Nat.mod_lt (t.1 + 1) (by omega)⟩
  have hadj_top : (⊤ : SimpleGraph (Fin 3)).Adj u v := fun heq ↦ by
    have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  rw [← htop, alternatingTriangleGraph_snapshot, alternatingTriangleSnap_adj] at hadj_top
  exact hadj_top.2 rfl

/-- Snapshots `0` and `1` of `alternatingTriangleGraph L` (`2 ≤ L`) are distinct. -/
theorem alternatingTriangleGraph_snapshot_zero_ne_one {L : ℕ} (hL : 2 ≤ L) :
    (alternatingTriangleGraph L).snapshot ⟨0, Nat.lt_of_lt_of_le (by decide) hL⟩ ≠
      (alternatingTriangleGraph L).snapshot ⟨1, Nat.lt_of_lt_of_le (by decide) hL⟩ := by
  intro heq
  have hadj1 : (alternatingTriangleSnap 1).Adj 0 1 := by simp
  have hnot0 : ¬ (alternatingTriangleSnap 0).Adj 0 1 := by simp
  have heq' : alternatingTriangleSnap 0 = alternatingTriangleSnap 1 := heq
  exact hnot0 (heq' ▸ hadj1)

private lemma edgeSet_alternatingTriangleSnap_one :
    (alternatingTriangleSnap 1).edgeSet = {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} := by
  ext e; induction e using Sym2.inductionOn with
  | _ u v => rw [mem_edgeSet]; fin_cases u <;> fin_cases v <;> simp

private lemma isTree_alternatingTriangleSnap_one : (alternatingTriangleSnap 1).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨alternatingTriangleSnap_connected 1, ?_⟩
  rw [Nat.card_coe_set_eq, edgeSet_alternatingTriangleSnap_one,
    Set.ncard_pair (by decide : s((0 : Fin 3), 1) ≠ s((0 : Fin 3), 2)), Nat.card_fin]

private lemma isKEdgeDeficientSnapshot_one_alternatingTriangleSnap (r : ℕ) :
    IsKEdgeDeficientSnapshot 1 (alternatingTriangleSnap 1) (alternatingTriangleSnap r) := by
  rw [isKEdgeDeficientSnapshot_iff, edgeSet_alternatingTriangleSnap_one]
  have hsub : {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} \ (alternatingTriangleSnap r).edgeSet ⊆
      if r % 3 = 0 then {s((0 : Fin 3), 1)} else {s((0 : Fin 3), 2)} := by
    intro e ⟨he_in, he_not⟩; rw [← alternatingTriangleSnap_mod r] at he_not
    rcases he_in with rfl | rfl
    · split_ifs with h0
      · simp
      · exfalso; apply he_not; rw [mem_edgeSet]
        rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with h | h <;> (rw [h]; simp)
    · split_ifs with h0
      · exfalso; apply he_not; rw [h0, mem_edgeSet]; simp
      · simp
  exact (Set.ncard_le_ncard hsub (by split_ifs <;> exact Set.finite_singleton _)).trans
    (by split_ifs <;> simp)

/-- Explicit spanning tree `1 - 0 - 2` of `(alternatingTriangleGraph L).underlyingGraph` for
`2 ≤ L`. -/
def alternatingTriangleTree {L : ℕ} (hL : 2 ≤ L) :
    (alternatingTriangleGraph L).underlyingGraph.SpanningTree where
  toSimpleGraph := alternatingTriangleSnap 1
  le := (alternatingTriangleGraph L).snapshot_le_underlyingGraph
    ⟨1, Nat.lt_of_lt_of_le (by decide) hL⟩
  isTree := isTree_alternatingTriangleSnap_one

@[simp] theorem alternatingTriangleTree_toSimpleGraph {L : ℕ} (hL : 2 ≤ L) :
    (alternatingTriangleTree hL).toSimpleGraph = alternatingTriangleSnap 1 := by rfl

/-- For every `L ≥ 2`, `alternatingTriangleGraph L` is `1`-edge-deficient. -/
theorem isKEdgeDeficient_one_alternatingTriangleGraph {L : ℕ} (hL : 2 ≤ L) :
    (alternatingTriangleGraph L).IsKEdgeDeficient 1 :=
  (TemporalGraph.isKEdgeDeficient_iff _ _).mpr
    ⟨alternatingTriangleTree hL,
      fun t ↦ isKEdgeDeficientSnapshot_one_alternatingTriangleSnap t.1⟩

/-- Every snapshot of `alternatingTriangleGraph L` (`2 ≤ L`) is `1`-edge-deficient with respect to
`alternatingTriangleTree`, so `kDeficientSnapshotCount 1 = L`. -/
theorem kDeficientSnapshotCount_alternatingTriangleTree {L : ℕ} (hL : 2 ≤ L) :
    (alternatingTriangleGraph L).kDeficientSnapshotCount 1
        (alternatingTriangleTree hL).toSimpleGraph = L := by
  classical
  rw [TemporalGraph.kDeficientSnapshotCount_def]
  have huniv : (alternatingTriangleGraph L).kDeficientSnapshotSet 1
      (alternatingTriangleTree hL).toSimpleGraph = Finset.univ := by
    ext t; simp only [Finset.mem_univ, iff_true, TemporalGraph.mem_kDeficientSnapshotSet_iff,
      alternatingTriangleTree_toSimpleGraph]
    exact isKEdgeDeficientSnapshot_one_alternatingTriangleSnap t.1
  rw [huniv, Finset.card_univ]; exact Fintype.card_fin L

/-- For every `L ≥ 3`, `alternatingTriangleGraph L` is NOT `0`-edge-deficient. -/
theorem not_isKEdgeDeficient_zero_alternatingTriangleGraph {L : ℕ} (hL : 3 ≤ L) :
    ¬ (alternatingTriangleGraph L).IsKEdgeDeficient 0 := by
  classical
  rw [TemporalGraph.isKEdgeDeficient_iff]; rintro ⟨T, hT⟩
  let _ : Fintype T.toSimpleGraph.edgeSet := Fintype.ofFinite _
  have hcard := SimpleGraph.card_edgeFinset_spanningTree T; rw [Fintype.card_fin] at hcard
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < T.toSimpleGraph.edgeFinset.card)
  have he_set : e ∈ T.toSimpleGraph.edgeSet := mem_edgeFinset.mp he
  have hsub : ∀ r (hr : r < L), e ∈ (alternatingTriangleSnap r).edgeSet := fun r hr ↦ by
    have h0 := (isKEdgeDeficientSnapshot_iff _ _ _).mp (hT ⟨r, hr⟩)
    have hempty : T.toSimpleGraph.edgeSet \ (alternatingTriangleSnap r).edgeSet = ∅ :=
      (Set.ncard_eq_zero (s := T.toSimpleGraph.edgeSet \ (alternatingTriangleSnap r).edgeSet)
        (hs := Set.toFinite _)).mp (Nat.le_zero.mp h0)
    by_contra hnot; exact (hempty ▸ ⟨he_set, hnot⟩ : e ∈ (∅ : Set (Sym2 (Fin 3))))
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : u ≠ v := (T.toSimpleGraph.mem_edgeSet.mp he_set).ne
    have h0 := (alternatingTriangleSnap 0).mem_edgeSet.mp
      (hsub 0 (Nat.lt_of_lt_of_le (by decide) hL))
    have h1 := (alternatingTriangleSnap 1).mem_edgeSet.mp
      (hsub 1 (Nat.lt_of_lt_of_le (by decide) hL))
    have h2 := (alternatingTriangleSnap 2).mem_edgeSet.mp
      (hsub 2 (Nat.lt_of_lt_of_le (by decide) hL))
    fin_cases u <;> fin_cases v <;> simp_all

/-- Joint non-vacuity witness on `Fin 3`: an explicit time-varying, non-complete always-connected
`1`-edge-deficient (and not `0`-edge-deficient) temporal graph `G` on `Fin 3` simultaneously
satisfying all standing and theorem hypotheses. -/
theorem exists_joint_nonvacuous_temporalGraph_witness :
    ∃ (L : ℕ) (G : TemporalGraph (Fin 3)) (T : G.underlyingGraph.SpanningTree) (q : ℕ)
      (hq : 2 * q ≤ G.lifetime),
      3 ≤ L ∧ G.lifetime = L ∧ 0 < q ∧ G.IsAlwaysConnected ∧ G.IsDeltaTemporallyConnected 2 ∧
      G.IsKEdgeDeficient 1 ∧ ¬ G.IsKEdgeDeficient 0 ∧
      (∀ t : Fin G.lifetime, G.snapshot t ≠ ⊤) ∧
      (∃ t₁ t₂ : Fin G.lifetime, G.snapshot t₁ ≠ G.snapshot t₂) ∧
      tauBound (Fintype.card (Fin 3)) 1 2 ≤ (G.kDeficientSnapshotCount 1 T.toSimpleGraph : ℝ) ∧
      (∃ T' : G.underlyingGraph.SpanningTree,
        q ≤ (G.prefixGraph (2 * q) hq).kDeficientSnapshotCount 2 T'.toSimpleGraph) ∧
      2 * tauBound (Fintype.card (Fin 3)) 2 2 ≤ (G.lifetime : ℝ) ∧
      alwaysConnectedAlgThreshold (Fintype.card (Fin 3)) 1 ≤ G.lifetime ∧
      (∀ v : Fin 3, G.CanExploreInSteps v (alwaysConnectedStepThreshold 3 1)) := by
  let q : ℕ := numEpochs 2 * (2 + (3 - 1) / 2)
  let L : ℕ := max 3 (max ⌈tauBound 3 1 2⌉₊ (max ⌈2 * tauBound 3 2 2⌉₊
    (alwaysConnectedAlgThreshold 3 1)))
  have hL3 : 3 ≤ L := le_max_left _ _; have hL2 : 2 ≤ L := by omega
  have htau1 : tauBound 3 1 2 ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have htau2 : 2 * tauBound 3 2 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have halg : alwaysConnectedAlgThreshold 3 1 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hstep : alwaysConnectedStepThreshold 3 1 ≤ L :=
    (alwaysConnectedStepThreshold_le_algThreshold (by omega)).trans halg
  have hq_pos : 0 < q := Nat.mul_pos (numEpochs_pos (by omega)) (by omega)
  have h2q_eq : 2 * q = alwaysConnectedStepThreshold 3 1 := by
    simp [q, alwaysConnectedStepThreshold_def, Nat.mul_assoc]
  have h2q_le : 2 * q ≤ (alternatingTriangleGraph L).lifetime := h2q_eq ▸ hstep
  have hdef1 := isKEdgeDeficient_one_alternatingTriangleGraph hL2
  have hconn := isAlwaysConnected_alternatingTriangleGraph L
  refine ⟨L, alternatingTriangleGraph L, alternatingTriangleTree hL2, q, h2q_le, hL3, rfl,
    hq_pos, hconn, isDeltaTemporallyConnected_alternatingTriangleGraph L, hdef1,
    not_isKEdgeDeficient_zero_alternatingTriangleGraph hL3,
    fun t ↦ alternatingTriangleGraph_snapshot_ne_top t,
    ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hL2⟩, ⟨1, Nat.lt_of_lt_of_le (by decide) hL2⟩,
      alternatingTriangleGraph_snapshot_zero_ne_one hL2⟩,
    ?_, exists_spanningTree_prefix_two_mul_deficient hdef1 h2q_le,
    by simpa using htau2, by simpa using halg,
    fun v ↦ canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient (by omega) hconn hdef1
      (by simpa using hstep) v⟩
  rw [Fintype.card_fin, kDeficientSnapshotCount_alternatingTriangleTree hL2]; exact htau1

end Papers.arxiv_2605_15833
