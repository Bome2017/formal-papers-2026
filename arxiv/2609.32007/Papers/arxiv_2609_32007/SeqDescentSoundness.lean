module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.SeqDescentCore
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completeness & Adaptive Soundness of Sequential Score-Tree Descent (`arXiv:2609.32007`, §4.2.3)

This module proves `seqDescentFixed_spec`, establishing honest completeness (via adapted Bernoulli
Freedman concentration) and universal soundness against arbitrary stateful adaptive randomized
cheating provers (via exact per-descent coupling with `descentFrom`, convex discrepancy propagation
`one_convex_descent`, and backwards multiplicative-Chernoff supermartingale induction) for the
unified sequential binary-tree score-checking subprotocol `seqDescentFixed`.

## Main results

* `seqDescentFixed_spec`: full completeness, universal adaptive soundness, and exact complexity
  bounds of `seqDescentFixed`.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-- Full completeness, adaptive soundness, and exact complexity specification of
`seqDescentFixed`. -/
theorem seqDescentFixed_spec {m K q : ℕ} (hm2 : 2 ≤ m) (hK : 0 < K)
    (σ ε_c a θ : ℝ) {LeafCoin : Type} [Finite LeafCoin] (leafLaw : PMF LeafCoin)
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool) :
    let P := seqDescentFixed m K q σ ε_c a θ leafLaw leafCmp
    let d := Nat.clog 2 m
    let leafFlag : ScoreGrid K → ScoreGrid K → PMF Bool :=
      fun x y ↦ leafLaw.map (leafCmp x y)
    P.rounds = 1 + q * d ∧
      0 < d ∧
      (∀ v, P.VerifierQueriesAtMost v q) ∧
      (∀ v, P.VerifierSamplesAtMost v 0) ∧
      (∀ v p, P.ProverQueriesFilteredAtMost (fun _ ↦ true) v p m) ∧
      (∀ v p, P.ProverSamplesAtMost v p 0) ∧
      (∀ v p, P.CommBitsAtMost v p
        (Nat.clog 2 (K * m + 1) + q * d * (1 + 2 * Nat.clog 2 (K * m + 1)))) ∧
      (∀ (v p : Fin m → ScoreGrid K) {p_hi τ : ℝ},
        0 ≤ p_hi → 0 < τ → (q : ℝ) * (p_hi + τ) ≤ θ →
        |(∑ j : Fin m, scoreVal (p j)) / (m : ℝ) - σ| ≤ ε_c + a →
        (∑ j : Fin m, ((leafFlag (p j) (v j)) true).toReal) / (m : ℝ) ≤ p_hi →
        1 - Real.exp (-((q : ℝ) * τ ^ 2) / (2 * (p_hi + τ / 3))) ≤
          P.honestAcceptProb v p unitPMF) ∧
      (∀ (v : Fin m → ScoreGrid K) (ϕ : ℝ → ℝ) {p_lo τ : ℝ},
        0 ≤ ϕ 0 → ϕ 1 ≤ 1 →
        (∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ 1 → ϕ x ≤ ϕ y) →
        (∀ ⦃x y α : ℝ⦄, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
          0 ≤ α → α ≤ 1 → ϕ (α * x + (1 - α) * y) ≤ α * ϕ x + (1 - α) * ϕ y) →
        (∀ x y : ScoreGrid K, ϕ |scoreVal x - scoreVal y| ≤ ((leafFlag x y) true).toReal) →
        0 < p_lo → 0 < τ → τ ≤ p_lo → θ ≤ (q : ℝ) * (p_lo - τ) →
        (∀ W : ℕ, W ≤ K * m → |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - σ| ≤ ε_c + a →
          p_lo ≤ ϕ |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)|) →
        ∀ C : CheatingProver P.rounds,
          P.acceptProbAgainst v unitPMF C ≤ Real.exp (-((q : ℝ) * τ ^ 2) / (2 * p_lo))) := by
  intro P d leafFlag
  let _ : Fintype LeafCoin := Fintype.ofFinite LeafCoin
  have hm : 0 < m := by omega
  have hd : 0 < d := Nat.clog_pos Nat.one_lt_two (by omega)
  have hd_eq : Nat.clog 2 m = d := rfl
  have hPr : P.rounds = 1 + q * d := rfl
  let oneLaw : PMF (OneDescCoins m LeafCoin) :=
    (iidSamples (sizeCoinPMF m) d).bind fun tc ↦ leafLaw.map fun lc ↦ (tc, lc)
  have hsum_le_Km : ∀ p : Fin m → ScoreGrid K, ∑ j : Fin m, (p j).1 ≤ K * m := fun p ↦ by
    simpa [mul_comm] using (sum_le_sum fun j (_ : j ∈ univ) ↦ Nat.lt_succ_iff.mp (p j).2)
  have hdiv_mod : ∀ t k : ℕ, k < d → (t * d + k) / d = t ∧ (t * d + k) % d = k := fun t k hk ↦ by
    have h1 : (k + t * d) / d = k / d + t := Nat.add_mul_div_right k t hd
    have h2 : (k + t * d) % d = k % d := Nat.add_mul_mod_self_right k t d
    rw [Nat.div_eq_of_lt hk, zero_add, add_comm] at h1
    rw [Nat.mod_eq_of_lt hk, add_comm] at h2
    exact ⟨h1, h2⟩
  -- Rejected state always yields `PMF.pure false` for any `idx ≥ 1`.
  have hrej_false : ∀ (v : Fin m → ScoreGrid K) (C : CheatingProver P.rounds) (idx : ℕ)
      (tr : SeqDescTrack) (coins : Fin q → OneDescCoins m LeafCoin) (sc : C.State),
      1 ≤ idx → tr.ok = false → P.runFrom v unitPMF C idx (tr, coins) sc = PMF.pure false := by
    intro v C idx
    induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro tr coins sc h1 hok
      by_cases hlt : idx < P.rounds
      · have hne0 : idx ≠ 0 := by omega
        refine (P.runFrom_lt v unitPMF C hlt _ _).trans ?_
        dsimp only [P]
        rw [seqDescentFixed_vSend_ne_zero hne0]
        simp only [seqDescentFixed_vRecv_ne_zero hne0, hok, Bool.not_false, ↓reduceIte, hd_eq, hd,
          ↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind, stepSeqDesc_of_not_ok K m hok]
        refine (pmf_bind_congr _ fun resP _ ↦
          ih _ (by omega) (idx + 1) rfl tr coins resP.2 (by omega) hok).trans ?_
        ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · refine (P.runFrom_ge v unitPMF C hlt _ _).trans ?_
        dsimp only [P]; rw [seqDescentFixed_vDecide]; simp [hok, OracleProg.eval_ret]
  -- Core coupling: execute descent `t : Fin q` after `vSend` of round `1 + t * d`.
  let afterSend (v : Fin m → ScoreGrid K) (C : CheatingProver P.rounds) (t : Fin q) (W fl : ℕ)
      (coins : Fin q → OneDescCoins m LeafCoin) (sc : C.State) : PMF Bool :=
    have hlt0 : 1 + t.1 * d < P.rounds := by
      rw [hPr]; have : (t.1 + 1) * d ≤ q * d := Nat.mul_le_mul_right d t.2
      rw [add_mul, one_mul] at this; omega
    (C.respond ⟨1 + t.1 * d, hlt0⟩ sc []).bind fun resP ↦
      let tr₁ := stepSeqDesc K m
        { ok := true, W := W, lo := 0, len := m, c := W, prevDir := true, flags := fl }
        resP.1 ((coins t).1 ⟨0, hd⟩)
      P.runFrom v unitPMF C (1 + (t.1 * d + 1)) (tr₁, coins) resP.2
  let postDescent (v : Fin m → ScoreGrid K) (C : CheatingProver P.rounds) (t W fl : ℕ)
      (coins : Fin q → OneDescCoins m LeafCoin) (sc : C.State) : PMF Bool :=
    if ht : t < q then afterSend v C ⟨t, ht⟩ W fl coins sc
    else PMF.pure (decide ((fl : ℝ) ≤ θ))
  -- At the end of descent `t` (`idx = 1 + (t.1 + 1) * d`), `runFrom` queries leaf `lo`, updates
  -- `flags` with `(coins t).2`, and transitions to `postDescent v C (t.1 + 1) W fl' coins sc`.
  have hleaf_trans : ∀ (v : Fin m → ScoreGrid K) (C : CheatingProver P.rounds) (t : Fin q)
      (W fl lo c : ℕ) (pd : Bool) (coins : Fin q → OneDescCoins m LeafCoin) (sc : C.State)
      (hlo : lo < m) (hc : c ≤ K),
      P.runFrom v unitPMF C (1 + (t.1 + 1) * d)
        ({ ok := true, W := W, lo := lo, len := 1, c := c, prevDir := pd, flags := fl }, coins)
        sc =
      let z := leafCmp ⟨c, Nat.lt_succ_of_le hc⟩ (v ⟨lo, hlo⟩) (coins t).2
      postDescent v C (t.1 + 1) W (fl + if z then 1 else 0) coins sc := by
    intro v C t W fl lo c pd coins sc hlo hc
    have hl : lo < m ∧ c ≤ K := ⟨hlo, hc⟩
    by_cases htn : t.1 + 1 < q
    · have hltP : 1 + (t.1 + 1) * d < P.rounds := by
        rw [hPr]; have hmul : (t.1 + 1 + 1) * d ≤ q * d := Nat.mul_le_mul_right d htn
        rw [add_mul, one_mul] at hmul; omega
      have hne0 : 1 + (t.1 + 1) * d ≠ 0 := by omega
      have hdm := hdiv_mod (t.1 + 1) 0 hd
      rw [add_zero] at hdm
      have htb : 0 < (t.1 + 1) * d / d ∧ (t.1 + 1) * d / d ≤ q := by rw [hdm.1]; omega
      have ht_prev : (⟨(t.1 + 1) * d / d - 1, by omega⟩ : Fin q) = t := by
        ext; dsimp; rw [hdm.1]; omega
      have ht_cur : (⟨(t.1 + 1) * d / d,
          Nat.div_lt_of_lt_mul (by rw [mul_comm d q]; rw [hPr] at hltP; omega)⟩ : Fin q) =
          ⟨t.1 + 1, htn⟩ := Fin.ext hdm.1
      simp only [postDescent, htn, ↓reduceDIte, afterSend]
      refine (P.runFrom_lt v unitPMF C hltP _ _).trans ?_
      dsimp only [P]
      rw [seqDescentFixed_vSend_ne_zero hne0]
      simp only [seqDescentFixed_vRecv_ne_zero hne0, hd_eq, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hd, ↓reduceDIte, Nat.add_sub_cancel_left, hdm.2, htb, and_self, hl,
        OracleProg.eval_query, OracleProg.eval_ret, PMF.pure_bind, ht_prev, ht_cur, add_assoc]
    · have htq : t.1 + 1 = q := by omega
      have hgeP : ¬(1 + (t.1 + 1) * d < P.rounds) := by rw [hPr, htq]; omega
      have hq_pos : 0 < q := by omega
      have ht_last : (⟨q - 1, by omega⟩ : Fin q) = t := by ext; dsimp; omega
      simp only [postDescent, htn, ↓reduceDIte]
      refine (P.runFrom_ge v unitPMF C hgeP _ _).trans ?_
      dsimp only [P]; rw [seqDescentFixed_vDecide]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hq_pos, ↓reduceDIte, hl, and_self,
        OracleProg.eval_query, OracleProg.eval_ret, ht_last]
  -- `postDescent v C s` does not depend on `coins t` for any `t.1 < s`.
  have hpost_indep : ∀ (v : Fin m → ScoreGrid K) (C : CheatingProver P.rounds) (t : Fin q)
      (W fl : ℕ) (coins : Fin q → OneDescCoins m LeafCoin) (oc : OneDescCoins m LeafCoin)
      (sc : C.State),
      postDescent v C (t.1 + 1) W fl (Function.update coins t oc) sc =
        postDescent v C (t.1 + 1) W fl coins sc := by
    intro v C t W fl coins oc sc
    dsimp only [postDescent]
    by_cases htn : t.1 + 1 < q
    · have hrun_indep : ∀ (idx : ℕ), 1 + (t.1 + 1) * d < idx →
          ∀ (tr : SeqDescTrack) (sc₁ : C.State),
            P.runFrom v unitPMF C idx (tr, Function.update coins t oc) sc₁ =
              P.runFrom v unitPMF C idx (tr, coins) sc₁ := by
        intro idx
        induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
        | _ _ ih =>
          intro hgt tr sc₁
          by_cases hlt : idx < P.rounds
          · have hne0 : idx ≠ 0 := by omega
            have ht_gt : t.1 < (idx - 1) / d := by
              by_contra hle; push Not at hle
              have h1 := Nat.div_add_mod (idx - 1) d
              have h2 := Nat.mod_lt (idx - 1) hd
              have h3 : d * ((idx - 1) / d) ≤ d * t.1 := Nat.mul_le_mul_left d hle
              have h4 : (t.1 + 1) * d = d * t.1 + d := by rw [add_mul, one_mul, mul_comm]
              omega
            have hne_cur : ∀ hq', (⟨(idx - 1) / d, hq'⟩ : Fin q) ≠ t := fun _ he ↦ by
              have := congrArg Fin.val he; dsimp at this; omega
            have hne_prev : (idx - 1) % d = 0 → ∀ hq', (⟨(idx - 1) / d - 1, hq'⟩ : Fin q) ≠ t := by
              intro hmod _ he
              have hv := congrArg Fin.val he; dsimp at hv
              have h1 := Nat.div_add_mod (idx - 1) d
              rw [hmod, add_zero, show (idx - 1) / d = t.1 + 1 by omega, mul_comm] at h1
              omega
            refine (P.runFrom_lt v unitPMF C hlt _ _).trans
              (Eq.trans ?_ (P.runFrom_lt v unitPMF C hlt _ _).symm)
            have hvsend : P.vSend ⟨idx, hlt⟩ (tr, Function.update coins t oc) =
                (P.vSend ⟨idx, hlt⟩ (tr, coins)).andThen fun res ↦
                  .ret (res.1, (res.2.1, Function.update res.2.2 t oc)) := by
              dsimp only [P]
              simp only [seqDescentFixed_vSend_ne_zero hne0, hd_eq]
              by_cases hnok : (!tr.ok) = true
              · simp [hnok]
              · simp only [hnok, Bool.false_eq_true, ↓reduceIte, hd, ↓reduceDIte]
                by_cases hmod : (idx - 1) % d = 0
                · simp only [hmod, ↓reduceIte]
                  split_ifs with htb hl
                  · simp only [OracleProg.query_andThen, OracleProg.ret_andThen,
                      Function.update_of_ne (hne_prev hmod _)]
                  · rfl
                  · rfl
                · simp [hmod]
            have hvrecv : ∀ tr' mp,
                P.vRecv ⟨idx, hlt⟩ (tr', Function.update coins t oc) mp =
                  ((P.vRecv ⟨idx, hlt⟩ (tr', coins) mp).1, Function.update coins t oc) ∧
                P.vRecv ⟨idx, hlt⟩ (tr', coins) mp =
                  ((P.vRecv ⟨idx, hlt⟩ (tr', coins) mp).1, coins) :=
              fun tr' mp ↦ by
                dsimp only [P]
                simp only [seqDescentFixed_vRecv_ne_zero hne0,
                  hd_eq, hd, ↓reduceDIte, Function.update_of_ne (hne_cur _), and_self]
            have hvcoins : (P.vSend ⟨idx, hlt⟩ (tr, coins)).ForallOutcomes v
                fun res ↦ res.2.2 = coins := by
              dsimp only [P]
              rw [seqDescentFixed_vSend_ne_zero hne0]
              simp only [hd_eq]
              split_ifs <;> simp
            rw [hvsend]
            refine (congrArg (fun μ ↦ PMF.bind μ _)
              (OracleProg.eval_andThen v unitPMF _ _)).trans ?_
            rw [PMF.bind_bind]
            refine pmf_bind_congr _ fun resV hmem ↦ ?_
            have hcs : resV.2.2 = coins :=
              OracleProg.forallOutcomes_mem_support hvcoins hmem
            refine (PMF.pure_bind _ _).trans ?_
            refine pmf_bind_congr _ fun resP _ ↦ ?_
            have hrv2 : resV.2 = (resV.2.1, coins) := Prod.ext rfl hcs
            rw [hcs, (hvrecv resV.2.1 resP.1).1, hrv2, (hvrecv resV.2.1 resP.1).2]
            exact ih _ (by omega) (idx + 1) rfl (by omega) _ resP.2
          · have hne_last : ∀ hq', (⟨q - 1, hq'⟩ : Fin q) ≠ t := fun _ he ↦ by
              have := congrArg Fin.val he; dsimp at this; omega
            refine (P.runFrom_ge v unitPMF C hlt _ _).trans
              (Eq.trans ?_ (P.runFrom_ge v unitPMF C hlt _ _).symm)
            dsimp only [P]
            simp only [seqDescentFixed_vDecide]
            split_ifs <;> simp [Function.update_of_ne (hne_last _)]
      have hne_next : (⟨t.1 + 1, htn⟩ : Fin q) ≠ t := fun he ↦ by
        have := congrArg Fin.val he; dsimp at this; omega
      simp only [htn, ↓reduceDIte, afterSend, Function.update_of_ne hne_next]
      exact pmf_bind_congr _ fun resP _ ↦ hrun_indep _ (by omega) _ resP.2
    · simp [htn]
  -- Induced single-descent prover for descent `t : Fin q`.
  let mkDescProver (C : CheatingProver P.rounds) (t : Fin q) (sc₀ : C.State) : DescentProver d :=
    { State := C.State
      init := PMF.pure sc₀
      split := fun k sc pd ↦
        have hlt : 1 + (t.1 * d + k.1) < P.rounds := by
          rw [hPr]; have : (t.1 + 1) * d ≤ q * d := Nat.mul_le_mul_right d t.2
          rw [add_mul, one_mul] at this; have := k.2; omega
        (C.respond ⟨1 + (t.1 * d + k.1), hlt⟩ sc (if k.1 = 0 then [] else [pd])).map
          fun resP ↦ match decodeScorePair K m resP.1 with
            | some (cL, cR) => ((cL.1, cR.1), resP.2)
            | none => ((K * m + 1, 0), resP.2) }
  -- Exact coupling of descent `t` (averaged over `oc ~ oneLaw`) with `descentFrom`!
  have hcouple : ∀ (v : Fin m → ScoreGrid K) (C : CheatingProver P.rounds) (t : Fin q)
      (W fl : ℕ) (hW : W ≤ K * m) (coins : Fin q → OneDescCoins m LeafCoin) (sc₀ : C.State),
      oneLaw.bind (fun oc ↦ afterSend v C t W fl (Function.update coins t oc) sc₀) =
        (descentFrom v leafFlag (mkDescProver C t sc₀) 0 0 m W true sc₀).bind fun res ↦
          if res.1 then postDescent v C (t.1 + 1) W (fl + if res.2.1 then 1 else 0) coins res.2.2
          else PMF.pure false := by
    intro v C t W fl hW coins sc₀
    let DP := mkDescProver C t sc₀
    -- Mid-descent invariant at level `k` (`0 ≤ k ≤ d`) right after `vSend` (for `k = 0`) or before
    -- `runFrom (1 + (t.1 * d + k))` (for `1 ≤ k ≤ d`).
    let execFrom (k lo len c : ℕ) (pd : Bool) (tc : Fin d → SizeCoin m) (lc : LeafCoin)
        (sc : C.State) : PMF Bool :=
      if k = 0 then
        afterSend v C t W fl (Function.update coins t (tc, lc)) sc
      else
        P.runFrom v unitPMF C (1 + (t.1 * d + k))
          ({ ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd, flags := fl },
            Function.update coins t (tc, lc)) sc
    -- Levels `j > k` inside descent `t` never read `tc ⟨k, hk⟩`.
    have hexec_no_k : ∀ {k : ℕ} (hk : k < d) (j : ℕ), k < j → j ≤ d →
        ∀ lo len c pd tc lc u sc,
          execFrom j lo len c pd (Function.update tc ⟨k, hk⟩ u) lc sc =
            execFrom j lo len c pd tc lc sc := by
      intro k hk j
      induction hrj : d - j using Nat.strong_induction_on generalizing j with
      | _ _ ihj =>
        intro hkj hjd lo len c pd tc lc u sc
        have hj0 : j ≠ 0 := by omega
        simp only [execFrom, hj0, ↓reduceIte]
        by_cases hjl : j < d
        · have hltP : 1 + (t.1 * d + j) < P.rounds := by
            rw [hPr]; have : (t.1 + 1) * d ≤ q * d := Nat.mul_le_mul_right d t.2
            rw [add_mul, one_mul] at this; omega
          have hne0 : 1 + (t.1 * d + j) ≠ 0 := by omega
          have hdm := hdiv_mod t.1 j hjl
          have ht_fin : (⟨(t.1 * d + j) / d,
              Nat.div_lt_of_lt_mul (by rw [mul_comm d q]; rw [hPr] at hltP; omega)⟩ : Fin q) = t :=
            Fin.ext hdm.1
          have hne_k : (⟨j, hjl⟩ : Fin d) ≠ ⟨k, hk⟩ := by
            intro he; have := congrArg Fin.val he; dsimp at this; omega
          refine (P.runFrom_lt v unitPMF C hltP _ _).trans
            (Eq.trans ?_ (P.runFrom_lt v unitPMF C hltP _ _).symm)
          dsimp only [P]
          simp only [seqDescentFixed_vSend_ne_zero hne0,
            seqDescentFixed_vRecv_ne_zero hne0,
            hd_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, ↓reduceDIte,
            Nat.add_sub_cancel_left, hdm.2, hj0, OracleProg.eval_ret, PMF.pure_bind,
            ht_fin, Function.update_self, Function.update_of_ne hne_k]
          refine pmf_bind_congr _ fun resP _ ↦ ?_
          set tr' := stepSeqDesc K m
            { ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd, flags := fl }
            resP.1 (tc ⟨j, hjl⟩)
          change P.runFrom v unitPMF C (1 + (t.1 * d + j) + 1)
              (tr', Function.update coins t (Function.update tc ⟨k, hk⟩ u, lc)) resP.2 =
            P.runFrom v unitPMF C (1 + (t.1 * d + j) + 1)
              (tr', Function.update coins t (tc, lc)) resP.2
          have hidx_eq : 1 + (t.1 * d + j) + 1 = 1 + (t.1 * d + (j + 1)) := by omega
          rw [hidx_eq]
          by_cases hok' : tr'.ok = true
          · have htr_eq : tr' =
                { ok := true, W := W, lo := tr'.lo, len := tr'.len, c := tr'.c,
                  prevDir := tr'.prevDir, flags := fl } := by
              have hw_fl : tr'.W = W ∧ tr'.flags = fl := by
                dsimp only [tr']
                by_cases h2' : 2 ≤ len ∧ len ≤ m
                · rw [stepSeqDesc_of_ok_ge K m rfl h2']
                  cases decodeScorePair K m resP.1 with
                  | none => exact ⟨rfl, rfl⟩
                  | some pr =>
                    rcases pr with ⟨cL, cR⟩
                    dsimp only
                    split_ifs <;> exact ⟨rfl, rfl⟩
                · rw [stepSeqDesc_of_ok_not_ge K m rfl h2']
                  exact ⟨rfl, rfl⟩
              have hdef : ∀ s : SeqDescTrack,
                  s.ok = true → s.W = W → s.flags = fl →
                  s = { ok := true, W := W, lo := s.lo, len := s.len, c := s.c,
                        prevDir := s.prevDir, flags := fl } := by
                rintro ⟨_, _, _, _, _, _, _⟩ rfl rfl rfl; rfl
              exact hdef tr' hok' hw_fl.1 hw_fl.2
            rw [htr_eq]
            have := ihj _ (by omega) (j + 1) rfl (by omega) (by omega) tr'.lo tr'.len tr'.c
              tr'.prevDir tc lc u resP.2
            simpa only [execFrom, Nat.succ_ne_zero, ↓reduceIte] using this
          · have hf : tr'.ok = false := Bool.eq_false_iff.mpr hok'
            rw [hrej_false v C (1 + (t.1 * d + (j + 1))) tr' _ resP.2 (by omega) hf,
              hrej_false v C (1 + (t.1 * d + (j + 1))) tr' _ resP.2 (by omega) hf]
        · have hjeq : j = d := by omega
          subst hjeq
          have hstep_eq : 1 + (t.1 * d + d) = 1 + (t.1 + 1) * d := by rw [add_mul, one_mul]
          rw [hstep_eq]
          by_cases hl : lo < m ∧ c ≤ K
          · have h1 : ∀ tc₀ : Fin d → SizeCoin m,
                P.runFrom v unitPMF C (1 + (t.1 + 1) * d)
                  ({ ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd, flags := fl },
                    Function.update coins t (tc₀, lc)) sc =
                postDescent v C (t.1 + 1) W
                  (fl + if leafCmp ⟨c, Nat.lt_succ_of_le hl.2⟩ (v ⟨lo, hl.1⟩) lc then 1 else 0)
                  coins sc := fun tc₀ ↦ by
              -- Note `vSend` at `k = 0` and `vDecide` ignore `tr.len` completely!
              have hlen_ign :
                  P.runFrom v unitPMF C (1 + (t.1 + 1) * d)
                    ({ ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd,
                       flags := fl }, Function.update coins t (tc₀, lc)) sc =
                  P.runFrom v unitPMF C (1 + (t.1 + 1) * d)
                    ({ ok := true, W := W, lo := lo, len := 1, c := c, prevDir := pd,
                       flags := fl }, Function.update coins t (tc₀, lc)) sc := by
                by_cases htn : t.1 + 1 < q
                · have hltP : 1 + (t.1 + 1) * d < P.rounds := by
                    rw [hPr]; have hmul : (t.1 + 1 + 1) * d ≤ q * d := Nat.mul_le_mul_right d htn
                    rw [add_mul, one_mul] at hmul; omega
                  have hne0 : 1 + (t.1 + 1) * d ≠ 0 := by omega
                  have hdm := hdiv_mod (t.1 + 1) 0 hd; rw [add_zero] at hdm
                  have htb : 0 < (t.1 + 1) * d / d ∧ (t.1 + 1) * d / d ≤ q := by rw [hdm.1]; omega
                  refine (P.runFrom_lt v unitPMF C hltP _ _).trans
                    (Eq.trans ?_ (P.runFrom_lt v unitPMF C hltP _ _).symm)
                  dsimp only [P]
                  simp only [seqDescentFixed_vSend_ne_zero hne0,
                    seqDescentFixed_vRecv_ne_zero hne0,
                    hd_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd,
                    ↓reduceDIte, Nat.add_sub_cancel_left, hdm.2, htb, and_self, hl]
                · have hgeP : ¬(1 + (t.1 + 1) * d < P.rounds) := by
                    rw [hPr, show t.1 + 1 = q by omega]; omega
                  refine (P.runFrom_ge v unitPMF C hgeP _ _).trans
                    (Eq.trans ?_ (P.runFrom_ge v unitPMF C hgeP _ _).symm)
                  dsimp only [P]; rw [seqDescentFixed_vDecide, seqDescentFixed_vDecide]
              rw [hlen_ign, hleaf_trans v C t W fl lo c pd _ sc hl.1 hl.2]
              simpa only [Function.update_self] using hpost_indep v C t W _ coins (tc₀, lc) sc
            rw [h1, h1]
          · -- Invalid leaf sets `ok := false` and returns `PMF.pure false` regardless of `tc`.
            have hbad : ∀ tc₀ : Fin d → SizeCoin m,
                P.runFrom v unitPMF C (1 + (t.1 + 1) * d)
                  ({ ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd, flags := fl },
                    Function.update coins t (tc₀, lc)) sc = PMF.pure false := fun tc₀ ↦ by
              by_cases htn : t.1 + 1 < q
              · have hltP : 1 + (t.1 + 1) * d < P.rounds := by
                  rw [hPr]; have hmul : (t.1 + 1 + 1) * d ≤ q * d := Nat.mul_le_mul_right d htn
                  rw [add_mul, one_mul] at hmul; omega
                have hne0 : 1 + (t.1 + 1) * d ≠ 0 := by omega
                have hdm := hdiv_mod (t.1 + 1) 0 hd; rw [add_zero] at hdm
                have htb : 0 < (t.1 + 1) * d / d ∧ (t.1 + 1) * d / d ≤ q := by rw [hdm.1]; omega
                refine (P.runFrom_lt v unitPMF C hltP _ _).trans ?_
                dsimp only [P]
                simp only [seqDescentFixed_vSend_ne_zero hne0,
                  seqDescentFixed_vRecv_ne_zero hne0,
                  hd_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd,
                  ↓reduceDIte, Nat.add_sub_cancel_left, hdm.2, htb, and_self, hl,
                  OracleProg.eval_ret, PMF.pure_bind, stepSeqDesc_of_not_ok]
                refine (pmf_bind_congr _ fun resP _ ↦
                  hrej_false v C (1 + (t.1 + 1) * d + 1) _ _ resP.2 (by omega) rfl).trans ?_
                ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
              · have hgeP : ¬(1 + (t.1 + 1) * d < P.rounds) := by
                  rw [hPr, show t.1 + 1 = q by omega]; omega
                refine (P.runFrom_ge v unitPMF C hgeP _ _).trans ?_
                have hqp : 0 < q := by omega
                dsimp only [P]; rw [seqDescentFixed_vDecide]
                simp [hqp, hl, OracleProg.eval_ret]
            rw [hbad, hbad]
    -- Inductive coupling from level `k` (`0 ≤ k ≤ d`).
    have hlev : ∀ (k lo len c : ℕ) (pd : Bool) (sc : C.State),
        k ≤ d → 0 < len → lo + len ≤ m → len ≤ 2 ^ (d - k) → c ≤ K * len →
        (k = 0 → lo = 0 ∧ len = m ∧ c = W ∧ pd = true) →
        ((iidSamples (sizeCoinPMF m) d).bind fun tc ↦ leafLaw.bind fun lc ↦
          execFrom k lo len c pd tc lc sc) =
        (descentFrom v leafFlag DP k lo len c pd sc).bind fun res ↦
          if res.1 then postDescent v C (t.1 + 1) W (fl + if res.2.1 then 1 else 0) coins res.2.2
          else PMF.pure false := by
      intro k
      induction hrk : d - k using Nat.strong_induction_on generalizing k with
      | _ _ ihk =>
        intro lo len c pd sc hkd hlen hhi hpow hc hk0_inv
        have hdef := (rfl : descentFrom v leafFlag DP k lo len c pd sc = _)
        clear hdef
        by_cases hk : k < d
        · have hltP : 1 + (t.1 * d + k) < P.rounds := by
            rw [hPr]; have : (t.1 + 1) * d ≤ q * d := Nat.mul_le_mul_right d t.2
            rw [add_mul, one_mul] at this; omega
          let resp : PMF (List Bool × C.State) :=
            C.respond ⟨1 + (t.1 * d + k), hltP⟩ sc (if k = 0 then [] else [pd])
          have hone_step : ∀ (tc : Fin d → SizeCoin m) (lc : LeafCoin),
              execFrom k lo len c pd tc lc sc =
                resp.bind fun resP ↦
                  let tr' := stepSeqDesc K m
                    { ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd, flags := fl }
                    resP.1 (tc ⟨k, hk⟩)
                  P.runFrom v unitPMF C (1 + (t.1 * d + (k + 1)))
                    (tr', Function.update coins t (tc, lc)) resP.2 := fun tc lc ↦ by
            by_cases h0 : k = 0
            · subst h0
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hk0_inv rfl
              simp only [execFrom, ↓reduceIte, afterSend, Function.update_self, resp, add_zero,
                zero_add]
            · simp only [execFrom, h0, ↓reduceIte, resp]
              have hne0 : 1 + (t.1 * d + k) ≠ 0 := by omega
              have hdm := hdiv_mod t.1 k hk
              have ht_fin : (⟨(t.1 * d + k) / d,
                  Nat.div_lt_of_lt_mul (by rw [mul_comm d q]; rw [hPr] at hltP; omega)⟩ : Fin q) =
                  t := Fin.ext hdm.1
              refine (P.runFrom_lt v unitPMF C hltP _ _).trans ?_
              dsimp only [P]
              simp only [seqDescentFixed_vSend_ne_zero hne0,
                seqDescentFixed_vRecv_ne_zero hne0,
                hd_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd,
                ↓reduceDIte, Nat.add_sub_cancel_left, hdm.2, h0, OracleProg.eval_ret, PMF.pure_bind,
                ht_fin, Function.update_self,
                show 1 + (t.1 * d + k) + 1 = 1 + (t.1 * d + (k + 1)) by omega]
          simp_rw [hone_step]
          have hswap : ((iidSamples (sizeCoinPMF m) d).bind fun tc ↦
              leafLaw.bind fun lc ↦ resp.bind fun resP ↦
                P.runFrom v unitPMF C (1 + (t.1 * d + (k + 1)))
                  (stepSeqDesc K m
                    { ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd, flags := fl }
                    resP.1 (tc ⟨k, hk⟩), Function.update coins t (tc, lc)) resP.2) =
              resp.bind fun resP ↦ (iidSamples (sizeCoinPMF m) d).bind fun tc ↦
                leafLaw.bind fun lc ↦
                  P.runFrom v unitPMF C (1 + (t.1 * d + (k + 1)))
                    (stepSeqDesc K m
                      { ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd,
                        flags := fl } resP.1 (tc ⟨k, hk⟩),
                      Function.update coins t (tc, lc)) resP.2 :=
            (pmf_bind_congr _ fun _ _ ↦ PMF.bind_comm _ _ _).trans (PMF.bind_comm _ _ _)
          rw [hswap, descentFrom_lt _ _ _ hk]
          simp only [DP, mkDescProver, PMF.bind_map, Function.comp_def, PMF.bind_bind]
          refine pmf_bind_congr _ fun resP _ ↦ ?_
          have hzero_bind : ∀ (G : (Fin d → SizeCoin m) → LeafCoin → PMF Bool),
              (∀ tc lc, G tc lc = PMF.pure false) →
              ((iidSamples (sizeCoinPMF m) d).bind fun tc ↦ leafLaw.bind fun lc ↦ G tc lc) =
                PMF.pure false := fun G hG ↦ by
            simp_rw [hG]
            have h1 : leafLaw.bind (fun _ ↦ PMF.pure false) = PMF.pure false := by
              ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            simp_rw [h1]
            ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          let tr₀ : SeqDescTrack :=
            { ok := true, W := W, lo := lo, len := len, c := c, prevDir := pd, flags := fl }
          by_cases h2 : 2 ≤ len
          · have h2b : 2 ≤ len ∧ len ≤ m := ⟨h2, by omega⟩
            simp only [stepSeqDesc_of_ok_ge K m (tr := tr₀) rfl h2b, tr₀, h2, ↓reduceDIte]
            cases hdec : decodeScorePair K m resP.1 with
            | none =>
              have hnv : validScoreSplit K len c (K * m + 1) 0 = false := by
                simp only [validScoreSplit_eq_false_iff, not_and]
                intro hle
                have : K * (len / 2) ≤ K * m := Nat.mul_le_mul_left K (by omega)
                omega
              simp only [hnv, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
              exact hzero_bind _ fun tc lc ↦
                hrej_false v C (1 + (t.1 * d + (k + 1))) _ _ resP.2 (by omega) rfl
            | some pr =>
              rcases pr with ⟨cL, cR⟩
              dsimp only
              by_cases hvs : validScoreSplit K len c cL.1 cR.1 = true
              · simp only [hvs, ↓reduceIte, PMF.bind_bind]
                have hvs' := hvs
                rw [validScoreSplit_eq_true_iff] at hvs'
                obtain ⟨hcL, hcR, _⟩ := hvs'
                have hpow' : len ≤ 2 * 2 ^ (d - (k + 1)) := by
                  have : d - k = d - (k + 1) + 1 := by omega
                  rw [← hrk, this, pow_succ'] at hpow; exact hpow
                rw [iidSamples_bind_coord (sizeCoinPMF m) ⟨k, hk⟩]
                have hpull : ((iidSamples (sizeCoinPMF m) d).bind fun tc ↦
                    (sizeCoinPMF m).bind fun u ↦ leafLaw.bind fun lc ↦
                      P.runFrom v unitPMF C (1 + (t.1 * d + (k + 1)))
                        (if decide ((u ⟨len - 1, by omega⟩).1 < len / 2) = true then
                           { ok := true, W := W, lo := lo, len := len / 2, c := cL.1,
                             prevDir := true, flags := fl }
                         else
                           { ok := true, W := W, lo := lo + len / 2, len := len - len / 2,
                             c := cR.1, prevDir := false, flags := fl },
                         Function.update coins t (Function.update tc ⟨k, hk⟩ u, lc)) resP.2) =
                    (splitDirPMF len hlen).bind fun dir ↦
                      (iidSamples (sizeCoinPMF m) d).bind fun tc ↦ leafLaw.bind fun lc ↦
                        if dir then execFrom (k + 1) lo (len / 2) cL.1 true tc lc resP.2
                        else execFrom (k + 1) (lo + len / 2) (len - len / 2) cR.1 false
                          tc lc resP.2 := by
                  rw [PMF.bind_comm, ← sizeCoinPMF_map_splitDir (m := m) hlen (by omega),
                    PMF.bind_map]
                  dsimp only [Function.comp_def]
                  refine pmf_bind_congr _ fun u _ ↦ pmf_bind_congr _ fun tc _ ↦
                    pmf_bind_congr _ fun lc _ ↦ ?_
                  cases decide ((u ⟨len - 1, by omega⟩).1 < len / 2)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    simpa only [execFrom, Nat.succ_ne_zero, ↓reduceIte] using
                      hexec_no_k hk (k + 1) (by omega) (by omega) (lo + len / 2) (len - len / 2)
                        cR.1 false tc lc u resP.2
                  · simp only [↓reduceIte]
                    simpa only [execFrom, Nat.succ_ne_zero, ↓reduceIte] using
                      hexec_no_k hk (k + 1) (by omega) (by omega) lo (len / 2) cL.1 true
                        tc lc u resP.2
                simp only [Function.update_self]
                rw [hpull]
                refine pmf_bind_congr _ fun dir _ ↦ ?_
                cases dir
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ihk _ (by omega) (k + 1) rfl (lo + len / 2) (len - len / 2) cR.1 false
                    resP.2 (by omega) (by omega) (by omega) (by omega) hcR (by omega)
                · simp only [↓reduceIte]
                  exact ihk _ (by omega) (k + 1) rfl lo (len / 2) cL.1 true resP.2
                    (by omega) (by omega) (by omega) (by omega) hcL (by omega)
              · simp only [hvs, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
                exact hzero_bind _ fun tc lc ↦
                  hrej_false v C (1 + (t.1 * d + (k + 1))) _ _ resP.2 (by omega) rfl
          · have h1 : len = 1 := by omega
            have hn2b : ¬(2 ≤ len ∧ len ≤ m) := fun h ↦ h2 h.1
            simp only [stepSeqDesc_of_ok_not_ge K m (tr := tr₀) rfl hn2b, tr₀, h2, ↓reduceDIte]
            cases decodeScorePair K m resP.1 <;>
              simpa only [execFrom, Nat.succ_ne_zero, ↓reduceIte] using
                ihk _ (by omega) (k + 1) rfl lo len c true resP.2 (by omega) hlen hhi
                  (by rw [h1]; exact Nat.one_le_pow _ 2 (by norm_num)) hc (by omega)
        · have hkeq : k = d := by omega
          subst hkeq
          have hlen1 : len = 1 := by rw [← hrk, Nat.sub_self, pow_zero] at hpow; omega
          subst hlen1
          have hl : lo < m ∧ c ≤ K := ⟨by omega, by simpa using hc⟩
          have hd0 : d ≠ 0 := by omega
          rw [descentFrom_ge _ _ _ (lt_irrefl d)]
          simp only [hl, and_self, ↓reduceDIte, PMF.bind_map, Function.comp_def,
            execFrom, hd0, ↓reduceIte,
            show 1 + (t.1 * d + d) = 1 + (t.1 + 1) * d by rw [add_mul, one_mul],
            hleaf_trans v C t W fl lo c pd _ sc hl.1 hl.2, Function.update_self,
            hpost_indep v C t W _ coins _ sc, leafFlag]
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    dsimp only [oneLaw]
    rw [PMF.bind_bind]
    refine (pmf_bind_congr _ fun tc _ ↦ PMF.bind_map _ _ _).trans ?_
    exact hlev 0 0 m W true sc₀ (Nat.zero_le d) hm (by omega)
      (by simpa using Nat.le_pow_clog Nat.one_lt_two m) hW (fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩)
  have hcomp := seqDescentFixed_complexity (q := q) hm2 σ ε_c a θ leafLaw leafCmp
  refine ⟨rfl, hd, hcomp.2.2.1, hcomp.2.2.2.1, hcomp.2.2.2.2.1, hcomp.2.2.2.2.2.1,
    hcomp.2.2.2.2.2.2, ?_, ?_⟩
  · -- 6. Completeness via `hcouple` + `one_convex_descent` + `seqRun_flagCount_gt_le`!
    intro v p p_hi τ hp0 hτ hθ hwin hrate
    set W := ∑ j : Fin m, (p j).1
    have hW_le : W ≤ K * m := hsum_le_Km p
    have hW_pass : |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - σ| ≤ ε_c + a := by
      have : (W : ℝ) / ((K : ℝ) * (m : ℝ)) = (∑ j : Fin m, scoreVal (p j)) / (m : ℝ) :=
        (sum_scoreVal_div_eq p).symm
      rwa [this]
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let honFlag : PMF Bool :=
      (Cslib.Probability.PMF.uniformOfFintype (Fin m)).bind fun j ↦ leafFlag (p j) (v j)
    let C := P.honestStrategy p unitPMF
    -- For every `t : Fin q` and any `pst : ℕ × ℕ`, `descentFrom` on `mkDescProver C t (some p,
    -- pst)`
    -- maps `(r.1, r.2.1)` to `honFlag.map (true, ·)` and always ends with `r.2.2.1 = some p`.
    have hhon_one : ∀ (t : Fin q) (pst : ℕ × ℕ) (f : Bool → PMF Bool),
        (descentFrom v leafFlag (mkDescProver C t (some p, pst)) 0 0 m W true (some p, pst)).bind
          (fun res ↦ if res.1 ∧ res.2.2.1 = some p then f res.2.1 else PMF.pure false) =
        honFlag.bind f := by
      intro t pst f
      have hsync2 : ∀ (k lo len : ℕ) (pd : Bool) (pst₁ : ℕ × ℕ),
          k ≤ d → 0 < len → lo + len ≤ m →
          (if k = 0 then (0, m) = (lo, len)
           else (if 2 ≤ pst₁.2 then
             if pd then (pst₁.1, pst₁.2 / 2) else (pst₁.1 + pst₁.2 / 2, pst₁.2 - pst₁.2 / 2)
             else pst₁) = (lo, len)) →
          (descentFrom v leafFlag (mkDescProver C t (some p, pst)) k lo len
            (intervalScoreSum p lo len) pd (some p, pst₁)).map
            (fun r ↦ (r.1, r.2.1, decide (r.2.2.1 = some p))) =
          (descentFrom v leafFlag (honestDescentProver d p) k lo len
            (intervalScoreSum p lo len) pd (if k = 0 then (0, m) else pst₁)).map
            (fun r ↦ (r.1, r.2.1, true)) := by
        intro k
        induction hrk : d - k using Nat.strong_induction_on generalizing k with
        | _ _ ihk =>
          intro lo len pd pst₁ hkd hlen hhi hsy
          by_cases hk : k < d
          · erw [descentFrom_lt _ _ _ hk, descentFrom_lt _ _ _ hk]
            have hdm := hdiv_mod t.1 k hk
            have hne0 : 1 + (t.1 * d + k) ≠ 0 := by omega
            have hcL : intervalScoreSum p lo (len / 2) ≤ K * m :=
              (intervalScoreSum_le p _ _).trans (Nat.mul_le_mul_left K (by omega))
            have hcR : intervalScoreSum p (lo + len / 2) (len - len / 2) ≤ K * m :=
              (intervalScoreSum_le p _ _).trans (Nat.mul_le_mul_left K (by omega))
            have hcb : intervalScoreSum p lo (len / 2) ≤ K * m ∧
                intervalScoreSum p (lo + len / 2) (len - len / 2) ≤ K * m := ⟨hcL, hcR⟩
            have hsp1 : (mkDescProver C t (some p, pst)).split ⟨k, hk⟩ (some p, pst₁) pd =
                PMF.pure ((intervalScoreSum p lo (len / 2),
                  intervalScoreSum p (lo + len / 2) (len - len / 2)), (some p, (lo, len))) := by
              dsimp only [mkDescProver, C, P]
              erw [OracleProtocol.honestStrategy_respond]
              dsimp only
              rw [seqDescentFixed_pRespond_ne_zero hne0]
              simp only [hd_eq, Nat.add_sub_cancel_left, hdm.2]
              by_cases h0 : k = 0
              · simp only [h0, ↓reduceIte] at hsy ⊢
                cases hsy
                simp only [Nat.zero_add] at hcb
                simp only [Nat.zero_add, hcb, and_self, ↓reduceDIte, OracleProg.eval_ret]
                erw [PMF.pure_map, (encodeScorePair_spec K m _).2]; rfl
              · simp only [h0, ↓reduceIte] at hsy ⊢
                simp only [hsy, hcb, and_self, ↓reduceDIte, OracleProg.eval_ret]
                erw [PMF.pure_map, (encodeScorePair_spec K m _).2]; rfl
            have hsp2 : (honestDescentProver d p).split ⟨k, hk⟩
                (if k = 0 then (0, m) else pst₁) pd =
                PMF.pure ((intervalScoreSum p lo (len / 2),
                  intervalScoreSum p (lo + len / 2) (len - len / 2)), (lo, len)) := by
              erw [honestDescentProver_split]; dsimp only
              by_cases h0 : k = 0
              · simp only [h0, ↓reduceIte] at hsy ⊢; cases hsy; rfl
              · simp only [h0, ↓reduceIte] at hsy ⊢
                cases h2p : decide (2 ≤ pst₁.2) <;>
                  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h2p <;>
                  cases pd <;> simp only [h2p, Bool.false_eq_true, ↓reduceIte] at hsy ⊢ <;>
                  cases hsy <;> rfl
            simp only [hsp1, hsp2]
            by_cases h2 : 2 ≤ len
            · have hvs : validScoreSplit K len (intervalScoreSum p lo len)
                  (intervalScoreSum p lo (len / 2))
                  (intervalScoreSum p (lo + len / 2) (len - len / 2)) = true := by
                rw [validScoreSplit_eq_true_iff]
                exact ⟨intervalScoreSum_le p _ _, intervalScoreSum_le p _ _,
                  (intervalScoreSum_split p lo len (len / 2) (Nat.div_le_self len 2)).symm⟩
              simp only [h2, ↓reduceDIte]
              refine (congrArg (PMF.map _) (PMF.pure_bind _ _)).trans
                (Eq.trans ?_ (congrArg (PMF.map _) (PMF.pure_bind _ _)).symm)
              simp only [hvs, ↓reduceIte, PMF.map_bind]
              refine pmf_bind_congr _ fun dir _ ↦ ?_
              cases dir
              · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero] using
                  ihk _ (by omega) (k + 1) rfl (lo + len / 2) (len - len / 2) false (lo, len)
                    (by omega) (by omega) (by omega) (by simp [h2])
              · simpa only [↓reduceIte, Nat.succ_ne_zero] using
                  ihk _ (by omega) (k + 1) rfl lo (len / 2) true (lo, len)
                    (by omega) (by omega) (by omega) (by simp [h2])
            · simp only [h2, ↓reduceDIte]
              refine (congrArg (PMF.map _) (PMF.pure_bind _ _)).trans
                (Eq.trans ?_ (congrArg (PMF.map _) (PMF.pure_bind _ _)).symm)
              simpa only [Nat.succ_ne_zero, ↓reduceIte] using
                ihk _ (by omega) (k + 1) rfl lo len true (lo, len)
                  (by omega) hlen hhi (by simp [h2])
          · erw [descentFrom_ge _ _ _ hk, descentFrom_ge _ _ _ hk]
            by_cases hl : lo < m ∧ intervalScoreSum p lo len ≤ K
            · simp only [hl, and_self, ↓reduceDIte, PMF.map_comp, Function.comp_def, decide_true]
            · simp only [hl, ↓reduceDIte, PMF.pure_map, decide_true]
      have h0eq : (descentFrom v leafFlag (mkDescProver C t (some p, pst)) 0 0 m W true
            (some p, pst)).map (fun r ↦ (r.1, r.2.1, decide (r.2.2.1 = some p))) =
          honFlag.map (fun z ↦ (true, z, true)) := by
        have h1 := hsync2 0 0 m true pst (Nat.zero_le d) hm (by omega) (by simp)
        rw [intervalScoreSum_full] at h1
        have hocd := (one_convex_descent hm hK v leafFlag (fun _ ↦ 0) le_rfl zero_le_one
          (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ _ ↦ by ring_nf; exact le_rfl)
          (fun _ _ ↦ ENNReal.toReal_nonneg)).2.2.1 p
        have h2 : (descentFrom v leafFlag (honestDescentProver d p) 0 0 m W true
              ((0, m) : ℕ × ℕ)).map (fun r ↦ (r.1, r.2.1, true)) =
            ((descentFrom v leafFlag (honestDescentProver d p) 0 0 m W true
              ((0, m) : ℕ × ℕ)).map (fun r ↦ (r.1, r.2.1))).map (fun q ↦ (q.1, q.2, true)) := by
          rw [PMF.map_comp]; rfl
        simp only [↓reduceIte] at h1
        rw [h1, h2, hocd, PMF.map_bind]
        dsimp only [honFlag]; rw [PMF.map_bind]
        refine pmf_bind_congr _ fun j _ ↦ ?_
        rw [PMF.map_comp]; rfl
      let g : Bool × Bool × Bool → PMF Bool := fun q ↦
        if q.1 = true ∧ q.2.2 = true then f q.2.1 else PMF.pure false
      calc (descentFrom v leafFlag (mkDescProver C t (some p, pst)) 0 0 m W true
              (some p, pst)).bind
              (fun r ↦ if r.1 ∧ r.2.2.1 = some p then f r.2.1 else PMF.pure false)
          = ((descentFrom v leafFlag (mkDescProver C t (some p, pst)) 0 0 m W true
              (some p, pst)).map (fun r ↦ (r.1, r.2.1, decide (r.2.2.1 = some p)))).bind g := by
            rw [PMF.bind_map]; exact pmf_bind_congr _ fun r _ ↦ by simp [g]
        _ = (honFlag.map (fun z ↦ (true, z, true))).bind g := by rw [h0eq]
        _ = honFlag.bind f := by rw [PMF.bind_map]; rfl
    -- Backward induction on `q - s`: `(iidSamples oneLaw q).bind (postDescent s W fl · (some p,
    -- pst))`
    -- equals `(seqRun (fun _ _ ↦ honFlag) (q - s)).map (fun h ↦ decide ((fl + flagCount id h) ≤
    -- θ))`!
    have hhon_seq : ∀ (s fl : ℕ), s ≤ q → ∀ pst : ℕ × ℕ,
        ((iidSamples oneLaw q).bind fun coins ↦ postDescent v C s W fl coins (some p, pst)) =
          (seqRun (fun _ _ ↦ honFlag) (q - s)).map
            fun h ↦ decide (((fl + flagCount id h : ℕ) : ℝ) ≤ θ) := by
      intro s
      induction hrs : q - s using Nat.strong_induction_on generalizing s with
      | _ _ ihs =>
        intro fl hsq pst
        by_cases hts : s < q
        · set tf : Fin q := ⟨s, hts⟩
          have hstep : ((iidSamples oneLaw q).bind fun coins ↦
              postDescent v C s W fl coins (some p, pst)) =
              honFlag.bind fun z ↦
                (seqRun (fun _ _ ↦ honFlag) (q - (s + 1))).map
                  fun h ↦ decide (((fl + (if z then 1 else 0) + flagCount id h : ℕ) : ℝ) ≤ θ) := by
            simp only [postDescent, hts, ↓reduceDIte]
            rw [iidSamples_bind_coord oneLaw tf]
            refine (pmf_bind_congr _ fun coins _ ↦
              hcouple v C tf W fl hW_le coins (some p, pst)).trans ?_
            rw [PMF.bind_comm]
            -- Split on `res.2.2.1 = some p` (which holds a.s. under honest prover!).
            have hrew : ∀ res : Bool × Bool × C.State,
                ((iidSamples oneLaw q).bind fun coins ↦
                  if res.1 = true then
                    postDescent v C (s + 1) W (fl + if res.2.1 then 1 else 0) coins res.2.2
                  else PMF.pure false) =
                if res.1 = true ∧ res.2.2.1 = some p then
                  (seqRun (fun _ _ ↦ honFlag) (q - (s + 1))).map
                    fun h ↦ decide (((fl + (if res.2.1 then 1 else 0) +
                      flagCount id h : ℕ) : ℝ) ≤ θ)
                else
                  if res.1 = true then
                    (iidSamples oneLaw q).bind fun coins ↦
                      postDescent v C (s + 1) W (fl + if res.2.1 then 1 else 0) coins res.2.2
                  else PMF.pure false := fun res ↦ by
              by_cases h1 : res.1 = true
              · by_cases h2 : res.2.2.1 = some p
                · have hsp : res.2.2 = (some p, res.2.2.2) := Prod.ext h2 rfl
                  simp only [h1, h2, and_self, ↓reduceIte]
                  rw [hsp]
                  exact ihs _ (by omega) (s + 1) rfl _ (by omega) res.2.2.2
                · simp [h1, h2]
              · simp only [h1, Bool.false_eq_true, false_and, ↓reduceIte]
                ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            refine (pmf_bind_congr _ fun res _ ↦ hrew res).trans ?_
            -- Support of honest `descentFrom` always has `res.1 = true ∧ res.2.2.1 = some p`.
            have hsupp : ((descentFrom v leafFlag (mkDescProver C tf (some p, pst)) 0 0 m W true
                (some p, pst)).bind fun res ↦
                  if res.1 = true ∧ res.2.2.1 = some p then
                    (seqRun (fun _ _ ↦ honFlag) (q - (s + 1))).map
                      fun h ↦ decide (((fl + (if res.2.1 then 1 else 0) +
                        flagCount id h : ℕ) : ℝ) ≤ θ)
                  else if res.1 = true then
                    (iidSamples oneLaw q).bind fun coins ↦
                      postDescent v C (s + 1) W (fl + if res.2.1 then 1 else 0) coins res.2.2
                  else PMF.pure false) =
                (descentFrom v leafFlag (mkDescProver C tf (some p, pst)) 0 0 m W true
                  (some p, pst)).bind fun res ↦
                  if res.1 = true ∧ res.2.2.1 = some p then
                    (seqRun (fun _ _ ↦ honFlag) (q - (s + 1))).map
                      fun h ↦ decide (((fl + (if res.2.1 then 1 else 0) +
                        flagCount id h : ℕ) : ℝ) ≤ θ)
                  else PMF.pure false := by
              refine pmf_bind_congr _ fun res hmem ↦ ?_
              by_cases hc : res.1 = true ∧ res.2.2.1 = some p
              · simp [hc]
              · exfalso
                have hprob1 := congrArg (fun μ : PMF Bool ↦ μ true)
                  (hhon_one tf pst fun _ ↦ PMF.pure true)
                have hrhs1 : (honFlag.bind fun _ ↦ PMF.pure true) true = 1 := by
                  simp only [PMF.bind_apply, PMF.pure_apply_self, mul_one, PMF.tsum_coe]
                rw [hrhs1, PMF.bind_apply] at hprob1
                classical
                let μd := descentFrom v leafFlag (mkDescProver C tf (some p, pst)) 0 0 m W true
                  (some p, pst)
                have hpf : (PMF.pure false true : ℝ≥0∞) = 0 := by simp [PMF.pure_apply]
                have hpos : μd res ≠ 0 := (PMF.mem_support_iff _ _).mp hmem
                have hle_sum : (∑' r, μd r *
                    ((if r.1 = true ∧ r.2.2.1 = some p then
                        PMF.pure true else PMF.pure false) true)) + μd res ≤ ∑' r, μd r := by
                  have hsing : μd res = ∑' r, if r = res then μd r else 0 :=
                    (tsum_ite_eq res _).symm
                  rw [hsing, ← tsum_add]
                  refine CompleteLattice.summable.tsum_le_tsum (fun r ↦ ?_) CompleteLattice.summable
                  by_cases hrr : r = res
                  · subst hrr; simp [hc, hpf]
                  · simp only [hrr, ↓reduceIte, add_zero]
                    split_ifs <;> simp [hpf]
                rw [hprob1, μd.tsum_coe] at hle_sum
                have h0 : μd res = 0 := by
                  have h1 : (1 : ℝ≥0∞) + μd res ≤ 1 + 0 := by simpa using hle_sum
                  exact le_zero_iff.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h1)
                exact hpos h0
            rw [hsupp]
            exact hhon_one tf pst fun z ↦
              (seqRun (fun _ _ ↦ honFlag) (q - (s + 1))).map
                fun h ↦ decide (((fl + (if z then 1 else 0) + flagCount id h : ℕ) : ℝ) ≤ θ)
          rw [hstep]
          -- `seqRun (k + 1)` with i.i.d. step `honFlag` splits off the FIRST coin too!
          set r := q - (s + 1)
          have hqr : q - s = r + 1 := by omega
          rw [← hrs, hqr]
          clear hstep hqr hrs ihs
          induction r generalizing fl with
          | zero =>
            simp only [seqRun_succ, seqRun_zero, PMF.pure_bind, PMF.pure_map, PMF.map_comp,
              Function.comp_def, flagCount_snoc, flagCount_zero, zero_add, add_zero, id_eq]
            rfl
          | succ r _ =>
            have hrhs : (seqRun (fun _ _ ↦ honFlag) (r + 1 + 1)).map
                (fun h ↦ decide (((fl + flagCount id h : ℕ) : ℝ) ≤ θ)) =
                honFlag.bind fun z' ↦ (seqRun (fun _ _ ↦ honFlag) (r + 1)).map
                  fun h ↦ decide (((fl + (if z' then 1 else 0) + flagCount id h : ℕ) : ℝ) ≤ θ) := by
              rw [seqRun_succ, PMF.map_bind]
              have hpmf_map : ∀ {α β : Type} (g : α → β) (μ : PMF α),
                  μ.map g = μ.bind fun x ↦ PMF.pure (g x) := fun g μ ↦ by
                ext b; simp [PMF.map_apply, PMF.bind_apply, PMF.pure_apply]
              have hmap_eq : ∀ h : Fin (r + 1) → Bool,
                  (PMF.map (fun h' ↦ decide (((fl + flagCount id h' : ℕ) : ℝ) ≤ θ))
                    (honFlag.map (Fin.snoc h))) =
                  honFlag.bind fun z' ↦ PMF.pure
                    (decide (((fl + (if z' then 1 else 0) + flagCount id h : ℕ) : ℝ) ≤ θ)) :=
                fun h ↦ by
                  rw [PMF.map_comp, hpmf_map]
                  refine pmf_bind_congr _ fun z' _ ↦ ?_
                  dsimp only [Function.comp_def]
                  rw [flagCount_snoc, id_eq,
                    show fl + (flagCount id h + if z' then 1 else 0) =
                      fl + (if z' then 1 else 0) + flagCount id h by omega]
              refine (pmf_bind_congr _ fun h _ ↦ hmap_eq h).trans ?_
              rw [PMF.bind_comm]
              exact pmf_bind_congr _ fun z' _ ↦ (hpmf_map _ _).symm
            exact hrhs.symm
        · have hsq_eq : s = q := by omega
          subst hsq_eq
          have h0n : s - s = 0 := Nat.sub_self s
          rw [h0n] at hrs; subst hrs
          simp only [postDescent, lt_irrefl, ↓reduceDIte, seqRun_zero,
            PMF.pure_map, flagCount_zero, add_zero]
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    -- Connect `P.runAgainst v unitPMF C` to `postDescent v C 0 W 0 coins (some p, (0, m))`.
    have hrun_hon : P.runAgainst v unitPMF C =
        (seqRun (fun _ _ ↦ honFlag) q).map
          fun h ↦ decide ((flagCount id h : ℝ) ≤ θ) := by
      have h0lt : 0 < P.rounds := by rw [hPr]; omega
      have hr0 : ∀ coins : Fin q → OneDescCoins m LeafCoin,
          P.runFrom v unitPMF C 0
            ({ ok := false, W := 0, lo := 0, len := m, c := 0, prevDir := true, flags := 0 }, coins)
            (none, (0, m)) =
          postDescent v C 0 W 0 coins (some p, (0, m)) := fun coins ↦ by
        have hW_le' : ∑ j : Fin m, (p j).1 ≤ K * m := hW_le
        have hW_pass' : |((∑ j : Fin m, (p j).1 : ℕ) : ℝ) / ((K : ℝ) * (m : ℝ)) - σ| ≤
            ε_c + a := hW_pass
        refine (P.runFrom_honest_lt v p unitPMF h0lt _ _).trans ?_
        dsimp only [P, C]
        rw [seqDescentFixed_vSend_zero rfl]
        simp only [OracleProg.eval_ret, PMF.pure_bind]
        rw [seqDescentFixed_pRespond_zero rfl]
        simp only [OracleProg.eval_andThen, OracleProg.eval_queryVec, PMF.pure_bind,
          hW_le', ↓reduceDIte, OracleProg.eval_ret]
        rw [seqDescentFixed_vRecv_zero rfl]
        simp only [decodeFin_encodeFin, hW_pass', ↓reduceIte]
        by_cases hqp : 0 < q
        · have h1lt : 1 < P.rounds := by
            rw [hPr]; have : 1 * d ≤ q * d := Nat.mul_le_mul_right d hqp; omega
          have hdm0 := hdiv_mod 0 0 hd; simp only [zero_mul, add_zero] at hdm0
          simp only [postDescent, hqp, ↓reduceDIte, afterSend, zero_mul, add_zero]
          refine (P.runFrom_lt v unitPMF C h1lt _ _).trans ?_
          dsimp only [P, C]
          rw [seqDescentFixed_vSend_ne_zero one_ne_zero]
          simp only [seqDescentFixed_vRecv_ne_zero one_ne_zero, hd_eq, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, hd, ↓reduceDIte, Nat.sub_self, hdm0.1, hdm0.2,
            lt_irrefl, false_and, OracleProg.eval_ret, PMF.pure_bind]
          rfl
        · have hq0 : q = 0 := by omega
          have h1ge : ¬(1 < P.rounds) := by rw [hPr, hq0]; omega
          simp only [postDescent, hqp, ↓reduceDIte]
          refine (P.runFrom_ge v unitPMF C h1ge _ _).trans ?_
          dsimp only [P]; rw [seqDescentFixed_vDecide]; simp [hqp, OracleProg.eval_ret]
      rw [P.runAgainst_honestStrategy_eq_bind]
      dsimp only [P]
      rw [seqDescentFixed_vInit, PMF.bind_map]
      simp_rw [PMF.pure_bind]
      refine (pmf_bind_congr _ fun coins _ ↦ hr0 coins).trans ?_
      simpa using hhon_seq 0 0 (Nat.zero_le q) (0, m)
    -- Apply adapted Bernstein upper tail `seqRun_flagCount_gt_le`!
    have hhon_rate : (honFlag.toOuterMeasure {z | id z = true}).toReal ≤ p_hi := by
      have : {z : Bool | id z = true} = {true} := by ext z; cases z <;> simp
      rw [this, ← pmf_bool_true_eq_outerMeasure]
      dsimp only [honFlag]
      rw [PMF.bind_apply, tsum_fintype (L := .unconditional _),
        ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)]
      simpa only [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div, ← sum_div]
        using hrate
    have hbern := seqRun_flagCount_gt_le (fun _ _ ↦ honFlag) id (q := q) hp0 hτ
      (fun _ _ _ _ ↦ hhon_rate)
    rw [P.honestAcceptProb_eq_outerMeasure, hrun_hon, PMF.toOuterMeasure_map_apply]
    have hcompl : (fun h : Fin q → Bool ↦ decide ((flagCount id h : ℝ) ≤ θ)) ⁻¹' {true} =
        {h : Fin q → Bool | θ < (flagCount id h : ℝ)}ᶜ := by
      ext h; simp [not_lt]
    rw [hcompl, pmf_prob_compl]
    have hmono : ((seqRun (fun _ _ ↦ honFlag) q).toOuterMeasure
        {h | θ < (flagCount id h : ℝ)}).toReal ≤
        ((seqRun (fun _ _ ↦ honFlag) q).toOuterMeasure
        {h | (q : ℝ) * (p_hi + τ) < (flagCount id h : ℝ)}).toReal :=
      pmf_prob_mono _ fun h (hh : θ < _) ↦ show (q : ℝ) * (p_hi + τ) < _ by linarith
    linarith
  · -- 7. Universal adaptive soundness via `hcouple` + `one_convex_descent` + Chernoff MGF!
    intro v ϕ p_lo τ hϕ0 hϕ1 hϕ_mono hϕ_conv hleaf hp_lo hτ hτp hθ hW_lb C
    refine chernoff_lower_of_mgf hp_lo hτ hτp hθ fun lam hlam ↦ ?_
    -- Backward MGF induction on `q - s` for any `W ≤ K * m` passing the window check!
    have hpost_mgf : ∀ {W : ℕ}, W ≤ K * m →
        p_lo ≤ ϕ |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j : Fin m, scoreVal (v j)) / (m : ℝ)| →
        ∀ (s fl : ℕ), s ≤ q → ∀ sc : C.State,
          (((iidSamples oneLaw q).bind fun coins ↦
            postDescent v C s W fl coins sc) true).toReal ≤
          Real.exp (lam * (θ - (fl : ℝ))) *
            Real.exp (-(((q - s : ℕ) : ℝ) * p_lo * (1 - Real.exp (-lam)))) := by
      intro W hW hWϕ s
      induction hrs : q - s using Nat.strong_induction_on generalizing s with
      | _ _ ihs =>
        intro fl hsq sc
        by_cases hts : s < q
        · set tf : Fin q := ⟨s, hts⟩
          simp only [postDescent, hts, ↓reduceDIte]
          rw [iidSamples_bind_coord oneLaw tf,
            show ((iidSamples oneLaw q).bind fun coins ↦
              oneLaw.bind fun oc ↦ afterSend v C tf W fl (Function.update coins tf oc) sc) =
              (iidSamples oneLaw q).bind fun coins ↦
                (descentFrom v leafFlag (mkDescProver C tf sc) 0 0 m W true sc).bind fun res ↦
                  if res.1 = true then
                    postDescent v C (tf.1 + 1) W (fl + if res.2.1 = true then 1 else 0)
                      coins res.2.2
                  else PMF.pure false from
              pmf_bind_congr _ fun coins _ ↦ hcouple v C tf W fl hW coins sc,
            PMF.bind_comm]
          let μd := descentFrom v leafFlag (mkDescProver C tf sc) 0 0 m W true sc
          let μz : PMF Bool := μd.map fun r ↦ r.2.1
          -- Conditional bound given outcome `res = (ok', z, sc')` of descent `s`:
          have hcond_le : ∀ res : Bool × Bool × C.State,
              (((iidSamples oneLaw q).bind fun coins ↦
                if res.1 = true then
                  postDescent v C (s + 1) W (fl + if res.2.1 then 1 else 0) coins res.2.2
                else PMF.pure false) true).toReal ≤
              Real.exp (lam * (θ - (fl : ℝ))) *
                Real.exp (-(((q - (s + 1) : ℕ) : ℝ) * p_lo * (1 - Real.exp (-lam)))) *
                Real.exp (-lam * if res.2.1 = true then 1 else 0) := fun res ↦ by
            by_cases hok : res.1 = true
            · simp only [hok, ↓reduceIte]
              refine (ihs _ (by omega) (s + 1) rfl (fl + if res.2.1 then 1 else 0)
                (by omega) res.2.2).trans_eq ?_
              have hcast : ((fl + if res.2.1 = true then 1 else 0 : ℕ) : ℝ) =
                  (fl : ℝ) + if res.2.1 = true then 1 else 0 := by cases res.2.1 <;> simp
              rw [hcast, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            · simp only [hok, Bool.false_eq_true, ↓reduceIte]
              have h0 : ((iidSamples oneLaw q).bind fun _ ↦ PMF.pure false) = PMF.pure false := by
                ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
              have hpf : (PMF.pure false true : ℝ≥0∞) = 0 := by simp [PMF.pure_apply]
              rw [h0, hpf, ENNReal.toReal_zero]; positivity
          -- Integrate `hcond_le` over `res ~ μd` in `ℝ≥0∞` (avoiding `Fintype C.State`!).
          set B : ℝ := Real.exp (lam * (θ - (fl : ℝ))) *
            Real.exp (-(((q - (s + 1) : ℕ) : ℝ) * p_lo * (1 - Real.exp (-lam))))
          have hB_pos : 0 < B := by dsimp [B]; positivity
          have henn : (μd.bind fun res ↦ (iidSamples oneLaw q).bind fun coins ↦
              if res.1 = true then
                postDescent v C (s + 1) W (fl + if res.2.1 then 1 else 0) coins res.2.2
              else PMF.pure false) true ≤
              ENNReal.ofReal B *
                (μz false * ENNReal.ofReal 1 +
                  μz true * ENNReal.ofReal (Real.exp (-lam))) := by
            have h1 : (μd.bind fun res ↦ (iidSamples oneLaw q).bind fun coins ↦
                if res.1 = true then
                  postDescent v C (s + 1) W (fl + if res.2.1 then 1 else 0) coins res.2.2
                else PMF.pure false) true ≤
                ∑' res, μd res *
                  ENNReal.ofReal (B * Real.exp (-lam * if res.2.1 then 1 else 0)) := by
              rw [PMF.bind_apply]
              refine CompleteLattice.summable.tsum_le_tsum (fun res ↦ ?_) CompleteLattice.summable
              refine mul_le_mul_right ?_ (μd res)
              rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]
              exact ENNReal.ofReal_le_ofReal (hcond_le res)
            refine h1.trans_eq ?_
            have h2 : ∀ res : Bool × Bool × C.State,
                μd res * ENNReal.ofReal (B * Real.exp (-lam * if res.2.1 then 1 else 0)) =
                  ENNReal.ofReal B *
                    ((if false = res.2.1 then μd res else 0) * ENNReal.ofReal 1 +
                     (if true = res.2.1 then μd res else 0) *
                       ENNReal.ofReal (Real.exp (-lam))) := fun res ↦ by
              rw [ENNReal.ofReal_mul hB_pos.le, ← mul_assoc, mul_comm (μd res), mul_assoc]
              congr 1; cases res.2.1 <;> simp
            simp_rw [h2, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right]
            dsimp only [μz]; rw [PMF.map_apply, PMF.map_apply]
            congr 1; congr 1
            · congr 1; exact tsum_congr fun a ↦ by cases a.2.1 <;> simp
            · congr 1; exact tsum_congr fun a ↦ by cases a.2.1 <;> simp
          have hrhs_nt : ENNReal.ofReal B *
              (μz false * ENNReal.ofReal 1 + μz true * ENNReal.ofReal (Real.exp (-lam))) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top (μz.apply_ne_top _) ENNReal.ofReal_ne_top,
               ENNReal.mul_ne_top (μz.apply_ne_top _) ENNReal.ofReal_ne_top⟩)
          have hreal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hrhs_nt).mpr henn
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_pos.le,
            ENNReal.toReal_add (ENNReal.mul_ne_top (μz.apply_ne_top _) ENNReal.ofReal_ne_top)
              (ENNReal.mul_ne_top (μz.apply_ne_top _) ENNReal.ofReal_ne_top),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one,
            ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_one] at hreal
          have hzf : (μz false).toReal = 1 - (μz true).toReal := by
            have := pmf_sum_toReal μz; rw [Fintype.sum_bool] at this; linarith
          have hzt : p_lo ≤ (μz true).toReal := hWϕ.trans
            ((one_convex_descent hm hK v leafFlag ϕ hϕ0 hϕ1 hϕ_mono hϕ_conv hleaf).1
              hW (mkDescProver C tf sc) sc)
          have h1e : 0 ≤ 1 - Real.exp (-lam) := by
            linarith [Real.exp_le_one_iff.mpr (show -lam ≤ 0 by linarith)]
          have hstep_mgf : (μz false).toReal + (μz true).toReal * Real.exp (-lam) ≤
              Real.exp (-(p_lo * (1 - Real.exp (-lam)))) := by
            calc (μz false).toReal + (μz true).toReal * Real.exp (-lam)
                = 1 - (μz true).toReal * (1 - Real.exp (-lam)) := by rw [hzf]; ring
              _ ≤ -(p_lo * (1 - Real.exp (-lam))) + 1 := by
                  linarith [mul_le_mul_of_nonneg_right hzt h1e]
              _ ≤ Real.exp (-(p_lo * (1 - Real.exp (-lam)))) := Real.add_one_le_exp _
          refine hreal.trans ((mul_le_mul_of_nonneg_left hstep_mgf hB_pos.le).trans_eq ?_)
          dsimp [B]
          rw [mul_assoc, ← Real.exp_add, ← hrs,
            show (q - s : ℕ) = (q - (s + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]
          congr 2; ring
        · have hsq_eq : s = q := by omega
          subst s
          rw [Nat.sub_self] at hrs; subst hrs
          simp only [postDescent, lt_irrefl, ↓reduceDIte, Nat.cast_zero, zero_mul,
            neg_zero, Real.exp_zero, mul_one]
          have hconst : ((iidSamples oneLaw q).bind fun _ ↦ PMF.pure (decide ((fl : ℝ) ≤ θ))) =
              PMF.pure (decide ((fl : ℝ) ≤ θ)) := by
            ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [hconst]
          by_cases hfl : (fl : ℝ) ≤ θ
          · rw [decide_eq_true hfl, PMF.pure_apply_self, ENNReal.toReal_one]
            exact Real.one_le_exp (by nlinarith)
          · have hpf : (PMF.pure false true : ℝ≥0∞) = 0 := by simp [PMF.pure_apply]
            rw [decide_eq_false hfl, hpf, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
    -- Unfold round 0 of `P.runAgainst v unitPMF C` and apply `hpost_mgf` at `s = 0, fl = 0`!
    have h0lt : 0 < P.rounds := by rw [hPr]; omega
    let initTr : SeqDescTrack :=
      { ok := false, W := 0, lo := 0, len := m, c := 0, prevDir := true, flags := 0 }
    have hr0_comm : P.runAgainst v unitPMF C =
        C.init.bind fun sc₀ ↦ (C.respond ⟨0, h0lt⟩ sc₀ []).bind fun resP ↦
          (iidSamples oneLaw q).bind fun coins ↦
            match decodeFin (K * m + 1) resP.1 with
            | none => PMF.pure false
            | some W =>
              if |(W.1 : ℝ) / ((K : ℝ) * (m : ℝ)) - σ| ≤ ε_c + a then
                postDescent v C 0 W.1 0 coins resP.2
              else PMF.pure false := by
      have h1 : ∀ (coins : Fin q → OneDescCoins m LeafCoin) (sc₀ : C.State),
          P.runFrom v unitPMF C 0 (initTr, coins) sc₀ =
            (C.respond ⟨0, h0lt⟩ sc₀ []).bind fun resP ↦
              match decodeFin (K * m + 1) resP.1 with
              | none => PMF.pure false
              | some W =>
                if |(W.1 : ℝ) / ((K : ℝ) * (m : ℝ)) - σ| ≤ ε_c + a then
                  postDescent v C 0 W.1 0 coins resP.2
                else PMF.pure false := fun coins sc₀ ↦ by
        refine (P.runFrom_lt v unitPMF C h0lt _ _).trans ?_
        have hvs0 : P.vSend ⟨0, h0lt⟩ (initTr, coins) = .ret ([], (initTr, coins)) :=
          seqDescentFixed_vSend_zero rfl (initTr, coins)
        rw [hvs0, OracleProg.eval_ret, PMF.pure_bind]
        refine pmf_bind_congr _ fun resP _ ↦ ?_
        cases hdec : decodeFin (K * m + 1) resP.1 with
        | none =>
          have hvr : P.vRecv ⟨0, h0lt⟩ (initTr, coins) resP.1 = (initTr, coins) := by
            dsimp only [P, initTr]
            rw [seqDescentFixed_vRecv_zero rfl]; simp [hdec]
          rw [hvr]; exact hrej_false v C 1 initTr coins resP.2 le_rfl rfl
        | some W =>
          dsimp only
          by_cases hpass : |(W.1 : ℝ) / ((K : ℝ) * (m : ℝ)) - σ| ≤ ε_c + a
          · have hvr : P.vRecv ⟨0, h0lt⟩ (initTr, coins) resP.1 =
                ({ ok := true, W := W.1, lo := 0, len := m, c := W.1, prevDir := true, flags := 0 },
                 coins) := by
              dsimp only [P, initTr]
              rw [seqDescentFixed_vRecv_zero rfl]; simp [hdec, hpass]
            rw [hvr, ite_eq_left_iff.mpr fun hn ↦ absurd hpass hn]
            by_cases hqp : 0 < q
            · have h1lt : 1 < P.rounds := by
                rw [hPr]; have : 1 * d ≤ q * d := Nat.mul_le_mul_right d hqp; omega
              have hdm0 := hdiv_mod 0 0 hd; simp only [zero_mul, add_zero] at hdm0
              simp only [postDescent, hqp, ↓reduceDIte, afterSend, zero_mul, add_zero]
              refine (P.runFrom_lt v unitPMF C h1lt _ _).trans ?_
              dsimp only [P]
              rw [seqDescentFixed_vSend_ne_zero one_ne_zero]
              simp only [seqDescentFixed_vRecv_ne_zero one_ne_zero, hd_eq, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, hd, ↓reduceDIte, Nat.sub_self, hdm0.1, hdm0.2,
                lt_irrefl, false_and, OracleProg.eval_ret, PMF.pure_bind]
            · have h1ge : ¬(1 < P.rounds) := by rw [hPr, show q = 0 by omega]; omega
              simp only [postDescent, hqp, ↓reduceDIte]
              refine (P.runFrom_ge v unitPMF C h1ge _ _).trans ?_
              dsimp only [P]; rw [seqDescentFixed_vDecide]; simp [hqp]
          · have hvr : P.vRecv ⟨0, h0lt⟩ (initTr, coins) resP.1 = (initTr, coins) := by
              dsimp only [P, initTr]
              rw [seqDescentFixed_vRecv_zero rfl]; simp [hdec, hpass]
            rw [hvr, ite_eq_right_iff.mpr fun hp ↦ absurd hp hpass]
            exact hrej_false v C 1 initTr coins resP.2 le_rfl rfl
      rw [P.runAgainst_eq_bind]; dsimp only [P]; rw [seqDescentFixed_vInit]
      refine ((PMF.bind_map _ _ _).trans (PMF.bind_comm _ _ _)).trans ?_
      refine pmf_bind_congr _ fun sc₀ _ ↦ ?_
      exact (pmf_bind_congr _ fun coins _ ↦ h1 coins sc₀).trans (PMF.bind_comm _ _ _)
    rw [P.acceptProbAgainst_eq_outerMeasure, hr0_comm]
    have hbd_nn : 0 ≤ Real.exp (lam * θ - (q : ℝ) * p_lo * (1 - Real.exp (-lam))) :=
      (Real.exp_pos _).le
    refine pmf_bind_prob_le C.init _ {true} hbd_nn fun sc₀ _ ↦
      pmf_bind_prob_le _ _ {true} hbd_nn fun resP _ ↦ ?_
    rw [← pmf_bool_true_eq_outerMeasure]
    have hpf0 : (((iidSamples oneLaw q).bind fun _ ↦ PMF.pure false) true).toReal = 0 := by
      rw [PMF.bind_apply]; simp [PMF.pure_apply]
    cases decodeFin (K * m + 1) resP.1 with
    | none => rw [hpf0]; exact hbd_nn
    | some W =>
      dsimp only
      split_ifs with hpass
      · have hW : W.1 ≤ K * m := Nat.lt_succ_iff.mp W.2
        refine (hpost_mgf hW (hW_lb W.1 hW hpass) 0 0 (Nat.zero_le q) resP.2).trans_eq ?_
        rw [Nat.cast_zero, sub_zero, Nat.sub_zero]
        exact (Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring))
      · rw [hpf0]; exact hbd_nn


end Papers.arxiv_2609_32007
