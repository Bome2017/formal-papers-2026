module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youlong Ding, "Linear-Time Verification of
   Rings and Fields", arXiv:2608.07272, https://arxiv.org/abs/2608.07272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07272.MemoryLayout
public import Papers.arxiv_2608_07272.Odometer
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Odometer Word-RAM Subroutines (Algorithms 1 & 2)

This module defines and certifies the reusable mixed-radix odometer subroutines shared between
Algorithm 1 (`VerifyAbelian`, `main.tex:414-437`) and Algorithm 2 (`VerifyDistributive`,
`main.tex:521-548`) of Youlong Ding, *"Linear-Time Verification of Rings and Fields"*
(`arXiv:2608.07272`).

## Main definitions

* `Papers.arxiv_2608_07272.OrdersAndStridesLoaded`, `Papers.arxiv_2608_07272.TupleDigitsAt`:
  memory predicates for certified mixed-radix orders/strides and tuple digit arrays.
* `Papers.arxiv_2608_07272.checkOrdersAndStridesProg`: checks `d_i ≥ 2`, `g_i < n`,
  `∏ d_i = n`, and populates `stride[i] = ∏_{j < i} d_j`.
* `Papers.arxiv_2608_07272.odometerAddStep`, `Papers.arxiv_2608_07272.buildOdometerTableProg`:
  reusable `O(n)` mixed-radix odometer table builder (for `τ` in Algorithm 1 and `φ_i` in
  Algorithm 2).
* `Papers.arxiv_2608_07272.odometerDigitsStep`: reusable digit-only odometer carry increment.

## Main results

* `Papers.arxiv_2608_07272.checkOrdersAndStridesProg_spec`: soundness and completeness of the
  order/stride check.
* `Papers.arxiv_2608_07272.memoryCost_buildOdometerTableProg_le`: `O(n)` memory-cost bound via
  Lemma 3.5 (`sum_carryCount_add_one_le`).
* `Papers.arxiv_2608_07272.odometerDigitsStep_spec`: `O(carryCount + 1)` cost and exact digit
  evolution.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### Memory Predicates and Generic Telescoping Loop Cost -/

/-- `outD[0..k-1]` holds orders `d : Fin k → ℕ` with `2 ≤ d j` and `∏ j, d j = n`, and
`stride[0..k-1]` holds the mixed-radix strides `prefixProd d j`. -/
@[expose] def OrdersAndStridesLoaded (base n : ℕ) {k : ℕ} (d : Fin k → ℕ)
    (s : Memory.State) : Prop :=
  (∀ j : Fin k, 2 ≤ d j) ∧ (∏ j : Fin k, d j = n) ∧
  (∀ j : Fin k, s.mem (outDBase base n + j.1) = d j) ∧
  (∀ j : Fin k, s.mem (strideBase base n + j.1) = prefixProd d j.1)

/-- The `k` cells `digBase .. digBase + k - 1` hold the digits `(z j).val` of `z : TupleGroup d`. -/
@[expose] def TupleDigitsAt (digBase : ℕ) {k : ℕ} {d : Fin k → ℕ}
    (z : TupleGroup d) (s : Memory.State) : Prop :=
  ∀ j : Fin k, s.mem (digBase + j.1) = (z j).val

theorem ordersAndStridesLoaded_of_preserves {base n k : ℕ} {d : Fin k → ℕ}
    {s s' : Memory.State} (h : OrdersAndStridesLoaded base n d s)
    (hp : ∀ a, outDBase base n ≤ a → a < aDigBase base n → s'.mem a = s.mem a) :
    OrdersAndStridesLoaded base n d s' := by
  have hk_le : k ≤ n :=
    le_trans (length_le_log_of_two_le h.1 h.2.1) (Nat.log_le_self 2 n)
  refine ⟨h.1, h.2.1, fun j => ?_, fun j => ?_⟩
  · rw [hp _ (by omega) (by grind), h.2.2.1 j]
  · rw [hp _ (by grind)
      (by grind), h.2.2.2 j]

/-- Monotonicity of `prefixProd` when all orders are positive. -/
theorem prefixProd_mono {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) : prefixProd d a ≤ prefixProd d b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_rfl
    · rw [prefixProd_succ d hb]
      exact le_trans (ih (by omega) (Nat.le_of_succ_le hb))
        (Nat.le_mul_of_pos_right _ (hd ⟨b, hb⟩))

/-- Generic telescoping cost bound for an indexed `iterate` with per-step cost `cStep i`. -/
theorem memoryCost_iterate_sum {δ σ : Type}
    (body : δ × (ℕ × σ) → Memory.Prog (ℕ × σ)) (d : δ)
    (Inv : ℕ → σ → Memory.State → Prop) (cStep : ℕ → ℕ) (N : ℕ)
    (hstep : ∀ i a s, i < N → Inv i a s →
      memoryCost (body (d, (i, a))) s ≤ cStep i ∧
      ((Memory.spec 0).clientResult s (body (d, (i, a)))).1 = i + 1 ∧
      Inv (i + 1) ((Memory.spec 0).clientResult s (body (d, (i, a)))).2
        ((Memory.spec 0).clientState s (body (d, (i, a))))) :
    ∀ rem i a s, i + rem ≤ N → Inv i a s →
      memoryCost (iterate body d rem (i, a)) s ≤
        ∑ t ∈ Finset.range rem, cStep (i + t) ∧
      ((Memory.spec 0).clientResult s (iterate body d rem (i, a))).1 = i + rem ∧
      Inv (i + rem) ((Memory.spec 0).clientResult s (iterate body d rem (i, a))).2
        ((Memory.spec 0).clientState s (iterate body d rem (i, a)))
  | 0, i, a, s, _, hi => by
    simp only [iterate, memoryCost_pure, Finset.range_zero, Finset.sum_empty, le_refl,
      clientResult_pure, Nat.add_zero, true_and]
    exact hi
  | rem + 1, i, a, s, hN, hi => by
    obtain ⟨hc1, hidx1, hi1⟩ := hstep i a s (by omega) hi
    have hiter : iterate body d (rem + 1) (i, a) =
        (body (d, (i, a)) >>= iterate body d rem) := rfl
    rw [hiter, memoryCost_bind', clientResult_bind, clientState_bind]
    have hpair : (Memory.spec 0).clientResult s (body (d, (i, a))) =
        (i + 1, ((Memory.spec 0).clientResult s (body (d, (i, a)))).2) := by
      rw [← hidx1]
    rw [hpair]
    obtain ⟨hcrem, hidxrem, hirem⟩ := memoryCost_iterate_sum body d Inv cStep N hstep
      rem (i + 1) _ _ (by omega) hi1
    refine ⟨?_, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 rem] using hirem⟩
    rw [Finset.sum_range_succ']
    have hshift : ∀ t, cStep (i + (t + 1)) = cStep (i + 1 + t) := fun t => by congr 1; omega
    simp_rw [hshift, Nat.add_zero]
    omega

/-- `ValidHistory` of `iterate` via a combined step/state/memory invariant. -/
theorem validHistory_iterate_stateInv {δ σ : Type} {w : ℕ}
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : ℕ → σ → Memory.State → Prop)
    (hstep : ∀ rem a t, I (rem + 1) a t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (body (d, a))) ∧
      I rem ((Memory.spec 0).clientResult t (body (d, a)))
        ((Memory.spec 0).clientState t (body (d, a)))) :
    ∀ rem a s, I rem a s →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate body d rem a))
  | 0, a, s, _ => validHistory_pure w s a
  | rem + 1, a, s, hi => by
    obtain ⟨hv, hi'⟩ := hstep rem a s hi
    have hiter : iterate body d (rem + 1) a = (body (d, a) >>= iterate body d rem) := rfl
    rw [hiter]
    exact validHistory_bind_step hv (validHistory_iterate_stateInv body d I hstep rem _ _ hi')

/-! ### 1. Checking Candidate Orders and Computing Mixed-Radix Strides -/

/-- Single iteration step of `checkOrdersAndStridesProg`: checks `2 ≤ d_i ≤ n`, `g_i < n`, and
writes `stride[i] := prod`. -/
@[expose] def checkOrdersAndStridesStep :
    ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((base, n), (i, (ok, prod))) => do
    let di ← Memory.read (outDBase base n + i)
    let gi ← Memory.read (outGBase base n + i)
    if ok = 1 ∧ 2 ≤ di ∧ di ≤ n ∧ gi < n ∧ prod ≤ n / di then do
      Memory.write (strideBase base n + i) prod
      pure (i + 1, (1, prod * di))
    else
      pure (i + 1, (0, prod))

/-- Verify candidate cyclic orders/generators in `outD`/`outG` and materialize mixed-radix strides
`stride[i] = ∏_{j < i} d_j`. Returns `(ok, ∏ d_j)`. -/
@[expose] def checkOrdersAndStridesProg : ((ℕ × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((base, n), k) => do
    let st ← iterate checkOrdersAndStridesStep (base, n) k (0, (1, 1))
    pure st.2

private theorem checkOrdersAndStridesStep_realizes :
    Realizes .exact checkOrdersAndStridesStep
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1 + abelianScratch d.1.2) ∧ d.2.1 < d.1.2 ∧ d.2.2.2 ≤ d.1.2 + 1)
      (fun _ _ => 0) := by
  unfold checkOrdersAndStridesStep
  realize
  all_goals
    rcases d with ⟨⟨base, n⟩, ⟨i, ⟨ok, prod⟩⟩⟩
    dsimp only at *
    first
    | omega
    | exact h.1.of_le (by grind)
    | (have hdi : 0 < s.mem (outDBase base n + i) := by omega
       have hle : prod ≤ n / s.mem (outDBase base n + i) := by omega
       have hmul : prod * s.mem (outDBase base n + i) ≤ n :=
         (Nat.le_div_iff_mul_le hdi).mp hle
       exact h.1.of_le (by grind))

theorem checkOrdersAndStridesProg_realizes :
    Realizes .exact checkOrdersAndStridesProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (d.1.1 + abelianScratch d.1.2) ∧ d.2 ≤ d.1.2)
      (fun _ _ => 0) := by
  unfold checkOrdersAndStridesProg
  realize [checkOrdersAndStridesStep_realizes]
  all_goals
    rcases d with ⟨⟨base, n⟩, k⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × (ℕ × ℕ)) _ =>
           st.1 + rem = k ∧ st.2.2 ≤ n + 1 ∧ Fits w (base + abelianScratch n)) ?_
         (n := k) (a := (0, (1, 1))) (s := s) ⟨Nat.zero_add _, by dsimp only; omega, h.1⟩
       intro rem ⟨i, ok, prod⟩ t ⟨hsum, hprod, hfit⟩
       dsimp only at hsum hprod ⊢
       refine ⟨⟨hfit, by omega, hprod⟩, ?_⟩
       unfold checkOrdersAndStridesStep
       rw [clientResult_bind_read, clientResult_bind_read]
       split_ifs with hc
       · rw [clientResult_bind_write, clientResult_pure]
         have hmul : prod * t.mem (outDBase base n + i) ≤ n :=
           (Nat.le_div_iff_mul_le (by omega)).mp hc.2.2.2.2
         exact ⟨by dsimp only; omega, by dsimp only; omega, hfit⟩
       · rw [clientResult_pure]; exact ⟨by dsimp only; omega, hprod, hfit⟩)

theorem preservesAt_checkOrdersAndStridesProg {a base n k : ℕ}
    (ha : a < strideBase base n ∨ aDigBase base n ≤ a) (hk : k ≤ n) :
    PreservesAt a (checkOrdersAndStridesProg ((base, n), k)) := by
  unfold checkOrdersAndStridesProg
  refine preservesAt_bind ?_ (fun _ _ => rfl)
  refine preservesAt_iterate_fst (1, 1) fun i hi ⟨ok, prod⟩ => ⟨fun t => ?_, fun t => ?_⟩
  · unfold checkOrdersAndStridesStep
    rw [clientState_bind_read, clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
      exact Function.update_of_ne (by grind) _ _
    · rw [clientState_pure]
  · unfold checkOrdersAndStridesStep
    rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_write, clientResult_pure]
    · rw [clientResult_pure]

theorem validHistory_checkOrdersAndStridesProg {w base n k : ℕ} {s : Memory.State}
    (hs : AbelianMemReady w base n s) (hk : k ≤ n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkOrdersAndStridesProg ((base, n), k))) := by
  unfold checkOrdersAndStridesProg
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) checkOrdersAndStridesStep (base, n)
    (fun rem (st : ℕ × (ℕ × ℕ)) u =>
      AbelianMemReady w base n u ∧ st.1 + rem = k ∧ st.2.2 ≤ n + 1) ?_ k (0, (1, 1)) s
    ⟨hs, Nat.zero_add _, by dsimp only; omega⟩
  rintro rem ⟨i, ok, prod⟩ u ⟨hu, hsum, hprod⟩
  dsimp only at hsum hprod
  unfold checkOrdersAndStridesStep
  have hfr := hu.2.2
  have hfit_prod : Fits w prod := hu.1.frontier_fits.of_le
    (by grind)
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_write_bind
      (by grind) hfit_prod
      (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read,
      clientResult_bind_read, clientState_bind_read]
    split_ifs with hc
    · rw [clientResult_bind_write, clientState_bind_write,
        clientResult_pure, clientState_pure]
      have hmul : prod * u.mem (outDBase base n + i) ≤ n :=
        (Nat.le_div_iff_mul_le (by omega)).mp hc.2.2.2.2
      exact ⟨abelianMemReady_write hu _ _ hfit_prod, by dsimp only; omega, by dsimp only; omega⟩
    · rw [clientResult_pure, clientState_pure]
      exact ⟨hu, by dsimp only; omega, hprod⟩

theorem memoryCost_checkOrdersAndStridesProg_le (base n k : ℕ) (s : Memory.State) :
    memoryCost (checkOrdersAndStridesProg ((base, n), k)) s ≤ 3 * k := by
  unfold checkOrdersAndStridesProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  have hstep : ∀ a t, memoryCost (checkOrdersAndStridesStep ((base, n), a)) t ≤ 3 :=
    fun ⟨i, ok, prod⟩ t => by
      unfold checkOrdersAndStridesStep
      rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      · rw [memoryCost_pure]; omega
  simpa [Nat.mul_comm] using memoryCost_iterate_le_of checkOrdersAndStridesStep 3 (base, n) hstep
    k (0, (1, 1)) s

/-- Soundness and completeness of `checkOrdersAndStridesProg`:
it returns `(1, n)` iff `d_i := outD[i] ≥ 2`, `outG[i] < n`, and `∏ d_i = n`, and on success it
leaves `OrdersAndStridesLoaded base n d s'`. -/
theorem checkOrdersAndStridesProg_spec {base n k : ℕ} (hk : k ≤ n) (s : Memory.State) :
    let d : Fin k → ℕ := fun i => s.mem (outDBase base n + i.1)
    let res := (Memory.spec 0).clientResult s (checkOrdersAndStridesProg ((base, n), k))
    let s' := (Memory.spec 0).clientState s (checkOrdersAndStridesProg ((base, n), k))
    (res.1 = 1 ∧ res.2 = n ↔
      (∀ i : Fin k, 2 ≤ d i) ∧ (∀ i : Fin k, s.mem (outGBase base n + i.1) < n) ∧
      ∏ i : Fin k, d i = n) ∧
    (res.1 = 1 ∧ res.2 = n → OrdersAndStridesLoaded base n d s') := by
  let d : Fin k → ℕ := fun i => s.mem (outDBase base n + i.1)
  have hpres : ∀ rem (st : ℕ × (ℕ × ℕ)) u,
      (∀ a, a < strideBase base n ∨ aDigBase base n ≤ a → u.mem a = s.mem a) →
      (∀ j < st.1, st.2.1 = 1 → u.mem (strideBase base n + j) = prefixProd d j) →
      st.1 + rem = k →
      (st.2.1 = 1 ↔
        (∀ i : Fin k, i.1 < st.1 → 2 ≤ d i ∧ s.mem (outGBase base n + i.1) < n) ∧
        (st.1 = 0 ∨ prefixProd d st.1 ≤ n)) →
      (st.2.1 = 1 → st.2.2 = prefixProd d st.1) →
      let st' := (Memory.spec 0).clientResult u (iterate checkOrdersAndStridesStep (base, n) rem st)
      let u' := (Memory.spec 0).clientState u (iterate checkOrdersAndStridesStep (base, n) rem st)
      (∀ a, a < strideBase base n ∨ aDigBase base n ≤ a → u'.mem a = s.mem a) ∧
      (∀ j < k, st'.2.1 = 1 → u'.mem (strideBase base n + j) = prefixProd d j) ∧
      (st'.2.1 = 1 ↔
        (∀ i : Fin k, 2 ≤ d i ∧ s.mem (outGBase base n + i.1) < n) ∧ (k = 0 ∨ prefixProd d k ≤ n)) ∧
      (st'.2.1 = 1 → st'.2.2 = prefixProd d k) := by
    intro rem
    induction rem with
    | zero =>
      rintro ⟨i, ok, prod⟩ u hp hstr hsum hok hprod
      have hi : i = k := by omega
      subst hi
      simp only [iterate, clientResult_pure]
      refine ⟨hp, hstr, ?_, hprod⟩
      simpa only [Fin.is_lt, forall_const] using hok
    | succ rem ih =>
      rintro ⟨i, ok, prod⟩ u hp hstr hsum hok hprod
      have hi : i < k := by omega
      have hiter : iterate checkOrdersAndStridesStep (base, n) (rem + 1) (i, (ok, prod)) =
          (checkOrdersAndStridesStep ((base, n), (i, (ok, prod))) >>=
            iterate checkOrdersAndStridesStep (base, n) rem) := rfl
      rw [hiter, clientResult_bind, clientState_bind]
      unfold checkOrdersAndStridesStep
      rw [clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read]
      have hd_i : u.mem (outDBase base n + i) = d ⟨i, hi⟩ :=
        hp _ (Or.inl (by grind))
      have hg_i : u.mem (outGBase base n + i) = s.mem (outGBase base n + i) :=
        hp _ (Or.inl (by grind))
      rw [hd_i, hg_i]
      by_cases hc : ok = 1 ∧ 2 ≤ d ⟨i, hi⟩ ∧ d ⟨i, hi⟩ ≤ n ∧
          s.mem (outGBase base n + i) < n ∧ prod ≤ n / d ⟨i, hi⟩
      · rw [ite_eq_left hc, clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        have hprev := hok.mp hc.1
        have hpeq : prod = prefixProd d i := hprod hc.1
        have hmul_le : prefixProd d i * d ⟨i, hi⟩ ≤ n := by
          rw [← hpeq]; exact (Nat.le_div_iff_mul_le (by omega)).mp hc.2.2.2.2
        have hpp_succ : prefixProd d (i + 1) = prefixProd d i * d ⟨i, hi⟩ := prefixProd_succ d hi
        refine ih (i + 1, (1, prod * d ⟨i, hi⟩))
          ⟨Function.update u.mem (strideBase base n + i) prod, u.frontier⟩ ?_ ?_ (by omega) ?_ ?_
        · intro a ha
          dsimp only
          rw [Function.update_of_ne (by grind)]
          exact hp a ha
        · intro j hj _
          dsimp only at hj ⊢
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]; exact hpeq
          · rw [Function.update_of_ne (by omega)]
            exact hstr j (by omega) hc.1
        · refine ⟨fun _ => ⟨fun l hl => ?_, Or.inr (hpp_succ ▸ hmul_le)⟩, fun _ => rfl⟩
          by_cases hli : l.1 = i
          · have : l = ⟨i, hi⟩ := Fin.ext hli; subst this; exact ⟨hc.2.1, hc.2.2.2.1⟩
          · exact hprev.1 l (by omega)
        · intro _; dsimp only; rw [hpp_succ, hpeq]
      · rw [ite_eq_right hc, clientResult_pure, clientState_pure]
        refine ih (i + 1, (0, prod)) u hp (fun _ _ h => absurd h Nat.zero_ne_one) (by omega) ?_
          (fun h => absurd h Nat.zero_ne_one)
        refine ⟨fun h => absurd h Nat.zero_ne_one, fun ⟨hall, hple_or⟩ => ?_⟩
        exfalso
        apply hc
        have hple : prefixProd d (i + 1) ≤ n := hple_or.resolve_left (Nat.succ_ne_zero i)
        have hprev_le : i = 0 ∨ prefixProd d i ≤ n := by
          by_cases hi0 : i = 0
          · exact Or.inl hi0
          · right
            have hpp_succ : prefixProd d (i + 1) = prefixProd d i * d ⟨i, hi⟩ :=
              prefixProd_succ d hi
            have hdi2 : 2 ≤ d ⟨i, hi⟩ := (hall ⟨i, hi⟩ (by dsimp only; omega)).1
            have : prefixProd d i ≤ prefixProd d i * d ⟨i, hi⟩ :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
        have hprev_ok : ok = 1 :=
          hok.mpr ⟨fun l hl => hall l (by dsimp only at hl ⊢; omega), hprev_le⟩
        have hpeq : prod = prefixProd d i := hprod hprev_ok
        have hdi2 : 2 ≤ d ⟨i, hi⟩ := (hall ⟨i, hi⟩ (by dsimp only; omega)).1
        have hgi : s.mem (outGBase base n + i) < n := (hall ⟨i, hi⟩ (by dsimp only; omega)).2
        have hpp_succ : prefixProd d (i + 1) = prefixProd d i * d ⟨i, hi⟩ := prefixProd_succ d hi
        have h1 : 1 ≤ prefixProd d i := by
          have haux : ∀ m ≤ i, 1 ≤ prefixProd d m := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [prefixProd_succ d (by omega)]
              have hm2 : 2 ≤ d ⟨m, by omega⟩ := (hall ⟨m, by omega⟩ (by dsimp only; omega)).1
              exact Nat.mul_pos (ihm (by omega)) (by omega)
          exact haux i le_rfl
        have hdi_le : d ⟨i, hi⟩ ≤ n := by
          have h2 : prefixProd d i * d ⟨i, hi⟩ ≤ n := hpp_succ ▸ hple
          nlinarith
        have hdiv : prod ≤ n / d ⟨i, hi⟩ := by
          rw [hpeq]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (hpp_succ ▸ hple)
        exact ⟨hprev_ok, hdi2, hdi_le, hgi, hdiv⟩
  have hmain := hpres k (0, (1, 1)) s (fun _ _ => rfl) (fun _ hj _ => by omega) (Nat.zero_add k)
    ⟨fun _ => ⟨fun _ hj => by omega, Or.inl rfl⟩, fun _ => rfl⟩ (fun _ => by simp)
  unfold checkOrdersAndStridesProg
  rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  rcases hmain with ⟨hp', hstr', hok', hprod'⟩
  have hiff : ((Memory.spec 0).clientResult s
        (iterate checkOrdersAndStridesStep (base, n) k (0, (1, 1)))).2.1 = 1 ∧
      ((Memory.spec 0).clientResult s
        (iterate checkOrdersAndStridesStep (base, n) k (0, (1, 1)))).2.2 = n ↔
      (∀ i : Fin k, 2 ≤ d i) ∧ (∀ i : Fin k, s.mem (outGBase base n + i.1) < n) ∧
      ∏ i : Fin k, d i = n := by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hall, _⟩ := hok'.mp h1
      have hpeq := hprod' h1
      rw [prefixProd_full] at hpeq
      exact ⟨fun i => (hall i).1, fun i => (hall i).2, hpeq.symm.trans h2⟩
    · rintro ⟨hd2, hglt, hpr⟩
      have h1 : ((Memory.spec 0).clientResult s
          (iterate checkOrdersAndStridesStep (base, n) k (0, (1, 1)))).2.1 = 1 :=
        hok'.mpr ⟨fun i => ⟨hd2 i, hglt i⟩, Or.inr (by rw [prefixProd_full, hpr])⟩
      have h2 := hprod' h1
      rw [prefixProd_full, hpr] at h2
      exact ⟨h1, h2⟩
  refine ⟨hiff, fun h => ?_⟩
  obtain ⟨hd2, _, hpr⟩ := hiff.mp h
  refine ⟨hd2, hpr, fun j => ?_, fun j => hstr' j.1 j.2 h.1⟩
  exact hp' _ (Or.inl (by grind))

/-! ### 2. Reusable `O(n)` Odometer Table Builder (`buildOdometerTableProg`) -/

/-- One carry iteration of `odometerAddStep`: applies `x ← A(x, elemBase[j])` and increments
mixed-radix digit `digBase[j]` modulo `outD[j]`. -/
@[expose] def odometerAddCarryStep :
    (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | (((base, n), ((digBase, elemBase), k)), ((ok, x), (j, cont))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ cont ≠ 0 ∧ j < k ∧ x < n then do
      let dj ← Memory.read (outDBase base n + j)
      let dig ← Memory.read (digBase + j)
      let gj ← Memory.read (elemBase + j)
      if 2 ≤ dj ∧ dig < dj ∧ gj < n then do
        let x' ← Memory.read (addAddr n x gj)
        if x' < n then
          if dig + 1 < dj then do
            Memory.write (digBase + j) (dig + 1)
            pure ((1, x'), (j + 1, 0))
          else do
            Memory.write (digBase + j) 0
            pure ((1, x'), (j + 1, 1))
        else pure ((0, x), (j, 0))
      else pure ((0, x), (j, 0))
    else pure ((ok, x), (j, 0))

/-- Advance the mixed-radix odometer by one elementary step, adding `elem[j]` for every carry
coordinate `j` via `A`. -/
@[expose] def odometerAddStep :
    (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), ((digBase, elemBase), k)), (ok, x)) => do
    let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) odometerAddCarryStep
      ((base, n), ((digBase, elemBase), k)) (k + 1) ((ok, x), (0, 1))
    pure st.1

/-- Single iteration step of `buildOdometerTableProg`: calls `odometerAddStep` and stores
`dst[m + 1]`. -/
@[expose] def buildOdometerTableStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((((base, n), (digBase, elemBase)), (dstBase, k)), (m, (ok, x))) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let res ← odometerAddStep (((base, n), ((digBase, elemBase), k)), (1, x))
      if res.1 = 1 ∧ res.2 < n then do
        Memory.write (dstBase + (m + 1)) res.2
        pure (m + 1, (1, res.2))
      else pure (m + 1, (0, x))
    else pure (m + 1, (0, x))

/-- Reusable `O(n)` mixed-radix odometer table builder: sets `dst[0] := z` and traverses
`m = 0, …, n - 2`, applying `x ← A(x, elem[j])` on every elementary increment `e_j` and writing
`dst[m + 1] := x`. Used for `τ` in Algorithm 1 and generator rows `φ_i` in Algorithm 2. -/
@[expose] def buildOdometerTableProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) → Memory.Prog ℕ
  | (((base, n), (digBase, elemBase)), (dstBase, (k, z))) => do
    if 1 ≤ n ∧ k ≤ n ∧ z < n then do
      let _ ← fillRange ((digBase, 0), k)
      Memory.write (dstBase + 0) z
      let st ← iterate buildOdometerTableStep (((base, n), (digBase, elemBase)), (dstBase, k))
        (n - 1) (0, (1, z))
      pure st.2.1
    else pure 0

private theorem odometerAddCarryStep_realizes :
    Realizes .exact odometerAddCarryStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧ Fits w (d.1.2.1.1 + d.1.2.2) ∧
        Fits w (d.1.2.1.2 + d.1.2.2) ∧ Fits w (2 + d.1.1.2 * d.1.1.2) ∧
        d.1.2.2 ≤ d.1.1.2 ∧ d.2.2.1 ≤ d.1.2.2)
      (fun _ _ => 0) := by
  unfold odometerAddCarryStep
  realize
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨⟨digBase, elemBase⟩, k⟩⟩, ⟨⟨ok, x⟩, ⟨j, cont⟩⟩⟩
    dsimp only at *
    first
    | omega
    | exact h.1.of_le (by grind)
    | exact h.2.1.of_le (by omega)
    | exact h.2.2.1.of_le (by omega)
    | exact h.2.2.2.1.of_le (by nlinarith)
    | exact (hmem.mem_fits (outDBase base n + j)).of_le (by omega)

theorem odometerAddStep_realizes :
    Realizes .exact odometerAddStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧ Fits w (d.1.2.1.1 + d.1.2.2) ∧
        Fits w (d.1.2.1.2 + d.1.2.2) ∧ Fits w (2 + d.1.1.2 * d.1.1.2) ∧
        d.1.2.2 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold odometerAddStep
  realize [odometerAddCarryStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨⟨digBase, elemBase⟩, k⟩⟩, ⟨ok, x⟩⟩
    dsimp only at *
    try exact h.1.of_le (by grind)
  intro _
  refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) odometerAddCarryStep _ w
    ((base, n), ((digBase, elemBase), k))
    (fun st _ => st.2.1 ≤ k)
    (fun st _ => if st.2.2 = 0 then 0 else k + 1 - st.2.1)
    (fun st _ _ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · simp only [hc, ↓reduceIte] at h0; omega)
    ?_ (m := k + 1) (a := ((ok, x), (0, 1))) (s := _) (Nat.zero_le _) (by simp)
  rintro ⟨⟨ok', x'⟩, ⟨j, cont⟩⟩ u hj hcont
  dsimp only at hj hcont ⊢
  refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hj⟩, ?_⟩
  unfold odometerAddCarryStep; dsimp only
  rw [clientResult_bind_read]
  by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k ∧ x' < n
  · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read]
    by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
        u.mem (digBase + j) < u.mem (outDBase base n + j) ∧ u.mem (elemBase + j) < n
    · rw [ite_eq_left h2, clientResult_bind_read]
      by_cases h3 : u.mem (addAddr n x' (u.mem (elemBase + j))) < n
      · rw [ite_eq_left h3]
        by_cases h4 : u.mem (digBase + j) + 1 < u.mem (outDBase base n + j)
        · rw [ite_eq_left h4, clientResult_bind_write, clientResult_pure]
          exact ⟨by dsimp only; omega, by simp [hcont]; omega⟩
        · rw [ite_eq_right h4, clientResult_bind_write, clientResult_pure]
          exact ⟨by dsimp only; omega, by simp [hcont]; omega⟩
      · rw [ite_eq_right h3, clientResult_pure]; exact ⟨hj, by simp [hcont]; omega⟩
    · rw [ite_eq_right h2, clientResult_pure]; exact ⟨hj, by simp [hcont]; omega⟩
  · rw [ite_eq_right h1, clientResult_pure]; exact ⟨hj, by simp [hcont]; omega⟩

private theorem buildOdometerTableStep_realizes :
    Realizes .exact buildOdometerTableStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        Fits w (d.1.1.2.1 + d.1.2.2) ∧ Fits w (d.1.1.2.2 + d.1.2.2) ∧
        Fits w (d.1.2.1 + d.1.1.1.2) ∧ Fits w (2 + d.1.1.1.2 * d.1.1.1.2) ∧
        d.1.2.2 ≤ d.1.1.1.2 ∧ d.2.1 + 1 < d.1.1.1.2)
      (fun _ _ => 0) := by
  unfold buildOdometerTableStep
  realize [odometerAddStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨digBase, elemBase⟩⟩, ⟨dstBase, k⟩⟩, ⟨m, ⟨ok, x⟩⟩⟩
    dsimp only at *
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2.1
    | exact h.1.of_le (by grind)
    | exact h.2.2.2.1.of_le (by omega)

theorem buildOdometerTableProg_realizes :
    Realizes .exact buildOdometerTableProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        Fits w (d.1.2.1 + d.2.2.1) ∧ Fits w (d.1.2.2 + d.2.2.1) ∧
        Fits w (d.2.1 + d.1.1.2) ∧ Fits w (2 + d.1.1.2 * d.1.1.2))
      (fun _ _ => 0) := by
  unfold buildOdometerTableProg
  realize [fillRange_realizes, buildOdometerTableStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨digBase, elemBase⟩⟩, ⟨dstBase, ⟨k, z⟩⟩⟩
    dsimp only at *
    first
    | omega
    | exact h.1.of_le (by grind)
    | exact h.2.1
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = n - 1) ?_
         (n := n - 1) (a := (0, (1, z))) (s := _) (Nat.zero_add _)
       intro rem ⟨m, ok, x⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by omega, by omega⟩, ?_⟩
       unfold buildOdometerTableStep; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1, clientResult_bind]
         split_ifs
         · rw [clientResult_bind_write, clientResult_pure]; dsimp only; omega
         · rw [clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem preservesAt_odometerAddStep {a base n digBase elemBase k ok x : ℕ}
    (ha : a < digBase ∨ digBase + k ≤ a) :
    PreservesAt a (odometerAddStep (((base, n), ((digBase, elemBase), k)), (ok, x))) := by
  unfold odometerAddStep
  refine preservesAt_bind ?_ (fun _ _ => rfl)
  refine preservesAt_boundedWhile _ (fun ⟨⟨ok', x'⟩, ⟨j, cont⟩⟩ _ u => ?_) (k + 1) _
  unfold odometerAddCarryStep; dsimp only
  rw [clientState_bind_read]
  by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k ∧ x' < n
  · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read, clientState_bind_read]
    by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
        u.mem (digBase + j) < u.mem (outDBase base n + j) ∧ u.mem (elemBase + j) < n
    · rw [ite_eq_left h2, clientState_bind_read]
      by_cases h3 : u.mem (addAddr n x' (u.mem (elemBase + j))) < n
      · rw [ite_eq_left h3]
        by_cases h4 : u.mem (digBase + j) + 1 < u.mem (outDBase base n + j)
        · rw [ite_eq_left h4, clientState_bind_write, clientState_pure]
          exact Function.update_of_ne (by omega) _ _
        · rw [ite_eq_right h4, clientState_bind_write, clientState_pure]
          exact Function.update_of_ne (by omega) _ _
      · rw [ite_eq_right h3, clientState_pure]
    · rw [ite_eq_right h2, clientState_pure]
  · rw [ite_eq_right h1, clientState_pure]

theorem preservesAt_buildOdometerTableProg {a base n digBase elemBase dstBase k z : ℕ}
    (hdig : a < digBase ∨ digBase + k ≤ a) (hdst : a < dstBase ∨ dstBase + n ≤ a) :
    PreservesAt a
      (buildOdometerTableProg (((base, n), (digBase, elemBase)), (dstBase, (k, z)))) := by
  unfold buildOdometerTableProg; dsimp only
  by_cases h1 : 1 ≤ n ∧ k ≤ n ∧ z < n
  · rw [ite_eq_left h1]
    refine preservesAt_bind (fun t => (fillRange_spec digBase 0 k t).2.1 a hdig) fun _ =>
      preservesAt_bind (fun t => by
        rw [clientState_write]; exact Function.update_of_ne (by omega) _ _) fun _ =>
      preservesAt_bind ?_ (fun _ _ => rfl)
    refine preservesAt_iterate_fst (1, z) fun m hm ⟨ok, x⟩ => ⟨fun t => ?_, fun t => ?_⟩
    · unfold buildOdometerTableStep; dsimp only
      rw [clientState_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientState_bind]
        split_ifs
        · rw [clientState_bind_write, clientState_pure]
          dsimp only
          rw [Function.update_of_ne (by omega)]
          exact preservesAt_odometerAddStep hdig t
        · rw [clientState_pure]; exact preservesAt_odometerAddStep hdig t
      · rw [ite_eq_right hok, clientState_pure]
    · unfold buildOdometerTableStep; dsimp only
      rw [clientResult_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientResult_bind]
        split_ifs
        · rw [clientResult_bind_write, clientResult_pure]
        · rw [clientResult_pure]
      · rw [ite_eq_right hok, clientResult_pure]
  · rw [ite_eq_right h1]; exact fun _ => rfl

theorem validHistory_odometerAddStep {w base n digBase elemBase k ok x : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfr_base : base + abelianScratch n ≤ s.frontier)
    (hfr_dig : digBase + k ≤ s.frontier) (hfr_elem : elemBase + k ≤ s.frontier)
    (hfr_add : 2 + n * n ≤ s.frontier) (hk : k ≤ n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (odometerAddStep (((base, n), ((digBase, elemBase), k)), (ok, x)))) := by
  unfold odometerAddStep
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_boundedWhile_stateInv (w := w) (fun _ st => st.2.2 ≠ 0) odometerAddCarryStep
    ((base, n), ((digBase, elemBase), k))
    (fun st u =>
      Memory.WellFormed w u ∧ s.frontier ≤ u.frontier ∧ st.2.1 ≤ k) ?_ (k + 1) ((ok, x), (0, 1)) s
    ⟨hwf, le_rfl, Nat.zero_le _⟩
  rintro ⟨⟨ok', x'⟩, ⟨j, cont⟩⟩ u ⟨huwf, hfr_le, hj⟩ hcont
  dsimp only at hj
  unfold odometerAddCarryStep
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by omega) ?_
    refine validHistory_ite (fun h1 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by nlinarith [h1.2.2.2, h2.2.2]) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun h4 => ?_) (fun _ => ?_)
    · exact validHistory_write_bind (by omega)
        ((huwf.mem_fits (outDBase base n + j)).of_le (by omega))
        (validHistory_pure _ _ _)
    · exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k ∧ x' < n
    · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read]
      by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
          u.mem (digBase + j) < u.mem (outDBase base n + j) ∧ u.mem (elemBase + j) < n
      · rw [ite_eq_left h2, clientResult_bind_read, clientState_bind_read]
        by_cases h3 : u.mem (addAddr n x' (u.mem (elemBase + j))) < n
        · rw [ite_eq_left h3]
          by_cases h4 : u.mem (digBase + j) + 1 < u.mem (outDBase base n + j)
          · rw [ite_eq_left h4, clientResult_bind_write, clientState_bind_write,
              clientResult_pure, clientState_pure]
            refine ⟨⟨huwf.frontier_fits, fun b => ?_⟩, hfr_le, by dsimp only; omega⟩
            dsimp only
            by_cases hb : b = digBase + j
            · subst hb; simpa using (huwf.mem_fits (outDBase base n + j)).of_le (by omega)
            · rw [Function.update_of_ne hb]; exact huwf.mem_fits b
          · rw [ite_eq_right h4, clientResult_bind_write, clientState_bind_write,
              clientResult_pure, clientState_pure]
            refine ⟨⟨huwf.frontier_fits, fun b => ?_⟩, hfr_le, by dsimp only; omega⟩
            dsimp only
            by_cases hb : b = digBase + j
            · subst hb; simp [fits_zero w]
            · rw [Function.update_of_ne hb]; exact huwf.mem_fits b
        · rw [ite_eq_right h3, clientResult_pure, clientState_pure]; exact ⟨huwf, hfr_le, hj⟩
      · rw [ite_eq_right h2, clientResult_pure, clientState_pure]; exact ⟨huwf, hfr_le, hj⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨huwf, hfr_le, hj⟩

theorem validHistory_buildOdometerTableProg {w base n digBase elemBase dstBase k z : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr_base : base + abelianScratch n ≤ s.frontier)
    (hfr_dig : digBase + k ≤ s.frontier) (hfr_elem : elemBase + k ≤ s.frontier)
    (hfr_dst : dstBase + n ≤ s.frontier) (hfr_add : 2 + n * n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (buildOdometerTableProg (((base, n), (digBase, elemBase)), (dstBase, (k, z))))) := by
  unfold buildOdometerTableProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  let InvF (u : Memory.State) : Prop := Memory.WellFormed w u ∧ s.frontier ≤ u.frontier
  have _ : MonotoneMemInv w InvF :=
    ⟨fun hu hv => ⟨wellFormed_clientState hu.1 hv,
      hu.2.trans (Memory.frontier_le_clientState (w := 0) _ _)⟩⟩
  have hvh_fill : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((digBase, 0), k))) :=
    validHistory_fillRange (Inv := InvF) ⟨hwf, le_rfl⟩ (fun _ hu => by omega) (fits_zero w)
  refine validHistory_bind_step hvh_fill ?_
  have hwf1 : Memory.WellFormed w ((Memory.spec 0).clientState s (fillRange ((digBase, 0), k))) :=
    wellFormed_clientState hwf hvh_fill
  have hfr1 : s.frontier ≤
      ((Memory.spec 0).clientState s (fillRange ((digBase, 0), k))).frontier :=
    Memory.frontier_le_clientState (w := 0) _ _
  have hfit_z : Fits w z := hwf.frontier_fits.of_le (by omega)
  refine validHistory_write_bind (by omega) hfit_z ?_
  have hwf2 : Memory.WellFormed w
      ⟨Function.update ((Memory.spec 0).clientState s (fillRange ((digBase, 0), k))).mem
        (dstBase + 0) z,
        ((Memory.spec 0).clientState s (fillRange ((digBase, 0), k))).frontier⟩ := by
    refine ⟨hwf1.frontier_fits, fun b => ?_⟩
    dsimp only
    by_cases hb : b = dstBase + 0
    · subst hb; simpa using hfit_z
    · rw [Function.update_of_ne hb]; exact hwf1.mem_fits b
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) buildOdometerTableStep
    (((base, n), (digBase, elemBase)), (dstBase, k))
    (fun rem (st : ℕ × (ℕ × ℕ)) u =>
      Memory.WellFormed w u ∧ s.frontier ≤ u.frontier ∧ st.1 + rem = n - 1) ?_
    (n - 1) (0, (1, z)) _ ⟨hwf2, hfr1, Nat.zero_add _⟩
  rintro rem ⟨m, ok, x⟩ u ⟨huwf, hfr_le, hsum⟩
  dsimp only at hsum
  unfold buildOdometerTableStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by omega) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    have hvh_step := validHistory_odometerAddStep (base := base) (n := n) (digBase := digBase)
      (elemBase := elemBase) (k := k) (ok := 1) (x := x)
      huwf (by omega) (by omega) (by omega) (by omega) hc.2.1
    refine validHistory_bind_step hvh_step ?_
    have hfr_s' : s.frontier ≤
        ((Memory.spec 0).clientState u
          (odometerAddStep (((base, n), ((digBase, elemBase), k)), (1, x)))).frontier :=
      hfr_le.trans (Memory.frontier_le_clientState (w := 0) _ _)
    refine validHistory_ite (fun hres => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega))
      (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientResult_bind, clientState_bind]
      have hvh_step := validHistory_odometerAddStep (base := base) (n := n) (digBase := digBase)
        (elemBase := elemBase) (k := k) (ok := 1) (x := x)
        huwf (by omega) (by omega) (by omega) (by omega) hc.2.1
      have hwf_s' := wellFormed_clientState huwf hvh_step
      have hfr_s' : s.frontier ≤
          ((Memory.spec 0).clientState u
            (odometerAddStep (((base, n), ((digBase, elemBase), k)), (1, x)))).frontier :=
        hfr_le.trans (Memory.frontier_le_clientState (w := 0) _ _)
      split_ifs with h2
      · rw [clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        refine ⟨⟨hwf_s'.frontier_fits, fun b => ?_⟩, hfr_s', by dsimp only; omega⟩
        dsimp only
        by_cases hb : b = dstBase + (m + 1)
        · subst hb; simpa using hwf.frontier_fits.of_le (by omega)
        · rw [Function.update_of_ne hb]; exact hwf_s'.mem_fits b
      · rw [clientResult_pure, clientState_pure]
        exact ⟨hwf_s', hfr_s', by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
      exact ⟨huwf, hfr_le, by dsimp only; omega⟩

/-- Per-transition cost and digit-evolution lemma for `odometerAddStep`:
starting from `TupleDigitsAt digBase (mixedRadixTuple d m)` with `m + 1 < n`, it costs at most
`6 * (carryCount d m + 1)` memory operations, and if it returns `ok' = 1`, it leaves
`TupleDigitsAt digBase (mixedRadixTuple d (m + 1))`. -/
theorem odometerAddStep_cost_and_digits {base n digBase elemBase k m x : ℕ}
    {d : Fin k → ℕ} (hdisj_d : outDBase base n + k ≤ digBase ∨ digBase + k ≤ outDBase base n)
    (hm : m + 1 < n) (hx : x < n) {s : Memory.State}
    (hord : OrdersAndStridesLoaded base n d s)
    (hdig : TupleDigitsAt digBase (mixedRadixTuple d m) s) :
    let prog := odometerAddStep (((base, n), ((digBase, elemBase), k)), (1, x))
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 6 * (carryCount d m + 1) ∧
    (res.1 = 1 → TupleDigitsAt digBase (mixedRadixTuple d (m + 1)) s') := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hm_prod : m + 1 < ∏ i : Fin k, d i := hord.2.1.symm ▸ hm
  have hr_lt : carryCount d m < k := carryCount_lt hd_pos hm_prod
  let r := carryCount d m
  let Inv (st : (ℕ × ℕ) × (ℕ × ℕ)) (u : Memory.State) : Prop :=
    (∀ a, a < digBase ∨ digBase + k ≤ a → u.mem a = s.mem a) ∧
    (st.2.2 ≠ 0 → st.1.1 = 1 ∧ st.1.2 < n ∧ st.2.1 ≤ r ∧
      (∀ i : Fin k, u.mem (digBase + i.1) =
        if i.1 < st.2.1 then 0 else (mixedRadixTuple d m i).val)) ∧
    (st.2.2 = 0 → st.1.1 = 1 → TupleDigitsAt digBase (mixedRadixTuple d (m + 1)) u)
  let rank (st : (ℕ × ℕ) × (ℕ × ℕ)) (_ : Memory.State) : ℕ :=
    if st.2.2 = 0 then 0 else r + 1 - st.2.1
  have hbw := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) odometerAddCarryStep
    ((base, n), ((digBase, elemBase), k)) Inv rank 6
    (fun st _ ⟨_, hlive, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · have hle := (hlive hc).2.2.1
        simp only [rank, hc, ↓reduceIte] at h0; omega)
    (fun ⟨⟨ok', x'⟩, ⟨j, cont⟩⟩ u ⟨hpres, hlive, _⟩ hcont => by
      obtain ⟨hok1, hx_lt, hj_le, hudig⟩ := hlive hcont
      dsimp only at hok1 hx_lt hj_le hudig hcont
      have hj_lt : j < k := lt_of_le_of_lt hj_le hr_lt
      have hd_j : u.mem (outDBase base n + j) = d ⟨j, hj_lt⟩ :=
        (hpres _ (by omega)).trans (hord.2.2.1 ⟨j, hj_lt⟩)
      have hdj2 : 2 ≤ d ⟨j, hj_lt⟩ := hord.1 ⟨j, hj_lt⟩
      have hdig_j : u.mem (digBase + j) = (mixedRadixTuple d m ⟨j, hj_lt⟩).val := by
        simpa [Nat.lt_irrefl] using hudig ⟨j, hj_lt⟩
      have hcost : memoryCost (odometerAddCarryStep
          (((base, n), ((digBase, elemBase), k)), ((ok', x'), (j, cont)))) u ≤ 6 := by
        unfold odometerAddCarryStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read]
        by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k ∧ x' < n
        · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read]
          by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
              u.mem (digBase + j) < u.mem (outDBase base n + j) ∧
              u.mem (elemBase + j) < n
          · rw [ite_eq_left h2, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read]
            by_cases h3 : u.mem (addAddr n x' (u.mem (elemBase + j))) < n
            · rw [ite_eq_left h3]
              by_cases h4 : u.mem (digBase + j) + 1 < u.mem (outDBase base n + j)
              · rw [ite_eq_left h4, memoryCost_bind', memoryCost_write, memoryCost_pure]
              · rw [ite_eq_right h4, memoryCost_bind', memoryCost_write, memoryCost_pure]
            · rw [ite_eq_right h3, memoryCost_pure]; omega
          · rw [ite_eq_right h2, memoryCost_pure]; omega
        · rw [ite_eq_right h1, memoryCost_pure]; omega
      refine ⟨hcost, ?_⟩
      unfold odometerAddCarryStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read,
        ite_eq_left ⟨hok1, hcont, hj_lt, hx_lt⟩,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read, hd_j, hdig_j]
      have hlt_dj : (mixedRadixTuple d m ⟨j, hj_lt⟩).val < d ⟨j, hj_lt⟩ := by
        rw [mixedRadixTuple_val_eq hd_pos]; exact Nat.mod_lt _ (hd_pos _)
      by_cases hgj_lt : u.mem (elemBase + j) < n
      · rw [ite_eq_left ⟨hdj2, hlt_dj, hgj_lt⟩, clientResult_bind_read, clientState_bind_read]
        by_cases hx'_lt : u.mem (addAddr n x' (u.mem (elemBase + j))) < n
        · rw [ite_eq_left hx'_lt]
          by_cases hlt_r : j < r
          · have hmax : (mixedRadixTuple d m ⟨j, hj_lt⟩).val + 1 = d ⟨j, hj_lt⟩ := by
              rw [mixedRadixTuple_val_eq hd_pos]
              exact digit_eq_sub_one_of_lt_carryCount d m (j := ⟨j, hj_lt⟩) hlt_r
            rw [ite_eq_right (by omega), clientResult_bind_write, clientState_bind_write,
              clientResult_pure, clientState_pure]
            refine ⟨⟨fun a ha => by
                dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha,
              fun _ => ⟨rfl, hx'_lt, by dsimp only; omega, fun i => ?_⟩,
              fun h => absurd h Nat.one_ne_zero⟩, ?_⟩
            · dsimp only
              by_cases hij : i.1 = j
              · rw [hij, Function.update_self]; simp
              · rw [Function.update_of_ne (by omega), hudig i]
                by_cases hil : i.1 < j
                · simp [hil, Nat.lt_succ_of_lt hil]
                · have : ¬ i.1 < j + 1 := by omega
                  simp [hil, this]
            · simp only [rank, Nat.one_ne_zero, ↓reduceIte, hcont]; omega
          · have hjeq : j = r := by omega
            have hdig_lt : (mixedRadixTuple d m ⟨j, hj_lt⟩).val + 1 < d ⟨j, hj_lt⟩ := by
              rw [mixedRadixTuple_val_eq hd_pos]
              have h := digit_add_one_lt_of_eq_carryCount hd_pos m hr_lt
              have hj' : (⟨r, hr_lt⟩ : Fin k) = ⟨j, hj_lt⟩ := Fin.ext hjeq.symm
              dsimp only [r] at hjeq hj'
              simpa only [hj', hjeq] using h
            rw [ite_eq_left hdig_lt, clientResult_bind_write, clientState_bind_write,
              clientResult_pure, clientState_pure]
            refine ⟨⟨fun a ha => by
                dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha,
              fun h => absurd rfl h, fun _ _ i => ?_⟩, ?_⟩
            · dsimp only
              rw [mixedRadixTuple_succ_val hord.1 hm_prod i]
              by_cases hij : i.1 = j
              · have hi_eq : i = ⟨j, hj_lt⟩ := Fin.ext hij
                subst hi_eq
                rw [Function.update_self]
                dsimp only [r] at hjeq
                simp [hjeq]
              · rw [Function.update_of_ne (by omega), hudig i]
                by_cases hil : i.1 < j
                · have : i.1 < carryCount d m := by omega
                  simp [hil, this]
                · have h1 : ¬ i.1 < carryCount d m := by omega
                  have h2 : i.1 ≠ carryCount d m := by omega
                  simp [hil, h1, h2]
            · simp only [rank, ↓reduceIte, hcont]; omega
        · rw [ite_eq_right hx'_lt, clientResult_pure, clientState_pure]
          exact ⟨⟨hpres, fun h => absurd rfl h, fun _ h => absurd h Nat.zero_ne_one⟩,
            by simp only [rank, ↓reduceIte, hcont]; omega⟩
      · rw [ite_eq_right (fun h => hgj_lt h.2.2), clientResult_pure, clientState_pure]
        exact ⟨⟨hpres, fun h => absurd rfl h, fun _ h => absurd h Nat.zero_ne_one⟩,
          by simp only [rank, ↓reduceIte, hcont]; omega⟩)
    (k + 1) ((1, x), (0, 1)) s
    ⟨fun _ _ => rfl, fun _ => ⟨rfl, hx, Nat.zero_le _, fun i => by simp [hdig i]⟩,
      fun h => absurd h Nat.one_ne_zero⟩
    (by simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero]; omega)
  unfold odometerAddStep; dsimp only
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero, clientResult_bind, clientState_bind,
    clientResult_pure, clientState_pure]
  rcases hbw with ⟨hcost, ⟨_, _, hdone⟩, hstop⟩
  simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero] at hcost
  exact ⟨hcost, hdone (not_not.mp hstop)⟩

/-- `O(n)` memory-cost bound for `buildOdometerTableProg` whenever `OrdersAndStridesLoaded` holds
(independent of whether `A` is actually a group table). -/
theorem memoryCost_buildOdometerTableProg_le {base n digBase elemBase dstBase k z : ℕ}
    {d : Fin k → ℕ}
    (hdisj_d : outDBase base n + k ≤ digBase ∨ digBase + k ≤ outDBase base n)
    (hdisj_dst_dig : dstBase + n ≤ digBase ∨ digBase + k ≤ dstBase)
    (hdisj_dst_d : dstBase + n ≤ outDBase base n ∨ outDBase base n + k ≤ dstBase)
    (hdisj_dst_s : dstBase + n ≤ strideBase base n ∨ strideBase base n + k ≤ dstBase)
    (hdisj_dig_s : strideBase base n + k ≤ digBase ∨ digBase + k ≤ strideBase base n)
    {s : Memory.State} (hord : OrdersAndStridesLoaded base n d s) :
    memoryCost (buildOdometerTableProg (((base, n), (digBase, elemBase)), (dstBase, (k, z)))) s ≤
      16 * n + 4 := by
  unfold buildOdometerTableProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n ∧ z < n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_bind', memoryCost_write,
      memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hc_fill := memoryCost_fillRange_le ((digBase, 0), k) s
    let s1 := (Memory.spec 0).clientState s (fillRange ((digBase, 0), k))
    let s2 : Memory.State := ⟨Function.update s1.mem (dstBase + 0) z, s1.frontier⟩
    have hs1 := fillRange_spec digBase 0 k s
    have hord2 : OrdersAndStridesLoaded base n d s2 := by
      refine ⟨hord.1, hord.2.1, fun j => ?_, fun j => ?_⟩
      · dsimp only [s2]
        rw [Function.update_of_ne (by omega), hs1.2.1 _ (by omega), hord.2.2.1 j]
      · dsimp only [s2]
        rw [Function.update_of_ne (by omega), hs1.2.1 _ (by omega), hord.2.2.2 j]
    have hdig2 : TupleDigitsAt digBase (mixedRadixTuple d 0) s2 := fun j => by
      have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
      dsimp only [s2]
      rw [mixedRadixTuple_val_eq hd_pos, Nat.zero_div, Nat.zero_mod,
        Function.update_of_ne (by omega), hs1.1 j.1 j.2]
    let Inv (m : ℕ) (ox : ℕ × ℕ) (u : Memory.State) : Prop :=
      OrdersAndStridesLoaded base n d u ∧
      (ox.1 = 1 → ox.2 < n ∧ (m < n → TupleDigitsAt digBase (mixedRadixTuple d m) u))
    have hiter := memoryCost_iterate_sum buildOdometerTableStep
      (((base, n), (digBase, elemBase)), (dstBase, k)) Inv
      (fun m => 6 * (carryCount d m + 1) + 2) (n - 1)
      (fun m ⟨ok, x⟩ u hm_lt ⟨huord, hudig⟩ => by
        unfold buildOdometerTableStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          clientResult_bind_read, clientState_bind_read]
        by_cases hok : ok = 1
        · rw [ite_eq_left hok]
          obtain ⟨hx_lt, hudig'⟩ := hudig hok
          have hst := odometerAddStep_cost_and_digits (elemBase := elemBase) (x := x)
            hdisj_d (by omega) hx_lt huord (hudig' (by omega))
          dsimp only at hst
          have hpres_step : ∀ a, a < digBase ∨ digBase + k ≤ a →
              ((Memory.spec 0).clientState u
                (odometerAddStep (((base, n), ((digBase, elemBase), k)), (1, x)))).mem a =
                u.mem a :=
            fun a ha => preservesAt_odometerAddStep ha u
          refine ⟨?_, ?_, ?_⟩
          · rw [memoryCost_bind']
            split_ifs
            · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
            · rw [memoryCost_pure]; omega
          · rw [clientResult_bind]
            split_ifs
            · rw [clientResult_bind_write, clientResult_pure]
            · rw [clientResult_pure]
          · rw [clientResult_bind, clientState_bind]
            split_ifs with hres
            · rw [clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              refine ⟨⟨huord.1, huord.2.1, fun j => ?_, fun j => ?_⟩,
                fun _ => ⟨hres.2, fun _ j => ?_⟩⟩
              · dsimp only
                rw [Function.update_of_ne (by omega), hpres_step _ (by omega), huord.2.2.1 j]
              · dsimp only
                rw [Function.update_of_ne (by omega), hpres_step _ (by omega), huord.2.2.2 j]
              · dsimp only
                rw [Function.update_of_ne (by omega)]; exact hst.2 hres.1 j
            · rw [clientResult_pure, clientState_pure]
              refine ⟨⟨huord.1, huord.2.1, fun j => ?_, fun j => ?_⟩,
                fun h => absurd h Nat.zero_ne_one⟩
              · rw [hpres_step _ (by omega), huord.2.2.1 j]
              · rw [hpres_step _ (by omega), huord.2.2.2 j]
        · rw [ite_eq_right hok, memoryCost_pure, clientResult_pure, clientState_pure]
          exact ⟨by omega, rfl, huord, fun h => absurd h Nat.zero_ne_one⟩)
      (n - 1) 0 (1, z) s2 (by omega) ⟨hord2, fun _ => ⟨hc.2.2, fun _ => hdig2⟩⟩
    have hsum_eq :
        ∑ t ∈ Finset.range (n - 1), (6 * (carryCount d (0 + t) + 1) + 2) =
        ∑ m : Fin (n - 1), (6 * (carryCount d m.1 + 1) + 2) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => by rw [Nat.zero_add]
    have hsum_le : ∑ m : Fin (n - 1), (6 * (carryCount d m.1 + 1) + 2) ≤ 14 * n := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have hcc := sum_carryCount_add_one_le hord.1 hord.2.1
      omega
    have hcost_it := hiter.1
    rw [hsum_eq] at hcost_it
    rw [clientState_write]
    dsimp only [s2, s1] at hcost_it hc_fill
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

/-! ### 3. Pure Digit-Only Odometer Carry Step (`odometerDigitsStep`) -/

/-- Single carry step of `odometerDigitsStep`: increments digit `j` modulo `d_j`. -/
@[expose] def odometerDigitsCarryStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((base, n), (digBase, k)), (ok, (j, cont))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ cont ≠ 0 ∧ j < k then do
      let dj ← Memory.read (outDBase base n + j)
      let dig ← Memory.read (digBase + j)
      if 2 ≤ dj ∧ dig < dj then
        if dig + 1 < dj then do
          Memory.write (digBase + j) (dig + 1)
          pure (1, (j + 1, 0))
        else do
          Memory.write (digBase + j) 0
          pure (1, (j + 1, 1))
      else pure (0, (j, 0))
    else pure (ok, (j, 0))

/-- Advance the mixed-radix digits at `digBase` by one odometer step without touching any group
accumulator. -/
@[expose] def odometerDigitsStep : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog ℕ
  | (((base, n), (digBase, k)), ok) => do
    let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) odometerDigitsCarryStep
      ((base, n), (digBase, k)) (k + 1) (ok, (0, 1))
    pure st.1

private theorem odometerDigitsCarryStep_realizes :
    Realizes .exact odometerDigitsCarryStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧ Fits w (d.1.2.1 + d.1.2.2) ∧
        d.1.2.2 ≤ d.1.1.2 ∧ d.2.2.1 ≤ d.1.2.2)
      (fun _ _ => 0) := by
  unfold odometerDigitsCarryStep
  realize
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨digBase, k⟩⟩, ⟨ok, ⟨j, cont⟩⟩⟩
    dsimp only at *
    first
    | omega
    | exact h.1.of_le (by grind)
    | exact h.2.1.of_le (by omega)
    | exact (hmem.mem_fits (outDBase base n + j)).of_le (by omega)

theorem odometerDigitsStep_realizes :
    Realizes .exact odometerDigitsStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧ Fits w (d.1.2.1 + d.1.2.2) ∧
        d.1.2.2 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold odometerDigitsStep
  realize [odometerDigitsCarryStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨digBase, k⟩⟩, ok⟩
    dsimp only at *
    try exact h.1.of_le (by grind)
  intro _
  refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) odometerDigitsCarryStep _ w
    ((base, n), (digBase, k))
    (fun st _ => st.2.1 ≤ k)
    (fun st _ => if st.2.2 = 0 then 0 else k + 1 - st.2.1)
    (fun st _ _ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · simp only [hc, ↓reduceIte] at h0; omega)
    ?_ (m := k + 1) (a := (ok, (0, 1))) (s := _) (Nat.zero_le _) (by simp)
  rintro ⟨ok', ⟨j, cont⟩⟩ u hj hcont
  dsimp only at hj hcont ⊢
  refine ⟨⟨h.1, h.2.1, h.2.2, hj⟩, ?_⟩
  unfold odometerDigitsCarryStep; dsimp only
  rw [clientResult_bind_read]
  by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
  · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read]
    by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
        u.mem (digBase + j) < u.mem (outDBase base n + j)
    · rw [ite_eq_left h2]
      by_cases h3 : u.mem (digBase + j) + 1 < u.mem (outDBase base n + j)
      · rw [ite_eq_left h3, clientResult_bind_write, clientResult_pure]
        exact ⟨by dsimp only; omega, by simp [hcont]; omega⟩
      · rw [ite_eq_right h3, clientResult_bind_write, clientResult_pure]
        exact ⟨by dsimp only; omega, by simp [hcont]; omega⟩
    · rw [ite_eq_right h2, clientResult_pure]; exact ⟨hj, by simp [hcont]; omega⟩
  · rw [ite_eq_right h1, clientResult_pure]; exact ⟨hj, by simp [hcont]; omega⟩

theorem preservesAt_odometerDigitsStep {a base n digBase k ok : ℕ}
    (ha : a < digBase ∨ digBase + k ≤ a) :
    PreservesAt a (odometerDigitsStep (((base, n), (digBase, k)), ok)) := by
  unfold odometerDigitsStep
  refine preservesAt_bind ?_ (fun _ _ => rfl)
  refine preservesAt_boundedWhile _ (fun ⟨ok', ⟨j, cont⟩⟩ _ u => ?_) (k + 1) _
  unfold odometerDigitsCarryStep; dsimp only
  rw [clientState_bind_read]
  by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
  · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read]
    by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
        u.mem (digBase + j) < u.mem (outDBase base n + j)
    · rw [ite_eq_left h2]
      by_cases h3 : u.mem (digBase + j) + 1 < u.mem (outDBase base n + j)
      · rw [ite_eq_left h3, clientState_bind_write, clientState_pure]
        exact Function.update_of_ne (by omega) _ _
      · rw [ite_eq_right h3, clientState_bind_write, clientState_pure]
        exact Function.update_of_ne (by omega) _ _
    · rw [ite_eq_right h2, clientState_pure]
  · rw [ite_eq_right h1, clientState_pure]

theorem validHistory_odometerDigitsStep {w base n digBase k ok : ℕ} {s : Memory.State}
    (hs : AbelianMemReady w base n s) (hfr_dig : digBase + k ≤ s.frontier) (hk : k ≤ n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (odometerDigitsStep (((base, n), (digBase, k)), ok))) := by
  unfold odometerDigitsStep
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_boundedWhile_stateInv (w := w) (fun _ st => st.2.2 ≠ 0)
    odometerDigitsCarryStep ((base, n), (digBase, k))
    (fun st u => AbelianMemReady w base n u ∧ s.frontier ≤ u.frontier ∧ st.2.1 ≤ k) ?_
    (k + 1) (ok, (0, 1)) s ⟨hs, le_rfl, Nat.zero_le _⟩
  rintro ⟨ok', ⟨j, cont⟩⟩ u ⟨hu, hfr_le, hj⟩ _
  dsimp only at hj
  have hfr := hu.2.2
  unfold odometerDigitsCarryStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun h1 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun h3 => ?_) (fun _ => ?_)
    · exact validHistory_write_bind (by omega)
        ((hu.1.mem_fits (outDBase base n + j)).of_le (by omega)) (validHistory_pure _ _ _)
    · exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
    · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read]
      by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
          u.mem (digBase + j) < u.mem (outDBase base n + j)
      · rw [ite_eq_left h2]
        by_cases h3 : u.mem (digBase + j) + 1 < u.mem (outDBase base n + j)
        · rw [ite_eq_left h3, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          exact ⟨abelianMemReady_write hu _ _
            ((hu.1.mem_fits (outDBase base n + j)).of_le (by omega)), hfr_le, by dsimp only; omega⟩
        · rw [ite_eq_right h3, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          exact ⟨abelianMemReady_write hu _ _ (fits_zero w), hfr_le, by dsimp only; omega⟩
      · rw [ite_eq_right h2, clientResult_pure, clientState_pure]; exact ⟨hu, hfr_le, hj⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hu, hfr_le, hj⟩

/-- Per-transition cost and digit update of `odometerDigitsStep`: costs at most
`4 * (carryCount d m + 1)` ops and advances `TupleDigitsAt digBase` from `m` to `m + 1`. -/
theorem odometerDigitsStep_spec {base n digBase k m : ℕ} {d : Fin k → ℕ}
    (hdisj : outDBase base n + k ≤ digBase ∨ digBase + k ≤ outDBase base n)
    (hm : m + 1 < n) {s : Memory.State}
    (hord : OrdersAndStridesLoaded base n d s)
    (hdig : TupleDigitsAt digBase (mixedRadixTuple d m) s) :
    let prog := odometerDigitsStep (((base, n), (digBase, k)), 1)
    memoryCost prog s ≤ 4 * (carryCount d m + 1) ∧
    (Memory.spec 0).clientResult s prog = 1 ∧
    TupleDigitsAt digBase (mixedRadixTuple d (m + 1))
      ((Memory.spec 0).clientState s prog) := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hm_prod : m + 1 < ∏ i : Fin k, d i := hord.2.1.symm ▸ hm
  have hr_lt : carryCount d m < k := carryCount_lt hd_pos hm_prod
  let r := carryCount d m
  let Inv (st : ℕ × (ℕ × ℕ)) (u : Memory.State) : Prop :=
    st.1 = 1 ∧
    (∀ a, a < digBase ∨ digBase + k ≤ a → u.mem a = s.mem a) ∧
    (st.2.2 ≠ 0 → st.2.1 ≤ r ∧
      (∀ i : Fin k, u.mem (digBase + i.1) =
        if i.1 < st.2.1 then 0 else (mixedRadixTuple d m i).val)) ∧
    (st.2.2 = 0 → TupleDigitsAt digBase (mixedRadixTuple d (m + 1)) u)
  let rank (st : ℕ × (ℕ × ℕ)) (_ : Memory.State) : ℕ :=
    if st.2.2 = 0 then 0 else r + 1 - st.2.1
  have hbw := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) odometerDigitsCarryStep
    ((base, n), (digBase, k)) Inv rank 4
    (fun st _ ⟨_, _, hlive, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · have hle := (hlive hc).1
        simp only [rank, hc, ↓reduceIte] at h0; omega)
    (fun ⟨ok', ⟨j, cont⟩⟩ u ⟨hok1, hpres, hlive, _⟩ hcont => by
      obtain ⟨hj_le, hudig⟩ := hlive hcont
      dsimp only at hok1 hj_le hudig hcont
      have hj_lt : j < k := lt_of_le_of_lt hj_le hr_lt
      have hd_j : u.mem (outDBase base n + j) = d ⟨j, hj_lt⟩ :=
        (hpres _ (by omega)).trans (hord.2.2.1 ⟨j, hj_lt⟩)
      have hdj2 : 2 ≤ d ⟨j, hj_lt⟩ := hord.1 ⟨j, hj_lt⟩
      have hdig_j : u.mem (digBase + j) = (mixedRadixTuple d m ⟨j, hj_lt⟩).val := by
        simpa [Nat.lt_irrefl] using hudig ⟨j, hj_lt⟩
      have hlt_dj : (mixedRadixTuple d m ⟨j, hj_lt⟩).val < d ⟨j, hj_lt⟩ := by
        rw [mixedRadixTuple_val_eq hd_pos]; exact Nat.mod_lt _ (hd_pos _)
      have hcost : memoryCost (odometerDigitsCarryStep
          (((base, n), (digBase, k)), (ok', (j, cont)))) u ≤ 4 := by
        unfold odometerDigitsCarryStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read]
        by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
        · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read]
          by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
              u.mem (digBase + j) < u.mem (outDBase base n + j)
          · rw [ite_eq_left h2]
            by_cases h3 : u.mem (digBase + j) + 1 < u.mem (outDBase base n + j)
            · rw [ite_eq_left h3, memoryCost_bind', memoryCost_write, memoryCost_pure]
            · rw [ite_eq_right h3, memoryCost_bind', memoryCost_write, memoryCost_pure]
          · rw [ite_eq_right h2, memoryCost_pure]; omega
        · rw [ite_eq_right h1, memoryCost_pure]; omega
      refine ⟨hcost, ?_⟩
      unfold odometerDigitsCarryStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_left ⟨hok1, hcont, hj_lt⟩,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read, hd_j, hdig_j,
        ite_eq_left ⟨hdj2, hlt_dj⟩]
      by_cases hlt_r : j < r
      · have hmax : (mixedRadixTuple d m ⟨j, hj_lt⟩).val + 1 = d ⟨j, hj_lt⟩ := by
          rw [mixedRadixTuple_val_eq hd_pos]
          exact digit_eq_sub_one_of_lt_carryCount d m (j := ⟨j, hj_lt⟩) hlt_r
        rw [ite_eq_right (by omega), clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        refine ⟨⟨rfl, fun a ha => by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha,
          fun _ => ⟨by dsimp only; omega, fun i => ?_⟩, fun h => absurd h Nat.one_ne_zero⟩, ?_⟩
        · dsimp only
          by_cases hij : i.1 = j
          · rw [hij, Function.update_self]; simp
          · rw [Function.update_of_ne (by omega), hudig i]
            by_cases hil : i.1 < j
            · simp [hil, Nat.lt_succ_of_lt hil]
            · have : ¬ i.1 < j + 1 := by omega
              simp [hil, this]
        · simp only [rank, Nat.one_ne_zero, ↓reduceIte, hcont]; omega
      · have hjeq : j = r := by omega
        have hdig_lt : (mixedRadixTuple d m ⟨j, hj_lt⟩).val + 1 < d ⟨j, hj_lt⟩ := by
          rw [mixedRadixTuple_val_eq hd_pos]
          have h := digit_add_one_lt_of_eq_carryCount hd_pos m hr_lt
          have hj' : (⟨r, hr_lt⟩ : Fin k) = ⟨j, hj_lt⟩ := Fin.ext hjeq.symm
          dsimp only [r] at hjeq hj'
          simpa only [hj', hjeq] using h
        rw [ite_eq_left hdig_lt, clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        refine ⟨⟨rfl, fun a ha => by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha,
          fun h => absurd rfl h, fun _ i => ?_⟩, ?_⟩
        · dsimp only
          rw [mixedRadixTuple_succ_val hord.1 hm_prod i]
          by_cases hij : i.1 = j
          · have hi_eq : i = ⟨j, hj_lt⟩ := Fin.ext hij
            subst hi_eq; rw [Function.update_self]; dsimp only [r] at hjeq; simp [hjeq]
          · rw [Function.update_of_ne (by omega), hudig i]
            by_cases hil : i.1 < j
            · have : i.1 < carryCount d m := by omega
              simp [hil, this]
            · have h1 : ¬ i.1 < carryCount d m := by omega
              have h2 : i.1 ≠ carryCount d m := by omega
              simp [hil, h1, h2]
        · simp only [rank, ↓reduceIte, hcont]; omega)
    (k + 1) (1, (0, 1)) s
    ⟨rfl, fun _ _ => rfl, fun _ => ⟨Nat.zero_le _, fun i => by simp [hdig i]⟩,
      fun h => absurd h Nat.one_ne_zero⟩
    (by simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero]; omega)
  unfold odometerDigitsStep; dsimp only
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero, clientResult_bind, clientState_bind,
    clientResult_pure, clientState_pure]
  rcases hbw with ⟨hcost, ⟨hok1, _, _, hdone⟩, hstop⟩
  simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero] at hcost
  exact ⟨hcost, hok1, hdone (not_not.mp hstop)⟩

/-! ### 4. Semantic Evaluation Lemmas for Spec Modules -/

/-- `buildOdometerTableProg` leaves `dst[0] = z` whenever `digBase` is disjoint from `dstBase`. -/
theorem buildOdometerTableProg_mem_zero {base n digBase elemBase dstBase k z : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hz : z < n) (hdisj : dstBase < digBase ∨ digBase + k ≤ dstBase)
    (s : Memory.State) :
    ((Memory.spec 0).clientState s
      (buildOdometerTableProg (((base, n), (digBase, elemBase)), (dstBase, (k, z))))).mem
      (dstBase + 0) = z := by
  unfold buildOdometerTableProg; dsimp only
  rw [ite_eq_left ⟨hn, hk, hz⟩, clientState_bind, clientState_bind, clientState_bind,
    clientState_pure]
  set s2 := (Memory.spec 0).clientState
    ((Memory.spec 0).clientState s (fillRange ((digBase, 0), k))) (Memory.write (dstBase + 0) z)
  have hz2 : s2.mem (dstBase + 0) = z := by dsimp only [s2]; rw [clientState_write]; simp
  refine ((preservesAt_iterate_fst (a := dstBase + 0) (1, z) fun m _ ⟨ok, x⟩ =>
    ⟨fun t => ?_, fun t => ?_⟩) s2).trans hz2
  · unfold buildOdometerTableStep; dsimp only; rw [clientState_bind_read]
    by_cases hok : ok = 1
    · rw [ite_eq_left hok, clientState_bind]; split_ifs
      · rw [clientState_bind_write, clientState_pure]; dsimp only
        rw [Function.update_of_ne (by omega)]; exact preservesAt_odometerAddStep (by omega) t
      · rw [clientState_pure]; exact preservesAt_odometerAddStep (by omega) t
    · rw [ite_eq_right hok, clientState_pure]
  · unfold buildOdometerTableStep; dsimp only; rw [clientResult_bind_read]
    by_cases hok : ok = 1
    · rw [ite_eq_left hok, clientResult_bind]
      split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]
    · rw [ite_eq_right hok, clientResult_pure]

/-- Per-step cost bound `≤ 6` for `odometerAddCarryStep`. -/
theorem memoryCost_odometerAddCarryStep_le
    (d : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) (u : Memory.State) :
    memoryCost (odometerAddCarryStep d) u ≤ 6 := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨⟨digBase, elemBase⟩, k⟩⟩, ⟨⟨ok', x'⟩, ⟨j, cont⟩⟩⟩
  unfold odometerAddCarryStep; dsimp only
  refine le_trans (memoryCost_read_bind_le (k := 5) fun _ _ =>
    memoryCost_ite_le (k := 5) (memoryCost_read_bind_le (k := 4) fun _ _ =>
      memoryCost_read_bind_le (k := 3) fun _ _ => memoryCost_read_bind_le (k := 2) fun _ _ =>
        memoryCost_ite_le (k := 2) (memoryCost_read_bind_le (k := 1) fun _ _ =>
          memoryCost_ite_le (k := 1) (memoryCost_ite_le (k := 1)
            (memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _)
            (memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _))
          (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)) (by omega)

/-- Operational transition of `odometerAddCarryStep` on the valid branch. -/
theorem odometerAddCarryStep_of_ok {base n digBase elemBase k x' j cont dj dig ej xNext : ℕ}
    {u : Memory.State} (hc1 : 1 = 1 ∧ cont ≠ 0 ∧ j < k ∧ x' < n)
    (hdj : u.mem (outDBase base n + j) = dj) (hdig : u.mem (digBase + j) = dig)
    (hej : u.mem (elemBase + j) = ej) (hc2 : 2 ≤ dj ∧ dig < dj ∧ ej < n)
    (hxNext : u.mem (addAddr n x' ej) = xNext) (hxNext_lt : xNext < n) :
    let prog := odometerAddCarryStep (((base, n), ((digBase, elemBase), k)), ((1, x'), (j, cont)))
    (Memory.spec 0).clientResult u prog =
      (if dig + 1 < dj then ((1, xNext), (j + 1, 0)) else ((1, xNext), (j + 1, 1))) ∧
    (Memory.spec 0).clientState u prog =
      ⟨Function.update u.mem (digBase + j) (if dig + 1 < dj then dig + 1 else 0), u.frontier⟩ := by
  dsimp only; unfold odometerAddCarryStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hc1,
    clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, hdj, hdig, hej, ite_eq_left hc2,
    clientResult_bind_read, clientState_bind_read, hxNext, ite_eq_left hxNext_lt]
  by_cases hlt : dig + 1 < dj
  · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt, clientResult_bind_write,
      clientState_bind_write, clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt, clientResult_bind_write,
      clientState_bind_write, clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

/-- Operational reduction of `odometerAddStep` to its `boundedWhile` loop. -/
theorem odometerAddStep_run (base n digBase elemBase k ok x : ℕ) (s : Memory.State) :
    let wP := boundedWhile (fun _ st => st.2.2 ≠ 0) odometerAddCarryStep
      ((base, n), ((digBase, elemBase), k)) (k + 1) ((ok, x), (0, 1))
    let prog := odometerAddStep (((base, n), ((digBase, elemBase), k)), (ok, x))
    (Memory.spec 0).clientResult s prog = ((Memory.spec 0).clientResult s wP).1 ∧
    (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s wP := by
  dsimp only; unfold odometerAddStep; dsimp only
  rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational transition of `buildOdometerTableStep` on the valid branch. -/
theorem buildOdometerTableStep_of_ok {base n digBase elemBase dstBase k m x xNext : ℕ}
    {u : Memory.State}
    (hstep : (Memory.spec 0).clientResult u
      (odometerAddStep (((base, n), ((digBase, elemBase), k)), (1, x))) = (1, xNext))
    (hxNext : xNext < n) :
    let u1 := (Memory.spec 0).clientState u
      (odometerAddStep (((base, n), ((digBase, elemBase), k)), (1, x)))
    let prog :=
      buildOdometerTableStep ((((base, n), (digBase, elemBase)), (dstBase, k)), (m, (1, x)))
    (Memory.spec 0).clientResult u prog = (m + 1, (1, xNext)) ∧
    (Memory.spec 0).clientState u prog =
      ⟨Function.update u1.mem (dstBase + (m + 1)) xNext, u1.frontier⟩ := by
  dsimp only; unfold buildOdometerTableStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind, clientState_bind, hstep, ite_eq_left ⟨rfl, hxNext⟩,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational reduction of `buildOdometerTableProg` when `1 ≤ n ∧ k ≤ n ∧ z < n`. -/
theorem buildOdometerTableProg_of_ok {base n digBase elemBase dstBase k z : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hz : z < n) (s : Memory.State) :
    let s1 := (Memory.spec 0).clientState s (fillRange ((digBase, 0), k))
    let s2 : Memory.State := ⟨Function.update s1.mem (dstBase + 0) z, s1.frontier⟩
    let it := iterate buildOdometerTableStep (((base, n), (digBase, elemBase)), (dstBase, k))
      (n - 1) (0, (1, z))
    let prog := buildOdometerTableProg (((base, n), (digBase, elemBase)), (dstBase, (k, z)))
    (Memory.spec 0).clientResult s prog = ((Memory.spec 0).clientResult s2 it).2.1 ∧
    (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s2 it := by
  dsimp only; unfold buildOdometerTableProg; dsimp only
  rw [ite_eq_left ⟨hn, hk, hz⟩, clientResult_bind, clientState_bind,
    clientResult_bind_write, clientState_bind_write, clientResult_bind, clientState_bind,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- `odometerDigitsStep` always returns a boolean flag `≤ 1` when started with `ok ≤ 1`. -/
theorem odometerDigitsStep_res_le_one {base n digBase k ok : ℕ} (hok : ok ≤ 1) (s : Memory.State) :
    (Memory.spec 0).clientResult s (odometerDigitsStep (((base, n), (digBase, k)), ok)) ≤ 1 := by
  unfold odometerDigitsStep; dsimp only; rw [clientResult_bind, clientResult_pure]
  refine (boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) odometerDigitsCarryStep
    ((base, n), (digBase, k)) (fun st _ => st.1 ≤ 1 ∧ st.2.1 ≤ k)
    (fun st _ => if st.2.2 = 0 then 0 else k + 1 - st.2.1) 4
    (fun st _ hinv h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · simp only [hc, ↓reduceIte] at h0; omega)
    (fun ⟨ok', j, cont⟩ v hinv hcont => by
      dsimp only at hinv hcont
      have hcost : memoryCost (odometerDigitsCarryStep
          (((base, n), (digBase, k)), (ok', (j, cont)))) v ≤ 4 := by
        unfold odometerDigitsCarryStep; dsimp only
        refine le_trans (memoryCost_read_bind_le (k := 3) fun _ _ =>
          memoryCost_ite_le (k := 3) (memoryCost_read_bind_le (k := 2) fun _ _ =>
            memoryCost_read_bind_le (k := 1) fun _ _ =>
              memoryCost_ite_le (k := 1) (memoryCost_ite_le (k := 1)
                (memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _)
                (memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _))
              (Nat.zero_le _)) (Nat.zero_le _)) (by omega)
      refine ⟨hcost, ?_⟩
      unfold odometerDigitsCarryStep; dsimp only; rw [clientResult_bind_read]
      by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
      · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read]
        by_cases h2 : 2 ≤ v.mem (outDBase base n + j) ∧
            v.mem (digBase + j) < v.mem (outDBase base n + j)
        · rw [ite_eq_left h2]
          by_cases h3 : v.mem (digBase + j) + 1 < v.mem (outDBase base n + j)
          · rw [ite_eq_left h3, clientResult_bind_write, clientResult_pure]
            exact ⟨⟨le_rfl, by dsimp only; omega⟩, by simp only [hcont, ↓reduceIte]; omega⟩
          · rw [ite_eq_right h3, clientResult_bind_write, clientResult_pure]
            exact ⟨⟨le_rfl, by dsimp only; omega⟩,
              by simp only [hcont, Nat.one_ne_zero, ↓reduceIte]; omega⟩
        · rw [ite_eq_right h2, clientResult_pure]
          exact ⟨⟨Nat.zero_le 1, hinv.2⟩, by simp only [hcont, ↓reduceIte]; omega⟩
      · rw [ite_eq_right h1, clientResult_pure]
        exact ⟨⟨hinv.1, hinv.2⟩, by simp only [hcont, ↓reduceIte]; omega⟩)
    (k + 1) (ok, (0, 1)) s ⟨hok, Nat.zero_le k⟩
    (by simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero]; omega)).2.1.1

end Papers.arxiv_2608_07272
