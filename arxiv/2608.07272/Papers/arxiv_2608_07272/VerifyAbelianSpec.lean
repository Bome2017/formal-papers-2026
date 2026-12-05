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

public import Papers.arxiv_2608_07272.VerifyAbelianProg
import Mathlib.Tactic.Linarith

/-!
# Functional Specifications of Odometer and Abelian-Verification Subroutines

This module establishes the exact functional specifications of the shared odometer table builder
(`buildOdometerTableProg`), bijection checker (`checkTauBijectionProg`), and nested-odometer
addition-table verifier (`checkAddTableProg`) used by Algorithms 1 and 2 of Youlong Ding,
*"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`).

## Main results

* `Papers.arxiv_2608_07272.mixedRadixTuple_zero`, `Papers.arxiv_2608_07272.mixedRadixRank_zero`,
  `Papers.arxiv_2608_07272.mixedRadixRank_unitVec`,
  `Papers.arxiv_2608_07272.prefixProd_lt_prod`: mixed-radix helper identities.
* `Papers.arxiv_2608_07272.buildOdometerTableProg_entry_zero`: unconditional preservation of
  entry `dstBase + 0 = z`.
* `Papers.arxiv_2608_07272.buildOdometerTableProg_spec`: reusable exact-table specification
  (shared between Algorithm 1 for `τ` and Algorithm 2 for generator rows `φ_i`).
* `Papers.arxiv_2608_07272.checkTauBijectionProg_spec`: soundness and completeness of the
  bijection / inverse / generator-extraction routine.
* `Papers.arxiv_2608_07272.checkAddTableProg_spec`: soundness and completeness of the `O(n²)`
  nested-odometer addition-table check.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 1. Mixed-Radix Helpers and Reusable Odometer Table Specification -/

/-- `mixedRadixTuple d 0 = 0` for any radix tuple `d`. -/
theorem mixedRadixTuple_zero {k : ℕ} (d : Fin k → ℕ) :
    mixedRadixTuple d 0 = 0 := by
  funext i
  rw [mixedRadixTuple_apply, Nat.zero_div, Nat.zero_mod, Nat.cast_zero]
  rfl

/-- `mixedRadixRank d 0 = 0` whenever all radices are positive. -/
theorem mixedRadixRank_zero {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    mixedRadixRank d 0 = 0 := by
  have hprod : 0 < ∏ i : Fin k, d i := Finset.prod_pos fun i _ => hd i
  rw [← mixedRadixTuple_zero d, mixedRadixRank_mixedRadixTuple hd hprod]

/-- `mixedRadixRank d (unitVec d i) = prefixProd d i.1` when every radix satisfies `2 ≤ d j`. -/
theorem mixedRadixRank_unitVec {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (hd : ∀ i, 2 ≤ d i) (i : Fin k) :
    mixedRadixRank d (unitVec d i) = prefixProd d i.1 := by
  have hd_pos : ∀ j, 0 < d j := fun j => by have := hd j; omega
  have h := mixedRadixRank_add_unitVec hd (0 : TupleGroup d) i
  have h0 : ((0 : TupleGroup d) i).val = 0 := by
    change (0 : ZMod (d i)).val = 0; exact ZMod.val_zero
  have hlt : ((0 : TupleGroup d) i).val + 1 < d i := by rw [h0]; have := hd i; omega
  rw [ite_eq_left hlt, zero_add, mixedRadixRank_zero hd_pos, Nat.zero_add] at h
  exact h

/-- `prefixProd d i.1 < ∏ j, d j` when all radices are at least `2`. -/
theorem prefixProd_lt_prod {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i) (i : Fin k) :
    prefixProd d i.1 < ∏ j : Fin k, d j := by
  have hd_pos : ∀ j, 0 < d j := fun j => by have := hd j; omega
  have h1 : prefixProd d (i.1 + 1) ≤ ∏ j : Fin k, d j := by
    rw [← prefixProd_full]; exact prefixProd_mono hd_pos i.2 le_rfl
  have h2 : prefixProd d (i.1 + 1) = prefixProd d i.1 * d i := prefixProd_succ d i.2
  have hpp_pos : 0 < prefixProd d i.1 := prefixProd_pos hd_pos i.1
  have hdi : 2 ≤ d i := hd i
  nlinarith

/-- Unconditional entry-0 preservation of `buildOdometerTableProg`: whenever `1 ≤ n`, `k ≤ n`,
`z < n`, and `digBase` is disjoint from `dstBase`, entry `dstBase + 0` holds `z` after
`buildOdometerTableProg`. -/
theorem buildOdometerTableProg_entry_zero {base n digBase elemBase dstBase k z : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hz : z < n)
    (hdisj_dst_dig : dstBase + n ≤ digBase ∨ digBase + k ≤ dstBase) (s : Memory.State) :
    ((Memory.spec 0).clientState s
      (buildOdometerTableProg (((base, n), (digBase, elemBase)), (dstBase, (k, z))))).mem
      (dstBase + 0) = z :=
  buildOdometerTableProg_mem_zero hn hk hz (hdisj_dst_dig.imp (by omega) id) s

/-- Exact value evolution of `odometerAddStep` along a homomorphism-like table `f : TupleGroup d →
Fin n` satisfying `A (f t) (elem j) = f (t + unitVec d j)`. -/
private theorem odometerAddStep_value_spec {base n digBase elemBase k m : ℕ}
    {A : Fin n → Fin n → Fin n} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (hdisj_d : outDBase base n + k ≤ digBase ∨ digBase + k ≤ outDBase base n)
    (hdisj_elem : elemBase + k ≤ digBase ∨ digBase + k ≤ elemBase)
    (hdisj_add : 2 + n * n ≤ digBase)
    (hm : m + 1 < n) (elem : Fin k → Fin n) (f : TupleGroup d → Fin n)
    (hstep : ∀ (t : TupleGroup d) (j : Fin k), A (f t) (elem j) = f (t + unitVec d j))
    {s : Memory.State} (hL : TableLoaded A s) (hord : OrdersAndStridesLoaded base n d s)
    (helem : ∀ j : Fin k, s.mem (elemBase + j.1) = (elem j).1)
    (hdig : TupleDigitsAt digBase (mixedRadixTuple d m) s) :
    let prog := odometerAddStep
      (((base, n), ((digBase, elemBase), k)), (1, (f (mixedRadixTuple d m)).1))
    (Memory.spec 0).clientResult s prog = (1, (f (mixedRadixTuple d (m + 1))).1) ∧
    TupleDigitsAt digBase (mixedRadixTuple d (m + 1)) ((Memory.spec 0).clientState s prog) := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hm_prod : m + 1 < ∏ i : Fin k, d i := hord.2.1.symm ▸ hm
  have hr_lt : carryCount d m < k := carryCount_lt hd_pos hm_prod
  let r := carryCount d m
  let partialInc (j : ℕ) : TupleGroup d := fun i => if i.1 < j then (1 : ZMod (d i)) else 0
  have hinc_zero : partialInc 0 = 0 := funext fun i => by simp [partialInc]
  have hinc_succ : ∀ j (hj : j < k),
      partialInc (j + 1) = partialInc j + unitVec d ⟨j, hj⟩ := fun j hj => by
    funext i
    simp only [partialInc, Pi.add_apply, unitVec_apply]
    by_cases hij : i.1 < j
    · have h1 : i.1 < j + 1 := Nat.lt_succ_of_lt hij
      have h2 : i ≠ ⟨j, hj⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hij
      simp [hij, h1, h2]
    · by_cases heq : i.1 = j
      · have h2 : i = ⟨j, hj⟩ := Fin.ext heq; simp [h2]
      · have h1 : ¬ i.1 < j + 1 := by omega
        have h2 : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
        simp [hij, h1, h2]
  have hinc_final : mixedRadixTuple d m + partialInc (r + 1) = mixedRadixTuple d (m + 1) :=
    mixedRadixTuple_add_carry_eq hd_pos hm_prod
  let Inv (st : (ℕ × ℕ) × (ℕ × ℕ)) (u : Memory.State) : Prop :=
    st.1.1 = 1 ∧
    (∀ a, a < digBase ∨ digBase + k ≤ a → u.mem a = s.mem a) ∧
    (st.2.2 ≠ 0 → st.2.1 ≤ r ∧
      st.1.2 = (f (mixedRadixTuple d m + partialInc st.2.1)).1 ∧
      (∀ i : Fin k, u.mem (digBase + i.1) =
        if i.1 < st.2.1 then 0 else (mixedRadixTuple d m i).val)) ∧
    (st.2.2 = 0 →
      st.1.2 = (f (mixedRadixTuple d (m + 1))).1 ∧
      TupleDigitsAt digBase (mixedRadixTuple d (m + 1)) u)
  let rank (st : (ℕ × ℕ) × (ℕ × ℕ)) (_ : Memory.State) : ℕ :=
    if st.2.2 = 0 then 0 else r + 1 - st.2.1
  have hbw := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) odometerAddCarryStep
    ((base, n), ((digBase, elemBase), k)) Inv rank 6
    (fun st _ ⟨_, _, hlive, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · have hle := (hlive hc).1; simp only [rank, hc, ↓reduceIte] at h0; omega)
    (fun ⟨⟨ok', x'⟩, ⟨j, cont⟩⟩ u ⟨hok1, hpres, hlive, _⟩ hcont => by
      obtain ⟨hj_le, hx_eq, hudig⟩ := hlive hcont
      dsimp only at hok1 hj_le hx_eq hudig hcont
      have hj_lt : j < k := lt_of_le_of_lt hj_le hr_lt
      let tCur : TupleGroup d := mixedRadixTuple d m + partialInc j
      have hx_lt : x' < n := hx_eq ▸ (f tCur).2
      have hd_j : u.mem (outDBase base n + j) = d ⟨j, hj_lt⟩ :=
        (hpres _ (by omega)).trans (hord.2.2.1 ⟨j, hj_lt⟩)
      have hdj2 : 2 ≤ d ⟨j, hj_lt⟩ := hord.1 ⟨j, hj_lt⟩
      have hdig_j : u.mem (digBase + j) = (mixedRadixTuple d m ⟨j, hj_lt⟩).val := by
        simpa [Nat.lt_irrefl] using hudig ⟨j, hj_lt⟩
      have hlt_dj : (mixedRadixTuple d m ⟨j, hj_lt⟩).val < d ⟨j, hj_lt⟩ := ZMod.val_lt _
      have helem_j : u.mem (elemBase + j) = (elem ⟨j, hj_lt⟩).1 :=
        (hpres _ (by omega)).trans (helem ⟨j, hj_lt⟩)
      have hadd_eq : u.mem (addAddr n x' (elem ⟨j, hj_lt⟩).1) =
          (f (tCur + unitVec d ⟨j, hj_lt⟩)).1 := by
        have haddr_lt : addAddr n x' (elem ⟨j, hj_lt⟩).1 < digBase := by
          nlinarith [hx_lt, (elem ⟨j, hj_lt⟩).2]
        rw [hpres _ (Or.inl haddr_lt)]
        have hread := hL.2 (f tCur) (elem ⟨j, hj_lt⟩)
        rw [← hx_eq] at hread
        rw [hread, hstep]
      refine ⟨memoryCost_odometerAddCarryStep_le _ u, ?_⟩
      subst hok1
      have hsc := odometerAddCarryStep_of_ok ⟨rfl, hcont, hj_lt, hx_lt⟩ hd_j hdig_j helem_j
        ⟨hdj2, hlt_dj, (elem ⟨j, hj_lt⟩).2⟩ hadd_eq (f (tCur + unitVec d ⟨j, hj_lt⟩)).2
      rw [hsc.1, hsc.2]
      have htNext : tCur + unitVec d ⟨j, hj_lt⟩ = mixedRadixTuple d m + partialInc (j + 1) := by
        dsimp only [tCur]; rw [hinc_succ j hj_lt, add_assoc]
      by_cases hlt_r : j < r
      · have hmax : (mixedRadixTuple d m ⟨j, hj_lt⟩).val + 1 = d ⟨j, hj_lt⟩ := by
          rw [mixedRadixTuple_val_eq hd_pos]
          exact digit_eq_sub_one_of_lt_carryCount d m (j := ⟨j, hj_lt⟩) hlt_r
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        refine ⟨⟨rfl,
          fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha,
          fun _ => ⟨by dsimp only; omega, by dsimp only; rw [htNext], fun i => ?_⟩,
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
        have htFin : tCur + unitVec d ⟨j, hj_lt⟩ = mixedRadixTuple d (m + 1) := by
          rw [htNext, hjeq, hinc_final]
        rw [ite_eq_left hdig_lt, ite_eq_left hdig_lt]
        refine ⟨⟨rfl,
          fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha,
          fun h => absurd rfl h,
          fun _ => ⟨by dsimp only; rw [htFin], fun i => ?_⟩⟩, ?_⟩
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
    (k + 1) ((1, (f (mixedRadixTuple d m)).1), (0, 1)) s
    ⟨rfl, fun _ _ => rfl,
      fun _ => ⟨Nat.zero_le _, by simp [hinc_zero], fun i => by simp [hdig i]⟩,
      fun h => absurd h Nat.one_ne_zero⟩
    (by simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero]; omega)
  have hod := odometerAddStep_run base n digBase elemBase k 1 (f (mixedRadixTuple d m)).1 s
  dsimp only
  rw [hod.1, hod.2]
  rcases hbw with ⟨_, ⟨hok1, _, _, hdone⟩, hstop⟩
  obtain ⟨hx_fin, hdig_fin⟩ := hdone (not_not.mp hstop)
  exact ⟨Prod.ext hok1 hx_fin, hdig_fin⟩

/-- Reusable exact-table specification of `buildOdometerTableProg` (shared between Algorithm 1 for
`τ` and Algorithm 2 for generator rows `φ_i`): if `f : TupleGroup d → Fin n` starts at `(f 0).1 = z`
and obeys `A (f t) (elem j) = f (t + unitVec d j)`, then `buildOdometerTableProg` returns `1` and
writes `dstBase[m] = (f (mixedRadixTuple d m)).1` for all `m < n`. -/
theorem buildOdometerTableProg_spec {base n digBase elemBase dstBase k z : ℕ}
    {A : Fin n → Fin n → Fin n} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (hn : 1 ≤ n)
    (hdisj_d : outDBase base n + k ≤ digBase ∨ digBase + k ≤ outDBase base n)
    (hdisj_elem_dig : elemBase + k ≤ digBase ∨ digBase + k ≤ elemBase)
    (hdisj_dst_dig : dstBase + n ≤ digBase ∨ digBase + k ≤ dstBase)
    (hdisj_dst_d : dstBase + n ≤ outDBase base n ∨ outDBase base n + k ≤ dstBase)
    (hdisj_dst_s : dstBase + n ≤ strideBase base n ∨ strideBase base n + k ≤ dstBase)
    (hdisj_dst_elem : dstBase + n ≤ elemBase ∨ elemBase + k ≤ dstBase)
    (hdisj_dig_s : strideBase base n + k ≤ digBase ∨ digBase + k ≤ strideBase base n)
    (hdisj_dig_add : 2 + n * n ≤ digBase) (hdisj_dst_add : 2 + n * n ≤ dstBase)
    (elem : Fin k → Fin n) (f : TupleGroup d → Fin n)
    (hf0 : (f 0).1 = z)
    (hstep : ∀ (t : TupleGroup d) (j : Fin k), A (f t) (elem j) = f (t + unitVec d j))
    {s : Memory.State} (hL : TableLoaded A s) (hord : OrdersAndStridesLoaded base n d s)
    (helem : ∀ j : Fin k, s.mem (elemBase + j.1) = (elem j).1) :
    let prog := buildOdometerTableProg (((base, n), (digBase, elemBase)), (dstBase, (k, z)))
    (Memory.spec 0).clientResult s prog = 1 ∧
    ∀ m < n, ((Memory.spec 0).clientState s prog).mem (dstBase + m) =
      (f (mixedRadixTuple d m)).1 := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hk_le : k ≤ n :=
    le_trans (length_le_log_of_two_le hord.1 hord.2.1) (Nat.log_le_self 2 n)
  have hz_lt : z < n := hf0 ▸ (f 0).2
  have hbot := buildOdometerTableProg_of_ok (base := base) (digBase := digBase)
    (elemBase := elemBase) (dstBase := dstBase) hn hk_le hz_lt s
  dsimp only
  rw [hbot.1, hbot.2]
  let s1 := (Memory.spec 0).clientState s (fillRange ((digBase, 0), k))
  let s2 : Memory.State := ⟨Function.update s1.mem (dstBase + 0) z, s1.frontier⟩
  have hs1 := fillRange_spec digBase 0 k s
  have hpres2 : ∀ a, (a < digBase ∨ digBase + k ≤ a) → (a < dstBase ∨ dstBase + n ≤ a) →
      s2.mem a = s.mem a := fun a ha1 ha2 => by
    dsimp only [s2]; rw [Function.update_of_ne (by omega), hs1.2.1 a ha1]
  have hL2 : TableLoaded A s2 := ⟨hpres2 1 (by omega) (by omega) ▸ hL.1, fun x y => by
    have ha : addAddr n x.1 y.1 < 2 + n * n := by nlinarith [x.2, y.2]
    exact (hpres2 _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hL.2 x y)⟩
  have hord2 : OrdersAndStridesLoaded base n d s2 :=
    ⟨hord.1, hord.2.1,
      fun j => (hpres2 _ (by omega) (by omega)).trans (hord.2.2.1 j),
      fun j => (hpres2 _ (by omega) (by omega)).trans (hord.2.2.2 j)⟩
  have helem2 : ∀ j : Fin k, s2.mem (elemBase + j.1) = (elem j).1 :=
    fun j => (hpres2 _ (by omega) (by omega)).trans (helem j)
  have hdig2 : TupleDigitsAt digBase (mixedRadixTuple d 0) s2 := fun j => by
    dsimp only [s2]
    rw [mixedRadixTuple_val_eq hd_pos, Nat.zero_div, Nat.zero_mod,
      Function.update_of_ne (by omega), hs1.1 j.1 j.2]
  have hdst2 : ∀ r ≤ 0, s2.mem (dstBase + r) = (f (mixedRadixTuple d r)).1 := fun r hr => by
    obtain rfl : r = 0 := by omega
    dsimp only [s2]; rw [Function.update_self, mixedRadixTuple_zero, hf0]
  have hinv := iterate_invariant_of buildOdometerTableStep
    (((base, n), (digBase, elemBase)), (dstBase, k))
    (fun rem (st : ℕ × (ℕ × ℕ)) u =>
      st.1 + rem = n - 1 ∧ st.2.1 = 1 ∧ st.2.2 = (f (mixedRadixTuple d st.1)).1 ∧
      TableLoaded A u ∧ OrdersAndStridesLoaded base n d u ∧
      (∀ j : Fin k, u.mem (elemBase + j.1) = (elem j).1) ∧
      TupleDigitsAt digBase (mixedRadixTuple d st.1) u ∧
      (∀ r ≤ st.1, u.mem (dstBase + r) = (f (mixedRadixTuple d r)).1))
    (fun rem ⟨m, ok, x⟩ u ⟨hsum, hok, hx, huL, huord, huelem, hudig, hudst⟩ => by
      dsimp only at hsum hok hx
      subst hok
      subst hx
      have hm_lt : m + 1 < n := by omega
      have hstep_val := odometerAddStep_value_spec hdisj_d hdisj_elem_dig hdisj_dig_add
        hm_lt elem f hstep huL huord huelem hudig
      have hpres_od : ∀ a, a < digBase ∨ digBase + k ≤ a →
          ((Memory.spec 0).clientState u
            (odometerAddStep (((base, n), ((digBase, elemBase), k)),
              (1, (f (mixedRadixTuple d m)).1)))).mem a = u.mem a :=
        fun a ha => preservesAt_odometerAddStep ha u
      have hbs := buildOdometerTableStep_of_ok (dstBase := dstBase) (m := m) hstep_val.1
        (f (mixedRadixTuple d (m + 1))).2
      rw [hbs.1, hbs.2]
      refine ⟨by omega, rfl, rfl,
        ⟨by dsimp only; rw [Function.update_of_ne (by omega),
              hpres_od 1 (Or.inl (by omega)), huL.1],
         fun a b => by
           have ha : addAddr n a.1 b.1 < 2 + n * n := by
             nlinarith [a.2, b.2]
           dsimp only
           rw [Function.update_of_ne (by omega), hpres_od (addAddr n a.1 b.1) (Or.inl (by omega)),
             huL.2 a b]⟩,
        ⟨huord.1, huord.2.1,
         fun j => by
           dsimp only
           rw [Function.update_of_ne (by omega), hpres_od (outDBase base n + j.1) (by omega),
             huord.2.2.1 j],
         fun j => by
           dsimp only
           rw [Function.update_of_ne (by omega), hpres_od (strideBase base n + j.1) (by omega),
             huord.2.2.2 j]⟩,
        fun j => by
          dsimp only
          rw [Function.update_of_ne (by omega), hpres_od (elemBase + j.1) (by omega), huelem j],
        fun j => by
          dsimp only; rw [Function.update_of_ne (by omega)]; exact hstep_val.2 j,
        fun r hr => by
          dsimp only
          by_cases hrm : r = m + 1
          · subst hrm; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega), hpres_od (dstBase + r) (by omega),
              hudst r (by omega)]⟩)
    (n := n - 1) (a := (0, (1, z))) (s := s2)
    ⟨Nat.zero_add _, rfl, by rw [mixedRadixTuple_zero, hf0], hL2, hord2, helem2, hdig2, hdst2⟩
  refine ⟨hinv.2.1, fun m hm => ?_⟩
  have hm_eq : ((Memory.spec 0).clientResult s2
      (iterate buildOdometerTableStep (((base, n), (digBase, elemBase)), (dstBase, k))
        (n - 1) (0, (1, z)))).1 = n - 1 := by
    have := hinv.1; omega
  exact hinv.2.2.2.2.2.2.2 m (by omega)

/-! ### 2. Exact Specifications of `checkTauBijectionProg` and `checkAddTableProg` -/

/-- Exact soundness and completeness specification of `checkTauBijectionProg`:
on acceptance (`res = 1`), `τ[0..n-1]` is a bijection `Fin n ≃ Fin n`, `σ[0..n-1]` is its exact
inverse, and `outG[i] = τ[stride[i]]` for all `i < k`. Conversely, if `τ` is a bijection on `Fin n`,
`checkTauBijectionProg` returns `1`. -/
theorem checkTauBijectionProg_spec {base n k : ℕ} {d : Fin k → ℕ}
    {s : Memory.State} (hord : OrdersAndStridesLoaded base n d s) :
    let prog := checkTauBijectionProg ((base, n), k)
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    (res = 1 →
      (∀ r < n, s'.mem (tauBase base n + r) < n) ∧
      (∀ v < n, s'.mem (sigmaBase base n + v) < n) ∧
      ∃ τ : Fin n ≃ Fin n,
        (∀ r : Fin n, s'.mem (tauBase base n + r.1) = (τ r).1) ∧
        (∀ v : Fin n, s'.mem (sigmaBase base n + v.1) = (τ.symm v).1) ∧
        (∀ i : Fin k, s'.mem (outGBase base n + i.1) =
          (τ ⟨prefixProd d i.1, hord.2.1 ▸ prefixProd_lt_prod hord.1 i⟩).1)) ∧
    ((∃ τ : Fin n ≃ Fin n, ∀ r : Fin n, s.mem (tauBase base n + r.1) = (τ r).1) →
      res = 1) := by
  have hk_le : k ≤ n :=
    le_trans (length_le_log_of_two_le hord.1 hord.2.1) (Nat.log_le_self 2 n)
  let s1 := (Memory.spec 0).clientState s (fillRange ((seenTauBase base n, 0), n))
  have hs1 := fillRange_spec (seenTauBase base n) 0 n s
  have htau1 : ∀ r < n, s1.mem (tauBase base n + r) = s.mem (tauBase base n + r) :=
    fun r hr => hs1.2.1 _ (Or.inl (by grind))
  have hstr1 : ∀ i : Fin k, s1.mem (strideBase base n + i.1) = prefixProd d i.1 := fun i =>
    (hs1.2.1 _ (Or.inl (by grind))).trans (hord.2.2.2 i)
  let BijInv (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
    st.1 + rem = n ∧
    (∀ r < n, u.mem (tauBase base n + r) = s.mem (tauBase base n + r)) ∧
    (∀ i : Fin k, u.mem (strideBase base n + i.1) = prefixProd d i.1) ∧
    (st.2 = 1 ↔ (∀ j < st.1, s.mem (tauBase base n + j) < n) ∧
      (∀ j₁ < st.1, ∀ j₂ < st.1,
        s.mem (tauBase base n + j₁) = s.mem (tauBase base n + j₂) → j₁ = j₂)) ∧
    (st.2 = 1 →
      (∀ v < n, u.mem (seenTauBase base n + v) = 0 ↔
        ∀ j < st.1, s.mem (tauBase base n + j) ≠ v) ∧
      (∀ j < st.1, u.mem (sigmaBase base n + s.mem (tauBase base n + j)) = j))
  have hbij := iterate_invariant_of checkTauBijStep (base, n) BijInv
    (fun rem ⟨r, ok⟩ u ⟨hsum, htau_u, hstr_u, hiff, hinv⟩ => by
      dsimp only at hsum hiff hinv
      have hcb := checkTauBijStep_run base n r ok u
      rw [hcb.1, hcb.2]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, ite_eq_left hok, htau_u r (by omega)]
        obtain ⟨hlt_prev, hinj_prev⟩ := hiff.mp hok
        obtain ⟨hseen, hsig⟩ := hinv hok
        by_cases hv : s.mem (tauBase base n + r) < n
        · rw [ite_eq_left hv, ite_eq_left hv]
          by_cases h0 : u.mem (seenTauBase base n + s.mem (tauBase base n + r)) = 0
          · rw [ite_eq_left h0, ite_eq_left h0]
            have hfresh : ∀ j < r, s.mem (tauBase base n + j) ≠ s.mem (tauBase base n + r) :=
              (hseen _ hv).mp h0
            refine ⟨by omega,
              fun j hj => by
                dsimp only
                rw [Function.update_of_ne (by grind),
                  Function.update_of_ne (by grind),
                  htau_u j hj],
              fun i => by
                dsimp only
                rw [Function.update_of_ne (by grind),
                  Function.update_of_ne (by grind),
                  hstr_u i],
              ⟨fun _ => ⟨fun j hj => by
                  by_cases hjr : j = r
                  · exact hjr ▸ hv
                  · exact hlt_prev j (by omega),
                fun j₁ hj₁ j₂ hj₂ heq => by
                  by_cases h1r : j₁ = r
                  · by_cases h2r : j₂ = r
                    · omega
                    · exact absurd (heq.symm.trans (by rw [h1r])) (hfresh j₂ (by omega))
                  · by_cases h2r : j₂ = r
                    · exact absurd (heq.trans (by rw [h2r])) (hfresh j₁ (by omega))
                    · exact hinj_prev j₁ (by omega) j₂ (by omega) heq⟩, fun _ => rfl⟩,
              fun _ => ⟨fun v hv_lt => by
                dsimp only
                rw [Function.update_of_ne (by grind)]
                by_cases hveq : v = s.mem (tauBase base n + r)
                · rw [hveq, Function.update_self]
                  exact ⟨fun h => absurd h Nat.one_ne_zero,
                    fun h => absurd rfl (h r (Nat.lt_succ_self r))⟩
                · rw [Function.update_of_ne (by omega), hseen v hv_lt]
                  exact ⟨fun h j hj => by
                      by_cases hjr : j = r
                      · subst hjr; exact Ne.symm hveq
                      · exact h j (by omega),
                    fun h j hj => h j (by omega)⟩,
                fun j hj => by
                  dsimp only
                  by_cases hjr : j = r
                  · subst hjr; rw [Function.update_self]
                  · have hne : s.mem (tauBase base n + j) ≠ s.mem (tauBase base n + r) :=
                      hfresh j (by omega)
                    have hlt_j : s.mem (tauBase base n + j) < n := hlt_prev j (by omega)
                    rw [Function.update_of_ne (by omega),
                      Function.update_of_ne (by grind),
                      hsig j (by omega)]⟩⟩
          · rw [ite_eq_right h0, ite_eq_right h0]
            refine ⟨by omega, htau_u, hstr_u,
              ⟨fun h => absurd h Nat.zero_ne_one, fun ⟨_, hinj⟩ => by
                have hnot : ¬∀ j < r, s.mem (tauBase base n + j) ≠ s.mem (tauBase base n + r) :=
                  fun h => h0 ((hseen _ hv).mpr h)
                exfalso; apply hnot; intro j hj heq
                have := hinj j (by omega) r (Nat.lt_succ_self r) heq
                omega⟩,
              fun h => absurd h Nat.zero_ne_one⟩
        · rw [ite_eq_right hv, ite_eq_right hv]
          refine ⟨by omega, htau_u, hstr_u,
            ⟨fun h => absurd h Nat.zero_ne_one,
              fun ⟨hlt, _⟩ => absurd (hlt r (Nat.lt_succ_self r)) hv⟩,
            fun h => absurd h Nat.zero_ne_one⟩
      · rw [ite_eq_right hok, ite_eq_right hok]
        refine ⟨by omega, htau_u, hstr_u,
          ⟨fun h => absurd h Nat.zero_ne_one, fun ⟨hlt, hinj⟩ =>
            absurd (hiff.mpr ⟨fun j hj => hlt j (by omega),
              fun j₁ hj₁ j₂ hj₂ => hinj j₁ (by omega) j₂ (by omega)⟩) hok⟩,
          fun h => absurd h Nat.zero_ne_one⟩)
    (n := n) (a := (0, 1)) (s := s1)
    ⟨Nat.zero_add _, htau1, hstr1,
      ⟨fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        fun _ => rfl⟩,
      fun _ => ⟨fun v hv => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => hs1.1 v hv⟩,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  let stBij := (Memory.spec 0).clientResult s1 (iterate checkTauBijStep (base, n) n (0, 1))
  let s2 := (Memory.spec 0).clientState s1 (iterate checkTauBijStep (base, n) n (0, 1))
  have hst1 : stBij.1 = n := by have := hbij.1; omega
  have hiff_all : stBij.2 = 1 ↔ (∀ j < n, s.mem (tauBase base n + j) < n) ∧
      (∀ j₁ < n, ∀ j₂ < n,
        s.mem (tauBase base n + j₁) = s.mem (tauBase base n + j₂) → j₁ = j₂) := by
    dsimp only [stBij] at hst1 ⊢
    simpa only [hst1] using hbij.2.2.2.1
  have hct := checkTauBijectionProg_of_le (base := base) hk_le s
  dsimp only [stBij, s2] at hst1 hiff_all ⊢
  rw [hct.1, hct.2]
  constructor
  · intro hres
    have hst2 : stBij.2 = 1 := by
      by_contra hne
      rw [ite_eq_right hne] at hres
      exact Nat.zero_ne_one hres
    rw [ite_eq_left hst2]
    obtain ⟨hlt_all, hinj_all⟩ := hiff_all.mp hst2
    obtain ⟨_, hsig_all⟩ := hbij.2.2.2.2 hst2
    rw [hst1] at hsig_all
    let fτ : Fin n → Fin n := fun r => ⟨s.mem (tauBase base n + r.1), hlt_all r.1 r.2⟩
    have hfτ_inj : Function.Injective fτ := fun r₁ r₂ heq =>
      Fin.ext (hinj_all r₁.1 r₁.2 r₂.1 r₂.2 (congrArg Fin.val heq))
    have hfτ_bij : Function.Bijective fτ := Finite.injective_iff_bijective.mp hfτ_inj
    let τ : Fin n ≃ Fin n := Equiv.ofBijective fτ hfτ_bij
    have hcp := iterate_invariant_of copyGenFromTauStep (base, n)
      (fun rem i u =>
        i + rem = k ∧
        (∀ r < n, u.mem (tauBase base n + r) = s.mem (tauBase base n + r)) ∧
        (∀ v < n, u.mem (sigmaBase base n + v) = s2.mem (sigmaBase base n + v)) ∧
        (∀ j : Fin k, u.mem (strideBase base n + j.1) = prefixProd d j.1) ∧
        (∀ j : Fin k, j.1 < i → u.mem (outGBase base n + j.1) =
          (τ ⟨prefixProd d j.1, hord.2.1 ▸ prefixProd_lt_prod hord.1 j⟩).1))
      (fun rem i u ⟨hsum, htau_u, hsig_u, hstr_u, hgen_u⟩ => by
        have hi_lt : i < k := by omega
        have hsi_lt : prefixProd d i < n :=
          hord.2.1 ▸ prefixProd_lt_prod hord.1 ⟨i, hi_lt⟩
        have hsi : u.mem (strideBase base n + i) = prefixProd d i := hstr_u ⟨i, hi_lt⟩
        have hcg := copyGenFromTauStep_of_lt hsi hsi_lt
        rw [hcg.1, hcg.2, htau_u _ hsi_lt]
        refine ⟨by omega,
          fun r hr => by
            dsimp only
            rw [Function.update_of_ne (by grind), htau_u r hr],
          fun v hv => by
            dsimp only
            rw [Function.update_of_ne (by grind), hsig_u v hv],
          fun j => by
            dsimp only
            rw [Function.update_of_ne (by grind), hstr_u j],
          fun j hj => by
            dsimp only
            by_cases hji : j.1 = i
            · have hj_eq : j = ⟨i, hi_lt⟩ := Fin.ext hji
              subst hj_eq; rw [Function.update_self]; rfl
            · rw [Function.update_of_ne (by omega)]; exact hgen_u j (by omega)⟩)
      (n := k) (a := 0) (s := s2)
      ⟨Nat.zero_add _, hbij.2.1, fun _ _ => rfl, hbij.2.2.1,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    have hfin_i : (Memory.spec 0).clientResult s2
        (iterate copyGenFromTauStep (base, n) k 0) = k := by
      have := hcp.1; omega
    have hsig_val : ∀ v : Fin n,
        ((Memory.spec 0).clientState s2 (iterate copyGenFromTauStep (base, n) k 0)).mem
          (sigmaBase base n + v.1) = (τ.symm v).1 := fun v => by
      rw [hcp.2.2.1 v.1 v.2]
      have htv : s.mem (tauBase base n + (τ.symm v).1) = v.1 :=
        congrArg Fin.val (τ.apply_symm_apply v)
      rw [← htv]
      exact hsig_all (τ.symm v).1 (τ.symm v).2
    refine ⟨fun r hr => by rw [hcp.2.1 r hr]; exact hlt_all r hr,
      fun v hv => by rw [hsig_val ⟨v, hv⟩]; exact (τ.symm ⟨v, hv⟩).2,
      τ, fun r => hcp.2.1 r.1 r.2, hsig_val, fun i => hcp.2.2.2.2 i (by rw [hfin_i]; exact i.2)⟩
  · rintro ⟨τ, hτ⟩
    have hst2 : stBij.2 = 1 := hiff_all.mpr
      ⟨fun j hj => by rw [hτ ⟨j, hj⟩]; exact (τ ⟨j, hj⟩).2,
       fun j₁ hj₁ j₂ hj₂ heq => by
         rw [hτ ⟨j₁, hj₁⟩, hτ ⟨j₂, hj₂⟩] at heq
         exact congrArg Fin.val (τ.injective (Fin.ext heq))⟩
    rw [ite_eq_left hst2]

/-- Exact soundness and completeness specification of `checkAddTableProg`:
given `TableLoaded A s`, `OrdersAndStridesLoaded base n d s`, and `τ` stored at `tauBase`,
`checkAddTableProg` returns `1` iff `A (τ (rank a)) (τ (rank b)) = τ (rank (a + b))` for all
`a, b : TupleGroup d`. -/
theorem checkAddTableProg_spec {base n k : ℕ} {A : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} [∀ i, NeZero (d i)] (hn : 1 ≤ n) (hbase : 2 + n * n ≤ base)
    (τ : Fin n → Fin n)
    {s : Memory.State} (hL : TableLoaded A s) (hord : OrdersAndStridesLoaded base n d s)
    (hτ : ∀ r : Fin n, s.mem (tauBase base n + r.1) = (τ r).1) :
    (Memory.spec 0).clientResult s (checkAddTableProg ((base, n), k)) = 1 ↔
      ∀ a b : TupleGroup d,
        A (τ ⟨mixedRadixRank d a,
              hord.2.1 ▸ mixedRadixRank_lt (fun i => by have := hord.1 i; omega) a⟩)
          (τ ⟨mixedRadixRank d b,
              hord.2.1 ▸ mixedRadixRank_lt (fun i => by have := hord.1 i; omega) b⟩) =
        τ ⟨mixedRadixRank d (a + b),
            hord.2.1 ▸ mixedRadixRank_lt (fun i => by have := hord.1 i; omega) (a + b)⟩ := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hlt_rk : ∀ t : TupleGroup d, mixedRadixRank d t < n :=
    fun t => hord.2.1 ▸ mixedRadixRank_lt hd_pos t
  have hk_le : k ≤ n :=
    le_trans (length_le_log_of_two_le hord.1 hord.2.1) (Nat.log_le_self 2 n)
  have hbase_a : base ≤ aDigBase base n := by grind
  have hd_a : outDBase base n + n ≤ aDigBase base n := by grind
  have hs_a : strideBase base n + n ≤ aDigBase base n := by grind
  have ha_b : aDigBase base n + n ≤ bDigBase base n := by grind
  have hb_z : bDigBase base n + n ≤ zDigBase base n := by grind
  have hz_t : zDigBase base n + n ≤ tauBase base n := by grind
  have hinner_spec : ∀ (a : ℕ) (ha : a < n) (u2 : Memory.State),
      TableLoaded A u2 → OrdersAndStridesLoaded base n d u2 →
      (∀ r : Fin n, u2.mem (tauBase base n + r.1) = (τ r).1) →
      TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a) u2 →
      TupleDigitsAt (bDigBase base n) (mixedRadixTuple d 0) u2 →
      TupleDigitsAt (zDigBase base n) (mixedRadixTuple d a + mixedRadixTuple d 0) u2 →
      let progIn := iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a))
      let resIn := (Memory.spec 0).clientResult u2 progIn
      let u3 := (Memory.spec 0).clientState u2 progIn
      (resIn.2.1 = 1 ↔ ∀ b : Fin n,
        A (τ ⟨a, ha⟩) (τ b) =
          τ ⟨mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d b.1), hlt_rk _⟩) ∧
      TableLoaded A u3 ∧ OrdersAndStridesLoaded base n d u3 ∧
      (∀ r : Fin n, u3.mem (tauBase base n + r.1) = (τ r).1) ∧
      TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a) u3 := by
    intro a ha u2 hu2L hu2ord hu2τ hu2a hu2b hu2z
    have ha_rank : a = mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d 0) := by
      rw [mixedRadixTuple_zero, add_zero,
        mixedRadixRank_mixedRadixTuple hd_pos (hord.2.1.symm ▸ ha)]
    have hinv := iterate_invariant_of checkAddInnerStep (((base, n), k), a)
      (fun rem (st : ℕ × (ℕ × ℕ)) v =>
        st.1 + rem = n ∧
        TableLoaded A v ∧ OrdersAndStridesLoaded base n d v ∧
        (∀ r : Fin n, v.mem (tauBase base n + r.1) = (τ r).1) ∧
        TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a) v ∧
        (st.2.1 = 1 ↔ ∀ b : Fin n, b.1 < st.1 →
          A (τ ⟨a, ha⟩) (τ b) =
            τ ⟨mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d b.1), hlt_rk _⟩) ∧
        (st.2.1 = 1 → st.1 < n →
          st.2.2 = mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d st.1) ∧
          TupleDigitsAt (bDigBase base n) (mixedRadixTuple d st.1) v ∧
          TupleDigitsAt (zDigBase base n) (mixedRadixTuple d a + mixedRadixTuple d st.1) v))
      (fun rem ⟨b, ok', zr⟩ v ⟨hsum, hvL, hvord, hvτ, hva, hviff, hvst⟩ => by
        dsimp only at hsum hviff hvst
        have hb_lt : b < n := by omega
        have hrun := checkAddInnerStep_run base n k a b ok' zr v
        by_cases hok : ok' = 1
        · obtain ⟨hzr_eq, hvb, hvz⟩ := hvst hok hb_lt
          have hzr_lt : zr < n := hzr_eq ▸ hlt_rk _
          have hta : v.mem (tauBase base n + a) = (τ ⟨a, ha⟩).1 := hvτ ⟨a, ha⟩
          have htb : v.mem (tauBase base n + b) = (τ ⟨b, hb_lt⟩).1 := hvτ ⟨b, hb_lt⟩
          have htz : v.mem (tauBase base n + zr) = (τ ⟨zr, hzr_lt⟩).1 := hvτ ⟨zr, hzr_lt⟩
          have h2 : v.mem (tauBase base n + a) < n ∧ v.mem (tauBase base n + b) < n := by
            rw [hta, htb]; exact ⟨(τ ⟨a, ha⟩).2, (τ ⟨b, hb_lt⟩).2⟩
          have hadd : v.mem (addAddr n (v.mem (tauBase base n + a)) (v.mem (tauBase base n + b))) =
              (A (τ ⟨a, ha⟩) (τ ⟨b, hb_lt⟩)).1 := by
            rw [hta, htb]; exact hvL.2 (τ ⟨a, ha⟩) (τ ⟨b, hb_lt⟩)
          have hzr_fin : (⟨zr, hzr_lt⟩ : Fin n) =
              ⟨mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d b), hlt_rk _⟩ :=
            Fin.ext hzr_eq
          by_cases heq : (A (τ ⟨a, ha⟩) (τ ⟨b, hb_lt⟩)).1 = (τ ⟨zr, hzr_lt⟩).1
          · have h3 : v.mem (addAddr n (v.mem (tauBase base n + a)) (v.mem (tauBase base n + b))) =
                v.mem (tauBase base n + zr) := by rw [hadd, htz, heq]
            have hcur : A (τ ⟨a, ha⟩) (τ ⟨b, hb_lt⟩) =
                τ ⟨mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d b), hlt_rk _⟩ := by
              rw [← hzr_fin]; exact Fin.ext heq
            have hall_succ : ∀ b' : Fin n, b'.1 < b + 1 →
                A (τ ⟨a, ha⟩) (τ b') =
                  τ ⟨mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d b'.1),
                    hlt_rk _⟩ := fun b' hb' => by
              by_cases hbb : b'.1 = b
              · have hb_eq : b' = ⟨b, hb_lt⟩ := Fin.ext hbb
                subst hb_eq; exact hcur
              · exact hviff.mp hok b' (by omega)
            by_cases hb1 : b + 1 < n
            · have hr1 := (hrun.1 ⟨hok, hzr_lt⟩ h2 h3).1 hb1
              rw [hr1.1, hr1.2]
              have hdual := odometerDualStep_spec hb1 (mixedRadixTuple d a) hvord hvb hvz
              dsimp only at hdual; rw [← hzr_eq] at hdual
              have hpres_d : ∀ x, x < bDigBase base n ∨ tauBase base n ≤ x →
                  ((Memory.spec 0).clientState v
                    (odometerDualStep (((base, n), k), (1, zr)))).mem x = v.mem x :=
                fun x hx => preservesAt_odometerDualStep hx hk_le v
              rw [hdual.2.1]
              refine ⟨by omega,
                ⟨(hpres_d 1 (Or.inl (by omega))).trans hvL.1,
                 fun x y => by
                   have hxy : addAddr n x.1 y.1 < bDigBase base n := by
                     nlinarith [x.2, y.2]
                   exact (hpres_d _ (Or.inl hxy)).trans (hvL.2 x y)⟩,
                ordersAndStridesLoaded_of_preserves hvord fun x _ hx2 =>
                  hpres_d x (Or.inl (by omega)),
                fun r => (hpres_d _ (Or.inr (by omega))).trans (hvτ r),
                fun j => (hpres_d _ (Or.inl (by omega))).trans (hva j),
                ⟨fun _ => hall_succ, fun _ => rfl⟩,
                fun _ _ => ⟨rfl, hdual.2.2.1, hdual.2.2.2⟩⟩
            · have hr2 := (hrun.1 ⟨hok, hzr_lt⟩ h2 h3).2 hb1
              rw [hr2.1, hr2.2]
              exact ⟨by omega, hvL, hvord, hvτ, hva, ⟨fun _ => hall_succ, fun _ => rfl⟩,
                fun _ h => by omega⟩
          · have h3 : v.mem (addAddr n (v.mem (tauBase base n + a)) (v.mem (tauBase base n + b))) ≠
                v.mem (tauBase base n + zr) := by rw [hadd, htz]; exact heq
            have hr3 := hrun.2.1 ⟨hok, hzr_lt⟩ h2 h3
            rw [hr3.1, hr3.2]
            refine ⟨by omega, hvL, hvord, hvτ, hva,
              ⟨fun h => absurd h Nat.zero_ne_one, fun hall => by
                have hc := hall ⟨b, hb_lt⟩ (Nat.lt_succ_self b)
                rw [← hzr_fin] at hc
                exact absurd (congrArg Fin.val hc) heq⟩,
              fun h => absurd h Nat.zero_ne_one⟩
        · have hr4 := hrun.2.2 (fun h => hok h.1)
          rw [hr4.1, hr4.2]
          refine ⟨by omega, hvL, hvord, hvτ, hva,
            ⟨fun h => absurd h Nat.zero_ne_one,
              fun hall => absurd (hviff.mpr fun b' hb' => hall b' (by omega)) hok⟩,
            fun h => absurd h Nat.zero_ne_one⟩)
      (n := n) (a := (0, (1, a))) (s := u2)
      ⟨Nat.zero_add _, hu2L, hu2ord, hu2τ, hu2a,
        ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩,
        fun _ _ => ⟨ha_rank, hu2b, hu2z⟩⟩
    have hfin_b : ((Memory.spec 0).clientResult u2
        (iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a)))).1 = n := by
      have := hinv.1; omega
    refine ⟨?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1⟩
    rw [hinv.2.2.2.2.2.1, hfin_b]
    exact ⟨fun h b => h b b.2, fun h b _ => h b⟩
  rw [clientResult_checkAddTableProg_of_ok hn hk_le s]
  let s1 := (Memory.spec 0).clientState s (fillRange ((aDigBase base n, 0), k))
  have hs1 := fillRange_spec (aDigBase base n) 0 k s
  have hL1 : TableLoaded A s1 :=
    ⟨(hs1.2.1 1 (Or.inl (by omega))).trans hL.1,
     fun x y => by
       have hxy : addAddr n x.1 y.1 < aDigBase base n := by
         nlinarith [x.2, y.2]
       exact (hs1.2.1 _ (Or.inl hxy)).trans (hL.2 x y)⟩
  have hord1 : OrdersAndStridesLoaded base n d s1 :=
    ordersAndStridesLoaded_of_preserves hord fun x _ hx2 => hs1.2.1 x (Or.inl hx2)
  have hτ1 : ∀ r : Fin n, s1.mem (tauBase base n + r.1) = (τ r).1 :=
    fun r => (hs1.2.1 _ (Or.inr (by omega))).trans (hτ r)
  have haDig1 : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d 0) s1 := fun j => by
    rw [mixedRadixTuple_val_eq hd_pos, Nat.zero_div, Nat.zero_mod, hs1.1 j.1 j.2]
  have hout := iterate_invariant_of checkAddOuterStep ((base, n), k)
    (fun rem (st : ℕ × ℕ) u =>
      st.1 + rem = n ∧
      TableLoaded A u ∧ OrdersAndStridesLoaded base n d u ∧
      (∀ r : Fin n, u.mem (tauBase base n + r.1) = (τ r).1) ∧
      (st.2 = 1 → st.1 < n → TupleDigitsAt (aDigBase base n) (mixedRadixTuple d st.1) u) ∧
      (st.2 = 1 ↔ ∀ a : Fin n, a.1 < st.1 → ∀ b : Fin n,
        A (τ a) (τ b) =
          τ ⟨mixedRadixRank d (mixedRadixTuple d a.1 + mixedRadixTuple d b.1), hlt_rk _⟩))
    (fun rem ⟨a, ok⟩ u ⟨hsum, huL, huord, huτ, huaDig, huiff⟩ => by
      dsimp only at hsum huaDig huiff
      have ha_lt : a < n := by omega
      have hrun := checkAddOuterStep_run base n k a ok u
      by_cases hok : ok = 1
      · have hok_run := hrun.1 hok
        have hcp := copyRange_spec (src := aDigBase base n) (dst := zDigBase base n) (len := k)
          (Or.inl (by omega)) u
        let u1 := (Memory.spec 0).clientState u (copyRange ((aDigBase base n, zDigBase base n), k))
        have hfb := fillRange_spec (bDigBase base n) 0 k u1
        let u2 := (Memory.spec 0).clientState u1 (fillRange ((bDigBase base n, 0), k))
        have hpres2 : ∀ x, x < bDigBase base n ∨ tauBase base n ≤ x → u2.mem x = u.mem x :=
          fun x hx => (hfb.2.1 x (by omega)).trans (hcp.2.1 x (by omega))
        have hu2L : TableLoaded A u2 :=
          ⟨(hpres2 1 (Or.inl (by omega))).trans huL.1,
           fun x y => by
             have hxy : addAddr n x.1 y.1 < bDigBase base n := by
               nlinarith [x.2, y.2]
             exact (hpres2 _ (Or.inl hxy)).trans (huL.2 x y)⟩
        have hu2ord : OrdersAndStridesLoaded base n d u2 :=
          ordersAndStridesLoaded_of_preserves huord fun x _ hx2 =>
            hpres2 x (Or.inl (by omega))
        have hu2τ : ∀ r : Fin n, u2.mem (tauBase base n + r.1) = (τ r).1 :=
          fun r => (hpres2 _ (Or.inr (by omega))).trans (huτ r)
        have hu2a : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a) u2 := fun j =>
          (hpres2 _ (Or.inl (by omega))).trans (huaDig hok ha_lt j)
        have hu2b : TupleDigitsAt (bDigBase base n) (mixedRadixTuple d 0) u2 := fun j => by
          rw [mixedRadixTuple_val_eq hd_pos, Nat.zero_div, Nat.zero_mod, hfb.1 j.1 j.2]
        have hu2z : TupleDigitsAt (zDigBase base n)
            (mixedRadixTuple d a + mixedRadixTuple d 0) u2 := fun j => by
          rw [mixedRadixTuple_zero, add_zero,
            hfb.2.1 _ (Or.inr (by omega)), hcp.1 j.1 j.2]
          exact huaDig hok ha_lt j
        obtain ⟨hin_iff, hu3L, hu3ord, hu3τ, hu3a⟩ :=
          hinner_spec a ha_lt u2 hu2L hu2ord hu2τ hu2a hu2b hu2z
        let u3 := (Memory.spec 0).clientState u2
          (iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a)))
        by_cases hin : ((Memory.spec 0).clientResult u2
            (iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a)))).2.1 = 1
        · have hall_a : ∀ a' : Fin n, a'.1 < a + 1 → ∀ b : Fin n,
              A (τ a') (τ b) =
                τ ⟨mixedRadixRank d (mixedRadixTuple d a'.1 + mixedRadixTuple d b.1),
                  hlt_rk _⟩ := fun a' ha' b => by
            by_cases haa : a'.1 = a
            · have ha_eq : a' = ⟨a, ha_lt⟩ := Fin.ext haa
              subst ha_eq; exact hin_iff.mp hin b
            · exact huiff.mp hok a' (by omega) b
          by_cases ha1 : a + 1 < n
          · have hr1 := hok_run.1 ⟨hin, ha1⟩
            rw [hr1.1, hr1.2]
            have hdig := odometerDigitsStep_spec (digBase := aDigBase base n)
              (Or.inl (by omega)) ha1 hu3ord hu3a
            have hpres_a : ∀ x, x < aDigBase base n ∨ aDigBase base n + k ≤ x →
                ((Memory.spec 0).clientState u3
                  (odometerDigitsStep (((base, n), (aDigBase base n, k)), 1))).mem x = u3.mem x :=
              fun x hx => preservesAt_odometerDigitsStep hx u3
            rw [hdig.2.1]
            refine ⟨by omega,
              ⟨(hpres_a 1 (Or.inl (by omega))).trans hu3L.1,
               fun x y => by
                 have hxy : addAddr n x.1 y.1 < aDigBase base n := by
                   nlinarith [x.2, y.2]
                 exact (hpres_a _ (Or.inl hxy)).trans (hu3L.2 x y)⟩,
              ordersAndStridesLoaded_of_preserves hu3ord fun x _ hx2 => hpres_a x (Or.inl hx2),
              fun r => (hpres_a _ (Or.inr (by omega))).trans (hu3τ r),
              fun _ _ => hdig.2.2, ⟨fun _ => hall_a, fun _ => rfl⟩⟩
          · have hr2 := hok_run.2 (fun h => ha1 h.2)
            rw [hr2.1, hr2.2, ite_eq_left hin]
            exact ⟨by omega, hu3L, hu3ord, hu3τ, fun _ h => by omega,
              ⟨fun _ => hall_a, fun _ => rfl⟩⟩
        · have hr3 := hok_run.2 (fun h => hin h.1)
          rw [hr3.1, hr3.2, ite_eq_right hin]
          exact ⟨by omega, hu3L, hu3ord, hu3τ, fun h => absurd h Nat.zero_ne_one,
            ⟨fun h => absurd h Nat.zero_ne_one,
              fun hall => absurd (hin_iff.mpr (hall ⟨a, ha_lt⟩ (Nat.lt_succ_self a))) hin⟩⟩
      · have hr4 := hrun.2 hok
        rw [hr4.1, hr4.2]
        exact ⟨by omega, huL, huord, huτ, fun h => absurd h Nat.zero_ne_one,
          ⟨fun h => absurd h Nat.zero_ne_one,
            fun hall => absurd (huiff.mpr fun a' ha' => hall a' (by omega)) hok⟩⟩)
    (n := n) (a := (0, 1)) (s := s1)
    ⟨Nat.zero_add _, hL1, hord1, hτ1, fun _ _ => haDig1,
      ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩⟩
  have hfin_a : ((Memory.spec 0).clientResult s1
      (iterate checkAddOuterStep ((base, n), k) n (0, 1))).1 = n := by
    have := hout.1; omega
  rw [hout.2.2.2.2.2, hfin_a]
  constructor
  · intro hall a b
    have hra : mixedRadixRank d a < n := hlt_rk a
    have hrb : mixedRadixRank d b < n := hlt_rk b
    have h := hall ⟨mixedRadixRank d a, hra⟩ hra ⟨mixedRadixRank d b, hrb⟩
    simpa only [mixedRadixTuple_mixedRadixRank hd_pos] using h
  · intro hall a _ b
    have ha_eq : mixedRadixRank d (mixedRadixTuple d a.1) = a.1 :=
      mixedRadixRank_mixedRadixTuple hd_pos (hord.2.1.symm ▸ a.2)
    have hb_eq : mixedRadixRank d (mixedRadixTuple d b.1) = b.1 :=
      mixedRadixRank_mixedRadixTuple hd_pos (hord.2.1.symm ▸ b.2)
    have h := hall (mixedRadixTuple d a.1) (mixedRadixTuple d b.1)
    simpa only [ha_eq, hb_eq] using h

end Papers.arxiv_2608_07272
