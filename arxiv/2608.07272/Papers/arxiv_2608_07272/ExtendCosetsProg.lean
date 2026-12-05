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

public import Papers.arxiv_2608_07272.CyclicDecompProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgroup and Coset Extension Word-RAM Subroutine

This module proves `divPrimePowerProg_spec` and certifies `extendHAndCosetsProg`, the `O(|P|)`
subgroup-extension and coset-partition-rebuilding subroutine used by the cyclic-decomposition
algorithm (Lemma 3.4, `lem:abelian-decomposition`, `main.tex:351-370`) of Youlong Ding,
*"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`).

## Main definitions

* `Papers.arxiv_2608_07272.bitLenCore`: bit-length rank function `Nat.log 2 r + 1` (0 at 0).
* `Papers.arxiv_2608_07272.extendHAndCosetsProg`: extends `H_t` by a lifted cyclic generator
  and rebuilds the coset partition of `P / H_{t+1}` in `O(|P|)` time.

## Main results

* `Papers.arxiv_2608_07272.divPrimePowerProg_spec`: exact specification of prime-power
  extraction (`q = p^e`, `q * rem' = rem`, `¬ p ∣ rem'`).
* `Papers.arxiv_2608_07272.extendHAndCosetsProg_realizes`,
  `Papers.arxiv_2608_07272.preservesAt_extendHAndCosetsProg`,
  `Papers.arxiv_2608_07272.memoryCost_extendHAndCosetsProg_le`,
  `Papers.arxiv_2608_07272.validHistory_extendHAndCosetsProg`.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-- Binary bit-length of `r` (`0` for `r = 0`, `⌊log₂ r⌋ + 1` for `r > 0`). -/
@[expose] def bitLenCore (r : ℕ) : ℕ := if r = 0 then 0 else Nat.log 2 r + 1

/-- `bitLenCore r` is strictly positive whenever `r ≠ 0`. -/
theorem bitLenCore_pos {r : ℕ} (hr : r ≠ 0) : 0 < bitLenCore r := by
  unfold bitLenCore; simp [hr]

theorem bitLenCore_div_lt {r p : ℕ} (hr : r ≠ 0) (hp : 2 ≤ p) :
    bitLenCore (r / p) < bitLenCore r := by
  unfold bitLenCore
  simp only [hr, ↓reduceIte]
  by_cases h0 : r / p = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hle : r / p ≤ r / 2 := Nat.div_le_div_left hp (by decide)
    have hlog_le : Nat.log 2 (r / p) ≤ Nat.log 2 (r / 2) := Nat.log_mono_right hle
    have hlog_div : Nat.log 2 (r / 2) = Nat.log 2 r - 1 := Nat.log_div_base 2 r
    have hr2 : 2 ≤ r := by
      have : p ≤ r := by
        by_contra hlt; exact h0 (Nat.div_eq_of_lt (by omega))
      omega
    have hpos : 0 < Nat.log 2 r := Nat.log_pos (by decide) hr2
    omega

theorem bitLenCore_le_log_succ (r : ℕ) : bitLenCore r ≤ Nat.log 2 r + 1 := by
  unfold bitLenCore; split_ifs <;> omega

/-- Functional specification of `divPrimePowerProg` for `2 ≤ p`, `1 ≤ rem`, and `rem % p = 0`. -/
theorem divPrimePowerProg_spec {rem p : ℕ} (hp : 2 ≤ p) (hrem : 1 ≤ rem) (hdvd : rem % p = 0)
    (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (divPrimePowerProg (rem, p))
    res.1 = p ^ res.2.1 ∧ 1 ≤ res.2.1 ∧ 2 ≤ res.1 ∧ res.1 ≤ rem ∧
    res.2.1 ≤ rem ∧ 1 ≤ res.2.2 ∧ res.2.2 ≤ rem / 2 ∧
    res.1 * res.2.2 = rem ∧ res.2.2 % p ≠ 0 := by
  dsimp only
  rw [clientResult_divPrimePowerProg_of_dvd hp hrem hdvd]
  have hinv := boundedWhile_spec_and_cost (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.2 ≠ 0)
    divPrimePowerStep (rem, p)
    (fun st _ =>
      st.1.1 = p ^ st.1.2 ∧ st.1.1 * st.2.1 = rem ∧ 1 ≤ st.2.1 ∧
      (st.2.2 ≠ 0 → st.2.1 % p = 0) ∧ (st.2.2 = 0 → st.2.1 % p ≠ 0 ∧ 1 ≤ st.1.2))
    (fun st _ => if st.2.2 = 0 then 0 else bitLenCore st.2.1) 1
    (fun st _ ⟨_, _, hr, _, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · simp only [hc, ↓reduceIte] at h0
        have := bitLenCore_pos (r := st.2.1) (by omega)
        omega)
    (fun ⟨⟨q, e⟩, ⟨r, cont⟩⟩ t ⟨hqe, hmul, hr, hcont_dvd, _⟩ hcont => by
      dsimp only at hqe hmul hr hcont_dvd hcont ⊢
      have hrdvd : r % p = 0 := hcont_dvd hcont
      have hpr : p ≤ r := Nat.le_of_dvd hr (Nat.dvd_of_mod_eq_zero hrdvd)
      have hqp : q * p ≤ rem := by
        calc q * p ≤ q * r := Nat.mul_le_mul_left q hpr
          _ = rem := hmul
      have hqdiv : q ≤ rem / p := (Nat.le_div_iff_mul_le (by omega)).mpr hqp
      have he_lt : e < rem := by
        have h2e : e < 2 ^ e := Nat.lt_two_pow_self
        have hpe : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp e
        have hqle : q ≤ rem := by nlinarith
        omega
      have hc1 : 2 ≤ p ∧ 0 < r ∧ r % p = 0 ∧ q ≤ rem / p ∧ e < rem :=
        ⟨hp, hr, hrdvd, hqdiv, he_lt⟩
      have hcost : memoryCost (divPrimePowerStep ((rem, p), ((q, e), (r, cont)))) t ≤ 1 :=
        memoryCost_divPrimePowerStep_le _ t
      have hr'_pos : 1 ≤ r / p := Nat.div_pos hpr (by omega)
      have hmul' : (q * p) * (r / p) = rem := by
        rw [Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrdvd), hmul]
      have hqe' : q * p = p ^ (e + 1) := by rw [hqe, pow_succ]
      have hlt_rank : bitLenCore (r / p) < bitLenCore r := bitLenCore_div_lt (by omega) hp
      have hpos_rank : 0 < bitLenCore r := bitLenCore_pos (by omega)
      refine ⟨hcost, ?_, ?_⟩
      · rw [clientResult_divPrimePowerStep_of_ok hc1]
        by_cases hc2 : (r / p) % p = 0 ∧ 0 < r / p
        · rw [ite_eq_left hc2]
          exact ⟨hqe', hmul', hr'_pos, fun _ => hc2.1, fun h => by simp at h⟩
        · rw [ite_eq_right hc2]
          have hnd : (r / p) % p ≠ 0 := fun h => hc2 ⟨h, hr'_pos⟩
          exact ⟨hqe', hmul', hr'_pos, fun h => absurd rfl h, fun _ => ⟨hnd, by dsimp only; omega⟩⟩
      · rw [clientResult_divPrimePowerStep_of_ok hc1]
        by_cases hc2 : (r / p) % p = 0 ∧ 0 < r / p
        · rw [ite_eq_left hc2]
          simp only [Nat.one_ne_zero, ↓reduceIte, hcont]; exact hlt_rank
        · rw [ite_eq_right hc2]
          simp only [↓reduceIte, hcont]; exact hpos_rank)
    (Nat.log 2 rem + 1) ((1, 0), (rem, 1)) s
    ⟨rfl, Nat.one_mul _, hrem, fun _ => hdvd, fun h => by simp at h⟩
    (by simp only [Nat.one_ne_zero, ↓reduceIte]; exact bitLenCore_le_log_succ rem)
  rcases hinv with ⟨_, ⟨hqe, hmul, hr', _, hdone⟩, hstop⟩
  set wres := (Memory.spec 0).clientResult s
    (boundedWhile (fun _ st => st.2.2 ≠ 0) divPrimePowerStep (rem, p) (Nat.log 2 rem + 1)
      ((1, 0), (rem, 1)))
  have hc0 : wres.2.2 = 0 := not_not.mp hstop
  obtain ⟨hnd, he1⟩ := hdone hc0
  have hq2 : 2 ≤ p ^ wres.1.2 := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ wres.1.2 := Nat.pow_le_pow_right (by omega) he1
  have hq_ge2 : 2 ≤ wres.1.1 := by rw [hqe]; exact hq2
  have hq_le : wres.1.1 ≤ rem := by nlinarith
  have he_le : wres.1.2 ≤ rem := by
    have h1 : wres.1.2 < 2 ^ wres.1.2 := Nat.lt_two_pow_self
    have h2 : 2 ^ wres.1.2 ≤ p ^ wres.1.2 := Nat.pow_le_pow_left hp _
    omega
  have hr'_half : wres.2.1 ≤ rem / 2 := by
    have : 2 * wres.2.1 ≤ rem := by nlinarith
    omega
  exact ⟨hqe, he1, hq_ge2, hq_le, he_le, hr', hr'_half, hmul, hnd⟩

/-! ### 6. Subgroup and Coset Table Extension (`extendHAndCosetsProg`) -/

/-- Inner loop step of subgroup extension: writes `elemOfH` and `hRank` for `hr + cur`. -/
@[expose] def extendHInnerStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((((base, n), (q, hSize)), (sIdx, cur)), (r, ok))) => do
    let _ ← Memory.read 0
    if ok = 1 then
      let hr ← Memory.read (elemOfHBase base n + r)
      if hr < n ∧ cur < n then
        let y ← Memory.read (addAddr n hr cur)
        if y < n then
          let inPy ← Memory.read (inPBase base n + y)
          if inPy = 1 then
            let idx ← Memory.read (idxInPBase base n + y)
            if idx < q ∧ sIdx * hSize + r < q then
              Memory.write (elemOfHBase base n + (sIdx * hSize + r)) y
              Memory.write (hRankBase base n + idx) (sIdx * hSize + r)
              pure (r + 1, 1)
            else pure (r + 1, 0)
          else pure (r + 1, 0)
        else pure (r + 1, 0)
      else pure (r + 1, 0)
    else pure (r + 1, 0)

private theorem extendHInnerStep_realizes :
    Realizes .exact extendHInnerStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.1.1.2.1 ≤ d.1.1.1.2 ∧
        d.1.2.1 * d.1.1.2.2 + d.2.1 < d.1.1.2.1 ∧
        d.2.1 < d.1.1.2.2)
      (fun _ _ => 0) := by
  unfold extendHInnerStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨q, hSize⟩⟩, ⟨sIdx, cur⟩⟩, ⟨r, ok⟩⟩
    dsimp only at *
    first
      | omega
      | (apply h.1.of_le; grind)
      | (apply h.1.of_le; nlinarith [h.2.1, h.2.2.1])

private theorem extendHInnerStep_fst (env) (st : ℕ × ℕ) (u : Memory.State) :
    ((Memory.spec 0).clientResult u (extendHInnerStep (env, st))).1 = st.1 + 1 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize⟩⟩, ⟨sIdx, cur⟩⟩
  rcases st with ⟨r, ok⟩
  unfold extendHInnerStep; rw [clientResult_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, clientResult_bind_read]
    set hr := u.mem (elemOfHBase base n + r)
    by_cases h2 : hr < n ∧ cur < n
    · rw [ite_eq_left h2, clientResult_bind_read]
      set y := u.mem (addAddr n hr cur)
      by_cases h3 : y < n
      · rw [ite_eq_left h3, clientResult_bind_read]
        by_cases h4 : u.mem (inPBase base n + y) = 1
        · rw [ite_eq_left h4, clientResult_bind_read]
          by_cases h5 : u.mem (idxInPBase base n + y) < q ∧ sIdx * hSize + r < q
          · rw [ite_eq_left h5, clientResult_bind_write, clientResult_bind_write]; rfl
          · rw [ite_eq_right h5]; rfl
        · rw [ite_eq_right h4]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

private theorem extendHInnerStep_preserves {a : ℕ}
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (ha : a < elemOfHBase env.1.1.1 env.1.1.2 ∨ outGBase env.1.1.1 env.1.1.2 ≤ a)
    (hq : env.1.2.1 ≤ env.1.1.2) (st : ℕ × ℕ) (u : Memory.State) :
    ((Memory.spec 0).clientState u (extendHInnerStep (env, st))).mem a = u.mem a := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize⟩⟩, ⟨sIdx, cur⟩⟩
  rcases st with ⟨r, ok⟩
  unfold extendHInnerStep; rw [clientState_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, clientState_bind_read]
    set hr := u.mem (elemOfHBase base n + r)
    by_cases h2 : hr < n ∧ cur < n
    · rw [ite_eq_left h2, clientState_bind_read]
      set y := u.mem (addAddr n hr cur)
      by_cases h3 : y < n
      · rw [ite_eq_left h3, clientState_bind_read]
        by_cases h4 : u.mem (inPBase base n + y) = 1
        · rw [ite_eq_left h4, clientState_bind_read]
          by_cases h5 : u.mem (idxInPBase base n + y) < q ∧ sIdx * hSize + r < q
          · rw [ite_eq_left h5, clientState_bind_write, clientState_bind_write, clientState_pure]
            dsimp only
            rw [Function.update_of_ne (by grind),
              Function.update_of_ne (by grind)]
          · rw [ite_eq_right h5]; rfl
        · rw [ite_eq_right h4]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

private theorem extendHInnerStep_cost (env) (st : ℕ × ℕ) (u : Memory.State) :
    memoryCost (extendHInnerStep (env, st)) u ≤ 7 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize⟩⟩, ⟨sIdx, cur⟩⟩
  rcases st with ⟨r, ok⟩
  unfold extendHInnerStep; rw [memoryCost_bind', memoryCost_read, clientState_read]
  refine le_trans (Nat.add_le_add_left (memoryCost_ite_le (k := 6) ?_ (Nat.zero_le _)) 1) (by omega)
  refine memoryCost_read_bind_le (k := 5) fun _ _ => memoryCost_ite_le (k := 5) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := 4) fun _ _ => memoryCost_ite_le (k := 4) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := 3) fun _ _ => memoryCost_ite_le (k := 3) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := 2) fun _ _ => memoryCost_ite_le (k := 2) ?_ (Nat.zero_le _)
  exact memoryCost_write_bind_le (k := 1) fun _ _ =>
    memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _

/-- Outer loop step of subgroup extension: sweeps `sIdx = 1, …, bestOrd - 1` for
`H_t + sIdx • g`. -/
@[expose] def extendHOuterStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((((base, n), (q, hSize)), (bestOrd, g)), (sIdx, (ok, cur)))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ 1 ≤ sIdx ∧ sIdx < bestOrd ∧ cur < n ∧ g < n then
      let res ← iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1)
      if res.2 = 1 then
        if sIdx + 1 < bestOrd then
          let nxt ← Memory.read (addAddr n cur g)
          if nxt < n then pure (sIdx + 1, (1, nxt))
          else pure (sIdx + 1, (0, 0))
        else pure (sIdx + 1, (1, cur))
      else pure (sIdx + 1, (0, 0))
    else pure (sIdx + 1, (0, 0))

private theorem extendHOuterStep_realizes :
    Realizes .exact extendHOuterStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.1.1.2.1 ≤ d.1.1.1.2 ∧
        1 ≤ d.1.1.2.2 ∧
        d.1.2.1 * d.1.1.2.2 ≤ d.1.1.2.1 ∧
        d.2.1 < d.1.2.1)
      (fun _ _ => 0) := by
  unfold extendHOuterStep
  realize [extendHInnerStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨q, hSize⟩⟩, ⟨bestOrd, g⟩⟩, ⟨sIdx, ⟨ok, cur⟩⟩⟩
    dsimp only at *
    first
      | omega
      | (apply h.1.of_le; grind)
      | (apply h.1.of_le; nlinarith [h.2.1, h.2.2.1])
      | (refine iterationSafe_of_stepInv _ _ w _
           (fun rem (st : ℕ × ℕ) _ => st.1 + rem = hSize) ?_
           (n := hSize) (a := (0, 1)) (s := _) (Nat.zero_add _)
         intro rem st u hsum
         have hf := extendHInnerStep_fst (((base, n), (q, hSize)), (sIdx, cur)) st u
         dsimp only at hf hsum ⊢
         have hlt : sIdx * hSize + st.1 < q := by
           have h1 : (sIdx + 1) * hSize ≤ bestOrd * hSize := Nat.mul_le_mul_right hSize (by omega)
           nlinarith
         exact ⟨⟨h.1, h.2.1, h.2.2.1, hlt, by omega⟩, by omega⟩)

private theorem extendHOuterStep_fst (env) (st : ℕ × (ℕ × ℕ)) (u : Memory.State) :
    ((Memory.spec 0).clientResult u (extendHOuterStep (env, st))).1 = st.1 + 1 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize⟩⟩, ⟨bestOrd, g⟩⟩
  rcases st with ⟨sIdx, ⟨ok, cur⟩⟩
  unfold extendHOuterStep; rw [clientResult_bind_read]
  by_cases h1 : ok = 1 ∧ 1 ≤ sIdx ∧ sIdx < bestOrd ∧ cur < n ∧ g < n
  · rw [ite_eq_left h1, clientResult_bind]
    set res := (Memory.spec 0).clientResult u
      (iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1))
    by_cases h2 : res.2 = 1
    · rw [ite_eq_left h2]
      by_cases h3 : sIdx + 1 < bestOrd
      · rw [ite_eq_left h3, clientResult_bind_read]; split_ifs <;> rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

private theorem extendHOuterStep_preserves {a : ℕ}
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (ha : a < elemOfHBase env.1.1.1 env.1.1.2 ∨ outGBase env.1.1.1 env.1.1.2 ≤ a)
    (hq : env.1.2.1 ≤ env.1.1.2) (st : ℕ × (ℕ × ℕ)) (u : Memory.State) :
    ((Memory.spec 0).clientState u (extendHOuterStep (env, st))).mem a = u.mem a := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize⟩⟩, ⟨bestOrd, g⟩⟩
  rcases st with ⟨sIdx, ⟨ok, cur⟩⟩
  unfold extendHOuterStep; rw [clientState_bind_read]
  by_cases h1 : ok = 1 ∧ 1 ≤ sIdx ∧ sIdx < bestOrd ∧ cur < n ∧ g < n
  · rw [ite_eq_left h1, clientState_bind]
    have hinner : ((Memory.spec 0).clientState u
        (iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1))).mem a =
        u.mem a :=
      preservesAt_iterate
        (fun st' t => extendHInnerStep_preserves (((base, n), (q, hSize)), (sIdx, cur)) ha hq st' t)
        hSize (0, 1) u
    set res := (Memory.spec 0).clientResult u
      (iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1))
    set u1 := (Memory.spec 0).clientState u
      (iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1))
    have hpost : ((Memory.spec 0).clientState u1
        (if res.2 = 1 then
          if sIdx + 1 < bestOrd then do
            let nxt ← Memory.read (addAddr n cur g)
            if nxt < n then pure (sIdx + 1, (1, nxt)) else pure (sIdx + 1, (0, 0))
          else pure (sIdx + 1, (1, cur))
        else pure (sIdx + 1, (0, 0)))).mem a = u1.mem a := by
      by_cases h2 : res.2 = 1
      · rw [ite_eq_left h2]
        by_cases h3 : sIdx + 1 < bestOrd
        · rw [ite_eq_left h3, clientState_bind_read]; split_ifs <;> rfl
        · rw [ite_eq_right h3]; rfl
      · rw [ite_eq_right h2]; rfl
    exact hpost.trans hinner
  · rw [ite_eq_right h1]; rfl

private theorem extendHOuterStep_cost (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (st : ℕ × (ℕ × ℕ)) (u : Memory.State) :
    memoryCost (extendHOuterStep (env, st)) u ≤ 7 * env.1.2.2 + 2 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize⟩⟩, ⟨bestOrd, g⟩⟩
  rcases st with ⟨sIdx, ⟨ok, cur⟩⟩
  dsimp only
  unfold extendHOuterStep; rw [memoryCost_bind', memoryCost_read, clientState_read]
  refine le_trans (Nat.add_le_add_left
    (memoryCost_ite_le (k := 7 * hSize + 1) ?_ (Nat.zero_le _)) 1) (by omega)
  rw [memoryCost_bind']
  have h1 := memoryCost_iterate_le_of extendHInnerStep 7
    (((base, n), (q, hSize)), (sIdx, cur)) (fun st' t => extendHInnerStep_cost _ st' t) hSize
    (0, 1) u
  refine le_trans (Nat.add_le_add h1 (memoryCost_ite_le (k := 1) ?_ (Nat.zero_le _))) (by omega)
  refine memoryCost_ite_le (k := 1) ?_ (Nat.zero_le _)
  exact memoryCost_read_bind_le (k := 0) fun _ _ =>
    memoryCost_ite_le (k := 0) (Nat.zero_le _) (Nat.zero_le _)

/-- Inner loop step of coset rebuilding: labels all elements of `x + H_{t+1}` with `cid`. -/
@[expose] def markCosetStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((((base, n), (q, _hSize')), (x, cid)), (r, ok))) => do
    let _ ← Memory.read 0
    if ok = 1 then
      let hr ← Memory.read (elemOfHBase base n + r)
      if hr < n ∧ x < n then
        let y ← Memory.read (addAddr n x hr)
        if y < n then
          let inPy ← Memory.read (inPBase base n + y)
          if inPy = 1 then
            let idx ← Memory.read (idxInPBase base n + y)
            if idx < q then
              Memory.write (cosetIDBase base n + idx) cid
              pure (r + 1, 1)
            else pure (r + 1, 0)
          else pure (r + 1, 0)
        else pure (r + 1, 0)
      else pure (r + 1, 0)
    else pure (r + 1, 0)

private theorem markCosetStep_realizes :
    Realizes .exact markCosetStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.1.1.2.1 ≤ d.1.1.1.2 ∧
        d.1.1.2.2 ≤ d.1.1.2.1 ∧
        d.2.1 < d.1.1.2.2)
      (fun _ _ => 0) := by
  unfold markCosetStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨q, hSize'⟩⟩, ⟨x, cid⟩⟩, ⟨r, ok⟩⟩
    dsimp only at *
    first
      | omega
      | (apply h.1.of_le; grind)
      | (apply h.1.of_le; nlinarith [h.2.1, h.2.2.1])

private theorem markCosetStep_fst (env) (st : ℕ × ℕ) (u : Memory.State) :
    ((Memory.spec 0).clientResult u (markCosetStep (env, st))).1 = st.1 + 1 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize'⟩⟩, ⟨x, cid⟩⟩
  rcases st with ⟨r, ok⟩
  unfold markCosetStep; rw [clientResult_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, clientResult_bind_read]
    set hr := u.mem (elemOfHBase base n + r)
    by_cases h2 : hr < n ∧ x < n
    · rw [ite_eq_left h2, clientResult_bind_read]
      set y := u.mem (addAddr n x hr)
      by_cases h3 : y < n
      · rw [ite_eq_left h3, clientResult_bind_read]
        by_cases h4 : u.mem (inPBase base n + y) = 1
        · rw [ite_eq_left h4, clientResult_bind_read]
          by_cases h5 : u.mem (idxInPBase base n + y) < q
          · rw [ite_eq_left h5, clientResult_bind_write]; rfl
          · rw [ite_eq_right h5]; rfl
        · rw [ite_eq_right h4]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

private theorem markCosetStep_preserves {a : ℕ}
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (ha : a < cosetIDBase env.1.1.1 env.1.1.2 ∨ repBase env.1.1.1 env.1.1.2 ≤ a)
    (hq : env.1.2.1 ≤ env.1.1.2) (st : ℕ × ℕ) (u : Memory.State) :
    ((Memory.spec 0).clientState u (markCosetStep (env, st))).mem a = u.mem a := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize'⟩⟩, ⟨x, cid⟩⟩
  rcases st with ⟨r, ok⟩
  unfold markCosetStep; rw [clientState_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, clientState_bind_read]
    set hr := u.mem (elemOfHBase base n + r)
    by_cases h2 : hr < n ∧ x < n
    · rw [ite_eq_left h2, clientState_bind_read]
      set y := u.mem (addAddr n x hr)
      by_cases h3 : y < n
      · rw [ite_eq_left h3, clientState_bind_read]
        by_cases h4 : u.mem (inPBase base n + y) = 1
        · rw [ite_eq_left h4, clientState_bind_read]
          by_cases h5 : u.mem (idxInPBase base n + y) < q
          · rw [ite_eq_left h5, clientState_bind_write, clientState_pure]
            exact Function.update_of_ne (by grind) _ _
          · rw [ite_eq_right h5]; rfl
        · rw [ite_eq_right h4]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

private theorem markCosetStep_cost (env) (st : ℕ × ℕ) (u : Memory.State) :
    memoryCost (markCosetStep (env, st)) u ≤ 6 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize'⟩⟩, ⟨x, cid⟩⟩
  rcases st with ⟨r, ok⟩
  unfold markCosetStep; rw [memoryCost_bind', memoryCost_read, clientState_read]
  refine le_trans (Nat.add_le_add_left (memoryCost_ite_le (k := 5) ?_ (Nat.zero_le _)) 1) (by omega)
  refine memoryCost_read_bind_le (k := 4) fun _ _ => memoryCost_ite_le (k := 4) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := 3) fun _ _ => memoryCost_ite_le (k := 3) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := 2) fun _ _ => memoryCost_ite_le (k := 2) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := 1) fun _ _ => memoryCost_ite_le (k := 1) ?_ (Nat.zero_le _)
  exact memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _

/-- Outer loop step of coset rebuilding: allocates a new coset ID when `cosetID[i] = q`. -/
@[expose] def rebuildCosetsStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((((base, n), (q, hSize')), maxCosets), (i, (ok, numCosets)))) => do
    let cid ← Memory.read (cosetIDBase base n + i)
    if ok = 1 ∧ cid = q then
      if numCosets < maxCosets then
        let x ← Memory.read (elemOfPBase base n + i)
        if x < n then
          Memory.write (repBase base n + numCosets) x
          let res ← iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize' (0, 1)
          if res.2 = 1 then pure (i + 1, (1, numCosets + 1))
          else pure (i + 1, (0, numCosets + 1))
        else pure (i + 1, (0, numCosets + 1))
      else pure (i + 1, (0, numCosets))
    else pure (i + 1, (ok, numCosets))

private theorem rebuildCosetsStep_realizes :
    Realizes .exact rebuildCosetsStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.1.1.2.1 ≤ d.1.1.1.2 ∧
        d.1.1.2.2 ≤ d.1.1.2.1 ∧
        d.1.2 ≤ d.1.1.2.1 ∧
        d.2.1 < d.1.1.2.1)
      (fun _ _ => 0) := by
  unfold rebuildCosetsStep
  realize [markCosetStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨q, hSize'⟩⟩, maxCosets⟩, ⟨i, ⟨ok, numCosets⟩⟩⟩
    dsimp only at *
    first
      | omega
      | (apply h.1.of_le; grind)
      | (refine iterationSafe_of_stepInv _ _ w _
           (fun rem (st : ℕ × ℕ) _ => st.1 + rem = hSize') ?_
           (n := hSize') (a := (0, 1)) (s := _) (Nat.zero_add _)
         intro rem st u hsum
         have hf := markCosetStep_fst
           (((base, n), (q, hSize')), (s.mem (elemOfPBase base n + i), numCosets)) st u
         dsimp only at hf hsum ⊢
         exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩, by omega⟩)

private theorem rebuildCosetsStep_fst (env) (st : ℕ × (ℕ × ℕ)) (u : Memory.State) :
    ((Memory.spec 0).clientResult u (rebuildCosetsStep (env, st))).1 = st.1 + 1 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize'⟩⟩, maxCosets⟩
  rcases st with ⟨i, ⟨ok, numCosets⟩⟩
  unfold rebuildCosetsStep; rw [clientResult_bind_read]
  by_cases h1 : ok = 1 ∧ u.mem (cosetIDBase base n + i) = q
  · rw [ite_eq_left h1]
    by_cases h2 : numCosets < maxCosets
    · rw [ite_eq_left h2, clientResult_bind_read]
      by_cases h3 : u.mem (elemOfPBase base n + i) < n
      · rw [ite_eq_left h3, clientResult_bind_write, clientResult_bind]; split_ifs <;> rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

private theorem rebuildCosetsStep_preserves {a : ℕ}
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)
    (ha : a < cosetIDBase env.1.1.1 env.1.1.2 ∨ localGBase env.1.1.1 env.1.1.2 ≤ a)
    (hq : env.1.2.1 ≤ env.1.1.2) (hm : env.2 ≤ env.1.2.1) (st : ℕ × (ℕ × ℕ)) (u : Memory.State) :
    ((Memory.spec 0).clientState u (rebuildCosetsStep (env, st))).mem a = u.mem a := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨q, hSize'⟩⟩, maxCosets⟩
  rcases st with ⟨i, ⟨ok, numCosets⟩⟩
  unfold rebuildCosetsStep; rw [clientState_bind_read]
  by_cases h1 : ok = 1 ∧ u.mem (cosetIDBase base n + i) = q
  · rw [ite_eq_left h1]
    by_cases h2 : numCosets < maxCosets
    · rw [ite_eq_left h2, clientState_bind_read]
      set x := u.mem (elemOfPBase base n + i)
      by_cases h3 : x < n
      · rw [ite_eq_left h3, clientState_bind_write, clientState_bind]
        set u1 : Memory.State := ⟨Function.update u.mem (repBase base n + numCosets) x, u.frontier⟩
        have hu1 : u1.mem a = u.mem a :=
          Function.update_of_ne (by grind) _ _
        have hmark : ((Memory.spec 0).clientState u1
            (iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize' (0, 1))).mem a
            = u1.mem a :=
          preservesAt_iterate
            (fun st' t => markCosetStep_preserves _ (by
              grind) hq st' t)
            hSize' (0, 1) u1
        set res := (Memory.spec 0).clientResult u1
          (iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize' (0, 1))
        set u2 := (Memory.spec 0).clientState u1
          (iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize' (0, 1))
        have hpost : ((Memory.spec 0).clientState u2
            (if res.2 = 1 then pure (i + 1, (1, numCosets + 1))
             else pure (i + 1, (0, numCosets + 1)))).mem a = u2.mem a := by
          split_ifs <;> rfl
        exact hpost.trans (hmark.trans hu1)
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

/-- Extend the partial subgroup `H_t` by a lifted generator `g` of order `bestOrd`, write
`(localG[t], localD[t]) := (g, bestOrd)`, populate `elemOfH`/`hRank` for `H_{t+1}`, and rebuild
the coset partition of `P / H_{t+1}` into `cosetID`/`rep`.
Returns `((ok, hSize'), (numCosets', zeroCoset'))`. -/
@[expose] def extendHAndCosetsProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let base := d.1.1.1; let n := d.1.1.2; let z := d.1.2.1; let q := d.1.2.2
  let hSize := d.2.1.1; let t := d.2.1.2; let bestOrd := d.2.2.1; let g := d.2.2.2
  if 1 ≤ hSize ∧ 1 ≤ bestOrd ∧ bestOrd ≤ q / hSize ∧ t < q ∧ g < n ∧ z < n then
    Memory.write (localGBase base n + t) g
    Memory.write (localDBase base n + t) bestOrd
    let hSize' := hSize * bestOrd
    let stH ← iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, g))
      (bestOrd - 1) (1, (1, g))
    if stH.2.1 = 1 then
      fillRange ((cosetIDBase base n, q), q)
      let maxCosets := q / hSize'
      let stC ← iterate rebuildCosetsStep (((base, n), (q, hSize')), maxCosets) q (0, (1, 0))
      if stC.2.1 = 1 ∧ stC.2.2 ≤ maxCosets then
        let zIdx ← Memory.read (idxInPBase base n + z)
        if zIdx < q then
          let zc ← Memory.read (cosetIDBase base n + zIdx)
          if zc < stC.2.2 then pure ((1, hSize'), (stC.2.2, zc))
          else pure ((0, hSize'), (0, 0))
        else pure ((0, hSize'), (0, 0))
      else pure ((0, hSize'), (0, 0))
    else pure ((0, hSize'), (0, 0))
  else pure ((0, hSize), (0, 0))

theorem extendHAndCosetsProg_realizes :
    Realizes .exact extendHAndCosetsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        2 + d.1.1.2 * d.1.1.2 ≤ d.1.1.1 ∧
        d.1.2.2 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold extendHAndCosetsProg
  realize [extendHOuterStep_realizes, fillRange_realizes, rebuildCosetsStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, g⟩⟩⟩
    dsimp only at *
    try (first
      | omega
      | exact Nat.mul_ne_zero (by omega) (by omega)
      | (apply h.1.of_le; grind)
      | (have hm : bestOrd * hSize ≤ q := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
         apply h.1.of_le; nlinarith))
  · have hm : bestOrd * hSize ≤ q := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = bestOrd) ?_
      (n := bestOrd - 1) (a := (1, (1, g))) (s := _) (by omega)
    intro rem st u hsum
    have hf := extendHOuterStep_fst (((base, n), (q, hSize)), (bestOrd, g)) st u
    dsimp only at hf hsum ⊢
    exact ⟨⟨h.1, h.2.1, h.2.2, by omega, hm, by omega⟩, by omega⟩
  · have hm : bestOrd * hSize ≤ q := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    have hqdiv : q / (hSize * bestOrd) ≤ q := Nat.div_le_self _ _
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = q) ?_
      (n := q) (a := (0, (1, 0))) (s := _) (Nat.zero_add _)
    intro rem st u hsum
    have hf := rebuildCosetsStep_fst
      (((base, n), (q, hSize * bestOrd)), q / (hSize * bestOrd)) st u
    dsimp only at hf hsum ⊢
    exact ⟨⟨h.1.of_le (by nlinarith),
      ⟨Nat.mul_ne_zero (by omega) (by omega), h.1.of_le (by nlinarith)⟩,
      h.1, h.2.1, h.2.2, by nlinarith, hqdiv, by omega⟩, by omega⟩

theorem preservesAt_extendHAndCosetsProg {a : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))}
    (ha : a < elemOfHBase d.1.1.1 d.1.1.2 ∨ outGBase d.1.1.1 d.1.1.2 ≤ a)
    (hq : d.1.2.2 ≤ d.1.1.2) :
    PreservesAt a (extendHAndCosetsProg d) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, g⟩⟩⟩
  intro s
  unfold extendHAndCosetsProg; dsimp only
  by_cases hc : 1 ≤ hSize ∧ 1 ≤ bestOrd ∧ bestOrd ≤ q / hSize ∧ t < q ∧ g < n ∧ z < n
  · rw [ite_eq_left hc, clientState_bind_write, clientState_bind_write, clientState_bind]
    set s1 : Memory.State :=
      ⟨Function.update (Function.update s.mem (localGBase base n + t) g)
        (localDBase base n + t) bestOrd, s.frontier⟩
    have hs1 : s1.mem a = s.mem a := by
      dsimp only [s1]
      rw [Function.update_of_ne (by grind),
        Function.update_of_ne (by grind)]
    have hH : ((Memory.spec 0).clientState s1
        (iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, g))
          (bestOrd - 1) (1, (1, g)))).mem a = s1.mem a :=
      preservesAt_iterate
        (fun st' t' => extendHOuterStep_preserves _
          (by grind) hq st' t')
        (bestOrd - 1) (1, (1, g)) s1
    set stH := (Memory.spec 0).clientResult s1
      (iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, g)) (bestOrd - 1) (1, (1, g)))
    set s2 := (Memory.spec 0).clientState s1
      (iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, g)) (bestOrd - 1) (1, (1, g)))
    by_cases hokH : stH.2.1 = 1
    · rw [ite_eq_left hokH, clientState_bind, clientState_bind]
      have hfill : ((Memory.spec 0).clientState s2
          (fillRange ((cosetIDBase base n, q), q))).mem a = s2.mem a :=
        (fillRange_spec (cosetIDBase base n) q q s2).2.1 a (by grind)
      set s3 := (Memory.spec 0).clientState s2 (fillRange ((cosetIDBase base n, q), q))
      have hC : ((Memory.spec 0).clientState s3
          (iterate rebuildCosetsStep
            (((base, n), (q, hSize * bestOrd)), q / (hSize * bestOrd)) q (0, (1, 0)))).mem a =
          s3.mem a :=
        preservesAt_iterate
          (fun st' t' => rebuildCosetsStep_preserves _
            (by grind) hq (Nat.div_le_self _ _) st' t')
          q (0, (1, 0)) s3
      set stC := (Memory.spec 0).clientResult s3
        (iterate rebuildCosetsStep
          (((base, n), (q, hSize * bestOrd)), q / (hSize * bestOrd)) q (0, (1, 0)))
      set s4 := (Memory.spec 0).clientState s3
        (iterate rebuildCosetsStep
          (((base, n), (q, hSize * bestOrd)), q / (hSize * bestOrd)) q (0, (1, 0)))
      have hpost : ((Memory.spec 0).clientState s4
          (if stC.2.1 = 1 ∧ stC.2.2 ≤ q / (hSize * bestOrd) then do
            let zIdx ← Memory.read (idxInPBase base n + z)
            if zIdx < q then do
              let zc ← Memory.read (cosetIDBase base n + zIdx)
              if zc < stC.2.2 then pure ((1, hSize * bestOrd), (stC.2.2, zc))
              else pure ((0, hSize * bestOrd), (0, 0))
            else pure ((0, hSize * bestOrd), (0, 0))
          else pure ((0, hSize * bestOrd), (0, 0)))).mem a = s4.mem a := by
        by_cases hcC : stC.2.1 = 1 ∧ stC.2.2 ≤ q / (hSize * bestOrd)
        · rw [ite_eq_left hcC, clientState_bind_read]
          by_cases hz : s4.mem (idxInPBase base n + z) < q
          · rw [ite_eq_left hz, clientState_bind_read]; split_ifs <;> rfl
          · rw [ite_eq_right hz]; rfl
        · rw [ite_eq_right hcC]; rfl
      exact hpost.trans (hC.trans (hfill.trans (hH.trans hs1)))
    · rw [ite_eq_right hokH, clientState_pure]; exact hH.trans hs1
  · rw [ite_eq_right hc]; rfl

theorem memoryCost_extendHAndCosetsProg_le
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (extendHAndCosetsProg d) s ≤ 20 * d.1.2.2 + 4 := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, g⟩⟩⟩
  unfold extendHAndCosetsProg; dsimp only
  by_cases hc : 1 ≤ hSize ∧ 1 ≤ bestOrd ∧ bestOrd ≤ q / hSize ∧ t < q ∧ g < n ∧ z < n
  · rw [ite_eq_left hc]
    have hprod : hSize * bestOrd ≤ q := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hc.2.2.1
      nlinarith
    have hmax : (q / (hSize * bestOrd)) * (hSize * bestOrd) ≤ q := Nat.div_mul_le_self _ _
    have hmax_le : q / (hSize * bestOrd) ≤ q := Nat.div_le_self _ _
    refine memoryCost_write_bind_le (k := 20 * q + 3) fun _ _ =>
      memoryCost_write_bind_le (k := 20 * q + 2) fun _ s1 => ?_
    rw [memoryCost_bind']
    have hH := memoryCost_iterate_le_of extendHOuterStep (7 * hSize + 2)
      (((base, n), (q, hSize)), (bestOrd, g)) (fun st' t' => extendHOuterStep_cost _ st' t')
      (bestOrd - 1) (1, (1, g)) s1
    have hH_le : (7 * hSize + 2) * (bestOrd - 1) ≤ 9 * q := by
      have hbm : bestOrd - 1 ≤ bestOrd := Nat.sub_le _ _
      have h1 := Nat.mul_le_mul_left (7 * hSize + 2) hbm
      nlinarith
    refine le_trans (Nat.add_le_add (le_trans hH hH_le)
      (memoryCost_ite_le (k := 11 * q + 2) ?_ (Nat.zero_le _))) (by omega)
    rw [memoryCost_bind']
    have hfill := memoryCost_fillRange_le ((cosetIDBase base n, q), q)
      ((Memory.spec 0).clientState s1
        (iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, g))
          (bestOrd - 1) (1, (1, g))))
    dsimp only at hfill
    set s3 := (Memory.spec 0).clientState
      ((Memory.spec 0).clientState s1
        (iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, g))
          (bestOrd - 1) (1, (1, g))))
      (fillRange ((cosetIDBase base n, q), q))
    set hSize' := hSize * bestOrd
    set maxCosets := q / hSize'
    have hC := memoryCost_iterate_le_potential rebuildCosetsStep
      (((base, n), (q, hSize')), maxCosets)
      (fun _ _ _ => True)
      (fun (st : ℕ × (ℕ × ℕ)) _ => (maxCosets - st.2.2) * (6 * hSize' + 2)) 1
      (fun _ ⟨i, ⟨ok, numCosets⟩⟩ u _ => ⟨trivial, by
        unfold rebuildCosetsStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          clientResult_bind_read]
        by_cases h1 : ok = 1 ∧ u.mem (cosetIDBase base n + i) = q
        · rw [ite_eq_left h1]
          by_cases h2 : numCosets < maxCosets
          · rw [ite_eq_left h2, memoryCost_bind', memoryCost_read, clientState_read,
              clientResult_read, clientResult_bind_read]
            set x := u.mem (elemOfPBase base n + i)
            by_cases h3 : x < n
            · rw [ite_eq_left h3, memoryCost_bind', memoryCost_write, clientState_write,
                memoryCost_bind', clientResult_bind_write, clientResult_bind]
              set u1 : Memory.State :=
                ⟨Function.update u.mem (repBase base n + numCosets) x, u.frontier⟩
              have hm := memoryCost_iterate_le_of markCosetStep 6
                (((base, n), (q, hSize')), (x, numCosets))
                (fun st' t' => markCosetStep_cost _ st' t') hSize' (0, 1) u1
              have hp2 : memoryCost (if ((Memory.spec 0).clientResult u1
                  (iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize'
                    (0, 1))).2 = 1
                  then pure (i + 1, (1, numCosets + 1))
                  else pure (i + 1, (0, numCosets + 1)))
                  ((Memory.spec 0).clientState u1
                    (iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize'
                      (0, 1))) ≤ 0 :=
                memoryCost_ite_le (k := 0) (Nat.zero_le _) (Nat.zero_le _)
              have hnc' : ((Memory.spec 0).clientResult
                  ((Memory.spec 0).clientState u1
                    (iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize'
                      (0, 1)))
                  (if ((Memory.spec 0).clientResult u1
                      (iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize'
                        (0, 1))).2 = 1
                    then pure (i + 1, (1, numCosets + 1))
                    else pure (i + 1, (0, numCosets + 1)))).2.2 = numCosets + 1 := by
                split_ifs <;> rfl
              rw [hnc']
              have hdrop : (maxCosets - numCosets) * (6 * hSize' + 2) =
                  (maxCosets - (numCosets + 1)) * (6 * hSize' + 2) + (6 * hSize' + 2) := by
                have : maxCosets - numCosets = (maxCosets - (numCosets + 1)) + 1 := by omega
                rw [this, Nat.add_mul, Nat.one_mul]
              omega
            · rw [ite_eq_right h3, memoryCost_pure, clientResult_pure]
              dsimp only
              have hdrop : (maxCosets - numCosets) * (6 * hSize' + 2) =
                  (maxCosets - (numCosets + 1)) * (6 * hSize' + 2) + (6 * hSize' + 2) := by
                have : maxCosets - numCosets = (maxCosets - (numCosets + 1)) + 1 := by omega
                rw [this, Nat.add_mul, Nat.one_mul]
              omega
          · rw [ite_eq_right h2, memoryCost_pure, clientResult_pure]
        · rw [ite_eq_right h1, memoryCost_pure, clientResult_pure]⟩)
      q (0, (1, 0)) s3 trivial
    dsimp only at hC
    rw [Nat.sub_zero, Nat.one_mul] at hC
    have hC_le : q + maxCosets * (6 * hSize' + 2) ≤ 10 * q := by nlinarith
    have hrest : memoryCost (do
        let stC ← iterate rebuildCosetsStep (((base, n), (q, hSize')), maxCosets) q (0, (1, 0))
        if stC.2.1 = 1 ∧ stC.2.2 ≤ maxCosets then do
          let zIdx ← Memory.read (idxInPBase base n + z)
          if zIdx < q then do
            let zc ← Memory.read (cosetIDBase base n + zIdx)
            if zc < stC.2.2 then pure ((1, hSize'), (stC.2.2, zc))
            else pure ((0, hSize'), (0, 0))
          else pure ((0, hSize'), (0, 0))
        else pure ((0, hSize'), (0, 0))) s3 ≤ 10 * q + 2 := by
      rw [memoryCost_bind']
      refine le_trans (Nat.add_le_add (le_trans hC hC_le)
        (memoryCost_ite_le (k := 2) ?_ (Nat.zero_le _))) (by omega)
      exact memoryCost_read_bind_le (k := 1) fun _ _ =>
        memoryCost_ite_le (k := 1)
          (memoryCost_read_bind_le (k := 0) fun _ _ =>
            memoryCost_ite_le (k := 0) (Nat.zero_le _) (Nat.zero_le _))
          (Nat.zero_le _)
    exact le_trans (Nat.add_le_add hfill hrest) (by omega)
  · rw [ite_eq_right hc, memoryCost_pure]; exact Nat.zero_le _

theorem validHistory_extendHAndCosetsProg {w : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))} {s : Memory.State}
    (hs : AbelianMemReady w d.1.1.1 d.1.1.2 s)
    (hw : Fits w (d.1.1.1 + abelianScratch d.1.1.2))
    (hq : d.1.2.2 ≤ d.1.1.2) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (extendHAndCosetsProg d)) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, g⟩⟩⟩
  dsimp only at hs hw hq
  unfold extendHAndCosetsProg; dsimp only
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  have hprod : hSize * bestOrd ≤ q := by
    have := (Nat.le_div_iff_mul_le (by omega)).mp hc.2.2.1
    nlinarith
  have hbo_le : bestOrd ≤ q := by nlinarith
  have hh_le : hSize ≤ q := by nlinarith
  have hmax_le : q / (hSize * bestOrd) ≤ q := Nat.div_le_self _ _
  have hfr := hs.2.2; have h2 := hs.2.1
  refine validHistory_write_bind (by grind)
    (hw.of_le (by grind)) ?_
  have hs1 := abelianMemReady_write hs (localGBase base n + t) g
    (hw.of_le (by grind))
  refine validHistory_write_bind (by grind)
    (hw.of_le (by grind)) ?_
  have hs2 := abelianMemReady_write hs1 (localDBase base n + t) bestOrd
    (hw.of_le (by grind))
  refine validHistory_bind_abelianReady hs2 ?_ fun _ s3 hs3 => ?_
  · refine validHistory_iterate_fst (Inv := AbelianMemReady w base n) (bestOrd - 1) 1 (1, g)
      (fun sIdx hsIdx b u hu => ⟨?_, extendHOuterStep_fst _ (sIdx, b) u⟩) hs2
    rcases b with ⟨ok, cur⟩
    have hfru := hu.2.2; have h2u := hu.2.1
    unfold extendHOuterStep; dsimp only
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun h1 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_abelianReady hu ?_ fun _ u1 hu1 => ?_
    · refine validHistory_iterate_fst (Inv := AbelianMemReady w base n) hSize 0 1
        (fun r hr b' v hv => ⟨?_, extendHInnerStep_fst _ (r, b') v⟩) hu
      have hfrv := hv.2.2; have h2v := hv.2.1
      unfold extendHInnerStep; dsimp only
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun h2' => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by nlinarith) ?_
      refine validHistory_ite (fun h3' => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun h5' => ?_) (fun _ => validHistory_pure _ _ _)
      exact validHistory_write_bind (by grind)
        (hw.of_le (by grind))
        (validHistory_write_bind (by grind)
          (hw.of_le (by grind))
          (validHistory_pure _ _ _))
    · refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      have hfru1 := hu1.2.2; have h2u1 := hu1.2.1
      exact validHistory_read_bind (by nlinarith)
        (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))
  · refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_abelianReady hs3
      (validHistory_fillRange hs3
        (fun t' ht' => by have := ht'.2.2; grind)
        (hw.of_le (by grind))) fun _ s4 hs4 => ?_
    refine validHistory_bind_abelianReady hs4 ?_ fun _ s5 hs5 => ?_
    · refine validHistory_iterate_fst (Inv := AbelianMemReady w base n) q 0 (1, 0)
        (fun i hi b u hu => ⟨?_, rebuildCosetsStep_fst _ (i, b) u⟩) hs4
      rcases b with ⟨ok, numCosets⟩
      have hfru := hu.2.2; have h2u := hu.2.1
      unfold rebuildCosetsStep; dsimp only
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_ite (fun hnc => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun hx => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_write_bind (by grind)
        (hw.of_le (by grind)) ?_
      have hu1 := abelianMemReady_write hu (repBase base n + numCosets)
        (u.mem (elemOfPBase base n + i)) (hw.of_le (by grind))
      refine validHistory_bind_step ?_ (validHistory_ite (fun _ => validHistory_pure _ _ _)
        (fun _ => validHistory_pure _ _ _))
      refine validHistory_iterate_fst (Inv := AbelianMemReady w base n) (hSize * bestOrd) 0 1
        (fun r hr b' v hv => ⟨?_, markCosetStep_fst _ (r, b') v⟩) hu1
      have hfrv := hv.2.2; have h2v := hv.2.1
      unfold markCosetStep; dsimp only
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun h2' => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by nlinarith) ?_
      refine validHistory_ite (fun h3' => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun h5' => ?_) (fun _ => validHistory_pure _ _ _)
      exact validHistory_write_bind (by grind)
        (hw.of_le (by grind)) (validHistory_pure _ _ _)
    · refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      have hfr5 := hs5.2.2
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun hz => ?_) (fun _ => validHistory_pure _ _ _)
      exact validHistory_read_bind (by grind)
        (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))

/-! ### Semantic Evaluation Lemmas for Spec Modules -/

/-- Operational transition of `extendHInnerStep` on the valid branch. -/
theorem extendHInnerStep_of_ok {base n q hSize sIdx cur r hr y idx : ℕ} {v : Memory.State}
    (hhr : v.mem (elemOfHBase base n + r) = hr) (hc2 : hr < n ∧ cur < n)
    (hy : v.mem (addAddr n hr cur) = y) (hy_lt : y < n)
    (hinP : v.mem (inPBase base n + y) = 1)
    (hidx : v.mem (idxInPBase base n + y) = idx) (h5 : idx < q ∧ sIdx * hSize + r < q) :
    let prog := extendHInnerStep ((((base, n), (q, hSize)), (sIdx, cur)), (r, 1))
    (Memory.spec 0).clientResult v prog = (r + 1, 1) ∧
    (Memory.spec 0).clientState v prog =
      ⟨Function.update (Function.update v.mem (elemOfHBase base n + (sIdx * hSize + r)) y)
        (hRankBase base n + idx) (sIdx * hSize + r), v.frontier⟩ := by
  dsimp only; unfold extendHInnerStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, hhr, ite_eq_left hc2,
    clientResult_bind_read, clientState_bind_read, hy, ite_eq_left hy_lt,
    clientResult_bind_read, clientState_bind_read, hinP, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, hidx, ite_eq_left h5,
    clientResult_bind_write, clientState_bind_write,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational transition of `extendHOuterStep` on the valid branch. -/
theorem extendHOuterStep_of_ok {base n q hSize bestOrd g sIdx cur : ℕ} {u : Memory.State}
    (hc : 1 = 1 ∧ 1 ≤ sIdx ∧ sIdx < bestOrd ∧ cur < n ∧ g < n) :
    let it := iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1)
    let res := (Memory.spec 0).clientResult u it
    let u1 := (Memory.spec 0).clientState u it
    let prog := extendHOuterStep ((((base, n), (q, hSize)), (bestOrd, g)), (sIdx, (1, cur)))
    (Memory.spec 0).clientResult u prog =
      (if res.2 = 1 then
        if sIdx + 1 < bestOrd then
          if u1.mem (addAddr n cur g) < n then (sIdx + 1, (1, u1.mem (addAddr n cur g)))
          else (sIdx + 1, (0, 0))
        else (sIdx + 1, (1, cur))
      else (sIdx + 1, (0, 0))) ∧
    (Memory.spec 0).clientState u prog = u1 := by
  dsimp only; unfold extendHOuterStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hc,
    clientResult_bind, clientState_bind]
  by_cases h1 : ((Memory.spec 0).clientResult u
      (iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1))).2 = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : sIdx + 1 < bestOrd
    · rw [ite_eq_left h2, ite_eq_left h2, clientResult_bind_read, clientState_bind_read]
      split_ifs <;> exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
    · rw [ite_eq_right h2, ite_eq_right h2]
      exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
  · rw [ite_eq_right h1, ite_eq_right h1]
    exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `markCosetStep` on the valid branch. -/
theorem markCosetStep_of_ok {base n q hSize' x cid r hr y idx : ℕ} {v : Memory.State}
    (hhr : v.mem (elemOfHBase base n + r) = hr) (hc2 : hr < n ∧ x < n)
    (hy : v.mem (addAddr n x hr) = y) (hy_lt : y < n)
    (hinP : v.mem (inPBase base n + y) = 1)
    (hidx : v.mem (idxInPBase base n + y) = idx) (hidx_lt : idx < q) :
    let prog := markCosetStep ((((base, n), (q, hSize')), (x, cid)), (r, 1))
    (Memory.spec 0).clientResult v prog = (r + 1, 1) ∧
    (Memory.spec 0).clientState v prog =
      ⟨Function.update v.mem (cosetIDBase base n + idx) cid, v.frontier⟩ := by
  dsimp only; unfold markCosetStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, hhr, ite_eq_left hc2,
    clientResult_bind_read, clientState_bind_read, hy, ite_eq_left hy_lt,
    clientResult_bind_read, clientState_bind_read, hinP, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, hidx, ite_eq_left hidx_lt,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational transition of `rebuildCosetsStep` when `cosetID[i] = q`. -/
theorem rebuildCosetsStep_of_unmarked {base n q hSize' maxCosets i numCosets x : ℕ}
    {u : Memory.State}
    (hcid : u.mem (cosetIDBase base n + i) = q) (hnc : numCosets < maxCosets)
    (hx : u.mem (elemOfPBase base n + i) = x) (hx_lt : x < n) :
    let u1 : Memory.State := ⟨Function.update u.mem (repBase base n + numCosets) x, u.frontier⟩
    let it := iterate markCosetStep (((base, n), (q, hSize')), (x, numCosets)) hSize' (0, 1)
    let res := (Memory.spec 0).clientResult u1 it
    let u2 := (Memory.spec 0).clientState u1 it
    let prog := rebuildCosetsStep ((((base, n), (q, hSize')), maxCosets), (i, (1, numCosets)))
    (Memory.spec 0).clientResult u prog =
      (if res.2 = 1 then (i + 1, (1, numCosets + 1)) else (i + 1, (0, numCosets + 1))) ∧
    (Memory.spec 0).clientState u prog = u2 := by
  dsimp only; unfold rebuildCosetsStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left ⟨rfl, hcid⟩,
    ite_eq_left hnc, clientResult_bind_read, clientState_bind_read, hx, ite_eq_left hx_lt,
    clientResult_bind_write, clientState_bind_write, clientResult_bind, clientState_bind]
  split_ifs <;> exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `rebuildCosetsStep` when `cosetID[i] ≠ q`. -/
theorem rebuildCosetsStep_of_marked {base n q hSize' maxCosets i ok numCosets : ℕ}
    {u : Memory.State} (hcid : u.mem (cosetIDBase base n + i) ≠ q) :
    let prog := rebuildCosetsStep ((((base, n), (q, hSize')), maxCosets), (i, (ok, numCosets)))
    (Memory.spec 0).clientResult u prog = (i + 1, (ok, numCosets)) ∧
    (Memory.spec 0).clientState u prog = u := by
  dsimp only; unfold rebuildCosetsStep
  rw [clientResult_bind_read, clientState_bind_read,
    ite_eq_right (fun h => hcid h.2), clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational reduction of `extendHAndCosetsProg` on the valid branch. -/
theorem extendHAndCosetsProg_of_ok {base n z q hSize t bestOrd g : ℕ} {s : Memory.State}
    (hc : 1 ≤ hSize ∧ 1 ≤ bestOrd ∧ bestOrd ≤ q / hSize ∧ t < q ∧ g < n ∧ z < n) :
    let s1 : Memory.State :=
      ⟨Function.update (Function.update s.mem (localGBase base n + t) g)
        (localDBase base n + t) bestOrd, s.frontier⟩
    let itH := iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, g))
      (bestOrd - 1) (1, (1, g))
    let stH := (Memory.spec 0).clientResult s1 itH
    let s2 := (Memory.spec 0).clientState s1 itH
    let s3 := (Memory.spec 0).clientState s2 (fillRange ((cosetIDBase base n, q), q))
    let hSize' := hSize * bestOrd
    let maxCosets := q / hSize'
    let itC := iterate rebuildCosetsStep (((base, n), (q, hSize')), maxCosets) q (0, (1, 0))
    let stC := (Memory.spec 0).clientResult s3 itC
    let s4 := (Memory.spec 0).clientState s3 itC
    stH.2.1 = 1 → stC.2.1 = 1 ∧ stC.2.2 ≤ maxCosets →
    s4.mem (idxInPBase base n + z) < q →
    s4.mem (cosetIDBase base n + s4.mem (idxInPBase base n + z)) < stC.2.2 →
    (Memory.spec 0).clientResult s
      (extendHAndCosetsProg (((base, n), (z, q)), ((hSize, t), (bestOrd, g)))) =
        ((1, hSize'), (stC.2.2, s4.mem (cosetIDBase base n + s4.mem (idxInPBase base n + z)))) ∧
    (Memory.spec 0).clientState s
      (extendHAndCosetsProg (((base, n), (z, q)), ((hSize, t), (bestOrd, g)))) = s4 := by
  intro s1 itH stH s2 s3 hSize' maxCosets itC stC s4 hokH hokC hzIdx hzc
  unfold extendHAndCosetsProg; dsimp only
  rw [ite_eq_left hc, clientResult_bind_write, clientState_bind_write,
    clientResult_bind_write, clientState_bind_write,
    clientResult_bind, clientState_bind, ite_eq_left hokH,
    clientResult_bind, clientState_bind, clientResult_bind, clientState_bind,
    ite_eq_left hokC, clientResult_bind_read, clientState_bind_read,
    ite_eq_left hzIdx, clientResult_bind_read, clientState_bind_read,
    ite_eq_left hzc, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2608_07272
