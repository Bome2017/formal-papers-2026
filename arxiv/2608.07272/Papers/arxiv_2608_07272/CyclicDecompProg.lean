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
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic-Decomposition Word-RAM Subroutines (Part 1)

This module defines and certifies the first five `Memory.Prog` subroutines used by the
deterministic `O(n (log n + 1)²)` cyclic-decomposition algorithm for Lemma 3.4
(`lem:abelian-decomposition`, `main.tex:351-370`) of Youlong Ding, *"Linear-Time Verification of
Rings and Fields"* (`arXiv:2608.07272`).

## Main definitions

* `Papers.arxiv_2608_07272.findZeroProg`: scans `A(x, x) = x` for the unique idempotent.
* `Papers.arxiv_2608_07272.divPrimePowerProg`: extracts `q = p^e` and `rem' = rem / q`.
* `Papers.arxiv_2608_07272.extractSylowProg`: projects `([n], A)` onto the Sylow `p`-subgroup
  `P = { (n / q) • x }` in `O(n log n)` time.
* `Papers.arxiv_2608_07272.cosetOrderProg`, `Papers.arxiv_2608_07272.findMaxOrderCosetProg`:
  computes exact `p`-power orders in `P / H_t` and selects a maximal-order coset.
* `Papers.arxiv_2608_07272.liftGeneratorProg`: lifts a maximal-order coset representative to a
  direct-summand generator of exact order `p^a` in `P`.

## Main results

* Exact-basis `Realizes` certificates (with zero residual local work), `clientState` /
  `PreservesAt` frame lemmas, unconditional `memoryCost` upper bounds, and `ValidHistory`
  certificates for all six subroutines.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 1. Unique Idempotent Search (`findZeroProg`) -/

/-- Single iteration step of `findZeroProg`: checks whether `A(x, x) = x`. -/
@[expose] def findZeroStep : ℕ × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (n, (x, (cnt, z))) => do
    let v ← Memory.read (addAddr n x x)
    if v = x then pure (x + 1, (cnt + 1, x))
    else pure (x + 1, (cnt, z))

/-- Scan `x = 0, …, n - 1` for a unique idempotent `A(x, x) = x`. Returns `(1, z)` if unique,
otherwise `(0, 0)`. Read-only on memory. -/
@[expose] def findZeroProg (n : ℕ) : Memory.Prog (ℕ × ℕ) := do
  if 0 < n then
    let st ← iterate findZeroStep n n (0, (0, 0))
    if st.2.1 = 1 then pure (1, st.2.2) else pure (0, 0)
  else pure (0, 0)

private theorem findZeroStep_realizes :
    Realizes .exact findZeroStep (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => Fits w (2 + d.1 * d.1) ∧ d.2.1 < d.1 ∧ d.2.2.1 ≤ d.2.1) (fun _ _ => 0) := by
  unfold findZeroStep
  realize
  all_goals (apply h.1.of_le; nlinarith [h.2.1, h.2.2])

/-- Exact-basis realization certificate for `findZeroProg`. -/
theorem findZeroProg_realizes :
    Realizes .exact findZeroProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w n _ => Fits w (2 + n * n)) (fun _ _ => 0) := by
  unfold findZeroProg
  realize [findZeroStep_realizes]
  all_goals first
    | (exact h.of_le (by omega))
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = d ∧ st.2.1 ≤ st.1 ∧ Fits w (2 + d * d)) ?_
         (n := d) (a := (0, (0, 0))) (s := s) ⟨Nat.zero_add _, le_rfl, h⟩
       intro rem ⟨x, cnt, z⟩ t ⟨hsum, hcnt, hfit⟩
       dsimp only at hsum hcnt ⊢
       refine ⟨⟨hfit, by omega, hcnt⟩, ?_⟩
       unfold findZeroStep
       rw [clientResult_bind_read]
       split_ifs <;> simp only [clientResult_pure] <;> exact ⟨by omega, by omega, hfit⟩)

theorem clientState_findZeroProg (n : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (findZeroProg n) = s := by
  unfold findZeroProg
  split_ifs
  · rw [clientState_bind]
    have hst : (Memory.spec 0).clientState s (iterate findZeroStep n n (0, (0, 0))) = s :=
      clientState_iterate_eq_of findZeroStep n
        (fun _ t => by unfold findZeroStep; rw [clientState_bind_read]; split_ifs <;> rfl)
        n (0, (0, 0)) s
    rw [hst]
    split_ifs <;> rfl
  · rfl

theorem memoryCost_findZeroProg_le (n : ℕ) (s : Memory.State) :
    memoryCost (findZeroProg n) s ≤ n := by
  unfold findZeroProg
  split_ifs
  · have hstep : ∀ a t, memoryCost (findZeroStep (n, a)) t ≤ 1 := fun ⟨x, cnt, z⟩ t => by
      unfold findZeroStep
      rw [memoryCost_bind', memoryCost_read]
      split_ifs <;> simp [memoryCost_pure]
    have h1 := memoryCost_iterate_le_of findZeroStep 1 n hstep n (0, (0, 0)) s
    rw [memoryCost_bind']
    have h2 : memoryCost (if ((Memory.spec 0).clientResult s
        (iterate findZeroStep n n (0, (0, 0)))).2.1 = 1
        then pure (1, ((Memory.spec 0).clientResult s
          (iterate findZeroStep n n (0, (0, 0)))).2.2)
        else pure (0, 0))
        ((Memory.spec 0).clientState s (iterate findZeroStep n n (0, (0, 0)))) ≤ 0 := by
      exact memoryCost_ite_le (by simp) (by simp)
    omega
  · simp [memoryCost_pure]

theorem validHistory_findZeroProg {w n : ℕ} {s : Memory.State} (hfr : 2 + n * n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (findZeroProg n)) := by
  unfold findZeroProg
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun _ => validHistory_pure _ _ _))
  refine validHistory_iterate_fst (Inv := fun t => 2 + n * n ≤ t.frontier) n 0 (0, 0)
    (fun i hi b t ht => ⟨?_, ?_⟩) hfr
  · unfold findZeroStep
    refine validHistory_read_bind (by nlinarith) ?_
    exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
  · unfold findZeroStep
    rw [clientResult_bind_read]
    split_ifs <;> rfl

theorem findZeroProg_bounds (n : ℕ) (s : Memory.State) :
    let r := (Memory.spec 0).clientResult s (findZeroProg n)
    r.1 ≤ 1 ∧ (r.1 = 1 → r.2 < n) := by
  unfold findZeroProg
  split_ifs with hn
  · rw [clientResult_bind]
    have hinv := iterate_invariant_of findZeroStep n
      (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = n ∧ (st.2.1 = 1 → st.2.2 < n))
      (fun rem ⟨x, cnt, z⟩ t ⟨hsum, hz⟩ => by
        unfold findZeroStep
        rw [clientResult_bind_read]
        split_ifs <;> simp only [clientResult_pure]
        · exact ⟨by omega, fun _ => by omega⟩
        · exact ⟨by omega, hz⟩)
      (n := n) (a := (0, (0, 0))) (s := s) ⟨Nat.zero_add _, fun h => absurd h (by decide)⟩
    split_ifs with hc
    · simp only [clientResult_pure]; exact ⟨le_rfl, fun _ => hinv.2 hc⟩
    · simp only [clientResult_pure]; exact ⟨Nat.zero_le 1, fun h => absurd h (by decide)⟩
  · simp only [clientResult_pure]; exact ⟨Nat.zero_le 1, fun h => absurd h (by decide)⟩

/-! ### 2. Prime-Power Factor Extraction (`divPrimePowerProg`) -/

private def bitLenC (r : ℕ) : ℕ := if r = 0 then 0 else Nat.log 2 r + 1

private theorem bitLenC_div_lt {r p : ℕ} (hr : r ≠ 0) (hp : 2 ≤ p) :
    bitLenC (r / p) < bitLenC r := by
  unfold bitLenC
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

private theorem bitLenC_le_log_succ (r : ℕ) : bitLenC r ≤ Nat.log 2 r + 1 := by
  unfold bitLenC; split_ifs <;> omega

/-- Single while-loop step of `divPrimePowerProg`: divides out one factor of `p`. -/
@[expose] def divPrimePowerStep : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((origRem, p), ((q, e), (rem, _cont))) => do
    let _ ← Memory.read 0
    if 2 ≤ p ∧ 0 < rem ∧ rem % p = 0 ∧ q ≤ origRem / p ∧ e < origRem then
      let q' := q * p
      let e' := e + 1
      let rem' := rem / p
      if rem' % p = 0 ∧ 0 < rem' then pure ((q', e'), (rem', 1))
      else pure ((q', e'), (rem', 0))
    else pure ((q, e), (rem, 0))

private theorem divPrimePowerStep_realizes :
    Realizes .exact divPrimePowerStep
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ => Fits w (2 + d.1.1)) (fun _ _ => 0) := by
  unfold divPrimePowerStep
  realize
  all_goals
    rcases d with ⟨⟨origRem, p⟩, ⟨⟨q, e⟩, ⟨rem, cont⟩⟩⟩
    dsimp only at *
    first
      | omega
      | (apply h.of_le
         have hm : q * p ≤ origRem := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
         omega)
      | (apply h.of_le; omega)

/-- Given `(rem, p)` with `2 ≤ p` and `p ∣ rem`, extract `(q, (e, rem'))` where `q = p ^ e`,
`rem = q * rem'`, and `¬ (p ∣ rem')`. Read-only on memory. -/
@[expose] def divPrimePowerProg (d : ℕ × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rem := d.1
  let p := d.2
  if 2 ≤ p ∧ 0 < rem ∧ rem % p = 0 then
    let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) divPrimePowerStep (rem, p)
      (Nat.log 2 rem + 1) ((1, 0), (rem, 1))
    pure (st.1.1, (st.1.2, st.2.1))
  else pure (1, (0, rem))

private theorem divPrimePowerStep_preserves (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (s : Memory.State) : (Memory.spec 0).clientState s (divPrimePowerStep d) = s := by
  rcases d with ⟨⟨origRem, p⟩, ⟨⟨q, e⟩, ⟨rem, cont⟩⟩⟩
  unfold divPrimePowerStep; rw [clientState_bind_read]
  by_cases hc : 2 ≤ p ∧ 0 < rem ∧ rem % p = 0 ∧ q ≤ origRem / p ∧ e < origRem
  · rw [ite_eq_left hc]; dsimp only; split_ifs <;> rfl
  · rw [ite_eq_right hc]; rfl

private theorem divPrimePowerStep_cost (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (divPrimePowerStep d) s ≤ 1 := by
  rcases d with ⟨⟨origRem, p⟩, ⟨⟨q, e⟩, ⟨rem, cont⟩⟩⟩
  unfold divPrimePowerStep; rw [memoryCost_bind', memoryCost_read, clientState_read]
  refine le_trans (Nat.add_le_add_left (memoryCost_ite_le (k := 0) ?_ (by simp)) 1) (by omega)
  exact memoryCost_ite_le (k := 0) (by simp) (by simp)

private def divRank (st : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  if st.2.2 = 0 then 0 else bitLenC st.2.1

private theorem divPrimePowerStep_rank_lt {origRem p : ℕ} (hp : 2 ≤ p)
    (st : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) (hcont : st.2.2 ≠ 0) (hpos : 0 < st.2.1) :
    divRank ((Memory.spec 0).clientResult s (divPrimePowerStep ((origRem, p), st))) <
      divRank st ∧
    0 < ((Memory.spec 0).clientResult s (divPrimePowerStep ((origRem, p), st))).2.1 := by
  rcases st with ⟨⟨q, e⟩, ⟨rem, cont⟩⟩
  dsimp only at hcont hpos
  unfold divPrimePowerStep; rw [clientResult_bind_read]
  have hr_pos : 0 < divRank ((q, e), (rem, cont)) := by
    unfold divRank bitLenC; simp [hcont, hpos.ne']
  by_cases hc : 2 ≤ p ∧ 0 < rem ∧ rem % p = 0 ∧ q ≤ origRem / p ∧ e < origRem
  · rw [ite_eq_left hc]
    have hrem'_pos : 0 < rem / p :=
      Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hc.2.2.1)) (by omega)
    by_cases hc2 : (rem / p) % p = 0 ∧ 0 < rem / p
    · rw [ite_eq_left hc2, clientResult_pure]
      refine ⟨?_, hrem'_pos⟩
      unfold divRank
      simp only [Nat.one_ne_zero, ↓reduceIte, hcont]
      exact bitLenC_div_lt hpos.ne' hp
    · rw [ite_eq_right hc2, clientResult_pure]
      exact ⟨by unfold divRank; simp only [↓reduceIte]; exact hr_pos, hrem'_pos⟩
  · rw [ite_eq_right hc, clientResult_pure]
    exact ⟨by unfold divRank; simp only [↓reduceIte]; exact hr_pos, hpos⟩

theorem divPrimePowerProg_realizes :
    Realizes .exact divPrimePowerProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => Fits w (2 + d.1)) (fun _ _ => 0) := by
  unfold divPrimePowerProg
  realize [divPrimePowerStep_realizes]
  all_goals first
    | omega
    | (exact h.of_le (by omega))
    | (intro _
       refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) divPrimePowerStep _ w (d.1, d.2)
         (fun (st : (ℕ × ℕ) × (ℕ × ℕ)) _ => 0 < st.2.1) (fun st _ => divRank st)
         (fun st _ hpos h0 => by
           unfold divRank bitLenC at h0
           by_cases hc : st.2.2 = 0
           · exact not_not.mpr hc
           · simp [hc, hpos.ne'] at h0)
         (fun st t hpos hcont => by
           have hr := divPrimePowerStep_rank_lt (origRem := d.1) (p := d.2) (by omega)
             st t hcont hpos
           exact ⟨h, hr.2, hr.1⟩)
         (m := Nat.log 2 d.1 + 1) (a := ((1, 0), (d.1, 1))) (s := s) (by assumption)
         (by unfold divRank; simp only [Nat.one_ne_zero, ↓reduceIte]
             exact bitLenC_le_log_succ d.1))

theorem clientState_divPrimePowerProg (d : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (divPrimePowerProg d) = s := by
  rcases d with ⟨rem, p⟩
  unfold divPrimePowerProg; dsimp only
  split_ifs
  · rw [clientState_bind, clientState_pure]
    exact clientState_boundedWhile_eq_of _ _ _ (fun _ t _ => divPrimePowerStep_preserves _ t) _ _ s
  · rfl

theorem memoryCost_divPrimePowerProg_le (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (divPrimePowerProg d) s ≤ Nat.log 2 d.1 + 1 := by
  rcases d with ⟨rem, p⟩
  unfold divPrimePowerProg; dsimp only
  split_ifs with hc
  · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    obtain ⟨hcost, _, _⟩ := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) divPrimePowerStep
      (rem, p) (fun st _ => 0 < st.2.1) (fun st _ => divRank st) 1
      (fun st _ hpos h0 => by
        unfold divRank bitLenC at h0
        by_cases hcont : st.2.2 = 0
        · exact not_not.mpr hcont
        · simp [hcont, hpos.ne'] at h0)
      (fun st t hpos hcont => by
        have hr := divPrimePowerStep_rank_lt (origRem := rem) hc.1 st t hcont hpos
        exact ⟨divPrimePowerStep_cost _ t, hr.2, hr.1⟩)
      (Nat.log 2 rem + 1) ((1, 0), (rem, 1)) s hc.2.1
      (by unfold divRank; simp only [Nat.one_ne_zero, ↓reduceIte]; exact bitLenC_le_log_succ rem)
    have hrle : divRank ((1, 0), (rem, 1)) ≤ Nat.log 2 rem + 1 := by
      unfold divRank; simp only [Nat.one_ne_zero, ↓reduceIte]; exact bitLenC_le_log_succ rem
    omega
  · simp [memoryCost_pure]

theorem validHistory_divPrimePowerProg {w : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hfr : 0 < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (divPrimePowerProg d)) := by
  rcases d with ⟨rem, p⟩
  unfold divPrimePowerProg; dsimp only
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_boundedWhile_inv (Inv := fun t => 0 < t.frontier) _ _ _ (fun st t ht _ => ?_)
    _ _ hfr
  unfold divPrimePowerStep
  exact validHistory_read_bind ht
    (validHistory_ite (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
      (fun _ => validHistory_pure _ _ _)) (fun _ => validHistory_pure _ _ _))

/-! ### 3. Sylow `p`-Subgroup Projection (`extractSylowProg`) -/

/-- Single iteration step of `extractSylowProg`: projects `x` to `m • x` and records it in `P`. -/
@[expose] def extractSylowStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((((base, n), (z, q)), m), (x, (ok, cnt)))) => do
    let _ ← Memory.read 0
    if ok = 1 then
      let res ← nsmulAProg ((n, z), (x, m))
      if res.1 = 1 ∧ res.2 < n then
        let y := res.2
        let seen ← Memory.read (inPBase base n + y)
        if seen = 0 then
          if cnt < q then
            Memory.write (inPBase base n + y) 1
            Memory.write (elemOfPBase base n + cnt) y
            Memory.write (idxInPBase base n + y) cnt
            pure (x + 1, (1, cnt + 1))
          else pure (x + 1, (0, cnt))
        else pure (x + 1, (1, cnt))
      else pure (x + 1, (0, cnt))
    else pure (x + 1, (0, cnt))

/-- Extract the Sylow subgroup `P = {m • x : x < n}` of target cardinality `q`, for
`d = (((base, n), (z, q)), m)`. Returns `1` iff exactly `q` distinct elements including `z` are
recorded in `inP`, `elemOfP`, `idxInP`. -/
@[expose] def extractSylowProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let base := d.1.1.1
  let n := d.1.1.2
  let z := d.1.2.1
  let q := d.1.2.2
  fillRange ((inPBase base n, 0), n)
  let st ← iterate extractSylowStep d n (0, (1, 0))
  if st.2.1 = 1 ∧ st.2.2 = q ∧ z < n then
    let zInP ← Memory.read (inPBase base n + z)
    if zInP = 1 then pure 1 else pure 0
  else pure 0

private theorem extractSylowStep_realizes :
    Realizes .exact extractSylowStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.1.1.2.2 ≤ d.1.1.1.2 ∧ d.2.1 < d.1.1.1.2 ∧ d.2.2.2 ≤ d.1.1.2.2)
      (fun _ _ => 0) := by
  unfold extractSylowStep
  realize [nsmulAProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, m⟩, ⟨x, ok, cnt⟩⟩
    dsimp only at *
    exact h.1.of_le (by grind)

private theorem extractSylowStep_fst_cnt
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (st : ℕ × (ℕ × ℕ)) (t : Memory.State)
    (hcnt : st.2.2 ≤ env.1.2.2) :
    let r := (Memory.spec 0).clientResult t (extractSylowStep (env, st))
    r.1 = st.1 + 1 ∧ r.2.2 ≤ env.1.2.2 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, m⟩
  rcases st with ⟨x, ok, cnt⟩
  dsimp only at hcnt
  unfold extractSylowStep; rw [clientResult_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, clientResult_bind, clientState_nsmulAProg]
    set res := (Memory.spec 0).clientResult t (nsmulAProg ((n, z), (x, m)))
    by_cases h2 : res.1 = 1 ∧ res.2 < n
    · rw [ite_eq_left h2, clientResult_bind_read]
      by_cases h3 : t.mem (inPBase base n + res.2) = 0
      · rw [ite_eq_left h3]
        by_cases h4 : cnt < q
        · rw [ite_eq_left h4, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_pure]
          dsimp only; exact ⟨rfl, by omega⟩
        · rw [ite_eq_right h4, clientResult_pure]; exact ⟨rfl, hcnt⟩
      · rw [ite_eq_right h3, clientResult_pure]; exact ⟨rfl, hcnt⟩
    · rw [ite_eq_right h2, clientResult_pure]; exact ⟨rfl, hcnt⟩
  · rw [ite_eq_right h1, clientResult_pure]; exact ⟨rfl, hcnt⟩

theorem extractSylowProg_realizes :
    Realizes .exact extractSylowProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        2 + d.1.1.2 * d.1.1.2 ≤ d.1.1.1 ∧ d.1.2.2 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold extractSylowProg
  realize [fillRange_realizes, extractSylowStep_realizes]
  all_goals first
    | (rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, m⟩
       dsimp only at *
       exact h.1.of_le (by grind))
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = d.1.1.2 ∧ st.2.2 ≤ d.1.2.2) ?_
         (n := d.1.1.2) (a := (0, (1, 0))) (s := _) ⟨Nat.zero_add _, Nat.zero_le _⟩
       intro rem st t ⟨hsum, hcnt⟩
       have hr := extractSylowStep_fst_cnt d st t hcnt
       dsimp only at hr ⊢
       exact ⟨⟨h.1, h.2.1, h.2.2, by omega, hcnt⟩, by omega, hr.2⟩)

theorem preservesAt_extractSylowProg {a : ℕ} {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ}
    (hq : d.1.2.2 ≤ d.1.1.2)
    (ha : a < d.1.1.1 ∨ d.1.1.1 + 3 * (d.1.1.2 + 1) ≤ a) :
    PreservesAt a (extractSylowProg d) := fun s => by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, m⟩
  dsimp only at hq ha
  unfold extractSylowProg; dsimp only
  rw [clientState_bind, clientState_bind]
  have h1 : ((Memory.spec 0).clientState s (fillRange ((inPBase base n, 0), n))).mem a = s.mem a :=
    (fillRange_spec base 0 n s).2.1 a (by omega)
  have h2 : PreservesAt a (iterate extractSylowStep (((base, n), (z, q)), m) n (0, (1, 0))) :=
    fun s1 => by
      refine (iterate_invariant_of extractSylowStep (((base, n), (z, q)), m)
        (fun _ (st : ℕ × (ℕ × ℕ)) t => st.2.2 ≤ q ∧ t.mem a = s1.mem a)
        (fun _ ⟨x, ok, cnt⟩ t ⟨hcnt, hm⟩ => ?_) ⟨Nat.zero_le _, rfl⟩).2
      dsimp only at hcnt
      unfold extractSylowStep
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientResult_bind, clientState_bind, clientState_nsmulAProg]
        set r := (Memory.spec 0).clientResult t (nsmulAProg ((n, z), (x, m)))
        by_cases hok1 : r.1 = 1 ∧ r.2 < n
        · rw [ite_eq_left hok1, clientResult_bind_read, clientState_bind_read]
          by_cases hseen : t.mem (inPBase base n + r.2) = 0
          · rw [ite_eq_left hseen]
            by_cases hcq : cnt < q
            · rw [ite_eq_left hcq, clientResult_bind_write, clientState_bind_write,
                clientResult_bind_write, clientState_bind_write,
                clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              refine ⟨by dsimp only; omega, ?_⟩
              dsimp only
              rw [Function.update_of_ne (by grind),
                Function.update_of_ne (by grind),
                Function.update_of_ne (by grind)]
              exact hm
            · rw [ite_eq_right hcq, clientResult_pure, clientState_pure]; exact ⟨hcnt, hm⟩
          · rw [ite_eq_right hseen, clientResult_pure, clientState_pure]; exact ⟨hcnt, hm⟩
        · rw [ite_eq_right hok1, clientResult_pure, clientState_pure]; exact ⟨hcnt, hm⟩
      · rw [ite_eq_right hok, clientResult_pure, clientState_pure]; exact ⟨hcnt, hm⟩
  set s1 := (Memory.spec 0).clientState s (fillRange ((inPBase base n, 0), n))
  set st := (Memory.spec 0).clientResult s1
    (iterate extractSylowStep (((base, n), (z, q)), m) n (0, (1, 0)))
  set s2 := (Memory.spec 0).clientState s1
    (iterate extractSylowStep (((base, n), (z, q)), m) n (0, (1, 0)))
  have h3 : ((Memory.spec 0).clientState s2
      (if st.2.1 = 1 ∧ st.2.2 = q ∧ z < n then
        do let zInP ← Memory.read (inPBase base n + z); if zInP = 1 then pure 1 else pure 0
      else pure 0)).mem a = s2.mem a := by
    by_cases hc : st.2.1 = 1 ∧ st.2.2 = q ∧ z < n
    · rw [ite_eq_left hc, clientState_bind_read]; split_ifs <;> rfl
    · rw [ite_eq_right hc]; rfl
  exact h3.trans ((h2 s1).trans h1)

theorem memoryCost_extractSylowProg_le (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (extractSylowProg d) s ≤
      d.1.1.2 + d.1.1.2 * (3 * (Nat.log 2 d.2 + 1) + 5) + 1 := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, m⟩
  unfold extractSylowProg; dsimp only
  have h1 := memoryCost_fillRange_le ((inPBase base n, 0), n) s
  dsimp only at h1
  have hstep : ∀ st t, memoryCost (extractSylowStep ((((base, n), (z, q)), m), st)) t ≤
      3 * (Nat.log 2 m + 1) + 5 := fun ⟨x, ok, cnt⟩ t => by
    unfold extractSylowStep
    rw [memoryCost_bind', memoryCost_read, clientState_read]
    refine le_trans (Nat.add_le_add_left
      (memoryCost_ite_le (k := 3 * (Nat.log 2 m + 1) + 4) ?_ (by simp)) 1) (by omega)
    rw [memoryCost_bind']
    have hnm := memoryCost_nsmulAProg_le ((n, z), (x, m)) t
    dsimp only at hnm
    refine le_trans (Nat.add_le_add hnm (memoryCost_ite_le (k := 4) ?_ (by simp))) (by omega)
    refine memoryCost_read_bind_le (k := 3) fun _ _ => memoryCost_ite_le (k := 3) ?_ (by simp)
    refine memoryCost_ite_le (k := 3) ?_ (by simp)
    exact memoryCost_write_bind_le (k := 2) fun _ _ => memoryCost_write_bind_le (k := 1) fun _ _ =>
      memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _
  rw [memoryCost_bind', memoryCost_bind']
  set s1 := (Memory.spec 0).clientState s (fillRange ((inPBase base n, 0), n))
  have h2 := memoryCost_iterate_le_of extractSylowStep (3 * (Nat.log 2 m + 1) + 5)
    (((base, n), (z, q)), m) hstep n (0, (1, 0)) s1
  have hmul : (3 * (Nat.log 2 m + 1) + 5) * n = n * (3 * (Nat.log 2 m + 1) + 5) := Nat.mul_comm _ _
  refine le_trans (Nat.add_le_add h1 (Nat.add_le_add h2 (memoryCost_ite_le (k := 1) ?_ (by simp))))
    (by omega)
  exact memoryCost_read_bind_le (k := 0) fun _ _ =>
    memoryCost_ite_le (k := 0) (Nat.zero_le _) (Nat.zero_le _)

theorem validHistory_extractSylowProg {w : ℕ} {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ} {s : Memory.State}
    (hs : AbelianMemReady w d.1.1.1 d.1.1.2 s)
    (hw : Fits w (d.1.1.1 + abelianScratch d.1.1.2))
    (hq : d.1.2.2 ≤ d.1.1.2) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (extractSylowProg d)) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, m⟩
  dsimp only at hs hw hq
  unfold extractSylowProg; dsimp only
  refine validHistory_bind_abelianReady hs
    (validHistory_fillRange hs
      (fun t ht => by have := ht.2.2; grind)
      (fits_zero w)) fun _ s1 hs1 => ?_
  refine validHistory_bind_abelianReady hs1 ?_ fun _ s2 hs2 => ?_
  · refine validHistory_iterate_fst (Inv := AbelianMemReady w base n) n 0 (1, 0)
      (fun i hi b t ht => ⟨?_, ?_⟩) hs1
    · rcases b with ⟨ok, cnt⟩
      have hfr := ht.2.2; have h2 := ht.2.1
      unfold extractSylowStep; dsimp only
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_bind_step
        (validHistory_nsmulAProg (by grind)) ?_
      rw [clientState_nsmulAProg]
      refine validHistory_ite (fun hok1 => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_ite (fun hcq => ?_) (fun _ => validHistory_pure _ _ _)
      exact validHistory_write_bind (by grind)
        (hw.of_le (by grind))
        (validHistory_write_bind (by grind)
          (hw.of_le (by grind))
          (validHistory_write_bind (by grind)
            (hw.of_le (by grind))
            (validHistory_pure _ _ _)))
    · rcases b with ⟨ok, cnt⟩
      unfold extractSylowStep; rw [clientResult_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientResult_bind, clientState_nsmulAProg]
        set res := (Memory.spec 0).clientResult t (nsmulAProg ((n, z), (i, m)))
        by_cases h2 : res.1 = 1 ∧ res.2 < n
        · rw [ite_eq_left h2, clientResult_bind_read]
          by_cases h3 : t.mem (inPBase base n + res.2) = 0
          · rw [ite_eq_left h3]
            by_cases h4 : cnt < q
            · rw [ite_eq_left h4, clientResult_bind_write, clientResult_bind_write,
                clientResult_bind_write, clientResult_pure]
            · rw [ite_eq_right h4, clientResult_pure]
          · rw [ite_eq_right h3, clientResult_pure]
        · rw [ite_eq_right h2, clientResult_pure]
      · rw [ite_eq_right hok, clientResult_pure]
  · refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_read_bind
      (by have := hs2.2.2; grind)
      (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))

/-! ### 4. Quotient Coset Orders and Maximal-Order Selection -/

/-- Single while-loop step of `cosetOrderProg`: multiplies the current coset by `p`. -/
@[expose] def cosetOrderStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))) → Memory.Prog ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))
  | (((((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))),
      ((ok, cur), ((a, ord), _cont)))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ a < e ∧ cur < numCosets ∧ 2 ≤ p ∧ ord ≤ q / p then
      let rElem ← Memory.read (repBase base n + cur)
      if rElem < n then
        let res ← nsmulAProg ((n, z), (rElem, p))
        if res.1 = 1 ∧ res.2 < n then
          let y := res.2
          let inP ← Memory.read (inPBase base n + y)
          if inP = 1 then
            let idx ← Memory.read (idxInPBase base n + y)
            if idx < q then
              let nxt ← Memory.read (cosetIDBase base n + idx)
              if nxt < numCosets then
                let a' := a + 1
                let ord' := ord * p
                if nxt = zeroCoset then pure ((1, nxt), ((a', ord'), 0))
                else if a' < e then pure ((1, nxt), ((a', ord'), 1))
                else pure ((0, zeroCoset), ((a', ord'), 0))
              else pure ((0, zeroCoset), ((a, ord), 0))
            else pure ((0, zeroCoset), ((a, ord), 0))
          else pure ((0, zeroCoset), ((a, ord), 0))
        else pure ((0, zeroCoset), ((a, ord), 0))
      else pure ((0, zeroCoset), ((a, ord), 0))
    else pure ((0, zeroCoset), ((a, ord), 0))

/-- Compute the minimal `a ≤ e` such that `p^a • u = zeroCoset` in `P / H_t`.
Returns `((ok, a), p^a)`. Read-only on memory. -/
@[expose] def cosetOrderProg (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))) :
    Memory.Prog ((ℕ × ℕ) × ℕ) := do
  let base := d.1.1.1; let n := d.1.1.2; let z := d.1.2.1; let p := d.1.2.2
  let q := d.2.1.1; let e := d.2.1.2
  let numCosets := d.2.2.1.1; let zeroCoset := d.2.2.1.2; let u := d.2.2.2
  if u = zeroCoset then pure ((1, 0), 1)
  else
    let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) cosetOrderStep
      (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))) e ((1, u), ((0, 1), 1))
    pure ((st.1.1, st.2.1.1), st.2.1.2)

private theorem cosetOrderStep_realizes :
    Realizes .exact cosetOrderStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))))
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.1.2.1.1 ≤ d.1.1.1.2 ∧ d.1.2.1.2 ≤ d.1.1.1.2 ∧ d.1.2.2.1 ≤ d.1.1.1.2)
      (fun _ _ => 0) := by
  unfold cosetOrderStep
  realize [nsmulAProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨numCosets, zeroCoset⟩⟩⟩,
      ⟨⟨ok, cur⟩, ⟨⟨a, ord⟩, cont⟩⟩⟩
    dsimp only at *
    first
      | omega
      | (apply h.1.of_le; grind)
      | (have hm : ord * p ≤ q := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
         apply h.1.of_le; grind)

private theorem cosetOrderStep_preserves (d) (s : Memory.State) :
    (Memory.spec 0).clientState s (cosetOrderStep d) = s := by
  rcases d with ⟨⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨numCosets, zeroCoset⟩⟩⟩,
    ⟨⟨ok, cur⟩, ⟨⟨a, ord⟩, cont⟩⟩⟩
  unfold cosetOrderStep; rw [clientState_bind_read]
  by_cases h1 : ok = 1 ∧ a < e ∧ cur < numCosets ∧ 2 ≤ p ∧ ord ≤ q / p
  · rw [ite_eq_left h1, clientState_bind_read]
    set rElem := s.mem (repBase base n + cur)
    by_cases h2 : rElem < n
    · rw [ite_eq_left h2, clientState_bind, clientState_nsmulAProg]
      set res := (Memory.spec 0).clientResult s (nsmulAProg ((n, z), (rElem, p)))
      by_cases h3 : res.1 = 1 ∧ res.2 < n
      · rw [ite_eq_left h3, clientState_bind_read]
        by_cases h4 : s.mem (inPBase base n + res.2) = 1
        · rw [ite_eq_left h4, clientState_bind_read]
          set idx := s.mem (idxInPBase base n + res.2)
          by_cases h5 : idx < q
          · rw [ite_eq_left h5, clientState_bind_read]
            by_cases h6 : s.mem (cosetIDBase base n + idx) < numCosets
            · rw [ite_eq_left h6]; dsimp only; split_ifs <;> rfl
            · rw [ite_eq_right h6]; rfl
          · rw [ite_eq_right h5]; rfl
        · rw [ite_eq_right h4]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

private theorem cosetOrderStep_cost
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))))
    (s : Memory.State) :
    memoryCost (cosetOrderStep d) s ≤ 3 * (Nat.log 2 d.1.1.2.2 + 1) + 5 := by
  rcases d with ⟨⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨numCosets, zeroCoset⟩⟩⟩,
    ⟨⟨ok, cur⟩, ⟨⟨a, ord⟩, cont⟩⟩⟩
  unfold cosetOrderStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientState_read]
  refine le_trans (Nat.add_le_add_left
    (memoryCost_ite_le (k := 3 * (Nat.log 2 p + 1) + 4) ?_ (by simp)) 1) (by omega)
  rw [memoryCost_bind', memoryCost_read, clientState_read]
  refine le_trans (Nat.add_le_add_left
    (memoryCost_ite_le (k := 3 * (Nat.log 2 p + 1) + 3) ?_ (by simp)) 1) (by omega)
  rw [memoryCost_bind']
  have hnm := memoryCost_nsmulAProg_le ((n, z), (s.mem (repBase base n + cur), p)) s
  dsimp only at hnm
  refine le_trans (Nat.add_le_add hnm (memoryCost_ite_le (k := 3) ?_ (by simp))) (by omega)
  refine memoryCost_read_bind_le (k := 2) fun _ _ => memoryCost_ite_le (k := 2) ?_ (by simp)
  refine memoryCost_read_bind_le (k := 1) fun _ _ => memoryCost_ite_le (k := 1) ?_ (by simp)
  refine memoryCost_read_bind_le (k := 0) fun _ _ => memoryCost_ite_le (k := 0) ?_ (by simp)
  exact memoryCost_ite_le (k := 0) (Nat.zero_le _)
    (memoryCost_ite_le (k := 0) (Nat.zero_le _) (Nat.zero_le _))

private def cosetRank (e : ℕ) (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) : ℕ :=
  if st.2.2 = 0 then 0 else e - st.2.1.1

private theorem cosetOrderStep_rank_lt {env : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))}
    (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (s : Memory.State)
    (hcont : st.2.2 ≠ 0) (ha : st.2.1.1 < env.2.1.2) :
    let r := (Memory.spec 0).clientResult s (cosetOrderStep (env, st))
    cosetRank env.2.1.2 r < cosetRank env.2.1.2 st ∧
    (r.2.2 ≠ 0 → r.2.1.1 < env.2.1.2) := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨numCosets, zeroCoset⟩⟩⟩
  rcases st with ⟨⟨ok, cur⟩, ⟨⟨a, ord⟩, cont⟩⟩
  dsimp only at hcont ha
  have hr_pos : 0 < cosetRank e ((ok, cur), ((a, ord), cont)) := by
    unfold cosetRank; simp [hcont]; omega
  unfold cosetOrderStep; rw [clientResult_bind_read]
  by_cases h1 : ok = 1 ∧ a < e ∧ cur < numCosets ∧ 2 ≤ p ∧ ord ≤ q / p
  · rw [ite_eq_left h1, clientResult_bind_read]
    set rElem := s.mem (repBase base n + cur)
    by_cases h2 : rElem < n
    · rw [ite_eq_left h2, clientResult_bind, clientState_nsmulAProg]
      set res := (Memory.spec 0).clientResult s (nsmulAProg ((n, z), (rElem, p)))
      by_cases h3 : res.1 = 1 ∧ res.2 < n
      · rw [ite_eq_left h3, clientResult_bind_read]
        by_cases h4 : s.mem (inPBase base n + res.2) = 1
        · rw [ite_eq_left h4, clientResult_bind_read]
          set idx := s.mem (idxInPBase base n + res.2)
          by_cases h5 : idx < q
          · rw [ite_eq_left h5, clientResult_bind_read]
            set nxt := s.mem (cosetIDBase base n + idx)
            by_cases h6 : nxt < numCosets
            · rw [ite_eq_left h6]
              by_cases h7 : nxt = zeroCoset
              · rw [ite_eq_left h7, clientResult_pure]
                exact ⟨by unfold cosetRank; simp only [↓reduceIte]; exact hr_pos,
                  fun h => absurd rfl h⟩
              · rw [ite_eq_right h7]
                by_cases h8 : a + 1 < e
                · rw [ite_eq_left h8, clientResult_pure]
                  refine ⟨?_, fun _ => h8⟩
                  unfold cosetRank; simp only [Nat.one_ne_zero, ↓reduceIte, hcont]; omega
                · rw [ite_eq_right h8, clientResult_pure]
                  exact ⟨by unfold cosetRank; simp only [↓reduceIte]; exact hr_pos,
                    fun h => absurd rfl h⟩
            · rw [ite_eq_right h6, clientResult_pure]
              exact ⟨by unfold cosetRank; simp only [↓reduceIte]; exact hr_pos,
                fun h => absurd rfl h⟩
          · rw [ite_eq_right h5, clientResult_pure]
            exact ⟨by unfold cosetRank; simp only [↓reduceIte]; exact hr_pos, fun h => absurd rfl h⟩
        · rw [ite_eq_right h4, clientResult_pure]
          exact ⟨by unfold cosetRank; simp only [↓reduceIte]; exact hr_pos, fun h => absurd rfl h⟩
      · rw [ite_eq_right h3, clientResult_pure]
        exact ⟨by unfold cosetRank; simp only [↓reduceIte]; exact hr_pos, fun h => absurd rfl h⟩
    · rw [ite_eq_right h2, clientResult_pure]
      exact ⟨by unfold cosetRank; simp only [↓reduceIte]; exact hr_pos, fun h => absurd rfl h⟩
  · rw [ite_eq_right h1, clientResult_pure]
    exact ⟨by unfold cosetRank; simp only [↓reduceIte]; exact hr_pos, fun h => absurd rfl h⟩

theorem cosetOrderProg_realizes :
    Realizes .exact cosetOrderProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        2 + d.1.1.2 * d.1.1.2 ≤ d.1.1.1 ∧
        d.2.1.1 ≤ d.1.1.2 ∧ 1 ≤ d.2.1.2 ∧ d.2.1.2 ≤ d.1.1.2 ∧ d.2.2.1.1 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold cosetOrderProg
  realize [cosetOrderStep_realizes]
  all_goals first
    | (exact h.1.of_le (by grind))
    | (intro _
       refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) cosetOrderStep _ w
         (((d.1.1.1, d.1.1.2), (d.1.2.1, d.1.2.2)), ((d.2.1.1, d.2.1.2), (d.2.2.1.1, d.2.2.1.2)))
         (fun (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) _ => st.2.2 ≠ 0 → st.2.1.1 < d.2.1.2)
         (fun st _ => cosetRank d.2.1.2 st)
         (fun st _ ha h0 => by
           unfold cosetRank at h0
           by_cases hc : st.2.2 = 0
           · exact not_not.mpr hc
           · simp only [hc, ↓reduceIte] at h0; have := ha hc; omega)
         ?_
         (m := d.2.1.2) (a := ((1, d.2.2.2), ((0, 1), 1))) (s := s)
         (fun _ => by dsimp only; have := h.2.2.2.1; omega)
         (by unfold cosetRank; simp only [Nat.one_ne_zero, ↓reduceIte]; omega)
       intro st t ha hcont
       have hr := cosetOrderStep_rank_lt
         (env := (((d.1.1.1, d.1.1.2), (d.1.2.1, d.1.2.2)),
           ((d.2.1.1, d.2.1.2), (d.2.2.1.1, d.2.2.1.2)))) st t hcont (ha hcont)
       exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, hr.2, hr.1⟩)

theorem clientState_cosetOrderProg (d) (s : Memory.State) :
    (Memory.spec 0).clientState s (cosetOrderProg d) = s := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨⟨numCosets, zeroCoset⟩, u⟩⟩⟩
  unfold cosetOrderProg; dsimp only
  split_ifs
  · rfl
  · rw [clientState_bind, clientState_pure]
    exact clientState_boundedWhile_eq_of _ _ _ (fun _ t _ => cosetOrderStep_preserves _ t) _ _ s

theorem memoryCost_cosetOrderProg_le
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))) (s : Memory.State) :
    memoryCost (cosetOrderProg d) s ≤ d.2.1.2 * (3 * (Nat.log 2 d.1.2.2 + 1) + 5) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨⟨numCosets, zeroCoset⟩, u⟩⟩⟩
  unfold cosetOrderProg; dsimp only
  split_ifs
  · simp [memoryCost_pure]
  · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    by_cases he : e = 0
    · subst he; simp [boundedWhile]
    · obtain ⟨hcost, _, _⟩ := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) cosetOrderStep
        (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset)))
        (fun st _ => st.2.2 ≠ 0 → st.2.1.1 < e) (fun st _ => cosetRank e st)
        (3 * (Nat.log 2 p + 1) + 5)
        (fun st _ ha h0 => by
          unfold cosetRank at h0
          by_cases hc : st.2.2 = 0
          · exact not_not.mpr hc
          · simp only [hc, ↓reduceIte] at h0; have := ha hc; omega)
        (fun st t ha hcont => by
          have hr := cosetOrderStep_rank_lt
            (env := (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset)))) st t hcont (ha hcont)
          exact ⟨cosetOrderStep_cost _ t, hr.2, hr.1⟩)
        e ((1, u), ((0, 1), 1)) s (fun _ => by dsimp only; omega)
        (by unfold cosetRank; simp only [Nat.one_ne_zero, ↓reduceIte]; omega)
      have hr : cosetRank e ((1, u), ((0, 1), 1)) = e := by unfold cosetRank; simp
      rw [hr] at hcost
      exact le_trans hcost (by rw [Nat.mul_comm])

theorem validHistory_cosetOrderProg {w : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))} {s : Memory.State}
    (hs : AbelianMemReady w d.1.1.1 d.1.1.2 s)
    (hq : d.2.1.1 ≤ d.1.1.2) (hnc : d.2.2.1.1 ≤ d.1.1.2) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (cosetOrderProg d)) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨⟨numCosets, zeroCoset⟩, u⟩⟩⟩
  dsimp only at hs hq hnc
  unfold cosetOrderProg; dsimp only
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => ?_)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_boundedWhile_inv (Inv := AbelianMemReady w base n) _ _ _
    (fun st t ht _ => ?_) _ _ hs
  have hfr := ht.2.2; have h2 := ht.2.1
  unfold cosetOrderStep; dsimp only
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step
    (validHistory_nsmulAProg (by grind)) ?_
  rw [clientState_nsmulAProg]
  refine validHistory_ite (fun h3 => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun h5 => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  exact validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
      (fun _ => validHistory_pure _ _ _))

/-- Single iteration step of `findMaxOrderCosetProg`: inspects coset `u` and updates the best. -/
@[expose] def findMaxOrderStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))) → Memory.Prog (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))
  | (((((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))),
      (u, ((ok, bestU), (bestExp, bestOrd))))) => do
    let _ ← Memory.read 0
    if ok = 1 then
      let res ← cosetOrderProg (((base, n), (z, p)), ((q, e), ((numCosets, zeroCoset), u)))
      if res.1.1 = 1 then
        if bestExp < res.1.2 then pure (u + 1, ((1, u), (res.1.2, res.2)))
        else pure (u + 1, ((1, bestU), (bestExp, bestOrd)))
      else pure (u + 1, ((0, bestU), (bestExp, bestOrd)))
    else pure (u + 1, ((0, bestU), (bestExp, bestOrd)))

/-- Scan all `numCosets` cosets to find a coset `bestU` maximizing its `p`-power order `p^bestExp`.
Returns `((ok, bestU), (bestExp, bestOrd))`. Read-only on memory. -/
@[expose] def findMaxOrderCosetProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let res ← iterate findMaxOrderStep d d.2.2.1 (0, ((1, 0), (0, 1)))
  pure res.2

private theorem findMaxOrderStep_realizes :
    Realizes .exact findMaxOrderStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.1.2.1.1 ≤ d.1.1.1.2 ∧ 1 ≤ d.1.2.1.2 ∧ d.1.2.1.2 ≤ d.1.1.1.2 ∧
        d.1.2.2.1 ≤ d.1.1.1.2 ∧ d.2.1 < d.1.2.2.1)
      (fun _ _ => 0) := by
  unfold findMaxOrderStep
  realize [cosetOrderProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨numCosets, zeroCoset⟩⟩⟩,
      ⟨u, ⟨ok, bestU⟩, ⟨bestExp, bestOrd⟩⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.1
      | (apply h.1.of_le; grind)

theorem findMaxOrderCosetProg_realizes :
    Realizes .exact findMaxOrderCosetProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        2 + d.1.1.2 * d.1.1.2 ≤ d.1.1.1 ∧
        d.2.1.1 ≤ d.1.1.2 ∧ 1 ≤ d.2.1.2 ∧ d.2.1.2 ≤ d.1.1.2 ∧ d.2.2.1 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold findMaxOrderCosetProg
  realize [findMaxOrderStep_realizes]
  all_goals first
    | (exact h.1.of_le (by grind))
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) _ => st.1 + rem = d.2.2.1) ?_
         (n := d.2.2.1) (a := (0, ((1, 0), (0, 1)))) (s := s) (Nat.zero_add _)
       intro rem ⟨u, st'⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, by omega⟩, ?_⟩
       unfold findMaxOrderStep; rw [clientResult_bind_read]
       by_cases h1 : st'.1.1 = 1
       · rw [ite_eq_left h1, clientResult_bind]
         split_ifs <;> simp only [clientResult_pure] <;> omega
       · rw [ite_eq_right h1, clientResult_pure]; omega)

theorem clientState_findMaxOrderCosetProg (d) (s : Memory.State) :
    (Memory.spec 0).clientState s (findMaxOrderCosetProg d) = s := by
  unfold findMaxOrderCosetProg; rw [clientState_bind, clientState_pure]
  refine clientState_iterate_eq_of findMaxOrderStep d (fun st t => ?_) d.2.2.1 _ s
  unfold findMaxOrderStep; rw [clientState_bind_read]
  by_cases h1 : st.2.1.1 = 1
  · rw [ite_eq_left h1, clientState_bind, clientState_cosetOrderProg]
    split_ifs <;> rfl
  · rw [ite_eq_right h1]; rfl

theorem memoryCost_findMaxOrderCosetProg_le
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (findMaxOrderCosetProg d) s ≤
      d.2.2.1 * (d.2.1.2 * (3 * (Nat.log 2 d.1.2.2 + 1) + 5) + 1) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨numCosets, zeroCoset⟩⟩⟩
  unfold findMaxOrderCosetProg; dsimp only
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  have hstep : ∀ st t,
      memoryCost (findMaxOrderStep ((((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))), st))
        t ≤ e * (3 * (Nat.log 2 p + 1) + 5) + 1 := fun ⟨u, ⟨ok, bestU⟩, ⟨bestExp, bestOrd⟩⟩ t => by
    unfold findMaxOrderStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read]
    refine le_trans (Nat.add_le_add_left
      (memoryCost_ite_le (k := e * (3 * (Nat.log 2 p + 1) + 5)) ?_ (Nat.zero_le _)) 1) (by omega)
    rw [memoryCost_bind']
    have hc := memoryCost_cosetOrderProg_le
      (((base, n), (z, p)), ((q, e), ((numCosets, zeroCoset), u))) t
    dsimp only at hc
    exact le_trans (Nat.add_le_add hc
      (memoryCost_ite_le (k := 0) (memoryCost_ite_le (k := 0) (Nat.zero_le _) (Nat.zero_le _))
        (Nat.zero_le _))) (by omega)
  have h := memoryCost_iterate_le_of findMaxOrderStep (e * (3 * (Nat.log 2 p + 1) + 5) + 1)
    (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))) hstep numCosets (0, ((1, 0), (0, 1))) s
  exact le_trans h (by rw [Nat.mul_comm])

theorem validHistory_findMaxOrderCosetProg {w : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))} {s : Memory.State}
    (hs : AbelianMemReady w d.1.1.1 d.1.1.2 s)
    (hq : d.2.1.1 ≤ d.1.1.2) (hnc : d.2.2.1 ≤ d.1.1.2) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (findMaxOrderCosetProg d)) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, ⟨numCosets, zeroCoset⟩⟩⟩
  dsimp only at hs hq hnc
  unfold findMaxOrderCosetProg; dsimp only
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_inv (Inv := AbelianMemReady w base n) _ _ (fun st t ht => ?_) _ _ hs
  unfold findMaxOrderStep; dsimp only
  refine validHistory_read_bind (by have := ht.2.2; grind) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step (validHistory_cosetOrderProg ht hq hnc) ?_
  exact validHistory_ite (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun _ => validHistory_pure _ _ _)) (fun _ => validHistory_pure _ _ _)

/-! ### 5. Generator Lifting (`liftGeneratorProg`) -/

/-- Single iteration step of `liftGeneratorProg`: adjusts `curX` along local generator `j`. -/
@[expose] def liftGenStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ((ℕ × ℕ) × ℕ))) → Memory.Prog (ℕ × ((ℕ × ℕ) × ℕ))
  | (((((base, n), (z, q)), bestOrd), (j, ((ok, curX), remRk)))) => do
    let _ ← Memory.read 0
    if ok = 1 then
      let dj ← Memory.read (localDBase base n + j)
      let gj ← Memory.read (localGBase base n + j)
      if 1 ≤ dj ∧ dj ≤ q ∧ gj < n ∧ 1 ≤ bestOrd ∧ curX < n then
        let tj := remRk % dj
        let remRk' := remRk / dj
        if tj % bestOrd = 0 then
          let sj := tj / bestOrd
          let coef := (dj - sj) % dj
          let res ← nsmulAProg ((n, z), (gj, coef))
          if res.1 = 1 ∧ res.2 < n then
            let nxtX ← Memory.read (addAddr n curX res.2)
            if nxtX < n then pure (j + 1, ((1, nxtX), remRk'))
            else pure (j + 1, ((0, z), 0))
          else pure (j + 1, ((0, z), 0))
        else pure (j + 1, ((0, z), 0))
      else pure (j + 1, ((0, z), 0))
    else pure (j + 1, ((0, z), 0))

/-- Lift coset representative `x` of order `bestOrd` modulo `H_t` to an element `gNew` of exact
order `bestOrd` in `P`. Env: `(((base, n), (z, q)), ((hSize, t), (bestOrd, x)))`.
Returns `(ok, gNew)`. Read-only on memory. -/
@[expose] def liftGeneratorProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog (ℕ × ℕ) := do
  let base := d.1.1.1; let n := d.1.1.2; let z := d.1.2.1; let q := d.1.2.2
  let hSize := d.2.1.1; let t := d.2.1.2; let bestOrd := d.2.2.1; let x := d.2.2.2
  let res1 ← nsmulAProg ((n, z), (x, bestOrd))
  if res1.1 = 1 ∧ res1.2 < n ∧ x < n then
    let wElem := res1.2
    let wInP ← Memory.read (inPBase base n + wElem)
    if wInP = 1 then
      let wIdx ← Memory.read (idxInPBase base n + wElem)
      if wIdx < q then
        let rk ← Memory.read (hRankBase base n + wIdx)
        if rk < hSize then
          let hChk ← Memory.read (elemOfHBase base n + rk)
          if hChk = wElem then
            let st ← iterate liftGenStep (((base, n), (z, q)), bestOrd) t (0, ((1, x), rk))
            if st.2.1.1 = 1 ∧ st.2.1.2 < n then pure (1, st.2.1.2) else pure (0, 0)
          else pure (0, 0)
        else pure (0, 0)
      else pure (0, 0)
    else pure (0, 0)
  else pure (0, 0)

private theorem liftGenStep_realizes :
    Realizes .exact liftGenStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ((ℕ × ℕ) × ℕ)))))
      (WordEncoding.encode (α := ℕ × ((ℕ × ℕ) × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.2.1 < d.1.1.1.2)
      (fun _ _ => 0) := by
  unfold liftGenStep
  realize [nsmulAProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, bestOrd⟩, ⟨j, ⟨ok, curX⟩, remRk⟩⟩
    dsimp only at *
    first
      | omega
      | (exact le_trans (Nat.div_le_self _ _) (le_of_lt (Nat.mod_lt _ (by omega))))
      | (apply h.1.of_le; grind)
      | (apply h.1.of_le; nlinarith [h.2.1, h.2.2])

private theorem liftGenStep_fst (env : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)
    (st : ℕ × ((ℕ × ℕ) × ℕ)) (u : Memory.State) :
    ((Memory.spec 0).clientResult u (liftGenStep (env, st))).1 = st.1 + 1 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, bestOrd⟩
  rcases st with ⟨j, ⟨ok, curX⟩, remRk⟩
  unfold liftGenStep; rw [clientResult_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read]
    set dj := u.mem (localDBase base n + j)
    set gj := u.mem (localGBase base n + j)
    by_cases h2 : 1 ≤ dj ∧ dj ≤ q ∧ gj < n ∧ 1 ≤ bestOrd ∧ curX < n
    · rw [ite_eq_left h2]
      by_cases h3 : remRk % dj % bestOrd = 0
      · rw [ite_eq_left h3, clientResult_bind]
        set res := (Memory.spec 0).clientResult u
          (nsmulAProg ((n, z), (gj, (dj - remRk % dj / bestOrd) % dj)))
        by_cases h4 : res.1 = 1 ∧ res.2 < n
        · rw [ite_eq_left h4, clientResult_bind_read]; split_ifs <;> rfl
        · rw [ite_eq_right h4]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

theorem liftGeneratorProg_realizes :
    Realizes .exact liftGeneratorProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        2 + d.1.1.2 * d.1.1.2 ≤ d.1.1.1 ∧
        d.1.2.2 ≤ d.1.1.2 ∧ d.2.1.1 ≤ d.1.1.2 ∧ d.2.1.2 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold liftGeneratorProg
  realize [nsmulAProg_realizes, liftGenStep_realizes]
  all_goals first
    | (rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, x⟩⟩⟩
       dsimp only at *
       exact h.1.of_le (by grind))
    | (rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, x⟩⟩⟩
       dsimp only at *
       refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ((ℕ × ℕ) × ℕ)) _ => st.1 + rem = t) ?_
         (n := t) (a := (0, ((1, x), _))) (s := _) (Nat.zero_add _)
       intro rem st u hsum
       have hf := liftGenStep_fst (((base, n), (z, q)), bestOrd) st u
       dsimp only at hf hsum ⊢
       exact ⟨⟨h.1, h.2.1, by omega⟩, by omega⟩)

theorem clientState_liftGeneratorProg (d) (s : Memory.State) :
    (Memory.spec 0).clientState s (liftGeneratorProg d) = s := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, x⟩⟩⟩
  unfold liftGeneratorProg; dsimp only
  rw [clientState_bind, clientState_nsmulAProg]
  set res1 := (Memory.spec 0).clientResult s (nsmulAProg ((n, z), (x, bestOrd)))
  by_cases h1 : res1.1 = 1 ∧ res1.2 < n ∧ x < n
  · rw [ite_eq_left h1, clientState_bind_read]
    by_cases h2 : s.mem (inPBase base n + res1.2) = 1
    · rw [ite_eq_left h2, clientState_bind_read]
      set wIdx := s.mem (idxInPBase base n + res1.2)
      by_cases h3 : wIdx < q
      · rw [ite_eq_left h3, clientState_bind_read]
        set rk := s.mem (hRankBase base n + wIdx)
        by_cases h4 : rk < hSize
        · rw [ite_eq_left h4, clientState_bind_read]
          by_cases h5 : s.mem (elemOfHBase base n + rk) = res1.2
          · rw [ite_eq_left h5, clientState_bind]
            have hst : (Memory.spec 0).clientState s
                (iterate liftGenStep (((base, n), (z, q)), bestOrd) t (0, ((1, x), rk))) = s := by
              refine clientState_iterate_eq_of liftGenStep _ (fun st u => ?_) t _ s
              rcases st with ⟨j, ⟨ok, curX⟩, remRk⟩
              unfold liftGenStep; rw [clientState_bind_read]
              by_cases ho : ok = 1
              · rw [ite_eq_left ho, clientState_bind_read, clientState_bind_read]
                set dj := u.mem (localDBase base n + j)
                set gj := u.mem (localGBase base n + j)
                by_cases ha : 1 ≤ dj ∧ dj ≤ q ∧ gj < n ∧ 1 ≤ bestOrd ∧ curX < n
                · rw [ite_eq_left ha]
                  by_cases hb : remRk % dj % bestOrd = 0
                  · rw [ite_eq_left hb, clientState_bind, clientState_nsmulAProg]
                    set res2 := (Memory.spec 0).clientResult u
                      (nsmulAProg ((n, z), (gj, (dj - remRk % dj / bestOrd) % dj)))
                    by_cases hc : res2.1 = 1 ∧ res2.2 < n
                    · rw [ite_eq_left hc, clientState_bind_read]; split_ifs <;> rfl
                    · rw [ite_eq_right hc]; rfl
                  · rw [ite_eq_right hb]; rfl
                · rw [ite_eq_right ha]; rfl
              · rw [ite_eq_right ho]; rfl
            rw [hst]; split_ifs <;> rfl
          · rw [ite_eq_right h5]; rfl
        · rw [ite_eq_right h4]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

theorem memoryCost_liftGeneratorProg_le
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State)
    (hb : d.2.2.1 ≤ d.1.2.2) :
    memoryCost (liftGeneratorProg d) s ≤
      (d.2.1.2 + 1) * (3 * (Nat.log 2 d.1.2.2 + 1) + 4) + 5 := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, x⟩⟩⟩
  dsimp only at hb
  unfold liftGeneratorProg; dsimp only
  have hstep : ∀ st u, memoryCost (liftGenStep ((((base, n), (z, q)), bestOrd), st)) u ≤
      3 * (Nat.log 2 q + 1) + 4 := fun ⟨j, ⟨ok, curX⟩, remRk⟩ u => by
    unfold liftGenStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read]
    refine le_trans (Nat.add_le_add_left
      (memoryCost_ite_le (k := 3 * (Nat.log 2 q + 1) + 3) ?_ (Nat.zero_le _)) 1) (by omega)
    rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    set dj := u.mem (localDBase base n + j)
    set gj := u.mem (localGBase base n + j)
    by_cases hc : 1 ≤ dj ∧ dj ≤ q ∧ gj < n ∧ 1 ≤ bestOrd ∧ curX < n
    · rw [ite_eq_left hc]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left
        (memoryCost_ite_le (k := 3 * (Nat.log 2 q + 1) + 1) ?_ (Nat.zero_le _)) 1) 1) (by omega)
      have hcoef : (dj - remRk % dj / bestOrd) % dj ≤ q :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ (by omega))) hc.2.1
      have hlog : Nat.log 2 ((dj - remRk % dj / bestOrd) % dj) ≤ Nat.log 2 q :=
        Nat.log_mono_right hcoef
      rw [memoryCost_bind']
      have hnm := memoryCost_nsmulAProg_le ((n, z), (gj, (dj - remRk % dj / bestOrd) % dj)) u
      dsimp only at hnm
      refine le_trans (Nat.add_le_add hnm (memoryCost_ite_le (k := 1) ?_ (Nat.zero_le _)))
        (by omega)
      exact memoryCost_read_bind_le (k := 0) fun _ _ =>
        memoryCost_ite_le (k := 0) (Nat.zero_le _) (Nat.zero_le _)
    · rw [ite_eq_right hc, memoryCost_pure]; omega
  have hlog_b : Nat.log 2 bestOrd ≤ Nat.log 2 q := Nat.log_mono_right hb
  rw [memoryCost_bind']
  have hnm1 := memoryCost_nsmulAProg_le ((n, z), (x, bestOrd)) s
  dsimp only at hnm1
  refine le_trans (Nat.add_le_add hnm1
    (memoryCost_ite_le (k := t * (3 * (Nat.log 2 q + 1) + 4) + 4) ?_ (Nat.zero_le _)))
    (by nlinarith)
  refine memoryCost_read_bind_le (k := t * (3 * (Nat.log 2 q + 1) + 4) + 3) fun _ _ =>
    memoryCost_ite_le (k := t * (3 * (Nat.log 2 q + 1) + 4) + 3) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := t * (3 * (Nat.log 2 q + 1) + 4) + 2) fun _ _ =>
    memoryCost_ite_le (k := t * (3 * (Nat.log 2 q + 1) + 4) + 2) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := t * (3 * (Nat.log 2 q + 1) + 4) + 1) fun _ _ =>
    memoryCost_ite_le (k := t * (3 * (Nat.log 2 q + 1) + 4) + 1) ?_ (Nat.zero_le _)
  refine memoryCost_read_bind_le (k := t * (3 * (Nat.log 2 q + 1) + 4)) fun _ _ =>
    memoryCost_ite_le (k := t * (3 * (Nat.log 2 q + 1) + 4)) ?_ (Nat.zero_le _)
  rw [memoryCost_bind']
  refine le_trans (Nat.add_le_add
    (memoryCost_iterate_le_of liftGenStep (3 * (Nat.log 2 q + 1) + 4) _ hstep t _ _)
    (memoryCost_ite_le (k := 0) (Nat.zero_le _) (Nat.zero_le _))) (by nlinarith)

theorem validHistory_liftGeneratorProg {w : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))} {s : Memory.State}
    (hs : AbelianMemReady w d.1.1.1 d.1.1.2 s)
    (hq : d.1.2.2 ≤ d.1.1.2) (hh : d.2.1.1 ≤ d.1.1.2) (ht : d.2.1.2 ≤ d.1.1.2) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (liftGeneratorProg d)) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, q⟩⟩, ⟨⟨hSize, t⟩, ⟨bestOrd, x⟩⟩⟩
  dsimp only at hs hq hh ht
  have hfr := hs.2.2; have h2 := hs.2.1
  unfold liftGeneratorProg; dsimp only
  refine validHistory_bind_step
    (validHistory_nsmulAProg (by grind)) ?_
  rw [clientState_nsmulAProg]
  refine validHistory_ite (fun h1 => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun h2' => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun h3 => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun _ => validHistory_pure _ _ _))
  refine validHistory_iterate_fst (Inv := AbelianMemReady w base n) t 0 ((1, x), _)
    (fun j hj b u hu => ⟨?_, liftGenStep_fst (((base, n), (z, q)), bestOrd) (j, b) u⟩) hs
  rcases b with ⟨⟨ok, curX⟩, remRk⟩
  have hfru := hu.2.2; have h2u := hu.2.1
  unfold liftGenStep; dsimp only
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step
    (validHistory_nsmulAProg (by grind)) ?_
  rw [clientState_nsmulAProg]
  refine validHistory_ite (fun h4 => ?_) (fun _ => validHistory_pure _ _ _)
  exact validHistory_read_bind (by nlinarith)
    (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))

/-! ### Semantic Evaluation Lemmas for Spec Modules -/

/-- Operational result of `findZeroStep`. -/
theorem clientResult_findZeroStep (n x cnt z : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (findZeroStep (n, (x, (cnt, z)))) =
      if s.mem (addAddr n x x) = x then (x + 1, (cnt + 1, x)) else (x + 1, (cnt, z)) := by
  unfold findZeroStep; rw [clientResult_bind_read]; split_ifs <;> rfl

/-- `findZeroStep` leaves memory unchanged. -/
theorem clientState_findZeroStep (n x cnt z : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (findZeroStep (n, (x, (cnt, z)))) = s := by
  unfold findZeroStep; rw [clientState_bind_read]; split_ifs <;> rfl

/-- Operational result of `findZeroProg` for `0 < n`. -/
theorem clientResult_findZeroProg_pos {n : ℕ} (hn : 0 < n) (s : Memory.State) :
    (Memory.spec 0).clientResult s (findZeroProg n) =
      let st := (Memory.spec 0).clientResult s (iterate findZeroStep n n (0, (0, 0)))
      if st.2.1 = 1 then (1, st.2.2) else (0, 0) := by
  dsimp only; unfold findZeroProg; rw [ite_eq_left hn, clientResult_bind]
  split_ifs <;> rw [clientResult_pure]

/-- Operational cost bound for `divPrimePowerStep`. -/
theorem memoryCost_divPrimePowerStep_le (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (divPrimePowerStep d) s ≤ 1 := by
  rcases d with ⟨⟨origRem, p⟩, ⟨⟨q, e⟩, ⟨rem, cont⟩⟩⟩
  unfold divPrimePowerStep
  rw [memoryCost_bind', memoryCost_read, clientState_read]
  exact le_trans (Nat.add_le_add_left
    (memoryCost_ite_le (k := 0) (memoryCost_ite_le (k := 0) (by simp) (by simp)) (by simp)) 1)
    (by omega)

/-- Operational result of `divPrimePowerStep` when its guard holds. -/
theorem clientResult_divPrimePowerStep_of_ok {origRem p q e r cont : ℕ}
    (hc : 2 ≤ p ∧ 0 < r ∧ r % p = 0 ∧ q ≤ origRem / p ∧ e < origRem) (s : Memory.State) :
    (Memory.spec 0).clientResult s (divPrimePowerStep ((origRem, p), ((q, e), (r, cont)))) =
      if (r / p) % p = 0 ∧ 0 < r / p then ((q * p, e + 1), (r / p, 1))
      else ((q * p, e + 1), (r / p, 0)) := by
  unfold divPrimePowerStep; rw [clientResult_bind_read, ite_eq_left hc]; dsimp only
  split_ifs <;> rw [clientResult_pure]

/-- Operational result of `divPrimePowerProg` when `p ∣ rem`. -/
theorem clientResult_divPrimePowerProg_of_dvd {rem p : ℕ}
    (hp : 2 ≤ p) (hrem : 0 < rem) (hdvd : rem % p = 0) (s : Memory.State) :
    (Memory.spec 0).clientResult s (divPrimePowerProg (rem, p)) =
      let st := (Memory.spec 0).clientResult s
        (boundedWhile (fun _ st => st.2.2 ≠ 0) divPrimePowerStep (rem, p)
          (Nat.log 2 rem + 1) ((1, 0), (rem, 1)))
      (st.1.1, (st.1.2, st.2.1)) := by
  unfold divPrimePowerProg; dsimp only
  rw [ite_eq_left ⟨hp, hrem, hdvd⟩, clientResult_bind, clientResult_pure]

/-- Operational transition of `extractSylowStep` on the valid branch. -/
theorem extractSylowStep_of_ok {base n z q m x cnt y : ℕ} {t : Memory.State}
    (hns : (Memory.spec 0).clientResult t (nsmulAProg ((n, z), (x, m))) = (1, y)) (hy : y < n) :
    let p := extractSylowStep ((((base, n), (z, q)), m), (x, (1, cnt)))
    ((Memory.spec 0).clientResult t p, (Memory.spec 0).clientState t p) =
      if t.mem (inPBase base n + y) = 0 then
        if cnt < q then
          ((x + 1, (1, cnt + 1)),
            ⟨Function.update (Function.update (Function.update t.mem (inPBase base n + y) 1)
              (elemOfPBase base n + cnt) y) (idxInPBase base n + y) cnt, t.frontier⟩)
        else ((x + 1, (0, cnt)), t)
      else ((x + 1, (1, cnt)), t) := by
  dsimp only; unfold extractSylowStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind, clientState_bind, clientState_nsmulAProg, hns,
    ite_eq_left ⟨rfl, hy⟩, clientResult_bind_read, clientState_bind_read]
  dsimp only
  split_ifs
  · rw [clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
      clientState_bind_write, clientResult_bind_write, clientState_bind_write,
      clientResult_pure, clientState_pure]
  · rw [clientResult_pure, clientState_pure]
  · rw [clientResult_pure, clientState_pure]

/-- Operational reduction of `extractSylowProg` to `fillRange` followed by `iterate`. -/
theorem extractSylowProg_run (base n z q m : ℕ) (s : Memory.State) :
    let s1 := (Memory.spec 0).clientState s (fillRange ((inPBase base n, 0), n))
    let it := iterate extractSylowStep (((base, n), (z, q)), m) n (0, (1, 0))
    let st := (Memory.spec 0).clientResult s1 it
    let s2 := (Memory.spec 0).clientState s1 it
    (Memory.spec 0).clientResult s (extractSylowProg (((base, n), (z, q)), m)) =
      (if st.2.1 = 1 ∧ st.2.2 = q ∧ z < n then
        if s2.mem (inPBase base n + z) = 1 then 1 else 0
      else 0) ∧
    (Memory.spec 0).clientState s (extractSylowProg (((base, n), (z, q)), m)) = s2 := by
  dsimp only; unfold extractSylowProg; dsimp only
  rw [clientResult_bind, clientState_bind, clientResult_bind, clientState_bind]
  by_cases h1 :
      ((Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (fillRange ((inPBase base n, 0), n)))
        (iterate extractSylowStep (((base, n), (z, q)), m) n (0, (1, 0)))).2.1 = 1 ∧
      ((Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (fillRange ((inPBase base n, 0), n)))
        (iterate extractSylowStep (((base, n), (z, q)), m) n (0, (1, 0)))).2.2 = q ∧ z < n
  · rw [ite_eq_left h1, ite_eq_left h1, clientResult_bind_read, clientState_bind_read]
    split_ifs <;> exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
  · rw [ite_eq_right h1, ite_eq_right h1]
    exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Per-step cost bound for `cosetOrderStep`. -/
theorem memoryCost_cosetOrderStep_le {base n z p q e numCosets zeroCoset ok cur a ord cont : ℕ}
    (s : Memory.State) :
    memoryCost (cosetOrderStep
      (((((base, n), (z, p)), ((q, e), (numCosets, zeroCoset)))), ((ok, cur), ((a, ord), cont))))
      s ≤ 3 * (Nat.log 2 p + 1) + 5 := by
  unfold cosetOrderStep
  rw [memoryCost_bind', memoryCost_read, clientState_read]
  refine le_trans (Nat.add_le_add_left
    (memoryCost_ite_le (k := 3 * (Nat.log 2 p + 1) + 4) ?_ (by simp [memoryCost_pure])) 1)
    (by omega)
  refine memoryCost_read_bind_le (k := 3 * (Nat.log 2 p + 1) + 3) fun r s' =>
    memoryCost_ite_le (k := 3 * (Nat.log 2 p + 1) + 3) ?_ (by simp [memoryCost_pure])
  rw [memoryCost_bind', clientState_nsmulAProg]
  refine le_trans (Nat.add_le_add (memoryCost_nsmulAProg_le ((n, z), (r, p)) s')
    (memoryCost_ite_le (k := 3) ?_ (by simp [memoryCost_pure]))) (by dsimp only; omega)
  refine memoryCost_read_bind_le (k := 2) fun _ _ =>
    memoryCost_ite_le (k := 2) ?_ (by simp [memoryCost_pure])
  refine memoryCost_read_bind_le (k := 1) fun _ _ =>
    memoryCost_ite_le (k := 1) ?_ (by simp [memoryCost_pure])
  refine memoryCost_read_bind_le (k := 0) fun _ _ =>
    memoryCost_ite_le (k := 0) ?_ (by simp [memoryCost_pure])
  exact memoryCost_ite_le (k := 0) (by simp)
    (memoryCost_ite_le (k := 0) (by simp) (by simp))

/-- `cosetOrderStep` leaves memory unchanged. -/
theorem clientState_cosetOrderStep (d) (s : Memory.State) :
    (Memory.spec 0).clientState s (cosetOrderStep d) = s :=
  cosetOrderStep_preserves d s

/-- Operational result of `cosetOrderStep` on the valid branch. -/
theorem clientResult_cosetOrderStep_of_ok
    {base n z p q e numCosets zeroCoset cur a ord cont r y idx nxt : ℕ} {s : Memory.State}
    (hc1 : 1 = 1 ∧ a < e ∧ cur < numCosets ∧ 2 ≤ p ∧ ord ≤ q / p)
    (hr : s.mem (repBase base n + cur) = r) (hr_lt : r < n)
    (hns : (Memory.spec 0).clientResult s (nsmulAProg ((n, z), (r, p))) = (1, y)) (hy_lt : y < n)
    (hinP : s.mem (inPBase base n + y) = 1)
    (hidx : s.mem (idxInPBase base n + y) = idx) (hidx_lt : idx < q)
    (hnxt : s.mem (cosetIDBase base n + idx) = nxt) (hnxt_lt : nxt < numCosets) :
    (Memory.spec 0).clientResult s (cosetOrderStep
      (((((base, n), (z, p)), ((q, e), (numCosets, zeroCoset)))), ((1, cur), ((a, ord), cont)))) =
      if nxt = zeroCoset then ((1, nxt), ((a + 1, ord * p), 0))
      else if a + 1 < e then ((1, nxt), ((a + 1, ord * p), 1))
      else ((0, zeroCoset), ((a + 1, ord * p), 0)) := by
  unfold cosetOrderStep
  rw [clientResult_bind_read, ite_eq_left hc1, clientResult_bind_read, hr, ite_eq_left hr_lt,
    clientResult_bind, clientState_nsmulAProg, hns, ite_eq_left ⟨rfl, hy_lt⟩,
    clientResult_bind_read, hinP, ite_eq_left rfl, clientResult_bind_read, hidx,
    ite_eq_left hidx_lt, clientResult_bind_read, hnxt, ite_eq_left hnxt_lt]
  dsimp only
  split_ifs <;> rw [clientResult_pure]

/-- Operational result of `cosetOrderProg` when `u = zeroCoset`. -/
theorem clientResult_cosetOrderProg_eq (base n z p q e numCosets zeroCoset : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s
      (cosetOrderProg (((base, n), (z, p)), ((q, e), ((numCosets, zeroCoset), zeroCoset)))) =
      ((1, 0), 1) := by
  unfold cosetOrderProg; dsimp only; rw [ite_eq_left rfl, clientResult_pure]

/-- Operational result of `cosetOrderProg` when `u ≠ zeroCoset`. -/
theorem clientResult_cosetOrderProg_ne {base n z p q e numCosets zeroCoset u : ℕ}
    (hne : u ≠ zeroCoset) (s : Memory.State) :
    (Memory.spec 0).clientResult s
      (cosetOrderProg (((base, n), (z, p)), ((q, e), ((numCosets, zeroCoset), u)))) =
      let st := (Memory.spec 0).clientResult s (boundedWhile (fun _ st => st.2.2 ≠ 0)
        cosetOrderStep (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))) e
        ((1, u), ((0, 1), 1)))
      ((st.1.1, st.2.1.1), st.2.1.2) := by
  unfold cosetOrderProg; dsimp only
  rw [ite_eq_right hne, clientResult_bind, clientResult_pure]

/-- Operational result of `findMaxOrderCosetProg`. -/
theorem clientResult_findMaxOrderCosetProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (findMaxOrderCosetProg d) =
      ((Memory.spec 0).clientResult s
        (iterate findMaxOrderStep d d.2.2.1 (0, ((1, 0), (0, 1))))).2 := by
  unfold findMaxOrderCosetProg; rw [clientResult_bind, clientResult_pure]

/-- Operational transition of `findMaxOrderStep` on the valid branch. -/
theorem findMaxOrderStep_of_ok {base n z p q e numCosets zeroCoset u bestU bestExp bestOrd : ℕ}
    {s : Memory.State}
    (hok : ((Memory.spec 0).clientResult s
      (cosetOrderProg (((base, n), (z, p)), ((q, e), ((numCosets, zeroCoset), u))))).1.1 = 1) :
    let resU := (Memory.spec 0).clientResult s
      (cosetOrderProg (((base, n), (z, p)), ((q, e), ((numCosets, zeroCoset), u))))
    let prog := findMaxOrderStep
      ((((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))),
        (u, ((1, bestU), (bestExp, bestOrd))))
    (Memory.spec 0).clientResult s prog =
      (if bestExp < resU.1.2 then (u + 1, ((1, u), (resU.1.2, resU.2)))
       else (u + 1, ((1, bestU), (bestExp, bestOrd)))) ∧
    (Memory.spec 0).clientState s prog = s := by
  dsimp only; unfold findMaxOrderStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind, clientState_bind, clientState_cosetOrderProg, ite_eq_left hok]
  split_ifs <;> exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `liftGenStep` on the valid branch. -/
theorem liftGenStep_of_ok {base n z q bestOrd j curX remRk dj gj y nxtX : ℕ} {s : Memory.State}
    (hdj : s.mem (localDBase base n + j) = dj) (hgj : s.mem (localGBase base n + j) = gj)
    (hc2 : 1 ≤ dj ∧ dj ≤ q ∧ gj < n ∧ 1 ≤ bestOrd ∧ curX < n)
    (hdiv0 : remRk % dj % bestOrd = 0)
    (hns : (Memory.spec 0).clientResult s
      (nsmulAProg ((n, z), (gj, (dj - remRk % dj / bestOrd) % dj))) = (1, y))
    (hy : y < n) (hadd : s.mem (addAddr n curX y) = nxtX) (hnxt : nxtX < n) :
    let prog := liftGenStep ((((base, n), (z, q)), bestOrd), (j, ((1, curX), remRk)))
    (Memory.spec 0).clientResult s prog = (j + 1, ((1, nxtX), remRk / dj)) ∧
    (Memory.spec 0).clientState s prog = s := by
  dsimp only; unfold liftGenStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, hdj,
    clientResult_bind_read, clientState_bind_read, hgj,
    ite_eq_left hc2, ite_eq_left hdiv0,
    clientResult_bind, clientState_bind, clientState_nsmulAProg, hns,
    ite_eq_left ⟨rfl, hy⟩, clientResult_bind_read, clientState_bind_read,
    hadd, ite_eq_left hnxt, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational result of `liftGeneratorProg` on the valid branch. -/
theorem clientResult_liftGeneratorProg_of_ok {base n z q hSize t bestOrd x w wIdx rk : ℕ}
    {s : Memory.State}
    (hns : (Memory.spec 0).clientResult s (nsmulAProg ((n, z), (x, bestOrd))) = (1, w))
    (hw : w < n) (hx : x < n) (hinP : s.mem (inPBase base n + w) = 1)
    (hidx : s.mem (idxInPBase base n + w) = wIdx) (hidx_lt : wIdx < q)
    (hrk : s.mem (hRankBase base n + wIdx) = rk) (hrk_lt : rk < hSize)
    (hchk : s.mem (elemOfHBase base n + rk) = w) :
    (Memory.spec 0).clientResult s
      (liftGeneratorProg (((base, n), (z, q)), ((hSize, t), (bestOrd, x)))) =
      let st := (Memory.spec 0).clientResult s
        (iterate liftGenStep (((base, n), (z, q)), bestOrd) t (0, ((1, x), rk)))
      if st.2.1.1 = 1 ∧ st.2.1.2 < n then (1, st.2.1.2) else (0, 0) := by
  unfold liftGeneratorProg; dsimp only
  rw [clientResult_bind, clientState_nsmulAProg, hns, ite_eq_left ⟨rfl, hw, hx⟩,
    clientResult_bind_read, hinP, ite_eq_left rfl, clientResult_bind_read, hidx,
    ite_eq_left hidx_lt, clientResult_bind_read, hrk, ite_eq_left hrk_lt,
    clientResult_bind_read, hchk, ite_eq_left rfl, clientResult_bind]
  split_ifs <;> rw [clientResult_pure]

end Papers.arxiv_2608_07272
