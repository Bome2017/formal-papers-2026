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

public import Papers.arxiv_2608_07272.OdometerProg
import Papers.arxiv_2608_07272.AbelianMath
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Ring Verification: Generator Subroutines (Algorithms 2 & 3)

This module implements and certifies the generator-level Word-RAM subroutines of Algorithm 2
(`alg:bilinear`, `main.tex:521-548`) and Algorithm 3 (`alg:main`, `main.tex:627-641`) of
Youlong Ding, *"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`):
structure-constant order checking (`computeStructConstsProg`), generator-row reconstruction
(`buildPhiRowsProg`), and `O(k³)` generator-triple associativity checking (`checkGenAssocProg`).

## Main definitions

* `Papers.arxiv_2608_07272.computeStructConstsProg`: computes `c_{i,j} = M(g_i, g_j)` and checks
  `d_i · c_{i,j} = 0` and `d_j · c_{i,j} = 0` for all `i, j < k` in `O(k² log n) ≤ O(n)` ops.
* `Papers.arxiv_2608_07272.buildPhiRowsProg`: builds `φ_i[ry] = M̃(g_i, τ(ry))` for `i < k` via
  `buildOdometerTableProg` in `O(k n) ≤ O(n²)` ops.
* `Papers.arxiv_2608_07272.checkGenAssocProg`: `O(k³) ≤ O(n)` generator-triple associativity
  check of Algorithm 3 (`alg:main`, lines 4–6).

## Main results

* `Papers.arxiv_2608_07272.computeStructConstsProg_realizes`,
  `Papers.arxiv_2608_07272.buildPhiRowsProg_realizes`,
  `Papers.arxiv_2608_07272.checkGenAssocProg_realizes`: Word-RAM realization certificates.
* `Papers.arxiv_2608_07272.memoryCost_computeStructConstsProg_le`,
  `Papers.arxiv_2608_07272.memoryCost_buildPhiRowsProg_le`,
  `Papers.arxiv_2608_07272.memoryCost_checkGenAssocProg_le`: `O(n)` and `O(n²)` memory-cost
  bounds.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 1. Structure Constants & Order Conditions (`computeStructConstsProg`) -/

/-- Helper establishing `iterationSafe` for a `(counter, flag)` loop whose step increments the
counter by `1`. -/
private theorem iterationSafe_step_fst {Env : Type}
    (step : Env × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ))
    (P : ℕ → Env × (ℕ × ℕ) → Memory.State → Prop) (w : ℕ) (env : Env) (k : ℕ)
    (s : Memory.State)
    (hstep : ∀ i ok u, i < k → P w (env, (i, ok)) u ∧
      ((Memory.spec 0).clientResult u (step (env, (i, ok)))).1 = i + 1) :
    iterationSafe step P w env k (0, 1) s :=
  iterationSafe_of_stepInv step P w env (fun rem st _ => st.1 + rem = k)
    (fun rem ⟨i, ok⟩ u hsum => by
      have ⟨hp, hfst⟩ := hstep i ok u (by omega)
      exact ⟨hp, by dsimp only at hsum ⊢; rw [hfst]; omega⟩)
    (n := k) (a := (0, 1)) (s := s) (Nat.zero_add k)

/-- Inner loop step of `computeStructConstsProg`: stores `cArr[i * n + j] := M(g_i, g_j)` and
checks `d_i · c_{i,j} = z` and `d_j · c_{i,j} = z`. -/
@[expose] def computeStructConstsInner :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((base, n), (_k, z)), i), (j, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let gi ← Memory.read (outGBase base n + i)
      let gj ← Memory.read (outGBase base n + j)
      let di ← Memory.read (outDBase base n + i)
      let dj ← Memory.read (outDBase base n + j)
      if gi < n ∧ gj < n ∧ di ≤ n ∧ dj ≤ n then do
        let cij ← Memory.read (mulAddr n gi gj)
        if cij < n then do
          Memory.write (cArrBase base n + i * n + j) cij
          let r1 ← nsmulAProg ((n, z), (cij, di))
          if r1.1 = 1 ∧ r1.2 = z then do
            let r2 ← nsmulAProg ((n, z), (cij, dj))
            if r2.1 = 1 ∧ r2.2 = z then pure (j + 1, 1)
            else pure (j + 1, 0)
          else pure (j + 1, 0)
        else pure (j + 1, 0)
      else pure (j + 1, 0)
    else pure (j + 1, 0)

/-- Outer loop step of `computeStructConstsProg`: runs `computeStructConstsInner` across
`j = 0, …, k - 1`. -/
@[expose] def computeStructConstsOuter :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), (k, z)), (i, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let st ← iterate computeStructConstsInner (((base, n), (k, z)), i) k (0, 1)
      pure (i + 1, st.2)
    else pure (i + 1, 0)

/-- Algorithm 2 lines 1–2 (`main.tex:525-528`): computes `cArr[i * n + j] := M(g_i, g_j)` and
verifies `d_i · c_{i,j} = z` and `d_j · c_{i,j} = z` for all `i, j < k`. -/
@[expose] def computeStructConstsProg : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ℕ
  | ((base, n), (k, z)) => do
    if 1 ≤ n ∧ k ≤ n ∧ z < n then do
      let st ← iterate computeStructConstsOuter ((base, n), (k, z)) k (0, 1)
      pure st.2
    else pure 0

private theorem computeStructConstsInner_realizes :
    Realizes .exact computeStructConstsInner
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + ringScratch d.1.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.1.2 * d.1.1.1.2)) ∧
        d.1.1.2.1 ≤ d.1.1.1.2 ∧ d.1.2 < d.1.1.2.1 ∧ d.2.1 < d.1.1.2.1)
      (fun _ _ => 0) := by
  unfold computeStructConstsInner
  realize [nsmulAProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨k, z⟩⟩, i⟩, ⟨j, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | exact h.1.of_le (by nlinarith)

private theorem computeStructConstsOuter_realizes :
    Realizes .exact computeStructConstsOuter
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + ringScratch d.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.2 * d.1.1.2)) ∧
        d.1.2.1 ≤ d.1.1.2 ∧ d.2.1 < d.1.2.1)
      (fun _ _ => 0) := by
  unfold computeStructConstsOuter
  realize [computeStructConstsInner_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨k, z⟩⟩, ⟨i, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = k) ?_ (n := k) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨j, ok'⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by omega⟩, ?_⟩
       unfold computeStructConstsInner; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok' = 1
       · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read,
           clientResult_bind_read, clientResult_bind_read]
         by_cases h2 : t.mem (outGBase base n + i) < n ∧ t.mem (outGBase base n + j) < n ∧
             t.mem (outDBase base n + i) ≤ n ∧ t.mem (outDBase base n + j) ≤ n
         · rw [ite_eq_left h2, clientResult_bind_read]
           by_cases h3 : t.mem (mulAddr n (t.mem (outGBase base n + i))
               (t.mem (outGBase base n + j))) < n
           · rw [ite_eq_left h3, clientResult_bind_write, clientResult_bind]
             split_ifs
             · rw [clientResult_bind]
               split_ifs <;> (rw [clientResult_pure]; dsimp only; omega)
             · rw [clientResult_pure]; dsimp only; omega
           · rw [ite_eq_right h3, clientResult_pure]; dsimp only; omega
         · rw [ite_eq_right h2, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem computeStructConstsProg_realizes :
    Realizes .exact computeStructConstsProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1 + ringScratch d.1.2) ∧ Fits w (2 + 2 * (d.1.2 * d.1.2)))
      (fun _ _ => 0) := by
  unfold computeStructConstsProg
  realize [computeStructConstsOuter_realizes]
  all_goals
    rcases d with ⟨⟨base, n⟩, ⟨k, z⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_step_fst _ _ w _ k _
         fun i ok t hi => ⟨⟨h.1, h.2, by dsimp only; omega, hi⟩, ?_⟩
       dsimp only; unfold computeStructConstsOuter; dsimp only; rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1, clientResult_bind, clientResult_pure]
       · rw [ite_eq_right h1, clientResult_pure])

theorem preservesAt_computeStructConstsProg {a base n k z : ℕ}
    (ha : a < cArrBase base n ∨ phiArrBase base n ≤ a) :
    PreservesAt a (computeStructConstsProg ((base, n), (k, z))) := by
  unfold computeStructConstsProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n ∧ z < n
  · rw [ite_eq_left hc]
    refine preservesAt_bind ?_ (fun _ _ => rfl)
    refine preservesAt_iterate_fst 1 fun i hi ok => ⟨fun t => ?_, fun t => ?_⟩
    · unfold computeStructConstsOuter; dsimp only
      rw [clientState_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientState_bind, clientState_pure]
        refine (preservesAt_iterate_fst 1 fun j hj ok' => ⟨fun u => ?_, fun u => ?_⟩) t
        · unfold computeStructConstsInner; dsimp only
          rw [clientState_bind_read]
          by_cases h1 : ok' = 1
          · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read,
              clientState_bind_read, clientState_bind_read]
            by_cases h2 : u.mem (outGBase base n + i) < n ∧ u.mem (outGBase base n + j) < n ∧
                u.mem (outDBase base n + i) ≤ n ∧ u.mem (outDBase base n + j) ≤ n
            · rw [ite_eq_left h2, clientState_bind_read]
              by_cases h3 : u.mem (mulAddr n (u.mem (outGBase base n + i))
                  (u.mem (outGBase base n + j))) < n
              · rw [ite_eq_left h3, clientState_bind_write, clientState_bind,
                  clientState_nsmulAProg]
                have hne : a ≠ cArrBase base n + i * n + j := by
                  have hi1 : i + 1 ≤ n := by omega
                  have hj1 : j < n := by omega
                  have hmul : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi1
                  have hmul' : i * n + n ≤ n * n := by
                    linarith [hmul, show (i + 1) * n = i * n + n by ring]
                  grind
                split_ifs
                · rw [clientState_bind, clientState_nsmulAProg]
                  split_ifs <;> (rw [clientState_pure]; exact Function.update_of_ne hne _ _)
                · rw [clientState_pure]; exact Function.update_of_ne hne _ _
              · rw [ite_eq_right h3, clientState_pure]
            · rw [ite_eq_right h2, clientState_pure]
          · rw [ite_eq_right h1, clientState_pure]
        · unfold computeStructConstsInner; dsimp only
          rw [clientResult_bind_read]
          by_cases h1 : ok' = 1
          · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_read, clientResult_bind_read]
            by_cases h2 : u.mem (outGBase base n + i) < n ∧ u.mem (outGBase base n + j) < n ∧
                u.mem (outDBase base n + i) ≤ n ∧ u.mem (outDBase base n + j) ≤ n
            · rw [ite_eq_left h2, clientResult_bind_read]
              by_cases h3 : u.mem (mulAddr n (u.mem (outGBase base n + i))
                  (u.mem (outGBase base n + j))) < n
              · rw [ite_eq_left h3, clientResult_bind_write, clientResult_bind]
                split_ifs
                · rw [clientResult_bind]; split_ifs <;> rw [clientResult_pure]
                · rw [clientResult_pure]
              · rw [ite_eq_right h3, clientResult_pure]
            · rw [ite_eq_right h2, clientResult_pure]
          · rw [ite_eq_right h1, clientResult_pure]
      · rw [ite_eq_right hok, clientState_pure]
    · unfold computeStructConstsOuter; dsimp only
      rw [clientResult_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientResult_bind, clientResult_pure]
      · rw [ite_eq_right hok, clientResult_pure]
  · rw [ite_eq_right hc]; exact fun _ => rfl

theorem validHistory_computeStructConstsProg {w base n k z : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (computeStructConstsProg ((base, n), (k, z)))) := by
  unfold computeStructConstsProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) computeStructConstsOuter ((base, n), (k, z))
    (fun rem (st : ℕ × ℕ) u => RingMemReady w base n u ∧ st.1 + rem = k) ?_ k (0, 1) s
    ⟨hs, Nat.zero_add _⟩
  rintro rem ⟨i, ok⟩ u ⟨hu, hsum⟩
  dsimp only at hsum
  have hin : ∀ (v : Memory.State), RingMemReady w base n v →
      (Memory.spec w).ValidHistory v
        ((Memory.spec w).clientHistory v
          (iterate computeStructConstsInner (((base, n), (k, z)), i) k (0, 1))) := by
    intro v hv0
    refine validHistory_iterate_stateInv (w := w) computeStructConstsInner
      (((base, n), (k, z)), i)
      (fun rem' (st : ℕ × ℕ) t => RingMemReady w base n t ∧ st.1 + rem' = k) ?_ k (0, 1) v
      ⟨hv0, Nat.zero_add _⟩
    rintro rem' ⟨j, ok'⟩ t ⟨ht, hsum'⟩
    dsimp only at hsum'
    have hfr := ht.2.2; have hbase := ht.2.1
    unfold computeStructConstsInner; dsimp only
    refine ⟨?_, ?_⟩
    · refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind
        (by grind) ?_
      refine validHistory_read_bind
        (by grind) ?_
      refine validHistory_read_bind
        (by grind) ?_
      refine validHistory_read_bind
        (by grind) ?_
      refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind
        (by nlinarith [h2.1, h2.2.1]) ?_
      refine validHistory_ite (fun h3 => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_write_bind
        (by nlinarith)
        (ht.1.mem_fits _) ?_
      refine validHistory_bind_step
        (validHistory_nsmulAProg (by grind)) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_bind_step
        (validHistory_nsmulAProg
          (by rw [clientState_nsmulAProg]; grind)) ?_
      exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
    · rw [clientResult_bind_read, clientState_bind_read]
      by_cases h1 : ok' = 1
      · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read]
        by_cases h2 : t.mem (outGBase base n + i) < n ∧ t.mem (outGBase base n + j) < n ∧
            t.mem (outDBase base n + i) ≤ n ∧ t.mem (outDBase base n + j) ≤ n
        · rw [ite_eq_left h2, clientResult_bind_read, clientState_bind_read]
          by_cases h3 : t.mem (mulAddr n (t.mem (outGBase base n + i))
              (t.mem (outGBase base n + j))) < n
          · rw [ite_eq_left h3, clientResult_bind_write, clientState_bind_write,
              clientResult_bind, clientState_bind, clientState_nsmulAProg]
            have ht' := ringMemReady_write ht (cArrBase base n + i * n + j)
              (t.mem (mulAddr n (t.mem (outGBase base n + i)) (t.mem (outGBase base n + j))))
              (ht.1.mem_fits _)
            split_ifs
            · rw [clientResult_bind, clientState_bind, clientState_nsmulAProg]
              split_ifs <;>
                (rw [clientResult_pure, clientState_pure]; exact ⟨ht', by dsimp only; omega⟩)
            · rw [clientResult_pure, clientState_pure]; exact ⟨ht', by dsimp only; omega⟩
          · rw [ite_eq_right h3, clientResult_pure, clientState_pure]
            exact ⟨ht, by dsimp only; omega⟩
        · rw [ite_eq_right h2, clientResult_pure, clientState_pure]
          exact ⟨ht, by dsimp only; omega⟩
      · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
        exact ⟨ht, by dsimp only; omega⟩
  unfold computeStructConstsOuter; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind
      (by have := hu.2.2; grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_bind_step (hin u hu) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases hok : ok = 1
    · rw [ite_eq_left hok, clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
      exact ⟨MonotoneMemInv.pres hu (hin u hu), by dsimp only; omega⟩
    · rw [ite_eq_right hok, clientResult_pure, clientState_pure]
      exact ⟨hu, by dsimp only; omega⟩

theorem memoryCost_computeStructConstsProg_le {base n k z : ℕ}
    (hk_log : k ≤ Nat.log 2 n) (s : Memory.State) :
    memoryCost (computeStructConstsProg ((base, n), (k, z))) s ≤ 130 * (n + 1) := by
  unfold computeStructConstsProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n ∧ z < n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hinner_c : ∀ i a t, memoryCost (computeStructConstsInner
        ((((base, n), (k, z)), i), a)) t ≤ 6 * (Nat.log 2 n + 1) + 7 := fun i ⟨j, ok'⟩ t => by
      unfold computeStructConstsInner; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok' = 1
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        by_cases h2 : t.mem (outGBase base n + i) < n ∧ t.mem (outGBase base n + j) < n ∧
            t.mem (outDBase base n + i) ≤ n ∧ t.mem (outDBase base n + j) ≤ n
        · rw [ite_eq_left h2, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read]
          by_cases h3 : t.mem (mulAddr n (t.mem (outGBase base n + i))
              (t.mem (outGBase base n + j))) < n
          · rw [ite_eq_left h3, memoryCost_bind', memoryCost_write, memoryCost_bind']
            let cijVal := t.mem (mulAddr n (t.mem (outGBase base n + i))
              (t.mem (outGBase base n + j)))
            have hm1 := memoryCost_nsmulAProg_le
              ((n, z), (cijVal, t.mem (outDBase base n + i)))
              ((Memory.spec 0).clientState t (Memory.write (cArrBase base n + i * n + j) cijVal))
            have hlog1 : Nat.log 2 (t.mem (outDBase base n + i)) ≤ Nat.log 2 n :=
              Nat.log_mono_right h2.2.2.1
            have hlog2 : Nat.log 2 (t.mem (outDBase base n + j)) ≤ Nat.log 2 n :=
              Nat.log_mono_right h2.2.2.2
            dsimp only [cijVal] at hm1
            split_ifs
            · rw [memoryCost_bind']
              have hm2 := memoryCost_nsmulAProg_le
                ((n, z), (cijVal, t.mem (outDBase base n + j)))
                ((Memory.spec 0).clientState
                  ((Memory.spec 0).clientState t
                    (Memory.write (cArrBase base n + i * n + j) cijVal))
                  (nsmulAProg ((n, z), (cijVal, t.mem (outDBase base n + i)))))
              dsimp only [cijVal] at hm2
              split_ifs <;> (rw [memoryCost_pure]; omega)
            · rw [memoryCost_pure]; omega
          · rw [ite_eq_right h3, memoryCost_pure]; omega
        · rw [ite_eq_right h2, memoryCost_pure]; omega
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have houter_c : ∀ a t, memoryCost (computeStructConstsOuter (((base, n), (k, z)), a)) t ≤
        k * (6 * (Nat.log 2 n + 1) + 7) + 1 := fun ⟨i, ok⟩ t => by
      unfold computeStructConstsOuter; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have hi := memoryCost_iterate_le_of computeStructConstsInner (6 * (Nat.log 2 n + 1) + 7)
          (((base, n), (k, z)), i) (hinner_c i) k (0, 1) t
        rw [Nat.mul_comm] at hi
        omega
      · rw [ite_eq_right hok, memoryCost_pure]; omega
    have hall := memoryCost_iterate_le_of computeStructConstsOuter
      (k * (6 * (Nat.log 2 n + 1) + 7) + 1) ((base, n), (k, z)) houter_c k (0, 1) s
    rw [Nat.mul_comm] at hall
    have hcube := log_add_one_cube_le hc.1
    have hle1 : k * (k * (6 * (Nat.log 2 n + 1) + 7) + 1) ≤ 14 * (Nat.log 2 n + 1) ^ 3 := by
      have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
      have hk1 : k ≤ Nat.log 2 n + 1 := by omega
      have hsq : k * k ≤ (Nat.log 2 n + 1) * (Nat.log 2 n + 1) := Nat.mul_le_mul hk1 hk1
      nlinarith
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

/-! ### 2. Building Generator Rows `φ_i[ry] = M̃(g_i, τ(ry))` (`buildPhiRowsProg`) -/

/-- Single outer-loop step of `buildPhiRowsProg`: builds row `φ_i` into `phiArr[i * n ..]`. -/
@[expose] def buildPhiRowStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), (k, z)), (i, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let okRow ← buildOdometerTableProg
        (((base, n), (bDigBase base n, cArrBase base n + i * n)),
          (phiArrBase base n + i * n, (k, z)))
      pure (i + 1, okRow)
    else pure (i + 1, 0)

/-- Algorithm 2 lines 3–10 (`main.tex:529-537`): constructs all `k` rows
`phiArr[i * n + ry] = M̃(g_i, τ(ry))` in `O(k n) ≤ O(n²)` ops by invoking
`buildOdometerTableProg` `k` times. -/
@[expose] def buildPhiRowsProg : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ℕ
  | ((base, n), (k, z)) => do
    if 1 ≤ n ∧ k ≤ n ∧ z < n then do
      let st ← iterate buildPhiRowStep ((base, n), (k, z)) k (0, 1)
      pure st.2
    else pure 0

private theorem buildPhiRowStep_realizes :
    Realizes .exact buildPhiRowStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + ringScratch d.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.2 * d.1.1.2)) ∧
        d.1.2.1 ≤ d.1.1.2 ∧ d.2.1 < d.1.2.1)
      (fun _ _ => 0) := by
  unfold buildPhiRowStep
  realize [buildOdometerTableProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨k, z⟩⟩, ⟨i, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | exact h.1.of_le (by nlinarith)

theorem buildPhiRowsProg_realizes :
    Realizes .exact buildPhiRowsProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1 + ringScratch d.1.2) ∧ Fits w (2 + 2 * (d.1.2 * d.1.2)))
      (fun _ _ => 0) := by
  unfold buildPhiRowsProg
  realize [buildPhiRowStep_realizes]
  all_goals
    rcases d with ⟨⟨base, n⟩, ⟨k, z⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_step_fst _ _ w _ k _
         fun i ok t hi => ⟨⟨h.1, h.2, by dsimp only; omega, hi⟩, ?_⟩
       dsimp only; unfold buildPhiRowStep; dsimp only; rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1, clientResult_bind, clientResult_pure]
       · rw [ite_eq_right h1, clientResult_pure])

theorem preservesAt_buildPhiRowsProg {a base n k z : ℕ}
    (ha1 : a < bDigBase base n ∨ zDigBase base n ≤ a)
    (ha2 : a < phiArrBase base n) :
    PreservesAt a (buildPhiRowsProg ((base, n), (k, z))) := by
  unfold buildPhiRowsProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n ∧ z < n
  · rw [ite_eq_left hc]
    refine preservesAt_bind ?_ (fun _ _ => rfl)
    refine preservesAt_iterate_fst 1 fun i hi ok => ⟨fun t => ?_, fun t => ?_⟩
    · unfold buildPhiRowStep; dsimp only
      rw [clientState_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientState_bind, clientState_pure]
        exact preservesAt_buildOdometerTableProg
          (by grind) (Or.inl (by omega)) t
      · rw [ite_eq_right hok, clientState_pure]
    · unfold buildPhiRowStep; dsimp only
      rw [clientResult_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientResult_bind, clientResult_pure]
      · rw [ite_eq_right hok, clientResult_pure]
  · rw [ite_eq_right hc]; exact fun _ => rfl

theorem validHistory_buildPhiRowsProg {w base n k z : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildPhiRowsProg ((base, n), (k, z)))) := by
  unfold buildPhiRowsProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) buildPhiRowStep ((base, n), (k, z))
    (fun rem (st : ℕ × ℕ) u => RingMemReady w base n u ∧ st.1 + rem = k) ?_ k (0, 1) s
    ⟨hs, Nat.zero_add _⟩
  rintro rem ⟨i, ok⟩ u ⟨hu, hsum⟩
  dsimp only at hsum
  have hfr := hu.2.2; have hbase := hu.2.1
  have hbot : (Memory.spec w).ValidHistory u ((Memory.spec w).clientHistory u
      (buildOdometerTableProg (((base, n), (bDigBase base n, cArrBase base n + i * n)),
        (phiArrBase base n + i * n, (k, z))))) :=
    validHistory_buildOdometerTableProg hu.1
      (by grind)
      (by grind)
      (by nlinarith)
      (by nlinarith)
      (by grind)
  unfold buildPhiRowStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_bind_step hbot (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases hok : ok = 1
    · rw [ite_eq_left hok, clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
      exact ⟨MonotoneMemInv.pres hu hbot, by dsimp only; omega⟩
    · rw [ite_eq_right hok, clientResult_pure, clientState_pure]
      exact ⟨hu, by dsimp only; omega⟩

theorem memoryCost_buildPhiRowsProg_le {base n k z : ℕ} {d : Fin k → ℕ}
    {s : Memory.State} (hord : OrdersAndStridesLoaded base n d s) :
    memoryCost (buildPhiRowsProg ((base, n), (k, z))) s ≤ 17 * (n * n) + 5 * n := by
  unfold buildPhiRowsProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n ∧ z < n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hiter := memoryCost_iterate_sum buildPhiRowStep ((base, n), (k, z))
      (fun _ _ u => OrdersAndStridesLoaded base n d u) (fun _ => 16 * n + 5) k
      (fun i ok u hi huord => by
        unfold buildPhiRowStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          clientResult_bind_read, clientState_bind_read]
        by_cases hok : ok = 1
        · rw [ite_eq_left hok, memoryCost_bind', memoryCost_pure, Nat.add_zero,
            clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
          have hcb := memoryCost_buildOdometerTableProg_le
            (digBase := bDigBase base n) (elemBase := cArrBase base n + i * n)
            (dstBase := phiArrBase base n + i * n) (z := z)
            (Or.inl (by grind))
            (Or.inr (by grind))
            (Or.inr (by grind))
            (Or.inr (by grind))
            (Or.inl (by grind)) huord
          refine ⟨by omega, rfl, ordersAndStridesLoaded_of_preserves huord fun x _ hx2 =>
            preservesAt_buildOdometerTableProg
              (Or.inl (by grind))
              (Or.inl (by grind)) u⟩
        · rw [ite_eq_right hok, memoryCost_pure, clientResult_pure, clientState_pure]
          exact ⟨by omega, rfl, huord⟩)
      k 0 1 s (by omega) hord
    have hsum : ∑ t ∈ Finset.range k, (16 * n + 5) = k * (16 * n + 5) := by
      simp [Finset.sum_const, smul_eq_mul]
    have hle : k * (16 * n + 5) ≤ n * (16 * n + 5) := Nat.mul_le_mul_right _ hc.2.1
    have hmul : n * (16 * n + 5) = 16 * (n * n) + 5 * n := by ring
    have hc1 := hiter.1
    rw [hsum] at hc1
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

/-! ### 3. `O(k³)` Generator-Triple Associativity Check (`checkGenAssocProg`) -/

/-- Innermost loop step of `checkGenAssocProg`: verifies
`M(M(g_i, g_j), g_l) = M(g_i, M(g_j, g_l))`. -/
@[expose] def checkGenAssocL :
    ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((base, n), _k), (i, j)), (l, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let gi ← Memory.read (outGBase base n + i)
      let gj ← Memory.read (outGBase base n + j)
      let gl ← Memory.read (outGBase base n + l)
      if gi < n ∧ gj < n ∧ gl < n then do
        let mij ← Memory.read (mulAddr n gi gj)
        let mjl ← Memory.read (mulAddr n gj gl)
        if mij < n ∧ mjl < n then do
          let lhs ← Memory.read (mulAddr n mij gl)
          let rhs ← Memory.read (mulAddr n gi mjl)
          if lhs = rhs then pure (l + 1, 1)
          else pure (l + 1, 0)
        else pure (l + 1, 0)
      else pure (l + 1, 0)
    else pure (l + 1, 0)

/-- Middle loop step of `checkGenAssocProg`: sweeps `l = 0, …, k - 1` for fixed `(i, j)`. -/
@[expose] def checkGenAssocJ :
    ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((base, n), k), i), (j, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let st ← iterate checkGenAssocL (((base, n), k), (i, j)) k (0, 1)
      pure (j + 1, st.2)
    else pure (j + 1, 0)

/-- Outer loop step of `checkGenAssocProg`: sweeps `j = 0, …, k - 1` for fixed `i`. -/
@[expose] def checkGenAssocI :
    (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), k), (i, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let st ← iterate checkGenAssocJ (((base, n), k), i) k (0, 1)
      pure (i + 1, st.2)
    else pure (i + 1, 0)

/-- Algorithm 3 lines 4–6 (`main.tex:635-638`): checks `M(M(g_i, g_j), g_l) = M(g_i, M(g_j, g_l))`
for all `i, j, l < k` in `O(k³) = O(log³ n) ≤ O(n)` operations. -/
@[expose] def checkGenAssocProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((base, n), k) => do
    if 1 ≤ n ∧ k ≤ n then do
      let st ← iterate checkGenAssocI ((base, n), k) k (0, 1)
      pure st.2
    else pure 0

private theorem checkGenAssocL_realizes :
    Realizes .exact checkGenAssocL
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.1.2 * d.1.1.1.2)) ∧
        d.1.1.2 ≤ d.1.1.1.2 ∧ d.1.2.1 < d.1.1.2 ∧ d.1.2.2 < d.1.1.2 ∧ d.2.1 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold checkGenAssocL
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, k⟩, ⟨i, j⟩⟩, ⟨l, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | exact h.2.1.of_le (by nlinarith)

private theorem checkGenAssocJ_realizes :
    Realizes .exact checkGenAssocJ
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.1.2 * d.1.1.1.2)) ∧
        d.1.1.2 ≤ d.1.1.1.2 ∧ d.1.2 < d.1.1.2 ∧ d.2.1 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold checkGenAssocJ
  realize [checkGenAssocL_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, k⟩, i⟩, ⟨j, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = k) ?_ (n := k) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨l, ok'⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by omega⟩, ?_⟩
       unfold checkGenAssocL; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok' = 1
       · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read,
           clientResult_bind_read]
         by_cases h2 : t.mem (outGBase base n + i) < n ∧ t.mem (outGBase base n + j) < n ∧
             t.mem (outGBase base n + l) < n
         · rw [ite_eq_left h2, clientResult_bind_read, clientResult_bind_read]
           by_cases h3 : t.mem (mulAddr n (t.mem (outGBase base n + i))
               (t.mem (outGBase base n + j))) < n ∧
             t.mem (mulAddr n (t.mem (outGBase base n + j))
               (t.mem (outGBase base n + l))) < n
           · rw [ite_eq_left h3, clientResult_bind_read, clientResult_bind_read]
             split_ifs <;> (rw [clientResult_pure]; dsimp only; omega)
           · rw [ite_eq_right h3, clientResult_pure]; dsimp only; omega
         · rw [ite_eq_right h2, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

private theorem checkGenAssocI_realizes :
    Realizes .exact checkGenAssocI
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.2 * d.1.1.2)) ∧
        d.1.2 ≤ d.1.1.2 ∧ d.2.1 < d.1.2)
      (fun _ _ => 0) := by
  unfold checkGenAssocI
  realize [checkGenAssocJ_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, k⟩, ⟨i, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = k) ?_ (n := k) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨j, ok'⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by omega⟩, ?_⟩
       unfold checkGenAssocJ; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok' = 1
       · rw [ite_eq_left h1, clientResult_bind, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem checkGenAssocProg_realizes :
    Realizes .exact checkGenAssocProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1 + abelianScratch d.1.2) ∧ Fits w (2 + 2 * (d.1.2 * d.1.2)))
      (fun _ _ => 0) := by
  unfold checkGenAssocProg
  realize [checkGenAssocI_realizes]
  all_goals
    rcases d with ⟨⟨base, n⟩, k⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_step_fst _ _ w _ k _
         fun i ok t hi => ⟨⟨h.1, h.2, by dsimp only; omega, hi⟩, ?_⟩
       dsimp only; unfold checkGenAssocI; dsimp only; rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1, clientResult_bind, clientResult_pure]
       · rw [ite_eq_right h1, clientResult_pure])

theorem clientState_checkGenAssocProg (base n k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (checkGenAssocProg ((base, n), k)) = s := by
  have hL : ∀ i j a u,
      (Memory.spec 0).clientState u (checkGenAssocL ((((base, n), k), (i, j)), a)) = u :=
    fun i j ⟨l, ok⟩ u => by
    unfold checkGenAssocL; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read, clientState_bind_read]
      by_cases h2 : u.mem (outGBase base n + i) < n ∧ u.mem (outGBase base n + j) < n ∧
          u.mem (outGBase base n + l) < n
      · rw [ite_eq_left h2, clientState_bind_read, clientState_bind_read]
        by_cases h3 : u.mem (mulAddr n (u.mem (outGBase base n + i))
            (u.mem (outGBase base n + j))) < n ∧
          u.mem (mulAddr n (u.mem (outGBase base n + j))
            (u.mem (outGBase base n + l))) < n
        · rw [ite_eq_left h3, clientState_bind_read, clientState_bind_read]
          split_ifs <;> rw [clientState_pure]
        · rw [ite_eq_right h3, clientState_pure]
      · rw [ite_eq_right h2, clientState_pure]
    · rw [ite_eq_right h1, clientState_pure]
  have hJ : ∀ i a u,
      (Memory.spec 0).clientState u (checkGenAssocJ ((((base, n), k), i), a)) = u :=
    fun i ⟨j, ok⟩ u => by
    unfold checkGenAssocJ; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientState_bind, clientState_pure]
      exact clientState_iterate_eq_of _ _ (hL i j) k (0, 1) u
    · rw [ite_eq_right h1, clientState_pure]
  have hI : ∀ a u, (Memory.spec 0).clientState u (checkGenAssocI (((base, n), k), a)) = u :=
    fun ⟨i, ok⟩ u => by
    unfold checkGenAssocI; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientState_bind, clientState_pure]
      exact clientState_iterate_eq_of _ _ (hJ i) k (0, 1) u
    · rw [ite_eq_right h1, clientState_pure]
  unfold checkGenAssocProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n
  · rw [ite_eq_left hc, clientState_bind, clientState_pure]
    exact clientState_iterate_eq_of _ _ hI k (0, 1) s
  · rw [ite_eq_right hc, clientState_pure]

theorem validHistory_checkGenAssocProg {w base n k : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkGenAssocProg ((base, n), k))) := by
  unfold checkGenAssocProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  have hJ_vh : ∀ i < k, ∀ u, RingMemReady w base n u →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u
          (iterate checkGenAssocJ (((base, n), k), i) k (0, 1))) := by
    intro i hi u hu0
    refine validHistory_iterate_stateInv (w := w) checkGenAssocJ (((base, n), k), i)
      (fun rem (st : ℕ × ℕ) v => RingMemReady w base n v ∧ st.1 + rem = k) ?_ k (0, 1) u
      ⟨hu0, Nat.zero_add _⟩
    rintro rem ⟨j, ok⟩ v ⟨hv, hsum⟩
    dsimp only at hsum
    have hL_vh : (Memory.spec w).ValidHistory v
        ((Memory.spec w).clientHistory v
          (iterate checkGenAssocL (((base, n), k), (i, j)) k (0, 1))) := by
      refine validHistory_iterate_stateInv (w := w) checkGenAssocL (((base, n), k), (i, j))
        (fun rem' (st : ℕ × ℕ) t => RingMemReady w base n t ∧ st.1 + rem' = k) ?_ k (0, 1) v
        ⟨hv, Nat.zero_add _⟩
      rintro rem' ⟨l, ok'⟩ t ⟨ht, hsum'⟩
      dsimp only at hsum'
      have hfrt := ht.2.2; have hbaset := ht.2.1
      unfold checkGenAssocL; dsimp only
      refine ⟨?_, ?_⟩
      · refine validHistory_read_bind (by grind) ?_
        refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
        refine validHistory_read_bind
          (by grind) ?_
        refine validHistory_read_bind
          (by grind) ?_
        refine validHistory_read_bind
          (by grind) ?_
        refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
        refine validHistory_read_bind
          (by nlinarith [h2.1, h2.2.1]) ?_
        refine validHistory_read_bind
          (by nlinarith [h2.2.1, h2.2.2]) ?_
        refine validHistory_ite (fun h3 => ?_) (fun _ => validHistory_pure _ _ _)
        refine validHistory_read_bind
          (by nlinarith [h3.1, h2.2.2]) ?_
        refine validHistory_read_bind
          (by nlinarith [h2.1, h3.2]) ?_
        exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
      · rw [clientResult_bind_read, clientState_bind_read]
        by_cases h1 : ok' = 1
        · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
            clientResult_bind_read, clientState_bind_read,
            clientResult_bind_read, clientState_bind_read]
          by_cases h2 : t.mem (outGBase base n + i) < n ∧ t.mem (outGBase base n + j) < n ∧
              t.mem (outGBase base n + l) < n
          · rw [ite_eq_left h2, clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read]
            by_cases h3 : t.mem (mulAddr n (t.mem (outGBase base n + i))
                (t.mem (outGBase base n + j))) < n ∧
              t.mem (mulAddr n (t.mem (outGBase base n + j))
                (t.mem (outGBase base n + l))) < n
            · rw [ite_eq_left h3, clientResult_bind_read, clientState_bind_read,
                clientResult_bind_read, clientState_bind_read]
              split_ifs <;>
                (rw [clientResult_pure, clientState_pure]; exact ⟨ht, by dsimp only; omega⟩)
            · rw [ite_eq_right h3, clientResult_pure, clientState_pure]
              exact ⟨ht, by dsimp only; omega⟩
          · rw [ite_eq_right h2, clientResult_pure, clientState_pure]
            exact ⟨ht, by dsimp only; omega⟩
        · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
          exact ⟨ht, by dsimp only; omega⟩
    unfold checkGenAssocJ; dsimp only
    refine ⟨?_, ?_⟩
    · refine validHistory_read_bind
        (by have := hv.2.2; grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      exact validHistory_bind_step hL_vh (validHistory_pure _ _ _)
    · rw [clientResult_bind_read, clientState_bind_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, clientResult_bind, clientState_bind,
          clientResult_pure, clientState_pure]
        exact ⟨MonotoneMemInv.pres hv hL_vh, by dsimp only; omega⟩
      · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
        exact ⟨hv, by dsimp only; omega⟩
  refine validHistory_iterate_stateInv (w := w) checkGenAssocI ((base, n), k)
    (fun rem (st : ℕ × ℕ) u => RingMemReady w base n u ∧ st.1 + rem = k) ?_ k (0, 1) s
    ⟨hs, Nat.zero_add _⟩
  rintro rem ⟨i, ok⟩ u ⟨hu, hsum⟩
  dsimp only at hsum
  unfold checkGenAssocI; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind
      (by have := hu.2.2; grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_bind_step (hJ_vh i (by omega) u hu) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
      exact ⟨MonotoneMemInv.pres hu (hJ_vh i (by omega) u hu), by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]
      exact ⟨hu, by dsimp only; omega⟩

theorem memoryCost_checkGenAssocProg_le {base n k : ℕ}
    (hk_log : k ≤ Nat.log 2 n) (s : Memory.State) :
    memoryCost (checkGenAssocProg ((base, n), k)) s ≤ 90 * (n + 1) := by
  unfold checkGenAssocProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hL_c : ∀ i j a u,
        memoryCost (checkGenAssocL ((((base, n), k), (i, j)), a)) u ≤ 8 :=
      fun i j ⟨l, ok⟩ u => by
      unfold checkGenAssocL; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        by_cases h2 : u.mem (outGBase base n + i) < n ∧ u.mem (outGBase base n + j) < n ∧
            u.mem (outGBase base n + l) < n
        · rw [ite_eq_left h2, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read]
          by_cases h3 : u.mem (mulAddr n (u.mem (outGBase base n + i))
              (u.mem (outGBase base n + j))) < n ∧
            u.mem (mulAddr n (u.mem (outGBase base n + j))
              (u.mem (outGBase base n + l))) < n
          · rw [ite_eq_left h3, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read]
            split_ifs <;> rw [memoryCost_pure]
          · rw [ite_eq_right h3, memoryCost_pure]; omega
        · rw [ite_eq_right h2, memoryCost_pure]; omega
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hJ_c : ∀ i a u,
        memoryCost (checkGenAssocJ ((((base, n), k), i), a)) u ≤ 8 * k + 1 :=
      fun i ⟨j, ok⟩ u => by
      unfold checkGenAssocJ; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have hl := memoryCost_iterate_le_of checkGenAssocL 8 (((base, n), k), (i, j))
          (hL_c i j) k (0, 1) u
        omega
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hI_c : ∀ a u, memoryCost (checkGenAssocI (((base, n), k), a)) u ≤
        k * (8 * k + 1) + 1 := fun ⟨i, ok⟩ u => by
      unfold checkGenAssocI; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have hj := memoryCost_iterate_le_of checkGenAssocJ (8 * k + 1) (((base, n), k), i)
          (hJ_c i) k (0, 1) u
        rw [Nat.mul_comm] at hj
        omega
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    have hall := memoryCost_iterate_le_of checkGenAssocI (k * (8 * k + 1) + 1)
      ((base, n), k) hI_c k (0, 1) s
    rw [Nat.mul_comm] at hall
    have hcube := log_add_one_cube_le hc.1
    have hle : k * (k * (8 * k + 1) + 1) ≤ 10 * (Nat.log 2 n + 1) ^ 3 := by
      have hk1 : k ≤ Nat.log 2 n + 1 := by omega
      have hsq : k * k ≤ (Nat.log 2 n + 1) * (Nat.log 2 n + 1) := Nat.mul_le_mul hk1 hk1
      nlinarith
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

/-! ### 4. Semantic Evaluation Lemmas for Spec Modules -/

/-- Operational transition of `computeStructConstsInner` on the valid branch (`ok' = 1`). -/
theorem computeStructConstsInner_of_ok {base n k z i j gi gj di dj cij : ℕ} {t : Memory.State}
    (hgi : t.mem (outGBase base n + i) = gi) (hgj : t.mem (outGBase base n + j) = gj)
    (hdi : t.mem (outDBase base n + i) = di) (hdj : t.mem (outDBase base n + j) = dj)
    (hbd : gi < n ∧ gj < n ∧ di ≤ n ∧ dj ≤ n)
    (hcij : t.mem (mulAddr n gi gj) = cij) (hcij_lt : cij < n) :
    let t1 : Memory.State := ⟨Function.update t.mem (cArrBase base n + i * n + j) cij, t.frontier⟩
    let r1 := (Memory.spec 0).clientResult t1 (nsmulAProg ((n, z), (cij, di)))
    let r2 := (Memory.spec 0).clientResult t1 (nsmulAProg ((n, z), (cij, dj)))
    let prog := computeStructConstsInner ((((base, n), (k, z)), i), (j, 1))
    (Memory.spec 0).clientResult t prog =
      (if r1.1 = 1 ∧ r1.2 = z then if r2.1 = 1 ∧ r2.2 = z then (j + 1, 1) else (j + 1, 0)
       else (j + 1, 0)) ∧
    (Memory.spec 0).clientState t prog = t1 := by
  dsimp only; unfold computeStructConstsInner; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    hgi, hgj, hdi, hdj, ite_eq_left hbd, clientResult_bind_read, clientState_bind_read,
    hcij, ite_eq_left hcij_lt, clientResult_bind_write, clientState_bind_write,
    clientResult_bind, clientState_bind, clientState_nsmulAProg]
  set t1 : Memory.State := ⟨Function.update t.mem (cArrBase base n + i * n + j) cij, t.frontier⟩
  by_cases h1 : ((Memory.spec 0).clientResult t1 (nsmulAProg ((n, z), (cij, di)))).1 = 1 ∧
      ((Memory.spec 0).clientResult t1 (nsmulAProg ((n, z), (cij, di)))).2 = z
  · rw [ite_eq_left h1, ite_eq_left h1, clientResult_bind, clientState_bind,
      clientState_nsmulAProg]
    by_cases h2 : ((Memory.spec 0).clientResult t1 (nsmulAProg ((n, z), (cij, dj)))).1 = 1 ∧
        ((Memory.spec 0).clientResult t1 (nsmulAProg ((n, z), (cij, dj)))).2 = z
    · rw [ite_eq_left h2, ite_eq_left h2]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
    · rw [ite_eq_right h2, ite_eq_right h2]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
  · rw [ite_eq_right h1, ite_eq_right h1]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `computeStructConstsInner` when `ok' ≠ 1`. -/
theorem computeStructConstsInner_of_ne {base n k z i j ok' : ℕ} (hok : ok' ≠ 1) (t : Memory.State) :
    (Memory.spec 0).clientResult t
      (computeStructConstsInner ((((base, n), (k, z)), i), (j, ok'))) = (j + 1, 0) ∧
    (Memory.spec 0).clientState t
      (computeStructConstsInner ((((base, n), (k, z)), i), (j, ok'))) = t := by
  unfold computeStructConstsInner; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_right hok]
  exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `computeStructConstsOuter`. -/
theorem computeStructConstsOuter_run (base n k z i ok : ℕ) (u : Memory.State) :
    let it := iterate computeStructConstsInner (((base, n), (k, z)), i) k (0, 1)
    let prog := computeStructConstsOuter (((base, n), (k, z)), (i, ok))
    (Memory.spec 0).clientResult u prog =
      (if ok = 1 then (i + 1, ((Memory.spec 0).clientResult u it).2) else (i + 1, 0)) ∧
    (Memory.spec 0).clientState u prog =
      (if ok = 1 then (Memory.spec 0).clientState u it else u) := by
  dsimp only; unfold computeStructConstsOuter; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  by_cases h : ok = 1
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, clientResult_bind, clientState_bind,
      clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational reduction of `computeStructConstsProg` on valid parameters. -/
theorem computeStructConstsProg_of_ok {base n k z : ℕ} (hc : 1 ≤ n ∧ k ≤ n ∧ z < n)
    (s : Memory.State) :
    let it := iterate computeStructConstsOuter ((base, n), (k, z)) k (0, 1)
    (Memory.spec 0).clientResult s (computeStructConstsProg ((base, n), (k, z))) =
      ((Memory.spec 0).clientResult s it).2 ∧
    (Memory.spec 0).clientState s (computeStructConstsProg ((base, n), (k, z))) =
      (Memory.spec 0).clientState s it := by
  dsimp only; unfold computeStructConstsProg; dsimp only
  rw [ite_eq_left hc, clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational transition of `buildPhiRowStep` when `ok = 1`. -/
theorem buildPhiRowStep_of_ok (base n k z i : ℕ) (u : Memory.State) :
    let bot := buildOdometerTableProg
      (((base, n), (bDigBase base n, cArrBase base n + i * n)),
        (phiArrBase base n + i * n, (k, z)))
    let prog := buildPhiRowStep (((base, n), (k, z)), (i, 1))
    (Memory.spec 0).clientResult u prog = (i + 1, (Memory.spec 0).clientResult u bot) ∧
    (Memory.spec 0).clientState u prog = (Memory.spec 0).clientState u bot := by
  dsimp only; unfold buildPhiRowStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl, clientResult_bind,
    clientState_bind, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational reduction of `buildPhiRowsProg` on valid parameters. -/
theorem buildPhiRowsProg_of_ok {base n k z : ℕ} (hc : 1 ≤ n ∧ k ≤ n ∧ z < n) (s : Memory.State) :
    let it := iterate buildPhiRowStep ((base, n), (k, z)) k (0, 1)
    (Memory.spec 0).clientResult s (buildPhiRowsProg ((base, n), (k, z))) =
      ((Memory.spec 0).clientResult s it).2 ∧
    (Memory.spec 0).clientState s (buildPhiRowsProg ((base, n), (k, z))) =
      (Memory.spec 0).clientState s it := by
  dsimp only; unfold buildPhiRowsProg; dsimp only
  rw [ite_eq_left hc, clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- `checkGenAssocL` never mutates memory state. -/
theorem clientState_checkGenAssocL (d : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (t : Memory.State) :
    (Memory.spec 0).clientState t (checkGenAssocL d) = t := by
  rcases d with ⟨⟨⟨⟨base, n⟩, k⟩, ⟨i, j⟩⟩, ⟨l, ok⟩⟩
  unfold checkGenAssocL; dsimp only; rw [clientState_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read, clientState_bind_read]
    split_ifs
    · rw [clientState_bind_read, clientState_bind_read]
      split_ifs
      · rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> rw [clientState_pure]
      · rw [clientState_pure]
    · rw [clientState_pure]
  · rw [ite_eq_right h1, clientState_pure]

/-- `checkGenAssocJ` never mutates memory state. -/
theorem clientState_checkGenAssocJ (d : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) (t : Memory.State) :
    (Memory.spec 0).clientState t (checkGenAssocJ d) = t := by
  rcases d with ⟨⟨⟨⟨base, n⟩, k⟩, i⟩, ⟨j, ok⟩⟩
  unfold checkGenAssocJ; dsimp only; rw [clientState_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, clientState_bind, clientState_pure]
    exact clientState_iterate_eq_of _ _ (fun a u => clientState_checkGenAssocL _ u) k (0, 1) t
  · rw [ite_eq_right h1, clientState_pure]

/-- Operational transition of `checkGenAssocL` when `ok = 1` and all table entries are in `< n`. -/
theorem checkGenAssocL_of_ok {base n k i j l gi gj gl mij mjl lhs rhs : ℕ} {u : Memory.State}
    (hgi : u.mem (outGBase base n + i) = gi) (hgj : u.mem (outGBase base n + j) = gj)
    (hgl : u.mem (outGBase base n + l) = gl) (hg_lt : gi < n ∧ gj < n ∧ gl < n)
    (hmij : u.mem (mulAddr n gi gj) = mij) (hmjl : u.mem (mulAddr n gj gl) = mjl)
    (hm_lt : mij < n ∧ mjl < n)
    (hlhs : u.mem (mulAddr n mij gl) = lhs) (hrhs : u.mem (mulAddr n gi mjl) = rhs) :
    (Memory.spec 0).clientResult u (checkGenAssocL ((((base, n), k), (i, j)), (l, 1))) =
      (if lhs = rhs then (l + 1, 1) else (l + 1, 0)) := by
  unfold checkGenAssocL; dsimp only
  rw [clientResult_bind_read, ite_eq_left rfl, clientResult_bind_read, clientResult_bind_read,
    clientResult_bind_read, hgi, hgj, hgl, ite_eq_left hg_lt, clientResult_bind_read,
    clientResult_bind_read, hmij, hmjl, ite_eq_left hm_lt, clientResult_bind_read,
    clientResult_bind_read, hlhs, hrhs]
  by_cases h : lhs = rhs
  · rw [ite_eq_left h, ite_eq_left h, clientResult_pure]
  · rw [ite_eq_right h, ite_eq_right h, clientResult_pure]

/-- Operational transition of `checkGenAssocL` when `ok ≠ 1`. -/
theorem checkGenAssocL_of_ne {base n k i j l ok : ℕ} (hok : ok ≠ 1) (u : Memory.State) :
    (Memory.spec 0).clientResult u (checkGenAssocL ((((base, n), k), (i, j)), (l, ok))) =
      (l + 1, 0) := by
  unfold checkGenAssocL; dsimp only
  rw [clientResult_bind_read, ite_eq_right hok, clientResult_pure]

/-- Operational transition of `checkGenAssocJ`. -/
theorem checkGenAssocJ_run (base n k i j ok : ℕ) (u : Memory.State) :
    (Memory.spec 0).clientResult u (checkGenAssocJ ((((base, n), k), i), (j, ok))) =
      (if ok = 1 then
        (j + 1, ((Memory.spec 0).clientResult u
          (iterate checkGenAssocL (((base, n), k), (i, j)) k (0, 1))).2)
       else (j + 1, 0)) := by
  unfold checkGenAssocJ; dsimp only; rw [clientResult_bind_read]
  by_cases h : ok = 1
  · rw [ite_eq_left h, ite_eq_left h, clientResult_bind, clientResult_pure]
  · rw [ite_eq_right h, ite_eq_right h, clientResult_pure]

/-- Operational transition of `checkGenAssocI`. -/
theorem checkGenAssocI_run (base n k i ok : ℕ) (u : Memory.State) :
    let it := iterate checkGenAssocJ (((base, n), k), i) k (0, 1)
    (Memory.spec 0).clientResult u (checkGenAssocI (((base, n), k), (i, ok))) =
      (if ok = 1 then (i + 1, ((Memory.spec 0).clientResult u it).2) else (i + 1, 0)) ∧
    (Memory.spec 0).clientState u (checkGenAssocI (((base, n), k), (i, ok))) = u := by
  dsimp only; unfold checkGenAssocI; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  by_cases h : ok = 1
  · rw [ite_eq_left h, ite_eq_left h, clientResult_bind, clientState_bind, clientResult_pure,
      clientState_pure]
    exact ⟨rfl,
      clientState_iterate_eq_of _ _ (fun a t => clientState_checkGenAssocJ _ t) k (0, 1) u⟩
  · rw [ite_eq_right h, ite_eq_right h]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational result of `checkGenAssocProg` when `1 ≤ n ∧ k ≤ n`. -/
theorem clientResult_checkGenAssocProg_of_ok {base n k : ℕ} (hc : 1 ≤ n ∧ k ≤ n)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (checkGenAssocProg ((base, n), k)) =
      ((Memory.spec 0).clientResult s (iterate checkGenAssocI ((base, n), k) k (0, 1))).2 := by
  unfold checkGenAssocProg; dsimp only; rw [ite_eq_left hc, clientResult_bind, clientResult_pure]

end Papers.arxiv_2608_07272
