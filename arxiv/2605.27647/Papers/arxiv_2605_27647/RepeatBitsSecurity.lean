module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27647.RepeatBitsCompiler
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Security Preservation for Bit-by-Bit SKE Expansion (`repeatBits`)

Proves that `QuantumEncScheme.repeatBits` preserves both reusable IND-CPA security
(`repeatBits_isReusableINDCPA`) and pseudorandomness (`repeatBits_isPseudorandom`) by compiling
each `L(λ)`-bit oracle query into `L(λ)` adaptive single-bit oracle queries using a constant-width
quantum workspace.

## Main results

* `QuantumEncScheme.repeatBits_isReusableINDCPA`.
* `QuantumEncScheme.repeatBits_isPseudorandom`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section


/-! ### Reusable IND-CPA and Pseudorandomness Preservation -/

namespace QuantumEncScheme

/-- `repeatBits` preserves reusable IND-CPA security. -/
theorem repeatBits_isReusableINDCPA (S : QuantumEncScheme) (h1 : ∀ n, 1 ≤ S.ℓ_m n)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (hsec : S.IsReusableINDCPA) :
    (S.repeatBits h1 L hL).IsReusableINDCPA := by
  refine ⟨repeatBits_isCorrect S h1 L hL hsec.1, fun C => ?_⟩
  change TwoPhaseOracleAdversary L (fun n => L n * S.ℓ_ct n) (fun n => L n + L n)
    (fun n => L n * S.ℓ_ct n) (fun _ => 1) at C
  let W (n : ℕ) : ℕ := (L n + L n) + (L n * S.ℓ_ct n + C.stateQ n)
  let prepSingle (n : ℕ) (stP : QProg (C.stateQ n) (L n + C.stateQ n)) : QProg (W n) (W n) :=
    (((unpackScratch (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp stP).comp
      (((QProg.dephase (L n)).onLeft (C.stateQ n)).comp
        (((QProg.copyBits (L n)).onLeft (C.stateQ n)).comp
          ((QProg.dephase (L n + L n)).onLeft (C.stateQ n))))).comp
      (initBuf (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n))
  let prepChal (n : ℕ) : QProg (W n) (W n) :=
    (((unpackScratch (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp (C.preFinish n)).comp
      ((QProg.dephase (L n + L n)).onLeft (C.stateQ n))).comp
      (initBuf (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n))
  let postBlock (n : ℕ) (mgP : QProg (L n * S.ℓ_ct n + C.stateQ n) (C.stateQ n)) :
      QProg (W n) (W n) :=
    ((finishBuf (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp mgP).comp
      (packScratch (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n))
  let blockStep (n : ℕ) (prep : QProg (W n) (W n)) (j : Fin (L n)) :
      QProg (W n) ((S.ℓ_m n + S.ℓ_m n) + W n) :=
    if j.val = 0 then prep.comp (emitPairBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n) j)
    else emitPairBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n) j
  let blockMerge (n : ℕ) (post : QProg (W n) (W n)) (j : Fin (L n)) :
      QProg (S.ℓ_ct n + W n) (W n) :=
    if j.val + 1 = L n then
      (absorbSlotMerge (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n) j).comp post
    else absorbSlotMerge (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n) j
  let stepArr (n : ℕ) : Fin ((C.q₁ n * L n + L n) + C.q₂ n * L n) →
      QProg (W n) ((S.ℓ_m n + S.ℓ_m n) + W n) :=
    Fin.addCases (motive := fun _ => QProg (W n) ((S.ℓ_m n + S.ℓ_m n) + W n))
      (Fin.addCases (motive := fun _ => QProg (W n) ((S.ℓ_m n + S.ℓ_m n) + W n))
        (repeatBlockFn (C.q₁ n) fun r => blockStep n (prepSingle n (C.preStep n r)))
        (blockStep n (prepChal n)))
      (repeatBlockFn (C.q₂ n) fun r => blockStep n (prepSingle n (C.postStep n r)))
  let mergeArr (n : ℕ) : Fin ((C.q₁ n * L n + L n) + C.q₂ n * L n) →
      QProg (S.ℓ_ct n + W n) (W n) :=
    Fin.addCases (motive := fun _ => QProg (S.ℓ_ct n + W n) (W n))
      (Fin.addCases (motive := fun _ => QProg (S.ℓ_ct n + W n) (W n))
        (repeatBlockFn (C.q₁ n) fun r => blockMerge n (postBlock n (C.preMerge n r)))
        (blockMerge n (postBlock n (C.postInit n))))
      (repeatBlockFn (C.q₂ n) fun r => blockMerge n (postBlock n (C.postMerge n r)))
  let B : MultiQueryAdversary (fun n => S.ℓ_m n + S.ℓ_m n) S.ℓ_ct :=
    { q := fun n => if 0 < L n then (C.q₁ n * L n + L n) + C.q₂ n * L n else 0
      polyQ := (((C.polyQ₁.mul hL).add hL).add (C.polyQ₂.mul hL)).mono_of_le fun n => by
        dsimp only; split_ifs <;> omega
      stateQ := W
      polyState := (hL.add hL).add ((hL.mul S.polyCt).add C.polyState)
      initState := fun n => (packScratch (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n)).eval.applyState
        (C.initState n)
      step := fun n i =>
        if h : 0 < L n then stepArr n (finCongr (by simp [h]) i)
        else Fin.elim0 (finCongr (by simp [h]) i)
      merge := fun n i =>
        if h : 0 < L n then mergeArr n (finCongr (by simp [h]) i)
        else Fin.elim0 (finCongr (by simp [h]) i)
      finish := fun n =>
        (unpackScratch (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp (C.postFinish n)
      polyCost := by
        let perBlock (n : ℕ) : ℕ :=
          21 * L n + 20 * (L n * S.ℓ_ct n) + 12 * C.stateQ n +
            L n * (7 * S.ℓ_m n + 8 * L n + 4 * (L n * S.ℓ_ct n) + 4 * C.stateQ n +
              2 * S.ℓ_ct n + 6)
        have hPB : PolynomiallyBounded perBlock := by
          have h1' : PolynomiallyBounded fun n =>
              21 * L n + 20 * (L n * S.ℓ_ct n) + 12 * C.stateQ n :=
            (((PolynomiallyBounded.const 21).mul hL).add
              ((PolynomiallyBounded.const 20).mul (hL.mul S.polyCt))).add
              ((PolynomiallyBounded.const 12).mul C.polyState)
          have h2' : PolynomiallyBounded fun n =>
              7 * S.ℓ_m n + 8 * L n + 4 * (L n * S.ℓ_ct n) + 4 * C.stateQ n +
                2 * S.ℓ_ct n + 6 :=
            ((((((PolynomiallyBounded.const 7).mul S.polyM).add
              ((PolynomiallyBounded.const 8).mul hL)).add
              ((PolynomiallyBounded.const 4).mul (hL.mul S.polyCt))).add
              ((PolynomiallyBounded.const 4).mul C.polyState)).add
              ((PolynomiallyBounded.const 2).mul S.polyCt)).add (PolynomiallyBounded.const 6)
          exact h1'.add (hL.mul h2')
        have hbound : PolynomiallyBounded fun n =>
            ((∑ i : Fin (C.q₁ n), ((C.preStep n i).cost + (C.preMerge n i).cost)) +
              (C.preFinish n).cost + (C.postInit n).cost +
              (∑ j : Fin (C.q₂ n), ((C.postStep n j).cost + (C.postMerge n j).cost)) +
              (C.postFinish n).cost) +
            (C.q₁ n + 1 + C.q₂ n) * perBlock n +
            (6 * L n + 3 * (L n * S.ℓ_ct n) + 2 * C.stateQ n) :=
          (C.polyCost.add (((C.polyQ₁.add (PolynomiallyBounded.const 1)).add C.polyQ₂).mul hPB)).add
            ((((PolynomiallyBounded.const 6).mul hL).add
              ((PolynomiallyBounded.const 3).mul (hL.mul S.polyCt))).add
              ((PolynomiallyBounded.const 2).mul C.polyState))
        refine hbound.mono_of_le fun n => ?_
        have hblock_cost : ∀ (prep post : QProg (W n) (W n)),
            (∑ j : Fin (L n), ((blockStep n prep j).cost + (blockMerge n post j).cost)) ≤
              prep.cost + post.cost +
              L n * (7 * S.ℓ_m n + 8 * L n + 4 * (L n * S.ℓ_ct n) + 4 * C.stateQ n +
                2 * S.ℓ_ct n + 6) := by
          intro prep post
          have hstep_sum : ∑ j : Fin (L n), (blockStep n prep j).cost ≤
              prep.cost +
                L n * (7 * S.ℓ_m n + 3 * (L n + L n + L n * S.ℓ_ct n + C.stateQ n) + 6) := by
            have hle : ∀ j : Fin (L n), (blockStep n prep j).cost ≤
                (if j.val = 0 then prep.cost else 0) +
                (7 * S.ℓ_m n + 3 * (L n + L n + L n * S.ℓ_ct n + C.stateQ n) + 6) := fun j => by
              have he := cost_emitPairBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n) j
              dsimp only [blockStep]
              split_ifs <;> first | (simp only [QProg.cost_comp]; omega) | omega
            calc ∑ j : Fin (L n), (blockStep n prep j).cost
                ≤ ∑ j : Fin (L n), ((if j.val = 0 then prep.cost else 0) +
                    (7 * S.ℓ_m n + 3 * (L n + L n + L n * S.ℓ_ct n + C.stateQ n) + 6)) :=
                  Finset.sum_le_sum fun j _ => hle j
              _ = (∑ j : Fin (L n), (if j.val = 0 then prep.cost else 0)) +
                  L n * (7 * S.ℓ_m n + 3 * (L n + L n + L n * S.ℓ_ct n + C.stateQ n) + 6) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul]
              _ ≤ prep.cost +
                  L n * (7 * S.ℓ_m n + 3 * (L n + L n + L n * S.ℓ_ct n + C.stateQ n) + 6) := by
                  refine Nat.add_le_add_right ?_ _
                  by_cases h0 : 0 < L n
                  · rw [Finset.sum_eq_single ⟨0, h0⟩]
                    · simp
                    · intro j _ hj
                      have hne : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
                      simp [hne]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · have hL0 : L n = 0 := by omega
                    have : (∑ j : Fin (L n), if j.val = 0 then prep.cost else 0) = 0 :=
                      Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
                    omega
          have hmerge_sum : ∑ j : Fin (L n), (blockMerge n post j).cost ≤
              post.cost + L n * (2 * S.ℓ_ct n + 2 * L n + L n * S.ℓ_ct n + C.stateQ n) := by
            have hle : ∀ j : Fin (L n), (blockMerge n post j).cost ≤
                (if j.val + 1 = L n then post.cost else 0) +
                (2 * S.ℓ_ct n + 2 * L n + L n * S.ℓ_ct n + C.stateQ n) := fun j => by
              have hm := cost_absorbSlotMerge (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n) j
              dsimp only [blockMerge]
              split_ifs <;> first | (simp only [QProg.cost_comp]; omega) | omega
            calc ∑ j : Fin (L n), (blockMerge n post j).cost
                ≤ ∑ j : Fin (L n), ((if j.val + 1 = L n then post.cost else 0) +
                    (2 * S.ℓ_ct n + 2 * L n + L n * S.ℓ_ct n + C.stateQ n)) :=
                  Finset.sum_le_sum fun j _ => hle j
              _ = (∑ j : Fin (L n), (if j.val + 1 = L n then post.cost else 0)) +
                  L n * (2 * S.ℓ_ct n + 2 * L n + L n * S.ℓ_ct n + C.stateQ n) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul]
              _ ≤ post.cost + L n * (2 * S.ℓ_ct n + 2 * L n + L n * S.ℓ_ct n + C.stateQ n) := by
                  refine Nat.add_le_add_right ?_ _
                  by_cases h0 : 0 < L n
                  · rw [Finset.sum_eq_single ⟨L n - 1, by omega⟩]
                    · have : L n - 1 + 1 = L n := by omega
                      simp [this]
                    · intro j _ hj
                      have hne : j.val + 1 ≠ L n := fun hv =>
                        hj (Fin.ext (show j.val = L n - 1 by omega))
                      simp [hne]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · have : (∑ j : Fin (L n), if j.val + 1 = L n then post.cost else 0) = 0 :=
                      Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
                    omega
          rw [Finset.sum_add_distrib]
          have hmul : L n * (7 * S.ℓ_m n + 3 * (L n + L n + L n * S.ℓ_ct n + C.stateQ n) + 6) +
              L n * (2 * S.ℓ_ct n + 2 * L n + L n * S.ℓ_ct n + C.stateQ n) =
              L n * (7 * S.ℓ_m n + 8 * L n + 4 * (L n * S.ℓ_ct n) + 4 * C.stateQ n +
                2 * S.ℓ_ct n + 6) := by ring
          omega
        have hprepS_cost : ∀ stP : QProg (C.stateQ n) (L n + C.stateQ n),
            (prepSingle n stP).cost ≤
              stP.cost + (11 * L n + 5 * (L n * S.ℓ_ct n) + 3 * C.stateQ n) := by
          intro stP
          simp only [prepSingle, QProg.cost_comp, cost_unpackScratch, QProg.cost_onLeft,
            QProg.cost_dephase, QProg.cost_copyBits, cost_initBuf]
          omega
        have hprepC_cost : (prepChal n).cost ≤
            (C.preFinish n).cost + (11 * L n + 5 * (L n * S.ℓ_ct n) + 3 * C.stateQ n) := by
          simp only [prepChal, QProg.cost_comp, cost_unpackScratch, QProg.cost_onLeft,
            QProg.cost_dephase, cost_initBuf]
          omega
        have hpost_cost : ∀ mgP : QProg (L n * S.ℓ_ct n + C.stateQ n) (C.stateQ n),
            (postBlock n mgP).cost ≤
              mgP.cost + (10 * L n + 4 * (L n * S.ℓ_ct n) + 3 * C.stateQ n) := by
          intro mgP
          simp only [postBlock, QProg.cost_comp, cost_finishBuf, cost_packScratch]
          omega
        have hfin_cost : ((unpackScratch (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp
            (C.postFinish n)).cost =
            (C.postFinish n).cost + (6 * L n + 3 * (L n * S.ℓ_ct n) + 2 * C.stateQ n) := by
          simp only [QProg.cost_comp, cost_unpackScratch]; omega
        by_cases h : 0 < L n
        · have hqeq : (if 0 < L n then (C.q₁ n * L n + L n) + C.q₂ n * L n else 0) =
              (C.q₁ n * L n + L n) + C.q₂ n * L n := by simp [h]
          have hsum_split :
              (∑ i : Fin (if 0 < L n then (C.q₁ n * L n + L n) + C.q₂ n * L n else 0),
                ((if h' : 0 < L n then stepArr n (finCongr (by simp [h']) i)
                  else Fin.elim0 (finCongr (by simp [h']) i)).cost +
                 (if h' : 0 < L n then mergeArr n (finCongr (by simp [h']) i)
                  else Fin.elim0 (finCongr (by simp [h']) i)).cost)) =
              (∑ r : Fin (C.q₁ n), ∑ j : Fin (L n),
                ((blockStep n (prepSingle n (C.preStep n r)) j).cost +
                 (blockMerge n (postBlock n (C.preMerge n r)) j).cost)) +
              (∑ j : Fin (L n),
                ((blockStep n (prepChal n) j).cost +
                 (blockMerge n (postBlock n (C.postInit n)) j).cost)) +
              (∑ r : Fin (C.q₂ n), ∑ j : Fin (L n),
                ((blockStep n (prepSingle n (C.postStep n r)) j).cost +
                 (blockMerge n (postBlock n (C.postMerge n r)) j).cost)) := by
            rw [← (finCongr hqeq.symm).sum_comp]
            simp only [h, ↓reduceDIte, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, stepArr,
              mergeArr, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
            congr 1
            · congr 1
              · simp_rw [Finset.sum_add_distrib, sum_repeatBlockFn]
            · simp_rw [Finset.sum_add_distrib, sum_repeatBlockFn]
          have h1sum : (∑ r : Fin (C.q₁ n), ∑ j : Fin (L n),
                ((blockStep n (prepSingle n (C.preStep n r)) j).cost +
                 (blockMerge n (postBlock n (C.preMerge n r)) j).cost)) ≤
              (∑ r : Fin (C.q₁ n), ((C.preStep n r).cost + (C.preMerge n r).cost)) +
                C.q₁ n * perBlock n := by
            calc ∑ r : Fin (C.q₁ n), _
                ≤ ∑ r : Fin (C.q₁ n),
                    (((C.preStep n r).cost + (C.preMerge n r).cost) + perBlock n) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  have hb := hblock_cost (prepSingle n (C.preStep n r))
                    (postBlock n (C.preMerge n r))
                  have hs := hprepS_cost (C.preStep n r)
                  have hm := hpost_cost (C.preMerge n r)
                  dsimp only [perBlock]; omega
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          have h2sum : (∑ j : Fin (L n),
                ((blockStep n (prepChal n) j).cost +
                 (blockMerge n (postBlock n (C.postInit n)) j).cost)) ≤
              (C.preFinish n).cost + (C.postInit n).cost + perBlock n := by
            have hb := hblock_cost (prepChal n) (postBlock n (C.postInit n))
            have hm := hpost_cost (C.postInit n)
            dsimp only [perBlock]; omega
          have h3sum : (∑ r : Fin (C.q₂ n), ∑ j : Fin (L n),
                ((blockStep n (prepSingle n (C.postStep n r)) j).cost +
                 (blockMerge n (postBlock n (C.postMerge n r)) j).cost)) ≤
              (∑ r : Fin (C.q₂ n), ((C.postStep n r).cost + (C.postMerge n r).cost)) +
                C.q₂ n * perBlock n := by
            calc ∑ r : Fin (C.q₂ n), _
                ≤ ∑ r : Fin (C.q₂ n),
                    (((C.postStep n r).cost + (C.postMerge n r).cost) + perBlock n) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  have hb := hblock_cost (prepSingle n (C.postStep n r))
                    (postBlock n (C.postMerge n r))
                  have hs := hprepS_cost (C.postStep n r)
                  have hm := hpost_cost (C.postMerge n r)
                  dsimp only [perBlock]; omega
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          have hdist : (C.q₁ n + 1 + C.q₂ n) * perBlock n =
              C.q₁ n * perBlock n + perBlock n + C.q₂ n * perBlock n := by ring
          dsimp only
          rw [hsum_split, hfin_cost]
          omega
        · dsimp only
          rw [Finset.sum_eq_zero (fun i _ => by have hi := i.isLt; simp [h] at hi), hfin_cost]
          omega }
  obtain ⟨ε, hε, hbd⟩ := hsec.multiChallenge_negligible B
  refine ⟨ε, hε, fun n => ?_⟩
  rw [indProb_eq_half_add (S.repeatBits h1 L hL) C n]
  change 1 / 2 +
      ((∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          ((S.repeatBits h1 L hL).genDist n p).toReal *
            (measureFirstBit (by omega)
              (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
                (fun mm => (S.repeatBits h1 L hL).encState n p.1
                  (splitBitsEquiv (L n) (L n) mm).2)) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          ((S.repeatBits h1 L hL).genDist n p).toReal *
            (measureFirstBit (by omega)
              (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
                (fun mm => (S.repeatBits h1 L hL).encState n p.1
                  (splitBitsEquiv (L n) (L n) mm).1)) true).toReal)) / 2 ≤
    1 / 2 + (ε n : ℝ)
  by_cases hLpos : 0 < L n
  · -- Prove exact equality between `B.run` on right/left oracles and `C.runTwoPhase`.
    have hB_eq : ∀ (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool),
        B.run n (fun mm => S.encState n ek
          (if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
           else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) =
        C.runTwoPhase n ((S.repeatBits h1 L hL).encState n ek)
          (fun mm => (S.repeatBits h1 L hL).encState n ek
            (if b then (splitBitsEquiv (L n) (L n) mm).2
             else (splitBitsEquiv (L n) (L n) mm).1)) := by
      intro ek b
      let O2 : (Fin (S.ℓ_m n + S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n) :=
        fun mm => S.encState n ek
          (if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
           else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)
      let pack : QubitState (C.stateQ n) → QubitState (W n) :=
        fun ρ => (packScratch (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n)).eval.applyState ρ
      have hunpack_pack : ∀ ρ : QubitState (C.stateQ n),
          (unpackScratch (L n + L n) (L n) (S.ℓ_ct n) (C.stateQ n)).eval.applyState (pack ρ) = ρ :=
        fun ρ => by
          dsimp only [pack]
          rw [eval_packScratch_applyState, eval_unpackScratch_joinState]
      have hsingle_block : ∀ (stP : QProg (C.stateQ n) (L n + C.stateQ n))
          (mgP : QProg (L n * S.ℓ_ct n + C.stateQ n) (C.stateQ n))
          (ρ : QubitState (C.stateQ n)),
          TwoPhaseOracleAdversary.runRounds (L n)
              (blockStep n (prepSingle n stP)) (blockMerge n (postBlock n mgP)) (fun _ => O2)
              (pack ρ) =
            pack (mgP.eval.applyState
              ((classicalOracleStep (stateQ := C.stateQ n)
                ((S.repeatBits h1 L hL).encState n ek)).applyState (stP.eval.applyState ρ))) := by
        intro stP mgP ρ
        rw [runRounds_sandwich hLpos]
        simp only [prepSingle, postBlock, QProg.eval_comp, CPTPChannel.comp_applyState,
          hunpack_pack]
        rw [pairBitBlock_eq (h1 n) (fun _ => O2)]
        rw [classicalOracleStep_copyBits_eq]
        have hO_eq : (fun x : Fin (L n) → Bool =>
            foldTensorStates (L n) fun j =>
              O2 (appendBits
                (padBitToMsg (S.ℓ_m n) (h1 n) ((splitBitsEquiv (L n) (L n) (appendBits x x)).1 j))
                (padBitToMsg (S.ℓ_m n) (h1 n)
                  ((splitBitsEquiv (L n) (L n) (appendBits x x)).2 j)))) =
            (S.repeatBits h1 L hL).encState n ek := by
          funext x
          rw [repeatBits_encState]
          congr 1; funext j
          simp only [O2, splitBitsEquiv_appendBits]
          cases b <;> rfl
        rw [hO_eq]
        rfl
      have hchal_block : ∀ ρ : QubitState (C.stateQ n),
          TwoPhaseOracleAdversary.runRounds (L n)
              (blockStep n (prepChal n)) (blockMerge n (postBlock n (C.postInit n))) (fun _ => O2)
              (pack ρ) =
            pack ((C.postInit n).eval.applyState
              ((classicalOracleStep (stateQ := C.stateQ n) (fun mm =>
                (S.repeatBits h1 L hL).encState n ek
                  (if b then (splitBitsEquiv (L n) (L n) mm).2
                   else (splitBitsEquiv (L n) (L n) mm).1))).applyState
                ((C.preFinish n).eval.applyState ρ))) := by
        intro ρ
        rw [runRounds_sandwich hLpos]
        simp only [prepChal, postBlock, QProg.eval_comp, CPTPChannel.comp_applyState,
          hunpack_pack]
        rw [pairBitBlock_eq (h1 n) (fun _ => O2)]
        have hO_eq : (fun mm : Fin (L n + L n) → Bool =>
            foldTensorStates (L n) fun j =>
              O2 (appendBits
                (padBitToMsg (S.ℓ_m n) (h1 n) ((splitBitsEquiv (L n) (L n) mm).1 j))
                (padBitToMsg (S.ℓ_m n) (h1 n) ((splitBitsEquiv (L n) (L n) mm).2 j)))) =
            (fun mm => (S.repeatBits h1 L hL).encState n ek
              (if b then (splitBitsEquiv (L n) (L n) mm).2
               else (splitBitsEquiv (L n) (L n) mm).1)) := by
          funext mm
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [repeatBits_encState]
            congr 1; funext j; simp only [O2, splitBitsEquiv_appendBits]; rfl
          · simp only [↓reduceIte]
            rw [repeatBits_encState]
            congr 1; funext j; simp only [O2, splitBitsEquiv_appendBits]; rfl
        rw [hO_eq]
        rfl
      refine Eq.trans ?_
        ((TwoPhaseOracleAdversary.runTwoPhase_eq C n _ _).trans
          (TwoPhaseOracleAdversary.runTwoPhaseSeq_eq C n _ _ _)).symm
      rw [MultiQueryAdversary.run_eq B, MultiQueryAdversary.runSeq_eq B]
      simp only [B, QProg.eval_comp, CPTPChannel.comp_applyState]
      have hqeq : (if 0 < L n then (C.q₁ n * L n + L n) + C.q₂ n * L n else 0) =
          (C.q₁ n * L n + L n) + C.q₂ n * L n := by simp [hLpos]
      have hrounds : TwoPhaseOracleAdversary.runRounds
            (if 0 < L n then (C.q₁ n * L n + L n) + C.q₂ n * L n else 0)
            (fun i => if h : 0 < L n then stepArr n (finCongr (by simp [h]) i)
              else Fin.elim0 (finCongr (by simp [h]) i))
            (fun i => if h : 0 < L n then mergeArr n (finCongr (by simp [h]) i)
              else Fin.elim0 (finCongr (by simp [h]) i))
            (fun _ => O2) (pack (C.initState n)) =
          pack (TwoPhaseOracleAdversary.runRounds (C.q₂ n) (C.postStep n) (C.postMerge n)
            (fun _ => (S.repeatBits h1 L hL).encState n ek)
            ((C.postInit n).eval.applyState
              ((classicalOracleStep (stateQ := C.stateQ n) (fun mm =>
                (S.repeatBits h1 L hL).encState n ek
                  (if b then (splitBitsEquiv (L n) (L n) mm).2
                   else (splitBitsEquiv (L n) (L n) mm).1))).applyState
                ((C.preFinish n).eval.applyState
                  (TwoPhaseOracleAdversary.runRounds (C.q₁ n) (C.preStep n) (C.preMerge n)
                    (fun _ => (S.repeatBits h1 L hL).encState n ek) (C.initState n)))))) := by
        rw [MultiQueryAdversary.runRounds_congr_len hqeq _ _ _ (stepArr n) (mergeArr n)
          (Fin.addCases
            (motive := fun _ => (Fin (S.ℓ_m n + S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
            (Fin.addCases
              (motive := fun _ => (Fin (S.ℓ_m n + S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
              (repeatBlockFn (C.q₁ n) fun _ _ => O2) (fun _ => O2))
            (repeatBlockFn (C.q₂ n) fun _ _ => O2))
          (fun i => by simp [hLpos]) (fun i => by simp [hLpos])
          (fun i => by
            refine Fin.addCases
              (motive := fun j => O2 = Fin.addCases
                (motive := fun _ => (Fin (S.ℓ_m n + S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
                (Fin.addCases
                  (motive := fun _ => (Fin (S.ℓ_m n + S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
                  (repeatBlockFn (C.q₁ n) fun _ _ => O2) (fun _ => O2))
                (repeatBlockFn (C.q₂ n) fun _ _ => O2) j)
              (fun u => ?_)
              (fun u => by
                simpa [Fin.addCases_right] using (repeatBlockFn_const (C.q₂ n) O2 u).symm)
              (finCongr hqeq i)
            rw [Fin.addCases_left]
            refine Fin.addCases
              (motive := fun j => O2 = Fin.addCases
                (motive := fun _ => (Fin (S.ℓ_m n + S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
                (repeatBlockFn (C.q₁ n) fun _ _ => O2) (fun _ => O2) j)
              (fun v => by simpa [Fin.addCases_left] using (repeatBlockFn_const (C.q₁ n) O2 v).symm)
              (fun _ => by simp) u) _]
        dsimp only [stepArr, mergeArr]
        rw [runRounds_add, runRounds_add]
        rw [runRounds_repeatBlock (C.q₁ n) pack _ _ _ (C.preStep n) (C.preMerge n)
          (fun _ => (S.repeatBits h1 L hL).encState n ek)
          (fun r ρ => hsingle_block (C.preStep n r) (C.preMerge n r) ρ)]
        rw [hchal_block]
        rw [runRounds_repeatBlock (C.q₂ n) pack _ _ _ (C.postStep n) (C.postMerge n)
          (fun _ => (S.repeatBits h1 L hL).encState n ek)
          (fun r ρ => hsingle_block (C.postStep n r) (C.postMerge n r) ρ)]
      rw [hrounds, hunpack_pack]
      rfl
    have hT : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          ((S.repeatBits h1 L hL).genDist n p).toReal *
            (measureFirstBit (by omega) (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
              (fun mm => (S.repeatBits h1 L hL).encState n p.1
                (splitBitsEquiv (L n) (L n) mm).2)) true).toReal) =
        ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (B.run n fun mm =>
            S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2) true).toReal := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [repeatBits_genDist]
      have := hB_eq p.1 true
      simp only [ite_true] at this
      rw [this]
      rfl
    have hF : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          ((S.repeatBits h1 L hL).genDist n p).toReal *
            (measureFirstBit (by omega) (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
              (fun mm => (S.repeatBits h1 L hL).encState n p.1
                (splitBitsEquiv (L n) (L n) mm).1)) true).toReal) =
        ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (B.run n fun mm =>
            S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) true).toReal := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [repeatBits_genDist]
      have := hB_eq p.1 false
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [this]
      rfl
    rw [hT, hF]
    have hdiff : |(∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
        (measureFirstBit (by omega) (B.run n fun mm =>
          S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2) true).toReal) -
      (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
        (measureFirstBit (by omega) (B.run n fun mm =>
          S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) true).toReal)| ≤
        (ε n : ℝ) := hbd n
    have hle := (abs_le.mp hdiff).2
    have hnn : (0 : ℝ) ≤ (ε n : ℝ) := NNReal.coe_nonneg _
    linarith
  · -- When `L n = 0`, `Fin (L n) → Bool` is a subsingleton so both challenge oracles agree!
    have hL0 : L n = 0 := by omega
    have heq_or : ∀ (ek : Fin (S.ℓ_ek n) → Bool),
        (fun mm : Fin (L n + L n) → Bool => (S.repeatBits h1 L hL).encState n ek
          (splitBitsEquiv (L n) (L n) mm).2) =
        (fun mm : Fin (L n + L n) → Bool => (S.repeatBits h1 L hL).encState n ek
          (splitBitsEquiv (L n) (L n) mm).1) := fun ek => by
      funext mm; congr 1; ext i; exact absurd i.isLt (by omega)
    simp only [heq_or, sub_self, zero_div, add_zero]
    have hnn : (0 : ℝ) ≤ (ε n : ℝ) := NNReal.coe_nonneg _
    linarith

/-- `repeatBits` preserves pseudorandomness. -/
theorem repeatBits_isPseudorandom (S : QuantumEncScheme) (h1 : ∀ n, 1 ≤ S.ℓ_m n)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (hpr : S.IsPseudorandom) :
    (S.repeatBits h1 L hL).IsPseudorandom := by
  refine ⟨repeatBits_isCorrect S h1 L hL hpr.1, fun C => ?_⟩
  change TwoPhaseOracleAdversary L (fun n => L n * S.ℓ_ct n) L
    (fun n => L n * S.ℓ_ct n) (fun _ => 1) at C
  let chalHyb (n k : ℕ) (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (L n) → Bool) :
      QubitState (L n * S.ℓ_ct n) :=
    foldTensorStates (L n) fun i =>
      if i.val < k then S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i))
      else maxMixedQubits (S.ℓ_ct n)
  let hybVal (n k : ℕ) : ℝ :=
    ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
        (chalHyb n k p.1)) true).toReal
  have hex : ∀ n, ∃ k : ℕ, (0 < L n → k < L n) ∧
      |hybVal n (L n) - hybVal n 0| ≤ (L n : ℝ) * |hybVal n (k + 1) - hybVal n k| := by
    intro n
    by_cases hLn : 0 < L n
    · have hne : (Finset.univ : Finset (Fin (L n))).Nonempty := ⟨⟨0, hLn⟩, Finset.mem_univ _⟩
      obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin (L n) => |hybVal n (i.val + 1) - hybVal n i.val|) hne
      refine ⟨k.val, fun _ => k.isLt, ?_⟩
      have htel : hybVal n (L n) - hybVal n 0 =
          ∑ i : Fin (L n), (hybVal n (i.val + 1) - hybVal n i.val) := by
        have hgo : ∀ m : ℕ, hybVal n m - hybVal n 0 =
            ∑ i : Fin m, (hybVal n (i.val + 1) - hybVal n i.val) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
        exact hgo (L n)
      rw [htel]
      calc |∑ i : Fin (L n), (hybVal n (i.val + 1) - hybVal n i.val)|
          ≤ ∑ i : Fin (L n), |hybVal n (i.val + 1) - hybVal n i.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (L n), |hybVal n (k.val + 1) - hybVal n k.val| :=
            Finset.sum_le_sum fun i _ => hkmax i (Finset.mem_univ i)
        _ = (L n : ℝ) * |hybVal n (k.val + 1) - hybVal n k.val| := by simp
    · have hL0 : L n = 0 := by omega
      exact ⟨0, fun h => absurd h hLn, by simp [hL0]⟩
  choose kStar hkLt hkBd using hex
  let W (n : ℕ) : ℕ := L n + (L n * S.ℓ_ct n + C.stateQ n)
  let prepSingle (n : ℕ) (stP : QProg (C.stateQ n) (L n + C.stateQ n)) : QProg (W n) (W n) :=
    (((unpackScratch (L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp stP).comp
      ((QProg.dephase (L n)).onLeft (C.stateQ n))).comp
      (initBuf (L n) (L n) (S.ℓ_ct n) (C.stateQ n))
  let postBlock (n : ℕ) (mgP : QProg (L n * S.ℓ_ct n + C.stateQ n) (C.stateQ n)) :
      QProg (W n) (W n) :=
    ((finishBuf (L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp mgP).comp
      (packScratch (L n) (L n) (S.ℓ_ct n) (C.stateQ n))
  let blockStep (n : ℕ) (prep : QProg (W n) (W n)) (j : Fin (L n)) :
      QProg (W n) (S.ℓ_m n + W n) :=
    if j.val = 0 then prep.comp (emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n) j)
    else emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n) j
  let blockMerge (n : ℕ) (post : QProg (W n) (W n)) (j : Fin (L n)) :
      QProg (S.ℓ_ct n + W n) (W n) :=
    if j.val + 1 = L n then
      (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) j).comp post
    else absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) j
  let randOracleProg (n : ℕ) : QProg (S.ℓ_m n) (S.ℓ_ct n) :=
    (QProg.discard (S.ℓ_m n)).comp (QProg.prepareMaxMixed (S.ℓ_ct n))
  have hrand_eval : ∀ n (m : Fin (S.ℓ_m n) → Bool),
      (randOracleProg n).eval.applyState (basisState m) = maxMixedQubits (S.ℓ_ct n) := fun n m => by
    simp only [randOracleProg, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_discard_applyState, QProg.eval_prepareMaxMixed]
  let preStepArr (n : ℕ) (h : 0 < L n) : Fin (C.q₁ n * L n + kStar n) →
      QProg (W n) (S.ℓ_m n + W n) :=
    Fin.addCases (motive := fun _ => QProg (W n) (S.ℓ_m n + W n))
      (repeatBlockFn (C.q₁ n) fun r => blockStep n (prepSingle n (C.preStep n r)))
      (fun j : Fin (kStar n) =>
        blockStep n (prepSingle n (C.preFinish n)) ⟨j.val, lt_trans j.isLt (hkLt n h)⟩)
  let preMergeArr (n : ℕ) (h : 0 < L n) : Fin (C.q₁ n * L n + kStar n) →
      QProg (S.ℓ_ct n + W n) (W n) :=
    Fin.addCases (motive := fun _ => QProg (S.ℓ_ct n + W n) (W n))
      (repeatBlockFn (C.q₁ n) fun r => blockMerge n (postBlock n (C.preMerge n r)))
      (fun j : Fin (kStar n) =>
        absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) ⟨j.val, lt_trans j.isLt (hkLt n h)⟩)
  let C1 : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct S.ℓ_m S.ℓ_ct (fun _ => 1) :=
    { q₁ := fun n => if 0 < L n then C.q₁ n * L n + kStar n else 0
      q₂ := fun n => if 0 < L n then C.q₂ n * L n else 0
      polyQ₁ := ((C.polyQ₁.mul hL).add hL).mono_of_le fun n => by
        dsimp only; split_ifs with h
        · have := hkLt n h; omega
        · omega
      polyQ₂ := (C.polyQ₂.mul hL).mono_of_le fun n => by dsimp only; split_ifs <;> omega
      stateQ := W
      polyState := hL.add ((hL.mul S.polyCt).add C.polyState)
      initState := fun n => (packScratch (L n) (L n) (S.ℓ_ct n) (C.stateQ n)).eval.applyState
        (C.initState n)
      preStep := fun n i =>
        if h : 0 < L n then preStepArr n h (finCongr (by simp [h]) i)
        else Fin.elim0 (finCongr (by simp [h]) i)
      preMerge := fun n i =>
        if h : 0 < L n then preMergeArr n h (finCongr (by simp [h]) i)
        else Fin.elim0 (finCongr (by simp [h]) i)
      preFinish := fun n =>
        if h : 0 < L n then
          blockStep n (prepSingle n (C.preFinish n)) ⟨kStar n, hkLt n h⟩
        else (QProg.appendZero (W n) (S.ℓ_m n)).comp (QProg.swap (W n) (S.ℓ_m n))
      postInit := fun n =>
        if h : 0 < L n then
          ((absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) ⟨kStar n, hkLt n h⟩).comp
            (TwoPhaseOracleAdversary.compileRounds (L n - 1 - kStar n)
              (fun j => emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n + 1 + j.val, by have := hkLt n h; omega⟩)
              (fun j => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n + 1 + j.val, by have := hkLt n h; omega⟩)
              (fun _ => randOracleProg n))).comp
            (postBlock n (C.postInit n))
        else (QProg.swap (S.ℓ_ct n) (W n)).comp (QProg.traceRight (W n) (S.ℓ_ct n))
      postStep := fun n i =>
        if h : 0 < L n then
          (repeatBlockFn (C.q₂ n) fun r => blockStep n (prepSingle n (C.postStep n r)))
            (finCongr (by simp [h]) i)
        else Fin.elim0 (finCongr (by simp [h]) i)
      postMerge := fun n i =>
        if h : 0 < L n then
          (repeatBlockFn (C.q₂ n) fun r => blockMerge n (postBlock n (C.postMerge n r)))
            (finCongr (by simp [h]) i)
        else Fin.elim0 (finCongr (by simp [h]) i)
      postFinish := fun n =>
        (unpackScratch (L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp (C.postFinish n)
      polyCost := by
        let perBlock (n : ℕ) : ℕ :=
          12 * L n + 12 * (L n * S.ℓ_ct n) + 12 * C.stateQ n +
            L n * (5 * S.ℓ_m n + 2 * L n + 2 * (L n * S.ℓ_ct n) + 2 * C.stateQ n +
              6 * S.ℓ_ct n + 7)
        have hPB : PolynomiallyBounded perBlock := by
          have h1' : PolynomiallyBounded fun n =>
              12 * L n + 12 * (L n * S.ℓ_ct n) + 12 * C.stateQ n :=
            (((PolynomiallyBounded.const 12).mul hL).add
              ((PolynomiallyBounded.const 12).mul (hL.mul S.polyCt))).add
              ((PolynomiallyBounded.const 12).mul C.polyState)
          have h2' : PolynomiallyBounded fun n =>
              5 * S.ℓ_m n + 2 * L n + 2 * (L n * S.ℓ_ct n) + 2 * C.stateQ n +
                6 * S.ℓ_ct n + 7 :=
            ((((((PolynomiallyBounded.const 5).mul S.polyM).add
              ((PolynomiallyBounded.const 2).mul hL)).add
              ((PolynomiallyBounded.const 2).mul (hL.mul S.polyCt))).add
              ((PolynomiallyBounded.const 2).mul C.polyState)).add
              ((PolynomiallyBounded.const 6).mul S.polyCt)).add (PolynomiallyBounded.const 7)
          exact h1'.add (hL.mul h2')
        have hbound : PolynomiallyBounded fun n =>
            ((∑ i : Fin (C.q₁ n), ((C.preStep n i).cost + (C.preMerge n i).cost)) +
              (C.preFinish n).cost + (C.postInit n).cost +
              (∑ j : Fin (C.q₂ n), ((C.postStep n j).cost + (C.postMerge n j).cost)) +
              (C.postFinish n).cost) +
            (C.q₁ n + 1 + C.q₂ n) * perBlock n +
            (6 * L n + 6 * (L n * S.ℓ_ct n) + 4 * C.stateQ n + 2 * S.ℓ_m n + 2 * S.ℓ_ct n) :=
          (C.polyCost.add (((C.polyQ₁.add (PolynomiallyBounded.const 1)).add C.polyQ₂).mul hPB)).add
            ((((((PolynomiallyBounded.const 6).mul hL).add
              ((PolynomiallyBounded.const 6).mul (hL.mul S.polyCt))).add
              ((PolynomiallyBounded.const 4).mul C.polyState)).add
              ((PolynomiallyBounded.const 2).mul S.polyM)).add
              ((PolynomiallyBounded.const 2).mul S.polyCt))
        refine hbound.mono_of_le fun n => ?_
        have hprep_cost : ∀ stP : QProg (C.stateQ n) (L n + C.stateQ n),
            (prepSingle n stP).cost ≤
              stP.cost + (4 * L n + 5 * (L n * S.ℓ_ct n) + 3 * C.stateQ n) := by
          intro stP
          simp only [prepSingle, QProg.cost_comp, cost_unpackScratch, QProg.cost_onLeft,
            QProg.cost_dephase, cost_initBuf]
          omega
        have hpost_cost : ∀ mgP : QProg (L n * S.ℓ_ct n + C.stateQ n) (C.stateQ n),
            (postBlock n mgP).cost ≤
              mgP.cost + (5 * L n + 4 * (L n * S.ℓ_ct n) + 3 * C.stateQ n) := by
          intro mgP
          simp only [postBlock, QProg.cost_comp, cost_finishBuf, cost_packScratch]
          omega
        have hblock_cost : ∀ (prep post : QProg (W n) (W n)),
            (∑ j : Fin (L n), ((blockStep n prep j).cost + (blockMerge n post j).cost)) ≤
              prep.cost + post.cost +
              L n * (5 * S.ℓ_m n + 2 * L n + 2 * (L n * S.ℓ_ct n) + 2 * C.stateQ n +
                6 * S.ℓ_ct n + 7) := by
          intro prep post
          have hstep_sum : ∑ j : Fin (L n), (blockStep n prep j).cost ≤
              prep.cost + L n * (2 * S.ℓ_m n + L n + L n * S.ℓ_ct n + C.stateQ n + 3) := by
            have hle : ∀ j : Fin (L n), (blockStep n prep j).cost ≤
                (if j.val = 0 then prep.cost else 0) +
                (2 * S.ℓ_m n + L n + L n * S.ℓ_ct n + C.stateQ n + 3) := fun j => by
              have he := cost_emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n) j
              dsimp only [blockStep]
              split_ifs <;> first | (simp only [QProg.cost_comp]; omega) | omega
            calc ∑ j : Fin (L n), (blockStep n prep j).cost
                ≤ ∑ j : Fin (L n), ((if j.val = 0 then prep.cost else 0) +
                    (2 * S.ℓ_m n + L n + L n * S.ℓ_ct n + C.stateQ n + 3)) :=
                  Finset.sum_le_sum fun j _ => hle j
              _ = (∑ j : Fin (L n), (if j.val = 0 then prep.cost else 0)) +
                  L n * (2 * S.ℓ_m n + L n + L n * S.ℓ_ct n + C.stateQ n + 3) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul]
              _ ≤ prep.cost + L n * (2 * S.ℓ_m n + L n + L n * S.ℓ_ct n + C.stateQ n + 3) := by
                  refine Nat.add_le_add_right ?_ _
                  by_cases h0 : 0 < L n
                  · rw [Finset.sum_eq_single ⟨0, h0⟩]
                    · simp
                    · intro j _ hj; simp [show j.val ≠ 0 from fun hv => hj (Fin.ext hv)]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · have : (∑ j : Fin (L n), if j.val = 0 then prep.cost else 0) = 0 :=
                      Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
                    omega
          have hmerge_sum : ∑ j : Fin (L n), (blockMerge n post j).cost ≤
              post.cost + L n * (2 * S.ℓ_ct n + L n + L n * S.ℓ_ct n + C.stateQ n) := by
            have hle : ∀ j : Fin (L n), (blockMerge n post j).cost ≤
                (if j.val + 1 = L n then post.cost else 0) +
                (2 * S.ℓ_ct n + L n + L n * S.ℓ_ct n + C.stateQ n) := fun j => by
              have hm := cost_absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) j
              dsimp only [blockMerge]
              split_ifs <;> first | (simp only [QProg.cost_comp]; omega) | omega
            calc ∑ j : Fin (L n), (blockMerge n post j).cost
                ≤ ∑ j : Fin (L n), ((if j.val + 1 = L n then post.cost else 0) +
                    (2 * S.ℓ_ct n + L n + L n * S.ℓ_ct n + C.stateQ n)) :=
                  Finset.sum_le_sum fun j _ => hle j
              _ = (∑ j : Fin (L n), (if j.val + 1 = L n then post.cost else 0)) +
                  L n * (2 * S.ℓ_ct n + L n + L n * S.ℓ_ct n + C.stateQ n) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul]
              _ ≤ post.cost + L n * (2 * S.ℓ_ct n + L n + L n * S.ℓ_ct n + C.stateQ n) := by
                  refine Nat.add_le_add_right ?_ _
                  by_cases h0 : 0 < L n
                  · rw [Finset.sum_eq_single ⟨L n - 1, by omega⟩]
                    · have : L n - 1 + 1 = L n := by omega
                      simp [this]
                    · intro j _ hj
                      simp [show j.val + 1 ≠ L n from fun hv =>
                        hj (Fin.ext (show j.val = L n - 1 by omega))]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · have : (∑ j : Fin (L n), if j.val + 1 = L n then post.cost else 0) = 0 :=
                      Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
                    omega
          rw [Finset.sum_add_distrib]
          have hmul : L n * (2 * S.ℓ_m n + L n + L n * S.ℓ_ct n + C.stateQ n + 3) +
              L n * (2 * S.ℓ_ct n + L n + L n * S.ℓ_ct n + C.stateQ n) ≤
              L n * (5 * S.ℓ_m n + 2 * L n + 2 * (L n * S.ℓ_ct n) + 2 * C.stateQ n +
                6 * S.ℓ_ct n + 7) := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        have hfin_cost : ((unpackScratch (L n) (L n) (S.ℓ_ct n) (C.stateQ n)).comp
            (C.postFinish n)).cost =
            (C.postFinish n).cost + (3 * L n + 3 * (L n * S.ℓ_ct n) + 2 * C.stateQ n) := by
          simp only [QProg.cost_comp, cost_unpackScratch]; omega
        by_cases h : 0 < L n
        · have hk := hkLt n h
          have hq1 : (if 0 < L n then C.q₁ n * L n + kStar n else 0) = C.q₁ n * L n + kStar n := by
            simp [h]
          have hq2 : (if 0 < L n then C.q₂ n * L n else 0) = C.q₂ n * L n := by simp [h]
          have hpre_split :
              (∑ i : Fin (if 0 < L n then C.q₁ n * L n + kStar n else 0),
                ((if h' : 0 < L n then preStepArr n h' (finCongr (by simp [h']) i)
                  else Fin.elim0 (finCongr (by simp [h']) i)).cost +
                 (if h' : 0 < L n then preMergeArr n h' (finCongr (by simp [h']) i)
                  else Fin.elim0 (finCongr (by simp [h']) i)).cost)) =
              (∑ r : Fin (C.q₁ n), ∑ j : Fin (L n),
                ((blockStep n (prepSingle n (C.preStep n r)) j).cost +
                 (blockMerge n (postBlock n (C.preMerge n r)) j).cost)) +
              (∑ j : Fin (kStar n),
                ((blockStep n (prepSingle n (C.preFinish n)) ⟨j.val, lt_trans j.isLt hk⟩).cost +
                 (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                   ⟨j.val, lt_trans j.isLt hk⟩).cost)) := by
            rw [← (finCongr hq1.symm).sum_comp]
            simp only [h, ↓reduceDIte, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, preStepArr,
              preMergeArr, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
            congr 1
            simp_rw [Finset.sum_add_distrib, sum_repeatBlockFn]
          have hpost_split :
              (∑ i : Fin (if 0 < L n then C.q₂ n * L n else 0),
                ((if h' : 0 < L n then
                    (repeatBlockFn (C.q₂ n) fun r => blockStep n (prepSingle n (C.postStep n r)))
                      (finCongr (by simp [h']) i)
                  else Fin.elim0 (finCongr (by simp [h']) i)).cost +
                 (if h' : 0 < L n then
                    (repeatBlockFn (C.q₂ n) fun r => blockMerge n (postBlock n (C.postMerge n r)))
                      (finCongr (by simp [h']) i)
                  else Fin.elim0 (finCongr (by simp [h']) i)).cost)) =
              ∑ r : Fin (C.q₂ n), ∑ j : Fin (L n),
                ((blockStep n (prepSingle n (C.postStep n r)) j).cost +
                 (blockMerge n (postBlock n (C.postMerge n r)) j).cost) := by
            rw [← (finCongr hq2.symm).sum_comp]
            simp only [h, ↓reduceDIte, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
            simp_rw [Finset.sum_add_distrib, sum_repeatBlockFn]
          have h1sum : (∑ r : Fin (C.q₁ n), ∑ j : Fin (L n),
                ((blockStep n (prepSingle n (C.preStep n r)) j).cost +
                 (blockMerge n (postBlock n (C.preMerge n r)) j).cost)) ≤
              (∑ r : Fin (C.q₁ n), ((C.preStep n r).cost + (C.preMerge n r).cost)) +
                C.q₁ n * perBlock n := by
            calc ∑ r : Fin (C.q₁ n), _
                ≤ ∑ r : Fin (C.q₁ n),
                    (((C.preStep n r).cost + (C.preMerge n r).cost) + perBlock n) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  have hb := hblock_cost (prepSingle n (C.preStep n r))
                    (postBlock n (C.preMerge n r))
                  have hs := hprep_cost (C.preStep n r)
                  have hm := hpost_cost (C.preMerge n r)
                  dsimp only [perBlock]; omega
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          have h3sum : (∑ r : Fin (C.q₂ n), ∑ j : Fin (L n),
                ((blockStep n (prepSingle n (C.postStep n r)) j).cost +
                 (blockMerge n (postBlock n (C.postMerge n r)) j).cost)) ≤
              (∑ r : Fin (C.q₂ n), ((C.postStep n r).cost + (C.postMerge n r).cost)) +
                C.q₂ n * perBlock n := by
            calc ∑ r : Fin (C.q₂ n), _
                ≤ ∑ r : Fin (C.q₂ n),
                    (((C.postStep n r).cost + (C.postMerge n r).cost) + perBlock n) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  have hb := hblock_cost (prepSingle n (C.postStep n r))
                    (postBlock n (C.postMerge n r))
                  have hs := hprep_cost (C.postStep n r)
                  have hm := hpost_cost (C.postMerge n r)
                  dsimp only [perBlock]; omega
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          -- Bound the challenge block: `kStar` pre-rounds, `1` challenge, `L - 1 - kStar` compiled.
          have hrand_cost : (randOracleProg n).cost ≤ 2 * S.ℓ_m n + 4 * S.ℓ_ct n + 4 := by
            simp only [randOracleProg, QProg.cost_comp, QProg.cost_discard]
            have := QProg.cost_prepareMaxMixed (S.ℓ_ct n)
            omega
          let perBit (n : ℕ) : ℕ :=
            5 * S.ℓ_m n + 2 * L n + 2 * (L n * S.ℓ_ct n) + 2 * C.stateQ n + 6 * S.ℓ_ct n + 7
          have hchal_pre : (∑ j : Fin (kStar n),
                ((blockStep n (prepSingle n (C.preFinish n)) ⟨j.val, lt_trans j.isLt hk⟩).cost +
                 (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                   ⟨j.val, lt_trans j.isLt hk⟩).cost)) +
              (blockStep n (prepSingle n (C.preFinish n)) ⟨kStar n, hk⟩).cost +
              (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) ⟨kStar n, hk⟩).cost ≤
              (prepSingle n (C.preFinish n)).cost + (kStar n + 1) * perBit n := by
            have hle_j : ∀ j : Fin (kStar n),
                ((blockStep n (prepSingle n (C.preFinish n)) ⟨j.val, lt_trans j.isLt hk⟩).cost +
                 (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                   ⟨j.val, lt_trans j.isLt hk⟩).cost) ≤
                (if j.val = 0 then (prepSingle n (C.preFinish n)).cost else 0) + perBit n := by
              intro j
              have he := cost_emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                ⟨j.val, lt_trans j.isLt hk⟩
              have hm := cost_absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                ⟨j.val, lt_trans j.isLt hk⟩
              dsimp only [blockStep, perBit]
              split_ifs <;> first | (simp only [QProg.cost_comp]; omega) | omega
            have hsum_k : (∑ j : Fin (kStar n),
                ((blockStep n (prepSingle n (C.preFinish n)) ⟨j.val, lt_trans j.isLt hk⟩).cost +
                 (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                   ⟨j.val, lt_trans j.isLt hk⟩).cost)) ≤
                (∑ j : Fin (kStar n),
                  if j.val = 0 then (prepSingle n (C.preFinish n)).cost else 0) +
                kStar n * perBit n := by
              calc ∑ j : Fin (kStar n), _
                  ≤ ∑ j : Fin (kStar n),
                      ((if j.val = 0 then (prepSingle n (C.preFinish n)).cost else 0) + perBit n) :=
                    Finset.sum_le_sum fun j _ => hle_j j
                _ = _ := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, smul_eq_mul]
            have he_k := cost_emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
              ⟨kStar n, hk⟩
            have hm_k := cost_absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) ⟨kStar n, hk⟩
            have hstep_le : (emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n, hk⟩).cost +
                (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) ⟨kStar n, hk⟩).cost ≤
                perBit n := by
              dsimp only [perBit]; omega
            have hm1 : (kStar n + 1) * perBit n = kStar n * perBit n + perBit n := by ring
            by_cases hk0 : kStar n = 0
            · have hzero : (∑ j : Fin (kStar n),
                  if j.val = 0 then (prepSingle n (C.preFinish n)).cost else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
              have hlast : (blockStep n (prepSingle n (C.preFinish n)) ⟨kStar n, hk⟩).cost =
                  (prepSingle n (C.preFinish n)).cost +
                  (emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                    ⟨kStar n, hk⟩).cost := by
                dsimp only [blockStep]; simp only [hk0, ↓reduceIte, QProg.cost_comp]
              omega
            · have hkpos : 0 < kStar n := by omega
              have hzero : (∑ j : Fin (kStar n),
                  if j.val = 0 then (prepSingle n (C.preFinish n)).cost else 0) =
                  (prepSingle n (C.preFinish n)).cost := by
                rw [Finset.sum_eq_single ⟨0, hkpos⟩]
                · simp
                · intro j _ hj; simp [show j.val ≠ 0 from fun hv => hj (Fin.ext hv)]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              have hlast : (blockStep n (prepSingle n (C.preFinish n)) ⟨kStar n, hk⟩).cost =
                  (emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                    ⟨kStar n, hk⟩).cost := by
                dsimp only [blockStep]; simp only [hk0, ↓reduceIte]
              omega
          have hchal_comp : (TwoPhaseOracleAdversary.compileRounds (L n - 1 - kStar n)
              (fun j => emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n + 1 + j.val, by omega⟩)
              (fun j => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n + 1 + j.val, by omega⟩)
              (fun _ => randOracleProg n)).cost ≤ (L n - 1 - kStar n) * perBit n := by
            rw [TwoPhaseOracleAdversary.cost_compileRounds]
            calc ∑ j : Fin (L n - 1 - kStar n), _
                ≤ ∑ _j : Fin (L n - 1 - kStar n), perBit n := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have he := cost_emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                    ⟨kStar n + 1 + j.val, by omega⟩
                  have hm := cost_absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                    ⟨kStar n + 1 + j.val, by omega⟩
                  dsimp only [perBit]; omega
              _ = (L n - 1 - kStar n) * perBit n := by simp
          have hLmul : (kStar n + 1) * perBit n + (L n - 1 - kStar n) * perBit n =
              L n * perBit n := by
            rw [← Nat.add_mul]; congr 1; omega
          have hdist : (C.q₁ n + 1 + C.q₂ n) * perBlock n =
              C.q₁ n * perBlock n + perBlock n + C.q₂ n * perBlock n := by ring
          have hps := hprep_cost (C.preFinish n)
          have hpo := hpost_cost (C.postInit n)
          rw [hpre_split, hpost_split, hfin_cost]
          simp only [h, ↓reduceDIte, QProg.cost_comp]
          dsimp only [perBlock, perBit] at hLmul hchal_pre hchal_comp hdist h1sum h3sum ⊢
          omega
        · rw [Finset.sum_eq_zero (fun i _ => by have hi := i.isLt; simp [h] at hi),
            Finset.sum_eq_zero (fun i _ => by have hi := i.isLt; simp [h] at hi), hfin_cost]
          simp only [h, ↓reduceDIte, QProg.cost_comp, QProg.cost_appendZero, QProg.cost_swap,
            QProg.cost_traceRight]
          dsimp only [W]; omega }
  obtain ⟨ε₀, hε₀, hb₀⟩ := hpr.distinguish_negligible C1
  refine ⟨fun n => (L n : ℝ≥0) * ε₀ n, hε₀.polynomiallyBounded_mul hL, fun n => ?_⟩
  rw [prProb_eq_half_add (S.repeatBits h1 L hL) C n]
  change 1 / 2 +
      ((∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          ((S.repeatBits h1 L hL).genDist n p).toReal *
            (measureFirstBit (by omega)
              (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
                (fun _ => maxMixedQubits (L n * S.ℓ_ct n))) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
          ((S.repeatBits h1 L hL).genDist n p).toReal *
            (measureFirstBit (by omega)
              (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
                (fun m => (S.repeatBits h1 L hL).encState n p.1 m)) true).toReal)) / 2 ≤
    1 / 2 + (((L n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ)
  have hL_hyb : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
        ((S.repeatBits h1 L hL).genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
            (fun m => (S.repeatBits h1 L hL).encState n p.1 m)) true).toReal) =
      hybVal n (L n) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [repeatBits_genDist]
    have hEq : (fun m : Fin (L n) → Bool => (S.repeatBits h1 L hL).encState n p.1 m) =
        chalHyb n (L n) p.1 := by
      funext m; rw [repeatBits_encState]
      congr 1; funext i; simp [i.isLt]
    rw [hEq]
    rfl
  have h0_hyb : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool),
        ((S.repeatBits h1 L hL).genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n ((S.repeatBits h1 L hL).encState n p.1)
            (fun _ => maxMixedQubits (L n * S.ℓ_ct n))) true).toReal) =
      hybVal n 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [repeatBits_genDist]
    have hEq : (fun _ : Fin (L n) → Bool => maxMixedQubits (L n * S.ℓ_ct n)) =
        chalHyb n 0 p.1 := by
      funext m; rw [maxMixedQubits_eq_foldTensorStates]; rfl
    rw [hEq]
    rfl
  rw [hL_hyb, h0_hyb]
  by_cases hLpos : 0 < L n
  · have hk := hkLt n hLpos
    have hsplit : kStar n + 1 + (L n - 1 - kStar n) = L n := by omega
    have hC1_eq : ∀ (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool),
        C1.runTwoPhase n (S.encState n ek)
          (if b then S.encState n ek else fun _ => maxMixedQubits (S.ℓ_ct n)) =
        C.runTwoPhase n ((S.repeatBits h1 L hL).encState n ek)
          (chalHyb n (if b then kStar n + 1 else kStar n) ek) := by
      intro ek b
      let pack : QubitState (C.stateQ n) → QubitState (W n) :=
        fun ρ => (packScratch (L n) (L n) (S.ℓ_ct n) (C.stateQ n)).eval.applyState ρ
      have hunpack_pack : ∀ ρ : QubitState (C.stateQ n),
          (unpackScratch (L n) (L n) (S.ℓ_ct n) (C.stateQ n)).eval.applyState (pack ρ) = ρ :=
        fun ρ => by
          dsimp only [pack]; rw [eval_packScratch_applyState, eval_unpackScratch_joinState]
      have hsingle_block : ∀ (stP : QProg (C.stateQ n) (L n + C.stateQ n))
          (mgP : QProg (L n * S.ℓ_ct n + C.stateQ n) (C.stateQ n))
          (ρ : QubitState (C.stateQ n)),
          TwoPhaseOracleAdversary.runRounds (L n)
              (blockStep n (prepSingle n stP)) (blockMerge n (postBlock n mgP))
              (fun _ => S.encState n ek) (pack ρ) =
            pack (mgP.eval.applyState
              ((classicalOracleStep (stateQ := C.stateQ n)
                ((S.repeatBits h1 L hL).encState n ek)).applyState (stP.eval.applyState ρ))) := by
        intro stP mgP ρ
        rw [runRounds_sandwich hLpos]
        simp only [prepSingle, postBlock, QProg.eval_comp, CPTPChannel.comp_applyState,
          hunpack_pack]
        rw [singleBitBlock_eq (h1 n) (fun _ => S.encState n ek)]
        have hO : (fun x : Fin (L n) → Bool =>
            foldTensorStates (L n) fun j => S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (x j))) =
            (S.repeatBits h1 L hL).encState n ek :=
          funext fun x => (repeatBits_encState S h1 L hL n ek x).symm
        rw [hO]
        rfl
      -- Challenge block decomposition at `kStar n`:
      let Ochal : Fin (L n) → (Fin (S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n) := fun i m =>
        if i.val < (if b then kStar n + 1 else kStar n) then S.encState n ek m
        else maxMixedQubits (S.ℓ_ct n)
      have hchal_full : ∀ ρ : QubitState (C.stateQ n),
          ((postBlock n (C.postInit n)).eval.applyState
            (TwoPhaseOracleAdversary.runRounds (L n - 1 - kStar n)
              (fun j => emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n + 1 + j.val, by omega⟩)
              (fun j => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n + 1 + j.val, by omega⟩)
              (fun _ _ => maxMixedQubits (S.ℓ_ct n))
              ((absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) ⟨kStar n, hk⟩).eval.applyState
                ((classicalOracleStep (stateQ := W n)
                  (if b then S.encState n ek else fun _ => maxMixedQubits (S.ℓ_ct n))).applyState
                  ((blockStep n (prepSingle n (C.preFinish n)) ⟨kStar n, hk⟩).eval.applyState
                    (TwoPhaseOracleAdversary.runRounds (kStar n)
                      (fun j => blockStep n (prepSingle n (C.preFinish n))
                        ⟨j.val, lt_trans j.isLt hk⟩)
                      (fun j => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                        ⟨j.val, lt_trans j.isLt hk⟩)
                      (fun _ => S.encState n ek) (pack ρ))))))) =
          pack ((C.postInit n).eval.applyState
            ((classicalOracleStep (stateQ := C.stateQ n)
              (chalHyb n (if b then kStar n + 1 else kStar n) ek)).applyState
              ((C.preFinish n).eval.applyState ρ))) := by
        intro ρ
        have hstep_full :
            TwoPhaseOracleAdversary.runRounds (L n)
              (blockStep n (prepSingle n (C.preFinish n)))
              (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)) Ochal (pack ρ) =
            TwoPhaseOracleAdversary.runRounds (L n)
              (emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n))
              (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)) Ochal
              ((prepSingle n (C.preFinish n)).eval.applyState (pack ρ)) := by
          have hsw := runRounds_sandwich hLpos (prepSingle n (C.preFinish n)) (QProg.id (W n))
            (emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n))
            (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)) Ochal (pack ρ)
          have hrun_congr_eval : ∀ (k : ℕ)
              (stP : Fin k → QProg (W n) (S.ℓ_m n + W n))
              (mg₁ mg₂ : Fin k → QProg (S.ℓ_ct n + W n) (W n))
              (O : Fin k → (Fin (S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
              (hmg : ∀ j, (mg₁ j).eval = (mg₂ j).eval) (σ : QubitState (W n)),
              TwoPhaseOracleAdversary.runRounds k stP mg₁ O σ =
                TwoPhaseOracleAdversary.runRounds k stP mg₂ O σ := by
            intro k stP mg₁ mg₂ O hmg σ
            induction k with
            | zero =>
              rw [TwoPhaseOracleAdversary.runRounds_zero, TwoPhaseOracleAdversary.runRounds_zero]
            | succ k ih =>
              rw [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_succ,
                hmg (Fin.last k), ih (fun j => stP j.castSucc) (fun j => mg₁ j.castSucc)
                  (fun j => mg₂ j.castSucc) (fun j => O j.castSucc) (fun j => hmg j.castSucc)]
          have haux : TwoPhaseOracleAdversary.runRounds (L n)
              (blockStep n (prepSingle n (C.preFinish n)))
              (fun j : Fin (L n) => if j.val + 1 = L n then
                (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) j).comp (QProg.id (W n))
                else absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) j) Ochal (pack ρ) =
              TwoPhaseOracleAdversary.runRounds (L n)
                (blockStep n (prepSingle n (C.preFinish n)))
                (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)) Ochal (pack ρ) :=
            hrun_congr_eval (L n) _ _ _ Ochal (fun j => by
              split_ifs
              · rw [QProg.eval_comp, QProg.eval_id, CPTPChannel.id_comp]
              · rfl) (pack ρ)
          rw [← haux]
          simpa [QProg.eval_id, CPTPChannel.id_applyState, blockStep] using hsw
        have hLHS_eq :
            TwoPhaseOracleAdversary.runRounds (L n - 1 - kStar n)
              (fun j => emitSingleBitStep (L n) (S.ℓ_m n) (h1 n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n + 1 + j.val, by omega⟩)
              (fun j => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                ⟨kStar n + 1 + j.val, by omega⟩)
              (fun _ _ => maxMixedQubits (S.ℓ_ct n))
              ((absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) ⟨kStar n, hk⟩).eval.applyState
                ((classicalOracleStep (stateQ := W n)
                  (if b then S.encState n ek else fun _ => maxMixedQubits (S.ℓ_ct n))).applyState
                  ((blockStep n (prepSingle n (C.preFinish n)) ⟨kStar n, hk⟩).eval.applyState
                    (TwoPhaseOracleAdversary.runRounds (kStar n)
                      (fun j => blockStep n (prepSingle n (C.preFinish n))
                        ⟨j.val, lt_trans j.isLt hk⟩)
                      (fun j => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                        ⟨j.val, lt_trans j.isLt hk⟩)
                      (fun _ => S.encState n ek) (pack ρ))))) =
            TwoPhaseOracleAdversary.runRounds (L n)
              (blockStep n (prepSingle n (C.preFinish n)))
              (absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)) Ochal (pack ρ) := by
          symm
          rw [MultiQueryAdversary.runRounds_congr_len hsplit.symm _ _ _
            (fun i => blockStep n (prepSingle n (C.preFinish n)) (finCongr hsplit i))
            (fun i => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n) (finCongr hsplit i))
            (fun i => Ochal (finCongr hsplit i))
            (fun i => by simp) (fun i => by simp) (fun i => by simp)]
          rw [MultiQueryAdversary.runRounds_split (kStar n) (L n - 1 - kStar n)]
          have hpre_k : TwoPhaseOracleAdversary.runRounds (kStar n)
                (fun i => blockStep n (prepSingle n (C.preFinish n))
                  (finCongr hsplit ⟨i.val, by omega⟩))
                (fun i => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                  (finCongr hsplit ⟨i.val, by omega⟩))
                (fun i => Ochal (finCongr hsplit ⟨i.val, by omega⟩)) (pack ρ) =
              TwoPhaseOracleAdversary.runRounds (kStar n)
                (fun j => blockStep n (prepSingle n (C.preFinish n)) ⟨j.val, lt_trans j.isLt hk⟩)
                (fun j => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
                  ⟨j.val, lt_trans j.isLt hk⟩)
                (fun _ => S.encState n ek) (pack ρ) := by
            refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
              (fun _ => rfl) (fun _ => rfl) (fun i => ?_) _
            funext m; simp only [Ochal, finCongr_apply, Fin.val_cast]
            have hlt : i.val < (if b then kStar n + 1 else kStar n) := by
              cases b <;> simp
            simp only [hlt, ↓reduceIte]
          have hmid_k : Ochal (finCongr hsplit ⟨kStar n, by omega⟩) =
              (if b then S.encState n ek else fun _ => maxMixedQubits (S.ℓ_ct n)) := by
            funext m; cases b <;> simp [Ochal]
          rw [hpre_k, hmid_k]
          refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
            (fun j => by
              dsimp only [blockStep]; simp)
            (fun _ => rfl)
            (fun j => by
              funext m; simp only [Ochal, finCongr_apply, Fin.val_cast]
              have hge : ¬(kStar n + 1 + j.val < (if b then kStar n + 1 else kStar n)) := by
                cases b <;> simp <;> omega
              simp only [hge, ↓reduceIte]) _
        rw [hLHS_eq, hstep_full]
        simp only [prepSingle, postBlock, QProg.eval_comp, CPTPChannel.comp_applyState,
          hunpack_pack]
        rw [singleBitBlock_eq (h1 n) Ochal]
      refine Eq.trans ?_
        ((TwoPhaseOracleAdversary.runTwoPhase_eq C n _ _).trans
          (TwoPhaseOracleAdversary.runTwoPhaseSeq_eq C n _ _ _)).symm
      rw [TwoPhaseOracleAdversary.runTwoPhase_eq C1, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq C1]
      simp only [C1, hLpos, ↓reduceDIte, QProg.eval_comp, CPTPChannel.comp_applyState]
      rw [TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _
        (fun _ _ => maxMixedQubits (S.ℓ_ct n)) (fun _ m => hrand_eval n m)]
      have hq1 : (if 0 < L n then C.q₁ n * L n + kStar n else 0) = C.q₁ n * L n + kStar n := by
        simp [hLpos]
      have hq2 : (if 0 < L n then C.q₂ n * L n else 0) = C.q₂ n * L n := by simp [hLpos]
      have hpre_all : TwoPhaseOracleAdversary.runRounds
            (if 0 < L n then C.q₁ n * L n + kStar n else 0)
            (fun i => preStepArr n hLpos (finCongr hq1 i))
            (fun i => preMergeArr n hLpos (finCongr hq1 i))
            (fun _ => S.encState n ek) (pack (C.initState n)) =
          TwoPhaseOracleAdversary.runRounds (kStar n)
            (fun j => blockStep n (prepSingle n (C.preFinish n)) ⟨j.val, lt_trans j.isLt hk⟩)
            (fun j => absorbSlotMerge (L n) (L n) (S.ℓ_ct n) (C.stateQ n)
              ⟨j.val, lt_trans j.isLt hk⟩)
            (fun _ => S.encState n ek)
            (pack (TwoPhaseOracleAdversary.runRounds (C.q₁ n) (C.preStep n) (C.preMerge n)
              (fun _ => (S.repeatBits h1 L hL).encState n ek) (C.initState n))) := by
        rw [MultiQueryAdversary.runRounds_congr_len hq1 _ _ _
          (preStepArr n hLpos) (preMergeArr n hLpos)
          (Fin.addCases (motive := fun _ => (Fin (S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
            (repeatBlockFn (C.q₁ n) fun _ _ => S.encState n ek)
            (fun _ => S.encState n ek))
          (fun _ => rfl) (fun _ => rfl)
          (fun i => by
            refine Fin.addCases
              (motive := fun j => S.encState n ek = Fin.addCases
                (motive := fun _ => (Fin (S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
                (repeatBlockFn (C.q₁ n) fun _ _ => S.encState n ek)
                (fun _ => S.encState n ek) j)
              (fun u => by
                simpa [Fin.addCases_left] using
                  (repeatBlockFn_const (C.q₁ n) (S.encState n ek) u).symm)
              (fun _ => by simp) (finCongr hq1 i)) _]
        dsimp only [preStepArr, preMergeArr]
        rw [runRounds_add]
        rw [runRounds_repeatBlock (C.q₁ n) pack _ _ _ (C.preStep n) (C.preMerge n)
          (fun _ => (S.repeatBits h1 L hL).encState n ek)
          (fun r ρ => hsingle_block (C.preStep n r) (C.preMerge n r) ρ)]
      have hpost_all : ∀ ρ : QubitState (C.stateQ n),
          TwoPhaseOracleAdversary.runRounds (if 0 < L n then C.q₂ n * L n else 0)
            (fun i => (repeatBlockFn (C.q₂ n) fun r => blockStep n (prepSingle n (C.postStep n r)))
              (finCongr hq2 i))
            (fun i => (repeatBlockFn (C.q₂ n) fun r => blockMerge n (postBlock n (C.postMerge n r)))
              (finCongr hq2 i))
            (fun _ => S.encState n ek) (pack ρ) =
          pack (TwoPhaseOracleAdversary.runRounds (C.q₂ n) (C.postStep n) (C.postMerge n)
            (fun _ => (S.repeatBits h1 L hL).encState n ek) ρ) := by
        intro ρ
        rw [MultiQueryAdversary.runRounds_congr_len hq2 _ _ _
          (repeatBlockFn (C.q₂ n) fun r => blockStep n (prepSingle n (C.postStep n r)))
          (repeatBlockFn (C.q₂ n) fun r => blockMerge n (postBlock n (C.postMerge n r)))
          (repeatBlockFn (C.q₂ n) fun _ _ => S.encState n ek)
          (fun _ => rfl) (fun _ => rfl)
          (fun i => (repeatBlockFn_const (C.q₂ n) (S.encState n ek) (finCongr hq2 i)).symm) _]
        exact runRounds_repeatBlock (C.q₂ n) pack _ _ _ (C.postStep n) (C.postMerge n)
          (fun _ => (S.repeatBits h1 L hL).encState n ek)
          (fun r σ => hsingle_block (C.postStep n r) (C.postMerge n r) σ) ρ
      rw [hpre_all, hchal_full, hpost_all, hunpack_pack]
    have hstep_bd : |hybVal n (kStar n + 1) - hybVal n (kStar n)| ≤ (ε₀ n : ℝ) := by
      have h1 := hb₀ n
      have hT : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C1.runTwoPhase n (S.encState n p.1)
            (fun m => S.encState n p.1 m)) true).toReal) = hybVal n (kStar n + 1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have := hC1_eq p.1 true
        simp only [ite_true] at this
        rw [this]
      have hF : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C1.runTwoPhase n (S.encState n p.1)
            (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal) = hybVal n (kStar n) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have := hC1_eq p.1 false
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [this]
      rw [← hT, ← hF]; exact h1
    have htot : |hybVal n (L n) - hybVal n 0| ≤ (((L n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := by
      calc |hybVal n (L n) - hybVal n 0|
          ≤ (L n : ℝ) * |hybVal n (kStar n + 1) - hybVal n (kStar n)| := hkBd n
        _ ≤ (L n : ℝ) * (ε₀ n : ℝ) := mul_le_mul_of_nonneg_left hstep_bd (Nat.cast_nonneg _)
        _ = (((L n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := by push_cast; rfl
    have hle := (abs_le.mp htot).1
    have hnn : (0 : ℝ) ≤ (((L n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    linarith
  · have hL0 : L n = 0 := by omega
    rw [hL0]
    simp only [sub_self, zero_div, add_zero]
    have hnn : (0 : ℝ) ≤ (((0 : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    linarith

end QuantumEncScheme

end

end Papers.arxiv_2605_27647
