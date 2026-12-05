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

public import Papers.arxiv_2605_27647.SlotWrapGadgets
import Papers.arxiv_2605_27647.RepeatBitsSecurity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Expanded Scheme Security — Step B (IND-CPA Slot Hybrid)

This module proves **Step B** of the security reduction for Construction 1
(`main.tex` Theorem 3.7, `thm:expansion`, L593–596): replacing every inactive ciphertext slot
`ct_{i, 1 - dk¹_i}` from `Enc^re(ek_{i, 1 - dk¹_i}, 0)` to
`Enc^re(ek_{i, 1 - dk¹_i}, lab_{i, 1 - dk¹_i})` across all pre-challenge, challenge, and
post-challenge queries changes the adversary's winning probability by a negligible amount.

## Main definitions

* `allRealEncOracle`, `allRealChalCt`, `allRealWinProb`: the all-real two-label game matching the
  one-time adversary `C¹` (`main.tex` L560–591).

## Main results

* `abs_hybWinProb_sub_allRealWinProb_le_negl`: Step B of Theorem 3.7 (`main.tex` L595–596), proved
  by an `ℓ_dk¹(λ)`-step slot hybrid via `SlotHybridCompiler.slotHybridAdv`, `SlotWrapGadgets`, and
  `IsReusableINDCPA.multiChallenge_negligible` for `expLabScheme`.

## References

* J. Bartusek and E. Goldin, *A Note on Boosting Uncloneable Encryption in Microcrypt*,
  arXiv:2605.27647, Section 3 (Theorem 3.7, L593–596).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### All-Real Two-Label Game (`main.tex` L560–596) -/

/-- All-real encryption oracle for `C¹` (`main.tex` L565–571): encodes `C[m](0)` with both labels
and encrypts BOTH labels `(lab_{i, false}, lab_{i, true})` under `(ek_{i, false}, ek_{i, true})`. -/
@[expose]
noncomputable def allRealEncOracle (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (m : Fin (ℓ_m n) → Bool) :
    QubitState ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n) :=
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  (hybWrapProg S_lab n (S1.ℓ_dk n) prefW ekPairs (fun _ => false) (S1.ℓ_dk n)).eval.applyState
    ((D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
      (joinState (basisState m) (zeroState (S1.ℓ_ct n))))

/-- Pointwise evaluation of `allRealEncOracle`. -/
theorem allRealEncOracle_apply (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (m : Fin (ℓ_m n) → Bool) :
    allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs m =
      (hybWrapProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
          (expPrefixW S1 h1_m D ℓ_m n) ekPairs (fun _ => false) (S1.ℓ_dk n)).eval.applyState
        ((D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
          (joinState (basisState m) (zeroState (S1.ℓ_ct n)))) := rfl

/-- All-real single-copy challenge ciphertext for `C¹` (`main.tex` L576–586): encodes
`D[m_0, m_1](Enc^1(ek¹, b))` with both labels and encrypts BOTH labels under `ekPairs`. -/
@[expose]
noncomputable def allRealChalCt (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ek1 : Fin (S1.ℓ_ek n) → Bool)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (b : Bool) (mm : Fin (ℓ_m n + ℓ_m n) → Bool) :
    QubitState ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n) :=
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  have hsz : D.hatCLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
        (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_ct n * D.qLabQ n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_dk n * (D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
          D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) =
      prefW + S1.ℓ_dk n * (S_lab.ℓ_m n + S_lab.ℓ_m n) := by
    change _ = (D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) +
        S1.ℓ_dk n * (D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
          D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n))
    rw [fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]
  (hybWrapProg S_lab n (S1.ℓ_dk n) prefW ekPairs (fun _ => false) (S1.ℓ_dk n)).eval.applyState
    (reindexState (bitEquiv (finCongr hsz))
      ((D.encodeBothLabelsProg n (decSelectTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState mm)
          (S1.encState n ek1 (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => b))))))

/-- Pointwise evaluation of `allRealChalCt`. -/
theorem allRealChalCt_apply (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ek1 : Fin (S1.ℓ_ek n) → Bool)
    (ekPairs : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (b : Bool) (mm : Fin (ℓ_m n + ℓ_m n) → Bool)
    (hsz : D.hatCLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_ct n * D.qLabQ n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_dk n * (D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
          D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) =
      expPrefixW S1 h1_m D ℓ_m n +
        S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n +
          (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n)) :
    allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n ek1 ekPairs b mm =
      (hybWrapProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
          (expPrefixW S1 h1_m D ℓ_m n) ekPairs (fun _ => false) (S1.ℓ_dk n)).eval.applyState
        (reindexState (bitEquiv (finCongr hsz))
          ((D.encodeBothLabelsProg n (decSelectTemplate S1 h1_m ℓ_m n)).eval.applyState
            (joinState (basisState mm)
              (S1.encState n ek1
                (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => b)))))) := rfl

/-- Winning probability of `adv` in the all-real two-label game (`main.tex` L560–596). -/
@[expose]
noncomputable def allRealWinProb (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) {t t' : ℕ → ℕ} (hℓm : PolynomiallyBounded ℓ_m)
    (adv : CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t') (n : ℕ) : ℝ :=
  ∑ ω : ((Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool)) ×
        (Fin (S1.ℓ_dk n) →
          ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
          ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))),
    (pairPMF (S1.genDist n)
      (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n))) ω).toReal *
    (let K := expandedKeyMap S1 S_re n ω.1 ω.2
     let ekPairs := fun i => ((ω.2 i).1.1, (ω.2 i).2.1)
     (1 / 2 : ℝ) * piratesWinProb adv n K.2 false
        (adv.C.runTwoPhase n (allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs)
          (fun mm => tensorPowQubits (t n)
            (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n ω.1.1 ekPairs false mm))) +
     (1 / 2 : ℝ) * piratesWinProb adv n K.2 true
        (adv.C.runTwoPhase n (allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs)
          (fun mm => tensorPowQubits (t n)
            (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n ω.1.1 ekPairs true mm))))

/-- Explicit key-sum expansion of `allRealWinProb`. -/
theorem allRealWinProb_sum (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) {t t' : ℕ → ℕ} (hℓm : PolynomiallyBounded ℓ_m)
    (adv : CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t') (n : ℕ) :
    allRealWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n =
      ∑ ω : ((Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool)) ×
            (Fin (S1.ℓ_dk n) →
              ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
              ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))),
        (pairPMF (S1.genDist n)
          (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n))) ω).toReal *
        (let K := expandedKeyMap S1 S_re n ω.1 ω.2
         let ekPairs := fun i => ((ω.2 i).1.1, (ω.2 i).2.1)
         (1 / 2 : ℝ) * piratesWinProb adv n K.2 false
            (adv.C.runTwoPhase n (allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs)
              (fun mm => tensorPowQubits (t n)
                (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n ω.1.1 ekPairs false mm))) +
         (1 / 2 : ℝ) * piratesWinProb adv n K.2 true
            (adv.C.runTwoPhase n (allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs)
              (fun mm => tensorPowQubits (t n)
                (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n ω.1.1 ekPairs true mm)))) := rfl

/-- Replace the inactive key `(if dk1 j then (keys j).1 else (keys j).2)` at slot `j` by `kStar`.
-/
private def updateInactiveKey {α : Type*} {ℓ : ℕ} (dk1 : Fin ℓ → Bool) (j : Fin ℓ)
    (keys : Fin ℓ → α × α) (kStar : α) : Fin ℓ → α × α :=
  Function.update keys j (if dk1 j then (kStar, (keys j).2) else ((keys j).1, kStar))

/-- Involution-based marginalization of the inactive key at slot `j` under `prodPMF (pairPMF μ μ)`.
-/
private theorem sum_prodPMF_pairPMF_updateInactive {α : Type*} [Fintype α]
    {ℓ : ℕ} (μ : PMF α) (dk1 : Fin ℓ → Bool) (j : Fin ℓ) (F : (Fin ℓ → α × α) → ℝ) :
    ∑ keys : Fin ℓ → α × α, (prodPMF (pairPMF μ μ) keys).toReal * F keys =
      ∑ keys : Fin ℓ → α × α, (prodPMF (pairPMF μ μ) keys).toReal *
        (∑ kStar : α, (μ kStar).toReal * F (updateInactiveKey dk1 j keys kStar)) := by
  have h1 : ∀ (keys : Fin ℓ → α × α),
      (prodPMF (pairPMF μ μ) keys).toReal *
        (∑ kStar : α, (μ kStar).toReal * F (updateInactiveKey dk1 j keys kStar)) =
      ∑ kStar : α, ((prodPMF (pairPMF μ μ) keys).toReal * (μ kStar).toReal) *
        F (updateInactiveKey dk1 j keys kStar) := fun keys => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kStar _ => by ring
  simp_rw [h1]
  rw [← Finset.sum_product']
  let e : (Fin ℓ → α × α) × α ≃ (Fin ℓ → α × α) × α :=
    { toFun := fun p =>
        (updateInactiveKey dk1 j p.1 p.2, if dk1 j then (p.1 j).1 else (p.1 j).2)
      invFun := fun p =>
        (updateInactiveKey dk1 j p.1 p.2, if dk1 j then (p.1 j).1 else (p.1 j).2)
      left_inv := fun ⟨keys, kStar⟩ => by
        refine Prod.ext (funext fun i => ?_) ?_
        · by_cases hi : i = j
          · subst hi; simp only [updateInactiveKey, Function.update_self]
            cases dk1 i <;> rfl
          · simp only [updateInactiveKey, Function.update_of_ne hi]
        · simp only [updateInactiveKey, Function.update_self]
          cases dk1 j <;> rfl
      right_inv := fun ⟨keys, kStar⟩ => by
        refine Prod.ext (funext fun i => ?_) ?_
        · by_cases hi : i = j
          · subst hi; simp only [updateInactiveKey, Function.update_self]
            cases dk1 i <;> rfl
          · simp only [updateInactiveKey, Function.update_of_ne hi]
        · simp only [updateInactiveKey, Function.update_self]
          cases dk1 j <;> rfl }
  have hw : ∀ p : (Fin ℓ → α × α) × α,
      (prodPMF (pairPMF μ μ) p.1).toReal * (μ p.2).toReal =
        (prodPMF (pairPMF μ μ) (e p).1).toReal * (μ (e p).2).toReal := fun ⟨keys, kStar⟩ => by
    simp only [e, Equiv.coe_fn_mk, prodPMF_toReal, pairPMF_toReal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∏ i ∈ Finset.univ.erase j,
          (μ (keys i).1).toReal * (μ (keys i).2).toReal =
        ∏ i ∈ Finset.univ.erase j,
          (μ (updateInactiveKey dk1 j keys kStar i).1).toReal *
            (μ (updateInactiveKey dk1 j keys kStar i).2).toReal := by
      refine Finset.prod_congr rfl fun i hi => by
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [updateInactiveKey, Function.update_of_ne hne]
    rw [hrest]
    by_cases hdj : dk1 j = true <;>
      simp only [updateInactiveKey, Function.update_self, hdj, Bool.false_eq_true, ↓reduceIte] <;>
      ring
  have hsum : ∑ p : (Fin ℓ → α × α) × α,
        ((prodPMF (pairPMF μ μ) p.1).toReal * (μ p.2).toReal) * F (e p).1 =
      ∑ q : (Fin ℓ → α × α) × α,
        ((prodPMF (pairPMF μ μ) q.1).toReal * (μ q.2).toReal) * F q.1 := by
    refine Fintype.sum_equiv e _ _ fun p => ?_
    rw [hw p]
  have hprod : ∑ p ∈ Finset.univ ×ˢ (Finset.univ : Finset α),
        ((prodPMF (pairPMF μ μ) p.1).toReal * (μ p.2).toReal) *
          F (updateInactiveKey dk1 j p.1 p.2) =
      ∑ p : (Fin ℓ → α × α) × α,
        ((prodPMF (pairPMF μ μ) p.1).toReal * (μ p.2).toReal) * F (e p).1 := by
    rw [Finset.univ_product_univ]; rfl
  rw [hprod, hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun keys _ => ?_
  calc (prodPMF (pairPMF μ μ) keys).toReal * F keys
      = (∑ x : α, (μ x).toReal) * ((prodPMF (pairPMF μ μ) keys).toReal * F keys) := by
          rw [sum_pmf_toReal, one_mul]
    _ = ∑ x : α, ((prodPMF (pairPMF μ μ) keys).toReal * (μ x).toReal) * F keys := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring

/-- **Step B of Theorem 3.7 (`main.tex` L593–596)**: Replacing all `ℓ_dk¹(λ)` inactive slots
`ct_{i, 1 - dk¹_i}` from `Enc^re(ek_{i, 1 - dk¹_i}, 0)` to
`Enc^re(ek_{i, 1 - dk¹_i}, lab_{i, 1 - dk¹_i})` changes the adversary's winning probability by a
negligible function, via an `ℓ_dk¹(λ)`-step hybrid, `SlotHybridCompiler.slotHybridAdv`, and
`IsReusableINDCPA.multiChallenge_negligible` for `expLabScheme`. -/
theorem abs_hybWinProb_sub_allRealWinProb_le_negl
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE)
    (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n) (hre : S_re.IsReusableINDCPA)
    (ℓ_m t t' : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t') :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |hybWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n -
        allRealWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n| ≤ (ε n : ℝ) := by
  let S_exp := expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  have hLabSec : S_lab.IsReusableINDCPA :=
    repeatBits_isReusableINDCPA S_re h1_re (expCLabLen S1 h1_m D ℓ_m)
      (polyExpCLabLen S1 h1_m D ℓ_m hℓm) hre
  let P1Ty (n : ℕ) := (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool)
  let KPairTy (n : ℕ) := (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)
  let KeysTy (n : ℕ) := Fin (S1.ℓ_dk n) → KPairTy n × KPairTy n
  let ekPairsOf (n : ℕ) (keys : KeysTy n) :
      Fin (S1.ℓ_dk n) → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool) :=
    fun i => ((keys i).1.1, (keys i).2.1)
  let hybEncO (n : ℕ) (p1 : P1Ty n) (keys : KeysTy n) (k : ℕ) (m : Fin (ℓ_m n) → Bool) :
      QubitState (S_exp.ℓ_ct n) :=
    (hybWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
      (ekPairsOf n keys) p1.2 k).eval.applyState
      ((D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState m) (zeroState (S1.ℓ_ct n))))
  have hsz : ∀ n,
      D.hatCLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_ct n * D.qLabQ n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_dk n * (D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
          D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) =
      expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * (S_lab.ℓ_m n + S_lab.ℓ_m n) := fun n => by
    change _ = (D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) +
        S1.ℓ_dk n * (D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
          D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n))
    rw [fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]
  let hybChalO (n : ℕ) (p1 : P1Ty n) (keys : KeysTy n) (b : Bool) (k : ℕ)
      (mm : Fin (ℓ_m n + ℓ_m n) → Bool) : QubitState (S_exp.ℓ_ct n) :=
    (hybWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
      (ekPairsOf n keys) p1.2 k).eval.applyState
      (reindexState (bitEquiv (finCongr (hsz n)))
        ((D.encodeBothLabelsProg n (decSelectTemplate S1 h1_m ℓ_m n)).eval.applyState
          (joinState (basisState mm)
            (S1.encState n p1.1
              (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => b))))))
  -- Per-instance winning probability at hybrid step `k ∈ {0, ..., S1.ℓ_dk n}`.
  let G (n : ℕ) (p1 : P1Ty n) (keys : KeysTy n) (b : Bool) (k : ℕ) : ℝ :=
    piratesWinProb adv n (expandedKeyMap S1 S_re n p1 keys).2 b
      (adv.C.runTwoPhase n (hybEncO n p1 keys k)
        (fun mm => tensorPowQubits (t n) (hybChalO n p1 keys b k mm)))
  -- Hybrid `H n k` averaged over `(p1, keys, b)`.
  let H (n k : ℕ) : ℝ :=
    ∑ p1 : P1Ty n, (S1.genDist n p1).toReal *
      ∑ keys : KeysTy n, (prodPMF (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
        ((1 / 2 : ℝ) * G n p1 keys false k + (1 / 2 : ℝ) * G n p1 keys true k)
  -- Endpoint `k = 0`: `H n 0 = hybWinProb ... n`.
  have hre_id : ∀ {w₁ w₂ : ℕ} (h : w₁ = w₂) (σ : QubitState w₁) (σ' : QubitState w₂),
      (∀ a b, σ.mat (fun i => a (finCongr h i)) (fun i => b (finCongr h i)) = σ'.mat a b) →
      reindexState (bitEquiv (finCongr h)) σ = σ' := fun {w₁ w₂} h σ σ' hmat => by
    apply DensityState.ext; ext a b
    rw [reindexState_mat, submatrix_apply, ← hmat a b]
    congr 1 <;> funext i <;> rw [bitEquiv_symm_apply]
  have hH0 : ∀ n, H n 0 = hybWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n := by
    intro n
    rw [hybWinProb_sum]
    dsimp only [H]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun keys _ => ?_
    rw [pairPMF_toReal, mul_assoc]
    congr 1
    have hEnc0 : hybEncO n p1 keys 0 =
        (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).encState n
          (expandedKeyMap S1 S_re n p1 keys).1 := by
      funext m
      dsimp only [hybEncO]
      have h0 := eval_hybWrapProg_zero_encodeBoth D S_lab n (constMsgTemplate S1 h1_m ℓ_m n)
        rfl (ekPairsOf n keys) p1.2 m (zeroState (S1.ℓ_ct n))
      have hL0 :
          reindexState (bitEquiv (finCongr rfl))
            ((D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
              (joinState (basisState m) (zeroState (S1.ℓ_ct n)))) =
          (D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
            (joinState (basisState m) (zeroState (S1.ℓ_ct n))) :=
        hre_id _ _ _ fun _ _ => rfl
      have hR0 :
          reindexState (bitEquiv (finCongr (rfl : D.encOutLen n
              (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) =
              (D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n)
                  (ℓ_m n) +
                S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n)
                  (S1.ℓ_dk n) (ℓ_m n)) +
                S1.ℓ_dk n * S_lab.ℓ_m n)))
            ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
              (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))) =
          (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
            (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n))) :=
        hre_id _ _ _ fun _ _ => rfl
      have hLHS :
          (hybWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n) (ekPairsOf n keys) p1.2
              0).eval.applyState
            ((D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
              (joinState (basisState m) (zeroState (S1.ℓ_ct n)))) =
          (hybWrapProg S_lab n (S1.ℓ_dk n)
            (D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n)
                (ℓ_m n) +
              S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n)
                (S1.ℓ_dk n) (ℓ_m n)) (ekPairsOf n keys) p1.2 0).eval.applyState
            (reindexState (bitEquiv (finCongr rfl))
              ((D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
                (joinState (basisState m) (zeroState (S1.ℓ_ct n))))) :=
        congrArg ((hybWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
          (ekPairsOf n keys) p1.2 0).eval.applyState) hL0.symm
      have hRHS :
          (encWrapLabelsProg S_lab n (S1.ℓ_dk n)
            (D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n)
                (ℓ_m n) +
              S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n)
                (S1.ℓ_dk n) (ℓ_m n))).eval.applyState
            (joinState (basisState (appendBits
              (packBlocksEquiv (S1.ℓ_dk n) (S_lab.ℓ_ek n + S_lab.ℓ_ek n)
                (fun i => appendBits (ekPairsOf n keys i).1 (ekPairsOf n keys i).2)) p1.2))
              (reindexState (bitEquiv (finCongr (rfl : D.encOutLen n
                  (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) =
                  (D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n)
                      (S1.ℓ_dk n) (ℓ_m n) +
                    S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n)
                      (S1.ℓ_dk n) (ℓ_m n)) +
                    S1.ℓ_dk n * S_lab.ℓ_m n)))
                ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
                  (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))))) =
          (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).encState n
            (expandedKeyMap S1 S_re n p1 keys).1 m := by
        have hstep := congrArg (fun σ =>
          (encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
            (joinState (basisState (appendBits
              (packBlocksEquiv (S1.ℓ_dk n) (S_lab.ℓ_ek n + S_lab.ℓ_ek n)
                (fun i => appendBits (ekPairsOf n keys i).1 (ekPairsOf n keys i).2)) p1.2)) σ))
          hR0
        exact hstep.trans (by
          rw [expandedKeyMap_fst]
          exact (expandedScheme_encState_eq S1 h1_m D S_re h1_re ℓ_m hℓm n _ p1.2 m).symm)
      exact hLHS.trans (h0.trans hRHS)
    have hChal0 : ∀ b mm, hybChalO n p1 keys b 0 mm =
        hybChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1
          (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n + S_re.ℓ_ek n)
            (fun i => appendBits (keys i).1.1 (keys i).2.1))
          (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1 (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2 b := by
      intro b mm
      rw [hybChalCt_apply]
      dsimp only [hybChalO]
      have hCL_dec : S_lab.ℓ_m n =
          D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) := by
        change D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) = _
        rw [fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]
      have hpref_dec :
          D.hatCLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n)
              (ℓ_m n) +
            S1.ℓ_ct n * D.qLabQ n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n)
              (S1.ℓ_dk n) (ℓ_m n) =
          expPrefixW S1 h1_m D ℓ_m n := by
        change _ = D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
          S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
        rw [fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]
      have h0 := eval_hybWrapProg_zero_encodeBoth D S_lab n (decSelectTemplate S1 h1_m ℓ_m n)
        hCL_dec (ekPairsOf n keys) p1.2 mm
        (S1.encState n p1.1 (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => b)))
      have hmm : appendBits (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1
          (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2 = mm := by
        rw [← splitBitsEquiv_symm_apply]
        exact (splitBitsEquiv (ℓ_m n) (ℓ_m n)).symm_apply_apply mm
      rw [hmm]
      have hcast_eq : ∀ {p₁ p₂ c₁ m2 : ℕ} (hp : p₁ = p₂) (hc : S_lab.ℓ_m n = c₁)
          (hm2 : m2 = p₁ + S1.ℓ_dk n * c₁)
          (τ1 : QubitState (p₁ + S1.ℓ_dk n * (c₁ + c₁))) (τ2 : QubitState m2),
          (hybWrapProg S_lab n (S1.ℓ_dk n) p₁ (ekPairsOf n keys) p1.2 0).eval.applyState
              (reindexState (bitEquiv (finCongr (by rw [hc]))) τ1) =
            (encWrapLabelsProg S_lab n (S1.ℓ_dk n) p₁).eval.applyState
              (joinState (basisState (appendBits
                (packBlocksEquiv (S1.ℓ_dk n) (S_lab.ℓ_ek n + S_lab.ℓ_ek n)
                  (fun i => appendBits (ekPairsOf n keys i).1 (ekPairsOf n keys i).2)) p1.2))
                (reindexState (bitEquiv (finCongr (by rw [hm2, hc]))) τ2)) →
          (hybWrapProg S_lab n (S1.ℓ_dk n) p₂ (ekPairsOf n keys) p1.2 0).eval.applyState
              (reindexState (bitEquiv (finCongr (by rw [hp, hc]))) τ1) =
            (encWrapLabelsProg S_lab n (S1.ℓ_dk n) p₂).eval.applyState
              (joinState (basisState (appendBits
                (packBlocksEquiv (S1.ℓ_dk n) (S_lab.ℓ_ek n + S_lab.ℓ_ek n)
                  (fun i => appendBits (ekPairsOf n keys i).1 (ekPairsOf n keys i).2)) p1.2))
                (reindexState (bitEquiv (finCongr (by rw [hm2, hp, hc]))) τ2)) := by
        intro p₁ p₂ c₁ m2 hp hc hm2 τ1 τ2 h
        subst hp; exact h
      exact hcast_eq hpref_dec hCL_dec rfl _ _ h0
    dsimp only [G]
    congr 1
    rw [hEnc0]
    congr 1
    · congr 3; funext mm; erw [hybChalOracle_apply, hChal0 false mm]
    · congr 3; funext mm; erw [hybChalOracle_apply, hChal0 true mm]
  -- Endpoint `k = S1.ℓ_dk n`: `H n (S1.ℓ_dk n) = allRealWinProb ... n`.
  have hHL : ∀ n, H n (S1.ℓ_dk n) = allRealWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n := by
    intro n
    dsimp only [H, allRealWinProb]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun keys _ => ?_
    rw [pairPMF_toReal, mul_assoc]
    congr 1
    have hwrap_indep := hybWrapProg_full_congr_dk S_lab n (S1.ℓ_dk n)
      (expPrefixW S1 h1_m D ℓ_m n) (ekPairsOf n keys) p1.2 (fun _ => false)
    dsimp only [G, hybEncO, hybChalO, allRealEncOracle, allRealChalCt]
    rw [hwrap_indep]
    rfl
  -- Telescoping + averaging: pick maximizing `(p1*, keys*, b*, j*)` for each `n`.
  have havg : ∀ n : ℕ,
      ∃ (p1 : P1Ty n) (keys : KeysTy n) (b : Bool) (j : ℕ),
        (0 < S1.ℓ_dk n → j < S1.ℓ_dk n) ∧
        |H n (S1.ℓ_dk n) - H n 0| ≤
          (S1.ℓ_dk n : ℝ) *
            |(∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                (if h : j < S1.ℓ_dk n then
                  G n p1 (updateInactiveKey p1.2 ⟨j, h⟩ keys kStar) b (j + 1) else 0)) -
             (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                (if h : j < S1.ℓ_dk n then
                  G n p1 (updateInactiveKey p1.2 ⟨j, h⟩ keys kStar) b j else 0))| := by
    intro n
    classical
    by_cases hLpos : 0 < S1.ℓ_dk n
    · let Δ (p1 : P1Ty n) (keys : KeysTy n) (b : Bool) (j : Fin (S1.ℓ_dk n)) : ℝ :=
        |(∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
            G n p1 (updateInactiveKey p1.2 j keys kStar) b (j.val + 1)) -
         (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
            G n p1 (updateInactiveKey p1.2 j keys kStar) b j.val)|
      let S_all := (Finset.univ : Finset (P1Ty n)) ×ˢ
        ((Finset.univ : Finset (KeysTy n)) ×ˢ
          ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin (S1.ℓ_dk n)))))
      have hne1 : (Finset.univ : Finset (P1Ty n)).Nonempty :=
        ⟨(fun _ => false, fun _ => false), Finset.mem_univ _⟩
      have hne2 : (Finset.univ : Finset (KeysTy n)).Nonempty :=
        ⟨fun _ => ((fun _ => false, fun _ => false), (fun _ => false, fun _ => false)),
          Finset.mem_univ _⟩
      have hne4 : (Finset.univ : Finset (Fin (S1.ℓ_dk n))).Nonempty :=
        ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
      have hne : S_all.Nonempty := hne1.product (hne2.product (Finset.univ_nonempty.product hne4))
      obtain ⟨⟨p1s, keyss, bs, js⟩, _, hmax⟩ :=
        Finset.exists_max_image S_all (fun q => Δ q.1 q.2.1 q.2.2.1 q.2.2.2) hne
      refine ⟨p1s, keyss, bs, js.val, fun _ => js.isLt, ?_⟩
      simp only [js.isLt, ↓reduceDIte]
      set M : ℝ := Δ p1s keyss bs js
      have htel : ∀ m : ℕ, H n m - H n 0 = ∑ j : Fin m, (H n (j.val + 1) - H n j.val) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
      have hstep_bd : ∀ j : Fin (S1.ℓ_dk n), |H n (j.val + 1) - H n j.val| ≤ M := by
        intro j
        have hstep_eq : H n (j.val + 1) - H n j.val =
            ∑ p1 : P1Ty n, (S1.genDist n p1).toReal *
              ∑ keys : KeysTy n,
                (prodPMF (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
                ((1 / 2 : ℝ) *
                  ((∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                      G n p1 (updateInactiveKey p1.2 j keys kStar) false (j.val + 1)) -
                   (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                      G n p1 (updateInactiveKey p1.2 j keys kStar) false j.val)) +
                 (1 / 2 : ℝ) *
                  ((∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                      G n p1 (updateInactiveKey p1.2 j keys kStar) true (j.val + 1)) -
                   (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                      G n p1 (updateInactiveKey p1.2 j keys kStar) true j.val))) := by
          dsimp only [H]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [← mul_sub]; congr 1
          rw [sum_prodPMF_pairPMF_updateInactive (S_re.genDist n) p1.2 j
              (fun keys => (1 / 2 : ℝ) * G n p1 keys false (j.val + 1) +
                (1 / 2 : ℝ) * G n p1 keys true (j.val + 1)),
            sum_prodPMF_pairPMF_updateInactive (S_re.genDist n) p1.2 j
              (fun keys => (1 / 2 : ℝ) * G n p1 keys false j.val +
                (1 / 2 : ℝ) * G n p1 keys true j.val),
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun keys _ => ?_
          rw [← mul_sub]; congr 1
          have hlin : ∀ (k : ℕ),
              (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                ((1 / 2 : ℝ) * G n p1 (updateInactiveKey p1.2 j keys kStar) false k +
                 (1 / 2 : ℝ) * G n p1 (updateInactiveKey p1.2 j keys kStar) true k)) =
              (1 / 2 : ℝ) * (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                G n p1 (updateInactiveKey p1.2 j keys kStar) false k) +
              (1 / 2 : ℝ) * (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                G n p1 (updateInactiveKey p1.2 j keys kStar) true k) := fun k => by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun kStar _ => by ring
          rw [hlin (j.val + 1), hlin j.val]; ring
        rw [hstep_eq]
        calc |∑ p1 : P1Ty n, _|
            ≤ ∑ p1 : P1Ty n, |(S1.genDist n p1).toReal * _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p1 : P1Ty n, (S1.genDist n p1).toReal * M := by
              refine Finset.sum_le_sum fun p1 _ => ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              calc |∑ keys : KeysTy n, _|
                  ≤ ∑ keys : KeysTy n,
                      |(prodPMF (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal * _| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ keys : KeysTy n,
                      (prodPMF (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal * M := by
                    refine Finset.sum_le_sum fun keys _ => ?_
                    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    have h0 : Δ p1 keys false j ≤ M := hmax (p1, keys, false, j) (by simp [S_all])
                    have h1 : Δ p1 keys true j ≤ M := hmax (p1, keys, true, j) (by simp [S_all])
                    have habs := abs_add_le
                      ((1 / 2 : ℝ) * ((∑ kStar, (S_re.genDist n kStar).toReal *
                          G n p1 (updateInactiveKey p1.2 j keys kStar) false (j.val + 1)) -
                        (∑ kStar, (S_re.genDist n kStar).toReal *
                          G n p1 (updateInactiveKey p1.2 j keys kStar) false j.val)))
                      ((1 / 2 : ℝ) * ((∑ kStar, (S_re.genDist n kStar).toReal *
                          G n p1 (updateInactiveKey p1.2 j keys kStar) true (j.val + 1)) -
                        (∑ kStar, (S_re.genDist n kStar).toReal *
                          G n p1 (updateInactiveKey p1.2 j keys kStar) true j.val)))
                    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at habs
                    dsimp only [Δ] at h0 h1
                    linarith
                _ = (∑ keys : KeysTy n,
                      (prodPMF (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal) * M :=
                    (Finset.sum_mul _ _ _).symm
                _ = M := by rw [sum_pmf_toReal, one_mul]
          _ = (∑ p1 : P1Ty n, (S1.genDist n p1).toReal) * M := (Finset.sum_mul _ _ _).symm
          _ = M := by rw [sum_pmf_toReal, one_mul]
      rw [htel (S1.ℓ_dk n)]
      calc |∑ j : Fin (S1.ℓ_dk n), (H n (j.val + 1) - H n j.val)|
          ≤ ∑ j : Fin (S1.ℓ_dk n), |H n (j.val + 1) - H n j.val| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (S1.ℓ_dk n), M := Finset.sum_le_sum fun j _ => hstep_bd j
        _ = (S1.ℓ_dk n : ℝ) * M := by simp
    · have hL0 : S1.ℓ_dk n = 0 := by omega
      refine ⟨(fun _ => false, fun _ => false),
        fun _ => ((fun _ => false, fun _ => false), (fun _ => false, fun _ => false)),
        false, 0, fun h => absurd h hLpos, ?_⟩
      simp [hL0]
  choose p1Star keysStar bStar jStar hjLt hAvgBd using havg
  -- Construct `encSplit`, `chalSplit`, `encJoin` for `SlotHybridCompiler.slotHybridAdv`.
  let auxW (n : ℕ) : ℕ :=
    expPrefixW S1 h1_m D ℓ_m n +
      (S_lab.ℓ_ct n + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))
  have hauxW : PolynomiallyBounded auxW :=
    (polyExpPrefixW S1 h1_m D ℓ_m hℓm).add
      (S_lab.polyCt.add ((S1.polyDk.mono_of_le (fun n => Nat.sub_le _ 1)).mul
        (S_lab.polyCt.add S_lab.polyCt)))
  have hsz_enc : ∀ n,
      D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_dk n * (D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
          D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) =
      expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * (S_lab.ℓ_m n + S_lab.ℓ_m n) := fun _ => rfl
  let encSplit (n : ℕ) :
      QProg (ℓ_m n) ((S_lab.ℓ_m n + S_lab.ℓ_m n) +
        (expPrefixW S1 h1_m D ℓ_m n +
          (S_lab.ℓ_ct n + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))) :=
    if h : 0 < S1.ℓ_dk n then
      (((QProg.appendZero (ℓ_m n) (S1.ℓ_ct n)).comp
        (D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n))).comp
        (QProg.reindex (finCongr (hsz_enc n)))).comp
        (extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
          (ekPairsOf n (keysStar n)) (p1Star n).2 ⟨jStar n, hjLt n h⟩)
    else
      (QProg.discard (ℓ_m n)).comp
        (prepareZeros ((S_lab.ℓ_m n + S_lab.ℓ_m n) +
          (expPrefixW S1 h1_m D ℓ_m n +
            (S_lab.ℓ_ct n + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))))
  let prepEnc1 (n : ℕ) : QProg 0 (S1.ℓ_ct n) :=
    ((QProg.reindex (finCongr (Nat.add_zero (S1.ℓ_ek n + S1.ℓ_m n)))).comp (S1.enc n)).fixParam
      (appendBits (p1Star n).1
        (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n)))
  let chalSplit (n : ℕ) :
      QProg (ℓ_m n + ℓ_m n) ((S_lab.ℓ_m n + S_lab.ℓ_m n) +
        (expPrefixW S1 h1_m D ℓ_m n +
          (S_lab.ℓ_ct n + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))) :=
    if h : 0 < S1.ℓ_dk n then
      ((((QProg.reindex (finCongr (Nat.add_zero (ℓ_m n + ℓ_m n)).symm)).comp
          ((QProg.id (ℓ_m n + ℓ_m n)).tensor (prepEnc1 n))).comp
        (D.encodeBothLabelsProg n (decSelectTemplate S1 h1_m ℓ_m n))).comp
        (QProg.reindex (finCongr (hsz n)))).comp
        (extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
          (ekPairsOf n (keysStar n)) (p1Star n).2 ⟨jStar n, hjLt n h⟩)
    else
      (QProg.discard (ℓ_m n + ℓ_m n)).comp
        (prepareZeros ((S_lab.ℓ_m n + S_lab.ℓ_m n) +
          (expPrefixW S1 h1_m D ℓ_m n +
            (S_lab.ℓ_ct n + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))))
  let encJoin (n : ℕ) :
      QProg (S_lab.ℓ_ct n +
        (expPrefixW S1 h1_m D ℓ_m n +
          (S_lab.ℓ_ct n + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))))
        (expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
    if h : 0 < S1.ℓ_dk n then
      reinsertSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
        (p1Star n).2 ⟨jStar n, hjLt n h⟩
    else
      (QProg.discard (S_lab.ℓ_ct n +
        (expPrefixW S1 h1_m D ℓ_m n +
          (S_lab.ℓ_ct n + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))))).comp
        (prepareZeros (expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))
  -- Polynomial cost bounds for `encSplit`, `chalSplit`, `encJoin`.
  have hExtractPoly : PolynomiallyBounded fun n =>
      if h : 0 < S1.ℓ_dk n then
        (extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
          (ekPairsOf n (keysStar n)) (p1Star n).2 ⟨jStar n, hjLt n h⟩).cost
      else 0 := by
    have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
    have hM : PolynomiallyBounded fun n =>
        S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
          expPrefixW S1 h1_m D ℓ_m n + 1 :=
      ((((S_lab.polyEk.add S_lab.polyM).add S_lab.polyCt).add S_lab.polyEnc).add hPW).add
        (PolynomiallyBounded.const 1)
    have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
    have hbd : PolynomiallyBounded fun n =>
        50 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
          (S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
            expPrefixW S1 h1_m D ℓ_m n + 1) :=
      (((PolynomiallyBounded.const 50).mul hd1).mul hd1).mul hM
    refine hbd.mono_of_le fun n => ?_
    split_ifs with h
    · rw [cost_extractSlotWrapProg]
      dsimp only
      set d := S1.ℓ_dk n
      set M := S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
        expPrefixW S1 h1_m D ℓ_m n + 1
      have hts := cost_targetSlotSplit_le S_lab n ((p1Star n).2 ⟨jStar n, hjLt n h⟩)
        (if (p1Star n).2 ⟨jStar n, hjLt n h⟩ then (ekPairsOf n (keysStar n) ⟨jStar n, hjLt n h⟩).2
         else (ekPairsOf n (keysStar n) ⟨jStar n, hjLt n h⟩).1)
      let slotFn : Fin (d - 1) →
          QProg (S_lab.ℓ_m n + S_lab.ℓ_m n) (S_lab.ℓ_ct n + S_lab.ℓ_ct n) := fun i =>
        if hi : i.val < jStar n then
          slotWrapOne S_lab n ((p1Star n).2 ⟨i.val, lt_trans hi (hjLt n h)⟩) true
            (ekPairsOf n (keysStar n) ⟨i.val, lt_trans hi (hjLt n h)⟩).1
            (ekPairsOf n (keysStar n) ⟨i.val, lt_trans hi (hjLt n h)⟩).2
        else
          slotWrapOne S_lab n
            ((p1Star n).2 ⟨i.val + 1, by have := i.isLt; have := hjLt n h; omega⟩) false
            (ekPairsOf n (keysStar n) ⟨i.val + 1, by have := i.isLt; have := hjLt n h; omega⟩).1
            (ekPairsOf n (keysStar n) ⟨i.val + 1, by have := i.isLt; have := hjLt n h; omega⟩).2
      have hfold := QProg.cost_foldTensor (d - 1) slotFn
      have hsum : (∑ i : Fin (d - 1), (slotFn i).cost) ≤ (d - 1) * (12 * M) := by
        calc ∑ i : Fin (d - 1), (slotFn i).cost
            ≤ ∑ _i : Fin (d - 1), (12 * M) := Finset.sum_le_sum fun i _ => by
                dsimp only [slotFn]
                split_ifs <;> exact le_trans (cost_slotWrapOne_le _ _ _ _ _ _) (by omega)
          _ = (d - 1) * (12 * M) := by simp
      have hd_le : d - 1 ≤ d := Nat.sub_le d 1
      have hM_ge : S_lab.ℓ_m n ≤ M ∧ S_lab.ℓ_ct n ≤ M ∧
          expPrefixW S1 h1_m D ℓ_m n ≤ M ∧ 1 ≤ M := ⟨by omega, by omega, by omega, by omega⟩
      have hd1_sq : d ≤ (d + 1) * (d + 1) ∧ d * d ≤ (d + 1) * (d + 1) ∧
          1 ≤ (d + 1) * (d + 1) := by
        refine ⟨?_, Nat.mul_le_mul (Nat.le_succ d) (Nat.le_succ d),
          Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d)⟩
        exact le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
      let Q := (d + 1) * (d + 1) * M
      have hdM_le : d * M ≤ Q := Nat.mul_le_mul_right M hd1_sq.1
      have hddM_le : d * d * M ≤ Q := Nat.mul_le_mul_right M hd1_sq.2.1
      have hM_le : M ≤ Q := by simpa [Q] using Nat.mul_le_mul_right M hd1_sq.2.2
      have ha1 : d * (S_lab.ℓ_m n + S_lab.ℓ_m n) ≤ 2 * Q :=
        calc d * (S_lab.ℓ_m n + S_lab.ℓ_m n)
            ≤ d * (2 * M) := Nat.mul_le_mul_left d (by omega)
          _ = 2 * (d * M) := by ring
          _ ≤ 2 * Q := Nat.mul_le_mul_left 2 hdM_le
      have ha2 : (d - 1) * (12 * M) ≤ 12 * Q :=
        calc (d - 1) * (12 * M)
            ≤ d * (12 * M) := Nat.mul_le_mul_right _ hd_le
          _ = 12 * (d * M) := by ring
          _ ≤ 12 * Q := Nat.mul_le_mul_left 12 hdM_le
      have ha3 : (d - 1) * ((d - 1) * (S_lab.ℓ_m n + S_lab.ℓ_m n) +
          (d - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) ≤ 4 * Q := by
        have h1 : (d - 1) * (S_lab.ℓ_m n + S_lab.ℓ_m n) ≤ 2 * (d * M) :=
          calc (d - 1) * (S_lab.ℓ_m n + S_lab.ℓ_m n)
              ≤ d * (2 * M) := Nat.mul_le_mul hd_le (by omega)
            _ = 2 * (d * M) := by ring
        have h2 : (d - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) ≤ 2 * (d * M) :=
          calc (d - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)
              ≤ d * (2 * M) := Nat.mul_le_mul hd_le (by omega)
            _ = 2 * (d * M) := by ring
        calc (d - 1) * ((d - 1) * (S_lab.ℓ_m n + S_lab.ℓ_m n) +
              (d - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))
            ≤ d * (4 * (d * M)) := Nat.mul_le_mul hd_le (by omega)
          _ = 4 * (d * d * M) := by ring
          _ ≤ 4 * Q := Nat.mul_le_mul_left 4 hddM_le
      have ha4 : (d - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) ≤ 2 * Q :=
        calc (d - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)
            ≤ d * (2 * M) := Nat.mul_le_mul hd_le (by omega)
          _ = 2 * (d * M) := by ring
          _ ≤ 2 * Q := Nat.mul_le_mul_left 2 hdM_le
      have h50 : 50 * (d + 1) * (d + 1) * M = 50 * Q := by dsimp only [Q]; ring
      change _ ≤ 50 * (d + 1) * (d + 1) * M
      rw [h50]
      have hfold_eq :
          (QProg.foldTensor (S1.ℓ_dk n - 1) fun i : Fin (S1.ℓ_dk n - 1) =>
            if hi : i.val < jStar n then
              slotWrapOne S_lab n ((p1Star n).2 ⟨i.val, lt_trans hi (hjLt n h)⟩) true
                (ekPairsOf n (keysStar n) ⟨i.val, lt_trans hi (hjLt n h)⟩).1
                (ekPairsOf n (keysStar n) ⟨i.val, lt_trans hi (hjLt n h)⟩).2
            else
              slotWrapOne S_lab n
                ((p1Star n).2 ⟨i.val + 1, by have := i.isLt; have := hjLt n h; omega⟩) false
                (ekPairsOf n (keysStar n) ⟨i.val + 1, by have := i.isLt; have := hjLt n h; omega⟩).1
                (ekPairsOf n (keysStar n)
                  ⟨i.val + 1, by have := i.isLt; have := hjLt n h; omega⟩).2).cost =
          (QProg.foldTensor (d - 1) slotFn).cost := rfl
      have hw_eq : S1.ℓ_dk n * (S_lab.ℓ_m n + S_lab.ℓ_m n) = d * (S_lab.ℓ_m n + S_lab.ℓ_m n) := rfl
      have hy_eq : (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) =
          (d - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) := rfl
      omega
    · exact Nat.zero_le _
  have hEncBothPoly : ∀ (k : ℕ → ℕ) (hk : PolynomiallyBounded k)
      (U : (n : ℕ) → QProg (k n + (S1.ℓ_ct n + S1.ℓ_dk n)) (ℓ_m n))
      (hU : PolynomiallyBounded fun n => (U n).cost),
      PolynomiallyBounded fun n => (D.encodeBothLabelsProg n (U n)).cost := by
    intro k hk U hU
    have hS : PolynomiallyBounded fun n => (U n).fixParamCost := by
      have hbd := ((S1.polyCt.add S1.polyDk).add ((PolynomiallyBounded.const 5).mul hk)).add hU
      refine hbd.mono_of_le fun n => ?_
      rw [QProg.fixParamCost_eq]
    have hec := D.polyEncCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hr := D.polyR _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hhc := D.polyHatC _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hres := D.polyResQ _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hql := D.polyQLabQ _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hlq := D.polyLabQCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hc := D.polyCLab _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hlc := D.polyLabCCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hpre : PolynomiallyBounded fun n => (D.encPrefixProg n (U n)).cost := by
      have hq1 := S1.polyCt.add (PolynomiallyBounded.const 1)
      have hc1 := S1.polyDk.add (PolynomiallyBounded.const 1)
      have hcoeff := ((((hq1.mul hq1).add (hc1.mul hc1)).add
        ((PolynomiallyBounded.const 2).mul S1.polyCt)).add
        ((PolynomiallyBounded.const 2).mul S1.polyDk)).add (PolynomiallyBounded.const 7)
      have hbd := ((((hec.add (hcoeff.mul hr)).add
        (((hhc.add ((S1.polyCt.mul hr).add (S1.polyDk.mul hr))).add
          (S1.polyCt.mul hres)).add S1.polyCt)).add
        (((S1.polyCt.mul (PolynomiallyBounded.const 1)).add (S1.polyCt.mul hr)).add
          (S1.polyCt.mul hres))).add (S1.polyCt.mul hlq)).add
        (S1.polyCt.mul ((S1.polyCt.mul (((PolynomiallyBounded.const 1).add hr).add hres)).add
          (S1.polyCt.mul hql)))
      exact hbd.mono_of_le fun n => DQRE.cost_encPrefixProg_le D n (U n)
    have hbd := (hpre.add (S1.polyDk.mul ((((PolynomiallyBounded.const 4).mul hr).add
      (PolynomiallyBounded.const 10)).add ((PolynomiallyBounded.const 2).mul (hlc.add hc))))).add
      (S1.polyDk.mul ((S1.polyDk.mul hr).add (S1.polyDk.mul (hc.add hc))))
    exact hbd.mono_of_le fun n => DQRE.cost_encodeBothLabelsProg_le D n (U n)
  have hEncSplitCost : PolynomiallyBounded fun n => (encSplit n).cost := by
    have h1 := hEncBothPoly ℓ_m hℓm (constMsgTemplate S1 h1_m ℓ_m)
      (polyCost_constMsgTemplate S1 h1_m ℓ_m hℓm)
    have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
    have hbd := ((((S1.polyCt.add h1).add
      (hPW.add (S1.polyDk.mul (S_lab.polyM.add S_lab.polyM)))).add hExtractPoly).add
      (((PolynomiallyBounded.const 2).mul S_exp.polyM).add ((PolynomiallyBounded.const 2).mul
        ((S_lab.polyM.add S_lab.polyM).add hauxW)))).add (PolynomiallyBounded.const 4)
    refine hbd.mono_of_le fun n => ?_
    dsimp only [encSplit]
    split_ifs with h
    · simp only [QProg.cost_comp, QProg.cost_appendZero, QProg.cost_reindex]
      have : (if h' : 0 < S1.ℓ_dk n then
          (extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
            (ekPairsOf n (keysStar n)) (p1Star n).2 ⟨jStar n, hjLt n h'⟩).cost else 0) =
          (extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
            (ekPairsOf n (keysStar n)) (p1Star n).2 ⟨jStar n, hjLt n h⟩).cost := by
        simp only [h, ↓reduceDIte]
      have hsz_e := hsz_enc n
      omega
    · simp only [QProg.cost_comp, QProg.cost_discard, cost_prepareZeros]
      have hm_eq : S_exp.ℓ_m n = ℓ_m n := rfl
      dsimp only [auxW]; rw [hm_eq]; omega
  have hChalSplitCost : PolynomiallyBounded fun n => (chalSplit n).cost := by
    have h1 := hEncBothPoly (fun n => ℓ_m n + ℓ_m n) (hℓm.add hℓm)
      (decSelectTemplate S1 h1_m ℓ_m) (polyCost_decSelectTemplate S1 h1_m ℓ_m hℓm)
    have hP1 : PolynomiallyBounded fun n => (prepEnc1 n).cost := by
      have hbd := ((((PolynomiallyBounded.const 6).mul (S1.polyEk.add S1.polyM)).add
        S1.polyEnc).add (PolynomiallyBounded.const 1))
      refine hbd.mono_of_le fun n => ?_
      dsimp only [prepEnc1]
      rw [QProg.cost_fixParam, QProg.fixParamCost_eq, QProg.cost_comp, QProg.cost_reindex]
      omega
    have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
    have hbd := ((((((hℓm.add hℓm).add hP1).add h1).add
      (hPW.add (S1.polyDk.mul (S_lab.polyM.add S_lab.polyM)))).add hExtractPoly).add
      ((S_exp.polyM.add S_exp.polyM).add ((PolynomiallyBounded.const 2).mul
        ((S_lab.polyM.add S_lab.polyM).add hauxW)))).add (PolynomiallyBounded.const 4)
    refine hbd.mono_of_le fun n => ?_
    dsimp only [chalSplit]
    split_ifs with h
    · simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id]
      have : (if h' : 0 < S1.ℓ_dk n then
          (extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
            (ekPairsOf n (keysStar n)) (p1Star n).2 ⟨jStar n, hjLt n h'⟩).cost else 0) =
          (extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
            (ekPairsOf n (keysStar n)) (p1Star n).2 ⟨jStar n, hjLt n h⟩).cost := by
        simp only [h, ↓reduceDIte]
      have hsz_c := hsz n
      omega
    · simp only [QProg.cost_comp, QProg.cost_discard, cost_prepareZeros]
      have hm_eq : S_exp.ℓ_m n = ℓ_m n := rfl
      dsimp only [auxW]; rw [hm_eq]; omega
  have hEncJoinCost : PolynomiallyBounded fun n => (encJoin n).cost := by
    have hbd := ((((PolynomiallyBounded.const 6).mul (S_lab.polyCt.add hauxW)).add
      ((PolynomiallyBounded.const 4).mul S_exp.polyCt)).add (PolynomiallyBounded.const 4))
    refine hbd.mono_of_le fun n => ?_
    dsimp only [encJoin]
    split_ifs with h
    · rw [cost_reinsertSlotWrapProg]
      have hord : (if (p1Star n).2 ⟨jStar n, hjLt n h⟩ = true then
          QProg.id (S_lab.ℓ_ct n + S_lab.ℓ_ct n)
          else QProg.swap (S_lab.ℓ_ct n) (S_lab.ℓ_ct n)).cost ≤ 2 * S_lab.ℓ_ct n := by
        split_ifs
        · simp [QProg.cost_id]
        · simp [QProg.cost_swap]; omega
      have hct : S_lab.ℓ_ct n + S_lab.ℓ_ct n + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) ≤
          S_exp.ℓ_ct n := by
        have : S1.ℓ_dk n = 1 + (S1.ℓ_dk n - 1) := by omega
        change _ ≤ expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)
        have hm : S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) =
            (S_lab.ℓ_ct n + S_lab.ℓ_ct n) + (S1.ℓ_dk n - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) := by
          conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
        omega
      dsimp only [auxW] at hord ⊢
      omega
    · simp only [QProg.cost_comp, QProg.cost_discard, cost_prepareZeros]
      have hct_eq : S_exp.ℓ_ct n =
          expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) := rfl
      dsimp only [auxW]; rw [hct_eq]; omega
  -- Build the multi-query IND-CPA adversary `B` via `SlotHybridCompiler.slotHybridAdv`.
  let dkFixed (n : ℕ) : Fin (S_exp.ℓ_dk n) → Bool :=
    (expandedKeyMap S1 S_re n (p1Star n) (keysStar n)).2
  let B : MultiQueryAdversary (fun n => S_lab.ℓ_m n + S_lab.ℓ_m n) S_lab.ℓ_ct :=
    slotHybridAdv ht ht' adv dkFixed bStar
      (fun n => S_lab.ℓ_m n + S_lab.ℓ_m n) S_lab.ℓ_ct auxW
      (S_lab.polyM.add S_lab.polyM) S_lab.polyCt hauxW
      encSplit chalSplit encJoin hEncSplitCost hChalSplitCost hEncJoinCost
  obtain ⟨ε0, hε0, hb0⟩ := hLabSec.multiChallenge_negligible B
  refine ⟨fun n => (S1.ℓ_dk n : ℝ≥0) * ε0 n, hε0.polynomiallyBounded_mul S1.polyDk, fun n => ?_⟩
  rw [← hH0 n, ← hHL n, abs_sub_comm]
  by_cases hLpos : 0 < S1.ℓ_dk n
  · -- Verify that `B.run n` on left/right oracles matches `G(..., jStar)` and `G(..., jStar + 1)`.
    let jFin : Fin (S1.ℓ_dk n) := ⟨jStar n, hjLt n hLpos⟩
    have hdk_eq : ∀ kStar : KPairTy n,
        (expandedKeyMap S1 S_re n (p1Star n)
          (updateInactiveKey (p1Star n).2 jFin (keysStar n) kStar)).2 = dkFixed n := fun kStar => by
      dsimp only [dkFixed]
      rw [expandedKeyMap_snd, expandedKeyMap_snd]
      congr 2; funext i
      by_cases hi : i = jFin
      · subst hi; simp only [updateInactiveKey, Function.update_self]
        cases (p1Star n).2 jFin <;> rfl
      · simp only [updateInactiveKey, Function.update_of_ne hi]
    have hB_eval : ∀ (isRight : Bool)
        (kStar : (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_dk n) → Bool)),
        (measureFirstBit (by omega)
          (B.run n fun p => S_lab.encState n kStar.1
            (if isRight then (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) p).2
             else (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) p).1)) true).toReal =
        G n (p1Star n) (updateInactiveKey (p1Star n).2 jFin (keysStar n) kStar) (bStar n)
          (if isRight then jStar n + 1 else jStar n) := by
      intro isRight kStar
      have hsim := slotHybridAdv_eval_measureFirstBit ht ht' adv dkFixed bStar
        (fun n => S_lab.ℓ_m n + S_lab.ℓ_m n) S_lab.ℓ_ct auxW
        (S_lab.polyM.add S_lab.polyM) S_lab.polyCt hauxW
        encSplit chalSplit encJoin hEncSplitCost hChalSplitCost hEncJoinCost n
        (fun p => S_lab.encState n kStar.1
          (if isRight then (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) p).2
           else (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) p).1))
      refine hsim.trans ?_
      dsimp only [G]
      rw [hdk_eq kStar]
      let keys' := updateInactiveKey (p1Star n).2 jFin (keysStar n) kStar
      have hact_eq : (if (p1Star n).2 jFin then (ekPairsOf n keys' jFin).2
            else (ekPairsOf n keys' jFin).1) =
          (if (p1Star n).2 jFin then (ekPairsOf n (keysStar n) jFin).2
            else (ekPairsOf n (keysStar n) jFin).1) := by
        dsimp only [keys', ekPairsOf, updateInactiveKey]
        simp only [Function.update_self]; cases (p1Star n).2 jFin <;> rfl
      have hinact_eq : (if (p1Star n).2 jFin then (ekPairsOf n keys' jFin).1
            else (ekPairsOf n keys' jFin).2) = kStar.1 := by
        dsimp only [keys', ekPairsOf, updateInactiveKey]
        simp only [Function.update_self]; cases (p1Star n).2 jFin <;> rfl
      have hextract_eq :
          extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
              (ekPairsOf n (keysStar n)) (p1Star n).2 jFin =
            extractSlotWrapProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
              (ekPairsOf n keys') (p1Star n).2 jFin :=
        extractSlotWrapProg_congr_inact S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
          (ekPairsOf n (keysStar n)) (ekPairsOf n keys') (p1Star n).2 jFin hact_eq.symm
          fun i hi => by
            simp only [keys', ekPairsOf, updateInactiveKey, Function.update_of_ne hi]
      have hre_or_ex := eval_reinsert_oracle_extract S_lab n (S1.ℓ_dk n)
        (expPrefixW S1 h1_m D ℓ_m n) (ekPairsOf n keys') (p1Star n).2 jFin isRight
      dsimp only at hre_or_ex
      rw [hinact_eq] at hre_or_ex
      have hEncEq : inducedSlotOracle (encSplit n) (encJoin n)
            (fun p => S_lab.encState n kStar.1
              (if isRight then (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) p).2
               else (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) p).1)) =
          hybEncO n (p1Star n) keys' (if isRight then jStar n + 1 else jStar n) := by
        funext m
        rw [inducedSlotOracle_apply]
        dsimp only [encSplit, encJoin, hybEncO]
        simp only [hLpos, ↓reduceDIte]
        rw [QProg.eval_comp, CPTPChannel.comp_applyState, hextract_eq,
          ← CPTPChannel.comp_applyState, ← CPTPChannel.comp_applyState, CPTPChannel.comp_assoc,
          hre_or_ex, QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_reindex,
          CPTPChannel.reindex_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
          QProg.eval_appendZero_applyState]
        congr 1
        exact hre_id _ _ _ fun _ _ => rfl
      have hChalEq : inducedSlotOracle (chalSplit n) (encJoin n)
            (fun p => S_lab.encState n kStar.1
              (if isRight then (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) p).2
               else (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) p).1)) =
          hybChalO n (p1Star n) keys' (bStar n) (if isRight then jStar n + 1 else jStar n) := by
        funext mm
        rw [inducedSlotOracle_apply]
        dsimp only [chalSplit, encJoin, hybChalO]
        simp only [hLpos, ↓reduceDIte]
        rw [QProg.eval_comp, CPTPChannel.comp_applyState, hextract_eq,
          ← CPTPChannel.comp_applyState, ← CPTPChannel.comp_applyState, CPTPChannel.comp_assoc,
          hre_or_ex]
        congr 1
        simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_reindex,
          CPTPChannel.reindex_applyState]
        congr 1; congr 1
        have hzero_r :
            reindexState (bitEquiv (finCongr (Nat.add_zero (ℓ_m n + ℓ_m n)).symm))
              (basisState mm) = joinState (basisState mm) (zeroState 0) := by
          apply DensityState.ext; ext a b
          simp only [reindexState_mat, submatrix_apply, joinState_mat, kroneckerMap_apply,
            zeroState_eq, basisState_mat_apply]
          have h1 : ∀ z : Fin (ℓ_m n + ℓ_m n + 0) → Bool,
              (bitEquiv (finCongr (Nat.add_zero (ℓ_m n + ℓ_m n)).symm)).symm z =
                (splitBitsEquiv (ℓ_m n + ℓ_m n) 0 z).1 := fun z => by
            ext i
            simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
            exact congrArg z (Fin.ext (by simp))
          have h2 : ∀ z : Fin (ℓ_m n + ℓ_m n + 0) → Bool,
              (splitBitsEquiv (ℓ_m n + ℓ_m n) 0 z).2 = fun _ => false := fun _ =>
            Subsingleton.elim _ _
          rw [h1 a, h1 b, h2 a, h2 b]; simp
        have hprep1 : (prepEnc1 n).eval.applyState (zeroState 0) =
            S1.encState n (p1Star n).1
              (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n)) := by
          dsimp only [prepEnc1]
          rw [QProg.eval_fixParam_applyState, QProg.eval_comp, CPTPChannel.comp_applyState]
          have hdrop :
              (QProg.reindex (finCongr (Nat.add_zero (S1.ℓ_ek n + S1.ℓ_m n)))).eval.applyState
                (joinState (basisState (appendBits (p1Star n).1
                  (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n))))
                  (zeroState 0)) =
              basisState (appendBits (p1Star n).1
                (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n))) := by
            apply DensityState.ext; ext a b
            simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
              submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq,
              basisState_mat_apply]
            have h1 : ∀ z : Fin (S1.ℓ_ek n + S1.ℓ_m n) → Bool,
                (splitBitsEquiv (S1.ℓ_ek n + S1.ℓ_m n) 0
                  ((bitEquiv (finCongr (Nat.add_zero (S1.ℓ_ek n + S1.ℓ_m n)))).symm z)).1 = z :=
              fun z => by
                ext i; simp only [splitBitsEquiv_fst,
                  bitEquiv_symm_apply]
                exact congrArg z (Fin.ext (by simp))
            have h2 : ∀ z : Fin (S1.ℓ_ek n + S1.ℓ_m n) → Bool,
                (splitBitsEquiv (S1.ℓ_ek n + S1.ℓ_m n) 0
                  ((bitEquiv (finCongr (Nat.add_zero (S1.ℓ_ek n + S1.ℓ_m n)))).symm z)).2 =
                fun _ => false := fun _ => Subsingleton.elim _ _
            rw [h1 a, h1 b, h2 a, h2 b]; simp
          rw [hdrop, QuantumEncScheme.encState_eq]
        rw [hzero_r, QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState, hprep1]
      exact congrArg (piratesWinProb adv n (dkFixed n) (bStar n))
        (congrArg₂ (adv.C.runTwoPhase n) hEncEq
          (funext fun mm => congrArg (tensorPowQubits (t n)) (congrFun hChalEq mm)))
    have hstep := hb0 n
    have hGenEq : S_lab.genDist n = S_re.genDist n :=
      S_re.repeatBits_genDist h1_re (expCLabLen S1 h1_m D ℓ_m)
        (polyExpCLabLen S1 h1_m D ℓ_m hℓm) n
    have hRight_eq :
        (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
          (if h : jStar n < S1.ℓ_dk n then
            G n (p1Star n) (updateInactiveKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
              (bStar n) (jStar n + 1) else 0)) =
        (∑ p : (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_dk n) → Bool),
          (S_lab.genDist n p).toReal *
            (measureFirstBit (by omega)
              (B.run n fun mm =>
                S_lab.encState n p.1 (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) mm).2)
              true).toReal) := by
      refine Finset.sum_congr rfl fun kStar _ => ?_
      simp only [hjLt n hLpos, ↓reduceDIte]
      have hR := hB_eval true kStar
      simp only [↓reduceIte] at hR
      rw [hR, hGenEq]
      rfl
    have hLeft_eq :
        (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
          (if h : jStar n < S1.ℓ_dk n then
            G n (p1Star n) (updateInactiveKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
              (bStar n) (jStar n) else 0)) =
        (∑ p : (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_dk n) → Bool),
          (S_lab.genDist n p).toReal *
            (measureFirstBit (by omega)
              (B.run n fun mm =>
                S_lab.encState n p.1 (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) mm).1)
              true).toReal) := by
      refine Finset.sum_congr rfl fun kStar _ => ?_
      simp only [hjLt n hLpos, ↓reduceDIte]
      have hL := hB_eval false kStar
      simp only [Bool.false_eq_true, ↓reduceIte] at hL
      rw [hL, hGenEq]
      rfl
    calc |H n (S1.ℓ_dk n) - H n 0|
        ≤ (S1.ℓ_dk n : ℝ) *
            |(∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                (if h : jStar n < S1.ℓ_dk n then
                  G n (p1Star n) (updateInactiveKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
                    (bStar n) (jStar n + 1) else 0)) -
             (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                (if h : jStar n < S1.ℓ_dk n then
                  G n (p1Star n) (updateInactiveKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
                    (bStar n) (jStar n) else 0))| := hAvgBd n
      _ = (S1.ℓ_dk n : ℝ) * |_ - _| := by rw [hRight_eq, hLeft_eq]
      _ ≤ (S1.ℓ_dk n : ℝ) * (ε0 n : ℝ) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (((S1.ℓ_dk n : ℝ≥0) * ε0 n : ℝ≥0) : ℝ) := by push_cast; rfl
  · have hL0 : S1.ℓ_dk n = 0 := by omega
    have hle := hAvgBd n
    simp only [hL0, Nat.cast_zero, zero_mul] at hle ⊢
    exact hle

end

end Papers.arxiv_2605_27647
