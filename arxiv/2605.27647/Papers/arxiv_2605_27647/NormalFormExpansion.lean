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

public import Papers.arxiv_2605_27647.NormalFormGadgets
import Papers.arxiv_2605_27647.RepeatBitsSecurity
import Mathlib.Data.Fintype.BigOperators

/-!
# Normal-Form Plaintext Expansion Security (Corollary 3.8)

This file completes the security analysis of Construction 2 (`normalFormExpandedScheme`) from
Section 3 of Bartusek and Goldin (`main.tex` Corollary 3.8, `cor:pseudorandom`, L610–658):

* An `ℓ = S1.ℓ_dk n`-step pseudorandomness hybrid replacing each inactive slot's dummy encryption
  `S_lab.enc(ek_{i, !dk¹_i}, 0)` in Construction 1 with a maximally mixed state
  `maxMixedQubits (S_lab.ℓ_ct n)` via `SlotHybridCompiler.slotHybridAdv` and
  `IsPseudorandom.multiChallenge_negligible` on `S_lab = S_re.repeatBits`.
* Composition with `expandedScheme_isReusableUncloneable` (`ExpandedSchemeSecurity.lean`) and
  `normalFormExpandedScheme_isNormalForm` (`NormalFormScheme.lean`) to establish Corollary 3.8
  (`cor_pseudorandom`).

## Main results

* `abs_nfCloneProb_sub_expandedCloneProb_le_negl`: `ℓ`-step pseudorandomness hybrid bound
  (`main.tex` L648–657).
* `normalFormExpandedScheme_isReusableUncloneable`: Construction 2 is reusable `t → t'`
  uncloneable secure.
* `cor_pseudorandom`: Corollary 3.8 (`cor:pseudorandom`, `main.tex` L610–658).

## References

* J. Bartusek and E. Goldin, *A Note on Boosting Uncloneable Encryption in Microcrypt*,
  arXiv:2605.27647, Section 3 (Corollary 3.8, `cor:pseudorandom`).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-- **Pseudorandomness hybrid bound (`main.tex` L648–657)**: for any adversary `adv` against
Construction 2 (`normalFormExpandedScheme`), its winning probability differs from its winning
probability against Construction 1 (`expandedScheme`) by at most a negligible function. -/
theorem abs_nfCloneProb_sub_expandedCloneProb_le_negl
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (hre_nf : S_re.IsNormalForm) (hre_pr : S_re.IsPseudorandom)
    (ℓ_m t t' : ℕ → ℕ)
    (hℓm : PolynomiallyBounded ℓ_m) (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary
      (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm) t t') :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).cloneProb adv n -
        (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).cloneProb (nfAdvToExpanded adv) n| ≤
        (ε n : ℝ) := by
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  have hSlab_pr : S_lab.IsPseudorandom :=
    S_re.repeatBits_isPseudorandom h1_re (expCLabLen S1 h1_m D ℓ_m)
      (polyExpCLabLen S1 h1_m D ℓ_m hℓm) hre_pr
  let KPairTy (n : ℕ) := (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)
  let KeysTy (n : ℕ) := Fin (S1.ℓ_dk n) → KPairTy n × KPairTy n
  let P1Ty (n : ℕ) := (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool)
  let ekPairsOf (n : ℕ) (keys : KeysTy n) :
      Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool) :=
    fun i => ((keys i).1.1, (keys i).2.1)
  let G (n : ℕ) (p1 : P1Ty n) (keys : KeysTy n) (b : Bool) (r : ℕ) : ℝ :=
    let K := expandedKeyMap S1 S_re n p1 keys
    let O := nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys) p1.2 r
    piratesWinProb adv n K.2 b
      (adv.C.runTwoPhase n O (fun mm => tensorPowQubits (t n)
        (O (if b then (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2
            else (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1))))
  let H (n r : ℕ) : ℝ :=
    ∑ p1 : P1Ty n, (S1.genDist n p1).toReal *
      ∑ keys : KeysTy n,
        (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
        ((1 / 2 : ℝ) * G n p1 keys false r + (1 / 2 : ℝ) * G n p1 keys true r)
  -- Endpoint `H n 0 = expandedScheme.cloneProb (nfAdvToExpanded adv) n`.
  have hH0 : ∀ n, H n 0 =
      (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).cloneProb (nfAdvToExpanded adv) n := by
    intro n
    dsimp only [H, G]
    rw [QuantumEncScheme.cloneProb_eq, expandedScheme_genDist_eq]
    erw [sum_pmf_map_toReal (pairPMF (S1.genDist n)
        (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n))))
        (fun ω => expandedKeyMap S1 S_re n ω.1 ω.2)]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun keys _ => ?_
    rw [pairPMF_toReal, mul_assoc]
    congr 1
    have hO : nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys) p1.2 0 =
        (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).encState n
          (expandedKeyMap S1 S_re n p1 keys).1 := by
      rw [expandedKeyMap_fst]
      exact funext fun m => nfHybEncOracle_zero_eq S1 h1_m D S_re h1_re ℓ_m hℓm n
        (ekPairsOf n keys) p1.2 m
    rw [hO]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpir : ∀ (dk : Fin (S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n) → Bool) (b : Bool)
        (ρ : QubitState (t' n * adv.regQ n)),
        piratesWinProb adv n dk b ρ = piratesWinProb (nfAdvToExpanded adv) n dk b ρ := by
      intro dk b ρ
      erw [piratesWinProb_eq, piratesWinProb_eq, piratesChannel_eq, piratesChannel_eq]
      have hch : (pirateChannel adv n dk : Fin (t' n) → CPTPChannel _ _) =
          pirateChannel (nfAdvToExpanded adv) n dk := by
        funext i
        refine CPTPChannel.ext_of_applyState fun σ => ?_
        erw [pirateChannel_applyState, pirateChannel_applyState]
        rfl
      rw [hch]
      rfl
    rw [hpir, hpir]
    rfl
  -- Endpoint `H n (S1.ℓ_dk n) = normalFormExpandedScheme.cloneProb adv n`.
  have hHL : ∀ n, H n (S1.ℓ_dk n) =
      (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).cloneProb adv n := by
    intro n
    dsimp only [H, G]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [QuantumEncScheme.cloneProb_eq, normalFormExpandedScheme_genDist_eq]
    erw [sum_pmf_map_toReal
        (pairPMF (S1.genDist n) (prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n)))
        (fun ω => nfKeyMap S1 S_re n ω.1 ω.2)]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    let splitAct : KeysTy n ≃ (Fin (S1.ℓ_dk n) → KPairTy n) × (Fin (S1.ℓ_dk n) → KPairTy n) :=
      { toFun := fun keys =>
          (fun i => if p1.2 i then (keys i).2 else (keys i).1,
           fun i => if p1.2 i then (keys i).1 else (keys i).2)
        invFun := fun p i => if p1.2 i then (p.2 i, p.1 i) else (p.1 i, p.2 i)
        left_inv := fun keys => funext fun i => by cases hbi : p1.2 i <;> simp [hbi]
        right_inv := fun p => Prod.ext
          (funext fun i => by cases hbi : p1.2 i <;> simp [hbi])
          (funext fun i => by cases hbi : p1.2 i <;> simp [hbi]) }
    have hsplit_wt : ∀ p : (Fin (S1.ℓ_dk n) → KPairTy n) × (Fin (S1.ℓ_dk n) → KPairTy n),
        (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n))
          (splitAct.symm p)).toReal =
        (prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n) p.1).toReal *
          (prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n) p.2).toReal := fun p => by
      simp only [prodPMF_toReal, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [splitAct, Equiv.coe_fn_symm_mk]
      cases hbi : p1.2 i
      · simp only [Bool.false_eq_true, ↓reduceIte, pairPMF_toReal]
      · simp only [↓reduceIte, pairPMF_toReal, mul_comm]
    have hsum_eq :
        (∑ keys : KeysTy n,
          (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
            ((1 / 2 : ℝ) *
              piratesWinProb adv n (expandedKeyMap S1 S_re n p1 keys).2 false
                (adv.C.runTwoPhase n
                  (nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n
                    (ekPairsOf n keys) p1.2 (S1.ℓ_dk n))
                  (fun mm => tensorPowQubits (t n)
                    (nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys) p1.2
                      (S1.ℓ_dk n) (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1))) +
             (1 / 2 : ℝ) *
              piratesWinProb adv n (expandedKeyMap S1 S_re n p1 keys).2 true
                (adv.C.runTwoPhase n
                  (nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n
                    (ekPairsOf n keys) p1.2 (S1.ℓ_dk n))
                  (fun mm => tensorPowQubits (t n)
                    (nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys) p1.2
                      (S1.ℓ_dk n) (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2))))) =
        ∑ act : Fin (S1.ℓ_dk n) → KPairTy n,
          (prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n) act).toReal *
            ((1 / 2 : ℝ) *
              piratesWinProb adv n (nfKeyMap S1 S_re n p1 act).2 false
                (adv.C.runTwoPhase n
                  ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                    (nfKeyMap S1 S_re n p1 act).1)
                  (fun mm => tensorPowQubits (t n)
                    ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                      (nfKeyMap S1 S_re n p1 act).1 (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1))) +
             (1 / 2 : ℝ) *
              piratesWinProb adv n (nfKeyMap S1 S_re n p1 act).2 true
                (adv.C.runTwoPhase n
                  ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                    (nfKeyMap S1 S_re n p1 act).1)
                  (fun mm => tensorPowQubits (t n)
                    ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                      (nfKeyMap S1 S_re n p1 act).1 (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2)))) := by
      rw [← Equiv.sum_comp splitAct.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun act _ => ?_
      by_cases hact0 : prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n) act = 0
      · simp only [hsplit_wt, hact0, ENNReal.toReal_zero, zero_mul, Finset.sum_const_zero]
      · have hactSupp : ∀ i : Fin (S1.ℓ_dk n), act i ∈ (S_re.genDist n).support := by
          have hm : act ∈ (prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n)).support := hact0
          exact (mem_support_prodPMF _ _).mp hm
        have hnf_supp := (QuantumEncScheme.isNormalForm_iff_support S_re).mp hre_nf
        have hcast : ∀ i : Fin (S1.ℓ_dk n),
            bitEquiv (finCongr (congrFun hre_ekdk n).symm) (act i).2 = (act i).1 := fun i =>
          (hnf_supp.2 n (act i).1 (act i).2 (hactSupp i)).symm
        have hterm : ∀ inact : Fin (S1.ℓ_dk n) → KPairTy n,
            (expandedKeyMap S1 S_re n p1 (splitAct.symm (act, inact))).2 =
              (nfKeyMap S1 S_re n p1 act).2 ∧
            nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n
                (ekPairsOf n (splitAct.symm (act, inact))) p1.2 (S1.ℓ_dk n) =
              (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                (nfKeyMap S1 S_re n p1 act).1 := by
          intro inact
          refine ⟨?_, funext fun m => ?_⟩
          · rw [expandedKeyMap_snd, nfKeyMap_snd]
            dsimp only [splitAct, Equiv.coe_fn_symm_mk]
            refine congrArg (fun x => appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_dk n) x)
              p1.2) (funext fun i => ?_)
            cases p1.2 i <;> simp
          · refine nfHybEncOracle_full_eq S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm n
              (ekPairsOf n (splitAct.symm (act, inact)))
              (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_dk n) fun i => (act i).2) p1.2 ?_ m
            rw [packBlocks_cast_eq_of_normalForm hre_ekdk (S1.ℓ_dk n) n act hcast]
            congr 1; funext i
            dsimp only [ekPairsOf, splitAct, Equiv.coe_fn_symm_mk]
            cases p1.2 i <;> simp
        have hsum_inact :
            (∑ inact : Fin (S1.ℓ_dk n) → KPairTy n,
              (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n))
                (splitAct.symm (act, inact))).toReal *
                ((1 / 2 : ℝ) *
                  piratesWinProb adv n (expandedKeyMap S1 S_re n p1
                    (splitAct.symm (act, inact))).2 false
                    (adv.C.runTwoPhase n
                      (nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n
                        (ekPairsOf n (splitAct.symm (act, inact))) p1.2 (S1.ℓ_dk n))
                      (fun mm => tensorPowQubits (t n)
                        (nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n
                          (ekPairsOf n (splitAct.symm (act, inact))) p1.2 (S1.ℓ_dk n)
                          (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1))) +
                 (1 / 2 : ℝ) *
                  piratesWinProb adv n (expandedKeyMap S1 S_re n p1
                    (splitAct.symm (act, inact))).2 true
                    (adv.C.runTwoPhase n
                      (nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n
                        (ekPairsOf n (splitAct.symm (act, inact))) p1.2 (S1.ℓ_dk n))
                      (fun mm => tensorPowQubits (t n)
                        (nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n
                          (ekPairsOf n (splitAct.symm (act, inact))) p1.2 (S1.ℓ_dk n)
                          (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2))))) =
            (∑ inact : Fin (S1.ℓ_dk n) → KPairTy n,
              (prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n) inact).toReal) *
              ((prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n) act).toReal *
                ((1 / 2 : ℝ) *
                  piratesWinProb adv n (nfKeyMap S1 S_re n p1 act).2 false
                    (adv.C.runTwoPhase n
                      ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                        (nfKeyMap S1 S_re n p1 act).1)
                      (fun mm => tensorPowQubits (t n)
                        ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                          (nfKeyMap S1 S_re n p1 act).1
                          (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1))) +
                 (1 / 2 : ℝ) *
                  piratesWinProb adv n (nfKeyMap S1 S_re n p1 act).2 true
                    (adv.C.runTwoPhase n
                      ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                        (nfKeyMap S1 S_re n p1 act).1)
                      (fun mm => tensorPowQubits (t n)
                        ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
                          (nfKeyMap S1 S_re n p1 act).1
                          (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2))))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun inact _ => ?_
          rw [hsplit_wt (act, inact), (hterm inact).1, (hterm inact).2]
          ring
        rw [hsum_inact, sum_pmf_toReal, one_mul]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun act _ => ?_
    rw [pairPMF_toReal, mul_assoc]
    rfl
  -- Averaging argument: pick maximizing `(jStar, p1Star, keysStar, bStar)` for each `n`.
  have hpick : ∀ n, ∃ (j : ℕ) (p1 : P1Ty n) (keys : KeysTy n) (b : Bool),
      (0 < S1.ℓ_dk n → j < S1.ℓ_dk n) ∧
      |H n (S1.ℓ_dk n) - H n 0| ≤ (S1.ℓ_dk n : ℝ) *
        |(∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
            (if h : j < S1.ℓ_dk n then
              G n p1 (nfUpdateInactKey p1.2 ⟨j, h⟩ keys kStar) b (j + 1) else 0)) -
         (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
            (if h : j < S1.ℓ_dk n then
              G n p1 (nfUpdateInactKey p1.2 ⟨j, h⟩ keys kStar) b j else 0))| := by
    intro n
    by_cases hL : 0 < S1.ℓ_dk n
    · have htele : |H n (S1.ℓ_dk n) - H n 0| ≤
          ∑ j : Fin (S1.ℓ_dk n), |H n (j.val + 1) - H n j.val| := by
        have hsum_t : H n (S1.ℓ_dk n) - H n 0 =
            ∑ j : Fin (S1.ℓ_dk n), (H n (j.val + 1) - H n j.val) := by
          rw [Fin.sum_univ_eq_sum_range (fun j => H n (j + 1) - H n j)]
          exact (Finset.sum_range_sub (fun j => H n j) (S1.ℓ_dk n)).symm
        rw [hsum_t]
        exact Finset.abs_sum_le_sum_abs _ _
      have hneJ : (Finset.univ : Finset (Fin (S1.ℓ_dk n))).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
      obtain ⟨jFin, _, hjMax⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin (S1.ℓ_dk n) => |H n (j.val + 1) - H n j.val|) hneJ
      let Δ (p1 : P1Ty n) (keys : KeysTy n) (b : Bool) : ℝ :=
        |(∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) b (jFin.val + 1)) -
         (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) b jFin.val)|
      have hneT : (Finset.univ : Finset ((P1Ty n × KeysTy n) × Bool)).Nonempty :=
        ⟨(((fun _ => false, fun _ => false),
           fun _ => ((fun _ => false, fun _ => false), (fun _ => false, fun _ => false))),
          false), Finset.mem_univ _⟩
      obtain ⟨⟨⟨p1S, keysS⟩, bS⟩, _, hTMax⟩ := Finset.exists_max_image Finset.univ
        (fun x : (P1Ty n × KeysTy n) × Bool => Δ x.1.1 x.1.2 x.2) hneT
      have hstep : |H n (jFin.val + 1) - H n jFin.val| ≤ Δ p1S keysS bS := by
        have hrew : ∀ r : ℕ, H n r =
            ∑ p1 : P1Ty n, (S1.genDist n p1).toReal *
              ∑ keys : KeysTy n,
                (prodPMF (ι := Fin (S1.ℓ_dk n))
                  (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
                ((1 / 2 : ℝ) * (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                    G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) false r) +
                 (1 / 2 : ℝ) * (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                    G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) true r)) := by
          intro r
          dsimp only [H]
          refine Finset.sum_congr rfl fun p1 _ => ?_
          congr 1
          have hF := nfSum_updateInactKey (S_re := S_re) p1.2 jFin
            (fun keys => (1 / 2 : ℝ) * G n p1 keys false r + (1 / 2 : ℝ) * G n p1 keys true r)
          rw [← hF]
          refine Finset.sum_congr rfl fun keys _ => ?_
          congr 1
          have hadd : ∀ f g : KPairTy n → ℝ,
              (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                ((1 / 2 : ℝ) * f kStar + (1 / 2 : ℝ) * g kStar)) =
              (1 / 2 : ℝ) * (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal * f kStar) +
              (1 / 2 : ℝ) * (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal * g kStar) := by
            intro f g
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun kStar _ => by ring
          exact hadd _ _
        rw [hrew (jFin.val + 1), hrew jFin.val, ← Finset.sum_sub_distrib]
        calc |∑ p1 : P1Ty n, _|
            ≤ ∑ p1 : P1Ty n, |(S1.genDist n p1).toReal * _ - (S1.genDist n p1).toReal * _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p1 : P1Ty n, (S1.genDist n p1).toReal * Δ p1S keysS bS := by
              refine Finset.sum_le_sum fun p1 _ => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              rw [← Finset.sum_sub_distrib]
              calc |∑ keys : KeysTy n, _|
                  ≤ ∑ keys : KeysTy n,
                      |(prodPMF (ι := Fin (S1.ℓ_dk n))
                        (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal * _ -
                       (prodPMF (ι := Fin (S1.ℓ_dk n))
                        (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal * _| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ keys : KeysTy n,
                      (prodPMF (ι := Fin (S1.ℓ_dk n))
                        (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
                      Δ p1S keysS bS := by
                    refine Finset.sum_le_sum fun keys _ => ?_
                    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    have hsplit : ((1 / 2 : ℝ) * (∑ kStar, (S_re.genDist n kStar).toReal *
                            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) false (jFin.val + 1)) +
                          (1 / 2 : ℝ) * (∑ kStar, (S_re.genDist n kStar).toReal *
                            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) true (jFin.val + 1))) -
                        ((1 / 2 : ℝ) * (∑ kStar, (S_re.genDist n kStar).toReal *
                            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) false jFin.val) +
                          (1 / 2 : ℝ) * (∑ kStar, (S_re.genDist n kStar).toReal *
                            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) true jFin.val)) =
                        (1 / 2 : ℝ) * ((∑ kStar, (S_re.genDist n kStar).toReal *
                            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) false (jFin.val + 1)) -
                          (∑ kStar, (S_re.genDist n kStar).toReal *
                            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) false jFin.val)) +
                        (1 / 2 : ℝ) * ((∑ kStar, (S_re.genDist n kStar).toReal *
                            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) true (jFin.val + 1)) -
                          (∑ kStar, (S_re.genDist n kStar).toReal *
                            G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) true jFin.val)) := by
                      ring
                    rw [hsplit]
                    have htri := abs_add_le
                      ((1 / 2 : ℝ) * ((∑ kStar, (S_re.genDist n kStar).toReal *
                          G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) false (jFin.val + 1)) -
                        (∑ kStar, (S_re.genDist n kStar).toReal *
                          G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) false jFin.val)))
                      ((1 / 2 : ℝ) * ((∑ kStar, (S_re.genDist n kStar).toReal *
                          G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) true (jFin.val + 1)) -
                        (∑ kStar, (S_re.genDist n kStar).toReal *
                          G n p1 (nfUpdateInactKey p1.2 jFin keys kStar) true jFin.val)))
                    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at htri
                    have hF := hTMax ((p1, keys), false) (Finset.mem_univ _)
                    have hT := hTMax ((p1, keys), true) (Finset.mem_univ _)
                    dsimp only [Δ] at hF hT ⊢
                    linarith
                _ = (∑ keys : KeysTy n,
                      (prodPMF (ι := Fin (S1.ℓ_dk n))
                        (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal) *
                    Δ p1S keysS bS := (Finset.sum_mul _ _ _).symm
                _ = Δ p1S keysS bS := by rw [sum_pmf_toReal, one_mul]
          _ = (∑ p1 : P1Ty n, (S1.genDist n p1).toReal) * Δ p1S keysS bS :=
              (Finset.sum_mul _ _ _).symm
          _ = Δ p1S keysS bS := by rw [sum_pmf_toReal, one_mul]
      refine ⟨jFin.val, p1S, keysS, bS, fun _ => jFin.isLt, ?_⟩
      simp only [jFin.isLt, ↓reduceDIte]
      calc |H n (S1.ℓ_dk n) - H n 0|
          ≤ ∑ j : Fin (S1.ℓ_dk n), |H n (j.val + 1) - H n j.val| := htele
        _ ≤ ∑ _j : Fin (S1.ℓ_dk n), |H n (jFin.val + 1) - H n jFin.val| :=
            Finset.sum_le_sum fun j _ => hjMax j (Finset.mem_univ _)
        _ = (S1.ℓ_dk n : ℝ) * |H n (jFin.val + 1) - H n jFin.val| := by simp
        _ ≤ (S1.ℓ_dk n : ℝ) * Δ p1S keysS bS :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
    · have hL0 : S1.ℓ_dk n = 0 := by omega
      refine ⟨0, (fun _ => false, fun _ => false),
        fun _ => ((fun _ => false, fun _ => false), (fun _ => false, fun _ => false)),
        false, fun h => absurd h hL, ?_⟩
      simp [hL0]
  choose jStar p1Star keysStar bStar hjLt hAvgBd using hpick
  -- Build the multi-query pseudorandomness adversary `B : MultiQueryAdversary S_lab.ℓ_m S_lab.ℓ_ct`
  -- via `slotHybridAdv`.
  let dkFixed (n : ℕ) :
      Fin ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).ℓ_dk n) → Bool :=
    (expandedKeyMap S1 S_re n (p1Star n) (keysStar n)).2
  let encSplit (n : ℕ) : QProg (ℓ_m n) (S_lab.ℓ_m n + ℓ_m n) :=
    nfEncSplitProg (S_lab.ℓ_m n) (ℓ_m n)
  let chalSplit (n : ℕ) : QProg (ℓ_m n + ℓ_m n) (S_lab.ℓ_m n + ℓ_m n) :=
    nfChalSplitProg (S_lab.ℓ_m n) (ℓ_m n) (bStar n)
  let encJoin (n : ℕ) :
      QProg (S_lab.ℓ_ct n + ℓ_m n)
        ((normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).ℓ_ct n) :=
    if h : 0 < S1.ℓ_dk n then
      nfEncJoinProg S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n (keysStar n)) (p1Star n).2
        ⟨jStar n, hjLt n h⟩
    else
      (QProg.discard (S_lab.ℓ_ct n + ℓ_m n)).comp
        (prepareZeros (expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))
  have hEncSplitCost : PolynomiallyBounded fun n => (encSplit n).cost :=
    ((((PolynomiallyBounded.const 2).mul S_lab.polyM).add hℓm).add
      (PolynomiallyBounded.const 1)).mono_of_le fun n =>
      cost_nfEncSplitProg_le (S_lab.ℓ_m n) (ℓ_m n)
  have hChalSplitCost : PolynomiallyBounded fun n => (chalSplit n).cost :=
    ((((PolynomiallyBounded.const 2).mul S_lab.polyM).add
      ((PolynomiallyBounded.const 5).mul hℓm)).add
      (PolynomiallyBounded.const 1)).mono_of_le fun n =>
      cost_nfChalSplitProg_le (S_lab.ℓ_m n) (ℓ_m n) (bStar n)
  have hEncJoinCost : PolynomiallyBounded fun n => (encJoin n).cost := by
    have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
    have hcore_poly := polyCost_encodeCoreProg_constMsg S1 h1_m D ℓ_m hℓm
    have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
    have hM : PolynomiallyBounded fun n =>
        S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
          ℓ_m n + S1.ℓ_ct n + expPrefixW S1 h1_m D ℓ_m n + 1 :=
      ((((((S_lab.polyEk.add S_lab.polyM).add S_lab.polyCt).add S_lab.polyEnc).add hℓm).add
        S1.polyCt).add hPW).add (PolynomiallyBounded.const 1)
    have hbd := hcore_poly.add ((((PolynomiallyBounded.const 60).mul hd1).mul hd1).mul hM)
    refine hbd.mono_of_le fun n => ?_
    dsimp only [encJoin]
    set d := S1.ℓ_dk n
    set M := S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
      ℓ_m n + S1.ℓ_ct n + expPrefixW S1 h1_m D ℓ_m n + 1
    let Q := (d + 1) * (d + 1) * M
    have hd_le : d ≤ (d + 1) * (d + 1) :=
      le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
    have hdQ : d * M ≤ Q := Nat.mul_le_mul_right M hd_le
    have hM_le : M ≤ Q := Nat.le_mul_of_pos_left M (Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d))
    have h60 : 60 * (d + 1) * (d + 1) * M = 60 * Q := by dsimp only [Q]; ring
    change (encJoin n).cost ≤ (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).cost +
      60 * (d + 1) * (d + 1) * M
    dsimp only [encJoin]
    rw [h60]
    by_cases h : 0 < S1.ℓ_dk n
    · simp only [h, ↓reduceDIte]
      let coreBody : QProg (S1.ℓ_dk n + ℓ_m n)
          (expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * S_lab.ℓ_m n) :=
        ((QProg.swap (S1.ℓ_dk n) (ℓ_m n)).comp
            ((QProg.appendZero (ℓ_m n + S1.ℓ_dk n) (S1.ℓ_ct n)).comp
              (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)))).comp
          (QProg.reindex (finCongr (nfEncCoreOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))
      have hfp : (coreBody.fixParam (p1Star n).2).cost =
          ℓ_m n + 5 * S1.ℓ_dk n + coreBody.cost := by
        rw [QProg.cost_fixParam, QProg.fixParamCost_eq]
      have hph := cost_nfHybSlotPlaceholderProg_le S_lab n (S1.ℓ_dk n) (ekPairsOf n (keysStar n))
        (p1Star n).2 ⟨jStar n, hjLt n h⟩
      have hcost_in : coreBody.cost =
          (S1.ℓ_dk n + ℓ_m n) + (S1.ℓ_ct n +
            (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).cost) +
            (expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * S_lab.ℓ_m n) := by
        dsimp only [coreBody]
        erw [QProg.cost_comp, QProg.cost_comp, QProg.cost_comp, QProg.cost_swap,
          QProg.cost_appendZero, QProg.cost_reindex]
        rfl
      have hcost_j :
          (nfEncJoinProg S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n (keysStar n)) (p1Star n).2
            ⟨jStar n, hjLt n h⟩).cost ≤
          (coreBody.fixParam (p1Star n).2).cost +
          (S_lab.ℓ_ct n + (expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * S_lab.ℓ_m n)) +
          ((nfHybSlotPlaceholderProg S_lab n (S1.ℓ_dk n) (ekPairsOf n (keysStar n)) (p1Star n).2
              ⟨jStar n, hjLt n h⟩).cost +
            (4 * S_lab.ℓ_ct n + 4 * (S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))) := by
        have hle := cost_nfEncJoinProg_le S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n (keysStar n))
          (p1Star n).2 ⟨jStar n, hjLt n h⟩
        dsimp only [coreBody, S_lab] at hle ⊢
        omega
      have ha1 : S1.ℓ_dk n * S_lab.ℓ_m n ≤ Q :=
        le_trans (Nat.mul_le_mul_left d (by omega : S_lab.ℓ_m n ≤ M)) hdQ
      have ha2 : S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) ≤ 2 * Q :=
        calc d * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)
            ≤ d * (2 * M) := Nat.mul_le_mul_left d (by omega)
          _ = 2 * (d * M) := by ring
          _ ≤ 2 * Q := Nat.mul_le_mul_left 2 hdQ
      have ha3 : S1.ℓ_dk n ≤ Q := le_trans (Nat.le_mul_of_pos_right d (by omega : 0 < M)) hdQ
      have ha4 : (nfHybSlotPlaceholderProg S_lab n (S1.ℓ_dk n) (ekPairsOf n (keysStar n))
          (p1Star n).2 ⟨jStar n, hjLt n h⟩).cost ≤ 20 * Q := by
        have hph' : (nfHybSlotPlaceholderProg S_lab n (S1.ℓ_dk n) (ekPairsOf n (keysStar n))
            (p1Star n).2 ⟨jStar n, hjLt n h⟩).cost ≤
            20 * (d + 1) * (d + 1) *
              (S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + 1) := hph
        have h1 : 20 * (d + 1) * (d + 1) *
            (S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + 1) ≤
            20 * (d + 1) * (d + 1) * M := Nat.mul_le_mul_left _ (by omega)
        have h2 : 20 * (d + 1) * (d + 1) * M = 20 * Q := by dsimp only [Q]; ring
        omega
      refine le_trans hcost_j ?_
      omega
    · simp only [h, ↓reduceDIte]
      erw [QProg.cost_comp, QProg.cost_discard]
      have hz := cost_prepareZeros
        (expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))
      have hd0 : d = 0 := by omega
      have h0 : S1.ℓ_dk n = 0 := hd0
      erw [hz]
      conv_lhs => rw [h0]
      simp only [Nat.zero_mul, Nat.add_zero]
      omega
  let B : MultiQueryAdversary S_lab.ℓ_m S_lab.ℓ_ct :=
    slotHybridAdv ht ht' adv dkFixed bStar S_lab.ℓ_m S_lab.ℓ_ct ℓ_m
      S_lab.polyM S_lab.polyCt hℓm encSplit chalSplit encJoin
      hEncSplitCost hChalSplitCost hEncJoinCost
  obtain ⟨ε₀, hε₀, hb₀⟩ := hSlab_pr.multiChallenge_negligible B
  refine ⟨fun n => (S1.ℓ_dk n : ℝ≥0) * ε₀ n, hε₀.polynomiallyBounded_mul S1.polyDk, fun n => ?_⟩
  rw [← hHL n, ← hH0 n]
  by_cases hLpos : 0 < S1.ℓ_dk n
  · let jFin : Fin (S1.ℓ_dk n) := ⟨jStar n, hjLt n hLpos⟩
    have hdk_eq : ∀ kStar : KPairTy n,
        (expandedKeyMap S1 S_re n (p1Star n)
          (nfUpdateInactKey (p1Star n).2 jFin (keysStar n) kStar)).2 = dkFixed n := by
      intro kStar
      dsimp only [dkFixed]
      rw [expandedKeyMap_snd, expandedKeyMap_snd]
      refine congrArg (fun x => appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_dk n) x)
        (p1Star n).2) (funext fun i => ?_)
      by_cases hi : i = jFin
      · subst hi
        rw [nfUpdateInactKey_self]
        cases (p1Star n).2 jFin <;> rfl
      · rw [nfUpdateInactKey_of_ne _ _ _ _ hi]
    have hB_eval : ∀ (isMixed : Bool) (kStar : KPairTy n),
        (measureFirstBit (by omega)
          (B.run n (if isMixed then fun _ => maxMixedQubits (S_lab.ℓ_ct n)
                    else S_lab.encState n kStar.1)) true).toReal =
        G n (p1Star n) (nfUpdateInactKey (p1Star n).2 jFin (keysStar n) kStar) (bStar n)
          (if isMixed then jStar n + 1 else jStar n) := by
      intro isMixed kStar
      let O : (Fin (S_lab.ℓ_m n) → Bool) → QubitState (S_lab.ℓ_ct n) :=
        if isMixed then fun _ => maxMixedQubits (S_lab.ℓ_ct n) else S_lab.encState n kStar.1
      have hsim := slotHybridAdv_eval_measureFirstBit ht ht' adv dkFixed bStar
        S_lab.ℓ_m S_lab.ℓ_ct ℓ_m S_lab.polyM S_lab.polyCt hℓm
        encSplit chalSplit encJoin hEncSplitCost hChalSplitCost hEncJoinCost n O
      refine hsim.trans ?_
      dsimp only [G]
      rw [hdk_eq kStar]
      let keys' := nfUpdateInactKey (p1Star n).2 jFin (keysStar n) kStar
      have hinactK : (if (p1Star n).2 jFin then (ekPairsOf n keys' jFin).1
            else (ekPairsOf n keys' jFin).2) = kStar.1 := by
        dsimp only [keys', ekPairsOf]
        rw [nfUpdateInactKey_self]
        cases (p1Star n).2 jFin <;> rfl
      have hph_eq : nfHybSlotPlaceholderProg S_lab n (S1.ℓ_dk n) (ekPairsOf n (keysStar n))
            (p1Star n).2 jFin =
          nfHybSlotPlaceholderProg S_lab n (S1.ℓ_dk n) (ekPairsOf n keys') (p1Star n).2 jFin := by
        refine nfHybSlotPlaceholderProg_congr_inact S_lab n (S1.ℓ_dk n)
          (ekPairsOf n (keysStar n)) (ekPairsOf n keys') (p1Star n).2 jFin ?_ ?_
        · dsimp only [keys', ekPairsOf]
          rw [nfUpdateInactKey_self]
          cases (p1Star n).2 jFin <;> rfl
        · intro i hik
          dsimp only [keys', ekPairsOf]
          rw [nfUpdateInactKey_of_ne _ _ _ _ hik]
      have hjoin_eq : nfEncJoinProg S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n (keysStar n))
            (p1Star n).2 jFin =
          nfEncJoinProg S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys') (p1Star n).2 jFin :=
        nfEncJoinProg_congr_placeholder S1 h1_m D S_re h1_re ℓ_m hℓm n _ _ _ _ hph_eq
      have hO0 : O (fun _ => false) =
          (if isMixed then maxMixedQubits (S_lab.ℓ_ct n)
           else S_lab.encState n
             (if (p1Star n).2 jFin then (ekPairsOf n keys' jFin).1
              else (ekPairsOf n keys' jFin).2) (fun _ => false)) := by
        dsimp only [O]
        have hinactK' : (if (p1Star n).2 jFin then (ekPairsOf n keys' jFin).1
              else (ekPairsOf n keys' jFin).2) = (kStar.1 : Fin (S_lab.ℓ_ek n) → Bool) :=
          hinactK
        cases isMixed
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact congrArg (fun k => S_lab.encState n k (fun _ => false)) hinactK'.symm
        · simp only [↓reduceIte]
      have hEncEq : inducedSlotOracle (encSplit n) (encJoin n) O =
          nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys') (p1Star n).2
            (if isMixed then jStar n + 1 else jStar n) := by
        funext m
        rw [inducedSlotOracle_apply]
        dsimp only [encSplit, encJoin]
        simp only [hLpos, ↓reduceDIte]
        rw [eval_nfEncSplitProg_basisState, classicalOracleStep_applyState_joinState_basisState,
          hO0, hjoin_eq]
        exact eval_nfEncJoinProg_joinState S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys')
          (p1Star n).2 jFin isMixed m
      have hChalEq : inducedSlotOracle (chalSplit n) (encJoin n) O =
          fun mm => nfHybEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys') (p1Star n).2
            (if isMixed then jStar n + 1 else jStar n)
            (if bStar n then (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2
             else (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1) := by
        funext mm
        rw [inducedSlotOracle_apply]
        dsimp only [chalSplit, encJoin]
        simp only [hLpos, ↓reduceDIte]
        rw [eval_nfChalSplitProg_basisState, classicalOracleStep_applyState_joinState_basisState,
          hO0, hjoin_eq]
        exact eval_nfEncJoinProg_joinState S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsOf n keys')
          (p1Star n).2 jFin isMixed _
      exact congrArg (piratesWinProb adv n (dkFixed n) (bStar n))
        (congrArg₂ (adv.C.runTwoPhase n) hEncEq
          (funext fun mm => congrArg (tensorPowQubits (t n)) (congrFun hChalEq mm)))
    have hGenEq : S_lab.genDist n = S_re.genDist n :=
      S_re.repeatBits_genDist h1_re (expCLabLen S1 h1_m D ℓ_m)
        (polyExpCLabLen S1 h1_m D ℓ_m hℓm) n
    have hMixed_eq :
        (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
          (if h : jStar n < S1.ℓ_dk n then
            G n (p1Star n) (nfUpdateInactKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
              (bStar n) (jStar n + 1) else 0)) =
        (∑ p : (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_dk n) → Bool),
          (S_lab.genDist n p).toReal *
            (measureFirstBit (by omega)
              (B.run n fun _ => maxMixedQubits (S_lab.ℓ_ct n)) true).toReal) := by
      refine Finset.sum_congr rfl fun kStar _ => ?_
      simp only [hjLt n hLpos, ↓reduceDIte]
      have hM := hB_eval true kStar
      simp only [↓reduceIte] at hM
      rw [hM, hGenEq]; rfl
    have hReal_eq :
        (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
          (if h : jStar n < S1.ℓ_dk n then
            G n (p1Star n) (nfUpdateInactKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
              (bStar n) (jStar n) else 0)) =
        (∑ p : (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_dk n) → Bool),
          (S_lab.genDist n p).toReal *
            (measureFirstBit (by omega) (B.run n (S_lab.encState n p.1)) true).toReal) := by
      refine Finset.sum_congr rfl fun kStar _ => ?_
      simp only [hjLt n hLpos, ↓reduceDIte]
      have hR := hB_eval false kStar
      simp only [Bool.false_eq_true, ↓reduceIte] at hR
      rw [hR, hGenEq]; rfl
    have hstep :
        |(∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
            (if h : jStar n < S1.ℓ_dk n then
              G n (p1Star n) (nfUpdateInactKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
                (bStar n) (jStar n + 1) else 0)) -
         (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
            (if h : jStar n < S1.ℓ_dk n then
              G n (p1Star n) (nfUpdateInactKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
                (bStar n) (jStar n) else 0))| ≤ (ε₀ n : ℝ) := by
      rw [hMixed_eq, hReal_eq, abs_sub_comm]
      exact hb₀ n
    calc |H n (S1.ℓ_dk n) - H n 0|
        ≤ (S1.ℓ_dk n : ℝ) *
            |(∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                (if h : jStar n < S1.ℓ_dk n then
                  G n (p1Star n) (nfUpdateInactKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
                    (bStar n) (jStar n + 1) else 0)) -
             (∑ kStar : KPairTy n, (S_re.genDist n kStar).toReal *
                (if h : jStar n < S1.ℓ_dk n then
                  G n (p1Star n) (nfUpdateInactKey (p1Star n).2 ⟨jStar n, h⟩ (keysStar n) kStar)
                    (bStar n) (jStar n) else 0))| := hAvgBd n
      _ ≤ (S1.ℓ_dk n : ℝ) * (ε₀ n : ℝ) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (((S1.ℓ_dk n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := by push_cast; rfl
  · have hL0 : S1.ℓ_dk n = 0 := by omega
    have hle := hAvgBd n
    simp only [hL0, Nat.cast_zero, zero_mul] at hle ⊢
    exact hle

/-- **Reusable `t → t'` uncloneability of Construction 2 (`main.tex` L646–657)**:
if `S1` is a `t → t'` uncloneable bit, `D` is a correct and secure DQRE, and `S_re` is a
normal-form pseudorandom SKE (with `∀ n, 1 ≤ S_re.ℓ_m n`), then `normalFormExpandedScheme` is
reusable `t → t'` uncloneable secure. -/
theorem normalFormExpandedScheme_isReusableUncloneable
    (S1 : QuantumEncScheme) (t t' : ℕ → ℕ)
    (h1_sec : S1.IsUncloneableBit t t')
    (D : DQRE) (hD_corr : D.IsCorrect) (hD_sec : D.IsSecure)
    (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (hre_nf : S_re.IsNormalForm) (hre_pr : S_re.IsPseudorandom)
    (ℓ_m : ℕ → ℕ)
    (hℓm : PolynomiallyBounded ℓ_m) (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t') :
    (normalFormExpandedScheme S1 h1_sec.1 D S_re h1_re hre_ekdk ℓ_m hℓm).IsReusableUncloneable
      t t' := by
  have hre_cpa : S_re.IsReusableINDCPA := hre_pr.isReusableINDCPA
  have hre_supp := (QuantumEncScheme.isNormalForm_iff_support S_re).mp hre_nf
  have hcorr :
      (normalFormExpandedScheme S1 h1_sec.1 D S_re h1_re hre_ekdk ℓ_m hℓm).IsCorrect :=
    normalFormExpandedScheme_isCorrect S1 h1_sec.1 D hD_corr S_re h1_re hre_ekdk hre_supp.2
      hre_pr.1 ℓ_m hℓm
  have hexp_sec : (expandedScheme S1 h1_sec.1 D S_re h1_re ℓ_m hℓm).IsReusableUncloneable t t' :=
    expandedScheme_isReusableUncloneable S1 t t' h1_sec D hD_corr hD_sec S_re h1_re hre_cpa
      ℓ_m hℓm ht ht'
  refine ⟨hcorr, fun adv => ?_⟩
  obtain ⟨ε₁, hε₁, hbd₁⟩ := abs_nfCloneProb_sub_expandedCloneProb_le_negl S1 h1_sec.1 D S_re h1_re
    hre_ekdk hre_nf hre_pr ℓ_m t t' hℓm ht ht' adv
  obtain ⟨ε₂, hε₂, hbd₂⟩ := hexp_sec.2 (nfAdvToExpanded adv)
  refine ⟨fun n => ε₁ n + ε₂ n, hε₁.add hε₂, fun n => ?_⟩
  have h1 : (normalFormExpandedScheme S1 h1_sec.1 D S_re h1_re hre_ekdk ℓ_m hℓm).cloneProb adv n -
      (expandedScheme S1 h1_sec.1 D S_re h1_re ℓ_m hℓm).cloneProb (nfAdvToExpanded adv) n ≤
      (ε₁ n : ℝ) := le_trans (le_abs_self _) (hbd₁ n)
  have h2 := hbd₂ n
  have hcast : ((ε₁ n + ε₂ n : ℝ≥0) : ℝ) = (ε₁ n : ℝ) + (ε₂ n : ℝ) := by push_cast; ring
  linarith

/-- **Corollary 3.8 (`cor:pseudorandom`, `main.tex` L610–658)**: Let `t(λ), t'(λ), ℓ_m(λ)` be
polynomials. Assuming the cited DCRE and DQRE existence theorems (`thm:dcre` and `thm:dqre` via
`cor_dqre`), if there exists a `t → t'` uncloneable bit and a normal-form, pseudorandom symmetric
encryption scheme (with non-empty message length `∀ n, 1 ≤ S_re.ℓ_m n`; note that
`IsPseudorandom` implies `IsReusableINDCPA` via `IsPseudorandom.isReusableINDCPA`), then there
exists a normal-form symmetric encryption scheme with reusable `t → t'` uncloneable security for
`ℓ_m(λ)`-bit messages. -/
theorem cor_pseudorandom
    (hthm_dcre : (∃ S : QuantumEncScheme, S.IsReusableINDCPA) → DCREExists)
    (hthm_dqre : DCREExists → DQREExists)
    (t t' ℓ_m : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t') (hℓm : PolynomiallyBounded ℓ_m)
    (h1 : ∃ S1 : QuantumEncScheme, S1.IsUncloneableBit t t')
    (hSKE : ∃ S_re : QuantumEncScheme,
      (∀ n, 1 ≤ S_re.ℓ_m n) ∧ S_re.IsNormalForm ∧ S_re.IsPseudorandom) :
    ∃ S : QuantumEncScheme, S.ℓ_m = ℓ_m ∧ S.IsNormalForm ∧ S.IsReusableUncloneable t t' := by
  rcases h1 with ⟨S1, hS1⟩
  rcases hSKE with ⟨S_re, h1_re, hre_nf, hre_pr⟩
  have hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk :=
    ((QuantumEncScheme.isNormalForm_iff_support S_re).mp hre_nf).1
  obtain ⟨D, hD_corr, hD_sec⟩ := cor_dqre hthm_dcre hthm_dqre ⟨S_re, hre_pr.isReusableINDCPA⟩
  exact ⟨normalFormExpandedScheme S1 hS1.1 D S_re h1_re hre_ekdk ℓ_m hℓm, rfl,
    normalFormExpandedScheme_isNormalForm S1 hS1.1 D S_re h1_re hre_ekdk ℓ_m hℓm,
    normalFormExpandedScheme_isReusableUncloneable S1 t t' hS1 D hD_corr hD_sec S_re h1_re
      hre_ekdk hre_nf hre_pr ℓ_m hℓm ht ht'⟩

end

end Papers.arxiv_2605_27647
