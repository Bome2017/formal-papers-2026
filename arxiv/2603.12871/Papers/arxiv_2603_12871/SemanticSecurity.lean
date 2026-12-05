module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12871.Defs
public import Papers.arxiv_2603_12871.EpochTree
public import Papers.arxiv_2603_12871.FSAnon
public import Papers.arxiv_2603_12871.HIBEReduction
public import Papers.arxiv_2603_12871.Ratchet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Semantic Security (`fs-CPA`) of FoSAM (Section 6.1)

This module formalizes the semantic security analysis in Section 6.1 (`main.tex:690–695`) of
*FoSAM: Forward Secret Messaging in Ad-Hoc Networks* (`arXiv:2603.12871`), establishing that
Canetti's HIBE-to-`ke-PKE` transformation combined with a one-time IND-CPA symmetric cipher (DEM)
yields a forward-secure CPA (`fs-CPA`, Definition 2) encryption scheme.

## Main definitions

* `Papers.arxiv_2603_12871.fsCPARandKeyHybrid`: random-key hybrid between the `false` and `true`
  `fs-CPA` trials using a real HIBE ciphertext paired with an independent random HIBE key.
* `Papers.arxiv_2603_12871.fsCPAToINDHIDAdv`: oracle-PPT reduction from `fs-CPA` to
  `IND-HID-CPA` for Canetti's binary-tree forward-secret transformation (`Canetti et al. 2003,
  Theorem 4`, cited at `main.tex:693`).
* `Papers.arxiv_2603_12871.fsCPAToDEMAdv`: PPT reduction from `fsCPARandKeyHybrid` to the
  one-time IND-CPA security of the symmetric cipher `E`.

## Main results

* `Papers.arxiv_2603_12871.computableInPolyTime_eqLength`: polynomial-time computability of the
  standard equal-length message predicate `m₀.length == m₁.length`.
* `Papers.arxiv_2603_12871.fosamKePKE_isFSCPA_of_isINDHIDCPA`: for any fixed tree depth `D`,
  Canetti's transformation `fosamKePKE H E (fun _ => D)` is `fs-CPA` secure whenever `H` is
  delegation-invariant, PPT, and `IND-HID-CPA` secure, and `E` is PPT and one-time IND-CPA secure.
* `Papers.arxiv_2603_12871.fosamKePKE_isFSCPA`: end-to-end semantic security of FoSAM from
  `PR-HID-CPA` security of the underlying HIBE (`main.tex:690–695`).
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Helper Lemmas and Bounded Finite-Epoch Combinators -/

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

private theorem unframe_encPair_bits (a b : List Bool) :
    unframe (encPair encBits encBits (a, b)) = a := by
  simp [encPair_apply, encBits_apply, unframe_frame_append]

private theorem dropFrame_encPair_bits (a b : List Bool) :
    dropFrame (encPair encBits encBits (a, b)) = b := by
  simp [encPair_apply, encBits_apply, dropFrame_frame_append]

/-- Default message-validity predicate (`m₀.length == m₁.length`) is polynomial-time computable. -/
theorem computableInPolyTime_eqLength :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.1.length == p.2.2.length)
      (encPair encUnary (encPair encBits encBits)) encBool := by
  let e := encPair encUnary (encPair encBits encBits)
  have h0 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1.length) e encUnary :=
    ComputableInPolyTime.length_bits_comp (by polytime)
  have h1 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.length) e encUnary :=
    ComputableInPolyTime.length_bits_comp (by polytime)
  exact ComputableInPolyTime.unary_beq h0 h1

private def ltConst : ℕ → ℕ → Bool
  | 0, _ => false
  | b + 1, x => (x == b) || ltConst b x

private theorem ltConst_eq_decide (b x : ℕ) : ltConst b x = decide (x < b) := by
  induction b with
  | zero => simp [ltConst]
  | succ b ih =>
    simp only [ltConst, ih]
    by_cases hxb : x = b
    · rw [hxb, beq_self_eq_true, Bool.true_or, decide_eq_true (Nat.lt_succ_self b)]
    · rw [beq_eq_false_iff_ne.mpr hxb, Bool.false_or]
      by_cases hlt : x < b
      · have hlt' : x < b + 1 := by omega
        rw [decide_eq_true hlt, decide_eq_true hlt']
      · have hlt' : ¬ x < b + 1 := by omega
        rw [decide_eq_false hlt, decide_eq_false hlt']

private def validEpochPair : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | b + 1, j, i => ((i == b) && ltConst b j) || validEpochPair b j i

private theorem validEpochPair_eq_decide (B j i : ℕ) :
    validEpochPair B j i = decide (j < i ∧ i < B) := by
  induction B with
  | zero => simp [validEpochPair]
  | succ b ih =>
    simp only [validEpochPair, ltConst_eq_decide, ih]
    by_cases hib : i = b
    · rw [hib, beq_self_eq_true, Bool.true_and,
        decide_eq_false (show ¬ (j < b ∧ b < b) by omega), Bool.or_false]
      simp only [Nat.lt_succ_self, and_true]
    · rw [beq_eq_false_iff_ne.mpr hib, Bool.false_and, Bool.false_or]
      by_cases hlt : j < i ∧ i < b
      · have hlt' : j < i ∧ i < b + 1 := ⟨hlt.1, by omega⟩
        rw [decide_eq_true hlt, decide_eq_true hlt']
      · have hlt' : ¬ (j < i ∧ i < b + 1) := by omega
        rw [decide_eq_false hlt, decide_eq_false hlt']

private def epochIdBounded (D : ℕ) : ℕ → ℕ → EpochId
  | 0, _ => []
  | b + 1, j => if j == b then epochId D b else epochIdBounded D b j

private theorem epochIdBounded_eq (D : ℕ) : ∀ {b j : ℕ}, j < b →
    epochIdBounded D b j = epochId D j
  | 0, _, h => by omega
  | b + 1, j, h => by
    simp only [epochIdBounded]
    by_cases hjb : j = b
    · simp [hjb]
    · simp only [beq_iff_eq, hjb, ↓reduceIte]
      exact epochIdBounded_eq D (by omega)

private def queryStackBounded (D limit : ℕ) : ℕ → ℕ → WordOracleComp PRHIDOp (List Bool)
  | 0, _ => pure []
  | b + 1, i =>
    if i == b then queryStackOracle limit (stackIds D b)
    else queryStackBounded D limit b i

private theorem queryStackBounded_eq (D limit : ℕ) : ∀ {b i : ℕ}, i < b →
    queryStackBounded D limit b i = queryStackOracle limit (stackIds D i)
  | 0, _, h => by omega
  | b + 1, i, h => by
    simp only [queryStackBounded]
    by_cases hib : i = b
    · simp [hib]
    · simp only [beq_iff_eq, hib, ↓reduceIte]
      exact queryStackBounded_eq D limit (by omega)

private def skGenStackBounded (H : HIBE) (D n : ℕ) (msk : List Bool) :
    ℕ → ℕ → ProbComp (List Bool)
  | 0, _ => pure []
  | b + 1, i =>
    if i == b then encKeyStack <$> skGenStack H n msk (stackIds D b)
    else skGenStackBounded H D n msk b i

private theorem skGenStackBounded_eq (H : HIBE) (D n : ℕ) (msk : List Bool) : ∀ {b i : ℕ}, i < b →
    skGenStackBounded H D n msk b i = encKeyStack <$> skGenStack H n msk (stackIds D i)
  | 0, _, h => by omega
  | b + 1, i, h => by
    simp only [skGenStackBounded]
    by_cases hib : i = b
    · simp [hib]
    · simp only [beq_iff_eq, hib, ↓reduceIte]
      exact skGenStackBounded_eq H D n msk (by omega)

private theorem computableInPolyTime_ltConst {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ∀ b : ℕ, ComputableInPolyTime (fun a => ltConst b (f a)) enc encBool
  | 0 => ComputableInPolyTime.const false
  | b + 1 =>
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.beq hf (ComputableInPolyTime.const b))
      (computableInPolyTime_ltConst hf b)

private theorem computableInPolyTime_validEpochPair {α : Type} {enc : α ↪ List Bool}
    {fj fi : α → ℕ} (hfj : ComputableInPolyTime fj enc encNat)
    (hfi : ComputableInPolyTime fi enc encNat) :
    ∀ B : ℕ, ComputableInPolyTime (fun a => validEpochPair B (fj a) (fi a)) enc encBool
  | 0 => ComputableInPolyTime.const false
  | b + 1 =>
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq hfi (ComputableInPolyTime.const b))
        (computableInPolyTime_ltConst hfj b))
      (computableInPolyTime_validEpochPair hfj hfi b)

private theorem computableInPolyTime_epochIdBounded (D : ℕ) {α : Type} {enc : α ↪ List Bool}
    {fj : α → ℕ} (hfj : ComputableInPolyTime fj enc encNat) :
    ∀ b : ℕ, ComputableInPolyTime (fun a => epochIdBounded D b (fj a)) enc encBits
  | 0 => ComputableInPolyTime.const []
  | b + 1 =>
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.beq hfj (ComputableInPolyTime.const b))
      (ComputableInPolyTime.const (epochId D b))
      (computableInPolyTime_epochIdBounded D hfj b)

private theorem isOraclePPTOn_queryStackOracle_local {α : Type} {input : α ↪ List Bool}
    {limit : α → ℕ} (hlimit : ComputableInPolyTime limit input encUnary)
    (ids : List EpochId) :
    IsOraclePPTOn (Operation := PRHIDOp) input encBits
      (fun a => queryStackOracle (limit a) ids) := by
  induction ids with
  | nil =>
    exact ((ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
      (Operation := PRHIDOp)).congr fun a State oracle s => by
      simp [queryStackOracle_nil]
  | cons eid rest ih =>
    have hq : IsOraclePPTOn (Operation := PRHIDOp) input encBits
        (fun a => List.take (limit a) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.uskGen, eid)) :=
      IsOraclePPTOn.query_take PRHIDOp.uskGen (ComputableInPolyTime.const eid) hlimit
    have hfst : ComputableInPolyTime (fun p : α × List Bool => p.1)
        (encPair input encBits) input := by polytime
    have hrest : IsOraclePPTOn (Operation := PRHIDOp) (encPair input encBits) encBits
        (fun p => queryStackOracle (limit p.1) rest) :=
      ih.preprocess hfst
    have hpair : IsOraclePPTOn (Operation := PRHIDOp) input
        (encPair (encPair input encBits) encBits)
        (fun a => do
          let keyEnc ← List.take (limit a) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.uskGen, eid)
          (fun b => ((a, keyEnc), b)) <$> queryStackOracle (limit a) rest) :=
      hq.bind_with (second := fun a keyEnc =>
        (fun b => ((a, keyEnc), b)) <$> queryStackOracle (limit a) rest) hrest.keep_input
    have hpost : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => encPair encBits encBits (q.1.2, q.2))
        (encPair (encPair input encBits) encBits) encBits := by
      have hp : ComputableInPolyTime
          (fun q : (α × List Bool) × List Bool => (q.1.2, q.2))
          (encPair (encPair input encBits) encBits) (encPair encBits encBits) := by polytime
      exact hp.encoding_comp
    refine (hpair.map hpost).congr fun a State oracle s => ?_
    simp only [queryStackOracle_cons, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind, encPair_apply, encBits_apply]

private theorem isOraclePPTOn_queryStackBounded (D : ℕ) {α : Type} {input : α ↪ List Bool}
    {limit : α → ℕ} {fi : α → ℕ} (hlimit : ComputableInPolyTime limit input encUnary)
    (hfi : ComputableInPolyTime fi input encNat) :
    ∀ b : ℕ, IsOraclePPTOn (Operation := PRHIDOp) input encBits
      (fun a => queryStackBounded D (limit a) b (fi a))
  | 0 => (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn (Operation := PRHIDOp)
  | b + 1 =>
    IsOraclePPTOn.cond
      (ComputableInPolyTime.beq hfi (ComputableInPolyTime.const b))
      (isOraclePPTOn_queryStackOracle_local hlimit (stackIds D b))
      (isOraclePPTOn_queryStackBounded D hlimit hfi b)

private theorem isPPTOn_skGenStack_local {H : HIBE} (hH : H.IsPPT) (ids : List EpochId) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => encKeyStack <$> skGenStack H p.1 p.2 ids) := by
  induction ids with
  | nil =>
    exact (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun p => by
      simp [skGenStack_nil]
  | cons eid rest ih =>
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, (p.2, eid)))
        (encPair encUnary encBits) (encPair encUnary (encPair encBits encBits)) := by polytime
    have hhead : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
        (fun p : ℕ × List Bool => H.skGen p.1 p.2 eid) :=
      hH.skGen.preprocess hprep
    have hcomb : IsPPTOn (encPair encUnary encBits)
        (encPair (encPair encBits encBits) encBits)
        (fun p : ℕ × List Bool => do
          let key ← H.skGen p.1 p.2 eid
          let restEnc ← encKeyStack <$> skGenStack H p.1 p.2 rest
          return (key, restEnc)) := by
      ppt
    have hpost : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          encPair (encPair encBits encBits) encBits q)
        (encPair (encPair encBits encBits) encBits) encBits :=
      ComputableInPolyTime.id'.encoding_comp
    refine (hcomb.map hpost).congr fun p => ?_
    simp only [skGenStack_cons, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, encKeyStack_cons,
      encPair_apply, encBits_apply]

private theorem isPPTOn_skGenStackBounded {H : HIBE} (hH : H.IsPPT) (D : ℕ)
    {α : Type} {input : α ↪ List Bool}
    {fn : α → ℕ} {fmsk : α → List Bool} {fi : α → ℕ}
    (hfn : ComputableInPolyTime fn input encUnary)
    (hfmsk : ComputableInPolyTime fmsk input encBits)
    (hfi : ComputableInPolyTime fi input encNat) :
    ∀ b : ℕ, IsPPTOn input encBits (fun a => skGenStackBounded H D (fn a) (fmsk a) b (fi a))
  | 0 => (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  | b + 1 =>
    IsPPTOn.cond
      (ComputableInPolyTime.beq hfi (ComputableInPolyTime.const b))
      ((isPPTOn_skGenStack_local hH (stackIds D b)).preprocess (hfn.prod hfmsk))
      (isPPTOn_skGenStackBounded hH D hfn hfmsk hfi b)

/-! ### Random-Key Hybrid and `IND-HID-CPA` Reduction -/

/-- Random-key hybrid between `fsCPATrial ... false` and `fsCPATrial ... true`: uses the real
HIBE ciphertext `cHibe` from `H.enc` at epoch `j`, but derives the symmetric key from an
independent random HIBE key `kRand ← Prod.fst <$> H.sampleKC n`. -/
def fsCPARandKeyHybrid (H : HIBE) (E : SymCipher) (D : ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (b : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← H.keyGen n
  let choice ← A.choose n keys.1
  let j := choice.1.1.1
  let i := choice.1.1.2
  let m₀ := choice.1.2.1
  let m₁ := choice.1.2.2
  if j < i ∧ i < totalEpochs D ∧ validMsg n m₀ m₁ = true then
    let kc ← H.enc n keys.1 (epochId D j)
    let kRand ← H.sampleKC n
    let cDem ← E.encrypt n (E.kdf n kRand.1) (if b then m₁ else m₀)
    let skᵢ ← encKeyStack <$> skGenStack H n keys.2 (stackIds D i)
    A.guess n choice.2 (encPair encBits encBits (kc.2, cDem)) skᵢ
  else
    return false

/-- Oracle-PPT reduction from `fs-CPA` to `IND-HID-CPA` (`Canetti et al. 2003, Theorem 4`,
`main.tex:693`): queries `Enc(epochId D j)` for the challenge epoch and `USKGen` on `stackIds D i`
for the break-in epoch `i > j`. -/
def fsCPAToINDHIDAdv (E : SymCipher) (D : ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (b : Bool) (skLimit encLimit : ℕ → ℕ) : PRHIDAdversary where
  run n pk := do
    let choice ← ProbOracleComp.sample (A.choose n pk)
    let j := choice.1.1.1
    let i := choice.1.1.2
    let m₀ := choice.1.2.1
    let m₁ := choice.1.2.2
    if validEpochPair (totalEpochs D) j i && validMsg n m₀ m₁ then
      let kcEnc ← List.take (encLimit n) <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.enc, epochIdBounded D (totalEpochs D) j)
      let skᵢ ← queryStackBounded D (skLimit n) (totalEpochs D) i
      let cDem ← ProbOracleComp.sample (E.encrypt n (E.kdf n (unframe kcEnc))
        (if b then m₁ else m₀))
      let c := encPair encBits encBits (dropFrame kcEnc, cDem)
      ProbOracleComp.sample (A.guess n choice.2 c skᵢ)
    else
      return false

private theorem isPPT_fsCPAToINDHIDAdv {E : SymCipher} (hE : E.IsPPT) (D : ℕ)
    {validMsg : ℕ → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validMsg p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    {A : FSCPAAdversary} (hA : A.IsPPT) (b : Bool)
    {skLimit encLimit : ℕ → ℕ}
    (hskLim : ComputableInPolyTime skLimit encUnary encUnary)
    (hencLim : ComputableInPolyTime encLimit encUnary encUnary) :
    (fsCPAToINDHIDAdv E D validMsg A b skLimit encLimit).IsPPT := by
  let e0 := encPair encUnary encBits
  let e1 := encPair e0 encFSCPAChoiceOut
  have hStep1 : IsOraclePPTOn (Operation := PRHIDOp) e0 encFSCPAChoiceOut
      (fun p => ProbOracleComp.sample (A.choose p.1 p.2)) :=
    hA.choose.isOraclePPTOn
  have hCond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
        validEpochPair (totalEpochs D) p.2.1.1.1 p.2.1.1.2 &&
          validMsg p.1.1 p.2.1.2.1 p.2.1.2.2)
      e1 encBool := by
    have hve : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
          validEpochPair (totalEpochs D) p.2.1.1.1 p.2.1.1.2) e1 encBool :=
      computableInPolyTime_validEpochPair (by polytime) (by polytime) (totalEpochs D)
    have hvmArg : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
          (p.1.1, (p.2.1.2.1, p.2.1.2.2)))
        e1 (encPair encUnary (encPair encBits encBits)) := by polytime
    have hvm : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
          validMsg p.1.1 p.2.1.2.1 p.2.1.2.2) e1 encBool :=
      hvalid.comp hvmArg
    exact ComputableInPolyTime.bool_and' hve hvm
  have hYes : IsOraclePPTOn (Operation := PRHIDOp) e1 encBool
      (fun p => do
        let kcEnc ← List.take (encLimit p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, epochIdBounded D (totalEpochs D) p.2.1.1.1)
        let skᵢ ← queryStackBounded D (skLimit p.1.1) (totalEpochs D) p.2.1.1.2
        let cDem ← ProbOracleComp.sample
          (E.encrypt p.1.1 (E.kdf p.1.1 (unframe kcEnc)) (if b then p.2.1.2.2 else p.2.1.2.1))
        ProbOracleComp.sample
          (A.guess p.1.1 p.2.2 (encPair encBits encBits (dropFrame kcEnc, cDem)) skᵢ)) := by
    have hn1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) => p.1.1)
        e1 encUnary := by polytime
    have hqEnc : IsOraclePPTOn (Operation := PRHIDOp) e1 encBits
        (fun p => List.take (encLimit p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, epochIdBounded D (totalEpochs D) p.2.1.1.1)) :=
      IsOraclePPTOn.query_take PRHIDOp.enc
        (computableInPolyTime_epochIdBounded D (by polytime) (totalEpochs D))
        (hencLim.comp hn1)
    let e2 := encPair e1 encBits
    have hn2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
            List Bool => p.1.1.1) e2 encUnary := by polytime
    have hqSk : IsOraclePPTOn (Operation := PRHIDOp) e2 encBits
        (fun p => queryStackBounded D (skLimit p.1.1.1) (totalEpochs D) p.1.2.1.1.2) :=
      isOraclePPTOn_queryStackBounded D (hskLim.comp hn2) (by polytime) (totalEpochs D)
    let e3 := encPair e2 encBits
    have hDem : IsOraclePPTOn (Operation := PRHIDOp) e3 encBits
        (fun p => ProbOracleComp.sample
          (E.encrypt p.1.1.1.1 (E.kdf p.1.1.1.1 (unframe p.1.2))
            (if b then p.1.1.2.1.2.2 else p.1.1.2.1.2.1))) := by
      have hn : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool => p.1.1.1.1) e3 encUnary := by polytime
      have hk : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool => E.kdf p.1.1.1.1 (unframe p.1.2)) e3 encBits :=
        hE.kdf.comp (hn.prod (by polytime))
      have hm : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool => if b then p.1.1.2.1.2.2 else p.1.1.2.1.2.1) e3 encBits := by
        cases b <;> polytime
      exact (hE.encrypt.preprocess (hn.prod (hk.prod hm))).isOraclePPTOn
    let e4 := encPair e3 encBits
    have hGuess : IsOraclePPTOn (Operation := PRHIDOp) e4 encBool
        (fun p => ProbOracleComp.sample
          (A.guess p.1.1.1.1.1 p.1.1.1.2.2
            (encPair encBits encBits (dropFrame p.1.1.2, p.2)) p.1.2)) := by
      have hc : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × List Bool =>
            encPair encBits encBits (dropFrame p.1.1.2, p.2)) e4 encBits := by
        have hp : ComputableInPolyTime
            (fun p : ((((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
                List Bool) × List Bool) × List Bool => (dropFrame p.1.1.2, p.2))
            e4 (encPair encBits encBits) := by polytime
        exact hp.encoding_comp
      have hprep : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × List Bool =>
            (p.1.1.1.1.1, (p.1.1.1.2.2, (encPair encBits encBits (dropFrame p.1.1.2, p.2), p.1.2))))
          e4 encFSCPAGuessInput := by
        have hn : ComputableInPolyTime
            (fun p : ((((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
                List Bool) × List Bool) × List Bool => p.1.1.1.1.1) e4 encUnary := by polytime
        have hst : ComputableInPolyTime
            (fun p : ((((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
                List Bool) × List Bool) × List Bool => p.1.1.1.2.2) e4 encBits := by polytime
        have hsk : ComputableInPolyTime
            (fun p : ((((ℕ × List Bool) × (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) ×
                List Bool) × List Bool) × List Bool => p.1.2) e4 encBits := by polytime
        exact hn.prod (hst.prod (hc.prod hsk))
      exact (hA.guess.preprocess hprep).isOraclePPTOn
    exact hqEnc.bind_with <| hqSk.bind_with <| hDem.bind_with hGuess
  have hNo : IsOraclePPTOn (Operation := PRHIDOp) e1 encBool (fun _ => pure false) :=
    (ComputableInPolyTime.const false).isOraclePPTOn (Operation := PRHIDOp)
  rw [PRHIDAdversary.isPPT_iff]
  exact (hStep1.bind_with (IsOraclePPTOn.cond hCond hYes hNo)).isOraclePPT

private theorem runWith_queryStackOracle_indHID {H : HIBE} (bit : Bool) (n : ℕ)
    (pk msk : List Bool) (limit : ℕ) (ids : List EpochId)
    (hlim : ∀ eid ∈ ids, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
      (encPair encBits encBits key).length ≤ limit)
    (st : PRHIDState) :
    ProbOracleComp.runWith
      (fun req s => ProbComp.eval (indHIDOracle H bit n pk msk req s))
      (queryStackOracle limit ids) st =
    (ProbComp.eval (skGenStack H n msk ids)).map fun keys =>
      (encKeyStack keys, { st with queriedIds := ids.reverse ++ st.queriedIds }) := by
  induction ids generalizing st with
  | nil =>
    simp [queryStackOracle_nil, skGenStack_nil]
  | cons eid rest ih =>
    have hhead : ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ limit := hlim eid List.mem_cons_self
    have htail : ∀ id ∈ rest, ∀ key ∈ (ProbComp.eval (H.skGen n msk id)).support,
        (encPair encBits encBits key).length ≤ limit :=
      fun id hid => hlim id (List.mem_cons_of_mem _ hid)
    simp only [queryStackOracle_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, indHIDOracle_uskGen, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.map_bind, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq,
      skGenStack_cons]
    refine pmf_bind_congr_support _ _ _ fun key hkey => ?_
    rw [List.take_of_length_le (hhead key hkey)]
    rw [ih htail { st with queriedIds := eid :: st.queriedIds }]
    simp only [PMF.bind_map, ProbOracleComp.runWith_pure, Function.comp_def, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append, encKeyStack_cons,
      encPair_apply, encBits_apply]

private theorem eval_indHIDCPAGame_fsCPAToINDHIDAdv {H : HIBE} {E : SymCipher} (D : ℕ)
    (hDel : H.DelegationInvariant (fun _ => D))
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (b bit : Bool)
    (skLimit encLimit : ℕ → ℕ)
    (hskLim : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ i < totalEpochs D, ∀ eid ∈ stackIds D i,
        ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
          (encPair encBits encBits key).length ≤ skLimit n)
    (hencLim : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ j < totalEpochs D,
        (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId D j))).support,
          (encPair encBits encBits kc).length ≤ encLimit n) ∧
        (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId D j))).support,
          ∀ kRand ∈ (ProbComp.eval (H.sampleKC n)).support,
            (encPair encBits encBits (kRand.1, kc.2)).length ≤ encLimit n))
    (n : ℕ) :
    ProbComp.eval (indHIDCPAGame H (fsCPAToINDHIDAdv E D validMsg A b skLimit encLimit) bit n) =
      if bit then ProbComp.eval (fsCPARandKeyHybrid H E D validMsg A b n)
      else ProbComp.eval ((fosamKePKE H E (fun _ => D)).fsCPATrial
        (fun _ => totalEpochs D) validMsg A b n) := by
  rw [eval_indHIDCPAGame]
  cases bit with
  | true =>
    simp only [↓reduceIte, fsCPARandKeyHybrid, ProbComp.eval_bind]
    refine pmf_bind_congr_support _ _ _ fun ⟨pk, msk⟩ hkg => ?_
    simp only [fsCPAToINDHIDAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine pmf_bind_congr_support _ _ _ fun choice _ => ?_
    rw [validEpochPair_eq_decide]
    by_cases hcond : choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D ∧
        validMsg n choice.1.2.1 choice.1.2.2 = true
    · rcases hcond with ⟨hji, hiD, hvm⟩
      have hjD : choice.1.1.1 < totalEpochs D := hji.trans hiD
      simp only [hji, hiD, hvm, and_self, decide_true, Bool.and_self, ↓reduceIte]
      rw [epochIdBounded_eq D hjD, queryStackBounded_eq D (skLimit n) hiD]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, indHIDOracle_enc_none,
        ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.map_bind,
        PMF.bind_map, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def]
      refine pmf_bind_congr_support _ _ _ fun ⟨k, c⟩ hkc => ?_
      refine pmf_bind_congr_support _ _ _ fun ⟨kR, cR⟩ hkR => ?_
      have hlen := (hencLim n pk msk hkg choice.1.1.1 hjD).2 (k, c) hkc (kR, cR) hkR
      rw [List.take_of_length_le hlen, unframe_encPair_bits, dropFrame_encPair_bits]
      rw [runWith_queryStackOracle_indHID true n pk msk (skLimit n) (stackIds D choice.1.1.2)
        (hskLim n pk msk hkg choice.1.1.2 hiD)]
      simp only [PMF.bind_map, Function.comp_def]
      have hadm : (PRHIDState.mk ((stackIds D choice.1.1.2).reverse ++ [])
          (some (epochId D choice.1.1.1))).admissible = true := by
        rw [PRHIDState.admissible_eq_true_iff]
        refine ⟨epochId D choice.1.1.1, rfl, fun q hq => ?_⟩
        simp only [List.append_nil, List.mem_reverse] at hq
        exact not_prefix_of_mem_stackIds hji hq
      simp only [PMF.map_comp, Function.comp_def, hadm, ↓reduceIte, ProbComp.eval_map,
        PMF.bind_map]
      simp only [PMF.map, Function.comp_def, PMF.bind_pure]
      exact PMF.bind_comm _ _ _
    · have hcond' : (decide (choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D) &&
          validMsg n choice.1.2.1 choice.1.2.2) = false := by
        cases h : decide (choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D) &&
            validMsg n choice.1.2.1 choice.1.2.2 with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact False.elim (hcond ⟨h.1.1, h.1.2, h.2⟩)
      simp only [hcond', hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map, ProbComp.eval_pure, ite_self]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [KePKE.eval_fsCPATrial]
    simp only [fosamKePKE_keyGen, fosamKePKE_encrypt, eval_fosamKeyGen, PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
    have hinner : ∀ keys : List Bool × List Bool,
        (keys ∈ (ProbComp.eval (H.keyGen n)).support) →
        ((ProbComp.eval (H.skGen n keys.2 [])).bind fun rootKey =>
          (ProbComp.eval (A.choose n keys.1)).bind fun choice =>
            if choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D ∧
                validMsg n choice.1.2.1 choice.1.2.2 = true then
              (ProbComp.eval (fosamEncrypt H E (fun _ => D) n choice.1.1.1 keys.1
                (if b then choice.1.2.2 else choice.1.2.1))).bind fun c =>
                (ProbComp.eval ((fosamKePKE H E (fun _ => D)).updateIter n choice.1.1.2
                  (encKeyStack [rootKey]))).bind fun skᵢ =>
                  ProbComp.eval (A.guess n choice.2 c skᵢ)
            else PMF.pure false) =
        (ProbComp.eval (A.choose n keys.1)).bind fun choice =>
          if choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D ∧
              validMsg n choice.1.2.1 choice.1.2.2 = true then
            (ProbComp.eval (fosamEncrypt H E (fun _ => D) n choice.1.1.1 keys.1
              (if b then choice.1.2.2 else choice.1.2.1))).bind fun c =>
              (ProbComp.eval (skGenStack H n keys.2 (stackIds D choice.1.1.2))).bind fun stack =>
                ProbComp.eval (A.guess n choice.2 c (encKeyStack stack))
          else PMF.pure false := by
      intro ⟨pk, msk⟩ hkg
      rw [PMF.bind_comm]
      refine pmf_bind_congr_support _ _ _ fun choice _ => ?_
      by_cases hcond : choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D ∧
          validMsg n choice.1.2.1 choice.1.2.2 = true
      · simp only [hcond, and_self, ↓reduceIte]
        rw [PMF.bind_comm]
        refine pmf_bind_congr_support _ _ _ fun c _ => ?_
        rw [← PMF.bind_bind]
        have hup := eval_fosamUpdateIter_eq_skGenStack (E := E) hDel hkg
          choice.1.1.2 (le_of_lt hcond.2.1)
        rw [hup, PMF.bind_map]
        rfl
      · simp only [hcond, ↓reduceIte, PMF.bind_const]
    refine pmf_bind_congr_support _ _ _ fun ⟨pk, msk⟩ hkg => ?_
    rw [hinner (pk, msk) hkg]
    simp only [fsCPAToINDHIDAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine pmf_bind_congr_support _ _ _ fun choice _ => ?_
    rw [validEpochPair_eq_decide]
    by_cases hcond : choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D ∧
        validMsg n choice.1.2.1 choice.1.2.2 = true
    · rcases hcond with ⟨hji, hiD, hvm⟩
      have hjD : choice.1.1.1 < totalEpochs D := hji.trans hiD
      simp only [hji, hiD, hvm, and_self, decide_true, Bool.and_self, ↓reduceIte]
      rw [epochIdBounded_eq D hjD, queryStackBounded_eq D (skLimit n) hiD]
      simp only [eval_fosamEncrypt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, indHIDOracle_enc_none,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.bind_map, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq,
        Function.comp_def]
      refine pmf_bind_congr_support _ _ _ fun ⟨k, c⟩ hkc => ?_
      have hlen := (hencLim n pk msk hkg choice.1.1.1 hjD).1 (k, c) hkc
      rw [List.take_of_length_le hlen, unframe_encPair_bits, dropFrame_encPair_bits]
      rw [runWith_queryStackOracle_indHID false n pk msk (skLimit n) (stackIds D choice.1.1.2)
        (hskLim n pk msk hkg choice.1.1.2 hiD)]
      simp only [PMF.bind_map, Function.comp_def]
      have hadm : (PRHIDState.mk ((stackIds D choice.1.1.2).reverse ++ [])
          (some (epochId D choice.1.1.1))).admissible = true := by
        rw [PRHIDState.admissible_eq_true_iff]
        refine ⟨epochId D choice.1.1.1, rfl, fun q hq => ?_⟩
        simp only [List.append_nil, List.mem_reverse] at hq
        exact not_prefix_of_mem_stackIds hji hq
      simp only [PMF.map_comp, Function.comp_def, hadm, ↓reduceIte]
      simp only [PMF.map, Function.comp_def, PMF.bind_pure]
      exact PMF.bind_comm _ _ _
    · have hcond' : (decide (choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D) &&
          validMsg n choice.1.2.1 choice.1.2.2) = false := by
        cases h : decide (choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D) &&
            validMsg n choice.1.2.1 choice.1.2.2 with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact False.elim (hcond ⟨h.1.1, h.1.2, h.2⟩)
      simp only [hcond', hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map, ite_self]

/-! ### One-Time DEM Reduction Adversary -/

private def packDEMState (flag : Bool) (st cHibe skᵢ : List Bool) : List Bool :=
  encPair encBits (encPair encBits (encPair encBits encBits))
    (if flag then [true] else [], st, cHibe, skᵢ)

private theorem unpack_packDEMState (flag : Bool) (st cHibe skᵢ : List Bool) :
    (unframe (packDEMState flag st cHibe skᵢ) == [true]) = flag ∧
    unframe (dropFrame (packDEMState flag st cHibe skᵢ)) = st ∧
    unframe (dropFrame (dropFrame (packDEMState flag st cHibe skᵢ))) = cHibe ∧
    dropFrame (dropFrame (dropFrame (packDEMState flag st cHibe skᵢ))) = skᵢ := by
  simp only [packDEMState, encPair_apply, encBits_apply, unframe_frame_append,
    dropFrame_frame_append, and_self, and_true]
  cases flag <;> decide

/-- PPT one-time DEM adversary reducing the random-key hybrid `fsCPARandKeyHybrid` to
`E.IsOneTimeINDCPA`: simulates HIBE key generation, challenge ciphertext `cHibe`, and future
ratchet stack `skᵢ` locally, forwarding `(m₀, m₁)` to the DEM challenger. -/
def fsCPAToDEMAdv (H : HIBE) (D : ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) : SymCipher.OneTimeAdversary where
  choose n := do
    let keys ← H.keyGen n
    let choice ← A.choose n keys.1
    let j := choice.1.1.1
    let i := choice.1.1.2
    let m₀ := choice.1.2.1
    let m₁ := choice.1.2.2
    if validEpochPair (totalEpochs D) j i && validMsg n m₀ m₁ then
      let kc ← H.enc n keys.1 (epochIdBounded D (totalEpochs D) j)
      let skᵢ ← skGenStackBounded H D n keys.2 (totalEpochs D) i
      return ((m₀, m₁), packDEMState true choice.2 kc.2 skᵢ)
    else
      return ((m₀, m₁), packDEMState false [] [] [])
  guess n st' cDem :=
    if unframe st' == [true] then
      let st := unframe (dropFrame st')
      let cHibe := unframe (dropFrame (dropFrame st'))
      let skᵢ := dropFrame (dropFrame (dropFrame st'))
      A.guess n st (encPair encBits encBits (cHibe, cDem)) skᵢ
    else
      return false

private theorem isPPT_fsCPAToDEMAdv {H : HIBE} (hH : H.IsPPT) (D : ℕ)
    {validMsg : ℕ → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validMsg p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    {A : FSCPAAdversary} (hA : A.IsPPT) :
    (fsCPAToDEMAdv H D validMsg A).IsPPT := by
  constructor
  · let e1 := encPair encUnary (encPair encBits encBits)
    let e2 := encPair e1 encFSCPAChoiceOut
    have hkg : IsPPTOn encUnary (encPair encBits encBits) H.keyGen := hH.keyGen
    have hchPrep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1)) e1 (encPair encUnary encBits) := by
      polytime
    have hch : IsPPTOn e1 encFSCPAChoiceOut (fun p => A.choose p.1 p.2.1) :=
      hA.choose.preprocess hchPrep
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × (List Bool × List Bool)) ×
            (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
          validEpochPair (totalEpochs D) p.2.1.1.1 p.2.1.1.2 &&
            validMsg p.1.1 p.2.1.2.1 p.2.1.2.2)
        e2 encBool := by
      have hve : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
            validEpochPair (totalEpochs D) p.2.1.1.1 p.2.1.1.2) e2 encBool :=
        computableInPolyTime_validEpochPair (by polytime) (by polytime) (totalEpochs D)
      have hvmArg : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
            (p.1.1, (p.2.1.2.1, p.2.1.2.2)))
          e2 (encPair encUnary (encPair encBits encBits)) := by polytime
      have hvm : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
            validMsg p.1.1 p.2.1.2.1 p.2.1.2.2) e2 encBool :=
        hvalid.comp hvmArg
      exact ComputableInPolyTime.bool_and' hve hvm
    have hYes : IsPPTOn e2 (encPair (encPair encBits encBits) encBits)
        (fun p => do
          let kc ← H.enc p.1.1 p.1.2.1 (epochIdBounded D (totalEpochs D) p.2.1.1.1)
          let skᵢ ← skGenStackBounded H D p.1.1 p.1.2.2 (totalEpochs D) p.2.1.1.2
          return ((p.2.1.2.1, p.2.1.2.2), packDEMState true p.2.2 kc.2 skᵢ)) := by
      have henc : IsPPTOn e2 (encPair encBits encBits)
          (fun p => H.enc p.1.1 p.1.2.1 (epochIdBounded D (totalEpochs D) p.2.1.1.1)) := by
        have hid : ComputableInPolyTime
            (fun p : (ℕ × (List Bool × List Bool)) ×
                (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
              epochIdBounded D (totalEpochs D) p.2.1.1.1) e2 encBits :=
          computableInPolyTime_epochIdBounded D (by polytime) (totalEpochs D)
        have hn : ComputableInPolyTime
            (fun p : (ℕ × (List Bool × List Bool)) ×
                (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) => p.1.1) e2 encUnary := by
          polytime
        have hpk : ComputableInPolyTime
            (fun p : (ℕ × (List Bool × List Bool)) ×
                (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) => p.1.2.1) e2 encBits := by
          polytime
        exact hH.enc.preprocess (hn.prod (hpk.prod hid))
      let e3 := encPair e2 (encPair encBits encBits)
      have hsk : IsPPTOn e3 encBits
          (fun p => skGenStackBounded H D p.1.1.1 p.1.1.2.2 (totalEpochs D) p.1.2.1.1.2) :=
        isPPTOn_skGenStackBounded hH D (by polytime) (by polytime) (by polytime) (totalEpochs D)
      have hcomb : IsPPTOn e2 (encPair e3 encBits)
          (fun p => do
            let kc ← H.enc p.1.1 p.1.2.1 (epochIdBounded D (totalEpochs D) p.2.1.1.1)
            (fun b => ((p, kc), b)) <$>
              skGenStackBounded H D p.1.1 p.1.2.2 (totalEpochs D) p.2.1.1.2) :=
        henc.bind_with (second := fun p kc =>
          (fun b => ((p, kc), b)) <$>
            skGenStackBounded H D p.1.1 p.1.2.2 (totalEpochs D) p.2.1.1.2) hsk.keep_input
      let e4 := encPair e3 encBits
      have hpost : ComputableInPolyTime
          (fun q : (((ℕ × (List Bool × List Bool)) ×
              (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) × (List Bool × List Bool)) ×
              List Bool =>
            ((q.1.1.2.1.2.1, q.1.1.2.1.2.2), packDEMState true q.1.1.2.2 q.1.2.2 q.2))
          e4 (encPair (encPair encBits encBits) encBits) := by
        have hmsg : ComputableInPolyTime
            (fun q : (((ℕ × (List Bool × List Bool)) ×
                (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) × (List Bool × List Bool)) ×
                List Bool => (q.1.1.2.1.2.1, q.1.1.2.1.2.2)) e4 (encPair encBits encBits) := by
          polytime
        have hstTuple : ComputableInPolyTime
            (fun q : (((ℕ × (List Bool × List Bool)) ×
                (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)) × (List Bool × List Bool)) ×
                List Bool => ([true], (q.1.1.2.2, (q.1.2.2, q.2))))
            e4 (encPair encBits (encPair encBits (encPair encBits encBits))) := by
          polytime
        exact hmsg.prod hstTuple.encoding_comp
      exact (hcomb.map hpost).congr fun p => by
        simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
          PMF.bind_bind, PMF.pure_bind, Function.comp_def, packDEMState]
    have hNo : IsPPTOn e2 (encPair (encPair encBits encBits) encBits)
        (fun p => pure ((p.2.1.2.1, p.2.1.2.2), packDEMState false [] [] [])) := by
      have hm : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
            (p.2.1.2.1, p.2.1.2.2)) e2 (encPair encBits encBits) := by polytime
      exact (hm.prod (ComputableInPolyTime.const (packDEMState false [] [] []))).isPPTOn
    exact hkg.bind_with (hch.bind_with (IsPPTOn.cond hcond hYes hNo))
  · let eG := encPair encUnary (encPair encBits encBits)
    have hflag : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => unframe p.2.1 == [true]) eG encBool := by
      polytime
    have hYes : IsPPTOn eG encBool
        (fun p => A.guess p.1 (unframe (dropFrame p.2.1))
          (encPair encBits encBits (unframe (dropFrame (dropFrame p.2.1)), p.2.2))
          (dropFrame (dropFrame (dropFrame p.2.1)))) := by
      have hc : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            encPair encBits encBits (unframe (dropFrame (dropFrame p.2.1)), p.2.2)) eG encBits := by
        have hp : ComputableInPolyTime
            (fun p : ℕ × List Bool × List Bool =>
              (unframe (dropFrame (dropFrame p.2.1)), p.2.2)) eG (encPair encBits encBits) := by
          polytime
        exact hp.encoding_comp
      have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1)
          eG encUnary := by polytime
      have hst : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool => unframe (dropFrame p.2.1)) eG encBits := by
        polytime
      have hsk : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool => dropFrame (dropFrame (dropFrame p.2.1)))
          eG encBits := by polytime
      exact hA.guess.preprocess (hn.prod (hst.prod (hc.prod hsk)))
    have hNo : IsPPTOn eG encBool (fun _ => pure false) :=
      (ComputableInPolyTime.const false).isPPTOn
    exact IsPPTOn.cond hflag hYes hNo

private theorem eval_oneTimeGame_fsCPAToDEMAdv (H : HIBE) (E : SymCipher) (D : ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool) (A : FSCPAAdversary) (b : Bool) (n : ℕ) :
    ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg
      (fsCPAToDEMAdv H D validMsg A) b n) =
    ProbComp.eval (fsCPARandKeyHybrid H E D validMsg A b n) := by
  rw [SymCipher.eval_oneTimeGame]
  simp only [fsCPAToDEMAdv, fsCPARandKeyHybrid, ProbComp.eval_bind, PMF.bind_bind]
  refine pmf_bind_congr_support _ _ _ fun ⟨pk, msk⟩ _ => ?_
  refine pmf_bind_congr_support _ _ _ fun choice _ => ?_
  rw [validEpochPair_eq_decide]
  by_cases hcond : choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D ∧
      validMsg n choice.1.2.1 choice.1.2.2 = true
  · rcases hcond with ⟨hji, hiD, hvm⟩
    have hjD : choice.1.1.1 < totalEpochs D := hji.trans hiD
    simp only [hji, hiD, hvm, and_self, decide_true, Bool.and_self, ↓reduceIte]
    rw [epochIdBounded_eq D hjD, skGenStackBounded_eq H D n msk hiD]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_bind,
      PMF.bind_map, Function.comp_def, PMF.pure_bind, hvm, ↓reduceIte]
    refine pmf_bind_congr_support _ _ _ fun ⟨k, cHibe⟩ _ => ?_
    rw [PMF.bind_comm]
    refine pmf_bind_congr_support _ _ _ fun kRand _ => ?_
    rw [PMF.bind_comm]
    refine pmf_bind_congr_support _ _ _ fun cDem _ => ?_
    refine pmf_bind_congr_support _ _ _ fun stack _ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := unpack_packDEMState true choice.2 cHibe (encKeyStack stack)
    simp only [h1, h2, h3, h4, ↓reduceIte]
  · have hcond' : (decide (choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D) &&
        validMsg n choice.1.2.1 choice.1.2.2) = false := by
      cases h : decide (choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < totalEpochs D) &&
          validMsg n choice.1.2.1 choice.1.2.2 with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact False.elim (hcond ⟨h.1.1, h.1.2, h.2⟩)
    simp only [hcond', hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    by_cases hvm : validMsg n choice.1.2.1 choice.1.2.2 = true
    · obtain ⟨h1, _, _, _⟩ := unpack_packDEMState false [] [] []
      simp only [hvm, ↓reduceIte, h1, Bool.false_eq_true, ProbComp.eval_pure, PMF.bind_const]
    · simp only [hvm, Bool.false_eq_true, ↓reduceIte]

/-! ### Main Semantic Security Theorems (Section 6.1, `main.tex:690–695`) -/

private theorem exists_constDepth_indHID_limits {H : HIBE} (hH : H.IsPPT) (D : ℕ) :
    ∃ (skLimit encLimit : ℕ → ℕ),
      ComputableInPolyTime skLimit encUnary encUnary ∧
      ComputableInPolyTime encLimit encUnary encUnary ∧
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ i < totalEpochs D, ∀ eid ∈ stackIds D i,
          ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
            (encPair encBits encBits key).length ≤ skLimit n) ∧
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ j < totalEpochs D,
          (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId D j))).support,
            (encPair encBits encBits kc).length ≤ encLimit n) ∧
          (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId D j))).support,
            ∀ kRand ∈ (ProbComp.eval (H.sampleKC n)).support,
              (encPair encBits encBits (kRand.1, kc.2)).length ≤ encLimit n)) := by
  obtain ⟨C, Edeg, hBound, hSampleBound⟩ := exists_uniform_oracle_reply_poly hH
  let skLimit : ℕ → ℕ := fun n => C * (n + D + 1) ^ Edeg
  let encLimit : ℕ → ℕ := fun n => 3 * (C * (n + D + 1) ^ Edeg) + 1
  have hskPoly : ComputableInPolyTime skLimit encUnary encUnary := by
    have hsum : ComputableInPolyTime (fun n : ℕ => n + (D + 1)) encUnary encUnary :=
      ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const (D + 1))
    have hpow : ComputableInPolyTime (fun n : ℕ => (n + (D + 1)) ^ Edeg) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow Edeg).comp hsum
    have hmul := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C) hpow
    have heq : (fun n : ℕ => C * (n + (D + 1)) ^ Edeg) = skLimit := by
      funext n; simp only [skLimit, Nat.add_assoc]
    rwa [heq] at hmul
  have hencPoly : ComputableInPolyTime encLimit encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hskPoly)
      (ComputableInPolyTime.const 1)
  refine ⟨skLimit, encLimit, hskPoly, hencPoly, ?_, ?_⟩
  · intro n pk msk hkg i _ eid heid key hkey
    have heidLen : eid.length ≤ D := stackIds_length_mem_le D i eid heid
    have h1 := (hBound n pk msk hkg eid).1 key hkey
    have h2 : C * (n + eid.length + 1) ^ Edeg ≤ C * (n + D + 1) ^ Edeg :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) Edeg)
    exact h1.trans h2
  · intro n pk msk hkg j hj
    have heidLen : (epochId D j).length ≤ D := epochId_length_le hj
    have hmono : C * (n + (epochId D j).length + 1) ^ Edeg ≤ C * (n + D + 1) ^ Edeg :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) Edeg)
    have hmono0 : C * (n + 1) ^ Edeg ≤ C * (n + D + 1) ^ Edeg :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) Edeg)
    refine ⟨?_, ?_⟩
    · intro kc hkc
      have h1 := ((hBound n pk msk hkg (epochId D j)).2.1 kc hkc).trans hmono
      dsimp only [encLimit]
      omega
    · intro kc hkc kRand hkRand
      have h1 := ((hBound n pk msk hkg (epochId D j)).2.1 kc hkc).trans hmono
      have h2 := (hSampleBound n kRand hkRand).trans hmono0
      have hlen : (encPair encBits encBits (kRand.1, kc.2)).length =
          2 * kRand.1.length + 1 + kc.2.length := by enc_len
      have hk1 : kRand.1.length ≤ (encPair encBits encBits kRand).length := by enc_len
      have hc2 : kc.2.length ≤ (encPair encBits encBits kc).length := by enc_len
      rw [hlen]
      dsimp only [encLimit]
      omega

/-- **Canetti's HIBE-to-`ke-PKE` Semantic Security (`main.tex:690–695`, Canetti et al. 2003,
Theorem 4)**: for any fixed binary-tree depth `D`, if `H` is delegation-invariant, PPT, and
`IND-HID-CPA` secure, and the symmetric cipher `E` is PPT and one-time IND-CPA secure under
`Prod.fst <$> H.sampleKC`, then `fosamKePKE H E (fun _ => D)` is `fs-CPA` secure over all
`totalEpochs D = 2^(D+1) - 1` epochs. -/
theorem fosamKePKE_isFSCPA_of_isINDHIDCPA {H : HIBE} {E : SymCipher} (D : ℕ)
    {validMsg : ℕ → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validMsg p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    (hH : H.IsPPT) (hDel : H.DelegationInvariant (fun _ => D))
    (hIND : H.IsINDHIDCPA) (hE : E.IsPPT)
    (hDEM : E.IsOneTimeINDCPA (fun n => Prod.fst <$> H.sampleKC n) validMsg) :
    (fosamKePKE H E (fun _ => D)).IsFSCPA (fun _ => totalEpochs D) validMsg := by
  rw [KePKE.isFSCPA_iff_indistinguishable]
  rw [HIBE.isINDHIDCPA_iff] at hIND
  rw [SymCipher.isOneTimeINDCPA_iff] at hDEM
  obtain ⟨skLimit, encLimit, hskPoly, hencPoly, hskLim, hencLim⟩ :=
    exists_constDepth_indHID_limits hH D
  intro A hA
  let B₀ := fsCPAToINDHIDAdv E D validMsg A false skLimit encLimit
  let B₁ := fsCPAToINDHIDAdv E D validMsg A true skLimit encLimit
  let Bdem := fsCPAToDEMAdv H D validMsg A
  have hB₀ : B₀.IsPPT := isPPT_fsCPAToINDHIDAdv hE D hvalid hA false hskPoly hencPoly
  have hB₁ : B₁.IsPPT := isPPT_fsCPAToINDHIDAdv hE D hvalid hA true hskPoly hencPoly
  have hBdem : Bdem.IsPPT := isPPT_fsCPAToDEMAdv hH D hvalid hA
  have h1 : Negligible (fun n => Game.advantage
      (ProbComp.eval (indHIDCPAGame H B₀ false n))
      (ProbComp.eval (indHIDCPAGame H B₀ true n))) := hIND B₀ hB₀
  have h2 : Negligible (fun n => Game.advantage
      (ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg Bdem false n))
      (ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg Bdem true n))) :=
    hDEM Bdem hBdem
  have h3 : Negligible (fun n => Game.advantage
      (ProbComp.eval (indHIDCPAGame H B₁ false n))
      (ProbComp.eval (indHIDCPAGame H B₁ true n))) := hIND B₁ hB₁
  refine negligible_of_le ((h1.add h2).add h3) fun n => ?_
  have eq0f : ProbComp.eval (indHIDCPAGame H B₀ false n) =
      ProbComp.eval ((fosamKePKE H E (fun _ => D)).fsCPATrial
        (fun _ => totalEpochs D) validMsg A false n) := by
    simpa [B₀] using eval_indHIDCPAGame_fsCPAToINDHIDAdv D hDel validMsg A false false
      skLimit encLimit hskLim hencLim n
  have eq0t : ProbComp.eval (indHIDCPAGame H B₀ true n) =
      ProbComp.eval (fsCPARandKeyHybrid H E D validMsg A false n) := by
    simpa [B₀] using eval_indHIDCPAGame_fsCPAToINDHIDAdv D hDel validMsg A false true
      skLimit encLimit hskLim hencLim n
  have eq1f : ProbComp.eval (indHIDCPAGame H B₁ false n) =
      ProbComp.eval ((fosamKePKE H E (fun _ => D)).fsCPATrial
        (fun _ => totalEpochs D) validMsg A true n) := by
    simpa [B₁] using eval_indHIDCPAGame_fsCPAToINDHIDAdv D hDel validMsg A true false
      skLimit encLimit hskLim hencLim n
  have eq1t : ProbComp.eval (indHIDCPAGame H B₁ true n) =
      ProbComp.eval (fsCPARandKeyHybrid H E D validMsg A true n) := by
    simpa [B₁] using eval_indHIDCPAGame_fsCPAToINDHIDAdv D hDel validMsg A true true
      skLimit encLimit hskLim hencLim n
  have eqDf : ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg
      Bdem false n) = ProbComp.eval (fsCPARandKeyHybrid H E D validMsg A false n) :=
    eval_oneTimeGame_fsCPAToDEMAdv H E D validMsg A false n
  have eqDt : ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg
      Bdem true n) = ProbComp.eval (fsCPARandKeyHybrid H E D validMsg A true n) :=
    eval_oneTimeGame_fsCPAToDEMAdv H E D validMsg A true n
  dsimp only
  rw [← eq0f, ← eq1f]
  calc
    Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ false n))
        (ProbComp.eval (indHIDCPAGame H B₁ false n))
      ≤ Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ false n))
          (ProbComp.eval (indHIDCPAGame H B₀ true n)) +
        Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ true n))
          (ProbComp.eval (indHIDCPAGame H B₁ false n)) :=
      Game.advantage_triangle _ _ _
    _ ≤ Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ false n))
          (ProbComp.eval (indHIDCPAGame H B₀ true n)) +
        (Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ true n))
          (ProbComp.eval (indHIDCPAGame H B₁ true n)) +
         Game.advantage (ProbComp.eval (indHIDCPAGame H B₁ true n))
          (ProbComp.eval (indHIDCPAGame H B₁ false n))) := by
      gcongr
      exact Game.advantage_triangle _ _ _
    _ = (Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ false n))
          (ProbComp.eval (indHIDCPAGame H B₀ true n)) +
         Game.advantage
        (ProbComp.eval
          (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg Bdem false n))
        (ProbComp.eval
          (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg Bdem true n))) +
        Game.advantage (ProbComp.eval (indHIDCPAGame H B₁ false n))
          (ProbComp.eval (indHIDCPAGame H B₁ true n)) := by
      rw [eq0t, eq1t, eqDf, eqDt,
        Game.advantage_comm (ProbComp.eval (fsCPARandKeyHybrid H E D validMsg A true n)),
        add_assoc]

/-- **Section 6.1 End-to-End Semantic Security of FoSAM (`main.tex:690–695`)**:
assuming the underlying HIBE is `PR-HID-CPA` secure (with product-space `sampleKC`),
delegation-invariant, and PPT, and the symmetric cipher `E` is PPT and one-time IND-CPA secure
under `sampleK`, the FoSAM key-evolving encryption scheme `fosamKePKE H E (fun _ => D)` is
`fs-CPA` secure over all `totalEpochs D = 2^(D+1) - 1` epochs. -/
theorem fosamKePKE_isFSCPA {H : HIBE} {E : SymCipher}
    {sampleK sampleC : ℕ → ProbComp (List Bool)} (D : ℕ)
    {validMsg : ℕ → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validMsg p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    (hH : H.IsPPT) (hProd : HasProductSampleKC H sampleK sampleC)
    (hDel : H.DelegationInvariant (fun _ => D))
    (hPR : H.IsPRHIDCPA) (hE : E.IsPPT)
    (hDEM : E.IsOneTimeINDCPA sampleK validMsg) :
    (fosamKePKE H E (fun _ => D)).IsFSCPA (fun _ => totalEpochs D) validMsg := by
  have hIND : H.IsINDHIDCPA := isPRHIDCPA_imp_isINDHIDCPA hH hProd hPR
  have hDEM' : E.IsOneTimeINDCPA (fun n => Prod.fst <$> H.sampleKC n) validMsg := by
    rw [SymCipher.isOneTimeINDCPA_iff] at hDEM ⊢
    intro A hA
    have hEq : ∀ b n,
        ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg A b n) =
        ProbComp.eval (E.oneTimeGame sampleK validMsg A b n) := by
      intro b n
      simp only [SymCipher.eval_oneTimeGame, eval_map_fst_sampleKC hProd]
    simpa only [hEq] using hDEM A hA
  exact fosamKePKE_isFSCPA_of_isINDHIDCPA D hvalid hH hDel hIND hE hDEM'

end Papers.arxiv_2603_12871
