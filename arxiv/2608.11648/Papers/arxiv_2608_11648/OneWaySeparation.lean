module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Chen, "A Quantum/Classical Example
   Oracle Separation for Making Things Up", arXiv:2608.11648, https://arxiv.org/abs/2608.11648.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.Repeat
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordReduction
public import CslibFrontier.Crypto.Computational.OneWay
public import Papers.arxiv_2608_11648.LinearSolveBool
public import Papers.arxiv_2608_11648.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Function Hardness Does Not Imply Distributional Hardness (Theorem 3.2)

This module formalizes Section 3.2 (`thm:function_hardness_does_not_imply_distribution_hardness`,
`main.tex:343-370`) of Kenny Chen, *A Quantum/Classical Example Oracle Separation for Making
Things Up* (`arXiv:2608.11648`).

Given a one-way permutation `g : List Bool → List Bool` (`Cslib.Crypto.OneWayPermutation g`),
for each length parameter `n` (producing `(n + 1)`-bit inputs `x = t ++ [b]` with
`t ∈ {0, 1}ⁿ` and `b ∈ {0, 1}`), and each vector `r ∈ {0, 1}ⁿ`, define:
```
  f_r(t ‖ 0) = ⟨t, r⟩ mod 2,
  f_r(t ‖ 1) = ⟨g⁻¹(t), r⟩ mod 2.
```
We prove unconditionally under standard Lean axioms (conditional only on the hypothesis
`OneWayPermutation g`):

1. **Efficient exact PAC-GEN learnability (`owpGenLearner_succeeds`, `isPPT_owpSampleWord`,
   `polyTime_owpRecoverR`)**: given `3 * (n + s)` classical `SAMPLE(D_{f_r})` examples, the
   certified polynomial-time solver `owpRecoverR` recovers `r` with probability at least
   `1 - 2⁻ˢ`; the certified PPT generator `owpSampleWord g n r` makes at most one call to `g`
   and samples the **exact** distribution `D_{f_r}` (total variation distance `0 ≤ ε`).
2. **Hardness of uniform PAC learning (`not_ppt_uniform_pac_learnable_owpConceptClass`,
   `not_oracle_ppt_uniform_pac_learnable_owpConceptClass`)**: no uniform PPT learner—even when
   both the learner and its output hypothesis `h(𝒲, x)` may make polynomially many oracle calls
   to `g`—can uniformly PAC learn `{f_r}` with error `ε < 1 / 4` (more precisely, with
   `(1 - δ)(1 - 2ε) > 1 / 2`), via a certified PPT reduction to Goldreich–Levin
   (`Cslib.Crypto.GoldreichLevin.negligible_parityPrediction`).
3. **Combined separation (`function_hardness_does_not_imply_distribution_hardness`)** and a
   concrete non-vacuity witness (`owp_construction_nonvacuous_witness`).
-/

public section

namespace Papers.arxiv_2608_11648

open Finset Turing.MultiTapeTM
open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

/-! ### The One-Way Permutation Concept Class -/

/-- Convert a length-preserving permutation on `List Bool` into an `Equiv.Perm (BitString n)`. -/
noncomputable def owpPerm (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) (n : ℕ) : Equiv.Perm (BitString n) :=
  let e : List.Vector Bool n ≃ List.Vector Bool n :=
    (Equiv.ofBijective g hbij).subtypeEquiv fun w ↦ by simp [hlen]
  (Equiv.vectorEquivFin Bool n).symm.trans (e.trans (Equiv.vectorEquivFin Bool n))

/-- `owpPerm` acts as `g` on `List.ofFn x`. -/
theorem ofFn_owpPerm (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) {n : ℕ} (x : BitString n) :
    List.ofFn (owpPerm g hbij hlen n x) = g (List.ofFn x) := by
  change List.ofFn (List.Vector.get _) = _
  rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  change g (List.Vector.ofFn x).toList = _
  simp

/-- The Boolean function `f_r` on `{0, 1}ⁿ × {0, 1}` defined in `main.tex:351-356`:
`f_r(t, 0) = ⟨t, r⟩` and `f_r(t, 1) = ⟨g⁻¹(t), r⟩`. -/
noncomputable def owpConceptBits (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) {n : ℕ} (r : BitString n)
    (x : BitString n × Bool) : Bool :=
  if x.2 = false then x.1 ⬝ᵥ r else (owpPerm g hbij hlen n).symm x.1 ⬝ᵥ r

/-- Evaluation of `owpConceptBits` when `b = false`. -/
theorem owpConceptBits_false (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) {n : ℕ} (r t : BitString n) :
    owpConceptBits g hbij hlen r (t, false) = t ⬝ᵥ r := by
  simp [owpConceptBits]

/-- Evaluation of `owpConceptBits` at `(g(t), true)` equals `⟨t, r⟩`. -/
theorem owpConceptBits_true_apply (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) {n : ℕ} (r t : BitString n) :
    owpConceptBits g hbij hlen r (owpPerm g hbij hlen n t, true) = t ⬝ᵥ r := by
  simp [owpConceptBits]

/-- The full `2ⁿ`-element concept class `𝒞_g` on `{0, 1}ⁿ × {0, 1}` (`main.tex:357`). -/
noncomputable def owpConceptClass (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) (n : ℕ) : Set ((BitString n × Bool) → Bool) :=
  Set.range (owpConceptBits g hbij hlen (n := n))

/-- The `(2ⁿ - 1)`-element nonzero-vector subclass of `𝒞_g` (`main.tex:350`). -/
noncomputable def owpConceptClassNonzero (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) (n : ℕ) : Set ((BitString n × Bool) → Bool) :=
  {f | ∃ r : BitString n, r ≠ 0 ∧ f = owpConceptBits g hbij hlen r}

/-- Encode a typed sample `((t, b), y)` as the `(n + 1)`-bit word paired with its label
`(t ++ [b], y)`. -/
def encodeOWPSample {n : ℕ} (p : (BitString n × Bool) × Bool) : List Bool × Bool :=
  (List.ofFn p.1.1 ++ [p.1.2], p.2)

/-- The exact induced distribution of `owpConceptBits g r` on encoded pairs
`(t ++ [b], f_r(t, b))`. -/
noncomputable def owpEncodedDist (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) {n : ℕ} (r : BitString n) : PMF (List Bool × Bool) :=
  (PMF.uniformOfFintype (BitString n × Bool)).map fun x ↦
    encodeOWPSample (x, owpConceptBits g hbij hlen r x)

/-- The exact induced distribution of `owpConceptBits g r` on typed pairs
`((t, b), f_r(t, b))`. -/
noncomputable def owpTypedDist (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) {n : ℕ} (r : BitString n) :
    PMF ((BitString n × Bool) × Bool) :=
  (PMF.uniformOfFintype (BitString n × Bool)).map fun x ↦ (x, owpConceptBits g hbij hlen r x)

/-! ### Part A: Efficient Exact PAC-GEN Learnability (`main.tex:367`) -/

/-- The exact generator `GEN_r` for `D_{f_r}` (`main.tex:367`): sample uniform `t ∈ {0, 1}ⁿ`
and `b ∈ {0, 1}`; if `b = 0` output `(t ‖ 0, ⟨t, r⟩)`, else call `g(t)` once and output
`(g(t) ‖ 1, ⟨t, r⟩)`. -/
noncomputable def owpSampleWord (g : List Bool → List Bool) (n : ℕ) (r : List Bool) :
    ProbComp (List Bool × Bool) := do
  let t ← Cslib.BitString.sampleList n
  let b ← ProbComp.uniform Bool
  if b = false then
    return (t ++ [false], listDot t r)
  else
    return (g t ++ [true], listDot t r)

/-- When `g` is polynomial-time computable, the generator `owpSampleWord g` is uniformly PPT. -/
@[program_certificate]
theorem isPPT_owpSampleWord {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits) :
    IsPPTOn (encPair encUnary encBits) (encPair encBits encBool)
      (fun p ↦ owpSampleWord g p.1 p.2) := by
  unfold owpSampleWord
  have h1 : IsPPTOn (encPair encUnary encBits) encBits (fun p ↦ Cslib.BitString.sampleList p.1) :=
    ComputableInPolyTime.sampleList (ComputableInPolyTime.fst encUnary encBits)
  refine h1.bind_with ?_
  have h2 : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool
      (fun _ ↦ ProbComp.uniform Bool) :=
    isPPTOn_uniform_bool _
  refine h2.bind_with ?_
  have hq := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encUnary encBits) encBits) encBool)
  have ht := hq.fst'.snd'
  have hr := hq.fst'.fst'.snd'
  have hb := hq.snd'
  have hdot : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × Bool ↦ listDot q.1.2 q.1.1.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encBool) encBool :=
    ComputableInPolyTime.bitsListDot ht hr
  have hbr0 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × Bool ↦
        (q.1.2 ++ [false], listDot q.1.2 q.1.1.2))
      (encPair (encPair (encPair encUnary encBits) encBits) encBool)
      (encPair encBits encBool) :=
    (ComputableInPolyTime.bitsAppend ht (ComputableInPolyTime.const [false])).prod hdot
  have hbr1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × Bool ↦
        (g q.1.2 ++ [true], listDot q.1.2 q.1.1.2))
      (encPair (encPair (encPair encUnary encBits) encBits) encBool)
      (encPair encBits encBool) :=
    (ComputableInPolyTime.bitsAppend (hg.comp ht) (ComputableInPolyTime.const [true])).prod hdot
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × Bool ↦ decide (q.2 = false))
      (encPair (encPair (encPair encUnary encBits) encBits) encBool) encBool :=
    (ComputableInPolyTime.bool_not.comp hb).of_enc_eq fun q ↦ by cases h : q.2 <;> simp [h]
  exact IsPPTOn.ite hcond hbr0.isPPTOn hbr1.isPPTOn

/-- **Exactness of `owpSampleWord`**: for every `r ∈ {0, 1}ⁿ`, the generator `owpSampleWord`
produces the **exact** distribution `owpEncodedDist g r` (zero total variation error). -/
theorem eval_owpSampleWord_eq (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) {n : ℕ} (r : BitString n) :
    ProbComp.eval (owpSampleWord g n (List.ofFn r)) = owpEncodedDist g hbij hlen r := by
  have hperm_unif :
      (PMF.uniformOfFintype (BitString n)).map (owpPerm g hbij hlen n) =
        PMF.uniformOfFintype (BitString n) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (owpPerm g hbij hlen n)
  unfold owpSampleWord owpEncodedDist
  simp only [ProbComp.eval_bind, Cslib.BitString.eval_sampleList, ProbComp.eval_uniform,
    Cslib.BitString.uniformList, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  conv_rhs =>
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype (BitString n)) (PMF.uniformOfFintype Bool)]
  congr 1
  funext b
  cases b
  · simp only [ite_true, ProbComp.eval_pure, listDot_ofFn, encodeOWPSample, owpConceptBits_false]
  · simp only [Bool.true_eq_false, ite_false, ProbComp.eval_pure, listDot_ofFn, encodeOWPSample]
    change (PMF.uniformOfFintype (BitString n)).map _ = (PMF.uniformOfFintype (BitString n)).map _
    conv_rhs => rw [← hperm_unif, PMF.map_comp]
    congr 1
    funext t
    simp only [Function.comp_apply, ofFn_owpPerm, owpConceptBits_true_apply]

/-- The typed generator corresponding to a candidate key `rHat : List Bool`: if `rHat` has
length `n`, generate using `owpPerm` on `BitString n`. -/
noncomputable def owpTypedGenerator (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) (n : ℕ) (rHat : List Bool) :
    PMF ((BitString n × Bool) × Bool) :=
  (PMF.uniformOfFintype (BitString n × Bool)).map fun x ↦
    if x.2 = false then
      ((x.1, false), listDot (List.ofFn x.1) rHat)
    else
      ((owpPerm g hbij hlen n x.1, true), listDot (List.ofFn x.1) rHat)

/-- When `rHat = List.ofFn r`, `owpTypedGenerator` has **exact** total variation distance `0`
from `owpTypedDist g r`. -/
theorem tvDistPMF_owpTypedGenerator_self (g : List Bool → List Bool)
    (hbij : Function.Bijective g) (hlen : ∀ w, (g w).length = w.length)
    {n : ℕ} (r : BitString n) :
    tvDistPMF (owpTypedDist g hbij hlen r)
      (owpTypedGenerator g hbij hlen n (List.ofFn r)) = 0 := by
  have heq : owpTypedGenerator g hbij hlen n (List.ofFn r) = owpTypedDist g hbij hlen r := by
    have hperm_unif :
        (PMF.uniformOfFintype (BitString n)).map (owpPerm g hbij hlen n) =
          PMF.uniformOfFintype (BitString n) :=
      Cslib.Probability.PMF.uniformOfFintype_map_equiv (owpPerm g hbij hlen n)
    unfold owpTypedGenerator owpTypedDist
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.map_bind]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype (BitString n)) (PMF.uniformOfFintype Bool)]
    conv_rhs =>
      rw [PMF.bind_comm (PMF.uniformOfFintype (BitString n)) (PMF.uniformOfFintype Bool)]
    congr 1
    funext b
    cases b
    · simp only [ite_true, listDot_ofFn, owpConceptBits_false]
    · simp only [Bool.true_eq_false, ite_false, listDot_ofFn]
      change (PMF.uniformOfFintype (BitString n)).map _ = (PMF.uniformOfFintype (BitString n)).map _
      conv_rhs => rw [← hperm_unif, PMF.map_comp]
      congr 1
      funext t
      simp only [Function.comp_apply, owpConceptBits_true_apply]
  rw [heq, tvDistPMF_self]

/-- The deterministic polynomial-time PAC-GEN learner for `𝒞_g`: filter samples with
`b = false` (position `n`) and recover `r` by binary Gaussian elimination
`solveInnerProductBool`. -/
def owpRecoverR (n : ℕ) (samples : List (List Bool × Bool)) : List Bool :=
  let b0Eqs := (samples.filter fun s ↦ !(s.1.getD n false)).map fun s ↦ (s.1.take n, s.2)
  solveInnerProductBool n b0Eqs

/-- `owpRecoverR` is computable in polynomial time. -/
@[fun_prop]
theorem polyTime_owpRecoverR :
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) ↦ owpRecoverR p.1 p.2)
      (encPair encUnary (encList (encPair encBits encBool))) encBits := by
  unfold owpRecoverR
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) ↦
        p.2.filter fun s ↦ !(s.1.getD p.1 false))
      (encPair encUnary (encList (encPair encBits encBool)))
      (encList (encPair encBits encBool)) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.snd encUnary _) ?_
    have hpair := ComputableInPolyTime.id'
      (encIn := encPair (encPair encUnary (encList (encPair encBits encBool)))
        (encPair encBits encBool))
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hpair.snd'.fst' hpair.fst'.fst' false)
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) ↦
        (p.2.filter fun s ↦ !(s.1.getD p.1 false)).map fun s ↦ (s.1.take p.1, s.2))
      (encPair encUnary (encList (encPair encBits encBool)))
      (encList (encPair encBits encBool)) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hpair := ComputableInPolyTime.id'
      (encIn := encPair (encPair encUnary (encList (encPair encBits encBool)))
        (encPair encBits encBool))
    exact (ComputableInPolyTime.bitsTakeWithInput hpair.snd'.fst' hpair.fst'.fst').prod
      hpair.snd'.snd'
  exact polyTime_solveInnerProductBool.comp ((ComputableInPolyTime.fst encUnary _).prod hmap)

/-- Whenever the `b = false` samples in a labeled sample `S` span `{0, 1}ⁿ`, `owpRecoverR`
recovers `List.ofFn r` exactly. -/
theorem owpRecoverR_eq_of_spanning (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) {n m : ℕ} (r : BitString n)
    (S : Fin m → BitString n × Bool)
    (hspan : ∀ w : BitString n,
      (∀ i : Fin m, (S i).2 = false → (S i).1 ⬝ᵥ w = false) → w = 0) :
    owpRecoverR n (List.ofFn fun i ↦ encodeOWPSample (S i, owpConceptBits g hbij hlen r (S i))) =
      List.ofFn r := by
  set samples := List.ofFn fun i ↦ encodeOWPSample (S i, owpConceptBits g hbij hlen r (S i))
  set b0Eqs := (samples.filter fun s ↦ !(s.1.getD n false)).map fun s ↦ (s.1.take n, s.2)
  have hmem_b0 (p : List Bool × Bool) (hp : p ∈ b0Eqs) :
      ∃ i : Fin m, (S i).2 = false ∧ p = (List.ofFn (S i).1, (S i).1 ⬝ᵥ r) := by
    rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
    rcases List.mem_filter.mp hs with ⟨hsS, hsb⟩
    rcases List.mem_ofFn.mp hsS with ⟨i, rfl⟩
    have hget : (List.ofFn (S i).1 ++ [(S i).2]).getD n false = (S i).2 := by
      have hlen_i : (List.ofFn (S i).1).length = n := by simp
      simp [List.getD, hlen_i]
    simp only [encodeOWPSample, hget, Bool.not_eq_true'] at hsb
    have hlen_i : (List.ofFn (S i).1).length = n := by simp
    refine ⟨i, hsb, Prod.ext ?_ ?_⟩
    · simp [encodeOWPSample, List.take_left' hlen_i]
    · simp [encodeOWPSample, owpConceptBits, hsb]
  refine solveInnerProductBool_eq r b0Eqs ?_ ?_ ?_
  · intro p hp
    rcases hmem_b0 p hp with ⟨i, _, rfl⟩
    simp
  · intro p hp
    rcases hmem_b0 p hp with ⟨i, _, rfl⟩
    simp [listDot_ofFn]
  · intro w hw
    refine hspan w fun i hi ↦ ?_
    have hsi : (List.ofFn (S i).1, (S i).1 ⬝ᵥ r) ∈ b0Eqs := by
      refine List.mem_map.mpr ⟨encodeOWPSample (S i, owpConceptBits g hbij hlen r (S i)), ?_, ?_⟩
      · refine List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
        have hlen_i : (List.ofFn (S i).1).length = n := by simp
        simp [encodeOWPSample, List.getD, hlen_i, hi]
      · have hlen_i : (List.ofFn (S i).1).length = n := by simp
        refine Prod.ext ?_ ?_
        · simp [encodeOWPSample, List.take_left' hlen_i]
        · simp [encodeOWPSample, owpConceptBits, hi]
    simpa [listDot_ofFn] using hw _ hsi

/-- **Part A of Theorem 3.2 (Efficient Exact PAC-GEN Learnability)**: using `m = 3 * (n + s)`
samples from `SAMPLE(D_{f_r})`, the polynomial-time algorithm `owpRecoverR` outputs a generator
description `rHat` such that `owpTypedGenerator g n rHat` has **exact** TV distance `0 ≤ ε`
from `D_{f_r}`, with failure probability at most `2⁻ˢ`. -/
theorem owpGenLearner_succeeds (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) (n s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsPACGenLearner tvDistPMF (owpTypedGenerator g hbij hlen n)
      (fun S : Fin (3 * (n + s)) → (BitString n × Bool) × Bool ↦
        PMF.pure (owpRecoverR n (List.ofFn fun i ↦ encodeOWPSample (S i))))
      (Set.range (owpTypedDist g hbij hlen (n := n))) ε ((2⁻¹ : ℝ) ^ s) := by
  rintro D ⟨r, rfl⟩
  set m := 3 * (n + s)
  have hpi :
      sampleOracle (owpTypedDist g hbij hlen r) m =
        (PMF.uniformOfFintype (Fin m → BitString n × Bool)).map
          (fun S i ↦ (S i, owpConceptBits g hbij hlen r (S i))) := by
    rw [owpTypedDist, sampleOracle_map, sampleOracle_uniformOfFintype]
  have hbind :
      (sampleOracle (owpTypedDist g hbij hlen r) m).bind
          (fun S ↦ PMF.pure (owpRecoverR n (List.ofFn fun i ↦ encodeOWPSample (S i)))) =
        (PMF.uniformOfFintype (Fin m → BitString n × Bool)).map
          (fun S ↦ owpRecoverR n
            (List.ofFn fun i ↦ encodeOWPSample (S i, owpConceptBits g hbij hlen r (S i)))) := by
    rw [hpi, PMF.bind_map]
    rfl
  rw [hbind, PMF.toOuterMeasure_map_apply]
  have hsub :
      (fun S : Fin m → BitString n × Bool ↦ owpRecoverR n
          (List.ofFn fun i ↦ encodeOWPSample (S i, owpConceptBits g hbij hlen r (S i)))) ⁻¹'
        {rHat | ¬ IsApproxGenerator tvDistPMF ε (owpTypedDist g hbij hlen r)
          (owpTypedGenerator g hbij hlen n rHat)} ⊆
      {S : Fin m → BitString n × Bool | ∃ w : BitString n, w ≠ 0 ∧
        ∀ i : Fin m, (S i).2 = false → (S i).1 ⬝ᵥ w = false} := by
    intro S hS
    by_contra hnot
    simp only [Set.mem_ofPred_eq] at hnot
    push Not at hnot
    have hrec := owpRecoverR_eq_of_spanning g hbij hlen r S fun w hw ↦ by
      by_contra hw0
      obtain ⟨i, hi0, hit⟩ := hnot w hw0
      exact hit (hw i hi0)
    exact hS (isApproxGenerator_of_le (by
      dsimp only
      rw [hrec, tvDistPMF_owpTypedGenerator_self]
      exact hε))
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((PMF.uniformOfFintype (Fin m → BitString n × Bool)).toOuterMeasure.mono hsub)
  exact hmono.trans (prob_not_spanning_b0_samples_le_two_pow_neg n s)

/-! ### Part B: Hardness of Uniform PAC Learning (`main.tex:359-366`) -/

/-- A uniform PPT PAC learner for `(n + 1)`-bit Boolean functions, consisting of a
polynomial-time sample count `sampleCount`, a uniform PPT learning algorithm `learner` taking
encoded `(x, y)` examples and outputting an encoded hypothesis `hyp`, and a uniform PPT
hypothesis evaluator `evalHyp`. -/
structure PPTUniformPACLearner where
  /-- Number of `PEX` examples requested at security parameter `n`. -/
  sampleCount : ℕ → ℕ
  /-- `sampleCount` is computable in polynomial time in unary. -/
  sampleCount_polyTime : ComputableInPolyTime sampleCount encUnary encUnary
  /-- Learning algorithm mapping `(n, samples)` to a hypothesis description. -/
  learner : ℕ → List (List Bool × Bool) → ProbComp (List Bool)
  /-- `learner` is uniformly PPT. -/
  learner_ppt : IsPPTOn (encPair encUnary (encList (encPair encBits encBool))) encBits
    (fun p ↦ learner p.1 p.2)
  /-- Hypothesis evaluator mapping `(n, hyp, x)` to a predicted label. -/
  evalHyp : ℕ → List Bool → List Bool → ProbComp Bool
  /-- `evalHyp` is uniformly PPT. -/
  evalHyp_ppt : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBool
    (fun p ↦ evalHyp p.1 p.2.1 p.2.2)

/-- An oracle-PPT PAC learner where both the learning algorithm and its outputted hypothesis
`h(𝒲, x)` may make polynomially many classical oracle queries to the permutation oracle `𝒲`
(`main.tex:348`). -/
structure OraclePPTUniformPACLearner where
  /-- Number of `PEX` examples requested at security parameter `n`. -/
  sampleCount : ℕ → ℕ
  /-- `sampleCount` is computable in polynomial time in unary. -/
  sampleCount_polyTime : ComputableInPolyTime sampleCount encUnary encUnary
  /-- Oracle learning algorithm with classical oracle channel `Unit`. -/
  learner : ℕ → List (List Bool × Bool) → WordOracleComp Unit (List Bool)
  /-- `learner` is uniformly oracle-PPT. -/
  learner_ppt : IsOraclePPTOn (encPair encUnary (encList (encPair encBits encBool))) encBits
    (fun p ↦ learner p.1 p.2)
  /-- Oracle hypothesis evaluator `h(𝒲, x)` making polynomially many calls to `𝒲`. -/
  evalHyp : ℕ → List Bool → List Bool → WordOracleComp Unit Bool
  /-- `evalHyp` is uniformly oracle-PPT. -/
  evalHyp_ppt : IsOraclePPTOn (encPair encUnary (encPair encBits encBits)) encBool
    (fun p ↦ evalHyp p.1 p.2.1 p.2.2)

/-- Trivial binary encoding of `Unit` as the empty word. -/
private def encUnit : Unit ↪ List Bool :=
  ⟨fun _ ↦ [], fun _ _ _ ↦ rfl⟩

/-- Substituting a length-preserving polynomial-time oracle `g` into an oracle-PPT program
produces a closed uniform PPT program with identical output distribution. -/
private noncomputable def instantiateOracle {α β : Type} (g : List Bool → List Bool)
    (prog : α → WordOracleComp Unit β) (a : α) : ProbComp β :=
  Prod.fst <$>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n ↦ StateT.lift (ProbComp.unifFin n))
        (fun req (_ : Unit) ↦ (pure (g req.2, ()) : ProbComp (List Bool × Unit))))
      (prog a)).run ()

private theorem isPPTOn_instantiateOracle {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    (hlen : ∀ w, (g w).length = w.length)
    {prog : α → WordOracleComp Unit β}
    (hprog : IsOraclePPTOn encIn encOut prog) :
    IsPPTOn encIn encOut (instantiateOracle g prog) := by
  have hhandler :
      IsPPTOn (encPair encIn (encPair (encPair encUnit encBits) encUnit))
        (encPair encBits encUnit)
        (fun q : α × (Unit × List Bool) × Unit ↦ pure (g q.2.1.2, ())) := by
    have hdet : ComputableInPolyTime
        (fun q : α × (Unit × List Bool) × Unit ↦ (g q.2.1.2, ()))
        (encPair encIn (encPair (encPair encUnit encBits) encUnit))
        (encPair encBits encUnit) :=
      (hg.comp (ComputableInPolyTime.snd encUnit encBits |>.comp
        ((ComputableInPolyTime.fst (encPair encUnit encBits) encUnit).comp
          (ComputableInPolyTime.snd encIn _)))).prod (ComputableInPolyTime.const ())
    exact hdet.isPPTOn
  have hres : ComputableInPolyTime (fun p : α × List Bool ↦ p.2.length)
      (encPair encIn encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encIn encBits)
  have hrun := hprog.run_interpret_preprocess (input := encIn) (operationEncoding := encUnit)
    (stateEncoding := encUnit)
    (handler := fun _ req _ ↦ pure (g req.2, ()))
    (prepare := id) (initial := fun _ ↦ ()) (resources := fun _ req ↦ req.length)
    ComputableInPolyTime.id' hhandler (ComputableInPolyTime.const ())
    (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    fun _ req _ _ res hres_mem ↦ by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres_mem
      subst hres_mem
      exact ⟨trivial, le_of_eq (hlen req.2), by simp [encUnit]⟩
  exact hrun.map (ComputableInPolyTime.fst encOut encUnit)

/-- Any oracle-PPT PAC learner with classical oracle access to a one-way permutation `g`
compiles into a closed `PPTUniformPACLearner` with identical behavior. -/
noncomputable def OraclePPTUniformPACLearner.instantiate (L : OraclePPTUniformPACLearner)
    {g : List Bool → List Bool} (hg : OneWayPermutation g) : PPTUniformPACLearner where
  sampleCount := L.sampleCount
  sampleCount_polyTime := L.sampleCount_polyTime
  learner n S := instantiateOracle g (fun p ↦ L.learner p.1 p.2) (n, S)
  learner_ppt := isPPTOn_instantiateOracle hg.oneWay.polyTime hg.length_eq L.learner_ppt
  evalHyp n h x := instantiateOracle g (fun p ↦ L.evalHyp p.1 p.2.1 p.2.2) (n, (h, x))
  evalHyp_ppt := isPPTOn_instantiateOracle hg.oneWay.polyTime hg.length_eq L.evalHyp_ppt

private theorem pmf_toReal_le_one {α : Type*} (μ : PMF α) (a : α) : (μ a).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using μ.coe_le_one a)

/-- Agreement probability of a hypothesis `hyp` with `f_r` on a uniform
`(t, b) ∈ {0, 1}ⁿ × {0, 1}`. -/
noncomputable def hypAgreeProb (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) (L : PPTUniformPACLearner)
    {n : ℕ} (r : BitString n) (hyp : List Bool) : ℝ :=
  ∑ x : BitString n × Bool, ((PMF.uniformOfFintype (BitString n × Bool)) x).toReal *
    (ProbComp.eval (L.evalHyp n hyp (List.ofFn x.1 ++ [x.2]))
      (owpConceptBits g hbij hlen r x)).toReal

/-- Conditional agreement probability of `hyp` with `f_r` on the `b = true` half (the hardcore
predicate half). -/
noncomputable def hypAgreeOneProb (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) (L : PPTUniformPACLearner)
    {n : ℕ} (r : BitString n) (hyp : List Bool) : ℝ :=
  ∑ t : BitString n, ((PMF.uniformOfFintype (BitString n)) t).toReal *
    (ProbComp.eval (L.evalHyp n hyp (List.ofFn t ++ [true]))
      (owpConceptBits g hbij hlen r (t, true))).toReal

/-- The uniform agreement probability is the average of the `b = false` and `b = true`
conditional agreement probabilities; in particular `hypAgreeProb ≤ 1 / 2 + hypAgreeOneProb / 2`
(`main.tex:361-364`). -/
theorem hypAgreeProb_le_half_add_half_agreeOne (g : List Bool → List Bool)
    (hbij : Function.Bijective g) (hlen : ∀ w, (g w).length = w.length)
    (L : PPTUniformPACLearner) {n : ℕ} (r : BitString n) (hyp : List Bool) :
    hypAgreeProb g hbij hlen L r hyp ≤ 1 / 2 + (1 / 2) * hypAgreeOneProb g hbij hlen L r hyp := by
  have hunif (t : BitString n) (b : Bool) :
      ((PMF.uniformOfFintype (BitString n × Bool)) (t, b)).toReal =
        (1 / 2 : ℝ) * ((PMF.uniformOfFintype (BitString n)) t).toReal := by
    simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    ring
  rw [hypAgreeProb, Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp_rw [hunif, mul_assoc, ← Finset.mul_sum]
  have hzero_le :
      ∑ t : BitString n, ((PMF.uniformOfFintype (BitString n)) t).toReal *
        (ProbComp.eval (L.evalHyp n hyp (List.ofFn t ++ [false]))
          (owpConceptBits g hbij hlen r (t, false))).toReal ≤ 1 := by
    calc _ ≤ ∑ t : BitString n, ((PMF.uniformOfFintype (BitString n)) t).toReal * 1 := by
          refine Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (pmf_toReal_le_one _ _) ENNReal.toReal_nonneg
      _ = 1 := by
          simp only [mul_one]
          exact Cslib.Probability.PMF.sum_toReal _
  have h1 : (1 / 2 : ℝ) * ∑ t : BitString n, ((PMF.uniformOfFintype (BitString n)) t).toReal *
      (ProbComp.eval (L.evalHyp n hyp (List.ofFn t ++ [true]))
        (owpConceptBits g hbij hlen r (t, true))).toReal =
      (1 / 2 : ℝ) * hypAgreeOneProb g hbij hlen L r hyp := rfl
  linarith

/-- Consequently, if `hyp` has uniform error at most `ε` (`hypAgreeProb ≥ 1 - ε`), then on the
hardcore half `b = true` it achieves agreement at least `1 - 2ε`. -/
theorem one_sub_two_mul_le_hypAgreeOneProb (g : List Bool → List Bool)
    (hbij : Function.Bijective g) (hlen : ∀ w, (g w).length = w.length)
    (L : PPTUniformPACLearner) {n : ℕ} (r : BitString n) (hyp : List Bool) {ε : ℝ}
    (hacc : 1 - ε ≤ hypAgreeProb g hbij hlen L r hyp) :
    1 - 2 * ε ≤ hypAgreeOneProb g hbij hlen L r hyp := by
  linarith [hypAgreeProb_le_half_add_half_agreeOne g hbij hlen L r hyp]

/-- The distribution over hypotheses produced by `L` when run on `L.sampleCount n` i.i.d.
`PEX(U, f_r)` examples. -/
noncomputable def owpLearnerRun (g : List Bool → List Bool) (L : PPTUniformPACLearner)
    (n : ℕ) (r : List Bool) : ProbComp (List Bool) := do
  let samples ← OracleComp.replicate (L.sampleCount n) (owpSampleWord g n r)
  L.learner n samples

/-- **Uniform `(ε, δ)`-PAC learning predicate for `owpConceptClassNonzero g`** at length `n`:
for every nonzero `r ∈ {0, 1}ⁿ`, with probability at least `1 - δ` over the `PEX` examples and
internal coins, `L` outputs a hypothesis with uniform agreement at least `1 - ε`. -/
def LearnsOWPClassAt (g : List Bool → List Bool) (hbij : Function.Bijective g)
    (hlen : ∀ w, (g w).length = w.length) (L : PPTUniformPACLearner)
    (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ r : BitString n, r ≠ 0 →
    ((ProbComp.eval (owpLearnerRun g L n (List.ofFn r))).toOuterMeasure
      {hyp | 1 - ε ≤ hypAgreeProb g hbij hlen L r hyp}).toReal ≥ 1 - δ

/-- **Goldreich–Levin reduction (`main.tex:359-365`)**: given `(n, g(x) ++ r)`, simulate
`L.sampleCount n` exact `PEX(U, f_r)` samples using `owpSampleWord g n r`, run `L.learner` to
obtain `hyp`, and output `L.evalHyp n hyp (g(x) ++ [true])`. -/
noncomputable def owpPACToGLPredictor (g : List Bool → List Bool)
    (L : PPTUniformPACLearner) : Distinguisher :=
  fun n input ↦ do
    let image := input.take n
    let r := input.drop n
    let samples ← OracleComp.replicate (L.sampleCount n) (owpSampleWord g n r)
    let hyp ← L.learner n samples
    L.evalHyp n hyp (image ++ [true])

/-- The Goldreich–Levin reduction `owpPACToGLPredictor g L` is uniformly PPT. -/
@[program_certificate]
theorem isPPT_owpPACToGLPredictor {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits) (L : PPTUniformPACLearner) :
    IsPPT encBool (owpPACToGLPredictor g L) := by
  apply IsPPTOn.isPPT
  unfold owpPACToGLPredictor
  have hpair := ComputableInPolyTime.id' (encIn := encPair encUnary encBits)
  have hr : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2.drop p.1)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsDropWithInput hpair.snd' hpair.fst'
  have hsample : IsPPTOn (encPair encUnary encBits) (encPair encBits encBool)
      (fun p ↦ owpSampleWord g p.1 (p.2.drop p.1)) :=
    (isPPT_owpSampleWord hg).preprocess (hpair.fst'.prod hr)
  have hcount : ComputableInPolyTime (fun p : ℕ × List Bool ↦ L.sampleCount p.1)
      (encPair encUnary encBits) encUnary :=
    L.sampleCount_polyTime.comp hpair.fst'
  have hrep := hsample.replicate hcount
  refine hrep.bind_with ?_
  have hpair2 := ComputableInPolyTime.id'
    (encIn := encPair (encPair encUnary encBits) (encList (encPair encBits encBool)))
  have hlearn : IsPPTOn
      (encPair (encPair encUnary encBits) (encList (encPair encBits encBool))) encBits
      (fun q ↦ L.learner q.1.1 q.2) :=
    L.learner_ppt.preprocess (hpair2.fst'.fst'.prod hpair2.snd')
  refine hlearn.bind_with ?_
  have hpair3 := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encUnary encBits)
      (encList (encPair encBits encBool))) encBits)
  have himg : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool ↦
        q.1.1.2.take q.1.1.1 ++ [true])
      (encPair (encPair (encPair encUnary encBits)
        (encList (encPair encBits encBool))) encBits) encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsTakeWithInput hpair3.fst'.fst'.snd' hpair3.fst'.fst'.fst')
      (ComputableInPolyTime.const [true])
  exact L.evalHyp_ppt.preprocess (hpair3.fst'.fst'.fst'.prod (hpair3.snd'.prod himg))

/-- Exact identity for the Goldreich–Levin parity-prediction success probability of
`owpPACToGLPredictor g L` in terms of `hypAgreeOneProb`. -/
theorem parityPrediction_owpPACToGLPredictor_eq (g : List Bool → List Bool)
    (hbij : Function.Bijective g) (hlen : ∀ w, (g w).length = w.length)
    (L : PPTUniformPACLearner) (n : ℕ) :
    (ProbComp.eval
        (GoldreichLevin.parityPredictionGame g (owpPACToGLPredictor g L) n) true).toReal =
      ∑ r : BitString n, ((PMF.uniformOfFintype (BitString n)) r).toReal *
        ∑' hyp : List Bool, (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
          hypAgreeOneProb g hbij hlen L r hyp := by
  have hperm_unif :
      (PMF.uniformOfFintype (BitString n)).map (owpPerm g hbij hlen n) =
        PMF.uniformOfFintype (BitString n) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (owpPerm g hbij hlen n)
  -- Direct expansion via `PMF.bind_apply` and `Fintype.sum_equiv`.
  have hgame :
      ProbComp.eval (GoldreichLevin.parityPredictionGame g (owpPACToGLPredictor g L) n) =
        (PMF.uniformOfFintype (BitString n)).bind fun r ↦
          (ProbComp.eval (owpLearnerRun g L n (List.ofFn r))).bind fun hyp ↦
            (PMF.uniformOfFintype (BitString n)).bind fun t ↦
              (ProbComp.eval (L.evalHyp n hyp (List.ofFn t ++ [true]))).map fun guess ↦
                guess == owpConceptBits g hbij hlen r (t, true) := by
    unfold GoldreichLevin.parityPredictionGame owpPACToGLPredictor owpLearnerRun
    simp only [ProbComp.eval_bind, Cslib.BitString.eval_sampleList, ProbComp.eval_pure,
      Cslib.BitString.uniformList, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    congr 1
    funext r
    have hinner (x : BitString n) :
        (g (List.ofFn x) ++ List.ofFn r).take n = g (List.ofFn x) ∧
        (g (List.ofFn x) ++ List.ofFn r).drop n = List.ofFn r := by
      have hlg : (g (List.ofFn x)).length = n := by rw [hlen]; simp
      exact ⟨List.take_left' hlg, List.drop_left' hlg⟩
    have hrewrite :
        (PMF.uniformOfFintype (BitString n)).bind (fun x ↦
          ((ProbComp.eval (OracleComp.replicate (L.sampleCount n)
              (owpSampleWord g n ((g (List.ofFn x) ++ List.ofFn r).drop n)))).bind fun samples ↦
            (ProbComp.eval (L.learner n samples)).bind fun hyp ↦
              ProbComp.eval (L.evalHyp n hyp ((g (List.ofFn x) ++ List.ofFn r).take n ++ [true])))
          |>.bind fun guess ↦ PMF.pure (guess == listDot (List.ofFn x) (List.ofFn r))) =
        (PMF.uniformOfFintype (BitString n)).bind fun x ↦
          ((ProbComp.eval (OracleComp.replicate (L.sampleCount n)
              (owpSampleWord g n (List.ofFn r)))).bind fun samples ↦
            ProbComp.eval (L.learner n samples)).bind fun hyp ↦
              (ProbComp.eval (L.evalHyp n hyp
                (List.ofFn (owpPerm g hbij hlen n x) ++ [true]))).map fun guess ↦
                  guess == owpConceptBits g hbij hlen r (owpPerm g hbij hlen n x, true) := by
      congr 1
      funext x
      rw [(hinner x).1, (hinner x).2, ← ofFn_owpPerm g hbij hlen x,
        listDot_ofFn, ← owpConceptBits_true_apply g hbij hlen r x]
      simp [PMF.bind_bind, PMF.map, Function.comp_def]
    rw [hrewrite, PMF.bind_comm]
    congr 1
    funext hyp
    conv_rhs => rw [← hperm_unif, PMF.bind_map]
    rfl
  rw [hgame, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ENNReal.toReal_mul]
  congr 1
  rw [PMF.bind_apply]
  have hne (hyp : List Bool) :
      ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp *
        ((PMF.uniformOfFintype (BitString n)).bind fun t ↦
          (ProbComp.eval (L.evalHyp n hyp (List.ofFn t ++ [true]))).map fun guess ↦
            guess == owpConceptBits g hbij hlen r (t, true)) true ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun hyp ↦ ?_
  rw [ENNReal.toReal_mul]
  congr 1
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ENNReal.toReal_mul]
  congr 1
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases owpConceptBits g hbij hlen r (t, true) <;> simp

/-- **Upper bound on average agreement (`main.tex:361-365`)**: for any one-way permutation `g`
and any uniform PPT learner `L`, the average agreement over uniform `r` and uniform `(t, b)` is
at most `3 / 4 + η(n) / 2`, where `η` is a negligible function (the Goldreich–Levin guessing
advantage). -/
theorem avg_agreement_le_three_quarters_add_negligible {g : List Bool → List Bool}
    (hg : OneWayPermutation g) (L : PPTUniformPACLearner) :
    ∃ η : ℕ → ℝ≥0, Negligible η ∧ ∀ n : ℕ,
      (∑ r : BitString n, ((PMF.uniformOfFintype (BitString n)) r).toReal *
        ∑' hyp : List Bool, (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
          hypAgreeProb g hg.bijective hg.length_eq L r hyp) ≤ 3 / 4 + (η n : ℝ) / 2 := by
  refine ⟨fun n ↦ Game.guessingAdvantage
      (ProbComp.eval (GoldreichLevin.parityPredictionGame g (owpPACToGLPredictor g L) n)),
    goldreich_levin_negligible hg.oneWay _ (isPPT_owpPACToGLPredictor hg.oneWay.polyTime L),
    fun n ↦ ?_⟩
  have hgl :
      (ProbComp.eval
          (GoldreichLevin.parityPredictionGame g (owpPACToGLPredictor g L) n) true).toReal ≤
        1 / 2 + (Game.guessingAdvantage
          (ProbComp.eval (GoldreichLevin.parityPredictionGame g
            (owpPACToGLPredictor g L) n)) : ℝ) := by
    rw [Game.coe_guessingAdvantage, Game.coe_succProbability]
    linarith [le_abs_self
      ((ProbComp.eval (GoldreichLevin.parityPredictionGame g (owpPACToGLPredictor g L) n)
        true).toReal - 1 / 2)]
  rw [parityPrediction_owpPACToGLPredictor_eq g hg.bijective hg.length_eq L n] at hgl
  have hpt (r : BitString n) :
      (∑' hyp : List Bool, (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
        hypAgreeProb g hg.bijective hg.length_eq L r hyp) ≤
      1 / 2 + (1 / 2) *
        (∑' hyp : List Bool, (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
          hypAgreeOneProb g hg.bijective hg.length_eq L r hyp) := by
    set μ := ProbComp.eval (owpLearnerRun g L n (List.ofFn r))
    have hsumm_μ : Summable fun hyp ↦ (μ hyp).toReal := by
      have h1 : Summable fun hyp ↦ (μ hyp).toReal * 1 := by
        simpa using (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top))
      simpa using h1
    have hle_one (f : List Bool → ℝ) (hf0 : ∀ h, 0 ≤ f h) (hf1 : ∀ h, f h ≤ 1) :
        Summable fun hyp ↦ (μ hyp).toReal * f hyp :=
      Summable.of_nonneg_of_le (fun hyp ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 hyp))
        (fun hyp ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 hyp)) hsumm_μ
    have hha0 (hyp : List Bool) : 0 ≤ hypAgreeProb g hg.bijective hg.length_eq L r hyp :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hha1 (hyp : List Bool) : hypAgreeProb g hg.bijective hg.length_eq L r hyp ≤ 1 := by
      calc _ ≤ ∑ x : BitString n × Bool,
            ((PMF.uniformOfFintype (BitString n × Bool)) x).toReal * 1 :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (pmf_toReal_le_one _ _) ENNReal.toReal_nonneg
        _ = 1 := by
            simp only [mul_one]
            exact Cslib.Probability.PMF.sum_toReal _
    have hho0 (hyp : List Bool) : 0 ≤ hypAgreeOneProb g hg.bijective hg.length_eq L r hyp :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hho1 (hyp : List Bool) : hypAgreeOneProb g hg.bijective hg.length_eq L r hyp ≤ 1 := by
      calc _ ≤ ∑ t : BitString n, ((PMF.uniformOfFintype (BitString n)) t).toReal * 1 :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (pmf_toReal_le_one _ _) ENNReal.toReal_nonneg
        _ = 1 := by
            simp only [mul_one]
            exact Cslib.Probability.PMF.sum_toReal _
    have hsum_μ : ∑' hyp, (μ hyp).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun hyp ↦ μ.apply_ne_top hyp), μ.tsum_coe, ENNReal.toReal_one]
    have hs1 := hle_one _ hha0 hha1
    have hs2 := hle_one _ hho0 hho1
    calc ∑' hyp, (μ hyp).toReal * hypAgreeProb g hg.bijective hg.length_eq L r hyp
        ≤ ∑' hyp, (μ hyp).toReal *
            (1 / 2 + (1 / 2) * hypAgreeOneProb g hg.bijective hg.length_eq L r hyp) := by
          refine Summable.tsum_le_tsum (fun hyp ↦ mul_le_mul_of_nonneg_left
            (hypAgreeProb_le_half_add_half_agreeOne g hg.bijective hg.length_eq L r hyp)
            ENNReal.toReal_nonneg) hs1 ?_
          have hadd : (fun hyp ↦ (μ hyp).toReal *
              (1 / 2 + (1 / 2) * hypAgreeOneProb g hg.bijective hg.length_eq L r hyp)) =
              fun hyp ↦ (μ hyp).toReal * (1 / 2) +
                (1 / 2) *
                  ((μ hyp).toReal * hypAgreeOneProb g hg.bijective hg.length_eq L r hyp) := by
            funext hyp; ring
          rw [hadd]
          exact (hsumm_μ.mul_right (1 / 2)).add (hs2.mul_left (1 / 2))
      _ = ∑' hyp, ((μ hyp).toReal * (1 / 2) +
            (1 / 2) * ((μ hyp).toReal * hypAgreeOneProb g hg.bijective hg.length_eq L r hyp)) := by
          refine tsum_congr fun hyp ↦ by ring
      _ = (∑' hyp, (μ hyp).toReal * (1 / 2)) +
            ∑' hyp, (1 / 2) *
              ((μ hyp).toReal * hypAgreeOneProb g hg.bijective hg.length_eq L r hyp) :=
          Summable.tsum_add (hsumm_μ.mul_right (1 / 2)) (hs2.mul_left (1 / 2))
      _ = 1 / 2 + (1 / 2) *
            ∑' hyp, (μ hyp).toReal * hypAgreeOneProb g hg.bijective hg.length_eq L r hyp := by
          rw [tsum_mul_right, tsum_mul_left, hsum_μ, one_mul]
  calc _ ≤ ∑ r : BitString n, ((PMF.uniformOfFintype (BitString n)) r).toReal *
        (1 / 2 + (1 / 2) * ∑' hyp : List Bool,
          (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
            hypAgreeOneProb g hg.bijective hg.length_eq L r hyp) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hpt r) ENNReal.toReal_nonneg
    _ = (1 / 2) * (∑ r : BitString n, ((PMF.uniformOfFintype (BitString n)) r).toReal) +
        (1 / 2) * (∑ r : BitString n, ((PMF.uniformOfFintype (BitString n)) r).toReal *
          ∑' hyp : List Bool, (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
            hypAgreeOneProb g hg.bijective hg.length_eq L r hyp) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ 3 / 4 + (Game.guessingAdvantage
          (ProbComp.eval (GoldreichLevin.parityPredictionGame g
            (owpPACToGLPredictor g L) n)) : ℝ) / 2 := by
        rw [Cslib.Probability.PMF.sum_toReal]
        linarith

/-- **Part B of Theorem 3.2 (Hardness of Uniform PAC Learning)**: assuming `g` is a one-way
permutation, no uniform PPT learner `L` can `(ε, δ)`-uniformly PAC learn `owpConceptClassNonzero g`
for all `n` whenever `(1 - δ) * (1 - 2ε) > 1 / 2` (in particular, for any `ε < 1 / 4` and
sufficiently small `δ`, so `𝒞_g` is not efficiently uniformly PAC learnable). -/
theorem not_ppt_uniform_pac_learnable_owpConceptClass {g : List Bool → List Bool}
    (hg : OneWayPermutation g) (L : PPTUniformPACLearner) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < 1 / 4)
    (hmargin : 1 / 2 < (1 - δ) * (1 - 2 * ε)) :
    ¬ (∀ n : ℕ, LearnsOWPClassAt g hg.bijective hg.length_eq L n ε δ) := by
  intro hlearn
  have hneg := goldreich_levin_negligible hg.oneWay _
    (isPPT_owpPACToGLPredictor hg.oneWay.polyTime L)
  set γ : ℝ := ((1 - δ) * (1 - 2 * ε) - 1 / 2) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hbase_pos : 0 < (1 - δ) * (1 - 2 * ε) := by linarith
  have h1m2e : 0 ≤ 1 - 2 * ε := by linarith
  -- For sufficiently large `n`, `2⁻ⁿ * (1 - δ) * (1 - 2ε) ≤ γ`.
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ((2 : ℝ) ^ n)⁻¹ * ((1 - δ) * (1 - 2 * ε)) ≤ γ := by
    obtain ⟨N₁, hN₁⟩ :=
      exists_pow_lt_of_lt_one (div_pos hγ_pos hbase_pos) (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hpow : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ N₁ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    rw [inv_pow] at hpow
    have hlt : ((2 : ℝ) ^ n)⁻¹ ≤ γ / ((1 - δ) * (1 - 2 * ε)) := by
      have : (2⁻¹ : ℝ) ^ N₁ = ((2 : ℝ) ^ N₁)⁻¹ := inv_pow 2 N₁
      linarith
    exact (le_div_iff₀ hbase_pos).mp hlt
  have hadv_lower : ∀ n ≥ N₁,
      γ ≤ (Game.guessingAdvantage
        (ProbComp.eval (GoldreichLevin.parityPredictionGame g
          (owpPACToGLPredictor g L) n)) : ℝ) := by
    intro n hn
    rw [Game.coe_guessingAdvantage, Game.coe_succProbability,
      parityPrediction_owpPACToGLPredictor_eq g hg.bijective hg.length_eq L n]
    refine le_trans ?_ (le_abs_self _)
    have hper_r (r : BitString n) (hr : r ≠ 0) :
        (1 - δ) * (1 - 2 * ε) ≤
          ∑' hyp : List Bool, (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
            hypAgreeOneProb g hg.bijective hg.length_eq L r hyp := by
      set μ := ProbComp.eval (owpLearnerRun g L n (List.ofFn r))
      set S : Set (List Bool) := {hyp | 1 - ε ≤ hypAgreeProb g hg.bijective hg.length_eq L r hyp}
      have hgood := hlearn n r hr
      have hsumm_μ : Summable fun hyp ↦ (μ hyp).toReal :=
        ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
      have hsumm_ind : Summable fun hyp ↦ (μ hyp).toReal * S.indicator (fun _ ↦ (1 - 2 * ε)) hyp :=
        Summable.of_nonneg_of_le
          (fun hyp ↦ mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ ↦ h1m2e) _))
          (fun hyp ↦ by
            by_cases hS : hyp ∈ S
            · rw [Set.indicator_of_mem hS]
              exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by linarith)
            · rw [Set.indicator_of_notMem hS, mul_zero]
              exact ENNReal.toReal_nonneg)
          hsumm_μ
      have hsumm_rhs : Summable fun hyp ↦ (μ hyp).toReal *
          hypAgreeOneProb g hg.bijective hg.length_eq L r hyp :=
        Summable.of_nonneg_of_le
          (fun hyp ↦ mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
          (fun hyp ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
            calc _ ≤ ∑ t : BitString n, ((PMF.uniformOfFintype (BitString n)) t).toReal * 1 :=
                  Finset.sum_le_sum fun t _ ↦
                    mul_le_mul_of_nonneg_left (pmf_toReal_le_one _ _) ENNReal.toReal_nonneg
              _ = 1 := by
                  simp only [mul_one]
                  exact Cslib.Probability.PMF.sum_toReal _))
          hsumm_μ
      have htsum_S :
          (μ.toOuterMeasure S).toReal =
            ∑' hyp, (μ hyp).toReal * S.indicator (fun _ ↦ (1 : ℝ)) hyp := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun hyp ↦ by
          by_cases hS : hyp ∈ S <;> simp [hS, μ.apply_ne_top])]
        refine tsum_congr fun hyp ↦ ?_
        by_cases hS : hyp ∈ S <;> simp [hS]
      have hpt (hyp : List Bool) :
          (μ hyp).toReal * S.indicator (fun _ ↦ (1 - 2 * ε)) hyp ≤
            (μ hyp).toReal * hypAgreeOneProb g hg.bijective hg.length_eq L r hyp := by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hS : hyp ∈ S
        · rw [Set.indicator_of_mem hS]
          exact one_sub_two_mul_le_hypAgreeOneProb g hg.bijective hg.length_eq L r hyp hS
        · rw [Set.indicator_of_notMem hS]
          exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      calc (1 - δ) * (1 - 2 * ε)
          ≤ (μ.toOuterMeasure S).toReal * (1 - 2 * ε) :=
            mul_le_mul_of_nonneg_right hgood h1m2e
        _ = ∑' hyp, (μ hyp).toReal * S.indicator (fun _ ↦ (1 - 2 * ε)) hyp := by
            rw [htsum_S, ← tsum_mul_right]
            refine tsum_congr fun hyp ↦ ?_
            by_cases hS : hyp ∈ S <;> simp [hS]
        _ ≤ ∑' hyp, (μ hyp).toReal * hypAgreeOneProb g hg.bijective hg.length_eq L r hyp :=
            Summable.tsum_le_tsum hpt hsumm_ind hsumm_rhs
    have hsum_nz :
        ((1 - ((2 : ℝ) ^ n)⁻¹) * ((1 - δ) * (1 - 2 * ε))) ≤
          ∑ r : BitString n, ((PMF.uniformOfFintype (BitString n)) r).toReal *
            ∑' hyp : List Bool, (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
              hypAgreeOneProb g hg.bijective hg.length_eq L r hyp := by
      have hterm0 : 0 ≤ ((PMF.uniformOfFintype (BitString n)) (0 : BitString n)).toReal *
          ∑' hyp : List Bool,
            (ProbComp.eval (owpLearnerRun g L n (List.ofFn (0 : BitString n))) hyp).toReal *
            hypAgreeOneProb g hg.bijective hg.length_eq L (0 : BitString n) hyp :=
        mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BitString n))]
      have herase :
          ∑ r ∈ univ.erase (0 : BitString n),
              ((PMF.uniformOfFintype (BitString n)) r).toReal = 1 - ((2 : ℝ) ^ n)⁻¹ := by
        have htot := Cslib.Probability.PMF.sum_toReal (PMF.uniformOfFintype (BitString n))
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BitString n))] at htot
        have h0 :
            ((PMF.uniformOfFintype (BitString n)) (0 : BitString n)).toReal = ((2 : ℝ) ^ n)⁻¹ := by
          simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
        linarith
      calc (1 - ((2 : ℝ) ^ n)⁻¹) * ((1 - δ) * (1 - 2 * ε))
          = ∑ r ∈ univ.erase (0 : BitString n),
              ((PMF.uniformOfFintype (BitString n)) r).toReal * ((1 - δ) * (1 - 2 * ε)) := by
            rw [← Finset.sum_mul, herase]
        _ ≤ ∑ r ∈ univ.erase (0 : BitString n),
              ((PMF.uniformOfFintype (BitString n)) r).toReal *
                ∑' hyp : List Bool, (ProbComp.eval (owpLearnerRun g L n (List.ofFn r)) hyp).toReal *
                  hypAgreeOneProb g hg.bijective hg.length_eq L r hyp :=
            Finset.sum_le_sum fun r hr ↦
              mul_le_mul_of_nonneg_left (hper_r r (Finset.mem_erase.mp hr).1) ENNReal.toReal_nonneg
        _ ≤ _ := le_add_of_nonneg_left hterm0
    have hN1n := hN₁ n hn
    dsimp [γ] at hN1n ⊢
    linarith
  have hlt_ev := (hneg 0).eventually (Iio_mem_nhds (show (0 : ℝ≥0) < ⟨γ, hγ_pos.le⟩ from hγ_pos))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hlt_ev
  let n₀ := max N₁ N₂
  have h1 := hadv_lower n₀ (le_max_left _ _)
  have h2 := hN₂ n₀ (le_max_right _ _)
  simp only [pow_zero, one_mul] at h2
  have h2R : (Game.guessingAdvantage (ProbComp.eval
      (GoldreichLevin.parityPredictionGame g (owpPACToGLPredictor g L) n₀)) : ℝ) < γ :=
    NNReal.coe_lt_coe.mpr h2
  linarith

/-- Oracle-PPT version of Part B (`main.tex:348`): even if both the learner and its outputted
hypothesis `h(𝒲, x)` may make polynomially many classical oracle queries to the permutation
oracle `𝒲 = g`, no uniform oracle-PPT learner can uniformly PAC learn `owpConceptClassNonzero g`
with `(1 - δ) * (1 - 2ε) > 1 / 2`. -/
theorem not_oracle_ppt_uniform_pac_learnable_owpConceptClass {g : List Bool → List Bool}
    (hg : OneWayPermutation g) (L : OraclePPTUniformPACLearner) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < 1 / 4)
    (hmargin : 1 / 2 < (1 - δ) * (1 - 2 * ε)) :
    ¬ (∀ n : ℕ, LearnsOWPClassAt g hg.bijective hg.length_eq (L.instantiate hg) n ε δ) :=
  not_ppt_uniform_pac_learnable_owpConceptClass hg (L.instantiate hg) hε hε_lt hmargin

/-- **Theorem 3.2** (`thm:function_hardness_does_not_imply_distribution_hardness`,
`main.tex:345-368`): Assuming a one-way permutation `g` exists, the concept class `𝒞_g` has:
1. A certified polynomial-time PAC-GEN learner (`owpRecoverR` + `owpSampleWord g`) that
   generates the **exact** distribution `D_{f_r}` (TV distance `0 ≤ ε`, making at most `1` call
   to `g` per sample) using `3 * (n + s)` classical `SAMPLE` examples with failure probability
   at most `2⁻ˢ`, for every `n`, `s`, and `ε ≥ 0`;
2. No uniform oracle-PPT uniform PAC learner (even allowing both learner and hypothesis `h(𝒲, x)`
   polynomially many oracle calls to `g`) for any `ε < 1 / 4` and `δ` satisfying
   `(1 - δ) * (1 - 2ε) > 1 / 2`. -/
theorem function_hardness_does_not_imply_distribution_hardness {g : List Bool → List Bool}
    (hg : OneWayPermutation g) :
    (ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) ↦ owpRecoverR p.1 p.2)
        (encPair encUnary (encList (encPair encBits encBool))) encBits ∧
      IsPPTOn (encPair encUnary encBits) (encPair encBits encBool)
        (fun p ↦ owpSampleWord g p.1 p.2) ∧
      ∀ (n s : ℕ) {ε : ℝ}, 0 ≤ ε →
        IsPACGenLearner tvDistPMF (owpTypedGenerator g hg.bijective hg.length_eq n)
          (fun S : Fin (3 * (n + s)) → (BitString n × Bool) × Bool ↦
            PMF.pure (owpRecoverR n (List.ofFn fun i ↦ encodeOWPSample (S i))))
          (Set.range (owpTypedDist g hg.bijective hg.length_eq (n := n))) ε ((2⁻¹ : ℝ) ^ s)) ∧
    (∀ (L : OraclePPTUniformPACLearner) {ε δ : ℝ},
      0 ≤ ε → ε < 1 / 4 → 1 / 2 < (1 - δ) * (1 - 2 * ε) →
      ¬ (∀ n : ℕ, LearnsOWPClassAt g hg.bijective hg.length_eq (L.instantiate hg) n ε δ)) :=
  ⟨⟨polyTime_owpRecoverR, isPPT_owpSampleWord hg.oneWay.polyTime,
      fun n s _ hε ↦ owpGenLearner_succeeds g hg.bijective hg.length_eq n s hε⟩,
    fun L _ _ hε hε_lt hmargin ↦
      not_oracle_ppt_uniform_pac_learnable_owpConceptClass hg L hε hε_lt hmargin⟩

/-! ### Non-Vacuity Witness on a Concrete Non-Degenerate Permutation -/

/-- Non-vacuity witness for the Section 3.2 construction on the concrete bit-flip permutation
`g(w) = w.map (!·)` at `n = 3` and nonzero key `r = (true, false, true)`: `g` is a
length-preserving bijection, `owpSampleWord` reproduces `owpEncodedDist` with zero TV error,
and `owpRecoverR` recovers `r` from the 3 basis `b = 0` samples. -/
theorem owp_construction_nonvacuous_witness :
    let g : List Bool → List Bool := fun w ↦ w.map (!·)
    ∃ (hbij : Function.Bijective g) (hlen : ∀ w, (g w).length = w.length),
      let r : BitString 3 := ![true, false, true]
      r ≠ 0 ∧
      tvDistPMF (owpTypedDist g hbij hlen r)
        (owpTypedGenerator g hbij hlen 3 (List.ofFn r)) = 0 ∧
      owpRecoverR 3
        (List.ofFn fun i : Fin 3 ↦
          encodeOWPSample ((Pi.single i true, false),
            owpConceptBits g hbij hlen r (Pi.single i true, false))) = List.ofFn r := by
  let g : List Bool → List Bool := fun w ↦ w.map (!·)
  have hinv : Function.Involutive g := fun w ↦ by
    simp [g, Function.comp_def]
  have hbij : Function.Bijective g := hinv.bijective
  have hlen : ∀ w, (g w).length = w.length := fun w ↦ by simp [g]
  refine ⟨hbij, hlen, ?_, tvDistPMF_owpTypedGenerator_self g hbij hlen _, ?_⟩
  · intro h0
    have h00 := congrFun h0 0
    simp at h00
  · refine owpRecoverR_eq_of_spanning g hbij hlen ![true, false, true]
      (fun i : Fin 3 ↦ (Pi.single i true, false)) fun w hw ↦ funext fun i ↦ ?_
    have hi := hw i rfl
    rw [dotProduct, Finset.sum_eq_single i] at hi
    · simpa [Pi.single_eq_same, Bool.mul_eq_and, Bool.zero_eq_false] using hi
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji, Bool.mul_eq_and, Bool.zero_eq_false]
    · intro h
      exact absurd (Finset.mem_univ i) h

end Papers.arxiv_2608_11648
