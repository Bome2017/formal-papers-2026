module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityKOBadTuple
public import Papers.arxiv_2602_19934.WitnessingBBProtocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unprovability of Circuit Upper Bounds in `PV_1 + BB(Σ^b_1)` (Section 5.1)

This module completes Section 5.1 (`unprovability.tex:23-90`):

* `pv1BBTheory`: the theory `PV_1 + BB(Σ^b_1)` over `PVLang 0`.
* `upSentence` (`Definition \ref{definitionup}`, `unprovability.tex:23-27`): the circuit upper-bound
  sentence `UP_{k, c}(f)`.
* `lemma_up_sep_family` (unnamed Lemma, `unprovability.tex:36-48`): if `PV_1 + BB(Σ^b_1)` proves
  `UP_{k, c₂}(fTilde)` for the succinct representation `fTilde` of a uniform circuit family `F` of
  size `c₁ * n^k`, then `PV_1 + BB(Σ^b_1)` proves that `g_{3k+3}` separates every circuit in `F`.
* `lemma_refuter` (`Lemma \ref{lemmarefuter}`, `unprovability.tex:50-56`): Herbrandization via
  `pvParTerm_round_decomposition` extracting a polynomial-time refuter `e : PVFunc 0 2`.
* `theorem_kobb` (`Theorem \ref{theoremkobb}`, `unprovability.tex:59-90`): for every `k ≥ 1`,
  there exists a unary `PV_1` symbol `h` such that for every `c ≥ 1`,
  `PV_1 + BB(Σ^b_1) ⊬ UP_{k, c}(h)`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

/-! ### Theory `PV_1 + BB(Σ^b_1)` and Helper `PV_1` Symbols -/

/-- The theory `PV_1 + BB(Σ^b_1)` over `PVLang 0`. -/
abbrev pv1BBTheory : (PVLang 0).Theory :=
  TPV 0 ∪ bbScheme pvId (fun {_} χ => IsSigmaB 1 χ)

private theorem pvLangHom_zero_eq_id : pvLangHom (Nat.zero_le 0) = pvId := by
  have hfn : ∀ (n : ℕ) (f : PVFunc 0 n), pvFuncLift (Nat.zero_le 0) f = f := by
    intro n f; ext v; exact pvFuncLift_fn (Nat.zero_le 0) f v
  cases h : pvLangHom (Nat.zero_le 0) with
  | mk onF onR =>
    change Language.LHom.mk onF onR = Language.LHom.mk (fun _ f => f) (fun _ r => r)
    congr 1
    · funext n f
      have h1 := congrArg (fun φ : PVLang 0 →ᴸ PVLang 0 => φ.onFunction f) h
      have h2 : (pvLangHom (Nat.zero_le 0)).onFunction f = f :=
        (pvLangHom_onFunction (Nat.zero_le 0) (f : PVFunc 0 n)).trans (hfn n f)
      exact h1.symm.trans h2
    · funext n r
      have h1 := congrArg (fun φ : PVLang 0 →ᴸ PVLang 0 => φ.onRelation r) h
      have h2 : (pvLangHom (Nat.zero_le 0)).onRelation r = r := pvLangHom_onRelation _ _
      exact h1.symm.trans h2

private theorem pv1BBTheory_eq_onTheory :
    pv1BBTheory =
      TPV 0 ∪ (pvLangHom (Nat.zero_le 0)).onTheory (bbScheme pvId (fun {_} χ => IsSigmaB 1 χ)) := by
  rw [pvLangHom_zero_eq_id, pv1BBTheory]
  exact congrArg (TPV 0 ∪ ·) (pvId_onTheory _).symm

private theorem pv0_nat_rel_le (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) ![a, b] ↔
      a ≤ b := by
  rw [pvId_onRelation]; exact pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pv0_nat_fun_eq {m : ℕ} (f : PVFunc 0 m) (w : Fin m → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) m (pvId.onFunction f) w = f.fn w := by
  rw [pvId_onFunction]; exact pvNatStructure_funMap f w

/-- `PV_1` function symbol mapping `u` to `unaryCode (ceilRoot r |u|)`. -/
def pvUnaryCeilRoot (r : ℕ) (hr : 1 ≤ r) : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => unaryCode (ceilRoot r (v 0).size))
    (computableInPolyTime_unaryCode.comp
      ((computableInPolyTime_ceilRoot_unary hr).comp
        (ComputableInPolyTime.binary_size.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))

theorem pvUnaryCeilRoot_fn {r : ℕ} (hr : 1 ≤ r) (u : ℕ) :
    (pvUnaryCeilRoot r hr).fn ![u] = unaryCode (ceilRoot r u.size) :=
  pvFuncOfPlain_fn _ _ ![u]

/-- Binary `PV_1` bound term `(u, C) ↦ 2 ^ (|u| + 1)` (ignoring `C`). -/
def pvBitsOfLenBound2 : PVFunc 0 2 :=
  pvFuncOfPlain (fun v => 2 ^ ((v 0).size + 1))
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.binary_size.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)).prod
          (.const (encOut := encUnary) 1))))

theorem pvBitsOfLenBound2_fn (u c : ℕ) : pvBitsOfLenBound2.fn ![u, c] = 2 ^ (u.size + 1) :=
  pvFuncOfPlain_fn _ _ ![u, c]

/-- Constant-`0` binary `PV_1` bound term. -/
def pvZeroBound2 : PVFunc 0 2 :=
  pvFuncOfPlain (fun _ => 0) (.const (encOut := encNat) 0)

theorem pvZeroBound2_fn (x y : ℕ) : pvZeroBound2.fn ![x, y] = 0 :=
  pvFuncOfPlain_fn _ _ ![x, y]

/-- Prefix-free pairing of two `ℕ` codes into a single bitstring. -/
def pairNatBits (u i : ℕ) : List Bool :=
  frame (codeToBits0 u) ++ codeToBits0 i

/-- Unary `PV_1` unpairing projections inverting `bitsToCode0 (pairNatBits u i)`. -/
def pvUnpairNat1 : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (unframe (codeToBits0 (v 0))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.unframe.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))

/-- Second projection of the prefix-free natural-number pair encoding as a `PV_1` symbol. -/
def pvUnpairNat2 : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (dropFrame (codeToBits0 (v 0))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.dropFrame.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))

theorem pvUnpairNat1_fn (w : ℕ) : pvUnpairNat1.fn ![w] = bitsToCode0 (unframe (codeToBits0 w)) :=
  pvFuncOfPlain_fn _ _ ![w]

theorem pvUnpairNat2_fn (w : ℕ) : pvUnpairNat2.fn ![w] = bitsToCode0 (dropFrame (codeToBits0 w)) :=
  pvFuncOfPlain_fn _ _ ![w]

theorem pvUnpairNat1_pair (u i : ℕ) :
    pvUnpairNat1.fn ![bitsToCode0 (pairNatBits u i)] = u := by
  rw [pvUnpairNat1_fn, codeToBits0_bitsToCode0, pairNatBits, unframe_frame_append,
    bitsToCode0_codeToBits0]

theorem pvUnpairNat2_pair (u i : ℕ) :
    pvUnpairNat2.fn ![bitsToCode0 (pairNatBits u i)] = i := by
  rw [pvUnpairNat2_fn, codeToBits0_bitsToCode0, pairNatBits, dropFrame_frame_append,
    bitsToCode0_codeToBits0]

/-- Canonical encoding of the 0-gate trivial circuit on `n ≥ 1` inputs (outputting input wire `0`),
which has size `0 ≤ s` for every `s`. -/
def encTrivialCircuit (n : ℕ) : List Bool :=
  encPair encUnary encCode (n, ([], [0]))

theorem isCircuitCodeOfSize_encTrivialCircuit {n s : ℕ} (hn : 1 ≤ n) :
    isCircuitCodeOfSize n s (encTrivialCircuit n) = true := by
  rw [isCircuitCodeOfSize_eq_true_iff]
  have hsome :
      (Circuit.ofCode (σ := Boolean.signature) (n := n) (m := 1) ([], [0])).isSome = true := by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨?_, rfl, fun w hw => ?_⟩
    · simp [Program.IsCodeFrom]
    · simp only [List.mem_singleton] at hw; omega
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
  have hcode : C.code = ([], [0]) := Circuit.code_of_ofCode_eq_some hC
  refine ⟨C, ?_, ?_⟩
  · have hsz : C.size = 0 := by rw [← Circuit.length_code_fst, hcode]; rfl
    omega
  · rw [encTrivialCircuit, encCircuit_apply, hcode]

private theorem computableInPolyTime_encTrivialCircuit :
    ComputableInPolyTime encTrivialCircuit encUnary encBits := by
  have hun : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hun)
    (ComputableInPolyTime.const (encOut := encBits) (encCode ([], [0])))).of_enc_eq fun n => by
      simp only [encTrivialCircuit, encPair_apply, encUnary_apply, encBits_apply,
        Function.comp_apply]

private theorem finSnoc1_0 {α : Type*} (z : Fin 0 → α) (a : α) :
    Fin.snoc (α := fun _ => α) z a 0 = a := rfl
private theorem finSnoc2_0 {α : Type*} (z : Fin 0 → α) (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b 0 = a := rfl
private theorem finSnoc2_1 {α : Type*} (z : Fin 0 → α) (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b 1 = b := rfl
private theorem finSnoc3_0 {α : Type*} (z : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) z a) b) c 0 = a := rfl
private theorem finSnoc3_1 {α : Type*} (z : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) z a) b) c 1 = b := rfl
private theorem finSnoc3_2 {α : Type*} (z : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) z a) b) c 2 = c := rfl

/-! ### Sentence `UP_{k, c}(f)` (`Definition \ref{definitionup}`, `unprovability.tex:23-27`) -/

/-- **Definition (`definitionup`, `unprovability.tex:23-27`)**:
`UP_{k, c}(f)` asserts that for every unary input length `1^{(n)}` (`n = |u| ≥ 1`), there exists
a Boolean circuit `C_n` of size at most `c * n^k` computing `f` on all `x` of bit-length `n`. -/
def upSentence (k c : ℕ) (f : PVFunc 0 1) : (PVLang 0).Sentence :=
  ∀' (pvLe pvId (pvOneT pvId) (pvBitLenT pvId (Term.var (Sum.inr 0))) ⟹
    ∃' ((pvFuncT pvId (pvIsCircuitSize c k) ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] ='
          pvOneT pvId) ⊓
        bdAll pvId (pvFuncT pvId pvBitsOfLenBound ![Term.var (Sum.inr 0)])
          ((pvFuncT pvId pvCodeBitsLen ![Term.var (Sum.inr 2)] ='
              pvBitLenT pvId (Term.var (Sum.inr 0))) ⟹
            ((pvFuncT pvId f ![Term.var (Sum.inr 2)] =' pvOneT pvId) ⇔
              (pvFuncT pvId pvCircuitVal ![Term.var (Sum.inr 1), Term.var (Sum.inr 2)] ='
                pvOneT pvId)))))

theorem realize_upSentence {M : Type*} [(PVLang 0).Structure M]
    (k c : ℕ) (f : PVFunc 0 1) :
    M ⊨ upSentence k c f ↔
      ∀ u : M,
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvOne 0)) ![],
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] ] →
        ∃ C : M,
          Structure.funMap (pvId.onFunction (pvIsCircuitSize c k)) ![u, C] =
            Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
          ∀ x : M,
            Structure.RelMap (pvId.onRelation PVRel.le)
              ![x, Structure.funMap (pvId.onFunction pvBitsOfLenBound) ![u] ] →
            Structure.funMap (pvId.onFunction pvCodeBitsLen) ![x] =
              Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] →
            (Structure.funMap (pvId.onFunction f) ![x] =
                Structure.funMap (pvId.onFunction (pvOne 0)) ![] ↔
              Structure.funMap (pvId.onFunction pvCircuitVal) ![C, x] =
                Structure.funMap (pvId.onFunction (pvOne 0)) ![]) := by
  simp only [Sentence.Realize, Formula.Realize, upSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, realize_bdAll, realize_pvLe,
    realize_pvBitLenT, realize_pvOneT, realize_pvFuncT1, realize_pvFuncT2, Term.realize,
      Sum.elim_inr,
    finSnoc1_0, finSnoc2_0, finSnoc2_1, finSnoc3_0, finSnoc3_1, finSnoc3_2]

/-- Non-vacuity witness for `upSentence`: the constant-zero `PV_1` function satisfies `UP_{k, c}`
in the standard model `ℕ` for every `k` and `c ≥ 1` (using a 1-gate `const false` circuit). -/
theorem nat_models_upSentence_constZero {k c : ℕ} (hc : 1 ≤ c) :
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    ℕ ⊨ upSentence k c (pvFuncOfPlain (fun _ => 0) (.const (encOut := encNat) 0)) := by
  let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
  rw [realize_upSentence]
  intro u hu
  have hrel0 : ∀ a b : ℕ, Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] ↔ a ≤ b :=
    fun a b => pvNatStructure_relMap_le (i := 0) ![a, b]
  have hfun0 : ∀ {m : ℕ} (g : PVFunc 0 m) (w : Fin m → ℕ),
      Structure.funMap (pvId.onFunction g) w = g.fn w := fun g w => pvNatStructure_funMap g w
  simp only [hrel0, hfun0, pvOne_fn, pvBitLen_fn, pvIsCircuitSize_fn, pvBitsOfLenBound_fn,
    pvCodeBitsLen_fn, pvCircuitVal_fn, Matrix.cons_val_zero] at hu ⊢
  set n := u.size
  have hsome : (Circuit.ofCode (σ := Boolean.signature) (n := n) (m := 1)
      ([(.const false, [])], [n])).isSome = true := by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨?_, rfl, fun w hw => ?_⟩
    · simp [Program.IsCodeFrom]
    · simp only [List.mem_singleton] at hw; rw [hw]; simp
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
  have hcode : C.code = ([(.const false, [])], [n]) := Circuit.code_of_ofCode_eq_some hC
  have hCsz : C.size ≤ c * n ^ k := by
    have h1 : C.size = 1 := by rw [← Circuit.length_code_fst, hcode]; rfl
    have h2 : 1 ≤ n ^ k := Nat.one_le_pow k n hu
    nlinarith
  refine ⟨bitsToCode0 (encCircuit 1 ⟨n, C⟩), ?_, fun x _ hxlen => ?_⟩
  · rw [codeToBits0_bitsToCode0]
    have hvalid : isCircuitCodeOfSize n (c * n ^ k) (encCircuit 1 ⟨n, C⟩) = true :=
      isCircuitCodeOfSize_eq_true_iff.mpr ⟨C, hCsz, rfl⟩
    simp [hvalid]
  · rw [codeToBits0_bitsToCode0, pvFuncOfPlain_fn]
    have heval : evalCircuitBits (encCircuit 1 ⟨n, C⟩) (codeToBits0 x) = false := by
      rw [evalCircuitBits_encCircuit C (codeToBits0 x) hxlen, Circuit.eval_ofList_eq_evalOutput]
      have hpad : (codeToBits0 x ++ List.replicate n false).take n = codeToBits0 x := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [hcode, hpad]
      simp only [Boolean.evalOutput, evalCode, evalCodeStep, Boolean.interpretation,
        List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD, Fin.val_zero,
        List.getElem?_cons_zero, Option.getD_some]
      rw [List.getElem?_append_right (by omega)]
      simp [hxlen]
    simp [heval]

/-! ### Separation Sentence for a Uniform Circuit Family (`unprovability.tex:36-48`) -/

/-- The sentence of the unnamed Lemma (`unprovability.tex:38`):
for all `1^{(n)}` with `n ≥ c_f` and all `i ≤ |p(1^{(n)})|`, there exists `x` of length `n` on
which `g(x)` disagrees with `CircuitVal(circSym(1^{(n)}, i), x)`. -/
def familySepSentence (p : PVFunc 0 1) (circSym : PVFunc 0 2) (g : PVFunc 0 1) (c_f : ℕ) :
    (PVLang 0).Sentence :=
  ∀' (pvLe pvId (pvFuncT pvId (pvConstNat c_f) ![]) (pvBitLenT pvId (Term.var (Sum.inr 0))) ⟹
    bdAll pvId
      (pvBitLenT pvId (pvFuncT pvId p ![pvFuncT pvId pvUnaryCode ![Term.var (Sum.inr 0)] ]))
      (bdEx pvId (pvFuncT pvId pvBitsOfLenBound ![Term.var (Sum.inr 0)])
        ((pvFuncT pvId pvCodeBitsLen ![Term.var (Sum.inr 2)] ='
            pvBitLenT pvId (Term.var (Sum.inr 0))) ⊓
          ∼((pvFuncT pvId g ![Term.var (Sum.inr 2)] =' pvOneT pvId) ⇔
            (pvFuncT pvId pvCircuitVal
              ![pvFuncT pvId circSym
                  ![pvFuncT pvId pvUnaryCode ![Term.var (Sum.inr 0)], Term.var (Sum.inr 1)],
                Term.var (Sum.inr 2)] =' pvOneT pvId)))))

theorem realize_familySepSentence {M : Type*} [(PVLang 0).Structure M]
    (p : PVFunc 0 1) (circSym : PVFunc 0 2) (g : PVFunc 0 1) (c_f : ℕ) :
    M ⊨ familySepSentence p circSym g c_f ↔
      ∀ u : M,
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvConstNat c_f)) ![],
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] ] →
        ∀ i : M,
          Structure.RelMap (pvId.onRelation PVRel.le)
            ![i, Structure.funMap (pvId.onFunction (pvBitLen 0))
              ![Structure.funMap (pvId.onFunction p)
                ![Structure.funMap (pvId.onFunction pvUnaryCode) ![u] ] ] ] →
          ∃ x : M,
            Structure.RelMap (pvId.onRelation PVRel.le)
              ![x, Structure.funMap (pvId.onFunction pvBitsOfLenBound) ![u] ] ∧
            Structure.funMap (pvId.onFunction pvCodeBitsLen) ![x] =
              Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] ∧
            ¬(Structure.funMap (pvId.onFunction g) ![x] =
                Structure.funMap (pvId.onFunction (pvOne 0)) ![] ↔
              Structure.funMap (pvId.onFunction pvCircuitVal)
                ![Structure.funMap (pvId.onFunction circSym)
                    ![Structure.funMap (pvId.onFunction pvUnaryCode) ![u], i],
                  x] =
                Structure.funMap (pvId.onFunction (pvOne 0)) ![]) := by
  simp only [Sentence.Realize, Formula.Realize, familySepSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, realize_bdAll, realize_bdEx,
    realize_pvLe, realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1,
      realize_pvFuncT2,
    Term.realize, Sum.elim_inr, finSnoc1_0, finSnoc2_0, finSnoc3_0, finSnoc3_1, finSnoc3_2]

/-- **Unnamed Lemma (`unprovability.tex:36-48`)**:
Let `F` be a uniform sequence of `|p(1^{(n)})|`-size families of circuits of size `c₁ * n^k` and
`fTilde = pvSuccRep F` its succinct representation (`lemma_succ_rep`). If `PV_1 + BB(Σ^b_1)` proves
`UP_{k, c₂}(fTilde)` for some `c₂ ≥ 1`, then for `g = pvKoDiag (3k + 2)` (`g_{3k+3}` from
`lemma_time_hierarchy`) there exists `c_f ≥ 1` such that `PV_1 + BB(Σ^b_1)` proves
`familySepSentence p F.circSym g c_f`. -/
theorem lemma_up_sep_family {c₁ c₂ k : ℕ} {p : PVFunc 0 1}
    (F : UniformCircuitFamily c₁ k p) (hc₂ : 1 ≤ c₂)
    (hUP : pv1BBTheory ⊨ᵇ upSentence k c₂ (pvSuccRep F)) :
    ∃ c_f ≥ 1,
      pv1BBTheory ⊨ᵇ familySepSentence p F.circSym (pvKoDiag (3 * k + 2) (by omega)) c_f := by
  have hk := F.hk
  have hc₁ := F.hc
  have hd : 1 ≤ 3 * k + 2 := by omega
  let g := pvKoDiag (3 * k + 2) hd
  let h := pvReconstructEval c₁ c₂ k hc₁ hc₂ hk
  obtain ⟨c_h, hc_h, hTH⟩ := (lemma_time_hierarchy hd).2 h
    (isInDTIMEAdvice_pvReconstructEval hc₁ hc₂ hk)
  obtain ⟨N_tup, hN_tup⟩ := exists_tuple6_fit_threshold hc₁ hk p
  obtain ⟨N_adv, hN_adv⟩ := exists_advice_fit_threshold hc₂ hk p
  let c_f : ℕ := max (max c_h 1) (max N_tup N_adv)
  have hc_f_ge1 : 1 ≤ c_f := le_trans (le_max_right c_h 1) (le_max_left _ _)
  refine ⟨c_f, hc_f_ge1, ?_⟩
  let uCeil := pvUnaryCeilRoot (2 * k) (by omega)
  let zBadSym := pvFindBadTuple c₁ k hk
  -- QF Fact 1: `c_f ≤ |u| → 1 ≤ |uCeil(u)|`.
  let fv1_0 : (PVLang 0).Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let qf1 : (PVLang 0).Formula (Fin 1) :=
    pvLe pvId (pvFuncT pvId (pvConstNat c_f) ![]) (pvBitLenT pvId fv1_0) ⟹
    pvLe pvId (pvOneT pvId) (pvBitLenT pvId (pvFuncT pvId uCeil ![fv1_0]))
  have hqf1 : qf1.IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF.imp (BoundedFormula.IsAtomic.rel _ _).isQF
  have hnat1 : ∀ v : Fin 1 → ℕ,
      @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 1) qf1 v := by
    intro v
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [qf1, fv1_0, uCeil, Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
      realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, Term.realize,
      Sum.elim_inl, pv0_nat_rel_le, pv0_nat_fun_eq, pvConstNat_fn, pvBitLen_fn, pvOne_fn,
      pvUnaryCeilRoot_fn, unaryCode_size, Matrix.cons_val_zero]
    intro hge
    have hpos : 1 ≤ (v 0).size := le_trans hc_f_ge1 hge
    by_contra h0
    have hz : ceilRoot (2 * k) (v 0).size = 0 := by omega
    have hle := le_ceilRoot_pow (r := 2 * k) (n := (v 0).size) (by omega)
    rw [hz, zero_pow (by omega)] at hle; omega
  -- QF Fact 2: `c_f ≤ |u| ∧ i ≤ |p(unaryCode u)| ∧ isCirc(uCeil u, D) = 1 →`
  --            `c_h ≤ |u| ∧ len(packAdvice(u, i, D)) = advLen(u)`.
  let fv3_0 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let fv3_1 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let fv3_2 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  let qf2 : (PVLang 0).Formula (Fin 3) :=
    (pvLe pvId (pvFuncT pvId (pvConstNat c_f) ![]) (pvBitLenT pvId fv3_0) ⊓
      (pvLe pvId fv3_1 (pvBitLenT pvId (pvFuncT pvId p ![pvFuncT pvId pvUnaryCode ![fv3_0] ])) ⊓
        (pvFuncT pvId (pvIsCircuitSize c₂ k) ![pvFuncT pvId uCeil ![fv3_0], fv3_2] ='
          pvOneT pvId))) ⟹
    (pvLe pvId (pvFuncT pvId (pvConstNat c_h) ![]) (pvBitLenT pvId fv3_0) ⊓
      (pvFuncT pvId pvCodeBitsLen ![pvFuncT pvId pvPackAdvice ![fv3_0, fv3_1, fv3_2] ] ='
        pvFuncT pvId pvAdvLen ![fv3_0]))
  have hqf2 : qf2.IsQF :=
    ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)).imp
      ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)
  have hnat2 : ∀ v : Fin 3 → ℕ,
      @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 3) qf2 v := by
    intro v
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [qf2, fv3_0, fv3_1, fv3_2, uCeil, Formula.Realize, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT,
      realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, realize_pvFuncT2, realize_pvFuncT3,
      Term.realize, Sum.elim_inl, pv0_nat_rel_le, pv0_nat_fun_eq, pvConstNat_fn, pvBitLen_fn,
      pvUnaryCode_fn, pvUnaryCeilRoot_fn, pvIsCircuitSize_fn, pvOne_fn, pvPackAdvice_fn,
      pvCodeBitsLen_fn, pvAdvLen_fn, unaryCode_size, codeToBits0_bitsToCode0]
    intro ⟨hge, hi, hcirc⟩
    have hge_ch : c_h ≤ (v 0).size := le_trans (le_trans (le_max_left c_h 1) (le_max_left _ _)) hge
    have hge_adv : N_adv ≤ (v 0).size :=
      le_trans (le_trans (le_max_right N_tup N_adv) (le_max_right _ _)) hge
    have hvalidD : isCircuitCodeOfSize (ceilRoot (2 * k) (v 0).size)
        (c₂ * (ceilRoot (2 * k) (v 0).size) ^ k) (codeToBits0 (v 2)) = true := by
      cases hval : isCircuitCodeOfSize (ceilRoot (2 * k) (v 0).size)
          (c₂ * (ceilRoot (2 * k) (v 0).size) ^ k) (codeToBits0 (v 2))
      · simp [hval] at hcirc
      · rfl
    obtain ⟨D, hDsz, hDcode⟩ := isCircuitCodeOfSize_eq_true_iff.mp hvalidD
    refine ⟨hge_ch, ?_⟩
    rw [hDcode]
    exact length_packAdvice (hN_adv.2 (v 0).size hge_adv (v 1) hi D hDsz)
  -- QF Fact 3: if `h(x, packAdvice(u, i, D))` disagrees with `CircuitVal(F.circSym(1^n, i), x)`,
  -- then `zBad` is a length-`m` witness on which `D` disagrees with `pvSuccRep F`.
  let fv4_0 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let fv4_1 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let fv4_2 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 2)
  let fv4_3 : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 3)
  let cT : (PVLang 0).Term (Fin 4 ⊕ Fin 0) :=
    pvFuncT pvId F.circSym ![pvFuncT pvId pvUnaryCode ![fv4_0], fv4_1]
  let aT : (PVLang 0).Term (Fin 4 ⊕ Fin 0) :=
    pvFuncT pvId pvPackAdvice ![fv4_0, fv4_1, fv4_2]
  let u'T : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := pvFuncT pvId uCeil ![fv4_0]
  let zT : (PVLang 0).Term (Fin 4 ⊕ Fin 0) := pvFuncT pvId zBadSym ![fv4_0, fv4_1, cT, fv4_2]
  let qf3 : (PVLang 0).Formula (Fin 4) :=
    (pvLe pvId (pvFuncT pvId (pvConstNat c_f) ![]) (pvBitLenT pvId fv4_0) ⊓
      (pvLe pvId fv4_1 (pvBitLenT pvId (pvFuncT pvId p ![pvFuncT pvId pvUnaryCode ![fv4_0] ])) ⊓
        ((pvFuncT pvId (pvIsCircuitSize c₂ k) ![u'T, fv4_2] =' pvOneT pvId) ⊓
          ((pvFuncT pvId pvCodeBitsLen ![fv4_3] =' pvBitLenT pvId fv4_0) ⊓
            ∼((pvFuncT pvId h ![fv4_3, aT] =' pvOneT pvId) ⇔
              (pvFuncT pvId pvCircuitVal ![cT, fv4_3] =' pvOneT pvId)))))) ⟹
    (pvLe pvId zT (pvFuncT pvId pvBitsOfLenBound ![u'T]) ⊓
      ((pvFuncT pvId pvCodeBitsLen ![zT] =' pvBitLenT pvId u'T) ⊓
        ∼((pvFuncT pvId (pvSuccRep F) ![zT] =' pvOneT pvId) ⇔
          (pvFuncT pvId pvCircuitVal ![fv4_2, zT] =' pvOneT pvId))))
  have hqf3 : qf3.IsQF := by
    have hiffQF : ∀ t₁ t₂ : (PVLang 0).Term (Fin 4 ⊕ Fin 0),
        ((t₁ =' pvOneT pvId) ⇔ (t₂ =' pvOneT pvId)).IsQF := fun _ _ =>
      ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF)
    refine ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
      ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
          ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (hiffQF _ _).not)))).imp ?_
    exact (BoundedFormula.IsAtomic.rel _ _).isQF.inf
      ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (hiffQF _ _).not)
  have hnat3 : ∀ v : Fin 4 → ℕ,
      @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 4) qf3 v := by
    intro v
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [qf3, cT, aT, u'T, zT, fv4_0, fv4_1, fv4_2, fv4_3, uCeil, zBadSym, h,
      Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
      realize_pvLe, realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1,
      realize_pvFuncT2, realize_pvFuncT3, realize_pvFuncT4, Term.realize, Sum.elim_inl,
      pv0_nat_rel_le, pv0_nat_fun_eq, Matrix.cons_val_zero, pvConstNat_fn, pvBitLen_fn,
      pvUnaryCode_fn, pvUnaryCeilRoot_fn, pvIsCircuitSize_fn, pvOne_fn, pvPackAdvice_fn,
      pvCodeBitsLen_fn, pvReconstructEval_fn, pvCircuitVal_fn, pvFindBadTuple_fn,
      pvBitsOfLenBound_fn, unaryCode_size, codeToBits0_bitsToCode0]
    intro ⟨hge, hi, hcircD, hxlen, hdis⟩
    set n := (v 0).size
    set i := v 1
    set m := ceilRoot (2 * k) n
    have hn1 : 1 ≤ n := le_trans hc_f_ge1 hge
    have hn_tup : N_tup ≤ n := le_trans (le_trans (le_max_left N_tup N_adv) (le_max_right _ _)) hge
    obtain ⟨C, hCsz, hCcode⟩ := isCircuitCodeOfSize_eq_true_iff.mp (F.hvalid n i hn1 hi)
    have hvalidD : isCircuitCodeOfSize m (c₂ * m ^ k) (codeToBits0 (v 2)) = true := by
      cases hval : isCircuitCodeOfSize m (c₂ * m ^ k) (codeToBits0 (v 2))
      · simp [hval] at hcircD
      · rfl
    obtain ⟨D, hDsz, hDcode⟩ := isCircuitCodeOfSize_eq_true_iff.mp hvalidD
    have hdis_bool : reconstructEval c₁ c₂ k (codeToBits0 (v 3))
        (packAdvice n i (encCircuit 1 ⟨m, D⟩)) ≠
        evalCircuitBits (encCircuit 1 ⟨n, C⟩) (codeToBits0 (v 3)) := by
      rw [hCcode, hDcode] at hdis
      intro heq
      apply hdis
      rw [heq]
    have hi_len : (encNat i).length ≤ m := by
      have hfit0 := hN_tup.2 n hn_tup i 0 0 0 hi (by omega) (by omega) (by omega)
      rw [length_encTuple6Body] at hfit0; omega
    obtain ⟨u₀, hu₀, v₀, hv₀, tag₀, htag₀, hbad_eq, hbad_dis⟩ :=
      findBadTuple_spec C hCsz D hDsz (codeToBits0 (v 3)) hxlen hi_len hdis_bool
    have hfit : (encTuple6Body (floorRoot (3 * k) n) i n u₀ v₀ tag₀).length ≤ m :=
      hN_tup.2 n hn_tup i u₀ v₀ tag₀ hi hu₀.le hv₀.le htag₀
    have hz_len : (encTuple6 k i n u₀ v₀ tag₀).length = m := length_encTuple6Core hfit
    rw [hCcode, hDcode, hbad_eq]
    have hz_bnd : bitsToCode0 (encTuple6 k i n u₀ v₀ tag₀) ≤ 2 ^ (m + 1) := by
      have h1 : bitsToCode0 (encTuple6 k i n u₀ v₀ tag₀) <
          2 ^ (bitsToCode0 (encTuple6 k i n u₀ v₀ tag₀)).size := Nat.lt_size_self _
      have h2 : 2 ^ (bitsToCode0 (encTuple6 k i n u₀ v₀ tag₀)).size ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [← hz_len]; exact bitsToCode0_size_le _)
      omega
    refine ⟨hz_bnd, hz_len, ?_⟩
    have hsr : (pvSuccRep F).fn ![bitsToCode0 (encTuple6 k i n u₀ v₀ tag₀)] = 1 ↔
        circuitCodeHasTuple n (codeToBits0 (F.circSym.fn ![unaryCode n, i])) u₀ v₀ tag₀ = true := by
      rw [pvSuccRep_fn, codeToBits0_bitsToCode0, succRepPred_encTuple6 F hfit hi]
      cases circuitCodeHasTuple n (codeToBits0 (F.circSym.fn ![unaryCode n, i])) u₀ v₀ tag₀ <;> simp
    rw [hsr, hCcode]
    intro hiff
    apply hbad_dis
    cases h1 : evalCircuitBits (encCircuit 1 ⟨m, D⟩) (encTuple6 k i n u₀ v₀ tag₀) <;>
    cases h2 : circuitCodeHasTuple n (encCircuit 1 ⟨n, C⟩) u₀ v₀ tag₀ <;> simp_all
  -- Combine in any model `M ⊨ pv1BBTheory`.
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
  have : M.Carrier ⊨ TPV 0 := hM0
  rw [realize_familySepSentence]
  intro u hge i hi
  -- Step 1: Instantiate `hUP` at `u' := uCeil(u)`.
  have hM1 := pv0_fact (M := M.Carrier) qf1 hqf1 hnat1 ![u]
  simp only [qf1, fv1_0, uCeil, Formula.Realize, BoundedFormula.realize_imp, realize_pvLe,
    realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, Term.realize,
      Sum.elim_inl,
    Matrix.cons_val_zero] at hM1
  have hu'_ge1 := hM1 hge
  set u' := Structure.funMap (pvId.onFunction uCeil) ![u]
  have hUP_M := (realize_upSentence (M := M.Carrier) k c₂ (pvSuccRep F)).mp
    (Theory.models_sentence_iff.mp hUP M)
  obtain ⟨D, hD_circ, hD_spec⟩ := hUP_M u' hu'_ge1
  -- Step 2: Pack advice `a := pvPackAdvice(u, i, D)` and invoke `lemma_time_hierarchy`.
  have hM2 := pv0_fact (M := M.Carrier) qf2 hqf2 hnat2 ![u, i, D]
  simp only [qf2, fv3_0, fv3_1, fv3_2, uCeil, Formula.Realize, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT,
    realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, realize_pvFuncT2, realize_pvFuncT3,
    Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hM2
  obtain ⟨hu_ch, ha_len⟩ := hM2 ⟨hge, hi, hD_circ⟩
  set a := Structure.funMap (pvId.onFunction pvPackAdvice) ![u, i, D]
  have hTH_M := (realize_timeHierarchySepSentence (M := M.Carrier) g h c_h).mp
    (Theory.models_sentence_iff.mp hTH (Theory.ModelType.of (TPV 0) M.Carrier))
  obtain ⟨x, hx_bnd, hx_len, hx_dis⟩ := hTH_M u a hu_ch ha_len
  -- Step 3: Show `h(x, a) = 1 ↔ CircuitVal(F.circSym(1^n, i), x) = 1` by Fact 3 + `hD_spec`.
  refine ⟨x, hx_bnd, hx_len, fun hEq => ?_⟩
  apply hx_dis
  have hM3 := pv0_fact (M := M.Carrier) qf3 hqf3 hnat3 ![u, i, D, x]
  simp only [qf3, cT, aT, u'T, zT, fv4_0, fv4_1, fv4_2, fv4_3, uCeil, zBadSym, h,
    Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    realize_pvLe, realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1,
    realize_pvFuncT2, realize_pvFuncT3, realize_pvFuncT4, Term.realize, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hM3
  by_contra hha_ne
  have hdis_hc : ¬(Structure.funMap (pvId.onFunction h) ![x, a] =
      Structure.funMap (pvId.onFunction (pvOne 0)) ![] ↔
      Structure.funMap (pvId.onFunction pvCircuitVal)
        ![Structure.funMap (pvId.onFunction F.circSym)
            ![Structure.funMap (pvId.onFunction pvUnaryCode) ![u], i], x] =
        Structure.funMap (pvId.onFunction (pvOne 0)) ![]) := by
    intro heq_hc; exact hha_ne (heq_hc.trans hEq.symm)
  obtain ⟨hz_bnd, hz_len, hz_dis⟩ := hM3 ⟨hge, hi, hD_circ, hx_len, hdis_hc⟩
  exact hz_dis (hD_spec _ hz_bnd hz_len)

/-! ### Herbrand Refuter (`Lemma \ref{lemmarefuter}`, `unprovability.tex:50-56`) -/

/-- Universal refuter sentence of `Lemma \ref{lemmarefuter}` (`unprovability.tex:52`):
for all `1^{(n)}` with `n ≥ c_f` and all `i ≤ |p(1^{(n)})|`, `e(i, 1^{(n)})` has bit-length `n`
and separates `g` from `F.circSym(1^{(n)}, i)`. -/
def refuterSentence (p : PVFunc 0 1) (circSym : PVFunc 0 2) (g : PVFunc 0 1)
    (e : PVFunc 0 2) (c_f : ℕ) : (PVLang 0).Sentence :=
  ∀' (pvLe pvId (pvFuncT pvId (pvConstNat c_f) ![]) (pvBitLenT pvId (Term.var (Sum.inr 0))) ⟹
    bdAll pvId
      (pvBitLenT pvId (pvFuncT pvId p ![pvFuncT pvId pvUnaryCode ![Term.var (Sum.inr 0)] ]))
      ((pvFuncT pvId pvCodeBitsLen
          ![pvFuncT pvId e ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)] ] ='
          pvBitLenT pvId (Term.var (Sum.inr 0))) ⊓
        ∼((pvFuncT pvId g ![pvFuncT pvId e ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)] ] ='
            pvOneT pvId) ⇔
          (pvFuncT pvId pvCircuitVal
            ![pvFuncT pvId circSym
                ![pvFuncT pvId pvUnaryCode ![Term.var (Sum.inr 0)], Term.var (Sum.inr 1)],
              pvFuncT pvId e ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)] ] =' pvOneT pvId))))

theorem realize_refuterSentence {M : Type*} [(PVLang 0).Structure M]
    (p : PVFunc 0 1) (circSym : PVFunc 0 2) (g : PVFunc 0 1) (e : PVFunc 0 2) (c_f : ℕ) :
    M ⊨ refuterSentence p circSym g e c_f ↔
      ∀ u : M,
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvConstNat c_f)) ![],
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] ] →
        ∀ i : M,
          Structure.RelMap (pvId.onRelation PVRel.le)
            ![i, Structure.funMap (pvId.onFunction (pvBitLen 0))
              ![Structure.funMap (pvId.onFunction p)
                ![Structure.funMap (pvId.onFunction pvUnaryCode) ![u] ] ] ] →
          Structure.funMap (pvId.onFunction pvCodeBitsLen)
              ![Structure.funMap (pvId.onFunction e) ![i, u] ] =
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] ∧
          ¬(Structure.funMap (pvId.onFunction g)
              ![Structure.funMap (pvId.onFunction e) ![i, u] ] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![] ↔
            Structure.funMap (pvId.onFunction pvCircuitVal)
              ![Structure.funMap (pvId.onFunction circSym)
                  ![Structure.funMap (pvId.onFunction pvUnaryCode) ![u], i],
                Structure.funMap (pvId.onFunction e) ![i, u] ] =
              Structure.funMap (pvId.onFunction (pvOne 0)) ![]) := by
  simp only [Sentence.Realize, Formula.Realize, refuterSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, realize_bdAll, realize_pvLe,
    realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, realize_pvFuncT2,
      Term.realize,
    Sum.elim_inr, finSnoc1_0, finSnoc2_0, finSnoc2_1]

/-- **Lemma (`lemmarefuter`, `unprovability.tex:50-56`)**:
Under the hypotheses of `lemma_up_sep_family`, there exist `c_f ≥ 1` and a binary `PV_1` refuter
symbol `e : PVFunc 0 2` such that `PV_1 + BB(Σ^b_1)` (in fact already `PV_1`) proves
`refuterSentence p F.circSym (pvKoDiag (3k + 2)) e c_f`. -/
theorem lemma_refuter {c₁ c₂ k : ℕ} {p : PVFunc 0 1}
    (F : UniformCircuitFamily c₁ k p) (hc₂ : 1 ≤ c₂)
    (hUP : pv1BBTheory ⊨ᵇ upSentence k c₂ (pvSuccRep F)) :
    ∃ c_f ≥ 1, ∃ e : PVFunc 0 2,
      pv1BBTheory ⊨ᵇ refuterSentence p F.circSym (pvKoDiag (3 * k + 2) (by omega)) e c_f := by
  have hk := F.hk
  let g := pvKoDiag (3 * k + 2) (by omega)
  obtain ⟨c_f, hc_f, hSep⟩ := lemma_up_sep_family F hc₂ hUP
  -- Build a `∀ w, ∃ x, ∀ z ≤ 0, ψ(w, x, z)` formula decoding `(u, i) := (unpair1 w, unpair2 w)`.
  let wT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let xT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 1)
  let uT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId pvUnpairNat1 ![wT]
  let iT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := pvFuncT pvId pvUnpairNat2 ![wT]
  let ψ : (PVLang 0).BoundedFormula (Fin 2) 1 :=
    (pvLe pvId (pvFuncT pvId (pvConstNat c_f) ![]) (pvBitLenT pvId uT) ⊓
      pvLe pvId iT (pvBitLenT pvId (pvFuncT pvId p ![pvFuncT pvId pvUnaryCode ![uT] ]))) ⟹
    ((pvFuncT pvId pvCodeBitsLen ![xT] =' pvBitLenT pvId uT) ⊓
      ∼((pvFuncT pvId g ![xT] =' pvOneT pvId) ⇔
        (pvFuncT pvId pvCircuitVal
          ![pvFuncT pvId F.circSym ![pvFuncT pvId pvUnaryCode ![uT], iT], xT] =' pvOneT pvId)))
  have hψ : ψ.IsQF := by
    have hiff : ((pvFuncT pvId g ![xT] =' pvOneT pvId) ⇔
        (pvFuncT pvId pvCircuitVal
          ![pvFuncT pvId F.circSym ![pvFuncT pvId pvUnaryCode ![uT], iT], xT] ='
          pvOneT pvId)).IsQF :=
      ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF)
    exact ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).imp
      ((BoundedFormula.IsAtomic.equal _ _).isQF.inf hiff.not)
  have hProv : ∀ (M : Type) [(PVLang 0).Structure M]
      [M ⊨ (TPV 0 ∪ (pvLangHom (Nat.zero_le 0)).onTheory
        (bbScheme pvId (fun {_} χ => IsSigmaB 1 χ)))]
      [Nonempty M] (w : M),
      ∃ x : M, ∀ z : M,
        Structure.RelMap (L := PVLang 0) PVRel.le
          ![z, Structure.funMap (L := PVLang 0) pvZeroBound2 ![w, x] ] →
        ψ.Realize ![w, x] ![z] := by
    intro M _ hM _ w
    have hMBB : M ⊨ pv1BBTheory := by rw [pv1BBTheory_eq_onTheory]; exact hM
    have hSepM := (realize_familySepSentence (M := M) p F.circSym g c_f).mp
      (Theory.models_sentence_iff.mp hSep (Theory.ModelType.of pv1BBTheory M))
    by_cases hcond :
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvConstNat c_f)) ![],
            Structure.funMap (pvId.onFunction (pvBitLen 0))
              ![Structure.funMap (pvId.onFunction pvUnpairNat1) ![w] ] ] ∧
        Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction pvUnpairNat2) ![w],
            Structure.funMap (pvId.onFunction (pvBitLen 0))
              ![Structure.funMap (pvId.onFunction p)
                ![Structure.funMap (pvId.onFunction pvUnaryCode)
                  ![Structure.funMap (pvId.onFunction pvUnpairNat1) ![w] ] ] ] ]
    · obtain ⟨x, _, hx_len, hx_dis⟩ := hSepM _ hcond.1 _ hcond.2
      refine ⟨x, fun z _ => ?_⟩
      simp only [ψ, wT, xT, uT, iT, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
        realize_pvLe, realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1,
        realize_pvFuncT2, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro _; exact ⟨hx_len, hx_dis⟩
    · refine ⟨w, fun z _ => ?_⟩
      simp only [ψ, wT, xT, uT, iT, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
        realize_pvLe, realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1,
        realize_pvFuncT2, Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro hprem; exact absurd hprem hcond
  -- Extract polynomial-time round functions via `pvParTerm_round_decomposition`.
  obtain ⟨R, M_bnd, E_bnd, roundFn, hround_pt, hround_win⟩ :=
    pvParTerm_round_decomposition pvZeroBound2 ψ hψ hProv
  -- Concatenate all candidates from rounds `0 .. R` on dummy empty teacher histories, and filter.
  let dummyHist : ℕ → ℕ → List (List (List Bool)) := fun len r =>
    List.replicate r (List.replicate (M_bnd * (len + 1) ^ E_bnd + 1) (codeToBits0 0))
  let allCands : (Fin 2 → ℕ) → List (List Bool) := fun v =>
    let X := pairNatBits (v 1) (v 0)
    (List.finRange (R + 1)).flatMap fun r => roundFn r (X, dummyHist X.length r.1)
  let goodCand : (Fin 2 → ℕ) → List Bool → Bool := fun v x =>
    decide (x.length = (v 1).size) &&
    (decide (g.fn ![bitsToCode0 x] = 1) !=
      decide (pvCircuitVal.fn ![F.circSym.fn ![unaryCode (v 1).size, v 0], bitsToCode0 x] = 1))
  let eFn : (Fin 2 → ℕ) → ℕ := fun v =>
    bitsToCode0 (((allCands v).filter (goodCand v)).headD [])
  have heComp : ComputableInPolyTime eFn (encFinVec encNat 2) encNat := by
    have hi := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0
    have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1
    have hX : ComputableInPolyTime (fun v : Fin 2 → ℕ => pairNatBits (v 1) (v 0))
        (encFinVec encNat 2) encBits :=
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.frame.comp (computableInPolyTime_codeToBits0.comp hu))
        (computableInPolyTime_codeToBits0.comp hi)).of_enc_eq fun _ => rfl
    have hB : ComputableInPolyTime
        (fun v : Fin 2 → ℕ => M_bnd * ((pairNatBits (v 1) (v 0)).length + 1) ^ E_bnd + 1)
        (encFinVec encNat 2) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const (encOut := encUnary) M_bnd).prod
            ((ComputableInPolyTime.unary_pow E_bnd).comp
              (ComputableInPolyTime.unary_add.comp
                ((ComputableInPolyTime.length_bits.comp hX).prod
                  (ComputableInPolyTime.const (encOut := encUnary) 1)))))).prod
          (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hdummyRound : ComputableInPolyTime
        (fun v : Fin 2 → ℕ =>
          List.replicate (M_bnd * ((pairNatBits (v 1) (v 0)).length + 1) ^ E_bnd + 1)
            (codeToBits0 0))
        (encFinVec encNat 2) (encList encBits) :=
      ComputableInPolyTime.replicate hB (ComputableInPolyTime.const (codeToBits0 0))
    have hall : ComputableInPolyTime allCands (encFinVec encNat 2) (encList encBits) := by
      refine ComputableInPolyTime.flatMapConst (List.finRange (R + 1)) fun r _ => ?_
      have hhist : ComputableInPolyTime
          (fun v : Fin 2 → ℕ => dummyHist (pairNatBits (v 1) (v 0)).length r.1)
          (encFinVec encNat 2) (encList (encList encBits)) :=
        ComputableInPolyTime.replicate (ComputableInPolyTime.const (encOut := encUnary) r.1)
          hdummyRound
      exact (hround_pt r).comp (hX.prod hhist)
    have hgood : ComputableInPolyTime (fun q : (Fin 2 → ℕ) × List Bool => goodCand q.1 q.2)
        (encPair (encFinVec encNat 2) encBits) encBool := by
      have hv := ComputableInPolyTime.fst (encFinVec encNat 2) encBits
      have hx := ComputableInPolyTime.snd (encFinVec encNat 2) encBits
      have hvi := hi.comp hv
      have hvu := hu.comp hv
      have huSz := ComputableInPolyTime.binary_size.comp hvu
      have hxLen := ComputableInPolyTime.length_bits.comp hx
      have hc1 := ComputableInPolyTime.decide_eq' hxLen huSz
      have hxCode := computableInPolyTime_bitsToCode0.comp hx
      have hgVal := (pvFunc0_computableInPolyTime g).comp
        (computableInPolyTime_finVec_mk (k := 1)
          (g := fun _ (q : (Fin 2 → ℕ) × List Bool) => bitsToCode0 q.2) fun _ =>
          hxCode.of_enc_eq fun _ => rfl)
      have hunCode := computableInPolyTime_unaryCode.comp huSz
      have hcirc := (pvFunc0_computableInPolyTime F.circSym).comp
        (computableInPolyTime_finVec_mk (k := 2)
          (g := fun j (q : (Fin 2 → ℕ) × List Bool) =>
            Fin.cases (unaryCode (q.1 1).size) (fun _ => q.1 0) j) fun j => by
          cases j using Fin.cases with
          | zero => exact hunCode.of_enc_eq fun _ => rfl
          | succ _ => exact hvi.of_enc_eq fun _ => rfl)
      have hcvVal := (pvFunc0_computableInPolyTime pvCircuitVal).comp
        (computableInPolyTime_finVec_mk (k := 2)
          (g := fun j (q : (Fin 2 → ℕ) × List Bool) =>
            Fin.cases (F.circSym.fn ![unaryCode (q.1 1).size, q.1 0])
              (fun _ => bitsToCode0 q.2) j) fun j => by
          cases j using Fin.cases with
          | zero =>
            exact hcirc.of_enc_eq fun q => by
              apply congrArg encNat; apply congrArg F.circSym.fn; ext l; fin_cases l <;> rfl
          | succ _ => exact hxCode.of_enc_eq fun _ => rfl)
      have hb1 := ComputableInPolyTime.decide_eq' hgVal
        (ComputableInPolyTime.const (encOut := encNat) 1)
      have hb2 := ComputableInPolyTime.decide_eq' hcvVal
        (ComputableInPolyTime.const (encOut := encNat) 1)
      have hneq := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hb1 hb2)
      exact (ComputableInPolyTime.bool_and.comp (hc1.prod hneq)).of_enc_eq fun q => by
        have hv1 : (fun _ : Fin 1 => bitsToCode0 q.2) = ![bitsToCode0 q.2] := by
          ext j; fin_cases j; rfl
        have hv2 : (fun j : Fin 2 =>
            Fin.cases (F.circSym.fn ![unaryCode (q.1 1).size, q.1 0])
              (fun _ => bitsToCode0 q.2) j) =
            ![F.circSym.fn ![unaryCode (q.1 1).size, q.1 0], bitsToCode0 q.2] := by
          ext j; fin_cases j <;> rfl
        simp only [goodCand, Function.comp_apply, hv2]
        simp only [hv1]
        cases decide (q.2.length = (q.1 1).size) <;>
        cases decide (g.fn ![bitsToCode0 q.2] = 1) <;>
        cases decide (pvCircuitVal.fn ![F.circSym.fn ![unaryCode (q.1 1).size, q.1 0],
          bitsToCode0 q.2] = 1) <;> rfl
    have hfilt := ComputableInPolyTime.filterWithInput hall hgood
    exact computableInPolyTime_bitsToCode0.comp
      ((ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp hfilt)
  let e : PVFunc 0 2 := pvFuncOfPlain eFn heComp
  -- Prove the universal QF refutation fact on `ℕ`, then lift to `TPV 0` (and `pv1BBTheory`).
  let fv2_0 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let fv2_1 : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let eT : (PVLang 0).Term (Fin 2 ⊕ Fin 0) := pvFuncT pvId e ![fv2_1, fv2_0]
  let qfE : (PVLang 0).Formula (Fin 2) :=
    (pvLe pvId (pvFuncT pvId (pvConstNat c_f) ![]) (pvBitLenT pvId fv2_0) ⊓
      pvLe pvId fv2_1 (pvBitLenT pvId (pvFuncT pvId p ![pvFuncT pvId pvUnaryCode ![fv2_0] ]))) ⟹
    ((pvFuncT pvId pvCodeBitsLen ![eT] =' pvBitLenT pvId fv2_0) ⊓
      ∼((pvFuncT pvId g ![eT] =' pvOneT pvId) ⇔
        (pvFuncT pvId pvCircuitVal
          ![pvFuncT pvId F.circSym ![pvFuncT pvId pvUnaryCode ![fv2_0], fv2_1], eT] ='
          pvOneT pvId)))
  have hqfE : qfE.IsQF := by
    have hiff : ((pvFuncT pvId g ![eT] =' pvOneT pvId) ⇔
        (pvFuncT pvId pvCircuitVal
          ![pvFuncT pvId F.circSym ![pvFuncT pvId pvUnaryCode ![fv2_0], fv2_1], eT] ='
          pvOneT pvId)).IsQF :=
      ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF)
    exact ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).imp
      ((BoundedFormula.IsAtomic.equal _ _).isQF.inf hiff.not)
  have hnatE : ∀ v : Fin 2 → ℕ,
      @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 2) qfE v := by
    intro v
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [qfE, eT, fv2_0, fv2_1, Formula.Realize, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_iff,
      BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT, realize_pvOneT,
      realize_pvFuncT0, realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl,
      pv0_nat_rel_le, pv0_nat_fun_eq, Matrix.cons_val_zero, pvConstNat_fn, pvBitLen_fn,
      pvUnaryCode_fn, pvCodeBitsLen_fn, pvOne_fn]
    intro ⟨hge, hi⟩
    set u := v 0
    set i := v 1
    set X := pairNatBits u i
    let zs : ℕ → List (List Bool) := fun _ =>
      List.replicate (M_bnd * (X.length + 1) ^ E_bnd + 1) (codeToBits0 0)
    obtain ⟨r, j, hj, hReal⟩ := hround_win X zs (fun t _ =>
      ⟨by simp [zs], fun z hz w => by
        simp only [zs, List.mem_replicate] at hz
        rw [hz.2, bitsToCode0_codeToBits0, pvZeroBound2_fn]⟩)
    have hmap : (List.range r.1).map zs = dummyHist X.length r.1 := by
      simp [zs, dummyHist]
    rw [hmap] at hReal
    have hup1 : pvUnpairNat1.fn ![bitsToCode0 X] = u := pvUnpairNat1_pair u i
    have hup2 : pvUnpairNat2.fn ![bitsToCode0 X] = i := pvUnpairNat2_pair u i
    simp only [ψ, wT, xT, uT, iT, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
      realize_pvLe, realize_pvBitLenT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1,
      realize_pvFuncT2, Term.realize, Sum.elim_inl, pv0_nat_rel_le, pv0_nat_fun_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, hup1, hup2, pvConstNat_fn, pvBitLen_fn,
      pvUnaryCode_fn, pvCodeBitsLen_fn, pvOne_fn, codeToBits0_bitsToCode0] at hReal
    obtain ⟨hx_len, hx_dis⟩ := hReal ⟨hge, hi⟩
    set cand := (roundFn r (X, dummyHist X.length r.1)).getD j []
    have hcand_good : goodCand ![i, u] cand = true := by
      simp only [goodCand, Matrix.cons_val_zero, Matrix.cons_val_one, hx_len, decide_true,
        Bool.true_and]
      by_cases h1 : g.fn ![bitsToCode0 cand] = 1 <;>
      by_cases h2 : pvCircuitVal.fn ![F.circSym.fn ![unaryCode u.size, i], bitsToCode0 cand] = 1
      · exact absurd ⟨fun _ => h2, fun _ => h1⟩ hx_dis
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩ hx_dis
    -- Either `cand` is in `roundFn r ...` (so `allCands` contains a good element),
    -- or `cand = []` (contradicting `hx_len : 0 = u.size` since `u.size ≥ c_f ≥ 1`).
    have hj_lt : j < (roundFn r (X, dummyHist X.length r.1)).length := by
      by_contra hge_len
      have hnil : cand = [] := List.getD_eq_default _ _ (by omega)
      rw [hnil, List.length_nil] at hx_len
      have : 1 ≤ u.size := le_trans hc_f hge
      omega
    have hcand_mem : cand ∈ allCands ![i, u] := by
      simp only [allCands, Matrix.cons_val_zero, Matrix.cons_val_one, List.mem_flatMap]
      refine ⟨r, List.mem_finRange r, ?_⟩
      change (roundFn r (X, dummyHist X.length r.1)).getD j [] ∈ _
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact List.getElem_mem hj_lt
    have hfilt_ne : ((allCands ![i, u]).filter (goodCand ![i, u])) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hcand_mem, hcand_good⟩)
    cases hfl : ((allCands ![i, u]).filter (goodCand ![i, u])) with
    | nil => exact absurd hfl hfilt_ne
    | cons x₀ xs =>
      have hx₀_good : goodCand ![i, u] x₀ = true :=
        (List.mem_filter.mp (by rw [hfl]; exact List.mem_cons_self ..)).2
      have he_eq : e.fn ![i, u] = bitsToCode0 x₀ := by
        rw [show e = pvFuncOfPlain eFn heComp from rfl, pvFuncOfPlain_fn]
        simp only [eFn, hfl, List.headD_cons]
      rw [he_eq, codeToBits0_bitsToCode0]
      simp only [goodCand, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.and_eq_true] at hx₀_good
      refine ⟨of_decide_eq_true hx₀_good.1, ?_⟩
      intro hiff
      have hbad := hx₀_good.2
      by_cases h1 : g.fn ![bitsToCode0 x₀] = 1
      · have h2 := hiff.mp h1; simp [h1, h2] at hbad
      · have h2 : pvCircuitVal.fn ![F.circSym.fn ![unaryCode u.size, i], bitsToCode0 x₀] ≠ 1 :=
          fun h' => h1 (hiff.mpr h')
        simp [h1, h2] at hbad
  -- Lift `qfE` to every model `M ⊨ pv1BBTheory`.
  refine ⟨c_f, hc_f, e, ?_⟩
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
  have : M.Carrier ⊨ TPV 0 := hM0
  rw [realize_refuterSentence]
  intro u hge i hi
  have hM := pv0_fact (M := M.Carrier) qfE hqfE hnatE ![u, i]
  simp only [qfE, eT, fv2_0, fv2_1, Formula.Realize, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT, realize_pvOneT,
      realize_pvFuncT0,
    realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hM
  exact hM ⟨hge, hi⟩

/-! ### Main Theorem of Section 5.1 (`Theorem \ref{theoremkobb}`, `unprovability.tex:59-90`) -/

/-- **Theorem (`theoremkobb`, `unprovability.tex:59-90`, extending Krajíček--Oliveira [KO17] to
`PV_1 + BB(Σ^b_1)`)**:
For every `k ≥ 1`, there exists a unary `PV_1` symbol `h` such that for every `c ≥ 1`,
`PV_1 + BB(Σ^b_1) ⊬ UP_{k, c}(h)`. -/
theorem theorem_kobb {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : PVFunc 0 1, ∀ c ≥ 1, ¬ (pv1BBTheory ⊨ᵇ upSentence k c h) := by
  by_contra hAll
  push Not at hAll
  -- Step 1: Apply `hAll` to `g := pvKoDiag (3k + 2)` for `c₀ ≥ 1` with `PV_1 + BB ⊢ UP_{k, c₀}(g)`.
  let g := pvKoDiag (3 * k + 2) (by omega)
  obtain ⟨c₀, hc₀, hUPg⟩ := hAll g
  -- Step 2: Push `UP_{k, c₀}(g)` into `pvParTerm_round_decomposition`.
  let uT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let cT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 1)
  let zT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let ψ : (PVLang 0).BoundedFormula (Fin 2) 1 :=
    pvLe pvId (pvOneT pvId) (pvBitLenT pvId uT) ⟹
    ((pvFuncT pvId (pvIsCircuitSize c₀ k) ![uT, cT] =' pvOneT pvId) ⊓
      ((pvFuncT pvId pvCodeBitsLen ![zT] =' pvBitLenT pvId uT) ⟹
        ((pvFuncT pvId g ![zT] =' pvOneT pvId) ⇔
          (pvFuncT pvId pvCircuitVal ![cT, zT] =' pvOneT pvId))))
  have hψ : ψ.IsQF := by
    have hiff : ((pvFuncT pvId g ![zT] =' pvOneT pvId) ⇔
        (pvFuncT pvId pvCircuitVal ![cT, zT] =' pvOneT pvId)).IsQF :=
      ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF).inf
        ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF)
    exact (BoundedFormula.IsAtomic.rel _ _).isQF.imp
      ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
        ((BoundedFormula.IsAtomic.equal _ _).isQF.imp hiff))
  have hProv : ∀ (M : Type) [(PVLang 0).Structure M]
      [M ⊨ (TPV 0 ∪ (pvLangHom (Nat.zero_le 0)).onTheory
        (bbScheme pvId (fun {_} χ => IsSigmaB 1 χ)))]
      [Nonempty M] (u : M),
      ∃ C : M, ∀ z : M,
        Structure.RelMap (L := PVLang 0) PVRel.le
          ![z, Structure.funMap (L := PVLang 0) pvBitsOfLenBound2 ![u, C] ] →
        ψ.Realize ![u, C] ![z] := by
    intro M _ hM _ u
    have hMBB : M ⊨ pv1BBTheory := by rw [pv1BBTheory_eq_onTheory]; exact hM
    have hM0 : M ⊨ TPV 0 := Theory.Model.mono hMBB Set.subset_union_left
    have : M ⊨ TPV 0 := hM0
    -- Lift the QF equality `pvBitsOfLenBound2(u, C) = pvBitsOfLenBound(u)`.
    let qfB : (PVLang 0).Formula (Fin 2) :=
      pvFuncT pvId pvBitsOfLenBound2 ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] ='
        pvFuncT pvId pvBitsOfLenBound ![Term.var (Sum.inl 0)]
    have hqfB : qfB.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF
    have hnatB : ∀ v : Fin 2 → ℕ,
        @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 2) qfB v := by
      intro v
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [qfB, Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT2, Term.realize, Sum.elim_inl, pv0_nat_fun_eq, pvBitsOfLenBound2_fn,
        pvBitsOfLenBound_fn]
    have hUPM := (realize_upSentence (M := M) k c₀ g).mp
      (Theory.models_sentence_iff.mp hUPg (Theory.ModelType.of pv1BBTheory M))
    by_cases hu1 : Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvOne 0)) ![],
          Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] ]
    · obtain ⟨C, hC_circ, hC_eval⟩ := hUPM u hu1
      have hBeq := pv0_fact (M := M) qfB hqfB hnatB ![u, C]
      simp only [qfB, Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
        realize_pvFuncT2, Term.realize, Sum.elim_inl, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hBeq
      refine ⟨C, fun z hz => ?_⟩
      have hz' : Structure.RelMap (pvId.onRelation PVRel.le)
          ![z, Structure.funMap (pvId.onFunction pvBitsOfLenBound) ![u] ] := by
        rw [← hBeq]
        exact hz
      simp only [ψ, uT, cT, zT, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT,
        realize_pvOneT, realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact fun _ => ⟨hC_circ, fun hzlen => hC_eval z hz' hzlen⟩
    · refine ⟨u, fun z _ => ?_⟩
      simp only [ψ, uT, cT, zT, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT,
        realize_pvOneT, realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact fun h' => absurd h' hu1
  obtain ⟨R, M_bnd, E_bnd, roundFn, hround_pt, hround_win⟩ :=
    pvParTerm_round_decomposition pvBitsOfLenBound2 ψ hψ hProv
  -- Step 3: Build polynomial bound symbol `p` for `M_bnd * (|(uBits n)| + 1) ^ E_bnd + 1`.
  let uBits : ℕ → List Bool := fun n => codeToBits0 (unaryCode n)
  have huBits_pt : ComputableInPolyTime uBits encUnary encBits :=
    computableInPolyTime_codeToBits0.comp computableInPolyTime_unaryCode
  let B : ℕ → ℕ := fun n => M_bnd * ((uBits n).length + 1) ^ E_bnd + 1
  have hB_pt : ComputableInPolyTime B encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const (encOut := encUnary) M_bnd).prod
          ((ComputableInPolyTime.unary_pow E_bnd).comp
            (ComputableInPolyTime.unary_add.comp
              ((ComputableInPolyTime.length_bits.comp huBits_pt).prod
                (ComputableInPolyTime.const (encOut := encUnary) 1)))))).prod
        (ComputableInPolyTime.const (encOut := encUnary) 1))
  let p : PVFunc 0 1 := pvFuncOfPlain (fun v => unaryCode (B (v 0).size))
    (computableInPolyTime_unaryCode.comp
      (hB_pt.comp (ComputableInPolyTime.binary_size.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))
  have hp_size : ∀ n : ℕ, (p.fn ![unaryCode n]).size = B n := by
    intro n
    rw [pvFuncOfPlain_fn, Matrix.cons_val_zero, unaryCode_size, unaryCode_size]
  -- Step 4: By induction on `t ≤ R + 1`, build polytime teacher strategies for rounds `0 .. t-1`.
  have hind : ∀ t (ht : t ≤ R + 1),
      ∃ (Nt : ℕ) (tf : Fin t → ℕ → List (List Bool)),
        1 ≤ Nt ∧
        (∀ s : Fin t, ComputableInPolyTime (tf s) encUnary (encList encBits)) ∧
        (∀ (s : Fin t) (n : ℕ), Nt ≤ n →
          (tf s n).length = B n ∧
          (∀ z ∈ tf s n, z.length = n) ∧
          (∀ j < B n,
            let hist : List (List (List Bool)) :=
              (List.finRange s.1).map fun q => tf ⟨q.1, by omega⟩ n
            let cand := (roundFn ⟨s.1, by omega⟩ (uBits n, hist)).getD j []
            isCircuitCodeOfSize n (c₀ * n ^ k) cand = true →
            ¬(g.fn ![bitsToCode0 ((tf s n).getD j [])] = 1 ↔
              pvCircuitVal.fn ![bitsToCode0 cand, bitsToCode0 ((tf s n).getD j [])] = 1))) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨1, fun s => s.elim0, le_rfl, fun s => s.elim0, fun s => s.elim0⟩
    | succ t ih =>
      obtain ⟨Nt, tf, hNt1, htf_pt, htf_spec⟩ := ih (by omega)
      -- Construct uniform circuit family `F_t` for round `t` using fixed teacher history `tf`.
      let histFn : ℕ → List (List (List Bool)) := fun n =>
        (List.finRange t).map fun q => tf q n
      have hhist_pt : ComputableInPolyTime histFn encUnary (encList (encList encBits)) :=
        ComputableInPolyTime.mapConst (List.finRange t) (fun q _ => htf_pt q)
      let candFn : ℕ × ℕ → List Bool := fun q =>
        (roundFn ⟨t, by omega⟩ (uBits q.1, histFn q.1)).getD q.2 []
      have hcand_pt : ComputableInPolyTime candFn (encPair encUnary encNat) encBits := by
        have hn := ComputableInPolyTime.fst encUnary encNat
        have hj := ComputableInPolyTime.snd encUnary encNat
        have hX : ComputableInPolyTime (fun q : ℕ × ℕ => uBits q.1)
            (encPair encUnary encNat) encBits := huBits_pt.comp hn
        have hlist := (hround_pt ⟨t, by omega⟩).comp (hX.prod (hhist_pt.comp hn))
        have hjU := ComputableInPolyTime.binary_min_unary.comp
          (((ComputableInPolyTime.length_list encBits).comp hlist).prod hj)
        have hget := ComputableInPolyTime.listGetDWithInput hlist hjU ([] : List Bool)
        exact hget.of_enc_eq fun q => by
          simp only [candFn, Function.comp_apply]
          by_cases hlt : q.2 < (roundFn ⟨t, by omega⟩ (uBits q.1, histFn q.1)).length
          · rw [Nat.min_eq_right hlt.le]
          · rw [Nat.min_eq_left (by omega), List.getD_eq_default _ _ le_rfl,
              List.getD_eq_default _ _ (by omega)]
      let cSymFn : (Fin 2 → ℕ) → ℕ := fun v =>
        let n := (v 0).size
        let cand := candFn (n, v 1)
        if isCircuitCodeOfSize n (c₀ * n ^ k) cand then bitsToCode0 cand
        else bitsToCode0 (encTrivialCircuit n)
      have hcSym_pt : ComputableInPolyTime cSymFn (encFinVec encNat 2) encNat := by
        have hn := ComputableInPolyTime.binary_size.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)
        have hj := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1
        have hcand := hcand_pt.comp (hn.prod hj)
        have hsz := ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const (encOut := encUnary) c₀).prod
            ((ComputableInPolyTime.unary_pow k).comp hn))
        have hok := computableInPolyTime_isCircuitCodeOfSize.comp ((hn.prod hsz).prod hcand)
        have htriv := computableInPolyTime_bitsToCode0.comp
          (computableInPolyTime_encTrivialCircuit.comp hn)
        exact ComputableInPolyTime.ite' hok (computableInPolyTime_bitsToCode0.comp hcand) htriv
      let F_t : UniformCircuitFamily c₀ k p := {
        hc := hc₀
        hk := hk
        circSym := pvFuncOfPlain cSymFn hcSym_pt
        hvalid := fun n i hn1 _ => by
          rw [pvFuncOfPlain_fn]
          simp only [cSymFn, Matrix.cons_val_zero, Matrix.cons_val_one, unaryCode_size]
          split_ifs with hok
          · rwa [codeToBits0_bitsToCode0]
          · rw [codeToBits0_bitsToCode0]
            exact isCircuitCodeOfSize_encTrivialCircuit hn1
      }
      -- Invoke `hAll` + `lemma_refuter` on `pvSuccRep F_t`!
      obtain ⟨c_t, hc_t, hUP_t⟩ := hAll (pvSuccRep F_t)
      obtain ⟨c_f, hc_f, e_t, hRef_t⟩ := lemma_refuter F_t hc_t hUP_t
      -- Extract the standard-model refutation property of `e_t` on `ℕ`.
      have hRef_nat : ∀ n ≥ c_f, ∀ j ≤ B n,
          (codeToBits0 (e_t.fn ![j, unaryCode n])).length = n ∧
          ¬(g.fn ![e_t.fn ![j, unaryCode n] ] = 1 ↔
            pvCircuitVal.fn ![F_t.circSym.fn ![unaryCode n, j],
              e_t.fn ![j, unaryCode n] ] = 1) := by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        have hnatBB : ℕ ⊨ pv1BBTheory := by
          refine ⟨fun σ hσ => ?_⟩
          rcases hσ with h0 | hbb
          · exact (nat_models_TPV 0).realize_of_mem _ h0
          · rcases hbb with ⟨m, χ, _, rfl⟩
            rw [realize_bbBAxiom]
            intro q x t
            dsimp only
            intro h
            simp only [pv0_nat_rel_le, pv0_nat_fun_eq, pvIdFn_fn, pvBitLen_fn, pvSeqGet_fn,
              Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
            let ys : List ℕ :=
              (List.range (x.size + 1)).map fun j => if hj : j ≤ x.size then (h j hj).choose else 0
            refine ⟨pvSeqEncode ys, fun j hj => ?_⟩
            have hget : pvSeqGetFn (pvSeqEncode ys) j = (h j hj).choose := by
              rw [pvSeqGetFn_encode]
              have hjlt : j < ys.length := by simp [ys]; omega
              rw [List.getD_eq_getElem _ _ hjlt]
              simp [ys, hj]
            rw [hget]
            exact (h j hj).choose_spec.2
        have hM := (realize_refuterSentence (M := ℕ) p F_t.circSym g e_t c_f).mp
          (Theory.models_sentence_iff.mp hRef_t (Theory.ModelType.of pv1BBTheory ℕ))
        intro n hn j hj
        have hinst := hM (unaryCode n)
          (by
            simp only [pv0_nat_rel_le, pv0_nat_fun_eq, pvConstNat_fn, pvBitLen_fn,
              Matrix.cons_val_zero, unaryCode_size]
            exact hn) j
          (by
            simp only [pv0_nat_rel_le, pv0_nat_fun_eq, pvBitLen_fn, pvUnaryCode_fn,
              Matrix.cons_val_zero, unaryCode_size, hp_size]
            exact hj)
        simp only [pv0_nat_fun_eq, pvCodeBitsLen_fn, pvBitLen_fn, pvOne_fn, pvUnaryCode_fn,
          Matrix.cons_val_zero, unaryCode_size] at hinst
        exact hinst
      -- Define the polytime teacher function for round `t`.
      let tf_t : ℕ → List (List Bool) := fun n =>
        (List.range (B n)).map fun j => codeToBits0 (e_t.fn ![j, unaryCode n])
      have htf_t_pt : ComputableInPolyTime tf_t encUnary (encList encBits) := by
        have hrange : ComputableInPolyTime (fun n : ℕ => List.range (B n))
            encUnary (encList encNat) := by
          have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate (B n) false)
              encUnary (encList encBool) :=
            ComputableInPolyTime.replicate hB_pt (ComputableInPolyTime.const false)
          have hzip := (ComputableInPolyTime.zipIdx encBool).comp hrep
          have hsnd : ComputableInPolyTime (fun q : ℕ × (Bool × ℕ) => q.2.2)
              (encPair encUnary (encPair encBool encUnary)) encNat :=
            ComputableInPolyTime.unary_to_binary.comp
              ((ComputableInPolyTime.snd encBool encUnary).comp
                (ComputableInPolyTime.snd encUnary (encPair encBool encUnary)))
          exact (ComputableInPolyTime.mapWith hsnd ComputableInPolyTime.id' hzip).of_enc_eq
            fun n => by
              congr 1; apply List.ext_getElem (by simp)
              intro j _ _; simp
        have hstep : ComputableInPolyTime
            (fun q : ℕ × ℕ => codeToBits0 (e_t.fn ![q.2, unaryCode q.1]))
            (encPair encUnary encNat) encBits := by
          have hn := ComputableInPolyTime.fst encUnary encNat
          have hj := ComputableInPolyTime.snd encUnary encNat
          have hunCode := computableInPolyTime_unaryCode.comp hn
          have hev := (pvFunc0_computableInPolyTime e_t).comp
            (computableInPolyTime_finVec_mk (k := 2)
              (g := fun l (q : ℕ × ℕ) => Fin.cases q.2 (fun _ => unaryCode q.1) l) fun l => by
                cases l using Fin.cases with
                | zero => exact hj
                | succ _ => exact hunCode)
          exact (computableInPolyTime_codeToBits0.comp hev).of_enc_eq fun q => by
            congr 3; ext l; fin_cases l <;> rfl
        exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hrange
      -- Extend `tf` from `Fin t` to `Fin (t + 1)`.
      let tf' : Fin (t + 1) → ℕ → List (List Bool) := fun s =>
        if h : s.1 < t then tf ⟨s.1, h⟩ else tf_t
      refine ⟨max Nt c_f, tf', le_trans hNt1 (le_max_left _ _), fun s => ?_, fun s n hn => ?_⟩
      · dsimp only [tf']
        split_ifs with hlt
        · exact htf_pt ⟨s.1, hlt⟩
        · exact htf_t_pt
      · have hn_Nt : Nt ≤ n := le_trans (le_max_left _ _) hn
        have hn_cf : c_f ≤ n := le_trans (le_max_right _ _) hn
        by_cases hlt : s.1 < t
        · have htf'_eq : tf' s n = tf ⟨s.1, hlt⟩ n := by simp only [tf', hlt, ↓reduceDIte]
          have hhist_eq : (List.finRange s.1).map (fun q => tf' ⟨q.1, by omega⟩ n) =
              (List.finRange s.1).map (fun q => tf ⟨q.1, by omega⟩ n) := by
            refine List.map_congr_left fun q _ => ?_
            have hqlt : q.1 < t := by omega
            simp only [tf', hqlt, ↓reduceDIte]
          obtain ⟨hlen, hmem, hdis⟩ := htf_spec ⟨s.1, hlt⟩ n hn_Nt
          refine ⟨by rw [htf'_eq]; exact hlen, fun z hz => hmem z (by rwa [← htf'_eq]),
            fun j hj hok => ?_⟩
          rw [hhist_eq] at hok ⊢
          rw [htf'_eq]
          exact hdis j hj hok
        · have hs_eq : s.1 = t := by omega
          have htf'_eq : tf' s n = tf_t n := by simp only [tf', hlt, ↓reduceDIte]
          have hhist_eq : (List.finRange s.1).map (fun q => tf' ⟨q.1, by omega⟩ n) =
              histFn n := by
            apply List.ext_getElem (by simp [histFn, hs_eq])
            intro q hq1 hq2
            simp only [histFn, List.length_map, List.length_finRange] at hq1 hq2
            simp only [histFn, List.getElem_map, List.getElem_finRange, Fin.val_cast, tf', hq2,
              ↓reduceDIte]
            congr 1
          refine ⟨by rw [htf'_eq]; simp [tf_t], fun z hz => ?_, fun j hj hok => ?_⟩
          · rw [htf'_eq] at hz
            simp only [tf_t, List.mem_map, List.mem_range] at hz
            obtain ⟨j, hj, rfl⟩ := hz
            exact (hRef_nat n hn_cf j hj.le).1
          · rw [htf'_eq]
            have hget : (tf_t n).getD j [] = codeToBits0 (e_t.fn ![j, unaryCode n]) := by
              rw [List.getD_eq_getElem _ _ (by simp [tf_t, hj])]
              simp [tf_t]
            have hcand_eq : candFn (n, j) =
                (roundFn ⟨s.1, by omega⟩ (uBits n,
                  (List.finRange s.1).map fun q => tf' ⟨q.1, by omega⟩ n)).getD j [] := by
              simp only [candFn, hhist_eq, hs_eq]
            have hcirc_eq : F_t.circSym.fn ![unaryCode n, j] = bitsToCode0
                ((roundFn ⟨s.1, by omega⟩ (uBits n,
                  (List.finRange s.1).map fun q => tf' ⟨q.1, by omega⟩ n)).getD j []) := by
              rw [show F_t.circSym = pvFuncOfPlain cSymFn hcSym_pt from rfl, pvFuncOfPlain_fn]
              simp only [cSymFn, Matrix.cons_val_zero, Matrix.cons_val_one, unaryCode_size,
                hcand_eq, hok, ↓reduceIte]
            rw [hget, bitsToCode0_codeToBits0, ← hcirc_eq]
            exact (hRef_nat n hn_cf j hj.le).2
  -- Step 5: Instantiate `hind (R + 1)` and apply `hround_win` at `n := Nt` for a contradiction!
  obtain ⟨Nall, tf, hN1, _, htf_spec⟩ := hind (R + 1) le_rfl
  let X := uBits Nall
  let zs : ℕ → List (List Bool) := fun r => if h : r < R + 1 then tf ⟨r, h⟩ Nall else []
  have hzs : ∀ r < R + 1, (zs r).length = M_bnd * (X.length + 1) ^ E_bnd + 1 ∧
      ∀ z ∈ zs r, ∀ v : ℕ, bitsToCode0 z ≤ pvBitsOfLenBound2.fn ![bitsToCode0 X, v] := by
    intro r hr
    simp only [zs, hr, ↓reduceDIte, X]
    obtain ⟨hlen, hmem, _⟩ := htf_spec ⟨r, hr⟩ Nall le_rfl
    refine ⟨hlen, fun z hz v => ?_⟩
    have hzlen := hmem z hz
    rw [pvBitsOfLenBound2_fn, show bitsToCode0 (uBits Nall) = unaryCode Nall from
      bitsToCode0_codeToBits0 _, unaryCode_size]
    have h1 : bitsToCode0 z < 2 ^ (bitsToCode0 z).size := Nat.lt_size_self _
    have h2 : 2 ^ (bitsToCode0 z).size ≤ 2 ^ (Nall + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [← hzlen]; exact bitsToCode0_size_le z)
    omega
  obtain ⟨r, j, hj, hReal⟩ := hround_win X zs hzs
  have hhist : (List.range r.1).map zs =
      (List.finRange r.1).map fun q => tf ⟨q.1, by omega⟩ Nall := by
    apply List.ext_getElem (by simp)
    intro q hq1 hq2
    simp only [List.length_map, List.length_range] at hq1
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.val_cast, zs,
      show q < R + 1 by omega, ↓reduceDIte]
  rw [hhist] at hReal
  let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
  have hXcode : bitsToCode0 X = unaryCode Nall := bitsToCode0_codeToBits0 _
  simp only [ψ, uT, cT, zT, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvBitLenT,
    realize_pvOneT, realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl, Sum.elim_inr,
    pv0_nat_rel_le, pv0_nat_fun_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hXcode,
    pvOne_fn, pvBitLen_fn, pvIsCircuitSize_fn, pvCodeBitsLen_fn, unaryCode_size,
    codeToBits0_bitsToCode0] at hReal
  obtain ⟨hC_ok, hC_eq⟩ := hReal hN1
  have hvalid : isCircuitCodeOfSize Nall (c₀ * Nall ^ k)
      ((roundFn r (X, (List.finRange r.1).map fun q => tf ⟨q.1, by omega⟩ Nall)).getD j []) =
      true := by
    cases hval : isCircuitCodeOfSize Nall (c₀ * Nall ^ k)
        ((roundFn r (X, (List.finRange r.1).map fun q => tf ⟨q.1, by omega⟩ Nall)).getD j [])
    · rw [hval] at hC_ok; simp at hC_ok
    · rfl
  obtain ⟨hlen_r, hmem_r, hdis_r⟩ := htf_spec r Nall le_rfl
  have hr_lt : r.1 < R + 1 := r.2
  have hz_eq : (zs r.1).getD j [] = (tf r Nall).getD j [] := by simp only [zs, hr_lt, ↓reduceDIte]
  have hB_eq : B Nall = M_bnd * (X.length + 1) ^ E_bnd + 1 := rfl
  have hz_len : ((tf r Nall).getD j []).length = Nall := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hmem_r _ (List.getElem_mem (by omega))
  rw [hz_eq] at hC_eq
  exact hdis_r j (by omega) hvalid (hC_eq hz_len)

end Papers.arxiv_2602_19934
