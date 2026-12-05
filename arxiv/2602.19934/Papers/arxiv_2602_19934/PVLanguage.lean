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

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Complexity
public import Papers.arxiv_2602_19934.OraclePolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# First-Order Language `PV_{i+1}` and Polynomial-Time Arithmetic / Sequence Coding

This module defines the first-order languages `PVLang i` (representing the language of `PV_{i+1}`
with function symbols for all `FP^{Σ^p_i}` functions on `ℕ` under binary encoding `encNat` and the
binary order relation `≤`) and constructs the standard `PV_1` arithmetic, Boolean, pairing, and
sequence-coding primitives used throughout `BoundedArithmetic`, `WitnessingTheories`,
`Separations`, `UnprovabilityKO`, and `UnprovabilityPS`:

* `encFinVec`: framed binary encoding of fixed-length tuples `Fin k → α`.
* `PVLang i`: first-order language of `PV_{i+1}` with standard model `pvNatStructure i` on `ℕ`,
  canonical inclusions `pvLangHom : PVLang i →ᴸ PVLang j` (`i ≤ j`), term computability
  `pvTerm_computable`, and open-formula decidability `pvQF_decidable_polyTime`.
* Bijective bit-string coding (`bitsToCode`, `codeToBits`), pairing (`pvPairFn`, `pvFstFn`,
  `pvSndFn`), and framed sequence coding (`pvSeqEncode`, `pvSeqDecode`, `pvSeqIsFn`, `pvSeqLenFn`,
  `pvSeqGetFn`, `pvSeqExtFn`, `pvSeqPairUpFn`, `pvSeqConcatFn`, `pvSeqRegroupFn`,
  `pvSeqApplyFn`, `pvSeqComposeFn`), all certified as `PV_1` / `PV_{i+1}` function symbols.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Fixed-arity tuple encodings and `PVLang i` -/

/-- Framed encoding of a fixed-arity tuple `Fin k → α` as a list of length `k`. -/
def encFinVec {α : Type} (enc : α ↪ List Bool) (k : ℕ) : (Fin k → α) ↪ List Bool where
  toFun v := encList enc (List.ofFn v)
  inj' := by
    intro u v h
    have h1 : List.ofFn u = List.ofFn v := (encList enc).injective h
    ext j
    have h2 := congrArg (fun l => l[j.1]?) h1
    simpa [List.getElem?_ofFn] using h2

theorem encFinVec_apply {α : Type} (enc : α ↪ List Bool) (k : ℕ) (v : Fin k → α) :
    encFinVec enc k v = encList enc (List.ofFn v) := by
  rfl

/-- Projecting coordinate `j : Fin k` from an `encFinVec` tuple is polynomial-time. -/
theorem computableInPolyTime_finVec_apply {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    (d : α) (j : Fin k) :
    ComputableInPolyTime (fun v : Fin k → α => v j) (encFinVec enc k) enc := by
  have hlist : ComputableInPolyTime (fun v : Fin k → α => List.ofFn v)
      (encFinVec enc k) (encList enc) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hget := ComputableInPolyTime.listGetDWithInput hlist (.const j.1) d
  convert hget using 1
  funext v
  rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_ofFn]

/-- Constructing a tuple `Fin k → α` from `k` polynomial-time coordinate functions is
polynomial-time. -/
theorem computableInPolyTime_finVec_mk {α β : Type} {encIn : β ↪ List Bool}
    {enc : α ↪ List Bool} {k : ℕ} {g : Fin k → β → α}
    (hg : ∀ j, ComputableInPolyTime (g j) encIn enc) :
    ComputableInPolyTime (fun x j => g j x) encIn (encFinVec enc k) := by
  have hmap : ComputableInPolyTime (fun x => (List.finRange k).map (fun j => g j x))
      encIn (encList enc) :=
    ComputableInPolyTime.mapConst (List.finRange k) (fun j _ => hg j)
  refine hmap.of_enc_eq fun x => ?_
  rw [encFinVec_apply]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [List.getElem_ofFn, List.getElem_finRange]

/-- Oracle polynomial-time tuple construction for `encFinVec`. -/
theorem oracle_finVec_mk {A : Set (List Bool)} {α β : Type} {encIn : β ↪ List Bool}
    {enc : α ↪ List Bool} {k : ℕ} {g : Fin k → β → α}
    (hg : ∀ j, ComputableInPolyTimeWithOracle A (g j) encIn enc) :
    ComputableInPolyTimeWithOracle A (fun x j => g j x) encIn (encFinVec enc k) := by
  induction k with
  | zero =>
    have hconst : ComputableInPolyTime (fun (_ : β) => (Fin.elim0 : Fin 0 → α))
        encIn (encFinVec enc 0) :=
      ComputableInPolyTime.const Fin.elim0
    have hEq : (fun x j => g j x) = (fun (_ : β) => (Fin.elim0 : Fin 0 → α)) := by
      funext x j; exact j.elim0
    rw [hEq]
    exact hconst.computableInPolyTimeWithOracle A
  | succ k ih =>
    have h0 : ComputableInPolyTimeWithOracle A (g 0) encIn enc := hg 0
    have htl : ComputableInPolyTimeWithOracle A (fun x (j : Fin k) => g j.succ x)
        encIn (encFinVec enc k) := ih (fun j => hg j.succ)
    have hpair : ComputableInPolyTimeWithOracle A
        (fun x => ((x, g 0 x), fun j : Fin k => g j.succ x))
        encIn (encPair (encPair encIn enc) (encFinVec enc k)) :=
      oracle_bind_with (g := fun x a => ((x, a), fun j : Fin k => g j.succ x)) h0
        ((ComputableInPolyTime.id'.computableInPolyTimeWithOracle A).prod
          (htl.preprocess (ComputableInPolyTime.fst encIn enc)))
    have hcomb : ComputableInPolyTime
        (fun p : (β × α) × (Fin k → α) => (Fin.cons p.1.2 p.2 : Fin (k + 1) → α))
        (encPair (encPair encIn enc) (encFinVec enc k)) (encFinVec enc (k + 1)) := by
      have ha : ComputableInPolyTime (fun p : (β × α) × (Fin k → α) => p.1.2)
          (encPair (encPair encIn enc) (encFinVec enc k)) enc :=
        (ComputableInPolyTime.fst _ _).snd'
      have hrest : ComputableInPolyTime (fun p : (β × α) × (Fin k → α) => List.ofFn p.2)
          (encPair (encPair encIn enc) (encFinVec enc k)) (encList enc) :=
        (ComputableInPolyTime.of_eq (encIn := encFinVec enc k) (encOut := encList enc)
          fun _ => rfl).comp (ComputableInPolyTime.snd _ _)
      have hcons := (ComputableInPolyTime.cons enc).comp (ha.prod hrest)
      refine hcons.of_enc_eq fun p => ?_
      rw [encFinVec_apply, List.ofFn_succ]
      rfl
    have hres := hpair.map hcomb
    convert hres using 1
    funext x j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- Function symbols of arity `k` in `PV_{i+1}`: all functions `(Fin k → ℕ) → ℕ` computable in
polynomial time with oracle `canonicalSigmaPOracle i` on binary inputs/outputs. -/
@[ext]
structure PVFunc (i k : ℕ) : Type where
  /-- Underlying total function `(Fin k → ℕ) → ℕ`. -/
  fn : (Fin k → ℕ) → ℕ
  /-- Oracle polynomial-time certificate under binary vector encoding. -/
  computable : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) fn
    (encFinVec encNat k) encNat

/-- Relation symbols of `PV_{i+1}`: binary ordering `≤` (equality is built into first-order
logic). -/
inductive PVRel : ℕ → Type
  | le : PVRel 2
  deriving DecidableEq

/-- The first-order language of `PV_{i+1}` (for `i = 0`, the language of `PV_1` containing
symbols for all `FP` functions). -/
@[expose]
def PVLang (i : ℕ) : FirstOrder.Language.{0, 0} where
  Functions := PVFunc i
  Relations := PVRel

/-- Standard model of `PVLang i` on `ℕ`. -/
@[instance_reducible]
def pvNatStructure (i : ℕ) : (PVLang i).Structure ℕ where
  funMap f v := f.fn v
  RelMap r v := match r with | .le => v 0 ≤ v 1

theorem pvNatStructure_funMap {i k : ℕ} (f : PVFunc i k) (v : Fin k → ℕ) :
    @FirstOrder.Language.Structure.funMap (PVLang i) ℕ (pvNatStructure i) k f v = f.fn v := by
  rfl

theorem pvNatStructure_relMap_le {i : ℕ} (v : Fin 2 → ℕ) :
    @FirstOrder.Language.Structure.RelMap (PVLang i) ℕ (pvNatStructure i) 2 PVRel.le v ↔
      v 0 ≤ v 1 := by
  rfl

/-- Helper to lift a `PVFunc i k` to `PVFunc j k` whenever `i ≤ j`. -/
def pvFuncLift {i j k : ℕ} (hij : i ≤ j) (f : PVFunc i k) : PVFunc j k :=
  ⟨f.fn, computableInPolyTimeWithOracle_canonical_of_mem_SigmaP
    (SigmaP_mono hij (canonicalSigmaPOracle_mem_SigmaP i)) f.computable⟩

/-- Canonical language inclusion `PVLang i →ᴸ PVLang j` for `i ≤ j`. -/
def pvLangHom {i j : ℕ} (hij : i ≤ j) : PVLang i →ᴸ PVLang j where
  onFunction _ f := pvFuncLift hij f
  onRelation _ r := r

theorem pvLangHom_onFunction {i j k : ℕ} (hij : i ≤ j) (f : PVFunc i k) :
    (pvLangHom hij).onFunction f = pvFuncLift hij f := by rfl

theorem pvLangHom_onRelation {i j k : ℕ} (hij : i ≤ j) (r : PVRel k) :
    (pvLangHom hij).onRelation r = r := by rfl

theorem pvLangHom_realize_term {i j : ℕ} (hij : i ≤ j) {α : Type} (v : α → ℕ)
    (t : (PVLang i).Term α) :
    @Term.realize (PVLang j) ℕ (pvNatStructure j) α v ((pvLangHom hij).onTerm t) =
      @Term.realize (PVLang i) ℕ (pvNatStructure i) α v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [LHom.onTerm, Term.realize]
    change f.fn _ = f.fn _
    congr 1
    funext k
    exact ih k

theorem pvLangHom_realize_boundedFormula {i j : ℕ} (hij : i ≤ j) {α : Type} :
    ∀ {n : ℕ} (φ : (PVLang i).BoundedFormula α n) (v : α → ℕ) (xs : Fin n → ℕ),
      @BoundedFormula.Realize (PVLang j) ℕ (pvNatStructure j) α n
          ((pvLangHom hij).onBoundedFormula φ) v xs ↔
        @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) α n φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    let _ : (PVLang i).Structure ℕ := pvNatStructure i
    let _ : (PVLang j).Structure ℕ := pvNatStructure j
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_bdEqual, pvLangHom_realize_term]
    rfl
  | _, .rel .le ts, v, xs => by
    let _ : (PVLang i).Structure ℕ := pvNatStructure i
    let _ : (PVLang j).Structure ℕ := pvNatStructure j
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_rel, Function.comp_apply,
      pvLangHom_realize_term]
    rfl
  | _, .imp φ₁ φ₂, v, xs => by
    let _ : (PVLang i).Structure ℕ := pvNatStructure i
    let _ : (PVLang j).Structure ℕ := pvNatStructure j
    simp only [LHom.onBoundedFormula, BoundedFormula.Realize,
      pvLangHom_realize_boundedFormula hij φ₁, pvLangHom_realize_boundedFormula hij φ₂]
  | _, .all φ, v, xs => by
    let _ : (PVLang i).Structure ℕ := pvNatStructure i
    let _ : (PVLang j).Structure ℕ := pvNatStructure j
    simp only [LHom.onBoundedFormula, BoundedFormula.Realize]
    exact forall_congr' fun a => pvLangHom_realize_boundedFormula hij φ v (Fin.snoc xs a)

/-- Every `PV_1` (`PVLang 0`) function symbol is computable in plain polynomial time (`FP`). -/
theorem pvFunc0_computableInPolyTime {k : ℕ} (f : PVFunc 0 k) :
    ComputableInPolyTime f.fn (encFinVec encNat k) encNat :=
  f.computable.computableInPolyTime (by
    have h := canonicalSigmaPOracle_mem_SigmaP 0
    rwa [SigmaP_zero] at h)

/-- Wrap any plain polynomial-time function `(Fin k → ℕ) → ℕ` as a `PVFunc i k` symbol. -/
def pvFuncOfPlain {i k : ℕ} (f : (Fin k → ℕ) → ℕ)
    (hf : ComputableInPolyTime f (encFinVec encNat k) encNat) : PVFunc i k :=
  ⟨f, hf.computableInPolyTimeWithOracle (canonicalSigmaPOracle i)⟩

/-- Construct a `PVFunc i 0` constant symbol. -/
def pvConst {i : ℕ} (c : ℕ) : PVFunc i 0 :=
  pvFuncOfPlain (fun _ => c) (ComputableInPolyTime.const c)

/-- Construct a unary `PVFunc i 1` from a plain poly-time `ℕ → ℕ` on `encNat`. -/
def pvUnary {i : ℕ} (f : ℕ → ℕ) (hf : ComputableInPolyTime f encNat encNat) : PVFunc i 1 :=
  pvFuncOfPlain (fun v => f (v 0)) (hf.comp (computableInPolyTime_finVec_apply 0 0))

/-- Construct a binary `PVFunc i 2` from a plain poly-time `ℕ × ℕ → ℕ` on `encNat`. -/
def pvBinary {i : ℕ} (f : ℕ → ℕ → ℕ)
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => f p.1 p.2) (encPair encNat encNat) encNat) :
    PVFunc i 2 :=
  pvFuncOfPlain (fun v => f (v 0) (v 1))
    (hf.comp ((computableInPolyTime_finVec_apply 0 0).prod
      (computableInPolyTime_finVec_apply 0 1)))

/-- Construct a ternary `PVFunc i 3` from a plain poly-time `ℕ × ℕ × ℕ → ℕ` on `encNat`. -/
def pvTernary {i : ℕ} (f : ℕ → ℕ → ℕ → ℕ)
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => f p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encNat) : PVFunc i 3 :=
  pvFuncOfPlain (fun v => f (v 0) (v 1) (v 2))
    (hf.comp ((computableInPolyTime_finVec_apply 0 0).prod
      ((computableInPolyTime_finVec_apply 0 1).prod (computableInPolyTime_finVec_apply 0 2))))

/-- Construct a 4-ary `PVFunc i 4` from a plain poly-time function on `encNat`. -/
def pvQuaternary {i : ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hf : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => f p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat) : PVFunc i 4 :=
  pvFuncOfPlain (fun v => f (v 0) (v 1) (v 2) (v 3))
    (hf.comp (((computableInPolyTime_finVec_apply 0 0).prod
      (computableInPolyTime_finVec_apply 0 1)).prod
      ((computableInPolyTime_finVec_apply 0 2).prod (computableInPolyTime_finVec_apply 0 3))))

/-- Every `PVLang i` term is computable in polynomial time with oracle `canonicalSigmaPOracle i`
in the standard model `ℕ`. -/
theorem pvTerm_computable {i n : ℕ} (t : (PVLang i).Term (Fin n)) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun v : Fin n → ℕ => @Term.realize (PVLang i) ℕ (pvNatStructure i) (Fin n) v t)
      (encFinVec encNat n) encNat := by
  induction t with
  | var j =>
    exact (computableInPolyTime_finVec_apply 0 j).computableInPolyTimeWithOracle _
  | func f ts ih =>
    have hargs : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun (v : Fin n → ℕ) (k : Fin _) =>
          @Term.realize (PVLang i) ℕ (pvNatStructure i) (Fin n) v (ts k))
        (encFinVec encNat n) (encFinVec encNat _) :=
      oracle_finVec_mk ih
    exact oracle_comp f.computable hargs

/-- Every quantifier-free `PVLang i` formula is decidable in polynomial time with oracle
`canonicalSigmaPOracle i` in the standard model `ℕ`. -/
theorem pvQF_decidable_polyTime {i n : ℕ} (φ : (PVLang i).BoundedFormula Empty n) (hqf : φ.IsQF) :
    ∃ dec : (Fin n → ℕ) → Bool,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) dec (encFinVec encNat n) encBool ∧
      ∀ v : Fin n → ℕ, dec v = true ↔
        @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) Empty n φ Empty.elim v := by
  induction hqf with
  | falsum =>
    exact ⟨fun _ => false, (ComputableInPolyTime.const false).computableInPolyTimeWithOracle _,
      fun _ => ⟨Bool.noConfusion, False.elim⟩⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      have heq_t : ∀ (t : (PVLang i).Term (Empty ⊕ Fin n)) (v : Fin n → ℕ),
          @Term.realize (PVLang i) ℕ (pvNatStructure i) (Empty ⊕ Fin n) (Sum.elim Empty.elim v) t =
            @Term.realize (PVLang i) ℕ (pvNatStructure i) (Fin n) v
              (t.relabel (Sum.elim Empty.elim id)) := by
        intro t v
        rw [@Term.realize_relabel _ _ (pvNatStructure i)]
        congr 1; funext x; cases x with | inl e => exact e.elim | inr j => rfl
      have h1' := pvTerm_computable (i := i) (n := n) (t₁.relabel (Sum.elim Empty.elim id))
      have h2' := pvTerm_computable (i := i) (n := n) (t₂.relabel (Sum.elim Empty.elim id))
      have hprod := h1'.prod h2'
      have hdec := hprod.map (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat))
      refine ⟨_, hdec, fun v => ?_⟩
      change decide _ = true ↔
        @Term.realize (PVLang i) ℕ (pvNatStructure i) (Empty ⊕ Fin n) (Sum.elim Empty.elim v) t₁ =
          @Term.realize (PVLang i) ℕ (pvNatStructure i) (Empty ⊕ Fin n) (Sum.elim Empty.elim v) t₂
      simp only [heq_t, decide_eq_true_eq]
    | rel r ts =>
      cases r with
      | le =>
        have h0 := pvTerm_computable (i := i) (n := n) ((ts 0).relabel (Sum.elim Empty.elim id))
        have h1 := pvTerm_computable (i := i) (n := n) ((ts 1).relabel (Sum.elim Empty.elim id))
        have hprod := h0.prod h1
        have hdec := hprod.map ComputableInPolyTime.binary_le
        refine ⟨_, hdec, fun v => ?_⟩
        have heq_t : ∀ (t : (PVLang i).Term (Empty ⊕ Fin n)),
            @Term.realize (PVLang i) ℕ (pvNatStructure i) (Empty ⊕ Fin n)
                (Sum.elim Empty.elim v) t =
              @Term.realize (PVLang i) ℕ (pvNatStructure i) (Fin n) v
                (t.relabel (Sum.elim Empty.elim id)) := by
          intro t; rw [@Term.realize_relabel _ _ (pvNatStructure i)]; congr 1; funext x
          cases x with | inl e => exact e.elim | inr j => rfl
        change decide _ = true ↔
          @Term.realize (PVLang i) ℕ (pvNatStructure i) (Empty ⊕ Fin n)
              (Sum.elim Empty.elim v) (ts 0) ≤
            @Term.realize (PVLang i) ℕ (pvNatStructure i) (Empty ⊕ Fin n)
              (Sum.elim Empty.elim v) (ts 1)
        simp only [heq_t, decide_eq_true_eq]
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁, hspec₁⟩ := ih₁
    obtain ⟨d₂, hd₂, hspec₂⟩ := ih₂
    have hprod := hd₁.prod hd₂
    have hdec := hprod.map (ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.fst encBool encBool)).prod
        (ComputableInPolyTime.snd encBool encBool)))
    refine ⟨_, hdec, fun v => ?_⟩
    simp only [BoundedFormula.Realize, ← hspec₁ v, ← hspec₂ v]
    cases d₁ v <;> cases d₂ v <;> simp

/-! ### Standard `PV_1` arithmetic, Boolean, and bit-string coding functions -/

/-- Bijective encoding of bit strings into positive naturals: `w ↦ ofBits (w ++ [true])`. -/
def bitsToCode (w : List Bool) : ℕ := ofBits (w ++ [true])

/-- Inverse decoding from `ℕ` to `List Bool`: drops the sentinel high `true` bit. -/
def codeToBits (n : ℕ) : List Bool := (encNat n).dropLast

theorem bitsToCode_eq_foldr_one (w : List Bool) : bitsToCode w = w.foldr Nat.bit 1 := by
  simp [bitsToCode, ofBits, List.foldr_append]

theorem bitsToCode_bits (w : List Bool) : (bitsToCode w).bits = w ++ [true] := by
  rw [bitsToCode_eq_foldr_one]
  exact Nat.bits_foldr_bit_one w

theorem bitsToCode_ne_zero (w : List Bool) : bitsToCode w ≠ 0 := by
  rw [bitsToCode_eq_foldr_one]
  exact Nat.foldr_bit_one_ne_zero w

theorem bitsToCode_size (w : List Bool) : (bitsToCode w).size = w.length + 1 := by
  rw [← Nat.size_eq_bits_len, bitsToCode_bits, List.length_append]
  rfl

theorem codeToBits_bitsToCode (w : List Bool) : codeToBits (bitsToCode w) = w := by
  simp [codeToBits, encNat_apply, bitsToCode_bits]

private theorem bits_getLast_eq_true {n : ℕ} (hn : n ≠ 0) :
    n.bits.getLast (fun h => hn (Nat.bits_eq_nil_iff.mp h)) = true := by
  induction n using Nat.binaryRec' with
  | zero => exact absurd rfl hn
  | bit b m hm ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hb : b = true := by cases b <;> simp_all
      subst hb
      simp
    · have hne : m.bits ≠ [] := fun h => hm0 (Nat.bits_eq_nil_iff.mp h)
      have hbits : (Nat.bit b m).bits = b :: m.bits := Nat.bits_append_bit m b hm
      simpa only [hbits, List.getLast_cons hne] using ih hm0

theorem bitsToCode_codeToBits_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    bitsToCode (codeToBits n) = n := by
  have hbits_ne : n.bits ≠ [] := fun h => hn (Nat.bits_eq_nil_iff.mp h)
  have hlast : n.bits.getLast hbits_ne = true := bits_getLast_eq_true hn
  have hrecon : codeToBits n ++ [true] = n.bits := by
    simp only [codeToBits, encNat_apply]
    conv_rhs => rw [← List.dropLast_append_getLast hbits_ne, hlast]
  rw [bitsToCode, hrecon]
  exact Nat.foldr_bit_bits n

theorem length_codeToBits_le (n : ℕ) : (codeToBits n).length ≤ n.size := by
  simp only [codeToBits, encNat_apply, List.length_dropLast, Nat.size_eq_bits_len]
  exact Nat.sub_le _ _

/-- `bitsToCode` is computable in polynomial time (`encBits → encNat`). -/
theorem computableInPolyTime_bitsToCode :
    ComputableInPolyTime bitsToCode encBits encNat :=
  ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.bitsAppend .id' (.const [true]))

/-- `codeToBits` is computable in polynomial time (`encNat → encBits`). -/
theorem computableInPolyTime_codeToBits :
    ComputableInPolyTime codeToBits encNat encBits := by
  have hbits : ComputableInPolyTime Nat.bits encNat encBits := ComputableInPolyTime.natBits
  have hlen : ComputableInPolyTime (fun n : ℕ => n.bits.length - 1) encNat encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.length_bits.comp hbits).prod (.const 1))
  have htake := ComputableInPolyTime.bitsTakeWithInput hbits hlen
  convert htake using 1
  funext n
  simp [codeToBits, encNat_apply, List.dropLast_eq_take]

/-- Pairing function in `ℕ` via `bitsToCode (encPair encNat encNat (a, b))`. -/
def pvPairFn (a b : ℕ) : ℕ := bitsToCode (encPair encNat encNat (a, b))

/-- First projection of `pvPairFn`. -/
def pvFstFn (p : ℕ) : ℕ := ((Decoder.pair Decoder.nat Decoder.nat).decode (codeToBits p)).1

/-- Second projection of `pvPairFn`. -/
def pvSndFn (p : ℕ) : ℕ := ((Decoder.pair Decoder.nat Decoder.nat).decode (codeToBits p)).2

theorem pvFstFn_pair (a b : ℕ) : pvFstFn (pvPairFn a b) = a := by
  rw [pvFstFn, pvPairFn, codeToBits_bitsToCode, Decoder.decode_enc]

theorem pvSndFn_pair (a b : ℕ) : pvSndFn (pvPairFn a b) = b := by
  rw [pvSndFn, pvPairFn, codeToBits_bitsToCode, Decoder.decode_enc]

theorem computableInPolyTime_pvPairFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvPairFn p.1 p.2) (encPair encNat encNat) encNat :=
  computableInPolyTime_bitsToCode.comp
    (ComputableInPolyTime.of_eq (encIn := encPair encNat encNat) (encOut := encBits) fun _ => rfl)

theorem computableInPolyTime_pvFstFn :
    ComputableInPolyTime pvFstFn encNat encNat :=
  ((Decoder.pair Decoder.nat Decoder.nat).computableInPolyTime.comp
    computableInPolyTime_codeToBits).fst'

theorem computableInPolyTime_pvSndFn :
    ComputableInPolyTime pvSndFn encNat encNat :=
  ((Decoder.pair Decoder.nat Decoder.nat).computableInPolyTime.comp
    computableInPolyTime_codeToBits).snd'

/-- Framed sequence coding in `ℕ`: `l ↦ bitsToCode (encList encNat l)`. -/
def pvSeqEncode (l : List ℕ) : ℕ := bitsToCode (encList encNat l)

/-- Decoding a natural number as a finite sequence of naturals. -/
def pvSeqDecode (s : ℕ) : List ℕ := (Decoder.list Decoder.nat).decode (codeToBits s)

theorem pvSeqDecode_encode (l : List ℕ) : pvSeqDecode (pvSeqEncode l) = l := by
  simp [pvSeqDecode, pvSeqEncode, codeToBits_bitsToCode, Decoder.decode_enc]

theorem computableInPolyTime_pvSeqEncode :
    ComputableInPolyTime pvSeqEncode (encList encNat) encNat :=
  computableInPolyTime_bitsToCode.comp
    (ComputableInPolyTime.of_eq (encIn := encList encNat) (encOut := encBits) fun _ => rfl)

theorem computableInPolyTime_pvSeqDecode :
    ComputableInPolyTime pvSeqDecode encNat (encList encNat) :=
  (Decoder.list Decoder.nat).computableInPolyTime.comp computableInPolyTime_codeToBits

/-- Boolean indicator (`1` if `s` is a canonical sequence code, `0` otherwise). -/
def pvSeqIsFn (s : ℕ) : ℕ := if s = pvSeqEncode (pvSeqDecode s) then 1 else 0

/-- Sequence length (`Len(s)`). -/
def pvSeqLenFn (s : ℕ) : ℕ := (pvSeqDecode s).length

/-- Sequence indexing (`(s)_j`, returning `0` if out of bounds). -/
def pvSeqGetFn (s j : ℕ) : ℕ := (pvSeqDecode s).getD j 0

/-- Sequence extension (`Ext(s, a)`, appending `a` to the end of sequence `s`). -/
def pvSeqExtFn (s a : ℕ) : ℕ := pvSeqEncode (pvSeqDecode s ++ [a])

/-- Empty sequence code. -/
def pvSeqEmptyFn : ℕ := pvSeqEncode []

/-- Pairwise zipping of two sequences (`PairUp(u, v)`). -/
def pvSeqPairUpFn (u v : ℕ) : ℕ :=
  pvSeqEncode ((pvSeqDecode u).zipWith pvPairFn (pvSeqDecode v))

/-- Concatenation of a sequence of sequences (`Concat(w)`). -/
def pvSeqConcatFn (w : ℕ) : ℕ :=
  pvSeqEncode ((pvSeqDecode w).flatMap pvSeqDecode)

/-- Regrouping a flat sequence `flat` into a sequence of sequences having the same block lengths
as `shape` (`Regroup(flat, shape)`). -/
def pvSeqRegroupFn (flat shape : ℕ) : ℕ :=
  let ls := pvSeqDecode flat
  let sh := pvSeqDecode shape
  pvSeqEncode ((List.range sh.length).map fun j =>
    let off := ((sh.take j).map pvSeqLenFn).sum
    let len := pvSeqLenFn (sh.getD j 0)
    pvSeqEncode ((ls.drop off).take len))

/-- Applying a function `g : ℕ → ℕ` elementwise to a sequence (`Apply_g(s)`). -/
def pvSeqApplyFn (g : ℕ → ℕ) (s : ℕ) : ℕ :=
  pvSeqEncode ((pvSeqDecode s).map g)

/-- Composing a partial table `(ys, idxs)` into a sequence of length `min len cap.size`
(`Compose(ys, idxs, len, cap)`), filling missing indices with `0`. -/
def pvSeqComposeFn (ys idxs len cap : ℕ) : ℕ :=
  let pairs := (pvSeqDecode idxs).zip (pvSeqDecode ys)
  let l := min len cap.size
  pvSeqEncode ((List.range l).map fun j =>
    match pairs.find? (fun p => decide (p.1 = j)) with
    | some p => p.2
    | none => 0)

/-! ### Exact algebraic specifications for sequence coding -/

theorem pvSeqIsFn_encode (l : List ℕ) : pvSeqIsFn (pvSeqEncode l) = 1 := by
  simp [pvSeqIsFn, pvSeqDecode_encode]

theorem pvSeqEncode_of_is {s : ℕ} (h : pvSeqIsFn s = 1) : pvSeqEncode (pvSeqDecode s) = s := by
  unfold pvSeqIsFn at h
  split_ifs at h with heq
  exact heq.symm

theorem pvSeqLenFn_encode (l : List ℕ) : pvSeqLenFn (pvSeqEncode l) = l.length := by
  simp [pvSeqLenFn, pvSeqDecode_encode]

theorem pvSeqGetFn_encode (l : List ℕ) (j : ℕ) : pvSeqGetFn (pvSeqEncode l) j = l.getD j 0 := by
  simp [pvSeqGetFn, pvSeqDecode_encode]

theorem pvSeqLenFn_eq (s : ℕ) : pvSeqLenFn s = (pvSeqDecode s).length := by rfl

theorem pvSeqGetFn_eq (s j : ℕ) : pvSeqGetFn s j = (pvSeqDecode s).getD j 0 := by rfl

theorem pvSeqDecode_empty : pvSeqDecode pvSeqEmptyFn = [] := by
  simp [pvSeqEmptyFn, pvSeqDecode_encode]

theorem pvSeqIsFn_empty : pvSeqIsFn pvSeqEmptyFn = 1 := pvSeqIsFn_encode []

theorem pvSeqLenFn_empty : pvSeqLenFn pvSeqEmptyFn = 0 := pvSeqLenFn_encode []

theorem pvSeqDecode_ext (s a : ℕ) : pvSeqDecode (pvSeqExtFn s a) = pvSeqDecode s ++ [a] := by
  simp [pvSeqExtFn, pvSeqDecode_encode]

theorem pvSeqIsFn_ext (s a : ℕ) : pvSeqIsFn (pvSeqExtFn s a) = 1 := pvSeqIsFn_encode _

theorem pvSeqLenFn_ext (s a : ℕ) : pvSeqLenFn (pvSeqExtFn s a) = pvSeqLenFn s + 1 := by
  simp [pvSeqLenFn, pvSeqExtFn, pvSeqDecode_encode]

theorem pvSeqGetFn_ext_lt (s a : ℕ) {j : ℕ} (hj : j < pvSeqLenFn s) :
    pvSeqGetFn (pvSeqExtFn s a) j = pvSeqGetFn s j := by
  simp only [pvSeqGetFn, pvSeqExtFn, pvSeqDecode_encode, pvSeqLenFn] at hj ⊢
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
    List.getElem_append_left hj]

theorem pvSeqGetFn_ext_eq (s a : ℕ) :
    pvSeqGetFn (pvSeqExtFn s a) (pvSeqLenFn s) = a := by
  simp only [pvSeqGetFn, pvSeqExtFn, pvSeqDecode_encode, pvSeqLenFn]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
  simp

theorem pvSeqIsFn_pairUp (u v : ℕ) : pvSeqIsFn (pvSeqPairUpFn u v) = 1 := pvSeqIsFn_encode _

theorem pvSeqLenFn_pairUp (u v : ℕ) :
    pvSeqLenFn (pvSeqPairUpFn u v) = min (pvSeqLenFn u) (pvSeqLenFn v) := by
  simp [pvSeqLenFn, pvSeqPairUpFn, pvSeqDecode_encode]

theorem pvSeqGetFn_pairUp {u v j : ℕ} (hu : j < pvSeqLenFn u) (hv : j < pvSeqLenFn v) :
    pvSeqGetFn (pvSeqPairUpFn u v) j = pvPairFn (pvSeqGetFn u j) (pvSeqGetFn v j) := by
  simp only [pvSeqGetFn, pvSeqPairUpFn, pvSeqDecode_encode, pvSeqLenFn] at hu hv ⊢
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]

theorem pvSeqIsFn_concat (w : ℕ) : pvSeqIsFn (pvSeqConcatFn w) = 1 := pvSeqIsFn_encode _

theorem pvSeqLenFn_concat (w : ℕ) :
    pvSeqLenFn (pvSeqConcatFn w) = ((pvSeqDecode w).map pvSeqLenFn).sum := by
  simp only [pvSeqLenFn, pvSeqConcatFn, pvSeqDecode_encode, List.length_flatMap]
  rfl

theorem pvSeqGetFn_concat {w j k : ℕ} (hj : j < pvSeqLenFn w)
    (hk : k < pvSeqLenFn (pvSeqGetFn w j)) :
    pvSeqGetFn (pvSeqConcatFn w) ((((pvSeqDecode w).take j).map pvSeqLenFn).sum + k) =
      pvSeqGetFn (pvSeqGetFn w j) k := by
  simp only [pvSeqLenFn, pvSeqGetFn] at hj hk ⊢
  set ls := pvSeqDecode w
  have hsplit : ls = ls.take j ++ ls[j] :: ls.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j ls]
    congr 1; exact List.drop_eq_getElem_cons hj
  have hget : ls.getD j 0 = ls[j] := List.getD_eq_getElem _ _ hj
  rw [hget] at hk ⊢
  have hpref : ((ls.take j).flatMap pvSeqDecode).length =
      ((ls.take j).map pvSeqLenFn).sum := by
    simp only [List.length_flatMap]
    rfl
  simp only [pvSeqConcatFn, pvSeqDecode_encode]
  have hfm : ls.flatMap pvSeqDecode =
      (ls.take j).flatMap pvSeqDecode ++ pvSeqDecode ls[j] ++
        (ls.drop (j + 1)).flatMap pvSeqDecode := by
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [hfm]
  have hlt_tot : ((ls.take j).map pvSeqLenFn).sum + k <
      ((ls.take j).flatMap pvSeqDecode ++ pvSeqDecode ls[j] ++
        (ls.drop (j + 1)).flatMap pvSeqDecode).length := by
    simp only [List.length_append, hpref]; omega
  rw [List.getD_eq_getElem _ _ hlt_tot, List.getD_eq_getElem _ _ hk,
    List.getElem_append_left (by simp only [List.length_append, hpref]; omega),
    List.getElem_append_right (by omega)]
  simp [hpref]

theorem pvSeqIsFn_regroup (flat shape : ℕ) : pvSeqIsFn (pvSeqRegroupFn flat shape) = 1 :=
  pvSeqIsFn_encode _

theorem pvSeqGetFn_regroup_block {flat shape j : ℕ} (hj : j < pvSeqLenFn shape) :
    pvSeqGetFn (pvSeqRegroupFn flat shape) j =
      pvSeqEncode (((pvSeqDecode flat).drop
        (((pvSeqDecode shape).take j).map pvSeqLenFn).sum).take
          (pvSeqLenFn (pvSeqGetFn shape j))) := by
  simp only [pvSeqGetFn, pvSeqRegroupFn, pvSeqDecode_encode, pvSeqLenFn] at hj ⊢
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

theorem pvSeqLenFn_regroup (flat shape : ℕ) :
    pvSeqLenFn (pvSeqRegroupFn flat shape) = pvSeqLenFn shape := by
  simp [pvSeqLenFn, pvSeqRegroupFn, pvSeqDecode_encode]

theorem pvSeqGetFn_regroup {flat shape j k : ℕ} (hj : j < pvSeqLenFn shape)
    (hk : k < pvSeqLenFn (pvSeqGetFn shape j))
    (hflat : (((pvSeqDecode shape).take j).map pvSeqLenFn).sum + k < pvSeqLenFn flat) :
    pvSeqGetFn (pvSeqGetFn (pvSeqRegroupFn flat shape) j) k =
      pvSeqGetFn flat ((((pvSeqDecode shape).take j).map pvSeqLenFn).sum + k) := by
  simp only [pvSeqLenFn, pvSeqGetFn] at hj hk hflat ⊢
  simp only [pvSeqRegroupFn, pvSeqDecode_encode]
  have hinner : ((List.range (pvSeqDecode shape).length).map fun m =>
      let off := (((pvSeqDecode shape).take m).map pvSeqLenFn).sum
      let len := pvSeqLenFn ((pvSeqDecode shape).getD m 0)
      pvSeqEncode (((pvSeqDecode flat).drop off).take len)).getD j 0 =
      pvSeqEncode (((pvSeqDecode flat).drop
        (((pvSeqDecode shape).take j).map pvSeqLenFn).sum).take
        (pvSeqLenFn ((pvSeqDecode shape).getD j 0))) := by
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
  rw [hinner, pvSeqDecode_encode]
  set off := (((pvSeqDecode shape).take j).map pvSeqLenFn).sum
  set len := pvSeqLenFn ((pvSeqDecode shape).getD j 0)
  have hk_len : k < len := hk
  have htake_len : (((pvSeqDecode flat).drop off).take len).length =
      min len ((pvSeqDecode flat).length - off) := by
    simp [List.length_take, List.length_drop]
  have hk_lt : k < (((pvSeqDecode flat).drop off).take len).length := by
    rw [htake_len]; omega
  rw [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hflat,
    List.getElem_take, List.getElem_drop]

theorem pvSeqIsFn_apply (g : ℕ → ℕ) (s : ℕ) : pvSeqIsFn (pvSeqApplyFn g s) = 1 :=
  pvSeqIsFn_encode _

theorem pvSeqLenFn_apply (g : ℕ → ℕ) (s : ℕ) :
    pvSeqLenFn (pvSeqApplyFn g s) = pvSeqLenFn s := by
  simp [pvSeqLenFn, pvSeqApplyFn, pvSeqDecode_encode]

theorem pvSeqGetFn_apply (g : ℕ → ℕ) {s j : ℕ} (hj : j < pvSeqLenFn s) :
    pvSeqGetFn (pvSeqApplyFn g s) j = g (pvSeqGetFn s j) := by
  simp only [pvSeqLenFn, pvSeqGetFn] at hj ⊢
  simp only [pvSeqApplyFn, pvSeqDecode_encode]
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getD_eq_getElem _ _ hj]

theorem pvSeqIsFn_compose (ys idxs len cap : ℕ) :
    pvSeqIsFn (pvSeqComposeFn ys idxs len cap) = 1 := pvSeqIsFn_encode _

theorem pvSeqLenFn_compose (ys idxs len cap : ℕ) :
    pvSeqLenFn (pvSeqComposeFn ys idxs len cap) = min len cap.size := by
  simp [pvSeqLenFn, pvSeqComposeFn, pvSeqDecode_encode]

theorem pvSeqGetFn_compose_of_mem {ys idxs len cap j : ℕ}
    (hlen : pvSeqLenFn ys = pvSeqLenFn idxs) (hj : j < min len cap.size)
    (hex : ∃ r < pvSeqLenFn idxs, pvSeqGetFn idxs r = j) :
    ∃ r < pvSeqLenFn idxs, pvSeqGetFn idxs r = j ∧
      pvSeqGetFn (pvSeqComposeFn ys idxs len cap) j = pvSeqGetFn ys r := by
  simp only [pvSeqLenFn, pvSeqGetFn] at hlen hex ⊢
  set pairs := (pvSeqDecode idxs).zip (pvSeqDecode ys)
  have hplen : pairs.length = (pvSeqDecode idxs).length := by simp [pairs, hlen]
  have hsome : ∃ p ∈ pairs, decide (p.1 = j) = true := by
    obtain ⟨r, hr, hrj⟩ := hex
    have hrm : r < pairs.length := by omega
    refine ⟨pairs[r], List.getElem_mem hrm, ?_⟩
    simp only [pairs, List.getElem_zip, decide_eq_true_eq]
    rwa [List.getD_eq_getElem _ _ hr] at hrj
  obtain ⟨p, hp_find⟩ : ∃ p, pairs.find? (fun q => decide (q.1 = j)) = some p := by
    cases h : pairs.find? (fun q => decide (q.1 = j)) with
    | none =>
      obtain ⟨q, hqm, hqt⟩ := hsome
      exact absurd hqt (List.find?_eq_none.mp h q hqm)
    | some p => exact ⟨p, rfl⟩
  have hp_mem : p ∈ pairs := List.mem_of_find?_eq_some hp_find
  have hp_dec : decide (p.1 = j) = true :=
    List.find?_some (p := fun q : ℕ × ℕ => decide (q.1 = j)) hp_find
  have hp_eq : p.1 = j := of_decide_eq_true hp_dec
  obtain ⟨r, hr_p, rfl⟩ := List.getElem_of_mem hp_mem
  have hr : r < (pvSeqDecode idxs).length := by omega
  refine ⟨r, hr, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hr]
    simpa [pairs] using hp_eq
  · simp only [pvSeqComposeFn, pvSeqDecode_encode]
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    change (match pairs.find? (fun q => decide (q.1 = j)) with | some q => q.2 | none => 0) = _
    rw [hp_find, List.getD_eq_getElem _ _ (by omega)]
    simp [pairs]

/-! ### Polynomial-time certificates for arithmetic, Boolean, and sequence operations -/

theorem computableInPolyTime_pvSeqLenFn_unary :
    ComputableInPolyTime pvSeqLenFn encNat encUnary :=
  (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_pvSeqDecode

theorem computableInPolyTime_pvSeqLenFn :
    ComputableInPolyTime pvSeqLenFn encNat encNat :=
  ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_pvSeqLenFn_unary

theorem computableInPolyTime_pvSeqIsFn :
    ComputableInPolyTime pvSeqIsFn encNat encNat := by
  have heq := ComputableInPolyTime.decide_eq' ComputableInPolyTime.id'
    (computableInPolyTime_pvSeqEncode.comp computableInPolyTime_pvSeqDecode)
  exact (ComputableInPolyTime.ite' heq (ComputableInPolyTime.const (encOut := encNat) 1)
    (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun s => by
    congr 1
    rw [pvSeqIsFn]
    simp only [Function.comp_apply, decide_eq_true_eq]

theorem computableInPolyTime_pvSeqGetFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqGetFn p.1 p.2) (encPair encNat encNat) encNat :=
  ComputableInPolyTime.listGetD_binary 0
    (computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.fst encNat encNat))
    (ComputableInPolyTime.snd encNat encNat)

theorem computableInPolyTime_pvSeqExtFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqExtFn p.1 p.2) (encPair encNat encNat) encNat := by
  have hs := computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.fst encNat encNat)
  have ha := (ComputableInPolyTime.cons encNat).comp
    ((ComputableInPolyTime.snd encNat encNat).prod (.const []))
  exact computableInPolyTime_pvSeqEncode.comp
    ((ComputableInPolyTime.listAppend encNat).comp (hs.prod ha))

theorem computableInPolyTime_pvSeqPairUpFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqPairUpFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hu := computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.fst encNat encNat)
  have hv := computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.snd encNat encNat)
  have hzip := (ComputableInPolyTime.zip encNat encNat).comp (hu.prod hv)
  have hmap := (ComputableInPolyTime.map computableInPolyTime_pvPairFn).comp hzip
  have hzw : ∀ l₁ l₂ : List ℕ,
      l₁.zipWith pvPairFn l₂ = (l₁.zip l₂).map (fun q => pvPairFn q.1 q.2) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂; simp
    | cons a as ih => intro l₂; cases l₂ <;> simp [ih]
  convert computableInPolyTime_pvSeqEncode.comp hmap using 1
  funext p
  simp only [pvSeqPairUpFn, Function.comp_apply]
  congr 1
  exact hzw _ _

theorem computableInPolyTime_pvSeqConcatFn :
    ComputableInPolyTime pvSeqConcatFn encNat encNat := by
  have hdec := computableInPolyTime_pvSeqDecode
  have hmap := (ComputableInPolyTime.map computableInPolyTime_pvSeqDecode).comp hdec
  have hflat := (ComputableInPolyTime.flatten encNat).comp hmap
  convert computableInPolyTime_pvSeqEncode.comp hflat using 1
  funext w
  simp [pvSeqConcatFn, List.flatten_eq_flatMap, List.flatMap_map]

theorem computableInPolyTime_pvSeqRegroupFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqRegroupFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hflat := computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.fst encNat encNat)
  have hsh := computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.snd encNat encNat)
  have hlen := (ComputableInPolyTime.length_list encNat).comp hsh
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (List.range (pvSeqDecode p.2).length).map fun j =>
          let off := (((pvSeqDecode p.2).take j).map pvSeqLenFn).sum
          let len := pvSeqLenFn ((pvSeqDecode p.2).getD j 0)
          pvSeqEncode (((pvSeqDecode p.1).drop off).take len))
      (encPair encNat encNat) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
    have hp := ComputableInPolyTime.fst (encPair encNat encNat) encUnary
    have hj := ComputableInPolyTime.snd (encPair encNat encNat) encUnary
    have htakeSh := ComputableInPolyTime.listTakeWithInput (hsh.comp hp) hj
    have hoff : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (((pvSeqDecode q.1.2).take q.2).map pvSeqLenFn).sum)
        (encPair (encPair encNat encNat) encUnary) encUnary := by
      have h1 := (ComputableInPolyTime.length_list encNat).comp
        ((ComputableInPolyTime.flatten encNat).comp
          ((ComputableInPolyTime.map computableInPolyTime_pvSeqDecode).comp htakeSh))
      convert h1 using 1
      funext q
      simp only [Function.comp_apply, List.length_flatten, List.map_map, Function.comp_def]
      rfl
    have hblen := computableInPolyTime_pvSeqLenFn_unary.comp
      (ComputableInPolyTime.listGetDWithInput (hsh.comp hp) hj 0)
    have hdrop := ComputableInPolyTime.listDropWithInput (hflat.comp hp) hoff
    have hslice := ComputableInPolyTime.listTakeWithInput hdrop hblen
    exact computableInPolyTime_pvSeqEncode.comp hslice
  exact computableInPolyTime_pvSeqEncode.comp hmap

theorem computableInPolyTime_pvSeqComposeFn :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => pvSeqComposeFn p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat := by
  let enc2 := encPair encNat encNat
  let enc4 := encPair enc2 enc2
  have hys := computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.fst enc2 enc2).fst'
  have hidxs := computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.fst enc2 enc2).snd'
  have hlenArg : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) enc4 encNat :=
    (ComputableInPolyTime.snd enc2 enc2).fst'
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) enc4 encNat :=
    (ComputableInPolyTime.snd enc2 enc2).snd'
  have hpairs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (pvSeqDecode p.1.2).zip (pvSeqDecode p.1.1))
      enc4 (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp (hidxs.prod hys)
  have hl : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => min p.2.1 p.2.2.size)
      enc4 encUnary := by
    have h := ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.binary_size.comp hcap) hlenArg
    convert h using 1
    funext p; exact Nat.min_comm _ _
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (List.range (min p.2.1 p.2.2.size)).map fun j =>
          match ((pvSeqDecode p.1.2).zip (pvSeqDecode p.1.1)).find?
              (fun q => decide (q.1 = j)) with
          | some q => q.2
          | none => 0)
      enc4 (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hl) ?_
    have hp := ComputableInPolyTime.fst enc4 encUnary
    have hj := ComputableInPolyTime.snd enc4 encUnary
    have hjb := ComputableInPolyTime.unary_to_binary.comp hj
    have hfind : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
          ((pvSeqDecode r.1.1.2).zip (pvSeqDecode r.1.1.1)).find? (fun q => decide (q.1 = r.2)))
        (encPair enc4 encUnary) (encOption (encPair encNat encNat)) := by
      refine ComputableInPolyTime.findWithInput (hpairs.comp hp) ?_
      have hr := ComputableInPolyTime.fst (encPair enc4 encUnary) (encPair encNat encNat)
      have hq := ComputableInPolyTime.snd (encPair enc4 encUnary) (encPair encNat encNat)
      exact ComputableInPolyTime.decide_eq' hq.fst' (hjb.comp hr)
    have hget := ComputableInPolyTime.optionGetDWithInput hfind (.const (0, 0))
    have hsnd := hget.snd'
    convert hsnd using 1
    funext r
    cases ((pvSeqDecode r.1.1.2).zip (pvSeqDecode r.1.1.1)).find?
      (fun q => decide (q.1 = r.2)) <;> rfl
  exact computableInPolyTime_pvSeqEncode.comp hmap

/-! ### Ready-to-use `PV_1` function symbols -/

/-- `0` as a `PVLang i` constant symbol. -/
def pvZero (i : ℕ) : PVFunc i 0 := pvConst 0

/-- `1` as a `PVLang i` constant symbol. -/
def pvOne (i : ℕ) : PVFunc i 0 := pvConst 1

/-- Successor `x ↦ x + 1`. -/
def pvSucc (i : ℕ) : PVFunc i 1 :=
  pvUnary (fun x => x + 1)
    (ComputableInPolyTime.binary_add.comp (.prod .id' (.const 1)))

/-- Halving `x ↦ x / 2`. -/
def pvHalf (i : ℕ) : PVFunc i 1 :=
  pvUnary (fun x => x / 2)
    (ComputableInPolyTime.binary_div.comp (.prod .id' (.const 2)))

/-- Bit-length `|x| = Nat.size x` in binary. -/
def pvBitLen (i : ℕ) : PVFunc i 1 :=
  pvUnary Nat.size
    (ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.binary_size)

/-- Addition `x + y`. -/
def pvAdd (i : ℕ) : PVFunc i 2 := pvBinary (· + ·) ComputableInPolyTime.binary_add

/-- Truncated subtraction `x - y`. -/
def pvSub (i : ℕ) : PVFunc i 2 := pvBinary (· - ·) ComputableInPolyTime.binary_sub

/-- Multiplication `x * y`. -/
def pvMul (i : ℕ) : PVFunc i 2 := pvBinary (· * ·) ComputableInPolyTime.binary_mul

/-- Division `x / y`. -/
def pvDiv (i : ℕ) : PVFunc i 2 := pvBinary (· / ·) ComputableInPolyTime.binary_div

/-- Remainder `x % y`. -/
def pvMod (i : ℕ) : PVFunc i 2 := pvBinary (· % ·) ComputableInPolyTime.binary_mod

/-- Smash function `x # y = 2 ^ (|x| * |y|)`. -/
def pvSmash (i : ℕ) : PVFunc i 2 :=
  pvBinary (fun x y => 2 ^ (x.size * y.size))
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.fst encNat encNat)).prod
          (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.snd encNat encNat)))))

/-- Boolean equality indicator `if x = y then 1 else 0`. -/
def pvEqBool (i : ℕ) : PVFunc i 2 :=
  pvBinary (fun x y => if x = y then 1 else 0)
    ((ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst encNat encNat)
        (ComputableInPolyTime.snd encNat encNat))
      (ComputableInPolyTime.const (encOut := encNat) 1)
      (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq
      fun p => by by_cases h : p.1 = p.2 <;> simp [h])

/-- Boolean order indicator `if x ≤ y then 1 else 0`. -/
def pvLeBool (i : ℕ) : PVFunc i 2 :=
  pvBinary (fun x y => if x ≤ y then 1 else 0)
    ((ComputableInPolyTime.ite' ComputableInPolyTime.binary_le
      (ComputableInPolyTime.const (encOut := encNat) 1)
      (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq
      fun p => by by_cases h : p.1 ≤ p.2 <;> simp [h])

/-- Boolean negation indicator `if x = 1 then 0 else 1`. -/
def pvNotBool (i : ℕ) : PVFunc i 1 :=
  pvUnary (fun x => if x = 1 then 0 else 1)
    ((ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' .id' (ComputableInPolyTime.const (encOut := encNat) 1))
      (ComputableInPolyTime.const (encOut := encNat) 0)
      (ComputableInPolyTime.const (encOut := encNat) 1)).of_enc_eq
      fun x => by by_cases h : x = 1 <;> simp [h])

/-- Boolean implication indicator `if x = 1 → y = 1 then 1 else 0`. -/
def pvImpBool (i : ℕ) : PVFunc i 2 :=
  pvBinary (fun x y => if x = 1 → y = 1 then 1 else 0)
    (by
      have h1 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst encNat encNat)
        (ComputableInPolyTime.const (encOut := encNat) 1)
      have h2 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.const (encOut := encNat) 1)
      have hcond := ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.bool_not.comp h1).prod h2)
      exact (ComputableInPolyTime.ite' hcond
        (ComputableInPolyTime.const (encOut := encNat) 1)
        (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun p => by
        by_cases hp1 : p.1 = 1 <;> by_cases hp2 : p.2 = 1 <;> simp [hp1, hp2])

/-- Case-split symbol `IfThenElse(c, a, b) = if c = 1 then a else b`. -/
def pvIfThenElse (i : ℕ) : PVFunc i 3 :=
  pvTernary (fun c a b => if c = 1 then a else b)
    (by
      have hc := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.fst encNat (encPair encNat encNat))
        (ComputableInPolyTime.const (encOut := encNat) 1)
      have ha := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).fst'
      have hb := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).snd'
      exact (ComputableInPolyTime.ite' hc ha hb).of_enc_eq fun p => by
        by_cases h : p.1 = 1 <;> simp [h])

/-- Pairing symbol `pvPair`. -/
def pvPair (i : ℕ) : PVFunc i 2 := pvBinary pvPairFn computableInPolyTime_pvPairFn

/-- First projection symbol `pvFst`. -/
def pvFst (i : ℕ) : PVFunc i 1 := pvUnary pvFstFn computableInPolyTime_pvFstFn

/-- Second projection symbol `pvSnd`. -/
def pvSnd (i : ℕ) : PVFunc i 1 := pvUnary pvSndFn computableInPolyTime_pvSndFn

/-- Sequence predicate indicator `Seq`. -/
def pvSeqIs (i : ℕ) : PVFunc i 1 := pvUnary pvSeqIsFn computableInPolyTime_pvSeqIsFn

/-- Sequence length symbol `Len`. -/
def pvSeqLen (i : ℕ) : PVFunc i 1 := pvUnary pvSeqLenFn computableInPolyTime_pvSeqLenFn

/-- Sequence indexing symbol `(-)_j`. -/
def pvSeqGet (i : ℕ) : PVFunc i 2 := pvBinary pvSeqGetFn computableInPolyTime_pvSeqGetFn

/-- Sequence extension symbol `Ext`. -/
def pvSeqExt (i : ℕ) : PVFunc i 2 := pvBinary pvSeqExtFn computableInPolyTime_pvSeqExtFn

/-- Empty sequence constant symbol. -/
def pvSeqEmpty (i : ℕ) : PVFunc i 0 := pvConst pvSeqEmptyFn

/-- Sequence pairing symbol `PairUp`. -/
def pvSeqPairUp (i : ℕ) : PVFunc i 2 := pvBinary pvSeqPairUpFn computableInPolyTime_pvSeqPairUpFn

/-- Sequence concatenation symbol `Concat`. -/
def pvSeqConcat (i : ℕ) : PVFunc i 1 := pvUnary pvSeqConcatFn computableInPolyTime_pvSeqConcatFn

/-- Sequence regrouping symbol `Regroup`. -/
def pvSeqRegroup (i : ℕ) : PVFunc i 2 :=
  pvBinary pvSeqRegroupFn computableInPolyTime_pvSeqRegroupFn

/-- Sequence table composition symbol `Compose(ys, idxs, len, cap)`. -/
def pvSeqCompose (i : ℕ) : PVFunc i 4 :=
  pvQuaternary pvSeqComposeFn computableInPolyTime_pvSeqComposeFn

private theorem computableInPolyTime_unary_pow (d : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ d) encUnary encUnary := by
  induction d with
  | zero => exact ComputableInPolyTime.const 1
  | succ d ih =>
    exact (ComputableInPolyTime.unary_mul.comp (ih.prod .id')).of_enc_eq fun n => by
      rw [pow_succ]; rfl

private def pvSeqApplyCap (c₁ d₁ c₂ d₂ : ℕ) (v : Fin 1 → ℕ) : ℕ :=
  c₂ * (c₁ * ((encFinVec encNat 1 v).length + 1) ^ d₁ + 3) ^ d₂

private theorem computableInPolyTime_pvSeqApplyCap (c₁ d₁ c₂ d₂ : ℕ) :
    ComputableInPolyTime (pvSeqApplyCap c₁ d₁ c₂ d₂) (encFinVec encNat 1) encUnary := by
  have hvlen : ComputableInPolyTime (fun v : Fin 1 → ℕ => (encFinVec encNat 1 v).length)
      (encFinVec encNat 1) encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (encIn := encFinVec encNat 1) (encOut := encBits) fun _ => rfl)
  have h1 : ComputableInPolyTime (fun v : Fin 1 → ℕ => (encFinVec encNat 1 v).length + 1)
      (encFinVec encNat 1) encUnary :=
    (ComputableInPolyTime.unary_add.comp (hvlen.prod (ComputableInPolyTime.const 1))).of_enc_eq
      fun _ => congrArg encUnary rfl
  have h2 : ComputableInPolyTime (fun v : Fin 1 → ℕ => ((encFinVec encNat 1 v).length + 1) ^ d₁)
      (encFinVec encNat 1) encUnary :=
    ((computableInPolyTime_unary_pow d₁).comp h1).of_enc_eq fun _ => congrArg encUnary rfl
  have h3 : ComputableInPolyTime
      (fun v : Fin 1 → ℕ => c₁ * ((encFinVec encNat 1 v).length + 1) ^ d₁)
      (encFinVec encNat 1) encUnary :=
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const c₁).prod h2)).of_enc_eq
      fun _ => congrArg encUnary rfl
  have h4 : ComputableInPolyTime
      (fun v : Fin 1 → ℕ => c₁ * ((encFinVec encNat 1 v).length + 1) ^ d₁ + 3)
      (encFinVec encNat 1) encUnary :=
    (ComputableInPolyTime.unary_add.comp (h3.prod (ComputableInPolyTime.const 3))).of_enc_eq
      fun _ => congrArg encUnary rfl
  have h5 : ComputableInPolyTime
      (fun v : Fin 1 → ℕ => (c₁ * ((encFinVec encNat 1 v).length + 1) ^ d₁ + 3) ^ d₂)
      (encFinVec encNat 1) encUnary :=
    ((computableInPolyTime_unary_pow d₂).comp h4).of_enc_eq fun _ => congrArg encUnary rfl
  exact (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const c₂).prod h5)).of_enc_eq
    fun _ => congrArg encUnary rfl

private theorem polyBounded_pvSeqApplyCap (c₁ d₁ c₂ d₂ : ℕ) :
    PolyBounded (fun v : Fin 1 → ℕ => (encFinVec encNat 1 v).length)
      (pvSeqApplyCap c₁ d₁ c₂ d₂) :=
  (PolyBounded.const c₂).mul
    ((((PolyBounded.const c₁).mul ((PolyBounded.self.add (.const 1)).pow d₁)).add
      (.const 3)).pow d₂)

private theorem computableInPolyTime_pvSeqApplyPost (c₁ d₁ c₂ d₂ : ℕ) :
    ComputableInPolyTime
      (fun q : ((Fin 1 → ℕ) × ℕ) × ℕ => ofBits (q.2.bits.take (pvSeqApplyCap c₁ d₁ c₂ d₂ q.1.1)))
      (encPair (encPair (encFinVec encNat 1) encUnary) encNat) encNat := by
  let encP := encPair (encFinVec encNat 1) encUnary
  have hbits := ComputableInPolyTime.natBits.comp (ComputableInPolyTime.snd encP encNat)
  have hcap := (computableInPolyTime_pvSeqApplyCap c₁ d₁ c₂ d₂).comp
    ((ComputableInPolyTime.fst encP encNat).fst')
  exact (ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.bitsTakeWithInput hbits hcap)).of_enc_eq fun _ => congrArg encNat rfl

private theorem pvSeqApply_fun_eq {i : ℕ} (g : PVFunc i 1) {c₁ d₁ c₂ d₂ : ℕ}
    (hc₁ : ∀ v : Fin 1 → ℕ, (encList encNat (pvSeqDecode (v 0))).length ≤
      c₁ * ((encFinVec encNat 1 v).length + 1) ^ d₁)
    (hc₂ : ∀ w : Fin 1 → ℕ, (encNat (g.fn w)).length ≤
      c₂ * ((encFinVec encNat 1 w).length + 1) ^ d₂) :
    (fun v : Fin 1 → ℕ => pvSeqApplyFn (fun a => g.fn ![a]) (v 0)) =
      (fun v : Fin 1 → ℕ => pvSeqEncode ((List.range (pvSeqDecode (v 0)).length).map
        (fun j => ofBits ((g.fn ![(pvSeqDecode (v 0)).getD j 0]).bits.take
          (pvSeqApplyCap c₁ d₁ c₂ d₂ v))))) := by
  have hmem_len : ∀ (l : List ℕ) (a : ℕ), a ∈ l →
      (encList encNat [a]).length ≤ (encList encNat l).length := by
    intro l a ha
    induction l with
    | nil => cases ha
    | cons b bs ih =>
      rcases List.mem_cons.mp ha with rfl | hmem
      · simp only [encList_cons, encList_nil, List.append_nil, List.length_append]
        omega
      · have hsub := ih hmem
        simp only [encList_cons, List.length_append] at hsub ⊢
        omega
  funext v
  simp only [pvSeqApplyFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_map] at hj
  simp only [List.getElem_map, List.getElem_range]
  have hget : (pvSeqDecode (v 0)).getD j 0 = (pvSeqDecode (v 0))[j] :=
    List.getD_eq_getElem _ _ hj
  rw [hget]
  set a := (pvSeqDecode (v 0))[j]
  have ha_len : (encFinVec encNat 1 ![a]).length ≤
      (encList encNat (pvSeqDecode (v 0))).length := by
    rw [encFinVec_apply]
    have hof : List.ofFn ![a] = [a] := by simp
    rw [hof]
    exact hmem_len _ a (List.getElem_mem hj)
  have hr_len : (g.fn ![a]).bits.length ≤ pvSeqApplyCap c₁ d₁ c₂ d₂ v := by
    have h1 : (g.fn ![a]).bits.length ≤ c₂ * ((encFinVec encNat 1 ![a]).length + 1) ^ d₂ :=
      hc₂ ![a]
    have h2 := hc₁ v
    have hbase : (encFinVec encNat 1 ![a]).length + 1 ≤
        c₁ * ((encFinVec encNat 1 v).length + 1) ^ d₁ + 3 := by omega
    exact h1.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hbase d₂))
  rw [List.take_of_length_le hr_len]
  exact (Nat.foldr_bit_bits (g.fn ![a])).symm

private theorem pvSeqApply_hstep {i : ℕ} (g : PVFunc i 1) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : (Fin 1 → ℕ) × ℕ => g.fn ![(pvSeqDecode (p.1 0)).getD p.2 0])
      (encPair (encFinVec encNat 1) encUnary) encNat := by
  have hs : ComputableInPolyTime (fun v : Fin 1 → ℕ => pvSeqDecode (v 0))
      (encFinVec encNat 1) (encList encNat) :=
    computableInPolyTime_pvSeqDecode.comp (computableInPolyTime_finVec_apply 0 0)
  have hel0 : ComputableInPolyTime
      (fun p : (Fin 1 → ℕ) × ℕ => (fun _ : Fin 1 => (pvSeqDecode (p.1 0)).getD p.2 0))
      (encPair (encFinVec encNat 1) encUnary) (encFinVec encNat 1) := by
    refine computableInPolyTime_finVec_mk (k := 1) fun _ => ?_
    exact ComputableInPolyTime.listGetDWithInput
      (hs.comp (ComputableInPolyTime.fst (encFinVec encNat 1) encUnary))
      (ComputableInPolyTime.snd (encFinVec encNat 1) encUnary) 0
  have hvec : (fun p : (Fin 1 → ℕ) × ℕ => (fun _ : Fin 1 => (pvSeqDecode (p.1 0)).getD p.2 0)) =
      (fun p : (Fin 1 → ℕ) × ℕ => ![(pvSeqDecode (p.1 0)).getD p.2 0]) := by
    funext p j; fin_cases j; rfl
  rw [hvec] at hel0
  exact g.computable.preprocess hel0

private theorem computableInPolyTimeWithOracle_pvSeqApply {i : ℕ} (g : PVFunc i 1) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun v : Fin 1 → ℕ => pvSeqApplyFn (fun a => g.fn ![a]) (v 0))
      (encFinVec encNat 1) encNat := by
  have hs : ComputableInPolyTime (fun v : Fin 1 → ℕ => pvSeqDecode (v 0))
      (encFinVec encNat 1) (encList encNat) :=
    computableInPolyTime_pvSeqDecode.comp (computableInPolyTime_finVec_apply 0 0)
  have hlen : ComputableInPolyTime (fun v : Fin 1 → ℕ => (pvSeqDecode (v 0)).length)
      (encFinVec encNat 1) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hs
  obtain ⟨c₁, d₁, hc₁⟩ := hs.polyBounded_length.exists_le
  obtain ⟨c₂, d₂, hc₂⟩ := g.computable.polyBounded_length.exists_le
  have hbound : ∀ v (_ : ℕ) (r : ℕ),
      (encNat (ofBits (r.bits.take (pvSeqApplyCap c₁ d₁ c₂ d₂ v)))).length ≤
        pvSeqApplyCap c₁ d₁ c₂ d₂ v := by
    intro v _ r
    rw [encNat_apply, Nat.size_eq_bits_len, ofBits]
    exact (Nat.size_le.2 (Nat.foldr_bit_lt _)).trans (List.length_take_le _ _)
  have hmap := oracle_mapRange
    (count := fun v : Fin 1 → ℕ => (pvSeqDecode (v 0)).length)
    (inner := fun v j => g.fn ![(pvSeqDecode (v 0)).getD j 0])
    (post := fun v _ (r : ℕ) => ofBits (r.bits.take (pvSeqApplyCap c₁ d₁ c₂ d₂ v)))
    hlen (pvSeqApply_hstep g) (computableInPolyTime_pvSeqApplyPost c₁ d₁ c₂ d₂)
    (polyBounded_pvSeqApplyCap c₁ d₁ c₂ d₂) hbound
  rw [pvSeqApply_fun_eq g hc₁ hc₂]
  exact hmap.map computableInPolyTime_pvSeqEncode

/-- Sequence elementwise map symbol `Apply_g` for any `PVFunc i 1` symbol `g`. -/
def pvSeqApply {i : ℕ} (g : PVFunc i 1) : PVFunc i 1 :=
  ⟨fun v => pvSeqApplyFn (fun a => g.fn ![a]) (v 0),
    computableInPolyTimeWithOracle_pvSeqApply g⟩

/-! ### Polynomial-time bounds for pairing, sequences, and small powers of two -/

/-- Monotone polynomial-time upper bound for `pvPairFn`: `2 ^ (2 * |a| + |b| + 3)`. -/
def pvPairBoundFn (a b : ℕ) : ℕ := 2 ^ (2 * a.size + b.size + 3)

theorem pvPairFn_le_pvPairBoundFn {x y a b : ℕ} (hx : x ≤ a) (hy : y ≤ b) :
    pvPairFn x y ≤ pvPairBoundFn a b := by
  have hlt : pvPairFn x y < 2 ^ ((encPair encNat encNat (x, y)).length + 1) := by
    rw [pvPairFn, bitsToCode_eq_foldr_one]
    exact Nat.foldr_bit_one_lt _
  have hlen : (encPair encNat encNat (x, y)).length = 2 * x.size + 1 + y.size := by
    simp only [length_encPair, encNat_apply, Nat.size_eq_bits_len]
  have hsx : x.size ≤ a.size := Nat.size_le_size hx
  have hsy : y.size ≤ b.size := Nat.size_le_size hy
  have hexp : (encPair encNat encNat (x, y)).length + 1 ≤ 2 * a.size + b.size + 3 := by omega
  exact (le_of_lt hlt).trans (Nat.pow_le_pow_right (by omega) hexp)

theorem computableInPolyTime_pvPairBoundFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvPairBoundFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have ha := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.fst encNat encNat)
  have hb := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.snd encNat encNat)
  have hexp := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod ha)).prod hb)).prod
      (ComputableInPolyTime.const 3))
  exact ComputableInPolyTime.binary_two_pow.comp hexp

/-- `PV_1` upper-bound symbol for pairs. -/
def pvPairBound (i : ℕ) : PVFunc i 2 :=
  pvBinary pvPairBoundFn computableInPolyTime_pvPairBoundFn

/-- Monotone polynomial-time upper bound for `pvSeqEncode` of lists of length `≤ |x|` with
entries `≤ s`: `2 ^ (|x| * (2 * |s| + 2) + 1)`. -/
def pvSeqBoundFn (x s : ℕ) : ℕ := 2 ^ (x.size * (2 * s.size + 2) + 1)

theorem pvSeqEncode_le_pvSeqBoundFn {l : List ℕ} {x s : ℕ}
    (hlen : l.length ≤ x.size) (hmem : ∀ a ∈ l, a ≤ s) :
    pvSeqEncode l ≤ pvSeqBoundFn x s := by
  have hlist_len : (encList encNat l).length ≤ l.length * (2 * s.size + 2) := by
    induction l with
    | nil => simp [encList_nil]
    | cons a as ih =>
      have ha : a ≤ s := hmem a (List.mem_cons_self ..)
      have has : ∀ b ∈ as, b ≤ s := fun b hb => hmem b (List.mem_cons_of_mem a hb)
      have hsa : a.size ≤ s.size := Nat.size_le_size ha
      have h1 := ih (by simp at hlen; omega) has
      have hlen_cons : (a :: as).length * (2 * s.size + 2) =
          as.length * (2 * s.size + 2) + (2 * s.size + 2) := by
        rw [List.length_cons, Nat.succ_mul]
      rw [hlen_cons]
      simp only [encList_cons, List.length_append, length_frame, encNat_apply, Nat.size_eq_bits_len]
      omega
  have hlt : pvSeqEncode l < 2 ^ ((encList encNat l).length + 1) := by
    rw [pvSeqEncode, bitsToCode_eq_foldr_one]
    exact Nat.foldr_bit_one_lt _
  have hexp : (encList encNat l).length + 1 ≤ x.size * (2 * s.size + 2) + 1 := by
    have hmul : l.length * (2 * s.size + 2) ≤ x.size * (2 * s.size + 2) :=
      Nat.mul_le_mul_right _ hlen
    omega
  exact (le_of_lt hlt).trans (Nat.pow_le_pow_right (by omega) hexp)

theorem computableInPolyTime_pvSeqBoundFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqBoundFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hx := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.fst encNat encNat)
  have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.snd encNat encNat)
  have h2s2 := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hs)).prod
      (ComputableInPolyTime.const 2))
  have hexp := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hx.prod h2s2)).prod (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.binary_two_pow.comp hexp

/-- `PV_1` upper-bound symbol for logarithmically long sequences. -/
def pvSeqBound (i : ℕ) : PVFunc i 2 :=
  pvBinary pvSeqBoundFn computableInPolyTime_pvSeqBoundFn

/-- Capped power of two `2 ^ (min d |x|)`, computable in polynomial time. -/
def pvPow2CapFn (d x : ℕ) : ℕ := 2 ^ (min d x.size)

theorem pvPow2CapFn_eq (d x : ℕ) : pvPow2CapFn d x = 2 ^ (min d x.size) := by rfl

theorem computableInPolyTime_pvPow2CapFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvPow2CapFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hmin : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2.size)
      (encPair encNat encNat) encUnary := by
    have h := ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.snd encNat encNat))
      (ComputableInPolyTime.fst encNat encNat)
    convert h using 1
    funext p; exact Nat.min_comm _ _
  exact ComputableInPolyTime.binary_two_pow.comp hmin

/-- `PV_1` capped power-of-two symbol `2 ^ (min d |x|)`. -/
def pvPow2Cap (i : ℕ) : PVFunc i 2 :=
  pvBinary pvPow2CapFn computableInPolyTime_pvPow2CapFn

/-- Sequence append `u ++ v` on coded sequences. -/
def pvSeqAppendFn (u v : ℕ) : ℕ := pvSeqEncode (pvSeqDecode u ++ pvSeqDecode v)

theorem pvSeqDecode_append (u v : ℕ) :
    pvSeqDecode (pvSeqAppendFn u v) = pvSeqDecode u ++ pvSeqDecode v := by
  simp [pvSeqAppendFn, pvSeqDecode_encode]

theorem pvSeqIsFn_append (u v : ℕ) : pvSeqIsFn (pvSeqAppendFn u v) = 1 := pvSeqIsFn_encode _

theorem pvSeqLenFn_append (u v : ℕ) :
    pvSeqLenFn (pvSeqAppendFn u v) = pvSeqLenFn u + pvSeqLenFn v := by
  simp [pvSeqLenFn, pvSeqAppendFn, pvSeqDecode_encode]

theorem pvSeqGetFn_append_left {u v j : ℕ} (hj : j < pvSeqLenFn u) :
    pvSeqGetFn (pvSeqAppendFn u v) j = pvSeqGetFn u j := by
  simp only [pvSeqGetFn, pvSeqAppendFn, pvSeqDecode_encode, pvSeqLenFn] at hj ⊢
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
    List.getElem_append_left hj]

theorem pvSeqGetFn_append_right {u v j : ℕ} (hge : pvSeqLenFn u ≤ j)
    (hlt : j < pvSeqLenFn u + pvSeqLenFn v) :
    pvSeqGetFn (pvSeqAppendFn u v) j = pvSeqGetFn v (j - pvSeqLenFn u) := by
  simp only [pvSeqGetFn, pvSeqAppendFn, pvSeqDecode_encode, pvSeqLenFn] at hge hlt ⊢
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
    List.getElem_append_right hge]

theorem computableInPolyTime_pvSeqAppendFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqAppendFn p.1 p.2)
      (encPair encNat encNat) encNat :=
  computableInPolyTime_pvSeqEncode.comp
    ((ComputableInPolyTime.listAppend encNat).comp
      ((computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.fst encNat encNat)).prod
        (computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.snd encNat encNat))))

/-- `PV_1` sequence append symbol. -/
def pvSeqAppend (i : ℕ) : PVFunc i 2 :=
  pvBinary pvSeqAppendFn computableInPolyTime_pvSeqAppendFn

/-! ### Semantic evaluation lemmas for `PVFunc` builders and symbols -/

theorem pvFuncLift_fn {i j k : ℕ} (hij : i ≤ j) (f : PVFunc i k) (v : Fin k → ℕ) :
    (pvFuncLift hij f).fn v = f.fn v := by rfl

theorem pvFuncOfPlain_fn {i k : ℕ} (f : (Fin k → ℕ) → ℕ)
    (hf : ComputableInPolyTime f (encFinVec encNat k) encNat) (v : Fin k → ℕ) :
    (pvFuncOfPlain (i := i) f hf).fn v = f v := by rfl

theorem pvConst_fn {i : ℕ} (c : ℕ) (v : Fin 0 → ℕ) : (pvConst (i := i) c).fn v = c := by rfl

theorem pvUnary_fn {i : ℕ} (f : ℕ → ℕ) (hf : ComputableInPolyTime f encNat encNat)
    (v : Fin 1 → ℕ) : (pvUnary (i := i) f hf).fn v = f (v 0) := by rfl

theorem pvBinary_fn {i : ℕ} (f : ℕ → ℕ → ℕ)
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => f p.1 p.2) (encPair encNat encNat) encNat)
    (v : Fin 2 → ℕ) : (pvBinary (i := i) f hf).fn v = f (v 0) (v 1) := by rfl

theorem pvTernary_fn {i : ℕ} (f : ℕ → ℕ → ℕ → ℕ)
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => f p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encNat)
    (v : Fin 3 → ℕ) : (pvTernary (i := i) f hf).fn v = f (v 0) (v 1) (v 2) := by rfl

theorem pvQuaternary_fn {i : ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hf : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => f p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat)
    (v : Fin 4 → ℕ) : (pvQuaternary (i := i) f hf).fn v = f (v 0) (v 1) (v 2) (v 3) := by rfl

theorem pvZero_fn (i : ℕ) (v : Fin 0 → ℕ) : (pvZero i).fn v = 0 := by rfl
theorem pvOne_fn (i : ℕ) (v : Fin 0 → ℕ) : (pvOne i).fn v = 1 := by rfl
theorem pvSucc_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvSucc i).fn v = v 0 + 1 := by rfl
theorem pvHalf_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvHalf i).fn v = v 0 / 2 := by rfl
theorem pvBitLen_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvBitLen i).fn v = (v 0).size := by rfl
theorem pvAdd_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvAdd i).fn v = v 0 + v 1 := by rfl
theorem pvSub_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvSub i).fn v = v 0 - v 1 := by rfl
theorem pvMul_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvMul i).fn v = v 0 * v 1 := by rfl
theorem pvDiv_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvDiv i).fn v = v 0 / v 1 := by rfl
theorem pvMod_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvMod i).fn v = v 0 % v 1 := by rfl
theorem pvSmash_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSmash i).fn v = 2 ^ ((v 0).size * (v 1).size) := by rfl
theorem pvEqBool_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvEqBool i).fn v = if v 0 = v 1 then 1 else 0 := by rfl
theorem pvLeBool_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvLeBool i).fn v = if v 0 ≤ v 1 then 1 else 0 := by rfl
theorem pvNotBool_fn (i : ℕ) (v : Fin 1 → ℕ) :
    (pvNotBool i).fn v = if v 0 = 1 then 0 else 1 := by rfl
theorem pvImpBool_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvImpBool i).fn v = if v 0 = 1 → v 1 = 1 then 1 else 0 := by rfl
theorem pvIfThenElse_fn (i : ℕ) (v : Fin 3 → ℕ) :
    (pvIfThenElse i).fn v = if v 0 = 1 then v 1 else v 2 := by rfl
theorem pvPair_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvPair i).fn v = pvPairFn (v 0) (v 1) := by rfl
theorem pvFst_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvFst i).fn v = pvFstFn (v 0) := by rfl
theorem pvSnd_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvSnd i).fn v = pvSndFn (v 0) := by rfl
theorem pvSeqIs_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvSeqIs i).fn v = pvSeqIsFn (v 0) := by rfl
theorem pvSeqLen_fn (i : ℕ) (v : Fin 1 → ℕ) : (pvSeqLen i).fn v = pvSeqLenFn (v 0) := by rfl
theorem pvSeqGet_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvSeqGet i).fn v = pvSeqGetFn (v 0) (v 1) := by rfl
theorem pvSeqExt_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvSeqExt i).fn v = pvSeqExtFn (v 0) (v 1) := by rfl
theorem pvSeqEmpty_fn (i : ℕ) (v : Fin 0 → ℕ) : (pvSeqEmpty i).fn v = pvSeqEmptyFn := by rfl
theorem pvSeqPairUp_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqPairUp i).fn v = pvSeqPairUpFn (v 0) (v 1) := by rfl
theorem pvSeqConcat_fn (i : ℕ) (v : Fin 1 → ℕ) :
    (pvSeqConcat i).fn v = pvSeqConcatFn (v 0) := by rfl
theorem pvSeqRegroup_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqRegroup i).fn v = pvSeqRegroupFn (v 0) (v 1) := by rfl
theorem pvSeqCompose_fn (i : ℕ) (v : Fin 4 → ℕ) :
    (pvSeqCompose i).fn v = pvSeqComposeFn (v 0) (v 1) (v 2) (v 3) := by rfl
theorem pvSeqApply_fn {i : ℕ} (g : PVFunc i 1) (v : Fin 1 → ℕ) :
    (pvSeqApply g).fn v = pvSeqApplyFn (fun a => g.fn ![a]) (v 0) := by rfl
theorem pvPairBound_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvPairBound i).fn v = pvPairBoundFn (v 0) (v 1) := by rfl
theorem pvSeqBound_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqBound i).fn v = pvSeqBoundFn (v 0) (v 1) := by rfl
theorem pvPow2Cap_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvPow2Cap i).fn v = pvPow2CapFn (v 0) (v 1) := by rfl
theorem pvSeqAppend_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqAppend i).fn v = pvSeqAppendFn (v 0) (v 1) := by rfl

end Papers.arxiv_2602_19934
