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

public import Papers.arxiv_2602_19934.BoundedArithmeticAxioms
import CslibFrontier.Computability.Complexity.Classes.PH.BoundedConjunction
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Hierarchy Complexity and Quantifier Elimination in `PV_{i+1}`

This module proves that `Σ^b_i` / `Π^b_i` formulas define `Σ^p_i` / `Π^p_i` predicates on `ℕ`
(`isBArith_mem_PH`), establishes quantifier elimination for `Σ^b_i ∪ Π^b_i` over `TPV i` via
binary prefix search (`pv_elim_sigmaB_piB`), and proves open induction in `TPV i`
(`TPV_models_ind_of_isQF`), yielding `T2_subset_TPV` and `S2_subset_T2`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Polynomial-hierarchy complexity and quantifier elimination in `TPV i` -/

/-- Bounded existential closure of `Σ^p_{k+1}` over binary-encoded naturals. -/
theorem bounded_exists_mem_SigmaP {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {bound : α → ℕ} (hbound : ComputableInPolyTime bound enc encNat)
    {B : Set (α × ℕ)} (hB : B ∈ SigmaP (k + 1) (encPair enc encNat)) :
    {a | ∃ y ≤ bound a, (a, y) ∈ B} ∈ SigmaP (k + 1) enc := by
  have hN : ComputableInPolyTime (fun a => (bound a).size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp hbound
  let C : Set (α × List Bool) := {p | ofBits p.2 ≤ bound p.1 ∧ (p.1, ofBits p.2) ∈ B}
  have hleP : {p : α × List Bool | ofBits p.2 ≤ bound p.1} ∈ P (encPair enc encBits) := by
    refine ⟨fun p => decide (ofBits p.2 ≤ bound p.1), ?_, fun _ => by simp⟩
    exact ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd enc encBits)).prod
        (hbound.comp (ComputableInPolyTime.fst enc encBits)))
  have hredB : PolyTimeReducible (encPair enc encBits) (encPair enc encNat)
      {p : α × List Bool | (p.1, ofBits p.2) ∈ B} B :=
    ⟨fun p => (p.1, ofBits p.2),
      (ComputableInPolyTime.fst enc encBits).prod
        (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd enc encBits)),
      fun _ => Iff.rfl⟩
  have hC : C ∈ SigmaP (k + 1) (encPair enc encBits) :=
    inter_mem_SigmaP (SigmaP_mono (Nat.zero_le _) (SigmaP_zero ▸ hleP)) (hredB.mem_SigmaP hB)
  convert mem_SigmaP_of_exists_length (Nat.succ_pos k) hN hC using 1
  ext a
  simp only [Set.mem_ofPred_eq, C]
  constructor
  · rintro ⟨y, hy, hBy⟩
    have hsz : y.bits.length ≤ (bound a).size := by
      rw [Nat.size_eq_bits_len]; exact Nat.size_le_size hy
    refine ⟨y.bits ++ List.replicate ((bound a).size - y.bits.length) false, by simp; omega, ?_⟩
    have hof : ofBits (y.bits ++ List.replicate ((bound a).size - y.bits.length) false) = y := by
      rw [ofBits, Nat.foldr_bit_append_replicate_false, Nat.foldr_bit_bits]
    rw [hof]
    exact ⟨hy, hBy⟩
  · rintro ⟨w, _, hle, hBw⟩
    exact ⟨ofBits w, hle, hBw⟩

/-- Bounded universal closure of `Π^p_{k+1}` over binary-encoded naturals. -/
theorem bounded_forall_mem_PiP {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {bound : α → ℕ} (hbound : ComputableInPolyTime bound enc encNat)
    {B : Set (α × ℕ)} (hB : B ∈ PiP (k + 1) (encPair enc encNat)) :
    {a | ∀ y ≤ bound a, (a, y) ∈ B} ∈ PiP (k + 1) enc := by
  have hex := bounded_exists_mem_SigmaP hbound (compl_mem_SigmaP_of_mem_PiP hB)
  convert compl_mem_PiP_of_mem_SigmaP hex using 1
  ext a; simp

/-- Every `A ∈ Σ^p_i` is decidable in `FP^{canonicalSigmaPOracle i}`. -/
theorem mem_SigmaP_decidable_canonical {α : Type} {enc : α ↪ List Bool} {i : ℕ}
    {A : Set α} (hA : A ∈ SigmaP i enc) :
    ∃ dec : α → Bool,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) dec enc encBool ∧
      ∀ a, dec a = true ↔ a ∈ A := by
  classical
  cases i with
  | zero =>
    rw [SigmaP_zero] at hA
    obtain ⟨dec, hdec, hspec⟩ := hA
    exact ⟨dec, hdec.computableInPolyTimeWithOracle _, fun a => (hspec a).symm⟩
  | succ k =>
    have hcomp := image_SigmaSAT_sigmaPComplete (Nat.succ_pos k)
    obtain ⟨f, hf, hred⟩ := hcomp.2 enc A hA
    have hq : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle (k + 1))
        (fun w => decide (w ∈ encQBF '' SigmaSAT (k + 1))) encBits encBool :=
      computableInPolyTimeWithOracle_canonical_of_mem_SigmaP hcomp.1
        (computableInPolyTimeWithOracle_mem (encQBF '' SigmaSAT (k + 1)))
    refine ⟨fun a => decide (f a ∈ encQBF '' SigmaSAT (k + 1)), hq.preprocess hf, fun a => ?_⟩
    rw [decide_eq_true_eq]
    exact (hred a).symm

/-- Binary prefix search in `FP^{canonicalSigmaPOracle (k+1)}` for any `B ∈ Σ^p_{k+1}` with
polynomial-time bound `bound`. -/
theorem prefix_search_sigmaP {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {bound : α → ℕ} (hbound : ComputableInPolyTime bound enc encNat)
    {B : Set (α × ℕ)} (hB : B ∈ SigmaP (k + 1) (encPair enc encNat)) :
    ∃ wit : α → ℕ,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle (k + 1)) wit enc encNat ∧
      ∀ a, (∃ y ≤ bound a, (a, y) ∈ B) → wit a ≤ bound a ∧ (a, wit a) ∈ B := by
  let Lpref : Set ((α × ℕ) × ℕ) :=
    {q | ∃ y ≤ bound q.1.1, y >>> q.1.2 = q.2 ∧ (q.1.1, y) ∈ B}
  have hLpref : Lpref ∈ SigmaP (k + 1) (encPair (encPair enc encUnary) encNat) := by
    let encQ := encPair (encPair enc encUnary) encNat
    have hbQ : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => bound q.1.1) encQ encNat :=
      hbound.comp (ComputableInPolyTime.fst _ _).fst'
    let B' : Set (((α × ℕ) × ℕ) × ℕ) := {r | r.2 >>> r.1.1.2 = r.1.2 ∧ (r.1.1.1, r.2) ∈ B}
    have hshP : {r : ((α × ℕ) × ℕ) × ℕ | r.2 >>> r.1.1.2 = r.1.2} ∈ P (encPair encQ encNat) := by
      refine ⟨fun r => decide (r.2 >>> r.1.1.2 = r.1.2), ?_, fun _ => by simp⟩
      have hr1 := ComputableInPolyTime.fst encQ encNat
      have hr2 := ComputableInPolyTime.snd encQ encNat
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.binary_shiftRight' hr2
          (ComputableInPolyTime.unary_to_binary.comp hr1.fst'.snd')) hr1.snd'
    have hred : PolyTimeReducible (encPair encQ encNat) (encPair enc encNat)
        {r : ((α × ℕ) × ℕ) × ℕ | (r.1.1.1, r.2) ∈ B} B :=
      ⟨fun r => (r.1.1.1, r.2),
        ((ComputableInPolyTime.fst encQ encNat).fst'.fst').prod
          (ComputableInPolyTime.snd encQ encNat),
        fun _ => Iff.rfl⟩
    have hB' : B' ∈ SigmaP (k + 1) (encPair encQ encNat) :=
      inter_mem_SigmaP (SigmaP_mono (Nat.zero_le _) (SigmaP_zero ▸ hshP)) (hred.mem_SigmaP hB)
    exact bounded_exists_mem_SigmaP hbQ hB'
  obtain ⟨decP, hdecP, hdecSpec⟩ := mem_SigmaP_decidable_canonical hLpref
  let stepCount : α → ℕ := fun a => (bound a).size
  let stepComb : α → (ℕ × ℕ) → Bool → (ℕ × ℕ) := fun _ s ok =>
    (s.1 + 1, if ok then 2 * s.2 + 1 else 2 * s.2)
  let stepInner : α → (ℕ × ℕ) → Bool := fun a s =>
    decP ((a, (bound a).size - 1 - s.1), 2 * s.2 + 1)
  have hcount : ComputableInPolyTime stepCount enc encUnary :=
    ComputableInPolyTime.binary_size.comp hbound
  have hinner : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle (k + 1))
      (fun p : α × (ℕ × ℕ) => stepInner p.1 p.2)
      (encPair enc (encPair encUnary encNat)) encBool := by
    have ha := ComputableInPolyTime.fst enc (encPair encUnary encNat)
    have hs := ComputableInPolyTime.snd enc (encPair encUnary encNat)
    have hsh := ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.unary_sub.comp ((hcount.comp ha).prod (.const 1))).prod hs.fst')
    have h2p1 := ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 2).prod hs.snd')).prod (ComputableInPolyTime.const 1))
    exact hdecP.preprocess ((ha.prod hsh).prod h2p1)
  have hcomb : ComputableInPolyTime
      (fun q : (α × (ℕ × ℕ)) × Bool => stepComb q.1.1 q.1.2 q.2)
      (encPair (encPair enc (encPair encUnary encNat)) encBool) (encPair encUnary encNat) := by
    have hs := (ComputableInPolyTime.fst (encPair enc (encPair encUnary encNat)) encBool).snd'
    have hok := ComputableInPolyTime.snd (encPair enc (encPair encUnary encNat)) encBool
    have h1 := ComputableInPolyTime.unary_add.comp (hs.fst'.prod (ComputableInPolyTime.const 1))
    have h2p := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod hs.snd')
    have h2p1 := ComputableInPolyTime.binary_add.comp (h2p.prod (ComputableInPolyTime.const 1))
    exact h1.prod (ComputableInPolyTime.ite' hok h2p1 h2p)
  have hiter := oracle_iterateWith_of_combine_bound
    (A := canonicalSigmaPOracle (k + 1)) (encA := enc)
    (encS := encPair encUnary encNat) (encT := encBool)
    (initial := fun _ => (0, 0)) (inner := stepInner) (combine := stepComb)
    hcount (.const (0, 0)) hinner hcomb (PolyBounded.const 4)
    (fun _ s r => by
      simp only [stepComb, length_encPair, encUnary_apply, List.length_replicate, encNat_apply,
        Nat.size_eq_bits_len]
      have hsz : ∀ b : Bool, (if b then 2 * s.2 + 1 else 2 * s.2).size ≤ s.2.size + 1 := by
        intro b
        apply Nat.size_le.2
        have hlt := Nat.lt_size_self s.2
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, pow_succ] <;> omega
      have h := hsz r; omega)
  let wit : α → ℕ := fun a =>
    (iterFun (stepCount a) (fun s => stepComb a s (stepInner a s)) (0, 0)).2
  refine ⟨wit, hiter.map (ComputableInPolyTime.snd encUnary encNat), fun a hex => ?_⟩
  have hinv : ∀ t ≤ (bound a).size,
      let st := iterFun t (fun s => stepComb a s (stepInner a s)) (0, 0)
      st.1 = t ∧ ∃ y ≤ bound a, y >>> ((bound a).size - t) = st.2 ∧ (a, y) ∈ B := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨by rw [iterFun_zero], ?_⟩
      obtain ⟨y, hy, hBy⟩ := hex
      refine ⟨y, hy, ?_, hBy⟩
      rw [iterFun_zero]
      simp only [Nat.sub_zero]
      exact Nat.shiftRight_eq_zero y (bound a).size
        (lt_of_le_of_lt hy (Nat.lt_size_self (bound a)))
    | succ t ih =>
      obtain ⟨hst1, y, hy, hysh, hBy⟩ := ih (Nat.le_of_succ_le ht)
      dsimp only
      rw [iterFun_succ]
      set st := iterFun t (fun s => stepComb a s (stepInner a s)) (0, 0)
      refine ⟨by simp [stepComb, hst1], ?_⟩
      have hsh_eq : (bound a).size - 1 - st.1 = (bound a).size - (t + 1) := by omega
      by_cases h1 : stepInner a st = true
      · simp only [stepComb, h1, ↓reduceIte]
        have hmem : ((a, (bound a).size - 1 - st.1), 2 * st.2 + 1) ∈ Lpref :=
          (hdecSpec _).mp h1
        rw [hsh_eq] at hmem
        exact hmem
      · simp only [stepComb, h1]
        have hnot : ((a, (bound a).size - (t + 1)), 2 * st.2 + 1) ∉ Lpref := by
          rw [← hsh_eq]; intro hm; exact h1 ((hdecSpec _).mpr hm)
        have hdiv : (y >>> ((bound a).size - (t + 1))) / 2 = st.2 := by
          rw [← Nat.shiftRight_one, ← Nat.shiftRight_add]
          have : (bound a).size - (t + 1) + 1 = (bound a).size - t := by omega
          rw [this]; exact hysh
        have heven : y >>> ((bound a).size - (t + 1)) = 2 * st.2 := by
          have hmod : y >>> ((bound a).size - (t + 1)) =
              2 * ((y >>> ((bound a).size - (t + 1))) / 2) +
                (y >>> ((bound a).size - (t + 1))) % 2 := (Nat.div_add_mod _ 2).symm
          rw [hdiv] at hmod
          have hmod2 : (y >>> ((bound a).size - (t + 1))) % 2 = 0 ∨
              (y >>> ((bound a).size - (t + 1))) % 2 = 1 := by omega
          rcases hmod2 with h0 | h1'
          · omega
          · exact absurd ⟨y, hy, hmod.trans (by rw [h1']), hBy⟩ hnot
        exact ⟨y, hy, heven, hBy⟩
  obtain ⟨_, y, hy, hy0, hBy⟩ := hinv (bound a).size le_rfl
  simp only [Nat.sub_self, Nat.shiftRight_zero] at hy0
  change (iterFun (bound a).size (fun s => stepComb a s (stepInner a s)) (0, 0)).2 ≤ bound a ∧
    (a, (iterFun (bound a).size (fun s => stepComb a s (stepInner a s)) (0, 0)).2) ∈ B
  rw [← hy0]
  exact ⟨hy, hBy⟩

private theorem computableInPolyTime_pvTerm0_pair {m k : ℕ} (t : (PVLang 0).Term (Fin m ⊕ Fin k)) :
    ComputableInPolyTime
      (fun p : (Fin m → ℕ) × (Fin k → ℕ) =>
        @Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m ⊕ Fin k) (Sum.elim p.1 p.2) t)
      (encPair (encFinVec encNat m) (encFinVec encNat k)) encNat := by
  let eSum : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  have ht0 := (pvTerm_computable (t.relabel eSum)).computableInPolyTime
    (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
  have hpack : ComputableInPolyTime
      (fun p : (Fin m → ℕ) × (Fin k → ℕ) => (Sum.elim p.1 p.2 ∘ eSum.symm : Fin (m + k) → ℕ))
      (encPair (encFinVec encNat m) (encFinVec encNat k)) (encFinVec encNat (m + k)) := by
    refine computableInPolyTime_finVec_mk fun r => ?_
    cases hr : eSum.symm r with
    | inl a =>
      exact ((computableInPolyTime_finVec_apply 0 a).comp
        (ComputableInPolyTime.fst _ _)).of_enc_eq fun p => congrArg encNat (by simp [hr])
    | inr a =>
      exact ((computableInPolyTime_finVec_apply 0 a).comp
        (ComputableInPolyTime.snd _ _)).of_enc_eq fun p => congrArg encNat (by simp [hr])
  exact (ht0.comp hpack).of_enc_eq fun p => congrArg encNat (by
    dsimp only [Function.comp_apply]
    rw [@Term.realize_relabel _ _ (pvNatStructure 0)]; congr 1; funext x; simp)

private def packToClosed {i m k : ℕ} (φ : (PVLang i).BoundedFormula (Fin m) k) :
    (PVLang i).BoundedFormula Empty (m + k) :=
  BoundedFormula.relabel (fun x => Sum.inr (finSumFinEquiv x)) φ.toFormula

private theorem isQF_packToClosed {i m k : ℕ} {φ : (PVLang i).BoundedFormula (Fin m) k}
    (h : φ.IsQF) : (packToClosed φ).IsQF :=
  (isQF_toFormula h).relabel _

private theorem realize_packToClosed {i m k : ℕ} {M : Type*} [(PVLang i).Structure M]
    (φ : (PVLang i).BoundedFormula (Fin m) k) (v : Fin m → M) (xs : Fin k → M) :
    (packToClosed φ).Realize Empty.elim (Sum.elim v xs ∘ finSumFinEquiv.symm) ↔
      φ.Realize v xs := by
  rw [packToClosed, BoundedFormula.realize_relabel]
  have hnat : ((Sum.elim v xs ∘ finSumFinEquiv.symm) ∘ Fin.natAdd (m + k) : Fin 0 → M) = default :=
    Subsingleton.elim _ _
  rw [hnat]
  change Formula.Realize φ.toFormula _ ↔ _
  rw [BoundedFormula.realize_toFormula]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext a; simp) (by ext b; simp))

private theorem computableInPolyTime_pair_snoc {m k : ℕ} {encY : ℕ ↪ List Bool}
    (hY : ComputableInPolyTime (fun n : ℕ => n) encY encNat) :
    ComputableInPolyTime
      (fun q : ((Fin m → ℕ) × (Fin k → ℕ)) × ℕ => (q.1.1, Fin.snoc q.1.2 q.2))
      (encPair (encPair (encFinVec encNat m) (encFinVec encNat k)) encY)
      (encPair (encFinVec encNat m) (encFinVec encNat (k + 1))) := by
  have hp := ComputableInPolyTime.fst (encPair (encFinVec encNat m) (encFinVec encNat k)) encY
  have hy := hY.comp (ComputableInPolyTime.snd
    (encPair (encFinVec encNat m) (encFinVec encNat k)) encY)
  refine hp.fst'.prod (computableInPolyTime_finVec_mk fun r => ?_)
  refine Fin.lastCases (hy.of_enc_eq fun q => congrArg encNat (by simp)) (fun r' => ?_) r
  exact ((computableInPolyTime_finVec_apply 0 r').comp hp.snd').of_enc_eq
    fun q => congrArg encNat (by simp)

private theorem pvNat_relMap_le_id (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2
      (pvId.onRelation PVRel.le) ![a, b] ↔ a ≤ b :=
  pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pvNat_relMap_le_hom {i : ℕ} (a b : ℕ) :
    @Structure.RelMap (PVLang i) ℕ (pvNatStructure i) 2
      ((pvLangHom (Nat.zero_le i)).onRelation PVRel.le) ![a, b] ↔ a ≤ b := by
  have h := pvLangHom_realize_boundedFormula (Nat.zero_le i)
    (BoundedFormula.rel (L := PVLang 0) (α := Fin 2) (n := 0) PVRel.le
      ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]) ![a, b] default
  let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
  let _ : (PVLang i).Structure ℕ := pvNatStructure i
  simp only [LHom.onBoundedFormula, BoundedFormula.realize_rel] at h
  change (@Structure.RelMap (PVLang i) ℕ (pvNatStructure i) 2
      ((pvLangHom (Nat.zero_le i)).onRelation PVRel.le) _) ↔
    (@Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 PVRel.le _) at h
  exact (iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))).trans
    (h.trans ((iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))).trans
      (pvNatStructure_relMap_le (i := 0) ![a, b])))

private theorem pvNat_funMap_hom {i n : ℕ} (f : PVFunc 0 n) (v : Fin n → ℕ) :
    @Structure.funMap (PVLang i) ℕ (pvNatStructure i) n
      ((pvLangHom (Nat.zero_le i)).onFunction f) v = f.fn v := by
  have h := pvLangHom_realize_term (Nat.zero_le i) v
    (Term.func (L := PVLang 0) f (fun r => Term.var r))
  let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
  let _ : (PVLang i).Structure ℕ := pvNatStructure i
  simp only [LHom.onTerm, Term.realize] at h
  rw [h, pvNatStructure_funMap]

private theorem pvNat_bitLen_realize {α : Type} (v : α → ℕ) (t : (PVLang 0).Term α) :
    @Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ v (pvBitLenT pvId t) =
      (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ v t).size := by
  let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
  rw [realize_pvBitLenT, show pvId.onFunction (pvBitLen 0) = pvBitLen 0 from rfl,
    pvNatStructure_funMap]
  exact pvBitLen_fn 0 _

/-- Bounded-formula version of `isBArith_mem_PH`. -/
theorem isBArith_mem_PH_bounded :
    ∀ {i : ℕ} {pol : Bool} {m n : ℕ} (φ : (PVLang 0).BoundedFormula (Fin m) n),
      IsBArith pol i φ →
      if pol then
        {p : (Fin m → ℕ) × (Fin n → ℕ) |
          @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) n φ p.1 p.2} ∈
          SigmaP i (encPair (encFinVec encNat m) (encFinVec encNat n))
      else
        {p : (Fin m → ℕ) × (Fin n → ℕ) |
          @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) n φ p.1 p.2} ∈
          PiP i (encPair (encFinVec encNat m) (encFinVec encNat n)) := by
  have hsb : ∀ {n m : ℕ} (φ : (PVLang 0).BoundedFormula (Fin m) n),
      IsSharpBounded φ →
      {p : (Fin m → ℕ) × (Fin n → ℕ) |
        @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) n φ p.1 p.2} ∈
        P (encPair (encFinVec encNat m) (encFinVec encNat n)) := by
    intro n m φ h
    induction h with
    | @of_isQF k ψ hqf =>
      let eSum : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
      obtain ⟨dec, hdecO, hdecSpec⟩ :=
        pvQF_decidable_polyTime (packToClosed ψ) (isQF_packToClosed hqf)
      have hdecP : ComputableInPolyTime dec (encFinVec encNat (m + k)) encBool :=
        hdecO.computableInPolyTime
          (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
      have hpack : ComputableInPolyTime
          (fun p : (Fin m → ℕ) × (Fin k → ℕ) => (Sum.elim p.1 p.2 ∘ eSum.symm : Fin (m + k) → ℕ))
          (encPair (encFinVec encNat m) (encFinVec encNat k)) (encFinVec encNat (m + k)) := by
        refine computableInPolyTime_finVec_mk fun j => ?_
        cases hj : eSum.symm j with
        | inl i =>
          exact ((computableInPolyTime_finVec_apply 0 i).comp
            (ComputableInPolyTime.fst _ _)).of_enc_eq fun p => congrArg encNat (by simp [hj])
        | inr i =>
          exact ((computableInPolyTime_finVec_apply 0 i).comp
            (ComputableInPolyTime.snd _ _)).of_enc_eq fun p => congrArg encNat (by simp [hj])
      refine ⟨fun p => dec (Sum.elim p.1 p.2 ∘ eSum.symm), hdecP.comp hpack, fun p => ?_⟩
      simp only [Set.mem_ofPred_eq]
      exact (@realize_packToClosed 0 m k ℕ (pvNatStructure 0) ψ p.1 p.2).symm.trans
        (hdecSpec _).symm
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁, hs₁⟩ := ih₁
      obtain ⟨d₂, hd₂, hs₂⟩ := ih₂
      refine ⟨fun p => !d₁ p || d₂ p,
        ComputableInPolyTime.bool_or.comp ((ComputableInPolyTime.bool_not.comp hd₁).prod hd₂),
        fun p => ?_⟩
      have h1 := hs₁ p
      have h2 := hs₂ p
      simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
      simp only [BoundedFormula.realize_imp, Bool.or_eq_true, Bool.not_eq_true', h1, h2]
      cases d₁ p <;> cases d₂ p <;> simp
    | @sbdEx k t ψ _ ih =>
      obtain ⟨d, hd, hspec⟩ := ih
      have htComp := computableInPolyTime_pvTerm0_pair t
      have hcnt : ComputableInPolyTime
          (fun p : (Fin m → ℕ) × (Fin k → ℕ) =>
            (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m ⊕ Fin k)
              (Sum.elim p.1 p.2) t).size + 1)
          (encPair (encFinVec encNat m) (encFinVec encNat k)) encUnary :=
        ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.binary_size.comp htComp).prod (.const 1))
      have hpred : ComputableInPolyTime
          (fun q : ((Fin m → ℕ) × (Fin k → ℕ)) × ℕ => d (q.1.1, Fin.snoc q.1.2 q.2))
          (encPair (encPair (encFinVec encNat m) (encFinVec encNat k)) encUnary) encBool :=
        hd.comp (computableInPolyTime_pair_snoc ComputableInPolyTime.unary_to_binary)
      have hany := (oracle_anyRange (A := ∅) (pred := fun p y => d (p.1, Fin.snoc p.2 y)) hcnt
        (hpred.computableInPolyTimeWithOracle ∅)).computableInPolyTime empty_mem_P_bits
      refine ⟨_, hany, fun p => ?_⟩
      simp only [Set.mem_ofPred_eq, List.any_eq_true, List.mem_range]
      rw [@realize_sbdEx _ pvId ℕ (pvNatStructure 0)]
      constructor
      · rintro ⟨y, hy, hψ⟩
        rw [pvNat_relMap_le_id, pvNat_bitLen_realize] at hy
        exact ⟨y, Nat.lt_succ_iff.mpr hy, (hspec (p.1, Fin.snoc p.2 y)).mp hψ⟩
      · rintro ⟨y, hy, hdy⟩
        exact ⟨y, by rw [pvNat_relMap_le_id, pvNat_bitLen_realize]; exact Nat.lt_succ_iff.mp hy,
          (hspec (p.1, Fin.snoc p.2 y)).mpr hdy⟩
    | @sbdAll k t ψ _ ih =>
      obtain ⟨d, hd, hspec⟩ := ih
      have htComp := computableInPolyTime_pvTerm0_pair t
      have hcnt : ComputableInPolyTime
          (fun p : (Fin m → ℕ) × (Fin k → ℕ) =>
            (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m ⊕ Fin k)
              (Sum.elim p.1 p.2) t).size + 1)
          (encPair (encFinVec encNat m) (encFinVec encNat k)) encUnary :=
        ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.binary_size.comp htComp).prod (.const 1))
      have hpred : ComputableInPolyTime
          (fun q : ((Fin m → ℕ) × (Fin k → ℕ)) × ℕ => d (q.1.1, Fin.snoc q.1.2 q.2))
          (encPair (encPair (encFinVec encNat m) (encFinVec encNat k)) encUnary) encBool :=
        hd.comp (computableInPolyTime_pair_snoc ComputableInPolyTime.unary_to_binary)
      have hall := (oracle_allRange (A := ∅) (pred := fun p y => d (p.1, Fin.snoc p.2 y)) hcnt
        (hpred.computableInPolyTimeWithOracle ∅)).computableInPolyTime empty_mem_P_bits
      refine ⟨_, hall, fun p => ?_⟩
      simp only [Set.mem_ofPred_eq, List.all_eq_true, List.mem_range]
      rw [@realize_sbdAll _ pvId ℕ (pvNatStructure 0)]
      constructor
      · intro ha y hy
        exact (hspec (p.1, Fin.snoc p.2 y)).mp (ha y (by
          rw [pvNat_relMap_le_id, pvNat_bitLen_realize]; exact Nat.lt_succ_iff.mp hy))
      · intro ha y hy
        rw [pvNat_relMap_le_id, pvNat_bitLen_realize] at hy
        exact (hspec (p.1, Fin.snoc p.2 y)).mpr (ha y (Nat.lt_succ_iff.mpr hy))
  intro i pol m n φ h
  induction h with
  | @zero pol k ψ h0 =>
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, PiP_zero]; exact hsb ψ h0
    · simp only [↓reduceIte, SigmaP_zero]; exact hsb ψ h0
  | @of_prev pol pol' j k ψ _ ih =>
    cases pol <;> cases pol'
    · exact PiP_subset_PiP_succ j ih
    · exact SigmaP_subset_PiP_succ j ih
    · exact PiP_subset_SigmaP_succ j ih
    · exact SigmaP_subset_SigmaP_succ j ih
  | @not pol j k ψ _ ih =>
    cases pol
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at ih ⊢
      convert compl_mem_PiP_of_mem_SigmaP ih using 1
      ext p; simp [BoundedFormula.realize_not]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      convert compl_mem_SigmaP_of_mem_PiP ih using 1
      ext p; simp [BoundedFormula.realize_not]
  | @inf pol j k ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih₁ ih₂ ⊢
      convert inter_mem_PiP ih₁ ih₂ using 1; ext p; simp [BoundedFormula.realize_inf]
    · simp only [↓reduceIte] at ih₁ ih₂ ⊢
      convert inter_mem_SigmaP ih₁ ih₂ using 1; ext p; simp [BoundedFormula.realize_inf]
  | @sup pol j k ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih₁ ih₂ ⊢
      convert union_mem_PiP ih₁ ih₂ using 1; ext p; simp [BoundedFormula.realize_sup]
    · simp only [↓reduceIte] at ih₁ ih₂ ⊢
      convert union_mem_SigmaP ih₁ ih₂ using 1; ext p; simp [BoundedFormula.realize_sup]
  | @bdEx j k t ψ _ ih =>
    simp only [↓reduceIte] at ih ⊢
    have htComp := computableInPolyTime_pvTerm0_pair t
    have hred : PolyTimeReducible
        (encPair (encPair (encFinVec encNat m) (encFinVec encNat k)) encNat)
        (encPair (encFinVec encNat m) (encFinVec encNat (k + 1)))
        {q | @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k + 1)
          ψ q.1.1 (Fin.snoc q.1.2 q.2)}
        {p | @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k + 1)
          ψ p.1 p.2} :=
      ⟨_, computableInPolyTime_pair_snoc ComputableInPolyTime.id', fun _ => Iff.rfl⟩
    convert bounded_exists_mem_SigmaP htComp (hred.mem_SigmaP ih) using 1
    ext p; simp only [Set.mem_ofPred_eq]
    rw [@realize_bdEx _ pvId ℕ (pvNatStructure 0)]
    exact exists_congr fun y => and_congr_left' (pvNat_relMap_le_id y _)
  | @bdAll j k t ψ _ ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
    have htComp := computableInPolyTime_pvTerm0_pair t
    have hred : PolyTimeReducible
        (encPair (encPair (encFinVec encNat m) (encFinVec encNat k)) encNat)
        (encPair (encFinVec encNat m) (encFinVec encNat (k + 1)))
        {q | @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k + 1)
          ψ q.1.1 (Fin.snoc q.1.2 q.2)}
        {p | @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k + 1)
          ψ p.1 p.2} :=
      ⟨_, computableInPolyTime_pair_snoc ComputableInPolyTime.id', fun _ => Iff.rfl⟩
    convert bounded_forall_mem_PiP htComp (hred.mem_PiP ih) using 1
    ext p; simp only [Set.mem_ofPred_eq]
    rw [@realize_bdAll _ pvId ℕ (pvNatStructure 0)]
    exact forall_congr' fun y => imp_congr_left (pvNat_relMap_le_id y _)
  | @sbdEx pol j k t ψ _ ih =>
    have htComp := computableInPolyTime_pvTerm0_pair t
    have hcnt : ComputableInPolyTime
        (fun p : (Fin m → ℕ) × (Fin k → ℕ) =>
          (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m ⊕ Fin k)
            (Sum.elim p.1 p.2) t).size + 1)
        (encPair (encFinVec encNat m) (encFinVec encNat k)) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.binary_size.comp htComp).prod (.const 1))
    have hred : PolyTimeReducible
        (encPair (encPair (encFinVec encNat m) (encFinVec encNat k)) encUnary)
        (encPair (encFinVec encNat m) (encFinVec encNat (k + 1)))
        {q | @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k + 1)
          ψ q.1.1 (Fin.snoc q.1.2 q.2)}
        {p | @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k + 1)
          ψ p.1 p.2} :=
      ⟨_, computableInPolyTime_pair_snoc ComputableInPolyTime.unary_to_binary, fun _ => Iff.rfl⟩
    have hbd_iff : ∀ (p : (Fin m → ℕ) × (Fin k → ℕ)) (y : ℕ),
        @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le)
          ![y, @Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim p.1 p.2)
            (pvBitLenT pvId t)] ↔
          y < (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim p.1 p.2) t).size + 1 :=
      fun p y => by
        rw [pvNat_relMap_le_id, pvNat_bitLen_realize, Nat.lt_succ_iff]
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      have hc := compl_mem_PiP_of_mem_SigmaP (mem_SigmaP_of_forall_lt hcnt
        (compl_mem_SigmaP_of_mem_PiP (hred.mem_PiP ih)))
      convert hc using 1
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_not, exists_prop]
      rw [@realize_sbdEx _ pvId ℕ (pvNatStructure 0)]
      exact exists_congr fun y => and_congr_left' (hbd_iff p y)
    · simp only [↓reduceIte] at ih ⊢
      have hc := compl_mem_SigmaP_of_mem_PiP (mem_PiP_of_forall_lt hcnt
        (compl_mem_PiP_of_mem_SigmaP (hred.mem_SigmaP ih)))
      convert hc using 1
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_not, exists_prop]
      rw [@realize_sbdEx _ pvId ℕ (pvNatStructure 0)]
      exact exists_congr fun y => and_congr_left' (hbd_iff p y)
  | @sbdAll pol j k t ψ _ ih =>
    have htComp := computableInPolyTime_pvTerm0_pair t
    have hcnt : ComputableInPolyTime
        (fun p : (Fin m → ℕ) × (Fin k → ℕ) =>
          (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m ⊕ Fin k)
            (Sum.elim p.1 p.2) t).size + 1)
        (encPair (encFinVec encNat m) (encFinVec encNat k)) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.binary_size.comp htComp).prod (.const 1))
    have hred : PolyTimeReducible
        (encPair (encPair (encFinVec encNat m) (encFinVec encNat k)) encUnary)
        (encPair (encFinVec encNat m) (encFinVec encNat (k + 1)))
        {q | @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k + 1)
          ψ q.1.1 (Fin.snoc q.1.2 q.2)}
        {p | @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k + 1)
          ψ p.1 p.2} :=
      ⟨_, computableInPolyTime_pair_snoc ComputableInPolyTime.unary_to_binary, fun _ => Iff.rfl⟩
    have hbd_iff : ∀ (p : (Fin m → ℕ) × (Fin k → ℕ)) (y : ℕ),
        @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le)
          ![y, @Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim p.1 p.2)
            (pvBitLenT pvId t)] ↔
          y < (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim p.1 p.2) t).size + 1 :=
      fun p y => by
        rw [pvNat_relMap_le_id, pvNat_bitLen_realize, Nat.lt_succ_iff]
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      convert mem_PiP_of_forall_lt hcnt (hred.mem_PiP ih) using 1
      ext p; simp only [Set.mem_ofPred_eq]
      rw [@realize_sbdAll _ pvId ℕ (pvNatStructure 0)]
      exact forall_congr' fun y => imp_congr_left (hbd_iff p y)
    · simp only [↓reduceIte] at ih ⊢
      convert mem_SigmaP_of_forall_lt hcnt (hred.mem_SigmaP ih) using 1
      ext p; simp only [Set.mem_ofPred_eq]
      rw [@realize_sbdAll _ pvId ℕ (pvNatStructure 0)]
      exact forall_congr' fun y => imp_congr_left (hbd_iff p y)

/-- Every `Σ^b_i` formula defines a `Σ^p_i` predicate on `ℕ`, and every `Π^b_i` formula defines a
`Π^p_i` predicate on `ℕ`. -/
theorem isBArith_mem_PH {i : ℕ} {pol : Bool} {m : ℕ} (φ : (PVLang 0).Formula (Fin m))
    (h : IsBArith pol i φ) :
    if pol then
      {v : Fin m → ℕ | @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) φ v} ∈
        SigmaP i (encFinVec encNat m)
    else
      {v : Fin m → ℕ | @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) φ v} ∈
        PiP i (encFinVec encNat m) := by
  have h0 := isBArith_mem_PH_bounded φ h
  have hred : PolyTimeReducible (encFinVec encNat m)
      (encPair (encFinVec encNat m) (encFinVec encNat 0))
      {v : Fin m → ℕ | @Formula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) φ v}
      {p : (Fin m → ℕ) × (Fin 0 → ℕ) |
        @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) 0 φ p.1 p.2} :=
    ⟨fun v => (v, Fin.elim0), ComputableInPolyTime.id'.prod (.const Fin.elim0), fun _ => Iff.rfl⟩
  cases pol
  · exact hred.mem_PiP h0
  · exact hred.mem_SigmaP h0

private theorem computableInPolyTime_flat_snoc {m k : ℕ} :
    ComputableInPolyTime
      (fun q : (Fin (m + k) → ℕ) × ℕ =>
        ((fun a : Fin m => q.1 (finSumFinEquiv (Sum.inl a))),
          Fin.snoc (fun b : Fin k => q.1 (finSumFinEquiv (Sum.inr b))) q.2))
      (encPair (encFinVec encNat (m + k)) encNat)
      (encPair (encFinVec encNat m) (encFinVec encNat (k + 1))) := by
  have hw := ComputableInPolyTime.fst (encFinVec encNat (m + k)) encNat
  have hy := ComputableInPolyTime.snd (encFinVec encNat (m + k)) encNat
  refine (computableInPolyTime_finVec_mk fun a =>
    ((computableInPolyTime_finVec_apply 0 (finSumFinEquiv (Sum.inl a))).comp hw).of_enc_eq
      fun _ => congrArg encNat rfl).prod (computableInPolyTime_finVec_mk fun b => ?_)
  refine Fin.lastCases (hy.of_enc_eq fun q => congrArg encNat (by simp)) (fun b' => ?_) b
  exact ((computableInPolyTime_finVec_apply 0 (finSumFinEquiv (Sum.inr b'))).comp hw).of_enc_eq
    fun q => congrArg encNat (by simp)

/-- **Quantifier elimination for `Σ^b_i ∪ Π^b_i` in `TPV i`**: Every `Σ^b_i` or `Π^b_i` formula
over `PVLang 0` is `TPV i`-provably equivalent to a quantifier-free `PVLang i` formula. -/
theorem pv_elim_sigmaB_piB {i : ℕ} {pol : Bool} {m n : ℕ}
    (φ : (PVLang 0).BoundedFormula (Fin m) n) (hφ : IsBArith pol i φ) :
    ∃ θ : (PVLang i).BoundedFormula (Fin m) n, θ.IsQF ∧
      ∀ (M : Type) [ (PVLang i).Structure M ] [M ⊨ TPV i] (v : Fin m → M) (xs : Fin n → M),
        ((pvLangHom (Nat.zero_le i)).onBoundedFormula φ).Realize v xs ↔ θ.Realize v xs := by
  let e0i := pvLangHom (Nat.zero_le i)
  -- Helper: eliminate a single sharply bounded existential over `PVLang i` using `findFirstNat`.
  have elimSbdEx : ∀ {k : ℕ} (t : (PVLang 0).Term (Fin m ⊕ Fin k))
      (θ : (PVLang i).BoundedFormula (Fin m) (k + 1)), θ.IsQF →
      ∃ θ' : (PVLang i).BoundedFormula (Fin m) k, θ'.IsQF ∧
        ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] (v : Fin m → M) (xs : Fin k → M),
          (bdEx e0i (pvBitLenT e0i (e0i.onTerm t)) θ).Realize v xs ↔ θ'.Realize v xs := by
    intro k t θ hθ
    let eSum : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
    let eSum1 : Fin m ⊕ Fin (k + 1) ≃ Fin (m + (k + 1)) := finSumFinEquiv
    let θ0 : (PVLang i).BoundedFormula Empty (m + (k + 1)) := packToClosed θ
    obtain ⟨dec, hdec, hdecSpec⟩ := pvQF_decidable_polyTime θ0 (isQF_packToClosed hθ)
    have htComp : ComputableInPolyTime
        (fun w : Fin (m + k) → ℕ =>
          @Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin (m + k)) w (t.relabel eSum))
        (encFinVec encNat (m + k)) encNat :=
      (pvTerm_computable (t.relabel eSum)).computableInPolyTime
        (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
    have hcnt : ComputableInPolyTime
        (fun w : Fin (m + k) → ℕ =>
          (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin (m + k)) w (t.relabel eSum)).size + 1)
        (encFinVec encNat (m + k)) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.binary_size.comp htComp).prod (.const 1))
    have hpred : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun q : (Fin (m + k) → ℕ) × ℕ =>
          dec (Sum.elim (fun a => q.1 (eSum (Sum.inl a)))
            (Fin.snoc (fun b => q.1 (eSum (Sum.inr b))) q.2) ∘ eSum1.symm))
        (encPair (encFinVec encNat (m + k)) encUnary) encBool := by
      have hw := ComputableInPolyTime.fst (encFinVec encNat (m + k)) encUnary
      have hy := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encFinVec encNat (m + k)) encUnary)
      have hpack : ComputableInPolyTime
          (fun q : (Fin (m + k) → ℕ) × ℕ =>
            (Sum.elim (fun a => q.1 (eSum (Sum.inl a)))
              (Fin.snoc (fun b => q.1 (eSum (Sum.inr b))) q.2) ∘ eSum1.symm :
              Fin (m + (k + 1)) → ℕ))
          (encPair (encFinVec encNat (m + k)) encUnary) (encFinVec encNat (m + (k + 1))) := by
        refine computableInPolyTime_finVec_mk fun r => ?_
        cases hr : eSum1.symm r with
        | inl a =>
          exact ((computableInPolyTime_finVec_apply 0 (eSum (Sum.inl a))).comp hw).of_enc_eq
            fun q => congrArg encNat (by simp [hr])
        | inr b =>
          revert hr
          refine Fin.lastCases (fun hr => ?_) (fun b' hr => ?_) b
          · exact hy.of_enc_eq fun q => congrArg encNat (by simp [hr])
          · exact ((computableInPolyTime_finVec_apply 0 (eSum (Sum.inr b'))).comp hw).of_enc_eq
              fun q => congrArg encNat (by simp [hr])
      exact hdec.preprocess hpack
    have hfind := (oracle_findFirstRange
      (pred := fun w y => dec (Sum.elim (fun a => w (eSum (Sum.inl a)))
        (Fin.snoc (fun b => w (eSum (Sum.inr b))) y) ∘ eSum1.symm))
      hcnt hpred).map ComputableInPolyTime.unary_to_binary
    let witSym : PVFunc i (m + k) := ⟨_, hfind⟩
    let witT : (PVLang i).Term (Fin m ⊕ Fin k) :=
      Term.func witSym (fun r => Term.var (eSum.symm r))
    let θWit : (PVLang i).BoundedFormula (Fin m) k :=
      (θ.toFormula.subst (Sum.elim (fun a => Term.var (Sum.inl a))
        (Fin.snoc (fun b => Term.var (Sum.inr b)) witT))).relabel id
    let θ' : (PVLang i).BoundedFormula (Fin m) k :=
      pvLe e0i witT (pvBitLenT e0i (e0i.onTerm t)) ⊓ θWit
    have hθ'_qf : θ'.IsQF :=
      (BoundedFormula.IsAtomic.rel _ _).isQF.inf ((isQF_subst (isQF_toFormula hθ) _).relabel _)
    refine ⟨θ', hθ'_qf, fun M _ hMT v xs => ?_⟩
    have hθWit_real : ∀ (N : Type) [(PVLang i).Structure N] (u : Fin m → N) (ys : Fin k → N),
        θWit.Realize u ys ↔ θ.Realize u (Fin.snoc ys (witT.realize (Sum.elim u ys))) := by
      intro N _ u ys
      rw [realize_relabel_id_subst]
      exact iff_of_eq (congrArg₂ (BoundedFormula.Realize θ) (by ext a; rfl) (by
        ext b; refine Fin.lastCases (by simp) (fun b' => by simp) b))
    rw [realize_bdEx, BoundedFormula.realize_inf, realize_pvLe, hθWit_real]
    constructor
    · rintro ⟨y, hy, hθy⟩
      -- Transfer universal Skolem soundness from `ℕ` via `TPV i`.
      let skForm : (PVLang i).Formula (Fin (m + (k + 1))) :=
        let yVar : (PVLang i).Term (Fin (m + (k + 1)) ⊕ Fin 0) :=
          Term.var (Sum.inl (eSum1 (Sum.inr (Fin.last k))))
        let tSub := (e0i.onTerm t).relabel (fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x)))
        let θSub : (PVLang i).Formula (Fin (m + (k + 1))) :=
          θ.toFormula.relabel eSum1
        let θWitSub : (PVLang i).Formula (Fin (m + (k + 1))) :=
          θ'.toFormula.relabel (fun x => eSum1 (Sum.map id Fin.castSucc x))
        (pvLe e0i yVar (pvBitLenT e0i tSub) ⊓ θSub) ⟹ θWitSub
      have hsk_qf : skForm.IsQF :=
        ((BoundedFormula.IsAtomic.rel _ _).isQF.inf ((isQF_toFormula hθ).relabel _)).imp
          ((isQF_toFormula hθ'_qf).relabel _)
      have hsk_nat : ∀ w : Fin (m + (k + 1)) → ℕ,
          @Formula.Realize (PVLang i) ℕ (pvNatStructure i) _ skForm w := by
        intro w
        let _ : (PVLang i).Structure ℕ := pvNatStructure i
        let u : Fin m → ℕ := fun a => w (eSum1 (Sum.inl a))
        let ys : Fin k → ℕ := fun b => w (eSum1 (Sum.inr b.castSucc))
        let y0 : ℕ := w (eSum1 (Sum.inr (Fin.last k)))
        have hpair : ∀ d : Fin 0 → ℕ, (Sum.elim w d ∘
            fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x))) = Sum.elim u ys := fun _ => by
          ext (a | b) <;> rfl
        have htr : ∀ d : Fin 0 → ℕ, Term.realize (Sum.elim w d)
            ((e0i.onTerm t).relabel (fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x)))) =
            @Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim u ys) t := fun d => by
          rw [Term.realize_relabel, hpair d, pvLangHom_realize_term]
        have hwr : Term.realize (Sum.elim u ys) witT =
            findFirstNat
              ((@Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim u ys) t).size + 1)
              (fun j => dec (Sum.elim u (Fin.snoc ys j) ∘ eSum1.symm)) := by
          simp only [witT, Term.realize, pvNatStructure_funMap, witSym]
          congr 1
          · congr 2
            rw [@Term.realize_relabel _ _ (pvNatStructure 0)]
            congr 1; ext x; simp
          · funext j; congr 1; ext r; cases eSum1.symm r with
            | inl a => simp
            | inr b => refine Fin.lastCases (by simp) (fun b' => by simp) b
        rw [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf]
        rintro ⟨hy0, hθ0⟩
        have hθ0' : θ.Realize u (Fin.snoc ys y0) := by
          change (θ.toFormula.relabel eSum1).Realize w at hθ0
          rw [Formula.realize_relabel, BoundedFormula.realize_toFormula] at hθ0
          convert hθ0 using 2
          · rfl
          · ext b; refine Fin.lastCases (by simp [y0]) (fun _ => by simp [ys]) b
        have hdec_y0 : dec (Sum.elim u (Fin.snoc ys y0) ∘ eSum1.symm) = true :=
          (hdecSpec _).mpr ((realize_packToClosed θ u (Fin.snoc ys y0)).mpr hθ0')
        have hlt_y0 : y0 <
            (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim u ys) t).size + 1 := by
          rw [realize_pvLe, realize_pvBitLenT, pvNat_relMap_le_hom,
            pvNat_funMap_hom, pvBitLen_fn, htr, Matrix.cons_val_zero] at hy0
          change y0 ≤ _ at hy0
          omega
        set w0 := findFirstNat
          ((@Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim u ys) t).size + 1)
          (fun j => dec (Sum.elim u (Fin.snoc ys j) ∘ eSum1.symm))
        have hw0_lt : w0 <
            (@Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ (Sum.elim u ys) t).size + 1 :=
          findFirstNat_lt_iff.mpr ⟨y0, hlt_y0, hdec_y0⟩
        have hw0_ok : dec (Sum.elim u (Fin.snoc ys w0) ∘ eSum1.symm) = true :=
          findFirstNat_spec hw0_lt
        have hθw0 : θ.Realize u (Fin.snoc ys w0) :=
          (realize_packToClosed θ u (Fin.snoc ys w0)).mp ((hdecSpec _).mp hw0_ok)
        change (θ'.toFormula.relabel (fun x => eSum1 (Sum.map id Fin.castSucc x))).Realize w
        rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
        have hcomp : w ∘ (fun x => eSum1 (Sum.map id Fin.castSucc x)) = Sum.elim u ys := by
          ext (a | b) <;> rfl
        rw [hcomp, Sum.elim_comp_inl, Sum.elim_comp_inr,
          BoundedFormula.realize_inf, realize_pvLe, hθWit_real, hwr]
        refine ⟨?_, hθw0⟩
        rw [realize_pvBitLenT, pvNat_relMap_le_hom, pvNat_funMap_hom, pvBitLen_fn,
          pvLangHom_realize_term]
        exact Nat.lt_succ_iff.mp hw0_lt
      have hMsk := tpv_fact (LHom.id (PVLang i)) ((LHom.onTheory_model _ _).mpr hMT)
        skForm hsk_qf hsk_nat (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm)
      rw [(LHom.id (PVLang i)).realize_onFormula, Formula.Realize,
        BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hMsk
      have hpairM : ∀ d : Fin 0 → M, (Sum.elim (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm) d ∘
          fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x))) = Sum.elim v xs := fun _ => by
        ext (a | b) <;> simp
      have hcompM : (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm) ∘
          (fun x => eSum1 (Sum.map id Fin.castSucc x)) = Sum.elim v xs := by
        ext (a | b) <;> simp
      have hMsk' := hMsk ⟨by
          rw [realize_pvLe, realize_pvBitLenT, Term.realize_relabel, hpairM]
          simpa [Term.realize, realize_pvBitLenT, realize_pvFuncT1] using hy,
        by
          change (θ.toFormula.relabel eSum1).Realize _
          rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
          convert hθy using 2
          · ext a; simp
          · ext b; simp⟩
      change (θ'.toFormula.relabel (fun x => eSum1 (Sum.map id Fin.castSucc x))).Realize _ at hMsk'
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula, hcompM,
        Sum.elim_comp_inl, Sum.elim_comp_inr, BoundedFormula.realize_inf, realize_pvLe,
        hθWit_real] at hMsk'
      exact hMsk'
    · rintro ⟨hwle, hθw⟩
      exact ⟨witT.realize (Sum.elim v xs), hwle, hθw⟩
  -- Helper: eliminate a sharply bounded universal by double negation.
  have elimSbdAll : ∀ {k : ℕ} (t : (PVLang 0).Term (Fin m ⊕ Fin k))
      (θ : (PVLang i).BoundedFormula (Fin m) (k + 1)), θ.IsQF →
      ∃ θ' : (PVLang i).BoundedFormula (Fin m) k, θ'.IsQF ∧
        ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] (v : Fin m → M) (xs : Fin k → M),
          (bdAll e0i (pvBitLenT e0i (e0i.onTerm t)) θ).Realize v xs ↔ θ'.Realize v xs := by
    intro k t θ hθ
    obtain ⟨θ₁, hθ₁, hspec₁⟩ := elimSbdEx t (∼θ) hθ.not
    refine ⟨∼θ₁, hθ₁.not, fun M _ _ v xs => ?_⟩
    rw [BoundedFormula.realize_not, ← hspec₁ M v xs, realize_bdAll, realize_bdEx]
    simp [BoundedFormula.realize_not]
  -- Helper: eliminate `IsSharpBounded` into QF `PVLang i`.
  have elimSB : ∀ {k : ℕ} (ψ : (PVLang 0).BoundedFormula (Fin m) k),
      IsSharpBounded ψ →
      ∃ θ : (PVLang i).BoundedFormula (Fin m) k, θ.IsQF ∧
        ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] (v : Fin m → M) (xs : Fin k → M),
          (e0i.onBoundedFormula ψ).Realize v xs ↔ θ.Realize v xs := by
    intro k ψ hsb
    induction hsb with
    | of_isQF hqf =>
      exact ⟨e0i.onBoundedFormula _, isQF_onBoundedFormula e0i hqf, fun _ _ _ _ _ => Iff.rfl⟩
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨θ₁, h₁, hs₁⟩ := ih₁
      obtain ⟨θ₂, h₂, hs₂⟩ := ih₂
      exact ⟨θ₁ ⟹ θ₂, h₁.imp h₂, fun M _ _ v xs => by
        simp only [LHom.onBoundedFormula, BoundedFormula.realize_imp, hs₁ M v xs, hs₂ M v xs]⟩
    | sbdEx t _ ih =>
      obtain ⟨θ₁, h₁, hs₁⟩ := ih
      obtain ⟨θ', h', hs'⟩ := elimSbdEx t θ₁ h₁
      refine ⟨θ', h', fun M _ _ v xs => ?_⟩
      rw [← hs' M v xs, realize_bdEx]
      let _ : (PVLang 0).Structure M := e0i.reduct M
      rw [e0i.realize_onBoundedFormula, realize_sbdEx]
      refine exists_congr fun y => and_congr ?_
        ((e0i.realize_onBoundedFormula _).symm.trans (hs₁ M v _))
      rw [realize_pvBitLenT, realize_pvBitLenT, ← e0i.realize_onTerm]; rfl
    | sbdAll t _ ih =>
      obtain ⟨θ₁, h₁, hs₁⟩ := ih
      obtain ⟨θ', h', hs'⟩ := elimSbdAll t θ₁ h₁
      refine ⟨θ', h', fun M _ _ v xs => ?_⟩
      rw [← hs' M v xs, realize_bdAll]
      let _ : (PVLang 0).Structure M := e0i.reduct M
      rw [e0i.realize_onBoundedFormula, realize_sbdAll]
      refine forall_congr' fun y => imp_congr ?_
        ((e0i.realize_onBoundedFormula _).symm.trans (hs₁ M v _))
      rw [realize_pvBitLenT, realize_pvBitLenT, ← e0i.realize_onTerm]; rfl
  -- Main induction on `hφ : IsBArith pol i φ` (carrying `j ≤ i` so `of_prev` stays in `PVLang i`).
  have elimGen : ∀ {j : ℕ} (hji : j ≤ i) {pol' : Bool} {k : ℕ}
      (ψ : (PVLang 0).BoundedFormula (Fin m) k),
      IsBArith pol' j ψ →
      ∃ θ : (PVLang i).BoundedFormula (Fin m) k, θ.IsQF ∧
        ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] (v : Fin m → M) (xs : Fin k → M),
          (e0i.onBoundedFormula ψ).Realize v xs ↔ θ.Realize v xs := by
    intro j hji pol' k ψ hψ
    induction hψ with
    | zero h0 => exact elimSB _ h0
    | of_prev _ ih => exact ih (Nat.le_of_succ_le hji)
    | not _ ih =>
      obtain ⟨θ₁, h₁, hs₁⟩ := ih hji
      exact ⟨∼θ₁, h₁.not, fun M _ _ v xs => by
        let _ : (PVLang 0).Structure M := e0i.reduct M
        rw [e0i.realize_onBoundedFormula, BoundedFormula.realize_not, BoundedFormula.realize_not,
          ← e0i.realize_onBoundedFormula, hs₁ M v xs]⟩
    | inf _ _ ih₁ ih₂ =>
      obtain ⟨θ₁, h₁, hs₁⟩ := ih₁ hji
      obtain ⟨θ₂, h₂, hs₂⟩ := ih₂ hji
      exact ⟨θ₁ ⊓ θ₂, h₁.inf h₂, fun M _ _ v xs => by
        let _ : (PVLang 0).Structure M := e0i.reduct M
        rw [e0i.realize_onBoundedFormula, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
          ← e0i.realize_onBoundedFormula, ← e0i.realize_onBoundedFormula, hs₁ M v xs, hs₂ M v xs]⟩
    | sup _ _ ih₁ ih₂ =>
      obtain ⟨θ₁, h₁, hs₁⟩ := ih₁ hji
      obtain ⟨θ₂, h₂, hs₂⟩ := ih₂ hji
      exact ⟨θ₁ ⊔ θ₂, h₁.sup h₂, fun M _ _ v xs => by
        let _ : (PVLang 0).Structure M := e0i.reduct M
        rw [e0i.realize_onBoundedFormula, BoundedFormula.realize_sup, BoundedFormula.realize_sup,
          ← e0i.realize_onBoundedFormula, ← e0i.realize_onBoundedFormula, hs₁ M v xs, hs₂ M v xs]⟩
    | sbdEx t _ ih =>
      obtain ⟨θ₁, h₁, hs₁⟩ := ih hji
      obtain ⟨θ', h', hs'⟩ := elimSbdEx t θ₁ h₁
      refine ⟨θ', h', fun M _ _ v xs => ?_⟩
      rw [← hs' M v xs, realize_bdEx]
      let _ : (PVLang 0).Structure M := e0i.reduct M
      rw [e0i.realize_onBoundedFormula, realize_sbdEx]
      refine exists_congr fun y => and_congr ?_
        ((e0i.realize_onBoundedFormula _).symm.trans (hs₁ M v _))
      rw [realize_pvBitLenT, realize_pvBitLenT, ← e0i.realize_onTerm]; rfl
    | sbdAll t _ ih =>
      obtain ⟨θ₁, h₁, hs₁⟩ := ih hji
      obtain ⟨θ', h', hs'⟩ := elimSbdAll t θ₁ h₁
      refine ⟨θ', h', fun M _ _ v xs => ?_⟩
      rw [← hs' M v xs, realize_bdAll]
      let _ : (PVLang 0).Structure M := e0i.reduct M
      rw [e0i.realize_onBoundedFormula, realize_sbdAll]
      refine forall_congr' fun y => imp_congr ?_
        ((e0i.realize_onBoundedFormula _).symm.trans (hs₁ M v _))
      rw [realize_pvBitLenT, realize_pvBitLenT, ← e0i.realize_onTerm]; rfl
    | @bdEx j0 k0 t ψ0 hψ0 ih =>
      obtain ⟨θ₁, hθ₁, hs₁⟩ := ih hji
      let eSum : Fin m ⊕ Fin k0 ≃ Fin (m + k0) := finSumFinEquiv
      let eSum1 : Fin m ⊕ Fin (k0 + 1) ≃ Fin (m + (k0 + 1)) := finSumFinEquiv
      have htComp : ComputableInPolyTime
          (fun w : Fin (m + k0) → ℕ =>
            @Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin (m + k0)) w (t.relabel eSum))
          (encFinVec encNat (m + k0)) encNat :=
        (pvTerm_computable (t.relabel eSum)).computableInPolyTime
          (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
      have hB_ph : {q : (Fin (m + k0) → ℕ) × ℕ |
          @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k0 + 1) ψ0
            (fun a => q.1 (eSum (Sum.inl a)))
            (Fin.snoc (fun b => q.1 (eSum (Sum.inr b))) q.2)} ∈
          SigmaP (j0 + 1) (encPair (encFinVec encNat (m + k0)) encNat) := by
        have hph := isBArith_mem_PH_bounded ψ0 hψ0
        exact (show PolyTimeReducible _ _ _ _ from
          ⟨_, computableInPolyTime_flat_snoc, fun _ => Iff.rfl⟩).mem_SigmaP hph
      obtain ⟨witFn, hwitComp, hwitSpec⟩ := prefix_search_sigmaP htComp hB_ph
      have hwitI : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) witFn
          (encFinVec encNat (m + k0)) encNat :=
        computableInPolyTimeWithOracle_canonical_of_mem_SigmaP
          (SigmaP_mono hji (canonicalSigmaPOracle_mem_SigmaP (j0 + 1))) hwitComp
      let witSym : PVFunc i (m + k0) := ⟨witFn, hwitI⟩
      let witT : (PVLang i).Term (Fin m ⊕ Fin k0) :=
        Term.func witSym (fun r => Term.var (eSum.symm r))
      let θWit : (PVLang i).BoundedFormula (Fin m) k0 :=
        (θ₁.toFormula.subst (Sum.elim (fun a => Term.var (Sum.inl a))
          (Fin.snoc (fun b => Term.var (Sum.inr b)) witT))).relabel id
      let θ' : (PVLang i).BoundedFormula (Fin m) k0 := pvLe e0i witT (e0i.onTerm t) ⊓ θWit
      have hθ'_qf : θ'.IsQF :=
        (BoundedFormula.IsAtomic.rel _ _).isQF.inf ((isQF_subst (isQF_toFormula hθ₁) _).relabel _)
      refine ⟨θ', hθ'_qf, fun M _ hMT v xs => ?_⟩
      have hθWit_real : ∀ (N : Type) [(PVLang i).Structure N] (u : Fin m → N) (ys : Fin k0 → N),
          θWit.Realize u ys ↔ θ₁.Realize u (Fin.snoc ys (witT.realize (Sum.elim u ys))) := by
        intro N _ u ys
        rw [realize_relabel_id_subst]
        exact iff_of_eq (congrArg₂ (BoundedFormula.Realize θ₁) (by ext a; rfl) (by
          ext b; refine Fin.lastCases (by simp) (fun b' => by simp) b))
      -- Simplify LHS `bdEx` using `hs₁`.
      have hlhs : (e0i.onBoundedFormula (bdEx pvId t ψ0)).Realize v xs ↔
          ∃ y : M, Structure.RelMap (e0i.onRelation PVRel.le)
              ![y, (e0i.onTerm t).realize (Sum.elim v xs)] ∧
            θ₁.Realize v (Fin.snoc xs y) := by
        let _ : (PVLang 0).Structure M := e0i.reduct M
        rw [e0i.realize_onBoundedFormula, realize_bdEx]
        refine exists_congr fun y => and_congr ?_
          ((e0i.realize_onBoundedFormula _).symm.trans (hs₁ M v _))
        rw [← e0i.realize_onTerm]; rfl
      rw [hlhs, BoundedFormula.realize_inf, realize_pvLe, hθWit_real]
      constructor
      · rintro ⟨y, hy, hθy⟩
        let skForm : (PVLang i).Formula (Fin (m + (k0 + 1))) :=
          let yVar : (PVLang i).Term (Fin (m + (k0 + 1)) ⊕ Fin 0) :=
            Term.var (Sum.inl (eSum1 (Sum.inr (Fin.last k0))))
          let tSub := (e0i.onTerm t).relabel (fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x)))
          let θSub : (PVLang i).Formula (Fin (m + (k0 + 1))) :=
            θ₁.toFormula.relabel eSum1
          let θWitSub : (PVLang i).Formula (Fin (m + (k0 + 1))) :=
            θ'.toFormula.relabel (fun x => eSum1 (Sum.map id Fin.castSucc x))
          (pvLe e0i yVar tSub ⊓ θSub) ⟹ θWitSub
        have hsk_qf : skForm.IsQF :=
          ((BoundedFormula.IsAtomic.rel _ _).isQF.inf ((isQF_toFormula hθ₁).relabel _)).imp
            ((isQF_toFormula hθ'_qf).relabel _)
        have hsk_nat : ∀ w : Fin (m + (k0 + 1)) → ℕ,
            @Formula.Realize (PVLang i) ℕ (pvNatStructure i) _ skForm w := by
          intro w
          let _ : (PVLang i).Structure ℕ := pvNatStructure i
          let u : Fin m → ℕ := fun a => w (eSum1 (Sum.inl a))
          let ys : Fin k0 → ℕ := fun b => w (eSum1 (Sum.inr b.castSucc))
          let y0 : ℕ := w (eSum1 (Sum.inr (Fin.last k0)))
          let w0 : Fin (m + k0) → ℕ := Sum.elim u ys ∘ eSum.symm
          have hpair : ∀ d : Fin 0 → ℕ, (Sum.elim w d ∘
              fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x))) = Sum.elim u ys := fun _ => by
            ext (a | b) <;> rfl
          have hcomp : w ∘ (fun x => eSum1 (Sum.map id Fin.castSucc x)) = Sum.elim u ys := by
            ext (a | b) <;> rfl
          have hnat_eq : ∀ (a : Fin m → ℕ) (bs : Fin (k0 + 1) → ℕ),
              @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) _ _ ψ0 a bs ↔
                θ₁.Realize a bs := by
            intro a bs
            have h1 := @hs₁ ℕ (pvNatStructure i) (nat_models_TPV i) a bs
            exact (pvLangHom_realize_boundedFormula (Nat.zero_le i) ψ0 a bs).symm.trans h1
          rw [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf]
          rintro ⟨hy0, hθ0⟩
          have hθ0' : θ₁.Realize u (Fin.snoc ys y0) := by
            change (θ₁.toFormula.relabel eSum1).Realize w at hθ0
            rw [Formula.realize_relabel, BoundedFormula.realize_toFormula] at hθ0
            convert hθ0 using 2
            · rfl
            · ext b; refine Fin.lastCases (by simp [y0]) (fun _ => by simp [ys]) b
          have hψ0_y0 : @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) _ _ ψ0 u
              (Fin.snoc ys y0) := (hnat_eq u (Fin.snoc ys y0)).mpr hθ0'
          have hy0_le :
              y0 ≤ @Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ w0 (t.relabel eSum) := by
            rw [realize_pvLe, pvNat_relMap_le_hom, Term.realize_relabel, hpair,
              pvLangHom_realize_term] at hy0
            rw [@Term.realize_relabel _ _ (pvNatStructure 0),
              show w0 ∘ eSum = Sum.elim u ys by ext x; simp [w0] ]
            exact hy0
          obtain ⟨hwle, hwψ⟩ := hwitSpec w0 ⟨y0, hy0_le, by simpa [w0] using hψ0_y0⟩
          have hwθ : θ₁.Realize u (Fin.snoc ys (witFn w0)) :=
            (hnat_eq u _).mp (by simpa [w0] using hwψ)
          have hwt : witT.realize (Sum.elim u ys) = witFn w0 := by
            simp only [witT, Term.realize, pvNatStructure_funMap, witSym]; rfl
          change (θ'.toFormula.relabel (fun x => eSum1 (Sum.map id Fin.castSucc x))).Realize w
          rw [Formula.realize_relabel, BoundedFormula.realize_toFormula, hcomp, Sum.elim_comp_inl,
            Sum.elim_comp_inr, BoundedFormula.realize_inf, realize_pvLe, hθWit_real, hwt]
          refine ⟨?_, hwθ⟩
          rw [pvNat_relMap_le_hom, pvLangHom_realize_term]
          convert hwle using 1
          rw [@Term.realize_relabel _ _ (pvNatStructure 0)]
          congr 1; ext x; simp [w0]
        have hMsk := tpv_fact (LHom.id (PVLang i)) ((LHom.onTheory_model _ _).mpr hMT)
          skForm hsk_qf hsk_nat (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm)
        rw [(LHom.id (PVLang i)).realize_onFormula, Formula.Realize,
          BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hMsk
        have hpairM : ∀ d : Fin 0 → M, (Sum.elim (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm) d ∘
            fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x))) = Sum.elim v xs := fun _ => by
          ext (a | b) <;> simp
        have hcompM : (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm) ∘
            (fun x => eSum1 (Sum.map id Fin.castSucc x)) = Sum.elim v xs := by
          ext (a | b) <;> simp
        have hMsk' := hMsk ⟨by
            rw [realize_pvLe, Term.realize_relabel, hpairM]
            simpa [Term.realize] using hy,
          by
            change (θ₁.toFormula.relabel eSum1).Realize _
            rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
            convert hθy using 2
            · ext a; simp
            · ext b; simp⟩
        change (θ'.toFormula.relabel
          (fun x => eSum1 (Sum.map id Fin.castSucc x))).Realize _ at hMsk'
        rw [Formula.realize_relabel, BoundedFormula.realize_toFormula, hcompM, Sum.elim_comp_inl,
          Sum.elim_comp_inr, BoundedFormula.realize_inf, realize_pvLe, hθWit_real] at hMsk'
        exact hMsk'
      · rintro ⟨hwle, hθw⟩
        exact ⟨witT.realize (Sum.elim v xs), hwle, hθw⟩
    | @bdAll j0 k0 t ψ0 hψ0 ih =>
      -- Dual of `bdEx`: eliminate `∃ y ≤ t, ¬ψ0` via `prefix_search_sigmaP` on `∼ψ0 ∈ Σ^b_{j0+1}`.
      obtain ⟨θ₁, hθ₁, hs₁⟩ := ih hji
      let eSum : Fin m ⊕ Fin k0 ≃ Fin (m + k0) := finSumFinEquiv
      let eSum1 : Fin m ⊕ Fin (k0 + 1) ≃ Fin (m + (k0 + 1)) := finSumFinEquiv
      have htComp : ComputableInPolyTime
          (fun w : Fin (m + k0) → ℕ =>
            @Term.realize (PVLang 0) ℕ (pvNatStructure 0) (Fin (m + k0)) w (t.relabel eSum))
          (encFinVec encNat (m + k0)) encNat :=
        (pvTerm_computable (t.relabel eSum)).computableInPolyTime
          (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
      have hB_ph : {q : (Fin (m + k0) → ℕ) × ℕ |
          ¬@BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin m) (k0 + 1) ψ0
            (fun a => q.1 (eSum (Sum.inl a)))
            (Fin.snoc (fun b => q.1 (eSum (Sum.inr b))) q.2)} ∈
          SigmaP (j0 + 1) (encPair (encFinVec encNat (m + k0)) encNat) := by
        have hph := compl_mem_SigmaP_of_mem_PiP (isBArith_mem_PH_bounded ψ0 hψ0)
        exact (show PolyTimeReducible _ _ _ _ from
          ⟨_, computableInPolyTime_flat_snoc, fun _ => Iff.rfl⟩).mem_SigmaP hph
      obtain ⟨witFn, hwitComp, hwitSpec⟩ := prefix_search_sigmaP htComp hB_ph
      have hwitI : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) witFn
          (encFinVec encNat (m + k0)) encNat :=
        computableInPolyTimeWithOracle_canonical_of_mem_SigmaP
          (SigmaP_mono hji (canonicalSigmaPOracle_mem_SigmaP (j0 + 1))) hwitComp
      let witSym : PVFunc i (m + k0) := ⟨witFn, hwitI⟩
      let witT : (PVLang i).Term (Fin m ⊕ Fin k0) :=
        Term.func witSym (fun r => Term.var (eSum.symm r))
      let θWit : (PVLang i).BoundedFormula (Fin m) k0 :=
        (θ₁.toFormula.subst (Sum.elim (fun a => Term.var (Sum.inl a))
          (Fin.snoc (fun b => Term.var (Sum.inr b)) witT))).relabel id
      let θ' : (PVLang i).BoundedFormula (Fin m) k0 := pvLe e0i witT (e0i.onTerm t) ⟹ θWit
      have hθ'_qf : θ'.IsQF :=
        (BoundedFormula.IsAtomic.rel _ _).isQF.imp ((isQF_subst (isQF_toFormula hθ₁) _).relabel _)
      refine ⟨θ', hθ'_qf, fun M _ hMT v xs => ?_⟩
      have hθWit_real : ∀ (N : Type) [(PVLang i).Structure N] (u : Fin m → N) (ys : Fin k0 → N),
          θWit.Realize u ys ↔ θ₁.Realize u (Fin.snoc ys (witT.realize (Sum.elim u ys))) := by
        intro N _ u ys
        rw [realize_relabel_id_subst]
        exact iff_of_eq (congrArg₂ (BoundedFormula.Realize θ₁) (by ext a; rfl) (by
          ext b; refine Fin.lastCases (by simp) (fun b' => by simp) b))
      have hlhs : (e0i.onBoundedFormula (bdAll pvId t ψ0)).Realize v xs ↔
          ∀ y : M, Structure.RelMap (e0i.onRelation PVRel.le)
              ![y, (e0i.onTerm t).realize (Sum.elim v xs)] →
            θ₁.Realize v (Fin.snoc xs y) := by
        let _ : (PVLang 0).Structure M := e0i.reduct M
        rw [e0i.realize_onBoundedFormula, realize_bdAll]
        refine forall_congr' fun y => imp_congr ?_
          ((e0i.realize_onBoundedFormula _).symm.trans (hs₁ M v _))
        rw [← e0i.realize_onTerm]; rfl
      rw [hlhs, BoundedFormula.realize_imp, realize_pvLe, hθWit_real]
      constructor
      · intro hall hwle; exact hall _ hwle
      · intro hwit y hy
        let skForm : (PVLang i).Formula (Fin (m + (k0 + 1))) :=
          let yVar : (PVLang i).Term (Fin (m + (k0 + 1)) ⊕ Fin 0) :=
            Term.var (Sum.inl (eSum1 (Sum.inr (Fin.last k0))))
          let tSub := (e0i.onTerm t).relabel (fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x)))
          let θSub : (PVLang i).Formula (Fin (m + (k0 + 1))) :=
            θ₁.toFormula.relabel eSum1
          let θWitSub : (PVLang i).Formula (Fin (m + (k0 + 1))) :=
            θ'.toFormula.relabel (fun x => eSum1 (Sum.map id Fin.castSucc x))
          (pvLe e0i yVar tSub ⊓ θWitSub) ⟹ θSub
        have hsk_qf : skForm.IsQF :=
          ((BoundedFormula.IsAtomic.rel _ _).isQF.inf ((isQF_toFormula hθ'_qf).relabel _)).imp
            ((isQF_toFormula hθ₁).relabel _)
        have hsk_nat : ∀ w : Fin (m + (k0 + 1)) → ℕ,
            @Formula.Realize (PVLang i) ℕ (pvNatStructure i) _ skForm w := by
          intro w
          let _ : (PVLang i).Structure ℕ := pvNatStructure i
          let u : Fin m → ℕ := fun a => w (eSum1 (Sum.inl a))
          let ys : Fin k0 → ℕ := fun b => w (eSum1 (Sum.inr b.castSucc))
          let y0 : ℕ := w (eSum1 (Sum.inr (Fin.last k0)))
          let w0 : Fin (m + k0) → ℕ := Sum.elim u ys ∘ eSum.symm
          have hpair : ∀ d : Fin 0 → ℕ, (Sum.elim w d ∘
              fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x))) = Sum.elim u ys := fun _ => by
            ext (a | b) <;> rfl
          have hcomp : w ∘ (fun x => eSum1 (Sum.map id Fin.castSucc x)) = Sum.elim u ys := by
            ext (a | b) <;> rfl
          have hnat_eq : ∀ (a : Fin m → ℕ) (bs : Fin (k0 + 1) → ℕ),
              @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) _ _ ψ0 a bs ↔
                θ₁.Realize a bs := by
            intro a bs
            have h1 := @hs₁ ℕ (pvNatStructure i) (nat_models_TPV i) a bs
            exact (pvLangHom_realize_boundedFormula (Nat.zero_le i) ψ0 a bs).symm.trans h1
          rw [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf]
          rintro ⟨hy0, hθwit⟩
          by_contra hnot
          have hθ0_not : ¬θ₁.Realize u (Fin.snoc ys y0) := by
            intro hgood; apply hnot
            change (θ₁.toFormula.relabel eSum1).Realize w
            rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
            convert hgood using 2
            · rfl
            · ext b; refine Fin.lastCases (by simp [y0]) (fun _ => by simp [ys]) b
          have hψ0_not : ¬@BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) _ _ ψ0 u
              (Fin.snoc ys y0) := fun h => hθ0_not ((hnat_eq u _).mp h)
          have hy0_le :
              y0 ≤ @Term.realize (PVLang 0) ℕ (pvNatStructure 0) _ w0 (t.relabel eSum) := by
            rw [realize_pvLe, pvNat_relMap_le_hom, Term.realize_relabel, hpair,
              pvLangHom_realize_term] at hy0
            rw [@Term.realize_relabel _ _ (pvNatStructure 0),
              show w0 ∘ eSum = Sum.elim u ys by ext x; simp [w0] ]
            exact hy0
          obtain ⟨hwle, hwnot⟩ := hwitSpec w0 ⟨y0, hy0_le, by simpa [w0] using hψ0_not⟩
          have hwθ_not : ¬θ₁.Realize u (Fin.snoc ys (witFn w0)) := fun h => by
            apply hwnot; simpa [w0] using (hnat_eq u _).mpr h
          have hwt : witT.realize (Sum.elim u ys) = witFn w0 := by
            simp only [witT, Term.realize, pvNatStructure_funMap, witSym]; rfl
          change (θ'.toFormula.relabel
            (fun x => eSum1 (Sum.map id Fin.castSucc x))).Realize w at hθwit
          rw [Formula.realize_relabel, BoundedFormula.realize_toFormula, hcomp, Sum.elim_comp_inl,
            Sum.elim_comp_inr, BoundedFormula.realize_imp, realize_pvLe, hθWit_real, hwt] at hθwit
          have hle_m : Structure.RelMap (e0i.onRelation PVRel.le)
              ![witT.realize (Sum.elim u ys), (e0i.onTerm t).realize (Sum.elim u ys)] := by
            rw [pvNat_relMap_le_hom, hwt, pvLangHom_realize_term]
            convert hwle using 1
            rw [@Term.realize_relabel _ _ (pvNatStructure 0)]
            congr 1; ext x; simp [w0]
          rw [hwt] at hle_m
          exact hwθ_not (hθwit hle_m)
        have hMsk := tpv_fact (LHom.id (PVLang i)) ((LHom.onTheory_model _ _).mpr hMT)
          skForm hsk_qf hsk_nat (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm)
        rw [(LHom.id (PVLang i)).realize_onFormula, Formula.Realize,
          BoundedFormula.realize_imp, BoundedFormula.realize_inf] at hMsk
        have hpairM : ∀ d : Fin 0 → M, (Sum.elim (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm) d ∘
            fun x => Sum.inl (eSum1 (Sum.map id Fin.castSucc x))) = Sum.elim v xs := fun _ => by
          ext (a | b) <;> simp
        have hcompM : (Sum.elim v (Fin.snoc xs y) ∘ eSum1.symm) ∘
            (fun x => eSum1 (Sum.map id Fin.castSucc x)) = Sum.elim v xs := by
          ext (a | b) <;> simp
        have hMsk' := hMsk ⟨by
            rw [realize_pvLe, Term.realize_relabel, hpairM]
            simpa [Term.realize] using hy,
          by
            change (θ'.toFormula.relabel (fun x => eSum1 (Sum.map id Fin.castSucc x))).Realize _
            rw [Formula.realize_relabel, BoundedFormula.realize_toFormula, hcompM,
              Sum.elim_comp_inl, Sum.elim_comp_inr, BoundedFormula.realize_imp, realize_pvLe,
              hθWit_real]
            exact hwit⟩
        change (θ₁.toFormula.relabel eSum1).Realize _ at hMsk'
        rw [Formula.realize_relabel, BoundedFormula.realize_toFormula] at hMsk'
        convert hMsk' using 2
        · ext a; simp
        · ext b; simp
  exact elimGen le_rfl φ hφ

/-- Open induction in `TPV i` via binary search on `[0, x]` in `|x| + 1` steps. -/
theorem TPV_models_ind_of_isQF {i m : ℕ} (θ : (PVLang i).BoundedFormula (Fin m) 1)
    (hθ : θ.IsQF) :
    TPV i ⊨ᵇ indAxiom (pvLangHom (Nat.zero_le i)) θ := by
  let e0i := pvLangHom (Nat.zero_le i)
  let eSum1 : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  let θ0 : (PVLang i).BoundedFormula Empty (m + 1) := packToClosed θ
  obtain ⟨dec, hdec, hdecSpec⟩ := pvQF_decidable_polyTime θ0 (isQF_packToClosed hθ)
  -- Binary search state `(lo, hi)` starting at `(0, x)`: after `|x| + 1` halvings, `lo < x`
  -- satisfies `dec(p, lo) = true ∧ dec(p, lo + 1) = false` whenever `dec(p, 0) ∧ ¬dec(p, x)`.
  let evalDec : (Fin (m + 1) → ℕ) → ℕ → Bool := fun w n =>
    dec (Sum.elim (fun a => w (eSum1 (Sum.inl a))) ![n] ∘ eSum1.symm)
  let stepInner : (Fin (m + 1) → ℕ) → (ℕ × ℕ) → Bool := fun w st =>
    evalDec w ((st.1 + st.2) / 2)
  let stepComb : (Fin (m + 1) → ℕ) → (ℕ × ℕ) → Bool → (ℕ × ℕ) := fun w st midOk =>
    let mid := min ((st.1 + st.2) / 2) (w (eSum1 (Sum.inr 0)))
    if midOk then (mid, st.2) else (st.1, mid)
  let stepCount : (Fin (m + 1) → ℕ) → ℕ := fun w => (w (eSum1 (Sum.inr 0))).size + 1
  have hcount : ComputableInPolyTime stepCount (encFinVec encNat (m + 1)) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.binary_size.comp
        (computableInPolyTime_finVec_apply 0 (eSum1 (Sum.inr 0)))).prod (.const 1))
  have hinit : ComputableInPolyTime (fun w : Fin (m + 1) → ℕ => (0, w (eSum1 (Sum.inr 0))))
      (encFinVec encNat (m + 1)) (encPair encNat encNat) :=
    (ComputableInPolyTime.const 0).prod (computableInPolyTime_finVec_apply 0 (eSum1 (Sum.inr 0)))
  have hinner : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun q : (Fin (m + 1) → ℕ) × (ℕ × ℕ) => stepInner q.1 q.2)
      (encPair (encFinVec encNat (m + 1)) (encPair encNat encNat)) encBool := by
    have hw := ComputableInPolyTime.fst (encFinVec encNat (m + 1)) (encPair encNat encNat)
    have hst := ComputableInPolyTime.snd (encFinVec encNat (m + 1)) (encPair encNat encNat)
    have hmid := ComputableInPolyTime.binary_div.comp
      ((ComputableInPolyTime.binary_add.comp (hst.fst'.prod hst.snd')).prod
        (ComputableInPolyTime.const 2))
    have hpack : ComputableInPolyTime
        (fun q : (Fin (m + 1) → ℕ) × (ℕ × ℕ) =>
          (Sum.elim (fun a => q.1 (eSum1 (Sum.inl a))) ![(q.2.1 + q.2.2) / 2] ∘ eSum1.symm :
            Fin (m + 1) → ℕ))
        (encPair (encFinVec encNat (m + 1)) (encPair encNat encNat))
        (encFinVec encNat (m + 1)) := by
      refine computableInPolyTime_finVec_mk fun r => ?_
      cases hr : eSum1.symm r with
      | inl a =>
        exact ((computableInPolyTime_finVec_apply 0 (eSum1 (Sum.inl a))).comp hw).of_enc_eq
          fun q => congrArg encNat (by simp [hr])
      | inr b =>
        fin_cases b
        exact hmid.of_enc_eq fun q => congrArg encNat (by simp [hr])
    exact hdec.preprocess hpack
  have hcomb : ComputableInPolyTime
      (fun q : ((Fin (m + 1) → ℕ) × (ℕ × ℕ)) × Bool => stepComb q.1.1 q.1.2 q.2)
      (encPair (encPair (encFinVec encNat (m + 1)) (encPair encNat encNat)) encBool)
      (encPair encNat encNat) := by
    have hq1 := ComputableInPolyTime.fst
      (encPair (encFinVec encNat (m + 1)) (encPair encNat encNat)) encBool
    have hst := hq1.snd'
    have hok := ComputableInPolyTime.snd
      (encPair (encFinVec encNat (m + 1)) (encPair encNat encNat)) encBool
    have hraw := ComputableInPolyTime.binary_div.comp
      ((ComputableInPolyTime.binary_add.comp (hst.fst'.prod hst.snd')).prod
        (ComputableInPolyTime.const 2))
    have hx := (computableInPolyTime_finVec_apply 0 (eSum1 (Sum.inr 0))).comp hq1.fst'
    have hmid := ComputableInPolyTime.binary_min' hraw hx
    exact ComputableInPolyTime.ite' hok (hmid.prod hst.snd') (hst.fst'.prod hmid)
  have hgrowthPoly : PolyBounded (fun w => (encFinVec encNat (m + 1) w).length)
      (fun w => 2 * stepCount w) :=
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hcount)).polyBounded
  have hiter := oracle_iterateWith_of_combine_bound
    (A := canonicalSigmaPOracle i) (encA := encFinVec encNat (m + 1))
    (encS := encPair encNat encNat) (encT := encBool)
    (initial := fun w => (0, w (eSum1 (Sum.inr 0))))
    (inner := stepInner) (combine := stepComb)
    hcount hinit hinner hcomb hgrowthPoly
    (fun w st ok => by
      simp only [stepComb, stepCount, length_encPair, encNat_apply, Nat.size_eq_bits_len]
      have hmid_le : (min ((st.1 + st.2) / 2) (w (eSum1 (Sum.inr 0)))).size ≤
          (w (eSum1 (Sum.inr 0))).size :=
        Nat.size_le_size (Nat.min_le_right _ _)
      cases ok <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  let bsearchSym : PVFunc i (m + 1) :=
    ⟨fun w => (iterFun (stepCount w) (fun st => stepComb w st (stepInner w st))
      (0, w (eSum1 (Sum.inr 0)))).1,
      hiter.map (ComputableInPolyTime.fst encNat encNat)⟩
  -- Transfer the binary-search transition invariant as a universal sentence in `TPV i`.
  let bT : (PVLang i).Term (Fin (m + 1)) := Term.func bsearchSym (fun r => Term.var r)
  let xT : (PVLang i).Term (Fin (m + 1)) := Term.var (eSum1 (Sum.inr 0))
  let θAt : (PVLang i).Term (Fin (m + 1)) → (PVLang i).Formula (Fin (m + 1)) := fun s =>
    θ.toFormula.subst (Sum.elim (fun a => Term.var (eSum1 (Sum.inl a))) (fun _ => s))
  let bsearchForm : (PVLang i).Formula (Fin (m + 1)) :=
    (θAt (pvZeroT e0i) ⊓ ∼(θAt xT)) ⟹
      (pvLt e0i (bT.relabel Sum.inl) (xT.relabel Sum.inl) ⊓
        θAt bT ⊓ ∼(θAt (pvSuccT e0i bT)))
  have hbs_qf : bsearchForm.IsQF :=
    ((isQF_subst (isQF_toFormula hθ) _).inf (isQF_subst (isQF_toFormula hθ) _).not).imp
      ((((BoundedFormula.IsAtomic.rel _ _).isQF.inf
          (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
        (isQF_subst (isQF_toFormula hθ) _)).inf (isQF_subst (isQF_toFormula hθ) _).not)
  have hbs_nat : ∀ w : Fin (m + 1) → ℕ,
      @Formula.Realize (PVLang i) ℕ (pvNatStructure i) _ bsearchForm w := by
    intro w
    let _ : (PVLang i).Structure ℕ := pvNatStructure i
    let p : Fin m → ℕ := fun a => w (eSum1 (Sum.inl a))
    let x : ℕ := w (eSum1 (Sum.inr 0))
    have hθAt : ∀ s : (PVLang i).Term (Fin (m + 1)),
        (θAt s).Realize w ↔ θ.Realize p ![s.realize w] := by
      intro s
      rw [Formula.Realize, BoundedFormula.realize_subst]
      change Formula.Realize θ.toFormula _ ↔ _
      rw [BoundedFormula.realize_toFormula]
      have hsub : (fun a : Fin m ⊕ Fin 1 =>
          Term.realize w (Sum.elim (fun a => Term.var (eSum1 (Sum.inl a))) (fun _ => s) a)) =
          Sum.elim p ![s.realize w] := by
        ext (a | b)
        · rfl
        · fin_cases b; rfl
      rw [hsub, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hdec_iff : ∀ n : ℕ, evalDec w n = true ↔ θ.Realize p ![n] := fun n =>
      (hdecSpec _).trans (realize_packToClosed θ p ![n])
    have hzero : (pvZeroT e0i).realize w = 0 := by
      rw [realize_pvZeroT, pvNat_funMap_hom]
      exact pvZero_fn 0 ![]
    rw [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_pvLt]
    rintro ⟨h0, hnx⟩
    change (θAt (pvZeroT e0i)).Realize w at h0
    change ¬(θAt xT).Realize w at hnx
    rw [hθAt, hzero] at h0
    rw [hθAt] at hnx
    have hd0 : evalDec w 0 = true := (hdec_iff 0).mpr h0
    have hdx : evalDec w x = false := by
      cases hx : evalDec w x with
      | false => rfl
      | true => exact absurd ((hdec_iff x).mp hx) hnx
    have hxpos : 0 < x := by
      by_contra h0'; have hx0 : x = 0 := by omega
      rw [hx0, hd0] at hdx; cases hdx
    have hinv : ∀ t : ℕ,
        let st := iterFun t (fun st => stepComb w st (stepInner w st)) (0, x)
        st.1 < st.2 ∧ st.2 ≤ x ∧ evalDec w st.1 = true ∧ evalDec w st.2 = false ∧
          (st.2 - st.1 - 1) * 2 ^ t ≤ x := by
      intro t
      induction t with
      | zero =>
        dsimp only
        rw [iterFun_zero]
        exact ⟨hxpos, le_rfl, hd0, hdx, by omega⟩
      | succ t ih =>
        obtain ⟨hlt, hle, h1, h2, hgap⟩ := ih
        dsimp only
        rw [iterFun_succ]
        set st := iterFun t (fun st => stepComb w st (stepInner w st)) (0, x)
        set mid := (st.1 + st.2) / 2
        have hmin : min mid x = mid := Nat.min_eq_left (by omega)
        by_cases hmid : evalDec w mid = true
        · simp only [stepComb, stepInner, show w (eSum1 (Sum.inr 0)) = x from rfl,
            show (st.1 + st.2) / 2 = mid from rfl, hmin, hmid, ↓reduceIte]
          have hmid_lt : mid < st.2 := by omega
          have hgap' : 2 * (st.2 - mid - 1) ≤ st.2 - st.1 - 1 := by omega
          refine ⟨hmid_lt, hle, trivial, h2, ?_⟩
          rw [pow_succ, Nat.mul_comm (2 ^ t) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]
          exact (Nat.mul_le_mul_right (2 ^ t) hgap').trans hgap
        · have hmidf : evalDec w mid = false := Bool.eq_false_iff.mpr hmid
          simp only [stepComb, stepInner, show w (eSum1 (Sum.inr 0)) = x from rfl,
            show (st.1 + st.2) / 2 = mid from rfl, hmin, hmidf, Bool.false_eq_true, ↓reduceIte]
          by_cases hstep1 : st.1 + 1 = st.2
          · have hmid_eq : mid = st.1 := by omega
            rw [hmid_eq, h1] at hmidf; cases hmidf
          · have hlt' : st.1 < mid := by omega
            have hgap' : 2 * (mid - st.1 - 1) ≤ st.2 - st.1 - 1 := by omega
            refine ⟨hlt', by omega, h1, trivial, ?_⟩
            rw [pow_succ, Nat.mul_comm (2 ^ t) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]
            exact (Nat.mul_le_mul_right (2 ^ t) hgap').trans hgap
    obtain ⟨hlt, hle, h1, h2, hgap⟩ := hinv (x.size + 1)
    set st := iterFun (x.size + 1) (fun st => stepComb w st (stepInner w st)) (0, x)
    have hpow : x < 2 ^ (x.size + 1) := lt_trans (Nat.lt_size_self x)
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self x.size))
    have hdiff : st.2 - st.1 - 1 = 0 := by
      by_contra hne
      have hge1 : 1 ≤ st.2 - st.1 - 1 := by omega
      have hle2 : 2 ^ (x.size + 1) ≤ (st.2 - st.1 - 1) * 2 ^ (x.size + 1) :=
        Nat.le_mul_of_pos_left _ hge1
      omega
    have hst2_eq : st.2 = st.1 + 1 := by omega
    have hbT_eq : bT.realize w = st.1 := by
      simp only [bT, Term.realize, pvNatStructure_funMap, bsearchSym]; rfl
    have hsucc_eq : (pvSuccT e0i bT).realize w = st.1 + 1 := by
      rw [realize_pvSuccT, hbT_eq, pvNat_funMap_hom]
      exact pvSucc_fn 0 ![st.1]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Term.realize_relabel, Term.realize_relabel, pvNat_relMap_le_hom]
      change bT.realize w ≤ x
      rw [hbT_eq]; omega
    · rw [Term.realize_relabel, Term.realize_relabel]
      change bT.realize w ≠ x
      rw [hbT_eq]; omega
    · change (θAt bT).Realize w
      rw [hθAt, hbT_eq]; exact (hdec_iff st.1).mp h1
    · change ¬(θAt (pvSuccT e0i bT)).Realize w
      rw [hθAt, hsucc_eq]
      intro hsucc
      have htrue := (hdec_iff (st.1 + 1)).mpr hsucc
      rw [← hst2_eq, h2] at htrue; cases htrue
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_indAxiom]
  intro p x ⟨h0, hstep⟩
  by_contra hnx
  have hM := tpv_fact (LHom.id (PVLang i)) ((LHom.onTheory_model _ _).mpr M.is_model)
    bsearchForm hbs_qf hbs_nat (Sum.elim p ![x] ∘ eSum1.symm)
  rw [(LHom.id (PVLang i)).realize_onFormula, Formula.Realize,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_pvLt] at hM
  have hθAtM : ∀ s : (PVLang i).Term (Fin (m + 1)),
      (θAt s).Realize (Sum.elim p ![x] ∘ eSum1.symm) ↔
        θ.Realize p ![s.realize (Sum.elim p ![x] ∘ eSum1.symm)] := by
    intro s
    rw [Formula.Realize, BoundedFormula.realize_subst]
    change Formula.Realize θ.toFormula _ ↔ _
    rw [BoundedFormula.realize_toFormula]
    have hsub : (fun a : Fin m ⊕ Fin 1 =>
        Term.realize (Sum.elim p ![x] ∘ eSum1.symm)
          (Sum.elim (fun a => Term.var (eSum1 (Sum.inl a))) (fun _ => s) a)) =
        Sum.elim p ![s.realize (Sum.elim p ![x] ∘ eSum1.symm)] := by
      ext (a | b)
      · simp
      · fin_cases b; rfl
    rw [hsub, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hres := hM ⟨by
      change (θAt (pvZeroT e0i)).Realize _
      rw [hθAtM, realize_pvZeroT]; exact h0,
    by
      change ¬(θAt xT).Realize _
      rw [hθAtM]; simpa [xT, Term.realize] using hnx⟩
  obtain ⟨⟨hblt, hθb⟩, hθbs⟩ := hres
  change (θAt bT).Realize _ at hθb
  change ¬(θAt (pvSuccT e0i bT)).Realize _ at hθbs
  rw [hθAtM] at hθb
  rw [hθAtM] at hθbs
  have hblt' : Structure.RelMap (e0i.onRelation PVRel.le)
      ![bT.realize (Sum.elim p ![x] ∘ eSum1.symm), x] ∧
      bT.realize (Sum.elim p ![x] ∘ eSum1.symm) ≠ x := by
    simpa [xT, Term.realize, Term.realize_relabel] using hblt
  exact hθbs (by
    rw [realize_pvSuccT]
    exact hstep _ hblt' hθb)

/-- Every axiom of `T^i_2` is modeled by `TPV i` (along `pvLangHom (Nat.zero_le i)`). -/
theorem T2_subset_TPV (i : ℕ) :
    ∀ σ ∈ T2 i, TPV i ⊨ᵇ (pvLangHom (Nat.zero_le i)).onSentence σ := by
  let e0i := pvLangHom (Nat.zero_le i)
  intro σ hσ
  rcases hσ with htpv | ⟨m, φ, hφ, rfl⟩
  · rw [Theory.models_sentence_iff]
    intro M
    exact M.is_model.realize_of_mem _ (pvLangHom_onTheory_TPV_subset (Nat.zero_le i) ⟨σ, htpv, rfl⟩)
  · obtain ⟨θ, hθ, hEq⟩ := pv_elim_sigmaB_piB (i := i) φ hφ
    have hindθ := TPV_models_ind_of_isQF θ hθ
    rw [Theory.models_sentence_iff] at hindθ ⊢
    intro M
    have hMθ := (realize_indAxiom e0i θ).mp (hindθ M)
    let _ : (PVLang 0).Structure M.Carrier := e0i.reduct M.Carrier
    have hred := LHom.realize_onSentence (φ := e0i) (M := M.Carrier) (indAxiom pvId φ)
    rw [show (M ⊨ e0i.onSentence (indAxiom pvId φ)) ↔
        Sentence.Realize (M := M.Carrier) (e0i.onSentence (indAxiom pvId φ)) from Iff.rfl,
      hred, realize_indAxiom pvId φ]
    intro p x ⟨h0, hstep⟩
    have heqM : ∀ n : M.Carrier, φ.Realize (M := M.Carrier) p ![n] ↔
        θ.Realize (M := M.Carrier) p ![n] := fun n =>
      (LHom.realize_onBoundedFormula (φ := e0i) (M := M.Carrier) φ (v := p) (xs := ![n])).symm.trans
        (hEq M.Carrier p ![n])
    exact (heqM x).mpr (hMθ p x ⟨(heqM _).mp h0, fun n hn hfn =>
      (heqM _).mp (hstep n hn ((heqM n).mpr hfn))⟩)

/-- Every axiom of `S^i_2` is modeled by `T^i_2`. -/
theorem S2_subset_T2 (i : ℕ) : ∀ σ ∈ S2 i, T2 i ⊨ᵇ σ := by
  intro σ hσ
  rcases hσ with htpv | ⟨m, φ, hφ, rfl⟩
  · rw [Theory.models_sentence_iff]; intro M; exact M.is_model.realize_of_mem _ (Or.inl htpv)
  · rw [Theory.models_sentence_iff]; intro M
    have hind : M ⊨ indAxiom pvId φ :=
      M.is_model.realize_of_mem _ (Or.inr ⟨m, φ, hφ, rfl⟩)
    rw [realize_indAxiom] at hind
    rw [realize_lindBAxiom]
    intro p x
    dsimp only
    intro ⟨h0, hstep⟩
    have hid : Structure.funMap (pvId.onFunction (pvIdFn 0))
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] =
        Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] := by
      have hM0 : M ⊨ pvId.onTheory (TPV 0) :=
        (LHom.onTheory_model pvId (TPV 0)).mpr (Theory.Model.mono M.is_model Set.subset_union_left)
      have h := (pvId.realize_onFormula (M := M) _).mp (tpv_fact pvId hM0
        (pvFuncT pvId (pvIdFn 0) ![Term.var (Sum.inl 0)] =' Term.var (Sum.inl 0))
        (BoundedFormula.IsAtomic.equal _ _).isQF
        (fun v => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          rw [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1,
            show pvId.onFunction (pvIdFn 0) = pvIdFn 0 from rfl, pvNatStructure_funMap]
          exact pvIdFn_fn 0 ![v 0])
        ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ])
      rw [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1] at h
      exact h
    rw [hid] at hstep ⊢
    exact hind p (Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x]) ⟨h0, hstep⟩

end Papers.arxiv_2602_19934
