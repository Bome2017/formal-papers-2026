module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29119.LayeredCircuits
import Mathlib.Tactic

/-!
# Complex-Entry-Preserving Layered Circuits and Real Embedding

This module formalizes the complex-entry-preserving layered block-linear circuit model
(`ComplexBlockLayer`, `ComplexLayeredCircuit`), its fan-in row-support bound
(`ComplexLayeredCircuit.rowSupport_card_le_pow`), and the canonical real-packed embedding
(`ComplexLayeredCircuit.toRealCircuit`) into real `LayeredCircuit` via `complexToRealMatrix`, from
Sections 3.1 and 4 of Franchino, Moliner, and Välimäki (arXiv:2609.29119v1) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_29119.MonomialWiring.evalComplex`,
  `Papers.arxiv_2609_29119.MonomialWiring.toComplexMatrix`,
  `Papers.arxiv_2609_29119.MonomialWiring.toRealWiring`: complex action and real-packed embedding
  of `MonomialWiring`.
* `Papers.arxiv_2609_29119.ComplexBlockLayer`,
  `Papers.arxiv_2609_29119.ComplexLayeredCircuit`,
  `Papers.arxiv_2609_29119.ComplexLayeredCircuit.rowSupport_card_le_pow`: complex block-linear
  layers and sequential circuits with exact matrix semantics and `≤ r ^ d` fan-in bound.
* `Papers.arxiv_2609_29119.ComplexLayeredCircuit.toRealCircuit`,
  `Papers.arxiv_2609_29119.ComplexLayeredCircuit.toRealCircuit_depth`,
  `Papers.arxiv_2609_29119.ComplexLayeredCircuit.toRealCircuit_width_le`,
  `Papers.arxiv_2609_29119.ComplexLayeredCircuit.toRealCircuit_eval`: canonical embedding of
  complex layered circuits into real-packed `LayeredCircuit` preserving depth and evaluation.

## Source correspondence

* Section 3.1 (lines 358–361) & Section 4 (lines 494–498) ↔ `ComplexBlockLayer`,
  `ComplexLayeredCircuit`, `ComplexLayeredCircuit.rowSupport_card_le_pow`,
  `ComplexLayeredCircuit.toRealCircuit`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 1. Complex Action and Real Embedding of `MonomialWiring` -/

private def evalSignedOpt {α β : Type*} [Zero β] [Neg β] (o : Option (α × Bool))
    (x : α → β) : β :=
  match o with | none => 0 | some (a, false) => x a | some (a, true) => -x a

private lemma evalSignedOpt_map {α α' R : Type*} [Zero R] [Neg R]
    (o : Option (α × Bool)) (e : α → α') (x : α' → R) :
    evalSignedOpt (o.map fun p ↦ (e p.1, p.2)) x = evalSignedOpt o (fun a ↦ x (e a)) := by
  cases o with | none => rfl | some p => rcases p with ⟨a, s⟩; cases s <;> rfl

private lemma unpackSignal_symm_apply {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (b : Fin 2) :
    unpackSignal z ((unpackIndexEquiv n).symm (i, b)) =
      if b.val = 0 then (z i).re else (z i).im := by
  have hb := b.isLt; rw [unpackSignal_def]
  have hmod : ((unpackIndexEquiv n).symm (i, b)).val % 2 = b.val := by
    rw [unpackIndexEquiv_symm_val]; dsimp only; omega
  have hdiv : ((unpackIndexEquiv n).symm (i, b)).val / 2 = i.val := by
    rw [unpackIndexEquiv_symm_val]; dsimp only; omega
  simp only [hmod]; split_ifs <;> exact congrArg _ (congrArg z (Fin.ext hdiv))

/-- Complex action of a non-duplicating `MonomialWiring` on a complex vector `z : Fin n → ℂ`. -/
def MonomialWiring.evalComplex {n m : ℕ} (w : MonomialWiring n m) (z : Fin n → ℂ)
    (j : Fin m) : ℂ := evalSignedOpt (w.src j) z

/-- Complex matrix representing a `MonomialWiring`. -/
def MonomialWiring.toComplexMatrix {n m : ℕ} (w : MonomialWiring n m) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun j i ↦ match w.src j with
    | none => 0
    | some (i', s) => if i = i' then (if s then -1 else 1) else 0

theorem MonomialWiring.evalComplex_eq_mulVec {n m : ℕ} (w : MonomialWiring n m)
    (z : Fin n → ℂ) : w.evalComplex z = w.toComplexMatrix.mulVec z := by
  ext j; dsimp [evalComplex, toComplexMatrix, evalSignedOpt, Matrix.mulVec, dotProduct]
  cases w.src j with | none => simp | some p => rcases p with ⟨i', s⟩; cases s <;> simp

theorem MonomialWiring.rowSupport_card_le {n m : ℕ} (w : MonomialWiring n m) (j : Fin m) :
    (Finset.univ.filter fun i : Fin n ↦ w.toComplexMatrix j i ≠ 0).card ≤ 1 := by
  cases h : w.src j with
  | none =>
    have hempty : (Finset.univ.filter fun i : Fin n ↦ w.toComplexMatrix j i ≠ 0) = ∅ := by
      ext i; simp [toComplexMatrix, h]
    simp [hempty]
  | some p =>
    rcases p with ⟨i', s⟩
    refine le_trans (Finset.card_le_card (t := {i'}) ?_) (by simp)
    intro i hi; have hne0 := (Finset.mem_filter.mp hi).2
    simp only [toComplexMatrix, Matrix.of_apply, h] at hne0
    simp only [Finset.mem_singleton]; by_contra hne; exact hne0 (by simp [hne])

private lemma evalComplex_eq_mk {n m : ℕ} (w : MonomialWiring n m) (z : Fin n → ℂ) (j : Fin m) :
    w.evalComplex z j = ⟨w.eval (fun i ↦ (z i).re) j, w.eval (fun i ↦ (z i).im) j⟩ := by
  rw [MonomialWiring.evalComplex, congrFun (MonomialWiring.eval_def w _) j,
    congrFun (MonomialWiring.eval_def w _) j]
  cases w.src j with | none => rfl | some p => rcases p with ⟨i, s⟩; cases s <;> rfl

@[simp] theorem MonomialWiring.evalComplex_id {n : ℕ} (z : Fin n → ℂ) :
    (MonomialWiring.id n).evalComplex z = z := by
  ext j; rw [evalComplex_eq_mk, MonomialWiring.eval_id, MonomialWiring.eval_id]

@[simp] theorem MonomialWiring.evalComplex_ofEquiv {n m : ℕ} (e : Fin m ≃ Fin n)
    (z : Fin n → ℂ) (j : Fin m) : (MonomialWiring.ofEquiv e).evalComplex z j = z (e j) := by
  rw [evalComplex_eq_mk, MonomialWiring.eval_ofEquiv, MonomialWiring.eval_ofEquiv]

@[simp] theorem MonomialWiring.evalComplex_comp {n k m : ℕ} (w₂ : MonomialWiring k m)
    (w₁ : MonomialWiring n k) (z : Fin n → ℂ) :
    (w₂.comp w₁).evalComplex z = w₂.evalComplex (w₁.evalComplex z) := by
  ext j
  rw [evalComplex_eq_mk, MonomialWiring.eval_comp, MonomialWiring.eval_comp, evalComplex_eq_mk]
  have hre : (fun i ↦ (w₁.evalComplex z i).re) = w₁.eval (fun i ↦ (z i).re) :=
    funext fun i ↦ congrArg Complex.re (evalComplex_eq_mk w₁ z i)
  have him : (fun i ↦ (w₁.evalComplex z i).im) = w₁.eval (fun i ↦ (z i).im) :=
    funext fun i ↦ congrArg Complex.im (evalComplex_eq_mk w₁ z i)
  rw [hre, him]

/-- Real-packed embedding of a complex `MonomialWiring n m` into `MonomialWiring (2 * n) (2 * m)`,
duplicating each complex wire onto its real and imaginary coordinate lanes. -/
def MonomialWiring.toRealWiring {n m : ℕ} (w : MonomialWiring n m) :
    MonomialWiring (2 * n) (2 * m) where
  src j :=
    let p := unpackIndexEquiv m j
    (w.src p.1).map fun q ↦ ((unpackIndexEquiv n).symm (q.1, p.2), q.2)
  noDup j₁ j₂ i s₁ s₂ h₁ h₂ := by
    apply (unpackIndexEquiv m).injective
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨a₁, t₁, hw₁, hi₁, _⟩; rcases h₂ with ⟨a₂, t₂, hw₂, hi₂, _⟩
    have hp := (unpackIndexEquiv n).symm.injective (hi₁.trans hi₂.symm)
    have ha : a₁ = a₂ := (Prod.mk.inj hp).1; subst ha
    exact Prod.ext (w.noDup _ _ a₁ t₁ t₂ hw₁ hw₂) (Prod.mk.inj hp).2

theorem MonomialWiring.eval_toRealWiring {n m : ℕ} (w : MonomialWiring n m) (z : Fin n → ℂ) :
    w.toRealWiring.eval (unpackSignal z) = unpackSignal (w.evalComplex z) := by
  ext j
  have hj := ((unpackIndexEquiv m).symm_apply_apply j).symm
  rw [congrFun (MonomialWiring.eval_def w.toRealWiring (unpackSignal z)) j]
  dsimp only [toRealWiring]
  conv_rhs => rw [hj, unpackSignal_symm_apply]
  cases h : w.src (unpackIndexEquiv m j).1 with
  | none => simp [evalComplex, evalSignedOpt, h]
  | some q =>
    rcases q with ⟨a, s⟩
    cases s with
    | false => simp [evalComplex, evalSignedOpt, h, unpackSignal_symm_apply]
    | true => simp [evalComplex, evalSignedOpt, h, unpackSignal_symm_apply]; split_ifs <;> rfl

/-! ### 2. Complex Block Layers and Real Embedding -/

/-- A single parallel layer of independent complex linear blocks with complex-entry-preserving
non-duplicating wiring. -/
structure ComplexBlockLayer (n m : ℕ) where
  /-- Number of independent complex blocks. -/
  numBlocks : ℕ
  /-- Complex input dimension (radix) of each block. -/
  inDim : Fin numBlocks → ℕ
  /-- Complex output dimension of each block. -/
  outDim : Fin numBlocks → ℕ
  /-- Complex linear matrix of each block. -/
  mat : (b : Fin numBlocks) → Matrix (Fin (outDim b)) (Fin (inDim b)) ℂ
  /-- Non-duplicating complex input wiring. -/
  inSrc : (Σ b : Fin numBlocks, Fin (inDim b)) → Option (Fin n × Bool)
  /-- Non-duplication of complex inputs across all block inputs. -/
  inNoDup : ∀ p₁ p₂ i s₁ s₂, inSrc p₁ = some (i, s₁) → inSrc p₂ = some (i, s₂) → p₁ = p₂
  /-- Non-duplicating complex output wiring. -/
  outSrc : Fin m → Option ((Σ b : Fin numBlocks, Fin (outDim b)) × Bool)
  /-- Non-duplication of block outputs across layer outputs. -/
  outNoDup : ∀ j₁ j₂ p s₁ s₂, outSrc j₁ = some (p, s₁) → outSrc j₂ = some (p, s₂) → j₁ = j₂

/-- Maximum complex block input dimension (radix) across all blocks in a `ComplexBlockLayer`. -/
def ComplexBlockLayer.maxRadix {n m : ℕ} (L : ComplexBlockLayer n m) : ℕ :=
  Finset.sup Finset.univ fun b ↦ L.inDim b

/-- Maximum complex block input or output dimension across all blocks in a `ComplexBlockLayer`. -/
def ComplexBlockLayer.maxWidth {n m : ℕ} (L : ComplexBlockLayer n m) : ℕ :=
  Finset.sup Finset.univ fun b ↦ max (L.inDim b) (L.outDim b)

theorem ComplexBlockLayer.maxWidth_def {n m : ℕ} (L : ComplexBlockLayer n m) :
    L.maxWidth = Finset.sup Finset.univ fun b ↦ max (L.inDim b) (L.outDim b) := by rfl

/-- The maximum input radix of a `ComplexBlockLayer` is bounded by its maximum block width. -/
theorem ComplexBlockLayer.maxRadix_le_maxWidth {n m : ℕ} (L : ComplexBlockLayer n m) :
    L.maxRadix ≤ L.maxWidth :=
  Finset.sup_le fun b _ ↦ le_trans (le_max_left _ _)
    (Finset.le_sup (f := fun b ↦ max (L.inDim b) (L.outDim b)) (Finset.mem_univ b))

/-- Complex input vector routed to block `b` of a `ComplexBlockLayer`. -/
def ComplexBlockLayer.blockInput {n m : ℕ} (L : ComplexBlockLayer n m) (z : Fin n → ℂ)
    (b : Fin L.numBlocks) (k : Fin (L.inDim b)) : ℂ := evalSignedOpt (L.inSrc ⟨b, k⟩) z

/-- Complex output vector produced by block `b` of a `ComplexBlockLayer`. -/
def ComplexBlockLayer.blockOutput {n m : ℕ} (L : ComplexBlockLayer n m) (z : Fin n → ℂ)
    (b : Fin L.numBlocks) : Fin (L.outDim b) → ℂ := (L.mat b).mulVec (L.blockInput z b)

/-- Evaluation of a `ComplexBlockLayer` on a complex vector `z : Fin n → ℂ`. -/
def ComplexBlockLayer.eval {n m : ℕ} (L : ComplexBlockLayer n m) (z : Fin n → ℂ)
    (i : Fin m) : ℂ := evalSignedOpt (L.outSrc i) (fun p ↦ L.blockOutput z p.1 p.2)

theorem ComplexBlockLayer.blockInput_def {n m : ℕ} (L : ComplexBlockLayer n m) (z : Fin n → ℂ)
    (b : Fin L.numBlocks) (k : Fin (L.inDim b)) :
    L.blockInput z b k = match L.inSrc ⟨b, k⟩ with
      | none => 0 | some (i, false) => z i | some (i, true) => -z i := by
  dsimp only [blockInput, evalSignedOpt]
  cases L.inSrc ⟨b, k⟩ with | none => rfl | some p => rcases p with ⟨i, s⟩; cases s <;> rfl

theorem ComplexBlockLayer.blockOutput_def {n m : ℕ} (L : ComplexBlockLayer n m) (z : Fin n → ℂ)
    (b : Fin L.numBlocks) : L.blockOutput z b = (L.mat b).mulVec (L.blockInput z b) := by rfl

theorem ComplexBlockLayer.eval_def {n m : ℕ} (L : ComplexBlockLayer n m) (z : Fin n → ℂ)
    (i : Fin m) : L.eval z i = match L.outSrc i with
      | none => 0
      | some (p, false) => L.blockOutput z p.1 p.2
      | some (p, true) => -L.blockOutput z p.1 p.2 := by
  dsimp only [eval, evalSignedOpt]
  cases L.outSrc i with | none => rfl | some q => rcases q with ⟨p, s⟩; cases s <;> rfl

/-- Complex matrix representation of a `ComplexBlockLayer`. -/
def ComplexBlockLayer.toMatrix {n m : ℕ} (L : ComplexBlockLayer n m) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ match L.outSrc i with
    | none => 0
    | some (⟨b, r⟩, sOut) =>
      (if sOut then (-1 : ℂ) else 1) * ∑ k : Fin (L.inDim b),
        match L.inSrc ⟨b, k⟩ with
        | none => 0
        | some (j', sIn) => if j = j' then L.mat b r k * (if sIn then (-1 : ℂ) else 1) else 0

/-- Every `ComplexBlockLayer` acts as left multiplication by its complex matrix `L.toMatrix`. -/
theorem ComplexBlockLayer.eval_eq_mulVec {n m : ℕ} (L : ComplexBlockLayer n m) (z : Fin n → ℂ) :
    L.eval z = L.toMatrix.mulVec z := by
  ext i; dsimp [eval, toMatrix, evalSignedOpt, Matrix.mulVec, dotProduct]
  cases L.outSrc i with
  | none => simp
  | some p =>
    rcases p with ⟨⟨b, r⟩, sOut⟩
    dsimp [blockOutput, blockInput, evalSignedOpt, Matrix.mulVec, dotProduct]
    have hsum :
        (∑ j : Fin n, ((if sOut then (-1 : ℂ) else 1) * ∑ k : Fin (L.inDim b),
            match L.inSrc ⟨b, k⟩ with
            | none => 0
            | some (j', sIn) =>
              if j = j' then L.mat b r k * (if sIn then (-1 : ℂ) else 1) else 0) * z j) =
        (if sOut then (-1 : ℂ) else 1) * ∑ k : Fin (L.inDim b), L.mat b r k *
          match L.inSrc ⟨b, k⟩ with
          | none => 0 | some (j', false) => z j' | some (j', true) => -z j' := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases L.inSrc ⟨b, k⟩ with
      | none => simp | some q => rcases q with ⟨j', sIn⟩; cases sIn <;> simp
    rw [hsum]
    cases sOut <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, neg_inj] <;>
      refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
      cases L.inSrc ⟨b, k⟩ with
      | none => rfl | some q => rcases q with ⟨j', sIn⟩; cases sIn <;> rfl

/-- Every row of `L.toMatrix` has at most `L.maxRadix` nonzero entries. -/
theorem ComplexBlockLayer.rowSupport_card_le {n m : ℕ} (L : ComplexBlockLayer n m) (i : Fin m) :
    (Finset.univ.filter fun j : Fin n ↦ L.toMatrix i j ≠ 0).card ≤ L.maxRadix := by
  cases h : L.outSrc i with
  | none =>
    have hempty : (Finset.univ.filter fun j : Fin n ↦ L.toMatrix i j ≠ 0) = ∅ := by
      ext j; simp [toMatrix, h]
    simp [hempty]
  | some p =>
    rcases p with ⟨⟨b, r⟩, sOut⟩
    let S : Finset (Fin n) := Finset.univ.biUnion fun k : Fin (L.inDim b) ↦
      match L.inSrc ⟨b, k⟩ with | none => ∅ | some (j', _) => {j'}
    have hsub : (Finset.univ.filter fun j : Fin n ↦ L.toMatrix i j ≠ 0) ⊆ S := by
      intro j hj; have hne0 := (Finset.mem_filter.mp hj).2
      simp only [toMatrix, Matrix.of_apply, h] at hne0
      have hsum_ne : (∑ k : Fin (L.inDim b), match L.inSrc ⟨b, k⟩ with
          | none => (0 : ℂ)
          | some (j', sIn) =>
            if j = j' then L.mat b r k * (if sIn then (-1 : ℂ) else 1) else 0) ≠ 0 :=
        fun hz ↦ hne0 (by rw [hz, mul_zero])
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and]; refine ⟨k, ?_⟩
      cases hin : L.inSrc ⟨b, k⟩ with
      | none => simp [hin] at hk
      | some q =>
        rcases q with ⟨j', sIn⟩; simp only [hin] at hk ⊢; simp only [Finset.mem_singleton]
        by_contra hne; exact hk (by simp [hne])
    have hcard : S.card ≤ L.inDim b := by
      refine le_trans Finset.card_biUnion_le ?_
      have hle : (∑ k : Fin (L.inDim b), (match L.inSrc ⟨b, k⟩ with
          | none => (∅ : Finset (Fin n)) | some (j', _) => {j'}).card) ≤
          ∑ _k : Fin (L.inDim b), 1 :=
        Finset.sum_le_sum fun k _ ↦ by cases L.inSrc ⟨b, k⟩ <;> simp
      simpa using hle
    exact le_trans (Finset.card_le_card hsub)
      (le_trans hcard (Finset.le_sup (f := L.inDim) (Finset.mem_univ b)))

/-- Precompose a `ComplexBlockLayer` with an input permutation equivalence. -/
def ComplexBlockLayer.precompEquiv {n k m : ℕ} (e : Fin k ≃ Fin n)
    (L : ComplexBlockLayer k m) : ComplexBlockLayer n m where
  numBlocks := L.numBlocks; inDim := L.inDim; outDim := L.outDim; mat := L.mat
  inSrc p := (L.inSrc p).map fun q ↦ (e q.1, q.2)
  inNoDup p₁ p₂ _ _ _ h₁ h₂ := by
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨i₁, t₁, hw₁, hi₁, _⟩; rcases h₂ with ⟨i₂, t₂, hw₂, hi₂, _⟩
    have hi : i₁ = i₂ := e.injective (hi₁.trans hi₂.symm); subst hi
    exact L.inNoDup p₁ p₂ i₁ t₁ t₂ hw₁ hw₂
  outSrc := L.outSrc; outNoDup := L.outNoDup

@[simp] theorem ComplexBlockLayer.maxWidth_precompEquiv {n k m : ℕ} (e : Fin k ≃ Fin n)
    (L : ComplexBlockLayer k m) : (L.precompEquiv e).maxWidth = L.maxWidth := by rfl

@[simp] theorem ComplexBlockLayer.eval_precompEquiv {n k m : ℕ} (e : Fin k ≃ Fin n)
    (L : ComplexBlockLayer k m) (z : Fin n → ℂ) :
    (L.precompEquiv e).eval z = L.eval (fun i ↦ z (e i)) := by
  have hbo : ∀ b, (L.precompEquiv e).blockOutput z b = L.blockOutput (fun i ↦ z (e i)) b :=
    fun b ↦ congrArg (L.mat b).mulVec (funext fun idx ↦ evalSignedOpt_map (L.inSrc ⟨b, idx⟩) e z)
  ext j
  change evalSignedOpt (L.outSrc j) (fun p ↦ (L.precompEquiv e).blockOutput z p.1 p.2) =
    evalSignedOpt (L.outSrc j) (fun p ↦ L.blockOutput (fun i ↦ z (e i)) p.1 p.2)
  have hfn : (fun p : Σ b : Fin L.numBlocks, Fin (L.outDim b) ↦
      (L.precompEquiv e).blockOutput z p.1 p.2) =
      fun p ↦ L.blockOutput (fun i ↦ z (e i)) p.1 p.2 := funext fun p ↦ congrFun (hbo p.1) p.2
  rw [hfn]

/-- Canonical embedding of a `ComplexBlockLayer` into a real-packed `BlockLayer` via
`complexToRealMatrix`, doubling each block's input and output dimensions. -/
def ComplexBlockLayer.toRealLayer {n m : ℕ} (L : ComplexBlockLayer n m) :
    BlockLayer (2 * n) (2 * m) where
  numBlocks := L.numBlocks; inDim b := 2 * L.inDim b; outDim b := 2 * L.outDim b
  mat b := complexToRealMatrix (L.mat b)
  inSrc p :=
    let u := unpackIndexEquiv (L.inDim p.1) p.2
    (L.inSrc ⟨p.1, u.1⟩).map fun q ↦ ((unpackIndexEquiv n).symm (q.1, u.2), q.2)
  inNoDup p₁ p₂ _ _ _ h₁ h₂ := by
    rcases p₁ with ⟨b₁, k₁⟩; rcases p₂ with ⟨b₂, k₂⟩
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨i₁, t₁, hw₁, hi₁, _⟩; rcases h₂ with ⟨i₂, t₂, hw₂, hi₂, _⟩
    have hp := (unpackIndexEquiv n).symm.injective (hi₁.trans hi₂.symm)
    have hi : i₁ = i₂ := (Prod.mk.inj hp).1; subst hi
    have hsig := L.inNoDup _ _ i₁ t₁ t₂ hw₁ hw₂
    have hb : b₁ = b₂ := (Sigma.mk.inj_iff.mp hsig).1; subst hb
    have hk := (unpackIndexEquiv (L.inDim b₁)).injective
      (Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2) (Prod.mk.inj hp).2)
    subst hk; rfl
  outSrc j :=
    let p := unpackIndexEquiv m j
    (L.outSrc p.1).map fun q ↦
      (⟨q.1.1, (unpackIndexEquiv (L.outDim q.1.1)).symm (q.1.2, p.2)⟩, q.2)
  outNoDup j₁ j₂ _ _ _ h₁ h₂ := by
    apply (unpackIndexEquiv m).injective
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨⟨b₁, r₁⟩, t₁, hw₁, hp₁, _⟩; rcases h₂ with ⟨⟨b₂, r₂⟩, t₂, hw₂, hp₂, _⟩
    have hsig := hp₁.trans hp₂.symm
    have hb : b₁ = b₂ := (Sigma.mk.inj_iff.mp hsig).1; subst hb
    have hu := (unpackIndexEquiv (L.outDim b₁)).symm.injective
      (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)
    have hr : r₁ = r₂ := (Prod.mk.inj hu).1; subst hr
    exact Prod.ext (L.outNoDup _ _ ⟨b₁, r₁⟩ t₁ t₂ hw₁ hw₂) (Prod.mk.inj hu).2

theorem ComplexBlockLayer.maxWidth_toRealLayer_le {n m : ℕ} (L : ComplexBlockLayer n m) :
    L.toRealLayer.maxWidth ≤ 2 * L.maxWidth := by
  rw [BlockLayer.maxWidth_def]; refine Finset.sup_le fun b _ ↦ ?_
  have hle : max (L.inDim b) (L.outDim b) ≤ L.maxWidth :=
    Finset.le_sup (f := fun b₀ ↦ max (L.inDim b₀) (L.outDim b₀)) (Finset.mem_univ b)
  dsimp only [toRealLayer]; omega

theorem ComplexBlockLayer.eval_toRealLayer {n m : ℕ} (L : ComplexBlockLayer n m)
    (z : Fin n → ℂ) : L.toRealLayer.eval (unpackSignal z) = unpackSignal (L.eval z) := by
  have hbi : ∀ b, L.toRealLayer.blockInput (unpackSignal z) b =
    unpackSignal (L.blockInput z b) := by
    intro b; ext k; rw [BlockLayer.blockInput_def]
    have hk := ((unpackIndexEquiv (L.inDim b)).symm_apply_apply k).symm
    dsimp only [toRealLayer]
    conv_rhs => rw [hk, unpackSignal_symm_apply]
    cases h : L.inSrc ⟨b, (unpackIndexEquiv (L.inDim b) k).1⟩ with
    | none => simp [blockInput, evalSignedOpt, h]
    | some q =>
      rcases q with ⟨a, s⟩
      cases s with
      | false => simp [blockInput, evalSignedOpt, h, unpackSignal_symm_apply]
      | true => simp [blockInput, evalSignedOpt, h, unpackSignal_symm_apply]; split_ifs <;> rfl
  have hbo : ∀ b, L.toRealLayer.blockOutput (unpackSignal z) b =
      unpackSignal (L.blockOutput z b) := fun b ↦ by
    rw [BlockLayer.blockOutput_def, hbi b]
    have h := congrArg unpackSignal (packSignal_complexToRealMatrix_mulVec (L.mat b)
      (L.blockInput z b))
    rwa [unpackSignal_packSignal] at h
  ext j; rw [BlockLayer.eval_def]
  have hj := ((unpackIndexEquiv m).symm_apply_apply j).symm
  have hout : L.toRealLayer.outSrc j =
      (L.outSrc (unpackIndexEquiv m j).1).map fun q ↦
        (⟨q.1.1, (unpackIndexEquiv (L.outDim q.1.1)).symm (q.1.2, (unpackIndexEquiv m j).2)⟩,
          q.2) := rfl
  rw [hout]
  conv_rhs => rw [hj, unpackSignal_symm_apply]
  cases h : L.outSrc (unpackIndexEquiv m j).1 with
  | none => simp [eval, evalSignedOpt, h]
  | some q =>
    rcases q with ⟨⟨b, r⟩, s⟩
    cases s with
    | false =>
      simp only [Option.map_some, eval, evalSignedOpt, h]
      rw [hbo b, unpackSignal_symm_apply]
    | true =>
      simp only [Option.map_some, eval, evalSignedOpt, h]
      rw [hbo b, unpackSignal_symm_apply]
      split_ifs <;> simp

/-! ### 3. Complex Layered Circuits, Fan-In Bound, and Real Embedding -/

/-- Sequential layered circuit of complex-entry-preserving block layers. -/
inductive ComplexLayeredCircuit : ℕ → ℕ → Type
  | nil {n m : ℕ} (w : MonomialWiring n m) : ComplexLayeredCircuit n m
  | cons {n k m : ℕ} (layer : ComplexBlockLayer n k)
      (rest : ComplexLayeredCircuit k m) : ComplexLayeredCircuit n m

/-- Number of complex block layers in a `ComplexLayeredCircuit`. -/
def ComplexLayeredCircuit.depth : {n m : ℕ} → ComplexLayeredCircuit n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => 1 + rest.depth

/-- Maximum complex block radix across all layers of a `ComplexLayeredCircuit`. -/
def ComplexLayeredCircuit.maxRadix : {n m : ℕ} → ComplexLayeredCircuit n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons layer rest => max layer.maxRadix rest.maxRadix

/-- Maximum complex block width across all layers of a `ComplexLayeredCircuit`. -/
def ComplexLayeredCircuit.maxWidth : {n m : ℕ} → ComplexLayeredCircuit n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons layer rest => max layer.maxWidth rest.maxWidth

/-- The maximum block radix of a `ComplexLayeredCircuit` is bounded by its maximum block width. -/
theorem ComplexLayeredCircuit.maxRadix_le_maxWidth {n m : ℕ} (c : ComplexLayeredCircuit n m) :
    c.maxRadix ≤ c.maxWidth := by
  induction c with
  | nil _ => exact le_rfl
  | cons layer _ ih => exact max_le_max layer.maxRadix_le_maxWidth ih

/-- Evaluation of a `ComplexLayeredCircuit` on a complex vector. -/
def ComplexLayeredCircuit.eval : {n m : ℕ} → ComplexLayeredCircuit n m → (Fin n → ℂ) → (Fin m → ℂ)
  | _, _, .nil w, z => w.evalComplex z
  | _, _, .cons layer rest, z => rest.eval (layer.eval z)

/-- Overall complex matrix realized by a `ComplexLayeredCircuit`. -/
def ComplexLayeredCircuit.toMatrix : {n m : ℕ} → ComplexLayeredCircuit n m →
    Matrix (Fin m) (Fin n) ℂ
  | _, _, .nil w => w.toComplexMatrix
  | _, _, .cons layer rest => rest.toMatrix * layer.toMatrix

/-- Every `ComplexLayeredCircuit` acts as left multiplication by its overall matrix `c.toMatrix`. -/
theorem ComplexLayeredCircuit.eval_eq_mulVec {n m : ℕ} (c : ComplexLayeredCircuit n m)
    (z : Fin n → ℂ) : c.eval z = c.toMatrix.mulVec z := by
  induction c with
  | nil w => exact w.evalComplex_eq_mulVec z
  | cons layer _ ih =>
    simp only [eval, toMatrix]; rw [ih, layer.eval_eq_mulVec, Matrix.mulVec_mulVec]

private lemma rowSupport_mul_card_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin n) ℂ) {a b : ℕ}
    (hA : ∀ i : Fin m, (Finset.univ.filter fun t : Fin k ↦ A i t ≠ 0).card ≤ a)
    (hB : ∀ t : Fin k, (Finset.univ.filter fun j : Fin n ↦ B t j ≠ 0).card ≤ b)
    (i : Fin m) :
    (Finset.univ.filter fun j : Fin n ↦ (A * B) i j ≠ 0).card ≤ a * b := by
  let suppA : Finset (Fin k) := Finset.univ.filter fun t ↦ A i t ≠ 0
  let suppB : Fin k → Finset (Fin n) := fun t ↦ Finset.univ.filter fun j ↦ B t j ≠ 0
  have hsub : (Finset.univ.filter fun j : Fin n ↦ (A * B) i j ≠ 0) ⊆ suppA.biUnion suppB := by
    intro j hj
    have hne : (∑ t : Fin k, A i t * B t j) ≠ 0 := by
      simpa [Matrix.mul_apply] using (Finset.mem_filter.mp hj).2
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [Finset.mem_biUnion, suppA, suppB, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  have h1 : (∑ t ∈ suppA, (suppB t).card) ≤ ∑ _t ∈ suppA, b := Finset.sum_le_sum fun t _ ↦ hB t
  simpa using
    le_trans h1 (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right b (hA i))

/-- Fan-in bound: in a depth-`d` complex-entry-preserving layered circuit of radix at most `r`,
each output row depends on at most `r ^ d` complex inputs. -/
theorem ComplexLayeredCircuit.rowSupport_card_le_pow {n m : ℕ} (c : ComplexLayeredCircuit n m)
    {r : ℕ} (hr : c.maxRadix ≤ r) (i : Fin m) :
    (Finset.univ.filter fun j : Fin n ↦ c.toMatrix i j ≠ 0).card ≤ r ^ c.depth := by
  induction c with
  | nil w =>
    change (Finset.univ.filter fun j ↦ w.toComplexMatrix i j ≠ 0).card ≤ r ^ 0
    simpa only [pow_zero] using w.rowSupport_card_le i
  | cons layer rest ih =>
    simp only [maxRadix] at hr
    have hlayer : ∀ t, (Finset.univ.filter fun j ↦ layer.toMatrix t j ≠ 0).card ≤ r := fun t ↦
      le_trans (layer.rowSupport_card_le t) (le_trans (le_max_left _ _) hr)
    have hrest : ∀ i', (Finset.univ.filter fun t ↦ rest.toMatrix i' t ≠ 0).card ≤ r ^ rest.depth :=
      fun i' ↦ ih (le_trans (le_max_right _ _) hr) i'
    have hmul := rowSupport_mul_card_le rest.toMatrix layer.toMatrix hrest hlayer i
    change (Finset.univ.filter fun j ↦ (rest.toMatrix * layer.toMatrix) i j ≠ 0).card ≤
      r ^ (1 + rest.depth)
    rw [Nat.add_comm 1 rest.depth, pow_succ]; exact hmul

@[simp] theorem ComplexLayeredCircuit.depth_nil {n m : ℕ} (w : MonomialWiring n m) :
    (ComplexLayeredCircuit.nil w).depth = 0 := by rfl
@[simp] theorem ComplexLayeredCircuit.depth_cons {n k m : ℕ} (layer : ComplexBlockLayer n k)
    (rest : ComplexLayeredCircuit k m) :
    (ComplexLayeredCircuit.cons layer rest).depth = 1 + rest.depth := by rfl
@[simp] theorem ComplexLayeredCircuit.maxWidth_nil {n m : ℕ} (w : MonomialWiring n m) :
    (ComplexLayeredCircuit.nil w).maxWidth = 0 := by rfl
@[simp] theorem ComplexLayeredCircuit.maxWidth_cons {n k m : ℕ} (layer : ComplexBlockLayer n k)
    (rest : ComplexLayeredCircuit k m) :
    (ComplexLayeredCircuit.cons layer rest).maxWidth = max layer.maxWidth rest.maxWidth := by rfl
@[simp] theorem ComplexLayeredCircuit.eval_nil {n m : ℕ} (w : MonomialWiring n m)
    (z : Fin n → ℂ) : (ComplexLayeredCircuit.nil w).eval z = w.evalComplex z := by rfl
@[simp] theorem ComplexLayeredCircuit.eval_cons {n k m : ℕ} (layer : ComplexBlockLayer n k)
    (rest : ComplexLayeredCircuit k m) (z : Fin n → ℂ) :
    (ComplexLayeredCircuit.cons layer rest).eval z = rest.eval (layer.eval z) := by rfl

/-- Canonical embedding of a `ComplexLayeredCircuit` into a real-packed `LayeredCircuit` via
`complexToRealMatrix`, preserving depth and exact evaluation on packed signals. -/
def ComplexLayeredCircuit.toRealCircuit : {n m : ℕ} →
    ComplexLayeredCircuit n m → LayeredCircuit (2 * n) (2 * m)
  | _, _, .nil w => .nil w.toRealWiring
  | _, _, .cons layer rest => .cons layer.toRealLayer rest.toRealCircuit

@[simp] theorem ComplexLayeredCircuit.toRealCircuit_depth {n m : ℕ}
    (c : ComplexLayeredCircuit n m) : c.toRealCircuit.depth = c.depth := by
  induction c with | nil _ => simp [toRealCircuit] | cons _ _ ih => simp [toRealCircuit, ih]

theorem ComplexLayeredCircuit.toRealCircuit_width_le {n m : ℕ} (c : ComplexLayeredCircuit n m) :
    c.toRealCircuit.width ≤ 2 * c.maxWidth := by
  induction c with
  | nil _ => simp [toRealCircuit]
  | cons layer _ ih =>
    simp only [toRealCircuit, LayeredCircuit.width_cons, maxWidth_cons]
    have h1 := layer.maxWidth_toRealLayer_le; omega

theorem ComplexLayeredCircuit.toRealCircuit_eval {n m : ℕ} (c : ComplexLayeredCircuit n m)
    (z : Fin n → ℂ) : c.toRealCircuit.eval (unpackSignal z) = unpackSignal (c.eval z) := by
  induction c with
  | nil w =>
    simp only [toRealCircuit, LayeredCircuit.eval_nil, eval_nil]
    exact w.eval_toRealWiring z
  | cons layer _ ih => simp only [toRealCircuit, LayeredCircuit.eval_cons, eval_cons,
      layer.eval_toRealLayer, ih]

theorem ComplexLayeredCircuit.packSignal_toRealCircuit_eval {n m : ℕ}
    (c : ComplexLayeredCircuit n m) (z : Fin n → ℂ) :
    packSignal (c.toRealCircuit.eval (unpackSignal z)) = c.eval z := by
  rw [c.toRealCircuit_eval, packSignal_unpackSignal]

/-- Absorb a pre-circuit permutation equivalence without changing depth or width. -/
def ComplexLayeredCircuit.precompEquiv {n k m : ℕ} (e : Fin k ≃ Fin n) :
    ComplexLayeredCircuit k m → ComplexLayeredCircuit n m
  | .nil w' => .nil (w'.comp (MonomialWiring.ofEquiv e))
  | .cons layer rest => .cons (layer.precompEquiv e) rest

/-- Absorb a post-circuit monomial wiring without changing circuit depth or width. -/
def ComplexLayeredCircuit.postcompWiring {n k m : ℕ} :
    ComplexLayeredCircuit n k → MonomialWiring k m → ComplexLayeredCircuit n m
  | .nil w', w => .nil (w.comp w')
  | .cons layer rest, w => .cons layer (rest.postcompWiring w)

@[simp] theorem ComplexLayeredCircuit.depth_precompEquiv {n k m : ℕ} (e : Fin k ≃ Fin n)
    (c : ComplexLayeredCircuit k m) : (c.precompEquiv e).depth = c.depth := by cases c <;> rfl
@[simp] theorem ComplexLayeredCircuit.maxWidth_precompEquiv {n k m : ℕ} (e : Fin k ≃ Fin n)
    (c : ComplexLayeredCircuit k m) : (c.precompEquiv e).maxWidth = c.maxWidth := by cases c <;> rfl
@[simp] theorem ComplexLayeredCircuit.eval_precompEquiv {n k m : ℕ} (e : Fin k ≃ Fin n)
    (c : ComplexLayeredCircuit k m) (z : Fin n → ℂ) :
    (c.precompEquiv e).eval z = c.eval (fun i ↦ z (e i)) := by
  cases c with
  | nil w' =>
    simp only [precompEquiv, eval_nil, MonomialWiring.evalComplex_comp]
    congr 1; ext i; exact MonomialWiring.evalComplex_ofEquiv e z i
  | cons _ _ => simp [precompEquiv]
@[simp] theorem ComplexLayeredCircuit.depth_postcompWiring {n k m : ℕ}
    (c : ComplexLayeredCircuit n k) (w : MonomialWiring k m) :
    (c.postcompWiring w).depth = c.depth := by
  induction c with | nil _ => rfl | cons _ _ ih => simp [postcompWiring, ih]
@[simp] theorem ComplexLayeredCircuit.maxWidth_postcompWiring {n k m : ℕ}
    (c : ComplexLayeredCircuit n k) (w : MonomialWiring k m) :
    (c.postcompWiring w).maxWidth = c.maxWidth := by
  induction c with | nil _ => rfl | cons _ _ ih => simp [postcompWiring, ih]
@[simp] theorem ComplexLayeredCircuit.eval_postcompWiring {n k m : ℕ}
    (c : ComplexLayeredCircuit n k) (w : MonomialWiring k m) (z : Fin n → ℂ) :
    (c.postcompWiring w).eval z = w.evalComplex (c.eval z) := by
  induction c with | nil _ => simp [postcompWiring] | cons _ _ ih => simp [postcompWiring, ih]

/-- Reindex input and output dimensions along equalities without changing depth or width. -/
def ComplexLayeredCircuit.castDims {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : ComplexLayeredCircuit n₁ m₁) : ComplexLayeredCircuit n₂ m₂ :=
  (c.precompEquiv (finCongr hn)).postcompWiring (MonomialWiring.ofEquiv (finCongr hm.symm))

@[simp] theorem ComplexLayeredCircuit.depth_castDims {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : ComplexLayeredCircuit n₁ m₁) : (c.castDims hn hm).depth = c.depth := by simp [castDims]
@[simp] theorem ComplexLayeredCircuit.maxWidth_castDims {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂)
    (hm : m₁ = m₂) (c : ComplexLayeredCircuit n₁ m₁) :
    (c.castDims hn hm).maxWidth = c.maxWidth := by simp [castDims]
theorem ComplexLayeredCircuit.eval_castDims {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (c : ComplexLayeredCircuit n₁ m₁) (z : Fin n₂ → ℂ) (j : Fin m₂) :
    (c.castDims hn hm).eval z j = c.eval (fun i ↦ z (finCongr hn i)) (finCongr hm.symm j) := by
  simp only [castDims, eval_postcompWiring, eval_precompEquiv, MonomialWiring.evalComplex_ofEquiv]

end Papers.arxiv_2609_29119
