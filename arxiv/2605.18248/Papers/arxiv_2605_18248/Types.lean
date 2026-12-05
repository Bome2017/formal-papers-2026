module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2605_18248.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sublists

/-!
# Hintikka Types, Sum of Types, and Composition Congruence

This module formalizes Sections 2.3 and 2.4 of Alexander Rabinovich,
"Decidability of MSO Reparameterization over Countable Chains" (`arXiv:2605.18248`),
together with Shelah's generalized linear-order sum congruence needed for the decidability
of MSO satisfiability over countable chains.

## Main definitions

- `Papers.arxiv_2605_18248.AtomicType`: quantifier-free MSO atomic types.
- `Papers.arxiv_2605_18248.MSOType`: finite, decidable, computable `(r, m, n)`-Hintikka
  types over `k`-chains.
- `Papers.arxiv_2605_18248.chainType`, `chainSentType`: the `(r, m, n)`-type and
  `r`-sentence type of a labelled chain.
- `Papers.arxiv_2605_18248.MSOType.hintikkaFormula`, `hintikkaSet`, `hintikkaDecomp`:
  computable Hintikka formulas and decompositions (Lemma 2.2 / `lem:hintikka-partition`).
- `Papers.arxiv_2605_18248.addType`, `addSentType`: computable sum of types
  (Proposition 2.3 / `prop:congr`).

## Main results

- `Papers.arxiv_2605_18248.hintikka_partition_valid`, `hintikka_partition_disjoint`,
  `hintikka_equiv_decomp`: Hintikka's partition lemma (Lemma 2.2).
- `Papers.arxiv_2605_18248.chainType_sum`, `chainSentType_sum`: congruence of `r`-types
  under binary chain concatenation (Proposition 2.3).

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102(3) (1975), 379–419.
-/

public section

namespace Papers.arxiv_2605_18248

universe u v

/-! ### Computable List Enumeration Helpers -/

/-- Computable enumeration of all functions `Fin m → α` given a list of all elements of `α`. -/
private def allFinFuns {α : Type*} (elems : List α) : (m : ℕ) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m + 1 =>
      (allFinFuns elems m).flatMap fun f =>
        elems.map fun a => Fin.snoc f a

private theorem mem_allFinFuns {α : Type*} {elems : List α} (h : ∀ a : α, a ∈ elems) :
    ∀ {m : ℕ} (f : Fin m → α), f ∈ allFinFuns elems m
  | 0, f => by
      simp only [allFinFuns, List.mem_singleton]
      funext i; exact i.elim0
  | m + 1, f => by
      rw [allFinFuns, List.mem_flatMap]
      refine ⟨Fin.init f, mem_allFinFuns h (Fin.init f), ?_⟩
      rw [List.mem_map]
      exact ⟨f (Fin.last m), h _, Fin.snoc_init_self f⟩

/-- Computable enumeration of all `Finset α` given a complete list of elements of `α`. -/
private def allFinsetsOfList {α : Type*} [DecidableEq α] (elems : List α) : List (Finset α) :=
  elems.sublists.map List.toFinset

private theorem mem_allFinsetsOfList {α : Type*} [DecidableEq α] {elems : List α}
    (h : ∀ a : α, a ∈ elems) (s : Finset α) : s ∈ allFinsetsOfList elems := by
  rw [allFinsetsOfList, List.mem_map]
  refine ⟨elems.filter (· ∈ s), List.mem_sublists.mpr (List.filter_sublist), ?_⟩
  ext x
  simp [h x]

/-! ### Atomic Types -/

/-- The quantifier-free MSO atomic type of `m` first-order elements and `n` monadic predicates
over `k`-labelled chains. -/
@[ext]
structure AtomicType (k m n : ℕ) where
  /-- Truth table for `x_i < x_j`. -/
  ltRel : Fin m → Fin m → Bool
  /-- Truth table for `x_i = x_j`. -/
  eqRel : Fin m → Fin m → Bool
  /-- Truth table for `P_p(x_i)`. -/
  predRel : Fin k → Fin m → Bool
  /-- Truth table for `X_s(x_i)`. -/
  setRel : Fin n → Fin m → Bool
  deriving DecidableEq

namespace AtomicType

/-- Computable equivalence between `AtomicType k m n` and a tuple of Boolean functions. -/
def equivTuple (k m n : ℕ) :
    AtomicType k m n ≃
      (Fin m → Fin m → Bool) × (Fin m → Fin m → Bool) ×
      (Fin k → Fin m → Bool) × (Fin n → Fin m → Bool) where
  toFun a := (a.ltRel, a.eqRel, a.predRel, a.setRel)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `AtomicType k m n`. -/
instance instFintype (k m n : ℕ) : Fintype (AtomicType k m n) :=
  Fintype.ofEquiv _ (equivTuple k m n).symm

/-- Computable list of all atomic types. -/
def allList (k m n : ℕ) : List (AtomicType k m n) :=
  let row := allFinFuns [false, true] m
  let lts := allFinFuns row m
  let eqs := allFinFuns row m
  let preds := allFinFuns row k
  let sets := allFinFuns row n
  lts.flatMap fun ltR =>
    eqs.flatMap fun eqR =>
      preds.flatMap fun predR =>
        sets.map fun setR => ⟨ltR, eqR, predR, setR⟩

theorem mem_allList {k m n : ℕ} (a : AtomicType k m n) : a ∈ allList k m n := by
  have hBool : ∀ b : Bool, b ∈ ([false, true] : List Bool) := by
    intro b; cases b <;> simp
  have hRow : ∀ f : Fin m → Bool, f ∈ allFinFuns [false, true] m := mem_allFinFuns hBool
  simp only [allList, List.mem_flatMap, List.mem_map]
  exact ⟨a.ltRel, mem_allFinFuns hRow a.ltRel,
    a.eqRel, mem_allFinFuns hRow a.eqRel,
    a.predRel, mem_allFinFuns hRow a.predRel,
    a.setRel, mem_allFinFuns hRow a.setRel, rfl⟩

/-- Every `AtomicType k 0 n` is unique (`Subsingleton`). -/
instance instSubsingletonZero {k n : ℕ} : Subsingleton (AtomicType k 0 n) where
  allEq a b := by
    ext i
    · exact i.elim0
    · exact i.elim0
    · rename_i j; exact j.elim0
    · rename_i j; exact j.elim0

/-- Canonical empty atomic type for `m = 0`. -/
def zero (k n : ℕ) : AtomicType k 0 n where
  ltRel := Fin.elim0
  eqRel := Fin.elim0
  predRel _ := Fin.elim0
  setRel _ := Fin.elim0

/-- Permute free first-order and second-order variables of an atomic type. -/
def permute {k m m' n n' : ℕ} (e : Fin m ≃ Fin m') (e' : Fin n ≃ Fin n')
    (a : AtomicType k m n) : AtomicType k m' n' where
  ltRel i j := a.ltRel (e.symm i) (e.symm j)
  eqRel i j := a.eqRel (e.symm i) (e.symm j)
  predRel p i := a.predRel p (e.symm i)
  setRel s i := a.setRel (e'.symm s) (e.symm i)

/-- The atomic type realized by `(v, V)` in a chain `M`. -/
noncomputable def ofChain {k m n : ℕ} (M : Chain.{u} k)
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) : AtomicType k m n := by
  classical
  exact
    { ltRel := fun i j => decide (v i < v j)
      eqRel := fun i j => decide (v i = v j)
      predRel := fun p i => decide (M.pred p (v i))
      setRel := fun s i => decide (v i ∈ V s) }

@[simp]
theorem ofChain_ltRel {k m n : ℕ} (M : Chain.{u} k) (v : Fin m → M.carrier)
    (V : Fin n → Set M.carrier) (i j : Fin m) :
    (ofChain M v V).ltRel i j = true ↔ v i < v j := by
  classical
  simp [ofChain]

@[simp]
theorem ofChain_eqRel {k m n : ℕ} (M : Chain.{u} k) (v : Fin m → M.carrier)
    (V : Fin n → Set M.carrier) (i j : Fin m) :
    (ofChain M v V).eqRel i j = true ↔ v i = v j := by
  classical
  simp [ofChain]

@[simp]
theorem ofChain_predRel {k m n : ℕ} (M : Chain.{u} k) (v : Fin m → M.carrier)
    (V : Fin n → Set M.carrier) (p : Fin k) (i : Fin m) :
    (ofChain M v V).predRel p i = true ↔ M.pred p (v i) := by
  classical
  simp [ofChain]

@[simp]
theorem ofChain_setRel {k m n : ℕ} (M : Chain.{u} k) (v : Fin m → M.carrier)
    (V : Fin n → Set M.carrier) (s : Fin n) (i : Fin m) :
    (ofChain M v V).setRel s i = true ↔ v i ∈ V s := by
  classical
  simp [ofChain]

/-- Signed literal helper: `φ` if `b = true`, `¬ φ` if `b = false`. -/
private def signedLit {k m n : ℕ} (b : Bool) (φ : ChainMSOFormula k m n) :
    ChainMSOFormula k m n :=
  if b then φ else φ.not

private theorem realize_signedLit {k m n : ℕ} {M : Chain.{u} k} (b : Bool)
    (φ : ChainMSOFormula k m n) (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    (signedLit b φ).Realize M v V ↔ (φ.Realize M v V ↔ b = true) := by
  cases b <;> simp [signedLit]

private theorem qr_signedLit {k m n : ℕ} (b : Bool) (φ : ChainMSOFormula k m n) :
    (signedLit b φ).qr = φ.qr := by
  cases b <;> simp [signedLit]

/-- Quantifier-free MSO formula characterizing an `AtomicType`. -/
def toFormula {k m n : ℕ} (a : AtomicType k m n) : ChainMSOFormula k m n :=
  let ltLits := (List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => signedLit (a.ltRel i j) (ChainMSOFormula.lt i j)
  let eqLits := (List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => signedLit (a.eqRel i j) (ChainMSOFormula.eq i j)
  let predLits := (List.finRange k).flatMap fun p =>
    (List.finRange m).map fun i => signedLit (a.predRel p i) (ChainMSOFormula.pred p i)
  let setLits := (List.finRange n).flatMap fun s =>
    (List.finRange m).map fun i => signedLit (a.setRel s i) (ChainMSOFormula.mem i s)
  ChainMSOFormula.bigAnd (ltLits ++ eqLits ++ predLits ++ setLits)

theorem qr_toFormula {k m n : ℕ} (a : AtomicType k m n) : a.toFormula.qr = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply ChainMSOFormula.qr_bigAnd_le
  intro φ hφ
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hφ
  rcases hφ with (((⟨i, _, j, _, rfl⟩ | ⟨i, _, j, _, rfl⟩) | ⟨p, _, i, _, rfl⟩) | ⟨s, _, i, _, rfl⟩)
  · simp [qr_signedLit]
  · simp [qr_signedLit]
  · simp [qr_signedLit]
  · simp [qr_signedLit]

theorem realize_toFormula {k m n : ℕ} {M : Chain.{u} k} (a : AtomicType k m n)
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    a.toFormula.Realize M v V ↔ ofChain M v V = a := by
  classical
  simp only [toFormula, ChainMSOFormula.realize_bigAnd, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h
    ext i j
    · have h' := h _ (Or.inl (Or.inl (Or.inl ⟨i, j, rfl⟩)))
      rw [realize_signedLit, ChainMSOFormula.realize_lt] at h'
      change decide (v i < v j) = a.ltRel i j
      cases hval : a.ltRel i j
      · rw [hval] at h'
        exact decide_eq_false (by simpa using h')
      · rw [hval] at h'
        exact decide_eq_true (by simpa using h')
    · have h' := h _ (Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩)))
      rw [realize_signedLit, ChainMSOFormula.realize_eq] at h'
      change decide (v i = v j) = a.eqRel i j
      cases hval : a.eqRel i j
      · rw [hval] at h'
        exact decide_eq_false (by simpa using h')
      · rw [hval] at h'
        exact decide_eq_true (by simpa using h')
    · have h' := h _ (Or.inl (Or.inr ⟨i, j, rfl⟩))
      rw [realize_signedLit, ChainMSOFormula.realize_pred] at h'
      change decide (M.pred i (v j)) = a.predRel i j
      cases hval : a.predRel i j
      · rw [hval] at h'
        exact decide_eq_false (by simpa using h')
      · rw [hval] at h'
        exact decide_eq_true (by simpa using h')
    · have h' := h _ (Or.inr ⟨i, j, rfl⟩)
      rw [realize_signedLit, ChainMSOFormula.realize_mem] at h'
      change decide (v j ∈ V i) = a.setRel i j
      cases hval : a.setRel i j
      · rw [hval] at h'
        exact decide_eq_false (by simpa using h')
      · rw [hval] at h'
        exact decide_eq_true (by simpa using h')
  · rintro rfl φ hφ
    rcases hφ with (((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨p, i, rfl⟩) | ⟨s, i, rfl⟩)
    · rw [realize_signedLit]; simp [ofChain]
    · rw [realize_signedLit]; simp [ofChain]
    · rw [realize_signedLit]; simp [ofChain]
    · rw [realize_signedLit]; simp [ofChain]

/-- Concatenation of two atomic types: elements in `Fin m₁` are strictly below elements in
`Fin m₂`. -/
def add {k m₁ m₂ n : ℕ} (a₁ : AtomicType k m₁ n) (a₂ : AtomicType k m₂ n) :
    AtomicType k (m₁ + m₂) n where
  ltRel i j :=
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => a₁.ltRel i₁ j₁) (fun _ => true) j)
      (fun i₂ => Fin.addCases (fun _ => false) (fun j₂ => a₂.ltRel i₂ j₂) j)
      i
  eqRel i j :=
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => a₁.eqRel i₁ j₁) (fun _ => false) j)
      (fun i₂ => Fin.addCases (fun _ => false) (fun j₂ => a₂.eqRel i₂ j₂) j)
      i
  predRel p i := Fin.addCases (a₁.predRel p) (a₂.predRel p) i
  setRel s i := Fin.addCases (a₁.setRel s) (a₂.setRel s) i

theorem ofChain_permute {k m m' n n' : ℕ} (M : Chain.{u} k)
    (e : Fin m ≃ Fin m') (e' : Fin n ≃ Fin n')
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    ofChain M (v ∘ e.symm) (V ∘ e'.symm) = (ofChain M v V).permute e e' := by
  classical
  ext i j <;> rfl

theorem ofChain_congr {k m n : ℕ} {A : Chain.{u} k} {B : Chain.{v} k} (e : ChainEquiv A B)
    (v : Fin m → A.carrier) (V : Fin n → Set A.carrier) :
    ofChain B (e.toOrderIso ∘ v) (fun j => e.toOrderIso '' V j) = ofChain A v V := by
  classical
  ext i j
  · simp [ofChain, e.toOrderIso.lt_iff_lt]
  · simp [ofChain, e.toOrderIso.injective.eq_iff]
  · simp [ofChain, e.map_pred]
  · simp [ofChain, e.toOrderIso.injective.mem_set_image]

theorem ofChain_sum {k m₁ m₂ n : ℕ} (A B : Chain.{u} k)
    (v₁ : Fin m₁ → A.carrier) (v₂ : Fin m₂ → B.carrier)
    (V₁ : Fin n → Set A.carrier) (V₂ : Fin n → Set B.carrier) :
    ofChain (A.sum B)
      (Fin.append (Sum.inlₗ ∘ v₁) (Sum.inrₗ ∘ v₂))
      (fun j => Sum.inlₗ '' V₁ j ∪ Sum.inrₗ '' V₂ j) =
      (ofChain A v₁ V₁).add (ofChain B v₂ V₂) := by
  classical
  ext i j
  · refine Fin.addCases ?_ ?_ i <;> intro i₀ <;> refine Fin.addCases ?_ ?_ j <;> intro j₀
    · simp only [ofChain, add, Fin.append_left, Fin.addCases_left, decide_eq_decide]
      exact Sum.Lex.inl_lt_inl_iff
    · simp only [ofChain, add, Fin.append_left, Fin.append_right, Fin.addCases_left,
        Fin.addCases_right, decide_eq_true_eq]
      exact Sum.Lex.inl_lt_inr (v₁ i₀) (v₂ j₀)
    · simp only [ofChain, add, Fin.append_left, Fin.append_right, Fin.addCases_left,
        Fin.addCases_right, decide_eq_false_iff_not]
      exact Sum.Lex.not_inr_lt_inl
    · simp only [ofChain, add, Fin.append_right, Fin.addCases_right, decide_eq_decide]
      exact Sum.Lex.inr_lt_inr_iff
  · refine Fin.addCases ?_ ?_ i <;> intro i₀ <;> refine Fin.addCases ?_ ?_ j <;> intro j₀
    · simp only [ofChain, add, Fin.append_left, Fin.addCases_left, decide_eq_decide]
      exact ⟨fun h => Sum.inl.inj (toLex.injective h), fun h => congrArg Sum.inlₗ h⟩
    · simp only [ofChain, add, Fin.append_left, Fin.append_right, Fin.addCases_left,
        Fin.addCases_right, decide_eq_false_iff_not]
      intro h; cases toLex.injective h
    · simp only [ofChain, add, Fin.append_left, Fin.append_right, Fin.addCases_left,
        Fin.addCases_right, decide_eq_false_iff_not]
      intro h; cases toLex.injective h
    · simp only [ofChain, add, Fin.append_right, Fin.addCases_right, decide_eq_decide]
      exact ⟨fun h => Sum.inr.inj (toLex.injective h), fun h => congrArg Sum.inrₗ h⟩
  · refine Fin.addCases ?_ ?_ j <;> intro j₀
    · simp only [ofChain, add, Fin.append_left, Fin.addCases_left, decide_eq_decide]
      exact Chain.sum_pred_inl A B i (v₁ j₀)
    · simp only [ofChain, add, Fin.append_right, Fin.addCases_right, decide_eq_decide]
      exact Chain.sum_pred_inr A B i (v₂ j₀)
  · refine Fin.addCases ?_ ?_ j <;> intro j₀
    · simp only [ofChain, add, Fin.append_left, Fin.addCases_left, Set.mem_union,
        decide_eq_decide]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · exact (Sum.inl.inj (toLex.injective h)) ▸ ha
        · cases toLex.injective h
      · intro ha; exact Or.inl ⟨v₁ j₀, ha, rfl⟩
    · simp only [ofChain, add, Fin.append_right, Fin.addCases_right, Set.mem_union,
        decide_eq_decide]
      constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · cases toLex.injective h
        · exact (Sum.inr.inj (toLex.injective h)) ▸ hb
      · intro hb; exact Or.inr ⟨v₂ j₀, hb, rfl⟩

end AtomicType

/-! ### MSO Rank-`r` Types (Hintikka Types) -/

/-- The finite type of syntactic MSO Hintikka types of quantifier rank `r` with `m` free
first-order variables and `n` free monadic second-order variables over `k`-labelled chains. -/
@[expose]
def MSOType (k : ℕ) : ℕ → ℕ → ℕ → Type
  | 0, m, n => AtomicType k m n
  | r + 1, m, n =>
      AtomicType k m n ×
      Finset (MSOType k r (m + 1) n) ×
      Finset (MSOType k r m (n + 1))

/-- Computable decidable equality on `MSOType k r m n`. -/
instance instDecidableEqMSOType (k : ℕ) : ∀ (r m n : ℕ), DecidableEq (MSOType k r m n)
  | 0, m, n => inferInstanceAs (DecidableEq (AtomicType k m n))
  | r + 1, m, n =>
      let _ := instDecidableEqMSOType k r (m + 1) n
      let _ := instDecidableEqMSOType k r m (n + 1)
      inferInstanceAs (DecidableEq (AtomicType k m n ×
        Finset (MSOType k r (m + 1) n) × Finset (MSOType k r m (n + 1))))

/-- Computable `Fintype` instance on `MSOType k r m n`. -/
instance instFintypeMSOType (k : ℕ) : ∀ (r m n : ℕ), Fintype (MSOType k r m n)
  | 0, m, n => inferInstanceAs (Fintype (AtomicType k m n))
  | r + 1, m, n =>
      let _ := instDecidableEqMSOType k r (m + 1) n
      let _ := instDecidableEqMSOType k r m (n + 1)
      let _ := instFintypeMSOType k r (m + 1) n
      let _ := instFintypeMSOType k r m (n + 1)
      inferInstanceAs (Fintype (AtomicType k m n ×
        Finset (MSOType k r (m + 1) n) × Finset (MSOType k r m (n + 1))))

namespace MSOType

/-- Computable list containing every syntactic `MSOType k r m n`. -/
def allList (k : ℕ) : (r m n : ℕ) → List (MSOType k r m n)
  | 0, m, n => AtomicType.allList k m n
  | r + 1, m, n =>
      let foSets := allFinsetsOfList (allList k r (m + 1) n)
      let soSets := allFinsetsOfList (allList k r m (n + 1))
      (AtomicType.allList k m n).flatMap fun a =>
        foSets.flatMap fun fs =>
          soSets.map fun ss => (a, fs, ss)

theorem mem_allList (k : ℕ) : ∀ {r m n : ℕ} (t : MSOType k r m n), t ∈ allList k r m n
  | 0, _, _, t => AtomicType.mem_allList t
  | r + 1, m, n, (a, fs, ss) => by
      change (a, fs, ss) ∈ (AtomicType.allList k m n).flatMap fun a =>
        (allFinsetsOfList (allList k r (m + 1) n)).flatMap fun fs =>
          (allFinsetsOfList (allList k r m (n + 1))).map fun ss => (a, fs, ss)
      rw [List.mem_flatMap]
      refine ⟨a, AtomicType.mem_allList a, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨fs, mem_allFinsetsOfList (fun x => mem_allList k x) fs, ?_⟩
      rw [List.mem_map]
      exact ⟨ss, mem_allFinsetsOfList (fun x => mem_allList k x) ss, rfl⟩

/-- Extract the underlying quantifier-free atomic type. -/
def atomic {k : ℕ} : {r m n : ℕ} → MSOType k r m n → AtomicType k m n
  | 0, _, _, a => a
  | _ + 1, _, _, t => t.1

@[simp]
theorem atomic_zero {k m n : ℕ} (a : MSOType k 0 m n) : a.atomic = a := by
  rfl

@[simp]
theorem atomic_succ {k r m n : ℕ} (t : MSOType k (r + 1) m n) : t.atomic = t.1 := by
  rfl

/-- Project a rank-`(r + 1)` type down to rank `r`. -/
def proj {k : ℕ} : {r m n : ℕ} → MSOType k (r + 1) m n → MSOType k r m n
  | 0, _, _, t => t.1
  | _ + 1, _, _, t => (t.1, t.2.1.image proj, t.2.2.image proj)

/-- Project a rank-`r₂` type down to rank `r₁ ≤ r₂`. -/
def projLe {k m n : ℕ} : {r₁ r₂ : ℕ} → r₁ ≤ r₂ → MSOType k r₂ m n → MSOType k r₁ m n
  | _, 0, h, t => (Nat.le_zero.mp h).symm ▸ t
  | r₁, r₂ + 1, h, t =>
      if hEq : r₁ = r₂ + 1 then
        hEq ▸ t
      else
        projLe (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)) t.proj

/-- Lift an equivalence `Fin m ≃ Fin m'` to `Fin (m + 1) ≃ Fin (m' + 1)` fixing `Fin.last`. -/
private def finSnocEquiv {m m' : ℕ} (e : Fin m ≃ Fin m') : Fin (m + 1) ≃ Fin (m' + 1) where
  toFun := Fin.lastCases (Fin.last m') (fun j => (e j).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun j => (e.symm j).castSucc)
  left_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp

private theorem finSnocEquiv_symm_last {m m' : ℕ} (e : Fin m ≃ Fin m') :
    (finSnocEquiv e).symm (Fin.last m') = Fin.last m := by
  simp [finSnocEquiv]

private theorem finSnocEquiv_symm_castSucc {m m' : ℕ} (e : Fin m ≃ Fin m') (j : Fin m') :
    (finSnocEquiv e).symm j.castSucc = (e.symm j).castSucc := by
  simp [finSnocEquiv]

/-- Permute free first-order and second-order variables of an `MSOType`. -/
def permute {k : ℕ} :
    {r m m' n n' : ℕ} → (Fin m ≃ Fin m') → (Fin n ≃ Fin n') →
      MSOType k r m n → MSOType k r m' n'
  | 0, _, _, _, _, e, e', a => AtomicType.permute e e' a
  | _ + 1, _, _, _, _, e, e', t =>
      (AtomicType.permute e e' t.1,
        t.2.1.image (permute (finSnocEquiv e) e'),
        t.2.2.image (permute e (finSnocEquiv e')))

/-- Computable Hintikka formula characterizing an `MSOType k r m n`
(Lemma 2.2 / `lem:hintikka-partition`). -/
def hintikkaFormula {k : ℕ} : {r m n : ℕ} → MSOType k r m n → ChainMSOFormula k m n
  | 0, _, _, a => AtomicType.toFormula a
  | r + 1, m, n, t =>
      let foList := (allList k r (m + 1) n).filter (· ∈ t.2.1)
      let soList := (allList k r m (n + 1)).filter (· ∈ t.2.2)
      ChainMSOFormula.bigAnd
        [ AtomicType.toFormula t.1,
          ChainMSOFormula.bigAnd (foList.map fun t' => (hintikkaFormula t').ex),
          (ChainMSOFormula.bigOr (foList.map hintikkaFormula)).all,
          ChainMSOFormula.bigAnd (soList.map fun t' => (hintikkaFormula t').exSet),
          (ChainMSOFormula.bigOr (soList.map hintikkaFormula)).allSet ]

theorem qr_hintikkaFormula {k : ℕ} :
    ∀ {r m n : ℕ} (t : MSOType k r m n), (hintikkaFormula t).qr ≤ r
  | 0, _, _, a => Nat.le_of_eq (AtomicType.qr_toFormula a)
  | r + 1, m, n, (a, fs, ss) => by
      simp only [hintikkaFormula]
      apply ChainMSOFormula.qr_bigAnd_le
      intro φ hφ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl
      · simp [AtomicType.qr_toFormula]
      · apply ChainMSOFormula.qr_bigAnd_le
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨t', _, rfl⟩
        rw [ChainMSOFormula.qr_ex]
        exact Nat.succ_le_succ (qr_hintikkaFormula t')
      · rw [ChainMSOFormula.qr_all]
        apply Nat.succ_le_succ
        apply ChainMSOFormula.qr_bigOr_le
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨t', _, rfl⟩
        exact qr_hintikkaFormula t'
      · apply ChainMSOFormula.qr_bigAnd_le
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨t', _, rfl⟩
        rw [ChainMSOFormula.qr_exSet]
        exact Nat.succ_le_succ (qr_hintikkaFormula t')
      · rw [ChainMSOFormula.qr_allSet]
        apply Nat.succ_le_succ
        apply ChainMSOFormula.qr_bigOr_le
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨t', _, rfl⟩
        exact qr_hintikkaFormula t'

/-- Computable truth evaluation of an MSO formula of quantifier rank `≤ r` on an `r`-type. -/
def evalFormula {k : ℕ} :
    {r m n : ℕ} → (φ : ChainMSOFormula k m n) → φ.qr ≤ r → MSOType k r m n → Bool
  | _, _, _, ChainMSOFormula.lt x y, _, t => t.atomic.ltRel x y
  | _, _, _, ChainMSOFormula.eq x y, _, t => t.atomic.eqRel x y
  | _, _, _, ChainMSOFormula.pred p x, _, t => t.atomic.predRel p x
  | _, _, _, ChainMSOFormula.mem x X, _, t => t.atomic.setRel X x
  | _, _, _, ChainMSOFormula.falsum, _, _ => false
  | _, _, _, ChainMSOFormula.imp φ ψ, hqr, t =>
      !(evalFormula φ (le_trans (le_max_left _ _) (by simpa using hqr)) t) ||
        evalFormula ψ (le_trans (le_max_right _ _) (by simpa using hqr)) t
  | 0, _, _, ChainMSOFormula.ex φ, hqr, _ => by
      simp at hqr
  | r + 1, m, n, ChainMSOFormula.ex φ, hqr, t =>
      ((allList k r (m + 1) n).filter (· ∈ t.2.1)).any
        (evalFormula φ (Nat.le_of_succ_le_succ (by simpa using hqr)))
  | 0, _, _, ChainMSOFormula.exSet φ, hqr, _ => by
      simp at hqr
  | r + 1, m, n, ChainMSOFormula.exSet φ, hqr, t =>
      ((allList k r m (n + 1)).filter (· ∈ t.2.2)).any
        (evalFormula φ (Nat.le_of_succ_le_succ (by simpa using hqr)))

end MSOType

/-! ### The `r`-Type of a Chain -/

/-- The `(r, m, n)`-type of a labelled chain `M` with assignments `(v, V)`. -/
noncomputable def chainType {k : ℕ} :
    (r : ℕ) → (M : Chain.{u} k) → {m n : ℕ} →
      (Fin m → M.carrier) → (Fin n → Set M.carrier) → MSOType k r m n
  | 0, M, _, _, v, V => AtomicType.ofChain M v V
  | r + 1, M, _, _, v, V => by
      classical
      exact
        (AtomicType.ofChain M v V,
          Finset.univ.filter fun t => ∃ a : M.carrier, chainType r M (Fin.snoc v a) V = t,
          Finset.univ.filter fun t => ∃ S : Set M.carrier, chainType r M v (Fin.snoc V S) = t)

/-- The `r`-sentence type `type^r(M)` of a `k`-labelled chain `M`. -/
@[expose]
noncomputable def chainSentType {k : ℕ} (r : ℕ) (M : Chain.{u} k) : MSOType k r 0 0 :=
  chainType r M Fin.elim0 Fin.elim0

@[simp]
theorem chainType_atomic {k r m n : ℕ} (M : Chain.{u} k)
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    (chainType r M v V).atomic = AtomicType.ofChain M v V := by
  cases r <;> rfl

theorem mem_chainType_foSet {k r m n : ℕ} (M : Chain.{u} k)
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) (t : MSOType k r (m + 1) n) :
    t ∈ (chainType (r + 1) M v V).2.1 ↔ ∃ a : M.carrier, chainType r M (Fin.snoc v a) V = t := by
  classical
  simp [chainType]

theorem mem_chainType_soSet {k r m n : ℕ} (M : Chain.{u} k)
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) (t : MSOType k r m (n + 1)) :
    t ∈ (chainType (r + 1) M v V).2.2 ↔
      ∃ S : Set M.carrier, chainType r M v (Fin.snoc V S) = t := by
  classical
  simp [chainType]

theorem chainType_proj {k : ℕ} :
    ∀ (r : ℕ) (M : Chain.{u} k) {m n : ℕ} (v : Fin m → M.carrier) (V : Fin n → Set M.carrier),
      (chainType (r + 1) M v V).proj = chainType r M v V
  | 0, _, _, _, _, _ => rfl
  | r + 1, M, m, n, v, V => by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext t
        simp only [MSOType.proj, Finset.mem_image, mem_chainType_foSet]
        constructor
        · rintro ⟨t', ⟨a, rfl⟩, rfl⟩
          exact ⟨a, (chainType_proj r M (Fin.snoc v a) V).symm⟩
        · rintro ⟨a, rfl⟩
          exact ⟨chainType (r + 1) M (Fin.snoc v a) V, ⟨a, rfl⟩,
            chainType_proj r M (Fin.snoc v a) V⟩
      · ext t
        simp only [MSOType.proj, Finset.mem_image, mem_chainType_soSet]
        constructor
        · rintro ⟨t', ⟨S, rfl⟩, rfl⟩
          exact ⟨S, (chainType_proj r M v (Fin.snoc V S)).symm⟩
        · rintro ⟨S, rfl⟩
          exact ⟨chainType (r + 1) M v (Fin.snoc V S), ⟨S, rfl⟩,
            chainType_proj r M v (Fin.snoc V S)⟩

theorem chainType_projLe {k m n : ℕ} (M : Chain.{u} k)
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂), (chainType r₂ M v V).projLe h = chainType r₁ M v V
  | r₁, 0, h => by
      have h0 : r₁ = 0 := Nat.le_zero.mp h
      subst h0
      rfl
  | r₁, r₂ + 1, h => by
      by_cases hEq : r₁ = r₂ + 1
      · subst hEq
        simp [MSOType.projLe]
      · rw [MSOType.projLe, dite_eq_right_of_eq_false (eq_false hEq)]
        rw [chainType_proj, chainType_projLe M v V]

theorem chainType_permute {k : ℕ} :
    ∀ (r : ℕ) (M : Chain.{u} k) {m m' n n' : ℕ} (e : Fin m ≃ Fin m') (e' : Fin n ≃ Fin n')
      (v : Fin m → M.carrier) (V : Fin n → Set M.carrier),
      chainType r M (v ∘ e.symm) (V ∘ e'.symm) = (chainType r M v V).permute e e'
  | 0, M, _, _, _, _, e, e', v, V => AtomicType.ofChain_permute M e e' v V
  | r + 1, M, m, m', n, n', e, e', v, V => by
      refine Prod.ext (AtomicType.ofChain_permute M e e' v V) (Prod.ext ?_ ?_)
      · ext t
        simp only [MSOType.permute, Finset.mem_image, mem_chainType_foSet]
        constructor
        · rintro ⟨a, rfl⟩
          refine ⟨chainType r M (Fin.snoc v a) V, ⟨a, rfl⟩, ?_⟩
          rw [← chainType_permute r M (MSOType.finSnocEquiv e) e']
          congr 1
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [MSOType.finSnocEquiv_symm_last]
          · intro j
            simp [MSOType.finSnocEquiv_symm_castSucc]
        · rintro ⟨t', ⟨a, rfl⟩, rfl⟩
          refine ⟨a, ?_⟩
          rw [← chainType_permute r M (MSOType.finSnocEquiv e) e']
          congr 1
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [MSOType.finSnocEquiv_symm_last]
          · intro j
            simp [MSOType.finSnocEquiv_symm_castSucc]
      · ext t
        simp only [MSOType.permute, Finset.mem_image, mem_chainType_soSet]
        constructor
        · rintro ⟨S, rfl⟩
          refine ⟨chainType r M v (Fin.snoc V S), ⟨S, rfl⟩, ?_⟩
          rw [← chainType_permute r M e (MSOType.finSnocEquiv e')]
          congr 1
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [MSOType.finSnocEquiv_symm_last]
          · intro j
            simp [MSOType.finSnocEquiv_symm_castSucc]
        · rintro ⟨t', ⟨S, rfl⟩, rfl⟩
          refine ⟨S, ?_⟩
          rw [← chainType_permute r M e (MSOType.finSnocEquiv e')]
          congr 1
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [MSOType.finSnocEquiv_symm_last]
          · intro j
            simp [MSOType.finSnocEquiv_symm_castSucc]

/-- Chain isomorphisms preserve `chainType`. -/
theorem chainType_congr {k : ℕ} {A : Chain.{u} k} {B : Chain.{v} k} (e : ChainEquiv A B) :
    ∀ (r : ℕ) {m n : ℕ} (v : Fin m → A.carrier) (V : Fin n → Set A.carrier),
      chainType r B (e.toOrderIso ∘ v) (fun j => e.toOrderIso '' V j) = chainType r A v V
  | 0, _, _, v, V => AtomicType.ofChain_congr e v V
  | r + 1, m, n, v, V => by
      refine Prod.ext (AtomicType.ofChain_congr e v V) (Prod.ext ?_ ?_)
      · ext t
        simp only [mem_chainType_foSet]
        constructor
        · rintro ⟨b, rfl⟩
          refine ⟨e.toOrderIso.symm b, ?_⟩
          rw [← chainType_congr e r]
          congr 1
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        · rintro ⟨a, rfl⟩
          refine ⟨e.toOrderIso a, ?_⟩
          rw [← chainType_congr e r]
          congr 1
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
      · ext t
        simp only [mem_chainType_soSet]
        constructor
        · rintro ⟨T, rfl⟩
          refine ⟨e.toOrderIso ⁻¹' T, ?_⟩
          rw [← chainType_congr e r]
          congr 1
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        · rintro ⟨S, rfl⟩
          refine ⟨e.toOrderIso '' S, ?_⟩
          rw [← chainType_congr e r]
          congr 1
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp

theorem chainSentType_congr {k : ℕ} {A : Chain.{u} k} {B : Chain.{v} k}
    (e : ChainEquiv A B) (r : ℕ) :
    chainSentType r B = chainSentType r A := by
  have h := chainType_congr e r Fin.elim0 Fin.elim0
  have hv : e.toOrderIso ∘ (Fin.elim0 : Fin 0 → A.carrier) = Fin.elim0 := by
    funext i; exact i.elim0
  have hV : (fun j : Fin 0 => e.toOrderIso '' (Fin.elim0 j)) = Fin.elim0 := by
    funext j; exact j.elim0
  simpa [chainSentType, hv, hV] using h

/-! ### Hintikka Partition Lemma (Lemma 2.2 / `lem:hintikka-partition`) -/

/-- The Hintikka formula of `t` holds in `(M, v, V)` iff `chainType r M v V = t`. -/
theorem realize_hintikkaFormula {k : ℕ} :
    ∀ {r m n : ℕ} (t : MSOType k r m n) (M : Chain.{u} k)
      (v : Fin m → M.carrier) (V : Fin n → Set M.carrier),
      t.hintikkaFormula.Realize M v V ↔ chainType r M v V = t
  | 0, _, _, a, M, v, V => AtomicType.realize_toFormula a v V
  | r + 1, m, n, (a, fs, ss), M, v, V => by
      simp only [MSOType.hintikkaFormula, ChainMSOFormula.realize_bigAnd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, AtomicType.realize_toFormula,
        ChainMSOFormula.realize_all, ChainMSOFormula.realize_allSet, ChainMSOFormula.realize_bigOr,
        List.mem_map, List.mem_filter, MSOType.mem_allList, true_and, decide_eq_true_eq,
        exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      simp only [ChainMSOFormula.realize_ex, ChainMSOFormula.realize_exSet, realize_hintikkaFormula]
      constructor
      · rintro ⟨hAtom, hFoSub, hFoSup, hSoSub, hSoSup⟩
        refine Prod.ext hAtom (Prod.ext ?_ ?_)
        · ext t'
          rw [mem_chainType_foSet]
          constructor
          · rintro ⟨x, rfl⟩
            obtain ⟨t₀, ht₀, hEq⟩ := hFoSup x
            rwa [hEq]
          · intro ht'
            exact hFoSub t' ht'
        · ext t'
          rw [mem_chainType_soSet]
          constructor
          · rintro ⟨S, rfl⟩
            obtain ⟨t₀, ht₀, hEq⟩ := hSoSup S
            rwa [hEq]
          · intro ht'
            exact hSoSub t' ht'
      · intro hEq
        have hAtom : AtomicType.ofChain M v V = a := congrArg Prod.fst hEq
        have hFo : (chainType (r + 1) M v V).2.1 = fs := congrArg (fun p => p.2.1) hEq
        have hSo : (chainType (r + 1) M v V).2.2 = ss := congrArg (fun p => p.2.2) hEq
        refine ⟨hAtom, ?_, ?_, ?_, ?_⟩
        · intro t' ht'
          rw [← hFo, mem_chainType_foSet] at ht'
          exact ht'
        · intro x
          refine ⟨chainType r M (Fin.snoc v x) V, ?_, rfl⟩
          rw [← hFo, mem_chainType_foSet]
          exact ⟨x, rfl⟩
        · intro t' ht'
          rw [← hSo, mem_chainType_soSet] at ht'
          exact ht'
        · intro S
          refine ⟨chainType r M v (Fin.snoc V S), ?_, rfl⟩
          rw [← hSo, mem_chainType_soSet]
          exact ⟨S, rfl⟩

/-- Satisfaction of any MSO formula of quantifier rank `≤ r` is determined by `evalFormula` on
`chainType r M v V`. -/
theorem realize_iff_evalFormula {k : ℕ} :
    ∀ {r m n : ℕ} (φ : ChainMSOFormula k m n) (hqr : φ.qr ≤ r) (M : Chain.{u} k)
      (v : Fin m → M.carrier) (V : Fin n → Set M.carrier),
      φ.Realize M v V ↔ MSOType.evalFormula φ hqr (chainType r M v V) = true
  | _, _, _, ChainMSOFormula.lt x y, _, M, v, V => by
      classical
      simp [MSOType.evalFormula, AtomicType.ofChain]
  | _, _, _, ChainMSOFormula.eq x y, _, M, v, V => by
      classical
      simp [MSOType.evalFormula, AtomicType.ofChain]
  | _, _, _, ChainMSOFormula.pred p x, _, M, v, V => by
      classical
      simp [MSOType.evalFormula, AtomicType.ofChain]
  | _, _, _, ChainMSOFormula.mem x X, _, M, v, V => by
      classical
      simp [MSOType.evalFormula, AtomicType.ofChain]
  | _, _, _, ChainMSOFormula.falsum, _, _, _, _ => by
      simp [MSOType.evalFormula]
  | r, _, _, ChainMSOFormula.imp φ ψ, hqr, M, v, V => by
      simp only [ChainMSOFormula.realize_imp, MSOType.evalFormula, Bool.or_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      rw [realize_iff_evalFormula φ (le_trans (le_max_left _ _) (by simpa using hqr)) M v V,
        realize_iff_evalFormula ψ (le_trans (le_max_right _ _) (by simpa using hqr)) M v V]
      tauto
  | 0, _, _, ChainMSOFormula.ex φ, hqr, _, _, _ => by
      simp at hqr
  | r + 1, m, n, ChainMSOFormula.ex φ, hqr, M, v, V => by
      simp only [ChainMSOFormula.realize_ex, MSOType.evalFormula, List.any_eq_true,
        List.mem_filter, MSOType.mem_allList, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨chainType r M (Fin.snoc v a) V, (mem_chainType_foSet M v V _).mpr ⟨a, rfl⟩, ?_⟩
        exact (realize_iff_evalFormula φ
          (Nat.le_of_succ_le_succ (by simpa using hqr)) M (Fin.snoc v a) V).mp ha
      · rintro ⟨t', ht', hev⟩
        obtain ⟨a, rfl⟩ := (mem_chainType_foSet M v V t').mp ht'
        exact ⟨a, (realize_iff_evalFormula φ
          (Nat.le_of_succ_le_succ (by simpa using hqr)) M _ _).mpr hev⟩
  | 0, _, _, ChainMSOFormula.exSet φ, hqr, _, _, _ => by
      simp at hqr
  | r + 1, m, n, ChainMSOFormula.exSet φ, hqr, M, v, V => by
      simp only [ChainMSOFormula.realize_exSet, MSOType.evalFormula, List.any_eq_true,
        List.mem_filter, MSOType.mem_allList, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨S, hS⟩
        refine ⟨chainType r M v (Fin.snoc V S), (mem_chainType_soSet M v V _).mpr ⟨S, rfl⟩, ?_⟩
        exact (realize_iff_evalFormula φ
          (Nat.le_of_succ_le_succ (by simpa using hqr)) M v (Fin.snoc V S)).mp hS
      · rintro ⟨t', ht', hev⟩
        obtain ⟨S, rfl⟩ := (mem_chainType_soSet M v V t').mp ht'
        exact ⟨S, (realize_iff_evalFormula φ
          (Nat.le_of_succ_le_succ (by simpa using hqr)) M _ _).mpr hev⟩

/-- Two chains with the same `r`-type satisfy the same formulas of quantifier rank `≤ r`. -/
theorem realize_iff_of_chainType_eq {k r m n : ℕ} {A : Chain.{u} k} {B : Chain.{v} k}
    {vA : Fin m → A.carrier} {vB : Fin m → B.carrier}
    {VA : Fin n → Set A.carrier} {VB : Fin n → Set B.carrier}
    (h : chainType r A vA VA = chainType r B vB VB)
    {φ : ChainMSOFormula k m n} (hqr : φ.qr ≤ r) :
    φ.Realize A vA VA ↔ φ.Realize B vB VB := by
  rw [realize_iff_evalFormula φ hqr A vA VA, realize_iff_evalFormula φ hqr B vB VB, h]

/-- Computable finite list of Hintikka sentences `H^r_k ⊆ Form^r_k`
(Lemma 2.2 / `lem:hintikka-partition`). -/
def hintikkaList (k r : ℕ) : List (ChainMSOSentence k) :=
  (MSOType.allList k r 0 0).map MSOType.hintikkaFormula

/-- Computable finite set `H^r_k` of Hintikka sentences (Lemma 2.2). -/
def hintikkaSet (k r : ℕ) : Finset (ChainMSOSentence k) :=
  (hintikkaList k r).toFinset

/-- Computable list `H_φ ⊆ H^r_k` of Hintikka sentences whose disjunction is equivalent to `φ`
(Lemma 2.2(3)). -/
def hintikkaDecompList {k : ℕ} (r : ℕ) (φ : ChainMSOSentence k) (hqr : φ.qr ≤ r) :
    List (ChainMSOSentence k) :=
  ((MSOType.allList k r 0 0).filter (MSOType.evalFormula φ hqr)).map MSOType.hintikkaFormula

/-- Computable finite subset `H_φ ⊆ H^r_k` for a sentence `φ ∈ Form^r_k` (Lemma 2.2(3)). -/
def hintikkaDecomp {k : ℕ} (r : ℕ) (φ : ChainMSOSentence k) (hqr : φ.qr ≤ r) :
    Finset (ChainMSOSentence k) :=
  (hintikkaDecompList r φ hqr).toFinset

theorem hintikka_mem_qr_le {k r : ℕ} {τ : ChainMSOSentence k} (hτ : τ ∈ hintikkaSet k r) :
    τ.qr ≤ r := by
  rw [hintikkaSet, List.mem_toFinset, hintikkaList, List.mem_map] at hτ
  rcases hτ with ⟨t, _, rfl⟩
  exact MSOType.qr_hintikkaFormula t

/-- Lemma 2.2(1) (`lem:hintikka-partition`): `⋁_{τ ∈ H^r_k} τ` is valid over all `k`-chains. -/
theorem hintikka_partition_valid {k r : ℕ} (M : Chain.{u} k) :
    (ChainMSOFormula.bigOr (hintikkaList k r)).Realize M Fin.elim0 Fin.elim0 := by
  rw [ChainMSOFormula.realize_bigOr]
  refine ⟨(chainSentType r M).hintikkaFormula, ?_,
    (realize_hintikkaFormula _ M Fin.elim0 Fin.elim0).mpr rfl⟩
  exact List.mem_map.mpr ⟨chainSentType r M, MSOType.mem_allList k _, rfl⟩

/-- Lemma 2.2(2) (`lem:hintikka-partition`): distinct sentences in `H^r_k` have unsatisfiable
conjunction. -/
theorem hintikka_partition_disjoint {k r : ℕ} {τ₁ τ₂ : ChainMSOSentence k}
    (h₁ : τ₁ ∈ hintikkaSet k r) (h₂ : τ₂ ∈ hintikkaSet k r) (hne : τ₁ ≠ τ₂)
    (M : Chain.{u} k) :
    ¬ (τ₁.and τ₂).Realize M Fin.elim0 Fin.elim0 := by
  rw [hintikkaSet, List.mem_toFinset, hintikkaList, List.mem_map] at h₁ h₂
  rcases h₁ with ⟨t₁, _, rfl⟩
  rcases h₂ with ⟨t₂, _, rfl⟩
  rw [ChainMSOFormula.realize_and, realize_hintikkaFormula, realize_hintikkaFormula]
  rintro ⟨ht₁, ht₂⟩
  exact hne (congrArg MSOType.hintikkaFormula (ht₁.symm.trans ht₂))

/-- Lemma 2.2(3) (`lem:hintikka-partition`): `φ ∈ Form^r_k` is equivalent to the disjunction
of the effectively computed subset `H_φ ⊆ H^r_k`. -/
theorem hintikka_equiv_decomp {k r : ℕ} (φ : ChainMSOSentence k) (hqr : φ.qr ≤ r)
    (M : Chain.{u} k) :
    φ.Realize M Fin.elim0 Fin.elim0 ↔
      (ChainMSOFormula.bigOr (hintikkaDecompList r φ hqr)).Realize M Fin.elim0 Fin.elim0 := by
  rw [realize_iff_evalFormula φ hqr M Fin.elim0 Fin.elim0, ChainMSOFormula.realize_bigOr]
  simp only [hintikkaDecompList, List.mem_map, List.mem_filter, MSOType.mem_allList, true_and,
    exists_exists_and_eq_and, realize_hintikkaFormula]
  constructor
  · intro h
    exact ⟨chainSentType r M, h, rfl⟩
  · rintro ⟨t, ht, hEq⟩
    rwa [← hEq] at ht

theorem hintikkaDecomp_subset {k r : ℕ} (φ : ChainMSOSentence k) (hqr : φ.qr ≤ r) :
    hintikkaDecomp r φ hqr ⊆ hintikkaSet k r := by
  intro τ hτ
  rw [hintikkaDecomp, List.mem_toFinset, hintikkaDecompList, List.mem_map] at hτ
  rcases hτ with ⟨t, _, rfl⟩
  rw [hintikkaSet, List.mem_toFinset, hintikkaList, List.mem_map]
  exact ⟨t, MSOType.mem_allList k t, rfl⟩

/-! ### Sum of Types (Proposition 2.3 / `prop:congr`) -/

/-- Reindexing equivalence moving the last variable of the left block `Fin (m₁ + 1) + Fin m₂`
to the final slot `Fin ((m₁ + m₂) + 1)`. -/
private def leftSnocEquiv (m₁ m₂ : ℕ) : Fin ((m₁ + 1) + m₂) ≃ Fin ((m₁ + m₂) + 1) where
  toFun := Fin.addCases
    (Fin.lastCases (Fin.last (m₁ + m₂)) fun i => (Fin.castAdd m₂ i).castSucc)
    (fun j => (Fin.natAdd m₁ j).castSucc)
  invFun := Fin.lastCases
    (Fin.castAdd m₂ (Fin.last m₁))
    (Fin.addCases (fun i => Fin.castAdd m₂ i.castSucc) (fun j => Fin.natAdd (m₁ + 1) j))
  left_inv x := by
    refine Fin.addCases ?_ ?_ x
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro i₀
        simp
    · intro j
      dsimp only
      rw [Fin.addCases_right, Fin.lastCases_castSucc, Fin.addCases_right]
  right_inv y := by
    refine Fin.lastCases ?_ ?_ y
    · simp
    · intro y₀
      refine Fin.addCases ?_ ?_ y₀
      · intro i
        simp
      · intro j
        dsimp only
        rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.addCases_right]

/-- Computable sum of MSO types corresponding to concatenation of chains `A + B`
(Proposition 2.3 / `prop:congr`). -/
def addType {k : ℕ} :
    {r m₁ m₂ n : ℕ} → MSOType k r m₁ n → MSOType k r m₂ n → MSOType k r (m₁ + m₂) n
  | 0, _, _, _, a₁, a₂ => AtomicType.add a₁ a₂
  | _ + 1, m₁, m₂, _, t₁, t₂ =>
      let foLeft := t₁.2.1.image fun t₁' => (addType t₁' t₂.proj).permute
        (leftSnocEquiv m₁ m₂) (Equiv.refl _)
      let foRight := t₂.2.1.image fun t₂' => addType t₁.proj t₂'
      let soBoth := (t₁.2.2 ×ˢ t₂.2.2).image fun p => addType p.1 p.2
      (AtomicType.add t₁.1 t₂.1, foLeft ∪ foRight, soBoth)

/-- Computable binary sum `+` on `r`-sentence types (`m = n = 0`). -/
@[expose]
def addSentType {k r : ℕ} (t₁ t₂ : MSOType k r 0 0) : MSOType k r 0 0 :=
  addType t₁ t₂

private theorem permute_proj {k : ℕ} :
    ∀ {r a b c d : ℕ} (e : Fin a ≃ Fin b) (e' : Fin c ≃ Fin d) (x : MSOType k (r + 1) a c),
      (x.permute e e').proj = x.proj.permute e e'
  | 0, _, _, _, _, _, _, _ => rfl
  | r + 1, _, _, _, _, e, e', x => by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext y
        change y ∈ (x.2.1.image (MSOType.permute (MSOType.finSnocEquiv e) e')).image
            MSOType.proj ↔
          y ∈ (x.2.1.image MSOType.proj).image (MSOType.permute (MSOType.finSnocEquiv e) e')
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t.proj, ⟨t, ht, rfl⟩, (permute_proj (MSOType.finSnocEquiv e) e' t).symm⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t.permute (MSOType.finSnocEquiv e) e', ⟨t, ht, rfl⟩,
            permute_proj (MSOType.finSnocEquiv e) e' t⟩
      · ext y
        change y ∈ (x.2.2.image (MSOType.permute e (MSOType.finSnocEquiv e'))).image
            MSOType.proj ↔
          y ∈ (x.2.2.image MSOType.proj).image (MSOType.permute e (MSOType.finSnocEquiv e'))
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t.proj, ⟨t, ht, rfl⟩, (permute_proj e (MSOType.finSnocEquiv e') t).symm⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t.permute e (MSOType.finSnocEquiv e'), ⟨t, ht, rfl⟩,
            permute_proj e (MSOType.finSnocEquiv e') t⟩

/-- Projection commutes with `addType`. -/
theorem addType_proj {k : ℕ} :
    ∀ {r m₁ m₂ n : ℕ} (t₁ : MSOType k (r + 1) m₁ n) (t₂ : MSOType k (r + 1) m₂ n),
      (addType t₁ t₂).proj = addType t₁.proj t₂.proj
  | 0, _, _, _, _, _ => rfl
  | r + 1, m₁, m₂, n, t₁, t₂ => by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext t
        change t ∈ ((t₁.2.1.image fun t₁' =>
              (addType t₁' t₂.proj).permute (leftSnocEquiv m₁ m₂) (Equiv.refl _)) ∪
            (t₂.2.1.image fun t₂' => addType (m₁ := m₁) (m₂ := m₂ + 1) t₁.proj t₂')).image
              MSOType.proj ↔
          t ∈ ((t₁.2.1.image MSOType.proj).image fun t₁' =>
              (addType t₁' t₂.proj.proj).permute (leftSnocEquiv m₁ m₂) (Equiv.refl _)) ∪
            ((t₂.2.1.image MSOType.proj).image fun t₂' =>
              addType (m₁ := m₁) (m₂ := m₂ + 1) t₁.proj.proj t₂')
        simp only [Finset.image_union, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨_, ⟨t₁', ht₁', rfl⟩, rfl⟩ | ⟨_, ⟨t₂', ht₂', rfl⟩, rfl⟩)
          · left
            refine ⟨t₁'.proj, ⟨t₁', ht₁', rfl⟩, ?_⟩
            rw [permute_proj, addType_proj]
          · right
            refine ⟨t₂'.proj, ⟨t₂', ht₂', rfl⟩, ?_⟩
            rw [addType_proj]
        · rintro (⟨_, ⟨t₁', ht₁', rfl⟩, rfl⟩ | ⟨_, ⟨t₂', ht₂', rfl⟩, rfl⟩)
          · left
            refine ⟨(addType t₁' t₂.proj).permute (leftSnocEquiv m₁ m₂) (Equiv.refl _),
              ⟨t₁', ht₁', rfl⟩, ?_⟩
            rw [permute_proj, addType_proj]
          · right
            refine ⟨addType (m₁ := m₁) (m₂ := m₂ + 1) t₁.proj t₂', ⟨t₂', ht₂', rfl⟩, ?_⟩
            rw [addType_proj]
      · ext t
        change t ∈ ((t₁.2.2 ×ˢ t₂.2.2).image fun p => addType p.1 p.2).image MSOType.proj ↔
          t ∈ ((t₁.2.2.image MSOType.proj ×ˢ t₂.2.2.image MSOType.proj).image fun p =>
            addType p.1 p.2)
        simp only [Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨_, ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩, rfl⟩
          exact ⟨(s₁.proj, s₂.proj), ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, rfl⟩⟩, (addType_proj s₁ s₂).symm⟩
        · rintro ⟨⟨u₁, u₂⟩, ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, rfl⟩⟩, rfl⟩
          exact ⟨addType s₁ s₂, ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, rfl⟩, addType_proj s₁ s₂⟩

/-- Helper lemma: appending left-inserted element in `A + B` matches `leftSnocEquiv`. -/
private theorem append_snoc_left_eq {A B : Type*} {m₁ m₂ : ℕ}
    (v₁ : Fin m₁ → A) (v₂ : Fin m₂ → B) (a : A) :
    Fin.snoc (Fin.append (Sum.inlₗ ∘ v₁) (Sum.inrₗ ∘ v₂)) (Sum.inlₗ a) =
      Fin.append (Sum.inlₗ ∘ Fin.snoc v₁ a) (Sum.inrₗ ∘ v₂) ∘ (leftSnocEquiv m₁ m₂).symm := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [leftSnocEquiv]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i₀
      simp [leftSnocEquiv]
    · intro j₀
      rw [Fin.snoc_castSucc, Fin.append_right, Function.comp_apply]
      change (Sum.inrₗ ∘ v₂) j₀ =
        Fin.append (Sum.inlₗ ∘ Fin.snoc v₁ a) (Sum.inrₗ ∘ v₂)
          ((leftSnocEquiv m₁ m₂).symm (Fin.natAdd m₁ j₀).castSucc)
      dsimp only [leftSnocEquiv, Equiv.coe_fn_symm_mk]
      rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.append_right]

/-- Helper lemma: appending right-inserted element in `A + B`. -/
private theorem append_snoc_right_eq {A B : Type*} {m₁ m₂ : ℕ}
    (v₁ : Fin m₁ → A) (v₂ : Fin m₂ → B) (b : B) :
    Fin.snoc (Fin.append (Sum.inlₗ ∘ v₁) (Sum.inrₗ ∘ v₂)) (Sum.inrₗ b) =
      Fin.append (Sum.inlₗ ∘ v₁) (Sum.inrₗ ∘ Fin.snoc v₂ b) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    have hl : (Fin.last (m₁ + m₂) : Fin (m₁ + (m₂ + 1))) = Fin.natAdd m₁ (Fin.last m₂) := by
      ext; simp
    change _ = Fin.append (Sum.inlₗ ∘ v₁) (Sum.inrₗ ∘ Fin.snoc v₂ b) (Fin.last (m₁ + m₂))
    rw [hl, Fin.append_right, Function.comp_apply, Fin.snoc_last]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i₀
      have hc : (Fin.castAdd m₂ i₀).castSucc = Fin.castAdd (m₂ + 1) i₀ := rfl
      rw [Fin.snoc_castSucc, hc, Fin.append_left, Fin.append_left]
    · intro j₀
      have hc : (Fin.natAdd m₁ j₀).castSucc = Fin.natAdd m₁ j₀.castSucc := by ext; simp
      rw [Fin.snoc_castSucc, hc, Fin.append_right, Fin.append_right,
        Function.comp_apply, Function.comp_apply, Fin.snoc_castSucc]

/-- Proposition 2.3 (`prop:congr`, full form with free variables): the `(r, m₁ + m₂, n)`-type
of `A + B` equals `addType` of the `r`-types of `A` and `B`. -/
theorem chainType_sum {k : ℕ} :
    ∀ (r : ℕ) (A B : Chain.{u} k) {m₁ m₂ n : ℕ}
      (v₁ : Fin m₁ → A.carrier) (v₂ : Fin m₂ → B.carrier)
      (V₁ : Fin n → Set A.carrier) (V₂ : Fin n → Set B.carrier),
      chainType r (A.sum B)
        (Fin.append (Sum.inlₗ ∘ v₁) (Sum.inrₗ ∘ v₂))
        (fun j => Sum.inlₗ '' V₁ j ∪ Sum.inrₗ '' V₂ j) =
        addType (chainType r A v₁ V₁) (chainType r B v₂ V₂)
  | 0, A, B, _, _, _, v₁, v₂, V₁, V₂ => AtomicType.ofChain_sum A B v₁ v₂ V₁ V₂
  | r + 1, A, B, m₁, m₂, n, v₁, v₂, V₁, V₂ => by
      refine Prod.ext (AtomicType.ofChain_sum A B v₁ v₂ V₁ V₂) (Prod.ext ?_ ?_)
      · ext t
        simp only [addType, Finset.mem_union, Finset.mem_image, mem_chainType_foSet,
          chainType_proj]
        constructor
        · rintro ⟨x, rfl⟩
          cases x with
          | inl a =>
            left
            refine ⟨chainType r A (Fin.snoc v₁ a) V₁, ⟨a, rfl⟩, ?_⟩
            rw [← chainType_sum r A B (Fin.snoc v₁ a) v₂ V₁ V₂,
              ← chainType_permute r (A.sum B) (leftSnocEquiv m₁ m₂) (Equiv.refl (Fin n))]
            congr 1
            exact (append_snoc_left_eq v₁ v₂ a).symm
          | inr b =>
            right
            refine ⟨chainType r B (Fin.snoc v₂ b) V₂, ⟨b, rfl⟩, ?_⟩
            rw [← chainType_sum r A B v₁ (Fin.snoc v₂ b) V₁ V₂]
            congr 1
            exact (append_snoc_right_eq v₁ v₂ b).symm
        · rintro (⟨t₁', ⟨a, rfl⟩, rfl⟩ | ⟨t₂', ⟨b, rfl⟩, rfl⟩)
          · refine ⟨Sum.inlₗ a, ?_⟩
            rw [← chainType_sum r A B (Fin.snoc v₁ a) v₂ V₁ V₂,
              ← chainType_permute r (A.sum B) (leftSnocEquiv m₁ m₂) (Equiv.refl (Fin n))]
            congr 1
            exact append_snoc_left_eq v₁ v₂ a
          · refine ⟨Sum.inrₗ b, ?_⟩
            rw [← chainType_sum r A B v₁ (Fin.snoc v₂ b) V₁ V₂]
            congr 1
            exact append_snoc_right_eq v₁ v₂ b
      · ext t
        simp only [addType, Finset.mem_image, Finset.mem_product, mem_chainType_soSet]
        constructor
        · rintro ⟨S, rfl⟩
          let S₁ : Set A.carrier := Sum.inlₗ ⁻¹' S
          let S₂ : Set B.carrier := Sum.inrₗ ⁻¹' S
          refine ⟨(chainType r A v₁ (Fin.snoc V₁ S₁), chainType r B v₂ (Fin.snoc V₂ S₂)),
            ⟨⟨S₁, rfl⟩, ⟨S₂, rfl⟩⟩, ?_⟩
          rw [← chainType_sum r A B v₁ v₂ (Fin.snoc V₁ S₁) (Fin.snoc V₂ S₂)]
          congr 1
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last]
            ext x
            cases x with
            | inl a =>
              constructor
              · rintro (⟨a', ha', h⟩ | ⟨b', _, h⟩)
                · exact (Sum.inl.inj (toLex.injective h)) ▸ ha'
                · cases toLex.injective h
              · intro ha
                exact Or.inl ⟨a, ha, rfl⟩
            | inr b =>
              constructor
              · rintro (⟨a', _, h⟩ | ⟨b', hb', h⟩)
                · cases toLex.injective h
                · exact (Sum.inr.inj (toLex.injective h)) ▸ hb'
              · intro hb
                exact Or.inr ⟨b, hb, rfl⟩
          · intro j₀
            simp only [Fin.snoc_castSucc]
        · rintro ⟨⟨t₁', t₂'⟩, ⟨⟨S₁, rfl⟩, ⟨S₂, rfl⟩⟩, rfl⟩
          refine ⟨Sum.inlₗ '' S₁ ∪ Sum.inrₗ '' S₂, ?_⟩
          rw [← chainType_sum r A B v₁ v₂ (Fin.snoc V₁ S₁) (Fin.snoc V₂ S₂)]
          congr 1
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp

/-- Proposition 2.3 (`prop:congr`): for every `r`, `type^r(A + B) = type^r(A) + type^r(B)`. -/
theorem chainSentType_sum {k : ℕ} (r : ℕ) (A B : Chain.{u} k) :
    chainSentType r (A.sum B) = addSentType (chainSentType r A) (chainSentType r B) := by
  have h := chainType_sum r A B Fin.elim0 Fin.elim0
    (Fin.elim0 : Fin 0 → Set A.carrier) (Fin.elim0 : Fin 0 → Set B.carrier)
  rw [chainSentType, addSentType, chainSentType, chainSentType, ← h]
  congr 1 <;> (funext i; exact i.elim0)

/-- `projLe` commutes with `addType`. -/
theorem addType_projLe {k m₁ m₂ n : ℕ} :
    ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (t₁ : MSOType k r₂ m₁ n) (t₂ : MSOType k r₂ m₂ n),
      (addType t₁ t₂).projLe h = addType (t₁.projLe h) (t₂.projLe h)
  | r₁, 0, h, t₁, t₂ => by
      have h0 : r₁ = 0 := Nat.le_zero.mp h
      subst h0
      rfl
  | r₁, r₂ + 1, h, t₁, t₂ => by
      by_cases hEq : r₁ = r₂ + 1
      · subst hEq
        simp [MSOType.projLe]
      · have hle : r₁ ≤ r₂ := by omega
        simp only [MSOType.projLe, hEq, ↓reduceDIte]
        rw [addType_proj, addType_projLe hle]

/-- Sentence-type specialization of `addType_projLe`. -/
theorem addSentType_projLe {k : ℕ} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (t₁ t₂ : MSOType k r₂ 0 0) :
    (addSentType t₁ t₂).projLe h = addSentType (t₁.projLe h) (t₂.projLe h) :=
  addType_projLe h t₁ t₂

/-- The `r`-type of the empty chain (computable). -/
def emptyType (k : ℕ) : (r n : ℕ) → MSOType k r 0 n
  | 0, n => AtomicType.zero k n
  | r + 1, n => (AtomicType.zero k n, ∅, {emptyType k r (n + 1)})

theorem chainType_empty {k : ℕ} :
    ∀ (r n : ℕ) (V : Fin n → Set (Chain.empty k).carrier),
      chainType r (Chain.empty k) Fin.elim0 V = emptyType k r n
  | 0, n, _ => @Subsingleton.elim (AtomicType k 0 n) _ _ _
  | r + 1, n, V => by
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)
      · ext t
        simp only [emptyType, Finset.notMem_empty, iff_false, mem_chainType_foSet]
        rintro ⟨x, _⟩
        exact x.elim
      · ext t
        simp only [emptyType, Finset.mem_singleton, mem_chainType_soSet]
        constructor
        · rintro ⟨S, rfl⟩
          exact chainType_empty r (n + 1) (Fin.snoc V S)
        · rintro rfl
          exact ⟨∅, chainType_empty r (n + 1) (Fin.snoc V ∅)⟩

theorem chainSentType_empty {k : ℕ} (r : ℕ) :
    chainSentType r (Chain.empty k) = emptyType k r 0 :=
  chainType_empty r 0 Fin.elim0

end Papers.arxiv_2605_18248

end
