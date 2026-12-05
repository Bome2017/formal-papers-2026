module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Basic.Countable.Defs

/-!
# Syntax of Second-Order Tense Logic

Formalizes Section 2.1 of `arXiv:2602.06253v1`: formulas of second-order tense logic with
propositional symbols (`prop`), second-order variables represented via de Bruijn indices (`bvar`),
implication (`imp`), forward and backward boxes (`box`, `bbox`), and universal second-order
quantification (`all`). Also provides parallel and single-variable capture-avoiding substitution,
propositional-symbol sets, derived impredicative connectives (`bot`, `neg`, `top`, `or`, `and`,
`iff`, `ex`, `dia`, `bdia`), the Gödel–Gentzen negative translation (`negTrans`), and a computable
encoding yielding `Countable` and `LinearOrder` instances on `Formula`.
-/

namespace Papers.arxiv_2602_06253

public section

/-- Second-order tense formulas in the minimal negative basis `{→, □, ■, ∀}`, using natural
numbers for propositional symbols and de Bruijn indices for bound second-order variables. -/
inductive Formula : Type
  | prop : ℕ → Formula
  | bvar : ℕ → Formula
  | imp : Formula → Formula → Formula
  | box : Formula → Formula
  | bbox : Formula → Formula
  | all : Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

/-- Structural size of a formula (invariant under propositional-symbol renaming and shifting). -/
@[expose] public def size : Formula → ℕ
  | prop _ => 1
  | bvar _ => 1
  | imp A B => A.size + B.size + 1
  | box A => A.size + 1
  | bbox A => A.size + 1
  | all A => A.size + 1

@[simp] theorem size_prop (P : ℕ) : (prop P).size = 1 := rfl
@[simp] theorem size_bvar (i : ℕ) : (bvar i).size = 1 := rfl
@[simp] theorem size_imp (A B : Formula) : (imp A B).size = A.size + B.size + 1 := rfl
@[simp] theorem size_box (A : Formula) : (box A).size = A.size + 1 := rfl
@[simp] theorem size_bbox (A : Formula) : (bbox A).size = A.size + 1 := rfl
@[simp] theorem size_all (A : Formula) : (all A).size = A.size + 1 := rfl

theorem size_pos (A : Formula) : 0 < A.size := by
  cases A <;> simp

/-- Computable injective encoding of `Formula` into `ℕ` using Cantor pairing. -/
def encode : Formula → ℕ
  | prop n => Nat.pair 0 n
  | bvar n => Nat.pair 1 n
  | imp A B => Nat.pair 2 (Nat.pair A.encode B.encode)
  | box A => Nat.pair 3 A.encode
  | bbox A => Nat.pair 4 A.encode
  | all A => Nat.pair 5 A.encode

theorem encode_injective : Function.Injective encode := by
  intro A
  induction A with
  | prop n =>
    intro B h
    cases B <;> simp only [encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg prop h.2
  | bvar n =>
    intro B h
    cases B <;> simp only [encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg bvar h.2
  | imp A₁ A₂ ih₁ ih₂ =>
    intro B h
    cases B <;> simp only [encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg₂ imp (ih₁ h.2.1) (ih₂ h.2.2)
  | box A ih =>
    intro B h
    cases B <;> simp only [encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg box (ih h.2)
  | bbox A ih =>
    intro B h
    cases B <;> simp only [encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg bbox (ih h.2)
  | all A ih =>
    intro B h
    cases B <;> simp only [encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    exact congrArg all (ih h.2)

instance instCountableFormula : Countable Formula :=
  Function.Injective.countable encode_injective

instance instLinearOrderFormula : LinearOrder Formula :=
  LinearOrder.lift' encode encode_injective

/-- `ClosedAt k A` holds when every free de Bruijn variable index in `A` is strictly below `k`. -/
@[expose] public def ClosedAt : ℕ → Formula → Prop
  | _, prop _ => True
  | k, bvar i => i < k
  | k, imp A B => ClosedAt k A ∧ ClosedAt k B
  | k, box A => ClosedAt k A
  | k, bbox A => ClosedAt k A
  | k, all A => ClosedAt (k + 1) A

instance instDecidableClosedAt : (k : ℕ) → (A : Formula) → Decidable (ClosedAt k A)
  | _, prop _ => isTrue trivial
  | k, bvar i => inferInstanceAs (Decidable (i < k))
  | k, imp A B =>
    let _ := instDecidableClosedAt k A
    let _ := instDecidableClosedAt k B
    inferInstanceAs (Decidable (ClosedAt k A ∧ ClosedAt k B))
  | k, box A => instDecidableClosedAt k A
  | k, bbox A => instDecidableClosedAt k A
  | k, all A => instDecidableClosedAt (k + 1) A

/-- A formula is closed (a sentence) when it has no free second-order variables. -/
abbrev IsClosed (A : Formula) : Prop := ClosedAt 0 A

theorem isClosed_imp {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    (imp A B).IsClosed := ⟨hA, hB⟩

theorem isClosed_box {A : Formula} (hA : A.IsClosed) : (box A).IsClosed := hA

theorem isClosed_bbox {A : Formula} (hA : A.IsClosed) : (bbox A).IsClosed := hA

theorem isClosed_all {A : Formula} (hA : ClosedAt 1 A) : (all A).IsClosed := hA

theorem ClosedAt.mono {k m : ℕ} {A : Formula} (h : ClosedAt k A) (hkm : k ≤ m) :
    ClosedAt m A := by
  induction A generalizing k m with
  | prop _ => trivial
  | bvar i => exact Nat.lt_of_lt_of_le h hkm
  | imp A B ihA ihB => exact ⟨ihA h.1 hkm, ihB h.2 hkm⟩
  | box A ih => exact ih h hkm
  | bbox A ih => exact ih h hkm
  | all A ih => exact ih h (Nat.add_le_add_right hkm 1)

/-- Shift de Bruijn indices `≥ c` up by `d`. -/
@[expose] public def shift (d c : ℕ) : Formula → Formula
  | prop P => prop P
  | bvar i => if c ≤ i then bvar (i + d) else bvar i
  | imp A B => imp (shift d c A) (shift d c B)
  | box A => box (shift d c A)
  | bbox A => bbox (shift d c A)
  | all A => all (shift d (c + 1) A)

@[simp] theorem shift_prop (d c P : ℕ) : shift d c (prop P) = prop P := rfl
@[simp] theorem shift_imp (d c : ℕ) (A B : Formula) :
    shift d c (imp A B) = imp (shift d c A) (shift d c B) := rfl
@[simp] theorem shift_box (d c : ℕ) (A : Formula) : shift d c (box A) = box (shift d c A) := rfl
@[simp] theorem shift_bbox (d c : ℕ) (A : Formula) :
    shift d c (bbox A) = bbox (shift d c A) := rfl
@[simp] theorem shift_all (d c : ℕ) (A : Formula) :
    shift d c (all A) = all (shift d (c + 1) A) := rfl

@[simp] theorem size_shift (d c : ℕ) (A : Formula) : (shift d c A).size = A.size := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i => by_cases h : c ≤ i <;> simp [shift, h]
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih => simp [ih]

@[simp] theorem shift_zero (c : ℕ) (A : Formula) : shift 0 c A = A := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i => simp [shift]
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih => simp [ih]

theorem shift_closedAt {d c : ℕ} {A : Formula} (h : ClosedAt c A) : shift d c A = A := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i =>
    have hlt : i < c := h
    simp [shift, Nat.not_le_of_lt hlt]
  | imp A B ihA ihB => simp [ihA h.1, ihB h.2]
  | box A ih => simp [ih h]
  | bbox A ih => simp [ih h]
  | all A ih => simp [ih h]

theorem shift_closed {d c : ℕ} {A : Formula} (h : IsClosed A) : shift d c A = A :=
  shift_closedAt (h.mono (Nat.zero_le c))

theorem closedAt_shift {d c k : ℕ} {A : Formula} (h : ClosedAt k A) :
    ClosedAt (k + d) (shift d c A) := by
  induction A generalizing c k with
  | prop _ => trivial
  | bvar i =>
    dsimp [shift, ClosedAt] at h ⊢
    split_ifs <;> dsimp [ClosedAt] <;> omega
  | imp A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | box A ih => exact ih h
  | bbox A ih => exact ih h
  | all A ih =>
    have := ih (c := c + 1) (k := k + 1) h
    simpa [ClosedAt, Nat.add_right_comm] using this

/-- Lift a parallel substitution under one `∀` binder. -/
@[expose] public def liftSubst (σ : ℕ → Formula) : ℕ → Formula
  | 0 => bvar 0
  | k + 1 => shift 1 0 (σ k)

/-- Parallel substitution of de Bruijn variables in a formula. -/
@[expose] public def psubst (σ : ℕ → Formula) : Formula → Formula
  | prop P => prop P
  | bvar i => σ i
  | imp A B => imp (psubst σ A) (psubst σ B)
  | box A => box (psubst σ A)
  | bbox A => bbox (psubst σ A)
  | all A => all (psubst (liftSubst σ) A)

@[simp] theorem psubst_prop (σ : ℕ → Formula) (P : ℕ) : psubst σ (prop P) = prop P := rfl
@[simp] theorem psubst_bvar (σ : ℕ → Formula) (i : ℕ) : psubst σ (bvar i) = σ i := rfl
@[simp] theorem psubst_imp (σ : ℕ → Formula) (A B : Formula) :
    psubst σ (imp A B) = imp (psubst σ A) (psubst σ B) := rfl
@[simp] theorem psubst_box (σ : ℕ → Formula) (A : Formula) :
    psubst σ (box A) = box (psubst σ A) := rfl
@[simp] theorem psubst_bbox (σ : ℕ → Formula) (A : Formula) :
    psubst σ (bbox A) = bbox (psubst σ A) := rfl
@[simp] theorem psubst_all (σ : ℕ → Formula) (A : Formula) :
    psubst σ (all A) = all (psubst (liftSubst σ) A) := rfl

theorem psubst_congr {σ τ : ℕ → Formula} {A : Formula} (h : ∀ i, σ i = τ i) :
    psubst σ A = psubst τ A := by
  induction A generalizing σ τ with
  | prop _ => rfl
  | bvar i => exact h i
  | imp A B ihA ihB => simp [ihA h, ihB h]
  | box A ih => simp [ih h]
  | bbox A ih => simp [ih h]
  | all A ih =>
    simp only [psubst_all]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ j => simp [liftSubst, h j]

theorem psubst_congr_closedAt {k : ℕ} {σ τ : ℕ → Formula} {A : Formula}
    (hA : ClosedAt k A) (h : ∀ i < k, σ i = τ i) :
    psubst σ A = psubst τ A := by
  induction A generalizing k σ τ with
  | prop _ => rfl
  | bvar i => exact h i hA
  | imp A B ihA ihB => simp [ihA hA.1 h, ihB hA.2 h]
  | box A ih => simp [ih hA h]
  | bbox A ih => simp [ih hA h]
  | all A ih =>
    simp only [psubst_all]
    congr 1
    apply ih hA
    intro i hi
    cases i with
    | zero => rfl
    | succ j =>
      simp only [liftSubst]
      exact congrArg (shift 1 0) (h j (Nat.lt_of_succ_lt_succ hi))

theorem psubst_bvar_id (A : Formula) : psubst bvar A = A := by
  induction A with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih =>
    simp only [psubst_all]
    congr 1
    have hlift : ∀ i, liftSubst bvar i = bvar i := by
      intro i; cases i <;> simp [liftSubst, shift]
    rw [psubst_congr hlift, ih]

theorem psubst_closed {σ : ℕ → Formula} {A : Formula} (hA : IsClosed A) :
    psubst σ A = A := by
  rw [psubst_congr_closedAt hA (τ := bvar) (fun _ hi => absurd hi (Nat.not_lt_zero _)),
    psubst_bvar_id]

theorem closedAt_psubst {k m : ℕ} {σ : ℕ → Formula} {A : Formula}
    (hA : ClosedAt k A) (hσ : ∀ i < k, ClosedAt m (σ i)) :
    ClosedAt m (psubst σ A) := by
  induction A generalizing k m σ with
  | prop _ => trivial
  | bvar i => exact hσ i hA
  | imp A B ihA ihB => exact ⟨ihA hA.1 hσ, ihB hA.2 hσ⟩
  | box A ih => exact ih hA hσ
  | bbox A ih => exact ih hA hσ
  | all A ih =>
    apply ih hA
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ m
    | succ j => exact closedAt_shift (hσ j (Nat.lt_of_succ_lt_succ hi))

/-- Renaming a formula by `f : ℕ → ℕ` (lifting indices without arbitrary substitution). -/
private def ren (f : ℕ → ℕ) : Formula → Formula
  | prop P => prop P
  | bvar i => bvar (f i)
  | imp A B => imp (ren f A) (ren f B)
  | box A => box (ren f A)
  | bbox A => bbox (ren f A)
  | all A => all (ren (fun | 0 => 0 | k + 1 => f k + 1) A)

private theorem ren_congr {f g : ℕ → ℕ} {A : Formula} (h : ∀ i, f i = g i) :
    ren f A = ren g A := by
  induction A generalizing f g with
  | prop _ => rfl
  | bvar i => simp [ren, h i]
  | imp A B ihA ihB => simp [ren, ihA h, ihB h]
  | box A ih => simp [ren, ih h]
  | bbox A ih => simp [ren, ih h]
  | all A ih =>
    simp only [ren]
    congr 1
    apply ih
    intro i; cases i <;> simp [h]

private theorem shift_eq_ren (d c : ℕ) (A : Formula) :
    shift d c A = ren (fun i => if c ≤ i then i + d else i) A := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i => by_cases h : c ≤ i <;> simp [shift, ren, h]
  | imp A B ihA ihB => simp [ren, ihA, ihB]
  | box A ih => simp [ren, ih]
  | bbox A ih => simp [ren, ih]
  | all A ih =>
    simp only [shift_all, ren]
    rw [ih (c + 1)]
    congr 1
    apply ren_congr
    intro i
    cases i with
    | zero => simp
    | succ j =>
      by_cases h : c ≤ j
      · have h' : c + 1 ≤ j + 1 := Nat.add_le_add_right h 1
        simp [h, h', Nat.add_right_comm]
      · have h' : ¬ c + 1 ≤ j + 1 := by omega
        simp [h, h']

private theorem ren_comp (g f : ℕ → ℕ) (A : Formula) :
    ren g (ren f A) = ren (fun i => g (f i)) A := by
  induction A generalizing f g with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [ren, ihA, ihB]
  | box A ih => simp [ren, ih]
  | bbox A ih => simp [ren, ih]
  | all A ih =>
    simp only [ren]
    rw [ih]
    congr 1
    apply ren_congr
    intro i; cases i <;> rfl

private theorem psubst_ren (σ : ℕ → Formula) (f : ℕ → ℕ) (A : Formula) :
    psubst σ (ren f A) = psubst (fun i => σ (f i)) A := by
  induction A generalizing σ f with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [ren, ihA, ihB]
  | box A ih => simp [ren, ih]
  | bbox A ih => simp [ren, ih]
  | all A ih =>
    simp only [ren, psubst_all]
    rw [ih]
    congr 1
    apply psubst_congr
    intro i; cases i <;> rfl

private theorem ren_psubst (f : ℕ → ℕ) (σ : ℕ → Formula) (A : Formula) :
    ren f (psubst σ A) = psubst (fun i => ren f (σ i)) A := by
  induction A generalizing f σ with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [ren, ihA, ihB]
  | box A ih => simp [ren, ih]
  | bbox A ih => simp [ren, ih]
  | all A ih =>
    simp only [ren, psubst_all]
    rw [ih]
    congr 1
    apply psubst_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [liftSubst, shift_eq_ren, ren_comp]
      apply ren_congr
      intro k
      simp

theorem psubst_comp (τ σ : ℕ → Formula) (A : Formula) :
    psubst τ (psubst σ A) = psubst (fun i => psubst τ (σ i)) A := by
  induction A generalizing τ σ with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih =>
    simp only [psubst_all]
    rw [ih]
    congr 1
    apply psubst_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [liftSubst, shift_eq_ren, psubst_ren, ren_psubst]
      apply psubst_congr
      intro k
      simp

/-- Prepend a formula `C` to a substitution `σ` at index `0`. -/
@[expose] public def consSubst (C : Formula) (σ : ℕ → Formula) : ℕ → Formula
  | 0 => C
  | k + 1 => σ k

/-- Single-variable capture-avoiding substitution of `C` for de Bruijn index `0`. -/
@[expose] public def subst0 (A C : Formula) : Formula :=
  psubst (consSubst C bvar) A

@[simp] theorem subst0_prop (P : ℕ) (C : Formula) : subst0 (prop P) C = prop P := rfl
@[simp] theorem subst0_bvar_zero (C : Formula) : subst0 (bvar 0) C = C := rfl
@[simp] theorem subst0_bvar_succ (i : ℕ) (C : Formula) :
    subst0 (bvar (i + 1)) C = bvar i := rfl
@[simp] theorem subst0_imp (A B C : Formula) :
    subst0 (imp A B) C = imp (subst0 A C) (subst0 B C) := rfl
@[simp] theorem subst0_box (A C : Formula) : subst0 (box A) C = box (subst0 A C) := rfl
@[simp] theorem subst0_bbox (A C : Formula) : subst0 (bbox A) C = bbox (subst0 A C) := rfl

theorem subst0_shift1 (A C : Formula) : subst0 (shift 1 0 A) C = A := by
  simp only [subst0, shift_eq_ren, psubst_ren]
  have h : (fun i => consSubst C bvar (if 0 ≤ i then i + 1 else i)) = bvar := by
    funext i; simp [consSubst]
  rw [h, psubst_bvar_id]

theorem subst0_closed {A : Formula} (hA : IsClosed A) (C : Formula) : subst0 A C = A :=
  psubst_closed hA

theorem closedAt_subst0 {k : ℕ} {A C : Formula} (hA : ClosedAt (k + 1) A) (hC : ClosedAt k C) :
    ClosedAt k (subst0 A C) := by
  apply closedAt_psubst hA
  intro i hi
  cases i with
  | zero => exact hC
  | succ j => exact Nat.lt_of_succ_lt_succ hi

theorem isClosed_subst0 {A C : Formula} (hA : ClosedAt 1 A) (hC : IsClosed C) :
    IsClosed (subst0 A C) :=
  closedAt_subst0 hA hC

theorem subst0_psubst_lift (σ : ℕ → Formula) (A C : Formula) :
    subst0 (psubst (liftSubst σ) A) C = psubst (consSubst C σ) A := by
  simp only [subst0, psubst_comp]
  apply psubst_congr
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    simpa [liftSubst, consSubst, subst0] using subst0_shift1 (σ j) C

theorem size_subst0_prop (A : Formula) (P : ℕ) : (subst0 A (prop P)).size = A.size := by
  suffices ∀ (σ : ℕ → Formula), (∀ i, (σ i).size = 1) → (psubst σ A).size = A.size from
    this (consSubst (prop P) bvar) (fun i => by cases i <;> rfl)
  induction A with
  | prop _ => intro _ _; rfl
  | bvar i => intro σ hσ; exact hσ i
  | imp A B ihA ihB => intro σ hσ; simp [ihA σ hσ, ihB σ hσ]
  | box A ih => intro σ hσ; simp [ih σ hσ]
  | bbox A ih => intro σ hσ; simp [ih σ hσ]
  | all A ih =>
    intro σ hσ
    simp only [psubst_all, size_all]
    rw [ih (liftSubst σ)]
    intro i
    cases i with
    | zero => rfl
    | succ j => simp [liftSubst, size_shift, hσ j]

/-- Finite set of propositional symbols occurring in a formula. -/
@[expose] public def propSyms : Formula → Finset ℕ
  | prop P => {P}
  | bvar _ => ∅
  | imp A B => A.propSyms ∪ B.propSyms
  | box A => A.propSyms
  | bbox A => A.propSyms
  | all A => A.propSyms

@[simp] theorem propSyms_prop (P : ℕ) : (prop P).propSyms = {P} := rfl
@[simp] theorem propSyms_bvar (i : ℕ) : (bvar i).propSyms = ∅ := rfl
@[simp] theorem propSyms_imp (A B : Formula) :
    (imp A B).propSyms = A.propSyms ∪ B.propSyms := rfl
@[simp] theorem propSyms_box (A : Formula) : (box A).propSyms = A.propSyms := rfl
@[simp] theorem propSyms_bbox (A : Formula) : (bbox A).propSyms = A.propSyms := rfl
@[simp] theorem propSyms_all (A : Formula) : (all A).propSyms = A.propSyms := rfl

@[simp] theorem propSyms_shift (d c : ℕ) (A : Formula) :
    (shift d c A).propSyms = A.propSyms := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i => by_cases h : c ≤ i <;> simp [shift, h]
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih => simp [ih]

theorem propSyms_psubst_subset (σ : ℕ → Formula) (A : Formula) {Q : ℕ}
    (hQ : Q ∈ (psubst σ A).propSyms) :
    Q ∈ A.propSyms ∨ ∃ i, Q ∈ (σ i).propSyms := by
  induction A generalizing σ with
  | prop P => exact Or.inl hQ
  | bvar i => exact Or.inr ⟨i, hQ⟩
  | imp A B ihA ihB =>
    simp only [psubst_imp, propSyms_imp, Finset.mem_union] at hQ ⊢
    rcases hQ with h | h
    · rcases ihA σ h with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases ihB σ h with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | box A ih => exact ih σ hQ
  | bbox A ih => exact ih σ hQ
  | all A ih =>
    rcases ih (liftSubst σ) hQ with h1 | ⟨i, h2⟩
    · exact Or.inl h1
    · cases i with
      | zero => simp [liftSubst] at h2
      | succ j =>
        simp only [liftSubst, propSyms_shift] at h2
        exact Or.inr ⟨j, h2⟩

theorem propSyms_subst0_subset (A C : Formula) :
    (subst0 A C).propSyms ⊆ A.propSyms ∪ C.propSyms := by
  intro Q hQ
  rcases propSyms_psubst_subset (consSubst C bvar) A hQ with h | ⟨i, hi⟩
  · exact Finset.mem_union_left _ h
  · cases i with
    | zero => exact Finset.mem_union_right _ hi
    | succ j => simp [consSubst] at hi

/-- Rename all propositional symbols in a formula by `f : ℕ → ℕ`. -/
@[expose] public def renameProp (f : ℕ → ℕ) : Formula → Formula
  | prop P => prop (f P)
  | bvar i => bvar i
  | imp A B => imp (renameProp f A) (renameProp f B)
  | box A => box (renameProp f A)
  | bbox A => bbox (renameProp f A)
  | all A => all (renameProp f A)

@[simp] theorem renameProp_prop (f : ℕ → ℕ) (P : ℕ) :
    renameProp f (prop P) = prop (f P) := rfl
@[simp] theorem renameProp_bvar (f : ℕ → ℕ) (i : ℕ) :
    renameProp f (bvar i) = bvar i := rfl
@[simp] theorem renameProp_imp (f : ℕ → ℕ) (A B : Formula) :
    renameProp f (imp A B) = imp (renameProp f A) (renameProp f B) := rfl
@[simp] theorem renameProp_box (f : ℕ → ℕ) (A : Formula) :
    renameProp f (box A) = box (renameProp f A) := rfl
@[simp] theorem renameProp_bbox (f : ℕ → ℕ) (A : Formula) :
    renameProp f (bbox A) = bbox (renameProp f A) := rfl
@[simp] theorem renameProp_all (f : ℕ → ℕ) (A : Formula) :
    renameProp f (all A) = all (renameProp f A) := rfl

theorem renameProp_id (A : Formula) : renameProp id A = A := by
  induction A with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih => simp [ih]

theorem renameProp_congr {f g : ℕ → ℕ} {A : Formula} (h : ∀ P ∈ A.propSyms, f P = g P) :
    renameProp f A = renameProp g A := by
  induction A with
  | prop P => simp [h P (by simp)]
  | bvar _ => rfl
  | imp A B ihA ihB =>
    simp only [renameProp_imp]
    rw [ihA (fun P hP => h P (Finset.mem_union_left _ hP)),
      ihB (fun P hP => h P (Finset.mem_union_right _ hP))]
  | box A ih => simp [ih h]
  | bbox A ih => simp [ih h]
  | all A ih => simp [ih h]

theorem closedAt_renameProp {k : ℕ} (f : ℕ → ℕ) {A : Formula} (h : ClosedAt k A) :
    ClosedAt k (renameProp f A) := by
  induction A generalizing k with
  | prop _ => trivial
  | bvar _ => exact h
  | imp A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | box A ih => exact ih h
  | bbox A ih => exact ih h
  | all A ih => exact ih h

theorem renameProp_shift (f : ℕ → ℕ) (d c : ℕ) (A : Formula) :
    renameProp f (shift d c A) = shift d c (renameProp f A) := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i => by_cases h : c ≤ i <;> simp [shift, h]
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih => simp [ih]

theorem renameProp_psubst (f : ℕ → ℕ) (σ : ℕ → Formula) (A : Formula) :
    renameProp f (psubst σ A) = psubst (fun i => renameProp f (σ i)) (renameProp f A) := by
  induction A generalizing σ with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih =>
    simp only [psubst_all, renameProp_all]
    rw [ih]
    congr 1
    apply psubst_congr
    intro i
    cases i with
    | zero => rfl
    | succ j => simp [liftSubst, renameProp_shift]

theorem renameProp_subst0 (f : ℕ → ℕ) (A C : Formula) :
    renameProp f (subst0 A C) = subst0 (renameProp f A) (renameProp f C) := by
  simp only [subst0, renameProp_psubst]
  apply psubst_congr
  intro i; cases i <;> rfl

theorem propSyms_renameProp (f : ℕ → ℕ) (A : Formula) :
    (renameProp f A).propSyms = A.propSyms.image f := by
  induction A with
  | prop P => simp
  | bvar _ => simp
  | imp A B ihA ihB => simp [ihA, ihB, Finset.image_union]
  | box A ih => exact ih
  | bbox A ih => exact ih
  | all A ih => exact ih

/-- Replace every occurrence of propositional symbol `P` by a closed formula `C`. -/
@[expose] public def substProp (P : ℕ) (C : Formula) : Formula → Formula
  | prop Q => if Q = P then C else prop Q
  | bvar i => bvar i
  | imp A B => imp (substProp P C A) (substProp P C B)
  | box A => box (substProp P C A)
  | bbox A => bbox (substProp P C A)
  | all A => all (substProp P (shift 1 0 C) A)

theorem substProp_not_mem {P : ℕ} {C A : Formula} (h : P ∉ A.propSyms) :
    substProp P C A = A := by
  induction A generalizing C with
  | prop Q =>
    have hne : Q ≠ P := fun hQP => h (by simp [hQP])
    simp [substProp, hne]
  | bvar _ => rfl
  | imp A B ihA ihB =>
    simp only [propSyms_imp, Finset.mem_union, not_or] at h
    simp [substProp, ihA h.1, ihB h.2]
  | box A ih => simp [substProp, ih h]
  | bbox A ih => simp [substProp, ih h]
  | all A ih => simp [substProp, ih h]

/-- Abstract propositional symbol `P` into de Bruijn index `k` (shifting indices `≥ k` up by 1). -/
@[expose] public def abstractProp (P : ℕ) (k : ℕ) : Formula → Formula
  | prop Q => if Q = P then bvar k else prop Q
  | bvar i => if k ≤ i then bvar (i + 1) else bvar i
  | imp A B => imp (abstractProp P k A) (abstractProp P k B)
  | box A => box (abstractProp P k A)
  | bbox A => bbox (abstractProp P k A)
  | all A => all (abstractProp P (k + 1) A)

theorem closedAt_abstractProp {P k : ℕ} {A : Formula} (h : ClosedAt k A) :
    ClosedAt (k + 1) (abstractProp P k A) := by
  induction A generalizing k with
  | prop Q =>
    dsimp [abstractProp, ClosedAt]
    split_ifs
    · exact Nat.lt_succ_self k
    · trivial
  | bvar i =>
    have hlt : i < k := h
    simp [abstractProp, Nat.not_le_of_lt hlt, ClosedAt]
    omega
  | imp A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | box A ih => exact ih h
  | bbox A ih => exact ih h
  | all A ih => exact ih h

theorem prop_not_mem_abstractProp (P k : ℕ) (A : Formula) :
    P ∉ (abstractProp P k A).propSyms := by
  induction A generalizing k with
  | prop Q =>
    dsimp [abstractProp]
    split_ifs with h
    · simp
    · simp [Ne.symm h]
  | bvar i =>
    dsimp [abstractProp]
    split_ifs <;> simp
  | imp A B ihA ihB => simp [abstractProp, ihA, ihB]
  | box A ih => exact ih k
  | bbox A ih => exact ih k
  | all A ih => exact ih (k + 1)

theorem subst0_abstractProp_prop (P : ℕ) (A : Formula) :
    subst0 (abstractProp P 0 A) (prop P) = A := by
  suffices ∀ (k : ℕ) (σ : ℕ → Formula),
      σ k = prop P → (∀ i < k, σ i = bvar i) → (∀ i ≥ k, σ (i + 1) = bvar i) →
      psubst σ (abstractProp P k A) = A by
    exact this 0 (consSubst (prop P) bvar) rfl (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ => rfl)
  induction A with
  | prop Q =>
    intro k σ hk _ _
    dsimp [abstractProp]
    split_ifs with h
    · subst h; exact hk
    · rfl
  | bvar i =>
    intro k σ _ hlt hge
    dsimp [abstractProp]
    split_ifs with h
    · exact hge i h
    · exact hlt i (Nat.lt_of_not_ge h)
  | imp A B ihA ihB =>
    intro k σ hk hlt hge
    simp [abstractProp, ihA k σ hk hlt hge, ihB k σ hk hlt hge]
  | box A ih =>
    intro k σ hk hlt hge
    simp [abstractProp, ih k σ hk hlt hge]
  | bbox A ih =>
    intro k σ hk hlt hge
    simp [abstractProp, ih k σ hk hlt hge]
  | all A ih =>
    intro k σ hk hlt hge
    simp only [abstractProp, psubst_all]
    congr 1
    apply ih (k + 1) (liftSubst σ)
    · simp [liftSubst, hk]
    · intro i hi
      cases i with
      | zero => rfl
      | succ j =>
        simp [liftSubst, hlt j (Nat.lt_of_succ_lt_succ hi), shift]
    · intro i hi
      cases i with
      | zero => omega
      | succ j =>
        simp [liftSubst, hge j (Nat.le_of_succ_le_succ hi), shift]

theorem abstractProp_not_mem {P k : ℕ} {A : Formula} (hP : P ∉ A.propSyms) :
    abstractProp P k A = shift 1 k A := by
  induction A generalizing k with
  | prop Q =>
    have hne : Q ≠ P := fun hQP => hP (by simp [hQP])
    simp [abstractProp, shift, hne]
  | bvar i => rfl
  | imp A B ihA ihB =>
    simp only [propSyms_imp, Finset.mem_union, not_or] at hP
    simp [abstractProp, shift, ihA hP.1, ihB hP.2]
  | box A ih => simp [abstractProp, shift, ih hP]
  | bbox A ih => simp [abstractProp, shift, ih hP]
  | all A ih => simp [abstractProp, shift, ih hP]

/-- Pick a fresh natural number not in a given `Finset ℕ`. -/
def freshNat (S : Finset ℕ) : ℕ :=
  S.sup id + 1

theorem freshNat_not_mem (S : Finset ℕ) : freshNat S ∉ S := by
  intro h
  have hle : freshNat S ≤ S.sup id := Finset.le_sup (f := id) h
  dsimp [freshNat] at hle
  omega

/-! ### Impredicative Derived Connectives (Equations (1) and (2) of Section 2) -/

/-- Falsity `⊥ := ∀ X. X`. -/
@[expose] public def bot : Formula := all (bvar 0)

/-- Negation `¬A := A → ⊥`. -/
@[expose] public def neg (A : Formula) : Formula := imp A bot

/-- Truth `⊤ := ⊥ → ⊥`. -/
@[expose] public def top : Formula := imp bot bot

/-- Impredicative disjunction `A ∨ B := ∀ X. (A → X) → (B → X) → X`. -/
@[expose] public def or (A B : Formula) : Formula :=
  all (imp (imp (shift 1 0 A) (bvar 0)) (imp (imp (shift 1 0 B) (bvar 0)) (bvar 0)))

/-- Impredicative conjunction `A ∧ B := ∀ X. (A → B → X) → X`. -/
@[expose] public def and (A B : Formula) : Formula :=
  all (imp (imp (shift 1 0 A) (imp (shift 1 0 B) (bvar 0))) (bvar 0))

/-- Bi-implication `A ↔ B := (A → B) ∧ (B → A)`. -/
@[expose] public def iff (A B : Formula) : Formula :=
  and (imp A B) (imp B A)

/-- Impredicative existential `∃ Y. A := ∀ X. (∀ Y. (A → X)) → X`. -/
@[expose] public def ex (A : Formula) : Formula :=
  all (imp (all (imp (shift 1 1 A) (bvar 1))) (bvar 0))

/-- Forward diamond `◇A := ∀ X. (□(A → ■X) → X)` (Equation (2)). -/
@[expose] public def dia (A : Formula) : Formula :=
  all (imp (box (imp (shift 1 0 A) (bbox (bvar 0)))) (bvar 0))

/-- Backward diamond `◆A := ∀ X. (■(A → □X) → X)` (Equation (2)). -/
@[expose] public def bdia (A : Formula) : Formula :=
  all (imp (bbox (imp (shift 1 0 A) (box (bvar 0)))) (bvar 0))

@[simp] theorem closedAt_bot (k : ℕ) : ClosedAt k bot := Nat.zero_lt_succ k
theorem isClosed_bot : IsClosed bot := closedAt_bot 0

@[simp] theorem closedAt_top (k : ℕ) : ClosedAt k top := ⟨closedAt_bot k, closedAt_bot k⟩
theorem isClosed_top : IsClosed top := closedAt_top 0

theorem closedAt_neg {k : ℕ} {A : Formula} (hA : ClosedAt k A) : ClosedAt k (neg A) :=
  ⟨hA, closedAt_bot k⟩

theorem isClosed_neg {A : Formula} (hA : IsClosed A) : IsClosed (neg A) := closedAt_neg hA

theorem closedAt_or {k : ℕ} {A B : Formula} (hA : ClosedAt k A) (hB : ClosedAt k B) :
    ClosedAt k (or A B) :=
  ⟨⟨closedAt_shift hA, Nat.zero_lt_succ k⟩,
   ⟨⟨closedAt_shift hB, Nat.zero_lt_succ k⟩, Nat.zero_lt_succ k⟩⟩

theorem isClosed_or {A B : Formula} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (or A B) := closedAt_or hA hB

theorem closedAt_and {k : ℕ} {A B : Formula} (hA : ClosedAt k A) (hB : ClosedAt k B) :
    ClosedAt k (and A B) :=
  ⟨⟨closedAt_shift hA, ⟨closedAt_shift hB, Nat.zero_lt_succ k⟩⟩, Nat.zero_lt_succ k⟩

theorem isClosed_and {A B : Formula} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (and A B) := closedAt_and hA hB

theorem closedAt_iff {k : ℕ} {A B : Formula} (hA : ClosedAt k A) (hB : ClosedAt k B) :
    ClosedAt k (iff A B) :=
  closedAt_and ⟨hA, hB⟩ ⟨hB, hA⟩

theorem isClosed_iff {A B : Formula} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (iff A B) := closedAt_iff hA hB

theorem closedAt_dia {k : ℕ} {A : Formula} (hA : ClosedAt k A) : ClosedAt k (dia A) :=
  ⟨⟨closedAt_shift hA, Nat.zero_lt_succ k⟩, Nat.zero_lt_succ k⟩

theorem isClosed_dia {A : Formula} (hA : IsClosed A) : IsClosed (dia A) := closedAt_dia hA

theorem closedAt_bdia {k : ℕ} {A : Formula} (hA : ClosedAt k A) : ClosedAt k (bdia A) :=
  ⟨⟨closedAt_shift hA, Nat.zero_lt_succ k⟩, Nat.zero_lt_succ k⟩

theorem isClosed_bdia {A : Formula} (hA : IsClosed A) : IsClosed (bdia A) := closedAt_bdia hA

@[simp] theorem propSyms_bot : bot.propSyms = ∅ := rfl
@[simp] theorem propSyms_top : top.propSyms = ∅ := by simp [top, bot]
@[simp] theorem propSyms_neg (A : Formula) : (neg A).propSyms = A.propSyms := by
  simp [neg, bot]
@[simp] theorem propSyms_and (A B : Formula) :
    (and A B).propSyms = A.propSyms ∪ B.propSyms := by
  simp [and]
@[simp] theorem propSyms_or (A B : Formula) :
    (or A B).propSyms = A.propSyms ∪ B.propSyms := by
  simp [or]
@[simp] theorem propSyms_iff (A B : Formula) :
    (iff A B).propSyms = A.propSyms ∪ B.propSyms := by
  simp [iff, Finset.union_comm]
@[simp] theorem propSyms_dia (A : Formula) : (dia A).propSyms = A.propSyms := by
  simp [dia]
@[simp] theorem propSyms_bdia (A : Formula) : (bdia A).propSyms = A.propSyms := by
  simp [bdia]

@[simp] theorem renameProp_bot (f : ℕ → ℕ) : renameProp f bot = bot := rfl
@[simp] theorem renameProp_neg (f : ℕ → ℕ) (A : Formula) :
    renameProp f (neg A) = neg (renameProp f A) := rfl
@[simp] theorem renameProp_top (f : ℕ → ℕ) : renameProp f top = top := rfl
@[simp] theorem renameProp_or (f : ℕ → ℕ) (A B : Formula) :
    renameProp f (or A B) = or (renameProp f A) (renameProp f B) := by
  simp [or, renameProp_shift]
@[simp] theorem renameProp_and (f : ℕ → ℕ) (A B : Formula) :
    renameProp f (and A B) = and (renameProp f A) (renameProp f B) := by
  simp [and, renameProp_shift]
@[simp] theorem renameProp_iff (f : ℕ → ℕ) (A B : Formula) :
    renameProp f (iff A B) = iff (renameProp f A) (renameProp f B) := by
  simp [iff]
@[simp] theorem renameProp_dia (f : ℕ → ℕ) (A : Formula) :
    renameProp f (dia A) = dia (renameProp f A) := by
  simp [dia, renameProp_shift]
@[simp] theorem renameProp_bdia (f : ℕ → ℕ) (A : Formula) :
    renameProp f (bdia A) = bdia (renameProp f A) := by
  simp [bdia, renameProp_shift]

/-- Second-order modal Gödel–Gentzen negative translation `A^N` (Section 8.1). -/
@[expose] public def negTrans : Formula → Formula
  | prop P => neg (neg (prop P))
  | bvar i => neg (neg (bvar i))
  | imp A B => imp (negTrans A) (negTrans B)
  | box A => box (negTrans A)
  | bbox A => bbox (negTrans A)
  | all A => all (negTrans A)

@[simp] theorem negTrans_prop (P : ℕ) : negTrans (prop P) = neg (neg (prop P)) := rfl
@[simp] theorem negTrans_bvar (i : ℕ) : negTrans (bvar i) = neg (neg (bvar i)) := rfl
@[simp] theorem negTrans_imp (A B : Formula) :
    negTrans (imp A B) = imp (negTrans A) (negTrans B) := rfl
@[simp] theorem negTrans_box (A : Formula) : negTrans (box A) = box (negTrans A) := rfl
@[simp] theorem negTrans_bbox (A : Formula) : negTrans (bbox A) = bbox (negTrans A) := rfl
@[simp] theorem negTrans_all (A : Formula) : negTrans (all A) = all (negTrans A) := rfl

theorem closedAt_negTrans {k : ℕ} {A : Formula} (hA : ClosedAt k A) :
    ClosedAt k (negTrans A) := by
  induction A generalizing k with
  | prop _ => exact closedAt_neg (closedAt_neg trivial)
  | bvar _ => exact closedAt_neg (closedAt_neg hA)
  | imp A B ihA ihB => exact ⟨ihA hA.1, ihB hA.2⟩
  | box A ih => exact ih hA
  | bbox A ih => exact ih hA
  | all A ih => exact ih hA

theorem isClosed_negTrans {A : Formula} (hA : IsClosed A) : IsClosed (negTrans A) :=
  closedAt_negTrans hA

@[simp] theorem propSyms_negTrans (A : Formula) : (negTrans A).propSyms = A.propSyms := by
  induction A with
  | prop P => simp [negTrans, neg, bot]
  | bvar i => simp [negTrans, neg, bot]
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => exact ih
  | bbox A ih => exact ih
  | all A ih => exact ih

theorem negTrans_shift (d c : ℕ) (A : Formula) :
    negTrans (shift d c A) = shift d c (negTrans A) := by
  induction A generalizing c with
  | prop _ => simp [negTrans, neg, bot, shift]
  | bvar i =>
    by_cases h : c ≤ i <;> simp [negTrans, neg, bot, shift, h]
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih => simp [ih]

theorem negTrans_subst0_prop (A : Formula) (P : ℕ) :
    negTrans (subst0 A (prop P)) = subst0 (negTrans A) (prop P) := by
  suffices ∀ (σ τ : ℕ → Formula),
      (∀ i, negTrans (σ i) = psubst τ (negTrans (bvar i))) →
      negTrans (psubst σ A) = psubst τ (negTrans A) by
    apply this (consSubst (prop P) bvar) (consSubst (prop P) bvar)
    intro i; cases i <;> rfl
  induction A with
  | prop Q =>
    intro σ τ _
    simp [negTrans, neg, bot, psubst, liftSubst]
  | bvar i =>
    intro σ τ hστ
    exact hστ i
  | imp A B ihA ihB =>
    intro σ τ hστ
    simp [ihA σ τ hστ, ihB σ τ hστ]
  | box A ih =>
    intro σ τ hστ
    simp [ih σ τ hστ]
  | bbox A ih =>
    intro σ τ hστ
    simp [ih σ τ hστ]
  | all A ih =>
    intro σ τ hστ
    simp only [psubst_all, negTrans_all]
    congr 1
    apply ih (liftSubst σ) (liftSubst τ)
    intro i
    cases i with
    | zero => simp [liftSubst, negTrans, neg, bot, psubst]
    | succ j =>
      simp only [liftSubst, negTrans_shift]
      rw [hστ j]
      simp only [negTrans_bvar, neg, bot, psubst_imp, psubst_bvar, psubst_all,
        shift_imp, shift_all, liftSubst]
      simp [shift]

/-- Symmetry involution exchanging `□` and `■` throughout a formula. -/
@[expose] public def swapBox : Formula → Formula
  | prop P => prop P
  | bvar i => bvar i
  | imp A B => imp (swapBox A) (swapBox B)
  | box A => bbox (swapBox A)
  | bbox A => box (swapBox A)
  | all A => all (swapBox A)

@[simp] theorem swapBox_prop (P : ℕ) : swapBox (prop P) = prop P := rfl
@[simp] theorem swapBox_bvar (i : ℕ) : swapBox (bvar i) = bvar i := rfl
@[simp] theorem swapBox_imp (A B : Formula) :
    swapBox (imp A B) = imp (swapBox A) (swapBox B) := rfl
@[simp] theorem swapBox_box (A : Formula) : swapBox (box A) = bbox (swapBox A) := rfl
@[simp] theorem swapBox_bbox (A : Formula) : swapBox (bbox A) = box (swapBox A) := rfl
@[simp] theorem swapBox_all (A : Formula) : swapBox (all A) = all (swapBox A) := rfl

@[simp] theorem swapBox_involutive (A : Formula) : swapBox (swapBox A) = A := by
  induction A with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [swapBox, ihA, ihB]
  | box A ih => simp [swapBox, ih]
  | bbox A ih => simp [swapBox, ih]
  | all A ih => simp [swapBox, ih]

theorem swapBox_shift (d c : ℕ) (A : Formula) :
    swapBox (shift d c A) = shift d c (swapBox A) := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i => by_cases h : c ≤ i <;> simp [swapBox, shift, h]
  | imp A B ihA ihB => simp [swapBox, ihA, ihB]
  | box A ih => simp [swapBox, ih]
  | bbox A ih => simp [swapBox, ih]
  | all A ih => simp [swapBox, ih]

theorem swapBox_psubst (σ : ℕ → Formula) (A : Formula) :
    swapBox (psubst σ A) = psubst (fun i => swapBox (σ i)) (swapBox A) := by
  induction A generalizing σ with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [swapBox, ihA, ihB]
  | box A ih => simp [swapBox, ih]
  | bbox A ih => simp [swapBox, ih]
  | all A ih =>
    simp only [psubst_all, swapBox]
    rw [ih]
    congr 1
    apply psubst_congr
    intro i; cases i with
    | zero => rfl
    | succ j => simp [liftSubst, swapBox_shift]

theorem swapBox_subst0 (A C : Formula) :
    swapBox (subst0 A C) = subst0 (swapBox A) (swapBox C) := by
  simp only [subst0, swapBox_psubst]
  apply psubst_congr
  intro i; cases i <;> rfl

theorem closedAt_swapBox {k : ℕ} {A : Formula} (h : ClosedAt k A) :
    ClosedAt k (swapBox A) := by
  induction A generalizing k with
  | prop _ => trivial
  | bvar _ => exact h
  | imp A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | box A ih => exact ih h
  | bbox A ih => exact ih h
  | all A ih => exact ih h

@[simp] theorem propSyms_swapBox (A : Formula) : (swapBox A).propSyms = A.propSyms := by
  induction A with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [swapBox, ihA, ihB]
  | box A ih => exact ih
  | bbox A ih => exact ih
  | all A ih => exact ih

@[simp] theorem swapBox_bot : swapBox bot = bot := rfl
@[simp] theorem swapBox_neg (A : Formula) : swapBox (neg A) = neg (swapBox A) := rfl
@[simp] theorem swapBox_and (A B : Formula) :
    swapBox (and A B) = and (swapBox A) (swapBox B) := by
  simp [and, swapBox, swapBox_shift]
@[simp] theorem swapBox_or (A B : Formula) :
    swapBox (or A B) = or (swapBox A) (swapBox B) := by
  simp [or, swapBox, swapBox_shift]
@[simp] theorem swapBox_iff (A B : Formula) :
    swapBox (iff A B) = iff (swapBox A) (swapBox B) := by
  simp [iff, swapBox_and, swapBox]
@[simp] theorem swapBox_dia (A : Formula) : swapBox (dia A) = bdia (swapBox A) := by
  simp [dia, bdia, swapBox, swapBox_shift]
@[simp] theorem swapBox_bdia (A : Formula) : swapBox (bdia A) = dia (swapBox A) := by
  simp [dia, bdia, swapBox, swapBox_shift]

end Formula

end

end Papers.arxiv_2602_06253
