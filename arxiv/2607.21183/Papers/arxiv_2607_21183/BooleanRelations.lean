module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CSP.Boolean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Boolean Relations, Primitive Positive Definitions, and Co-Clones

This module formalizes Boolean relations, coordinate properties (fictitious, redundant,
irredundant, prime), equality-free pp-definitions (`closNeq`, $\langle\Gamma\rangle_{\neq}$),
general pp-definitions (`clos`, $\langle\Gamma\rangle$), and the named Boolean co-clones from
Sections 2–3 of *Representative Sets in Propositional Abduction* (`arXiv:2607.21183`).

## Main definitions

- `BooleanRelation`: an `arity`-ary Boolean relation `rel : Set (Fin arity → Bool)`.
- `EfppDefinable`, `closNeq`, `clos`: equality-free and general pp-definability closures.
- `IsFictitious`, `IsRedundant`, `IsIrredundant`, `IsPrime`: coordinate-level properties.
- `coClone_BR`, `coClone_II0`, `coClone_IN2`, `coClone_IN`, `coClone_IE2`, `coClone_IV2`,
  `coClone_IL2`, `coClone_IL`, `coClone_ID2`, `coClone_ID`, `coClone_IM`, `coClone_IS12`,
  `coClone_IS02`, `coClone_IS1_2`, `coClone_IS11_2`, `coClone_IR1`, `coClone_IR0`, `coClone_IBF`,
  `langEPMinus`, `langENMinus`, `IsSchaefer`.

## Main results

- `lemma_can_define`: Lemma 3.1.
- `lemma_weak_def`: Lemma 3.2.
- `lemma_weak_def_part3_empty_counterexample`: counterexample showing why non-constant in
  Lemma 3.2(3) must exclude the empty relation (`|R| ≥ 2` rather than `|R| ≠ 1`).
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Logic Cslib.Logic.PL

/-- A Boolean relation of finite arity `arity` is a subset of `{0, 1}^arity`. -/
@[ext]
structure BooleanRelation where
  /-- The arity of the relation. -/
  arity : ℕ
  /-- The set of satisfying Boolean tuples. -/
  rel : Set (Fin arity → Bool)

/-- Convert a `Cslib.Logic.PL.CSP` relation symbol into a `BooleanRelation`. -/
@[expose]
def langOf {Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    Set BooleanRelation :=
  Set.range fun r => ⟨arity r, CSP.booleanRelation arity sem r⟩
/-- Membership characterization for `langOf`. -/
theorem mem_langOf_iff {Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {R : BooleanRelation} :
    R ∈ langOf arity sem ↔ ∃ r, ⟨arity r, CSP.booleanRelation arity sem r⟩ = R := Iff.rfl

/-- The nullary empty relation `∅`. -/
@[expose] def emptyRel : BooleanRelation := ⟨0, ∅⟩

/-- The unary empty relation `∅₁ ⊆ {0, 1}¹`. -/
@[expose] def emptyUnaryRel : BooleanRelation := ⟨1, ∅⟩

/-- The trivial unary relation `t = {(0), (1)}`. -/
@[expose] def trivialRel : BooleanRelation := ⟨1, Set.univ⟩
/-- Every unary tuple belongs to `trivialRel`. -/
theorem mem_trivialRel_iff (a : Fin 1 → Bool) : a ∈ trivialRel.rel ↔ True := Iff.rfl

/-- The binary equality relation `R_= = {(0,0), (1,1)}`. -/
@[expose] def eqRel : BooleanRelation := ⟨2, {a | a 0 = a 1}⟩
/-- Membership characterization for `eqRel`. -/
theorem mem_eqRel_iff (a : Fin 2 → Bool) : a ∈ eqRel.rel ↔ a 0 = a 1 := Iff.rfl

/-- The binary disequality relation `R_≠ = {(0,1), (1,0)}`. -/
@[expose] def neqRel : BooleanRelation := ⟨2, {a | a 0 ≠ a 1}⟩

/-- The constant-true unary relation `T = {(1)}`. -/
@[expose] def trueRel : BooleanRelation := ⟨1, {a | a 0 = true}⟩
/-- Membership characterization for `trueRel`. -/
theorem mem_trueRel_iff (a : Fin 1 → Bool) : a ∈ trueRel.rel ↔ a 0 = true := Iff.rfl

/-- The constant-false unary relation `F = {(0)}`. -/
@[expose] def falseRel : BooleanRelation := ⟨1, {a | a 0 = false}⟩
/-- Membership characterization for `falseRel`. -/
theorem mem_falseRel_iff (a : Fin 1 → Bool) : a ∈ falseRel.rel ↔ a 0 = false := Iff.rfl

/-- The binary implication relation `(x → y) = {(0,0), (0,1), (1,1)}`. -/
@[expose] def impRel : BooleanRelation := ⟨2, {a | a 0 = true → a 1 = true}⟩

/-- The negative 2-clause relation `(¬x ∨ ¬y) = {(0,0), (0,1), (1,0)}`. -/
@[expose] def nandRel : BooleanRelation := ⟨2, {a | a 0 = false ∨ a 1 = false}⟩
/-- Membership characterization for `nandRel`. -/
theorem mem_nandRel_iff (a : Fin 2 → Bool) : a ∈ nandRel.rel ↔ a 0 = false ∨ a 1 = false := Iff.rfl

/-- The positive 2-clause relation `(x ∨ y) = {(0,1), (1,0), (1,1)}`. -/
@[expose] def orRel : BooleanRelation := ⟨2, {a | a 0 = true ∨ a 1 = true}⟩

/-- The 4-ary even-parity relation `EVEN⁴`: `a 0 ⊕ a 1 ⊕ a 2 ⊕ a 3 = 0`. -/
@[expose] def even4Rel : BooleanRelation := ⟨4, {a | (a 0 ^^ a 1 ^^ a 2 ^^ a 3) = false}⟩

/-- The ternary not-all-equal relation `NAE = {0,1}³ \ {000, 111}`. -/
@[expose]
def naeRel : BooleanRelation :=
  ⟨3, {a | ¬(a 0 = false ∧ a 1 = false ∧ a 2 = false) ∧
           ¬(a 0 = true ∧ a 1 = true ∧ a 2 = true)}⟩
/-- Membership characterization for `naeRel`. -/
theorem mem_naeRel_iff (a : Fin 3 → Bool) :
    a ∈ naeRel.rel ↔
      ¬(a 0 = false ∧ a 1 = false ∧ a 2 = false) ∧ ¬(a 0 = true ∧ a 1 = true ∧ a 2 = true) :=
  Iff.rfl

/-- The ternary `DUP = {0,1}³ \ {101, 010}` relation. -/
@[expose]
def dupRel : BooleanRelation :=
  ⟨3, {a | ¬(a 0 = true ∧ a 1 = false ∧ a 2 = true) ∧
           ¬(a 0 = false ∧ a 1 = true ∧ a 2 = false)}⟩
/-- Membership characterization for `dupRel`. -/
theorem mem_dupRel_iff (a : Fin 3 → Bool) :
    a ∈ dupRel.rel ↔
      ¬(a 0 = true ∧ a 1 = false ∧ a 2 = true) ∧ ¬(a 0 = false ∧ a 1 = true ∧ a 2 = false) :=
  Iff.rfl

/-- The positive `k`-clause relation `(x₁ ∨ ... ∨ x_k)`. -/
@[expose] def posClauseRel (k : ℕ) : BooleanRelation := ⟨k, {a | ∃ i, a i = true}⟩
/-- Membership characterization for `posClauseRel`. -/
theorem mem_posClauseRel_iff (k : ℕ) (a : Fin k → Bool) :
    a ∈ (posClauseRel k).rel ↔ ∃ i, a i = true := Iff.rfl

/-- The negative `k`-clause relation `(¬x₁ ∨ ... ∨ ¬x_k)`. -/
@[expose] def negClauseRel (k : ℕ) : BooleanRelation := ⟨k, {a | ∃ i, a i = false}⟩
/-- Membership characterization for `negClauseRel`. -/
theorem mem_negClauseRel_iff (k : ℕ) (a : Fin k → Bool) :
    a ∈ (negClauseRel k).rel ↔ ∃ i, a i = false := Iff.rfl

/-- The Horn clause `(¬x₁ ∨ ... ∨ ¬x_k ∨ y)` of arity `k + 1`. -/
@[expose]
def hornClauseRel (k : ℕ) : BooleanRelation :=
  ⟨k + 1, {a | (∃ i : Fin k, a i.castSucc = false) ∨ a (Fin.last k) = true}⟩
/-- Membership characterization for `hornClauseRel`. -/
theorem mem_hornClauseRel_iff (k : ℕ) (a : Fin (k + 1) → Bool) :
    a ∈ (hornClauseRel k).rel ↔ (∃ i : Fin k, a i.castSucc = false) ∨ a (Fin.last k) = true :=
  Iff.rfl

/-- The dual-Horn clause `(x₁ ∨ ... ∨ x_k ∨ ¬y)` of arity `k + 1`. -/
@[expose]
def dualHornClauseRel (k : ℕ) : BooleanRelation :=
  ⟨k + 1, {a | (∃ i : Fin k, a i.castSucc = true) ∨ a (Fin.last k) = false}⟩
/-- Membership characterization for `dualHornClauseRel`. -/
theorem mem_dualHornClauseRel_iff (k : ℕ) (a : Fin (k + 1) → Bool) :
    a ∈ (dualHornClauseRel k).rel ↔ (∃ i : Fin k, a i.castSucc = true) ∨ a (Fin.last k) = false :=
  Iff.rfl

/-- The affine equation `x₁ ⊕ ... ⊕ x_k = b` of arity `k`. -/
@[expose]
def affineEqRel (k : ℕ) (b : Bool) : BooleanRelation :=
  ⟨k, {a | ((List.ofFn a).foldr xor false) = b}⟩

/-- The binary clause relation `(l₁ ∨ l₂)` with polarity signs `b₁, b₂`. -/
@[expose]
def twoClauseRel (b₁ b₂ : Bool) : BooleanRelation :=
  ⟨2, {a | a 0 = b₁ ∨ a 1 = b₂}⟩

/-- Strictly essentially positive clauses `EP⁻`: negative unit clauses and positive clauses. -/
@[expose] def langEPMinus : Set BooleanRelation := {falseRel} ∪ Set.range posClauseRel
/-- Formula for `langEPMinus`. -/
theorem langEPMinus_eq : langEPMinus = {falseRel} ∪ Set.range posClauseRel := rfl

/-- Strictly essentially negative clauses `EN⁻`: positive unit clauses and negative clauses. -/
@[expose] def langENMinus : Set BooleanRelation := {trueRel} ∪ Set.range negClauseRel
/-- Formula for `langENMinus`. -/
theorem langENMinus_eq : langENMinus = {trueRel} ∪ Set.range negClauseRel := rfl

/-! ### Coordinate properties -/

/-- Flip bit `i` in a Boolean tuple `a`. -/
@[expose]
def flipAt {n : ℕ} (a : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update a i (!(a i))

/-- Coordinate `i` of `R` is fictitious if flipping `a i` preserves membership in `R`. -/
@[expose]
def IsFictitious (R : BooleanRelation) (i : Fin R.arity) : Prop :=
  ∀ a : Fin R.arity → Bool, a ∈ R.rel ↔ flipAt a i ∈ R.rel

/-- Coordinate `i` of `R` is redundant if some `j ≠ i` agrees with `i` on every tuple in `R`. -/
@[expose]
def IsRedundant (R : BooleanRelation) (i : Fin R.arity) : Prop :=
  ∃ j : Fin R.arity, j ≠ i ∧ ∀ a ∈ R.rel, a i = a j

/-- `R` is irredundant if it has no redundant coordinates. -/
@[expose]
def IsIrredundant (R : BooleanRelation) : Prop :=
  ∀ i : Fin R.arity, ¬ IsRedundant R i

/-- `R` is prime if it is irredundant and has no fictitious coordinates. -/
@[expose]
def IsPrime (R : BooleanRelation) : Prop :=
  IsIrredundant R ∧ ∀ i : Fin R.arity, ¬ IsFictitious R i

/-- A relation `R` is constant if `|R| = 1` (paper Section 3). -/
@[expose]
def IsConstant (R : BooleanRelation) : Prop :=
  ∃! t : Fin R.arity → Bool, t ∈ R.rel

/-- A relation `R` contains at least two distinct tuples (`|R| ≥ 2`). -/
@[expose]
def HasAtLeastTwoTuples (R : BooleanRelation) : Prop :=
  ∃ t s : Fin R.arity → Bool, t ∈ R.rel ∧ s ∈ R.rel ∧ t ≠ s

/-! ### Atomic formulas, `closNeq`, and `clos` -/

/-- An atom `R(v₁, ..., v_r)` over constraint language `Γ` with variables in `V`. -/
structure RelAtom (Γ : Set BooleanRelation) (V : Type*) where
  /-- The relation applied by this atom. -/
  rel : BooleanRelation
  /-- Membership of `rel` in `Γ`. -/
  mem : rel ∈ Γ
  /-- The ordered tuple of variables in the scope. -/
  scope : Fin rel.arity → V

/-- Evaluation of a `RelAtom` under assignment `σ : V → Bool`. -/
@[expose]
def RelAtom.eval {Γ : Set BooleanRelation} {V : Type*} (c : RelAtom Γ V) (σ : V → Bool) : Prop :=
  (σ ∘ c.scope) ∈ c.rel.rel

/-- Characterization of `RelAtom.eval`. -/
theorem RelAtom.eval_iff {Γ : Set BooleanRelation} {V : Type*} (c : RelAtom Γ V) (σ : V → Bool) :
    c.eval σ ↔ (σ ∘ c.scope) ∈ c.rel.rel := Iff.rfl

/-- The set of all empty Boolean relations (of any arity), built into efpp-definitions. -/
@[expose]
def emptyRels : Set BooleanRelation := {R | R.rel = ∅}

/-- Equality-free primitive positive definability of `R` over `Γ`. Every free coordinate
`Sum.inl i` must occur in at least one atom (preventing fictitious variables from being
introduced without an atom over `Γ ∪ emptyRels`). -/
@[expose]
def EfppDefinable (Γ : Set BooleanRelation) (R : BooleanRelation) : Prop :=
  ∃ (m : ℕ) (atoms : List (RelAtom (Γ ∪ emptyRels) (Fin R.arity ⊕ Fin m))),
    (∀ i : Fin R.arity, ∃ c ∈ atoms, Sum.inl i ∈ Set.range c.scope) ∧
    ∀ a : Fin R.arity → Bool, a ∈ R.rel ↔ ∃ b : Fin m → Bool, ∀ c ∈ atoms, c.eval (Sum.elim a b)

/-- The equality-free pp-definability closure `⟨Γ⟩_≠`. -/
@[expose]
def closNeq (Γ : Set BooleanRelation) : Set BooleanRelation :=
  {R | EfppDefinable Γ R}

/-- The pp-definability closure (co-clone) `⟨Γ⟩ = ⟨Γ ∪ {t, R_=}⟩_≠`. -/
@[expose]
def clos (Γ : Set BooleanRelation) : Set BooleanRelation :=
  closNeq (Γ ∪ {trivialRel, eqRel})

/-! ### Basic closure properties of `closNeq` and `clos` -/

/-- Every relation in `Γ` belongs to `closNeq Γ`. -/
theorem subset_closNeq (Γ : Set BooleanRelation) : Γ ⊆ closNeq Γ := by
  intro R hR
  refine ⟨0, [⟨R, Or.inl hR, Sum.inl⟩], fun i => ⟨_, List.mem_singleton_self _, ⟨i, rfl⟩⟩,
    fun a => ?_⟩
  simp only [List.mem_singleton, forall_eq, RelAtom.eval]
  exact ⟨fun ha => ⟨Fin.elim0, ha⟩, fun ⟨_, hb⟩ => hb⟩

/-- Every empty relation belongs to `closNeq Γ` for every `Γ`. -/
theorem mem_closNeq_of_empty {Γ : Set BooleanRelation} {R : BooleanRelation} (hR : R.rel = ∅) :
    R ∈ closNeq Γ := by
  refine ⟨0, [⟨R, Or.inr hR, Sum.inl⟩], fun i => ⟨_, List.mem_singleton_self _, ⟨i, rfl⟩⟩,
    fun a => ?_⟩
  simp only [hR, Set.mem_empty_iff_false, false_iff, not_exists]
  intro _ h
  have := h _ (List.mem_singleton_self _)
  simp [RelAtom.eval, hR] at this

/-- `emptyRel` belongs to `closNeq Γ` for every `Γ`. -/
theorem emptyRel_mem_closNeq (Γ : Set BooleanRelation) : emptyRel ∈ closNeq Γ :=
  mem_closNeq_of_empty rfl

/-- `closNeq` is monotone. -/
theorem closNeq_mono {Γ Δ : Set BooleanRelation} (h : Γ ⊆ Δ) : closNeq Γ ⊆ closNeq Δ := by
  intro R ⟨m, atoms, hcov, hev⟩
  refine ⟨m, atoms.map fun c => ⟨c.rel, c.mem.imp_left (fun hc => h hc), c.scope⟩,
    fun i => ?_, fun a => ?_⟩
  · obtain ⟨c, hc, hi⟩ := hcov i
    exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hi⟩
  · rw [hev]
    exact exists_congr fun b => by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        RelAtom.eval]

/-- `closNeq` is idempotent: `⟨⟨Γ⟩_≠⟩_≠ = ⟨Γ⟩_≠`. -/
theorem closNeq_idem (Γ : Set BooleanRelation) : closNeq (closNeq Γ) = closNeq Γ := by
  classical
  refine Set.Subset.antisymm ?_ (subset_closNeq (closNeq Γ))
  intro R ⟨m, atoms, hcov, hev⟩
  have hdef : ∀ c : RelAtom (closNeq Γ ∪ emptyRels) (Fin R.arity ⊕ Fin m),
      EfppDefinable Γ c.rel := fun c => by
    rcases c.mem with hc | hce
    · exact hc
    · exact mem_closNeq_of_empty hce
  choose aux sub hsub_cov hsub_eval using hdef
  let offset : ℕ → ℕ := fun k => (atoms.take k).foldr (fun c acc => aux c + acc) 0
  let totalAux : ℕ := offset atoms.length
  have hoffset_le (k : ℕ) (hk : k < atoms.length) :
      offset k + aux atoms[k] ≤ totalAux := by
    have hstep : ∀ (l : List (RelAtom (closNeq Γ ∪ emptyRels) (Fin R.arity ⊕ Fin m)))
        (k : ℕ) (hk : k < l.length),
        (l.take k).foldr (fun c acc => aux c + acc) 0 + aux l[k] ≤
          (l.take l.length).foldr (fun c acc => aux c + acc) 0 := by
      intro l
      induction l with
      | nil => intro _ hk; simp at hk
      | cons hd tl ih =>
        intro k hk
        cases k with
        | zero =>
          simp only [List.take_zero, List.foldr_nil, zero_add, List.getElem_cons_zero,
            List.take_length, List.foldr_cons]
          omega
        | succ k =>
          have hk' : k < tl.length := Nat.lt_of_succ_lt_succ hk
          have h := ih k hk'
          simp only [List.take_succ_cons, List.foldr_cons, List.getElem_cons_succ,
            List.take_length] at h ⊢
          omega
    exact hstep atoms k hk
  let liftScope (k : ℕ) (hk : k < atoms.length) (c : RelAtom (Γ ∪ emptyRels)
      (Fin atoms[k].rel.arity ⊕ Fin (aux atoms[k]))) :
      RelAtom (Γ ∪ emptyRels) (Fin R.arity ⊕ Fin (m + totalAux)) :=
    ⟨c.rel, c.mem, fun j => Sum.elim
      (fun p => Sum.elim Sum.inl (fun u => Sum.inr (finSumFinEquiv (Sum.inl u))) (atoms[k].scope p))
      (fun q => Sum.inr (finSumFinEquiv (Sum.inr ⟨offset k + q.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left q.isLt _) (hoffset_le k hk)⟩)))
      (c.scope j)⟩
  let newAtoms : List (RelAtom (Γ ∪ emptyRels) (Fin R.arity ⊕ Fin (m + totalAux))) :=
    (List.finRange atoms.length).flatMap fun k =>
      (sub atoms[k.val]).map (liftScope k.val k.isLt)
  refine ⟨m + totalAux, newAtoms, ?_, ?_⟩
  · intro i
    obtain ⟨c, hc, p, hp⟩ := hcov i
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨d, hd, q, hq⟩ := hsub_cov atoms[k] p
    refine ⟨liftScope k hk d, ?_, q, ?_⟩
    · simp only [newAtoms, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨⟨k, hk⟩, d, hd, rfl⟩
    · dsimp only [liftScope]
      rw [hq]
      simp only [Sum.elim_inl, hp]
  · intro a
    rw [hev]
    constructor
    · rintro ⟨b, hb⟩
      have hex (k : Fin atoms.length) :
          ∃ bk : Fin (aux atoms[k.val]) → Bool,
            ∀ d : RelAtom (Γ ∪ emptyRels) (Fin atoms[k.val].rel.arity ⊕ Fin (aux atoms[k.val])),
              d ∈ sub atoms[k.val] → d.eval (Sum.elim (Sum.elim a b ∘ atoms[k.val].scope) bk) :=
        (hsub_eval atoms[k.val] (Sum.elim a b ∘ atoms[k.val].scope)).mp
          (hb _ (List.getElem_mem k.isLt))
      choose bk hbk using hex
      have hdisj : ∀ (k₁ k₂ : Fin atoms.length) (q₁ : Fin (aux atoms[k₁.val]))
          (q₂ : Fin (aux atoms[k₂.val])),
          offset k₁.val + q₁.val = offset k₂.val + q₂.val →
            k₁ = k₂ ∧ q₁.val = q₂.val := by
        intro k₁ k₂ q₁ q₂ heq
        have hmono : ∀ (i j : ℕ) (hij : i < j) (hj : j < atoms.length),
            offset i + aux (atoms[i]'(Nat.lt_trans hij hj)) ≤ offset j := by
          intro i j hij hj
          have hgen : ∀ (l : List (RelAtom (closNeq Γ ∪ emptyRels) (Fin R.arity ⊕ Fin m)))
              (i j : ℕ) (hij : i < j) (hj : j < l.length),
              (l.take i).foldr (fun c acc => aux c + acc) 0 + aux (l[i]'(Nat.lt_trans hij hj)) ≤
                (l.take j).foldr (fun c acc => aux c + acc) 0 := by
            intro l
            induction l with
            | nil => intro _ _ _ hj; simp at hj
            | cons hd tl ih =>
              intro i j hij hj
              cases j with
              | zero => omega
              | succ j =>
                cases i with
                | zero =>
                  simp only [List.take_zero, List.foldr_nil, zero_add, List.getElem_cons_zero,
                    List.take_succ_cons, List.foldr_cons]
                  omega
                | succ i =>
                  have h := ih i j (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
                  simp only [List.take_succ_cons, List.foldr_cons, List.getElem_cons_succ] at h ⊢
                  omega
          exact hgen atoms i j hij hj
        rcases lt_trichotomy k₁.val k₂.val with hlt | heqk | hgt
        · have := hmono k₁.val k₂.val hlt k₂.isLt; omega
        · have hk : k₁ = k₂ := Fin.ext heqk
          have hoff : offset k₁.val = offset k₂.val := congrArg offset heqk
          exact ⟨hk, by omega⟩
        · have := hmono k₂.val k₁.val hgt k₁.isLt; omega
      let bAux : Fin totalAux → Bool := fun idx =>
        if h : ∃ (k : Fin atoms.length) (q : Fin (aux atoms[k.val])),
            offset k.val + q.val = idx.val then
          bk h.choose h.choose_spec.choose
        else false
      let b' : Fin (m + totalAux) → Bool := fun u => Sum.elim b bAux (finSumFinEquiv.symm u)
      refine ⟨b', fun d hd => ?_⟩
      simp only [newAtoms, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hd
      obtain ⟨k, c, hc, rfl⟩ := hd
      have hcomp : Sum.elim a b' ∘ (liftScope k.val k.isLt c).scope =
          Sum.elim (Sum.elim a b ∘ atoms[k.val].scope) (bk k) ∘ c.scope := by
        funext j
        simp only [Function.comp_apply, liftScope]
        cases hcs : c.scope j with
        | inl p =>
          cases hsc : atoms[k.val].scope p with
          | inl i => simp [hsc]
          | inr u => simp [hsc, b']
        | inr q =>
          simp only [Sum.elim_inr, b', Equiv.symm_apply_apply]
          have hex' : ∃ (k' : Fin atoms.length) (q' : Fin (aux atoms[k'.val])),
              offset k'.val + q'.val = offset k.val + q.val := ⟨k, q, rfl⟩
          simp only [bAux, hex', ↓reduceDIte]
          obtain ⟨hk, hq⟩ := hdisj _ k _ q hex'.choose_spec.choose_spec
          have hbk_eq : ∀ (k' : Fin atoms.length) (q' : Fin (aux atoms[k'.val])),
              k' = k → q'.val = q.val → bk k' q' = bk k q := by
            rintro _ q' rfl hq'; congr 1; exact Fin.ext hq'
          exact hbk_eq _ _ hk hq
      change (Sum.elim a b' ∘ (liftScope k.val k.isLt c).scope) ∈ c.rel.rel
      rw [hcomp]
      exact hbk k c hc
    · rintro ⟨b', hb'⟩
      let b : Fin m → Bool := fun u => b' (finSumFinEquiv (Sum.inl u))
      refine ⟨b, fun c hc => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [RelAtom.eval, hsub_eval atoms[k]]
      refine ⟨fun q => b' (finSumFinEquiv (Sum.inr ⟨offset k + q.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left q.isLt _) (hoffset_le k hk)⟩)), fun d hd => ?_⟩
      have hd' : liftScope k hk d ∈ newAtoms := by
        simp only [newAtoms, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact ⟨⟨k, hk⟩, d, hd, rfl⟩
      have hcomp : Sum.elim (Sum.elim a b ∘ atoms[k].scope)
            (fun q => b' (finSumFinEquiv (Sum.inr ⟨offset k + q.val,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left q.isLt _) (hoffset_le k hk)⟩))) ∘ d.scope =
          Sum.elim a b' ∘ (liftScope k hk d).scope := by
        funext j
        simp only [Function.comp_apply, liftScope]
        cases d.scope j with
        | inl p =>
          cases hsc : atoms[k].scope p <;> simp [hsc, b]
        | inr q => rfl
      change _ ∈ d.rel.rel
      rw [hcomp]
      exact hb' _ hd'

/-- Every relation in `Γ` belongs to `clos Γ`. -/
theorem subset_clos (Γ : Set BooleanRelation) : Γ ⊆ clos Γ :=
  Set.Subset.trans (Set.subset_union_left) (subset_closNeq _)

/-- `closNeq Γ ⊆ clos Γ`. -/
theorem closNeq_subset_clos (Γ : Set BooleanRelation) : closNeq Γ ⊆ clos Γ :=
  closNeq_mono Set.subset_union_left

/-- `clos` is monotone. -/
theorem clos_mono {Γ Δ : Set BooleanRelation} (h : Γ ⊆ Δ) : clos Γ ⊆ clos Δ :=
  closNeq_mono (Set.union_subset_union_left _ h)

/-- `trivialRel` belongs to `clos Γ`. -/
theorem trivialRel_mem_clos (Γ : Set BooleanRelation) : trivialRel ∈ clos Γ :=
  subset_closNeq _ (Or.inr (Or.inl rfl))

/-- `eqRel` belongs to `clos Γ`. -/
theorem eqRel_mem_clos (Γ : Set BooleanRelation) : eqRel ∈ clos Γ :=
  subset_closNeq _ (Or.inr (Or.inr rfl))

/-- `clos` is idempotent: `⟨⟨Γ⟩⟩ = ⟨Γ⟩`. -/
theorem clos_idem (Γ : Set BooleanRelation) : clos (clos Γ) = clos Γ := by
  refine Set.Subset.antisymm ?_ (subset_clos (clos Γ))
  calc clos (clos Γ)
      = closNeq (closNeq (Γ ∪ {trivialRel, eqRel}) ∪ {trivialRel, eqRel}) := rfl
    _ ⊆ closNeq (closNeq (Γ ∪ {trivialRel, eqRel})) := by
        refine closNeq_mono (Set.union_subset Set.Subset.rfl ?_)
        intro x hx
        exact subset_closNeq _ (Or.inr hx)
    _ = clos Γ := closNeq_idem _

/-- `closNeq` equals `closNeq` after adjoining any subset of `closNeq`. -/
theorem closNeq_union_subset {Γ Δ : Set BooleanRelation} (h : Δ ⊆ closNeq Γ) :
    closNeq (Γ ∪ Δ) = closNeq Γ :=
  Set.Subset.antisymm
    (by
      calc closNeq (Γ ∪ Δ) ⊆ closNeq (closNeq Γ) :=
            closNeq_mono (Set.union_subset (subset_closNeq Γ) h)
        _ = closNeq Γ := closNeq_idem Γ)
    (closNeq_mono Set.subset_union_left)

/-- `clos` equals `clos` after adjoining any subset of `clos`. -/
theorem clos_eq_of_subset {Γ Δ : Set BooleanRelation} (h₁ : Γ ⊆ clos Δ) (h₂ : Δ ⊆ clos Γ) :
    clos Γ = clos Δ := by
  refine Set.Subset.antisymm ?_ ?_
  · calc clos Γ ⊆ clos (clos Δ) := clos_mono h₁
      _ = clos Δ := clos_idem Δ
  · calc clos Δ ⊆ clos (clos Γ) := clos_mono h₂
      _ = clos Γ := clos_idem Γ

/-! ### Named Boolean Co-Clones (Post's Lattice) -/

/-- `BR` (`II₂`): all Boolean relations. -/
@[expose] def coClone_BR : Set BooleanRelation := Set.univ

/-- `II₀`: all 0-valid Boolean relations (generated by `DUP`, `x → y`, and `F`). -/
@[expose] def coClone_II0 : Set BooleanRelation := clos {dupRel, impRel, falseRel}
/-- Formula for `coClone_II0`. -/
theorem coClone_II0_eq : coClone_II0 = clos {dupRel, impRel, falseRel} := rfl

/-- `IN₂`: complementive Boolean relations (generated by `NAE`). -/
@[expose] def coClone_IN2 : Set BooleanRelation := clos {naeRel}
/-- Formula for `coClone_IN2`. -/
theorem coClone_IN2_eq : coClone_IN2 = clos {naeRel} := rfl

/-- `IN`: complementive 0- and 1-valid Boolean relations (generated by `DUP`). -/
@[expose] def coClone_IN : Set BooleanRelation := clos {dupRel}
/-- Formula for `coClone_IN`. -/
theorem coClone_IN_eq : coClone_IN = clos {dupRel} := rfl

/-- `IE₂`: Horn relations. -/
@[expose] def coClone_IE2 : Set BooleanRelation :=
  clos ({falseRel, trueRel} ∪ Set.range hornClauseRel)
/-- Formula for `coClone_IE2`. -/
theorem coClone_IE2_eq : coClone_IE2 = clos ({falseRel, trueRel} ∪ Set.range hornClauseRel) := rfl

/-- `IV₂`: dual-Horn relations. -/
@[expose] def coClone_IV2 : Set BooleanRelation :=
  clos ({falseRel, trueRel} ∪ Set.range dualHornClauseRel)
/-- Formula for `coClone_IV2`. -/
theorem coClone_IV2_eq :
    coClone_IV2 = clos ({falseRel, trueRel} ∪ Set.range dualHornClauseRel) := rfl

/-- `IL₂`: affine relations. -/
@[expose] def coClone_IL2 : Set BooleanRelation :=
  clos (Set.range fun p : ℕ × Bool => affineEqRel p.1 p.2)

/-- `IL`: 0- and 1-valid even-arity affine relations (generated by `EVEN⁴`). -/
@[expose] def coClone_IL : Set BooleanRelation := clos {even4Rel}

/-- `ID₂`: bijunctive / 2-CNF relations. -/
@[expose] def coClone_ID2 : Set BooleanRelation :=
  clos ({falseRel, trueRel} ∪ Set.range fun p : Bool × Bool => twoClauseRel p.1 p.2)

/-- `ID`: strict 2-affine relations (generated by `R_≠`). -/
@[expose] def coClone_ID : Set BooleanRelation := clos {neqRel}

/-- `IM`: implicative 0- and 1-valid relations (generated by `x → y`). -/
@[expose] def coClone_IM : Set BooleanRelation := clos {impRel}
/-- Formula for `coClone_IM`. -/
theorem coClone_IM_eq : coClone_IM = clos {impRel} := rfl

/-- `IS₁₂` (`EN`): essentially negative relations. -/
@[expose] def coClone_IS12 : Set BooleanRelation := clos langENMinus
/-- Formula for `coClone_IS12`. -/
theorem coClone_IS12_eq : coClone_IS12 = clos langENMinus := rfl

/-- `IS₀₂` (`EP`): essentially positive relations. -/
@[expose] def coClone_IS02 : Set BooleanRelation := clos langEPMinus
/-- Formula for `coClone_IS02`. -/
theorem coClone_IS02_eq : coClone_IS02 = clos langEPMinus := rfl

/-- `IS₁²`: width-2 negative relations (generated by `¬x ∨ ¬y`). -/
@[expose] def coClone_IS1_2 : Set BooleanRelation := clos {nandRel}

/-- `IS₁₁²`: generated by `x → y` and `¬x ∨ ¬y`. -/
@[expose] def coClone_IS11_2 : Set BooleanRelation := clos {impRel, nandRel}

/-- `IR₁`: generated by `T = {(1)}`. -/
@[expose] def coClone_IR1 : Set BooleanRelation := clos {trueRel}

/-- `IR₀`: generated by `F = {(0)}`. -/
@[expose] def coClone_IR0 : Set BooleanRelation := clos {falseRel}
/-- Formula for `coClone_IR0`. -/
theorem coClone_IR0_eq : coClone_IR0 = clos {falseRel} := rfl

/-- `IBF` (`IR`): generated by `∅` (equality and trivial relations only). -/
@[expose] def coClone_IBF : Set BooleanRelation := clos ∅

/-- A constraint language `Γ` is Schaefer if `Γ` is contained in one of `IE₂`, `IL₂`, `IV₂`,
or `ID₂` (Horn, affine, dual-Horn, or 2-CNF). -/
@[expose]
def IsSchaefer (Γ : Set BooleanRelation) : Prop :=
  Γ ⊆ coClone_IE2 ∨ Γ ⊆ coClone_IL2 ∨ Γ ⊆ coClone_IV2 ∨ Γ ⊆ coClone_ID2

/-! ### Lemma 3.1 (`lemma:can_define`) -/

/-- Helper: collapse equality-linked variables in a pp-definition over `Γ ∪ {t, R_=}` and
remove `t` and `R_=` atoms. If `R` is irredundant, distinct free variables lie in distinct
equivalence classes, giving an efpp-definition over `Γ ∪ {t}` (and over `Γ` when `R` is
also free of fictitious coordinates). -/
private theorem efpp_elim_eq_and_trivial {Γ : Set BooleanRelation} {R : BooleanRelation}
    (hR : R ∈ clos Γ) (hirr : IsIrredundant R) :
    ∃ (m' : ℕ) (atoms' : List (RelAtom (Γ ∪ emptyRels) (Fin R.arity ⊕ Fin m'))),
      ∀ a : Fin R.arity → Bool, a ∈ R.rel ↔
        ∃ b : Fin m' → Bool, ∀ c ∈ atoms', c.eval (Sum.elim a b) := by
  classical
  obtain ⟨m, atoms, _, hev⟩ := hR
  -- Equivalence relation generated by `R_=` atoms on `Fin R.arity ⊕ Fin m`.
  let eqStep (u v : Fin R.arity ⊕ Fin m) : Prop :=
    ∃ c ∈ atoms, ∃ (hrel : c.rel = eqRel),
      ((c.scope (Fin.cast (congrArg BooleanRelation.arity hrel.symm) ⟨0, by decide⟩) = u ∧
        c.scope (Fin.cast (congrArg BooleanRelation.arity hrel.symm) ⟨1, by decide⟩) = v) ∨
       (c.scope (Fin.cast (congrArg BooleanRelation.arity hrel.symm) ⟨0, by decide⟩) = v ∧
        c.scope (Fin.cast (congrArg BooleanRelation.arity hrel.symm) ⟨1, by decide⟩) = u))
  let eqv := Relation.EqvGen eqStep
  have heqv_idem : ∀ u v, Relation.EqvGen eqv u v → eqv u v := by
    intro u v h
    induction h with
    | rel _ _ hr => exact hr
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  -- Every satisfying assignment of `atoms` respects `eqv`.
  have heqv_sound : ∀ (σ : Fin R.arity ⊕ Fin m → Bool),
      (∀ c ∈ atoms, c.eval σ) → ∀ u v, eqv u v → σ u = σ v := by
    intro σ hσ u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨c, hc, hrel, hsc⟩ := h
      have hcσ : σ ∘ c.scope ∈ c.rel.rel := hσ c hc
      have hcσ' : σ (c.scope (Fin.cast (congrArg BooleanRelation.arity hrel.symm) ⟨0, by decide⟩)) =
          σ (c.scope (Fin.cast (congrArg BooleanRelation.arity hrel.symm) ⟨1, by decide⟩)) := by
        cases c with
        | mk rel mem scope =>
          dsimp only at hrel
          subst hrel
          exact hcσ
      rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcσ'
      · exact hcσ'.symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  -- Distinct free variables cannot be equivalent, since `R` is irredundant.
  have hfree_inj : ∀ i j : Fin R.arity, eqv (Sum.inl i) (Sum.inl j) → i = j := by
    intro i j hij
    by_contra hne
    refine hirr i ⟨j, fun h => hne h.symm, fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := (hev a).mp ha
    exact heqv_sound (Sum.elim a b) hb (Sum.inl i) (Sum.inl j) hij
  -- Map each variable to a representative of its `eqv`-class, choosing `Sum.inl i` whenever
  -- the class contains a free variable.
  let Q := Quot eqv
  let qFree : Fin R.arity → Q := fun i => Quot.mk eqv (Sum.inl i)
  have hqFree_inj : Function.Injective qFree := fun i j h =>
    hfree_inj i j (heqv_idem _ _ (Quot.eq.mp h))
  let nonFreeQ : Set Q := {q | q ∉ Set.range qFree}
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype nonFreeQ := Fintype.ofFinite nonFreeQ
  let eNF : nonFreeQ ≃ Fin (Fintype.card nonFreeQ) := Fintype.equivFin nonFreeQ
  let rep : Fin R.arity ⊕ Fin m → Fin R.arity ⊕ Fin (Fintype.card nonFreeQ) := fun u =>
    if h : Quot.mk eqv u ∈ Set.range qFree then Sum.inl h.choose
    else Sum.inr (eNF ⟨Quot.mk eqv u, h⟩)
  have hrep_inl (i : Fin R.arity) : rep (Sum.inl i) = Sum.inl i := by
    have h : Quot.mk eqv (Sum.inl i) ∈ Set.range qFree := ⟨i, rfl⟩
    simp only [rep, h, ↓reduceDIte, hqFree_inj h.choose_spec]
  have hrep_eqv : ∀ u v, eqv u v → rep u = rep v := by
    intro u v huv
    have hq : Quot.mk eqv u = Quot.mk eqv v := Quot.sound huv
    simp only [rep, hq]
  have hrep_eq_iff : ∀ u v, rep u = rep v ↔ eqv u v := by
    intro u v
    refine ⟨fun h => ?_, hrep_eqv u v⟩
    have hq : Quot.mk eqv u = Quot.mk eqv v := by
      simp only [rep] at h
      split_ifs at h with hu hv
      · have hch : hu.choose = hv.choose := Sum.inl.inj h
        exact hu.choose_spec.symm.trans (hch ▸ hv.choose_spec)
      · exact congrArg Subtype.val (eNF.injective (Sum.inr.inj h))
    exact heqv_idem _ _ (Quot.eq.mp hq)
  -- Filter out `trivialRel` and `eqRel` atoms and apply `rep`.
  let kept : List (RelAtom (Γ ∪ emptyRels) (Fin R.arity ⊕ Fin (Fintype.card nonFreeQ))) :=
    atoms.filterMap fun c =>
      if h : c.rel ∈ Γ ∪ emptyRels then
        some ⟨c.rel, h, rep ∘ c.scope⟩
      else none
  refine ⟨Fintype.card nonFreeQ, kept, fun a => ?_⟩
  rw [hev]
  constructor
  · rintro ⟨b, hb⟩
    let σ := Sum.elim a b
    have hσq : ∀ u v, eqv u v → σ u = σ v := heqv_sound σ hb
    let liftB : Fin (Fintype.card nonFreeQ) → Bool := fun idx =>
      Quot.liftOn (eNF.symm idx).val σ (fun u v h => hσq u v h)
    refine ⟨liftB, fun d hd => ?_⟩
    simp only [kept, List.mem_filterMap] at hd
    obtain ⟨c, hc, hsome⟩ := hd
    split_ifs at hsome with hmem
    cases hsome
    have hval : Sum.elim a liftB ∘ (rep ∘ c.scope) = σ ∘ c.scope := by
      funext j
      simp only [Function.comp_apply, rep]
      split_ifs with h
      · have heq := (hrep_eq_iff (c.scope j) (Sum.inl h.choose)).mp (by
          rw [hrep_inl]; simp only [rep, h, ↓reduceDIte])
        exact (hσq _ _ heq).symm
      · simp only [Sum.elim_inr, liftB, Equiv.symm_apply_apply]
    change _ ∈ c.rel.rel
    rw [hval]
    exact hb c hc
  · rintro ⟨b', hb'⟩
    refine ⟨fun j => Sum.elim a b' (rep (Sum.inr j)), fun c hc => ?_⟩
    have hcomp : Sum.elim a (fun j => Sum.elim a b' (rep (Sum.inr j))) = Sum.elim a b' ∘ rep := by
      funext u
      cases u with
      | inl i => simp [hrep_inl]
      | inr j => rfl
    change (Sum.elim a (fun j => Sum.elim a b' (rep (Sum.inr j))) ∘ c.scope) ∈ c.rel.rel
    rw [hcomp]
    by_cases hmem : c.rel ∈ Γ ∪ emptyRels
    · have hd : ⟨c.rel, hmem, rep ∘ c.scope⟩ ∈ kept := by
        simp only [kept, List.mem_filterMap]
        exact ⟨c, hc, by simp [hmem]⟩
      exact hb' _ hd
    · rcases c.mem with hcΓ | hce
      · rcases hcΓ with hcΓ | hcteq
        · exact False.elim (hmem (Or.inl hcΓ))
        · rcases hcteq with htr | heqr
          · cases c with
            | mk rel mem scope =>
              dsimp only at htr; subst htr; exact Set.mem_univ _
          · have heq : eqv (c.scope (Fin.cast (congrArg BooleanRelation.arity heqr.symm) ⟨0,
            by decide⟩))
                (c.scope (Fin.cast (congrArg BooleanRelation.arity heqr.symm) ⟨1, by decide⟩)) :=
              Relation.EqvGen.rel _ _ ⟨c, hc, heqr, Or.inl ⟨rfl, rfl⟩⟩
            have hrep_eq := hrep_eqv _ _ heq
            cases c with
            | mk rel mem scope =>
              dsimp only at heqr; subst heqr
              exact congrArg (Sum.elim a b') hrep_eq
      · exact False.elim (hmem (Or.inr hce))

/-- **Lemma 3.1** of `arXiv:2607.21183`.
Let `Γ` be a set of Boolean relations and `R ∈ ⟨Γ⟩`.
1. If `R` is prime, then `R ∈ ⟨Γ⟩_≠`.
2. If `R` is irredundant, then `R ∈ ⟨Γ ∪ {t}⟩_≠`.
3. Otherwise, `R ∈ ⟨Γ ∪ {R_=}⟩_≠`. -/
theorem lemma_can_define {Γ : Set BooleanRelation} {R : BooleanRelation} (hR : R ∈ clos Γ) :
    (IsPrime R → R ∈ closNeq Γ) ∧
    (IsIrredundant R → R ∈ closNeq (Γ ∪ {trivialRel})) ∧
    R ∈ closNeq (Γ ∪ {eqRel}) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hirr, hnofic⟩
    obtain ⟨m', atoms', hev⟩ := efpp_elim_eq_and_trivial hR hirr
    refine ⟨m', atoms', fun i => ?_, hev⟩
    by_contra hmiss
    refine hnofic i fun a => ?_
    have hsame : ∀ c ∈ atoms', ∀ b : Fin m' → Bool,
        c.eval (Sum.elim a b) ↔ c.eval (Sum.elim (flipAt a i) b) := by
      intro c hc b
      have harg : Sum.elim a b ∘ c.scope = Sum.elim (flipAt a i) b ∘ c.scope := by
        funext j
        simp only [Function.comp_apply]
        cases hs : c.scope j with
        | inl p =>
          have hpi : p ≠ i := fun h => hmiss ⟨c, hc, j, h ▸ hs⟩
          simp [flipAt, hpi]
        | inr q => rfl
      simp [RelAtom.eval, harg]
    rw [hev, hev]
    exact exists_congr fun b => forall₂_congr fun c hc => hsame c hc b
  · intro hirr
    obtain ⟨m', atoms', hev⟩ := efpp_elim_eq_and_trivial hR hirr
    let lifted : List (RelAtom ((Γ ∪ {trivialRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin m')) :=
      atoms'.map fun c => ⟨c.rel, c.mem.imp_left Or.inl, c.scope⟩
    let pad : List (RelAtom ((Γ ∪ {trivialRel}) ∪ emptyRels) (Fin R.arity ⊕ Fin m')) :=
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl i⟩
    refine ⟨m', lifted ++ pad, fun i => ?_, fun a => ?_⟩
    · refine ⟨⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl i⟩, ?_, ⟨0, Nat.zero_lt_one⟩, rfl⟩
      simp only [List.mem_append, pad, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨i, rfl⟩
    · rw [hev]
      refine exists_congr fun b => ?_
      simp only [List.mem_append, lifted, pad, List.mem_map, List.mem_finRange, true_and]
      constructor
      · intro h c hc
        rcases hc with ⟨d, hd, rfl⟩ | ⟨i, rfl⟩
        · exact h d hd
        · exact Set.mem_univ _
      · intro h d hd
        exact h _ (Or.inl ⟨d, hd, rfl⟩)
  · have htriv : trivialRel ∈ closNeq (Γ ∪ {eqRel}) := by
      refine ⟨0, [⟨eqRel, Or.inl (Or.inr rfl), fun _ => Sum.inl ⟨0, Nat.zero_lt_one⟩⟩],
        fun i => ⟨_, List.mem_singleton_self _, ⟨0, Nat.zero_lt_two⟩, by fin_cases i; rfl⟩,
        fun a => ?_⟩
      simp only [List.mem_singleton, forall_eq, RelAtom.eval]
      exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => Set.mem_univ _⟩
    have hsub : Γ ∪ {trivialRel, eqRel} ⊆ closNeq (Γ ∪ {eqRel}) := by
      intro x hx
      rcases hx with hx | hx
      · exact subset_closNeq _ (Or.inl hx)
      · rcases hx with rfl | rfl
        · exact htriv
        · exact subset_closNeq _ (Or.inr rfl)
    exact closNeq_idem _ ▸ closNeq_mono hsub hR

/-! ### Lemma 3.2 (`lemma:weak_def`) -/

/-- Helper: if `trivialRel ∉ closNeq Γ`, then every relation in `closNeq Γ` has at most one
tuple (equivalently, every relation in `Γ` has at most one tuple). -/
private theorem subsingleton_of_not_trivialRel_mem_closNeq {Γ : Set BooleanRelation}
    (ht : trivialRel ∉ closNeq Γ) {R : BooleanRelation} (hR : R ∈ closNeq Γ) :
    ¬ HasAtLeastTwoTuples R := by
  rintro ⟨t, s, htR, hsR, hne⟩
  have hcoord : ∃ i : Fin R.arity, t i ≠ s i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hcoord
  apply ht
  have hdef : trivialRel ∈ closNeq {R} := by
    let m := R.arity
    let scope : Fin R.arity → Fin trivialRel.arity ⊕ Fin R.arity := fun j =>
      if j = i then Sum.inl ⟨0, Nat.zero_lt_one⟩ else Sum.inr j
    refine ⟨m, [⟨R, Or.inl rfl, scope⟩],
      fun k => ⟨_, List.mem_singleton_self _, i, by fin_cases k; simp [scope]⟩, fun a => ?_⟩
    simp only [List.mem_singleton, forall_eq, RelAtom.eval]
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    by_cases ha : a ⟨0, Nat.zero_lt_one⟩ = t i
    · refine ⟨t, ?_⟩
      have heq : Sum.elim a t ∘ scope = t := by
        funext j; rw [Function.comp_apply]; dsimp only [scope]
        split_ifs with h
        · rw [h, Sum.elim_inl, ha]
        · rfl
      change (Sum.elim a t ∘ scope) ∈ R.rel
      rwa [heq]
    · have has : a ⟨0, Nat.zero_lt_one⟩ = s i := by
        cases h0 : a ⟨0, Nat.zero_lt_one⟩ <;> cases h1 : t i <;> cases h2 : s i <;> simp_all
      refine ⟨s, ?_⟩
      have heq : Sum.elim a s ∘ scope = s := by
        funext j; rw [Function.comp_apply]; dsimp only [scope]
        split_ifs with h
        · rw [h, Sum.elim_inl, has]
        · rfl
      change (Sum.elim a s ∘ scope) ∈ R.rel
      rwa [heq]
  exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr hR) hdef

/-- Helper: any nonempty relation with `|R| ≤ 1` is a singleton, hence lies in `closNeq {F, T}`
when restricted to its forced-0 / forced-1 coordinates; specifically `eqRel ∉ closNeq (Γ ∪ {t})`
whenever `trivialRel ∉ closNeq Γ`. -/
private theorem not_eqRel_mem_closNeq_union_trivial {Γ : Set BooleanRelation}
    (ht : trivialRel ∉ closNeq Γ) : eqRel ∉ closNeq (Γ ∪ {trivialRel}) := by
  intro heq
  obtain ⟨m, atoms, _, hev⟩ := heq
  have h00 : (fun _ : Fin 2 => false) ∈ eqRel.rel := rfl
  have h11 : (fun _ : Fin 2 => true) ∈ eqRel.rel := rfl
  obtain ⟨b0, hb0⟩ := (hev (fun _ => false)).mp h00
  obtain ⟨b1, hb1⟩ := (hev (fun _ => true)).mp h11
  have hno_free : ∀ c ∈ atoms, c.rel ∈ Γ →
      ∀ j, c.scope j ≠ Sum.inl ⟨0, by decide⟩ ∧ c.scope j ≠ Sum.inl ⟨1, by decide⟩ := by
    intro c hc hcΓ j
    have hsub := subsingleton_of_not_trivialRel_mem_closNeq ht (subset_closNeq Γ hcΓ)
    have hsame : Sum.elim (fun _ => false) b0 ∘ c.scope =
      Sum.elim (fun _ => true) b1 ∘ c.scope := by
      by_contra hdiff
      exact hsub ⟨_, _, hb0 c hc, hb1 c hc, hdiff⟩
    have hval := congrFun hsame j
    constructor <;> intro hj <;> simp [hj] at hval
  have hbad : (fun i : Fin eqRel.arity => if i = ⟨0, Nat.zero_lt_two⟩ then false else true) ∈
      eqRel.rel := by
    rw [hev]
    refine ⟨b0, fun c hc => ?_⟩
    rcases c.mem with hcΓ | hce
    · rcases hcΓ with hcΓ | hct
      · have hsame : Sum.elim (fun i : Fin eqRel.arity =>
              if i = ⟨0, Nat.zero_lt_two⟩ then false else true) b0 ∘ c.scope =
            Sum.elim (fun _ => false) b0 ∘ c.scope := by
          funext j
          simp only [Function.comp_apply]
          cases hs : c.scope j with
          | inl p =>
            fin_cases p
            · exact ((hno_free c hc hcΓ j).1 hs).elim
            · exact ((hno_free c hc hcΓ j).2 hs).elim
          | inr q => rfl
        rw [RelAtom.eval, hsame]
        exact hb0 c hc
      · cases c with
        | mk rel mem scope =>
          dsimp only at hct
          have hct' := Set.mem_singleton_iff.mp hct
          subst hct'
          exact Set.mem_univ _
    · have h0 := hb0 c hc
      change _ ∈ c.rel.rel at h0
      rw [show c.rel.rel = ∅ from hce] at h0
      exact False.elim h0
  have hft : (false : Bool) = true := hbad
  exact Bool.false_ne_true hft

/-- Helper: characterize `closNeq Δ` when `clos Δ = clos Γ` and `trivialRel ∉ closNeq Γ`. -/
private theorem closNeq_mem_triple_of_not_trivialRel {Γ Δ : Set BooleanRelation}
    (ht : trivialRel ∉ closNeq Γ) (hclos : clos Γ = clos Δ) :
    closNeq Δ = closNeq Γ ∨
    closNeq Δ = closNeq (Γ ∪ {trivialRel}) ∨
    closNeq Δ = closNeq (Γ ∪ {eqRel}) := by
  classical
  have hsub_clos : ∀ R ∈ Δ, R ∈ clos Γ := fun R hR => hclos ▸ subset_clos Δ hR
  -- First, any relation in `clos Γ` is determined by `eqRel`, `trivialRel`, and `Γ`:
  -- every `Γ`-atom has `|R| ≤ 1`, so `closNeq Γ` is closed under `closNeq`.
  by_cases heq : eqRel ∈ closNeq Δ
  · right; right
    have htriv : trivialRel ∈ closNeq Δ := by
      refine closNeq_idem Δ ▸ closNeq_mono (Set.singleton_subset_iff.mpr heq) ?_
      refine ⟨0, [⟨eqRel, Or.inl rfl, fun _ => Sum.inl ⟨0, Nat.zero_lt_one⟩⟩],
        fun i => ⟨_, List.mem_singleton_self _, ⟨0, Nat.zero_lt_two⟩, by fin_cases i; rfl⟩,
        fun a => ?_⟩
      simp only [List.mem_singleton, forall_eq, RelAtom.eval]
      exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => Set.mem_univ _⟩
    have h1 : closNeq Δ ⊆ closNeq (Γ ∪ {eqRel}) := by
      calc closNeq Δ ⊆ clos Δ := closNeq_subset_clos Δ
        _ = clos Γ := hclos.symm
        _ = closNeq (Γ ∪ {trivialRel, eqRel}) := rfl
        _ ⊆ closNeq (closNeq (Γ ∪ {eqRel})) := by
            refine closNeq_mono ?_
            intro x hx
            rcases hx with hx | hx
            · exact subset_closNeq _ (Or.inl hx)
            · rcases hx with rfl | rfl
              · exact closNeq_idem _ ▸ closNeq_mono
                  (Set.singleton_subset_iff.mpr (subset_closNeq _ (Or.inr rfl))) (by
                    refine ⟨0, [⟨eqRel, Or.inl rfl, fun _ => Sum.inl ⟨0, Nat.zero_lt_one⟩⟩],
                      fun i => ⟨_, List.mem_singleton_self _, ⟨0, by decide⟩, by fin_cases i; rfl⟩,
                      fun a => ?_⟩
                    simp only [List.mem_singleton, forall_eq, RelAtom.eval]
                    exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => Set.mem_univ _⟩)
              · exact subset_closNeq _ (Or.inr rfl)
        _ = closNeq (Γ ∪ {eqRel}) := closNeq_idem _
    have h2 : closNeq (Γ ∪ {eqRel}) ⊆ closNeq Δ := by
      calc closNeq (Γ ∪ {eqRel})
          ⊆ clos Γ := closNeq_mono (Set.union_subset Set.subset_union_left
              (Set.singleton_subset_iff.mpr (Or.inr (Or.inr rfl))))
        _ = clos Δ := hclos
        _ = closNeq (Δ ∪ {trivialRel, eqRel}) := rfl
        _ = closNeq Δ := closNeq_union_subset (by
            intro x hx; rcases hx with rfl | rfl; exacts [htriv, heq])
    exact Set.Subset.antisymm h1 h2
  · -- Now `eqRel ∉ closNeq Δ`. Every relation in `Δ` is in `clos Γ` and cannot have a
    -- free equality class of size ≥ 2; hence `Δ ⊆ closNeq (Γ ∪ {trivialRel})`.
    have hΔ_in_Γt : Δ ⊆ closNeq (Γ ∪ {trivialRel}) := by
      intro R hR
      have hRc : R ∈ clos Γ := hsub_clos R hR
      obtain ⟨m, atoms, hcov, hev⟩ := hRc
      -- First check: if `R` has two distinct tuples `t, s` agreeing on all coordinates `k` where
      -- they differ? Actually, if `R` has NO redundant coordinates of size ≥ 2 with non-constant
      -- values, then `R` is irredundant up to forced-constant coordinates!
      -- Specifically, suppose `∃ i j, i ≠ j ∧ (∀ a ∈ R.rel, a i = a j) ∧
      --   (∃ a ∈ R.rel, a i = false) ∧ (∃ a ∈ R.rel, a i = true)`.
      -- Then projecting `R` onto `(i, j)` yields `eqRel ∈ closNeq Δ`, contradicting `heq`!
      have hno_free_eq : ∀ i j : Fin R.arity, i ≠ j →
          (∀ a ∈ R.rel, a i = a j) →
          ¬ ((∃ a ∈ R.rel, a i = false) ∧ (∃ a ∈ R.rel, a i = true)) := by
        intro i j hij hsame ⟨⟨a0, ha0, ha0i⟩, ⟨a1, ha1, ha1i⟩⟩
        apply heq
        refine closNeq_idem Δ ▸ closNeq_mono (Set.singleton_subset_iff.mpr (subset_closNeq Δ hR)) ?_
        let scope : Fin R.arity → Fin eqRel.arity ⊕ Fin R.arity := fun k =>
          if k = i then Sum.inl ⟨0, by decide⟩ else if k =
            j then Sum.inl ⟨1, by decide⟩ else Sum.inr k
        refine ⟨R.arity, [⟨R, Or.inl rfl, scope⟩], ?_, fun a => ?_⟩
        · intro p
          fin_cases p
          · exact ⟨_, List.mem_singleton_self _, i, by simp [scope]⟩
          · exact ⟨_, List.mem_singleton_self _, j, by simp [scope, hij.symm]⟩
        · simp only [List.mem_singleton, forall_eq, RelAtom.eval]
          constructor
          · intro ha
            have ha' : a ⟨0, by decide⟩ = a ⟨1, by decide⟩ := ha
            cases h0 : a ⟨0, by decide⟩
            · refine ⟨a0, ?_⟩
              have hsc : Sum.elim a a0 ∘ scope = a0 := by
                funext k; rw [Function.comp_apply]; dsimp only [scope]
                split_ifs with h1 h2
                · rw [h1, Sum.elim_inl, h0, ha0i]
                · rw [h2, Sum.elim_inl, ← ha', h0, ← hsame a0 ha0, ha0i]
                · rfl
              change (Sum.elim a a0 ∘ scope) ∈ R.rel
              rwa [hsc]
            · refine ⟨a1, ?_⟩
              have hsc : Sum.elim a a1 ∘ scope = a1 := by
                funext k; rw [Function.comp_apply]; dsimp only [scope]
                split_ifs with h1 h2
                · rw [h1, Sum.elim_inl, h0, ha1i]
                · rw [h2, Sum.elim_inl, ← ha', h0, ← hsame a1 ha1, ha1i]
                · rfl
              change (Sum.elim a a1 ∘ scope) ∈ R.rel
              rwa [hsc]
          · rintro ⟨b, hb⟩
            have h := hsame (Sum.elim a b ∘ scope) hb
            rw [Function.comp_apply, Function.comp_apply] at h
            simp only [scope, ↓reduceIte, hij.symm, Sum.elim_inl] at h
            exact h
      -- Now show `R ∈ closNeq (Γ ∪ {trivialRel})` directly from `hRc` and `hno_free_eq`!
      -- If `R.rel = ∅`, then `R` is efpp-defined over `Γ ∪ {trivialRel}` via `emptyRel` + `t(x_i)`.
      by_cases hRne : R.rel.Nonempty
      · -- Since `R ∈ clos Γ` and every `c ∈ atoms` with `c.rel ∈ Γ` has `|c.rel| ≤ 1`,
        -- any `Γ`-atom forces its scope to a fixed Boolean value on all models of `atoms`.
        -- Collapse `eqRel`-classes in `atoms` and drop `trivialRel` and `eqRel` atoms.
        -- The ONLY way two distinct free vars `i, j` could be in the same `eqRel`-class is if
        -- `∀ a ∈ R.rel, a i = a j`. By `hno_free_eq`, `a i` is then CONSTANT on `R.rel`!
        -- Pick a model `a₀ ∈ R.rel` (so `a₀` witnesses the constant value on every such
        -- coordinate). If `a i` is constant on `R.rel` and `R ∈ clos Γ`, then the unary
        -- constant relation `{a₀ i}` belongs to `closNeq Γ` (by projecting `R` or via `Γ`),
        -- wait: even simpler, take the `eqv`-quotient of `atoms` ONLY merging two variables when
        -- forced by `eqRel`, and observe that if `Sum.inl i` and `Sum.inl j` are merged,
        -- then `i` is constant on `R`, so in `atoms` every `R`-model has `a i = a₀ i`,
        -- AND since `R ∈ clos Γ` and `R` is nonempty, every non-constant coordinate of `R`
        -- is strictly NOT `eqv`-linked to any other free coordinate!
        -- Wait: we must also keep constant free coordinates separate!
        -- Notice: if `i` is constant on `R` with value `v₀ = a₀ i`, does `{v₀}` lie in
        -- `closNeq Γ`? YES! Because in `clos Γ = closNeq (Γ ∪ {t, R_=})`, the unary relation
        -- `U(x) := ∃ y_≠i, R(y₁,...,x,...,y_r)` is PRIME (size 1, arity 1) and lies in `clos Γ`!
        -- So by Lemma 3.1(1), `U ∈ closNeq Γ`!!
        have hconst_mem : ∀ i : Fin R.arity, (∀ a ∈ R.rel, a i = hRne.some i) →
            (⟨1, {u | u 0 = hRne.some i}⟩ : BooleanRelation) ∈ closNeq Γ := by
          intro i hci
          let U : BooleanRelation := ⟨1, {u | u 0 = hRne.some i}⟩
          have hU_clos : U ∈ clos Γ := by
            have hU_in_R : U ∈ closNeq {R} := by
              let scope : Fin R.arity → Fin 1 ⊕ Fin R.arity := fun k =>
                if k = i then Sum.inl 0 else Sum.inr k
              refine ⟨R.arity, [⟨R, Or.inl rfl, scope⟩],
                fun p => ⟨_, List.mem_singleton_self _, i, by fin_cases p; simp [scope]⟩,
                fun u => ?_⟩
              simp only [U, Set.mem_ofPred_eq, List.mem_singleton, forall_eq, RelAtom.eval]
              constructor
              · intro hu
                refine ⟨hRne.some, ?_⟩
                have hsc : Sum.elim u hRne.some ∘ scope = hRne.some := by
                  funext k; simp only [Function.comp_apply, scope]
                  split_ifs with hk
                  · rw [hk]; exact hu
                  · rfl
                change (Sum.elim u hRne.some ∘ scope) ∈ R.rel
                rw [hsc]; exact hRne.some_mem
              · rintro ⟨b, hb⟩
                have h := hci (Sum.elim u b ∘ scope) hb
                simpa [scope] using h
            exact clos_idem Γ ▸ closNeq_subset_clos _
              (closNeq_mono (Set.singleton_subset_iff.mpr (hsub_clos R hR)) hU_in_R)
          have hU_prime : IsPrime U := by
            refine ⟨fun p ⟨q, hqp, _⟩ => hqp (Subsingleton.elim q p), fun p hfic => ?_⟩
            have h0 := (hfic (fun _ => hRne.some i)).mp (by fin_cases p; rfl)
            fin_cases p
            simp [flipAt, U] at h0
          exact (lemma_can_define hU_clos).1 hU_prime
        -- Now factor `R` into its constant coordinates and its non-constant coordinates!
        -- On the non-constant coordinates, `R` has NO redundant pairs (by `hno_free_eq`),
        -- so the projection `R_nc` onto non-constant coordinates is irredundant, hence
        -- `R_nc ∈ closNeq (Γ ∪ {trivialRel})` by Lemma 3.1(2)!
        -- And `R` is the conjunction of `R_nc` with the unary constant relations `U_i ∈ closNeq Γ`!
        let isConstCoord (i : Fin R.arity) : Prop := ∀ a ∈ R.rel, a i = hRne.some i
        let ncIdx := {i : Fin R.arity // ¬ isConstCoord i}
        let _ : Fintype ncIdx := Fintype.ofFinite ncIdx
        let eNC : ncIdx ≃ Fin (Fintype.card ncIdx) := Fintype.equivFin ncIdx
        let Rnc : BooleanRelation :=
          ⟨Fintype.card ncIdx, {u | ∃ a ∈ R.rel, ∀ k : ncIdx, u (eNC k) = a k.val}⟩
        have hRnc_clos : Rnc ∈ clos Γ := by
          let scope : Fin R.arity → Fin (Fintype.card ncIdx) ⊕ Fin R.arity := fun i =>
            if h : isConstCoord i then Sum.inr i else Sum.inl (eNC ⟨i, h⟩)
          have hRnc_in_R : Rnc ∈ closNeq {R, trivialRel} := by
            let pad : List (RelAtom ({R, trivialRel} ∪ emptyRels)
                (Fin (Fintype.card ncIdx) ⊕ Fin R.arity)) :=
              (List.finRange (Fintype.card ncIdx)).map fun p =>
                ⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl p⟩
            refine ⟨R.arity, ⟨R, Or.inl (Or.inl rfl), scope⟩ :: pad, fun p => ?_, fun u => ?_⟩
            · refine ⟨⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl p⟩,
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩),
                ⟨0, Nat.zero_lt_one⟩, rfl⟩
            · constructor
              · rintro ⟨a, ha, hua⟩
                refine ⟨a, fun c hc => ?_⟩
                simp only [List.mem_cons, pad, List.mem_map, List.mem_finRange, true_and] at hc
                rcases hc with rfl | ⟨p, rfl⟩
                · have hsc : Sum.elim u a ∘ scope = a := by
                    funext i; dsimp only [Function.comp_apply, scope]
                    split_ifs with h
                    · rfl
                    · exact hua ⟨i, h⟩
                  change (Sum.elim u a ∘ scope) ∈ R.rel
                  rwa [hsc]
                · exact Set.mem_univ _
              · rintro ⟨b, hb⟩
                refine ⟨Sum.elim u b ∘ scope, hb _ List.mem_cons_self, fun k => ?_⟩
                simp [scope, k.property]
          exact clos_idem Γ ▸ closNeq_subset_clos _ (closNeq_mono (by
            intro x hx; rcases hx with rfl | rfl
            exacts [hsub_clos _ hR, trivialRel_mem_clos Γ]) hRnc_in_R)
        have hRnc_irr : IsIrredundant Rnc := by
          intro p ⟨q, hqp, hsame⟩
          let i := (eNC.symm p).val
          let j := (eNC.symm q).val
          have hij : i ≠ j := fun h => hqp (eNC.symm.injective (Subtype.ext h)).symm
          have hsame' : ∀ a ∈ R.rel, a i = a j := by
            intro a ha
            have hu := hsame (fun k => a (eNC.symm k).val) ⟨a, ha, fun k => by simp⟩
            simpa [i, j] using hu
          have hnc_i : ¬ isConstCoord i := (eNC.symm p).property
          have hex0 : ∃ a ∈ R.rel, a i = false := by
            cases h0 : hRne.some i
            · exact ⟨hRne.some, hRne.some_mem, h0⟩
            · by_contra hno
              apply hnc_i
              intro a ha
              cases hai : a i
              · exact (hno ⟨a, ha, hai⟩).elim
              · exact h0.symm
          have hex1 : ∃ a ∈ R.rel, a i = true := by
            cases h0 : hRne.some i
            · by_contra hno
              apply hnc_i
              intro a ha
              cases hai : a i
              · exact h0.symm
              · exact (hno ⟨a, ha, hai⟩).elim
            · exact ⟨hRne.some, hRne.some_mem, h0⟩
          exact hno_free_eq i j hij hsame' ⟨hex0, hex1⟩
        have hRnc_mem : Rnc ∈ closNeq (Γ ∪ {trivialRel}) :=
          (lemma_can_define hRnc_clos).2.1 hRnc_irr
        -- Build `R` from `Rnc`, `U_i` (for constant coords), and `trivialRel`.
        -- Every tuple `a ∈ R.rel` satisfies `Rnc` on non-constant coords and `U_i` on constant
        -- coords; conversely, any `a` satisfying `Rnc` gives some `a' ∈ R.rel` agreeing with `a`
        -- on all non-constant coords, and `U_i` forces `a i = hRne.some i = a' i` on all constant
        -- coords, so `a = a' ∈ R.rel`!
        let S : Set BooleanRelation :=
          {Rnc, trivialRel} ∪ {U | ∃ (i : Fin R.arity) (_ : isConstCoord i),
            U = ⟨1, {u | u 0 = hRne.some i}⟩}
        have hS_sub : S ⊆ closNeq (Γ ∪ {trivialRel}) := by
          intro U hU
          rcases hU with (rfl | rfl) | ⟨i, hi, rfl⟩
          · exact hRnc_mem
          · exact subset_closNeq _ (Or.inr rfl)
          · exact closNeq_mono Set.subset_union_left (hconst_mem i hi)
        have hR_in_S : R ∈ closNeq S := by
          let aRnc : RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0) :=
            ⟨Rnc, Or.inl (Or.inl (Or.inl rfl)), fun p => Sum.inl (eNC.symm p).val⟩
          let constAtoms : List (RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
            (List.finRange R.arity).filterMap fun i =>
              if h : isConstCoord i then
                some ⟨⟨1, {u | u 0 = hRne.some i}⟩, Or.inl (Or.inr ⟨i, h, rfl⟩),
                  fun _ => Sum.inl i⟩
              else none
          let padAtoms : List (RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
            (List.finRange R.arity).map fun i =>
              ⟨trivialRel, Or.inl (Or.inl (Or.inr rfl)), fun _ => Sum.inl i⟩
          refine ⟨0, aRnc :: (constAtoms ++ padAtoms), fun i => ?_, fun a => ?_⟩
          · refine ⟨⟨trivialRel, Or.inl (Or.inl (Or.inr rfl)), fun _ => Sum.inl i⟩, ?_,
              ⟨0, Nat.zero_lt_one⟩, rfl⟩
            simp only [List.mem_cons, List.mem_append, padAtoms, List.mem_map, List.mem_finRange,
              true_and]
            exact Or.inr (Or.inr ⟨i, rfl⟩)
          · constructor
            · intro ha
              refine ⟨Fin.elim0, fun c hc => ?_⟩
              simp only [List.mem_cons, List.mem_append, constAtoms, padAtoms, List.mem_filterMap,
                List.mem_finRange, true_and, List.mem_map] at hc
              rcases hc with rfl | ⟨i, hsome⟩ | ⟨i, rfl⟩
              · exact ⟨a, ha, fun k => by simp [aRnc]⟩
              · split_ifs at hsome with hi
                cases hsome
                exact hi a ha
              · exact Set.mem_univ _
            · rintro ⟨b, hb⟩
              have h1 := hb aRnc (List.mem_cons_self)
              obtain ⟨a', ha', ha'eq⟩ := h1
              have heqa : a = a' := by
                funext i
                by_cases hi : isConstCoord i
                · have hc : ⟨⟨1, {u | u 0 = hRne.some i}⟩, Or.inl (Or.inr ⟨i, hi, rfl⟩),
                      fun _ => Sum.inl i⟩ ∈ aRnc :: (constAtoms ++ padAtoms) := by
                    simp only [List.mem_cons, List.mem_append, constAtoms, List.mem_filterMap,
                      List.mem_finRange, true_and]
                    exact Or.inr (Or.inl ⟨i, by simp [hi]⟩)
                  have hci := hb _ hc
                  exact hci.trans (hi a' ha').symm
                · have := ha'eq ⟨i, hi⟩
                  simpa [aRnc] using this
              exact heqa ▸ ha'
        exact closNeq_idem _ ▸ closNeq_mono hS_sub hR_in_S
      · -- `R.rel = ∅`: every empty relation is directly in `closNeq`.
        rw [Set.not_nonempty_iff_eq_empty] at hRne
        exact mem_closNeq_of_empty hRne
    -- Now `Δ ⊆ closNeq (Γ ∪ {trivialRel})`, hence `closNeq Δ ⊆ closNeq (Γ ∪ {trivialRel})`.
    have hΔ_sub : closNeq Δ ⊆ closNeq (Γ ∪ {trivialRel}) := by
      have h := closNeq_mono hΔ_in_Γt
      rwa [closNeq_idem] at h
    -- Conversely, `Γ ⊆ clos Δ = closNeq (Δ ∪ {trivialRel, eqRel})`, and every `R ∈ Γ` has
    -- `|R| ≤ 1`, so `R` is irredundant up to forced-constant coordinates; even simpler,
    -- `Γ ⊆ closNeq (Δ ∪ {trivialRel})` by the exact same argument if `trivialRel ∉ closNeq Δ`,
    -- or directly via `lemma_can_define`!
    by_cases htΔ : trivialRel ∈ closNeq Δ
    · right; left
      refine Set.Subset.antisymm hΔ_sub ?_
      -- Need `Γ ∪ {trivialRel} ⊆ closNeq Δ`. Since `trivialRel ∈ closNeq Δ`, it suffices
      -- to show `Γ ⊆ closNeq (Δ ∪ {trivialRel}) = closNeq Δ`.
      have hΓ_sub : Γ ⊆ closNeq Δ := by
        intro R hR
        have hRc : R ∈ clos Δ := hclos ▸ subset_clos Γ hR
        have hsubR := subsingleton_of_not_trivialRel_mem_closNeq ht (subset_closNeq Γ hR)
        -- Every `R ∈ Γ` has `|R| ≤ 1`. If `R` is empty, `emptyRel + t` puts `R ∈ closNeq Δ`.
        -- If `R` is a singleton `{t₀}`, every unary constant `{t₀ i}` is prime in `clos Δ`,
        -- hence in `closNeq Δ` by Lemma 3.1(1), and `R` is the conjunction of `{t₀ i}`!
        by_cases hRne : R.rel.Nonempty
        · have hconst : ∀ i : Fin R.arity,
              (⟨1, {u | u 0 = hRne.some i}⟩ : BooleanRelation) ∈ closNeq Δ := by
            intro i
            let U : BooleanRelation := ⟨1, {u | u 0 = hRne.some i}⟩
            have hU_clos : U ∈ clos Δ := by
              have hU_in_R : U ∈ closNeq {R} := by
                let scope : Fin R.arity → Fin 1 ⊕ Fin R.arity := fun k =>
                  if k = i then Sum.inl 0 else Sum.inr k
                refine ⟨R.arity, [⟨R, Or.inl rfl, scope⟩],
                  fun p => ⟨_, List.mem_singleton_self _, i, by fin_cases p; simp [scope]⟩,
                  fun u => ?_⟩
                simp only [U, Set.mem_ofPred_eq, List.mem_singleton, forall_eq, RelAtom.eval]
                constructor
                · intro hu
                  refine ⟨hRne.some, ?_⟩
                  have hsc : Sum.elim u hRne.some ∘ scope = hRne.some := by
                    funext k; simp only [Function.comp_apply, scope]
                    split_ifs with hk
                    · rw [hk]; exact hu
                    · rfl
                  change (Sum.elim u hRne.some ∘ scope) ∈ R.rel
                  rw [hsc]; exact hRne.some_mem
                · rintro ⟨b, hb⟩
                  have heqt : Sum.elim u b ∘ scope = hRne.some := by
                    by_contra hdiff
                    exact hsubR ⟨_, _, hb, hRne.some_mem, hdiff⟩
                  have h := congrFun heqt i
                  simpa [scope] using h
              exact clos_idem Δ ▸ closNeq_subset_clos _
                (closNeq_mono (Set.singleton_subset_iff.mpr hRc) hU_in_R)
            have hU_prime : IsPrime U := by
              refine ⟨fun p ⟨q, hqp, _⟩ => hqp (Subsingleton.elim q p), fun p hfic => ?_⟩
              have h0 := (hfic (fun _ => hRne.some i)).mp (by fin_cases p; rfl)
              fin_cases p; simp [flipAt, U] at h0
            exact (lemma_can_define hU_clos).1 hU_prime
          let S : Set BooleanRelation :=
            {U | ∃ i : Fin R.arity, U = ⟨1, {u | u 0 = hRne.some i}⟩} ∪ {trivialRel}
          have hS_sub : S ⊆ closNeq Δ := by
            intro U hU
            rcases hU with ⟨i, rfl⟩ | rfl
            · exact hconst i
            · exact htΔ
          have hR_in_S : R ∈ closNeq S := by
            let cs : List (RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
              (List.finRange R.arity).map fun i =>
                ⟨⟨1, {u | u 0 = hRne.some i}⟩, Or.inl (Or.inl ⟨i, rfl⟩), fun _ => Sum.inl i⟩
            refine ⟨0, cs, fun i => ?_, fun a => ?_⟩
            · refine ⟨⟨⟨1, {u | u 0 = hRne.some i}⟩, Or.inl (Or.inl ⟨i, rfl⟩),
                fun _ => Sum.inl i⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
                ⟨0, Nat.zero_lt_one⟩, rfl⟩
            · simp only [cs, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
                forall_apply_eq_imp_iff, RelAtom.eval]
              constructor
              · intro ha
                refine ⟨Fin.elim0, fun i => ?_⟩
                by_contra hdiff
                exact hsubR ⟨a, hRne.some, ha, hRne.some_mem, fun heq' => hdiff (congrFun heq' i)⟩
              · rintro ⟨_, hb⟩
                have heqa : a = hRne.some := funext hb
                exact heqa ▸ hRne.some_mem
          exact closNeq_idem Δ ▸ closNeq_mono hS_sub hR_in_S
        · rw [Set.not_nonempty_iff_eq_empty] at hRne
          exact mem_closNeq_of_empty hRne
      exact closNeq_idem Δ ▸ closNeq_mono
        (Set.union_subset hΓ_sub (Set.singleton_subset_iff.mpr htΔ))
    · left
      -- Both `trivialRel ∉ closNeq Γ` and `trivialRel ∉ closNeq Δ`. Every relation in `Γ` and `Δ`
      -- has `|R| ≤ 1`: empty relations lie in `emptyRels ⊆ closNeq _`, and nonempty singletons
      -- factor into prime unary constant relations belonging to `clos Γ = clos Δ`, hence to both
      -- `closNeq Γ` and `closNeq Δ` by Lemma 3.1(1).
      have hsub_of_no_triv : ∀ (A B : Set BooleanRelation),
          trivialRel ∉ closNeq A → clos A = clos B → A ⊆ closNeq B := by
        intro A B hntA hAB R hR
        have hRc : R ∈ clos B := hAB ▸ subset_clos A hR
        have hsubR := subsingleton_of_not_trivialRel_mem_closNeq hntA (subset_closNeq A hR)
        by_cases hRne : R.rel.Nonempty
        · have hconst : ∀ i : Fin R.arity,
              (⟨1, {u | u 0 = hRne.some i}⟩ : BooleanRelation) ∈ closNeq B := by
            intro i
            let U : BooleanRelation := ⟨1, {u | u 0 = hRne.some i}⟩
            have hU_clos : U ∈ clos B := by
              have hU_in_R : U ∈ closNeq {R} := by
                let scope : Fin R.arity → Fin 1 ⊕ Fin R.arity := fun k =>
                  if k = i then Sum.inl 0 else Sum.inr k
                refine ⟨R.arity, [⟨R, Or.inl rfl, scope⟩],
                  fun p => ⟨_, List.mem_singleton_self _, i, by fin_cases p; simp [scope]⟩,
                  fun u => ?_⟩
                simp only [U, Set.mem_ofPred_eq, List.mem_singleton, forall_eq, RelAtom.eval]
                constructor
                · intro hu
                  refine ⟨hRne.some, ?_⟩
                  have hsc : Sum.elim u hRne.some ∘ scope = hRne.some := by
                    funext k; simp only [Function.comp_apply, scope]
                    split_ifs with hk
                    · rw [hk]; exact hu
                    · rfl
                  change (Sum.elim u hRne.some ∘ scope) ∈ R.rel
                  rw [hsc]; exact hRne.some_mem
                · rintro ⟨b, hb⟩
                  have heqt : Sum.elim u b ∘ scope = hRne.some := by
                    by_contra hdiff
                    exact hsubR ⟨_, _, hb, hRne.some_mem, hdiff⟩
                  have h := congrFun heqt i
                  simpa [scope] using h
              exact clos_idem B ▸ closNeq_subset_clos _
                (closNeq_mono (Set.singleton_subset_iff.mpr hRc) hU_in_R)
            have hU_prime : IsPrime U := by
              refine ⟨fun p ⟨q, hqp, _⟩ => hqp (Subsingleton.elim q p), fun p hfic => ?_⟩
              have h0 := (hfic (fun _ => hRne.some i)).mp (by fin_cases p; rfl)
              fin_cases p; simp [flipAt, U] at h0
            exact (lemma_can_define hU_clos).1 hU_prime
          let S : Set BooleanRelation :=
            {U | ∃ i : Fin R.arity, U = ⟨1, {u | u 0 = hRne.some i}⟩}
          have hS_sub : S ⊆ closNeq B := fun U ⟨i, hi⟩ => hi ▸ hconst i
          have hR_in_S : R ∈ closNeq S := by
            let cs : List (RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
              (List.finRange R.arity).map fun i =>
                ⟨⟨1, {u | u 0 = hRne.some i}⟩, Or.inl ⟨i, rfl⟩, fun _ => Sum.inl i⟩
            refine ⟨0, cs, fun i => ?_, fun a => ?_⟩
            · refine ⟨⟨⟨1, {u | u 0 = hRne.some i}⟩, Or.inl ⟨i, rfl⟩,
                fun _ => Sum.inl i⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
                ⟨0, Nat.zero_lt_one⟩, rfl⟩
            · simp only [cs, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
                forall_apply_eq_imp_iff, RelAtom.eval]
              constructor
              · intro ha
                refine ⟨Fin.elim0, fun i => ?_⟩
                by_contra hdiff
                exact hsubR ⟨a, hRne.some, ha, hRne.some_mem, fun heq' => hdiff (congrFun heq' i)⟩
              · rintro ⟨_, hb⟩
                have heqa : a = hRne.some := funext hb
                exact heqa ▸ hRne.some_mem
          exact closNeq_idem B ▸ closNeq_mono hS_sub hR_in_S
        · rw [Set.not_nonempty_iff_eq_empty] at hRne
          exact mem_closNeq_of_empty hRne
      exact Set.Subset.antisymm
        (closNeq_idem Γ ▸ closNeq_mono (hsub_of_no_triv Δ Γ htΔ hclos.symm))
        (closNeq_idem Δ ▸ closNeq_mono (hsub_of_no_triv Γ Δ ht hclos))

/-- **Lemma 3.2** of `arXiv:2607.21183`.
Let `Γ` be a set of Boolean relations.
1. If `R_= ∈ ⟨Γ⟩_≠` then `t ∈ ⟨Γ⟩_≠`.
2. If `R_= ∈ ⟨Γ⟩_≠` then `⟨Γ⟩_≠ = ⟨Γ⟩`.
3. If `Γ` contains a relation with at least two tuples (`|R| ≥ 2`), then
   `⟨Γ⟩_≠ = ⟨Γ ∪ {t}⟩_≠`. (See `lemma_weak_def_part3_empty_counterexample` for why the empty
   relation `|R| = 0` is excluded.)
4. If `t ∉ ⟨Γ⟩_≠`, then `⟨Γ⟩_≠ ⊂ ⟨Γ ∪ {t}⟩_≠ ⊂ ⟨Γ ∪ {R_=}⟩_≠ = ⟨Γ⟩`, and for any `Δ` with
   `⟨Γ⟩ = ⟨Δ⟩`, `⟨Δ⟩_≠ ∈ {⟨Γ⟩_≠, ⟨Γ ∪ {t}⟩_≠, ⟨Γ ∪ {R_=}⟩_≠}`. -/
theorem lemma_weak_def (Γ : Set BooleanRelation) :
    (eqRel ∈ closNeq Γ → trivialRel ∈ closNeq Γ) ∧
    (eqRel ∈ closNeq Γ → closNeq Γ = clos Γ) ∧
    ((∃ R ∈ Γ, HasAtLeastTwoTuples R) → closNeq Γ = closNeq (Γ ∪ {trivialRel})) ∧
    (trivialRel ∉ closNeq Γ →
      closNeq Γ ⊂ closNeq (Γ ∪ {trivialRel}) ∧
      closNeq (Γ ∪ {trivialRel}) ⊂ closNeq (Γ ∪ {eqRel}) ∧
      closNeq (Γ ∪ {eqRel}) = clos Γ ∧
      ∀ Δ, clos Γ = clos Δ →
        closNeq Δ = closNeq Γ ∨
        closNeq Δ = closNeq (Γ ∪ {trivialRel}) ∨
        closNeq Δ = closNeq (Γ ∪ {eqRel})) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have htriv : trivialRel ∈ closNeq {eqRel} := by
      refine ⟨0, [⟨eqRel, Or.inl rfl, fun _ => Sum.inl ⟨0, Nat.zero_lt_one⟩⟩],
        fun i => ⟨_, List.mem_singleton_self _, ⟨0, Nat.zero_lt_two⟩, by fin_cases i; rfl⟩,
        fun a => ?_⟩
      simp only [List.mem_singleton, forall_eq, RelAtom.eval]
      exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => Set.mem_univ _⟩
    exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr heq) htriv
  · intro heq
    have htriv : trivialRel ∈ closNeq Γ := by
      have h1 : trivialRel ∈ closNeq {eqRel} := by
        refine ⟨0, [⟨eqRel, Or.inl rfl, fun _ => Sum.inl ⟨0, Nat.zero_lt_one⟩⟩],
          fun i => ⟨_, List.mem_singleton_self _, ⟨0, Nat.zero_lt_two⟩, by fin_cases i; rfl⟩,
          fun a => ?_⟩
        simp only [List.mem_singleton, forall_eq, RelAtom.eval]
        exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => Set.mem_univ _⟩
      exact closNeq_idem Γ ▸ closNeq_mono (Set.singleton_subset_iff.mpr heq) h1
    refine Set.Subset.antisymm (closNeq_subset_clos Γ) ?_
    exact (closNeq_union_subset (by
      intro x hx; rcases hx with rfl | rfl; exacts [htriv, heq])).subset
  · rintro ⟨R, hR, h2⟩
    have htriv : trivialRel ∈ closNeq Γ := by
      by_contra hnt
      exact subsingleton_of_not_trivialRel_mem_closNeq hnt (subset_closNeq Γ hR) h2
    exact (closNeq_union_subset (Set.singleton_subset_iff.mpr htriv)).symm
  · intro hnt
    have h1 : closNeq Γ ⊂ closNeq (Γ ∪ {trivialRel}) := by
      refine ⟨closNeq_mono Set.subset_union_left, fun h => hnt (h (subset_closNeq _ (Or.inr rfl)))⟩
    have h2 : closNeq (Γ ∪ {trivialRel}) ⊂ closNeq (Γ ∪ {eqRel}) := by
      refine ⟨?_, fun h => not_eqRel_mem_closNeq_union_trivial hnt
        (h (subset_closNeq _ (Or.inr rfl)))⟩
      have htriv : trivialRel ∈ closNeq (Γ ∪ {eqRel}) := by
        refine closNeq_idem _ ▸ closNeq_mono
          (Set.singleton_subset_iff.mpr (subset_closNeq _ (Or.inr rfl))) ?_
        refine ⟨0, [⟨eqRel, Or.inl rfl, fun _ => Sum.inl ⟨0, Nat.zero_lt_one⟩⟩],
          fun i => ⟨_, List.mem_singleton_self _, ⟨0, Nat.zero_lt_two⟩, by fin_cases i; rfl⟩,
          fun a => ?_⟩
        simp only [List.mem_singleton, forall_eq, RelAtom.eval]
        exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => Set.mem_univ _⟩
      have hsub := closNeq_mono (Set.union_subset
        (fun x hx => subset_closNeq (Γ ∪ {eqRel}) (Or.inl hx))
        (Set.singleton_subset_iff.mpr htriv))
      rwa [closNeq_idem] at hsub
    have h3 : closNeq (Γ ∪ {eqRel}) = clos Γ := by
      refine Set.Subset.antisymm
        (closNeq_mono (Set.union_subset Set.subset_union_left
          (Set.singleton_subset_iff.mpr (Or.inr (Or.inr rfl))))) ?_
      have htriv : trivialRel ∈ closNeq (Γ ∪ {eqRel}) := by
        refine closNeq_idem _ ▸ closNeq_mono
          (Set.singleton_subset_iff.mpr (subset_closNeq _ (Or.inr rfl))) ?_
        refine ⟨0, [⟨eqRel, Or.inl rfl, fun _ => Sum.inl ⟨0, Nat.zero_lt_one⟩⟩],
          fun i => ⟨_, List.mem_singleton_self _, ⟨0, Nat.zero_lt_two⟩, by fin_cases i; rfl⟩,
          fun a => ?_⟩
        simp only [List.mem_singleton, forall_eq, RelAtom.eval]
        exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => Set.mem_univ _⟩
      calc clos Γ = closNeq (Γ ∪ {trivialRel, eqRel}) := rfl
        _ ⊆ closNeq (closNeq (Γ ∪ {eqRel})) := closNeq_mono (by
            intro x hx; rcases hx with hx | rfl | rfl
            · exact subset_closNeq _ (Or.inl hx)
            · exact htriv
            · exact subset_closNeq _ (Or.inr rfl))
        _ = closNeq (Γ ∪ {eqRel}) := closNeq_idem _
    exact ⟨h1, h2, h3, fun Δ hclos => closNeq_mem_triple_of_not_trivialRel hnt hclos⟩

/-- Counterexample showing why "non-constant" in Lemma 3.2(3) must mean `|R| ≥ 2` rather than
the paper's literal `|R| ≠ 1` (Section 3, line 1043): the unary empty relation `∅₁` satisfies
`¬ IsConstant emptyUnaryRel` (since `|∅₁| = 0 ≠ 1`), yet `t ∉ ⟨{∅₁}⟩_≠`, so
`⟨{∅₁}⟩_≠ ≠ ⟨{∅₁, t}⟩_≠`. -/
theorem lemma_weak_def_part3_empty_counterexample :
    ¬ IsConstant emptyUnaryRel ∧
    closNeq {emptyUnaryRel} ≠ closNeq ({emptyUnaryRel} ∪ {trivialRel}) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, _⟩
    exact ht
  · intro heq
    have hmem : trivialRel ∈ closNeq {emptyUnaryRel} :=
      heq ▸ subset_closNeq _ (Or.inr rfl)
    obtain ⟨m, atoms, hcov, hev⟩ := hmem
    obtain ⟨b, hb⟩ := (hev (fun _ => false)).mp (Set.mem_univ _)
    obtain ⟨c, hc, _⟩ := hcov ⟨0, Nat.zero_lt_one⟩
    have hc_empty : Sum.elim (fun _ => false) b ∘ c.scope ∈ c.rel.rel := hb c hc
    rcases c.mem with h1 | h2
    · cases c with
      | mk rel mem scope =>
        dsimp only at h1
        have h1' := Set.mem_singleton_iff.mp h1
        subst h1'
        exact hc_empty
    · rw [show c.rel.rel = ∅ from h2] at hc_empty; exact hc_empty

end Papers.arxiv_2607_21183
