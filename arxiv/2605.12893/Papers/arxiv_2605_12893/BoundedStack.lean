module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Glover, Jan Hoffmann, "LFPL:
   Revisited and Mechanized", arXiv:2605.12893, https://arxiv.org/abs/2605.12893. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12893.Examples
import Mathlib.Tactic

/-!
# LFPL Bounded Stack Interface, Additive Stack, and Constant Stack (Section 3.1 & Section 3.2)

This module formalizes Subsection 3.1 (`sec:completeness-bounded-stack-definition`) and the base
and additive stack constructions of Subsection 3.2 (`sec:completeness-bounded-stack-implementation`)
of Glover and Hoffmann, *"LFPL: Revisited and Mechanized"* (`arXiv:2605.12893`), under standard
Lean axioms:

* Tuple type `(L(1))^k` (`unitListPow`) and canonical diamond tuple `m_{n,k}` (`mVal`).
* Definition 3.1 (`BoundedStackImpl`): `k`-stack interface (`S`, `empty`, `push`, `pop`).
* Definition 3.2 (`BoundedStackImpl.IsCorrect`): bounded stack
  correctness with respect to capacity bound `B : ℕ → ℕ`.
* Lemma 3.7 (`stack_additive`): additive `k`-stack with
  `B(n) = B₁(n) + B₂(n)`.
* Lemma 3.3 (`stack_constant`): constant `0`-stack with `B(n) = c`.
-/

public section

namespace Papers.arxiv_2605_12893

namespace LFPL

/-! ## Section 3.1: Bounded Stack Interface and Correctness -/

/-- The `k`-tuple type `(L(1))^k = L(1) ⊗ ⋯ ⊗ L(1)` (`sections/completeness.tex:64`), with base
case `unitListPow 0 = 1`. -/
@[reducible, expose] def unitListPow : ℕ → Ty
  | 0 => .unit
  | k + 1 => .tensor (.list .unit) (unitListPow k)

/-- The canonical diamond-supply tuple `m_{n,k} ∈ ⟦(L(1))^k⟧` consisting of `k` copies of
`List.replicate n ()` (`sections/completeness.tex:74`). -/
@[expose] def mVal (n : ℕ) : ∀ k : ℕ, tpSem (unitListPow k)
  | 0 => ()
  | k + 1 => (List.replicate n (), mVal n k)

@[simp]
theorem mVal_zero (n : ℕ) : mVal n 0 = () := rfl

@[simp]
theorem mVal_succ (n k : ℕ) : mVal n (k + 1) = (List.replicate n (), mVal n k) := rfl

/-- Type of `push` for a `k`-stack of element type `A` with representation `S`:
`(L(1))^k ⊸ (A ⊗ S) ⊸ (L(1))^k ⊗ (S ⊗ (A + 1))` (`sections/completeness.tex:59`). -/
abbrev pushSig (k : ℕ) (A S : Ty) : Ty :=
  .arrow (unitListPow k) (.arrow (.tensor A S)
    (.tensor (unitListPow k) (.tensor S (.sum A .unit))))

/-- Type of `pop` for a `k`-stack of element type `A` with representation `S`:
`(L(1))^k ⊸ S ⊸ (L(1))^k ⊗ (S ⊗ (1 + A))` (`sections/completeness.tex:60`). -/
abbrev popSig (k : ℕ) (A S : Ty) : Ty :=
  .arrow (unitListPow k) (.arrow S
    (.tensor (unitListPow k) (.tensor S (.sum .unit A))))

/-- Definition 3.1 (`sections/completeness.tex:55-62`):
A `k`-stack implementation for element type `A` consists of a carrier type `S` together with
closed `LFPL` terms `empty`, `push`, and `pop` of the prescribed affine types. -/
structure BoundedStackImpl (k : ℕ) (A : Ty) where
  /-- Underlying `LFPL` representation type `S`. -/
  S : Ty
  /-- Closed empty-stack term `empty : S`. -/
  empty : Term
  /-- Closed push operation `push`. -/
  push : Term
  /-- Closed pop operation `pop`. -/
  pop : Term
  /-- Typing witness `· ⊢ empty : S`. -/
  hEmpty : HasType [] empty S
  /-- Typing witness `· ⊢ push : pushSig k A S`. -/
  hPush : HasType [] push (pushSig k A S)
  /-- Typing witness `· ⊢ pop : popSig k A S`. -/
  hPop : HasType [] pop (popSig k A S)

/-- Smart constructor building a `BoundedStackImpl` from `TypedTerm` combinators. -/
@[reducible, expose] def BoundedStackImpl.ofTyped {k : ℕ} {A S : Ty}
    (emptyT : TypedTerm [] S)
    (pushT : TypedTerm [] (pushSig k A S))
    (popT : TypedTerm [] (popSig k A S)) : BoundedStackImpl k A where
  S := S
  empty := emptyT.term
  push := pushT.term
  pop := popT.term
  hEmpty := emptyT.hasType
  hPush := pushT.hasType
  hPop := popT.hasType

/-- `TypedTerm` view of `impl.empty`. -/
noncomputable def BoundedStackImpl.emptyTyped {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    TypedTerm [] impl.S :=
  ⟨impl.empty, Classical.choice impl.hEmpty⟩

/-- `TypedTerm` view of `impl.push`. -/
noncomputable def BoundedStackImpl.pushTyped {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    TypedTerm [] (pushSig k A impl.S) :=
  ⟨impl.push, Classical.choice impl.hPush⟩

/-- `TypedTerm` view of `impl.pop`. -/
noncomputable def BoundedStackImpl.popTyped {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    TypedTerm [] (popSig k A impl.S) :=
  ⟨impl.pop, Classical.choice impl.hPop⟩

/-- Denotation `⟦empty⟧(·) ∈ ⟦S⟧`. -/
noncomputable def BoundedStackImpl.emptySem {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    tpSem impl.S :=
  termSem impl.hEmpty ()

/-- Denotation `⟦push⟧(·)`. -/
noncomputable def BoundedStackImpl.pushSem {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    tpSem (unitListPow k) → tpSem A × tpSem impl.S →
      tpSem (unitListPow k) × (tpSem impl.S × (tpSem A ⊕ Unit)) :=
  termSem impl.hPush ()

/-- Denotation `⟦pop⟧(·)`. -/
noncomputable def BoundedStackImpl.popSem {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    tpSem (unitListPow k) → tpSem impl.S →
      tpSem (unitListPow k) × (tpSem impl.S × (Unit ⊕ tpSem A)) :=
  termSem impl.hPop ()

@[simp]
theorem BoundedStackImpl.emptyTyped_sem {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    impl.emptyTyped.sem () = impl.emptySem := by
  rw [← TypedTerm.termSem_eq]
  rfl

@[simp]
theorem BoundedStackImpl.pushTyped_sem {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    impl.pushTyped.sem () = impl.pushSem := by
  rw [← TypedTerm.termSem_eq]
  rfl

@[simp]
theorem BoundedStackImpl.popTyped_sem {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A) :
    impl.popTyped.sem () = impl.popSem := by
  rw [← TypedTerm.termSem_eq]
  rfl

@[simp]
theorem BoundedStackImpl.ofTyped_emptySem {k : ℕ} {A S : Ty}
    (emptyT : TypedTerm [] S) (pushT : TypedTerm [] (pushSig k A S))
    (popT : TypedTerm [] (popSig k A S)) :
    (BoundedStackImpl.ofTyped emptyT pushT popT).emptySem = emptyT.sem () :=
  TypedTerm.termSem_eq emptyT ()

@[simp]
theorem BoundedStackImpl.ofTyped_pushSem {k : ℕ} {A S : Ty}
    (emptyT : TypedTerm [] S) (pushT : TypedTerm [] (pushSig k A S))
    (popT : TypedTerm [] (popSig k A S)) :
    (BoundedStackImpl.ofTyped emptyT pushT popT).pushSem = pushT.sem () :=
  TypedTerm.termSem_eq pushT ()

@[simp]
theorem BoundedStackImpl.ofTyped_popSem {k : ℕ} {A S : Ty}
    (emptyT : TypedTerm [] S) (pushT : TypedTerm [] (pushSig k A S))
    (popT : TypedTerm [] (popSig k A S)) :
    (BoundedStackImpl.ofTyped emptyT pushT popT).popSem = popT.sem () :=
  TypedTerm.termSem_eq popT ()

/-- Per-parameter correctness specification at a fixed runtime parameter `n ∈ ℕ` with explicit
validity predicate `Vn` and item list function `In` (`sections/completeness.tex:78-93`). -/
structure BoundedStackImpl.SpecAt {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A)
    (Bn : ℕ) (n : ℕ) (Vn : tpSem impl.S → Prop) (In : tpSem impl.S → List (tpSem A)) : Prop where
  /-- `empty` is valid and represents `[]`. -/
  empty_valid : Vn impl.emptySem
  /-- `empty` contains no items. -/
  empty_items : In impl.emptySem = []
  /-- Pushing onto a full valid stack (`|In s| = Bn`) leaves `s` unmodified and returns `inl x`. -/
  push_full : ∀ (x : tpSem A) (s : tpSem impl.S),
    Vn s → (In s).length = Bn →
      impl.pushSem (mVal n k) (x, s) = (mVal n k, (s, Sum.inl x))
  /-- Pushing onto a non-full valid stack (`|In s| < Bn`) succeeds and prepends `x`. -/
  push_lt : ∀ (x : tpSem A) (s : tpSem impl.S),
    Vn s → (In s).length < Bn →
      ∃ s', impl.pushSem (mVal n k) (x, s) = (mVal n k, (s', Sum.inr ())) ∧
        Vn s' ∧ In s' = x :: In s
  /-- Popping an empty valid stack leaves `s` unmodified and returns `inl ()`. -/
  pop_nil : ∀ (s : tpSem impl.S),
    Vn s → In s = [] →
      impl.popSem (mVal n k) s = (mVal n k, (s, Sum.inl ()))
  /-- Popping a nonempty valid stack `x :: ℓ` returns `x` and a valid stack representing `ℓ`. -/
  pop_cons : ∀ (s : tpSem impl.S) (x : tpSem A) (ℓ : List (tpSem A)),
    Vn s → In s = x :: ℓ →
      ∃ s', impl.popSem (mVal n k) s = (mVal n k, (s', Sum.inr x)) ∧
        Vn s' ∧ In s' = ℓ

/-- Correctness of `impl` bounded by `B : ℕ → ℕ` witnessed by explicit families `V` and `I`. -/
def BoundedStackImpl.IsCorrectWith {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A)
    (B : ℕ → ℕ) (V : ℕ → tpSem impl.S → Prop)
    (I : ℕ → tpSem impl.S → List (tpSem A)) : Prop :=
  ∀ n : ℕ, impl.SpecAt (B n) n (V n) (I n)

/-- Definition 3.2 (`sections/completeness.tex:76-94`):
A `k`-stack implementation `impl` is correct and bounded by `B : ℕ → ℕ` if for every `n ∈ ℕ`
there exist `V_n ⊆ ⟦S⟧` and `I_n : ⟦S⟧ → ⟦A⟧*` satisfying `SpecAt`. -/
@[expose] def BoundedStackImpl.IsCorrect {k : ℕ} {A : Ty} (impl : BoundedStackImpl k A)
    (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ (Vn : tpSem impl.S → Prop) (In : tpSem impl.S → List (tpSem A)),
    impl.SpecAt (B n) n Vn In

/-- Equivalence between `IsCorrect` and `∃ V I, IsCorrectWith`. -/
theorem BoundedStackImpl.isCorrect_iff_exists {k : ℕ} {A : Ty}
    (impl : BoundedStackImpl k A) (B : ℕ → ℕ) :
    impl.IsCorrect B ↔ ∃ V I, impl.IsCorrectWith B V I := by
  constructor
  · intro h
    choose V I hVI using h
    exact ⟨V, I, hVI⟩
  · rintro ⟨V, I, hVI⟩ n
    exact ⟨V n, I n, hVI n⟩

/-- Any `SpecAt` can be refined without changing `In` so that every valid state also satisfies
`(In s).length ≤ Bn`. -/
theorem BoundedStackImpl.SpecAt.refineBounded {k : ℕ} {A : Ty} {impl : BoundedStackImpl k A}
    {Bn n : ℕ} {Vn : tpSem impl.S → Prop} {In : tpSem impl.S → List (tpSem A)}
    (h : impl.SpecAt Bn n Vn In) :
    impl.SpecAt Bn n (fun s => Vn s ∧ (In s).length ≤ Bn) In where
  empty_valid := ⟨h.empty_valid, by simp [h.empty_items]⟩
  empty_items := h.empty_items
  push_full x s hs hlen := h.push_full x s hs.1 hlen
  push_lt x s hs hlt := by
    obtain ⟨s', heq, hv', hi'⟩ := h.push_lt x s hs.1 hlt
    exact ⟨s', heq, ⟨hv', by simp [hi']; omega⟩, hi'⟩
  pop_nil s hs hnil := h.pop_nil s hs.1 hnil
  pop_cons s x ℓ hs hcons := by
    obtain ⟨s', heq, hv', hi'⟩ := h.pop_cons s x ℓ hs.1 hcons
    have hle : ℓ.length ≤ Bn := by
      have h1 := hs.2
      rw [hcons, List.length_cons] at h1
      omega
    exact ⟨s', heq, ⟨hv', by simpa [hi'] using hle⟩, hi'⟩

/-! ## Section 3.2: Additive and Constant Bounded Stacks -/

/-- Lemma 3.7 (`sections/completeness.tex:172-175`):
Additive combination of two `k`-stacks on `S₁ ⊗ S₂` with bound `B₁(n) + B₂(n)`. -/
noncomputable def additiveStackImpl {k : ℕ} {A : Ty}
    (impl₁ impl₂ : BoundedStackImpl k A) : BoundedStackImpl k A :=
  let S₁ := impl₁.S
  let S₂ := impl₂.S
  let S := Ty.tensor S₁ S₂
  let M := unitListPow k
  let emptyT : TypedTerm [] S :=
    TypedTerm.pair .nil impl₁.emptyTyped impl₂.emptyTyped
  let pushT : TypedTerm [] (pushSig k A S) :=
    TypedTerm.lam M <|
      TypedTerm.lam (.tensor A S) <|
        TypedTerm.letp (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 (.tensor A S) [])
          (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
            (TypedTerm.var0 S [])
            (have hspCall₂ : SplitBy [true, false, false, false]
                ([S₁, S₂, A, M] : Ctx) [S₂, A, M] [S₁] :=
              .keepRight (.keepLeft (.keepLeft (.keepLeft .nil)))
            TypedTerm.letp hspCall₂
              (TypedTerm.app (.keepRight (.keepRight (.keepLeft .nil)))
                (TypedTerm.appClosed impl₂.pushTyped (TypedTerm.var0 M []))
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 A [])
                  (TypedTerm.var0 S₂ [])))
              (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                (TypedTerm.var0 (.tensor S₂ (.sum A .unit)) [])
                (TypedTerm.case (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
                  (TypedTerm.var0 (.sum A .unit) [])
                  (have hspCall₁ : SplitBy [false, true, false, false]
                      ([A, S₂, M, S₁] : Ctx) [A, M, S₁] [S₂] :=
                    .keepLeft (.keepRight (.keepLeft (.keepLeft .nil)))
                  TypedTerm.letp hspCall₁
                    (TypedTerm.app (.keepRight (.keepLeft (.keepRight .nil)))
                      (TypedTerm.appClosed impl₁.pushTyped (TypedTerm.var0 M []))
                      (TypedTerm.pair (.keepLeft (.keepRight .nil))
                        (TypedTerm.var0 A [])
                        (TypedTerm.var0 S₁ [])))
                    (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                      (TypedTerm.var0 (.tensor S₁ (.sum A .unit)) [])
                      (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))
                        (TypedTerm.var0 M [])
                        (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft .nil)))
                          (TypedTerm.pair (.keepLeft (.keepRight .nil))
                            (TypedTerm.var0 S₁ [])
                            (TypedTerm.var0 S₂ []))
                          (TypedTerm.var0 (.sum A .unit) [])))))
                  (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))
                    (TypedTerm.var0 M [])
                    (TypedTerm.pair (.keepRight (.keepLeft (.keepLeft .nil)))
                      (TypedTerm.pair (.keepRight (.keepLeft .nil))
                        (TypedTerm.var0 S₁ [])
                        (TypedTerm.var0 S₂ []))
                      (TypedTerm.inj2 A (TypedTerm.var0 .unit []))))))))
  let popT : TypedTerm [] (popSig k A S) :=
    TypedTerm.lam M <|
      TypedTerm.lam S <|
        TypedTerm.letp (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 S [])
          (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft .nil)))
            (TypedTerm.app (.keepRight (.keepLeft .nil))
              (TypedTerm.appClosed impl₁.popTyped (TypedTerm.var0 M []))
              (TypedTerm.var0 S₁ []))
            (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
              (TypedTerm.var0 (.tensor S₁ (.sum .unit A)) [])
              (TypedTerm.case (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
                (TypedTerm.var0 (.sum .unit A) [])
                (TypedTerm.dropHead .unit <|
                  TypedTerm.letp (.keepRight (.keepLeft (.keepLeft .nil)))
                    (TypedTerm.app (.keepLeft (.keepRight .nil))
                      (TypedTerm.appClosed impl₂.popTyped (TypedTerm.var0 M []))
                      (TypedTerm.var0 S₂ []))
                    (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                      (TypedTerm.var0 (.tensor S₂ (.sum .unit A)) [])
                      (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))
                        (TypedTerm.var0 M [])
                        (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft .nil)))
                          (TypedTerm.pair (.keepRight (.keepLeft .nil))
                            (TypedTerm.var0 S₁ [])
                            (TypedTerm.var0 S₂ []))
                          (TypedTerm.var0 (.sum .unit A) [])))))
                (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (.keepRight (.keepLeft (.keepLeft .nil)))
                    (TypedTerm.pair (.keepLeft (.keepRight .nil))
                      (TypedTerm.var0 S₁ [])
                      (TypedTerm.var0 S₂ []))
                    (TypedTerm.inj2 .unit (TypedTerm.var0 A [])))))))
  BoundedStackImpl.ofTyped emptyT pushT popT

/-- Lemma 3.7 (`sections/completeness.tex:172-175`):
Correctness of the additive `k`-stack bounded by `fun n => B₁ n + B₂ n`. -/
theorem stack_additive {k : ℕ} {A : Ty} {impl₁ impl₂ : BoundedStackImpl k A}
    {B₁ B₂ : ℕ → ℕ} (h₁ : impl₁.IsCorrect B₁) (h₂ : impl₂.IsCorrect B₂) :
    ∃ impl : BoundedStackImpl k A, impl.IsCorrect (fun n => B₁ n + B₂ n) := by
  refine ⟨additiveStackImpl impl₁ impl₂, ?_⟩
  unfold BoundedStackImpl.IsCorrect additiveStackImpl
  dsimp only
  intro n
  obtain ⟨V₁₀, I₁, hSpec₁₀⟩ := h₁ n
  obtain ⟨V₂₀, I₂, hSpec₂₀⟩ := h₂ n
  have hS₁ := hSpec₁₀.refineBounded
  have hS₂ := hSpec₂₀.refineBounded
  let V₁ := fun s => V₁₀ s ∧ (I₁ s).length ≤ B₁ n
  let V₂ := fun s => V₂₀ s ∧ (I₂ s).length ≤ B₂ n
  let V : tpSem impl₁.S × tpSem impl₂.S → Prop :=
    fun p => V₁ p.1 ∧ V₂ p.2 ∧ (I₁ p.1 = [] ∨ (I₂ p.2).length = B₂ n)
  let I : tpSem impl₁.S × tpSem impl₂.S → List (tpSem A) :=
    fun p => I₁ p.1 ++ I₂ p.2
  refine ⟨V, I, ?_⟩
  refine
    { empty_valid := ?_
      empty_items := ?_
      push_full := ?_
      push_lt := ?_
      pop_nil := ?_
      pop_cons := ?_ }
  · simp only [BoundedStackImpl.ofTyped_emptySem, TypedTerm.sem_pair, ctxSemSplit_empty,
      BoundedStackImpl.emptyTyped_sem]
    exact ⟨hS₁.empty_valid, hS₂.empty_valid, Or.inl hS₁.empty_items⟩
  · simp [I, hS₁.empty_items, hS₂.empty_items]
  · intro x ⟨s₁, s₂⟩ ⟨hv₁, hv₂, _⟩ hfull
    dsimp only [V₁, V₂] at hv₁ hv₂
    simp only [I, List.length_append] at hfull
    have hl₁ : (I₁ s₁).length = B₁ n := by
      have := hv₁.2; have := hv₂.2; omega
    have hl₂ : (I₂ s₂).length = B₂ n := by
      have := hv₁.2; have := hv₂.2; omega
    simp [hS₂.push_full x s₂ hv₂ hl₂, hS₁.push_full x s₁ hv₁ hl₁]
  · intro x ⟨s₁, s₂⟩ ⟨hv₁, hv₂, hinv⟩ hlt
    dsimp only [V₁, V₂] at hv₁ hv₂ hinv
    simp only [I, List.length_append] at hlt
    by_cases hl₂ : (I₂ s₂).length < B₂ n
    · have hs₁Empty : I₁ s₁ = [] := by
        rcases hinv with hE | hF
        · exact hE
        · omega
      obtain ⟨s₂', heq₂, hv₂', hi₂'⟩ := hS₂.push_lt x s₂ hv₂ hl₂
      refine ⟨(s₁, s₂'), ?_, ⟨hv₁, hv₂', Or.inl hs₁Empty⟩, ?_⟩
      · simp [heq₂]
      · simp [I, hs₁Empty, hi₂']
    · have hl₂Eq : (I₂ s₂).length = B₂ n := by
        have := hv₂.2; omega
      have hl₁ : (I₁ s₁).length < B₁ n := by omega
      obtain ⟨s₁', heq₁, hv₁', hi₁'⟩ := hS₁.push_lt x s₁ hv₁ hl₁
      refine ⟨(s₁', s₂), ?_, ⟨hv₁', hv₂, Or.inr hl₂Eq⟩, ?_⟩
      · simp [hS₂.push_full x s₂ hv₂ hl₂Eq, heq₁]
      · simp [I, hi₁']
  · intro ⟨s₁, s₂⟩ ⟨hv₁, hv₂, _⟩ hnil
    dsimp only [V₁, V₂] at hv₁ hv₂
    simp only [I, List.append_eq_nil_iff] at hnil
    simp [hS₁.pop_nil s₁ hv₁ hnil.1, hS₂.pop_nil s₂ hv₂ hnil.2]
  · intro ⟨s₁, s₂⟩ x ℓ ⟨hv₁, hv₂, hinv⟩ hcons
    dsimp only [V₁, V₂] at hv₁ hv₂ hinv
    simp only [I] at hcons
    cases hI₁ : I₁ s₁ with
    | nil =>
      rw [hI₁, List.nil_append] at hcons
      obtain ⟨s₂', heq₂, hv₂', hi₂'⟩ := hS₂.pop_cons s₂ x ℓ hv₂ hcons
      refine ⟨(s₁, s₂'), ?_, ⟨hv₁, hv₂', Or.inl hI₁⟩, ?_⟩
      · simp [hS₁.pop_nil s₁ hv₁ hI₁, heq₂]
      · simp [I, hI₁, hi₂']
    | cons a ℓ₁ =>
      rw [hI₁, List.cons_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      have hl₂Full : (I₂ s₂).length = B₂ n := by
        rcases hinv with hE | hF
        · rw [hI₁] at hE; cases hE
        · exact hF
      obtain ⟨s₁', heq₁, hv₁', hi₁'⟩ := hS₁.pop_cons s₁ a ℓ₁ hv₁ hI₁
      refine ⟨(s₁', s₂), ?_, ⟨hv₁', hv₂, Or.inr hl₂Full⟩, ?_⟩
      · simp [heq₁]
      · simp [I, hi₁']

/-- Zero-capacity `0`-stack (`c = 0`, `S = 1`, `B(n) = 0`). -/
def stackZeroImpl (A : Ty) : BoundedStackImpl 0 A :=
  BoundedStackImpl.ofTyped
    (TypedTerm.null [])
    (TypedTerm.lam .unit <|
      TypedTerm.lam (.tensor A .unit) <|
        TypedTerm.letp (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 (.tensor A .unit) [])
          (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
            (TypedTerm.var0 .unit [])
            (TypedTerm.pair (.keepRight (.keepLeft .nil))
              (TypedTerm.var0 .unit [])
              (TypedTerm.inj1 .unit (TypedTerm.var0 A [])))))
    (TypedTerm.lam .unit <|
      TypedTerm.lam .unit <|
        TypedTerm.pair (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 .unit [])
          (TypedTerm.pair (.keepLeft .nil)
            (TypedTerm.var0 .unit [])
            (TypedTerm.inj1 A (TypedTerm.null []))))

theorem stackZeroImpl_isCorrect (A : Ty) :
    (stackZeroImpl A).IsCorrect (fun _ => 0) := by
  unfold BoundedStackImpl.IsCorrect stackZeroImpl
  dsimp only
  intro n
  refine ⟨fun _ => True, fun _ => [], ?_⟩
  refine
    { empty_valid := trivial
      empty_items := rfl
      push_full := fun x s _ _ => by cases s; simp
      push_lt := fun _ _ _ hlt => by simp at hlt
      pop_nil := fun s _ _ => by cases s; simp
      pop_cons := fun _ _ _ _ h => by simp at h }

/-- Unit-capacity `0`-stack (`c = 1`, `S = 1 + A`, `B(n) = 1`). -/
def stackOneImpl (A : Ty) : BoundedStackImpl 0 A :=
  let S := Ty.sum .unit A
  BoundedStackImpl.ofTyped
    (TypedTerm.inj1 A (TypedTerm.null []))
    (TypedTerm.lam .unit <|
      TypedTerm.lam (.tensor A S) <|
        TypedTerm.letp (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 (.tensor A S) [])
          (TypedTerm.case (.keepRight (.keepLeft (.keepRight .nil)))
            (TypedTerm.var0 S [])
            (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
              (TypedTerm.var0 .unit [])
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.inj2 .unit (TypedTerm.var0 A []))
                (TypedTerm.inj2 A (TypedTerm.var0 .unit []))))
            (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
              (TypedTerm.var0 .unit [])
              (TypedTerm.pair (.keepLeft (.keepRight .nil))
                (TypedTerm.inj2 .unit (TypedTerm.var0 A []))
                (TypedTerm.inj1 .unit (TypedTerm.var0 A []))))))
    (TypedTerm.lam .unit <|
      TypedTerm.lam S <|
        TypedTerm.case (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 S [])
          (TypedTerm.pair (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 .unit [])
            (TypedTerm.pair (.keepLeft .nil)
              (TypedTerm.inj1 A (TypedTerm.var0 .unit []))
              (TypedTerm.inj1 A (TypedTerm.null []))))
          (TypedTerm.pair (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 .unit [])
            (TypedTerm.pair (.keepRight .nil)
              (TypedTerm.inj1 A (TypedTerm.null []))
              (TypedTerm.inj2 .unit (TypedTerm.var0 A [])))))

theorem stackOneImpl_isCorrect (A : Ty) :
    (stackOneImpl A).IsCorrect (fun _ => 1) := by
  unfold BoundedStackImpl.IsCorrect stackOneImpl
  dsimp only
  intro n
  let I : Unit ⊕ tpSem A → List (tpSem A) := fun
    | Sum.inl () => []
    | Sum.inr a => [a]
  refine ⟨fun _ => True, I, ?_⟩
  refine
    { empty_valid := trivial
      empty_items := by simp [I]
      push_full := ?_
      push_lt := ?_
      pop_nil := ?_
      pop_cons := ?_ }
  · intro x s _ hlen
    cases s with
    | inl u => cases u; simp [I] at hlen
    | inr a => simp
  · intro x s _ hlt
    cases s with
    | inl u =>
      cases u
      exact ⟨Sum.inr x, by simp, trivial, rfl⟩
    | inr a => simp [I] at hlt
  · intro s _ hnil
    cases s with
    | inl u => cases u; simp
    | inr a => simp [I] at hnil
  · intro s x ℓ _ hcons
    cases s with
    | inl u => cases u; simp [I] at hcons
    | inr a =>
      simp only [I, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      exact ⟨Sum.inl (), by simp, trivial, rfl⟩

/-- Lemma 3.3 (`sections/completeness.tex:120-123`):
Constant Stack Construction — for any `A` and `c ∈ ℕ`, there exists a correct `0`-stack
implementation bounded by `B(n) = c`. -/
theorem stack_constant (A : Ty) (c : ℕ) :
    ∃ impl : BoundedStackImpl 0 A, impl.IsCorrect (fun _ => c) := by
  induction c with
  | zero => exact ⟨stackZeroImpl A, stackZeroImpl_isCorrect A⟩
  | succ c ih =>
    obtain ⟨implC, hC⟩ := ih
    obtain ⟨implSum, hSum⟩ := stack_additive hC (stackOneImpl_isCorrect A)
    exact ⟨implSum, hSum⟩

end LFPL

end Papers.arxiv_2605_12893
