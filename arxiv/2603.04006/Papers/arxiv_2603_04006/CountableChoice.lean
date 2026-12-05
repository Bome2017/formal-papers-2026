module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zena M. Ariola, Paul Downen, Hugo Herbelin,
   "Proving and Computing: The Infinite Pigeonhole Principle and Countable Choice",
   arXiv:2603.04006, https://arxiv.org/abs/2603.04006, DOI: https://doi.org/10.4204/EPTCS.441.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Control.Monad.Cont
public import Mathlib.Data.Erased
public import Mathlib.Data.Quot
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2603_04006.Streams

/-!
# Countable Choice with Coiteration and Control (Section 6)

Formalization of Section 6 (`coiterationAndControl`, `main.tex:1432-1645`) of Zena M. Ariola,
Paul Downen, and Hugo Herbelin, *"Proving and Computing: The Infinite Pigeonhole Principle and
Countable Choice"* (`arXiv:2603.04006`).

## Main definitions

- `AxiomOfChoice`: general relational Axiom of Choice (`main.tex:1442-1443`).
- `intensionalAC`: constructive Martin-Löf / intensional Axiom of Choice `AC^int`
  (`main.tex:1460-1463`).
- `TruncAC`, `TruncShift`, `DNSProp`, `DNSType`, `DoubleNegCountableChoice`: truncated choice,
  propositional-truncation shift, propositional and type-level Double-Negation Shift, and
  double-negated Countable Choice `AC_ℕ^{¬¬}` (`main.tex:1488-1530`).
- `DepStream`, `DepStream.coiter`, `depStreamEquivPi`: dependent streams interpreting
  `∀ n : ℕ, B n` coiteratively (`main.tex:1561-1571`).
- `monadStrength`, `depStreamMonadShift`, `monadShift`, `countableChoiceMonad`: tensorial
  strength and Herbelin's coiterative + `callcc` realization of `T-Shift` and `AC_ℕ^T` for an
  arbitrary monad `T`, instantiated to `Trunc`, `Cont PEmpty`, `Cont r`, and `Erased`
  (`main.tex:1635-1643`).

## Main results

- `truncAC_iff_truncShift`: purely constructive equivalence between truncated `AC` and
  `‖·‖-Shift` via Martin-Löf's `intensionalAC`.
- `dne_iff_nonempty`, `truncShift_iff_dnsType`, `dnsType_iff_truncAC`, `dnsType_imp_dnsProp`:
  classical equivalences connecting `‖·‖`, `¬¬`, `DNS_Type`, `DNS_Prop`, and `TruncAC`.
- `countable_dnsType_iff_doubleNegCountableChoice` and `depStream_dns_iff`: equivalence between
  double-negated Countable Choice, countable `DNS_Type`, and double-negation distributivity over
  dependent streams.
- `countableChoiceTrunc`, `countableChoiceCont`, `countableChoiceDoubleNegViaCont`,
  `countableChoiceErased`: instantiations of `AC_ℕ^T` for `Trunc`, `Cont r`, `Cont PEmpty`,
  and `Erased`.
-/

public section

namespace Papers.arxiv_2603_04006

universe u v w

/-! ### General and Constructive (Martin-Löf) Axiom of Choice -/

/-- The general relational Axiom of Choice (`main.tex:1442-1443`). -/
def AxiomOfChoice (A : Type u) (B : Type v) (R : A → B → Prop) : Prop :=
  (∀ x : A, ∃ y : B, R x y) → ∃ f : A → B, ∀ x : A, R x (f x)

/-- Martin-Löf's / intensional Axiom of Choice `AC^int` (`main.tex:1460-1463`), directly
derivable constructively by distributivity of `∀` over `Σ`. -/
def intensionalAC {A : Type u} {B : Type v} {R : A → B → Type w}
    (H : ∀ x : A, Σ y : B, R x y) : Σ f : A → B, ∀ x : A, R x (f x) :=
  ⟨fun x ↦ (H x).1, fun x ↦ (H x).2⟩

/-- Dependent version of Martin-Löf's intensional Axiom of Choice. -/
def intensionalACDep {A : Type u} {B : A → Type v} {R : ∀ x : A, B x → Type w}
    (H : ∀ x : A, Σ y : B x, R x y) : Σ f : ∀ x : A, B x, ∀ x : A, R x (f x) :=
  ⟨fun x ↦ (H x).1, fun x ↦ (H x).2⟩

/-! ### Propositional Truncation, `‖·‖-Shift`, `DNS_Prop`, and `DNS_Type` -/

/-- Axiom of Choice with propositionally truncated existential quantification
`∃ x, P x := ‖Σ x, P x‖` (`main.tex:1480-1490`), expressed via `Nonempty`. -/
def TruncAC (A : Type u) : Prop :=
  ∀ (B : Type u) (R : A → B → Type u),
    (∀ x : A, Nonempty (Σ y : B, R x y)) → Nonempty (Σ f : A → B, ∀ x : A, R x (f x))

/-- Propositional-truncation shift principle `‖·‖-Shift` (`main.tex:1491`). -/
def TruncShift (A : Type u) : Prop :=
  ∀ (B : A → Type u), (∀ x : A, Nonempty (B x)) → Nonempty (∀ x : A, B x)

/-- Propositional Double-Negation Shift `DNS_Prop` (`main.tex:1496-1497`). -/
def DNSProp (A : Type u) : Prop :=
  ∀ (B : A → Prop), (∀ x : A, ¬¬ B x) → ¬¬ (∀ x : A, B x)

/-- Type-level Double-Negation Shift `DNS_Type` (`main.tex:1507`), allowing arbitrary type
families `B : A → Type u`. -/
def DNSType (A : Type u) : Prop :=
  ∀ (B : A → Type u),
    (∀ x : A, ((B x → False) → False)) → (((∀ x : A, B x) → False) → False)

/-- Double-negated Axiom of Countable Choice `AC_ℕ^{¬¬}` (`main.tex:1528-1529`). -/
def DoubleNegCountableChoice : Prop :=
  ∀ (A : Type u) (R : ℕ → A → Type u),
    (∀ n : ℕ, ((Σ x : A, R n x) → False) → False) →
      (((Σ f : ℕ → A, ∀ n : ℕ, R n (f n)) → False) → False)

/-- Purely constructive equivalence between truncated Axiom of Choice and `‖·‖-Shift`,
relying on Martin-Löf's `intensionalAC` (`main.tex:1487-1492`). -/
theorem truncAC_iff_truncShift (A : Type u) : TruncAC.{u} A ↔ TruncShift.{u} A := by
  constructor
  · intro hAC B hB
    let Btot : Type u := Σ x : A, B x
    let R : A → Btot → Type u := fun x p ↦ ULift.{u} (PLift (p.1 = x))
    have hR : ∀ x : A, Nonempty (Σ p : Btot, R x p) := by
      intro x
      rcases hB x with ⟨b⟩
      exact ⟨⟨⟨x, b⟩, ULift.up (PLift.up rfl)⟩⟩
    rcases hAC Btot R hR with ⟨⟨f, hf⟩⟩
    refine ⟨fun x ↦ ?_⟩
    exact (hf x).down.down ▸ (f x).2
  · intro hShift B R hR
    rcases hShift (fun x ↦ Σ y : B, R x y) hR with ⟨H⟩
    exact ⟨intensionalAC H⟩

/-- Type-valued `Trunc`-shift implies `Trunc`-valued Axiom of Choice via `intensionalAC`
(`main.tex:1480-1492`, purely constructive). -/
def truncAC_of_truncShift_type {A : Type u} {B : Type v} {R : A → B → Type w}
    (hShift : (∀ x : A, Trunc (Σ y : B, R x y)) → Trunc (∀ x : A, Σ y : B, R x y))
    (H : ∀ x : A, Trunc (Σ y : B, R x y)) :
    Trunc (Σ f : A → B, ∀ x : A, R x (f x)) :=
  Trunc.map intensionalAC (hShift H)

/-- In classical logic, type-level double negation `¬¬ A` is equivalent to propositional
truncation `‖A‖` (`main.tex:1502-1504`). -/
theorem dne_iff_nonempty (A : Type u) : ((A → False) → False) ↔ Nonempty A := by
  classical
  constructor
  · intro h
    by_contra hne
    exact h fun a ↦ hne ⟨a⟩
  · rintro ⟨a⟩ k
    exact k a

/-- Classical equivalence between `¬¬ A` and inhabitation of Mathlib's `Trunc A`
(`main.tex:1503`). -/
theorem dne_iff_nonempty_trunc (A : Type u) : ((A → False) → False) ↔ Nonempty (Trunc A) := by
  rw [dne_iff_nonempty]
  exact ⟨fun ⟨a⟩ ↦ ⟨Trunc.mk a⟩, fun ⟨t⟩ ↦ t.nonempty⟩

/-- Under classical logic, `‖·‖-Shift` is equivalent to `DNS_Type` (`main.tex:1505-1508`). -/
theorem truncShift_iff_dnsType (A : Type u) : TruncShift.{u} A ↔ DNSType.{u} A := by
  constructor
  · intro hShift B hB
    rw [dne_iff_nonempty]
    apply hShift B
    intro x
    exact (dne_iff_nonempty (B x)).mp (hB x)
  · intro hDNS B hB
    rw [← dne_iff_nonempty]
    apply hDNS B
    intro x
    exact (dne_iff_nonempty (B x)).mpr (hB x)

/-- Under classical logic, `DNS_Type` is equivalent to truncated Axiom of Choice `TruncAC`
(`main.tex:1505-1508`). -/
theorem dnsType_iff_truncAC (A : Type u) : DNSType.{u} A ↔ TruncAC.{u} A :=
  (truncShift_iff_dnsType A).symm.trans (truncAC_iff_truncShift A).symm

/-- `DNS_Type` constructively implies `DNS_Prop` (`main.tex:1512-1513`). -/
theorem dnsType_imp_dnsProp (A : Type u) : DNSType.{u} A → DNSProp.{u} A := by
  intro hDNS B hB hnot
  apply hDNS (fun x ↦ ULift.{u} (PLift (B x)))
  · intro x hk
    exact hB x fun hb ↦ hk (ULift.up (PLift.up hb))
  · intro f
    exact hnot fun x ↦ (f x).down.down

/-- `DNS_Prop` holds under standard Lean axioms. -/
theorem dnsProp_holds (A : Type u) : DNSProp.{u} A := by
  classical
  intro B hB hnot
  apply hnot
  intro x
  by_contra hnb
  exact hB x hnb

/-- `TruncShift` holds under standard Lean axioms (`Classical.choice`). -/
theorem truncShift_holds (A : Type u) : TruncShift.{u} A :=
  fun _ hB ↦ ⟨fun x ↦ Classical.choice (hB x)⟩

/-- `TruncAC` holds under standard Lean axioms. -/
theorem truncAC_holds (A : Type u) : TruncAC.{u} A :=
  (truncAC_iff_truncShift A).mpr (truncShift_holds A)

/-- `DNS_Type` holds under standard Lean axioms. -/
theorem dnsType_holds (A : Type u) : DNSType.{u} A :=
  (truncShift_iff_dnsType A).mp (truncShift_holds A)

/-- Equivalence between countable `DNS_Type` (at universe `u`) and double-negated Countable Choice
`AC_ℕ^{¬¬}` (`main.tex:1522-1530`). -/
theorem countable_dnsType_iff_doubleNegCountableChoice :
    DNSType.{u} (ULift.{u} ℕ) ↔ DoubleNegCountableChoice.{u} := by
  constructor
  · intro hDNS A R hR hnot
    apply hDNS (fun n ↦ Σ x : A, R n.down x) (fun n ↦ hR n.down)
    intro H
    exact hnot (intensionalAC (fun n ↦ H (ULift.up n)))
  · intro hCC B hB hnot
    let Atot : Type u := Σ n : ℕ, B (ULift.up n)
    let R : ℕ → Atot → Type u := fun n p ↦ ULift.{u} (PLift (p.1 = n))
    have hR : ∀ n : ℕ, ((Σ p : Atot, R n p) → False) → False := by
      intro n hk
      exact hB (ULift.up n) fun b ↦ hk ⟨⟨n, b⟩, ULift.up (PLift.up rfl)⟩
    apply hCC Atot R hR
    rintro ⟨f, hf⟩
    apply hnot
    intro n
    cases n with
    | up m => exact (congrArg ULift.up (hf m).down.down) ▸ (f m).2

/-- Universe-0 specialization: `DNSType ℕ ↔ DoubleNegCountableChoice.{0}`. -/
theorem nat_dnsType_iff_doubleNegCountableChoice :
    DNSType.{0} ℕ ↔ DoubleNegCountableChoice.{0} := by
  constructor
  · intro hDNS A R hR hnot
    apply hDNS (fun n ↦ Σ x : A, R n x) hR
    intro H
    exact hnot (intensionalAC H)
  · intro hCC B hB hnot
    let Atot : Type := Σ n : ℕ, B n
    let R : ℕ → Atot → Type := fun n p ↦ PLift (p.1 = n)
    have hR : ∀ n : ℕ, ((Σ p : Atot, R n p) → False) → False := by
      intro n hk
      exact hB n fun b ↦ hk ⟨⟨n, b⟩, PLift.up rfl⟩
    apply hCC Atot R hR
    rintro ⟨f, hf⟩
    apply hnot
    intro n
    exact (hf n).down ▸ (f n).2

/-- Double-negated Countable Choice `AC_ℕ^{¬¬}` holds under standard Lean axioms
(`main.tex:1528-1529`). -/
theorem doubleNegCountableChoice_holds : DoubleNegCountableChoice.{u} :=
  countable_dnsType_iff_doubleNegCountableChoice.mp (dnsType_holds (ULift.{u} ℕ))

/-! ### Dependent Streams and Stream Rephrasing of `DNS_Type` -/

/-- Dependent stream over a type family `B : ℕ → Type u` (`main.tex:1561-1571`), representing
`{ head : B 0; tail : { head : B 1; ... } }`. -/
@[ext]
structure DepStream (B : ℕ → Type u) : Type u where
  /-- Element of `B n` at index `n`. -/
  get : ∀ n : ℕ, B n

namespace DepStream

/-- Head of a dependent stream (`B 0`). -/
def head {B : ℕ → Type u} (s : DepStream B) : B 0 := s.get 0

/-- Tail of a dependent stream (`DepStream (fun n ↦ B (n + 1))`). -/
def tail {B : ℕ → Type u} (s : DepStream B) : DepStream (fun n ↦ B (n + 1)) where
  get n := s.get (n + 1)

/-- Indexed coiteration for dependent streams: given a state family `X : ℕ → Type v`, an
observation `base : ∀ n, X n → B n`, and a step `next : ∀ n, X n → X (n + 1)`, unfold a
`DepStream B` from an initial state `x₀ : X 0`. -/
def coiter {X : ℕ → Type v} {B : ℕ → Type u}
    (base : ∀ n : ℕ, X n → B n) (next : ∀ n : ℕ, X n → X (n + 1)) (x₀ : X 0) :
    DepStream B where
  get n := base n (Nat.rec x₀ next n)

@[simp]
theorem head_coiter {X : ℕ → Type v} {B : ℕ → Type u}
    (base : ∀ n : ℕ, X n → B n) (next : ∀ n : ℕ, X n → X (n + 1)) (x₀ : X 0) :
    (coiter base next x₀).head = base 0 x₀ := by
  simp [coiter, head]

@[simp]
theorem tail_coiter {X : ℕ → Type v} {B : ℕ → Type u}
    (base : ∀ n : ℕ, X n → B n) (next : ∀ n : ℕ, X n → X (n + 1)) (x₀ : X 0) :
    (coiter base next x₀).tail =
      coiter (fun n ↦ base (n + 1)) (fun n ↦ next (n + 1)) (next 0 x₀) := by
  ext n
  have hrec : ∀ k : ℕ,
      Nat.rec x₀ next (k + 1) =
        @Nat.rec (fun j ↦ X (j + 1)) (next 0 x₀) (fun j ↦ next (j + 1)) k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      change next (j + 1) (Nat.rec x₀ next (j + 1)) = _
      rw [ih]
  change base (n + 1) (Nat.rec x₀ next (n + 1)) = _
  rw [hrec n]
  rfl

end DepStream

/-- Canonical equivalence between dependent streams `DepStream B` and dependent functions
`∀ n : ℕ, B n` (`main.tex:1561-1571`). -/
@[expose, simps]
def depStreamEquivPi (B : ℕ → Type u) : DepStream B ≃ ∀ n : ℕ, B n where
  toFun s := s.get
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Rephrasing of countable `DNS_Type` as distributivity of double negation (`Cont PEmpty`)
over dependent streams (`main.tex:1561-1571`). -/
theorem depStream_dns_iff (B : ℕ → Type u) :
    Nonempty (DepStream (fun n ↦ Cont PEmpty.{u + 1} (B n)) → Cont PEmpty.{u + 1} (DepStream B)) ↔
      ((∀ n : ℕ, (B n → False) → False) → (((∀ n : ℕ, B n) → False) → False)) := by
  constructor
  · rintro ⟨hS⟩ hB hnot
    let s : DepStream (fun n ↦ Cont PEmpty.{u + 1} (B n)) :=
      ⟨fun n k ↦ False.elim (hB n fun b ↦ PEmpty.elim (k b))⟩
    exact PEmpty.elim (hS s fun ds ↦ False.elim (hnot ds.get))
  · intro hP
    refine ⟨fun s k ↦ False.elim ?_⟩
    apply hP (fun n hnb ↦ PEmpty.elim (s.get n fun b ↦ False.elim (hnb b)))
    intro f
    exact PEmpty.elim (k ⟨f⟩)

/-! ### Strong Monads, `T-Shift`, and `AC_ℕ^T` via Coiteration + `callcc` -/

/-- Tensorial strength of any Lean `Monad T` (`main.tex:1638`). -/
def monadStrength {T : Type u → Type u} [Monad T] {A B : Type u} (a : A) (tb : T B) :
    T (A × B) :=
  tb >>= fun b ↦ pure (a, b)

/-- Tensorial strength commutes with `pure`. -/
theorem monadStrength_pure {T : Type u → Type u} [Monad T] [LawfulMonad T]
    {A B : Type u} (a : A) (b : B) :
    monadStrength (T := T) a (pure b) = pure (a, b) := by
  simp [monadStrength]

/-- Tensorial strength distributes over monadic bind. -/
theorem monadStrength_bind {T : Type u → Type u} [Monad T] [LawfulMonad T]
    {A B C : Type u} (a : A) (tb : T B) (f : B → T C) :
    monadStrength (T := T) a (tb >>= f) = tb >>= fun b ↦ monadStrength a (f b) := by
  simp [monadStrength]

/-- Projecting the second component out of `monadStrength a tb` recovers `tb`. -/
theorem monadStrength_map_snd {T : Type u → Type u} [Monad T] [LawfulMonad T]
    {A B : Type u} (a : A) (tb : T B) :
    Prod.snd <$> monadStrength (T := T) a tb = tb := by
  rw [monadStrength, map_eq_pure_bind, bind_assoc]
  simp

/-- Coiterative + `callcc` realization of monad distributivity over dependent streams
`DepStream (fun n ↦ T (B n)) → T (DepStream B)` for any monad `T` (`main.tex:1635-1642`,
following Herbelin 2012 / `ac_coinductive.v`). -/
noncomputable def depStreamMonadShift {T : Type u → Type u} [Monad T] {B : ℕ → Type u}
    (H : DepStream (fun n ↦ T (B n))) : T (DepStream B) :=
  callcc fun k : ContTy (T (DepStream B)) ↦
    pure (DepStream.coiter
      (X := fun _ ↦ ULift.{u} Unit)
      (fun n _ ↦ callcc fun kb : ContTy (B n) ↦
        throw k (H.get n >>= fun b ↦ throw kb b))
      (fun _ x ↦ x)
      (ULift.up ()))

/-- `T-Shift` (`∀ n, T (B n) → T (∀ n, B n)`) for any monad `T`, obtained from
`depStreamMonadShift` (`main.tex:1637-1638`). -/
noncomputable def monadShift {T : Type u → Type u} [Monad T] {B : ℕ → Type u}
    (H : ∀ n : ℕ, T (B n)) : T (∀ n : ℕ, B n) :=
  DepStream.get <$> depStreamMonadShift ⟨H⟩

/-- Countable Choice for an arbitrary monad `T`, `AC_ℕ^T` (`main.tex:1640`), combining
coiterative `monadShift` with Martin-Löf's `intensionalAC`. -/
noncomputable def countableChoiceMonad {T : Type u → Type u} [Monad T]
    {A : Type u} {R : ℕ → A → Type u}
    (H : ∀ n : ℕ, T (Σ x : A, R n x)) : T (Σ f : ℕ → A, ∀ n : ℕ, R n (f n)) :=
  intensionalAC <$> monadShift H

/-- `‖·‖-Shift` on `ℕ` instantiated via Mathlib's `Trunc` monad (`main.tex:1637`). -/
noncomputable def truncShiftNat {B : ℕ → Type u}
    (H : ∀ n : ℕ, Trunc (B n)) : Trunc (∀ n : ℕ, B n) :=
  monadShift (T := Trunc) H

/-- `AC_ℕ^{‖·‖}` instantiated via Mathlib's `Trunc` monad (`main.tex:1641`). -/
noncomputable def countableChoiceTrunc {A : Type u} {R : ℕ → A → Type u}
    (H : ∀ n : ℕ, Trunc (Σ x : A, R n x)) : Trunc (Σ f : ℕ → A, ∀ n : ℕ, R n (f n)) :=
  countableChoiceMonad (T := Trunc) H

/-- `AC_ℕ^{\neg_r \neg_r}` instantiated via Mathlib's continuation monad `Cont r`
(`Mathlib.Control.Monad.Cont`), generalizing Escardó–Oliva's `¬_R ¬_R` countable choice. -/
noncomputable def countableChoiceCont {r : Type u} {A : Type u} {R : ℕ → A → Type u}
    (H : ∀ n : ℕ, Cont r (Σ x : A, R n x)) :
    Cont r (Σ f : ℕ → A, ∀ n : ℕ, R n (f n)) :=
  countableChoiceMonad (T := Cont r) H

/-- `AC_ℕ^{¬¬}` instantiated via `Cont PEmpty` (`main.tex:1639`). -/
noncomputable def countableChoiceDoubleNegViaCont {A : Type u} {R : ℕ → A → Type u}
    (H : ∀ n : ℕ, Cont PEmpty.{u + 1} (Σ x : A, R n x)) :
    Cont PEmpty.{u + 1} (Σ f : ℕ → A, ∀ n : ℕ, R n (f n)) :=
  countableChoiceCont (r := PEmpty.{u + 1}) H

/-- `AC_ℕ^{Erased}` instantiated via Mathlib's `Erased` monad. -/
noncomputable def countableChoiceErased {A : Type u} {R : ℕ → A → Type u}
    (H : ∀ n : ℕ, Erased (Σ x : A, R n x)) : Erased (Σ f : ℕ → A, ∀ n : ℕ, R n (f n)) :=
  countableChoiceMonad (T := Erased) H

/-- Non-vacuity witness for `countableChoiceTrunc`: given `∀ n, Trunc (Σ m : ℕ, PLift (n < m))`,
produces an inhabitant of `Trunc (Σ f : ℕ → ℕ, ∀ n, PLift (n < f n))`. -/
theorem countableChoiceTrunc_nonvacuous :
    Nonempty (Trunc (Σ f : ℕ → ℕ, ∀ n : ℕ, PLift (n < f n))) :=
  ⟨countableChoiceTrunc (R := fun n m ↦ PLift (n < m))
    fun n ↦ Trunc.mk ⟨n + 1, PLift.up (Nat.lt_succ_self n)⟩⟩

end Papers.arxiv_2603_04006
