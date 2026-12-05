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

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Data.Erased
public import Mathlib.Data.Stream.Defs
public import Papers.arxiv_2603_04006.Streams

import Mathlib.Data.Stream.Init
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# The Infinite Pigeonhole Principle and Its Formulations (Sections 4.2, 5, 7)

Formalization of Theorem 1 (`thm:infinite-stream-pigeons`, `main.tex:1209-1216`), the dependent
specification stream `ipp_stream` (`main.tex:1233-1257`), the Escardó–Oliva double-negated and
asymmetric formulations (`main.tex:1292-1360`), `bundled_stream` (`main.tex:1340-1346`), and all
six formulations compared in Section 7 (`Reflections`, `main.tex:1647-1686`) of
Zena M. Ariola, Paul Downen, and Hugo Herbelin, *"Proving and Computing: The Infinite Pigeonhole
Principle and Countable Choice"* (`arXiv:2603.04006`).

## Main definitions

- `alwaysTrue`, `almostAlwaysTrue`, `alternate`, `paperTestStream`, `paperTestStream2`: concrete
  Boolean streams from Sections 4.1 and 5.1.
- `ippOk`, `IppStream`, `infiniteBoolIpp`: computationally-erased (`Erased`) dependent stream
  carrying the Infinite Pigeonhole Principle invariant (`main.tex:1234-1256`).
- `bundledOk`, `BundledStream`: dependent strictly-increasing stream (`main.tex:1341-1346`).
- `NegR`: generalized `R`-negation `A → R` (`main.tex:1297-1298`).
- `IPPGlobal`, `IPPLocal`, `IPPNoHoles`, `IPPEventuallyConstant`, `IPPFirstOrder`,
  `IPPSymmetricFirstOrder`: the six formulations of the Infinite Pigeonhole Principle in
  Section 7 (`main.tex:1666-1685`).

## Main results

- `infinite_pigeonhole_stream` and `infinite_pigeonhole_omegaSequence`: Theorem 1
  (`thm:infinite-stream-pigeons`) on `Stream' Bool` and `Cslib.ωSequence Bool` (via
  `Cslib.ωSequence.frequently_in_finite_type` and `Cslib.ωSequence.frequently_iff_strictMono`).
- `nonempty_ippStream_iff` and `nonempty_bundledStream_iff`: exact equivalences between dependent
  proof-carrying streams and external existential statements.
- `escardo_oliva_ipp_doubleNeg`, `escardo_oliva_ipp_negR`, `bool_eq_doubleNeg_iff`, and
  `escardo_oliva_direct_asymmetric`: Escardó–Oliva formulations and asymmetric dichotomy.
- `ippGlobal_iff_ippLocal`, `ippNoHoles_iff_ippGlobal`, `ippFirstOrder_iff_ippGlobal`,
  `ippSymmetricFirstOrder_iff_ippFirstOrder`, `ippEventuallyConstant_imp_ippGlobal`, and
  `not_ippEventuallyConstant_alternate`: complete logical comparison of all six Section 7
  formulations.
-/

public section

namespace Papers.arxiv_2603_04006

universe u v

open Filter

/-! ### Concrete Boolean Streams from Sections 4.1 and 5.1 -/

/-- The constant stream of `true` values (`main.tex:973`). -/
@[expose]
def alwaysTrue : Stream' Bool := coiter id id true

/-- The stream `false, false, true, true, true, ...` (`main.tex:974-977`). -/
@[expose]
def almostAlwaysTrue : Stream' Bool := Stream'.cons false (Stream'.cons false alwaysTrue)

/-- The alternating stream `true, false, true, false, ...` (`main.tex:985`). -/
@[expose]
def alternate : Stream' Bool := coiter id (!·) true

/-- The Section 4.1 test stream `true, false, false, true, false, true, true, ...`
(`main.tex:1157-1161`). -/
@[expose]
def paperTestStream : Stream' Bool :=
  append [true, false, false, true, false] alwaysTrue

/-- The Section 5.1 test stream `false, true, false, true, true, true, ...`
(`main.tex:1393-1394`). -/
@[expose]
def paperTestStream2 : Stream' Bool :=
  append [false, true, false] alwaysTrue

@[simp]
theorem get_alwaysTrue (n : ℕ) : alwaysTrue.get n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Stream'.get_succ]
    change (coiter id id true).tail.get n = true
    rw [tail_coiter]
    exact ih

@[simp]
theorem get_alternate (n : ℕ) : alternate.get n = (n % 2 == 0) := by
  have hgen : ∀ (k : ℕ) (b : Bool),
      (coiter id (!·) b).get k = if k % 2 == 0 then b else !b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Stream'.get_succ, tail_coiter, ih (!b)]
      have hmod : ((k + 1) % 2 == 0) = !(k % 2 == 0) := by
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h]
      cases h : (k % 2 == 0) <;> simp [hmod, h]
  have h0 := hgen n true
  cases h : (n % 2 == 0) <;> simpa [alternate, h] using h0

/-! ### Section 7: Six Formulations of the Infinite Pigeonhole Principle -/

/-- Global constancy formulation (`main.tex:1666`, Escardó–Oliva): there exist a Boolean `b` and a
strictly increasing subsequence `g` along which `f` constantly equals `b`. -/
def IPPGlobal (f : ℕ → Bool) : Prop :=
  ∃ b : Bool, ∃ g : ℕ → ℕ, ∀ n : ℕ, g n < g (n + 1) ∧ f (g n) = b

/-- Local constancy formulation (`main.tex:1213, 1668`, Theorem 1): there exists a strictly
increasing subsequence `g` along which consecutive entries of `f ∘ g` agree. -/
def IPPLocal (f : ℕ → Bool) : Prop :=
  ∃ g : ℕ → ℕ, ∀ n : ℕ, g n < g (n + 1) ∧ f (g n) = f (g (n + 1))

/-- Symmetric no-holes formulation (`main.tex:1673-1674`): `g` enumerates every single occurrence
of `b` in `f` without skipping any index. -/
def IPPNoHoles (f : ℕ → Bool) : Prop :=
  ∃ b : Bool, ∃ g : ℕ → ℕ, ∀ n : ℕ,
    g n < g (n + 1) ∧ f (g n) = b ∧
      ∀ n' : ℕ, (n' < g 0 ∨ (g n < n' ∧ n' < g (n + 1))) → f n' ≠ b

/-- Eventually constant consecutive-subsequence formulation (`main.tex:1676`): strictly stronger
than `IPPGlobal`, asserting a trailing block of consecutive identical Booleans. -/
def IPPEventuallyConstant (f : ℕ → Bool) : Prop :=
  ∃ b : Bool, ∃ g : ℕ → ℕ, ∀ n : ℕ, g n + 1 = g (n + 1) ∧ f (g n) = b

/-- Pure first-order infinity formulation (`main.tex:1679-1680`): some Boolean `b` occurs at
arbitrarily large indices. -/
def IPPFirstOrder (f : ℕ → Bool) : Prop :=
  ∃ b : Bool, ∀ n : ℕ, ∃ n' : ℕ, n ≤ n' ∧ f n' = b

/-- Symmetric first-order least-witness formulation (`main.tex:1681-1683`): for every `n`, there is
a least index `n' ≥ n` where `f n' = b`. -/
def IPPSymmetricFirstOrder (f : ℕ → Bool) : Prop :=
  ∃ b : Bool, ∀ n : ℕ, ∃ n' : ℕ,
    n ≤ n' ∧ f n' = b ∧ ∀ n'' : ℕ, n ≤ n'' ∧ n'' < n' → f n'' ≠ b

/-- Bridge to Cslib's `Cslib.ωSequence.infOcc`: `IPPFirstOrder f` holds iff the set of infinitely
occurring Booleans of `(⟨f⟩ : Cslib.ωSequence Bool)` is nonempty. -/
theorem ippFirstOrder_iff_infOcc_nonempty (f : ℕ → Bool) :
    IPPFirstOrder f ↔ (⟨f⟩ : Cslib.ωSequence Bool).infOcc.Nonempty := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, Filter.frequently_atTop.mpr ?_⟩
    intro n
    exact hb n
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro n
    exact Filter.frequently_atTop.mp hb n

/-- Constructive equivalence between `IPPSymmetricFirstOrder` and `IPPFirstOrder` via the least
witness principle (`Nat.find`) on decidable Boolean equality (`main.tex:1678-1683`). -/
theorem ippSymmetricFirstOrder_iff_ippFirstOrder (f : ℕ → Bool) :
    IPPSymmetricFirstOrder f ↔ IPPFirstOrder f := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun n ↦ ?_⟩
    rcases hb n with ⟨n', hn, hfn', _⟩
    exact ⟨n', hn, hfn'⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, fun n ↦ ?_⟩
    classical
    have hex : ∃ n' : ℕ, n ≤ n' ∧ f n' = b := hb n
    let n' := Nat.find hex
    have hspec : n ≤ n' ∧ f n' = b := Nat.find_spec hex
    refine ⟨n', hspec.1, hspec.2, ?_⟩
    intro n'' ⟨hn'', hlt⟩ hEq
    exact Nat.find_min hex hlt ⟨hn'', hEq⟩

/-- Explicit construction of a no-holes subsequence from `IPPSymmetricFirstOrder` by iterating the
least-next-occurrence choice function (`main.tex:1680-1685`). -/
theorem ippNoHoles_of_symmetricFirstOrder {f : ℕ → Bool} (h : IPPSymmetricFirstOrder f) :
    IPPNoHoles f := by
  classical
  rcases h with ⟨b, hb⟩
  choose next hnext using hb
  let g : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  refine ⟨b, g, fun n ↦ ?_⟩
  have hgn : f (g n) = b := by
    cases n with
    | zero => exact (hnext 0).2.1
    | succ k => exact (hnext (g k + 1)).2.1
  have hstep : g n < g (n + 1) := by
    change g n < next (g n + 1)
    have hle : g n + 1 ≤ next (g n + 1) := (hnext (g n + 1)).1
    omega
  refine ⟨hstep, hgn, ?_⟩
  intro n' hrange
  rcases hrange with hlt0 | ⟨hlt1, hlt2⟩
  · exact (hnext 0).2.2 n' ⟨Nat.zero_le n', hlt0⟩
  · exact (hnext (g n + 1)).2.2 n' ⟨by omega, hlt2⟩

/-- `IPPNoHoles` implies `IPPGlobal`. -/
theorem ippNoHoles_imp_ippGlobal {f : ℕ → Bool} (h : IPPNoHoles f) : IPPGlobal f := by
  rcases h with ⟨b, g, hg⟩
  exact ⟨b, g, fun n ↦ ⟨(hg n).1, (hg n).2.1⟩⟩

/-- `IPPGlobal` implies `IPPFirstOrder`. -/
theorem ippGlobal_imp_ippFirstOrder {f : ℕ → Bool} (h : IPPGlobal f) : IPPFirstOrder f := by
  rcases h with ⟨b, g, hg⟩
  have hge : ∀ n : ℕ, n ≤ g n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : g k < g (k + 1) := (hg k).1
      omega
  exact ⟨b, fun n ↦ ⟨g n, hge n, (hg n).2⟩⟩

/-- Equivalence of global and local constancy formulations (`main.tex:1666-1668`). -/
theorem ippGlobal_iff_ippLocal (f : ℕ → Bool) : IPPGlobal f ↔ IPPLocal f := by
  constructor
  · rintro ⟨b, g, hg⟩
    refine ⟨g, fun n ↦ ⟨(hg n).1, ?_⟩⟩
    rw [(hg n).2, (hg (n + 1)).2]
  · rintro ⟨g, hg⟩
    refine ⟨f (g 0), g, fun n ↦ ⟨(hg n).1, ?_⟩⟩
    induction n with
    | zero => rfl
    | succ k ih => rw [← (hg k).2, ih]

/-- Equivalence of `IPPNoHoles` and `IPPGlobal` (`main.tex:1666-1674`). -/
theorem ippNoHoles_iff_ippGlobal (f : ℕ → Bool) : IPPNoHoles f ↔ IPPGlobal f :=
  ⟨ippNoHoles_imp_ippGlobal, fun h ↦
    ippNoHoles_of_symmetricFirstOrder
      ((ippSymmetricFirstOrder_iff_ippFirstOrder f).mpr (ippGlobal_imp_ippFirstOrder h))⟩

/-- Equivalence of `IPPFirstOrder` and `IPPGlobal` (`main.tex:1666-1680`). -/
theorem ippFirstOrder_iff_ippGlobal (f : ℕ → Bool) : IPPFirstOrder f ↔ IPPGlobal f :=
  ⟨fun h ↦ ippNoHoles_imp_ippGlobal
      (ippNoHoles_of_symmetricFirstOrder ((ippSymmetricFirstOrder_iff_ippFirstOrder f).mpr h)),
    ippGlobal_imp_ippFirstOrder⟩

/-- `IPPFirstOrder` holds for every Boolean sequence, proved directly via Cslib's
`Cslib.ωSequence.frequently_in_finite_type`. -/
theorem ippFirstOrder_holds (f : ℕ → Bool) : IPPFirstOrder f := by
  rw [ippFirstOrder_iff_infOcc_nonempty]
  have huniv : ∃ᶠ k in atTop, (⟨f⟩ : Cslib.ωSequence Bool) k ∈ (Set.univ : Set Bool) :=
    Filter.Frequently.of_forall fun _ ↦ trivial
  rcases Cslib.ωSequence.frequently_in_finite_type.mp huniv with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

/-- `IPPSymmetricFirstOrder` holds for every Boolean sequence (`main.tex:1681-1683`). -/
theorem ippSymmetricFirstOrder_holds (f : ℕ → Bool) : IPPSymmetricFirstOrder f :=
  (ippSymmetricFirstOrder_iff_ippFirstOrder f).mpr (ippFirstOrder_holds f)

/-- `IPPNoHoles` holds for every Boolean sequence (`main.tex:1673-1674`). -/
theorem ippNoHoles_holds (f : ℕ → Bool) : IPPNoHoles f :=
  ippNoHoles_of_symmetricFirstOrder (ippSymmetricFirstOrder_holds f)

/-- `IPPGlobal` holds for every Boolean sequence (`main.tex:1666`). -/
theorem ippGlobal_holds (f : ℕ → Bool) : IPPGlobal f :=
  ippNoHoles_imp_ippGlobal (ippNoHoles_holds f)

/-- `IPPLocal` holds for every Boolean sequence (`main.tex:1668`). -/
theorem ippLocal_holds (f : ℕ → Bool) : IPPLocal f :=
  (ippGlobal_iff_ippLocal f).mp (ippGlobal_holds f)

/-! ### Theorem 1: Infinite Pigeonhole Principle (Section 4.2) -/

/-- **Theorem 1 (Infinite Pigeonhole Principle, `thm:infinite-stream-pigeons`,
`main.tex:1209-1216`)**: for every infinite Boolean stream `bs`, there exists a strictly
increasing stream of indices `s` such that consecutive indices point to the same Boolean value
in `bs`. -/
theorem infinite_pigeonhole_stream (bs : Stream' Bool) :
    ∃ s : Stream' ℕ, ∀ n : ℕ,
      s.get n < s.get (n + 1) ∧ bs.get (s.get (n + 1)) = bs.get (s.get n) := by
  rcases ippLocal_holds bs with ⟨g, hg⟩
  exact ⟨g, fun n ↦ ⟨(hg n).1, (hg n).2.symm⟩⟩

/-- Theorem 1 (`thm:infinite-stream-pigeons`) stated on Cslib's `Cslib.ωSequence Bool`, directly
via `Cslib.ωSequence.frequently_in_finite_type` and `Cslib.ωSequence.frequently_iff_strictMono`. -/
theorem infinite_pigeonhole_omegaSequence (bs : Cslib.ωSequence Bool) :
    ∃ s : Cslib.ωSequence ℕ, ∀ n : ℕ, s n < s (n + 1) ∧ bs (s (n + 1)) = bs (s n) := by
  have huniv : ∃ᶠ k in atTop, bs k ∈ (Set.univ : Set Bool) :=
    Filter.Frequently.of_forall fun _ ↦ trivial
  rcases Cslib.ωSequence.frequently_in_finite_type.mp huniv with ⟨b, _, hb⟩
  rcases Cslib.ωSequence.frequently_iff_strictMono.mp hb with ⟨g, hmono, hgb⟩
  refine ⟨⟨g⟩, fun n ↦ ⟨hmono (Nat.lt_succ_self n), ?_⟩⟩
  change bs (g (n + 1)) = bs (g n)
  rw [hgb (n + 1), hgb n]

/-! ### Section 4.2: Dependent Specification Stream `IppStream` -/

/-- The invariant predicate `ok` for `IppStream` (`main.tex:1234-1235`), parameterized by
computationally-erased (`Erased`) stream and optional previous index. -/
def ippOk (bs : Erased (Stream' Bool)) (prev : Erased (Option ℕ)) (depth : ℕ) : Prop :=
  match prev.out with
  | none => True
  | some n' => bs.out.get depth = bs.out.get n' ∧ n' < depth

@[simp]
theorem ippOk_none (bs : Erased (Stream' Bool)) (depth : ℕ) :
    ippOk bs (Erased.mk none) depth ↔ True := by
  simp [ippOk]

theorem ippOk_some_iff (bs : Stream' Bool) (n' depth : ℕ) :
    ippOk (Erased.mk bs) (Erased.mk (some n')) depth ↔
      bs.get depth = bs.get n' ∧ n' < depth := by
  simp [ippOk]

/-- Dependent coinductive stream carrying the Infinite Pigeonhole Principle invariant
(`main.tex:1236-1239`), modeled cleanly on `Stream' ℕ` with erased specification indices. -/
@[ext]
structure IppStream (bs : Erased (Stream' Bool)) (prev : Erased (Option ℕ)) : Type where
  /-- Underlying stream of natural-number indices into `bs`. -/
  indices : Stream' ℕ
  /-- Invariant relating the head index to `prev`. -/
  hypHead : ippOk bs prev indices.head
  /-- Step invariant relating each consecutive pair of indices. -/
  hypStep : ∀ n : ℕ, ippOk bs (Erased.mk (some (indices.get n))) (indices.get (n + 1))

namespace IppStream

/-- Current head depth index (`depth : nat`, `main.tex:1237`). -/
def depth {bs : Erased (Stream' Bool)} {prev : Erased (Option ℕ)}
    (s : IppStream bs prev) : ℕ :=
  s.indices.head

/-- Delayed tail stream indexed by `Erased.mk (some s.depth)` (`rest`, `main.tex:1238`). -/
def rest {bs : Erased (Stream' Bool)} {prev : Erased (Option ℕ)}
    (s : IppStream bs prev) (_ : Unit) : IppStream bs (Erased.mk (some s.depth)) where
  indices := s.indices.tail
  hypHead := s.hypStep 0
  hypStep n := s.hypStep (n + 1)

/-- Invariant proof at the current head (`hyp`, `main.tex:1239`). -/
theorem hyp {bs : Erased (Stream' Bool)} {prev : Erased (Option ℕ)}
    (s : IppStream bs prev) : ippOk bs prev s.depth :=
  s.hypHead

end IppStream

/-- Proof-carrying `infinite_bool bs : IppStream (Erased.mk bs) (Erased.mk none)`
(`main.tex:1256`). -/
noncomputable def infiniteBoolIpp (bs : Stream' Bool) :
    IppStream (Erased.mk bs) (Erased.mk none) := by
  classical
  let hex := infinite_pigeonhole_stream bs
  let s := Classical.choose hex
  have hs := Classical.choose_spec hex
  refine ⟨s, by simp [ippOk], fun n ↦ ?_⟩
  rw [ippOk_some_iff]
  exact ⟨(hs n).2, (hs n).1⟩

/-- Exact equivalence between inhabitation of `IppStream (Erased.mk bs) (Erased.mk none)` and
Theorem 1 (`thm:infinite-stream-pigeons`, `main.tex:1209-1256`). -/
theorem nonempty_ippStream_iff (bs : Stream' Bool) :
    Nonempty (IppStream (Erased.mk bs) (Erased.mk none)) ↔
      ∃ s : Stream' ℕ, ∀ n : ℕ,
        s.get n < s.get (n + 1) ∧ bs.get (s.get (n + 1)) = bs.get (s.get n) := by
  constructor
  · rintro ⟨st⟩
    refine ⟨st.indices, fun n ↦ ?_⟩
    have h := (ippOk_some_iff bs (st.indices.get n) (st.indices.get (n + 1))).mp (st.hypStep n)
    exact ⟨h.2, h.1⟩
  · rintro ⟨s, hs⟩
    refine ⟨⟨s, by simp [ippOk], fun n ↦ ?_⟩⟩
    rw [ippOk_some_iff]
    exact ⟨(hs n).2, (hs n).1⟩

/-! ### Section 5: Bundled Growing Streams and Escardó–Oliva Formulations -/

/-- Step invariant for `BundledStream` (`main.tex:1344`). -/
def bundledOk (prev : Option ℕ) (depth : ℕ) : Prop :=
  match prev with
  | none => True
  | some p => p < depth

/-- Bundled strictly-increasing stream parameterized by the previous index
(`bundled_stream`, `main.tex:1341-1346`). -/
@[ext]
structure BundledStream (prev : Option ℕ) : Type where
  /-- Underlying stream of natural numbers. -/
  indices : Stream' ℕ
  /-- Head comparison with `prev`. -/
  hypHead : bundledOk prev indices.head
  /-- Strict increase between consecutive elements. -/
  hypStep : ∀ n : ℕ, indices.get n < indices.get (n + 1)

namespace BundledStream

/-- Head element of a `BundledStream` (`depth`, `main.tex:1342`). -/
def depth {prev : Option ℕ} (s : BundledStream prev) : ℕ := s.indices.head

/-- Tail of a `BundledStream`, parameterized by `some s.depth` (`rest`, `main.tex:1343`). -/
def rest {prev : Option ℕ} (s : BundledStream prev) : BundledStream (some s.depth) where
  indices := s.indices.tail
  hypHead := s.hypStep 0
  hypStep n := s.hypStep (n + 1)

/-- Invariant proof at the head (`hyp`, `main.tex:1344`). -/
theorem hyp {prev : Option ℕ} (s : BundledStream prev) : bundledOk prev s.depth :=
  s.hypHead

end BundledStream

/-- Concrete non-degenerate inhabitant of `BundledStream none` (`main.tex:1346`). -/
def bundledStreamCountUp : BundledStream none where
  indices := countUp 0
  hypHead := trivial
  hypStep n := by simp

/-- Equivalence between `BundledStream none` and external strict-increase specification
(`main.tex:1335-1346`). -/
theorem nonempty_bundledStream_iff :
    Nonempty (BundledStream none) ↔ ∃ f : ℕ → ℕ, ∀ n : ℕ, f n < f (n + 1) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.indices, s.hypStep⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨f, trivial, hf⟩⟩

/-- Generalized `R`-negation `¬_R A := A → R` (`main.tex:1297-1298`). -/
abbrev NegR (R : Sort u) (A : Sort v) : Sort (imax v u) := A → R

/-- Constructive simplification of double negation for decidable Boolean equality
(footnote 4, `main.tex:1298-1299`). -/
theorem bool_eq_doubleNeg_iff (b₁ b₂ : Bool) : ¬¬ (b₁ = b₂) ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp

/-- Escardó–Oliva double-negated Infinite Pigeonhole Principle (`main.tex:1301-1302`). -/
theorem escardo_oliva_ipp_doubleNeg (f : ℕ → Bool) :
    ¬¬ ∃ b : Bool, ∃ g : ℕ → ℕ, ∀ n : ℕ, g n < g (n + 1) ∧ f (g n) = b :=
  fun h ↦ h (ippGlobal_holds f)

/-- Escardó–Oliva generalized `R`-negation formulation (footnote 4, `main.tex:1295-1299`). -/
theorem escardo_oliva_ipp_negR {R : Prop} (f : ℕ → Bool) :
    NegR R (NegR R (∃ b : Bool, ∃ g : ℕ → ℕ,
      ∀ n : ℕ, g n < g (n + 1) ∧ NegR R (NegR R (f (g n) = b)))) := by
  intro k
  apply k
  rcases ippGlobal_holds f with ⟨b, g, hg⟩
  exact ⟨b, g, fun n ↦ ⟨(hg n).1, fun hne ↦ hne (hg n).2⟩⟩

/-- Direct-style Escardó–Oliva asymmetric dichotomy (`main.tex:1304-1322, 1354-1359`):
fixing `b₀ : Bool`, either `b₀` occurs infinitely often (yielding the full no-holes subsequence of
all occurrences of `b₀`), or after a last occurrence of `b₀` the stream becomes constantly `!b₀`
(yielding the trailing consecutive subsequence `k ↦ N + k`). -/
theorem escardo_oliva_direct_asymmetric (bs : ℕ → Bool) (b₀ : Bool) :
    (∃ g : ℕ → ℕ, ∀ n : ℕ,
      g n < g (n + 1) ∧ bs (g n) = b₀ ∧
        ∀ n' : ℕ, (n' < g 0 ∨ (g n < n' ∧ n' < g (n + 1))) → bs n' ≠ b₀) ∨
    (∃ N : ℕ, (∀ k : ℕ, bs (N + k) = !b₀) ∧ (N = 0 ∨ bs (N - 1) = b₀)) := by
  classical
  by_cases hA : ∃ n : ℕ, ∀ n' : ℕ, n ≤ n' → bs n' ≠ b₀
  · right
    let N := Nat.find hA
    have hN : ∀ n' : ℕ, N ≤ n' → bs n' ≠ b₀ := Nat.find_spec hA
    refine ⟨N, ?_, ?_⟩
    · intro k
      have hne := hN (N + k) (Nat.le_add_right N k)
      cases hb : bs (N + k) <;> cases b₀ <;> simp_all
    · cases hNeq : N with
      | zero => exact Or.inl rfl
      | succ m =>
        right
        by_contra hne
        have hm : ∀ n' : ℕ, m ≤ n' → bs n' ≠ b₀ := by
          intro n' hn'
          rcases Nat.eq_or_lt_of_le hn' with rfl | hlt
          · exact hne
          · exact hN n' (by omega)
        exact Nat.find_min hA (show m < Nat.find hA by omega) hm
  · left
    have hinf : ∀ n : ℕ, ∃ n' : ℕ, n ≤ n' ∧ bs n' = b₀ := by
      intro n
      by_contra hnone
      apply hA
      exact ⟨n, fun n' hn' hEq ↦ hnone ⟨n', hn', hEq⟩⟩
    have hsym : ∀ n : ℕ, ∃ n' : ℕ,
        n ≤ n' ∧ bs n' = b₀ ∧ ∀ n'' : ℕ, n ≤ n'' ∧ n'' < n' → bs n'' ≠ b₀ := by
      intro n
      let n' := Nat.find (hinf n)
      have hspec := Nat.find_spec (hinf n)
      exact ⟨n', hspec.1, hspec.2, fun n'' ⟨hn'', hlt⟩ hEq ↦
        Nat.find_min (hinf n) hlt ⟨hn'', hEq⟩⟩
    choose next hnext using hsym
    let g : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
    refine ⟨g, fun n ↦ ?_⟩
    have hgn : bs (g n) = b₀ := by
      cases n with
      | zero => exact (hnext 0).2.1
      | succ k => exact (hnext (g k + 1)).2.1
    have hstep : g n < g (n + 1) := by
      change g n < next (g n + 1)
      have hle := (hnext (g n + 1)).1
      omega
    refine ⟨hstep, hgn, fun n' hrange ↦ ?_⟩
    rcases hrange with hlt0 | ⟨hlt1, hlt2⟩
    · exact (hnext 0).2.2 n' ⟨Nat.zero_le n', hlt0⟩
    · exact (hnext (g n + 1)).2.2 n' ⟨by omega, hlt2⟩

/-! ### Section 7: Eventually Constant Specification vs. General IPP -/

/-- `IPPEventuallyConstant` implies `IPPGlobal` (`main.tex:1675-1676`). -/
theorem ippEventuallyConstant_imp_ippGlobal {f : ℕ → Bool} (h : IPPEventuallyConstant f) :
    IPPGlobal f := by
  rcases h with ⟨b, g, hg⟩
  exact ⟨b, g, fun n ↦ ⟨by have := (hg n).1; omega, (hg n).2⟩⟩

/-- Exact characterization of `IPPEventuallyConstant`: `f` is constant from some index `N`
onward. -/
theorem ippEventuallyConstant_iff (f : ℕ → Bool) :
    IPPEventuallyConstant f ↔ ∃ b : Bool, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f k = b := by
  constructor
  · rintro ⟨b, g, hg⟩
    have hlin : ∀ n : ℕ, g n = g 0 + n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep := (hg k).1
        omega
    refine ⟨b, g 0, fun k hk ↦ ?_⟩
    have hEq : g (k - g 0) = k := by rw [hlin]; omega
    rw [← hEq]
    exact (hg (k - g 0)).2
  · rintro ⟨b, N, hN⟩
    exact ⟨b, fun n ↦ N + n, fun n ↦ ⟨by dsimp; omega, hN (N + n) (Nat.le_add_right N n)⟩⟩

/-- Separation witness: `alternate` satisfies `IPPGlobal` (and all five equivalent IPP
formulations) but does NOT satisfy `IPPEventuallyConstant` (`main.tex:1675-1676`). -/
theorem not_ippEventuallyConstant_alternate : ¬ IPPEventuallyConstant alternate.get := by
  rw [ippEventuallyConstant_iff]
  rintro ⟨b, N, hN⟩
  have h1 := hN (2 * N) (by omega)
  have h2 := hN (2 * N + 1) (by omega)
  have hev : alternate.get (2 * N) = true := by rw [get_alternate]; simp
  have hodd : alternate.get (2 * N + 1) = false := by rw [get_alternate]; simp
  rw [hev] at h1
  rw [hodd] at h2
  exact Bool.noConfusion (h1.trans h2.symm)

/-- Concrete positive witness: `paperTestStream` satisfies `IPPEventuallyConstant` (with `b = true`
from index `5` onward). -/
theorem ippEventuallyConstant_paperTestStream : IPPEventuallyConstant paperTestStream.get := by
  rw [ippEventuallyConstant_iff]
  refine ⟨true, 5, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : paperTestStream.get (5 + m) = alwaysTrue.get m := by
    rw [paperTestStream, append_eq_appendStream', Nat.add_comm]
    rfl
  rw [h, get_alwaysTrue]

end Papers.arxiv_2603_04006
