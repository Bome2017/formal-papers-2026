module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Lee Condrey, "Finite Configurations Cannot Generate a Constant Trace in Rule 30",
arXiv:2609.09431, https://arxiv.org/abs/2609.09431. Original paper copyright (c) 2026 David Lee
Condrey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_09431.FiniteSupport
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sharp Finite Horizons and Exact Extremizer Counts

This module formalizes Section 4 and Appendix A of
`zero-tail-note.tex`: the sharp finite horizons and exact
extremizer counts for bounded-support configurations in Rule 30.

For each support radius `w ≥ 1`:
- Let `𝒮_w = {x ≠ 0 | supp(x) ⊆ [-w, w], x_0 = false}` and let
  `H_0(x) = max {h | ∀ t ≤ h, Tr(x)_t = false}` (for `x ∈ 𝒮_w`). Then
  `max_{x ∈ 𝒮_w} H_0(x) = 2 * ⌈w / 2⌉` (`leastOddGt w - 1`) and
  `#{x ∈ 𝒮_w | H_0(x) = 2 * ⌈w / 2⌉} = 2^w - 1` (Theorem `\ref{thm:horizon}`).
- Let `𝒯_w = {x | supp(x) ⊆ [-w, w], x_0 = true}` and let
  `H_1(x) = max {h | ∀ t ≤ h, Tr(x)_t = true}` (for `x ∈ 𝒯_w`). Letting `q` be the least even
  integer strictly greater than `w` (`leastEvenGt w`), `max_{x ∈ 𝒯_w} H_1(x) = q - 1`
  (`2 * ⌊w / 2⌋ + 1`) and `#{x ∈ 𝒯_w | H_1(x) = q - 1} = 2^w` (Theorem `\ref{thm:onehorizon}`).
- Over all nonzero `x` with `supp(x) ⊆ [-w, w]`, the longest constant prefix of `Tr(x)` has
  length `H(x) + 1 ≤ w + 2`, attained by exactly `2^w` configurations when `w` is even and
  `2^w - 1` configurations when `w` is odd (Corollary `\ref{cor:bothhorizon}`).

## Main declarations

* `Dynamics.Rule30.SuppInRadius`: predicate `supp x ⊆ Set.Icc (-w) w`.
* `Dynamics.Rule30.zeroRadiusSet`, `Dynamics.Rule30.oneRadiusSet`,
  `Dynamics.Rule30.nonzeroRadiusSet`: the sets `𝒮_w`, `𝒯_w`, and `𝒮_w ∪ 𝒯_w`.
* `Dynamics.Rule30.leastOddGt`, `Dynamics.Rule30.leastEvenGt`: the least odd (resp. even) natural
  number strictly greater than `w`, together with `leastOddGt_spec`, `leastEvenGt_spec`, and
  exact parity formulas.
* `Dynamics.Rule30.constHorizon`, `Dynamics.Rule30.constPrefixLen`: the maximum matching index
  `H(x) = max {h | ∀ t ≤ h, Tr(x)_t = x 0}` and prefix length `H(x) + 1`, with exact
  characterizations on nonzero finite-support configurations.
* `Dynamics.Rule30.zeroRightWordExt`, `Dynamics.Rule30.zeroHorizonExtremizer`,
  `Dynamics.Rule30.oneRightWordExt`, `Dynamics.Rule30.oneHorizonExtremizer`: explicit
  parametrizations of the `2^w - 1` zero-center extremizers and `2^w` one-center extremizers by
  positive right-half words `Fin w → Bool`.
* `Dynamics.Rule30.sharp_zero_horizon`: Theorem `\ref{thm:horizon}`.
* `Dynamics.Rule30.sharp_one_horizon`: Theorem `\ref{thm:onehorizon}`.
* `Dynamics.Rule30.sharp_both_horizon`: Corollary `\ref{cor:bothhorizon}`.
* `Dynamics.Rule30.appendix_table_values`: verified reproduction of the Appendix A numerical audit
  table for `w = 1, ..., 7`.

## Source correspondence

Corresponds to `zero-tail-note.tex`, Section 4 and Appendix A:

- Equation `\eqref{eq:horizon}` (lines 346–355): `Dynamics.Rule30.zeroRadiusSet`,
  `Dynamics.Rule30.constHorizon`, `Dynamics.Rule30.constPrefixLen`,
  `Dynamics.Rule30.constHorizon_spec`.
- Theorem `\label{thm:horizon}` (equation `\eqref{eq:sharp}`, lines 357–383):
  `Dynamics.Rule30.constHorizon_le_of_mem_zeroRadiusSet`,
  `Dynamics.Rule30.zeroHorizonExtremizer_mem_and_horizon`,
  `Dynamics.Rule30.mem_zeroHorizonExtremizers_iff`,
  `Dynamics.Rule30.sharp_zero_horizon`.
- Theorem `\label{thm:onehorizon}` (equation `\eqref{eq:sharpone}`, lines 390–413):
  `Dynamics.Rule30.oneRadiusSet`, `Dynamics.Rule30.constHorizon_le_of_mem_oneRadiusSet`,
  `Dynamics.Rule30.oneHorizonExtremizer_mem_and_horizon`,
  `Dynamics.Rule30.mem_oneHorizonExtremizers_iff`,
  `Dynamics.Rule30.sharp_one_horizon`.
- Corollary `\label{cor:bothhorizon}` (lines 418–431):
  `Dynamics.Rule30.sharp_both_horizon`.
- Appendix `\label{app:repro}` audit table for `w = 1, ..., 7` (lines 465–486):
  `Dynamics.Rule30.appendix_table_values`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Dynamics.Rule30

/-! ### Bounded-support sets and parity threshold depths -/

/-- Predicate stating that `supp(x) ⊆ [-w, w]`. -/
def SuppInRadius (w : ℕ) (x : ℤ → Bool) : Prop :=
  supp x ⊆ Set.Icc (-(w : ℤ)) (w : ℤ)

/-- Definitional expansion of `SuppInRadius`. -/
theorem suppInRadius_def (w : ℕ) (x : ℤ → Bool) :
    SuppInRadius w x ↔ supp x ⊆ Set.Icc (-(w : ℤ)) (w : ℤ) := Iff.rfl

/-- Characterization of `SuppInRadius w x`. -/
@[simp, grind =]
theorem suppInRadius_iff (w : ℕ) (x : ℤ → Bool) :
    SuppInRadius w x ↔ ∀ i : ℤ, x i = true → -(w : ℤ) ≤ i ∧ i ≤ (w : ℤ) := Iff.rfl

/-- Any configuration with `SuppInRadius w x` has `x i = false` outside `[-w, w]`. -/
theorem apply_eq_false_of_suppInRadius {w : ℕ} {x : ℤ → Bool} (hx : SuppInRadius w x)
    {i : ℤ} (hi : i < -(w : ℤ) ∨ (w : ℤ) < i) : x i = false := by
  by_contra h
  have htrue : x i = true := by cases hval : x i <;> simp_all
  have hbd : -(w : ℤ) ≤ i ∧ i ≤ (w : ℤ) := (suppInRadius_iff w x).mp hx i htrue
  omega

/-- Every configuration with `SuppInRadius w x` has finite support. -/
theorem isFiniteSupport_of_suppInRadius {w : ℕ} {x : ℤ → Bool} (hx : SuppInRadius w x) :
    IsFiniteSupport x :=
  (Set.finite_Icc (-(w : ℤ)) (w : ℤ)).subset hx

/-- The set `𝒮_w = {x ≠ 0 | supp(x) ⊆ [-w, w], x_0 = false}`. -/
def zeroRadiusSet (w : ℕ) : Set (ℤ → Bool) :=
  {x : ℤ → Bool | x ≠ zeroConfig ∧ SuppInRadius w x ∧ x 0 = false}

/-- Definitional expansion of `zeroRadiusSet`. -/
theorem zeroRadiusSet_def (w : ℕ) :
    zeroRadiusSet w = {x : ℤ → Bool | x ≠ zeroConfig ∧ SuppInRadius w x ∧ x 0 = false} := rfl

/-- Membership characterization for `zeroRadiusSet`. -/
@[simp, grind =]
theorem mem_zeroRadiusSet_iff (w : ℕ) (x : ℤ → Bool) :
    x ∈ zeroRadiusSet w ↔ x ≠ zeroConfig ∧ SuppInRadius w x ∧ x 0 = false := Iff.rfl

/-- The set `𝒯_w = {x | supp(x) ⊆ [-w, w], x_0 = true}`. -/
def oneRadiusSet (w : ℕ) : Set (ℤ → Bool) :=
  {x : ℤ → Bool | SuppInRadius w x ∧ x 0 = true}

/-- Definitional expansion of `oneRadiusSet`. -/
theorem oneRadiusSet_def (w : ℕ) :
    oneRadiusSet w = {x : ℤ → Bool | SuppInRadius w x ∧ x 0 = true} := rfl

/-- Membership characterization for `oneRadiusSet`. -/
@[simp, grind =]
theorem mem_oneRadiusSet_iff (w : ℕ) (x : ℤ → Bool) :
    x ∈ oneRadiusSet w ↔ SuppInRadius w x ∧ x 0 = true := Iff.rfl

/-- Every member of `𝒯_w` is nonzero (since `x 0 = true`). -/
theorem ne_zeroConfig_of_mem_oneRadiusSet {w : ℕ} {x : ℤ → Bool} (hx : x ∈ oneRadiusSet w) :
    x ≠ zeroConfig := by
  intro h
  have h0 := congrFun h 0
  rw [hx.2, zeroConfig_apply] at h0
  exact Bool.false_ne_true h0.symm

/-- The set of all nonzero configurations supported in `[-w, w]`. -/
def nonzeroRadiusSet (w : ℕ) : Set (ℤ → Bool) :=
  {x : ℤ → Bool | x ≠ zeroConfig ∧ SuppInRadius w x}

/-- Definitional expansion of `nonzeroRadiusSet`. -/
theorem nonzeroRadiusSet_def (w : ℕ) :
    nonzeroRadiusSet w = {x : ℤ → Bool | x ≠ zeroConfig ∧ SuppInRadius w x} := rfl

/-- Membership characterization for `nonzeroRadiusSet`. -/
@[simp, grind =]
theorem mem_nonzeroRadiusSet_iff (w : ℕ) (x : ℤ → Bool) :
    x ∈ nonzeroRadiusSet w ↔ x ≠ zeroConfig ∧ SuppInRadius w x := Iff.rfl

/-- `nonzeroRadiusSet w` is the union of `zeroRadiusSet w` and `oneRadiusSet w`. -/
theorem nonzeroRadiusSet_eq_union (w : ℕ) :
    nonzeroRadiusSet w = zeroRadiusSet w ∪ oneRadiusSet w := by
  ext x
  simp only [mem_nonzeroRadiusSet_iff, Set.mem_union, mem_zeroRadiusSet_iff, mem_oneRadiusSet_iff]
  constructor
  · rintro ⟨hne, hsupp⟩
    by_cases hx0 : x 0 = false
    · exact Or.inl ⟨hne, hsupp, hx0⟩
    · have htrue : x 0 = true := by cases hval : x 0 <;> simp_all
      exact Or.inr ⟨hsupp, htrue⟩
  · rintro (⟨hne, hsupp, _⟩ | ⟨hsupp, hx0⟩)
    · exact ⟨hne, hsupp⟩
    · exact ⟨ne_zeroConfig_of_mem_oneRadiusSet ⟨hsupp, hx0⟩, hsupp⟩

/-- The least odd natural number strictly greater than `w`: `2 * ⌈w / 2⌉ + 1`. -/
def leastOddGt (w : ℕ) : ℕ :=
  2 * ((w + 1) / 2) + 1

/-- Definitional expansion of `leastOddGt`. -/
theorem leastOddGt_def (w : ℕ) : leastOddGt w = 2 * ((w + 1) / 2) + 1 := rfl

/-- `leastOddGt w` is the least odd natural number strictly greater than `w`. -/
theorem leastOddGt_spec (w : ℕ) :
    w < leastOddGt w ∧ Odd (leastOddGt w) ∧ ∀ n : ℕ, w < n → Odd n → leastOddGt w ≤ n := by
  refine ⟨by rw [leastOddGt_def]; omega, ⟨(w + 1) / 2, rfl⟩, fun n hwn ⟨k, hk⟩ ↦ ?_⟩
  rw [leastOddGt_def]
  omega

/-- `leastOddGt w - 1 = 2 * ((w + 1) / 2)` (which equals `2 ⌈w / 2⌉`). -/
theorem leastOddGt_sub_one (w : ℕ) : leastOddGt w - 1 = 2 * ((w + 1) / 2) := by
  rw [leastOddGt_def]; omega

/-- `leastOddGt w - 1 = w` for even `w`. -/
theorem leastOddGt_sub_one_of_even {w : ℕ} (hw : Even w) : leastOddGt w - 1 = w := by
  obtain ⟨k, hk⟩ := hw
  rw [leastOddGt_sub_one]; omega

/-- `leastOddGt w - 1 = w + 1` for odd `w`. -/
theorem leastOddGt_sub_one_of_odd {w : ℕ} (hw : Odd w) : leastOddGt w - 1 = w + 1 := by
  obtain ⟨k, hk⟩ := hw
  rw [leastOddGt_sub_one]; omega

/-- The least even natural number strictly greater than `w`: `2 * ⌊w / 2⌋ + 2`. -/
def leastEvenGt (w : ℕ) : ℕ :=
  2 * (w / 2) + 2

/-- Definitional expansion of `leastEvenGt`. -/
theorem leastEvenGt_def (w : ℕ) : leastEvenGt w = 2 * (w / 2) + 2 := rfl

/-- `leastEvenGt w` is the least even natural number strictly greater than `w`. -/
theorem leastEvenGt_spec (w : ℕ) :
    w < leastEvenGt w ∧ Even (leastEvenGt w) ∧ ∀ n : ℕ, w < n → Even n → leastEvenGt w ≤ n := by
  refine ⟨by rw [leastEvenGt_def]; omega, ⟨w / 2 + 1, by rw [leastEvenGt_def]; omega⟩,
    fun n hwn ⟨k, hk⟩ ↦ ?_⟩
  rw [leastEvenGt_def]
  omega

/-- `leastEvenGt w - 1 = 2 * (w / 2) + 1` (which equals `2 ⌊w / 2⌋ + 1`). -/
theorem leastEvenGt_sub_one (w : ℕ) : leastEvenGt w - 1 = 2 * (w / 2) + 1 := by
  rw [leastEvenGt_def]; omega

/-- `leastEvenGt w - 1 = w + 1` for even `w`. -/
theorem leastEvenGt_sub_one_of_even {w : ℕ} (hw : Even w) : leastEvenGt w - 1 = w + 1 := by
  obtain ⟨k, hk⟩ := hw
  rw [leastEvenGt_sub_one]; omega

/-- `leastEvenGt w - 1 = w` for odd `w`. -/
theorem leastEvenGt_sub_one_of_odd {w : ℕ} (hw : Odd w) : leastEvenGt w - 1 = w := by
  obtain ⟨k, hk⟩ := hw
  rw [leastEvenGt_sub_one]; omega

/-! ### Constant-trace horizon `H(x)` and prefix length `H(x) + 1` -/

/-- Every nonzero finite-support configuration has a time `t` at which `trace x t ≠ x 0`. -/
theorem exists_trace_ne_initial {x : ℤ → Bool} (hfin : IsFiniteSupport x)
    (hne : x ≠ zeroConfig) : ∃ t : ℕ, trace x t ≠ x 0 := by
  by_contra h
  push Not at h
  exact not_eventually_constant_column hfin hne 0 (x 0) 0 fun t _ ↦ h t

/-- The constant-trace horizon `H(x) = max {h | ∀ t ≤ h, Tr(x)_t = x_0}` (defaulting to `0` when
no escape time exists; on nonzero finite-support configurations an escape time always exists and
`constHorizon_spec` gives the exact maximum). -/
noncomputable def constHorizon (x : ℤ → Bool) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, trace x t ≠ x 0 then Nat.find h - 1 else 0

/-- The length of the longest constant prefix of `Tr(x)`, namely `H(x) + 1`. -/
noncomputable def constPrefixLen (x : ℤ → Bool) : ℕ :=
  constHorizon x + 1

/-- Definitional expansion of `constPrefixLen`. -/
theorem constPrefixLen_def (x : ℤ → Bool) : constPrefixLen x = constHorizon x + 1 := rfl

/-- Exact maximum characterization of `constHorizon x` for any nonzero finite-support
configuration `x`: `Tr(x)_t = x_0` for all `0 ≤ t ≤ constHorizon x`, and
`Tr(x)_{constHorizon x + 1} ≠ x_0`. -/
theorem constHorizon_spec {x : ℤ → Bool} (hfin : IsFiniteSupport x) (hne : x ≠ zeroConfig) :
    (∀ t : ℕ, t ≤ constHorizon x → trace x t = x 0) ∧
      trace x (constHorizon x + 1) ≠ x 0 := by
  classical
  have hex : ∃ t : ℕ, trace x t ≠ x 0 := exists_trace_ne_initial hfin hne
  have hdef : constHorizon x = Nat.find hex - 1 := by
    simp only [constHorizon, dite_eq_left hex]
  have hpos : 0 < Nat.find hex := by
    by_contra h0
    have hfz : Nat.find hex = 0 := by omega
    have hspec := Nat.find_spec hex
    rw [hfz, trace_apply] at hspec
    exact hspec rfl
  rw [hdef]
  constructor
  · intro t ht
    by_contra hne_t
    exact Nat.find_min hex (by omega) hne_t
  · have hsucc : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [hsucc]
    exact Nat.find_spec hex

/-- Characterization of `h ≤ constHorizon x` for nonzero finite-support `x`. -/
theorem le_constHorizon_iff {x : ℤ → Bool} (hfin : IsFiniteSupport x) (hne : x ≠ zeroConfig)
    (h : ℕ) : h ≤ constHorizon x ↔ ∀ t : ℕ, t ≤ h → trace x t = x 0 := by
  obtain ⟨hle, hne_succ⟩ := constHorizon_spec hfin hne
  constructor
  · intro hle' t ht
    exact hle t (le_trans ht hle')
  · intro hall
    by_contra hlt
    have hge : constHorizon x + 1 ≤ h := by omega
    exact hne_succ (hall (constHorizon x + 1) hge)

/-- Characterization of `constHorizon x = h` for nonzero finite-support `x`. -/
theorem constHorizon_eq_iff {x : ℤ → Bool} (hfin : IsFiniteSupport x) (hne : x ≠ zeroConfig)
    (h : ℕ) :
    constHorizon x = h ↔
      (∀ t : ℕ, t ≤ h → trace x t = x 0) ∧ trace x (h + 1) ≠ x 0 := by
  constructor
  · rintro rfl
    exact constHorizon_spec hfin hne
  · rintro ⟨hall, hne_succ⟩
    have h1 : h ≤ constHorizon x := (le_constHorizon_iff hfin hne h).mpr hall
    have h2 : constHorizon x ≤ h := by
      by_contra hgt
      have hle : h + 1 ≤ constHorizon x := by omega
      exact hne_succ ((constHorizon_spec hfin hne).1 (h + 1) hle)
    omega

/-! ### Sharp finite horizon for zero initial center -/

/-- The positive right-half extension of a word `u : Fin w → Bool` with `R_0 = false`. -/
def zeroRightWordExt (w : ℕ) (u : Fin w → Bool) (j : ℕ) : Bool :=
  if h : 1 ≤ j ∧ j ≤ w then u ⟨j - 1, by omega⟩ else false

/-- `zeroRightWordExt w u 0 = false`. -/
@[simp]
theorem zeroRightWordExt_zero (w : ℕ) (u : Fin w → Bool) :
    zeroRightWordExt w u 0 = false := by
  simp [zeroRightWordExt]

/-- The zero-center extremizer associated to a positive right word `u : Fin w → Bool`: sets
`R_j = u ⟨j - 1, _⟩` for `1 ≤ j ≤ w`, installs `zeroFiberLeft` through left depth `w`, and zeroes
all other cells. -/
def zeroHorizonExtremizer (w : ℕ) (u : Fin w → Bool) (i : ℤ) : Bool :=
  if -(w : ℤ) ≤ i ∧ i ≤ (w : ℤ) then
    zeroFiberCompletion (zeroRightWordExt w u) i
  else false

/-- Definitional expansion of `zeroHorizonExtremizer`. -/
theorem zeroHorizonExtremizer_def (w : ℕ) (u : Fin w → Bool) (i : ℤ) :
    zeroHorizonExtremizer w u i =
      if -(w : ℤ) ≤ i ∧ i ≤ (w : ℤ) then
        zeroFiberCompletion (zeroRightWordExt w u) i
      else false := rfl

private lemma zeroHorizonExtremizer_right_eq (w : ℕ) (u : Fin w → Bool) (j : Fin w) :
    zeroHorizonExtremizer w u ((j.1 + 1 : ℕ) : ℤ) = u j := by
  rw [zeroHorizonExtremizer_def]
  have hbd : -(w : ℤ) ≤ ((j.1 + 1 : ℕ) : ℤ) ∧ ((j.1 + 1 : ℕ) : ℤ) ≤ (w : ℤ) := by omega
  rw [ite_eq_left hbd]
  have hrc := rightCoord_zeroFiberCompletion (zeroRightWordExt w u) (j.1 + 1)
  simp only [rightCoord_apply] at hrc
  rw [hrc, zeroRightWordExt]
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ w := ⟨by omega, j.2⟩
  rw [dite_eq_left hj]
  rfl

/-- `zeroHorizonExtremizer w` is injective on `Fin w → Bool`. -/
theorem injective_zeroHorizonExtremizer (w : ℕ) :
    Function.Injective (zeroHorizonExtremizer w) := by
  intro u₁ u₂ h
  funext j
  have hj := congrFun h ((j.1 + 1 : ℕ) : ℤ)
  rwa [zeroHorizonExtremizer_right_eq, zeroHorizonExtremizer_right_eq] at hj

/-- Zero-center horizon upper bound: every `x ∈ 𝒮_w` satisfies
`H(x) ≤ 2 * ⌈w / 2⌉ = leastOddGt w - 1`. -/
theorem constHorizon_le_of_mem_zeroRadiusSet {w : ℕ} {x : ℤ → Bool}
    (hx : x ∈ zeroRadiusSet w) :
    constHorizon x ≤ leastOddGt w - 1 := by
  obtain ⟨hne, hsupp, hx0⟩ := hx
  have hfin : IsFiniteSupport x := isFiniteSupport_of_suppInRadius hsupp
  set q := leastOddGt w
  have hq_gt : w < q := (leastOddGt_spec w).1
  have hq_odd : Odd q := (leastOddGt_spec w).2.1
  by_contra hgt
  have hq_le : q ≤ constHorizon x := by omega
  have hall : ∀ t : ℕ, t ≤ q → trace x t = false := by
    intro t ht
    have h := (constHorizon_spec hfin hne).1 t (le_trans ht hq_le)
    rwa [hx0] at h
  by_cases hpos : ∃ j : ℕ, 1 ≤ j ∧ rightCoord x j = true
  · obtain ⟨j₀, hj₀1, hj₀true⟩ := hpos
    have hj₀le : j₀ ≤ w := by
      have hbd : -(w : ℤ) ≤ (j₀ : ℤ) ∧ (j₀ : ℤ) ≤ (w : ℤ) :=
        (suppInRadius_iff w x).mp hsupp (j₀ : ℤ) hj₀true
      omega
    have hR0 : rightCoord x 0 = false := hx0
    have hcomp_right : ∀ i : ℤ, 0 ≤ i → x i = zeroFiberCompletion (rightCoord x) i := by
      intro i hi
      have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
      rw [zeroFiberCompletion_def, ite_eq_left hi, rightCoord_apply, hcast]
    have hcomp_tr : ∀ t : ℕ, t ≤ q → trace x t = trace (zeroFiberCompletion (rightCoord x)) t :=
      fun t ht ↦ by rw [hall t ht, trace_zeroFiberCompletion hR0 t]
    have hagree := eq_on_Ici_neg_of_trace_eq_prefix hcomp_right hcomp_tr (-(q : ℤ)) le_rfl
    have hleft_false : x (-(q : ℤ)) = false :=
      apply_eq_false_of_suppInRadius hsupp (Or.inl (by omega))
    have hleft_true : zeroFiberCompletion (rightCoord x) (-(q : ℤ)) = true := by
      obtain ⟨k, hk⟩ := hq_odd
      have hL := leftCoord_zeroFiberCompletion hR0 q
      simp only [leftCoord_apply] at hL
      rw [hL, hk, zeroFiberLeft_odd, prefixOr_eq_true_iff]
      exact ⟨j₀, hj₀1, by omega, hj₀true⟩
    rw [hleft_false, hleft_true] at hagree
    exact Bool.false_ne_true hagree
  · push Not at hpos
    have hright_zero : ∀ i : ℤ, 0 ≤ i → x i = zeroConfig i := by
      intro i hi
      rw [zeroConfig_apply]
      by_cases hi0 : i = 0
      · subst hi0; exact hx0
      · have hne_t := hpos i.toNat (by omega)
        have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
        simp only [rightCoord_apply, hcast] at hne_t
        cases hval : x i <;> simp_all
    have htr_zero : ∀ t : ℕ, t ≤ w → trace x t = trace zeroConfig t := by
      intro t ht
      rw [hall t (by omega), trace_zeroConfig]
    have hagree := eq_on_Ici_neg_of_trace_eq_prefix hright_zero htr_zero
    apply hne
    funext i
    by_cases hi : -(w : ℤ) ≤ i
    · exact hagree i hi
    · rw [apply_eq_false_of_suppInRadius hsupp (Or.inl (by omega)), zeroConfig_apply]

/-- Every nonzero right word `u : Fin w → Bool` yields an extremizer in `𝒮_w` with exact horizon
`leastOddGt w - 1 = 2 * ⌈w / 2⌉`. -/
theorem zeroHorizonExtremizer_mem_and_horizon {w : ℕ} {u : Fin w → Bool}
    (hu : u ≠ fun _ ↦ false) :
    zeroHorizonExtremizer w u ∈ zeroRadiusSet w ∧
      constHorizon (zeroHorizonExtremizer w u) = leastOddGt w - 1 := by
  let R := zeroRightWordExt w u
  have hR0 : R 0 = false := zeroRightWordExt_zero w u
  set q := leastOddGt w
  have hq_gt : w < q := (leastOddGt_spec w).1
  have hex_u : ∃ j : Fin w, u j = true := by
    by_contra h
    push Not at h
    apply hu
    funext j
    have hj := h j
    cases hval : u j <;> simp_all
  obtain ⟨j₀, hj₀⟩ := hex_u
  have hne : zeroHorizonExtremizer w u ≠ zeroConfig := by
    intro h
    have hval := congrFun h ((j₀.1 + 1 : ℕ) : ℤ)
    rw [zeroHorizonExtremizer_right_eq, hj₀, zeroConfig_apply] at hval
    exact Bool.false_ne_true hval.symm
  have hsupp : SuppInRadius w (zeroHorizonExtremizer w u) := by
    intro i hi
    rw [mem_supp_iff, zeroHorizonExtremizer_def] at hi
    by_contra hnot
    rw [Set.mem_Icc] at hnot
    rw [ite_eq_right hnot] at hi
    exact Bool.false_ne_true hi
  have hx0 : zeroHorizonExtremizer w u 0 = false := by
    rw [zeroHorizonExtremizer_def, ite_eq_left ⟨by omega, by omega⟩]
    have h0 := rightCoord_zeroFiberCompletion R 0
    simpa [rightCoord_apply, R, hR0] using h0
  have hx_mem : zeroHorizonExtremizer w u ∈ zeroRadiusSet w := ⟨hne, hsupp, hx0⟩
  have hfin : IsFiniteSupport (zeroHorizonExtremizer w u) := isFiniteSupport_of_suppInRadius hsupp
  have hagree_cone : ∀ j : ℤ, -((q - 1 : ℕ) : ℤ) ≤ j → j ≤ ((q - 1 : ℕ) : ℤ) →
      zeroHorizonExtremizer w u j = zeroFiberCompletion R j := by
    intro j hj1 hj2
    by_cases hbd : -(w : ℤ) ≤ j ∧ j ≤ (w : ℤ)
    · rw [zeroHorizonExtremizer_def, ite_eq_left hbd]
    · rw [zeroHorizonExtremizer_def, ite_eq_right hbd]
      by_cases hjpos : 0 ≤ j
      · have hjgt : w < j.toNat := by omega
        rw [zeroFiberCompletion_def, ite_eq_left hjpos]
        change false = zeroRightWordExt w u j.toNat
        rw [zeroRightWordExt, dite_eq_right (by omega)]
      · have hq_le : q - 1 ≤ w + 1 := by
          rw [leastOddGt_sub_one]; omega
        have hj_eq : j = -((w + 1 : ℕ) : ℤ) := by omega
        have hq_eq : q - 1 = w + 1 := by omega
        have hw_odd : w % 2 = 1 := by
          rw [leastOddGt_sub_one] at hq_eq; omega
        have heven : (w + 1) % 2 = 0 := by omega
        have hL := leftCoord_zeroFiberCompletion hR0 (w + 1)
        simp only [leftCoord_apply] at hL
        rw [hj_eq, hL, zeroFiberLeft_def, ite_eq_right (by omega : w + 1 ≠ 0),
          ite_eq_right (by omega : (w + 1) % 2 ≠ 1)]
        have hRw1 : R (w + 1) = false := by
          change zeroRightWordExt w u (w + 1) = false
          rw [zeroRightWordExt, dite_eq_right (by omega)]
        rw [hRw1]
        rfl
  have htr_le : ∀ t : ℕ, t ≤ q - 1 → trace (zeroHorizonExtremizer w u) t = false := by
    intro t ht
    have heq := trace_eq_of_eq_on_Icc (x := zeroHorizonExtremizer w u)
      (y := zeroFiberCompletion R) (t := t)
      fun j hj1 hj2 ↦ hagree_cone j (by omega) (by omega)
    rw [heq, trace_zeroFiberCompletion hR0 t]
  have hle_h : q - 1 ≤ constHorizon (zeroHorizonExtremizer w u) :=
    (le_constHorizon_iff hfin hne (q - 1)).mpr (by simpa [hx0] using htr_le)
  have hge_h : constHorizon (zeroHorizonExtremizer w u) ≤ q - 1 :=
    constHorizon_le_of_mem_zeroRadiusSet hx_mem
  exact ⟨hx_mem, le_antisymm hge_h hle_h⟩

/-- Every extremizer `x ∈ 𝒮_w` attaining `H(x) = leastOddGt w - 1` is of the form
`zeroHorizonExtremizer w u` for a unique nonzero word `u : Fin w → Bool`. -/
theorem mem_zeroHorizonExtremizers_iff {w : ℕ} (x : ℤ → Bool) :
    (x ∈ zeroRadiusSet w ∧ constHorizon x = leastOddGt w - 1) ↔
      ∃ u : Fin w → Bool, u ≠ (fun _ ↦ false) ∧ zeroHorizonExtremizer w u = x := by
  constructor
  · rintro ⟨hx_mem, hx_hor⟩
    obtain ⟨hne, hsupp, hx0⟩ := hx_mem
    have hfin : IsFiniteSupport x := isFiniteSupport_of_suppInRadius hsupp
    let u : Fin w → Bool := fun j ↦ x ((j.1 + 1 : ℕ) : ℤ)
    have hu_ne : u ≠ fun _ ↦ false := by
      intro hu0
      have hright_zero : ∀ i : ℤ, 0 ≤ i → x i = zeroConfig i := by
        intro i hi
        rw [zeroConfig_apply]
        by_cases hi0 : i = 0
        · subst hi0; exact hx0
        · by_cases hiw : i ≤ (w : ℤ)
          · have hlt : i.toNat - 1 < w := by omega
            have hu_val : x (((i.toNat - 1 + 1 : ℕ) : ℤ)) = false :=
              congrFun hu0 ⟨i.toNat - 1, hlt⟩
            have hcast : ((i.toNat - 1 + 1 : ℕ) : ℤ) = i := by omega
            rwa [hcast] at hu_val
          · exact apply_eq_false_of_suppInRadius hsupp (Or.inr (by omega))
      have htr_zero : ∀ t : ℕ, t ≤ w → trace x t = trace zeroConfig t := by
        intro t ht
        have hq_ge : w ≤ leastOddGt w - 1 := by
          have := (leastOddGt_spec w).1; omega
        have h := (constHorizon_spec hfin hne).1 t (by omega)
        rw [hx0] at h
        rw [h, trace_zeroConfig]
      have hagree := eq_on_Ici_neg_of_trace_eq_prefix hright_zero htr_zero
      apply hne
      funext i
      by_cases hi : -(w : ℤ) ≤ i
      · exact hagree i hi
      · rw [apply_eq_false_of_suppInRadius hsupp (Or.inl (by omega)), zeroConfig_apply]
    refine ⟨u, hu_ne, ?_⟩
    have hright_eq : ∀ i : ℤ, 0 ≤ i → zeroHorizonExtremizer w u i = x i := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [(zeroHorizonExtremizer_mem_and_horizon hu_ne).1.2.2, hx0]
      · by_cases hiw : i ≤ (w : ℤ)
        · have hlt : i.toNat - 1 < w := by omega
          have hcast : ((i.toNat - 1 + 1 : ℕ) : ℤ) = i := by omega
          have hr : zeroHorizonExtremizer w u ((i.toNat - 1 + 1 : ℕ) : ℤ) =
              x ((i.toNat - 1 + 1 : ℕ) : ℤ) :=
            zeroHorizonExtremizer_right_eq w u ⟨i.toNat - 1, hlt⟩
          rwa [hcast] at hr
        · rw [apply_eq_false_of_suppInRadius (zeroHorizonExtremizer_mem_and_horizon hu_ne).1.2.1
              (Or.inr (by omega)),
            apply_eq_false_of_suppInRadius hsupp (Or.inr (by omega))]
    have htr_eq : ∀ t : ℕ, t ≤ w → trace (zeroHorizonExtremizer w u) t = trace x t := by
      intro t ht
      have hq_ge : w ≤ leastOddGt w - 1 := by
        have := (leastOddGt_spec w).1; omega
      have h1 := (constHorizon_spec
        (isFiniteSupport_of_suppInRadius (zeroHorizonExtremizer_mem_and_horizon hu_ne).1.2.1)
        (zeroHorizonExtremizer_mem_and_horizon hu_ne).1.1).1 t
        (by rw [(zeroHorizonExtremizer_mem_and_horizon hu_ne).2]; omega)
      have h2 := (constHorizon_spec hfin hne).1 t (by rw [hx_hor]; omega)
      rw [(zeroHorizonExtremizer_mem_and_horizon hu_ne).1.2.2] at h1
      rw [hx0] at h2
      rw [h1, h2]
    have hagree := eq_on_Ici_neg_of_trace_eq_prefix hright_eq htr_eq
    funext i
    by_cases hi : -(w : ℤ) ≤ i
    · exact hagree i hi
    · rw [apply_eq_false_of_suppInRadius (zeroHorizonExtremizer_mem_and_horizon hu_ne).1.2.1
          (Or.inl (by omega)),
        apply_eq_false_of_suppInRadius hsupp (Or.inl (by omega))]
  · rintro ⟨u, hu, rfl⟩
    exact zeroHorizonExtremizer_mem_and_horizon hu

/-- Sharp finite horizon and exact extremizer count for zero initial center: for every `w ≥ 1`,
1. `constHorizon x ≤ 2 * ((w + 1) / 2)` (`2 ⌈w / 2⌉`) for all `x ∈ 𝒮_w`, and this bound is
   attained in `𝒮_w`;
2. `Nat.card {x ∈ 𝒮_w | constHorizon x = 2 * ((w + 1) / 2)} = 2^w - 1`. -/
theorem sharp_zero_horizon {w : ℕ} (hw : 1 ≤ w) :
    (∀ x ∈ zeroRadiusSet w, constHorizon x ≤ 2 * ((w + 1) / 2)) ∧
      (∃ x ∈ zeroRadiusSet w, constHorizon x = 2 * ((w + 1) / 2)) ∧
      Nat.card {x : ℤ → Bool | x ∈ zeroRadiusSet w ∧ constHorizon x = 2 * ((w + 1) / 2)} =
        2 ^ w - 1 := by
  have hsub : 2 * ((w + 1) / 2) = leastOddGt w - 1 := (leastOddGt_sub_one w).symm
  rw [hsub]
  refine ⟨fun x hx ↦ constHorizon_le_of_mem_zeroRadiusSet hx, ?_, ?_⟩
  · let u₁ : Fin w → Bool := fun _ ↦ true
    have hu₁ : u₁ ≠ fun _ ↦ false := by
      intro h
      have h0 := congrFun h ⟨0, by omega⟩
      exact Bool.false_ne_true h0.symm
    exact ⟨zeroHorizonExtremizer w u₁, zeroHorizonExtremizer_mem_and_horizon hu₁⟩
  · have hset :
        {x : ℤ → Bool | x ∈ zeroRadiusSet w ∧ constHorizon x = leastOddGt w - 1} =
          zeroHorizonExtremizer w '' ({u : Fin w → Bool | u ≠ fun _ ↦ false}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact mem_zeroHorizonExtremizers_iff x
    rw [hset, Nat.card_image_of_injective (injective_zeroHorizonExtremizer w)]
    have hcoe : ((Finset.univ.erase (fun _ : Fin w ↦ false) : Finset (Fin w → Bool)) :
        Set (Fin w → Bool)) = {u : Fin w → Bool | u ≠ fun _ ↦ false} := by
      ext u
      simp
    rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### Sharp finite horizon for one initial center -/

/-- The right-half extension of a word `u : Fin w → Bool` with `R_0 = true`. -/
def oneRightWordExt (w : ℕ) (u : Fin w → Bool) (j : ℕ) : Bool :=
  if j = 0 then true
  else if h : 1 ≤ j ∧ j ≤ w then u ⟨j - 1, by omega⟩ else false

/-- `oneRightWordExt w u 0 = true`. -/
@[simp]
theorem oneRightWordExt_zero (w : ℕ) (u : Fin w → Bool) :
    oneRightWordExt w u 0 = true := rfl

/-- The one-center extremizer associated to a positive right word `u : Fin w → Bool`: sets
`R_0 = true`, `R_j = u ⟨j - 1, _⟩` for `1 ≤ j ≤ w`, installs the universal checkerboard
`oneFiberLeft` through left depth `w`, and zeroes all other cells. -/
def oneHorizonExtremizer (w : ℕ) (u : Fin w → Bool) (i : ℤ) : Bool :=
  if -(w : ℤ) ≤ i ∧ i ≤ (w : ℤ) then
    oneFiberCompletion (oneRightWordExt w u) i
  else false

/-- Definitional expansion of `oneHorizonExtremizer`. -/
theorem oneHorizonExtremizer_def (w : ℕ) (u : Fin w → Bool) (i : ℤ) :
    oneHorizonExtremizer w u i =
      if -(w : ℤ) ≤ i ∧ i ≤ (w : ℤ) then
        oneFiberCompletion (oneRightWordExt w u) i
      else false := rfl

private lemma oneHorizonExtremizer_right_eq (w : ℕ) (u : Fin w → Bool) (j : Fin w) :
    oneHorizonExtremizer w u ((j.1 + 1 : ℕ) : ℤ) = u j := by
  rw [oneHorizonExtremizer_def]
  have hbd : -(w : ℤ) ≤ ((j.1 + 1 : ℕ) : ℤ) ∧ ((j.1 + 1 : ℕ) : ℤ) ≤ (w : ℤ) := by omega
  rw [ite_eq_left hbd]
  have hrc := rightCoord_oneFiberCompletion (oneRightWordExt w u) (j.1 + 1)
  simp only [rightCoord_apply] at hrc
  rw [hrc, oneRightWordExt, ite_eq_right (by omega : j.1 + 1 ≠ 0)]
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ w := ⟨by omega, j.2⟩
  rw [dite_eq_left hj]
  rfl

/-- `oneHorizonExtremizer w` is injective on `Fin w → Bool`. -/
theorem injective_oneHorizonExtremizer (w : ℕ) :
    Function.Injective (oneHorizonExtremizer w) := by
  intro u₁ u₂ h
  funext j
  have hj := congrFun h ((j.1 + 1 : ℕ) : ℤ)
  rwa [oneHorizonExtremizer_right_eq, oneHorizonExtremizer_right_eq] at hj

/-- One-center horizon upper bound: every `x ∈ 𝒯_w` satisfies
`H_1(x) ≤ leastEvenGt w - 1 = 2 * ⌊w / 2⌋ + 1`. -/
theorem constHorizon_le_of_mem_oneRadiusSet {w : ℕ} {x : ℤ → Bool}
    (hx : x ∈ oneRadiusSet w) :
    constHorizon x ≤ leastEvenGt w - 1 := by
  obtain ⟨hsupp, hx0⟩ := hx
  have hfin : IsFiniteSupport x := isFiniteSupport_of_suppInRadius hsupp
  have hne : x ≠ zeroConfig := ne_zeroConfig_of_mem_oneRadiusSet ⟨hsupp, hx0⟩
  set q := leastEvenGt w
  have hq_gt : w < q := (leastEvenGt_spec w).1
  have hq_even : Even q := (leastEvenGt_spec w).2.1
  by_contra hgt
  have hq_le : q ≤ constHorizon x := by omega
  have hall : ∀ t : ℕ, t ≤ q → trace x t = true := by
    intro t ht
    have h := (constHorizon_spec hfin hne).1 t (le_trans ht hq_le)
    rwa [hx0] at h
  have hR0 : rightCoord x 0 = true := hx0
  have hcomp_right : ∀ i : ℤ, 0 ≤ i → x i = oneFiberCompletion (rightCoord x) i := by
    intro i hi
    have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
    rw [oneFiberCompletion_def, ite_eq_left hi, rightCoord_apply, hcast]
  have hcomp_tr : ∀ t : ℕ, t ≤ q → trace x t = trace (oneFiberCompletion (rightCoord x)) t :=
    fun t ht ↦ by rw [hall t ht, trace_oneFiberCompletion hR0 t]
  have hagree := eq_on_Ici_neg_of_trace_eq_prefix hcomp_right hcomp_tr (-(q : ℤ)) le_rfl
  have hleft_false : x (-(q : ℤ)) = false :=
    apply_eq_false_of_suppInRadius hsupp (Or.inl (by omega))
  have hleft_true : oneFiberCompletion (rightCoord x) (-(q : ℤ)) = true := by
    have hL := leftCoord_oneFiberCompletion_of_pos (rightCoord x) (j := q) (by omega)
    simp only [leftCoord_apply] at hL
    rw [hL, oneFiberLeft_eq_true_iff]
    exact ⟨by omega, hq_even⟩
  rw [hleft_false, hleft_true] at hagree
  exact Bool.false_ne_true hagree

/-- Every right word `u : Fin w → Bool` yields an extremizer in `𝒯_w` with exact horizon
`leastEvenGt w - 1 = 2 * ⌊w / 2⌋ + 1`. -/
theorem oneHorizonExtremizer_mem_and_horizon (w : ℕ) (u : Fin w → Bool) :
    oneHorizonExtremizer w u ∈ oneRadiusSet w ∧
      constHorizon (oneHorizonExtremizer w u) = leastEvenGt w - 1 := by
  let R := oneRightWordExt w u
  have hR0 : R 0 = true := oneRightWordExt_zero w u
  set q := leastEvenGt w
  have hq_gt : w < q := (leastEvenGt_spec w).1
  have hsupp : SuppInRadius w (oneHorizonExtremizer w u) := by
    intro i hi
    rw [mem_supp_iff, oneHorizonExtremizer_def] at hi
    by_contra hnot
    rw [Set.mem_Icc] at hnot
    rw [ite_eq_right hnot] at hi
    exact Bool.false_ne_true hi
  have hx0 : oneHorizonExtremizer w u 0 = true := by
    rw [oneHorizonExtremizer_def, ite_eq_left ⟨by omega, by omega⟩]
    have h0 := rightCoord_oneFiberCompletion R 0
    simpa [rightCoord_apply, R, hR0] using h0
  have hx_mem : oneHorizonExtremizer w u ∈ oneRadiusSet w := ⟨hsupp, hx0⟩
  have hfin : IsFiniteSupport (oneHorizonExtremizer w u) := isFiniteSupport_of_suppInRadius hsupp
  have hne : oneHorizonExtremizer w u ≠ zeroConfig := ne_zeroConfig_of_mem_oneRadiusSet hx_mem
  have hagree_cone : ∀ j : ℤ, -((q - 1 : ℕ) : ℤ) ≤ j → j ≤ ((q - 1 : ℕ) : ℤ) →
      oneHorizonExtremizer w u j = oneFiberCompletion R j := by
    intro j hj1 hj2
    by_cases hbd : -(w : ℤ) ≤ j ∧ j ≤ (w : ℤ)
    · rw [oneHorizonExtremizer_def, ite_eq_left hbd]
    · rw [oneHorizonExtremizer_def, ite_eq_right hbd]
      by_cases hjpos : 0 ≤ j
      · have hjgt : w < j.toNat := by omega
        rw [oneFiberCompletion_def, ite_eq_left hjpos]
        change false = oneRightWordExt w u j.toNat
        rw [oneRightWordExt, ite_eq_right (by omega : j.toNat ≠ 0), dite_eq_right (by omega)]
      · have hq_le : q - 1 ≤ w + 1 := by
          rw [leastEvenGt_sub_one]; omega
        have hj_eq : j = -((w + 1 : ℕ) : ℤ) := by omega
        have hq_eq : q - 1 = w + 1 := by omega
        have hw_even : w % 2 = 0 := by
          rw [leastEvenGt_sub_one] at hq_eq; omega
        have hodd : ¬ Even (w + 1) := by
          rw [Nat.not_even_iff_odd]
          exact ⟨w / 2, by omega⟩
        have hL := leftCoord_oneFiberCompletion_of_pos R (j := w + 1) (by omega)
        simp only [leftCoord_apply] at hL
        rw [hj_eq, hL, oneFiberLeft_of_pos (by omega)]
        simp [hodd]
  have htr_le : ∀ t : ℕ, t ≤ q - 1 → trace (oneHorizonExtremizer w u) t = true := by
    intro t ht
    have heq := trace_eq_of_eq_on_Icc (x := oneHorizonExtremizer w u)
      (y := oneFiberCompletion R) (t := t)
      fun j hj1 hj2 ↦ hagree_cone j (by omega) (by omega)
    rw [heq, trace_oneFiberCompletion hR0 t]
  have hle_h : q - 1 ≤ constHorizon (oneHorizonExtremizer w u) :=
    (le_constHorizon_iff hfin hne (q - 1)).mpr (by simpa [hx0] using htr_le)
  have hge_h : constHorizon (oneHorizonExtremizer w u) ≤ q - 1 :=
    constHorizon_le_of_mem_oneRadiusSet hx_mem
  exact ⟨hx_mem, le_antisymm hge_h hle_h⟩

/-- Every extremizer `x ∈ 𝒯_w` attaining `H_1(x) = leastEvenGt w - 1` is of the form
`oneHorizonExtremizer w u` for a unique word `u : Fin w → Bool`. -/
theorem mem_oneHorizonExtremizers_iff {w : ℕ} (x : ℤ → Bool) :
    (x ∈ oneRadiusSet w ∧ constHorizon x = leastEvenGt w - 1) ↔
      ∃ u : Fin w → Bool, oneHorizonExtremizer w u = x := by
  constructor
  · rintro ⟨hx_mem, hx_hor⟩
    obtain ⟨hsupp, hx0⟩ := hx_mem
    have hfin : IsFiniteSupport x := isFiniteSupport_of_suppInRadius hsupp
    have hne : x ≠ zeroConfig := ne_zeroConfig_of_mem_oneRadiusSet ⟨hsupp, hx0⟩
    let u : Fin w → Bool := fun j ↦ x ((j.1 + 1 : ℕ) : ℤ)
    refine ⟨u, ?_⟩
    have hright_eq : ∀ i : ℤ, 0 ≤ i → oneHorizonExtremizer w u i = x i := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [(oneHorizonExtremizer_mem_and_horizon w u).1.2, hx0]
      · by_cases hiw : i ≤ (w : ℤ)
        · have hlt : i.toNat - 1 < w := by omega
          have hcast : ((i.toNat - 1 + 1 : ℕ) : ℤ) = i := by omega
          have hr : oneHorizonExtremizer w u ((i.toNat - 1 + 1 : ℕ) : ℤ) =
              x ((i.toNat - 1 + 1 : ℕ) : ℤ) :=
            oneHorizonExtremizer_right_eq w u ⟨i.toNat - 1, hlt⟩
          rwa [hcast] at hr
        · rw [apply_eq_false_of_suppInRadius (oneHorizonExtremizer_mem_and_horizon w u).1.1
              (Or.inr (by omega)),
            apply_eq_false_of_suppInRadius hsupp (Or.inr (by omega))]
    have htr_eq : ∀ t : ℕ, t ≤ w → trace (oneHorizonExtremizer w u) t = trace x t := by
      intro t ht
      have hq_ge : w ≤ leastEvenGt w - 1 := by
        have := (leastEvenGt_spec w).1; omega
      have h1 := (constHorizon_spec
        (isFiniteSupport_of_suppInRadius (oneHorizonExtremizer_mem_and_horizon w u).1.1)
        (ne_zeroConfig_of_mem_oneRadiusSet (oneHorizonExtremizer_mem_and_horizon w u).1)).1 t
        (by rw [(oneHorizonExtremizer_mem_and_horizon w u).2]; omega)
      have h2 := (constHorizon_spec hfin hne).1 t (by rw [hx_hor]; omega)
      rw [(oneHorizonExtremizer_mem_and_horizon w u).1.2] at h1
      rw [hx0] at h2
      rw [h1, h2]
    have hagree := eq_on_Ici_neg_of_trace_eq_prefix hright_eq htr_eq
    funext i
    by_cases hi : -(w : ℤ) ≤ i
    · exact hagree i hi
    · rw [apply_eq_false_of_suppInRadius (oneHorizonExtremizer_mem_and_horizon w u).1.1
          (Or.inl (by omega)),
        apply_eq_false_of_suppInRadius hsupp (Or.inl (by omega))]
  · rintro ⟨u, rfl⟩
    exact oneHorizonExtremizer_mem_and_horizon w u

/-- Sharp finite horizon and exact extremizer count for one initial center: for every `w : ℕ`,
letting `q = leastEvenGt w` be the least even integer strictly greater than `w`,
1. `constHorizon x ≤ q - 1` for all `x ∈ 𝒯_w`, and this bound is attained in `𝒯_w`;
2. `Nat.card {x ∈ 𝒯_w | constHorizon x = q - 1} = 2^w`. -/
theorem sharp_one_horizon (w : ℕ) :
    (∀ x ∈ oneRadiusSet w, constHorizon x ≤ leastEvenGt w - 1) ∧
      (∃ x ∈ oneRadiusSet w, constHorizon x = leastEvenGt w - 1) ∧
      Nat.card {x : ℤ → Bool | x ∈ oneRadiusSet w ∧ constHorizon x = leastEvenGt w - 1} =
        2 ^ w := by
  refine ⟨fun x hx ↦ constHorizon_le_of_mem_oneRadiusSet hx,
    ⟨oneHorizonExtremizer w (fun _ ↦ false), oneHorizonExtremizer_mem_and_horizon w _⟩, ?_⟩
  have hset :
      {x : ℤ → Bool | x ∈ oneRadiusSet w ∧ constHorizon x = leastEvenGt w - 1} =
        Set.range (oneHorizonExtremizer w) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact mem_oneHorizonExtremizers_iff x
  rw [hset, Nat.card_range_of_injective (injective_oneHorizonExtremizer w),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### Combined sharp finite horizon over both initial center values -/

/-- Combined sharp finite horizon over both constant values: for every `w ≥ 1`,
1. Every nonzero `x` with `supp(x) ⊆ [-w, w]` has longest constant central-trace prefix of length
   at most `w + 2` (`constPrefixLen x ≤ w + 2`), and this bound is attained.
2. When `w` is even, exactly `2^w` nonzero configurations supported in `[-w, w]` attain prefix
   length `w + 2`.
3. When `w` is odd, exactly `2^w - 1` nonzero configurations supported in `[-w, w]` attain prefix
   length `w + 2`. -/
theorem sharp_both_horizon {w : ℕ} (hw : 1 ≤ w) :
    (∀ x ∈ nonzeroRadiusSet w, constPrefixLen x ≤ w + 2) ∧
      (∃ x ∈ nonzeroRadiusSet w, constPrefixLen x = w + 2) ∧
      (Even w →
        Nat.card {x : ℤ → Bool | x ∈ nonzeroRadiusSet w ∧ constPrefixLen x = w + 2} = 2 ^ w) ∧
      (Odd w →
        Nat.card {x : ℤ → Bool | x ∈ nonzeroRadiusSet w ∧ constPrefixLen x = w + 2} =
          2 ^ w - 1) := by
  have hbd : ∀ x ∈ nonzeroRadiusSet w, constPrefixLen x ≤ w + 2 := by
    intro x hx
    rw [nonzeroRadiusSet_eq_union, Set.mem_union] at hx
    rw [constPrefixLen_def]
    rcases hx with hx0 | hx1
    · have hle := constHorizon_le_of_mem_zeroRadiusSet hx0
      rw [leastOddGt_sub_one] at hle
      omega
    · have hle := constHorizon_le_of_mem_oneRadiusSet hx1
      rw [leastEvenGt_sub_one] at hle
      omega
  have heven_card : Even w →
      Nat.card {x : ℤ → Bool | x ∈ nonzeroRadiusSet w ∧ constPrefixLen x = w + 2} = 2 ^ w := by
    intro hev
    have hset :
        {x : ℤ → Bool | x ∈ nonzeroRadiusSet w ∧ constPrefixLen x = w + 2} =
          {x : ℤ → Bool | x ∈ oneRadiusSet w ∧ constHorizon x = leastEvenGt w - 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, constPrefixLen_def, leastEvenGt_sub_one_of_even hev]
      constructor
      · rintro ⟨hx, hlen⟩
        rw [nonzeroRadiusSet_eq_union, Set.mem_union] at hx
        rcases hx with hx0 | hx1
        · have hle := constHorizon_le_of_mem_zeroRadiusSet hx0
          rw [leastOddGt_sub_one_of_even hev] at hle
          omega
        · exact ⟨hx1, by omega⟩
      · rintro ⟨hx1, hhor⟩
        exact ⟨by rw [nonzeroRadiusSet_eq_union]; exact Or.inr hx1, by omega⟩
    rw [hset]
    exact (sharp_one_horizon w).2.2
  have hodd_card : Odd w →
      Nat.card {x : ℤ → Bool | x ∈ nonzeroRadiusSet w ∧ constPrefixLen x = w + 2} = 2 ^ w - 1 := by
    intro hodd
    have hset :
        {x : ℤ → Bool | x ∈ nonzeroRadiusSet w ∧ constPrefixLen x = w + 2} =
          {x : ℤ → Bool | x ∈ zeroRadiusSet w ∧ constHorizon x = 2 * ((w + 1) / 2)} := by
      have hodd_val : 2 * ((w + 1) / 2) = w + 1 := by
        rw [← leastOddGt_sub_one, leastOddGt_sub_one_of_odd hodd]
      ext x
      simp only [Set.mem_ofPred_eq, constPrefixLen_def, hodd_val]
      constructor
      · rintro ⟨hx, hlen⟩
        rw [nonzeroRadiusSet_eq_union, Set.mem_union] at hx
        rcases hx with hx0 | hx1
        · exact ⟨hx0, by omega⟩
        · have hle := constHorizon_le_of_mem_oneRadiusSet hx1
          rw [leastEvenGt_sub_one_of_odd hodd] at hle
          omega
      · rintro ⟨hx0, hhor⟩
        exact ⟨by rw [nonzeroRadiusSet_eq_union]; exact Or.inl hx0, by omega⟩
    rw [hset]
    exact (sharp_zero_horizon hw).2.2
  refine ⟨hbd, ?_, heven_card, hodd_card⟩
  rcases Nat.even_or_odd w with hev | hodd
  · obtain ⟨x, hx1, hhor⟩ := (sharp_one_horizon w).2.1
    refine ⟨x, by rw [nonzeroRadiusSet_eq_union]; exact Or.inr hx1, ?_⟩
    rw [constPrefixLen_def, hhor, leastEvenGt_sub_one_of_even hev]
  · obtain ⟨x, hx0, hhor⟩ := (sharp_zero_horizon hw).2.1
    refine ⟨x, by rw [nonzeroRadiusSet_eq_union]; exact Or.inl hx0, ?_⟩
    rw [constPrefixLen_def, hhor, ← leastOddGt_sub_one, leastOddGt_sub_one_of_odd hodd]

/-! ### Explicit horizon and extremizer-count values for `w = 1, ..., 7` -/

/-- Explicit evaluation of the sharp horizon indices and extremizer counts
`(H_0, count_0, H_1, count_1, max H, count)` for support radii `w = 1, ..., 7`. -/
theorem appendix_table_values :
    (leastOddGt 1 - 1, 2 ^ 1 - 1, leastEvenGt 1 - 1, 2 ^ 1, 1 + 1, 2 ^ 1 - 1) =
      (2, 1, 1, 2, 2, 1) ∧
    (leastOddGt 2 - 1, 2 ^ 2 - 1, leastEvenGt 2 - 1, 2 ^ 2, 2 + 1, 2 ^ 2) =
      (2, 3, 3, 4, 3, 4) ∧
    (leastOddGt 3 - 1, 2 ^ 3 - 1, leastEvenGt 3 - 1, 2 ^ 3, 3 + 1, 2 ^ 3 - 1) =
      (4, 7, 3, 8, 4, 7) ∧
    (leastOddGt 4 - 1, 2 ^ 4 - 1, leastEvenGt 4 - 1, 2 ^ 4, 4 + 1, 2 ^ 4) =
      (4, 15, 5, 16, 5, 16) ∧
    (leastOddGt 5 - 1, 2 ^ 5 - 1, leastEvenGt 5 - 1, 2 ^ 5, 5 + 1, 2 ^ 5 - 1) =
      (6, 31, 5, 32, 6, 31) ∧
    (leastOddGt 6 - 1, 2 ^ 6 - 1, leastEvenGt 6 - 1, 2 ^ 6, 6 + 1, 2 ^ 6) =
      (6, 63, 7, 64, 7, 64) ∧
    (leastOddGt 7 - 1, 2 ^ 7 - 1, leastEvenGt 7 - 1, 2 ^ 7, 7 + 1, 2 ^ 7 - 1) =
      (8, 127, 7, 128, 8, 127) := by
  simp [leastOddGt, leastEvenGt]

end Dynamics.Rule30
