module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Tardón, Pablo Martín-Santamaría,
   "Proliferating series by Jean Barraqué: a study and classification in mathematical terms",
   arXiv:2601.22176 (v1), https://arxiv.org/abs/2601.22176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Proliferating Series by Jean Barraqué: Core Definitions

Core mathematical definitions for Tardón and Martín-Santamaría's study of Jean Barraqué's
proliferating series (`arXiv:2601.22176v1`, Sections 3 and 4.3):

* `Series n` (`Fin n ≃ ZMod n`): an ordering of the `n` pitch classes modulo `n`, and
  `IsNormalizedSeries s` (`s 0 = 0`) for the paper's convention labeling the initial pitch `0`.
* `proliferatingPerm s₁ s₂` and `iterateProliferation s₁ s₂ k`: the proliferating permutation
  sending `s₁` to `s₂` and the sequence of iterated proliferations.
* Elementary serial transformations (`transposePerm`, `invertAboutPerm`, `invTransPerm`,
  `retrogradePerm`, `mirrorInvolution`) and the classical serialism operations `P`, `I`, `R`, `RI`,
  and `IR` together with their proliferating permutations `ppP`, `ppI`, `ppR`, `ppRI`, `ppIR`, and
  `ppRIFixed`.
* Commutativity of transposition with inversion and retrogradation, non-commutativity of inversion
  and retrogradation, and the exact cycle-structure-preserving duality between `RI` with
  transposition `t` and `IR` with transposition `-t`.
* Cycle-structure predicates characterizing obtainable `fullCycleType` multisets for `RI` and `R`.
-/

namespace Papers.arxiv_2601_22176

public section

open Equiv Equiv.Perm

/-! ### Series and general proliferations (Section 3) -/

/-- A musical series of `n` notes is a bijection assigning a pitch class in `ZMod n` to each
position in `Fin n`. -/
abbrev Series (n : ℕ) := Fin n ≃ ZMod n

/-- The paper's normalization convention (Section 3.1): the first note of a series is `0`. -/
def IsNormalizedSeries {n : ℕ} [NeZero n] (s : Series n) : Prop :=
  s 0 = 0

@[simp]
theorem isNormalizedSeries_iff {n : ℕ} [NeZero n] (s : Series n) :
    IsNormalizedSeries s ↔ s 0 = 0 := by
  rfl

/-- The proliferating permutation associated with two series `s₁` and `s₂`, mapping each pitch
`s₁ i` to the pitch `s₂ i` in the same position. -/
def proliferatingPerm {n : ℕ} (s₁ s₂ : Series n) : Perm (ZMod n) :=
  s₁.symm.trans s₂

theorem proliferatingPerm_def {n : ℕ} (s₁ s₂ : Series n) :
    proliferatingPerm s₁ s₂ = s₁.symm.trans s₂ := by
  rfl

@[simp]
theorem proliferatingPerm_apply {n : ℕ} (s₁ s₂ : Series n) (x : ZMod n) :
    proliferatingPerm s₁ s₂ x = s₂ (s₁.symm x) := by
  rfl

theorem proliferatingPerm_apply_series {n : ℕ} (s₁ s₂ : Series n) (i : Fin n) :
    proliferatingPerm s₁ s₂ (s₁ i) = s₂ i := by
  simp [proliferatingPerm_def]

@[simp]
theorem proliferatingPerm_symm {n : ℕ} (s₁ s₂ : Series n) :
    (proliferatingPerm s₁ s₂)⁻¹ = proliferatingPerm s₂ s₁ := by
  ext x
  simp [proliferatingPerm_def, Equiv.Perm.inv_def]

/-- The `k`-th proliferation generated from `(s₁, s₂)`, obtained by applying the proliferating
permutation `k` times to `s₁`. -/
def iterateProliferation {n : ℕ} (s₁ s₂ : Series n) (k : ℕ) : Series n :=
  s₁.trans ((proliferatingPerm s₁ s₂) ^ k)

theorem iterateProliferation_def {n : ℕ} (s₁ s₂ : Series n) (k : ℕ) :
    iterateProliferation s₁ s₂ k = s₁.trans ((proliferatingPerm s₁ s₂) ^ k) := by
  rfl

@[simp]
theorem iterateProliferation_apply {n : ℕ} (s₁ s₂ : Series n) (k : ℕ) (i : Fin n) :
    iterateProliferation s₁ s₂ k i = ((proliferatingPerm s₁ s₂) ^ k) (s₁ i) := by
  rfl

@[simp]
theorem iterateProliferation_zero {n : ℕ} (s₁ s₂ : Series n) :
    iterateProliferation s₁ s₂ 0 = s₁ := by
  ext i
  simp [iterateProliferation_def]

@[simp]
theorem iterateProliferation_one {n : ℕ} (s₁ s₂ : Series n) :
    iterateProliferation s₁ s₂ 1 = s₂ := by
  ext i
  simp [iterateProliferation_def]

/-- Iterating the proliferation returns to the initial series `s₁` precisely after multiples of
the order of the proliferating permutation. -/
theorem iterateProliferation_eq_self_iff {n : ℕ} (s₁ s₂ : Series n) (k : ℕ) :
    iterateProliferation s₁ s₂ k = s₁ ↔ orderOf (proliferatingPerm s₁ s₂) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    ext x
    have hi := Equiv.congr_fun h (s₁.symm x)
    simpa [iterateProliferation_def] using hi
  · intro h
    ext i
    simp [iterateProliferation_def, h]

/-- Applying the proliferating permutation `orderOf σ` times returns to `s₁`. -/
theorem iterateProliferation_orderOf {n : ℕ} (s₁ s₂ : Series n) :
    iterateProliferation s₁ s₂ (orderOf (proliferatingPerm s₁ s₂)) = s₁ :=
  (iterateProliferation_eq_self_iff s₁ s₂ _).mpr dvd_rfl

/-- The number of distinct proliferations (the order of `σ`) equals the least common multiple of
the lengths of the cycles in `σ.cycleType`. -/
theorem orderOf_proliferatingPerm_eq_lcm_cycleType {n : ℕ} [NeZero n] (s₁ s₂ : Series n) :
    orderOf (proliferatingPerm s₁ s₂) = (proliferatingPerm s₁ s₂).cycleType.lcm :=
  (Equiv.Perm.lcm_cycleType (proliferatingPerm s₁ s₂)).symm

/-- The order of a permutation also equals the least common multiple of all cycle lengths in
`σ.fullCycleType` (including 1-cycles). -/
theorem orderOf_eq_lcm_fullCycleType {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    orderOf σ = σ.fullCycleType.lcm := by
  rw [← Equiv.Perm.lcm_cycleType σ]
  have hpart :
      σ.fullCycleType = σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1 := by
    ext k
    by_cases hk : k = 1
    · subst hk
      have h1 : σ.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr fun h => by
          have := Equiv.Perm.two_le_of_mem_cycleType h
          omega
      simp [Equiv.Perm.count_one_fullCycleType, h1]
    · simp [Equiv.Perm.count_fullCycleType_of_ne_one σ hk, Multiset.count_replicate, Ne.symm hk]
  rw [hpart, Multiset.lcm_add]
  have hrep : (Multiset.replicate (Fintype.card α - σ.support.card) 1).lcm = 1 := by
    induction (Fintype.card α - σ.support.card) with
    | zero => simp
    | succ m ih => simp [Multiset.replicate_succ, ih]
  rw [hrep]
  simp

/-! ### Elementary serial transformations (Section 3.1) -/

/-- Transposition by `t` tone-fractions modulo `n`: `x ↦ x + t`. -/
def transposePerm {n : ℕ} (t : ZMod n) : Perm (ZMod n) :=
  Equiv.addRight t

theorem transposePerm_def {n : ℕ} (t : ZMod n) :
    transposePerm t = Equiv.addRight t := by
  rfl

@[simp]
theorem transposePerm_apply {n : ℕ} (t x : ZMod n) :
    transposePerm t x = x + t := by
  rfl

@[simp]
theorem transposePerm_zero {n : ℕ} :
    transposePerm (0 : ZMod n) = 1 := by
  ext x
  simp

@[simp]
theorem transposePerm_add {n : ℕ} (t₁ t₂ : ZMod n) :
    transposePerm (t₁ + t₂) = transposePerm t₂ * transposePerm t₁ := by
  ext x
  simp [add_assoc]

@[simp]
theorem transposePerm_inv {n : ℕ} (t : ZMod n) :
    (transposePerm t)⁻¹ = transposePerm (-t) := by
  ext x
  apply (transposePerm t).injective
  simp

/-- Pitch inversion fixing the note `a`: `x ↦ 2 * a - x`. -/
def invertAboutPerm {n : ℕ} (a : ZMod n) : Perm (ZMod n) where
  toFun x := 2 * a - x
  invFun x := 2 * a - x
  left_inv x := by ring
  right_inv x := by ring

@[simp]
theorem invertAboutPerm_apply {n : ℕ} (a x : ZMod n) :
    invertAboutPerm a x = 2 * a - x := by
  rfl

theorem invertAboutPerm_self {n : ℕ} (a : ZMod n) :
    invertAboutPerm a a = a := by
  simp [two_mul]

@[simp]
theorem invertAboutPerm_inv {n : ℕ} (a : ZMod n) :
    (invertAboutPerm a)⁻¹ = invertAboutPerm a := by
  rfl

@[simp]
theorem invertAboutPerm_mul_self {n : ℕ} (a : ZMod n) :
    invertAboutPerm a * invertAboutPerm a = 1 := by
  ext x
  simp

/-- Inversion followed by transposition by `t` on a normalized series: `x ↦ -x + t`. -/
def invTransPerm {n : ℕ} (t : ZMod n) : Perm (ZMod n) where
  toFun x := -x + t
  invFun x := -x + t
  left_inv x := by ring
  right_inv x := by ring

@[simp]
theorem invTransPerm_apply {n : ℕ} (t x : ZMod n) :
    invTransPerm t x = -x + t := by
  rfl

@[simp]
theorem invTransPerm_inv {n : ℕ} (t : ZMod n) :
    (invTransPerm t)⁻¹ = invTransPerm t := by
  rfl

@[simp]
theorem invTransPerm_mul_self {n : ℕ} (t : ZMod n) :
    invTransPerm t * invTransPerm t = 1 := by
  ext x
  simp

theorem invTransPerm_eq_mul {n : ℕ} (t : ZMod n) :
    invTransPerm t = transposePerm t * invertAboutPerm 0 := by
  ext x
  simp [sub_eq_add_neg, add_comm]

/-- Retrogradation on `n` positions: `i ↦ Fin.rev i`. -/
def retrogradePerm (n : ℕ) : Perm (Fin n) :=
  Fin.revPerm

theorem retrogradePerm_def (n : ℕ) :
    retrogradePerm n = Fin.revPerm := by
  rfl

@[simp]
theorem retrogradePerm_apply {n : ℕ} (i : Fin n) :
    retrogradePerm n i = Fin.rev i := by
  rfl

@[simp]
theorem retrogradePerm_inv (n : ℕ) :
    (retrogradePerm n)⁻¹ = retrogradePerm n := by
  exact Fin.revPerm_symm

@[simp]
theorem retrogradePerm_mul_self (n : ℕ) :
    retrogradePerm n * retrogradePerm n = 1 := by
  ext i
  simp

/-- The mirror involution induced on pitch classes by a series `s`: sends each note `s i` to its
mirror note `s (Fin.rev i)`. -/
def mirrorInvolution {n : ℕ} (s : Series n) : Perm (ZMod n) :=
  s.permCongr (retrogradePerm n)

theorem mirrorInvolution_def {n : ℕ} (s : Series n) :
    mirrorInvolution s = s.permCongr (retrogradePerm n) := by
  rfl

@[simp]
theorem mirrorInvolution_apply {n : ℕ} (s : Series n) (x : ZMod n) :
    mirrorInvolution s x = s (Fin.rev (s.symm x)) := by
  rfl

theorem mirrorInvolution_apply_series {n : ℕ} (s : Series n) (i : Fin n) :
    mirrorInvolution s (s i) = s (Fin.rev i) := by
  simp [mirrorInvolution_def]

@[simp]
theorem mirrorInvolution_inv {n : ℕ} (s : Series n) :
    (mirrorInvolution s)⁻¹ = mirrorInvolution s := by
  ext x
  apply (mirrorInvolution s).injective
  simp

@[simp]
theorem mirrorInvolution_mul_self {n : ℕ} (s : Series n) :
    mirrorInvolution s * mirrorInvolution s = 1 := by
  ext x
  simp

/-! ### Traditional serialism transformations and their proliferating permutations -/

/-- Prime transformation `P_t`: transpose every note of `s` by `t`. -/
def primeSeries {n : ℕ} (t : ZMod n) (s : Series n) : Series n :=
  s.trans (transposePerm t)

@[simp]
theorem primeSeries_apply {n : ℕ} (t : ZMod n) (s : Series n) (i : Fin n) :
    primeSeries t s i = s i + t := by
  rfl

/-- Inversion `I_t`: invert `s` fixing its first note `s 0`, then transpose by `t`. -/
def inversionSeries {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) : Series n :=
  (s.trans (invertAboutPerm (s 0))).trans (transposePerm t)

@[simp]
theorem inversionSeries_apply {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) (i : Fin n) :
    inversionSeries t s i = 2 * s 0 - s i + t := by
  rfl

theorem inversionSeries_apply_of_normalized {n : ℕ} [NeZero n] (t : ZMod n) {s : Series n}
    (hs : IsNormalizedSeries s) (i : Fin n) :
    inversionSeries t s i = -s i + t := by
  rw [isNormalizedSeries_iff] at hs
  simp [hs, sub_eq_add_neg]

/-- Retrograde transformation `R_t`: reverse the order of `s` and transpose by `t`. -/
def retrogradeSeries {n : ℕ} (t : ZMod n) (s : Series n) : Series n :=
  ((retrogradePerm n).trans s).trans (transposePerm t)

@[simp]
theorem retrogradeSeries_apply {n : ℕ} (t : ZMod n) (s : Series n) (i : Fin n) :
    retrogradeSeries t s i = s (Fin.rev i) + t := by
  rfl

/-- Retrograde inversion `RI_t`: first invert `s` fixing its first note `s 0`, then retrograde,
then transpose by `t` (Section 4.3 convention). -/
def retrogradeInversionSeries {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) : Series n :=
  retrogradeSeries t (inversionSeries 0 s)

@[simp]
theorem retrogradeInversionSeries_apply {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n)
    (i : Fin n) :
    retrogradeInversionSeries t s i = 2 * s 0 - s (Fin.rev i) + t := by
  simp [retrogradeInversionSeries]

theorem retrogradeInversionSeries_apply_of_normalized {n : ℕ} [NeZero n] (t : ZMod n)
    {s : Series n} (hs : IsNormalizedSeries s) (i : Fin n) :
    retrogradeInversionSeries t s i = -s (Fin.rev i) + t := by
  rw [isNormalizedSeries_iff] at hs
  simp [hs, sub_eq_add_neg]

/-- Inverse-order retrograde inversion `IR_t`: first retrograde `s`, then invert fixing the new
first note `s (Fin.rev 0)`, then transpose by `t` (Section 4.3). -/
def inversionRetrogradeSeries {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) : Series n :=
  inversionSeries t (retrogradeSeries 0 s)

@[simp]
theorem inversionRetrogradeSeries_apply {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n)
    (i : Fin n) :
    inversionRetrogradeSeries t s i = 2 * s (Fin.rev 0) - s (Fin.rev i) + t := by
  simp [inversionRetrogradeSeries]

/-- Proliferating permutation generated by `s` and `P_t(s)`. -/
def ppP {n : ℕ} (t : ZMod n) (s : Series n) : Perm (ZMod n) :=
  proliferatingPerm s (primeSeries t s)

/-- Proliferating permutation generated by `s` and `I_t(s)`. -/
def ppI {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) : Perm (ZMod n) :=
  proliferatingPerm s (inversionSeries t s)

/-- Proliferating permutation generated by `s` and `R_t(s)`. -/
def ppR {n : ℕ} (t : ZMod n) (s : Series n) : Perm (ZMod n) :=
  proliferatingPerm s (retrogradeSeries t s)

/-- Proliferating permutation generated by `s` and `RI_t(s)`. -/
def ppRI {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) : Perm (ZMod n) :=
  proliferatingPerm s (retrogradeInversionSeries t s)

/-- Proliferating permutation generated by `s` and `IR_t(s)`. -/
def ppIR {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) : Perm (ZMod n) :=
  proliferatingPerm s (inversionRetrogradeSeries t s)

/-- Proliferating permutation for `RI` with fixed inversion-transposition `x ↦ -x + t`
(`invTransPerm t * mirrorInvolution s`), which agrees with `ppRI t s` on every normalized series
and is used when manipulating arbitrary series under the operations of Section 5. -/
def ppRIFixed {n : ℕ} (t : ZMod n) (s : Series n) : Perm (ZMod n) :=
  invTransPerm t * mirrorInvolution s

theorem ppRIFixed_def {n : ℕ} (t : ZMod n) (s : Series n) :
    ppRIFixed t s = invTransPerm t * mirrorInvolution s := by
  rfl

@[simp]
theorem ppRIFixed_apply {n : ℕ} (t : ZMod n) (s : Series n) (x : ZMod n) :
    ppRIFixed t s x = -(s (Fin.rev (s.symm x))) + t := by
  rfl

theorem ppRIFixed_apply_series {n : ℕ} (t : ZMod n) (s : Series n) (i : Fin n) :
    ppRIFixed t s (s i) = -(s (Fin.rev i)) + t := by
  simp [ppRIFixed_def]

@[simp]
theorem ppP_eq {n : ℕ} (t : ZMod n) (s : Series n) :
    ppP t s = transposePerm t := by
  ext x
  simp [ppP]

theorem ppI_eq {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    ppI t s = transposePerm t * invertAboutPerm (s 0) := by
  ext x
  simp [ppI]

theorem ppI_eq_of_normalized {n : ℕ} [NeZero n] (t : ZMod n) {s : Series n}
    (hs : IsNormalizedSeries s) :
    ppI t s = invTransPerm t := by
  rw [isNormalizedSeries_iff] at hs
  ext x
  simp [ppI, hs, sub_eq_add_neg]

theorem ppR_eq {n : ℕ} (t : ZMod n) (s : Series n) :
    ppR t s = transposePerm t * mirrorInvolution s := by
  ext x
  simp [ppR]

theorem ppRI_eq {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    ppRI t s = transposePerm t * invertAboutPerm (s 0) * mirrorInvolution s := by
  ext x
  simp [ppRI]

theorem ppRI_eq_of_normalized {n : ℕ} [NeZero n] (t : ZMod n) {s : Series n}
    (hs : IsNormalizedSeries s) :
    ppRI t s = invTransPerm t * mirrorInvolution s := by
  rw [isNormalizedSeries_iff] at hs
  ext x
  simp [ppRI, hs, sub_eq_add_neg]

theorem ppRI_eq_ppRIFixed {n : ℕ} [NeZero n] (t : ZMod n) {s : Series n}
    (hs : IsNormalizedSeries s) :
    ppRI t s = ppRIFixed t s :=
  ppRI_eq_of_normalized t hs

/-! ### Commutativity and RI / IR duality (Sections 4.1 and 4.3) -/

/-- Inversion and transposition commute on any series (Section 4.1). -/
theorem inversion_transpose_comm {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    inversionSeries 0 (primeSeries t s) = primeSeries t (inversionSeries 0 s) := by
  ext i
  simp only [inversionSeries_apply, primeSeries_apply, add_zero]
  ring

/-- Retrogradation and transposition commute on any series (Section 4.3). -/
theorem retrograde_transpose_comm {n : ℕ} (t : ZMod n) (s : Series n) :
    retrogradeSeries 0 (primeSeries t s) = primeSeries t (retrogradeSeries 0 s) := by
  ext i
  simp

/-- Inversion and retrogradation do not commute in general (Section 4.3): witnessed at `n = 3`. -/
theorem not_inversion_retrograde_comm :
    ∃ s : Series 3,
      retrogradeInversionSeries 0 s ≠ inversionRetrogradeSeries 0 s := by
  refine ⟨Equiv.refl (Fin 3), ?_⟩
  intro h
  have h0 := Equiv.congr_fun h 0
  have h1 : retrogradeInversionSeries 0 (Equiv.refl (Fin 3)) 0 = (1 : ZMod 3) := by decide
  have h2 : inversionRetrogradeSeries 0 (Equiv.refl (Fin 3)) 0 = (2 : ZMod 3) := by decide
  rw [h1, h2] at h0
  exact absurd h0 (by decide)

/-- Applying `RI_t` followed by `IR_{-t}` recovers the original series (Section 4.3). -/
theorem inversionRetrogradeSeries_retrogradeInversionSeries {n : ℕ} [NeZero n] (t : ZMod n)
    (s : Series n) :
    inversionRetrogradeSeries (-t) (retrogradeInversionSeries t s) = s := by
  ext i
  simp only [inversionRetrogradeSeries_apply, retrogradeInversionSeries_apply, Fin.rev_rev]
  ring

/-- Applying `IR_{-t}` followed by `RI_t` recovers the original series (Section 4.3). -/
theorem retrogradeInversionSeries_inversionRetrogradeSeries {n : ℕ} [NeZero n] (t : ZMod n)
    (s : Series n) :
    retrogradeInversionSeries t (inversionRetrogradeSeries (-t) s) = s := by
  ext i
  simp only [retrogradeInversionSeries_apply, inversionRetrogradeSeries_apply, Fin.rev_rev]
  ring

/-- The bijection `RI_t` between all `n`-note series with inverse `IR_{-t}` (Section 4.3). -/
def riToIREquiv {n : ℕ} [NeZero n] (t : ZMod n) : Series n ≃ Series n where
  toFun := retrogradeInversionSeries t
  invFun := inversionRetrogradeSeries (-t)
  left_inv := inversionRetrogradeSeries_retrogradeInversionSeries t
  right_inv := retrogradeInversionSeries_inversionRetrogradeSeries t

@[simp]
theorem riToIREquiv_apply {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    riToIREquiv t s = retrogradeInversionSeries t s := by
  rfl

@[simp]
theorem riToIREquiv_symm_apply {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    (riToIREquiv t).symm s = inversionRetrogradeSeries (-t) s := by
  rfl

/-- The proliferating permutation of `B = RI_t(A)` under `IR_{-t}` is the inverse of the
proliferating permutation of `A` under `RI_t` (Section 4.3). -/
theorem ppIR_retrogradeInversionSeries {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    ppIR (-t) (retrogradeInversionSeries t s) = (ppRI t s)⁻¹ := by
  unfold ppIR ppRI
  rw [inversionRetrogradeSeries_retrogradeInversionSeries, proliferatingPerm_symm]

/-- Therefore `riToIREquiv t` is a bijection on series preserving the full cycle structure of
`RI_t` and `IR_{-t}` (Section 4.3). -/
theorem fullCycleType_ppIR_riToIREquiv {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    (ppIR (-t) (riToIREquiv t s)).fullCycleType = (ppRI t s).fullCycleType := by
  rw [riToIREquiv_apply, ppIR_retrogradeInversionSeries, Equiv.Perm.fullCycleType_inv]

/-- The cycle structures obtainable by `RI_t` coincide with those obtainable by `IR_{-t}`. -/
theorem obtainable_fullCycleType_ppRI_iff_ppIR {n : ℕ} [NeZero n] (t : ZMod n) (μ : Multiset ℕ) :
    (∃ s : Series n, (ppRI t s).fullCycleType = μ) ↔
      ∃ s : Series n, (ppIR (-t) s).fullCycleType = μ := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨riToIREquiv t s, (fullCycleType_ppIR_riToIREquiv t s).trans hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨(riToIREquiv t).symm s, ?_⟩
    rw [← fullCycleType_ppIR_riToIREquiv t ((riToIREquiv t).symm s), Equiv.apply_symm_apply, hs]

/-! ### Cycle-structure predicates for RI and R (Sections 4.3 and 4.4) -/

/-- A multiset of positive integers summing to `n` (an integer partition of `n`). -/
def IsPartitionOf (n : ℕ) (μ : Multiset ℕ) : Prop :=
  μ.sum = n ∧ ∀ c ∈ μ, 0 < c

theorem isPartitionOf_iff (n : ℕ) (μ : Multiset ℕ) :
    IsPartitionOf n μ ↔ μ.sum = n ∧ ∀ c ∈ μ, 0 < c := by
  rfl

/-- Every permutation's `fullCycleType` is a partition of the cardinality of its domain. -/
theorem isPartitionOf_fullCycleType {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    IsPartitionOf (Fintype.card α) σ.fullCycleType :=
  ⟨Equiv.Perm.sum_fullCycleType σ, fun _ hc => Equiv.Perm.pos_of_mem_fullCycleType hc⟩

/-- Obtainable cycle structures for `RI` with `n` even and `t` odd (Section 4.3.1):
every cycle of a partition of `n / 2` repeated twice. -/
def IsRIStructureEvenOdd (n : ℕ) (μ : Multiset ℕ) : Prop :=
  ∃ ν : Multiset ℕ, IsPartitionOf (n / 2) ν ∧ μ = ν + ν

theorem isRIStructureEvenOdd_iff (n : ℕ) (μ : Multiset ℕ) :
    IsRIStructureEvenOdd n μ ↔ ∃ ν : Multiset ℕ, IsPartitionOf (n / 2) ν ∧ μ = ν + ν := by
  rfl

/-- Obtainable cycle structures for `RI` with `n` even and `t` even (Section 4.3.2):
one even cycle of length `k` (`0 < k ≤ n`) plus every cycle of a partition of `(n - k) / 2`
repeated twice. -/
def IsRIStructureEvenEven (n : ℕ) (μ : Multiset ℕ) : Prop :=
  ∃ k : ℕ, ∃ ν : Multiset ℕ,
    Even k ∧ 0 < k ∧ k ≤ n ∧ IsPartitionOf ((n - k) / 2) ν ∧ μ = k ::ₘ (ν + ν)

theorem isRIStructureEvenEven_iff (n : ℕ) (μ : Multiset ℕ) :
    IsRIStructureEvenEven n μ ↔
      ∃ k : ℕ, ∃ ν : Multiset ℕ,
        Even k ∧ 0 < k ∧ k ≤ n ∧ IsPartitionOf ((n - k) / 2) ν ∧ μ = k ::ₘ (ν + ν) := by
  rfl

/-- Obtainable cycle structures for `RI` with `n` odd and `t = 0` on normalized series
(Section 4.3.3): `{1}` when `n = 1`, or one odd cycle of length `k > 2` (`k ≤ n`) plus every cycle
of a partition of `(n - k) / 2` repeated twice. -/
def IsRIStructureOddZero (n : ℕ) (μ : Multiset ℕ) : Prop :=
  (n = 1 ∧ μ = {1}) ∨
    ∃ k : ℕ, ∃ ν : Multiset ℕ,
      Odd k ∧ 2 < k ∧ k ≤ n ∧ IsPartitionOf ((n - k) / 2) ν ∧ μ = k ::ₘ (ν + ν)

theorem isRIStructureOddZero_iff (n : ℕ) (μ : Multiset ℕ) :
    IsRIStructureOddZero n μ ↔
      (n = 1 ∧ μ = {1}) ∨
        ∃ k : ℕ, ∃ ν : Multiset ℕ,
          Odd k ∧ 2 < k ∧ k ≤ n ∧ IsPartitionOf ((n - k) / 2) ν ∧ μ = k ::ₘ (ν + ν) := by
  rfl

/-- Obtainable cycle structures for `RI` with `n` odd and `t ≠ 0` (Section 4.3.4):
one odd cycle of length `k` (`k ≤ n`, including `k = 1`) plus every cycle of a partition of
`(n - k) / 2` repeated twice. -/
def IsRIStructureOddNonzero (n : ℕ) (μ : Multiset ℕ) : Prop :=
  ∃ k : ℕ, ∃ ν : Multiset ℕ,
    Odd k ∧ k ≤ n ∧ IsPartitionOf ((n - k) / 2) ν ∧ μ = k ::ₘ (ν + ν)

theorem isRIStructureOddNonzero_iff (n : ℕ) (μ : Multiset ℕ) :
    IsRIStructureOddNonzero n μ ↔
      ∃ k : ℕ, ∃ ν : Multiset ℕ,
        Odd k ∧ k ≤ n ∧ IsPartitionOf ((n - k) / 2) ν ∧ μ = k ::ₘ (ν + ν) := by
  rfl

/-- Obtainable cycle structures for `R` with `gcd(n, t) = 1` (Section 4.4.3):
Condition 1 (`μ.card ≤ n / 2 + 1`) and Condition 2 (parity of even-length cycles). -/
def IsRCoprimeStructure (n : ℕ) (μ : Multiset ℕ) : Prop :=
  IsPartitionOf n μ ∧
    μ.card ≤ n / 2 + 1 ∧
    (Even (μ.filter Even).card ↔ n % 4 = 1 ∨ n % 4 = 2)

theorem isRCoprimeStructure_iff (n : ℕ) (μ : Multiset ℕ) :
    IsRCoprimeStructure n μ ↔
      IsPartitionOf n μ ∧
        μ.card ≤ n / 2 + 1 ∧
        (Even (μ.filter Even).card ↔ n % 4 = 1 ∨ n % 4 = 2) := by
  rfl

end

end Papers.arxiv_2601_22176
