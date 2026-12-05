module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24056.LatticeDynamics

/-!
# Tropical Duality, Finite-State Profile Reductions, and Support Observables

This module defines the canonical initial configurations, height observables, capped finite-state
truncations, and tropical `(max, +)` duality for finite-box ballistic deposition and next-arrival
processes:

* `seedProfile`, `flatBoxProfile`: seed configuration `δ_{x₀}` (`0` at `x₀`, `-∞` elsewhere) and
  flat finite-box configuration `0` on `S`, `-∞` elsewhere.
* `capProfile`, `capProfile_naUpdate`, `le_sup_capProfile_iff`: height truncation onto
  `{⊥, 0, …, n}` commuting with autonomous updates.
* `supportFinset`, `supportRadius`, `boxHeightSup`, `card_supportFinset_le`: active support `S_t`,
  `ℓ^1` support radius `R_t`, maximum height `H_t`, and the volume bound `|S| ≤ (2 R + 1)^d`.
* `tropicalPair`, `tropicalPair_bdUpdate_eq`, `applyBDUpdates_flat_eval_eq_sup_reverse`:
  exact `(max, +)` adjointness between `bdUpdate` and `naUpdate`, yielding deterministic duality
  between `f(xs, x₀)` and the supremum of time-reversed `η(xs.reverse)`.

## Main declarations

* `Papers.«arxiv-2609.24056».seedProfile`, `Papers.«arxiv-2609.24056».flatBoxProfile`
* `Papers.«arxiv-2609.24056».capProfile`, `Papers.«arxiv-2609.24056».capProfile_naUpdate`,
  `Papers.«arxiv-2609.24056».le_sup_capProfile_iff`
* `Papers.«arxiv-2609.24056».supportFinset`, `Papers.«arxiv-2609.24056».supportRadius`,
  `Papers.«arxiv-2609.24056».boxHeightSup`, `Papers.«arxiv-2609.24056».card_supportFinset_le`,
  `Papers.«arxiv-2609.24056».boxHeightSup_naUpdate_le`
* `Papers.«arxiv-2609.24056».tropicalPair`, `Papers.«arxiv-2609.24056».tropicalPair_bdUpdate_eq`,
  `Papers.«arxiv-2609.24056».tropicalPair_applyBDUpdates_eq`,
  `Papers.«arxiv-2609.24056».applyBDUpdates_flat_eval_eq_sup_reverse`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- `eq:seed_initial_configuration` (L62–69), `S_t`, `R_t`, `H_t` (L203–204),
  `|S_{T_n}| ≤ (2 R_{T_n} + 1)^d` (L386), `η_{T_n} ≤ n` (L358, L392).

## Formalization notes

None.
-/

public section

open SimpleGraph Combinatorics.Grid ProbabilityTheory

namespace Papers.arxiv_2609_24056

section TropicalDuality

variable {V : Type*}

section ProfilesAndBounds

/-- Pointwise seed configuration `δ_{x₀}` equal to `0` at `x₀` and `⊥` (`-∞`) elsewhere. -/
def seedProfile [DecidableEq V] {α : Type*} [Zero α] (x₀ : V) (z : V) : WithBot α :=
  if z = x₀ then (0 : WithBot α) else ⊥

/-- Evaluation of `seedProfile` at the seed site `x₀`. -/
@[simp, grind =]
theorem seedProfile_self [DecidableEq V] {α : Type*} [Zero α] (x₀ : V) :
    seedProfile (α := α) x₀ x₀ = (0 : WithBot α) := by
  rw [seedProfile, ite_eq_left rfl]

/-- Evaluation of `seedProfile` off the seed site `x₀`. -/
@[simp]
theorem seedProfile_of_ne [DecidableEq V] {α : Type*} [Zero α] {x₀ z : V} (hz : z ≠ x₀) :
    seedProfile (α := α) x₀ z = ⊥ := by
  rw [seedProfile, ite_eq_right hz]

/-- A next-arrival update at any site `x ≠ x₀` leaves `seedProfile x₀` unchanged. -/
theorem naUpdate_seedProfile_of_ne [DecidableEq V] {α : Type*} [AddCommMonoid α] [One α]
    [LinearOrder α] (adj : V → Finset V) {x₀ x : V} (hx : x ≠ x₀) :
    naUpdate adj x (seedProfile (α := α) x₀) = seedProfile (α := α) x₀ := by
  ext z
  by_cases hzx : z = x
  · subst hzx; simp [hx]
  · by_cases hadj : z ∈ adj x
    · rw [naUpdate_def, ite_eq_right hzx, ite_eq_left hadj]
      simp [hx]
    · rw [naUpdate_of_notMem adj hzx hadj]

/-- Flat initial configuration equal to `0` on `S : Finset V` and `⊥` outside `S`. -/
def flatBoxProfile [DecidableEq V] {α : Type*} [Zero α] (S : Finset V) (z : V) : WithBot α :=
  if z ∈ S then (0 : WithBot α) else ⊥

/-- Evaluation of `flatBoxProfile` on `z ∈ S`. -/
@[simp]
theorem flatBoxProfile_of_mem [DecidableEq V] {α : Type*} [Zero α] {S : Finset V} {z : V}
    (hz : z ∈ S) : flatBoxProfile (α := α) S z = (0 : WithBot α) := by
  rw [flatBoxProfile, ite_eq_left hz]

/-- Evaluation of `flatBoxProfile` on `z ∉ S`. -/
@[simp]
theorem flatBoxProfile_of_notMem [DecidableEq V] {α : Type*} [Zero α] {S : Finset V} {z : V}
    (hz : z ∉ S) : flatBoxProfile (α := α) S z = ⊥ := by
  rw [flatBoxProfile, ite_eq_right hz]

/-- Monotonicity of `flatBoxProfile` in `S`. -/
theorem flatBoxProfile_mono [DecidableEq V] {α : Type*} [Zero α] [LinearOrder α]
    {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    flatBoxProfile (α := α) S₁ ≤ flatBoxProfile (α := α) S₂ := fun z ↦ by
  by_cases hz : z ∈ S₁
  · simp [hz, h hz]
  · simp [hz]

/-- Decomposition `flatBoxProfile S = S.sup seedProfile`. -/
theorem flatBoxProfile_eq_sup_seedProfile [DecidableEq V] {α : Type*} [Zero α] [LinearOrder α]
    (S : Finset V) : flatBoxProfile (α := α) S = S.sup (seedProfile (α := α)) := by
  ext z
  rw [Finset.sup_apply]
  by_cases hz : z ∈ S
  · rw [flatBoxProfile_of_mem hz]
    apply le_antisymm
    · calc (0 : WithBot α) = seedProfile z z := (seedProfile_self z).symm
        _ ≤ S.sup (fun y ↦ seedProfile y z) := Finset.le_sup (f := fun y ↦ seedProfile y z) hz
    · refine Finset.sup_le fun y _ ↦ ?_
      by_cases hyz : z = y
      · subst hyz; simp
      · simp [hyz]
  · rw [flatBoxProfile_of_notMem hz]
    apply le_antisymm
    · exact bot_le
    · refine Finset.sup_le fun y hy ↦ ?_
      have hyz : z ≠ y := by rintro rfl; exact hz hy
      simp [hyz]

/-- Height-capped profile `min (η z) n` onto `{⊥, 0, …, n}`. -/
def capProfile (n : ℕ) (η : V → WithBot ℕ) (z : V) : WithBot ℕ :=
  min (η z) (n : WithBot ℕ)

/-- Definitional expansion of `capProfile`. -/
theorem capProfile_def (n : ℕ) (η : V → WithBot ℕ) (z : V) :
    capProfile n η z = min (η z) (n : WithBot ℕ) := by rfl

/-- Pointwise evaluation of `capProfile`. -/
@[simp, grind =]
theorem capProfile_apply (n : ℕ) (η : V → WithBot ℕ) (z : V) :
    capProfile n η z = min (η z) (n : WithBot ℕ) := by rfl

/-- `capProfile` is monotone in `η`. -/
theorem capProfile_mono (n : ℕ) {η₁ η₂ : V → WithBot ℕ} (h : η₁ ≤ η₂) :
    capProfile n η₁ ≤ capProfile n η₂ := fun z ↦ min_le_min_right _ (h z)

/-- Helper: `min (a + 1) n = min (min a n + 1) n` in `WithBot ℕ`. -/
private theorem min_add_one_eq (n : ℕ) (a : WithBot ℕ) :
    min (a + 1) (n : WithBot ℕ) = min (min a (n : WithBot ℕ) + 1) (n : WithBot ℕ) := by
  rcases le_total a (n : WithBot ℕ) with h | h
  · rw [min_eq_left h]
  · have hn1 : (n : WithBot ℕ) ≤ (n : WithBot ℕ) + 1 := self_le_add_one (Nat.zero_le 1) _
    have ha1 : (n : WithBot ℕ) ≤ a + 1 := hn1.trans (add_le_add_left h 1)
    rw [min_eq_right h, min_eq_right ha1, min_eq_right hn1]

/-- `capProfile n` commutes with `naUpdate`: `capProfile n (naUpdate adj x₀ η) =
capProfile n (naUpdate adj x₀ (capProfile n η))`. -/
theorem capProfile_naUpdate [DecidableEq V] (n : ℕ) (adj : V → Finset V) (x₀ : V)
    (η : V → WithBot ℕ) :
    capProfile n (naUpdate adj x₀ η) = capProfile n (naUpdate adj x₀ (capProfile n η)) := by
  ext z
  by_cases hzx : z = x₀
  · subst hzx
    simp only [capProfile_apply, naUpdate_self]
    exact min_add_one_eq n (η z)
  · by_cases hadj : z ∈ adj x₀
    · rw [capProfile_apply, capProfile_apply, naUpdate_def, ite_eq_right hzx, ite_eq_left hadj,
        naUpdate_def, ite_eq_right hzx, ite_eq_left hadj, capProfile_apply, capProfile_apply]
      rw [min_max_distrib_right, min_max_distrib_right, min_assoc, min_self, min_assoc, min_self]
    · simp only [capProfile_apply, naUpdate_of_notMem adj hzx hadj]
      rw [min_assoc, min_self]

/-- `capProfile n` commutes with `applyUpdates`. -/
theorem capProfile_applyUpdates [DecidableEq V] (n : ℕ) (adj : V → Finset V) (xs : List V)
    (η : V → WithBot ℕ) :
    capProfile n (applyUpdates adj xs η) =
      capProfile n (applyUpdates adj xs (capProfile n η)) := by
  induction xs generalizing η with
  | nil =>
    ext z
    simp only [applyUpdates_nil, capProfile_apply]
    rw [min_assoc, min_self]
  | cons x xs ih =>
    rw [applyUpdates_cons, ih, capProfile_naUpdate, ← ih, ← applyUpdates_cons]

/-- `capProfile n` preserves the threshold `n ≤ S.sup ·`. -/
theorem le_sup_capProfile_iff (n : ℕ) {S : Finset V} (hS : S.Nonempty) (η : V → WithBot ℕ) :
    (n : WithBot ℕ) ≤ S.sup (capProfile n η) ↔ (n : WithBot ℕ) ≤ S.sup η := by
  constructor
  · intro h
    obtain ⟨z, hz, hle⟩ := Finset.exists_mem_eq_sup S hS (capProfile n η)
    have hzn : (n : WithBot ℕ) ≤ capProfile n η z := hle ▸ h
    exact (hzn.trans (min_le_left _ _)).trans (Finset.le_sup hz)
  · intro h
    obtain ⟨z, hz, hle⟩ := Finset.exists_mem_eq_sup S hS η
    have hzn : (n : WithBot ℕ) ≤ η z := hle ▸ h
    exact (le_min hzn le_rfl).trans (Finset.le_sup (f := capProfile n η) hz)

/-- Active support finset `{x ∈ S | (0 : WithBot ℕ) ≤ η x}` inside `S : Finset V`. -/
def supportFinset (S : Finset V) (η : V → WithBot ℕ) : Finset V :=
  S.filter fun x ↦ (0 : WithBot ℕ) ≤ η x

/-- Membership characterization for `supportFinset`. -/
@[simp, grind =]
theorem mem_supportFinset_iff {S : Finset V} {η : V → WithBot ℕ} {x : V} :
    x ∈ supportFinset S η ↔ x ∈ S ∧ (0 : WithBot ℕ) ≤ η x := by
  simp [supportFinset]

/-- `⊥ < a ↔ (0 : WithBot ℕ) ≤ a` for `a : WithBot ℕ`. -/
theorem bot_lt_iff_zero_le (a : WithBot ℕ) : ⊥ < a ↔ (0 : WithBot ℕ) ≤ a := by
  cases a <;> simp

/-- `supportFinset` is monotone in `η`. -/
theorem supportFinset_mono (S : Finset V) {η₁ η₂ : V → WithBot ℕ} (h : η₁ ≤ η₂) :
    supportFinset S η₁ ⊆ supportFinset S η₂ := fun x hx ↦ by
  rw [mem_supportFinset_iff] at hx ⊢
  exact ⟨hx.1, hx.2.trans (h x)⟩

/-- `supportFinset` is monotone in `S` when `η₁ ≤ η₂`. -/
theorem supportFinset_mono_both {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) {η₁ η₂ : V → WithBot ℕ}
    (hη : η₁ ≤ η₂) : supportFinset S₁ η₁ ⊆ supportFinset S₂ η₂ := fun x hx ↦ by
  rw [mem_supportFinset_iff] at hx ⊢
  exact ⟨hS hx.1, hx.2.trans (hη x)⟩

/-- Lattice `ℓ^1` radius `R = sup_{x ∈ supportFinset S η} ‖x‖_1` on `Fin d → ℤ`. -/
def supportRadius {d : ℕ} (S : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → WithBot ℕ) : ℕ :=
  (supportFinset S η).sup intL1Norm

/-- Definitional expansion of `supportRadius`. -/
theorem supportRadius_def {d : ℕ} (S : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → WithBot ℕ) :
    supportRadius S η = (supportFinset S η).sup intL1Norm := by rfl

/-- `supportRadius` is monotone in `S` and `η`. -/
theorem supportRadius_mono {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    {η₁ η₂ : (Fin d → ℤ) → WithBot ℕ} (hη : η₁ ≤ η₂) :
    supportRadius S₁ η₁ ≤ supportRadius S₂ η₂ :=
  Finset.sup_mono (supportFinset_mono_both hS hη)

/-- Every site in `supportFinset S η` has `intL1Norm x ≤ supportRadius S η`, hence lies in
`latticeBox d (supportRadius S η)`. -/
theorem supportFinset_subset_latticeBox {d : ℕ} (S : Finset (Fin d → ℤ))
    (η : (Fin d → ℤ) → WithBot ℕ) :
    supportFinset S η ⊆ latticeBox d (supportRadius S η) := by
  intro x hx
  rw [mem_latticeBox_iff]
  exact (siteInfNorm_le_intL1Norm x).trans (Finset.le_sup (f := intL1Norm) hx)

/-- Bounding the support cardinality by `(2 * R + 1)^d`. -/
theorem card_supportFinset_le {d : ℕ} (S : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → WithBot ℕ) :
    (supportFinset S η).card ≤ (2 * supportRadius S η + 1) ^ d :=
  (Finset.card_le_card (supportFinset_subset_latticeBox S η)).trans_eq
    (card_latticeBox d (supportRadius S η))

/-- Maximum height of `η` over `S` as a natural number (returning `0` when all sites are `⊥`). -/
def boxHeightSup (S : Finset V) (η : V → WithBot ℕ) : ℕ :=
  (S.sup η).unbotD 0

/-- Definitional expansion of `boxHeightSup`. -/
theorem boxHeightSup_def (S : Finset V) (η : V → WithBot ℕ) :
    boxHeightSup S η = (S.sup η).unbotD 0 := by rfl

/-- `boxHeightSup` is monotone in `S` and `η`. -/
theorem boxHeightSup_mono {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) {η₁ η₂ : V → WithBot ℕ}
    (hη : η₁ ≤ η₂) : boxHeightSup S₁ η₁ ≤ boxHeightSup S₂ η₂ := by
  rw [boxHeightSup_def, boxHeightSup_def]
  have hsup : S₁.sup η₁ ≤ S₂.sup η₂ :=
    (Finset.sup_mono hS).trans (Finset.sup_mono_fun fun x _ ↦ hη x)
  cases h1 : S₁.sup η₁ <;> cases h2 : S₂.sup η₂ <;> simp_all

/-- For `k ≥ 1`, `k ≤ boxHeightSup S η` if and only if `(k : WithBot ℕ) ≤ S.sup η`. -/
theorem le_boxHeightSup_iff {S : Finset V} {η : V → WithBot ℕ} {k : ℕ} (hk : 1 ≤ k) :
    k ≤ boxHeightSup S η ↔ (k : WithBot ℕ) ≤ S.sup η := by
  rw [boxHeightSup_def]
  cases h : S.sup η with
  | bot => simp; omega
  | coe m =>
    rw [WithBot.unbotD_coe]
    exact WithBot.coe_le_coe.symm

/-- Every site in `S` has `η x ≤ boxHeightSup S η`. -/
theorem apply_le_boxHeightSup {S : Finset V} {η : V → WithBot ℕ} {x : V} (hx : x ∈ S) :
    η x ≤ (boxHeightSup S η : WithBot ℕ) := by
  rw [boxHeightSup_def]
  have hle : η x ≤ S.sup η := Finset.le_sup hx
  cases h : S.sup η with
  | bot => rw [h] at hle; exact hle.trans bot_le
  | coe m =>
    rw [h] at hle
    rwa [WithBot.unbotD_coe]

/-- Every single `naUpdate` at a site `x₀ ∈ S` (or outside `S` and disjoint from `adj x₀` on `S`)
increases `boxHeightSup S` by at most `1`. -/
theorem boxHeightSup_naUpdate_le [DecidableEq V] (S : Finset V) (adj : V → Finset V) {x₀ : V}
    (hx₀ : x₀ ∈ S ∨ (x₀ ∉ S ∧ Disjoint S (adj x₀))) (η : V → WithBot ℕ) :
    boxHeightSup S (naUpdate adj x₀ η) ≤ boxHeightSup S η + 1 := by
  rcases hx₀ with hxS | ⟨hxnot, hdisj⟩
  · have hle : S.sup (naUpdate adj x₀ η) ≤ ((boxHeightSup S η + 1 : ℕ) : WithBot ℕ) := by
      refine Finset.sup_le fun z hz ↦ ?_
      have hz_le : η z ≤ (boxHeightSup S η : WithBot ℕ) := apply_le_boxHeightSup hz
      have hx_le : η x₀ ≤ (boxHeightSup S η : WithBot ℕ) := apply_le_boxHeightSup hxS
      have h1 : (boxHeightSup S η : WithBot ℕ) ≤ ((boxHeightSup S η + 1 : ℕ) : WithBot ℕ) :=
        WithBot.coe_le_coe.mpr (Nat.le_succ _)
      by_cases hzx : z = x₀
      · subst hzx
        rw [naUpdate_self, Nat.cast_succ]
        exact add_le_add_left hx_le 1
      · by_cases hadj : z ∈ adj x₀
        · rw [naUpdate_def, ite_eq_right hzx, ite_eq_left hadj]
          exact (max_le hz_le hx_le).trans h1
        · rw [naUpdate_of_notMem adj hzx hadj]
          exact hz_le.trans h1
    cases hsup : S.sup (naUpdate adj x₀ η) with
    | bot => rw [boxHeightSup_def, hsup]; simp
    | coe m =>
      rw [hsup] at hle
      rw [boxHeightSup_def, hsup, WithBot.unbotD_coe]
      exact WithBot.coe_le_coe.mp hle
  · have heq : S.sup (naUpdate adj x₀ η) = S.sup η := Finset.sup_congr rfl fun z hz ↦ by
      have hne : z ≠ x₀ := by rintro rfl; exact hxnot hz
      have hnot : z ∉ adj x₀ := Finset.disjoint_left.mp hdisj hz
      exact naUpdate_of_notMem adj hne hnot η
    rw [boxHeightSup_def, heq, ← boxHeightSup_def]
    exact Nat.le_succ _

/-- Tropical `(max, +)` pairing `sup_{z ∈ S} (η z + ξ z)` on a finite domain `S : Finset V`. -/
def tropicalPair {α : Type*} [Add α] [LinearOrder α] (S : Finset V)
    (η ξ : V → WithBot α) : WithBot α :=
  S.sup fun z ↦ η z + ξ z

/-- Definitional expansion of `tropicalPair`. -/
theorem tropicalPair_def {α : Type*} [Add α] [LinearOrder α] (S : Finset V)
    (η ξ : V → WithBot α) : tropicalPair S η ξ = S.sup fun z ↦ η z + ξ z := by rfl

/-- Pointwise lower bound on `tropicalPair`. -/
theorem le_tropicalPair {α : Type*} [Add α] [LinearOrder α] {S : Finset V}
    {η ξ : V → WithBot α} {z : V} (hz : z ∈ S) :
    η z + ξ z ≤ tropicalPair S η ξ := by
  rw [tropicalPair_def]
  exact Finset.le_sup (f := fun w ↦ η w + ξ w) hz

/-- Evaluating `tropicalPair S (seedProfile x₀) ξ` at `x₀ ∈ S` recovers `ξ x₀`. -/
@[simp]
theorem tropicalPair_seedProfile_left [DecidableEq V] {α : Type*} [AddCommMonoid α]
    [LinearOrder α] {S : Finset V} {x₀ : V} (hx₀ : x₀ ∈ S) (ξ : V → WithBot α) :
    tropicalPair S (seedProfile x₀) ξ = ξ x₀ := by
  apply le_antisymm
  · rw [tropicalPair_def]
    refine Finset.sup_le fun z _ ↦ ?_
    by_cases hz : z = x₀
    · subst hz; simp
    · simp [hz]
  · calc ξ x₀ = seedProfile x₀ x₀ + ξ x₀ := by simp
      _ ≤ tropicalPair S (seedProfile x₀) ξ := le_tropicalPair hx₀

/-- Evaluating `tropicalPair S η (flatBoxProfile S)` recovers `S.sup η`. -/
@[simp]
theorem tropicalPair_flatBoxProfile_right [DecidableEq V] {α : Type*} [AddCommMonoid α]
    [LinearOrder α] (S : Finset V) (η : V → WithBot α) :
    tropicalPair S η (flatBoxProfile S) = S.sup η := by
  rw [tropicalPair_def]
  refine Finset.sup_congr rfl fun z hz ↦ by simp [hz]

/-- Helper: adding `a : WithBot α` distributes over binary `max` in `WithBot α`. -/
private theorem withBot_add_max {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddLeftMono α] (a b c : WithBot α) :
    a + max b c = max (a + b) (a + c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add_right h a)]
  · rw [max_eq_left h, max_eq_left (add_le_add_right h a)]

/-- Helper: adding `c` on the right distributes over `max` in `WithBot α`. -/
private theorem withBot_max_add {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddRightMono α] (a b c : WithBot α) :
    max a b + c = max (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add_left h c)]
  · rw [max_eq_left h, max_eq_left (add_le_add_left h c)]

/-- Helper: adding `a : WithBot α` distributes over `Finset.sup` on `WithBot α`. -/
private theorem withBot_add_finset_sup {ι α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddLeftMono α] (s : Finset ι) (a : WithBot α) (f : ι → WithBot α) :
    a + s.sup f = s.sup fun y ↦ a + f y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert y s hy ih =>
    simp only [Finset.sup_insert, ← ih]
    exact withBot_add_max a (f y) (s.sup f)

/-- **Tropical `(max, +)` adjointness**: on any finite domain `S` closed under an irreflexive
neighbor relation `adj`, `naUpdate adj x₀` is the exact tropical adjoint of `bdUpdate adj x₀`
for every `x₀ ∈ S`. -/
theorem tropicalPair_bdUpdate_eq [DecidableEq V] {α : Type*} [AddCommMonoid α] [One α]
    [LinearOrder α] [AddLeftMono α] [AddRightMono α] {S : Finset V} (adj : V → Finset V)
    (hirr : ∀ x, x ∉ adj x) (hclosed : ∀ x ∈ S, ∀ y ∈ adj x, y ∈ S)
    {x₀ : V} (hx₀ : x₀ ∈ S) (η ξ : V → WithBot α) :
    tropicalPair S η (bdUpdate adj x₀ ξ) = tropicalPair S (naUpdate adj x₀ η) ξ := by
  apply le_antisymm
  · rw [tropicalPair_def]
    refine Finset.sup_le fun z hz ↦ ?_
    by_cases hzx : z = x₀
    · subst hzx
      rw [bdUpdate_self, nextArrivalSurface_def, withBot_add_max, withBot_add_finset_sup]
      refine max_le ?_ (Finset.sup_le fun y hy ↦ ?_)
      · calc η z + (ξ z + 1) = (η z + 1) + ξ z := by
              rw [← add_assoc, add_right_comm (η z) (ξ z) 1]
          _ = naUpdate adj z η z + ξ z := by rw [naUpdate_self]
          _ ≤ tropicalPair S (naUpdate adj z η) ξ := le_tropicalPair hx₀
      · have hyS : y ∈ S := hclosed z hx₀ y hy
        calc η z + ξ y ≤ max (η y) (η z) + ξ y := add_le_add_left (le_max_right _ _) _
          _ = naUpdate adj z η y + ξ y := by rw [naUpdate_of_mem adj hirr hy]
          _ ≤ tropicalPair S (naUpdate adj z η) ξ := le_tropicalPair hyS
    · rw [bdUpdate_of_ne adj hzx]
      by_cases hadj : z ∈ adj x₀
      · calc η z + ξ z ≤ max (η z) (η x₀) + ξ z := add_le_add_left (le_max_left _ _) _
          _ = naUpdate adj x₀ η z + ξ z := by rw [naUpdate_of_mem adj hirr hadj]
          _ ≤ tropicalPair S (naUpdate adj x₀ η) ξ := le_tropicalPair hz
      · calc η z + ξ z = naUpdate adj x₀ η z + ξ z := by rw [naUpdate_of_notMem adj hzx hadj]
          _ ≤ tropicalPair S (naUpdate adj x₀ η) ξ := le_tropicalPair hz
  · rw [tropicalPair_def]
    refine Finset.sup_le fun z hz ↦ ?_
    by_cases hzx : z = x₀
    · subst hzx
      rw [naUpdate_self]
      calc (η z + 1) + ξ z = η z + (ξ z + 1) := by
            rw [← add_assoc, add_right_comm (η z) 1 (ξ z)]
        _ ≤ η z + nextArrivalSurface adj ξ z := by
            rw [nextArrivalSurface_def]; exact add_le_add_right (le_max_left _ _) _
        _ = η z + bdUpdate adj z ξ z := by rw [bdUpdate_self]
        _ ≤ tropicalPair S η (bdUpdate adj z ξ) := le_tropicalPair hx₀
    · by_cases hadj : z ∈ adj x₀
      · rw [naUpdate_of_mem adj hirr hadj, withBot_max_add]
        refine max_le ?_ ?_
        · calc η z + ξ z = η z + bdUpdate adj x₀ ξ z := by rw [bdUpdate_of_ne adj hzx]
            _ ≤ tropicalPair S η (bdUpdate adj x₀ ξ) := le_tropicalPair hz
        · calc η x₀ + ξ z ≤ η x₀ + (adj x₀).sup ξ := add_le_add_right (Finset.le_sup hadj) _
            _ ≤ η x₀ + nextArrivalSurface adj ξ x₀ := by
                rw [nextArrivalSurface_def]; exact add_le_add_right (le_max_right _ _) _
            _ = η x₀ + bdUpdate adj x₀ ξ x₀ := by rw [bdUpdate_self]
            _ ≤ tropicalPair S η (bdUpdate adj x₀ ξ) := le_tropicalPair hx₀
      · rw [naUpdate_of_notMem adj hzx hadj]
        calc η z + ξ z = η z + bdUpdate adj x₀ ξ z := by rw [bdUpdate_of_ne adj hzx]
          _ ≤ tropicalPair S η (bdUpdate adj x₀ ξ) := le_tropicalPair hz

/-- Finite-sequence tropical duality: `⟪η, applyBDUpdates adj xs ξ⟫ =
⟪applyUpdates adj xs.reverse η, ξ⟫` for any sequence `xs` of sites in `S`. -/
theorem tropicalPair_applyBDUpdates_eq [DecidableEq V] {α : Type*} [AddCommMonoid α] [One α]
    [LinearOrder α] [AddLeftMono α] [AddRightMono α] {S : Finset V} (adj : V → Finset V)
    (hirr : ∀ x, x ∉ adj x) (hclosed : ∀ x ∈ S, ∀ y ∈ adj x, y ∈ S)
    (xs : List V) (hxs : ∀ x ∈ xs, x ∈ S) (η ξ : V → WithBot α) :
    tropicalPair S η (applyBDUpdates adj xs ξ) =
      tropicalPair S (applyUpdates adj xs.reverse η) ξ := by
  induction xs generalizing η ξ with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ S := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, y ∈ S := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    rw [applyBDUpdates_cons, ih hxs' η (bdUpdate adj x ξ),
      tropicalPair_bdUpdate_eq adj hirr hclosed hx _ ξ,
      List.reverse_cons, ← applyUpdates_concat]

/-- **Deterministic Penrose Duality**: evaluating ballistic deposition started from a flat box
configuration `flatBoxProfile S` at site `x₀ ∈ S` after update sequence `xs` equals the supremum
over `S` of the autonomous next-arrival process started from `seedProfile x₀` along `xs.reverse`. -/
theorem applyBDUpdates_flat_eval_eq_sup_reverse [DecidableEq V] {α : Type*} [AddCommMonoid α]
    [One α] [LinearOrder α] [AddLeftMono α] [AddRightMono α] {S : Finset V} (adj : V → Finset V)
    (hirr : ∀ x, x ∉ adj x) (hclosed : ∀ x ∈ S, ∀ y ∈ adj x, y ∈ S)
    (xs : List V) (hxs : ∀ x ∈ xs, x ∈ S) {x₀ : V} (hx₀ : x₀ ∈ S) :
    applyBDUpdates adj xs (flatBoxProfile (α := α) S) x₀ =
      S.sup (applyUpdates adj xs.reverse (seedProfile x₀)) := by
  rw [← tropicalPair_seedProfile_left hx₀ (applyBDUpdates adj xs (flatBoxProfile (α := α) S)),
    tropicalPair_applyBDUpdates_eq adj hirr hclosed xs hxs,
    tropicalPair_flatBoxProfile_right]

end ProfilesAndBounds

end TropicalDuality

end Papers.arxiv_2609_24056
