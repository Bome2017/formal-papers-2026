module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2602_19989.Acceptability
public import Papers.arxiv_2602_19989.Errata
public import Papers.arxiv_2602_19989.OneShotBlocks
public import Papers.arxiv_2602_19989.OneShotPermUtils
public import Papers.arxiv_2602_19989.Permissibility

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import TauCeti.Probability.UniformSampling

/-!
# One-Shot Splitting and Ordering Probability Space (`2 ≤ s`)

Constructs the product probability space for the one-shot random splitting and ordering model
(`arXiv:2602.19989v1`, Section 2.3) in the multi-block regime (`2 ≤ s`):

1. **Coordinates and types (`OneShotCoord`, `CoordRaw`, `CoordVal`, `coordOfBlock`)**:
   head permutation, tail permutation, interior balanced 4-splittings, and adjacent pair orderings.
2. **Coordinate supports (`permissiblePairsFinset`, `headSupport`, `tailSupport`, `oneShotSupport`,
   `oneShotSupport_nonempty`)**: acceptable head/tail permutations, balanced `4`-partitions, and
   uniform modular reduction onto `K`-permissible pairs.
3. **Product measure (`oneShotMeasure`, `isProbabilityMeasure_oneShotMeasure`,
   `iIndepFun_oneShotMeasure`)**: independent product of coordinatewise `uniformOn` measures.

## Main declarations

* `Papers.arxiv_2602_19989.OneShotCoord`, `Papers.arxiv_2602_19989.CoordVal`,
  `Papers.arxiv_2602_19989.coordOfBlock`: one-shot product-space coordinates and block mapping.
* `Papers.arxiv_2602_19989.permissiblePairsFinset`,
  `Papers.arxiv_2602_19989.card_permissiblePairsFinset_bounds`,
  `Papers.arxiv_2602_19989.headSupport`, `Papers.arxiv_2602_19989.tailSupport`,
  `Papers.arxiv_2602_19989.oneShotSupport`,
  `Papers.arxiv_2602_19989.oneShotSupport_nonempty`: supports and cardinality/nonemptiness bounds.
* `Papers.arxiv_2602_19989.oneShotMeasure`,
  `Papers.arxiv_2602_19989.isProbabilityMeasure_oneShotMeasure`,
  `Papers.arxiv_2602_19989.iIndepFun_oneShotMeasure`: product measure and coordinate independence.

## Source correspondence

* Section 2.3 of
  `new.tex` (`arXiv:2602.19989v1`).

## Formalization Notes

* Uses `IsAcceptableTail` on the reversed terminal quarter `bt_{4s-1} ∘ Fin.rev` (erratum 3 of
  `Papers.arxiv_2602_19989.Errata`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

/-! ### 1. Coordinates, Wrapped Value Types, and Block Mapping -/

/-- Coordinates of the one-shot product probability space for `2 ≤ s`:
head permutation, tail permutation, interior balanced 4-splittings, and adjacent pair orderings. -/
inductive OneShotCoord (s : ℕ) : Type
  | head
  | tail
  | split (ℓ : Fin (s - 2))
  | permPair (r : Fin (2 * s - 1))
  deriving DecidableEq

/-- Equivalence between `OneShotCoord s` and `Unit ⊕ Unit ⊕ Fin (s - 2) ⊕ Fin (2 * s - 1)`. -/
def oneShotCoordEquiv (s : ℕ) :
    OneShotCoord s ≃ Unit ⊕ Unit ⊕ Fin (s - 2) ⊕ Fin (2 * s - 1) where
  toFun
    | .head => .inl ()
    | .tail => .inr (.inl ())
    | .split ℓ => .inr (.inr (.inl ℓ))
    | .permPair r => .inr (.inr (.inr r))
  invFun
    | .inl () => .head
    | .inr (.inl ()) => .tail
    | .inr (.inr (.inl ℓ)) => .split ℓ
    | .inr (.inr (.inr r)) => .permPair r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ℓ | r <;> rfl

instance instFintypeOneShotCoord (s : ℕ) : Fintype (OneShotCoord s) :=
  Fintype.ofEquiv _ (oneShotCoordEquiv s).symm

/-- Interior block index `⟨ℓ.1 + 1, ...⟩ : Fin s` corresponding to `ℓ : Fin (s - 2)`. -/
@[expose] def splitBlockFin {s : ℕ} (ℓ : Fin (s - 2)) : Fin s :=
  ⟨ℓ.1 + 1, by have := ℓ.2; omega⟩

@[simp]
theorem splitBlockFin_val {s : ℕ} (ℓ : Fin (s - 2)) : (splitBlockFin ℓ).1 = ℓ.1 + 1 := rfl

/-- The raw type assigned to coordinate `v : OneShotCoord s`. -/
@[expose] def CoordRaw.{u} {G : Type u} {s : ℕ} (D : Fin s → Finset G) (m M : ℕ) :
    OneShotCoord s → Type u
  | .head => ULift.{u} (Equiv.Perm (Fin m))
  | .tail => ULift.{u} (Equiv.Perm (Fin m))
  | .split ℓ => (D (splitBlockFin ℓ) → Fin 4)
  | .permPair _ => ULift.{u} (Fin M)

/-- Wrapped coordinate value at `v : OneShotCoord s`, owned by this paper module so discrete
`MeasurableSpace` and `MeasurableSingletonClass` instances are non-orphan. -/
structure CoordVal.{u} {G : Type u} {s : ℕ} (D : Fin s → Finset G) (m M : ℕ)
    (v : OneShotCoord s) : Type u where
  /-- The underlying coordinate value. -/
  raw : CoordRaw D m M v

instance instFintypeCoordRaw.{u} {G : Type u} [DecidableEq G] {s : ℕ} (D : Fin s → Finset G)
    (m M : ℕ) (v : OneShotCoord s) : Fintype (CoordRaw D m M v) := by
  cases v with
  | head => change Fintype (ULift.{u} (Equiv.Perm (Fin m))); infer_instance
  | tail => change Fintype (ULift.{u} (Equiv.Perm (Fin m))); infer_instance
  | split ℓ => change Fintype (D (splitBlockFin ℓ) → Fin 4); infer_instance
  | permPair _ => change Fintype (ULift.{u} (Fin M)); infer_instance

instance instDecidableEqCoordRaw.{u} {G : Type u} {s : ℕ}
    (D : Fin s → Finset G) (m M : ℕ) (v : OneShotCoord s) :
    DecidableEq (CoordRaw D m M v) := by
  cases v with
  | head => change DecidableEq (ULift.{u} (Equiv.Perm (Fin m))); infer_instance
  | tail => change DecidableEq (ULift.{u} (Equiv.Perm (Fin m))); infer_instance
  | split ℓ => change DecidableEq (D (splitBlockFin ℓ) → Fin 4); infer_instance
  | permPair _ => change DecidableEq (ULift.{u} (Fin M)); infer_instance

instance instFintypeCoordVal.{u} {G : Type u} [DecidableEq G] {s : ℕ} (D : Fin s → Finset G)
    (m M : ℕ) (v : OneShotCoord s) : Fintype (CoordVal D m M v) :=
  Fintype.ofEquiv (CoordRaw D m M v) ⟨CoordVal.mk, CoordVal.raw, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instDecidableEqCoordVal.{u} {G : Type u} {s : ℕ}
    (D : Fin s → Finset G) (m M : ℕ) (v : OneShotCoord s) :
    DecidableEq (CoordVal D m M v) :=
  fun a b ↦ decidable_of_iff (a.raw = b.raw)
    ⟨fun h ↦ by cases a; cases b; cases h; rfl, congrArg CoordVal.raw⟩

instance instMeasurableSpaceCoordVal {G : Type*} {s : ℕ} (D : Fin s → Finset G) (m M : ℕ)
    (v : OneShotCoord s) : MeasurableSpace (CoordVal D m M v) := ⊤

instance instMeasurableSingletonClassCoordVal {G : Type*} {s : ℕ} (D : Fin s → Finset G)
    (m M : ℕ) (v : OneShotCoord s) : MeasurableSingletonClass (CoordVal D m M v) :=
  ⟨fun _ ↦ trivial⟩

/-- The canonical divisor modulus `M = (q! * q!)!` used so that reducing modulo `#GoodPairs`
gives an exact uniform pushforward onto `K`-permissible pairs. -/
@[expose] def oneShotPairMod (q : ℕ) : ℕ := (Nat.factorial q * Nat.factorial q).factorial

theorem oneShotPairMod_pos (q : ℕ) : 0 < oneShotPairMod q :=
  Nat.factorial_pos _

/-- Which splitting/permutation coordinate controls block `ℓ : Fin s` (`2 ≤ s`). -/
@[expose] def coordOfBlock {s : ℕ} (hs : 2 ≤ s) (ℓ : Fin s) : OneShotCoord s :=
  if h0 : ℓ.1 = 0 then .head
  else if hlast : ℓ.1 = s - 1 then .tail
  else .split ⟨ℓ.1 - 1, by have := ℓ.2; omega⟩

theorem coordOfBlock_def {s : ℕ} (hs : 2 ≤ s) (ℓ : Fin s) :
    coordOfBlock hs ℓ =
      if h0 : ℓ.1 = 0 then .head
      else if hlast : ℓ.1 = s - 1 then .tail
      else .split ⟨ℓ.1 - 1, by have := ℓ.2; omega⟩ :=
  rfl

@[simp]
theorem coordOfBlock_head {s : ℕ} (hs : 2 ≤ s) : coordOfBlock hs ⟨0, by omega⟩ = .head := by
  simp [coordOfBlock]

@[simp]
theorem coordOfBlock_tail {s : ℕ} (hs : 2 ≤ s) :
    coordOfBlock hs ⟨s - 1, by omega⟩ = .tail := by
  dsimp only [coordOfBlock]
  rw [dite_eq_right (by omega), dite_eq_left rfl]

theorem coordOfBlock_split {s : ℕ} (hs : 2 ≤ s) {ℓ : Fin s} (h0 : ℓ.1 ≠ 0)
    (hlast : ℓ.1 ≠ s - 1) :
    coordOfBlock hs ℓ = .split ⟨ℓ.1 - 1, by have := ℓ.2; omega⟩ := by
  dsimp only [coordOfBlock]
  rw [dite_eq_right h0, dite_eq_right hlast]

theorem coordOfBlock_injective {s : ℕ} (hs : 2 ≤ s) : Function.Injective (coordOfBlock hs) := by
  intro ℓ₁ ℓ₂ hEq
  dsimp only [coordOfBlock] at hEq
  by_cases h1 : ℓ₁.1 = 0
  · rw [dite_eq_left h1] at hEq
    by_cases h2 : ℓ₂.1 = 0
    · exact Fin.ext (h1.trans h2.symm)
    · rw [dite_eq_right h2] at hEq
      split_ifs at hEq
  · rw [dite_eq_right h1] at hEq
    by_cases hlast1 : ℓ₁.1 = s - 1
    · rw [dite_eq_left hlast1] at hEq
      by_cases h2 : ℓ₂.1 = 0
      · rw [dite_eq_left h2] at hEq; cases hEq
      · rw [dite_eq_right h2] at hEq
        by_cases hlast2 : ℓ₂.1 = s - 1
        · exact Fin.ext (hlast1.trans hlast2.symm)
        · rw [dite_eq_right hlast2] at hEq; cases hEq
    · rw [dite_eq_right hlast1] at hEq
      by_cases h2 : ℓ₂.1 = 0
      · rw [dite_eq_left h2] at hEq; cases hEq
      · rw [dite_eq_right h2] at hEq
        by_cases hlast2 : ℓ₂.1 = s - 1
        · rw [dite_eq_left hlast2] at hEq; cases hEq
        · rw [dite_eq_right hlast2] at hEq
          injection hEq with hsub
          have hval := congrArg (Fin.val : Fin (s - 2) → ℕ) hsub
          dsimp only at hval
          exact Fin.ext (by omega)

theorem coordOfBlock_ne_permPair {s : ℕ} (hs : 2 ≤ s) (ℓ : Fin s) (r : Fin (2 * s - 1)) :
    coordOfBlock hs ℓ ≠ .permPair r := by
  dsimp only [coordOfBlock]
  split_ifs <;> simp

/-! ### 2. Coordinate Supports and Product Probability Measure (`2 ≤ s`) -/

/-- Permissible pairs finset on `(T_A, T_B)` with canonical `Fin q ≃ T` bijections. -/
noncomputable def permissiblePairsFinset {G : Type*} [AddCommGroup G] [DecidableEq G] {q : ℕ}
    (T_A T_B : Finset G) (hA : #T_A = q) (hB : #T_B = q) (K : ℕ) :
    Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) := by
  classical
  let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
  let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
  exact (Finset.univ ×ˢ Finset.univ).filter fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
    IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1)

@[simp, grind =]
theorem mem_permissiblePairsFinset_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {q : ℕ}
    {T_A T_B : Finset G} (hA : #T_A = q) (hB : #T_B = q) (K : ℕ)
    (π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) :
    π ∈ permissiblePairsFinset T_A T_B hA hB K ↔
      let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
      let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
      IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1) := by
  classical
  dsimp only [permissiblePairsFinset]
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩⟩

theorem card_permissiblePairsFinset_bounds {G : Type*} [AddCommGroup G] [DecidableEq G] {q K : ℕ}
    (hKq : 4 * K ≤ q) {T_A T_B : Finset G} (hTA : AddDissociated (T_A : Set G))
    (hTB : AddDissociated (T_B : Set G)) (hA : #T_A = q) (hB : #T_B = q) :
    1 ≤ #(permissiblePairsFinset T_A T_B hA hB K) ∧
      #(permissiblePairsFinset T_A T_B hA hB K) ∣ oneShotPairMod q ∧
      Nat.factorial q * Nat.factorial q ≤ 2 * #(permissiblePairsFinset T_A T_B hA hB K) := by
  classical
  let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
  let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
  have hgp := card_permissiblePairs_ge hKq hTA hTB e_A e_B
  have hle_prod : #(permissiblePairsFinset T_A T_B hA hB K) ≤
      Nat.factorial q * Nat.factorial q := by
    have h1 : #(permissiblePairsFinset T_A T_B hA hB K) ≤
        #(Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))) :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simpa [Fintype.card_perm, Fintype.card_fin] using h1
  have hpos : 1 ≤ #(permissiblePairsFinset T_A T_B hA hB K) := Finset.card_pos.mpr hgp.2
  exact ⟨hpos, Nat.dvd_factorial hpos hle_prod, hgp.1⟩

/-- Acceptable head permutations for `2 ≤ s` wrapped in `CoordVal`. -/
noncomputable def headSupport {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 0 < s)
    (e₀ : Fin m ≃ D ⟨0, hs⟩) (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    Finset (CoordVal D m (oneShotPairMod q) .head) :=
  Finset.univ.filter fun c : CoordVal D m (oneShotPairMod q) .head ↦
    IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (c.raw.down ⟨i.1, by omega⟩)).1)

/-- Acceptable tail permutations (on reversed fourth quarter) for `2 ≤ s` wrapped in `CoordVal`. -/
noncomputable def tailSupport {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 0 < s)
    (e_last : Fin m ≃ D ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    Finset (CoordVal D m (oneShotPairMod q) .tail) :=
  Finset.univ.filter fun c : CoordVal D m (oneShotPairMod q) .tail ↦
    IsAcceptableTail p n δ K
      ((fun r : Fin q ↦ (e_last (c.raw.down ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev)

/-- Coordinatewise support finsets for `oneShotMeasure` (`2 ≤ s`). -/
noncomputable def oneShotSupport {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    ∀ v : OneShotCoord s, Finset (CoordVal D m (oneShotPairMod q) v)
  | .head => headSupport hq (by omega) e₀ p n δ K
  | .tail => tailSupport hq (by omega) e_last p n δ K
  | .split ℓ =>
    @Finset.filter _
      (fun c : CoordVal D m (oneShotPairMod q) (.split ℓ) ↦
        c.raw ∈ (D (splitBlockFin ℓ)).balancedQuadPartitions)
      (Classical.decPred _) Finset.univ
  | .permPair _ => Finset.univ

theorem oneShotSupport_head_eq {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    oneShotSupport hq hs e₀ e_last p n δ K .head = headSupport hq (by omega) e₀ p n δ K := by
  simp only [oneShotSupport]

theorem oneShotSupport_tail_eq {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    oneShotSupport hq hs e₀ e_last p n δ K .tail = tailSupport hq (by omega) e_last p n δ K := by
  simp only [oneShotSupport]

@[simp, grind =]
theorem mem_oneShotSupport_head_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ)
    (c : CoordVal D m (oneShotPairMod q) .head) :
    c ∈ oneShotSupport hq hs e₀ e_last p n δ K .head ↔
      IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (c.raw.down ⟨i.1, by omega⟩)).1) := by
  simp [oneShotSupport, headSupport]

@[simp, grind =]
theorem mem_oneShotSupport_tail_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ)
    (c : CoordVal D m (oneShotPairMod q) .tail) :
    c ∈ oneShotSupport hq hs e₀ e_last p n δ K .tail ↔
      IsAcceptableTail p n δ K
        ((fun r : Fin q ↦ (e_last (c.raw.down ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev) := by
  simp [oneShotSupport, tailSupport]

@[simp, grind =]
theorem mem_oneShotSupport_split_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (ℓ : Fin (s - 2))
    (c : CoordVal D m (oneShotPairMod q) (.split ℓ)) :
    c ∈ oneShotSupport hq hs e₀ e_last p n δ K (.split ℓ) ↔
      c.raw ∈ (D (splitBlockFin ℓ)).balancedQuadPartitions := by
  dsimp only [oneShotSupport]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans
    ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

@[simp]
theorem mem_oneShotSupport_permPair_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (r : Fin (2 * s - 1))
    (c : CoordVal D m (oneShotPairMod q) (.permPair r)) :
    c ∈ oneShotSupport hq hs e₀ e_last p n δ K (.permPair r) := by
  simp [oneShotSupport]

theorem card_headSupport_bounds {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K m_p m_n : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D : Fin s → Finset G} (hs : 0 < s) (hD₀ : AddDissociated (D ⟨0, hs⟩ : Set G))
    (e₀ : Fin m ≃ D ⟨0, hs⟩) (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨0, hs⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨0, hs⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ))
    (hD_last : #(D ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) = m) :
    Nat.factorial m ≤ 2 * #(headSupport hq hs e₀ p n δ K) ∧
      (headSupport hq hs e₀ p n δ K).Nonempty := by
  have hhead := card_acceptableHead_ge hq hK_pos hKm hK_sqrt hD₀ e₀ p n δ hp hn hD_last
  have hcard : #(headSupport hq hs e₀ p n δ K) =
      #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1))) :=
    Finset.card_bij (fun c _ ↦ c.raw.down)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
      (fun c₁ _ c₂ _ h ↦ by rcases c₁ with ⟨⟨r₁⟩⟩; rcases c₂ with ⟨⟨r₂⟩⟩; cases h; rfl)
      (fun π hπ ↦ ⟨⟨⟨π⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hπ).2⟩, rfl⟩)
  rw [hcard]
  obtain ⟨π, hπ⟩ := hhead.2.2
  exact ⟨hhead.2.1,
    ⟨⟨⟨π⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩⟩⟩

theorem card_tailSupport_bounds {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K m_p m_n : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D : Fin s → Finset G} (hs : 0 < s)
    (hD_last : AddDissociated (D ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ : Set G))
    (e_last : Fin m ≃ D ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨0, hs⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨0, hs⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ))
    (hD₀ : #(D ⟨0, hs⟩) = m) :
    Nat.factorial m ≤ 2 * #(tailSupport hq hs e_last p n δ K) ∧
      (tailSupport hq hs e_last p n δ K).Nonempty := by
  have htail :=
    card_acceptableTail_fourthQuarter_ge hq hK_pos hKm hK_sqrt hD_last e_last p n δ hp hn hD₀
  have hcard : #(tailSupport hq hs e_last p n δ K) =
      #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableTail p n δ K
          ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) :=
    Finset.card_bij (fun c _ ↦ c.raw.down)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
      (fun c₁ _ c₂ _ h ↦ by rcases c₁ with ⟨⟨r₁⟩⟩; rcases c₂ with ⟨⟨r₂⟩⟩; cases h; rfl)
      (fun π hπ ↦ ⟨⟨⟨π⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hπ).2⟩, rfl⟩)
  rw [hcard]
  obtain ⟨π, hπ⟩ := htail.2.2
  exact ⟨htail.2.1,
    ⟨⟨⟨π⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩⟩⟩

theorem oneShotSupport_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K m_p m_n : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨0, by omega⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨s - 1, by omega⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) (D ⟨s - 1, by omega⟩)).image (-·) ∪
          (subsetSumsEq (j.1 + 1) (D ⟨0, by omega⟩)).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ)) :
    ∀ v : OneShotCoord s, (oneShotSupport hq hs e₀ e_last p n δ K v).Nonempty := by
  intro v
  cases v with
  | head =>
    exact (card_headSupport_bounds hq hK_pos hKm hK_sqrt (by omega)
      (hD_diss ⟨0, by omega⟩) e₀ p n δ hp hn (hD_card ⟨s - 1, by omega⟩)).2
  | tail =>
    exact (card_tailSupport_bounds hq hK_pos hKm hK_sqrt (by omega)
      (hD_diss ⟨s - 1, by omega⟩) e_last p n δ hp hn (hD_card ⟨0, by omega⟩)).2
  | split ℓ =>
    have hD4 : 4 ∣ #(D (splitBlockFin ℓ)) := ⟨q, by rw [hD_card _, hq]⟩
    obtain ⟨f, hf⟩ := Finset.balancedQuadPartitions_nonempty hD4
    exact ⟨CoordVal.mk f, (mem_oneShotSupport_split_iff hq hs e₀ e_last p n δ K ℓ _).mpr hf⟩
  | permPair r =>
    exact ⟨CoordVal.mk (ULift.up ⟨0, oneShotPairMod_pos q⟩), Finset.mem_univ _⟩

/-- The product probability measure on `∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v`. -/
noncomputable def oneShotMeasure {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    MeasureTheory.Measure (∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :=
  MeasureTheory.Measure.pi fun v ↦
    ProbabilityTheory.uniformOn (oneShotSupport hq hs e₀ e_last p n δ K v :
      Set (CoordVal D m (oneShotPairMod q) v))

theorem oneShotMeasure_def {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q m_p m_n : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) :
    oneShotMeasure hq hs e₀ e_last p n δ K =
      MeasureTheory.Measure.pi fun v ↦
        ProbabilityTheory.uniformOn (oneShotSupport hq hs e₀ e_last p n δ K v :
          Set (CoordVal D m (oneShotPairMod q) v)) := by
  simp only [oneShotMeasure]

theorem isProbabilityMeasure_oneShotMeasure {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hne : ∀ v : OneShotCoord s, (oneShotSupport hq hs e₀ e_last p n δ K v).Nonempty) :
    MeasureTheory.IsProbabilityMeasure (oneShotMeasure hq hs e₀ e_last p n δ K) := by
  dsimp only [oneShotMeasure]
  have : ∀ v : OneShotCoord s, MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (oneShotSupport hq hs e₀ e_last p n δ K v :
        Set (CoordVal D m (oneShotPairMod q) v))) := fun v ↦
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) (hne v)
  infer_instance

theorem iIndepFun_oneShotMeasure {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hne : ∀ v : OneShotCoord s, (oneShotSupport hq hs e₀ e_last p n δ K v).Nonempty) :
    ProbabilityTheory.iIndepFun (fun v ω ↦ ω v) (oneShotMeasure hq hs e₀ e_last p n δ K) := by
  dsimp only [oneShotMeasure]
  have : ∀ v : OneShotCoord s, MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (oneShotSupport hq hs e₀ e_last p n δ K v :
        Set (CoordVal D m (oneShotPairMod q) v))) := fun v ↦
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) (hne v)
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

end Papers.arxiv_2602_19989
