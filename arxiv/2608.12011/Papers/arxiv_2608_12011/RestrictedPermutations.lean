module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vencislav Popov, "$m$-Bell and $m$-Stirling
   numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the
   Conway--Maxwell--Poisson distribution", arXiv:2608.12011, https://arxiv.org/abs/2608.12011.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2608_12011.DualsAndFactorials

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Restricted Permutation Insertions and Cycle-Deletion Characterizations

This module formalizes the permutation-enumeration theorems for $m$-Stirling numbers of the first
kind from Vencislav Popov's preprint (`arXiv:2608.12011`), under standard Lean axioms.

## Main definitions

* `numCycles`: the number of disjoint cycles (including fixed points) of a finite permutation.
* `embedLast`, `deleteMax`, `insertMax`, `restrictPerm`, and `firstReturn`: embedding, largest
  element deletion from cycle notation, single-element insertion, and prefix restriction on
  `Equiv.Perm (Fin n)`.
* `InsertionHistory m n`, `InsertionHistory.cycleCount`, and `InsertionHistory.toPerm`: restricted
  insertion histories where step `i` either opens a new cycle or inserts immediately after one of
  the `m * (i / m)` smallest existing elements.
* `IsRestrictedPerm`, `IsParityAdmissiblePerm`, and `IsParityAdmissiblePermIcc`: intrinsic
  cycle-restriction characterizations on `Equiv.Perm (Fin n)` and `Equiv.Perm (Finset.Icc 1 n)`.

## Main results

* `numCycles_eq_card_quotient_sameCycle`, `numCycles_insertMax_none`, and
  `numCycles_insertMax_some`: orbit-quotient characterization and cycle-count step laws.
* `restrictPerm_eq_firstReturn`: verification that iterated largest-element deletion agrees with
  the first-return map obtained by deleting all elements `≥ e` from cycle notation.
* `InsertionHistory.toPerm_injective`, `insertionHistoryEquivRestrictedPerm`,
  `card_restrictedPerm_eq_mStirlingFirst`, `card_parityAdmissiblePerm_eq_mStirlingFirst`, and
  `card_parityAdmissiblePermIcc_eq_mStirlingFirst`: injectivity of insertion histories, general-$m$
  and $m = 2$ restricted-insertion enumeration by `mStirlingFirst`.

## Source correspondence

* Section 6.3 (`thm-insertion-model`) and Section 7.4 (`thm-general-duals` (vi)).
-/

@[expose] public section

namespace Papers.arxiv_2608_12011

open Equiv Finset Nat

/-! ### Cycle counts on finite permutations -/

section CycleCount

/-- Number of disjoint cycles (including fixed points) of a permutation `π : Equiv.Perm α`. -/
noncomputable def numCycles {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) : ℕ :=
  π.partition.parts.card

/-- Definitional unfolding of `numCycles`. -/
theorem numCycles_def {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    numCycles π = π.partition.parts.card := rfl

/-- The identity permutation on `α` has `Fintype.card α` fixed-point cycles. -/
@[simp]
theorem numCycles_one {α : Type*} [Fintype α] [DecidableEq α] :
    numCycles (1 : Equiv.Perm α) = Fintype.card α := by
  simp [numCycles_def, Equiv.Perm.parts_partition]

/-- Expresses `numCycles π` as the number of nontrivial cycles plus fixed points. -/
theorem numCycles_eq_card_cycleType_add_fixedPoints {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    numCycles π = π.cycleType.card + Fintype.card (Function.fixedPoints π) := by
  rw [numCycles_def, Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate]
  congr 1
  rw [← Finset.card_compl, Fintype.card_ofFinset]
  congr 1
  ext x
  simp [Function.IsFixedPt, Equiv.Perm.mem_support]

/-- Expresses `numCycles π` as `π.cycleFactorsFinset.card` plus fixed points. -/
theorem numCycles_eq_card_cycleFactorsFinset_add_fixedPoints {α : Type*} [Fintype α]
    [DecidableEq α] (π : Equiv.Perm α) :
    numCycles π = π.cycleFactorsFinset.card + Fintype.card (Function.fixedPoints π) := by
  rw [numCycles_eq_card_cycleType_add_fixedPoints, Equiv.Perm.cycleType_def, Multiset.card_map,
    Finset.card_val]

private noncomputable def orbitToSum {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    (x : α) : Function.fixedPoints π ⊕ π.cycleFactorsFinset :=
  if hx : π x = x then Sum.inl ⟨x, hx⟩
  else Sum.inr ⟨π.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
    (Equiv.Perm.mem_support.mpr hx)⟩

private lemma orbitToSum_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {x y : α} (h : π.SameCycle x y) :
    orbitToSum π x = orbitToSum π y := by
  have hfix : π x = x ↔ π y = y := h.apply_eq_self_iff
  by_cases hx : π x = x
  · have hy : π y = y := hfix.mp hx
    have hxy : x = y := h.eq_of_left hx
    subst hxy
    simp [orbitToSum, hx]
  · have hy : π y ≠ y := mt hfix.mpr hx
    simp only [orbitToSum, dite_eq_right hx, dite_eq_right hy]
    congr 2
    exact h.cycleOf_eq

private noncomputable def orbitQuotientEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    Quotient (Equiv.Perm.SameCycle.setoid π) ≃
      Function.fixedPoints π ⊕ π.cycleFactorsFinset := by
  let f : Quotient (Equiv.Perm.SameCycle.setoid π) →
      Function.fixedPoints π ⊕ π.cycleFactorsFinset :=
    Quotient.lift (orbitToSum π) fun _ _ h ↦ orbitToSum_eq_of_sameCycle π h
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | h x =>
        induction q₂ using Quotient.inductionOn with
        | h y =>
          change orbitToSum π x = orbitToSum π y at hq
          apply Quotient.sound
          by_cases hx : π x = x <;> by_cases hy : π y = y
          · simp only [orbitToSum, dite_eq_left hx, dite_eq_left hy, Sum.inl.injEq] at hq
            have hxy : x = y := congrArg Subtype.val hq
            subst hxy; rfl
          · simp [orbitToSum, hx, hy] at hq
          · simp [orbitToSum, hx, hy] at hq
          · simp only [orbitToSum, dite_eq_right hx, dite_eq_right hy, Sum.inr.injEq,
              Subtype.mk.injEq] at hq
            have hy_mem : y ∈ (π.cycleOf x).support := by
              rw [hq, Equiv.Perm.mem_support_cycleOf_iff' hy]
            exact (Equiv.Perm.mem_support_cycleOf_iff' hx).mp hy_mem
    · rintro (⟨x, hx⟩ | ⟨c, hc⟩)
      · refine ⟨⟦x⟧, ?_⟩
        simp [f, orbitToSum, show π x = x from hx]
      · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        obtain ⟨x, hx⟩ := hcyc.nonempty_support
        have hxsup : x ∈ π.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx
        have hxne : π x ≠ x := Equiv.Perm.mem_support.mp hxsup
        refine ⟨⟦x⟧, ?_⟩
        simp only [f, Quotient.lift_mk, orbitToSum, dite_eq_right hxne, Sum.inr.injEq,
          Subtype.ext_iff]
        exact (Equiv.Perm.cycle_is_cycleOf hx hc).symm
  exact Equiv.ofBijective f hbij

/-- `numCycles π` equals the number of `π.SameCycle` orbits on `α`. -/
theorem numCycles_eq_card_quotient_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    numCycles π = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) := by
  rw [numCycles_eq_card_cycleFactorsFinset_add_fixedPoints, add_comm,
    Nat.card_congr (orbitQuotientEquiv π), Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Conjugate permutations have the same cycle count. -/
theorem numCycles_conj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (π : Equiv.Perm α) :
    numCycles (e.permCongr π) = numCycles π := by
  rw [numCycles_eq_card_cycleType_add_fixedPoints, numCycles_eq_card_cycleType_add_fixedPoints]
  let f : α ≃ Subtype (fun _ : β ↦ True) := e.trans (Equiv.Set.univ β).symm
  have hext : e.permCongr π = π.extendDomain f := by
    ext y
    rw [Equiv.permCongr_apply, Equiv.Perm.extendDomain_apply_subtype _ _ trivial]
    rfl
  have hct : (e.permCongr π).cycleType = π.cycleType := by
    rw [hext, Equiv.Perm.cycleType_extendDomain f]
  have hfix : Function.fixedPoints (e.permCongr π) ≃ Function.fixedPoints π :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
        change π (e.symm y) = e.symm y
        change e (π (e.symm y)) = y at hy
        exact e.eq_symm_apply.mpr hy⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
        change e (π (e.symm (e x))) = e x
        change π x = x at hx
        simp [hx]⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x) }
  rw [hct, Fintype.card_congr hfix]

end CycleCount

/-! ### Single-element insertion, deletion, and cycle-notation restriction on `Fin n` -/

section InsertionAndRestriction

/-- Embeds a permutation `τ : Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))` via
`Fin.castSucc`, fixing `Fin.last n`. -/
def embedLast {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun τ :=
    { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (τ i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i ↦ (τ⁻¹ i).castSucc)
      left_inv := fun x ↦ by refine Fin.lastCases (by simp) (fun i ↦ by simp) x
      right_inv := fun x ↦ by refine Fin.lastCases (by simp) (fun i ↦ by simp) x }
  map_one' := by ext x; refine Fin.lastCases (by simp) (fun i ↦ by simp) x
  map_mul' τ₁ τ₂ := by ext x; refine Fin.lastCases (by simp) (fun i ↦ by simp) x

@[simp]
theorem embedLast_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    embedLast τ i.castSucc = (τ i).castSucc := by
  change Fin.lastCases (Fin.last n) (fun j ↦ (τ j).castSucc) i.castSucc = (τ i).castSucc
  simp

@[simp]
theorem embedLast_last {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    embedLast τ (Fin.last n) = Fin.last n := by
  change Fin.lastCases (Fin.last n) (fun j ↦ (τ j).castSucc) (Fin.last n) = Fin.last n
  simp

theorem embedLast_injective {n : ℕ} : Function.Injective (@embedLast n) := by
  intro τ₁ τ₂ h
  ext i
  have hi := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ i.castSucc) h
  simpa [embedLast_castSucc] using congrArg Fin.val hi

/-- Deletes the largest element `Fin.last n` from the cycle notation of
`σ : Equiv.Perm (Fin (n + 1))`, producing a permutation on `Fin n`. -/
def deleteMax {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  let σ' : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ
  have hfix : σ' (Fin.last n) = Fin.last n := by simp [σ']
  have hfix_inv : σ'⁻¹ (Fin.last n) = Fin.last n := σ'.symm_apply_eq.mpr hfix.symm
  { toFun := fun i ↦ ⟨(σ' i.castSucc).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ' i.castSucc).2)
      fun h ↦ (Fin.castSucc_ne_last i) (σ'.injective (by rw [hfix]; exact Fin.ext h))⟩
    invFun := fun i ↦ ⟨(σ'⁻¹ i.castSucc).1,
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ'⁻¹ i.castSucc).2)
        fun h ↦ (Fin.castSucc_ne_last i) (σ'⁻¹.injective (by rw [hfix_inv]; exact Fin.ext h))⟩
    left_inv := fun i ↦ Fin.ext (by
      change (σ'⁻¹ (σ' i.castSucc)).1 = i.1
      simp)
    right_inv := fun i ↦ Fin.ext (by
      change (σ' (σ'⁻¹ i.castSucc)).1 = i.1
      simp) }

@[simp]
theorem embedLast_deleteMax {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    embedLast (deleteMax σ) = Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp
  · rw [embedLast_castSucc]
    simp [deleteMax]

theorem deleteMax_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    ((deleteMax σ i : Fin n) : ℕ) =
      if σ i.castSucc = Fin.last n then (σ (Fin.last n)).1 else (σ i.castSucc).1 := by
  have hi : (deleteMax σ i).castSucc = (Equiv.swap (Fin.last n) (σ (Fin.last n)) * σ) i.castSucc :=
    by rw [← embedLast_castSucc, embedLast_deleteMax]
  have hval := congrArg Fin.val hi
  simp only [Fin.val_castSucc, Equiv.Perm.mul_apply] at hval
  rw [hval]
  split_ifs with h
  · rw [h, Equiv.swap_apply_left]
  · have hne : σ i.castSucc ≠ σ (Fin.last n) := σ.injective.ne (Fin.castSucc_ne_last i)
    rw [Equiv.swap_apply_of_ne_of_ne h hne]

/-- Inserts `Fin.last n` into `τ : Equiv.Perm (Fin n)`: either as a fixed point (`none`) or
immediately after `a` in cycle notation (`some a`). -/
def insertMax {n : ℕ} (τ : Equiv.Perm (Fin n)) : Option (Fin n) → Equiv.Perm (Fin (n + 1))
  | none => embedLast τ
  | some a => embedLast τ * Equiv.swap a.castSucc (Fin.last n)

@[simp]
theorem insertMax_none {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    insertMax τ none = embedLast τ := rfl

theorem insertMax_some {n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin n) :
    insertMax τ (some a) = embedLast τ * Equiv.swap a.castSucc (Fin.last n) := rfl

@[simp]
theorem insertMax_some_castSucc_self {n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin n) :
    insertMax τ (some a) a.castSucc = Fin.last n := by
  simp [insertMax_some]

@[simp]
theorem insertMax_some_last {n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin n) :
    insertMax τ (some a) (Fin.last n) = (τ a).castSucc := by
  simp [insertMax_some]

theorem insertMax_some_castSucc_of_ne {n : ℕ} (τ : Equiv.Perm (Fin n)) {a i : Fin n}
    (hia : i ≠ a) :
    insertMax τ (some a) i.castSucc = (τ i).castSucc := by
  simp [insertMax_some, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hia)
    (Fin.castSucc_ne_last i)]

@[simp]
theorem deleteMax_insertMax {n : ℕ} (τ : Equiv.Perm (Fin n)) (opt : Option (Fin n)) :
    deleteMax (insertMax τ opt) = τ := by
  apply embedLast_injective
  rw [embedLast_deleteMax]
  cases opt with
  | none =>
    simp only [insertMax_none, embedLast_last, Equiv.swap_self]
    ext x
    simp
  | some a =>
    ext x
    by_cases hx1 : x = a.castSucc
    · subst hx1; simp
    · by_cases hx2 : x = Fin.last n
      · subst hx2; simp
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hx2
        have hia : i ≠ a := fun h ↦ hx1 (by rw [h])
        have hne1 : (τ i).castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
        have hne2 : (τ i).castSucc ≠ (τ a).castSucc := Fin.castSucc_inj.ne.mpr (τ.injective.ne hia)
        simp [insertMax_some_castSucc_of_ne τ hia, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Extracts whether `Fin.last n` is fixed (`none`) or preceded by `a : Fin n` (`some a`) in
`σ : Equiv.Perm (Fin (n + 1))`. -/
def lastPreimageOption {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Option (Fin n) :=
  Fin.lastCases none some (σ⁻¹ (Fin.last n))

@[simp]
theorem lastPreimageOption_insertMax {n : ℕ} (τ : Equiv.Perm (Fin n)) (opt : Option (Fin n)) :
    lastPreimageOption (insertMax τ opt) = opt := by
  cases opt with
  | none =>
    have hinv : (insertMax τ none)⁻¹ (Fin.last n) = Fin.last n :=
      (insertMax τ none).symm_apply_eq.mpr (by simp)
    change Fin.lastCases none some ((insertMax τ none)⁻¹ (Fin.last n)) = none
    rw [hinv]
    simp
  | some a =>
    have hinv : (insertMax τ (some a))⁻¹ (Fin.last n) = a.castSucc :=
      (insertMax τ (some a)).symm_apply_eq.mpr (by simp)
    change Fin.lastCases none some ((insertMax τ (some a))⁻¹ (Fin.last n)) = some a
    rw [hinv]
    simp

@[simp]
theorem insertMax_deleteMax_lastPreimageOption {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    insertMax (deleteMax σ) (lastPreimageOption σ) = σ := by
  rw [lastPreimageOption]
  cases h : σ⁻¹ (Fin.last n) using Fin.lastCases with
  | last =>
    have hσ : σ (Fin.last n) = Fin.last n := (σ.symm_apply_eq.mp h).symm
    simp only [Fin.lastCases_last, insertMax_none]
    rw [embedLast_deleteMax, hσ, Equiv.swap_self]
    ext x
    simp
  | cast a =>
    have hσa : σ a.castSucc = Fin.last n := (σ.symm_apply_eq.mp h).symm
    simp only [Fin.lastCases_castSucc, insertMax_some]
    rw [embedLast_deleteMax, mul_assoc]
    ext x
    by_cases hx1 : x = a.castSucc
    · subst hx1
      simp [hσa]
    · by_cases hx2 : x = Fin.last n
      · subst hx2
        have hne : σ (Fin.last n) ≠ Fin.last n := by
          intro heq
          exact (Fin.castSucc_ne_last a) (σ.injective (hσa.trans heq.symm))
        simp [hσa]
      · have hσx1 : σ x ≠ Fin.last n := fun heq ↦ hx1 (σ.injective (heq.trans hσa.symm))
        have hσx2 : σ x ≠ σ (Fin.last n) := σ.injective.ne hx2
        simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hσx1 hσx2]

/-- Canonical equivalence splitting `Equiv.Perm (Fin (n + 1))` into `deleteMax` and the insertion
position of `Fin.last n`. -/
def permSuccEquiv (n : ℕ) : Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin n) × Option (Fin n) where
  toFun σ := (deleteMax σ, lastPreimageOption σ)
  invFun p := insertMax p.1 p.2
  left_inv σ := insertMax_deleteMax_lastPreimageOption σ
  right_inv p := Prod.ext (deleteMax_insertMax p.1 p.2) (lastPreimageOption_insertMax p.1 p.2)

private lemma sameCycle_embedLast_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) (x y : Fin n) :
    (embedLast τ).SameCycle x.castSucc y.castSucc ↔ τ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_zpow embedLast, embedLast_castSucc, Fin.castSucc_inj] at hk
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_zpow embedLast, embedLast_castSucc, hk]

private lemma sameCycle_embedLast_last_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin (n + 1)) :
    (embedLast τ).SameCycle (Fin.last n) x ↔ x = Fin.last n := by
  constructor
  · rintro ⟨k, hk⟩
    rw [← map_zpow embedLast, embedLast_last] at hk
    exact hk.symm
  · rintro rfl
    rfl

/-- Opening a new fixed-point cycle increments `numCycles` by `1`. -/
theorem numCycles_insertMax_none {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    numCycles (insertMax τ none) = numCycles τ + 1 := by
  rw [insertMax_none, numCycles_eq_card_quotient_sameCycle,
    numCycles_eq_card_quotient_sameCycle]
  let f : Quotient (Equiv.Perm.SameCycle.setoid (embedLast τ)) →
      Option (Quotient (Equiv.Perm.SameCycle.setoid τ)) :=
    Quotient.lift
      (Fin.lastCases none (fun i ↦ some ⟦i⟧))
      (fun x y h ↦ by
        change (embedLast τ).SameCycle x y at h
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => rfl
          | cast j =>
            have heq := (sameCycle_embedLast_last_iff τ j.castSucc).mp h
            exact absurd heq (Fin.castSucc_ne_last j)
        | cast i =>
          induction y using Fin.lastCases with
          | last =>
            have heq := (sameCycle_embedLast_last_iff τ i.castSucc).mp h.symm
            exact absurd heq (Fin.castSucc_ne_last i)
          | cast j =>
            simp only [Fin.lastCases_castSucc, Option.some.injEq]
            exact Quotient.sound ((sameCycle_embedLast_iff τ i j).mp h))
  let g : Option (Quotient (Equiv.Perm.SameCycle.setoid τ)) →
      Quotient (Equiv.Perm.SameCycle.setoid (embedLast τ))
    | none => ⟦Fin.last n⟧
    | some q => Quotient.lift (fun i : Fin n ↦ ⟦i.castSucc⟧)
        (fun i j h ↦ Quotient.sound ((sameCycle_embedLast_iff τ i j).mpr h)) q
  have e : Quotient (Equiv.Perm.SameCycle.setoid (embedLast τ)) ≃
      Option (Quotient (Equiv.Perm.SameCycle.setoid τ)) :=
    { toFun := f
      invFun := g
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h x =>
          induction x using Fin.lastCases with
          | last => simp [f, g]
          | cast i => simp [f, g]
      right_inv := fun o ↦ by
        cases o with
        | none => simp [f, g]
        | some q => induction q using Quotient.inductionOn with | h i => simp [f, g] }
  have : Finite (Quotient (Equiv.Perm.SameCycle.setoid τ)) := Quotient.finite _
  let : Fintype (Quotient (Equiv.Perm.SameCycle.setoid τ)) := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

private lemma sameCycle_insertMax_some_castSucc_step {n : ℕ} (τ : Equiv.Perm (Fin n))
    (a x : Fin n) :
    (insertMax τ (some a)).SameCycle x.castSucc (τ x).castSucc := by
  by_cases hxa : x = a
  · subst hxa
    refine ⟨2, ?_⟩
    change (insertMax τ (some x) * insertMax τ (some x)) x.castSucc = (τ x).castSucc
    simp [Equiv.Perm.mul_apply]
  · refine ⟨1, ?_⟩
    simpa using insertMax_some_castSucc_of_ne τ hxa

private lemma sameCycle_insertMax_some_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) (a x y : Fin n) :
    (insertMax τ (some a)).SameCycle x.castSucc y.castSucc ↔ τ.SameCycle x y := by
  constructor
  · intro h
    have hpow : ∀ k : ℕ, ∀ z : Fin (n + 1),
        ((insertMax τ (some a)) ^ k) z = y.castSucc →
          τ.SameCycle (Fin.lastCases a id z) y := by
      intro k
      induction k with
      | zero =>
        intro z hz
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hz
        subst hz
        simp; rfl
      | succ k ih =>
        intro z hz
        rw [_root_.pow_succ, Equiv.Perm.mul_apply] at hz
        have hrec := ih (insertMax τ (some a) z) hz
        induction z using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, insertMax_some_last, Fin.lastCases_castSucc, id_eq]
            at hrec ⊢
          exact (Equiv.Perm.sameCycle_apply_left).mp hrec
        | cast i =>
          by_cases hia : i = a
          · subst hia
            simpa [insertMax_some_castSucc_self] using hrec
          · simp only [Fin.lastCases_castSucc, id_eq,
              insertMax_some_castSucc_of_ne τ hia] at hrec
            simpa using (Equiv.Perm.sameCycle_apply_left).mp hrec
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    simpa using hpow k x.castSucc hk
  · intro h
    have hstep : ∀ k : ℕ, ∀ z : Fin n,
        (insertMax τ (some a)).SameCycle z.castSucc ((τ ^ k) z).castSucc := by
      intro k
      induction k with
      | zero => intro z; simp; rfl
      | succ k ih =>
        intro z
        rw [_root_.pow_succ, Equiv.Perm.mul_apply]
        exact (sameCycle_insertMax_some_castSucc_step τ a z).trans (ih (τ z))
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    exact hstep k x

/-- Inserting `Fin.last n` after an existing element `a` preserves `numCycles`. -/
theorem numCycles_insertMax_some {n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin n) :
    numCycles (insertMax τ (some a)) = numCycles τ := by
  let σ := insertMax τ (some a)
  rw [numCycles_eq_card_quotient_sameCycle, numCycles_eq_card_quotient_sameCycle]
  have hlast : σ.SameCycle (Fin.last n) a.castSucc := by
    refine ⟨-1, ?_⟩
    rw [zpow_neg_one]
    exact σ.symm_apply_eq.mpr (insertMax_some_castSucc_self τ a).symm
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ) → Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Quotient.lift (Fin.lastCases (⟦a⟧ : Quotient (Equiv.Perm.SameCycle.setoid τ))
        (fun i ↦ (⟦i⟧ : Quotient (Equiv.Perm.SameCycle.setoid τ))))
      (fun x y h ↦ by
        change σ.SameCycle x y at h
        induction x using Fin.lastCases with
        | last =>
          induction y using Fin.lastCases with
          | last => rfl
          | cast j =>
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
            exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid τ)
              ((sameCycle_insertMax_some_iff τ a a j).mp (hlast.symm.trans h))
        | cast i =>
          induction y using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
            exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid τ)
              ((sameCycle_insertMax_some_iff τ a i a).mp (h.trans hlast))
          | cast j =>
            simp only [Fin.lastCases_castSucc]
            exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid τ)
              ((sameCycle_insertMax_some_iff τ a i j).mp h))
  let g : Quotient (Equiv.Perm.SameCycle.setoid τ) → Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    Quotient.lift (fun i ↦ ⟦i.castSucc⟧)
      (fun i j h ↦ Quotient.sound ((sameCycle_insertMax_some_iff τ a i j).mpr h))
  have e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
      Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    { toFun := f
      invFun := g
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h x =>
          induction x using Fin.lastCases with
          | last =>
            dsimp only [f, g]
            simp only [Quotient.lift_mk, Fin.lastCases_last]
            exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) hlast.symm
          | cast i => simp [f, g]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | h i => simp [f, g] }
  exact Nat.card_congr e

/-- Iteratively deletes elements `≥ e` from the cycle notation of `π : Equiv.Perm (Fin n)`. -/
def restrictPerm : ∀ {n : ℕ} (_π : Equiv.Perm (Fin n)) (e : ℕ), e ≤ n → Equiv.Perm (Fin e)
  | 0, π, e, he => by
    have he0 : e = 0 := Nat.le_zero.mp he
    subst he0
    exact π
  | n + 1, π, e, he =>
    if h : e = n + 1 then h ▸ π
    else restrictPerm (deleteMax π) e (Nat.lt_succ_iff.mp (lt_of_le_of_ne he h))

@[simp]
theorem restrictPerm_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    restrictPerm π n (le_refl n) = π := by
  cases n <;> simp [restrictPerm]

theorem restrictPerm_le_succ {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {e : ℕ} (he : e ≤ n) :
    restrictPerm π e (Nat.le_succ_of_le he) = restrictPerm (deleteMax π) e he := by
  simp [restrictPerm, Nat.ne_of_lt (Nat.lt_succ_of_le he)]

/-- First-return map of `π : Equiv.Perm (Fin n)` on `Fin e` (`e ≤ n`): maps `x : Fin e` to the
first positive iterate `(π ^ r) ⟨x.1, _⟩` lying below `e`, matching simultaneous deletion of
elements `≥ e` from cycle notation. -/
noncomputable def firstReturn {n : ℕ} (π : Equiv.Perm (Fin n)) (e : ℕ) (he : e ≤ n)
    (x : Fin e) : Fin e :=
  let x0 : Fin n := ⟨x.1, lt_of_lt_of_le x.2 he⟩
  have hex : ∃ r : ℕ, 0 < r ∧ ((π ^ r) x0).1 < e :=
    ⟨orderOf π, orderOf_pos π, by
      rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
      exact x.2⟩
  let r := Nat.find hex
  ⟨((π ^ r) x0).1, (Nat.find_spec hex).2⟩

private lemma firstReturn_deleteMax {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {e : ℕ} (he : e ≤ n)
    (x : Fin e) :
    firstReturn (deleteMax π) e he x = firstReturn π e (Nat.le_succ_of_le he) x := by
  classical
  let τ := deleteMax π
  let x_n : Fin n := ⟨x.1, lt_of_lt_of_le x.2 he⟩
  let x_succ : Fin (n + 1) := x_n.castSucc
  have hexτ : ∃ r : ℕ, 0 < r ∧ ((τ ^ r) x_n).1 < e :=
    ⟨orderOf τ, orderOf_pos τ, by
      rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
      exact x.2⟩
  have hexπ : ∃ r : ℕ, 0 < r ∧ ((π ^ r) x_succ).1 < e :=
    ⟨orderOf π, orderOf_pos π, by
      rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
      exact x.2⟩
  have hwalk : ∀ r : ℕ, 0 < r → (∀ j : ℕ, 0 < j → j < r → ((τ ^ j) x_n).1 ≥ e) →
      ∃ s : ℕ, r ≤ s ∧ (π ^ s) x_succ = ((τ ^ r) x_n).castSucc ∧
        (∀ t : ℕ, 0 < t → t < s → ((π ^ t) x_succ).1 ≥ e) := by
    intro r
    induction r with
    | zero => intro hr; omega
    | succ r ih =>
      intro _ hprev
      rcases r with - | r'
      · by_cases htop : π x_succ = Fin.last n
        · refine ⟨2, by omega, ?_, fun t ht1 ht2 ↦ ?_⟩
          · have ht2' : ((τ ^ 1) x_n).castSucc = π (Fin.last n) := by
              apply Fin.ext
              simp only [pow_one, Fin.val_castSucc]
              change (deleteMax π x_n).1 = (π (Fin.last n)).1
              rw [deleteMax_apply, ite_eq_left htop]
            rw [ht2', pow_two, Equiv.Perm.mul_apply, htop]
          · have ht_eq : t = 1 := by omega
            subst ht_eq
            simpa [pow_one, htop] using he
        · refine ⟨1, le_rfl, ?_, fun t ht1 ht2 ↦ by omega⟩
          apply Fin.ext
          simp only [pow_one, Fin.val_castSucc]
          symm
          change (deleteMax π x_n).1 = (π x_succ).1
          rw [deleteMax_apply, ite_eq_right htop]
      · have hprev' : ∀ j : ℕ, 0 < j → j < r' + 1 → ((τ ^ j) x_n).1 ≥ e :=
          fun j hj1 hj2 ↦ hprev j hj1 (by omega)
        obtain ⟨s, hs_ge, hs_eq, hs_lt⟩ := ih (Nat.succ_pos r') hprev'
        let cur : Fin n := (τ ^ (r' + 1)) x_n
        have hcur_ge : e ≤ cur.1 := hprev (r' + 1) (Nat.succ_pos r') (Nat.lt_succ_self _)
        by_cases htop : π cur.castSucc = Fin.last n
        · refine ⟨s + 2, by omega, ?_, fun t ht1 ht2 ↦ ?_⟩
          · have hstep : (τ cur).castSucc = π (Fin.last n) := by
              apply Fin.ext
              simp [τ, deleteMax_apply, htop]
            calc
              (π ^ (s + 2)) x_succ = π (π ((π ^ s) x_succ)) := by
                rw [_root_.pow_succ', Equiv.Perm.mul_apply, _root_.pow_succ', Equiv.Perm.mul_apply]
              _ = π (π cur.castSucc) := by rw [hs_eq]
              _ = π (Fin.last n) := by rw [htop]
              _ = (τ cur).castSucc := hstep.symm
              _ = ((τ ^ (r' + 2)) x_n).castSucc := by
                rw [_root_.pow_succ', Equiv.Perm.mul_apply]
          · by_cases hts : t < s
            · exact hs_lt t ht1 hts
            · have ht_ge : s ≤ t := le_of_not_gt hts
              have ht_cases : t = s ∨ t = s + 1 := by omega
              rcases ht_cases with rfl | rfl
              · rw [hs_eq]; exact hcur_ge
              · rw [_root_.pow_succ', Equiv.Perm.mul_apply, hs_eq, htop]
                simpa using he
        · refine ⟨s + 1, by omega, ?_, fun t ht1 ht2 ↦ ?_⟩
          · have hstep : (τ cur).castSucc = π cur.castSucc := by
              apply Fin.ext
              simp [τ, deleteMax_apply, htop]
            calc
              (π ^ (s + 1)) x_succ = π ((π ^ s) x_succ) := by
                rw [_root_.pow_succ', Equiv.Perm.mul_apply]
              _ = π cur.castSucc := by rw [hs_eq]
              _ = (τ cur).castSucc := hstep.symm
              _ = ((τ ^ (r' + 2)) x_n).castSucc := by
                rw [_root_.pow_succ', Equiv.Perm.mul_apply]
          · by_cases hts : t < s
            · exact hs_lt t ht1 hts
            · have hteq : t = s := by omega
              subst hteq
              rw [hs_eq]; exact hcur_ge
  let r0 := Nat.find hexτ
  have hr0_spec := Nat.find_spec hexτ
  have hmin : ∀ j, 0 < j → j < r0 → ((τ ^ j) x_n).1 ≥ e := by
    intro j hj1 hj2
    by_contra! hlt
    exact Nat.find_min hexτ hj2 ⟨hj1, hlt⟩
  obtain ⟨s, hs_ge, hs_eq, hs_lt⟩ := hwalk r0 hr0_spec.1 hmin
  have hs_pos : 0 < s := lt_of_lt_of_le hr0_spec.1 hs_ge
  have hs_lt_e : ((π ^ s) x_succ).1 < e := by
    rw [hs_eq]
    simpa using hr0_spec.2
  have hs_eq_find : Nat.find hexπ = s := by
    refine le_antisymm (Nat.find_min' hexπ ⟨hs_pos, hs_lt_e⟩) ?_
    by_contra! hlt
    have hsp := Nat.find_spec hexπ
    have hge := hs_lt (Nat.find hexπ) hsp.1 hlt
    exact (not_le_of_gt hsp.2) hge
  apply Fin.ext
  change ((τ ^ r0) x_n).1 = ((π ^ Nat.find hexπ) x_succ).1
  rw [hs_eq_find]
  have hval := congrArg Fin.val hs_eq
  simpa using hval.symm

/-- Iterated largest-element deletion `restrictPerm` coincides with the cycle-deletion first-return
map `firstReturn` on `Fin e`. -/
theorem restrictPerm_eq_firstReturn {n : ℕ} (π : Equiv.Perm (Fin n)) (e : ℕ) (he : e ≤ n) :
    restrictPerm π e he = firstReturn π e he := by
  induction n with
  | zero =>
    obtain rfl : e = 0 := Nat.le_zero.mp he
    ext x; exact Fin.elim0 x
  | succ n ih =>
    by_cases h : e = n + 1
    · subst h
      rw [restrictPerm_self]
      ext x
      have h1 : (π ^ 1) x = π x := by simp
      have hex : ∃ r : ℕ, 0 < r ∧ ((π ^ r) x).1 < n + 1 := ⟨1, zero_lt_one, (π x).2⟩
      have hmin : Nat.find hex = 1 :=
        le_antisymm (Nat.find_min' hex ⟨zero_lt_one, (π x).2⟩) (Nat.find_spec hex).1
      change (π x).1 = ((π ^ Nat.find hex) x).1
      rw [hmin, h1]
    · have he' : e ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne he h)
      rw [restrictPerm_le_succ π he', ih (deleteMax π) he']
      ext x
      exact congrArg Fin.val (firstReturn_deleteMax π he' x)

end InsertionAndRestriction

/-! ### Restricted insertion histories and restricted permutations (`thm-general-duals` (vi)) -/

section RestrictedInsertions

/-- An `m`-restricted insertion history of length `n`: at step `i`, element `i` either opens a new
fixed-point cycle (`none`) or is inserted immediately after one of the `m * (i / m)` smallest
existing elements (`some j`). -/
abbrev InsertionHistory (m n : ℕ) : Type :=
  (i : Fin n) → Option (Fin (m * (i.1 / m)))

/-- Number of new-cycle steps (`none`) in an insertion history. -/
def InsertionHistory.cycleCount {m n : ℕ} (h : InsertionHistory m n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (h i).isNone).card

/-- Definitional unfolding of `InsertionHistory.cycleCount`. -/
theorem InsertionHistory.cycleCount_def {m n : ℕ} (h : InsertionHistory m n) :
    h.cycleCount = (Finset.univ.filter fun i : Fin n ↦ (h i).isNone).card := rfl

/-- Prefix restriction of an insertion history of length `n + 1` to its first `n` steps. -/
def tailInsertionHistory {m n : ℕ} (h : InsertionHistory m (n + 1)) : InsertionHistory m n :=
  fun i ↦ h i.castSucc

/-- Appends a step `last` at index `n` onto an insertion history of length `n`. -/
def snocInsertionHistory {m n : ℕ} (h : InsertionHistory m n)
    (last : Option (Fin (m * (n / m)))) : InsertionHistory m (n + 1) :=
  Fin.lastCases (motive := fun j : Fin (n + 1) ↦ Option (Fin (m * (j.1 / m)))) last h

@[simp]
theorem snocInsertionHistory_castSucc {m n : ℕ} (h : InsertionHistory m n)
    (last : Option (Fin (m * (n / m)))) (i : Fin n) :
    snocInsertionHistory h last i.castSucc = h i :=
  Fin.lastCases_castSucc (motive := fun j : Fin (n + 1) ↦ Option (Fin (m * (j.1 / m)))) i

@[simp]
theorem snocInsertionHistory_last {m n : ℕ} (h : InsertionHistory m n)
    (last : Option (Fin (m * (n / m)))) :
    snocInsertionHistory h last (Fin.last n) = last :=
  Fin.lastCases_last (motive := fun j : Fin (n + 1) ↦ Option (Fin (m * (j.1 / m))))

@[simp]
theorem tailInsertionHistory_snocInsertionHistory {m n : ℕ} (h : InsertionHistory m n)
    (last : Option (Fin (m * (n / m)))) :
    tailInsertionHistory (snocInsertionHistory h last) = h :=
  funext fun i ↦ snocInsertionHistory_castSucc h last i

private def insertionHistorySuccEquiv (m n : ℕ) :
    InsertionHistory m (n + 1) ≃ InsertionHistory m n × Option (Fin (m * (n / m))) where
  toFun h := (tailInsertionHistory h, h (Fin.last n))
  invFun p := snocInsertionHistory p.1 p.2
  left_inv h := funext fun i ↦ Fin.lastCases
    (motive := fun j : Fin (n + 1) ↦
      snocInsertionHistory (tailInsertionHistory h) (h (Fin.last n)) j = h j)
    (snocInsertionHistory_last (tailInsertionHistory h) (h (Fin.last n)))
    (fun j ↦ snocInsertionHistory_castSucc (tailInsertionHistory h) (h (Fin.last n)) j) i
  right_inv p := Prod.ext (funext fun i ↦ snocInsertionHistory_castSucc p.1 p.2 i)
    (snocInsertionHistory_last p.1 p.2)

private lemma cycleCount_snoc_none {m n : ℕ} (h : InsertionHistory m n) :
    InsertionHistory.cycleCount (snocInsertionHistory h none) = h.cycleCount + 1 := by
  simp only [InsertionHistory.cycleCount_def, Finset.card_filter, Fin.sum_univ_castSucc,
    snocInsertionHistory_castSucc, snocInsertionHistory_last, Option.isNone_none, ↓reduceIte]

private lemma cycleCount_snoc_some {m n : ℕ} (h : InsertionHistory m n)
    (j : Fin (m * (n / m))) :
    InsertionHistory.cycleCount (snocInsertionHistory h (some j)) = h.cycleCount := by
  simp only [InsertionHistory.cycleCount_def, Finset.card_filter, Fin.sum_univ_castSucc,
    snocInsertionHistory_castSucc, snocInsertionHistory_last, Option.isNone_some,
    Bool.false_eq_true, ↓reduceIte, add_zero]

/-- Permutation of `Fin n` constructed by executing an insertion history `h` sequentially. -/
def InsertionHistory.toPerm {m : ℕ} : ∀ {n : ℕ}, InsertionHistory m n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | n + 1, h =>
    insertMax (InsertionHistory.toPerm (tailInsertionHistory h))
      ((h (Fin.last n)).map fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.mul_div_le n m)⟩)

/-- Unfolding of `InsertionHistory.toPerm` at `n + 1`. -/
theorem InsertionHistory.toPerm_succ {m n : ℕ} (h : InsertionHistory m (n + 1)) :
    h.toPerm =
      insertMax (InsertionHistory.toPerm (tailInsertionHistory h))
        ((h (Fin.last n)).map fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.mul_div_le n m)⟩) := rfl

/-- Distinct insertion histories produce distinct permutations. -/
theorem InsertionHistory.toPerm_injective (m n : ℕ) :
    Function.Injective (InsertionHistory.toPerm (m := m) (n := n)) := by
  induction n with
  | zero =>
    intro h₁ h₂ _
    exact funext fun i ↦ Fin.elim0 i
  | succ n ih =>
    intro h₁ h₂ heq
    rw [InsertionHistory.toPerm_succ, InsertionHistory.toPerm_succ] at heq
    have hdel := congrArg deleteMax heq
    rw [deleteMax_insertMax, deleteMax_insertMax] at hdel
    have hhead := ih hdel
    have hopt := congrArg lastPreimageOption heq
    rw [lastPreimageOption_insertMax, lastPreimageOption_insertMax] at hopt
    refine funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · cases h1 : h₁ (Fin.last n) with
      | none =>
        cases h2 : h₂ (Fin.last n) with
        | none => rfl
        | some b => simp [h1, h2] at hopt
      | some a =>
        cases h2 : h₂ (Fin.last n) with
        | none => simp [h1, h2] at hopt
        | some b =>
          simp only [h1, h2, Option.map_some, Option.some.injEq, Fin.ext_iff] at hopt
          exact congrArg some (Fin.ext hopt)
    · exact congrFun hhead j

/-- The number of cycles of `h.toPerm` equals the number of new-cycle steps `h.cycleCount`. -/
theorem numCycles_insertionHistory_toPerm {m n : ℕ} (h : InsertionHistory m n) :
    numCycles h.toPerm = h.cycleCount := by
  induction n with
  | zero =>
    have hperm : h.toPerm = (1 : Equiv.Perm (Fin 0)) := rfl
    have hcnt : h.cycleCount = 0 := by
      simp [InsertionHistory.cycleCount_def]
    rw [hperm, numCycles_one, Fintype.card_fin, hcnt]
  | succ n ih =>
    rw [InsertionHistory.toPerm_succ]
    have hhead_eq : h = snocInsertionHistory (tailInsertionHistory h) (h (Fin.last n)) :=
      ((insertionHistorySuccEquiv m n).left_inv h).symm
    cases hlast : h (Fin.last n) with
    | none =>
      rw [Option.map_none, numCycles_insertMax_none, ih]
      have hcnt : h.cycleCount = (tailInsertionHistory h).cycleCount + 1 := by
        calc
          h.cycleCount = (snocInsertionHistory (tailInsertionHistory h) none).cycleCount := by
            rw [← hlast]; exact congrArg InsertionHistory.cycleCount hhead_eq
          _ = (tailInsertionHistory h).cycleCount + 1 := cycleCount_snoc_none _
      rw [hcnt]
    | some j =>
      rw [Option.map_some, numCycles_insertMax_some, ih]
      have hcnt : h.cycleCount = (tailInsertionHistory h).cycleCount := by
        calc
          h.cycleCount = (snocInsertionHistory (tailInsertionHistory h) (some j)).cycleCount := by
            rw [← hlast]; exact congrArg InsertionHistory.cycleCount hhead_eq
          _ = (tailInsertionHistory h).cycleCount := cycleCount_snoc_some _ j
      rw [hcnt]

private lemma cycleCount_snoc_eq {m n : ℕ} (h' : InsertionHistory m n)
    (opt : Option (Fin (m * (n / m)))) :
    (snocInsertionHistory h' opt).cycleCount =
      h'.cycleCount + if opt.isNone then 1 else 0 := by
  cases opt with
  | none => simpa using cycleCount_snoc_none h'
  | some j => simpa using cycleCount_snoc_some h' j

/-- Enumeration of restricted insertion histories with `k` new-cycle steps by
`mStirlingFirst m n k`. -/
theorem card_insertionHistory_cycleCount_eq_mStirlingFirst (m n k : ℕ) :
    Fintype.card { h : InsertionHistory m n // h.cycleCount = k } = mStirlingFirst m n k := by
  induction n generalizing k with
  | zero =>
    rw [mStirlingFirst_zero_left]
    cases k with
    | zero =>
      rw [ite_eq_left rfl]
      exact Fintype.card_eq_one_iff.mpr
        ⟨⟨(fun i ↦ Fin.elim0 i : InsertionHistory m 0),
            by simp [InsertionHistory.cycleCount_def]⟩,
          fun ⟨h, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h, hh⟩ ↦ by
        have h0 : h.cycleCount = 0 := by simp [InsertionHistory.cycleCount_def]
        omega⟩
  | succ n ih =>
    cases k with
    | zero =>
      rw [mStirlingFirst_succ_zero]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h, hh⟩ ↦ by
        have hnone : h 0 = none := by
          cases h0 : h 0 with
          | none => rfl
          | some j => exact Fin.elim0 (j.cast (by simp))
        have hmem : (0 : Fin (n + 1)) ∈
            Finset.univ.filter fun i : Fin (n + 1) ↦ (h i).isNone := by
          simp [hnone]
        have hpos : 0 < h.cycleCount := Finset.card_pos.mpr ⟨0, hmem⟩
        omega⟩
    | succ k =>
      rw [mStirlingFirst_succ_succ]
      let e0 :
          { h : InsertionHistory m (n + 1) // h.cycleCount = k + 1 } ≃
            { p : InsertionHistory m n × Option (Fin (m * (n / m))) //
              p.1.cycleCount + (if p.2.isNone then 1 else 0) = k + 1 } :=
        Equiv.subtypeEquiv (insertionHistorySuccEquiv m n) fun h ↦ by
          have heq : h = snocInsertionHistory (tailInsertionHistory h) (h (Fin.last n)) :=
            ((insertionHistorySuccEquiv m n).left_inv h).symm
          have hcnt : h.cycleCount =
              (tailInsertionHistory h).cycleCount +
                if (h (Fin.last n)).isNone then 1 else 0 := by
            nth_rw 1 [heq]
            exact cycleCount_snoc_eq _ _
          simp [insertionHistorySuccEquiv, hcnt]
      let e1 :
          { p : InsertionHistory m n × Option (Fin (m * (n / m))) //
            p.1.cycleCount + (if p.2.isNone then 1 else 0) = k + 1 } ≃
            (Fin (m * (n / m)) × { h' : InsertionHistory m n // h'.cycleCount = k + 1 }) ⊕
              { h' : InsertionHistory m n // h'.cycleCount = k } :=
        { toFun := fun ⟨⟨h', opt⟩, hp⟩ ↦
            match opt, hp with
            | none, hp => Sum.inr ⟨h', by simpa using hp⟩
            | some j, hp => Sum.inl (j, ⟨h', by simpa using hp⟩)
          invFun := fun
            | Sum.inl (j, ⟨h', hh'⟩) => ⟨(h', some j), by simpa using hh'⟩
            | Sum.inr ⟨h', hh'⟩ => ⟨(h', none), by simpa using hh'⟩
          left_inv := fun ⟨⟨h', opt⟩, hp⟩ ↦ by cases opt <;> rfl
          right_inv := fun
            | Sum.inl (j, ⟨h', hh'⟩) => rfl
            | Sum.inr ⟨h', hh'⟩ => rfl }
      rw [Fintype.card_congr (e0.trans e1), Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        ih (k + 1), ih k]

/-- A permutation `π : Equiv.Perm (Fin n)` is `m`-restricted if for every `i < n`, deleting
elements `> i` leaves a permutation that never maps any of the largest `i % m` elements of `Fin i`
(those with `m * (i / m) ≤ j`) to `Fin.last i`. -/
def IsRestrictedPerm (m n : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i < n), ∀ j : Fin i, m * (i / m) ≤ j.1 →
    restrictPerm π (i + 1) hi j.castSucc ≠ Fin.last i

/-- Definitional characterization of `IsRestrictedPerm`. -/
theorem isRestrictedPerm_def (m n : ℕ) (π : Equiv.Perm (Fin n)) :
    IsRestrictedPerm m n π ↔
      ∀ (i : ℕ) (hi : i < n), ∀ j : Fin i, m * (i / m) ≤ j.1 →
        restrictPerm π (i + 1) hi j.castSucc ≠ Fin.last i := Iff.rfl

/-- Decidability of `IsRestrictedPerm m n`. -/
instance instDecidablePredIsRestrictedPerm (m n : ℕ) :
    DecidablePred (IsRestrictedPerm m n) := fun π ↦
  decidable_of_iff
    (∀ (i : Fin n) (j : Fin i.1), m * (i.1 / m) ≤ j.1 →
      restrictPerm π (i.1 + 1) i.2 j.castSucc ≠ Fin.last i.1)
    ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- Parity-admissible permutations (`m = 2`): for every even `e ≤ n` (`e ≥ 2`), the restriction of
`π` to `{0, ..., e - 1}` does not map `e - 2` to `e - 1` (1-based: `e - 1 ↦ e`). -/
def IsParityAdmissiblePerm (n : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (e : ℕ), Even e → ∀ (he2 : 2 ≤ e) (he : e ≤ n),
    restrictPerm π e he ⟨e - 2, by omega⟩ ≠ ⟨e - 1, by omega⟩

/-- Decidability of `IsParityAdmissiblePerm n`. -/
instance instDecidablePredIsParityAdmissiblePerm (n : ℕ) :
    DecidablePred (IsParityAdmissiblePerm n) := fun π ↦
  decidable_of_iff
    (∀ (e : Fin (n + 1)), e.1 % 2 = 0 → ∀ (he2 : 2 ≤ e.1),
      restrictPerm π e.1 (Nat.lt_succ_iff.mp e.2) ⟨e.1 - 2, by omega⟩ ≠ ⟨e.1 - 1, by omega⟩)
    ⟨fun h e heven he2 hen ↦ h ⟨e, Nat.lt_succ_of_le hen⟩ (Nat.even_iff.mp heven) he2,
     fun h e heven he2 ↦ h e.1 (Nat.even_iff.mpr heven) he2 (Nat.lt_succ_iff.mp e.2)⟩

/-- Equivalence between `IsRestrictedPerm 2 n π` and `IsParityAdmissiblePerm n π`. -/
theorem isRestrictedPerm_two_iff_isParityAdmissiblePerm (n : ℕ) (π : Equiv.Perm (Fin n)) :
    IsRestrictedPerm 2 n π ↔ IsParityAdmissiblePerm n π := by
  constructor
  · intro h e heven he2 hen heq
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have hi : i < n := by omega
    have hj : 2 * (i / 2) ≤ i - 1 := by
      rcases heven with ⟨t, ht⟩
      omega
    have hspec := h i hi ⟨i - 1, by omega⟩ hj
    apply hspec
    refine Fin.ext ?_
    have hval := congrArg Fin.val heq
    simpa [Nat.succ_sub_one, show i + 1 - 2 = i - 1 by omega] using hval
  · intro h i hi j hj heq
    have hnot : ¬ Even i := by
      intro ⟨t, ht⟩
      omega
    have heven : Even (i + 1) := (Nat.not_even_iff_odd.mp hnot).add_one
    have hjval : j.1 = i - 1 := by omega
    have hi1 : 1 ≤ i := by omega
    have hj_eq : j = ⟨i - 1, by omega⟩ := Fin.ext hjval
    rw [hj_eq] at heq
    have hspec := h (i + 1) heven (by omega) hi
    apply hspec
    refine Fin.ext ?_
    have hval := congrArg Fin.val heq
    simpa [show i + 1 - 2 = i - 1 by omega] using hval

/-- Reachability by the `m`-restricted insertion process coincides with `IsRestrictedPerm m n`. -/
theorem mem_range_toPerm_iff_isRestrictedPerm (m n : ℕ) (π : Equiv.Perm (Fin n)) :
    π ∈ Set.range (InsertionHistory.toPerm (m := m) (n := n)) ↔ IsRestrictedPerm m n π := by
  induction n with
  | zero =>
    constructor
    · rintro _ i hi; omega
    · intro _; refine ⟨fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  | succ n ih =>
    have hsplit : IsRestrictedPerm m (n + 1) π ↔
        IsRestrictedPerm m n (deleteMax π) ∧
          ∀ j : Fin n, m * (n / m) ≤ j.1 → π j.castSucc ≠ Fin.last n := by
      constructor
      · intro h
        refine ⟨fun i hi j hj ↦ ?_, fun j hj ↦ ?_⟩
        · have h' := h i (Nat.lt_succ_of_lt hi) j hj
          rwa [restrictPerm_le_succ π (Nat.succ_le_of_lt hi)] at h'
        · have h' := h n (Nat.lt_succ_self n) j hj
          rwa [restrictPerm_self] at h'
      · rintro ⟨hdel, htop⟩ i hi j hj
        by_cases hin : i = n
        · subst hin; rw [restrictPerm_self]; exact htop j hj
        · have hi' : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin
          rw [restrictPerm_le_succ π (Nat.succ_le_of_lt hi')]
          exact hdel i hi' j hj
    rw [hsplit, ← ih (deleteMax π)]
    constructor
    · rintro ⟨h, rfl⟩
      rw [InsertionHistory.toPerm_succ, deleteMax_insertMax]
      refine ⟨⟨tailInsertionHistory h, rfl⟩, fun j hj heq ↦ ?_⟩
      cases hlast : h (Fin.last n) with
      | none =>
        simp only [hlast, Option.map_none, insertMax_none, embedLast_castSucc] at heq
        exact (Fin.castSucc_ne_last _) heq
      | some a =>
        simp only [hlast, Option.map_some] at heq
        have ha2 : a.1 < m * (n / m) := by simp [Fin.val_last]
        have hjne : j ≠ ⟨a.1, lt_of_lt_of_le ha2 (Nat.mul_div_le n m)⟩ :=
          fun h' ↦ absurd (hj.trans_lt (by simp [h'])) (lt_irrefl _)
        rw [insertMax_some_castSucc_of_ne _ hjne] at heq
        exact (Fin.castSucc_ne_last _) heq
    · rintro ⟨⟨h', hh'⟩, htop⟩
      cases hopt : lastPreimageOption π with
      | none =>
        refine ⟨snocInsertionHistory h' none, ?_⟩
        rw [InsertionHistory.toPerm_succ, snocInsertionHistory_last, Option.map_none]
        have htail : tailInsertionHistory (snocInsertionHistory h' none) = h' :=
          funext fun i ↦ snocInsertionHistory_castSucc _ _ i
        rw [htail, hh', ← hopt, insertMax_deleteMax_lastPreimageOption]
      | some a =>
        have ha_lt : a.1 < m * (n / m) := by
          by_contra! hle
          have hpre : π⁻¹ (Fin.last n) = a.castSucc := by
            simp only [lastPreimageOption] at hopt
            cases hinv : π⁻¹ (Fin.last n) using Fin.lastCases with
            | last => simp [hinv] at hopt
            | cast b =>
              simp only [hinv, Fin.lastCases_castSucc, Option.some.injEq] at hopt
              rw [hopt]
          have hπa : π a.castSucc = Fin.last n := (π.symm_apply_eq.mp hpre).symm
          exact htop a hle hπa
        refine ⟨snocInsertionHistory h' (some ⟨a.1, ha_lt⟩), ?_⟩
        rw [InsertionHistory.toPerm_succ, snocInsertionHistory_last, Option.map_some]
        have htail : tailInsertionHistory (snocInsertionHistory h' (some ⟨a.1, ha_lt⟩)) = h' :=
          funext fun i ↦ snocInsertionHistory_castSucc _ _ i
        have ha_eq : (⟨a.1, lt_of_lt_of_le ha_lt (Nat.mul_div_le n m)⟩ : Fin n) = a := rfl
        rw [htail, hh', ha_eq, ← hopt, insertMax_deleteMax_lastPreimageOption]

/-- Explicit bijection between `m`-restricted insertion histories with `k` new-cycle steps and
`m`-restricted permutations of `Fin n` with `k` cycles (`thm-general-duals` (vi)). -/
noncomputable def insertionHistoryEquivRestrictedPerm (m n k : ℕ) :
    { h : InsertionHistory m n // h.cycleCount = k } ≃
      { π : Equiv.Perm (Fin n) // IsRestrictedPerm m n π ∧ numCycles π = k } := by
  classical
  refine Equiv.ofBijective (fun ⟨h, hh⟩ ↦ ⟨h.toPerm,
    (mem_range_toPerm_iff_isRestrictedPerm m n h.toPerm).mp ⟨h, rfl⟩,
    by rw [numCycles_insertionHistory_toPerm, hh]⟩) ⟨?_, ?_⟩
  · intro ⟨h₁, _⟩ ⟨h₂, _⟩ heq
    exact Subtype.ext (InsertionHistory.toPerm_injective m n (congrArg Subtype.val heq))
  · rintro ⟨π, hres, hcyc⟩
    obtain ⟨h, rfl⟩ := (mem_range_toPerm_iff_isRestrictedPerm m n π).mpr hres
    refine ⟨⟨h, ?_⟩, rfl⟩
    simpa [numCycles_insertionHistory_toPerm] using hcyc

/-- Enumeration of `m`-restricted permutations of `Fin n` with `k` cycles by `mStirlingFirst m n k`
(`thm-general-duals` (vi)). -/
theorem card_restrictedPerm_eq_mStirlingFirst (m n k : ℕ) :
    Fintype.card { π : Equiv.Perm (Fin n) // IsRestrictedPerm m n π ∧ numCycles π = k } =
      mStirlingFirst m n k := by
  rw [← Fintype.card_congr (insertionHistoryEquivRestrictedPerm m n k),
    card_insertionHistory_cycleCount_eq_mStirlingFirst]

/-- Enumeration of parity-admissible permutations of `Fin n` with `k` cycles by
`mStirlingFirst 2 n k` (`thm-insertion-model`). -/
theorem card_parityAdmissiblePerm_eq_mStirlingFirst (n k : ℕ) :
    Fintype.card { π : Equiv.Perm (Fin n) // IsParityAdmissiblePerm n π ∧ numCycles π = k } =
      mStirlingFirst 2 n k := by
  classical
  let e : { π : Equiv.Perm (Fin n) // IsParityAdmissiblePerm n π ∧ numCycles π = k } ≃
      { π : Equiv.Perm (Fin n) // IsRestrictedPerm 2 n π ∧ numCycles π = k } :=
    Equiv.subtypeEquivRight fun π ↦
      and_congr_left' (isRestrictedPerm_two_iff_isParityAdmissiblePerm n π).symm
  rw [Fintype.card_congr e, card_restrictedPerm_eq_mStirlingFirst]

/-- Order isomorphism between `Fin n` and `{1, ..., n}` (`Finset.Icc 1 n`). -/
def finEquivIcc (n : ℕ) : Fin n ≃ Finset.Icc 1 n where
  toFun i := ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩⟩
  invFun x := ⟨x.1 - 1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv x := Subtype.ext (by have hx := Finset.mem_Icc.mp x.2; dsimp only; omega)

/-- Restriction of a permutation `π` of `{1, ..., n}` to `{1, ..., e}` obtained by deleting
elements larger than `e` from cycle notation. -/
def restrictPermIcc {n : ℕ} (π : Equiv.Perm (Finset.Icc 1 n)) (e : ℕ) (he : e ≤ n) :
    Equiv.Perm (Finset.Icc 1 e) :=
  (finEquivIcc e).permCongr (restrictPerm ((finEquivIcc n).symm.permCongr π) e he)

/-- Parity admissibility on `{1, ..., n}` (`Finset.Icc 1 n`): for every even `e ≤ n`, the
restriction of `π` to `{1, ..., e}` does not map `e - 1` to `e`. -/
def IsParityAdmissiblePermIcc (n : ℕ) (π : Equiv.Perm (Finset.Icc 1 n)) : Prop :=
  ∀ (e : ℕ) (he2 : 2 ≤ e) (he : e ≤ n), Even e →
    restrictPermIcc π e he ⟨e - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ ≠
      ⟨e, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩

/-- Decidability of `IsParityAdmissiblePermIcc n`. -/
instance instDecidablePredIsParityAdmissiblePermIcc (n : ℕ) :
    DecidablePred (IsParityAdmissiblePermIcc n) := fun π ↦
  decidable_of_iff
    (∀ (e : Fin (n + 1)) (he2 : 2 ≤ e.1), e.1 % 2 = 0 →
      restrictPermIcc π e.1 (Nat.lt_succ_iff.mp e.2)
        ⟨e.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ ≠
        ⟨e.1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩)
    ⟨fun h e he2 he heven ↦ h ⟨e, Nat.lt_succ_of_le he⟩ he2 (Nat.even_iff.mp heven),
     fun h e he2 heven ↦ h e.1 he2 (Nat.lt_succ_iff.mp e.2) (Nat.even_iff.mpr heven)⟩

/-- 1-based version of `thm-insertion-model` on `{1, ..., n}` (`Finset.Icc 1 n`). -/
theorem card_parityAdmissiblePermIcc_eq_mStirlingFirst (n k : ℕ) :
    Fintype.card
      { π : Equiv.Perm (Finset.Icc 1 n) // IsParityAdmissiblePermIcc n π ∧ numCycles π = k } =
      mStirlingFirst 2 n k := by
  classical
  let ePerm : Equiv.Perm (Finset.Icc 1 n) ≃ Equiv.Perm (Fin n) :=
    (finEquivIcc n).symm.permCongr
  let eSub :
      { π : Equiv.Perm (Finset.Icc 1 n) // IsParityAdmissiblePermIcc n π ∧ numCycles π = k } ≃
        { σ : Equiv.Perm (Fin n) // IsParityAdmissiblePerm n σ ∧ numCycles σ = k } :=
    Equiv.subtypeEquiv ePerm fun π ↦ by
      have hadm : IsParityAdmissiblePermIcc n π ↔ IsParityAdmissiblePerm n (ePerm π) := by
        refine ⟨fun h e heven he2 hen heq ↦ ?_, fun h e he2 hen heven heq ↦ ?_⟩
        · obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
          apply h (e' + 1) he2 hen heven
          have heq' := congrArg (finEquivIcc (e' + 1)) heq
          refine Subtype.ext ?_
          have hsub : (⟨(e' + 1) - 1 - 1, by omega⟩ : Fin (e' + 1)) =
              ⟨(e' + 1) - 2, by omega⟩ := rfl
          have hval := congrArg Subtype.val heq'
          simpa [restrictPermIcc, ePerm, finEquivIcc, hsub, show e' + 1 - 2 + 1 = e' by omega]
            using hval
        · obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
          apply h (e' + 1) heven he2 hen
          have heq' := congrArg (finEquivIcc (e' + 1)).symm heq
          refine Fin.ext ?_
          have hsub : (⟨(e' + 1) - 1 - 1, by omega⟩ : Fin (e' + 1)) =
              ⟨(e' + 1) - 2, by omega⟩ := rfl
          simpa [restrictPermIcc, ePerm, finEquivIcc, hsub] using congrArg Fin.val heq'
      have hcyc : numCycles (ePerm π) = numCycles π := numCycles_conj _ π
      simp [hadm, hcyc]
  rw [Fintype.card_congr eSub, card_parityAdmissiblePerm_eq_mStirlingFirst]

/-- Positive and negative benchmarks (`n = 4`): `1` and `Equiv.swap 0 2` are parity-admissible,
`Equiv.swap 0 1` and `Equiv.swap 2 3` are not, and counts by cycle number for `n = 4, k = 2, 3, 4`
match `(4, 4, 1)`. -/
theorem isParityAdmissiblePerm_four_benchmarks :
    IsParityAdmissiblePerm 4 (1 : Equiv.Perm (Fin 4)) ∧
    IsParityAdmissiblePerm 4 (Equiv.swap (0 : Fin 4) 2) ∧
    ¬ IsParityAdmissiblePerm 4 (Equiv.swap (0 : Fin 4) 1) ∧
    ¬ IsParityAdmissiblePerm 4 (Equiv.swap (2 : Fin 4) 3) ∧
    Fintype.card
      { π : Equiv.Perm (Fin 4) // IsParityAdmissiblePerm 4 π ∧ numCycles π = 2 } = 4 ∧
    Fintype.card
      { π : Equiv.Perm (Fin 4) // IsParityAdmissiblePerm 4 π ∧ numCycles π = 3 } = 4 ∧
    Fintype.card
      { π : Equiv.Perm (Fin 4) // IsParityAdmissiblePerm 4 π ∧ numCycles π = 4 } = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e heven he2 he4 heq
    have hd : e = 2 ∨ e = 4 := by
      rcases heven with ⟨t, ht⟩
      omega
    rcases hd with rfl | rfl
    · have h0 : restrictPerm (1 : Equiv.Perm (Fin 4)) 2 (by decide) 0 = 0 := by decide
      have heq0 : restrictPerm (1 : Equiv.Perm (Fin 4)) 2 (by decide) 0 = 1 := heq
      rw [h0] at heq0
      exact absurd heq0 (by decide)
    · have h0 : restrictPerm (1 : Equiv.Perm (Fin 4)) 4 le_rfl 2 = 2 := by decide
      have heq0 : restrictPerm (1 : Equiv.Perm (Fin 4)) 4 le_rfl 2 = 3 := heq
      rw [h0] at heq0
      exact absurd heq0 (by decide)
  · intro e heven he2 he4 heq
    have hd : e = 2 ∨ e = 4 := by
      rcases heven with ⟨t, ht⟩
      omega
    rcases hd with rfl | rfl
    · have h0 : restrictPerm (Equiv.swap (0 : Fin 4) 2) 2 (by decide) 0 = 0 := by decide
      have heq0 : restrictPerm (Equiv.swap (0 : Fin 4) 2) 2 (by decide) 0 = 1 := heq
      rw [h0] at heq0
      exact absurd heq0 (by decide)
    · have h0 : restrictPerm (Equiv.swap (0 : Fin 4) 2) 4 le_rfl 2 = 0 := by decide
      have heq0 : restrictPerm (Equiv.swap (0 : Fin 4) 2) 4 le_rfl 2 = 3 := heq
      rw [h0] at heq0
      exact absurd heq0 (by decide)
  · intro h
    apply h 2 even_two le_rfl (by omega)
    decide
  · intro h
    apply h 4 (by decide) (by omega) le_rfl
    decide
  · rw [card_parityAdmissiblePerm_eq_mStirlingFirst]; decide
  · rw [card_parityAdmissiblePerm_eq_mStirlingFirst]; decide
  · rw [card_parityAdmissiblePerm_eq_mStirlingFirst]; decide

end RestrictedInsertions

end Papers.arxiv_2608_12011
