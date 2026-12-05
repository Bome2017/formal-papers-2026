module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02894.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Planar Sum-Free Sets in `(ZMod 5)^2`

This module formalizes the planar classification of non-normal sum-free subsets of `(ZMod 5)^2`
from Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite vector spaces II"*
(`arXiv:2604.02894`), under standard Lean axioms:

1. **Affine lines in `(ZMod 5)^n`**: Definition of `IsAffineLine`, equivalence with
   `IsAffineHyperplane` in dimension `2` (`isAffineLine_iff_isAffineHyperplane_fin_two`),
   invariance under linear equivalences (`IsAffineLine.linearEquiv`), cardinality `5`
   (`IsAffineLine.ncard`), and linear-functional characterization
   (`isAffineLine_iff_exists_linearMap_fin_two`).
2. **Collinear triple lemma**: Every sum-free subset `A ⊆ (ZMod 5)^2` of cardinality at least `5`
   contains at least three points on an affine line not passing through the origin
   (`three_collinear_of_isSumFree_fin_two`).
3. **Planar classification and extremal configurations**: Explicit definitions of the two
   exceptional configurations `fig1SetA` and `fig1SetB` (with finset carriers `fig1FinsetA` and
   `fig1FinsetB`), the classification theorem (`theorem_1_1`) showing every non-normal sum-free
   subset of `(ZMod 5)^2` of size at least `5` is linearly isomorphic to `fig1SetA` or `fig1SetB`,
   the sharp cardinality bound `card_eq_five_of_isSumFree_not_normal_fin_two` and normality
   threshold `isNormalSumFree_of_isSumFree_card_ge_six`, verification that both `fig1SetA` and
   `fig1SetB` have size `5` and are sum-free, non-normal, maximal sum-free, and additively
   aperiodic, and the evaluation `sfNumber (Fin 2 → ZMod 5) 1 = 5` (`sfNumber_fin_two_one`).

## Source correspondence

- Subsection `\label{n=2}` of `VL-configurations.tex`:
  - Lemma 2.4: `three_collinear_of_isSumFree_fin_two`.
  - Figure 1.1: `fig1FinsetA`, `fig1FinsetB`, `fig1SetA`, `fig1SetB`,
    `fig1SetA_ncard`, `fig1SetA_isSumFree`, `not_isNormalSumFree_fig1SetA`,
    `fig1SetA_isMaximalSumFree`, `fig1SetA_isAddAperiodic`, `fig1SetB_ncard`,
    `fig1SetB_isSumFree`, `not_isNormalSumFree_fig1SetB`, `fig1SetB_isMaximalSumFree`,
    `fig1SetB_isAddAperiodic`.
  - Theorem 1.1: `theorem_1_1`,
    `card_eq_five_of_isSumFree_not_normal_fin_two`, `isNormalSumFree_of_isSumFree_card_ge_six`,
    `sfNumber_fin_two_one`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Affine Lines in `Fin n → ZMod 5` -/

section AffineLines

/-- An affine subspace `L` of `Fin n → ZMod 5` is an *affine line* if it is nonempty and its
direction submodule has dimension `1`. -/
def IsAffineLine {n : ℕ} (L : AffineSubspace (ZMod 5) (Fin n → ZMod 5)) : Prop :=
  (L : Set (Fin n → ZMod 5)).Nonempty ∧ Module.finrank (ZMod 5) L.direction = 1

/-- In `Fin 2 → ZMod 5`, affine lines coincide with affine hyperplanes. -/
theorem isAffineLine_iff_isAffineHyperplane_fin_two
    {L : AffineSubspace (ZMod 5) (Fin 2 → ZMod 5)} :
    IsAffineLine L ↔ IsAffineHyperplane L :=
  and_congr_right fun _ ↦ by omega

/-- Affine lines are preserved under linear equivalences. -/
theorem IsAffineLine.linearEquiv {n m : ℕ}
    {L : AffineSubspace (ZMod 5) (Fin n → ZMod 5)}
    (hL : IsAffineLine L) (e : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin m → ZMod 5)) :
    IsAffineLine (L.map e.toAffineMap) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := hL.1
    exact ⟨e p, p, hp, rfl⟩
  · rw [AffineSubspace.map_direction]
    exact (e.submoduleMap L.direction).finrank_eq.symm.trans hL.2

/-- Equivalence of `IsAffineLine` under linear equivalences. -/
theorem IsAffineLine.linearEquiv_iff {n m : ℕ}
    {L : AffineSubspace (ZMod 5) (Fin n → ZMod 5)}
    (e : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin m → ZMod 5)) :
    IsAffineLine (L.map e.toAffineMap) ↔ IsAffineLine L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.linearEquiv e⟩
  have hmap : (L.map e.toAffineMap).map e.symm.toAffineMap = L := by
    ext x
    simp
  exact hmap ▸ h.linearEquiv e.symm

/-- Every affine line in `Fin n → ZMod 5` has cardinality `5`. -/
theorem IsAffineLine.ncard {n : ℕ} {L : AffineSubspace (ZMod 5) (Fin n → ZMod 5)}
    (hL : IsAffineLine L) : (L : Set (Fin n → ZMod 5)).ncard = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hne, hdim⟩ := hL
  have hcard : Nat.card L = Nat.card (ZMod 5) ^ Module.finrank (ZMod 5) L.direction :=
    AffineSubspace.natCard_eq_pow_finrank_direction hne
  rw [Nat.card_zmod, hdim, pow_one] at hcard
  exact (Nat.card_coe_set_eq (L : Set (Fin n → ZMod 5))).symm.trans hcard

private def planeLevelSubspace (φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5) (c : ZMod 5) :
    AffineSubspace (ZMod 5) (Fin 2 → ZMod 5) where
  carrier := {P | φ P = c}
  smul_vsub_vadd_mem' r x₁ x₂ x₃ hx₁ hx₂ hx₃ := by
    have h₁ : φ x₁ = c := hx₁
    have h₂ : φ x₂ = c := hx₂
    have h₃ : φ x₃ = c := hx₃
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
      smul_eq_mul, h₁, h₂, h₃, sub_self, mul_zero, zero_add]

private lemma planeLevelSubspace_isAffineLine
    (φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5) (hφ : Function.Surjective φ) (c : ZMod 5) :
    IsAffineLine (planeLevelSubspace φ c) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨p, hp⟩ := hφ c
  have hp_mem : p ∈ planeLevelSubspace φ c := hp
  refine ⟨⟨p, hp_mem⟩, ?_⟩
  have hdir : (planeLevelSubspace φ c).direction = LinearMap.ker φ := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp_mem, LinearMap.mem_ker]
    change φ (v + p) = c ↔ φ v = 0
    rw [map_add, hp, add_eq_right]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrk
  rw [hdir]
  omega

/-- Linear-functional characterization of affine lines in `Fin 2 → ZMod 5`: `L` is an affine
line if and only if `L = {P | φ P = c}` for a surjective linear functional `φ` and `c : ZMod 5`. -/
theorem isAffineLine_iff_exists_linearMap_fin_two
    {L : AffineSubspace (ZMod 5) (Fin 2 → ZMod 5)} :
    IsAffineLine L ↔
      ∃ φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5,
        Function.Surjective φ ∧ ∃ c : ZMod 5, (L : Set (Fin 2 → ZMod 5)) = {P | φ P = c} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · rintro ⟨⟨p, hp⟩, hdim⟩
    let V := Fin 2 → ZMod 5
    have hq_dim : Module.finrank (ZMod 5) (V ⧸ L.direction) = 1 := by
      have h : Module.finrank (ZMod 5) (V ⧸ L.direction) +
          Module.finrank (ZMod 5) L.direction = 2 :=
        (Submodule.finrank_quotient_add_finrank L.direction).trans
          (Module.finrank_fin_fun (ZMod 5) : Module.finrank (ZMod 5) (Fin 2 → ZMod 5) = 2)
      omega
    have hq_dim' : Module.finrank (ZMod 5) (V ⧸ L.direction) = Module.finrank (ZMod 5) (ZMod 5) :=
      hq_dim.trans (Module.finrank_self (ZMod 5)).symm
    let e : (V ⧸ L.direction) ≃ₗ[ZMod 5] ZMod 5 :=
      LinearEquiv.ofFinrankEq (V ⧸ L.direction) (ZMod 5) hq_dim'
    let φ : V →ₗ[ZMod 5] ZMod 5 := e.toLinearMap.comp L.direction.mkQ
    refine ⟨φ, e.surjective.comp (Submodule.mkQ_surjective _), φ p, ?_⟩
    ext P
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp P,
      ← Submodule.Quotient.mk_eq_zero L.direction]
    change P - p ∈ (L.direction.mkQ ⁻¹' {0}) ↔ φ P = φ p
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← EmbeddingLike.map_eq_zero_iff (f := e)]
    have hsub_eq : e (L.direction.mkQ (P - p)) = φ P - φ p := by
      simp [φ, map_sub]
    rw [hsub_eq, sub_eq_zero]
  · rintro ⟨φ, hφ, c, hL⟩
    have hsub : L = planeLevelSubspace φ c := SetLike.coe_injective hL
    exact hsub ▸ planeLevelSubspace_isAffineLine φ hφ c

private lemma zero_notMem_iff_ne_zero_of_coe_eq
    {L : AffineSubspace (ZMod 5) (Fin 2 → ZMod 5)}
    {φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5} {c : ZMod 5}
    (hL : (L : Set (Fin 2 → ZMod 5)) = {P | φ P = c}) :
    (0 : Fin 2 → ZMod 5) ∉ L ↔ c ≠ 0 := by
  rw [← SetLike.mem_coe, hL, Set.mem_ofPred_eq, map_zero, eq_comm]

/-- Characterization of affine lines in `Fin 2 → ZMod 5` avoiding the origin via surjective linear
functionals and nonzero level constants. -/
theorem isAffineLine_and_zero_notMem_iff_exists_linearMap_fin_two
    {L : AffineSubspace (ZMod 5) (Fin 2 → ZMod 5)} :
    (IsAffineLine L ∧ (0 : Fin 2 → ZMod 5) ∉ L) ↔
      ∃ φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5,
        Function.Surjective φ ∧
          ∃ c : ZMod 5, c ≠ 0 ∧ (L : Set (Fin 2 → ZMod 5)) = {P | φ P = c} := by
  rw [isAffineLine_iff_exists_linearMap_fin_two]
  constructor
  · rintro ⟨⟨φ, hφ, c, hL⟩, h0⟩
    exact ⟨φ, hφ, c, (zero_notMem_iff_ne_zero_of_coe_eq hL).mp h0, hL⟩
  · rintro ⟨φ, hφ, c, hc, hL⟩
    exact ⟨⟨φ, hφ, c, hL⟩, (zero_notMem_iff_ne_zero_of_coe_eq hL).mpr hc⟩

end AffineLines

/-! ### 2. Planar Coordinate Helpers and Collinear Triple Lemma -/

section PlanarHelpers

private def zmod5List : List (ZMod 5) := [0, 1, 2, 3, 4]

private lemma mem_zmod5List : ∀ x : ZMod 5, x ∈ zmod5List := by decide

private lemma vec2_eta (v : Fin 2 → ZMod 5) : vec2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

private def toPair (v : Fin 2 → ZMod 5) : ZMod 5 × ZMod 5 := (v 0, v 1)

private def ofPair (p : ZMod 5 × ZMod 5) : Fin 2 → ZMod 5 := vec2 p.1 p.2

private lemma ofPair_toPair (v : Fin 2 → ZMod 5) : ofPair (toPair v) = v := vec2_eta v

private lemma toPair_ofPair (p : ZMod 5 × ZMod 5) : toPair (ofPair p) = p := rfl

private lemma ofPair_add (p q : ZMod 5 × ZMod 5) :
    ofPair (p + q) = ofPair p + ofPair q := by
  ext i
  fin_cases i <;> rfl

private lemma toPair_injective : Function.Injective toPair := by
  intro u v h
  rw [← ofPair_toPair u, ← ofPair_toPair v, h]

private lemma ofPair_injective : Function.Injective ofPair := by
  intro p q h
  rw [← toPair_ofPair p, ← toPair_ofPair q, h]

private def mat2Equiv (a b c d : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) where
  toFun v := vec2 (a * v 0 + b * v 1) (c * v 0 + d * v 1)
  invFun w :=
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Δ := a * d - b * c
    vec2 (Δ⁻¹ * (d * w 0 - b * w 1)) (Δ⁻¹ * (-c * w 0 + a * w 1))
  map_add' u v := by
    ext i
    fin_cases i
    · change a * (u 0 + v 0) + b * (u 1 + v 1) = (a * u 0 + b * u 1) + (a * v 0 + b * v 1)
      ring
    · change c * (u 0 + v 0) + d * (u 1 + v 1) = (c * u 0 + d * u 1) + (c * v 0 + d * v 1)
      ring
  map_smul' r v := by
    ext i
    fin_cases i
    · change a * (r * v 0) + b * (r * v 1) = r * (a * v 0 + b * v 1)
      ring
    · change c * (r * v 0) + d * (r * v 1) = r * (c * v 0 + d * v 1)
      ring
  left_inv v := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i
    fin_cases i <;> simp only [vec2_zero, vec2_one]
    · calc (a * d - b * c)⁻¹ * (d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * v 0) := by ring
        _ = v 0 := inv_mul_cancel_left₀ hdet (v 0)
    · calc (a * d - b * c)⁻¹ * (-c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * v 1) := by ring
        _ = v 1 := inv_mul_cancel_left₀ hdet (v 1)
  right_inv w := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i
    fin_cases i <;> simp only [vec2_zero, vec2_one]
    · calc a * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
            b * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * w 0) := by ring
        _ = w 0 := inv_mul_cancel_left₀ hdet (w 0)
    · calc c * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
            d * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * w 1) := by ring
        _ = w 1 := inv_mul_cancel_left₀ hdet (w 1)

private def isSumFreeList (pts : List (ZMod 5 × ZMod 5)) : Bool :=
  pts.all fun a ↦ pts.all fun b ↦ a + b ∉ pts

private lemma isSumFreeList_of_subset {A : Set (Fin 2 → ZMod 5)} (hA : A.IsSumFree)
    (pts : List (ZMod 5 × ZMod 5)) (hpts : ∀ p ∈ pts, ofPair p ∈ A) :
    isSumFreeList pts = true := by
  refine List.all_eq_true.mpr fun a ha ↦ List.all_eq_true.mpr fun b hb ↦ ?_
  simp only [decide_eq_true_eq]
  intro hab
  have hsum := hpts (a + b) hab
  rw [ofPair_add] at hsum
  exact hA (hpts a ha) (hpts b hb) hsum

private def hasThreeCollinear (pts : List (ZMod 5 × ZMod 5)) : Bool :=
  zmod5List.any fun α ↦
    zmod5List.any fun β ↦
      3 ≤ (pts.filter fun p ↦ α * p.1 + β * p.2 == 1).length

private lemma exists_line_of_hasThreeCollinear {A : Set (Fin 2 → ZMod 5)}
    (pts : List (ZMod 5 × ZMod 5)) (hnodup : pts.Nodup)
    (hpts : ∀ p ∈ pts, ofPair p ∈ A)
    (hline : hasThreeCollinear pts = true) :
    ∃ L : AffineSubspace (ZMod 5) (Fin 2 → ZMod 5),
      IsAffineLine L ∧ (0 : Fin 2 → ZMod 5) ∉ L ∧ 3 ≤ (A ∩ (L : Set _)).ncard := by
  simp only [hasThreeCollinear, List.any_eq_true, decide_eq_true_eq] at hline
  obtain ⟨α, _, β, _, hlen⟩ := hline
  let sub : List (ZMod 5 × ZMod 5) := pts.filter fun p ↦ α * p.1 + β * p.2 == 1
  have hsub_len : 3 ≤ sub.length := hlen
  have hsub_nodup : sub.Nodup := hnodup.filter _
  have hsub_spec : ∀ p ∈ sub, ofPair p ∈ A ∧ α * p.1 + β * p.2 = 1 := by
    intro p hp
    obtain ⟨hp_pts, hp_eq⟩ := List.mem_filter.mp hp
    exact ⟨hpts p hp_pts, beq_iff_eq.mp hp_eq⟩
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∈ sub := by
    cases hsub : sub with
    | nil => simp [hsub] at hsub_len
    | cons p₀ _ => exact ⟨p₀, by simp⟩
  have hp₀_eq : α * p₀.1 + β * p₀.2 = 1 := (hsub_spec p₀ hp₀).2
  let φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
    { toFun := fun v ↦ α * v 0 + β * v 1
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨c • ofPair p₀, by
      rw [map_smul, smul_eq_mul]
      change c * (α * p₀.1 + β * p₀.2) = c
      rw [hp₀_eq, mul_one]⟩
  let L := planeLevelSubspace φ 1
  refine ⟨L, planeLevelSubspace_isAffineLine φ hφ_surj 1, ?_, ?_⟩
  · change φ 0 ≠ 1
    rw [map_zero]
    decide
  · classical
    let S : Finset (Fin 2 → ZMod 5) := (sub.map ofPair).toFinset
    have hS_sub : (S : Set (Fin 2 → ZMod 5)) ⊆ A ∩ (L : Set _) := by
      intro x hx
      simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨hpA, hpL⟩ := hsub_spec p hp
      exact ⟨hpA, hpL⟩
    have hS_card : 3 ≤ S.card := by
      have hlen_map : (sub.map ofPair).length = sub.length := List.length_map _
      have hnodup_map : (sub.map ofPair).Nodup := hsub_nodup.map ofPair_injective
      rw [List.toFinset_card_of_nodup hnodup_map, hlen_map]
      exact hsub_len
    have hS_ncard : 3 ≤ (S : Set (Fin 2 → ZMod 5)).ncard := by
      rw [Set.ncard_coe_finset]
      exact hS_card
    exact hS_ncard.trans (Set.ncard_le_ncard hS_sub (Set.toFinite _))

private lemma hasThreeCollinear_eq_false_of_no_line {A : Set (Fin 2 → ZMod 5)}
    (hno : ¬ ∃ L : AffineSubspace (ZMod 5) (Fin 2 → ZMod 5),
      IsAffineLine L ∧ (0 : Fin 2 → ZMod 5) ∉ L ∧ 3 ≤ (A ∩ (L : Set _)).ncard)
    (pts : List (ZMod 5 × ZMod 5)) (hnodup : pts.Nodup)
    (hpts : ∀ p ∈ pts, ofPair p ∈ A) :
    hasThreeCollinear pts = false := by
  by_contra htrue
  simp only [Bool.not_eq_false] at htrue
  exact hno (exists_line_of_hasThreeCollinear pts hnodup hpts htrue)

private lemma zmod5_finset_isSumFree_card_le_two :
    ∀ S : Finset (ZMod 5), Set.IsSumFree (S : Set (ZMod 5)) → S.card ≤ 2 := by
  decide

private lemma ncard_inter_span_singleton_le_two {A : Set (Fin 2 → ZMod 5)}
    (hA : A.IsSumFree) {a₁ : Fin 2 → ZMod 5} (ha₁ : a₁ ≠ 0) :
    (A ∩ (Submodule.span (ZMod 5) {a₁} : Set (Fin 2 → ZMod 5))).ncard ≤ 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : ZMod 5 →+ (Fin 2 → ZMod 5) :=
    (LinearMap.id.smulRight a₁ : ZMod 5 →ₗ[ZMod 5] (Fin 2 → ZMod 5)).toAddMonoidHom
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ by
    have hsub : (c₁ - c₂) • a₁ = 0 := by
      simpa [f, sub_smul, sub_eq_zero] using h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right ha₁)
  have himg : f '' (f ⁻¹' A) = A ∩ (Submodule.span (ZMod 5) {a₁} : Set (Fin 2 → ZMod 5)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hcA, rfl⟩
      exact ⟨hcA, c, rfl⟩
    · rintro ⟨hxA, c, rfl⟩
      exact ⟨c, hxA, rfl⟩
  classical
  let S : Finset (ZMod 5) := (f ⁻¹' A).toFinset
  have hS_coe : (S : Set (ZMod 5)) = f ⁻¹' A := Set.coe_toFinset _
  have hS_sf : Set.IsSumFree (S : Set (ZMod 5)) := by
    rw [hS_coe]
    exact hA.preimage f
  have hS_le := zmod5_finset_isSumFree_card_le_two S hS_sf
  rw [← himg, Set.ncard_image_of_injective _ hf_inj, ← hS_coe, Set.ncard_coe_finset]
  exact hS_le

private lemma exists_basis_map_to_unit_vectors {A : Set (Fin 2 → ZMod 5)}
    (hA : A.IsSumFree) (hcard : 5 ≤ A.ncard) :
    ∃ e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5),
      vec2 1 0 ∈ e '' A ∧ vec2 0 1 ∈ e '' A := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a₁, ha₁⟩ := hne
  have ha₁_ne : a₁ ≠ 0 := fun h0 ↦ hA.zero_notMem ⟨a₁, ha₁⟩ (h0 ▸ ha₁)
  have ha₂_exists : ∃ a₂ ∈ A, a₂ ∉ Submodule.span (ZMod 5) {a₁} := by
    by_contra hsub
    push Not at hsub
    have hinter : A ∩ (Submodule.span (ZMod 5) {a₁} : Set (Fin 2 → ZMod 5)) = A :=
      Set.inter_eq_self_of_subset_left hsub
    have hle := ncard_inter_span_singleton_le_two hA ha₁_ne
    rw [hinter] at hle
    omega
  obtain ⟨a₂, ha₂, ha₂_notMem⟩ := ha₂_exists
  have hdet : a₁ 0 * a₂ 1 - a₂ 0 * a₁ 1 ≠ 0 := by
    intro h0
    have ha₂_mem : a₂ ∈ Submodule.span (ZMod 5) {a₁} := by
      by_cases hx₁ : a₁ 0 = 0
      · have hy₁ : a₁ 1 ≠ 0 := fun hy ↦ ha₁_ne (by ext i; fin_cases i <;> simp [hx₁, hy])
        rw [hx₁, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h0
        have hx₂ : a₂ 0 = 0 := h0.resolve_right hy₁
        have heq : a₂ = (a₂ 1 * (a₁ 1)⁻¹) • a₁ := by
          ext i
          fin_cases i
          · simp [hx₁, hx₂]
          · simp [mul_assoc, inv_mul_cancel₀ hy₁]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · have heq : a₂ = (a₂ 0 * (a₁ 0)⁻¹) • a₁ := by
          ext i
          fin_cases i
          · simp [mul_assoc, inv_mul_cancel₀ hx₁]
          · simp only [Pi.smul_apply, smul_eq_mul]
            have hy₂ : a₂ 1 = a₂ 0 * (a₁ 0)⁻¹ * a₁ 1 := by
              have hmul : a₁ 0 * a₂ 1 = a₂ 0 * a₁ 1 := sub_eq_zero.mp h0
              calc a₂ 1 = (a₁ 0)⁻¹ * (a₁ 0 * a₂ 1) := (inv_mul_cancel_left₀ hx₁ _).symm
                _ = (a₁ 0)⁻¹ * (a₂ 0 * a₁ 1) := by rw [hmul]
                _ = a₂ 0 * (a₁ 0)⁻¹ * a₁ 1 := by ring
            exact hy₂
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact ha₂_notMem ha₂_mem
  let e_inv := mat2Equiv (a₁ 0) (a₂ 0) (a₁ 1) (a₂ 1) hdet
  let e := e_inv.symm
  have he1 : e a₁ = vec2 1 0 := by
    apply e_inv.injective
    rw [e_inv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [e_inv, mat2Equiv]
  have he2 : e a₂ = vec2 0 1 := by
    apply e_inv.injective
    rw [e_inv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [e_inv, mat2Equiv]
  exact ⟨e, ⟨a₁, ha₁, he1⟩, ⟨a₂, ha₂, he2⟩⟩

private def candList : List (ZMod 5 × ZMod 5) :=
  [(4, 0), (0, 4), (2, 1), (3, 1), (1, 2), (2, 2),
   (3, 2), (1, 3), (2, 3), (4, 3), (3, 4), (4, 4)]

private def baseCompat (p : ZMod 5 × ZMod 5) : Bool :=
  p != (0, 0) &&
  p != (1, 0) &&
  p != (0, 1) &&
  isSumFreeList [(1, 0), (0, 1), p] &&
  !hasThreeCollinear [(1, 0), (0, 1), p]

private lemma mem_candList_of_baseCompat :
    ∀ p : ZMod 5 × ZMod 5, baseCompat p = true → p ∈ candList := by
  decide

private def pairCompat (p q : ZMod 5 × ZMod 5) : Bool :=
  p != q &&
  isSumFreeList [(1, 0), (0, 1), p, q] &&
  !hasThreeCollinear [(1, 0), (0, 1), p, q]

private def tripleCompat (q r₁ r₂ : ZMod 5 × ZMod 5) : Bool :=
  q != r₁ &&
  q != r₂ &&
  r₁ != r₂ &&
  pairCompat q r₁ &&
  pairCompat q r₂ &&
  isSumFreeList [(1, 0), (0, 1), q, r₁, r₂] &&
  !hasThreeCollinear [(1, 0), (0, 1), q, r₁, r₂]

private def cand04 : List (ZMod 5 × ZMod 5) :=
  candList.filter (pairCompat (0, 4))

private def cand40 : List (ZMod 5 × ZMod 5) :=
  candList.filter (pairCompat (4, 0))

private def candRest : List (ZMod 5 × ZMod 5) :=
  candList.filter fun q ↦ q != (0, 4) && q != (4, 0)

private def restTriples :
    List ((ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5)) :=
  candRest.flatMap fun q ↦
    (candList.filter (pairCompat q)).flatMap fun r₁ ↦
      (candList.filter (pairCompat q)).map fun r₂ ↦ (q, r₁, r₂)

private lemma tripleCompat_04 :
    (cand04.all fun r₁ ↦ cand04.all fun r₂ ↦ !tripleCompat (0, 4) r₁ r₂) = true := by
  decide

private lemma tripleCompat_40 :
    (cand40.all fun r₁ ↦ cand40.all fun r₂ ↦ !tripleCompat (4, 0) r₁ r₂) = true := by
  decide

private lemma tripleCompat_rest :
    (restTriples.all fun t ↦ !tripleCompat t.1 t.2.1 t.2.2) = true := by
  decide

private lemma tripleCompat_eq_false {q r₁ r₂ : ZMod 5 × ZMod 5}
    (hq : q ∈ candList) (hr₁ : r₁ ∈ candList) (hr₂ : r₂ ∈ candList) :
    tripleCompat q r₁ r₂ = false := by
  by_contra htrue
  simp only [Bool.not_eq_false] at htrue
  have h12 : pairCompat q r₁ = true := by
    have h := htrue
    simp only [tripleCompat, Bool.and_eq_true] at h
    exact h.1.1.1.2
  have h13 : pairCompat q r₂ = true := by
    have h := htrue
    simp only [tripleCompat, Bool.and_eq_true] at h
    exact h.1.1.2
  by_cases h04 : q = (0, 4)
  · subst h04
    have hm₁ : r₁ ∈ cand04 := List.mem_filter.mpr ⟨hr₁, h12⟩
    have hm₂ : r₂ ∈ cand04 := List.mem_filter.mpr ⟨hr₂, h13⟩
    have hbad := List.all_eq_true.mp (List.all_eq_true.mp tripleCompat_04 r₁ hm₁) r₂ hm₂
    simp [htrue] at hbad
  · by_cases h40 : q = (4, 0)
    · subst h40
      have hm₁ : r₁ ∈ cand40 := List.mem_filter.mpr ⟨hr₁, h12⟩
      have hm₂ : r₂ ∈ cand40 := List.mem_filter.mpr ⟨hr₂, h13⟩
      have hbad := List.all_eq_true.mp (List.all_eq_true.mp tripleCompat_40 r₁ hm₁) r₂ hm₂
      simp [htrue] at hbad
    · have hq_rest : q ∈ candRest :=
        List.mem_filter.mpr ⟨hq, by simp [h04, h40]⟩
      have hm₁ : r₁ ∈ candList.filter (pairCompat q) := List.mem_filter.mpr ⟨hr₁, h12⟩
      have hm₂ : r₂ ∈ candList.filter (pairCompat q) := List.mem_filter.mpr ⟨hr₂, h13⟩
      have hmem : (q, r₁, r₂) ∈ restTriples := by
        rw [restTriples, List.mem_flatMap]
        refine ⟨q, hq_rest, List.mem_flatMap.mpr ⟨r₁, hm₁, List.mem_map.mpr ⟨r₂, hm₂, rfl⟩⟩⟩
      have hbad := List.all_eq_true.mp tripleCompat_rest (q, r₁, r₂) hmem
      simp [htrue] at hbad

/-- **Collinear triple lemma**: every sum-free subset `A ⊆ Fin 2 → ZMod 5` with `5 ≤ A.ncard`
contains at least three points on an affine line not passing through the origin. -/
theorem three_collinear_of_isSumFree_fin_two {A : Set (Fin 2 → ZMod 5)}
    (hA : A.IsSumFree) (hcard : 5 ≤ A.ncard) :
    ∃ L : AffineSubspace (ZMod 5) (Fin 2 → ZMod 5),
      IsAffineLine L ∧ (0 : Fin 2 → ZMod 5) ∉ L ∧ 3 ≤ (A ∩ (L : Set _)).ncard := by
  by_contra hno
  obtain ⟨e, h10, h01⟩ := exists_basis_map_to_unit_vectors hA hcard
  let A' : Set (Fin 2 → ZMod 5) := e '' A
  have hA'_sf : A'.IsSumFree := e.toAddEquiv.isSumFree_image_iff.mpr hA
  have hA'_card : 5 ≤ A'.ncard := by
    rw [Set.ncard_image_of_injective A e.injective]
    exact hcard
  have hno' : ¬ ∃ L' : AffineSubspace (ZMod 5) (Fin 2 → ZMod 5),
      IsAffineLine L' ∧ (0 : Fin 2 → ZMod 5) ∉ L' ∧ 3 ≤ (A' ∩ (L' : Set _)).ncard := by
    rintro ⟨L', hL', h0', h3'⟩
    refine hno ⟨L'.map e.symm.toAffineMap, hL'.linearEquiv e.symm, ?_, ?_⟩
    · intro h0
      rw [AffineSubspace.mem_map] at h0
      obtain ⟨p, hp, hp0⟩ := h0
      have hp' : p = 0 := by simpa using congrArg e hp0
      exact h0' (hp' ▸ hp)
    · have himg : e.symm '' (A' ∩ (L' : Set _)) = A ∩ (L'.map e.symm.toAffineMap : Set _) := by
        ext x
        simp only [A', AffineSubspace.coe_map, Set.mem_image, Set.mem_inter_iff]
        constructor
        · rintro ⟨y, ⟨⟨a, ha, rfl⟩, hyL⟩, rfl⟩
          exact ⟨by simpa using ha, ⟨e a, hyL, rfl⟩⟩
        · rintro ⟨hxA, ⟨y, hyL, rfl⟩⟩
          exact ⟨y, ⟨⟨e.symm y, hxA, e.apply_symm_apply y⟩, hyL⟩, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ e.symm.injective]
      exact h3'
  let B' : Set (Fin 2 → ZMod 5) := A' \ {vec2 1 0, vec2 0 1}
  have hsub2 : ({vec2 1 0, vec2 0 1} : Set (Fin 2 → ZMod 5)) ⊆ A' := by
    intro x hx
    rcases hx with rfl | rfl
    · exact h10
    · exact h01
  have h10_ne_01 : vec2 1 0 ≠ vec2 0 1 := fun h ↦ by
    have h' : (1 : ZMod 5) = 0 := congr_fun h 0
    revert h'
    decide
  have hcard2 : ({vec2 1 0, vec2 0 1} : Set (Fin 2 → ZMod 5)).ncard = 2 :=
    Set.ncard_pair h10_ne_01
  have hB'_card : 3 ≤ B'.ncard := by
    have hdiff := Set.ncard_sdiff hsub2
    change B'.ncard = A'.ncard - ({vec2 1 0, vec2 0 1} : Set (Fin 2 → ZMod 5)).ncard at hdiff
    omega
  obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B'.ncard ≠ 0)
  have hB1_card : 2 ≤ (B' \ {q}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hq]
    omega
  obtain ⟨r₁, hr₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (B' \ {q}).ncard ≠ 0)
  have hr₁q : r₁ ≠ q := by simpa using hr₁.2
  have hB2_card : 1 ≤ ((B' \ {q}) \ {r₁}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hr₁]
    omega
  obtain ⟨r₂, hr₂⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((B' \ {q}) \ {r₁}).ncard ≠ 0)
  have hr₂q : r₂ ≠ q := by simpa using hr₂.1.2
  have hr₂r₁ : r₂ ≠ r₁ := by simpa using hr₂.2
  have hq_mem : q ∈ A' := hq.1
  have hq10 : q ≠ vec2 1 0 := fun h ↦ hq.2 (Or.inl h)
  have hq01 : q ≠ vec2 0 1 := fun h ↦ hq.2 (Or.inr h)
  have hr₁_mem : r₁ ∈ A' := hr₁.1.1
  have hr₁10 : r₁ ≠ vec2 1 0 := fun h ↦ hr₁.1.2 (Or.inl h)
  have hr₁01 : r₁ ≠ vec2 0 1 := fun h ↦ hr₁.1.2 (Or.inr h)
  have hr₂_mem : r₂ ∈ A' := hr₂.1.1.1
  have hr₂10 : r₂ ≠ vec2 1 0 := fun h ↦ hr₂.1.1.2 (Or.inl h)
  have hr₂01 : r₂ ≠ vec2 0 1 := fun h ↦ hr₂.1.1.2 (Or.inr h)
  have hbase_of : ∀ {x : Fin 2 → ZMod 5},
      x ∈ A' → x ≠ vec2 1 0 → x ≠ vec2 0 1 → baseCompat (toPair x) = true := by
    intro x hx hx10 hx01
    have hx0 : x ≠ 0 := fun h ↦ hA'_sf.zero_notMem ⟨vec2 1 0, h10⟩ (h ▸ hx)
    have hpts : ∀ p ∈ [(1, 0), (0, 1), toPair x], ofPair p ∈ A' := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact h10
      · exact h01
      · simpa [ofPair_toPair] using hx
    have hnd : ([(1, 0), (0, 1), toPair x] : List (ZMod 5 × ZMod 5)).Nodup := by
      change ([vec2 1 0, vec2 0 1, x].map toPair).Nodup
      refine List.Nodup.map toPair_injective ?_
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨h10_ne_01, hx10.symm⟩, hx01.symm⟩
    have hsf := isSumFreeList_of_subset hA'_sf [(1, 0), (0, 1), toPair x] hpts
    have hnl := hasThreeCollinear_eq_false_of_no_line hno' [(1, 0), (0, 1), toPair x] hnd hpts
    simp only [baseCompat, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨fun h ↦ hx0 (toPair_injective h), fun h ↦ hx10 (toPair_injective h)⟩,
      fun h ↦ hx01 (toPair_injective h)⟩, hsf⟩, by simp [hnl]⟩
  have hpair_of : ∀ {x y : Fin 2 → ZMod 5},
      x ∈ A' → y ∈ A' → x ≠ vec2 1 0 → x ≠ vec2 0 1 →
      y ≠ vec2 1 0 → y ≠ vec2 0 1 → x ≠ y →
      pairCompat (toPair x) (toPair y) = true := by
    intro x y hx hy hx10 hx01 hy10 hy01 hxy
    have hpts : ∀ p ∈ [(1, 0), (0, 1), toPair x, toPair y], ofPair p ∈ A' := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h10
      · exact h01
      · simpa [ofPair_toPair] using hx
      · simpa [ofPair_toPair] using hy
    have hnd : ([(1, 0), (0, 1), toPair x, toPair y] : List (ZMod 5 × ZMod 5)).Nodup := by
      change ([vec2 1 0, vec2 0 1, x, y].map toPair).Nodup
      refine List.Nodup.map toPair_injective ?_
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨h10_ne_01, hx10.symm, hy10.symm⟩, ⟨hx01.symm, hy01.symm⟩, hxy⟩
    have hsf := isSumFreeList_of_subset hA'_sf [(1, 0), (0, 1), toPair x, toPair y] hpts
    have hnl := hasThreeCollinear_eq_false_of_no_line hno'
      [(1, 0), (0, 1), toPair x, toPair y] hnd hpts
    simp only [pairCompat, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨fun h ↦ hxy (toPair_injective h), hsf⟩, by simp [hnl]⟩
  have hq_cand : toPair q ∈ candList :=
    mem_candList_of_baseCompat _ (hbase_of hq_mem hq10 hq01)
  have hr₁_cand : toPair r₁ ∈ candList :=
    mem_candList_of_baseCompat _ (hbase_of hr₁_mem hr₁10 hr₁01)
  have hr₂_cand : toPair r₂ ∈ candList :=
    mem_candList_of_baseCompat _ (hbase_of hr₂_mem hr₂10 hr₂01)
  have hp12 : pairCompat (toPair q) (toPair r₁) = true :=
    hpair_of hq_mem hr₁_mem hq10 hq01 hr₁10 hr₁01 (Ne.symm hr₁q)
  have hp13 : pairCompat (toPair q) (toPair r₂) = true :=
    hpair_of hq_mem hr₂_mem hq10 hq01 hr₂10 hr₂01 (Ne.symm hr₂q)
  have hpts5 : ∀ p ∈ [(1, 0), (0, 1), toPair q, toPair r₁, toPair r₂], ofPair p ∈ A' := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h10
    · exact h01
    · simpa [ofPair_toPair] using hq_mem
    · simpa [ofPair_toPair] using hr₁_mem
    · simpa [ofPair_toPair] using hr₂_mem
  have hnd5 :
      ([(1, 0), (0, 1), toPair q, toPair r₁, toPair r₂] : List (ZMod 5 × ZMod 5)).Nodup := by
    change ([vec2 1 0, vec2 0 1, q, r₁, r₂].map toPair).Nodup
    refine List.Nodup.map toPair_injective ?_
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true]
    exact ⟨⟨h10_ne_01, hq10.symm, hr₁10.symm, hr₂10.symm⟩,
      ⟨hq01.symm, hr₁01.symm, hr₂01.symm⟩, ⟨hr₁q.symm, hr₂q.symm⟩, hr₂r₁.symm⟩
  have hsf5 := isSumFreeList_of_subset hA'_sf
    [(1, 0), (0, 1), toPair q, toPair r₁, toPair r₂] hpts5
  have hnl5 := hasThreeCollinear_eq_false_of_no_line hno'
    [(1, 0), (0, 1), toPair q, toPair r₁, toPair r₂] hnd5 hpts5
  have htriple_true : tripleCompat (toPair q) (toPair r₁) (toPair r₂) = true := by
    simp only [tripleCompat, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨⟨fun h ↦ hr₁q.symm (toPair_injective h),
      fun h ↦ hr₂q.symm (toPair_injective h)⟩,
      fun h ↦ hr₂r₁.symm (toPair_injective h)⟩, hp12⟩, hp13⟩, hsf5⟩, by simp [hnl5]⟩
  have htriple_false := tripleCompat_eq_false hq_cand hr₁_cand hr₂_cand
  rw [htriple_true] at htriple_false
  contradiction

end PlanarHelpers

/-! ### 3. Exceptional Planar Configurations and Classification Theorem -/

section PlanarClassification

/-- Computable `Finset` carrier for the first non-normal planar sum-free set of size `5`. -/
def fig1FinsetA : Finset (Fin 2 → ZMod 5) :=
  {vec2 (-2) 1, vec2 (-1) 1, vec2 0 1, vec2 1 1, vec2 1 (-2)}

/-- Computable `Finset` carrier for the second non-normal planar sum-free set of size `5`. -/
def fig1FinsetB : Finset (Fin 2 → ZMod 5) :=
  {vec2 (-1) 1, vec2 0 1, vec2 1 1, vec2 1 (-2), vec2 (-1) (-1)}

/-- First exceptional non-normal planar sum-free configuration of size `5` in `Fin 2 → ZMod 5`. -/
def fig1SetA : Set (Fin 2 → ZMod 5) :=
  {vec2 (-2) 1, vec2 (-1) 1, vec2 0 1, vec2 1 1, vec2 1 (-2)}

/-- Second exceptional non-normal planar sum-free configuration of size `5` in `Fin 2 → ZMod 5`. -/
def fig1SetB : Set (Fin 2 → ZMod 5) :=
  {vec2 (-1) 1, vec2 0 1, vec2 1 1, vec2 1 (-2), vec2 (-1) (-1)}

/-- Coercing `fig1FinsetA` to `Set (Fin 2 → ZMod 5)` equals `fig1SetA`. -/
@[simp]
theorem coe_fig1FinsetA : (fig1FinsetA : Set (Fin 2 → ZMod 5)) = fig1SetA := by
  simp [fig1FinsetA, fig1SetA]

/-- Coercing `fig1FinsetB` to `Set (Fin 2 → ZMod 5)` equals `fig1SetB`. -/
@[simp]
theorem coe_fig1FinsetB : (fig1FinsetB : Set (Fin 2 → ZMod 5)) = fig1SetB := by
  simp [fig1FinsetB, fig1SetB]

/-- `fig1SetA` has cardinality `5`. -/
theorem fig1SetA_ncard : fig1SetA.ncard = 5 := by
  rw [← coe_fig1FinsetA, Set.ncard_coe_finset]
  decide

/-- `fig1SetB` has cardinality `5`. -/
theorem fig1SetB_ncard : fig1SetB.ncard = 5 := by
  rw [← coe_fig1FinsetB, Set.ncard_coe_finset]
  decide

/-- `fig1SetA` is sum-free. -/
theorem fig1SetA_isSumFree : fig1SetA.IsSumFree := by
  rw [← coe_fig1FinsetA]
  decide

/-- `fig1SetB` is sum-free. -/
theorem fig1SetB_isSumFree : fig1SetB.IsSumFree := by
  rw [← coe_fig1FinsetB]
  decide

private lemma not_isNormalSumFree_of_list {A : Set (Fin 2 → ZMod 5)}
    (pts : List (ZMod 5 × ZMod 5))
    (hpts : ∀ p ∈ pts, vec2 p.1 p.2 ∈ A)
    (hbool : (zmod5List.all fun c₁ ↦ zmod5List.all fun c₂ ↦
      !(pts.all fun p ↦ (p.1 * c₁ + p.2 * c₂ == 1) || (p.1 * c₁ + p.2 * c₂ == -1))) = true) :
    ¬ IsNormalSumFree A := by
  intro hnorm
  obtain ⟨φ, _, hvals⟩ := isNormalSumFree_iff_exists_linearMap.mp hnorm
  let c₁ : ZMod 5 := φ (vec2 1 0)
  let c₂ : ZMod 5 := φ (vec2 0 1)
  have hfalse := List.all_eq_true.mp
    (List.all_eq_true.mp hbool c₁ (mem_zmod5List c₁)) c₂ (mem_zmod5List c₂)
  have htrue : (pts.all fun p ↦
      (p.1 * c₁ + p.2 * c₂ == 1) || (p.1 * c₁ + p.2 * c₂ == -1)) = true := by
    refine List.all_eq_true.mpr fun p hp ↦ ?_
    have hv : vec2 p.1 p.2 = p.1 • vec2 1 0 + p.2 • vec2 0 1 := by
      ext i
      fin_cases i <;> simp
    have hval := hvals (vec2 p.1 p.2) (hpts p hp)
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hval
    rcases hval with h1 | hm1
    · simp [c₁, c₂, h1]
    · simp [c₁, c₂, hm1]
  rw [htrue] at hfalse
  contradiction

/-- `fig1SetA` is not normal. -/
theorem not_isNormalSumFree_fig1SetA : ¬ IsNormalSumFree fig1SetA := by
  refine not_isNormalSumFree_of_list [(-2, 1), (-1, 1), (0, 1), (1, 1), (1, -2)]
    (fun p hp ↦ ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [fig1SetA]

/-- `fig1SetB` is not normal. -/
theorem not_isNormalSumFree_fig1SetB : ¬ IsNormalSumFree fig1SetB := by
  refine not_isNormalSumFree_of_list [(-1, 1), (0, 1), (1, 1), (1, -2), (-1, -1)]
    (fun p hp ↦ ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [fig1SetB]

/-- `fig1SetA` is maximal sum-free. -/
theorem fig1SetA_isMaximalSumFree : fig1SetA.IsMaximalSumFree := by
  rw [← coe_fig1FinsetA]
  decide

/-- `fig1SetB` is maximal sum-free. -/
theorem fig1SetB_isMaximalSumFree : fig1SetB.IsMaximalSumFree := by
  rw [← coe_fig1FinsetB]
  decide

/-- `fig1SetA` is additively aperiodic. -/
theorem fig1SetA_isAddAperiodic : fig1SetA.IsAddAperiodic := by
  rw [← coe_fig1FinsetA,
    Finset.isAddAperiodic_coe_iff_card_addStabilizer_eq_one (by decide : fig1FinsetA.Nonempty)]
  decide

/-- `fig1SetB` is additively aperiodic. -/
theorem fig1SetB_isAddAperiodic : fig1SetB.IsAddAperiodic := by
  rw [← coe_fig1FinsetB,
    Finset.isAddAperiodic_coe_iff_card_addStabilizer_eq_one (by decide : fig1FinsetB.Nonempty)]
  decide

private lemma zmod5_three_distinct_affine_ap :
    ∀ x₁ x₂ x₃ : ZMod 5, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      ∃ a b : ZMod 5, a ≠ 0 ∧
        (x₁ = b - a ∨ x₁ = b ∨ x₁ = b + a) ∧
        (x₂ = b - a ∨ x₂ = b ∨ x₂ = b + a) ∧
        (x₃ = b - a ∨ x₃ = b ∨ x₃ = b + a) := by
  decide

private lemma exists_iso_three_on_y_one {A : Set (Fin 2 → ZMod 5)}
    (hA : A.IsSumFree) (hcard : 5 ≤ A.ncard) :
    ∃ e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5),
      vec2 (-1) 1 ∈ e '' A ∧ vec2 0 1 ∈ e '' A ∧ vec2 1 1 ∈ e '' A := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨L, hL, h0L, h3⟩ := three_collinear_of_isSumFree_fin_two hA hcard
  obtain ⟨φ, hφ_surj, c, hc0, hL_coe⟩ :=
    isAffineLine_and_zero_notMem_iff_exists_linearMap_fin_two.mp ⟨hL, h0L⟩
  let S := A ∩ (L : Set (Fin 2 → ZMod 5))
  have hS3 : 3 ≤ S.ncard := h3
  obtain ⟨p₁, hp₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have hS1_card : 2 ≤ (S \ {p₁}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hp₁]
    omega
  obtain ⟨p₂, hp₂⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {p₁}).ncard ≠ 0)
  have hp₂₁ : p₂ ≠ p₁ := by simpa using hp₂.2
  have hS2_card : 1 ≤ ((S \ {p₁}) \ {p₂}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hp₂]
    omega
  obtain ⟨p₃, hp₃⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((S \ {p₁}) \ {p₂}).ncard ≠ 0)
  have hp₃₁ : p₃ ≠ p₁ := by simpa using hp₃.1.2
  have hp₃₂ : p₃ ≠ p₂ := by simpa using hp₃.2
  let α : ZMod 5 := φ (vec2 1 0)
  let β : ZMod 5 := φ (vec2 0 1)
  have hφ_eq : ∀ v : Fin 2 → ZMod 5, φ v = α * v 0 + β * v 1 := fun v ↦ by
    have hv : v = v 0 • vec2 1 0 + v 1 • vec2 0 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hp₁_L : φ p₁ = c := by
    have hp₁' : p₁ ∈ (L : Set (Fin 2 → ZMod 5)) := hp₁.2
    rwa [hL_coe, Set.mem_ofPred_eq] at hp₁'
  have hp₂_L : φ p₂ = c := by
    have hp₂' : p₂ ∈ (L : Set (Fin 2 → ZMod 5)) := hp₂.1.2
    rwa [hL_coe, Set.mem_ofPred_eq] at hp₂'
  have hp₃_L : φ p₃ = c := by
    have hp₃' : p₃ ∈ (L : Set (Fin 2 → ZMod 5)) := hp₃.1.1.2
    rwa [hL_coe, Set.mem_ofPred_eq] at hp₃'
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push Not at h
    rw [hφ_eq p₁, h.1, h.2, zero_mul, zero_mul, add_zero] at hp₁_L
    exact hc0 hp₁_L.symm
  have he1_exists : ∃ e₁ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5),
      ∀ p : Fin 2 → ZMod 5, φ p = c → (e₁ p) 1 = 1 := by
    rcases hαβ with hα | hβ
    · have hdet : 0 * (c⁻¹ * β) - 1 * (c⁻¹ * α) ≠ 0 := by
        simp [inv_ne_zero hc0, hα]
      refine ⟨mat2Equiv 0 1 (c⁻¹ * α) (c⁻¹ * β) hdet, fun p hp ↦ ?_⟩
      change c⁻¹ * α * p 0 + c⁻¹ * β * p 1 = 1
      have hsum : c⁻¹ * α * p 0 + c⁻¹ * β * p 1 = c⁻¹ * φ p := by
        rw [hφ_eq p]
        ring
      rw [hsum, hp, inv_mul_cancel₀ hc0]
    · have hdet : 1 * (c⁻¹ * β) - 0 * (c⁻¹ * α) ≠ 0 := by
        simp [inv_ne_zero hc0, hβ]
      refine ⟨mat2Equiv 1 0 (c⁻¹ * α) (c⁻¹ * β) hdet, fun p hp ↦ ?_⟩
      change c⁻¹ * α * p 0 + c⁻¹ * β * p 1 = 1
      have hsum : c⁻¹ * α * p 0 + c⁻¹ * β * p 1 = c⁻¹ * φ p := by
        rw [hφ_eq p]
        ring
      rw [hsum, hp, inv_mul_cancel₀ hc0]
  obtain ⟨e₁, he₁⟩ := he1_exists
  let q₁ := e₁ p₁
  let q₂ := e₁ p₂
  let q₃ := e₁ p₃
  have hq₁_1 : q₁ 1 = 1 := he₁ p₁ hp₁_L
  have hq₂_1 : q₂ 1 = 1 := he₁ p₂ hp₂_L
  have hq₃_1 : q₃ 1 = 1 := he₁ p₃ hp₃_L
  have hq12 : q₁ 0 ≠ q₂ 0 := fun h ↦ hp₂₁.symm (e₁.injective (by
    ext i; fin_cases i <;> simp [q₁, q₂, h, hq₁_1, hq₂_1]))
  have hq13 : q₁ 0 ≠ q₃ 0 := fun h ↦ hp₃₁.symm (e₁.injective (by
    ext i; fin_cases i <;> simp [q₁, q₃, h, hq₁_1, hq₃_1]))
  have hq23 : q₂ 0 ≠ q₃ 0 := fun h ↦ hp₃₂.symm (e₁.injective (by
    ext i; fin_cases i <;> simp [q₂, q₃, h, hq₂_1, hq₃_1]))
  obtain ⟨a, b, ha0, hx₁, hx₂, hx₃⟩ := zmod5_three_distinct_affine_ap (q₁ 0) (q₂ 0) (q₃ 0)
    hq12 hq13 hq23
  have hdet2 : a⁻¹ * 1 - (-a⁻¹ * b) * 0 ≠ 0 := by
    simp [ha0]
  let e₂ := mat2Equiv a⁻¹ (-a⁻¹ * b) 0 1 hdet2
  let e := e₁.trans e₂
  have he_map : ∀ q : Fin 2 → ZMod 5, q 1 = 1 →
      (q 0 = b - a ∨ q 0 = b ∨ q 0 = b + a) →
      e₂ q = vec2 (-1) 1 ∨ e₂ q = vec2 0 1 ∨ e₂ q = vec2 1 1 := by
    intro q hq1 hq0
    rcases hq0 with h | h | h
    · left
      ext i
      fin_cases i
      · change a⁻¹ * q 0 + (-a⁻¹ * b) * q 1 = -1
        rw [h, hq1]
        calc a⁻¹ * (b - a) + (-a⁻¹ * b) * 1 = -(a⁻¹ * a) := by ring
          _ = -1 := by rw [inv_mul_cancel₀ ha0]
      · change 0 * q 0 + 1 * q 1 = 1
        rw [hq1]
        ring
    · right; left
      ext i
      fin_cases i
      · change a⁻¹ * q 0 + (-a⁻¹ * b) * q 1 = 0
        rw [h, hq1]
        ring
      · change 0 * q 0 + 1 * q 1 = 1
        rw [hq1]
        ring
    · right; right
      ext i
      fin_cases i
      · change a⁻¹ * q 0 + (-a⁻¹ * b) * q 1 = 1
        rw [h, hq1]
        calc a⁻¹ * (b + a) + (-a⁻¹ * b) * 1 = a⁻¹ * a := by ring
          _ = 1 := inv_mul_cancel₀ ha0
      · change 0 * q 0 + 1 * q 1 = 1
        rw [hq1]
        ring
  have hc1 := he_map (e₁ p₁) hq₁_1 hx₁
  have hc2 := he_map (e₁ p₂) hq₂_1 hx₂
  have hc3 := he_map (e₁ p₃) hq₃_1 hx₃
  have he12 : e p₁ ≠ e p₂ := fun h ↦ hp₂₁.symm (e.injective h)
  have he13 : e p₁ ≠ e p₃ := fun h ↦ hp₃₁.symm (e.injective h)
  have he23 : e p₂ ≠ e p₃ := fun h ↦ hp₃₂.symm (e.injective h)
  have hin1 : e p₁ ∈ e '' A := ⟨p₁, hp₁.1, rfl⟩
  have hin2 : e p₂ ∈ e '' A := ⟨p₂, hp₂.1.1, rfl⟩
  have hin3 : e p₃ ∈ e '' A := ⟨p₃, hp₃.1.1.1, rfl⟩
  rcases hc1 with h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2 <;>
    rcases hc3 with h3 | h3 | h3
  all_goals
    first
    | exact absurd (h1.trans h2.symm) he12
    | exact absurd (h1.trans h3.symm) he13
    | exact absurd (h2.trans h3.symm) he23
    | exact ⟨e, by first | exact h1 ▸ hin1 | exact h2 ▸ hin2 | exact h3 ▸ hin3,
        by first | exact h1 ▸ hin1 | exact h2 ▸ hin2 | exact h3 ▸ hin3,
        by first | exact h1 ▸ hin1 | exact h2 ▸ hin2 | exact h3 ▸ hin3⟩

private def base3 : List (ZMod 5 × ZMod 5) :=
  [(-1, 1), (0, 1), (1, 1)]

private def compat3 (p : ZMod 5 × ZMod 5) : Bool :=
  p != (0, 0) && isSumFreeList (p :: base3)

private lemma compat3_spec :
    ∀ p : ZMod 5 × ZMod 5,
      compat3 p = true → p.2 ≠ 1 → p.2 ≠ -1 → p = (1, -2) ∨ p = (-1, -2) := by
  decide

private lemma compat3_of_mem {A : Set (Fin 2 → ZMod 5)}
    (hA : A.IsSumFree)
    (hm1 : vec2 (-1) 1 ∈ A) (h0 : vec2 0 1 ∈ A) (hp1 : vec2 1 1 ∈ A)
    {x : Fin 2 → ZMod 5} (hx : x ∈ A) :
    compat3 (toPair x) = true := by
  have hx0 : x ≠ 0 := fun h ↦ hA.zero_notMem ⟨vec2 0 1, h0⟩ (h ▸ hx)
  have hpts : ∀ p ∈ toPair x :: base3, ofPair p ∈ A := by
    intro p hp
    simp only [base3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa [ofPair_toPair] using hx
    · exact hm1
    · exact h0
    · exact hp1
  simp only [compat3, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨fun h ↦ hx0 (toPair_injective h), isSumFreeList_of_subset hA (toPair x :: base3) hpts⟩

private def base4 : List (ZMod 5 × ZMod 5) :=
  [(-1, 1), (0, 1), (1, 1), (1, -2)]

private def compat4 (p : ZMod 5 × ZMod 5) : Bool :=
  p != (0, 0) && isSumFreeList (p :: base4)

private lemma compat4_spec :
    ∀ p : ZMod 5 × ZMod 5,
      compat4 p = true →
        p = (-2, 1) ∨ p = (-1, 1) ∨ p = (0, 1) ∨ p = (1, 1) ∨
          p = (1, -2) ∨ p = (-1, -1) := by
  decide

private lemma compat4_of_mem {A : Set (Fin 2 → ZMod 5)}
    (hA : A.IsSumFree)
    (hm1 : vec2 (-1) 1 ∈ A) (h0 : vec2 0 1 ∈ A)
    (hp1 : vec2 1 1 ∈ A) (h1m2 : vec2 1 (-2) ∈ A)
    {x : Fin 2 → ZMod 5} (hx : x ∈ A) :
    compat4 (toPair x) = true := by
  have hx0 : x ≠ 0 := fun h ↦ hA.zero_notMem ⟨vec2 0 1, h0⟩ (h ▸ hx)
  have hpts : ∀ p ∈ toPair x :: base4, ofPair p ∈ A := by
    intro p hp
    simp only [base4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · simpa [ofPair_toPair] using hx
    · exact hm1
    · exact h0
    · exact hp1
    · exact h1m2
  simp only [compat4, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨fun h ↦ hx0 (toPair_injective h), isSumFreeList_of_subset hA (toPair x :: base4) hpts⟩

private lemma neg_one_det_ne_zero : (-1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide

/-- **Planar classification**: every non-normal sum-free subset `A ⊆ Fin 2 → ZMod 5` with
`5 ≤ A.ncard` is linearly isomorphic to `fig1SetA` or `fig1SetB`. -/
theorem theorem_1_1 {A : Set (Fin 2 → ZMod 5)}
    (hA : A.IsSumFree) (hcard : 5 ≤ A.ncard) (hnot : ¬ IsNormalSumFree A) :
    AreIso A fig1SetA ∨ AreIso A fig1SetB := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e₁, hm1, h0, hp1⟩ := exists_iso_three_on_y_one hA hcard
  let A₁ : Set (Fin 2 → ZMod 5) := e₁ '' A
  have hIso1 : AreIso A A₁ := ⟨e₁, rfl⟩
  have hA₁_sf : A₁.IsSumFree := hIso1.isSumFree_iff.mp hA
  have hA₁_not : ¬ IsNormalSumFree A₁ := fun h ↦ hnot (hIso1.isNormalSumFree_iff.mpr h)
  let φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 := LinearMap.proj 1
  have hφ_surj : Function.Surjective φ := fun c ↦ ⟨vec2 0 c, rfl⟩
  have hex_off : ∃ p ∈ A₁, p 1 ≠ 1 ∧ p 1 ≠ -1 := by
    by_contra hall
    push Not at hall
    refine hA₁_not (isNormalSumFree_iff_exists_linearMap.mpr ⟨φ, hφ_surj, fun p hp ↦ ?_⟩)
    by_cases h1 : φ p = 1
    · exact Or.inl h1
    · exact Or.inr (hall p hp h1)
  obtain ⟨p, hp_mem, hp_ne1, hp_nem1⟩ := hex_off
  have hp_cases : p = vec2 1 (-2) ∨ p = vec2 (-1) (-2) := by
    rcases compat3_spec (toPair p) (compat3_of_mem hA₁_sf hm1 h0 hp1 hp_mem) hp_ne1 hp_nem1
      with h | h
    · exact Or.inl (toPair_injective h)
    · exact Or.inr (toPair_injective h)
  have hex_four : ∃ e₂ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5),
      vec2 (-1) 1 ∈ e₂ '' A₁ ∧ vec2 0 1 ∈ e₂ '' A₁ ∧
        vec2 1 1 ∈ e₂ '' A₁ ∧ vec2 1 (-2) ∈ e₂ '' A₁ := by
    rcases hp_cases with rfl | rfl
    · exact ⟨LinearEquiv.refl (ZMod 5) (Fin 2 → ZMod 5),
        ⟨_, hm1, rfl⟩, ⟨_, h0, rfl⟩, ⟨_, hp1, rfl⟩, ⟨_, hp_mem, rfl⟩⟩
    · let erefl := mat2Equiv (-1) 0 0 1 neg_one_det_ne_zero
      have hm1' : erefl (vec2 1 1) = vec2 (-1) 1 := by
        ext i; fin_cases i <;> simp [erefl, mat2Equiv]
      have h0' : erefl (vec2 0 1) = vec2 0 1 := by
        ext i; fin_cases i <;> simp [erefl, mat2Equiv]
      have hp1' : erefl (vec2 (-1) 1) = vec2 1 1 := by
        ext i; fin_cases i <;> simp [erefl, mat2Equiv]
      have h1m2' : erefl (vec2 (-1) (-2)) = vec2 1 (-2) := by
        ext i; fin_cases i <;> simp [erefl, mat2Equiv]
      exact ⟨erefl, ⟨_, hp1, hm1'⟩, ⟨_, h0, h0'⟩, ⟨_, hm1, hp1'⟩, ⟨_, hp_mem, h1m2'⟩⟩
  obtain ⟨e₂, qm1, q0, qp1, q1m2⟩ := hex_four
  let A₂ : Set (Fin 2 → ZMod 5) := e₂ '' A₁
  have hIso2 : AreIso A A₂ := hIso1.trans ⟨e₂, rfl⟩
  have hA₂_sf : A₂.IsSumFree := hIso2.isSumFree_iff.mp hA
  have hA₂_card : 5 ≤ A₂.ncard := hIso2.ncard_eq ▸ hcard
  have hnot_both : ¬ (vec2 (-2) 1 ∈ A₂ ∧ vec2 (-1) (-1) ∈ A₂) := by
    rintro ⟨hm21, hm1m1⟩
    have hsum : vec2 (-2) 1 + vec2 1 (-2) = vec2 (-1) (-1) := by
      ext i
      fin_cases i <;> simp <;> ring
    exact hA₂_sf hm21 q1m2 (hsum ▸ hm1m1)
  have hmem6 : ∀ x ∈ A₂,
      x = vec2 (-2) 1 ∨ x = vec2 (-1) 1 ∨ x = vec2 0 1 ∨
        x = vec2 1 1 ∨ x = vec2 1 (-2) ∨ x = vec2 (-1) (-1) := by
    intro x hx
    rcases compat4_spec (toPair x) (compat4_of_mem hA₂_sf qm1 q0 qp1 q1m2 hx) with
      h | h | h | h | h | h
    · exact Or.inl (toPair_injective h)
    · exact Or.inr (Or.inl (toPair_injective h))
    · exact Or.inr (Or.inr (Or.inl (toPair_injective h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (toPair_injective h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPair_injective h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (toPair_injective h)))))
  by_cases hm1m1 : vec2 (-1) (-1) ∈ A₂
  · have hm21_not : vec2 (-2) 1 ∉ A₂ := fun h ↦ hnot_both ⟨h, hm1m1⟩
    have hsubB : A₂ ⊆ fig1SetB := by
      intro x hx
      rcases hmem6 x hx with rfl | h | h | h | h | h
      · exact (hm21_not hx).elim
      · simp [fig1SetB, h]
      · simp [fig1SetB, h]
      · simp [fig1SetB, h]
      · simp [fig1SetB, h]
      · simp [fig1SetB, h]
    have hleB : fig1SetB.ncard ≤ A₂.ncard := by
      rw [fig1SetB_ncard]
      exact hA₂_card
    have heqB : A₂ = fig1SetB :=
      Set.eq_of_subset_of_ncard_le hsubB hleB (Set.toFinite fig1SetB)
    exact Or.inr (heqB ▸ hIso2)
  · have hsubA : A₂ ⊆ fig1SetA := by
      intro x hx
      rcases hmem6 x hx with h | h | h | h | h | rfl
      · simp [fig1SetA, h]
      · simp [fig1SetA, h]
      · simp [fig1SetA, h]
      · simp [fig1SetA, h]
      · simp [fig1SetA, h]
      · exact (hm1m1 hx).elim
    have hleA : fig1SetA.ncard ≤ A₂.ncard := by
      rw [fig1SetA_ncard]
      exact hA₂_card
    have heqA : A₂ = fig1SetA :=
      Set.eq_of_subset_of_ncard_le hsubA hleA (Set.toFinite fig1SetA)
    exact Or.inl (heqA ▸ hIso2)

/-- Every non-normal sum-free subset `A ⊆ Fin 2 → ZMod 5` with `5 ≤ A.ncard` has cardinality
exactly `5`. -/
theorem card_eq_five_of_isSumFree_not_normal_fin_two
    {A : Set (Fin 2 → ZMod 5)} (hA : A.IsSumFree) (hcard : 5 ≤ A.ncard)
    (hnot : ¬ IsNormalSumFree A) : A.ncard = 5 := by
  rcases theorem_1_1 hA hcard hnot with hIso | hIso
  · exact hIso.ncard_eq.trans fig1SetA_ncard
  · exact hIso.ncard_eq.trans fig1SetB_ncard

/-- Every sum-free subset `A ⊆ Fin 2 → ZMod 5` of cardinality at least `6` is normal. -/
theorem isNormalSumFree_of_isSumFree_card_ge_six
    {A : Set (Fin 2 → ZMod 5)} (hA : A.IsSumFree) (hcard : 6 ≤ A.ncard) :
    IsNormalSumFree A := by
  by_contra hnot
  have h5 := card_eq_five_of_isSumFree_not_normal_fin_two hA (by omega) hnot
  omega

/-- Exact value of the first sum-free number in dimension `2`: `sfNumber (Fin 2 → ZMod 5) 1 = 5`. -/
theorem sfNumber_fin_two_one : sfNumber (Fin 2 → ZMod 5) 1 = 5 := by
  refine le_antisymm ?_ ?_
  · refine sfNumber_le fun A hA ↦ ?_
    obtain ⟨hA_sf, hA_not⟩ := (mem_SFSet_one_iff (by norm_num)).mp hA
    by_contra hlt
    push Not at hlt
    exact hA_not (isNormalSumFree_of_isSumFree_card_ge_six hA_sf hlt)
  · have hmem : fig1SetA ∈ SFSet (Fin 2 → ZMod 5) 1 :=
      (mem_SFSet_one_iff (by norm_num)).mpr ⟨fig1SetA_isSumFree, not_isNormalSumFree_fig1SetA⟩
    calc 5 = fig1SetA.ncard := fig1SetA_ncard.symm
      _ ≤ sfNumber (Fin 2 → ZMod 5) 1 := le_sfNumber hmem

end PlanarClassification

end Papers.arxiv_2604_02894
