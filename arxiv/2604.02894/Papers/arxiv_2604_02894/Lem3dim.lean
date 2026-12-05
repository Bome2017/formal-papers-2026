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
public import Papers.arxiv_2604_02894.FishySetup
public import Papers.arxiv_2604_02894.PlanarSumFree

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Fiber Classification (Lemma 5.7)

This module formalizes the three-dimensional fiber classification of sum-free subsets of
`(ZMod 5)^3` from Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite vector spaces
II"* (`arXiv:2604.02894`), under standard Lean axioms:

1. **Natural-number prototype weights**: `fAlphaNat`, `fBetaNat`, `fGammaNat`, and `fTauNat`,
   together with cast-to-`ℝ` compatibility lemmas (`coe_fAlphaNat`, `coe_fBetaNat`, `coe_fGammaNat`,
   `coe_fTauNat`).
2. **Three-dimensional classification**: If `A ⊆ (ZMod 5)^3` is sum-free and its vertical fibers
   `{z | vec3 x y z ∈ A}` have cardinalities matching `fTau τ (vec2 x y)` (or `fTau τ (φ P)` for a
   linear automorphism `φ` of `(ZMod 5)^2`), then `τ ∈ {.alpha, .beta}` (case `.gamma` is
   impossible) and `A` is linearly isomorphic to `lambdaSet` (`lem_3dim`, `lem_3dim_nat`,
   `lem_3dim_comp_equiv`, `lem_3dim_comp_equiv_nat`).

## Source correspondence

- `VL-configurations.tex` (Section `VL-sets`):
  - Lemma 5.7: `lem_3dim`, `lem_3dim_nat`, `lem_3dim_comp_equiv`,
    `lem_3dim_comp_equiv_nat`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Natural-Number Prototype Weights -/

section NatWeights

/-- Natural-number weight function corresponding to `fAlpha`. -/
def fAlphaNat (P : Fin 2 → ZMod 5) : ℕ :=
  if (P 0, P 1) = (1, 0) ∨ (P 0, P 1) = (-1, 0) ∨
      (P 0, P 1) = (0, 1) ∨ (P 0, P 1) = (0, -1) then 5
  else if (P 0, P 1) = (-1, 2) ∨ (P 0, P 1) = (2, 1) ∨
      (P 0, P 1) = (1, -2) ∨ (P 0, P 1) = (-2, -1) then 2
  else 0

/-- Natural-number weight function corresponding to `fBeta`. -/
def fBetaNat (P : Fin 2 → ZMod 5) : ℕ :=
  if (P 0, P 1) = (-1, 0) ∨ (P 0, P 1) = (1, 0) then 4
  else if P 1 ≠ 0 then 1
  else 0

/-- Natural-number weight function corresponding to `fGamma`. -/
def fGammaNat (P : Fin 2 → ZMod 5) : ℕ :=
  if P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] then 4
  else if (P 0 ∈ ({-2, -1, 1, 2} : Finset (ZMod 5)) ∧
      P 1 ∈ ({-2, 2} : Finset (ZMod 5))) ∨
      (P 0 ∈ ({-2, 2} : Finset (ZMod 5)) ∧ P 1 ∈ ({-1, 1} : Finset (ZMod 5))) then 1
  else 0

/-- Natural-number weight function indexed by `FishyType`. -/
def fTauNat : FishyType → (Fin 2 → ZMod 5) → ℕ
  | .alpha => fAlphaNat
  | .beta => fBetaNat
  | .gamma => fGammaNat

/-- Value of `fTauNat` on `.alpha`. -/
@[simp]
theorem fTauNat_alpha (P : Fin 2 → ZMod 5) : fTauNat .alpha P = fAlphaNat P := rfl

/-- Value of `fTauNat` on `.beta`. -/
@[simp]
theorem fTauNat_beta (P : Fin 2 → ZMod 5) : fTauNat .beta P = fBetaNat P := rfl

/-- Value of `fTauNat` on `.gamma`. -/
@[simp]
theorem fTauNat_gamma (P : Fin 2 → ZMod 5) : fTauNat .gamma P = fGammaNat P := rfl

private lemma zmod5_cases : ∀ x : ZMod 5,
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  decide

private lemma vec2_eq_coords (P : Fin 2 → ZMod 5) : P = vec2 (P 0) (P 1) := by
  ext i
  fin_cases i <;> rfl

/-- Real cast of `fAlphaNat` equals `fAlpha`. -/
@[simp]
theorem coe_fAlphaNat (P : Fin 2 → ZMod 5) : (fAlphaNat P : ℝ) = fAlpha P := by
  rw [vec2_eq_coords P]
  rcases zmod5_cases (P 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases zmod5_cases (P 1) with h1 | h1 | h1 | h1 | h1 <;>
    rw [h0, h1] <;>
    first | exact Nat.cast_zero | exact Nat.cast_ofNat

/-- Real cast of `fBetaNat` equals `fBeta`. -/
@[simp]
theorem coe_fBetaNat (P : Fin 2 → ZMod 5) : (fBetaNat P : ℝ) = fBeta P := by
  rw [vec2_eq_coords P]
  rcases zmod5_cases (P 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases zmod5_cases (P 1) with h1 | h1 | h1 | h1 | h1 <;>
    rw [h0, h1] <;>
    first | exact Nat.cast_zero | exact Nat.cast_one | exact Nat.cast_ofNat

/-- Real cast of `fGammaNat` equals `fGamma`. -/
@[simp]
theorem coe_fGammaNat (P : Fin 2 → ZMod 5) : (fGammaNat P : ℝ) = fGamma P := by
  rw [vec2_eq_coords P]
  rcases zmod5_cases (P 0) with h0 | h0 | h0 | h0 | h0 <;>
    rcases zmod5_cases (P 1) with h1 | h1 | h1 | h1 | h1 <;>
    rw [h0, h1] <;>
    first | exact Nat.cast_zero | exact Nat.cast_one | exact Nat.cast_ofNat

/-- Real cast of `fTauNat` equals `fTau`. -/
@[simp]
theorem coe_fTauNat (τ : FishyType) (P : Fin 2 → ZMod 5) :
    (fTauNat τ P : ℝ) = fTau τ P := by
  cases τ
  · exact coe_fAlphaNat P
  · exact coe_fBetaNat P
  · exact coe_fGammaNat P

end NatWeights

/-! ### 2. Fiber Helpers and Linear Transformations -/

section FiberHelpers

private noncomputable def fiber (A : Set (Fin 3 → ZMod 5)) (x y : ZMod 5) :
    Finset (ZMod 5) := by
  classical
  exact {z : ZMod 5 | vec3 x y z ∈ A}.toFinset

private lemma mem_fiber {A : Set (Fin 3 → ZMod 5)} {x y z : ZMod 5} :
    z ∈ fiber A x y ↔ vec3 x y z ∈ A := by
  classical
  simp [fiber]

private lemma card_fiber {A : Set (Fin 3 → ZMod 5)} (x y : ZMod 5) :
    (fiber A x y).card = {z : ZMod 5 | vec3 x y z ∈ A}.ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  simp [fiber]

private lemma fiber_eq_univ_of_card_five {S : Finset (ZMod 5)} (hcard : S.card = 5) :
    S = Finset.univ :=
  Finset.eq_univ_of_card S (by simpa using hcard)

private lemma fiber_eq_empty_of_card_zero {S : Finset (ZMod 5)} (hcard : S.card = 0) :
    S = ∅ :=
  Finset.card_eq_zero.mp hcard

private lemma exists_notMem_of_card_four {S : Finset (ZMod 5)} (hcard : S.card = 4) :
    ∃ c : ZMod 5, c ∉ S := by
  have hcomp : (Sᶜ).card = 1 := by
    rw [Finset.card_compl, ZMod.card, hcard]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Sᶜ).card)
  exact ⟨c, Finset.mem_compl.mp hc⟩

private lemma eq_erase_zero_of_card_four {S : Finset (ZMod 5)}
    (hcard : S.card = 4) (h0 : (0 : ZMod 5) ∉ S) :
    S = Finset.univ.erase 0 := by
  have hsub : S ⊆ Finset.univ.erase 0 := Finset.subset_erase.mpr ⟨Finset.subset_univ S, h0⟩
  have hle : (Finset.univ.erase (0 : ZMod 5)).card ≤ S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card, hcard]
  exact Finset.eq_of_subset_of_card_le hsub hle

private lemma vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ZMod 5) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> rfl

private lemma disjoint_add_fiber {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree)
    (x₁ y₁ x₂ y₂ : ZMod 5) :
    Disjoint (fiber A x₁ y₁ + fiber A x₂ y₂) (fiber A (x₁ + x₂) (y₁ + y₂)) := by
  rw [Finset.disjoint_left]
  intro z hz12 hz3
  rw [Finset.mem_add] at hz12
  rcases hz12 with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rw [mem_fiber] at hz₁ hz₂ hz3
  exact hA hz₁ hz₂ (vec3_add x₁ y₁ z₁ x₂ y₂ z₂ ▸ hz3)

private lemma singleton_eq_of_disjoint_add_erase_zero {X Y : Finset (ZMod 5)}
    (hX : X.card = 1) (hY : Y.card = 1)
    (hdisj : Disjoint (X + Finset.univ.erase 0) Y) : X = Y := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hX
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hY
  congr 1
  by_contra hab
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hmem : b ∈ ({a} : Finset (ZMod 5)) + Finset.univ.erase 0 :=
    Finset.mem_add.mpr ⟨a, Finset.mem_singleton_self a, b - a,
      Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩, add_sub_cancel a b⟩
  exact Finset.disjoint_left.mp hdisj hmem (Finset.mem_singleton_self b)

private lemma fiber_eq_of_step {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree)
    {dx dy : ZMod 5} (hstep : fiber A dx dy = Finset.univ.erase 0)
    {x y : ZMod 5} (h1 : (fiber A x y).card = 1)
    (h2 : (fiber A (x + dx) (y + dy)).card = 1) :
    fiber A x y = fiber A (x + dx) (y + dy) :=
  singleton_eq_of_disjoint_add_erase_zero h1 h2
    (hstep ▸ disjoint_add_fiber hA x y dx dy)

private lemma fiber_eq_of_step_eq {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree)
    {dx dy x y x' y' : ZMod 5} (hstep : fiber A dx dy = Finset.univ.erase 0)
    (hx : x + dx = x') (hy : y + dy = y')
    (h1 : (fiber A x y).card = 1) (h2 : (fiber A x' y').card = 1) :
    fiber A x y = fiber A x' y' := by
  subst hx hy
  exact fiber_eq_of_step hA hstep h1 h2

private lemma eq_zero_of_add_notMem_erase_zero {a b : ZMod 5}
    (hnot : a + b ∉ Finset.univ.erase (0 : ZMod 5)) : a + b = 0 := by
  by_contra hne
  exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)

private def zAffineEquiv (a b c : ZMod 5) (ha : a ≠ 0) :
    (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  { toFun := fun v ↦ vec3 (v 0) (v 1) (a * v 2 + b * v 0 + c * v 1)
    invFun := fun w ↦ vec3 (w 0) (w 1) (a⁻¹ * (w 2 - b * w 0 - c * w 1))
    map_add' := fun u v ↦ by
      ext i
      fin_cases i
      · simp
      · simp
      · simp; ring
    map_smul' := fun r v ↦ by
      ext i
      fin_cases i
      · simp
      · simp
      · simp; ring
    left_inv := fun v ↦ by
      ext i
      fin_cases i
      · rfl
      · rfl
      · change a⁻¹ * (a * v 2 + b * v 0 + c * v 1 - b * v 0 - c * v 1) = v 2
        have hsub : a * v 2 + b * v 0 + c * v 1 - b * v 0 - c * v 1 = a * v 2 := by ring
        rw [hsub, inv_mul_cancel_left₀ ha]
    right_inv := fun w ↦ by
      ext i
      fin_cases i
      · rfl
      · rfl
      · change a * (a⁻¹ * (w 2 - b * w 0 - c * w 1)) + b * w 0 + c * w 1 = w 2
        rw [mul_inv_cancel_left₀ ha]
        ring }

private lemma zAffineEquiv_vec3 (a b c : ZMod 5) (ha : a ≠ 0) (x y z : ZMod 5) :
    zAffineEquiv a b c ha (vec3 x y z) = vec3 x y (a * z + b * x + c * y) := by
  ext i
  fin_cases i <;> simp [zAffineEquiv]

private lemma fiber_zAffineEquiv (A : Set (Fin 3 → ZMod 5)) (a b c : ZMod 5) (ha : a ≠ 0)
    (x y : ZMod 5) :
    fiber ((zAffineEquiv a b c ha) '' A) x y =
      (fiber A x y).image (fun z ↦ a * z + b * x + c * y) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext w
  rw [mem_fiber, Finset.mem_image]
  constructor
  · rintro ⟨v, hvA, hvw⟩
    have hv0 : v 0 = x := by simpa [zAffineEquiv] using congr_fun hvw 0
    have hv1 : v 1 = y := by simpa [zAffineEquiv] using congr_fun hvw 1
    have hv2 : a * v 2 + b * x + c * y = w := by
      have h2 := congr_fun hvw 2
      simpa [zAffineEquiv, hv0, hv1] using h2
    refine ⟨v 2, mem_fiber.mpr ?_, hv2⟩
    have hvvec : vec3 x y (v 2) = v := by
      ext i
      fin_cases i
      · exact hv0.symm
      · exact hv1.symm
      · rfl
    rwa [hvvec]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨vec3 x y z, mem_fiber.mp hz, zAffineEquiv_vec3 a b c ha x y z⟩

private lemma card_fiber_zAffineEquiv (A : Set (Fin 3 → ZMod 5)) (a b c : ZMod 5) (ha : a ≠ 0)
    (x y : ZMod 5) :
    (fiber ((zAffineEquiv a b c ha) '' A) x y).card = (fiber A x y).card := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [fiber_zAffineEquiv]
  refine Finset.card_image_of_injective _ fun z₁ z₂ h ↦ ?_
  have hmul : a * z₁ = a * z₂ := by linear_combination h
  exact mul_left_cancel₀ ha hmul

private lemma fiber_zAffineEquiv_univ (A : Set (Fin 3 → ZMod 5)) (a b c : ZMod 5) (ha : a ≠ 0)
    {x y : ZMod 5} (huniv : fiber A x y = Finset.univ) :
    fiber ((zAffineEquiv a b c ha) '' A) x y = Finset.univ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [fiber_zAffineEquiv, huniv]
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  refine ⟨a⁻¹ * (w - b * x - c * y), ?_⟩
  rw [mul_inv_cancel_left₀ ha]
  ring

private def inLambda (x y z : ZMod 5) : Bool :=
  ((x == 1 || x == -1) && y == 0) ||
  ((y == 1 || y == -1) && x == 0) ||
  (x == -1 && y == 2 && (z == 0 || z == 1)) ||
  (x == 2 && y == 1 && (z == 1 || z == 2)) ||
  (x == 1 && y == -2 && (z == 0 || z == -1)) ||
  (x == -2 && y == -1 && (z == -1 || z == -2))

private lemma mem_lambdaFinset_iff :
    ∀ x y z : ZMod 5, vec3 x y z ∈ lambdaFinset ↔ inLambda x y z = true := by
  decide

private lemma mem_lambdaSet_iff (x y z : ZMod 5) :
    vec3 x y z ∈ lambdaSet ↔ inLambda x y z = true := by
  rw [← coe_lambdaFinset, Finset.mem_coe]
  exact mem_lambdaFinset_iff x y z

end FiberHelpers

/-! ### 3. Case Analysis for `fAlpha`, `fBeta`, and `fGamma` -/

section CaseAnalysis

private lemma alpha_no_vertical_line :
    ¬ ∃ u : ZMod 5,
      ∀ x ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)), u * x = 1 ∨ u * x = -1 := by
  decide

private def isAlphaAxis (x y : ZMod 5) : Bool :=
  ((x == 1 || x == -1) && y == 0) || ((y == 1 || y == -1) && x == 0)

private def alphaTargetFiber (x y : ZMod 5) : Finset (ZMod 5) :=
  if isAlphaAxis x y then Finset.univ
  else if x == -1 && y == 2 then {0, 1}
  else if x == 2 && y == 1 then {1, 2}
  else if x == 1 && y == -2 then {-1, 0}
  else if x == -2 && y == -1 then {-2, -1}
  else ∅

private lemma mem_alphaTargetFiber_iff :
    ∀ x y z : ZMod 5, z ∈ alphaTargetFiber x y ↔ inLambda x y z = true := by
  decide

private lemma fAlphaNat_of_axis :
    ∀ x y : ZMod 5, isAlphaAxis x y = true → fAlphaNat (vec2 x y) = 5 := by
  decide

private lemma alphaTargetFiber_of_axis :
    ∀ x y : ZMod 5, isAlphaAxis x y = true → alphaTargetFiber x y = Finset.univ := by
  decide

private lemma alphaTargetFiber_m1_2 : alphaTargetFiber (-1) 2 = {0, 1} := by decide
private lemma alphaTargetFiber_2_1 : alphaTargetFiber 2 1 = {1, 2} := by decide
private lemma alphaTargetFiber_1_m2 : alphaTargetFiber 1 (-2) = {-1, 0} := by decide
private lemma alphaTargetFiber_m2_m1 : alphaTargetFiber (-2) (-1) = {-2, -1} := by decide

private lemma fAlphaNat_of_other :
    ∀ x y : ZMod 5,
      isAlphaAxis x y = false →
      (x, y) ≠ (-1, 2) → (x, y) ≠ (2, 1) → (x, y) ≠ (1, -2) → (x, y) ≠ (-2, -1) →
      fAlphaNat (vec2 x y) = 0 := by
  decide

private lemma alphaTargetFiber_of_other :
    ∀ x y : ZMod 5,
      isAlphaAxis x y = false →
      (x, y) ≠ (-1, 2) → (x, y) ≠ (2, 1) → (x, y) ≠ (1, -2) → (x, y) ≠ (-2, -1) →
      alphaTargetFiber x y = ∅ := by
  decide

private lemma fAlphaNat_tail_card :
    ∀ x ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)), fAlphaNat (vec2 x (-2 * x)) = 2 := by
  decide

private lemma zmod5_card_four_tail :
    ({-1, 2, 1, -2} : Finset (ZMod 5)).card = 4 := by
  decide

private lemma zmod5_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_neg_one_ne_zero : (-1 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_neg_two_ne_zero : (-2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_three_eq_neg_two : (3 : ZMod 5) = -2 := by decide
private lemma zmod5_four_eq_neg_one : (4 : ZMod 5) = -1 := by decide

private lemma alpha_tail_m1 :
    (-1 : ZMod 5) ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)) ∧
    (-2 * (-1) : ZMod 5) = 2 ∧
    ({2 + 2 * (-1), -2 + 2 * (-1)} : Finset (ZMod 5)) = {0, 1} := by
  decide

private lemma alpha_tail_2 :
    (2 : ZMod 5) ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)) ∧
    (-2 * (2 : ZMod 5) : ZMod 5) = 1 ∧
    ({2 + 2 * (2 : ZMod 5), -2 + 2 * (2 : ZMod 5)} : Finset (ZMod 5)) = {1, 2} := by
  decide

private lemma alpha_tail_1 :
    (1 : ZMod 5) ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)) ∧
    (-2 * (1 : ZMod 5) : ZMod 5) = -2 ∧
    ({2 + 2 * (1 : ZMod 5), -2 + 2 * (1 : ZMod 5)} : Finset (ZMod 5)) = {-1, 0} := by
  decide

private lemma alpha_tail_m2 :
    (-2 : ZMod 5) ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)) ∧
    (-2 * (-2 : ZMod 5) : ZMod 5) = -1 ∧
    ({2 + 2 * (-2 : ZMod 5), -2 + 2 * (-2 : ZMod 5)} : Finset (ZMod 5)) = {-2, -1} := by
  decide

private lemma lem_3dim_alpha {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree)
    (hfiber : ∀ x y : ZMod 5, (fiber A x y).card = fAlphaNat (vec2 x y)) :
    AreIso A lambdaSet := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let uMap : (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 3 → ZMod 5) :=
    { toFun := fun P ↦ vec3 (P 0) (-2 * P 0) (P 1)
      map_add' := fun P Q ↦ by
        ext i
        fin_cases i
        · simp
        · simp; ring
        · simp
      map_smul' := fun r P ↦ by
        ext i
        fin_cases i
        · simp
        · simp; ring
        · simp }
  let A_U : Set (Fin 2 → ZMod 5) := uMap ⁻¹' A
  have hA_U_sf : A_U.IsSumFree := hA.preimage uMap.toAddMonoidHom
  have hcard_tail : ∀ x ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)),
      (fiber A x (-2 * x)).card = 2 := fun x hx ↦
    (hfiber x (-2 * x)).trans (fAlphaNat_tail_card x hx)
  let S_U : Finset (Fin 2 → ZMod 5) :=
    ({-1, 2, 1, -2} : Finset (ZMod 5)).biUnion fun x ↦
      (fiber A x (-2 * x)).image (vec2 x)
  have hS_U_sub : (S_U : Set (Fin 2 → ZMod 5)) ⊆ A_U := by
    intro P hP
    rw [Finset.mem_coe, Finset.mem_biUnion] at hP
    rcases hP with ⟨x, _, hPx⟩
    rw [Finset.mem_image] at hPx
    rcases hPx with ⟨z, hz, rfl⟩
    change vec3 (vec2 x z 0) (-2 * vec2 x z 0) (vec2 x z 1) ∈ A
    simpa [mem_fiber] using hz
  have hS_U_card : S_U.card = 8 := by
    rw [Finset.card_biUnion]
    · have hsum : ∑ x ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)),
          ((fiber A x (-2 * x)).image (vec2 x)).card =
          ∑ _x ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)), 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.card_image_of_injective _ fun z₁ z₂ h ↦ congr_fun h 1]
        exact hcard_tail x hx
      rw [hsum, Finset.sum_const, smul_eq_mul, zmod5_card_four_tail]
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨z₁, _, rfl⟩
      rcases h2 with ⟨z₂, _, hz⟩
      exact hne (congr_fun hz 0).symm
  have hA_U_card : 6 ≤ A_U.ncard := by
    have hle := Set.ncard_le_ncard hS_U_sub (Set.toFinite A_U)
    rw [Set.ncard_coe_finset, hS_U_card] at hle
    omega
  have hnorm : IsNormalSumFree A_U :=
    isNormalSumFree_of_isSumFree_card_ge_six hA_U_sf hA_U_card
  obtain ⟨ψ, _, hψ_vals⟩ := isNormalSumFree_iff_exists_linearMap.mp hnorm
  let u : ZMod 5 := ψ (vec2 1 0)
  let v : ZMod 5 := ψ (vec2 0 1)
  have hψ_eq : ∀ x z : ZMod 5, ψ (vec2 x z) = u * x + v * z := by
    intro x z
    have hdecomp : vec2 x z = x • vec2 1 0 + z • vec2 0 1 := by
      ext i
      fin_cases i <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x u, mul_comm z v]
  have hv0 : v ≠ 0 := by
    intro hv
    apply alpha_no_vertical_line
    refine ⟨u, fun x hx ↦ ?_⟩
    have hpos : 0 < (fiber A x (-2 * x)).card := by
      rw [hcard_tail x hx]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hmemU : vec2 x z ∈ A_U := by
      change vec3 (vec2 x z 0) (-2 * vec2 x z 0) (vec2 x z 1) ∈ A
      simpa [mem_fiber] using hz
    have hval := hψ_vals (vec2 x z) hmemU
    rw [hψ_eq x z, hv, zero_mul, add_zero] at hval
    exact hval
  let a : ZMod 5 := 2 * v
  let b : ZMod 5 := 2 * u + 2
  have ha0 : a ≠ 0 := mul_ne_zero zmod5_two_ne_zero hv0
  let e := zAffineEquiv a b 0 ha0
  let A' : Set (Fin 3 → ZMod 5) := e '' A
  have htail_eq : ∀ x ∈ ({-1, 2, 1, -2} : Finset (ZMod 5)),
      fiber A' x (-2 * x) = {2 + 2 * x, -2 + 2 * x} := by
    intro x hx
    have hsub : fiber A' x (-2 * x) ⊆ {2 + 2 * x, -2 + 2 * x} := by
      intro w hw
      rw [fiber_zAffineEquiv, Finset.mem_image] at hw
      rcases hw with ⟨z, hz, rfl⟩
      have hmemU : vec2 x z ∈ A_U := by
        change vec3 (vec2 x z 0) (-2 * vec2 x z 0) (vec2 x z 1) ∈ A
        simpa [mem_fiber] using hz
      have hval := hψ_vals (vec2 x z) hmemU
      rw [hψ_eq x z] at hval
      have hlin : a * z + b * x + 0 * (-2 * x) = 2 * (u * x + v * z) + 2 * x := by
        simp only [a, b]
        ring
      rw [hlin, Finset.mem_insert, Finset.mem_singleton]
      rcases hval with h1 | hm1
      · left; rw [h1]; ring
      · right; rw [hm1]; ring
    have hcard_le : ({2 + 2 * x, -2 + 2 * x} : Finset (ZMod 5)).card ≤
        (fiber A' x (-2 * x)).card := by
      rw [card_fiber_zAffineEquiv, hcard_tail x hx]
      exact Finset.card_le_two
    exact Finset.eq_of_subset_of_card_le hsub hcard_le
  have hm12 : fiber A' (-1) 2 = {0, 1} := by
    have h := htail_eq (-1) alpha_tail_m1.1
    rwa [alpha_tail_m1.2.1, alpha_tail_m1.2.2] at h
  have h21 : fiber A' 2 1 = {1, 2} := by
    have h := htail_eq 2 alpha_tail_2.1
    rwa [alpha_tail_2.2.1, alpha_tail_2.2.2] at h
  have h1m2 : fiber A' 1 (-2) = {-1, 0} := by
    have h := htail_eq 1 alpha_tail_1.1
    rwa [alpha_tail_1.2.1, alpha_tail_1.2.2] at h
  have hm2m1 : fiber A' (-2) (-1) = {-2, -1} := by
    have h := htail_eq (-2) alpha_tail_m2.1
    rwa [alpha_tail_m2.2.1, alpha_tail_m2.2.2] at h
  have hfiber_eq : ∀ x y : ZMod 5, fiber A' x y = alphaTargetFiber x y := by
    intro x y
    by_cases hax : isAlphaAxis x y = true
    · rw [alphaTargetFiber_of_axis x y hax]
      exact fiber_zAffineEquiv_univ A a b 0 ha0
        (fiber_eq_univ_of_card_five ((hfiber x y).trans (fAlphaNat_of_axis x y hax)))
    · rw [Bool.not_eq_true] at hax
      by_cases h1 : (x, y) = (-1, 2)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        rw [hm12, alphaTargetFiber_m1_2]
      · by_cases h2 : (x, y) = (2, 1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          rw [h21, alphaTargetFiber_2_1]
        · by_cases h3 : (x, y) = (1, -2)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
            rw [h1m2, alphaTargetFiber_1_m2]
          · by_cases h4 : (x, y) = (-2, -1)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
              rw [hm2m1, alphaTargetFiber_m2_m1]
            · rw [alphaTargetFiber_of_other x y hax h1 h2 h3 h4]
              refine fiber_eq_empty_of_card_zero ?_
              rw [card_fiber_zAffineEquiv, hfiber x y,
                fAlphaNat_of_other x y hax h1 h2 h3 h4]
  have hA'_eq : A' = lambdaSet := by
    ext v
    have hvvec : vec3 (v 0) (v 1) (v 2) = v := by
      ext i
      fin_cases i <;> rfl
    rw [← hvvec, ← mem_fiber, hfiber_eq (v 0) (v 1), mem_alphaTargetFiber_iff, mem_lambdaSet_iff]
  exact ⟨e, hA'_eq⟩

private def inBetaCanon (k x y z : ZMod 5) : Bool :=
  ((x == 1 || x == -1) && y == 0 && z != 0) ||
  ((y == 1 || y == -1) && z == 0) ||
  (y == 2 && z == k) ||
  (y == -2 && z == -k)

private def betaTargetFiber (k x y : ZMod 5) : Finset (ZMod 5) :=
  if (x == 1 || x == -1) && y == 0 then Finset.univ.erase 0
  else if y == 1 || y == -1 then {0}
  else if y == 2 then {k}
  else if y == -2 then {-k}
  else ∅

private lemma mem_betaTargetFiber_one_iff :
    ∀ x y z : ZMod 5, z ∈ betaTargetFiber 1 x y ↔ inBetaCanon 1 x y z = true := by
  decide

private lemma mem_betaTargetFiber_two_iff :
    ∀ x y z : ZMod 5, z ∈ betaTargetFiber 2 x y ↔ inBetaCanon 2 x y z = true := by
  decide

private lemma betaTargetFiber_y0_1 :
    ∀ k : ZMod 5, betaTargetFiber k 1 0 = Finset.univ.erase 0 := by
  decide

private lemma betaTargetFiber_y0_m1 :
    ∀ k : ZMod 5, betaTargetFiber k (-1) 0 = Finset.univ.erase 0 := by
  decide

private lemma betaTargetFiber_y0_zero :
    ∀ k x : ZMod 5, x ≠ 1 → x ≠ -1 → betaTargetFiber k x 0 = ∅ := by
  decide

private lemma betaTargetFiber_y1 :
    ∀ k x : ZMod 5, betaTargetFiber k x 1 = {0} := by
  decide

private lemma betaTargetFiber_ym1 :
    ∀ k x : ZMod 5, betaTargetFiber k x (-1) = {0} := by
  decide

private lemma betaTargetFiber_y2 :
    ∀ k x : ZMod 5, betaTargetFiber k x 2 = {k} := by
  decide

private lemma betaTargetFiber_ym2 :
    ∀ k x : ZMod 5, betaTargetFiber k x (-2) = {-k} := by
  decide

private def betaEquiv1 : (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) where
  toFun v := vec3 (v 2) (v 1 - 2 * v 2) (2 * v 0 + 2 * v 2)
  invFun w := vec3 (3 * w 2 - w 0) (w 1 + 2 * w 0) (w 0)
  map_add' u v := by
    ext i
    fin_cases i
    · simp
    · simp; ring
    · simp; ring
  map_smul' r v := by
    ext i
    fin_cases i
    · simp
    · simp; ring
    · simp; ring
  left_inv v := by
    ext i
    fin_cases i
    · change 3 * (2 * v 0 + 2 * v 2) - v 2 = v 0
      have h6 : (3 * 2 : ZMod 5) = 1 := by decide
      have h5 : (3 * 2 - 1 : ZMod 5) = 0 := by decide
      calc 3 * (2 * v 0 + 2 * v 2) - v 2
          = (3 * 2) * v 0 + (3 * 2 - 1) * v 2 := by ring
        _ = 1 * v 0 + 0 * v 2 := by rw [h5, h6]
        _ = v 0 := by ring
    · change (v 1 - 2 * v 2) + 2 * v 2 = v 1
      ring
    · rfl
  right_inv w := by
    ext i
    fin_cases i
    · rfl
    · change (w 1 + 2 * w 0) - 2 * w 0 = w 1
      ring
    · change 2 * (3 * w 2 - w 0) + 2 * w 0 = w 2
      have h6 : (2 * 3 : ZMod 5) = 1 := by decide
      calc 2 * (3 * w 2 - w 0) + 2 * w 0
          = (2 * 3) * w 2 := by ring
        _ = 1 * w 2 := by rw [h6]
        _ = w 2 := one_mul (w 2)

private def betaEquiv2 : (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) where
  toFun v := vec3 (v 1 - v 2) (2 * v 2) (2 * v 0 + 3 * v 2)
  invFun w := vec3 (3 * w 2 - 2 * w 1) (w 0 + 3 * w 1) (3 * w 1)
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i
    · change 3 * (2 * v 0 + 3 * v 2) - 2 * (2 * v 2) = v 0
      have h6 : (3 * 2 : ZMod 5) = 1 := by decide
      have h5 : (3 * 3 - 2 * 2 : ZMod 5) = 0 := by decide
      calc 3 * (2 * v 0 + 3 * v 2) - 2 * (2 * v 2)
          = (3 * 2) * v 0 + (3 * 3 - 2 * 2) * v 2 := by ring
        _ = 1 * v 0 + 0 * v 2 := by rw [h6, h5]
        _ = v 0 := by ring
    · change (v 1 - v 2) + 3 * (2 * v 2) = v 1
      have h5 : (3 * 2 - 1 : ZMod 5) = 0 := by decide
      calc (v 1 - v 2) + 3 * (2 * v 2)
          = v 1 + (3 * 2 - 1) * v 2 := by ring
        _ = v 1 + 0 * v 2 := by rw [h5]
        _ = v 1 := by ring
    · change 3 * (2 * v 2) = v 2
      have h6 : (3 * 2 : ZMod 5) = 1 := by decide
      calc 3 * (2 * v 2) = (3 * 2) * v 2 := by ring
        _ = 1 * v 2 := by rw [h6]
        _ = v 2 := one_mul (v 2)
  right_inv w := by
    ext i
    fin_cases i
    · change (w 0 + 3 * w 1) - 3 * w 1 = w 0
      ring
    · change 2 * (3 * w 1) = w 1
      have h6 : (2 * 3 : ZMod 5) = 1 := by decide
      calc 2 * (3 * w 1) = (2 * 3) * w 1 := by ring
        _ = 1 * w 1 := by rw [h6]
        _ = w 1 := one_mul (w 1)
    · change 2 * (3 * w 2 - 2 * w 1) + 3 * (3 * w 1) = w 2
      have h6 : (2 * 3 : ZMod 5) = 1 := by decide
      have h5 : (3 * 3 - 2 * 2 : ZMod 5) = 0 := by decide
      calc 2 * (3 * w 2 - 2 * w 1) + 3 * (3 * w 1)
          = (2 * 3) * w 2 + (3 * 3 - 2 * 2) * w 1 := by ring
        _ = 1 * w 2 + 0 * w 1 := by rw [h6, h5]
        _ = w 2 := by ring

private lemma betaEquiv1_bool :
    ∀ x y z : ZMod 5,
      inBetaCanon 1 x y z = inLambda z (y - 2 * z) (2 * x + 2 * z) := by
  decide

private lemma betaEquiv2_bool :
    ∀ x y z : ZMod 5,
      inBetaCanon 2 x y z = inLambda (y - z) (2 * z) (2 * x + 3 * z) := by
  decide

private lemma fBetaNat_one_zero : fBetaNat (vec2 1 0) = 4 := by decide

private lemma fBetaNat_neg_one_zero : fBetaNat (vec2 (-1) 0) = 4 := by decide

private lemma fBetaNat_of_ne_zero :
    ∀ x y : ZMod 5, y ≠ 0 → fBetaNat (vec2 x y) = 1 := by
  decide

private lemma fBetaNat_zero_iff :
    ∀ x y : ZMod 5, fBetaNat (vec2 x y) = 0 ↔ y = 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
  decide

private lemma zmod5_mul_eps :
    ∀ d : ZMod 5, d ≠ 0 →
      let ε : ZMod 5 := if d = 1 ∨ d = 2 then 1 else -1
      ε * d = 1 ∨ ε * d = 2 := by
  decide

private lemma lem_3dim_beta {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree)
    (hfiber : ∀ x y : ZMod 5, (fiber A x y).card = fBetaNat (vec2 x y)) :
    AreIso A lambdaSet := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h10_card : (fiber A 1 0).card = 4 := (hfiber 1 0).trans fBetaNat_one_zero
  obtain ⟨c₀, hc₀⟩ := exists_notMem_of_card_four h10_card
  let e₁ := zAffineEquiv 1 (-c₀) 0 zmod5_one_ne_zero
  let A₁ : Set (Fin 3 → ZMod 5) := e₁ '' A
  have hIso1 : AreIso A A₁ := ⟨e₁, rfl⟩
  have hA₁_sf : A₁.IsSumFree := hIso1.isSumFree_iff.mp hA
  have hfiber₁ : ∀ x y : ZMod 5, (fiber A₁ x y).card = fBetaNat (vec2 x y) := fun x y ↦
    (card_fiber_zAffineEquiv A 1 (-c₀) 0 zmod5_one_ne_zero x y).trans (hfiber x y)
  have h10_0 : (0 : ZMod 5) ∉ fiber A₁ 1 0 := by
    rw [fiber_zAffineEquiv, Finset.mem_image]
    rintro ⟨z, hz, hz0⟩
    have hzc : z = c₀ := by linear_combination hz0
    exact hc₀ (hzc ▸ hz)
  have h10_eq : fiber A₁ 1 0 = Finset.univ.erase 0 :=
    eq_erase_zero_of_card_four ((hfiber₁ 1 0).trans fBetaNat_one_zero) h10_0
  have hrow_const : ∀ x y : ZMod 5, y ≠ 0 → fiber A₁ x y = fiber A₁ 0 y := by
    intro x y hy
    have hstep : ∀ k : ℕ, fiber A₁ (k : ZMod 5) y = fiber A₁ 0 y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : (fiber A₁ (k : ZMod 5) y).card = 1 :=
          (hfiber₁ _ y).trans (fBetaNat_of_ne_zero _ y hy)
        have h2 : (fiber A₁ ((k : ZMod 5) + 1) (y + 0)).card = 1 :=
          (hfiber₁ _ _).trans (fBetaNat_of_ne_zero _ _ (by simpa using hy))
        have heq := fiber_eq_of_step hA₁_sf h10_eq h1 h2
        simpa [Nat.cast_add, Nat.cast_one, add_zero] using heq.symm.trans ih
    simpa using hstep x.val
  obtain ⟨c1, hc1⟩ :=
    Finset.card_eq_one.mp ((hfiber₁ 0 1).trans (fBetaNat_of_ne_zero 0 1 zmod5_one_ne_zero))
  obtain ⟨cm1, hcm1⟩ :=
    Finset.card_eq_one.mp
      ((hfiber₁ 0 (-1)).trans (fBetaNat_of_ne_zero 0 (-1) zmod5_neg_one_ne_zero))
  obtain ⟨c2, hc2⟩ :=
    Finset.card_eq_one.mp ((hfiber₁ 0 2).trans (fBetaNat_of_ne_zero 0 2 zmod5_two_ne_zero))
  obtain ⟨cm2, hcm2⟩ :=
    Finset.card_eq_one.mp
      ((hfiber₁ 0 (-2)).trans (fBetaNat_of_ne_zero 0 (-2) zmod5_neg_two_ne_zero))
  have hf1 : ∀ x : ZMod 5, fiber A₁ x 1 = {c1} := fun x ↦
    (hrow_const x 1 zmod5_one_ne_zero).trans hc1
  have hfm1 : ∀ x : ZMod 5, fiber A₁ x (-1) = {cm1} := fun x ↦
    (hrow_const x (-1) zmod5_neg_one_ne_zero).trans hcm1
  have hf2 : ∀ x : ZMod 5, fiber A₁ x 2 = {c2} := fun x ↦
    (hrow_const x 2 zmod5_two_ne_zero).trans hc2
  have hfm2 : ∀ x : ZMod 5, fiber A₁ x (-2) = {cm2} := fun x ↦
    (hrow_const x (-2) zmod5_neg_two_ne_zero).trans hcm2
  have hcm1_eq : cm1 = -c1 := by
    have hdisj := disjoint_add_fiber hA₁_sf 0 1 1 (-1)
    have h01 : (0 + 1 : ZMod 5) = 1 := by ring
    have h1m1 : (1 + (-1) : ZMod 5) = 0 := by ring
    rw [h01, h1m1, hf1 0, hfm1 1, h10_eq, Finset.disjoint_left] at hdisj
    have hnot : c1 + cm1 ∉ Finset.univ.erase (0 : ZMod 5) :=
      hdisj (Finset.mem_add.mpr ⟨c1, Finset.mem_singleton_self c1,
        cm1, Finset.mem_singleton_self cm1, rfl⟩)
    exact eq_neg_of_add_eq_zero_right (eq_zero_of_add_notMem_erase_zero hnot)
  have hcm2_eq : cm2 = -c2 := by
    have hdisj := disjoint_add_fiber hA₁_sf 0 2 1 (-2)
    have h01 : (0 + 1 : ZMod 5) = 1 := by ring
    have h2m2 : (2 + (-2) : ZMod 5) = 0 := by ring
    rw [h01, h2m2, hf2 0, hfm2 1, h10_eq, Finset.disjoint_left] at hdisj
    have hnot : c2 + cm2 ∉ Finset.univ.erase (0 : ZMod 5) :=
      hdisj (Finset.mem_add.mpr ⟨c2, Finset.mem_singleton_self c2,
        cm2, Finset.mem_singleton_self cm2, rfl⟩)
    exact eq_neg_of_add_eq_zero_right (eq_zero_of_add_notMem_erase_zero hnot)
  let e₂ := zAffineEquiv 1 0 (-c1) zmod5_one_ne_zero
  let A₂ : Set (Fin 3 → ZMod 5) := e₂ '' A₁
  have hIso2 : AreIso A₁ A₂ := ⟨e₂, rfl⟩
  have hA₂_sf : A₂.IsSumFree := hIso2.isSumFree_iff.mp hA₁_sf
  have hfiber₂ : ∀ x y : ZMod 5, (fiber A₂ x y).card = fBetaNat (vec2 x y) := fun x y ↦
    (card_fiber_zAffineEquiv A₁ 1 0 (-c1) zmod5_one_ne_zero x y).trans (hfiber₁ x y)
  have h2_10 : fiber A₂ 1 0 = Finset.univ.erase 0 := by
    rw [fiber_zAffineEquiv, h10_eq]
    ext z
    simp
  have h2_1 : ∀ x : ZMod 5, fiber A₂ x 1 = {0} := by
    intro x
    rw [fiber_zAffineEquiv, hf1 x]
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl, rfl⟩; ring
    · rintro rfl; exact ⟨c1, rfl, by ring⟩
  have h2_m1 : ∀ x : ZMod 5, fiber A₂ x (-1) = {0} := by
    intro x
    rw [fiber_zAffineEquiv, hfm1 x, hcm1_eq]
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl, rfl⟩; ring
    · rintro rfl; exact ⟨-c1, rfl, by ring⟩
  let d : ZMod 5 := c2 - 2 * c1
  have h2_2 : ∀ x : ZMod 5, fiber A₂ x 2 = {d} := by
    intro x
    rw [fiber_zAffineEquiv, hf2 x]
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl, rfl⟩; simp only [d]; ring
    · rintro rfl; exact ⟨c2, rfl, by simp only [d]; ring⟩
  have h2_m2 : ∀ x : ZMod 5, fiber A₂ x (-2) = {-d} := by
    intro x
    rw [fiber_zAffineEquiv, hfm2 x, hcm2_eq]
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl, rfl⟩; simp only [d]; ring
    · rintro rfl; exact ⟨-c2, rfl, by simp only [d]; ring⟩
  have hd0 : d ≠ 0 := by
    intro hd
    have hdisj := disjoint_add_fiber hA₂_sf 0 1 0 1
    have h00 : (0 + 0 : ZMod 5) = 0 := by ring
    have h11 : (1 + 1 : ZMod 5) = 2 := by ring
    rw [h00, h11, h2_1 0, h2_2 0, hd, Finset.disjoint_left] at hdisj
    exact hdisj (Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self 0,
      0, Finset.mem_singleton_self 0, add_zero 0⟩) (Finset.mem_singleton_self 0)
  let ε : ZMod 5 := if d = 1 ∨ d = 2 then 1 else -1
  have hε0 : ε ≠ 0 := by
    dsimp only [ε]
    split_ifs
    · exact zmod5_one_ne_zero
    · exact zmod5_neg_one_ne_zero
  let e₃ := zAffineEquiv ε 0 0 hε0
  let A₃ : Set (Fin 3 → ZMod 5) := e₃ '' A₂
  have hIso3 : AreIso A₂ A₃ := ⟨e₃, rfl⟩
  have hA₃_sf : A₃.IsSumFree := hIso3.isSumFree_iff.mp hA₂_sf
  have hfiber₃ : ∀ x y : ZMod 5, (fiber A₃ x y).card = fBetaNat (vec2 x y) := fun x y ↦
    (card_fiber_zAffineEquiv A₂ ε 0 0 hε0 x y).trans (hfiber₂ x y)
  have h3_10 : fiber A₃ 1 0 = Finset.univ.erase 0 := by
    refine eq_erase_zero_of_card_four ((hfiber₃ 1 0).trans fBetaNat_one_zero) ?_
    rw [fiber_zAffineEquiv, h2_10, Finset.mem_image]
    rintro ⟨z, hz, hz0⟩
    rw [Finset.mem_erase] at hz
    have hmul : ε * z = 0 := by linear_combination hz0
    rcases mul_eq_zero.mp hmul with hεz | hzz
    · exact hε0 hεz
    · exact hz.1 hzz
  have h3_1 : ∀ x : ZMod 5, fiber A₃ x 1 = {0} := by
    intro x
    rw [fiber_zAffineEquiv, h2_1 x]
    ext z
    simp
  have h3_m1 : ∀ x : ZMod 5, fiber A₃ x (-1) = {0} := by
    intro x
    rw [fiber_zAffineEquiv, h2_m1 x]
    ext z
    simp
  let k : ZMod 5 := ε * d
  have hk_cases : k = 1 ∨ k = 2 := zmod5_mul_eps d hd0
  have h3_2 : ∀ x : ZMod 5, fiber A₃ x 2 = {k} := by
    intro x
    rw [fiber_zAffineEquiv, h2_2 x]
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl, rfl⟩; simp only [k]; ring
    · rintro rfl; exact ⟨d, rfl, by simp only [k]; ring⟩
  have h3_m2 : ∀ x : ZMod 5, fiber A₃ x (-2) = {-k} := by
    intro x
    rw [fiber_zAffineEquiv, h2_m2 x]
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl, rfl⟩; simp only [k]; ring
    · rintro rfl; exact ⟨-d, rfl, by simp only [k]; ring⟩
  have h3_m10 : fiber A₃ (-1) 0 = Finset.univ.erase 0 := by
    refine eq_erase_zero_of_card_four ((hfiber₃ (-1) 0).trans fBetaNat_neg_one_zero) ?_
    intro h0mem
    have hdisj := disjoint_add_fiber hA₃_sf (-1) 0 1 1
    have hm11 : (-1 + 1 : ZMod 5) = 0 := by ring
    have h01 : (0 + 1 : ZMod 5) = 1 := by ring
    rw [hm11, h01, h3_1 1, h3_1 0, Finset.disjoint_left] at hdisj
    exact hdisj (Finset.mem_add.mpr ⟨0, h0mem, 0, Finset.mem_singleton_self 0, add_zero 0⟩)
      (Finset.mem_singleton_self 0)
  have hA₃_fiber : ∀ x y : ZMod 5, fiber A₃ x y = betaTargetFiber k x y := by
    intro x y
    rcases zmod5_cases y with rfl | rfl | rfl | rfl | rfl
    · by_cases hx1 : x = 1
      · rw [hx1, h3_10, betaTargetFiber_y0_1 k]
      · by_cases hxm1 : x = -1
        · rw [hxm1, h3_m10, betaTargetFiber_y0_m1 k]
        · have hempty : fiber A₃ x 0 = ∅ := by
            refine fiber_eq_empty_of_card_zero ?_
            rw [hfiber₃ x 0, (fBetaNat_zero_iff x 0).mpr ⟨rfl, hx1, hxm1⟩]
          rw [hempty, betaTargetFiber_y0_zero k x hx1 hxm1]
    · rw [h3_1 x, betaTargetFiber_y1 k x]
    · rw [h3_2 x, betaTargetFiber_y2 k x]
    · rw [zmod5_three_eq_neg_two, h3_m2 x, betaTargetFiber_ym2 k x]
    · rw [zmod5_four_eq_neg_one, h3_m1 x, betaTargetFiber_ym1 k x]
  have hIso3_lambda : AreIso A₃ lambdaSet := by
    rcases hk_cases with hk1 | hk2
    · refine ⟨betaEquiv1, ?_⟩
      ext w
      rw [Set.mem_image]
      have hiff : ∀ v : Fin 3 → ZMod 5, v ∈ A₃ ↔ betaEquiv1 v ∈ lambdaSet := by
        intro v
        have hvvec : vec3 (v 0) (v 1) (v 2) = v := by ext i; fin_cases i <;> rfl
        have h1 : v ∈ A₃ ↔ inBetaCanon 1 (v 0) (v 1) (v 2) = true := by
          conv_lhs => rw [← hvvec]
          rw [← mem_fiber, hA₃_fiber, hk1, mem_betaTargetFiber_one_iff]
        have h2 : betaEquiv1 v ∈ lambdaSet ↔
            inLambda (v 2) (v 1 - 2 * v 2) (2 * v 0 + 2 * v 2) = true :=
          mem_lambdaSet_iff (v 2) (v 1 - 2 * v 2) (2 * v 0 + 2 * v 2)
        rw [h1, h2, betaEquiv1_bool]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (hiff v).mp hv
      · intro hw
        refine ⟨betaEquiv1.symm w, (hiff (betaEquiv1.symm w)).mpr ?_,
          betaEquiv1.apply_symm_apply w⟩
        simpa using hw
    · refine ⟨betaEquiv2, ?_⟩
      ext w
      rw [Set.mem_image]
      have hiff : ∀ v : Fin 3 → ZMod 5, v ∈ A₃ ↔ betaEquiv2 v ∈ lambdaSet := by
        intro v
        have hvvec : vec3 (v 0) (v 1) (v 2) = v := by ext i; fin_cases i <;> rfl
        have h1 : v ∈ A₃ ↔ inBetaCanon 2 (v 0) (v 1) (v 2) = true := by
          conv_lhs => rw [← hvvec]
          rw [← mem_fiber, hA₃_fiber, hk2, mem_betaTargetFiber_two_iff]
        have h2 : betaEquiv2 v ∈ lambdaSet ↔
            inLambda (v 1 - v 2) (2 * v 2) (2 * v 0 + 3 * v 2) = true :=
          mem_lambdaSet_iff (v 1 - v 2) (2 * v 2) (2 * v 0 + 3 * v 2)
        rw [h1, h2, betaEquiv2_bool]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (hiff v).mp hv
      · intro hw
        refine ⟨betaEquiv2.symm w, (hiff (betaEquiv2.symm w)).mpr ?_,
          betaEquiv2.apply_symm_apply w⟩
        simpa using hw
  exact hIso1.trans (hIso2.trans (hIso3.trans hIso3_lambda))

private lemma fGammaNat_one_zero : fGammaNat (vec2 1 0) = 4 := by decide

private lemma fGammaNat_zero_one : fGammaNat (vec2 0 1) = 4 := by decide

private lemma fGammaNat_tail_one :
    fGammaNat (vec2 1 2) = 1 ∧
    fGammaNat (vec2 2 2) = 1 ∧
    fGammaNat (vec2 (-2) 2) = 1 ∧
    fGammaNat (vec2 (-1) 2) = 1 ∧
    fGammaNat (vec2 2 1) = 1 ∧
    fGammaNat (vec2 2 (-2)) = 1 ∧
    fGammaNat (vec2 (-2) (-2)) = 1 ∧
    fGammaNat (vec2 (-1) (-2)) = 1 := by
  decide

private lemma eq_zero_of_add_self_eq_zero : ∀ a : ZMod 5, a + a = 0 → a = 0 := by
  decide

private lemma lem_3dim_gamma {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree)
    (hfiber : ∀ x y : ZMod 5, (fiber A x y).card = fGammaNat (vec2 x y)) :
    False := by
  have hone : (1 : ZMod 5) ≠ 0 := by decide
  obtain ⟨c₁, hc₁⟩ := exists_notMem_of_card_four ((hfiber 1 0).trans fGammaNat_one_zero)
  obtain ⟨c₂, hc₂⟩ := exists_notMem_of_card_four ((hfiber 0 1).trans fGammaNat_zero_one)
  let e := zAffineEquiv 1 (-c₁) (-c₂) hone
  let A₁ : Set (Fin 3 → ZMod 5) := e '' A
  have hA₁_sf : A₁.IsSumFree := (AreIso.isSumFree_iff ⟨e, rfl⟩).mp hA
  have hfiber₁ : ∀ x y : ZMod 5, (fiber A₁ x y).card = fGammaNat (vec2 x y) := fun x y ↦
    (card_fiber_zAffineEquiv A 1 (-c₁) (-c₂) hone x y).trans (hfiber x y)
  have h10_0 : (0 : ZMod 5) ∉ fiber A₁ 1 0 := by
    rw [fiber_zAffineEquiv, Finset.mem_image]
    rintro ⟨z, hz, hz0⟩
    have hzc : z = c₁ := by linear_combination hz0
    exact hc₁ (hzc ▸ hz)
  have h01_0 : (0 : ZMod 5) ∉ fiber A₁ 0 1 := by
    rw [fiber_zAffineEquiv, Finset.mem_image]
    rintro ⟨z, hz, hz0⟩
    have hzc : z = c₂ := by linear_combination hz0
    exact hc₂ (hzc ▸ hz)
  have h10 : fiber A₁ 1 0 = Finset.univ.erase 0 :=
    eq_erase_zero_of_card_four ((hfiber₁ 1 0).trans fGammaNat_one_zero) h10_0
  have h01 : fiber A₁ 0 1 = Finset.univ.erase 0 :=
    eq_erase_zero_of_card_four ((hfiber₁ 0 1).trans fGammaNat_zero_one) h01_0
  obtain ⟨t12, t22, tm22, tm12, t21, t2m2, tm2m2, tm1m2⟩ := fGammaNat_tail_one
  have c12 : (fiber A₁ 1 2).card = 1 := (hfiber₁ 1 2).trans t12
  have c22 : (fiber A₁ 2 2).card = 1 := (hfiber₁ 2 2).trans t22
  have cm22 : (fiber A₁ (-2) 2).card = 1 := (hfiber₁ (-2) 2).trans tm22
  have cm12 : (fiber A₁ (-1) 2).card = 1 := (hfiber₁ (-1) 2).trans tm12
  have c21 : (fiber A₁ 2 1).card = 1 := (hfiber₁ 2 1).trans t21
  have c2m2 : (fiber A₁ 2 (-2)).card = 1 := (hfiber₁ 2 (-2)).trans t2m2
  have cm2m2 : (fiber A₁ (-2) (-2)).card = 1 := (hfiber₁ (-2) (-2)).trans tm2m2
  have cm1m2 : (fiber A₁ (-1) (-2)).card = 1 := (hfiber₁ (-1) (-2)).trans tm1m2
  obtain ⟨a, ha12⟩ := Finset.card_eq_one.mp c12
  have ha22 : fiber A₁ 2 2 = {a} :=
    (fiber_eq_of_step_eq hA₁_sf h10 (by ring) (by ring) c12 c22).symm.trans ha12
  have ham22 : fiber A₁ (-2) 2 = {a} := by
    have h21' : (2 + 1 : ZMod 5) = -2 := by decide
    exact (fiber_eq_of_step_eq hA₁_sf h10 h21' (by ring) c22 cm22).symm.trans ha22
  have ham12 : fiber A₁ (-1) 2 = {a} :=
    (fiber_eq_of_step_eq hA₁_sf h10 (by ring) (by ring) cm22 cm12).symm.trans ham22
  have ha21 : fiber A₁ 2 1 = {a} :=
    (fiber_eq_of_step_eq hA₁_sf h01 (by ring) (by ring) c21 c22).trans ha22
  have ha2m2 : fiber A₁ 2 (-2) = {a} := by
    have h21' : (2 + 1 : ZMod 5) = -2 := by decide
    exact (fiber_eq_of_step_eq hA₁_sf h01 (by ring) h21' c22 c2m2).symm.trans ha22
  have ham2m2 : fiber A₁ (-2) (-2) = {a} := by
    have h21' : (2 + 1 : ZMod 5) = -2 := by decide
    exact (fiber_eq_of_step_eq hA₁_sf h10 h21' (by ring) c2m2 cm2m2).symm.trans ha2m2
  have ham1m2 : fiber A₁ (-1) (-2) = {a} :=
    (fiber_eq_of_step_eq hA₁_sf h10 (by ring) (by ring) cm2m2 cm1m2).symm.trans ham2m2
  have ha_zero : a = 0 := by
    have hdisj := disjoint_add_fiber hA₁_sf (-1) (-2) 2 2
    have hx : (-1 + 2 : ZMod 5) = 1 := by ring
    have hy : (-2 + 2 : ZMod 5) = 0 := by ring
    rw [hx, hy, ham1m2, ha22, h10, Finset.disjoint_left] at hdisj
    have hnot : a + a ∉ Finset.univ.erase (0 : ZMod 5) :=
      hdisj (Finset.mem_add.mpr ⟨a, Finset.mem_singleton_self a,
        a, Finset.mem_singleton_self a, rfl⟩)
    exact eq_zero_of_add_self_eq_zero a (eq_zero_of_add_notMem_erase_zero hnot)
  have hcontra := disjoint_add_fiber hA₁_sf 2 1 1 2
  have hx : (2 + 1 : ZMod 5) = -2 := by decide
  have hy : (1 + 2 : ZMod 5) = -2 := by decide
  rw [hx, hy, ha21, ha12, ham2m2, ha_zero, Finset.disjoint_left] at hcontra
  exact hcontra (Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self 0,
    0, Finset.mem_singleton_self 0, add_zero 0⟩) (Finset.mem_singleton_self 0)

end CaseAnalysis

/-! ### 4. Main Three-Dimensional Fiber Classification Theorems -/

section MainTheorems

/-- Three-dimensional fiber classification (natural-number form): if `A ⊆ Fin 3 → ZMod 5` is
sum-free and for some `τ : FishyType` every vertical fiber `{z | vec3 x y z ∈ A}` has cardinality
`fTauNat τ (vec2 x y)`, then `A` is linearly isomorphic to `lambdaSet`. -/
theorem lem_3dim_nat {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree) (τ : FishyType)
    (hfiber : ∀ x y : ZMod 5, {z : ZMod 5 | vec3 x y z ∈ A}.ncard = fTauNat τ (vec2 x y)) :
    AreIso A lambdaSet := by
  have hfiber' : ∀ x y : ZMod 5, (fiber A x y).card = fTauNat τ (vec2 x y) := fun x y ↦
    (card_fiber x y).trans (hfiber x y)
  cases τ
  · exact lem_3dim_alpha hA hfiber'
  · exact lem_3dim_beta hA hfiber'
  · exact False.elim (lem_3dim_gamma hA hfiber')

/-- Three-dimensional fiber classification: if `A ⊆ Fin 3 → ZMod 5` is sum-free and for some
`τ : FishyType` every vertical fiber `{z | vec3 x y z ∈ A}` satisfies
`({z : ZMod 5 | vec3 x y z ∈ A}.ncard : ℝ) = fTau τ (vec2 x y)`, then `A` is linearly isomorphic to
`lambdaSet`. -/
theorem lem_3dim {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree) (τ : FishyType)
    (hfiber : ∀ x y : ZMod 5,
      ({z : ZMod 5 | vec3 x y z ∈ A}.ncard : ℝ) = fTau τ (vec2 x y)) :
    AreIso A lambdaSet := by
  refine lem_3dim_nat hA τ fun x y ↦ Nat.cast_injective (R := ℝ) ?_
  rw [hfiber x y, coe_fTauNat]

private def liftEquiv2 (φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) where
  toFun v := vec3 (φ (vec2 (v 0) (v 1)) 0) (φ (vec2 (v 0) (v 1)) 1) (v 2)
  invFun w := vec3 (φ.symm (vec2 (w 0) (w 1)) 0) (φ.symm (vec2 (w 0) (w 1)) 1) (w 2)
  map_add' u v := by
    have hvec : vec2 (u 0 + v 0) (u 1 + v 1) = vec2 (u 0) (u 1) + vec2 (v 0) (v 1) := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i
    · simp [hvec]
    · simp [hvec]
    · rfl
  map_smul' r v := by
    have hvec : vec2 (r * v 0) (r * v 1) = r • vec2 (v 0) (v 1) := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i
    · simp [hvec]
    · simp [hvec]
    · rfl
  left_inv v := by
    have h1 : vec2 (φ (vec2 (v 0) (v 1)) 0) (φ (vec2 (v 0) (v 1)) 1) =
        φ (vec2 (v 0) (v 1)) := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i
    · simp [h1]
    · simp [h1]
    · rfl
  right_inv w := by
    have h1 : vec2 (φ.symm (vec2 (w 0) (w 1)) 0) (φ.symm (vec2 (w 0) (w 1)) 1) =
        φ.symm (vec2 (w 0) (w 1)) := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i
    · simp [h1]
    · simp [h1]
    · rfl

/-- Three-dimensional fiber classification up to planar linear equivalence (natural-number form):
if `A ⊆ Fin 3 → ZMod 5` is sum-free, `φ` is a linear automorphism of `Fin 2 → ZMod 5`, and
`{z : ZMod 5 | vec3 (P 0) (P 1) z ∈ A}.ncard = fTauNat τ (φ P)` for all `P`, then `A` is linearly
isomorphic to `lambdaSet`. -/
theorem lem_3dim_comp_equiv_nat {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree) (τ : FishyType)
    (φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5))
    (hfiber : ∀ P : Fin 2 → ZMod 5,
      {z : ZMod 5 | vec3 (P 0) (P 1) z ∈ A}.ncard = fTauNat τ (φ P)) :
    AreIso A lambdaSet := by
  let e := liftEquiv2 φ
  let B : Set (Fin 3 → ZMod 5) := e '' A
  have hIso : AreIso A B := ⟨e, rfl⟩
  have hB_sf : B.IsSumFree := hIso.isSumFree_iff.mp hA
  have hB_fiber : ∀ x y : ZMod 5,
      {z : ZMod 5 | vec3 x y z ∈ B}.ncard = fTauNat τ (vec2 x y) := by
    intro x y
    let P : Fin 2 → ZMod 5 := φ.symm (vec2 x y)
    have hset : {z : ZMod 5 | vec3 x y z ∈ B} = {z : ZMod 5 | vec3 (P 0) (P 1) z ∈ A} := by
      ext z
      simp only [B, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨v, hvA, hv⟩
        have hv' : v = e.symm (vec3 x y z) := e.eq_symm_apply.mpr hv
        have hsymm : e.symm (vec3 x y z) = vec3 (P 0) (P 1) z := by
          ext i
          fin_cases i <;> rfl
        rwa [hv', hsymm] at hvA
      · intro hA_mem
        refine ⟨vec3 (P 0) (P 1) z, hA_mem, ?_⟩
        have hPvec : vec2 (P 0) (P 1) = P := by
          ext i
          fin_cases i <;> rfl
        ext i
        fin_cases i
        · simp [e, liftEquiv2, hPvec, P]
        · simp [e, liftEquiv2, hPvec, P]
        · rfl
    rw [hset, hfiber P]
    simp [P]
  exact hIso.trans (lem_3dim_nat hB_sf τ hB_fiber)

/-- Three-dimensional fiber classification up to planar linear equivalence: if
`A ⊆ Fin 3 → ZMod 5` is sum-free, `φ` is a linear automorphism of `Fin 2 → ZMod 5`, and
`({z : ZMod 5 | vec3 (P 0) (P 1) z ∈ A}.ncard : ℝ) = fTau τ (φ P)` for all `P`, then `A` is
linearly isomorphic to `lambdaSet`. -/
theorem lem_3dim_comp_equiv {A : Set (Fin 3 → ZMod 5)} (hA : A.IsSumFree) (τ : FishyType)
    (φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5))
    (hfiber : ∀ P : Fin 2 → ZMod 5,
      ({z : ZMod 5 | vec3 (P 0) (P 1) z ∈ A}.ncard : ℝ) = fTau τ (φ P)) :
    AreIso A lambdaSet := by
  refine lem_3dim_comp_equiv_nat hA τ φ fun P ↦ Nat.cast_injective (R := ℝ) ?_
  rw [hfiber P, coe_fTauNat]

end MainTheorems

end Papers.arxiv_2604_02894
