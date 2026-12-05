module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Lambropoulou, Lucrezia Beatrice
   Lorenzi, "On pure braids and bonded braids", arXiv:2609.35340 (v1),
   https://arxiv.org/abs/2609.35340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2609_35340.OverpassPresentation

import Mathlib.Tactic.Group

/-!
# Section 3.3 (Part 2) and Remark 3.5: Presentation Equivalences and Alternating Bond Slides

Completes Section 3.3 and Remark 3.5 of Sofia Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure
braids and bonded braids* (`arXiv:2609.35340v1`), under standard Lean axioms:
1. Matrix representation `tightMatrixRep` of `TightBondedBraidMonoid n` over `ℕ` separating bonds.
2. Disjoint/nested commutation of `tightBondImg` and the isomorphism cycle
   `BondedBraidMonoid n ≃* OverpassBondedBraidMonoid n ≃* TightBondedBraidMonoid n` together with
   `SingularBraidMonoid n ≃* BondedBraidMonoid n`, braid-embedding injectivity, and bond
   non-triviality.
3. Direct proofs of the alternating bond-slide commutation identities in `BondedBraidMonoid n`.
4. Counterexample at `n = 4` to the literal `|i - j| > 2` crossing bound in `\label{oBB}`.

## Main declarations

- `permNatMatrix`, `permNatMatrixHom`, `bondNatMatrix`, `permNatMatrix_conj_bondNatMatrix`,
  `tightMatrixRep`, `tightMatrixRep_ofBraidToTight`, `tightMatrixRep_tightBondImg`.
- `tightBondImg_comm_disjoint`, `tightBondImg_comm_nested`, `bondedToTight`, `tightToOverpass`,
  `overpassToBonded`, `overpassToTightEquiv`, `bondedToOverpassEquiv`, `bondedToTightEquiv`,
  `singularToBondedEquiv`, `ofBraidToOverpass_injective`, `ofBraidToBonded_injective`,
  `bondedGen_ne_one`.
- `bondedGen_comm_slide_under`, `overpassBond_comm_singleUnderpass`, `bondedGen_comm_slide_over`.
- `OverpassLiteralRel`, `OverpassLiteralMonoid`, `overpassLiteralToPerm4`,
  `overpassLiteralSigma_zero_mul_two_ne`, `not_exists_bonded_to_overpassLiteral_four`.

## Source correspondence (`newmain.tex`)

- `\label{bondslide}`, `\label{bondslidegeneral2}`:
  `overpassBond_comm_singleUnderpass`, `bondedGen_comm_slide_under`, `bondedGen_comm_slide_over`.
- `\label{oBB}`, `\label{singisotight}`: `tightBondImg_comm_disjoint`, `tightBondImg_comm_nested`,
  `bondedToOverpassEquiv`, `overpassToTightEquiv`, `bondedToTightEquiv`, `singularToBondedEquiv`.

## Formalization Notes

In `\label{oBB}` (`arXiv:2609.35340v1`, Section 3.3, line 744), Relation 1 prints `|i - j| > 2`
instead of `|i - j| > 1` for far-crossing commutation; `overpassLiteralSigma_zero_mul_two_ne` and
`not_exists_bonded_to_overpassLiteral_four` give a concrete `n = 4` counterexample.
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-! ### 1. Matrix Representation of `TightBondedBraidMonoid n` -/

section TightMatrixRep

/-- Permutation matrix over `ℕ` associated to `π : Equiv.Perm (Fin n)`. -/
def permNatMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun x y ↦ if x = π y then 1 else 0

/-- Entrywise formula for `permNatMatrix π`. -/
@[simp]
theorem permNatMatrix_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    permNatMatrix π x y = if x = π y then 1 else 0 := (rfl)

/-- The identity permutation maps to the identity matrix. -/
@[simp]
theorem permNatMatrix_one (n : ℕ) : permNatMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y; rw [permNatMatrix_apply, Matrix.one_apply, Equiv.Perm.one_apply]

/-- `permNatMatrix` preserves permutation multiplication. -/
theorem permNatMatrix_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    permNatMatrix (π₁ * π₂) = permNatMatrix π₁ * permNatMatrix π₂ := by
  ext x y
  rw [Matrix.mul_apply, permNatMatrix_apply, Equiv.Perm.mul_apply]
  have hterm : ∀ z : Fin n, permNatMatrix π₁ x z * permNatMatrix π₂ z y =
      if z = π₂ y then (if x = π₁ (π₂ y) then 1 else 0) else 0 := fun z ↦ by
    rw [permNatMatrix_apply, permNatMatrix_apply]
    by_cases hz : z = π₂ y; · subst hz; simp
    · simp [hz]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Monoid homomorphism `Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) ℕ` via `permNatMatrix`. -/
def permNatMatrixHom (n : ℕ) : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) ℕ where
  toFun := permNatMatrix
  map_one' := permNatMatrix_one n
  map_mul' := permNatMatrix_mul

/-- Evaluation of `permNatMatrixHom n` on `π`. -/
@[simp]
theorem permNatMatrixHom_apply {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permNatMatrixHom n π = permNatMatrix π := (rfl)

/-- Symmetric `0`-`1` matrix over `ℕ` representing a bond between strands `u` and `v`. -/
def bondNatMatrix {n : ℕ} (u v : Fin n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun x y ↦ if x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0

/-- Entrywise formula for `bondNatMatrix u v`. -/
@[simp]
theorem bondNatMatrix_apply {n : ℕ} (u v x y : Fin n) :
    bondNatMatrix u v x y = if x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0 := (rfl)

/-- Symmetry of `bondNatMatrix u v` in `u` and `v`. -/
theorem bondNatMatrix_symm {n : ℕ} (u v : Fin n) : bondNatMatrix u v = bondNatMatrix v u := by
  ext x y; rw [bondNatMatrix_apply, bondNatMatrix_apply]; split_ifs <;> tauto

private lemma permNatMatrix_conj_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℕ) (x y : Fin n) :
    (permNatMatrix π * M * permNatMatrix π⁻¹) x y = M (π⁻¹ x) (π⁻¹ y) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ z : Fin n, (permNatMatrix π * M) x z * permNatMatrix π⁻¹ z y =
      if z = π⁻¹ y then (permNatMatrix π * M) x (π⁻¹ y) else 0 := fun z ↦ by
    rw [permNatMatrix_apply]
    by_cases hz : z = π⁻¹ y
    · subst hz; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hz, ite_eq_right hz, mul_zero]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]
  have h2 : ∀ w : Fin n, permNatMatrix π x w * M w (π⁻¹ y) =
      if w = π⁻¹ x then M (π⁻¹ x) (π⁻¹ y) else 0 := fun w ↦ by
    rw [permNatMatrix_apply]
    have hiff : x = π w ↔ w = π⁻¹ x := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
    by_cases hw : w = π⁻¹ x
    · subst hw; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl, one_mul]
    · rw [ite_eq_right (mt hiff.mp hw), ite_eq_right hw, zero_mul]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Conjugating `bondNatMatrix u v` by `permNatMatrix π` permutes the endpoints to `(π u, π v)`. -/
theorem permNatMatrix_conj_bondNatMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    permNatMatrix π * bondNatMatrix u v * permNatMatrix π⁻¹ = bondNatMatrix (π u) (π v) := by
  ext x y
  rw [permNatMatrix_conj_apply, bondNatMatrix_apply, bondNatMatrix_apply]
  have heq : π⁻¹ x = π⁻¹ y ↔ x = y := by simp
  have hu : ∀ a b : Fin n, π⁻¹ a = b ↔ a = π b := fun a b ↦
    ⟨fun h ↦ by simpa using congrArg π h, fun h ↦ by simp [h]⟩
  split_ifs <;> simp_all

private lemma permNatMatrix_mul_bondNatMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    permNatMatrix π * bondNatMatrix u v = bondNatMatrix (π u) (π v) * permNatMatrix π := by
  rw [← permNatMatrix_conj_bondNatMatrix, mul_assoc _ _ (permNatMatrix π),
    ← permNatMatrix_mul, inv_mul_cancel, permNatMatrix_one, mul_one]

private lemma bondNatMatrix_mul_eq_zero_of_ne {n : ℕ} {a₁ b₁ a₂ b₂ x y z : Fin n}
    (h1 : a₁ ≠ a₂) (h2 : a₁ ≠ b₂) (h3 : b₁ ≠ a₂) (h4 : b₁ ≠ b₂) (hx : z ≠ x) (hy : z ≠ y) :
    bondNatMatrix a₁ b₁ x z * bondNatMatrix a₂ b₂ z y = 0 := by
  rw [bondNatMatrix_apply, bondNatMatrix_apply]
  by_cases hp1 : x = z ∨ (x = a₁ ∧ z = b₁) ∨ (x = b₁ ∧ z = a₁)
  · have hp2 : ¬ (z = y ∨ (z = a₂ ∧ y = b₂) ∨ (z = b₂ ∧ y = a₂)) := by
      rcases hp1 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact fun _ ↦ hx rfl
      · rintro (rfl | ⟨hza, _⟩ | ⟨hzb, _⟩); exacts [hy rfl, h3 hza, h4 hzb]
      · rintro (rfl | ⟨hza, _⟩ | ⟨hzb, _⟩); exacts [hy rfl, h1 hza, h2 hzb]
    rw [ite_eq_left hp1, ite_eq_right hp2, mul_zero]
  · rw [ite_eq_right hp1, zero_mul]

private lemma bondNatMatrix_comm_of_disjoint {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (hd : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂) :
    bondNatMatrix u₁ v₁ * bondNatMatrix u₂ v₂ = bondNatMatrix u₂ v₂ * bondNatMatrix u₁ v₁ := by
  have hdiag : ∀ {a₁ b₁ a₂ b₂ : Fin n},
      a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ → ∀ x : Fin n,
      (bondNatMatrix a₁ b₁ * bondNatMatrix a₂ b₂) x x = 1 := by
    intro a₁ b₁ a₂ b₂ ⟨h1, h2, h3, h4⟩ x
    rw [Matrix.mul_apply]
    have hterm : ∀ z : Fin n,
        bondNatMatrix a₁ b₁ x z * bondNatMatrix a₂ b₂ z x = if z = x then 1 else 0 := fun z ↦ by
      by_cases hzx : z = x
      · subst hzx; rw [ite_eq_left rfl, bondNatMatrix_apply, bondNatMatrix_apply]; simp
      · rw [ite_eq_right hzx]; exact bondNatMatrix_mul_eq_zero_of_ne h1 h2 h3 h4 hzx hzx
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hoff : ∀ {a₁ b₁ a₂ b₂ : Fin n},
      a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ → ∀ {x y : Fin n}, x ≠ y →
      (bondNatMatrix a₁ b₁ * bondNatMatrix a₂ b₂) x y =
        bondNatMatrix a₂ b₂ x y + bondNatMatrix a₁ b₁ x y := by
    intro a₁ b₁ a₂ b₂ ⟨h1, h2, h3, h4⟩ x y hxy
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Fin n))),
      Finset.sum_pair hxy]
    · have hx1 : bondNatMatrix a₁ b₁ x x = 1 := by rw [bondNatMatrix_apply]; simp
      have hy2 : bondNatMatrix a₂ b₂ y y = 1 := by rw [bondNatMatrix_apply]; simp
      rw [hx1, hy2, one_mul, mul_one]
    · intro z _ hz; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact bondNatMatrix_mul_eq_zero_of_ne h1 h2 h3 h4 hz.1 hz.2
  have hd' : u₂ ≠ u₁ ∧ u₂ ≠ v₁ ∧ v₂ ≠ u₁ ∧ v₂ ≠ v₁ :=
    ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy; rw [hdiag hd x, hdiag hd' x]
  · rw [hoff hd hxy, hoff hd' hxy, Nat.add_comm]

private lemma transposition_eq_swap_fin {n : ℕ} (k : Fin (n - 1)) :
    transposition k = Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)

private lemma fin_ne_of_val_ne {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun he ↦ h (congrArg Fin.val he)

/-- Concrete matrix representation `TightBondedBraidMonoid n →* Matrix (Fin n) (Fin n) ℕ` sending
`tightSigma k` and `tightSigmaInv k` to adjacent-transposition matrices and `tightBond k` to
`bondNatMatrix k (k + 1)`. -/
def tightMatrixRep (n : ℕ) : TightBondedBraidMonoid n →* Matrix (Fin n) (Fin n) ℕ :=
  let s : Fin (n - 1) → Matrix (Fin n) (Fin n) ℕ :=
    fun k ↦ permNatMatrix (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)
  let b : Fin (n - 1) → Matrix (Fin n) (Fin n) ℕ :=
    fun k ↦ bondNatMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
  have hs_eq : ∀ k : Fin (n - 1), s k = permNatMatrix (transposition k) := fun k ↦
    congrArg permNatMatrix (transposition_eq_swap_fin k).symm
  have hmul : ∀ k : Fin (n - 1), s k * s k = 1 := fun k ↦ by
    rw [hs_eq, ← permNatMatrix_mul, transposition_mul_self, permNatMatrix_one]
  have hcomm_far : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → b i * s j = s j * b i := fun {i j} h ↦ by
    symm; dsimp only [s, b]
    rw [permNatMatrix_mul_bondNatMatrix,
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
        (fin_ne_of_val_ne (by dsimp; omega)),
      Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
        (fin_ne_of_val_ne (by dsimp; omega))]
  have hself : ∀ i : Fin (n - 1), b i * s i = s i * b i := fun i ↦ by
    symm; dsimp only [s, b]
    rw [permNatMatrix_mul_bondNatMatrix, Equiv.swap_apply_left, Equiv.swap_apply_right,
      bondNatMatrix_symm]
  tightBondedLift s s b hmul hmul
    (fun h ↦ by simp only [hs_eq, ← permNatMatrix_mul, transposition_mul_transposition_comm h])
    (fun i hi ↦ by
      simp only [hs_eq, ← permNatMatrix_mul]
      exact congrArg permNatMatrix
        (transposition_braid (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) (Or.inl rfl)))
    (fun {i j} h ↦ bondNatMatrix_comm_of_disjoint
      ⟨fin_ne_of_val_ne (by dsimp; omega), fin_ne_of_val_ne (by dsimp; omega),
       fin_ne_of_val_ne (by dsimp; omega), fin_ne_of_val_ne (by dsimp; omega)⟩)
    hcomm_far hcomm_far hself hself
    (fun i hi ↦ by
      symm; dsimp only [s, b]
      let τ0 : Equiv.Perm (Fin n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
      let τ1 : Equiv.Perm (Fin n) := Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩
      change permNatMatrix τ1 * permNatMatrix τ0 *
          bondNatMatrix ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ =
        bondNatMatrix ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * permNatMatrix τ1 * permNatMatrix τ0
      rw [← permNatMatrix_mul, permNatMatrix_mul_bondNatMatrix, permNatMatrix_mul, ← mul_assoc,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        show τ0 ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ from Equiv.swap_apply_right _ _,
        show τ1 ⟨i, by omega⟩ = ⟨i, by omega⟩ from Equiv.swap_apply_of_ne_of_ne
          (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)),
        show τ0 ⟨i + 2, by omega⟩ = ⟨i + 2, by omega⟩ from Equiv.swap_apply_of_ne_of_ne
          (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)),
        show τ1 ⟨i + 2, by omega⟩ = ⟨i + 1, by omega⟩ from Equiv.swap_apply_right _ _])
    (fun i hi ↦ by
      dsimp only [s, b]
      let τ0 : Equiv.Perm (Fin n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩
      let τ1 : Equiv.Perm (Fin n) := Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩
      change permNatMatrix τ0 * permNatMatrix τ1 *
          bondNatMatrix ⟨i, by omega⟩ ⟨i + 1, by omega⟩ =
        bondNatMatrix ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ * permNatMatrix τ0 * permNatMatrix τ1
      rw [← permNatMatrix_mul, permNatMatrix_mul_bondNatMatrix, permNatMatrix_mul, ← mul_assoc,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        show τ1 ⟨i, by omega⟩ = ⟨i, by omega⟩ from Equiv.swap_apply_of_ne_of_ne
          (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)),
        show τ0 ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ from Equiv.swap_apply_left _ _,
        show τ1 ⟨i + 1, by omega⟩ = ⟨i + 2, by omega⟩ from Equiv.swap_apply_left _ _,
        show τ0 ⟨i + 2, by omega⟩ = ⟨i + 2, by omega⟩ from Equiv.swap_apply_of_ne_of_ne
          (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega))])

/-- Image of `tightSigma k` under `tightMatrixRep n`. -/
@[simp]
theorem tightMatrixRep_tightSigma {n : ℕ} (k : Fin (n - 1)) :
    tightMatrixRep n (tightSigma k) =
      permNatMatrix (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) := by
  rw [tightMatrixRep, tightBondedLift_tightSigma]

/-- Image of `tightSigmaInv k` under `tightMatrixRep n`. -/
@[simp]
theorem tightMatrixRep_tightSigmaInv {n : ℕ} (k : Fin (n - 1)) :
    tightMatrixRep n (tightSigmaInv k) =
      permNatMatrix (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) := by
  rw [tightMatrixRep, tightBondedLift_tightSigmaInv]

/-- Image of `tightBond k` under `tightMatrixRep n`. -/
@[simp]
theorem tightMatrixRep_tightBond {n : ℕ} (k : Fin (n - 1)) :
    tightMatrixRep n (tightBond k) = bondNatMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [tightMatrixRep, tightBondedLift_tightBond]

/-- On the image of `BraidGroup n`, `tightMatrixRep n` agrees with `permNatMatrix ∘ permHom n`. -/
@[simp]
theorem tightMatrixRep_ofBraidToTight {n : ℕ} (g : BraidGroup n) :
    tightMatrixRep n (ofBraidToTight n g) = permNatMatrix (permHom n g) := by
  change (tightMatrixRep n).comp (ofBraidToTight n) g = (permNatMatrixHom n).comp (permHom n) g
  exact DFunLike.congr_fun (braidMonoidHom_ext fun k ↦ by simp [transposition_eq_swap_fin]) g

/-- Every pure braid maps to the identity matrix under `tightMatrixRep n ∘ ofBraidToTight n`. -/
theorem tightMatrixRep_ofBraidToTight_of_mem_pure {n : ℕ} {g : BraidGroup n}
    (hg : g ∈ pureSubgroup n) :
    tightMatrixRep n (ofBraidToTight n g) = 1 := by
  rw [tightMatrixRep_ofBraidToTight, mem_pureSubgroup.mp hg, permNatMatrix_one]

/-- `tightMatrixRep n` sends `tightBondImg b` to `bondNatMatrix b.i b.j`. -/
@[simp]
theorem tightMatrixRep_tightBondImg {n : ℕ} (b : BondIndex n) :
    tightMatrixRep n (tightBondImg b) = bondNatMatrix b.i b.j := by
  induction hd : b.j.1 - 1 - b.i.1 generalizing b with
  | zero =>
    rw [tightBondImg_eq_bond b hd, tightMatrixRep_tightBond]
    have hij := b.hij
    exact congrArg (bondNatMatrix b.i) (Fin.ext (by dsimp; omega))
  | succ m ih =>
    have hij1 : b.i.1 + 1 < b.j.1 := by omega
    rw [tightBondImg_step_left b hij1]
    have hih := ih (b.eraseLeft hij1) (by simp; omega)
    simp only [BondIndex.eraseLeft_i, BondIndex.eraseLeft_j] at hih
    let π : Equiv.Perm (Fin n) := Equiv.swap ⟨b.i.1, by have := b.j.2; omega⟩
      ⟨b.i.1 + 1, by have := b.j.2; omega⟩
    have hconj : permNatMatrix π * bondNatMatrix ⟨b.i.1 + 1, by have := b.j.2; omega⟩ b.j *
        permNatMatrix π = bondNatMatrix b.i b.j := by
      have hinv : π⁻¹ = π := Equiv.swap_inv _ _
      conv_lhs => arg 2; rw [← hinv]
      rw [permNatMatrix_conj_bondNatMatrix, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
          (fin_ne_of_val_ne (by dsimp; omega))]
    split_ifs <;>
      simpa only [map_mul, tightMatrixRep_tightSigma, tightMatrixRep_tightSigmaInv, hih] using hconj

end TightMatrixRep

/-! ### 2. Bond-Bond Commutation for `tightBondImg` and Presentation Equivalences -/

section PresentationEquivalences

private lemma commute_inv_local {M : Type*} [Monoid M] {x u uInv : M}
    (hc : u * x = x * u) (hmul : u * uInv = 1) (hinv : uInv * u = 1) :
    uInv * x = x * uInv := by
  calc uInv * x = (uInv * x) * (u * uInv) := by rw [hmul, mul_one]
    _ = (uInv * (u * x)) * uInv := by rw [hc]; simp only [mul_assoc]
    _ = x * uInv := by rw [← mul_assoc uInv u x, hinv, one_mul]

private lemma comm_conj_transfer {M : Type*} [Monoid M] {u uInv x y : M}
    (_hmul : u * uInv = 1) (hinv : uInv * u = 1)
    (h : (u * x * uInv) * y = y * (u * x * uInv)) :
    x * (uInv * y * u) = (uInv * y * u) * x := by
  calc x * (uInv * y * u)
      = (uInv * u) * x * (uInv * y * u) := by rw [hinv, one_mul]
    _ = uInv * ((u * x * uInv) * y) * u := by simp only [mul_assoc]
    _ = uInv * (y * (u * x * uInv)) * u := by rw [h]
    _ = (uInv * y * u) * x * (uInv * u) := by simp only [mul_assoc]
    _ = (uInv * y * u) * x := by rw [hinv, mul_one]

private lemma conj_eq_of_comm {M : Type*} [Monoid M] {u uInv x : M}
    (hmul : u * uInv = 1) (hc : u * x = x * u) : u * x * uInv = x := by
  rw [hc, mul_assoc, hmul, mul_one]

private lemma conj_comm_same {M : Type*} [Monoid M] {u uInv x y : M}
    (hinv : uInv * u = 1) (hxy : x * y = y * x) :
    (u * x * uInv) * (u * y * uInv) = (u * y * uInv) * (u * x * uInv) := by
  calc (u * x * uInv) * (u * y * uInv)
      = u * x * (uInv * u) * y * uInv := by simp only [mul_assoc]
    _ = u * (x * y) * uInv := by rw [hinv, mul_one]; simp only [mul_assoc]
    _ = u * (y * x) * uInv := by rw [hxy]
    _ = u * y * (uInv * u) * x * uInv := by rw [hinv, mul_one]; simp only [mul_assoc]
    _ = (u * y * uInv) * (u * x * uInv) := by simp only [mul_assoc]

private def BondIndex.unswapMid {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) : BondIndex n where
  i := b.i
  j := b.j
  hij := b.hij
  underpasses := insert ⟨k.1, by omega⟩ (b.underpasses.erase ⟨k.1 + 1, by omega⟩)
  underpasses_mem := fun l hl ↦ by
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    · exact b.underpasses_mem l (Finset.mem_of_mem_erase hl')

@[simp]
private lemma BondIndex.unswapMid_i {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) : (b.unswapMid k hrk hks).i = b.i := rfl

@[simp]
private lemma BondIndex.unswapMid_j {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) : (b.unswapMid k hrk hks).j = b.j := rfl

@[simp]
private lemma BondIndex.unswapMid_underpasses {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) :
    (b.unswapMid k hrk hks).underpasses =
      insert ⟨k.1, by omega⟩ (b.underpasses.erase ⟨k.1 + 1, by omega⟩) := rfl

private lemma BondIndex.swapMid_unswapMid {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1)
    (hk_out : ⟨k.1, by omega⟩ ∉ b.underpasses) (hk1_in : ⟨k.1 + 1, by omega⟩ ∈ b.underpasses) :
    (b.unswapMid k hrk hks).swapMid k hrk hks = b := by
  refine BondIndex.ext
    ((BondIndex.swapMid_i k _ _ _).trans (BondIndex.unswapMid_i k b hrk hks))
    ((BondIndex.swapMid_j k _ _ _).trans (BondIndex.unswapMid_j k b hrk hks)) ?_
  refine (BondIndex.swapMid_underpasses k _ _ _).trans ?_
  rw [BondIndex.unswapMid_underpasses]
  ext y; simp only [Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun hy ↦ hy ▸ hk1_in)
      (fun ⟨hyk, h'⟩ ↦ h'.elim (fun hy ↦ absurd hy hyk) And.right),
    fun hyb ↦ by
      by_cases hy1 : y = ⟨k.1 + 1, by omega⟩
      · exact Or.inl hy1
      · exact Or.inr ⟨fun hyk ↦ hk_out (hyk ▸ hyb), Or.inr ⟨hy1, hyb⟩⟩⟩

private lemma BondIndex.notMem_unswapMid_succ {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) :
    ⟨k.1 + 1, by omega⟩ ∉ (b.unswapMid k hrk hks).underpasses := by
  simp only [BondIndex.unswapMid_underpasses, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
  exact ⟨fin_ne_of_val_ne (by dsimp; omega), fun hne _ ↦ hne rfl⟩

private lemma tightBond_comm_tightBondImg_right {n : ℕ} (k₁ : Fin (n - 1)) (b₂ : BondIndex n)
    (hk₁ : k₁.1 + 2 ≤ b₂.i.1) :
    tightBond k₁ * tightBondImg b₂ = tightBondImg b₂ * tightBond k₁ := by
  induction hd₂ : b₂.j.1 - 1 - b₂.i.1 generalizing b₂ with
  | zero =>
    rw [tightBondImg_eq_bond b₂ hd₂]
    exact tightBond_comm (Or.inl hk₁)
  | succ m₂ ih₂ =>
    have hij2 : b₂.i.1 + 1 < b₂.j.1 := by omega
    rw [tightBondImg_step_left b₂ hij2]
    have hih := ih₂ (b₂.eraseLeft hij2) (by rw [BondIndex.eraseLeft_i]; dsimp; omega)
      (by rw [BondIndex.eraseLeft_i, BondIndex.eraseLeft_j]; dsimp; omega)
    let k₂ : Fin (n - 1) := ⟨b₂.i.1, by have := b₂.j.2; omega⟩
    have hc := (tightBond_tightSigma_comm (i := k₁) (j := k₂) (Or.inl hk₁)).symm
    have hcI := (tightBond_tightSigmaInv_comm (i := k₁) (j := k₂) (Or.inl hk₁)).symm
    split_ifs
    · exact comm_conj_transfer (tightSigmaInv_mul_tightSigma k₂) (tightSigma_mul_tightSigmaInv k₂)
        (by rw [conj_eq_of_comm (tightSigmaInv_mul_tightSigma k₂) hcI]; exact hih)
    · exact comm_conj_transfer (tightSigma_mul_tightSigmaInv k₂) (tightSigmaInv_mul_tightSigma k₂)
        (by rw [conj_eq_of_comm (tightSigma_mul_tightSigmaInv k₂) hc]; exact hih)

/-- Disjoint bond indices (`b₁.j < b₂.i`) have commuting tight-presentation images in
`TightBondedBraidMonoid n`. -/
theorem tightBondImg_comm_disjoint {n : ℕ} (b₁ b₂ : BondIndex n) (hjr : b₁.j < b₂.i) :
    tightBondImg b₁ * tightBondImg b₂ = tightBondImg b₂ * tightBondImg b₁ := by
  induction hd₁ : b₁.j.1 - 1 - b₁.i.1 generalizing b₁ with
  | succ m₁ ih₁ =>
    have hij1 : b₁.i.1 + 1 < b₁.j.1 := by omega
    rw [tightBondImg_step_left b₁ hij1]
    have hih := ih₁ (b₁.eraseLeft hij1) (by simpa using hjr) (by simp; omega)
    let k : Fin (n - 1) := ⟨b₁.i.1, by have := b₁.j.2; omega⟩
    have hc := tightBondImg_comm_far k b₂ (Or.inl (by dsimp [k]; have := b₁.hij; omega))
    have hcI := commute_inv_local hc (tightSigma_mul_tightSigmaInv k)
      (tightSigmaInv_mul_tightSigma k)
    split_ifs
    · exact (comm_conj_transfer (tightSigmaInv_mul_tightSigma k) (tightSigma_mul_tightSigmaInv k)
        (by rw [conj_eq_of_comm (tightSigmaInv_mul_tightSigma k) hcI]; exact hih.symm)).symm
    · exact (comm_conj_transfer (tightSigma_mul_tightSigmaInv k) (tightSigmaInv_mul_tightSigma k)
        (by rw [conj_eq_of_comm (tightSigma_mul_tightSigmaInv k) hc]; exact hih.symm)).symm
  | zero =>
    rw [tightBondImg_eq_bond b₁ hd₁]
    exact tightBond_comm_tightBondImg_right _ b₂
      (by dsimp; have : b₁.i.1 < b₁.j.1 := b₁.hij; have : b₁.j.1 < b₂.i.1 := hjr; omega)

private lemma tightBondImg_comm_tightBond_mid {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1)
    (hmid :
      (⟨k.1, by omega⟩ ∈ b.underpasses ∧ ⟨k.1 + 1, by omega⟩ ∈ b.underpasses) ∨
      (⟨k.1, by omega⟩ ∉ b.underpasses ∧ ⟨k.1 + 1, by omega⟩ ∉ b.underpasses)) :
    tightBondImg b * tightBond k = tightBond k * tightBondImg b := by
  induction hd1 : k.1 - 1 - b.i.1 generalizing b with
  | succ m1 ih1 =>
    have hij1 : b.i.1 + 1 < b.j.1 := by omega
    rw [tightBondImg_step_left b hij1]
    let k0 : Fin (n - 1) := ⟨b.i.1, by have := b.j.2; omega⟩
    have hc := (tightBond_tightSigma_comm (i := k) (j := k0) (Or.inr (by dsimp [k0]; omega))).symm
    have hcI :=
      (tightBond_tightSigmaInv_comm (i := k) (j := k0) (Or.inr (by dsimp [k0]; omega))).symm
    have h0 := fin_ne_of_val_ne (n := n) (a := ⟨k.1, by omega⟩)
      (b := ⟨b.i.1 + 1, by have := b.j.2; omega⟩) (by dsimp; omega)
    have h1 := fin_ne_of_val_ne (n := n) (a := ⟨k.1 + 1, by omega⟩)
      (b := ⟨b.i.1 + 1, by have := b.j.2; omega⟩) (by dsimp; omega)
    have hih := ih1 (b.eraseLeft hij1) (by simp; omega) (by simp; omega)
      (by simpa [h0, h1] using hmid) (by simp; omega)
    split_ifs
    · exact (comm_conj_transfer (tightSigmaInv_mul_tightSigma k0) (tightSigma_mul_tightSigmaInv k0)
        (by rw [conj_eq_of_comm (tightSigmaInv_mul_tightSigma k0) hcI]; exact hih.symm)).symm
    · exact (comm_conj_transfer (tightSigma_mul_tightSigmaInv k0) (tightSigmaInv_mul_tightSigma k0)
        (by rw [conj_eq_of_comm (tightSigma_mul_tightSigmaInv k0) hc]; exact hih.symm)).symm
  | zero =>
    induction hd2 : b.j.1 - (k.1 + 2) generalizing b with
    | succ m2 ih2 =>
      have hij1 : b.i.1 + 1 < b.j.1 := by omega
      rw [tightBondImg_step_right b hij1]
      let kj : Fin (n - 1) := ⟨b.j.1 - 1, by have := b.j.2; omega⟩
      have hc := (tightBond_tightSigma_comm (i := k) (j := kj) (Or.inl (by dsimp [kj]; omega))).symm
      have hcI :=
        (tightBond_tightSigmaInv_comm (i := k) (j := kj) (Or.inl (by dsimp [kj]; omega))).symm
      have h0 := fin_ne_of_val_ne (n := n) (a := ⟨k.1, by omega⟩)
        (b := ⟨b.j.1 - 1, by have := b.j.2; omega⟩) (by dsimp; omega)
      have h1 := fin_ne_of_val_ne (n := n) (a := ⟨k.1 + 1, by omega⟩)
        (b := ⟨b.j.1 - 1, by have := b.j.2; omega⟩) (by dsimp; omega)
      have hih := ih2 (b.eraseRight hij1) (by simp; omega) (by simp; omega)
        (by simpa [h0, h1] using hmid) (by simp; omega) (by simp; omega)
      split_ifs
      · exact (comm_conj_transfer (tightSigma_mul_tightSigmaInv kj)
          (tightSigmaInv_mul_tightSigma kj)
          (by rw [conj_eq_of_comm (tightSigma_mul_tightSigmaInv kj) hc]; exact hih.symm)).symm
      · exact (comm_conj_transfer (tightSigmaInv_mul_tightSigma kj)
          (tightSigma_mul_tightSigmaInv kj)
          (by rw [conj_eq_of_comm (tightSigmaInv_mul_tightSigma kj) hcI]; exact hih.symm)).symm
    | zero =>
      have hij1 : b.i.1 + 1 < b.j.1 := by omega
      let b1 := b.eraseLeft hij1
      have hij2 : b1.i.1 + 1 < b1.j.1 := by simp [b1]; omega
      have hb_elem : tightBondImg (b1.eraseLeft hij2) = tightBond ⟨k.1 + 1, by omega⟩ := by
        rw [tightBondImg_eq_bond _ (by simp [b1]; omega)]
        exact congrArg tightBond (Fin.ext (by simp [b1]; omega))
      have idx0 : (⟨b.i.1, by have := b.j.2; omega⟩ : Fin (n - 1)) = ⟨k.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have idx1 : (⟨b1.i.1, by have := b1.j.2; omega⟩ : Fin (n - 1)) = k :=
        Fin.ext (by simp [b1]; omega)
      let s0 := tightSigma (n := n) ⟨k.1 - 1, by omega⟩
      let s0I := tightSigmaInv (n := n) ⟨k.1 - 1, by omega⟩
      let s1 := tightSigma k
      let s1I := tightSigmaInv k
      let e0 := tightBond (n := n) ⟨k.1 - 1, by omega⟩
      let e1 := tightBond k
      let e2 := tightBond (n := n) ⟨k.1 + 1, by omega⟩
      have he02 : e2 * e0 = e0 * e2 := tightBond_comm (Or.inr (by dsimp; omega))
      have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext (by dsimp; omega)
      have hadj_l : e0 * s1 * s0 = s1 * s0 * e1 := by
        simpa only [hk_eq] using tightBond_adj_left (n := n) (k.1 - 1) (by omega)
      have hadj_r : s0 * s1 * e0 = e1 * s0 * s1 := by
        simpa only [hk_eq] using tightBond_adj_right (n := n) (k.1 - 1) (by omega)
      rcases hmid with ⟨hk_in, hk1_in⟩ | ⟨hk_out, hk1_out⟩
      · have hx0 : (⟨b.i.1 + 1, by have := b.j.2; omega⟩ : Fin n) ∈ b.underpasses := by
          convert hk_in using 1; exact Fin.ext (by dsimp; omega)
        have hx1 : (⟨b1.i.1 + 1, by have := b1.j.2; omega⟩ : Fin n) ∈ b1.underpasses := by
          simp only [b1, BondIndex.eraseLeft_i, BondIndex.eraseLeft_underpasses, Finset.mem_erase]
          refine ⟨fin_ne_of_val_ne (by dsimp; omega), ?_⟩
          convert hk1_in using 1; exact Fin.ext (by dsimp; omega)
        rw [tightBondImg_step_left b hij1]; simp only [hx0, ↓reduceIte]
        rw [show b.eraseLeft hij1 = b1 from rfl, tightBondImg_step_left b1 hij2]
        simp only [hx1, ↓reduceIte, hb_elem, idx0, idx1]
        change (s0 * (s1 * e2 * s1I) * s0I) * e1 = e1 * (s0 * (s1 * e2 * s1I) * s0I)
        have he1_r : e1 * (s0 * s1) = s0 * s1 * e0 := by
          rw [← mul_assoc]; exact hadj_r.symm
        calc (s0 * (s1 * e2 * s1I) * s0I) * e1
            = (s0 * (s1 * e2 * s1I) * s0I) * e1 * (s0 * (s1 * s1I) * s0I) := by
                rw [tightSigma_mul_tightSigmaInv, mul_one, tightSigma_mul_tightSigmaInv, mul_one]
          _ = s0 * s1 * e2 * s1I * s0I * (e1 * (s0 * s1)) * s1I * s0I := by simp only [mul_assoc]
          _ = s0 * s1 * e2 * (s1I * (s0I * s0) * s1) * e0 * s1I * s0I := by
                rw [he1_r]; simp only [mul_assoc]
          _ = (s0 * s1 * e0) * e2 * s1I * s0I := by
                rw [tightSigmaInv_mul_tightSigma, mul_one, tightSigmaInv_mul_tightSigma, mul_one,
                  mul_assoc (s0 * s1) e2 e0, he02, ← mul_assoc (s0 * s1) e0 e2]
          _ = e1 * (s0 * (s1 * e2 * s1I) * s0I) := by rw [hadj_r]; simp only [mul_assoc]
      · have hx0 : (⟨b.i.1 + 1, by have := b.j.2; omega⟩ : Fin n) ∉ b.underpasses := fun hm ↦
          hk_out (by convert hm using 1; exact Fin.ext (by dsimp; omega))
        have hx1 : (⟨b1.i.1 + 1, by have := b1.j.2; omega⟩ : Fin n) ∉ b1.underpasses := fun hm ↦ by
          simp only [b1, BondIndex.eraseLeft_i, BondIndex.eraseLeft_underpasses,
            Finset.mem_erase] at hm
          exact hk1_out (by convert hm.2 using 1; exact Fin.ext (by dsimp; omega))
        rw [tightBondImg_step_left b hij1]; simp only [hx0, ↓reduceIte]
        rw [show b.eraseLeft hij1 = b1 from rfl, tightBondImg_step_left b1 hij2]
        simp only [hx1, ↓reduceIte, hb_elem, idx0, idx1]
        change (s0I * (s1I * e2 * s1) * s0) * e1 = e1 * (s0I * (s1I * e2 * s1) * s0)
        calc (s0I * (s1I * e2 * s1) * s0) * e1
            = s0I * s1I * e2 * (s1 * s0 * e1) := by simp only [mul_assoc]
          _ = s0I * s1I * (e2 * e0) * s1 * s0 := by rw [← hadj_l]; simp only [mul_assoc]
          _ = s0I * s1I * (e0 * (s1 * (s0 * s0I) * s1I) * e2) * s1 * s0 := by
                rw [he02, tightSigma_mul_tightSigmaInv, mul_one,
                  tightSigma_mul_tightSigmaInv, mul_one]
          _ = (s0I * (s1I * s1) * s0) * e1 * s0I * s1I * e2 * s1 * s0 := by
                simp only [← mul_assoc]
                rw [mul_assoc (s0I * s1I) e0 s1, mul_assoc (s0I * s1I) (e0 * s1) s0, hadj_l]
                simp only [← mul_assoc]
          _ = e1 * (s0I * (s1I * e2 * s1) * s0) := by
                rw [tightSigmaInv_mul_tightSigma, mul_one, tightSigmaInv_mul_tightSigma, one_mul]
                simp only [mul_assoc]

/-- Nested bond indices (`b₁.i < b₂.i` and `b₂.j < b₁.j`) satisfying the compatible underpass
inclusion condition have commuting tight-presentation images in `TightBondedBraidMonoid n`. -/
theorem tightBondImg_comm_nested {n : ℕ} (b₁ b₂ : BondIndex n)
    (hir : b₁.i < b₂.i) (hsj : b₂.j < b₁.j)
    (hcond :
      (b₂.i ∈ b₁.underpasses ∧ b₂.j ∈ b₁.underpasses ∧ b₂.underpasses ⊆ b₁.underpasses) ∨
      (b₂.i ∉ b₁.underpasses ∧ b₂.j ∉ b₁.underpasses ∧
        (b₁.underpasses.filter fun t ↦ b₂.i < t ∧ t < b₂.j) ⊆ b₂.underpasses)) :
    tightBondImg b₁ * tightBondImg b₂ = tightBondImg b₂ * tightBondImg b₁ := by
  induction hd : b₂.j.1 - 1 - b₂.i.1 generalizing b₁ b₂ with
  | zero =>
    rw [tightBondImg_eq_bond b₂ hd]
    let k₂ : Fin (n - 1) := ⟨b₂.i.1, by have := b₂.j.2; have := b₂.hij; omega⟩
    have hk_j : (⟨k₂.1 + 1, by omega⟩ : Fin n) = b₂.j :=
      Fin.ext (by have := b₂.hij; dsimp [k₂]; omega)
    exact tightBondImg_comm_tightBond_mid k₂ b₁ hir (by have := b₂.hij; dsimp [k₂]; omega)
      (by rw [show (⟨k₂.1, by omega⟩ : Fin n) = b₂.i from rfl, hk_j]
          exact hcond.elim (fun h ↦ Or.inl ⟨h.1, h.2.1⟩) (fun h ↦ Or.inr ⟨h.1, h.2.1⟩))
  | succ m ih =>
    have hij2 : b₂.i.1 + 1 < b₂.j.1 := by omega
    let b₂' := b₂.eraseLeft hij2
    let x : Fin n := ⟨b₂.i.1 + 1, by have := b₂.j.2; omega⟩
    let k : Fin (n - 1) := ⟨b₂.i.1, by have := b₂.j.2; omega⟩
    have hrk : b₁.i.1 < k.1 := hir
    have hks : k.1 + 1 < b₁.j.1 := by dsimp [k]; have : b₂.j.1 < b₁.j.1 := hsj; omega
    have hir' : b₁.i < b₂'.i := by
      rw [BondIndex.eraseLeft_i]; exact Fin.lt_def.mpr (by dsimp; omega)
    have hsj' : b₂'.j < b₁.j := by simpa [b₂'] using hsj
    have hd' : b₂'.j.1 - 1 - b₂'.i.1 = m := by simp [b₂']; omega
    have hbi_eq : b₂'.i = x := BondIndex.eraseLeft_i b₂ hij2
    have hbj_eq : b₂'.j = b₂.j := BondIndex.eraseLeft_j b₂ hij2
    have hbu_eq : b₂'.underpasses = b₂.underpasses.erase x :=
      BondIndex.eraseLeft_underpasses b₂ hij2
    rw [tightBondImg_step_left b₂ hij2]
    change tightBondImg b₁ *
        (if x ∈ b₂.underpasses then tightSigma k * tightBondImg b₂' * tightSigmaInv k
         else tightSigmaInv k * tightBondImg b₂' * tightSigma k) =
      (if x ∈ b₂.underpasses then tightSigma k * tightBondImg b₂' * tightSigmaInv k
       else tightSigmaInv k * tightBondImg b₂' * tightSigma k) * tightBondImg b₁
    split_ifs with hx₂
    · refine comm_conj_transfer (tightSigmaInv_mul_tightSigma k)
        (tightSigma_mul_tightSigmaInv k) ?_
      rcases hcond with ⟨hi_in, hj_in, hsub⟩ | ⟨hi_out, hj_out, hsub⟩
      · have hx₁ : x ∈ b₁.underpasses := hsub hx₂
        have hc := commute_inv_local (tightBondImg_comm_mid k b₁ hrk hks (Or.inl ⟨hi_in, hx₁⟩))
          (tightSigma_mul_tightSigmaInv k) (tightSigmaInv_mul_tightSigma k)
        rw [conj_eq_of_comm (tightSigmaInv_mul_tightSigma k) hc]
        refine ih b₁ b₂' hir' hsj'
          (Or.inl ⟨hbi_eq ▸ hx₁, hbj_eq ▸ hj_in, fun t ht ↦ ?_⟩) hd'
        rw [hbu_eq] at ht; exact hsub (Finset.mem_of_mem_erase ht)
      · by_cases hx₁ : x ∈ b₁.underpasses
        · let b₁' := b₁.unswapMid k hrk hks
          have hsw := tightBondImg_swap_mid k b₁' hrk hks
            (Finset.mem_insert_self _ _) (BondIndex.notMem_unswapMid_succ k b₁ hrk hks)
          rw [BondIndex.swapMid_unswapMid k b₁ hrk hks hi_out hx₁] at hsw
          have hconj : tightSigmaInv k * tightBondImg b₁ * tightSigma k = tightBondImg b₁' := by
            rw [mul_assoc, ← hsw, ← mul_assoc, tightSigmaInv_mul_tightSigma, one_mul]
          rw [hconj]
          refine ih b₁' b₂' hir' hsj' (Or.inr ⟨?_, ?_, ?_⟩) hd'
          · rw [hbi_eq]; exact BondIndex.notMem_unswapMid_succ k b₁ hrk hks
          · rw [hbj_eq]; simp only [b₁', BondIndex.unswapMid_underpasses, Finset.mem_insert,
              Finset.mem_erase, not_or]
            exact ⟨fin_ne_of_val_ne (by have : b₂.i.1 < b₂.j.1 := b₂.hij; dsimp [k]; omega),
              fun h ↦ hj_out h.2⟩
          · intro t ht
            rw [hbi_eq, hbj_eq] at ht; rw [hbu_eq, Finset.mem_erase]
            simp only [Finset.mem_filter, b₁', BondIndex.unswapMid_underpasses, Finset.mem_insert,
              Finset.mem_erase] at ht
            rcases ht with ⟨ht_eq | ⟨htx, ht_in⟩, htx_lt, htj_lt⟩
            · exfalso; have := congrArg Fin.val ht_eq; dsimp [k] at this
              have : x.1 < t.1 := htx_lt; dsimp [x] at this; omega
            · exact ⟨htx, hsub (Finset.mem_filter.mpr
                ⟨ht_in, Fin.lt_def.mpr (by have : x.1 < t.1 := htx_lt; dsimp [x] at this; omega),
                  htj_lt⟩)⟩
        · have hc := commute_inv_local (tightBondImg_comm_mid k b₁ hrk hks (Or.inr ⟨hi_out, hx₁⟩))
            (tightSigma_mul_tightSigmaInv k) (tightSigmaInv_mul_tightSigma k)
          rw [conj_eq_of_comm (tightSigmaInv_mul_tightSigma k) hc]
          refine ih b₁ b₂' hir' hsj'
            (Or.inr ⟨hbi_eq ▸ hx₁, hbj_eq ▸ hj_out, fun t ht ↦ ?_⟩) hd'
          rw [hbi_eq, hbj_eq, Finset.mem_filter] at ht; rw [hbu_eq, Finset.mem_erase]
          exact ⟨ne_of_gt ht.2.1, hsub (Finset.mem_filter.mpr
            ⟨ht.1, Fin.lt_def.mpr (by have : x.1 < t.1 := ht.2.1; dsimp [x] at this; omega),
              ht.2.2⟩)⟩
    · refine comm_conj_transfer (tightSigma_mul_tightSigmaInv k)
        (tightSigmaInv_mul_tightSigma k) ?_
      rcases hcond with ⟨hi_in, hj_in, hsub⟩ | ⟨hi_out, hj_out, hsub⟩
      · by_cases hx₁ : x ∈ b₁.underpasses
        · have hc := tightBondImg_comm_mid k b₁ hrk hks (Or.inl ⟨hi_in, hx₁⟩)
          rw [conj_eq_of_comm (tightSigma_mul_tightSigmaInv k) hc]
          refine ih b₁ b₂' hir' hsj'
            (Or.inl ⟨hbi_eq ▸ hx₁, hbj_eq ▸ hj_in, fun t ht ↦ ?_⟩) hd'
          rw [hbu_eq] at ht; exact hsub (Finset.mem_of_mem_erase ht)
        · let b₁' := b₁.swapMid k hrk hks
          have hconj : tightSigma k * tightBondImg b₁ * tightSigmaInv k = tightBondImg b₁' := by
            rw [tightBondImg_swap_mid k b₁ hrk hks hi_in hx₁, mul_assoc,
              tightSigma_mul_tightSigmaInv, mul_one]
          rw [hconj]
          refine ih b₁' b₂' (by simpa [b₁'] using hir') (by simpa [b₁'] using hsj')
            (Or.inl ⟨?_, ?_, ?_⟩) hd'
          · rw [hbi_eq]; simp [b₁', x, k]
          · rw [hbj_eq]; simp only [b₁', BondIndex.swapMid_underpasses, Finset.mem_insert,
              Finset.mem_erase]
            exact Or.inr ⟨fin_ne_of_val_ne (by have : b₂.i.1 < b₂.j.1 := b₂.hij; dsimp [k]; omega),
              hj_in⟩
          · intro t ht; rw [hbu_eq] at ht
            have ht₂ := Finset.mem_of_mem_erase ht
            have hti : b₂.i < t := (b₂.underpasses_mem t ht₂).1
            simp only [b₁', BondIndex.swapMid_underpasses, Finset.mem_insert, Finset.mem_erase]
            exact Or.inr ⟨ne_of_gt hti, hsub ht₂⟩
      · have hx₁ : x ∉ b₁.underpasses := fun hm ↦
          hx₂ (hsub (Finset.mem_filter.mpr
            ⟨hm, Fin.lt_def.mpr (by dsimp [x]; omega), Fin.lt_def.mpr hij2⟩))
        have hc := tightBondImg_comm_mid k b₁ hrk hks (Or.inr ⟨hi_out, hx₁⟩)
        rw [conj_eq_of_comm (tightSigma_mul_tightSigmaInv k) hc]
        refine ih b₁ b₂' hir' hsj'
          (Or.inr ⟨hbi_eq ▸ hx₁, hbj_eq ▸ hj_out, fun t ht ↦ ?_⟩) hd'
        rw [hbi_eq, hbj_eq, Finset.mem_filter] at ht; rw [hbu_eq, Finset.mem_erase]
        exact ⟨ne_of_gt ht.2.1, hsub (Finset.mem_filter.mpr
          ⟨ht.1, Fin.lt_def.mpr (by have : x.1 < t.1 := ht.2.1; dsimp [x] at this; omega),
            ht.2.2⟩)⟩

/-- Canonical monoid homomorphism `BondedBraidMonoid n →* TightBondedBraidMonoid n` mapping each
crossing to itself and each general bond `bondedGen b` to `tightBondImg b`. -/
def bondedToTight (n : ℕ) : BondedBraidMonoid n →* TightBondedBraidMonoid n :=
  bondedBraidLift tightSigma tightSigmaInv tightBondImg
    tightSigma_mul_tightSigmaInv tightSigmaInv_mul_tightSigma
    tightSigma_comm tightSigma_braid
    tightBondImg_comm_disjoint tightBondImg_comm_nested
    tightBondImg_slideLeftOver tightBondImg_slideLeftUnder
    tightBondImg_slideRightOver tightBondImg_slideRightUnder
    (fun i ↦ by rw [tightBondImg_tight]; exact (tightBond_tightSigma_self i).symm)
    tightBondImg_comm_far tightBondImg_comm_mid tightBondImg_swap_mid
    (fun i hi ↦ by simp only [tightBondImg_tight]; exact tightBond_adj_left i hi)
    (fun i hi ↦ by simp only [tightBondImg_tight]; exact tightBond_adj_right i hi)

/-- Image of `bondedSigma k` under `bondedToTight n`. -/
@[simp]
theorem bondedToTight_bondedSigma {n : ℕ} (k : Fin (n - 1)) :
    bondedToTight n (bondedSigma k) = tightSigma k := by
  rw [bondedToTight, bondedBraidLift_bondedSigma]

/-- Image of `bondedSigmaInv k` under `bondedToTight n`. -/
@[simp]
theorem bondedToTight_bondedSigmaInv {n : ℕ} (k : Fin (n - 1)) :
    bondedToTight n (bondedSigmaInv k) = tightSigmaInv k := by
  rw [bondedToTight, bondedBraidLift_bondedSigmaInv]

/-- Image of `bondedGen b` under `bondedToTight n`. -/
@[simp]
theorem bondedToTight_bondedGen {n : ℕ} (b : BondIndex n) :
    bondedToTight n (bondedGen b) = tightBondImg b := by
  rw [bondedToTight, bondedBraidLift_bondedGen]

/-- `bondedToTight n` commutes with the canonical braid-group embeddings. -/
@[simp]
theorem bondedToTight_ofBraidToBonded {n : ℕ} (g : BraidGroup n) :
    bondedToTight n (ofBraidToBonded n g) = ofBraidToTight n g := by
  change (bondedToTight n).comp (ofBraidToBonded n) g = ofBraidToTight n g
  exact DFunLike.congr_fun (braidMonoidHom_ext fun k ↦ by simp) g

/-- Canonical monoid homomorphism `TightBondedBraidMonoid n →* OverpassBondedBraidMonoid n`
mapping each crossing to itself and each tight bond `tightBond k` to `overpassElemBond k`. -/
def tightToOverpass (n : ℕ) : TightBondedBraidMonoid n →* OverpassBondedBraidMonoid n :=
  have hb_s_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 →
      overpassElemBond (n := n) i * overpassSigma j = overpassSigma j * overpassElemBond i :=
    fun {i j} h ↦ by
      rw [overpassElemBond_def]
      exact (overpassSigma_comm_bond j (.tight i) (by dsimp; omega)).symm
  have hb_self : ∀ i : Fin (n - 1),
      overpassElemBond (n := n) i * overpassSigma i = overpassSigma i * overpassElemBond i :=
    fun i ↦ (overpassSigma_comm_elem i).symm
  tightBondedLift overpassSigma overpassSigmaInv overpassElemBond
    overpassSigma_mul_overpassSigmaInv overpassSigmaInv_mul_overpassSigma
    overpassSigma_comm overpassSigma_braid
    (fun {i j} h ↦ by
      rw [overpassElemBond_def, overpassElemBond_def]
      exact h.elim
        (fun hij ↦ overpassBondedBond_comm (.tight i) (.tight j)
          (Or.inl (Fin.lt_def.mpr (by dsimp; omega))))
        (fun hji ↦ (overpassBondedBond_comm (.tight j) (.tight i)
          (Or.inl (Fin.lt_def.mpr (by dsimp; omega)))).symm))
    hb_s_comm
    (fun {i j} h ↦ (commute_inv_local (hb_s_comm h).symm
      (overpassSigma_mul_overpassSigmaInv j) (overpassSigmaInv_mul_overpassSigma j)).symm)
    hb_self
    (fun i ↦ (commute_inv_local (hb_self i).symm
      (overpassSigma_mul_overpassSigmaInv i) (overpassSigmaInv_mul_overpassSigma i)).symm)
    overpassElemBond_slide_left overpassElemBond_slide_right

/-- Image of `tightSigma k` under `tightToOverpass n`. -/
@[simp]
theorem tightToOverpass_tightSigma {n : ℕ} (k : Fin (n - 1)) :
    tightToOverpass n (tightSigma k) = overpassSigma k := by
  rw [tightToOverpass, tightBondedLift_tightSigma]

/-- Image of `tightSigmaInv k` under `tightToOverpass n`. -/
@[simp]
theorem tightToOverpass_tightSigmaInv {n : ℕ} (k : Fin (n - 1)) :
    tightToOverpass n (tightSigmaInv k) = overpassSigmaInv k := by
  rw [tightToOverpass, tightBondedLift_tightSigmaInv]

/-- Image of `tightBond k` under `tightToOverpass n`. -/
@[simp]
theorem tightToOverpass_tightBond {n : ℕ} (k : Fin (n - 1)) :
    tightToOverpass n (tightBond k) = overpassElemBond k := by
  rw [tightToOverpass, tightBondedLift_tightBond]

/-- Canonical monoid homomorphism `OverpassBondedBraidMonoid n →* BondedBraidMonoid n` embedding
each uniform overpass generator `overpassBondedBond p` as `overpassBond p.1.1 p.1.2 p.2`. -/
def overpassToBonded (n : ℕ) : OverpassBondedBraidMonoid n →* BondedBraidMonoid n :=
  overpassBondedLift bondedSigma bondedSigmaInv (fun p ↦ overpassBond p.1.1 p.1.2 p.2)
    bondedSigma_mul_bondedSigmaInv bondedSigmaInv_mul_bondedSigma
    bondedSigma_comm bondedSigma_braid
    (fun p q h ↦ by
      simp only [overpassBond_def]
      exact h.elim (fun hdisj ↦ bondedGen_comm_disjoint _ _ (by simpa using hdisj))
        fun ⟨hl, hr⟩ ↦ bondedGen_comm_nested _ _ (by simpa using hl) (by simpa using hr)
          (Or.inr ⟨by simp, by simp, by simp⟩))
    (fun i j hij ↦ by
      simp only [overpassBond_def]
      rw [show BondIndex.overpass ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij) =
            BondIndex.leftInner i j hij ∅ (by simp) from
          BondIndex.ext (by simp) (by simp) (by simp),
        show BondIndex.overpass i j (Fin.mk_lt_mk.mpr (by omega)) =
            BondIndex.slideLeftOver i j hij ∅ (by simp) from
          BondIndex.ext (by simp) (by simp) (by simp)]
      exact bondedGen_vertex_slide_left_over i j hij ∅ (by simp))
    (fun i j hij ↦ by
      simp only [overpassBond_def]
      rw [show BondIndex.overpass i ⟨j.1 - 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega)) =
            BondIndex.rightInner i j hij ∅ (by simp) from
          BondIndex.ext (by simp) (by simp) (by simp),
        show BondIndex.overpass i j (Fin.mk_lt_mk.mpr (by omega)) =
            BondIndex.slideRightOver i j hij ∅ (by simp) from
          BondIndex.ext (by simp) (by simp) (by simp)]
      exact bondedGen_vertex_slide_right_over i j hij ∅ (by simp))
    (fun i ↦ by rw [← elemBond_eq_overpassBond]; exact bondedSigma_comm_elemBond i)
    (fun i p ⟨h1, h2, h3, h4⟩ ↦ by
      simp only [overpassBond_def]
      have hp : p.1.1.1 < p.1.2.1 := p.2
      have htri : (i.1 + 1 < p.1.1.1 ∨ p.1.2.1 < i.1) ∨
          (p.1.1.1 < i.1 ∧ i.1 + 1 < p.1.2.1) := by omega
      exact htri.elim (fun hfar ↦ bondedSigma_comm_far i _ (by simpa using hfar))
        fun ⟨hrk, hks⟩ ↦ bondedSigma_comm_mid i _ (by simpa using hrk) (by simpa using hks)
          (Or.inr ⟨by simp, by simp⟩))
    (fun i hi ↦ by
      rw [← elemBond_eq_overpassBond, ← elemBond_eq_overpassBond]
      exact elemBond_tight_slide_left i hi)
    (fun i hi ↦ by
      rw [← elemBond_eq_overpassBond, ← elemBond_eq_overpassBond]
      exact elemBond_tight_slide_right i hi)

/-- Image of `overpassSigma k` under `overpassToBonded n`. -/
@[simp]
theorem overpassToBonded_overpassSigma {n : ℕ} (k : Fin (n - 1)) :
    overpassToBonded n (overpassSigma k) = bondedSigma k := by
  rw [overpassToBonded, overpassBondedLift_overpassSigma]

/-- Image of `overpassSigmaInv k` under `overpassToBonded n`. -/
@[simp]
theorem overpassToBonded_overpassSigmaInv {n : ℕ} (k : Fin (n - 1)) :
    overpassToBonded n (overpassSigmaInv k) = bondedSigmaInv k := by
  rw [overpassToBonded, overpassBondedLift_overpassSigmaInv]

/-- Image of `overpassBondedBond p` under `overpassToBonded n`. -/
@[simp]
theorem overpassToBonded_overpassBondedBond {n : ℕ} (p : StrandPair n) :
    overpassToBonded n (overpassBondedBond p) = overpassBond p.1.1 p.1.2 p.2 := by
  rw [overpassToBonded, overpassBondedLift_overpassBondedBond]

private lemma tightToOverpass_tightBondImg_overpass {n : ℕ} (i j : Fin n) (hij : i < j) :
    tightToOverpass n (tightBondImg (.overpass i j hij)) = overpassBondedBond ⟨(i, j), hij⟩ := by
  induction hd : j.1 - 1 - i.1 generalizing i with
  | zero =>
    rw [tightBondImg_eq_bond _ (by simpa using hd), tightToOverpass_tightBond,
      overpassElemBond_def]
    refine congrArg overpassBondedBond (Subtype.ext (Prod.ext (by simp) ?_))
    exact Fin.ext (by simp; omega)
  | succ m ih =>
    have hij1 : (BondIndex.overpass i j hij).i.1 + 1 < (BondIndex.overpass i j hij).j.1 := by
      simp; omega
    rw [tightBondImg_step_left (.overpass i j hij) hij1, ite_eq_right (by simp)]
    simp only [BondIndex.overpass_i, map_mul,
      tightToOverpass_tightSigma, tightToOverpass_tightSigmaInv]
    have hij1' : i.1 + 1 < j.1 := by omega
    have her : (BondIndex.overpass i j hij).eraseLeft hij1 =
        BondIndex.overpass ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij1') :=
      BondIndex.ext (by simp) (by simp) (by simp)
    rw [her, ih ⟨i.1 + 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr hij1') (by dsimp; omega)]
    exact overpassBondedBond_slide_left i j hij1'

/-- The three-step cycle starting at `TightBondedBraidMonoid n` equals the identity homomorphism.
-/
theorem bondedToTight_comp_overpassToBonded_comp_tightToOverpass (n : ℕ) :
    ((bondedToTight n).comp (overpassToBonded n)).comp (tightToOverpass n) =
      MonoidHom.id (TightBondedBraidMonoid n) :=
  tightBondedHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp [overpassElemBond_def, overpassBond_def, ← BondIndex.tight_def])

/-- The three-step cycle starting at `OverpassBondedBraidMonoid n` equals the identity
homomorphism. -/
theorem tightToOverpass_comp_bondedToTight_comp_overpassToBonded (n : ℕ) :
    ((tightToOverpass n).comp (bondedToTight n)).comp (overpassToBonded n) =
      MonoidHom.id (OverpassBondedBraidMonoid n) :=
  overpassBondedHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp) fun ⟨⟨i, j⟩, hij⟩ ↦ by
    simpa [overpassBond_def] using tightToOverpass_tightBondImg_overpass i j hij

/-- The three-step cycle starting at `BondedBraidMonoid n` equals the identity homomorphism. -/
theorem overpassToBonded_comp_tightToOverpass_comp_bondedToTight (n : ℕ) :
    ((overpassToBonded n).comp (tightToOverpass n)).comp (bondedToTight n) =
      MonoidHom.id (BondedBraidMonoid n) := by
  apply DFunLike.ext
  intro x
  have hx : x ∈ (⊤ : Submonoid (BondedBraidMonoid n)) := Submonoid.mem_top x
  rw [← closure_bondedSigma_overpassBond_eq_top n] at hx
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with (⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨i, j, hij, rfl⟩
    · simp
    · simp
    · simp [overpassBond_def, tightToOverpass_tightBondImg_overpass]
  | one => simp
  | mul u v _ _ hu hv => simp [map_mul, hu, hv]

/-- Canonical monoid isomorphism `OverpassBondedBraidMonoid n ≃* TightBondedBraidMonoid n`. -/
def overpassToTightEquiv (n : ℕ) : OverpassBondedBraidMonoid n ≃* TightBondedBraidMonoid n where
  toFun := (bondedToTight n).comp (overpassToBonded n)
  invFun := tightToOverpass n
  left_inv x := DFunLike.congr_fun (tightToOverpass_comp_bondedToTight_comp_overpassToBonded n) x
  right_inv x := DFunLike.congr_fun (bondedToTight_comp_overpassToBonded_comp_tightToOverpass n) x
  map_mul' := map_mul _

/-- Forward evaluation of `overpassToTightEquiv`. -/
@[simp]
theorem overpassToTightEquiv_apply {n : ℕ} (x : OverpassBondedBraidMonoid n) :
    overpassToTightEquiv n x = bondedToTight n (overpassToBonded n x) := (rfl)

/-- Inverse evaluation of `overpassToTightEquiv`. -/
@[simp]
theorem overpassToTightEquiv_symm_apply {n : ℕ} (x : TightBondedBraidMonoid n) :
    (overpassToTightEquiv n).symm x = tightToOverpass n x := (rfl)

/-- Canonical monoid isomorphism `BondedBraidMonoid n ≃* OverpassBondedBraidMonoid n`. -/
def bondedToOverpassEquiv (n : ℕ) : BondedBraidMonoid n ≃* OverpassBondedBraidMonoid n where
  toFun := (tightToOverpass n).comp (bondedToTight n)
  invFun := overpassToBonded n
  left_inv x := DFunLike.congr_fun (overpassToBonded_comp_tightToOverpass_comp_bondedToTight n) x
  right_inv x := DFunLike.congr_fun (tightToOverpass_comp_bondedToTight_comp_overpassToBonded n) x
  map_mul' := map_mul _

/-- Forward evaluation of `bondedToOverpassEquiv`. -/
@[simp]
theorem bondedToOverpassEquiv_apply {n : ℕ} (x : BondedBraidMonoid n) :
    bondedToOverpassEquiv n x = tightToOverpass n (bondedToTight n x) := (rfl)

/-- Inverse evaluation of `bondedToOverpassEquiv`. -/
@[simp]
theorem bondedToOverpassEquiv_symm_apply {n : ℕ} (x : OverpassBondedBraidMonoid n) :
    (bondedToOverpassEquiv n).symm x = overpassToBonded n x := (rfl)

/-- Canonical monoid isomorphism `BondedBraidMonoid n ≃* TightBondedBraidMonoid n`. -/
def bondedToTightEquiv (n : ℕ) : BondedBraidMonoid n ≃* TightBondedBraidMonoid n where
  toFun := bondedToTight n
  invFun := (overpassToBonded n).comp (tightToOverpass n)
  left_inv x := DFunLike.congr_fun (overpassToBonded_comp_tightToOverpass_comp_bondedToTight n) x
  right_inv x := DFunLike.congr_fun (bondedToTight_comp_overpassToBonded_comp_tightToOverpass n) x
  map_mul' := map_mul _

/-- Forward evaluation of `bondedToTightEquiv`. -/
@[simp]
theorem bondedToTightEquiv_apply {n : ℕ} (x : BondedBraidMonoid n) :
    bondedToTightEquiv n x = bondedToTight n x := (rfl)

/-- Inverse evaluation of `bondedToTightEquiv`. -/
@[simp]
theorem bondedToTightEquiv_symm_apply {n : ℕ} (x : TightBondedBraidMonoid n) :
    (bondedToTightEquiv n).symm x = overpassToBonded n (tightToOverpass n x) := (rfl)

/-- Canonical monoid isomorphism `SingularBraidMonoid n ≃* BondedBraidMonoid n`. -/
def singularToBondedEquiv (n : ℕ) : SingularBraidMonoid n ≃* BondedBraidMonoid n :=
  (singularToTightEquiv n).trans (bondedToTightEquiv n).symm

/-- Forward evaluation of `singularToBondedEquiv` on `singularSigma k`. -/
@[simp]
theorem singularToBondedEquiv_singularSigma {n : ℕ} (k : Fin (n - 1)) :
    singularToBondedEquiv n (singularSigma k) = bondedSigma k := by
  simp [singularToBondedEquiv]

/-- Forward evaluation of `singularToBondedEquiv` on `singularSigmaInv k`. -/
@[simp]
theorem singularToBondedEquiv_singularSigmaInv {n : ℕ} (k : Fin (n - 1)) :
    singularToBondedEquiv n (singularSigmaInv k) = bondedSigmaInv k := by
  simp [singularToBondedEquiv]

/-- Forward evaluation of `singularToBondedEquiv` on `singularTau k`. -/
@[simp]
theorem singularToBondedEquiv_singularTau {n : ℕ} (k : Fin (n - 1)) :
    singularToBondedEquiv n (singularTau k) = elemBond k := by
  simp [singularToBondedEquiv, overpassElemBond_def, elemBond_def, overpassBond_def,
    ← BondIndex.tight_def]

/-- Inverse evaluation of `singularToBondedEquiv` on `bondedGen b`. -/
@[simp]
theorem singularToBondedEquiv_symm_bondedGen {n : ℕ} (b : BondIndex n) :
    (singularToBondedEquiv n).symm (bondedGen b) =
      (singularToTightEquiv n).symm (tightBondImg b) := by
  simp [singularToBondedEquiv]

/-- The canonical homomorphism `ofBraidToOverpass n` is injective. -/
theorem ofBraidToOverpass_injective (n : ℕ) : Function.Injective (ofBraidToOverpass n) := by
  have hcomp : ((bondedToTight n).comp (overpassToBonded n)).comp (ofBraidToOverpass n) =
      ofBraidToTight n := braidMonoidHom_ext fun k ↦ by simp
  exact Function.Injective.of_comp (f := (bondedToTight n).comp (overpassToBonded n))
    (by rw [← MonoidHom.coe_comp, hcomp]; exact ofBraidToTight_injective n)

/-- The canonical homomorphism `ofBraidToBonded n` is injective. -/
theorem ofBraidToBonded_injective (n : ℕ) : Function.Injective (ofBraidToBonded n) := by
  have hcomp : (bondedToTight n).comp (ofBraidToBonded n) = ofBraidToTight n :=
    braidMonoidHom_ext fun k ↦ by simp
  exact Function.Injective.of_comp (f := bondedToTight n)
    (by rw [← MonoidHom.coe_comp, hcomp]; exact ofBraidToTight_injective n)

/-- Every horizontal bond generator `bondedGen b` is nontrivial in `BondedBraidMonoid n`. -/
theorem bondedGen_ne_one {n : ℕ} (b : BondIndex n) : bondedGen b ≠ 1 := by
  intro h
  have hm := congrArg (fun z ↦ tightMatrixRep n (bondedToTight n z) b.i b.j) h
  rw [bondedToTight_bondedGen, tightMatrixRep_tightBondImg, bondNatMatrix_apply,
    map_one, map_one, Matrix.one_apply, ite_eq_right (ne_of_lt b.hij)] at hm
  simp at hm

end PresentationEquivalences

/-! ### 3. Alternating Bond-Slide Identities -/

section AlternatingBondSlides

private lemma bondedGen_step_left {n : ℕ} (b : BondIndex n) (hij1 : b.i.1 + 1 < b.j.1) :
    bondedGen b =
      if ⟨b.i.1 + 1, by have := b.j.2; omega⟩ ∈ b.underpasses then
        bondedSigma ⟨b.i.1, by have := b.j.2; omega⟩ *
          bondedGen (b.eraseLeft hij1) *
          bondedSigmaInv ⟨b.i.1, by have := b.j.2; omega⟩
      else
        bondedSigmaInv ⟨b.i.1, by have := b.j.2; omega⟩ *
          bondedGen (b.eraseLeft hij1) *
          bondedSigma ⟨b.i.1, by have := b.j.2; omega⟩ := by
  let x : Fin n := ⟨b.i.1 + 1, by have := b.j.2; omega⟩
  have hI : ∀ l ∈ b.underpasses.erase x, b.i.1 + 1 < l.1 ∧ l < b.j := fun l hl ↦
    have hm := b.underpasses_mem l (Finset.mem_of_mem_erase hl)
    have hne : l.1 ≠ b.i.1 + 1 := fun he ↦ Finset.ne_of_mem_erase hl (Fin.ext he)
    ⟨by have : b.i.1 < l.1 := hm.1; omega, hm.2⟩
  have her : b.eraseLeft hij1 = BondIndex.leftInner b.i b.j hij1 (b.underpasses.erase x) hI :=
    BondIndex.ext (by simp) (by simp) (by simp [x])
  rw [her]
  split_ifs with hx
  · have hb : b = BondIndex.slideLeftUnder b.i b.j hij1 (b.underpasses.erase x) hI :=
      BondIndex.ext (by simp) (by simp) (by
        ext y; simp only [BondIndex.slideLeftUnder_underpasses, Finset.mem_insert,
          Finset.mem_erase, x]
        exact ⟨fun hy ↦ by by_cases hyx : y = x; exacts [Or.inl hyx, Or.inr ⟨hyx, hy⟩],
          fun hy ↦ hy.elim (fun hyx ↦ hyx ▸ hx) And.right⟩)
    conv_lhs => rw [hb]
    exact (bondedGen_vertex_slide_left_under b.i b.j hij1 (b.underpasses.erase x) hI).symm
  · have hb : b = BondIndex.slideLeftOver b.i b.j hij1 (b.underpasses.erase x) hI :=
      BondIndex.ext (by simp) (by simp) (by
        ext y; simp only [BondIndex.slideLeftOver_underpasses, Finset.mem_erase, x]
        exact ⟨fun hy ↦ ⟨fun hyx ↦ hx (hyx ▸ hy), hy⟩, And.right⟩)
    conv_lhs => rw [hb]
    exact (bondedGen_vertex_slide_left_over b.i b.j hij1 (b.underpasses.erase x) hI).symm

private lemma bondedGen_step_right {n : ℕ} (b : BondIndex n) (hij1 : b.i.1 + 1 < b.j.1) :
    bondedGen b =
      if ⟨b.j.1 - 1, by have := b.j.2; omega⟩ ∈ b.underpasses then
        bondedSigmaInv ⟨b.j.1 - 1, by have := b.j.2; omega⟩ *
          bondedGen (b.eraseRight hij1) *
          bondedSigma ⟨b.j.1 - 1, by have := b.j.2; omega⟩
      else
        bondedSigma ⟨b.j.1 - 1, by have := b.j.2; omega⟩ *
          bondedGen (b.eraseRight hij1) *
          bondedSigmaInv ⟨b.j.1 - 1, by have := b.j.2; omega⟩ := by
  let x : Fin n := ⟨b.j.1 - 1, by have := b.j.2; omega⟩
  have hI : ∀ l ∈ b.underpasses.erase x, b.i < l ∧ l.1 < b.j.1 - 1 := fun l hl ↦
    have hm := b.underpasses_mem l (Finset.mem_of_mem_erase hl)
    have hne : l.1 ≠ b.j.1 - 1 := fun he ↦ Finset.ne_of_mem_erase hl (Fin.ext he)
    ⟨hm.1, by have : l.1 < b.j.1 := hm.2; omega⟩
  have her : b.eraseRight hij1 = BondIndex.rightInner b.i b.j hij1 (b.underpasses.erase x) hI :=
    BondIndex.ext (by simp) (by simp) (by simp [x])
  rw [her]
  split_ifs with hx
  · have hb : b = BondIndex.slideRightUnder b.i b.j hij1 (b.underpasses.erase x) hI :=
      BondIndex.ext (by simp) (by simp) (by
        ext y; simp only [BondIndex.slideRightUnder_underpasses, Finset.mem_insert,
          Finset.mem_erase, x]
        exact ⟨fun hy ↦ by by_cases hyx : y = x; exacts [Or.inl hyx, Or.inr ⟨hyx, hy⟩],
          fun hy ↦ hy.elim (fun hyx ↦ hyx ▸ hx) And.right⟩)
    conv_lhs => rw [hb]
    exact (bondedGen_vertex_slide_right_under b.i b.j hij1 (b.underpasses.erase x) hI).symm
  · have hb : b = BondIndex.slideRightOver b.i b.j hij1 (b.underpasses.erase x) hI :=
      BondIndex.ext (by simp) (by simp) (by
        ext y; simp only [BondIndex.slideRightOver_underpasses, Finset.mem_erase, x]
        exact ⟨fun hy ↦ ⟨fun hyx ↦ hx (hyx ▸ hy), hy⟩, And.right⟩)
    conv_lhs => rw [hb]
    exact (bondedGen_vertex_slide_right_over b.i b.j hij1 (b.underpasses.erase x) hI).symm

/-- General alternating bond-slide relation with `b₂` passing under `b₁`: for
`b₁.i < b₂.i < b₁.j < b₂.j` with `b₁.j ∈ b₂.underpasses`, `b₂.i ∉ b₁.underpasses`, and
`b₁.underpasses ∩ (b₂.i, b₁.j) ⊆ b₂.underpasses`, `bondedGen b₁` and `bondedGen b₂` commute in
`BondedBraidMonoid n`. -/
theorem bondedGen_comm_slide_under {n : ℕ} (b₁ b₂ : BondIndex n)
    (hir : b₁.i < b₂.i) (hrj : b₂.i < b₁.j) (hjs : b₁.j < b₂.j)
    (hjR : b₁.j ∈ b₂.underpasses) (hrI : b₂.i ∉ b₁.underpasses)
    (hsub : ∀ l ∈ b₁.underpasses, b₂.i < l → l < b₁.j → l ∈ b₂.underpasses) :
    bondedGen b₁ * bondedGen b₂ = bondedGen b₂ * bondedGen b₁ := by
  induction hd : b₁.j.1 - 1 - b₂.i.1 generalizing b₁ b₂ with
  | zero =>
    have hij1 : b₁.i.1 + 1 < b₁.j.1 := by have : b₁.i.1 < b₂.i.1 := hir; omega
    have hij2 : b₂.i.1 + 1 < b₂.j.1 := by have : b₁.j.1 < b₂.j.1 := hjs; omega
    have hr_eq : (⟨b₁.j.1 - 1, by have := b₁.j.2; omega⟩ : Fin n) = b₂.i :=
      Fin.ext (by dsimp; have : b₂.i.1 < b₁.j.1 := hrj; omega)
    have hj_eq : (⟨b₂.i.1 + 1, by have := b₂.j.2; omega⟩ : Fin n) = b₁.j :=
      Fin.ext (by dsimp; have : b₂.i.1 < b₁.j.1 := hrj; omega)
    have hk_eq : (⟨b₁.j.1 - 1, by have := b₁.j.2; omega⟩ : Fin (n - 1)) =
        ⟨b₂.i.1, by have := b₂.j.2; omega⟩ :=
      Fin.ext (by dsimp; have : b₂.i.1 < b₁.j.1 := hrj; omega)
    rw [bondedGen_step_right b₁ hij1, bondedGen_step_left b₂ hij2,
      ite_eq_right (by rwa [hr_eq]), ite_eq_left (by rwa [hj_eq]), hk_eq]
    refine conj_comm_same (bondedSigmaInv_mul_bondedSigma _) ?_
    exact bondedGen_comm_disjoint _ _
      (Fin.lt_def.mpr (by simp; have : b₂.i.1 < b₁.j.1 := hrj; omega))
  | succ m ih =>
    have hij2 : b₂.i.1 + 1 < b₂.j.1 := by have : b₁.j.1 < b₂.j.1 := hjs; omega
    let b₂' := b₂.eraseLeft hij2
    let x : Fin n := ⟨b₂.i.1 + 1, by have := b₂.j.2; omega⟩
    let k : Fin (n - 1) := ⟨b₂.i.1, by have := b₂.j.2; omega⟩
    have hrk : b₁.i.1 < k.1 := hir
    have hks : k.1 + 1 < b₁.j.1 := by dsimp [k]; omega
    have hbi_eq : b₂'.i = x := BondIndex.eraseLeft_i b₂ hij2
    have hbj_eq : b₂'.j = b₂.j := BondIndex.eraseLeft_j b₂ hij2
    have hbu_eq : b₂'.underpasses = b₂.underpasses.erase x :=
      BondIndex.eraseLeft_underpasses b₂ hij2
    have hir' : b₁.i < b₂'.i := by rw [hbi_eq]; exact Fin.lt_def.mpr (by dsimp [x]; omega)
    have hrj' : b₂'.i < b₁.j := by rw [hbi_eq]; exact Fin.lt_def.mpr (by dsimp [x]; omega)
    have hjs' : b₁.j < b₂'.j := by rwa [hbj_eq]
    have hjR' : b₁.j ∈ b₂'.underpasses := by
      rw [hbu_eq, Finset.mem_erase]; exact ⟨fin_ne_of_val_ne (by dsimp [x]; omega), hjR⟩
    have hd' : b₁.j.1 - 1 - b₂'.i.1 = m := by rw [hbi_eq]; dsimp [x]; omega
    rw [bondedGen_step_left b₂ hij2]
    change bondedGen b₁ *
        (if x ∈ b₂.underpasses then bondedSigma k * bondedGen b₂' * bondedSigmaInv k
         else bondedSigmaInv k * bondedGen b₂' * bondedSigma k) =
      (if x ∈ b₂.underpasses then bondedSigma k * bondedGen b₂' * bondedSigmaInv k
       else bondedSigmaInv k * bondedGen b₂' * bondedSigma k) * bondedGen b₁
    split_ifs with hx₂
    · refine comm_conj_transfer (bondedSigmaInv_mul_bondedSigma k)
        (bondedSigma_mul_bondedSigmaInv k) ?_
      by_cases hx₁ : x ∈ b₁.underpasses
      · let b₁' := b₁.unswapMid k hrk hks
        have hsw := bondedSigma_swap_mid k b₁' hrk hks
          (Finset.mem_insert_self _ _) (BondIndex.notMem_unswapMid_succ k b₁ hrk hks)
        rw [BondIndex.swapMid_unswapMid k b₁ hrk hks hrI hx₁] at hsw
        have hconj : bondedSigmaInv k * bondedGen b₁ * bondedSigma k = bondedGen b₁' := by
          rw [mul_assoc, ← hsw, ← mul_assoc, bondedSigmaInv_mul_bondedSigma, one_mul]
        rw [hconj]
        refine ih b₁' b₂' hir' hrj' hjs' hjR'
          (by rw [hbi_eq]; exact BondIndex.notMem_unswapMid_succ k b₁ hrk hks)
          (fun l hl hxl hlj ↦ ?_) hd'
        rw [hbi_eq] at hxl; rw [hbu_eq, Finset.mem_erase]
        simp only [b₁', BondIndex.unswapMid_underpasses, Finset.mem_insert, Finset.mem_erase] at hl
        rcases hl with hl_eq | ⟨hlx, hl₁⟩
        · exfalso; have := congrArg Fin.val hl_eq; dsimp [k] at this
          have : x.1 < l.1 := hxl; dsimp [x] at this; omega
        · exact ⟨hlx, hsub l hl₁
            (Fin.lt_def.mpr (by have : x.1 < l.1 := hxl; dsimp [x] at this; omega)) hlj⟩
      · have hc := commute_inv_local (bondedSigma_comm_mid k b₁ hrk hks (Or.inr ⟨hrI, hx₁⟩))
          (bondedSigma_mul_bondedSigmaInv k) (bondedSigmaInv_mul_bondedSigma k)
        rw [conj_eq_of_comm (bondedSigmaInv_mul_bondedSigma k) hc]
        refine ih b₁ b₂' hir' hrj' hjs' hjR' (hbi_eq ▸ hx₁) (fun l hl hxl hlj ↦ ?_) hd'
        rw [hbi_eq] at hxl; rw [hbu_eq, Finset.mem_erase]
        exact ⟨ne_of_gt hxl,
          hsub l hl (Fin.lt_def.mpr (by have : x.1 < l.1 := hxl; dsimp [x] at this; omega)) hlj⟩
    · have hx₁ : x ∉ b₁.underpasses := fun hm ↦
        hx₂ (hsub x hm (Fin.lt_def.mpr (by dsimp [x]; omega)) (by rwa [← hbi_eq]))
      refine comm_conj_transfer (bondedSigma_mul_bondedSigmaInv k)
        (bondedSigmaInv_mul_bondedSigma k) ?_
      have hc := bondedSigma_comm_mid k b₁ hrk hks (Or.inr ⟨hrI, hx₁⟩)
      rw [conj_eq_of_comm (bondedSigma_mul_bondedSigmaInv k) hc]
      refine ih b₁ b₂' hir' hrj' hjs' hjR' (hbi_eq ▸ hx₁) (fun l hl hxl hlj ↦ ?_) hd'
      rw [hbi_eq] at hxl; rw [hbu_eq, Finset.mem_erase]
      exact ⟨ne_of_gt hxl,
        hsub l hl (Fin.lt_def.mpr (by have : x.1 < l.1 := hxl; dsimp [x] at this; omega)) hlj⟩

/-- Single-underpass alternating bond-slide relation `b_{ij} * b_{rs}^{(j)} = b_{rs}^{(j)} * b_{ij}`
for `i < r < j < s` in `BondedBraidMonoid n`. -/
theorem overpassBond_comm_singleUnderpass {n : ℕ} {i r j s : Fin n}
    (hir : i < r) (hrj : r < j) (hjs : j < s) :
    overpassBond i j (hir.trans hrj) *
        bondedGen ⟨r, s, hrj.trans hjs, {j},
          fun _ hl ↦ Finset.mem_singleton.mp hl ▸ ⟨hrj, hjs⟩⟩ =
      bondedGen ⟨r, s, hrj.trans hjs, {j},
        fun _ hl ↦ Finset.mem_singleton.mp hl ▸ ⟨hrj, hjs⟩⟩ *
        overpassBond i j (hir.trans hrj) := by
  rw [overpassBond_def]
  exact bondedGen_comm_slide_under (.overpass i j (hir.trans hrj))
    ⟨r, s, hrj.trans hjs, {j}, fun _ hl ↦ Finset.mem_singleton.mp hl ▸ ⟨hrj, hjs⟩⟩
    (by simpa using hir) (by simpa using hrj) (by simpa using hjs)
    (by simp) (by simp) (by simp)

/-- Symmetric alternating bond-slide relation with `b₂` passing over `b₁`: for
`b₁.i < b₂.i < b₁.j < b₂.j` with `b₂.i ∈ b₁.underpasses`, `b₁.j ∉ b₂.underpasses`, and
`b₂.underpasses ∩ (b₂.i, b₁.j) ⊆ b₁.underpasses`, `bondedGen b₁` and `bondedGen b₂` commute in
`BondedBraidMonoid n`. -/
theorem bondedGen_comm_slide_over {n : ℕ} (b₁ b₂ : BondIndex n)
    (hir : b₁.i < b₂.i) (hrj : b₂.i < b₁.j) (hjs : b₁.j < b₂.j)
    (hrI : b₂.i ∈ b₁.underpasses) (hjR : b₁.j ∉ b₂.underpasses)
    (hsub : ∀ l ∈ b₂.underpasses, b₂.i < l → l < b₁.j → l ∈ b₁.underpasses) :
    bondedGen b₁ * bondedGen b₂ = bondedGen b₂ * bondedGen b₁ := by
  induction hd : b₁.j.1 - 1 - b₂.i.1 generalizing b₁ b₂ with
  | zero =>
    have hij1 : b₁.i.1 + 1 < b₁.j.1 := by have : b₁.i.1 < b₂.i.1 := hir; omega
    have hij2 : b₂.i.1 + 1 < b₂.j.1 := by have : b₁.j.1 < b₂.j.1 := hjs; omega
    have hr_eq : (⟨b₁.j.1 - 1, by have := b₁.j.2; omega⟩ : Fin n) = b₂.i :=
      Fin.ext (by dsimp; have : b₂.i.1 < b₁.j.1 := hrj; omega)
    have hj_eq : (⟨b₂.i.1 + 1, by have := b₂.j.2; omega⟩ : Fin n) = b₁.j :=
      Fin.ext (by dsimp; have : b₂.i.1 < b₁.j.1 := hrj; omega)
    have hk_eq : (⟨b₁.j.1 - 1, by have := b₁.j.2; omega⟩ : Fin (n - 1)) =
        ⟨b₂.i.1, by have := b₂.j.2; omega⟩ :=
      Fin.ext (by dsimp; have : b₂.i.1 < b₁.j.1 := hrj; omega)
    rw [bondedGen_step_right b₁ hij1, bondedGen_step_left b₂ hij2,
      ite_eq_left (by rwa [hr_eq]), ite_eq_right (by rwa [hj_eq]), hk_eq]
    refine conj_comm_same (bondedSigma_mul_bondedSigmaInv _) ?_
    exact bondedGen_comm_disjoint _ _
      (Fin.lt_def.mpr (by simp; have : b₂.i.1 < b₁.j.1 := hrj; omega))
  | succ m ih =>
    have hij2 : b₂.i.1 + 1 < b₂.j.1 := by have : b₁.j.1 < b₂.j.1 := hjs; omega
    let b₂' := b₂.eraseLeft hij2
    let x : Fin n := ⟨b₂.i.1 + 1, by have := b₂.j.2; omega⟩
    let k : Fin (n - 1) := ⟨b₂.i.1, by have := b₂.j.2; omega⟩
    have hrk : b₁.i.1 < k.1 := hir
    have hks : k.1 + 1 < b₁.j.1 := by dsimp [k]; omega
    have hbi_eq : b₂'.i = x := BondIndex.eraseLeft_i b₂ hij2
    have hbj_eq : b₂'.j = b₂.j := BondIndex.eraseLeft_j b₂ hij2
    have hbu_eq : b₂'.underpasses = b₂.underpasses.erase x :=
      BondIndex.eraseLeft_underpasses b₂ hij2
    have hir' : b₁.i < b₂'.i := by rw [hbi_eq]; exact Fin.lt_def.mpr (by dsimp [x]; omega)
    have hrj' : b₂'.i < b₁.j := by rw [hbi_eq]; exact Fin.lt_def.mpr (by dsimp [x]; omega)
    have hjs' : b₁.j < b₂'.j := by rwa [hbj_eq]
    have hjR' : b₁.j ∉ b₂'.underpasses := by
      rw [hbu_eq]; exact fun hm ↦ hjR (Finset.mem_of_mem_erase hm)
    have hd' : b₁.j.1 - 1 - b₂'.i.1 = m := by rw [hbi_eq]; dsimp [x]; omega
    rw [bondedGen_step_left b₂ hij2]
    change bondedGen b₁ *
        (if x ∈ b₂.underpasses then bondedSigma k * bondedGen b₂' * bondedSigmaInv k
         else bondedSigmaInv k * bondedGen b₂' * bondedSigma k) =
      (if x ∈ b₂.underpasses then bondedSigma k * bondedGen b₂' * bondedSigmaInv k
       else bondedSigmaInv k * bondedGen b₂' * bondedSigma k) * bondedGen b₁
    split_ifs with hx₂
    · have hx₁ : x ∈ b₁.underpasses :=
        hsub x hx₂ (Fin.lt_def.mpr (by dsimp [x]; omega)) (by rwa [← hbi_eq])
      refine comm_conj_transfer (bondedSigmaInv_mul_bondedSigma k)
        (bondedSigma_mul_bondedSigmaInv k) ?_
      have hc := commute_inv_local (bondedSigma_comm_mid k b₁ hrk hks (Or.inl ⟨hrI, hx₁⟩))
        (bondedSigma_mul_bondedSigmaInv k) (bondedSigmaInv_mul_bondedSigma k)
      rw [conj_eq_of_comm (bondedSigmaInv_mul_bondedSigma k) hc]
      refine ih b₁ b₂' hir' hrj' hjs' (hbi_eq ▸ hx₁) hjR' (fun l hl hxl hlj ↦ ?_) hd'
      rw [hbi_eq] at hxl; rw [hbu_eq] at hl
      exact hsub l (Finset.mem_of_mem_erase hl)
        (Fin.lt_def.mpr (by have : x.1 < l.1 := hxl; dsimp [x] at this; omega)) hlj
    · refine comm_conj_transfer (bondedSigma_mul_bondedSigmaInv k)
        (bondedSigmaInv_mul_bondedSigma k) ?_
      by_cases hx₁ : x ∈ b₁.underpasses
      · have hc := bondedSigma_comm_mid k b₁ hrk hks (Or.inl ⟨hrI, hx₁⟩)
        rw [conj_eq_of_comm (bondedSigma_mul_bondedSigmaInv k) hc]
        refine ih b₁ b₂' hir' hrj' hjs' (hbi_eq ▸ hx₁) hjR' (fun l hl hxl hlj ↦ ?_) hd'
        rw [hbi_eq] at hxl; rw [hbu_eq] at hl
        exact hsub l (Finset.mem_of_mem_erase hl)
          (Fin.lt_def.mpr (by have : x.1 < l.1 := hxl; dsimp [x] at this; omega)) hlj
      · let b₁' := b₁.swapMid k hrk hks
        have hconj : bondedSigma k * bondedGen b₁ * bondedSigmaInv k = bondedGen b₁' := by
          rw [bondedSigma_swap_mid k b₁ hrk hks hrI hx₁, mul_assoc,
            bondedSigma_mul_bondedSigmaInv, mul_one]
        rw [hconj]
        refine ih b₁' b₂' (by simpa [b₁'] using hir') (by simpa [b₁'] using hrj')
          (by simpa [b₁'] using hjs') (by rw [hbi_eq]; simp [b₁', x, k])
          (by simpa [b₁'] using hjR') (fun l hl hxl hlj ↦ ?_) (by simpa [b₁'] using hd')
        rw [hbi_eq] at hxl; rw [hbu_eq] at hl; simp only [b₁', BondIndex.swapMid_j] at hlj
        have hl₂ := Finset.mem_of_mem_erase hl
        have hlr : b₂.i < l := Fin.lt_def.mpr (by have : x.1 < l.1 := hxl; dsimp [x] at this; omega)
        simp only [b₁', BondIndex.swapMid_underpasses, Finset.mem_insert, Finset.mem_erase]
        exact Or.inr ⟨ne_of_gt hlr, hsub l hl₂ hlr hlj⟩

end AlternatingBondSlides

/-! ### 4. Counterexample to Literal `|i - j| > 2` in `\label{oBB}` (`n = 4`) -/

section OverpassLiteralCounterexample

/-- Defining relations of the uniform overpass presentation with the literal `|i - j| > 2`
(`i.1 + 3 ≤ j.1 ∨ j.1 + 3 ≤ i.1`) bound printed in Relation 1 of `\label{oBB}`. -/
inductive OverpassLiteralRel (n : ℕ) :
    FreeMonoid (OverpassBondedGen n) → FreeMonoid (OverpassBondedGen n) → Prop
  | sigma_mul_inv (k : Fin (n - 1)) :
      OverpassLiteralRel n (.of (.sigma k) * .of (.sigmaInv k)) 1
  | inv_mul_sigma (k : Fin (n - 1)) :
      OverpassLiteralRel n (.of (.sigmaInv k) * .of (.sigma k)) 1
  | braid_comm {i j : Fin (n - 1)} (h : i.1 + 3 ≤ j.1 ∨ j.1 + 3 ≤ i.1) :
      OverpassLiteralRel n (.of (.sigma i) * .of (.sigma j)) (.of (.sigma j) * .of (.sigma i))
  | braid_adj (i : ℕ) (hi : i + 1 < n - 1) :
      OverpassLiteralRel n
        (.of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩))
        (.of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩))
  | bond_comm (p q : StrandPair n)
      (h : p.1.2 < q.1.1 ∨ (p.1.1 < q.1.1 ∧ q.1.2 < p.1.2)) :
      OverpassLiteralRel n (.of (.bond p) * .of (.bond q)) (.of (.bond q) * .of (.bond p))
  | vertex_slide_left (i j : Fin n) (hij : i.1 + 1 < j.1) :
      OverpassLiteralRel n
        (.of (.sigmaInv ⟨i.1, by have := j.2; omega⟩) *
          .of (.bond (.leftInner i j hij)) *
          .of (.sigma ⟨i.1, by have := j.2; omega⟩))
        (.of (.bond (.ofAddOneLt i j hij)))
  | vertex_slide_right (i j : Fin n) (hij : i.1 + 1 < j.1) :
      OverpassLiteralRel n
        (.of (.sigma ⟨j.1 - 1, by have := j.2; omega⟩) *
          .of (.bond (.rightInner i j hij)) *
          .of (.sigmaInv ⟨j.1 - 1, by have := j.2; omega⟩))
        (.of (.bond (.ofAddOneLt i j hij)))
  | bond_flype (i : Fin (n - 1)) :
      OverpassLiteralRel n (.of (.sigma i) * .of (.bond (.tight i)))
        (.of (.bond (.tight i)) * .of (.sigma i))
  | sigma_bond_comm (i : Fin (n - 1)) (p : StrandPair n)
      (h : i.1 + 1 ≠ p.1.1.1 ∧ i.1 ≠ p.1.1.1 ∧ i.1 + 1 ≠ p.1.2.1 ∧ i.1 ≠ p.1.2.1) :
      OverpassLiteralRel n (.of (.sigma i) * .of (.bond p)) (.of (.bond p) * .of (.sigma i))
  | tight_slide_left (i : ℕ) (hi : i + 1 < n - 1) :
      OverpassLiteralRel n
        (.of (.bond (.tight ⟨i, by omega⟩)) * .of (.sigma ⟨i + 1, hi⟩) *
          .of (.sigma ⟨i, by omega⟩))
        (.of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩) *
          .of (.bond (.tight ⟨i + 1, hi⟩)))
  | tight_slide_right (i : ℕ) (hi : i + 1 < n - 1) :
      OverpassLiteralRel n
        (.of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩) *
          .of (.bond (.tight ⟨i, by omega⟩)))
        (.of (.bond (.tight ⟨i + 1, hi⟩)) * .of (.sigma ⟨i, by omega⟩) *
          .of (.sigma ⟨i + 1, hi⟩))

/-- Presented monoid defined by `OverpassLiteralRel n` (with literal `|i - j| > 2` in Relation 1).
-/
abbrev OverpassLiteralMonoid (n : ℕ) : Type := PresentedMonoid (OverpassLiteralRel n)

/-- Positive crossing generator `σ k` in `OverpassLiteralMonoid n`. -/
def overpassLiteralSigma {n : ℕ} (k : Fin (n - 1)) : OverpassLiteralMonoid n :=
  PresentedMonoid.of (OverpassLiteralRel n) (.sigma k)

/-- Inverse crossing generator `σ k⁻¹` in `OverpassLiteralMonoid n`. -/
def overpassLiteralSigmaInv {n : ℕ} (k : Fin (n - 1)) : OverpassLiteralMonoid n :=
  PresentedMonoid.of (OverpassLiteralRel n) (.sigmaInv k)

/-- Uniform overpass bond generator `b_{ij}` in `OverpassLiteralMonoid n`. -/
def overpassLiteralBond {n : ℕ} (p : StrandPair n) : OverpassLiteralMonoid n :=
  PresentedMonoid.of (OverpassLiteralRel n) (.bond p)

private def literalPermGen4 (k : Fin 3) : Equiv.Perm (Fin 3) :=
  if k.1 = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

private lemma literalPermGen4_mul_self (k : Fin 3) : literalPermGen4 k * literalPermGen4 k = 1 := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl]; decide
  · rw [show (⟨0 + 1, hk⟩ : Fin 3) = 1 from rfl]; decide
  · rw [show (⟨0 + 1 + 1, hk⟩ : Fin 3) = 2 from rfl]; decide
  · omega

/-- Monoid homomorphism `OverpassLiteralMonoid 4 →* Equiv.Perm (Fin 3)` sending `σ_0 ↦ swap 0 1`,
`σ_1, σ_2 ↦ swap 1 2`, and every bond generator to `1`. -/
def overpassLiteralToPerm4 : OverpassLiteralMonoid 4 →* Equiv.Perm (Fin 3) :=
  PresentedMonoid.lift (fun g ↦ match g with
    | .sigma k => literalPermGen4 k
    | .sigmaInv k => literalPermGen4 k
    | .bond _ => 1) <| by
    intro x y hrel
    cases hrel with
    | sigma_mul_inv k =>
        simp only [map_mul, map_one, FreeMonoid.lift_eval_of]; exact literalPermGen4_mul_self k
    | inv_mul_sigma k =>
        simp only [map_mul, map_one, FreeMonoid.lift_eval_of]; exact literalPermGen4_mul_self k
    | @braid_comm i j h => exfalso; have := i.2; have := j.2; omega
    | braid_adj i hi =>
        simp only [map_mul, FreeMonoid.lift_eval_of]
        rcases i with _ | _ | i
        · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, show (⟨0 + 1, hi⟩ : Fin 3) = 1 from rfl]
          decide
        · rw [show (⟨0 + 1, _⟩ : Fin 3) = 1 from rfl, show (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 from rfl]
          decide
        · omega
    | bond_comm => simp
    | vertex_slide_left =>
        simp only [map_mul, FreeMonoid.lift_eval_of, mul_one]; exact literalPermGen4_mul_self _
    | vertex_slide_right =>
        simp only [map_mul, FreeMonoid.lift_eval_of, mul_one]; exact literalPermGen4_mul_self _
    | bond_flype => simp
    | sigma_bond_comm => simp
    | tight_slide_left => simp
    | tight_slide_right => simp

/-- In `OverpassLiteralMonoid 4` (with literal `|i - j| > 2`), `σ_0` and `σ_2` fail to commute. -/
theorem overpassLiteralSigma_zero_mul_two_ne :
    overpassLiteralSigma (n := 4) ⟨0, by decide⟩ * overpassLiteralSigma ⟨2, by decide⟩ ≠
      overpassLiteralSigma ⟨2, by decide⟩ * overpassLiteralSigma ⟨0, by decide⟩ := by
  intro h
  have hp := congrArg (fun w ↦ overpassLiteralToPerm4 w 0) h
  simp only [overpassLiteralToPerm4, overpassLiteralSigma, literalPermGen4, map_mul,
    PresentedMonoid.lift_of] at hp
  exact absurd hp (by decide)

/-- There is no monoid homomorphism `BondedBraidMonoid 4 →* OverpassLiteralMonoid 4` preserving the
elementary braid generators `σ_k`. -/
theorem not_exists_bonded_to_overpassLiteral_four :
    ¬ ∃ φ : BondedBraidMonoid 4 →* OverpassLiteralMonoid 4,
      ∀ k, φ (bondedSigma k) = overpassLiteralSigma k := by
  rintro ⟨φ, hφ⟩
  have hc : bondedSigma (n := 4) ⟨0, by decide⟩ * bondedSigma ⟨2, by decide⟩ =
      bondedSigma ⟨2, by decide⟩ * bondedSigma ⟨0, by decide⟩ :=
    bondedSigma_comm (Or.inl (by decide))
  have himg := congrArg φ hc
  simp only [map_mul, hφ] at himg
  exact overpassLiteralSigma_zero_mul_two_ne himg

end OverpassLiteralCounterexample

end Papers.arxiv_2609_35340
