module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Girard, Alain Plagne, "The
   Davenport constant of low-dimensional boxes", arXiv:2610.16562,
   https://arxiv.org/abs/2610.16562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ZeroSum.Steinitz
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2610_16562.LeastNonDivPrime

/-!
# Square Symmetries, Analogous $2 \times 3$ Matrices, and Minor-Sum Maximization

Dihedral symmetries of $\llbracket -m, m \rrbracket^2$, planar sequence equivalence up to square
symmetries and reordering, $2 \times 3$ integer matrix classes $\mathcal{C}$,
$\mathcal{M}^{\ast}_{2,3}(\llbracket -m, m \rrbracket^2)$, and $\mathcal{C}'$, analogous matrices,
and maximization and extremal classification of $\sum_{i=1}^3 |\det A_i|$ over $\mathcal{C}'$ from
Section 3 of Girard and Plagne (`arXiv:2610.16562v1`).

## Main declarations

- `squareReflectX`, `squareSwapXY`, `signedPerm2D`, `squareSymmetrySubgroup`, `IsSquareSymmetry`,
  `isSquareSymmetry_iff`, `card_squareSymmetrySubgroup`, `IsSquareSymmetry.bijOn_intSymmBox`
- `SeqEquivUpToSquareSymm`, `eraseCol2x3`, `cramerVec2x3`, `minorGcd2x3`, `minorAbsSum2x3`,
  `primMinorMatrices2x3`, `signPatternMatrices2x3`, `signPatternPrimMatrices2x3`, `AreAnalogous2x3`,
  `coe_minorAbsSum2x3_eq_of_mem_signPatternMatrices2x3`
- `extremalMatrix2x3`, `minorAbsSum2x3_le_of_mem_signPatternPrimMatrices2x3`,
  `sSup_minorAbsSum2x3_signPatternPrimMatrices2x3`, `entry_zero_zero_eq_of_maximizer`,
  `entry_one_zero_eq_of_maximizer`, `cexMatrix2x3`, `cexMatrix2x3_mem_and_minorAbsSum2x3`,
  `cexMatrix2x3_three_counterexample`, `entries_eq_neg_of_maximizer_of_pos_det`,
  `maximizer_signPatternPrimMatrices2x3_dichotomy`

## Source correspondence

Cites `Davenport_low_dim_boxes.tex`:
- Square symmetries and sequence equivalence (lines 374, 410–413): `squareReflectX`, `squareSwapXY`,
  `squareSymmetrySubgroup`, `IsSquareSymmetry`, `isSquareSymmetry_iff`,
  `card_squareSymmetrySubgroup`, `SeqEquivUpToSquareSymm`.
- Matrix classes, analogies, and `\label{defdef}` (lines 393–414, 489–497, 603–635): `eraseCol2x3`,
  `minorGcd2x3`, `minorAbsSum2x3`, `primMinorMatrices2x3`, `signPatternMatrices2x3`,
  `signPatternPrimMatrices2x3`, `AreAnalogous2x3`,
  `coe_minorAbsSum2x3_eq_of_mem_signPatternMatrices2x3`.
- `\label{lelemme1}`, and final maximization
  (lines 636–826): `minorAbsSum2x3_le_of_entry_zero_zero_le`, `entry_zero_zero_eq_of_maximizer`,
  `minorAbsSum2x3_le_of_entry_one_zero_le`, `entry_one_zero_eq_of_maximizer`,
  `minorAbsSum2x3_le_of_add_entries_ge_of_nonneg_det`,
  `minorAbsSum2x3_le_of_mem_signPatternPrimMatrices2x3`,
  `sSup_minorAbsSum2x3_signPatternPrimMatrices2x3`, `cexMatrix2x3`,
  `cexMatrix2x3_mem_and_minorAbsSum2x3`, `cexMatrix2x3_three_counterexample`,
  `entries_eq_neg_of_maximizer_of_pos_det`, `maximizer_signPatternPrimMatrices2x3_dichotomy`.

## Formalization Notes

In `Davenport_low_dim_boxes.tex`, lines 612–620 introduce $M \in \mathcal{C}'$ solely as a matrix
maximizing $\sum_{i=1}^3 |\det A_i|$ over $\mathcal{C}'$, and `\label{lelemme3}` (lines 752–788)
states $y_1 = z_2 = -m$, noting on line 787 that the case $a_{2,3} a_{1,2} - a_{1,3} a_{2,2} \le 0$
proceeds in the same way. On all of $\mathcal{C}'$, there is a statement discrepancy in that
negative-minor branch: for every $m \ge 3$, `cexMatrix2x3 m` with rows $(m, -(m - 1), m)$ and
$(m, m, -(m - q(m)))$ belongs to $\mathcal{C}'$ and achieves the maximum $4m^2 - q(m)$ while
$y_1 = -(m - 1) \ne -m$ and $z_2 = -(m - q(m)) \ne -m$ (for $m = 3$, minor sum
$34 = 4 \cdot 3^2 - 2$; see `cexMatrix2x3_mem_and_minorAbsSum2x3` and
`cexMatrix2x3_three_counterexample`). Whenever $M \in \mathcal{C}'$ arises from a zero-sum
sequence via `\label{lelele6}`, strict sign-uniformity of the Cramer kernel vector forces
$\det M_1 = y_1 z_2 - z_1 y_2 > 0$, under which $y_1 = z_2 = -m$ holds and $M$ is analogous to
`extremalMatrix2x3 m` (`entries_eq_neg_of_maximizer_of_pos_det`), leaving `\label{th1}` unaffected;
over all of $\mathcal{C}'$, the unconditional maximum remains $4m^2 - q(m)$
(`maximizer_signPatternPrimMatrices2x3_dichotomy`).
-/

@[expose] public section

namespace Papers.arxiv_2610_16562

open PaperLib

/-! ### Eight Symmetries of the Square and Sequence Equivalence -/

/-- Reflection across the vertical axis $\varphi : (x, y) \mapsto (-x, y)$ on `Fin 2 → ℤ`. -/
def squareReflectX : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) where
  toFun v := ![-v 0, v 1]
  invFun v := ![-v 0, v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]

theorem squareReflectX_def (v : Fin 2 → ℤ) : squareReflectX v = ![-v 0, v 1] := rfl
@[simp, grind =] theorem squareReflectX_apply_zero (v : Fin 2 → ℤ) : squareReflectX v 0 = -v 0 :=
  rfl
@[simp, grind =] theorem squareReflectX_apply_one (v : Fin 2 → ℤ) : squareReflectX v 1 = v 1 := rfl
@[simp, grind =] theorem squareReflectX_symm : squareReflectX.symm = squareReflectX := rfl

/-- Coordinate transposition $\psi : (x, y) \mapsto (y, x)$ on `Fin 2 → ℤ`. -/
def squareSwapXY : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp

theorem squareSwapXY_def (v : Fin 2 → ℤ) : squareSwapXY v = ![v 1, v 0] := rfl
@[simp, grind =] theorem squareSwapXY_apply_zero (v : Fin 2 → ℤ) : squareSwapXY v 0 = v 1 := rfl
@[simp, grind =] theorem squareSwapXY_apply_one (v : Fin 2 → ℤ) : squareSwapXY v 1 = v 0 := rfl
@[simp, grind =] theorem squareSwapXY_symm : squareSwapXY.symm = squareSwapXY := rfl

/-- Signed coordinate permutation `(σ, ε)` acting on `Fin 2 → ℤ` by `v i ↦ (ε i : ℤ) * v (σ i)`. -/
def signedPerm2D (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Units ℤ) : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) where
  toFun v i := (ε i : ℤ) * v (σ i)
  invFun v i := (((ε (σ.symm i))⁻¹ : Units ℤ) : ℤ) * v (σ.symm i)
  left_inv v := by
    ext i; simp only [Equiv.apply_symm_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  right_inv v := by
    ext i; simp only [Equiv.symm_apply_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  map_add' u v := by ext i; simp [mul_add]

theorem signedPerm2D_def (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Units ℤ) (v : Fin 2 → ℤ)
    (i : Fin 2) : signedPerm2D σ ε v i = (ε i : ℤ) * v (σ i) := rfl
@[simp, grind =] theorem signedPerm2D_apply (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Units ℤ)
    (v : Fin 2 → ℤ) (i : Fin 2) : signedPerm2D σ ε v i = (ε i : ℤ) * v (σ i) := rfl

/-- Dihedral symmetry subgroup of `(Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)` generated by `squareReflectX` and
`squareSwapXY`. -/
def squareSymmetrySubgroup : AddSubgroup ((Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) :=
  AddSubgroup.closure {squareReflectX, squareSwapXY}

theorem squareSymmetrySubgroup_def :
    squareSymmetrySubgroup = AddSubgroup.closure {squareReflectX, squareSwapXY} := rfl

/-- Predicate asserting that `g` belongs to the eight-element symmetry subgroup of the square. -/
def IsSquareSymmetry (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) : Prop := g ∈ squareSymmetrySubgroup

theorem isSquareSymmetry_def (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) :
    IsSquareSymmetry g ↔ g ∈ squareSymmetrySubgroup := Iff.rfl
@[simp, grind =] theorem mem_squareSymmetrySubgroup_iff {g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)} :
    g ∈ squareSymmetrySubgroup ↔ IsSquareSymmetry g := Iff.rfl
theorem isSquareSymmetry_squareReflectX : IsSquareSymmetry squareReflectX :=
  AddSubgroup.subset_closure (by simp)
theorem isSquareSymmetry_squareSwapXY : IsSquareSymmetry squareSwapXY :=
  AddSubgroup.subset_closure (by simp)
theorem IsSquareSymmetry.refl : IsSquareSymmetry (AddEquiv.refl (Fin 2 → ℤ)) :=
  squareSymmetrySubgroup.zero_mem
theorem IsSquareSymmetry.symm {g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)} (hg : IsSquareSymmetry g) :
    IsSquareSymmetry g.symm := squareSymmetrySubgroup.neg_mem hg
theorem IsSquareSymmetry.trans {g₁ g₂ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)}
    (h₁ : IsSquareSymmetry g₁) (h₂ : IsSquareSymmetry g₂) : IsSquareSymmetry (g₁.trans g₂) :=
  squareSymmetrySubgroup.add_mem h₂ h₁
private lemma perm_fin_two_cases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide

private lemma isSquareSymmetry_signedPerm2D (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Units ℤ) :
    IsSquareSymmetry (signedPerm2D σ ε) := by
  let reflectY : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := squareSwapXY + squareReflectX + squareSwapXY
  have hrefY : IsSquareSymmetry reflectY := squareSymmetrySubgroup.add_mem
    (squareSymmetrySubgroup.add_mem isSquareSymmetry_squareSwapXY isSquareSymmetry_squareReflectX)
    isSquareSymmetry_squareSwapXY
  have hite (p : Prop) [Decidable p] {x : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)} (hx : IsSquareSymmetry x) :
      IsSquareSymmetry (if p then 0 else x) := by
    split_ifs
    · exact squareSymmetrySubgroup.zero_mem
    · exact hx
  have heq : signedPerm2D σ ε = (if ε 1 = 1 then 0 else reflectY) +
      (if ε 0 = 1 then 0 else squareReflectX) + (if σ = 1 then 0 else squareSwapXY) := by
    ext v i; rcases perm_fin_two_cases σ with rfl | rfl <;>
      rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
      fin_cases i <;> simp [reflectY, h0, h1, AddAut.add_apply]
  exact heq ▸ squareSymmetrySubgroup.add_mem
    (squareSymmetrySubgroup.add_mem (hite _ hrefY) (hite _ isSquareSymmetry_squareReflectX))
    (hite _ isSquareSymmetry_squareSwapXY)

/-- Characterization of square symmetries as signed coordinate permutations of `Fin 2 → ℤ`. -/
theorem isSquareSymmetry_iff (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) : IsSquareSymmetry g ↔
    ∃ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Units ℤ), ∀ v i, g v i = (ε i : ℤ) * v (σ i) := by
  refine ⟨fun hg ↦ ?_, fun ⟨σ, ε, h⟩ ↦
    (show g = signedPerm2D σ ε by ext v i; exact h v i) ▸ isSquareSymmetry_signedPerm2D σ ε⟩
  let H : AddSubgroup ((Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) :=
    { carrier := {f | ∃ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Units ℤ),
        ∀ v i, f v i = (ε i : ℤ) * v (σ i)}
      zero_mem' := ⟨1, fun _ ↦ 1, fun v i ↦ by simp⟩
      add_mem' := fun ⟨σ₁, ε₁, h₁⟩ ⟨σ₂, ε₂, h₂⟩ ↦ ⟨σ₂ * σ₁, fun i ↦ ε₁ i * ε₂ (σ₁ i),
        fun v i ↦ by simp [AddAut.add_apply, h₁, h₂, mul_assoc]⟩
      neg_mem' := fun {f} ⟨σ, ε, h⟩ ↦ ⟨σ.symm, fun i ↦ (ε (σ.symm i))⁻¹, fun v i ↦ by
        rw [AddAut.neg_apply, show f = signedPerm2D σ ε by ext w j; exact h w j]; rfl⟩ }
  have hle : squareSymmetrySubgroup ≤ H := by
    rw [squareSymmetrySubgroup_def, AddSubgroup.closure_le]; rintro f (rfl | rfl)
    · exact ⟨1, ![-1, 1], fun v i ↦ by fin_cases i <;> simp⟩
    · exact ⟨Equiv.swap 0 1, ![1, 1], fun v i ↦ by fin_cases i <;> simp⟩
  exact hle hg

theorem IsSquareSymmetry.neg : IsSquareSymmetry (AddEquiv.neg (Fin 2 → ℤ)) :=
  (isSquareSymmetry_iff _).mpr ⟨1, ![-1, -1], fun v i ↦ by fin_cases i <;> simp⟩
private lemma signedPerm2D_injective :
    Function.Injective (fun p : Equiv.Perm (Fin 2) × (Fin 2 → Units ℤ) ↦ signedPerm2D p.1 p.2) := by
  rintro ⟨σ₁, ε₁⟩ ⟨σ₂, ε₂⟩ heq; let w : Fin 2 → ℤ := ![1, 2]
  have hw_ne : ∀ k : Fin 2, w k ≠ 0 := fun k ↦ by fin_cases k <;> decide
  have hw_inj : Function.Injective (fun k : Fin 2 ↦ (w k).natAbs) := by decide
  have hσ : σ₁ = σ₂ := Equiv.ext fun i ↦ hw_inj <| by
    have hi := congrArg Int.natAbs (congrFun (DFunLike.congr_fun heq w) i)
    simpa [signedPerm2D_apply, Int.natAbs_mul, Int.natAbs_of_isUnit (ε₁ i).isUnit,
      Int.natAbs_of_isUnit (ε₂ i).isUnit] using hi
  subst hσ; exact Prod.ext rfl (funext fun i ↦ Units.ext
    (mul_right_cancel₀ (hw_ne (σ₁ i)) (congrFun (DFunLike.congr_fun heq w) i)))

/-- The subgroup of symmetries of the square has exact cardinality `8`. -/
theorem card_squareSymmetrySubgroup : Nat.card squareSymmetrySubgroup = 8 := by
  let eB : Bool ≃ Units ℤ :=
    { toFun := fun b ↦ if b then 1 else -1
      invFun := fun u ↦ decide (u = 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide }
  let eP : (Equiv.Perm (Fin 2) × (Fin 2 → Bool)) ≃ (Equiv.Perm (Fin 2) × (Fin 2 → Units ℤ)) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) eB)
  have hbij : Function.Bijective (fun p : Equiv.Perm (Fin 2) × (Fin 2 → Units ℤ) ↦
      (⟨signedPerm2D p.1 p.2, isSquareSymmetry_signedPerm2D p.1 p.2⟩ : squareSymmetrySubgroup)) :=
    ⟨fun _ _ h ↦ signedPerm2D_injective (Subtype.ext_iff.mp h), fun ⟨g, hg⟩ ↦
      let ⟨σ, ε, h⟩ := (isSquareSymmetry_iff g).mp hg
      ⟨(σ, ε), Subtype.ext (by ext v i; exact (h v i).symm)⟩⟩
  rw [← Nat.card_congr (eP.trans (Equiv.ofBijective _ hbij)), Nat.card_eq_fintype_card]; decide

theorem IsSquareSymmetry.mem_intSymmBox_iff {g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)}
    (hg : IsSquareSymmetry g) {m : ℕ} {v : Fin 2 → ℤ} :
    g v ∈ Set.intSymmBox 2 m ↔ v ∈ Set.intSymmBox 2 m := by
  have hfwd {f : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)} (hf : IsSquareSymmetry f) {w : Fin 2 → ℤ}
      (hw : w ∈ Set.intSymmBox 2 m) : f w ∈ Set.intSymmBox 2 m := fun j ↦ by
    obtain ⟨σ, ε, hf_eq⟩ := (isSquareSymmetry_iff f).mp hf; obtain ⟨_, _⟩ := hw (σ j)
    rw [hf_eq w j]; rcases Int.units_eq_one_or (ε j) with hε | hε <;> rw [hε] <;> simp <;> omega
  exact ⟨fun hgv ↦ by simpa using hfwd hg.symm hgv, hfwd hg⟩
theorem IsSquareSymmetry.image_intSymmBox {g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)}
    (hg : IsSquareSymmetry g) (m : ℕ) : g '' Set.intSymmBox 2 m = Set.intSymmBox 2 m :=
  Set.ext fun v ↦ ⟨by rintro ⟨u, hu, rfl⟩; exact (hg.mem_intSymmBox_iff).mpr hu,
    fun hv ↦ ⟨g.symm v, (hg.symm.mem_intSymmBox_iff).mpr hv, g.apply_symm_apply v⟩⟩

/-- Every symmetry of the square restricts to a bijection from `Set.intSymmBox 2 m` onto itself. -/
theorem IsSquareSymmetry.bijOn_intSymmBox {g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)}
    (hg : IsSquareSymmetry g) (m : ℕ) : Set.BijOn g (Set.intSymmBox 2 m) (Set.intSymmBox 2 m) :=
  ⟨fun _ hv ↦ (hg.mem_intSymmBox_iff).mpr hv, g.injective.injOn,
    (hg.image_intSymmBox m).symm.subset⟩

/-- Equivalence of planar sequences up to a symmetry of the square and reordering of terms. -/
def SeqEquivUpToSquareSymm {ℓ₁ ℓ₂ : ℕ} (S₁ : Fin ℓ₁ → Fin 2 → ℤ)
    (S₂ : Fin ℓ₂ → Fin 2 → ℤ) : Prop :=
  ∃ (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (π : Equiv.Perm (Fin ℓ₁)) (hℓ : ℓ₁ = ℓ₂),
    IsSquareSymmetry g ∧ ∀ i : Fin ℓ₁, S₂ (hℓ ▸ π i) = g (S₁ i)

theorem seqEquivUpToSquareSymm_def {ℓ₁ ℓ₂ : ℕ} (S₁ : Fin ℓ₁ → Fin 2 → ℤ)
    (S₂ : Fin ℓ₂ → Fin 2 → ℤ) : SeqEquivUpToSquareSymm S₁ S₂ ↔
      ∃ (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (π : Equiv.Perm (Fin ℓ₁)) (hℓ : ℓ₁ = ℓ₂),
        IsSquareSymmetry g ∧ ∀ i : Fin ℓ₁, S₂ (hℓ ▸ π i) = g (S₁ i) := Iff.rfl
theorem seqEquivUpToSquareSymm_iff_equiv {ℓ₁ ℓ₂ : ℕ} {S₁ : Fin ℓ₁ → Fin 2 → ℤ}
    {S₂ : Fin ℓ₂ → Fin 2 → ℤ} : SeqEquivUpToSquareSymm S₁ S₂ ↔
      ∃ (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (e : Fin ℓ₁ ≃ Fin ℓ₂),
        IsSquareSymmetry g ∧ ∀ i : Fin ℓ₁, S₂ (e i) = g (S₁ i) := by
  refine ⟨by rintro ⟨g, π, rfl, hg, h⟩; exact ⟨g, π, hg, h⟩, fun ⟨g, e, hg, h⟩ ↦ ?_⟩
  have hℓ : ℓ₁ = ℓ₂ := by simpa using Fintype.card_congr e
  subst hℓ; exact ⟨g, e, rfl, hg, h⟩
theorem SeqEquivUpToSquareSymm.length_eq {ℓ₁ ℓ₂ : ℕ} {S₁ : Fin ℓ₁ → Fin 2 → ℤ}
    {S₂ : Fin ℓ₂ → Fin 2 → ℤ} (h : SeqEquivUpToSquareSymm S₁ S₂) : ℓ₁ = ℓ₂ :=
  let ⟨_, _, hℓ, _, _⟩ := h; hℓ
@[refl] theorem SeqEquivUpToSquareSymm.refl {ℓ : ℕ} (S : Fin ℓ → Fin 2 → ℤ) :
    SeqEquivUpToSquareSymm S S :=
  seqEquivUpToSquareSymm_iff_equiv.mpr ⟨AddEquiv.refl _, Equiv.refl _, IsSquareSymmetry.refl,
    fun _ ↦ rfl⟩
@[symm] theorem SeqEquivUpToSquareSymm.symm {ℓ₁ ℓ₂ : ℕ} {S₁ : Fin ℓ₁ → Fin 2 → ℤ}
    {S₂ : Fin ℓ₂ → Fin 2 → ℤ} (h : SeqEquivUpToSquareSymm S₁ S₂) :
    SeqEquivUpToSquareSymm S₂ S₁ := by
  obtain ⟨g, e, hg, he⟩ := seqEquivUpToSquareSymm_iff_equiv.mp h
  exact seqEquivUpToSquareSymm_iff_equiv.mpr ⟨g.symm, e.symm, hg.symm,
    fun j ↦ by simpa using (congrArg g.symm (he (e.symm j))).symm⟩
@[trans] theorem SeqEquivUpToSquareSymm.trans {ℓ₁ ℓ₂ ℓ₃ : ℕ} {S₁ : Fin ℓ₁ → Fin 2 → ℤ}
    {S₂ : Fin ℓ₂ → Fin 2 → ℤ} {S₃ : Fin ℓ₃ → Fin 2 → ℤ}
    (h₁₂ : SeqEquivUpToSquareSymm S₁ S₂) (h₂₃ : SeqEquivUpToSquareSymm S₂ S₃) :
    SeqEquivUpToSquareSymm S₁ S₃ := by
  obtain ⟨g₁, e₁, hg₁, he₁⟩ := seqEquivUpToSquareSymm_iff_equiv.mp h₁₂
  obtain ⟨g₂, e₂, hg₂, he₂⟩ := seqEquivUpToSquareSymm_iff_equiv.mp h₂₃
  exact seqEquivUpToSquareSymm_iff_equiv.mpr
    ⟨g₁.trans g₂, e₁.trans e₂, hg₁.trans hg₂, fun i ↦ by simp [he₂ (e₁ i), he₁ i]⟩
theorem SeqEquivUpToSquareSymm.range_subset_intSymmBox_iff {ℓ₁ ℓ₂ m : ℕ}
    {S₁ : Fin ℓ₁ → Fin 2 → ℤ} {S₂ : Fin ℓ₂ → Fin 2 → ℤ} (h : SeqEquivUpToSquareSymm S₁ S₂) :
    Set.range S₁ ⊆ Set.intSymmBox 2 m ↔ Set.range S₂ ⊆ Set.intSymmBox 2 m := by
  have hfwd {a b : ℕ} {T₁ : Fin a → Fin 2 → ℤ} {T₂ : Fin b → Fin 2 → ℤ}
      (hT : SeqEquivUpToSquareSymm T₁ T₂) (hsub : Set.range T₁ ⊆ Set.intSymmBox 2 m) :
      Set.range T₂ ⊆ Set.intSymmBox 2 m := by
    rintro _ ⟨j, rfl⟩; obtain ⟨g, e, hg, he⟩ := seqEquivUpToSquareSymm_iff_equiv.mp hT
    exact (show T₂ j = g (T₁ (e.symm j)) by simpa using he (e.symm j)) ▸
      (hg.mem_intSymmBox_iff).mpr (hsub ⟨e.symm j, rfl⟩)
  exact ⟨hfwd h, hfwd h.symm⟩
theorem SeqEquivUpToSquareSymm.ncard_range_eq {ℓ₁ ℓ₂ : ℕ} {S₁ : Fin ℓ₁ → Fin 2 → ℤ}
    {S₂ : Fin ℓ₂ → Fin 2 → ℤ} (h : SeqEquivUpToSquareSymm S₁ S₂) :
    (Set.range S₁).ncard = (Set.range S₂).ncard := by
  obtain ⟨g, e, _, he⟩ := seqEquivUpToSquareSymm_iff_equiv.mp h
  have hrange : Set.range S₂ = g '' Set.range S₁ := Set.ext fun _ ↦
    ⟨by rintro ⟨j, rfl⟩; exact ⟨_, ⟨e.symm j, rfl⟩, by simpa using (he (e.symm j)).symm⟩,
     by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨e i, he i⟩⟩
  rw [hrange, Set.ncard_image_of_injective _ g.injective]
private lemma isZeroSumSeq_comp_equiv {ℓ₁ ℓ₂ : ℕ} {f : Fin ℓ₂ → Fin 2 → ℤ}
    (e : Fin ℓ₁ ≃ Fin ℓ₂) : IsZeroSumSeq (f ∘ e) ↔ IsZeroSumSeq f := by
  rw [isZeroSumSeq_iff, isZeroSumSeq_iff]
  exact (Equiv.sum_comp e f).symm ▸ Iff.rfl

private lemma isZeroSumSeq_comp_addEquiv {ℓ : ℕ} {f : Fin ℓ → Fin 2 → ℤ}
    (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) : IsZeroSumSeq (g ∘ f) ↔ IsZeroSumSeq f := by
  rw [isZeroSumSeq_iff, isZeroSumSeq_iff]
  change ∑ i, g (f i) = 0 ↔ ∑ i, f i = 0
  rw [← map_sum g f Finset.univ, map_eq_zero_iff g g.injective]

private lemma isMinimalZeroSumSeq_comp_equiv {ℓ₁ ℓ₂ : ℕ} {f : Fin ℓ₂ → Fin 2 → ℤ}
    (e : Fin ℓ₁ ≃ Fin ℓ₂) : IsMinimalZeroSumSeq (f ∘ e) ↔ IsMinimalZeroSumSeq f := by
  rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero,
    isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero, isZeroSumSeq_comp_equiv e]
  refine and_congr_right fun _ ↦ ⟨fun h I hI hsum ↦ ?_, fun h I hI hsum ↦ ?_⟩
  · have hI' : (I.image e.symm).Nonempty := hI.image _
    have hsum' : ∑ i ∈ I.image e.symm, (f ∘ e) i = 0 := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ e.symm.injective hxy)]
      simpa using hsum
    have huniv := h _ hI' hsum'
    ext j
    simp only [Finset.mem_univ, iff_true]
    have hj : e.symm j ∈ I.image e.symm := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_image.mp hj with ⟨k, hk, hkj⟩
    rwa [← e.symm.injective hkj]
  · have hI' : (I.image e).Nonempty := hI.image _
    have hsum' : ∑ j ∈ I.image e, f j = 0 := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ e.injective hxy)]
      exact hsum
    have huniv := h _ hI' hsum'
    ext i
    simp only [Finset.mem_univ, iff_true]
    have hi : e i ∈ I.image e := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_image.mp hi with ⟨k, hk, hki⟩
    rwa [← e.injective hki]

private lemma isMinimalZeroSumSeq_comp_addEquiv {ℓ : ℕ} {f : Fin ℓ → Fin 2 → ℤ}
    (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) :
    IsMinimalZeroSumSeq (g ∘ f) ↔ IsMinimalZeroSumSeq f := by
  rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero,
    isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero, isZeroSumSeq_comp_addEquiv g]
  refine and_congr_right fun _ ↦ ⟨fun h I hI hsum ↦ ?_, fun h I hI hsum ↦ ?_⟩
  · refine h I hI ?_
    change ∑ i ∈ I, g (f i) = 0
    rw [← map_sum g f I, hsum, map_zero]
  · refine h I hI ?_
    rw [← map_eq_zero_iff g g.injective, map_sum]
    exact hsum

theorem SeqEquivUpToSquareSymm.isZeroSumSeq_iff {ℓ₁ ℓ₂ : ℕ} {S₁ : Fin ℓ₁ → Fin 2 → ℤ}
    {S₂ : Fin ℓ₂ → Fin 2 → ℤ} (h : SeqEquivUpToSquareSymm S₁ S₂) :
    IsZeroSumSeq S₁ ↔ IsZeroSumSeq S₂ := by
  obtain ⟨g, e, _, he⟩ := seqEquivUpToSquareSymm_iff_equiv.mp h
  rw [← isZeroSumSeq_comp_equiv e, show S₂ ∘ e = g ∘ S₁ from funext he,
    isZeroSumSeq_comp_addEquiv g]
theorem SeqEquivUpToSquareSymm.isMinimalZeroSumSeq_iff {ℓ₁ ℓ₂ : ℕ} {S₁ : Fin ℓ₁ → Fin 2 → ℤ}
    {S₂ : Fin ℓ₂ → Fin 2 → ℤ} (h : SeqEquivUpToSquareSymm S₁ S₂) :
    IsMinimalZeroSumSeq S₁ ↔ IsMinimalZeroSumSeq S₂ := by
  obtain ⟨g, e, _, he⟩ := seqEquivUpToSquareSymm_iff_equiv.mp h
  rw [← isMinimalZeroSumSeq_comp_equiv e, show S₂ ∘ e = g ∘ S₁ from funext he,
    isMinimalZeroSumSeq_comp_addEquiv g]

/-! ### $2 \times 3$ Matrix Classes $\mathcal{C}$, $\mathcal{M}^{\ast}_{2,3}$, $\mathcal{C}'$, and
Analogies -/

/-- The $2 \times 2$ submatrix $A_i$ obtained from $A$ by erasing column `i`. -/
def eraseCol2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  A.submatrix id i.succAbove

theorem eraseCol2x3_def (A : Matrix (Fin 2) (Fin 3) ℤ) (i : Fin 3) :
    eraseCol2x3 A i = A.submatrix id i.succAbove := rfl
@[simp, grind =] theorem eraseCol2x3_apply (A : Matrix (Fin 2) (Fin 3) ℤ) (i : Fin 3)
    (r c : Fin 2) : eraseCol2x3 A i r c = A r (i.succAbove c) := rfl
@[simp, grind =] theorem det_eraseCol2x3_zero (A : Matrix (Fin 2) (Fin 3) ℤ) :
    (eraseCol2x3 A 0).det = A 0 1 * A 1 2 - A 0 2 * A 1 1 := Matrix.det_fin_two (eraseCol2x3 A 0)
@[simp, grind =] theorem det_eraseCol2x3_one (A : Matrix (Fin 2) (Fin 3) ℤ) :
    (eraseCol2x3 A 1).det = A 0 0 * A 1 2 - A 0 2 * A 1 0 := Matrix.det_fin_two (eraseCol2x3 A 1)
@[simp, grind =] theorem det_eraseCol2x3_two (A : Matrix (Fin 2) (Fin 3) ℤ) :
    (eraseCol2x3 A 2).det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two (eraseCol2x3 A 2)

/-- The signed Cramer kernel vector `![det A_0, -det A_1, det A_2]` of `A`. -/
def cramerVec2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) : Fin 3 → ℤ :=
  ![(eraseCol2x3 A 0).det, -(eraseCol2x3 A 1).det, (eraseCol2x3 A 2).det]

theorem cramerVec2x3_def (A : Matrix (Fin 2) (Fin 3) ℤ) :
    cramerVec2x3 A = ![(eraseCol2x3 A 0).det, -(eraseCol2x3 A 1).det, (eraseCol2x3 A 2).det] := rfl
@[simp, grind =] theorem cramerVec2x3_zero (A : Matrix (Fin 2) (Fin 3) ℤ) :
    cramerVec2x3 A 0 = (eraseCol2x3 A 0).det := rfl
@[simp, grind =] theorem cramerVec2x3_one (A : Matrix (Fin 2) (Fin 3) ℤ) :
    cramerVec2x3 A 1 = -(eraseCol2x3 A 1).det := rfl
@[simp, grind =] theorem cramerVec2x3_two (A : Matrix (Fin 2) (Fin 3) ℤ) :
    cramerVec2x3 A 2 = (eraseCol2x3 A 2).det := rfl
@[simp, grind =] theorem natAbs_cramerVec2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) (i : Fin 3) :
    (cramerVec2x3 A i).natAbs = ((eraseCol2x3 A i).det).natAbs := by
  fin_cases i
  · rfl
  · exact Int.natAbs_neg _
  · rfl

/-- Greatest common divisor $\Delta(A) = \gcd(|\det A_1|, |\det A_2|, |\det A_3|)$ of `A`. -/
def minorGcd2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) : ℕ :=
  (Finset.univ : Finset (Fin 3)).gcd (fun i ↦ ((eraseCol2x3 A i).det).natAbs)

theorem minorGcd2x3_def (A : Matrix (Fin 2) (Fin 3) ℤ) :
    minorGcd2x3 A = (Finset.univ : Finset (Fin 3)).gcd (fun i ↦ ((eraseCol2x3 A i).det).natAbs) :=
  rfl

/-- Sum $\sum_{i=1}^3 |\det A_i|$ of absolute values of the three $2 \times 2$ minors of `A`. -/
def minorAbsSum2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) : ℕ :=
  ∑ i : Fin 3, ((eraseCol2x3 A i).det).natAbs

theorem minorAbsSum2x3_def (A : Matrix (Fin 2) (Fin 3) ℤ) :
    minorAbsSum2x3 A = ∑ i : Fin 3, ((eraseCol2x3 A i).det).natAbs := rfl

/-- Class $\mathcal{C}$ of $2 \times 3$ matrices over $\llbracket -m, m \rrbracket$ with all three
$2 \times 2$ minors nonzero and $\Delta(A) = 1$. -/
def primMinorMatrices2x3 (m : ℕ) : Set (Matrix (Fin 2) (Fin 3) ℤ) :=
  {A | (∀ r j, A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ)) ∧
    (∀ i : Fin 3, (eraseCol2x3 A i).det ≠ 0) ∧ minorGcd2x3 A = 1}

theorem primMinorMatrices2x3_def (m : ℕ) : primMinorMatrices2x3 m =
    {A | (∀ r j, A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ)) ∧
      (∀ i : Fin 3, (eraseCol2x3 A i).det ≠ 0) ∧ minorGcd2x3 A = 1} := rfl
@[simp, grind =] theorem mem_primMinorMatrices2x3_iff {m : ℕ} {A : Matrix (Fin 2) (Fin 3) ℤ} :
    A ∈ primMinorMatrices2x3 m ↔ (∀ r j, A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ)) ∧
      (∀ i : Fin 3, (eraseCol2x3 A i).det ≠ 0) ∧ minorGcd2x3 A = 1 := Iff.rfl

/-- Class $\mathcal{M}^{\ast}_{2,3}(\llbracket -m, m \rrbracket^2)$ of $2 \times 3$ matrices over
$\llbracket -m, m \rrbracket$ with sign pattern
$\bigl(\begin{smallmatrix} + & - & + \\ + & + & - \end{smallmatrix}\bigr)$. -/
def signPatternMatrices2x3 (m : ℕ) : Set (Matrix (Fin 2) (Fin 3) ℤ) :=
  {A | (∀ r j, A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ)) ∧
    0 ≤ A 0 0 ∧ A 0 1 ≤ 0 ∧ 0 ≤ A 0 2 ∧ 0 ≤ A 1 0 ∧ 0 ≤ A 1 1 ∧ A 1 2 ≤ 0}

theorem signPatternMatrices2x3_def (m : ℕ) : signPatternMatrices2x3 m =
    {A | (∀ r j, A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ)) ∧
      0 ≤ A 0 0 ∧ A 0 1 ≤ 0 ∧ 0 ≤ A 0 2 ∧ 0 ≤ A 1 0 ∧ 0 ≤ A 1 1 ∧ A 1 2 ≤ 0} := rfl
@[simp, grind =] theorem mem_signPatternMatrices2x3_iff {m : ℕ} {A : Matrix (Fin 2) (Fin 3) ℤ} :
    A ∈ signPatternMatrices2x3 m ↔ (∀ r j, A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ)) ∧
      0 ≤ A 0 0 ∧ A 0 1 ≤ 0 ∧ 0 ≤ A 0 2 ∧ 0 ≤ A 1 0 ∧ 0 ≤ A 1 1 ∧ A 1 2 ≤ 0 := Iff.rfl

/-- Subset $\mathcal{C}' = \mathcal{C} \cap \mathcal{M}^{\ast}_{2,3}(\llbracket -m, m \rrbracket^2)$
of primitive-minor sign-pattern $2 \times 3$ matrices. -/
def signPatternPrimMatrices2x3 (m : ℕ) : Set (Matrix (Fin 2) (Fin 3) ℤ) :=
  primMinorMatrices2x3 m ∩ signPatternMatrices2x3 m

theorem signPatternPrimMatrices2x3_def (m : ℕ) :
    signPatternPrimMatrices2x3 m = primMinorMatrices2x3 m ∩ signPatternMatrices2x3 m := rfl
@[simp, grind =] theorem mem_signPatternPrimMatrices2x3_iff {m : ℕ}
    {A : Matrix (Fin 2) (Fin 3) ℤ} : A ∈ signPatternPrimMatrices2x3 m ↔
      A ∈ primMinorMatrices2x3 m ∧ A ∈ signPatternMatrices2x3 m := Iff.rfl

private lemma finite_boundedMatrices2x3 (m : ℕ) :
    {A : Matrix (Fin 2) (Fin 3) ℤ | ∀ r j, A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ)}.Finite := by
  let F : Finset (Fin 2 × Fin 3 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)
  refine ((Finset.finite_toSet F).image (fun f ↦ Matrix.of fun r j ↦ f (r, j))).subset fun A hA ↦
    ⟨fun p ↦ A p.1 p.2, ?_, rfl⟩
  simp only [Finset.mem_coe, F, Fintype.mem_piFinset, Finset.mem_Icc]; exact fun p ↦ hA p.1 p.2
theorem finite_primMinorMatrices2x3 (m : ℕ) : (primMinorMatrices2x3 m).Finite :=
  (finite_boundedMatrices2x3 m).subset fun _ hA ↦ hA.1
theorem finite_signPatternMatrices2x3 (m : ℕ) : (signPatternMatrices2x3 m).Finite :=
  (finite_boundedMatrices2x3 m).subset fun _ hA ↦ hA.1
theorem finite_signPatternPrimMatrices2x3 (m : ℕ) : (signPatternPrimMatrices2x3 m).Finite :=
  (finite_primMinorMatrices2x3 m).subset Set.inter_subset_left

/-- Two $2 \times 3$ integer matrices `A` and `B` are *analogous* if `B` is obtained from `A` by
permuting the three columns and applying a symmetry of the square to each column. -/
def AreAnalogous2x3 (A B : Matrix (Fin 2) (Fin 3) ℤ) : Prop :=
  ∃ (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (σ : Equiv.Perm (Fin 3)),
    IsSquareSymmetry g ∧ ∀ r j, B r j = g (fun i ↦ A i (σ j)) r

theorem areAnalogous2x3_def (A B : Matrix (Fin 2) (Fin 3) ℤ) :
    AreAnalogous2x3 A B ↔ ∃ (g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (σ : Equiv.Perm (Fin 3)),
      IsSquareSymmetry g ∧ ∀ r j, B r j = g (fun i ↦ A i (σ j)) r := Iff.rfl
@[refl] theorem AreAnalogous2x3.refl (A : Matrix (Fin 2) (Fin 3) ℤ) : AreAnalogous2x3 A A :=
  ⟨AddEquiv.refl _, 1, IsSquareSymmetry.refl, fun _ _ ↦ rfl⟩
@[symm] theorem AreAnalogous2x3.symm {A B : Matrix (Fin 2) (Fin 3) ℤ} (h : AreAnalogous2x3 A B) :
    AreAnalogous2x3 B A := by
  obtain ⟨g, σ, hg, hB⟩ := h; refine ⟨g.symm, σ.symm, hg.symm, fun r j ↦ ?_⟩
  rw [show (fun i ↦ B i (σ.symm j)) = g (fun i ↦ A i j) by ext i; simpa using hB i (σ.symm j),
    g.symm_apply_apply]
@[trans] theorem AreAnalogous2x3.trans {A B C : Matrix (Fin 2) (Fin 3) ℤ}
    (h₁ : AreAnalogous2x3 A B) (h₂ : AreAnalogous2x3 B C) : AreAnalogous2x3 A C := by
  obtain ⟨g₁, σ₁, hg₁, hB⟩ := h₁; obtain ⟨g₂, σ₂, hg₂, hC⟩ := h₂
  refine ⟨g₁.trans g₂, σ₁ * σ₂, hg₁.trans hg₂, fun r j ↦ ?_⟩
  rw [hC r j, show (fun i ↦ B i (σ₂ j)) = g₁ (fun i ↦ A i ((σ₁ * σ₂) j)) by
    ext i; exact hB i (σ₂ j)]; rfl

private lemma cramerVec2x3_colPerm (A : Matrix (Fin 2) (Fin 3) ℤ) (σ : Equiv.Perm (Fin 3)) :
    ∃ u : Units ℤ, ∀ j : Fin 3,
      cramerVec2x3 (Matrix.of fun r k ↦ A r (σ k)) j = (u : ℤ) * cramerVec2x3 A (σ j) := by
  have hidx : ∀ (τ : Equiv.Perm (Fin 3)) (j : Fin 3),
      ((-1 : ℤ) ^ (j : ℕ) = (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ (τ j : ℕ) ∧
        τ (j.succAbove 0) = (τ j).succAbove 0 ∧ τ (j.succAbove 1) = (τ j).succAbove 1) ∨
      ((-1 : ℤ) ^ (j : ℕ) = -(Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ (τ j : ℕ) ∧
        τ (j.succAbove 0) = (τ j).succAbove 1 ∧ τ (j.succAbove 1) = (τ j).succAbove 0) := by
    decide
  have hcram (M : Matrix (Fin 2) (Fin 3) ℤ) (k : Fin 3) : cramerVec2x3 M k = (-1 : ℤ) ^ (k : ℕ) *
      (M 0 (k.succAbove 0) * M 1 (k.succAbove 1) - M 0 (k.succAbove 1) * M 1 (k.succAbove 0)) := by
    fin_cases k
    · simp
    · simp
    · simp; rfl
  refine ⟨Equiv.Perm.sign σ, fun j ↦ ?_⟩; rw [hcram, hcram]
  rcases hidx σ j with ⟨hs, h0, h1⟩ | ⟨hs, h0, h1⟩ <;> simp only [Matrix.of_apply, h0, h1, hs] <;>
    ring

theorem AreAnalogous2x3.exists_unit_cramerVec2x3 {A B : Matrix (Fin 2) (Fin 3) ℤ}
    {g : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)} {σ : Equiv.Perm (Fin 3)}
    (hg : IsSquareSymmetry g) (hB : ∀ r j, B r j = g (fun i ↦ A i (σ j)) r) :
    ∃ u : Units ℤ, ∀ j : Fin 3, cramerVec2x3 B j = (u : ℤ) * cramerVec2x3 A (σ j) := by
  obtain ⟨τ, ε, hg_eq⟩ := (isSquareSymmetry_iff g).mp hg
  let C : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun r k ↦ A r (σ k)
  obtain ⟨u₁, hu₁⟩ := cramerVec2x3_colPerm A σ
  let u₂ : Units ℤ := Equiv.Perm.sign τ * ε 0 * ε 1
  have hu₂ : ∀ j : Fin 3, cramerVec2x3 B j = (u₂ : ℤ) * cramerVec2x3 C j := fun j ↦ by
    have hBC : ∀ r k, B r k = (ε r : ℤ) * C (τ r) k := fun r k ↦
      (hB r k).trans (hg_eq (fun i ↦ A i (σ k)) r)
    rcases perm_fin_two_cases τ with rfl | rfl <;> fin_cases j <;> simp [u₂, hBC] <;> ring
  refine ⟨u₂ * u₁, fun j ↦ ?_⟩; rw [hu₂ j, hu₁ j]; simp only [u₂, Units.val_mul]; ring
private lemma AreAnalogous2x3.exists_perm_natAbs_det {A B : Matrix (Fin 2) (Fin 3) ℤ}
    (h : AreAnalogous2x3 A B) : ∃ σ : Equiv.Perm (Fin 3),
      ∀ j : Fin 3, ((eraseCol2x3 B j).det).natAbs = ((eraseCol2x3 A (σ j)).det).natAbs := by
  obtain ⟨g, σ, hg, hB⟩ := h; obtain ⟨u, hu⟩ := AreAnalogous2x3.exists_unit_cramerVec2x3 hg hB
  exact ⟨σ, fun j ↦ by rw [← natAbs_cramerVec2x3, hu j, Int.natAbs_mul,
    Int.natAbs_of_isUnit u.isUnit, one_mul, natAbs_cramerVec2x3]⟩
theorem AreAnalogous2x3.minorGcd2x3_eq {A B : Matrix (Fin 2) (Fin 3) ℤ}
    (h : AreAnalogous2x3 A B) : minorGcd2x3 A = minorGcd2x3 B := by
  obtain ⟨σ, habs⟩ := h.exists_perm_natAbs_det; rw [minorGcd2x3_def, minorGcd2x3_def]
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun j _ ↦ habs j ▸ Finset.gcd_dvd (Finset.mem_univ _))
    (Finset.dvd_gcd fun i _ ↦ ?_)
  have hi := habs (σ.symm i); rw [σ.apply_symm_apply] at hi
  exact hi ▸ Finset.gcd_dvd (Finset.mem_univ (σ.symm i))
theorem AreAnalogous2x3.minorAbsSum2x3_eq {A B : Matrix (Fin 2) (Fin 3) ℤ}
    (h : AreAnalogous2x3 A B) : minorAbsSum2x3 A = minorAbsSum2x3 B := by
  obtain ⟨σ, habs⟩ := h.exists_perm_natAbs_det
  rw [minorAbsSum2x3_def, minorAbsSum2x3_def]; simp_rw [habs]
  exact (Equiv.sum_comp σ (fun i ↦ ((eraseCol2x3 A i).det).natAbs)).symm
theorem AreAnalogous2x3.mem_primMinorMatrices2x3_iff {A B : Matrix (Fin 2) (Fin 3) ℤ}
    {m : ℕ} (h : AreAnalogous2x3 A B) :
    A ∈ primMinorMatrices2x3 m ↔ B ∈ primMinorMatrices2x3 m := by
  have hfwd {M₁ M₂ : Matrix (Fin 2) (Fin 3) ℤ} (hM : AreAnalogous2x3 M₁ M₂)
      (hm₁ : M₁ ∈ primMinorMatrices2x3 m) : M₂ ∈ primMinorMatrices2x3 m := by
    obtain ⟨hbnd, hdet, hgcd⟩ := hm₁; have hgcd_eq := hM.minorGcd2x3_eq
    obtain ⟨σ, habs⟩ := hM.exists_perm_natAbs_det; obtain ⟨g, τ, hg, hM₂⟩ := hM
    refine ⟨fun r j ↦ ?_, fun j ↦ Int.natAbs_ne_zero.mp ((habs j).trans_ne
      (Int.natAbs_ne_zero.mpr (hdet (σ j)))), hgcd_eq.symm.trans hgcd⟩
    have hcol : (fun i ↦ M₂ i j) ∈ Set.intSymmBox 2 m := by
      rw [show (fun i ↦ M₂ i j) = g (fun i ↦ M₁ i (τ j)) from funext fun i ↦ hM₂ i j,
        hg.mem_intSymmBox_iff]; exact fun i ↦ hbnd i (τ j)
    exact hcol r
  exact ⟨hfwd h, hfwd h.symm⟩

/-- Sign-pattern expansion of `minorAbsSum2x3` on
$\mathcal{M}^{\ast}_{2,3}(\llbracket -m, m \rrbracket^2)$. -/
theorem coe_minorAbsSum2x3_eq_of_mem_signPatternMatrices2x3 {m : ℕ}
    {A : Matrix (Fin 2) (Fin 3) ℤ} (hA : A ∈ signPatternMatrices2x3 m) :
    (minorAbsSum2x3 A : ℤ) =
      (A 1 1 - A 1 2) * A 0 0 + (A 0 2 - A 0 1) * A 1 0 + |A 1 2 * A 0 1 - A 0 2 * A 1 1| := by
  obtain ⟨_, h00, h01, h02, h10, h11, h12⟩ := hA
  have hd2 : 0 ≤ (eraseCol2x3 A 2).det := by rw [det_eraseCol2x3_two]; nlinarith
  have hd1 : (eraseCol2x3 A 1).det ≤ 0 := by rw [det_eraseCol2x3_one]; nlinarith
  rw [minorAbsSum2x3_def, Fin.sum_univ_three, Nat.cast_add, Nat.cast_add, Int.natCast_natAbs,
    Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonpos hd1, abs_of_nonneg hd2,
    det_eraseCol2x3_zero, det_eraseCol2x3_one, det_eraseCol2x3_two, mul_comm (A 0 1) (A 1 2)]
  linarith

/-! ### Maximization over $\mathcal{C}'$, Extremal Classification, and Counterexample Family -/

private def swapRowCol2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun r j ↦ squareSwapXY (fun i ↦ A i (Equiv.swap 1 2 j)) r
private lemma analogous_swapRowCol2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) :
    AreAnalogous2x3 A (swapRowCol2x3 A) :=
  ⟨squareSwapXY, Equiv.swap 1 2, isSquareSymmetry_squareSwapXY, fun _ _ ↦ rfl⟩
private lemma swapRowCol2x3_mem_signPatternMatrices2x3 {m : ℕ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    (hA : A ∈ signPatternMatrices2x3 m) : swapRowCol2x3 A ∈ signPatternMatrices2x3 m := by
  obtain ⟨hbnd, h00, h01, h02, h10, h11, h12⟩ := hA
  exact ⟨fun r j ↦ by fin_cases r <;> exact hbnd _ _, h10, h12, h11, h00, h02, h01⟩
private def flipSign2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun r j ↦
    (![![A 0 0, A 1 0], ![-A 0 2, -A 1 2], ![-A 0 1, -A 1 1]] : Fin 3 → Fin 2 → ℤ) j r
private lemma det_flipSign2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) (i : Fin 3) :
    (eraseCol2x3 (flipSign2x3 A) i).det = -(eraseCol2x3 A (Equiv.swap 1 2 i)).det := by
  fin_cases i
  · simp [flipSign2x3, Equiv.swap_apply_def]
  · simp only [Fin.mk_one, Equiv.swap_apply_left, det_eraseCol2x3_one, det_eraseCol2x3_two,
      flipSign2x3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [Fin.reduceFinMk, Equiv.swap_apply_right, det_eraseCol2x3_two, det_eraseCol2x3_one,
      flipSign2x3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
private lemma minorGcd2x3_flipSign2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) :
    minorGcd2x3 (flipSign2x3 A) = minorGcd2x3 A := by
  have habs (i : Fin 3) : ((eraseCol2x3 (flipSign2x3 A) i).det).natAbs =
      ((eraseCol2x3 A (Equiv.swap 1 2 i)).det).natAbs := by rw [det_flipSign2x3, Int.natAbs_neg]
  rw [minorGcd2x3_def, minorGcd2x3_def]
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun i _ ↦ ?_)
    (Finset.dvd_gcd fun i _ ↦ habs i ▸ Finset.gcd_dvd (Finset.mem_univ _))
  have hi := habs (Equiv.swap 1 2 i); rw [Equiv.swap_apply_self] at hi
  exact hi ▸ Finset.gcd_dvd (Finset.mem_univ (Equiv.swap 1 2 i))
private lemma minorAbsSum2x3_flipSign2x3 (A : Matrix (Fin 2) (Fin 3) ℤ) :
    minorAbsSum2x3 (flipSign2x3 A) = minorAbsSum2x3 A := by
  rw [minorAbsSum2x3_def, minorAbsSum2x3_def]; simp_rw [det_flipSign2x3, Int.natAbs_neg]
  exact Equiv.sum_comp (Equiv.swap 1 2) (fun i ↦ ((eraseCol2x3 A i).det).natAbs)
private lemma flipSign2x3_mem_signPatternPrimMatrices2x3 {m : ℕ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    (hA : A ∈ signPatternPrimMatrices2x3 m) : flipSign2x3 A ∈ signPatternPrimMatrices2x3 m := by
  obtain ⟨⟨hbnd, hdet, hgcd⟩, ⟨_, h00, h01, h02, h10, h11, h12⟩⟩ := hA
  have hneg {x : ℤ} (hx : x ∈ Set.Icc (-(m : ℤ)) m) : -x ∈ Set.Icc (-(m : ℤ)) m :=
    ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩
  have hbnd' : ∀ r j, flipSign2x3 A r j ∈ Set.Icc (-(m : ℤ)) (m : ℤ) := fun r j ↦ by
    fin_cases r <;> fin_cases j <;> dsimp only [flipSign2x3, Matrix.of_apply] <;>
      first | exact hbnd _ _ | exact hneg (hbnd _ _)
  exact ⟨⟨hbnd', fun i ↦ by rw [det_flipSign2x3]; exact neg_ne_zero.mpr (hdet _),
      (minorGcd2x3_flipSign2x3 A).trans hgcd⟩,
    ⟨hbnd', h00, neg_nonpos.mpr h02, neg_nonneg.mpr h01, h10, neg_nonneg.mpr h12,
      neg_nonpos.mpr h11⟩⟩

/-- The extremal $2 \times 3$ matrix with columns `(m, m)`, `(-m, m - 1)`, and
`(m - leastNonDivPrime m, -m)`. -/
def extremalMatrix2x3 (m : ℕ) : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun r j ↦ (![![(m : ℤ), m], ![-(m : ℤ), (m : ℤ) - 1],
    ![(m : ℤ) - leastNonDivPrime m, -(m : ℤ)]] : Fin 3 → Fin 2 → ℤ) j r

theorem extremalMatrix2x3_def (m : ℕ) (r : Fin 2) (j : Fin 3) : extremalMatrix2x3 m r j =
    (![![(m : ℤ), m], ![-(m : ℤ), (m : ℤ) - 1],
      ![(m : ℤ) - leastNonDivPrime m, -(m : ℤ)]] : Fin 3 → Fin 2 → ℤ) j r := rfl
@[simp, grind =] theorem extremalMatrix2x3_zero_zero (m : ℕ) : extremalMatrix2x3 m 0 0 = m := rfl
@[simp, grind =] theorem extremalMatrix2x3_zero_one (m : ℕ) : extremalMatrix2x3 m 0 1 = -m := rfl
@[simp, grind =] theorem extremalMatrix2x3_zero_two (m : ℕ) :
    extremalMatrix2x3 m 0 2 = (m : ℤ) - leastNonDivPrime m := rfl
@[simp, grind =] theorem extremalMatrix2x3_one_zero (m : ℕ) : extremalMatrix2x3 m 1 0 = m := rfl
@[simp, grind =] theorem extremalMatrix2x3_one_one (m : ℕ) :
    extremalMatrix2x3 m 1 1 = (m : ℤ) - 1 := rfl
@[simp, grind =] theorem extremalMatrix2x3_one_two (m : ℕ) : extremalMatrix2x3 m 1 2 = -m := rfl

theorem cramerVec2x3_and_minorGcd2x3_extremalMatrix2x3 {m : ℕ} (hm : 2 ≤ m) :
    cramerVec2x3 (extremalMatrix2x3 m) 0 = ((leastNonDivPrime m * (m - 1) + m : ℕ) : ℤ) ∧
      cramerVec2x3 (extremalMatrix2x3 m) 1 = ((2 * m ^ 2 - m * leastNonDivPrime m : ℕ) : ℤ) ∧
      cramerVec2x3 (extremalMatrix2x3 m) 2 = ((2 * m ^ 2 - m : ℕ) : ℤ) ∧
      minorGcd2x3 (extremalMatrix2x3 m) = 1 := by
  have hlt2m : leastNonDivPrime m < 2 * m := by
    rcases eq_or_lt_of_le hm with rfl | hm3
    · simp
    · exact (leastNonDivPrime_lt_self hm3).trans (by omega)
  have hcop := coprime_mul_two_mul_sub_one_leastNonDivPrime hm
  obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩; rw [hq] at hlt2m hcop ⊢
  have hmq : m * q ≤ 2 * m ^ 2 := by nlinarith
  have hc0 : cramerVec2x3 (extremalMatrix2x3 m) 0 = ((q * (m - 1) + m : ℕ) : ℤ) := by
    rw [cramerVec2x3_zero, det_eraseCol2x3_zero, extremalMatrix2x3_zero_one,
      extremalMatrix2x3_one_two, extremalMatrix2x3_zero_two, extremalMatrix2x3_one_one, hq,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hc1 : cramerVec2x3 (extremalMatrix2x3 m) 1 = ((2 * m ^ 2 - m * q : ℕ) : ℤ) := by
    rw [cramerVec2x3_one, det_eraseCol2x3_one, extremalMatrix2x3_zero_zero,
      extremalMatrix2x3_one_two, extremalMatrix2x3_zero_two, extremalMatrix2x3_one_zero, hq,
      Nat.cast_sub hmq]; push_cast; ring
  have hc2 : cramerVec2x3 (extremalMatrix2x3 m) 2 = ((2 * m ^ 2 - m : ℕ) : ℤ) := by
    rw [cramerVec2x3_two, det_eraseCol2x3_two, extremalMatrix2x3_zero_zero,
      extremalMatrix2x3_one_one, extremalMatrix2x3_zero_one, extremalMatrix2x3_one_zero,
      Nat.cast_sub (by nlinarith : m ≤ 2 * m ^ 2)]; push_cast; ring
  refine ⟨hc0, hc1, hc2, Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd ?_ ?_)⟩
  · have h2 := Finset.gcd_dvd (f := fun i ↦ ((eraseCol2x3 (extremalMatrix2x3 m) i).det).natAbs)
      (Finset.mem_univ (2 : Fin 3))
    have h2m : 2 * m ^ 2 - m = m * (2 * m - 1) := by
      zify [show m ≤ 2 * m ^ 2 by nlinarith, show 1 ≤ 2 * m by omega]; ring
    rwa [← natAbs_cramerVec2x3, hc2, Int.natAbs_natCast, h2m] at h2
  · have h0 := Finset.gcd_dvd (f := fun i ↦ ((eraseCol2x3 (extremalMatrix2x3 m) i).det).natAbs)
      (Finset.mem_univ (0 : Fin 3))
    rwa [← natAbs_cramerVec2x3, hc0, Int.natAbs_natCast] at h0

/-- For every `m ≥ 3`, `extremalMatrix2x3 m` belongs to `signPatternPrimMatrices2x3 m`, has
`0 < (eraseCol2x3 (extremalMatrix2x3 m) 0).det`, and achieves
`minorAbsSum2x3 (extremalMatrix2x3 m) = 4 * m ^ 2 - leastNonDivPrime m`. -/
theorem extremalMatrix2x3_mem_and_minorAbsSum2x3 {m : ℕ} (hm : 3 ≤ m) :
    extremalMatrix2x3 m ∈ signPatternPrimMatrices2x3 m ∧
      0 < (eraseCol2x3 (extremalMatrix2x3 m) 0).det ∧
      minorAbsSum2x3 (extremalMatrix2x3 m) = 4 * m ^ 2 - leastNonDivPrime m := by
  obtain ⟨hc0, hc1, hc2, hgcd⟩ := cramerVec2x3_and_minorGcd2x3_extremalMatrix2x3 (m := m) (by omega)
  have hq_lt := leastNonDivPrime_lt_self hm; have hq2 := two_le_leastNonDivPrime m
  obtain ⟨q, hq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩; rw [hq] at hc0 hc1 hq_lt hq2 ⊢
  have hd0_pos : 0 < (eraseCol2x3 (extremalMatrix2x3 m) 0).det := by
    rw [← cramerVec2x3_zero, hc0]; exact Nat.cast_pos.mpr (by omega)
  have hsign : extremalMatrix2x3 m ∈ signPatternMatrices2x3 m := by
    refine ⟨fun r j ↦ by fin_cases r <;> fin_cases j <;> simp [Set.mem_Icc, hq] <;> omega,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [extremalMatrix2x3_zero_zero, extremalMatrix2x3_zero_one,
      extremalMatrix2x3_zero_two, extremalMatrix2x3_one_zero, extremalMatrix2x3_one_one,
      extremalMatrix2x3_one_two, hq]; omega
  have hmq_lt : m * q < 2 * m ^ 2 := by nlinarith
  have hm_lt : m < 2 * m ^ 2 := by nlinarith
  have hdet_ne : ∀ i : Fin 3, (eraseCol2x3 (extremalMatrix2x3 m) i).det ≠ 0 := fun i ↦ by
    rw [← Int.natAbs_ne_zero, ← natAbs_cramerVec2x3]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [hc0, hc1, hc2, Int.natAbs_natCast] <;> omega
  refine ⟨⟨⟨hsign.1, hdet_ne, hgcd⟩, hsign⟩, hd0_pos, ?_⟩
  rw [minorAbsSum2x3_def, Fin.sum_univ_three, ← natAbs_cramerVec2x3, ← natAbs_cramerVec2x3,
    ← natAbs_cramerVec2x3, hc0, hc1, hc2, Int.natAbs_natCast, Int.natAbs_natCast,
    Int.natAbs_natCast]
  zify [show 1 ≤ m by omega, hmq_lt.le, hm_lt.le, show q ≤ 4 * m ^ 2 by nlinarith]; ring

private lemma quad_upper_x_sub_one {M u v z₁ y₂ : ℤ} (hM : 1 ≤ M)
    (huM : u ≤ M) (hv0 : 0 ≤ v) (hvM : v ≤ M) (hzM : z₁ ≤ M) (hy0 : 0 ≤ y₂) (hyM : y₂ ≤ M) :
    (y₂ + v) * (M - 1) + (z₁ + u) * M + u * v - z₁ * y₂ ≤ 4 * M ^ 2 - M := by
  have hid : (4 * M ^ 2 - M) - ((y₂ + v) * (M - 1) + (z₁ + u) * M + u * v - z₁ * y₂) =
      (M - u) * (M + v) + (M - v) * (2 * M - 1) + (M - z₁) * (M - y₂) + y₂ := by ring
  nlinarith
private lemma minorAbsSum2x3_le_of_col0_bounds {m : ℕ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    (hA : A ∈ signPatternMatrices2x3 m) (hx₁ : A 0 0 ≤ (m : ℤ) - 1) (hx₂ : A 1 0 ≤ m) :
    minorAbsSum2x3 A ≤ 4 * m ^ 2 - m := by
  obtain ⟨hbnd, h00, h01, h02, h10, h11, h12⟩ := hA
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos; · omega
  refine Nat.cast_le (α := ℤ).mp ?_
  rw [coe_minorAbsSum2x3_eq_of_mem_signPatternMatrices2x3 ⟨hbnd, h00, h01, h02, h10, h11, h12⟩,
    Nat.cast_sub (by nlinarith)]; push_cast
  set u := -A 0 1; set v := -A 1 2
  have huM : u ≤ m := by linarith [(hbnd 0 1).1]
  have hvM : v ≤ m := by linarith [(hbnd 1 2).1]
  have hlin₁ : (A 1 1 - A 1 2) * A 0 0 ≤ (A 1 1 + v) * ((m : ℤ) - 1) := by nlinarith
  have hlin₂ : (A 0 2 - A 0 1) * A 1 0 ≤ (A 0 2 + u) * (m : ℤ) := by nlinarith
  rw [show A 1 2 * A 0 1 - A 0 2 * A 1 1 = u * v - A 0 2 * A 1 1 by ring]
  rcases le_or_gt 0 (u * v - A 0 2 * A 1 1) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    linarith [quad_upper_x_sub_one (M := (m : ℤ)) (by omega) huM (by linarith) hvM (hbnd 0 2).2
      h11 (hbnd 1 1).2]
  · rw [abs_of_neg hneg]
    linarith [quad_upper_x_sub_one (M := (m : ℤ)) (u := A 0 2) (v := A 1 1) (z₁ := u) (y₂ := v)
      (by omega) (hbnd 0 2).2 h11 (hbnd 1 1).2 huM (by linarith) hvM]

/-- If `A ∈ signPatternMatrices2x3 m` satisfies `A 0 0 ≤ (m : ℤ) - 1`, then
`minorAbsSum2x3 A ≤ 4 * m ^ 2 - m`. -/
theorem minorAbsSum2x3_le_of_entry_zero_zero_le {m : ℕ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    (hA : A ∈ signPatternMatrices2x3 m) (hx₁ : A 0 0 ≤ (m : ℤ) - 1) :
    minorAbsSum2x3 A ≤ 4 * m ^ 2 - m :=
  minorAbsSum2x3_le_of_col0_bounds hA hx₁ (hA.1 1 0).2

/-- If `A ∈ signPatternMatrices2x3 m` satisfies `A 0 0 = m` and `A 1 0 ≤ (m : ℤ) - 1`, then
`minorAbsSum2x3 A ≤ 4 * m ^ 2 - m`. -/
theorem minorAbsSum2x3_le_of_entry_one_zero_le {m : ℕ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    (hA : A ∈ signPatternMatrices2x3 m) (hx₁ : A 0 0 = m) (hx₂ : A 1 0 ≤ (m : ℤ) - 1) :
    minorAbsSum2x3 A ≤ 4 * m ^ 2 - m := by
  rw [(analogous_swapRowCol2x3 A).minorAbsSum2x3_eq]
  exact minorAbsSum2x3_le_of_col0_bounds (swapRowCol2x3_mem_signPatternMatrices2x3 hA) hx₂ hx₁.le

/-- If `A ∈ signPatternMatrices2x3 m` satisfies `A 0 0 = m`, `A 1 0 = m`,
`-(2 * (m : ℤ) - 1) ≤ A 0 1 + A 1 2`, and `0 ≤ (eraseCol2x3 A 0).det`, then
`minorAbsSum2x3 A ≤ 4 * m ^ 2 - m`. -/
theorem minorAbsSum2x3_le_of_add_entries_ge_of_nonneg_det {m : ℕ}
    {A : Matrix (Fin 2) (Fin 3) ℤ} (hA : A ∈ signPatternMatrices2x3 m)
    (hx₁ : A 0 0 = m) (hx₂ : A 1 0 = m)
    (hsum : -(2 * (m : ℤ) - 1) ≤ A 0 1 + A 1 2) (hdet : 0 ≤ (eraseCol2x3 A 0).det) :
    minorAbsSum2x3 A ≤ 4 * m ^ 2 - m := by
  obtain ⟨hbnd, h00, h01, h02, h10, h11, h12⟩ := hA
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hA0 : A = 0 := Matrix.ext fun r j ↦
      le_antisymm (by simpa using (hbnd r j).2) (by simpa using (hbnd r j).1)
    simp [hA0, minorAbsSum2x3_def, eraseCol2x3_def]
  refine Nat.cast_le (α := ℤ).mp ?_
  rw [coe_minorAbsSum2x3_eq_of_mem_signPatternMatrices2x3 ⟨hbnd, h00, h01, h02, h10, h11, h12⟩,
    Nat.cast_sub (by nlinarith), hx₁, hx₂]; push_cast
  rw [det_eraseCol2x3_zero] at hdet
  rw [show A 1 2 * A 0 1 - A 0 2 * A 1 1 = A 0 1 * A 1 2 - A 0 2 * A 1 1 by ring,
    abs_of_nonneg hdet]
  have hid : (4 * (m : ℤ) ^ 2 - (m : ℤ)) -
      ((A 1 1 - A 1 2) * (m : ℤ) + (A 0 2 - A 0 1) * (m : ℤ) + (A 0 1 * A 1 2 - A 0 2 * A 1 1)) =
      ((m : ℤ) - A 0 2) * ((m : ℤ) - A 1 1) + (m : ℤ) * (2 * (m : ℤ) - 1 + A 0 1 + A 1 2) +
        ((m : ℤ) ^ 2 - (-A 0 1) * (-A 1 2)) := by ring
  have := (hbnd 0 1).1; have := (hbnd 1 2).1; have := (hbnd 0 2).2; have := (hbnd 1 1).2
  nlinarith

private lemma prod_ge_and_eq {q d₁ d₂ : ℤ} (hq : 0 < q) (hd₁ : q ≤ d₁) (hd₂ : 1 ≤ d₂) :
    q ≤ d₁ * d₂ ∧ (d₁ * d₂ = q → d₁ = q ∧ d₂ = 1) := by
  refine ⟨(mul_one q).symm.trans_le (mul_le_mul hd₁ hd₂ zero_le_one (hq.le.trans hd₁)),
    fun heq ↦ ?_⟩
  have hd₂_eq : d₂ = 1 := by
    by_contra hne
    have := mul_le_mul hd₁ (by omega : 2 ≤ d₂) (by omega) (hq.le.trans hd₁); omega
  exact ⟨by subst hd₂_eq; omega, hd₂_eq⟩

private lemma coprime_pair_bound_and_eq {m : ℕ} (hm : 3 ≤ m) {a b : ℤ}
    (ha0 : 0 ≤ a) (haM : a ≤ m) (hb0 : 0 ≤ b) (hbM : b ≤ m)
    (hgcd : Int.gcd (Int.gcd ((m : ℤ) ^ 2 + (m : ℤ) * a) ((m : ℤ) ^ 2 + (m : ℤ) * b))
      ((m : ℤ) ^ 2 - a * b) = 1) :
    3 * (m : ℤ) ^ 2 + (m : ℤ) * (a + b) - a * b ≤ 4 * (m : ℤ) ^ 2 - leastNonDivPrime m ∧
      (3 * (m : ℤ) ^ 2 + (m : ℤ) * (a + b) - a * b = 4 * (m : ℤ) ^ 2 - leastNonDivPrime m ↔
        (a = (m : ℤ) - 1 ∧ b = (m : ℤ) - leastNonDivPrime m) ∨
          (a = (m : ℤ) - leastNonDivPrime m ∧ b = (m : ℤ) - 1)) := by
  obtain ⟨hcop_a, hcop_b, hab_ne⟩ := coprime_and_ne_of_gcd_det_eq_one (by omega) ha0 hb0 hgcd
  obtain ⟨na, rfl⟩ := Int.eq_ofNat_of_zero_le ha0; obtain ⟨nb, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
  have hna_cop : Nat.Coprime m na := Nat.coprime_iff_gcd_eq_one.mpr
    ((Int.gcd_natCast_natCast m na).symm.trans (Int.isCoprime_iff_gcd_eq_one.mp hcop_a))
  have hnb_cop : Nat.Coprime m nb := Nat.coprime_iff_gcd_eq_one.mpr
    ((Int.gcd_natCast_natCast m nb).symm.trans (Int.isCoprime_iff_gcd_eq_one.mp hcop_b))
  have hna_lt : na < m := lt_of_le_of_ne (Int.ofNat_le.mp haM) fun h ↦ by
    rw [h, Nat.coprime_self] at hna_cop; omega
  have hnb_lt : nb < m := lt_of_le_of_ne (Int.ofNat_le.mp hbM) fun h ↦ by
    rw [h, Nat.coprime_self] at hnb_cop; omega
  have hnab_ne : na ≠ nb := fun h ↦ hab_ne (congrArg Nat.cast h)
  have hlem_a := le_sub_leastNonDivPrime_of_coprime_of_lt_sub_one hm hna_cop
  have hlem_b := le_sub_leastNonDivPrime_of_coprime_of_lt_sub_one hm hnb_cop
  have hq_pos : 0 < (leastNonDivPrime m : ℤ) := Nat.cast_pos.mpr (leastNonDivPrime_pos m)
  have hq_lt : leastNonDivPrime m < m := leastNonDivPrime_lt_self hm
  obtain ⟨q, hq_eq⟩ : ∃ q, leastNonDivPrime m = q := ⟨_, rfl⟩
  rw [hq_eq] at hlem_a hlem_b hq_pos hq_lt ⊢; clear hq_eq hgcd hna_cop hnb_cop hcop_a hcop_b
  have hid : 3 * (m : ℤ) ^ 2 + (m : ℤ) * ((na : ℤ) + (nb : ℤ)) - (na : ℤ) * (nb : ℤ) =
      4 * (m : ℤ) ^ 2 - ((m : ℤ) - (na : ℤ)) * ((m : ℤ) - (nb : ℤ)) := by ring
  have hprod : (q : ℤ) ≤ ((m : ℤ) - (na : ℤ)) * ((m : ℤ) - (nb : ℤ)) ∧
      (((m : ℤ) - (na : ℤ)) * ((m : ℤ) - (nb : ℤ)) = q →
        ((na : ℤ) = (m : ℤ) - 1 ∧ (nb : ℤ) = (m : ℤ) - q) ∨
          ((na : ℤ) = (m : ℤ) - q ∧ (nb : ℤ) = (m : ℤ) - 1)) := by
    rcases lt_or_eq_of_le (show na ≤ m - 1 by omega) with hna_lt1 | hna_eq1
    · have := hlem_a hna_lt1
      obtain ⟨hge, heq_imp⟩ := prod_ge_and_eq hq_pos (d₁ := (m : ℤ) - na) (d₂ := (m : ℤ) - nb)
        (by omega) (by omega)
      exact ⟨hge, fun heq ↦ let ⟨_, _⟩ := heq_imp heq; Or.inr ⟨by omega, by omega⟩⟩
    · have := hlem_b (by omega)
      obtain ⟨hge, heq_imp⟩ := prod_ge_and_eq hq_pos (d₁ := (m : ℤ) - nb) (d₂ := (m : ℤ) - na)
        (by omega) (by omega)
      rw [mul_comm] at hge heq_imp
      exact ⟨hge, fun heq ↦ let ⟨_, _⟩ := heq_imp heq; Or.inl ⟨by omega, by omega⟩⟩
  refine ⟨by linarith [hprod.1], ⟨fun heq ↦ hprod.2 (by linarith), ?_⟩⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> ring

private lemma full_corners_pos_det_bound_and_eq {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin 2) (Fin 3) ℤ} (hM : M ∈ signPatternPrimMatrices2x3 m)
    (hx₁ : M 0 0 = m) (hx₂ : M 1 0 = m) (hy₁ : M 0 1 = -(m : ℤ)) (hz₂ : M 1 2 = -(m : ℤ))
    (hdet : 0 < (eraseCol2x3 M 0).det) :
    minorAbsSum2x3 M ≤ 4 * m ^ 2 - leastNonDivPrime m ∧
      (minorAbsSum2x3 M = 4 * m ^ 2 - leastNonDivPrime m →
        (M 0 2 = (m : ℤ) - 1 ∧ M 1 1 = (m : ℤ) - leastNonDivPrime m) ∨
          (M 0 2 = (m : ℤ) - leastNonDivPrime m ∧ M 1 1 = (m : ℤ) - 1)) := by
  have hsign : M ∈ signPatternMatrices2x3 m := hM.2
  obtain ⟨⟨hbnd, _, hgcd⟩, ⟨_, _, _, hz₁0, _, hy₂0, _⟩⟩ := hM
  have hgcd3 : Int.gcd (Int.gcd ((m : ℤ) ^ 2 + (m : ℤ) * M 1 1)
      ((m : ℤ) ^ 2 + (m : ℤ) * M 0 2)) ((m : ℤ) ^ 2 - M 1 1 * M 0 2) = 1 := by
    apply Nat.dvd_one.mp
    suffices Int.gcd (Int.gcd ((m : ℤ) ^ 2 + (m : ℤ) * M 1 1)
        ((m : ℤ) ^ 2 + (m : ℤ) * M 0 2)) ((m : ℤ) ^ 2 - M 1 1 * M 0 2) ∣ minorGcd2x3 M by
      rwa [hgcd] at this
    simp only [Int.gcd_def, Int.natAbs_natCast]; rw [minorGcd2x3_def]
    refine Finset.dvd_gcd fun i _ ↦ ?_
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [det_eraseCol2x3_zero, hy₁, hz₂,
        show -(m : ℤ) * -(m : ℤ) - M 0 2 * M 1 1 = (m : ℤ) ^ 2 - M 1 1 * M 0 2 by ring]
      exact Nat.gcd_dvd_right _ _
    · rw [det_eraseCol2x3_one, hx₁, hx₂, hz₂, show ((m : ℤ) * -(m : ℤ) - M 0 2 * (m : ℤ)).natAbs =
          ((m : ℤ) ^ 2 + (m : ℤ) * M 0 2).natAbs by rw [← Int.natAbs_neg]; congr 1; ring]
      exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · rw [det_eraseCol2x3_two, hx₁, hx₂, hy₁,
        show (m : ℤ) * M 1 1 - -(m : ℤ) * (m : ℤ) = (m : ℤ) ^ 2 + (m : ℤ) * M 1 1 by ring]
      exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨hb, heq_iff⟩ := coprime_pair_bound_and_eq hm hy₂0 (hbnd 1 1).2 hz₁0 (hbnd 0 2).2 hgcd3
  have hcoe := coe_minorAbsSum2x3_eq_of_mem_signPatternMatrices2x3 hsign
  rw [hx₁, hx₂, hy₁, hz₂] at hcoe; rw [det_eraseCol2x3_zero, hy₁, hz₂] at hdet
  rw [abs_of_pos (by nlinarith)] at hcoe
  have hcast : ((4 * m ^ 2 - leastNonDivPrime m : ℕ) : ℤ) = 4 * (m : ℤ) ^ 2 - leastNonDivPrime m :=
    by rw [Nat.cast_sub (leastNonDivPrime_lt_four_mul_sq (by omega)).le]; push_cast; rfl
  refine ⟨Nat.cast_le (α := ℤ).mp (by rw [hcast]; linarith), fun hmax ↦ ?_⟩
  rcases heq_iff.mp (by rw [hmax, hcast] at hcoe; linarith) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

private lemma minorAbsSum2x3_le_of_pos_det {m : ℕ} (hm : 3 ≤ m)
    {A : Matrix (Fin 2) (Fin 3) ℤ} (hA : A ∈ signPatternPrimMatrices2x3 m)
    (hdet_pos : 0 < (eraseCol2x3 A 0).det) :
    minorAbsSum2x3 A ≤ 4 * m ^ 2 - leastNonDivPrime m := by
  have hq_lt := leastNonDivPrime_lt_self hm; have h4 : m ≤ 4 * m ^ 2 := by nlinarith
  have hsub_le : 4 * m ^ 2 - m ≤ 4 * m ^ 2 - leastNonDivPrime m := by omega
  rcases lt_or_eq_of_le (hA.1.1 0 0).2 with hx₁_lt | hx₁_eq
  · exact (minorAbsSum2x3_le_of_entry_zero_zero_le hA.2 (by omega)).trans hsub_le
  rcases lt_or_eq_of_le (hA.1.1 1 0).2 with hx₂_lt | hx₂_eq
  · exact (minorAbsSum2x3_le_of_entry_one_zero_le hA.2 hx₁_eq (by omega)).trans hsub_le
  by_cases hsum : -(2 * (m : ℤ) - 1) ≤ A 0 1 + A 1 2
  · exact (minorAbsSum2x3_le_of_add_entries_ge_of_nonneg_det hA.2 hx₁_eq hx₂_eq hsum
      hdet_pos.le).trans hsub_le
  · exact (full_corners_pos_det_bound_and_eq hm hA hx₁_eq hx₂_eq
      (by linarith [(hA.1.1 0 1).1, (hA.1.1 1 2).1])
      (by linarith [(hA.1.1 0 1).1, (hA.1.1 1 2).1]) hdet_pos).1

/-- Unconditional upper bound on $\mathcal{C}'$: for every `m ≥ 3` and every
`A ∈ signPatternPrimMatrices2x3 m`, `minorAbsSum2x3 A ≤ 4 * m ^ 2 - leastNonDivPrime m`. -/
theorem minorAbsSum2x3_le_of_mem_signPatternPrimMatrices2x3 {m : ℕ} (hm : 3 ≤ m)
    {A : Matrix (Fin 2) (Fin 3) ℤ} (hA : A ∈ signPatternPrimMatrices2x3 m) :
    minorAbsSum2x3 A ≤ 4 * m ^ 2 - leastNonDivPrime m := by
  rcases lt_or_gt_of_ne (hA.1.2.1 0) with hdet_neg | hdet_pos
  · rw [← minorAbsSum2x3_flipSign2x3 A]
    exact minorAbsSum2x3_le_of_pos_det hm (flipSign2x3_mem_signPatternPrimMatrices2x3 hA)
      (by rw [det_flipSign2x3, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; linarith)
  · exact minorAbsSum2x3_le_of_pos_det hm hA hdet_pos

theorem bddAbove_image_minorAbsSum2x3_signPatternPrimMatrices2x3 (m : ℕ) :
    BddAbove (minorAbsSum2x3 '' signPatternPrimMatrices2x3 m) :=
  ((finite_signPatternPrimMatrices2x3 m).image minorAbsSum2x3).bddAbove

/-- For every `m ≥ 3`, the supremum of `minorAbsSum2x3` over `signPatternPrimMatrices2x3 m` equals
`4 * m ^ 2 - leastNonDivPrime m`. -/
theorem sSup_minorAbsSum2x3_signPatternPrimMatrices2x3 {m : ℕ} (hm : 3 ≤ m) :
    sSup (minorAbsSum2x3 '' signPatternPrimMatrices2x3 m) = 4 * m ^ 2 - leastNonDivPrime m := by
  obtain ⟨hmem, _, hval⟩ := extremalMatrix2x3_mem_and_minorAbsSum2x3 hm
  refine le_antisymm (csSup_le ⟨_, ⟨extremalMatrix2x3 m, hmem, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨A, hA, rfl⟩; exact minorAbsSum2x3_le_of_mem_signPatternPrimMatrices2x3 hm hA
  · exact hval ▸ le_csSup (bddAbove_image_minorAbsSum2x3_signPatternPrimMatrices2x3 m)
      ⟨extremalMatrix2x3 m, hmem, rfl⟩

/-- Any maximizer `M ∈ signPatternPrimMatrices2x3 m` (`m ≥ 3`) with
`minorAbsSum2x3 M = 4 * m ^ 2 - leastNonDivPrime m` satisfies `M 0 0 = m`. -/
theorem entry_zero_zero_eq_of_maximizer {m : ℕ} (hm : 3 ≤ m) {M : Matrix (Fin 2) (Fin 3) ℤ}
    (hM : M ∈ signPatternPrimMatrices2x3 m)
    (hmax : minorAbsSum2x3 M = 4 * m ^ 2 - leastNonDivPrime m) : M 0 0 = m := by
  by_contra hne
  have hle := minorAbsSum2x3_le_of_entry_zero_zero_le hM.2 (by have := (hM.2.1 0 0).2; omega)
  have hq_lt := leastNonDivPrime_lt_self hm; have h4 : m ≤ 4 * m ^ 2 := by nlinarith
  omega

/-- Any maximizer `M ∈ signPatternPrimMatrices2x3 m` (`m ≥ 3`) with
`minorAbsSum2x3 M = 4 * m ^ 2 - leastNonDivPrime m` satisfies `M 1 0 = m`. -/
theorem entry_one_zero_eq_of_maximizer {m : ℕ} (hm : 3 ≤ m) {M : Matrix (Fin 2) (Fin 3) ℤ}
    (hM : M ∈ signPatternPrimMatrices2x3 m)
    (hmax : minorAbsSum2x3 M = 4 * m ^ 2 - leastNonDivPrime m) : M 1 0 = m := by
  have hx₁ := entry_zero_zero_eq_of_maximizer hm hM hmax; by_contra hne
  have hle := minorAbsSum2x3_le_of_entry_one_zero_le hM.2 hx₁ (by have := (hM.2.1 1 0).2; omega)
  have hq_lt := leastNonDivPrime_lt_self hm; have h4 : m ≤ 4 * m ^ 2 := by nlinarith
  omega

/-- Negative-minor maximizer family in $\mathcal{C}'$, with rows `(m, -(m - 1), m)` and
`(m, m, -(m - leastNonDivPrime m))`. -/
def cexMatrix2x3 (m : ℕ) : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun r j ↦ (![![(m : ℤ), m], ![-((m : ℤ) - 1), m],
    ![m, -((m : ℤ) - leastNonDivPrime m)]] : Fin 3 → Fin 2 → ℤ) j r

theorem cexMatrix2x3_def (m : ℕ) (r : Fin 2) (j : Fin 3) : cexMatrix2x3 m r j =
    (![![(m : ℤ), m], ![-((m : ℤ) - 1), m],
      ![m, -((m : ℤ) - leastNonDivPrime m)]] : Fin 3 → Fin 2 → ℤ) j r := rfl
@[simp, grind =] theorem cexMatrix2x3_zero_zero (m : ℕ) : cexMatrix2x3 m 0 0 = m := rfl
@[simp, grind =] theorem cexMatrix2x3_zero_one (m : ℕ) :
    cexMatrix2x3 m 0 1 = -((m : ℤ) - 1) := rfl
@[simp, grind =] theorem cexMatrix2x3_zero_two (m : ℕ) : cexMatrix2x3 m 0 2 = m := rfl
@[simp, grind =] theorem cexMatrix2x3_one_zero (m : ℕ) : cexMatrix2x3 m 1 0 = m := rfl
@[simp, grind =] theorem cexMatrix2x3_one_one (m : ℕ) : cexMatrix2x3 m 1 1 = m := rfl
@[simp, grind =] theorem cexMatrix2x3_one_two (m : ℕ) :
    cexMatrix2x3 m 1 2 = -((m : ℤ) - leastNonDivPrime m) := rfl

/-- For every `m ≥ 3`, `cexMatrix2x3 m` lies in `signPatternPrimMatrices2x3 m` and attains the
maximum `4 * m ^ 2 - leastNonDivPrime m = sSup (minorAbsSum2x3 '' signPatternPrimMatrices2x3 m)`
while `cexMatrix2x3 m 0 1 ≠ -(m : ℤ)` and `cexMatrix2x3 m 1 2 ≠ -(m : ℤ)`. -/
theorem cexMatrix2x3_mem_and_minorAbsSum2x3 {m : ℕ} (hm : 3 ≤ m) :
    cexMatrix2x3 m ∈ signPatternPrimMatrices2x3 m ∧
      minorAbsSum2x3 (cexMatrix2x3 m) = 4 * m ^ 2 - leastNonDivPrime m ∧
      minorAbsSum2x3 (cexMatrix2x3 m) = sSup (minorAbsSum2x3 '' signPatternPrimMatrices2x3 m) ∧
      cexMatrix2x3 m 0 1 ≠ -(m : ℤ) ∧ cexMatrix2x3 m 1 2 ≠ -(m : ℤ) := by
  obtain ⟨hext_mem, _, hext_sum⟩ := extremalMatrix2x3_mem_and_minorAbsSum2x3 hm
  have hflip := flipSign2x3_mem_signPatternPrimMatrices2x3 hext_mem
  have hceq : cexMatrix2x3 m = swapRowCol2x3 (flipSign2x3 (extremalMatrix2x3 m)) := by
    ext r j; fin_cases r <;> fin_cases j <;> simp [swapRowCol2x3, flipSign2x3, Equiv.swap_apply_def]
  have hana := analogous_swapRowCol2x3 (flipSign2x3 (extremalMatrix2x3 m))
  have hmem : cexMatrix2x3 m ∈ signPatternPrimMatrices2x3 m := hceq ▸
    ⟨(hana.mem_primMinorMatrices2x3_iff).mp hflip.1,
      swapRowCol2x3_mem_signPatternMatrices2x3 hflip.2⟩
  have hsum : minorAbsSum2x3 (cexMatrix2x3 m) = 4 * m ^ 2 - leastNonDivPrime m := by
    rw [hceq, ← hana.minorAbsSum2x3_eq, minorAbsSum2x3_flipSign2x3, hext_sum]
  have hq_pos : 0 < (leastNonDivPrime m : ℤ) := Nat.cast_pos.mpr (leastNonDivPrime_pos m)
  refine ⟨hmem, hsum, hsum.trans (sSup_minorAbsSum2x3_signPatternPrimMatrices2x3 hm).symm,
    by simp, ?_⟩
  simp only [cexMatrix2x3_one_two]; linarith

/-- Concrete `m = 3` benchmark for `cexMatrix2x3`. -/
theorem cexMatrix2x3_three_counterexample :
    cexMatrix2x3 3 ∈ signPatternPrimMatrices2x3 3 ∧ minorAbsSum2x3 (cexMatrix2x3 3) = 34 ∧
      minorAbsSum2x3 (cexMatrix2x3 3) = sSup (minorAbsSum2x3 '' signPatternPrimMatrices2x3 3) ∧
      cexMatrix2x3 3 0 1 = -2 ∧ cexMatrix2x3 3 1 2 = -1 := by
  obtain ⟨hmem, hsum, hsup, _, _⟩ := cexMatrix2x3_mem_and_minorAbsSum2x3 (m := 3) (by decide)
  exact ⟨hmem, by simpa using hsum, hsup, by simp, by simp⟩

/-- Sharp positive-minor classification of maximizers on $\mathcal{C}'$ (`m ≥ 3`). -/
theorem entries_eq_neg_of_maximizer_of_pos_det {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin 2) (Fin 3) ℤ} (hM : M ∈ signPatternPrimMatrices2x3 m)
    (hmax : minorAbsSum2x3 M = 4 * m ^ 2 - leastNonDivPrime m)
    (hdet : 0 < (eraseCol2x3 M 0).det) :
    (M 0 1 = -(m : ℤ) ∧ M 1 2 = -(m : ℤ)) ∧
      ((M 0 2 = (m : ℤ) - 1 ∧ M 1 1 = (m : ℤ) - leastNonDivPrime m) ∨
        (M 0 2 = (m : ℤ) - leastNonDivPrime m ∧ M 1 1 = (m : ℤ) - 1)) ∧
      AreAnalogous2x3 M (extremalMatrix2x3 m) := by
  have hx₁ := entry_zero_zero_eq_of_maximizer hm hM hmax
  have hx₂ := entry_one_zero_eq_of_maximizer hm hM hmax
  have hq_lt := leastNonDivPrime_lt_self hm
  have hyz_neg : M 0 1 = -(m : ℤ) ∧ M 1 2 = -(m : ℤ) := by
    by_contra hnot
    have hsum : -(2 * (m : ℤ) - 1) ≤ M 0 1 + M 1 2 := by
      have := (hM.1.1 0 1).1; have := (hM.1.1 1 2).1; omega
    have hle := minorAbsSum2x3_le_of_add_entries_ge_of_nonneg_det hM.2 hx₁ hx₂ hsum hdet.le
    have h4 : m ≤ 4 * m ^ 2 := by nlinarith
    omega
  obtain ⟨hy₁, hz₂⟩ := hyz_neg
  have hdich := (full_corners_pos_det_bound_and_eq hm hM hx₁ hx₂ hy₁ hz₂ hdet).2 hmax
  refine ⟨⟨hy₁, hz₂⟩, hdich, ?_⟩
  rcases hdich with ⟨hz₁, hy₂⟩ | ⟨hz₁, hy₂⟩
  · refine ⟨squareSwapXY, Equiv.swap 1 2, isSquareSymmetry_squareSwapXY, fun r j ↦ ?_⟩
    fin_cases r <;> fin_cases j <;> simp [Equiv.swap_apply_def, hx₁, hx₂, hy₁, hz₂, hz₁, hy₂]
  · exact (show M = extremalMatrix2x3 m by
      ext r j; fin_cases r <;> fin_cases j <;> simp [hx₁, hx₂, hy₁, hz₂, hz₁, hy₂]) ▸
      AreAnalogous2x3.refl _

/-- Complete unconditional dichotomy for maximizers of `minorAbsSum2x3` over
`signPatternPrimMatrices2x3 m` (`m ≥ 3`). -/
theorem maximizer_signPatternPrimMatrices2x3_dichotomy {m : ℕ} (hm : 3 ≤ m)
    {M : Matrix (Fin 2) (Fin 3) ℤ} (hM : M ∈ signPatternPrimMatrices2x3 m) :
    minorAbsSum2x3 M = 4 * m ^ 2 - leastNonDivPrime m ↔
      (M 0 0 = m ∧ M 1 0 = m ∧ M 0 1 = -(m : ℤ) ∧ M 1 2 = -(m : ℤ) ∧
        ((M 0 2 = (m : ℤ) - 1 ∧ M 1 1 = (m : ℤ) - leastNonDivPrime m) ∨
          (M 0 2 = (m : ℤ) - leastNonDivPrime m ∧ M 1 1 = (m : ℤ) - 1))) ∨
      (M 0 0 = m ∧ M 1 0 = m ∧ M 0 2 = m ∧ M 1 1 = m ∧
        ((M 0 1 = -((m : ℤ) - 1) ∧ M 1 2 = -((m : ℤ) - leastNonDivPrime m)) ∨
          (M 0 1 = -((m : ℤ) - leastNonDivPrime m) ∧ M 1 2 = -((m : ℤ) - 1)))) := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · have hx₁ := entry_zero_zero_eq_of_maximizer hm hM hmax
    have hx₂ := entry_one_zero_eq_of_maximizer hm hM hmax
    rcases lt_or_gt_of_ne (hM.1.2.1 0) with hdet_neg | hdet_pos
    · right
      obtain ⟨⟨hz₁_neg, hy₂_neg⟩, hdich, _⟩ := entries_eq_neg_of_maximizer_of_pos_det hm
        (flipSign2x3_mem_signPatternPrimMatrices2x3 hM)
        ((minorAbsSum2x3_flipSign2x3 M).trans hmax)
        (by rw [det_flipSign2x3, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; linarith)
      simp only [flipSign2x3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hz₁_neg hy₂_neg hdich
      refine ⟨hx₁, hx₂, by linarith, by linarith, ?_⟩
      rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · obtain ⟨⟨hy₁, hz₂⟩, hdich, _⟩ := entries_eq_neg_of_maximizer_of_pos_det hm hM hmax hdet_pos
      exact Or.inl ⟨hx₁, hx₂, hy₁, hz₂, hdich⟩
  · obtain ⟨_, _, hext_sum⟩ := extremalMatrix2x3_mem_and_minorAbsSum2x3 hm
    obtain ⟨_, hcex_sum, _, _, _⟩ := cexMatrix2x3_mem_and_minorAbsSum2x3 hm
    have hsE := (analogous_swapRowCol2x3 (extremalMatrix2x3 m)).symm.minorAbsSum2x3_eq.trans
      hext_sum
    have hsC := (analogous_swapRowCol2x3 (cexMatrix2x3 m)).symm.minorAbsSum2x3_eq.trans hcex_sum
    rintro (⟨hx₁, hx₂, hy₁, hz₂, ⟨hz₁, hy₂⟩ | ⟨hz₁, hy₂⟩⟩ |
      ⟨hx₁, hx₂, hz₁, hy₂, ⟨hy₁, hz₂⟩ | ⟨hy₁, hz₂⟩⟩)
    · exact (show M = swapRowCol2x3 (extremalMatrix2x3 m) by
        ext r j; fin_cases r <;> fin_cases j <;>
          simp [swapRowCol2x3, Equiv.swap_apply_def, hx₁, hx₂, hy₁, hz₂, hz₁, hy₂]) ▸ hsE
    · exact (show M = extremalMatrix2x3 m by
        ext r j; fin_cases r <;> fin_cases j <;> simp [hx₁, hx₂, hy₁, hz₂, hz₁, hy₂]) ▸ hext_sum
    · exact (show M = cexMatrix2x3 m by
        ext r j; fin_cases r <;> fin_cases j <;> simp [hx₁, hx₂, hy₁, hz₂, hz₁, hy₂]) ▸ hcex_sum
    · exact (show M = swapRowCol2x3 (cexMatrix2x3 m) by
        ext r j; fin_cases r <;> fin_cases j <;>
          simp [swapRowCol2x3, Equiv.swap_apply_def, hx₁, hx₂, hy₁, hz₂, hz₁, hy₂]) ▸ hsC

end Papers.arxiv_2610_16562

end
