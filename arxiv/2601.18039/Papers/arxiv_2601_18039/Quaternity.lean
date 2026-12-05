module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Quaternity Calculus and Bitorsor Actions

This module formalizes Section 5 of the paper: the Borel and unipotent subgroups
$B_\pm(n), N_\pm(n)$ alongside the complementary-triangular subsets $B_\pm^c(n), N_\pm^c(n)$, the
anti-diagonal permutation involution $I(n) = \iota(w_0(n))$, the four-fold quaternity squares for
both $B$ and $N$, and the commuting $(B_+, B_-)$, $(B_-, B_+)$, $(N_+, N_-)$, and $(N_-, N_+)$
bitorsor actions over an arbitrary commutative ring $R$.

## Main declarations

* `Papers.arxiv_2601_18039.lowerTriangularGroup`, `lowerUnitriangularGroup`: lower triangular and
  lower unitriangular subgroups of $GL_n(R)$.
* `Papers.arxiv_2601_18039.antiDiagPermGL`: $I(n) = \iota(w_0(n))$ with row/column reversal
  and involution properties.
* `Papers.arxiv_2601_18039.IsCUpperTriangular`, `IsCLowerTriangular`, `cUpperBorel`,
  `cLowerBorel`, `cUpperUnitriangular`, `cLowerUnitriangular`, and
  `cUpperUnitriangular_inter_cLowerUnitriangular`.
* `Papers.arxiv_2601_18039.quaternityLeftBPlus`, `quaternityRightCBMinus`,
  `quaternityLeftBMinus`, `quaternityRightCBPlus`, the `N`-quaternity analogues, four-cycle
  identities, and `Torsor` / `SMulCommClass` bitorsor structures.

## Source correspondence

* Section 5 (`bz-wronskians6.tex:846-947`):
  `lowerTriangularGroup`, `lowerUnitriangularGroup`, `antiDiagPermGL`, `IsCUpperTriangular`,
  `IsCLowerTriangular`, `cUpperBorel`, `cLowerBorel`, `cUpperUnitriangular`,
  `cLowerUnitriangular`, quaternity bijections, and bitorsor structures.

## Formalization Notes

* None in Section 5 (`bz-wronskians6.tex:846-947`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open Matrix TauCeti

open scoped MulOpposite

/-! ### 1. Quaternity Subgroups and $I(n)$ (§5.1–§5.2) -/

section QuaternityDefs

/-- Lower triangular Borel subgroup $B_-(n) \le GL_n(R)$ (§5.1). -/
def lowerTriangularGroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) R).IsLowerTriangular}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' {a b} ha hb := ha.mul hb
  inv_mem' {a} ha := by
    simpa only [Set.mem_ofPred_eq, Matrix.coe_units_inv] using
      Matrix.blockTriangular_inv_of_blockTriangular ha

@[simp]
theorem mem_lowerTriangularGroup_iff {R : Type*} [CommRing R] {n : ℕ} {g : GL (Fin n) R} :
    g ∈ lowerTriangularGroup n R ↔ (g : Matrix (Fin n) (Fin n) R).IsLowerTriangular :=
  Iff.rfl

/-- Lower unitriangular subgroup $N_-(n) \le GL_n(R)$ (§5.1). -/
def lowerUnitriangularGroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) R).IsLowerTriangular ∧
    ∀ i : Fin n, (g : Matrix (Fin n) (Fin n) R) i i = 1}
  one_mem' := ⟨Matrix.blockTriangular_one, fun i ↦ Matrix.one_apply_eq i⟩
  mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1, fun i ↦ by
    rw [Units.val_mul, Matrix.mul_apply_diag_of_isLowerTriangular ha.1 hb.1 i, ha.2 i, hb.2 i,
      mul_one]⟩
  inv_mem' {a} ha := by
    have ha_inv : a⁻¹ ∈ lowerTriangularGroup n R := (lowerTriangularGroup n R).inv_mem ha.1
    refine ⟨ha_inv, fun i ↦ ?_⟩
    have hmul := Matrix.mul_apply_diag_of_isLowerTriangular ha_inv ha.1 i
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq,
      ha.2 i, mul_one] at hmul
    exact hmul.symm

@[simp]
theorem mem_lowerUnitriangularGroup_iff {R : Type*} [CommRing R] {n : ℕ} {g : GL (Fin n) R} :
    g ∈ lowerUnitriangularGroup n R ↔
      (g : Matrix (Fin n) (Fin n) R).IsLowerTriangular ∧
        ∀ i : Fin n, (g : Matrix (Fin n) (Fin n) R) i i = 1 :=
  Iff.rfl

/-- Complementary-diagonal permutation matrix $I(n) = \iota(w_0(n)) \in GL_n(R)$ (§5.1). -/
noncomputable def antiDiagPermGL (n : ℕ) (R : Type*) [CommRing R] : GL (Fin n) R :=
  TauCeti.permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin n))

/-- Definitional formula for `antiDiagPermGL`. -/
theorem antiDiagPermGL_def (n : ℕ) (R : Type*) [CommRing R] :
    antiDiagPermGL n R = TauCeti.permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin n)) :=
  rfl

@[simp]
theorem antiDiagPermGL_sq {R : Type*} [CommRing R] (n : ℕ) :
    antiDiagPermGL n R * antiDiagPermGL n R = 1 := by
  have hsq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext x
    simp
  rw [antiDiagPermGL, ← map_mul, hsq, map_one]

@[simp]
theorem antiDiagPermGL_inv {R : Type*} [CommRing R] (n : ℕ) :
    (antiDiagPermGL n R)⁻¹ = antiDiagPermGL n R :=
  inv_eq_of_mul_eq_one_right (antiDiagPermGL_sq n)

@[simp]
theorem coe_antiDiagPermGL_apply {R : Type*} [CommRing R] (n : ℕ) (i j : Fin n) :
    ((antiDiagPermGL n R : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      if i = j.rev then 1 else 0 := by
  rw [antiDiagPermGL, TauCeti.permutationGL_coe, Equiv.Perm.permMatrix]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj]
  by_cases hij : j = i.rev
  · subst hij; simp
  · have hne : i ≠ j.rev := fun h ↦ hij (Fin.rev_eq_iff.mpr h).symm
    simp [Fin.revPerm_symm, Fin.revPerm_apply, Ne.symm hij, hne]

/-- Left multiplication by $I(n)$ reverses the row order (L907). -/
@[simp]
theorem coe_antiDiagPermGL_mul_apply {R : Type*} [CommRing R] (n : ℕ) (g : GL (Fin n) R)
    (i j : Fin n) :
    ((antiDiagPermGL n R * g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      (g : Matrix (Fin n) (Fin n) R) i.rev j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk
    have hne : i ≠ k.rev := fun h ↦ hk (Fin.rev_eq_iff.mpr h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right multiplication by $I(n)$ reverses the column order (L907). -/
@[simp]
theorem coe_mul_antiDiagPermGL_apply {R : Type*} [CommRing R] (n : ℕ) (g : GL (Fin n) R)
    (i j : Fin n) :
    ((g * antiDiagPermGL n R : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      (g : Matrix (Fin n) (Fin n) R) i j.rev := by
  rw [antiDiagPermGL, TauCeti.coe_mul_permutationGL_apply, Fin.revPerm_apply]

/-- A matrix is $c$-upper triangular if all entries strictly below the complementary diagonal
vanish ($i + j > n - 1$, in $0$-based indexing; equivalently $j.\mathrm{rev} < i$). -/
def IsCUpperTriangular {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, n - 1 < i.val + j.val → M i j = 0

/-- A matrix is $c$-lower triangular if all entries strictly above the complementary diagonal
vanish ($i + j < n - 1$, in $0$-based indexing; equivalently $i < j.\mathrm{rev}$). -/
def IsCLowerTriangular {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i.val + j.val < n - 1 → M i j = 0

theorem isCUpperTriangular_iff_rev {R : Type*} [Zero R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    IsCUpperTriangular M ↔ ∀ i j : Fin n, j.rev < i → M i j = 0 := by
  refine ⟨fun h i j hij ↦ h i j ?_, fun h i j hij ↦ h i j ?_⟩ <;>
    simp only [Fin.lt_def, Fin.val_rev] at * <;> omega

theorem isCLowerTriangular_iff_rev {R : Type*} [Zero R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    IsCLowerTriangular M ↔ ∀ i j : Fin n, i < j.rev → M i j = 0 := by
  refine ⟨fun h i j hij ↦ h i j ?_, fun h i j hij ↦ h i j ?_⟩ <;>
    simp only [Fin.lt_def, Fin.val_rev] at * <;> omega

/-- Set $B_+^c(n) \subset GL_n(R)$ of $c$-upper triangular matrices with invertible complementary
diagonal entries (§5.1). -/
def cUpperBorel (n : ℕ) (R : Type*) [CommRing R] : Set (GL (Fin n) R) :=
  {g | IsCUpperTriangular (g : Matrix (Fin n) (Fin n) R) ∧
    ∀ i : Fin n, IsUnit ((g : Matrix (Fin n) (Fin n) R) i i.rev)}

/-- Set $B_-^c(n) \subset GL_n(R)$ of $c$-lower triangular matrices with invertible complementary
diagonal entries (§5.1). -/
def cLowerBorel (n : ℕ) (R : Type*) [CommRing R] : Set (GL (Fin n) R) :=
  {g | IsCLowerTriangular (g : Matrix (Fin n) (Fin n) R) ∧
    ∀ i : Fin n, IsUnit ((g : Matrix (Fin n) (Fin n) R) i i.rev)}

/-- Set $N_+^c(n) \subset B_+^c(n)$ with $1$'s on the complementary diagonal (§5.1). -/
def cUpperUnitriangular (n : ℕ) (R : Type*) [CommRing R] : Set (GL (Fin n) R) :=
  {g | IsCUpperTriangular (g : Matrix (Fin n) (Fin n) R) ∧
    ∀ i : Fin n, (g : Matrix (Fin n) (Fin n) R) i i.rev = 1}

/-- Set $N_-^c(n) \subset B_-^c(n)$ with $1$'s on the complementary diagonal (§5.1). -/
def cLowerUnitriangular (n : ℕ) (R : Type*) [CommRing R] : Set (GL (Fin n) R) :=
  {g | IsCLowerTriangular (g : Matrix (Fin n) (Fin n) R) ∧
    ∀ i : Fin n, (g : Matrix (Fin n) (Fin n) R) i i.rev = 1}

theorem cUpperUnitriangular_subset_cUpperBorel {R : Type*} [CommRing R] (n : ℕ) :
    cUpperUnitriangular n R ⊆ cUpperBorel n R := fun _ hg ↦
  ⟨hg.1, fun i ↦ by rw [hg.2 i]; exact isUnit_one⟩

theorem cLowerUnitriangular_subset_cLowerBorel {R : Type*} [CommRing R] (n : ℕ) :
    cLowerUnitriangular n R ⊆ cLowerBorel n R := fun _ hg ↦
  ⟨hg.1, fun i ↦ by rw [hg.2 i]; exact isUnit_one⟩

/-- $N_+^c(n) \cap N_-^c(n) = \{I(n)\}$ (§5.1, L878). -/
theorem cUpperUnitriangular_inter_cLowerUnitriangular {R : Type*} [CommRing R] (n : ℕ) :
    cUpperUnitriangular n R ∩ cLowerUnitriangular n R = {antiDiagPermGL n R} := by
  ext g
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, cUpperUnitriangular, cLowerUnitriangular,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hu, h1⟩, ⟨hl, _⟩⟩
    apply Units.ext
    ext i j
    rw [coe_antiDiagPermGL_apply]
    by_cases hij : i = j.rev
    · subst hij
      simpa only [Fin.rev_rev, ↓reduceIte] using h1 j.rev
    · have hne : i.val + j.val ≠ n - 1 := by
        intro heq
        apply hij
        ext
        rw [Fin.val_rev]
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hij, ↓reduceIte]
        exact hl i j hlt
      · simp only [hij, ↓reduceIte]
        exact hu i j hgt
  · rintro rfl
    refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
    · have hne : i ≠ j.rev := Fin.ne_of_val_ne (by rw [Fin.val_rev]; omega)
      simp [hne]
    · simp
    · have hne : i ≠ j.rev := Fin.ne_of_val_ne (by rw [Fin.val_rev]; omega)
      simp [hne]
    · simp

end QuaternityDefs

/-! ### 2. Quaternity Square Bijections (§5.3) -/

section QuaternityBijections

private lemma isUnit_diag_of_isUpperTriangular {R : Type*} [CommRing R] {n : ℕ}
    {g : GL (Fin n) R} (hu : (g : Matrix (Fin n) (Fin n) R).IsUpperTriangular) (i : Fin n) :
    IsUnit ((g : Matrix (Fin n) (Fin n) R) i i) := by
  have hdet : IsUnit (g : Matrix (Fin n) (Fin n) R).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  rw [Matrix.det_of_isUpperTriangular (M := (g : Matrix (Fin n) (Fin n) R)) hu,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hdet
  exact isUnit_of_mul_isUnit_left hdet

private lemma isUnit_diag_of_isLowerTriangular {R : Type*} [CommRing R] {n : ℕ}
    {g : GL (Fin n) R} (hl : (g : Matrix (Fin n) (Fin n) R).IsLowerTriangular) (i : Fin n) :
    IsUnit ((g : Matrix (Fin n) (Fin n) R) i i) := by
  have hdet : IsUnit (g : Matrix (Fin n) (Fin n) R).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  rw [Matrix.det_of_isLowerTriangular (g : Matrix (Fin n) (Fin n) R) hl,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hdet
  exact isUnit_of_mul_isUnit_left hdet

private lemma rev_lt_rev_iff {n : ℕ} {a b : Fin n} : a.rev < b.rev ↔ b < a := by
  simp only [Fin.lt_def, Fin.val_rev]
  omega

private lemma rev_lt_iff {n : ℕ} {a b : Fin n} : a.rev < b ↔ b.rev < a := by
  simp only [Fin.lt_def, Fin.val_rev]
  omega

private lemma lt_rev_iff {n : ℕ} {a b : Fin n} : a < b.rev ↔ b < a.rev := by
  simp only [Fin.lt_def, Fin.val_rev]
  omega

theorem antiDiagPermGL_mul_mem_cLowerBorel_iff {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    antiDiagPermGL n R * g ∈ cLowerBorel n R ↔ g ∈ upperTriangularGroup (Fin n) R := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, cLowerBorel, Set.mem_ofPred_eq,
    isCLowerTriangular_iff_rev]
  constructor
  · rintro ⟨hl, _⟩ i j hij
    simpa [coe_antiDiagPermGL_mul_apply] using hl i.rev j (rev_lt_rev_iff.mpr hij)
  · intro hu
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [coe_antiDiagPermGL_mul_apply]
      exact hu (lt_rev_iff.mp hij)
    · rw [coe_antiDiagPermGL_mul_apply]
      exact isUnit_diag_of_isUpperTriangular hu i.rev

theorem mul_antiDiagPermGL_mem_lowerTriangular_iff {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    g * antiDiagPermGL n R ∈ lowerTriangularGroup n R ↔ g ∈ cLowerBorel n R := by
  rw [mem_lowerTriangularGroup_iff, cLowerBorel, Set.mem_ofPred_eq, isCLowerTriangular_iff_rev]
  constructor
  · intro hl
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa [coe_mul_antiDiagPermGL_apply] using hl (OrderDual.toDual_lt_toDual.mpr hij)
    · simpa [coe_mul_antiDiagPermGL_apply] using isUnit_diag_of_isLowerTriangular hl i
  · rintro ⟨hl, _⟩ i j hij
    rw [coe_mul_antiDiagPermGL_apply]
    exact hl i j.rev (by simpa [Fin.rev_rev] using OrderDual.toDual_lt_toDual.mp hij)

theorem antiDiagPermGL_mul_mem_cUpperBorel_iff {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    antiDiagPermGL n R * g ∈ cUpperBorel n R ↔ g ∈ lowerTriangularGroup n R := by
  rw [mem_lowerTriangularGroup_iff, cUpperBorel, Set.mem_ofPred_eq, isCUpperTriangular_iff_rev]
  constructor
  · rintro ⟨hu, _⟩ i j hij
    simpa [coe_antiDiagPermGL_mul_apply] using
      hu i.rev j (rev_lt_rev_iff.mpr (OrderDual.toDual_lt_toDual.mp hij))
  · intro hl
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [coe_antiDiagPermGL_mul_apply]
      exact hl (OrderDual.toDual_lt_toDual.mpr (rev_lt_iff.mp hij))
    · rw [coe_antiDiagPermGL_mul_apply]
      exact isUnit_diag_of_isLowerTriangular hl i.rev

theorem mul_antiDiagPermGL_mem_upperTriangular_iff {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    g * antiDiagPermGL n R ∈ upperTriangularGroup (Fin n) R ↔ g ∈ cUpperBorel n R := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, cUpperBorel, Set.mem_ofPred_eq,
    isCUpperTriangular_iff_rev]
  constructor
  · intro hu
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have h := hu hij
      rw [coe_mul_antiDiagPermGL_apply] at h
      change (g : Matrix (Fin n) (Fin n) R) i j.rev.rev = 0 at h
      rwa [Fin.rev_rev] at h
    · simpa [coe_mul_antiDiagPermGL_apply] using isUnit_diag_of_isUpperTriangular hu i
  · rintro ⟨hu, _⟩ i j hij
    rw [coe_mul_antiDiagPermGL_apply]
    exact hu i j.rev (by simpa [Fin.rev_rev] using hij)

theorem antiDiagPermGL_mul_mem_cLowerUnitriangular_iff {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    antiDiagPermGL n R * g ∈ cLowerUnitriangular n R ↔ g ∈ upperUnitriangularGroup (Fin n) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    cLowerUnitriangular, Set.mem_ofPred_eq, isCLowerTriangular_iff_rev]
  constructor
  · rintro ⟨hl, h1⟩
    exact ⟨fun i j hij ↦ by
        simpa [coe_antiDiagPermGL_mul_apply] using hl i.rev j (rev_lt_rev_iff.mpr hij),
      fun i ↦ by simpa [coe_antiDiagPermGL_mul_apply] using h1 i.rev⟩
  · rintro ⟨hu, h1⟩
    exact ⟨fun i j hij ↦ by rw [coe_antiDiagPermGL_mul_apply]; exact hu (lt_rev_iff.mp hij),
      fun i ↦ by rw [coe_antiDiagPermGL_mul_apply]; exact h1 i.rev⟩

theorem mul_antiDiagPermGL_mem_lowerUnitriangular_iff {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    g * antiDiagPermGL n R ∈ lowerUnitriangularGroup n R ↔ g ∈ cLowerUnitriangular n R := by
  rw [mem_lowerUnitriangularGroup_iff, cLowerUnitriangular, Set.mem_ofPred_eq,
    isCLowerTriangular_iff_rev]
  constructor
  · rintro ⟨hl, h1⟩
    exact ⟨fun i j hij ↦ by
        simpa [coe_mul_antiDiagPermGL_apply] using hl (OrderDual.toDual_lt_toDual.mpr hij),
      fun i ↦ by simpa [coe_mul_antiDiagPermGL_apply] using h1 i⟩
  · rintro ⟨hl, h1⟩
    exact ⟨fun i j hij ↦ by
        rw [coe_mul_antiDiagPermGL_apply]
        exact hl i j.rev (by simpa [Fin.rev_rev] using OrderDual.toDual_lt_toDual.mp hij),
      fun i ↦ by rw [coe_mul_antiDiagPermGL_apply]; exact h1 i⟩

theorem antiDiagPermGL_mul_mem_cUpperUnitriangular_iff {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    antiDiagPermGL n R * g ∈ cUpperUnitriangular n R ↔ g ∈ lowerUnitriangularGroup n R := by
  rw [mem_lowerUnitriangularGroup_iff, cUpperUnitriangular, Set.mem_ofPred_eq,
    isCUpperTriangular_iff_rev]
  constructor
  · rintro ⟨hu, h1⟩
    exact ⟨fun i j hij ↦ by
        simpa [coe_antiDiagPermGL_mul_apply] using
          hu i.rev j (rev_lt_rev_iff.mpr (OrderDual.toDual_lt_toDual.mp hij)),
      fun i ↦ by simpa [coe_antiDiagPermGL_mul_apply] using h1 i.rev⟩
  · rintro ⟨hl, h1⟩
    exact ⟨fun i j hij ↦ by
        rw [coe_antiDiagPermGL_mul_apply]
        exact hl (OrderDual.toDual_lt_toDual.mpr (rev_lt_iff.mp hij)),
      fun i ↦ by rw [coe_antiDiagPermGL_mul_apply]; exact h1 i.rev⟩

theorem mul_antiDiagPermGL_mem_upperUnitriangular_iff {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    g * antiDiagPermGL n R ∈ upperUnitriangularGroup (Fin n) R ↔ g ∈ cUpperUnitriangular n R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    cUpperUnitriangular, Set.mem_ofPred_eq, isCUpperTriangular_iff_rev]
  constructor
  · rintro ⟨hu, h1⟩
    exact ⟨fun i j hij ↦ by
        have h := hu hij
        rw [coe_mul_antiDiagPermGL_apply] at h
        change (g : Matrix (Fin n) (Fin n) R) i j.rev.rev = 0 at h
        rwa [Fin.rev_rev] at h,
      fun i ↦ by simpa [coe_mul_antiDiagPermGL_apply] using h1 i⟩
  · rintro ⟨hu, h1⟩
    exact ⟨fun i j hij ↦ by
        rw [coe_mul_antiDiagPermGL_apply]
        exact hu i j.rev (by simpa [Fin.rev_rev] using hij),
      fun i ↦ by rw [coe_mul_antiDiagPermGL_apply]; exact h1 i⟩

/-- Left arrow $L : B_+(n) \xrightarrow{\sim} B_-^c(n)$ of the quaternity square (L914). -/
noncomputable def quaternityLeftBPlus (n : ℕ) (R : Type*) [CommRing R] :
    upperTriangularGroup (Fin n) R ≃ cLowerBorel n R where
  toFun g := ⟨antiDiagPermGL n R * g.1, (antiDiagPermGL_mul_mem_cLowerBorel_iff n).mpr g.2⟩
  invFun y := ⟨antiDiagPermGL n R * y.1, (antiDiagPermGL_mul_mem_cLowerBorel_iff n).mp <| by
    simp [← mul_assoc]⟩
  left_inv g := Subtype.ext <| by simp [← mul_assoc]
  right_inv y := Subtype.ext <| by simp [← mul_assoc]

/-- Right arrow $R : B_-^c(n) \xrightarrow{\sim} B_-(n)$ of the quaternity square (L915). -/
noncomputable def quaternityRightCBMinus (n : ℕ) (R : Type*) [CommRing R] :
    cLowerBorel n R ≃ lowerTriangularGroup n R where
  toFun y := ⟨y.1 * antiDiagPermGL n R, (mul_antiDiagPermGL_mem_lowerTriangular_iff n).mpr y.2⟩
  invFun z := ⟨z.1 * antiDiagPermGL n R, (mul_antiDiagPermGL_mem_lowerTriangular_iff n).mp <| by
    simp [mul_assoc]⟩
  left_inv y := Subtype.ext <| by simp [mul_assoc]
  right_inv z := Subtype.ext <| by simp [mul_assoc]

/-- Bottom arrow $L : B_-(n) \xrightarrow{\sim} B_+^c(n)$ of the quaternity square (L916). -/
noncomputable def quaternityLeftBMinus (n : ℕ) (R : Type*) [CommRing R] :
    lowerTriangularGroup n R ≃ cUpperBorel n R where
  toFun z := ⟨antiDiagPermGL n R * z.1, (antiDiagPermGL_mul_mem_cUpperBorel_iff n).mpr z.2⟩
  invFun x := ⟨antiDiagPermGL n R * x.1, (antiDiagPermGL_mul_mem_cUpperBorel_iff n).mp <| by
    simp [← mul_assoc]⟩
  left_inv z := Subtype.ext <| by simp [← mul_assoc]
  right_inv x := Subtype.ext <| by simp [← mul_assoc]

/-- Left vertical arrow $R : B_+^c(n) \xrightarrow{\sim} B_+(n)$ of the quaternity square
(L915). -/
noncomputable def quaternityRightCBPlus (n : ℕ) (R : Type*) [CommRing R] :
    cUpperBorel n R ≃ upperTriangularGroup (Fin n) R where
  toFun x := ⟨x.1 * antiDiagPermGL n R, (mul_antiDiagPermGL_mem_upperTriangular_iff n).mpr x.2⟩
  invFun g := ⟨g.1 * antiDiagPermGL n R, (mul_antiDiagPermGL_mem_upperTriangular_iff n).mp <| by
    simp [mul_assoc]⟩
  left_inv x := Subtype.ext <| by simp [mul_assoc]
  right_inv g := Subtype.ext <| by simp [mul_assoc]

/-- The full 4-cycle composition around the $B$-quaternity square is the identity (L919). -/
theorem quaternity_cycle_BPlus {R : Type*} [CommRing R] (n : ℕ)
    (g : upperTriangularGroup (Fin n) R) :
    quaternityRightCBPlus n R (quaternityLeftBMinus n R
      (quaternityRightCBMinus n R (quaternityLeftBPlus n R g))) = g := by
  ext i j
  simp only [quaternityRightCBPlus, quaternityLeftBMinus, quaternityRightCBMinus,
    quaternityLeftBPlus, Equiv.coe_fn_mk, coe_mul_antiDiagPermGL_apply,
    coe_antiDiagPermGL_mul_apply, Fin.rev_rev]

/-- Left $N$-quaternity bijection $L : N_+(n) \xrightarrow{\sim} N_-^c(n)$ (§5.3, L923). -/
noncomputable def quaternityLeftNPlus (n : ℕ) (R : Type*) [CommRing R] :
    upperUnitriangularGroup (Fin n) R ≃ cLowerUnitriangular n R where
  toFun g := ⟨antiDiagPermGL n R * g.1, (antiDiagPermGL_mul_mem_cLowerUnitriangular_iff n).mpr g.2⟩
  invFun y := ⟨antiDiagPermGL n R * y.1,
    (antiDiagPermGL_mul_mem_cLowerUnitriangular_iff n).mp <| by simp [← mul_assoc]⟩
  left_inv g := Subtype.ext <| by simp [← mul_assoc]
  right_inv y := Subtype.ext <| by simp [← mul_assoc]

/-- Right $N$-quaternity bijection $R : N_-^c(n) \xrightarrow{\sim} N_-(n)$ (§5.3, L923). -/
noncomputable def quaternityRightCNMinus (n : ℕ) (R : Type*) [CommRing R] :
    cLowerUnitriangular n R ≃ lowerUnitriangularGroup n R where
  toFun y := ⟨y.1 * antiDiagPermGL n R, (mul_antiDiagPermGL_mem_lowerUnitriangular_iff n).mpr y.2⟩
  invFun z := ⟨z.1 * antiDiagPermGL n R,
    (mul_antiDiagPermGL_mem_lowerUnitriangular_iff n).mp <| by simp [mul_assoc]⟩
  left_inv y := Subtype.ext <| by simp [mul_assoc]
  right_inv z := Subtype.ext <| by simp [mul_assoc]

/-- Bottom $N$-quaternity bijection $L : N_-(n) \xrightarrow{\sim} N_+^c(n)$ (§5.3, L923). -/
noncomputable def quaternityLeftNMinus (n : ℕ) (R : Type*) [CommRing R] :
    lowerUnitriangularGroup n R ≃ cUpperUnitriangular n R where
  toFun z := ⟨antiDiagPermGL n R * z.1, (antiDiagPermGL_mul_mem_cUpperUnitriangular_iff n).mpr z.2⟩
  invFun x := ⟨antiDiagPermGL n R * x.1,
    (antiDiagPermGL_mul_mem_cUpperUnitriangular_iff n).mp <| by simp [← mul_assoc]⟩
  left_inv z := Subtype.ext <| by simp [← mul_assoc]
  right_inv x := Subtype.ext <| by simp [← mul_assoc]

/-- Left vertical $N$-quaternity bijection $R : N_+^c(n) \xrightarrow{\sim} N_+(n)$
(§5.3, L923). -/
noncomputable def quaternityRightCNPlus (n : ℕ) (R : Type*) [CommRing R] :
    cUpperUnitriangular n R ≃ upperUnitriangularGroup (Fin n) R where
  toFun x := ⟨x.1 * antiDiagPermGL n R, (mul_antiDiagPermGL_mem_upperUnitriangular_iff n).mpr x.2⟩
  invFun g := ⟨g.1 * antiDiagPermGL n R,
    (mul_antiDiagPermGL_mem_upperUnitriangular_iff n).mp <| by simp [mul_assoc]⟩
  left_inv x := Subtype.ext <| by simp [mul_assoc]
  right_inv g := Subtype.ext <| by simp [mul_assoc]

/-- The full 4-cycle composition around the $N$-quaternity square is the identity (L923). -/
theorem quaternity_cycle_NPlus {R : Type*} [CommRing R] (n : ℕ)
    (g : upperUnitriangularGroup (Fin n) R) :
    quaternityRightCNPlus n R (quaternityLeftNMinus n R
      (quaternityRightCNMinus n R (quaternityLeftNPlus n R g))) = g := by
  ext i j
  simp only [quaternityRightCNPlus, quaternityLeftNMinus, quaternityRightCNMinus,
    quaternityLeftNPlus, Equiv.coe_fn_mk, coe_mul_antiDiagPermGL_apply,
    coe_antiDiagPermGL_mul_apply, Fin.rev_rev]

end QuaternityBijections

/-! ### 3. Bitorsor Actions on $B_\pm^c(n)$ and $N_\pm^c(n)$ (§5.4) -/

section QuaternityTorsors

variable {R : Type*} [CommRing R]

/-- Left $B_+(n)$-action on $B_-^c(n)$ transported along $L = L_{I(n)}$ (L928). -/
noncomputable def cLowerBorelLeftSMul (n : ℕ) (x : upperTriangularGroup (Fin n) R)
    (y : cLowerBorel n R) : cLowerBorel n R :=
  quaternityLeftBPlus n R (x * (quaternityLeftBPlus n R).symm y)

/-- Quotient map for the left $B_+(n)$-torsor on $B_-^c(n)$. -/
noncomputable def cLowerBorelLeftSDiv (n : ℕ) (y₁ y₂ : cLowerBorel n R) :
    upperTriangularGroup (Fin n) R :=
  (quaternityLeftBPlus n R).symm y₁ * ((quaternityLeftBPlus n R).symm y₂)⁻¹

/-- Left $B_+(n)$-torsor structure on $B_-^c(n)$ (§5.4, L930). -/
noncomputable abbrev cLowerBorelLeftTorsor (n : ℕ) :
    Torsor (upperTriangularGroup (Fin n) R) (cLowerBorel n R) where
  smul := cLowerBorelLeftSMul n
  sdiv := cLowerBorelLeftSDiv n
  one_smul y := by change cLowerBorelLeftSMul n 1 y = y; simp [cLowerBorelLeftSMul]
  mul_smul x₁ x₂ y := by
    change cLowerBorelLeftSMul n (x₁ * x₂) y =
      cLowerBorelLeftSMul n x₁ (cLowerBorelLeftSMul n x₂ y)
    simp [cLowerBorelLeftSMul, mul_assoc]
  nonempty := ⟨quaternityLeftBPlus n R 1⟩
  sdiv_smul' y₁ y₂ := by
    change cLowerBorelLeftSMul n (cLowerBorelLeftSDiv n y₁ y₂) y₂ = y₁
    simp [cLowerBorelLeftSMul, cLowerBorelLeftSDiv]
  smul_sdiv' x y := by
    change cLowerBorelLeftSDiv n (cLowerBorelLeftSMul n x y) y = x
    simp [cLowerBorelLeftSMul, cLowerBorelLeftSDiv]

/-- Right $B_-(n)$-action on $B_-^c(n)$ transported along $R = R_{I(n)}$ (L928). -/
noncomputable def cLowerBorelRightSMul (n : ℕ) (z : (lowerTriangularGroup n R)ᵐᵒᵖ)
    (y : cLowerBorel n R) : cLowerBorel n R :=
  (quaternityRightCBMinus n R).symm (quaternityRightCBMinus n R y * z.unop)

/-- Quotient map for the right $B_-(n)$-torsor on $B_-^c(n)$. -/
noncomputable def cLowerBorelRightSDiv (n : ℕ) (y₁ y₂ : cLowerBorel n R) :
    (lowerTriangularGroup n R)ᵐᵒᵖ :=
  MulOpposite.op ((quaternityRightCBMinus n R y₂)⁻¹ * quaternityRightCBMinus n R y₁)

/-- Right $B_-(n)$-torsor structure on $B_-^c(n)$ (§5.4, L930). -/
noncomputable abbrev cLowerBorelRightTorsor (n : ℕ) :
    Torsor (lowerTriangularGroup n R)ᵐᵒᵖ (cLowerBorel n R) where
  smul := cLowerBorelRightSMul n
  sdiv := cLowerBorelRightSDiv n
  one_smul y := by change cLowerBorelRightSMul n 1 y = y; simp [cLowerBorelRightSMul]
  mul_smul z₁ z₂ y := by
    change cLowerBorelRightSMul n (z₁ * z₂) y =
      cLowerBorelRightSMul n z₁ (cLowerBorelRightSMul n z₂ y)
    simp [cLowerBorelRightSMul, mul_assoc]
  nonempty := ⟨quaternityLeftBPlus n R 1⟩
  sdiv_smul' y₁ y₂ := by
    change cLowerBorelRightSMul n (cLowerBorelRightSDiv n y₁ y₂) y₂ = y₁
    simp [cLowerBorelRightSMul, cLowerBorelRightSDiv]
  smul_sdiv' z y := by
    change cLowerBorelRightSDiv n (cLowerBorelRightSMul n z y) y = z
    simp [cLowerBorelRightSMul, cLowerBorelRightSDiv]

/-- The left $B_+(n)$-action and right $B_-(n)$-action on $B_-^c(n)$ commute, making $B_-^c(n)$ a
$(B_+(n), B_-(n))$-bitorsor in Giraud's sense (§5.4, L930–932). -/
theorem cLowerBorel_smul_comm (n : ℕ) (x : upperTriangularGroup (Fin n) R)
    (z : (lowerTriangularGroup n R)ᵐᵒᵖ) (y : cLowerBorel n R) :
    cLowerBorelLeftSMul n x (cLowerBorelRightSMul n z y) =
      cLowerBorelRightSMul n z (cLowerBorelLeftSMul n x y) := by
  ext i j
  simp only [cLowerBorelLeftSMul, cLowerBorelRightSMul, quaternityLeftBPlus,
    quaternityRightCBMinus, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Subgroup.coe_mul,
    Units.val_mul, mul_assoc]

/-- Bundled `SMulCommClass` witness for the $(B_+(n), B_-(n))$-bitorsor $B_-^c(n)$. -/
theorem cLowerBorel_smulCommClass (n : ℕ) :
    @SMulCommClass (upperTriangularGroup (Fin n) R) (lowerTriangularGroup n R)ᵐᵒᵖ
      (cLowerBorel n R) ⟨cLowerBorelLeftSMul n⟩ ⟨cLowerBorelRightSMul n⟩ :=
  @SMulCommClass.mk _ _ _ ⟨cLowerBorelLeftSMul n⟩ ⟨cLowerBorelRightSMul n⟩
    (cLowerBorel_smul_comm n)

/-- Left $B_-(n)$-action on $B_+^c(n)$ transported along $L = L_{I(n)}$ (L938). -/
noncomputable def cUpperBorelLeftSMul (n : ℕ) (x : lowerTriangularGroup n R)
    (y : cUpperBorel n R) : cUpperBorel n R :=
  quaternityLeftBMinus n R (x * (quaternityLeftBMinus n R).symm y)

/-- Quotient map for the left $B_-(n)$-torsor on $B_+^c(n)$. -/
noncomputable def cUpperBorelLeftSDiv (n : ℕ) (y₁ y₂ : cUpperBorel n R) :
    lowerTriangularGroup n R :=
  (quaternityLeftBMinus n R).symm y₁ * ((quaternityLeftBMinus n R).symm y₂)⁻¹

/-- Left $B_-(n)$-torsor structure on $B_+^c(n)$ (§5.4, L938). -/
noncomputable abbrev cUpperBorelLeftTorsor (n : ℕ) :
    Torsor (lowerTriangularGroup n R) (cUpperBorel n R) where
  smul := cUpperBorelLeftSMul n
  sdiv := cUpperBorelLeftSDiv n
  one_smul y := by change cUpperBorelLeftSMul n 1 y = y; simp [cUpperBorelLeftSMul]
  mul_smul x₁ x₂ y := by
    change cUpperBorelLeftSMul n (x₁ * x₂) y =
      cUpperBorelLeftSMul n x₁ (cUpperBorelLeftSMul n x₂ y)
    simp [cUpperBorelLeftSMul, mul_assoc]
  nonempty := ⟨quaternityLeftBMinus n R 1⟩
  sdiv_smul' y₁ y₂ := by
    change cUpperBorelLeftSMul n (cUpperBorelLeftSDiv n y₁ y₂) y₂ = y₁
    simp [cUpperBorelLeftSMul, cUpperBorelLeftSDiv]
  smul_sdiv' x y := by
    change cUpperBorelLeftSDiv n (cUpperBorelLeftSMul n x y) y = x
    simp [cUpperBorelLeftSMul, cUpperBorelLeftSDiv]

/-- Right $B_+(n)$-action on $B_+^c(n)$ transported along $R = R_{I(n)}$ (L938). -/
noncomputable def cUpperBorelRightSMul (n : ℕ) (z : (upperTriangularGroup (Fin n) R)ᵐᵒᵖ)
    (y : cUpperBorel n R) : cUpperBorel n R :=
  (quaternityRightCBPlus n R).symm (quaternityRightCBPlus n R y * z.unop)

/-- Quotient map for the right $B_+(n)$-torsor on $B_+^c(n)$. -/
noncomputable def cUpperBorelRightSDiv (n : ℕ) (y₁ y₂ : cUpperBorel n R) :
    (upperTriangularGroup (Fin n) R)ᵐᵒᵖ :=
  MulOpposite.op ((quaternityRightCBPlus n R y₂)⁻¹ * quaternityRightCBPlus n R y₁)

/-- Right $B_+(n)$-torsor structure on $B_+^c(n)$ (§5.4, L938). -/
noncomputable abbrev cUpperBorelRightTorsor (n : ℕ) :
    Torsor (upperTriangularGroup (Fin n) R)ᵐᵒᵖ (cUpperBorel n R) where
  smul := cUpperBorelRightSMul n
  sdiv := cUpperBorelRightSDiv n
  one_smul y := by change cUpperBorelRightSMul n 1 y = y; simp [cUpperBorelRightSMul]
  mul_smul z₁ z₂ y := by
    change cUpperBorelRightSMul n (z₁ * z₂) y =
      cUpperBorelRightSMul n z₁ (cUpperBorelRightSMul n z₂ y)
    simp [cUpperBorelRightSMul, mul_assoc]
  nonempty := ⟨quaternityLeftBMinus n R 1⟩
  sdiv_smul' y₁ y₂ := by
    change cUpperBorelRightSMul n (cUpperBorelRightSDiv n y₁ y₂) y₂ = y₁
    simp [cUpperBorelRightSMul, cUpperBorelRightSDiv]
  smul_sdiv' z y := by
    change cUpperBorelRightSDiv n (cUpperBorelRightSMul n z y) y = z
    simp [cUpperBorelRightSMul, cUpperBorelRightSDiv]

/-- The left $B_-(n)$-action and right $B_+(n)$-action on $B_+^c(n)$ commute, making $B_+^c(n)$ a
$(B_-(n), B_+(n))$-bitorsor (§5.4, L938). -/
theorem cUpperBorel_smul_comm (n : ℕ) (x : lowerTriangularGroup n R)
    (z : (upperTriangularGroup (Fin n) R)ᵐᵒᵖ) (y : cUpperBorel n R) :
    cUpperBorelLeftSMul n x (cUpperBorelRightSMul n z y) =
      cUpperBorelRightSMul n z (cUpperBorelLeftSMul n x y) := by
  ext i j
  simp only [cUpperBorelLeftSMul, cUpperBorelRightSMul, quaternityLeftBMinus,
    quaternityRightCBPlus, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Subgroup.coe_mul,
    Units.val_mul, mul_assoc]

/-- Bundled `SMulCommClass` witness for the $(B_-(n), B_+(n))$-bitorsor $B_+^c(n)$. -/
theorem cUpperBorel_smulCommClass (n : ℕ) :
    @SMulCommClass (lowerTriangularGroup n R) (upperTriangularGroup (Fin n) R)ᵐᵒᵖ
      (cUpperBorel n R) ⟨cUpperBorelLeftSMul n⟩ ⟨cUpperBorelRightSMul n⟩ :=
  @SMulCommClass.mk _ _ _ ⟨cUpperBorelLeftSMul n⟩ ⟨cUpperBorelRightSMul n⟩
    (cUpperBorel_smul_comm n)

/-- Left $N_+(n)$-action on $N_-^c(n)$ (L946). -/
noncomputable def cLowerUnitriangularLeftSMul (n : ℕ) (x : upperUnitriangularGroup (Fin n) R)
    (y : cLowerUnitriangular n R) : cLowerUnitriangular n R :=
  quaternityLeftNPlus n R (x * (quaternityLeftNPlus n R).symm y)

/-- Quotient map for the left $N_+(n)$-torsor on $N_-^c(n)$. -/
noncomputable def cLowerUnitriangularLeftSDiv (n : ℕ) (y₁ y₂ : cLowerUnitriangular n R) :
    upperUnitriangularGroup (Fin n) R :=
  (quaternityLeftNPlus n R).symm y₁ * ((quaternityLeftNPlus n R).symm y₂)⁻¹

/-- Left $N_+(n)$-torsor structure on $N_-^c(n)$ (L946). -/
noncomputable abbrev cLowerUnitriangularLeftTorsor (n : ℕ) :
    Torsor (upperUnitriangularGroup (Fin n) R) (cLowerUnitriangular n R) where
  smul := cLowerUnitriangularLeftSMul n
  sdiv := cLowerUnitriangularLeftSDiv n
  one_smul y := by change cLowerUnitriangularLeftSMul n 1 y = y; simp [cLowerUnitriangularLeftSMul]
  mul_smul x₁ x₂ y := by
    change cLowerUnitriangularLeftSMul n (x₁ * x₂) y =
      cLowerUnitriangularLeftSMul n x₁ (cLowerUnitriangularLeftSMul n x₂ y)
    simp [cLowerUnitriangularLeftSMul, mul_assoc]
  nonempty := ⟨quaternityLeftNPlus n R 1⟩
  sdiv_smul' y₁ y₂ := by
    change cLowerUnitriangularLeftSMul n (cLowerUnitriangularLeftSDiv n y₁ y₂) y₂ = y₁
    simp [cLowerUnitriangularLeftSMul, cLowerUnitriangularLeftSDiv]
  smul_sdiv' x y := by
    change cLowerUnitriangularLeftSDiv n (cLowerUnitriangularLeftSMul n x y) y = x
    simp [cLowerUnitriangularLeftSMul, cLowerUnitriangularLeftSDiv]

/-- Right $N_-(n)$-action on $N_-^c(n)$ (L946). -/
noncomputable def cLowerUnitriangularRightSMul (n : ℕ) (z : (lowerUnitriangularGroup n R)ᵐᵒᵖ)
    (y : cLowerUnitriangular n R) : cLowerUnitriangular n R :=
  (quaternityRightCNMinus n R).symm (quaternityRightCNMinus n R y * z.unop)

/-- Quotient map for the right $N_-(n)$-torsor on $N_-^c(n)$. -/
noncomputable def cLowerUnitriangularRightSDiv (n : ℕ) (y₁ y₂ : cLowerUnitriangular n R) :
    (lowerUnitriangularGroup n R)ᵐᵒᵖ :=
  MulOpposite.op ((quaternityRightCNMinus n R y₂)⁻¹ * quaternityRightCNMinus n R y₁)

/-- Right $N_-(n)$-torsor structure on $N_-^c(n)$ (L946). -/
noncomputable abbrev cLowerUnitriangularRightTorsor (n : ℕ) :
    Torsor (lowerUnitriangularGroup n R)ᵐᵒᵖ (cLowerUnitriangular n R) where
  smul := cLowerUnitriangularRightSMul n
  sdiv := cLowerUnitriangularRightSDiv n
  one_smul y := by
    change cLowerUnitriangularRightSMul n 1 y = y
    simp [cLowerUnitriangularRightSMul]
  mul_smul z₁ z₂ y := by
    change cLowerUnitriangularRightSMul n (z₁ * z₂) y =
      cLowerUnitriangularRightSMul n z₁ (cLowerUnitriangularRightSMul n z₂ y)
    simp [cLowerUnitriangularRightSMul, mul_assoc]
  nonempty := ⟨quaternityLeftNPlus n R 1⟩
  sdiv_smul' y₁ y₂ := by
    change cLowerUnitriangularRightSMul n (cLowerUnitriangularRightSDiv n y₁ y₂) y₂ = y₁
    simp [cLowerUnitriangularRightSMul, cLowerUnitriangularRightSDiv]
  smul_sdiv' z y := by
    change cLowerUnitriangularRightSDiv n (cLowerUnitriangularRightSMul n z y) y = z
    simp [cLowerUnitriangularRightSMul, cLowerUnitriangularRightSDiv]

/-- $N_-^c(n)$ is an $(N_+(n), N_-(n))$-bitorsor (L946). -/
theorem cLowerUnitriangular_smul_comm (n : ℕ) (x : upperUnitriangularGroup (Fin n) R)
    (z : (lowerUnitriangularGroup n R)ᵐᵒᵖ) (y : cLowerUnitriangular n R) :
    cLowerUnitriangularLeftSMul n x (cLowerUnitriangularRightSMul n z y) =
      cLowerUnitriangularRightSMul n z (cLowerUnitriangularLeftSMul n x y) := by
  ext i j
  simp only [cLowerUnitriangularLeftSMul, cLowerUnitriangularRightSMul, quaternityLeftNPlus,
    quaternityRightCNMinus, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Subgroup.coe_mul,
    Units.val_mul, mul_assoc]

/-- Bundled `SMulCommClass` witness for the $(N_+(n), N_-(n))$-bitorsor $N_-^c(n)$. -/
theorem cLowerUnitriangular_smulCommClass (n : ℕ) :
    @SMulCommClass (upperUnitriangularGroup (Fin n) R) (lowerUnitriangularGroup n R)ᵐᵒᵖ
      (cLowerUnitriangular n R)
      ⟨cLowerUnitriangularLeftSMul n⟩ ⟨cLowerUnitriangularRightSMul n⟩ :=
  @SMulCommClass.mk _ _ _
    ⟨cLowerUnitriangularLeftSMul n⟩ ⟨cLowerUnitriangularRightSMul n⟩
    (cLowerUnitriangular_smul_comm n)

/-- Left $N_-(n)$-action on $N_+^c(n)$ (L946). -/
noncomputable def cUpperUnitriangularLeftSMul (n : ℕ) (x : lowerUnitriangularGroup n R)
    (y : cUpperUnitriangular n R) : cUpperUnitriangular n R :=
  quaternityLeftNMinus n R (x * (quaternityLeftNMinus n R).symm y)

/-- Quotient map for the left $N_-(n)$-torsor on $N_+^c(n)$. -/
noncomputable def cUpperUnitriangularLeftSDiv (n : ℕ) (y₁ y₂ : cUpperUnitriangular n R) :
    lowerUnitriangularGroup n R :=
  (quaternityLeftNMinus n R).symm y₁ * ((quaternityLeftNMinus n R).symm y₂)⁻¹

/-- Left $N_-(n)$-torsor structure on $N_+^c(n)$ (L946). -/
noncomputable abbrev cUpperUnitriangularLeftTorsor (n : ℕ) :
    Torsor (lowerUnitriangularGroup n R) (cUpperUnitriangular n R) where
  smul := cUpperUnitriangularLeftSMul n
  sdiv := cUpperUnitriangularLeftSDiv n
  one_smul y := by change cUpperUnitriangularLeftSMul n 1 y = y; simp [cUpperUnitriangularLeftSMul]
  mul_smul x₁ x₂ y := by
    change cUpperUnitriangularLeftSMul n (x₁ * x₂) y =
      cUpperUnitriangularLeftSMul n x₁ (cUpperUnitriangularLeftSMul n x₂ y)
    simp [cUpperUnitriangularLeftSMul, mul_assoc]
  nonempty := ⟨quaternityLeftNMinus n R 1⟩
  sdiv_smul' y₁ y₂ := by
    change cUpperUnitriangularLeftSMul n (cUpperUnitriangularLeftSDiv n y₁ y₂) y₂ = y₁
    simp [cUpperUnitriangularLeftSMul, cUpperUnitriangularLeftSDiv]
  smul_sdiv' x y := by
    change cUpperUnitriangularLeftSDiv n (cUpperUnitriangularLeftSMul n x y) y = x
    simp [cUpperUnitriangularLeftSMul, cUpperUnitriangularLeftSDiv]

/-- Right $N_+(n)$-action on $N_+^c(n)$ (L946). -/
noncomputable def cUpperUnitriangularRightSMul (n : ℕ) (z : (upperUnitriangularGroup (Fin n) R)ᵐᵒᵖ)
    (y : cUpperUnitriangular n R) : cUpperUnitriangular n R :=
  (quaternityRightCNPlus n R).symm (quaternityRightCNPlus n R y * z.unop)

/-- Quotient map for the right $N_+(n)$-torsor on $N_+^c(n)$. -/
noncomputable def cUpperUnitriangularRightSDiv (n : ℕ) (y₁ y₂ : cUpperUnitriangular n R) :
    (upperUnitriangularGroup (Fin n) R)ᵐᵒᵖ :=
  MulOpposite.op ((quaternityRightCNPlus n R y₂)⁻¹ * quaternityRightCNPlus n R y₁)

/-- Right $N_+(n)$-torsor structure on $N_+^c(n)$ (L946). -/
noncomputable abbrev cUpperUnitriangularRightTorsor (n : ℕ) :
    Torsor (upperUnitriangularGroup (Fin n) R)ᵐᵒᵖ (cUpperUnitriangular n R) where
  smul := cUpperUnitriangularRightSMul n
  sdiv := cUpperUnitriangularRightSDiv n
  one_smul y := by
    change cUpperUnitriangularRightSMul n 1 y = y
    simp [cUpperUnitriangularRightSMul]
  mul_smul z₁ z₂ y := by
    change cUpperUnitriangularRightSMul n (z₁ * z₂) y =
      cUpperUnitriangularRightSMul n z₁ (cUpperUnitriangularRightSMul n z₂ y)
    simp [cUpperUnitriangularRightSMul, mul_assoc]
  nonempty := ⟨quaternityLeftNMinus n R 1⟩
  sdiv_smul' y₁ y₂ := by
    change cUpperUnitriangularRightSMul n (cUpperUnitriangularRightSDiv n y₁ y₂) y₂ = y₁
    simp [cUpperUnitriangularRightSMul, cUpperUnitriangularRightSDiv]
  smul_sdiv' z y := by
    change cUpperUnitriangularRightSDiv n (cUpperUnitriangularRightSMul n z y) y = z
    simp [cUpperUnitriangularRightSMul, cUpperUnitriangularRightSDiv]

/-- $N_+^c(n)$ is an $(N_-(n), N_+(n))$-bitorsor (L946). -/
theorem cUpperUnitriangular_smul_comm (n : ℕ) (x : lowerUnitriangularGroup n R)
    (z : (upperUnitriangularGroup (Fin n) R)ᵐᵒᵖ) (y : cUpperUnitriangular n R) :
    cUpperUnitriangularLeftSMul n x (cUpperUnitriangularRightSMul n z y) =
      cUpperUnitriangularRightSMul n z (cUpperUnitriangularLeftSMul n x y) := by
  ext i j
  simp only [cUpperUnitriangularLeftSMul, cUpperUnitriangularRightSMul, quaternityLeftNMinus,
    quaternityRightCNPlus, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Subgroup.coe_mul,
    Units.val_mul, mul_assoc]

/-- Bundled `SMulCommClass` witness for the $(N_-(n), N_+(n))$-bitorsor $N_+^c(n)$. -/
theorem cUpperUnitriangular_smulCommClass (n : ℕ) :
    @SMulCommClass (lowerUnitriangularGroup n R) (upperUnitriangularGroup (Fin n) R)ᵐᵒᵖ
      (cUpperUnitriangular n R)
      ⟨cUpperUnitriangularLeftSMul n⟩ ⟨cUpperUnitriangularRightSMul n⟩ :=
  @SMulCommClass.mk _ _ _
    ⟨cUpperUnitriangularLeftSMul n⟩ ⟨cUpperUnitriangularRightSMul n⟩
    (cUpperUnitriangular_smul_comm n)

end QuaternityTorsors

end Papers.arxiv_2601_18039
