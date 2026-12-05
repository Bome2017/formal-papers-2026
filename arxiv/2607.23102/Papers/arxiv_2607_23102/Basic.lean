module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Wu and Hengyun Yang, "Local Derivations
   on a Block-type Lie Algebra", arXiv:2607.23102, https://arxiv.org/abs/2607.23102. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.LocalMaps
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finsupp.BigOperators

/-!
# Block-Type Lie Algebra, Derivations, Reflection Automorphism, and Coefficient Elimination

This module introduces the Block-type Lie algebra `Papers.arxiv_2607_23102.BlockTypeLie R` over
an arbitrary commutative ring `R`, spanned freely over `R` by the basis
`{L_{α,i} | α ∈ ℤ, i ∈ ℕ}` with Lie bracket
`[L_{α,i}, L_{β,j}] = (β (i + 1) - α (j + 1)) • L_{α + β, i + j}`, together with its coordinate
extraction API, the canonical outer grading derivation `D₀`, submodules of global and local
derivations, the reflection automorphism `σ₀`, and the coefficient elimination lemma over any
infinite field (specialized also to integer intervals and `ℂ`).

## Main declarations

* `Papers.arxiv_2607_23102.BlockTypeLie`, `Papers.arxiv_2607_23102.BlockTypeLie.toFinsuppEquiv`,
  `Papers.arxiv_2607_23102.BlockTypeLie.basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.basis`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff`,
  `Papers.arxiv_2607_23102.BlockTypeLie.support`: carrier, `R`-module and basis structure, and
  coefficient/support API.
* `Papers.arxiv_2607_23102.BlockTypeLie.instLieRing`,
  `Papers.arxiv_2607_23102.BlockTypeLie.instLieAlgebra`,
  `Papers.arxiv_2607_23102.BlockTypeLie.lie_basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_lie_basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_lie_basisElem_zero_left`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_lie_basisElem_zero_right`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_lie_basisElem_zero_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_zero_zero_lie`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_lie`,
  `Papers.arxiv_2607_23102.BlockTypeLie.not_isLieAbelian`: Lie algebra structure, bracket
  coordinate formulas, and non-abelianness.
* `Papers.arxiv_2607_23102.BlockTypeLie.outerDerD0`,
  `Papers.arxiv_2607_23102.BlockTypeLie.outerDerD0_basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_outerDerD0`,
  `Papers.arxiv_2607_23102.BlockTypeLie.outerDerD0_notMem_innerIdeal`: the outer grading
  derivation `D₀(L_{α,i}) = i • L_{α,i}`.
* `Papers.arxiv_2607_23102.derivationSubmodule`,
  `Papers.arxiv_2607_23102.localDerivationSubmodule`,
  `Papers.arxiv_2607_23102.derivationSubmodule_le_localDerivationSubmodule`: submodules of
  derivations and local derivations inside `L →ₗ[R] L`.
* `Papers.arxiv_2607_23102.BlockTypeLie.reflectionAut`,
  `Papers.arxiv_2607_23102.BlockTypeLie.reflectionAut_basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.isLocalDerivation_conj_reflectionAut`,
  `Papers.arxiv_2607_23102.BlockTypeLie.conj_reflectionAut_basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_conj_reflectionAut_basisElem`: the involutive
  reflection automorphism `σ₀(L_{α,i}) = -L_{-α,i}` and conjugation of local derivations.
* `Papers.arxiv_2607_23102.BlockTypeLie.coeff_elimination`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_elimination_int`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_elimination_complex`: coefficient elimination from
  parametrized tridiagonal recurrences over infinite fields and `ℂ`.

## Source correspondence

In `local_derivations_on_a_Block-type_Lie_algebra.tex`:
* Definition of the Block-type Lie algebra `ℬ` and its bracket:
  `Papers.arxiv_2607_23102.BlockTypeLie`,
  `Papers.arxiv_2607_23102.BlockTypeLie.basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.lie_basisElem`.
* `def:local-derivation`: `Papers.arxiv_2607_23102.derivationSubmodule`,
  `Papers.arxiv_2607_23102.localDerivationSubmodule`,
  `Papers.arxiv_2607_23102.derivationSubmodule_le_localDerivationSubmodule` (building on
  `LieDerivation.IsLocalDerivation`).
* `lem:conjugation-local-derivation`: reused via `LieDerivation.isLocalDerivation_conj_iff`.
* `coro-B`: `Papers.arxiv_2607_23102.BlockTypeLie.reflectionAut`,
  `Papers.arxiv_2607_23102.BlockTypeLie.reflectionAut_basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.isLocalDerivation_conj_reflectionAut`,
  `Papers.arxiv_2607_23102.BlockTypeLie.conj_reflectionAut_basisElem`.
* `lem-der` (definition and non-innerness of `D₀`):
  `Papers.arxiv_2607_23102.BlockTypeLie.outerDerD0`,
  `Papers.arxiv_2607_23102.BlockTypeLie.outerDerD0_basisElem`,
  `Papers.arxiv_2607_23102.BlockTypeLie.outerDerD0_notMem_innerIdeal`.
* `lem-coef-eli`: `Papers.arxiv_2607_23102.BlockTypeLie.coeff_elimination`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_elimination_int`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_elimination_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23102

section Submodules

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `R`-submodule of `L →ₗ[R] L` consisting of underlying linear maps of global Lie
derivations of `L`. -/
def derivationSubmodule : Submodule R (L →ₗ[R] L) where
  carrier := {T : L →ₗ[R] L | ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = T}
  add_mem' := by
    rintro _ _ ⟨D₁, rfl⟩ ⟨D₂, rfl⟩
    exact ⟨D₁ + D₂, rfl⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by
    rintro c _ ⟨D, rfl⟩
    exact ⟨c • D, rfl⟩

/-- Unfolded membership characterization for `derivationSubmodule`. -/
@[simp, grind =] theorem mem_derivationSubmodule_iff {T : L →ₗ[R] L} :
    T ∈ derivationSubmodule R L ↔ ∃ D : LieDerivation R L L, (D : L →ₗ[R] L) = T :=
  Iff.rfl

/-- The `R`-submodule of `L →ₗ[R] L` consisting of local Lie derivations of `L`. -/
def localDerivationSubmodule : Submodule R (L →ₗ[R] L) where
  carrier := {Δ : L →ₗ[R] L | LieDerivation.IsLocalDerivation Δ}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := LieDerivation.isLocalDerivation_zero
  smul_mem' c _ h := h.smul c

/-- Unfolded membership characterization for `localDerivationSubmodule`. -/
@[simp, grind =] theorem mem_localDerivationSubmodule_iff {Δ : L →ₗ[R] L} :
    Δ ∈ localDerivationSubmodule R L ↔ LieDerivation.IsLocalDerivation Δ :=
  Iff.rfl

/-- Every global Lie derivation belongs to `localDerivationSubmodule R L`. -/
theorem derivationSubmodule_le_localDerivationSubmodule :
    derivationSubmodule R L ≤ localDerivationSubmodule R L := by
  rintro T ⟨D, rfl⟩
  exact LieDerivation.isLocalDerivation_toLinearMap D

end Submodules

/-- The Block-type Lie algebra over a commutative ring `R`, represented as finitely supported
`R`-valued functions on `ℤ × ℕ` with basis elements `L_{α,i}` corresponding to `(α, i)`. -/
@[ext]
structure BlockTypeLie (R : Type*) [CommRing R] where
  /-- The underlying finitely supported coordinate function on `ℤ × ℕ`. -/
  toFinsupp : (ℤ × ℕ) →₀ R

namespace BlockTypeLie

section ModuleStructure

variable {R : Type*} [CommRing R]

/-- Zero element of `BlockTypeLie R`. -/
instance instZero : Zero (BlockTypeLie R) where
  zero := ⟨0⟩

/-- Addition on `BlockTypeLie R`. -/
noncomputable instance instAdd : Add (BlockTypeLie R) where
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩

/-- Negation on `BlockTypeLie R`. -/
noncomputable instance instNeg : Neg (BlockTypeLie R) where
  neg x := ⟨-x.toFinsupp⟩

/-- Subtraction on `BlockTypeLie R`. -/
noncomputable instance instSub : Sub (BlockTypeLie R) where
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩

/-- Natural-number scalar multiplication on `BlockTypeLie R`. -/
noncomputable instance instNSMul : SMul ℕ (BlockTypeLie R) where
  smul n x := ⟨n • x.toFinsupp⟩

/-- Integer scalar multiplication on `BlockTypeLie R`. -/
noncomputable instance instZSMul : SMul ℤ (BlockTypeLie R) where
  smul n x := ⟨n • x.toFinsupp⟩

/-- `R`-scalar multiplication on `BlockTypeLie R`. -/
noncomputable instance instSMul : SMul R (BlockTypeLie R) where
  smul r x := ⟨r • x.toFinsupp⟩

@[simp, grind =] theorem toFinsupp_zero : (0 : BlockTypeLie R).toFinsupp = 0 := rfl

@[simp, grind =] theorem toFinsupp_add (x y : BlockTypeLie R) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_neg (x : BlockTypeLie R) :
    (-x).toFinsupp = -x.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_sub (x y : BlockTypeLie R) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_nsmul (n : ℕ) (x : BlockTypeLie R) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_zsmul (n : ℤ) (x : BlockTypeLie R) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_smul (r : R) (x : BlockTypeLie R) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

/-- `AddCommGroup` structure on `BlockTypeLie R`, inherited coordinatewise from
`(ℤ × ℕ) →₀ R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BlockTypeLie R) where
  add_assoc a b c := by ext p; exact add_assoc _ _ _
  zero_add a := by ext p; exact zero_add _
  add_zero a := by ext p; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext p; simp
  nsmul_succ n a := by ext p; simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext p; simp
  zsmul_succ' n a := by ext p; simp [add_smul]
  zsmul_neg' n a := by ext p; simp [Int.negSucc_eq, add_smul, neg_add_rev]
  neg_add_cancel a := by ext p; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext p; exact sub_eq_add_neg _ _
  add_comm a b := by ext p; exact add_comm _ _

/-- `Module R` structure on `BlockTypeLie R`, inherited coordinatewise from
`(ℤ × ℕ) →₀ R`. -/
noncomputable instance instModule : Module R (BlockTypeLie R) where
  one_smul a := by ext p; simp
  mul_smul r s a := by ext p; simp [mul_smul]
  smul_zero r := by ext p; simp
  smul_add r a b := by ext p; simp
  add_smul r s a := by ext p; simp [add_smul]
  zero_smul a := by ext p; simp

end ModuleStructure

section BasisAndEquiv

variable (R : Type*) [CommRing R]

/-- The canonical `R`-linear equivalence identifying `BlockTypeLie R` with `(ℤ × ℕ) →₀ R`. -/
def toFinsuppEquiv : BlockTypeLie R ≃ₗ[R] ((ℤ × ℕ) →₀ R) where
  toFun := BlockTypeLie.toFinsupp
  invFun := BlockTypeLie.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The standard `R`-basis `{L_{α,i} | α ∈ ℤ, i ∈ ℕ}` of `BlockTypeLie R`. -/
noncomputable def basis : Module.Basis (ℤ × ℕ) R (BlockTypeLie R) :=
  Module.Basis.ofRepr (toFinsuppEquiv R)

end BasisAndEquiv

section Coordinates

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem toFinsuppEquiv_apply (x : BlockTypeLie R) :
    toFinsuppEquiv R x = x.toFinsupp := by
  rfl

@[simp, grind =] theorem toFinsuppEquiv_symm_apply (f : (ℤ × ℕ) →₀ R) :
    (toFinsuppEquiv R).symm f = ⟨f⟩ := by
  rfl

/-- The standard basis element `L_{α,i}` of `BlockTypeLie R`. -/
noncomputable def basisElem (α : ℤ) (i : ℕ) : BlockTypeLie R :=
  ⟨Finsupp.single (α, i) 1⟩

/-- Unfolded definition of `BlockTypeLie.basisElem`. -/
theorem basisElem_def (α : ℤ) (i : ℕ) :
    (basisElem α i : BlockTypeLie R) = ⟨Finsupp.single (α, i) 1⟩ := by
  rfl

@[simp, grind =] theorem toFinsupp_basisElem (α : ℤ) (i : ℕ) :
    (basisElem α i : BlockTypeLie R).toFinsupp = Finsupp.single (α, i) 1 := by
  rfl

/-- Evaluation of `BlockTypeLie.basis` on an index `(α, i)`. -/
@[simp, grind =] theorem basis_apply (α : ℤ) (i : ℕ) :
    basis R (α, i) = basisElem α i := by
  ext p
  change (Finsupp.single (α, i) (1 : R)) p = (Finsupp.single (α, i) (1 : R)) p
  rfl

/-- Over a nontrivial commutative ring `R`, `BlockTypeLie R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (BlockTypeLie R) :=
  ⟨⟨basisElem 0 0, 0, fun h ↦ by
    have h0 : ((basisElem 0 0 : BlockTypeLie R).toFinsupp) (0, 0) = 0 := by
      rw [h]; rfl
    simp [basisElem_def] at h0⟩⟩

/-- Coordinate extraction `x.coeff α i` returning the coefficient of `L_{α,i}` in `x`. -/
def coeff (x : BlockTypeLie R) (α : ℤ) (i : ℕ) : R :=
  x.toFinsupp (α, i)

/-- Unfolded definition of `BlockTypeLie.coeff`. -/
theorem coeff_def (x : BlockTypeLie R) (α : ℤ) (i : ℕ) :
    x.coeff α i = x.toFinsupp (α, i) := by
  rfl

/-- The finite support of `x : BlockTypeLie R` as a subset of `ℤ × ℕ`. -/
def support (x : BlockTypeLie R) : Finset (ℤ × ℕ) :=
  x.toFinsupp.support

/-- Unfolded definition of `BlockTypeLie.support`. -/
theorem support_def (x : BlockTypeLie R) : x.support = x.toFinsupp.support := by
  rfl

@[simp, grind =] theorem coeff_zero (α : ℤ) (i : ℕ) :
    (0 : BlockTypeLie R).coeff α i = 0 := by
  rfl

@[simp, grind =] theorem coeff_add (x y : BlockTypeLie R) (α : ℤ) (i : ℕ) :
    (x + y).coeff α i = x.coeff α i + y.coeff α i := by
  rfl

@[simp, grind =] theorem coeff_sub (x y : BlockTypeLie R) (α : ℤ) (i : ℕ) :
    (x - y).coeff α i = x.coeff α i - y.coeff α i := by
  rfl

@[simp, grind =] theorem coeff_neg (x : BlockTypeLie R) (α : ℤ) (i : ℕ) :
    (-x).coeff α i = -x.coeff α i := by
  rfl

@[simp, grind =] theorem coeff_smul (r : R) (x : BlockTypeLie R) (α : ℤ) (i : ℕ) :
    (r • x).coeff α i = r * x.coeff α i := by
  rfl

@[simp, grind =] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → BlockTypeLie R)
    (α : ℤ) (i : ℕ) :
    (∑ k ∈ s, f k).coeff α i = ∑ k ∈ s, (f k).coeff α i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem coeff_basisElem (α β : ℤ) (i j : ℕ) :
    (basisElem α i : BlockTypeLie R).coeff β j = if α = β ∧ i = j then 1 else 0 := by
  simp only [coeff_def, toFinsupp_basisElem, Finsupp.single_apply, Prod.mk.injEq]

/-- The `(α, i)`-coordinate of the standard basis element `basisElem α i` equals `1`. -/
@[grind =] theorem coeff_basisElem_self (α : ℤ) (i : ℕ) :
    (basisElem α i : BlockTypeLie R).coeff α i = 1 := by
  simp

/-- Any coordinate `(β, j) ≠ (α, i)` of the standard basis element `basisElem α i` vanishes. -/
theorem coeff_basisElem_ne {α β : ℤ} {i j : ℕ} (h : α ≠ β ∨ i ≠ j) :
    (basisElem α i : BlockTypeLie R).coeff β j = 0 := by
  rw [coeff_basisElem]
  have hne : ¬ (α = β ∧ i = j) := by
    rintro ⟨rfl, rfl⟩
    exact h.elim (fun hα ↦ hα rfl) (fun hi ↦ hi rfl)
  simp [hne]

/-- Two elements of `BlockTypeLie R` are equal iff all their coordinates agree. -/
theorem ext_coeff {x y : BlockTypeLie R} (h : ∀ α i, x.coeff α i = y.coeff α i) : x = y := by
  ext ⟨α, i⟩
  exact h α i

@[simp, grind =] theorem mem_support_iff (x : BlockTypeLie R) (α : ℤ) (i : ℕ) :
    (α, i) ∈ x.support ↔ x.coeff α i ≠ 0 := by
  simp [support_def, coeff_def, Finsupp.mem_support_iff]

/-- Every element of `BlockTypeLie R` expands as the finite sum over its support of
`x.coeff p.1 p.2 • basisElem p.1 p.2`. -/
theorem eq_sum_coeff_smul_basisElem (x : BlockTypeLie R) :
    x = ∑ p ∈ x.support, x.coeff p.1 p.2 • basisElem p.1 p.2 := by
  apply ext_coeff
  intro α i
  classical
  rw [coeff_sum]
  by_cases hmem : (α, i) ∈ x.support
  · rw [Finset.sum_eq_single (α, i)]
    · simp
    · intro p _ hp
      rw [coeff_smul, coeff_basisElem]
      have hne : ¬ (p.1 = α ∧ p.2 = i) := by
        rintro ⟨h1, h2⟩
        exact hp (Prod.ext h1 h2)
      simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : x.coeff α i = 0 := by
      rw [mem_support_iff] at hmem
      push Not at hmem
      exact hmem
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [coeff_smul, coeff_basisElem]
    have hne : ¬ (p.1 = α ∧ p.2 = i) := by
      rintro ⟨h1, h2⟩
      have hpeq : p = (α, i) := Prod.ext h1 h2
      exact hmem (hpeq ▸ hp)
    simp [hne]

/-- Every element of `BlockTypeLie R` has vanishing coefficients for sufficiently large second
index. -/
theorem exists_coeff_eq_zero_of_snd_gt (x : BlockTypeLie R) :
    ∃ N : ℕ, ∀ α : ℤ, ∀ i : ℕ, N < i → x.coeff α i = 0 := by
  refine ⟨x.support.sup Prod.snd, fun α i hi ↦ ?_⟩
  by_contra hne
  have hmem : (α, i) ∈ x.support := (mem_support_iff x α i).mpr hne
  have hle : i ≤ x.support.sup Prod.snd := Finset.le_sup (f := Prod.snd) hmem
  omega

/-- Every element of `BlockTypeLie R` has vanishing coefficients for sufficiently large absolute
value of the first index. -/
theorem exists_coeff_eq_zero_of_fst_abs_gt (x : BlockTypeLie R) :
    ∃ N : ℕ, ∀ α : ℤ, ∀ i : ℕ, (N : ℤ) < |α| → x.coeff α i = 0 := by
  let N : ℕ := x.support.sup (fun p : ℤ × ℕ ↦ p.1.natAbs)
  refine ⟨N, fun α i hi ↦ ?_⟩
  by_contra hne
  have hmem : (α, i) ∈ x.support := (mem_support_iff x α i).mpr hne
  have hle : α.natAbs ≤ N := Finset.le_sup (f := fun p : ℤ × ℕ ↦ p.1.natAbs) hmem
  have hle' : |α| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle
  omega

end Coordinates

section LieStructure

variable {R : Type*} [CommRing R]

private def structConst (p q : ℤ × ℕ) : ℤ :=
  q.1 * ((p.2 : ℤ) + 1) - p.1 * ((q.2 : ℤ) + 1)

private lemma structConst_jacobi (p q r : ℤ × ℕ) :
    structConst p (q.1 + r.1, q.2 + r.2) * structConst q r =
      structConst (p.1 + q.1, p.2 + q.2) r * structConst p q +
        structConst q (p.1 + r.1, p.2 + r.2) * structConst p r := by
  simp only [structConst, Nat.cast_add]; ring

/-- Lie bracket on `BlockTypeLie R`, given on basis elements by
`[L_{α,i}, L_{β,j}] = (β (i + 1) - α (j + 1)) • L_{α + β, i + j}`. -/
noncomputable instance instBracket : Bracket (BlockTypeLie R) (BlockTypeLie R) where
  bracket x y :=
    ⟨x.toFinsupp.sum fun p a ↦
      y.toFinsupp.sum fun q b ↦
        Finsupp.single (p.1 + q.1, p.2 + q.2)
          (((q.1 * ((p.2 : ℤ) + 1) - p.1 * ((q.2 : ℤ) + 1) : ℤ) : R) * (a * b))⟩

private lemma toFinsupp_lie (x y : BlockTypeLie R) :
    (⁅x, y⁆).toFinsupp =
      x.toFinsupp.sum fun p a ↦
        y.toFinsupp.sum fun q b ↦
          Finsupp.single (p.1 + q.1, p.2 + q.2) ((structConst p q : R) * (a * b)) := by
  rfl

private lemma lie_add_left (x y z : BlockTypeLie R) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  apply BlockTypeLie.ext
  rw [toFinsupp_add, toFinsupp_lie, toFinsupp_lie, toFinsupp_lie, toFinsupp_add]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun p a b ↦ ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rw [← Finsupp.single_add, add_mul, mul_add]

private lemma lie_add_right (x y z : BlockTypeLie R) :
    ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  apply BlockTypeLie.ext
  rw [toFinsupp_add, toFinsupp_lie, toFinsupp_lie, toFinsupp_lie, toFinsupp_add]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun q b c ↦ ?_)
  rw [← Finsupp.single_add, mul_add, mul_add]

private lemma lie_smul_left (r : R) (x y : BlockTypeLie R) :
    ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  apply BlockTypeLie.ext
  rw [toFinsupp_smul, toFinsupp_lie, toFinsupp_lie, toFinsupp_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rw [Finsupp.smul_single]
  congr 1
  simp only [smul_eq_mul]
  ring

private lemma lie_smul_right (r : R) (x y : BlockTypeLie R) :
    ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  apply BlockTypeLie.ext
  rw [toFinsupp_smul, toFinsupp_lie, toFinsupp_lie, toFinsupp_smul]
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rw [Finsupp.smul_single]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- The bracket of two standard basis elements:
`[L_{α,i}, L_{β,j}] = (β (i + 1) - α (j + 1)) • L_{α + β, i + j}`. -/
@[simp, grind =] theorem lie_basisElem (α β : ℤ) (i j : ℕ) :
    ⁅(basisElem α i : BlockTypeLie R), (basisElem β j : BlockTypeLie R)⁆ =
      ((β * ((i : ℤ) + 1) - α * ((j : ℤ) + 1) : ℤ) : R) • basisElem (α + β) (i + j) := by
  apply BlockTypeLie.ext
  rw [toFinsupp_lie, toFinsupp_smul, toFinsupp_basisElem, toFinsupp_basisElem, toFinsupp_basisElem]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  rw [Finsupp.smul_single]
  simp [structConst]

private lemma lie_zero_left (x : BlockTypeLie R) : ⁅(0 : BlockTypeLie R), x⁆ = 0 := by
  have h := lie_smul_left (0 : R) (0 : BlockTypeLie R) x
  simpa using h

private lemma lie_zero_right (x : BlockTypeLie R) : ⁅x, (0 : BlockTypeLie R)⁆ = 0 := by
  have h := lie_smul_right (0 : R) x (0 : BlockTypeLie R)
  simpa using h

private lemma lie_sum_left {ι : Type*} (s : Finset ι) (f : ι → BlockTypeLie R)
    (y : BlockTypeLie R) :
    ⁅∑ k ∈ s, f k, y⁆ = ∑ k ∈ s, ⁅f k, y⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [lie_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, lie_add_left, ih]

private lemma lie_sum_right {ι : Type*} (x : BlockTypeLie R) (s : Finset ι)
    (f : ι → BlockTypeLie R) :
    ⁅x, ∑ k ∈ s, f k⁆ = ∑ k ∈ s, ⁅x, f k⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [lie_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, lie_add_right, ih]

private lemma lie_basisElem_self (p : ℤ × ℕ) :
    ⁅(basisElem p.1 p.2 : BlockTypeLie R), (basisElem p.1 p.2 : BlockTypeLie R)⁆ = 0 := by
  rw [lie_basisElem]
  have h0 : p.1 * ((p.2 : ℤ) + 1) - p.1 * ((p.2 : ℤ) + 1) = 0 := sub_self _
  rw [h0, Int.cast_zero, zero_smul]

private lemma lie_basisElem_antisymm (p q : ℤ × ℕ) :
    ⁅(basisElem p.1 p.2 : BlockTypeLie R), (basisElem q.1 q.2 : BlockTypeLie R)⁆ +
      ⁅(basisElem q.1 q.2 : BlockTypeLie R), (basisElem p.1 p.2 : BlockTypeLie R)⁆ = 0 := by
  rw [lie_basisElem, lie_basisElem, add_comm q.1 p.1, add_comm q.2 p.2, ← add_smul]
  have h0 :
      ((q.1 * ((p.2 : ℤ) + 1) - p.1 * ((q.2 : ℤ) + 1) : ℤ) : R) +
        ((p.1 * ((q.2 : ℤ) + 1) - q.1 * ((p.2 : ℤ) + 1) : ℤ) : R) = 0 := by
    rw [← Int.cast_add]
    have hZ : (q.1 * ((p.2 : ℤ) + 1) - p.1 * ((q.2 : ℤ) + 1)) +
        (p.1 * ((q.2 : ℤ) + 1) - q.1 * ((p.2 : ℤ) + 1)) = 0 := by ring
    rw [hZ, Int.cast_zero]
  rw [h0, zero_smul]

private lemma lie_antisymm (x y : BlockTypeLie R) : ⁅x, y⁆ + ⁅y, x⁆ = 0 := by
  conv_lhs => rw [eq_sum_coeff_smul_basisElem x, eq_sum_coeff_smul_basisElem y]
  simp only [lie_sum_left, lie_sum_right, lie_smul_left, lie_smul_right, Finset.smul_sum]
  rw [Finset.sum_comm (s := y.support) (t := x.support)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm (y.coeff q.1 q.2), ← smul_add,
    lie_basisElem_antisymm p q, smul_zero]

private lemma lie_self_aux (x : BlockTypeLie R) : ⁅x, x⁆ = 0 := by
  obtain ⟨f⟩ := x
  induction f using Finsupp.induction with
  | zero => exact lie_zero_left 0
  | single_add p a g hp ha ih =>
    have heq : (⟨Finsupp.single p a + g⟩ : BlockTypeLie R) =
        a • basisElem p.1 p.2 + ⟨g⟩ := by
      ext q; simp [basisElem_def]
    rw [heq, lie_add_left, lie_add_right, lie_add_right]
    rw [lie_smul_left, lie_smul_right, lie_basisElem_self, smul_zero, smul_zero, zero_add]
    rw [ih, add_zero]
    exact lie_antisymm (a • basisElem p.1 p.2) ⟨g⟩

private lemma leibniz_basisElem (p q r : ℤ × ℕ) :
    ⁅(basisElem p.1 p.2 : BlockTypeLie R),
        ⁅(basisElem q.1 q.2 : BlockTypeLie R), (basisElem r.1 r.2 : BlockTypeLie R)⁆⁆ =
      ⁅⁅(basisElem p.1 p.2 : BlockTypeLie R), (basisElem q.1 q.2 : BlockTypeLie R)⁆,
        (basisElem r.1 r.2 : BlockTypeLie R)⁆ +
        ⁅(basisElem q.1 q.2 : BlockTypeLie R),
          ⁅(basisElem p.1 p.2 : BlockTypeLie R), (basisElem r.1 r.2 : BlockTypeLie R)⁆⁆ := by
  simp only [lie_basisElem, lie_smul_left, lie_smul_right, smul_smul]
  have h1 : p.1 + (q.1 + r.1) = p.1 + q.1 + r.1 := (add_assoc _ _ _).symm
  have h2 : p.2 + (q.2 + r.2) = p.2 + q.2 + r.2 := (add_assoc _ _ _).symm
  have h3 : q.1 + (p.1 + r.1) = p.1 + q.1 + r.1 := by abel
  have h4 : q.2 + (p.2 + r.2) = p.2 + q.2 + r.2 := by omega
  rw [h1, h2, h3, h4, ← add_smul]
  congr 1
  have hZ := structConst_jacobi p q r
  simp only [structConst] at hZ
  have hR := congrArg (Int.cast (R := R)) hZ
  push_cast at hR ⊢
  ring

private lemma leibniz_lie_aux (x y z : BlockTypeLie R) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  conv_lhs =>
    rw [eq_sum_coeff_smul_basisElem x, eq_sum_coeff_smul_basisElem y, eq_sum_coeff_smul_basisElem z]
  conv_rhs =>
    rw [eq_sum_coeff_smul_basisElem x, eq_sum_coeff_smul_basisElem y, eq_sum_coeff_smul_basisElem z]
  simp only [lie_sum_left, lie_sum_right, lie_smul_left, lie_smul_right, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm (s := x.support) (t := y.support)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [smul_smul]
  have hmul : z.coeff r.1 r.2 * (x.coeff p.1 p.2 * y.coeff q.1 q.2) =
      z.coeff r.1 r.2 * (y.coeff q.1 q.2 * x.coeff p.1 p.2) := by ring
  rw [hmul, ← smul_add, leibniz_basisElem]

/-- `LieRing` instance on `BlockTypeLie R` over any commutative ring `R`. -/
noncomputable instance instLieRing : LieRing (BlockTypeLie R) where
  add_lie := by exact lie_add_left
  lie_add := by exact lie_add_right
  lie_self := by exact lie_self_aux
  leibniz_lie := by exact leibniz_lie_aux

/-- `LieAlgebra R` instance on `BlockTypeLie R` over any commutative ring `R`. -/
noncomputable instance instLieAlgebra : LieAlgebra R (BlockTypeLie R) where
  lie_smul := by exact lie_smul_right

/-- Coordinate formula for `⁅v, basisElem α i⁆`: the `(μ, r)`-coefficient vanishes if `r < i`,
and equals `((r - i + 1) α - (i + 1) (μ - α)) * v.coeff (μ - α) (r - i)` when `i ≤ r`. -/
@[simp, grind =] theorem coeff_lie_basisElem (v : BlockTypeLie R) (α : ℤ) (i : ℕ)
    (μ : ℤ) (r : ℕ) :
    (⁅v, basisElem α i⁆).coeff μ r =
      if i ≤ r then
        (((((r - i : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (μ - α) : ℤ) : R) *
          v.coeff (μ - α) (r - i)
      else 0 := by
  classical
  conv_lhs => rw [eq_sum_coeff_smul_basisElem v]
  rw [lie_sum_left, coeff_sum]
  have hterm : ∀ p : ℤ × ℕ,
      (⁅v.coeff p.1 p.2 • (basisElem p.1 p.2 : BlockTypeLie R), basisElem α i⁆).coeff μ r =
        if p.1 + α = μ ∧ p.2 + i = r then
          v.coeff p.1 p.2 * ((α * ((p.2 : ℤ) + 1) - p.1 * ((i : ℤ) + 1) : ℤ) : R)
        else 0 := fun p ↦ by
    rw [smul_lie, lie_basisElem, smul_smul, coeff_smul, coeff_basisElem]
    split_ifs <;> simp
  simp_rw [hterm]
  split_ifs with hir
  · by_cases hmem : (μ - α, r - i) ∈ v.support
    · rw [Finset.sum_eq_single (μ - α, r - i)]
      · have h1 : μ - α + α = μ := sub_add_cancel μ α
        have h2 : r - i + i = r := Nat.sub_add_cancel hir
        simp only [h1, h2, and_self, ↓reduceIte]
        have hZ : α * (((r - i : ℕ) : ℤ) + 1) - (μ - α) * ((i : ℤ) + 1) =
            (((r - i : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (μ - α) := by ring
        rw [hZ, mul_comm]
      · intro p _ hp
        have hne : ¬ (p.1 + α = μ ∧ p.2 + i = r) := by
          rintro ⟨h1, h2⟩
          apply hp
          exact Prod.ext (by omega) (by omega)
        simp [hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have hv0 : v.coeff (μ - α) (r - i) = 0 := by
        rw [mem_support_iff] at hmem
        push Not at hmem
        exact hmem
      rw [hv0, mul_zero]
      apply Finset.sum_eq_zero
      intro p hp
      have hne : ¬ (p.1 + α = μ ∧ p.2 + i = r) := by
        rintro ⟨h1, h2⟩
        have hp_eq : p = (μ - α, r - i) := Prod.ext (by omega) (by omega)
        exact hmem (hp_eq ▸ hp)
      simp [hne]
  · apply Finset.sum_eq_zero
    intro p _
    have hne : ¬ (p.1 + α = μ ∧ p.2 + i = r) := by
      rintro ⟨_, h2⟩
      omega
    simp [hne]

/-- Coordinate formula for `⁅v, basisElem 0 i⁆`. -/
theorem coeff_lie_basisElem_zero_left (v : BlockTypeLie R) (i : ℕ)
    (μ : ℤ) (r : ℕ) :
    (⁅v, basisElem 0 i⁆).coeff μ r =
      if i ≤ r then (-((((i : ℤ) + 1) * μ : ℤ) : R)) * v.coeff μ (r - i) else 0 := by
  rw [coeff_lie_basisElem]
  split_ifs with hir
  · rw [sub_zero]
    congr 1
    have hZ : (((r - i : ℕ) : ℤ) + 1) * 0 - ((i : ℤ) + 1) * μ = -(((i : ℤ) + 1) * μ) := by ring
    rw [hZ, Int.cast_neg]
  · rfl

/-- Coordinate formula for `⁅v, basisElem α 0⁆`. -/
theorem coeff_lie_basisElem_zero_right (v : BlockTypeLie R) (α : ℤ)
    (μ : ℤ) (r : ℕ) :
    (⁅v, basisElem α 0⁆).coeff μ r =
      ((((r : ℤ) + 1) * α - (μ - α) : ℤ) : R) * v.coeff (μ - α) r := by
  rw [coeff_lie_basisElem]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, zero_add, one_mul]

/-- Coordinate formula for `⁅v, basisElem 0 0⁆`: `(⁅v, L_{0,0}⁆)_{μ,r} = -μ * v_{μ,r}`. -/
theorem coeff_lie_basisElem_zero_zero (v : BlockTypeLie R) (μ : ℤ) (r : ℕ) :
    (⁅v, basisElem 0 0⁆).coeff μ r = (-(μ : R)) * v.coeff μ r := by
  rw [coeff_lie_basisElem_zero_right]
  simp

/-- Coordinate formula for `⁅basisElem 0 0, v⁆`: `(⁅L_{0,0}, v⁆)_{μ,r} = μ * v_{μ,r}`. -/
theorem coeff_basisElem_zero_zero_lie (v : BlockTypeLie R) (μ : ℤ) (r : ℕ) :
    (⁅(basisElem 0 0 : BlockTypeLie R), v⁆).coeff μ r = (μ : R) * v.coeff μ r := by
  rw [← lie_skew (basisElem 0 0) v, coeff_neg, coeff_lie_basisElem_zero_zero]
  ring

/-- Coordinate formula for `⁅basisElem α i, v⁆`. -/
@[simp, grind =] theorem coeff_basisElem_lie (α : ℤ) (i : ℕ) (v : BlockTypeLie R)
    (μ : ℤ) (r : ℕ) :
    (⁅(basisElem α i : BlockTypeLie R), v⁆).coeff μ r =
      if i ≤ r then
        ((((i : ℤ) + 1) * (μ - α) - (((r - i : ℕ) : ℤ) + 1) * α : ℤ) : R) *
          v.coeff (μ - α) (r - i)
      else 0 := by
  rw [← lie_skew (basisElem α i) v, coeff_neg, coeff_lie_basisElem]
  split_ifs with hir
  · rw [← neg_mul]
    congr 1
    rw [← Int.cast_neg]
    congr 1
    ring
  · simp

/-- Over any nontrivial commutative ring `R`, `BlockTypeLie R` is non-abelian. -/
theorem not_isLieAbelian [Nontrivial R] : ¬ IsLieAbelian (BlockTypeLie R) := by
  intro hab
  have h0 : ⁅(basisElem 0 0 : BlockTypeLie R), (basisElem 1 0 : BlockTypeLie R)⁆ = 0 :=
    trivial_lie_zero (BlockTypeLie R) (BlockTypeLie R) (basisElem 0 0) (basisElem 1 0)
  have hc := congrArg (fun x : BlockTypeLie R ↦ x.coeff 1 0) h0
  simp at hc

end LieStructure

section OuterDerivation

variable (R : Type*) [CommRing R]

private noncomputable def outerDerD0LinearMap : BlockTypeLie R →ₗ[R] BlockTypeLie R where
  toFun x := ⟨x.toFinsupp.sum fun p a ↦ Finsupp.single p ((p.2 : R) * a)⟩
  map_add' x y := by
    apply BlockTypeLie.ext
    change (x.toFinsupp + y.toFinsupp).sum (fun p a ↦ Finsupp.single p ((p.2 : R) * a)) =
      (x.toFinsupp.sum fun p a ↦ Finsupp.single p ((p.2 : R) * a)) +
        (y.toFinsupp.sum fun p a ↦ Finsupp.single p ((p.2 : R) * a))
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun p a b ↦ ?_)
    rw [← Finsupp.single_add, mul_add]
  map_smul' r x := by
    apply BlockTypeLie.ext
    change (r • x.toFinsupp).sum (fun p a ↦ Finsupp.single p ((p.2 : R) * a)) =
      r • (x.toFinsupp.sum fun p a ↦ Finsupp.single p ((p.2 : R) * a))
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [Finsupp.smul_single]
    congr 1
    simp only [smul_eq_mul]
    ring

private lemma coeff_outerDerD0LinearMap (v : BlockTypeLie R) (μ : ℤ) (r : ℕ) :
    (outerDerD0LinearMap R v).coeff μ r = (r : R) * v.coeff μ r := by
  classical
  change (v.toFinsupp.sum fun p a ↦ Finsupp.single p ((p.2 : R) * a)) (μ, r) =
    (r : R) * v.toFinsupp (μ, r)
  rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hmem : (μ, r) ∈ v.toFinsupp.support
  · rw [Finset.sum_eq_single (μ, r)]
    · simp
    · intro p _ hp
      rw [Finsupp.single_apply, ite_eq_right_iff]
      intro h; exact False.elim (hp h)
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : v.toFinsupp (μ, r) = 0 := by
      rw [Finsupp.mem_support_iff] at hmem
      push Not at hmem
      exact hmem
    rw [hzero, mul_zero]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finsupp.single_apply]
    have hpne : p ≠ (μ, r) := fun heq ↦ hmem (heq ▸ hp)
    simp [hpne]

private lemma outerDerD0LinearMap_basisElem (α : ℤ) (i : ℕ) :
    outerDerD0LinearMap R (basisElem α i) = (i : R) • basisElem α i := by
  apply ext_coeff
  intro μ r
  rw [coeff_outerDerD0LinearMap, coeff_smul, coeff_basisElem]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; ring
  · ring

/-- The canonical outer grading derivation `D₀` of `BlockTypeLie R`, acting on basis
elements by `D₀(L_{α,i}) = i • L_{α,i}`. -/
noncomputable def outerDerD0 : LieDerivation R (BlockTypeLie R) (BlockTypeLie R) where
  toLinearMap := outerDerD0LinearMap R
  leibniz' x y := by
    change outerDerD0LinearMap R ⁅x, y⁆ =
      ⁅x, outerDerD0LinearMap R y⁆ - ⁅y, outerDerD0LinearMap R x⁆
    conv_lhs => rw [eq_sum_coeff_smul_basisElem x, eq_sum_coeff_smul_basisElem y]
    conv_rhs => rw [eq_sum_coeff_smul_basisElem x, eq_sum_coeff_smul_basisElem y]
    simp only [lie_sum_left, lie_sum_right, smul_lie, lie_smul, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm (s := x.support) (t := y.support)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [outerDerD0LinearMap_basisElem, lie_basisElem, map_smul, lie_smul, smul_smul]
    rw [add_comm q.1 p.1, add_comm q.2 p.2, ← sub_smul]
    congr 1
    push_cast
    ring

/-- Action of `outerDerD0 R` on a standard basis element: `D₀(L_{α,i}) = i • L_{α,i}`. -/
@[simp, grind =] theorem outerDerD0_basisElem (α : ℤ) (i : ℕ) :
    outerDerD0 R (basisElem α i) = (i : R) • basisElem α i :=
  outerDerD0LinearMap_basisElem R α i

/-- Coordinate formula for `outerDerD0 R v`: `(D₀ v)_{μ,r} = r * v_{μ,r}`. -/
@[simp, grind =] theorem coeff_outerDerD0 (v : BlockTypeLie R) (μ : ℤ) (r : ℕ) :
    (outerDerD0 R v).coeff μ r = (r : R) * v.coeff μ r :=
  coeff_outerDerD0LinearMap R v μ r

/-- Over any nontrivial commutative ring `R`, `outerDerD0 R` is not an inner derivation of
`BlockTypeLie R`. -/
theorem outerDerD0_notMem_innerIdeal [Nontrivial R] :
    outerDerD0 R ∉ LieDerivation.innerIdeal R (BlockTypeLie R) := by
  rw [LieDerivation.mem_innerIdeal_iff]
  rintro ⟨v, hv⟩
  have h1 := congrArg (fun D : LieDerivation R (BlockTypeLie R) (BlockTypeLie R) ↦
    (D (basisElem 0 1)).coeff 0 1) hv
  simp only [LieDerivation.ad_apply_apply, outerDerD0_basisElem, coeff_smul, coeff_basisElem_self,
    Nat.cast_one, mul_one, coeff_lie_basisElem_zero_left] at h1
  simp at h1

end OuterDerivation

section ReflectionAutomorphism

variable (R : Type*) [CommRing R]

private noncomputable def reflectionLinearMap : BlockTypeLie R →ₗ[R] BlockTypeLie R where
  toFun x := ⟨x.toFinsupp.sum fun p a ↦ Finsupp.single (-p.1, p.2) (-a)⟩
  map_add' x y := by
    apply BlockTypeLie.ext
    change (x.toFinsupp + y.toFinsupp).sum (fun p a ↦ Finsupp.single (-p.1, p.2) (-a)) =
      (x.toFinsupp.sum fun p a ↦ Finsupp.single (-p.1, p.2) (-a)) +
        (y.toFinsupp.sum fun p a ↦ Finsupp.single (-p.1, p.2) (-a))
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun p a b ↦ ?_)
    rw [← Finsupp.single_add, neg_add]
  map_smul' r x := by
    apply BlockTypeLie.ext
    change (r • x.toFinsupp).sum (fun p a ↦ Finsupp.single (-p.1, p.2) (-a)) =
      r • (x.toFinsupp.sum fun p a ↦ Finsupp.single (-p.1, p.2) (-a))
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [Finsupp.smul_single]
    congr 1
    simp only [smul_eq_mul, mul_neg]

private lemma coeff_reflectionLinearMap (v : BlockTypeLie R) (μ : ℤ) (r : ℕ) :
    (reflectionLinearMap R v).coeff μ r = -v.coeff (-μ) r := by
  classical
  change (v.toFinsupp.sum fun p a ↦ Finsupp.single (-p.1, p.2) (-a)) (μ, r) =
    -v.toFinsupp (-μ, r)
  rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hmem : (-μ, r) ∈ v.toFinsupp.support
  · rw [Finset.sum_eq_single (-μ, r)]
    · simp
    · intro p _ hp
      rw [Finsupp.single_apply]
      have hne : (-p.1, p.2) ≠ (μ, r) := by
        intro heq
        apply hp
        have h1 : -p.1 = μ := congrArg Prod.fst heq
        have h2 : p.2 = r := congrArg Prod.snd heq
        exact Prod.ext (by omega) h2
      simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : v.toFinsupp (-μ, r) = 0 := by
      rw [Finsupp.mem_support_iff] at hmem
      push Not at hmem
      exact hmem
    rw [hzero, neg_zero]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finsupp.single_apply]
    have hne : (-p.1, p.2) ≠ (μ, r) := by
      intro heq
      have h1 : -p.1 = μ := congrArg Prod.fst heq
      have h2 : p.2 = r := congrArg Prod.snd heq
      have hpeq : p = (-μ, r) := Prod.ext (by omega) h2
      exact hmem (hpeq ▸ hp)
    simp [hne]

private lemma reflectionLinearMap_basisElem (α : ℤ) (i : ℕ) :
    reflectionLinearMap R (basisElem α i) = -basisElem (-α) i := by
  apply ext_coeff
  intro μ r
  rw [coeff_reflectionLinearMap, coeff_neg, coeff_basisElem, coeff_basisElem]
  have heq : (α = -μ ∧ i = r) ↔ (-α = μ ∧ i = r) := by omega
  simp [heq]

private lemma reflectionLinearMap_invol (x : BlockTypeLie R) :
    reflectionLinearMap R (reflectionLinearMap R x) = x := by
  apply ext_coeff
  intro μ r
  simp [coeff_reflectionLinearMap]

/-- The reflection Lie algebra automorphism `σ₀` of `BlockTypeLie R`, acting on basis
elements by `σ₀(L_{α,i}) = -L_{-α,i}`. -/
noncomputable def reflectionAut : BlockTypeLie R ≃ₗ⁅R⁆ BlockTypeLie R where
  toLinearMap := reflectionLinearMap R
  invFun := reflectionLinearMap R
  left_inv := reflectionLinearMap_invol R
  right_inv := reflectionLinearMap_invol R
  map_lie' {x y} := by
    change reflectionLinearMap R ⁅x, y⁆ = ⁅reflectionLinearMap R x, reflectionLinearMap R y⁆
    conv_lhs => rw [eq_sum_coeff_smul_basisElem x, eq_sum_coeff_smul_basisElem y]
    conv_rhs => rw [eq_sum_coeff_smul_basisElem x, eq_sum_coeff_smul_basisElem y]
    simp only [lie_sum_left, lie_sum_right, smul_lie, lie_smul, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [reflectionLinearMap_basisElem, lie_basisElem, map_smul, lie_neg, neg_lie, neg_neg,
      smul_neg, smul_smul]
    have hneg : -(p.1 + q.1) = -p.1 + -q.1 := neg_add p.1 q.1
    rw [hneg]
    have hcoeff :
        -((q.1 * ((p.2 : ℤ) + 1) - p.1 * ((q.2 : ℤ) + 1) : ℤ) : R) =
          (((-q.1) * ((p.2 : ℤ) + 1) - (-p.1) * ((q.2 : ℤ) + 1) : ℤ) : R) := by
      push_cast; ring
    rw [← neg_smul, ← mul_neg, ← mul_neg, hcoeff]

/-- Action of `reflectionAut R` on a standard basis element: `σ₀(L_{α,i}) = -L_{-α,i}`. -/
@[simp, grind =] theorem reflectionAut_basisElem (α : ℤ) (i : ℕ) :
    reflectionAut R (basisElem α i) = -basisElem (-α) i :=
  reflectionLinearMap_basisElem R α i

/-- `reflectionAut R` is its own inverse. -/
@[simp, grind =] theorem reflectionAut_symm :
    (reflectionAut R).symm = reflectionAut R := by
  ext x
  rfl

/-- Applying `reflectionAut R` twice is the identity. -/
@[simp, grind =] theorem reflectionAut_invol (x : BlockTypeLie R) :
    reflectionAut R (reflectionAut R x) = x :=
  reflectionLinearMap_invol R x

/-- Coordinate formula for `reflectionAut R v`: `(σ₀ v)_{μ,r} = -v_{-μ,r}`. -/
@[simp, grind =] theorem coeff_reflectionAut (v : BlockTypeLie R) (μ : ℤ) (r : ℕ) :
    (reflectionAut R v).coeff μ r = -v.coeff (-μ) r :=
  coeff_reflectionLinearMap R v μ r

/-- Conjugating a local derivation of `BlockTypeLie R` by `reflectionAut R` yields a local
derivation. -/
theorem isLocalDerivation_conj_reflectionAut {Δ : BlockTypeLie R →ₗ[R] BlockTypeLie R}
    (hΔ : LieDerivation.IsLocalDerivation Δ) :
    LieDerivation.IsLocalDerivation ((reflectionAut R).toLinearEquiv.conj Δ) :=
  (LieDerivation.isLocalDerivation_conj_iff (reflectionAut R) Δ).mpr hΔ

/-- Action of the `reflectionAut R`-conjugate of `Δ` on a basis element:
`(σ₀ ∘ Δ ∘ σ₀⁻¹)(L_{α,i}) = -σ₀(Δ(L_{-α,i}))`. -/
@[simp, grind =] theorem conj_reflectionAut_basisElem
    (Δ : BlockTypeLie R →ₗ[R] BlockTypeLie R) (α : ℤ) (i : ℕ) :
    (reflectionAut R).toLinearEquiv.conj Δ (basisElem α i) =
      -(reflectionAut R (Δ (basisElem (-α) i))) := by
  change reflectionAut R (Δ ((reflectionAut R).symm (basisElem α i))) =
    -(reflectionAut R (Δ (basisElem (-α) i)))
  rw [reflectionAut_symm, reflectionAut_basisElem, map_neg, map_neg]

/-- Coordinate formula for the `reflectionAut R`-conjugate of `Δ` on a basis element:
`((σ₀ ∘ Δ ∘ σ₀⁻¹)(L_{α,i}))_{μ,r} = (Δ(L_{-α,i}))_{-μ,r}`. -/
@[grind =] theorem coeff_conj_reflectionAut_basisElem
    (Δ : BlockTypeLie R →ₗ[R] BlockTypeLie R) (α : ℤ) (i : ℕ) (μ : ℤ) (r : ℕ) :
    ((reflectionAut R).toLinearEquiv.conj Δ (basisElem α i)).coeff μ r =
      (Δ (basisElem (-α) i)).coeff (-μ) r := by
  rw [conj_reflectionAut_basisElem, coeff_neg, coeff_reflectionAut, neg_neg]

end ReflectionAutomorphism

section CoefficientElimination

private lemma prod_Ico_succ_self {K : Type*} [CommMonoid K] (f : ℕ → K) (k : ℕ) :
    ∏ i ∈ Finset.Ico k (k + 1), f i = f k := by
  rw [Finset.prod_Ico_succ_top (le_refl k), Finset.Ico_self, Finset.prod_empty, one_mul]

private lemma coeff_elimination_recurrence_eq {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (a lam mu : ℕ → K) (hmu : ∀ r, r < n → mu r ≠ 0)
    (x : K) (hx : x ≠ 0) (b : ℕ → K)
    (hb0 : a 0 = mu 0 * x * b 0)
    (hbmid : ∀ r, 1 ≤ r → r < n → a r = lam r * b (r - 1) + mu r * x * b r) :
    ∀ k, k < n →
      b k = ∑ j ∈ Finset.range (k + 1),
        ((-1 : K) ^ (k - j) *
          ((∏ i ∈ Finset.Ico (j + 1) (k + 1), lam i) *
            (∏ i ∈ Finset.Ico j (k + 1), mu i)⁻¹)) * a j *
          x ^ (j : ℤ) / x ^ ((k + 1 : ℕ) : ℤ) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
      Finset.Ico_self, Finset.prod_empty, prod_Ico_succ_self, Nat.cast_zero, zpow_zero,
      mul_one, zero_add, Nat.cast_one, zpow_one]
    have hmu0 : mu 0 ≠ 0 := hmu 0 hn
    field_simp [hmu0, hx]
    rw [hb0]
    ring
  | succ k ih =>
    have hk_lt : k < n := by omega
    have hbk := ih hk_lt
    have hstep := hbmid (k + 1) (by omega) hk
    simp only [Nat.add_sub_cancel] at hstep
    have hmuk : mu (k + 1) ≠ 0 := hmu (k + 1) hk
    have hsolve : b (k + 1) = (a (k + 1) - lam (k + 1) * b k) / (mu (k + 1) * x) := by
      field_simp [hmuk, hx]
      rw [hstep]
      ring
    rw [hsolve, hbk]
    symm
    rw [Finset.sum_range_succ]
    have hpow : x ^ ((k + 1 + 1 : ℕ) : ℤ) = x ^ ((k + 1 : ℕ) : ℤ) * x := by
      push_cast
      rw [zpow_add_one₀ hx]
    have hxp : x ^ ((k + 1 : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ hx
    have hlast :
        ((-1 : K) ^ (k + 1 - (k + 1)) *
          ((∏ i ∈ Finset.Ico (k + 1 + 1) (k + 1 + 1), lam i) *
            (∏ i ∈ Finset.Ico (k + 1) (k + 1 + 1), mu i)⁻¹)) * a (k + 1) *
          x ^ ((k + 1 : ℕ) : ℤ) / x ^ ((k + 1 + 1 : ℕ) : ℤ) =
        a (k + 1) / (mu (k + 1) * x) := by
      simp only [Nat.sub_self, pow_zero, one_mul, Finset.Ico_self, Finset.prod_empty,
        prod_Ico_succ_self]
      rw [hpow]
      field_simp [hmuk, hx, hxp]
    rw [hlast, sub_div, sub_eq_add_neg, add_comm (a (k + 1) / (mu (k + 1) * x))]
    congr 1
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← div_eq_mul_inv]
    have hsign : (-1 : K) ^ (k + 1 - j) = -((-1 : K) ^ (k - j)) := by
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hlam_prod :
        ∏ i ∈ Finset.Ico (j + 1) (k + 1 + 1), lam i =
          (∏ i ∈ Finset.Ico (j + 1) (k + 1), lam i) * lam (k + 1) := by
      rw [Finset.prod_Ico_succ_top (by omega)]
    have hmu_prod :
        ∏ i ∈ Finset.Ico j (k + 1 + 1), mu i =
          (∏ i ∈ Finset.Ico j (k + 1), mu i) * mu (k + 1) := by
      rw [Finset.prod_Ico_succ_top (by omega)]
    rw [hsign, hlam_prod, hmu_prod, mul_inv, hpow]
    field_simp [hmuk, hx, hxp]

/-- **Coefficient elimination lemma** over an arbitrary infinite field `K`: if constants
`a 0, ..., a n` (`1 ≤ n`) satisfy a parametrized bidiagonal recurrence
`a 0 = mu 0 * x * b 0`, `a r = lam r * b (r - 1) + mu r * x * b r` (`1 ≤ r < n`),
`a n = lam n * b (n - 1)` for every nonzero `x : K` (with `b` allowed to depend on `x`) and
nonzero `x`-independent constants `lam 1, ..., lam n` and `mu 0, ..., mu (n - 1)`, then
`a r = 0` for all `r ≤ n`. -/
theorem coeff_elimination {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 1 ≤ n)
    (a lam mu : ℕ → K)
    (hlam : ∀ r, 1 ≤ r → r ≤ n → lam r ≠ 0)
    (hmu : ∀ r, r < n → mu r ≠ 0)
    (h : ∀ x : K, x ≠ 0 → ∃ b : ℕ → K,
      a 0 = mu 0 * x * b 0 ∧
      (∀ r, 1 ≤ r → r < n → a r = lam r * b (r - 1) + mu r * x * b r) ∧
      a n = lam n * b (n - 1)) :
    ∀ r, r ≤ n → a r = 0 := by
  let c : ℕ → K := fun k ↦
    (-1 : K) ^ (n - k) *
      ((∏ i ∈ Finset.Ico (k + 1) (n + 1), lam i) * (∏ i ∈ Finset.Ico k n, mu i)⁻¹)
  have hc_ne : ∀ k, k < n → c k ≠ 0 := by
    intro k hk
    dsimp only [c]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    refine mul_ne_zero ?_ (inv_ne_zero ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        exact hlam i (by omega) (by omega)
    · exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        exact hmu i hi.2
  let P : Polynomial K :=
    Polynomial.C (a n) * Polynomial.X ^ n +
      ∑ k ∈ Finset.range n, Polynomial.C (c k * a k) * Polynomial.X ^ k
  have hP_eval : ∀ x : K, x ≠ 0 → P.eval x = 0 := by
    intro x hx
    obtain ⟨b, hb0, hbmid, hbn⟩ := h x hx
    have hbn_sub := coeff_elimination_recurrence_eq hn a lam mu hmu x hx b hb0 hbmid (n - 1)
      (by omega)
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hn1] at hbn_sub
    have hxn : x ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ hx
    have hxn_nat : x ^ n = x ^ (n : ℤ) := (zpow_natCast x n).symm
    have heq0 : a n * x ^ n + ∑ k ∈ Finset.range n, (c k * a k) * x ^ k = 0 := by
      have hsub : a n = lam n * ∑ j ∈ Finset.range n,
          ((-1 : K) ^ (n - 1 - j) *
            ((∏ i ∈ Finset.Ico (j + 1) n, lam i) * (∏ i ∈ Finset.Ico j n, mu i)⁻¹)) *
            a j * x ^ (j : ℤ) / x ^ (n : ℤ) := by
        rw [hbn, hbn_sub]
      have hmul : a n * x ^ (n : ℤ) =
          ∑ j ∈ Finset.range n,
            lam n * ((-1 : K) ^ (n - 1 - j) *
              ((∏ i ∈ Finset.Ico (j + 1) n, lam i) * (∏ i ∈ Finset.Ico j n, mu i)⁻¹)) *
              a j * x ^ (j : ℤ) := by
        rw [hsub, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hxn]
      rw [hxn_nat, hmul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      dsimp only [c]
      have hsign : (-1 : K) ^ (n - j) = -((-1 : K) ^ (n - 1 - j)) := by
        have hsub' : n - j = (n - 1 - j) + 1 := by omega
        rw [hsub', pow_succ]
        ring
      have hlam_prod :
          ∏ i ∈ Finset.Ico (j + 1) (n + 1), lam i =
            (∏ i ∈ Finset.Ico (j + 1) n, lam i) * lam n := by
        rw [Finset.prod_Ico_succ_top (by omega)]
      rw [hsign, hlam_prod, zpow_natCast]
      ring
    have hPe : P.eval x = a n * x ^ n + ∑ k ∈ Finset.range n, (c k * a k) * x ^ k := by
      dsimp only [P]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      congr 1
      change (Polynomial.evalRingHom x)
        (∑ k ∈ Finset.range n, Polynomial.C (c k * a k) * Polynomial.X ^ k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Polynomial.coe_evalRingHom]
    rw [hPe, heq0]
  have hP_zero : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot P
    have hinf : ({x : K | x ≠ 0}).Infinite := by
      have hdiff : ((Set.univ : Set K) \ ({0} : Set K)).Infinite :=
        Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))
      refine hdiff.mono fun x hx ↦ ?_
      exact hx.2
    exact hinf.mono fun x hx ↦ hP_eval x hx
  have hcoeff_P : ∀ r, r ≤ n → P.coeff r = if r = n then a n else c r * a r := by
    intro r hr
    have hsum_coeff :
        (∑ k ∈ Finset.range n, Polynomial.C (c k * a k) * Polynomial.X ^ k).coeff r =
          ∑ k ∈ Finset.range n, (Polynomial.C (c k * a k) * Polynomial.X ^ k).coeff r := by
      change (Polynomial.lcoeff K r)
        (∑ k ∈ Finset.range n, Polynomial.C (c k * a k) * Polynomial.X ^ k) = _
      rw [map_sum]
      rfl
    dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hsum_coeff]
    have hterm : ∀ k ∈ Finset.range n,
        (Polynomial.C (c k * a k) * Polynomial.X ^ k).coeff r =
          if r = k then c k * a k else 0 := fun k _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hrn
    · subst hrn
      have hsum0 : ∑ k ∈ Finset.range r, (if r = k then c k * a k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hne : r ≠ k := by omega
        simp [hne]
      rw [hsum0, mul_one, add_zero]
    · have hrlt : r < n := by omega
      have hsum : ∑ k ∈ Finset.range n, (if r = k then c k * a k else 0) = c r * a r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr
          simp [Ne.symm hkr]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr hrlt))
      rw [hsum, mul_zero, zero_add]
  intro r hr
  have hPr0 : P.coeff r = 0 := by rw [hP_zero]; simp
  rw [hcoeff_P r hr] at hPr0
  split_ifs at hPr0 with hrn
  · subst hrn; exact hPr0
  · have hcr : c r ≠ 0 := hc_ne r (by omega)
    exact (mul_eq_zero.mp hPr0).resolve_left hcr

/-- Integer-interval corollary of `coeff_elimination` for a recurrence indexed by `s ∈ [L, M]`
with `L < M` over an arbitrary infinite field `K`. -/
theorem coeff_elimination_int {K : Type*} [Field K] [Infinite K] {L M : ℤ} (hLM : L < M)
    (a lam mu : ℤ → K)
    (hlam : ∀ s, L < s → s ≤ M → lam s ≠ 0)
    (hmu : ∀ s, L ≤ s → s < M → mu s ≠ 0)
    (h : ∀ x : K, x ≠ 0 → ∃ b : ℤ → K,
      a L = mu L * x * b L ∧
      (∀ s, L < s → s < M → a s = lam s * b (s - 1) + mu s * x * b s) ∧
      a M = lam M * b (M - 1)) :
    ∀ s, L ≤ s → s ≤ M → a s = 0 := by
  let n : ℕ := (M - L).toNat
  have hn_cast : (n : ℤ) = M - L := Int.toNat_of_nonneg (by omega)
  have hn : 1 ≤ n := by omega
  have hmain : ∀ r, r ≤ n → a (L + r) = 0 := by
    refine coeff_elimination hn (fun r ↦ a (L + r)) (fun r ↦ lam (L + r)) (fun r ↦ mu (L + r))
      ?_ ?_ ?_
    · intro r hr1 hrn
      exact hlam (L + r) (by omega) (by omega)
    · intro r hrn
      exact hmu (L + r) (by omega) (by omega)
    · intro x hx
      obtain ⟨b, hbL, hbmid, hbM⟩ := h x hx
      refine ⟨fun r ↦ b (L + r), ?_, ?_, ?_⟩
      · simpa using hbL
      · intro r hr1 hrn
        have hstep := hbmid (L + r) (by omega) (by omega)
        have hsub : L + (r : ℤ) - 1 = L + ((r - 1 : ℕ) : ℤ) := by omega
        rw [hsub] at hstep
        exact hstep
      · dsimp only
        have hM : L + (n : ℤ) = M := by omega
        have hM1 : L + ((n - 1 : ℕ) : ℤ) = M - 1 := by omega
        rw [hM, hM1]
        exact hbM
  intro s hsL hsM
  let r : ℕ := (s - L).toNat
  have hr_cast : (r : ℤ) = s - L := Int.toNat_of_nonneg (by omega)
  have hrn : r ≤ n := by omega
  have hs_eq : L + (r : ℤ) = s := by omega
  rw [← hs_eq]
  exact hmain r hrn

/-- Specialization of `coeff_elimination` to the complex field `ℂ` for `2 ≤ n`. -/
theorem coeff_elimination_complex {n : ℕ} (hn : 2 ≤ n)
    (a lam mu : ℕ → ℂ)
    (hlam : ∀ r, 1 ≤ r → r ≤ n → lam r ≠ 0)
    (hmu : ∀ r, r < n → mu r ≠ 0)
    (h : ∀ x : ℂ, x ≠ 0 → ∃ b : ℕ → ℂ,
      a 0 = mu 0 * x * b 0 ∧
      (∀ r, 1 ≤ r → r < n → a r = lam r * b (r - 1) + mu r * x * b r) ∧
      a n = lam n * b (n - 1)) :
    ∀ r, r ≤ n → a r = 0 := by
  have hinf : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  exact coeff_elimination (by omega) a lam mu hlam hmu h

end CoefficientElimination

end BlockTypeLie

end Papers.arxiv_2607_23102

end
