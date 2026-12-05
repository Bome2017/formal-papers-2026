module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Nilpotency and
   Frattini theory for transposed Poisson algebras", arXiv:2604.25586 (v2),
   https://arxiv.org/abs/2604.25586, DOI: https://doi.org/10.1142/s0219498828500144. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.25586/README.md.
-/

public import Papers.arxiv_2604_25586.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Atoms

/-!
# Series, Operators, Radicals, Frattini Objects, and Socles for Transposed Poisson Algebras

This module defines the derived and lower central series, supersolvability, left multiplication
and adjoint operators, annihilators, normalizers, Engel subspaces, Hom-Lie structures,
principal idempotents, Frattini subalgebras and ideals, Frattini series, nilpotent radicals,
and socles for dialgebras and transposed Poisson algebras.

## Main declarations

- `Papers.«arxiv-2604.25586».IsAbelianSubmodule`, `derivedSeries`, `IsDialgebraSolvable`,
  `solvableIndex`, `lowerCentralSeries`, `IsDialgebraNilpotent`, `IsSupersolvable`
- `Papers.«arxiv-2604.25586».assocLowerCentralSeries`, `IsAssocNilpotent`,
  `assocDerivedSeries`, `IsAssocSolvable`, `lieLowerCentralSeries`, `IsLieNilpotent`
- `Papers.«arxiv-2604.25586».leftMulOp`, `leftBrOp`, `annihilator`, `annA`, `annL`,
  `normalizer`, `engelA`, `engelL`
- `Papers.«arxiv-2604.25586».IsHalfDerivation`, `IsHomLieAlgebra`,
  `IsMultiplicativeHomLieAlgebra`, `IsPrincipalIdempotent`, `oneSubIdempotentMul`
- `Papers.«arxiv-2604.25586».frattiniSubalgebra`, `frattiniIdeal`, `maxIdealInf`,
  `IsSubideal`, `frattiniSeries`, `frattiniIndex`
- `Papers.«arxiv-2604.25586».nilRadical`, `assocNilRadical`, `lieNilRadical`,
  `socle`, `zeroSocle`, `IsInternalAlgebraDirectSum`

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`):
- §2.1 (L328–353, L485–499): abelian subalgebras/ideals, derived and lower central series,
  solvability, nilpotency, supersolvability, `P_x`, `Q_x`, `Ann_P`, `Ann_A`, `Ann_L`, `N(B)`,
  `E_P^A(a)`, `E_P^L(a)`.
- §2.2 (L535–544): `1/2`-derivations and (multiplicative) Hom-Lie algebras.
- §3.2 (L668): `Nil(P)`, `Nil_A(P)`, `Nil_L(P)`.
- §4.1–§4.3 (L739–755, L789–798, L863, L881, L947–949, L995–998): `F(P)`, `φ(P)`, `J(P)`,
  subideals, `(1-e)·P`, principal idempotents, Frattini series & index, `Soc(P)`, `Zsoc(P)`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Abelian Submodules, Derived Series, Lower Central Series, and Supersolvability -/

section DialgebraSeries

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- A `K`-submodule `U` of `(P, M, B)` is *abelian* if `M(U, U) = 0` and `B(U, U) = 0`. -/
def IsAbelianSubmodule (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : Prop :=
  bilinSpan M U U = ⊥ ∧ bilinSpan B U U = ⊥

/-- Definitional unfolding of `IsAbelianSubmodule`. -/
theorem isAbelianSubmodule_def (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) :
    IsAbelianSubmodule M B U = (bilinSpan M U U = ⊥ ∧ bilinSpan B U U = ⊥) :=
  rfl

/-- Elementwise characterization of `IsAbelianSubmodule`. -/
@[simp]
theorem isAbelianSubmodule_iff {M B : P →ₗ[K] P →ₗ[K] P} {U : Submodule K P} :
    IsAbelianSubmodule M B U ↔ ∀ x ∈ U, ∀ y ∈ U, M x y = 0 ∧ B x y = 0 := by
  rw [isAbelianSubmodule_def, bilinSpan_eq_bot_iff, bilinSpan_eq_bot_iff]
  constructor
  · rintro ⟨hM, hB⟩ x hx y hy
    exact ⟨hM x hx y hy, hB x hx y hy⟩
  · intro h
    exact ⟨fun x hx y hy ↦ (h x hx y hy).1, fun x hx y hy ↦ (h x hx y hy).2⟩

/-- The derived series `U^(n)` of a submodule `U` in a dialgebra `(P, M, B)`
(Definition 2.1, `Jin_Hong_4_27__arxiv.tex:L330-342`). -/
def derivedSeries (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : ℕ → Submodule K P
  | 0 => U
  | n + 1 =>
      bilinSpan M (derivedSeries M B U n) (derivedSeries M B U n) ⊔
        bilinSpan B (derivedSeries M B U n) (derivedSeries M B U n)

/-- Zeroth term of `derivedSeries`. -/
@[simp]
theorem derivedSeries_zero (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) :
    derivedSeries M B U 0 = U :=
  rfl

/-- Successor term of `derivedSeries`. -/
@[simp]
theorem derivedSeries_succ (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) (n : ℕ) :
    derivedSeries M B U (n + 1) =
      bilinSpan M (derivedSeries M B U n) (derivedSeries M B U n) ⊔
        bilinSpan B (derivedSeries M B U n) (derivedSeries M B U n) := by
  rw [derivedSeries]

/-- A submodule `U` is *solvable* in `(P, M, B)` if `derivedSeries M B U m = ⊥` for some `m`
(Definition 2.1, `Jin_Hong_4_27__arxiv.tex:L330-342`). -/
def IsDialgebraSolvable (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : Prop :=
  ∃ m : ℕ, derivedSeries M B U m = ⊥

/-- Characterization of `IsDialgebraSolvable`. -/
@[simp]
theorem isDialgebraSolvable_iff {M B : P →ₗ[K] P →ₗ[K] P} {U : Submodule K P} :
    IsDialgebraSolvable M B U ↔ ∃ m : ℕ, derivedSeries M B U m = ⊥ :=
  Iff.rfl

/-- The solvable index of `U`: the least `m : ℕ` with `derivedSeries M B U m = ⊥`
(Corollary 4.20, `Jin_Hong_4_27__arxiv.tex:L953-955`). -/
noncomputable def solvableIndex (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : ℕ :=
  sInf {m : ℕ | derivedSeries M B U m = ⊥}

/-- Definitional unfolding of `solvableIndex`. -/
theorem solvableIndex_def (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) :
    solvableIndex M B U = sInf {m : ℕ | derivedSeries M B U m = ⊥} :=
  rfl

/-- The lower central series `U^n` of a submodule `U` in a dialgebra `(P, M, B)`
(Definition 2.1, `Jin_Hong_4_27__arxiv.tex:L330-342`):
`U^0 = U` and `U^(n+1) = ∑_{i=0}^n (U^i · U^(n-i) + [U^i, U^(n-i)])`. -/
def lowerCentralSeries (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : ℕ → Submodule K P
  | 0 => U
  | n + 1 =>
      ⨆ i : Fin (n + 1),
        (bilinSpan M (lowerCentralSeries M B U i.val) (lowerCentralSeries M B U (n - i.val)) ⊔
          bilinSpan B (lowerCentralSeries M B U i.val) (lowerCentralSeries M B U (n - i.val)))

/-- Zeroth term of `lowerCentralSeries`. -/
@[simp]
theorem lowerCentralSeries_zero (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) :
    lowerCentralSeries M B U 0 = U := by
  rw [lowerCentralSeries]

/-- Successor term of `lowerCentralSeries`. -/
theorem lowerCentralSeries_succ (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) (n : ℕ) :
    lowerCentralSeries M B U (n + 1) =
      ⨆ i : Fin (n + 1),
        (bilinSpan M (lowerCentralSeries M B U i.val) (lowerCentralSeries M B U (n - i.val)) ⊔
          bilinSpan B (lowerCentralSeries M B U i.val) (lowerCentralSeries M B U (n - i.val))) := by
  rw [lowerCentralSeries]

/-- First term `U^1` equals `U · U + [U, U]`. -/
@[simp]
theorem lowerCentralSeries_one (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) :
    lowerCentralSeries M B U 1 = bilinSpan M U U ⊔ bilinSpan B U U := by
  rw [lowerCentralSeries_succ]
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    simp only [hi, Nat.sub_zero, lowerCentralSeries_zero, le_rfl]
  · exact le_iSup_of_le ⟨0, Nat.zero_lt_one⟩ (by simp)

/-- A submodule `U` is *nilpotent* in `(P, M, B)` if `lowerCentralSeries M B U m = ⊥` for some `m`
(Definition 2.1, `Jin_Hong_4_27__arxiv.tex:L330-342`). -/
def IsDialgebraNilpotent (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : Prop :=
  ∃ m : ℕ, lowerCentralSeries M B U m = ⊥

/-- Characterization of `IsDialgebraNilpotent`. -/
@[simp]
theorem isDialgebraNilpotent_iff {M B : P →ₗ[K] P →ₗ[K] P} {U : Submodule K P} :
    IsDialgebraNilpotent M B U ↔ ∃ m : ℕ, lowerCentralSeries M B U m = ⊥ :=
  Iff.rfl

/-- A finite-dimensional dialgebra `(P, M, B)` is *supersolvable*
(Definition 2.2, `Jin_Hong_4_27__arxiv.tex:L344-350`) if it admits a complete flag of ideals
`0 = P_0 < P_1 < ... < P_n = P` with `finrank K (P_i) = i`. -/
def IsSupersolvable (M B : P →ₗ[K] P →ₗ[K] P) : Prop :=
  ∃ f : Fin (Module.finrank K P + 1) → DialgebraIdeal M B,
    f 0 = ⊥ ∧ f (Fin.last _) = ⊤ ∧ StrictMono f ∧
      ∀ i : Fin (Module.finrank K P + 1), Module.finrank K ↥(f i).toSubmodule = i.val

/-- Definitional unfolding of `IsSupersolvable`. -/
theorem isSupersolvable_def (M B : P →ₗ[K] P →ₗ[K] P) :
    IsSupersolvable M B =
      ∃ f : Fin (Module.finrank K P + 1) → DialgebraIdeal M B,
        f 0 = ⊥ ∧ f (Fin.last _) = ⊤ ∧ StrictMono f ∧
          ∀ i : Fin (Module.finrank K P + 1), Module.finrank K ↥(f i).toSubmodule = i.val :=
  rfl

end DialgebraSeries

/-! ### 2. Associative and Lie Series, Operators, Annihilators, Normalizers, and Engel Subspaces -/

section AssocOpsExplicit

/-- Left multiplication operator `P_x : y ↦ x * y`. -/
def leftMulOp (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] [SMulCommClass K P P] (x : P) : Module.End K P :=
  LinearMap.mul K P x

/-- Associative lower central series `U_A^0 = U`, `U_A^(n+1) = U · U_A^n`. -/
def assocLowerCentralSeries (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P]
    [Module K P] [IsScalarTower K P P] [SMulCommClass K P P] (U : Submodule K P) :
    ℕ → Submodule K P
  | 0 => U
  | n + 1 => bilinSpan (LinearMap.mul K P) U (assocLowerCentralSeries K U n)

/-- Associative nilpotency of a submodule `U` of `(P, ·)`. -/
def IsAssocNilpotent (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] [SMulCommClass K P P] (U : Submodule K P) : Prop :=
  ∃ m : ℕ, assocLowerCentralSeries K U m = ⊥

/-- Associative derived series `U_A^(n)` of a submodule `U` of `(P, ·)`. -/
def assocDerivedSeries (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] [SMulCommClass K P P] (U : Submodule K P) : ℕ → Submodule K P :=
  derivedSeries (LinearMap.mul K P) 0 U

/-- Associative solvability of a submodule `U` of `(P, ·)`. -/
def IsAssocSolvable (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] [SMulCommClass K P P] (U : Submodule K P) : Prop :=
  ∃ m : ℕ, assocDerivedSeries K U m = ⊥

/-- Associative annihilator `Ann_A(U) = {x ∈ P | ∀ u ∈ U, x * u = 0}`
(Remark 2.13, `Jin_Hong_4_27__arxiv.tex:L497-499`). -/
def annA (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] (U : Submodule K P) : Submodule K P where
  carrier := {x : P | ∀ u ∈ U, x * u = 0}
  zero_mem' u _ := zero_mul u
  add_mem' hx hy u hu := by rw [add_mul, hx u hu, hy u hu, add_zero]
  smul_mem' c x hx u hu := by rw [smul_mul_assoc, hx u hu, smul_zero]

/-- A transposed Poisson algebra `(P, ·, B)` is *trivial* (`Jin_Hong_4_27__arxiv.tex:L302`) if
either `(P, ·)` or `(P, B)` is trivial. -/
def IsTrivialTransposedPoisson (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P]
    [Module K P] (B : P →ₗ[K] P →ₗ[K] P) : Prop :=
  (∀ x y : P, x * y = 0) ∨ B = 0

/-- Associative Engel subspace `E_P^A(a) = {x ∈ P | ∃ k, P_a^k(x) = 0}`. -/
def engelA (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] [SMulCommClass K P P] (a : P) : Submodule K P :=
  ⨆ k : ℕ, LinearMap.ker (leftMulOp K a ^ k)

/-- The Peirce subspace `(1 - e) · P = {x - x * e | x ∈ P}`. -/
def oneSubIdempotentMul (K : Type*) {P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] [SMulCommClass K P P] (e : P) : Submodule K P :=
  LinearMap.range (LinearMap.id - leftMulOp K e)

/-- Associative nilpotent radical `Nil_A(P)`: sum of all associative-nilpotent ideals of `(P, ·)`.
-/
def assocNilRadical (K P : Type*) [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] [SMulCommClass K P P] : Submodule K P :=
  sSup {I : Submodule K P | (∀ p x, x ∈ I → p * x ∈ I) ∧ IsAssocNilpotent K I}

end AssocOpsExplicit

section AssocOpsLemmas

variable {K P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- Evaluation of `leftMulOp`. -/
@[simp]
theorem leftMulOp_apply (x y : P) : leftMulOp K x y = x * y :=
  rfl

/-- Zeroth term of `assocLowerCentralSeries`. -/
@[simp]
theorem assocLowerCentralSeries_zero (U : Submodule K P) :
    assocLowerCentralSeries K U 0 = U :=
  rfl

/-- Successor term of `assocLowerCentralSeries`. -/
@[simp]
theorem assocLowerCentralSeries_succ (U : Submodule K P) (n : ℕ) :
    assocLowerCentralSeries K U (n + 1) =
      bilinSpan (LinearMap.mul K P) U (assocLowerCentralSeries K U n) := by
  rw [assocLowerCentralSeries]

/-- Characterization of `IsAssocNilpotent`. -/
@[simp]
theorem isAssocNilpotent_iff {U : Submodule K P} :
    IsAssocNilpotent K U ↔ ∃ m : ℕ, assocLowerCentralSeries K U m = ⊥ :=
  Iff.rfl

/-- Zeroth term of `assocDerivedSeries`. -/
@[simp]
theorem assocDerivedSeries_zero (U : Submodule K P) :
    assocDerivedSeries K U 0 = U :=
  derivedSeries_zero _ _ U

/-- Successor term of `assocDerivedSeries`. -/
@[simp]
theorem assocDerivedSeries_succ (U : Submodule K P) (n : ℕ) :
    assocDerivedSeries K U (n + 1) =
      bilinSpan (LinearMap.mul K P) (assocDerivedSeries K U n) (assocDerivedSeries K U n) := by
  unfold assocDerivedSeries
  rw [derivedSeries_succ, bilinSpan_zero, sup_bot_eq]

/-- Characterization of `IsAssocSolvable`. -/
@[simp]
theorem isAssocSolvable_iff {U : Submodule K P} :
    IsAssocSolvable K U ↔ ∃ m : ℕ, assocDerivedSeries K U m = ⊥ :=
  Iff.rfl

omit [SMulCommClass K P P] in
/-- Membership in `annA`. -/
@[simp]
theorem mem_annA {U : Submodule K P} {x : P} : x ∈ annA K U ↔ ∀ u ∈ U, x * u = 0 :=
  Iff.rfl

omit [IsScalarTower K P P] [SMulCommClass K P P] in
/-- Characterization of `IsTrivialTransposedPoisson`. -/
@[simp]
theorem isTrivialTransposedPoisson_iff {B : P →ₗ[K] P →ₗ[K] P} :
    IsTrivialTransposedPoisson K B ↔ (∀ x y : P, x * y = 0) ∨ B = 0 :=
  Iff.rfl

/-- Definitional unfolding of `engelA`. -/
theorem engelA_def (a : P) : engelA K a = ⨆ k : ℕ, LinearMap.ker (leftMulOp K a ^ k) :=
  rfl

/-- Membership in `engelA K a`. -/
@[simp]
theorem mem_engelA {a x : P} : x ∈ engelA K a ↔ ∃ k : ℕ, (leftMulOp K a ^ k) x = 0 := by
  rw [engelA_def]
  have hdir : Directed (· ≤ ·) fun k : ℕ ↦ LinearMap.ker (leftMulOp K a ^ k) := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro y hy
      rw [LinearMap.mem_ker] at hy ⊢
      have hsplit : max i j = (max i j - i) + i := (Nat.sub_add_cancel (le_max_left i j)).symm
      rw [hsplit, pow_add, mul_apply_eq_comp, hy, map_zero]
    · intro y hy
      rw [LinearMap.mem_ker] at hy ⊢
      have hsplit : max i j = (max i j - j) + j := (Nat.sub_add_cancel (le_max_right i j)).symm
      rw [hsplit, pow_add, mul_apply_eq_comp, hy, map_zero]
  rw [Submodule.mem_iSup_of_directed _ hdir]
  simp only [LinearMap.mem_ker]

omit [IsScalarTower K P P] [SMulCommClass K P P] in
/-- Principal idempotent of `(P, ·)`: a nonzero idempotent orthogonal to no nonzero idempotent
(`Jin_Hong_4_27__arxiv.tex:L881`). -/
def IsPrincipalIdempotent (e : P) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ u : P, IsIdempotentElem u → u * e = 0 → u = 0

omit [IsScalarTower K P P] [SMulCommClass K P P] in
/-- Characterization of `IsPrincipalIdempotent`. -/
@[simp]
theorem isPrincipalIdempotent_iff {e : P} :
    IsPrincipalIdempotent e ↔
      IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ u : P, IsIdempotentElem u → u * e = 0 → u = 0 :=
  Iff.rfl

/-- Membership in `oneSubIdempotentMul`. -/
@[simp]
theorem mem_oneSubIdempotentMul {e y : P} :
    y ∈ oneSubIdempotentMul K e ↔ ∃ x : P, x - e * x = y := by
  unfold oneSubIdempotentMul
  simp [LinearMap.mem_range]

/-- Definitional unfolding of `assocNilRadical`. -/
theorem assocNilRadical_def :
    assocNilRadical K P =
      sSup {I : Submodule K P | (∀ p x, x ∈ I → p * x ∈ I) ∧ IsAssocNilpotent K I} :=
  rfl

end AssocOpsLemmas

section LieAndDialgebraOps

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- Left bracket operator `Q_x : y ↦ B x y`. -/
def leftBrOp (B : P →ₗ[K] P →ₗ[K] P) (x : P) : Module.End K P := B x

/-- Evaluation of `leftBrOp`. -/
@[simp]
theorem leftBrOp_apply (B : P →ₗ[K] P →ₗ[K] P) (x y : P) : leftBrOp B x y = B x y :=
  rfl

/-- Lie lower central series `U_L^0 = U`, `U_L^(n+1) = [U, U_L^n]`. -/
def lieLowerCentralSeries (B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : ℕ → Submodule K P
  | 0 => U
  | n + 1 => bilinSpan B U (lieLowerCentralSeries B U n)

/-- Zeroth term of `lieLowerCentralSeries`. -/
@[simp]
theorem lieLowerCentralSeries_zero (B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) :
    lieLowerCentralSeries B U 0 = U :=
  rfl

/-- Successor term of `lieLowerCentralSeries`. -/
@[simp]
theorem lieLowerCentralSeries_succ (B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) (n : ℕ) :
    lieLowerCentralSeries B U (n + 1) = bilinSpan B U (lieLowerCentralSeries B U n) := by
  rw [lieLowerCentralSeries]

/-- Lie nilpotency of a submodule `U` under `B`. -/
def IsLieNilpotent (B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : Prop :=
  ∃ m : ℕ, lieLowerCentralSeries B U m = ⊥

/-- Characterization of `IsLieNilpotent`. -/
@[simp]
theorem isLieNilpotent_iff {B : P →ₗ[K] P →ₗ[K] P} {U : Submodule K P} :
    IsLieNilpotent B U ↔ ∃ m : ℕ, lieLowerCentralSeries B U m = ⊥ :=
  Iff.rfl

/-- Dialgebra annihilator `Ann_P(U) = {x ∈ P | x·U = U·x = [x,U] = [U,x] = 0}`
(Definition 2.11, `Jin_Hong_4_27__arxiv.tex:L485-491`). -/
def annihilator (M B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : Submodule K P where
  carrier := {x : P | ∀ u ∈ U, M x u = 0 ∧ M u x = 0 ∧ B x u = 0 ∧ B u x = 0}
  zero_mem' u _ := by simp
  add_mem' hx hy u hu := by
    have h1 := hx u hu
    have h2 := hy u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_add, LinearMap.add_apply, h1.1, h2.1, add_zero]
    · rw [map_add, h1.2.1, h2.2.1, add_zero]
    · rw [map_add, LinearMap.add_apply, h1.2.2.1, h2.2.2.1, add_zero]
    · rw [map_add, h1.2.2.2, h2.2.2.2, add_zero]
  smul_mem' c x hx u hu := by
    have h1 := hx u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, h1.1, smul_zero]
    · rw [map_smul, h1.2.1, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, h1.2.2.1, smul_zero]
    · rw [map_smul, h1.2.2.2, smul_zero]

/-- Membership in `annihilator`. -/
@[simp]
theorem mem_annihilator {M B : P →ₗ[K] P →ₗ[K] P} {U : Submodule K P} {x : P} :
    x ∈ annihilator M B U ↔ ∀ u ∈ U, M x u = 0 ∧ M u x = 0 ∧ B x u = 0 ∧ B u x = 0 :=
  Iff.rfl

/-- Lie annihilator `Ann_L(U) = {x ∈ P | ∀ u ∈ U, B x u = 0}`
(Remark 2.13, `Jin_Hong_4_27__arxiv.tex:L497-499`). -/
def annL (B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) : Submodule K P where
  carrier := {x : P | ∀ u ∈ U, B x u = 0}
  zero_mem' u _ := by simp
  add_mem' hx hy u hu := by rw [map_add, LinearMap.add_apply, hx u hu, hy u hu, add_zero]
  smul_mem' c x hx u hu := by rw [map_smul, LinearMap.smul_apply, hx u hu, smul_zero]

/-- Membership in `annL`. -/
@[simp]
theorem mem_annL {B : P →ₗ[K] P →ₗ[K] P} {U : Submodule K P} {x : P} :
    x ∈ annL B U ↔ ∀ u ∈ U, B x u = 0 :=
  Iff.rfl

/-- Dialgebra normalizer `N(A) = {x ∈ P | A·x + x·A + [A,x] + [x,A] ⊆ A}`
(Definition 2.11, `Jin_Hong_4_27__arxiv.tex:L485-491`, and `Jin_Hong_4_27__arxiv.tex:L494-496`). -/
def normalizer (M B : P →ₗ[K] P →ₗ[K] P) (A : DialgebraSubalgebra M B) : Submodule K P where
  carrier := {x : P | ∀ a ∈ A, M a x ∈ A ∧ M x a ∈ A ∧ B a x ∈ A ∧ B x a ∈ A}
  zero_mem' a _ := by simp [A.zero_mem]
  add_mem' hx hy a ha := by
    have h1 := hx a ha
    have h2 := hy a ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_add]
      exact A.add_mem h1.1 h2.1
    · rw [map_add, LinearMap.add_apply]
      exact A.add_mem h1.2.1 h2.2.1
    · rw [map_add]
      exact A.add_mem h1.2.2.1 h2.2.2.1
    · rw [map_add, LinearMap.add_apply]
      exact A.add_mem h1.2.2.2 h2.2.2.2
  smul_mem' c x hx a ha := by
    have h1 := hx a ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_smul]
      exact A.smul_mem c h1.1
    · rw [map_smul, LinearMap.smul_apply]
      exact A.smul_mem c h1.2.1
    · rw [map_smul]
      exact A.smul_mem c h1.2.2.1
    · rw [map_smul, LinearMap.smul_apply]
      exact A.smul_mem c h1.2.2.2

/-- Membership in `normalizer`. -/
@[simp]
theorem mem_normalizer {M B : P →ₗ[K] P →ₗ[K] P} {A : DialgebraSubalgebra M B} {x : P} :
    x ∈ normalizer M B A ↔ ∀ a ∈ A, M a x ∈ A ∧ M x a ∈ A ∧ B a x ∈ A ∧ B x a ∈ A :=
  Iff.rfl

/-- Lie Engel subspace `E_P^L(a) = {x ∈ P | ∃ k, Q_a^k(x) = 0}`
(Remark 2.13, `Jin_Hong_4_27__arxiv.tex:L497-499`). -/
def engelL (B : P →ₗ[K] P →ₗ[K] P) (a : P) : Submodule K P :=
  ⨆ k : ℕ, LinearMap.ker (leftBrOp B a ^ k)

/-- Definitional unfolding of `engelL`. -/
theorem engelL_def (B : P →ₗ[K] P →ₗ[K] P) (a : P) :
    engelL B a = ⨆ k : ℕ, LinearMap.ker (leftBrOp B a ^ k) :=
  rfl

/-- Membership in `engelL B a`. -/
@[simp]
theorem mem_engelL {B : P →ₗ[K] P →ₗ[K] P} {a x : P} :
    x ∈ engelL B a ↔ ∃ k : ℕ, (leftBrOp B a ^ k) x = 0 := by
  rw [engelL_def]
  have hdir : Directed (· ≤ ·) fun k : ℕ ↦ LinearMap.ker (leftBrOp B a ^ k) := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro y hy
      rw [LinearMap.mem_ker] at hy ⊢
      have hsplit : max i j = (max i j - i) + i := (Nat.sub_add_cancel (le_max_left i j)).symm
      rw [hsplit, pow_add, mul_apply_eq_comp, hy, map_zero]
    · intro y hy
      rw [LinearMap.mem_ker] at hy ⊢
      have hsplit : max i j = (max i j - j) + j := (Nat.sub_add_cancel (le_max_right i j)).symm
      rw [hsplit, pow_add, mul_apply_eq_comp, hy, map_zero]
  rw [Submodule.mem_iSup_of_directed _ hdir]
  simp only [LinearMap.mem_ker]

/-- A `1/2`-derivation of `(P, B)`: `2 • φ(B x y) = B (φ x) y + B x (φ y)`. -/
def IsHalfDerivation (B : P →ₗ[K] P →ₗ[K] P) (φ : P →ₗ[K] P) : Prop :=
  ∀ x y : P, (2 : ℕ) • φ (B x y) = B (φ x) y + B x (φ y)

/-- Characterization of `IsHalfDerivation`. -/
@[simp]
theorem isHalfDerivation_iff {B : P →ₗ[K] P →ₗ[K] P} {φ : P →ₗ[K] P} :
    IsHalfDerivation B φ ↔ ∀ x y : P, (2 : ℕ) • φ (B x y) = B (φ x) y + B x (φ y) :=
  Iff.rfl

/-- `(P, B, φ)` is a *Hom-Lie algebra* if `B` is alternating and satisfies the `φ`-twisted Jacobi
identity `B (φ x) (B y z) + B (φ y) (B z x) + B (φ z) (B x y) = 0`. -/
def IsHomLieAlgebra (B : P →ₗ[K] P →ₗ[K] P) (φ : P →ₗ[K] P) : Prop :=
  (∀ x : P, B x x = 0) ∧
    ∀ x y z : P, B (φ x) (B y z) + B (φ y) (B z x) + B (φ z) (B x y) = 0

/-- Characterization of `IsHomLieAlgebra`. -/
@[simp]
theorem isHomLieAlgebra_iff {B : P →ₗ[K] P →ₗ[K] P} {φ : P →ₗ[K] P} :
    IsHomLieAlgebra B φ ↔
      (∀ x : P, B x x = 0) ∧
        ∀ x y z : P, B (φ x) (B y z) + B (φ y) (B z x) + B (φ z) (B x y) = 0 :=
  Iff.rfl

/-- A Hom-Lie algebra `(P, B, φ)` is *multiplicative* if `φ` is a Lie endomorphism. -/
def IsMultiplicativeHomLieAlgebra (B : P →ₗ[K] P →ₗ[K] P) (φ : P →ₗ[K] P) : Prop :=
  IsHomLieAlgebra B φ ∧ ∀ x y : P, φ (B x y) = B (φ x) (φ y)

/-- Characterization of `IsMultiplicativeHomLieAlgebra`. -/
@[simp]
theorem isMultiplicativeHomLieAlgebra_iff {B : P →ₗ[K] P →ₗ[K] P} {φ : P →ₗ[K] P} :
    IsMultiplicativeHomLieAlgebra B φ ↔
      IsHomLieAlgebra B φ ∧ ∀ x y : P, φ (B x y) = B (φ x) (φ y) :=
  Iff.rfl

/-- Lie nilpotent radical `Nil_L(P)`: sum of all Lie-nilpotent Lie ideals of `(P, B)`. -/
def lieNilRadical (B : P →ₗ[K] P →ₗ[K] P) : Submodule K P :=
  sSup {I : Submodule K P | (∀ p x, x ∈ I → B p x ∈ I) ∧ IsLieNilpotent B I}

/-- Definitional unfolding of `lieNilRadical`. -/
theorem lieNilRadical_def (B : P →ₗ[K] P →ₗ[K] P) :
    lieNilRadical B =
      sSup {I : Submodule K P | (∀ p x, x ∈ I → B p x ∈ I) ∧ IsLieNilpotent B I} :=
  rfl

end LieAndDialgebraOps

/-! ### 3. Frattini Subalgebra, Frattini Ideal, Subideals, Radicals, Socles, and Direct Sums -/

section FrattiniAndSocleDefs

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- The *Frattini subalgebra* `F(P)` is the intersection of all maximal subalgebras of `P`
(Definition 4.1, `Jin_Hong_4_27__arxiv.tex:L739-741`). -/
def frattiniSubalgebra (M B : P →ₗ[K] P →ₗ[K] P) : DialgebraSubalgebra M B :=
  sInf {A : DialgebraSubalgebra M B | IsCoatom A}

/-- Definitional unfolding of `frattiniSubalgebra`. -/
theorem frattiniSubalgebra_def (M B : P →ₗ[K] P →ₗ[K] P) :
    frattiniSubalgebra M B = sInf {A : DialgebraSubalgebra M B | IsCoatom A} :=
  rfl

/-- Membership in `frattiniSubalgebra`. -/
@[simp]
theorem mem_frattiniSubalgebra {M B : P →ₗ[K] P →ₗ[K] P} {x : P} :
    x ∈ frattiniSubalgebra M B ↔ ∀ A : DialgebraSubalgebra M B, IsCoatom A → x ∈ A := by
  rw [frattiniSubalgebra_def, DialgebraSubalgebra.mem_sInf]
  rfl

/-- The *Frattini ideal* `φ(P)` is the largest ideal of `P` contained in `F(P)`
(Definition 4.1, `Jin_Hong_4_27__arxiv.tex:L739-741`). -/
def frattiniIdeal (M B : P →ₗ[K] P →ₗ[K] P) : DialgebraIdeal M B :=
  sSup {I : DialgebraIdeal M B | I.toSubalgebra ≤ frattiniSubalgebra M B}

/-- Definitional unfolding of `frattiniIdeal`. -/
theorem frattiniIdeal_def (M B : P →ₗ[K] P →ₗ[K] P) :
    frattiniIdeal M B =
      sSup {I : DialgebraIdeal M B | I.toSubalgebra ≤ frattiniSubalgebra M B} :=
  rfl

/-- `φ(P) ≤ F(P)`. -/
theorem frattiniIdeal_le_frattiniSubalgebra (M B : P →ₗ[K] P →ₗ[K] P) :
    (frattiniIdeal M B).toSubalgebra ≤ frattiniSubalgebra M B := by
  intro x hx
  rw [DialgebraIdeal.toSubalgebra_toSubmodule, frattiniIdeal_def, DialgebraIdeal.toSubmodule_sSup]
    at hx
  have hle : sSup (DialgebraIdeal.toSubmodule ''
      {I : DialgebraIdeal M B | I.toSubalgebra ≤ frattiniSubalgebra M B}) ≤
      (frattiniSubalgebra M B).toSubmodule := by
    refine sSup_le ?_
    rintro _ ⟨I, hI, rfl⟩
    intro y hy
    exact hI (by rwa [DialgebraIdeal.toSubalgebra_toSubmodule])
  exact hle hx

/-- Any ideal contained in `F(P)` is contained in `φ(P)`. -/
theorem le_frattiniIdeal_of_le_frattiniSubalgebra {M B : P →ₗ[K] P →ₗ[K] P}
    {I : DialgebraIdeal M B} (hI : I.toSubalgebra ≤ frattiniSubalgebra M B) :
    I ≤ frattiniIdeal M B := by
  rw [frattiniIdeal_def]
  exact le_sSup hI

/-- `J(P)`: the intersection of all maximal ideals of `P`
(Proposition 4.3 (b), `Jin_Hong_4_27__arxiv.tex:L752`). -/
def maxIdealInf (M B : P →ₗ[K] P →ₗ[K] P) : DialgebraIdeal M B :=
  sInf {I : DialgebraIdeal M B | IsCoatom I}

/-- Definitional unfolding of `maxIdealInf`. -/
theorem maxIdealInf_def (M B : P →ₗ[K] P →ₗ[K] P) :
    maxIdealInf M B = sInf {I : DialgebraIdeal M B | IsCoatom I} :=
  rfl

/-- Membership in `maxIdealInf`. -/
@[simp]
theorem mem_maxIdealInf {M B : P →ₗ[K] P →ₗ[K] P} {x : P} :
    x ∈ maxIdealInf M B ↔ ∀ I : DialgebraIdeal M B, IsCoatom I → x ∈ I := by
  rw [maxIdealInf_def, DialgebraIdeal.mem_sInf]
  rfl

/-- A subalgebra `A` is a *subideal* of `(P, M, B)` if there is a finite chain of subalgebras
`A = A_0 ≤ A_1 ≤ ... ≤ A_r = P` where each `A_i` is an ideal of `A_{i+1}`. -/
def IsSubideal (M B : P →ₗ[K] P →ₗ[K] P) (A : DialgebraSubalgebra M B) : Prop :=
  ∃ (r : ℕ) (f : Fin (r + 1) → DialgebraSubalgebra M B),
    f 0 = A ∧ f (Fin.last r) = ⊤ ∧
      ∀ i : Fin r, f i.castSucc ≤ f i.succ ∧
        ∀ x ∈ f i.castSucc, ∀ y ∈ f i.succ,
          M x y ∈ f i.castSucc ∧ M y x ∈ f i.castSucc ∧
            B x y ∈ f i.castSucc ∧ B y x ∈ f i.castSucc

/-- Definitional unfolding of `IsSubideal`. -/
theorem isSubideal_def (M B : P →ₗ[K] P →ₗ[K] P) (A : DialgebraSubalgebra M B) :
    IsSubideal M B A =
      ∃ (r : ℕ) (f : Fin (r + 1) → DialgebraSubalgebra M B),
        f 0 = A ∧ f (Fin.last r) = ⊤ ∧
          ∀ i : Fin r, f i.castSucc ≤ f i.succ ∧
            ∀ x ∈ f i.castSucc, ∀ y ∈ f i.succ,
              M x y ∈ f i.castSucc ∧ M y x ∈ f i.castSucc ∧
                B x y ∈ f i.castSucc ∧ B y x ∈ f i.castSucc :=
  rfl

/-- Every ideal of `P` is a subideal of `P`. -/
theorem DialgebraIdeal.isSubideal {M B : P →ₗ[K] P →ₗ[K] P} (I : DialgebraIdeal M B) :
    IsSubideal M B I.toSubalgebra := by
  rw [isSubideal_def]
  refine ⟨1, ![I.toSubalgebra, ⊤], rfl, rfl, fun i ↦ ?_⟩
  fin_cases i
  refine ⟨le_top, fun x hx y _ ↦ ?_⟩
  simp only [Fin.zero_eta, Fin.castSucc_zero, Matrix.cons_val_zero,
    DialgebraIdeal.mem_toSubalgebra] at hx ⊢
  exact ⟨I.mul_mem_right y hx, I.mul_mem_left y hx, I.br_mem_right y hx, I.br_mem_left y hx⟩

/-- The *Frattini series* `F_0 = P`, `F_{i+1} = F(F_i)` as a sequence of subalgebras of `P`
(Definition 4.19, `Jin_Hong_4_27__arxiv.tex:L947-949`). -/
def frattiniSeries (M B : P →ₗ[K] P →ₗ[K] P) : ℕ → DialgebraSubalgebra M B
  | 0 => ⊤
  | i + 1 =>
      let Fi := frattiniSeries M B i
      Fi.mapSubtype (frattiniSubalgebra Fi.restrictMul Fi.restrictBr)

/-- Zeroth term of `frattiniSeries`. -/
@[simp]
theorem frattiniSeries_zero (M B : P →ₗ[K] P →ₗ[K] P) :
    frattiniSeries M B 0 = ⊤ :=
  rfl

/-- Successor term of `frattiniSeries`. -/
theorem frattiniSeries_succ (M B : P →ₗ[K] P →ₗ[K] P) (i : ℕ) :
    frattiniSeries M B (i + 1) =
      (frattiniSeries M B i).mapSubtype
        (frattiniSubalgebra (frattiniSeries M B i).restrictMul
          (frattiniSeries M B i).restrictBr) := by
  rw [frattiniSeries]

/-- The *Frattini index* of `(P, M, B)`: the least `m : ℕ` such that `F_m = ⊥`
(Definition 4.19, `Jin_Hong_4_27__arxiv.tex:L947-949`). -/
noncomputable def frattiniIndex (M B : P →ₗ[K] P →ₗ[K] P) : ℕ :=
  sInf {m : ℕ | frattiniSeries M B m = ⊥}

/-- Definitional unfolding of `frattiniIndex`. -/
theorem frattiniIndex_def (M B : P →ₗ[K] P →ₗ[K] P) :
    frattiniIndex M B = sInf {m : ℕ | frattiniSeries M B m = ⊥} :=
  rfl

/-- The *nilpotent radical* `Nil(P)` is the sum of all nilpotent ideals of `(P, M, B)`
(`Jin_Hong_4_27__arxiv.tex:L668`). -/
def nilRadical (M B : P →ₗ[K] P →ₗ[K] P) : DialgebraIdeal M B :=
  sSup {I : DialgebraIdeal M B | IsDialgebraNilpotent M B I.toSubmodule}

/-- Definitional unfolding of `nilRadical`. -/
theorem nilRadical_def (M B : P →ₗ[K] P →ₗ[K] P) :
    nilRadical M B = sSup {I : DialgebraIdeal M B | IsDialgebraNilpotent M B I.toSubmodule} :=
  rfl

/-- Every nilpotent ideal is contained in `nilRadical M B`. -/
theorem le_nilRadical_of_isDialgebraNilpotent {M B : P →ₗ[K] P →ₗ[K] P}
    {I : DialgebraIdeal M B} (hI : IsDialgebraNilpotent M B I.toSubmodule) :
    I ≤ nilRadical M B := by
  rw [nilRadical_def]
  exact le_sSup hI

/-- The *socle* `Soc(P)` is the sum of all minimal ideals of `(P, M, B)`
(Definition 4.22, `Jin_Hong_4_27__arxiv.tex:L995-998`). -/
def socle (M B : P →ₗ[K] P →ₗ[K] P) : DialgebraIdeal M B :=
  sSup {I : DialgebraIdeal M B | IsAtom I}

/-- Definitional unfolding of `socle`. -/
theorem socle_def (M B : P →ₗ[K] P →ₗ[K] P) :
    socle M B = sSup {I : DialgebraIdeal M B | IsAtom I} :=
  rfl

/-- Every minimal ideal is contained in `socle M B`. -/
theorem le_socle_of_isAtom {M B : P →ₗ[K] P →ₗ[K] P} {I : DialgebraIdeal M B} (hI : IsAtom I) :
    I ≤ socle M B := by
  rw [socle_def]
  exact le_sSup hI

/-- The *zero socle* `Zsoc(P)` is the sum of all minimal abelian ideals of `(P, M, B)`
(Definition 4.22, `Jin_Hong_4_27__arxiv.tex:L995-998`). -/
def zeroSocle (M B : P →ₗ[K] P →ₗ[K] P) : DialgebraIdeal M B :=
  sSup {I : DialgebraIdeal M B | IsAtom I ∧ IsAbelianSubmodule M B I.toSubmodule}

/-- Definitional unfolding of `zeroSocle`. -/
theorem zeroSocle_def (M B : P →ₗ[K] P →ₗ[K] P) :
    zeroSocle M B =
      sSup {I : DialgebraIdeal M B | IsAtom I ∧ IsAbelianSubmodule M B I.toSubmodule} :=
  rfl

/-- Every minimal abelian ideal is contained in `zeroSocle M B`. -/
theorem le_zeroSocle_of_isAtom_abelian {M B : P →ₗ[K] P →ₗ[K] P} {I : DialgebraIdeal M B}
    (hI : IsAtom I) (hab : IsAbelianSubmodule M B I.toSubmodule) :
    I ≤ zeroSocle M B := by
  rw [zeroSocle_def]
  exact le_sSup ⟨hI, hab⟩

/-- `P = U ⊕ V` as an internal direct sum of dialgebras: `U` and `V` are complementary submodules
and all cross-products `M(U,V)`, `M(V,U)`, `B(U,V)`, `B(V,U)` vanish. -/
def IsInternalAlgebraDirectSum (M B : P →ₗ[K] P →ₗ[K] P)
    (U V : DialgebraSubalgebra M B) : Prop :=
  IsCompl U.toSubmodule V.toSubmodule ∧
    bilinSpan M U.toSubmodule V.toSubmodule = ⊥ ∧
    bilinSpan M V.toSubmodule U.toSubmodule = ⊥ ∧
    bilinSpan B U.toSubmodule V.toSubmodule = ⊥ ∧
    bilinSpan B V.toSubmodule U.toSubmodule = ⊥

/-- Characterization of `IsInternalAlgebraDirectSum`. -/
@[simp]
theorem isInternalAlgebraDirectSum_iff {M B : P →ₗ[K] P →ₗ[K] P}
    {U V : DialgebraSubalgebra M B} :
    IsInternalAlgebraDirectSum M B U V ↔
      IsCompl U.toSubmodule V.toSubmodule ∧
        bilinSpan M U.toSubmodule V.toSubmodule = ⊥ ∧
        bilinSpan M V.toSubmodule U.toSubmodule = ⊥ ∧
        bilinSpan B U.toSubmodule V.toSubmodule = ⊥ ∧
        bilinSpan B V.toSubmodule U.toSubmodule = ⊥ :=
  Iff.rfl

end FrattiniAndSocleDefs

end Papers.arxiv_2604_25586
