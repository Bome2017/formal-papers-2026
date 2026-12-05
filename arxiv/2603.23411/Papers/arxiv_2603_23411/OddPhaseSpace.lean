module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing-Sheng Lin, Tai-Hua Heng, "Deformation
   quantization for systems with second-class constraints in deformed fermionic phase space",
   arXiv:2603.23411, https://arxiv.org/abs/2603.23411, DOI:
   https://doi.org/10.1142/S0217732322501073. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SuperPoisson
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Odd Phase Space, Left/Right Grassmann Derivatives, and Symmetric Poisson Tensors

This module formalizes the odd (Grassmann) phase-space calculus and super-Poisson bracket formalism
from Section 2 of Lin and Heng, *Deformation quantization for systems with second-class constraints
in deformed fermionic phase space* (`arXiv:2603.23411`).

Using `ExteriorAlgebra R (Fin m → R)` equipped with its canonical `ZMod 2`-grading
`CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))` as the carrier of Grassmann phase-space
functions, we establish:
1. Grassmann coordinate generators `grassmannGen R i`, coordinate dual functionals
   `grassmannCoordDual R i`, left Grassmann derivatives `grassmannLeftDeriv R i` (via
   `CliffordAlgebra.contractLeft`), and right Grassmann derivatives `grassmannRightDeriv R i`
   (via `ExteriorAlgebra.paperRightDeriv`), together with generator evaluations, Koszul parity
   relations, graded Leibniz rules, anticommutation, and square-zero laws.
2. The general deformed odd Poisson bracket `symmetricOddBracket A` associated to an `m × m`
   matrix `A`, proving that `symmetricOddBracket A` satisfies all four axioms of
   `Superalgebra.IsSuperPoissonBracket` whenever `A` is symmetric (`A.IsSymm`).
3. The canonical `2n`-dimensional odd phase space `ExteriorAlgebra R (Fin (n + n) → R)` with
   coordinates `oddPhaseTheta R α` and conjugate momenta `oddPhasePi R α`, the canonical Poisson
   tensor `canonicalOddPoissonMatrix R n`, and the canonical bracket relations
   `{θ_α, π_β} = δ_{αβ}` and `{θ_α, θ_β} = {π_α, π_β} = 0`.

## Main declarations

- `Papers.arxiv_2603_23411.grassmannGen`, `Papers.arxiv_2603_23411.grassmannCoordDual`,
  `Papers.arxiv_2603_23411.grassmannLeftDeriv`, `Papers.arxiv_2603_23411.grassmannRightDeriv`:
  coordinate generators and left/right odd derivatives on `ExteriorAlgebra R (Fin m → R)`.
- `Papers.arxiv_2603_23411.symmetricOddBracket`,
  `Papers.arxiv_2603_23411.symmetricOddBracket_gen`,
  `Papers.arxiv_2603_23411.isSuperPoissonBracket_symmetricOddBracket`: general odd Poisson
  bracket for a symmetric matrix `A` and proof that it is a `ZMod 2`-graded super-Poisson bracket.
- `Papers.arxiv_2603_23411.oddPhaseTheta`, `Papers.arxiv_2603_23411.oddPhasePi`,
  `Papers.arxiv_2603_23411.canonicalOddPoissonMatrix`,
  `Papers.arxiv_2603_23411.canonicalOddBracket`,
  `Papers.arxiv_2603_23411.isSuperPoissonBracket_canonicalOddBracket`: canonical `2n`-dimensional
  odd phase-space coordinates, Poisson tensor, and canonical bracket relations.

## Source correspondence

- `DeformNAC.tex`:
  - Super-Poisson bracket axioms (i)–(iii):
    `Superalgebra.IsSuperPoissonBracket`.
  - Canonical odd Poisson bracket, canonical relations, and `2n × 2n` Poisson tensor
    (Eqs. (2)–(4)):
    `canonicalOddPoissonMatrix`, `canonicalOddBracket`, `canonicalOddBracket_eq_coord_deriv`,
    `canonicalOddBracket_theta_pi`, `canonicalOddBracket_theta_theta`, `canonicalOddBracket_pi_pi`.
  - Left/right Grassmann derivatives and generator evaluation (Eqs. (5)–(6)):
    `grassmannLeftDeriv`, `grassmannRightDeriv`, `grassmannLeftDeriv_eq_koszul_grassmannRightDeriv`,
    `grassmannLeftDeriv_grassmannGen`, `grassmannRightDeriv_grassmannGen`.
  - General symmetric odd Poisson bracket (Eq. (7)):
    `symmetricOddBracket`, `symmetricOddBracket_gen`, `isSuperPoissonBracket_symmetricOddBracket`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ExteriorAlgebra

abbrev paperRightDeriv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : Module.Dual R M) :
    _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M :=
  PaperLib.ExteriorAlgebra.rightOddDeriv φ

end ExteriorAlgebra

namespace Papers.arxiv_2603_23411

open PaperLib

/-! ### 1. Grassmann coordinate generators and left/right odd derivatives -/

section GrassmannCoordinates

variable (R : Type*) [CommRing R] {m : ℕ}

/-- The `i`-th Grassmann coordinate generator `θ_i = ι(e_i)` in `ExteriorAlgebra R (Fin m → R)`. -/
def grassmannGen (i : Fin m) : ExteriorAlgebra R (Fin m → R) :=
  ExteriorAlgebra.ι R (Pi.single i 1)

/-- Definitional unfolding of `grassmannGen R i`. -/
theorem grassmannGen_def (i : Fin m) :
    grassmannGen R i = ExteriorAlgebra.ι R (Pi.single i 1) := rfl

/-- The `i`-th coordinate dual functional `v ↦ v i` on `Fin m → R`. -/
def grassmannCoordDual (i : Fin m) : Module.Dual R (Fin m → R) :=
  LinearMap.proj i

/-- Definitional unfolding of `grassmannCoordDual R i`. -/
theorem grassmannCoordDual_def (i : Fin m) :
    grassmannCoordDual R i = LinearMap.proj i := rfl

/-- Evaluation of `grassmannCoordDual R i` on `v : Fin m → R`. -/
@[simp, grind =]
theorem grassmannCoordDual_apply (i : Fin m) (v : Fin m → R) :
    grassmannCoordDual R i v = v i := rfl

/-- The left Grassmann derivative `→∂_{θ_i}` on `ExteriorAlgebra R (Fin m → R)`, defined as left
interior contraction `CliffordAlgebra.contractLeft (Q := 0) (grassmannCoordDual R i)`. -/
def grassmannLeftDeriv (i : Fin m) :
    ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin m → R))) (grassmannCoordDual R i)

/-- Definitional unfolding of `grassmannLeftDeriv R i`. -/
theorem grassmannLeftDeriv_def (i : Fin m) :
    grassmannLeftDeriv R i =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin m → R)))
        (grassmannCoordDual R i) := rfl

/-- Pointwise evaluation of `grassmannLeftDeriv R i F`. -/
@[simp, grind =]
theorem grassmannLeftDeriv_apply (i : Fin m) (F : ExteriorAlgebra R (Fin m → R)) :
    grassmannLeftDeriv R i F =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin m → R)))
        (grassmannCoordDual R i) F := rfl

/-- The right Grassmann derivative `F ↦ F ←∂_{θ_i}` on `ExteriorAlgebra R (Fin m → R)`, defined via
`ExteriorAlgebra.paperRightDeriv (grassmannCoordDual R i)`. -/
def grassmannRightDeriv (i : Fin m) :
    ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) :=
  ExteriorAlgebra.paperRightDeriv (grassmannCoordDual R i)

/-- Definitional unfolding of `grassmannRightDeriv R i`. -/
theorem grassmannRightDeriv_def (i : Fin m) :
    grassmannRightDeriv R i = ExteriorAlgebra.paperRightDeriv (grassmannCoordDual R i) := rfl

/-- Pointwise evaluation of `grassmannRightDeriv R i F`. -/
@[simp, grind =]
theorem grassmannRightDeriv_apply (i : Fin m) (F : ExteriorAlgebra R (Fin m → R)) :
    grassmannRightDeriv R i F = ExteriorAlgebra.paperRightDeriv (grassmannCoordDual R i) F := rfl

variable {R}

/-- Each Grassmann coordinate generator `grassmannGen R i` has odd (`1`) parity. -/
theorem grassmannGen_mem_evenOdd_one (i : Fin m) :
    grassmannGen R i ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

/-- Each Grassmann coordinate generator squares to zero: `θ_i * θ_i = 0`. -/
@[simp, grind =]
theorem grassmannGen_mul_self (i : Fin m) :
    grassmannGen R i * grassmannGen R i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- Distinct Grassmann coordinate generators anticommute: `θ_i * θ_j = -(θ_j * θ_i)`. -/
theorem grassmannGen_mul_comm (i j : Fin m) :
    grassmannGen R i * grassmannGen R j = -(grassmannGen R j * grassmannGen R i) := by
  have h := Superalgebra.IsSuperCommutative.mul_comm_koszul
    (grassmannGen_mem_evenOdd_one (R := R) i) (grassmannGen_mem_evenOdd_one (R := R) j)
  simpa [Superalgebra.koszulSign_one_one] using h

/-- Left Grassmann derivative on a generator: `→∂_{θ_i} θ_j = δ_{ij}`. -/
@[grind =]
theorem grassmannLeftDeriv_grassmannGen (i j : Fin m) :
    grassmannLeftDeriv R i (grassmannGen R j) =
      algebraMap R (ExteriorAlgebra R (Fin m → R)) (if i = j then 1 else 0) := by
  rw [grassmannLeftDeriv_apply, grassmannGen_def, CliffordAlgebra.contractLeft_ι,
    grassmannCoordDual_apply, Pi.single_apply]

/-- Right Grassmann derivative on a generator: `θ_j ←∂_{θ_i} = -δ_{ij}`. -/
@[grind =]
theorem grassmannRightDeriv_grassmannGen (i j : Fin m) :
    grassmannRightDeriv R i (grassmannGen R j) =
      -algebraMap R (ExteriorAlgebra R (Fin m → R)) (if i = j then 1 else 0) := by
  rw [grassmannRightDeriv_apply, grassmannGen_def, ExteriorAlgebra.rightOddDeriv_ι,
    grassmannCoordDual_apply, Pi.single_apply]

/-- Generator evaluation comparison `θ_j ←∂_{θ_i} = -(→∂_{θ_i} θ_j)`. -/
theorem grassmannRightDeriv_grassmannGen_eq_neg_left (i j : Fin m) :
    grassmannRightDeriv R i (grassmannGen R j) = -grassmannLeftDeriv R i (grassmannGen R j) := by
  rw [grassmannRightDeriv_grassmannGen, grassmannLeftDeriv_grassmannGen]

/-- Left Grassmann differentiation shifts `ZMod 2`-parity by `1`. -/
theorem grassmannLeftDeriv_mem_evenOdd (i : Fin m) {p : ZMod 2}
    {F : ExteriorAlgebra R (Fin m → R)}
    (hF : F ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p) :
    grassmannLeftDeriv R i F ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) (p + 1) :=
  CliffordAlgebra.contractLeft_mem_evenOdd (grassmannCoordDual R i) hF

/-- Right Grassmann differentiation shifts `ZMod 2`-parity by `1`. -/
theorem grassmannRightDeriv_mem_evenOdd (i : Fin m) {p : ZMod 2}
    {F : ExteriorAlgebra R (Fin m → R)}
    (hF : F ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p) :
    grassmannRightDeriv R i F ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) (p + 1) :=
  ExteriorAlgebra.rightOddDeriv_mem_evenOdd (grassmannCoordDual R i) hF

/-- On homogeneous `F` of parity `p`, `→∂_{θ_i} F = (-1)^p (F ←∂_{θ_i})`. -/
theorem grassmannLeftDeriv_eq_koszul_grassmannRightDeriv (i : Fin m) {p : ZMod 2}
    {F : ExteriorAlgebra R (Fin m → R)}
    (hF : F ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p) :
    grassmannLeftDeriv R i F = Superalgebra.koszulSign 1 p • grassmannRightDeriv R i F :=
  ExteriorAlgebra.contractLeft_eq_koszul_rightOddDeriv (grassmannCoordDual R i) hF

/-- On homogeneous `F` of parity `p`, `F ←∂_{θ_i} = (-1)^p (→∂_{θ_i} F)`. -/
theorem grassmannRightDeriv_eq_koszul_grassmannLeftDeriv (i : Fin m) {p : ZMod 2}
    {F : ExteriorAlgebra R (Fin m → R)}
    (hF : F ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p) :
    grassmannRightDeriv R i F = Superalgebra.koszulSign 1 p • grassmannLeftDeriv R i F :=
  ExteriorAlgebra.rightOddDeriv_eq_koszul_contractLeft (grassmannCoordDual R i) hF

/-- Left graded Leibniz rule for `grassmannLeftDeriv R i` on homogeneous left factor `a`. -/
theorem grassmannLeftDeriv_mul (i : Fin m) {p : ZMod 2} {a : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (b : ExteriorAlgebra R (Fin m → R)) :
    grassmannLeftDeriv R i (a * b) =
      grassmannLeftDeriv R i a * b +
        Superalgebra.koszulSign 1 p • (a * grassmannLeftDeriv R i b) := by
  rw [grassmannLeftDeriv_apply, grassmannLeftDeriv_apply, grassmannLeftDeriv_apply,
    CliffordAlgebra.contractLeft_mul, CliffordAlgebra.involute_eq_uzpow_smul_of_mem_evenOdd ha,
    Superalgebra.koszulSign_def, one_mul]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ p) with h | h <;> simp [h]

/-- Right graded Leibniz rule for `grassmannRightDeriv R i` on homogeneous right factor `b`. -/
theorem grassmannRightDeriv_mul (i : Fin m) (a : ExteriorAlgebra R (Fin m → R)) {q : ZMod 2}
    {b : ExteriorAlgebra R (Fin m → R)}
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q) :
    grassmannRightDeriv R i (a * b) =
      a * grassmannRightDeriv R i b +
        Superalgebra.koszulSign 1 q • (grassmannRightDeriv R i a * b) :=
  ExteriorAlgebra.rightOddDeriv_mul (grassmannCoordDual R i) a hb

/-- Square-zero law for left Grassmann derivatives: `→∂_{θ_i} (→∂_{θ_i} F) = 0`. -/
@[grind =]
theorem grassmannLeftDeriv_self (i : Fin m) (F : ExteriorAlgebra R (Fin m → R)) :
    grassmannLeftDeriv R i (grassmannLeftDeriv R i F) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft (grassmannCoordDual R i) F

/-- Square-zero law for right Grassmann derivatives: `(F ←∂_{θ_i}) ←∂_{θ_i} = 0`. -/
@[grind =]
theorem grassmannRightDeriv_self (i : Fin m) (F : ExteriorAlgebra R (Fin m → R)) :
    grassmannRightDeriv R i (grassmannRightDeriv R i F) = 0 :=
  ExteriorAlgebra.rightOddDeriv_rightOddDeriv (grassmannCoordDual R i) F

/-- Anticommutation of left Grassmann derivatives. -/
theorem grassmannLeftDeriv_comm (i j : Fin m) (F : ExteriorAlgebra R (Fin m → R)) :
    grassmannLeftDeriv R i (grassmannLeftDeriv R j F) =
      -grassmannLeftDeriv R j (grassmannLeftDeriv R i F) :=
  CliffordAlgebra.contractLeft_comm (grassmannCoordDual R i) (grassmannCoordDual R j) F

/-- Anticommutation of right Grassmann derivatives. -/
theorem grassmannRightDeriv_comm (i j : Fin m) (F : ExteriorAlgebra R (Fin m → R)) :
    grassmannRightDeriv R i (grassmannRightDeriv R j F) =
      -grassmannRightDeriv R j (grassmannRightDeriv R i F) :=
  ExteriorAlgebra.rightOddDeriv_comm (grassmannCoordDual R i) (grassmannCoordDual R j) F

/-- Left and right Grassmann derivatives commute: `(→∂_{θ_j} F) ←∂_{θ_i} = →∂_{θ_j} (F ←∂_{θ_i})`.
-/
theorem grassmannRightDeriv_grassmannLeftDeriv_comm (i j : Fin m)
    (F : ExteriorAlgebra R (Fin m → R)) :
    grassmannRightDeriv R i (grassmannLeftDeriv R j F) =
      grassmannLeftDeriv R j (grassmannRightDeriv R i F) :=
  ExteriorAlgebra.rightOddDeriv_contractLeft_comm (grassmannCoordDual R i)
    (grassmannCoordDual R j) F

end GrassmannCoordinates

/-! ### 2. General symmetric odd Poisson bracket -/

section SymmetricOddBracket

variable {R : Type*} [CommRing R] {m : ℕ}

private lemma units_smul_mul_left {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_units_smul_right {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma smul_units_smul_comm {M : Type*} [AddCommGroup M] [Module R M]
    (r : R) (u : ℤˣ) (x : M) :
    r • (u • x) = u • (r • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The general odd Poisson bracket `{F, G}_A = - ∑ i, ∑ j, A i j • (F ←∂_{θ_i} * →∂_{θ_j} G)` on
`ExteriorAlgebra R (Fin m → R)` induced by an `m × m` tensor `A`. -/
def symmetricOddBracket (A : Matrix (Fin m) (Fin m) R) :
    ExteriorAlgebra R (Fin m → R) →ₗ[R] ExteriorAlgebra R (Fin m → R) →ₗ[R]
      ExteriorAlgebra R (Fin m → R) :=
  LinearMap.mk₂ R
    (fun F G ↦ -∑ i : Fin m, ∑ j : Fin m,
      A i j • (grassmannRightDeriv R i F * grassmannLeftDeriv R j G))
    (fun F₁ F₂ G ↦ by
      simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib, neg_add])
    (fun r F G ↦ by
      simp only [map_smul, smul_mul_assoc, smul_comm (A _ _) r, ← Finset.smul_sum, smul_neg])
    (fun F G₁ G₂ ↦ by
      simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib, neg_add])
    (fun r F G ↦ by
      simp only [map_smul, mul_smul_comm, smul_comm (A _ _) r, ← Finset.smul_sum, smul_neg])

/-- Definitional unfolding of `symmetricOddBracket A`. -/
theorem symmetricOddBracket_def (A : Matrix (Fin m) (Fin m) R) :
    symmetricOddBracket A =
      LinearMap.mk₂ R
        (fun F G ↦ -∑ i : Fin m, ∑ j : Fin m,
          A i j • (grassmannRightDeriv R i F * grassmannLeftDeriv R j G))
        (fun F₁ F₂ G ↦ by
          simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib, neg_add])
        (fun r F G ↦ by
          simp only [map_smul, smul_mul_assoc, smul_comm (A _ _) r, ← Finset.smul_sum, smul_neg])
        (fun F G₁ G₂ ↦ by
          simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib, neg_add])
        (fun r F G ↦ by
          simp only [map_smul, mul_smul_comm, smul_comm (A _ _) r, ← Finset.smul_sum, smul_neg]) :=
  rfl

/-- Pointwise evaluation of `symmetricOddBracket A F G`. -/
@[simp, grind =]
theorem symmetricOddBracket_apply (A : Matrix (Fin m) (Fin m) R)
    (F G : ExteriorAlgebra R (Fin m → R)) :
    symmetricOddBracket A F G =
      -∑ i : Fin m, ∑ j : Fin m,
        A i j • (grassmannRightDeriv R i F * grassmannLeftDeriv R j G) := rfl

/-- Evaluation of `symmetricOddBracket A` on coordinate generators:
`{θ_i, θ_j}_A = algebraMap R _ (A i j)`. -/
@[grind =]
theorem symmetricOddBracket_gen (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    symmetricOddBracket A (grassmannGen R i) (grassmannGen R j) =
      algebraMap R (ExteriorAlgebra R (Fin m → R)) (A i j) := by
  rw [symmetricOddBracket_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [grassmannRightDeriv_grassmannGen, grassmannLeftDeriv_grassmannGen]
      simp [Algebra.smul_def]
    · intro k _ hkj
      rw [grassmannLeftDeriv_grassmannGen]
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [grassmannRightDeriv_grassmannGen]
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Left-derivative formula for `symmetricOddBracket A F G` on homogeneous `F` of parity `p`:
`{F, G}_A = -(-1)^p ∑ i, ∑ j, A i j • (→∂_{θ_i} F * →∂_{θ_j} G)`. -/
theorem symmetricOddBracket_of_mem_left (A : Matrix (Fin m) (Fin m) R) {p : ZMod 2}
    {F : ExteriorAlgebra R (Fin m → R)}
    (hF : F ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (G : ExteriorAlgebra R (Fin m → R)) :
    symmetricOddBracket A F G =
      -(Superalgebra.koszulSign 1 p •
        ∑ i : Fin m, ∑ j : Fin m,
          A i j • (grassmannLeftDeriv R i F * grassmannLeftDeriv R j G)) := by
  rw [symmetricOddBracket_apply]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [grassmannRightDeriv_eq_koszul_grassmannLeftDeriv i hF, units_smul_mul_left,
    smul_units_smul_comm]

private lemma symmetricOddBracket_mem {A : Matrix (Fin m) (Fin m) R} {p q : ZMod 2}
    {a b : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q) :
    symmetricOddBracket A a b ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) (p + q) := by
  rw [symmetricOddBracket_apply]
  refine neg_mem (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ ?_)
  have hpq : (p + 1) + (q + 1) = p + q := by
    rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;> decide
  exact hpq ▸ SetLike.mul_mem_graded
    (grassmannRightDeriv_mem_evenOdd i ha) (grassmannLeftDeriv_mem_evenOdd j hb)

private lemma symmetricOddBracket_skew {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm)
    {p q : ZMod 2} {a b : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q) :
    symmetricOddBracket A a b =
      -(Superalgebra.koszulSign p q • symmetricOddBracket A b a) := by
  rw [symmetricOddBracket_apply, symmetricOddBracket_apply, smul_neg, neg_neg]
  have hterm : ∀ (i j : Fin m),
      A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j b) =
        -(Superalgebra.koszulSign p q •
          (A j i • (grassmannRightDeriv R j b * grassmannLeftDeriv R i a))) := by
    intro i j
    rw [grassmannRightDeriv_eq_koszul_grassmannLeftDeriv i ha,
      grassmannLeftDeriv_eq_koszul_grassmannRightDeriv j hb,
      units_smul_mul_left, mul_units_smul_right, smul_smul,
      Superalgebra.IsSuperCommutative.mul_comm_koszul
        (grassmannLeftDeriv_mem_evenOdd i ha) (grassmannRightDeriv_mem_evenOdd j hb),
      smul_smul, smul_units_smul_comm, hA.apply i j]
    have hsign : -(Superalgebra.koszulSign 1 p * Superalgebra.koszulSign 1 q *
        Superalgebra.koszulSign (p + 1) (q + 1)) = Superalgebra.koszulSign p q := by
      rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;> decide
    rw [← hsign, Units.neg_smul]
    exact (neg_neg _).symm
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j b)) =
        -(Superalgebra.koszulSign p q • ∑ i : Fin m, ∑ j : Fin m,
          A j i • (grassmannRightDeriv R j b * grassmannLeftDeriv R i a)) := by
    calc
      (∑ i : Fin m, ∑ j : Fin m, A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j b))
        = ∑ i : Fin m, ∑ j : Fin m,
            -(Superalgebra.koszulSign p q •
              (A j i • (grassmannRightDeriv R j b * grassmannLeftDeriv R i a))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = -(Superalgebra.koszulSign p q • ∑ i : Fin m, ∑ j : Fin m,
            A j i • (grassmannRightDeriv R j b * grassmannLeftDeriv R i a)) := by
          simp only [Finset.sum_neg_distrib, Finset.smul_sum]
  rw [hsum, neg_neg, Finset.sum_comm]

private lemma symmetricOddBracket_leibniz_right {A : Matrix (Fin m) (Fin m) R}
    {p q : ZMod 2} {a b : ExteriorAlgebra R (Fin m → R)}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q)
    (c : ExteriorAlgebra R (Fin m → R)) :
    symmetricOddBracket A a (b * c) =
      symmetricOddBracket A a b * c +
        Superalgebra.koszulSign p q • (b * symmetricOddBracket A a c) := by
  rw [symmetricOddBracket_apply, symmetricOddBracket_apply, symmetricOddBracket_apply]
  have hterm : ∀ (i j : Fin m),
      A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j (b * c)) =
        A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j b) * c +
          Superalgebra.koszulSign p q •
            (b * (A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j c))) := by
    intro i j
    rw [grassmannLeftDeriv_mul j hb c, mul_add, mul_units_smul_right,
      ← mul_assoc (grassmannRightDeriv R i a) b,
      Superalgebra.IsSuperCommutative.mul_comm_koszul
        (grassmannRightDeriv_mem_evenOdd i ha) hb,
      units_smul_mul_left, mul_assoc, smul_smul, smul_add, smul_mul_assoc,
      smul_units_smul_comm, mul_smul_comm]
    have hsign : Superalgebra.koszulSign 1 q * Superalgebra.koszulSign (p + 1) q =
        Superalgebra.koszulSign p q := by
      rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;> decide
    rw [← mul_assoc (grassmannRightDeriv R i a), hsign]
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m,
          A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j (b * c))) =
        (∑ i : Fin m, ∑ j : Fin m,
          A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j b)) * c +
          Superalgebra.koszulSign p q •
            (b * ∑ i : Fin m, ∑ j : Fin m,
              A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j c)) := by
    calc
      (∑ i : Fin m, ∑ j : Fin m,
          A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j (b * c)))
        = ∑ i : Fin m, ∑ j : Fin m,
            (A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j b) * c +
              Superalgebra.koszulSign p q •
                (b * (A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j c)))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (∑ i : Fin m, ∑ j : Fin m,
            A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j b)) * c +
          Superalgebra.koszulSign p q •
            (b * ∑ i : Fin m, ∑ j : Fin m,
              A i j • (grassmannRightDeriv R i a * grassmannLeftDeriv R j c)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  rw [hsum, neg_add, neg_mul, mul_neg, smul_neg]

private noncomputable def jacobiTerm1 (A : Matrix (Fin m) (Fin m) R)
    (x y z : ExteriorAlgebra R (Fin m → R)) : ExteriorAlgebra R (Fin m → R) :=
  ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
    (A i j * A k l) •
      ((grassmannRightDeriv R i x * grassmannRightDeriv R k (grassmannLeftDeriv R j y)) *
        grassmannLeftDeriv R l z)

private noncomputable def jacobiTerm2 (A : Matrix (Fin m) (Fin m) R)
    (x y z : ExteriorAlgebra R (Fin m → R)) : ExteriorAlgebra R (Fin m → R) :=
  ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
    (A i j * A k l) •
      ((grassmannRightDeriv R k (grassmannRightDeriv R i x) * grassmannLeftDeriv R j y) *
        grassmannLeftDeriv R l z)

private lemma sum4_klij_to_ijkl {M : Type*} [AddCommMonoid M]
    (f : Fin m → Fin m → Fin m → Fin m → M) :
    (∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, f i j k l) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, f i j k l := by
  have h1 : (∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, f i j k l) =
      ∑ k : Fin m, ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m, f i j k l :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h2 : (∑ k : Fin m, ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m, f i j k l) =
      ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j k l :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h3 : (∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j k l) =
      ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j k l :=
    Finset.sum_comm
  have h4 : (∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m, f i j k l) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, f i j k l :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, h2, h3, h4]

private lemma sum4_ijkl_to_klji {M : Type*} [AddCommMonoid M]
    (f : Fin m → Fin m → Fin m → Fin m → M) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, f i j k l) =
      ∑ k : Fin m, ∑ l : Fin m, ∑ j : Fin m, ∑ i : Fin m, f i j k l := by
  rw [← sum4_klij_to_ijkl]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma unit_smul_sum4 {M : Type*} [AddCommMonoid M] [Module ℤ M]
    (u : ℤˣ) (f : Fin m → Fin m → Fin m → Fin m → M) :
    u • (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, f i j k l) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, u • f i j k l := by
  simp only [Finset.smul_sum]

private lemma sum4_add {M : Type*} [AddCommMonoid M]
    (f g : Fin m → Fin m → Fin m → Fin m → M) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, f i j k l) +
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, g i j k l) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (f i j k l + g i j k l) := by
  simp only [← Finset.sum_add_distrib]

private lemma symmetricOddBracket_nested_decomp (A : Matrix (Fin m) (Fin m) R)
    {q : ZMod 2} {a b : ExteriorAlgebra R (Fin m → R)}
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q)
    (c : ExteriorAlgebra R (Fin m → R)) :
    symmetricOddBracket A (symmetricOddBracket A a b) c =
      jacobiTerm1 A a b c +
        Superalgebra.koszulSign 1 (q + 1) • jacobiTerm2 A a b c := by
  rw [symmetricOddBracket_apply, symmetricOddBracket_apply]
  simp only [map_neg, map_sum, map_smul, neg_mul, smul_neg, Finset.sum_neg_distrib, neg_neg,
    Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
  rw [sum4_klij_to_ijkl (fun i j k l ↦ A k l • (A i j •
    (grassmannRightDeriv R k (grassmannRightDeriv R i a * grassmannLeftDeriv R j b) *
      grassmannLeftDeriv R l c)))]
  have hterm : ∀ i j k l : Fin m,
      A k l • (A i j •
        (grassmannRightDeriv R k (grassmannRightDeriv R i a * grassmannLeftDeriv R j b) *
          grassmannLeftDeriv R l c)) =
      (A i j * A k l) •
        ((grassmannRightDeriv R i a * grassmannRightDeriv R k (grassmannLeftDeriv R j b)) *
          grassmannLeftDeriv R l c) +
      Superalgebra.koszulSign 1 (q + 1) • ((A i j * A k l) •
        ((grassmannRightDeriv R k (grassmannRightDeriv R i a) * grassmannLeftDeriv R j b) *
          grassmannLeftDeriv R l c)) := by
    intro i j k l
    rw [grassmannRightDeriv_mul k (grassmannRightDeriv R i a)
      (grassmannLeftDeriv_mem_evenOdd j hb), add_mul, smul_add, units_smul_mul_left,
      smul_add, smul_smul, smul_smul, smul_units_smul_comm]
    refine congrArg₂ (fun u v : ExteriorAlgebra R (Fin m → R) ↦ u + v) ?_ ?_
    · exact congrArg₂ (fun (s : R) (w : ExteriorAlgebra R (Fin m → R)) ↦ s • w)
        (mul_comm (A k l) (A i j)) rfl
    · refine congrArg (Superalgebra.koszulSign 1 (q + 1) • ·) ?_
      exact congrArg₂ (fun (s : R) (w : ExteriorAlgebra R (Fin m → R)) ↦ s • w)
        (mul_comm (A k l) (A i j)) rfl
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        A k l • (A i j •
          (grassmannRightDeriv R k (grassmannRightDeriv R i a * grassmannLeftDeriv R j b) *
            grassmannLeftDeriv R l c))) =
      jacobiTerm1 A a b c +
        Superalgebra.koszulSign 1 (q + 1) • jacobiTerm2 A a b c := by
    calc
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          A k l • (A i j •
            (grassmannRightDeriv R k (grassmannRightDeriv R i a * grassmannLeftDeriv R j b) *
              grassmannLeftDeriv R l c)))
        = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            ((A i j * A k l) •
              ((grassmannRightDeriv R i a * grassmannRightDeriv R k (grassmannLeftDeriv R j b)) *
                grassmannLeftDeriv R l c) +
              Superalgebra.koszulSign 1 (q + 1) • ((A i j * A k l) •
                ((grassmannRightDeriv R k (grassmannRightDeriv R i a) * grassmannLeftDeriv R j b) *
                  grassmannLeftDeriv R l c))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hterm i j k l
      _ = jacobiTerm1 A a b c +
            Superalgebra.koszulSign 1 (q + 1) • jacobiTerm2 A a b c := by
          simp only [Finset.sum_add_distrib, ← Finset.smul_sum, jacobiTerm1, jacobiTerm2]
  exact hsum

private lemma units_cross_cancel_aux (s : R) (u₁ u₂ u₃ u₄ u₅ u₆ : ℤˣ)
    (w : ExteriorAlgebra R (Fin m → R))
    (h : u₁ * u₂ * (u₃ * u₄) = u₅ * u₆) :
    u₁ • (u₂ • (s • -(u₃ • (u₄ • w)))) + u₅ • (u₆ • (s • w)) = 0 := by
  rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₃ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₄ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₅ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₆ with rfl | rfl <;>
    first | exact absurd h (by decide) | simp

private lemma jacobi_cross_cancel {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm)
    {p q r : ZMod 2} {x y z : ExteriorAlgebra R (Fin m → R)}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p)
    (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) q)
    (hz : z ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) r) :
    Superalgebra.koszulSign p r • (Superalgebra.koszulSign 1 (q + 1) • jacobiTerm2 A x y z) +
      Superalgebra.koszulSign r q • jacobiTerm1 A z x y = 0 := by
  dsimp only [jacobiTerm1, jacobiTerm2]
  rw [unit_smul_sum4, unit_smul_sum4, unit_smul_sum4,
    sum4_ijkl_to_klji (fun i j k l ↦ Superalgebra.koszulSign r q •
      ((A i j * A k l) •
        ((grassmannRightDeriv R i z * grassmannRightDeriv R k (grassmannLeftDeriv R j x)) *
          grassmannLeftDeriv R l y))),
    sum4_add]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hxy_mem :
      grassmannRightDeriv R i (grassmannLeftDeriv R k x) * grassmannLeftDeriv R j y ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) (p + (q + 1)) := by
    have h1 : grassmannRightDeriv R i (grassmannLeftDeriv R k x) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R)) p := by
      have hp11 : (p + 1) + 1 = p := by
        rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;> decide
      exact hp11 ▸ grassmannRightDeriv_mem_evenOdd i (grassmannLeftDeriv_mem_evenOdd k hx)
    exact SetLike.mul_mem_graded h1 (grassmannLeftDeriv_mem_evenOdd j hy)
  have hcomm := Superalgebra.IsSuperCommutative.mul_comm_koszul hxy_mem
    (grassmannLeftDeriv_mem_evenOdd l hz)
  have hcoeff : A l k * A i j = A i j * A k l :=
    (mul_comm (A l k) (A i j)).trans (congrArg (A i j * ·) (hA.apply k l))
  rw [grassmannRightDeriv_comm k i x,
    grassmannRightDeriv_eq_koszul_grassmannLeftDeriv k hx,
    map_units_smul, neg_mul, neg_mul, units_smul_mul_left, units_smul_mul_left, hcomm,
    grassmannRightDeriv_eq_koszul_grassmannLeftDeriv l hz,
    units_smul_mul_left, units_smul_mul_left, mul_assoc, hcoeff, smul_units_smul_comm]
  have hsign : Superalgebra.koszulSign p r * Superalgebra.koszulSign 1 (q + 1) *
      (Superalgebra.koszulSign 1 p * Superalgebra.koszulSign (p + (q + 1)) (r + 1)) =
      Superalgebra.koszulSign r q * Superalgebra.koszulSign 1 r := by
    rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one q with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one r with rfl | rfl <;> decide
  exact units_cross_cancel_aux (A i j * A k l) _ _ _ _ _ _ _ hsign

/-- For any symmetric `m × m` matrix `A`, the odd Poisson bracket `symmetricOddBracket A` is a
`ZMod 2`-graded super-Poisson bracket on `ExteriorAlgebra R (Fin m → R)` equipped with
`CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))`. -/
theorem isSuperPoissonBracket_symmetricOddBracket {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm) :
    Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin m → R))) (symmetricOddBracket A) := by
  rw [Superalgebra.isSuperPoissonBracket_iff]
  refine ⟨fun _ _ _ _ ha hb ↦ symmetricOddBracket_mem ha hb,
    fun _ _ _ _ ha hb ↦ symmetricOddBracket_skew hA ha hb,
    fun _ _ _ _ ha hb c ↦ symmetricOddBracket_leibniz_right ha hb c,
    fun p q r a b c ha hb hc ↦ ?_⟩
  rw [symmetricOddBracket_nested_decomp A hb c,
    symmetricOddBracket_nested_decomp A hc a,
    symmetricOddBracket_nested_decomp A ha b,
    smul_add, smul_add, smul_add]
  have h1 := jacobi_cross_cancel hA ha hb hc
  have h2 := jacobi_cross_cancel hA hb hc ha
  have h3 := jacobi_cross_cancel hA hc ha hb
  calc
    Superalgebra.koszulSign p r • jacobiTerm1 A a b c +
        Superalgebra.koszulSign p r • (Superalgebra.koszulSign 1 (q + 1) • jacobiTerm2 A a b c) +
      (Superalgebra.koszulSign q p • jacobiTerm1 A b c a +
        Superalgebra.koszulSign q p • (Superalgebra.koszulSign 1 (r + 1) • jacobiTerm2 A b c a)) +
      (Superalgebra.koszulSign r q • jacobiTerm1 A c a b +
        Superalgebra.koszulSign r q • (Superalgebra.koszulSign 1 (p + 1) • jacobiTerm2 A c a b))
      = (Superalgebra.koszulSign p r • (Superalgebra.koszulSign 1 (q + 1) • jacobiTerm2 A a b c) +
          Superalgebra.koszulSign r q • jacobiTerm1 A c a b) +
        (Superalgebra.koszulSign q p • (Superalgebra.koszulSign 1 (r + 1) • jacobiTerm2 A b c a) +
          Superalgebra.koszulSign p r • jacobiTerm1 A a b c) +
        (Superalgebra.koszulSign r q • (Superalgebra.koszulSign 1 (p + 1) • jacobiTerm2 A c a b) +
          Superalgebra.koszulSign q p • jacobiTerm1 A b c a) := by abel
    _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]

end SymmetricOddBracket

/-! ### 3. Canonical `2n`-dimensional odd phase space -/

section CanonicalOddPhaseSpace

variable (R : Type*) [CommRing R]

/-- The `α`-th Grassmann position coordinate `θ_α` in `2n`-dimensional odd phase space
`ExteriorAlgebra R (Fin (n + n) → R)`. -/
def oddPhaseTheta {n : ℕ} (α : Fin n) : ExteriorAlgebra R (Fin (n + n) → R) :=
  grassmannGen R (finSumFinEquiv (Sum.inl α))

/-- Definitional unfolding of `oddPhaseTheta R α`. -/
theorem oddPhaseTheta_def {n : ℕ} (α : Fin n) :
    oddPhaseTheta R α = grassmannGen R (finSumFinEquiv (Sum.inl α)) := rfl

/-- The `α`-th Grassmann conjugate momentum coordinate `π_α` in `2n`-dimensional odd phase space
`ExteriorAlgebra R (Fin (n + n) → R)`. -/
def oddPhasePi {n : ℕ} (α : Fin n) : ExteriorAlgebra R (Fin (n + n) → R) :=
  grassmannGen R (finSumFinEquiv (Sum.inr α))

/-- Definitional unfolding of `oddPhasePi R α`. -/
theorem oddPhasePi_def {n : ℕ} (α : Fin n) :
    oddPhasePi R α = grassmannGen R (finSumFinEquiv (Sum.inr α)) := rfl

/-- The canonical `2n × 2n` odd Poisson tensor `[[0, I_n], [I_n, 0]]`. -/
def canonicalOddPoissonMatrix (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) R :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl α, Sum.inr β => if α = β then 1 else 0
    | Sum.inr α, Sum.inl β => if α = β then 1 else 0
    | _, _ => 0

/-- Definitional unfolding of `canonicalOddPoissonMatrix R n`. -/
theorem canonicalOddPoissonMatrix_def (n : ℕ) :
    canonicalOddPoissonMatrix R n =
      Matrix.of fun i j ↦
        match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
        | Sum.inl α, Sum.inr β => if α = β then 1 else 0
        | Sum.inr α, Sum.inl β => if α = β then 1 else 0
        | _, _ => 0 := rfl

/-- Symmetry of the canonical `2n × 2n` odd Poisson tensor `canonicalOddPoissonMatrix R n`. -/
theorem canonicalOddPoissonMatrix_isSymm (n : ℕ) :
    (canonicalOddPoissonMatrix R n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, canonicalOddPoissonMatrix, Matrix.of_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [eq_comm]

/-- The canonical odd Poisson bracket on `2n`-dimensional odd phase space
`ExteriorAlgebra R (Fin (n + n) → R)`. -/
noncomputable def canonicalOddBracket (n : ℕ) :
    ExteriorAlgebra R (Fin (n + n) → R) →ₗ[R] ExteriorAlgebra R (Fin (n + n) → R) →ₗ[R]
      ExteriorAlgebra R (Fin (n + n) → R) :=
  symmetricOddBracket (canonicalOddPoissonMatrix R n)

/-- Definitional unfolding of `canonicalOddBracket R n`. -/
theorem canonicalOddBracket_def (n : ℕ) :
    canonicalOddBracket R n = symmetricOddBracket (canonicalOddPoissonMatrix R n) := rfl

/-- The canonical odd Poisson bracket on `2n`-dimensional odd phase space is a super-Poisson
bracket. -/
theorem isSuperPoissonBracket_canonicalOddBracket (n : ℕ) :
    Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin (n + n) → R)))
      (canonicalOddBracket R n) :=
  isSuperPoissonBracket_symmetricOddBracket (canonicalOddPoissonMatrix_isSymm R n)

/-- Canonical coordinate-momentum odd Poisson bracket: `{θ_α, π_β} = δ_{αβ}`. -/
@[simp, grind =]
theorem canonicalOddBracket_theta_pi {n : ℕ} (α β : Fin n) :
    canonicalOddBracket R n (oddPhaseTheta R α) (oddPhasePi R β) =
      algebraMap R (ExteriorAlgebra R (Fin (n + n) → R)) (if α = β then 1 else 0) := by
  rw [canonicalOddBracket_def, oddPhaseTheta_def, oddPhasePi_def, symmetricOddBracket_gen]
  simp only [canonicalOddPoissonMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Canonical momentum-coordinate odd Poisson bracket: `{π_α, θ_β} = δ_{αβ}`. -/
@[simp, grind =]
theorem canonicalOddBracket_pi_theta {n : ℕ} (α β : Fin n) :
    canonicalOddBracket R n (oddPhasePi R α) (oddPhaseTheta R β) =
      algebraMap R (ExteriorAlgebra R (Fin (n + n) → R)) (if α = β then 1 else 0) := by
  rw [canonicalOddBracket_def, oddPhasePi_def, oddPhaseTheta_def, symmetricOddBracket_gen]
  simp only [canonicalOddPoissonMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Vanishing of canonical coordinate-coordinate odd Poisson brackets: `{θ_α, θ_β} = 0`. -/
@[simp, grind =]
theorem canonicalOddBracket_theta_theta {n : ℕ} (α β : Fin n) :
    canonicalOddBracket R n (oddPhaseTheta R α) (oddPhaseTheta R β) = 0 := by
  rw [canonicalOddBracket_def, oddPhaseTheta_def, oddPhaseTheta_def, symmetricOddBracket_gen]
  simp only [canonicalOddPoissonMatrix, Matrix.of_apply, Equiv.symm_apply_apply, map_zero]

/-- Vanishing of canonical momentum-momentum odd Poisson brackets: `{π_α, π_β} = 0`. -/
@[simp, grind =]
theorem canonicalOddBracket_pi_pi {n : ℕ} (α β : Fin n) :
    canonicalOddBracket R n (oddPhasePi R α) (oddPhasePi R β) = 0 := by
  rw [canonicalOddBracket_def, oddPhasePi_def, oddPhasePi_def, symmetricOddBracket_gen]
  simp only [canonicalOddPoissonMatrix, Matrix.of_apply, Equiv.symm_apply_apply, map_zero]

/-- Canonical left-derivative expansion of `canonicalOddBracket R n F G` for homogeneous `F` of
parity `p`:
`{F, G} = -(-1)^p ∑ α, (→∂_{θ_α} F * →∂_{π_α} G + →∂_{π_α} F * →∂_{θ_α} G)`. -/
theorem canonicalOddBracket_eq_coord_deriv {n : ℕ} {p : ZMod 2}
    {F : ExteriorAlgebra R (Fin (n + n) → R)}
    (hF : F ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (Fin (n + n) → R)) p)
    (G : ExteriorAlgebra R (Fin (n + n) → R)) :
    canonicalOddBracket R n F G =
      -(Superalgebra.koszulSign 1 p •
        ∑ α : Fin n,
          (grassmannLeftDeriv R (finSumFinEquiv (Sum.inl α)) F *
              grassmannLeftDeriv R (finSumFinEquiv (Sum.inr α)) G +
            grassmannLeftDeriv R (finSumFinEquiv (Sum.inr α)) F *
              grassmannLeftDeriv R (finSumFinEquiv (Sum.inl α)) G)) := by
  rw [canonicalOddBracket_def, symmetricOddBracket_of_mem_left _ hF G]
  congr 2
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)), Finset.sum_add_distrib]
  simp only [Fintype.sum_sum_type]
  refine congrArg₂ (fun x y : ExteriorAlgebra R (Fin (n + n) → R) ↦ x + y) ?_ ?_
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))]
    simp only [Fintype.sum_sum_type, canonicalOddPoissonMatrix, Matrix.of_apply,
      Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [hβα.symm]
    · intro hα
      exact absurd (Finset.mem_univ α) hα
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))]
    simp only [Fintype.sum_sum_type, canonicalOddPoissonMatrix, Matrix.of_apply,
      Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [hβα.symm]
    · intro hα
      exact absurd (Finset.mem_univ α) hα

end CanonicalOddPhaseSpace

end Papers.arxiv_2603_23411
