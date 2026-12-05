module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajit Sinha, "Linear Systems as
   Representations of Time Groups", arXiv:2604.08940 (v1), https://arxiv.org/abs/2604.08940v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.OfModule

/-!
# Linear Systems as Representations of Time Groups and Group-Algebra Modules

This module formalizes the representation-theoretic formulation of discrete-time linear dynamical
systems from Sections II, III, and VII of `arXiv:2604.08940v1` (*Linear Systems as Representations
of Time Groups* by Subhrajit Sinha):

1. **Invertible and non-invertible discrete-time state evolution**:
   for an invertible operator $A \in \mathrm{GL}_k(V)$ (or matrix $A \in \mathrm{GL}_n(k)$), the
   state trajectory $x_t = A^t x_0$ satisfies $x_{t+1} = A x_t$, and the time-evolution map
   $\rho : \mathbb{Z} \to \mathrm{GL}_k(V)$, $t \mapsto A^t$, satisfies
   $\rho(t_1 + t_2) = \rho(t_1)\rho(t_2)$ and $\rho(0) = I$. Conversely, any map
   $\rho : \mathbb{Z} \to \mathrm{GL}_k(V)$ satisfying $\rho(t_1 + t_2) = \rho(t_1)\rho(t_2)$ is
   uniquely determined by its unit-time generator $\rho(1)$ via $\rho(t) = \rho(1)^t$. In the
   non-invertible case, $t \mapsto A^t$ defines a semigroup representation
   $(\mathbb{N}, +) \to \mathrm{End}_k(V)$.
2. **Group actions, linear representations, and group-algebra module equivalence**:
   left actions of a group $G$ on a space $X$ correspond to homomorphisms
   $G \to \mathrm{Aut}(X)$; linear representations $\rho : G \to \mathrm{GL}_k(V)$ correspond
   bijectively to `Representation k G V` and to left $k[G]$-module structures on $V$ extending the
   $k$-vector space structure via $(\sum_{g \in G} a_g g) \cdot v = \sum_{g \in G} a_g \rho(g) v$.
3. **Intrinsic linear dynamical systems and Laurent-polynomial module structure**:
   a linear dynamical system with time group $G$ is a group homomorphism
   $\rho : G \to \mathrm{GL}_k(V)$ with state evolution $v_t = \rho(t) v$ and trajectories equal to
   the $G$-orbits. When $G = \mathbb{Z}$, the group algebra is canonically isomorphic to the Laurent
   polynomial algebra $k[x, x^{-1}]$ (`MonoidAlgebra k (Multiplicative ℤ) ≃ₐ[k]
   LaurentPolynomial k`), identifying invertible discrete-time linear systems with
   $k[x, x^{-1}]$-modules in which the indeterminate acts as the unit time shift $A$.

## Main declarations

- `Papers.arxiv_2604_08940.intTrajectory`, `Papers.arxiv_2604_08940.matrixIntTrajectory`,
  `Papers.arxiv_2604_08940.intTimeAction`, `Papers.arxiv_2604_08940.matrixIntTimeAction`,
  `Papers.arxiv_2604_08940.intTimeAction_add`, `Papers.arxiv_2604_08940.intTimeAction_zero`,
  `Papers.arxiv_2604_08940.matrixIntTimeAction_add`,
  `Papers.arxiv_2604_08940.matrixIntTimeAction_zero`,
  `Papers.arxiv_2604_08940.eq_zpow_one_of_map_add`,
  `Papers.arxiv_2604_08940.intTimeHomEquivGL`,
  `Papers.arxiv_2604_08940.intTimeRepresentation`: invertible discrete-time trajectories,
  additive-to-multiplicative law $\rho(t_1 + t_2) = \rho(t_1)\rho(t_2)$, and converse determination
  by $\rho(1)$.
- `Papers.arxiv_2604_08940.natTrajectory`, `Papers.arxiv_2604_08940.natTimeAction`,
  `Papers.arxiv_2604_08940.natTimeAction_add`, `Papers.arxiv_2604_08940.natTimeAction_zero`,
  `Papers.arxiv_2604_08940.natTimeRepresentation`: non-invertible discrete-time semigroup
  evolution $(\mathbb{N}, +) \to \mathrm{End}_k(V)$.
- `Papers.arxiv_2604_08940.GroupRepresentation`, `Papers.arxiv_2604_08940.LinearSystem`,
  `Papers.arxiv_2604_08940.linearSystemEquivRepresentation`,
  `Papers.arxiv_2604_08940.LinearSystem.evolve`,
  `Papers.arxiv_2604_08940.LinearSystem.trajectory`,
  `Papers.arxiv_2604_08940.LinearSystem.trajectory_eq_orbit`: group representations, intrinsic
  linear dynamical systems $\rho : G \to \mathrm{GL}_k(V)$, and trajectory-orbit coincidence.
- `Papers.arxiv_2604_08940.linearSystemEquivGroupAlgebraHom`,
  `Papers.arxiv_2604_08940.representationEquivGroupAlgebraModule`,
  `Papers.arxiv_2604_08940.linearSystemEquivGroupAlgebraModule`,
  `Papers.arxiv_2604_08940.asAlgebraHom_sum_single_apply`,
  `Papers.arxiv_2604_08940.asModule_mul_smul`,
  `Papers.arxiv_2604_08940.asModule_one_smul`: equivalence between linear representations
  $\rho : G \to \mathrm{GL}_k(V)$ and left $k[G]$-module structures on $V$.
- `Papers.arxiv_2604_08940.intGroupAlgebraEquivLaurent`,
  `Papers.arxiv_2604_08940.intTimeLaurentAlgebraHom`,
  `Papers.arxiv_2604_08940.intTimeLaurentEquivGL`: canonical isomorphism
  $k[\mathbb{Z}] \simeq_k k[T, T^{-1}]$ and equivalence between invertible discrete-time linear
  systems and $k[T, T^{-1}]$-algebra actions on $V$.

## Source correspondence

- `main.tex` (`arXiv:2604.08940v1`):
  - Section II:
    - Equations `\label{linear_sys}` & `\label{rho_first_pass}`: `intTrajectory`,
      `intTrajectory_zero`, `intTrajectory_add_one`, `matrixIntTrajectory`,
      `matrixIntTrajectory_zero`, `matrixIntTrajectory_add_one`, `intTimeAction`,
      `matrixIntTimeAction`, `intTimeRepresentation`.
    - Lemma 1 & converse unit-step determination (lines 158–183):
      `intTimeAction_add`, `intTimeAction_zero`, `matrixIntTimeAction_add`,
      `matrixIntTimeAction_zero`, `eq_zpow_one_of_map_add`, `intTimeHomEquivGL`.
    - Remark 2 (lines 194–200): `natTrajectory`, `natTrajectory_zero`, `natTrajectory_add_one`,
      `natTimeAction`, `natTimeAction_add`, `natTimeAction_zero`, `natTimeRepresentation`.
  - Section III:
    - Definition 3 (lines 227–237): `GroupRepresentation`, `mulActionEquivGroupRepresentation`,
      `LinearSystem`, `linearSystemEquivRepresentation`.
    - Proposition 4 (`\label{prop_group_algebra_module}`, lines 243–317):
      `linearSystemEquivGroupAlgebraHom`, `representationEquivGroupAlgebraModule`,
      `linearSystemEquivGroupAlgebraModule`, `asAlgebraHom_sum_single_apply`,
      `asModule_mul_smul`, `asModule_one_smul`, `ofModule'_apply_inv`.
  - Section VII:
    - Laurent polynomial group algebra (lines 329–330, 883–889):
      `intGroupAlgebraEquivLaurent`, `intGroupAlgebraEquivLaurent_single`,
      `intGroupAlgebraEquivLaurent_of_one`, `intGroupAlgebraEquivLaurent_of_neg_one`,
      `intTimeLaurentAlgebraHom`, `intTimeLaurentAlgebraHom_T`, `intTimeLaurentEquivGL`.
    - Definition 16 (lines 903–916): `LinearSystem`, `LinearSystem.evolve`,
      `LinearSystem.trajectory`, `LinearSystem.trajectory_eq_orbit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_08940

open LinearMap Matrix MonoidAlgebra
open scoped LaurentPolynomial

/-! ### Section II: Revisiting Linear Systems and the Time Action of `ℤ` and `ℕ` -/

section DiscreteTimeEvolution

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- The discrete-time trajectory $x_t = A^t x_0$ ($t \in \mathbb{Z}$) of an invertible linear
evolution operator $A \in \mathrm{GL}_k(V)$ starting from initial state $x_0 \in V$. -/
def intTrajectory (A : GeneralLinearGroup k V) (x₀ : V) (t : ℤ) : V :=
  ((A ^ t : GeneralLinearGroup k V) : V →ₗ[k] V) x₀

theorem intTrajectory_def (A : GeneralLinearGroup k V) (x₀ : V) (t : ℤ) :
    intTrajectory A x₀ t = ((A ^ t : GeneralLinearGroup k V) : V →ₗ[k] V) x₀ := rfl

@[simp, grind =]
theorem intTrajectory_zero (A : GeneralLinearGroup k V) (x₀ : V) :
    intTrajectory A x₀ 0 = x₀ := by
  simp [intTrajectory]

/-- The state trajectory $x_t = A^t x_0$ satisfies the discrete-time linear system recurrence
$x_{t+1} = A x_t$ for all $t \in \mathbb{Z}$. -/
@[simp, grind =]
theorem intTrajectory_add_one (A : GeneralLinearGroup k V) (x₀ : V) (t : ℤ) :
    intTrajectory A x₀ (t + 1) = (A : V →ₗ[k] V) (intTrajectory A x₀ t) := by
  rw [intTrajectory, add_comm t 1, zpow_add, zpow_one]
  rfl

/-- The time-evolution map $\rho : \mathbb{Z} \to \mathrm{GL}_k(V)$, $t \mapsto A^t$, induced by an
invertible state transition operator $A \in \mathrm{GL}_k(V)$. -/
def intTimeAction (A : GeneralLinearGroup k V) (t : ℤ) : GeneralLinearGroup k V :=
  A ^ t

theorem intTimeAction_def (A : GeneralLinearGroup k V) (t : ℤ) :
    intTimeAction A t = A ^ t := rfl

/-- The time-evolution map $\rho(t) = A^t$ satisfies $\rho(t_1 + t_2) = \rho(t_1)\rho(t_2)$ for all
$t_1, t_2 \in \mathbb{Z}$. -/
@[simp, grind =]
theorem intTimeAction_add (A : GeneralLinearGroup k V) (t₁ t₂ : ℤ) :
    intTimeAction A (t₁ + t₂) = intTimeAction A t₁ * intTimeAction A t₂ :=
  zpow_add A t₁ t₂

/-- The time-evolution map $\rho(t) = A^t$ sends $0 \in \mathbb{Z}$ to the identity operator. -/
@[simp, grind =]
theorem intTimeAction_zero (A : GeneralLinearGroup k V) :
    intTimeAction A 0 = 1 :=
  zpow_zero A

@[simp, grind =]
theorem intTimeAction_one (A : GeneralLinearGroup k V) :
    intTimeAction A 1 = A :=
  zpow_one A

@[simp, grind =]
theorem intTimeAction_neg (A : GeneralLinearGroup k V) (t : ℤ) :
    intTimeAction A (-t) = (intTimeAction A t)⁻¹ :=
  zpow_neg A t

/-- Bundled group homomorphism $\rho : \mathrm{Multiplicative}\,\mathbb{Z} \to* \mathrm{GL}_k(V)$
sending $t \in \mathbb{Z}$ to $A^t$. -/
def intTimeHom (A : GeneralLinearGroup k V) :
    Multiplicative ℤ →* GeneralLinearGroup k V where
  toFun t := A ^ Multiplicative.toAdd t
  map_one' := zpow_zero A
  map_mul' t₁ t₂ := zpow_add A (Multiplicative.toAdd t₁) (Multiplicative.toAdd t₂)

@[simp, grind =]
theorem intTimeHom_ofAdd (A : GeneralLinearGroup k V) (t : ℤ) :
    intTimeHom A (Multiplicative.ofAdd t) = A ^ t := rfl

/-- Bundled `Representation k (Multiplicative ℤ) V` induced by an invertible state transition
operator $A \in \mathrm{GL}_k(V)$. -/
def intTimeRepresentation (A : GeneralLinearGroup k V) :
    Representation k (Multiplicative ℤ) V :=
  (Units.coeHom (V →ₗ[k] V)).comp (intTimeHom A)

@[simp, grind =]
theorem intTimeRepresentation_ofAdd_apply (A : GeneralLinearGroup k V) (t : ℤ) (v : V) :
    intTimeRepresentation A (Multiplicative.ofAdd t) v =
      ((A ^ t : GeneralLinearGroup k V) : V →ₗ[k] V) v :=
  rfl

/-- Converse determination of a discrete-time evolution family by its unit time step: any map
$\rho : \mathbb{Z} \to G$ into a group $G$ satisfying $\rho(t_1 + t_2) = \rho(t_1)\rho(t_2)$ for all
$t_1, t_2 \in \mathbb{Z}$ satisfies $\rho(t) = \rho(1)^t$ for all $t \in \mathbb{Z}$. -/
theorem eq_zpow_one_of_map_add {G : Type*} [Group G] (ρ : ℤ → G)
    (hadd : ∀ t₁ t₂ : ℤ, ρ (t₁ + t₂) = ρ t₁ * ρ t₂) (t : ℤ) :
    ρ t = (ρ 1) ^ t := by
  let f : Multiplicative ℤ →* G :=
    { toFun := fun x ↦ ρ (Multiplicative.toAdd x)
      map_one' := by
        have h0 := congrArg (· * (ρ 0)⁻¹) (hadd 0 0).symm
        simpa using h0
      map_mul' := fun x y ↦ hadd (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  change f (Multiplicative.ofAdd t) = (f (Multiplicative.ofAdd 1)) ^ t
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

/-- Equivalence between group homomorphisms $\mathrm{Multiplicative}\,\mathbb{Z} \to*
\mathrm{GL}_k(V)$ and single invertible operators $A \in \mathrm{GL}_k(V)$ given by evaluation at
the unit time step $1 \in \mathbb{Z}$. -/
def intTimeHomEquivGL :
    (Multiplicative ℤ →* GeneralLinearGroup k V) ≃ GeneralLinearGroup k V where
  toFun ρ := ρ (Multiplicative.ofAdd 1)
  invFun := intTimeHom
  left_inv ρ := MonoidHom.ext fun t ↦
    (eq_zpow_one_of_map_add (fun s ↦ ρ (Multiplicative.ofAdd s))
      (fun s₁ s₂ ↦ ρ.map_mul (Multiplicative.ofAdd s₁) (Multiplicative.ofAdd s₂))
      (Multiplicative.toAdd t)).symm
  right_inv A := zpow_one A

@[simp, grind =]
theorem intTimeHomEquivGL_apply (ρ : Multiplicative ℤ →* GeneralLinearGroup k V) :
    intTimeHomEquivGL ρ = ρ (Multiplicative.ofAdd 1) := rfl

@[simp, grind =]
theorem intTimeHomEquivGL_symm_apply (A : GeneralLinearGroup k V) :
    intTimeHomEquivGL.symm A = intTimeHom A := rfl

end DiscreteTimeEvolution

/-! ### Matrix Realizations on $k^n$ and $\mathbb{R}^n$ -/

section MatrixDiscreteTime

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [CommRing k]

/-- The matrix discrete-time state trajectory $x_t = A^t x_0 \in k^n$ ($t \in \mathbb{Z}$) for an
invertible state transition matrix $A \in \mathrm{GL}_n(k)$ and initial condition $x_0 \in k^n$. -/
def matrixIntTrajectory (A : Matrix.GeneralLinearGroup n k) (x₀ : n → k) (t : ℤ) : n → k :=
  ((A ^ t : Matrix.GeneralLinearGroup n k) : Matrix n n k).mulVec x₀

theorem matrixIntTrajectory_def (A : Matrix.GeneralLinearGroup n k) (x₀ : n → k) (t : ℤ) :
    matrixIntTrajectory A x₀ t =
      ((A ^ t : Matrix.GeneralLinearGroup n k) : Matrix n n k).mulVec x₀ := rfl

@[simp, grind =]
theorem matrixIntTrajectory_zero (A : Matrix.GeneralLinearGroup n k) (x₀ : n → k) :
    matrixIntTrajectory A x₀ 0 = x₀ := by
  simp [matrixIntTrajectory]

/-- The matrix trajectory $x_t = A^t x_0$ satisfies $x_{t+1} = A x_t$ for all $t \in \mathbb{Z}$. -/
@[simp, grind =]
theorem matrixIntTrajectory_add_one (A : Matrix.GeneralLinearGroup n k) (x₀ : n → k) (t : ℤ) :
    matrixIntTrajectory A x₀ (t + 1) = (A : Matrix n n k).mulVec (matrixIntTrajectory A x₀ t) := by
  rw [matrixIntTrajectory, add_comm t 1, zpow_add, zpow_one, Units.val_mul,
    ← Matrix.mulVec_mulVec]
  rfl

/-- The matrix time-evolution map $\rho : \mathbb{Z} \to \mathrm{GL}_n(k)$, $t \mapsto A^t$, for
$A \in \mathrm{GL}_n(k)$. -/
def matrixIntTimeAction (A : Matrix.GeneralLinearGroup n k) (t : ℤ) :
    Matrix.GeneralLinearGroup n k :=
  A ^ t

theorem matrixIntTimeAction_def (A : Matrix.GeneralLinearGroup n k) (t : ℤ) :
    matrixIntTimeAction A t = A ^ t := rfl

/-- For any $A \in \mathrm{GL}_n(k)$ (in particular $A \in \mathrm{GL}_n(\mathbb{R})$), the map
$\rho(t) = A^t$ satisfies $\rho(t_1 + t_2) = \rho(t_1)\rho(t_2)$ for all $t_1, t_2 \in \mathbb{Z}$.
-/
@[simp, grind =]
theorem matrixIntTimeAction_add (A : Matrix.GeneralLinearGroup n k) (t₁ t₂ : ℤ) :
    matrixIntTimeAction A (t₁ + t₂) = matrixIntTimeAction A t₁ * matrixIntTimeAction A t₂ :=
  zpow_add A t₁ t₂

/-- For any $A \in \mathrm{GL}_n(k)$, the map $\rho(t) = A^t$ satisfies $\rho(0) = I_n$. -/
@[simp, grind =]
theorem matrixIntTimeAction_zero (A : Matrix.GeneralLinearGroup n k) :
    matrixIntTimeAction A 0 = 1 :=
  zpow_zero A

end MatrixDiscreteTime

/-! ### Non-Invertible Semigroup Evolution over $(\mathbb{N}, +)$ (Remark 2) -/

section NonInvertibleSemigroupEvolution

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Forward-time trajectory $x_t = A^t x_0$ ($t \in \mathbb{N}$) of a general (not necessarily
invertible) linear operator $A \in \mathrm{End}_k(V)$ from initial condition $x_0 \in V$. -/
def natTrajectory (A : Module.End k V) (x₀ : V) (t : ℕ) : V :=
  (A ^ t) x₀

theorem natTrajectory_def (A : Module.End k V) (x₀ : V) (t : ℕ) :
    natTrajectory A x₀ t = (A ^ t) x₀ := rfl

@[simp, grind =]
theorem natTrajectory_zero (A : Module.End k V) (x₀ : V) :
    natTrajectory A x₀ 0 = x₀ := by
  simp [natTrajectory]

/-- The forward-time trajectory $x_t = A^t x_0$ satisfies $x_{t+1} = A x_t$ for all
$t \in \mathbb{N}$. -/
@[simp, grind =]
theorem natTrajectory_add_one (A : Module.End k V) (x₀ : V) (t : ℕ) :
    natTrajectory A x₀ (t + 1) = A (natTrajectory A x₀ t) := by
  rw [natTrajectory, add_comm t 1, pow_add, pow_one, mul_apply_eq_comp]
  rfl

/-- The semigroup time-evolution map $\rho : \mathbb{N} \to \mathrm{End}_k(V)$, $t \mapsto A^t$, for
a not-necessarily-invertible operator $A \in \mathrm{End}_k(V)$. -/
def natTimeAction (A : Module.End k V) (t : ℕ) : Module.End k V :=
  A ^ t

theorem natTimeAction_def (A : Module.End k V) (t : ℕ) :
    natTimeAction A t = A ^ t := rfl

/-- The non-invertible time-evolution map $t \mapsto A^t$ ($t \in \mathbb{N}$) satisfies
$\rho(t_1 + t_2) = \rho(t_1)\rho(t_2)$ for all $t_1, t_2 \in \mathbb{N}$. -/
@[simp, grind =]
theorem natTimeAction_add (A : Module.End k V) (t₁ t₂ : ℕ) :
    natTimeAction A (t₁ + t₂) = natTimeAction A t₁ * natTimeAction A t₂ :=
  pow_add A t₁ t₂

/-- The non-invertible time-evolution map $t \mapsto A^t$ ($t \in \mathbb{N}$) satisfies
$\rho(0) = I$. -/
@[simp, grind =]
theorem natTimeAction_zero (A : Module.End k V) :
    natTimeAction A 0 = 1 :=
  pow_zero A

/-- Bundled monoid representation $\mathrm{Multiplicative}\,\mathbb{N} \to* \mathrm{End}_k(V)$
induced by a general linear operator $A \in \mathrm{End}_k(V)$. -/
def natTimeRepresentation (A : Module.End k V) :
    Representation k (Multiplicative ℕ) V where
  toFun t := A ^ Multiplicative.toAdd t
  map_one' := pow_zero A
  map_mul' t₁ t₂ := pow_add A (Multiplicative.toAdd t₁) (Multiplicative.toAdd t₂)

@[simp, grind =]
theorem natTimeRepresentation_ofAdd (A : Module.End k V) (t : ℕ) :
    natTimeRepresentation A (Multiplicative.ofAdd t) = A ^ t := rfl

end NonInvertibleSemigroupEvolution

/-! ### Section III & Section VII: Group Representations, Linear Systems, and $k[G]$-Modules -/

section GroupActionsAndLinearSystems

/-- A representation of a group $G$ on a set $X$ (Definition 3): a group homomorphism
$\rho : G \to* \mathrm{Aut}(X)$ into the group of bijections `Equiv.Perm X`. -/
abbrev GroupRepresentation (G X : Type*) [Group G] : Type _ :=
  G →* Equiv.Perm X

/-- Equivalence between left group actions `MulAction G X` and group representations
$\rho : G \to* \mathrm{Aut}(X)$ satisfying $g \cdot (h \cdot x) = (g h) \cdot x$ and
$1 \cdot x = x$. -/
def mulActionEquivGroupRepresentation (G X : Type*) [Group G] :
    MulAction G X ≃ GroupRepresentation G X where
  toFun _ := MulAction.toPermHom G X
  invFun ρ := MulAction.compHom X ρ
  left_inv _ := by
    ext g x
    rfl
  right_inv ρ := by
    ext g x
    rfl

variable (k G V : Type*) [Semiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- A *linear dynamical system with time group $G$* on a $k$-module $V$ (Definition 3 and
Definition 16): a group homomorphism $\rho : G \to* \mathrm{GL}_k(V)$ into the group of invertible
$k$-linear operators on $V$. -/
abbrev LinearSystem : Type _ :=
  G →* GeneralLinearGroup k V

variable {k G V}

namespace LinearSystem

/-- For a linear dynamical system $\rho : G \to* \mathrm{GL}_k(V)$, the state $v_t = \rho(t) v$ at
time $t \in G$ evolved from initial state $v \in V$. -/
def evolve (ρ : LinearSystem k G V) (v : V) (t : G) : V :=
  (ρ t : V →ₗ[k] V) v

theorem evolve_def (ρ : LinearSystem k G V) (v : V) (t : G) :
    ρ.evolve v t = (ρ t : V →ₗ[k] V) v := rfl

@[simp, grind =]
theorem evolve_one (ρ : LinearSystem k G V) (v : V) :
    ρ.evolve v 1 = v := by
  simp [evolve]

@[simp, grind =]
theorem evolve_mul (ρ : LinearSystem k G V) (v : V) (t₁ t₂ : G) :
    ρ.evolve v (t₁ * t₂) = ρ.evolve (ρ.evolve v t₂) t₁ := by
  simp [evolve]

/-- The trajectory $\{v_t : t \in G\} = \{\rho(t) v : t \in G\}$ of an initial state $v \in V$ under
a linear dynamical system $\rho : G \to* \mathrm{GL}_k(V)$. -/
def trajectory (ρ : LinearSystem k G V) (v : V) : Set V :=
  Set.range (ρ.evolve v)

theorem trajectory_def (ρ : LinearSystem k G V) (v : V) :
    ρ.trajectory v = Set.range (ρ.evolve v) := rfl

@[simp, grind =]
theorem mem_trajectory_iff (ρ : LinearSystem k G V) (v w : V) :
    w ∈ ρ.trajectory v ↔ ∃ t : G, (ρ t : V →ₗ[k] V) v = w :=
  Iff.rfl

/-- Convert a linear dynamical system $\rho : G \to* \mathrm{GL}_k(V)$ into a Mathlib
`Representation k G V` ($G \to* \mathrm{End}_k(V)$). -/
def toRepresentation (ρ : LinearSystem k G V) : Representation k G V :=
  (Units.coeHom (V →ₗ[k] V)).comp ρ

@[simp, grind =]
theorem toRepresentation_apply (ρ : LinearSystem k G V) (t : G) (v : V) :
    ρ.toRepresentation t v = (ρ t : V →ₗ[k] V) v := rfl

/-- Construct a linear dynamical system $\rho : G \to* \mathrm{GL}_k(V)$ from any
`Representation k G V` of a group $G$, using $\rho(t^{-1})$ as the inverse of $\rho(t)$. -/
def ofRepresentation (ρ : Representation k G V) : LinearSystem k G V where
  toFun g :=
    ⟨ρ g, ρ g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp, grind =]
theorem ofRepresentation_apply (ρ : Representation k G V) (t : G) (v : V) :
    ((ofRepresentation ρ t) : V →ₗ[k] V) v = ρ t v := rfl

/-- The trajectory of an initial state $v \in V$ under a linear dynamical system
$\rho : G \to* \mathrm{GL}_k(V)$ coincides with the orbit of $v$ under the group action of $G$
induced by $\rho$. -/
theorem trajectory_eq_orbit (ρ : LinearSystem k G V) (v : V) :
    ρ.trajectory v =
      @MulAction.orbit G V (DistribMulAction.compHom V ρ.toRepresentation).toSMul v :=
  rfl

end LinearSystem

/-- Canonical bijection between linear dynamical systems $\rho : G \to* \mathrm{GL}_k(V)$ and
`Representation k G V` ($G \to* \mathrm{End}_k(V)$) when $G$ is a group. -/
def linearSystemEquivRepresentation :
    LinearSystem k G V ≃ Representation k G V where
  toFun := LinearSystem.toRepresentation
  invFun := LinearSystem.ofRepresentation
  left_inv _ := by
    ext t v
    rfl
  right_inv _ := by
    ext t v
    rfl

@[simp, grind =]
theorem linearSystemEquivRepresentation_apply (ρ : LinearSystem k G V) (t : G) (v : V) :
    linearSystemEquivRepresentation ρ t v = (ρ t : V →ₗ[k] V) v := rfl

@[simp, grind =]
theorem linearSystemEquivRepresentation_symm_apply (ρ : Representation k G V) (t : G) (v : V) :
    ((linearSystemEquivRepresentation.symm ρ t) : V →ₗ[k] V) v = ρ t v := rfl

end GroupActionsAndLinearSystems

/-! ### Proposition 4: Equivalence of Linear Representations and Left $k[G]$-Modules -/

section GroupAlgebraModuleEquivalence

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- Canonical equivalence between linear dynamical systems $\rho : G \to* \mathrm{GL}_k(V)$ and
$k$-algebra homomorphisms $k[G] \to_{\mathrm{Alg}} \mathrm{End}_k(V)$ from the group algebra $k[G]$
into the endomorphism algebra of $V$. -/
noncomputable def linearSystemEquivGroupAlgebraHom :
    LinearSystem k G V ≃ (MonoidAlgebra k G →ₐ[k] Module.End k V) :=
  linearSystemEquivRepresentation.trans (MonoidAlgebra.lift k (Module.End k V) G)

@[simp, grind =]
theorem linearSystemEquivGroupAlgebraHom_single (ρ : LinearSystem k G V) (g : G) (a : k) (v : V) :
    linearSystemEquivGroupAlgebraHom ρ (MonoidAlgebra.single g a) v =
      a • (ρ g : V →ₗ[k] V) v := by
  change (ρ.toRepresentation.asAlgebraHom (MonoidAlgebra.single g a)) v =
    a • (ρ g : V →ₗ[k] V) v
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
  rfl

/-- Explicit finite-sum action formula (Equation (8) in Proposition 4, `main.tex:267–272`): for a
linear representation $\rho : \mathrm{Representation}\,k\,G\,V$, a finite subset $s \subseteq G$,
coefficients $a : G \to k$, and a vector $v \in V$,
$\bigl(\sum_{g \in s} a_g g\bigr) \cdot v = \sum_{g \in s} a_g \rho(g) v$. -/
theorem asAlgebraHom_sum_single_apply (ρ : Representation k G V) {ι : Type*} (s : Finset ι)
    (g : ι → G) (a : ι → k) (v : V) :
    ρ.asAlgebraHom (∑ i ∈ s, MonoidAlgebra.single (g i) (a i)) v =
      ∑ i ∈ s, a i • ρ (g i) v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, map_add, LinearMap.add_apply,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, ih]

/-- In the $k[G]$-module `ρ.asModule` associated to a representation $\rho$, multiplying two group
algebra elements $\alpha, \beta \in k[G]$ satisfies $(\alpha \beta) \cdot v = \alpha \cdot (\beta
\cdot v)$. -/
theorem asModule_mul_smul (ρ : Representation k G V) (α β : MonoidAlgebra k G) (v : ρ.asModule) :
    (α * β) • v = α • (β • v) :=
  mul_smul α β v

/-- In the $k[G]$-module `ρ.asModule` associated to a representation $\rho$, the identity element
$1 = e \in k[G]$ acts trivially: $1 \cdot v = v$. -/
theorem asModule_one_smul (ρ : Representation k G V) (v : ρ.asModule) :
    (1 : MonoidAlgebra k G) • v = v :=
  one_smul (MonoidAlgebra k G) v

/-- Conversely, for any left $k[G]$-module $V$ compatible with its $k$-module structure, each group
element $g \in G$ acts via `Representation.ofModule' V` as an invertible $k$-linear operator with
inverse given by the action of $g^{-1}$. -/
theorem ofModule'_apply_inv [Module (MonoidAlgebra k G) V]
    [IsScalarTower k (MonoidAlgebra k G) V] (g : G) (v : V) :
    Representation.ofModule' (k := k) (G := G) V g⁻¹
      (Representation.ofModule' (k := k) (G := G) V g v) = v :=
  Representation.inv_self_apply (Representation.ofModule' (k := k) (G := G) V) g v

/-- Equivalence between `Representation k G V` and left $k[G]$-module structures on $V$ extending
the given $k$-module structure (`IsScalarTower k (MonoidAlgebra k G) V`). -/
noncomputable def representationEquivGroupAlgebraModule :
    Representation k G V ≃
      {m : Module (MonoidAlgebra k G) V // @IsScalarTower k (MonoidAlgebra k G) V _ m.toSMul _}
    where
  toFun ρ :=
    ⟨Module.compHom V (ρ.asAlgebraHom : MonoidAlgebra k G →+* Module.End k V),
      by
        let _ : Module (MonoidAlgebra k G) V :=
          Module.compHom V (ρ.asAlgebraHom : MonoidAlgebra k G →+* Module.End k V)
        refine ⟨fun a r v ↦ ?_⟩
        change ρ.asAlgebraHom (a • r) v = a • ρ.asAlgebraHom r v
        rw [map_smul, LinearMap.smul_apply]⟩
  invFun m :=
    let _ : Module (MonoidAlgebra k G) V := m.1
    let _ : IsScalarTower k (MonoidAlgebra k G) V := m.2
    Representation.ofModule' (k := k) (G := G) V
  left_inv ρ := by
    ext g v
    change (ρ.asAlgebraHom (MonoidAlgebra.single g (1 : k))) v = ρ g v
    rw [Representation.asAlgebraHom_single_one]
  right_inv := by
    rintro ⟨m, hm⟩
    let _ : Module (MonoidAlgebra k G) V := m
    let _ : IsScalarTower k (MonoidAlgebra k G) V := hm
    apply Subtype.ext
    apply Module.ext'
    intro r v
    change (Representation.ofModule' (k := k) (G := G) V).asAlgebraHom r v = r • v
    exact TauCeti.Representation.asAlgebraHom_ofModule'_apply V r v

/-- Proposition 4: giving a linear representation
$\rho : G \to* \mathrm{GL}_k(V)$ is equivalent to endowing $V$ with a left $k[G]$-module structure
compatible with its $k$-module structure. -/
noncomputable def linearSystemEquivGroupAlgebraModule :
    LinearSystem k G V ≃
      {m : Module (MonoidAlgebra k G) V // @IsScalarTower k (MonoidAlgebra k G) V _ m.toSMul _} :=
  linearSystemEquivRepresentation.trans representationEquivGroupAlgebraModule

theorem linearSystemEquivGroupAlgebraModule_smul_single (ρ : LinearSystem k G V) (g : G) (a : k)
    (v : V) :
    @SMul.smul (MonoidAlgebra k G) V (linearSystemEquivGroupAlgebraModule ρ).1.toSMul
      (MonoidAlgebra.single g a) v = a • (ρ g : V →ₗ[k] V) v := by
  change (ρ.toRepresentation.asAlgebraHom (MonoidAlgebra.single g a)) v =
    a • (ρ g : V →ₗ[k] V) v
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
  rfl

@[simp, grind =]
theorem linearSystemEquivGroupAlgebraModule_symm_apply [m : Module (MonoidAlgebra k G) V]
    [hm : IsScalarTower k (MonoidAlgebra k G) V] (g : G) (v : V) :
    ((linearSystemEquivGroupAlgebraModule.symm ⟨m, hm⟩ g) : V →ₗ[k] V) v =
      (MonoidAlgebra.single g (1 : k) : MonoidAlgebra k G) • v :=
  rfl

end GroupAlgebraModuleEquivalence

/-! ### Section III & Section VII: Group Algebra of `ℤ` and Laurent-Polynomial Modules -/

section LaurentPolynomialTimeAlgebra

variable (k : Type*) [CommSemiring k]

/-- Canonical $k$-algebra isomorphism $k[\mathbb{Z}] \simeq_k k[T, T^{-1}]$ between the group
algebra `MonoidAlgebra k (Multiplicative ℤ)` of the discrete time group $\mathbb{Z}$ and the
Laurent polynomial ring `LaurentPolynomial k`. -/
noncomputable def intGroupAlgebraEquivLaurent :
    MonoidAlgebra k (Multiplicative ℤ) ≃ₐ[k] k[T;T⁻¹] :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ).symm

variable {k}

@[simp, grind =]
theorem intGroupAlgebraEquivLaurent_single (t : ℤ) (a : k) :
    intGroupAlgebraEquivLaurent k (MonoidAlgebra.single (Multiplicative.ofAdd t) a) =
      LaurentPolynomial.C a * LaurentPolynomial.T t := by
  rw [intGroupAlgebraEquivLaurent, ← AddMonoidAlgebra.toMultiplicativeAlgEquiv_single (R := k) t a,
    AlgEquiv.symm_apply_apply, LaurentPolynomial.single_eq_C_mul_T]

/-- Under $k[\mathbb{Z}] \simeq_k k[T, T^{-1}]$, the unit positive time shift $1 \in \mathbb{Z}$
corresponds to the indeterminate $T$. -/
theorem intGroupAlgebraEquivLaurent_of_one :
    intGroupAlgebraEquivLaurent k (MonoidAlgebra.of k (Multiplicative ℤ) (Multiplicative.ofAdd 1)) =
      LaurentPolynomial.T 1 := by
  change intGroupAlgebraEquivLaurent k (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) =
    LaurentPolynomial.T 1
  rw [intGroupAlgebraEquivLaurent_single, map_one, one_mul]

/-- Under $k[\mathbb{Z}] \simeq_k k[T, T^{-1}]$, the unit backward time shift $-1 \in \mathbb{Z}$
corresponds to $T^{-1}$. -/
theorem intGroupAlgebraEquivLaurent_of_neg_one :
    intGroupAlgebraEquivLaurent k
        (MonoidAlgebra.of k (Multiplicative ℤ) (Multiplicative.ofAdd (-1))) =
      LaurentPolynomial.T (-1) := by
  change intGroupAlgebraEquivLaurent k (MonoidAlgebra.single (Multiplicative.ofAdd (-1)) 1) =
    LaurentPolynomial.T (-1)
  rw [intGroupAlgebraEquivLaurent_single, map_one, one_mul]

variable {V : Type*} [AddCommMonoid V] [Module k V]

/-- The $k$-algebra homomorphism $k[T, T^{-1}] \to_{\mathrm{Alg}} \mathrm{End}_k(V)$ induced by an
invertible state transition operator $A \in \mathrm{GL}_k(V)$, sending $T^t \mapsto A^t$ for all
$t \in \mathbb{Z}$. -/
noncomputable def intTimeLaurentAlgebraHom (A : GeneralLinearGroup k V) :
    k[T;T⁻¹] →ₐ[k] Module.End k V :=
  (intTimeRepresentation A).asAlgebraHom.comp (intGroupAlgebraEquivLaurent k).symm.toAlgHom

@[simp, grind =]
theorem intTimeLaurentAlgebraHom_T (A : GeneralLinearGroup k V) (t : ℤ) (v : V) :
    intTimeLaurentAlgebraHom A (LaurentPolynomial.T t) v =
      ((A ^ t : GeneralLinearGroup k V) : V →ₗ[k] V) v := by
  change ((intTimeRepresentation A).asAlgebraHom
    ((intGroupAlgebraEquivLaurent k).symm (LaurentPolynomial.T t))) v =
      ((A ^ t : GeneralLinearGroup k V) : V →ₗ[k] V) v
  have hT : (intGroupAlgebraEquivLaurent k).symm (LaurentPolynomial.T t) =
      MonoidAlgebra.single (Multiplicative.ofAdd t) 1 := by
    apply (intGroupAlgebraEquivLaurent k).injective
    rw [AlgEquiv.apply_symm_apply, intGroupAlgebraEquivLaurent_single, map_one, one_mul]
  rw [hT, Representation.asAlgebraHom_single_one]
  rfl

/-- Under the Laurent-polynomial action induced by $A \in \mathrm{GL}_k(V)$, the indeterminate $T$
acts as the unit time-shift operator $A$: $T \cdot v = A v$. -/
theorem intTimeLaurentAlgebraHom_T_one (A : GeneralLinearGroup k V) (v : V) :
    intTimeLaurentAlgebraHom A (LaurentPolynomial.T 1) v = (A : V →ₗ[k] V) v := by
  rw [intTimeLaurentAlgebraHom_T, zpow_one]

/-- Equivalence between $k$-algebra actions $k[T, T^{-1}] \to_{\mathrm{Alg}} \mathrm{End}_k(V)$ and
invertible linear operators $A \in \mathrm{GL}_k(V)$. -/
noncomputable def intTimeLaurentEquivGL :
    (k[T;T⁻¹] →ₐ[k] Module.End k V) ≃ GeneralLinearGroup k V :=
  (AlgEquiv.arrowCongr (intGroupAlgebraEquivLaurent k).symm AlgEquiv.refl).trans
    (linearSystemEquivGroupAlgebraHom.symm.trans intTimeHomEquivGL)

theorem intTimeLaurentEquivGL_symm_apply (A : GeneralLinearGroup k V) :
    intTimeLaurentEquivGL.symm A = intTimeLaurentAlgebraHom A := by
  ext p v
  rfl

@[simp, grind =]
theorem intTimeLaurentEquivGL_apply_coe (Φ : k[T;T⁻¹] →ₐ[k] Module.End k V) (v : V) :
    ((intTimeLaurentEquivGL Φ) : V →ₗ[k] V) v = Φ (LaurentPolynomial.T 1) v := by
  change (Φ ((intGroupAlgebraEquivLaurent k) (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1))) v =
    Φ (LaurentPolynomial.T 1) v
  rw [intGroupAlgebraEquivLaurent_single, map_one, one_mul]

end LaurentPolynomialTimeAlgebra

end Papers.arxiv_2604_08940
