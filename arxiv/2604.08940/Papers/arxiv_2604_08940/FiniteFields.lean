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

public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.InvariantFactors
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2604_08940.TimeRepresentation

/-!
# Linear Systems Over Finite Fields, Cyclic Time Groups, and Polynomial Quotient Modules

This module formalizes Section V and Section VI of `arXiv:2604.08940v1` (*Linear Systems as
Representations of
Time Groups* by Subhrajit Sinha):

1. **Emergence of finite cyclic time representations** (Subsection V-B, Lemma 9, Lemma 10,
   Proposition 11, and Remark 12):
   - **Lemma 9**: For any invertible linear system $x_{t+1} = A x_t$ over a finite field
     $\mathbb{F}_p$ (or any finite state space), finiteness of $\mathrm{GL}_n(\mathbb{F}_p)$
     implies the existence of a positive integer period $T > 0$ such that $A^T = I$, whence
     $A^{t+T} = A^t$ and $x_{t+T} = x_t$ for all $t \in \mathbb{Z}$.
   - **Lemma 10**: Whenever $A^T = I$, the $\mathbb{Z}$-action $\tilde{\rho} : \mathbb{Z} \to
     \mathrm{GL}(V)$, $t \mapsto A^t$, factors uniquely through the natural projection
     $\pi : \mathbb{Z} \to \mathbb{Z}/T\mathbb{Z}$ via a well-defined group homomorphism
     $\rho : \mathbb{Z}/T\mathbb{Z} \to \mathrm{GL}(V)$ satisfying $\tilde{\rho} = \rho \circ \pi$.
   - **Proposition 11**: For every initial condition $x_0$, the trajectory
     $\{x_t : t \in \mathbb{Z}\}$ coincides with the $(\mathbb{Z}/T\mathbb{Z})$-orbit
     $\{\rho(t) x_0 : t \in \mathbb{Z}/T\mathbb{Z}\}$, and the state space decomposes as a disjoint
     union of trajectories.
   - **Remark 12**: Arithmetic Chinese Remainder decomposition of $\mathbb{Z}/T\mathbb{Z}$.
2. **Polynomial action and equivalence with $k[x]/(x^T - 1)$-modules** (Subsections VI-A and VI-B,
   Proposition 13 and Theorem 14):
   - **Proposition 13**: The polynomial evaluation map
     $\Phi : k[x] \to \mathrm{End}_k(V)$, $p(x) \mapsto p(A)$, is a homomorphism of $k$-algebras,
     endowing $V$ with a $k[x]$-module structure via $x \cdot v = A v$.
   - **Theorem 14**: The group algebra of the cyclic time group $\mathbb{Z}/T\mathbb{Z}$ is
     canonically isomorphic to the quotient ring $k[\mathbb{Z}/T\mathbb{Z}] \simeq_k
     k[x]/(x^T - 1)$, and linear systems $x_{t+1} = A x_t$ satisfying $A^T = I$ correspond
     bijectively to $k[x]/(x^T - 1)$-module structures on $V$ via $x \cdot v = A v$.
3. **Invariant-factor decomposition of the state space** (Subsection VI-C, Proposition 15):
   - **Proposition 15**: Viewed as a $k[x]$-module via $x \cdot v = A v$, a finite-dimensional
     state space $V$ decomposes as a direct sum of cyclic quotient modules
     $V \simeq_{k[x]} \bigoplus_{i=1}^r k[x]/(f_i(x))$ where each $f_i$ is monic of positive degree
     and $f_1 \mid f_2 \mid \cdots \mid f_r$; if $A^T = I$, then every invariant factor $f_i(x)$
     divides $x^T - 1$.

## Main declarations

- `Papers.arxiv_2604_08940.exists_pos_period_pow_eq_one`,
  `Papers.arxiv_2604_08940.matrix_exists_pos_period_pow_eq_one`,
  `Papers.arxiv_2604_08940.zpow_add_nat_period`,
  `Papers.arxiv_2604_08940.intTrajectory_add_nat_period`,
  `Papers.arxiv_2604_08940.matrixIntTrajectory_add_nat_period`: Lemma 9 on periodicity of finite
  linear systems.
- `Papers.arxiv_2604_08940.cyclicTimeAction`,
  `Papers.arxiv_2604_08940.cyclicTimeAction_intCast`,
  `Papers.arxiv_2604_08940.cyclicTimeAction_add`,
  `Papers.arxiv_2604_08940.cyclicTimeAction_zero`,
  `Papers.arxiv_2604_08940.cyclicTimeHom`,
  `Papers.arxiv_2604_08940.cyclicTimeHom_comp_intCast`,
  `Papers.arxiv_2604_08940.cyclicTimeRepresentation`: Lemma 10 on factoring the time
  representation through $\mathbb{Z}/T\mathbb{Z}$.
- `Papers.arxiv_2604_08940.trajectory_eq_cyclicOrbit`,
  `Papers.arxiv_2604_08940.iUnion_trajectory_eq_univ`,
  `Papers.arxiv_2604_08940.trajectory_eq_or_disjoint`,
  `Papers.arxiv_2604_08940.cyclicTimeGroup_chineseRemainder`,
  `Papers.arxiv_2604_08940.cyclicTimeGroup_primePower_chineseRemainder`,
  `Papers.arxiv_2604_08940.eigenvalue_pow_eq_one_of_pow_eq_one`,
  `Papers.arxiv_2604_08940.companionF2_period_three_and_no_eigenvalue`:
  Proposition 11, Remark 12, and Subsection V-A root-of-unity & $\mathbb{F}_2^2$ witness.
- `Papers.arxiv_2604_08940.polyActionAlgHom`,
  `Papers.arxiv_2604_08940.polyActionAlgHom_add`,
  `Papers.arxiv_2604_08940.polyActionAlgHom_smul`,
  `Papers.arxiv_2604_08940.polyActionAlgHom_mul`: Proposition 13 on the polynomial algebra action.
- `Papers.arxiv_2604_08940.cyclicGroupAlgebraEquivQuotient`,
  `Papers.arxiv_2604_08940.cyclicGroupAlgebraEquivQuotient_of_one`,
  `Papers.arxiv_2604_08940.quotientPolyActionAlgHom`,
  `Papers.arxiv_2604_08940.quotientModuleOfPeriodicEnd`,
  `Papers.arxiv_2604_08940.evolutionOperatorOfQuotientModule`,
  `Papers.arxiv_2604_08940.evolutionOperatorOfQuotientModule_pow_eq_one`,
  `Papers.arxiv_2604_08940.periodicEndEquivQuotientModule`,
  `Papers.arxiv_2604_08940.periodicGLEquivQuotientModule`,
  `Papers.arxiv_2604_08940.cyclicTimeHom_groupAlgebra_compat`: Theorem 14 on equivalence between
  $T$-periodic linear systems and $k[x]/(x^T - 1)$-modules.
- `Papers.arxiv_2604_08940.invariantSubmoduleOrderIsoPolynomialSubmodule`,
  `Papers.arxiv_2604_08940.stateSpaceEquivDirectSumInvariantFactors`,
  `Papers.arxiv_2604_08940.invariantFactors_monic_and_chain`,
  `Papers.arxiv_2604_08940.invariantFactors_dvd_X_pow_sub_one_of_pow_eq_one`: Proposition 15 on
  the invariant-factor decomposition and divisibility $f_i(x) \mid x^T - 1$.

## Source correspondence

- `main.tex` (`arXiv:2604.08940v1`):
  - Section V:
    - Subsection V-A (lines 560–570): `eigenvalue_pow_eq_one_of_pow_eq_one`,
      `companionF2_period_three_and_no_eigenvalue`.
    - Subsection V-B, Lemma 9 (lines 590–606): `exists_pos_period_pow_eq_one`,
      `matrix_exists_pos_period_pow_eq_one`, `zpow_add_nat_period`,
      `intTrajectory_add_nat_period`, `matrixIntTrajectory_add_nat_period`.
    - Subsection V-B, Lemma 10 (lines 617–649): `cyclicTimeAction`,
      `cyclicTimeAction_intCast`, `cyclicTimeAction_add`, `cyclicTimeAction_zero`,
      `cyclicTimeHom`, `cyclicTimeHom_comp_intCast`, `cyclicTimeAction_unique`,
      `cyclicTimeRepresentation`.
    - Subsection V-B, Proposition 11 (lines 660–677): `trajectory_eq_cyclicOrbit`,
      `iUnion_trajectory_eq_univ`, `trajectory_eq_or_disjoint`.
    - Subsection V-B, Remark 12 (lines 683–693): `cyclicTimeGroup_chineseRemainder`,
      `cyclicTimeGroup_primePower_chineseRemainder`.
  - Section VI:
    - Subsection VI-A, Proposition 13 (lines 721–739): `polyActionAlgHom`,
      `polyActionAlgHom_add`, `polyActionAlgHom_smul`, `polyActionAlgHom_mul`,
      `polyActionAlgHom_X`.
    - Subsection VI-B, Theorem 14 (lines 764–815): `cyclicGroupAlgebraEquivQuotient`,
      `cyclicGroupAlgebraEquivQuotient_of_one`, `quotientPolyActionAlgHom`,
      `quotientModuleOfPeriodicEnd`, `evolutionOperatorOfQuotientModule`,
      `evolutionOperatorOfQuotientModule_pow_eq_one`, `periodicEndEquivQuotientModule`,
      `periodicGLEquivQuotientModule`, `cyclicTimeHom_groupAlgebra_compat`.
    - Subsection VI-C, Proposition 15 (lines 834–853):
      `invariantSubmoduleOrderIsoPolynomialSubmodule`,
      `stateSpaceEquivDirectSumInvariantFactors`, `invariantFactors_monic_and_chain`,
      `invariantFactors_dvd_X_pow_sub_one_of_pow_eq_one`.

## Formalization Notes

None in Sections V–VI; see `README.md#formalization-notes` for Section IV.
-/

@[expose] public section

namespace Papers.arxiv_2604_08940

open LinearMap Module MonoidAlgebra Polynomial
open scoped DirectSum Polynomial

/-! ### Subsection V-B: Finite Cyclic Time Structure, Factoring, and Orbits (Lemmas 9–10) -/

section FiniteCyclicTime

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Lemma 9 (part 1 — existence of positive period): for any invertible linear operator
$A \in \mathrm{GL}_k(V)$ on a finite state space $V$, there exists a positive integer $T > 0$ such
that $A^T = I$. -/
theorem exists_pos_period_pow_eq_one [Finite V] (A : GeneralLinearGroup k V) :
    ∃ T : ℕ, 0 < T ∧ A ^ T = 1 :=
  have _ : Finite (GeneralLinearGroup k V) :=
    Finite.of_injective (fun g : GeneralLinearGroup k V ↦ ((g : V →ₗ[k] V) : V → V)) fun _ _ h ↦
      Units.ext (LinearMap.ext (congrFun h))
  ⟨orderOf A, (isOfFinOrder_of_finite A).orderOf_pos, pow_orderOf_eq_one A⟩

/-- Lemma 9 (matrix specialization on $\mathrm{GL}_n(R)$ over a finite commutative ring/field $R$,
such as $R = \mathbb{F}_p$): for any $A \in \mathrm{GL}_n(R)$, there exists a positive integer
$T > 0$ such that $A^T = I_n$. -/
theorem matrix_exists_pos_period_pow_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Finite R] (A : Matrix.GeneralLinearGroup n R) :
    ∃ T : ℕ, 0 < T ∧ A ^ T = 1 :=
  ⟨orderOf A, (isOfFinOrder_of_finite A).orderOf_pos, pow_orderOf_eq_one A⟩

/-- Lemma 9 (part 2 — operator periodicity): if $A^T = 1$ in a group $G$, then $A^{t + T} = A^t$ for
all $t \in \mathbb{Z}$. -/
@[simp, grind =]
theorem zpow_add_nat_period {G : Type*} [Group G] {A : G} {T : ℕ} (hT : A ^ T = 1) (t : ℤ) :
    A ^ (t + (T : ℤ)) = A ^ t := by
  rw [zpow_add, zpow_natCast, hT, mul_one]

/-- Lemma 9 (part 3 — trajectory periodicity): if $A \in \mathrm{GL}_k(V)$ satisfies $A^T = 1$, then
every state trajectory $x_t = A^t x_0$ is periodic of period $T$: $x_{t+T} = x_t$ for all
$t \in \mathbb{Z}$. -/
@[simp, grind =]
theorem intTrajectory_add_nat_period (A : GeneralLinearGroup k V) {T : ℕ} (hT : A ^ T = 1)
    (x₀ : V) (t : ℤ) :
    intTrajectory A x₀ (t + (T : ℤ)) = intTrajectory A x₀ t := by
  rw [intTrajectory_def, zpow_add_nat_period hT, ← intTrajectory_def]

/-- Matrix trajectory periodicity (Equation (29) in Lemma 9, `main.tex:597–599`): if
$A \in \mathrm{GL}_n(R)$ satisfies $A^T = I_n$, then $x_{t+T} = x_t$ for all $t \in \mathbb{Z}$. -/
@[simp, grind =]
theorem matrixIntTrajectory_add_nat_period {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix.GeneralLinearGroup n R) {T : ℕ} (hT : A ^ T = 1) (x₀ : n → R) (t : ℤ) :
    matrixIntTrajectory A x₀ (t + (T : ℤ)) = matrixIntTrajectory A x₀ t := by
  rw [matrixIntTrajectory_def, zpow_add_nat_period hT, ← matrixIntTrajectory_def]

/-- The induced action $\rho : \mathbb{Z}/T\mathbb{Z} \to G$ of the cyclic time group `ZMod T` for
an element $A \in G$ satisfying $A^T = 1$. -/
def cyclicTimeAction {G : Type*} [Group G] (A : G) (T : ℕ) : ZMod T → G :=
  match T with
  | 0 => fun t ↦ A ^ (show ℤ from t)
  | _ + 1 => fun t ↦ A ^ t.val

/-- Commutative diagram of Lemma 10 (Equation (33), `main.tex:628–633`): when $A^T = 1$, the map
$\tilde{\rho}(t) = A^t$ factors through the natural projection
$\pi = (\mathrm{Int.cast} : \mathbb{Z} \to \mathbb{Z}/T\mathbb{Z})$ via
$\rho(\pi(t)) = \tilde{\rho}(t)$. -/
@[simp, grind =]
theorem cyclicTimeAction_intCast {G : Type*} [Group G] {A : G} {T : ℕ} (hT : A ^ T = 1)
    (t : ℤ) :
    cyclicTimeAction A T (t : ZMod T) = A ^ t := by
  cases T with
  | zero =>
    change A ^ (Int.cast t : ℤ) = A ^ t
    rw [Int.cast_id]
  | succ n =>
    change A ^ (t : ZMod (n + 1)).val = A ^ t
    have hcoe : (((t : ZMod (n + 1)).val : ℕ) : ℤ) = t % ((n + 1 : ℕ) : ℤ) := by
      rw [← ZMod.coe_intCast t]
      rfl
    rw [← zpow_natCast, hcoe]
    have hdiv : ((n + 1 : ℕ) : ℤ) * (t / ((n + 1 : ℕ) : ℤ)) + t % ((n + 1 : ℕ) : ℤ) = t :=
      Int.mul_ediv_add_emod t ((n + 1 : ℕ) : ℤ)
    conv_rhs => rw [← hdiv]
    rw [zpow_add, zpow_mul, zpow_natCast, hT, one_zpow, one_mul]

/-- Lemma 10 (homomorphism property): when $A^T = 1$, the map $\rho : \mathbb{Z}/T\mathbb{Z} \to G$
satisfies $\rho(t_1 + t_2) = \rho(t_1)\rho(t_2)$ for all $t_1, t_2 \in \mathbb{Z}/T\mathbb{Z}$. -/
@[simp, grind =]
theorem cyclicTimeAction_add {G : Type*} [Group G] {A : G} {T : ℕ} (hT : A ^ T = 1)
    (t₁ t₂ : ZMod T) :
    cyclicTimeAction A T (t₁ + t₂) = cyclicTimeAction A T t₁ * cyclicTimeAction A T t₂ := by
  obtain ⟨m₁, rfl⟩ := ZMod.intCast_surjective t₁
  obtain ⟨m₂, rfl⟩ := ZMod.intCast_surjective t₂
  rw [← Int.cast_add, cyclicTimeAction_intCast hT, cyclicTimeAction_intCast hT,
    cyclicTimeAction_intCast hT, zpow_add]

@[simp, grind =]
theorem cyclicTimeAction_zero {G : Type*} [Group G] {A : G} {T : ℕ} (hT : A ^ T = 1) :
    cyclicTimeAction A T 0 = 1 := by
  simpa using cyclicTimeAction_intCast hT 0

/-- Uniqueness in Lemma 10: `cyclicTimeAction A T` is the unique map
$\rho : \mathbb{Z}/T\mathbb{Z} \to G$ such that $\rho(\pi(t)) = A^t$ for all $t \in \mathbb{Z}$. -/
theorem cyclicTimeAction_unique {G : Type*} [Group G] {A : G} {T : ℕ} (hT : A ^ T = 1)
    (ρ : ZMod T → G) (hρ : ∀ t : ℤ, ρ (t : ZMod T) = A ^ t) :
    ρ = cyclicTimeAction A T := by
  ext x
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
  rw [hρ t, cyclicTimeAction_intCast hT]

/-- Lemma 10 (bundled linear dynamical system with time group $\mathbb{Z}/T\mathbb{Z}$): when
$A \in \mathrm{GL}_k(V)$ satisfies $A^T = 1$, the time action descends to a group homomorphism
$\rho : \mathrm{Multiplicative}\,(\mathbb{Z}/T\mathbb{Z}) \to* \mathrm{GL}_k(V)$. -/
def cyclicTimeHom (A : GeneralLinearGroup k V) {T : ℕ} (hT : A ^ T = 1) :
    LinearSystem k (Multiplicative (ZMod T)) V where
  toFun t := cyclicTimeAction A T (Multiplicative.toAdd t)
  map_one' := cyclicTimeAction_zero hT
  map_mul' t₁ t₂ := cyclicTimeAction_add hT (Multiplicative.toAdd t₁) (Multiplicative.toAdd t₂)

@[simp, grind =]
theorem cyclicTimeHom_ofAdd (A : GeneralLinearGroup k V) {T : ℕ} (hT : A ^ T = 1) (t : ZMod T) :
    cyclicTimeHom A hT (Multiplicative.ofAdd t) = cyclicTimeAction A T t := rfl

/-- Commutativity of the factorization diagram (Equation (33) in Lemma 10, `main.tex:628–633`) at
the level of bundled group homomorphisms: $\rho \circ \pi = \tilde{\rho}$. -/
theorem cyclicTimeHom_comp_intCast (A : GeneralLinearGroup k V) {T : ℕ} (hT : A ^ T = 1) :
    (cyclicTimeHom A hT).comp (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod T))) =
      intTimeHom A :=
  MonoidHom.ext fun t ↦ cyclicTimeAction_intCast hT (Multiplicative.toAdd t)

/-- Bundled `Representation k (Multiplicative (ZMod T)) V` induced by a $T$-periodic operator
$A \in \mathrm{GL}_k(V)$ satisfying $A^T = 1$. -/
def cyclicTimeRepresentation (A : GeneralLinearGroup k V) {T : ℕ} (hT : A ^ T = 1) :
    Representation k (Multiplicative (ZMod T)) V :=
  (cyclicTimeHom A hT).toRepresentation

@[simp, grind =]
theorem cyclicTimeRepresentation_ofAdd_apply (A : GeneralLinearGroup k V) {T : ℕ} (hT : A ^ T = 1)
    (t : ZMod T) (v : V) :
    cyclicTimeRepresentation A hT (Multiplicative.ofAdd t) v =
      ((cyclicTimeAction A T t : GeneralLinearGroup k V) : V →ₗ[k] V) v := rfl

/-- Proposition 11 (part 1 — trajectory coincides with cyclic group orbit): when $A^T = 1$, for any
initial condition $x_0 \in V$, the trajectory $\{x_t : t \in \mathbb{Z}\}$ coincides with the
$(\mathbb{Z}/T\mathbb{Z})$-orbit $\{\rho(t) x_0 : t \in \mathbb{Z}/T\mathbb{Z}\}$. -/
theorem trajectory_eq_cyclicOrbit (A : GeneralLinearGroup k V) {T : ℕ} (hT : A ^ T = 1)
    (x₀ : V) :
    Set.range (intTrajectory A x₀) = (cyclicTimeHom A hT).trajectory x₀ := by
  ext y
  simp only [Set.mem_range, intTrajectory_def, LinearSystem.mem_trajectory_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Multiplicative.ofAdd (t : ZMod T), ?_⟩
    rw [cyclicTimeHom_ofAdd, cyclicTimeAction_intCast hT]
  · rintro ⟨t, rfl⟩
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd t)
    refine ⟨m, ?_⟩
    change ((A ^ m : GeneralLinearGroup k V) : V →ₗ[k] V) x₀ =
      ((cyclicTimeAction A T (Multiplicative.toAdd t) : GeneralLinearGroup k V) : V →ₗ[k] V) x₀
    rw [← hm, cyclicTimeAction_intCast hT]

/-- Proposition 11 (part 2a — trajectories cover the state space): the state space $V$ is the union
of the trajectories $\{x_t : t \in \mathbb{Z}\}$. -/
theorem iUnion_trajectory_eq_univ (A : GeneralLinearGroup k V) :
    (⋃ x₀ : V, Set.range (intTrajectory A x₀)) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨y, 0, intTrajectory_zero A y⟩

/-- Proposition 11 (part 2b — disjoint union of trajectories): any two trajectories
$\{A^t x_0 : t \in \mathbb{Z}\}$ and $\{A^t y_0 : t \in \mathbb{Z}\}$ are either identical or
disjoint. -/
theorem trajectory_eq_or_disjoint (A : GeneralLinearGroup k V) (x₀ y₀ : V) :
    Set.range (intTrajectory A x₀) = Set.range (intTrajectory A y₀) ∨
      Disjoint (Set.range (intTrajectory A x₀)) (Set.range (intTrajectory A y₀)) := by
  by_cases h : Disjoint (Set.range (intTrajectory A x₀)) (Set.range (intTrajectory A y₀))
  · exact Or.inr h
  · left
    rw [Set.not_disjoint_iff] at h
    rcases h with ⟨z, ⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
    ext w
    simp only [Set.mem_range, intTrajectory_def] at ht₂ ⊢
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s - t₁ + t₂, ?_⟩
      have h1 : ((A ^ (s - t₁ + t₂) : GeneralLinearGroup k V) : V →ₗ[k] V) y₀ =
          ((A ^ (s - t₁) : GeneralLinearGroup k V) : V →ₗ[k] V)
            (((A ^ t₂ : GeneralLinearGroup k V) : V →ₗ[k] V) y₀) := by
        rw [zpow_add]
        rfl
      rw [h1, ht₂]
      change (((A ^ (s - t₁) * A ^ t₁ : GeneralLinearGroup k V) : V →ₗ[k] V)) x₀ =
        ((A ^ s : GeneralLinearGroup k V) : V →ₗ[k] V) x₀
      rw [← zpow_add, sub_add_cancel]
    · rintro ⟨s, rfl⟩
      refine ⟨s - t₂ + t₁, ?_⟩
      have h1 : ((A ^ (s - t₂ + t₁) : GeneralLinearGroup k V) : V →ₗ[k] V) x₀ =
          ((A ^ (s - t₂) : GeneralLinearGroup k V) : V →ₗ[k] V)
            (((A ^ t₁ : GeneralLinearGroup k V) : V →ₗ[k] V) x₀) := by
        rw [zpow_add]
        rfl
      rw [h1, ← ht₂]
      change (((A ^ (s - t₂) * A ^ t₂ : GeneralLinearGroup k V) : V →ₗ[k] V)) y₀ =
        ((A ^ s : GeneralLinearGroup k V) : V →ₗ[k] V) y₀
      rw [← zpow_add, sub_add_cancel]

/-- Remark 12 (binary coprime CRT factor): for coprime factors $T_1, T_2$, the cyclic time group
$\mathbb{Z}/(T_1 T_2)\mathbb{Z}$ decomposes as the direct product
$\mathbb{Z}/T_1\mathbb{Z} \times \mathbb{Z}/T_2\mathbb{Z}$. -/
def cyclicTimeGroup_chineseRemainder {T₁ T₂ : ℕ} (hcop : Nat.Coprime T₁ T₂) :
    ZMod (T₁ * T₂) ≃+ ZMod T₁ × ZMod T₂ :=
  (ZMod.chineseRemainder hcop).toAddEquiv

/-- Remark 12 (Equation (37), `main.tex:685–687`): for any positive period $T \neq 0$, the cyclic
time group $\mathbb{Z}/T\mathbb{Z}$ decomposes via the Chinese Remainder Theorem as the product
$\prod_{p \mid T} \mathbb{Z}/p^{v_p(T)}\mathbb{Z}$ over the prime-power factors of $T$. -/
noncomputable def cyclicTimeGroup_primePower_chineseRemainder {T : ℕ} (hT : T ≠ 0) :
    ZMod T ≃+ ∀ p : T.primeFactors, ZMod (p.1 ^ T.factorization p.1) := by
  have : NeZero T := ⟨hT⟩
  have : ∀ p : T.primeFactors, NeZero (p.1 ^ T.factorization p.1) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hprod : ∏ p ∈ T.primeFactors, p ^ T.factorization p = T := by
    rw [← Nat.support_factorization T]
    exact Nat.prod_factorization_pow_eq_self hT
  have hdvd : ∀ p : T.primeFactors, p.1 ^ T.factorization p.1 ∣ T := fun p ↦
    Nat.ordProj_dvd T p.1
  let f : ZMod T →+ ∀ p : T.primeFactors, ZMod (p.1 ^ T.factorization p.1) :=
    { toFun := fun x p ↦ ZMod.castHom (hdvd p) (ZMod (p.1 ^ T.factorization p.1)) x
      map_zero' := funext fun p ↦ map_zero _
      map_add' := fun x y ↦ funext fun p ↦ map_add _ x y }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hcop : (T.primeFactors : Set ℕ).Pairwise fun p q ↦
        Nat.Coprime (p ^ T.factorization p) (q ^ T.factorization q) := fun p hp q hq hpq ↦
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    have hdvd_each : ∀ p ∈ T.primeFactors, p ^ T.factorization p ∣ x.val := by
      intro p hp
      have hp0 : ZMod.castHom (hdvd ⟨p, hp⟩) (ZMod (p ^ T.factorization p)) x = 0 :=
        congrFun hx ⟨p, hp⟩
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hp0
      exact hp0
    have hdvd_prod : (∏ p ∈ T.primeFactors, p ^ T.factorization p) ∣ x.val := by
      clear f hdvd hx
      revert hcop hdvd_each
      refine Finset.induction_on T.primeFactors (fun _ _ ↦ by simp) ?_
      intro a t hat ih hcop hdvd_each
      rw [Finset.prod_insert hat]
      have hcop_a : Nat.Coprime (a ^ T.factorization a) (∏ p ∈ t, p ^ T.factorization p) :=
        Nat.Coprime.prod_right fun q hq ↦
          hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hq)
            (fun h ↦ hat (h ▸ hq))
      exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd_each a (Finset.mem_insert_self a t))
        (ih (hcop.mono (Finset.subset_insert a t))
          (fun q hq ↦ hdvd_each q (Finset.mem_insert_of_mem hq)))
    rw [hprod] at hdvd_prod
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact hdvd_prod
  have hcard : Fintype.card (ZMod T) =
      Fintype.card (∀ p : T.primeFactors, ZMod (p.1 ^ T.factorization p.1)) := by
    rw [ZMod.card, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Finset.prod_coe_sort T.primeFactors (fun p ↦ p ^ T.factorization p)]
    exact hprod.symm
  exact AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- Subsection V-A (`main.tex:566–568`): if $A \in \mathrm{End}_L(W)$ satisfies $A^T = I$ (for
example, the base change of $A \in \mathrm{GL}_n(\mathbb{F}_p)$ to an algebraic closure
$\overline{\mathbb{F}}_p$), then every eigenvalue $\lambda \in L$ of $A$ is a $T$-th root of unity:
$\lambda^T = 1$. -/
theorem eigenvalue_pow_eq_one_of_pow_eq_one {L W : Type*} [Field L] [AddCommGroup W] [Module L W]
    {A : Module.End L W} {T : ℕ} (hT : A ^ T = 1) {μ : L}
    (hμ : Module.End.HasEigenvalue A μ) : μ ^ T = 1 := by
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  have hv_apply : A v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  have hpow : ∀ k : ℕ, (A ^ k) v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv_apply, smul_smul, pow_succ']
      rw [mul_comm]
  have hT_v : μ ^ T • v = v := by
    simpa [hT] using (hpow T).symm
  have hsub : (μ ^ T - 1) • v = 0 := by rw [sub_smul, one_smul, hT_v, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)

/-- Subsection V-A (`main.tex:560–564`) and intended-domain non-vacuity witness for Sections V–VI:
the companion matrix $A = \begin{bmatrix} 0 & 1 \\ 1 & 1 \end{bmatrix}$ in
$\mathrm{GL}_2(\mathbb{F}_2)$ is invertible, has period $T = 3$ ($A^3 = I_2$), and has no
eigenvalues in $\mathbb{F}_2$. -/
theorem companionF2_period_three_and_no_eigenvalue :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]
    IsUnit M.det ∧ M ^ 3 = 1 ∧ ∀ μ : ZMod 2, ¬ Module.End.HasEigenvalue M.toLin' μ := by
  intro M
  refine ⟨by decide, by decide, fun μ hμ ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  have hmul : M.mulVec v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  have h0 := congrFun hmul 0
  have h1 := congrFun hmul 1
  simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.smul_apply, smul_eq_mul, zero_mul, one_mul, zero_add] at h0 h1
  fin_cases μ
  · change v 1 = (0 : ZMod 2) * v 0 at h0
    change v 0 + v 1 = (0 : ZMod 2) * v 1 at h1
    simp only [zero_mul] at h0 h1
    have hv0 : v 0 = 0 := by simpa [h0] using h1
    exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
  · change v 1 = (1 : ZMod 2) * v 0 at h0
    change v 0 + v 1 = (1 : ZMod 2) * v 1 at h1
    simp only [one_mul] at h0 h1
    have hv0 : v 0 = 0 := by simpa using congrArg (· - v 1) h1
    have hv1 : v 1 = 0 := by simpa [hv0] using h0
    exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)

end FiniteCyclicTime

/-! ### Subsection VI-A: Polynomial Action and Induced Algebraic Structure (Proposition 13) -/

section PolynomialAction

variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- The polynomial evaluation map $\Phi : k[x] \to_{\mathrm{Alg}} \mathrm{End}_k(V)$,
$p(x) \mapsto p(A)$, associated with a state transition operator $A \in \mathrm{End}_k(V)$
(Equation (40) in Proposition 13, `main.tex:723–726`). -/
noncomputable def polyActionAlgHom (A : Module.End k V) : k[X] →ₐ[k] Module.End k V :=
  Polynomial.aeval A

theorem polyActionAlgHom_def (A : Module.End k V) :
    polyActionAlgHom A = Polynomial.aeval A := rfl

/-- Proposition 13 (addition preservation): $\Phi(p + q) = p(A) + q(A)$. -/
theorem polyActionAlgHom_add (A : Module.End k V) (p q : k[X]) :
    polyActionAlgHom A (p + q) = polyActionAlgHom A p + polyActionAlgHom A q :=
  map_add (polyActionAlgHom A) p q

/-- Proposition 13 (scalar multiplication preservation): $\Phi(\alpha p) = \alpha p(A)$. -/
theorem polyActionAlgHom_smul (A : Module.End k V) (α : k) (p : k[X]) :
    polyActionAlgHom A (α • p) = α • polyActionAlgHom A p :=
  map_smul (polyActionAlgHom A) α p

/-- Proposition 13 (multiplication preservation): $\Phi(p q) = p(A) q(A)$. -/
theorem polyActionAlgHom_mul (A : Module.End k V) (p q : k[X]) :
    polyActionAlgHom A (p * q) = polyActionAlgHom A p * polyActionAlgHom A q :=
  map_mul (polyActionAlgHom A) p q

/-- Under $\Phi : k[x] \to \mathrm{End}_k(V)$, the indeterminate $X$ acts as the state transition
operator $A$. -/
@[simp, grind =]
theorem polyActionAlgHom_X (A : Module.End k V) :
    polyActionAlgHom A X = A :=
  aeval_X A

end PolynomialAction

/-! ### Subsection VI-B: Equivalence with $k[x]/(x^T - 1)$-Modules (Theorem 14) -/

section CyclicGroupAlgebraAndQuotientModules

variable (k : Type*) [CommRing k] (T : ℕ)

/-- Forward $k$-algebra homomorphism $k[\mathbb{Z}/T\mathbb{Z}] \to_{\mathrm{Alg}}
k[X] \mathbin{\!/\!} (X^T - 1)$ sending each group element $t \in \mathbb{Z}/T\mathbb{Z}$ to the
residue class of $X^t$. -/
noncomputable def cyclicGroupAlgebraToQuotient [NeZero T] :
    MonoidAlgebra k (Multiplicative (ZMod T)) →ₐ[k]
      (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) :=
  have hXT : (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) ^ T = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (X ^ T - 1))
  MonoidAlgebra.lift k (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) (Multiplicative (ZMod T))
    { toFun := fun t ↦
        (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) ^
          (Multiplicative.toAdd t).val
      map_one' := by simp
      map_mul' := fun t₁ t₂ ↦ by
        change (Ideal.Quotient.mk _ X) ^
            (Multiplicative.toAdd t₁ + Multiplicative.toAdd t₂).val =
          (Ideal.Quotient.mk _ X) ^ (Multiplicative.toAdd t₁).val *
            (Ideal.Quotient.mk _ X) ^ (Multiplicative.toAdd t₂).val
        rw [← pow_add, ZMod.val_add (Multiplicative.toAdd t₁) (Multiplicative.toAdd t₂)]
        have hdiv := Nat.div_add_mod
          ((Multiplicative.toAdd t₁).val + (Multiplicative.toAdd t₂).val) T
        conv_rhs => rw [← hdiv]
        rw [pow_add, pow_mul, hXT, one_pow, one_mul] }

theorem cyclicGroupAlgebraToQuotient_of [NeZero T] (t : Multiplicative (ZMod T)) :
    cyclicGroupAlgebraToQuotient k T (MonoidAlgebra.of k (Multiplicative (ZMod T)) t) =
      (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) ^
        (Multiplicative.toAdd t).val := by
  simp [cyclicGroupAlgebraToQuotient]

/-- Inverse $k$-algebra homomorphism $k[X] \mathbin{\!/\!} (X^T - 1) \to_{\mathrm{Alg}}
k[\mathbb{Z}/T\mathbb{Z}]$ sending the indeterminate $X$ to the generator $1 \in
\mathbb{Z}/T\mathbb{Z}$. -/
noncomputable def quotientToCyclicGroupAlgebra :
    (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) →ₐ[k]
      MonoidAlgebra k (Multiplicative (ZMod T)) :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ T - 1} : Set k[X]))
    (Polynomial.aeval
      (MonoidAlgebra.of k (Multiplicative (ZMod T)) (Multiplicative.ofAdd (1 : ZMod T))))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      let g := MonoidAlgebra.of k (Multiplicative (ZMod T)) (Multiplicative.ofAdd (1 : ZMod T))
      have hg1 : g ^ T = 1 := by
        dsimp [g]
        rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
      change (aeval g) ((X ^ T - 1) * q) = 0
      rw [map_mul, map_sub, map_pow, aeval_X, aeval_one, hg1, sub_self, zero_mul])

@[simp, grind =]
theorem quotientToCyclicGroupAlgebra_mk_X :
    quotientToCyclicGroupAlgebra k T
      (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) =
      MonoidAlgebra.of k (Multiplicative (ZMod T)) (Multiplicative.ofAdd (1 : ZMod T)) := by
  change aeval
    (MonoidAlgebra.of k (Multiplicative (ZMod T)) (Multiplicative.ofAdd (1 : ZMod T))) X = _
  exact aeval_X _

/-- Equation (44) in Theorem 14 (`main.tex:784–786`) and Equation (50) in Section VII
(`main.tex:891–893`): for any commutative ring $k$ and positive period $T > 0$, the group algebra
$k[\mathbb{Z}/T\mathbb{Z}]$ of the finite cyclic group is canonically isomorphic as a $k$-algebra
to the polynomial quotient ring $k[X] \mathbin{\!/\!} (X^T - 1)$. -/
noncomputable def cyclicGroupAlgebraEquivQuotient [NeZero T] :
    MonoidAlgebra k (Multiplicative (ZMod T)) ≃ₐ[k]
      (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) :=
  AlgEquiv.ofAlgHom (cyclicGroupAlgebraToQuotient k T) (quotientToCyclicGroupAlgebra k T)
    (by
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      change cyclicGroupAlgebraToQuotient k T
          (quotientToCyclicGroupAlgebra k T
            (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X)) =
        Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X
      rw [quotientToCyclicGroupAlgebra_mk_X, cyclicGroupAlgebraToQuotient_of, toAdd_ofAdd]
      have hXT : (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) ^ T = 1 := by
        rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (X ^ T - 1))
      have hdiv := Nat.div_add_mod 1 T
      have hval : (1 : ZMod T).val = 1 % T := by
        simpa using ZMod.val_natCast (n := T) 1
      rw [hval]
      conv_rhs => rw [← pow_one (Ideal.Quotient.mk _ X), ← hdiv]
      rw [pow_add, pow_mul, hXT, one_pow, one_mul])
    (by
      apply MonoidAlgebra.algHom_ext'
      · apply MonoidHom.ext
        intro t
        change quotientToCyclicGroupAlgebra k T
            (cyclicGroupAlgebraToQuotient k T
              (MonoidAlgebra.of k (Multiplicative (ZMod T)) t)) =
          MonoidAlgebra.of k (Multiplicative (ZMod T)) t
        rw [cyclicGroupAlgebraToQuotient_of, map_pow, quotientToCyclicGroupAlgebra_mk_X, ← map_pow]
        congr 1
        rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      · exact Subsingleton.elim _ _)

variable {k T}

/-- Under $k[\mathbb{Z}/T\mathbb{Z}] \simeq_k k[X] \mathbin{\!/\!} (X^T - 1)$, the generator
$1 \in \mathbb{Z}/T\mathbb{Z}$ corresponds to the residue class of the indeterminate $X$
(`main.tex:787–788`). -/
theorem cyclicGroupAlgebraEquivQuotient_of_one [NeZero T] :
    cyclicGroupAlgebraEquivQuotient k T
      (MonoidAlgebra.of k (Multiplicative (ZMod T)) (Multiplicative.ofAdd (1 : ZMod T))) =
      Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X := by
  rw [← quotientToCyclicGroupAlgebra_mk_X k T]
  exact (cyclicGroupAlgebraEquivQuotient k T).apply_symm_apply _

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- For an endomorphism $A \in \mathrm{End}_k(V)$ satisfying $A^T = 1$, the polynomial action
$\Phi : k[X] \to_{\mathrm{Alg}} \mathrm{End}_k(V)$ factors through the quotient ring
$k[X] \mathbin{\!/\!} (X^T - 1)$. -/
noncomputable def quotientPolyActionAlgHom (A : Module.End k V) (hT : A ^ T = 1) :
    (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) →ₐ[k] Module.End k V :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ T - 1} : Set k[X])) (Polynomial.aeval A)
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul, map_sub, map_pow, map_one, aeval_X, hT, sub_self, zero_mul])

@[simp, grind =]
theorem quotientPolyActionAlgHom_mk (A : Module.End k V) (hT : A ^ T = 1) (p : k[X]) :
    quotientPolyActionAlgHom A hT (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) p) =
      Polynomial.aeval A p :=
  rfl

/-- Theorem 14 (forward direction): any linear operator $A \in \mathrm{End}_k(V)$ satisfying
$A^T = 1$ naturally endows the state space $V$ with the structure of a module over
$k[X] \mathbin{\!/\!} (X^T - 1)$ extending its $k$-module structure, where $X \cdot v = A v$. -/
noncomputable def quotientModuleOfPeriodicEnd (A : Module.End k V) (hT : A ^ T = 1) :
    {m : Module (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V //
      @IsScalarTower k (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V _ m.toSMul _} :=
  ⟨Module.compHom V (quotientPolyActionAlgHom A hT).toRingHom,
    by
      let _ : Module (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V :=
        Module.compHom V (quotientPolyActionAlgHom A hT).toRingHom
      refine ⟨fun c q v ↦ ?_⟩
      change quotientPolyActionAlgHom A hT (c • q) v = c • quotientPolyActionAlgHom A hT q v
      rw [map_smul, LinearMap.smul_apply]⟩

/-- Equation (43) in Theorem 14 (`main.tex:772–774`): in the $k[X] \mathbin{\!/\!} (X^T - 1)$-module
associated with a $T$-periodic operator $A$, the indeterminate $X$ acts by $X \cdot v = A v$. -/
theorem quotientModuleOfPeriodicEnd_X_smul (A : Module.End k V) (hT : A ^ T = 1) (v : V) :
    @SMul.smul (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V
      (quotientModuleOfPeriodicEnd A hT).1.toSMul
      (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) v = A v := by
  change quotientPolyActionAlgHom A hT
    (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) v = A v
  rw [quotientPolyActionAlgHom_mk, aeval_X]

variable (k T) in
/-- The polynomial quotient ring $k[X] \mathbin{\!/\!} (X^T - 1)$ governing $T$-periodic linear
systems over $k$. -/
abbrev CyclicTimeQuotient : Type _ :=
  k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])

variable (k T V) in
/-- Theorem 14 (converse direction, Equation (45), `main.tex:800–802`): any module structure on $V$
over $k[X] \mathbin{\!/\!} (X^T - 1)$ compatible with $k$ defines a linear state transition
operator $A \in \mathrm{End}_k(V)$ via $A v := X \cdot v$. -/
noncomputable def evolutionOperatorOfQuotientModule
    [Module (CyclicTimeQuotient k T) V] [IsScalarTower k (CyclicTimeQuotient k T) V] :
    Module.End k V :=
  Algebra.lsmul k k V (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X)

@[simp, grind =]
theorem evolutionOperatorOfQuotientModule_apply
    [Module (CyclicTimeQuotient k T) V] [IsScalarTower k (CyclicTimeQuotient k T) V] (v : V) :
    evolutionOperatorOfQuotientModule k T V v =
      (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) • v :=
  rfl

/-- Equation (46) in the proof of Theorem 14 (`main.tex:804–806`): for the operator
$A v = X \cdot v$ induced by a $k[X] \mathbin{\!/\!} (X^T - 1)$-module structure on $V$,
$A^T v = X^T \cdot v = v$ for all $v \in V$, and hence $A^T = I$. -/
@[simp, grind =]
theorem evolutionOperatorOfQuotientModule_pow_eq_one
    [Module (CyclicTimeQuotient k T) V] [IsScalarTower k (CyclicTimeQuotient k T) V] :
    (evolutionOperatorOfQuotientModule k T V) ^ T = 1 := by
  rw [evolutionOperatorOfQuotientModule, ← map_pow]
  have hXT : (Ideal.Quotient.mk (Ideal.span ({X ^ T - 1} : Set k[X])) X) ^ T = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (X ^ T - 1))
  rw [hXT, map_one]

/-- Theorem 14 (bundled two-way equivalence): $T$-periodic linear operators
$\{A \in \mathrm{End}_k(V) \mid A^T = I\}$ correspond bijectively to
$k[X] \mathbin{\!/\!} (X^T - 1)$-module structures on $V$ extending the $k$-vector space structure.
-/
noncomputable def periodicEndEquivQuotientModule :
    {A : Module.End k V // A ^ T = 1} ≃
      {m : Module (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V //
        @IsScalarTower k (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V _ m.toSMul _} where
  toFun A := quotientModuleOfPeriodicEnd A.1 A.2
  invFun m :=
    let _ : Module (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V := m.1
    let _ : IsScalarTower k (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V := m.2
    ⟨evolutionOperatorOfQuotientModule k T V, evolutionOperatorOfQuotientModule_pow_eq_one⟩
  left_inv A := by
    apply Subtype.ext
    ext v
    exact quotientModuleOfPeriodicEnd_X_smul A.1 A.2 v
  right_inv := by
    rintro ⟨m, hm⟩
    let _ : Module (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V := m
    let _ : IsScalarTower k (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V := hm
    apply Subtype.ext
    apply Module.ext'
    have hAlgEq :
        quotientPolyActionAlgHom (evolutionOperatorOfQuotientModule k T V)
          evolutionOperatorOfQuotientModule_pow_eq_one =
        Algebra.lsmul k k V := by
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      ext v
      exact quotientModuleOfPeriodicEnd_X_smul (evolutionOperatorOfQuotientModule k T V)
        evolutionOperatorOfQuotientModule_pow_eq_one v
    intro q v
    change quotientPolyActionAlgHom (evolutionOperatorOfQuotientModule k T V)
        evolutionOperatorOfQuotientModule_pow_eq_one q v = q • v
    rw [hAlgEq]
    rfl

/-- Theorem 14 (invertible version for positive period $T > 0$): $T$-periodic invertible operators
$\{A \in \mathrm{GL}_k(V) \mid A^T = I\}$ correspond bijectively to
$k[X] \mathbin{\!/\!} (X^T - 1)$-module structures on $V$ extending the $k$-module structure. -/
noncomputable def periodicGLEquivQuotientModule [NeZero T] :
    {A : GeneralLinearGroup k V // A ^ T = 1} ≃
      {m : Module (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V //
        @IsScalarTower k (k[X] ⧸ Ideal.span ({X ^ T - 1} : Set k[X])) V _ m.toSMul _} :=
  ( { toFun := fun A : {A : GeneralLinearGroup k V // A ^ T = 1} ↦
        (⟨(A.1 : Module.End k V), by
          change ((A.1 ^ T : GeneralLinearGroup k V) : Module.End k V) = 1
          rw [A.2]; rfl⟩ : {A : Module.End k V // A ^ T = 1})
      invFun := fun A : {A : Module.End k V // A ^ T = 1} ↦
        have hpos : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T)
        have hmul : A.1 * A.1 ^ (T - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hpos, A.2]
        have hmul' : A.1 ^ (T - 1) * A.1 = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hpos, A.2]
        ⟨⟨A.1, A.1 ^ (T - 1), hmul, hmul'⟩,
          by
            apply Units.ext
            change A.1 ^ T = 1
            exact A.2⟩
      left_inv := fun _ ↦ by
        apply Subtype.ext
        apply Units.ext
        rfl
      right_inv := fun _ ↦ by
        apply Subtype.ext
        rfl } :
    {A : GeneralLinearGroup k V // A ^ T = 1} ≃ {A : Module.End k V // A ^ T = 1} ).trans
    periodicEndEquivQuotientModule

/-- Compatibility bridge in Theorem 14 (`main.tex:789–796`): under the group-algebra isomorphism
$k[\mathbb{Z}/T\mathbb{Z}] \simeq_k k[X] \mathbin{\!/\!} (X^T - 1)$, the group-algebra action
induced by `cyclicTimeHom A hT` (Proposition 4) coincides with the quotient-polynomial action
`quotientPolyActionAlgHom` (Theorem 14). -/
theorem cyclicTimeHom_groupAlgebra_compat [NeZero T] (A : GeneralLinearGroup k V)
    (hT : A ^ T = 1) :
    have hT' : (A : Module.End k V) ^ T = 1 := by
      change ((A ^ T : GeneralLinearGroup k V) : Module.End k V) = 1; rw [hT]; rfl
    (quotientPolyActionAlgHom (A : Module.End k V) hT').comp
        (cyclicGroupAlgebraEquivQuotient k T).toAlgHom =
      linearSystemEquivGroupAlgebraHom (cyclicTimeHom A hT) := by
  intro hT'
  apply MonoidAlgebra.algHom_ext'
  · apply MonoidHom.ext
    intro t
    change quotientPolyActionAlgHom (A : Module.End k V) hT'
        (cyclicGroupAlgebraToQuotient k T (MonoidAlgebra.of k (Multiplicative (ZMod T)) t)) =
      (cyclicTimeRepresentation A hT).asAlgebraHom
        (MonoidAlgebra.of k (Multiplicative (ZMod T)) t)
    rw [cyclicGroupAlgebraToQuotient_of, map_pow, quotientPolyActionAlgHom_mk, aeval_X]
    change (A : Module.End k V) ^ (Multiplicative.toAdd t).val =
      (cyclicTimeRepresentation A hT).asAlgebraHom (MonoidAlgebra.single t 1)
    rw [Representation.asAlgebraHom_single_one]
    cases T with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  · exact Subsingleton.elim _ _

end CyclicGroupAlgebraAndQuotientModules

/-! ### Subsection VI-C: Module-Theoretic Interpretation & Invariant Factors (Proposition 15) -/

section InvariantFactorStructure

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Order isomorphism between $A$-invariant subspaces of the state space $V$ and $k[X]$-submodules
of `Module.AEval k V A` (Subsection VI-C, lines 824–828). -/
noncomputable def invariantSubmoduleOrderIsoPolynomialSubmodule (A : Module.End k V) :
    (Algebra.lsmul k k V A).invtSubmodule ≃o Submodule k[X] (Module.AEval k V A) :=
  Module.AEval.mapSubmodule k V A

variable [FiniteDimensional k V]

/-- Proposition 15 (part 1 — monic invariant-factor chain): for any linear operator
$A \in \mathrm{End}_k(V)$ on a finite-dimensional $k$-vector space $V$ (in particular
$V = \mathbb{F}_p^n$), the canonical invariant factors $f_1, \dots, f_r$ of $A$
(`A.invariantFactors`) are monic polynomials of positive degree satisfying the divisibility chain
$f_1(x) \mid f_2(x) \mid \cdots \mid f_r(x)$. -/
theorem invariantFactors_monic_and_chain (A : Module.End k V) :
    (∀ p ∈ PaperLib.Module.End.invariantFactors A, p.Monic ∧ 0 < p.natDegree) ∧
      (PaperLib.Module.End.invariantFactors A).IsChain (· ∣ ·) :=
  (PaperLib.Polynomial.isInvariantFactorChain_def _).mp
    (PaperLib.Module.End.isInvariantFactorChain_invariantFactors A)

/-- Proposition 15 (part 2 — Equation (48), `main.tex:838–840`, cyclic quotient module
decomposition): viewed as a $k[X]$-module via the action $X \cdot v = A v$ (`Module.AEval k V A`),
the state space $V$ is $k[X]$-linearly isomorphic to the direct sum
$\bigoplus_{i=1}^r k[X] \mathbin{\!/\!} (f_i(X))$ of cyclic quotient modules indexed by the
invariant factors $f_i$ of $A$. -/
noncomputable def stateSpaceEquivDirectSumInvariantFactors (A : Module.End k V) :
    Module.AEval k V A ≃ₗ[k[X]]
      ⨁ i : Fin (PaperLib.Module.End.invariantFactors A).length,
        k[X] ⧸ Ideal.span ({(PaperLib.Module.End.invariantFactors A).get i} : Set k[X]) :=
  ((PaperLib.Module.End.isInvariantFactorDecomp_def A _).mp
    (PaperLib.Module.End.isInvariantFactorDecomp_invariantFactors A)).2.some.trans
    (DirectSum.linearEquivFunOnFintype k[X] (Fin (PaperLib.Module.End.invariantFactors A).length)
      (fun i ↦ k[X] ⧸ Ideal.span
        ({(PaperLib.Module.End.invariantFactors A).get i} : Set k[X]))).symm

/-- Proposition 15 (part 3 — divisibility into $X^T - 1$): if the state transition operator $A$
satisfies $A^T = I$, then every invariant factor $f_i(X) \in A.\mathrm{invariantFactors}$ divides
$X^T - 1$. -/
theorem invariantFactors_dvd_X_pow_sub_one_of_pow_eq_one (A : Module.End k V) {T : ℕ}
    (hT : A ^ T = 1) {p : k[X]} (hp : p ∈ PaperLib.Module.End.invariantFactors A) :
    p ∣ X ^ T - 1 := by
  have hne : PaperLib.Module.End.invariantFactors A ≠ [] := by
    intro hnil
    rw [hnil] at hp
    exact List.not_mem_nil hp
  have hdvd_last : p ∣ (PaperLib.Module.End.invariantFactors A).getLast hne :=
    (PaperLib.Module.End.isInvariantFactorChain_invariantFactors A).dvd_getLast hne hp
  rw [PaperLib.Module.End.getLast_invariantFactors_eq_minpoly hne] at hdvd_last
  have hmin_dvd : minpoly k A ∣ X ^ T - 1 := by
    apply minpoly.dvd k A
    rw [map_sub, map_pow, map_one, aeval_X, hT, sub_self]
  exact hdvd_last.trans hmin_dvd

end InvariantFactorStructure

end Papers.arxiv_2604_08940
