module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, "Study of Rota-Baxter
   Operators in Matrix $C^*$-Algebras Motivated by Toeplitz Structures, and Applications to
   Sliding Mode Control", arXiv:2605.08126, https://arxiv.org/abs/2605.08126. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.DelayLinearization
public import PaperLib.RingTheory.RotaBaxter.Factorization
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Shared Definitions for Rota–Baxter Operators in Matrix $C^*$-Algebras and Sliding Mode Control

This module defines the algebraic, matrix-analytic, and control-theoretic objects studied in
Marwa Ennaceur, *"Study of Rota-Baxter Operators in Matrix $C^*$-Algebras Motivated by Toeplitz
Structures, and Applications to Sliding Mode Control"* (`arXiv:2605.08126`), built on canonical
carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Rota–Baxter and Lie deformations** (`Sections 2–3`): compatibility predicate
  `AreCompatibleDerivationRB` between noncommutative derivations (`IsWeightedDerivation 0`) and
  Rota–Baxter operators (`IsRotaBaxterOperator`), the deformed commutator bracket `rbBracket` and
  carrier `RotaBaxterLie`, the scalar scaling operator `scalarRBOp`, the Peirce corner map
  `peirceCornerMap`, and the upper/strictly-lower triangular matrix projections
  `upperTriMatrixProj` and `strictLowerMatrixProj`.
- **Discrete-time delayed sliding mode control** (`Sections 1, 4`): componentwise boundary-layer
  saturation `satScalar` and `satEuclidean` on `EuclideanSpace ℝ m`, Euclidean matrix-vector map
  `eucMulVec`, sliding variable `slidingSurface`, control law `smcControlLaw`, closed-loop step
  `closedLoopStep` and trajectory predicate `IsClosedLoopTrajectory` on $\mathbb{Z}$-indexed
  histories, reaching-phase constants `alpha0Bound`, `alpha0BoundRepaired`, `qsmBeta`,
  `qsmFixedPoint`, `reachingTimeBound`, and linear-regime sliding operator `phiRho`.
- **Equivalent control, Lyapunov–Krasovskii functional, and BMI/LMI block matrices**
  (`Section 5`): admissibility predicate `IsAdmissibleDeformation`, oblique sliding projection
  `slidingProj` ($\Pi$), reduced system matrices `reducedA`, `reducedAd`, `reducedD`, reduced
  trajectory predicate `IsReducedTrajectory`, delay functional `lyapunovKrasovskii`, forward
  difference `lyapunovDelta`, supply functional `lyapunovSupplyJ`, block matrices `rawBMIMatrix`
  ($\mathcal{M}$), `rawBMILeadingMatrix` ($\mathcal{M}_0$), `schurBMIMatrix`,
  `tractableLMIMatrix`, and congruence matrix `lmiCongruenceSigma`.
- **Delayed companion realization and characteristic matrix polynomial** (`Section 6`): lag
  family `reducedLagFamily`, companion matrix `reducedCompanionMatrix` (via
  `Matrix.delayCompanionMatrix`), and polynomial pencil `charMatrixPoly`.

## Main declarations

- `Papers.arxiv_2605_08126.AreCompatibleDerivationRB`,
  `Papers.arxiv_2605_08126.rbBracket`,
  `Papers.arxiv_2605_08126.RotaBaxterLie`,
  `Papers.arxiv_2605_08126.scalarRBOp`,
  `Papers.arxiv_2605_08126.upperTriMatrixProj`,
  `Papers.arxiv_2605_08126.strictLowerMatrixProj`,
  `Papers.arxiv_2605_08126.peirceCornerMap`
- `Papers.arxiv_2605_08126.satScalar`,
  `Papers.arxiv_2605_08126.satEuclidean`,
  `Papers.arxiv_2605_08126.eucMulVec`,
  `Papers.arxiv_2605_08126.IsClosedLoopTrajectory`,
  `Papers.arxiv_2605_08126.alpha0Bound`,
  `Papers.arxiv_2605_08126.alpha0BoundRepaired`,
  `Papers.arxiv_2605_08126.qsmBeta`,
  `Papers.arxiv_2605_08126.qsmFixedPoint`,
  `Papers.arxiv_2605_08126.reachingTimeBound`,
  `Papers.arxiv_2605_08126.phiRho`
- `Papers.arxiv_2605_08126.IsAdmissibleDeformation`,
  `Papers.arxiv_2605_08126.slidingProj`,
  `Papers.arxiv_2605_08126.reducedA`,
  `Papers.arxiv_2605_08126.reducedAd`,
  `Papers.arxiv_2605_08126.reducedD`,
  `Papers.arxiv_2605_08126.IsReducedTrajectory`,
  `Papers.arxiv_2605_08126.lyapunovKrasovskii`,
  `Papers.arxiv_2605_08126.rawBMIMatrix`,
  `Papers.arxiv_2605_08126.rawBMILeadingMatrix`,
  `Papers.arxiv_2605_08126.schurBMIMatrix`,
  `Papers.arxiv_2605_08126.tractableLMIMatrix`,
  `Papers.arxiv_2605_08126.lmiCongruenceSigma`
- `Papers.arxiv_2605_08126.reducedLagFamily`,
  `Papers.arxiv_2605_08126.reducedCompanionMatrix`,
  `Papers.arxiv_2605_08126.charMatrixPoly`

## Source correspondence

- `main.tex` (`arXiv:2605.08126`):
  - Equations `\label{eq:RB}`, `\label{eq:char_eq}`.
  - Assumptions `\label{ass:bounded_init}` and `\label{ass:invert}`.

## Formalization notes

See `README.md#formalization-notes` for formalization notes on Remark 2.6, Example 3.5(b),
Remark 3.9, Remark 4.3, Remark 4.4, and Proposition 6.3(ii)(b).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08126

open scoped InnerProductSpace Matrix

/-! ### 1. Rota–Baxter Operators, Compatible Derivations, and Induced Lie Bracket -/

section AlgebraicDefs

/-- Expanded characterization of `IsRotaBaxterOperator` matching `\eqref{eq:RB}`:
$P(x) P(y) = P(x P(y)) + P(P(x) y) + \lambda P(x y)$ for all $x, y \in A$. -/
theorem isRotaBaxterOperator_expanded_iff {R A : Type*} [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] (lam : R) (P : A →ₗ[R] A) :
    IsRotaBaxterOperator lam P ↔
      ∀ x y : A, P x * P y = P (x * P y) + P (P x * y) + lam • P (x * y) := by
  rw [isRotaBaxterOperator_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [map_add, map_add, map_smul, add_comm (P (P x * y)) (P (x * P y))]

/-- Compatibility predicate between an $R$-linear derivation $D : A \to_R A$
($D(xy) = D(x)y + x D(y)$) and an $R$-linear operator $P : A \to_R A$: $D$ is a derivation
commuting with $P$ ($D \circ P = P \circ D$). -/
def AreCompatibleDerivationRB {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    (D P : A →ₗ[R] A) : Prop :=
  IsWeightedDerivation (0 : R) D ∧ D.comp P = P.comp D

theorem areCompatibleDerivationRB_def {R A : Type*} [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] (D P : A →ₗ[R] A) :
    AreCompatibleDerivationRB D P = (IsWeightedDerivation (0 : R) D ∧ D.comp P = P.comp D) := by
  rfl

@[simp]
theorem areCompatibleDerivationRB_iff {R A : Type*} [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] {D P : A →ₗ[R] A} :
    AreCompatibleDerivationRB D P ↔ IsWeightedDerivation (0 : R) D ∧ D.comp P = P.comp D := by
  rfl

/-- Induced Rota–Baxter commutator bracket $[x, y]_P := [P(x), y] + [x, P(y)] + \lambda [x, y]$ on
an associative $R$-algebra $A$ (`\eqref{eq:bracket}`). -/
def rbBracket {R A : Type*} [CommRing R] [Ring A] [Module R A]
    (lam : R) (P : A →ₗ[R] A) (x y : A) : A :=
  ⁅P x, y⁆ + ⁅x, P y⁆ + lam • ⁅x, y⁆

theorem rbBracket_def {R A : Type*} [CommRing R] [Ring A] [Module R A]
    (lam : R) (P : A →ₗ[R] A) (x y : A) :
    rbBracket lam P x y = ⁅P x, y⁆ + ⁅x, P y⁆ + lam • ⁅x, y⁆ := by rfl

/-- Type wrapper equipping an associative $R$-algebra $A$ with the Rota–Baxter deformed Lie
bracket $[x, y]_P = [P(x), y] + [x, P(y)] + \lambda [x, y]$ from Lemma 3.2. -/
structure RotaBaxterLie {R A : Type*} [CommRing R] [Ring A] [Module R A]
    (lam : R) (P : RotaBaxterOperator lam A) where
  /-- Construct an element of `RotaBaxterLie lam P` from $A$. -/
  ofLie ::
  /-- Extract the underlying element of $A$. -/
  val : A

namespace RotaBaxterLie

variable {R A : Type*} [CommRing R] [Ring A] [Module R A] {lam : R}
  {P : RotaBaxterOperator lam A}

@[ext]
theorem ext {x y : RotaBaxterLie lam P} (h : x.val = y.val) : x = y := by
  cases x; cases y; simpa using h

/-- Zero element of `RotaBaxterLie lam P`. -/
instance instZero : Zero (RotaBaxterLie lam P) where
  zero := ⟨0⟩

/-- Addition on `RotaBaxterLie lam P`. -/
instance instAdd : Add (RotaBaxterLie lam P) where
  add x y := ⟨x.val + y.val⟩

/-- Negation on `RotaBaxterLie lam P`. -/
instance instNeg : Neg (RotaBaxterLie lam P) where
  neg x := ⟨-x.val⟩

/-- Subtraction on `RotaBaxterLie lam P`. -/
instance instSub : Sub (RotaBaxterLie lam P) where
  sub x y := ⟨x.val - y.val⟩

/-- Scalar multiplication on `RotaBaxterLie lam P`. -/
instance instSMul {S : Type*} [SMul S A] : SMul S (RotaBaxterLie lam P) where
  smul c x := ⟨c • x.val⟩

@[simp] theorem val_zero : (0 : RotaBaxterLie lam P).val = 0 := by rfl
@[simp] theorem val_add (x y : RotaBaxterLie lam P) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem val_neg (x : RotaBaxterLie lam P) : (-x).val = -x.val := by rfl
@[simp] theorem val_sub (x y : RotaBaxterLie lam P) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem val_smul {S : Type*} [SMul S A] (c : S) (x : RotaBaxterLie lam P) :
    (c • x).val = c • x.val := by rfl

/-- Additive commutative group structure on `RotaBaxterLie lam P`. -/
instance instAddCommGroup : AddCommGroup (RotaBaxterLie lam P) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _)

/-- $R$-module structure on `RotaBaxterLie lam P`. -/
instance instModule : Module R (RotaBaxterLie lam P) where
  one_smul _ := ext (one_smul R _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul R _)

/-- Deformed Lie bracket instance on `RotaBaxterLie lam P`. -/
instance instBracket : Bracket (RotaBaxterLie lam P) (RotaBaxterLie lam P) where
  bracket x y := ⟨rbBracket lam P.toLinearMap x.val y.val⟩

@[simp]
theorem val_bracket (x y : RotaBaxterLie lam P) :
    ⁅x, y⁆.val = rbBracket lam P.toLinearMap x.val y.val := by rfl

/-- Canonical $R$-linear equivalence between $A$ and `RotaBaxterLie lam P`. -/
def equiv (lam : R) (P : RotaBaxterOperator lam A) : A ≃ₗ[R] RotaBaxterLie lam P where
  toFun := ofLie
  invFun := val
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equiv_apply (x : A) : equiv lam P x = ⟨x⟩ := by rfl
@[simp]
theorem equiv_symm_apply (x : RotaBaxterLie lam P) : (equiv lam P).symm x = x.val := by rfl

end RotaBaxterLie

/-- Scalar-scaling linear operator $P(X) = -\lambda X$ (Example 3.5(a)). -/
def scalarRBOp (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A] (lam : R) :
    A →ₗ[R] A :=
  (-lam) • LinearMap.id

theorem scalarRBOp_def (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A] (lam : R) :
    scalarRBOp R A lam = (-lam) • LinearMap.id := by rfl

@[simp]
theorem scalarRBOp_apply {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    (lam : R) (x : A) : scalarRBOp R A lam x = -(lam • x) := by
  simp [scalarRBOp_def]

/-- Peirce corner map $X \mapsto e X e$ on $M_n(R)$ (Remark 2.6). -/
def peirceCornerMap {n R : Type*} [Fintype n] [CommSemiring R] (e : Matrix n n R) :
    Matrix n n R →ₗ[R] Matrix n n R where
  toFun X := e * X * e
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem peirceCornerMap_def {n R : Type*} [Fintype n] [CommSemiring R]
    (e X : Matrix n n R) : peirceCornerMap e X = e * X * e := by rfl

@[simp]
theorem peirceCornerMap_apply {n R : Type*} [Fintype n] [CommSemiring R]
    (e X : Matrix n n R) : peirceCornerMap e X = e * X * e := by rfl

/-- Upper-triangular projection $P_+ : M_n(R) \to_R M_n(R)$ keeping entries $(i, j)$ with
$i \le j$ and zeroing strictly lower-triangular entries $j < i$ (Example 3.5(b)). -/
def upperTriMatrixProj (n R : Type*) [Preorder n]
    [DecidableRel ((· ≤ ·) : n → n → Prop)] [Semiring R] :
    Matrix n n R →ₗ[R] Matrix n n R where
  toFun X := Matrix.of fun i j ↦ if i ≤ j then X i j else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_smul' c X := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem upperTriMatrixProj_def (n R : Type*) [Preorder n]
    [DecidableRel ((· ≤ ·) : n → n → Prop)] [Semiring R] (X : Matrix n n R) :
    upperTriMatrixProj n R X = Matrix.of fun i j ↦ if i ≤ j then X i j else 0 := by rfl

@[simp]
theorem upperTriMatrixProj_apply {n R : Type*} [Preorder n]
    [DecidableRel ((· ≤ ·) : n → n → Prop)] [Semiring R]
    (X : Matrix n n R) (i j : n) :
    upperTriMatrixProj n R X i j = if i ≤ j then X i j else 0 := by rfl

/-- Strictly lower-triangular projection $P_- := \mathrm{id} - P_+ : M_n(R) \to_R M_n(R)$
keeping entries $(i, j)$ with $j < i$ (Example 3.5(b)). -/
def strictLowerMatrixProj (n R : Type*) [Preorder n]
    [DecidableRel ((· ≤ ·) : n → n → Prop)] [Ring R] :
    Matrix n n R →ₗ[R] Matrix n n R :=
  LinearMap.id - upperTriMatrixProj n R

theorem strictLowerMatrixProj_def (n R : Type*) [Preorder n]
    [DecidableRel ((· ≤ ·) : n → n → Prop)] [Ring R] :
    strictLowerMatrixProj n R = LinearMap.id - upperTriMatrixProj n R := by rfl

@[simp]
theorem strictLowerMatrixProj_apply {n R : Type*} [Preorder n]
    [DecidableRel ((· ≤ ·) : n → n → Prop)] [Ring R]
    (X : Matrix n n R) (i j : n) :
    strictLowerMatrixProj n R X i j = if i ≤ j then 0 else X i j := by
  simp only [strictLowerMatrixProj_def, LinearMap.sub_apply, LinearMap.id_apply,
    Matrix.sub_apply, upperTriMatrixProj_apply]
  split_ifs <;> simp

end AlgebraicDefs

/-! ### 2. Sliding Mode Control, Saturation, and Reaching-Phase Quantities -/

section SlidingModeDefs

open scoped Matrix.Norms.L2Operator

/-- Euclidean matrix-vector multiplication `M *ᵥ x` on `EuclideanSpace ℝ` without requiring
`DecidableEq` on the index types. -/
def eucMulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m where
  toFun x := WithLp.toLp 2 (M *ᵥ x.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

theorem eucMulVec_def {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by rfl

@[simp]
theorem eucMulVec_ofLp {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (eucMulVec M x).ofLp = M *ᵥ x.ofLp := by rfl

@[simp]
theorem eucMulVec_apply {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (i : m) :
    eucMulVec M x i = (M *ᵥ x.ofLp) i := by rfl

/-- Bridge identifying `eucMulVec M` with Mathlib's `Matrix.toEuclideanLin M` when finite
decidable index instances are present. -/
theorem eucMulVec_eq_toEuclideanLin {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    eucMulVec M x = M.toEuclideanLin x := by
  cases nonempty_fintype m
  ext i
  simp [Matrix.toEuclideanLin]

/-- Scalar boundary-layer saturation $\mathrm{sat}(u / \phi)$ with boundary-layer width $\phi$:
equals $u / \phi$ when $|u| \le \phi$, $1$ when $u > \phi$, and $-1$ when $u < -\phi$. -/
def satScalar (φ u : ℝ) : ℝ :=
  if |u| ≤ φ then u / φ else if 0 < u then 1 else if u < 0 then -1 else 0

theorem satScalar_def (φ u : ℝ) :
    satScalar φ u =
      if |u| ≤ φ then u / φ else if 0 < u then 1 else if u < 0 then -1 else 0 := by rfl

/-- Componentwise saturation $\mathrm{sat}(s / \phi)$ on $\mathbb{R}^m$ equipped with the
Euclidean $\ell_2$ norm (`\eqref{eq:system}`). -/
def satEuclidean {m : Type*} (φ : ℝ) (s : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ satScalar φ (s i))

theorem satEuclidean_def {m : Type*} (φ : ℝ) (s : EuclideanSpace ℝ m) :
    satEuclidean φ s = WithLp.toLp 2 (fun i ↦ satScalar φ (s i)) := by rfl

@[simp]
theorem satEuclidean_apply {m : Type*} (φ : ℝ) (s : EuclideanSpace ℝ m) (i : m) :
    satEuclidean φ s i = satScalar φ (s i) := by rfl

/-- Sliding surface variable $s(k) = C x(k)$ in `EuclideanSpace ℝ m` (`\eqref{eq:system}`). -/
def slidingSurface {m n : Type*} [Fintype n]
    (C : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  eucMulVec C x

theorem slidingSurface_def {m n : Type*} [Fintype n]
    (C : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    slidingSurface C x = eucMulVec C x := by rfl

@[simp]
theorem slidingSurface_ofLp {m n : Type*} [Fintype n]
    (C : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (slidingSurface C x).ofLp = C *ᵥ x.ofLp := by rfl

/-- Sliding mode control law $u(k) = -K x(k) - \rho \, \mathrm{sat}(C x(k) / \phi)$
(`\eqref{eq:system}`). -/
def smcControlLaw {m n : Type*} [Fintype n]
    (K C : Matrix m n ℝ) (ρ φ : ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  -(eucMulVec K x) - ρ • satEuclidean φ (slidingSurface C x)

theorem smcControlLaw_def {m n : Type*} [Fintype n]
    (K C : Matrix m n ℝ) (ρ φ : ℝ) (x : EuclideanSpace ℝ n) :
    smcControlLaw K C ρ φ x =
      -(eucMulVec K x) - ρ • satEuclidean φ (slidingSurface C x) := by rfl

/-- One-step deformed closed-loop evolution (`\eqref{eq:closed}`):
$(A_P - B_P K) x_k + A_{d,P} x_{k-\tau} - \rho B_P \mathrm{sat}(C x_k / \phi) + D \delta_k$. -/
def closedLoopStep {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) :
    EuclideanSpace ℝ n :=
  eucMulVec (AP - BP * K) xk + eucMulVec AdP xdelay -
    ρ • eucMulVec BP (satEuclidean φ (slidingSurface C xk)) + eucMulVec D δk

theorem closedLoopStep_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) :
    closedLoopStep AP AdP BP C K D ρ φ xk xdelay δk =
      eucMulVec (AP - BP * K) xk + eucMulVec AdP xdelay -
        ρ • eucMulVec BP (satEuclidean φ (slidingSurface C xk)) + eucMulVec D δk := by rfl

/-- Predicate stating that an extended trajectory $x : \mathbb{Z} \to \mathbb{R}^n$ evolves for
all $k \in \mathbb{N}$ according to the deformed closed-loop SMC law `\eqref{eq:closed}` with
delay $\tau \in \mathbb{N}$ and disturbance $\delta : \mathbb{N} \to \mathbb{R}^p$. -/
def IsClosedLoopTrajectory {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) : Prop :=
  ∀ k : ℕ, x ((k : ℤ) + 1) =
    closedLoopStep AP AdP BP C K D ρ φ (x k) (x ((k : ℤ) - τ)) (δ k)

theorem isClosedLoopTrajectory_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (ρ φ : ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) :
    IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ =
      ∀ k : ℕ, x ((k : ℤ) + 1) =
        closedLoopStep AP AdP BP C K D ρ φ (x k) (x ((k : ℤ) - τ)) (δ k) := by rfl

@[simp]
theorem isClosedLoopTrajectory_iff {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {AP AdP : Matrix n n ℝ} {BP : Matrix n m ℝ} {C K : Matrix m n ℝ} {D : Matrix n p ℝ}
    {ρ φ : ℝ} {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p} :
    IsClosedLoopTrajectory AP AdP BP C K D ρ φ τ x δ ↔
      ∀ k : ℕ, x ((k : ℤ) + 1) =
        closedLoopStep AP AdP BP C K D ρ φ (x k) (x ((k : ℤ) - τ)) (δ k) := by rfl

/-- Nominal-plus-perturbation sliding bound $\alpha_0$ (`\eqref{eq:alpha0}`):
$\|C(A_P - B_P K)\|_{\mathrm{op}} r_0 + \|C A_{d,P}\|_{\mathrm{op}} r_{d,0} +
\delta_{\max} \|C D\|_{\mathrm{op}}$. -/
def alpha0Bound {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [DecidableEq p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (r0 rd0 δmax : ℝ) : ℝ :=
  ‖C * (AP - BP * K)‖ * r0 + ‖C * AdP‖ * rd0 + δmax * ‖C * D‖

theorem alpha0Bound_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [DecidableEq p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (r0 rd0 δmax : ℝ) :
    alpha0Bound AP AdP BP C K D r0 rd0 δmax =
      ‖C * (AP - BP * K)‖ * r0 + ‖C * AdP‖ * rd0 + δmax * ‖C * D‖ := by rfl

/-- Repaired uniform sliding perturbation bound replacing $r_{d,0}$ by $\max(r_0, r_{d,0})$ so
post-activation delayed states $x(k - \tau)$ ($k \ge \tau$) are also uniformly bounded when
$r_{d,0} < r_0$. Coincides with `alpha0Bound` whenever $r_0 \le r_{d,0}$. -/
def alpha0BoundRepaired {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [DecidableEq p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (r0 rd0 δmax : ℝ) : ℝ :=
  alpha0Bound AP AdP BP C K D r0 (max r0 rd0) δmax

theorem alpha0BoundRepaired_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [DecidableEq p]
    (AP AdP : Matrix n n ℝ) (BP : Matrix n m ℝ) (C K : Matrix m n ℝ) (D : Matrix n p ℝ)
    (r0 rd0 δmax : ℝ) :
    alpha0BoundRepaired AP AdP BP C K D r0 rd0 δmax =
      alpha0Bound AP AdP BP C K D r0 (max r0 rd0) δmax := by rfl

/-- QSM contraction factor $\beta := \rho \|C B_P\|_{\mathrm{op}} / \phi$
(Proposition 4.2(a)). -/
def qsmBeta {m : Type*} [Fintype m] [DecidableEq m] (CBP : Matrix m m ℝ) (ρ φ : ℝ) : ℝ :=
  ρ * ‖CBP‖ / φ

theorem qsmBeta_def {m : Type*} [Fintype m] [DecidableEq m] (CBP : Matrix m m ℝ) (ρ φ : ℝ) :
    qsmBeta CBP ρ φ = ρ * ‖CBP‖ / φ := by rfl

/-- Fixed point $s^* := \alpha_0 / (1 - \beta)$ of the affine contraction $t \mapsto \alpha_0 +
\beta t$ (Proposition 4.2(a)). -/
def qsmFixedPoint (α0 β : ℝ) : ℝ :=
  α0 / (1 - β)

theorem qsmFixedPoint_def (α0 β : ℝ) : qsmFixedPoint α0 β = α0 / (1 - β) := by rfl

/-- Upper-bound reaching step formula $T^* := \lceil \ln((\|s_0\|_2 - s^*) / (\phi - s^*)) /
\ln(1 / \beta) \rceil$ (`\eqref{eq:Tstar}`). -/
def reachingTimeBound (s0Norm φ sStar β : ℝ) : ℕ :=
  ⌈Real.log ((s0Norm - sStar) / (φ - sStar)) / Real.log (1 / β)⌉₊

theorem reachingTimeBound_def (s0Norm φ sStar β : ℝ) :
    reachingTimeBound s0Norm φ sStar β =
      ⌈Real.log ((s0Norm - sStar) / (φ - sStar)) / Real.log (1 / β)⌉₊ := by rfl

/-- Linear-regime sliding surface operator $\Phi_\rho := C(A_P - B_P K) - \frac{\rho}{\phi}
C B_P C$ (Proposition 4.2(b)). -/
def phiRho {n m : Type*} [Fintype n] [Fintype m]
    (AP : Matrix n n ℝ) (BP : Matrix n m ℝ) (K C : Matrix m n ℝ) (ρ φ : ℝ) : Matrix m n ℝ :=
  C * (AP - BP * K) - (ρ / φ) • (C * BP * C)

theorem phiRho_def {n m : Type*} [Fintype n] [Fintype m]
    (AP : Matrix n n ℝ) (BP : Matrix n m ℝ) (K C : Matrix m n ℝ) (ρ φ : ℝ) :
    phiRho AP BP K C ρ φ = C * (AP - BP * K) - (ρ / φ) • (C * BP * C) := by rfl

end SlidingModeDefs

/-! ### 3. Equivalent Control, Reduced Dynamics, Lyapunov–Krasovskii, and BMI/LMI Matrices -/

section StabilityDefs

/-- Admissibility / non-degenerate actuation under deformation
(Assumption 4.1): the square matrix $C B_P \in M_m(R)$ is invertible. -/
def IsAdmissibleDeformation {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) : Prop :=
  IsUnit (C * BP)

theorem isAdmissibleDeformation_def {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) :
    IsAdmissibleDeformation BP C = IsUnit (C * BP) := by rfl

@[simp]
theorem isAdmissibleDeformation_iff {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] {BP : Matrix n m R} {C : Matrix m n R} :
    IsAdmissibleDeformation BP C ↔ IsUnit (C * BP) := by rfl

/-- Oblique sliding-surface projection $\Pi := I_n - B_P (C B_P)^{-1} C \in M_n(R)$
(`Section 5`, `\eqref{eq:reduced}`). -/
def slidingProj {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) : Matrix n n R :=
  1 - BP * (C * BP)⁻¹ * C

theorem slidingProj_def {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) :
    slidingProj BP C = 1 - BP * (C * BP)⁻¹ * C := by rfl

/-- Reduced state matrix $\bar{A} := \Pi A_P$ (`\eqref{eq:reduced}`). -/
def reducedA {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) (AP : Matrix n n R) : Matrix n n R :=
  slidingProj BP C * AP

theorem reducedA_def {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) (AP : Matrix n n R) :
    reducedA BP C AP = slidingProj BP C * AP := by rfl

/-- Reduced delayed state matrix $\bar{A}_d := \Pi A_{d,P}$ (`\eqref{eq:reduced}`). -/
def reducedAd {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) (AdP : Matrix n n R) : Matrix n n R :=
  slidingProj BP C * AdP

theorem reducedAd_def {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) (AdP : Matrix n n R) :
    reducedAd BP C AdP = slidingProj BP C * AdP := by rfl

/-- Reduced disturbance matrix $\bar{D} := \Pi D$ (`\eqref{eq:reduced}`). -/
def reducedD {m n p R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) (D : Matrix n p R) : Matrix n p R :=
  slidingProj BP C * D

theorem reducedD_def {m n p R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (BP : Matrix n m R) (C : Matrix m n R) (D : Matrix n p R) :
    reducedD BP C D = slidingProj BP C * D := by rfl

/-- Equivalent control law $u_{\mathrm{eq}}(k) := -(C B_P)^{-1} C (A_P x_k + A_{d,P} x_{k-\tau}
+ D \delta_k)$ on the sliding manifold (`Section 5`). -/
def equivControlLaw {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    (BP : Matrix n m ℝ) (C : Matrix m n ℝ) (AP AdP : Matrix n n ℝ) (D : Matrix n p ℝ)
    (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) : EuclideanSpace ℝ m :=
  -(eucMulVec ((C * BP)⁻¹ * C) (eucMulVec AP xk + eucMulVec AdP xdelay + eucMulVec D δk))

theorem equivControlLaw_def {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    (BP : Matrix n m ℝ) (C : Matrix m n ℝ) (AP AdP : Matrix n n ℝ) (D : Matrix n p ℝ)
    (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) :
    equivControlLaw BP C AP AdP D xk xdelay δk =
      -(eucMulVec ((C * BP)⁻¹ * C)
        (eucMulVec AP xk + eucMulVec AdP xdelay + eucMulVec D δk)) := by rfl

/-- One-step reduced sliding evolution $\bar{A} x_k + \bar{A}_d x_{k-\tau} + \bar{D} \delta_k$
(`\eqref{eq:reduced}`). -/
def reducedStep {n p : Type*} [Fintype n] [Fintype p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) : EuclideanSpace ℝ n :=
  eucMulVec Abar xk + eucMulVec Adbar xdelay + eucMulVec Dbar δk

theorem reducedStep_def {n p : Type*} [Fintype n] [Fintype p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    (xk xdelay : EuclideanSpace ℝ n) (δk : EuclideanSpace ℝ p) :
    reducedStep Abar Adbar Dbar xk xdelay δk =
      eucMulVec Abar xk + eucMulVec Adbar xdelay + eucMulVec Dbar δk := by rfl

/-- Predicate stating that an extended trajectory $x : \mathbb{Z} \to \mathbb{R}^n$ satisfies the
reduced sliding dynamics $x(k + 1) = \bar{A} x(k) + \bar{A}_d x(k - \tau) + \bar{D} \delta(k)$ for
all $k \in \mathbb{N}$ (`\eqref{eq:reduced}`). -/
def IsReducedTrajectory {n p : Type*} [Fintype n] [Fintype p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) : Prop :=
  ∀ k : ℕ, x ((k : ℤ) + 1) = reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k)

theorem isReducedTrajectory_def {n p : Type*} [Fintype n] [Fintype p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ)
    (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) :
    IsReducedTrajectory Abar Adbar Dbar τ x δ =
      ∀ k : ℕ, x ((k : ℤ) + 1) = reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k) := by
  rfl

@[simp]
theorem isReducedTrajectory_iff {n p : Type*} [Fintype n] [Fintype p]
    {Abar Adbar : Matrix n n ℝ} {Dbar : Matrix n p ℝ}
    {τ : ℕ} {x : ℤ → EuclideanSpace ℝ n} {δ : ℕ → EuclideanSpace ℝ p} :
    IsReducedTrajectory Abar Adbar Dbar τ x δ ↔
      ∀ k : ℕ, x ((k : ℤ) + 1) = reducedStep Abar Adbar Dbar (x k) (x ((k : ℤ) - τ)) (δ k) := by
  rfl

/-- Delay Lyapunov–Krasovskii functional $V_k := x(k)^\top X x(k) +
\sum_{i=1}^\tau x(k - i)^\top Y x(k - i)$ (`\eqref{eq:V0_explicit}`, Remark 5.3). -/
def lyapunovKrasovskii {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) : ℝ :=
  ⟪x k, eucMulVec X (x k)⟫_ℝ +
    ∑ i : Fin τ, ⟪x (k - (i.1 + 1 : ℕ)), eucMulVec Y (x (k - (i.1 + 1 : ℕ)))⟫_ℝ

theorem lyapunovKrasovskii_def {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) :
    lyapunovKrasovskii X Y τ x k =
      ⟪x k, eucMulVec X (x k)⟫_ℝ +
        ∑ i : Fin τ, ⟪x (k - (i.1 + 1 : ℕ)), eucMulVec Y (x (k - (i.1 + 1 : ℕ)))⟫_ℝ := by rfl

/-- Forward difference $\Delta V_k := V_{k+1} - V_k$ of the Lyapunov–Krasovskii functional
(Remark 5.3). -/
def lyapunovDelta {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) : ℝ :=
  lyapunovKrasovskii X Y τ x (k + 1) - lyapunovKrasovskii X Y τ x k

theorem lyapunovDelta_def {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (τ : ℕ) (x : ℤ → EuclideanSpace ℝ n) (k : ℤ) :
    lyapunovDelta X Y τ x k =
      lyapunovKrasovskii X Y τ x (k + 1) - lyapunovKrasovskii X Y τ x k := by rfl

/-- Supply-adjusted Lyapunov difference $J_k := \Delta V_k - \gamma^2 \|\delta(k)\|_2^2$
(`\eqref{eq:Jk}`). -/
def lyapunovSupplyJ {n p : Type*} [Fintype n] [Fintype p]
    (X Y : Matrix n n ℝ) (γ : ℝ) (τ : ℕ)
    (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) (k : ℕ) : ℝ :=
  lyapunovDelta X Y τ x k - γ ^ 2 * ‖δ k‖ ^ 2

theorem lyapunovSupplyJ_def {n p : Type*} [Fintype n] [Fintype p]
    (X Y : Matrix n n ℝ) (γ : ℝ) (τ : ℕ)
    (x : ℤ → EuclideanSpace ℝ n) (δ : ℕ → EuclideanSpace ℝ p) (k : ℕ) :
    lyapunovSupplyJ X Y γ τ x δ k = lyapunovDelta X Y τ x k - γ ^ 2 * ‖δ k‖ ^ 2 := by rfl

/-- Combined reduced dynamics block row $F := [\bar{A}\ \ \bar{A}_d\ \ \bar{D}] \in
M_{n,\, (n \oplus n) \oplus p}(\mathbb{R})$ (`Proof of Theorem 5.4`, Remark 5.9). -/
def reducedBlockRow {n p : Type*} (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) :
    Matrix n ((n ⊕ n) ⊕ p) ℝ :=
  Matrix.fromCols (Matrix.fromCols Abar Adbar) Dbar

theorem reducedBlockRow_def {n p : Type*} (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) :
    reducedBlockRow Abar Adbar Dbar = Matrix.fromCols (Matrix.fromCols Abar Adbar) Dbar := by rfl

/-- Leading $2n \times 2n$ diagonal supply block $\mathrm{diag}(-X + Y, -Y)$. -/
def leadingSupplyDiag {n : Type*} (X Y : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (-X + Y) 0 0 (-Y)

theorem leadingSupplyDiag_def {n : Type*} (X Y : Matrix n n ℝ) :
    leadingSupplyDiag X Y = Matrix.fromBlocks (-X + Y) 0 0 (-Y) := by rfl

/-- Full $(2n + p) \times (2n + p)$ diagonal supply block
$\mathrm{diag}(-X + Y, -Y, -\gamma^2 I_p)$. -/
def fullSupplyDiag {n p : Type*} [DecidableEq p] (X Y : Matrix n n ℝ) (γ : ℝ) :
    Matrix ((n ⊕ n) ⊕ p) ((n ⊕ n) ⊕ p) ℝ :=
  Matrix.fromBlocks (leadingSupplyDiag X Y) 0 0 (-(γ ^ 2) • (1 : Matrix p p ℝ))

theorem fullSupplyDiag_def {n p : Type*} [DecidableEq p] (X Y : Matrix n n ℝ) (γ : ℝ) :
    fullSupplyDiag X Y γ =
      Matrix.fromBlocks (leadingSupplyDiag X Y) 0 0 (-(γ ^ 2) • (1 : Matrix p p ℝ)) := by rfl

/-- Raw $(2n + p) \times (2n + p)$ block matrix $\mathcal{M} := F^\top X F +
\mathrm{diag}(-X + Y, -Y, -\gamma^2 I_p)$ (`\eqref{eq:BMI_raw}`, Theorem 5.4(ii)). -/
def rawBMIMatrix {n p : Type*} [Fintype n] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (X Y : Matrix n n ℝ) (γ : ℝ) :
    Matrix ((n ⊕ n) ⊕ p) ((n ⊕ n) ⊕ p) ℝ :=
  (reducedBlockRow Abar Adbar Dbar)ᵀ * X * reducedBlockRow Abar Adbar Dbar +
    fullSupplyDiag X Y γ

theorem rawBMIMatrix_def {n p : Type*} [Fintype n] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (X Y : Matrix n n ℝ) (γ : ℝ) :
    rawBMIMatrix Abar Adbar Dbar X Y γ =
      (reducedBlockRow Abar Adbar Dbar)ᵀ * X * reducedBlockRow Abar Adbar Dbar +
        fullSupplyDiag X Y γ := by rfl

/-- Leading $2n \times 2n$ principal block $\mathcal{M}_0 := F_0^\top X F_0 +
\mathrm{diag}(-X + Y, -Y)$ of $\mathcal{M}$ corresponding to $\delta \equiv 0$
(Theorem 5.4(a)). -/
def rawBMILeadingMatrix {n : Type*} [Fintype n]
    (Abar Adbar X Y : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  (Matrix.fromCols Abar Adbar)ᵀ * X * Matrix.fromCols Abar Adbar + leadingSupplyDiag X Y

theorem rawBMILeadingMatrix_def {n : Type*} [Fintype n]
    (Abar Adbar X Y : Matrix n n ℝ) :
    rawBMILeadingMatrix Abar Adbar X Y =
      (Matrix.fromCols Abar Adbar)ᵀ * X * Matrix.fromCols Abar Adbar + leadingSupplyDiag X Y := by
  rfl

/-- Schur-complement $4 \times 4$ block matrix in `\eqref{eq:LMI_schur}` (Theorem 5.4(i)). -/
def schurBMIMatrix {n p : Type*} [Fintype n] [DecidableEq n] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (X Y : Matrix n n ℝ) (γ : ℝ) :
    Matrix (((n ⊕ n) ⊕ p) ⊕ n) (((n ⊕ n) ⊕ p) ⊕ n) ℝ :=
  Matrix.fromBlocks (fullSupplyDiag X Y γ) (reducedBlockRow Abar Adbar Dbar)ᵀ
    (reducedBlockRow Abar Adbar Dbar) (-X⁻¹)

theorem schurBMIMatrix_def {n p : Type*} [Fintype n] [DecidableEq n] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (X Y : Matrix n n ℝ) (γ : ℝ) :
    schurBMIMatrix Abar Adbar Dbar X Y γ =
      Matrix.fromBlocks (fullSupplyDiag X Y γ) (reducedBlockRow Abar Adbar Dbar)ᵀ
        (reducedBlockRow Abar Adbar Dbar) (-X⁻¹) := by rfl

/-- Block-diagonal congruence matrix $\Sigma := \mathrm{diag}(Q, Q, I_p, I_n)$ transforming
`\eqref{eq:LMI_schur}` into the tractable LMI `\eqref{eq:LMI_linear}` (Remark 5.7). -/
def lmiCongruenceSigma {n p : Type*} [DecidableEq n] [DecidableEq p] (Q : Matrix n n ℝ) :
    Matrix (((n ⊕ n) ⊕ p) ⊕ n) (((n ⊕ n) ⊕ p) ⊕ n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.fromBlocks Q 0 0 Q) 0 0 (1 : Matrix p p ℝ))
    0 0 (1 : Matrix n n ℝ)

theorem lmiCongruenceSigma_def {n p : Type*} [DecidableEq n] [DecidableEq p] (Q : Matrix n n ℝ) :
    lmiCongruenceSigma (p := p) Q =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.fromBlocks Q 0 0 Q) 0 0 (1 : Matrix p p ℝ))
        0 0 (1 : Matrix n n ℝ) := by rfl

/-- Tractable linear matrix inequality block matrix in `\eqref{eq:LMI_linear}` in variables
$(Q, \tilde{Y}, \gamma)$ (Remark 5.7). -/
def tractableLMIMatrix {n p : Type*} [Fintype n] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (Q Ytilde : Matrix n n ℝ) (γ : ℝ) :
    Matrix (((n ⊕ n) ⊕ p) ⊕ n) (((n ⊕ n) ⊕ p) ⊕ n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.fromBlocks (-Q + Ytilde) 0 0 (-Ytilde)) 0 0
      (-(γ ^ 2) • (1 : Matrix p p ℝ)))
    (Matrix.fromRows (Matrix.fromRows (Q * Abarᵀ) (Q * Adbarᵀ)) Dbarᵀ)
    (Matrix.fromCols (Matrix.fromCols (Abar * Q) (Adbar * Q)) Dbar)
    (-Q)

theorem tractableLMIMatrix_def {n p : Type*} [Fintype n] [DecidableEq p]
    (Abar Adbar : Matrix n n ℝ) (Dbar : Matrix n p ℝ) (Q Ytilde : Matrix n n ℝ) (γ : ℝ) :
    tractableLMIMatrix Abar Adbar Dbar Q Ytilde γ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.fromBlocks (-Q + Ytilde) 0 0 (-Ytilde)) 0 0
          (-(γ ^ 2) • (1 : Matrix p p ℝ)))
        (Matrix.fromRows (Matrix.fromRows (Q * Abarᵀ) (Q * Adbarᵀ)) Dbarᵀ)
        (Matrix.fromCols (Matrix.fromCols (Abar * Q) (Adbar * Q)) Dbar)
        (-Q) := by rfl

end StabilityDefs

/-! ### 4. Delayed Companion Realization and Characteristic Matrix Polynomial -/

section SpectralDefs

/-- Lag matrix family $M : \mathrm{Fin}(\tau + 1) \to M_n(R)$ of the unforced reduced delayed
dynamics $x(k + 1) = \bar{A} x(k) + \bar{A}_d x(k - \tau)$: for $\tau \ge 1$, $M_0 = \bar{A}$,
$M_\tau = \bar{A}_d$, and $M_j = 0$ for $0 < j < \tau$ (while at $\tau = 0$, $M_0 = \bar{A} +
\bar{A}_d$). -/
def reducedLagFamily {n R : Type*} [Add R] [Zero R]
    (Abar Adbar : Matrix n n R) (τ : ℕ) : Fin (τ + 1) → Matrix n n R :=
  fun k ↦
    if τ = 0 then Abar + Adbar
    else if k.1 = 0 then Abar
    else if k = Fin.last τ then Adbar
    else 0

theorem reducedLagFamily_def {n R : Type*} [Add R] [Zero R]
    (Abar Adbar : Matrix n n R) (τ : ℕ) (k : Fin (τ + 1)) :
    reducedLagFamily Abar Adbar τ k =
      if τ = 0 then Abar + Adbar
      else if k.1 = 0 then Abar
      else if k = Fin.last τ then Adbar
      else 0 := by rfl

/-- First-order companion matrix $\mathcal{F}_\tau \in M_{\mathrm{Fin}(\tau + 1) \times n}(R)$ of
the unforced reduced delayed system $x(k + 1) = \bar{A} x(k) + \bar{A}_d x(k - \tau)$, realized on
the canonical `Matrix.delayCompanionMatrix` carrier (`Section 6`, Proposition 6.1). -/
def reducedCompanionMatrix {n R : Type*} [Zero R] [One R] [DecidableEq n]
    [Add R] (Abar Adbar : Matrix n n R) (τ : ℕ) :
    Matrix (Fin (τ + 1) × n) (Fin (τ + 1) × n) R :=
  Matrix.delayCompanionMatrix (reducedLagFamily Abar Adbar τ)

theorem reducedCompanionMatrix_def {n R : Type*} [Zero R] [One R] [DecidableEq n]
    [Add R] (Abar Adbar : Matrix n n R) (τ : ℕ) :
    reducedCompanionMatrix Abar Adbar τ =
      Matrix.delayCompanionMatrix (reducedLagFamily Abar Adbar τ) := by rfl

/-- Characteristic matrix polynomial $z^{\tau + 1} I_n - z^\tau \bar{A} - \bar{A}_d \in
M_n(\mathbb{C})$ of the delayed reduced sliding dynamics (`\eqref{eq:char_eq}`,
Proposition 6.1). -/
def charMatrixPoly {n : Type*} [DecidableEq n]
    (Abar Adbar : Matrix n n ℝ) (τ : ℕ) (z : ℂ) : Matrix n n ℂ :=
  z ^ (τ + 1) • (1 : Matrix n n ℂ) -
    z ^ τ • Abar.map Complex.ofRealHom - Adbar.map Complex.ofRealHom

theorem charMatrixPoly_def {n : Type*} [DecidableEq n]
    (Abar Adbar : Matrix n n ℝ) (τ : ℕ) (z : ℂ) :
    charMatrixPoly Abar Adbar τ z =
      z ^ (τ + 1) • (1 : Matrix n n ℂ) -
        z ^ τ • Abar.map Complex.ofRealHom - Adbar.map Complex.ofRealHom := by rfl

end SpectralDefs

end Papers.arxiv_2605_08126
