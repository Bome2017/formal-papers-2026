module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PoincareCompactification
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial Dynamical Systems, Poincaré Compactification, and Discriminant Loci

This module formalizes the foundational objects and discriminant loci of Graf, Kevrekidis, and
Townsend, *Blow-up Parameter Landscapes for Polynomial Dynamical Systems* (`arXiv:2607.14269v1`).

## Main declarations

* `Papers.arxiv_2607_14269.PolyField`, `Papers.arxiv_2607_14269.ParamPolyField`,
  `Papers.arxiv_2607_14269.specializeParam`, `Papers.arxiv_2607_14269.evalPolyField`:
  polynomial vector fields on `EuclideanSpace ℝ (Fin d)` and their `m`-parameter families.
* `Papers.arxiv_2607_14269.polyFieldDeg`, `Papers.arxiv_2607_14269.homogTerm`: total degree
  in the state variables `x` and homogeneous decomposition `f = f₀ + ⋯ + fₙ`.
* `Papers.arxiv_2607_14269.rescaledField`, `Papers.arxiv_2607_14269.tangentialField`,
  `Papers.arxiv_2607_14269.infTangentialField`, `Papers.arxiv_2607_14269.radialEigenvalue`,
  `Papers.arxiv_2607_14269.compactifiedField`: the Poincaré rescaled polynomial field `f̃(z, y)`,
  tangential field `g(z, y)`, horizon restriction `g̃(z) = g(z, 0)`, radial eigenvalue
  `μ_⊥(z) = -⟪z, fₙ(z)⟫`, and full compactified `(z, y)` system.
* `Papers.arxiv_2607_14269.IsEquilibriumAtInf`, `Papers.arxiv_2607_14269.IsHyperbolicAtInf`:
  equilibria on the unit sphere at infinity and their hyperbolicity.
* `Papers.arxiv_2607_14269.algDiscriminant`, `Papers.arxiv_2607_14269.radDiscriminant`,
  `Papers.arxiv_2607_14269.stabDiscriminant`, `Papers.arxiv_2607_14269.degDiscriminant`,
  `Papers.arxiv_2607_14269.posDiscriminant`: the five discriminant loci `X_A, X_R, X_S, X_D, X_P`
  and their inclusions `X_R ⊆ X_A ⊆ X_S` and `X_D ⊆ X_A` (`d ≥ 1`).
* `Papers.arxiv_2607_14269.IsSolutionOn`, `Papers.arxiv_2607_14269.HasFiniteTimeBlowup`,
  `Papers.arxiv_2607_14269.SystemHasBlowup`, `Papers.arxiv_2607_14269.HasGrowUp`,
  `Papers.arxiv_2607_14269.PositiveOrthant`,
  `Papers.arxiv_2607_14269.HasPositiveOrthantBlowup`,
  `Papers.arxiv_2607_14269.SystemHasPositiveOrthantBlowup`,
  `Papers.arxiv_2607_14269.tmaxIntegral`: ODE trajectories, finite-time blow-up, grow-up,
  positive-orthant blow-up, and the extended-real `t_max` integral.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Sections `sec:intro`, `sec:background`, `subsec:eqinf`,
  `sec:disc`, and Supplementary Material Sections `sec:discbound` (`X_A, X_R, X_S, X_D, X_P`).

## Formalization notes

* Supplementary Material Section `sec:discbound` (`BlowupLandscapesarxiv.tex:734-736`) writes
  `X_S` via vanishing of individual coefficients `c_i` of the characteristic polynomial rather than
  zero-real-part eigenvalues (Routh–Hurwitz determinants). We define `stabDiscriminant` using the
  zero-real-part eigenvalue condition stated in prose (`BlowupLandscapesarxiv.tex:262, 732`),
  matching `ex:stab`; counterexamples to the `c_i = 0` characterization are proved in
  `Examples.lean`.
-/

public section

open Filter Function Metric MeasureTheory Set
open scoped RealInnerProductSpace Topology ContDiff ENNReal

namespace Papers.arxiv_2607_14269

/-! ### Polynomial Vector Fields and Parameter Specialization -/

section PolyFields

/-- Autonomous polynomial vector field on `ℝ^d`. -/
abbrev PolyField (d : ℕ) : Type :=
  Fin d → MvPolynomial (Fin d) ℝ

/-- Parametrized polynomial vector field `f(x, λ)` with `d` state variables and `m` parameters. -/
abbrev ParamPolyField (d m : ℕ) : Type :=
  Fin d → MvPolynomial (Fin d ⊕ Fin m) ℝ

/-- Evaluate a parameter-dependent polynomial vector field at parameter `lam : Fin m → ℝ`. -/
noncomputable def specializeParam {d m : ℕ} (F : ParamPolyField d m) (lam : Fin m → ℝ) :
    PolyField d :=
  fun i ↦ MvPolynomial.eval₂ MvPolynomial.C
    (Sum.elim MvPolynomial.X fun j ↦ MvPolynomial.C (lam j)) (F i)

theorem specializeParam_def {d m : ℕ} (F : ParamPolyField d m) (lam : Fin m → ℝ) :
    specializeParam F lam = fun i ↦ MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim MvPolynomial.X fun j ↦ MvPolynomial.C (lam j)) (F i) := (rfl)

theorem specializeParam_apply {d m : ℕ} (F : ParamPolyField d m) (lam : Fin m → ℝ) (i : Fin d) :
    specializeParam F lam i = MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim MvPolynomial.X fun j ↦ MvPolynomial.C (lam j)) (F i) := (rfl)

@[simp]
theorem eval_specializeParam {d m : ℕ} (F : ParamPolyField d m) (lam : Fin m → ℝ)
    (x : Fin d → ℝ) (i : Fin d) :
    MvPolynomial.eval x (specializeParam F lam i) = MvPolynomial.eval (Sum.elim x lam) (F i) := by
  rw [specializeParam_apply]
  induction (F i) using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => rcases k with j | j <;> simp [hp]

/-- Evaluation of a polynomial vector field `f : PolyField d` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def evalPolyField {d : ℕ} (f : PolyField d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (fun j ↦ x j) (f i))

theorem evalPolyField_def {d : ℕ} (f : PolyField d) :
    evalPolyField f = fun x ↦ WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (fun j ↦ x j) (f i)) :=
  (rfl)

@[simp]
theorem evalPolyField_apply {d : ℕ} (f : PolyField d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    evalPolyField f x i = MvPolynomial.eval (fun j ↦ x j) (f i) := (rfl)

@[simp]
theorem evalPolyField_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    evalPolyField (0 : PolyField d) x = 0 := by
  ext i; simp

@[simp]
theorem evalPolyField_add {d : ℕ} (f₁ f₂ : PolyField d) (x : EuclideanSpace ℝ (Fin d)) :
    evalPolyField (f₁ + f₂) x = evalPolyField f₁ x + evalPolyField f₂ x := by
  ext i; simp

@[simp]
theorem evalPolyField_smul {d : ℕ} (c : ℝ) (f : PolyField d) (x : EuclideanSpace ℝ (Fin d)) :
    evalPolyField (c • f) x = c • evalPolyField f x := by
  ext i; simp [smul_eq_mul]

/-- Any polynomial evaluation `x ↦ MvPolynomial.eval (fun j ↦ x j) p` is `C^∞` on `ℝ^d`. -/
theorem contDiff_mvPolynomialEval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun j ↦ x j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
      have hcoord : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
          (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap).contDiff
      simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

/-- Every polynomial vector field defines a `C^∞` map on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalPolyField {d : ℕ} (f : PolyField d) {k : ℕ∞ω} :
    ContDiff ℝ k (evalPolyField f) := by
  have heq : evalPolyField f =
      fun x ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun i ↦ MvPolynomial.eval (fun j ↦ x j) (f i)) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  exact contDiff_mvPolynomialEval (f i)

private lemma mvPolynomial_eq_zero_of_forall_eval_eq_zero {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (hp : ∀ x : Fin d → ℝ, MvPolynomial.eval x p = 0) : p = 0 := by
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p
    (fun i ↦ Finset.image Nat.cast (Finset.range (p.degreeOf i + 1))) ?_ fun x _ ↦ hp x
  intro i
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  exact Nat.lt_succ_self _

/-- A polynomial vector field vanishes identically on `EuclideanSpace ℝ (Fin d)` iff it is zero. -/
theorem evalPolyField_eq_zero_iff {d : ℕ} (f : PolyField d) :
    (∀ x : EuclideanSpace ℝ (Fin d), evalPolyField f x = 0) ↔ f = 0 := by
  constructor
  · intro h
    ext1 i
    apply mvPolynomial_eq_zero_of_forall_eval_eq_zero
    intro v
    have hi := congr_arg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (h (WithLp.toLp 2 v))
    simpa [evalPolyField_apply] using hi
  · rintro rfl x
    exact evalPolyField_zero x

end PolyFields

/-! ### Homogeneous Decomposition and Rescaled Compactified Dynamics -/

section HomogeneousAndRescaled

/-- Total degree in the state variables `x` of a polynomial vector field `f`. -/
noncomputable def polyFieldDeg {d : ℕ} (f : PolyField d) : ℕ :=
  Finset.univ.sup fun i ↦ (f i).totalDegree

theorem polyFieldDeg_def {d : ℕ} (f : PolyField d) :
    polyFieldDeg f = Finset.univ.sup fun i ↦ (f i).totalDegree := (rfl)

theorem totalDegree_le_of_polyFieldDeg_le {d : ℕ} {f : PolyField d} {n : ℕ}
    (hdeg : polyFieldDeg f ≤ n) (i : Fin d) : (f i).totalDegree ≤ n :=
  (Finset.le_sup (f := fun j ↦ (f j).totalDegree) (Finset.mem_univ i)).trans hdeg

/-- Degree-`k` homogeneous part `f_k` of a polynomial vector field `f`. -/
noncomputable def homogTerm {d : ℕ} (f : PolyField d) (k : ℕ) : PolyField d :=
  fun i ↦ MvPolynomial.homogeneousComponent k (f i)

theorem homogTerm_def {d : ℕ} (f : PolyField d) (k : ℕ) :
    homogTerm f k = fun i ↦ MvPolynomial.homogeneousComponent k (f i) := (rfl)

@[simp]
theorem homogTerm_apply {d : ℕ} (f : PolyField d) (k : ℕ) (i : Fin d) :
    homogTerm f k i = MvPolynomial.homogeneousComponent k (f i) := (rfl)

/-- Every homogeneous component `f_k` satisfies `f_k(c • z) = c ^ k • f_k(z)`. -/
theorem evalPolyField_homogTerm_smul {d : ℕ} (f : PolyField d) (k : ℕ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    evalPolyField (homogTerm f k) (c • z) = c ^ k • evalPolyField (homogTerm f k) z := by
  ext i
  simp only [evalPolyField_apply, homogTerm_apply, PiLp.smul_apply, smul_eq_mul]
  have hhom : (MvPolynomial.homogeneousComponent k (f i)).IsHomogeneous k :=
    MvPolynomial.homogeneousComponent_isHomogeneous k (f i)
  have hsmul := hhom.eval_smul c (fun j ↦ z j)
  have hvec : (fun j ↦ c * z j) = c • fun j ↦ z j := rfl
  rw [hvec]
  simpa [smul_eq_mul] using hsmul

theorem homogTerm_eq_zero_of_lt {d : ℕ} {f : PolyField d} {n k : ℕ}
    (hdeg : polyFieldDeg f ≤ n) (hk : n < k) : homogTerm f k = 0 := by
  ext1 i
  exact MvPolynomial.homogeneousComponent_eq_zero k (f i)
    ((totalDegree_le_of_polyFieldDeg_le hdeg i).trans_lt hk)

/-- Homogeneous decomposition `f(x) = ∑_{k=0}^n f_k(x)` whenever `deg f ≤ n`. -/
theorem sum_evalPolyField_homogTerm {d : ℕ} {f : PolyField d} {n : ℕ}
    (hdeg : polyFieldDeg f ≤ n) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ Finset.range (n + 1), evalPolyField (homogTerm f k) x = evalPolyField f x := by
  ext i
  have hsum : ∀ s : Finset ℕ, ∀ g : ℕ → EuclideanSpace ℝ (Fin d),
      (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := fun s g ↦ by simp
  rw [hsum]
  simp only [evalPolyField_apply, homogTerm_apply, ← map_sum]
  have hle : (f i).totalDegree + 1 ≤ n + 1 :=
    Nat.succ_le_succ (totalDegree_le_of_polyFieldDeg_le hdeg i)
  have hsplit :
      ∑ k ∈ Finset.range ((f i).totalDegree + 1), MvPolynomial.homogeneousComponent k (f i) =
        ∑ k ∈ Finset.range (n + 1), MvPolynomial.homogeneousComponent k (f i) := by
    refine Finset.sum_subset (Finset.range_mono hle) fun k _ hnmem ↦ ?_
    rw [Finset.mem_range, not_lt] at hnmem
    exact MvPolynomial.homogeneousComponent_eq_zero k (f i) (Nat.lt_of_succ_le hnmem)
  rw [← hsplit, MvPolynomial.sum_homogeneousComponent]

theorem homogTerm_top_ne_zero_of_polyFieldDeg_eq {d : ℕ} {f : PolyField d} {n : ℕ}
    (hn : 0 < n) (hdeg : polyFieldDeg f = n) : homogTerm f n ≠ 0 := by
  intro hzero
  have hd : 1 ≤ d := by
    by_contra hd0
    have : IsEmpty (Fin d) := ⟨fun i ↦ hd0 i.pos⟩
    have h0 : polyFieldDeg f = 0 := by simp [polyFieldDeg]
    omega
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun j ↦ (f j).totalDegree
  have hdi : (f i).totalDegree = n := by rw [← polyFieldDeg_def, hdeg] at hi; exact hi.symm
  have hfi : f i ≠ 0 := by
    intro h0
    simp [h0] at hdi
    omega
  have hne := MvPolynomial.homogeneousComponent_totalDegree_ne_zero (f i) hfi
  rw [hdi] at hne
  exact hne (congr_fun hzero i)

/-- The rescaled Poincaré vector field `f̃(z, y) = ∑_{k=0}^n y^{n - k} f_k(z)`. -/
noncomputable def rescaledField {d : ℕ} (f : PolyField d) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range (n + 1), p.2 ^ (n - k) • evalPolyField (homogTerm f k) p.1

theorem rescaledField_def {d : ℕ} (f : PolyField d) (n : ℕ) :
    rescaledField f n =
      fun p ↦ ∑ k ∈ Finset.range (n + 1), p.2 ^ (n - k) • evalPolyField (homogTerm f k) p.1 :=
  (rfl)

theorem rescaledField_apply {d : ℕ} (f : PolyField d) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    rescaledField f n p =
      ∑ k ∈ Finset.range (n + 1), p.2 ^ (n - k) • evalPolyField (homogTerm f k) p.1 := (rfl)

/-- Every rescaled field `f̃(z, y)` is `C^∞` on `ℝ^d × ℝ`. -/
theorem contDiff_rescaledField {d : ℕ} (f : PolyField d) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (rescaledField f n) := by
  have heq : rescaledField f n =
      fun p ↦ ∑ j ∈ Finset.range (n + 1), p.2 ^ (n - j) • evalPolyField (homogTerm f j) p.1 :=
    rfl
  rw [heq]
  refine ContDiff.sum fun j _ ↦ ?_
  exact (contDiff_snd.pow (n - j)).smul ((contDiff_evalPolyField (homogTerm f j)).comp contDiff_fst)

@[simp]
theorem rescaledField_zero_right {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rescaledField f n (z, 0) = evalPolyField (homogTerm f n) z := by
  rw [rescaledField_apply, Finset.sum_eq_single n]
  · simp
  · intro k hk hkne
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hpos : 0 < n - k := Nat.sub_pos_of_lt (lt_of_le_of_ne hk hkne)
    simp [zero_pow hpos.ne']
  · simp

/-- Scaling law `y(x)^n • f(x) = f̃(z(x), y(x))` for `deg f ≤ n`. -/
theorem poincareRad_pow_smul_evalPolyField {d : ℕ} {f : PolyField d} {n : ℕ}
    (hdeg : polyFieldDeg f ≤ n) (x : EuclideanSpace ℝ (Fin d)) :
    ODE.poincareRad x ^ n • evalPolyField f x =
      rescaledField f n (ODE.poincareDir x, ODE.poincareRad x) := by
  rw [← sum_evalPolyField_homogTerm hdeg x, Finset.smul_sum, rescaledField_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hx : x = (ODE.poincareRad x)⁻¹ • ODE.poincareDir x :=
    (ODE.inv_poincareRad_smul_poincareDir x).symm
  have hterm : evalPolyField (homogTerm f k) x =
      (ODE.poincareRad x)⁻¹ ^ k • evalPolyField (homogTerm f k) (ODE.poincareDir x) := by
    conv_lhs => rw [hx]
    exact evalPolyField_homogTerm_smul f k _ _
  rw [hterm, smul_smul]
  congr 1
  have hy : ODE.poincareRad x ≠ 0 := ODE.poincareRad_ne_zero x
  calc
    ODE.poincareRad x ^ n * (ODE.poincareRad x)⁻¹ ^ k
        = ODE.poincareRad x ^ ((n - k) + k) * (ODE.poincareRad x ^ k)⁻¹ := by
            rw [Nat.sub_add_cancel hk_le, inv_pow]
    _ = ODE.poincareRad x ^ (n - k) * (ODE.poincareRad x ^ k * (ODE.poincareRad x ^ k)⁻¹) := by
            rw [pow_add, mul_assoc]
    _ = ODE.poincareRad x ^ (n - k) := by
            rw [mul_inv_cancel₀ (pow_ne_zero k hy), mul_one]

/-- The tangential component `g(z, y) = f̃(z, y) - ⟪z, f̃(z, y)⟫ z` of the compactified field. -/
noncomputable def tangentialField {d : ℕ} (f : PolyField d) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  ODE.sphereProject p.1 (rescaledField f n p)

theorem tangentialField_def {d : ℕ} (f : PolyField d) (n : ℕ) :
    tangentialField f n = fun p ↦ ODE.sphereProject p.1 (rescaledField f n p) := (rfl)

theorem tangentialField_apply {d : ℕ} (f : PolyField d) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    tangentialField f n p = ODE.sphereProject p.1 (rescaledField f n p) := (rfl)

/-- The tangential vector field at infinity `g̃(z) = g(z, 0) = fₙ(z) - ⟪z, fₙ(z)⟫ z`. -/
noncomputable def infTangentialField {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ODE.sphereProject z (evalPolyField (homogTerm f n) z)

theorem infTangentialField_def {d : ℕ} (f : PolyField d) (n : ℕ) :
    infTangentialField f n = fun z ↦ ODE.sphereProject z (evalPolyField (homogTerm f n) z) := (rfl)

theorem infTangentialField_apply {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    infTangentialField f n z = ODE.sphereProject z (evalPolyField (homogTerm f n) z) := (rfl)

@[simp]
theorem tangentialField_zero_right {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    tangentialField f n (z, 0) = infTangentialField f n z := by
  rw [tangentialField_apply, rescaledField_zero_right, infTangentialField_apply]

/-- The radial eigenvalue `μ_⊥(z) = -⟪z, fₙ(z)⟫` at `y = 0`. -/
noncomputable def radialEigenvalue {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪z, evalPolyField (homogTerm f n) z⟫

theorem radialEigenvalue_def {d : ℕ} (f : PolyField d) (n : ℕ) :
    radialEigenvalue f n = fun z ↦ -⟪z, evalPolyField (homogTerm f n) z⟫ := (rfl)

theorem radialEigenvalue_apply {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    radialEigenvalue f n z = -⟪z, evalPolyField (homogTerm f n) z⟫ := (rfl)

/-- Full compactified vector field `(g(z, y), -y ⟪z, f̃(z, y)⟫)` on `ℝ^d × ℝ`. -/
noncomputable def compactifiedField {d : ℕ} (f : PolyField d) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ :=
  (tangentialField f n p, -p.2 * ⟪p.1, rescaledField f n p⟫)

theorem compactifiedField_def {d : ℕ} (f : PolyField d) (n : ℕ) :
    compactifiedField f n = fun p ↦ (tangentialField f n p, -p.2 * ⟪p.1, rescaledField f n p⟫) :=
  (rfl)

@[simp]
theorem compactifiedField_fst {d : ℕ} (f : PolyField d) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    (compactifiedField f n p).1 = tangentialField f n p := (rfl)

@[simp]
theorem compactifiedField_snd {d : ℕ} (f : PolyField d) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    (compactifiedField f n p).2 = -p.2 * ⟪p.1, rescaledField f n p⟫ := (rfl)

theorem contDiff_tangentialField {d : ℕ} (f : PolyField d) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (tangentialField f n) := by
  have heq : tangentialField f n =
      fun p ↦ rescaledField f n p - ⟪p.1, rescaledField f n p⟫ • p.1 := by
    ext p; simp [tangentialField_apply, ODE.sphereProject_apply]
  rw [heq]
  exact (contDiff_rescaledField f n).sub
    ((contDiff_fst.inner ℝ (contDiff_rescaledField f n)).smul contDiff_fst)

theorem contDiff_infTangentialField {d : ℕ} (f : PolyField d) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (infTangentialField f n) := by
  have heq : infTangentialField f n = fun z ↦ tangentialField f n (z, 0) := by
    ext z; simp
  rw [heq]
  exact (contDiff_tangentialField f n).comp (contDiff_id.prodMk contDiff_const)

theorem contDiff_compactifiedField {d : ℕ} (f : PolyField d) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (compactifiedField f n) := by
  have heq : compactifiedField f n =
      fun p ↦ (tangentialField f n p, -p.2 * ⟪p.1, rescaledField f n p⟫) := rfl
  rw [heq]
  refine (contDiff_tangentialField f n).prodMk ?_
  exact contDiff_snd.neg.mul (contDiff_fst.inner ℝ (contDiff_rescaledField f n))

/-- Uniform bound on `|⟪z, f̃(z, y)⟫|` over the closed unit cylinder `‖z‖ ≤ 1, 0 ≤ y ≤ 1`. -/
theorem exists_bound_inner_rescaledField {d : ℕ} (f : PolyField d) (n : ℕ) :
    ∃ M : ℝ, ∀ z : EuclideanSpace ℝ (Fin d), ∀ y : ℝ,
      ‖z‖ ≤ 1 → 0 ≤ y → y ≤ 1 → |⟪z, rescaledField f n (z, y)⟫| ≤ M := by
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) := closedBall 0 1 ×ˢ Icc 0 1
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).prod isCompact_Icc
  have hcont : ContinuousOn (fun p ↦ ⟪p.1, rescaledField f n p⟫) K :=
    (contDiff_fst.inner ℝ (contDiff_rescaledField f n) (n := 0)).continuous.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨M, fun z y hz hy0 hy1 ↦ hM (z, y) ⟨mem_closedBall_zero_iff.mpr hz, hy0, hy1⟩⟩

end HomogeneousAndRescaled

/-! ### Equilibria at Infinity, Block Linearization, and Matrix Characteristic Polynomials -/

section EquilibriaAndLinearization

/-- A unit vector `z ∈ S^{d-1}` is an equilibrium at infinity if `g̃(z) = 0`. -/
def IsEquilibriumAtInf {d : ℕ} (f : PolyField d) (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖z‖ = 1 ∧ infTangentialField f n z = 0

theorem isEquilibriumAtInf_iff {d : ℕ} (f : PolyField d) (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    IsEquilibriumAtInf f n z ↔ ‖z‖ = 1 ∧ infTangentialField f n z = 0 := Iff.rfl

/-- An equilibrium at infinity `z` is hyperbolic if every complex eigenvalue of `J_z g̃(z)` has
nonzero real part. -/
def IsHyperbolicAtInf {d : ℕ} (f : PolyField d) (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsEquilibriumAtInf f n z ∧
    ∀ μ : ℂ, Polynomial.aeval μ
      (fderiv ℝ (infTangentialField f n) z :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0 → μ.re ≠ 0

theorem isHyperbolicAtInf_iff {d : ℕ} (f : PolyField d) (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    IsHyperbolicAtInf f n z ↔
      IsEquilibriumAtInf f n z ∧
        ∀ μ : ℂ, Polynomial.aeval μ
          (fderiv ℝ (infTangentialField f n) z :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0 → μ.re ≠ 0 :=
  Iff.rfl

/-- Radial eigenvector identity `J_z g̃(z)(z) = 2 μ_⊥(z) z` at any equilibrium at infinity. -/
theorem fderiv_infTangentialField_self {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : IsEquilibriumAtInf f n z) :
    fderiv ℝ (infTangentialField f n) z z = (2 * radialEigenvalue f n z) • z := by
  have hz' := (isEquilibriumAtInf_iff f n z).mp hz
  have hF' : HasFDerivAt (evalPolyField (homogTerm f n))
      (fderiv ℝ (evalPolyField (homogTerm f n)) z) z :=
    (contDiff_evalPolyField (homogTerm f n) (k := 1)).differentiable one_ne_zero z
      |>.hasFDerivAt
  have hhom : ∀ c : ℝ, 0 < c →
      evalPolyField (homogTerm f n) (c • z) = c ^ n • evalPolyField (homogTerm f n) z :=
    fun c _ ↦ evalPolyField_homogTerm_smul f n c z
  have hres := ODE.fderiv_sphereProject_self_of_homogeneous hz'.1 hz'.2 hF' hhom
  simpa only [infTangentialField_def, radialEigenvalue_apply, mul_neg, neg_mul] using hres

/-- Tangent-hyperplane invariance of `J_z g̃(z)` at any equilibrium at infinity. -/
theorem fderiv_infTangentialField_mem_sphereTangentSpace {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : IsEquilibriumAtInf f n z)
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ Metric.sphereTangentSpace ⟨z, mem_sphere_zero_iff_norm.mpr
      ((isEquilibriumAtInf_iff f n z).mp hz).1⟩) :
    fderiv ℝ (infTangentialField f n) z w ∈
      Metric.sphereTangentSpace ⟨z, mem_sphere_zero_iff_norm.mpr
        ((isEquilibriumAtInf_iff f n z).mp hz).1⟩ := by
  have hz' := (isEquilibriumAtInf_iff f n z).mp hz
  have hF' : HasFDerivAt (evalPolyField (homogTerm f n))
      (fderiv ℝ (evalPolyField (homogTerm f n)) z) z :=
    (contDiff_evalPolyField (homogTerm f n) (k := 1)).differentiable one_ne_zero z
      |>.hasFDerivAt
  exact ODE.fderiv_sphereProject_mem_sphereTangentSpace
    ⟨z, mem_sphere_zero_iff_norm.mpr hz'.1⟩ hz'.2 hF' hw

/-- `LinearMap.det` of the ambient Jacobian vanishes whenever `μ_⊥(z) = 0` at an equilibrium. -/
theorem det_fderiv_infTangentialField_eq_zero_of_radialEigenvalue_zero {d : ℕ} {f : PolyField d}
    {n : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : IsEquilibriumAtInf f n z)
    (hμ : radialEigenvalue f n z = 0) :
    LinearMap.det (fderiv ℝ (infTangentialField f n) z :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := by
  have hker : fderiv ℝ (infTangentialField f n) z z = 0 := by
    rw [fderiv_infTangentialField_self hz, hμ, mul_zero, zero_smul]
  have hne : z ≠ 0 := by
    intro h0; have h1 := ((isEquilibriumAtInf_iff f n z).mp hz).1; simp [h0] at h1
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hbot
  have hmem : z ∈ LinearMap.ker (fderiv ℝ (infTangentialField f n) z :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := hker
  rw [hbot] at hmem
  exact hne hmem

/-- Zero determinant of a finite-dimensional real linear map yields a zero complex eigenvalue. -/
theorem aeval_zero_charpoly_of_det_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} (hdet : LinearMap.det L = 0) :
    Polynomial.aeval (0 : ℂ) L.charpoly = 0 := by
  let b := Module.finBasis ℝ V
  let M := LinearMap.toMatrix b b L
  have hMdet : M.det = 0 := by rwa [LinearMap.det_toMatrix b L]
  have hev0 : L.charpoly.eval 0 = 0 := by
    have hcp := LinearMap.charpoly_toMatrix (f := L) b
    rw [← hcp, Matrix.eval_charpoly]
    have hsub : Matrix.scalar _ (0 : ℝ) - M = -M := by simp
    rw [hsub, Matrix.det_neg, hMdet, mul_zero]
  rw [show (0 : ℂ) = algebraMap ℝ ℂ 0 by simp, Polynomial.aeval_algebraMap_apply]
  have h0 : L.charpoly.coeff 0 = 0 := by simpa [Polynomial.eval] using hev0
  simp [Polynomial.aeval_def, h0]

/-- At any hyperbolic equilibrium at infinity, the radial eigenvalue `μ_⊥(z)` is nonzero. -/
theorem radialEigenvalue_ne_zero_of_isHyperbolicAtInf {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hhyp : IsHyperbolicAtInf f n z) :
    radialEigenvalue f n z ≠ 0 := by
  have hhyp' := (isHyperbolicAtInf_iff f n z).mp hhyp
  intro hμ
  have hdet := det_fderiv_infTangentialField_eq_zero_of_radialEigenvalue_zero hhyp'.1 hμ
  exact hhyp'.2 0 (aeval_zero_charpoly_of_det_eq_zero hdet) Complex.zero_re

/-- Characteristic polynomial of `fderiv ℝ G z` equals `Matrix.charpoly` of its coordinate
Jacobian matrix. -/
theorem charpoly_fderiv_eq_matrix_charpoly {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ G z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly =
      Matrix.charpoly (Matrix.of fun i j : Fin d ↦
        (fderiv ℝ G z (EuclideanSpace.single j 1)) i) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcp := LinearMap.charpoly_toMatrix
    (f := (fderiv ℝ G z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) b.toBasis
  rw [← hcp]
  refine congr_arg Matrix.charpoly ?_
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hbj : b.toBasis j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [b, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ v : EuclideanSpace ℝ (Fin d), b.toBasis.repr v i = v i := fun v ↦ rfl
  simp [hbj, hrepr]

end EquilibriaAndLinearization

/-! ### Discriminant Loci and Their Inclusions -/

section Discriminants

/-- **Algebraic discriminant locus `X_A`**: parameters `λ` admitting an equilibrium at infinity
where `det(J_z g̃(z, λ)) = 0`. -/
def algDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) : Set (Fin m → ℝ) :=
  {lam | ∃ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z ∧
    LinearMap.det (fderiv ℝ (infTangentialField (specializeParam F lam) n) z :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0}

/-- **Radial discriminant locus `X_R`**: parameters `λ` admitting an equilibrium at infinity with
vanishing radial eigenvalue `μ_⊥(z, λ) = 0`. -/
def radDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) : Set (Fin m → ℝ) :=
  {lam | ∃ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z ∧
    radialEigenvalue (specializeParam F lam) n z = 0}

/-- **Stability discriminant locus `X_S`**: parameters `λ` admitting an equilibrium at infinity
where `J_z g̃(z, λ)` has a complex eigenvalue with zero real part. -/
def stabDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) : Set (Fin m → ℝ) :=
  {lam | ∃ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z ∧
    ∃ μ : ℂ, Polynomial.aeval μ
      (fderiv ℝ (infTangentialField (specializeParam F lam) n) z :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0 ∧ μ.re = 0}

/-- **Degree discriminant locus `X_D`**: parameters `λ` for which `f_n(z, λ) = 0` for all `z`. -/
def degDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) : Set (Fin m → ℝ) :=
  {lam | ∀ z : EuclideanSpace ℝ (Fin d),
    evalPolyField (homogTerm (specializeParam F lam) n) z = 0}

/-- **Positive discriminant locus `X_P`**: parameters `λ` admitting an equilibrium at infinity
with at least one zero coordinate `z_i = 0`. -/
def posDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) : Set (Fin m → ℝ) :=
  {lam | ∃ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z ∧
    ∃ i : Fin d, z i = 0}

theorem mem_algDiscriminant_iff {d m : ℕ} {F : ParamPolyField d m} {n : ℕ} {lam : Fin m → ℝ} :
    lam ∈ algDiscriminant F n ↔
      ∃ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z ∧
        LinearMap.det (fderiv ℝ (infTangentialField (specializeParam F lam) n) z :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := Iff.rfl

theorem mem_radDiscriminant_iff {d m : ℕ} {F : ParamPolyField d m} {n : ℕ} {lam : Fin m → ℝ} :
    lam ∈ radDiscriminant F n ↔
      ∃ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z ∧
        radialEigenvalue (specializeParam F lam) n z = 0 := Iff.rfl

theorem mem_stabDiscriminant_iff {d m : ℕ} {F : ParamPolyField d m} {n : ℕ} {lam : Fin m → ℝ} :
    lam ∈ stabDiscriminant F n ↔
      ∃ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z ∧
        ∃ μ : ℂ, Polynomial.aeval μ
          (fderiv ℝ (infTangentialField (specializeParam F lam) n) z :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0 ∧
          μ.re = 0 := Iff.rfl

theorem mem_degDiscriminant_iff {d m : ℕ} {F : ParamPolyField d m} {n : ℕ} {lam : Fin m → ℝ} :
    lam ∈ degDiscriminant F n ↔
      ∀ z : EuclideanSpace ℝ (Fin d),
        evalPolyField (homogTerm (specializeParam F lam) n) z = 0 := Iff.rfl

theorem mem_posDiscriminant_iff {d m : ℕ} {F : ParamPolyField d m} {n : ℕ} {lam : Fin m → ℝ} :
    lam ∈ posDiscriminant F n ↔
      ∃ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z ∧
        ∃ i : Fin d, z i = 0 := Iff.rfl

/-- Characterization: `λ ∉ X_S` iff every equilibrium at infinity of `f(·, λ)` is hyperbolic. -/
theorem not_mem_stabDiscriminant_iff {d m : ℕ} {F : ParamPolyField d m} {n : ℕ} {lam : Fin m → ℝ} :
    lam ∉ stabDiscriminant F n ↔
      ∀ z : EuclideanSpace ℝ (Fin d), IsEquilibriumAtInf (specializeParam F lam) n z →
        IsHyperbolicAtInf (specializeParam F lam) n z := by
  simp only [mem_stabDiscriminant_iff, isHyperbolicAtInf_iff]
  push Not
  constructor
  · intro h z hz
    exact ⟨hz, fun μ hμ ↦ h z hz μ hμ⟩
  · intro h z hz μ hμ
    exact (h z hz).2 μ hμ

/-- Characterization of `X_D` when `deg_x f ≤ n` and `0 < n`: `λ ∈ X_D` iff `deg_x f(·, λ) < n`. -/
theorem mem_degDiscriminant_iff_polyFieldDeg_lt {d m : ℕ} {F : ParamPolyField d m} {n : ℕ}
    (hn : 0 < n) {lam : Fin m → ℝ} (hle : polyFieldDeg (specializeParam F lam) ≤ n) :
    lam ∈ degDiscriminant F n ↔ polyFieldDeg (specializeParam F lam) < n := by
  rw [mem_degDiscriminant_iff, evalPolyField_eq_zero_iff]
  constructor
  · intro h0
    by_contra hlt
    have heq : polyFieldDeg (specializeParam F lam) = n := le_antisymm hle (not_lt.mp hlt)
    exact homogTerm_top_ne_zero_of_polyFieldDeg_eq hn heq h0
  · intro hlt
    exact homogTerm_eq_zero_of_lt le_rfl hlt

/-- **Inclusion `X_R ⊆ X_A`**: a vanishing radial eigenvalue puts `z` in `ker(J_z g̃(z))`. -/
theorem radDiscriminant_subset_algDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) :
    radDiscriminant F n ⊆ algDiscriminant F n := by
  rintro lam hlam
  rcases mem_radDiscriminant_iff.mp hlam with ⟨z, hz, hμ⟩
  exact mem_algDiscriminant_iff.mpr
    ⟨z, hz, det_fderiv_infTangentialField_eq_zero_of_radialEigenvalue_zero hz hμ⟩

/-- **Inclusion `X_A ⊆ X_S`**: zero determinant yields the eigenvalue `μ = 0` with `Re(μ) = 0`. -/
theorem algDiscriminant_subset_stabDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) :
    algDiscriminant F n ⊆ stabDiscriminant F n := by
  rintro lam hlam
  rcases mem_algDiscriminant_iff.mp hlam with ⟨z, hz, hdet⟩
  exact mem_stabDiscriminant_iff.mpr
    ⟨z, hz, 0, aeval_zero_charpoly_of_det_eq_zero hdet, Complex.zero_re⟩

/-- **Inclusion `X_D ⊆ X_A`** for `d ≥ 1`: when `f_n ≡ 0`, `g̃ ≡ 0` and `det(J_z g̃) = 0` on
the nonempty unit sphere `S^{d-1}`. -/
theorem degDiscriminant_subset_algDiscriminant {d m : ℕ} (hd : 1 ≤ d) (F : ParamPolyField d m)
    (n : ℕ) : degDiscriminant F n ⊆ algDiscriminant F n := by
  intro lam hlam
  rw [mem_degDiscriminant_iff] at hlam
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hinf0 : infTangentialField (specializeParam F lam) n = 0 := by
    ext z
    simp only [infTangentialField_apply, hlam z, ODE.sphereProject_zero_right, Pi.zero_apply]
  have hfderiv0 : fderiv ℝ (infTangentialField (specializeParam F lam) n) e₀ = 0 := by
    rw [hinf0]
    simp
  refine mem_algDiscriminant_iff.mpr
    ⟨e₀, (isEquilibriumAtInf_iff _ _ _).mpr ⟨he₀_norm, by simp [hinf0]⟩, ?_⟩
  simp [hfderiv0]
  omega

end Discriminants

/-! ### Solutions, Blow-Up, Grow-Up, Positive Orthant, and `t_max` -/

section SolutionsAndBlowup

/-- `x` solves `ẋ = f(x)` within `s ⊆ ℝ`. -/
def IsSolutionOn {d : ℕ} (f : PolyField d) (x : ℝ → EuclideanSpace ℝ (Fin d)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (evalPolyField f (x t)) s t

theorem isSolutionOn_iff {d : ℕ} (f : PolyField d) (x : ℝ → EuclideanSpace ℝ (Fin d))
    (s : Set ℝ) :
    IsSolutionOn f x s ↔ ∀ t ∈ s, HasDerivWithinAt x (evalPolyField f (x t)) s t := Iff.rfl

/-- Trajectory starting at `x₀` blows up in finite time `t* > 0`. -/
def HasFiniteTimeBlowup {d : ℕ} (f : PolyField d) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
    x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧ Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop

theorem hasFiniteTimeBlowup_iff {d : ℕ} (f : PolyField d) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFiniteTimeBlowup f x₀ ↔
      ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
        x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧
          Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop := Iff.rfl

/-- The system `ẋ = f(x)` admits at least one initial condition whose trajectory blows up in
finite time. -/
def SystemHasBlowup {d : ℕ} (f : PolyField d) : Prop :=
  ∃ x₀ : EuclideanSpace ℝ (Fin d), HasFiniteTimeBlowup f x₀

theorem systemHasBlowup_iff {d : ℕ} (f : PolyField d) :
    SystemHasBlowup f ↔ ∃ x₀ : EuclideanSpace ℝ (Fin d), HasFiniteTimeBlowup f x₀ := Iff.rfl

/-- A trajectory `x` on `[t₀, ∞)` exhibits grow-up (`‖x(t)‖ → +∞` as `t → +∞`). -/
def HasGrowUp {d : ℕ} (f : PolyField d) (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSolutionOn f x (Ici t₀) ∧ Tendsto (fun t ↦ ‖x t‖) atTop atTop

theorem hasGrowUp_iff {d : ℕ} (f : PolyField d) (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    HasGrowUp f t₀ x ↔ IsSolutionOn f x (Ici t₀) ∧ Tendsto (fun t ↦ ‖x t‖) atTop atTop :=
  Iff.rfl

/-- The open positive orthant `{x ∈ ℝ^d | ∀ i, 0 < x_i}`. -/
def PositiveOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, 0 < x i}

@[simp]
theorem mem_positiveOrthant_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ PositiveOrthant d ↔ ∀ i : Fin d, 0 < x i := Iff.rfl

/-- Trajectory starting at `x₀ ∈ (0, ∞)^d` stays in `(0, ∞)^d` and blows up in finite time. -/
def HasPositiveOrthantBlowup {d : ℕ} (f : PolyField d) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  x₀ ∈ PositiveOrthant d ∧
    ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧
        (∀ t ∈ Ico 0 tStar, x t ∈ PositiveOrthant d) ∧
        Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop

theorem hasPositiveOrthantBlowup_iff {d : ℕ} (f : PolyField d)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasPositiveOrthantBlowup f x₀ ↔
      x₀ ∈ PositiveOrthant d ∧
        ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
          x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧
            (∀ t ∈ Ico 0 tStar, x t ∈ PositiveOrthant d) ∧
            Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop := Iff.rfl

/-- The system admits at least one positive-orthant trajectory blowing up in finite time. -/
def SystemHasPositiveOrthantBlowup {d : ℕ} (f : PolyField d) : Prop :=
  ∃ x₀ : EuclideanSpace ℝ (Fin d), HasPositiveOrthantBlowup f x₀

theorem systemHasPositiveOrthantBlowup_iff {d : ℕ} (f : PolyField d) :
    SystemHasPositiveOrthantBlowup f ↔
      ∃ x₀ : EuclideanSpace ℝ (Fin d), HasPositiveOrthantBlowup f x₀ := Iff.rfl

theorem systemHasBlowup_of_systemHasPositiveOrthantBlowup {d : ℕ} {f : PolyField d}
    (h : SystemHasPositiveOrthantBlowup f) : SystemHasBlowup f := by
  rcases h with ⟨x₀, _, tStar, htStar, x, hx0, hsol, _, hblow⟩
  exact ⟨x₀, tStar, htStar, x, hx0, hsol, hblow⟩

/-- Autonomous time shift: any solution on `[a, b)` with `a < b` blowing up as `t ↑ b` yields a
finite-time blow-up starting at `x a` with blow-up time `b - a`. -/
theorem hasFiniteTimeBlowup_of_Ico {d : ℕ} {f : PolyField d} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a < b) (hsol : IsSolutionOn f x (Ico a b))
    (hblow : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] b) atTop) :
    HasFiniteTimeBlowup f (x a) := by
  refine ⟨b - a, sub_pos.mpr hab, fun t ↦ x (t + a), by simp, ?_, ?_⟩
  · intro t ht
    have hta : t + a ∈ Ico a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := hsol (t + a) hta
    have hshift : HasDerivWithinAt (fun s ↦ s + a) 1 (Ico 0 (b - a)) t :=
      ((hasDerivAt_id t).add_const a).hasDerivWithinAt
    have hmaps : MapsTo (fun s ↦ s + a) (Ico 0 (b - a)) (Ico a b) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcomp := hd.scomp t hshift hmaps
    simpa only [Function.comp_def, one_smul] using hcomp
  · have htend : Tendsto (fun t ↦ t + a) (𝓝[<] (b - a)) (𝓝[<] b) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (b - a)) (𝓝 (b - a)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa [sub_add_cancel] using hid.add_const a
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t < b - a := ht
        have hlt : t + a < b := by linarith
        exact hlt
    exact hblow.comp htend

/-- Extended-real `t_max` integral `∫₀^∞ (√(1 + ‖T⁻¹(z(τ))‖^2))^{1 - n} dτ` (`eq:tmax`) along a
compactified trajectory `z : ℝ → ℝ^d`, returning `ℝ≥0∞` so divergent integrals equal `⊤`. -/
noncomputable def tmaxIntegral {d : ℕ} (n : ℕ) (z : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ τ in Ioi (0 : ℝ),
    ENNReal.ofReal (ODE.poincareFactor (ODE.poincareInv (z τ)) ^ (1 - (n : ℤ)))

theorem tmaxIntegral_def {d : ℕ} (n : ℕ) (z : ℝ → EuclideanSpace ℝ (Fin d)) :
    tmaxIntegral n z = ∫⁻ τ in Ioi (0 : ℝ),
      ENNReal.ofReal (ODE.poincareFactor (ODE.poincareInv (z τ)) ^ (1 - (n : ℤ))) := (rfl)

/-- For linear systems (`n = 1`), the `t_max` integrand is identically `1` and `t_max = ∞`. -/
theorem tmaxIntegral_one_eq_top {d : ℕ} (z : ℝ → EuclideanSpace ℝ (Fin d)) :
    tmaxIntegral 1 z = ⊤ := by
  simp only [tmaxIntegral_def, Nat.cast_one, sub_self, zpow_zero, ENNReal.ofReal_one,
    setLIntegral_one, Real.volume_Ioi]

/-- Equivalence with `poincareRad (poincareInv z) ^ (n - 1)` when `1 ≤ n`. -/
theorem poincareFactor_poincareInv_zpow_eq_rad {d : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℝ (Fin d)) :
    ODE.poincareFactor (ODE.poincareInv z) ^ (1 - (n : ℤ)) =
      ODE.poincareRad (ODE.poincareInv z) ^ (n - 1) := by
  have heq : (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) := by omega
  rw [heq, zpow_neg, zpow_natCast, ODE.poincareRad_apply, inv_pow]

end SolutionsAndBlowup

end Papers.arxiv_2607_14269
