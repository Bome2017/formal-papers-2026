module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, "Geometric bulk conductances
   in even dimensions", arXiv:2610.16208 (v1), https://arxiv.org/abs/2610.16208. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.InnerProductSpace.Orientation
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Geometry.Convex.FullSimplex

/-!
# Core definitions for geometric bulk conductances in even dimensions

This module defines the lattice Hilbert space, short-range projectors, operator wedge product,
geometric Kubo formula, transversality, mollified intersection numbers, lattice cochains,
Japanese brackets, pairing `τ_P`, coboundary `δ`, and affine simplex integration from Sections 1–3
of Alexis Drouot, *Geometric bulk conductances in even dimensions* (`arXiv:2610.16208v1`).

## Main declarations

* `Papers.«arxiv-2610.16208».zToEuc`, `jBracketReal`, `jBracket`
* `Papers.«arxiv-2610.16208».LatticeHilbert`, `opKernel`, `indicatorOp`, `opWedge`,
  `IsShortRangeProjector`, `geometricKubo`
* `Papers.«arxiv-2610.16208».psiU`, `IsTransverse`, `halfSpace`, `halfSpaceFamily`
* `Papers.«arxiv-2610.16208».IsRadialMollifier`, `canonicalMollifier`, `smoothedIndicator`,
  `smoothedMap`, `smoothedJacobian`, `intersectionNumberWith`, `intersectionNumber`
* `Papers.«arxiv-2610.16208».Cochain`, `IsAlternating`, `cochainDiam`, `IsControlled`,
  `piKernel`, `tauP`, `coboundary`, `vecG`, `cochainPhi`
* `Papers.«arxiv-2610.16208».stdVolumeForm`, `simplexAffine`, `simplexIntegralReal`,
  `simplexIntegral`

## Source correspondence

* `cochain_note.tex:213-227`: short-range projector, geometric Kubo formula `c_U(P)`, half-spaces
* `cochain_note.tex:231-236` (`\label{def:transverse}`): `IsTransverse`
* `cochain_note.tex:242-251` (`\label{def:X}`): `IsRadialMollifier`, `smoothedIndicator`,
  `smoothedMap`, `smoothedJacobian`, `intersectionNumber`
* `cochain_note.tex:399-415`: Japanese bracket, algebra wedge product
* `cochain_note.tex:425-442` (`\label{def:cochain}`, `\label{eq:tauP}`): `Cochain`,
  `IsAlternating`, `IsControlled`, `piKernel`, `tauP`
* `cochain_note.tex:478-483` (`\label{lem:cochain}`, `\label{eq:phiU}`): `vecG`, `cochainPhi`
* `cochain_note.tex:533-536` (`\label{eq:coboundary}`): `coboundary`
* `cochain_note.tex:583-589`: `simplexAffine`, `simplexIntegralReal`, `simplexIntegral`
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Convolution RealInnerProductSpace

namespace Papers.arxiv_2610_16208

/-! ### Euclidean lattice embedding and Japanese brackets -/

/-- Embed a lattice vector `x : Fin d → ℤ` into Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
def zToEuc (d : ℕ) (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

@[simp]
theorem zToEuc_apply (d : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    zToEuc d x i = (x i : ℝ) := (rfl)

@[simp]
theorem zToEuc_zero (d : ℕ) : zToEuc d 0 = 0 := by
  ext i; simp

@[simp]
theorem zToEuc_add (d : ℕ) (x y : Fin d → ℤ) :
    zToEuc d (x + y) = zToEuc d x + zToEuc d y := by
  ext i; simp

@[simp]
theorem zToEuc_sub (d : ℕ) (x y : Fin d → ℤ) :
    zToEuc d (x - y) = zToEuc d x - zToEuc d y := by
  ext i; simp

@[simp]
theorem zToEuc_neg (d : ℕ) (x : Fin d → ℤ) :
    zToEuc d (-x) = -zToEuc d x := by
  ext i; simp

/-- The real Japanese bracket `⟨r⟩ = √(1 + r²)`. -/
def jBracketReal (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2)

theorem jBracketReal_def (r : ℝ) : jBracketReal r = Real.sqrt (1 + r ^ 2) := (rfl)

/-- The Japanese bracket `⟨x⟩ = √(1 + ‖x‖²)` on a normed group. -/
def jBracket {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ :=
  jBracketReal ‖x‖

theorem jBracket_def {E : Type*} [NormedAddCommGroup E] (x : E) :
    jBracket x = Real.sqrt (1 + ‖x‖ ^ 2) := (rfl)

theorem one_le_jBracketReal (r : ℝ) : 1 ≤ jBracketReal r := by
  rw [jBracketReal_def]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg r])

theorem jBracketReal_pos (r : ℝ) : 0 < jBracketReal r :=
  lt_of_lt_of_le zero_lt_one (one_le_jBracketReal r)

theorem one_le_jBracket {E : Type*} [NormedAddCommGroup E] (x : E) : 1 ≤ jBracket x :=
  one_le_jBracketReal ‖x‖

theorem jBracket_pos {E : Type*} [NormedAddCommGroup E] (x : E) : 0 < jBracket x :=
  jBracketReal_pos ‖x‖

theorem jBracketReal_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    jBracketReal r ≤ jBracketReal s := by
  rw [jBracketReal_def, jBracketReal_def]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem abs_le_jBracketReal (r : ℝ) : |r| ≤ jBracketReal r := by
  rw [jBracketReal_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem norm_le_jBracket {E : Type*} [NormedAddCommGroup E] (x : E) : ‖x‖ ≤ jBracket x := by
  simpa only [jBracket, abs_of_nonneg (norm_nonneg x)] using abs_le_jBracketReal ‖x‖

/-- Peetre's inequality: `⟨x⟩ ≤ √2 ⟨x - y⟩ ⟨y⟩`. -/
theorem jBracket_le_sqrt_two_mul {E : Type*} [NormedAddCommGroup E] (x y : E) :
    jBracket x ≤ Real.sqrt 2 * jBracket (x - y) * jBracket y := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
  have h1 : 1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖x - y‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
    have hsq : ‖x‖ ^ 2 ≤ (‖x - y‖ + ‖y‖) ^ 2 := by
      gcongr
    have h2ab : 2 * ‖x - y‖ * ‖y‖ ≤ ‖x - y‖ ^ 2 + ‖y‖ ^ 2 := by
      linarith [sq_nonneg (‖x - y‖ - ‖y‖)]
    nlinarith [sq_nonneg ‖x - y‖, sq_nonneg ‖y‖]
  calc jBracket x = Real.sqrt (1 + ‖x‖ ^ 2) := jBracket_def x
    _ ≤ Real.sqrt (2 * (1 + ‖x - y‖ ^ 2) * (1 + ‖y‖ ^ 2)) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 2 * jBracket (x - y) * jBracket y := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
        jBracket_def (x - y), jBracket_def y]

/-! ### Lattice Hilbert space, short-range projectors, and geometric Kubo formula -/

/-- The lattice Hilbert space `ℓ²(ℤ^d, ℂ^m)`. -/
abbrev LatticeHilbert (d m : ℕ) : Type :=
  lp (fun _ : Fin d → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2

/-- The `(x, y)` matrix-block kernel `T(x, y) : ℂ^m →L[ℂ] ℂ^m` of an operator `T` on
`LatticeHilbert d m`. -/
def opKernel {d m : ℕ} (T : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x y : Fin d → ℤ) : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2 x) ∘L T ∘L
    (lp.singleContinuousLinearMap ℂ (fun _ : Fin d → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2 y)

theorem opKernel_def {d m : ℕ} (T : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x y : Fin d → ℤ) :
    opKernel T x y =
      (lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2 x) ∘L T ∘L
        (lp.singleContinuousLinearMap ℂ (fun _ : Fin d → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2 y) :=
  (rfl)

@[simp]
theorem opKernel_apply {d m : ℕ} (T : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x y : Fin d → ℤ) (v : EuclideanSpace ℂ (Fin m)) :
    opKernel T x y v = T (lp.single 2 y v) x := (rfl)

@[simp]
theorem opKernel_add {d m : ℕ} (S T : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x y : Fin d → ℤ) :
    opKernel (S + T) x y = opKernel S x y + opKernel T x y := by
  ext v a; simp

@[simp]
theorem opKernel_sub {d m : ℕ} (S T : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x y : Fin d → ℤ) :
    opKernel (S - T) x y = opKernel S x y - opKernel T x y := by
  ext v a; simp

@[simp]
theorem opKernel_smul {d m : ℕ} (c : ℂ) (T : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x y : Fin d → ℤ) :
    opKernel (c • T) x y = c • opKernel T x y := by
  ext v a; simp

/-- Multiplication operator by the indicator function of `S ⊆ ℝ^d` on `LatticeHilbert d m`. -/
def indicatorOp (d m : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    LatticeHilbert d m →L[ℂ] LatticeHilbert d m := by
  classical
  exact lp.mapCLM 2 (fun x : Fin d → ℤ ↦
    if zToEuc d x ∈ S then ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) else 0)
    zero_le_one (fun x ↦ by
      split_ifs
      · exact ContinuousLinearMap.norm_id_le
      · simp)

@[simp]
theorem indicatorOp_apply {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : LatticeHilbert d m) (x : Fin d → ℤ) :
    indicatorOp d m S u x =
      by classical exact if zToEuc d x ∈ S then u x else 0 := by
  classical
  let T : ∀ _ : Fin d → ℤ, EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    fun y ↦ if zToEuc d y ∈ S then ContinuousLinearMap.id ℂ _ else 0
  have h := congrArg (fun f : LatticeHilbert d m →L[ℂ] EuclideanSpace ℂ (Fin m) ↦ f u)
    (lp.evalCLM_comp_mapCLM (p := 2) T zero_le_one (fun y ↦ by
      dsimp only [T]
      split_ifs
      · exact ContinuousLinearMap.norm_id_le
      · simp) x)
  change (lp.evalCLM ℂ _ 2 x ∘L lp.mapCLM 2 T zero_le_one _) u = T x (u x) at h
  rw [show indicatorOp d m S u x = (lp.evalCLM ℂ _ 2 x ∘L indicatorOp d m S) u from rfl]
  dsimp only [indicatorOp] at h ⊢
  rw [h]
  dsimp only [T]
  split_ifs <;> rfl

/-- Operator commutator `[A, B] = A ∘L B - B ∘L A`. -/
def opComm {𝕜 H : Type*} [Ring 𝕜] [NormedAddCommGroup H] [Module 𝕜 H]
    (A B : H →L[𝕜] H) : H →L[𝕜] H :=
  A ∘L B - B ∘L A

theorem opComm_def {𝕜 H : Type*} [Ring 𝕜] [NormedAddCommGroup H] [Module 𝕜 H]
    (A B : H →L[𝕜] H) : opComm A B = A ∘L B - B ∘L A := (rfl)

/-- Antisymmetrized algebra product `A₀ ∧ ⋯ ∧ A_{d-1} = (d!)⁻¹ ∑_{σ ∈ S_d} sgn(σ) ∏ᵢ A_{σ(i)}`.
-/
def opWedge {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {d : ℕ} (A : Fin d → (H →L[𝕜] H)) : H →L[𝕜] H :=
  ((Nat.factorial d : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin d),
    ((Equiv.Perm.sign σ : ℤ) : 𝕜) • (List.ofFn (fun i : Fin d ↦ A (σ i))).prod

theorem opWedge_def {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {d : ℕ} (A : Fin d → (H →L[𝕜] H)) :
    opWedge A = ((Nat.factorial d : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : 𝕜) • (List.ofFn (fun i : Fin d ↦ A (σ i))).prod :=
  (rfl)

/-- A bounded operator `P` on `LatticeHilbert d m` is a short-range projector if `P² = P` and its
matrix-block kernel `P(x, y)` decays super-polynomially in `⟨x - y⟩`. -/
def IsShortRangeProjector {d m : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m) : Prop :=
  P ∘L P = P ∧
    ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x y : Fin d → ℤ,
      ‖opKernel P x y‖ ≤ C * (jBracket (zToEuc d (x - y))) ^ (-(N : ℝ))

theorem isShortRangeProjector_iff {d m : ℕ}
    (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m) :
    IsShortRangeProjector P ↔ P ∘L P = P ∧
      ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x y : Fin d → ℤ,
        ‖opKernel P x y‖ ≤ C * (jBracket (zToEuc d (x - y))) ^ (-(N : ℝ)) :=
  Iff.rfl

/-- The geometric Kubo formula `c_U(P) = Tr(P [P, 1_{U₁}] ∧ ⋯ ∧ [P, 1_{U_d}])`. -/
def geometricKubo {d m : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) : ℂ :=
  (P ∘L opWedge (fun j ↦ opComm P (indicatorOp d m (U j)))).operatorTrace

theorem geometricKubo_def {d m : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) :
    geometricKubo P U =
      (P ∘L opWedge (fun j ↦ opComm P (indicatorOp d m (U j)))).operatorTrace :=
  (rfl)

/-! ### Transversality, mollifiers, and intersection numbers -/

/-- The coordinate half-space `H_j = {x ∈ ℝ^d | x_j > 0}`. -/
def halfSpace (d : ℕ) (j : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < x j}

@[simp]
theorem mem_halfSpace {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ halfSpace d j ↔ 0 < x j := Iff.rfl

/-- The standard family of coordinate half-spaces `H = (H₁, ..., H_d)`. -/
def halfSpaceFamily (d : ℕ) : Fin d → Set (EuclideanSpace ℝ (Fin d)) :=
  halfSpace d

@[simp]
theorem halfSpaceFamily_apply (d : ℕ) (j : Fin d) :
    halfSpaceFamily d j = halfSpace d j := (rfl)

/-- The extended transversality function `Ψ_U(x) = 1 + ∑_j d(x, ∂U_j)` in `ℝ≥0∞`, avoiding the
`infDist x ∅ = 0` totalization when `frontier (U j) = ∅`. -/
def psiU {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  1 + ∑ j : Fin d, Metric.infEDist x (frontier (U j))

theorem psiU_def {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    psiU U x = 1 + ∑ j : Fin d, Metric.infEDist x (frontier (U j)) := (rfl)

/-- A family `U = (U₁, ..., U_d)` of subsets of `ℝ^d` is transverse if each `U_j` is open and
for some `c ∈ (0, 1)`, `Ψ_U(x) ≥ |x|^c` for all `|x| ≥ c⁻¹`. -/
def IsTransverse {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ j, IsOpen (U j)) ∧
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin d), c⁻¹ ≤ ‖x‖ → ENNReal.ofReal (‖x‖ ^ c) ≤ psiU U x

theorem isTransverse_iff {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) :
    IsTransverse U ↔ (∀ j, IsOpen (U j)) ∧
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ x : EuclideanSpace ℝ (Fin d), c⁻¹ ≤ ‖x‖ → ENNReal.ofReal (‖x‖ ^ c) ≤ psiU U x :=
  Iff.rfl

/-- A function `η : ℝ^d → ℝ` is a radial, nonnegative, smooth mollifier supported in `B(0, 1)`
with unit integral. -/
def IsRadialMollifier {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 1 ∧
    (∀ x y, ‖x‖ = ‖y‖ → η x = η y) ∧ (∀ x, 0 ≤ η x) ∧ ∫ x, η x = 1

theorem isRadialMollifier_iff {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsRadialMollifier η ↔
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 1 ∧
        (∀ x y, ‖x‖ = ‖y‖ → η x = η y) ∧ (∀ x, 0 ≤ η x) ∧ ∫ x, η x = 1 :=
  Iff.rfl

/-- Unnormalized concrete radial bump supported in `B(0, 1/2)`. -/
def canonicalRadialUnnorm (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.smoothTransition (2 - 4 * ‖x‖)

theorem canonicalRadialUnnorm_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    canonicalRadialUnnorm d x = Real.smoothTransition (2 - 4 * ‖x‖) := (rfl)

/-- Canonical radial mollifier on `EuclideanSpace ℝ (Fin d)` supported in `B(0, 1)`. -/
def canonicalMollifier (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ y : EuclideanSpace ℝ (Fin d), canonicalRadialUnnorm d y)⁻¹ * canonicalRadialUnnorm d x

theorem canonicalMollifier_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    canonicalMollifier d x =
      (∫ y : EuclideanSpace ℝ (Fin d), canonicalRadialUnnorm d y)⁻¹ * canonicalRadialUnnorm d x :=
  (rfl)

/-- Smoothed indicator `f_j = 1_{U_j} * η` on `EuclideanSpace ℝ (Fin d)`. -/
def smoothedIndicator {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) → ℝ := by
  classical
  exact (S.indicator (fun _ ↦ (1 : ℝ))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η

theorem smoothedIndicator_def {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    smoothedIndicator η S = by
      classical
      exact (S.indicator (fun _ ↦ (1 : ℝ))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η :=
  (rfl)

/-- Smoothed map `F_U = (f₁, ..., f_d) : ℝ^d → ℝ^d`. -/
def smoothedMap {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ smoothedIndicator η (U j) x)

@[simp]
theorem smoothedMap_apply {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    smoothedMap η U x j = smoothedIndicator η (U j) x := (rfl)

/-- Jacobian determinant `J_U(x) = det(DF_U(x))`. -/
def smoothedJacobian {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.det (fderiv ℝ (smoothedMap η U) x).toLinearMap

theorem smoothedJacobian_def {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedJacobian η U x = LinearMap.det (fderiv ℝ (smoothedMap η U) x).toLinearMap := (rfl)

/-- The intersection number `X_U = ∫_{ℝ^d} J_U(x) dx` relative to a mollifier `η`. -/
def intersectionNumberWith {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), smoothedJacobian η U x

theorem intersectionNumberWith_def {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) :
    intersectionNumberWith η U = ∫ x : EuclideanSpace ℝ (Fin d), smoothedJacobian η U x := (rfl)

/-- The canonical intersection number `X_U` computed using `canonicalMollifier d`. -/
def intersectionNumber {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  intersectionNumberWith (canonicalMollifier d) U

theorem intersectionNumber_def {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) :
    intersectionNumber U = intersectionNumberWith (canonicalMollifier d) U := (rfl)

/-! ### Cochains, diameter, controlled decay, pairing `τ_P`, and coboundary `δ` -/

/-- A lattice `k`-cochain `φ : (ℤ^d)^{k+1} → ℂ`. -/
abbrev Cochain (d k : ℕ) : Type :=
  (Fin (k + 1) → (Fin d → ℤ)) → ℂ

/-- A `k`-cochain is alternating if permuting its arguments multiplies by `sgn(π)`. -/
def IsAlternating {d k : ℕ} (φ : Cochain d k) : Prop :=
  ∀ (x : Fin (k + 1) → (Fin d → ℤ)) (π : Equiv.Perm (Fin (k + 1))),
    φ (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * φ x

theorem isAlternating_iff {d k : ℕ} (φ : Cochain d k) :
    IsAlternating φ ↔
      ∀ (x : Fin (k + 1) → (Fin d → ℤ)) (π : Equiv.Perm (Fin (k + 1))),
        φ (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * φ x :=
  Iff.rfl

/-- Diameter `diam x = max_{i,j} |x_i - x_j|` of a vertex tuple `x : (ℤ^d)^{k+1}`. -/
def cochainDiam {d k : ℕ} (x : Fin (k + 1) → (Fin d → ℤ)) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun p : Fin (k + 1) × Fin (k + 1) ↦ ‖zToEuc d (x p.1 - x p.2)‖)

theorem cochainDiam_def {d k : ℕ} (x : Fin (k + 1) → (Fin d → ℤ)) :
    cochainDiam x = Finset.sup' Finset.univ Finset.univ_nonempty
      (fun p : Fin (k + 1) × Fin (k + 1) ↦ ‖zToEuc d (x p.1 - x p.2)‖) := (rfl)

theorem cochainDiam_nonneg {d k : ℕ} (x : Fin (k + 1) → (Fin d → ℤ)) :
    0 ≤ cochainDiam x := by
  have h : (0 : ℝ) ≤ ‖zToEuc d (x 0 - x 0)‖ := norm_nonneg _
  exact h.trans (Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) ↦
    ‖zToEuc d (x p.1 - x p.2)‖) (Finset.mem_univ (0, 0)))

theorem norm_sub_le_cochainDiam {d k : ℕ} (x : Fin (k + 1) → (Fin d → ℤ)) (i j : Fin (k + 1)) :
    ‖zToEuc d (x i - x j)‖ ≤ cochainDiam x :=
  Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) ↦ ‖zToEuc d (x p.1 - x p.2)‖)
    (Finset.mem_univ (i, j))

theorem cochainDiam_le_iff {d k : ℕ} {x : Fin (k + 1) → (Fin d → ℤ)} {r : ℝ} :
    cochainDiam x ≤ r ↔ ∀ i j : Fin (k + 1), ‖zToEuc d (x i - x j)‖ ≤ r := by
  rw [cochainDiam_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- A `k`-cochain `φ` is controlled if `∃ C, M ≥ 1` with `|φ(x)| ≤ C ⟨diam x⟩^M ⟨x_0⟩^{-(d+1)}`. -/
def IsControlled {d k : ℕ} (φ : Cochain d k) : Prop :=
  ∃ C M : ℝ, 1 ≤ C ∧ 1 ≤ M ∧
    ∀ x : Fin (k + 1) → (Fin d → ℤ),
      ‖φ x‖ ≤ C * (jBracketReal (cochainDiam x)) ^ M *
        (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1))

theorem isControlled_iff {d k : ℕ} (φ : Cochain d k) :
    IsControlled φ ↔ ∃ C M : ℝ, 1 ≤ C ∧ 1 ≤ M ∧
      ∀ x : Fin (k + 1) → (Fin d → ℤ),
        ‖φ x‖ ≤ C * (jBracketReal (cochainDiam x)) ^ M *
          (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) :=
  Iff.rfl

/-- The kernel cycle `Π_P(x) = tr(P(x_0, x_1) P(x_1, x_2) ⋯ P(x_k, x_0))`. -/
def piKernel {d m k : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x : Fin (k + 1) → (Fin d → ℤ)) : ℂ :=
  LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m))
    ((List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (x i) (x (i + 1)))).prod.toLinearMap)

theorem piKernel_def {d m k : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x : Fin (k + 1) → (Fin d → ℤ)) :
    piKernel P x = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m))
      ((List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (x i) (x (i + 1)))).prod.toLinearMap) :=
  (rfl)

/-- The pairing `τ_P(φ) = ∑_{x ∈ (ℤ^d)^{k+1}} φ(x) * Π_P(x)`. -/
def tauP {d m k : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (φ : Cochain d k) : ℂ :=
  ∑' x : Fin (k + 1) → (Fin d → ℤ), φ x * piKernel P x

theorem tauP_def {d m k : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (φ : Cochain d k) :
    tauP P φ = ∑' x : Fin (k + 1) → (Fin d → ℤ), φ x * piKernel P x := (rfl)

/-- The coboundary `(δ φ)(x_0, ..., x_{k+1}) = ∑_i (-1)^i φ(x_0, ..., \hat{x}_i, ..., x_{k+1})`.
-/
def coboundary {d k : ℕ} (φ : Cochain d k) : Cochain d (k + 1) :=
  fun x ↦ ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (x ∘ i.succAbove)

@[simp]
theorem coboundary_apply {d k : ℕ} (φ : Cochain d k) (x : Fin (k + 2) → (Fin d → ℤ)) :
    coboundary φ x = ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (x ∘ i.succAbove) := (rfl)

/-- The indicator vector `G_U(x) = (1_{U₁}(x), ..., 1_{U_d}(x)) : ℝ^d` at a lattice point `x`. -/
def vecG {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact WithLp.toLp 2 (fun j ↦ if zToEuc d x ∈ U j then (1 : ℝ) else 0)

@[simp]
theorem vecG_apply {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin d → ℤ) (j : Fin d) :
    vecG U x j = by classical exact if zToEuc d x ∈ U j then (1 : ℝ) else 0 := (rfl)

/-- The alternating `d`-cochain
`φ_U(x_0, ..., x_d) = (d!)⁻¹ det[G_U(x₁) - G_U(x₀), ..., G_U(x_d) - G_U(x₀)]`. -/
def cochainPhi {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) : Cochain d d :=
  fun x ↦ (((Nat.factorial d : ℝ)⁻¹ *
    Matrix.det (fun i j : Fin d ↦ (vecG U (x j.succ) - vecG U (x 0)) i)) : ℂ)

@[simp]
theorem cochainPhi_apply {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (x : Fin (d + 1) → (Fin d → ℤ)) :
    cochainPhi U x = (((Nat.factorial d : ℝ)⁻¹ *
      Matrix.det (fun i j : Fin d ↦ (vecG U (x j.succ) - vecG U (x 0)) i)) : ℂ) :=
  (rfl)

/-! ### Standard volume form and affine simplex integration -/

/-- The standard Euclidean volume form `ω` on `EuclideanSpace ℝ (Fin d)`. -/
def stdVolumeForm (d : ℕ) :
    EuclideanSpace ℝ (Fin d) [⋀^Fin d]→L[ℝ] ℝ :=
  @Orientation.volumeFormL (EuclideanSpace ℝ (Fin d)) _ _ d ⟨finrank_euclideanSpace_fin⟩
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation

theorem stdVolumeForm_def (d : ℕ) :
    stdVolumeForm d =
      @Orientation.volumeFormL (EuclideanSpace ℝ (Fin d)) _ _ d ⟨finrank_euclideanSpace_fin⟩
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation := (rfl)

@[simp]
theorem stdVolumeForm_apply_basis (d : ℕ) :
    stdVolumeForm d (EuclideanSpace.basisFun (Fin d) ℝ) = 1 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  exact @Orientation.volumeFormL_apply_orthonormal (EuclideanSpace ℝ (Fin d)) _ _ d
    ⟨finrank_euclideanSpace_fin⟩ b.toBasis.orientation b rfl

/-- The affine simplex parametrization `σ_y(t) = y_0 + ∑_{j} t_j (y_{j+1} - y_0)` on `ℝ^k → ℝ^d`.
-/
def simplexAffine {d k : ℕ} (y : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin k) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (∑ j : Fin k, (EuclideanSpace.proj j).smulRight (y j.succ - y 0)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin k)) (y 0)

@[simp]
theorem simplexAffine_apply {d k : ℕ} (y : Fin (k + 1) → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin k)) :
    simplexAffine y t = y 0 + ∑ j : Fin k, t j • (y j.succ - y 0) := by
  simp only [simplexAffine, ContinuousAffineMap.add_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
    Function.const_apply, sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [add_comm]
  rfl

@[simp]
theorem contLinear_simplexAffine_single {d k : ℕ} (y : Fin (k + 1) → EuclideanSpace ℝ (Fin d))
    (j : Fin k) :
    (simplexAffine y).contLinear (EuclideanSpace.single j 1) = y j.succ - y 0 := by
  have h := (simplexAffine y).contLinear_apply_vsub (EuclideanSpace.single j (1 : ℝ)) 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
  rw [h, simplexAffine_apply, simplexAffine_apply]
  simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, add_sub_cancel_left]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- Real-valued integral `I[α](y) = ∫_{Δ^k} σ_y^* α` over vertices `y : (ℝ^d)^{k+1}`. -/
def simplexIntegralReal {d k : ℕ}
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (y : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in TauCeti.fullSimplex k, α (simplexAffine y t) (fun j ↦ y j.succ - y 0)

theorem simplexIntegralReal_def {d k : ℕ}
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (y : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    simplexIntegralReal α y =
      ∫ t in TauCeti.fullSimplex k, α (simplexAffine y t) (fun j ↦ y j.succ - y 0) :=
  (rfl)

/-- Cochain `I[α] : (ℤ^d)^{k+1} → ℂ` obtained by integrating a `k`-form `α` over lattice
simplices. -/
def simplexIntegral {d k : ℕ}
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) : Cochain d k :=
  fun x ↦ (simplexIntegralReal α (fun i ↦ zToEuc d (x i)) : ℂ)

@[simp]
theorem simplexIntegral_apply {d k : ℕ}
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (x : Fin (k + 1) → (Fin d → ℤ)) :
    simplexIntegral α x = (simplexIntegralReal α (fun i ↦ zToEuc d (x i)) : ℂ) :=
  (rfl)

end Papers.arxiv_2610_16208

end
