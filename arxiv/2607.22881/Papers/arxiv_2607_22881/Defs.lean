module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franthiescolly Vieira de Carvalho, Daniel
   Coutinho, Gustavo de Andrade, Christophe Prieur, Mohamed Maghenem, "H$_1$-ISS Analysis and
   Boundary Control Design for Coupled Linear ODEs and Hyperbolic PDEs", arXiv:2607.22881,
   https://arxiv.org/abs/2607.22881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Coupled Linear ODE / Hyperbolic PDE H₁-ISS Analysis

This module defines the coupled linear hyperbolic PDE / ODE boundary-control problem,
the Euclidean and `L²([0, 1])` / `H₁` norms, the admissible disturbance set `𝒲`,
classical solutions, exponential input-to-state stability (ISS), the ultimate-bound set
`𝒰_ℬ`, and the quadratic Lyapunov functional `V = V₁ + V₂ + V₃ + V₄`. Hurwitz stability of
the disturbance-filter matrix `M` uses the canonical `PaperLib` predicate
`Matrix.IsHurwitzStable` (`PaperLib.Analysis.ODE.Observability`).

## Main declarations

- `Papers.arxiv_2607_22881.eucNorm`, `Papers.arxiv_2607_22881.l2Norm`,
  `Papers.arxiv_2607_22881.h1Norm`, `Papers.arxiv_2607_22881.supNorm`,
  `Papers.arxiv_2607_22881.signalInfNorm`: vector, `L²`, `H₁`, spatial sup, and signal norms.
- `Papers.arxiv_2607_22881.he`: symmetric part `W + Wᵀ`.
- `Papers.arxiv_2607_22881.admissibleDisturbance`: Assumption **A1** disturbance class `𝒲`.
- `Papers.arxiv_2607_22881.CoupledHyperbolicODE`: linear coupled hyperbolic PDE/ODE operator.
- `Papers.arxiv_2607_22881.ClassicalTrajectory`: classical `C²` trajectory satisfying (1)–(6).
- `Papers.arxiv_2607_22881.IsExpISS`: Definition 1 (`dfn:iss`).
- `Papers.arxiv_2607_22881.ultimateBoundSet`: Definition 2 (`eqn:dfn-mcr`).
- `Papers.arxiv_2607_22881.lyapunovSublevel`: Lyapunov sublevel regions `ℛ` and `ℛ₀`.
- `Papers.arxiv_2607_22881.quadraticLyapunov`: Lyapunov functional `V = V₁ + V₂ + V₃ + V₄`.

## Source correspondence

Formalizes Section 2 (`sec:poi`, equations (1)–(9), Assumption **A1**), Section 3 (`sec:H1-ISS`,
Definitions 1–2, `dfn:iss`, `eqn:dfn-mcr`, `eqn:mcr-h1iss`), and Section 4 (`eqn:Vt-1+4`,
equation (21)) of `main_-_H1_-_final_-_2column.tex`
(`arXiv:2607.22881`).

## Formalization Notes

None in this module. Statements in Sections 4–5 (`StabilityAnalysis.lean`, `ControlDesign.lean`)
document and repair the block-matrix transcription discrepancies in Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2607_22881

open MeasureTheory Matrix

/-- Euclidean `ℓ²`-norm of a vector in `ℝⁿ` via `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eucNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

/-- Definition unfolding lemma for `eucNorm`. -/
lemma eucNorm_def {n : ℕ} (x : Fin n → ℝ) :
    eucNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by rfl

/-- Nonnegativity of `eucNorm`. -/
@[simp]
lemma eucNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ eucNorm x :=
  norm_nonneg _

/-- Zero vector has zero Euclidean norm. -/
@[simp]
lemma eucNorm_zero {n : ℕ} : eucNorm (0 : Fin n → ℝ) = 0 := by
  simp [eucNorm]

/-- The squared Euclidean norm equals the dot product `x ⬝ᵥ x`. -/
@[simp]
lemma eucNorm_sq {n : ℕ} (x : Fin n → ℝ) : eucNorm x ^ 2 = x ⬝ᵥ x := by
  rw [eucNorm, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- `eucNorm` expressed via `Real.sqrt (x ⬝ᵥ x)`. -/
lemma eucNorm_eq_sqrt_dotProduct {n : ℕ} (x : Fin n → ℝ) :
    eucNorm x = Real.sqrt (x ⬝ᵥ x) := by
  rw [← eucNorm_sq, Real.sqrt_sq (eucNorm_nonneg x)]

/-- Dot product of a vector with itself is nonnegative. -/
lemma dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [← eucNorm_sq]
  exact sq_nonneg _

/-- Spatial `L²([0, 1])` norm of an `ℝⁿ`-valued function on `[0, 1]`:
`‖f‖_{L₂} = (∫₀¹ f(z)ᵀ f(z) dz)^{1/2}`. -/
noncomputable def l2Norm {n : ℕ} (f : ℝ → Fin n → ℝ) : ℝ :=
  Real.sqrt (∫ z in (0 : ℝ)..1, f z ⬝ᵥ f z)

/-- Definition unfolding lemma for `l2Norm`. -/
lemma l2Norm_def {n : ℕ} (f : ℝ → Fin n → ℝ) :
    l2Norm f = Real.sqrt (∫ z in (0 : ℝ)..1, f z ⬝ᵥ f z) := by rfl

/-- Nonnegativity of `l2Norm`. -/
@[simp]
lemma l2Norm_nonneg {n : ℕ} (f : ℝ → Fin n → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

/-- Squared `L²([0, 1])` norm equals `∫₀¹ f(z)ᵀ f(z) dz`. -/
lemma l2Norm_sq {n : ℕ} (f : ℝ → Fin n → ℝ) :
    l2Norm f ^ 2 = ∫ z in (0 : ℝ)..1, f z ⬝ᵥ f z := by
  rw [l2Norm, Real.sq_sqrt]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro z _
  exact dotProduct_self_nonneg (f z)

/-- Spatial supremum norm `‖f‖_{sup} = sup_{z ∈ [0, 1]} ‖f(z)‖₂`. -/
noncomputable def supNorm {n : ℕ} (f : ℝ → Fin n → ℝ) : ℝ :=
  sSup ((fun z ↦ eucNorm (f z)) '' Set.Icc (0 : ℝ) 1)

/-- Definition unfolding lemma for `supNorm`. -/
lemma supNorm_def {n : ℕ} (f : ℝ → Fin n → ℝ) :
    supNorm f = sSup ((fun z ↦ eucNorm (f z)) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Product `H₁`-norm on `X = L₂ⁿ × L₂ⁿ × ℝ^{n_v} × ℝ^{n_η}`:
`‖(ξ, ∂_z ξ, v, η)‖_X := ‖ξ‖_{L₂} + ‖∂_z ξ‖_{L₂} + ‖v‖₂ + ‖η‖₂`. -/
noncomputable def h1Norm {n n_v n_η : ℕ}
    (ξ ξ_z : ℝ → Fin n → ℝ) (v : Fin n_v → ℝ) (η : Fin n_η → ℝ) : ℝ :=
  l2Norm ξ + l2Norm ξ_z + eucNorm v + eucNorm η

/-- Definition unfolding lemma for `h1Norm`. -/
lemma h1Norm_def {n n_v n_η : ℕ}
    (ξ ξ_z : ℝ → Fin n → ℝ) (v : Fin n_v → ℝ) (η : Fin n_η → ℝ) :
    h1Norm ξ ξ_z v η = l2Norm ξ + l2Norm ξ_z + eucNorm v + eucNorm η := by rfl

/-- Nonnegativity of `h1Norm`. -/
@[simp]
lemma h1Norm_nonneg {n n_v n_η : ℕ}
    (ξ ξ_z : ℝ → Fin n → ℝ) (v : Fin n_v → ℝ) (η : Fin n_η → ℝ) :
    0 ≤ h1Norm ξ ξ_z v η := by
  rw [h1Norm_def]
  exact add_nonneg (add_nonneg (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))
    (eucNorm_nonneg _)) (eucNorm_nonneg _)

/-- Signal `∞`-norm `‖s‖_∞ := (sup_{t ≥ 0} s(t)ᵀ s(t))^{1/2}`. -/
noncomputable def signalInfNorm {n : ℕ} (s : ℝ → Fin n → ℝ) : ℝ :=
  Real.sqrt (sSup ((fun t ↦ s t ⬝ᵥ s t) '' Set.Ici (0 : ℝ)))

/-- Definition unfolding lemma for `signalInfNorm`. -/
lemma signalInfNorm_def {n : ℕ} (s : ℝ → Fin n → ℝ) :
    signalInfNorm s = Real.sqrt (sSup ((fun t ↦ s t ⬝ᵥ s t) '' Set.Ici (0 : ℝ))) := by rfl

/-- Nonnegativity of `signalInfNorm`. -/
@[simp]
lemma signalInfNorm_nonneg {n : ℕ} (s : ℝ → Fin n → ℝ) : 0 ≤ signalInfNorm s :=
  Real.sqrt_nonneg _

/-- Symmetric part `He(W) := W + Wᵀ` of a square real matrix. -/
def he {m : Type*} (W : Matrix m m ℝ) : Matrix m m ℝ :=
  W + Wᵀ

/-- Definition unfolding lemma for `he`. -/
lemma he_def {m : Type*} (W : Matrix m m ℝ) : he W = W + Wᵀ := by rfl

/-- `he W` is Hermitian (symmetric). -/
lemma he_isHermitian {m : Type*} (W : Matrix m m ℝ) : (he W).IsHermitian := by
  ext i j
  simp [he, add_comm]

/-- Quadratic form of `he W` is `2 * (x ⬝ᵥ W *ᵥ x)`. -/
lemma dotProduct_he_mulVec {m : Type*} [Fintype m] (W : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (he W) *ᵥ x = 2 * (x ⬝ᵥ W *ᵥ x) := by
  have hT : x ⬝ᵥ Wᵀ *ᵥ x = x ⬝ᵥ W *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [he, Matrix.add_mulVec, dotProduct_add, hT]
  ring

/-- Admissible disturbance set `𝒲` (Assumption **A1**): square-integrable signals on `[0, ∞)`
with `w(t)ᵀ w(t) ≤ 1` for all `t ≥ 0`. -/
def admissibleDisturbance {n_w : ℕ} : Set (ℝ → Fin n_w → ℝ) :=
  {w | MemLp (fun t ↦ (WithLp.toLp 2 (w t) : EuclideanSpace ℝ (Fin n_w))) 2
        (volume.restrict (Set.Ici (0 : ℝ))) ∧
      ∀ t ≥ 0, w t ⬝ᵥ w t ≤ 1}

/-- Membership characterization for `admissibleDisturbance`. -/
lemma mem_admissibleDisturbance_iff {n_w : ℕ} {w : ℝ → Fin n_w → ℝ} :
    w ∈ admissibleDisturbance ↔
      MemLp (fun t ↦ (WithLp.toLp 2 (w t) : EuclideanSpace ℝ (Fin n_w))) 2
        (volume.restrict (Set.Ici (0 : ℝ))) ∧
      ∀ t ≥ 0, w t ⬝ᵥ w t ≤ 1 := Iff.rfl

/-- Pointwise bound by `signalInfNorm w ^ 2` for `w ∈ 𝒲`. -/
lemma dotProduct_le_signalInfNorm_sq {n_w : ℕ} {w : ℝ → Fin n_w → ℝ}
    (hw : w ∈ admissibleDisturbance) {t : ℝ} (ht : 0 ≤ t) :
    w t ⬝ᵥ w t ≤ signalInfNorm w ^ 2 := by
  have hbdd : BddAbove ((fun s ↦ w s ⬝ᵥ w s) '' Set.Ici (0 : ℝ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hw.2 s hs
  have hle : w t ⬝ᵥ w t ≤ sSup ((fun s ↦ w s ⬝ᵥ w s) '' Set.Ici (0 : ℝ)) :=
    le_csSup hbdd ⟨t, ht, rfl⟩
  have hnonneg : 0 ≤ sSup ((fun s ↦ w s ⬝ᵥ w s) '' Set.Ici (0 : ℝ)) :=
    le_trans (dotProduct_self_nonneg (w t)) hle
  rw [signalInfNorm_def, Real.sq_sqrt hnonneg]
  exact hle

/-- For `w ∈ 𝒲`, `signalInfNorm w ≤ 1`. -/
lemma signalInfNorm_le_one {n_w : ℕ} {w : ℝ → Fin n_w → ℝ}
    (hw : w ∈ admissibleDisturbance) :
    signalInfNorm w ≤ 1 := by
  rw [signalInfNorm_def]
  apply Real.sqrt_le_one.mpr
  apply csSup_le
  · exact ⟨w 0 ⬝ᵥ w 0, 0, le_rfl, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hw.2 s hs

/-- Coupled linear hyperbolic PDE / ODE boundary-control operator (equations (1)–(6)),
with diagonal positive-definite transport speed matrix `Λ = diag(lam)`. -/
structure CoupledHyperbolicODE (n n_u n_v n_η n_w : ℕ) where
  /-- Positive diagonal transport speeds defining `Λ = Matrix.diagonal lam`. -/
  lam : Fin n → ℝ
  /-- Strict positivity of the diagonal transport speeds. -/
  lam_pos : ∀ i, 0 < lam i
  /-- Boundary reflection matrix `H ∈ ℝ^{n × n}`. -/
  H : Matrix (Fin n) (Fin n) ℝ
  /-- Boundary actuation input matrix `B_u ∈ ℝ^{n × n_u}`. -/
  B_u : Matrix (Fin n) (Fin n_u) ℝ
  /-- Filtered boundary disturbance matrix `B_v ∈ ℝ^{n × n_v}`. -/
  B_v : Matrix (Fin n) (Fin n_v) ℝ
  /-- Disturbance filter state matrix `M ∈ ℝ^{n_v × n_v}`. -/
  M : Matrix (Fin n_v) (Fin n_v) ℝ
  /-- Disturbance filter input matrix `B_w ∈ ℝ^{n_v × n_w}`. -/
  B_w : Matrix (Fin n_v) (Fin n_w) ℝ
  /-- Output disturbance feedthrough matrix `D_v ∈ ℝ^{n × n_v}`. -/
  D_v : Matrix (Fin n) (Fin n_v) ℝ
  /-- Dynamic boundary controller state gain `K_1 ∈ ℝ^{n_u × n_η}`. -/
  K_1 : Matrix (Fin n_u) (Fin n_η) ℝ
  /-- Dynamic boundary controller output gain `K_2 ∈ ℝ^{n_u × n}`. -/
  K_2 : Matrix (Fin n_u) (Fin n) ℝ
  /-- Dynamic boundary controller state matrix `R ∈ ℝ^{n_η × n_η}`. -/
  R : Matrix (Fin n_η) (Fin n_η) ℝ
  /-- Dynamic boundary controller input matrix `S ∈ ℝ^{n_η × n}`. -/
  S : Matrix (Fin n_η) (Fin n) ℝ

namespace CoupledHyperbolicODE

/-- Diagonal positive-definite transport matrix `Λ = diag(lam)`. -/
def Λ {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal sys.lam

/-- Inverse transport matrix `Λ⁻¹ = diag(lam⁻¹)`. -/
noncomputable def ΛInv {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (sys.lam i)⁻¹)

/-- Unfolding lemma for `Λ`. -/
lemma Λ_def {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    sys.Λ = Matrix.diagonal sys.lam := by rfl

/-- Unfolding lemma for `ΛInv`. -/
lemma ΛInv_def {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    sys.ΛInv = Matrix.diagonal (fun i ↦ (sys.lam i)⁻¹) := by rfl

/-- `Λ` is symmetric (Hermitian). -/
lemma Λ_isHermitian {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    sys.Λ.IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Λ]
  · simp [Λ, h, Ne.symm h]

/-- `Λ` is positive definite. -/
lemma Λ_posDef {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    sys.Λ.PosDef := by
  rw [Λ, Matrix.posDef_diagonal_iff]
  exact sys.lam_pos

/-- `ΛInv` is positive definite. -/
lemma ΛInv_posDef {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    sys.ΛInv.PosDef := by
  rw [ΛInv, Matrix.posDef_diagonal_iff]
  intro i
  exact inv_pos.mpr (sys.lam_pos i)

/-- Left inverse identity `ΛInv * Λ = 1`. -/
@[simp]
lemma ΛInv_mul_Λ {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    sys.ΛInv * sys.Λ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Λ, ΛInv, inv_mul_cancel₀ (ne_of_gt (sys.lam_pos i))]
  · simp [Λ, ΛInv, h]

/-- Right inverse identity `Λ * ΛInv = 1`. -/
@[simp]
lemma Λ_mul_ΛInv {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    sys.Λ * sys.ΛInv = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Λ, ΛInv, mul_inv_cancel₀ (ne_of_gt (sys.lam_pos i))]
  · simp [Λ, ΛInv, h]

/-- Action of `Λ` on a vector multiplies coordinatewise by `lam`. -/
@[simp]
lemma Λ_mulVec {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w)
    (x : Fin n → ℝ) (i : Fin n) :
    (sys.Λ *ᵥ x) i = sys.lam i * x i := by
  rw [Λ, Matrix.mulVec_diagonal]

/-- Action of `ΛInv` on a vector multiplies coordinatewise by `(lam i)⁻¹`. -/
@[simp]
lemma ΛInv_mulVec {n n_u n_v n_η n_w : ℕ} (sys : CoupledHyperbolicODE n n_u n_v n_η n_w)
    (x : Fin n → ℝ) (i : Fin n) :
    (sys.ΛInv *ᵥ x) i = (sys.lam i)⁻¹ * x i := by
  rw [ΛInv, Matrix.mulVec_diagonal]

end CoupledHyperbolicODE

/-- Classical `C²` trajectory of the coupled linear hyperbolic PDE / ODE system (1)–(6) on
`[0, ∞) × [0, 1]`. -/
structure ClassicalTrajectory {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) where
  /-- PDE state `ξ(t, z)`. -/
  ξ : ℝ → ℝ → Fin n → ℝ
  /-- First spatial derivative `∂_z ξ(t, z)`. -/
  ξ_z : ℝ → ℝ → Fin n → ℝ
  /-- Second spatial derivative `∂_z² ξ(t, z)`. -/
  ξ_zz : ℝ → ℝ → Fin n → ℝ
  /-- Disturbance filter state `v(t)`. -/
  v : ℝ → Fin n_v → ℝ
  /-- Dynamic boundary controller state `η(t)`. -/
  η : ℝ → Fin n_η → ℝ
  /-- Exogenous disturbance input `w(t)`. -/
  w : ℝ → Fin n_w → ℝ
  /-- Continuity of `(t, z) ↦ ξ(t, z)` on `[0, ∞) × [0, 1]`. -/
  ξ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ξ p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc 0 1)
  /-- Continuity of `(t, z) ↦ ∂_z ξ(t, z)` on `[0, ∞) × [0, 1]`. -/
  ξ_z_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ξ_z p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc 0 1)
  /-- Continuity of `(t, z) ↦ ∂_z² ξ(t, z)` on `[0, ∞) × [0, 1]`. -/
  ξ_zz_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ξ_zz p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc 0 1)
  /-- Continuity of `v` on `[0, ∞)`. -/
  v_cont : ContinuousOn v (Set.Ici 0)
  /-- Continuity of `η` on `[0, ∞)`. -/
  η_cont : ContinuousOn η (Set.Ici 0)
  /-- Spatial derivative `∂_z ξ` on `(0, 1)` for all `t ≥ 0`. -/
  hasDerivAt_ξ_z : ∀ t ≥ 0, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
    HasDerivAt (fun s ↦ ξ t s) (ξ_z t z) z
  /-- Second spatial derivative `∂_z² ξ` on `(0, 1)` for all `t ≥ 0`. -/
  hasDerivAt_ξ_zz : ∀ t ≥ 0, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
    HasDerivAt (fun s ↦ ξ_z t s) (ξ_zz t z) z
  /-- Hyperbolic PDE (1): `∂_t ξ(t, z) = -Λ ∂_z ξ(t, z)`. -/
  pde : ∀ t > 0, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s ↦ ξ s z) (-(sys.Λ *ᵥ ξ_z t z)) t
  /-- Differentiated PDE: `∂_t (∂_z ξ)(t, z) = -Λ ∂_z² ξ(t, z)`. -/
  pde_z : ∀ t > 0, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s ↦ ξ_z s z) (-(sys.Λ *ᵥ ξ_zz t z)) t
  /-- Closed-loop boundary condition (2), (4), (5):
  `ξ(t, 0) = H ξ(t, 1) + B_u (K_1 η(t) + K_2 (ξ(t, 1) + D_v v(t))) + B_v v(t)`. -/
  bc : ∀ t ≥ 0,
    ξ t 0 = sys.H *ᵥ ξ t 1 +
      sys.B_u *ᵥ (sys.K_1 *ᵥ η t + sys.K_2 *ᵥ (ξ t 1 + sys.D_v *ᵥ v t)) +
      sys.B_v *ᵥ v t
  /-- Disturbance filter ODE (3): `v̇(t) = M v(t) + B_w w(t)`. -/
  ode_v : ∀ t > 0, HasDerivAt v (sys.M *ᵥ v t + sys.B_w *ᵥ w t) t
  /-- Dynamic boundary controller ODE (6), (4): `η̇(t) = R η(t) + S (ξ(t, 1) + D_v v(t))`. -/
  ode_η : ∀ t > 0, HasDerivAt η (sys.R *ᵥ η t + sys.S *ᵥ (ξ t 1 + sys.D_v *ᵥ v t)) t

namespace ClassicalTrajectory

/-- Measured boundary output `y(t) = ξ(t, 1) + D_v v(t)` (equation (4)). -/
def output {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) (t : ℝ) : Fin n → ℝ :=
  tr.ξ t 1 + sys.D_v *ᵥ tr.v t

/-- Control input `u(t) = K_1 η(t) + K_2 y(t)` (equation (5)). -/
def control {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) (t : ℝ) : Fin n_u → ℝ :=
  sys.K_1 *ᵥ tr.η t + sys.K_2 *ᵥ tr.output t

/-- System `H₁`-norm at time `t`. -/
noncomputable def normAt {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) (t : ℝ) : ℝ :=
  h1Norm (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)

/-- Unfolding lemma for `output`. -/
lemma output_def {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) (t : ℝ) :
    tr.output t = tr.ξ t 1 + sys.D_v *ᵥ tr.v t := by rfl

/-- Unfolding lemma for `control`. -/
lemma control_def {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) (t : ℝ) :
    tr.control t = sys.K_1 *ᵥ tr.η t + sys.K_2 *ᵥ tr.output t := by rfl

/-- Unfolding lemma for `normAt`. -/
lemma normAt_def {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) (t : ℝ) :
    tr.normAt t = h1Norm (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) := by rfl

/-- Spatial continuity of `ξ(t, ·)` on `[0, 1]` for `t ≥ 0`. -/
lemma ξ_cont_z {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (tr.ξ t) (Set.Icc 0 1) :=
  tr.ξ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz ↦ ⟨ht, hz⟩)

/-- Spatial continuity of `∂_z ξ(t, ·)` on `[0, 1]` for `t ≥ 0`. -/
lemma ξ_z_cont_z {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (tr.ξ_z t) (Set.Icc 0 1) :=
  tr.ξ_z_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz ↦ ⟨ht, hz⟩)

/-- Spatial continuity of `∂_z² ξ(t, ·)` on `[0, 1]` for `t ≥ 0`. -/
lemma ξ_zz_cont_z {n n_u n_v n_η n_w : ℕ} {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (tr.ξ_zz t) (Set.Icc 0 1) :=
  tr.ξ_zz_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz ↦ ⟨ht, hz⟩)

end ClassicalTrajectory

/-- Exponential `H₁`-ISS with respect to `𝒲` (Definition 1, `dfn:iss`):
there exist `α, ρ, ϱ > 0` such that every classical trajectory with `w ∈ 𝒲` satisfies
`‖(ξ, ∂_z ξ, v, η)(t)‖_X ≤ ρ e^{-α t} ‖(ξ, ∂_z ξ, v, η)(0)‖_X + ϱ ‖w‖_∞` for all `t ≥ 0`. -/
def IsExpISS {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) : Prop :=
  ∃ α > 0, ∃ ρ > 0, ∃ ϱ > 0,
    ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance →
      ∀ t ≥ 0, tr.normAt t ≤ ρ * Real.exp (-α * t) * tr.normAt 0 + ϱ * signalInfNorm tr.w

/-- Characterization of `IsExpISS`. -/
lemma isExpISS_iff {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    IsExpISS sys ↔
      ∃ α > 0, ∃ ρ > 0, ∃ ϱ > 0,
        ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance →
          ∀ t ≥ 0, tr.normAt t ≤ ρ * Real.exp (-α * t) * tr.normAt 0 + ϱ * signalInfNorm tr.w :=
  Iff.rfl

/-- Ultimate-bound set `𝒰_ℬ` (Definition 2, `eqn:dfn-mcr`):
the set of tuples `(ξ, ξ_z, v, η)` with `‖(ξ, ξ_z, v, η)‖_X² ≤ ϱ`. -/
def ultimateBoundSet (n n_v n_η : ℕ) (ϱ : ℝ) :
    Set ((ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ) × (Fin n_v → ℝ) × (Fin n_η → ℝ)) :=
  {x | h1Norm x.1 x.2.1 x.2.2.1 x.2.2.2 ^ 2 ≤ ϱ}

/-- Membership characterization for `ultimateBoundSet`. -/
lemma mem_ultimateBoundSet_iff {n n_v n_η : ℕ} {ϱ : ℝ}
    {x : (ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ) × (Fin n_v → ℝ) × (Fin n_η → ℝ)} :
    x ∈ ultimateBoundSet n n_v n_η ϱ ↔ h1Norm x.1 x.2.1 x.2.2.1 x.2.2.2 ^ 2 ≤ ϱ :=
  Iff.rfl

/-- Lyapunov sublevel region `{x | V t x ≤ r}` (used for `ℛ` with `r = 1` and `ℛ₀` with
`r = 1 + c`). -/
def lyapunovSublevel {n n_v n_η : ℕ}
    (V : ℝ → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n_v → ℝ) → (Fin n_η → ℝ) → ℝ)
    (t r : ℝ) :
    Set ((ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ) × (Fin n_v → ℝ) × (Fin n_η → ℝ)) :=
  {x | V t x.1 x.2.1 x.2.2.1 x.2.2.2 ≤ r}

/-- Membership characterization for `lyapunovSublevel`. -/
lemma mem_lyapunovSublevel_iff {n n_v n_η : ℕ}
    {V : ℝ → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n_v → ℝ) → (Fin n_η → ℝ) → ℝ}
    {t r : ℝ}
    {x : (ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ) × (Fin n_v → ℝ) × (Fin n_η → ℝ)} :
    x ∈ lyapunovSublevel V t r ↔ V t x.1 x.2.1 x.2.2.1 x.2.2.2 ≤ r :=
  Iff.rfl

/-- First term of the quadratic Lyapunov functional (21):
`V₁ = ∫₀¹ e^{-μ₁ z} ξ(z)ᵀ diag(p₁) ξ(z) dz`. -/
noncomputable def lyapunovV1 {n : ℕ} (μ₁ : ℝ) (p₁ : Fin n → ℝ) (ξ : ℝ → Fin n → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, Real.exp (-μ₁ * z) * (ξ z ⬝ᵥ (Matrix.diagonal p₁) *ᵥ ξ z)

/-- Second term of the quadratic Lyapunov functional (21):
`V₂ = ∫₀¹ e^{-μ₂ z} ∂_z ξ(z)ᵀ diag(p₂) ∂_z ξ(z) dz`. -/
noncomputable def lyapunovV2 {n : ℕ} (μ₂ : ℝ) (p₂ : Fin n → ℝ) (ξ_z : ℝ → Fin n → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, Real.exp (-μ₂ * z) * (ξ_z z ⬝ᵥ (Matrix.diagonal p₂) *ᵥ ξ_z z)

/-- Third term of the quadratic Lyapunov functional (21): `V₃ = ηᵀ P₃ η`. -/
def lyapunovV3 {n_η : ℕ} (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ) (η : Fin n_η → ℝ) : ℝ :=
  η ⬝ᵥ P₃ *ᵥ η

/-- Fourth term of the quadratic Lyapunov functional (21): `V₄ = vᵀ P₄ v`. -/
def lyapunovV4 {n_v : ℕ} (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) (v : Fin n_v → ℝ) : ℝ :=
  v ⬝ᵥ P₄ *ᵥ v

/-- Quadratic Lyapunov functional candidate `V = V₁ + V₂ + V₃ + V₄` (equation (21),
`eqn:Vt-1+4`). -/
noncomputable def quadraticLyapunov {n n_v n_η : ℕ}
    (μ₁ μ₂ : ℝ) (p₁ p₂ : Fin n → ℝ)
    (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ) (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ)
    (ξ ξ_z : ℝ → Fin n → ℝ) (v : Fin n_v → ℝ) (η : Fin n_η → ℝ) : ℝ :=
  lyapunovV1 μ₁ p₁ ξ + lyapunovV2 μ₂ p₂ ξ_z + lyapunovV3 P₃ η + lyapunovV4 P₄ v

/-- Unfolding lemma for `lyapunovV1`. -/
lemma lyapunovV1_def {n : ℕ} (μ₁ : ℝ) (p₁ : Fin n → ℝ) (ξ : ℝ → Fin n → ℝ) :
    lyapunovV1 μ₁ p₁ ξ =
      ∫ z in (0 : ℝ)..1, Real.exp (-μ₁ * z) * (ξ z ⬝ᵥ (Matrix.diagonal p₁) *ᵥ ξ z) := by rfl

/-- Unfolding lemma for `lyapunovV2`. -/
lemma lyapunovV2_def {n : ℕ} (μ₂ : ℝ) (p₂ : Fin n → ℝ) (ξ_z : ℝ → Fin n → ℝ) :
    lyapunovV2 μ₂ p₂ ξ_z =
      ∫ z in (0 : ℝ)..1, Real.exp (-μ₂ * z) * (ξ_z z ⬝ᵥ (Matrix.diagonal p₂) *ᵥ ξ_z z) := by rfl

/-- Unfolding lemma for `lyapunovV3`. -/
lemma lyapunovV3_def {n_η : ℕ} (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ) (η : Fin n_η → ℝ) :
    lyapunovV3 P₃ η = η ⬝ᵥ P₃ *ᵥ η := by rfl

/-- Unfolding lemma for `lyapunovV4`. -/
lemma lyapunovV4_def {n_v : ℕ} (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) (v : Fin n_v → ℝ) :
    lyapunovV4 P₄ v = v ⬝ᵥ P₄ *ᵥ v := by rfl

/-- Unfolding lemma for `quadraticLyapunov`. -/
lemma quadraticLyapunov_def {n n_v n_η : ℕ}
    (μ₁ μ₂ : ℝ) (p₁ p₂ : Fin n → ℝ)
    (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ) (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ)
    (ξ ξ_z : ℝ → Fin n → ℝ) (v : Fin n_v → ℝ) (η : Fin n_η → ℝ) :
    quadraticLyapunov μ₁ μ₂ p₁ p₂ P₃ P₄ ξ ξ_z v η =
      lyapunovV1 μ₁ p₁ ξ + lyapunovV2 μ₂ p₂ ξ_z + lyapunovV3 P₃ η + lyapunovV4 P₄ v := by rfl

end Papers.arxiv_2607_22881
