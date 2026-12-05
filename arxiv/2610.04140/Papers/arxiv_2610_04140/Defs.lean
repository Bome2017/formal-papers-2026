module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omatharv Bharat Vaidya, Ashwin Vinod,
   Pedram Akbarian, Aditya Sai Ellendula, Connor T. Jerzak, Nhat Ho, "ExpertMuon-Compass:
   Alignment-Guided Step Sizes for Mixture-of-Experts Training", arXiv:2610.04140 (v1),
   https://arxiv.org/abs/2610.04140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Definitions for ExpertMuon-Compass

This module defines the numerical constants, cosine learning-rate schedule, momentum and
Nesterov updates, five-step Newton-Schulz orthogonalization map, smoothed matrix and row
cosines, family and row alignment factors, scalar radius, complete expert weight update,
auxiliary AdamW update, and one full Compass training step.

## Main declarations

* `betaDefault`, `weightDecayDefault`, `epsNSDefault`, `epsCosDefault`, `epsScoreDefault`,
  `tauDefault`, `shapeFactor`, `adamwBeta1Default`, `adamwBeta2Default`, `adamwEpsDefault`:
  method hyperparameters and numerical stabilization constants.
* `cosineMultiplier`, `scheduledLR`: cosine decay learning-rate schedule.
* `momentumUpdate`, `nesterovDir`, `nesterovDir_eq_expanded`, `nesterovDir_sub_eq`:
  exponential momentum and Nesterov direction updates.
* `nsPolyReal`, `nsPoly`, `nsPoly5`, `nsStep`, `nsInit`, `nsMap`, `nsStep_transpose`,
  `nsMap_eq_iterate`: five-iteration Newton-Schulz orthogonalization operator.
* `rowVec`, `rawCosine`, `smoothedCosine`, `expertScore`, `rowScore`: Frobenius and Euclidean
  row alignment scores.
* `familyMean`, `rowMean`, `normalizedExpertScore`, `cappedNormalizedScore`, `familyFactor`,
  `cappedExpertScore`, `cappedFamilyMean`, `familyFactorLiteral`: family-level alignment
  normalization and its capped-score form.
* `cappedRowScore`, `rowFactor`, `scalarRadius`, `radiusMap`: row-level alignment factors and
  the norm-preserving scalar radius map.
* `compassUpdate`, `weightUpdate`, `AuxMomentumRule`, `adamwMoments`, `adamwUpdate`,
  `compassFamilyStep`, `compassAuxMatrixStep`: full Compass, auxiliary matrix, and AdamW updates.

## Source correspondence

Formalizes `arXiv:2610.04140v1`:
* `Main_Chapters/03-method.tex`: Equations `eq:momentum`, `eq:cosine`, `eq:expertgate`,
  `eq:rowgate`, `eq:radius`, `eq:normmatch`, `eq:update`.
* `Main_Chapters/04-experiments.tex`: Equation `eq:schedule`.
* `Main_Chapters/06-supplementary.tex`: Table `tab:method-symbols`, Equations
  `eq:expanded-refresh`, `eq:ns`, `eq:exact-cosine`, `eq:extended-radius`,
  `eq:extended-addition`, `eq:aux-moments`.
* `Main_Chapters/10-current-details.tex`: Algorithm `alg:compass` (both N/H and N/N variants).
* `theory_supplement.tex`: Section `sec:cth-domain`, Equations `eq:cth-scores`,
  `eq:cth-literal`, `eq:cth-phi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04140

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Standing Constants and Schedule -/

section Constants

/-- Default Muon momentum coefficient `β = 0.95`. -/
noncomputable def betaDefault : ℝ := 0.95

/-- Default decoupled weight decay `ω = 0.01`. -/
noncomputable def weightDecayDefault : ℝ := 0.01

/-- Default Newton-Schulz normalization constant `ε_NS = 10⁻⁷`. -/
noncomputable def epsNSDefault : ℝ := 1e-7

/-- Default cosine denominator stabilization constant `ε_cos = 10⁻¹²`. -/
noncomputable def epsCosDefault : ℝ := 1e-12

/-- Default alignment score offset and denominator floor `ε_score = 10⁻⁶`. -/
noncomputable def epsScoreDefault : ℝ := 1e-6

/-- Default scalar radius floor parameter `τ = 10⁻¹⁵` (`τ² = 10⁻³⁰`). -/
noncomputable def tauDefault : ℝ := 1e-15

/-- Shape factor `0.2 * √(max m n)` matching the scale of an AdamW update. -/
noncomputable def shapeFactor (m n : ℕ) : ℝ := 0.2 * Real.sqrt (max m n : ℝ)

/-- Default AdamW first-moment decay `β₁ = 0.9`. -/
noncomputable def adamwBeta1Default : ℝ := 0.9

/-- Default AdamW second-moment decay `β₂ = 0.95`. -/
noncomputable def adamwBeta2Default : ℝ := 0.95

/-- Default AdamW denominator constant `ε_A = 10⁻⁸`. -/
noncomputable def adamwEpsDefault : ℝ := 1e-8

theorem betaDefault_def : betaDefault = (0.95 : ℝ) := by rfl
theorem weightDecayDefault_def : weightDecayDefault = (0.01 : ℝ) := by rfl
theorem epsNSDefault_def : epsNSDefault = (1e-7 : ℝ) := by rfl
theorem epsCosDefault_def : epsCosDefault = (1e-12 : ℝ) := by rfl
theorem epsScoreDefault_def : epsScoreDefault = (1e-6 : ℝ) := by rfl
theorem tauDefault_def : tauDefault = (1e-15 : ℝ) := by rfl
theorem shapeFactor_def (m n : ℕ) : shapeFactor m n = 0.2 * Real.sqrt (max m n : ℝ) := by rfl
theorem adamwBeta1Default_def : adamwBeta1Default = (0.9 : ℝ) := by rfl
theorem adamwBeta2Default_def : adamwBeta2Default = (0.95 : ℝ) := by rfl
theorem adamwEpsDefault_def : adamwEpsDefault = (1e-8 : ℝ) := by rfl

lemma epsNSDefault_pos : 0 < epsNSDefault := by rw [epsNSDefault_def]; norm_num
lemma epsCosDefault_pos : 0 < epsCosDefault := by rw [epsCosDefault_def]; norm_num
lemma epsScoreDefault_pos : 0 < epsScoreDefault := by rw [epsScoreDefault_def]; norm_num
lemma tauDefault_nonneg : 0 ≤ tauDefault := by rw [tauDefault_def]; norm_num
lemma tauDefault_sq : tauDefault ^ 2 = (1e-30 : ℝ) := by rw [tauDefault_def]; norm_num

lemma shapeFactor_nonneg (m n : ℕ) : 0 ≤ shapeFactor m n := by
  rw [shapeFactor_def]; positivity

lemma shapeFactor_pos {m n : ℕ} (hm : 0 < m ∨ 0 < n) : 0 < shapeFactor m n := by
  rw [shapeFactor_def]
  have hmax : (0 : ℝ) < (max m n : ℝ) := by
    rcases hm with hm | hn
    · exact lt_of_lt_of_le (Nat.cast_pos.mpr hm) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.cast_pos.mpr hn) (le_max_right _ _)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hmax)

/-- Cosine learning-rate schedule multiplier `λ_t = (1 + cos(π (t - 1) / (T - 1))) / 2`
for `1 ≤ t ≤ T` and `T ≥ 2`. -/
noncomputable def cosineMultiplier (T t : ℕ) : ℝ :=
  (1 + Real.cos (Real.pi * ((t : ℝ) - 1) / ((T : ℝ) - 1))) / 2

theorem cosineMultiplier_def (T t : ℕ) :
    cosineMultiplier T t =
      (1 + Real.cos (Real.pi * ((t : ℝ) - 1) / ((T : ℝ) - 1))) / 2 := by rfl

/-- Scheduled learning rate `η_t = η_max * λ_t`. -/
noncomputable def scheduledLR (ηMax : ℝ) (T t : ℕ) : ℝ :=
  ηMax * cosineMultiplier T t

theorem scheduledLR_def (ηMax : ℝ) (T t : ℕ) :
    scheduledLR ηMax T t = ηMax * cosineMultiplier T t := by rfl

end Constants

/-! ### 2. Momentum and Nesterov Updates -/

section Momentum

variable {m n : ℕ}

/-- Momentum buffer update `M_{t} = β M_{t-1} + G_t`. -/
noncomputable def momentumUpdate (β : ℝ) (Mprev G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  β • Mprev + G

theorem momentumUpdate_def (β : ℝ) (Mprev G : Matrix (Fin m) (Fin n) ℝ) :
    momentumUpdate β Mprev G = β • Mprev + G := by rfl

@[simp]
theorem momentumUpdate_apply (β : ℝ) (Mprev G : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    momentumUpdate β Mprev G i j = β * Mprev i j + G i j := by rfl

/-- Nesterov direction input `D_t = G_t + β (β M_{t-1} + G_t)`. -/
noncomputable def nesterovDir (β : ℝ) (Mprev G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  G + β • momentumUpdate β Mprev G

theorem nesterovDir_def (β : ℝ) (Mprev G : Matrix (Fin m) (Fin n) ℝ) :
    nesterovDir β Mprev G = G + β • momentumUpdate β Mprev G := by rfl

/-- Expanded Nesterov input identity `D_t = (1 + β) G_t + β² M_{t-1}`. -/
theorem nesterovDir_eq_expanded (β : ℝ) (Mprev G : Matrix (Fin m) (Fin n) ℝ) :
    nesterovDir β Mprev G = (1 + β) • G + (β ^ 2) • Mprev := by
  rw [nesterovDir_def, momentumUpdate_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Difference of Nesterov inputs at shared previous momentum: `D - D' = (1 + β)(G - G')`. -/
theorem nesterovDir_sub_eq (β : ℝ) (Mprev G G' : Matrix (Fin m) (Fin n) ℝ) :
    nesterovDir β Mprev G - nesterovDir β Mprev G' = (1 + β) • (G - G') := by
  rw [nesterovDir_eq_expanded, nesterovDir_eq_expanded]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Momentum

/-! ### 3. Five-Step Newton-Schulz Map -/

section NewtonSchulz

/-- Scalar quintic Newton-Schulz polynomial `p(x) = 3.4445 x - 4.7750 x³ + 2.0315 x⁵`. -/
noncomputable def nsPolyReal (x : ℝ) : ℝ :=
  3.4445 * x - 4.7750 * x ^ 3 + 2.0315 * x ^ 5

theorem nsPolyReal_def (x : ℝ) :
    nsPolyReal x = 3.4445 * x - 4.7750 * x ^ 3 + 2.0315 * x ^ 5 := by rfl

/-- Polynomial object over `ℝ` representing `p(X) = 3.4445 X - 4.7750 X³ + 2.0315 X⁵`. -/
noncomputable def nsPoly : Polynomial ℝ :=
  Polynomial.C 3.4445 * Polynomial.X - Polynomial.C 4.7750 * Polynomial.X ^ 3 +
    Polynomial.C 2.0315 * Polynomial.X ^ 5

theorem nsPoly_def :
    nsPoly = Polynomial.C 3.4445 * Polynomial.X - Polynomial.C 4.7750 * Polynomial.X ^ 3 +
      Polynomial.C 2.0315 * Polynomial.X ^ 5 := by rfl

@[simp]
theorem nsPoly_eval (x : ℝ) : nsPoly.eval x = nsPolyReal x := by
  rw [nsPoly_def, nsPolyReal_def]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]

/-- Fivefold composition `P₅ = p^[5]` of the quintic Newton-Schulz polynomial. -/
noncomputable def nsPoly5 (x : ℝ) : ℝ :=
  nsPolyReal^[5] x

theorem nsPoly5_def (x : ℝ) : nsPoly5 x = nsPolyReal^[5] x := by rfl

/-- One iteration of the matrix quintic Newton-Schulz map:
`F(X) = 3.4445 X + (-4.7750 (X Xᵀ) + 2.0315 (X Xᵀ)²) X`. -/
noncomputable def nsStep {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let A := X * Xᵀ
  (3.4445 : ℝ) • X + ((-4.7750 : ℝ) • A + (2.0315 : ℝ) • (A * A)) * X

theorem nsStep_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    nsStep X =
      (3.4445 : ℝ) • X +
        ((-4.7750 : ℝ) • (X * Xᵀ) + (2.0315 : ℝ) • ((X * Xᵀ) * (X * Xᵀ))) * X := by rfl

/-- Initial normalized iterate `X₀ = D / (‖D‖_F + ε_NS)`. -/
noncomputable def nsInit {m n : ℕ} (εNS : ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (1 / (‖D‖ + εNS)) • D

theorem nsInit_def {m n : ℕ} (εNS : ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    nsInit εNS D = (1 / (‖D‖ + εNS)) • D := by rfl

/-- Five-step Newton-Schulz map `N₅(D)`, transposing tall matrices (`m > n`) before iterating
and transposing back. -/
noncomputable def nsMap {m n : ℕ} (εNS : ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  if m ≤ n then nsStep^[5] (nsInit εNS D)
  else (nsStep^[5] (nsInit εNS D)ᵀ)ᵀ

theorem nsMap_def {m n : ℕ} (εNS : ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    nsMap εNS D =
      if m ≤ n then nsStep^[5] (nsInit εNS D)
      else (nsStep^[5] (nsInit εNS D)ᵀ)ᵀ := by rfl

/-- One Newton-Schulz step commutes with matrix transposition: `nsStep Xᵀ = (nsStep X)ᵀ`. -/
theorem nsStep_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    nsStep Xᵀ = (nsStep X)ᵀ := by
  rw [nsStep_def, nsStep_def]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- `nsMap` equals five un-transposed `nsStep` iterations on `nsInit` for all shapes `m × n`. -/
theorem nsMap_eq_iterate {m n : ℕ} (εNS : ℝ) (D : Matrix (Fin m) (Fin n) ℝ) :
    nsMap εNS D = nsStep^[5] (nsInit εNS D) := by
  rw [nsMap_def]
  split_ifs with h
  · rfl
  · have h5 : ∀ k : ℕ, ∀ X : Matrix (Fin m) (Fin n) ℝ,
        (nsStep^[k] Xᵀ)ᵀ = nsStep^[k] X := fun k ↦ by
      induction k with
      | zero => intro X; simp
      | succ k ih =>
        intro X
        rw [Function.iterate_succ_apply, nsStep_transpose, ih, ← Function.iterate_succ_apply]
    exact h5 5 (nsInit εNS D)

end NewtonSchulz

/-! ### 4. Row Views, Cosines, and Alignment Scores -/

section Alignment

/-- Euclidean `L²` view of the `r`-th row of `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A r)

theorem rowVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    rowVec A r = WithLp.toLp 2 (A r) := by rfl

@[simp]
theorem rowVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (j : Fin n) :
    (rowVec A r).ofLp j = A r j := by rfl

@[simp]
theorem rowVec_zero {m n : ℕ} (r : Fin m) :
    rowVec (0 : Matrix (Fin m) (Fin n) ℝ) r = 0 := by
  ext j; simp [rowVec_def]

@[simp]
theorem rowVec_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    rowVec (A - B) r = rowVec A r - rowVec B r := by
  ext j; simp [rowVec_def]

@[simp]
theorem rowVec_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    rowVec (A + B) r = rowVec A r + rowVec B r := by
  ext j; simp [rowVec_def]

/-- Squared Euclidean norms of rows sum to the squared Frobenius norm. -/
theorem sum_norm_sq_rowVec_eq_frobenius_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ r : Fin m, ‖rowVec A r‖ ^ 2 = ‖A‖ ^ 2 := by
  have hL : ∀ r : Fin m, ‖rowVec A r‖ ^ 2 = ∑ j : Fin n, A r j ^ 2 := fun r ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [rowVec_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hL]
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Each row's Euclidean norm is at most the matrix Frobenius norm. -/
theorem norm_rowVec_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    ‖rowVec A r‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← sum_norm_sq_rowVec_eq_frobenius_sq A]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖rowVec A i‖) (Finset.mem_univ r)

/-- Exact unstabilized cosine `⟨x, y⟩ / (‖x‖ ‖y‖)` in a real inner product space. -/
noncomputable def rawCosine {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (x y : E') : ℝ :=
  ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)

theorem rawCosine_def {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (x y : E') :
    rawCosine x y = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := by rfl

/-- Stabilized cosine `cos_ε(x, y) = ⟨x, y⟩ / (‖x‖ ‖y‖ + ε)` in a real inner product space. -/
noncomputable def smoothedCosine {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (εCos : ℝ) (x y : E') : ℝ :=
  ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖ + εCos)

theorem smoothedCosine_def {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (εCos : ℝ) (x y : E') :
    smoothedCosine εCos x y = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖ + εCos) := by rfl

/-- Expert matrix alignment score `a_e = [cos_ε(O_e, G_e)]_+ + ε_score`. -/
noncomputable def expertScore {m n : ℕ} (εCos εScore : ℝ)
    (O G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  max (smoothedCosine εCos O G) 0 + εScore

theorem expertScore_def {m n : ℕ} (εCos εScore : ℝ)
    (O G : Matrix (Fin m) (Fin n) ℝ) :
    expertScore εCos εScore O G = max (smoothedCosine εCos O G) 0 + εScore := by rfl

/-- Row alignment score `b_{er} = [cos_ε(O_{er}, G_{er})]_+ + ε_score`. -/
noncomputable def rowScore {m n : ℕ} (εCos εScore : ℝ)
    (O G : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) : ℝ :=
  max (smoothedCosine εCos (rowVec O r) (rowVec G r)) 0 + εScore

theorem rowScore_def {m n : ℕ} (εCos εScore : ℝ)
    (O G : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    rowScore εCos εScore O G r =
      max (smoothedCosine εCos (rowVec O r) (rowVec G r)) 0 + εScore := by rfl

end Alignment

/-! ### 5. Family Normalization, Row Factors, and Scalar Radius -/

section Factors

/-- Arithmetic mean over a finite family index type `ι`. -/
noncomputable def familyMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ e : ι, f e) / (Fintype.card ι : ℝ)

theorem familyMean_def {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    familyMean f = (∑ e : ι, f e) / (Fintype.card ι : ℝ) := by rfl

/-- Arithmetic mean over rows `Fin m`. -/
noncomputable def rowMean {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  (∑ r : Fin m, f r) / (m : ℝ)

theorem rowMean_def {m : ℕ} (f : Fin m → ℝ) :
    rowMean f = (∑ r : Fin m, f r) / (m : ℝ) := by rfl

/-- Normalized expert score `u_e = a_e / max(ā, ε_score)`. -/
noncomputable def normalizedExpertScore {ι : Type*} [Fintype ι] (εScore : ℝ)
    (a : ι → ℝ) (e : ι) : ℝ :=
  a e / max (familyMean a) εScore

theorem normalizedExpertScore_def {ι : Type*} [Fintype ι] (εScore : ℝ)
    (a : ι → ℝ) (e : ι) :
    normalizedExpertScore εScore a e = a e / max (familyMean a) εScore := by rfl

/-- Capped normalized expert score `v_e = min(1, u_e)`. -/
noncomputable def cappedNormalizedScore {ι : Type*} [Fintype ι] (εScore : ℝ)
    (a : ι → ℝ) (e : ι) : ℝ :=
  min 1 (normalizedExpertScore εScore a e)

theorem cappedNormalizedScore_def {ι : Type*} [Fintype ι] (εScore : ℝ)
    (a : ι → ℝ) (e : ι) :
    cappedNormalizedScore εScore a e = min 1 (normalizedExpertScore εScore a e) := by rfl

/-- Operational family factor `c_e = v_e / max(v̄, ε_score)`. -/
noncomputable def familyFactor {ι : Type*} [Fintype ι] (εScore : ℝ)
    (a : ι → ℝ) (e : ι) : ℝ :=
  cappedNormalizedScore εScore a e / max (familyMean (cappedNormalizedScore εScore a)) εScore

theorem familyFactor_def {ι : Type*} [Fintype ι] (εScore : ℝ)
    (a : ι → ℝ) (e : ι) :
    familyFactor εScore a e =
      cappedNormalizedScore εScore a e /
        max (familyMean (cappedNormalizedScore εScore a)) εScore := by rfl

/-- Capped expert score `ǎ_e = min(a_e, ā)`. -/
noncomputable def cappedExpertScore {ι : Type*} [Fintype ι] (a : ι → ℝ) (e : ι) : ℝ :=
  min (a e) (familyMean a)

theorem cappedExpertScore_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (e : ι) :
    cappedExpertScore a e = min (a e) (familyMean a) := by rfl

/-- Family mean `μ = (1/E) ∑_e min(a_e, ā)` of capped expert scores. -/
noncomputable def cappedFamilyMean {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  familyMean (cappedExpertScore a)

theorem cappedFamilyMean_def {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    cappedFamilyMean a = familyMean (cappedExpertScore a) := by rfl

/-- Literal capped-score form `c_e = ǎ_e / μ`. -/
noncomputable def familyFactorLiteral {ι : Type*} [Fintype ι] (a : ι → ℝ) (e : ι) : ℝ :=
  cappedExpertScore a e / cappedFamilyMean a

theorem familyFactorLiteral_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (e : ι) :
    familyFactorLiteral a e = cappedExpertScore a e / cappedFamilyMean a := by rfl

/-- Capped row score `q_{er} = min(1, b_{er} / b̄_e)`. -/
noncomputable def cappedRowScore {m : ℕ} (b : Fin m → ℝ) (r : Fin m) : ℝ :=
  min 1 (b r / rowMean b)

theorem cappedRowScore_def {m : ℕ} (b : Fin m → ℝ) (r : Fin m) :
    cappedRowScore b r = min 1 (b r / rowMean b) := by rfl

/-- Schedule-interpolated row factor `h_{er} = 1 + λ (q_{er} - 1)`. -/
noncomputable def rowFactor {m : ℕ} (lam : ℝ) (b : Fin m → ℝ) (r : Fin m) : ℝ :=
  1 + lam * (cappedRowScore b r - 1)

theorem rowFactor_def {m : ℕ} (lam : ℝ) (b : Fin m → ℝ) (r : Fin m) :
    rowFactor lam b r = 1 + lam * (cappedRowScore b r - 1) := by rfl

/-- Scalar radius `α_e` from row factors `h` and orthogonalized matrix `O` with floor `τ ≥ 0`. -/
noncomputable def scalarRadius {m n : ℕ} (τ : ℝ) (h : Fin m → ℝ)
    (O : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if 0 < ‖O‖ ^ 2 then
    Real.sqrt ((∑ r : Fin m, h r ^ 2 * ‖rowVec O r‖ ^ 2) / max (‖O‖ ^ 2) (τ ^ 2))
  else 1

theorem scalarRadius_def {m n : ℕ} (τ : ℝ) (h : Fin m → ℝ)
    (O : Matrix (Fin m) (Fin n) ℝ) :
    scalarRadius τ h O =
      if 0 < ‖O‖ ^ 2 then
        Real.sqrt ((∑ r : Fin m, h r ^ 2 * ‖rowVec O r‖ ^ 2) / max (‖O‖ ^ 2) (τ ^ 2))
      else 1 := by rfl

/-- Row-weighted Frobenius norm `‖diag(h) O‖_F` equals `√(∑_r h_r² ‖O_r‖₂²)`. -/
theorem frobenius_norm_diagonal_mul {m n : ℕ} (h : Fin m → ℝ)
    (O : Matrix (Fin m) (Fin n) ℝ) :
    ‖Matrix.diagonal h * O‖ = Real.sqrt (∑ r : Fin m, h r ^ 2 * ‖rowVec O r‖ ^ 2) := by
  have hsq : ∑ r : Fin m, h r ^ 2 * ‖rowVec O r‖ ^ 2 =
      ∑ r : Fin m, ∑ j : Fin n, |(Matrix.diagonal h * O) r j| ^ (2 : ℝ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : ‖rowVec O r‖ ^ 2 = ∑ j : Fin n, O r j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [rowVec_apply, Real.norm_eq_abs, sq_abs]
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diagonal_mul, mul_pow, sq_abs]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.norm_eq_abs]
  exact congrArg Real.sqrt hsq.symm

/-- Radial map `Φ_{τ,h}(O) = (‖diag(h) O‖_F / max(‖O‖_F, τ)) O` (`0` for `O = 0`). -/
noncomputable def radiusMap {m n : ℕ} (τ : ℝ) (h : Fin m → ℝ)
    (O : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  if O = 0 then 0 else (‖Matrix.diagonal h * O‖ / max ‖O‖ τ) • O

theorem radiusMap_def {m n : ℕ} (τ : ℝ) (h : Fin m → ℝ)
    (O : Matrix (Fin m) (Fin n) ℝ) :
    radiusMap τ h O =
      if O = 0 then 0 else (‖Matrix.diagonal h * O‖ / max ‖O‖ τ) • O := by rfl

end Factors

/-! ### 6. Compass Update, AdamW, and Full Training Step -/

section Updates

/-- Complete Compass expert matrix update `V_e = s c_e α_e O_e`. -/
noncomputable def compassUpdate {ι : Type*} [Fintype ι] {m n : ℕ}
    (εCos εScore τ lam s : ℝ) (O G : ι → Matrix (Fin m) (Fin n) ℝ) (e : ι) :
    Matrix (Fin m) (Fin n) ℝ :=
  let a : ι → ℝ := fun j ↦ expertScore εCos εScore (O j) (G j)
  let b : Fin m → ℝ := fun r ↦ rowScore εCos εScore (O e) (G e) r
  let c : ℝ := familyFactor εScore a e
  let h : Fin m → ℝ := rowFactor lam b
  let α : ℝ := scalarRadius τ h (O e)
  (s * c * α) • O e

theorem compassUpdate_def {ι : Type*} [Fintype ι] {m n : ℕ}
    (εCos εScore τ lam s : ℝ) (O G : ι → Matrix (Fin m) (Fin n) ℝ) (e : ι) :
    compassUpdate εCos εScore τ lam s O G e =
      (s * familyFactor εScore (fun j ↦ expertScore εCos εScore (O j) (G j)) e *
        scalarRadius τ (rowFactor lam (rowScore εCos εScore (O e) (G e))) (O e)) •
          O e := by rfl

/-- Decoupled weight-decay parameter update `W_{t+1} = (1 - η_t ω) W_t - η_t V_t`. -/
noncomputable def weightUpdate {m n : ℕ} (η ω : ℝ) (W V : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (1 - η * ω) • W - η • V

theorem weightUpdate_def {m n : ℕ} (η ω : ℝ) (W V : Matrix (Fin m) (Fin n) ℝ) :
    weightUpdate η ω W V = (1 - η * ω) • W - η • V := by rfl

/-- Momentum rule for attention and router matrices: heavy-ball (`M`) or Nesterov (`G + β M`). -/
inductive AuxMomentumRule : Type
  | heavyBall
  | nesterov
  deriving DecidableEq

/-- AdamW first and second moment updates `(m_t, v_t)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def adamwMoments {d : ℕ} (β₁ β₂ : ℝ)
    (mPrev vPrev g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (β₁ • mPrev + (1 - β₁) • g,
    β₂ • vPrev + (1 - β₂) • WithLp.toLp 2 (fun i ↦ g.ofLp i * g.ofLp i))

theorem adamwMoments_def {d : ℕ} (β₁ β₂ : ℝ)
    (mPrev vPrev g : EuclideanSpace ℝ (Fin d)) :
    adamwMoments β₁ β₂ mPrev vPrev g =
      (β₁ • mPrev + (1 - β₁) • g,
        β₂ • vPrev + (1 - β₂) • WithLp.toLp 2 (fun i ↦ g.ofLp i * g.ofLp i)) := by rfl

/-- One AdamW parameter step `(θ_{t+1}, m_t, v_t, τ_t)` with decoupled weight decay. -/
noncomputable def adamwUpdate {d : ℕ} (hasGrad : Bool) (ηAux ω β₁ β₂ εA : ℝ)
    (τPrev : ℕ) (θ mPrev vPrev g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℕ :=
  if hasGrad then
    let τ : ℕ := τPrev + 1
    let mv := adamwMoments β₁ β₂ mPrev vPrev g
    let mHat : EuclideanSpace ℝ (Fin d) := (1 / (1 - β₁ ^ τ)) • mv.1
    let vHat : EuclideanSpace ℝ (Fin d) := (1 / (1 - β₂ ^ τ)) • mv.2
    let step : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ mHat.ofLp i / (Real.sqrt (vHat.ofLp i) + εA))
    ((1 - ηAux * ω) • θ - ηAux • step, mv.1, mv.2, τ)
  else
    (θ, mPrev, vPrev, τPrev)

theorem adamwUpdate_def {d : ℕ} (hasGrad : Bool) (ηAux ω β₁ β₂ εA : ℝ)
    (τPrev : ℕ) (θ mPrev vPrev g : EuclideanSpace ℝ (Fin d)) :
    adamwUpdate hasGrad ηAux ω β₁ β₂ εA τPrev θ mPrev vPrev g =
      if hasGrad then
        let τ : ℕ := τPrev + 1
        let mv := adamwMoments β₁ β₂ mPrev vPrev g
        let mHat : EuclideanSpace ℝ (Fin d) := (1 / (1 - β₁ ^ τ)) • mv.1
        let vHat : EuclideanSpace ℝ (Fin d) := (1 / (1 - β₂ ^ τ)) • mv.2
        let step : EuclideanSpace ℝ (Fin d) :=
          WithLp.toLp 2 (fun i ↦ mHat.ofLp i / (Real.sqrt (vHat.ofLp i) + εA))
        ((1 - ηAux * ω) • θ - ηAux • step, mv.1, mv.2, τ)
      else
        (θ, mPrev, vPrev, τPrev) := by rfl

/-- One training step of Compass on an expert family (Algorithm 1): updates momentum and
weights only for experts receiving tokens (`hasGrad e = true`), measuring family and row
alignment on the orthogonalized Nesterov updates `O_e = N₅(D_e)`. -/
noncomputable def compassFamilyStep {E m n : ℕ} (β ω η εNS εCos εScore τ lam s : ℝ)
    (hasGrad : Fin E → Bool) (W Mprev G : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    (Fin E → Matrix (Fin m) (Fin n) ℝ) × (Fin E → Matrix (Fin m) (Fin n) ℝ) :=
  let Mnew : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦
    if hasGrad e then momentumUpdate β (Mprev e) (G e) else Mprev e
  let Oactive : {e : Fin E // hasGrad e = true} → Matrix (Fin m) (Fin n) ℝ := fun e ↦
    nsMap εNS (nesterovDir β (Mprev e.1) (G e.1))
  let Gactive : {e : Fin E // hasGrad e = true} → Matrix (Fin m) (Fin n) ℝ := fun e ↦ G e.1
  let Wnew : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦
    if h : hasGrad e = true then
      weightUpdate η ω (W e) (compassUpdate εCos εScore τ lam s Oactive Gactive ⟨e, h⟩)
    else W e
  (Wnew, Mnew)

theorem compassFamilyStep_def {E m n : ℕ} (β ω η εNS εCos εScore τ lam s : ℝ)
    (hasGrad : Fin E → Bool) (W Mprev G : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    compassFamilyStep β ω η εNS εCos εScore τ lam s hasGrad W Mprev G =
      (fun e ↦
        if h : hasGrad e = true then
          weightUpdate η ω (W e)
            (compassUpdate εCos εScore τ lam s
              (fun j : {j : Fin E // hasGrad j = true} ↦
                nsMap εNS (nesterovDir β (Mprev j.1) (G j.1)))
              (fun j : {j : Fin E // hasGrad j = true} ↦ G j.1) ⟨e, h⟩)
        else W e,
      fun e ↦ if hasGrad e then momentumUpdate β (Mprev e) (G e) else Mprev e) := by rfl

/-- One training step of Compass on an attention or router matrix (Algorithm 1). -/
noncomputable def compassAuxMatrixStep {p q : ℕ} (rule : AuxMomentumRule) (hasGrad : Bool)
    (β ω η εNS s : ℝ) (W Mprev G : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ × Matrix (Fin p) (Fin q) ℝ :=
  if hasGrad then
    let M := momentumUpdate β Mprev G
    let dir := match rule with
      | .heavyBall => M
      | .nesterov => nesterovDir β Mprev G
    (weightUpdate η ω W (s • nsMap εNS dir), M)
  else
    (W, Mprev)

theorem compassAuxMatrixStep_def {p q : ℕ} (rule : AuxMomentumRule) (hasGrad : Bool)
    (β ω η εNS s : ℝ) (W Mprev G : Matrix (Fin p) (Fin q) ℝ) :
    compassAuxMatrixStep rule hasGrad β ω η εNS s W Mprev G =
      if hasGrad then
        let M := momentumUpdate β Mprev G
        let dir := match rule with
          | .heavyBall => M
          | .nesterov => nesterovDir β Mprev G
        (weightUpdate η ω W (s • nsMap εNS dir), M)
      else
        (W, Mprev) := by rfl

end Updates

end Papers.arxiv_2610_04140
