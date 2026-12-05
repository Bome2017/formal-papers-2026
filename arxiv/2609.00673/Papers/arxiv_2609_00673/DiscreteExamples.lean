module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.FiniteStepAndPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Concrete Discrete General Helices, Counterexamples, and Planar Benchmarks

Formalization of the discrete examples and counterexamples from `arXiv:2609.00673` under standard
Lean axioms:
- Section 1 (Tellier unsigned-vs-signed counterexample): `tellierAlternatingPolygon`
- Section 2 (`\label{fig:frenet-frame}`): `turningAngle_frameBasicPolygon_zero_approx`
- Section 3 (`\label{ex:indicatrix}`, `\label{ex:symmetric-visual-helix}`,
  `\label{ex:conserved-benchmark}`): `symmetricHelixPolygon`
- Section 4.1 (`\label{rem:cross-multiplication}`): `crossMultX`, `crossMultPhi`,
  `crossMultPolygon`
- Section 4.2 (`\label{ex:nonconstant-helix}`, `\label{fig:phase-parametrisation}`,
  `\label{ex:compat-rotation}`, `\label{rem:length-independence}`): `nonconstantHelixPolygon`,
  `nonconstantRescaledPolygon`
- Section 5 (`\label{ex:planar}`): `planarConvexPolygon`, `planarReversingPolygon`

-/

@[expose] public section

namespace Papers.arxiv_2609_00673

open Matrix WithLp
open scoped EuclideanSpace Real RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section Helpers

private lemma norm_toLp_sq_eq (a b c r : ℝ) (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 + c ^ 2 = r) :
    ‖toLp 2 ![a, b, c]‖ = √r := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt hr]
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma norm_toLp_fin3 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖toLp 2 ![x, y, z]‖ = 1 := by simpa using norm_toLp_sq_eq x y z 1 zero_le_one h

private lemma inner_toLp_fin3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪toLp 2 ![x₁, y₁, z₁], toLp 2 ![x₂, y₂, z₂]⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [dotProduct, Fin.sum_univ_three]; ring

private lemma cross3_toLp_fin3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    InnerProductGeometry.cross3 (toLp 2 ![x₁, y₁, z₁]) (toLp 2 ![x₂, y₂, z₂]) =
      toLp 2 ![y₁ * z₂ - z₁ * y₂, z₁ * x₂ - x₁ * z₂, x₁ * y₂ - y₁ * x₂] := by
  ext k; fin_cases k <;> simp [InnerProductGeometry.cross3_apply_zero,
    InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_two]

private lemma prevEdgeIdx_eq {n : ℕ} (i : Fin (n - 1)) :
    prevEdgeIdx i = ⟨i.1, Nat.lt_of_lt_pred i.2⟩ := Fin.ext (prevEdgeIdx_val i)
private lemma currEdgeIdx_eq {n : ℕ} (i : Fin (n - 1)) :
    currEdgeIdx i = ⟨i.1 + 1, by omega⟩ := Fin.ext (currEdgeIdx_val i)
private lemma prevFrameIdx_eq {n : ℕ} (j : Fin (n - 2)) :
    prevFrameIdx j = ⟨j.1, by omega⟩ := Fin.ext (prevFrameIdx_val j)
private lemma currFrameIdx_eq {n : ℕ} (j : Fin (n - 2)) :
    currFrameIdx j = ⟨j.1 + 1, by omega⟩ := Fin.ext (currFrameIdx_val j)
private lemma leftTorsionIdx_eq {n : ℕ} (k : Fin (n - 3)) :
    leftTorsionIdx k = ⟨k.1, by omega⟩ := Fin.ext (leftTorsionIdx_val k)
private lemma rightTorsionIdx_eq {n : ℕ} (k : Fin (n - 3)) :
    rightTorsionIdx k = ⟨k.1 + 1, by omega⟩ := Fin.ext (rightTorsionIdx_val k)

private lemma polygonFromTangents_unit_succ {n : ℕ} (T : Fin n → ℝ³) (i : Fin n) :
    polygonFromTangents 0 (fun _ => 1) T i.succ =
      polygonFromTangents 0 (fun _ => 1) T i.castSucc + T i := by
  have h := edgeVec_polygonFromTangents (0 : ℝ³) (fun _ => 1) T i
  rw [edgeVec_def, one_smul, sub_eq_iff_eq_add] at h; rw [h, add_comm]

private lemma pft_zero_toLp {n : ℕ} (T : Fin n → ℝ³) :
    polygonFromTangents 0 (fun _ => 1) T 0 = toLp 2 ![0, 0, 0] := by
  rw [polygonFromTangents_zero]; ext k; fin_cases k <;> rfl

private lemma pft_step_toLp {n : ℕ} {T : Fin n → ℝ³} (i : Fin n) (j k : Fin (n + 1))
    (a₃ b₃ c₃ : ℝ) {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hj : j = i.succ) (hk : k = i.castSucc)
    (hp : polygonFromTangents 0 (fun _ => 1) T k = toLp 2 ![a₁, b₁, c₁])
    (ht : T i = toLp 2 ![a₂, b₂, c₂]) (hs : a₁ + a₂ = a₃ ∧ b₁ + b₂ = b₃ ∧ c₁ + c₂ = c₃) :
    polygonFromTangents 0 (fun _ => 1) T j = toLp 2 ![a₃, b₃, c₃] := by
  subst hj hk; rw [polygonFromTangents_unit_succ, hp, ht]
  ext m; fin_cases m <;> simp [hs.1, hs.2.1, hs.2.2]

private lemma hasNonzeroEdges_polygonFromTangents_unit {n : ℕ} {T : Fin n → ℝ³}
    (hT : ∀ i : Fin n, ‖T i‖ = 1) :
    HasNonzeroEdges (polygonFromTangents 0 (fun _ => 1) T) := by
  rw [hasNonzeroEdges_iff]; intro i
  rw [← norm_pos_iff, edgeVec_polygonFromTangents, one_smul, hT i]; exact one_pos

private lemma unitEdgeTangent_polygonFromTangents_unit {n : ℕ} {T : Fin n → ℝ³}
    (hT : ∀ i : Fin n, ‖T i‖ = 1) (i : Fin n) :
    unitEdgeTangent (polygonFromTangents 0 (fun _ => 1) T) i = T i := by
  rw [unitEdgeTangent_def, edgeLength_def, edgeVec_polygonFromTangents, one_smul, hT i, inv_one,
    one_smul]

private lemma isFrenetPolygonalCurve_polygonFromTangents_unit {n : ℕ} {T : Fin n → ℝ³}
    (hT : ∀ i : Fin n, ‖T i‖ = 1)
    (hdot : ∀ i : Fin (n - 1), |⟪T (prevEdgeIdx i), T (currEdgeIdx i)⟫| < 1) :
    IsFrenetPolygonalCurve (polygonFromTangents 0 (fun _ => 1) T) := by
  rw [isFrenetPolygonalCurve_iff_abs_inner_lt_one]
  refine ⟨hasNonzeroEdges_polygonFromTangents_unit hT, fun i => ?_⟩
  rw [unitEdgeTangent_polygonFromTangents_unit hT, unitEdgeTangent_polygonFromTangents_unit hT]
  exact hdot i

private lemma isFrenetPolygonalCurve_fin4 {T : Fin 4 → ℝ³} (hT : ∀ i : Fin 4, ‖T i‖ = 1)
    (h0 : |⟪T 0, T 1⟫| < 1) (h1 : |⟪T 1, T 2⟫| < 1) (h2 : |⟪T 2, T 3⟫| < 1) :
    IsFrenetPolygonalCurve (polygonFromTangents 0 (fun _ => 1) T) := by
  refine isFrenetPolygonalCurve_polygonFromTangents_unit hT fun i => ?_
  rw [prevEdgeIdx_eq, currEdgeIdx_eq]; fin_cases i <;> [exact h0; exact h1; exact h2]

private lemma discreteBinormal_polygonFromTangents_toLp {n : ℕ} {T : Fin n → ℝ³}
    (hT : ∀ m : Fin n, ‖T m‖ = 1) (i : Fin (n - 1))
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} (h1 : T (prevEdgeIdx i) = toLp 2 ![x₁, y₁, z₁])
    (h2 : T (currEdgeIdx i) = toLp 2 ![x₂, y₂, z₂]) (a b c k r : ℝ) (hk : 0 < k)
    (h : y₁ * z₂ - z₁ * y₂ = k * a ∧ z₁ * x₂ - x₁ * z₂ = k * b ∧
      x₁ * y₂ - y₁ * x₂ = k * c ∧ a ^ 2 + b ^ 2 + c ^ 2 = r) :
    discreteBinormal (polygonFromTangents 0 (fun _ => 1) T) i = (√r)⁻¹ • toLp 2 ![a, b, c] := by
  have hc : InnerProductGeometry.cross3
      (unitEdgeTangent (polygonFromTangents 0 (fun _ => 1) T) (prevEdgeIdx i))
      (unitEdgeTangent (polygonFromTangents 0 (fun _ => 1) T) (currEdgeIdx i)) =
      k • toLp 2 ![a, b, c] := by
    rw [unitEdgeTangent_polygonFromTangents_unit hT, unitEdgeTangent_polygonFromTangents_unit hT,
      h1, h2, cross3_toLp_fin3]
    ext j; fin_cases j <;> simp [h.1, h.2.1, h.2.2.1]
  rw [discreteBinormal_def, hc, norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_smul,
    norm_toLp_sq_eq a b c r (by rw [← h.2.2.2]; positivity) h.2.2.2, mul_inv,
    mul_comm k⁻¹ (√r)⁻¹, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]

private lemma db_xy_unit {T : Fin 4 → ℝ³} (hT : ∀ m : Fin 4, ‖T m‖ = 1) (i : Fin 3)
    {x₁ y₁ x₂ y₂ : ℝ} (s : ℝ) (h1 : T (prevEdgeIdx i) = toLp 2 ![x₁, y₁, 0])
    (h2 : T (currEdgeIdx i) = toLp 2 ![x₂, y₂, 0]) (hs : x₁ * y₂ - y₁ * x₂ = s ∧ s ^ 2 = 1) :
    discreteBinormal (polygonFromTangents 0 (fun _ => 1) T) i = toLp 2 ![0, 0, s] := by
  simpa using discreteBinormal_polygonFromTangents_toLp hT i h1 h2 0 0 s 1 1 one_pos
    ⟨by simp, by simp, by simp [hs.1], by simp [hs.2]⟩

private lemma tan_half_arccos_eq_sqrt_aux {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    Real.tan (Real.arccos c / 2) = √((1 - c) / (1 + c)) := by
  have hθ0 := Real.arccos_nonneg c
  have hθpi : Real.arccos c < π := lt_of_le_of_ne (Real.arccos_le_pi c) fun h => by
    have hc := congrArg Real.cos h; rw [Real.cos_arccos (by linarith) hc2, Real.cos_pi] at hc
    linarith
  have hhalf : 0 < Real.cos (Real.arccos c / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin : Real.sin (Real.arccos c / 2) ^ 2 = (1 - c) / 2 := by
    have h2 := Real.cos_two_mul (Real.arccos c / 2)
    rw [show 2 * (Real.arccos c / 2) = Real.arccos c by ring,
      Real.cos_arccos (by linarith) hc2, Real.cos_sq'] at h2; linarith
  have hcos : Real.cos (Real.arccos c / 2) ^ 2 = (1 + c) / 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.arccos c / 2)]
  have htan : 0 ≤ Real.tan (Real.arccos c / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) hhalf.le
  refine (sq_eq_sq₀ htan (Real.sqrt_nonneg _)).mp ?_
  rw [Real.tan_eq_sin_div_cos, div_pow, hsin, hcos,
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  field_simp [show (1 + c) ≠ 0 by linarith]

private lemma complex_arg_eq_arctan_aux {a b : ℝ} (ha : 0 < a) :
    Complex.arg ⟨a, b⟩ = Real.arctan (b / a) := by
  let θ := Real.arctan (b / a); let s := √(1 + (b / a) ^ 2)
  have hθ := Real.arctan_mem_Ioo (b / a); have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hz : (⟨a, b⟩ : ℂ) = ((a * s : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    have hc : a * s * Real.cos θ = a := by
      dsimp [θ]; rw [Real.cos_arctan]; change a * s * (1 / s) = a; field_simp [hs.ne']
    have hs' : a * s * Real.sin θ = b := by
      dsimp [θ]; rw [Real.sin_arctan]; change a * s * (b / a / s) = b
      field_simp [ha.ne', hs.ne']
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs']
  rw [hz]; exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos ha hs)
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

private lemma torsionAngle_polygonFromTangents_arctan {n : ℕ} {T : Fin n → ℝ³}
    (hTnorm : ∀ m : Fin n, ‖T m‖ = 1) (j : Fin (n - 2))
    {c₀ c₁ a₀ b₀ d₀ a₁ b₁ d₁ tx ty tz q : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hB₀ : discreteBinormal (polygonFromTangents 0 (fun _ => 1) T) (prevFrameIdx j) =
      c₀ • toLp 2 ![a₀, b₀, d₀])
    (hB₁ : discreteBinormal (polygonFromTangents 0 (fun _ => 1) T) (currFrameIdx j) =
      c₁ • toLp 2 ![a₁, b₁, d₁])
    (hT : T (currEdgeIdx (prevFrameIdx j)) = toLp 2 ![tx, ty, tz])
    (h : 0 < a₁ * a₀ + b₁ * b₀ + d₁ * d₀ ∧
      -(a₁ * (b₀ * tz - d₀ * ty) + b₁ * (d₀ * tx - a₀ * tz) +
        d₁ * (a₀ * ty - b₀ * tx)) / (a₁ * a₀ + b₁ * b₀ + d₁ * d₀) = q) :
    torsionAngle (polygonFromTangents 0 (fun _ => 1) T) j = Real.arctan q := by
  let P := polygonFromTangents 0 (fun _ => 1) T
  have hz : (⟨⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫,
      -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫⟩ : ℂ) =
      ((c₁ * c₀ : ℝ) : ℂ) * ⟨a₁ * a₀ + b₁ * b₀ + d₁ * d₀, -(a₁ * (b₀ * tz - d₀ * ty) +
        b₁ * (d₀ * tx - a₀ * tz) + d₁ * (a₀ * ty - b₀ * tx))⟩ := by
    rw [discreteNormal_def, hB₁, hB₀, InnerProductGeometry.cross3_smul_left,
      unitEdgeTangent_polygonFromTangents_unit hTnorm, hT, cross3_toLp_fin3]
    apply Complex.ext <;> simp [real_inner_smul_left, real_inner_smul_right, inner_toLp_fin3] <;>
      ring
  rw [torsionAngle_def, hz, Complex.arg_real_mul _ (mul_pos hc₁ hc₀),
    complex_arg_eq_arctan_aux h.1, h.2]

private lemma torsionAngle_eq_zero_of_binormal_eq {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (j : Fin (n - 2)) {b : ℝ³} (hb : ‖b‖ = 1) (h0 : discreteBinormal P (prevFrameIdx j) = b)
    (h1 : discreteBinormal P (currFrameIdx j) = b) : torsionAngle P j = 0 := by
  have hBN : ⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫ = 0 := by
    rw [h1, ← h0, inner_discreteBinormal_discreteNormal]
  rw [torsionAngle_def, hBN, neg_zero, h1, h0, real_inner_self_eq_norm_sq, hb, one_pow]
  exact Complex.arg_eq_zero_iff.mpr ⟨by norm_num, rfl⟩

private lemma finiteStepLeftQuotient_eq_of_compat {n : ℕ} {x : Fin (n - 1) → ℝ}
    {φ : Fin (n - 2) → ℝ} {y : Fin (n - 1) → ℝ} (hy : IsCompatibleRotationSeq x φ y)
    (hsin : ∀ j : Fin (n - 2), Real.sin (φ j) ≠ 0) (j : Fin (n - 2)) :
    y (currFrameIdx j) = finiteStepLeftQuotient x φ j := by
  have hj := hy j; have hs := hsin j
  rw [finiteStepLeftQuotient_def]; field_simp [hs]; linarith [hj.1]

private lemma finiteStepRightQuotient_eq_of_compat {n : ℕ} {x : Fin (n - 1) → ℝ}
    {φ : Fin (n - 2) → ℝ} {y : Fin (n - 1) → ℝ} (hy : IsCompatibleRotationSeq x φ y)
    (hsin : ∀ j : Fin (n - 2), Real.sin (φ j) ≠ 0) (j : Fin (n - 2)) :
    y (prevFrameIdx j) = finiteStepRightQuotient x φ j := by
  have hj := hy j; have hs := hsin j
  rw [finiteStepRightQuotient_def]
  have hy2 : y (currFrameIdx j) = (x (prevFrameIdx j) + x (currFrameIdx j) * Real.cos (φ j)) /
      Real.sin (φ j) := by field_simp [hs]; linarith [hj.1]
  rw [hj.2, hy2]; field_simp [hs]
  linear_combination x (currFrameIdx j) * Real.sin_sq_add_cos_sq (φ j)

private lemma finiteStep_of_isCompatibleRotationSeq {n : ℕ} {x : Fin (n - 1) → ℝ}
    {φ : Fin (n - 2) → ℝ} {y : Fin (n - 1) → ℝ} (hy : IsCompatibleRotationSeq x φ y)
    (hsin : ∀ j : Fin (n - 2), Real.sin (φ j) ≠ 0) (k : Fin (n - 3)) :
    finiteStepRightQuotient x φ (rightTorsionIdx k) =
      finiteStepLeftQuotient x φ (leftTorsionIdx k) := by
  rw [← finiteStepRightQuotient_eq_of_compat hy hsin (rightTorsionIdx k),
    ← finiteStepLeftQuotient_eq_of_compat hy hsin (leftTorsionIdx k), currFrameIdx_leftTorsionIdx]

private lemma not_nonOrthogonal_of_opp_tangents {n : ℕ} {T : Fin n → ℝ³}
    (hT : ∀ i : Fin n, ‖T i‖ = 1) (i₀ i₁ : Fin n) (hopp : T i₁ = -T i₀) :
    ¬ IsNonOrthogonalDiscreteGeneralHelix (polygonFromTangents 0 (fun _ => 1) T) := by
  rintro ⟨U, -, c, hc0, hc⟩; have h0 := hc i₀; have h1 := hc i₁
  simp only [unitEdgeTangent_polygonFromTangents_unit hT] at h0 h1
  rw [hopp, inner_neg_left, h0] at h1; exact hc0 (by linarith)

private noncomputable def cosTerm (r : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * r ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ)

private noncomputable def sinTerm (r : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * r ^ (2 * n + 1) / ((Nat.factorial (2 * n + 1) : ℕ) : ℝ)

private lemma cosTerm_pair_nonneg {r : ℝ} (hr : r ^ 2 ≤ 1) (k : ℕ) :
    0 ≤ cosTerm r (2 * k) + cosTerm r (2 * k + 1) := by
  dsimp only [cosTerm]
  have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, h1, one_mul]
  rw [h1, h2, one_mul, neg_one_mul, neg_div, ← sub_eq_add_neg, sub_nonneg]
  have hfac : ((Nat.factorial (2 * (2 * k)) : ℕ) : ℝ) ≤
      ((Nat.factorial (2 * (2 * k + 1)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfpos : (0 : ℝ) < (Nat.factorial (2 * (2 * k)) : ℕ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow : 0 ≤ r ^ (2 * (2 * k)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _
  refine div_le_div₀ hpow ?_ hfpos hfac
  rw [show 2 * (2 * k + 1) = 2 * (2 * k) + 2 by ring, pow_add]
  exact mul_le_of_le_one_right hpow hr

private lemma cosTerm_odd_pair_nonpos {r : ℝ} (hr : r ^ 2 ≤ 1) (k : ℕ) :
    cosTerm r (2 * k + 1) + cosTerm r (2 * k + 2) ≤ 0 := by
  dsimp only [cosTerm]
  have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (2 * k + 2) = 1 := by rw [pow_succ, h1]; norm_num
  rw [h1, h2, neg_one_mul, one_mul, neg_div, neg_add_le_iff_le_add, add_zero]
  have hfac : ((Nat.factorial (2 * (2 * k + 1)) : ℕ) : ℝ) ≤
      ((Nat.factorial (2 * (2 * k + 2)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfpos : (0 : ℝ) < (Nat.factorial (2 * (2 * k + 1)) : ℕ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow : 0 ≤ r ^ (2 * (2 * k + 1)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _
  refine div_le_div₀ hpow ?_ hfpos hfac
  rw [show 2 * (2 * k + 2) = 2 * (2 * k + 1) + 2 by ring, pow_add]
  exact mul_le_of_le_one_right hpow hr

private lemma sinTerm_pair_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ 1) (k : ℕ) :
    0 ≤ sinTerm r (2 * k) + sinTerm r (2 * k + 1) := by
  dsimp only [sinTerm]
  have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, h1, one_mul]
  rw [h1, h2, one_mul, neg_one_mul, neg_div, ← sub_eq_add_neg, sub_nonneg]
  have hfac : ((Nat.factorial (2 * (2 * k) + 1) : ℕ) : ℝ) ≤
      ((Nat.factorial (2 * (2 * k + 1) + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfpos : (0 : ℝ) < (Nat.factorial (2 * (2 * k) + 1) : ℕ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine div_le_div₀ (pow_nonneg hr0 _) ?_ hfpos hfac
  rw [show 2 * (2 * k + 1) + 1 = (2 * (2 * k) + 1) + 2 by ring, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr

private lemma sinTerm_odd_pair_nonpos {r : ℝ} (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ 1) (k : ℕ) :
    sinTerm r (2 * k + 1) + sinTerm r (2 * k + 2) ≤ 0 := by
  dsimp only [sinTerm]
  have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (2 * k + 2) = 1 := by rw [pow_succ, h1]; norm_num
  rw [h1, h2, neg_one_mul, one_mul, neg_div, neg_add_le_iff_le_add, add_zero]
  have hfac : ((Nat.factorial (2 * (2 * k + 1) + 1) : ℕ) : ℝ) ≤
      ((Nat.factorial (2 * (2 * k + 2) + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfpos : (0 : ℝ) < (Nat.factorial (2 * (2 * k + 1) + 1) : ℕ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine div_le_div₀ (pow_nonneg hr0 _) ?_ hfpos hfac
  rw [show 2 * (2 * k + 2) + 1 = (2 * (2 * k + 1) + 1) + 2 by ring, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr

private lemma even_seq_le_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hlim : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds L))
    (hpair : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1)) (K : ℕ) :
    ∑ n ∈ Finset.range (2 * K), f n ≤ L := by
  let u : ℕ → ℝ := fun k => ∑ n ∈ Finset.range (2 * k), f n
  have hmono : Monotone u := monotone_nat_of_le_succ fun k => by
    dsimp only [u]; rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [hpair k]
  have hsub : Filter.Tendsto u Filter.atTop (nhds L) :=
    hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  exact ge_of_tendsto hsub (Filter.eventually_atTop.mpr ⟨K, fun k hk => hmono hk⟩)

private lemma le_odd_seq_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hlim : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds L))
    (hpair : ∀ k : ℕ, f (2 * k + 1) + f (2 * k + 2) ≤ 0) (K : ℕ) :
    L ≤ ∑ n ∈ Finset.range (2 * K + 1), f n := by
  let u : ℕ → ℝ := fun k => ∑ n ∈ Finset.range (2 * k + 1), f n
  have hanti : Antitone u := antitone_nat_of_succ_le fun k => by
    dsimp only [u]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    linarith [hpair k]
  have hsub : Filter.Tendsto u Filter.atTop (nhds L) :=
    hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  exact le_of_tendsto hsub (Filter.eventually_atTop.mpr ⟨K, fun k hk => hanti hk⟩)

private lemma cos_partial6_le {r : ℝ} (hr : r ^ 2 ≤ 1) :
    ∑ n ∈ Finset.range 6, cosTerm r n ≤ Real.cos r :=
  even_seq_le_of_tendsto (Real.hasSum_cos r).tendsto_sum_nat (cosTerm_pair_nonneg hr) 3

private lemma cos_le_partial7 {r : ℝ} (hr : r ^ 2 ≤ 1) :
    Real.cos r ≤ ∑ n ∈ Finset.range 7, cosTerm r n :=
  le_odd_seq_of_tendsto (Real.hasSum_cos r).tendsto_sum_nat (cosTerm_odd_pair_nonpos hr) 3

private lemma sin_partial6_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ 1) :
    ∑ n ∈ Finset.range 6, sinTerm r n ≤ Real.sin r :=
  even_seq_le_of_tendsto (Real.hasSum_sin r).tendsto_sum_nat (sinTerm_pair_nonneg hr0 hr) 3

private lemma sin_le_partial7 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ 1) :
    Real.sin r ≤ ∑ n ∈ Finset.range 7, sinTerm r n :=
  le_odd_seq_of_tendsto (Real.hasSum_sin r).tendsto_sum_nat (sinTerm_odd_pair_nonpos hr0 hr) 3

private lemma cosTerm_range6 (r : ℝ) :
    ∑ n ∈ Finset.range 6, cosTerm r n =
      1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cosTerm,
    Nat.factorial]
  norm_num; ring

private lemma cosTerm_range7 (r : ℝ) :
    ∑ n ∈ Finset.range 7, cosTerm r n =
      1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 +
        r ^ 12 / 479001600 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cosTerm,
    Nat.factorial]
  norm_num; ring

private lemma sinTerm_range6 (r : ℝ) :
    ∑ n ∈ Finset.range 6, sinTerm r n =
      r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 - r ^ 11 / 39916800 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sinTerm,
    Nat.factorial]
  norm_num; ring

private lemma sinTerm_range7 (r : ℝ) :
    ∑ n ∈ Finset.range 7, sinTerm r n =
      r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 - r ^ 11 / 39916800 +
        r ^ 13 / 6227020800 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sinTerm,
    Nat.factorial]
  norm_num; ring

private lemma abs_arccos_sub_lt_of_cos (c a d : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    (hd : 0 ≤ d) (ha0 : 0 < a - d) (ha1 : a + d ≤ 1)
    (hlo : 1 - (a + d) ^ 2 / 2 + (a + d) ^ 4 / 24 - (a + d) ^ 6 / 720 +
        (a + d) ^ 8 / 40320 - (a + d) ^ 10 / 3628800 + (a + d) ^ 12 / 479001600 < c)
    (hhi : c < 1 - (a - d) ^ 2 / 2 + (a - d) ^ 4 / 24 - (a - d) ^ 6 / 720 +
        (a - d) ^ 8 / 40320 - (a - d) ^ 10 / 3628800) :
    |Real.arccos c - a| < d := by
  have hpi := Real.pi_gt_three
  have hm_sq : (a - d) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp_sq : (a + d) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hcos_hi : Real.cos (a + d) < c :=
    ((cos_le_partial7 hp_sq).trans_eq (cosTerm_range7 (a + d))).trans_lt hlo
  have hcos_lo : c < Real.cos (a - d) :=
    hhi.trans_le ((cosTerm_range6 (a - d)).symm.trans_le (cos_partial6_le hm_sq))
  have hlt1 : a - d < Real.arccos c := by
    rw [← Real.arccos_cos (x := a - d) (by linarith) (by linarith)]
    exact Real.strictAntiOn_arccos ⟨hc1, hc2⟩ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hcos_lo
  have hlt2 : Real.arccos c < a + d := by
    rw [← Real.arccos_cos (x := a + d) (by linarith) (by linarith)]
    exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ ⟨hc1, hc2⟩ hcos_hi
  rw [abs_lt]; constructor <;> linarith

private lemma abs_arctan_sub_lt_of_sin_cos (x a d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (ha0 : 0 ≤ a - d) (ha1 : a + d ≤ 1)
    (hlo : (a - d) - (a - d) ^ 3 / 6 + (a - d) ^ 5 / 120 - (a - d) ^ 7 / 5040 +
        (a - d) ^ 9 / 362880 - (a - d) ^ 11 / 39916800 + (a - d) ^ 13 / 6227020800 <
        x * (1 - (a - d) ^ 2 / 2 + (a - d) ^ 4 / 24 - (a - d) ^ 6 / 720 +
          (a - d) ^ 8 / 40320 - (a - d) ^ 10 / 3628800))
    (hhi : x * (1 - (a + d) ^ 2 / 2 + (a + d) ^ 4 / 24 - (a + d) ^ 6 / 720 +
        (a + d) ^ 8 / 40320 - (a + d) ^ 10 / 3628800 + (a + d) ^ 12 / 479001600) <
        (a + d) - (a + d) ^ 3 / 6 + (a + d) ^ 5 / 120 - (a + d) ^ 7 / 5040 +
          (a + d) ^ 9 / 362880 - (a + d) ^ 11 / 39916800) :
    |Real.arctan x - a| < d := by
  have hpi := Real.pi_gt_three
  have hm_sq : (a - d) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp_sq : (a + d) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hca : 0 < Real.cos (a - d) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcb : 0 < Real.cos (a + d) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_a := (sin_le_partial7 ha0 hm_sq).trans_eq (sinTerm_range7 (a - d))
  have hcos_a := (cosTerm_range6 (a - d)).symm.trans_le (cos_partial6_le hm_sq)
  have hsin_b := (sinTerm_range6 (a + d)).symm.trans_le (sin_partial6_le (by linarith) hp_sq)
  have hcos_b := (cos_le_partial7 hp_sq).trans_eq (cosTerm_range7 (a + d))
  have hxa : Real.tan (a - d) < x := by
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hca]
    calc Real.sin (a - d) ≤ _ := hsin_a
      _ < x * _ := hlo
      _ ≤ x * Real.cos (a - d) := mul_le_mul_of_nonneg_left hcos_a hx
  have hxb : x < Real.tan (a + d) := by
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcb]
    calc x * Real.cos (a + d) ≤ x * _ := mul_le_mul_of_nonneg_left hcos_b hx
      _ < _ := hhi
      _ ≤ Real.sin (a + d) := hsin_b
  have h1 : a - d < Real.arctan x := by
    rw [← Real.arctan_tan (x := a - d) (by linarith) (by linarith)]
    exact Real.arctan_lt_arctan_iff.mpr hxa
  have h2 : Real.arctan x < a + d := by
    rw [← Real.arctan_tan (x := a + d) (by linarith) (by linarith)]
    exact Real.arctan_lt_arctan_iff.mpr hxb
  rw [abs_lt]; constructor <;> linarith

/-- Verified numerical approximation for Figure~\ref{fig:frenet-frame} (`ex:frame-basic`):
$\theta_1 = \arccos(109/125) \approx 0.5115$. -/
theorem turningAngle_frameBasicPolygon_zero_approx :
    |turningAngle frameBasicPolygon 0 - 0.5115| < 1e-4 := by
  rw [turningAngle_frameBasicPolygon_zero]
  exact abs_arccos_sub_lt_of_cos (109 / 125) 0.5115 1e-4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Helpers

section TellierCounterexample

/-- Four-edge alternating unit tangents with $\langle T_i, e_3 \rangle = (-1)^i \frac{3}{5}$. -/
noncomputable def tellierAlternatingTangents : Fin 4 → ℝ³ :=
  ![toLp 2 ![4 / 5, 0, 3 / 5], toLp 2 ![0, 4 / 5, -(3 / 5)],
    toLp 2 ![-(4 / 5), 0, 3 / 5], toLp 2 ![0, -(4 / 5), -(3 / 5)]]

/-- Unit-edge polygon generated by `tellierAlternatingTangents` starting at the origin. -/
noncomputable def tellierAlternatingPolygon : Fin 5 → ℝ³ :=
  polygonFromTangents 0 (fun _ => 1) tellierAlternatingTangents

/-- Every vector in `tellierAlternatingTangents` has unit Euclidean norm. -/
theorem norm_tellierAlternatingTangents (i : Fin 4) : ‖tellierAlternatingTangents i‖ = 1 := by
  fin_cases i <;> exact norm_toLp_fin3 _ _ _ (by norm_num)

/-- `tellierAlternatingPolygon` has nonzero edges. -/
theorem hasNonzeroEdges_tellierAlternatingPolygon : HasNonzeroEdges tellierAlternatingPolygon :=
  hasNonzeroEdges_polygonFromTangents_unit norm_tellierAlternatingTangents

/-- The unit edge tangents of `tellierAlternatingPolygon` match `tellierAlternatingTangents`. -/
theorem unitEdgeTangent_tellierAlternatingPolygon (i : Fin 4) :
    unitEdgeTangent tellierAlternatingPolygon i = tellierAlternatingTangents i :=
  unitEdgeTangent_polygonFromTangents_unit norm_tellierAlternatingTangents i

/-- `tellierAlternatingPolygon` is a Frenet polygonal curve. -/
theorem isFrenetPolygonalCurve_tellierAlternatingPolygon :
    IsFrenetPolygonalCurve tellierAlternatingPolygon := by
  refine isFrenetPolygonalCurve_fin4 norm_tellierAlternatingTangents ?_ ?_ ?_ <;>
    (simp [tellierAlternatingTangents, inner_toLp_fin3]; norm_num)

/-- Each tangent of `tellierAlternatingPolygon` satisfies $|\langle T_i, e_3 \rangle| = 3/5$. -/
theorem abs_inner_unitEdgeTangent_tellierAlternatingPolygon (i : Fin 4) :
    |⟪unitEdgeTangent tellierAlternatingPolygon i, toLp 2 ![0, 0, 1]⟫| = 3 / 5 := by
  rw [unitEdgeTangent_tellierAlternatingPolygon i]
  fin_cases i <;> simp [tellierAlternatingTangents, inner_toLp_fin3] <;> norm_num

/-- $e_3 = (0, 0, 1)$ is not a signed helical direction for `tellierAlternatingPolygon`. -/
theorem not_hasHelicalDirection_tellierAlternatingPolygon :
    ¬ HasHelicalDirection tellierAlternatingPolygon (toLp 2 ![0, 0, 1]) := by
  rintro ⟨-, c, hc⟩; have h0 := hc 0; have h1 := hc 1
  rw [unitEdgeTangent_tellierAlternatingPolygon, tellierAlternatingTangents] at h0 h1
  simp [inner_toLp_fin3] at h0 h1; linarith

/-- `tellierAlternatingPolygon` admits no signed helical direction. -/
theorem not_isDiscreteGeneralHelix_tellierAlternatingPolygon :
    ¬ IsDiscreteGeneralHelix tellierAlternatingPolygon := by
  rintro ⟨U, hU, c, hc⟩
  have h (i : Fin 4) : ⟪tellierAlternatingTangents i, U⟫ = c := by
    simpa [unitEdgeTangent_tellierAlternatingPolygon i] using hc i
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have hUvec : U = toLp 2 ![U.ofLp 0, U.ofLp 1, U.ofLp 2] := by ext k; fin_cases k <;> rfl
  rw [hUvec] at h0 h1 h2 h3; simp [tellierAlternatingTangents, inner_toLp_fin3] at h0 h1 h2 h3
  have hU0 : U = 0 := by ext k; fin_cases k <;> simp <;> linarith
  rw [hU0, norm_zero] at hU; exact zero_ne_one hU

end TellierCounterexample

section SymmetricVisualHelix

/-- Twelve unit edge tangents with azimuths $k\pi/3$ on the small circle $z = 3/5$. -/
noncomputable def symmetricHelixTangents (k : Fin 12) : ℝ³ :=
  toLp 2 ![4 / 5 * Real.cos ((k.1 : ℝ) * π / 3), 4 / 5 * Real.sin ((k.1 : ℝ) * π / 3), 3 / 5]

/-- Twelve-edge symmetric visual helix starting at the origin with unit edges. -/
noncomputable def symmetricHelixPolygon : Fin 13 → ℝ³ :=
  polygonFromTangents 0 (fun _ => 1) symmetricHelixTangents

/-- Every vector in `symmetricHelixTangents` has unit norm. -/
theorem norm_symmetricHelixTangents (k : Fin 12) : ‖symmetricHelixTangents k‖ = 1 := by
  apply norm_toLp_fin3
  linear_combination (16 / 25 : ℝ) * Real.cos_sq_add_sin_sq ((k.1 : ℝ) * π / 3)

/-- `symmetricHelixPolygon` has nonzero edges. -/
theorem hasNonzeroEdges_symmetricHelixPolygon : HasNonzeroEdges symmetricHelixPolygon :=
  hasNonzeroEdges_polygonFromTangents_unit norm_symmetricHelixTangents

/-- The unit edge tangents of `symmetricHelixPolygon` coincide with `symmetricHelixTangents`. -/
theorem unitEdgeTangent_symmetricHelixPolygon (k : Fin 12) :
    unitEdgeTangent symmetricHelixPolygon k = symmetricHelixTangents k :=
  unitEdgeTangent_polygonFromTangents_unit norm_symmetricHelixTangents k

/-- Every unit edge tangent of `symmetricHelixPolygon` has inner product $3/5$ with $e_3$. -/
theorem inner_unitEdgeTangent_symmetricHelixPolygon (k : Fin 12) :
    ⟪unitEdgeTangent symmetricHelixPolygon k, toLp 2 ![0, 0, 1]⟫ = 3 / 5 := by
  rw [unitEdgeTangent_symmetricHelixPolygon, symmetricHelixTangents, inner_toLp_fin3]; ring

/-- The tangent indicatrix of `symmetricHelixPolygon` lies on $S^2 \cap \{z = 3/5\}$. -/
theorem unitEdgeTangent_symmetricHelixPolygon_mem_sphericalPlaneSection (k : Fin 12) :
    unitEdgeTangent symmetricHelixPolygon k ∈ sphericalPlaneSection (toLp 2 ![0, 0, 1]) (3 / 5) :=
  mem_sphericalPlaneSection_iff.mpr
    ⟨norm_unitEdgeTangent hasNonzeroEdges_symmetricHelixPolygon k,
      inner_unitEdgeTangent_symmetricHelixPolygon k⟩

/-- `symmetricHelixPolygon` is a non-orthogonal discrete general helix. -/
theorem isNonOrthogonalDiscreteGeneralHelix_symmetricHelixPolygon :
    IsNonOrthogonalDiscreteGeneralHelix symmetricHelixPolygon :=
  ⟨toLp 2 ![0, 0, 1], norm_toLp_fin3 _ _ _ (by norm_num), 3 / 5, by norm_num,
    inner_unitEdgeTangent_symmetricHelixPolygon⟩

private lemma symmetricHelixTangents_add_three (m : ℕ) (hm : m < 3) :
    symmetricHelixTangents ⟨m, by omega⟩ + symmetricHelixTangents ⟨m + 3, by omega⟩ =
      toLp 2 ![0, 0, 6 / 5] := by
  have hang : (((m + 3 : ℕ) : ℝ)) * π / 3 = (m : ℝ) * π / 3 + π := by push_cast; ring
  ext j; fin_cases j <;> dsimp [symmetricHelixTangents]
  · rw [hang, Real.cos_add_pi]; ring
  · rw [hang, Real.sin_add_pi]; ring
  · norm_num

private lemma symmetricHelixTangents_add_six (m : ℕ) (hm : m < 6) :
    symmetricHelixTangents ⟨m + 6, by omega⟩ = symmetricHelixTangents ⟨m, by omega⟩ := by
  have hang : (((m + 6 : ℕ) : ℝ)) * π / 3 = (m : ℝ) * π / 3 + 2 * π := by push_cast; ring
  ext j; fin_cases j <;> dsimp [symmetricHelixTangents]
  · rw [hang, Real.cos_add_two_pi]
  · rw [hang, Real.sin_add_two_pi]

private lemma symmetricHelixPolygon_step (m : ℕ) (hm : m < 12) :
    symmetricHelixPolygon ⟨m + 1, by omega⟩ =
      symmetricHelixPolygon ⟨m, by omega⟩ + symmetricHelixTangents ⟨m, hm⟩ := by
  simpa [symmetricHelixPolygon] using polygonFromTangents_unit_succ symmetricHelixTangents ⟨m, hm⟩

/-- After six edges, `symmetricHelixPolygon` repeats up to vertical shift $(0, 0, 18/5)$. -/
theorem symmetricHelixPolygon_shift_six (k : Fin 6) :
    symmetricHelixPolygon ⟨k.1 + 6, by omega⟩ =
      symmetricHelixPolygon ⟨k.1, by omega⟩ + toLp 2 ![0, 0, 18 / 5] := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have st := symmetricHelixPolygon_step
    have h6 : symmetricHelixPolygon ⟨6, by omega⟩ =
        (symmetricHelixTangents ⟨0, by omega⟩ + symmetricHelixTangents ⟨0 + 3, by omega⟩) +
          (symmetricHelixTangents ⟨1, by omega⟩ + symmetricHelixTangents ⟨1 + 3, by omega⟩) +
          (symmetricHelixTangents ⟨2, by omega⟩ + symmetricHelixTangents ⟨2 + 3, by omega⟩) := by
      rw [st 5 (by omega), st 4 (by omega), st 3 (by omega), st 2 (by omega), st 1 (by omega),
        st 0 (by omega), show symmetricHelixPolygon ⟨0, by omega⟩ = 0 from rfl, zero_add]; abel
    change symmetricHelixPolygon ⟨6, by omega⟩ =
      symmetricHelixPolygon ⟨0, by omega⟩ + toLp 2 ![0, 0, 18 / 5]
    rw [show symmetricHelixPolygon ⟨0, by omega⟩ = 0 from rfl, zero_add, h6,
      symmetricHelixTangents_add_three 0 (by omega), symmetricHelixTangents_add_three 1 (by omega),
      symmetricHelixTangents_add_three 2 (by omega)]
    ext j; fin_cases j <;> simp; norm_num
  | succ m ih =>
    have hm' : m < 6 := Nat.lt_of_succ_lt hm
    change symmetricHelixPolygon ⟨(m + 6) + 1, by omega⟩ =
      symmetricHelixPolygon ⟨m + 1, by omega⟩ + toLp 2 ![0, 0, 18 / 5]
    rw [symmetricHelixPolygon_step (m + 6) (by omega), ih hm',
      symmetricHelixTangents_add_six m hm', symmetricHelixPolygon_step m (by omega)]; abel

private lemma inner_consecutive_symmetricHelixTangents (i : Fin 11) :
    ⟪symmetricHelixTangents (prevEdgeIdx (n := 12) i),
      symmetricHelixTangents (currEdgeIdx (n := 12) i)⟫ = 17 / 25 := by
  rw [symmetricHelixTangents, symmetricHelixTangents, inner_toLp_fin3]
  have hcs : Real.cos (((currEdgeIdx (n := 12) i).1 : ℝ) * π / 3) *
        Real.cos (((prevEdgeIdx (n := 12) i).1 : ℝ) * π / 3) +
      Real.sin (((currEdgeIdx (n := 12) i).1 : ℝ) * π / 3) *
        Real.sin (((prevEdgeIdx (n := 12) i).1 : ℝ) * π / 3) = 1 / 2 := by
    rw [← Real.cos_sub, show ((currEdgeIdx (n := 12) i).1 : ℝ) * π / 3 -
      ((prevEdgeIdx (n := 12) i).1 : ℝ) * π / 3 = π / 3 by
        simp only [currEdgeIdx_val, prevEdgeIdx_val, Nat.cast_add, Nat.cast_one]; ring,
      Real.cos_pi_div_three]
  linear_combination (16 / 25 : ℝ) * hcs

/-- `symmetricHelixPolygon` is a Frenet polygonal curve. -/
theorem isFrenetPolygonalCurve_symmetricHelixPolygon :
    IsFrenetPolygonalCurve symmetricHelixPolygon := by
  refine isFrenetPolygonalCurve_polygonFromTangents_unit norm_symmetricHelixTangents fun i => ?_
  rw [inner_consecutive_symmetricHelixTangents i]; norm_num

/-- Every turning angle of `symmetricHelixPolygon` equals $\arccos(17/25)$. -/
theorem turningAngle_symmetricHelixPolygon (i : Fin 11) :
    turningAngle symmetricHelixPolygon i = Real.arccos (17 / 25) := by
  rw [turningAngle_def, unitEdgeTangent_symmetricHelixPolygon,
    unitEdgeTangent_symmetricHelixPolygon, inner_consecutive_symmetricHelixTangents i]

private noncomputable def symBVec (α : ℝ) : ℝ³ :=
  toLp 2 ![3 * Real.sin α - 3 * √3 * Real.cos α,
    -3 * Real.cos α - 3 * √3 * Real.sin α, 4 * √3]

private lemma symBVec_add_pi_div_three (α : ℝ) :
    symBVec (α + π / 3) = toLp 2 ![6 * Real.sin α, -6 * Real.cos α, 4 * √3] := by
  have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only [symBVec]
  rw [Real.sin_add, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  congr 1; funext k; fin_cases k
  · change 3 * (Real.sin α * (1 / 2) + Real.cos α * (√3 / 2)) -
      3 * √3 * (Real.cos α * (1 / 2) - Real.sin α * (√3 / 2)) = 6 * Real.sin α
    ring_nf; rw [h3]; ring
  · change -3 * (Real.cos α * (1 / 2) - Real.sin α * (√3 / 2)) -
      3 * √3 * (Real.sin α * (1 / 2) + Real.cos α * (√3 / 2)) = -6 * Real.cos α
    ring_nf; rw [h3]; ring
  · rfl

private lemma discreteBinormal_symmetricHelixPolygon (i : Fin 11) :
    discreteBinormal symmetricHelixPolygon i =
      (2 * √21)⁻¹ • symBVec ((i.1 : ℝ) * π / 3) := by
  let α : ℝ := (i.1 : ℝ) * π / 3
  have hang : ((currEdgeIdx (n := 12) i).1 : ℝ) * π / 3 = α + π / 3 := by
    simp only [currEdgeIdx_val, Nat.cast_add, Nat.cast_one]; dsimp [α]; ring
  have hprev : ((prevEdgeIdx (n := 12) i).1 : ℝ) * π / 3 = α := by
    simp only [prevEdgeIdx_val]; rfl
  have hnorm : ‖symBVec α‖ = 2 * √21 := by
    refine norm_toLp_sq_eq _ _ _ 84 (by norm_num) ?_ |>.trans ?_
    · have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; simp only [h3, Real.cos_sq']; ring
    · rw [show (84 : ℝ) = 2 ^ 2 * 21 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  have hc : InnerProductGeometry.cross3
      (unitEdgeTangent symmetricHelixPolygon (prevEdgeIdx (n := 12) i))
      (unitEdgeTangent symmetricHelixPolygon (currEdgeIdx (n := 12) i)) =
      (2 / 25 : ℝ) • symBVec α := by
    rw [unitEdgeTangent_symmetricHelixPolygon, unitEdgeTangent_symmetricHelixPolygon,
      symmetricHelixTangents, symmetricHelixTangents, hprev, hang, cross3_toLp_fin3]
    ext k; fin_cases k
    · change 4 / 5 * Real.sin α * (3 / 5) - 3 / 5 * (4 / 5 * Real.sin (α + π / 3)) =
        (2 / 25 : ℝ) * (3 * Real.sin α - 3 * √3 * Real.cos α)
      rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · change 3 / 5 * (4 / 5 * Real.cos (α + π / 3)) - 4 / 5 * Real.cos α * (3 / 5) =
        (2 / 25 : ℝ) * (-3 * Real.cos α - 3 * √3 * Real.sin α)
      rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · change 4 / 5 * Real.cos α * (4 / 5 * Real.sin (α + π / 3)) -
        4 / 5 * Real.sin α * (4 / 5 * Real.cos (α + π / 3)) = (2 / 25 : ℝ) * (4 * √3)
      rw [Real.sin_add, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination (8 * √3 / 25 : ℝ) * Real.cos_sq_add_sin_sq α
  rw [discreteBinormal_def, hc, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hnorm,
    smul_smul, mul_inv, mul_comm ((2 / 25 : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ (by norm_num),
    mul_one]

/-- Every signed torsion angle of `symmetricHelixPolygon` equals $\arctan(5\sqrt{3}/11)$. -/
theorem torsionAngle_symmetricHelixPolygon_eq_arctan (j : Fin 10) :
    torsionAngle symmetricHelixPolygon j = Real.arctan (5 * √3 / 11) := by
  let α : ℝ := (j.1 : ℝ) * π / 3
  have hα₀ : ((prevFrameIdx (n := 12) j).1 : ℝ) * π / 3 = α := by
    simp only [prevFrameIdx_val]; rfl
  have hα₁ : ((currFrameIdx (n := 12) j).1 : ℝ) * π / 3 = α + π / 3 := by
    simp only [currFrameIdx_val, Nat.cast_add, Nat.cast_one]; dsimp [α]; ring
  have hαe : ((currEdgeIdx (n := 12) (prevFrameIdx (n := 12) j)).1 : ℝ) * π / 3 = α + π / 3 := by
    simp only [currEdgeIdx_val, prevFrameIdx_val, Nat.cast_add, Nat.cast_one]; dsimp [α]; ring
  have hB₀ := discreteBinormal_symmetricHelixPolygon (prevFrameIdx (n := 12) j)
  have hB₁ := discreteBinormal_symmetricHelixPolygon (currFrameIdx (n := 12) j)
  rw [hα₀] at hB₀; rw [hα₁, symBVec_add_pi_div_three] at hB₁
  have hT : unitEdgeTangent symmetricHelixPolygon
        (currEdgeIdx (n := 12) (prevFrameIdx (n := 12) j)) =
      toLp 2 ![2 / 5 * Real.cos α - 2 * √3 / 5 * Real.sin α,
        2 / 5 * Real.sin α + 2 * √3 / 5 * Real.cos α, 3 / 5] := by
    rw [unitEdgeTangent_symmetricHelixPolygon, symmetricHelixTangents, hαe, Real.cos_add,
      Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext k; fin_cases k <;> simp <;> ring
  have hre : ⟪toLp 2 ![6 * Real.sin α, -6 * Real.cos α, 4 * √3], symBVec α⟫ = 66 := by
    dsimp only [symBVec]; rw [inner_toLp_fin3]
    have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; simp only [h3, Real.cos_sq']; ring
  have him : ⟪toLp 2 ![6 * Real.sin α, -6 * Real.cos α, 4 * √3],
      InnerProductGeometry.cross3 (symBVec α)
        (toLp 2 ![2 / 5 * Real.cos α - 2 * √3 / 5 * Real.sin α,
          2 / 5 * Real.sin α + 2 * √3 / 5 * Real.cos α, 3 / 5])⟫ = -(30 * √3) := by
    dsimp only [symBVec]; rw [cross3_toLp_fin3, inner_toLp_fin3]
    have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3c : (√(3 : ℝ)) ^ 3 = 3 * √3 := by rw [pow_succ, h3]
    ring_nf; simp only [h3c, Real.cos_sq']; ring
  have hc_pos : (0 : ℝ) < (2 * √21)⁻¹ * (2 * √21)⁻¹ := by positivity
  have hz : (⟨⟪discreteBinormal symmetricHelixPolygon (currFrameIdx j),
        discreteBinormal symmetricHelixPolygon (prevFrameIdx j)⟫,
      -⟪discreteBinormal symmetricHelixPolygon (currFrameIdx j),
        discreteNormal symmetricHelixPolygon (prevFrameIdx j)⟫⟩ : ℂ) =
      (((2 * √21)⁻¹ * (2 * √21)⁻¹ : ℝ) : ℂ) * ⟨66, 30 * √3⟩ := by
    rw [discreteNormal_def, hB₁, hB₀, InnerProductGeometry.cross3_smul_left, hT]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        real_inner_smul_left, real_inner_smul_right, hre]
      ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        real_inner_smul_left, real_inner_smul_right, him]
      ring
  rw [torsionAngle_def, hz, Complex.arg_real_mul _ hc_pos, complex_arg_eq_arctan_aux (by norm_num),
    show 30 * √3 / 66 = 5 * √3 / 11 by ring]

/-- Every signed torsion angle of `symmetricHelixPolygon` equals $\arccos(11/14)$. -/
theorem torsionAngle_symmetricHelixPolygon_eq_arccos (j : Fin 10) :
    torsionAngle symmetricHelixPolygon j = Real.arccos (11 / 14) := by
  rw [torsionAngle_symmetricHelixPolygon_eq_arctan j]
  have hcos : Real.cos (Real.arctan (5 * √3 / 11)) = 11 / 14 := by
    rw [Real.cos_arctan, show 1 + (5 * √3 / 11) ^ 2 = (14 / 11 : ℝ) ^ 2 by
      have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [h3]; norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hnn : 0 ≤ Real.arctan (5 * √3 / 11) := (Real.arctan_pos.mpr (by positivity)).le
  have hle : Real.arctan (5 * √3 / 11) ≤ π :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
  rw [← hcos, Real.arccos_cos hnn hle]

/-- All signed torsion angles $\phi_j$ ($0 \le j \le 9$) of `symmetricHelixPolygon` are equal. -/
theorem torsionAngle_symmetricHelixPolygon_const (j₁ j₂ : Fin 10) :
    torsionAngle symmetricHelixPolygon j₁ = torsionAngle symmetricHelixPolygon j₂ := by
  rw [torsionAngle_symmetricHelixPolygon_eq_arctan j₁,
    torsionAngle_symmetricHelixPolygon_eq_arctan j₂]

/-- Verified numerical approximation $\theta_k = \arccos(17/25) \approx 0.823033692$ for
`symmetricHelixPolygon`. -/
theorem turningAngle_symmetricHelixPolygon_approx (k : Fin 11) :
    |turningAngle symmetricHelixPolygon k - 0.823033692| < 1e-8 := by
  rw [turningAngle_symmetricHelixPolygon k]
  exact abs_arccos_sub_lt_of_cos (17 / 25) 0.823033692 1e-8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Verified numerical approximation $\phi_k = \arccos(11/14) \approx 0.666946345$ for
`symmetricHelixPolygon`. -/
theorem torsionAngle_symmetricHelixPolygon_approx (j : Fin 10) :
    |torsionAngle symmetricHelixPolygon j - 0.666946345| < 1e-8 := by
  rw [torsionAngle_symmetricHelixPolygon_eq_arccos j]
  exact abs_arccos_sub_lt_of_cos (11 / 14) 0.666946345 1e-8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Conserved-vector ansatz on `symmetricHelixPolygon` equals $(0, 0, 5/3)$ at every frame. -/
theorem conservedFrameVec_symmetricHelixPolygon (i : Fin 11) :
    conservedFrameVec symmetricHelixPolygon
        (fun j => (3 / 5 : ℝ)⁻¹ * ⟪toLp 2 ![0, 0, 1], discreteBinormal symmetricHelixPolygon j⟫)
        i = toLp 2 ![0, 0, 5 / 3] := by
  have hconst := (helicalDirection_eq_smul_conservedVector (n := 12) (by decide)
    isFrenetPolygonalCurve_symmetricHelixPolygon (U := toLp 2 ![0, 0, 1]) (c := 3 / 5)
    (by norm_num) inner_unitEdgeTangent_symmetricHelixPolygon).1 i
  rw [hconst]; ext k; fin_cases k <;> simp

/-- Binormal coefficients $y_i = (3/5)^{-1}\langle e_3, B_i \rangle$ are compatible on
`symmetricHelixPolygon`. -/
theorem isCompatibleBinormalCoeffs_symmetricHelixPolygon :
    IsCompatibleBinormalCoeffs symmetricHelixPolygon
      (fun j => (3 / 5 : ℝ)⁻¹ * ⟪toLp 2 ![0, 0, 1], discreteBinormal symmetricHelixPolygon j⟫) := by
  rw [isCompatibleBinormalCoeffs_iff_const_conservedFrameVec (by decide)
    isFrenetPolygonalCurve_symmetricHelixPolygon]
  exact ⟨toLp 2 ![0, 0, 5 / 3], conservedFrameVec_symmetricHelixPolygon⟩

end SymmetricVisualHelix

section CrossMultiplicationCounterexample

/-- Half-turning tangents $(1, 1, 1, 1)$ for the cross-multiplication counterexample. -/
def crossMultX : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- Signed torsion angles $(7/10, \pi, 6/5)$ for the cross-multiplication counterexample. -/
noncomputable def crossMultPhi : Fin 3 → ℝ := ![7 / 10, π, 6 / 5]

/-- Five-edge Frenet polygon realizing `crossMultX` ($\theta_i = \pi/2$) and `crossMultPhi`. -/
noncomputable def crossMultPolygon : Fin 6 → ℝ³ :=
  reconstructPolygon 0 (fun _ => 1) (toLp 2 ![1, 0, 0]) (toLp 2 ![0, 1, 0])
    (toLp 2 ![0, 0, 1]) (fun _ => 2 * Real.arctan 1) crossMultPhi

/-- Every half-turning tangent entry in `crossMultX` is strictly positive. -/
theorem crossMultX_pos (i : Fin 4) : 0 < crossMultX i := by fin_cases i <;> simp [crossMultX]

/-- Every torsion angle in `crossMultPhi` lies in $(-\pi, \pi]$. -/
theorem crossMultPhi_mem_Ioc (j : Fin 3) : crossMultPhi j ∈ Set.Ioc (-π) π := by
  have hpi := Real.pi_gt_three
  fin_cases j
  · simp [crossMultPhi]; constructor <;> linarith
  · simp [crossMultPhi]; linarith
  · simp [crossMultPhi]; constructor <;> linarith

/-- The middle torsion angle equals $\pi$ and the adjacent half-turning tangents coincide. -/
theorem crossMult_middle_step : crossMultPhi 1 = π ∧ crossMultX 1 = crossMultX 2 := by
  simp [crossMultPhi, crossMultX]

/-- The cross-multiplied finite-step identities hold for $k = 0, 1$ because $\sin\pi = 0$. -/
theorem crossMult_identity (k : Fin 2) :
    (crossMultX (currFrameIdx (rightTorsionIdx (n := 5) k)) +
        crossMultX (prevFrameIdx (rightTorsionIdx (n := 5) k)) *
          Real.cos (crossMultPhi (rightTorsionIdx (n := 5) k))) *
        Real.sin (crossMultPhi (leftTorsionIdx (n := 5) k)) =
      (crossMultX (prevFrameIdx (leftTorsionIdx (n := 5) k)) +
        crossMultX (currFrameIdx (leftTorsionIdx (n := 5) k)) *
          Real.cos (crossMultPhi (leftTorsionIdx (n := 5) k))) *
        Real.sin (crossMultPhi (rightTorsionIdx (n := 5) k)) := by
  simp only [leftTorsionIdx_eq, rightTorsionIdx_eq, prevFrameIdx_eq, currFrameIdx_eq]
  fin_cases k <;> simp [crossMultX, crossMultPhi]

/-- No sequence $y : \mathrm{Fin}\,4 \to \mathbb{R}$ satisfies compatibility for
`(crossMultX, crossMultPhi)`. -/
theorem not_exists_isCompatibleRotationSeq_crossMult :
    ¬ ∃ y : Fin 4 → ℝ, IsCompatibleRotationSeq (n := 5) crossMultX crossMultPhi y := by
  rintro ⟨y, hy⟩; have hpi := Real.pi_gt_three
  have hs0 : 0 < Real.sin (7 / 10) := Real.sin_pos_of_mem_Ioo ⟨by norm_num, by linarith⟩
  have hc0 : 0 < Real.cos (7 / 10) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs2 : 0 < Real.sin (6 / 5) := Real.sin_pos_of_mem_Ioo ⟨by norm_num, by linarith⟩
  have hc2 : 0 < Real.cos (6 / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h0 := (hy 0).1; have h1 := (hy 1).2; have h2a := (hy 2).1; have h2b := (hy 2).2
  simp only [prevFrameIdx_eq, currFrameIdx_eq, crossMultX, crossMultPhi] at h0 h1 h2a h2b
  norm_num [Real.sin_pi, Real.cos_pi] at h0 h1 h2a h2b
  have hy1_pos : 0 < y 1 := by nlinarith
  have hy2_sin : y 2 * Real.sin (6 / 5) = 1 + Real.cos (6 / 5) := by
    nlinarith [Real.sin_sq_add_cos_sq (6 / 5 : ℝ)]
  have hy2_pos : 0 < y 2 := by nlinarith
  linarith

/-- Frenet data of `crossMultPolygon`. -/
theorem crossMultPolygon_spec :
    IsFrenetPolygonalCurve crossMultPolygon ∧ turningAngle crossMultPolygon = (fun _ => π / 2) ∧
      torsionAngle crossMultPolygon = crossMultPhi ∧
      halfTurningTan crossMultPolygon = crossMultX := by
  have hf : InnerProductGeometry.IsRightHandedFrame3
      (toLp 2 ![1, 0, 0]) (toLp 2 ![0, 1, 0]) (toLp 2 ![0, 0, 1]) := by
    rw [InnerProductGeometry.isRightHandedFrame3_iff]
    exact ⟨norm_toLp_fin3 _ _ _ (by norm_num), norm_toLp_fin3 _ _ _ (by norm_num),
      by simp [inner_toLp_fin3], by simp [cross3_toLp_fin3]⟩
  have hθ : ∀ i : Fin 4, (2 * Real.arctan 1 : ℝ) ∈ Set.Ioo 0 π := fun _ => by
    rw [Real.arctan_one]; constructor <;> linarith [Real.pi_pos]
  obtain ⟨hP, -, -, hturn, htor, -, -, -⟩ := exists_polygon_of_frenetData (n := 5) (by decide) 0
    (fun _ => one_pos) hf hθ crossMultPhi_mem_Ioc
  change turningAngle crossMultPolygon = _ at hturn
  refine ⟨hP, funext fun i => by rw [congrFun hturn i, Real.arctan_one]; ring, htor, ?_⟩
  ext i; rw [halfTurningTan_def, congrFun hturn i,
    show (2 * Real.arctan 1) / 2 = Real.arctan 1 by ring, Real.tan_arctan]
  fin_cases i <;> simp [crossMultX]

/-- `crossMultPolygon` is not a non-orthogonal discrete general helix. -/
theorem not_isNonOrthogonalDiscreteGeneralHelix_crossMultPolygon :
    ¬ IsNonOrthogonalDiscreteGeneralHelix crossMultPolygon := by
  obtain ⟨hP, -, htor, hx⟩ := crossMultPolygon_spec
  rw [isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs (n := 5) (by decide) hP]
  rintro ⟨y, hy⟩; apply not_exists_isCompatibleRotationSeq_crossMult
  rw [isCompatibleBinormalCoeffs_def, hx, htor] at hy
  exact ⟨y, (isCompatibleRotationSeq_def (n := 5) _ _ _).mpr hy⟩

end CrossMultiplicationCounterexample

section NonconstantHelix

/-- Five-edge unit tangent sequence of the nonconstant discrete general helix. -/
noncomputable def nonconstantHelixTangents : Fin 5 → ℝ³ :=
  ![toLp 2 ![4 / 5, 0, 3 / 5], toLp 2 ![16 / 25, 12 / 25, 3 / 5],
    toLp 2 ![12 / 25, 16 / 25, 3 / 5], toLp 2 ![0, 4 / 5, 3 / 5],
    toLp 2 ![-(12 / 25), 16 / 25, 3 / 5]]

/-- Five-edge nonconstant discrete general helix starting at the origin with unit edges. -/
noncomputable def nonconstantHelixPolygon : Fin 6 → ℝ³ :=
  polygonFromTangents 0 (fun _ => 1) nonconstantHelixTangents

/-- Exact closed-form compatible binormal coefficients for `nonconstantHelixPolygon`. -/
noncomputable def nonconstantHelixBinormalCoeffs : Fin 4 → ℝ :=
  ![10 * √26 / 39, √(9800 / 5553), 10 * √26 / 39, 10 * √26 / 39]

/-- Explicit vertex coordinates $P_0, \dots, P_5$ of `nonconstantHelixPolygon`. -/
theorem nonconstantHelixPolygon_eq :
    nonconstantHelixPolygon =
      ![0, toLp 2 ![4 / 5, 0, 3 / 5], toLp 2 ![36 / 25, 12 / 25, 6 / 5],
        toLp 2 ![48 / 25, 28 / 25, 9 / 5], toLp 2 ![48 / 25, 48 / 25, 12 / 5],
        toLp 2 ![36 / 25, 64 / 25, 3]] := by
  let s := @pft_step_toLp 5 nonconstantHelixTangents
  have h0 : nonconstantHelixPolygon 0 = 0 := rfl
  have h1 := s 0 1 0 (4 / 5) 0 (3 / 5) rfl rfl (pft_zero_toLp _) rfl (by norm_num)
  have h2 := s 1 2 1 (36 / 25) (12 / 25) (6 / 5) rfl rfl h1 rfl (by norm_num)
  have h3 := s 2 3 2 (48 / 25) (28 / 25) (9 / 5) rfl rfl h2 rfl (by norm_num)
  have h4 := s 3 4 3 (48 / 25) (48 / 25) (12 / 5) rfl rfl h3 rfl (by norm_num)
  have h5 := s 4 5 4 (36 / 25) (64 / 25) 3 rfl rfl h4 rfl (by norm_num)
  funext k; fin_cases k <;> [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5]

/-- Every vector in `nonconstantHelixTangents` has unit Euclidean norm. -/
theorem norm_nonconstantHelixTangents (i : Fin 5) : ‖nonconstantHelixTangents i‖ = 1 := by
  fin_cases i <;> exact norm_toLp_fin3 _ _ _ (by norm_num)

/-- `nonconstantHelixPolygon` has nonzero edges. -/
theorem hasNonzeroEdges_nonconstantHelixPolygon : HasNonzeroEdges nonconstantHelixPolygon :=
  hasNonzeroEdges_polygonFromTangents_unit norm_nonconstantHelixTangents

/-- The unit edge tangents of `nonconstantHelixPolygon` match `nonconstantHelixTangents`. -/
theorem unitEdgeTangent_nonconstantHelixPolygon (i : Fin 5) :
    unitEdgeTangent nonconstantHelixPolygon i = nonconstantHelixTangents i :=
  unitEdgeTangent_polygonFromTangents_unit norm_nonconstantHelixTangents i

/-- Every tangent of `nonconstantHelixPolygon` satisfies $\langle T_i, e_3 \rangle = 3/5$. -/
theorem inner_unitEdgeTangent_nonconstantHelixPolygon (i : Fin 5) :
    ⟪unitEdgeTangent nonconstantHelixPolygon i, toLp 2 ![0, 0, 1]⟫ = 3 / 5 := by
  rw [unitEdgeTangent_nonconstantHelixPolygon]
  fin_cases i <;> simp [nonconstantHelixTangents, inner_toLp_fin3]

/-- The tangent indicatrix of `nonconstantHelixPolygon` lies on $S^2 \cap \{z = 3/5\}$. -/
theorem unitEdgeTangent_nonconstantHelixPolygon_mem_sphericalPlaneSection (i : Fin 5) :
    unitEdgeTangent nonconstantHelixPolygon i ∈ sphericalPlaneSection (toLp 2 ![0, 0, 1]) (3 / 5) :=
  mem_sphericalPlaneSection_iff.mpr
    ⟨norm_unitEdgeTangent hasNonzeroEdges_nonconstantHelixPolygon i,
      inner_unitEdgeTangent_nonconstantHelixPolygon i⟩

/-- The spherical section $S^2 \cap \{z = 3/5\}$ is a small circle of Euclidean radius $4/5$. -/
theorem sphericalPlaneSection_nonconstantHelix_eq_circle :
    sphericalPlaneSection (toLp 2 ![0, 0, 1]) (3 / 5) =
      {X : ℝ³ | ⟪X - (3 / 5 : ℝ) • toLp 2 ![0, 0, 1], toLp 2 ![0, 0, 1]⟫ = 0 ∧
        ‖X - (3 / 5 : ℝ) • toLp 2 ![0, 0, 1]‖ = 4 / 5} := by
  rw [sphericalPlaneSection_eq_circle (norm_toLp_fin3 _ _ _ (by norm_num))
    ⟨by norm_num, by norm_num⟩]
  have hrad : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 :=
    (show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num) ▸ Real.sqrt_sq (by norm_num)
  simp [hrad]

/-- `nonconstantHelixPolygon` is a non-orthogonal discrete general helix. -/
theorem isNonOrthogonalDiscreteGeneralHelix_nonconstantHelixPolygon :
    IsNonOrthogonalDiscreteGeneralHelix nonconstantHelixPolygon :=
  ⟨toLp 2 ![0, 0, 1], norm_toLp_fin3 _ _ _ (by norm_num), 3 / 5, by norm_num,
    inner_unitEdgeTangent_nonconstantHelixPolygon⟩

/-- Exact inner products of consecutive tangents in `nonconstantHelixTangents`. -/
theorem inner_nonconstantHelixTangents :
    ⟪nonconstantHelixTangents 0, nonconstantHelixTangents 1⟫ = 109 / 125 ∧
      ⟪nonconstantHelixTangents 1, nonconstantHelixTangents 2⟫ = 609 / 625 ∧
      ⟪nonconstantHelixTangents 2, nonconstantHelixTangents 3⟫ = 109 / 125 ∧
      ⟪nonconstantHelixTangents 3, nonconstantHelixTangents 4⟫ = 109 / 125 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [nonconstantHelixTangents, inner_toLp_fin3] <;> norm_num

/-- `nonconstantHelixPolygon` is a Frenet polygonal curve. -/
theorem isFrenetPolygonalCurve_nonconstantHelixPolygon :
    IsFrenetPolygonalCurve nonconstantHelixPolygon := by
  refine isFrenetPolygonalCurve_polygonFromTangents_unit norm_nonconstantHelixTangents fun i => ?_
  rw [prevEdgeIdx_eq, currEdgeIdx_eq]
  fin_cases i <;> simp [nonconstantHelixTangents, inner_toLp_fin3] <;> norm_num

/-- The first two turning angles of `nonconstantHelixPolygon` are distinct. -/
theorem turningAngle_nonconstantHelixPolygon_ne :
    turningAngle nonconstantHelixPolygon 0 ≠ turningAngle nonconstantHelixPolygon 1 := by
  obtain ⟨h01, h12, -, -⟩ := inner_nonconstantHelixTangents
  intro h; have hcos := congrArg Real.cos h
  rw [cos_turningAngle hasNonzeroEdges_nonconstantHelixPolygon 0,
    cos_turningAngle hasNonzeroEdges_nonconstantHelixPolygon 1] at hcos
  change ⟪unitEdgeTangent nonconstantHelixPolygon 0, unitEdgeTangent nonconstantHelixPolygon 1⟫ =
      ⟪unitEdgeTangent nonconstantHelixPolygon 1, unitEdgeTangent nonconstantHelixPolygon 2⟫ at hcos
  simp only [unitEdgeTangent_nonconstantHelixPolygon] at hcos; rw [h01, h12] at hcos
  norm_num at hcos

/-- Exact closed-form half-turning tangents $x_0, x_1, x_2, x_3$ of `nonconstantHelixPolygon`. -/
theorem halfTurningTan_nonconstantHelixPolygon_eq :
    halfTurningTan nonconstantHelixPolygon 0 = 2 * √26 / 39 ∧
      halfTurningTan nonconstantHelixPolygon 1 = 2 * √1234 / 617 ∧
      halfTurningTan nonconstantHelixPolygon 2 = 2 * √26 / 39 ∧
      halfTurningTan nonconstantHelixPolygon 3 = 2 * √26 / 39 := by
  obtain ⟨h01, h12, h23, h34⟩ := inner_nonconstantHelixTangents
  have hrt {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) : √a = b := h ▸ Real.sqrt_sq hb
  have h8_117 : √((1 - (109 / 125 : ℝ)) / (1 + 109 / 125)) = 2 * √26 / 39 :=
    hrt (by positivity) (by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have h8_617 : √((1 - (609 / 625 : ℝ)) / (1 + 609 / 625)) = 2 * √1234 / 617 :=
    hrt (by positivity) (by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have step (i : Fin 4) {c v : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1)
      (hi : ⟪nonconstantHelixTangents (prevEdgeIdx (n := 5) i),
        nonconstantHelixTangents (currEdgeIdx (n := 5) i)⟫ = c)
      (hv : √((1 - c) / (1 + c)) = v) : halfTurningTan nonconstantHelixPolygon i = v := by
    rw [halfTurningTan_def, turningAngle_def, unitEdgeTangent_nonconstantHelixPolygon,
      unitEdgeTangent_nonconstantHelixPolygon, hi, tan_half_arccos_eq_sqrt_aux hc1 hc2, hv]
  exact ⟨step 0 (by norm_num) (by norm_num) h01 h8_117,
    step 1 (by norm_num) (by norm_num) h12 h8_617,
    step 2 (by norm_num) (by norm_num) h23 h8_117,
    step 3 (by norm_num) (by norm_num) h34 h8_117⟩

private lemma discreteBinormal_nonconstantHelixPolygon_eq :
    discreteBinormal nonconstantHelixPolygon 0 = (√26)⁻¹ • toLp 2 ![-3, -1, 4] ∧
      discreteBinormal nonconstantHelixPolygon 1 = (√1234)⁻¹ • toLp 2 ![-15, -15, 28] ∧
      discreteBinormal nonconstantHelixPolygon 2 = (√26)⁻¹ • toLp 2 ![-1, -3, 4] ∧
      discreteBinormal nonconstantHelixPolygon 3 = (√26)⁻¹ • toLp 2 ![1, -3, 4] := by
  let f := @discreteBinormal_polygonFromTangents_toLp 5 nonconstantHelixTangents
    norm_nonconstantHelixTangents
  exact ⟨f 0 rfl rfl (-3) (-1) 4 (12 / 125) 26 (by norm_num) (by norm_num),
    f 1 rfl rfl (-15) (-15) 28 (4 / 625) 1234 (by norm_num) (by norm_num),
    f 2 rfl rfl (-1) (-3) 4 (12 / 125) 26 (by norm_num) (by norm_num),
    f 3 rfl rfl 1 (-3) 4 (12 / 125) 26 (by norm_num) (by norm_num)⟩

/-- Exact signed torsion angles $\phi_0, \phi_1, \phi_2$ of `nonconstantHelixPolygon`. -/
theorem torsionAngle_nonconstantHelixPolygon_eq :
    torsionAngle nonconstantHelixPolygon 0 = Real.arctan (25 / 86) ∧
      torsionAngle nonconstantHelixPolygon 1 = Real.arctan (25 / 86) ∧
      torsionAngle nonconstantHelixPolygon 2 = Real.arctan (5 / 12) := by
  obtain ⟨hB0, hB1, hB2, hB3⟩ := discreteBinormal_nonconstantHelixPolygon_eq
  have h26 : (0 : ℝ) < (√26)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h1234 : (0 : ℝ) < (√1234)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  let g := @torsionAngle_polygonFromTangents_arctan 5 nonconstantHelixTangents
    norm_nonconstantHelixTangents
  exact ⟨g 0 h26 h1234 hB0 hB1 rfl (by norm_num), g 1 h1234 h26 hB1 hB2 rfl (by norm_num),
    g 2 h26 h26 hB2 hB3 rfl (by norm_num)⟩

/-- The torsion angles of `nonconstantHelixPolygon` are nonconstant ($\phi_2 \neq \phi_1$). -/
theorem torsionAngle_nonconstantHelixPolygon_ne :
    torsionAngle nonconstantHelixPolygon 2 ≠ torsionAngle nonconstantHelixPolygon 1 := by
  obtain ⟨-, h1, h2⟩ := torsionAngle_nonconstantHelixPolygon_eq
  rw [h1, h2]; exact ne_of_gt (Real.arctan_lt_arctan_iff.mpr (by norm_num))

/-- Closed-form formula $y_i = (3/5)^{-1}\langle e_3, B_i \rangle$ for
`nonconstantHelixBinormalCoeffs`. -/
theorem nonconstantHelixBinormalCoeffs_eq_formula (i : Fin 4) :
    nonconstantHelixBinormalCoeffs i =
      (3 / 5 : ℝ)⁻¹ * ⟪toLp 2 ![0, 0, 1], discreteBinormal nonconstantHelixPolygon i⟫ := by
  obtain ⟨hB0, hB1, hB2, hB3⟩ := discreteBinormal_nonconstantHelixPolygon_eq
  have h26 : 10 * √26 / 39 = (3 / 5 : ℝ)⁻¹ * ((√26)⁻¹ * 4) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hpos : √(26 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 26 by norm_num)]
  have h1234 : √(9800 / 5553) = (3 / 5 : ℝ)⁻¹ * ((√1234)⁻¹ * 28) := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    have hpos : √(1234 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; rw [Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1234 by norm_num)]
  fin_cases i <;>
    [rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, hB0];
     rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, hB1];
     rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, hB2];
     rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, hB3]] <;>
    rw [real_inner_smul_right, inner_toLp_fin3] <;>
    [simpa [nonconstantHelixBinormalCoeffs] using h26;
     simpa [nonconstantHelixBinormalCoeffs] using h1234;
     simpa [nonconstantHelixBinormalCoeffs] using h26;
     simpa [nonconstantHelixBinormalCoeffs] using h26]

/-- Conserved-vector ansatz with `nonconstantHelixBinormalCoeffs` equals $(0, 0, 5/3)$. -/
theorem conservedFrameVec_nonconstantHelixPolygon (i : Fin 4) :
    conservedFrameVec nonconstantHelixPolygon nonconstantHelixBinormalCoeffs i =
      toLp 2 ![0, 0, 5 / 3] := by
  have hy : nonconstantHelixBinormalCoeffs =
      fun j => (3 / 5 : ℝ)⁻¹ * ⟪toLp 2 ![0, 0, 1], discreteBinormal nonconstantHelixPolygon j⟫ :=
    funext nonconstantHelixBinormalCoeffs_eq_formula
  have hconst := (helicalDirection_eq_smul_conservedVector (n := 5) (by decide)
    isFrenetPolygonalCurve_nonconstantHelixPolygon (U := toLp 2 ![0, 0, 1]) (c := 3 / 5)
    (by norm_num) inner_unitEdgeTangent_nonconstantHelixPolygon).1 i
  rw [hy, hconst]; ext k; fin_cases k <;> simp

/-- `nonconstantHelixBinormalCoeffs` is compatible on `nonconstantHelixPolygon`. -/
theorem isCompatibleBinormalCoeffs_nonconstantHelixPolygon :
    IsCompatibleBinormalCoeffs nonconstantHelixPolygon nonconstantHelixBinormalCoeffs := by
  rw [isCompatibleBinormalCoeffs_iff_const_conservedFrameVec (by decide)
    isFrenetPolygonalCurve_nonconstantHelixPolygon]
  exact ⟨toLp 2 ![0, 0, 5 / 3], conservedFrameVec_nonconstantHelixPolygon⟩

/-- Both finite-step quotient equations ($k = 0$ and $k = 1$) hold on `nonconstantHelixPolygon`. -/
theorem finiteStep_nonconstantHelixPolygon (k : Fin 2) :
    finiteStepRightQuotient (halfTurningTan nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon) (rightTorsionIdx k) =
      finiteStepLeftQuotient (halfTurningTan nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon) (leftTorsionIdx k) := by
  obtain ⟨h0, h1, h2⟩ := torsionAngle_nonconstantHelixPolygon_eq
  have hsin : ∀ j : Fin 3, Real.sin (torsionAngle nonconstantHelixPolygon j) ≠ 0 := fun j => by
    fin_cases j <;> [rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, h0];
      rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, h1];
      rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, h2]] <;> rw [Real.sin_arctan] <;> positivity
  exact finiteStep_of_isCompatibleRotationSeq isCompatibleBinormalCoeffs_nonconstantHelixPolygon
    hsin k

/-- Exact closed-form values of the finite-step quotients on `nonconstantHelixPolygon`
($\sqrt{9800/5553} \approx 1.328462198722335$ for $k = 0$ and
$10\sqrt{26}/39 \approx 1.307440900921227$ for $k = 1$). -/
theorem finiteStep_nonconstantHelixPolygon_values :
    finiteStepRightQuotient (halfTurningTan nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon) (rightTorsionIdx (n := 5) 0) = √(9800 / 5553) ∧
      finiteStepLeftQuotient (halfTurningTan nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon) (leftTorsionIdx (n := 5) 0) = √(9800 / 5553) ∧
      finiteStepRightQuotient (halfTurningTan nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon) (rightTorsionIdx (n := 5) 1) = 10 * √26 / 39 ∧
      finiteStepLeftQuotient (halfTurningTan nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon) (leftTorsionIdx (n := 5) 1) = 10 * √26 / 39 ∧
      |√(9800 / 5553 : ℝ) - 1.328462198722335| < 1e-14 ∧
      |10 * √(26 : ℝ) / 39 - 1.307440900921227| < 1e-14 := by
  obtain ⟨h0, h1, h2⟩ := torsionAngle_nonconstantHelixPolygon_eq
  have hsin : ∀ j : Fin 3, Real.sin (torsionAngle nonconstantHelixPolygon j) ≠ 0 := fun j => by
    fin_cases j <;> [rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, h0];
      rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, h1];
      rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, h2]] <;> rw [Real.sin_arctan] <;> positivity
  have hL := finiteStepLeftQuotient_eq_of_compat isCompatibleBinormalCoeffs_nonconstantHelixPolygon
    hsin
  have hR := finiteStepRightQuotient_eq_of_compat isCompatibleBinormalCoeffs_nonconstantHelixPolygon
    hsin
  have hR0 := (hR (rightTorsionIdx (n := 5) 0)).symm
  have hL0 := (hL (leftTorsionIdx (n := 5) 0)).symm
  have hR1 := (hR (rightTorsionIdx (n := 5) 1)).symm
  have hL1 := (hL (leftTorsionIdx (n := 5) 1)).symm
  simp only [prevFrameIdx_eq, currFrameIdx_eq, leftTorsionIdx_eq, rightTorsionIdx_eq]
    at hR0 hL0 hR1 hL1
  have hsq1 : |√(9800 / 5553 : ℝ) - 1.328462198722335| < 1e-14 := by
    have hlo : 1.328462198722335 - 1e-14 < √(9800 / 5553 : ℝ) := by
      refine (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hhi : √(9800 / 5553 : ℝ) < 1.328462198722335 + 1e-14 := by
      refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith
  have hsq2 : |10 * √(26 : ℝ) / 39 - 1.307440900921227| < 1e-14 := by
    have hlo : 39 / 10 * (1.307440900921227 - 1e-14) < √(26 : ℝ) := by
      refine (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hhi : √(26 : ℝ) < 39 / 10 * (1.307440900921227 + 1e-14) := by
      refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith
  refine ⟨hR0.trans ?_, hL0.trans ?_, hR1.trans ?_, hL1.trans ?_, hsq1, hsq2⟩ <;>
    simp [nonconstantHelixBinormalCoeffs]

/-- `nonconstantHelixBinormalCoeffs` equals `compatibleBinormalCoeff` on
`nonconstantHelixPolygon`. -/
theorem nonconstantHelixBinormalCoeffs_eq_compatibleBinormalCoeff :
    nonconstantHelixBinormalCoeffs =
      compatibleBinormalCoeff (halfTurningTan nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon) := by
  obtain ⟨h0, h1, h2⟩ := torsionAngle_nonconstantHelixPolygon_eq
  have hφ : ∀ j : Fin 3,
      torsionAngle nonconstantHelixPolygon j ≠ 0 ∧
        torsionAngle nonconstantHelixPolygon j ≠ π := fun j => by
    fin_cases j
    · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, h0]
      exact ⟨(Real.arctan_pos.mpr (by norm_num)).ne',
        (Real.arctan_lt_pi_div_two _ |>.trans (by linarith [Real.pi_pos])).ne⟩
    · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, h1]
      exact ⟨(Real.arctan_pos.mpr (by norm_num)).ne',
        (Real.arctan_lt_pi_div_two _ |>.trans (by linarith [Real.pi_pos])).ne⟩
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, h2]
      exact ⟨(Real.arctan_pos.mpr (by norm_num)).ne',
        (Real.arctan_lt_pi_div_two _ |>.trans (by linarith [Real.pi_pos])).ne⟩
  have hsin : ∀ j : Fin 3, Real.sin (torsionAngle nonconstantHelixPolygon j) ≠ 0 := fun j => by
    fin_cases j <;> [rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, h0];
      rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, h1];
      rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, h2]] <;> rw [Real.sin_arctan] <;> positivity
  have hcompat : IsFiniteStepCompatible (halfTurningTan nonconstantHelixPolygon)
      (torsionAngle nonconstantHelixPolygon) := finiteStep_nonconstantHelixPolygon
  have hy₀ : IsCompatibleBinormalCoeffs nonconstantHelixPolygon
      (compatibleBinormalCoeff (halfTurningTan nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon)) :=
    isCompatibleRotationSeq_compatibleBinormalCoeff hsin hcompat
  exact isCompatibleBinormalCoeffs_unique_of_torsionAngle_ne_pi
    isFrenetPolygonalCurve_nonconstantHelixPolygon
    isCompatibleBinormalCoeffs_nonconstantHelixPolygon hy₀ (hφ 0).2

/-- Rotation-radius invariant $x_i^2 + y_i^2 = (4/3)^2$ at every interior vertex. -/
theorem compatRotation_radius_nonconstantHelixPolygon (i : Fin 4) :
    halfTurningTan nonconstantHelixPolygon i ^ 2 + nonconstantHelixBinormalCoeffs i ^ 2 =
      (4 / 3) ^ 2 := by
  have hnorm := norm_sq_conservedFrameVec isFrenetPolygonalCurve_nonconstantHelixPolygon
    nonconstantHelixBinormalCoeffs i
  rw [conservedFrameVec_nonconstantHelixPolygon i, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three] at hnorm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hnorm
  norm_num at hnorm; linarith

/-- Reconstructed axis direction and $\cos\alpha = 3/5$ on `nonconstantHelixPolygon` via both
`compatibleBinormalCoeff` and `nonconstantHelixBinormalCoeffs`. -/
theorem reconstructedAxisDir_nonconstantHelixPolygon (i : Fin 4) :
    reconstructedAxisDir nonconstantHelixPolygon
        (compatibleBinormalCoeff (halfTurningTan nonconstantHelixPolygon)
          (torsionAngle nonconstantHelixPolygon)) i = toLp 2 ![0, 0, 1] ∧
      reconstructedCosAlpha nonconstantHelixPolygon
        (compatibleBinormalCoeff (halfTurningTan nonconstantHelixPolygon)
          (torsionAngle nonconstantHelixPolygon)) i = 3 / 5 ∧
      reconstructedAxisDir nonconstantHelixPolygon nonconstantHelixBinormalCoeffs i =
        toLp 2 ![0, 0, 1] ∧
      reconstructedCosAlpha nonconstantHelixPolygon nonconstantHelixBinormalCoeffs i = 3 / 5 := by
  have hsq : √(1 + halfTurningTan nonconstantHelixPolygon i ^ 2 +
      nonconstantHelixBinormalCoeffs i ^ 2) = 5 / 3 := by
    rw [add_assoc, compatRotation_radius_nonconstantHelixPolygon i,
      show (1 : ℝ) + (4 / 3) ^ 2 = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdir : reconstructedAxisDir nonconstantHelixPolygon nonconstantHelixBinormalCoeffs i =
      toLp 2 ![0, 0, 1] := by
    rw [reconstructedAxisDir_def, hsq, conservedFrameVec_nonconstantHelixPolygon i]
    ext k; fin_cases k <;> simp
  have hcos : reconstructedCosAlpha nonconstantHelixPolygon nonconstantHelixBinormalCoeffs i =
      3 / 5 := by
    rw [reconstructedCosAlpha_def, hsq]; norm_num
  rw [← nonconstantHelixBinormalCoeffs_eq_compatibleBinormalCoeff]
  exact ⟨hdir, hcos, hdir, hcos⟩

/-- Verified decimal approximations of the torsion angles of `nonconstantHelixPolygon`:
$(\phi_0, \phi_1, \phi_2) \approx (0.282900854, 0.282900854, 0.394791120)$. -/
theorem torsionAngle_nonconstantHelixPolygon_approx :
    |torsionAngle nonconstantHelixPolygon 0 - 0.282900854| < 1e-8 ∧
      |torsionAngle nonconstantHelixPolygon 1 - 0.282900854| < 1e-8 ∧
      |torsionAngle nonconstantHelixPolygon 2 - 0.394791120| < 1e-8 := by
  obtain ⟨h0, h1, h2⟩ := torsionAngle_nonconstantHelixPolygon_eq
  have hb0 : |Real.arctan (25 / 86) - 0.282900854| < 1e-8 :=
    abs_arctan_sub_lt_of_sin_cos (25 / 86) 0.282900854 1e-8 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : |Real.arctan (5 / 12) - 0.394791120| < 1e-8 :=
    abs_arctan_sub_lt_of_sin_cos (5 / 12) 0.394791120 1e-8 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h0 ▸ hb0, h1 ▸ hb0, h2 ▸ hb2⟩

/-- Explicit phase parametrization of `nonconstantHelixPolygon` at $\alpha = \arctan(4/3)$
($\tan \alpha = 4/3$, $\cos \alpha = 3/5$) with phase symmetry $\psi_0 = \psi_2 = \psi_3$ forcing
$\phi_1 = \phi_0$ via `IsPhaseParametrization`. -/
theorem phaseParametrization_nonconstantHelixPolygon :
    (∃ ψ : Fin 4 → ℝ,
      IsPhaseParametrization (turningAngle nonconstantHelixPolygon)
        (torsionAngle nonconstantHelixPolygon) (Real.arctan (4 / 3)) ψ ∧
        Real.tan (Real.arctan (4 / 3)) = 4 / 3 ∧ Real.cos (Real.arctan (4 / 3)) = 3 / 5 ∧
        ψ 0 = ψ 2 ∧ ψ 2 = ψ 3) ∧
      ∀ {α : ℝ} {ψ : Fin 4 → ℝ},
        IsPhaseParametrization (turningAngle nonconstantHelixPolygon)
          (torsionAngle nonconstantHelixPolygon) α ψ →
        ψ 0 = ψ 2 →
        torsionAngle nonconstantHelixPolygon 1 = torsionAngle nonconstantHelixPolygon 0 := by
  constructor
  · obtain ⟨⟨α, ψ⟩, ⟨hparam, hcos, hy_sin⟩, -⟩ :=
      phaseParametrization_unique_for_direction (n := 5) (by decide)
        isFrenetPolygonalCurve_nonconstantHelixPolygon (norm_toLp_fin3 _ _ _ (by norm_num))
        (by norm_num) inner_unitEdgeTangent_nonconstantHelixPolygon
    dsimp only at hparam hcos hy_sin
    have hα_pos : 0 < α := hparam.1.1
    have hα_lt : α < π / 2 := hparam.1.2
    have hsin : Real.sin α = 4 / 5 := by
      have hsq : Real.sin α ^ 2 = (4 / 5) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq α; rw [hcos] at hsc; linarith
      have hspos := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
      exact (sq_eq_sq₀ hspos.le (by norm_num)).mp hsq
    have htan : Real.tan α = 4 / 3 := by rw [Real.tan_eq_sin_div_cos, hsin, hcos]; norm_num
    have hα_eq : α = Real.arctan (4 / 3) := by
      rw [← htan, Real.arctan_tan] <;> linarith [Real.pi_pos]
    subst hα_eq
    have hy_eq : ∀ i : Fin 4, Real.tan (Real.arctan (4 / 3)) * Real.sin (ψ i) =
        nonconstantHelixBinormalCoeffs i := fun i => by
      rw [hy_sin i, nonconstantHelixBinormalCoeffs_eq_formula i]
    have h02 : ψ 0 = ψ 2 := by
      refine Real.injOn_sin ⟨(hparam.2.1 0).1.le, (hparam.2.1 0).2.le⟩
        ⟨(hparam.2.1 2).1.le, (hparam.2.1 2).2.le⟩ ?_
      have hs0 := hy_eq 0; have hs2 := hy_eq 2
      have hv : nonconstantHelixBinormalCoeffs 0 = nonconstantHelixBinormalCoeffs 2 := by
        simp [nonconstantHelixBinormalCoeffs]
      rw [htan] at hs0 hs2; linarith
    have h23 : ψ 2 = ψ 3 := by
      refine Real.injOn_sin ⟨(hparam.2.1 2).1.le, (hparam.2.1 2).2.le⟩
        ⟨(hparam.2.1 3).1.le, (hparam.2.1 3).2.le⟩ ?_
      have hs2 := hy_eq 2; have hs3 := hy_eq 3
      have hv : nonconstantHelixBinormalCoeffs 2 = nonconstantHelixBinormalCoeffs 3 := by
        simp [nonconstantHelixBinormalCoeffs]
      rw [htan] at hs2 hs3; linarith
    exact ⟨ψ, hparam, htan, hcos, h02, h23⟩
  · intro α ψ hparam h02
    have hφ0 := hparam.2.2.2 0
    have hφ1 := hparam.2.2.2 1
    rw [prevFrameIdx_eq, currFrameIdx_eq] at hφ0 hφ1
    change (torsionAngle nonconstantHelixPolygon 0 : Real.Angle) =
      ((π - ψ 0 - ψ 1 : ℝ) : Real.Angle) at hφ0
    change (torsionAngle nonconstantHelixPolygon 1 : Real.Angle) =
      ((π - ψ 1 - ψ 2 : ℝ) : Real.Angle) at hφ1
    have hang : (torsionAngle nonconstantHelixPolygon 1 : Real.Angle) =
        (torsionAngle nonconstantHelixPolygon 0 : Real.Angle) := by
      rw [hφ1, hφ0, h02]; ring_nf
    have hm0 := torsionAngle_mem_Ioc nonconstantHelixPolygon 0
    have hm1 := torsionAngle_mem_Ioc nonconstantHelixPolygon 1
    rw [← Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hm1,
      ← Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hm0, hang]

/-- Nonuniform positive edge lengths $(0.45, 1.55, 0.75, 1.35, 0.60)$. -/
noncomputable def nonconstantRescaledLengths : Fin 5 → ℝ :=
  ![9 / 20, 31 / 20, 3 / 4, 27 / 20, 3 / 5]

/-- Rescaled polygon sharing the unit edge tangents of `nonconstantHelixPolygon`. -/
noncomputable def nonconstantRescaledPolygon : Fin 6 → ℝ³ :=
  reedgePolygon nonconstantHelixPolygon nonconstantRescaledLengths

/-- Positive rescaling preserves Frenet admissibility, tangents, angles, and helicity. -/
theorem nonconstantRescaledPolygon_spec :
    IsFrenetPolygonalCurve nonconstantRescaledPolygon ∧
      unitEdgeTangent nonconstantRescaledPolygon = unitEdgeTangent nonconstantHelixPolygon ∧
      turningAngle nonconstantRescaledPolygon = turningAngle nonconstantHelixPolygon ∧
      torsionAngle nonconstantRescaledPolygon = torsionAngle nonconstantHelixPolygon ∧
      IsNonOrthogonalDiscreteGeneralHelix nonconstantRescaledPolygon := by
  have hℓ : ∀ i : Fin 5, 0 < nonconstantRescaledLengths i := fun i => by
    fin_cases i <;> norm_num [nonconstantRescaledLengths]
  have hnz := hasNonzeroEdges_nonconstantHelixPolygon
  have htan : unitEdgeTangent nonconstantRescaledPolygon =
      unitEdgeTangent nonconstantHelixPolygon :=
    funext fun i => unitEdgeTangent_reedgePolygon hnz hℓ i
  refine ⟨isFrenetPolygonalCurve_reedgePolygon isFrenetPolygonalCurve_nonconstantHelixPolygon hℓ,
    htan, funext fun i => turningAngle_reedgePolygon hnz hℓ i,
    funext fun j => torsionAngle_reedgePolygon hnz hℓ j,
    toLp 2 ![0, 0, 1], norm_toLp_fin3 _ _ _ (by norm_num), 3 / 5, by norm_num, fun i => ?_⟩
  rw [congrFun htan i, inner_unitEdgeTangent_nonconstantHelixPolygon i]

end NonconstantHelix

section PlanarBranchExamples

/-- Four unit tangents forming a closed convex square in the $xy$-plane. -/
noncomputable def planarConvexTangents : Fin 4 → ℝ³ :=
  ![toLp 2 ![1, 0, 0], toLp 2 ![0, 1, 0], toLp 2 ![-1, 0, 0], toLp 2 ![0, -1, 0]]

/-- Closed convex 4-gon in the $xy$-plane with unit edges. -/
noncomputable def planarConvexPolygon : Fin 5 → ℝ³ :=
  polygonFromTangents 0 (fun _ => 1) planarConvexTangents

private lemma norm_planarConvexTangents (i : Fin 4) : ‖planarConvexTangents i‖ = 1 := by
  fin_cases i <;> exact norm_toLp_fin3 _ _ _ (by norm_num)

private lemma unitEdgeTangent_planarConvexPolygon (i : Fin 4) :
    unitEdgeTangent planarConvexPolygon i = planarConvexTangents i :=
  unitEdgeTangent_polygonFromTangents_unit norm_planarConvexTangents i

private lemma planarConvexPolygon_eq :
    planarConvexPolygon =
      ![0, toLp 2 ![1, 0, 0], toLp 2 ![1, 1, 0], toLp 2 ![0, 1, 0], 0] := by
  let s := @pft_step_toLp 4 planarConvexTangents
  have h0 : planarConvexPolygon 0 = 0 := rfl
  have h1 := s 0 1 0 1 0 0 rfl rfl (pft_zero_toLp _) rfl (by norm_num)
  have h2 := s 1 2 1 1 1 0 rfl rfl h1 rfl (by norm_num)
  have h3 := s 2 3 2 0 1 0 rfl rfl h2 rfl (by norm_num)
  have h4 : planarConvexPolygon 4 = 0 := by
    rw [show planarConvexPolygon 4 = toLp 2 ![0, 0, 0] from
      s 3 4 3 0 0 0 rfl rfl h3 rfl (by norm_num)]
    ext k; fin_cases k <;> rfl
  funext k; fin_cases k <;> [exact h0; exact h1; exact h2; exact h3; exact h4]

/-- `planarConvexPolygon` closes up and lies entirely in the $xy$-plane. -/
theorem planarConvexPolygon_closed_and_xy :
    planarConvexPolygon 4 = planarConvexPolygon 0 ∧
      ∀ k : Fin 5, (planarConvexPolygon k).ofLp 2 = 0 := by
  rw [planarConvexPolygon_eq]; exact ⟨rfl, fun k => by fin_cases k <;> simp⟩

/-- `planarConvexPolygon` is a Frenet polygonal curve. -/
theorem isFrenetPolygonalCurve_planarConvexPolygon :
    IsFrenetPolygonalCurve planarConvexPolygon := by
  refine isFrenetPolygonalCurve_fin4 norm_planarConvexTangents ?_ ?_ ?_ <;>
    simp [planarConvexTangents, inner_toLp_fin3]

/-- Every unit edge tangent of `planarConvexPolygon` is orthogonal to $e_3$. -/
theorem inner_unitEdgeTangent_planarConvexPolygon (i : Fin 4) :
    ⟪unitEdgeTangent planarConvexPolygon i, toLp 2 ![0, 0, 1]⟫ = 0 := by
  rw [unitEdgeTangent_planarConvexPolygon i]
  fin_cases i <;> simp [planarConvexTangents, inner_toLp_fin3]

/-- `planarConvexPolygon` lies in the orthogonal helical branch only. -/
theorem isDiscreteGeneralHelix_planarConvexPolygon :
    HasHelicalDirection planarConvexPolygon (toLp 2 ![0, 0, 1]) ∧
      IsDiscreteGeneralHelix planarConvexPolygon ∧
      ¬ IsNonOrthogonalDiscreteGeneralHelix planarConvexPolygon := by
  have hdir : HasHelicalDirection planarConvexPolygon (toLp 2 ![0, 0, 1]) :=
    ⟨norm_toLp_fin3 _ _ _ (by norm_num), 0, inner_unitEdgeTangent_planarConvexPolygon⟩
  refine ⟨hdir, ⟨_, hdir⟩, not_nonOrthogonal_of_opp_tangents norm_planarConvexTangents 0 2 ?_⟩
  ext k; fin_cases k <;> simp [planarConvexTangents]

/-- Every signed torsion angle of `planarConvexPolygon` vanishes ($\phi_j = 0$). -/
theorem torsionAngle_planarConvexPolygon (j : Fin 2) :
    torsionAngle planarConvexPolygon j = 0 := by
  let f := @db_xy_unit planarConvexTangents norm_planarConvexTangents
  have h0 := f 0 1 rfl rfl (by norm_num)
  have h1 := f 1 1 rfl rfl (by norm_num)
  have h2 := f 2 1 rfl rfl (by norm_num)
  have hn : ‖toLp 2 ![0, 0, (1 : ℝ)]‖ = 1 := norm_toLp_fin3 0 0 1 (by norm_num)
  fin_cases j <;> [exact torsionAngle_eq_zero_of_binormal_eq (n := 4) 0 hn h0 h1;
    exact torsionAngle_eq_zero_of_binormal_eq (n := 4) 1 hn h1 h2]

/-- Four unit tangents forming a planar polygon in the $xy$-plane with a binormal reversal. -/
noncomputable def planarReversingTangents : Fin 4 → ℝ³ :=
  ![toLp 2 ![1, 0, 0], toLp 2 ![0, 1, 0], toLp 2 ![1, 0, 0], toLp 2 ![0, -1, 0]]

/-- Four-edge planar polygon in the $xy$-plane exhibiting $\phi_0 = \pi$ and $\phi_1 = 0$. -/
noncomputable def planarReversingPolygon : Fin 5 → ℝ³ :=
  polygonFromTangents 0 (fun _ => 1) planarReversingTangents

private lemma norm_planarReversingTangents (i : Fin 4) : ‖planarReversingTangents i‖ = 1 := by
  fin_cases i <;> exact norm_toLp_fin3 _ _ _ (by norm_num)

private lemma unitEdgeTangent_planarReversingPolygon (i : Fin 4) :
    unitEdgeTangent planarReversingPolygon i = planarReversingTangents i :=
  unitEdgeTangent_polygonFromTangents_unit norm_planarReversingTangents i

private lemma planarReversingPolygon_eq :
    planarReversingPolygon =
      ![0, toLp 2 ![1, 0, 0], toLp 2 ![1, 1, 0], toLp 2 ![2, 1, 0], toLp 2 ![2, 0, 0]] := by
  let s := @pft_step_toLp 4 planarReversingTangents
  have h0 : planarReversingPolygon 0 = 0 := rfl
  have h1 := s 0 1 0 1 0 0 rfl rfl (pft_zero_toLp _) rfl (by norm_num)
  have h2 := s 1 2 1 1 1 0 rfl rfl h1 rfl (by norm_num)
  have h3 := s 2 3 2 2 1 0 rfl rfl h2 rfl (by norm_num)
  have h4 := s 3 4 3 2 0 0 rfl rfl h3 rfl (by norm_num)
  funext k; fin_cases k <;> [exact h0; exact h1; exact h2; exact h3; exact h4]

/-- All vertices of `planarReversingPolygon` lie in the $xy$-plane. -/
theorem planarReversingPolygon_xy (k : Fin 5) : (planarReversingPolygon k).ofLp 2 = 0 := by
  rw [planarReversingPolygon_eq]; fin_cases k <;> simp

/-- `planarReversingPolygon` is a Frenet polygonal curve. -/
theorem isFrenetPolygonalCurve_planarReversingPolygon :
    IsFrenetPolygonalCurve planarReversingPolygon := by
  refine isFrenetPolygonalCurve_fin4 norm_planarReversingTangents ?_ ?_ ?_ <;>
    simp [planarReversingTangents, inner_toLp_fin3]

/-- Every unit edge tangent of `planarReversingPolygon` is orthogonal to $e_3$. -/
theorem inner_unitEdgeTangent_planarReversingPolygon (i : Fin 4) :
    ⟪unitEdgeTangent planarReversingPolygon i, toLp 2 ![0, 0, 1]⟫ = 0 := by
  rw [unitEdgeTangent_planarReversingPolygon i]
  fin_cases i <;> simp [planarReversingTangents, inner_toLp_fin3]

/-- `planarReversingPolygon` lies in the orthogonal helical branch only. -/
theorem isDiscreteGeneralHelix_planarReversingPolygon :
    HasHelicalDirection planarReversingPolygon (toLp 2 ![0, 0, 1]) ∧
      IsDiscreteGeneralHelix planarReversingPolygon ∧
      ¬ IsNonOrthogonalDiscreteGeneralHelix planarReversingPolygon := by
  have hdir : HasHelicalDirection planarReversingPolygon (toLp 2 ![0, 0, 1]) :=
    ⟨norm_toLp_fin3 _ _ _ (by norm_num), 0, inner_unitEdgeTangent_planarReversingPolygon⟩
  refine ⟨hdir, ⟨_, hdir⟩, not_nonOrthogonal_of_opp_tangents norm_planarReversingTangents 1 3 ?_⟩
  ext k; fin_cases k <;> simp [planarReversingTangents]

/-- `planarReversingPolygon` satisfies $\phi_0 = \pi$ and $\phi_1 = 0$. -/
theorem torsionAngle_planarReversingPolygon_eq :
    torsionAngle planarReversingPolygon 0 = π ∧
      torsionAngle planarReversingPolygon 1 = 0 := by
  let f := @db_xy_unit planarReversingTangents norm_planarReversingTangents
  have hB0 : discreteBinormal planarReversingPolygon 0 = toLp 2 ![0, 0, 1] :=
    f 0 1 rfl rfl (by norm_num)
  have hB1 : discreteBinormal planarReversingPolygon 1 = toLp 2 ![0, 0, -1] :=
    f 1 (-1) rfl rfl (by norm_num)
  have hB2 : discreteBinormal planarReversingPolygon 2 = toLp 2 ![0, 0, -1] :=
    f 2 (-1) rfl rfl (by norm_num)
  refine ⟨(torsionAngle_eq_pi_iff_discreteBinormal_eq_neg
      isFrenetPolygonalCurve_planarReversingPolygon 0).mpr ?_,
    torsionAngle_eq_zero_of_binormal_eq (n := 4) 1 (norm_toLp_fin3 0 0 (-1) (by norm_num)) hB1 hB2⟩
  rw [show currFrameIdx (n := 4) 0 = 1 from rfl, show prevFrameIdx (n := 4) 0 = 0 from rfl,
    hB0, hB1]
  ext k; fin_cases k <;> simp

end PlanarBranchExamples

end Papers.arxiv_2609_00673
