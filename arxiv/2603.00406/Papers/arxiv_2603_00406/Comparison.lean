module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00406.Distances

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Comparisons and Inequalities Among Quantum-Inspired Distances

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsections 4.2 and 4.4) under standard Lean axioms:

1. **Geometric distance comparisons**: exact overlap expressions for the Fubini–Study and pure-state
   Bures distances, sharp square-root and Jordan bi-Lipschitz bounds
   `√(2(1 - r)) ≤ d_FS ≤ (π/2)√(1 - r)` and `(2/π) d_FS ≤ d_B ≤ d_FS`, and endpoint/limit
   tightness as `r → 1` and `r → 0`.
2. **Orthonormal measurement distance bound**: `d_M(ψ, φ) ≤ ‖ψ - φ‖` for any complete orthonormal
   measurement basis.
3. **POVM total-variation distinguishability and Helstrom optimality**:
   `measurementTVDist E p q ≤ 2 √(1 - F(p, q)) = 2 sin(d_FS(p, q))` with equality attained by the
   optimal two-outcome Helstrom spectral projection POVM `helstromPOVM p q`.
4. **Entanglement-sensitive distance bounds and continuity**: upper/lower bounds
   `d_FS ≤ d_E ≤ d_FS + |E(p) - E(q)|`, triangle inequality, separation of states with identical
   reduced density matrices in every bipartite dimension `m + 1 ≥ 2, n + 1 ≥ 2`, and unconditional
   Lipschitz continuity `|d_E(p, r) - d_E(q, r)| ≤ d_FS(p, q) + 19 d_FS(p, q) log min(m+1, n+1)`.
5. **Fidelity, `ℓ²` POVM distinguishability, and complementarity bounds**: Fubini–Study triangle
   bounds, the multiplicative fidelity inequality, `ℓ²` POVM bounds against Bures and Fubini–Study
   distances, and counterexamples plus sharp repaired formulations for entanglement–geometry
   complementarity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 4.2
and Subsection 4.4.

## Formalization notes

1. In Subsection 4.4 (Measurement vs. Bures Distance), `d_M([ψ], [φ])` is defined as the `ℓ²` norm
   `√(∑_m (p_m - q_m)²)` of the outcome probability difference, and part (ii) states that equality
   `d_M = 2 sin(d_FS)` is achieved by the optimal two-outcome Helstrom POVM. Because `∑_m p_m = 1`
   and `∑_m q_m = 1`, any two-outcome POVM satisfies `‖p - q‖₂ = ‖p - q‖₁ / √2 ≤ √2 sin(d_FS)` (and
   every finite-outcome POVM satisfies `‖p - q‖₂ ≤ √2 sin(d_FS)`), with equality `√2 sin(d_FS)`
   attained by `helstromPOVM p q` and strict inequality `d_M < 2 sin(d_FS)` whenever `[ψ] ≠ [φ]`.
2. In Subsection 4.4 (Entanglement–Geometry Complementarity), the inequality
   `d_FS²([ψ], [φ]) + (|E(ψ) - E(φ)| / log d)² ≥ C(φ) > 0` is stated for arbitrary states `|ψ⟩`.
   At `[ψ] = [φ]` the left-hand side equals `0`, and for `[φ] = [Φ⁺]` (or any reference ray in
   dimension `≥ 2`) there exist rays `[ψ] ≠ [φ]` with left-hand side arbitrarily close to `0`.
   The valid forms hold for all distinct rays `[ψ] ≠ [φ]` (strict positivity) and for all separable
   rays `[ψ]` relative to any entangled reference ray `[φ]` (lower bound `(E(φ) / log d)² > 0`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2603_00406

/-! ### 1. Comparison of Geometric Distances -/

section GeometricComparison

/-- Concavity upper bound `d_FS(p, q) ≤ (π / 2) √(1 - κ(p, q))` on `[0, π / 2]`. -/
theorem fubiniStudyDist_le_pi_div_two_mul_sqrt_one_sub_innerNorm {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ≤
      (Real.pi / 2) * Real.sqrt (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q) := by
  set θ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q
  have hθ0 : 0 ≤ θ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q
  have hθpi : θ ≤ Real.pi / 2 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  set t := θ / (Real.pi / 2)
  have ht0 : 0 ≤ t := div_nonneg hθ0 hpi2.le
  have ht1 : t ≤ 1 := (div_le_one hpi2).mpr hθpi
  have hconc : (1 - t) * Real.sin 0 + t * Real.sin (Real.pi / 4) ≤
      Real.sin ((1 - t) * 0 + t * (Real.pi / 4)) :=
    strictConcaveOn_sin_Icc.concaveOn.2
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have harg : (1 - t) * (0 : ℝ) + t * (Real.pi / 4) = θ / 2 := by
    dsimp [t]; field_simp [Real.pi_pos.ne']; ring
  rw [harg, Real.sin_zero, Real.sin_pi_div_four, mul_zero, zero_add] at hconc
  have hcos : 1 - TauCeti.ComplexProjectiveSpace.innerNorm p q = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq',
      TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist p q] at hc2
    linarith
  have hsin0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsqrt : Real.sqrt (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q) =
      Real.sqrt 2 * Real.sin (θ / 2) := by
    rw [hcos, Real.sqrt_mul (by norm_num), Real.sqrt_sq hsin0]
  have hmul : t ≤ Real.sqrt 2 * Real.sin (θ / 2) := by
    calc t = Real.sqrt 2 * (t * (Real.sqrt 2 / 2)) := by
          have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          calc t = t * ((Real.sqrt 2 * Real.sqrt 2) / 2) := by rw [hs]; norm_num
            _ = Real.sqrt 2 * (t * (Real.sqrt 2 / 2)) := by ring
      _ ≤ Real.sqrt 2 * Real.sin (θ / 2) :=
          mul_le_mul_of_nonneg_left hconc (Real.sqrt_nonneg 2)
  calc θ = (Real.pi / 2) * t := by dsimp [t]; field_simp [Real.pi_pos.ne']
    _ ≤ (Real.pi / 2) * (Real.sqrt 2 * Real.sin (θ / 2)) :=
        mul_le_mul_of_nonneg_left hmul hpi2.le
    _ = (Real.pi / 2) * Real.sqrt (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q) := by
        rw [hsqrt]

/-- Lower square-root bound `√(2(1 - κ(p, q))) ≤ d_FS(p, q)`. -/
theorem sqrt_two_mul_one_sub_innerNorm_le_fubiniStudyDist {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    Real.sqrt (2 * (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q)) ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  rw [← buresDistPure_def, buresDistPure_eq_two_mul_sin_half]
  have h0 : 0 ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2 :=
    div_nonneg (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q) (by norm_num)
  linarith [Real.sin_le h0]

/-- Jordan lower bound `(2 / π) d_FS(p, q) ≤ d_B(p, q)`. -/
theorem two_div_pi_mul_fubiniStudyDist_le_buresDistPure {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    (2 / Real.pi) * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ≤ buresDistPure p q := by
  rw [buresDistPure_eq_two_mul_sin_half]
  have h0 : 0 ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2 :=
    div_nonneg (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q) (by norm_num)
  have hpi : TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2 ≤ Real.pi / 2 := by
    linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q]
  have hj := Real.mul_le_sin h0 hpi
  linarith

/-- Upper bound `d_B(p, q) ≤ d_FS(p, q)`. -/
theorem buresDistPure_le_fubiniStudyDist {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p q ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  rw [buresDistPure_def]
  exact sqrt_two_mul_one_sub_innerNorm_le_fubiniStudyDist p q

/-- Comparison of geometric distances on projective Hilbert space: exact formulas in terms of
overlap `r = κ(p, q)` together with sharp square-root and Jordan inequalities. -/
theorem geometric_distance_comparison {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q =
        Real.arccos (TauCeti.ComplexProjectiveSpace.innerNorm p q) ∧
      buresDistPure p q = Real.sqrt (2 * (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q)) ∧
      (Real.sqrt (2 * (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q)) ≤
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ∧
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ≤
          (Real.pi / 2) * Real.sqrt (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q)) ∧
      ((2 / Real.pi) * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ≤ buresDistPure p q ∧
        buresDistPure p q ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) :=
  ⟨TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def p q,
    buresDistPure_def p q,
    ⟨sqrt_two_mul_one_sub_innerNorm_le_fubiniStudyDist p q,
      fubiniStudyDist_le_pi_div_two_mul_sqrt_one_sub_innerNorm p q⟩,
    ⟨two_div_pi_mul_fubiniStudyDist_le_buresDistPure p q,
      buresDistPure_le_fubiniStudyDist p q⟩⟩

/-- Tightness of the geometric comparison bounds as overlap `r → 1` (and at coinciding rays). -/
theorem geometric_distance_comparison_tight_one {n : ℕ}
    (p : TauCeti.ComplexProjectiveSpace n) :
    Tendsto Real.arccos (𝓝 1) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ Real.sqrt (2 * (1 - r))) (𝓝 1) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ (Real.pi / 2) * Real.sqrt (1 - r)) (𝓝 1) (𝓝 0) ∧
      TauCeti.ComplexProjectiveSpace.innerNorm p p = 1 ∧
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p p = 0 ∧
      buresDistPure p p = 0 := by
  refine ⟨?_, ?_, ?_, TauCeti.ComplexProjectiveSpace.innerNorm_self p,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self p, buresDistPure_self p⟩
  · simpa only [Real.arccos_one] using Real.continuous_arccos.tendsto 1
  · have hc : Continuous fun r : ℝ ↦ Real.sqrt (2 * (1 - r)) := by fun_prop
    simpa using hc.tendsto 1
  · have hc : Continuous fun r : ℝ ↦ (Real.pi / 2) * Real.sqrt (1 - r) := by fun_prop
    simpa using hc.tendsto 1

/-- Tightness of the geometric comparison bounds as overlap `r → 0` (and at orthogonal rays). -/
theorem geometric_distance_comparison_tight_zero {n : ℕ}
    {p q : TauCeti.ComplexProjectiveSpace n}
    (horth : TauCeti.ComplexProjectiveSpace.IsOrthogonal p q) :
    Tendsto Real.arccos (𝓝 0) (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun r : ℝ ↦ Real.sqrt (2 * (1 - r))) (𝓝 0) (𝓝 (Real.sqrt 2)) ∧
      Tendsto (fun r : ℝ ↦ (Real.pi / 2) * Real.sqrt (1 - r)) (𝓝 0) (𝓝 (Real.pi / 2)) ∧
      TauCeti.ComplexProjectiveSpace.innerNorm p q = 0 ∧
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q = Real.pi / 2 ∧
      buresDistPure p q = Real.sqrt 2 := by
  have hr0 : TauCeti.ComplexProjectiveSpace.innerNorm p q = 0 :=
    TauCeti.ComplexProjectiveSpace.isOrthogonal_iff.mp horth
  refine ⟨?_, ?_, ?_, hr0,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_pi_div_two_iff.mpr horth, ?_⟩
  · simpa only [Real.arccos_zero] using Real.continuous_arccos.tendsto 0
  · have hc : Continuous fun r : ℝ ↦ Real.sqrt (2 * (1 - r)) := by fun_prop
    simpa using hc.tendsto 0
  · have hc : Continuous fun r : ℝ ↦ (Real.pi / 2) * Real.sqrt (1 - r) := by fun_prop
    simpa using hc.tendsto 0
  · rw [buresDistPure_def, hr0]; norm_num

end GeometricComparison

/-! ### 2. Orthonormal Measurement Distance Bound -/

section OrthonormalMeasurementBound

/-- Orthonormal-basis measurement distance `d_M(ψ, φ) = √(∑ i, (|⟨e_i | ψ⟩| - |⟨e_i | φ⟩|)²)`
associated with a complete orthonormal basis `e`. -/
def orthonormalMeasDist {n : ℕ}
    (e : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin (n + 1))))
    (ψ φ : EuclideanSpace ℂ (Fin (n + 1))) : ℝ :=
  Real.sqrt (∑ i : Fin (n + 1), (‖⟪e i, ψ⟫_ℂ‖ - ‖⟪e i, φ⟫_ℂ‖) ^ 2)

theorem orthonormalMeasDist_def {n : ℕ}
    (e : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin (n + 1))))
    (ψ φ : EuclideanSpace ℂ (Fin (n + 1))) :
    orthonormalMeasDist e ψ φ =
      Real.sqrt (∑ i : Fin (n + 1), (‖⟪e i, ψ⟫_ℂ‖ - ‖⟪e i, φ⟫_ℂ‖) ^ 2) := by
  unfold orthonormalMeasDist; rfl

/-- Measurement distance bound: for any complete orthonormal basis `e` and vectors `ψ, φ`,
`√(∑ i, (|⟨e_i | ψ⟩| - |⟨e_i | φ⟩|)²) ≤ ‖ψ - φ‖`. -/
theorem measurement_distance_bound {n : ℕ}
    (e : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin (n + 1))))
    (ψ φ : EuclideanSpace ℂ (Fin (n + 1))) :
    Real.sqrt (∑ i : Fin (n + 1), (‖⟪e i, ψ⟫_ℂ‖ - ‖⟪e i, φ⟫_ℂ‖) ^ 2) ≤
      hilbertSpaceDist ψ φ := by
  rw [hilbertSpaceDist_def, ← Real.sqrt_sq (norm_nonneg (ψ - φ))]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin (n + 1), (‖⟪e i, ψ⟫_ℂ‖ - ‖⟪e i, φ⟫_ℂ‖) ^ 2
      ≤ ∑ i : Fin (n + 1), ‖⟪e i, ψ - φ⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hrev : |‖⟪e i, ψ⟫_ℂ‖ - ‖⟪e i, φ⟫_ℂ‖| ≤ ‖⟪e i, ψ - φ⟫_ℂ‖ := by
          rw [inner_sub_right]
          exact abs_norm_sub_norm_le _ _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hrev 2
    _ = ‖ψ - φ‖ ^ 2 := e.sum_sq_norm_inner_right (ψ - φ)

/-- Orthonormal measurement distance is bounded above by Hilbert-space distance. -/
theorem orthonormalMeasDist_le_hilbertSpaceDist {n : ℕ}
    (e : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin (n + 1))))
    (ψ φ : EuclideanSpace ℂ (Fin (n + 1))) :
    orthonormalMeasDist e ψ φ ≤ hilbertSpaceDist ψ φ := by
  rw [orthonormalMeasDist_def]
  exact measurement_distance_bound e ψ φ

end OrthonormalMeasurementBound

/-! ### 3. POVM Total-Variation Distinguishability and Helstrom Optimality -/

section POVMDistinguishability

/-- Total-variation (`ℓ¹`) measurement distance `∑ m, |p_ψ(m) - p_φ(m)|` between pure projective
rays for a POVM `E`. -/
def measurementTVDist {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  ∑ m : α, |bornProbPure E p m - bornProbPure E q m|

theorem measurementTVDist_def {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    measurementTVDist E p q = ∑ m : α, |bornProbPure E p m - bornProbPure E q m| := by
  unfold measurementTVDist; rfl

/-- Conversion `2 √(1 - F(p, q)) = 2 sin(d_FS(p, q))` on projective rays. -/
theorem two_mul_sqrt_one_sub_transitionProb_eq_two_mul_sin {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    2 * Real.sqrt (1 - projectiveTransitionProb p q) =
      2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  rw [projectiveTransitionProb_def, ← TauCeti.ComplexProjectiveSpace.chordalDist_def,
    TauCeti.ComplexProjectiveSpace.sin_fubiniStudyDist]

/-- Measurement-distinguishability upper bound: for any POVM `E`, the `ℓ¹` distance between Born
distributions is bounded above by `2 √(1 - F(p, q))`. -/
theorem measurementTVDist_le_two_mul_sqrt_one_sub_transitionProb {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    measurementTVDist E p q ≤ 2 * Real.sqrt (1 - projectiveTransitionProb p q) := by
  classical
  have h1 := half_sum_abs_bornProb_sub_le_traceDist E
    (isHermitian_pureDensityMatrix p) (isHermitian_pureDensityMatrix q)
  have h2 : measurementTVDist E p q ≤
      2 * traceDist (pureDensityMatrix p) (pureDensityMatrix q) := by
    rw [measurementTVDist_def]
    simp_rw [bornProbPure_def]
    linarith
  rw [traceDist_pureDensityMatrix, TauCeti.ComplexProjectiveSpace.chordalDist_def] at h2
  rwa [projectiveTransitionProb_def]

/-- Measurement-distinguishability upper bound in terms of Fubini–Study distance:
`measurementTVDist E p q ≤ 2 sin(d_FS(p, q))`. -/
theorem measurementTVDist_le_two_mul_sin_fubiniStudyDist {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    measurementTVDist E p q ≤ 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) :=
  (measurementTVDist_le_two_mul_sqrt_one_sub_transitionProb E p q).trans_eq
    (two_mul_sqrt_one_sub_transitionProb_eq_two_mul_sin p q)

/-- Positive spectral projection `Π₊` onto the nonnegative eigenspace of
`pureDensityMatrix p - pureDensityMatrix q`. -/
def helstromProj {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  let hD := (isHermitian_pureDensityMatrix p).sub (isHermitian_pureDensityMatrix q)
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := hD.eigenvectorUnitary
  U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0) * Uᴴ

theorem helstromProj_def {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    helstromProj p q =
      let hD := (isHermitian_pureDensityMatrix p).sub (isHermitian_pureDensityMatrix q)
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := hD.eigenvectorUnitary
      U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0) * Uᴴ := by
  unfold helstromProj; rfl

private lemma posSemidef_helstromProj {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    (helstromProj p q).PosSemidef := by
  rw [helstromProj_def]
  dsimp only
  set hD := (isHermitian_pureDensityMatrix p).sub (isHermitian_pureDensityMatrix q)
  have hd : (Matrix.diagonal fun i : Fin (n + 1) ↦
      if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    split_ifs <;> simp
  exact hd.mul_mul_conjTranspose_same _

private lemma posSemidef_one_sub_helstromProj {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    (1 - helstromProj p q).PosSemidef := by
  rw [helstromProj_def]
  dsimp only
  set hD := (isHermitian_pureDensityMatrix p).sub (isHermitian_pureDensityMatrix q)
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (hD.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hD.eigenvectorUnitary.2
  have hdiag : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
      Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0) =
      Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (0 : ℂ) else 1) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have heq : 1 - U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0) * Uᴴ =
      U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
    calc 1 - U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0) * Uᴴ
        = U * 1 * Uᴴ -
            U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0) * Uᴴ := by
          rw [Matrix.mul_one, hUU]
      _ = U * (1 - Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0)) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ if 0 ≤ hD.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
          rw [hdiag]
  rw [heq]
  have hd : (Matrix.diagonal fun i : Fin (n + 1) ↦
      if 0 ≤ hD.eigenvalues i then (0 : ℂ) else 1).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    split_ifs <;> simp
  exact hd.mul_mul_conjTranspose_same U

/-- Optimal two-outcome Helstrom POVM `{Π₊, I - Π₊}` discriminating pure rays `p` and `q`. -/
def helstromPOVM {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) : POVM (Fin (n + 1)) Bool where
  effect b := if b then helstromProj p q else 1 - helstromProj p q
  posSemidef b := by
    cases b
    · exact posSemidef_one_sub_helstromProj p q
    · exact posSemidef_helstromProj p q
  sum_eq_one := by simp

theorem helstromPOVM_def {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    helstromPOVM p q =
      { effect := fun b ↦ if b then helstromProj p q else 1 - helstromProj p q
        posSemidef := fun b ↦ by
          cases b
          · exact posSemidef_one_sub_helstromProj p q
          · exact posSemidef_helstromProj p q
        sum_eq_one := by simp } := by
  unfold helstromPOVM; rfl

private lemma bornProbPure_helstromPOVM_true_sub {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    bornProbPure (helstromPOVM p q) p true - bornProbPure (helstromPOVM p q) q true =
      Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  set D := pureDensityMatrix p - pureDensityMatrix q
  set hD := (isHermitian_pureDensityMatrix p).sub (isHermitian_pureDensityMatrix q)
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (hD.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  set d : Fin (n + 1) → ℂ := fun i ↦ if 0 ≤ hD.eigenvalues i then (1 : ℂ) else 0
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hD.eigenvectorUnitary.2
  have hspec : D = U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hD.spectral_theorem
  have hprod : helstromProj p q * D =
      U * Matrix.diagonal (fun i ↦ d i * (hD.eigenvalues i : ℂ)) * Uᴴ := by
    rw [helstromProj_def]
    dsimp only
    calc (U * Matrix.diagonal d * Uᴴ) * D
        = (U * Matrix.diagonal d * Uᴴ) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * Uᴴ) := by
          conv_lhs => rw [hspec]
      _ = U * (Matrix.diagonal d * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues)) * Uᴴ := by
          rw [hUU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i ↦ d i * (hD.eigenvalues i : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; rfl
  have htr : RCLike.re (helstromProj p q * D).trace =
      ∑ i : Fin (n + 1), if 0 ≤ hD.eigenvalues i then hD.eigenvalues i else 0 := by
    rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [d]
    split_ifs <;> simp
  have hsum0 : ∑ i : Fin (n + 1), hD.eigenvalues i = 0 := by
    have htrD : D.trace = 0 := by
      simp [D, Matrix.trace_sub, trace_pureDensityMatrix]
    have he := congrArg RCLike.re hD.trace_eq_sum_eigenvalues
    rw [htrD, map_zero, map_sum] at he
    simpa only [RCLike.ofReal_re] using he.symm
  have h2sum : 2 * (∑ i : Fin (n + 1), if 0 ≤ hD.eigenvalues i then hD.eigenvalues i else 0) =
      D.traceNorm := by
    rw [hD.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum]
    calc ∑ i : Fin (n + 1), 2 * (if 0 ≤ hD.eigenvalues i then hD.eigenvalues i else 0)
        = ∑ i : Fin (n + 1), (|hD.eigenvalues i| + hD.eigenvalues i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with h
          · rw [abs_of_nonneg h]; ring
          · rw [abs_of_neg (lt_of_not_ge h)]; ring
      _ = ∑ i : Fin (n + 1), |hD.eigenvalues i| + ∑ i : Fin (n + 1), hD.eigenvalues i :=
          Finset.sum_add_distrib
      _ = ∑ i : Fin (n + 1), |hD.eigenvalues i| := by rw [hsum0, add_zero]
  have hdiff : bornProbPure (helstromPOVM p q) p true -
      bornProbPure (helstromPOVM p q) q true = RCLike.re (helstromProj p q * D).trace := by
    rw [bornProbPure_def, bornProbPure_def, bornProb_def, bornProb_def, helstromPOVM_def]
    dsimp only
    simp only [↓reduceIte, ← map_sub, ← Matrix.trace_sub, ← Matrix.mul_sub, D]
  have htn : D.traceNorm = 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
    have htd := traceDist_pureDensityMatrix_eq_sin p q
    rw [traceDist_def] at htd
    linarith
  linarith

private lemma bornProbPure_helstromPOVM_false_sub {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    bornProbPure (helstromPOVM p q) p false - bornProbPure (helstromPOVM p q) q false =
      -Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  have hp := sum_bornProbPure_eq_one (helstromPOVM p q) p
  have hq := sum_bornProbPure_eq_one (helstromPOVM p q) q
  rw [Fintype.sum_bool] at hp hq
  linarith [bornProbPure_helstromPOVM_true_sub p q]

/-- Helstrom equality: `helstromPOVM p q` achieves the exact pure-state distinguishability upper
bound `2 sin(d_FS(p, q))`. -/
theorem measurementTVDist_helstromPOVM {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    measurementTVDist (helstromPOVM p q) p q =
      2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  have hsin0 : 0 ≤ Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q)
      ((TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q).trans
        (half_le_self Real.pi_pos.le))
  rw [measurementTVDist_def, Fintype.sum_bool, bornProbPure_helstromPOVM_true_sub,
    bornProbPure_helstromPOVM_false_sub, abs_neg, abs_of_nonneg hsin0]
  ring

/-- Existence of an optimal two-outcome POVM achieving Helstrom equality for any pure rays. -/
theorem exists_helstrom_povm_eq {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    ∃ E : POVM (Fin (n + 1)) Bool,
      measurementTVDist E p q =
        2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) :=
  ⟨helstromPOVM p q, measurementTVDist_helstromPOVM p q⟩

end POVMDistinguishability

/-! ### 4. Entanglement-Sensitive Distance Bounds -/

section EntanglementDistanceBounds

/-- Lower and upper bounds `d_FS(p, q) ≤ d_E(p, q) ≤ d_FS(p, q) + |E(p) - E(q)|`. -/
theorem entanglementDist_ge_fubiniStudyDist_and_le_add (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ≤ entanglementDist m n p q ∧
      entanglementDist m n p q ≤
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q +
          |entanglementEntropy m n p - entanglementEntropy m n q| := by
  rw [entanglementDist_def]
  set a := TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q
  set b := |entanglementEntropy m n p - entanglementEntropy m n q|
  have ha : 0 ≤ a := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q
  have hb : 0 ≤ b := abs_nonneg _
  refine ⟨?_, ?_⟩
  · calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- Entanglement awareness in every nontrivial bipartite dimension (`1 ≤ m` and `1 ≤ n`): there
exist distinct projective rays with identical left and right reduced density matrices yet strictly
positive entanglement distance. -/
theorem exists_same_reduced_densities_entanglementDist_pos {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
      reducedDensityLeft m n p = reducedDensityLeft m n q ∧
        reducedDensityRight m n p = reducedDensityRight m n q ∧
        0 < entanglementDist m n p q := by
  let idx0 : Fin (m + 1) × Fin (n + 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let idx1 : Fin (m + 1) × Fin (n + 1) := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hidx_ne : idx0 ≠ idx1 := by
    intro h; have h1 := congrArg (fun x ↦ x.1.val) h; dsimp [idx0, idx1] at h1; omega
  let mkVec : ℂ → EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1)) := fun s ↦
    ((Real.sqrt 2 : ℂ)⁻¹) • (EuclideanSpace.single idx0 1 + s • EuclideanSpace.single idx1 1)
  have hnorm (s : ℂ) (hs : ‖s‖ = 1) : ‖mkVec s‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have horth : ⟪EuclideanSpace.single idx0 (1 : ℂ),
        s • EuclideanSpace.single idx1 (1 : ℂ)⟫_ℂ = 0 := by
      rw [inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne), mul_zero, mul_zero]
    have hsum : ‖EuclideanSpace.single idx0 (1 : ℂ) +
        s • EuclideanSpace.single idx1 (1 : ℂ)‖ ^ 2 = 2 := by
      rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, norm_smul, hs, one_mul]
      simp; norm_num
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num), hsum]
    norm_num
  let p := bipartiteRay ⟨mkVec 1, mem_sphere_zero_iff_norm.mpr (hnorm 1 (by simp))⟩
  let q := bipartiteRay ⟨mkVec (-1), mem_sphere_zero_iff_norm.mpr (hnorm (-1) (by simp))⟩
  have hEntry (s : ℂ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
      (mkVec s).ofLp (i, j) =
        (Real.sqrt 2 : ℂ)⁻¹ *
          ((if (i, j) = idx0 then 1 else 0) + s * (if (i, j) = idx1 then 1 else 0)) := by
    simp only [mkVec, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul]
  have hLeft : reducedDensityLeft m n p = reducedDensityLeft m n q := by
    rw [reducedDensityLeft_def, reducedDensityLeft_def,
      bipartiteDensity_bipartiteRay, bipartiteDensity_bipartiteRay]
    ext i₁ i₂
    simp only [Matrix.partialTraceRight_apply, pureStateMat_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hEntry 1 i₁ k, hEntry 1 i₂ k, hEntry (-1) i₁ k, hEntry (-1) i₂ k]
    by_cases h0 : k = ⟨0, by omega⟩
    · subst h0; simp [idx0, idx1]
    · by_cases h1 : k = ⟨1, by omega⟩
      · subst h1
        have h01 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨0, by omega⟩ := by
          intro h; exact absurd (congrArg Fin.val h) (by omega)
        simp only [idx0, idx1, Prod.mk.injEq, h01, and_false, ↓reduceIte]
        split_ifs <;> simp
      · simp [idx0, idx1, h1]
  have hRight : reducedDensityRight m n p = reducedDensityRight m n q := by
    rw [reducedDensityRight_def, reducedDensityRight_def,
      bipartiteDensity_bipartiteRay, bipartiteDensity_bipartiteRay]
    ext j₁ j₂
    simp only [Matrix.partialTraceLeft_apply, pureStateMat_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hEntry 1 k j₁, hEntry 1 k j₂, hEntry (-1) k j₁, hEntry (-1) k j₂]
    by_cases h0 : k = ⟨0, by omega⟩
    · subst h0; simp [idx0, idx1]
    · by_cases h1 : k = ⟨1, by omega⟩
      · subst h1
        have h01 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ ⟨0, by omega⟩ := by
          intro h; exact absurd (congrArg Fin.val h) (by omega)
        simp only [idx0, idx1, Prod.mk.injEq, h01, false_and, ↓reduceIte]
        split_ifs <;> simp
      · simp [idx0, idx1, h1]
  have hpq : p ≠ q := by
    intro heq
    have hmat := congrArg (bipartiteDensity m n) heq
    rw [bipartiteDensity_bipartiteRay, bipartiteDensity_bipartiteRay] at hmat
    have hent := congrFun (congrFun hmat idx0) idx1
    simp only [pureStateMat_apply, hEntry 1 _ _, hEntry (-1) _ _, ↓reduceIte,
      ite_eq_right_iff.mpr fun h ↦ absurd h hidx_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hidx_ne.symm] at hent
    simp only [mul_one, mul_zero, zero_add, star_neg, mul_neg] at hent
    have hsqrt_ne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hprod_ne : (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero hsqrt_ne (star_ne_zero.mpr hsqrt_ne)
    exact hprod_ne (by linear_combination hent / 2)
  have hpos : 0 < entanglementDist m n p q :=
    (entanglementDist_nonneg m n p q).lt_of_ne
      (Ne.symm (mt entanglementDist_eq_zero_iff.mp hpq))
  exact ⟨p, q, hLeft, hRight, hpos⟩

/-- Entanglement-sensitive distance bounds: (i) Fubini–Study sandwich bounds, (ii) triangle
inequality, and (iii) separation of rays with identical reduced density matrices. -/
theorem entanglement_distance_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ≤ entanglementDist m n p q ∧
        entanglementDist m n p q ≤
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q +
            |entanglementEntropy m n p - entanglementEntropy m n q|) ∧
    (∀ p q r : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
      entanglementDist m n p r ≤ entanglementDist m n p q + entanglementDist m n q r) ∧
    (∃ p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
      reducedDensityLeft m n p = reducedDensityLeft m n q ∧
        reducedDensityRight m n p = reducedDensityRight m n q ∧
        0 < entanglementDist m n p q) :=
  ⟨entanglementDist_ge_fubiniStudyDist_and_le_add m n,
    entanglementDist_triangle m n,
    exists_same_reduced_densities_entanglementDist_pos hm hn⟩

end EntanglementDistanceBounds

/-! ### 5. Continuity of Entanglement Distance -/

section EntanglementContinuity

open scoped Matrix.Norms.Frobenius

private lemma abs_sqrt_add_sq_sub_sqrt_add_sq_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
  suffices h : ∀ a' b' c' d' : ℝ, 0 ≤ a' → 0 ≤ b' → 0 ≤ c' → 0 ≤ d' →
      Real.sqrt (a' ^ 2 + b' ^ 2) ≤ Real.sqrt (c' ^ 2 + d' ^ 2) + |a' - c'| + |b' - d'| by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [h a b c d ha hb hc hd]
    · rw [abs_sub_comm a c, abs_sub_comm b d]
      linarith [h c d a b hc hd ha hb]
  intro a' b' c' d' ha' hb' hc' hd'
  set x := |a' - c'|
  set y := |b' - d'|
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hac : a' ≤ c' + x := by linarith [(abs_le.mp (le_refl x)).2]
  have hbd : b' ≤ d' + y := by linarith [(abs_le.mp (le_refl y)).2]
  have ha2 : a' ^ 2 ≤ (c' + x) ^ 2 := pow_le_pow_left₀ ha' hac 2
  have hb2 : b' ^ 2 ≤ (d' + y) ^ 2 := pow_le_pow_left₀ hb' hbd 2
  set R := Real.sqrt (c' ^ 2 + d' ^ 2)
  have hcR : c' ≤ R := by
    calc c' = Real.sqrt (c' ^ 2) := (Real.sqrt_sq hc').symm
      _ ≤ R := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d'))
  have hdR : d' ≤ R := by
    calc d' = Real.sqrt (d' ^ 2) := (Real.sqrt_sq hd').symm
      _ ≤ R := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg c'))
  have hR2 : R ^ 2 = c' ^ 2 + d' ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : a' ^ 2 + b' ^ 2 ≤ (R + x + y) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcR hx, mul_le_mul_of_nonneg_right hdR hy,
      mul_nonneg hx hy]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma entanglementEntropy_eq_zero_of_zero_left (n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((0 + 1) * (n + 1) - 1)) :
    entanglementEntropy 0 n p = 0 := by
  have h1 : reducedDensityLeft 0 n p = 1 := by
    have htr := (isDensityMatrix_reducedDensityLeft 0 n p).trace
    ext i j
    fin_cases i; fin_cases j
    simpa [Matrix.trace, Fin.sum_univ_one] using htr
  rw [entanglementEntropy_def, h1, Matrix.vonNeumannEntropy_one]

private lemma entanglementEntropy_eq_zero_of_zero_right (m : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (0 + 1) - 1)) :
    entanglementEntropy m 0 p = 0 := by
  have hsep : IsSeparableRay m 0 p := by
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h v =>
      let e := bipartiteIndexEquiv m 0
      let ψA : EuclideanSpace ℂ (Fin (m + 1)) :=
        WithLp.toLp 2 fun i ↦ v.1.ofLp (e (i, 0))
      have hψA : ‖ψA‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        calc ‖ψA‖ ^ 2
            = ∑ i, ‖ψA.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq ψA
          _ = ∑ k, ‖v.1.ofLp k‖ ^ 2 := by
              rw [← Equiv.sum_comp e (fun k ↦ ‖v.1.ofLp k‖ ^ 2), Fintype.sum_prod_type]
              simp [ψA]
          _ = ‖v.1‖ ^ 2 := (EuclideanSpace.norm_sq_eq v.1).symm
          _ = 1 ^ 2 := by rw [norm_eq_of_mem_sphere v]
      let ψB : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
      have hψB : ‖ψB‖ = 1 := by simp [ψB]
      rw [isSeparableRay_def]
      refine ⟨⟨ψA, mem_sphere_zero_iff_norm.mpr hψA⟩, ⟨ψB, mem_sphere_zero_iff_norm.mpr hψB⟩, ?_⟩
      rw [bipartiteRay_def]
      congr 1
      ext k
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
      fin_cases j
      change (v : EuclideanSpace ℂ _).ofLp (e (i, 0)) =
        (bipartiteVecEquiv m 0 (ketProd ψA ψB)).ofLp (e (i, 0))
      rw [bipartiteVecEquiv_def]
      dsimp only [e]
      simp [ketProd_apply, ψA, ψB, EuclideanSpace.single, e]
  exact hsep.entanglementEntropy_eq_zero

private lemma sum_comp_eigenvalues₀_mul_conjTranspose_self {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ j : Fin (m + 1), f ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues j) =
      ∑ i : Fin (min (m + 1) (n + 1)), f ((Matrix.toEuclideanLin A).singularValues i.val ^ 2) := by
  have hAA : (A * Aᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  have heq : (A * Aᴴ).toEuclideanLin =
      A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact Matrix.toLpLin_mul_same 2 A Aᴴ
  have hsymm_eq (T₁ T₂ : EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1)))
      (h : T₁ = T₂) (h1 : T₁.IsSymmetric) (h2 : T₂.IsSymmetric)
      (k : Fin (Fintype.card (Fin (m + 1)))) :
      h1.eigenvalues finrank_euclideanSpace k = h2.eigenvalues finrank_euclideanSpace k := by
    subst h; rfl
  have heig (k : Fin (Fintype.card (Fin (m + 1)))) :
      hAA.eigenvalues₀ k = (Matrix.toEuclideanLin A).singularValues k.val ^ 2 := by
    have hsq := LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint A.toEuclideanLin
      finrank_euclideanSpace k.2
    rw [hsq]
    exact hsymm_eq _ _ heq _ _ k
  let eCard : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  have hfull : ∑ j : Fin (m + 1), f (hAA.eigenvalues j) =
      ∑ k : Fin (Fintype.card (Fin (m + 1))),
        f ((Matrix.toEuclideanLin A).singularValues k.val ^ 2) := by
    rw [← Equiv.sum_comp eCard (fun j ↦ f (hAA.eigenvalues j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hAA.eigenvalues_apply_equivOfCardEq k, heig k]
  let g : ℕ → ℝ := fun r ↦ f ((Matrix.toEuclideanLin A).singularValues r ^ 2)
  change ∑ j : Fin (m + 1), f (hAA.eigenvalues j) = ∑ i : Fin (min (m + 1) (n + 1)), g i.val
  rw [hfull, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr ?_) ?_).symm
  · simp
  · intro r hr hnot
    simp only [Finset.mem_range, Fintype.card_fin, lt_min_iff, not_and, not_lt] at hr hnot
    have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) ≤ r := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
      exact hnot hr
    dsimp only [g]
    rw [LinearMap.singularValues_of_finrank_le A.toEuclideanLin hle]
    simp [hf0]

private lemma vonNeumannEntropy_mul_conjTranspose_self_eq_sum_singularValues {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ) :
    (A * Aᴴ).vonNeumannEntropy =
      ∑ i : Fin (min (m + 1) (n + 1)),
        Real.negMulLog ((Matrix.toEuclideanLin A).singularValues i.val ^ 2) := by
  rw [(Matrix.isHermitian_mul_conjTranspose_self A).vonNeumannEntropy_eq_sum_negMulLog]
  exact sum_comp_eigenvalues₀_mul_conjTranspose_self A Real.negMulLog Real.negMulLog_zero

private lemma sum_sq_singularValues_eq_frobenius_sq {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ) :
    ∑ i : Fin (min (m + 1) (n + 1)), (Matrix.toEuclideanLin A).singularValues i.val ^ 2 =
      ‖A‖ ^ 2 := by
  have hsum := sum_comp_eigenvalues₀_mul_conjTranspose_self A id rfl
  dsimp only [id] at hsum
  rw [← hsum]
  have htr : ∑ j : Fin (m + 1), (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues j =
      RCLike.re (A * Aᴴ).trace := by
    rw [(Matrix.isHermitian_mul_conjTranspose_self A).trace_eq_sum_eigenvalues, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [htr, Matrix.frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  simp_rw [Real.rpow_two]
  rw [Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

private noncomputable def negMulLogSqDeriv (x : ℝ) : ℝ :=
  if x = 0 then 0 else (-Real.log (x ^ 2) - 1) * (2 * x)

private lemma hasDerivAt_negMulLog_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.negMulLog (y ^ 2)) (negMulLogSqDeriv x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [negMulLogSqDeriv, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto]
    have hrew : (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ * ‖Real.negMulLog (x' ^ 2) - Real.negMulLog (0 ^ 2) -
        (x' - 0) • (0 : ℝ)‖) = fun x' : ℝ ↦ 2 * |(|x'| * Real.log |x'|)| := by
      ext y
      simp only [sub_zero, zero_pow two_ne_zero, Real.negMulLog_zero, smul_zero, Real.norm_eq_abs]
      by_cases hy : y = 0
      · simp [hy]
      · have hyabs : 0 < |y| := abs_pos.mpr hy
        have hlog : Real.log (y ^ 2) = 2 * Real.log |y| := by
          rw [← sq_abs, Real.log_pow]; norm_num
        have hval : Real.negMulLog (y ^ 2) = -2 * |y| * (|y| * Real.log |y|) := by
          rw [Real.negMulLog, hlog, ← sq_abs]; ring
        rw [hval, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
        field_simp [hyabs.ne']
    rw [hrew]
    have hc : Continuous fun x' : ℝ ↦ 2 * |(|x'| * Real.log |x'|)| :=
      continuous_const.mul (continuous_abs.comp (Real.continuous_mul_log.comp continuous_abs))
    simpa using hc.tendsto 0
  · simp only [negMulLogSqDeriv, hx, ↓reduceIte]
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact HasDerivAt.comp (h := fun y : ℝ ↦ y ^ 2) x
      (Real.hasDerivAt_negMulLog (pow_ne_zero 2 hx)) hsq

private lemma mul_log_sq_monoOn_Ioc_exp_neg_two :
    MonotoneOn (fun x : ℝ ↦ x * Real.log x ^ 2) (Set.Ioc 0 (Real.exp (-2))) := by
  have hconv : Convex ℝ (Set.Ioc (0 : ℝ) (Real.exp (-2))) := convex_Ioc 0 (Real.exp (-2))
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.log x ^ 2) (Set.Ioc 0 (Real.exp (-2))) := by
    refine continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)
    intro x hx
    exact hx.1.ne'
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x * Real.log x ^ 2)
      (interior (Set.Ioc 0 (Real.exp (-2)))) := by
    rw [interior_Ioc]
    refine differentiableOn_id.mul ((Real.differentiableOn_log.mono ?_).pow 2)
    intro x hx
    exact hx.1.ne'
  refine monotoneOn_of_deriv_nonneg hconv hcont hdiff fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hd : HasDerivAt (fun y : ℝ ↦ y * Real.log y ^ 2) (Real.log x * (Real.log x + 2)) x := by
    have hlog := Real.hasDerivAt_log hx.1.ne'
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * Real.log x) (Real.log x) := by
      simpa using hasDerivAt_pow 2 (Real.log x)
    have hpow : HasDerivAt (fun y : ℝ ↦ Real.log y ^ 2) (2 * Real.log x * x⁻¹) x :=
      hsq.comp x hlog
    have hmul := (hasDerivAt_id' x).mul hpow
    convert hmul using 1
    field_simp [hx.1.ne']
  rw [hd.deriv]
  have hlog_lt : Real.log x < -2 := by
    calc Real.log x < Real.log (Real.exp (-2)) := Real.log_lt_log hx.1 hx.2
      _ = -2 := Real.log_exp (-2)
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private lemma sum_negMulLogSqDeriv_sq_le {d : ℕ} (hd : 2 ≤ d) {u : Fin d → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (husum : ∑ i, u i ^ 2 ≤ 1) :
    ∑ i, negMulLogSqDeriv (u i) ^ 2 ≤ (19 * Real.log d) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogd : (1 / 2 : ℝ) < Real.log d :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
  have hlogd_nonneg : 0 ≤ Real.log d := by linarith
  set c₀ := min (1 / (d : ℝ)) (Real.exp (-2))
  have hc₀_pos : 0 < c₀ := lt_min (one_div_pos.mpr hd_pos) (Real.exp_pos (-2))
  have hneglog_c₀ : -Real.log c₀ ≤ 4 * Real.log d := by
    dsimp only [c₀]
    rcases le_total (1 / (d : ℝ)) (Real.exp (-2)) with hle | hle
    · rw [min_eq_left hle, one_div, Real.log_inv, neg_neg]
      linarith
    · rw [min_eq_right hle, Real.log_exp, neg_neg]
      linarith
  have hterm (i : Fin d) :
      negMulLogSqDeriv (u i) ^ 2 ≤
        128 * u i ^ 2 * Real.log d ^ 2 + (128 / (d : ℝ)) * Real.log d ^ 2 + 8 * u i ^ 2 := by
    rcases (hu0 i).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [negMulLogSqDeriv, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, mul_zero, add_zero, zero_add]
      positivity
    · set p := u i ^ 2
      have hp_pos : 0 < p := sq_pos_of_pos hpos
      have hp_le1 : p ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)).trans husum
      have hderiv_sq : negMulLogSqDeriv (u i) ^ 2 ≤ 8 * (p * Real.log p ^ 2) + 8 * p := by
        simp only [negMulLogSqDeriv, hpos.ne', ↓reduceIte]
        have hsq : ((-Real.log p - 1) * (2 * u i)) ^ 2 = 4 * p * (Real.log p + 1) ^ 2 := by
          dsimp [p]; ring
        rw [hsq]
        nlinarith [sq_nonneg (Real.log p - 1), hp_pos]
      have hplog : p * Real.log p ^ 2 ≤
          16 * p * Real.log d ^ 2 + (16 / (d : ℝ)) * Real.log d ^ 2 := by
        rcases le_or_gt c₀ p with hge | hlt
        · have hlog_le : -Real.log p ≤ 4 * Real.log d := by
            have := Real.log_le_log hc₀_pos hge
            linarith
          have hlog_nonneg : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_le1)
          have hsq : Real.log p ^ 2 ≤ (4 * Real.log d) ^ 2 := by
            simpa only [neg_sq] using pow_le_pow_left₀ hlog_nonneg hlog_le 2
          have : p * Real.log p ^ 2 ≤ 16 * p * Real.log d ^ 2 := by
            nlinarith [hp_pos]
          linarith [show (0 : ℝ) ≤ (16 / (d : ℝ)) * Real.log d ^ 2 by positivity]
        · have hmono := mul_log_sq_monoOn_Ioc_exp_neg_two
            ⟨hp_pos, hlt.le.trans (min_le_right _ _)⟩
            ⟨hc₀_pos, min_le_right _ _⟩ hlt.le
          have hc₀_le : c₀ ≤ 1 / (d : ℝ) := min_le_left _ _
          have hc₀_log : Real.log c₀ ^ 2 ≤ (4 * Real.log d) ^ 2 := by
            have h0 : 0 ≤ -Real.log c₀ :=
              neg_nonneg.mpr (Real.log_nonpos hc₀_pos.le (hc₀_le.trans (by
                rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d))))
            simpa only [neg_sq] using pow_le_pow_left₀ h0 hneglog_c₀ 2
          have hbound : c₀ * Real.log c₀ ^ 2 ≤ (16 / (d : ℝ)) * Real.log d ^ 2 := by
            calc c₀ * Real.log c₀ ^ 2 ≤ (1 / (d : ℝ)) * (4 * Real.log d) ^ 2 :=
                  mul_le_mul hc₀_le hc₀_log (sq_nonneg _) (one_div_nonneg.mpr hd_pos.le)
              _ = (16 / (d : ℝ)) * Real.log d ^ 2 := by ring
          linarith [show 0 ≤ 16 * p * Real.log d ^ 2 by positivity]
      have h8 : 8 * (p * Real.log p ^ 2) ≤
          128 * p * Real.log d ^ 2 + (128 / (d : ℝ)) * Real.log d ^ 2 := by
        calc 8 * (p * Real.log p ^ 2)
            ≤ 8 * (16 * p * Real.log d ^ 2 + (16 / (d : ℝ)) * Real.log d ^ 2) :=
              mul_le_mul_of_nonneg_left hplog (by norm_num)
          _ = 128 * p * Real.log d ^ 2 + (128 / (d : ℝ)) * Real.log d ^ 2 := by ring
      linarith
  calc ∑ i : Fin d, negMulLogSqDeriv (u i) ^ 2
      ≤ ∑ i : Fin d, (128 * u i ^ 2 * Real.log d ^ 2 +
          (128 / (d : ℝ)) * Real.log d ^ 2 + 8 * u i ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 128 * (∑ i : Fin d, u i ^ 2) * Real.log d ^ 2 +
          (d : ℝ) * ((128 / (d : ℝ)) * Real.log d ^ 2) + 8 * (∑ i : Fin d, u i ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 128 * 1 * Real.log d ^ 2 + 128 * Real.log d ^ 2 + 8 * 1 := by
        have hd_cancel : (d : ℝ) * ((128 / (d : ℝ)) * Real.log d ^ 2) = 128 * Real.log d ^ 2 := by
          field_simp [hd_pos.ne']
        rw [hd_cancel]
        nlinarith [sq_nonneg (Real.log d)]
    _ ≤ (19 * Real.log d) ^ 2 := by
        nlinarith [sq_nonneg (Real.log d - 1 / 2)]

private lemma entropy_singular_diff_le {d : ℕ} (hd : 2 ≤ d) {σ τ : Fin d → ℝ}
    (hσ0 : ∀ i, 0 ≤ σ i) (hτ0 : ∀ i, 0 ≤ τ i)
    (hσ1 : ∑ i, σ i ^ 2 = 1) (hτ1 : ∑ i, τ i ^ 2 = 1) :
    |∑ i, Real.negMulLog (σ i ^ 2) - ∑ i, Real.negMulLog (τ i ^ 2)| ≤
      19 * Real.log d * Real.sqrt (∑ i, (σ i - τ i) ^ 2) := by
  let u : Fin d → ℝ → ℝ := fun i t ↦ (1 - t) * σ i + t * τ i
  let H : ℝ → ℝ := fun t ↦ ∑ i, Real.negMulLog (u i t ^ 2)
  have hu_deriv (i : Fin d) (t : ℝ) : HasDerivAt (u i) (τ i - σ i) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * σ i) (-σ i) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (σ i)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * τ i) (τ i) t := by
      simpa using (hasDerivAt_id t).mul_const (τ i)
    convert h1.add h2 using 1
    ring
  have hH_deriv (t : ℝ) :
      HasDerivAt H (∑ i, negMulLogSqDeriv (u i t) * (τ i - σ i)) t := by
    have hterm (i : Fin d) :
        HasDerivAt (fun s : ℝ ↦ Real.negMulLog (u i s ^ 2))
          (negMulLogSqDeriv (u i t) * (τ i - σ i)) t :=
      (hasDerivAt_negMulLog_sq (u i t)).comp t (hu_deriv i t)
    exact HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hH_cont : ContinuousOn H (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hH_deriv t).continuousAt).continuousOn
  have hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 1) :=
    fun t _ ↦ (hH_deriv t).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope H zero_lt_one hH_cont hH_diff
  have hH0 : H 0 = ∑ i, Real.negMulLog (σ i ^ 2) := by simp [H, u]
  have hH1 : H 1 = ∑ i, Real.negMulLog (τ i ^ 2) := by simp [H, u]
  rw [(hH_deriv c).deriv, hH1, hH0, sub_zero, div_one] at hslope
  have huc0 (i : Fin d) : 0 ≤ u i c :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hc.2.le) (hσ0 i)) (mul_nonneg hc.1.le (hτ0 i))
  have huc_sum : ∑ i, u i c ^ 2 ≤ 1 := by
    calc ∑ i, u i c ^ 2 ≤ ∑ i, ((1 - c) * σ i ^ 2 + c * τ i ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hconv : (1 - c) * σ i ^ 2 + c * τ i ^ 2 - u i c ^ 2 =
              c * (1 - c) * (σ i - τ i) ^ 2 := by dsimp [u]; ring
          have hnn : 0 ≤ c * (1 - c) * (σ i - τ i) ^ 2 :=
            mul_nonneg (mul_nonneg hc.1.le (sub_nonneg.mpr hc.2.le)) (sq_nonneg _)
          linarith
      _ = (1 - c) * (∑ i, σ i ^ 2) + c * (∑ i, τ i ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 := by rw [hσ1, hτ1]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun i ↦ |negMulLogSqDeriv (u i c)|) (fun i ↦ |τ i - σ i|)
  have habs_le : |∑ i, Real.negMulLog (σ i ^ 2) - ∑ i, Real.negMulLog (τ i ^ 2)| ≤
      ∑ i, |negMulLogSqDeriv (u i c)| * |τ i - σ i| := by
    rw [abs_sub_comm, ← hslope]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
  have hlogd_nonneg : 0 ≤ Real.log d :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsq_bound : (∑ i, |negMulLogSqDeriv (u i c)| * |τ i - σ i|) ^ 2 ≤
      (19 * Real.log d * Real.sqrt (∑ i, (σ i - τ i) ^ 2)) ^ 2 := by
    have h1 : ∑ i, |negMulLogSqDeriv (u i c)| ^ 2 ≤ (19 * Real.log d) ^ 2 := by
      simpa only [sq_abs] using sum_negMulLogSqDeriv_sq_le hd huc0 huc_sum
    have h2 : ∑ i, |τ i - σ i| ^ 2 = ∑ i, (σ i - τ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq_abs]; ring
    rw [h2] at hcs
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact hcs.trans (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  have hrhs_nonneg : 0 ≤ 19 * Real.log d * Real.sqrt (∑ i, (σ i - τ i) ^ 2) := by positivity
  exact habs_le.trans ((sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ by positivity) hrhs_nonneg).mp
    hsq_bound)

private lemma frobenius_norm_sq_of_equiv {m n : ℕ}
    (u : EuclideanSpace ℂ (Fin ((m + 1) * (n + 1) - 1 + 1))) :
    ‖Matrix.of (fun i j ↦ u.ofLp (bipartiteIndexEquiv m n (i, j)))‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  simp_rw [Real.rpow_two]
  rw [EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp (bipartiteIndexEquiv m n) (fun k ↦ ‖u.ofLp k‖ ^ 2), Fintype.sum_prod_type]
  rfl

/-- Lipschitz continuity of entanglement entropy with respect to the Fubini–Study metric:
`|E(p) - E(q)| ≤ 19 d_FS(p, q) log min(m + 1, n + 1)`. -/
theorem entanglementEntropy_abs_sub_le (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    |entanglementEntropy m n p - entanglementEntropy m n q| ≤
      19 * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q *
        Real.log (min (m + 1) (n + 1)) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [entanglementEntropy_eq_zero_of_zero_left]
  by_cases hn0 : n = 0
  · subst hn0
    simp [entanglementEntropy_eq_zero_of_zero_right]
  have hd : 2 ≤ min (m + 1) (n + 1) := by omega
  let N := (m + 1) * (n + 1) - 1
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  obtain ⟨c, hc⟩ :=
    TauCeti.ComplexProjectiveSpace.exists_dist_smul_eq_sqrt_two_mul_one_sub_innerNorm v w
  let w' : sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1 := c • w
  have hw'_mk : TauCeti.ComplexProjectiveSpace.mk N w' = TauCeti.ComplexProjectiveSpace.mk N w :=
    TauCeti.ComplexProjectiveSpace.mk_smul N c w
  let e := bipartiteIndexEquiv m n
  let A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j ↦ v.1.ofLp (e (i, j))
  let B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j ↦ w'.1.ofLp (e (i, j))
  have hredA : reducedDensityLeft m n (TauCeti.ComplexProjectiveSpace.mk N v) = A * Aᴴ := by
    rw [reducedDensityLeft_def, bipartiteDensity_def, pureDensityMatrix_mk]
    ext i₁ i₂
    simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, pureStateMat_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    rfl
  have hredB : reducedDensityLeft m n (TauCeti.ComplexProjectiveSpace.mk N w) = B * Bᴴ := by
    rw [← hw'_mk, reducedDensityLeft_def, bipartiteDensity_def, pureDensityMatrix_mk]
    ext i₁ i₂
    simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, pureStateMat_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    rfl
  let d := min (m + 1) (n + 1)
  let σ : Fin d → ℝ := fun i ↦ (Matrix.toEuclideanLin A).singularValues i.val
  let τ : Fin d → ℝ := fun i ↦ (Matrix.toEuclideanLin B).singularValues i.val
  have hEA : entanglementEntropy m n (TauCeti.ComplexProjectiveSpace.mk N v) =
      ∑ i : Fin d, Real.negMulLog (σ i ^ 2) := by
    rw [entanglementEntropy_def, hredA,
      vonNeumannEntropy_mul_conjTranspose_self_eq_sum_singularValues]
  have hEB : entanglementEntropy m n (TauCeti.ComplexProjectiveSpace.mk N w) =
      ∑ i : Fin d, Real.negMulLog (τ i ^ 2) := by
    rw [entanglementEntropy_def, hredB,
      vonNeumannEntropy_mul_conjTranspose_self_eq_sum_singularValues]
  have hfroA : ‖A‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_of_equiv v.1, norm_eq_of_mem_sphere v]; norm_num
  have hfroB : ‖B‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_of_equiv w'.1, norm_eq_of_mem_sphere w']; norm_num
  have hσ1 : ∑ i : Fin d, σ i ^ 2 = 1 :=
    (sum_sq_singularValues_eq_frobenius_sq A).trans hfroA
  have hτ1 : ∑ i : Fin d, τ i ^ 2 = 1 :=
    (sum_sq_singularValues_eq_frobenius_sq B).trans hfroB
  have hhw : ∑ i : Fin d, (σ i - τ i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
    have h : ∑ j : Fin (min (Fintype.card (Fin (n + 1))) (Fintype.card (Fin (m + 1)))),
        ((Matrix.toEuclideanLin A).singularValues j.val -
          (Matrix.toEuclideanLin B).singularValues j.val) ^ 2 ≤ ‖A - B‖ ^ 2 :=
      Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B
    let eMin : Fin d ≃ Fin (min (Fintype.card (Fin (n + 1))) (Fintype.card (Fin (m + 1)))) :=
      finCongr (by simp [d, Nat.min_comm])
    rw [← Equiv.sum_comp eMin
      (fun j ↦ ((Matrix.toEuclideanLin A).singularValues j.val -
        (Matrix.toEuclideanLin B).singularValues j.val) ^ 2)] at h
    exact h
  have hfroAB : ‖A - B‖ ^ 2 = dist v w' ^ 2 := by
    have hsub : A - B = Matrix.of (fun i j ↦ (v.1 - w'.1).ofLp (bipartiteIndexEquiv m n (i, j))) :=
      rfl
    rw [hsub, frobenius_norm_sq_of_equiv (v.1 - w'.1), Subtype.dist_eq, dist_eq_norm]
  have hdist_le : dist v w' ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist
        (TauCeti.ComplexProjectiveSpace.mk N v) (TauCeti.ComplexProjectiveSpace.mk N w) := by
    dsimp [w']
    rw [hc, ← buresDistPure_def]
    exact buresDistPure_le_fubiniStudyDist _ _
  have hsqrt_le : Real.sqrt (∑ i : Fin d, (σ i - τ i) ^ 2) ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist
        (TauCeti.ComplexProjectiveSpace.mk N v) (TauCeti.ComplexProjectiveSpace.mk N w) := by
    calc Real.sqrt (∑ i : Fin d, (σ i - τ i) ^ 2) ≤ Real.sqrt (dist v w' ^ 2) :=
          Real.sqrt_le_sqrt (hhw.trans_eq hfroAB)
      _ = dist v w' := Real.sqrt_sq dist_nonneg
      _ ≤ _ := hdist_le
  have hlog_nonneg : 0 ≤ Real.log d :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  rw [hEA, hEB]
  calc |∑ i : Fin d, Real.negMulLog (σ i ^ 2) - ∑ i : Fin d, Real.negMulLog (τ i ^ 2)|
      ≤ 19 * Real.log d * Real.sqrt (∑ i : Fin d, (σ i - τ i) ^ 2) :=
        entropy_singular_diff_le hd (fun _ ↦ LinearMap.singularValues_nonneg _ _)
          (fun _ ↦ LinearMap.singularValues_nonneg _ _) hσ1 hτ1
    _ ≤ 19 * Real.log d *
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist
            (TauCeti.ComplexProjectiveSpace.mk N v) (TauCeti.ComplexProjectiveSpace.mk N w) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 19 * TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (TauCeti.ComplexProjectiveSpace.mk N v) (TauCeti.ComplexProjectiveSpace.mk N w) *
          Real.log (min (m + 1) (n + 1)) := by
        dsimp [d]; push_cast; ring

/-- Continuity of entanglement distance with respect to the Fubini–Study metric:
`|d_E(p, r) - d_E(q, r)| ≤ d_FS(p, q) + 19 d_FS(p, q) log min(m + 1, n + 1)`. -/
theorem entanglementDist_continuity (m n : ℕ)
    (p q r : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    |entanglementDist m n p r - entanglementDist m n q r| ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q +
        19 * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q *
          Real.log (min (m + 1) (n + 1)) := by
  rw [entanglementDist_def, entanglementDist_def]
  have hpyth := abs_sqrt_add_sq_sub_sqrt_add_sq_le
    (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p r)
    (abs_nonneg (entanglementEntropy m n p - entanglementEntropy m n r))
    (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg q r)
    (abs_nonneg (entanglementEntropy m n q - entanglementEntropy m n r))
  have hfs : |TauCeti.ComplexProjectiveSpace.fubiniStudyDist p r -
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r| ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle p q r]
    · linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle q p r,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm q p]
  have hent : |(|entanglementEntropy m n p - entanglementEntropy m n r| -
      |entanglementEntropy m n q - entanglementEntropy m n r|)| ≤
      |entanglementEntropy m n p - entanglementEntropy m n q| := by
    simpa only [sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub (entanglementEntropy m n p - entanglementEntropy m n r)
        (entanglementEntropy m n q - entanglementEntropy m n r)
  linarith [entanglementEntropy_abs_sub_le m n p q]

end EntanglementContinuity

/-! ### 6. Fidelity-Distance Inequalities -/

section FidelityDistanceInequalities

/-- Fubini–Study triangle inequalities:
`|d_FS(p, q) - d_FS(r, p)| ≤ d_FS(r, q) ≤ d_FS(r, p) + d_FS(p, q)`. -/
theorem fubiniStudyDist_triangle_bounds {n : ℕ}
    (p q r : TauCeti.ComplexProjectiveSpace n) :
    |TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q -
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist r p| ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist r q ∧
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist r q ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist r p +
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  refine ⟨?_, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle r p q⟩
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle p r q,
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm p r]
  · linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle r q p,
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm q p]

/-- Multiplicative fidelity inequality for pure projective states:
`√F(p, r) ≥ √(F(p, q) F(q, r)) - √((1 - F(p, q))(1 - F(q, r)))`. -/
theorem multiplicative_fidelity_inequality {n : ℕ}
    (p q r : TauCeti.ComplexProjectiveSpace n) :
    Real.sqrt (projectiveTransitionProb p r) ≥
      Real.sqrt (projectiveTransitionProb p q * projectiveTransitionProb q r) -
        Real.sqrt ((1 - projectiveTransitionProb p q) * (1 - projectiveTransitionProb q r)) := by
  have hpq0 := TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q
  have hqr0 := TauCeti.ComplexProjectiveSpace.innerNorm_nonneg q r
  have hpq1 := TauCeti.ComplexProjectiveSpace.innerNorm_le_one p q
  have hqr1 := TauCeti.ComplexProjectiveSpace.innerNorm_le_one q r
  rw [projectiveTransitionProb_def, projectiveTransitionProb_def, projectiveTransitionProb_def,
    Real.sqrt_sq (TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p r),
    ← mul_pow, Real.sqrt_sq (mul_nonneg hpq0 hqr0), Real.sqrt_mul (by nlinarith),
    ← TauCeti.ComplexProjectiveSpace.chordalDist_def,
    ← TauCeti.ComplexProjectiveSpace.chordalDist_def]
  exact TauCeti.ComplexProjectiveSpace.innerNorm_mul_sub_chordalDist_mul_le_innerNorm p q r

end FidelityDistanceInequalities

/-! ### 7. Measurement-Induced `ℓ²` Distance vs. Bures Distance -/

section MeasurementVsBures

/-- Measurement-induced `ℓ²` distance `√(∑ m, (p_ψ(m) - p_φ(m))²)` between projective rays for a
POVM `E`. -/
def povmL2Dist {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  Real.sqrt (∑ m : α, (bornProbPure E p m - bornProbPure E q m) ^ 2)

theorem povmL2Dist_def {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    povmL2Dist E p q = Real.sqrt (∑ m : α, (bornProbPure E p m - bornProbPure E q m) ^ 2) := by
  unfold povmL2Dist; rfl

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ m ∈ s, 0 ≤ f m) : ∑ m ∈ s, f m ^ 2 ≤ (∑ m ∈ s, f m) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ m ∈ s, f m := Finset.sum_nonneg fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have hih := ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    nlinarith [mul_nonneg ha0 hs0]

/-- Sharp `ℓ²` POVM distinguishability upper bound: for any POVM `E`,
`povmL2Dist E p q ≤ √2 √(1 - F(p, q))`. -/
theorem povmL2Dist_le_sqrt_two_mul_sqrt_one_sub_transitionProb {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    povmL2Dist E p q ≤ Real.sqrt 2 * Real.sqrt (1 - projectiveTransitionProb p q) := by
  let x : α → ℝ := fun m ↦ bornProbPure E p m - bornProbPure E q m
  let posPart : α → ℝ := fun m ↦ max (x m) 0
  let negPart : α → ℝ := fun m ↦ max (-x m) 0
  have hsum0 : ∑ m : α, x m = 0 := by
    simp only [x, Finset.sum_sub_distrib, sum_bornProbPure_eq_one, sub_self]
  have hpos_sub_neg (m : α) : posPart m - negPart m = x m := by
    dsimp [posPart, negPart]
    rcases le_total 0 (x m) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]
  have hpos_add_neg (m : α) : posPart m + negPart m = |x m| := by
    dsimp [posPart, negPart]
    rcases le_total 0 (x m) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith), add_zero, abs_of_nonneg hx]
    · rw [max_eq_right hx, max_eq_left (by linarith), zero_add, abs_of_nonpos hx]
  have hsq_eq (m : α) : x m ^ 2 = posPart m ^ 2 + negPart m ^ 2 := by
    dsimp [posPart, negPart]
    rcases le_total 0 (x m) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have heq_sums : ∑ m : α, posPart m = ∑ m : α, negPart m := by
    have : ∑ m : α, posPart m - ∑ m : α, negPart m = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [hpos_sub_neg] using hsum0
    linarith
  set M := Real.sqrt (1 - projectiveTransitionProb p q)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have htv : ∑ m : α, |x m| ≤ 2 * M :=
    (measurementTVDist_def E p q).symm.trans_le
      (measurementTVDist_le_two_mul_sqrt_one_sub_transitionProb E p q)
  have hsum_pos_le : ∑ m : α, posPart m ≤ M := by
    have : ∑ m : α, posPart m + ∑ m : α, negPart m ≤ 2 * M := by
      rw [← Finset.sum_add_distrib]
      simpa only [hpos_add_neg] using htv
    linarith
  have hsum_neg_le : ∑ m : α, negPart m ≤ M := heq_sums ▸ hsum_pos_le
  have hsq_sum : ∑ m : α, x m ^ 2 ≤ 2 * M ^ 2 := by
    calc ∑ m : α, x m ^ 2
        = ∑ m : α, posPart m ^ 2 + ∑ m : α, negPart m ^ 2 := by
          simp_rw [hsq_eq, Finset.sum_add_distrib]
      _ ≤ (∑ m : α, posPart m) ^ 2 + (∑ m : α, negPart m) ^ 2 :=
          add_le_add (sum_sq_le_sq_sum_of_nonneg _ fun _ _ ↦ le_max_right _ _)
            (sum_sq_le_sq_sum_of_nonneg _ fun _ _ ↦ le_max_right _ _)
      _ ≤ M ^ 2 + M ^ 2 :=
          add_le_add (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
            hsum_pos_le 2)
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
              hsum_neg_le 2)
      _ = 2 * M ^ 2 := by ring
  rw [povmL2Dist_def]
  calc Real.sqrt (∑ m : α, x m ^ 2)
      ≤ Real.sqrt (2 * M ^ 2) := Real.sqrt_le_sqrt hsq_sum
    _ = Real.sqrt 2 * M := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM0]

/-- Weakened `ℓ²` POVM distinguishability upper bound with factor `2`:
`povmL2Dist E p q ≤ 2 √(1 - F(p, q))`. -/
theorem povmL2Dist_le_two_mul_sqrt_one_sub_transitionProb {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    povmL2Dist E p q ≤ 2 * Real.sqrt (1 - projectiveTransitionProb p q) := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc povmL2Dist E p q
      ≤ Real.sqrt 2 * Real.sqrt (1 - projectiveTransitionProb p q) :=
        povmL2Dist_le_sqrt_two_mul_sqrt_one_sub_transitionProb E p q
    _ ≤ 2 * Real.sqrt (1 - projectiveTransitionProb p q) :=
        mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)

/-- Exact `ℓ²` measurement distance achieved by the two-outcome Helstrom POVM `helstromPOVM p q`:
`povmL2Dist (helstromPOVM p q) p q = √2 sin(d_FS(p, q))`. -/
theorem povmL2Dist_helstromPOVM {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    povmL2Dist (helstromPOVM p q) p q =
      Real.sqrt 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  have hsin0 : 0 ≤ Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q)
      ((TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q).trans
        (half_le_self Real.pi_pos.le))
  rw [povmL2Dist_def, Fintype.sum_bool, bornProbPure_helstromPOVM_true_sub,
    bornProbPure_helstromPOVM_false_sub, neg_sq, ← two_mul, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hsin0]

/-- Strict `ℓ²` vs. `ℓ¹` separation for two-outcome POVMs on distinct rays: for any two-outcome
POVM `E` and `p ≠ q`, `povmL2Dist E p q < 2 sin(d_FS(p, q))`. -/
theorem povmL2Dist_lt_two_mul_sin_of_ne {n : ℕ}
    (E : POVM (Fin (n + 1)) Bool) {p q : TauCeti.ComplexProjectiveSpace n} (hpq : p ≠ q) :
    povmL2Dist E p q < 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  have hfs_pos : 0 < TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q :=
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_pos_iff.mpr hpq
  have hfs_lt_pi : TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q < Real.pi :=
    (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q).trans_lt
      (half_lt_self Real.pi_pos)
  have hsin_pos : 0 < Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) :=
    Real.sin_pos_of_pos_of_lt_pi hfs_pos hfs_lt_pi
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  calc povmL2Dist E p q
      ≤ Real.sqrt 2 * Real.sqrt (1 - projectiveTransitionProb p q) :=
        povmL2Dist_le_sqrt_two_mul_sqrt_one_sub_transitionProb E p q
    _ = Real.sqrt 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
        rw [projectiveTransitionProb_def, ← TauCeti.ComplexProjectiveSpace.chordalDist_def,
          TauCeti.ComplexProjectiveSpace.sin_fubiniStudyDist]
    _ < 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) :=
        mul_lt_mul_of_pos_right hsqrt2 hsin_pos

/-- Upper bound on pure-state Bures distance in terms of the Helstrom `ℓ²` measurement distance:
`d_B(p, q) ≤ √2 √(povmL2Dist (helstromPOVM p q) p q)`. -/
theorem buresDistPure_le_sqrt_two_mul_sqrt_povmL2Dist_helstrom {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p q ≤ Real.sqrt 2 * Real.sqrt (povmL2Dist (helstromPOVM p q) p q) := by
  have hr0 := TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q
  have hr1 := TauCeti.ComplexProjectiveSpace.innerNorm_le_one p q
  have h1r : 1 - TauCeti.ComplexProjectiveSpace.innerNorm p q ≤
      Real.sqrt (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsin : Real.sqrt (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q ^ 2) =
      Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
    rw [← TauCeti.ComplexProjectiveSpace.chordalDist_def,
      TauCeti.ComplexProjectiveSpace.sin_fubiniStudyDist]
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsin0 : 0 ≤ Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
    rw [← hsin]; exact Real.sqrt_nonneg _
  have hle : 2 * (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q) ≤
      2 * povmL2Dist (helstromPOVM p q) p q := by
    rw [povmL2Dist_helstromPOVM]
    nlinarith
  rw [buresDistPure_def, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hle

/-- Upper bound on pure-state Bures distance in terms of the Helstrom `ℓ¹` measurement distance:
`d_B(p, q) ≤ √2 √(measurementTVDist (helstromPOVM p q) p q)`. -/
theorem buresDistPure_le_sqrt_two_mul_sqrt_measurementTVDist_helstrom {n : ℕ}
    (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p q ≤ Real.sqrt 2 * Real.sqrt (measurementTVDist (helstromPOVM p q) p q) := by
  have hle : povmL2Dist (helstromPOVM p q) p q ≤ measurementTVDist (helstromPOVM p q) p q := by
    rw [povmL2Dist_helstromPOVM, measurementTVDist_helstromPOVM]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsin0 : 0 ≤ Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
      rw [TauCeti.ComplexProjectiveSpace.sin_fubiniStudyDist]
      exact TauCeti.ComplexProjectiveSpace.chordalDist_nonneg p q
    exact mul_le_mul_of_nonneg_right hsqrt2 hsin0
  calc buresDistPure p q
      ≤ Real.sqrt 2 * Real.sqrt (povmL2Dist (helstromPOVM p q) p q) :=
        buresDistPure_le_sqrt_two_mul_sqrt_povmL2Dist_helstrom p q
    _ ≤ Real.sqrt 2 * Real.sqrt (measurementTVDist (helstromPOVM p q) p q) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg 2)

end MeasurementVsBures

/-! ### 8. Entanglement–Geometry Complementarity and Sharp Repaired Bounds -/

section EntanglementComplementarity

/-- Coinciding-state counterexample to a uniform positive lower bound in entanglement–geometry
complementarity: at `p = bellPlusRay`, `q = bellPlusRay`, the complementarity sum vanishes. -/
theorem entanglement_complementarity_self_eq_zero :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist bellPlusRay bellPlusRay ^ 2 +
      (|entanglementEntropy 1 1 bellPlusRay - entanglementEntropy 1 1 bellPlusRay| /
        Real.log 2) ^ 2 = 0 := by
  simp

/-- Refutation of a uniform positive lower bound `C > 0` depending only on the reference ray in
entanglement–geometry complementarity. -/
theorem not_exists_uniform_entanglement_complementarity_bound :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ p : TauCeti.ComplexProjectiveSpace 3,
      C ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist p bellPlusRay ^ 2 +
        (|entanglementEntropy 1 1 p - entanglementEntropy 1 1 bellPlusRay| /
          Real.log 2) ^ 2 := by
  rintro ⟨C, hC0, hC⟩
  have h0 := hC bellPlusRay
  rw [entanglement_complementarity_self_eq_zero] at h0
  linarith

/-- Limiting counterexample to a uniform positive lower bound over distinct rays `p ≠ bellPlusRay`:
for every `ε > 0`, there exists `p ≠ bellPlusRay` with complementarity sum strictly less than `ε`.
-/
theorem exists_ne_bellPlusRay_entanglement_complementarity_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ p : TauCeti.ComplexProjectiveSpace 3, p ≠ bellPlusRay ∧
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p bellPlusRay ^ 2 +
        (|entanglementEntropy 1 1 p - entanglementEntropy 1 1 bellPlusRay| /
          Real.log 2) ^ 2 < ε := by
  obtain ⟨v₀, hv₀⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective 3 bellPlusRay
  obtain ⟨v₁, hv₁⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective 3 bellMinusRay
  have horth : ⟪(v₀ : EuclideanSpace ℂ (Fin 4)), v₁⟫_ℂ = 0 := by
    have h := isOrthogonal_bellPlusRay_bellMinusRay
    rw [← hv₀, ← hv₁, TauCeti.ComplexProjectiveSpace.isOrthogonal_mk_iff] at h
    exact h
  let t : ℝ := Real.sqrt (ε / 2000)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let w : EuclideanSpace ℂ (Fin 4) := (v₀ : EuclideanSpace ℂ (Fin 4)) + (t : ℂ) • v₁
  have hw_sq : ‖w‖ ^ 2 = 1 + t ^ 2 := by
    have horth' : ⟪(v₀ : EuclideanSpace ℂ (Fin 4)), (t : ℂ) • (v₁ : EuclideanSpace ℂ (Fin 4))⟫_ℂ =
        0 := by
      rw [inner_smul_right, horth, mul_zero]
    rw [norm_add_sq (𝕜 := ℂ), horth', map_zero, mul_zero, add_zero, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere v₀,
      norm_eq_of_mem_sphere v₁]
    ring
  have hw_norm : ‖w‖ = Real.sqrt (1 + t ^ 2) := by
    rw [← hw_sq, Real.sqrt_sq (norm_nonneg w)]
  have hw_pos : 0 < ‖w‖ := by
    rw [hw_norm]
    exact Real.sqrt_pos.mpr (by positivity)
  let u : sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 :=
    ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']⟩
  let p : TauCeti.ComplexProjectiveSpace 3 := TauCeti.ComplexProjectiveSpace.mk 3 u
  have hinner_u : ⟪(u : EuclideanSpace ℂ (Fin 4)), v₀⟫_ℂ = (‖w‖⁻¹ : ℂ) := by
    have hv₀_self : ⟪(v₀ : EuclideanSpace ℂ (Fin 4)), v₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere v₀]; norm_num
    have hv₁₀ : ⟪(v₁ : EuclideanSpace ℂ (Fin 4)), v₀⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [show (u : EuclideanSpace ℂ (Fin 4)) = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl,
      inner_smul_left, show w = v₀.1 + (t : ℂ) • v₁.1 from rfl,
      inner_add_left, inner_smul_left, hv₀_self, hv₁₀]
    simp
  have hinner_p : TauCeti.ComplexProjectiveSpace.innerNorm p bellPlusRay =
      1 / Real.sqrt (1 + t ^ 2) := by
    rw [← hv₀, TauCeti.ComplexProjectiveSpace.innerNorm_mk, hinner_u, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hw_pos.le, hw_norm, one_div]
  have hp_ne : p ≠ bellPlusRay := by
    rw [← TauCeti.ComplexProjectiveSpace.innerNorm_lt_one_iff, hinner_p,
      div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h1_sub_le : 1 - TauCeti.ComplexProjectiveSpace.innerNorm p bellPlusRay ≤ t ^ 2 := by
    rw [hinner_p]
    have hdiv : 1 / (1 + t ^ 2) ≤ 1 / Real.sqrt (1 + t ^ 2) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    have hfrac : t ^ 2 / (1 + t ^ 2) ≤ t ^ 2 := div_le_self (sq_nonneg t) (by nlinarith)
    have hident : 1 - 1 / (1 + t ^ 2) = t ^ 2 / (1 + t ^ 2) := by
      field_simp [show 1 + t ^ 2 ≠ 0 by positivity]; ring
    linarith
  have hfs_le : TauCeti.ComplexProjectiveSpace.fubiniStudyDist p bellPlusRay ≤ 2 * t := by
    have h2 : Real.sqrt (1 - TauCeti.ComplexProjectiveSpace.innerNorm p bellPlusRay) ≤ t :=
      (Real.sqrt_le_sqrt h1_sub_le).trans_eq (Real.sqrt_sq ht_pos.le)
    calc TauCeti.ComplexProjectiveSpace.fubiniStudyDist p bellPlusRay
        ≤ (Real.pi / 2) * Real.sqrt (1 - TauCeti.ComplexProjectiveSpace.innerNorm p bellPlusRay) :=
          fubiniStudyDist_le_pi_div_two_mul_sqrt_one_sub_innerNorm p bellPlusRay
      _ ≤ (Real.pi / 2) * t := mul_le_mul_of_nonneg_left h2 (half_pos Real.pi_pos).le
      _ ≤ 2 * t := mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) ht_pos.le
  have hent_le : |entanglementEntropy 1 1 p - entanglementEntropy 1 1 bellPlusRay| / Real.log 2 ≤
      19 * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p bellPlusRay := by
    have hcont := entanglementEntropy_abs_sub_le 1 1 p bellPlusRay
    rw [show Real.log (min ((1 : ℕ) + 1) ((1 : ℕ) + 1)) = Real.log 2 by norm_num] at hcont
    exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr hcont
  have ht2 : t ^ 2 = ε / 2000 := Real.sq_sqrt (by positivity)
  refine ⟨p, hp_ne, ?_⟩
  have hsq1 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist p bellPlusRay ^ 2 ≤ (2 * t) ^ 2 :=
    pow_le_pow_left₀ (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p bellPlusRay) hfs_le 2
  have hsq2 : (|entanglementEntropy 1 1 p - entanglementEntropy 1 1 bellPlusRay| /
      Real.log 2) ^ 2 ≤ (19 * (2 * t)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num)))
      (hent_le.trans (mul_le_mul_of_nonneg_left hfs_le (by norm_num))) 2
  nlinarith

/-- Repaired entanglement–geometry complementarity (strict positivity): the complementarity sum is
strictly positive if and only if `p ≠ q`. -/
theorem entanglement_complementarity_pos_iff (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    0 < TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ^ 2 +
      (|entanglementEntropy m n p - entanglementEntropy m n q| /
        Real.log (min (m + 1) (n + 1))) ^ 2 ↔ p ≠ q := by
  refine ⟨fun hpos heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq; simp at hpos
  · exact add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_pos_iff.mpr hne)) (sq_nonneg _)

/-- Repaired entanglement–geometry complementarity (separable vs. entangled states): for `1 ≤ m`
and `1 ≤ n`, any entangled reference ray `q` (`0 < E(q)`), and every separable ray `p`, the
complementarity sum is bounded below by `(E(q) / log min(m + 1, n + 1))² > 0`. -/
theorem entanglement_complementarity_ge_of_isSeparableRay {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)}
    (hp : IsSeparableRay m n p) (hq : 0 < entanglementEntropy m n q) :
    (entanglementEntropy m n q / Real.log (min (m + 1) (n + 1))) ^ 2 ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ^ 2 +
        (|entanglementEntropy m n p - entanglementEntropy m n q| /
          Real.log (min (m + 1) (n + 1))) ^ 2 ∧
    0 < (entanglementEntropy m n q / Real.log (min (m + 1) (n + 1))) ^ 2 := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog_pos : 0 < Real.log (min (m + 1) (n + 1)) :=
    Real.log_pos (lt_min (by linarith) (by linarith))
  have habs : |entanglementEntropy m n p - entanglementEntropy m n q| =
      entanglementEntropy m n q := by
    rw [hp.entanglementEntropy_eq_zero, zero_sub, abs_neg, abs_of_pos hq]
  refine ⟨?_, sq_pos_of_pos (div_pos hq hlog_pos)⟩
  rw [habs]
  exact le_add_of_nonneg_left (sq_nonneg _)

end EntanglementComplementarity

end Papers.arxiv_2603_00406
