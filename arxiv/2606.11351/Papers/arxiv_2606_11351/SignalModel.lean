module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhibrata Mukhopadhyay, Sajid Ahmed,
   Mohamed-Slim Alouini, "MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing
   and Communication", arXiv:2606.11351 (v1), https://arxiv.org/abs/2606.11351v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# MJSAC Signal Model, Waveform Synthesis, and Beampattern Invariance

This module formalizes the MIMO joint sensing and communication (JSAC) signal model, waveform
synthesis, maximum-likelihood (ML) symbol detection geometry, and subdiagonal trace
characterization of radar beampattern invariance from Sections II and III of Mukhopadhyay, Ahmed,
and Alouini, *MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing and
Communication* (`arXiv:2606.11351v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `steeringVector`, `channelVector`: uniform linear array transmit steering vector and
  flat-fading single-user channel vector, with squared Euclidean norm identities
  `norm_steeringVector_sq` and `norm_channelVector_sq`.
* `synthWaveform`: real baseband waveform synthesis `Φ * S` from an orthonormal spreading matrix
  `Φ` (`Φᵀ * Φ = 1`) and symmetric constellation symbol matrix `S`, together with covariance
  recovery (`transpose_synthWaveform_mul_self`, `transpose_synthWaveform_cfcSqrt_mul_self`) and
  transmit power preservation (`frobenius_norm_sq_synthWaveform`,
  `frobenius_norm_sq_synthWaveform_cfcSqrt`, `frobenius_norm_sq_synthWaveform_cfcSqrt_eq_one_iff`).
* `receivedSignal`, `mlMetric`, `IsMLDetected`: discrete-time received signal model, squared
  Frobenius/Euclidean ML detection metric, and distance-preserving reduction under `Φᵀ * Φ = 1`
  (`norm_mulVec_synthWaveform_sub`, `frobenius_synthWaveform_sub`, `mlMetric_pairwise_le_iff`,
  `isMLDetected_noiseless_of_injective`).
* `subdiagMatrix`, `beampattern`: lower-triangular `m`-th subdiagonal indicator matrices and
  real-covariance radar beampattern, with cosine expansion `beampattern_eq_trace_add_sum_cos`,
  evenness `beampattern_neg`, nonnegativity `beampattern_nonneg_of_posSemidef`, trace-matching
  invariance `beampattern_eq_of_trace_subdiagMatrix_eq`, omnidirectional unit gain
  `beampattern_omni_eq_one`, and received signal power invariance
  `norm_mulVec_synthWaveform_channel_eq`.

## Source correspondence

* Section II (Signal Model): `steeringVector`, `channelVector`, `synthWaveform`,
  `receivedSignal`, `mlMetric`, `IsMLDetected`, covariance and power recovery, and isometry of `Φ`.
* Section III (Covariance Matrix Design: MJSAC): `subdiagMatrix`, `trace_subdiagMatrix_mul`,
  `trace_subdiagMatrix_mul_of_isSymm`, `beampattern`, `beampattern_eq_trace_add_sum_cos`,
  `beampattern_eq_of_trace_subdiagMatrix_eq`, `beampattern_omni_eq_one`, and
  `norm_mulVec_synthWaveform_channel_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11351

open scoped InnerProductSpace Matrix MatrixOrder

section PrivateHelpers

private theorem map_ofReal_mul {m n o : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin o) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private theorem map_ofReal_sub {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j
  simp

private theorem map_ofReal_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite Complex.ofReal]

private theorem conjTranspose_map_ofReal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp

private theorem isSymm_of_posSemidef {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.PosSemidef) :
    R.IsSymm := by
  simpa [Matrix.IsSymm] using hR.isHermitian.eq

private theorem ofReal_norm_sq_eq_dotProduct_star {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = x.ofLp ⬝ᵥ star x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem mulVec_dotProduct_star_mulVec {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    (C *ᵥ x) ⬝ᵥ star (C *ᵥ x) = star x ⬝ᵥ ((Cᴴ * C) *ᵥ x) := by
  rw [Matrix.star_mulVec, dotProduct_comm (C *ᵥ x), ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

end PrivateHelpers

/-! ### Steering and Channel Vectors -/

/-- Uniform linear array transmit steering vector with half-wavelength antenna spacing at angle
`θ`, whose `p`-th entry is `exp (I * p * π * sin θ)`. -/
noncomputable def steeringVector (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun p : Fin N ↦ Complex.exp (Complex.I * (p : ℕ) * Real.pi * Real.sin θ)

@[simp, grind =]
theorem steeringVector_apply (N : ℕ) (θ : ℝ) (p : Fin N) :
    steeringVector N θ p = Complex.exp (Complex.I * (p : ℕ) * Real.pi * Real.sin θ) :=
  rfl

/-- The squared Euclidean norm of an `N`-element transmit steering vector equals `N`. -/
theorem norm_steeringVector_sq (N : ℕ) (θ : ℝ) :
    ‖steeringVector N θ‖ ^ 2 = N := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∀ p : Fin N,
      ‖Complex.exp (Complex.I * (p : ℕ) * Real.pi * Real.sin θ)‖ = 1 := by
    intro p
    have heq : Complex.I * (p : ℕ) * Real.pi * Real.sin θ =
        (((p : ℕ) * Real.pi * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  simp_rw [steeringVector_apply, h1]
  simp

/-- Flat-fading single-user channel vector `h = h₁ • a(θ)` for complex path gain `h₁` and user
angle `θ`. -/
noncomputable def channelVector (h₁ : ℂ) (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  h₁ • steeringVector N θ

@[simp, grind =]
theorem channelVector_apply (h₁ : ℂ) (N : ℕ) (θ : ℝ) (p : Fin N) :
    channelVector h₁ N θ p =
      h₁ * Complex.exp (Complex.I * (p : ℕ) * Real.pi * Real.sin θ) :=
  rfl

/-- The squared Euclidean norm of `channelVector h₁ N θ` equals `‖h₁‖ ^ 2 * N`. -/
theorem norm_channelVector_sq (h₁ : ℂ) (N : ℕ) (θ : ℝ) :
    ‖channelVector h₁ N θ‖ ^ 2 = ‖h₁‖ ^ 2 * N := by
  rw [channelVector, norm_smul, mul_pow, norm_steeringVector_sq]

/-! ### Waveform Synthesis and Covariance Recovery -/

/-- Transmitted space-time waveform matrix `Φ * S` synthesized from an orthonormal spreading matrix
`Φ` and a real symbol matrix `S`. -/
def synthWaveform {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  Φ * S

theorem synthWaveform_def {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) :
    synthWaveform Φ S = Φ * S :=
  rfl

/-- When `Φᵀ * Φ = 1` and `S` is symmetric, the waveform Gram matrix `(Φ * S)ᵀ * (Φ * S)` recovers
`S * S`. -/
theorem transpose_synthWaveform_mul_self {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hΦ : Φᵀ * Φ = 1) (hS : S.IsSymm) :
    (synthWaveform Φ S)ᵀ * synthWaveform Φ S = S * S := by
  rw [synthWaveform_def, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Φᵀ Φ S,
    hΦ, Matrix.one_mul, hS.eq]

/-- When `Φᵀ * Φ = 1` and `R` is positive semidefinite, synthesizing with `CFC.sqrt R` recovers
the covariance matrix `R`. -/
theorem transpose_synthWaveform_cfcSqrt_mul_self {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hΦ : Φᵀ * Φ = 1) (hR : R.PosSemidef) :
    (synthWaveform Φ (CFC.sqrt R))ᵀ * synthWaveform Φ (CFC.sqrt R) = R := by
  have hsqrt_symm : (CFC.sqrt R).IsSymm :=
    isSymm_of_posSemidef (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R))
  rw [transpose_synthWaveform_mul_self hΦ hsqrt_symm, CFC.sqrt_mul_sqrt_self R hR.nonneg]

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm of any real matrix `A` equals `(Aᵀ * A).trace`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- When `Φᵀ * Φ = 1` and `S` is symmetric, the squared Frobenius norm of `synthWaveform Φ S`
equals `(S * S).trace`. -/
theorem frobenius_norm_sq_synthWaveform {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hΦ : Φᵀ * Φ = 1) (hS : S.IsSymm) :
    (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ S‖ ^ 2) = (S * S).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, transpose_synthWaveform_mul_self hΦ hS]

/-- When `Φᵀ * Φ = 1` and `R` is positive semidefinite, the total transmit power
`‖synthWaveform Φ (CFC.sqrt R)‖_F ^ 2` equals `R.trace`. -/
theorem frobenius_norm_sq_synthWaveform_cfcSqrt {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hΦ : Φᵀ * Φ = 1) (hR : R.PosSemidef) :
    (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ (CFC.sqrt R)‖ ^ 2) =
      R.trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul,
    transpose_synthWaveform_cfcSqrt_mul_self hΦ hR]

/-- Unit total transmit power `‖synthWaveform Φ (CFC.sqrt R)‖_F ^ 2 = 1` holds if and only if
`R.trace = 1`. -/
theorem frobenius_norm_sq_synthWaveform_cfcSqrt_eq_one_iff {M N : ℕ}
    {Φ : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hR : R.PosSemidef) :
    (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ (CFC.sqrt R)‖ ^ 2) = 1 ↔
      R.trace = 1 := by
  rw [frobenius_norm_sq_synthWaveform_cfcSqrt hΦ hR]

/-! ### Received Signal Model and Maximum-Likelihood Detection -/

/-- Discrete-time received signal `y = Φ * S * h + η` at the single-antenna communication user. -/
noncomputable def receivedSignal {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (h : EuclideanSpace ℂ (Fin N))
    (η : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 ((Φ.map Complex.ofReal * S.map Complex.ofReal) *ᵥ h.ofLp) + η

theorem receivedSignal_def {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (h : EuclideanSpace ℂ (Fin N))
    (η : EuclideanSpace ℂ (Fin M)) :
    receivedSignal Φ S h η =
      WithLp.toLp 2 ((Φ.map Complex.ofReal * S.map Complex.ofReal) *ᵥ h.ofLp) + η :=
  rfl

/-- Expresses the received signal directly in terms of the synthesized waveform
`synthWaveform Φ S`. -/
theorem receivedSignal_eq_synthWaveform {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (h : EuclideanSpace ℂ (Fin N))
    (η : EuclideanSpace ℂ (Fin M)) :
    receivedSignal Φ S h η =
      WithLp.toLp 2 ((synthWaveform Φ S).map Complex.ofReal *ᵥ h.ofLp) + η := by
  rw [receivedSignal_def, synthWaveform_def, map_ofReal_mul]

/-- Squared Euclidean/Frobenius distance `‖y - Φ * S * h‖ ^ 2` minimized by the ML detector. -/
noncomputable def mlMetric {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℂ (Fin M))
    (h : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖y - WithLp.toLp 2 ((Φ.map Complex.ofReal * S.map Complex.ofReal) *ᵥ h.ofLp)‖ ^ 2

theorem mlMetric_def {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℂ (Fin M))
    (h : EuclideanSpace ℂ (Fin N)) :
    mlMetric Φ S y h =
      ‖y - WithLp.toLp 2 ((Φ.map Complex.ofReal * S.map Complex.ofReal) *ᵥ h.ofLp)‖ ^ 2 :=
  rfl

theorem mlMetric_nonneg {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℂ (Fin M))
    (h : EuclideanSpace ℂ (Fin N)) :
    0 ≤ mlMetric Φ S y h := by
  rw [mlMetric_def]
  exact sq_nonneg _

/-- Minimum-distance maximum-likelihood symbol detection predicate for an `L`-symbol constellation
`S : Fin L → Matrix (Fin N) (Fin N) ℝ`. -/
def IsMLDetected {L M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℂ (Fin M))
    (h : EuclideanSpace ℂ (Fin N)) (i₀ : Fin L) : Prop :=
  ∀ i : Fin L, mlMetric Φ (S i₀) y h ≤ mlMetric Φ (S i) y h

theorem isMLDetected_def {L M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℂ (Fin M))
    (h : EuclideanSpace ℂ (Fin N)) (i₀ : Fin L) :
    IsMLDetected Φ S y h i₀ ↔
      ∀ i : Fin L, mlMetric Φ (S i₀) y h ≤ mlMetric Φ (S i) y h :=
  Iff.rfl

/-- Multiplication by a real column-orthonormal matrix `Φ` (`Φᵀ * Φ = 1`) preserves the Euclidean
norm of complex vectors. -/
theorem norm_mulVec_of_transpose_mul_self {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (v : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 (Φ.map Complex.ofReal *ᵥ v.ofLp)‖ = ‖v‖ := by
  have hunit : (Φ.map Complex.ofReal)ᴴ * Φ.map Complex.ofReal = 1 := by
    rw [conjTranspose_map_ofReal, ← map_ofReal_mul, hΦ, map_ofReal_one]
  have hsq : ‖WithLp.toLp 2 (Φ.map Complex.ofReal *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [ofReal_norm_sq_eq_dotProduct_star, ofReal_norm_sq_eq_dotProduct_star]
    change (Φ.map Complex.ofReal *ᵥ v.ofLp) ⬝ᵥ star (Φ.map Complex.ofReal *ᵥ v.ofLp) =
      v.ofLp ⬝ᵥ star v.ofLp
    rw [mulVec_dotProduct_star_mulVec, hunit, Matrix.one_mulVec, dotProduct_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometry of `Φ` on pairwise symbol differences after channel action. -/
theorem norm_mulVec_synthWaveform_sub {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (S₁ S₂ : Matrix (Fin N) (Fin N) ℝ)
    (h : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2
        (((synthWaveform Φ S₁ - synthWaveform Φ S₂).map Complex.ofReal) *ᵥ h.ofLp)‖ =
      ‖WithLp.toLp 2 (((S₁ - S₂).map Complex.ofReal) *ᵥ h.ofLp)‖ := by
  have hsub :
      ((synthWaveform Φ S₁ - synthWaveform Φ S₂).map Complex.ofReal) *ᵥ h.ofLp =
        Φ.map Complex.ofReal *ᵥ (((S₁ - S₂).map Complex.ofReal) *ᵥ h.ofLp) := by
    rw [synthWaveform_def, synthWaveform_def, ← Matrix.mul_sub, map_ofReal_mul,
      Matrix.mulVec_mulVec]
  rw [hsub]
  exact norm_mulVec_of_transpose_mul_self hΦ
    (WithLp.toLp 2 (((S₁ - S₂).map Complex.ofReal) *ᵥ h.ofLp))

/-- Isometry of `Φ` on pairwise Frobenius distances between symbol matrices. -/
theorem frobenius_synthWaveform_sub {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (S₁ S₂ : Matrix (Fin N) (Fin N) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ S₁ - synthWaveform Φ S₂‖) =
      (open scoped Matrix.Norms.Frobenius in ‖S₁ - S₂‖) := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖synthWaveform Φ S₁ - synthWaveform Φ S₂‖ ^ 2 = ‖S₁ - S₂‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      synthWaveform_def, synthWaveform_def, ← Matrix.mul_sub, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Φᵀ Φ (S₁ - S₂), hΦ, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem inner_toLp_mulVec_ofReal {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (y : EuclideanSpace ℂ (Fin M)) (x : EuclideanSpace ℂ (Fin N)) :
    ⟪y, WithLp.toLp 2 (Φ.map Complex.ofReal *ᵥ x.ofLp)⟫_ℂ =
      ⟪WithLp.toLp 2 (Φᵀ.map Complex.ofReal *ᵥ y.ofLp), x⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_mulVec,
    ← conjTranspose_map_ofReal, Matrix.conjTranspose_conjTranspose]
  rw [dotProduct_comm _ (star y.ofLp), Matrix.dotProduct_mulVec, dotProduct_comm]

private theorem mlMetric_eq_sub_add_norm_sq {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (S : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℂ (Fin M)) (h : EuclideanSpace ℂ (Fin N)) :
    mlMetric Φ S y h =
      ‖y‖ ^ 2 - ‖WithLp.toLp 2 (Φᵀ.map Complex.ofReal *ᵥ y.ofLp)‖ ^ 2 +
        ‖WithLp.toLp 2 (Φᵀ.map Complex.ofReal *ᵥ y.ofLp) -
          WithLp.toLp 2 (S.map Complex.ofReal *ᵥ h.ofLp)‖ ^ 2 := by
  let yProj : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Φᵀ.map Complex.ofReal *ᵥ y.ofLp)
  let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (S.map Complex.ofReal *ᵥ h.ofLp)
  have hml : mlMetric Φ S y h = ‖y - WithLp.toLp 2 (Φ.map Complex.ofReal *ᵥ x.ofLp)‖ ^ 2 := by
    rw [mlMetric_def, ← Matrix.mulVec_mulVec]
  rw [hml, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_mulVec_of_transpose_mul_self hΦ x,
    inner_toLp_mulVec_ofReal Φ y x]
  change ‖y‖ ^ 2 - 2 * Complex.re ⟪yProj, x⟫_ℂ + ‖x‖ ^ 2 =
    ‖y‖ ^ 2 - ‖yProj‖ ^ 2 + (‖yProj‖ ^ 2 - 2 * Complex.re ⟪yProj, x⟫_ℂ + ‖x‖ ^ 2)
  ring

/-- Pairwise ML metric comparison between two candidate symbol matrices `S₁` and `S₂` reduces
equivalently to comparing distances to the matched-filter projection `Φᵀ * y` in `ℂ^N`. -/
theorem mlMetric_pairwise_le_iff {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (S₁ S₂ : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℂ (Fin M)) (h : EuclideanSpace ℂ (Fin N)) :
    mlMetric Φ S₁ y h ≤ mlMetric Φ S₂ y h ↔
      ‖WithLp.toLp 2 (Φᵀ.map Complex.ofReal *ᵥ y.ofLp) -
          WithLp.toLp 2 (S₁.map Complex.ofReal *ᵥ h.ofLp)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (Φᵀ.map Complex.ofReal *ᵥ y.ofLp) -
          WithLp.toLp 2 (S₂.map Complex.ofReal *ᵥ h.ofLp)‖ ^ 2 := by
  rw [mlMetric_eq_sub_add_norm_sq hΦ S₁ y h, mlMetric_eq_sub_add_norm_sq hΦ S₂ y h,
    add_le_add_iff_left]

/-- In the noiseless channel (`η = 0`) with `Φᵀ * Φ = 1`, the ML metric for candidate symbol `S`
when transmitting `S₀` equals `‖(S₀ - S) *ᵥ h‖ ^ 2`. -/
theorem mlMetric_receivedSignal_noiseless {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (S₀ S : Matrix (Fin N) (Fin N) ℝ)
    (h : EuclideanSpace ℂ (Fin N)) :
    mlMetric Φ S (receivedSignal Φ S₀ h 0) h =
      ‖WithLp.toLp 2 (((S₀ - S).map Complex.ofReal) *ᵥ h.ofLp)‖ ^ 2 := by
  rw [mlMetric_def, receivedSignal_def, add_zero]
  have hdiff :
      WithLp.toLp 2 ((Φ.map Complex.ofReal * S₀.map Complex.ofReal) *ᵥ h.ofLp) -
        WithLp.toLp 2 ((Φ.map Complex.ofReal * S.map Complex.ofReal) *ᵥ h.ofLp) =
      WithLp.toLp 2
        (((synthWaveform Φ S₀ - synthWaveform Φ S).map Complex.ofReal) *ᵥ h.ofLp) := by
    ext p
    simp [synthWaveform_def, map_ofReal_mul, map_ofReal_sub, Matrix.sub_mulVec]
  rw [hdiff, norm_mulVec_synthWaveform_sub hΦ]

/-- In the noiseless channel (`η = 0`) with `Φᵀ * Φ = 1`, pairwise ML metric comparison between
`S₁` and `S₂` reduces to comparing Euclidean distances
`‖(S₀ - S₁) *ᵥ h‖ ^ 2 ≤ ‖(S₀ - S₂) *ᵥ h‖ ^ 2` in `ℂ^N`. -/
theorem mlMetric_receivedSignal_noiseless_le_iff {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (S₀ S₁ S₂ : Matrix (Fin N) (Fin N) ℝ)
    (h : EuclideanSpace ℂ (Fin N)) :
    mlMetric Φ S₁ (receivedSignal Φ S₀ h 0) h ≤
        mlMetric Φ S₂ (receivedSignal Φ S₀ h 0) h ↔
      ‖WithLp.toLp 2 (((S₀ - S₁).map Complex.ofReal) *ᵥ h.ofLp)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (((S₀ - S₂).map Complex.ofReal) *ᵥ h.ofLp)‖ ^ 2 := by
  rw [mlMetric_receivedSignal_noiseless hΦ S₀ S₁ h,
    mlMetric_receivedSignal_noiseless hΦ S₀ S₂ h]

/-- In the noiseless channel (`η = 0`), if `Φᵀ * Φ = 1` and the symbol-to-channel map
`i ↦ S i *ᵥ h` is injective, then `i₀` is uniquely detected by the ML detector. -/
theorem isMLDetected_noiseless_of_injective {L M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) {S : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {h : EuclideanSpace ℂ (Fin N)}
    (hinj : Function.Injective (fun i ↦ (S i).map Complex.ofReal *ᵥ h.ofLp))
    (i₀ i : Fin L) :
    IsMLDetected Φ S (receivedSignal Φ (S i₀) h 0) h i ↔ i = i₀ := by
  constructor
  · intro hdet
    have hle := hdet i₀
    rw [mlMetric_receivedSignal_noiseless hΦ, mlMetric_receivedSignal_noiseless hΦ, sub_self] at hle
    have hzero :
        ‖WithLp.toLp 2 (((S i₀ - S i).map Complex.ofReal) *ᵥ h.ofLp)‖ = 0 := by
      have hsq0 : ‖WithLp.toLp 2 (((S i₀ - S i).map Complex.ofReal) *ᵥ h.ofLp)‖ ^ 2 ≤ 0 := by
        simpa using hle
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    rw [norm_eq_zero] at hzero
    have hvec : (S i).map Complex.ofReal *ᵥ h.ofLp = (S i₀).map Complex.ofReal *ᵥ h.ofLp := by
      have hp : ∀ p, (((S i₀ - S i).map Complex.ofReal) *ᵥ h.ofLp) p = 0 := fun p ↦ by
        simpa using congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v p) hzero
      ext p
      have hsubp := hp p
      simp only [map_ofReal_sub, Matrix.sub_mulVec, Pi.sub_apply, sub_eq_zero] at hsubp
      exact hsubp.symm
    exact hinj hvec
  · intro hi j
    subst hi
    rw [mlMetric_receivedSignal_noiseless hΦ, mlMetric_receivedSignal_noiseless hΦ, sub_self]
    simp

/-! ### Lower-Triangular Subdiagonal Matrices and Beampattern Invariance -/

/-- Lower-triangular indicator matrix `D_m` with `1` on the `m`-th subdiagonal (`i = j + m`) and
`0` elsewhere. -/
def subdiagMatrix (N : ℕ) (m : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + (m : ℕ) then 1 else 0

@[simp, grind =]
theorem subdiagMatrix_apply (N : ℕ) (m i j : Fin N) :
    subdiagMatrix N m i j = if (i : ℕ) = (j : ℕ) + (m : ℕ) then 1 else 0 :=
  rfl

/-- For `m = 0`, `subdiagMatrix N 0` is the identity matrix. -/
theorem subdiagMatrix_zero_eq_one (N : ℕ) [NeZero N] :
    subdiagMatrix N 0 = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff]

/-- Every strictly upper-triangular entry of `subdiagMatrix N m` vanishes. -/
theorem subdiagMatrix_eq_zero_of_lt {N : ℕ} (m : Fin N) {i j : Fin N} (hij : i < j) :
    subdiagMatrix N m i j = 0 := by
  simp only [subdiagMatrix_apply]
  split_ifs with h
  · omega
  · rfl

/-- Any entry `(i, j)` with `(i : ℕ) < (j : ℕ) + (m : ℕ)` in `subdiagMatrix N m` vanishes. -/
theorem subdiagMatrix_eq_zero_of_lt_add {N : ℕ} (m : Fin N) {i j : Fin N}
    (hij : (i : ℕ) < (j : ℕ) + (m : ℕ)) :
    subdiagMatrix N m i j = 0 := by
  simp only [subdiagMatrix_apply]
  split_ifs with h
  · omega
  · rfl

private theorem trace_subdiagMatrix_mul_eq_sum_ite {N : ℕ} (m : Fin N)
    (Z : Matrix (Fin N) (Fin N) ℝ) :
    (subdiagMatrix N m * Z).trace =
      ∑ i : Fin N, ∑ j : Fin N, if (i : ℕ) = (j : ℕ) + (m : ℕ) then Z j i else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, subdiagMatrix_apply, ite_mul,
    one_mul, zero_mul]

/-- The trace `(subdiagMatrix N m * Z).trace` extracts the sum of the `m`-th superdiagonal of
`Z`. -/
theorem trace_subdiagMatrix_mul {N : ℕ} (m : Fin N) (Z : Matrix (Fin N) (Fin N) ℝ) :
    (subdiagMatrix N m * Z).trace =
      ∑ k : Fin (N - m),
        Z ⟨k, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N m)⟩
          ⟨k + m, Nat.add_lt_of_lt_sub k.isLt⟩ := by
  rw [trace_subdiagMatrix_mul_eq_sum_ite, Finset.sum_comm]
  have hinner : ∀ j : Fin N,
      (∑ i : Fin N, if (i : ℕ) = (j : ℕ) + (m : ℕ) then Z j i else 0) =
        if h : (j : ℕ) + (m : ℕ) < N then Z j ⟨(j : ℕ) + (m : ℕ), h⟩ else 0 := by
    intro j
    split_ifs with h
    · have heq : ∀ i : Fin N,
          ((i : ℕ) = (j : ℕ) + (m : ℕ)) ↔ i = ⟨(j : ℕ) + (m : ℕ), h⟩ := by
        intro i
        rw [Fin.ext_iff]
      simp [heq]
    · exact Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hij
        · omega
        · rfl
  simp_rw [hinner]
  let t : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.val + m.val < N)
  have hfilt :
      (∑ j : Fin N, if h : j.val + m.val < N then Z j ⟨j.val + m.val, h⟩ else 0) =
        ∑ j ∈ t, if h : j.val + m.val < N then Z j ⟨j.val + m.val, h⟩ else 0 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
    have hnot : ¬ (j.val + m.val < N) := by
      simpa [t] using hj
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [hfilt]
  refine (Finset.sum_bij'
    (fun (k : Fin (N - m)) _ ↦ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N m)⟩)
    (fun (j : Fin N) hj ↦ ⟨j.val, by
      have hj' : j.val + m.val < N := (Finset.mem_filter.mp hj).2
      omega⟩)
    (fun (k : Fin (N - m)) _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.add_lt_of_lt_sub k.isLt⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ by ext; rfl)
    (fun _ _ ↦ by ext; rfl)
    (fun (k : Fin (N - m)) _ ↦
      (dite_eq_left_iff.mpr fun h ↦ absurd (Nat.add_lt_of_lt_sub k.isLt) h).symm)).symm

/-- When `Z` is symmetric, `(subdiagMatrix N m * Z).trace` equals the sum of the `m`-th
subdiagonal entries of `Z`. -/
theorem trace_subdiagMatrix_mul_of_isSymm {N : ℕ} (m : Fin N)
    {Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Z.IsSymm) :
    (subdiagMatrix N m * Z).trace =
      ∑ k : Fin (N - m),
        Z ⟨k + m, Nat.add_lt_of_lt_sub k.isLt⟩
          ⟨k, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N m)⟩ := by
  rw [trace_subdiagMatrix_mul]
  exact Finset.sum_congr rfl fun k _ ↦ (hZ.apply _ _).symm

/-- Radar transmit beampattern `Re (a(θ)ᴴ R a(θ))` for a real covariance matrix `R` at angle
`θ`. -/
noncomputable def beampattern {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ) : ℝ :=
  Complex.re
    (star (steeringVector N θ).ofLp ⬝ᵥ ((R.map Complex.ofReal) *ᵥ (steeringVector N θ).ofLp))

theorem beampattern_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ) :
    beampattern R θ =
      Complex.re
        (star (steeringVector N θ).ofLp ⬝ᵥ
          ((R.map Complex.ofReal) *ᵥ (steeringVector N θ).ofLp)) :=
  rfl

/-- Double-sum cosine expansion of `beampattern R θ`. -/
theorem beampattern_eq_sum {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ) :
    beampattern R θ =
      ∑ p : Fin N, ∑ q : Fin N,
        R p q * Real.cos (((p : ℤ) - (q : ℤ)) * Real.pi * Real.sin θ) := by
  rw [beampattern_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, steeringVector_apply,
    Complex.star_def, ← Complex.exp_conj]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hexp :
      (starRingEnd ℂ) (Complex.I * (p : ℕ) * Real.pi * Real.sin θ) =
        -(Complex.I * (p : ℕ) * Real.pi * Real.sin θ) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
    ring
  have hprod :
      Complex.exp ((starRingEnd ℂ) (Complex.I * (p : ℕ) * Real.pi * Real.sin θ)) *
          ((R p q : ℂ) * Complex.exp (Complex.I * (q : ℕ) * Real.pi * Real.sin θ)) =
        (R p q : ℂ) *
          Complex.exp (((((q : ℤ) - (p : ℤ)) * Real.pi * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    rw [hexp, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  congr 1
  rw [← Real.cos_neg]
  congr 1
  ring

/-- For a symmetric real matrix `R`, `beampattern R θ` decomposes into `R.trace` plus twice the
cosine-weighted subdiagonal traces `(subdiagMatrix N m * R).trace` for `m > 0`. -/
theorem beampattern_eq_trace_add_sum_cos {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsSymm) (θ : ℝ) :
    beampattern R θ =
      R.trace +
        2 * ∑ m : Fin N with 0 < m.val,
          (subdiagMatrix N m * R).trace * Real.cos ((m.val : ℝ) * Real.pi * Real.sin θ) := by
  rw [beampattern_eq_sum]
  let f : Fin N → Fin N → ℝ := fun p q ↦
    R p q * Real.cos (((p : ℤ) - (q : ℤ)) * Real.pi * Real.sin θ)
  change (∑ p : Fin N, ∑ q : Fin N, f p q) = _
  have hsplit : ∀ p q : Fin N,
      f p q =
        (if p = q then f p q else 0) +
          (if q < p then f p q else 0) +
          (if p < q then f p q else 0) := by
    intro p q
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp [hpq, hpq.ne, hpq.not_gt]
    · simp
    · simp [hqp, hqp.ne', hqp.not_gt]
  rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hsplit p q]
  simp_rw [Finset.sum_add_distrib]
  have hdiag : (∑ p : Fin N, ∑ q : Fin N, if p = q then f p q else 0) = R.trace := by
    simp only [f, Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  have hsymm : ∀ p q : Fin N, f q p = f p q := by
    intro p q
    simp only [f, hR.apply p q]
    congr 1
    rw [← Real.cos_neg]
    congr 1
    ring
  have hupper :
      (∑ p : Fin N, ∑ q : Fin N, if p < q then f p q else 0) =
        ∑ p : Fin N, ∑ q : Fin N, if q < p then f p q else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp [hsymm]
  have hlower :
      (∑ p : Fin N, ∑ q : Fin N, if q < p then f p q else 0) =
        ∑ m : Fin N with 0 < m.val,
          (subdiagMatrix N m * R).trace * Real.cos ((m.val : ℝ) * Real.pi * Real.sin θ) := by
    have hpt : ∀ p q : Fin N,
        (if q < p then f p q else 0) =
          ∑ m : Fin N with 0 < m.val,
            if p.val = q.val + m.val then
              R p q * Real.cos ((m.val : ℝ) * Real.pi * Real.sin θ)
            else 0 := by
      intro p q
      by_cases hqp : q < p
      · have hm_lt : p.val - q.val < N := by omega
        let m₀ : Fin N := ⟨p.val - q.val, hm_lt⟩
        have hm₀_mem : m₀ ∈ Finset.univ.filter (fun m : Fin N ↦ 0 < m.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, m₀]
          exact Nat.sub_pos_of_lt hqp
        have huniq : ∀ m : Fin N,
            (p.val = q.val + m.val) ↔ m = m₀ := by
          intro m
          rw [Fin.ext_iff]
          dsimp [m₀]
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqp h)]
        simp_rw [huniq]
        rw [Finset.sum_ite_eq' _ m₀, ite_eq_left_iff.mpr (fun h ↦ absurd hm₀_mem h)]
        have hsub : ((p : ℤ) : ℝ) - ((q : ℤ) : ℝ) = ((p.val - q.val : ℕ) : ℝ) := by
          simp [Nat.cast_sub (le_of_lt hqp)]
        simp only [f, m₀]
        rw [hsub]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqp)]
        refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
        have hm_pos : 0 < m.val := (Finset.mem_filter.mp hm).2
        split_ifs with hpqm
        · have : q < p := Fin.lt_def.mpr (by omega)
          exact absurd this hqp
        · rfl
    simp_rw [hpt]
    rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have htr :
        (subdiagMatrix N m * R).trace =
          ∑ p : Fin N, ∑ q : Fin N,
            if p.val = q.val + m.val then R p q else 0 := by
      rw [trace_subdiagMatrix_mul_eq_sum_ite]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp [hR.apply p q]
    rw [htr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  rw [hdiag, hupper, hlower]
  ring

/-- The beampattern of any real covariance matrix `R` is an even function of `θ`. -/
theorem beampattern_neg {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ) :
    beampattern R (-θ) = beampattern R θ := by
  simp only [beampattern_eq_sum, Real.sin_neg]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [← Real.cos_neg]
  congr 1
  ring

/-- For a positive semidefinite real matrix `R`, `beampattern R θ` equals the squared norm of
`((CFC.sqrt R).map Complex.ofReal) *ᵥ (steeringVector N θ).ofLp`. -/
theorem beampattern_eq_norm_sq_cfcSqrt {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) (θ : ℝ) :
    beampattern R θ =
      ‖WithLp.toLp 2 ((CFC.sqrt R).map Complex.ofReal *ᵥ (steeringVector N θ).ofLp)‖ ^ 2 := by
  have hsqrt_symm : (CFC.sqrt R).IsSymm :=
    isSymm_of_posSemidef (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R))
  have hfac :
      ((CFC.sqrt R).map Complex.ofReal)ᴴ * (CFC.sqrt R).map Complex.ofReal =
        R.map Complex.ofReal := by
    rw [conjTranspose_map_ofReal, hsqrt_symm.eq, ← map_ofReal_mul,
      CFC.sqrt_mul_sqrt_self R hR.nonneg]
  have hnormC :
      ((‖WithLp.toLp 2
          ((CFC.sqrt R).map Complex.ofReal *ᵥ (steeringVector N θ).ofLp)‖ ^ 2 : ℝ) : ℂ) =
        star (steeringVector N θ).ofLp ⬝ᵥ
          ((R.map Complex.ofReal) *ᵥ (steeringVector N θ).ofLp) := by
    rw [ofReal_norm_sq_eq_dotProduct_star]
    change ((CFC.sqrt R).map Complex.ofReal *ᵥ (steeringVector N θ).ofLp) ⬝ᵥ
        star ((CFC.sqrt R).map Complex.ofReal *ᵥ (steeringVector N θ).ofLp) =
      star (steeringVector N θ).ofLp ⬝ᵥ
        ((R.map Complex.ofReal) *ᵥ (steeringVector N θ).ofLp)
    rw [mulVec_dotProduct_star_mulVec, hfac]
  rw [beampattern_def, ← hnormC, Complex.ofReal_re]

/-- The beampattern of a positive semidefinite real covariance matrix is nonnegative at every
angle `θ`. -/
theorem beampattern_nonneg_of_posSemidef {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) (θ : ℝ) :
    0 ≤ beampattern R θ := by
  rw [beampattern_eq_norm_sq_cfcSqrt hR θ]
  exact sq_nonneg _

/-- Beampattern invariance: if two symmetric real matrices `Z` and `R` have equal traces
`(subdiagMatrix N m * Z).trace = (subdiagMatrix N m * R).trace` for all `m : Fin N`, then they
produce identical beampatterns at all angles `θ`. -/
theorem beampattern_eq_of_trace_subdiagMatrix_eq {N : ℕ}
    {Z R : Matrix (Fin N) (Fin N) ℝ} (hZ : Z.IsSymm) (hR : R.IsSymm)
    (htr : ∀ m : Fin N, (subdiagMatrix N m * Z).trace = (subdiagMatrix N m * R).trace)
    (θ : ℝ) :
    beampattern Z θ = beampattern R θ := by
  cases N with
  | zero =>
    simp [beampattern_def]
  | succ n =>
    have htr0 : Z.trace = R.trace := by
      have h0 := htr 0
      rwa [subdiagMatrix_zero_eq_one, Matrix.one_mul, Matrix.one_mul] at h0
    rw [beampattern_eq_trace_add_sum_cos hZ θ, beampattern_eq_trace_add_sum_cos hR θ, htr0]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [htr m]

/-- The scaled identity covariance matrix `N⁻¹ • 1` generates a unit omnidirectional beampattern
at every angle `θ`. -/
theorem beampattern_omni_eq_one (N : ℕ) [NeZero N] (θ : ℝ) :
    beampattern (((N : ℝ)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ)) θ = 1 := by
  rw [beampattern_def]
  have hmap :
      ((((N : ℝ)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ)).map Complex.ofReal) *ᵥ
          (steeringVector N θ).ofLp =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) • (steeringVector N θ).ofLp := by
    ext p
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite Complex.ofReal]
  have hnorm :
      star (steeringVector N θ).ofLp ⬝ᵥ (steeringVector N θ).ofLp = ((N : ℝ) : ℂ) := by
    rw [dotProduct_comm, ← ofReal_norm_sq_eq_dotProduct_star, norm_steeringVector_sq]
  rw [hmap, dotProduct_smul, smul_eq_mul, hnorm]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  norm_cast
  exact inv_mul_cancel₀ hN

/-- Equal received signal power at the user across waveforms synthesized from beampattern-equivalent
positive semidefinite covariance matrices `Z` and `R`. -/
theorem norm_mulVec_synthWaveform_channel_eq {M N : ℕ} {Φ : Matrix (Fin M) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) {Z R : Matrix (Fin N) (Fin N) ℝ}
    (hZ : Z.PosSemidef) (hR : R.PosSemidef)
    (htr : ∀ m : Fin N, (subdiagMatrix N m * Z).trace = (subdiagMatrix N m * R).trace)
    (h₁ : ℂ) (θ : ℝ) :
    ‖WithLp.toLp 2
        (((synthWaveform Φ (CFC.sqrt Z)).map Complex.ofReal) *ᵥ
          (channelVector h₁ N θ).ofLp)‖ ^ 2 =
      ‖WithLp.toLp 2
        (((synthWaveform Φ (CFC.sqrt R)).map Complex.ofReal) *ᵥ
          (channelVector h₁ N θ).ofLp)‖ ^ 2 := by
  have hterm : ∀ P : Matrix (Fin N) (Fin N) ℝ, P.PosSemidef →
      ‖WithLp.toLp 2
          (((synthWaveform Φ (CFC.sqrt P)).map Complex.ofReal) *ᵥ
            (channelVector h₁ N θ).ofLp)‖ ^ 2 =
        ‖h₁‖ ^ 2 * beampattern P θ := by
    intro P hP
    have hmul :
        ((synthWaveform Φ (CFC.sqrt P)).map Complex.ofReal) *ᵥ (channelVector h₁ N θ).ofLp =
          Φ.map Complex.ofReal *ᵥ
            (h₁ • ((CFC.sqrt P).map Complex.ofReal *ᵥ (steeringVector N θ).ofLp)) := by
      rw [synthWaveform_def, map_ofReal_mul, ← Matrix.mulVec_mulVec]
      congr 1
      ext p
      simp [channelVector, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hmul, norm_mulVec_of_transpose_mul_self hΦ]
    have hsmul :
        (WithLp.toLp 2
            (h₁ • ((CFC.sqrt P).map Complex.ofReal *ᵥ (steeringVector N θ).ofLp)) :
            EuclideanSpace ℂ (Fin N)) =
          h₁ • WithLp.toLp 2
            ((CFC.sqrt P).map Complex.ofReal *ᵥ (steeringVector N θ).ofLp) :=
      rfl
    rw [hsmul, norm_smul, mul_pow, beampattern_eq_norm_sq_cfcSqrt hP θ]
  rw [hterm Z hZ, hterm R hR,
    beampattern_eq_of_trace_subdiagMatrix_eq
      (isSymm_of_posSemidef hZ) (isSymm_of_posSemidef hR) htr θ]

end Papers.arxiv_2606_11351
