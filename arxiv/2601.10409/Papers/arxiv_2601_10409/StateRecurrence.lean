module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Papers.arxiv_2601_10409.MetricRecurrence
public import Papers.arxiv_2601_10409.QuantumSetup

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantum State Recurrence on the Reachable Torus

Formalization of state-space recurrence bounds of Marcin Kotowski and Michał Oszmaniec,
*"Tight bounds on recurrence time in closed quantum systems"* (`arXiv:2601.10409v3`):

1. Reachable state torus: `phaseModulateVec`,
   `norm_phaseModulateVec_sub_sq`, `pureTraceDist_phaseModulateVec_sq_le`, `eigenStateTorus`,
   `stateTorus`, and isometric-flow instances for Schrödinger evolution.
2. Packing number bound on the state torus:
   `packingNumber_eigenStateTorus_le_pow_of_finset`, `packingNumber_eigenStateTorus_le_ceil`,
   `packingNumber_eigenStateTorus_le`, `packingNumber_stateTorus_le_ceil`,
   `packingNumber_stateTorus_le`.
3. Theorem 1:
   `eigen_recTime_le`, `state_recTime_le`, `exists_state_recurrence_le`, `state_kthRecTime_le`.

## Main declarations

* `phaseModulateVec`, `eigenStateTorus`, `stateTorus`: phase modulation and reachable state tori.
* `norm_phaseModulateVec_sub_sq`, `norm_phaseModulateVec_sub_sq_le`,
  `pureTraceDist_phaseModulateVec_sq_le`: `L²` and trace-distance bounds.
* `packingNumber_eigenStateTorus_le`, `packingNumber_stateTorus_le`: Lemma 1 packing-number bounds
  `≤ (2π/ε + 1)^(d-1)`.
* `state_recTime_le`, `state_kthRecTime_le`: Theorem 1 first- (`≤ t_exit (2π/ε + 1)^(d-1)`) and
  `k`-th (`≤ k t_exit(2ε) (4π/ε + 1)^(d-1)`) recurrence bounds.

## Source correspondence

*  (`PRL_appendix.tex:81-86`) ↔ `eigenStateTorus`, `stateTorus`.
*  (`PRL_appendix.tex:160-166`) ↔ `norm_phaseModulateVec_sub_sq`,
  `norm_phaseModulateVec_sub_sq_le`, `pureTraceDist_phaseModulateVec_sq_le`.
*  (`PRL_appendix.tex:101-173`) ↔ `packingNumber_eigenStateTorus_le_ceil`,
  `packingNumber_eigenStateTorus_le`, `packingNumber_stateTorus_le_ceil`,
  `packingNumber_stateTorus_le`.
* ,  (`PRL_main.tex:286-293`)
  ↔ `eigen_recTime_le`, `state_recTime_le`, `exists_state_recurrence_le`, `state_kthRecTime_le`.
-/

@[expose] public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix

/-! ### 1. Reachable State Torus `𝕋_{ψ₀}` -/

section StateTorus

variable {d : ℕ}

/-- Phase modulation of a vector `a : EuclideanSpace ℂ (Fin d)` by real phases `φ : Fin d → ℝ`,
producing `k ↦ a k * exp (i * φ k)`. -/
noncomputable def phaseModulateVec (a : EuclideanSpace ℂ (Fin d)) (φ : Fin d → ℝ) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ a k * Complex.exp (Complex.I * (φ k : ℂ)))

theorem phaseModulateVec_def (a : EuclideanSpace ℂ (Fin d)) (φ : Fin d → ℝ) :
    phaseModulateVec a φ = WithLp.toLp 2 (fun k ↦ a k * Complex.exp (Complex.I * (φ k : ℂ))) :=
  rfl

@[simp, grind =]
theorem phaseModulateVec_apply (a : EuclideanSpace ℂ (Fin d)) (φ : Fin d → ℝ) (k : Fin d) :
    phaseModulateVec a φ k = a k * Complex.exp (Complex.I * (φ k : ℂ)) :=
  rfl

private lemma norm_exp_I_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_mul (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (b : ℂ) = Complex.I * ((-(a * b) : ℝ) : ℂ) by
    push_cast; ring]
  exact norm_exp_I_ofReal (-(a * b))

private lemma one_sub_cos_eq_two_sin_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  nth_rw 1 [show x = 2 * (x / 2) by ring]
  rw [Real.cos_two_mul]
  linarith [Real.cos_sq_add_sin_sq (x / 2)]

private lemma four_mul_sin_half_sq_le (x : ℝ) :
    4 * Real.sin (x / 2) ^ 2 ≤ x ^ 2 := by
  have hsq : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  rw [sq_abs, sq_abs] at hsq
  linarith

private lemma exp_I_mul_ofReal_re_im (u : ℝ) :
    (Complex.exp (Complex.I * (u : ℂ))).re = Real.cos u ∧
      (Complex.exp (Complex.I * (u : ℂ))).im = Real.sin u := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  exact ⟨by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im],
    by simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]⟩

private lemma norm_exp_I_sub_exp_I_sq (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ^ 2 =
      4 * Real.sin ((x - y) / 2) ^ 2 := by
  have hre : (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))).re =
      Real.cos x - Real.cos y := by
    rw [Complex.sub_re, (exp_I_mul_ofReal_re_im x).1, (exp_I_mul_ofReal_re_im y).1]
  have him : (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))).im =
      Real.sin x - Real.sin y := by
    rw [Complex.sub_im, (exp_I_mul_ofReal_re_im x).2, (exp_I_mul_ofReal_re_im y).2]
  have hnsq : ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ^ 2 =
      (Real.cos x - Real.cos y) ^ 2 + (Real.sin x - Real.sin y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have hcos := one_sub_cos_eq_two_sin_sq (x - y)
  have h1 := Real.cos_sq_add_sin_sq x
  have h2 := Real.cos_sq_add_sin_sq y
  have hsub := Real.cos_sub x y
  linarith

private lemma norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ^ 2 ≤
      |x - y| ^ 2 := by
    rw [norm_exp_I_sub_exp_I_sq, sq_abs]
    exact four_mul_sin_half_sq_le (x - y)
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))),
    abs_nonneg (x - y)]

@[simp]
theorem norm_phaseModulateVec (a : EuclideanSpace ℂ (Fin d)) (φ : Fin d → ℝ) :
    ‖phaseModulateVec a φ‖ = ‖a‖ := by
  have hsq : ‖phaseModulateVec a φ‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [phaseModulateVec_apply, norm_mul, norm_exp_I_ofReal, mul_one]
  nlinarith [norm_nonneg (phaseModulateVec a φ), norm_nonneg a]

theorem isPureStateVec_phaseModulateVec {a : EuclideanSpace ℂ (Fin d)} (φ : Fin d → ℝ)
    (ha : IsPureStateVec a) :
    IsPureStateVec (phaseModulateVec a φ) := by
  simpa [isPureStateVec_iff] using ha.norm_eq_one

theorem eigenEvolveVec_eq_phaseModulateVec (lam : Fin d → ℝ) (t : ℝ)
    (a : EuclideanSpace ℂ (Fin d)) :
    eigenEvolveVec lam t a = phaseModulateVec a (fun k ↦ -lam k * t) := by
  ext k
  rw [eigenEvolveVec_apply, phaseModulateVec_apply]
  congr 2; push_cast; ring

/-- Phase-modulation `L²` identity (, `PRL_appendix.tex:160-166`): exact
squared Euclidean distance between two phase-modulated vectors `phaseModulateVec a φ` and
`phaseModulateVec a φ'` in terms of `sin ((φ k - φ' k) / 2) ^ 2`. -/
theorem norm_phaseModulateVec_sub_sq (a : EuclideanSpace ℂ (Fin d)) (φ φ' : Fin d → ℝ) :
    ‖phaseModulateVec a φ - phaseModulateVec a φ'‖ ^ 2 =
      ∑ k : Fin d, ‖a k‖ ^ 2 * (4 * Real.sin ((φ k - φ' k) / 2) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, phaseModulateVec_apply, phaseModulateVec_apply, ← mul_sub, norm_mul,
    mul_pow, norm_exp_I_sub_exp_I_sq]

/-- Phase-modulation cosine identity (, `PRL_appendix.tex:160-163`): exact
squared Euclidean distance between `phaseModulateVec a φ` and `phaseModulateVec a φ'` in terms of
`1 - cos (φ k - φ' k)`. -/
theorem norm_phaseModulateVec_sub_sq_eq_cos (a : EuclideanSpace ℂ (Fin d)) (φ φ' : Fin d → ℝ) :
    ‖phaseModulateVec a φ - phaseModulateVec a φ'‖ ^ 2 =
      ∑ k : Fin d, 2 * ‖a k‖ ^ 2 * (1 - Real.cos (φ k - φ' k)) := by
  rw [norm_phaseModulateVec_sub_sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_sub_cos_eq_two_sin_sq]; ring

/-- Phase-modulation quadratic upper bound (, `PRL_appendix.tex:164`):
upper bound on `‖phaseModulateVec a φ - phaseModulateVec a φ'‖ ^ 2`. -/
theorem norm_phaseModulateVec_sub_sq_le (a : EuclideanSpace ℂ (Fin d)) (φ φ' : Fin d → ℝ) :
    ‖phaseModulateVec a φ - phaseModulateVec a φ'‖ ^ 2 ≤
      ∑ k : Fin d, ‖a k‖ ^ 2 * (φ k - φ' k) ^ 2 := by
  rw [norm_phaseModulateVec_sub_sq]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (four_mul_sin_half_sq_le (φ k - φ' k)) (sq_nonneg _)

/-- Shifted-phase pure-state trace-distance bound (`PRL_appendix.tex:88-92`, `160-166`): squared
pure-state trace distance between two phase-modulated states bounded by shifted squared phase
differences. -/
theorem pureTraceDist_phaseModulateVec_sq_le {a : EuclideanSpace ℂ (Fin d)}
    (ha : IsPureStateVec a) (φ φ' : Fin d → ℝ) (θ : ℝ) :
    pureTraceDist (phaseModulateVec a φ) (phaseModulateVec a φ') ^ 2 ≤
      ∑ k : Fin d, ‖a k‖ ^ 2 * ((φ k - θ) - φ' k) ^ 2 := by
  have hsmul : Complex.exp (Complex.I * (θ : ℂ)) • phaseModulateVec a φ' =
      phaseModulateVec a (fun k ↦ φ' k + θ) := by
    ext k
    rw [PiLp.smul_apply, smul_eq_mul, phaseModulateVec_apply, phaseModulateVec_apply]
    push_cast; rw [mul_add, Complex.exp_add]; ring
  have hdist : pureTraceDist (phaseModulateVec a φ) (phaseModulateVec a φ') ≤
      ‖phaseModulateVec a φ - phaseModulateVec a (fun k ↦ φ' k + θ)‖ := by
    calc
      pureTraceDist (phaseModulateVec a φ) (phaseModulateVec a φ')
          ≤ projEuclideanDist (phaseModulateVec a φ) (phaseModulateVec a φ') :=
        pureTraceDist_le_projEuclideanDist (isPureStateVec_phaseModulateVec φ ha)
          (isPureStateVec_phaseModulateVec φ' ha)
      _ ≤ ‖phaseModulateVec a φ - Complex.exp (Complex.I * (θ : ℂ)) • phaseModulateVec a φ'‖ :=
        projEuclideanDist_le _ _ θ
      _ = ‖phaseModulateVec a φ - phaseModulateVec a (fun k ↦ φ' k + θ)‖ := by rw [hsmul]
  have hsq : pureTraceDist (phaseModulateVec a φ) (phaseModulateVec a φ') ^ 2 ≤
      ‖phaseModulateVec a φ - phaseModulateVec a (fun k ↦ φ' k + θ)‖ ^ 2 :=
    pow_le_pow_left₀ (pureTraceDist_nonneg _ _) hdist 2
  refine hsq.trans ((norm_phaseModulateVec_sub_sq_le a φ (fun k ↦ φ' k + θ)).trans_eq ?_)
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The eigenbasis reachable state torus `𝕋_{ψ₀}` (, `PRL_appendix.tex:81-86`)
consisting of all pure states obtained by modulating eigenbasis amplitudes with arbitrary phases. -/
def eigenStateTorus (ψ₀ : PureState d) : Set (PureState d) :=
  { ψ : PureState d | ∃ φ : Fin d → ℝ, ψ.1 = phaseModulateVec ψ₀.1 φ }

theorem eigenStateTorus_def (ψ₀ : PureState d) :
    eigenStateTorus ψ₀ = { ψ : PureState d | ∃ φ : Fin d → ℝ, ψ.1 = phaseModulateVec ψ₀.1 φ } :=
  rfl

@[simp, grind =]
theorem mem_eigenStateTorus {ψ₀ ψ : PureState d} :
    ψ ∈ eigenStateTorus ψ₀ ↔ ∃ φ : Fin d → ℝ, ψ.1 = phaseModulateVec ψ₀.1 φ :=
  Iff.rfl

/-- The reachable state torus `𝕋_{ψ₀}` for a general Hermitian Hamiltonian `H`, defined by passing
to the eigenbasis of `H` via `toEigenbasis H hH`. -/
noncomputable def stateTorus (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) : Set (PureState d) :=
  { ψ : PureState d | ∃ φ : Fin d → ℝ,
    toEigenbasis H hH ψ.1 = phaseModulateVec (toEigenbasis H hH ψ₀.1) φ }

theorem stateTorus_def (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) :
    stateTorus H hH ψ₀ = { ψ : PureState d | ∃ φ : Fin d → ℝ,
      toEigenbasis H hH ψ.1 = phaseModulateVec (toEigenbasis H hH ψ₀.1) φ } :=
  rfl

@[simp, grind =]
theorem mem_stateTorus {H : Matrix (Fin d) (Fin d) ℂ} {hH : H.IsHermitian}
    {ψ₀ ψ : PureState d} :
    ψ ∈ stateTorus H hH ψ₀ ↔
      ∃ φ : Fin d → ℝ, toEigenbasis H hH ψ.1 = phaseModulateVec (toEigenbasis H hH ψ₀.1) φ :=
  Iff.rfl

private lemma phaseModulateVec_zero (a : EuclideanSpace ℂ (Fin d)) :
    phaseModulateVec a 0 = a := by
  ext k; simp [phaseModulateVec_apply]

theorem self_mem_eigenStateTorus (ψ₀ : PureState d) :
    ψ₀ ∈ eigenStateTorus ψ₀ :=
  ⟨0, (phaseModulateVec_zero ψ₀.1).symm⟩

theorem eigenEvolvePureState_mem_eigenStateTorus (lam : Fin d → ℝ) (t : ℝ) (ψ₀ : PureState d) :
    eigenEvolvePureState lam t ψ₀ ∈ eigenStateTorus ψ₀ := by
  rw [mem_eigenStateTorus, eigenEvolvePureState_coe, eigenEvolveVec_eq_phaseModulateVec]
  exact ⟨fun k ↦ -lam k * t, rfl⟩

theorem self_mem_stateTorus (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) :
    ψ₀ ∈ stateTorus H hH ψ₀ :=
  ⟨0, (phaseModulateVec_zero (toEigenbasis H hH ψ₀.1)).symm⟩

theorem evolvePureState_mem_stateTorus (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (ψ₀ : PureState d) :
    evolvePureState H hH t ψ₀ ∈ stateTorus H hH ψ₀ := by
  rw [mem_stateTorus, evolvePureState_coe, toEigenbasis_evolveVec,
    eigenEvolveVec_eq_phaseModulateVec]
  exact ⟨fun k ↦ -hH.eigenvalues k * t, rfl⟩

/-- Eigenbasis Schrödinger time evolution `eigenEvolvePureState lam` is an isometric flow on
`PureState d`. -/
theorem isIsometricFlow_eigenEvolvePureState (lam : Fin d → ℝ) :
    IsIsometricFlow (eigenEvolvePureState lam) where
  map_zero ψ := Subtype.ext (by rw [eigenEvolvePureState_coe, eigenEvolveVec_zero])
  map_add s t ψ := Subtype.ext (by rw [eigenEvolvePureState_coe, eigenEvolvePureState_coe,
    eigenEvolvePureState_coe, eigenEvolveVec_add])
  isometry t ψ φ := by simp only [PureState.dist_eq, eigenEvolvePureState_coe,
    pureTraceDist_eigenEvolveVec]

/-- Schrödinger time evolution `evolvePureState H hH` for any Hermitian Hamiltonian `H` is an
isometric flow on `PureState d`. -/
theorem isIsometricFlow_evolvePureState (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) :
    IsIsometricFlow (evolvePureState H hH) where
  map_zero ψ := Subtype.ext (by rw [evolvePureState_coe, evolveVec_zero])
  map_add s t ψ := Subtype.ext (by rw [evolvePureState_coe, evolvePureState_coe,
    evolvePureState_coe, evolveVec_add])
  isometry t ψ φ := by simp only [PureState.dist_eq, evolvePureState_coe,
    pureTraceDist_evolveVec]

end StateTorus

/-! ### 2. Lemma 1: Packing Number Bound on `𝕋_{ψ₀}` -/

section PackingTorus

variable {d : ℕ}

/-- Shifting the coordinates in `S` of `phaseModulateVec a φ` modulo `2 * π` relative to `i₀`
differs from `phaseModulateVec a φ` only by the global phase `exp (-i * φ i₀)`. -/
theorem phaseModulateVec_fract_shift {a : EuclideanSpace ℂ (Fin d)} (φ : Fin d → ℝ)
    (S : Finset (Fin d)) (i₀ : Fin d) :
    phaseModulateVec a (fun k ↦ if k ∈ S then
        2 * Real.pi * Int.fract ((φ k - φ i₀) / (2 * Real.pi)) else φ k - φ i₀) =
      Complex.exp (-Complex.I * (φ i₀ : ℂ)) • phaseModulateVec a φ := by
  ext k
  rw [PiLp.smul_apply, smul_eq_mul, phaseModulateVec_apply, phaseModulateVec_apply]
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]
    have hfract : 2 * Real.pi * Int.fract ((φ k - φ i₀) / (2 * Real.pi)) =
        (φ k - φ i₀) - (Int.floor ((φ k - φ i₀) / (2 * Real.pi)) : ℤ) * (2 * Real.pi) := by
      rw [Int.fract]
      field_simp [(by positivity : 2 * Real.pi ≠ 0)]
    let m : ℤ := Int.floor ((φ k - φ i₀) / (2 * Real.pi))
    have hexp_per : Complex.exp (Complex.I * ((φ k : ℂ) - (φ i₀ : ℂ)) -
        (m : ℂ) * (2 * Real.pi * Complex.I)) =
        Complex.exp (Complex.I * ((φ k : ℂ) - (φ i₀ : ℂ))) := by
      rw [sub_eq_add_neg, Complex.exp_add, show -((m : ℂ) * (2 * Real.pi * Complex.I)) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hfract]; push_cast
    rw [mul_sub, show Complex.I * ((m : ℂ) * (2 * Real.pi)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by ring, hexp_per,
      show Complex.I * ((φ k : ℂ) - (φ i₀ : ℂ)) =
        -Complex.I * (φ i₀ : ℂ) + Complex.I * (φ k : ℂ) by ring, Complex.exp_add]
    ring
  · simp only [hk, ↓reduceIte]; push_cast
    rw [show Complex.I * ((φ k : ℂ) - (φ i₀ : ℂ)) =
        -Complex.I * (φ i₀ : ℂ) + Complex.I * (φ k : ℂ) by ring, Complex.exp_add]
    ring

private lemma exists_partition_eigenStateTorus_of_finset
    {ψ₀ : PureState d} {S : Finset (Fin d)} (hS : S.Nonempty)
    {δ ε : ℝ} (hS_mass : 1 - δ ≤ ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2)
    (hS_pos : 0 < ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2) {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (hbound : (2 * Real.pi / (n : ℝ)) ^ 2 + 4 * δ ≤ ε ^ 2) :
    ∃ f : PureState d → (↥(S.erase hS.choose) → Fin n),
      ∀ ψ ∈ eigenStateTorus ψ₀, ∀ ψ' ∈ eigenStateTorus ψ₀,
        f ψ = f ψ' → dist ψ ψ' < ε := by
  classical
  let i₀ : Fin d := hS.choose
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let phaseOf : PureState d → Fin d → ℝ := fun ψ ↦
    if h : ψ ∈ eigenStateTorus ψ₀ then Classical.choose h else 0
  have hphaseOf : ∀ ψ ∈ eigenStateTorus ψ₀, ψ.1 = phaseModulateVec ψ₀.1 (phaseOf ψ) :=
    fun ψ hψ ↦ by dsimp only [phaseOf]; split_ifs; exact Classical.choose_spec hψ
  let f : PureState d → (↥(S.erase i₀) → Fin n) := fun ψ k ↦
    ⟨⌊(n : ℝ) * Int.fract ((phaseOf ψ k.1 - phaseOf ψ i₀) / (2 * Real.pi))⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hnR.le (Int.fract_nonneg _))]
      exact mul_lt_of_lt_one_right hnR (Int.fract_lt_one _)⟩
  refine ⟨f, fun ψ hψ ψ' hψ' hf ↦ ?_⟩
  let φ := phaseOf ψ; let φ' := phaseOf ψ'
  let α : Fin d → ℝ := fun k ↦ if k ∈ S then
    2 * Real.pi * Int.fract ((φ k - φ i₀) / (2 * Real.pi)) else φ k - φ i₀
  let β : Fin d → ℝ := fun k ↦ if k ∈ S then
    2 * Real.pi * Int.fract ((φ' k - φ' i₀) / (2 * Real.pi)) else φ' k - φ' i₀
  have hdist_eq :
      dist ψ ψ' = pureTraceDist (phaseModulateVec ψ₀.1 α) (phaseModulateVec ψ₀.1 β) := by
    rw [PureState.dist_eq, show phaseModulateVec ψ₀.1 α =
        Complex.exp (-Complex.I * (φ i₀ : ℂ)) • ψ.1 by
        rw [hphaseOf ψ hψ]; exact phaseModulateVec_fract_shift φ S i₀,
      show phaseModulateVec ψ₀.1 β =
        Complex.exp (-Complex.I * (φ' i₀ : ℂ)) • ψ'.1 by
        rw [hphaseOf ψ' hψ']; exact phaseModulateVec_fract_shift φ' S i₀,
      pureTraceDist_smul_left (by simpa using norm_exp_neg_I_mul_mul (φ i₀) 1),
      pureTraceDist_smul_right (by simpa using norm_exp_neg_I_mul_mul (φ' i₀) 1)]
  have hdist_le_norm : dist ψ ψ' ≤ ‖phaseModulateVec ψ₀.1 α - phaseModulateVec ψ₀.1 β‖ := by
    rw [hdist_eq]
    exact PureState.dist_le_norm_sub
      ⟨phaseModulateVec ψ₀.1 α, isPureStateVec_phaseModulateVec α ψ₀.2⟩
      ⟨phaseModulateVec ψ₀.1 β, isPureStateVec_phaseModulateVec β ψ₀.2⟩
  have hdist_sq_le : dist ψ ψ' ^ 2 ≤
      ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 2 * (4 * Real.sin ((α k - β k) / 2) ^ 2) :=
    (pow_le_pow_left₀ dist_nonneg hdist_le_norm 2).trans
      (norm_phaseModulateVec_sub_sq ψ₀.1 α β).le
  have hS_term_lt : ∀ k ∈ S, 4 * Real.sin ((α k - β k) / 2) ^ 2 < (2 * Real.pi / (n : ℝ)) ^ 2 := by
    intro k hk
    have hbin_pos : 0 < (2 * Real.pi / (n : ℝ)) ^ 2 := by positivity
    by_cases hki₀ : k = i₀
    · subst hki₀; simp [α, β, hbin_pos]
    · have hk_er : k ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hki₀, hk⟩
      have hfk : ⌊(n : ℝ) * Int.fract ((φ k - φ i₀) / (2 * Real.pi))⌋₊ =
          ⌊(n : ℝ) * Int.fract ((φ' k - φ' i₀) / (2 * Real.pi))⌋₊ :=
        congrArg Fin.val (congrFun hf ⟨k, hk_er⟩)
      let u := Int.fract ((φ k - φ i₀) / (2 * Real.pi))
      let u' := Int.fract ((φ' k - φ' i₀) / (2 * Real.pi))
      have hdiff_u : |u - u'| < 1 / (n : ℝ) := by
        have hm_le : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ (n : ℝ) * u :=
          Nat.floor_le (mul_nonneg hnR.le (Int.fract_nonneg _))
        have hm_lt : (n : ℝ) * u < (⌊(n : ℝ) * u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm'_le : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ (n : ℝ) * u' := by
          rw [show ⌊(n : ℝ) * u⌋₊ = ⌊(n : ℝ) * u'⌋₊ from hfk]
          exact Nat.floor_le (mul_nonneg hnR.le (Int.fract_nonneg _))
        have hm'_lt : (n : ℝ) * u' < (⌊(n : ℝ) * u⌋₊ : ℝ) + 1 := by
          rw [show ⌊(n : ℝ) * u⌋₊ = ⌊(n : ℝ) * u'⌋₊ from hfk]
          exact Nat.lt_floor_add_one _
        rw [abs_sub_lt_iff]; constructor <;> nlinarith [inv_mul_cancel₀ hnR.ne', one_div (n : ℝ)]
      have hαβ : |α k - β k| < 2 * Real.pi / (n : ℝ) := by
        rw [show α k - β k = 2 * Real.pi * (u - u') by
          simp only [α, β, hk, ↓reduceIte, u, u', φ, φ']; ring,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [mul_lt_mul_of_pos_left hdiff_u (by positivity : 0 < 2 * Real.pi),
          show 2 * Real.pi * (1 / (n : ℝ)) = 2 * Real.pi / (n : ℝ) by ring]
      have hsq_lt : (α k - β k) ^ 2 < (2 * Real.pi / (n : ℝ)) ^ 2 := by
        rw [← sq_abs (α k - β k)]; exact pow_lt_pow_left₀ hαβ (abs_nonneg _) (by norm_num)
      exact (four_mul_sin_half_sq_le (α k - β k)).trans_lt hsq_lt
  have hex_pos : ∃ k ∈ S, 0 < ‖ψ₀.1 k‖ ^ 2 := by
    by_contra! hzero; exact absurd (Finset.sum_nonpos fun k hk ↦ hzero k hk) hS_pos.not_ge
  have hsum_S_lt : ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2 * (4 * Real.sin ((α k - β k) / 2) ^ 2) <
      ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2 * (2 * Real.pi / (n : ℝ)) ^ 2 := by
    refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left (hS_term_lt k hk).le
      (sq_nonneg _)) ?_
    rcases hex_pos with ⟨k, hkS, hk_pos⟩
    exact ⟨k, hkS, mul_lt_mul_of_pos_left (hS_term_lt k hkS) hk_pos⟩
  have htotal_eq : ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2 + ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 = 1 := by
    rw [Finset.sum_add_sum_compl, ← isPureStateVec_iff_sum_norm_sq.mp ψ₀.2]
  have hS_le_one : ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2 ≤ 1 := by
    linarith [Finset.sum_nonneg (f := fun k ↦ ‖ψ₀.1 k‖ ^ 2) (s := Sᶜ) fun _ _ ↦ sq_nonneg _]
  have hSc_sum_le : ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 * (4 * Real.sin ((α k - β k) / 2) ^ 2) ≤ 4 * δ := by
    calc
      ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 * (4 * Real.sin ((α k - β k) / 2) ^ 2)
          ≤ ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 * 4 := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (by linarith [Real.sin_sq_le_one ((α k - β k) / 2)])
          (sq_nonneg _)
      _ = 4 * ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 4 * δ := by linarith
  have hsum_split := (Finset.sum_add_sum_compl S
    (fun k ↦ ‖ψ₀.1 k‖ ^ 2 * (4 * Real.sin ((α k - β k) / 2) ^ 2))).symm
  have hS_rhs_le : ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2 * (2 * Real.pi / (n : ℝ)) ^ 2 ≤
      (2 * Real.pi / (n : ℝ)) ^ 2 := by
    rw [← Finset.sum_mul]; nlinarith [sq_nonneg (2 * Real.pi / (n : ℝ))]
  have hdist_sq_lt : dist ψ ψ' ^ 2 < ε ^ 2 := by linarith
  nlinarith [dist_nonneg (x := ψ) (y := ψ'), hε]

/-- Packing number bound on `eigenStateTorus ψ₀` from any coordinate subset `S` carrying
probability at least `1 - δ` and bin count `n` satisfying `(2 * π / n)^2 + 4 * δ ≤ ε^2`. -/
theorem packingNumber_eigenStateTorus_le_pow_of_finset (ψ₀ : PureState d)
    {S : Finset (Fin d)} (hS : S.Nonempty) {δ ε : ℝ}
    (hS_mass : 1 - δ ≤ ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2)
    (hS_pos : 0 < ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2) {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (hbound : (2 * Real.pi / (n : ℝ)) ^ 2 + 4 * δ ≤ ε ^ 2) :
    packingNumber (eigenStateTorus ψ₀) ε ≤ n ^ (S.card - 1) := by
  rcases exists_partition_eigenStateTorus_of_finset hS hS_mass hS_pos hn hε hbound with ⟨f, hf⟩
  have hcard : Fintype.card (↥(S.erase hS.choose) → Fin n) = n ^ (S.card - 1) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      Finset.card_erase_of_mem hS.choose_spec]
  exact (packingNumber_le_of_partition hf).trans_eq hcard

private lemma nonempty_fin_of_pureState (ψ₀ : PureState d) : Nonempty (Fin d) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h1 : ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 2 = 1 := isPureStateVec_iff_sum_norm_sq.mp ψ₀.2
  simp at h1

private lemma eigenStateTorus_univ_partition (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : Type) (_ : Fintype α) (f : PureState d → α),
      Fintype.card α = ⌈2 * Real.pi / ε⌉₊ ^ (d - 1) ∧
      ∀ ψ ∈ eigenStateTorus ψ₀, ∀ ψ' ∈ eigenStateTorus ψ₀, f ψ = f ψ' → dist ψ ψ' < ε := by
  have : Nonempty (Fin d) := nonempty_fin_of_pureState ψ₀
  let n : ℕ := ⌈2 * Real.pi / ε⌉₊
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hbin_nonneg : 0 ≤ 2 * Real.pi / (n : ℝ) := by positivity
  have hbin_le : 2 * Real.pi / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have := (div_le_iff₀ hε).mp (Nat.le_ceil (2 * Real.pi / ε))
    linarith
  have hbound : (2 * Real.pi / (n : ℝ)) ^ 2 + 4 * 0 ≤ ε ^ 2 := by nlinarith
  have hmass : 1 - 0 ≤ ∑ k ∈ (Finset.univ : Finset (Fin d)), ‖ψ₀.1 k‖ ^ 2 := by
    rw [isPureStateVec_iff_sum_norm_sq.mp ψ₀.2]; norm_num
  have hpos : 0 < ∑ k ∈ (Finset.univ : Finset (Fin d)), ‖ψ₀.1 k‖ ^ 2 := by
    rw [isPureStateVec_iff_sum_norm_sq.mp ψ₀.2]; norm_num
  rcases exists_partition_eigenStateTorus_of_finset Finset.univ_nonempty hmass hpos hn_pos hε hbound
    with ⟨f, hf⟩
  refine ⟨↥((Finset.univ : Finset (Fin d)).erase
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty).choose) → Fin n,
    inferInstance, f, ?_, hf⟩
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Finiteness of the packing number on the eigenbasis torus (,
`PRL_appendix.tex:101-173`). -/
theorem bddAbove_packingCardSet_eigenStateTorus (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    BddAbove (packingCardSet (eigenStateTorus ψ₀) ε) := by
  rcases eigenStateTorus_univ_partition ψ₀ hε with ⟨α, _, f, _, hf⟩
  exact bddAbove_packingCardSet_of_partition hf

/-- Ceiling packing-number bound on `eigenStateTorus ψ₀` (,
`PRL_appendix.tex:101-173`): `packingNumber (eigenStateTorus ψ₀) ε ≤ ⌈2 * π / ε⌉₊ ^ (d - 1)`. -/
theorem packingNumber_eigenStateTorus_le_ceil (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    packingNumber (eigenStateTorus ψ₀) ε ≤ ⌈2 * Real.pi / ε⌉₊ ^ (d - 1) := by
  rcases eigenStateTorus_univ_partition ψ₀ hε with ⟨α, _, f, hcard, hf⟩
  exact (packingNumber_le_of_partition hf).trans_eq hcard

/-- Real-valued packing-number bound on `eigenStateTorus ψ₀` (,
`PRL_appendix.tex:101-107`, `170`): for `0 < ε`,
`packingNumber (eigenStateTorus ψ₀) ε ≤ (2 * π / ε + 1) ^ (d - 1)`. -/
theorem packingNumber_eigenStateTorus_le (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤ (2 * Real.pi / ε + 1) ^ (d - 1) := by
  have hceil : (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤
      (⌈2 * Real.pi / ε⌉₊ : ℝ) ^ (d - 1) := by
    exact_mod_cast packingNumber_eigenStateTorus_le_ceil ψ₀ hε
  have hceil_le : (⌈2 * Real.pi / ε⌉₊ : ℝ) ≤ 2 * Real.pi / ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  exact hceil.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le _)

private lemma packingCardSet_stateTorus_eq (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) (ε : ℝ) :
    packingCardSet (stateTorus H hH ψ₀) ε =
      packingCardSet (eigenStateTorus ⟨toEigenbasis H hH ψ₀.1,
        isPureStateVec_toEigenbasis hH ψ₀.2⟩) ε := by
  classical
  let ψ₀' : PureState d := ⟨toEigenbasis H hH ψ₀.1, isPureStateVec_toEigenbasis hH ψ₀.2⟩
  let toPS : PureState d → PureState d :=
    fun ψ ↦ ⟨toEigenbasis H hH ψ.1, isPureStateVec_toEigenbasis hH ψ.2⟩
  let fromPS : PureState d → PureState d :=
    fun ψ ↦ ⟨fromEigenbasis H hH ψ.1, isPureStateVec_fromEigenbasis hH ψ.2⟩
  have hto_inj : Function.Injective toPS := fun ψ φ h ↦ Subtype.ext (by
    have h1 := congrArg (fromEigenbasis H hH) (congrArg Subtype.val h)
    simpa [toPS] using h1)
  have hfrom_inj : Function.Injective fromPS := fun ψ φ h ↦ Subtype.ext (by
    have h1 := congrArg (toEigenbasis H hH) (congrArg Subtype.val h)
    simpa [fromPS] using h1)
  have hdist_to : ∀ ψ φ : PureState d, dist (toPS ψ) (toPS φ) = dist ψ φ := fun ψ φ ↦ by
    rw [PureState.dist_eq, PureState.dist_eq, pureTraceDist_toEigenbasis]
  have hdist_from : ∀ ψ φ : PureState d, dist (fromPS ψ) (fromPS φ) = dist ψ φ := fun ψ φ ↦ by
    rw [PureState.dist_eq, PureState.dist_eq, pureTraceDist_fromEigenbasis]
  ext n
  simp only [mem_packingCardSet]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.image toPS, ⟨fun y hy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩,
      Finset.card_image_of_injective A hto_inj⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨ψ, hψA, rfl⟩
      exact (mem_eigenStateTorus).mpr ((mem_stateTorus).mp (hA.1 hψA))
    · rcases Finset.mem_image.mp hx with ⟨ψ, hψA, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨φ, hφA, rfl⟩
      rw [hdist_to]; exact hA.2 ψ hψA φ hφA (fun h ↦ hxy (congrArg toPS h))
  · rintro ⟨B, hB, rfl⟩
    refine ⟨B.image fromPS, ⟨fun y hy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩,
      Finset.card_image_of_injective B hfrom_inj⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨ψ, hψB, rfl⟩
      exact (mem_stateTorus).mpr (by simpa [fromPS, ψ₀'] using (mem_eigenStateTorus).mp (hB.1 hψB))
    · rcases Finset.mem_image.mp hx with ⟨ψ, hψB, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨φ, hφB, rfl⟩
      rw [hdist_from]; exact hB.2 ψ hψB φ hφB (fun h ↦ hxy (congrArg fromPS h))

/-- Packing number of `stateTorus H hH ψ₀` equals that of the eigenbasis torus
`eigenStateTorus ⟨toEigenbasis H hH ψ₀.1, ...⟩`. -/
theorem packingNumber_stateTorus_eq (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) (ε : ℝ) :
    packingNumber (stateTorus H hH ψ₀) ε =
      packingNumber (eigenStateTorus ⟨toEigenbasis H hH ψ₀.1,
        isPureStateVec_toEigenbasis hH ψ₀.2⟩) ε := by
  rw [packingNumber_def, packingCardSet_stateTorus_eq, ← packingNumber_def]

/-- Finiteness of the packing number on `stateTorus H hH ψ₀` (,
`PRL_appendix.tex:101-173`). -/
theorem bddAbove_packingCardSet_stateTorus (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    BddAbove (packingCardSet (stateTorus H hH ψ₀) ε) := by
  rw [packingCardSet_stateTorus_eq]
  exact bddAbove_packingCardSet_eigenStateTorus _ hε

/-- Ceiling packing-number bound on `stateTorus H hH ψ₀` (,
`PRL_appendix.tex:101-173`): `packingNumber (stateTorus H hH ψ₀) ε ≤ ⌈2 * π / ε⌉₊ ^ (d - 1)`. -/
theorem packingNumber_stateTorus_le_ceil (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    packingNumber (stateTorus H hH ψ₀) ε ≤ ⌈2 * Real.pi / ε⌉₊ ^ (d - 1) := by
  rw [packingNumber_stateTorus_eq]
  exact packingNumber_eigenStateTorus_le_ceil _ hε

/-- Real-valued packing-number bound on `stateTorus H hH ψ₀` (,
`PRL_appendix.tex:101-107`, `170`): for `0 < ε`,
`packingNumber (stateTorus H hH ψ₀) ε ≤ (2 * π / ε + 1) ^ (d - 1)`. -/
theorem packingNumber_stateTorus_le (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    (packingNumber (stateTorus H hH ψ₀) ε : ℝ) ≤ (2 * Real.pi / ε + 1) ^ (d - 1) := by
  rw [packingNumber_stateTorus_eq]
  exact packingNumber_eigenStateTorus_le _ hε

end PackingTorus

/-! ### 3. Theorem 1: Recurrence Time Bounds for Quantum States -/

section RecurrenceBounds

variable {d : ℕ}

/-- Eigenbasis first-recurrence bound (,
, `PRL_main.tex:286-293`): for `0 < ε`,
`recTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε ≤
  exitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε * (2 * π / ε + 1) ^ (d - 1)`. -/
theorem eigen_recTime_le (lam : Fin d → ℝ) (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    recTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε ≤
      exitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε *
        (2 * Real.pi / ε + 1) ^ (d - 1) := by
  have h1 := recTime_le_exitTime_mul_packingNumber (isIsometricFlow_eigenEvolvePureState lam)
    (fun t ↦ eigenEvolvePureState_mem_eigenStateTorus lam t ψ₀)
    (continuous_eigenEvolvePureState lam ψ₀) hε (bddAbove_packingCardSet_eigenStateTorus ψ₀ hε)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (packingNumber_eigenStateTorus_le ψ₀ hε) (exitTime_nonneg _ _ _))

/-- General Hermitian first-recurrence bound (,
, `PRL_main.tex:286-293`): for `0 < ε`,
`recTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
  exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε * (2 * π / ε + 1) ^ (d - 1)`. -/
theorem state_recTime_le (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    recTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
      exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε *
        (2 * Real.pi / ε + 1) ^ (d - 1) := by
  have h1 := recTime_le_exitTime_mul_packingNumber (isIsometricFlow_evolvePureState H hH)
    (fun t ↦ evolvePureState_mem_stateTorus H hH t ψ₀) (continuous_evolvePureState H hH ψ₀) hε
    (bddAbove_packingCardSet_stateTorus H hH ψ₀ hε)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (packingNumber_stateTorus_le H hH ψ₀ hε) (exitTime_nonneg _ _ _))

/-- Existential witness form of  (`PRL_main.tex:286-293`): when
`evolvePureState H hH` has finite exit time at scale `0 < ε`, there exists a return time `t`
strictly after `exitTime` and at most `exitTime * (2 * π / ε + 1) ^ (d - 1)` with
`dist ψ₀ (evolvePureState H hH t ψ₀) < ε`. -/
theorem exists_state_recurrence_le (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε)
    (hfin : HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε) :
    ∃ t : ℝ,
      exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε < t ∧
      t ≤ exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε *
        (2 * Real.pi / ε + 1) ^ (d - 1) ∧
      dist ψ₀ (evolvePureState H hH t ψ₀) < ε := by
  rcases exists_recurrence_le_exitTime_mul_packingNumber (isIsometricFlow_evolvePureState H hH)
    (fun t ↦ evolvePureState_mem_stateTorus H hH t ψ₀) (continuous_evolvePureState H hH ψ₀) hε
    (bddAbove_packingCardSet_stateTorus H hH ψ₀ hε) hfin with ⟨t, ht_gt, ht_le, ht_dist⟩
  exact ⟨t, ht_gt, ht_le.trans (mul_le_mul_of_nonneg_left
    (packingNumber_stateTorus_le H hH ψ₀ hε) (exitTime_nonneg _ _ _)), ht_dist⟩

/-- `k`-th recurrence time bound (,
`PRL_main.tex:292`): for `0 < ε` and finite `(2 * ε)`-exit time,
`kthRecTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε k ≤
  (k : ℝ) * exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ (2 * ε) * (4 * π / ε + 1) ^ (d - 1)`. -/
theorem state_kthRecTime_le (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε)
    (hfin : HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ (2 * ε)) (k : ℕ) :
    kthRecTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε k ≤
      (k : ℝ) * exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ (2 * ε) *
        (4 * Real.pi / ε + 1) ^ (d - 1) := by
  have h1 := kthRecTime_le_mul_exitTime_two_mul_packingNumber (isIsometricFlow_evolvePureState H hH)
    (fun t ↦ evolvePureState_mem_stateTorus H hH t ψ₀) (continuous_evolvePureState H hH ψ₀) hε
    (bddAbove_packingCardSet_stateTorus H hH ψ₀ (half_pos hε)) hfin k
  have h2 : (packingNumber (stateTorus H hH ψ₀) (ε / 2) : ℝ) ≤
      (4 * Real.pi / ε + 1) ^ (d - 1) := by
    have hpack := packingNumber_stateTorus_le H hH ψ₀ (half_pos hε)
    rwa [show 2 * Real.pi / (ε / 2) + 1 = 4 * Real.pi / ε + 1 by ring] at hpack
  exact h1.trans (mul_le_mul_of_nonneg_left h2
    (mul_nonneg (Nat.cast_nonneg k) (exitTime_nonneg _ _ _)))

end RecurrenceBounds

end Papers.arxiv_2601_10409

end
