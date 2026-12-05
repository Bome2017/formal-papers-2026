module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.QuantumOracle

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Projections, Grover Iterate, and Deterministic Amplitude Amplification

This module establishes the Grover reflection machinery and **Lemma 2.6** (`lem: deterministic
amplitude amplification`) of Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"*
(`arXiv:2608.00741`), unconditionally under standard Lean axioms:

- Orthogonal projections (`IsOrthogonalProj`, `predProj`), reflections (`projRefl`, `stateRefl`),
  and the Grover iterate (`groverIterate`) together with its exact 2D rotation formula
  (`groverIterate_pow_rotation`).
- **Lemma 2.6** (`deterministic_amplitude_amplification`): exact preparation of `|ψ₀⟩` from
  `U |s₀⟩ = √a |ψ₀⟩ + √(1 - a) |ψ₁⟩` for known `a ∈ (0, 1]` using
  `2 * daaSteps a + 1 = Θ(1 / √a)` calls (`1 / √a ≤ queries ≤ 4 / √a`) to `U` and `U†`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum

/-- Helper: `inner ℂ v v = 1` for any unit vector `v`. -/
theorem inner_self_eq_one_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : E} (hv : ‖v‖ = 1) : inner ℂ v v = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [hv] at h
  simpa using h

/-- Helper: `prodState 0 φ = 0`. -/
theorem prodState_zero_left {ι κ : Type*} (φ : EuclideanSpace ℂ κ) :
    prodState (0 : EuclideanSpace ℂ ι) φ = 0 := by
  ext p; simp [prodState_apply]

/-! ### Orthogonal Projections, Reflections, and the Grover Iterate -/

/-- An orthogonal projection operator on `EuclideanSpace ℂ S` is a self-adjoint idempotent
continuous linear map. -/
def IsOrthogonalProj {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) : Prop :=
  (∀ v, P (P v) = P v) ∧ (∀ u v, inner ℂ (P u) v = inner ℂ u (P v))

/-- Idempotence of an orthogonal projection. -/
theorem isOrthogonalProj_idem {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) : P (P v) = P v :=
  hP.1 v

/-- Self-adjointness of an orthogonal projection. -/
theorem isOrthogonalProj_selfAdj {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    (u v : EuclideanSpace ℂ S) : inner ℂ (P u) v = inner ℂ u (P v) :=
  hP.2 u v

/-- Computational-basis orthogonal projection onto `{s : S | p s = true}`. -/
noncomputable def predProj {S : Type*} [Fintype S] (p : S → Bool) :
    EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun s ↦ if p s then v.ofLp s else 0
      map_add' := fun u v ↦ by
        ext s; by_cases h : p s = true <;> simp [h]
      map_smul' := fun c v ↦ by
        ext s; by_cases h : p s = true <;> simp [h] }

/-- Coordinate formula for `predProj`. -/
@[simp]
theorem predProj_apply {S : Type*} [Fintype S] (p : S → Bool)
    (v : EuclideanSpace ℂ S) (s : S) :
    (predProj p v).ofLp s = if p s then v.ofLp s else 0 := by
  rfl

/-- `predProj p` is an orthogonal projection. -/
theorem isOrthogonalProj_predProj {S : Type*} [Fintype S] (p : S → Bool) :
    IsOrthogonalProj (predProj p) := by
  refine ⟨fun v ↦ ?_, fun u v ↦ ?_⟩
  · ext s; by_cases h : p s = true <;> simp [h]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ s : S, v.ofLp s * star (if p s then u.ofLp s else 0) =
      ∑ s : S, (if p s then v.ofLp s else 0) * star (u.ofLp s)
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : p s = true <;> simp [h]

/-- Pythagoras identity for an orthogonal projection: `‖P v‖² + ‖v - P v‖² = ‖v‖²`. -/
theorem norm_sq_proj_add_compl {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) :
    ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 = ‖v‖ ^ 2 := by
  have horth : inner ℂ (P v) (v - P v) = 0 := by
    rw [inner_sub_right, ← hP.2 (P v) v, hP.1 v, sub_self]
  have hsum : P v + (v - P v) = v := add_sub_cancel _ _
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P v) (v - P v) horth
  rw [hsum] at h
  linarith [sq ‖v‖, sq ‖P v‖, sq ‖v - P v‖]

/-- Unitary reflection `I - 2 P` about the orthogonal complement of `im P`:
maps `v ∈ im P` to `-v` and `v ∈ ker P` to `v`. -/
noncomputable def projRefl {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S where
  toFun v := v - (2 : ℂ) • P v
  map_add' u v := by simp only [map_add, smul_add]; abel
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply, smul_sub, smul_comm c (2 : ℂ)]
  invFun v := v - (2 : ℂ) • P v
  left_inv v := by
    simp only [map_sub, map_smul, hP.1 v, smul_sub, smul_smul]
    module
  right_inv v := by
    simp only [map_sub, map_smul, hP.1 v, smul_sub, smul_smul]
    module
  norm_map' v := by
    change ‖v - (2 : ℂ) • P v‖ = ‖v‖
    have horth : inner ℂ (-P v) (v - P v) = 0 := by
      rw [inner_neg_left, inner_sub_right, ← hP.2 (P v) v, hP.1 v, sub_self, neg_zero]
    have hsplit : v - (2 : ℂ) • P v = (-P v) + (v - P v) := by module
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (-P v) (v - P v) horth
    rw [← hsplit, norm_neg] at h1
    have h2 := norm_sq_proj_add_compl hP v
    have hsq : ‖v - (2 : ℂ) • P v‖ ^ 2 = ‖v‖ ^ 2 := by
      linarith [sq ‖v - (2 : ℂ) • P v‖, sq ‖P v‖, sq ‖v - P v‖]
    nlinarith [norm_nonneg (v - (2 : ℂ) • P v), norm_nonneg v]

/-- Coordinate formula for `projRefl`. -/
@[simp]
theorem projRefl_apply {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) :
    projRefl P hP v = v - (2 : ℂ) • P v := by
  rfl

/-- `projRefl P hP` negates vectors fixed by `P`. -/
theorem projRefl_of_fixed {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    {v : EuclideanSpace ℂ S} (hv : P v = v) :
    projRefl P hP v = -v := by
  simp only [projRefl_apply, hv]; module

/-- `projRefl P hP` fixes vectors in `ker P`. -/
theorem projRefl_of_zero {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P)
    {v : EuclideanSpace ℂ S} (hv : P v = 0) :
    projRefl P hP v = v := by
  simp only [projRefl_apply, hv, smul_zero, sub_zero]

/-- Unitary reflection `2 |u⟩⟨u| - I` fixing `u` and negating `u⊥`. -/
noncomputable def stateRefl {S : Type*} [Fintype S]
    (u : EuclideanSpace ℂ S) (hu : ‖u‖ = 1) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S where
  toFun v := -(householderRefl u hu v)
  map_add' x y := by rw [map_add, neg_add]
  map_smul' c x := by simp only [map_smul, RingHom.id_apply, smul_neg]
  invFun v := -(householderRefl u hu v)
  left_inv x := by
    simp only [map_neg, neg_neg]
    have hs := congrArg (fun f ↦ f (householderRefl u hu x)) (householderRefl_symm u hu)
    simpa using hs.symm
  right_inv x := by
    simp only [map_neg, neg_neg]
    have hs := congrArg (fun f ↦ f (householderRefl u hu x)) (householderRefl_symm u hu)
    simpa using hs.symm
  norm_map' x := by
    change ‖-(householderRefl u hu x)‖ = ‖x‖
    rw [norm_neg, LinearIsometryEquiv.norm_map]

/-- Formula for `stateRefl u hu v = 2 ⟨u, v⟩ u - v`. -/
theorem stateRefl_apply {S : Type*} [Fintype S]
    (u : EuclideanSpace ℂ S) (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ S) :
    stateRefl u hu v = (2 : ℂ) • (inner ℂ u v • u) - v := by
  change -(householderRefl u hu v) = _
  rw [householderRefl_apply, smul_smul]
  abel

/-- The Grover iterate `Q = U S_0 U† S_P` associated with unitary `U`, initial state `s₀`, and
orthogonal projection `P`. -/
noncomputable def groverIterate {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S :=
  (projRefl P hP).trans
    (U.symm.trans ((stateRefl (ket s₀) (norm_ket s₀)).trans U))

/-- Explicit reflection formula `Q v = 2 ⟨U|s₀⟩, S_P v⟩ U|s₀⟩ - S_P v`. -/
theorem groverIterate_apply {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) :
    groverIterate U s₀ P hP v =
      (2 : ℂ) • (inner ℂ (U (ket s₀)) (projRefl P hP v) • U (ket s₀)) - projRefl P hP v := by
  simp only [groverIterate, LinearIsometryEquiv.trans_apply, stateRefl_apply, map_sub, map_smul,
    U.apply_symm_apply]
  have hinner : inner ℂ (ket s₀) (U.symm (projRefl P hP v)) =
      inner ℂ (U (ket s₀)) (projRefl P hP v) := by
    rw [← U.inner_map_map (ket s₀) (U.symm (projRefl P hP v)), U.apply_symm_apply]
  rw [hinner]

/-- Definition-unfolding equation for `groverIterate` as a composition of unitaries. -/
theorem groverIterate_eq_comp {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (v : EuclideanSpace ℂ S) :
    groverIterate U s₀ P hP v =
      U (stateRefl (ket s₀) (norm_ket s₀) (U.symm (projRefl P hP v))) := by
  rfl

/-- Action of the Grover iterate on any angle `α` in the 2D subspace `span{ψ₀, ψ₁}`. -/
theorem groverIterate_rotation {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    {ψ₀ ψ₁ : EuclideanSpace ℂ S} (h0 : ‖ψ₀‖ = 1) (h1 : ‖ψ₁‖ = 1)
    (hP0 : P ψ₀ = ψ₀) (hP1 : P ψ₁ = 0) {θ : ℝ}
    (hU : U (ket s₀) = (Real.sin θ : ℂ) • ψ₀ + (Real.cos θ : ℂ) • ψ₁) (α : ℝ) :
    groverIterate U s₀ P hP ((Real.sin α : ℂ) • ψ₀ + (Real.cos α : ℂ) • ψ₁) =
      (Real.sin (α + 2 * θ) : ℂ) • ψ₀ + (Real.cos (α + 2 * θ) : ℂ) • ψ₁ := by
  have horth : inner ℂ ψ₀ ψ₁ = 0 := by
    rw [← hP0, hP.2, hP1, inner_zero_right]
  have horth' : inner ℂ ψ₁ ψ₀ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hi0 : inner ℂ ψ₀ ψ₀ = 1 := inner_self_eq_one_of_unit h0
  have hi1 : inner ℂ ψ₁ ψ₁ = 1 := inner_self_eq_one_of_unit h1
  have hSP : projRefl P hP ((Real.sin α : ℂ) • ψ₀ + (Real.cos α : ℂ) • ψ₁) =
      (-(Real.sin α : ℂ)) • ψ₀ + (Real.cos α : ℂ) • ψ₁ := by
    rw [map_add, map_smul, map_smul, projRefl_of_fixed hP hP0, projRefl_of_zero hP hP1,
      smul_neg, neg_smul]
  have hinner : inner ℂ (U (ket s₀))
      (projRefl P hP ((Real.sin α : ℂ) • ψ₀ + (Real.cos α : ℂ) • ψ₁)) =
      (Real.cos (θ + α) : ℂ) := by
    rw [hU, hSP, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hi0, hi1, horth, horth']
    simp only [Complex.conj_ofReal, mul_zero, mul_one, add_zero, zero_add, Real.cos_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [groverIterate_apply, hinner, hU, hSP]
  have hsin : Real.sin (α + 2 * θ) = 2 * Real.cos (θ + α) * Real.sin θ + Real.sin α := by
    have h1' : α + 2 * θ = (θ + α) + θ := by ring
    have h2' : α = (θ + α) - θ := by ring
    have hs1 : Real.sin (α + 2 * θ) =
        Real.sin (θ + α) * Real.cos θ + Real.cos (θ + α) * Real.sin θ := by
      rw [h1', Real.sin_add]
    have hs2 : Real.sin α =
        Real.sin (θ + α) * Real.cos θ - Real.cos (θ + α) * Real.sin θ := by
      conv_lhs => rw [h2', Real.sin_sub]
    linarith
  have hcos : Real.cos (α + 2 * θ) = 2 * Real.cos (θ + α) * Real.cos θ - Real.cos α := by
    have h1' : α + 2 * θ = (θ + α) + θ := by ring
    have h2' : α = (θ + α) - θ := by ring
    have hc1 : Real.cos (α + 2 * θ) =
        Real.cos (θ + α) * Real.cos θ - Real.sin (θ + α) * Real.sin θ := by
      rw [h1', Real.cos_add]
    have hc2 : Real.cos α =
        Real.cos (θ + α) * Real.cos θ + Real.sin (θ + α) * Real.sin θ := by
      conv_lhs => rw [h2', Real.cos_sub]
    linarith
  rw [hsin, hcos]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  module

/-- Exact formula for `k` iterations of the Grover iterate on `span{ψ₀, ψ₁}`. -/
theorem groverIterate_pow_rotation {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    {ψ₀ ψ₁ : EuclideanSpace ℂ S} (h0 : ‖ψ₀‖ = 1) (h1 : ‖ψ₁‖ = 1)
    (hP0 : P ψ₀ = ψ₀) (hP1 : P ψ₁ = 0) {θ : ℝ}
    (hU : U (ket s₀) = (Real.sin θ : ℂ) • ψ₀ + (Real.cos θ : ℂ) • ψ₁) (k : ℕ) (α : ℝ) :
    (groverIterate U s₀ P hP)^[k] ((Real.sin α : ℂ) • ψ₀ + (Real.cos α : ℂ) • ψ₁) =
      (Real.sin (α + 2 * k * θ) : ℂ) • ψ₀ + (Real.cos (α + 2 * k * θ) : ℂ) • ψ₁ := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, groverIterate_rotation U s₀ P hP h0 h1 hP0 hP1 hU α,
      ih (α + 2 * θ)]
    have hangle : α + 2 * θ + 2 * (k : ℝ) * θ = α + 2 * ((k + 1 : ℕ) : ℝ) * θ := by
      push_cast; ring
    rw [hangle]

/-! ### Lemma 2.6: Deterministic Quantum Amplitude Amplification -/

/-- Number of Grover iterations `k = ⌈π / (4 arcsin √a) - 1/2⌉` for deterministic amplitude
amplification from known success probability `a ∈ (0, 1]`. -/
noncomputable def daaSteps (a : ℝ) : ℕ :=
  Nat.ceil (Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2)

/-- Target rotated angle `θ̃ = π / (2 (2k + 1))` achieving `sin((2k + 1) θ̃) = 1`. -/
noncomputable def daaAngle (a : ℝ) : ℝ :=
  Real.pi / (2 * (2 * (daaSteps a : ℝ) + 1))

/-- Elementary bounds `x ≤ arcsin x ≤ (π / 2) x` on `[0, 1]`. -/
private theorem le_arcsin_and_arcsin_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ Real.arcsin x ∧ Real.arcsin x ≤ (Real.pi / 2) * x := by
  have hθ0 : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx0
  have hθ1 : Real.arcsin x ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
  have hsin : Real.sin (Real.arcsin x) = x := Real.sin_arcsin (by linarith) hx1
  constructor
  · conv_lhs => rw [← hsin]
    exact Real.sin_le hθ0
  · have hmul := Real.mul_le_sin hθ0 hθ1
    rw [hsin] at hmul
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul' : Real.arcsin x * (2 / Real.pi) ≤ x := by linarith
    have hle := mul_le_mul_of_nonneg_left hmul' (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    calc Real.arcsin x
        = (Real.pi / 2) * (Real.arcsin x * (2 / Real.pi)) := by field_simp
      _ ≤ (Real.pi / 2) * x := hle

/-- The tuned angle satisfies `0 < daaAngle a ≤ arcsin √a ≤ π / 2` and
`sin²(daaAngle a) ≤ a`. -/
theorem daaAngle_le_arcsin {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    0 < daaAngle a ∧ daaAngle a ≤ Real.arcsin (Real.sqrt a) ∧
      (Real.sin (daaAngle a)) ^ 2 ≤ a := by
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hs1 : Real.sqrt a ≤ 1 := by rw [Real.sqrt_le_one]; exact ha1
  have hθ_pos : 0 < Real.arcsin (Real.sqrt a) := Real.arcsin_pos.mpr hs0
  have hθ_le : Real.arcsin (Real.sqrt a) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hceil : Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2 ≤ (daaSteps a : ℝ) :=
    Nat.le_ceil _
  have h2k : Real.pi / (2 * Real.arcsin (Real.sqrt a)) ≤ 2 * (daaSteps a : ℝ) + 1 := by
    have h4 : Real.pi / (4 * Real.arcsin (Real.sqrt a)) =
        (1 / 2) * (Real.pi / (2 * Real.arcsin (Real.sqrt a))) := by ring
    linarith
  have hdenom : 0 < 2 * (daaSteps a : ℝ) + 1 := by positivity
  have hpos : 0 < daaAngle a := by unfold daaAngle; positivity
  have hle : daaAngle a ≤ Real.arcsin (Real.sqrt a) := by
    unfold daaAngle
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * (daaSteps a : ℝ) + 1))]
    have hmul := mul_le_mul_of_nonneg_left h2k (show (0 : ℝ) ≤ 2 * Real.arcsin (Real.sqrt a) by
      positivity)
    have hsimp : 2 * Real.arcsin (Real.sqrt a) * (Real.pi / (2 * Real.arcsin (Real.sqrt a))) =
        Real.pi := by field_simp
    linarith
  have hsin_le : Real.sin (daaAngle a) ≤ Real.sqrt a := by
    have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_le hle
    rwa [Real.sin_arcsin (by linarith) hs1] at hm
  have hsin_nn : 0 ≤ Real.sin (daaAngle a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith)
  have hsq : (Real.sin (daaAngle a)) ^ 2 ≤ a := by
    calc (Real.sin (daaAngle a)) ^ 2
        ≤ (Real.sqrt a) ^ 2 := sq_le_sq' (by linarith) hsin_le
      _ = a := Real.sq_sqrt ha0.le
  exact ⟨hpos, hle, hsq⟩

/-- Query count of deterministic amplitude amplification is `Θ(1 / √a)`:
`1 / √a ≤ 2 * daaSteps a + 1 ≤ 4 / √a` for every `a ∈ (0, 1]`. -/
theorem daaQueries_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    1 / Real.sqrt a ≤ (2 * daaSteps a + 1 : ℕ) ∧
      ((2 * daaSteps a + 1 : ℕ) : ℝ) ≤ 4 / Real.sqrt a := by
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hs1 : Real.sqrt a ≤ 1 := by rw [Real.sqrt_le_one]; exact ha1
  obtain ⟨hlo, hhi⟩ := le_arcsin_and_arcsin_le hs0.le hs1
  have hθ_pos : 0 < Real.arcsin (Real.sqrt a) := lt_of_lt_of_le hs0 hlo
  have hceil_lo : Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2 ≤ (daaSteps a : ℝ) :=
    Nat.le_ceil _
  push_cast
  constructor
  · have h1 : Real.pi / (2 * Real.arcsin (Real.sqrt a)) ≤ 2 * (daaSteps a : ℝ) + 1 := by
      have h4 : Real.pi / (4 * Real.arcsin (Real.sqrt a)) =
          (1 / 2) * (Real.pi / (2 * Real.arcsin (Real.sqrt a))) := by ring
      linarith
    have h2 : 1 / Real.sqrt a ≤ Real.pi / (2 * Real.arcsin (Real.sqrt a)) := by
      rw [div_le_div_iff₀ hs0 (by positivity)]
      linarith
    exact h2.trans h1
  · by_cases hneg : Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2 ≤ 0
    · have hk0 : daaSteps a = 0 := Nat.ceil_eq_zero.mpr hneg
      rw [hk0]; simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [le_div_iff₀ hs0]; linarith
    · push Not at hneg
      have hceil_hi : (daaSteps a : ℝ) < Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2 + 1 :=
        Nat.ceil_lt_add_one hneg.le
      have h1 : 2 * (daaSteps a : ℝ) + 1 ≤ Real.pi / (2 * Real.arcsin (Real.sqrt a)) + 2 := by
        have h4 : Real.pi / (4 * Real.arcsin (Real.sqrt a)) =
            (1 / 2) * (Real.pi / (2 * Real.arcsin (Real.sqrt a))) := by ring
        linarith
      have h2 : Real.pi / (2 * Real.arcsin (Real.sqrt a)) ≤ Real.pi / (2 * Real.sqrt a) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h3 : Real.pi / (2 * Real.sqrt a) + 2 ≤ 4 / Real.sqrt a := by
        rw [show Real.pi / (2 * Real.sqrt a) + 2 = (Real.pi / 2 + 2 * Real.sqrt a) / Real.sqrt a
          by field_simp]
        rw [div_le_div_iff₀ hs0 hs0]
        nlinarith
      linarith

/-- Helper: raw action of `projAncRot` on `S × Bool`. -/
private noncomputable def projAncRotFun {S : Type*}
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (r s : ℝ)
    (φ : EuclideanSpace ℂ (S × Bool)) : EuclideanSpace ℂ (S × Bool) :=
  let f : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, false)
  let t : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, true)
  WithLp.toLp 2 fun p ↦
    if p.2 then ((t - P t) + (s : ℂ) • P f + (r : ℂ) • P t).ofLp p.1
    else ((f - P f) + (r : ℂ) • P f - (s : ℂ) • P t).ofLp p.1

private theorem projAncRotFun_comp {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) (φ : EuclideanSpace ℂ (S × Bool)) :
    projAncRotFun P r (-s) (projAncRotFun P r s φ) = φ := by
  let f : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, false)
  let t : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, true)
  set f1 : EuclideanSpace ℂ S := (f - P f) + (r : ℂ) • P f - (s : ℂ) • P t
  set t1 : EuclideanSpace ℂ S := (t - P t) + (s : ℂ) • P f + (r : ℂ) • P t
  have hsf1 : (WithLp.toLp 2 fun x : S ↦ (projAncRotFun P r s φ).ofLp (x, false)) = f1 := by
    ext x; rfl
  have hst1 : (WithLp.toLp 2 fun x : S ↦ (projAncRotFun P r s φ).ofLp (x, true)) = t1 := by
    ext x; rfl
  have hPf1 : P f1 = (r : ℂ) • P f - (s : ℂ) • P t := by
    simp only [f1, map_sub, map_add, map_smul, hP.1, sub_self, zero_add]
  have hPt1 : P t1 = (s : ℂ) • P f + (r : ℂ) • P t := by
    simp only [t1, map_sub, map_add, map_smul, hP.1, sub_self, zero_add]
  have hrsC : (r : ℂ) * (r : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hrs
    simpa [sq] using this
  have hres_f : (f1 - P f1) + (r : ℂ) • P f1 - ((-s : ℝ) : ℂ) • P t1 = f := by
    have hcomb : (f1 - P f1) + (r : ℂ) • P f1 - ((-s : ℝ) : ℂ) • P t1 =
        (f - P f) + ((r : ℂ) * (r : ℂ) + (s : ℂ) * (s : ℂ)) • P f := by
      rw [hPf1, hPt1]
      simp only [f1, Complex.ofReal_neg, smul_sub, smul_add, smul_smul, add_smul]
      module
    rw [hcomb, hrsC, one_smul, sub_add_cancel]
  have hres_t : (t1 - P t1) + ((-s : ℝ) : ℂ) • P f1 + (r : ℂ) • P t1 = t := by
    have hcomb : (t1 - P t1) + ((-s : ℝ) : ℂ) • P f1 + (r : ℂ) • P t1 =
        (t - P t) + ((r : ℂ) * (r : ℂ) + (s : ℂ) * (s : ℂ)) • P t := by
      rw [hPf1, hPt1]
      simp only [t1, Complex.ofReal_neg, smul_sub, smul_add, smul_smul, add_smul]
      module
    rw [hcomb, hrsC, one_smul, sub_add_cancel]
  ext ⟨x, b⟩
  cases b
  · change (((WithLp.toLp 2 fun y ↦ (projAncRotFun P r s φ).ofLp (y, false)) -
        P (WithLp.toLp 2 fun y ↦ (projAncRotFun P r s φ).ofLp (y, false))) +
        (r : ℂ) • P (WithLp.toLp 2 fun y ↦ (projAncRotFun P r s φ).ofLp (y, false)) -
        ((-s : ℝ) : ℂ) • P (WithLp.toLp 2 fun y ↦ (projAncRotFun P r s φ).ofLp (y, true))).ofLp x =
      f.ofLp x
    rw [hsf1, hst1, hres_f]
  · change (((WithLp.toLp 2 fun y ↦ (projAncRotFun P r s φ).ofLp (y, true)) -
        P (WithLp.toLp 2 fun y ↦ (projAncRotFun P r s φ).ofLp (y, true))) +
        ((-s : ℝ) : ℂ) • P (WithLp.toLp 2 fun y ↦ (projAncRotFun P r s φ).ofLp (y, false)) +
        (r : ℂ) • P (WithLp.toLp 2 fun y ↦ (projAncRotFun P r s φ).ofLp (y, true))).ofLp x =
      t.ofLp x
    rw [hsf1, hst1, hres_t]

/-- Ancilla-rotation unitary on `S × Bool`: applies the 2D rotation `(r, -s; s, r)` on `Bool`
conditioned on the subspace `im P`, and the identity on `ker P`. -/
noncomputable def projAncRot {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℂ (S × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Bool) where
  toFun := projAncRotFun P r s
  map_add' φ ψ := by
    let fφ : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, false)
    let tφ : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, true)
    let fψ : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ ψ.ofLp (x, false)
    let tψ : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ ψ.ofLp (x, true)
    ext ⟨x, b⟩
    cases b
    · change ((fφ + fψ - P (fφ + fψ)) + (r : ℂ) • P (fφ + fψ) - (s : ℂ) • P (tφ + tψ)).ofLp x =
        (((fφ - P fφ) + (r : ℂ) • P fφ - (s : ℂ) • P tφ) +
          ((fψ - P fψ) + (r : ℂ) • P fψ - (s : ℂ) • P tψ)).ofLp x
      simp only [map_add, smul_add]
      abel_nf
    · change ((tφ + tψ - P (tφ + tψ)) + (s : ℂ) • P (fφ + fψ) + (r : ℂ) • P (tφ + tψ)).ofLp x =
        (((tφ - P tφ) + (s : ℂ) • P fφ + (r : ℂ) • P tφ) +
          ((tψ - P tψ) + (s : ℂ) • P fψ + (r : ℂ) • P tψ)).ofLp x
      simp only [map_add, smul_add]
      abel_nf
  map_smul' c φ := by
    let f : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, false)
    let t : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, true)
    ext ⟨x, b⟩
    cases b
    · change ((c • f - P (c • f)) + (r : ℂ) • P (c • f) - (s : ℂ) • P (c • t)).ofLp x =
        (c • ((f - P f) + (r : ℂ) • P f - (s : ℂ) • P t)).ofLp x
      simp only [map_smul, smul_sub, smul_add, smul_comm c (r : ℂ), smul_comm c (s : ℂ)]
    · change ((c • t - P (c • t)) + (s : ℂ) • P (c • f) + (r : ℂ) • P (c • t)).ofLp x =
        (c • ((t - P t) + (s : ℂ) • P f + (r : ℂ) • P t)).ofLp x
      simp only [map_smul, smul_sub, smul_add, smul_comm c (r : ℂ), smul_comm c (s : ℂ)]
  invFun := projAncRotFun P r (-s)
  left_inv := projAncRotFun_comp P hP r s hrs
  right_inv φ := by
    have hrs' : r ^ 2 + (-s) ^ 2 = 1 := by linarith
    simpa [neg_neg] using projAncRotFun_comp P hP r (-s) hrs' φ
  norm_map' φ := by
    change ‖projAncRotFun P r s φ‖ = ‖φ‖
    let f : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, false)
    let t : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, true)
    have hnorm_act : ‖projAncRotFun P r s φ‖ ^ 2 =
        ‖(f - P f) + ((r : ℂ) • P f - (s : ℂ) • P t)‖ ^ 2 +
          ‖(t - P t) + ((s : ℂ) • P f + (r : ℂ) • P t)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Finset.sum_add_distrib]
      have h1 : ∀ x : S, (projAncRotFun P r s φ).ofLp (x, false) =
          ((f - P f) + ((r : ℂ) • P f - (s : ℂ) • P t)).ofLp x := fun x ↦ by
        change ((f - P f) + (r : ℂ) • P f - (s : ℂ) • P t).ofLp x = _
        abel_nf
      have h2 : ∀ x : S, (projAncRotFun P r s φ).ofLp (x, true) =
          ((t - P t) + ((s : ℂ) • P f + (r : ℂ) • P t)).ofLp x := fun x ↦ by
        change ((t - P t) + (s : ℂ) • P f + (r : ℂ) • P t).ofLp x = _
        abel_nf
      simp_rw [h1, h2]
      ring
    have hnorm_φ : ‖φ‖ ^ 2 = ‖f‖ ^ 2 + ‖t‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Finset.sum_add_distrib]
      ring
    have horth_f : inner ℂ (f - P f) ((r : ℂ) • P f - (s : ℂ) • P t) = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, ← hP.2, ← hP.2]
      have : P (f - P f) = 0 := by rw [map_sub, hP.1, sub_self]
      simp [this]
    have horth_t : inner ℂ (t - P t) ((s : ℂ) • P f + (r : ℂ) • P t) = 0 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, ← hP.2, ← hP.2]
      have : P (t - P t) = 0 := by rw [map_sub, hP.1, sub_self]
      simp [this]
    have h1 : ‖(f - P f) + ((r : ℂ) • P f - (s : ℂ) • P t)‖ ^ 2 =
        ‖f - P f‖ ^ 2 + ‖(r : ℂ) • P f - (s : ℂ) • P t‖ ^ 2 := by
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_f
      linarith [sq ‖(f - P f) + ((r : ℂ) • P f - (s : ℂ) • P t)‖, sq ‖f - P f‖,
        sq ‖(r : ℂ) • P f - (s : ℂ) • P t‖]
    have h2 : ‖(t - P t) + ((s : ℂ) • P f + (r : ℂ) • P t)‖ ^ 2 =
        ‖t - P t‖ ^ 2 + ‖(s : ℂ) • P f + (r : ℂ) • P t‖ ^ 2 := by
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_t
      linarith [sq ‖(t - P t) + ((s : ℂ) • P f + (r : ℂ) • P t)‖, sq ‖t - P t‖,
        sq ‖(s : ℂ) • P f + (r : ℂ) • P t‖]
    have hrot : ‖(r : ℂ) • P f - (s : ℂ) • P t‖ ^ 2 + ‖(s : ℂ) • P f + (r : ℂ) • P t‖ ^ 2 =
        ‖P f‖ ^ 2 + ‖P t‖ ^ 2 := by
      have ha := norm_sub_sq (𝕜 := ℂ) ((r : ℂ) • P f) ((s : ℂ) • P t)
      have hb := norm_add_sq (𝕜 := ℂ) ((s : ℂ) • P f) ((r : ℂ) • P t)
      have hre1 : RCLike.re (inner ℂ ((r : ℂ) • P f) ((s : ℂ) • P t)) =
          r * s * RCLike.re (inner ℂ (P f) (P t)) := by
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        simp only [RCLike.re_to_complex, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre2 : RCLike.re (inner ℂ ((s : ℂ) • P f) ((r : ℂ) • P t)) =
          r * s * RCLike.re (inner ℂ (P f) (P t)) := by
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        simp only [RCLike.re_to_complex, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at ha hb
      rw [hre1] at ha
      rw [hre2] at hb
      calc ‖(r : ℂ) • P f - (s : ℂ) • P t‖ ^ 2 + ‖(s : ℂ) • P f + (r : ℂ) • P t‖ ^ 2
          = (r ^ 2 + s ^ 2) * (‖P f‖ ^ 2 + ‖P t‖ ^ 2) := by
            rw [ha, hb]; ring
        _ = ‖P f‖ ^ 2 + ‖P t‖ ^ 2 := by rw [hrs, one_mul]
    have hsq : ‖projAncRotFun P r s φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [hnorm_act, hnorm_φ, h1, h2]
      linarith [norm_sq_proj_add_compl hP f, norm_sq_proj_add_compl hP t]
    nlinarith [norm_nonneg (projAncRotFun P r s φ), norm_nonneg φ]

/-- Action of `projAncRot` on `prodState v (ket false)`. -/
theorem projAncRot_prodState_false {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) (v : EuclideanSpace ℂ S) :
    projAncRot P hP r s hrs (prodState v (ket false)) =
      prodState ((v - P v) + (r : ℂ) • P v) (ket false) +
        prodState ((s : ℂ) • P v) (ket true) := by
  ext ⟨x, b⟩
  have hsf : (WithLp.toLp 2 fun y : S ↦ (prodState v (ket false)).ofLp (y, false)) = v := by
    ext y; simp [prodState_apply, ket_apply]
  have hst : (WithLp.toLp 2 fun y : S ↦ (prodState v (ket false)).ofLp (y, true)) = 0 := by
    ext y; simp [prodState_apply, ket_apply]
  cases b
  · change (((WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, false)) -
        P (WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, false))) +
        (r : ℂ) • P (WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, false)) -
        (s : ℂ) • P (WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, true))).ofLp x = _
    rw [hsf, hst]
    simp [prodState_apply, ket_apply]
  · change (((WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, true)) -
        P (WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, true))) +
        (s : ℂ) • P (WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, false)) +
        (r : ℂ) • P (WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, true))).ofLp x = _
    rw [hsf, hst]
    simp [prodState_apply, ket_apply]

/-- Orthogonal projection `P ⊗ |false⟩⟨false|` on `S × Bool`. -/
noncomputable def projWithAncFalse {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) :
    EuclideanSpace ℂ (S × Bool) →L[ℂ] EuclideanSpace ℂ (S × Bool) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦
        let f : EuclideanSpace ℂ S := WithLp.toLp 2 fun x ↦ φ.ofLp (x, false)
        WithLp.toLp 2 fun p ↦ if p.2 then 0 else (P f).ofLp p.1
      map_add' := fun φ ψ ↦ by
        ext ⟨x, b⟩
        cases b
        · change (P (WithLp.toLp 2 fun y ↦ (φ + ψ).ofLp (y, false))).ofLp x =
            (P (WithLp.toLp 2 fun y ↦ φ.ofLp (y, false))).ofLp x +
              (P (WithLp.toLp 2 fun y ↦ ψ.ofLp (y, false))).ofLp x
          have h : (WithLp.toLp 2 fun y ↦ (φ + ψ).ofLp (y, false)) =
              (WithLp.toLp 2 fun y ↦ φ.ofLp (y, false)) +
                (WithLp.toLp 2 fun y ↦ ψ.ofLp (y, false)) := rfl
          rw [h, map_add]; rfl
        · simp
      map_smul' := fun c φ ↦ by
        ext ⟨x, b⟩
        cases b
        · change (P (WithLp.toLp 2 fun y ↦ (c • φ).ofLp (y, false))).ofLp x =
            c * (P (WithLp.toLp 2 fun y ↦ φ.ofLp (y, false))).ofLp x
          have h : (WithLp.toLp 2 fun y ↦ (c • φ).ofLp (y, false)) =
              c • (WithLp.toLp 2 fun y ↦ φ.ofLp (y, false)) := rfl
          rw [h, map_smul]; rfl
        · simp }

/-- `projWithAncFalse P` is an orthogonal projection whenever `P` is. -/
theorem isOrthogonalProj_projWithAncFalse {S : Type*} [Fintype S]
    {P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S} (hP : IsOrthogonalProj P) :
    IsOrthogonalProj (projWithAncFalse P) := by
  refine ⟨fun φ ↦ ?_, fun φ ψ ↦ ?_⟩
  · ext ⟨x, b⟩
    cases b
    · change (P (WithLp.toLp 2 fun y ↦ (projWithAncFalse P φ).ofLp (y, false))).ofLp x =
        (P (WithLp.toLp 2 fun y ↦ φ.ofLp (y, false))).ofLp x
      have h : (WithLp.toLp 2 fun y ↦ (projWithAncFalse P φ).ofLp (y, false)) =
          P (WithLp.toLp 2 fun y ↦ φ.ofLp (y, false)) := by ext y; rfl
      rw [h, hP.1]
    · rfl
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ p : S × Bool, ψ.ofLp p * star ((projWithAncFalse P φ).ofLp p) =
      ∑ p : S × Bool, (projWithAncFalse P ψ).ofLp p * star (φ.ofLp p)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hL : ∀ x : S, ψ.ofLp (x, true) * star ((projWithAncFalse P φ).ofLp (x, true)) = 0 :=
      fun _ ↦ by change _ * star (0 : ℂ) = 0; simp
    have hR : ∀ x : S, (projWithAncFalse P ψ).ofLp (x, true) * star (φ.ofLp (x, true)) = 0 :=
      fun _ ↦ by change (0 : ℂ) * _ = 0; simp
    simp only [hL, hR, zero_add]
    have h := hP.2 (WithLp.toLp 2 fun y ↦ φ.ofLp (y, false))
      (WithLp.toLp 2 fun y ↦ ψ.ofLp (y, false))
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
    exact h

/-- Action of `projWithAncFalse P` on `prodState v (ket b)`. -/
theorem projWithAncFalse_prodState_ket {S : Type*} [Fintype S]
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (v : EuclideanSpace ℂ S) (b : Bool) :
    projWithAncFalse P (prodState v (ket b)) =
      if b then 0 else prodState (P v) (ket false) := by
  ext ⟨x, b'⟩
  cases b <;> cases b'
  · change (P (WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, false))).ofLp x =
      (prodState (P v) (ket false)).ofLp (x, false)
    have h : (WithLp.toLp 2 fun y ↦ (prodState v (ket false)).ofLp (y, false)) = v := by
      ext y; simp [prodState_apply, ket_apply]
    rw [h]; simp [prodState_apply, ket_apply]
  · change (0 : ℂ) = (prodState (P v) (ket false)).ofLp (x, true)
    simp [prodState_apply, ket_apply]
  · change (P (WithLp.toLp 2 fun y ↦ (prodState v (ket true)).ofLp (y, false))).ofLp x = 0
    have h : (WithLp.toLp 2 fun y ↦ (prodState v (ket true)).ofLp (y, false)) = 0 := by
      ext y; simp [prodState_apply, ket_apply]
    rw [h, map_zero]; rfl
  · rfl

/-- Helper: `n`-fold composition of a unitary `V`. -/
noncomputable def powUnitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E ≃ₗᵢ[ℂ] E) : ℕ → (E ≃ₗᵢ[ℂ] E)
  | 0 => LinearIsometryEquiv.refl ℂ E
  | n + 1 => (powUnitary V n).trans V

/-- Action of `powUnitary V n` equals `V^[n]`. -/
theorem powUnitary_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : E ≃ₗᵢ[ℂ] E) (n : ℕ) (v : E) :
    powUnitary V n v = V^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change V (powUnitary V n v) = V^[n + 1] v
    rw [ih, Function.iterate_succ_apply']

/-- Explicit unitary `detAmpAmpUnitary` on `S × Bool` that deterministically prepares
`|ψ₀⟩ ⊗ |false⟩` from `|s₀, false⟩` using `k = daaSteps a` Grover iterates. -/
noncomputable def detAmpAmpUnitary {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    EuclideanSpace ℂ (S × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Bool) :=
  let hθ := daaAngle_le_arcsin ha0 ha1
  let r := Real.sqrt ((Real.sin (daaAngle a)) ^ 2 / a)
  let s := Real.sqrt (1 - (Real.sin (daaAngle a)) ^ 2 / a)
  have hrs : r ^ 2 + s ^ 2 = 1 := by
    have hdiv0 : 0 ≤ (Real.sin (daaAngle a)) ^ 2 / a := by positivity
    have hdiv1 : (Real.sin (daaAngle a)) ^ 2 / a ≤ 1 := (div_le_one ha0).mpr hθ.2.2
    rw [Real.sq_sqrt hdiv0, Real.sq_sqrt (by linarith)]
    ring
  let Rot := projAncRot P hP r s hrs
  let Aext := (tensorUnitary U (LinearIsometryEquiv.refl ℂ _)).trans Rot
  let Qext := groverIterate Aext (s₀, false) (projWithAncFalse P)
    (isOrthogonalProj_projWithAncFalse hP)
  Aext.trans (powUnitary Qext (daaSteps a))

/-- `detAmpAmpUnitary` deterministically maps `|s₀, false⟩` to `|ψ₀⟩ ⊗ |false⟩`. -/
theorem detAmpAmpUnitary_apply {S : Type*} [Fintype S] [DecidableEq S]
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (s₀ : S)
    (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {ψ₀ ψ₁ : EuclideanSpace ℂ S} (h0 : ‖ψ₀‖ = 1) (h1 : ‖ψ₁‖ = 1)
    (hP0 : P ψ₀ = ψ₀) (hP1 : P ψ₁ = 0)
    (hU : U (ket s₀) = ((Real.sqrt a : ℝ) : ℂ) • ψ₀ + ((Real.sqrt (1 - a) : ℝ) : ℂ) • ψ₁) :
    detAmpAmpUnitary U s₀ P hP a ha0 ha1 (ket (s₀, false)) = prodState ψ₀ (ket false) := by
  have hθ := daaAngle_le_arcsin ha0 ha1
  set θt := daaAngle a
  set r := Real.sqrt ((Real.sin θt) ^ 2 / a)
  set s := Real.sqrt (1 - (Real.sin θt) ^ 2 / a)
  have hdiv0 : 0 ≤ (Real.sin θt) ^ 2 / a := by positivity
  have hdiv1 : (Real.sin θt) ^ 2 / a ≤ 1 := (div_le_one ha0).mpr hθ.2.2
  have hrs : r ^ 2 + s ^ 2 = 1 := by
    rw [Real.sq_sqrt hdiv0, Real.sq_sqrt (by linarith)]; ring
  set Rot := projAncRot P hP r s hrs
  set Aext := (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))).trans Rot
  set Pext := projWithAncFalse P
  have hPext : IsOrthogonalProj Pext := isOrthogonalProj_projWithAncFalse hP
  set Qext := groverIterate Aext (s₀, false) Pext hPext
  have hθ_lt_pi : θt < Real.pi :=
    lt_of_le_of_lt hθ.2.1 (by linarith [Real.arcsin_le_pi_div_two (Real.sqrt a), Real.pi_pos])
  have hsin_pos : 0 < Real.sin θt := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ_lt_pi
  have hcos_nn : 0 ≤ Real.cos θt :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
      hθ.2.1.trans (Real.arcsin_le_pi_div_two _)⟩
  have hAext : Aext (ket (s₀, false)) =
      ((Real.sin θt : ℝ) : ℂ) • prodState ψ₀ (ket false) +
        (((Real.sqrt (a - (Real.sin θt) ^ 2) : ℝ) : ℂ) • prodState ψ₀ (ket true) +
          ((Real.sqrt (1 - a) : ℝ) : ℂ) • prodState ψ₁ (ket false)) := by
    change Rot (tensorUnitary U (LinearIsometryEquiv.refl ℂ _) (ket (s₀, false))) = _
    rw [← prodState_ket, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq, hU,
      prodState_add_left, prodState_smul_left, prodState_smul_left, map_add, map_smul, map_smul,
      projAncRot_prodState_false, projAncRot_prodState_false, hP0, hP1]
    simp only [sub_self, zero_add, sub_zero, smul_zero, prodState_zero_left, add_zero, smul_add,
      prodState_smul_left, smul_smul]
    have hr_mul : Real.sqrt a * r = Real.sin θt := by
      rw [← Real.sqrt_mul ha0.le, mul_div_cancel₀ _ ha0.ne', Real.sqrt_sq hsin_pos.le]
    have hs_mul : Real.sqrt a * s = Real.sqrt (a - (Real.sin θt) ^ 2) := by
      rw [← Real.sqrt_mul ha0.le]
      congr 1; field_simp
    have hrC : ((Real.sqrt a : ℝ) : ℂ) * (r : ℂ) = (Real.sin θt : ℂ) := by
      rw [← Complex.ofReal_mul, hr_mul]
    have hsC : ((Real.sqrt a : ℝ) : ℂ) * (s : ℂ) =
        ((Real.sqrt (a - (Real.sin θt) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hs_mul]
    rw [hrC, hsC, add_assoc]
  change powUnitary Qext (daaSteps a) (Aext (ket (s₀, false))) = _
  rw [powUnitary_apply]
  by_cases hcos0 : Real.cos θt = 0
  · have hsin1 : Real.sin θt = 1 := by
      have hsc := Real.sin_sq_add_cos_sq θt
      rw [hcos0] at hsc; nlinarith
    have ha_eq : a = 1 := by nlinarith [hθ.2.2]
    have hk0 : daaSteps a = 0 := by
      have hpi2 : θt = Real.pi / 2 := by
        have h1 : θt ≤ Real.pi / 2 := hθ.2.1.trans (Real.arcsin_le_pi_div_two _)
        have h2 : Real.arcsin (Real.sin θt) = θt :=
          Real.arcsin_sin (by linarith [Real.pi_pos]) h1
        rw [← h2, hsin1, Real.arcsin_one]
      have hden : 2 * (daaSteps a : ℝ) + 1 = 1 := by
        have hEq : Real.pi / (2 * (2 * (daaSteps a : ℝ) + 1)) = Real.pi / 2 := hpi2
        have hpi := Real.pi_pos.ne'
        field_simp at hEq
        linarith
      have : (daaSteps a : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp this
    rw [hk0, Function.iterate_zero_apply, hAext, hsin1, ha_eq]
    simp
  · have hcos_pos : 0 < Real.cos θt := lt_of_le_of_ne hcos_nn (Ne.symm hcos0)
    set w := ((Real.sqrt (a - (Real.sin θt) ^ 2) : ℝ) : ℂ) • prodState ψ₀ (ket true) +
      ((Real.sqrt (1 - a) : ℝ) : ℂ) • prodState ψ₁ (ket false)
    have hw_orth : inner ℂ (prodState ψ₀ (ket true)) (prodState ψ₁ (ket false)) = 0 := by
      rw [inner_prodState]
      have : inner ℂ (ket true) (ket false) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change ∑ b : Bool, (ket false).ofLp b * star ((ket true).ofLp b) = 0
        simp [ket_apply]
      rw [this, mul_zero]
    have hw_norm_sq : ‖w‖ ^ 2 = (Real.cos θt) ^ 2 := by
      have hi : inner ℂ (((Real.sqrt (a - (Real.sin θt) ^ 2) : ℝ) : ℂ) • prodState ψ₀ (ket true))
          (((Real.sqrt (1 - a) : ℝ) : ℂ) • prodState ψ₁ (ket false)) = 0 := by
        rw [inner_smul_left, inner_smul_right, hw_orth, mul_zero, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
      simp only [norm_smul, norm_prodState, h0, h1, norm_ket, mul_one, Complex.norm_real,
        Real.norm_eq_abs] at h
      have hsq1 : |Real.sqrt (a - (Real.sin θt) ^ 2)| ^ 2 = a - (Real.sin θt) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by linarith [hθ.2.2])]
      have hsq2 : |Real.sqrt (1 - a)| ^ 2 = 1 - a := by
        rw [sq_abs, Real.sq_sqrt (by linarith)]
      have hsc := Real.sin_sq_add_cos_sq θt
      nlinarith [sq ‖w‖, sq |Real.sqrt (a - (Real.sin θt) ^ 2)|, sq |Real.sqrt (1 - a)|]
    have hw_norm : ‖w‖ = Real.cos θt := by nlinarith [norm_nonneg w]
    set ψ₁' : EuclideanSpace ℂ (S × Bool) := (((Real.cos θt)⁻¹ : ℝ) : ℂ) • w
    have hψ₀'_norm : ‖prodState ψ₀ (ket false)‖ = 1 := by
      rw [norm_prodState, h0, norm_ket, mul_one]
    have hψ₁'_norm : ‖ψ₁'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hcos_pos, hw_norm,
        inv_mul_cancel₀ hcos_pos.ne']
    have hP0' : Pext (prodState ψ₀ (ket false)) = prodState ψ₀ (ket false) := by
      simp [Pext, projWithAncFalse_prodState_ket, hP0]
    have hP1' : Pext ψ₁' = 0 := by
      simp [ψ₁', w, Pext, projWithAncFalse_prodState_ket, hP1, prodState_zero_left]
    have hAext' : Aext (ket (s₀, false)) =
        (Real.sin θt : ℂ) • prodState ψ₀ (ket false) + (Real.cos θt : ℂ) • ψ₁' := by
      rw [hAext]
      congr 1
      simp only [ψ₁', smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hcos_pos.ne', Complex.ofReal_one, one_smul]
    rw [hAext', groverIterate_pow_rotation Aext (s₀, false) Pext hPext hψ₀'_norm hψ₁'_norm
      hP0' hP1' hAext' (daaSteps a) θt]
    have hfinal_angle : θt + 2 * (daaSteps a : ℝ) * θt = Real.pi / 2 := by
      have hden : 2 * (daaSteps a : ℝ) + 1 ≠ 0 := by positivity
      change daaAngle a + 2 * (daaSteps a : ℝ) * daaAngle a = Real.pi / 2
      unfold daaAngle
      field_simp
      ring
    rw [hfinal_angle, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp

private theorem inner_ket_im_eq_zero {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (inner ℂ (ket a) (ket b)).im = 0 := by
  by_cases h : a = b
  · subst h; rw [inner_self_eq_one_of_unit (norm_ket a)]; simp
  · have h0 : inner ℂ (ket a) (ket b) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ x : α, (ket b).ofLp x * star ((ket a).ofLp x) = 0
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x = b
      · subst hx; simp [ket_apply, Ne.symm h]
      · simp [ket_apply, hx]
    rw [h0]; simp

/-- Unitary swap on `OracleMode` exchanging `ket m₁` and `ket m₂`. -/
noncomputable def modeSwap (m₁ m₂ : OracleMode) :
    EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode :=
  swapOrId (ket m₁) (ket m₂) (norm_ket m₁) (norm_ket m₂) (inner_ket_im_eq_zero m₁ m₂)

/-- `modeSwap m₁ m₂` maps `ket m₁` to `ket m₂`. -/
theorem modeSwap_ket (m₁ m₂ : OracleMode) : modeSwap m₁ m₂ (ket m₁) = ket m₂ := by
  exact swapOrId_left (ket m₁) (ket m₂) (norm_ket m₁) (norm_ket m₂) (inner_ket_im_eq_zero m₁ m₂)

/-- **Lemma 2.6 (Quantum deterministic amplitude amplification)** of `arXiv:2608.00741`:
given a known success probability `a ∈ (0, 1]` and orthogonal projection `P`, there exists an
oracle-independent `QuantumOracleCircuit S Bool` making `2 * daaSteps a + 1 = Θ(1 / √a)` calls
(`1 / √a ≤ queries ≤ 4 / √a`) to `U` and `U†` that deterministically prepares `|ψ₀⟩` (with
clean ancilla `(.id, false)`) for every unitary `U` satisfying
`U |s₀⟩ = √a |ψ₀⟩ + √(1 - a) |ψ₁⟩`. -/
theorem deterministic_amplitude_amplification {S : Type*} [Fintype S] [DecidableEq S]
    (s₀ : S) (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C : QuantumOracleCircuit S Bool,
      C.queries = 2 * daaSteps a + 1 ∧
      1 / Real.sqrt a ≤ (C.queries : ℝ) ∧
      (C.queries : ℝ) ≤ 4 / Real.sqrt a ∧
      ∀ (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
        (ψ₀ ψ₁ : EuclideanSpace ℂ S),
        ‖ψ₀‖ = 1 → ‖ψ₁‖ = 1 → P ψ₀ = ψ₀ → P ψ₁ = 0 →
        U (ket s₀) = ((Real.sqrt a : ℝ) : ℂ) • ψ₀ + ((Real.sqrt (1 - a) : ℝ) : ℂ) • ψ₁ →
        C.run U = prodState ψ₀ (ket (OracleMode.id, false)) := by
  have hθ := daaAngle_le_arcsin ha0 ha1
  set r := Real.sqrt ((Real.sin (daaAngle a)) ^ 2 / a)
  set s := Real.sqrt (1 - (Real.sin (daaAngle a)) ^ 2 / a)
  have hdiv0 : 0 ≤ (Real.sin (daaAngle a)) ^ 2 / a := by positivity
  have hdiv1 : (Real.sin (daaAngle a)) ^ 2 / a ≤ 1 := (div_le_one ha0).mpr hθ.2.2
  have hrs : r ^ 2 + s ^ 2 = 1 := by
    rw [Real.sq_sqrt hdiv0, Real.sq_sqrt (by linarith)]; ring
  let Rot := projAncRot P hP r s hrs
  let Pext := projWithAncFalse P
  have hPext : IsOrthogonalProj Pext := isOrthogonalProj_projWithAncFalse hP
  let Rmid : EuclideanSpace ℂ (S × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Bool) :=
    Rot.trans ((projRefl Pext hPext).trans Rot.symm)
  let S0ext : EuclideanSpace ℂ (S × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Bool) :=
    stateRefl (ket (s₀, false)) (norm_ket (s₀, false))
  let eSB : (S × OracleMode × Bool) ≃ ((S × Bool) × OracleMode) :=
    { toFun := fun ⟨x, m, b⟩ ↦ ((x, b), m)
      invFun := fun ⟨⟨x, b⟩, m⟩ ↦ (x, m, b)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let liftSB (V : EuclideanSpace ℂ (S × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Bool))
      (m₁ m₂ : OracleMode) :
      EuclideanSpace ℂ (S × OracleMode × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × OracleMode × Bool) :=
    (reindexUnitary eSB).trans
      ((tensorUnitary V (modeSwap m₁ m₂)).trans (reindexUnitary eSB.symm))
  let k := daaSteps a
  let stepFn : Fin (2 * k + 1) →
      (EuclideanSpace ℂ (S × OracleMode × Bool) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × Bool)) := fun idx ↦
    if idx.1 = 0 then
      liftSB (LinearIsometryEquiv.refl ℂ _) OracleMode.id OracleMode.fwd
    else if idx.1 % 2 = 1 then
      liftSB Rmid OracleMode.fwd OracleMode.inv
    else
      liftSB S0ext OracleMode.inv OracleMode.fwd
  let C : QuantumOracleCircuit S Bool :=
    { queries := 2 * k + 1
      init := ket (s₀, OracleMode.id, false)
      init_norm := norm_ket _
      step := stepFn
      final := liftSB Rot OracleMode.fwd OracleMode.id }
  obtain ⟨hlo, hhi⟩ := daaQueries_bounds ha0 ha1
  refine ⟨C, rfl, hlo, hhi, fun U ψ₀ ψ₁ h0 h1 hP0 hP1 hU ↦ ?_⟩
  have hlift : ∀ (V : EuclideanSpace ℂ (S × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Bool))
      (m₁ m₂ : OracleMode) (φ : EuclideanSpace ℂ (S × Bool)),
      liftSB V m₁ m₂ (reindexUnitary eSB.symm (prodState φ (ket m₁))) =
        reindexUnitary eSB.symm (prodState (V φ) (ket m₂)) := by
    intro V m₁ m₂ φ
    simp only [liftSB, LinearIsometryEquiv.trans_apply]
    have hinv : reindexUnitary eSB (reindexUnitary eSB.symm (prodState φ (ket m₁))) =
        prodState φ (ket m₁) := by ext p; simp [reindexUnitary_apply]
    rw [hinv, tensorUnitary_prodState, modeSwap_ket]
  have horacleSB : ∀ (φ : EuclideanSpace ℂ (S × Bool)) (m : OracleMode),
      oracleCall U (reindexUnitary eSB.symm (prodState φ (ket m))) =
        reindexUnitary eSB.symm (prodState
          ((match m with
            | .id => LinearIsometryEquiv.refl ℂ _
            | .fwd => tensorUnitary U (LinearIsometryEquiv.refl ℂ _)
            | .inv => tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _)) φ) (ket m)) := by
    intro φ m
    have hbasis : ∀ (x : S) (b : Bool),
        oracleCall U (reindexUnitary eSB.symm (prodState (ket (x, b)) (ket m))) =
          reindexUnitary eSB.symm (prodState
            ((match m with
              | .id => LinearIsometryEquiv.refl ℂ _
              | .fwd => tensorUnitary U (LinearIsometryEquiv.refl ℂ _)
              | .inv => tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _)) (ket (x, b)))
            (ket m)) := by
      intro x b
      have hL : reindexUnitary eSB.symm (prodState (ket (x, b)) (ket m)) =
          prodState (ket x) (ket (m, b)) := by
        rw [prodState_ket, reindexUnitary_ket, prodState_ket]; rfl
      rw [hL, oracleCall_prodState_ket]
      cases m
      · ext ⟨x', m', b'⟩
        simp only [reindexUnitary_apply, prodState_apply, LinearIsometryEquiv.coe_refl, id_eq,
          ket_apply, eSB, Equiv.symm_symm, Equiv.coe_fn_mk, Prod.mk.injEq]
        by_cases hm : m' = OracleMode.id <;> by_cases hb : b' = b <;> simp [hm, hb]
      · rw [show ket (x, b) = prodState (ket x) (ket b) from (prodState_ket _ _).symm,
          tensorUnitary_prodState]
        ext ⟨x', m', b'⟩
        simp only [reindexUnitary_apply, prodState_apply, LinearIsometryEquiv.coe_refl, id_eq,
          ket_apply, eSB, Equiv.symm_symm, Equiv.coe_fn_mk, Prod.mk.injEq]
        by_cases hm : m' = OracleMode.fwd <;> by_cases hb : b' = b <;> simp [hm, hb]
      · rw [show ket (x, b) = prodState (ket x) (ket b) from (prodState_ket _ _).symm,
          tensorUnitary_prodState]
        ext ⟨x', m', b'⟩
        simp only [reindexUnitary_apply, prodState_apply, LinearIsometryEquiv.coe_refl, id_eq,
          ket_apply, eSB, Equiv.symm_symm, Equiv.coe_fn_mk, Prod.mk.injEq]
        by_cases hm : m' = OracleMode.inv <;> by_cases hb : b' = b <;> simp [hm, hb]
    calc oracleCall U (reindexUnitary eSB.symm (prodState φ (ket m)))
        = oracleCall U (reindexUnitary eSB.symm
            (prodState (∑ p : S × Bool, φ.ofLp p • ket p) (ket m))) := by rw [sum_smul_ket φ]
      _ = ∑ p : S × Bool, φ.ofLp p •
            oracleCall U (reindexUnitary eSB.symm (prodState (ket p) (ket m))) := by
          simp only [prodState_sum_left, prodState_smul_left, map_sum, map_smul]
      _ = ∑ p : S × Bool, φ.ofLp p •
            reindexUnitary eSB.symm (prodState
              ((match m with
                | .id => LinearIsometryEquiv.refl ℂ _
                | .fwd => tensorUnitary U (LinearIsometryEquiv.refl ℂ _)
                | .inv => tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _)) (ket p))
              (ket m)) := by
          refine Finset.sum_congr rfl fun p _ ↦ by rw [hbasis p.1 p.2]
      _ = _ := by
          conv_rhs => rw [← sum_smul_ket φ]
          simp only [map_sum, map_smul, prodState_sum_left, prodState_smul_left]
  set Aext := (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))).trans Rot
  set Qext := groverIterate Aext (s₀, false) Pext hPext
  have hU_tensor_symm :
      (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))).symm =
        tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool)) := by
    ext v ⟨x, b⟩
    have h1 : tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))
        (tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool)) v) = v := by
      rw [← sum_smul_ket v]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← prodState_ket, tensorUnitary_prodState, tensorUnitary_prodState]
      simp
    have h2 :=
      (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))).symm_apply_eq.mpr
        h1.symm
    exact congrArg (fun w : EuclideanSpace ℂ (S × Bool) ↦ w.ofLp (x, b)) h2
  have hQconj : ∀ φ : EuclideanSpace ℂ (S × Bool),
      tensorUnitary U (LinearIsometryEquiv.refl ℂ _)
        (S0ext (tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _) (Rmid φ))) =
      Rot.symm (Qext (Rot φ)) := by
    intro φ
    have hAext_symm : ∀ w : EuclideanSpace ℂ (S × Bool),
        Aext.symm w =
          tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _) (Rot.symm w) := fun w ↦ by
      rw [← hU_tensor_symm]
      rfl
    simp only [Qext, groverIterate, Aext, Rmid, S0ext, LinearIsometryEquiv.trans_apply,
      hAext_symm, Rot.symm_apply_apply]
  have hinv_loop : ∀ (j : ℕ) (hj : 2 * j + 1 ≤ 2 * k + 1),
      C.runPrefix U (2 * j + 1) hj =
        reindexUnitary eSB.symm
          (prodState (Rot.symm ((Qext)^[j] (Aext (ket (s₀, false))))) (ket OracleMode.fwd)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      simp only [Nat.mul_zero, zero_add, Function.iterate_zero_apply]
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_zero]
      have hinit : C.init = reindexUnitary eSB.symm (prodState (ket (s₀, false)) (ket .id)) := by
        rw [prodState_ket, reindexUnitary_ket]; rfl
      have hst0 : C.step ⟨0, hj⟩ =
          liftSB (LinearIsometryEquiv.refl ℂ _) OracleMode.id OracleMode.fwd := by
        simp [C, stepFn]
      rw [hinit, hst0, hlift, LinearIsometryEquiv.coe_refl, id_eq, horacleSB]
      simp [Aext]
    | succ j ih =>
      intro hj
      have hj' : 2 * j + 1 ≤ 2 * k + 1 := by omega
      have h1 : 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 := by ring
      rw [C.runPrefix_congr U h1 hj (h1 ▸ hj)]
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_succ]
      rw [ih hj']
      have hCq : C.queries = 2 * k + 1 := rfl
      have hst1 : C.step ⟨2 * j + 1, by rw [hCq]; omega⟩ =
          liftSB Rmid OracleMode.fwd OracleMode.inv := by
        simp [C, stepFn, show (2 * j + 1) % 2 = 1 by omega]
      have hst2 : C.step ⟨2 * j + 1 + 1, by rw [hCq]; omega⟩ =
          liftSB S0ext OracleMode.inv OracleMode.fwd := by
        simp [C, stepFn, show (2 * j + 1 + 1) % 2 ≠ 1 by omega]
      rw [hst1, hst2, hlift, horacleSB, hlift, horacleSB, hQconj,
        Rot.apply_symm_apply, Function.iterate_succ_apply']
  have hrun : C.run U = reindexUnitary eSB.symm
      (prodState ((Qext)^[k] (Aext (ket (s₀, false)))) (ket OracleMode.id)) := by
    rw [QuantumOracleCircuit.run_eq]
    have hq : C.queries = 2 * k + 1 := rfl
    rw [C.runPrefix_congr U hq le_rfl (hq ▸ le_rfl), hinv_loop k le_rfl]
    change liftSB Rot OracleMode.fwd OracleMode.id _ = _
    rw [hlift, Rot.apply_symm_apply]
  have hdaa := detAmpAmpUnitary_apply U s₀ P hP ha0 ha1 h0 h1 hP0 hP1 hU
  have hpow_eq : (Qext)^[k] (Aext (ket (s₀, false))) =
      detAmpAmpUnitary U s₀ P hP a ha0 ha1 (ket (s₀, false)) :=
    (powUnitary_apply Qext k (Aext (ket (s₀, false)))).symm
  rw [hrun, hpow_eq, hdaa]
  ext ⟨x, m, b⟩
  simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSB, Equiv.symm_symm,
    Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases hm : m = OracleMode.id <;> by_cases hb : b = false <;> simp [hm, hb]

end Papers.arxiv_2608_00741
